import LeanDev.LLBCSharp.IrisWP.StmtSoundDagWF
import LeanDev.LLBCSharp.IrisWP.StmtSoundDagOut
import LeanDev.LLBCSharp.IrisWP.StmtSoundNestedCallFront

/-!
# Stage 2b General-DAG Call Post-Installation & Branch-2 Bridge (`StmtSoundDagPost`)

Companion module to `StmtSoundDagWF`, `StmtSoundDagOut`, and `StmtSoundDagFinal` implementing
all non-`StmtSoundDag` halves of `callSymbolicDag` soundness:
1. **Section 1 (`DagITreeRules`):** ITree & `wpWith` rules for `applyCallSymbolicDagITree`,
   plus `getVar` / `getBack` / `bindCallBacksDagAux_buildDagAbsList_hback` specs.
2. **Section 2 (`DagCtxAndAbsPost`):** `callDagCtxExt`, `UniversalNestedCtxWF` preservation,
   `hctx_old` preservation, `concreteAbsInterpDagPipeG_to_ownAbsEntry`,
   `concreteAbsInterpDagMainG_to_ownAbsEntry`, and `funSpecPostNested_dag_to_ownAbsList`.
3. **Section 3 (`DagCallPostAssign`):** `OwnIntermNested.pushAbsList_dag` over
   `RetOutBundleDag`, `callSymbolicDag_abs_sym_wf`, `ProjOutputDag` pure helpers, and
   `call_post_assign_core_dag` producing `BranchPostNested UniversalNestedCtxWF`.
4. **Section 4 (`DagNested2Bridge`):** Branch-2 (`isStage1bNested2Sig`) ↔ Branch-3 (general DAG)
   adapters (`funSpecPreNested_of_dagFacts_nested2` and `funSpecPostNested_nested2_to_dag`).
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

/-! ## Section 1: ITree & `bindCallBacksDagAux` Rules for `applyCallSymbolicDagITree` -/

section DagITreeRules

open LeanDev.ITree LeanDev.ITree.Iris

theorem applyCallSymbolicDagITree_eq_none {E : Effect} {R : Type} (fnEnv : FnEnv E) (Ω : State)
    (dest : Place) (fnName : FunName) (args : List Operand) (fd : FunDecl)
    (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed) (k : ContITree E R)
    (ρ : SemEnv E) (dv_p : DataVal) {argDvs : List DataVal}
    (hp : v_p.isBot = Bool.false → translatePlaceITree Ω dest ρ = ITree.ret dv_p)
    (hargs : EvalArgsListITree Ω args ρ = ITree.ret argDvs)
    (hfn : fnEnv fnName = none) :
    applyCallSymbolicDagITree fnEnv Ω dest fnName args fd As v_out v_p u k ρ = ITree.ub := by
  dsimp only [applyCallSymbolicDagITree]
  cases hbot : v_p.isBot
  · simp only [Bool.false_eq_true, ↓reduceIte, hp hbot, ITree.bind_ret,
      EvalArgsListITree_setVar_anon, hargs, hfn]
  · simp only [↓reduceIte, hargs, ITree.bind_ret, hfn]

theorem applyCallSymbolicDagITree_eq {E : Effect} {R : Type} (fnEnv : FnEnv E) (Ω : State)
    (dest : Place) (fnName : FunName) (args : List Operand) (fd : FunDecl)
    (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed) (k : ContITree E R)
    (ρ : SemEnv E) (dv_p : DataVal) {argDvs : List DataVal} {fnSem : FnSem E}
    (hp : v_p.isBot = Bool.false → translatePlaceITree Ω dest ρ = ITree.ret dv_p)
    (hargs : EvalArgsListITree Ω args ρ = ITree.ret argDvs)
    (hfn : fnEnv fnName = some fnSem) :
    let ρ_anon := if v_p.isBot then ρ else ρ.setVar (.anon u) dv_p
    applyCallSymbolicDagITree fnEnv Ω dest fnName args fd As v_out v_p u k ρ =
      ITree.later (ITree.bind (fnSem argDvs) fun (dv_ret, backs) =>
        let runCont (ρ_backs : SemEnv E) : ITree (BaseE ⊕ₑ E) R :=
          bindValSymsValITree (v_out.expandShrLoans As) dv_ret
            (fun ρ_sym =>
              ITree.bind (translatePlaceUpdateITree Ω dest (fun _ => .ret dv_ret) ρ_sym)
                fun dv_upd => k (ρ_sym.setVar (.prog dest.rootVar) dv_upd))
            ρ_backs
        if fd.hasNonStaticMutSignature then
          match bindCallBacksDagFor fd As backs ρ_anon with
          | some ρ_backs => runCont ρ_backs
          | none => ITree.panic
        else
          runCont (bindDefaultCallBacks As ρ_anon)) := by
  dsimp only [applyCallSymbolicDagITree]
  cases hbot : v_p.isBot
  · simp only [Bool.false_eq_true, ↓reduceIte, hp hbot, ITree.bind_ret,
      EvalArgsListITree_setVar_anon, hargs, hfn]
    exact ITree.bind_later _ _
  · simp only [↓reduceIte, hargs, ITree.bind_ret, hfn]
    exact ITree.bind_later _ _

theorem wpWith_applyCallSymbolicDagITree_none {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    (fnEnv : FnEnv E) (Ω : State) (dest : Place) (fnName : FunName) (args : List Operand)
    (fd : FunDecl) (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed) (k : ContITree E R)
    (ρ : SemEnv E) (dv_p : DataVal) {argDvs : List DataVal}
    (hp : v_p.isBot = Bool.false → translatePlaceITree Ω dest ρ = ITree.ret dv_p)
    (hargs : EvalArgsListITree Ω args ρ = ITree.ret argDvs)
    (hfn : fnEnv fnName = none) (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic
        (applyCallSymbolicDagITree fnEnv Ω dest fnName args fd As v_out v_p u k ρ) Φ =
      iprop(|={M}=> False) := by
  rw [applyCallSymbolicDagITree_eq_none fnEnv Ω dest fnName args fd As v_out v_p u k ρ dv_p hp hargs hfn,
    wpWith_ub]

theorem wpWith_applyCallSymbolicDagITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    (fnEnv : FnEnv E) (Ω : State) (dest : Place) (fnName : FunName) (args : List Operand)
    (fd : FunDecl) (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed) (k : ContITree E R)
    (ρ : SemEnv E) (dv_p : DataVal) {argDvs : List DataVal} {fnSem : FnSem E}
    (hp : v_p.isBot = Bool.false → translatePlaceITree Ω dest ρ = ITree.ret dv_p)
    (hargs : EvalArgsListITree Ω args ρ = ITree.ret argDvs)
    (hfn : fnEnv fnName = some fnSem) (Φ : R → IProp GF) :
    let ρ_anon := if v_p.isBot then ρ else ρ.setVar (.anon u) dv_p
    wpWith MSpecs M Φ_panic
        (applyCallSymbolicDagITree fnEnv Ω dest fnName args fd As v_out v_p u k ρ) Φ =
      iprop(|={M}=> ▷ wpWith MSpecs M Φ_panic (fnSem argDvs) (fun (dv_ret, backs) =>
        let runCont (ρ_backs : SemEnv E) : ITree (BaseE ⊕ₑ E) R :=
          bindValSymsValITree (v_out.expandShrLoans As) dv_ret
            (fun ρ_sym =>
              ITree.bind (translatePlaceUpdateITree Ω dest (fun _ => .ret dv_ret) ρ_sym)
                fun dv_upd => k (ρ_sym.setVar (.prog dest.rootVar) dv_upd))
            ρ_backs
        wpWith MSpecs M Φ_panic
          (if fd.hasNonStaticMutSignature then
            match bindCallBacksDagFor fd As backs ρ_anon with
            | some ρ_backs => runCont ρ_backs
            | none => ITree.panic
          else
            runCont (bindDefaultCallBacks As ρ_anon)) Φ)) := by
  rw [applyCallSymbolicDagITree_eq fnEnv Ω dest fnName args fd As v_out v_p u k ρ dv_p hp hargs hfn,
    wpWith_later, wpWith_bind_eq]

theorem getVar_bindCallBacksDagAux {E : Effect} {fd : FunDecl} :
    ∀ {rs : List RegionVar} {As : List RegionAbs} {bs : List (BackClosure E)}
      {ρ ρ' : SemEnv E},
      bindCallBacksDagAux fd rs As bs ρ = some ρ' →
      ∀ key, ρ'.getVar key = ρ.getVar key
  | [], [], [], _, _, h, key => by cases h; rfl
  | r :: rs, As, bs, ρ, ρ', h, key => by
    dsimp only [bindCallBacksDagAux] at h
    split at h
    · cases As with
      | nil => cases h
      | cons A_pipe As1 =>
        cases As1 with
        | nil => cases h
        | cons A_main As' =>
          cases bs with
          | nil => cases h
          | cons b_pipe bs1 =>
            cases bs1 with
            | nil => cases h
            | cons b_main bs' =>
              simpa [SemEnv.getVar, SemEnv.setBack] using getVar_bindCallBacksDagAux h key
    · cases As with
      | nil => cases h
      | cons A As' =>
        cases bs with
        | nil => cases h
        | cons b bs' =>
          simpa [SemEnv.getVar, SemEnv.setBack] using getVar_bindCallBacksDagAux h key
  | [], _ :: _, _, _, _, h, _ | [], [], _ :: _, _, _, h, _ => by cases h

theorem getBack_bindCallBacksDagAux_not_mem {E : Effect} {fd : FunDecl} :
    ∀ {rs : List RegionVar} {As : List RegionAbs} {bs : List (BackClosure E)}
      {ρ ρ' : SemEnv E} {aid : AbsId},
      bindCallBacksDagAux fd rs As bs ρ = some ρ' →
      aid ∉ As.map RegionAbs.absId →
      ρ'.getBack aid = ρ.getBack aid
  | [], [], [], _, _, _, h, _ => by cases h; rfl
  | r :: rs, As, bs, ρ, ρ', aid, h, hnin => by
    dsimp only [bindCallBacksDagAux] at h
    split at h
    · cases As with
      | nil => cases h
      | cons A_pipe As1 =>
        cases As1 with
        | nil => cases h
        | cons A_main As' =>
          cases bs with
          | nil => cases h
          | cons b_pipe bs1 =>
            cases bs1 with
            | nil => cases h
            | cons b_main bs' =>
              simp only [List.map_cons, List.mem_cons, not_or] at hnin
              have ih := getBack_bindCallBacksDagAux_not_mem h hnin.2.2
              rw [ih]
              simp [SemEnv.getBack, SemEnv.setBack, hnin.1, hnin.2.1]
    · cases As with
      | nil => cases h
      | cons A As' =>
        cases bs with
        | nil => cases h
        | cons b bs' =>
          simp only [List.map_cons, List.mem_cons, not_or] at hnin
          have ih := getBack_bindCallBacksDagAux_not_mem h hnin.2
          rw [ih]
          simp [SemEnv.getBack, SemEnv.setBack, hnin.1]
  | [], _ :: _, _, _, _, _, h, _ | [], [], _ :: _, _, _, _, h, _ => by cases h

theorem bindCallBacksDagAux_buildDagAbsList_hback {E : Effect}
    {fd : FunDecl} {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar} {outlives : List (RegionVar × RegionVar)}
    {pipeVals : RegionVar → List Val} {pipeProjs : RegionVar → List AbsProj}
    {mainVals : RegionVar → List Val} {mainProjs : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys outlEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool}
    (hndR : fd.regions.Nodup) (hsub : ∀ r ∈ fd.nestedInnerRegionsDag, r ∈ fd.regions)
    (hndNI : fd.nestedInnerRegionsDag.Nodup)
    (hlenA : absIds.length = fd.regions.length)
    (hlenP : pipeIds.length = fd.nestedInnerRegionsDag.length)
    (hnd_ids : (absIds ++ pipeIds).Nodup) :
    let As := buildDagAbsList fd.regions fd.nestedInnerRegionsDag absIds pipeIds outerOf outlives
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlEdgeTys noPureShr
    ∀ (backs : List (BackClosure E)) (ρ_in ρ_out : SemEnv E),
      backs.length = fd.regions.length +
        (fd.regions.filter (fun r => fd.nestedInnerRegionsDag.contains r)).length →
      bindCallBacksDagAux fd fd.regions As backs ρ_in = some ρ_out →
      ∀ entry ∈ pairRegionsWithDagBacks fd.regions fd.nestedInnerRegionsDag backs,
        let mainPairs := absIds.zip fd.regions
        let pipePairs := pipeIds.zip fd.nestedInnerRegionsDag
        let aid_m := (lookupDagAbsId? mainPairs entry.1).getD 0
        let aid_p := (lookupDagAbsId? pipePairs entry.1).getD 0
        let outlChildren := outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag outerOf outlives
        let nestEdgesOut := (fd.nestedInnerRegionsDag.filter (fun r_in => (outerOf r_in).contains entry.1)).filterMap
          fun r_in => (lookupDagAbsId? pipePairs r_in).map fun id_pipe => (id_pipe, outerEdgeTys entry.1 r_in)
        let outlEdgesOut := (fd.regions.filter (fun r_long => (outlChildren r_long).contains entry.1)).filterMap
          fun r_long => (lookupDagAbsId? mainPairs r_long).map fun id_long => (id_long, outlEdgeTys entry.1 r_long)
        let mainWaitsOutl := (outlChildren entry.1).filterMap (lookupDagAbsId? mainPairs)
        let A_m : RegionAbs :=
          { absId := aid_m, regions := [entry.1], vals := mainVals entry.1, projs := mainProjs entry.1,
            waitsOn := if entry.2.1 then aid_p :: mainWaitsOutl else mainWaitsOutl,
            edgeOutTys := nestEdgesOut ++ outlEdgesOut, noPureShr := noPureShr }
        let srcTys := fd.mainOutDataTysDagAt entry.1
        let tgtTys := A_m.allOutSlotData.map Prod.snd ++ A_m.childOutTys
        if entry.2.1 then
          match entry.2.2 with
          | [bp, bm] =>
              ρ_out.getBack aid_p = some bp ∧
              ρ_out.getBack aid_m = some
                (if srcTys == tgtTys then bm else wrapNestedMainBack srcTys tgtTys bm)
          | _ => False
        else
          match entry.2.2 with
          | [bm] =>
              ρ_out.getBack aid_m = some
                (if srcTys == tgtTys then bm else wrapNestedMainBack srcTys tgtTys bm)
          | _ => False := by
  intro As backs ρ_in ρ_out hlen_b hbind entry hentry
  have hnd_As : (As.map RegionAbs.absId).Nodup :=
    (buildDagAbsList_nodup_absId fd.regions fd.nestedInnerRegionsDag absIds pipeIds outerOf outlives
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlEdgeTys noPureShr
      hndR hsub hndNI hlenA hlenP hnd_ids).1
  let mainPairs := absIds.zip fd.regions
  let pipePairs := pipeIds.zip fd.nestedInnerRegionsDag
  let outlChildren := outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag outerOf outlives
  let mkList : List RegionVar → List RegionAbs := fun rs =>
    rs.flatMap fun ρ =>
      let id_main := (lookupDagAbsId? mainPairs ρ).getD 0
      let nestEdgesOut := (fd.nestedInnerRegionsDag.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap fun r_in =>
        (lookupDagAbsId? pipePairs r_in).map fun id_pipe => (id_pipe, outerEdgeTys ρ r_in)
      let outlEdgesOut :=
        (fd.regions.filter (fun r_long => (outlChildren r_long).contains ρ)).filterMap fun r_long =>
          (lookupDagAbsId? mainPairs r_long).map fun id_long => (id_long, outlEdgeTys ρ r_long)
      let mainWaitsOutl := (outlChildren ρ).filterMap (lookupDagAbsId? mainPairs)
      if fd.nestedInnerRegionsDag.contains ρ then
        let id_pipe := (lookupDagAbsId? pipePairs ρ).getD 0
        let pipeWaits := ((outerOf ρ).filter (fun ρ' => fd.regions.contains ρ')).filterMap
          (lookupDagAbsId? mainPairs)
        [ { absId := id_pipe, regions := [ρ], vals := pipeVals ρ, projs := pipeProjs ρ,
            waitsOn := pipeWaits, edgeOutTys := [(id_main, pipeChildTys ρ)], noPureShr := noPureShr },
          { absId := id_main, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ,
            waitsOn := id_pipe :: mainWaitsOutl, edgeOutTys := nestEdgesOut ++ outlEdgesOut,
            noPureShr := noPureShr } ]
      else
        [ { absId := id_main, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ,
            waitsOn := mainWaitsOutl, edgeOutTys := nestEdgesOut ++ outlEdgesOut,
            noPureShr := noPureShr } ]
  have hgo : ∀ (rs : List RegionVar) (bs : List (BackClosure E)) (ρ_cur : SemEnv E),
      ((mkList rs).map RegionAbs.absId).Nodup →
      bs.length = rs.length + (rs.filter (fun r => fd.nestedInnerRegionsDag.contains r)).length →
      bindCallBacksDagAux fd rs (mkList rs) bs ρ_cur = some ρ_out →
      ∀ e ∈ pairRegionsWithDagBacks rs fd.nestedInnerRegionsDag bs,
        let aid_m := (lookupDagAbsId? mainPairs e.1).getD 0
        let aid_p := (lookupDagAbsId? pipePairs e.1).getD 0
        let nestEdgesOut := (fd.nestedInnerRegionsDag.filter (fun r_in => (outerOf r_in).contains e.1)).filterMap
          fun r_in => (lookupDagAbsId? pipePairs r_in).map fun id_pipe => (id_pipe, outerEdgeTys e.1 r_in)
        let outlEdgesOut := (fd.regions.filter (fun r_long => (outlChildren r_long).contains e.1)).filterMap
          fun r_long => (lookupDagAbsId? mainPairs r_long).map fun id_long => (id_long, outlEdgeTys e.1 r_long)
        let mainWaitsOutl := (outlChildren e.1).filterMap (lookupDagAbsId? mainPairs)
        let A_m : RegionAbs :=
          { absId := aid_m, regions := [e.1], vals := mainVals e.1, projs := mainProjs e.1,
            waitsOn := if e.2.1 then aid_p :: mainWaitsOutl else mainWaitsOutl,
            edgeOutTys := nestEdgesOut ++ outlEdgesOut, noPureShr := noPureShr }
        let srcTys := fd.mainOutDataTysDagAt e.1
        let tgtTys := A_m.allOutSlotData.map Prod.snd ++ A_m.childOutTys
        if e.2.1 then
          match e.2.2 with
          | [bp, bm] =>
              ρ_out.getBack aid_p = some bp ∧
              ρ_out.getBack aid_m = some
                (if srcTys == tgtTys then bm else wrapNestedMainBack srcTys tgtTys bm)
          | _ => False
        else
          match e.2.2 with
          | [bm] =>
              ρ_out.getBack aid_m = some
                (if srcTys == tgtTys then bm else wrapNestedMainBack srcTys tgtTys bm)
          | _ => False := by
    intro rs
    induction rs with
    | nil => intro bs _ _ _ _ e he; cases he
    | cons r rs ih =>
      intro bs ρ_cur hnd_r hlen_r hbind_r e he
      by_cases hni : fd.nestedInnerRegionsDag.contains r = Bool.true
      · have hlen_ge : 2 ≤ bs.length := by
          simp only [List.length_cons, List.filter_cons, hni, ↓reduceIte] at hlen_r; omega
        rcases bs with _ | ⟨bp, _ | ⟨bm, rest⟩⟩
        · simp at hlen_ge
        · simp at hlen_ge
        · simp only [mkList, List.flatMap_cons, hni, ↓reduceIte, List.cons_append, List.nil_append,
            List.map_cons] at hnd_r hbind_r
          have hnd_r1 := List.nodup_cons.mp hnd_r
          have hnd_r2 := List.nodup_cons.mp hnd_r1.2
          have hne_pm : (lookupDagAbsId? pipePairs r).getD 0 ≠ (lookupDagAbsId? mainPairs r).getD 0 :=
            fun heq => hnd_r1.1 (heq ▸ List.mem_cons_self)
          have hnin_p : (lookupDagAbsId? pipePairs r).getD 0 ∉
              ((mkList rs).map RegionAbs.absId) :=
            fun hm => hnd_r1.1 (List.mem_cons_of_mem _ hm)
          simp only [bindCallBacksDagAux, hni, ↓reduceIte] at hbind_r
          simp only [pairRegionsWithDagBacks, hni, ↓reduceIte, List.mem_cons] at he
          rcases he with rfl | he_tl
          · have hback_p : ρ_out.getBack ((lookupDagAbsId? pipePairs r).getD 0) = some bp := by
              have hnm := getBack_bindCallBacksDagAux_not_mem hbind_r hnin_p
              simpa [SemEnv.getBack, SemEnv.setBack, hne_pm] using hnm
            refine ⟨hback_p, ?_⟩
            have hnm := getBack_bindCallBacksDagAux_not_mem hbind_r hnd_r2.1
            simpa [SemEnv.getBack, SemEnv.setBack] using hnm
          · exact ih rest _ hnd_r2.2 (by
              simp only [List.length_cons, List.filter_cons, hni, ↓reduceIte] at hlen_r; omega)
              hbind_r e he_tl
      · have hni_f : fd.nestedInnerRegionsDag.contains r = Bool.false := Bool.eq_false_iff.mpr hni
        have hlen_ge : 1 ≤ bs.length := by
          simp only [List.length_cons, List.filter_cons, hni_f, Bool.false_eq_true, ↓reduceIte] at hlen_r; omega
        rcases bs with _ | ⟨bm, rest⟩
        · simp at hlen_ge
        · simp only [mkList, List.flatMap_cons, hni_f, Bool.false_eq_true, ↓reduceIte,
            List.cons_append, List.nil_append, List.map_cons, List.nodup_cons] at hnd_r hbind_r
          simp only [bindCallBacksDagAux, hni_f, Bool.false_eq_true, ↓reduceIte] at hbind_r
          simp only [pairRegionsWithDagBacks, hni_f, Bool.false_eq_true, ↓reduceIte,
            List.mem_cons] at he
          rcases he with rfl | he_tl
          · have hnm := getBack_bindCallBacksDagAux_not_mem hbind_r hnd_r.1
            simpa [SemEnv.getBack, SemEnv.setBack] using hnm
          · exact ih rest _ hnd_r.2 (by
              simp only [List.length_cons, List.filter_cons, hni_f, Bool.false_eq_true, ↓reduceIte] at hlen_r; omega)
              hbind_r e he_tl
  exact hgo fd.regions backs ρ_in hnd_As hlen_b hbind entry hentry

end DagITreeRules

/-! ## Section 2: `callDagCtxExt`, Pipe/Main Abs Bridges, & `funSpecPostNested_dag_to_ownAbsList` -/

section DagCtxAndAbsPost

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem listSumCnt_mem_eq_zero_dg {cnt : Val → Nat} :
    ∀ {xs : List Val}, listSumCnt cnt xs = 0 → ∀ v ∈ xs, cnt v = 0
  | [], _, _, hv => by cases hv
  | x :: xs, h, v, hv => by
    simp only [listSumCnt, List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at h
    rcases List.mem_cons.mp hv with rfl | htl
    · exact h.1
    · exact listSumCnt_mem_eq_zero_dg h.2 v htl

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absSumCnt_mem_eq_zero_dg {cnt : Val → Nat} :
    ∀ {As : List RegionAbs}, absSumCnt cnt As = 0 → ∀ A ∈ As, ∀ v ∈ A.vals, cnt v = 0
  | [], _, _, hA, _, _ => by cases hA
  | A :: As, h, B, hB, v, hv => by
    simp only [absSumCnt, listSumCnt, List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at h
    rcases List.mem_cons.mp hB with rfl | htl
    · exact listSumCnt_mem_eq_zero_dg h.1 v hv
    · exact absSumCnt_mem_eq_zero_dg h.2 B htl v hv

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem evalOp_abs_eq_dg {m : SymMode} {Ω₀ Ω₁ : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω₀ op v Ω₁) : Ω₁.abs = Ω₀.abs := by
  induction heval with
  | copy _ _ | const _ => rfl
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ => exact ih₁.trans ih₀
  | move hr _ _ hu =>
    exact State.update_abs_eq_of_not_insideAbs (ResolvePlace.insideAbs_false_of_ne_imm hr (by decide)) hu

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem evalArgs_abs_eq_dg {m : SymMode} :
    ∀ {Ω₀ Ω₁ : State} {ops : List Operand} {vs : List Val}, EvalArgs m Ω₀ ops vs Ω₁ → Ω₁.abs = Ω₀.abs
  | _, _, _, _, .nil _ => rfl
  | _, _, _, _, .cons h₀ hrest => (evalArgs_abs_eq_dg hrest).trans (evalOp_abs_eq_dg h₀)

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem pendingProjWF_no_pendingProjLoans_of_isZero_dg {Ω : State} (hpend : Ω.PendingProjWF)
    {ℓ : Loan} (hz : IsZeroOf (Val.countBorrowMut ℓ) Ω) :
    ∀ A ∈ Ω.abs, ∀ τ R, AbsProj.pendingProjLoans ℓ τ R ∉ A.projs := by
  intro A hA τ R hp
  obtain ⟨B, hB, hmem, _⟩ := hpend.loan_borrow A hA ℓ τ R hp
  have hc := absSumCnt_mem_eq_zero_dg hz.2 B hB (.borrowMut ℓ (.ignored τ)) hmem
  simp [Val.countBorrowMut] at hc

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem pendingProjWF_no_pendingProjBorrows_of_freshLoan_dg {Ω : State} (hpend : Ω.PendingProjWF)
    {ℓ : Loan} (hfr : Ω.FreshLoan ℓ) :
    ∀ A ∈ Ω.abs, ∀ τ R, AbsProj.pendingProjBorrows ℓ τ R ∉ A.projs := by
  intro A hA τ R hp
  exact hfr (State.containsLoan_of_containsLoanMut (hpend.borrow_loan A hA ℓ τ R hp))

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem regionAbsLoanMutTys_containsLoan_dg {A : RegionAbs} {ℓ : Loan} {τ : Ty}
    (hm : (ℓ, τ) ∈ regionAbsLoanMutTys A) : A.containsLoanMut ℓ = Bool.true := by
  dsimp only [regionAbsLoanMutTys] at hm
  obtain ⟨w, hw, hwm⟩ := List.mem_flatMap.mp hm
  refine List.any_eq_true.mpr ⟨w, hw, ?_⟩
  clear hw
  induction w with
  | loanMut ℓ' _ =>
    simp only [activeLoanMutTys, List.mem_singleton] at hwm
    cases hwm; simp [Val.containsLoanMut]
  | pair v₀ v₁ ih0 ih1 =>
    simp only [activeLoanMutTys, List.mem_append] at hwm
    simp only [Val.containsLoanMut, Bool.or_eq_true]
    exact hwm.elim (fun h => .inl (ih0 h)) (fun h => .inr (ih1 h))
  | left v _ ih | right v _ ih | loanShr _ _ ih | borrowMut _ _ ih => exact ih hwm
  | lit _ | ignored _ | rawPtr _ _ _ | bot _
  | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ =>
    simp [activeLoanMutTys] at hwm

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem activeBorrowMutTys_countBorrowMut_pos_dg {w : Val} {ℓ : Loan} {τ : Ty}
    (hm : (ℓ, τ) ∈ activeBorrowMutTys w) : 1 ≤ w.countBorrowMut ℓ := by
  induction w with
  | borrowMut ℓ' _ =>
    simp only [activeBorrowMutTys, List.mem_singleton] at hm
    cases hm; simp [Val.countBorrowMut]
  | pair v₀ v₁ ih0 ih1 =>
    simp only [activeBorrowMutTys, List.mem_append] at hm
    simp only [Val.countBorrowMut]
    rcases hm with h0 | h1
    · have := ih0 h0; omega
    · have := ih1 h1; omega
  | left v _ ih | right v _ ih | loanShr _ _ ih => exact ih hm
  | lit _ | ignored _ | rawPtr _ _ _ | bot _ | loanMut _ _
  | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ =>
    simp [activeBorrowMutTys] at hm

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem find?_zip_fst_none_dg {α β : Type _} [BEq α] [LawfulBEq α]
    {xs : List α} {ys : List β} {x : α} (h : x ∉ xs) :
    (xs.zip ys).find? (fun p => p.1 == x) = none := by
  rw [List.find?_eq_none]
  intro p hp hbeq
  simp only [beq_iff_eq] at hbeq
  subst hbeq
  exact h (List.of_mem_zip hp).1

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem find?_zip_fst_eq_dg {rs : List RegionVar} {ids : List AbsId}
    (hnd_id : ids.Nodup) (hlen : ids.length = rs.length) :
    ∀ i (hi : i < ids.length),
      (ids.zip rs).find? (fun p => p.1 == ids[i]) = some (ids[i], rs[i]'(by omega)) := by
  induction ids generalizing rs with
  | nil => intro i hi; cases hi
  | cons id ids ih =>
    cases rs with
    | nil => simp at hlen
    | cons r rs =>
      simp only [List.nodup_cons] at hnd_id
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      intro i hi
      cases i with
      | zero => simp
      | succ j =>
        have hj : j < ids.length := Nat.lt_of_succ_lt_succ hi
        have hne : (id == ids[j]) = Bool.false :=
          beq_false_of_ne fun heq => hnd_id.1 (heq ▸ List.getElem_mem hj)
        simpa [List.zip_cons_cons, List.find?, hne] using ih hnd_id.2 hlen j hj

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem find?_zip_fst_eq_of_mem_dg {rs : List RegionVar} {ids : List AbsId}
    (hnd_id : ids.Nodup) (hnd_rs : rs.Nodup) (hlen : ids.length = rs.length)
    {r : RegionVar} (hr : r ∈ rs) :
    (ids.zip rs).find? (fun p => p.1 == (lookupDagAbsId? (ids.zip rs) r).getD 0) =
      some ((lookupDagAbsId? (ids.zip rs) r).getD 0, r) := by
  obtain ⟨i, hi_r, hri⟩ := List.mem_iff_getElem.mp hr
  have hlk : lookupDagAbsId? (ids.zip rs) r = some (ids[i]'(by omega)) := by
    obtain ⟨aid, haid, hlk⟩ := lookupDagAbsId?_mem hlen hnd_rs hr
    have h1 := (lookupDagAbsId?_some_iff hlen hnd_rs).mp hlk
    obtain ⟨j, hj, hrj, haj⟩ := h1
    have hij : j = i := nodup_getElem_inj hnd_rs hj hi_r (hrj.trans hri.symm)
    subst hij
    simpa [haj] using hlk
  rw [hlk, Option.getD_some]
  simpa [hri] using find?_zip_fst_eq_dg hnd_id hlen i (by omega)

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem find?_zip_fst_some_iff_dg {rs : List RegionVar} {ids : List AbsId}
    (hnd_id : ids.Nodup) (hnd_rs : rs.Nodup) (hlen : ids.length = rs.length)
    {aid : AbsId} {r : RegionVar} :
    (ids.zip rs).find? (fun p => p.1 == aid) = some (aid, r) ↔
      r ∈ rs ∧ (lookupDagAbsId? (ids.zip rs) r).getD 0 = aid := by
  constructor
  · intro hfind
    have hmem := List.mem_of_find?_eq_some hfind
    have hp := List.of_mem_zip hmem
    have hr_mem : r ∈ rs := hp.2
    have hlk : lookupDagAbsId? (ids.zip rs) r = some aid := by
      obtain ⟨aid', _, hlk'⟩ := lookupDagAbsId?_mem hlen hnd_rs hr_mem
      have hfd := find?_zip_fst_eq_of_mem_dg hnd_id hnd_rs hlen hr_mem
      have haid_eq : (lookupDagAbsId? (ids.zip rs) r).getD 0 = aid' := by
        rw [hlk']; rfl
      rw [haid_eq] at hfd
      have hmem' := List.mem_of_find?_eq_some hfd
      obtain ⟨k₁, hk₁, hkeq₁⟩ := List.mem_iff_getElem.mp hmem
      obtain ⟨k₂, hk₂, hkeq₂⟩ := List.mem_iff_getElem.mp hmem'
      simp only [List.length_zip, Nat.min_eq_left (Nat.le_of_eq hlen)] at hk₁ hk₂
      simp only [List.getElem_zip, Prod.mk.injEq] at hkeq₁ hkeq₂
      have hkeq : k₁ = k₂ := nodup_getElem_inj hnd_rs (by omega) (by omega) (hkeq₁.2.trans hkeq₂.2.symm)
      subst hkeq
      have haid_eq : aid' = aid := hkeq₂.1.symm.trans hkeq₁.1
      exact haid_eq ▸ hlk'
    exact ⟨hr_mem, by rw [hlk]; rfl⟩
  · rintro ⟨hr, rfl⟩
    exact find?_zip_fst_eq_of_mem_dg hnd_id hnd_rs hlen hr

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem lookupDagAbsId?_getD_of_mem_ids {rs : List RegionVar} {ids : List AbsId}
    (hnd_rs : rs.Nodup) (hlen : ids.length = rs.length)
    {aid : AbsId} (haid : aid ∈ ids) :
    ∃ r ∈ rs, (lookupDagAbsId? (ids.zip rs) r).getD 0 = aid := by
  obtain ⟨j, hj, hcj⟩ := List.mem_iff_getElem.mp haid
  have hjr : j < rs.length := by omega
  refine ⟨rs[j], List.getElem_mem hjr, ?_⟩
  obtain ⟨aid', _, hlk'⟩ := lookupDagAbsId?_mem hlen hnd_rs (List.getElem_mem hjr)
  obtain ⟨k, hk, hrk, hak⟩ := (lookupDagAbsId?_some_iff hlen hnd_rs).mp hlk'
  have hjk : k = j := nodup_getElem_inj hnd_rs (by omega) hjr hrk
  subst hjk
  rw [hlk', Option.getD_some]; exact hak.symm.trans hcj

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem edgeOutTysFor_eq_nil_of_forall_not_mem {A : RegionAbs} {cid : AbsId}
    (h : ∀ tys, (cid, tys) ∉ A.edgeOutTys) :
    A.edgeOutTysFor cid = [] := by
  dsimp only [RegionAbs.edgeOutTysFor]
  cases hf : A.edgeOutTys.find? (fun p => p.1 == cid) with
  | none => rfl
  | some p =>
    have hp := List.mem_of_find?_eq_some hf
    have hbeq : p.1 = cid :=
      beq_iff_eq.mp (List.find?_some (p := fun q : AbsId × List DataTy => q.1 == cid) hf)
    exact absurd (hbeq ▸ hp) (h p.2)

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem find?_muts_none_dg {ℓ : Loan} {muts : List RetMutLeafDag}
    (h : ℓ ∉ muts.map RetMutLeafDag.ℓ_out) :
    muts.find? (fun m => m.ℓ_out == ℓ) = none := by
  rw [List.find?_eq_none]
  intro m hm hbeq
  simp only [beq_iff_eq] at hbeq
  exact h (hbeq ▸ List.mem_map_of_mem hm)

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem find?_muts_eq_some_dg {m : RetMutLeafDag} {muts : List RetMutLeafDag}
    (hnd : (muts.map RetMutLeafDag.ℓ_out).Nodup) (hm : m ∈ muts) :
    muts.find? (fun m' => m'.ℓ_out == m.ℓ_out) = some m := by
  induction muts with
  | nil => cases hm
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hm with rfl | htl
    · simp [List.find?]
    · have hne : (x.ℓ_out == m.ℓ_out) = Bool.false :=
        beq_false_of_ne fun heq => hnd.1 (heq ▸ List.mem_map_of_mem htl)
      simpa [List.find?, hne] using ih hnd.2 htl

/-- Extend `NestedResCtx` for a Stage 2b general DAG call (`callSymbolicDag`), installing
    concrete `resBor`, `resLoan`, `remAbs`, `outerChildEdge`, `outlEdge`, `remAbsShr`,
    `outerChildEdgeShr`, and `outlEdgeShr` across `pipeIds`, `absIds`, `inBorLoans`, and `muts`. -/
def callDagCtxExt
    (ctx : NestedResCtx GF)
    (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF)
    (resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF)
    (remAbs : RegionVar → List DataVal → IProp GF)
    (outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF)
    (outlEdge : RegionVar → RegionVar → List DataVal → IProp GF)
    (remAbsShr : RegionVar → IProp GF)
    (outerChildEdgeShr : RegionVar → RegionVar → IProp GF)
    (outlEdgeShr : RegionVar → RegionVar → IProp GF)
    (L' : Loan → LLBC.Loan)
    (fd : FunDecl) (absIds pipeIds : List AbsId)
    (dirBorLoans nestEmpLoans : List Loan) (muts : List RetMutLeafDag) : NestedResCtx GF :=
  let paramTys := fd.params.map Prod.snd
  let nestedInner := fd.nestedInnerRegionsDag
  let outerOf := outerRegionsOfInnerDagTys paramTys fd.retTy
  let outlChildren := outlivesChildrenFor fd.regions nestedInner outerOf fd.outlives
  let mainPairs := absIds.zip fd.regions
  let pipePairs := pipeIds.zip nestedInner
  { resBor := fun ℓ =>
      if dirBorLoans.contains ℓ then resBor (L' ℓ)
      else if nestEmpLoans.contains ℓ then (fun _ _ => iprop(emp))
      else ctx.resBor ℓ
    resLoan := fun ℓ =>
      match muts.find? (fun m => m.ℓ_out == ℓ) with
      | some m => resLoan m.ℓ_pl
      | none => ctx.resLoan ℓ
    remAbs := fun aid cid v =>
      match pipePairs.find? (fun p => p.1 == aid) with
      | some (_, r) =>
        if cid == (lookupDagAbsId? mainPairs r |>.getD 0) then remAbs r v else iprop(emp)
      | none =>
        match mainPairs.find? (fun p => p.1 == aid) with
        | some (_, ρ) =>
          match pipePairs.find? (fun p => p.1 == cid) with
          | some (_, r_in) => outerChildEdge ρ r_in v
          | none =>
            match mainPairs.find? (fun p => p.1 == cid) with
            | some (_, r_long) => outlEdge ρ r_long v
            | none => iprop(emp)
        | none => ctx.remAbs aid cid v
    remAbsShr := fun aid cid =>
      match pipePairs.find? (fun p => p.1 == aid) with
      | some (_, r) =>
        if cid == (lookupDagAbsId? mainPairs r |>.getD 0) then remAbsShr r else iprop(emp)
      | none =>
        match mainPairs.find? (fun p => p.1 == aid) with
        | some (_, ρ) =>
          match pipePairs.find? (fun p => p.1 == cid) with
          | some (_, r_in) => outerChildEdgeShr ρ r_in
          | none =>
            match mainPairs.find? (fun p => p.1 == cid) with
            | some (_, r_long) => outlEdgeShr ρ r_long
            | none => iprop(emp)
        | none => ctx.remAbsShr aid cid
    consumers := fun aid =>
      match pipePairs.find? (fun p => p.1 == aid) with
      | some (_, r) => [lookupDagAbsId? mainPairs r |>.getD 0]
      | none =>
        match mainPairs.find? (fun p => p.1 == aid) with
        | some (_, ρ) =>
          ((nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap
            (lookupDagAbsId? pipePairs)) ++
          ((fd.regions.filter (fun r_long => (outlChildren r_long).contains ρ)).filterMap
            (lookupDagAbsId? mainPairs))
        | none => ctx.consumers aid
    edgeChildTys := fun aid cid =>
      match pipePairs.find? (fun p => p.1 == aid) with
      | some (_, r) =>
        if cid == (lookupDagAbsId? mainPairs r |>.getD 0) then fd.remSlotTysFor r else []
      | none =>
        match mainPairs.find? (fun p => p.1 == aid) with
        | some (_, ρ) =>
          match pipePairs.find? (fun p => p.1 == cid) with
          | some (_, r_in) =>
            if (outerOf r_in).contains ρ then fd.dagOuterEdgeDataTysAt ρ r_in else []
          | none =>
            match mainPairs.find? (fun p => p.1 == cid) with
            | some (_, r_long) =>
              if (outlChildren r_long).contains ρ then fd.remEdgeSlotTysFor ρ r_long else []
            | none => []
        | none => ctx.edgeChildTys aid cid
    loanChildSlot? := ctx.loanChildSlot? }

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem universalNestedCtxWF_callDagCtxExt
    {ctx : NestedResCtx GF} (hWF : UniversalNestedCtxWF ctx)
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    (remAbs : RegionVar → List DataVal → IProp GF)
    (outerChildEdge outlEdge : RegionVar → RegionVar → List DataVal → IProp GF)
    (remAbsShr : RegionVar → IProp GF)
    (outerChildEdgeShr outlEdgeShr : RegionVar → RegionVar → IProp GF)
    (L' : Loan → LLBC.Loan)
    (fd : FunDecl) (absIds pipeIds : List AbsId)
    (dirBorLoans nestEmpLoans : List Loan) (muts : List RetMutLeafDag)
    (hresLoan_indep : ∀ ℓ v shr hv₁ hv₂, resLoan ℓ v shr hv₁ ⊢ resLoan ℓ v shr hv₂)
    (hresLoan_dup : ∀ ℓ v shr hv, resLoan ℓ v shr hv ⊢ resLoan ℓ v shr hv ∗ resLoan ℓ v shr hv)
    (hresBor_dup : ∀ ℓ v shr, resBor ℓ v shr ⊢ resBor ℓ v shr ∗ resBor ℓ v shr) :
    UniversalNestedCtxWF (callDagCtxExt ctx resBor resLoan remAbs outerChildEdge outlEdge
      remAbsShr outerChildEdgeShr outlEdgeShr L' fd absIds pipeIds dirBorLoans nestEmpLoans muts) := by
  refine ⟨hWF.loanChildSlot_isChildOut, ?_, ?_, ?_⟩
  · intro ℓ v shr hv₁ hv₂
    dsimp only [callDagCtxExt]
    cases muts.find? (fun m => m.ℓ_out == ℓ) with
    | some m => exact hresLoan_indep m.ℓ_pl v shr hv₁ hv₂
    | none => exact hWF.hresLoan_indep ℓ v shr hv₁ hv₂
  · intro ℓ v shr hv
    dsimp only [callDagCtxExt]
    cases muts.find? (fun m => m.ℓ_out == ℓ) with
    | some m => exact hresLoan_dup m.ℓ_pl v shr hv
    | none => exact hWF.hresLoan_dup ℓ v shr hv
  · intro ℓ v shr
    dsimp only [callDagCtxExt]
    by_cases hc : dirBorLoans.contains ℓ = Bool.true
    · simp only [hc, ↓reduceIte]; exact hresBor_dup (L' ℓ) v shr
    · by_cases hn : nestEmpLoans.contains ℓ = Bool.true
      · simp only [hc, hn, Bool.false_eq_true, ↓reduceIte]
        iintro _; ipureintro; trivial
      · simp only [hc, hn, Bool.false_eq_true, ↓reduceIte]; exact hWF.hresBor_dup ℓ v shr

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem dag_ctx_old
    {Ω₀ Ω_n : State} {args : List Operand} {argVals : List Val}
    {fd : FunDecl} {absIds pipeIds : List AbsId}
    {muts : List RetMutLeafDag} {ctx : NestedResCtx GF}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {outerChildEdge outlEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {outerChildEdgeShr outlEdgeShr : RegionVar → RegionVar → IProp GF}
    {L' : Loan → LLBC.Loan} {dirBorLoans nestEmpLoans : List Loan}
    (hΩ₀ : PartialStateWF Ω₀) (hwaits₀ : Ω₀.WaitsOnWF) (hpend₀ : Ω₀.PendingProjWF)
    (hargs : EvalArgs .llbcSharp Ω₀ args argVals Ω_n)
    (hfresh_ids : ∀ id ∈ absIds ++ pipeIds, Ω_n.FreshAbsId id)
    (hinBor_pos : ∀ ℓ ∈ dirBorLoans ++ nestEmpLoans, 1 ≤ (argVals.map (Val.countBorrowMut ℓ)).sum)
    (hm_fresh : ∀ m ∈ muts, Ω_n.FreshLoan m.ℓ_out) :
    let ctx' := callDagCtxExt ctx resBor resLoan remAbs outerChildEdge outlEdge
      remAbsShr outerChildEdgeShr outlEdgeShr L' fd absIds pipeIds dirBorLoans nestEmpLoans muts
    ∀ A ∈ Ω_n.abs,
      (∀ ℓ τ, (ℓ, τ) ∈ regionAbsBorrowMutTys A → isNestedMutSlot τ = Bool.true →
        ctx'.resBor ℓ = ctx.resBor ℓ) ∧
      (∀ ℓ τ R, .pendingProjLoans ℓ τ R ∈ A.projs → ctx'.resBor ℓ = ctx.resBor ℓ) ∧
      (∀ ℓ τ, (ℓ, τ) ∈ regionAbsLoanMutTys A → isNestedMutSlot τ = Bool.true →
        ctx'.resLoan ℓ = ctx.resLoan ℓ) ∧
      (∀ ℓ τ R, .pendingProjBorrows ℓ τ R ∈ A.projs →
        ctx'.resLoan ℓ = ctx.resLoan ℓ ∧ ctx'.loanChildSlot? ℓ = ctx.loanChildSlot? ℓ) ∧
      ctx'.consumers A.absId = ctx.consumers A.absId ∧
      (∀ cid, ctx'.edgeChildTys A.absId cid = ctx.edgeChildTys A.absId cid) ∧
      (∀ pid ∈ A.waitsOn, ctx'.edgeChildTys pid A.absId = ctx.edgeChildTys pid A.absId) ∧
      (∀ cid ∈ ctx.consumers A.absId, ∀ v, ctx'.remAbs A.absId cid v = ctx.remAbs A.absId cid v) ∧
      (∀ pid ∈ A.waitsOn, ∀ v, ctx'.remAbs pid A.absId v = ctx.remAbs pid A.absId v) ∧
      (∀ cid ∈ ctx.consumers A.absId, ctx'.remAbsShr A.absId cid = ctx.remAbsShr A.absId cid) ∧
      (∀ pid ∈ A.waitsOn, ctx'.remAbsShr pid A.absId = ctx.remAbsShr pid A.absId) := by
  intro ctx' A hA
  have hΩ_n_abs_eq : Ω_n.abs = Ω₀.abs := evalArgs_abs_eq_dg hargs
  have hwaits_n : Ω_n.WaitsOnWF := ⟨fun C hC w hw => by
    obtain ⟨B, hB, rfl⟩ := hwaits₀.targets_exist C (hΩ_n_abs_eq ▸ hC) w hw
    exact ⟨B, hΩ_n_abs_eq ▸ hB, rfl⟩,
    fun C hC => hwaits₀.irrefl C (hΩ_n_abs_eq ▸ hC),
    fun C hC => hwaits₀.nodup C (hΩ_n_abs_eq ▸ hC),
    let ⟨rank, hrk⟩ := hwaits₀.acyclic; ⟨rank, fun C hC w hw => hrk C (hΩ_n_abs_eq ▸ hC) w hw⟩⟩
  have hpend_n : Ω_n.PendingProjWF := EvalArgs.preserves_pendingProjWF_nl hargs hpend₀
  have hnot_aid : A.absId ∉ absIds ++ pipeIds := fun hm =>
    hfresh_ids A.absId hm ⟨A, hA, rfl⟩
  have hnot_aid_a : A.absId ∉ absIds := fun hm => hnot_aid (List.mem_append_left _ hm)
  have hnot_aid_p : A.absId ∉ pipeIds := fun hm => hnot_aid (List.mem_append_right _ hm)
  have hnot_cid : ∀ cid ∈ A.waitsOn, cid ∉ absIds ++ pipeIds := fun cid hcid hm => by
    obtain ⟨B, hB, rfl⟩ := hwaits_n.targets_exist A hA cid hcid
    exact hfresh_ids B.absId hm ⟨B, hB, rfl⟩
  have hnot_inBor_abs_bor : ∀ ℓ τ, (ℓ, τ) ∈ regionAbsBorrowMutTys A →
      ℓ ∉ dirBorLoans ∧ ℓ ∉ nestEmpLoans := fun ℓ τ hbm => by
    have hnot_app : ℓ ∉ dirBorLoans ++ nestEmpLoans := fun hm => by
      have hpos := hinBor_pos ℓ hm
      rcases (EvalArgs.borrowMut_inv_cw_nl hΩ₀ hargs ℓ).1 with ⟨hz, _⟩ | ⟨_, hz⟩
      · obtain ⟨w, hw, hwm⟩ := List.mem_flatMap.mp hbm
        have h1 : 1 ≤ w.countBorrowMut ℓ := activeBorrowMutTys_countBorrowMut_pos_dg hwm
        have h0 := absSumCnt_mem_eq_zero_dg hz.2 A hA w hw
        omega
      · omega
    exact ⟨fun h => hnot_app (List.mem_append_left _ h), fun h => hnot_app (List.mem_append_right _ h)⟩
  have hnot_inBor_pend : ∀ ℓ τ R, .pendingProjLoans ℓ τ R ∈ A.projs →
      ℓ ∉ dirBorLoans ∧ ℓ ∉ nestEmpLoans := fun ℓ τ R hp => by
    have hnot_app : ℓ ∉ dirBorLoans ++ nestEmpLoans := fun hm => by
      have hpos := hinBor_pos ℓ hm
      rcases (EvalArgs.borrowMut_inv_cw_nl hΩ₀ hargs ℓ).1 with ⟨hz, _⟩ | ⟨_, hz⟩
      · exact pendingProjWF_no_pendingProjLoans_of_isZero_dg hpend_n hz A hA τ R hp
      · omega
    exact ⟨fun h => hnot_app (List.mem_append_left _ h), fun h => hnot_app (List.mem_append_right _ h)⟩
  have hnot_muts_loan : ∀ ℓ τ, (ℓ, τ) ∈ regionAbsLoanMutTys A → ℓ ∉ muts.map RetMutLeafDag.ℓ_out :=
    fun ℓ τ hlm hm => by
      obtain ⟨m, hm_m, rfl⟩ := List.mem_map.mp hm
      exact hm_fresh m hm_m (State.containsLoan_of_containsLoanMut
        (.inr ⟨A, hA, regionAbsLoanMutTys_containsLoan_dg hlm⟩))
  have hnot_muts_pend : ∀ ℓ τ R, .pendingProjBorrows ℓ τ R ∈ A.projs → ℓ ∉ muts.map RetMutLeafDag.ℓ_out :=
    fun ℓ τ R hp hm => by
      obtain ⟨m, hm_m, rfl⟩ := List.mem_map.mp hm
      exact pendingProjWF_no_pendingProjBorrows_of_freshLoan_dg hpend_n (hm_fresh m hm_m) A hA τ R hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ τ hbm _; dsimp only [ctx', callDagCtxExt]
    have hnb := hnot_inBor_abs_bor ℓ τ hbm
    simp [hnb.1, hnb.2]
  · intro ℓ τ R hp; dsimp only [ctx', callDagCtxExt]
    have hnb := hnot_inBor_pend ℓ τ R hp
    simp [hnb.1, hnb.2]
  · intro ℓ τ hlm _; dsimp only [ctx', callDagCtxExt]
    rw [find?_muts_none_dg (hnot_muts_loan ℓ τ hlm)]
  · intro ℓ τ R hp; dsimp only [ctx', callDagCtxExt]
    rw [find?_muts_none_dg (hnot_muts_pend ℓ τ R hp)]; exact ⟨rfl, rfl⟩
  · dsimp only [ctx', callDagCtxExt]
    rw [find?_zip_fst_none_dg hnot_aid_p, find?_zip_fst_none_dg hnot_aid_a]
  · intro cid; dsimp only [ctx', callDagCtxExt]
    rw [find?_zip_fst_none_dg hnot_aid_p, find?_zip_fst_none_dg hnot_aid_a]
  · intro pid hpid; dsimp only [ctx', callDagCtxExt]
    have hna := hnot_cid pid hpid
    rw [find?_zip_fst_none_dg fun hm => hna (List.mem_append_right _ hm),
      find?_zip_fst_none_dg fun hm => hna (List.mem_append_left _ hm)]
  · intro cid _ v; dsimp only [ctx', callDagCtxExt]
    rw [find?_zip_fst_none_dg hnot_aid_p, find?_zip_fst_none_dg hnot_aid_a]
  · intro pid hpid v; dsimp only [ctx', callDagCtxExt]
    have hna := hnot_cid pid hpid
    rw [find?_zip_fst_none_dg fun hm => hna (List.mem_append_right _ hm),
      find?_zip_fst_none_dg fun hm => hna (List.mem_append_left _ hm)]
  · intro cid _; dsimp only [ctx', callDagCtxExt]
    rw [find?_zip_fst_none_dg hnot_aid_p, find?_zip_fst_none_dg hnot_aid_a]
  · intro pid hpid; dsimp only [ctx', callDagCtxExt]
    have hna := hnot_cid pid hpid
    rw [find?_zip_fst_none_dg fun hm => hna (List.mem_append_right _ hm),
      find?_zip_fst_none_dg fun hm => hna (List.mem_append_left _ hm)]

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem dag_hdag_As
    {fd : FunDecl} {absIds pipeIds : List AbsId}
    {pipeVals : RegionVar → List Val} {pipeProjs : RegionVar → List AbsProj}
    {mainVals : RegionVar → List Val} {mainProjs : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys outlEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool}
    {ctx : NestedResCtx GF}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {outerChildEdge outlEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {outerChildEdgeShr outlEdgeShr : RegionVar → RegionVar → IProp GF}
    {L' : Loan → LLBC.Loan} {dirBorLoans nestEmpLoans : List Loan} {muts : List RetMutLeafDag}
    (hndR : fd.regions.Nodup) (hsub : ∀ r ∈ fd.nestedInnerRegionsDag, r ∈ fd.regions)
    (hndNI : fd.nestedInnerRegionsDag.Nodup)
    (hlenA : absIds.length = fd.regions.length)
    (hlenP : pipeIds.length = fd.nestedInnerRegionsDag.length)
    (hnd_ids : (absIds ++ pipeIds).Nodup)
    (hedge_call :
      (buildDagAbsList fd.regions fd.nestedInnerRegionsDag absIds pipeIds
        (outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy) fd.outlives
        pipeVals pipeProjs mainVals mainProjs
        pipeChildTys outerEdgeTys outlEdgeTys noPureShr).map
        (fun A => A.edgeOutTys.map Prod.snd) =
      fd.callExpectedEdgeTysDag) :
    let outerOf := outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy
    let As := buildDagAbsList fd.regions fd.nestedInnerRegionsDag absIds pipeIds outerOf fd.outlives
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlEdgeTys
      noPureShr
    let ctx' := callDagCtxExt ctx resBor resLoan remAbs outerChildEdge outlEdge
      remAbsShr outerChildEdgeShr outlEdgeShr L' fd absIds pipeIds dirBorLoans nestEmpLoans muts
    ∀ B ∈ As,
      (ctx'.consumers B.absId).Nodup ∧
      (∀ cid, cid ∈ ctx'.consumers B.absId ↔ ∃ C ∈ As, C.absId = cid ∧ B.absId ∈ C.waitsOn) ∧
      (∀ cid, ctx'.edgeChildTys B.absId cid = B.edgeOutTysFor cid) ∧
      ctx'.consumers B.absId = B.consumers := by
  intro outerOf As ctx' B hB
  have hndA : absIds.Nodup := (List.nodup_append.mp hnd_ids).1
  have hndP : pipeIds.Nodup := (List.nodup_append.mp hnd_ids).2.1
  have hdisj := (List.nodup_append.mp hnd_ids).2.2
  have hedge_call' :
      (buildDagAbsList fd.regions fd.nestedInnerRegionsDag absIds pipeIds
        (outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy) fd.outlives
        pipeVals pipeProjs mainVals mainProjs
        pipeChildTys outerEdgeTys outlEdgeTys (fd.hasMutSignature || !fd.isPureShrCallee)).map
        (fun A => A.edgeOutTys.map Prod.snd) =
      fd.callExpectedEdgeTysDag := by
    rw [← hedge_call]; dsimp only [buildDagAbsList]; rw [List.map_flatMap, List.map_flatMap]
    congr 1; funext ρ; split <;> rfl
  obtain ⟨hpipe_eq, houter_eq, houtl_eq⟩ :=
    buildDagAbsList_edgeOutTys_eq_of_hedge_call hlenA hlenP hedge_call'
  have hmatch := buildDagAbsList_consumers_match_waitsOn
    (outerOf := outerOf) (outlives := fd.outlives)
    (pipeVals := pipeVals) (pipeProjs := pipeProjs) (mainVals := mainVals) (mainProjs := mainProjs)
    (pipeChildTys := pipeChildTys) (outerEdgeTys := outerEdgeTys) (outlivesEdgeTys := outlEdgeTys)
    (noPureShr := noPureShr) hlenA hlenP hnd_ids hndR hndNI hsub
  have hcons_nd_B : B.consumers.Nodup := buildDagAbsList_consumers_nodup hlenA hlenP hnd_ids hndR hndNI hB
  have hcons_eq : ctx'.consumers B.absId = B.consumers := by
    rcases buildDagAbsList_mem_cases hB with ⟨r, _, hni, rfl⟩ | ⟨ρ, _, rfl⟩
    · have hfind_p := find?_zip_fst_eq_of_mem_dg hndP hndNI hlenP hni
      dsimp only [ctx', callDagCtxExt, RegionAbs.consumers]
      rw [hfind_p]; rfl
    · have haid_mem : (lookupDagAbsId? (absIds.zip fd.regions) ρ).getD 0 ∈ absIds :=
        lookupDagAbsId?_getD_mem hlenA hndR (by assumption)
      have haid_np : (lookupDagAbsId? (absIds.zip fd.regions) ρ).getD 0 ∉ pipeIds := fun hm =>
        hdisj _ haid_mem _ hm rfl
      have hfind_p := find?_zip_fst_none_dg (ys := fd.nestedInnerRegionsDag) haid_np
      have hfind_m := find?_zip_fst_eq_of_mem_dg hndA hndR hlenA (by assumption)
      have hmap_nest :
          ((fd.nestedInnerRegionsDag.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap
            (lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag))) =
          ((fd.nestedInnerRegionsDag.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap fun r_in =>
            (lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) r_in).map fun id_pipe =>
              (id_pipe, outerEdgeTys ρ r_in)).map Prod.fst := by
        induction (fd.nestedInnerRegionsDag.filter (fun r_in => (outerOf r_in).contains ρ)) with
        | nil => rfl
        | cons x xs ih =>
          dsimp only [List.filterMap_cons]
          cases hlk : lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) x with
          | none => simp [ih]
          | some id_p => simp [ih]
      have hmap_outl :
          ((fd.regions.filter (fun r_long =>
            (outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag outerOf fd.outlives r_long).contains ρ)).filterMap
            (lookupDagAbsId? (absIds.zip fd.regions))) =
          ((fd.regions.filter (fun r_long =>
            (outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag outerOf fd.outlives r_long).contains ρ)).filterMap
            fun r_long => (lookupDagAbsId? (absIds.zip fd.regions) r_long).map fun id_long =>
              (id_long, outlEdgeTys ρ r_long)).map Prod.fst := by
        induction (fd.regions.filter (fun r_long =>
            (outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag outerOf fd.outlives r_long).contains ρ)) with
        | nil => rfl
        | cons x xs ih =>
          dsimp only [List.filterMap_cons]
          cases hlk : lookupDagAbsId? (absIds.zip fd.regions) x with
          | none => simp [ih]
          | some id_l => simp [ih]
      dsimp only [ctx', callDagCtxExt, RegionAbs.consumers]
      rw [hfind_p, hfind_m, List.map_append, ← hmap_nest, ← hmap_outl]
  have hcons_iff : ∀ cid, cid ∈ ctx'.consumers B.absId ↔ ∃ C ∈ As, C.absId = cid ∧ B.absId ∈ C.waitsOn := by
    intro cid; rw [hcons_eq]
    constructor
    · intro hcid; exact hmatch.1 B hB cid hcid
    · rintro ⟨C, hC, rfl, hCw⟩
      obtain ⟨P, hP, hPid, hmem⟩ := hmatch.2.1 C hC B.absId hCw
      have heq := buildDagAbsList_eq_of_absId hlenA hlenP hnd_ids hndR hndNI hsub hB hP hPid.symm
      exact heq ▸ hmem
  have hedge_eq : ∀ cid, ctx'.edgeChildTys B.absId cid = B.edgeOutTysFor cid := by
    intro cid
    rcases buildDagAbsList_mem_cases hB with ⟨r, hr, hni, hBeq⟩ | ⟨ρ, hρ, hBeq⟩
    · have hid_B : B.absId = (lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) r).getD 0 := by
        rw [hBeq]
      have hfind_p := find?_zip_fst_eq_of_mem_dg hndP hndNI hlenP hni
      have hpipe_et := buildDagAbsList_edgeOutTysFor_pipe hlenA hlenP hnd_ids hndR hndNI hsub hr hni hB hid_B
      dsimp only [ctx', callDagCtxExt]
      rw [← hid_B] at hfind_p; rw [hfind_p]
      by_cases hcid : cid = (lookupDagAbsId? (absIds.zip fd.regions) r).getD 0
      · subst hcid; simp [hpipe_et.1, hpipe_eq r hni]
      · have hcf : (cid == (lookupDagAbsId? (absIds.zip fd.regions) r).getD 0) = Bool.false :=
          beq_false_of_ne hcid
        simp [hcf, hpipe_et.2 cid hcid]
    · have hid_B : B.absId = (lookupDagAbsId? (absIds.zip fd.regions) ρ).getD 0 := by
        rw [hBeq]
      have haid_mem : B.absId ∈ absIds := hid_B ▸ lookupDagAbsId?_getD_mem hlenA hndR hρ
      have haid_np : B.absId ∉ pipeIds := fun hm => hdisj _ haid_mem _ hm rfl
      have hfind_p := find?_zip_fst_none_dg (ys := fd.nestedInnerRegionsDag) haid_np
      have hfind_m := find?_zip_fst_eq_of_mem_dg hndA hndR hlenA hρ
      rw [← hid_B] at hfind_m
      dsimp only [ctx', callDagCtxExt]
      rw [hfind_p, hfind_m]
      dsimp only
      by_cases hcid_p : cid ∈ pipeIds
      · obtain ⟨r_in, hr_in, hlk_p⟩ := lookupDagAbsId?_getD_of_mem_ids hndNI hlenP hcid_p
        have hfp := (find?_zip_fst_some_iff_dg hndP hndNI hlenP).mpr ⟨hr_in, hlk_p⟩
        rw [hfp]; dsimp only
        by_cases hout : (outerOf r_in).contains ρ = Bool.true
        · dsimp only [outerOf] at hout ⊢
          simp only [hout, ↓reduceIte]
          have hout_mem := List.contains_iff_mem.mp hout
          have het := buildDagAbsList_edgeOutTysFor_outer_to_pipe hlenA hlenP hnd_ids hndR hndNI hsub
            hρ hr_in hout_mem hB hid_B
          rw [hlk_p] at het
          exact (houter_eq ρ hρ r_in hr_in hout_mem).symm.trans het.symm
        · have hout_f : (outerOf r_in).contains ρ = Bool.false := Bool.eq_false_iff.mpr hout
          dsimp only [outerOf] at hout_f ⊢
          simp only [hout_f, Bool.false_eq_true, ↓reduceIte]
          symm
          apply edgeOutTysFor_eq_nil_of_forall_not_mem
          intro tys hmem
          rw [hBeq] at hmem; dsimp only at hmem
          rcases List.mem_append.mp hmem with h1 | h2
          · obtain ⟨r', hr', hmp⟩ := List.mem_filterMap.mp h1
            have hr'f := List.mem_filter.mp hr'
            cases hlk' : lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) r' with
            | none => simp [hlk'] at hmp
            | some id' =>
              simp only [hlk', Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmp
              have heq_id : (lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) r').getD 0 =
                  (lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) r_in).getD 0 := by
                rw [hlk', hlk_p, Option.getD_some, hmp.1]
              have hr_eq := lookupDagAbsId?_getD_inj hlenP hndP hndNI hr'f.1 hr_in heq_id
              subst hr_eq; rw [hr'f.2] at hout_f; cases hout_f
          · obtain ⟨rl, _, hmp⟩ := List.mem_filterMap.mp h2
            cases hlk' : lookupDagAbsId? (absIds.zip fd.regions) rl with
            | none => simp [hlk'] at hmp
            | some id' =>
              simp only [hlk', Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmp
              have hid_mem : cid ∈ absIds := hmp.1 ▸ (by
                obtain ⟨_, haid', _, hak⟩ := (lookupDagAbsId?_some_iff hlenA hndR).mp hlk'
                exact hak ▸ List.getElem_mem (by omega))
              exact absurd rfl (hdisj _ hid_mem _ hcid_p)
      · rw [find?_zip_fst_none_dg (ys := fd.nestedInnerRegionsDag) hcid_p]
        by_cases hcid_a : cid ∈ absIds
        · obtain ⟨r_long, hr_long, hlk_a⟩ := lookupDagAbsId?_getD_of_mem_ids hndR hlenA hcid_a
          have hfm := (find?_zip_fst_some_iff_dg hndA hndR hlenA).mpr ⟨hr_long, hlk_a⟩
          rw [hfm]; dsimp only
          let outlCh := outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag outerOf fd.outlives
          by_cases hch : (outlCh r_long).contains ρ = Bool.true
          · dsimp only [outlCh, outerOf] at hch ⊢
            simp only [hch, ↓reduceIte]
            have hch_mem := List.contains_iff_mem.mp hch
            have het := buildDagAbsList_edgeOutTysFor_outl hlenA hlenP hnd_ids hndR hndNI hsub
              hρ hr_long hch_mem hB hid_B
            rw [hlk_a] at het
            exact (houtl_eq ρ hρ r_long hr_long hch_mem).symm.trans het.symm
          · have hch_f : (outlCh r_long).contains ρ = Bool.false := Bool.eq_false_iff.mpr hch
            dsimp only [outlCh, outerOf] at hch_f ⊢
            simp only [hch_f, Bool.false_eq_true, ↓reduceIte]
            symm
            apply edgeOutTysFor_eq_nil_of_forall_not_mem
            intro tys hmem
            rw [hBeq] at hmem; dsimp only at hmem
            rcases List.mem_append.mp hmem with h1 | h2
            · obtain ⟨r', hr', hmp⟩ := List.mem_filterMap.mp h1
              cases hlk' : lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) r' with
              | none => simp [hlk'] at hmp
              | some id' =>
                simp only [hlk', Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmp
                have hid_p : cid ∈ pipeIds := hmp.1 ▸ (by
                  obtain ⟨_, haid', _, hak⟩ := (lookupDagAbsId?_some_iff hlenP hndNI).mp hlk'
                  exact hak ▸ List.getElem_mem (by omega))
                exact hcid_p hid_p
            · obtain ⟨rl, hrl, hmp⟩ := List.mem_filterMap.mp h2
              have hrlf := List.mem_filter.mp hrl
              cases hlk' : lookupDagAbsId? (absIds.zip fd.regions) rl with
              | none => simp [hlk'] at hmp
              | some id' =>
                simp only [hlk', Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmp
                have heq_id : (lookupDagAbsId? (absIds.zip fd.regions) rl).getD 0 =
                    (lookupDagAbsId? (absIds.zip fd.regions) r_long).getD 0 := by
                  rw [hlk', hlk_a, Option.getD_some, hmp.1]
                have hrl_eq := lookupDagAbsId?_getD_inj hlenA hndA hndR hrlf.1 hr_long heq_id
                subst hrl_eq; rw [hrlf.2] at hch_f; cases hch_f
        · rw [find?_zip_fst_none_dg (ys := fd.regions) hcid_a]
          symm
          apply edgeOutTysFor_eq_nil_of_forall_not_mem
          intro tys hmem
          rw [hBeq] at hmem; dsimp only at hmem
          rcases List.mem_append.mp hmem with h1 | h2
          · obtain ⟨r', _, hmp⟩ := List.mem_filterMap.mp h1
            cases hlk' : lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) r' with
            | none => simp [hlk'] at hmp
            | some id' =>
              simp only [hlk', Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmp
              have hid_p : cid ∈ pipeIds := hmp.1 ▸ (by
                obtain ⟨_, haid', _, hak⟩ := (lookupDagAbsId?_some_iff hlenP hndNI).mp hlk'
                exact hak ▸ List.getElem_mem (by omega))
              exact hcid_p hid_p
          · obtain ⟨rl, _, hmp⟩ := List.mem_filterMap.mp h2
            cases hlk' : lookupDagAbsId? (absIds.zip fd.regions) rl with
            | none => simp [hlk'] at hmp
            | some id' =>
              simp only [hlk', Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmp
              have hid_a : cid ∈ absIds := hmp.1 ▸ (by
                obtain ⟨_, haid', _, hak⟩ := (lookupDagAbsId?_some_iff hlenA hndR).mp hlk'
                exact hak ▸ List.getElem_mem (by omega))
              exact hcid_a hid_a
  exact ⟨hcons_eq ▸ hcons_nd_B, hcons_iff, hedge_eq, hcons_eq⟩

/-! ### Section 2B: `ConcreteAbsInterpDagPipeG` & `ConcreteAbsInterpDagMainG` → `OwnAbsListNested` -/

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absMutBorrowOutputsNested_append_dg {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {ctx : NestedResCtx GF} :
    ∀ {slots₀ slots₁ : List (Loan × Ty)} {hvs : List DataVal},
      hvs.length = slots₀.length + slots₁.length →
      absMutBorrowOutputsNested (GF := GF) γt L ctx (slots₀ ++ slots₁) hvs ⊢
        absMutBorrowOutputsNested γt L ctx slots₀ (hvs.take slots₀.length) ∗
        absMutBorrowOutputsNested γt L ctx slots₁ (hvs.drop slots₀.length)
  | [], _, _, _ => by
    simp only [List.nil_append, List.length_nil, List.take_zero, List.drop_zero, absMutBorrowOutputsNested]
    iintro H; isplitl []; · ipureintro; trivial
    · iexact H
  | (ℓ, τ) :: rest, slots₁, hv :: hvs, hlen => by
    have hlen' : hvs.length = rest.length + slots₁.length := by
      simp only [List.length_cons] at hlen; omega
    have ih := absMutBorrowOutputsNested_append_dg (γt := γt) (L := L) (ctx := ctx)
      (slots₀ := rest) (slots₁ := slots₁) (hvs := hvs) hlen'
    simp only [List.length_cons, List.take_succ_cons, List.drop_succ_cons]
    dsimp only [List.cons_append, absMutBorrowOutputsNested]
    cases isNestedMutSlot τ with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      iintro ⟨Hhd, Htl⟩
      icases ih $$ Htl with ⟨Ht0, Ht1⟩
      isplitl [Hhd Ht0]; · iframe Hhd Ht0
      · iexact Ht1
    | true =>
      simp only [↓reduceIte]
      iintro ⟨Hhd, Htl⟩
      icases ih $$ Htl with ⟨Ht0, Ht1⟩
      isplitl [Hhd Ht0]; · iframe Hhd Ht0
      · iexact Ht1
  | _ :: _, _, [], hlen => by simp only [List.length_nil, List.length_cons] at hlen; omega

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absMutBorrowOutputsNested_append_mpr_dg {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {ctx : NestedResCtx GF} :
    ∀ {slots₀ slots₁ : List (Loan × Ty)} {hvs : List DataVal},
      hvs.length = slots₀.length + slots₁.length →
      absMutBorrowOutputsNested (GF := GF) γt L ctx slots₀ (hvs.take slots₀.length) ∗
        absMutBorrowOutputsNested γt L ctx slots₁ (hvs.drop slots₀.length) ⊢
        absMutBorrowOutputsNested γt L ctx (slots₀ ++ slots₁) hvs
  | [], _, _, _ => by
    simp only [List.nil_append, List.length_nil, List.take_zero, List.drop_zero, absMutBorrowOutputsNested]
    iintro ⟨_, H⟩; iexact H
  | (ℓ, τ) :: rest, slots₁, hv :: hvs, hlen => by
    have hlen' : hvs.length = rest.length + slots₁.length := by
      simp only [List.length_cons] at hlen; omega
    have ih := absMutBorrowOutputsNested_append_mpr_dg (γt := γt) (L := L) (ctx := ctx)
      (slots₀ := rest) (slots₁ := slots₁) (hvs := hvs) hlen'
    simp only [List.length_cons, List.take_succ_cons, List.drop_succ_cons]
    dsimp only [List.cons_append, absMutBorrowOutputsNested]
    cases isNestedMutSlot τ with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      iintro ⟨⟨Hhd, Ht0⟩, Ht1⟩
      isplitl [Hhd]; · iexact Hhd
      · iapply ih; iframe Ht0 Ht1
    | true =>
      simp only [↓reduceIte]
      iintro ⟨⟨Hhd, Ht0⟩, Ht1⟩
      isplitl [Hhd]; · iexact Hhd
      · iapply ih; iframe Ht0 Ht1
  | _ :: _, _, [], hlen => by simp only [List.length_nil, List.length_cons] at hlen; omega

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem concreteAbsMutOutputsDag_to_absMutBorrowOutputsNested {γt : LLBC.ThreadId}
    {L' : Loan → LLBC.Loan} {ctx' : NestedResCtx GF}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF} :
    ∀ {kps : List (LLBC.Loan × Ty)} {sls : List (Loan × Ty)} {hvs : List DataVal},
      List.Forall₂ (fun kp sl => kp.1 = L' sl.1 ∧ kp.2 = sl.2) kps sls →
      (∀ sl ∈ sls, isNestedMutSlot sl.2 = Bool.true → ctx'.resBor sl.1 = resBor (L' sl.1)) →
      concreteAbsMutOutputsDag (GF := GF) γt resBor kps hvs ⊢
        absMutBorrowOutputsNested (GF := GF) γt L' ctx' sls hvs
  | [], [], [], .nil, _ => .rfl
  | [], [], _ :: _, .nil, _ | _ :: _, _ :: _, [], .cons _ _, _ => by
    dsimp only [concreteAbsMutOutputsDag, absMutBorrowOutputsNested]
    iintro H; iexfalso; iexact H
  | (ℓ_pl, τ_kp) :: kps, (ℓ_out, τ) :: sls, hv :: hvs, .cons ⟨hL, hτ⟩ hrest, hres => by
    dsimp only at hL hτ
    have ih := concreteAbsMutOutputsDag_to_absMutBorrowOutputsNested (γt := γt) (L' := L')
      (ctx' := ctx') (resBor := resBor) (hvs := hvs) hrest
      fun q hq hn => hres q (List.mem_cons_of_mem _ hq) hn
    dsimp only [concreteAbsMutOutputsDag, absMutBorrowOutputsNested]
    rw [hτ]
    cases hn : isNestedMutSlot τ with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, hL]
      exact BI.sep_mono .rfl ih
    | true =>
      have hres0 := hres (ℓ_out, τ) List.mem_cons_self hn
      simp only [↓reduceIte, hL, hres0]
      exact BI.sep_mono .rfl ih

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absNestedLoanResiduals_dag_lift {ctx' : NestedResCtx GF}
    {L' : Loan → LLBC.Loan}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF} :
    ∀ {sls : List (Loan × Ty)} {kps : List (LLBC.Loan × Ty)} {hvs : List DataVal}
      {nestedIns : List (LLBC.Val × ShrList)},
      List.Forall₂ (fun a b => L' a.1 = b.1 ∧ a.2 = b.2) sls kps →
      (∀ a ∈ sls, isNestedMutSlot a.2 = Bool.true → ctx'.resLoan a.1 = resLoan (L' a.1)) →
      absNestedLoanResiduals (GF := GF) (mkConcreteDagResCtx resBor resLoan) kps hvs nestedIns ⊢
        absNestedLoanResiduals ctx' sls hvs nestedIns
  | [], [], [], [], .nil, _ => .rfl
  | [], [], [], _ :: _, .nil, _ | [], [], _ :: _, _, .nil, _
  | _ :: _, _ :: _, [], _, .cons _ _, _ => by
    dsimp only [absNestedLoanResiduals]
    iintro H; iexfalso; iexact H
  | (ℓ_out, τ) :: sls, (ℓ_pl, τ_kp) :: kps, hv :: hvs, nestedIns, .cons ⟨hL, hτ⟩ hrest, hres => by
    dsimp only at hL hτ
    have ih := fun ns => absNestedLoanResiduals_dag_lift (ctx' := ctx') (L' := L')
      (resBor := resBor) (resLoan := resLoan) (hvs := hvs) (nestedIns := ns) hrest
      (fun q hq hn => hres q (List.mem_cons_of_mem _ hq) hn)
    dsimp only [absNestedLoanResiduals]
    rw [← hτ]
    cases hn : isNestedMutSlot τ with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih nestedIns
    | true =>
      have hres0 : ctx'.resLoan ℓ_out = resLoan (L' ℓ_out) := hres (ℓ_out, τ) List.mem_cons_self hn
      simp only [↓reduceIte]
      cases nestedIns with
      | nil => iintro H; iexfalso; iexact H
      | cons nr ns =>
        dsimp only [mkConcreteDagResCtx]
        rw [hres0, ← hL]
        exact BI.sep_mono .rfl (ih ns)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absMutLoanInputsNested_map_loans_dg {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} :
    ∀ {slots₀ slots₁ : List (Loan × Ty)} {hvs : List DataVal}
      {nestedIns : List (LLBC.Val × ShrList)},
      List.Forall₂ (fun a b => L a.1 = b.1 ∧ a.2 = b.2) slots₀ slots₁ →
      absMutLoanInputsNested (GF := GF) γt L slots₀ hvs nestedIns =
        absMutLoanInputsNested γt id slots₁ hvs nestedIns
  | [], [], [], [], .nil => rfl
  | [], [], [], _ :: _, .nil | [], [], _ :: _, _, .nil
  | _ :: _, _ :: _, [], _, .cons _ _ => by cases ‹_› <;> rfl
  | (ℓ₀, τ₀) :: sls₀, (ℓ₁, τ₁) :: sls₁, hv :: hvs, nestedIns, .cons ⟨hL, hτ⟩ htl => by
    subst hτ
    dsimp only [absMutLoanInputsNested]
    cases hn : isNestedMutSlot τ₀ with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, hL, id_eq]
      rw [absMutLoanInputsNested_map_loans_dg htl]
    | true =>
      simp only [↓reduceIte]
      cases nestedIns with
      | nil => rfl
      | cons nr ns =>
        dsimp only
        rw [hL, absMutLoanInputsNested_map_loans_dg htl]; rfl

omit [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem concreteChildEdgesOut_append_dg
    (edge : RegionVar → RegionVar → List DataVal → IProp GF) (prod : RegionVar) :
    ∀ {t₁ t₂ : List (RegionVar × Nat)} {cvs : List DataVal},
      cvs.length = (t₁.map Prod.snd).sum + (t₂.map Prod.snd).sum →
      concreteChildEdgesOut (GF := GF) edge prod t₁ (cvs.take (t₁.map Prod.snd).sum) ∗
        concreteChildEdgesOut edge prod t₂ (cvs.drop (t₁.map Prod.snd).sum) ⊢
        concreteChildEdgesOut edge prod (t₁ ++ t₂) cvs
  | [], t₂, cvs, hlen => by
    simp only [List.map_nil, List.sum_nil, List.take_zero, List.drop_zero, List.nil_append,
      concreteChildEdgesOut]
    iintro ⟨_, H⟩; iexact H
  | (cons, n) :: rest, t₂, cvs, hlen => by
    simp only [List.map_cons, List.sum_cons] at hlen ⊢
    have hle_sum : n + (rest.map Prod.snd).sum ≤ cvs.length := by omega
    have hle_n : n ≤ cvs.length := by omega
    have hlen_tk : (cvs.take (n + (rest.map Prod.snd).sum)).length = n + (rest.map Prod.snd).sum := by
      rw [List.length_take]; omega
    have hle_tk : n ≤ (cvs.take (n + (rest.map Prod.snd).sum)).length := by omega
    have htake_eq : (cvs.take (n + (rest.map Prod.snd).sum)).take n = cvs.take n := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    have hdrop_eq : (cvs.take (n + (rest.map Prod.snd).sum)).drop n =
        (cvs.drop n).take (rest.map Prod.snd).sum := by
      rw [List.drop_take]; congr 1; omega
    have hdrop2_eq : cvs.drop (n + (rest.map Prod.snd).sum) =
        (cvs.drop n).drop (rest.map Prod.snd).sum := by
      rw [List.drop_drop, Nat.add_comm]
    dsimp only [concreteChildEdgesOut, List.cons_append]
    simp only [hle_tk, hle_n, ↓reduceIte]
    have hdrop_len : (cvs.drop n).length = (rest.map Prod.snd).sum + (t₂.map Prod.snd).sum := by
      rw [List.length_drop]; omega
    have ih := concreteChildEdgesOut_append_dg edge prod (t₁ := rest) (t₂ := t₂)
      (cvs := cvs.drop n) hdrop_len
    rw [htake_eq, hdrop_eq, hdrop2_eq]
    iintro ⟨⟨Hhd, Htl⟩, Ht2⟩
    isplitl [Hhd]; · iexact Hhd
    · iapply ih; iframe Htl Ht2

omit [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem bigSepL_append_dag_edge
    (edgeShr : RegionVar → RegionVar → IProp GF) (prod : RegionVar)
    (t₁ t₂ : List (RegionVar × Nat)) :
    ([∗list] p ∈ t₁, edgeShr prod p.1) ∗ ([∗list] p ∈ t₂, edgeShr prod p.1) ⊢
      ([∗list] p ∈ t₁ ++ t₂, edgeShr prod p.1) := by
  induction t₁ with
  | nil => simp only [bigSepL, List.nil_append]; iintro ⟨_, H⟩; iexact H
  | cons p rest ih =>
    simp only [bigSepL, List.cons_append]
    iintro ⟨⟨Hhd, Htl⟩, Ht2⟩
    isplitl [Hhd]; · iexact Hhd
    · iapply ih; iframe Htl Ht2

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjInputs_split_append_dg {γt : LLBC.ThreadId} {ctx : NestedResCtx GF}
    {ps₁ ps₂ : List AbsProj} (hvs : List DataVal)
    (hp₂ : ∀ p ∈ ps₂, p.isPendingProjLoans = Bool.false) :
    absPendingProjInputs (GF := GF) γt ctx (ps₁ ++ ps₂) hvs =
      absPendingProjInputs γt ctx ps₁ hvs := by
  induction ps₁ generalizing hvs with
  | nil =>
    simp only [List.nil_append]
    cases hvs with
    | nil =>
      induction ps₂ with
      | nil => rfl
      | cons q qs ih₂ =>
        have hq := hp₂ q List.mem_cons_self
        cases q with
        | pendingProjLoans _ _ _ => simp [AbsProj.isPendingProjLoans] at hq
        | projLoans _ _ _ | projBorrows _ _ _ =>
          dsimp only [absPendingProjInputs]
          exact ih₂ fun x hx => hp₂ x (List.mem_cons_of_mem _ hx)
        | pendingProjBorrows _ _ _ =>
          dsimp only [absPendingProjInputs]
          exact ih₂ fun x hx => hp₂ x (List.mem_cons_of_mem _ hx)
    | cons _ _ =>
      induction ps₂ with
      | nil => rfl
      | cons q qs ih₂ =>
        have hq := hp₂ q List.mem_cons_self
        cases q with
        | pendingProjLoans _ _ _ => simp [AbsProj.isPendingProjLoans] at hq
        | projLoans _ _ _ | projBorrows _ _ _ =>
          dsimp only [absPendingProjInputs]
          exact ih₂ fun x hx => hp₂ x (List.mem_cons_of_mem _ hx)
        | pendingProjBorrows _ _ _ =>
          dsimp only [absPendingProjInputs]
          exact ih₂ fun x hx => hp₂ x (List.mem_cons_of_mem _ hx)
  | cons p rest ih =>
    cases p with
    | pendingProjLoans ℓ τ R =>
      dsimp only [List.cons_append, absPendingProjInputs]
      cases hgb : giveBackDataTy? R τ with
      | none => simp only; exact congrArg (BI.sep _) (ih hvs)
      | some _ =>
        cases hvs with
        | nil => rfl
        | cons hv hvs' => simp only; exact congrArg (BI.sep _) (ih hvs')
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ =>
      dsimp only [List.cons_append, absPendingProjInputs]
      exact ih hvs

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjShrInputs_split_append_dg {γt : LLBC.ThreadId} {ctx : NestedResCtx GF}
    {ps₁ ps₂ : List AbsProj}
    (hp₂ : ∀ p ∈ ps₂, p.isPendingProjLoans = Bool.false) :
    absPendingProjShrInputs (GF := GF) γt ctx (ps₁ ++ ps₂) =
      absPendingProjShrInputs γt ctx ps₁ := by
  induction ps₁ with
  | nil =>
    simp only [List.nil_append]
    induction ps₂ with
    | nil => rfl
    | cons q qs ih₂ =>
      have hq := hp₂ q List.mem_cons_self
      cases q with
      | pendingProjLoans _ _ _ => simp [AbsProj.isPendingProjLoans] at hq
      | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ =>
        dsimp only [absPendingProjShrInputs]
        exact ih₂ fun x hx => hp₂ x (List.mem_cons_of_mem _ hx)
  | cons p rest ih =>
    cases p with
    | pendingProjLoans _ _ _ =>
      dsimp only [List.cons_append, absPendingProjShrInputs]; rw [ih]
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ =>
      dsimp only [List.cons_append, absPendingProjShrInputs]; exact ih

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjOutputs_split_append_dg {γt : LLBC.ThreadId} {M : CoPset}
    {ctx : NestedResCtx GF} {inTable : List ((SlotKey × DataTy) × DataVal)}
    {ps₁ ps₂ : List AbsProj} {hvs : List DataVal}
    (hp₁ : ∀ p ∈ ps₁, p.isPendingProjBorrows = Bool.false) :
    absPendingProjOutputs (GF := GF) γt M ctx inTable (ps₁ ++ ps₂) hvs =
      absPendingProjOutputs γt M ctx inTable ps₂ hvs := by
  induction ps₁ with
  | nil => rfl
  | cons p rest ih =>
    have hp := hp₁ p List.mem_cons_self
    cases p with
    | pendingProjBorrows _ _ _ => simp [AbsProj.isPendingProjBorrows] at hp
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ =>
      dsimp only [List.cons_append, absPendingProjOutputs]
      exact ih fun x hx => hp₁ x (List.mem_cons_of_mem _ hx)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjShrOutputs_split_append_dg {γt : LLBC.ThreadId} {M : CoPset}
    {ctx : NestedResCtx GF} {ps₁ ps₂ : List AbsProj}
    (hp₁ : ∀ p ∈ ps₁, p.isPendingProjBorrows = Bool.false) :
    absPendingProjShrOutputs (GF := GF) γt M ctx (ps₁ ++ ps₂) =
      absPendingProjShrOutputs γt M ctx ps₂ := by
  induction ps₁ with
  | nil => rfl
  | cons p rest ih =>
    have hp := hp₁ p List.mem_cons_self
    cases p with
    | pendingProjBorrows _ _ _ => simp [AbsProj.isPendingProjBorrows] at hp
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ =>
      dsimp only [List.cons_append, absPendingProjShrOutputs]
      exact ih fun x hx => hp₁ x (List.mem_cons_of_mem _ hx)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjShrInputs_to_concreteDag {γt : LLBC.ThreadId} {ctx' : NestedResCtx GF}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF} {L' : Loan → LLBC.Loan} {r : RegionVar} :
    ∀ {ps : List AbsProj} {slots : List (LLBC.Loan × Ty)},
      ps.length = slots.length →
      (∀ (p : AbsProj) (kp : LLBC.Loan × Ty), (p, kp) ∈ ps.zip slots →
        ∃ ℓ τ, p = .pendingProjLoans ℓ τ [r] ∧ kp = (L' ℓ, τ) ∧ ctx'.resBor ℓ = resBor (L' ℓ)) →
      absPendingProjShrInputs (GF := GF) γt ctx' ps ⊢
        concreteDagPendingProjShrInputs γt resBor r slots
  | [], [], _, _ => .rfl
  | [], _ :: _, hlen, _ | _ :: _, [], hlen, _ => by simp at hlen
  | p :: ps, kp :: slots, hlen, hspec => by
    obtain ⟨ℓ, τ, rfl, rfl, hrb⟩ := hspec p kp List.mem_cons_self
    have ih := absPendingProjShrInputs_to_concreteDag (γt := γt) (ctx' := ctx')
      (resBor := resBor) (L' := L') (r := r) (ps := ps) (slots := slots)
      (Nat.succ.inj hlen) (fun q k hq => hspec q k (List.mem_cons_of_mem _ hq))
    dsimp only [absPendingProjShrInputs, concreteDagPendingProjShrInputs,
      pendingProjLoanShrAtom, mkConcreteDagResCtx]
    rw [hrb]
    exact BI.sep_mono .rfl ih

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem concreteDagPendingProjShrOutputs_to_abs {γt : LLBC.ThreadId} {M : CoPset}
    {ctx' : NestedResCtx GF} {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {r : RegionVar} :
    ∀ {ms : List RetMutLeafDag},
      (∀ m ∈ ms, ctx'.resLoan m.ℓ_out = resLoan m.ℓ_pl) →
      concreteDagPendingProjShrOutputs (GF := GF) γt M resLoan r (ms.map fun m => (m.ℓ_pl, m.τ)) ⊢
        absPendingProjShrOutputs γt M ctx' (ms.map fun m => .pendingProjBorrows m.ℓ_out m.τ [r])
  | [], _ => .rfl
  | m :: ms, hrl => by
    have hm := hrl m List.mem_cons_self
    have ih := concreteDagPendingProjShrOutputs_to_abs (γt := γt) (M := M) (ctx' := ctx')
      (resLoan := resLoan) (r := r) (ms := ms)
      fun q hq => hrl q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, concreteDagPendingProjShrOutputs, absPendingProjShrOutputs,
      pendingProjBorrowShrAtom, mkConcreteDagResCtx, hm]
    exact BI.sep_mono .rfl ih

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjInputs_to_concreteDag {γt : LLBC.ThreadId} {ctx' : NestedResCtx GF}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF} {L' : Loan → LLBC.Loan} {r : RegionVar} :
    ∀ {ps : List AbsProj} {slots : List (LLBC.Loan × Ty)} {hvs : List DataVal},
      ps.length = slots.length →
      (∀ (p : AbsProj) (kp : LLBC.Loan × Ty), (p, kp) ∈ ps.zip slots →
        ∃ ℓ τ, p = .pendingProjLoans ℓ τ [r] ∧ kp = (L' ℓ, τ) ∧ ctx'.resBor ℓ = resBor (L' ℓ)) →
      absPendingProjInputs (GF := GF) γt ctx' ps hvs ⊢
        concreteDagPendingProjInputs γt resBor r slots hvs
  | [], [], [], _, _ => .rfl
  | [], [], _ :: _, _, _ => .rfl
  | [], _ :: _, _, hlen, _ | _ :: _, [], _, hlen, _ => by simp at hlen
  | p :: ps, kp :: slots, hvs, hlen, hspec => by
    obtain ⟨ℓ, τ, rfl, rfl, hrb⟩ := hspec p kp List.mem_cons_self
    dsimp only [absPendingProjInputs, concreteDagPendingProjInputs]
    change (match giveBackDataTy? [r] τ with | some _ => _ | none => _) ⊢
      (match giveBackDataTy? [r] τ with | some _ => _ | none => _)
    cases hgb : giveBackDataTy? [r] τ with
    | none =>
      have ih := absPendingProjInputs_to_concreteDag (γt := γt) (ctx' := ctx') (resBor := resBor)
        (L' := L') (r := r) (ps := ps) (slots := slots) (hvs := hvs)
        (Nat.succ.inj hlen) (fun q k hq => hspec q k (List.mem_cons_of_mem _ hq))
      dsimp only [pendingProjLoanShrAtom, mkConcreteDagResCtx]
      rw [hrb]
      exact BI.sep_mono .rfl ih
    | some _ =>
      cases hvs with
      | nil => exact .rfl
      | cons hv hvs' =>
        have ih := absPendingProjInputs_to_concreteDag (γt := γt) (ctx' := ctx') (resBor := resBor)
          (L' := L') (r := r) (ps := ps) (slots := slots) (hvs := hvs')
          (Nat.succ.inj hlen) (fun q k hq => hspec q k (List.mem_cons_of_mem _ hq))
        dsimp only [pendingProjLoanAtom, mkConcreteDagResCtx]
        rw [hrb]
        exact BI.sep_mono .rfl ih

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem concreteDagPendingProjOutputs_cons {γt : LLBC.ThreadId} {M : CoPset}
    (resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF) (r : RegionVar)
    (childHVs : List DataVal) (ℓ_pl : LLBC.Loan) (τ : Ty) (rest : List (LLBC.Loan × Ty))
    (retHVs : List DataVal) :
    concreteDagPendingProjOutputs (GF := GF) γt M resLoan r childHVs ((ℓ_pl, τ) :: rest) retHVs =
      match giveBackDataTyDag? [r] τ with
      | some _ =>
        match childHVs, retHVs with
        | hv_in :: childHVs', hv_ret :: retHVs' =>
          iprop(pendingProjBorrowAtom γt M (mkConcreteDagResCtx (fun _ _ _ => iprop(emp)) resLoan) ℓ_pl τ [r] hv_in hv_ret ∗
            concreteDagPendingProjOutputs γt M resLoan r childHVs' rest retHVs')
        | _, _ => iprop(False)
      | none =>
        iprop(pendingProjBorrowShrAtom γt M (mkConcreteDagResCtx (fun _ _ _ => iprop(emp)) resLoan) ℓ_pl τ [r] ∗
          concreteDagPendingProjOutputs γt M resLoan r childHVs rest retHVs) := by
  cases childHVs <;> cases retHVs <;> rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjOutputs_cons {γt : LLBC.ThreadId} {M : CoPset}
    (ctx' : NestedResCtx GF) (inTable : List ((SlotKey × DataTy) × DataVal))
    (ℓ : Loan) (τ : Ty) (r : RegionVar) (rest : List AbsProj) (retHVs : List DataVal) :
    absPendingProjOutputs (GF := GF) γt M ctx' inTable
        (.pendingProjBorrows ℓ τ [r] :: rest) retHVs =
      match giveBackDataTy? [r] τ with
      | some _ =>
        match retHVs with
        | hv_ret :: retHVs' =>
          iprop(pendingProjBorrowAtom γt M ctx' ℓ τ [r] (lookupPendingLoanInVal ctx' inTable ℓ τ) hv_ret ∗
            absPendingProjOutputs γt M ctx' inTable rest retHVs')
        | [] => iprop(False)
      | none =>
        iprop(pendingProjBorrowShrAtom γt M ctx' ℓ τ [r] ∗
          absPendingProjOutputs γt M ctx' inTable rest retHVs) := by
  cases retHVs <;> rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem concreteDagPendingProjOutputs_to_abs {γt : LLBC.ThreadId} {M : CoPset}
    {ctx' : NestedResCtx GF} {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {r : RegionVar} (inTable : List ((SlotKey × DataTy) × DataVal))
    (hresLoan_indep : ∀ ℓ v shr hv₁ hv₂, ctx'.resLoan ℓ v shr hv₁ ⊢ ctx'.resLoan ℓ v shr hv₂) :
    ∀ {ms : List RetMutLeafDag} {childHVs retHVs : List DataVal},
      (∀ m ∈ ms, ctx'.resLoan m.ℓ_out = resLoan m.ℓ_pl) →
      concreteDagPendingProjOutputs (GF := GF) γt M resLoan r childHVs
          (ms.map fun m => (m.ℓ_pl, m.τ)) retHVs ⊢
        absPendingProjOutputs γt M ctx' inTable
          (ms.map fun m => .pendingProjBorrows m.ℓ_out m.τ [r]) retHVs
  | [], [], [], _ => .rfl
  | [], _ :: _, [], _ | [], [], _ :: _, _ | [], _ :: _, _ :: _, _ => by
    simp [concreteDagPendingProjOutputs]; exact BI.false_elim
  | m :: ms, childHVs, retHVs, hrl => by
    have hm := hrl m List.mem_cons_self
    simp only [List.map_cons]
    rw [concreteDagPendingProjOutputs_cons, absPendingProjOutputs_cons]
    have heq : giveBackDataTy? [r] m.τ = giveBackDataTyDag? [r] m.τ := rfl
    cases hgb : giveBackDataTyDag? [r] m.τ with
    | none =>
      rw [heq, hgb]
      dsimp only [pendingProjBorrowShrAtom, mkConcreteDagResCtx]
      rw [hm]
      have ih := concreteDagPendingProjOutputs_to_abs (γt := γt) (M := M) (ctx' := ctx')
        (resLoan := resLoan) (r := r) inTable hresLoan_indep (ms := ms)
        (childHVs := childHVs) (retHVs := retHVs) fun q hq => hrl q (List.mem_cons_of_mem _ hq)
      exact BI.sep_mono .rfl ih
    | some _ =>
      rw [heq, hgb]
      dsimp only
      cases childHVs with
      | nil =>
        cases retHVs <;> exact BI.false_elim
      | cons hv_in childHVs' =>
        cases retHVs with
        | nil => exact BI.false_elim
        | cons hv_ret retHVs' =>
          have ih := concreteDagPendingProjOutputs_to_abs (γt := γt) (M := M) (ctx' := ctx')
            (resLoan := resLoan) (r := r) inTable hresLoan_indep (ms := ms)
            (childHVs := childHVs') (retHVs := retHVs') fun q hq => hrl q (List.mem_cons_of_mem _ hq)
          dsimp only [pendingProjBorrowAtom, mkConcreteDagResCtx]
          refine BI.sep_mono ?_ ih
          iintro Hatom %v_gb %shr_gb Hres
          iapply Hatom $$ %v_gb %shr_gb
          rw [← hm]
          iapply (hresLoan_indep m.ℓ_out v_gb shr_gb (lookupPendingLoanInVal ctx' inTable m.ℓ_out m.τ) hv_in)
          iexact Hres

private theorem pendingProjLoans_length_eq_dag {r : RegionVar} :
    ∀ {ps : List AbsProj} {slots : List (LLBC.Loan × Ty)},
      ps.length = slots.length →
      (∀ (p : AbsProj) (kp : LLBC.Loan × Ty), (p, kp) ∈ ps.zip slots →
        ∃ ℓ τ, p = .pendingProjLoans ℓ τ [r] ∧ kp.2 = τ) →
      (ps.filterMap AbsProj.pendingProjLoansSlotData?).length =
        (slots.filterMap fun p => giveBackDataTyDag? [r] p.2).length
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h
  | p :: ps, kp :: slots, h, hsp => by
    obtain ⟨ℓ, τ, rfl, hτ⟩ := hsp p kp List.mem_cons_self
    have ih := pendingProjLoans_length_eq_dag (r := r) (ps := ps) (slots := slots) (Nat.succ.inj h)
      fun q k hq => hsp q k (List.mem_cons_of_mem _ hq)
    simp only [List.filterMap_cons, AbsProj.pendingProjLoansSlotData?]
    rw [← hτ]
    have heq : giveBackDataTy? [r] kp.2 = giveBackDataTyDag? [r] kp.2 := rfl
    cases hgb : giveBackDataTyDag? [r] kp.2 with
    | none => simp [heq, hgb, ih]
    | some _ => simp [heq, hgb, ih]

private theorem pendingProjBorrows_length_eq_dag {r : RegionVar} :
    ∀ (ms : List RetMutLeafDag),
      ((ms.map fun m => AbsProj.pendingProjBorrows m.ℓ_out m.τ [r]).filterMap
        AbsProj.pendingProjBorrowsSlotData?).length =
      ((ms.map fun m => (m.ℓ_pl, m.τ)).filterMap fun p => giveBackDataTyDag? [r] p.2).length
  | [] => rfl
  | m :: ms => by
    have ih := pendingProjBorrows_length_eq_dag (r := r) ms
    simp only [List.map_cons, List.filterMap_cons, AbsProj.pendingProjBorrowsSlotData?]
    have heq : giveBackDataTy? [r] m.τ = giveBackDataTyDag? [r] m.τ := rfl
    cases hgb : giveBackDataTyDag? [r] m.τ with
    | none => simp only [heq, hgb]; exact ih
    | some _ => simp only [heq, hgb]; exact congrArg Nat.succ ih

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absProjShrInputs_of_isPending {γt : LLBC.ThreadId} {S_sym' : SymCtx} :
    ∀ {ps : List AbsProj}, (∀ p ∈ ps, p.isPending = Bool.true) →
      absProjShrInputs (GF := GF) γt S_sym' ps = iprop(emp)
  | [], _ => rfl
  | p :: ps, hp => by
    have h0 := hp p List.mem_cons_self
    have ih := absProjShrInputs_of_isPending (γt := γt) (S_sym' := S_sym')
      fun q hq => hp q (List.mem_cons_of_mem _ hq)
    cases p <;> simp_all [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows,
      absProjShrInputs]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absProjShrOutputs_of_isPending {γt : LLBC.ThreadId} {S_sym' : SymCtx} :
    ∀ {ps : List AbsProj}, (∀ p ∈ ps, p.isPending = Bool.true) →
      absProjShrOutputs (GF := GF) γt S_sym' ps = iprop(emp)
  | [], _ => rfl
  | p :: ps, hp => by
    have h0 := hp p List.mem_cons_self
    have ih := absProjShrOutputs_of_isPending (γt := γt) (S_sym' := S_sym')
      fun q hq => hp q (List.mem_cons_of_mem _ hq)
    cases p <;> simp_all [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows,
      absProjShrOutputs]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absProjMutInputs_of_isPending {γt : LLBC.ThreadId} {S_sym' : SymCtx} :
    ∀ {ps : List AbsProj}, (∀ p ∈ ps, p.isPending = Bool.true) →
      absProjMutInputs (GF := GF) γt S_sym' ps [] = iprop(emp)
  | [], _ => rfl
  | p :: ps, hp => by
    have h0 := hp p List.mem_cons_self
    have ih := absProjMutInputs_of_isPending (γt := γt) (S_sym' := S_sym')
      fun q hq => hp q (List.mem_cons_of_mem _ hq)
    cases p <;> simp_all [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows,
      absProjMutInputs]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absProjMutOutputs_of_isPending {γt : LLBC.ThreadId} {S_sym' : SymCtx} :
    ∀ {ps : List AbsProj}, (∀ p ∈ ps, p.isPending = Bool.true) →
      absProjMutOutputs (GF := GF) γt S_sym' ps [] = iprop(emp)
  | [], _ => rfl
  | p :: ps, hp => by
    have h0 := hp p List.mem_cons_self
    have ih := absProjMutOutputs_of_isPending (γt := γt) (S_sym' := S_sym')
      fun q hq => hp q (List.mem_cons_of_mem _ hq)
    cases p <;> simp_all [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows,
      absProjMutOutputs]

/-- Convert Stage 2b `ConcreteAbsInterpDagPipeG` into `OwnAbsEntryNested` for `pipe_r`. -/
theorem concreteAbsInterpDagPipeG_to_ownAbsEntry
    {γt : LLBC.ThreadId} {E : CoPset}
    {L' : Loan → LLBC.Loan} {S' : ShrCtx} {S_sym' : SymCtx}
    {ρ_abs : SemEnv Eff} {ctx' : NestedResCtx GF}
    {fracsReq' fracsOut' : AbsId → FracMap}
    {fd : FunDecl} {absIds pipeIds : List AbsId}
    {r : RegionVar} {A_pipe : RegionAbs}
    {P_in_r : List AbsProj} {muts : List RetMutLeafDag}
    {pendingLoansIn : List (LLBC.Loan × Ty)}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {outerChildEdgeShr : RegionVar → RegionVar → IProp GF}
    {b_pipe : BackClosure Eff} {pureShr noPureShr : Bool}
    (hCtxWF' : UniversalNestedCtxWF ctx')
    (hndR : fd.regions.Nodup)
    (hlenA : absIds.length = fd.regions.length)
    (hr_ns : r ≠ staticRegion)
    (hA_eq :
      let mainPairs := absIds.zip fd.regions
      let pipePairs := pipeIds.zip fd.nestedInnerRegionsDag
      let id_pipe := (lookupDagAbsId? pipePairs r).getD 0
      let id_main := (lookupDagAbsId? mainPairs r).getD 0
      let pipeWaits := ((fd.outerRegionsOfInnerDag r).filter (fun ρ' => fd.regions.contains ρ')).filterMap
        (lookupDagAbsId? mainPairs)
      let pendBor := muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r
      A_pipe = RegionAbs.mk id_pipe [r] [] (P_in_r ++ pendBor.map (fun m => .pendingProjBorrows m.ℓ_out m.τ [r]))
        pipeWaits [(id_main, fd.remSlotTysFor r)] noPureShr)
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → A_pipe.noPureShr = Bool.false → pureShr = Bool.true)
    (hback_p : ρ_abs.getBack A_pipe.absId = some b_pipe)
    (hqreq_pipe : fracsReq' A_pipe.absId = FracMap.empty)
    (hfout_pipe : fracsOut' A_pipe.absId = FracMap.empty)
    (hP_in_len : P_in_r.length = pendingLoansIn.length)
    (hP_in_spec : ∀ (p : AbsProj) (kp : LLBC.Loan × Ty), (p, kp) ∈ P_in_r.zip pendingLoansIn →
      ∃ ℓ τ, p = .pendingProjLoans ℓ τ [r] ∧ kp = (L' ℓ, τ) ∧ ctx'.resBor ℓ = resBor (L' ℓ))
    (hctx_resLoan : ∀ m ∈ muts, ctx'.resLoan m.ℓ_out = resLoan m.ℓ_pl)
    (hctx_cons_p : ctx'.consumers A_pipe.absId = [(lookupDagAbsId? (absIds.zip fd.regions) r).getD 0])
    (hctx_child_p : ctx'.edgeChildTys A_pipe.absId ((lookupDagAbsId? (absIds.zip fd.regions) r).getD 0) = fd.remSlotTysFor r)
    (hctx_rem_p : ∀ v, ctx'.remAbs A_pipe.absId ((lookupDagAbsId? (absIds.zip fd.regions) r).getD 0) v = remAbs r v)
    (hctx_remShr_p : ctx'.remAbsShr A_pipe.absId ((lookupDagAbsId? (absIds.zip fd.regions) r).getD 0) = remAbsShr r)
    (hctx_outer : ∀ ρ' ∈ (fd.outerRegionsOfInnerDag r).filter (fun ρ' => fd.regions.contains ρ'),
      let pid := (lookupDagAbsId? (absIds.zip fd.regions) ρ').getD 0
      ctx'.edgeChildTys pid A_pipe.absId = fd.dagOuterEdgeDataTysAt ρ' r ∧
      (∀ xs, outerChildEdge ρ' r xs ⊣⊢ ctx'.remAbs pid A_pipe.absId xs) ∧
      (outerChildEdgeShr ρ' r ⊣⊢ ctx'.remAbsShr pid A_pipe.absId)) :
    let outerParents := ((fd.outerRegionsOfInnerDag r).filter (fun ρ' => fd.regions.contains ρ')).map
      (fun ρ' => (ρ', (fd.dagOuterEdgeDataTysAt ρ' r).length))
    let pendingBorrowsOut := (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map
      (fun m => (m.ℓ_pl, m.τ))
    ConcreteAbsInterpDagPipeG (GF := GF) γt E resBor resLoan remAbs outerChildEdge
      remAbsShr outerChildEdgeShr r pendingLoansIn outerParents pendingBorrowsOut
      (fd.remSlotTysFor r).length b_pipe pureShr ⊢
      OwnAbsEntryNested γt E L' S' S_sym' ρ_abs ctx' (fracsReq' A_pipe.absId) (fracsOut' A_pipe.absId)
        A_pipe [] [] [] [] := by
  intro outerParents pendingBorrowsOut
  let mainPairs := absIds.zip fd.regions
  let pipePairs := pipeIds.zip fd.nestedInnerRegionsDag
  let id_main := (lookupDagAbsId? mainPairs r).getD 0
  let pendMut := muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r
  let P_out_r := pendMut.map fun m => AbsProj.pendingProjBorrows m.ℓ_out m.τ [r]
  have hP_in_spec' : ∀ p ∈ P_in_r, ∃ ℓ τ, p = .pendingProjLoans ℓ τ [r] := by
    intro p hp
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hp
    have hmem_z : (p, pendingLoansIn[k]'(by omega)) ∈ P_in_r.zip pendingLoansIn := by
      have hk_z : k < (P_in_r.zip pendingLoansIn).length := by rw [List.length_zip]; omega
      simpa [List.getElem_zip, hkeq] using List.getElem_mem hk_z
    obtain ⟨ℓ, τ, rfl, _⟩ := hP_in_spec p _ hmem_z
    exact ⟨ℓ, τ, rfl⟩
  have hP_in_nobor : ∀ p ∈ P_in_r, p.isPendingProjBorrows = Bool.false := by
    intro p hp; obtain ⟨ℓ, τ, rfl⟩ := hP_in_spec' p hp; rfl
  have hP_out_noloan : ∀ p ∈ P_out_r, p.isPendingProjLoans = Bool.false := by
    intro p hp; obtain ⟨m, _, rfl⟩ := List.mem_map.mp hp; rfl
  have hA_projs_eq : A_pipe.projs = P_in_r ++ P_out_r := by rw [hA_eq]
  have hA_vals_eq : A_pipe.vals = [] := by rw [hA_eq]
  have hA_waits_eq : A_pipe.waitsOn = ((fd.outerRegionsOfInnerDag r).filter (fun ρ' => fd.regions.contains ρ')).filterMap
      (lookupDagAbsId? mainPairs) := by rw [hA_eq]
  have hfa_parents_aux : ∀ (L : List RegionVar),
      (∀ ρ' ∈ L, ρ' ∈ (fd.outerRegionsOfInnerDag r).filter (fun ρ' => fd.regions.contains ρ')) →
      List.Forall₂ (fun p pid =>
        (ctx'.edgeChildTys pid A_pipe.absId).length = p.2 ∧
        ∀ xs, outerChildEdge p.1 r xs ⊣⊢ ctx'.remAbs pid A_pipe.absId xs)
        (L.map fun ρ' => (ρ', (fd.dagOuterEdgeDataTysAt ρ' r).length))
        (L.filterMap (lookupDagAbsId? mainPairs)) := by
    intro L hL
    induction L with
    | nil => exact .nil
    | cons ρ' rest ih =>
      have hρ'_mem := hL ρ' List.mem_cons_self
      have hρ'_reg : ρ' ∈ fd.regions := (List.contains_iff_mem.mp (List.mem_filter.mp hρ'_mem).2)
      obtain ⟨aid', _, hlk'⟩ := lookupDagAbsId?_mem hlenA hndR hρ'_reg
      have hget : (lookupDagAbsId? mainPairs ρ').getD 0 = aid' := by dsimp only [mainPairs]; rw [hlk']; rfl
      have hco := hctx_outer ρ' hρ'_mem
      dsimp only at hco
      rw [hget] at hco
      simp only [List.map_cons, List.filterMap_cons, mainPairs, hlk']
      exact .cons ⟨by rw [hco.1], hco.2.1⟩ (ih fun q hq => hL q (List.mem_cons_of_mem _ hq))
  have hfa_parents : List.Forall₂ (fun p pid =>
      (ctx'.edgeChildTys pid A_pipe.absId).length = p.2 ∧
      ∀ xs, outerChildEdge p.1 r xs ⊣⊢ ctx'.remAbs pid A_pipe.absId xs)
      outerParents A_pipe.waitsOn := by
    rw [hA_waits_eq]
    exact hfa_parents_aux _ fun _ h => h
  have hfa_parents_shr_aux : ∀ (L : List RegionVar),
      (∀ ρ' ∈ L, ρ' ∈ (fd.outerRegionsOfInnerDag r).filter (fun ρ' => fd.regions.contains ρ')) →
      List.Forall₂ (fun p pid => outerChildEdgeShr p.1 r ⊣⊢ ctx'.remAbsShr pid A_pipe.absId)
        (L.map fun ρ' => (ρ', (fd.dagOuterEdgeDataTysAt ρ' r).length))
        (L.filterMap (lookupDagAbsId? mainPairs)) := by
    intro L hL
    induction L with
    | nil => exact .nil
    | cons ρ' rest ih =>
      have hρ'_mem := hL ρ' List.mem_cons_self
      have hρ'_reg : ρ' ∈ fd.regions := (List.contains_iff_mem.mp (List.mem_filter.mp hρ'_mem).2)
      obtain ⟨aid', _, hlk'⟩ := lookupDagAbsId?_mem hlenA hndR hρ'_reg
      have hget : (lookupDagAbsId? mainPairs ρ').getD 0 = aid' := by dsimp only [mainPairs]; rw [hlk']; rfl
      have hco := hctx_outer ρ' hρ'_mem
      dsimp only at hco
      rw [hget] at hco
      simp only [List.map_cons, List.filterMap_cons, mainPairs, hlk']
      exact .cons hco.2.2 (ih fun q hq => hL q (List.mem_cons_of_mem _ hq))
  have hfa_parents_shr : List.Forall₂ (fun p pid => outerChildEdgeShr p.1 r ⊣⊢ ctx'.remAbsShr pid A_pipe.absId)
      outerParents A_pipe.waitsOn := by
    rw [hA_waits_eq]
    exact hfa_parents_shr_aux _ fun _ h => h
  have hno_nonpend : ∀ p ∈ A_pipe.projs, p.isPending = Bool.true := by
    intro p hp
    rw [hA_projs_eq] at hp
    rcases List.mem_append.mp hp with h1 | h2
    · obtain ⟨_, _, rfl⟩ := hP_in_spec' p h1; rfl
    · obtain ⟨m, _, rfl⟩ := List.mem_map.mp h2; rfl
  have hprojLoans_nil : A_pipe.projLoansData = [] := by
    dsimp only [RegionAbs.projLoansData]; rw [List.filterMap_eq_nil_iff]
    intro p hp; have h := hno_nonpend p hp
    cases p <;> simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows,
      AbsProj.projLoansSlotData?] at h ⊢
  have hprojBorrows_nil : A_pipe.projBorrowsData = [] := by
    dsimp only [RegionAbs.projBorrowsData]; rw [List.filterMap_eq_nil_iff]
    intro p hp; have h := hno_nonpend p hp
    cases p <;> simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows,
      AbsProj.projBorrowsSlotData?] at h ⊢
  have hloansMutI : A_pipe.loansMutI = [] := by simp [RegionAbs.loansMutI, hA_vals_eq]
  have hnumLoans : A_pipe.numLoansMutI = 0 := by simp [RegionAbs.numLoansMutI, hloansMutI]
  have hnumIn : A_pipe.numInSlots = 0 := by
    rw [RegionAbs.numInSlots, RegionAbs.inSlotData_length, hnumLoans, hprojLoans_nil]; rfl
  have hborsMutI : A_pipe.borrowsMutI = [] := by simp [RegionAbs.borrowsMutI, hA_vals_eq]
  have hnumBors : A_pipe.numBorrowsMutI = 0 := by simp [RegionAbs.numBorrowsMutI, hborsMutI]
  have hnumOut : A_pipe.numOutSlots = 0 := by
    rw [RegionAbs.numOutSlots, RegionAbs.outSlotData_length, hnumBors, hprojBorrows_nil]; rfl
  have hpendIn_len : A_pipe.pendingProjLoansData.length =
      (pendingLoansIn.filterMap fun p => giveBackDataTyDag? [r] p.2).length := by
    dsimp only [RegionAbs.pendingProjLoansData]
    rw [hA_projs_eq, List.filterMap_append]
    have hnil_out : P_out_r.filterMap AbsProj.pendingProjLoansSlotData? = [] := by
      rw [List.filterMap_eq_nil_iff]; intro p hp
      obtain ⟨m, _, rfl⟩ := List.mem_map.mp hp; rfl
    rw [hnil_out, List.append_nil]
    exact pendingProjLoans_length_eq_dag hP_in_len fun p kp hz => by
      obtain ⟨ℓ, τ, hp, hkp, _⟩ := hP_in_spec p kp hz
      exact ⟨ℓ, τ, hp, by rw [hkp]⟩
  have hpendOut_len : A_pipe.pendingProjBorrowsData.length =
      (pendingBorrowsOut.filterMap fun p => giveBackDataTyDag? [r] p.2).length := by
    dsimp only [RegionAbs.pendingProjBorrowsData]
    rw [hA_projs_eq, List.filterMap_append]
    have hnil_in : P_in_r.filterMap AbsProj.pendingProjBorrowsSlotData? = [] := by
      rw [List.filterMap_eq_nil_iff]; intro p hp
      obtain ⟨_, _, rfl⟩ := hP_in_spec' p hp; rfl
    rw [hnil_in, List.nil_append]
    exact pendingProjBorrows_length_eq_dag pendMut
  have hchild_sum_aux : ∀ {ps : List (RegionVar × Nat)} {ws : List AbsId},
      List.Forall₂ (fun p pid =>
        (ctx'.edgeChildTys pid A_pipe.absId).length = p.2 ∧
        ∀ xs, outerChildEdge p.1 r xs ⊣⊢ ctx'.remAbs pid A_pipe.absId xs) ps ws →
      (ws.map fun pid => (ctx'.edgeChildTys pid A_pipe.absId).length).sum = (ps.map Prod.snd).sum := by
    intro ps ws hfa
    induction hfa with
    | nil => rfl
    | cons h0 _ ih => simp [h0.1, ih]
  have hchild_sum : (A_pipe.waitsOn.map fun pid => (ctx'.edgeChildTys pid A_pipe.absId).length).sum =
      (outerParents.map Prod.snd).sum := hchild_sum_aux hfa_parents
  have hallIn_len : (A_pipe.allInSlotData ctx'.edgeChildTys).length =
      (pendingLoansIn.filterMap fun p => giveBackDataTyDag? [r] p.2).length + (outerParents.map Prod.snd).sum := by
    rw [RegionAbs.allInSlotData, List.length_append, List.length_append,
      RegionAbs.inSlotData_length, hnumLoans, hprojLoans_nil, List.length_nil, Nat.add_zero,
      Nat.zero_add, hpendIn_len]
    dsimp only [RegionAbs.childOutSlotData]
    rw [List.length_flatMap, List.map_map]
    congr 1
    simp only [Function.comp_def, List.length_mapIdx]
    rw [hchild_sum]
    simp only [outerParents, List.map_map, Function.comp_def]
  have hallOut_len : A_pipe.allOutSlotData.length =
      (pendingBorrowsOut.filterMap fun p => giveBackDataTyDag? [r] p.2).length := by
    rw [RegionAbs.allOutSlotData, List.length_append, RegionAbs.outSlotData_length,
      hnumBors, hprojBorrows_nil, List.length_nil, Nat.add_zero, Nat.zero_add, hpendOut_len]
  have hchild_pipe : ctx'.childTys A_pipe.absId = fd.remSlotTysFor r := by
    dsimp only [NestedResCtx.childTys]
    rw [hctx_cons_p, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact hctx_child_p
  have hps_in_emp : absProjShrInputs (GF := GF) γt S_sym' A_pipe.projs = iprop(emp) :=
    absProjShrInputs_of_isPending hno_nonpend
  have hps_out_emp : absProjShrOutputs (GF := GF) γt S_sym' A_pipe.projs = iprop(emp) :=
    absProjShrOutputs_of_isPending hno_nonpend
  have hpm_in_emp : ∀ hvs, hvs = [] → absProjMutInputs (GF := GF) γt S_sym' A_pipe.projs hvs = iprop(emp) := by
    intro hvs rfl; exact absProjMutInputs_of_isPending hno_nonpend
  have hpm_out_emp : ∀ hvs, hvs = [] → absProjMutOutputs (GF := GF) γt S_sym' A_pipe.projs hvs = iprop(emp) := by
    intro hvs rfl; exact absProjMutOutputs_of_isPending hno_nonpend
  have hA_ns : A_pipe.isStatic = Bool.false :=
    isStatic_false_of_regions_singleton_ne_call (by rw [hA_eq]) hr_ns
  dsimp only [OwnAbsEntryNested, InterpAbsNested]
  simp only [hA_ns, Bool.false_eq_true, ↓reduceIte]
  iintro Hconc
  isplitl []
  · iapply (TriplesAddrAgree.of_empty (L := L') (S := S') fun ℓ_s p ℓ h => by
      obtain ⟨z, hz, _⟩ := h; rw [hA_vals_eq] at hz; cases hz)
  iexists b_pipe, [], [], iprop(emp), iprop(emp), iprop(emp)
  isplitl []
  · ipureintro
    refine ⟨hback_p, ?_, (fun _ h => by cases h), (fun _ h => by cases h)⟩
    intro ℓ hl; rw [hqreq_pipe] at hl; cases hl
  isplitl []; · dsimp only [rawShrTokBag]; ipureintro; trivial
  isplitl []; · ipureintro; trivial
  isplitl []; · ipureintro; trivial
  isplitl []; · ipureintro; trivial
  isplitl []
  · ipureintro; intro ℓ
    rw [hfout_pipe, FracMap.empty_apply]; simp only [Option.isSome_none]; symm
    dsimp only [RegionAbs.containsTopBorrowShrRes]
    rw [hA_vals_eq]; rfl
  irevert Hconc; dsimp only [ConcreteAbsInterpDagPipeG]; iintro Hconc
  isplit
  · icases BI.and_elim_l $$ Hconc with Hpure
    iintro %hp %ls_in _ Hshr _ _ _ Hpend_s Hch_s _
    have hpend_c : absPendingProjShrInputs (GF := GF) γt ctx' A_pipe.projs ⊢
        concreteDagPendingProjShrInputs γt resBor r pendingLoansIn := by
      rw [hA_projs_eq, absPendingProjShrInputs_split_append_dg hP_out_noloan]
      exact absPendingProjShrInputs_to_concreteDag hP_in_len hP_in_spec
    have hch_c := concreteChildEdgesShrIn_iff_absChildOutShrInputs outerChildEdgeShr ctx' r A_pipe.absId hfa_parents_shr
    imod Hpure $$ %(hpure hp.1 hp.2) [Hpend_s] [Hch_s] with ⟨Hpend_so, Hrem_so⟩
    · iapply hpend_c; iexact Hpend_s
    · iapply hch_c.mpr; iexact Hch_s
    imodintro
    iexists []
    isplitl []
    · ipureintro; refine ⟨.nil, fun ℓ hl => by rw [hfout_pipe] at hl; cases hl⟩
    isplitl []
    · rw [hfout_pipe]; iapply (shrTokBag_empty (GF := GF) γt L' S' [])
    isplitl []; · rw [hps_out_emp]; ipureintro; trivial
    isplitl [Hpend_so]
    · rw [hA_projs_eq, absPendingProjShrOutputs_split_append_dg hP_in_nobor]
      iapply (concreteDagPendingProjShrOutputs_to_abs (ctx' := ctx') (resLoan := resLoan)
        (r := r) fun m hm => hctx_resLoan m (List.mem_filter.mp hm).1)
      iexact Hpend_so
    isplitl [Hrem_so]
    · rw [hctx_cons_p]; dsimp only [absChildOutShrOutputs]; rw [hctx_remShr_p]
      isplitl [Hrem_so]; · iexact Hrem_so
      · ipureintro; trivial
    · dsimp only [extraShrEval, List.foldr_nil]; ipureintro; trivial
  · icases BI.and_elim_r $$ Hconc with Hfun
    iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in ⟨%hlen_ins, _⟩
      Hwp Hmut _ Hpend Hch Hch_s _ _ _ _ Hshr _ _ _
    have hlen_ins' : allIns.length =
        (pendingLoansIn.filterMap fun p => giveBackDataTyDag? [r] p.2).length + (outerParents.map Prod.snd).sum := by
      rw [← hallIn_len]; exact hlen_ins
    have htk_in : allIns.take A_pipe.numInSlots = [] := by rw [hnumIn, List.take_zero]
    have hdp_in_pend : (allIns.drop A_pipe.numInSlots).take A_pipe.pendingProjLoansData.length =
        allIns.take (pendingLoansIn.filterMap fun p => giveBackDataTyDag? [r] p.2).length := by
      rw [hnumIn, List.drop_zero, hpendIn_len]
    have hdp_in_ch : allIns.drop (A_pipe.numInSlots + A_pipe.pendingProjLoansData.length) =
        allIns.drop (pendingLoansIn.filterMap fun p => giveBackDataTyDag? [r] p.2).length := by
      rw [hnumIn, Nat.zero_add, hpendIn_len]
    have hloans_nil : regionAbsLoanMutTys A_pipe = [] := by simp [regionAbsLoanMutTys, hA_vals_eq]
    have hn_eq : absMutLoanInputsNested (GF := GF) γt L' (regionAbsLoanMutTys A_pipe)
        (allIns.take A_pipe.numLoansMutI) nestedIns ⊢ ⌜nestedIns = []⌝ := by
      rw [hloans_nil, hnumLoans, List.take_zero]
      cases nestedIns with
      | nil => iintro _; ipureintro; rfl
      | cons _ _ => dsimp only [absMutLoanInputsNested]; iintro H; iexfalso; iexact H
    icases hn_eq $$ Hmut with %rfl
    have hpend_c : absPendingProjInputs (GF := GF) γt ctx' A_pipe.projs
        ((allIns.drop A_pipe.numInSlots).take A_pipe.pendingProjLoansData.length) ⊢
        concreteDagPendingProjInputs γt resBor r pendingLoansIn
          (allIns.take (pendingLoansIn.filterMap fun p => giveBackDataTyDag? [r] p.2).length) := by
      rw [hdp_in_pend, hA_projs_eq, absPendingProjInputs_split_append_dg _ hP_out_noloan]
      exact absPendingProjInputs_to_concreteDag hP_in_len hP_in_spec
    have hch_c := concreteChildEdgesIn_iff_absChildOutInputs outerChildEdge ctx' r A_pipe.absId
      (hvs := allIns.drop (pendingLoansIn.filterMap fun p => giveBackDataTyDag? [r] p.2).length) hfa_parents
    have hch_sc := concreteChildEdgesShrIn_iff_absChildOutShrInputs outerChildEdgeShr ctx' r A_pipe.absId hfa_parents_shr
    imod Hfun $$ %allIns %Φ_panic %Ψ %hlen_ins' Hwp [Hpend] [Hch] [Hch_s] with
      ⟨%pipeOuts, %hlen_po, HΨ, Hpend_o, Hrem_o, Hrem_so⟩
    · iapply hpend_c; iexact Hpend
    · irevert Hch; rw [hdp_in_ch]; iintro Hch; iapply hch_c.mpr; iexact Hch
    · iapply hch_sc.mpr; iexact Hch_s
    imodintro
    iexists pipeOuts, []
    isplitl []
    · ipureintro
      refine ⟨?_, .nil, fun ℓ hl => by rw [hfout_pipe] at hl; cases hl⟩
      rw [hlen_po, hallOut_len, hchild_pipe]
    iframe HΨ
    have hbm_nil : regionAbsBorrowMutTys A_pipe = [] := by simp [regionAbsBorrowMutTys, hA_vals_eq]
    have htk_out1 : ((pipeOuts.take A_pipe.allOutSlotData.length).take A_pipe.numBorrowsMutI) = [] := by
      rw [hnumBors, List.take_zero]
    have htk_out2 : (((pipeOuts.take A_pipe.allOutSlotData.length).take A_pipe.numOutSlots).drop A_pipe.numBorrowsMutI) = [] := by
      rw [hnumOut, hnumBors, List.take_zero, List.drop_zero]
    have hdp_out_pend : (pipeOuts.take A_pipe.allOutSlotData.length).drop A_pipe.numOutSlots =
        pipeOuts.take (pendingBorrowsOut.filterMap fun p => giveBackDataTyDag? [r] p.2).length := by
      rw [hnumOut, List.drop_zero, hallOut_len]
    have hdp_out_ch : pipeOuts.drop A_pipe.allOutSlotData.length =
        pipeOuts.drop (pendingBorrowsOut.filterMap fun p => giveBackDataTyDag? [r] p.2).length := by
      rw [hallOut_len]
    isplitl []
    · rw [hbm_nil, htk_out1]; dsimp only [absMutBorrowOutputsNested]; ipureintro; trivial
    isplitl []
    · rw [htk_out2, hpm_out_emp [] rfl]; ipureintro; trivial
    isplitl [Hpend_o]
    · rw [hdp_out_pend, hA_projs_eq, absPendingProjOutputs_split_append_dg hP_in_nobor]
      iapply (concreteDagPendingProjOutputs_to_abs (ctx' := ctx') (resLoan := resLoan)
        ([] ++ (A_pipe.allInSlotData ctx'.edgeChildTys).zip allIns)
        hCtxWF'.hresLoan_indep fun m hm => hctx_resLoan m (List.mem_filter.mp hm).1)
      rw [← hdp_in_ch]; iexact Hpend_o
    isplitl []
    · rw [hloans_nil]
      dsimp only [RegionAbs.numLoansMut, RegionAbs.numLoansMutI]
      rw [hloansMutI, List.length_nil, List.take_zero]
      dsimp only [absNestedLoanResiduals]; ipureintro; trivial
    isplitl [Hrem_o]
    · rw [hctx_cons_p, hdp_out_ch]
      dsimp only [absChildOutOutputs]
      have hlen_c : (pipeOuts.drop (pendingBorrowsOut.filterMap fun p => giveBackDataTyDag? [r] p.2).length).length =
          (fd.remSlotTysFor r).length := by rw [List.length_drop, hlen_po]; omega
      rw [hctx_child_p, hctx_rem_p]
      simp only [hlen_c, Nat.le_refl, ↓reduceIte, List.take_of_length_le, List.drop_eq_nil_of_le]
      isplitl [Hrem_o]; · iexact Hrem_o
      · dsimp only [absChildOutOutputs]; ipureintro; trivial
    isplitl [Hrem_so]
    · rw [hctx_cons_p]; dsimp only [absChildOutShrOutputs]; rw [hctx_remShr_p]
      isplitl [Hrem_so]; · iexact Hrem_so
      · ipureintro; trivial
    isplitl []
    · rw [hfout_pipe]; iapply (shrTokBag_empty (GF := GF) γt L' S' [])
    isplitl []; · rw [hps_out_emp]; ipureintro; trivial
    isplitl []; · dsimp only [extraOutsEval, List.foldr_nil]; ipureintro; trivial
    · dsimp only [extraShrEval, List.foldr_nil]; ipureintro; trivial

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absChildOutInputs_append_dg (ctx : NestedResCtx GF) (consId : AbsId) :
    ∀ {ws₀ ws₁ : List AbsId} {hvs : List DataVal},
      hvs.length = (ws₀.map fun pid => (ctx.edgeChildTys pid consId).length).sum +
        (ws₁.map fun pid => (ctx.edgeChildTys pid consId).length).sum →
      absChildOutInputs (GF := GF) ctx consId (ws₀ ++ ws₁) hvs ⊢
        absChildOutInputs ctx consId ws₀ (hvs.take (ws₀.map fun pid => (ctx.edgeChildTys pid consId).length).sum) ∗
        absChildOutInputs ctx consId ws₁ (hvs.drop (ws₀.map fun pid => (ctx.edgeChildTys pid consId).length).sum)
  | [], ws₁, hvs, _ => by
    simp only [List.nil_append, List.map_nil, List.sum_nil, List.take_zero, List.drop_zero,
      absChildOutInputs]
    iintro H; isplitl []; · ipureintro; trivial
    · iexact H
  | pid :: ws₀, ws₁, hvs, hlen => by
    simp only [List.map_cons, List.sum_cons] at hlen ⊢
    let n := (ctx.edgeChildTys pid consId).length
    let s₀ := (ws₀.map fun p => (ctx.edgeChildTys p consId).length).sum
    have hle_n : n ≤ hvs.length := by dsimp only [n]; omega
    have hle_sum : n + s₀ ≤ hvs.length := by dsimp only [n, s₀]; omega
    have hlen_tk : (hvs.take (n + s₀)).length = n + s₀ := by rw [List.length_take]; omega
    have hle_tk : n ≤ (hvs.take (n + s₀)).length := by omega
    have htake_eq : (hvs.take (n + s₀)).take n = hvs.take n := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    have hdrop_eq : (hvs.take (n + s₀)).drop n = (hvs.drop n).take s₀ := by
      rw [List.drop_take]; congr 1; omega
    have hdrop2_eq : hvs.drop (n + s₀) = (hvs.drop n).drop s₀ := by
      rw [List.drop_drop, Nat.add_comm]
    dsimp only [List.cons_append, absChildOutInputs]
    change (if n ≤ hvs.length then _ else _) ⊢
      (if n ≤ (hvs.take (n + s₀)).length then _ else _) ∗ _
    simp only [hle_n, hle_tk, ↓reduceIte]
    have ih := absChildOutInputs_append_dg ctx consId (ws₀ := ws₀) (ws₁ := ws₁) (hvs := hvs.drop n)
      (by rw [List.length_drop]; dsimp only [n, s₀] at hlen ⊢; omega)
    dsimp only [n, s₀] at htake_eq hdrop_eq hdrop2_eq
    rw [htake_eq, hdrop_eq, hdrop2_eq]
    iintro ⟨Hhd, Htl⟩
    icases ih $$ Htl with ⟨Ht0, Ht1⟩
    isplitl [Hhd Ht0]; · iframe Hhd Ht0
    · iexact Ht1

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absChildOutOutputs_append_dg (ctx : NestedResCtx GF) (prodId : AbsId) :
    ∀ {cs₀ cs₁ : List AbsId} {cvs : List DataVal},
      cvs.length = (cs₀.map fun cid => (ctx.edgeChildTys prodId cid).length).sum +
        (cs₁.map fun cid => (ctx.edgeChildTys prodId cid).length).sum →
      absChildOutOutputs (GF := GF) ctx prodId cs₀ (cvs.take (cs₀.map fun cid => (ctx.edgeChildTys prodId cid).length).sum) ∗
        absChildOutOutputs ctx prodId cs₁ (cvs.drop (cs₀.map fun cid => (ctx.edgeChildTys prodId cid).length).sum) ⊢
        absChildOutOutputs ctx prodId (cs₀ ++ cs₁) cvs
  | [], cs₁, cvs, _ => by
    simp only [List.nil_append, List.map_nil, List.sum_nil, List.take_zero, List.drop_zero,
      absChildOutOutputs]
    iintro ⟨_, H⟩; iexact H
  | cid :: cs₀, cs₁, cvs, hlen => by
    simp only [List.map_cons, List.sum_cons] at hlen ⊢
    let n := (ctx.edgeChildTys prodId cid).length
    let s₀ := (cs₀.map fun c => (ctx.edgeChildTys prodId c).length).sum
    have hle_n : n ≤ cvs.length := by dsimp only [n]; omega
    have hle_sum : n + s₀ ≤ cvs.length := by dsimp only [n, s₀]; omega
    have hlen_tk : (cvs.take (n + s₀)).length = n + s₀ := by rw [List.length_take]; omega
    have hle_tk : n ≤ (cvs.take (n + s₀)).length := by omega
    have htake_eq : (cvs.take (n + s₀)).take n = cvs.take n := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    have hdrop_eq : (cvs.take (n + s₀)).drop n = (cvs.drop n).take s₀ := by
      rw [List.drop_take]; congr 1; omega
    have hdrop2_eq : cvs.drop (n + s₀) = (cvs.drop n).drop s₀ := by
      rw [List.drop_drop, Nat.add_comm]
    dsimp only [List.cons_append, absChildOutOutputs]
    change (if n ≤ (cvs.take (n + s₀)).length then _ else _) ∗ _ ⊢
      if n ≤ cvs.length then _ else _
    simp only [hle_n, hle_tk, ↓reduceIte]
    have ih := absChildOutOutputs_append_dg ctx prodId (cs₀ := cs₀) (cs₁ := cs₁) (cvs := cvs.drop n)
      (by rw [List.length_drop]; dsimp only [n, s₀] at hlen ⊢; omega)
    dsimp only [n, s₀] at htake_eq hdrop_eq hdrop2_eq
    rw [htake_eq, hdrop_eq, hdrop2_eq]
    iintro ⟨⟨Hhd, Ht0⟩, Ht1⟩
    isplitl [Hhd]; · iexact Hhd
    · iapply ih; iframe Ht0 Ht1

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absChildOutShrInputs_append_dg (ctx : NestedResCtx GF) (consId : AbsId)
    (ws₀ ws₁ : List AbsId) :
    absChildOutShrInputs (GF := GF) ctx consId (ws₀ ++ ws₁) ⊣⊢
      absChildOutShrInputs ctx consId ws₀ ∗ absChildOutShrInputs ctx consId ws₁ := by
  induction ws₀ with
  | nil =>
    simp only [List.nil_append, absChildOutShrInputs]
    refine ⟨?_, ?_⟩
    · iintro H
      isplitl []
      · ipureintro; trivial
      · iexact H
    · iintro ⟨_, H⟩; iexact H
  | cons p ps ih =>
    simp only [List.cons_append, absChildOutShrInputs]
    refine (BI.sep_congr .rfl ih).trans ⟨?_, ?_⟩
    · iintro ⟨H0, H1, H2⟩
      isplitl [H0 H1]
      · iframe H0 H1
      · iexact H2
    · iintro ⟨⟨H0, H1⟩, H2⟩
      isplitl [H0]
      · iexact H0
      · iframe H1 H2

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absChildOutShrOutputs_append_dg (ctx : NestedResCtx GF) (prodId : AbsId)
    (cs₀ cs₁ : List AbsId) :
    absChildOutShrOutputs (GF := GF) ctx prodId cs₀ ∗ absChildOutShrOutputs ctx prodId cs₁ ⊢
      absChildOutShrOutputs ctx prodId (cs₀ ++ cs₁) := by
  induction cs₀ with
  | nil =>
    simp only [List.nil_append, absChildOutShrOutputs]
    iintro ⟨_, H⟩; iexact H
  | cons c cs ih =>
    simp only [List.cons_append, absChildOutShrOutputs]
    iintro ⟨⟨H0, H1⟩, H2⟩
    isplitl [H0]
    · iexact H0
    · iapply ih; iframe H1 H2

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem wrap_dag_mut_outputs
    {γt : LLBC.ThreadId} {L' : Loan → LLBC.Loan} {S_sym' : SymCtx} {ctx' : NestedResCtx GF}
    {r : RegionVar} {A : RegionAbs} {ps_dir ps_nest : List Val}
    {borrowsOut : List (LLBC.Loan × Ty)}
    {projMutOut projMutOut_dir projMutOut_nestConc projMutOut_nestSym : List (Ty × LLBC.Val)}
    {srcSlotTys childTys : List DataTy} {outVals : List DataVal}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    (hbms_eq : regionAbsBorrowMutTys A =
      ps_dir.flatMap activeBorrowMutTys ++ ps_nest.flatMap activeBorrowMutTys)
    (hsrcSlotTys : srcSlotTys = borrowsOut.map (fun kp => eraseTyData kp.2) ++
      projMutOut.map (fun q => giveBackDataTy [r] q.1))
    (hallOut_tys : A.allOutSlotData.map Prod.snd =
      borrowsOut.map (fun kp => eraseTyData kp.2) ++
      ((ps_nest.flatMap activeBorrowMutTys).map (fun p => eraseTyData p.2) ++
        (A.projs.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd))
    (hlen_allOut : A.allOutSlotData.length =
      borrowsOut.length + (ps_nest.flatMap activeBorrowMutTys).length +
        (A.projs.filterMap AbsProj.projBorrowsSlotData?).length)
    (hlen_bms_dir : borrowsOut.length = (ps_dir.flatMap activeBorrowMutTys).length)
    (hlen_bms : A.numBorrowsMutI = borrowsOut.length + (ps_nest.flatMap activeBorrowMutTys).length)
    (hbor_fa : List.Forall₂ (fun kp sl => kp.1 = L' sl.1 ∧ kp.2 = sl.2)
        borrowsOut (ps_dir.flatMap activeBorrowMutTys))
    (hresBor_dir : ∀ sl ∈ ps_dir.flatMap activeBorrowMutTys,
        isNestedMutSlot sl.2 = Bool.true → ctx'.resBor sl.1 = resBor (L' sl.1))
    (hpm_out_eq : projMutOut = projMutOut_dir ++ (projMutOut_nestConc ++ projMutOut_nestSym))
    (hno_mix_in : projMutOut_dir = [] ∨ (projMutOut_nestConc ++ projMutOut_nestSym) = [])
    (hm_conc : FlattenTargetMatchList ((projMutOut_nestConc.map Prod.fst).map (giveBackDataTy [r]))
        ((ps_nest.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2))
    (hpm_conc_flat : ∀ hvs, concreteProjMut (GF := GF) γt r projMutOut_nestConc hvs ⊢
        ⌜DataValsMatchFlattenList hm_conc hvs⌝ ∗ concreteProjMut γt r projMutOut_nestConc hvs)
    (hm_sym : FlattenTargetMatchList (((projMutOut_dir ++ projMutOut_nestSym).map Prod.fst).map (giveBackDataTy [r]))
        ((A.projs.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd))
    (hpm_sym_flat : ∀ hvs, concreteProjMut (GF := GF) γt r (projMutOut_dir ++ projMutOut_nestSym) hvs ⊢
        ⌜DataValsMatchFlattenList hm_sym hvs⌝ ∗ concreteProjMut γt r (projMutOut_dir ++ projMutOut_nestSym) hvs)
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
              ((A.projs.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs))
    (hlen_out : outVals.length = (borrowsOut.length + projMutOut.length) + childTys.length) :
    concreteAbsMutOutputsDag (GF := GF) γt resBor borrowsOut (outVals.take borrowsOut.length) ∗
      concreteProjMut γt r projMutOut ((outVals.drop borrowsOut.length).take projMutOut.length) ⊢
      let mainOuts := flattenDataValsToTys (srcSlotTys ++ childTys)
        (A.allOutSlotData.map Prod.snd ++ childTys) outVals
      iprop(⌜mainOuts.take A.allOutSlotData.length =
          flattenDataValsToTys srcSlotTys (A.allOutSlotData.map Prod.snd)
            (outVals.take (borrowsOut.length + projMutOut.length)) ∧
        mainOuts.drop A.allOutSlotData.length =
          outVals.drop (borrowsOut.length + projMutOut.length) ∧
        mainOuts.length = A.allOutSlotData.length + childTys.length⌝ ∗
        absMutBorrowOutputsNested (GF := GF) γt L' ctx' (regionAbsBorrowMutTys A)
          ((mainOuts.take A.allOutSlotData.length).take A.numBorrowsMutI) ∗
        absProjMutOutputs γt S_sym' A.projs
          ((mainOuts.take A.allOutSlotData.length).drop A.numBorrowsMutI)) := by
  iintro ⟨Hbm_c, Hpm_c⟩
  have hbm_dir_ent : concreteAbsMutOutputsDag (GF := GF) γt resBor borrowsOut (outVals.take borrowsOut.length) ⊢
      absMutBorrowOutputsNested γt L' ctx' (ps_dir.flatMap activeBorrowMutTys)
        (outVals.take borrowsOut.length) :=
    concreteAbsMutOutputsDag_to_absMutBorrowOutputsNested hbor_fa hresBor_dir
  have hdir_len : (outVals.take borrowsOut.length).length = borrowsOut.length := by
    rw [List.length_take]; omega
  let outDir := outVals.take borrowsOut.length
  let outChild := outVals.drop (borrowsOut.length + projMutOut.length)
  have hlen_child : outChild.length = childTys.length := by
    dsimp only [outChild]; rw [List.length_drop, hlen_out]; omega
  have hslot_eq : (outVals.take (borrowsOut.length + projMutOut.length)).drop borrowsOut.length =
      (outVals.drop borrowsOut.length).take projMutOut.length := by
    rw [List.drop_take]; congr 1; omega
  rcases hno_mix_in with h_dir | h_nest
  · have hpm_eq' : projMutOut = projMutOut_nestConc ++ projMutOut_nestSym := by
      rw [hpm_out_eq, h_dir, List.nil_append]
    irevert Hpm_c; rw [hpm_eq']; iintro Hpm_c
    icases (concreteProjMut_append (GF := GF) projMutOut_nestConc projMutOut_nestSym _).mp $$ Hpm_c with
      ⟨Hpm_conc, Hpm_sym⟩
    let outProj := (outVals.drop borrowsOut.length).take (projMutOut_nestConc ++ projMutOut_nestSym).length
    let outConc := outProj.take projMutOut_nestConc.length
    let outSym := outProj.drop projMutOut_nestConc.length
    have houtProj_eq : (outVals.drop borrowsOut.length).take projMutOut.length = outProj := by
      rw [hpm_eq']
    have hcongr_pm : ∀ {xs ys : List (Ty × LLBC.Val)}, xs = ys → ∀ hvs,
        concreteProjMut (GF := GF) γt r xs hvs ⊢ concreteProjMut γt r ys hvs := by
      rintro _ _ rfl _; exact .rfl
    icases (hpm_conc_flat outConc) $$ Hpm_conc with ⟨%hshConc, Hpm_conc⟩
    icases (hcongr_pm (ys := projMutOut_dir ++ projMutOut_nestSym) (by rw [h_dir, List.nil_append]) outSym) $$ Hpm_sym with Hpm_sym
    icases (hpm_sym_flat outSym) $$ Hpm_sym with ⟨%hshSym, Hpm_sym⟩
    let flatConc := flattenDataValsToTys
      (projMutOut_nestConc.map fun q => giveBackDataTy [r] q.1)
      ((ps_nest.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) outConc
    let flatSym := flattenDataValsToTys
      (projMutOut_nestSym.map fun q => giveBackDataTy [r] q.1)
      ((A.projs.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) outSym
    have hlen_flatConc : flatConc.length = (ps_nest.flatMap activeBorrowMutTys).length := by
      dsimp only [flatConc]
      have hmap_c : (projMutOut_nestConc.map Prod.fst).map (giveBackDataTy [r]) =
          projMutOut_nestConc.map fun q => giveBackDataTy [r] q.1 := by rw [List.map_map]; rfl
      rw [← hmap_c]; simpa [List.length_map] using FlattenTargetMatchList.flatten_length hshConc
    have hlen_flatSym : flatSym.length = (A.projs.filterMap AbsProj.projBorrowsSlotData?).length := by
      dsimp only [flatSym]
      have hmap_s : ((projMutOut_dir ++ projMutOut_nestSym).map Prod.fst).map (giveBackDataTy [r]) =
          projMutOut_nestSym.map fun q => giveBackDataTy [r] q.1 := by
        rw [h_dir, List.nil_append, List.map_map]; rfl
      rw [← hmap_s]; simpa [List.length_map] using FlattenTargetMatchList.flatten_length hshSym
    have hsplit_slot : outVals.take (borrowsOut.length + projMutOut.length) = outDir ++ (outConc ++ outSym) := by
      rw [← List.take_append_drop borrowsOut.length (outVals.take (borrowsOut.length + projMutOut.length)),
        List.take_take, Nat.min_eq_left (by omega)]
      change outDir ++ _ = _
      rw [hslot_eq, houtProj_eq]
      dsimp only [outConc, outSym]; rw [List.take_append_drop]
    have hsplit_all : outVals = outDir ++ (outConc ++ (outSym ++ outChild)) := by
      conv => lhs; rw [← List.take_append_drop (borrowsOut.length + projMutOut.length) outVals, hsplit_slot]
      simp only [outChild, List.append_assoc]
    have hmap_conc_ss : (projMutOut_nestConc.map Prod.fst).map (giveBackDataTy [r]) =
        projMutOut_nestConc.map fun q => giveBackDataTy [r] q.1 := by rw [List.map_map]; rfl
    have hmap_sym_ss : ((projMutOut_dir ++ projMutOut_nestSym).map Prod.fst).map (giveBackDataTy [r]) =
        projMutOut_nestSym.map fun q => giveBackDataTy [r] q.1 := by
      rw [h_dir, List.nil_append, List.map_map]; rfl
    have hslot_eq_flat : flattenDataValsToTys srcSlotTys (A.allOutSlotData.map Prod.snd)
        (outVals.take (borrowsOut.length + projMutOut.length)) = outDir ++ (flatConc ++ flatSym) := by
      rw [hsplit_slot, hsrcSlotTys, hpm_eq', List.map_append, hallOut_tys]
      dsimp only [flatConc, flatSym]
      rw [← hmap_conc_ss, ← hmap_sym_ss]
      exact flattenDataValsToTys_mainOut_split (hmConc := hm_conc) (hmSym := hm_sym)
        (by rw [List.length_map]; exact hdir_len) hshConc hshSym
    have hall_eq_flat : flattenDataValsToTys (srcSlotTys ++ childTys)
        (A.allOutSlotData.map Prod.snd ++ childTys) outVals =
        (outDir ++ (flatConc ++ flatSym)) ++ outChild := by
      rw [hsplit_all, hsrcSlotTys, hpm_eq', List.map_append, hallOut_tys]
      simp only [List.append_assoc]
      rw [flattenDataValsToTys_append_self_left (borrowsOut.map fun kp => eraseTyData kp.2)
        _ _ outDir _ (by simpa [outDir, List.length_map] using hdir_len)]
      rw [← hmap_conc_ss, (FlattenTargetMatchList.flatten_append hshConc).1]
      rw [← hmap_sym_ss, (FlattenTargetMatchList.flatten_append hshSym).1]
      rw [flattenDataValsToTys_self childTys outChild hlen_child, hmap_conc_ss, hmap_sym_ss]
    have hlen_slots : (outDir ++ (flatConc ++ flatSym)).length = A.allOutSlotData.length := by
      rw [List.length_append, List.length_append, hdir_len, hlen_flatConc, hlen_flatSym, hlen_allOut]; omega
    have htake_slots : (flattenDataValsToTys (srcSlotTys ++ childTys)
        (A.allOutSlotData.map Prod.snd ++ childTys) outVals).take A.allOutSlotData.length =
        outDir ++ (flatConc ++ flatSym) := by
      rw [hall_eq_flat, List.take_left' hlen_slots]
    have hdrop_slots : (flattenDataValsToTys (srcSlotTys ++ childTys)
        (A.allOutSlotData.map Prod.snd ++ childTys) outVals).drop A.allOutSlotData.length = outChild := by
      rw [hall_eq_flat, List.drop_left' hlen_slots]
    have hlen_total : (flattenDataValsToTys (srcSlotTys ++ childTys)
        (A.allOutSlotData.map Prod.snd ++ childTys) outVals).length =
        A.allOutSlotData.length + childTys.length := by
      rw [hall_eq_flat, List.length_append, hlen_slots, hlen_child]
    have hbm_take : (outDir ++ (flatConc ++ flatSym)).take A.numBorrowsMutI = outDir ++ flatConc := by
      rw [← List.append_assoc]
      exact List.take_left' (by rw [List.length_append, hdir_len, hlen_flatConc, hlen_bms])
    have hbm_drop : (outDir ++ (flatConc ++ flatSym)).drop A.numBorrowsMutI = flatSym := by
      rw [← List.append_assoc]
      exact List.drop_left' (by rw [List.length_append, hdir_len, hlen_flatConc, hlen_bms])
    isplitl []
    · ipureintro
      refine ⟨?_, ?_, hlen_total⟩
      · rw [htake_slots, ← hpm_eq', hslot_eq_flat]
      · exact hdrop_slots.trans (by dsimp only [outChild]; rw [hpm_eq'])
    rw [htake_slots, hbm_take, hbm_drop]
    isplitl [Hbm_c Hpm_conc]
    · rw [hbms_eq]
      iapply absMutBorrowOutputsNested_append_mpr_dg (slots₀ := ps_dir.flatMap activeBorrowMutTys)
        (slots₁ := ps_nest.flatMap activeBorrowMutTys)
        (by rw [List.length_append, hlen_flatConc, ← hlen_bms_dir, hdir_len])
      rw [List.take_left' (by rw [hdir_len, hlen_bms_dir]), List.drop_left' (by rw [hdir_len, hlen_bms_dir])]
      isplitl [Hbm_c]
      · iapply hbm_dir_ent; iexact Hbm_c
      · have hlen_oc : outConc.length = projMutOut_nestConc.length := by
          dsimp only [outConc, outProj]
          rw [List.length_take, List.length_take, List.length_drop, hlen_out, hpm_eq', List.length_append]; omega
        iapply hpm_nest outConc hlen_oc; iexact Hpm_conc
    · have hlen_os : outSym.length = (projMutOut_dir ++ projMutOut_nestSym).length := by
        dsimp only [outSym, outProj]
        rw [h_dir, List.nil_append, List.length_drop, List.length_take, List.length_drop, hlen_out, hpm_eq',
          List.length_append]; omega
      have hflat_rw : flatSym = flattenDataValsToTys
          ((projMutOut_dir ++ projMutOut_nestSym).map fun q => giveBackDataTy [r] q.1)
          ((A.projs.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) outSym := by
        simp [flatSym, h_dir]
      rw [hflat_rw]
      iapply hpm_out' outSym hlen_os
      iexact Hpm_sym
  · obtain ⟨hnc, hns⟩ := List.append_eq_nil_iff.mp h_nest
    have hnest_nil : ps_nest.flatMap activeBorrowMutTys = [] := by
      have hm_c' : FlattenTargetMatchList []
          ((ps_nest.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) := by
        simpa [hnc] using hm_conc
      have hnil : ∀ {ts : List DataTy}, FlattenTargetMatchList [] ts → ts = [] := fun h => by cases h; rfl
      exact List.map_eq_nil_iff.mp (hnil hm_c')
    have hpm_eq' : projMutOut = projMutOut_dir := by rw [hpm_out_eq, h_nest, List.append_nil]
    let outProj := (outVals.drop borrowsOut.length).take projMutOut_dir.length
    have houtProj_eq : (outVals.drop borrowsOut.length).take projMutOut.length = outProj := by
      rw [hpm_eq']
    have hcongr_pm : ∀ {xs ys : List (Ty × LLBC.Val)}, xs = ys → ∀ hvs,
        concreteProjMut (GF := GF) γt r xs hvs ⊢ concreteProjMut γt r ys hvs := by
      rintro _ _ rfl _; exact .rfl
    irevert Hpm_c; rw [hpm_eq']; iintro Hpm_c
    icases (hcongr_pm (ys := projMutOut_dir ++ projMutOut_nestSym) (by rw [hns, List.append_nil]) outProj) $$ Hpm_c with Hpm_c
    icases (hpm_sym_flat outProj) $$ Hpm_c with ⟨%hshSym, Hpm_c⟩
    let flatSym := flattenDataValsToTys
      (projMutOut_dir.map fun q => giveBackDataTy [r] q.1)
      ((A.projs.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) outProj
    have hlen_flatSym : flatSym.length = (A.projs.filterMap AbsProj.projBorrowsSlotData?).length := by
      dsimp only [flatSym]
      have hmap_s : ((projMutOut_dir ++ projMutOut_nestSym).map Prod.fst).map (giveBackDataTy [r]) =
          projMutOut_dir.map fun q => giveBackDataTy [r] q.1 := by
        rw [hns, List.append_nil, List.map_map]; rfl
      rw [← hmap_s]; simpa [List.length_map] using FlattenTargetMatchList.flatten_length hshSym
    have hsplit_slot : outVals.take (borrowsOut.length + projMutOut.length) = outDir ++ outProj := by
      rw [← List.take_append_drop borrowsOut.length (outVals.take (borrowsOut.length + projMutOut.length)),
        List.take_take, Nat.min_eq_left (by omega)]
      change outDir ++ _ = _
      rw [hslot_eq, houtProj_eq]
    have hsplit_all : outVals = outDir ++ (outProj ++ outChild) := by
      conv => lhs; rw [← List.take_append_drop (borrowsOut.length + projMutOut.length) outVals, hsplit_slot]
      simp only [outChild, List.append_assoc]
    have hallOut_tys' : A.allOutSlotData.map Prod.snd =
        borrowsOut.map (fun kp => eraseTyData kp.2) ++
          (A.projs.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd := by
      rw [hallOut_tys, hnest_nil, List.map_nil, List.nil_append]
    have hmap_sym_ss : ((projMutOut_dir ++ projMutOut_nestSym).map Prod.fst).map (giveBackDataTy [r]) =
        projMutOut_dir.map fun q => giveBackDataTy [r] q.1 := by
      rw [hns, List.append_nil, List.map_map]; rfl
    have hslot_eq_flat : flattenDataValsToTys srcSlotTys (A.allOutSlotData.map Prod.snd)
        (outVals.take (borrowsOut.length + projMutOut.length)) = outDir ++ flatSym := by
      rw [hsplit_slot, hsrcSlotTys, hpm_eq', hallOut_tys']
      exact flattenDataValsToTys_append_self_left (borrowsOut.map fun kp => eraseTyData kp.2)
        _ _ outDir outProj (by simpa [outDir, List.length_map] using hdir_len)
    have hall_eq_flat : flattenDataValsToTys (srcSlotTys ++ childTys)
        (A.allOutSlotData.map Prod.snd ++ childTys) outVals = (outDir ++ flatSym) ++ outChild := by
      rw [hsplit_all, hsrcSlotTys, hpm_eq', hallOut_tys']
      simp only [List.append_assoc]
      rw [flattenDataValsToTys_append_self_left (borrowsOut.map fun kp => eraseTyData kp.2)
        _ _ outDir _ (by simpa [outDir, List.length_map] using hdir_len)]
      rw [← hmap_sym_ss, (FlattenTargetMatchList.flatten_append hshSym).1]
      rw [flattenDataValsToTys_self childTys outChild hlen_child, hmap_sym_ss]
    have hlen_slots : (outDir ++ flatSym).length = A.allOutSlotData.length := by
      rw [List.length_append, hdir_len, hlen_flatSym, hlen_allOut, hnest_nil, List.length_nil, Nat.add_zero]
    have htake_slots : (flattenDataValsToTys (srcSlotTys ++ childTys)
        (A.allOutSlotData.map Prod.snd ++ childTys) outVals).take A.allOutSlotData.length =
        outDir ++ flatSym := by rw [hall_eq_flat, List.take_left' hlen_slots]
    have hdrop_slots : (flattenDataValsToTys (srcSlotTys ++ childTys)
        (A.allOutSlotData.map Prod.snd ++ childTys) outVals).drop A.allOutSlotData.length = outChild := by
      rw [hall_eq_flat, List.drop_left' hlen_slots]
    have hlen_total : (flattenDataValsToTys (srcSlotTys ++ childTys)
        (A.allOutSlotData.map Prod.snd ++ childTys) outVals).length =
        A.allOutSlotData.length + childTys.length := by
      rw [hall_eq_flat, List.length_append, hlen_slots, hlen_child]
    have hbm_take : (outDir ++ flatSym).take A.numBorrowsMutI = outDir :=
      List.take_left' (by rw [hdir_len, hlen_bms, hnest_nil, List.length_nil, Nat.add_zero])
    have hbm_drop : (outDir ++ flatSym).drop A.numBorrowsMutI = flatSym :=
      List.drop_left' (by rw [hdir_len, hlen_bms, hnest_nil, List.length_nil, Nat.add_zero])
    isplitl []
    · ipureintro
      refine ⟨?_, ?_, hlen_total⟩
      · rw [htake_slots, ← hpm_eq', hslot_eq_flat]
      · exact hdrop_slots.trans (by dsimp only [outChild]; rw [hpm_eq'])
    rw [htake_slots, hbm_take, hbm_drop]
    isplitl [Hbm_c]
    · rw [hbms_eq, hnest_nil, List.append_nil]
      iapply hbm_dir_ent; iexact Hbm_c
    · have hlen_op : outProj.length = (projMutOut_dir ++ projMutOut_nestSym).length := by
        dsimp only [outProj]
        rw [hns, List.append_nil, ← hpm_eq', List.length_take, List.length_drop, hlen_out]; omega
      have hflat_rw : flatSym = flattenDataValsToTys
          ((projMutOut_dir ++ projMutOut_nestSym).map fun q => giveBackDataTy [r] q.1)
          ((A.projs.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) outProj := by
        simp [flatSym, hns]
      rw [hflat_rw]
      iapply hpm_out' outProj hlen_op
      iexact Hpm_c

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem mainWaits_inputs_eq_dg (ctx' : NestedResCtx GF)
    (remAbs : RegionVar → List DataVal → IProp GF)
    (outlEdge : RegionVar → RegionVar → List DataVal → IProp GF)
    (remAbsShr : RegionVar → IProp GF)
    (outlEdgeShr : RegionVar → RegionVar → IProp GF)
    {r : RegionVar} {id_pipe aid_main : AbsId} {isInner : Bool}
    {remPipeLen : Nat} {outlInEdges : List (RegionVar × Nat)} {outlInIds : List AbsId}
    (hpipe : isInner = Bool.true →
      (ctx'.edgeChildTys id_pipe aid_main).length = remPipeLen ∧
      (∀ xs, remAbs r xs ⊣⊢ ctx'.remAbs id_pipe aid_main xs) ∧
      (remAbsShr r ⊣⊢ ctx'.remAbsShr id_pipe aid_main))
    (hfa_outl : List.Forall₂ (fun p pid =>
      (ctx'.edgeChildTys pid aid_main).length = p.2 ∧
      ∀ xs, outlEdge p.1 r xs ⊣⊢ ctx'.remAbs pid aid_main xs) outlInEdges outlInIds)
    (hfa_outl_shr : List.Forall₂ (fun p pid =>
      outlEdgeShr p.1 r ⊣⊢ ctx'.remAbsShr pid aid_main) outlInEdges outlInIds) :
    let nRem := if isInner then remPipeLen else 0
    let waitsOn := (if isInner then [id_pipe] else []) ++ outlInIds
    (absChildOutShrInputs (GF := GF) ctx' aid_main waitsOn ⊢
      (if isInner then remAbsShr r else iprop(emp)) ∗
      ([∗list] p ∈ outlInEdges, outlEdgeShr p.1 r)) ∧
    (∀ hvs : List DataVal,
      hvs.length = nRem + (outlInEdges.map Prod.snd).sum →
      absChildOutInputs (GF := GF) ctx' aid_main waitsOn hvs ⊢
        (if isInner then remAbs r (hvs.take nRem) else iprop(emp)) ∗
        concreteChildEdgesIn outlEdge r outlInEdges (hvs.drop nRem)) := by
  have hsum_outl : (outlInIds.map fun pid => (ctx'.edgeChildTys pid aid_main).length).sum =
      (outlInEdges.map Prod.snd).sum := by
    clear hpipe hfa_outl_shr
    induction hfa_outl with
    | nil => rfl
    | cons h0 _ ih => simp [h0.1, ih]
  have houtl_shr := concreteChildEdgesShrIn_iff_absChildOutShrInputs outlEdgeShr ctx' r aid_main hfa_outl_shr
  cases isInner with
  | false =>
    simp only [↓reduceIte, Bool.false_eq_true, List.nil_append, Nat.zero_add]
    refine ⟨?_, fun hvs _ => ?_⟩
    · iintro H; isplitl []; · ipureintro; trivial
      · iapply houtl_shr.mpr; iexact H
    · have houtl_in := concreteChildEdgesIn_iff_absChildOutInputs outlEdge ctx' r aid_main (hvs := hvs) hfa_outl
      iintro H; isplitl []; · ipureintro; trivial
      · rw [List.drop_zero]; iapply houtl_in.mpr; iexact H
  | true =>
    obtain ⟨hlen_p, hrem_p, hrem_sp⟩ := hpipe rfl
    simp only [↓reduceIte, List.singleton_append]
    refine ⟨?_, fun hvs hlen => ?_⟩
    · dsimp only [absChildOutShrInputs]
      iintro ⟨Hp, Hrest⟩
      isplitl [Hp]; · iapply hrem_sp.mpr; iexact Hp
      · iapply houtl_shr.mpr; iexact Hrest
    · have hle_rem : remPipeLen ≤ hvs.length := by omega
      dsimp only [absChildOutInputs]
      rw [hlen_p]
      simp only [hle_rem, ↓reduceIte]
      have houtl_in := concreteChildEdgesIn_iff_absChildOutInputs outlEdge ctx' r aid_main
        (hvs := hvs.drop remPipeLen) hfa_outl
      iintro ⟨Hp, Hrest⟩
      isplitl [Hp]; · iapply (hrem_p _).mpr; iexact Hp
      · iapply houtl_in.mpr; iexact Hrest

theorem concreteAbsInterpDagMainG_pureShr
    {γt : LLBC.ThreadId} {E : CoPset}
    {L' : Loan → LLBC.Loan} {S' : ShrCtx} {S_sym' : SymCtx}
    {ctx' : NestedResCtx GF}
    {r : RegionVar} {isInner : Bool} {id_pipe : AbsId}
    {A : RegionAbs}
    {projShrIn : List (Ty × LLBC.Val)}
    {remPipeLen : Nat} {outlInEdges : List (RegionVar × Nat)} {outlInIds : List AbsId}
    {projShrOut : List (Ty × LLBC.Val)}
    {nestOutTargets outlOutTargets : List (RegionVar × Nat)}
    {nestOutIds outlOutIds : List AbsId}
    {shrs_r inShrs_r : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {tok_rets tok_shrs tok_symIn tok_args tok_inShrs tok_symOut : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {outlEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {outerChildEdgeShr outlEdgeShr : RegionVar → RegionVar → IProp GF}
    {pureShr : Bool}
    (hwaits : A.waitsOn = (if isInner then [id_pipe] else []) ++ outlInIds)
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → A.noPureShr = Bool.false → pureShr = Bool.true)
    (hpipe_edge : isInner = Bool.true →
      (ctx'.edgeChildTys id_pipe A.absId).length = remPipeLen ∧
      (∀ xs, remAbs r xs ⊣⊢ ctx'.remAbs id_pipe A.absId xs) ∧
      (remAbsShr r ⊣⊢ ctx'.remAbsShr id_pipe A.absId))
    (hfa_outlIn : List.Forall₂ (fun p pid =>
      (ctx'.edgeChildTys pid A.absId).length = p.2 ∧
      ∀ xs, outlEdge p.1 r xs ⊣⊢ ctx'.remAbs pid A.absId xs) outlInEdges outlInIds)
    (hfa_outlIn_shr : List.Forall₂ (fun p pid =>
      outlEdgeShr p.1 r ⊣⊢ ctx'.remAbsShr pid A.absId) outlInEdges outlInIds)
    (hcons_eq : ctx'.consumers A.absId = nestOutIds ++ outlOutIds)
    (hfa_nestOut_shr : List.Forall₂ (fun t cid =>
      outerChildEdgeShr r t.1 ⊣⊢ ctx'.remAbsShr A.absId cid) nestOutTargets nestOutIds)
    (hfa_outlOut_shr : List.Forall₂ (fun t cid =>
      outlEdgeShr r t.1 ⊣⊢ ctx'.remAbsShr A.absId cid) outlOutTargets outlOutIds)
    (hno_pend_all : ∀ p ∈ A.projs, p.isPending = Bool.false)
    (hps_in' : absProjShrInputs (GF := GF) γt S_sym' A.projs ⊢
        rawShrTokBag γt tok_symIn ∗ concreteProjShr γt r projShrIn)
    (hps_out' : rawShrTokBag (GF := GF) γt tok_symOut ∗ concreteProjShr γt r projShrOut ⊢
        absProjShrOutputs γt S_sym' A.projs)
    (hshrs_perm : tok_rets.Perm (tok_shrs ++ tok_symIn))
    (hall_shrs_perm : tok_args.Perm (tok_inShrs ++ tok_symOut))
    (hmap_shrs : shrs_r.map (fun x => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) = tok_shrs)
    (hmap_inShrs : inShrs_r.map (fun x => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) = tok_inShrs)
    (hS_shrs_f : ∀ x ∈ shrs_r, ∃ hv, S' x.2.1 = some (x.2.2.2, hv))
    (hS_in_f : ∀ x ∈ inShrs_r, ∃ hv, S' x.2.1 = some (x.2.2.2, hv)) :
    (⌜pureShr = Bool.true⌝ -∗
      rawShrTokBag γt tok_rets -∗
      concreteProjShr γt r projShrIn -∗
      (if isInner then remAbsShr r else iprop(emp)) -∗
      ([∗list] p ∈ outlInEdges, outlEdgeShr p.1 r) ={E}=∗
        rawShrTokBag γt tok_args ∗
        concreteProjShr γt r projShrOut ∗
        ([∗list] p ∈ nestOutTargets, outerChildEdgeShr r p.1) ∗
        ([∗list] p ∈ outlOutTargets, outlEdgeShr r p.1)) ⊢
      (⌜LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true ∧ A.noPureShr = Bool.false⌝ -∗
        ∀ (ls_in : List Loan),
          ⌜ls_in.Nodup ∧ (∀ ℓ, ((shrFoldNested shrs_r) ℓ).isSome = Bool.true → ℓ ∈ ls_in)⌝ -∗
          shrTokBag γt L' S' (shrFoldNested shrs_r) ls_in -∗
          rawShrTokBag γt [] -∗
          absProjShrInputs γt S_sym' A.projs -∗
          absPendingProjShrInputs γt ctx' A.projs -∗
          absChildOutShrInputs ctx' A.absId A.waitsOn -∗
          extraShrEval [] ={E}=∗
            ∃ (ls_out : List Loan),
              ⌜ls_out.Nodup ∧ (∀ ℓ, ((shrFoldNested inShrs_r) ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
              shrTokBag γt L' S' (shrFoldNested inShrs_r) ls_out ∗
              absProjShrOutputs γt S_sym' A.projs ∗
              absPendingProjShrOutputs γt E ctx' A.projs ∗
              absChildOutShrOutputs ctx' A.absId (ctx'.consumers A.absId) ∗
              extraShrEval []) := by
  have hnoPend := absPendingProj_of_noPending (GF := GF) (γt := γt) (M := E) (ctx := ctx')
    (inTable := []) hno_pend_all
  have hwaits_bridge := mainWaits_inputs_eq_dg ctx' remAbs outlEdge remAbsShr outlEdgeShr
    hpipe_edge hfa_outlIn hfa_outlIn_shr
  iintro Hpure_conc %hp %ls_in ⟨%hnd_in, %hcov_in⟩ Hshr _ Hpsi _ Hch_shr _
  irevert Hch_shr; rw [hwaits]; iintro Hch_shr
  icases hwaits_bridge.1 $$ Hch_shr with ⟨HremShr_c, HoutlShr_c⟩
  have hq_raw : shrTokBag (GF := GF) γt L' S' (shrFoldNested shrs_r) ls_in ⊢
      rawShrTokBag γt tok_shrs := by
    rw [← hmap_shrs]; exact shrTokBag_ent_rawShrTokBag hnd_in hcov_in hS_shrs_f
  ihave Hqraw := hq_raw $$ Hshr
  icases hps_in' $$ Hpsi with ⟨Hsym_ret, Hcp_in⟩
  have hret_tok : rawShrTokBag (GF := GF) γt tok_shrs ∗ rawShrTokBag γt tok_symIn ⊢
      rawShrTokBag γt tok_rets := by
    iintro ⟨H1, H2⟩
    iapply (rawShrTokBag_perm_ns hshrs_perm).mpr
    iapply (rawShrTokBag_append_ns (GF := GF) (γt := γt) _ _).mpr
    iframe H1 H2
  ihave Htok_in := hret_tok $$ [Hqraw Hsym_ret]
  · iframe Hqraw Hsym_ret
  imod Hpure_conc $$ %(hpure hp.1 hp.2) Htok_in Hcp_in HremShr_c HoutlShr_c with
    ⟨Hshr_out, Hcp_out, HnestShr_out, HoutlShr_out⟩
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
  · rw [hnoPend.2.2.2.2.2]; ipureintro; trivial
  isplitl [HnestShr_out HoutlShr_out]
  · rw [hcons_eq]
    iapply (absChildOutShrOutputs_append_dg ctx' A.absId nestOutIds outlOutIds)
    isplitl [HnestShr_out]
    · iapply (concreteChildEdgesShrOut_iff_absChildOutShrOutputs outerChildEdgeShr ctx' r A.absId hfa_nestOut_shr).mp
      iexact HnestShr_out
    · iapply (concreteChildEdgesShrOut_iff_absChildOutShrOutputs outlEdgeShr ctx' r A.absId hfa_outlOut_shr).mp
      iexact HoutlShr_out
  · dsimp only [extraShrEval, List.foldr_nil]; ipureintro; trivial

theorem concreteAbsInterpDagMainG_mutRun_prep
    {γt : LLBC.ThreadId} {E : CoPset}
    {L' : Loan → LLBC.Loan} {S' : ShrCtx} {S_sym' : SymCtx}
    {ctx' : NestedResCtx GF}
    {r : RegionVar} {isInner : Bool} {id_pipe : AbsId}
    {A : RegionAbs}
    {loansIn : List (LLBC.Loan × Ty)} {projMutIn projShrIn : List (Ty × LLBC.Val)}
    {remPipeLen : Nat} {outlInEdges : List (RegionVar × Nat)} {outlInIds : List AbsId}
    {shrs_r : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {tok_rets tok_shrs tok_symIn : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {outlEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {outlEdgeShr : RegionVar → RegionVar → IProp GF}
    {srcSlotTys : List DataTy} {b_main : BackClosure Eff}
    (hwaits : A.waitsOn = (if isInner then [id_pipe] else []) ++ outlInIds)
    (hpipe_edge : isInner = Bool.true →
      (ctx'.edgeChildTys id_pipe A.absId).length = remPipeLen ∧
      (∀ xs, remAbs r xs ⊣⊢ ctx'.remAbs id_pipe A.absId xs) ∧
      (remAbsShr r ⊣⊢ ctx'.remAbsShr id_pipe A.absId))
    (hfa_outlIn : List.Forall₂ (fun p pid =>
      (ctx'.edgeChildTys pid A.absId).length = p.2 ∧
      ∀ xs, outlEdge p.1 r xs ⊣⊢ ctx'.remAbs pid A.absId xs) outlInEdges outlInIds)
    (hfa_outlIn_shr : List.Forall₂ (fun p pid =>
      outlEdgeShr p.1 r ⊣⊢ ctx'.remAbsShr pid A.absId) outlInEdges outlInIds)
    (hno_pend_all : ∀ p ∈ A.projs, p.isPending = Bool.false)
    (hfa_loans : List.Forall₂ (fun a b => L' a.1 = b.1 ∧ a.2 = b.2) (regionAbsLoanMutTys A) loansIn)
    (hlen_loans : A.numLoansMutI = loansIn.length)
    (hlen_projLoans : A.projLoansData.length = projMutIn.length)
    (hlen_inSlots : A.numInSlots = loansIn.length + projMutIn.length)
    (hlen_allIn : (A.allInSlotData ctx'.edgeChildTys).length =
      (loansIn.length + projMutIn.length) +
      ((if isInner then remPipeLen else 0) + (outlInEdges.map Prod.snd).sum))
    (hpm_in' : ∀ hvs, hvs.length = projMutIn.length →
        absProjMutInputs (GF := GF) γt S_sym' A.projs hvs ⊢ concreteProjMut γt r projMutIn hvs)
    (hps_in' : absProjShrInputs (GF := GF) γt S_sym' A.projs ⊢
        rawShrTokBag γt tok_symIn ∗ concreteProjShr γt r projShrIn)
    (hshrs_perm : tok_rets.Perm (tok_shrs ++ tok_symIn))
    (hmap_shrs : shrs_r.map (fun x => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) = tok_shrs)
    (hS_shrs_f : ∀ x ∈ shrs_r, ∃ hv, S' x.2.1 = some (x.2.2.2, hv))
    {mainIns : List DataVal} {nestedIns : List (LLBC.Val × ShrList)}
    {Φ_panic : IProp GF} {Ψ : List DataVal → IProp GF} {ls_in : List Loan}
    (hlen_ins : mainIns.length = (A.allInSlotData ctx'.edgeChildTys).length)
    (hnd_in : ls_in.Nodup)
    (hcov_in : ∀ ℓ, ((shrFoldNested shrs_r) ℓ).isSome = Bool.true → ℓ ∈ ls_in) :
    let nRem := if isInner then remPipeLen else 0
    let srcTys := srcSlotTys ++ A.childOutTys
    let tgtTys := A.allOutSlotData.map Prod.snd ++ A.childOutTys
    let b_wrapped := if srcTys == tgtTys then b_main else wrapNestedMainBack srcTys tgtTys b_main
    let postWrap : List DataVal → IProp GF := fun outVals =>
      if srcTys == tgtTys then Ψ outVals
      else LeanDev.ITree.Iris.wpMWith E Φ_panic
        (_root_.LeanDev.ITree.ITree.ret (E := _root_.LeanDev.ITree.BaseE ⊕ₑ Eff)
          (flattenDataValsToTys srcTys tgtTys outVals)) Ψ
    LeanDev.ITree.Iris.wpMWith E Φ_panic (b_wrapped mainIns) Ψ ∗
      absMutLoanInputsNested γt L' (regionAbsLoanMutTys A) (mainIns.take A.numLoansMut) nestedIns ∗
      absProjMutInputs γt S_sym' A.projs ((mainIns.drop A.numLoansMut).take A.projLoansData.length) ∗
      absChildOutInputs ctx' A.absId A.waitsOn (mainIns.drop (A.numInSlots + A.pendingProjLoansData.length)) ∗
      absChildOutShrInputs ctx' A.absId A.waitsOn ∗
      shrTokBag γt L' S' (shrFoldNested shrs_r) ls_in ∗
      absProjShrInputs γt S_sym' A.projs ⊢
      ⌜mainIns.length = loansIn.length + projMutIn.length + nRem + (outlInEdges.map Prod.snd).sum⌝ ∗
      LeanDev.ITree.Iris.wpMWith E Φ_panic (b_main mainIns) postWrap ∗
      absMutLoanInputsNested γt id loansIn (mainIns.take loansIn.length) nestedIns ∗
      concreteProjMut γt r projMutIn ((mainIns.drop loansIn.length).take projMutIn.length) ∗
      (if isInner then remAbs r ((mainIns.drop (loansIn.length + projMutIn.length)).take nRem) else iprop(emp)) ∗
      (if isInner then remAbsShr r else iprop(emp)) ∗
      concreteChildEdgesIn outlEdge r outlInEdges (mainIns.drop (loansIn.length + projMutIn.length + nRem)) ∗
      ([∗list] p ∈ outlInEdges, outlEdgeShr p.1 r) ∗
      rawShrTokBag γt tok_rets ∗
      concreteProjShr γt r projShrIn := by
  intro nRem srcTys tgtTys b_wrapped postWrap
  have hnoPend := absPendingProj_of_noPending (GF := GF) (γt := γt) (M := E) (ctx := ctx')
    (inTable := []) hno_pend_all
  have hpendIn_len : A.pendingProjLoansData.length = 0 := by
    dsimp only [RegionAbs.pendingProjLoansData]; rw [hnoPend.1]; rfl
  have hwaits_bridge := mainWaits_inputs_eq_dg ctx' remAbs outlEdge remAbsShr outlEdgeShr
    hpipe_edge hfa_outlIn hfa_outlIn_shr
  iintro ⟨Hwp, Hmut, Hpmut, Hch, Hch_shr, Hshr, Hpsi⟩
  have hlen_ins' : mainIns.length = loansIn.length + projMutIn.length + nRem +
      (outlInEdges.map Prod.snd).sum := by
    rw [hlen_allIn] at hlen_ins
    dsimp only [nRem]
    omega
  have hnumLoans_eq : A.numLoansMut = A.numLoansMutI := by
    simp only [RegionAbs.numLoansMut, RegionAbs.numLoansMutI]
  have hloans_take : mainIns.take A.numLoansMut = mainIns.take loansIn.length := by
    rw [hnumLoans_eq, hlen_loans]
  have hpm_drop : (mainIns.drop A.numLoansMut).take A.projLoansData.length =
      (mainIns.drop loansIn.length).take projMutIn.length := by
    rw [hnumLoans_eq, hlen_loans, hlen_projLoans]
  have hpm_len : ((mainIns.drop loansIn.length).take projMutIn.length).length =
      projMutIn.length := by rw [List.length_take, List.length_drop]; omega
  have hch_drop : mainIns.drop (A.numInSlots + A.pendingProjLoansData.length) =
      mainIns.drop (loansIn.length + projMutIn.length) := by
    rw [hlen_inSlots, hpendIn_len, Nat.add_zero]
  irevert Hmut Hpmut Hch
  rw [hloans_take, hpm_drop, hch_drop]
  iintro Hmut Hpmut Hch
  irevert Hmut; rw [absMutLoanInputsNested_map_loans_dg hfa_loans]; iintro Hmut
  ihave Hpmut_c := hpm_in' ((mainIns.drop loansIn.length).take projMutIn.length) hpm_len $$ Hpmut
  have hdp_ch_len : (mainIns.drop (loansIn.length + projMutIn.length)).length =
      nRem + (outlInEdges.map Prod.snd).sum := by
    rw [List.length_drop, hlen_ins']; omega
  irevert Hch Hch_shr; rw [hwaits]; iintro Hch Hch_shr
  icases (hwaits_bridge.2 (mainIns.drop (loansIn.length + projMutIn.length)) hdp_ch_len) $$ Hch with
    ⟨Hrem_c, HoutlIn_c⟩
  irevert HoutlIn_c
  rw [List.drop_drop]
  iintro HoutlIn_c
  icases hwaits_bridge.1 $$ Hch_shr with ⟨HremShr_c, HoutlShr_c⟩
  have hq_raw : shrTokBag (GF := GF) γt L' S' (shrFoldNested shrs_r) ls_in ⊢
      rawShrTokBag γt tok_shrs := by
    rw [← hmap_shrs]; exact shrTokBag_ent_rawShrTokBag hnd_in hcov_in hS_shrs_f
  ihave Hqraw := hq_raw $$ Hshr
  icases hps_in' $$ Hpsi with ⟨Hsym_ret, Hcp_in⟩
  have hret_tok : rawShrTokBag (GF := GF) γt tok_shrs ∗ rawShrTokBag γt tok_symIn ⊢
      rawShrTokBag γt tok_rets := by
    iintro ⟨H1, H2⟩
    iapply (rawShrTokBag_perm_ns hshrs_perm).mpr
    iapply (rawShrTokBag_append_ns (GF := GF) (γt := γt) _ _).mpr
    iframe H1 H2
  ihave Htok_in := hret_tok $$ [Hqraw Hsym_ret]
  · iframe Hqraw Hsym_ret
  have hwp_split : LeanDev.ITree.Iris.wpMWith E Φ_panic (b_wrapped mainIns) Ψ ⊢
      LeanDev.ITree.Iris.wpMWith E Φ_panic (b_main mainIns) postWrap := by
    dsimp only [b_wrapped, postWrap]
    by_cases heq : (srcTys == tgtTys) = Bool.true
    · simp only [heq, ↓reduceIte]; exact .rfl
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      dsimp only [wrapNestedMainBack, LeanDev.ITree.Iris.wpMWith]
      rw [LeanDev.ITree.Iris.wpWith_bind_eq]
  ihave Hwp' := hwp_split $$ Hwp
  isplitl []; · ipureintro; exact hlen_ins'
  iframe Hwp' Hmut Hpmut_c Hrem_c HremShr_c HoutlIn_c HoutlShr_c Htok_in Hcp_in

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem concreteAbsInterpDagMainG_childEdges_post
    {ctx' : NestedResCtx GF} {r : RegionVar} {A : RegionAbs}
    {borrowsOut : List (LLBC.Loan × Ty)} {projMutOut : List (Ty × LLBC.Val)}
    {nestOutTargets outlOutTargets : List (RegionVar × Nat)}
    {nestOutIds outlOutIds : List AbsId}
    {outerChildEdge outlEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {outerChildEdgeShr outlEdgeShr : RegionVar → RegionVar → IProp GF}
    {outVals : List DataVal}
    (hcons_eq : ctx'.consumers A.absId = nestOutIds ++ outlOutIds)
    (hfa_nestOut : List.Forall₂ (fun t cid =>
      (ctx'.edgeChildTys A.absId cid).length = t.2 ∧
      ∀ xs, outerChildEdge r t.1 xs ⊣⊢ ctx'.remAbs A.absId cid xs) nestOutTargets nestOutIds)
    (hfa_outlOut : List.Forall₂ (fun t cid =>
      (ctx'.edgeChildTys A.absId cid).length = t.2 ∧
      ∀ xs, outlEdge r t.1 xs ⊣⊢ ctx'.remAbs A.absId cid xs) outlOutTargets outlOutIds)
    (hfa_nestOut_shr : List.Forall₂ (fun t cid =>
      outerChildEdgeShr r t.1 ⊣⊢ ctx'.remAbsShr A.absId cid) nestOutTargets nestOutIds)
    (hfa_outlOut_shr : List.Forall₂ (fun t cid =>
      outlEdgeShr r t.1 ⊣⊢ ctx'.remAbsShr A.absId cid) outlOutTargets outlOutIds)
    (hlen_out : outVals.length = borrowsOut.length + projMutOut.length +
      (nestOutTargets.map Prod.snd).sum + (outlOutTargets.map Prod.snd).sum) :
    concreteChildEdgesOut outerChildEdge r nestOutTargets
        ((outVals.drop (borrowsOut.length + projMutOut.length)).take (nestOutTargets.map Prod.snd).sum) ∗
      concreteChildEdgesOut outlEdge r outlOutTargets
        (outVals.drop (borrowsOut.length + projMutOut.length + (nestOutTargets.map Prod.snd).sum)) ∗
      ([∗list] p ∈ nestOutTargets, outerChildEdgeShr r p.1) ∗
      ([∗list] p ∈ outlOutTargets, outlEdgeShr r p.1) ⊢
      absChildOutOutputs (GF := GF) ctx' A.absId (ctx'.consumers A.absId)
          (outVals.drop (borrowsOut.length + projMutOut.length)) ∗
        absChildOutShrOutputs ctx' A.absId (ctx'.consumers A.absId) := by
  have hsum_aux : ∀ {P : RegionVar → List DataVal → IProp GF} {ts cids},
      List.Forall₂ (fun t cid =>
        (ctx'.edgeChildTys A.absId cid).length = t.2 ∧ ∀ xs, P t.1 xs ⊣⊢ ctx'.remAbs A.absId cid xs) ts cids →
      (cids.map fun cid => (ctx'.edgeChildTys A.absId cid).length).sum = (ts.map Prod.snd).sum := by
    intro P ts cids hfa
    induction hfa with | nil => rfl | cons h0 _ ih => simp [h0.1, ih]
  have hsum_nestOut : (nestOutIds.map fun cid => (ctx'.edgeChildTys A.absId cid).length).sum =
      (nestOutTargets.map Prod.snd).sum := hsum_aux hfa_nestOut
  have hsum_outlOut : (outlOutIds.map fun cid => (ctx'.edgeChildTys A.absId cid).length).sum =
      (outlOutTargets.map Prod.snd).sum := hsum_aux hfa_outlOut
  iintro ⟨Hnest_out, Houtl_out, HnestShr_out, HoutlShr_out⟩
  rw [hcons_eq]
  isplitl [Hnest_out Houtl_out]
  · have hlen_ch_out : (outVals.drop (borrowsOut.length + projMutOut.length)).length =
        (nestOutIds.map fun cid => (ctx'.edgeChildTys A.absId cid).length).sum +
        (outlOutIds.map fun cid => (ctx'.edgeChildTys A.absId cid).length).sum := by
      rw [List.length_drop, hsum_nestOut, hsum_outlOut, hlen_out]; omega
    iapply (absChildOutOutputs_append_dg ctx' A.absId hlen_ch_out)
    rw [hsum_nestOut]
    have hdp_outl : (outVals.drop (borrowsOut.length + projMutOut.length)).drop (nestOutTargets.map Prod.snd).sum =
        outVals.drop (borrowsOut.length + projMutOut.length + (nestOutTargets.map Prod.snd).sum) := by
      rw [List.drop_drop, Nat.add_comm]
    rw [hdp_outl]
    isplitl [Hnest_out]
    · iapply (concreteChildEdgesOut_iff_absChildOutOutputs outerChildEdge ctx' r A.absId hfa_nestOut).mp
      iexact Hnest_out
    · iapply (concreteChildEdgesOut_iff_absChildOutOutputs outlEdge ctx' r A.absId hfa_outlOut).mp
      iexact Houtl_out
  · iapply (absChildOutShrOutputs_append_dg ctx' A.absId nestOutIds outlOutIds)
    isplitl [HnestShr_out]
    · iapply (concreteChildEdgesShrOut_iff_absChildOutShrOutputs outerChildEdgeShr ctx' r A.absId hfa_nestOut_shr).mp
      iexact HnestShr_out
    · iapply (concreteChildEdgesShrOut_iff_absChildOutShrOutputs outlEdgeShr ctx' r A.absId hfa_outlOut_shr).mp
      iexact HoutlShr_out

theorem concreteAbsInterpDagMainG_mutRun_post
    {γt : LLBC.ThreadId} {E : CoPset}
    {L' : Loan → LLBC.Loan} {S' : ShrCtx} {S_sym' : SymCtx}
    {ctx' : NestedResCtx GF}
    {r : RegionVar} {A : RegionAbs}
    {loansIn : List (LLBC.Loan × Ty)}
    {borrowsOut : List (LLBC.Loan × Ty)}
    {projMutOut projShrOut : List (Ty × LLBC.Val)}
    {nestOutTargets outlOutTargets : List (RegionVar × Nat)}
    {nestOutIds outlOutIds : List AbsId}
    {inShrs_r : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {tok_args tok_inShrs tok_symOut : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {outerChildEdge outlEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {outerChildEdgeShr outlEdgeShr : RegionVar → RegionVar → IProp GF}
    {srcSlotTys : List DataTy}
    (hcons_eq : ctx'.consumers A.absId = nestOutIds ++ outlOutIds)
    (hfa_nestOut : List.Forall₂ (fun t cid =>
      (ctx'.edgeChildTys A.absId cid).length = t.2 ∧
      ∀ xs, outerChildEdge r t.1 xs ⊣⊢ ctx'.remAbs A.absId cid xs) nestOutTargets nestOutIds)
    (hfa_outlOut : List.Forall₂ (fun t cid =>
      (ctx'.edgeChildTys A.absId cid).length = t.2 ∧
      ∀ xs, outlEdge r t.1 xs ⊣⊢ ctx'.remAbs A.absId cid xs) outlOutTargets outlOutIds)
    (hfa_nestOut_shr : List.Forall₂ (fun t cid =>
      outerChildEdgeShr r t.1 ⊣⊢ ctx'.remAbsShr A.absId cid) nestOutTargets nestOutIds)
    (hfa_outlOut_shr : List.Forall₂ (fun t cid =>
      outlEdgeShr r t.1 ⊣⊢ ctx'.remAbsShr A.absId cid) outlOutTargets outlOutIds)
    (hchild_len : A.childOutTys.length =
      (nestOutTargets.map Prod.snd).sum + (outlOutTargets.map Prod.snd).sum)
    (hchildTys_ctx : (ctx'.childTys A.absId).length = A.childOutTys.length)
    (hsrcSlotTys : srcSlotTys = borrowsOut.map (fun kp => eraseTyData kp.2) ++
      projMutOut.map (fun q => giveBackDataTy [r] q.1))
    (hno_pend_all : ∀ p ∈ A.projs, p.isPending = Bool.false)
    (hfa_loans : List.Forall₂ (fun a b => L' a.1 = b.1 ∧ a.2 = b.2) (regionAbsLoanMutTys A) loansIn)
    (hresLoan_loans : ∀ a ∈ regionAbsLoanMutTys A,
      isNestedMutSlot a.2 = Bool.true → ctx'.resLoan a.1 = resLoan (L' a.1))
    (hlen_loans : A.numLoansMutI = loansIn.length)
    (hlen_outSlots : A.numOutSlots = A.allOutSlotData.length)
    (hps_out' : rawShrTokBag (GF := GF) γt tok_symOut ∗ concreteProjShr γt r projShrOut ⊢
        absProjShrOutputs γt S_sym' A.projs)
    (hall_shrs_perm : tok_args.Perm (tok_inShrs ++ tok_symOut))
    (hmap_inShrs : inShrs_r.map (fun x => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) = tok_inShrs)
    (hS_in_f : ∀ x ∈ inShrs_r, ∃ hv, S' x.2.1 = some (x.2.2.2, hv))
    {mainIns outVals : List DataVal} {nestedIns : List (LLBC.Val × ShrList)}
    {Φ_panic : IProp GF} {Ψ : List DataVal → IProp GF}
    (hlen_out : outVals.length = borrowsOut.length + projMutOut.length +
      (nestOutTargets.map Prod.snd).sum + (outlOutTargets.map Prod.snd).sum) :
    let srcTys := srcSlotTys ++ A.childOutTys
    let tgtTys := A.allOutSlotData.map Prod.snd ++ A.childOutTys
    let mainOuts := flattenDataValsToTys srcTys tgtTys outVals
    let postWrap : List DataVal → IProp GF := fun ov =>
      if srcTys == tgtTys then Ψ ov
      else LeanDev.ITree.Iris.wpMWith E Φ_panic
        (_root_.LeanDev.ITree.ITree.ret (E := _root_.LeanDev.ITree.BaseE ⊕ₑ Eff)
          (flattenDataValsToTys srcTys tgtTys ov)) Ψ
    postWrap outVals ∗
      ⌜mainOuts.take A.allOutSlotData.length =
          flattenDataValsToTys srcSlotTys (A.allOutSlotData.map Prod.snd)
            (outVals.take (borrowsOut.length + projMutOut.length)) ∧
        mainOuts.drop A.allOutSlotData.length =
          outVals.drop (borrowsOut.length + projMutOut.length) ∧
        mainOuts.length = A.allOutSlotData.length + A.childOutTys.length⌝ ∗
      absMutBorrowOutputsNested (GF := GF) γt L' ctx' (regionAbsBorrowMutTys A)
        ((mainOuts.take A.allOutSlotData.length).take A.numBorrowsMutI) ∗
      absProjMutOutputs γt S_sym' A.projs
        ((mainOuts.take A.allOutSlotData.length).drop A.numBorrowsMutI) ∗
      absNestedLoanResiduals (mkConcreteDagResCtx resBor resLoan) loansIn (mainIns.take loansIn.length) nestedIns ∗
      concreteChildEdgesOut outerChildEdge r nestOutTargets
        ((outVals.drop (borrowsOut.length + projMutOut.length)).take (nestOutTargets.map Prod.snd).sum) ∗
      concreteChildEdgesOut outlEdge r outlOutTargets
        (outVals.drop (borrowsOut.length + projMutOut.length + (nestOutTargets.map Prod.snd).sum)) ∗
      ([∗list] p ∈ nestOutTargets, outerChildEdgeShr r p.1) ∗
      ([∗list] p ∈ outlOutTargets, outlEdgeShr r p.1) ∗
      rawShrTokBag γt tok_args ∗
      concreteProjShr γt r projShrOut ={E}=∗
      ∃ (allOuts : List DataVal) (ls_out : List Loan),
        ⌜allOuts.length = A.allOutSlotData.length + (ctx'.childTys A.absId).length ∧
          ls_out.Nodup ∧ (∀ ℓ, ((shrFoldNested inShrs_r) ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
        Ψ allOuts ∗
        absMutBorrowOutputsNested γt L' ctx' (regionAbsBorrowMutTys A)
          ((allOuts.take A.allOutSlotData.length).take A.numBorrowsMut) ∗
        absProjMutOutputs γt S_sym' A.projs
          (((allOuts.take A.allOutSlotData.length).take A.numOutSlots).drop A.numBorrowsMut) ∗
        absPendingProjOutputs γt E ctx' ([] ++ (A.allInSlotData ctx'.edgeChildTys).zip mainIns)
          A.projs ((allOuts.take A.allOutSlotData.length).drop A.numOutSlots) ∗
        absNestedLoanResiduals ctx' (regionAbsLoanMutTys A)
          (mainIns.take A.numLoansMut) nestedIns ∗
        absChildOutOutputs ctx' A.absId (ctx'.consumers A.absId) (allOuts.drop A.allOutSlotData.length) ∗
        absChildOutShrOutputs ctx' A.absId (ctx'.consumers A.absId) ∗
        shrTokBag γt L' S' (shrFoldNested inShrs_r) ls_out ∗
        absProjShrOutputs γt S_sym' A.projs ∗
        extraOutsEval ctx' A.absId [] (allOuts.drop A.allOutSlotData.length) ∗
        extraShrEval [] := by
  intro srcTys tgtTys mainOuts postWrap
  have hnumLoans_eq : A.numLoansMut = A.numLoansMutI := by
    simp only [RegionAbs.numLoansMut, RegionAbs.numLoansMutI]
  have hloans_take : mainIns.take A.numLoansMut = mainIns.take loansIn.length := by
    rw [hnumLoans_eq, hlen_loans]
  have hres_lift : absNestedLoanResiduals (GF := GF) (mkConcreteDagResCtx resBor resLoan)
      loansIn (mainIns.take loansIn.length) nestedIns ⊢
      absNestedLoanResiduals ctx' (regionAbsLoanMutTys A) (mainIns.take A.numLoansMut) nestedIns := by
    rw [hloans_take]
    exact absNestedLoanResiduals_dag_lift hfa_loans hresLoan_loans
  have hΨ_ent : postWrap outVals ={E}=∗ Ψ mainOuts := by
    dsimp only [postWrap]
    by_cases heq : (srcTys == tgtTys) = Bool.true
    · simp only [heq, ↓reduceIte]
      have heq' : srcTys = tgtTys := beq_iff_eq.mp heq
      have hself : mainOuts = outVals := by
        dsimp only [mainOuts]; rw [heq']
        exact flattenDataValsToTys_self tgtTys outVals (by
          have hlt : tgtTys.length = (borrowsOut.length + projMutOut.length) + A.childOutTys.length := by
            rw [← heq']; dsimp only [srcTys]; rw [List.length_append, hsrcSlotTys,
              List.length_append, List.length_map, List.length_map]
          omega)
      rw [hself]; iintro H; imodintro; iexact H
    · simp only [heq, Bool.false_eq_true, ↓reduceIte, LeanDev.ITree.Iris.wpMWith]
      rw [LeanDev.ITree.Iris.wpWith_ret]; iintro H; iexact H
  iintro ⟨HΨ_w, ⟨%hmo_tk, %hmo_dp, %hlen_mo⟩, Hbm_out, Hpm_out, Hres_c,
    Hnest_out, Houtl_out, HnestShr_out, HoutlShr_out, Hshr_out, Hcp_out⟩
  ihave HΨ_m := hΨ_ent $$ HΨ_w
  imod HΨ_m with HΨ_ret
  icases (rawShrTokBag_perm_ns hall_shrs_perm).mp $$ Hshr_out with Hsplit_out
  icases (rawShrTokBag_append_ns (GF := GF) (γt := γt) _ _).mp $$ Hsplit_out with ⟨Hin_tok, Hsym_tok⟩
  irevert Hin_tok; rw [← hmap_inShrs]; iintro Hin_tok
  imodintro
  icases (rawShrTokBag_ent_shrTokBag (GF := GF) (L := L') (S := S') hS_in_f) $$ Hin_tok with
    ⟨%ls_out, %hls_out, Hshr_bag⟩
  iexists mainOuts, ls_out
  isplitl []
  · ipureintro; exact ⟨by rw [hlen_mo, hchildTys_ctx], hls_out⟩
  iframe HΨ_ret
  have hnumBors_eq : A.numBorrowsMut = A.numBorrowsMutI := by
    simp only [RegionAbs.numBorrowsMut, RegionAbs.numBorrowsMutI]
  have htk_bor : ((mainOuts.take A.allOutSlotData.length).take A.numBorrowsMut) =
      ((mainOuts.take A.allOutSlotData.length).take A.numBorrowsMutI) := by rw [hnumBors_eq]
  have hdp_bor : ((mainOuts.take A.allOutSlotData.length).take A.numOutSlots).drop A.numBorrowsMut =
      (mainOuts.take A.allOutSlotData.length).drop A.numBorrowsMutI := by
    rw [hnumBors_eq, hlen_outSlots]
    rw [List.take_of_length_le (by rw [List.length_take]; omega)]
  have hpend_dp : (mainOuts.take A.allOutSlotData.length).drop A.numOutSlots = [] := by
    apply List.drop_eq_nil_of_le
    rw [List.length_take, hlen_mo, hlen_outSlots]; omega
  isplitl [Hbm_out]; · rw [htk_bor]; iexact Hbm_out
  isplitl [Hpm_out]; · rw [hdp_bor]; iexact Hpm_out
  isplitl []
  · rw [hpend_dp, (absPendingProj_of_noPending (GF := GF) (γt := γt) (M := E) (ctx := ctx')
      (inTable := ([] ++ (A.allInSlotData ctx'.edgeChildTys).zip mainIns)) hno_pend_all).2.2.2.2.1]
    ipureintro; trivial
  isplitl [Hres_c]
  · iapply hres_lift; iexact Hres_c
  ihave Hch_res := concreteAbsInterpDagMainG_childEdges_post hcons_eq hfa_nestOut hfa_outlOut
    hfa_nestOut_shr hfa_outlOut_shr hlen_out $$ [Hnest_out Houtl_out HnestShr_out HoutlShr_out]
  · iframe Hnest_out Houtl_out HnestShr_out HoutlShr_out
  icases Hch_res with ⟨Hch_out, HchShr_out⟩
  rw [← hmo_dp]
  iframe Hch_out HchShr_out Hshr_bag
  isplitl [Hsym_tok Hcp_out]
  · iapply hps_out'; iframe Hsym_tok Hcp_out
  isplitl []; · dsimp only [extraOutsEval, List.foldr_nil]; ipureintro; trivial
  · dsimp only [extraShrEval, List.foldr_nil]; ipureintro; trivial

/-- Convert Stage 2b `ConcreteAbsInterpDagMainG` (for both `isInner = true` and `false`)
    into `OwnAbsEntryNested` for `main_r`, given the pure-shared and mutable-run branch reductions. -/
theorem concreteAbsInterpDagMainG_to_ownAbsEntry
    {γt : LLBC.ThreadId} {E : CoPset}
    {L' : Loan → LLBC.Loan} {S' : ShrCtx} {S_sym' : SymCtx}
    {ρ_abs : SemEnv Eff} {ctx' : NestedResCtx GF}
    {fracsReq' fracsOut' : AbsId → FracMap}
    {r : RegionVar} {isInner : Bool}
    {A : RegionAbs}
    {loansIn : List (LLBC.Loan × Ty)} {projMutIn projShrIn : List (Ty × LLBC.Val)}
    {remPipeLen : Nat} {outlInEdges : List (RegionVar × Nat)}
    {borrowsOut : List (LLBC.Loan × Ty)}
    {projMutOut projShrOut : List (Ty × LLBC.Val)}
    {nestOutTargets outlOutTargets : List (RegionVar × Nat)}
    {shrs_r inShrs_r : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {tok_rets tok_args : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {outerChildEdge outlEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {outerChildEdgeShr outlEdgeShr : RegionVar → RegionVar → IProp GF}
    {srcSlotTys : List DataTy} {b_main : BackClosure Eff} {pureShr : Bool}
    (hback_f : ρ_abs.getBack A.absId = some
      (let srcTys := srcSlotTys ++ A.childOutTys
       let tgtTys := A.allOutSlotData.map Prod.snd ++ A.childOutTys
       if srcTys == tgtTys then b_main else wrapNestedMainBack srcTys tgtTys b_main))
    (hqreq_eq : fracsReq' A.absId = shrFoldNested shrs_r)
    (hfout_eq : fracsOut' A.absId = shrFoldNested inShrs_r)
    (hqreq_dom : ∀ ℓ, ((shrFoldNested shrs_r) ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true)
    (hfout_dom : ∀ ℓ, ((shrFoldNested inShrs_r) ℓ).isSome = A.containsTopBorrowShrRes ℓ)
    (hns : A.isStatic = Bool.false)
    (hpure_branch :
      (⌜pureShr = Bool.true⌝ -∗
        rawShrTokBag γt tok_rets -∗
        concreteProjShr γt r projShrIn -∗
        (if isInner then remAbsShr r else iprop(emp)) -∗
        ([∗list] p ∈ outlInEdges, outlEdgeShr p.1 r) ={E}=∗
          rawShrTokBag γt tok_args ∗
          concreteProjShr γt r projShrOut ∗
          ([∗list] p ∈ nestOutTargets, outerChildEdgeShr r p.1) ∗
          ([∗list] p ∈ outlOutTargets, outlEdgeShr r p.1)) ⊢
      (⌜LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true ∧ A.noPureShr = Bool.false⌝ -∗
        ∀ (ls_in : List Loan),
          ⌜ls_in.Nodup ∧ (∀ ℓ, ((shrFoldNested shrs_r) ℓ).isSome = Bool.true → ℓ ∈ ls_in)⌝ -∗
          shrTokBag γt L' S' (shrFoldNested shrs_r) ls_in -∗
          rawShrTokBag γt [] -∗
          absProjShrInputs γt S_sym' A.projs -∗
          absPendingProjShrInputs γt ctx' A.projs -∗
          absChildOutShrInputs ctx' A.absId A.waitsOn -∗
          extraShrEval [] ={E}=∗
            ∃ (ls_out : List Loan),
              ⌜ls_out.Nodup ∧ (∀ ℓ, ((shrFoldNested inShrs_r) ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
              shrTokBag γt L' S' (shrFoldNested inShrs_r) ls_out ∗
              absProjShrOutputs γt S_sym' A.projs ∗
              absPendingProjShrOutputs γt E ctx' A.projs ∗
              absChildOutShrOutputs ctx' A.absId (ctx'.consumers A.absId) ∗
              extraShrEval []))
    (hmut_branch : ∀ (mainIns : List DataVal) (nestedIns : List (LLBC.Val × ShrList))
        (Φ_panic : IProp GF) (Ψ : List DataVal → IProp GF) (ls_in : List Loan),
      mainIns.length = (A.allInSlotData ctx'.edgeChildTys).length →
      ls_in.Nodup →
      (∀ ℓ, ((shrFoldNested shrs_r) ℓ).isSome = Bool.true → ℓ ∈ ls_in) →
      let srcTys := srcSlotTys ++ A.childOutTys
      let tgtTys := A.allOutSlotData.map Prod.snd ++ A.childOutTys
      let b_wrapped := if srcTys == tgtTys then b_main else wrapNestedMainBack srcTys tgtTys b_main
      (∀ (mainIns' : List DataVal) (nestedIns' : List (LLBC.Val × ShrList))
          (Φ_panic' : IProp GF) (Ψ' : List DataVal → IProp GF),
        ⌜mainIns'.length = loansIn.length + projMutIn.length + (if isInner then remPipeLen else 0) +
            (outlInEdges.map Prod.snd).sum⌝ -∗
        LeanDev.ITree.Iris.wpMWith E Φ_panic' (b_main mainIns') Ψ' -∗
        absMutLoanInputsNested γt id loansIn (mainIns'.take loansIn.length) nestedIns' -∗
        concreteProjMut γt r projMutIn ((mainIns'.drop loansIn.length).take projMutIn.length) -∗
        (if isInner then remAbs r ((mainIns'.drop (loansIn.length + projMutIn.length)).take (if isInner then remPipeLen else 0)) else iprop(emp)) -∗
        (if isInner then remAbsShr r else iprop(emp)) -∗
        concreteChildEdgesIn outlEdge r outlInEdges (mainIns'.drop (loansIn.length + projMutIn.length + (if isInner then remPipeLen else 0))) -∗
        ([∗list] p ∈ outlInEdges, outlEdgeShr p.1 r) -∗
        rawShrTokBag γt tok_rets -∗
        concreteProjShr γt r projShrIn ={E}=∗
          ∃ mainOuts : List DataVal,
            ⌜mainOuts.length = borrowsOut.length + projMutOut.length +
              (nestOutTargets.map Prod.snd).sum + (outlOutTargets.map Prod.snd).sum⌝ ∗
            Ψ' mainOuts ∗
            concreteAbsMutOutputsDag γt resBor borrowsOut (mainOuts.take borrowsOut.length) ∗
            concreteProjMut γt r projMutOut ((mainOuts.drop borrowsOut.length).take projMutOut.length) ∗
            absNestedLoanResiduals (mkConcreteDagResCtx resBor resLoan)
              loansIn (mainIns'.take loansIn.length) nestedIns' ∗
            concreteChildEdgesOut outerChildEdge r nestOutTargets
              ((mainOuts.drop (borrowsOut.length + projMutOut.length)).take (nestOutTargets.map Prod.snd).sum) ∗
            ([∗list] p ∈ nestOutTargets, outerChildEdgeShr r p.1) ∗
            concreteChildEdgesOut outlEdge r outlOutTargets
              (mainOuts.drop (borrowsOut.length + projMutOut.length + (nestOutTargets.map Prod.snd).sum)) ∗
            ([∗list] p ∈ outlOutTargets, outlEdgeShr r p.1) ∗
            rawShrTokBag γt tok_args ∗
            concreteProjShr γt r projShrOut) ∗
        LeanDev.ITree.Iris.wpMWith E Φ_panic (b_wrapped mainIns) Ψ ∗
        absMutLoanInputsNested γt L' (regionAbsLoanMutTys A) (mainIns.take A.numLoansMut) nestedIns ∗
        absProjMutInputs γt S_sym' A.projs ((mainIns.drop A.numLoansMut).take A.projLoansData.length) ∗
        absChildOutInputs ctx' A.absId A.waitsOn (mainIns.drop (A.numInSlots + A.pendingProjLoansData.length)) ∗
        absChildOutShrInputs ctx' A.absId A.waitsOn ∗
        shrTokBag γt L' S' (shrFoldNested shrs_r) ls_in ∗
        absProjShrInputs γt S_sym' A.projs ={E}=∗
          ∃ (allOuts : List DataVal) (ls_out : List Loan),
            ⌜allOuts.length = A.allOutSlotData.length + (ctx'.childTys A.absId).length ∧
              ls_out.Nodup ∧ (∀ ℓ, ((shrFoldNested inShrs_r) ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
            Ψ allOuts ∗
            absMutBorrowOutputsNested γt L' ctx' (regionAbsBorrowMutTys A)
              ((allOuts.take A.allOutSlotData.length).take A.numBorrowsMut) ∗
            absProjMutOutputs γt S_sym' A.projs
              (((allOuts.take A.allOutSlotData.length).take A.numOutSlots).drop A.numBorrowsMut) ∗
            absPendingProjOutputs γt E ctx' ([] ++ (A.allInSlotData ctx'.edgeChildTys).zip mainIns)
              A.projs ((allOuts.take A.allOutSlotData.length).drop A.numOutSlots) ∗
            absNestedLoanResiduals ctx' (regionAbsLoanMutTys A)
              (mainIns.take A.numLoansMut) nestedIns ∗
            absChildOutOutputs ctx' A.absId (ctx'.consumers A.absId) (allOuts.drop A.allOutSlotData.length) ∗
            absChildOutShrOutputs ctx' A.absId (ctx'.consumers A.absId) ∗
            shrTokBag γt L' S' (shrFoldNested inShrs_r) ls_out ∗
            absProjShrOutputs γt S_sym' A.projs ∗
            extraOutsEval ctx' A.absId [] (allOuts.drop A.allOutSlotData.length) ∗
            extraShrEval []) :
    TriplesAddrAgree L' S' (NestedShrTriple A.vals) ∗
      ConcreteAbsInterpDagMainG (GF := GF) γt E resBor resLoan remAbs outerChildEdge outlEdge
        remAbsShr outerChildEdgeShr outlEdgeShr r isInner loansIn projMutIn projShrIn
        remPipeLen outlInEdges borrowsOut projMutOut projShrOut
        nestOutTargets outlOutTargets tok_rets tok_args b_main pureShr ⊢
      OwnAbsEntryNested γt E L' S' S_sym' ρ_abs ctx' (fracsReq' A.absId) (fracsOut' A.absId)
        A [] [] [] [] := by
  rw [hqreq_eq, hfout_eq]
  dsimp only [OwnAbsEntryNested, InterpAbsNested]
  simp only [hns, Bool.false_eq_true, ↓reduceIte]
  iintro ⟨Htriples, Hconc⟩
  isplitl [Htriples]; · iexact Htriples
  irevert Hconc; dsimp only [ConcreteAbsInterpDagMainG]; iintro Hconc
  let srcTys := srcSlotTys ++ A.childOutTys
  let tgtTys := A.allOutSlotData.map Prod.snd ++ A.childOutTys
  let b_wrapped := if srcTys == tgtTys then b_main else wrapNestedMainBack srcTys tgtTys b_main
  iexists b_wrapped, [], [], iprop(emp), iprop(emp), iprop(emp)
  isplitl []
  · ipureintro; exact ⟨hback_f, hqreq_dom, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  isplitl []; · exact BI.Affine.affine
  isplitl []; · exact .rfl
  isplitl []; · exact .rfl
  isplitl []; · exact .rfl
  isplitl []; · ipureintro; exact hfout_dom
  isplit
  · icases BI.and_elim_l $$ Hconc with Hpure
    iintro %hp %ls_in %hcov Hshr Hraw _ Hpsi Hpend Hch Hext
    ihave Hps1 := hpure_branch $$ Hpure
    imod Hps1 $$ %hp %ls_in %hcov Hshr Hraw Hpsi Hpend Hch Hext with Hret
    imodintro; iexact Hret
  · icases BI.and_elim_r $$ Hconc with Hfun_conc
    iintro %mainIns %nestedIns %Φ_panic %Ψ %ls_in ⟨%hlen, %hnd, %hcov⟩
      Hwp Hmut Hpmut _ Hch Hch_shr _ _ _ _ Hshr _ _ Hpsi
    iapply (hmut_branch mainIns nestedIns Φ_panic Ψ ls_in hlen hnd hcov)
    iframe Hfun_conc Hwp Hmut Hpmut Hch Hch_shr Hshr Hpsi

theorem funSpecPostNested_dag_to_ownAbsList
    {γt : LLBC.ThreadId} {E : CoPset}
    {L' : Loan → LLBC.Loan} {S' : ShrCtx} {S_sym' : SymCtx}
    {ρ_abs : SemEnv Eff} {ctx' : NestedResCtx GF}
    {fracsReq' fracsOut' : AbsId → FracMap}
    (nestedInner : List RegionVar)
    (pipeAbs mainAbs : RegionVar → RegionAbs)
    (pipePred : RegionVar → BackClosure Eff → IProp GF)
    (mainPred : RegionVar → Bool → BackClosure Eff → IProp GF) :
    ∀ (rs : List RegionVar) (backs : List (BackClosure Eff)),
      backs.length = rs.length + (rs.filter (fun r => nestedInner.contains r)).length →
      (∀ r ∈ rs, nestedInner.contains r = Bool.true → ∀ bp,
        pipePred r bp ⊢ OwnAbsEntryNested γt E L' S' S_sym' ρ_abs ctx'
          (fracsReq' (pipeAbs r).absId) (fracsOut' (pipeAbs r).absId) (pipeAbs r) [] [] [] []) →
      (∀ r ∈ rs, ∀ bm,
        mainPred r (nestedInner.contains r) bm ⊢
          OwnAbsEntryNested γt E L' S' S_sym' ρ_abs ctx'
            (fracsReq' (mainAbs r).absId) (fracsOut' (mainAbs r).absId) (mainAbs r) [] [] [] []) →
      ([∗list] entry ∈ pairRegionsWithDagBacks rs nestedInner backs,
        let r := entry.1
        if entry.2.1 then
          match entry.2.2 with
          | [b_pipe, b_main] => iprop(pipePred r b_pipe ∗ mainPred r Bool.true b_main)
          | _ => iprop(False)
        else
          match entry.2.2 with
          | [b_main] => mainPred r Bool.false b_main
          | _ => iprop(False)) ⊢
        OwnAbsListNested (GF := GF) γt E L' S' S_sym' ρ_abs ctx' fracsReq' fracsOut'
          (rs.flatMap fun r =>
            if nestedInner.contains r then [pipeAbs r, mainAbs r] else [mainAbs r]) := by
  intro rs
  induction rs with
  | nil =>
    intro backs hlen _ _
    simp only [pairRegionsWithDagBacks, List.flatMap_nil, bigSepL, OwnAbsListNested]
    exact .rfl
  | cons r rs ih =>
    intro backs hlen hpipe hmain
    dsimp only [pairRegionsWithDagBacks, List.flatMap_cons]
    cases hni : nestedInner.contains r with
    | true =>
      have hlen' : backs.length = (rs.length + (rs.filter (fun r => nestedInner.contains r)).length) + 2 := by
        simp only [List.length_cons, List.filter_cons, hni, ↓reduceIte] at hlen; omega
      rcases backs with _ | ⟨bp, _ | ⟨bm, rest⟩⟩
      · simp at hlen'
      · simp at hlen'
      · have hlen_rest : rest.length = rs.length + (rs.filter (fun r => nestedInner.contains r)).length := by
          simp only [List.length_cons] at hlen'; omega
        simp only [hni, ↓reduceIte, List.flatMap_cons, List.cons_append, List.nil_append]
        dsimp only [OwnAbsListNested]
        have iht := ih rest hlen_rest
          (fun q hq hqn b => hpipe q (List.mem_cons_of_mem _ hq) hqn b)
          (fun q hq b => hmain q (List.mem_cons_of_mem _ hq) b)
        dsimp only [OwnAbsListNested] at iht
        iintro ⟨Hhead, Hrest⟩
        irevert Hhead
        dsimp only
        rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        iintro ⟨Hp, Hm⟩
        isplitl [Hp]; · iapply (hpipe r List.mem_cons_self hni bp); iexact Hp
        isplitl [Hm]; · have hm := hmain r List.mem_cons_self bm; rw [hni] at hm; iapply hm; iexact Hm
        · iapply iht; iexact Hrest
    | false =>
      have hlen' : backs.length = (rs.length + (rs.filter (fun r => nestedInner.contains r)).length) + 1 := by
        simp only [List.length_cons, List.filter_cons, hni, Bool.false_eq_true, ↓reduceIte] at hlen; omega
      rcases backs with _ | ⟨bm, rest⟩
      · simp at hlen'
      · have hlen_rest : rest.length = rs.length + (rs.filter (fun r => nestedInner.contains r)).length := by
          simp only [List.length_cons] at hlen'; omega
        simp only [hni, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.cons_append, List.nil_append]
        dsimp only [OwnAbsListNested]
        have iht := ih rest hlen_rest
          (fun q hq hqn b => hpipe q (List.mem_cons_of_mem _ hq) hqn b)
          (fun q hq b => hmain q (List.mem_cons_of_mem _ hq) b)
        dsimp only [OwnAbsListNested] at iht
        iintro ⟨Hhead, Hrest⟩
        irevert Hhead
        dsimp only
        rw [ite_eq_right_of_eq_false _ _ (eq_false Bool.noConfusion)]
        iintro Hm
        isplitl [Hm]; · have hm := hmain r List.mem_cons_self bm; rw [hni] at hm; iapply hm; iexact Hm
        · iapply iht; iexact Hrest

end DagCtxAndAbsPost

end LeanDev.LLBCSharp.IrisWP
