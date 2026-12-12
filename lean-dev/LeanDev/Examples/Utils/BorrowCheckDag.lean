import LeanDev.Examples.Utils.BorrowCheck
import LeanDev.Examples.Utils.EvalStmtDag

namespace LeanDev.LLBCSharp

/-! ## Stage 2b General-DAG `InitSymDag` & `FinalSymDag` Verifiers (`buildDagAbsList`) -/

/-- Number of external symbolic IDs allocated by `InitExternDagList` for `fd.params`. -/
def FunDecl.extSymCountDag (fd : FunDecl) : Nat :=
  initExternDagSymCountList fd.paramTys

/-- Main external borrow & projector abstraction map `A_ext` for Stage 2b DAG signatures. -/
def FunDecl.extAbsDag (fd : FunDecl) : RegionVar → List Val × List AbsProj :=
  initExternDagListAbs 0 0 fd.paramTys

/-- Pipe external pending-loan projector map `P_ext` for Stage 2b DAG signatures. -/
def FunDecl.extPipeDag (fd : FunDecl) : RegionVar → List AbsProj :=
  initExternDagListPipe 0 fd.paramTys

/-- Input parameter main abstraction map `A_out_params` for Stage 2b DAG signatures. -/
def FunDecl.outParamAbsDag (fd : FunDecl) : RegionVar → List Val × List AbsProj :=
  projOutputDagListAbs fd.extSymCountDag fd.extLoanCount fd.paramTys

/-- Input parameter pipe projector map `P_out_params` for Stage 2b DAG signatures. -/
def FunDecl.outParamPipeDag (fd : FunDecl) : RegionVar → List AbsProj :=
  projOutputDagListPipe fd.extLoanCount fd.paramTys

/-- Canonical `AbsId`s allocated for Stage 2b `pipe_ρ` abstractions (`ρ ∈ fd.nestedInnerRegionsDag`). -/
def FunDecl.pipeIdsDag (fd : FunDecl) : List AbsId :=
  let base := (fd.regions.foldl max 0) + 1
  (List.range fd.nestedInnerRegionsDag.length).map (fun i => base + i)

theorem FunDecl.pipeIdsDag_length (fd : FunDecl) :
    fd.pipeIdsDag.length = fd.nestedInnerRegionsDag.length := by
  simp [FunDecl.pipeIdsDag]

/-- Canonical `staticId` allocated for Stage 2b `InitSymDag.mk`. -/
def FunDecl.staticInIdDag (fd : FunDecl) : AbsId :=
  ((fd.regions ++ fd.pipeIdsDag).foldl max 0) + 1

/-- Initial signature region abstractions `A_in` for Stage 2b DAG signatures. -/
def FunDecl.initAbsDag (fd : FunDecl) : List RegionAbs :=
  buildDagAbsList fd.regions fd.nestedInnerRegionsDag fd.regions fd.pipeIdsDag
    fd.outerRegionsOfInnerDag fd.outlives
    (fun _ => [])
    (fun ρ => fd.extPipeDag ρ ++ fd.outParamPipeDag ρ)
    (fun ρ => (fd.extAbsDag ρ).1 ++ (fd.outParamAbsDag ρ).1)
    (fun ρ => (fd.extAbsDag ρ).2 ++ (fd.outParamAbsDag ρ).2)
    (fun _ => []) (fun _ _ => []) (fun _ _ => []) (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) ++
  mkStaticOutAbs fd.staticInIdDag (fd.outParamAbsDag staticRegion).1

/-- Construct the canonical initial symbolic parameter values and state `(paramVals, Ω₀)`
    for a Stage 2b DAG signature (`fd.nestedInnerRegionsDag ≠ [] ∨ fd.outlives ≠ []`). -/
def FunDecl.initStateAutoDag? (fd : FunDecl) : Option (List Val × State) :=
  if !(fd.nestedInnerRegionsDag.isEmpty && fd.outlives.isEmpty) &&
     !hasSelfNestedMut fd.params fd.retTy &&
     decide ((fd.regions ++ fd.pipeIdsDag).Nodup) &&
     decide fd.regions.Nodup &&
     decide ((fd.retVar :: (fd.params.map Prod.fst ++ fd.locals.map Prod.fst)).Nodup) &&
     !fd.regions.contains staticRegion &&
     fd.paramTys.all Ty.staticShapeOk &&
     initExternDagListCheck State.empty 0 0 fd.paramTys &&
     wellShapedDagSig fd.regions (fd.params.map Prod.snd) fd.retTy fd.outlives then
    match projOutputDagListVal? State.empty fd.extSymCountDag fd.extLoanCount fd.paramTys with
    | some paramVals =>
      some (paramVals, fd.initSymState paramVals fd.initAbsDag)
    | none => none
  else none

theorem regions_nodup_of_initStateAutoDag? {fd : FunDecl} {paramVals : List Val} {Ω₀ : State}
    (h : fd.initStateAutoDag? = some (paramVals, Ω₀)) :
    fd.regions.Nodup := by
  simp only [FunDecl.initStateAutoDag?] at h
  split at h <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  exact hcond.1.1.1.1.1.2

theorem wellShapedDagSig_of_initStateAutoDag? {fd : FunDecl} {paramVals : List Val} {Ω₀ : State}
    (h : fd.initStateAutoDag? = some (paramVals, Ω₀)) :
    wellShapedDagSig fd.regions (fd.params.map Prod.snd) fd.retTy fd.outlives = Bool.true := by
  simp only [FunDecl.initStateAutoDag?] at h
  split at h <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true] at hcond
  exact hcond.2

theorem initSymDag_of_initStateAutoDag? {fd : FunDecl} {paramVals : List Val} {Ω₀ : State}
    (h : fd.initStateAutoDag? = some (paramVals, Ω₀)) :
    InitSymDag fd fd.regions fd.extAbsDag paramVals Ω₀ := by
  simp only [FunDecl.initStateAutoDag?] at h
  split at h <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨hdag, hself⟩, hnodupAll⟩, hnodupReg⟩, hnodupVars⟩, hnoSt⟩, hpShape⟩, hext_chk⟩, hwsDag⟩
  split at h <;> try contradiction
  rename_i paramVals' hproj_val
  injection h with hEq
  injection hEq with hvs hΩ₀
  subst hvs; subst hΩ₀
  have hext_spec := initExternDagListCheck_spec hext_chk
  have hproj_spec := projOutputDagListVal?_spec hproj_val
  have hdag' : ¬ (fd.nestedInnerRegionsDag = [] ∧ fd.outlives = []) := by
    rintro ⟨h1, h2⟩
    simp [h1, h2] at hdag
  refine .mk hdag' hself rfl fd.pipeIdsDag_length
    hnodupAll hext_spec.1 hproj_spec.1 ?_ ?_ rfl hnodupVars hnodupReg hwsDag
    (foldl_max_add_one_not_mem (fd.regions ++ fd.pipeIdsDag)) hnoSt hpShape
  · intro ℓ hℓ_ext
    have hℓ_lt : (ℓ : Nat) < fd.extLoanCount := by
      have hb := (hext_spec.2.2 ℓ hℓ_ext).2
      simpa [FunDecl.extLoanCount] using hb
    refine ⟨?_, ?_, ?_⟩
    · cases h_any : paramVals'.any (fun v => v.containsLoan ℓ) with
      | false => rfl
      | true =>
        have hge := (hproj_spec.2.2 ℓ (Or.inl h_any)).1
        exact False.elim (Nat.not_le_of_gt hℓ_lt hge)
    · intro h_abs
      have hge := (hproj_spec.2.2 ℓ (Or.inr (Or.inl h_abs))).1
      exact Nat.not_le_of_gt hℓ_lt hge
    · intro h_pipe
      have hge := (hproj_spec.2.2 ℓ (Or.inr (Or.inr h_pipe))).1
      exact Nat.not_le_of_gt hℓ_lt hge
  · intro σ hσ_ext
    have hσ_lt : (σ : Nat) < fd.extSymCountDag := by
      have hb := (hext_spec.2.1 σ hσ_ext).2
      simpa [FunDecl.extSymCountDag] using hb
    refine ⟨?_, ?_, ?_⟩
    · cases h_any : paramVals'.any (fun v => v.containsSym σ) with
      | false => rfl
      | true =>
        have hge := (hproj_spec.2.1 σ (Or.inl h_any)).1
        exact False.elim (Nat.not_le_of_gt hσ_lt hge)
    · intro h_abs
      have hge := (hproj_spec.2.1 σ (Or.inr (Or.inl h_abs))).1
      exact Nat.not_le_of_gt hσ_lt hge
    · intro h_pipe
      have hge := (hproj_spec.2.1 σ (Or.inr (Or.inr h_pipe))).1
      exact Nat.not_le_of_gt hσ_lt hge

/-! ### Stage 2b DAG `FinalSymDag` Verifier (`pipeLinks` + sibling `outlLinks`) -/

private def eraseFirstValDag (v : Val) : List Val → List Val
  | [] => []
  | x :: xs => if x == v then xs else x :: eraseFirstValDag v xs

private def eraseValsDag : List Val → List Val → List Val
  | [], xs => xs
  | v :: vs, xs => eraseValsDag vs (eraseFirstValDag v xs)

private def eraseFirstProjDag (p : AbsProj) : List AbsProj → List AbsProj
  | [] => []
  | x :: xs => if x == p then xs else x :: eraseFirstProjDag p xs

private def eraseProjsDag : List AbsProj → List AbsProj → List AbsProj
  | [], xs => xs
  | p :: ps, xs => eraseProjsDag ps (eraseFirstProjDag p xs)

private def extractLinksFromAbsDag (ρ : RegionVar) (vals : List Val) (projs : List AbsProj) :
    List InternalLink :=
  let valLinks := vals.filterMap fun
    | .borrowMut ℓ (.ignored τ) => some (InternalLink.mutLoan ℓ τ)
    | _ => none
  let projLinks := projs.filterMap fun
    | .projBorrows σ τ [ρ'] => if ρ' == ρ then some (InternalLink.symProj σ τ) else none
    | _ => none
  valLinks ++ projLinks

private def extractPipeRawLinksDag (ρ : RegionVar) (A_pipe : RegionAbs) : List InternalLink :=
  extractLinksFromAbsDag ρ A_pipe.vals A_pipe.projs

private def extractOutlRawLinksDag (fd : FunDecl) (r_short : RegionVar)
    (A_short : RegionAbs) : List InternalLink :=
  let ext := fd.extAbsDag r_short
  extractLinksFromAbsDag r_short (eraseValsDag ext.1 A_short.vals) (eraseProjsDag ext.2 A_short.projs)

private def removeOnceLinkDag (chosen : InternalLink) (avail : List InternalLink) :
    List InternalLink :=
  let idx := avail.idxOf chosen
  avail.take idx ++ avail.drop (idx + 1)

private def reorderPipeLinksByTysDag (ρ : RegionVar) :
    List InternalLink → List DataTy → List InternalLink
  | _, [] => []
  | avail, dty :: rest =>
    match avail.find? (fun l => l.dataTy ρ == some dty) with
    | some chosen =>
      chosen :: reorderPipeLinksByTysDag ρ (removeOnceLinkDag chosen avail) rest
    | none => avail

private def hasCounterpartInAbsDag (r_short : RegionVar) (A_long? : Option RegionAbs) :
    InternalLink → Bool
  | .mutLoan ℓ _ =>
    match A_long? with
    | some A_long => A_long.vals.any fun | .loanMut ℓ' _ => ℓ' == ℓ | _ => Bool.false
    | none => Bool.false
  | .symProj σ _ =>
    match A_long? with
    | some A_long => A_long.projs.any fun
      | .projLoans σ' _ [ρ'] => σ' == σ && ρ' == r_short
      | _ => Bool.false
    | none => Bool.false

private def pickOutlLinksForEdgeDag (r_short : RegionVar) (A_long? : Option RegionAbs)
    (avail : List InternalLink) : List DataTy → Option (List InternalLink × List InternalLink)
  | [] => some ([], avail)
  | dty :: rest =>
    let pred := fun (l : InternalLink) => l.dataTy r_short == some dty
    let chosen? :=
      match avail.find? (fun l => pred l && hasCounterpartInAbsDag r_short A_long? l) with
      | some c => some c
      | none => avail.find? pred
    match chosen? with
    | some chosen =>
      match pickOutlLinksForEdgeDag r_short A_long? (removeOnceLinkDag chosen avail) rest with
      | some (tail, rem) => some (chosen :: tail, rem)
      | none => none
    | none => none

private def lookupPipeLinksDag (linkMap : List (RegionVar × List InternalLink)) (ρ : RegionVar) :
    List InternalLink :=
  match linkMap.find? (fun p => p.1 == ρ) with
  | some (_, ls) => ls
  | none => []

private def lookupEdgeLinksDag (edgeMap : List ((RegionVar × RegionVar) × List InternalLink))
    (e : RegionVar × RegionVar) : List InternalLink :=
  match edgeMap.find? (fun p => p.1 == e) with
  | some (_, ls) => ls
  | none => []

private def updateShortPoolDag (pools : List (RegionVar × List InternalLink))
    (r_short : RegionVar) (rem : List InternalLink) : List (RegionVar × List InternalLink) :=
  pools.map fun (r, avail) => if r == r_short then (r, rem) else (r, avail)

private def buildOutlLinkMapDag (fd : FunDecl) (Ω' : State)
    (outlChildren : RegionVar → List RegionVar) :
    List ((RegionVar × RegionVar) × List InternalLink) :=
  let initPools : List (RegionVar × List InternalLink) :=
    fd.regions.map fun r_short =>
      let avail := match Ω'.findAbs? r_short with
        | some A_short => extractOutlRawLinksDag fd r_short A_short
        | none => []
      (r_short, avail)
  let allEdges : List (RegionVar × RegionVar) :=
    fd.regions.flatMap fun r_long =>
      (outlChildren r_long).map fun r_short => (r_short, r_long)
  let res := allEdges.foldl
    (fun (acc : List (RegionVar × List InternalLink) × List ((RegionVar × RegionVar) × List InternalLink))
         (edge : RegionVar × RegionVar) =>
      let r_short := edge.1
      let r_long := edge.2
      let avail := lookupPipeLinksDag acc.1 r_short
      let req := fd.remEdgeSlotTysFor r_short r_long
      match pickOutlLinksForEdgeDag r_short (Ω'.findAbs? r_long) avail req with
      | some (chosen, rem) =>
        (updateShortPoolDag acc.1 r_short rem, acc.2 ++ [((r_short, r_long), chosen)])
      | none =>
        (acc.1, acc.2 ++ [((r_short, r_long), [])]))
    (initPools, [])
  res.2

private def buildPipeLinksDag (fd : FunDecl) (Ω' : State) : RegionVar → List InternalLink :=
  let pipeLinkMap : List (RegionVar × List InternalLink) :=
    (fd.pipeIdsDag.zip fd.nestedInnerRegionsDag).map fun (pid, ρ) =>
      match Ω'.findAbs? pid with
      | some A_pipe =>
        let raw := extractPipeRawLinksDag ρ A_pipe
        (ρ, reorderPipeLinksByTysDag ρ raw (fd.remSlotTysFor ρ))
      | none => (ρ, [])
  fun ρ => if fd.nestedInnerRegionsDag.contains ρ then lookupPipeLinksDag pipeLinkMap ρ else []

private def buildOutlLinksDag (fd : FunDecl) (Ω' : State) :
    RegionVar × RegionVar → List InternalLink :=
  let outlChildren := outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
    fd.outerRegionsOfInnerDag fd.outlives
  let edgeMap := buildOutlLinkMapDag fd Ω' outlChildren
  fun e =>
    if fd.regions.contains e.2 && (outlChildren e.2).contains e.1 then
      lookupEdgeLinksDag edgeMap e
    else []

private def consumeOutlLinksForEdgeDag (r_short : RegionVar) (A_long? : Option RegionAbs) :
    List InternalLink → List DataTy → List DataTy × List InternalLink
  | avail, [] => ([], avail)
  | avail, dty :: rest =>
    match avail.find? (fun l => l.dataTy r_short == some dty && hasCounterpartInAbsDag r_short A_long? l) with
    | some chosen =>
      consumeOutlLinksForEdgeDag r_short A_long? (removeOnceLinkDag chosen avail) rest
    | none =>
      let (moreMissing, rem) := consumeOutlLinksForEdgeDag r_short A_long? avail rest
      (dty :: moreMissing, rem)

/-- Return `(r_short, r_long, missingDataTys)` for sibling-`outlives` edges whose required
    residual links (`fd.remEdgeSlotTysFor r_short r_long`) are not yet present in `Ω`. -/
def FunDecl.missingOutlEdgesDag (fd : FunDecl) (Ω : State) :
    List (RegionVar × RegionVar × List DataTy) :=
  let outlChildren := outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
    fd.outerRegionsOfInnerDag fd.outlives
  let initPools : List (RegionVar × List InternalLink) :=
    fd.regions.map fun r_short =>
      let avail := match Ω.findAbs? r_short with
        | some A_short => extractOutlRawLinksDag fd r_short A_short
        | none => []
      (r_short, avail)
  let allEdges : List (RegionVar × RegionVar) :=
    fd.regions.flatMap fun r_long =>
      (outlChildren r_long).map fun r_short => (r_short, r_long)
  (allEdges.foldl
    (fun (acc : List (RegionVar × List InternalLink) × List (RegionVar × RegionVar × List DataTy))
         (edge : RegionVar × RegionVar) =>
      let r_short := edge.1
      let r_long := edge.2
      let avail := lookupPipeLinksDag acc.1 r_short
      let req := fd.remEdgeSlotTysFor r_short r_long
      let (missing, rem) := consumeOutlLinksForEdgeDag r_short (Ω.findAbs? r_long) avail req
      let pools' := updateShortPoolDag acc.1 r_short rem
      if missing.isEmpty then (pools', acc.2)
      else (pools', acc.2 ++ [(r_short, r_long, missing)]))
    (initPools, [])).2

/-- Signature region abstraction list `A_sig` assembled for `FinalSymDag.mk`. -/
def FunDecl.finalDagAbsList (fd : FunDecl) (A_ext : RegionVar → List Val × List AbsProj)
    (A_ext_pipe : RegionVar → List AbsProj)
    (A_out_ret_main : RegionVar → List Val × List AbsProj)
    (A_out_ret_pipe : RegionVar → List AbsProj)
    (pipeLinks : RegionVar → List InternalLink)
    (outlLinks : RegionVar × RegionVar → List InternalLink)
    (staticId : AbsId) : List RegionAbs :=
  let outlChildren := outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
    fd.outerRegionsOfInnerDag fd.outlives
  buildDagAbsList fd.regions fd.nestedInnerRegionsDag fd.regions fd.pipeIdsDag
    fd.outerRegionsOfInnerDag fd.outlives
    (fun ρ => (pipeLinks ρ).flatMap InternalLink.pipeVals)
    (fun ρ => A_out_ret_pipe ρ ++ A_ext_pipe ρ ++ (pipeLinks ρ).flatMap (InternalLink.pipeProjs ρ))
    (fun ρ => (A_out_ret_main ρ).1 ++ (A_ext ρ).1 ++
      (pipeLinks ρ).flatMap InternalLink.mainVals ++
      (outlChildren ρ).flatMap (fun rs => (outlLinks (rs, ρ)).flatMap InternalLink.mainVals) ++
      (fd.regions.filter (fun rl => (outlChildren rl).contains ρ)).flatMap
        (fun rl => (outlLinks (ρ, rl)).flatMap InternalLink.pipeVals))
    (fun ρ => (A_out_ret_main ρ).2 ++ (A_ext ρ).2 ++
      (pipeLinks ρ).flatMap (InternalLink.mainProjs ρ) ++
      (outlChildren ρ).flatMap (fun rs => (outlLinks (rs, ρ)).flatMap (InternalLink.mainProjs rs)) ++
      (fd.regions.filter (fun rl => (outlChildren rl).contains ρ)).flatMap
        (fun rl => (outlLinks (ρ, rl)).flatMap (InternalLink.pipeProjs ρ)))
    (fun _ => []) (fun _ _ => []) (fun _ _ => []) (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) ++
  mkStaticOutAbs staticId (A_out_ret_main staticRegion).1

/-- Construct the target `FinalSymDag.mk` return value and post-state `(v_out, Ω₁)`
    for a Stage 2b DAG returning branch `Ω'` starting from `Ω₀`, extracting `pipeLinks`
    and sibling `outlLinks` from `Ω_links` while allocating fresh output loans/symbols
    above `max (max Ω₀ ...) Ω_links`. -/
def FunDecl.finalDagStateAutoFrom? (fd : FunDecl) (Ω₀ Ω' Ω_links : State) : Option (Val × State) :=
  if !(fd.nestedInnerRegionsDag.isEmpty && fd.outlives.isEmpty) &&
     !hasSelfNestedMut fd.params fd.retTy &&
     decide ((fd.regions ++ fd.pipeIdsDag).Nodup) &&
     !fd.regions.contains staticRegion &&
     fd.retTy.staticShapeOk &&
     (fd.pipeIdsDag.zip fd.nestedInnerRegionsDag).all (fun (pid, ρ) =>
       Ω₀.abs.any (fun A => A.absId == pid && A.regions == [ρ] &&
         A.projs.filter AbsProj.isPendingProjLoans == fd.extPipeDag ρ)) then
    let σ₀ := max (max Ω₀.nextSym Ω'.nextSym) Ω_links.nextSym
    let ℓ₀ := max (max Ω₀.nextLoan Ω'.nextLoan) Ω_links.nextLoan
    match projOutputDagVal? Ω₀ σ₀ ℓ₀ fd.retTy,
          projOutputDagVal? Ω' σ₀ ℓ₀ fd.retTy with
    | some v_out, some v_out' =>
      if v_out == v_out' then
        let pipeLinks := buildPipeLinksDag fd Ω_links
        let outlChildren := outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
          fd.outerRegionsOfInnerDag fd.outlives
        let outlLinks := buildOutlLinksDag fd Ω_links
        if fd.nestedInnerRegionsDag.all (fun ρ =>
             (pipeLinks ρ).all (fun l => fd.hasNonStaticMutSignature || (l.dataTy ρ).isSome) &&
             ((pipeLinks ρ).filterMap (InternalLink.dataTy ρ) == fd.remSlotTysFor ρ) &&
             InternalLink.mutBeforeSymProjDag (pipeLinks ρ)) &&
           fd.regions.all (fun r_long =>
             (outlChildren r_long).all (fun r_short =>
               let ls := outlLinks (r_short, r_long)
               ls.all (fun l => (l.dataTy r_short).isSome) &&
               (ls.filterMap (InternalLink.dataTy r_short) == fd.remEdgeSlotTysFor r_short r_long) &&
               InternalLink.mutBeforeSymProjDag ls)) &&
           fd.regions.all (fun r_short =>
             InternalLink.mutBeforeSymProjDag
               ((fd.regions.filter (fun rl => (outlChildren rl).contains r_short)).flatMap
                 (fun rl => outlLinks (r_short, rl)))) &&
           fd.regions.all (fun r_long =>
             InternalLink.mutBeforeSymProjDag
               ((outlChildren r_long).flatMap (fun rs => outlLinks (rs, r_long)))) &&
           (fd.hasNonStaticMutSignature || (fd.remSlotTys.isEmpty && fd.remEdgeSlotTys.isEmpty)) then
          let A_ret_main := projOutputDagAbs σ₀ ℓ₀ fd.retTy
          let A_ret_pipe := projOutputDagPipe ℓ₀ fd.retTy
          let staticOutId := pickStaticOutId (fd.regions ++ fd.pipeIdsDag) Ω'
          let A_sig := fd.finalDagAbsList fd.extAbsDag fd.extPipeDag A_ret_main A_ret_pipe
            pipeLinks outlLinks staticOutId
          some (v_out, fd.finalSymState v_out A_sig)
        else none
      else none
    | _, _ => none
  else none

/-- Construct the target `FinalSymDag.mk` return value and post-state `(v_out, Ω₁)`
    for a Stage 2b DAG returning branch `Ω'` starting from `Ω₀`. -/
def FunDecl.finalDagStateAuto? (fd : FunDecl) (Ω₀ Ω' : State) : Option (Val × State) :=
  fd.finalDagStateAutoFrom? Ω₀ Ω' Ω'

theorem finalSymDag_of_finalDagStateAutoFrom? {fd : FunDecl} {Ω₀ Ω' Ω_links : State}
    {v_out : Val} {Ω₁ : State}
    (h : fd.finalDagStateAutoFrom? Ω₀ Ω' Ω_links = some (v_out, Ω₁)) :
    FinalSymDag fd fd.regions fd.extAbsDag Ω₀ Ω' Ω₁ := by
  simp only [FunDecl.finalDagStateAutoFrom?] at h
  split at h <;> try contradiction
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨⟨⟨⟨hdag, hself⟩, hnodupAll⟩, hnoSt⟩, hretShape⟩, hpipe₀⟩
  split at h <;> try contradiction
  rename_i v₀ v' hret₀ hret'
  split at h <;> try contradiction
  rename_i hveq
  simp only [beq_iff_eq] at hveq; subst hveq
  split at h <;> try contradiction
  rename_i hlinks
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.isEmpty_iff, beq_iff_eq] at hlinks
  rcases hlinks with ⟨⟨⟨⟨hpipeLinks, houtlLinks⟩, houtlOutLinks⟩, houtlInLinks⟩, hnoMut⟩
  injection h with hEq; injection hEq with hv hΩ₁; subst hv; subst hΩ₁
  have hdag' : ¬ (fd.nestedInnerRegionsDag = [] ∧ fd.outlives = []) := by
    rintro ⟨h1, h2⟩
    simp [h1, h2] at hdag
  refine .mk (A_ext_pipe := fd.extPipeDag)
    (pipeLinks := buildPipeLinksDag fd Ω_links)
    (outlLinks := buildOutlLinksDag fd Ω_links)
    hdag' hself fd.pipeIdsDag_length hnodupAll ?_
    (projOutputDagVal?_spec hret₀).1 (projOutputDagVal?_spec hret').1 ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by dsimp only [FunDecl.finalDagAbsList])
    (pickStaticOutId_not_mem (fd.regions ++ fd.pipeIdsDag) Ω') hnoSt hretShape
  · intro p hp
    have hA := hpipe₀ p hp
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hA
    obtain ⟨A, hAmem, ⟨⟨hid, hreg⟩, hfilt⟩⟩ := hA
    exact ⟨A, hAmem, hid, hreg, hfilt⟩
  · intro ρ hρ l hl
    exact (hpipeLinks ρ hρ).1.1 l hl
  · intro ρ hρ
    exact (hpipeLinks ρ hρ).1.2
  · intro ρ hρ
    simp [buildPipeLinksDag, hρ]
  · intro ρ hρ
    exact (hpipeLinks ρ hρ).2
  · intro r_long hrl r_short hrs l hl
    exact (houtlLinks r_long hrl r_short hrs).1.1 l hl
  · intro r_long hrl r_short hrs
    exact (houtlLinks r_long hrl r_short hrs).1.2
  · intro r_short r_long hnot
    simp [buildOutlLinksDag]
    exact fun h1 h2 => False.elim (hnot ⟨h1, h2⟩)
  · intro r_long hrl r_short hrs
    exact (houtlLinks r_long hrl r_short hrs).2
  · intro r_short hrs
    exact houtlOutLinks r_short hrs
  · intro r_long hrl
    exact houtlInLinks r_long hrl
  · intro hnf
    rcases hnoMut with ht | he
    · rw [ht] at hnf; cases hnf
    · exact he

theorem finalSymDag_of_finalDagStateAuto? {fd : FunDecl} {Ω₀ Ω' : State} {v_out : Val} {Ω₁ : State}
    (h : fd.finalDagStateAuto? Ω₀ Ω' = some (v_out, Ω₁)) :
    FinalSymDag fd fd.regions fd.extAbsDag Ω₀ Ω' Ω₁ :=
  finalSymDag_of_finalDagStateAutoFrom? h

end LeanDev.LLBCSharp
