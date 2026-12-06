import LeanDev.LLBCSharp.IrisWP.StmtSoundNestedRs

/-!
# Stage 1b Nested Call Execution Soundness (`StmtSoundNestedCallExec`)

Completes `funSpecPostNested_rs_to_ownAbsList` plus Section 2 (`OwnIntermNested`,
`evalArgs_lwp_nested_sound`, `stmt_assign_nested_finish`, `callSymbolic_nested_wf`) and
Section 3 (`symEvalStmt_call_nested_sound`, `symEvalStmt_call_flat_in_nested_sound`,
`box_leak_mut_wellShapedNested2Sig`, `box_leak_mut_retNestedChildMatchesErase`).
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

structure NestedCallRsArgs where
  L : Loan → LLBC.Loan
  L' : Loan → LLBC.Loan
  S' : ShrCtx
  S_sym : SymCtx
  S_sym' : SymCtx
  absIds : List AbsId
  pipeIds : List AbsId
  fd : FunDecl
  arg_llbcs : List LLBC.Val
  A_in : RegionVar → List Val × List AbsProj
  A_out : RegionVar → List Val × List AbsProj
  A_in_dir : RegionVar → List Val
  A_in_nest : RegionVar → List Val
  P_in : RegionVar → List AbsProj
  P_out : RegionVar → List AbsProj
  v_out : Val
  v_ret_llbc : LLBC.Val
  hv_ret : DataVal
  muts : List RetMutLeafN
  shrs : List RetShrLeafN
  syms : List RetSymLeafN
  symBs : List RetSymBLeafN
  inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)
  symShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)
  allShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)
  shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)
  nestedInner : List RegionVar
  outerOf : RegionVar → List RegionVar
  loansInOf : RegionVar → List (LLBC.Loan × Ty)
  projMutInDirOf : RegionVar → List (Ty × LLBC.Val)
  projMutInNestOf : RegionVar → List (Ty × LLBC.Val)
  projShrInDirOf : RegionVar → List (Ty × LLBC.Val)
  projShrInNestOf : RegionVar → List (Ty × LLBC.Val)
  borrowsOutOf : RegionVar → List (LLBC.Loan × Ty)
  projMutOutDirOf : RegionVar → List (Ty × LLBC.Val)
  projMutOutNestConcOf : RegionVar → List (Ty × LLBC.Val)
  projMutOutNestSymOf : RegionVar → List (Ty × LLBC.Val)
  projMutOutNestOf : RegionVar → List (Ty × LLBC.Val)
  projShrOutDirOf : RegionVar → List (Ty × LLBC.Val)
  projShrOutNestOf : RegionVar → List (Ty × LLBC.Val)

structure NestedCallRsPure (a : NestedCallRsArgs) (effBackHVs : List (BackClosure Eff)) : Prop where
  hnested_eq : a.nestedInner = nestedInnerRegionsOf a.fd.regions (a.fd.params.map Prod.snd) a.fd.retTy
  houterOf_eq : a.outerOf = outerRegionsOfInnerTys (a.fd.params.map Prod.snd) a.fd.retTy
  hws2 : wellShapedNested2Sig a.fd.regions (a.fd.params.map Prod.snd) a.fd.retTy = Bool.true
  hret_child : retNestedChildMatchesErase a.fd.regions (a.fd.params.map Prod.snd) a.fd.retTy = Bool.true
  hret_regs : ∀ ρ ∈ a.fd.retTy.allRegions, ρ ∈ a.fd.regions
  hndR : a.fd.regions.Nodup
  hndNI : a.nestedInner.Nodup
  hlenA : a.absIds.length = a.fd.regions.length
  hlenP : a.pipeIds.length = a.nestedInner.length
  hnd_ids : (a.absIds ++ a.pipeIds).Nodup
  hlen_back : effBackHVs.length = a.fd.regions.length +
    (a.fd.regions.filter (fun r => a.nestedInner.contains r)).length
  hA_in_vals : ∀ r ∈ a.fd.regions, (a.A_in r).1 = a.A_in_dir r ++ a.A_in_nest r
  hb : RetOutBundleNested a.fd.retTy a.v_out a.A_out a.P_out a.v_ret_llbc a.hv_ret a.shrRets a.muts a.shrs a.syms a.symBs
  hmut_reg : ∀ m ∈ a.muts, m.ρ ∈ a.fd.retTy.allRegions
  hmut_L : ∀ m ∈ a.muts, a.L' m.ℓ_out = m.ℓ_pl
  hshr_L : ∀ e ∈ a.shrs, a.L' e.ℓ_out = e.ℓ_pl
  hL_in : ∀ r ∈ a.fd.regions, ∀ p ∈ (a.A_in_dir r).flatMap activeBorrowMutTys, a.L' p.1 = a.L p.1
  hL_nest : ∀ r ∈ a.fd.regions, ∀ p ∈ (a.A_in_nest r).flatMap activeBorrowMutTys, a.L' p.1 = a.L p.1
  hL_pipe_in : ∀ r ∈ a.nestedInner, ∀ p ∈ a.P_in r, ∀ ℓ τ, p = .pendingProjLoans ℓ τ [r] → a.L' ℓ = a.L ℓ
  hL_inShrs : ∀ x ∈ a.inShrs, a.L' x.2.1 = a.L x.2.1
  hS_shrs : ∀ e ∈ a.shrs, a.S' e.ℓ_out = some (e.u_pl, e.hv)
  hS_in : ∀ x ∈ a.inShrs, ∃ hv, a.S' x.2.1 = some (x.2.2.2, hv)
  hS_sym_old : ∀ σ r_old, a.S_sym σ = some r_old → a.S_sym' σ = some r_old
  hperm_all : a.allShrs.Perm (a.inShrs.map (fun x => (x.1, a.L x.2.1, x.2.2)) ++ a.symShrs)
  hno_pl_in : ∀ r ∈ a.fd.regions, ∀ p ∈ (a.A_in r).2, p.isProjLoans = Bool.false ∧ p.isPending = Bool.false
  hin_loans_nil : ∀ r ∈ a.fd.regions, ∀ v ∈ a.A_in_dir r ++ a.A_in_nest r, activeLoanMutTys v = []
  hno_triples_in : ∀ r ∈ a.fd.regions, ∀ w ∈ a.A_in_dir r ++ a.A_in_nest r, ∀ ℓs p ℓ, ¬ valShrTriples w ℓs p ℓ
  hloans_in : ∀ r, a.loansInOf r = (a.muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_pl, m.τ)
  hprojLoans_len : ∀ r, ((a.A_out r).2.filterMap AbsProj.projLoansSlotData?).length =
    (a.projMutInDirOf r ++ a.projMutInNestOf r).length
  hargs_slots : ∀ r ∈ a.fd.regions,
    List.Forall₂ (fun kp sl => kp.1 = a.L sl.1 ∧ kp.2 = sl.2)
      (a.borrowsOutOf r) ((a.A_in_dir r).flatMap activeBorrowMutTys) ∧
    ((a.fd.params.zip a.arg_llbcs).flatMap fun q => llbcNestedPendingLoansAt r q.1.2 q.2) =
      (a.P_in r).filterMap (fun p => match p with | .pendingProjLoans ℓ τ_in _ => some (a.L ℓ, τ_in) | _ => none) ∧
    (∀ p ∈ a.P_in r, ∃ ℓ τ_in, p = .pendingProjLoans ℓ τ_in [r]) ∧
    a.projMutOutNestOf r = a.projMutOutNestConcOf r ++ a.projMutOutNestSymOf r ∧
    ((a.A_in_nest r).flatMap activeBorrowMutTys).length = (a.projMutOutNestConcOf r).length ∧
    (∀ p ∈ (a.A_in_nest r).flatMap activeBorrowMutTys, isNestedMutSlot p.2 = Bool.false) ∧
    ((a.A_in r).2.filterMap AbsProj.projBorrowsSlotData?).length =
      (a.projMutOutDirOf r ++ a.projMutOutNestSymOf r).length
  hnest_prep : ∀ r ∈ a.nestedInner,
    (∀ p ∈ a.loansInOf r, isNestedMutSlot p.2 = Bool.false) ∧
    (∀ kp ∈ a.borrowsOutOf r, isNestedMutSlot kp.2 = Bool.false) ∧
    (a.projMutOutDirOf r = [] ∨ a.projMutOutNestOf r = []) ∧
    (a.projMutInDirOf r = [] ∨ a.projMutInNestOf r = [])
  hout_prep : ∀ r ∈ a.fd.regions, a.nestedInner.contains r = Bool.false →
    (a.A_in_nest r).flatMap activeBorrowMutTys = [] ∧
    a.projMutOutNestSymOf r = [] ∧
    a.projMutInNestOf r = [] ∧
    a.projShrInNestOf r = [] ∧
    a.projShrOutNestOf r = []
  hin_bsr : ∀ r, ∀ ℓ, ((a.A_in_dir r ++ a.A_in_nest r).any (Val.containsTopBorrowShrRes ℓ)) = Bool.true ↔
    ∃ x ∈ a.inShrs, x.1 = r ∧ x.2.1 = ℓ

section NestedAbsAssembly

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

structure NestedCallRsIris
    (γt : LLBC.ThreadId) (ρ_abs : SemEnv Eff) (ctx' : NestedResCtx GF)
    (fracsReq' fracsOut' : AbsId → FracMap) (effBackHVs : List (BackClosure Eff))
    (pureShr noPureShr : Bool)
    (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF)
    (resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF)
    (remAbs : RegionVar → List DataVal → IProp GF)
    (remAbsShr : RegionVar → IProp GF)
    (outerChildEdgeShr : RegionVar → RegionVar → IProp GF)
    (a : NestedCallRsArgs) : Prop where
  hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → noPureShr = Bool.false → pureShr = Bool.true
  hback : ∀ entry ∈ pairRegionsWithNestedBacks a.fd.regions a.nestedInner effBackHVs,
    let aid_m := lookupRegionAbsId? (a.absIds.zip a.fd.regions) entry.1 |>.getD 0
    let aid_p := lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) entry.1 |>.getD 0
    if entry.2.1 then
      match entry.2.2 with
      | [bp, bm] => ρ_abs.getBack aid_p = some bp ∧ ρ_abs.getBack aid_m = some bm
      | _ => False
    else
      match entry.2.2 with
      | [bm] => ρ_abs.getBack aid_m = some bm
      | _ => False
  hctx_resBor_dir : ∀ r ∈ a.fd.regions, ∀ p ∈ (a.A_in_dir r).flatMap activeBorrowMutTys,
    isNestedMutSlot p.2 = Bool.true →
    ctx'.resBor p.1 = resBor (a.L' p.1)
  hctx_resBor_pipe : ∀ r ∈ a.nestedInner,
    ∀ p ∈ a.P_in r, ∀ ℓ τ, p = .pendingProjLoans ℓ τ [r] → ctx'.resBor ℓ = resBor (a.L' ℓ)
  hctx_resLoan : ∀ m ∈ a.muts, ctx'.resLoan m.ℓ_out = resLoan m.ℓ_pl
  hctx_cons_pipe : ∀ r ∈ a.nestedInner,
    ctx'.consumers (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r |>.getD 0) =
      [lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0]
  hctx_rem_pipe : ∀ r ∈ a.nestedInner,
    ∀ v, ctx'.remAbs (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r |>.getD 0)
      (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) v = remAbs r v
  hctx_remShr_pipe : ∀ r ∈ a.nestedInner,
    ctx'.remAbsShr (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r |>.getD 0)
      (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) = remAbsShr r
  hctx_rem_main : ∀ r ∈ a.fd.regions, ∀ cid v,
    ctx'.remAbs (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) cid v = iprop(emp)
  hctx_remShr_outer : ∀ ρ' ∈ a.fd.regions, ¬ a.nestedInner.contains ρ' = Bool.true →
    ∀ ρ_in ∈ a.nestedInner, (a.outerOf ρ_in).contains ρ' = Bool.true →
      ctx'.remAbsShr (lookupRegionAbsId? (a.absIds.zip a.fd.regions) ρ' |>.getD 0)
        (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) ρ_in |>.getD 0) =
        outerChildEdgeShr ρ' ρ_in
  hctx_cons_outer : ∀ ρ' ∈ a.fd.regions, ¬ a.nestedInner.contains ρ' = Bool.true →
    ctx'.consumers (lookupRegionAbsId? (a.absIds.zip a.fd.regions) ρ' |>.getD 0) =
      (a.nestedInner.filter (fun ρ_in => (a.outerOf ρ_in).contains ρ')).map
        fun ρ_in => lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) ρ_in |>.getD 0
  hctx_cons_main_in : ∀ r ∈ a.nestedInner,
    ctx'.consumers (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) = []
  hctx_edge_outer : ∀ ρ' ∈ a.fd.regions, ¬ a.nestedInner.contains ρ' = Bool.true →
    ∀ ρ_in ∈ a.nestedInner, (a.outerOf ρ_in).contains ρ' = Bool.true →
      ctx'.edgeChildTys (lookupRegionAbsId? (a.absIds.zip a.fd.regions) ρ' |>.getD 0)
        (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) ρ_in |>.getD 0) =
        a.fd.outerEdgeDataTysAt ρ' ρ_in
  hctx_child_main_in : ∀ r ∈ a.nestedInner,
    ctx'.childTys (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) = []
  hctx_edge_pipe : ∀ r ∈ a.nestedInner,
    ctx'.edgeChildTys (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r |>.getD 0)
      (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) = a.fd.remSlotTysFor r
  hctx_slot : ∀ r ∈ a.nestedInner,
    ∀ idx (hi : idx < (a.muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r)).length),
      let m := (a.muts.filter (fun m => isNestedMutSlot m.τ && m.τ.containsRegion r))[idx]
      ctx'.loanChildSlot? m.ℓ_out =
        some (SlotKey.childOut (lookupRegionAbsId? (a.absIds.zip a.fd.regions) m.ρ |>.getD 0)
          (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r |>.getD 0) idx)
  hreq_main : ∀ r ∈ a.fd.regions,
    fracsReq' (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) =
      shrFoldNested ((a.shrs.filter (fun e => e.ρ == r)).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl))
  hout_main : ∀ r ∈ a.fd.regions,
    fracsOut' (lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0) =
      shrFoldNested (a.inShrs.filter (fun x => x.1 == r))
  hreq_pipe : ∀ r ∈ a.nestedInner,
    fracsReq' (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r |>.getD 0) = FracMap.empty
  hout_pipe : ∀ r ∈ a.nestedInner,
    fracsOut' (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r |>.getD 0) = FracMap.empty
  harg_pm_nest : ∀ r ∈ a.fd.regions, ∀ hvs, hvs.length = (a.projMutOutNestConcOf r).length →
    concreteProjMut (GF := GF) γt r (a.projMutOutNestConcOf r) hvs ⊢
      absMutBorrowOutputsNested (GF := GF) γt a.L ctx'
        ((a.A_in_nest r).flatMap activeBorrowMutTys) hvs
  harg_pm_out : ∀ r ∈ a.fd.regions, ∀ hvs, hvs.length = (a.projMutOutDirOf r ++ a.projMutOutNestSymOf r).length →
    concreteProjMut (GF := GF) γt r (a.projMutOutDirOf r ++ a.projMutOutNestSymOf r) hvs ⊢
      absProjMutOutputs (GF := GF) γt a.S_sym (a.A_in r).2 hvs
  harg_ps_out : ∀ r, rawShrTokBag (GF := GF) γt (shrTokAt r a.symShrs) ∗
    concreteProjShr γt r (a.projShrOutDirOf r ++ a.projShrOutNestOf r) ⊢
    absProjShrOutputs γt a.S_sym (a.A_in r).2
  hret_pm_in : ∀ r, (a.projMutInDirOf r = [] ∨ a.projMutInNestOf r = []) →
    ∀ hvs, hvs.length = (a.projMutInDirOf r ++ a.projMutInNestOf r).length →
    absProjMutInputs (GF := GF) γt a.S_sym' (a.A_out r).2 hvs ⊢
      concreteProjMut γt r (a.projMutInDirOf r ++ a.projMutInNestOf r) hvs
  hret_ps_in : ∀ r, absProjShrInputs (GF := GF) γt a.S_sym' (a.A_out r).2 ⊢
    rawShrTokBag (GF := GF) γt (shrTokAt r (a.symBs.flatMap RetSymBLeafN.shrRets)) ∗
      concreteProjShr γt r (a.projShrInDirOf r ++ a.projShrInNestOf r)

theorem funSpecPostNested_rs_to_ownAbsList
    {γt : LLBC.ThreadId} {E : CoPset}
    {ρ_abs : SemEnv Eff} {ctx' : NestedResCtx GF}
    {fracsReq' fracsOut' : AbsId → FracMap}
    {effBackHVs : List (BackClosure Eff)} {pureShr noPureShr : Bool}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {outerChildEdgeShr : RegionVar → RegionVar → IProp GF}
    (a : NestedCallRsArgs)
    (hp : NestedCallRsPure a effBackHVs)
    (hi : NestedCallRsIris γt ρ_abs ctx' fracsReq' fracsOut' effBackHVs pureShr noPureShr
      resBor resLoan remAbs remAbsShr outerChildEdgeShr a) :
    let id_main := fun r => lookupRegionAbsId? (a.absIds.zip a.fd.regions) r |>.getD 0
    let id_pipe := fun r => lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r |>.getD 0
    let newEdges : List (HandoffEdge GF) :=
      (a.fd.regions.filter (fun ρ' => !a.nestedInner.contains ρ')).flatMap fun ρ' =>
        (a.nestedInner.filter (fun ρ_in => (a.outerOf ρ_in).contains ρ')).map fun ρ_in =>
          ⟨id_main ρ', id_pipe ρ_in, outerChildEdge ρ' ρ_in, iprop(emp)⟩
    let As := buildNestedAbsList a.fd.regions a.nestedInner a.absIds a.pipeIds a.outerOf
      (fun _ => []) (fun r => a.P_in r ++ a.P_out r)
      (fun r => (a.A_in r).1 ++ (a.A_out r).1) (fun r => (a.A_in r).2 ++ (a.A_out r).2)
      a.fd.remSlotTysFor a.fd.outerEdgeDataTysAt noPureShr
    ([∗list] entry ∈ pairRegionsWithNestedBacks a.fd.regions a.nestedInner effBackHVs,
      let r := entry.1
      if entry.2.1 then
        match entry.2.2 with
        | [b_pipe, b_main] =>
            let outerParents := ((a.outerOf r).filter (fun ρ' => a.fd.regions.contains ρ')).map
              (fun ρ' => (ρ', (a.fd.outerChildDataTysAt ρ').length))
            BI.sep
              (ConcreteAbsInterpPipeG γt E resBor resLoan remAbs outerChildEdge remAbsShr outerChildEdgeShr r
                (llbcNestedPendingLoansListAt r a.fd.params a.arg_llbcs)
                outerParents
                (llbcNestedPendingBorrowsAt r a.fd.retTy a.v_ret_llbc)
                (a.fd.remSlotTysFor r).length
                b_pipe pureShr)
              (ConcreteAbsInterpMainNestedG γt E remAbs remAbsShr r
                (a.loansInOf r)
                (a.projMutInDirOf r ++ a.projMutInNestOf r)
                (a.projShrInDirOf r ++ a.projShrInNestOf r)
                (a.fd.remSlotTysFor r).length
                (a.borrowsOutOf r)
                (a.projMutOutDirOf r ++ a.projMutOutNestOf r)
                (a.projShrOutDirOf r ++ a.projShrOutNestOf r)
                (shrTokAt r a.shrRets) (shrTokAt r a.allShrs)
                b_main pureShr)
        | _ => iprop(False)
      else
        match entry.2.2 with
        | [b_main] =>
            let waitingInners := a.nestedInner.filter (fun ρ_in => (a.outerOf ρ_in).contains r)
            ConcreteAbsInterpOuterNestedG γt E resBor resLoan outerChildEdge outerChildEdgeShr r waitingInners
              (a.loansInOf r) (a.projMutInDirOf r) (a.projShrInDirOf r)
              (a.borrowsOutOf r) (a.projMutOutDirOf r) (a.projShrOutDirOf r)
              (shrTokAt r a.shrRets) (shrTokAt r a.allShrs)
              (a.fd.outerChildDataTysAt r).length
              b_main pureShr
        | _ => iprop(False)) ⊢
      OwnAbsListNested γt E a.L' a.S' a.S_sym' ρ_abs ctx' fracsReq' fracsOut' As
        (edgesExtraOuts newEdges) (edgesExtraIns newEdges)
        (edgesExtraShrOuts newEdges) (edgesExtraShrIns newEdges) := by
  intro id_main id_pipe newEdges As
  obtain ⟨hsub_ni, houter_ok, hshrs_perm_at, hhall_perm_L', hout_no_bsr, hout_no_bms,
      hno_pb_out, hno_triples, hshrs_mem, hmut_noself, hmut_gb, hbor_fa_L'⟩ :=
    to_ownAbsList_pure_facts (_S_sym := a.S_sym) (_S_sym' := a.S_sym')
      (absIds := a.absIds) (pipeIds := a.pipeIds) (fd := a.fd)
      (A_in_dir := a.A_in_dir) (A_in_nest := a.A_in_nest)
      hp.hnested_eq hp.houterOf_eq hp.hws2 hp.hret_child hp.hA_in_vals hp.hb hp.hL_in hp.hL_inShrs
      hp.hperm_all hp.hno_triples_in (fun r hr => (hp.hargs_slots r hr).1)
  have ⟨hinjM, hinjP, hdisj_MP⟩ := funSpecPostNested_rs_inj_ids hp.hndR hp.hndNI hp.hlenA hp.hlenP hp.hnd_ids
  have houter_nd : ∀ r ∈ a.nestedInner, (a.outerOf r).Nodup := fun r _ => by
    rw [hp.houterOf_eq]; exact outerRegionsOfInnerTys_nodup _ _ _
  have hedges := newEdges_extraOuts_and_extraIns (GF := GF) a.outerOf outerChildEdge hp.hndR hp.hndNI
    houter_nd hinjM hinjP hdisj_MP hsub_ni houter_ok
  have hedges_shr_emp : ∀ aid, ∀ p ∈ edgesExtraShrOuts newEdges aid, p.2 = iprop(emp) := by
    intro aid p hp_mem
    dsimp only [edgesExtraShrOuts, newEdges] at hp_mem
    rw [List.mem_map] at hp_mem; obtain ⟨e, he, rfl⟩ := hp_mem
    rw [List.mem_filter] at he; obtain ⟨he', _⟩ := he
    rw [List.mem_flatMap] at he'; obtain ⟨ρ', _, he''⟩ := he'
    obtain ⟨ρ_in, _, rfl⟩ := List.mem_map.mp he''
    rfl
  have hctx_child_outer : ∀ ρ' ∈ a.fd.regions, ¬ a.nestedInner.contains ρ' = Bool.true →
      ctx'.childTys (id_main ρ') = a.fd.outerChildDataTysAt ρ' := by
    intro ρ' hρ' hnf
    dsimp only [NestedResCtx.childTys]
    rw [hi.hctx_cons_outer ρ' hρ' hnf, List.flatMap_map]
    dsimp only [FunDecl.outerChildDataTysAt, FunDecl.outerEdgeDataTysAt]
    rw [← hp.hnested_eq, ← hp.houterOf_eq]
    suffices hgen : ∀ l : List RegionVar,
        (∀ ρ_in ∈ l, ctx'.edgeChildTys (id_main ρ') (id_pipe ρ_in) = a.fd.outerEdgeDataTysAt ρ' ρ_in) →
        (l.flatMap fun ρ_in => ctx'.edgeChildTys (id_main ρ') (id_pipe ρ_in)) =
          l.flatMap fun ρ_in => a.fd.outerEdgeDataTysAt ρ' ρ_in from
      hgen _ fun ρ_in hρ_in => by
        have hmem := List.mem_filter.mp hρ_in
        exact hi.hctx_edge_outer ρ' hρ' hnf ρ_in hmem.1 hmem.2
    intro l hl; induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.flatMap_cons, hl x List.mem_cons_self, ih fun y hy => hl y (List.mem_cons_of_mem _ hy)]
  have hctx_edge_main : ∀ r ∈ a.fd.regions, ¬ a.nestedInner.contains r = Bool.true →
      ∀ ρ_in ∈ a.nestedInner.filter (fun ρ_in => (a.outerOf ρ_in).contains r),
        ctx'.edgeChildTys (id_main r) (id_pipe ρ_in) = ctx'.childTys (id_main r) := by
    intro r hr hnf ρ_in hρ_in
    have hmem := List.mem_filter.mp hρ_in
    rw [hctx_child_outer r hr hnf, hi.hctx_edge_outer r hr hnf ρ_in hmem.1 hmem.2]
    have hr_ni : ρ_in ∈ nestedInnerRegionsOf a.fd.regions (a.fd.params.map Prod.snd) a.fd.retTy :=
      hp.hnested_eq ▸ hmem.1
    have hr_o : r ∈ outerRegionsOfInnerTys (a.fd.params.map Prod.snd) a.fd.retTy ρ_in :=
      hp.houterOf_eq ▸ List.contains_iff_mem.mp hmem.2
    dsimp only [FunDecl.outerEdgeDataTysAt]
    exact (outActiveParent_unique_dataTys a.fd hp.hws2 hp.hret_regs hr_ni hr_o hr).symm
  let pipeEntry : RegionVar → BackClosure Eff → IProp GF := fun r b_pipe =>
    let outerParents := ((a.outerOf r).filter (fun ρ' => a.fd.regions.contains ρ')).map
      (fun ρ' => (ρ', (a.fd.outerChildDataTysAt ρ').length))
    ConcreteAbsInterpPipeG γt E resBor resLoan remAbs outerChildEdge remAbsShr outerChildEdgeShr r
      (llbcNestedPendingLoansListAt r a.fd.params a.arg_llbcs)
      outerParents
      (llbcNestedPendingBorrowsAt r a.fd.retTy a.v_ret_llbc)
      (a.fd.remSlotTysFor r).length
      b_pipe pureShr
  let mainNestEntry : RegionVar → BackClosure Eff → IProp GF := fun r b_main =>
    ConcreteAbsInterpMainNestedG γt E remAbs remAbsShr r
      (a.loansInOf r)
      (a.projMutInDirOf r ++ a.projMutInNestOf r)
      (a.projShrInDirOf r ++ a.projShrInNestOf r)
      (a.fd.remSlotTysFor r).length
      (a.borrowsOutOf r)
      (a.projMutOutDirOf r ++ a.projMutOutNestOf r)
      (a.projShrOutDirOf r ++ a.projShrOutNestOf r)
      (shrTokAt r a.shrRets) (shrTokAt r a.allShrs)
      b_main pureShr
  let mainOutEntry : RegionVar → BackClosure Eff → IProp GF := fun r b_main =>
    let waitingInners := a.nestedInner.filter (fun ρ_in => (a.outerOf ρ_in).contains r)
    ConcreteAbsInterpOuterNestedG γt E resBor resLoan outerChildEdge outerChildEdgeShr r waitingInners
      (a.loansInOf r) (a.projMutInDirOf r) (a.projShrInDirOf r)
      (a.borrowsOutOf r) (a.projMutOutDirOf r) (a.projShrOutDirOf r)
      (shrTokAt r a.shrRets) (shrTokAt r a.allShrs)
      (a.fd.outerChildDataTysAt r).length
      b_main pureShr
  have hpipe_br : ∀ r ∈ a.fd.regions, a.nestedInner.contains r = Bool.true → ∀ bp bm,
      (r, Bool.true, [bp, bm]) ∈ pairRegionsWithNestedBacks a.fd.regions a.nestedInner effBackHVs →
      let aid_p := id_pipe r
      let aid_m := id_main r
      let waits := (a.outerOf r).filterMap (lookupRegionAbsId? (a.absIds.zip a.fd.regions))
      let A_p : RegionAbs := ⟨aid_p, [r], [], a.P_in r ++ a.P_out r, waits, [(aid_m, a.fd.remSlotTysFor r)], noPureShr⟩
      pipeEntry r bp ⊢ OwnAbsEntryNested γt E a.L' a.S' a.S_sym' ρ_abs ctx'
        (fracsReq' aid_p) (fracsOut' aid_p) A_p
        (edgesExtraOuts newEdges aid_p) (edgesExtraIns newEdges aid_p)
        (edgesExtraShrOuts newEdges aid_p) (edgesExtraShrIns newEdges aid_p) := by
    intro r hr hn bp bm hmem_pr
    have hr_ni : r ∈ a.nestedInner := List.contains_iff_mem.mp hn
    have hback_bp : ρ_abs.getBack (id_pipe r) = some bp := by
      have hb_e := hi.hback _ hmem_pr; simp only [↓reduceIte] at hb_e; exact hb_e.1
    have hctx_child_pipe : ctx'.childTys (id_pipe r) = a.fd.remSlotTysFor r := by
      dsimp only [NestedResCtx.childTys, id_pipe, id_main]
      rw [hi.hctx_cons_pipe r hr_ni, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        hi.hctx_edge_pipe r hr_ni]
    exact to_ownAbsList_pipe_br hp.hnested_eq hp.houterOf_eq hr_ni hi.hpure hp.hws2 hp.hret_child
      hp.hret_regs hp.hndR hp.hlenA hinjM (houter_ok r hr_ni) hback_bp hp.hb hp.hmut_reg
      hmut_noself hmut_gb (hp.hL_pipe_in r hr_ni) (hp.hargs_slots r hr).2.1
      (hp.hargs_slots r hr).2.2.1 (hi.hctx_resBor_pipe r hr_ni) hi.hctx_resLoan
      (hi.hctx_cons_pipe r hr_ni) (hi.hctx_rem_pipe r hr_ni) (hi.hctx_remShr_pipe r hr_ni)
      (fun ρ' hρ' => by
        have hm := List.mem_filter.mp hρ'
        have hρ'_r := List.contains_iff_mem.mp hm.2
        have hρ'_o : ρ' ∈ a.outerOf r := hm.1
        exact hi.hctx_remShr_outer ρ' hρ'_r
          (fun hc => by
            have h := (houter_ok r hr_ni ρ' hρ'_o).2
            simp [List.contains_iff_mem.mp hc] at h)
          r hr_ni (List.contains_iff_mem.mpr hρ'_o))
      (fun ρ' hρ' hnf ho => hi.hctx_edge_outer ρ' hρ' hnf r hr_ni ho) hctx_child_pipe
      (hi.hctx_slot r hr_ni) (hi.hreq_pipe r hr_ni) (hi.hout_pipe r hr_ni)
      (hedges.2.1 r hr_ni).1 (hedges.2.1 r hr_ni).2 (hedges_shr_emp (id_pipe r))
  have hmainNest_br : ∀ r ∈ a.fd.regions, a.nestedInner.contains r = Bool.true → ∀ bp bm,
      (r, Bool.true, [bp, bm]) ∈ pairRegionsWithNestedBacks a.fd.regions a.nestedInner effBackHVs →
      let aid_p := id_pipe r
      let aid_m := id_main r
      let A_m : RegionAbs := ⟨aid_m, [r], (a.A_in r).1 ++ (a.A_out r).1, (a.A_in r).2 ++ (a.A_out r).2, [aid_p], [], noPureShr⟩
      mainNestEntry r bm ⊢ OwnAbsEntryNested γt E a.L' a.S' a.S_sym' ρ_abs ctx'
        (fracsReq' aid_m) (fracsOut' aid_m) A_m
        (edgesExtraOuts newEdges aid_m) (edgesExtraIns newEdges aid_m)
        (edgesExtraShrOuts newEdges aid_m) (edgesExtraShrIns newEdges aid_m) := by
    intro r hr hn bp bm hmem_pr
    have hr_ni : r ∈ a.nestedInner := List.contains_iff_mem.mp hn
    have hback_bm : ρ_abs.getBack (id_main r) = some bm := by
      have hb_e := hi.hback _ hmem_pr; simp only [↓reduceIte] at hb_e; exact hb_e.2
    obtain ⟨hloans_nn, hbor_nn, hno_mix_in, hno_mix_out⟩ := hp.hnest_prep r hr_ni
    exact to_ownAbsList_mainNest_br (hp.hA_in_vals r hr) hi.hpure hback_bm (hp.hno_pl_in r hr)
      (hno_pb_out r) (hp.hloans_in r) hloans_nn (hp.hb.mut_out r) hp.hmut_L hp.hshr_L
      (hp.hin_loans_nil r hr) (hout_no_bms r) (hbor_fa_L' r hr) hbor_nn
      (hp.hargs_slots r hr).2.2.2.1 hno_mix_in hno_mix_out
      (hp.hargs_slots r hr).2.2.2.2.1 (hp.hargs_slots r hr).2.2.2.2.2.1 (hp.hL_nest r hr)
      (hp.hargs_slots r hr).2.2.2.2.2.2 (hp.hprojLoans_len r) (hi.harg_pm_nest r hr) (hi.hret_pm_in r)
      (hi.harg_pm_out r hr) (hi.hret_ps_in r) (hi.harg_ps_out r) hp.hS_sym_old
      (hi.hctx_rem_pipe r hr_ni) (hi.hctx_remShr_pipe r hr_ni)
      (hi.hctx_cons_main_in r hr_ni) (hi.hctx_child_main_in r hr_ni) (congrArg List.length (hi.hctx_edge_pipe r hr_ni))
      (hi.hreq_main r hr) (hi.hout_main r hr) (hedges.2.2 r hr_ni).1 (hedges.2.2 r hr_ni).2
      (hedges_shr_emp (id_main r))
      (hshrs_perm_at r) (hhall_perm_L' r) hp.hS_shrs hp.hS_in
      (fun e he hρ => by have h := hshrs_mem r hr e he hρ [] noPureShr; rw [hn] at h; exact h)
      (hp.hin_bsr r) (hout_no_bsr r) (hno_triples r hr)
  have hmainOut_br : ∀ r ∈ a.fd.regions, a.nestedInner.contains r = Bool.false → ∀ bm,
      (r, Bool.false, [bm]) ∈ pairRegionsWithNestedBacks a.fd.regions a.nestedInner effBackHVs →
      let aid_m := id_main r
      let outEdges := (a.nestedInner.filter (fun r_in => (a.outerOf r_in).contains r)).filterMap fun r_in =>
        (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r_in).map fun id_p => (id_p, a.fd.outerEdgeDataTysAt r r_in)
      let A_m : RegionAbs := ⟨aid_m, [r], (a.A_in r).1 ++ (a.A_out r).1, (a.A_in r).2 ++ (a.A_out r).2, [], outEdges, noPureShr⟩
      mainOutEntry r bm ⊢ OwnAbsEntryNested γt E a.L' a.S' a.S_sym' ρ_abs ctx'
        (fracsReq' aid_m) (fracsOut' aid_m) A_m
        (edgesExtraOuts newEdges aid_m) (edgesExtraIns newEdges aid_m)
        (edgesExtraShrOuts newEdges aid_m) (edgesExtraShrIns newEdges aid_m) := by
    intro r hr hnf bm hmem_pr
    have hback_bm : ρ_abs.getBack (id_main r) = some bm := by
      have hb_e := hi.hback _ hmem_pr; simp only [Bool.false_eq_true, ↓reduceIte] at hb_e; exact hb_e
    have hedge := hedges.1 r hr (fun hm => Bool.noConfusion (hm.symm.trans hnf))
    obtain ⟨hnest_nil, hpm_sym_zero, hret_nest_mut_nil, hret_nest_adt_nil, hparam_nest_adt_nil⟩ :=
      hp.hout_prep r hr hnf
    exact to_ownAbsList_mainOut_br (hp.hA_in_vals r hr) hi.hpure hback_bm (hp.hno_pl_in r hr)
      (hno_pb_out r) hnest_nil hpm_sym_zero hret_nest_mut_nil hret_nest_adt_nil hparam_nest_adt_nil
      (hp.hloans_in r) (hp.hb.mut_out r) hp.hmut_L hi.hctx_resLoan hp.hshr_L (hp.hin_loans_nil r hr)
      (hout_no_bms r) (hbor_fa_L' r hr) (hi.hctx_resBor_dir r hr) (hp.hargs_slots r hr).2.2.2.2.2.2
      (hp.hprojLoans_len r) (hi.hret_pm_in r) (hi.harg_pm_out r hr) (hi.hret_ps_in r) (hi.harg_ps_out r)
      hp.hS_sym_old (hi.hctx_rem_main r hr)
      (fun ρ_in hρ_in => by
        have hm := List.mem_filter.mp hρ_in
        exact hi.hctx_remShr_outer r hr (fun hc => Bool.noConfusion (hc.symm.trans hnf)) ρ_in hm.1 hm.2)
      (hi.hctx_cons_outer r hr (fun hc => Bool.noConfusion (hc.symm.trans hnf)))
      (hctx_edge_main r hr (fun hc => Bool.noConfusion (hc.symm.trans hnf)))
      (congrArg List.length (hctx_child_outer r hr (fun hc => Bool.noConfusion (hc.symm.trans hnf))))
      (hi.hreq_main r hr) (hi.hout_main r hr) hedge.1 hedge.2 (hedges_shr_emp (id_main r))
      (hshrs_perm_at r) (hhall_perm_L' r)
      hp.hS_shrs hp.hS_in (fun e he hρ => by
        have h := hshrs_mem r hr e he hρ
          ((a.nestedInner.filter (fun r_in => (a.outerOf r_in).contains r)).filterMap fun r_in =>
            (lookupRegionAbsId? (a.pipeIds.zip a.nestedInner) r_in).map fun id_p => (id_p, a.fd.outerEdgeDataTysAt r r_in))
          noPureShr
        rw [hnf] at h; exact h)
      (hp.hin_bsr r) (hout_no_bsr r) (hno_triples r hr)
  exact buildNestedAbsPrefix_to_ownAbsList
    (extraOutsOf := edgesExtraOuts newEdges) (extraInOf := edgesExtraIns newEdges)
    (extraShrOutsOf := edgesExtraShrOuts newEdges) (extraShrInOf := edgesExtraShrIns newEdges)
    a.fd.regions a.nestedInner a.absIds a.pipeIds a.outerOf
    (fun r => a.P_in r ++ a.P_out r) (fun r => (a.A_in r).2 ++ (a.A_out r).2)
    (fun r => (a.A_in r).1 ++ (a.A_out r).1)
    a.fd.remSlotTysFor a.fd.outerEdgeDataTysAt noPureShr
    pipeEntry mainNestEntry mainOutEntry
    a.fd.regions effBackHVs (fun _ h => h) hp.hlen_back hpipe_br hmainNest_br hmainOut_br

end NestedAbsAssembly

/-! ## Section 2: `OwnIntermNested`, `evalArgs_lwp_nested_sound`, `stmt_assign_nested_finish`, & `callSymbolic_nested_wf` -/

section OwnIntermNestedCore

open LeanDev.LLBC.Iris

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

/-- Generalized `OwnStateNested` tracking `f_held : FracMap` and `symBs_held : List SymId`
    for intermediate `EvalOp` / `EvalArgs` / `callSymbolic` values. -/
def OwnIntermNested (γt : LLBC.ThreadId) (M : CoPset)
    (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (S_sym : SymCtx)
    (uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed)
    (bMap : LLBCSharp.Var → Option PL.BlockId)
    (ctx : NestedResCtx GF)
    (fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap)
    (fracsAbsReq fracsAbsOut : AbsId → FracMap)
    (f_pool f_held qTargets : FracMap) (ls_pool : List LLBCSharp.Loan)
    (symBs_held : List LLBCSharp.SymId)
    (L_ext : LLBCSharp.Loan → Option LLBC.Loan)
    (S_ext : ShrCtx)
    (Ω : LLBCSharp.State) (ρ : SemEnv Eff) : IProp GF :=
  let f_total := FracMap.add f_held
    (FracMap.add f_pool
      (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut)))
  iprop(∃ (edges : List (HandoffEdge GF)),
    ⌜((Ω.abs.map RegionAbs.absId).Nodup ∧
      (stateValSymBs Ω ++ symBs_held).Nodup ∧
      (∀ σ ∈ stateValSymBs Ω ++ symBs_held, (S_sym σ).isSome = Bool.true) ∧
      (∀ A ∈ Ω.abs, ∀ p ∈ A.projs, p.isPending = Bool.false →
        ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true)) ∧
      ls_pool.Nodup ∧
      (∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
      (∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_pool ℓ)) ∧
      (∀ ℓ, (∃ id v, Ω id = some v ∧ v.containsLoanShr ℓ = Bool.true) →
        f_total ℓ = foldEnvFrac Ω.env loanFracsEnv ℓ) ∧
      (∀ ℓ, ∀ A ∈ Ω.abs, A.containsLoanShr ℓ = Bool.true →
        optQpLe (fracsAbsReq A.absId ℓ) (f_total ℓ)) ∧
      (∀ ℓ q, qTargets ℓ = some q →
        (Ω.containsBorrowShrRes ℓ ∨ (f_held ℓ).isSome = Bool.true) ∧
        ¬ Ω.containsLoanShr ℓ ∧ f_total ℓ = some q) ∧
      (∀ ℓ, (f_total ℓ).isSome = Bool.true → (S ℓ).isSome = Bool.true) ∧
      (∀ ℓ v_shr, Ω.findSharedLoanVal? ℓ = some v_shr →
        ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
          ValMatchesLLBCShr L S ρ.vars v_shr u_pl hv_s S_sym) ∧
      ShrCtxLocalEvalAgree qTargets Ω ρ.vars S ∧
      (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
        ¬ Ω.containsLoanShr ℓ ∧ ¬ Ω.containsLoanMut ℓ ∧ L ℓ = ℓ_pl) ∧
      (∀ ℓ us, S_ext ℓ = some us →
        (qTargets ℓ).isSome = Bool.true ∧ S ℓ = some us) ∧
      (∀ P ∈ Ω.abs,
        (ctx.consumers P.absId).Nodup ∧
        (∀ cid, cid ∈ ctx.consumers P.absId ↔ ∃ C ∈ Ω.abs, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
        (∀ cid, ctx.edgeChildTys P.absId cid = P.edgeOutTysFor cid) ∧
        ctx.consumers P.absId = P.consumers)) ∧
      HandoffEdgesWF Ω edges⌝ ∗
    ([∗map] id ↦ v ∈ Ω.env, OwnIdEntry γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id v) ∗
    OwnAbsListNested γt M L S S_sym ρ ctx fracsAbsReq fracsAbsOut Ω.abs
      (edgesExtraOuts edges) (edgesExtraIns edges)
      (edgesExtraShrOuts edges) (edgesExtraShrIns edges) ∗
    shrTokBag γt L S f_pool ls_pool ∗
    symRawShrBagOf γt S_sym (stateValSymBs Ω))

theorem OwnStateNested.keep_pure_dom {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : SemEnv Eff} :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnStateNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ ∗
      ⌜(∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → Ω.containsLoan ℓ) ∧
        (∀ ℓ us, S_ext ℓ = some us → (qTargets ℓ).isSome = Bool.true ∧ S ℓ = some us)⌝ := by
  unfold OwnStateNested
  iintro ⟨%edges, ⟨%hp, %hedge⟩, Hrest⟩
  isplitr []
  · iexists edges; isplitl []; · ipureintro; exact ⟨hp, hedge⟩
    · iexact Hrest
  · ipureintro; exact ⟨fun ℓ ℓ_pl hL => (hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ℓ ℓ_pl hL).1,
      hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

theorem OwnStateNested.to_interm {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : SemEnv Eff} :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnIntermNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool FracMap.empty qTargets ls_pool [] L_ext S_ext Ω ρ := by
  unfold OwnStateNested OwnIntermNested
  simp only [FracMap.empty_add, FracMap.empty_apply, List.append_nil]
  iintro ⟨%edges, ⟨%hp, %hedge⟩, Hrest⟩
  iexists edges; isplitl []
  · ipureintro
    rcases hp with ⟨h1, hsb1, hsb2, hsb3, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hdag⟩
    exact ⟨⟨h1, hsb1, hsb2, hsb3, h2, h3, h4, h5, h6,
      fun ℓ q hq => ⟨Or.inl (h7 ℓ q hq).1, (h7 ℓ q hq).2⟩,
      h8, h9, h10, fun ℓ ℓ_pl hL => (h11 ℓ ℓ_pl hL).2, h12, hdag⟩, hedge⟩
  · iexact Hrest

theorem OwnIntermNested.to_state {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : SemEnv Eff}
    (hL_ext_dom : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → Ω.containsLoan ℓ) :
    OwnIntermNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool FracMap.empty qTargets ls_pool [] L_ext S_ext Ω ρ ⊢
      OwnStateNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ := by
  unfold OwnStateNested OwnIntermNested
  simp only [FracMap.empty_add, FracMap.empty_apply, List.append_nil]
  iintro ⟨%edges, ⟨%hp, %hedge⟩, Hrest⟩
  iexists edges; isplitl []
  · ipureintro
    rcases hp with ⟨h1, hsb1, hsb2, hsb3, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hdag⟩
    refine ⟨⟨h1, hsb1, hsb2, hsb3, h2, h3, h4, h5, h6,
      fun ℓ q hq => ⟨(h7 ℓ q hq).1.resolve_right (by simp), (h7 ℓ q hq).2⟩,
      h8, h9, h10, fun ℓ ℓ_pl hL => ⟨hL_ext_dom ℓ ℓ_pl hL, h11 ℓ ℓ_pl hL⟩, h12, hdag⟩, hedge⟩
  · iexact Hrest

theorem OwnIntermNested.congr_env {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_held qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {symBs_held : List LLBCSharp.SymId}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ ρ' : SemEnv Eff}
    (hsym : ∀ σ, ¬ Ω.FreshSym σ → ρ'.getVar (.sym σ) = ρ.getVar (.sym σ))
    (hid : ∀ id v, Ω id = some v → v.isBot = Bool.false →
      ρ'.getVar (identKey id) = ρ.getVar (identKey id))
    (hback : ∀ A ∈ Ω.abs, ρ'.getBack A.absId = ρ.getBack A.absId) :
    OwnIntermNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool f_held qTargets ls_pool symBs_held L_ext S_ext Ω ρ ⊢
      OwnIntermNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool f_held qTargets ls_pool symBs_held L_ext S_ext Ω ρ' := by
  unfold OwnIntermNested
  iintro ⟨%edges, ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hres, %hshr_env, %hshr_abs,
      %hqt, %hS, %hval, %hagree, %hLext, %hSext, %hdag⟩, %hedge⟩,
    Henv, Habs, Hpool, Hsb⟩
  iexists edges; isplitl []
  · ipureintro
    refine ⟨⟨hnd, hsb_nd, hsb_some, hproj_some, hls, hcov, hres, hshr_env, hshr_abs, hqt, hS, ?_,
      hagree.congr_env (fun σ hnf => by simpa [SemEnv.getVar] using (hsym σ hnf).symm), hLext, hSext,
      hdag⟩, hedge⟩
    intro ℓ v_shr hfind
    obtain ⟨u_pl, hv_s, hSℓ, hns, hm⟩ := hval ℓ v_shr hfind
    exact ⟨u_pl, hv_s, hSℓ, hns,
      ValMatchesLLBCShr.congr_env (fun σ hc => by
        simpa [SemEnv.getVar] using (hsym σ (not_freshSym_of_findSharedLoanVal? hfind hc)).symm) hm⟩
  isplitl [Henv]
  · iapply (BI.BigSepM.bigSepM_mono (m := Ω.env) fun {id v} hget =>
      OwnIdEntry.congr_env (fun hnb => by simpa [SemEnv.getVar] using hid id v hget hnb) fun σ hcs => by
        simpa [SemEnv.getVar] using (hsym σ (fun hf => hf (Or.inl ⟨id, v, hget, hcs⟩))).symm) $$ Henv
  isplitl [Habs]
  · iapply (OwnAbsListNested.congr_env hback) $$ Habs
  · iframe Hpool Hsb

theorem OwnIntermNested.focus_var_env {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_held qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {symBs_held : List LLBCSharp.SymId}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : SemEnv Eff} {env : PL.Iris.VarEnv}
    {x : LLBCSharp.Var} {v_root : LLBCSharp.Val}
    (henv : EnvMatchesBMap bMap env) (hroot : Ω (.var x) = some v_root) :
    OwnIntermNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool f_held qTargets ls_pool symBs_held L_ext S_ext Ω ρ ⊢
      ∃ (bi : PL.BlockId) (v_llbc : LLBC.Val) (hv_root : DataVal),
        ⌜bMap x = some bi ∧ env x = some bi ∧
          (v_root.isBot = Bool.false → ρ.getVar (.prog x) = some hv_root)⌝ ∗
        ((.block bi) ↦llbc[γt] v_llbc) ∗
        OwnValLoanFrac γt L S ρ.vars (fracsEnv (.var x)) (loanFracsEnv (.var x)) v_root v_llbc hv_root S_sym ∗
        ((((.block bi) ↦llbc[γt] v_llbc) ∗
            OwnValLoanFrac γt L S ρ.vars (fracsEnv (.var x)) (loanFracsEnv (.var x)) v_root v_llbc hv_root S_sym) -∗
          OwnIntermNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
            f_pool f_held qTargets ls_pool symBs_held L_ext S_ext Ω ρ) := by
  unfold OwnIntermNested
  iintro ⟨%edges, %hp, Henv, Habs, Hpool, Hsb⟩
  icases (BI.BigSepM.bigSepM_lookup_acc (M := LLBCSharp.StateF) hroot).1 $$ Henv with ⟨Hvar, Hclose⟩
  have h_unfold : OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv (.var x) v_root ⊢
      ∃ (bi : PL.BlockId) (v_llbc : LLBC.Val) (hv_root : DataVal),
        ⌜bMap x = some bi ∧ (v_root.isBot = Bool.false → ρ.getVar (.prog x) = some hv_root)⌝ ∗
        ((.block bi) ↦llbc[γt] v_llbc) ∗
        OwnValLoanFrac γt L S ρ.vars (fracsEnv (.var x)) (loanFracsEnv (.var x)) v_root v_llbc hv_root S_sym := by
    dsimp only [OwnIdEntry, OwnVarEntry, pointsToVar, SemEnv.getVar]; exact .rfl
  have h_fold : (∃ (bi : PL.BlockId) (v_llbc : LLBC.Val) (hv_root : DataVal),
        ⌜bMap x = some bi ∧ (v_root.isBot = Bool.false → ρ.getVar (.prog x) = some hv_root)⌝ ∗
        ((.block bi) ↦llbc[γt] v_llbc) ∗
        OwnValLoanFrac γt L S ρ.vars (fracsEnv (.var x)) (loanFracsEnv (.var x)) v_root v_llbc hv_root S_sym) ⊢
      OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv (.var x) v_root := by
    dsimp only [OwnIdEntry, OwnVarEntry, pointsToVar, SemEnv.getVar]; exact .rfl
  icases h_unfold $$ Hvar with ⟨%bi, %v_llbc, %hv_root, ⟨%hb, %hρ⟩, Hpt, Hv⟩
  iexists bi, v_llbc, hv_root
  isplit; · ipureintro; exact ⟨hb, henv x bi hb, hρ⟩
  isplitl [Hpt]; · iexact Hpt
  isplitl [Hv]; · iexact Hv
  · iintro ⟨Hpt, Hv⟩
    iexists edges; isplitl []; · ipureintro; exact hp
    isplitr [Habs Hpool Hsb]
    · iapply Hclose; iapply h_fold; iexists bi, v_llbc, hv_root
      isplit; · ipureintro; exact ⟨hb, hρ⟩
      iframe Hpt Hv
    · iframe Habs Hpool Hsb

theorem OwnIntermNested.symBs_nodup {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_held qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {symBs_held : List LLBCSharp.SymId}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : SemEnv Eff} :
    OwnIntermNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool f_held qTargets ls_pool symBs_held L_ext S_ext Ω ρ ⊢
      ⌜(stateValSymBs Ω ++ symBs_held).Nodup⌝ ∗
      OwnIntermNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool f_held qTargets ls_pool symBs_held L_ext S_ext Ω ρ := by
  unfold OwnIntermNested
  iintro ⟨%edges, %hp, Hrest⟩
  isplitl []; · ipureintro; exact hp.1.2.1
  iexists edges; isplitl []; · ipureintro; exact hp
  iexact Hrest

theorem OwnIntermNested.pool_facts {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_held qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {symBs_held : List LLBCSharp.SymId}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : SemEnv Eff} :
    OwnIntermNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool f_held qTargets ls_pool symBs_held L_ext S_ext Ω ρ ⊢
      ⌜ls_pool.Nodup ∧ (∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
        (∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_pool ℓ)) ∧
        (∀ ℓ v_shr, Ω.findSharedLoanVal? ℓ = some v_shr →
          ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ ValMatchesLLBCShr L S ρ.vars v_shr u_pl hv_s S_sym)⌝ ∗
      OwnIntermNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool f_held qTargets ls_pool symBs_held L_ext S_ext Ω ρ := by
  unfold OwnIntermNested
  iintro ⟨%edges, ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hres, %hshr_e, %hshr_a,
      %hqt, %hS, %hval, %hagree, %hLext, %hSext, %hdag⟩, %hedge⟩, Hrest⟩
  isplitl []
  · ipureintro
    exact ⟨hls, hcov, hres, fun ℓ v_shr hf =>
      let ⟨u_pl, hv_s, hSℓ, _, hm⟩ := hval ℓ v_shr hf; ⟨u_pl, hv_s, hSℓ, hm⟩⟩
  iexists edges; isplitl []
  · ipureintro
    exact ⟨⟨hnd, hsb_nd, hsb_some, hproj_some, hls, hcov, hres, hshr_e, hshr_a,
      hqt, hS, hval, hagree, hLext, hSext, hdag⟩, hedge⟩
  iexact Hrest

private theorem fracMap_set_var_conserve_tail_nl {Ω : LLBCSharp.State}
    {x : LLBCSharp.Var} {v_root w : LLBCSharp.Val}
    {fracsEnv : LLBCSharp.Ident → FracMap} {f_w f_pool f_held f_held' : FracMap} (tail : FracMap)
    (hroot : Ω (.var x) = some v_root)
    (hf_eq : FracMap.add f_held' f_w = FracMap.add f_held (fracsEnv (.var x))) :
    FracMap.add f_held' (FracMap.add f_pool
      (FracMap.add (foldEnvFrac (Ω.set (.var x) w).env
        (fun id' => if id' == .var x then f_w else fracsEnv id')) tail)) =
    FracMap.add f_held (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) tail)) := by
  have hc : FracMap.add f_held' (FracMap.add f_pool
      (foldEnvFrac (Ω.set (.var x) w).env (fun id' => if id' == .var x then f_w else fracsEnv id'))) =
      FracMap.add f_held (FracMap.add f_pool (foldEnvFrac Ω.env fracsEnv)) := by
    dsimp only [LLBCSharp.State.set]
    rw [foldEnvFrac_set_of_some fracsEnv f_w hroot, foldEnvFrac_delete (env := Ω.env) fracsEnv hroot]
    have h1 : ∀ a b c d : FracMap,
        FracMap.add a (FracMap.add b (FracMap.add c d)) = FracMap.add (FracMap.add a c) (FracMap.add b d) := by
      intro a b c d; simp only [← FracMap.add_assoc]; congr 1
      rw [FracMap.add_assoc a b c, FracMap.add_comm b c, ← FracMap.add_assoc a c b]
    rw [h1, h1, hf_eq]
  simp only [← FracMap.add_assoc] at hc ⊢; rw [hc]

private theorem containsBorrowShrRes_or_held_set_var_nl {Ω : LLBCSharp.State}
    {x : LLBCSharp.Var} {v_root w : LLBCSharp.Val}
    {fracsEnv : LLBCSharp.Ident → FracMap} {f_w f_held f_held' : FracMap} {ℓ : LLBCSharp.Loan}
    (hroot : Ω (.var x) = some v_root)
    (hf_eq : FracMap.add f_held' f_w = FracMap.add f_held (fracsEnv (.var x)))
    (hiff_old : ∀ ℓ', (fracsEnv (.var x) ℓ').isSome = v_root.containsBorrowShrRes ℓ')
    (hiff_new : ∀ ℓ', (f_w ℓ').isSome = w.containsBorrowShrRes ℓ')
    (hor : Ω.containsBorrowShrRes ℓ ∨ (f_held ℓ).isSome = Bool.true) :
    (Ω.set (.var x) w).containsBorrowShrRes ℓ ∨ (f_held' ℓ).isSome = Bool.true := by
  have from_sum : (FracMap.add f_held (fracsEnv (.var x)) ℓ).isSome = Bool.true →
      (Ω.set (.var x) w).containsBorrowShrRes ℓ ∨ (f_held' ℓ).isSome = Bool.true := by
    intro hs; rw [← hf_eq, FracMap.isSome_add, Bool.or_eq_true] at hs
    rcases hs with hh' | hw
    · exact Or.inr hh'
    · refine Or.inl (Or.inl ⟨.var x, w, ?_, (hiff_new ℓ).symm.trans hw⟩)
      change (Ω.set (.var x) w).get? (.var x) = some w; simp [LLBCSharp.State.set_apply]
  rcases hor with (⟨id', u', hu', hc'⟩ | habs) | hheld
  · by_cases heq : id' = .var x
    · subst heq; rw [hroot] at hu'; cases hu'
      exact from_sum (by rw [FracMap.isSome_add, hiff_old ℓ, hc', Bool.or_true])
    · refine Or.inl (Or.inl ⟨id', u', ?_, hc'⟩)
      change (Ω.set (.var x) w).get? id' = some u'
      simpa [LLBCSharp.State.set_apply, beq_false_of_ne heq] using hu'
  · exact Or.inl (Or.inr habs)
  · exact from_sum (by rw [FracMap.isSome_add, hheld, Bool.true_or])

theorem OwnIntermNested.focus_var_update_preserve_shr_wand
    {γt : LLBC.ThreadId} {M : CoPset} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_held qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {symBs_held : List LLBCSharp.SymId}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : SemEnv Eff} {x : LLBCSharp.Var} {v_root : LLBCSharp.Val}
    (hroot : Ω (.var x) = some v_root) :
    OwnIntermNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool f_held qTargets ls_pool symBs_held L_ext S_ext Ω ρ ⊢
      OwnIdEntry γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv (.var x) v_root ∗
      symRawShrBagOf γt S_sym (valAllSymBs v_root) ∗
      (∀ w f_w f_held' symBs_res,
        ⌜(∀ ℓ, w.containsLoanShr ℓ = v_root.containsLoanShr ℓ) ∧
          (∀ ℓ, w.findSharedLoan? ℓ = v_root.findSharedLoan? ℓ) ∧
          (∀ ℓ, w.containsLoanMut ℓ = Bool.true → v_root.containsLoanMut ℓ = Bool.true) ∧
          FracMap.add f_held' f_w = FracMap.add f_held (fracsEnv (.var x)) ∧
          (valAllSymBs v_root).Perm (valAllSymBs w ++ symBs_res)⌝ -∗
        OwnIdEntry γt L S S_sym ρ.vars uMap bMap
          (fun id' => if id' == .var x then f_w else fracsEnv id') loanFracsEnv (.var x) w -∗
        symRawShrBagOf γt S_sym (valAllSymBs w) -∗
        OwnIntermNested γt M L S S_sym uMap bMap ctx
          (fun id' => if id' == .var x then f_w else fracsEnv id') loanFracsEnv
          fracsAbsReq fracsAbsOut f_pool f_held' qTargets ls_pool (symBs_held ++ symBs_res)
          L_ext S_ext (Ω.set (.var x) w) ρ) := by
  unfold OwnIntermNested
  iintro ⟨%edges, ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hres, %he, %ha,
      %hqt, %hS, %hval, %hagree, %hLext, %hSext, %hdag⟩, %hedge⟩,
    Henv, Habs, Hpool, Hsb⟩
  icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hroot).1 $$ Henv with ⟨Hx, Hrest⟩
  icases OwnIdEntry.frac_isSome_iff_keep $$ Hx with ⟨Hx, %hiff_old⟩
  have hsb_split : (stateValSymBs Ω).Perm
      (valAllSymBs v_root ++ (stateEnvSymBs (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env (.var x)) ++
        Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs))) := by
    dsimp only [stateValSymBs]; rw [← List.append_assoc]
    exact List.Perm.append_right _ (stateEnvSymBs_delete hroot)
  icases (symRawShrBagOf_perm hsb_split |>.trans (symRawShrBagOf_append _ _)).mp $$ Hsb with ⟨Hsb_v, Hsb_rem⟩
  isplitl [Hx]; · iexact Hx
  isplitl [Hsb_v]; · iexact Hsb_v
  iintro %w %f_w %f_held' %symBs_res ⟨%hshr_eq, %hfind_eq, %hmut_imp, %hf_eq, %hperm_sb⟩ Hx' Hsb_w
  icases OwnIdEntry.frac_isSome_iff_keep $$ Hx' with ⟨Hx', %hiff_new⟩
  have hiff_w : ∀ ℓ', (f_w ℓ').isSome = w.containsBorrowShrRes ℓ' := fun ℓ' => by simpa using hiff_new ℓ'
  have hf_total_eq := fracMap_set_var_conserve_tail_nl (w := w) (f_pool := f_pool)
    (foldAbsFrac Ω.abs fracsAbsOut) hroot hf_eq
  have hfl_env_eq : foldEnvFrac (Ω.set (.var x) w).env loanFracsEnv = foldEnvFrac Ω.env loanFracsEnv := by
    dsimp only [LLBCSharp.State.set]
    have hfe := foldEnvFrac_set_of_some loanFracsEnv (loanFracsEnv (.var x)) hroot (w := w)
    rw [show (fun id' => if (id' == LLBCSharp.Ident.var x) = Bool.true then loanFracsEnv (.var x) else loanFracsEnv id') =
        loanFracsEnv from funext fun id' => by by_cases h : id' = .var x <;> simp [h]] at hfe
    exact hfe.trans (foldEnvFrac_delete loanFracsEnv hroot).symm
  have hcontains_eq : ∀ ℓ,
      (∃ id' u', (Ω.set (.var x) w) id' = some u' ∧ u'.containsLoanShr ℓ = true) ↔
      (∃ id' u', Ω id' = some u' ∧ u'.containsLoanShr ℓ = true) := by
    intro ℓ; constructor
    · rintro ⟨id', u', hu', hc'⟩
      change (Ω.set (.var x) w).get? id' = some u' at hu'; rw [LLBCSharp.State.set_apply] at hu'
      by_cases heq : id' = .var x
      · subst heq; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hu'
        subst hu'; exact ⟨.var x, v_root, hroot, (hshr_eq ℓ).symm.trans hc'⟩
      · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hu'; exact ⟨id', u', hu', hc'⟩
    · rintro ⟨id', u', hu', hc'⟩
      by_cases heq : id' = .var x
      · subst heq; rw [hroot] at hu'; cases hu'
        exact ⟨.var x, w, by change (Ω.set (.var x) w).get? (.var x) = some w; simp [LLBCSharp.State.set_apply], (hshr_eq ℓ).trans hc'⟩
      · exact ⟨id', u', by change (Ω.set (.var x) w).get? id' = some u'; simpa [LLBCSharp.State.set_apply, beq_false_of_ne heq] using hu', hc'⟩
  have hlshr_iff : ∀ ℓ, (Ω.set (.var x) w).containsLoanShr ℓ ↔ Ω.containsLoanShr ℓ :=
    fun ℓ => or_congr_left (hcontains_eq ℓ)
  have hlmut_imp : ∀ ℓ, (Ω.set (.var x) w).containsLoanMut ℓ → Ω.containsLoanMut ℓ := by
    rintro ℓ (⟨id', u', hu', hc'⟩ | habs)
    · change (Ω.set (.var x) w).get? id' = some u' at hu'; rw [LLBCSharp.State.set_apply] at hu'
      by_cases heq : id' = .var x
      · subst heq; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hu'; subst hu'
        exact Or.inl ⟨.var x, v_root, hroot, hmut_imp ℓ hc'⟩
      · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hu'; exact Or.inl ⟨id', u', hu', hc'⟩
    · exact Or.inr habs
  have hfind : ∀ ℓ, (Ω.set (.var x) w).findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ :=
    fun ℓ => State.findSharedLoanVal?_set_of_some hroot hfind_eq ℓ
  have hperm_all : (stateValSymBs Ω ++ symBs_held).Perm
      (stateValSymBs (Ω.set (.var x) w) ++ (symBs_held ++ symBs_res)) := by
    refine stateValSymBs_set_perm hroot ?_
    refine (List.Perm.append_right symBs_held hperm_sb).trans ?_
    simpa only [List.append_assoc] using List.Perm.append_left (valAllSymBs w) List.perm_append_comm
  have hsb_nd' : (stateValSymBs (Ω.set (.var x) w) ++ (symBs_held ++ symBs_res)).Nodup :=
    hperm_all.nodup_iff.mp hsb_nd
  have hsb_some' : ∀ σ ∈ stateValSymBs (Ω.set (.var x) w) ++ (symBs_held ++ symBs_res),
      (S_sym σ).isSome = Bool.true :=
    fun σ hm => hsb_some σ (hperm_all.symm.subset hm)
  have hsb_split_w : (stateValSymBs (Ω.set (.var x) w)).Perm
      (valAllSymBs w ++ (stateEnvSymBs (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env (.var x)) ++
        Ω.abs.flatMap (fun A => A.vals.flatMap valAllSymBs))) := by
    dsimp only [LLBCSharp.State.set, stateValSymBs]; rw [← List.append_assoc]
    exact List.Perm.append_right _ stateEnvSymBs_insert_delete
  iexists edges; isplitl []
  · ipureintro
    refine ⟨⟨hnd, hsb_nd', hsb_some', hproj_some, hls, hcov, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hSext,
      by simpa [LLBCSharp.State.set] using hdag⟩, hedge⟩
    · intro ℓ hc; exact hres ℓ ((hlshr_iff ℓ).mp hc)
    · intro ℓ hℓ; rw [show (Ω.set (.var x) w).abs = Ω.abs from rfl, hf_total_eq, hfl_env_eq]
      exact he ℓ ((hcontains_eq ℓ).mp hℓ)
    · intro ℓ A hA hc; rw [show (Ω.set (.var x) w).abs = Ω.abs from rfl, hf_total_eq]; exact ha ℓ A hA hc
    · intro ℓ q hq; obtain ⟨hbor, hnot, hfq⟩ := hqt ℓ q hq
      exact ⟨containsBorrowShrRes_or_held_set_var_nl hroot hf_eq hiff_old hiff_w hbor,
        fun hc => hnot ((hlshr_iff ℓ).mp hc), by rw [show (Ω.set (.var x) w).abs = Ω.abs from rfl, hf_total_eq]; exact hfq⟩
    · intro ℓ hsome; rw [show (Ω.set (.var x) w).abs = Ω.abs from rfl, hf_total_eq] at hsome; exact hS ℓ hsome
    · intro ℓ v_shr hf_s; rw [hfind ℓ] at hf_s; exact hval ℓ v_shr hf_s
    · exact ShrCtxLocalEvalAgree.congr_state hagree (fun ℓ _ _ => hfind ℓ) (fun ℓ _ => hfind ℓ)
    · intro ℓ ℓ_pl hLe; obtain ⟨hns, hnm, hLeq⟩ := hLext ℓ ℓ_pl hLe
      exact ⟨fun hc => hns ((hlshr_iff ℓ).mp hc), fun hc => hnm (hlmut_imp ℓ hc), hLeq⟩
  · dsimp only [LLBCSharp.State.set]
    isplitr [Habs Hpool Hsb_w Hsb_rem]
    · iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF)).mpr
      isplitl [Hx']; · iexact Hx'
      · have hmono :
            ([∗map] id' ↦ u' ∈ (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env (.var x)),
              OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id' u') ⊢
            ([∗map] id' ↦ u' ∈ (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env (.var x)),
              OwnIdEntry γt L S S_sym ρ.vars uMap bMap
                (fun id'' => if id'' == .var x then f_w else fracsEnv id'') loanFracsEnv id' u') := by
          refine BI.BigSepM.bigSepM_mono fun {id' u'} hdel => ?_
          rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hdel
          split at hdel
          · cases hdel
          · rename_i hne; exact OwnIdEntry.congr_frac (γt := γt) (by simp [Ne.symm hne]) rfl
        iapply hmono $$ Hrest
    · isplitl [Habs]; · iexact Habs
      isplitl [Hpool]; · iexact Hpool
      · dsimp only [LLBCSharp.State.set] at hsb_split_w
        iapply (symRawShrBagOf_perm hsb_split_w).mpr
        iapply (symRawShrBagOf_append _ _).mpr; iframe Hsb_w Hsb_rem

theorem OwnIntermNested.focus_var_and_pool
    {γt : LLBC.ThreadId} {M : CoPset} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_held qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {symBs_held : List LLBCSharp.SymId}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : SemEnv Eff} {x : LLBCSharp.Var} {v_root : LLBCSharp.Val}
    (hroot : Ω (.var x) = some v_root) :
    OwnIntermNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool f_held qTargets ls_pool symBs_held L_ext S_ext Ω ρ ⊢
      ⌜ls_pool.Nodup ∧
        (∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
        (∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_pool ℓ)) ∧
        (∀ ℓ v_shr, Ω.findSharedLoanVal? ℓ = some v_shr →
          ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ ValMatchesLLBCShr L S ρ.vars v_shr u_pl hv_s S_sym)⌝ ∗
      OwnIdEntry γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv (.var x) v_root ∗
      shrTokBag γt L S f_pool ls_pool ∗
      (∀ f_x' f_pool' f_res,
        ⌜(∀ ℓ, (f_pool' ℓ).isSome = (f_pool ℓ).isSome) ∧
          (∀ ℓ, optFracIsPos (f_pool ℓ) → optFracIsPos (f_pool' ℓ)) ∧
          FracMap.add (FracMap.add f_held f_res) (FracMap.add f_pool' f_x') =
            FracMap.add f_held (FracMap.add f_pool (fracsEnv (.var x)))⌝ -∗
        OwnIdEntry γt L S S_sym ρ.vars uMap bMap
          (fun id' => if id' == .var x then f_x' else fracsEnv id') loanFracsEnv (.var x) v_root -∗
        shrTokBag γt L S f_pool' ls_pool -∗
        OwnIntermNested γt M L S S_sym uMap bMap ctx
          (fun id' => if id' == .var x then f_x' else fracsEnv id') loanFracsEnv
          fracsAbsReq fracsAbsOut f_pool' (FracMap.add f_held f_res) qTargets ls_pool symBs_held
          L_ext S_ext Ω ρ) := by
  unfold OwnIntermNested
  iintro ⟨%edges, ⟨⟨%hnd, %hsb_nd, %hsb_dom, %hproj_dom, %hls, %hcov, %hres, %hshr_e, %hshr_a,
      %hqt, %hS, %hval, %hagree, %hLext, %hSext, %hdag⟩, %hedge⟩,
    Henv, Habs, Hpool, Hsb⟩
  icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hroot).1 $$ Henv with ⟨Hx, Hrest⟩
  isplitl []
  · ipureintro; exact ⟨hls, hcov, hres, fun ℓ v_shr hf =>
      let ⟨u_pl, hv_s, hSℓ, _, hm⟩ := hval ℓ v_shr hf; ⟨u_pl, hv_s, hSℓ, hm⟩⟩
  isplitl [Hx]; · iexact Hx
  isplitl [Hpool]; · iexact Hpool
  iintro %f_x' %f_pool' %f_res ⟨%hsome_p, %hpos_p, %hsum⟩ Hx' Hpool'
  let fracs' : LLBCSharp.Ident → FracMap := fun id' => if id' == .var x then f_x' else fracsEnv id'
  have hdel_eq : foldEnvFrac (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env (.var x)) fracs' =
      foldEnvFrac (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env (.var x)) fracsEnv := by
    refine foldEnvFrac_congr fun id' _ hdel => ?_
    rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hdel
    split at hdel
    · cases hdel
    · rename_i hne; simp [fracs', Ne.symm hne]
  have hhp_env : FracMap.add (FracMap.add f_held f_res) (FracMap.add f_pool' (foldEnvFrac Ω.env fracs')) =
      FracMap.add f_held (FracMap.add f_pool (foldEnvFrac Ω.env fracsEnv)) := by
    rw [foldEnvFrac_delete fracs' hroot, foldEnvFrac_delete fracsEnv hroot, hdel_eq]
    have hx_eq : fracs' (.var x) = f_x' := by simp [fracs']
    rw [hx_eq, ← FracMap.add_assoc f_pool', ← FracMap.add_assoc (f_held.add f_res), hsum,
      FracMap.add_assoc f_held, FracMap.add_assoc f_pool]
  have htot_eq : FracMap.add (FracMap.add f_held f_res) (FracMap.add f_pool'
      (FracMap.add (foldEnvFrac Ω.env fracs') (foldAbsFrac Ω.abs fracsAbsOut))) =
      FracMap.add f_held (FracMap.add f_pool
        (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut))) := by
    rw [← FracMap.add_assoc f_pool', ← FracMap.add_assoc (f_held.add f_res), hhp_env,
      FracMap.add_assoc f_held, FracMap.add_assoc f_pool]
  iexists edges; isplitl []
  · ipureintro
    refine ⟨⟨hnd, hsb_nd, hsb_dom, hproj_dom, hls,
      fun ℓ hs => hcov ℓ ((hsome_p ℓ).symm ▸ hs),
      fun ℓ hc => hpos_p ℓ (hres ℓ hc),
      fun ℓ hc => by rw [htot_eq]; exact hshr_e ℓ hc,
      fun ℓ A hA hc => by rw [htot_eq]; exact hshr_a ℓ A hA hc,
      fun ℓ q hq => ?_,
      fun ℓ hs => by rw [htot_eq] at hs; exact hS ℓ hs,
      hval, hagree, hLext, hSext, hdag⟩, hedge⟩
    obtain ⟨hbor_or, hno_l, htot_q⟩ := hqt ℓ q hq
    refine ⟨hbor_or.imp_right fun hs => ?_, hno_l, by rw [htot_eq]; exact htot_q⟩
    obtain ⟨q₀, hq₀⟩ := Option.isSome_iff_exists.mp hs
    cases hfr : f_res ℓ <;> simp [FracMap.add, hq₀, hfr, optQpAdd]
  isplitr [Habs Hpool' Hsb]
  · have h_env_ins : Iris.Std.PartialMap.insert (M := LLBCSharp.StateF) Ω.env (.var x) v_root = Ω.env :=
      congrArg LLBCSharp.State.env (state_set_eq_self hroot)
    have hins := (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF)
      (Φ := OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracs' loanFracsEnv)
      (m := Ω.env) (i := .var x) (x := v_root)).mpr
    rw [h_env_ins] at hins
    iapply hins; isplitl [Hx']; · iexact Hx'
    · have hmono :
          ([∗map] id' ↦ u' ∈ (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env (.var x)),
            OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id' u') ⊢
          ([∗map] id' ↦ u' ∈ (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env (.var x)),
            OwnIdEntry γt L S S_sym ρ.vars uMap bMap fracs' loanFracsEnv id' u') := by
        refine BI.BigSepM.bigSepM_mono fun {id' u'} hdel => ?_
        rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hdel
        split at hdel
        · cases hdel
        · rename_i hne; exact OwnIdEntry.congr_frac (γt := γt) (by simp [fracs', Ne.symm hne])
      iapply hmono $$ Hrest
  · iframe Habs Hpool' Hsb

end OwnIntermNestedCore

section EvalOpArgsNested

open LeanDev.LLBC.Iris

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

private theorem lookup_step_loanShr_appendM_nl {Ω : LLBCSharp.State} {h_loan : LLBCSharp.Hole}
    {ℓ : LLBCSharp.Loan} {w : LLBCSharp.Val} {vh : LLBCSharp.ValHole}
    (hl : Ω.lookup h_loan = some (.loanShr ℓ w)) :
    Ω.lookup ((h_loan.step .loanShr).append vh) = w.lookup vh :=
  LLBCSharp.State.lookup_append (by simp only [LLBCSharp.State.lookup, hl]) vh

private theorem fracMap_isSome_half_nl (f : FracMap) (ℓ : LLBCSharp.Loan) :
    (f.half ℓ).isSome = (f ℓ).isSome := by
  dsimp only [FracMap.half]; cases f ℓ <;> rfl

private theorem ownValLoanFrac_valMatchesLLBC_peek_nl {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ρ : DataEnv} {fb fl : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal} :
    OwnValLoanFrac (GF := GF) γt L S ρ fb fl v v_llbc hv S_sym ⊢
      OwnValLoanFrac γt L S ρ fb fl v v_llbc hv S_sym ∗ ⌜ValMatchesLLBCOwn L S ρ v v_llbc.stripShrLoans hv S_sym⌝ := by
  iintro H; ihave %hm' := OwnValLoanFrac.valMatchesLLBC $$ H
  iframe H; ipureintro; exact hm'

private theorem valMatchesLLBCAt_copyVal_data_unique_nl {m : LLBCSharp.SymMode} {Ω : LLBCSharp.State}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {u v_copy : LLBCSharp.Val} (hcopy : LLBCSharp.CopyVal m Ω u v_copy) :
    ∀ {inShr₁ inShr₂ : Bool} {u₁ u₂ : LLBC.Val} {hu₁ hu₂ : DataVal},
      (if inShr₁ then ValMatchesLLBCShr L S ρ u u₁ hu₁ S_sym else ValMatchesLLBCOwn L S ρ u u₁ hu₁ S_sym) →
      (if inShr₂ then ValMatchesLLBCShr L S ρ u u₂ hu₂ S_sym else ValMatchesLLBCOwn L S ρ u u₂ hu₂ S_sym) →
      hu₁ = hu₂ := by
  induction hcopy with
  | scalar _ =>
    intro inShr₁ inShr₂ u₁ u₂ hu₁ hu₂ hm₁ hm₂
    cases inShr₁ <;> cases inShr₂ <;> exact hm₁.2.trans hm₂.2.symm
  | rawPtr _ _ _ =>
    intro inShr₁ inShr₂ u₁ u₂ hu₁ hu₂ hm₁ hm₂
    cases inShr₁ <;> cases inShr₂ <;> exact hm₁.2.trans hm₂.2.symm
  | @sym σ _ _ _ _ _ =>
    intro inShr₁ inShr₂ u₁ u₂ hu₁ hu₂ hm₁ hm₂
    have h₁ : ρ.lookup? (.sym σ) = some hu₁ := by cases inShr₁ <;> exact hm₁.1
    have h₂ : ρ.lookup? (.sym σ) = some hu₂ := by cases inShr₂ <;> exact hm₂.1
    have h := h₁.symm.trans h₂; cases h; rfl
  | sharedBorrow _ _ =>
    intro inShr₁ inShr₂ u₁ u₂ hu₁ hu₂ hm₁ hm₂
    obtain ⟨_, _, hS₁⟩ : ∃ u_s, u₁ = .borrowShr _ ∧ S _ = some (u_s, hu₁) := by
      cases inShr₁ <;> exact hm₁
    obtain ⟨_, _, hS₂⟩ : ∃ u_s, u₂ = .borrowShr _ ∧ S _ = some (u_s, hu₂) := by
      cases inShr₂ <;> exact hm₂
    rw [hS₁] at hS₂; cases hS₂; rfl
  | @sharedLoan _ w _ _ ih =>
    intro inShr₁ inShr₂ u₁ u₂ hu₁ hu₂ hm₁ hm₂
    have hm₁' : ValMatchesLLBCShr L S ρ w u₁ hu₁ S_sym := by cases inShr₁ <;> exact hm₁.2
    have hm₂' : ValMatchesLLBCShr L S ρ w u₂ hu₂ S_sym := by cases inShr₂ <;> exact hm₂.2
    exact ih (inShr₁ := Bool.true) (inShr₂ := Bool.true) hm₁' hm₂'
  | sumLeft _ ih =>
    intro inShr₁ inShr₂ u₁ u₂ hu₁ hu₂ hm₁ hm₂
    cases inShr₁ <;> cases inShr₂
    · rcases hm₁ with ⟨_, _, _, _, _, rfl, h₁⟩; rcases hm₂ with ⟨_, _, _, _, _, rfl, h₂⟩; rw [ih (inShr₁ := false) (inShr₂ := false) h₁ h₂]
    · rcases hm₁ with ⟨_, _, _, _, _, rfl, h₁⟩; rcases hm₂ with ⟨_, _, _, _, _, rfl, h₂⟩; rw [ih (inShr₁ := false) (inShr₂ := true) h₁ h₂]
    · rcases hm₁ with ⟨_, _, _, _, _, rfl, h₁⟩; rcases hm₂ with ⟨_, _, _, _, _, rfl, h₂⟩; rw [ih (inShr₁ := true) (inShr₂ := false) h₁ h₂]
    · rcases hm₁ with ⟨_, _, _, _, _, rfl, h₁⟩; rcases hm₂ with ⟨_, _, _, _, _, rfl, h₂⟩; rw [ih (inShr₁ := true) (inShr₂ := true) h₁ h₂]
  | sumRight _ ih =>
    intro inShr₁ inShr₂ u₁ u₂ hu₁ hu₂ hm₁ hm₂
    cases inShr₁ <;> cases inShr₂
    · rcases hm₁ with ⟨_, _, _, _, _, rfl, h₁⟩; rcases hm₂ with ⟨_, _, _, _, _, rfl, h₂⟩; rw [ih (inShr₁ := false) (inShr₂ := false) h₁ h₂]
    · rcases hm₁ with ⟨_, _, _, _, _, rfl, h₁⟩; rcases hm₂ with ⟨_, _, _, _, _, rfl, h₂⟩; rw [ih (inShr₁ := false) (inShr₂ := true) h₁ h₂]
    · rcases hm₁ with ⟨_, _, _, _, _, rfl, h₁⟩; rcases hm₂ with ⟨_, _, _, _, _, rfl, h₂⟩; rw [ih (inShr₁ := true) (inShr₂ := false) h₁ h₂]
    · rcases hm₁ with ⟨_, _, _, _, _, rfl, h₁⟩; rcases hm₂ with ⟨_, _, _, _, _, rfl, h₂⟩; rw [ih (inShr₁ := true) (inShr₂ := true) h₁ h₂]
  | pair _ _ _ ih₀ ih₁ =>
    intro inShr₁ inShr₂ u₁ u₂ hu₁ hu₂ hm₁ hm₂
    cases inShr₁ <;> cases inShr₂
    · rcases hm₁ with ⟨_, _, _, _, _, rfl, h₁₀, h₁₁⟩; rcases hm₂ with ⟨_, _, _, _, _, rfl, h₂₀, h₂₁⟩
      rw [ih₀ (inShr₁ := false) (inShr₂ := false) h₁₀ h₂₀, ih₁ (inShr₁ := false) (inShr₂ := false) h₁₁ h₂₁]
    · rcases hm₁ with ⟨_, _, _, _, _, rfl, h₁₀, h₁₁⟩; rcases hm₂ with ⟨_, _, _, _, _, rfl, h₂₀, h₂₁⟩
      rw [ih₀ (inShr₁ := false) (inShr₂ := true) h₁₀ h₂₀, ih₁ (inShr₁ := false) (inShr₂ := true) h₁₁ h₂₁]
    · rcases hm₁ with ⟨_, _, _, _, _, rfl, h₁₀, h₁₁⟩; rcases hm₂ with ⟨_, _, _, _, _, rfl, h₂₀, h₂₁⟩
      rw [ih₀ (inShr₁ := true) (inShr₂ := false) h₁₀ h₂₀, ih₁ (inShr₁ := true) (inShr₂ := false) h₁₁ h₂₁]
    · rcases hm₁ with ⟨_, _, _, _, _, rfl, h₁₀, h₁₁⟩; rcases hm₂ with ⟨_, _, _, _, _, rfl, h₂₀, h₂₁⟩
      rw [ih₀ (inShr₁ := true) (inShr₂ := true) h₁₀ h₂₀, ih₁ (inShr₁ := true) (inShr₂ := true) h₁₁ h₂₁]

private theorem val_countLoanShr_pos_of_containsLoanShr_nl {ℓ : LLBCSharp.Loan}
    {v : LLBCSharp.Val} (h : v.containsLoanShr ℓ = Bool.true) :
    1 ≤ v.countLoanShr ℓ := by
  induction v with
  | loanShr ℓ' w ih =>
    simp only [LLBCSharp.Val.containsLoanShr, LLBCSharp.Val.countLoanShr, Bool.or_eq_true] at h ⊢
    rcases h with heq | hw
    · simp [heq]
    · have := ih hw; split <;> omega
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Val.containsLoanShr, LLBCSharp.Val.countLoanShr, Bool.or_eq_true] at h ⊢
    rcases h with h₀ | h₁
    · have := ih₀ h₀; omega
    · have := ih₁ h₁; omega
  | left w _ ih | right w _ ih | borrowMut _ w ih =>
    exact ih (by simpa [LLBCSharp.Val.containsLoanShr] using h)
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    simp [LLBCSharp.Val.containsLoanShr] at h

private def OwnExactMatchesLLBC_nl (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (ρ : DataEnv) :
    LLBCSharp.Val → LLBC.Val → DataVal → SymCtx → Prop
  | .lit l, u_llbc, hv, _ => u_llbc = .lit (toLLBCLit l) ∧ hv = .lit (toLLBCLit l)
  | .rawPtr bi off _, u_llbc, hv, _ => u_llbc = .rawPtr bi off ∧ hv = .rawPtr bi off
  | .pair v₀ v₁, u_llbc, hv, S_sym =>
      ∃ u₀ u₁ hv₀ hv₁, u_llbc = .pair u₀ u₁ ∧ hv = .pair hv₀ hv₁ ∧
        OwnExactMatchesLLBC_nl L S ρ v₀ u₀ hv₀ S_sym ∧ OwnExactMatchesLLBC_nl L S ρ v₁ u₁ hv₁ S_sym
  | .left v τ₁, u_llbc, hv, S_sym =>
      ∃ u₀ τ₁_l hv₀, u_llbc = .left u₀ τ₁_l ∧ τ₁_l.sizeof = τ₁.sizeof ∧ hv = .inl hv₀ ∧
        OwnExactMatchesLLBC_nl L S ρ v u₀ hv₀ S_sym
  | .right v τ₀, u_llbc, hv, S_sym =>
      ∃ u₀ τ₀_l hv₀, u_llbc = .right u₀ τ₀_l ∧ τ₀_l.sizeof = τ₀.sizeof ∧ hv = .inr hv₀ ∧
        OwnExactMatchesLLBC_nl L S ρ v u₀ hv₀ S_sym
  | .bot τ, u_llbc, _, _ => ∃ τ_l, u_llbc = .bot τ_l ∧ τ_l.sizeof = τ.sizeof
  | .loanMut ℓ τ, u_llbc, _, _ => ∃ τ_l, u_llbc = .loanMut (L ℓ) τ_l ∧ τ_l.sizeof = τ.sizeof
  | .borrowMut ℓ v, u_llbc, hv, S_sym =>
      ∃ u_in, u_llbc = .borrowMut (L ℓ) u_in ∧ OwnExactMatchesLLBC_nl L S ρ v u_in hv S_sym
  | .loanShr ℓ v, u_llbc, hv, S_sym =>
      ∃ v_in, u_llbc = .loanShr (L ℓ) v_in ∧ v_in.isLLBC = Bool.true ∧
        S ℓ = some (v_in.stripShrLoans, hv) ∧
        ValMatchesLLBCShr L S ρ v v_in.stripShrLoans hv S_sym
  | .borrowShr ℓ _, u_llbc, hv, _ => ∃ u_s, u_llbc = .borrowShr (L ℓ) ∧ S ℓ = some (u_s, hv)
  | .borrowRes ℓ _, u_llbc, hv, _ => ∃ u_s, u_llbc = .borrowRes (L ℓ) ∧ S ℓ = some (u_s, hv)
  | .sym σ τ, u_llbc, hv, _ => ρ.lookup? (.sym σ) = some hv ∧ OwnPlainValTy τ u_llbc hv ∧ u_llbc.sizeof = τ.sizeof
  | .symB σ τ, u_llbc, hv, S_sym =>
      ∃ shrOrig, ρ.lookup? (.sym σ) = some hv ∧ S_sym σ = some (.owned u_llbc shrOrig) ∧
        SymTyMatchesOwn τ u_llbc hv ∧ SymShrTokMatch shrOrig (symShrLeaves τ u_llbc hv) ∧
        u_llbc.sizeof = τ.sizeof
  | .ignored τ, u_llbc, _, _ =>
      u_llbc.isLLBC = Bool.true ∧ u_llbc.hasOuterLoan = Bool.false ∧
        u_llbc.hasNoLoanShr = Bool.true ∧ u_llbc.sizeof = τ.sizeof

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem OwnValLoanFrac.ownExactMatchesLLBC_nl {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv} :
    ∀ {fb fl : FracMap} {v : LLBCSharp.Val} {u_llbc : LLBC.Val} {hv : DataVal},
      OwnValLoanFrac (GF := GF) γt L S ρ fb fl v u_llbc hv S_sym ⊢ ⌜OwnExactMatchesLLBC_nl L S ρ v u_llbc hv S_sym⌝
  | _, _, .lit _, _, _ | _, _, .rawPtr _ _ _, _, _ => by
    dsimp only [OwnValLoanFrac, OwnExactMatchesLLBC_nl]; iintro %hp; ipureintro; exact ⟨hp.1, hp.2.1⟩
  | _, _, .bot _, _, _ | _, _, .loanMut _ _, _, _ => by
    dsimp only [OwnValLoanFrac, OwnExactMatchesLLBC_nl]; iintro ⟨%τ_l, %hp⟩; ipureintro; exact ⟨τ_l, hp.1, hp.2.1⟩
  | _, _, .borrowShr _ _, _, _ | _, _, .borrowRes _ _, _, _ => by
    dsimp only [OwnValLoanFrac, OwnExactMatchesLLBC_nl]; iintro ⟨%_, %_, %u_s, %_, %hp, _⟩
    ipureintro; exact ⟨u_s, hp.1, hp.2.2.1 ▸ hp.2.1⟩
  | _, _, .sym _ _, _, _ => by
    dsimp only [OwnValLoanFrac, OwnExactMatchesLLBC_nl]; iintro %hp; ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
  | _, _, .symB _ _, _, _ => by
    dsimp only [OwnValLoanFrac, OwnExactMatchesLLBC_nl]; iintro ⟨%shrOrig, %hp⟩; ipureintro
    exact ⟨shrOrig, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1⟩
  | _, _, .ignored _, _, _ => by
    dsimp only [OwnValLoanFrac, OwnExactMatchesLLBC_nl]; iintro %hp; ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
  | _, _, .borrowMut _ _, _, _ => by
    dsimp only [OwnValLoanFrac, OwnExactMatchesLLBC_nl]; iintro ⟨%u_in, %heq, Hin⟩
    icases OwnValLoanFrac.ownExactMatchesLLBC_nl $$ Hin with %hm; ipureintro; exact ⟨u_in, heq, hm⟩
  | _, _, .left _ _, _, _ | _, _, .right _ _, _, _ => by
    dsimp only [OwnValLoanFrac, OwnExactMatchesLLBC_nl]; iintro ⟨%u₀, %τ_l, %hv₀, %hp, Hsub⟩
    icases OwnValLoanFrac.ownExactMatchesLLBC_nl $$ Hsub with %hm
    ipureintro; exact ⟨u₀, τ_l, hv₀, hp.1, hp.2.1, hp.2.2, hm⟩
  | _, _, .pair _ _, _, _ => by
    dsimp only [OwnValLoanFrac, OwnExactMatchesLLBC_nl]; iintro ⟨%u₀, %u₁, %h₀, %h₁, %_, %_, %_, %_, %hp, H₀, H₁⟩
    icases OwnValLoanFrac.ownExactMatchesLLBC_nl $$ H₀ with %hm₀
    icases OwnValLoanFrac.ownExactMatchesLLBC_nl $$ H₁ with %hm₁
    ipureintro; exact ⟨u₀, u₁, h₀, h₁, hp.1, hp.2.1, hm₀, hm₁⟩
  | _, _, .loanShr _ _, _, _ => by
    dsimp only [OwnValLoanFrac, OwnExactMatchesLLBC_nl]; iintro ⟨%_, %_, %_, %v_in, %_, %hp, _, Hpay⟩
    icases OwnShrPayload.isLLBC $$ Hpay with %his
    icases OwnShrPayload.valMatchesLLBC $$ Hpay with %hm
    ipureintro; exact ⟨v_in, hp.2.1, his, hp.2.2.1, hm⟩

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem ownValCells_copyShr_acc_nl {γt : LLBC.ThreadId} {m : LLBCSharp.SymMode} {Ω : LLBCSharp.State}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {u v_copy : LLBCSharp.Val} {u_llbc v_copy_llbc : LLBC.Val} {hu : DataVal}
    {f_pool : FracMap} {ls_pool : List LLBCSharp.Loan}
    (hcopy : LLBCSharp.CopyVal m Ω u v_copy)
    (hm : OwnExactMatchesLLBC_nl L S ρ u u_llbc hu S_sym)
    (hcopy_llbc : LLBC.CopyVal u_llbc v_copy_llbc)
    (hcnt : ∀ ℓ, u.countLoanShr ℓ ≤ 1)
    (hls : ls_pool.Nodup)
    (hcov : ∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool)
    (hres : ∀ ℓ, u.containsLoanShr ℓ = Bool.true → optFracIsPos (f_pool ℓ)) :
    ∀ {a : PL.Addr},
      ⊢@{IProp GF} LLBC.Iris.ownValCells γt a u_llbc -∗
        shrTokBag γt L S f_pool ls_pool -∗
        ∃ dcs : List (Iris.DFrac × PL.Cell),
          ⌜dcs.length = u_llbc.sizeof ∧ dcs ≠ []⌝ ∗
          LLBC.Iris.HasValConcretizes v_copy_llbc (dcs.map Prod.snd) ∗
          PL.Iris.pointsToSliceHet a dcs ∗
          (PL.Iris.pointsToSliceHet a dcs -∗
            LLBC.Iris.ownValCells γt a u_llbc ∗ shrTokBag γt L S f_pool ls_pool) := by
  induction hcopy generalizing u_llbc v_copy_llbc hu f_pool with
  | scalar l =>
    intro a; rcases hm with ⟨rfl, _⟩
    iintro Hu Hpool
    icases LLBC.Iris.ownValCells_copy_acc hcopy_llbc rfl $$ Hu with ⟨⟨%vs, %hlen, #Hvc, Hsl, Hclose⟩, _⟩
    have hlen_dcs : (vs.map (Iris.DFrac.own 1, ·)).length = (LLBC.Val.lit (toLLBCLit l)).sizeof := by
      simp only [List.length_map, hlen]
    have hne_dcs : vs.map (Iris.DFrac.own 1, ·) ≠ [] := by
      intro hnil; rw [hnil, List.length_nil] at hlen_dcs; simp [LLBC.Val.sizeof] at hlen_dcs
    iexists vs.map (Iris.DFrac.own 1, ·)
    isplitl []; · ipureintro; exact ⟨hlen_dcs, hne_dcs⟩
    isplitl []
    · have hmap_eq : (vs.map (Iris.DFrac.own 1, ·)).map Prod.snd = vs := by
        simp [List.map_map, Function.comp_def]
      rw [hmap_eq]; iexact Hvc
    rw [← (PL.Iris.pointsToSlice_eq_het a (Iris.DFrac.own 1) vs).to_eq]
    isplitl [Hsl]; · iexact Hsl
    iintro Hsl; isplitl [Hclose Hsl]; · iapply Hclose $$ Hsl
    · iexact Hpool
  | rawPtr bi off _ =>
    intro a; rcases hm with ⟨rfl, _⟩
    iintro Hu Hpool
    icases LLBC.Iris.ownValCells_copy_acc hcopy_llbc rfl $$ Hu with ⟨⟨%vs, %hlen, #Hvc, Hsl, Hclose⟩, _⟩
    have hlen_dcs : (vs.map (Iris.DFrac.own 1, ·)).length = (LLBC.Val.rawPtr bi off).sizeof := by
      simp only [List.length_map, hlen]
    have hne_dcs : vs.map (Iris.DFrac.own 1, ·) ≠ [] := by
      intro hnil; rw [hnil, List.length_nil] at hlen_dcs; simp [LLBC.Val.sizeof] at hlen_dcs
    iexists vs.map (Iris.DFrac.own 1, ·)
    isplitl []; · ipureintro; exact ⟨hlen_dcs, hne_dcs⟩
    isplitl []
    · have hmap_eq : (vs.map (Iris.DFrac.own 1, ·)).map Prod.snd = vs := by
        simp [List.map_map, Function.comp_def]
      rw [hmap_eq]; iexact Hvc
    rw [← (PL.Iris.pointsToSlice_eq_het a (Iris.DFrac.own 1) vs).to_eq]
    isplitl [Hsl]; · iexact Hsl
    iintro Hsl; isplitl [Hclose Hsl]; · iapply Hclose $$ Hsl
    · iexact Hpool
  | sharedBorrow ℓ τ =>
    intro a; rcases hm with ⟨_, rfl, _⟩
    iintro Hu Hpool
    icases LLBC.Iris.ownValCells_copy_acc hcopy_llbc rfl $$ Hu with ⟨⟨%vs, %hlen, #Hvc, Hsl, Hclose⟩, _⟩
    have hlen_dcs : (vs.map (Iris.DFrac.own 1, ·)).length = (LLBC.Val.borrowShr (L ℓ)).sizeof := by
      simp only [List.length_map, hlen]
    have hne_dcs : vs.map (Iris.DFrac.own 1, ·) ≠ [] := by
      intro hnil; rw [hnil, List.length_nil] at hlen_dcs; simp [LLBC.Val.sizeof] at hlen_dcs
    iexists vs.map (Iris.DFrac.own 1, ·)
    isplitl []; · ipureintro; exact ⟨hlen_dcs, hne_dcs⟩
    isplitl []
    · have hmap_eq : (vs.map (Iris.DFrac.own 1, ·)).map Prod.snd = vs := by
        simp [List.map_map, Function.comp_def]
      rw [hmap_eq]; iexact Hvc
    rw [← (PL.Iris.pointsToSlice_eq_het a (Iris.DFrac.own 1) vs).to_eq]
    isplitl [Hsl]; · iexact Hsl
    iintro Hsl; isplitl [Hclose Hsl]; · iapply Hclose $$ Hsl
    · iexact Hpool
  | sym _ _ =>
    intro a; rcases hm with ⟨_, hp, _⟩
    iintro Hu Hpool
    icases LLBC.Iris.ownValCells_copy_acc hcopy_llbc hp.to_ownPlainVal.hasNoLoanShr $$ Hu with
      ⟨⟨%vs, %hlen, #Hvc, Hsl, Hclose⟩, _⟩
    have hlen_dcs : (vs.map (Iris.DFrac.own 1, ·)).length = u_llbc.sizeof := by
      simp only [List.length_map, hlen]
    have hne_dcs : vs.map (Iris.DFrac.own 1, ·) ≠ [] := by
      intro hnil; rw [hnil, List.length_nil] at hlen_dcs
      have := LLBC.Val.sizeof_pos (v := u_llbc); omega
    iexists vs.map (Iris.DFrac.own 1, ·)
    isplitl []; · ipureintro; exact ⟨hlen_dcs, hne_dcs⟩
    isplitl []
    · have hmap_eq : (vs.map (Iris.DFrac.own 1, ·)).map Prod.snd = vs := by
        simp [List.map_map, Function.comp_def]
      rw [hmap_eq]; iexact Hvc
    rw [← (PL.Iris.pointsToSlice_eq_het a (Iris.DFrac.own 1) vs).to_eq]
    isplitl [Hsl]; · iexact Hsl
    iintro Hsl; isplitl [Hclose Hsl]; · iapply Hclose $$ Hsl
    · iexact Hpool
  | @sharedLoan ℓ w _ _ _ =>
    intro a; rcases hm with ⟨w_in, rfl, _, hSℓ, hmw⟩
    cases hcopy_llbc with | sharedLoan hc_w =>
    obtain ⟨q_ℓ, hfp⟩ := optFracIsPos_iff.mp (hres ℓ (by simp [LLBCSharp.Val.containsLoanShr]))
    have hmem : ℓ ∈ ls_pool := hcov ℓ (by simp [hfp])
    dsimp only [LLBC.Iris.ownValCells, LLBC.Val.sizeof]
    iintro #Haddr Hpool
    icases (shrTokBag_extract_single γt L S hfp hmem hls).mp $$ Hpool with ⟨Htok, Hpool_rest⟩
    dsimp only [optShrTok]
    icases Htok with ⟨%_, %u_pl', %_, %hS', Hshr, _⟩
    rw [hSℓ] at hS'; cases hS'
    icases shrLoanTokFrac_extract_uniform γt (L ℓ) q_ℓ w_in.stripShrLoans $$ Hshr with ⟨%q_unif, Hshr_unif, Hclose_unif⟩
    icases (LLBC.Iris.shrLoanTok_addr_equiv (a := a)).mp $$ [Hshr_unif] with ⟨_, Hcells_w⟩
    · iframe Haddr Hshr_unif
    icases LLBC.Iris.shrValCells_copy_acc hc_w.to_stripShrLoans hmw.hasNoLoanShr $$ Hcells_w with
      ⟨%vs, %hlen_vs, #Hvc, Hsl, Hclose_cells⟩
    have hlen_dcs : (vs.map (Iris.DFrac.own q_unif, ·)).length = w_in.sizeof := by
      simp only [List.length_map, hlen_vs, LLBC.Val.sizeof_stripShrLoans]
    have hne_dcs : vs.map (Iris.DFrac.own q_unif, ·) ≠ [] := by
      intro hnil; rw [hnil, List.length_nil] at hlen_dcs; have := w_in.sizeof_pos; omega
    iexists vs.map (Iris.DFrac.own q_unif, ·)
    isplitl []; · ipureintro; exact ⟨hlen_dcs, hne_dcs⟩
    isplitl []
    · have hmap_eq : (vs.map (Iris.DFrac.own q_unif, ·)).map Prod.snd = vs := by
        simp [List.map_map, Function.comp_def]
      rw [hmap_eq]; iexact Hvc
    rw [← (PL.Iris.pointsToSlice_eq_het a (Iris.DFrac.own q_unif) vs).to_eq]
    isplitl [Hsl]; · iexact Hsl
    iintro Hsl
    ihave Hcells_w' := Hclose_cells $$ Hsl
    icases (LLBC.Iris.shrLoanTok_addr_equiv (a := a)).mpr $$ [Hcells_w'] with ⟨_, Hshr_unif'⟩
    · iframe Haddr Hcells_w'
    ihave Hshr' := Hclose_unif $$ Hshr_unif'
    isplitr [Hpool_rest Hshr']; · iexact Haddr
    iapply (shrTokBag_extract_single γt L S hfp hmem hls).mpr
    iframe Hpool_rest; dsimp only [optShrTok]
    iexists a, w_in.stripShrLoans, hu; iframe Hshr' Haddr; ipureintro; exact hSℓ
  | @sumLeft w w' τ₁ _ ih =>
    intro a; rcases hm with ⟨w_llbc, τ₁', _, rfl, _, _, hmw⟩
    cases hcopy_llbc with | sumLeft hc_w =>
    dsimp only [LLBC.Iris.ownValCells, LLBC.Iris.HasValConcretizes]
    iintro ⟨Htag, Hw, %pad, %hpad, Hpad⟩ Hpool
    icases ih hmw hc_w (fun ℓ => by simpa [LLBCSharp.Val.countLoanShr] using hcnt ℓ) hcov
      (fun ℓ hc => hres ℓ (by simpa [LLBCSharp.Val.containsLoanShr] using hc)) $$ Hw Hpool
      with ⟨%dcs₀, ⟨%hlen₀, _⟩, #Hvc₀, Hhet₀, Hclose₀⟩
    iexists ((Iris.DFrac.own 1, PL.Cell.false) :: (dcs₀ ++ pad.map (Iris.DFrac.own 1, ·)))
    have hlen_all : ((Iris.DFrac.own 1, PL.Cell.false) :: (dcs₀ ++ pad.map (Iris.DFrac.own 1, ·))).length =
        (LLBC.Val.left w_llbc τ₁').sizeof := by
      simp only [List.length_cons, List.length_append, List.length_map, hlen₀, hpad, LLBC.Val.sizeof]; omega
    isplitl []; · ipureintro; exact ⟨hlen_all, by nofun⟩
    isplitl []
    · have hmap_eq : ((Iris.DFrac.own 1, PL.Cell.false) :: (dcs₀ ++ pad.map (Iris.DFrac.own 1, ·))).map Prod.snd =
          PL.Cell.false :: (dcs₀.map Prod.snd ++ pad) := by
        simp [List.map_cons, List.map_append, List.map_map, Function.comp_def]
      rw [hmap_eq]
      iexists dcs₀.map Prod.snd, pad; iframe Hvc₀; ipureintro; exact ⟨rfl, by rw [hc_w.sizeof_eq, hpad]⟩
    rw [PL.Iris.pointsToSliceHet_cons, (PL.Iris.pointsToSliceHet_append (a.shift 1) dcs₀ (pad.map (Iris.DFrac.own 1, ·))).to_eq,
      hlen₀, PL.Addr.shift_shift, ← (PL.Iris.pointsToSlice_eq_het (a.shift (1 + w_llbc.sizeof)) (Iris.DFrac.own 1) pad).to_eq]
    isplitl [Htag Hhet₀ Hpad]; · iframe Htag Hhet₀ Hpad
    iintro ⟨Htag, Hhet₀, Hpad⟩
    icases Hclose₀ $$ Hhet₀ with ⟨Hw, Hpool⟩
    isplitr [Hpool]
    · iframe Htag Hw; iexists pad; iframe Hpad; ipureintro; exact hpad
    · iexact Hpool
  | @sumRight w w' τ₀ _ ih =>
    intro a; rcases hm with ⟨w_llbc, τ₀', _, rfl, _, _, hmw⟩
    cases hcopy_llbc with | sumRight hc_w =>
    dsimp only [LLBC.Iris.ownValCells, LLBC.Iris.HasValConcretizes]
    iintro ⟨Htag, Hw, %pad, %hpad, Hpad⟩ Hpool
    icases ih hmw hc_w (fun ℓ => by simpa [LLBCSharp.Val.countLoanShr] using hcnt ℓ) hcov
      (fun ℓ hc => hres ℓ (by simpa [LLBCSharp.Val.containsLoanShr] using hc)) $$ Hw Hpool
      with ⟨%dcs₀, ⟨%hlen₀, _⟩, #Hvc₀, Hhet₀, Hclose₀⟩
    iexists ((Iris.DFrac.own 1, PL.Cell.true) :: (dcs₀ ++ pad.map (Iris.DFrac.own 1, ·)))
    have hlen_all : ((Iris.DFrac.own 1, PL.Cell.true) :: (dcs₀ ++ pad.map (Iris.DFrac.own 1, ·))).length =
        (LLBC.Val.right w_llbc τ₀').sizeof := by
      simp only [List.length_cons, List.length_append, List.length_map, hlen₀, hpad, LLBC.Val.sizeof]; omega
    isplitl []; · ipureintro; exact ⟨hlen_all, by nofun⟩
    isplitl []
    · have hmap_eq : ((Iris.DFrac.own 1, PL.Cell.true) :: (dcs₀ ++ pad.map (Iris.DFrac.own 1, ·))).map Prod.snd =
          PL.Cell.true :: (dcs₀.map Prod.snd ++ pad) := by
        simp [List.map_cons, List.map_append, List.map_map, Function.comp_def]
      rw [hmap_eq]
      iexists dcs₀.map Prod.snd, pad; iframe Hvc₀; ipureintro; exact ⟨rfl, by rw [hc_w.sizeof_eq, hpad]⟩
    rw [PL.Iris.pointsToSliceHet_cons, (PL.Iris.pointsToSliceHet_append (a.shift 1) dcs₀ (pad.map (Iris.DFrac.own 1, ·))).to_eq,
      hlen₀, PL.Addr.shift_shift, ← (PL.Iris.pointsToSlice_eq_het (a.shift (1 + w_llbc.sizeof)) (Iris.DFrac.own 1) pad).to_eq]
    isplitl [Htag Hhet₀ Hpad]; · iframe Htag Hhet₀ Hpad
    iintro ⟨Htag, Hhet₀, Hpad⟩
    icases Hclose₀ $$ Hhet₀ with ⟨Hw, Hpool⟩
    isplitr [Hpool]
    · iframe Htag Hw; iexists pad; iframe Hpad; ipureintro; exact hpad
    · iexact Hpool
  | @pair u₀ _ u₁ _ _ _ _ ih₀ ih₁ =>
    intro a; rcases hm with ⟨u₀_llbc, u₁_llbc, _, _, rfl, _, hm₀, hm₁⟩
    cases hcopy_llbc with | pair hc₀ hc₁ =>
    let f₀ : FracMap := fun ℓ => if u₀.containsLoanShr ℓ then f_pool ℓ else none
    let f₁ : FracMap := fun ℓ => if u₀.containsLoanShr ℓ then none else f_pool ℓ
    have hf_add : f_pool = FracMap.add f₀ f₁ := by
      funext ℓ; dsimp only [FracMap.add, f₀, f₁]
      cases u₀.containsLoanShr ℓ
      · simp [optQpAdd_none_left]
      · simp [optQpAdd_none_right]
    have hcov₀ : ∀ ℓ, (f₀ ℓ).isSome = Bool.true → ℓ ∈ ls_pool := fun ℓ hs => by
      dsimp only [f₀] at hs; split at hs
      · exact hcov ℓ hs
      · cases hs
    have hcov₁ : ∀ ℓ, (f₁ ℓ).isSome = Bool.true → ℓ ∈ ls_pool := fun ℓ hs => by
      dsimp only [f₁] at hs; split at hs
      · cases hs
      · exact hcov ℓ hs
    have hres₀ : ∀ ℓ, u₀.containsLoanShr ℓ = Bool.true → optFracIsPos (f₀ ℓ) := fun ℓ hc => by
      simpa [f₀, hc] using hres ℓ (by simp [LLBCSharp.Val.containsLoanShr, hc])
    have hres₁ : ∀ ℓ, u₁.containsLoanShr ℓ = Bool.true → optFracIsPos (f₁ ℓ) := fun ℓ hc => by
      have hno₀ : u₀.containsLoanShr ℓ = Bool.false := by
        cases h0 : u₀.containsLoanShr ℓ; · rfl
        · have := val_countLoanShr_pos_of_containsLoanShr_nl h0
          have := val_countLoanShr_pos_of_containsLoanShr_nl hc
          have := hcnt ℓ; simp only [LLBCSharp.Val.countLoanShr] at this; omega
      simpa [f₁, hno₀] using hres ℓ (by simp [LLBCSharp.Val.containsLoanShr, hc])
    dsimp only [LLBC.Iris.ownValCells, LLBC.Iris.HasValConcretizes, LLBC.Val.sizeof]
    iintro ⟨Hv₀, Hv₁⟩ Hpool
    rw [hf_add]
    icases (shrTokBag_add γt L S f₀ f₁ ls_pool).mp $$ Hpool with ⟨Hpool₀, Hpool₁⟩
    icases ih₀ hm₀ hc₀ (fun ℓ => by have := hcnt ℓ; simp only [LLBCSharp.Val.countLoanShr] at this; omega)
      hcov₀ hres₀ $$ Hv₀ Hpool₀ with ⟨%dcs₀, ⟨%hlen₀, _⟩, #Hvc₀, Hhet₀, Hclose₀⟩
    icases ih₁ hm₁ hc₁ (fun ℓ => by have := hcnt ℓ; simp only [LLBCSharp.Val.countLoanShr] at this; omega)
      hcov₁ hres₁ $$ Hv₁ Hpool₁ with ⟨%dcs₁, ⟨%hlen₁, _⟩, #Hvc₁, Hhet₁, Hclose₁⟩
    iexists (dcs₀ ++ dcs₁)
    have hlen_p : (dcs₀ ++ dcs₁).length = u₀_llbc.sizeof + u₁_llbc.sizeof := by simp [hlen₀, hlen₁]
    have hne_p : dcs₀ ++ dcs₁ ≠ [] := by
      intro hnil; rw [hnil, List.length_nil] at hlen_p; have := u₀_llbc.sizeof_pos; omega
    isplitl []; · ipureintro; exact ⟨hlen_p, hne_p⟩
    isplitl []
    · iexists dcs₀.map Prod.snd, dcs₁.map Prod.snd; iframe Hvc₀ Hvc₁; ipureintro; exact List.map_append
    rw [(PL.Iris.pointsToSliceHet_append a dcs₀ dcs₁).to_eq, hlen₀]
    isplitl [Hhet₀ Hhet₁]; · iframe Hhet₀ Hhet₁
    iintro ⟨Hhet₀, Hhet₁⟩
    icases Hclose₀ $$ Hhet₀ with ⟨Hv₀, Hpool₀⟩
    icases Hclose₁ $$ Hhet₁ with ⟨Hv₁, Hpool₁⟩
    isplitl [Hv₀ Hv₁]; · iframe Hv₀ Hv₁
    · iapply (shrTokBag_add γt L S f₀ f₁ ls_pool).mpr; iframe Hpool₀ Hpool₁

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem ltwp_owned_copyShr_load_nl {γt : LLBC.ThreadId} {s : Iris.Stuckness} {E : CoPset}
    {m : LLBCSharp.SymMode} {Ω : LLBCSharp.State}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {loc : LLBC.Iris.RtLoc} {dq : Iris.DFrac} {v_loc u_llbc v_copy_llbc : LLBC.Val}
    {u v_copy : LLBCSharp.Val} {hu : DataVal} {vh : LLBC.ValHole} {a : PL.Addr} {sz : Nat}
    {f_pool : FracMap} {ls_pool : List LLBCSharp.Loan}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hlook : v_loc.lookup vh = some u_llbc)
    (hnotShr : vh.insideSharedValue = Bool.false)
    (hcopy : LLBCSharp.CopyVal m Ω u v_copy)
    (hm : OwnExactMatchesLLBC_nl L S ρ u u_llbc hu S_sym)
    (hcopy_llbc : LLBC.CopyVal u_llbc v_copy_llbc)
    (hsz : u_llbc.sizeof = sz)
    (hcnt : ∀ ℓ, u.countLoanShr ℓ ≤ 1)
    (hls : ls_pool.Nodup)
    (hcov : ∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool)
    (hres : ∀ ℓ, u.containsLoanShr ℓ = Bool.true → optFracIsPos (f_pool ℓ)) :
    ⊢@{IProp GF}
      LLBC.Iris.HasHoleAddr loc v_loc vh a -∗
      (loc ↦llbc[γt]{dq} v_loc) -∗
      shrTokBag γt L S f_pool ls_pool -∗
      (∀ vs, ⌜vs.length = sz⌝ -∗
        (loc ↦llbc[γt]{dq} v_loc) -∗
        shrTokBag γt L S f_pool ls_pool -∗
        LLBC.Iris.HasValConcretizes v_copy_llbc vs -∗
        Φ (.val vs)) -∗
      LLBC.Iris.LTWP γt (PL.Iris.Expr.load (.val (.val [.ptr a])) sz) s E Φ := by
  unfold LLBC.Iris.LTWP LLBC.Iris.LLBCThread LLBC.Iris.pointsToLoc
  iintro #Hha Hloc_pt Hpool HΦ ⟨%Ω_rt, %hwf, Hloc, Hcells, Hna⟩
  icases Iris.ghost_map_lookup $$ Hloc Hloc_pt with %hget
  icases LLBC.Iris.ownStateCells_valCellsOpt_lookup_acc hget $$ Hcells with ⟨Hsz, Hv, Hclose_s⟩
  icases LLBC.Iris.ownValCellsOpt_lookup_self_acc vh hlook hnotShr $$ Hha Hv with ⟨Hu, Hclose_v⟩
  icases ownValCells_copyShr_acc_nl hcopy hm hcopy_llbc hcnt hls hcov hres $$ Hu Hpool with
    ⟨%dcs, ⟨%hlen, %hne⟩, #Hvc, Hhet, Hclose_u⟩
  have hlen_sz : dcs.length = sz := hlen.trans hsz
  iapply (PL.Iris.twp_load_het hlen_sz hne) $$ Hhet
  iintro Hhet
  icases Hclose_u $$ Hhet with ⟨Hu, Hpool⟩
  isplitr [Hloc_pt Hpool HΦ]
  · iexists Ω_rt; iframe Hloc Hna
    isplit; · ipureintro; exact hwf
    · iapply Hclose_s $$ Hsz; iapply Hclose_v $$ Hu
  · iapply HΦ $$ %(dcs.map Prod.snd) %(by simpa [List.length_map] using hlen_sz) Hloc_pt Hpool Hvc

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem evalOp_copy_shr_step_nl {γt : LLBC.ThreadId} {s : Iris.Stuckness} {E : CoPset}
    {m : LLBCSharp.SymMode} {S_cur : LLBCSharp.EnvStateITree Eff}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {p : LLBCSharp.Place} {h h_loan : LLBCSharp.Hole} {u v_copy w_s : LLBCSharp.Val} {ρ' : SemEnv Eff}
    {ℓ_s : LLBCSharp.Loan} {q_s : Qp} {a_r a : PL.Addr} {u_pl u_llbc_tr : LLBC.Val}
    {hv_s hu_val : DataVal} {inShr_u atLoan : Bool} {vh_sub : LLBCSharp.ValHole}
    {f_pool : FracMap} {ls_pool : List LLBCSharp.Loan} {P_foc : IProp GF}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hl : S_cur.Ω.lookup h = some u) (hsz : u.sizeof = p.ty.sizeof)
    (hcopy : LLBCSharp.CopyValEnv m S_cur u v_copy ρ')
    (hall : S_cur.Ω.AllUniqueAbs) (huniq : S_cur.Ω.UniqueLoanShr)
    (hshr_bor : State.SharedLoansBorrowsHaveLoan S_cur.Ω)
    (hm_u : if inShr_u then ValMatchesLLBCShr L S S_cur.ρ.vars u u_llbc_tr hu_val S_sym
            else ValMatchesLLBCOwn L S S_cur.ρ.vars u u_llbc_tr hu_val S_sym)
    (hls : ls_pool.Nodup) (hcov : ∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool)
    (hres : ∀ ℓ, S_cur.Ω.containsLoanShr ℓ → optFracIsPos (f_pool ℓ))
    (hl_loan : S_cur.Ω.lookup h_loan = some (.loanShr ℓ_s w_s))
    (hS_s : S ℓ_s = some (u_pl, hv_s))
    (hmw : ValMatchesLLBCShr L S S_cur.ρ.vars w_s u_pl hv_s S_sym)
    (hh_eq : if atLoan then h = h_loan ∧ vh_sub = .here else h = (h_loan.step .loanShr).append vh_sub) :
    ⊢@{IProp GF}
      ((L ℓ_s) ↦addr a_r) -∗
      ((L ℓ_s) ↦shr[γt]{q_s} u_pl) -∗
      LLBC.Iris.HasShrHoleAddr a_r u_pl (stripShrValHole vh_sub) a -∗
      (((L ℓ_s) ↦shr[γt]{q_s} u_pl) -∗ P_foc ∗ shrTokBag γt L S f_pool.half ls_pool) -∗
      shrTokBag γt L S f_pool.half ls_pool -∗
      (∀ (u_anon : LLBC.Unnamed) (v_copy_llbc : LLBC.Val) (vs : PL.PLVal) (f_pool' f_res : FracMap),
        ⌜v_copy_llbc.sizeof = v_copy.sizeof ∧ vs.length = v_copy.sizeof ∧
          f_pool = FracMap.add f_pool' f_res ∧
          (∀ ℓ, (f_pool' ℓ).isSome = (f_pool ℓ).isSome) ∧
          (∀ ℓ, optFracIsPos (f_pool ℓ) → optFracIsPos (f_pool' ℓ))⌝ -∗
        LLBC.Iris.HasValConcretizes v_copy_llbc vs -∗
        (u_anon ↦anon[γt] v_copy_llbc) -∗
        OwnValFrac γt L S ρ'.vars f_res v_copy v_copy_llbc hu_val S_sym -∗
        P_foc -∗
        shrTokBag γt L S f_pool' ls_pool -∗
        Φ (.val vs)) -∗
      LLBC.Iris.LTWP γt (PL.Iris.Expr.load (.val (.val [.ptr a])) (ofSymbolicPlace p).ty.sizeof) s E Φ := by
  have hfind_s : S_cur.Ω.findSharedLoanVal? ℓ_s = some w_s :=
    State.findSharedLoanVal?_of_lookup (huniq ℓ_s) hl_loan (hall.uniqueAbsIn h_loan)
      (by simp [LLBCSharp.Val.findSharedLoan?])
  have hsub_data : ∃ u_sub u_sub_llbc,
      LLBCSharp.CopyValEnv m S_cur u_sub v_copy ρ' ∧
      ValMatchesLLBCShr L S S_cur.ρ.vars u_sub u_sub_llbc hu_val S_sym ∧
      u_pl.lookup (stripShrValHole vh_sub) = some u_sub_llbc ∧
      u_sub.sizeof = u.sizeof ∧
      (∀ σ, u_sub.containsSym σ = Bool.true → ¬ S_cur.FreshSym σ) ∧
      (∀ ℓ, u_sub.containsBorrowShrRes ℓ = Bool.true → optFracIsPos (f_pool ℓ)) := by
    cases atLoan with
    | true =>
      obtain ⟨rfl, rfl⟩ := hh_eq; rw [hl_loan] at hl; cases hl
      cases hcopy with | sharedLoan hcopy_w =>
      have hhv_eq := valMatchesLLBCAt_copyVal_data_unique_nl hcopy_w.toCopyVal.sharedLoan
        (inShr₁ := false) (inShr₂ := inShr_u) ⟨hS_s, hmw⟩ hm_u
      subst hhv_eq
      refine ⟨w_s, u_pl, hcopy_w, hmw, rfl, rfl,
        fun σ hc hfr => hfr (EnvStateITree.containsSym_of_lookup hl_loan (by simpa [LLBCSharp.Val.containsSym] using hc)),
        fun ℓ hb => hres ℓ (hshr_bor ℓ_s w_s ℓ hfind_s hb)⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hh_eq
      have hl_w : w_s.lookup vh_sub = some u := by
        rw [← lookup_step_loanShr_appendM_nl hl_loan, ← hh_eq]; exact hl
      obtain ⟨u_sub_llbc, hu_sub, hlu_pl, _, hm_sub₀⟩ := ValMatchesLLBCShr.lookup hl_w hmw
      have hhv_eq := valMatchesLLBCAt_copyVal_data_unique_nl hcopy.toCopyVal
        (inShr₁ := true) (inShr₂ := inShr_u) hm_sub₀ hm_u
      subst hhv_eq
      refine ⟨u, u_sub_llbc, hcopy, hm_sub₀, hlu_pl, rfl,
        fun σ hc hfr => hfr (EnvStateITree.containsSym_of_lookup hl hc),
        fun ℓ hb => hres ℓ (hshr_bor ℓ_s w_s ℓ hfind_s (val_containsBorrowShrRes_of_lookup hl_w hb))⟩
  obtain ⟨u_sub, u_sub_llbc, hcopy_sub, hm_sub, hlu_pl, hsz_sub, hclosed_sub, hbor_sub⟩ := hsub_data
  obtain ⟨v_copy_llbc, hcopy_llbc, hcopy_self, _, hm_copy⟩ := ValMatchesLLBCShr.copyValEnv hcopy_sub hclosed_sub hm_sub
  have hsz_pl : u_sub_llbc.sizeof = (ofSymbolicPlace p).ty.sizeof := by
    rw [hm_sub.sizeof_eq, hsz_sub, hsz, ofSymbolicPlace_ty, toLLBCTy_ofSymbolicTy]
  iintro #Haddr_s Hshr_s #Hsha Hclose_foc Hpool_B HΦ
  iapply LLBC.Iris.ltwp_LUpd
  iapply LLBC.Iris.ltwp_of_twp
  iapply (twp_shr_copyShr_load (Φ := fun r => LLBC.Iris.LUpd γt E (Φ r))
    hlu_pl (stripShrValHole_insideSharedValue_false vh_sub) hcopy_sub.toCopyVal hm_sub hcopy_llbc hsz_pl)
    $$ Haddr_s Hsha Hshr_s
  iintro %vs %hlen Hshr_s #Hconc
  icases Hclose_foc $$ Hshr_s with ⟨HP_foc, Hpool_A⟩
  ihave Hpool : shrTokBag γt L S f_pool ls_pool $$ [Hpool_A Hpool_B]
  · rw [show shrTokBag (GF := GF) γt L S f_pool ls_pool = shrTokBag γt L S (f_pool.half.add f_pool.half) ls_pool from
        congrArg (fun g => shrTokBag γt L S g ls_pool) (FracMap.half_add_half f_pool).symm]
    iapply (shrTokBag_add γt L S f_pool.half f_pool.half ls_pool).mpr; iframe Hpool_A Hpool_B
  icases shrTokBag_copyValEnv hcopy_sub hm_copy hls hcov hbor_sub $$ Hpool with
    ⟨%f_pool', %f_res, ⟨%hadd_p, %hsome_p, %hpos_p⟩, Hpool', Hv_copy⟩
  imod (llbcThread_alloc_anon_copy (γt := γt) (E := E) hm_copy.isLLBC hcopy_self) $$ Hconc
    with ⟨%u_anon, Ha⟩
  iapply LLBC.Iris.LUpd_intro
  iapply HΦ $$ %u_anon %v_copy_llbc %vs %f_pool' %f_res [] Hconc Ha Hv_copy HP_foc Hpool'
  ipureintro
  exact ⟨hm_copy.sizeof_eq,
    hlen.trans (by rw [ofSymbolicPlace_ty, toLLBCTy_ofSymbolicTy, ← hsz, ← hcopy.sizeof_eq]),
    hadd_p.symm, hsome_p, hpos_p⟩

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem evalOp_copy_owned_step_nl {γt : LLBC.ThreadId} {s : Iris.Stuckness} {E : CoPset}
    {m : LLBCSharp.SymMode} {S_cur : LLBCSharp.EnvStateITree Eff}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {p : LLBCSharp.Place} {h : LLBCSharp.Hole} {v_root u v_copy : LLBCSharp.Val} {ρ' : SemEnv Eff}
    {bi : PL.BlockId} {v_llbc u_llbc_tr : LLBC.Val} {hv_root hu_val : DataVal}
    {a : PL.Addr} {inShr_u : Bool} {f_x fl_x f_pool : FracMap} {ls_pool : List LLBCSharp.Loan}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hr : LLBCSharp.ResolvePlace S_cur.Ω .imm p h) (hl : S_cur.Ω.lookup h = some u)
    (hsz : u.sizeof = p.ty.sizeof) (hcopy : LLBCSharp.CopyValEnv m S_cur u v_copy ρ')
    (huniq : S_cur.Ω.UniqueLoanShr) (hid : S_cur.Ω (.var p.rootVar) = some v_root)
    (hm_u : if inShr_u then ValMatchesLLBCShr L S S_cur.ρ.vars u u_llbc_tr hu_val S_sym
            else ValMatchesLLBCOwn L S S_cur.ρ.vars u u_llbc_tr hu_val S_sym)
    (hls : ls_pool.Nodup) (hcov : ∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool)
    (hres : ∀ ℓ, S_cur.Ω.containsLoanShr ℓ → optFracIsPos (f_pool ℓ))
    (hr_root : h.root = .id (.var p.rootVar))
    (hns_vh : (holeToValHole h).insideSharedValue = Bool.false) :
    ⊢@{IProp GF}
      LLBC.Iris.HasHoleAddr (.block bi) v_llbc (toLLBCValHole (holeToValHole h)) a -∗
      ((LLBC.Iris.RtLoc.block bi) ↦llbc[γt]{Iris.DFrac.own 1} v_llbc) -∗
      OwnValLoanFrac γt L S S_cur.ρ.vars f_x fl_x v_root v_llbc hv_root S_sym -∗
      shrTokBag γt L S f_pool.half ls_pool -∗
      shrTokBag γt L S f_pool.half ls_pool -∗
      (∀ (u_anon : LLBC.Unnamed) (v_copy_llbc : LLBC.Val) (vs : PL.PLVal) (f_x' f_res : FracMap),
        ⌜v_copy_llbc.sizeof = v_copy.sizeof ∧ vs.length = v_copy.sizeof ∧
          f_x = FracMap.add f_res (FracMap.add f_x' FracMap.empty) ∧
          (∃ f_ctx, f_x = FracMap.add (FracMap.add f_res f_res) f_ctx ∧ f_x' = FracMap.add f_res f_ctx)⌝ -∗
        LLBC.Iris.HasValConcretizes v_copy_llbc vs -∗
        (u_anon ↦anon[γt] v_copy_llbc) -∗
        OwnValFrac γt L S ρ'.vars f_res v_copy v_copy_llbc hu_val S_sym -∗
        ((LLBC.Iris.RtLoc.block bi) ↦llbc[γt]{Iris.DFrac.own 1} v_llbc) -∗
        OwnValLoanFrac γt L S S_cur.ρ.vars f_x' fl_x v_root v_llbc hv_root S_sym -∗
        shrTokBag γt L S f_pool ls_pool -∗
        Φ (.val vs)) -∗
      LLBC.Iris.LTWP γt (PL.Iris.Expr.load (.val (.val [.ptr a])) (ofSymbolicPlace p).ty.sizeof) s E Φ := by
  have hv_lk : v_root.lookup (holeToValHole h) = some u := by
    have hl' := hl; rw [State.lookup_eq_root_valLookup, hr_root] at hl'
    simpa [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup, hid] using hl'
  have hnotShr_llbc : (toLLBCValHole (holeToValHole h)).insideSharedValue = Bool.false := by
    rw [toLLBCValHole_insideSharedValue]; exact hns_vh
  have hclosed : ∀ σ, u.containsSym σ = Bool.true → ¬ S_cur.FreshSym σ :=
    fun σ hc hfr => hfr (EnvStateITree.containsSym_of_lookup hl hc)
  have hev_op := LLBCSharp.EvalOpEnvI.copy (.mk hr hl hsz) hcopy
  have hcov_h : ∀ ℓ, (f_pool.half ℓ).isSome = Bool.true → ℓ ∈ ls_pool :=
    fun ℓ hs => hcov ℓ ((fracMap_isSome_half_nl f_pool ℓ).symm.trans hs)
  have hres_h : ∀ ℓ, u.containsLoanShr ℓ = Bool.true → optFracIsPos (f_pool.half ℓ) :=
    fun ℓ hc => optFracIsPos_map_half (hres ℓ
      ((LLBCSharp.State.containsLoanShr_iff_anyValTree S_cur.Ω ℓ).mpr
        (LLBCSharp.State.AnyValTree.of_lookup hl ((LLBCSharp.Val.containsLoanShr_iff_treeSum_pos ℓ u).mp hc))))
  iintro #Hha Hpt Hv Hpool_A Hpool_B HΦ
  icases OwnValLoanFrac.lookup_update_acc hv_lk hns_vh $$ Hv with
    ⟨%u_llbc', %hu', %f_u, %f_ctx, %fl_u, %fl_ctx, ⟨%hlu_llbc, %hlu_hv', %hfrac, %hlfrac, _⟩, Hu, Hrestore⟩
  icases ownValLoanFrac_valMatchesLLBC_peek_nl $$ Hu with ⟨Hu, %hm_u'⟩
  ihave %hex_u' := OwnValLoanFrac.ownExactMatchesLLBC_nl $$ Hu
  have hhu_eq := valMatchesLLBCAt_copyVal_data_unique_nl hcopy.toCopyVal (inShr₁ := false) (inShr₂ := inShr_u) hm_u' hm_u
  subst hhu_eq
  have hsz_pl : u_llbc'.sizeof = (ofSymbolicPlace p).ty.sizeof := by
    rw [← LLBC.Val.sizeof_stripShrLoans u_llbc', hm_u'.sizeof_eq, hsz, ofSymbolicPlace_ty, toLLBCTy_ofSymbolicTy]
  obtain ⟨hc_u_nsb, hc_copy_nsb⟩ := valContainsSymB_eq_false_of_copyValEnvI hcopy
  ihave Hu0 := (OwnValLoanFrac.congr_symCtx_of_symB (S_sym₀ := S_sym) (S_sym₁ := SymCtx.empty)
    (fun σ hc => by rw [hc_u_nsb σ] at hc; cases hc)).mp $$ Hu
  icases OwnValLoanFrac.copyValEnv hcopy hclosed $$ Hu0 with ⟨%v_copy_llbc, %hcopy_llbc, Hu_half0, Hv_copy_lf0⟩
  ihave Hu_half := (OwnValLoanFrac.congr_symCtx_of_symB (S_sym₀ := SymCtx.empty) (S_sym₁ := S_sym)
    (fun σ hc => by rw [hc_u_nsb σ] at hc; cases hc)).mp $$ Hu_half0
  ihave Hv_copy_lf := (OwnValLoanFrac.congr_symCtx_of_symB (S_sym₀ := SymCtx.empty) (S_sym₁ := S_sym)
    (fun σ hc => by rw [hc_copy_nsb σ] at hc; cases hc)).mp $$ Hv_copy_lf0
  ihave %hv_copy_llbc := OwnValLoanFrac.isLLBC $$ Hv_copy_lf
  ihave Hv_copy : OwnValFrac γt L S ρ'.vars f_u.half v_copy v_copy_llbc hu' S_sym $$ [Hv_copy_lf]
  · unfold OwnValFrac; iexists FracMap.empty; iexact Hv_copy_lf
  ihave Hu_half' := OwnValLoanFrac.congr_env (ρ₀ := ρ'.vars) (ρ₁ := S_cur.ρ.vars)
    (fun σ hc => EvalOpEnvI.lookup?_symVar_eq_of_containsSym hev_op
      (EnvStateITree.containsSym_of_lookup hl hc)) $$ Hu_half
  icases Hrestore $$ %L %S %S_cur.ρ.vars %u %u_llbc' %hu' %f_u.half %fl_u %v_root [] Hu_half'
    with ⟨%v_llbc2, %hv_root2, ⟨%hupd_l, %hupd_h⟩, Hv'⟩
  · ipureintro; exact ⟨LLBCSharp.Val.update_self_of_lookup hv_lk, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  rw [LLBC.Val.update_self_of_lookup hlu_llbc] at hupd_l; cases hupd_l
  rw [dataValUpdate?_self hv_root _ hlu_hv'] at hupd_h; cases hupd_h
  rw [← hlfrac]
  iapply LLBC.Iris.ltwp_LUpd
  iapply (ltwp_owned_copyShr_load_nl (Φ := fun r => LLBC.Iris.LUpd γt E (Φ r))
    hlu_llbc hnotShr_llbc hcopy.toCopyVal hex_u' hcopy_llbc hsz_pl
    (lookup_countLoanShr_le_one huniq hl) hls hcov_h hres_h) $$ Hha Hpt Hpool_B
  iintro %vs %hlen Hpt Hpool_B #Hconc
  ihave Hpool : shrTokBag γt L S f_pool ls_pool $$ [Hpool_A Hpool_B]
  · rw [show shrTokBag (GF := GF) γt L S f_pool ls_pool = shrTokBag γt L S (f_pool.half.add f_pool.half) ls_pool from
        congrArg (fun g => shrTokBag γt L S g ls_pool) (FracMap.half_add_half f_pool).symm]
    iapply (shrTokBag_add γt L S f_pool.half f_pool.half ls_pool).mpr; iframe Hpool_A Hpool_B
  imod (llbcThread_alloc_anon_copy (γt := γt) (E := E) hv_copy_llbc (LLBC.CopyVal.copy_self_of_copyVal hcopy_llbc)) $$ Hconc
    with ⟨%u_anon, Ha⟩
  iapply LLBC.Iris.LUpd_intro
  iapply HΦ $$ %u_anon %v_copy_llbc %vs %(f_u.half.add f_ctx) %f_u.half [] Hconc Ha Hv_copy Hpt Hv' Hpool
  ipureintro
  refine ⟨hcopy_llbc.sizeof_eq.trans ((LLBC.Val.sizeof_stripShrLoans u_llbc').symm.trans (hm_u'.sizeof_eq.trans hcopy.sizeof_eq.symm)),
    hlen.trans (by rw [ofSymbolicPlace_ty, toLLBCTy_ofSymbolicTy, ← hsz, ← hcopy.sizeof_eq]), ?_, ?_⟩
  · rw [FracMap.add_empty, ← FracMap.add_assoc, FracMap.half_add_half]; exact hfrac
  · exact ⟨f_ctx, by rw [FracMap.half_add_half]; exact hfrac, rfl⟩

private theorem evalOp_copy_nested_sound {γt : LLBC.ThreadId} {s : Iris.Stuckness} {E : CoPset}
    {env : PL.Iris.VarEnv} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_held qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {symBs_held : List LLBCSharp.SymId}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {m : LLBCSharp.SymMode} {S_cur : LLBCSharp.EnvStateITree Eff}
    {p : LLBCSharp.Place} {u v_copy : LLBCSharp.Val} {ρ' : SemEnv Eff}
    {Ω_tr : LLBCSharp.State} {ρ_tr : SemEnv Eff} {Φ : PL.Iris.RtVal → IProp GF}
    (hrd : LLBCSharp.ReadPlace S_cur.Ω .imm p u)
    (hcopy : LLBCSharp.CopyValEnv m S_cur u v_copy ρ')
    (hall_tr : Ω_tr.AllUniqueAbs) (huniq_tr : Ω_tr.UniqueLoanShr)
    (hall : S_cur.Ω.AllUniqueAbs) (huniq : S_cur.Ω.UniqueLoanShr)
    (hshr_bor : State.SharedLoansBorrowsHaveLoan S_cur.Ω)
    (_hwf : S_cur.SemWF)
    (hstep_tr : EnvStepRel Ω_tr S_cur.Ω)
    (hfind_tr : ∀ ℓ, Ω_tr.findSharedLoanVal? ℓ = S_cur.Ω.findSharedLoanVal? ℓ)
    (hprog_tr : ∀ x, ρ_tr.getVar (.prog x) = S_cur.ρ.getVar (.prog x))
    (hsym_tr : ∀ σ, S_cur.Ω.containsSym σ → ρ_tr.getVar (.sym σ) = S_cur.ρ.getVar (.sym σ))
    (henv : EnvMatchesBMap bMap env) :
    ⊢ OwnIntermNested (GF := GF) γt E L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool f_held qTargets ls_pool symBs_held L_ext S_ext S_cur.Ω S_cur.ρ -∗
      (∀ (u_anon : LLBC.Unnamed) (v_llbc : LLBC.Val) (vs : PL.PLVal)
         (hv : DataVal) (f_pool' f_res : FracMap) (fracsEnv' : LLBCSharp.Ident → FracMap),
        ⌜v_llbc.sizeof = v_copy.sizeof ∧ vs.length = v_copy.sizeof ∧
          (∀ ℓ, (f_pool' ℓ).isSome = (f_pool ℓ).isSome) ∧
          translateOperandITree Ω_tr (.copy p) ρ_tr = LeanDev.ITree.ITree.ret hv⌝ -∗
        LLBC.Iris.HasValConcretizes v_llbc vs -∗
        (u_anon ↦anon[γt] v_llbc) -∗
        OwnValFrac γt L S ρ'.vars f_res v_copy v_llbc hv S_sym -∗
        symRawShrBagOf γt S_sym (valAllSymBs v_copy) -∗
        OwnIntermNested γt E L S S_sym uMap bMap ctx fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool' (FracMap.add f_held f_res) qTargets ls_pool (symBs_held ++ valAllSymBs v_copy)
          L_ext S_ext S_cur.Ω ρ' -∗
        Φ (.val vs)) -∗
      LLBC.Iris.LTWP γt (toRuntimeOperand env (ofSymbolicOperand (.copy p))) s E Φ := by
  cases hrd with | @mk h hr hl hsz =>
  obtain ⟨v_root, hid⟩ := ResolvePlace.rootVar_lookup_isSome hr
  have hstrip := CopyValEnvI.stripLoans_props hcopy
  have hsb_copy : valAllSymBs v_copy = [] := valAllSymBs_eq_nil_of_copyValEnvI hcopy
  have hv_root_nb := ResolvePlace.root_isBot_false hr hl hstrip.1 hid
  have hev_op := LLBCSharp.EvalOpEnvI.copy (.mk hr hl hsz) hcopy
  have hsym' : ∀ σ, ¬ S_cur.Ω.FreshSym σ → ρ'.getVar (.sym σ) = S_cur.ρ.getVar (.sym σ) :=
    fun σ hnf => EvalOpEnvI.lookup?_symVar_eq_of_containsSym hev_op (Classical.not_not.mp hnf)
  have hid' : ∀ id_w w, S_cur.Ω id_w = some w → w.isBot = Bool.false →
      ρ'.getVar (identKey id_w) = S_cur.ρ.getVar (identKey id_w) := fun id_w _ _ _ =>
    EvalOpEnvI.lookup?_eq_of_ne_sym hev_op (fun σ => identKey_ne_sym id_w σ)
  have hback' : ∀ A ∈ S_cur.Ω.abs, ρ'.getBack A.absId = S_cur.ρ.getBack A.absId :=
    fun A _ => EvalOpEnvI.getBack_eq hev_op A.absId
  iintro Hst HΦ
  icases OwnIntermNested.focus_var_and_pool hid $$ Hst with ⟨⟨%hls, %hcov, %hres, %hval⟩, Hx, Hpool, Hclose_st⟩
  unfold OwnIdEntry OwnVarEntry pointsToVar
  icases Hx with ⟨%bi, %v_llbc, %hv_root, ⟨%hb, %hρ_root⟩, Hpt, Hv⟩
  icases ownValLoanFrac_valMatchesLLBC_peek_nl $$ Hv with ⟨Hv, %hm_root⟩
  have he_bi := henv.lookup hb
  have hρ_tr_r := (hprog_tr p.rootVar).trans (hρ_root hv_root_nb)
  obtain ⟨u_llbc_tr, hu_val, hm_u, hev_place⟩ := translatePlace_of_valMatches
    hstep_tr (fun ℓ => (hfind_tr ℓ).symm) hall_tr huniq_tr hall huniq hsym_tr hval
    hr hl hstrip.1 hstrip.2 hid hρ_tr_r hm_root
  have hcov_h : ∀ ℓ, (f_pool.half ℓ).isSome = Bool.true → ℓ ∈ ls_pool :=
    fun ℓ hs => hcov ℓ ((fracMap_isSome_half_nl f_pool ℓ).symm.trans hs)
  have hres_h : ∀ ℓ, S_cur.Ω.containsLoanShr ℓ → optFracIsPos (f_pool.half ℓ) :=
    fun ℓ hc => optFracIsPos_map_half (hres ℓ hc)
  have hacc := hasShrLoanAccM_of_pool (GF := GF) (γt := γt) (S_sym := S_sym) (bi := bi) (v_root := v_root)
    (dq := Iris.DFrac.own 1) (v_loc := v_llbc) (hv_root := hv_root) (f_root := fracsEnv (.var p.rootVar))
    (fl_root := loanFracsEnv (.var p.rootVar)) (P_extra := iprop(True))
    hall huniq hls hcov_h hres_h hval
  ihave Hsplit : (shrTokBag γt L S f_pool.half ls_pool ∗ shrTokBag γt L S f_pool.half ls_pool) $$ [Hpool]
  · iapply (shrTokBag_add γt L S f_pool.half f_pool.half ls_pool).mp
    rw [FracMap.half_add_half f_pool]; iexact Hpool
  icases Hsplit with ⟨Hpool_A, Hpool_B⟩
  rw [show ofSymbolicOperand (.copy p) = LLBC.Operand.copy (ofSymbolicPlace p) from rfl,
    LLBC.Iris.toRuntimeOperand_copy,
    ← show (PL.Iris.EctxItem.load (ofSymbolicPlace p).ty.sizeof).fillItem
        (toRuntimePlace env (ofSymbolicPlace p)) =
      (toRuntimePlace env (ofSymbolicPlace p)).load (ofSymbolicPlace p).ty.sizeof from rfl]
  iapply (LLBC.Iris.ltwp_bind_fillItem (.load (ofSymbolicPlace p).ty.sizeof))
  iapply (ltwp_resolvePlaceM_cps hr hacc hid he_bi) $$ Hpt Hv [Hpool_A]
  · iframe Hpool_A
  iintro %a Hfocus; dsimp only [PL.Iris.EctxItem.fillItem, PlaceFocusM]
  icases Hfocus with (⟨⟨%hr_root, %hns_vh⟩, #Hha, Hpt, Hv, Hpool_A, _⟩ |
    ⟨%ℓ_s, %q_s, %a_r, %u_pl, %hv_s, %h_loan, %w_s, %atLoan, %vh_sub,
      ⟨%hl_loan, %hS_s, %hmw, %hh_eq⟩, #Haddr_s, Hshr_s, #Hsha, Hclose_foc⟩)
  · iapply (evalOp_copy_owned_step_nl hr hl hsz hcopy huniq hid hm_u hls hcov hres hr_root hns_vh)
      $$ Hha Hpt Hv Hpool_A Hpool_B
    iintro %u_anon %vc_llbc %vs %f_x' %f_res ⟨%hsz_vc, %hlen, %hfx_sum, _⟩ #Hconc Ha Hv_copy Hpt Hv' Hpool
    ihave Hst_cur := Hclose_st $$ %f_x' %f_pool %f_res [] [Hpt Hv'] Hpool
    · ipureintro; refine ⟨fun _ => rfl, fun _ h => h, ?_⟩
      rw [FracMap.add_empty] at hfx_sum; rw [hfx_sum]
      rw [FracMap.add_assoc f_held f_res, ← FracMap.add_assoc f_res f_pool f_x',
        FracMap.add_comm f_res f_pool, FracMap.add_assoc f_pool f_res f_x']
    · iexists bi, v_llbc, hv_root; isplit; · ipureintro; exact ⟨hb, hρ_root⟩
      simp only [beq_self_eq_true, ↓reduceIte]; iframe Hpt Hv'
    ihave Hst' := OwnIntermNested.congr_env hsym' hid' hback' $$ Hst_cur
    rw [hsb_copy, List.append_nil]
    iapply HΦ $$ %u_anon %vc_llbc %vs %hu_val %f_pool %f_res
      %(fun id' => if id' == .var p.rootVar then f_x' else fracsEnv id') [] Hconc Ha Hv_copy [] Hst'
    · ipureintro; exact ⟨hsz_vc, hlen, fun _ => rfl, (translateOperandITree_copy Ω_tr p ρ_tr).trans hev_place⟩
    · dsimp only [symRawShrBagOf]; ipureintro; trivial
  · iapply (evalOp_copy_shr_step_nl
      (P_foc := iprop(((LLBC.Iris.RtLoc.block bi) ↦llbc[γt]{Iris.DFrac.own 1} v_llbc) ∗
        OwnValLoanFrac γt L S S_cur.ρ.vars (fracsEnv (.var p.rootVar)) (loanFracsEnv (.var p.rootVar))
          v_root v_llbc hv_root S_sym))
      hl hsz hcopy hall huniq hshr_bor hm_u hls hcov hres
      hl_loan hS_s hmw hh_eq) $$ Haddr_s Hshr_s Hsha [Hclose_foc] Hpool_B
    · iintro Hshr_s; icases Hclose_foc $$ Hshr_s with ⟨Hpt, Hv, Hpool_A, _⟩
      isplitr [Hpool_A]; · iframe Hpt Hv
      · iexact Hpool_A
    iintro %u_anon %vc_llbc %vs %f_pool' %f_res ⟨%hsz_vc, %hlen, %hadd_p, %hsome_p, %hpos_p⟩ #Hconc Ha Hv_copy ⟨Hpt, Hv⟩ Hpool'
    ihave Hst_cur := Hclose_st $$ %(fracsEnv (.var p.rootVar)) %f_pool' %f_res [] [Hpt Hv] Hpool'
    · ipureintro; refine ⟨hsome_p, hpos_p, ?_⟩
      rw [hadd_p, FracMap.add_assoc f_held f_res, ← FracMap.add_assoc f_res f_pool',
        FracMap.add_comm f_res f_pool', FracMap.add_assoc f_pool' f_res]
    · iexists bi, v_llbc, hv_root; isplit; · ipureintro; exact ⟨hb, hρ_root⟩
      simp only [beq_self_eq_true, ↓reduceIte]; iframe Hpt Hv
    ihave Hst' := OwnIntermNested.congr_env hsym' hid' hback' $$ Hst_cur
    rw [hsb_copy, List.append_nil]
    iapply HΦ $$ %u_anon %vc_llbc %vs %hu_val %f_pool' %f_res
      %(fun id' => if id' == .var p.rootVar then fracsEnv (.var p.rootVar) else fracsEnv id') [] Hconc Ha Hv_copy [] Hst'
    · ipureintro; exact ⟨hsz_vc, hlen, hsome_p, (translateOperandITree_copy Ω_tr p ρ_tr).trans hev_place⟩
    · dsimp only [symRawShrBagOf]; ipureintro; trivial

private theorem evalOp_move_nested_sound {γt : LLBC.ThreadId} {s : Iris.Stuckness} {E : CoPset}
    {env : PL.Iris.VarEnv} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_held qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {symBs_held : List LLBCSharp.SymId}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {S_cur : LLBCSharp.EnvStateITree Eff} {Ω' : LLBCSharp.State}
    {p : LLBCSharp.Place} {h : LLBCSharp.Hole} {u : LLBCSharp.Val}
    {Ω_tr : LLBCSharp.State} {ρ_tr : SemEnv Eff} {Φ : PL.Iris.RtVal → IProp GF}
    (hr : LLBCSharp.ResolvePlace S_cur.Ω .mov p h)
    (hl : S_cur.Ω.lookup h = some u) (hm : u.canMove = Bool.true)
    (hu : S_cur.Ω.update h (.bot p.ty) = some Ω') (hsz : u.sizeof = p.ty.sizeof)
    (hstep_tr : EnvStepRel Ω_tr S_cur.Ω)
    (hprog_tr : ∀ x, ρ_tr.getVar (.prog x) = S_cur.ρ.getVar (.prog x))
    (hsym_tr : ∀ σ, S_cur.Ω.containsSym σ → ρ_tr.getVar (.sym σ) = S_cur.ρ.getVar (.sym σ))
    (henv : EnvMatchesBMap bMap env) :
    ⊢ OwnIntermNested (GF := GF) γt E L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool f_held qTargets ls_pool symBs_held L_ext S_ext S_cur.Ω S_cur.ρ -∗
      (∀ (u_anon : LLBC.Unnamed) (v_llbc : LLBC.Val) (vs : PL.PLVal)
         (hv : DataVal) (f_pool' f_res : FracMap) (fracsEnv' : LLBCSharp.Ident → FracMap),
        ⌜v_llbc.sizeof = u.sizeof ∧ vs.length = u.sizeof ∧
          (∀ ℓ, (f_pool' ℓ).isSome = (f_pool ℓ).isSome) ∧
          translateOperandITree Ω_tr (.move p) ρ_tr = LeanDev.ITree.ITree.ret hv⌝ -∗
        LLBC.Iris.HasValConcretizes v_llbc vs -∗
        (u_anon ↦anon[γt] v_llbc) -∗
        OwnValFrac γt L S S_cur.ρ.vars f_res u v_llbc hv S_sym -∗
        symRawShrBagOf γt S_sym (valAllSymBs u) -∗
        OwnIntermNested γt E L S S_sym uMap bMap ctx fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool' (FracMap.add f_held f_res) qTargets ls_pool (symBs_held ++ valAllSymBs u)
          L_ext S_ext Ω' S_cur.ρ -∗
        Φ (.val vs)) -∗
      LLBC.Iris.LTWP γt (toRuntimeOperand env (ofSymbolicOperand (.move p))) s E Φ := by
  have hnotAbs := hole_insideAbs_false_of_root_id (ResolvePlace.root_of_ne_imm hr (by decide))
  have hnotShr_h := ResolvePlace.insideSharedValue_false_of_ne_imm hr (by decide)
  have hnotShr_vh : (holeToValHole h).insideSharedValue = false := by
    rw [holeToValHole_insideSharedValue]; exact hnotShr_h
  have hnotShr_llbc : (toLLBCValHole (holeToValHole h)).insideSharedValue = false := by
    rw [toLLBCValHole_insideSharedValue]; exact hnotShr_vh
  have hm_props := canTakeMutBor_props hm
  obtain ⟨id, vh, v_root, v_root', h_eq, hid, hv_lk, hv_upd, hΩ'⟩ := stateUpdate_hole_env hnotAbs hl hu
  have hr_root := (ResolvePlace.root_of_ne_imm hr (by decide)).symm.trans
    ((congrArg LLBCSharp.Hole.root h_eq).trans (LLBCSharp.Hole.root_append _ _))
  cases hr_root
  have hvh_eq : vh = holeToValHole h := by subst h_eq; exact (holeToValHole_append_id _ _).symm
  subst hvh_eq
  have hu_nb_val : u.isBot = false := by cases u with | bot _ => cases hm | _ => rfl
  have hv_root_nb := val_isBot_false_of_lookup hv_lk hu_nb_val
  iintro Hst HΦ
  icases OwnIntermNested.focus_var_update_preserve_shr_wand hid $$ Hst with ⟨Hx, Hsb_v, Hclose⟩
  unfold OwnIdEntry OwnVarEntry pointsToVar
  icases Hx with ⟨%bi, %v_llbc, %hv_root, ⟨%hb, %hρ_root⟩, Hpt, Hv⟩
  have he_bi := henv.lookup hb
  have hρ_r := hρ_root hv_root_nb
  have hρ_tr_r := (hprog_tr p.rootVar).trans hρ_r
  ihave %hm_root := OwnValLoanFrac.valMatchesLLBC $$ Hv
  obtain ⟨hu_val, hlu_hv, hev_place⟩ := ValMatchesLLBC.translatePlace_of_envStepRel hm_root
    hstep_tr hr (by decide) hid hl hm_props.2.2.2.1 hm_props.2.2.2.2 hρ_tr_r hρ_r hsym_tr
  rw [show ofSymbolicOperand (.move p) = LLBC.Operand.move (ofSymbolicPlace p) from rfl,
    LLBC.Iris.toRuntimeOperand_move,
    ← show (PL.Iris.EctxItem.load (ofSymbolicPlace p).ty.sizeof).fillItem
        (toRuntimePlace env (ofSymbolicPlace p)) =
      (toRuntimePlace env (ofSymbolicPlace p)).load (ofSymbolicPlace p).ty.sizeof from rfl]
  iapply (LLBC.Iris.ltwp_bind_fillItem (.load (ofSymbolicPlace p).ty.sizeof))
  iapply (ltwp_resolvePlace_owned_loanFrac hr (by decide) hid he_bi) $$ Hpt Hv
  iintro %a #Hha Hpt Hv
  dsimp only [PL.Iris.EctxItem.fillItem]
  icases OwnValLoanFrac.lookup_update_acc hv_lk hnotShr_vh $$ Hv with
    ⟨%u_llbc, %hu', %f_u, %f_ctx, %fl_u, %fl_ctx, ⟨%hlu_llbc, %hlu_hv', %hfrac, %hlfrac, _⟩, Hu, Hrestore⟩
  rw [hlu_hv] at hlu_hv'; cases hlu_hv'
  ihave %hu_out := OwnValLoanFrac.hasOuterLoan_false hm_props.1 $$ Hu
  ihave %hu_sz := OwnValLoanFrac.sizeof_eq $$ Hu
  ihave %hfl_u := OwnValLoanFrac.frac_loan_eq_empty_of_valHasNoLoanShr hm_props.2.1 $$ Hu
  subst hfl_u; rw [FracMap.empty_add] at hlfrac; subst hlfrac
  have hu_sz_place : u_llbc.sizeof = (ofSymbolicPlace p).ty.sizeof := by
    rw [hu_sz, hsz, ofSymbolicPlace_ty, toLLBCTy_ofSymbolicTy]
  obtain ⟨v_llbc', hupd_llbc⟩ := llbc_val_update_exists_of_lookup hlu_llbc (w := .bot (ofSymbolicPlace p).ty)
  iapply (LLBC.Iris.ltwp_operand_move_load (loc := .block bi) (Φ := Φ)
    hlu_llbc hu_out hupd_llbc hu_sz_place hnotShr_llbc) $$ Hha Hpt
  iintro %vs %u_anon %hlen Hpt' Ha Hconc
  ihave Hbot : OwnValLoanFrac γt L S S_cur.ρ.vars FracMap.empty FracMap.empty (.bot p.ty)
      (.bot (ofSymbolicPlace p).ty) hu_val S_sym $$ []
  · dsimp only [OwnValLoanFrac]; iexists (ofSymbolicPlace p).ty
    ipureintro; exact ⟨rfl, by rw [ofSymbolicPlace_ty, toLLBCTy_ofSymbolicTy], rfl, rfl⟩
  icases Hrestore $$ %L %S %S_cur.ρ.vars %(.bot p.ty) %(.bot (ofSymbolicPlace p).ty) %hu_val
      %FracMap.empty %FracMap.empty %v_root' [] Hbot with
    ⟨%v_llbc2, %hv_root2, ⟨%hupd_llbc2, %hupd_hv2⟩, Hv'⟩
  · ipureintro; exact ⟨hv_upd, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  rw [hupd_llbc] at hupd_llbc2; cases hupd_llbc2
  rw [dataValUpdate?_self hv_root _ hlu_hv] at hupd_hv2; cases hupd_hv2
  rw [FracMap.empty_add, FracMap.empty_add]
  have hsb_perm : (valAllSymBs v_root).Perm (valAllSymBs v_root' ++ valAllSymBs u) := by
    simpa only [valAllSymBs, List.append_nil] using valAllSymBs_lookup_update hv_lk hv_upd
  icases (symRawShrBagOf_perm hsb_perm |>.trans (symRawShrBagOf_append _ _)).mp $$ Hsb_v with ⟨Hsb_w, Hsb_u⟩
  ihave Hst' : OwnIntermNested (GF := GF) γt E L S S_sym uMap bMap ctx
      (fun id' => if id' == .var p.rootVar then f_ctx else fracsEnv id') loanFracsEnv
      fracsAbsReq fracsAbsOut f_pool (FracMap.add f_held f_u) qTargets ls_pool
      (symBs_held ++ valAllSymBs u) L_ext S_ext Ω' S_cur.ρ $$ [Hclose Hpt' Hv' Hsb_w]
  · rw [hΩ']; iapply Hclose $$ [] [Hpt' Hv'] Hsb_w
    · ipureintro
      exact ⟨val_containsLoanShr_update_of_valHasNoLoanShr hm_props.2.1 rfl hv_lk hv_upd,
        val_findSharedLoan?_update_of_valHasNoLoanShr hm_props.2.1 rfl hnotShr_vh hv_lk hv_upd,
        fun ℓ hc => val_containsLoanMut_update_of_false hv_lk hv_upd rfl hc,
        by rw [hfrac, FracMap.add_assoc], hsb_perm⟩
    · iexists bi, v_llbc', hv_root; isplit; · ipureintro; exact ⟨hb, fun _ => hρ_r⟩
      simp only [beq_self_eq_true, ↓reduceIte]; iframe Hpt' Hv'
  iapply HΦ $$ %u_anon %u_llbc %vs %hu_val %f_pool %f_u
    %(fun id' => if id' == .var p.rootVar then f_ctx else fracsEnv id') [] Hconc Ha [Hu] Hsb_u Hst'
  · ipureintro
    exact ⟨hu_sz, hlen.trans (by rw [ofSymbolicPlace_ty, toLLBCTy_ofSymbolicTy]; exact hsz.symm),
      fun _ => rfl, (translateOperandITree_move Ω_tr p ρ_tr).trans hev_place⟩
  · unfold OwnValFrac; iexists FracMap.empty; iexact Hu

theorem evalOp_nested_sound {γt : LLBC.ThreadId} {s : Iris.Stuckness} {E : CoPset}
    {env : PL.Iris.VarEnv} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {m : LLBCSharp.SymMode} {Ω_tr : LLBCSharp.State}
    (hall_tr : Ω_tr.AllUniqueAbs) (huniq_tr : Ω_tr.UniqueLoanShr) :
    ∀ {S₀ S₁ : LLBCSharp.EnvStateITree Eff} {op : LLBCSharp.Operand} {v : LLBCSharp.Val}
      {fracsEnv : LLBCSharp.Ident → FracMap} {f_pool f_held : FracMap} {symBs_held : List LLBCSharp.SymId}
      {ρ_tr : SemEnv Eff} {Φ : PL.Iris.RtVal → IProp GF},
      LLBCSharp.EvalOpEnvI m S₀ op v S₁ →
      S₀.Ω.AllUniqueAbs → S₀.Ω.UniqueLoanShr → S₀.Ω.LoanShrClean →
      State.SharedLoansBorrowsHaveLoan S₀.Ω → S₀.SemWF →
      EnvStepRel Ω_tr S₀.Ω →
      (∀ ℓ, Ω_tr.findSharedLoanVal? ℓ = S₀.Ω.findSharedLoanVal? ℓ) →
      (∀ x, ρ_tr.getVar (.prog x) = S₀.ρ.getVar (.prog x)) →
      (∀ σ, S₀.Ω.containsSym σ → ρ_tr.getVar (.sym σ) = S₀.ρ.getVar (.sym σ)) →
      EnvMatchesBMap bMap env →
      ⊢ OwnIntermNested (GF := GF) γt E L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool f_held qTargets ls_pool symBs_held L_ext S_ext S₀.Ω S₀.ρ -∗
        (∀ (u_anon : LLBC.Unnamed) (v_llbc : LLBC.Val) (vs : PL.PLVal)
           (hv : DataVal) (f_pool' f_res : FracMap) (fracsEnv' : LLBCSharp.Ident → FracMap),
          ⌜v_llbc.sizeof = v.sizeof ∧ vs.length = v.sizeof ∧
            (∀ ℓ, (f_pool' ℓ).isSome = (f_pool ℓ).isSome) ∧
            translateOperandITree Ω_tr op ρ_tr = LeanDev.ITree.ITree.ret hv⌝ -∗
          LLBC.Iris.HasValConcretizes v_llbc vs -∗
          (u_anon ↦anon[γt] v_llbc) -∗
          OwnValFrac γt L S S₁.ρ.vars f_res v v_llbc hv S_sym -∗
          symRawShrBagOf γt S_sym (valAllSymBs v) -∗
          OwnIntermNested γt E L S S_sym uMap bMap ctx fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
            f_pool' (FracMap.add f_held f_res) qTargets ls_pool (symBs_held ++ valAllSymBs v)
            L_ext S_ext S₁.Ω S₁.ρ -∗
          Φ (.val vs)) -∗
        LLBC.Iris.LTWP γt (toRuntimeOperand env (ofSymbolicOperand op)) s E Φ := by
  intro S₀ S₁ op v fracsEnv f_pool f_held symBs_held ρ_tr Φ heval hall huniq hclean hshr_bor hwf
    hstep_tr hfind_tr hprog_tr hsym_tr henv
  induction heval generalizing fracsEnv f_pool f_held symBs_held ρ_tr Φ with
  | @const S_cur l =>
    iintro Hst HΦ
    iapply LLBC.Iris.ltwp_LUpd
    rw [show ofSymbolicOperand (.lit l) = LLBC.Operand.lit (ofSymbolicLit l) from rfl, toLLBCLit_ofSymbolicLit]
    iapply LLBC.Iris.ltwp_operand_lit; iintro Hconc
    imod (llbcThread_alloc_anon_copy_lit (γt := γt) (E := E) (toLLBCLit l)) with ⟨%u_anon, Ha⟩
    have hev_itree : translateOperandITree Ω_tr (.lit l) ρ_tr =
        LeanDev.ITree.ITree.ret (.lit (toLLBCLit l)) := by cases l <;> rfl
    ihave Hvf : OwnValFrac γt L S S_cur.ρ.vars FracMap.empty (.lit l) (.lit (toLLBCLit l)) (.lit (toLLBCLit l)) S_sym $$ []
    · iapply OwnValFrac.of_lit
    ihave Hst' : OwnIntermNested (GF := GF) γt E L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool (FracMap.add f_held FracMap.empty) qTargets ls_pool
        (symBs_held ++ valAllSymBs (.lit l)) L_ext S_ext S_cur.Ω S_cur.ρ $$ [Hst]
    · dsimp only [valAllSymBs]; rw [FracMap.add_empty, List.append_nil]; iexact Hst
    iapply LLBC.Iris.LUpd_intro
    iapply HΦ $$ %u_anon %(.lit (toLLBCLit l)) %([.lit (PL.compileLit (toLLBCLit l))]) %(.lit (toLLBCLit l))
      %f_pool %FracMap.empty %fracsEnv [] Hconc Ha Hvf [] Hst'
    · ipureintro; exact ⟨rfl, rfl, fun _ => rfl, hev_itree⟩
    · simp only [valAllSymBs, symRawShrBagOf]; ipureintro; trivial
  | move hr hl hm hu hsz =>
    dsimp only [LLBCSharp.EnvStateITree.stepTo]
    exact evalOp_move_nested_sound hr hl hm hu hsz hstep_tr hprog_tr hsym_tr henv
  | copy hrd hcopy =>
    exact evalOp_copy_nested_sound hrd hcopy hall_tr huniq_tr hall huniq hshr_bor hwf
      hstep_tr hfind_tr hprog_tr hsym_tr henv
  | @sumLeft _ S_next op_sub τ₁ v_sub hev_op ih =>
    iintro Hst HΦ
    rw [show ofSymbolicOperand (.left op_sub τ₁) = (ofSymbolicOperand op_sub).left (ofSymbolicTy τ₁) from rfl]
    iapply LLBC.Iris.ltwp_LUpd; iapply LLBC.Iris.ltwp_operand_left
    iapply (ih hall huniq hclean hshr_bor hwf hstep_tr hfind_tr hprog_tr hsym_tr) $$ Hst
    iintro %u_anon %v_llbc %vs₀ %hv %f_pool' %f_res %fracsEnv' ⟨%hsz_l0, _, %hsome_p, %hev_itree⟩ Hconc Ha Hvf Hsb Hst'
    iexists v_llbc, vs₀
    isplit; · ipureintro; exact ⟨rfl, hsz_l0.trans (EvalOpEnv.sizeof_eq_compileOperand hev_op)⟩
    isplitl [Hconc]; · iexact Hconc
    iintro Hconc_l
    imod (llbcThread_anon_left (γt := γt) (E := E) (ofSymbolicTy τ₁)) $$ Ha with ⟨%u_l, Ha_l⟩
    ihave %hlen_l := hasValConcretizes_length_eq (.left v_llbc (ofSymbolicTy τ₁)) _ $$ Hconc_l
    have hsz_l : (LLBC.Val.left v_llbc (ofSymbolicTy τ₁)).sizeof = (LLBCSharp.Val.left v_sub τ₁).sizeof := by
      change 1 + max v_llbc.sizeof (ofSymbolicTy τ₁).sizeof = 1 + max v_sub.sizeof τ₁.sizeof
      rw [hsz_l0, toLLBCTy_ofSymbolicTy]
    ihave Hvf_l : OwnValFrac γt L S S_next.ρ.vars f_res (.left v_sub τ₁) (.left v_llbc (ofSymbolicTy τ₁)) (.inl hv) S_sym $$ [Hvf]
    · irevert Hvf; unfold OwnValFrac; iintro ⟨%fl, H⟩; iexists fl
      dsimp only [OwnValLoanFrac]; iexists v_llbc, ofSymbolicTy τ₁, hv
      isplit; · ipureintro; exact ⟨rfl, toLLBCTy_ofSymbolicTy τ₁, rfl⟩
      · iexact H
    iapply LLBC.Iris.LUpd_intro; dsimp only [valAllSymBs]
    iapply HΦ $$ %u_l %(.left v_llbc (ofSymbolicTy τ₁))
      %(.false :: (vs₀ ++ (PL.compileOperand (ofSymbolicOperand op_sub)).sumPad (ofSymbolicTy τ₁).sizeof))
      %(.inl hv) %f_pool' %f_res %fracsEnv' [] Hconc_l Ha_l Hvf_l Hsb Hst'
    ipureintro; exact ⟨hsz_l, hlen_l.trans hsz_l, hsome_p, translateOperandITree_left _ _ _ _ hev_itree⟩
  | @sumRight _ S_next op_sub τ₀ v_sub hev_op ih =>
    iintro Hst HΦ
    rw [show ofSymbolicOperand (.right op_sub τ₀) = (ofSymbolicOperand op_sub).right (ofSymbolicTy τ₀) from rfl]
    iapply LLBC.Iris.ltwp_LUpd; iapply LLBC.Iris.ltwp_operand_right
    iapply (ih hall huniq hclean hshr_bor hwf hstep_tr hfind_tr hprog_tr hsym_tr) $$ Hst
    iintro %u_anon %v_llbc %vs₀ %hv %f_pool' %f_res %fracsEnv' ⟨%hsz_r0, _, %hsome_p, %hev_itree⟩ Hconc Ha Hvf Hsb Hst'
    iexists v_llbc, vs₀
    isplit; · ipureintro; exact ⟨rfl, hsz_r0.trans (EvalOpEnv.sizeof_eq_compileOperand hev_op)⟩
    isplitl [Hconc]; · iexact Hconc
    iintro Hconc_r
    imod (llbcThread_anon_right (γt := γt) (E := E) (ofSymbolicTy τ₀)) $$ Ha with ⟨%u_r, Ha_r⟩
    ihave %hlen_r := hasValConcretizes_length_eq (.right v_llbc (ofSymbolicTy τ₀)) _ $$ Hconc_r
    have hsz_r : (LLBC.Val.right v_llbc (ofSymbolicTy τ₀)).sizeof = (LLBCSharp.Val.right v_sub τ₀).sizeof := by
      change 1 + max (ofSymbolicTy τ₀).sizeof v_llbc.sizeof = 1 + max τ₀.sizeof v_sub.sizeof
      rw [hsz_r0, toLLBCTy_ofSymbolicTy]
    ihave Hvf_r : OwnValFrac γt L S S_next.ρ.vars f_res (.right v_sub τ₀) (.right v_llbc (ofSymbolicTy τ₀)) (.inr hv) S_sym $$ [Hvf]
    · irevert Hvf; unfold OwnValFrac; iintro ⟨%fl, H⟩; iexists fl
      dsimp only [OwnValLoanFrac]; iexists v_llbc, ofSymbolicTy τ₀, hv
      isplit; · ipureintro; exact ⟨rfl, toLLBCTy_ofSymbolicTy τ₀, rfl⟩
      · iexact H
    iapply LLBC.Iris.LUpd_intro; dsimp only [valAllSymBs]
    iapply HΦ $$ %u_r %(.right v_llbc (ofSymbolicTy τ₀))
      %(.true :: (vs₀ ++ (PL.compileOperand (ofSymbolicOperand op_sub)).sumPad (ofSymbolicTy τ₀).sizeof))
      %(.inr hv) %f_pool' %f_res %fracsEnv' [] Hconc_r Ha_r Hvf_r Hsb Hst'
    ipureintro; exact ⟨hsz_r, hlen_r.trans hsz_r, hsome_p, translateOperandITree_right _ _ _ _ hev_itree⟩
  | @pair S_a S_b S_c op₀ op₁ v₀ v₁ h₀ h₁ hdisj ih₀ ih₁ =>
    have h₀_op := h₀.toEvalOp
    have h₀_rel := EvalOpEnvI.envStepRel_and_abs h₀
    have hall₁ : S_b.Ω.AllUniqueAbs := by unfold LLBCSharp.State.AllUniqueAbs; rw [h₀_rel.2]; exact hall
    obtain ⟨huniq₁, hclean₁, hf₀⟩ := h₀_op.preserves_loanShr hall huniq hclean
    have hshr_bor₁ := EvalOp.preserves_sharedLoansBorrowsHaveLoan h₀_op hall huniq hclean hshr_bor
    have hwf₁ := h₀.preserves_semWF hwf
    have hstep₁ := EnvStepRel.trans hstep_tr h₀_rel.1
    have hfind₁ : ∀ ℓ, Ω_tr.findSharedLoanVal? ℓ = S_b.Ω.findSharedLoanVal? ℓ :=
      fun ℓ => (hfind_tr ℓ).trans (hf₀ ℓ).symm
    have hprog₁ : ∀ x, ρ_tr.getVar (.prog x) = S_b.ρ.getVar (.prog x) := fun x =>
      (hprog_tr x).trans (EvalOpEnvI.lookup?_eq_of_ne_sym h₀ (fun σ => identKey_ne_sym (.var x) σ)).symm
    have hsym₁ : ∀ σ, S_b.Ω.containsSym σ → ρ_tr.getVar (.sym σ) = S_b.ρ.getVar (.sym σ) := fun σ hcon =>
      (hsym_tr σ (EvalOpEnvI.containsSym_mono_rev h₀ hcon)).trans
        (EvalOpEnvI.lookup?_symVar_eq_of_containsSym h₀ (EvalOpEnvI.containsSym_mono_rev h₀ hcon)).symm
    iintro Hst HΦ
    rw [show ofSymbolicOperand (.pair op₀ op₁) = (ofSymbolicOperand op₀).pair (ofSymbolicOperand op₁) from rfl]
    iapply LLBC.Iris.ltwp_LUpd; iapply LLBC.Iris.ltwp_operand_pair
    iapply (ih₀ hall huniq hclean hshr_bor hwf hstep_tr hfind_tr hprog_tr hsym_tr) $$ Hst
    iintro %u₀ %v₀_llbc %vs₀ %hv₀ %f_pool₁ %f₀ %fracsEnv₁ ⟨%hsz₀, _, %hsome₀, %hev₀⟩ Hconc₀ Ha₀ Hvf₀ Hsb₀ Hst₁
    iexists v₀_llbc, vs₀; isplit; · ipureintro; rfl
    isplitl [Hconc₀]; · iexact Hconc₀
    iapply (ih₁ hall₁ huniq₁ hclean₁ hshr_bor₁ hwf₁ hstep₁ hfind₁ hprog₁ hsym₁) $$ Hst₁
    iintro %u₁ %v₁_llbc %vs₁ %hv₁ %f_pool₂ %f₁ %fracsEnv₂ ⟨%hsz₁, _, %hsome₁, %hev₁⟩ Hconc₁ Ha₁ Hvf₁ Hsb₁ Hst₂
    iexists v₁_llbc, vs₁; isplit; · ipureintro; rfl
    isplitl [Hconc₁]; · iexact Hconc₁
    iintro Hconc_p
    imod (llbcThread_anon_pair (γt := γt) (E := E)) $$ Ha₀ Ha₁ with ⟨%u_p, Ha_p⟩
    ihave %hlen_p := hasValConcretizes_length_eq (.pair v₀_llbc v₁_llbc) (vs₀ ++ vs₁) $$ Hconc_p
    ihave Hvf₀ := OwnValFrac.congr_env (fun σ hc => (EvalOpEnvI.pair_sym_stable h₁ hdisj hc).symm) $$ Hvf₀
    have hsz_p : (LLBC.Val.pair v₀_llbc v₁_llbc).sizeof = (LLBCSharp.Val.pair v₀ v₁).sizeof := by
      change v₀_llbc.sizeof + v₁_llbc.sizeof = v₀.sizeof + v₁.sizeof; rw [hsz₀, hsz₁]
    ihave Hvf_p : OwnValFrac γt L S S_c.ρ.vars (f₀.add f₁) (.pair v₀ v₁) (.pair v₀_llbc v₁_llbc) (.pair hv₀ hv₁) S_sym
        $$ [Hvf₀ Hvf₁]
    · irevert Hvf₀ Hvf₁; unfold OwnValFrac; iintro ⟨%fl₀, H₀⟩ ⟨%fl₁, H₁⟩; iexists (fl₀.add fl₁)
      dsimp only [OwnValLoanFrac]; iexists v₀_llbc, v₁_llbc, hv₀, hv₁, f₀, f₁, fl₀, fl₁
      isplit; · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
      iframe H₀ H₁
    ihave Hsb_p : symRawShrBagOf γt S_sym (valAllSymBs (.pair v₀ v₁)) $$ [Hsb₀ Hsb₁]
    · dsimp only [valAllSymBs]; iapply (symRawShrBagOf_append _ _).mpr; iframe Hsb₀ Hsb₁
    ihave Hst₂' : OwnIntermNested (GF := GF) γt E L S S_sym uMap bMap ctx fracsEnv₂ loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool₂ (FracMap.add f_held (f₀.add f₁)) qTargets ls_pool
        (symBs_held ++ valAllSymBs (.pair v₀ v₁)) L_ext S_ext S_c.Ω S_c.ρ $$ [Hst₂]
    · rw [← FracMap.add_assoc]; dsimp only [valAllSymBs]; rw [← List.append_assoc]; iexact Hst₂
    iapply LLBC.Iris.LUpd_intro
    iapply HΦ $$ %u_p %(.pair v₀_llbc v₁_llbc) %(vs₀ ++ vs₁) %(.pair hv₀ hv₁)
      %f_pool₂ %(f₀.add f₁) %fracsEnv₂ [] Hconc_p Ha_p Hvf_p Hsb_p Hst₂'
    ipureintro; exact ⟨hsz_p, hlen_p.trans hsz_p, fun ℓ => (hsome₁ ℓ).trans (hsome₀ ℓ),
      translateOperandITree_pair _ _ _ _ hev₀ hev₁⟩

theorem evalArgs_nested_sound {γt : LLBC.ThreadId} {s : Iris.Stuckness} {E : CoPset}
    {env : PL.Iris.VarEnv} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {m : LLBCSharp.SymMode} {Ω_tr : LLBCSharp.State} {fnName : LLBCSharp.FunName}
    {Φ : PL.Iris.RtVal → IProp GF}
    (henv : EnvMatchesBMap bMap env)
    (hall_tr : Ω_tr.AllUniqueAbs) (huniq_tr : Ω_tr.UniqueLoanShr) :
    ∀ {S_cur S_fin : LLBCSharp.EnvStateITree Eff} {ops : List LLBCSharp.Operand} {vs : List LLBCSharp.Val}
      {fracsEnv : LLBCSharp.Ident → FracMap} {f_pool f_held : FracMap} {symBs_held : List LLBCSharp.SymId}
      {ρ_tr : SemEnv Eff} {before : List PL.PLVal},
      LLBCSharp.EvalArgsEnvI m S_cur ops vs S_fin →
      S_cur.Ω.AllUniqueAbs → S_cur.Ω.UniqueLoanShr → S_cur.Ω.LoanShrClean →
      State.SharedLoansBorrowsHaveLoan S_cur.Ω → S_cur.SemWF →
      EnvStepRel Ω_tr S_cur.Ω →
      (∀ ℓ, Ω_tr.findSharedLoanVal? ℓ = S_cur.Ω.findSharedLoanVal? ℓ) →
      (∀ x, ρ_tr.getVar (.prog x) = S_cur.ρ.getVar (.prog x)) →
      (∀ σ, S_cur.Ω.containsSym σ → ρ_tr.getVar (.sym σ) = S_cur.ρ.getVar (.sym σ)) →
      OwnIntermNested (GF := GF) γt E L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool f_held qTargets ls_pool symBs_held L_ext S_ext S_cur.Ω S_cur.ρ -∗
      (∀ (arg_llbcs : List LLBC.Val) (arg_hvs : List DataVal)
         (arg_pls : List PL.PLVal) (u_anons : List LLBC.Unnamed) (arg_fs : List FracMap)
         (f_pool' : FracMap) (fracsEnv' : LLBCSharp.Ident → FracMap),
        ⌜arg_llbcs.length = vs.length ∧ arg_hvs.length = vs.length ∧
          arg_pls.length = vs.length ∧ u_anons.length = vs.length ∧ arg_fs.length = vs.length ∧
          (∀ ℓ, (f_pool' ℓ).isSome = (f_pool ℓ).isSome) ∧
          List.Forall₂ (fun op hv =>
            translateOperandITree Ω_tr op ρ_tr = LeanDev.ITree.ITree.ret hv) ops arg_hvs⌝ -∗
        ([∗list] p ∈ vs.zip (arg_fs.zip (arg_llbcs.zip (arg_hvs.zip (arg_pls.zip u_anons)))),
          LLBC.Iris.HasValConcretizes p.2.2.1 p.2.2.2.2.1 ∗
          (p.2.2.2.2.2 ↦anon[γt] p.2.2.1) ∗
          symRawShrBagOf γt S_sym (valAllSymBs p.1) ∗
          (∃ ρ_arg, OwnValFrac γt L S ρ_arg p.2.1 p.1 p.2.2.1 p.2.2.2.1 S_sym)) -∗
        OwnIntermNested γt E L S S_sym uMap bMap ctx fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool' (arg_fs.foldl FracMap.add f_held) qTargets ls_pool
          (symBs_held ++ vs.flatMap valAllSymBs) L_ext S_ext S_fin.Ω S_fin.ρ -∗
        LLBC.Iris.LTWP γt (PL.Iris.Expr.call fnName (PL.Iris.EctxItem.valExprs (before ++ arg_pls))) s E Φ) -∗
      CallArgsLTWP (s := s) (E := E) γt fnName Φ before
        (ops.map (LLBC.Iris.toRuntimeOperand env ∘ ofSymbolicOperand)) := by
  intro S_cur S_fin ops vs fracsEnv f_pool f_held symBs_held ρ_tr before heval hall huniq hclean hshr_bor
    hwf hstep_tr hfind_tr hprog_tr hsym_tr
  induction heval generalizing fracsEnv f_pool f_held symBs_held before with
  | nil S_e =>
    simp only [List.map_nil]; dsimp only [CallArgsLTWP]
    iintro Hst Hcont
    ihave Hcall := Hcont $$ %([] : List LLBC.Val) %([] : List DataVal) %([] : List PL.PLVal)
      %([] : List LLBC.Unnamed) %([] : List FracMap) %f_pool %fracsEnv
    irevert Hcall; dsimp only [List.foldl]; rw [List.flatMap_nil, List.append_nil, List.append_nil]; iintro Hcall
    iapply Hcall $$ [] [] Hst
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, .nil⟩
    · simp; ipureintro; trivial
  | @cons S_a S_b S_c op ops' v vs' he₀ hrest ih =>
    simp only [List.map_cons, Function.comp_apply]; dsimp only [CallArgsLTWP]
    iintro Hst Hcont
    iapply (evalOp_nested_sound hall_tr huniq_tr he₀ hall huniq hclean hshr_bor hwf
      hstep_tr hfind_tr hprog_tr hsym_tr henv) $$ Hst
    iintro %u_anon %v_llbc %vs_pl %hv %f_pool₁ %f_res %fracsEnv₁ ⟨%hsz, %hv_len, %hsome₀, %hev_hv⟩
      #Hconc Hanon Hvf Hsb Hst₁
    iexists vs_pl; isplitl []; · ipureintro; rfl
    have he₀_op := he₀.toEvalOp
    have he₀_rel := EvalOpEnvI.envStepRel_and_abs he₀
    have hall₁ : S_b.Ω.AllUniqueAbs := by unfold LLBCSharp.State.AllUniqueAbs; rw [he₀_rel.2]; exact hall
    obtain ⟨huniq₁, hclean₁, hf₀⟩ := he₀_op.preserves_loanShr hall huniq hclean
    have hshr_bor₁ := EvalOp.preserves_sharedLoansBorrowsHaveLoan he₀_op hall huniq hclean hshr_bor
    have hwf₁ := he₀.preserves_semWF hwf
    have hstep₁ := EnvStepRel.trans hstep_tr he₀_rel.1
    have hfind₁ : ∀ ℓ, Ω_tr.findSharedLoanVal? ℓ = S_b.Ω.findSharedLoanVal? ℓ :=
      fun ℓ => (hfind_tr ℓ).trans (hf₀ ℓ).symm
    have hprog₁ : ∀ x, ρ_tr.getVar (.prog x) = S_b.ρ.getVar (.prog x) := fun x =>
      (hprog_tr x).trans (EvalOpEnvI.lookup?_eq_of_ne_sym he₀ (fun σ => identKey_ne_sym (.var x) σ)).symm
    have hsym₁ : ∀ σ, S_b.Ω.containsSym σ → ρ_tr.getVar (.sym σ) = S_b.ρ.getVar (.sym σ) := fun σ hcon =>
      (hsym_tr σ (EvalOpEnvI.containsSym_mono_rev he₀ hcon)).trans
        (EvalOpEnvI.lookup?_symVar_eq_of_containsSym he₀ (EvalOpEnvI.containsSym_mono_rev he₀ hcon)).symm
    iapply (ih hall₁ huniq₁ hclean₁ hshr_bor₁ hwf₁ hstep₁ hfind₁ hprog₁ hsym₁) $$ Hst₁
    iintro %r_llbcs %r_hvs %r_pls %r_anons %r_fs %f_pool₂ %fracsEnv_fin
      ⟨%hl1, %hl2, %hl3, %hl4, %hl5, %hsome₁, %hfa_op⟩ Hlist Hst_fin
    have heq_b : (before ++ [vs_pl]) ++ r_pls = before ++ vs_pl :: r_pls := by simp
    rw [heq_b]
    ihave Hres := Hcont $$ %(v_llbc :: r_llbcs) %(hv :: r_hvs) %(vs_pl :: r_pls)
      %(u_anon :: r_anons) %(f_res :: r_fs) %f_pool₂ %fracsEnv_fin
    irevert Hres; dsimp only [List.foldl]; rw [List.flatMap_cons, ← List.append_assoc]; iintro Hres
    iapply Hres $$ [] [Hanon Hvf Hsb Hlist] Hst_fin
    · ipureintro; exact ⟨by simp [hl1], by simp [hl2], by simp [hl3], by simp [hl4],
        by simp [hl5], fun ℓ => (hsome₁ ℓ).trans (hsome₀ ℓ), .cons hev_hv hfa_op⟩
    · simp only [List.zip_cons_cons]
      isplitl [Hanon Hvf Hsb]
      · isplitl []; · iexact Hconc
        isplitl [Hanon]; · iexact Hanon
        isplitl [Hsb]; · iexact Hsb
        · iexists S_b.ρ.vars; iexact Hvf
      · iexact Hlist

theorem evalArgs_lwp_nested_sound {γt : LLBC.ThreadId} {s : Iris.Stuckness} {E : CoPset}
    {env : PL.Iris.VarEnv} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {m : LLBCSharp.SymMode} {Ω_tr : LLBCSharp.State} {fnName : LLBCSharp.FunName}
    {Φ : PL.Iris.RtVal → IProp GF}
    (henv : EnvMatchesBMap bMap env)
    (hall_tr : Ω_tr.AllUniqueAbs) (huniq_tr : Ω_tr.UniqueLoanShr) :
    ∀ {S_cur S_fin : LLBCSharp.EnvStateITree Eff} {ops : List LLBCSharp.Operand} {vs : List LLBCSharp.Val}
      {fracsEnv : LLBCSharp.Ident → FracMap} {f_pool f_held : FracMap} {symBs_held : List LLBCSharp.SymId}
      {ρ_tr : SemEnv Eff} {before : List PL.PLVal},
      LLBCSharp.EvalArgsEnvI m S_cur ops vs S_fin →
      S_cur.Ω.AllUniqueAbs → S_cur.Ω.UniqueLoanShr → S_cur.Ω.LoanShrClean →
      State.SharedLoansBorrowsHaveLoan S_cur.Ω → S_cur.SemWF →
      EnvStepRel Ω_tr S_cur.Ω →
      (∀ ℓ, Ω_tr.findSharedLoanVal? ℓ = S_cur.Ω.findSharedLoanVal? ℓ) →
      (∀ x, ρ_tr.getVar (.prog x) = S_cur.ρ.getVar (.prog x)) →
      (∀ σ, S_cur.Ω.containsSym σ → ρ_tr.getVar (.sym σ) = S_cur.ρ.getVar (.sym σ)) →
      OwnIntermNested (GF := GF) γt E L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool f_held qTargets ls_pool symBs_held L_ext S_ext S_cur.Ω S_cur.ρ -∗
      (∀ (arg_llbcs : List LLBC.Val) (arg_hvs : List DataVal)
         (arg_pls : List PL.PLVal) (u_anons : List LLBC.Unnamed) (arg_fs : List FracMap)
         (f_pool' : FracMap) (fracsEnv' : LLBCSharp.Ident → FracMap),
        ⌜arg_llbcs.length = vs.length ∧ arg_hvs.length = vs.length ∧
          arg_pls.length = vs.length ∧ u_anons.length = vs.length ∧ arg_fs.length = vs.length ∧
          (∀ ℓ, (f_pool' ℓ).isSome = (f_pool ℓ).isSome) ∧
          List.Forall₂ (fun op hv =>
            translateOperandITree Ω_tr op ρ_tr = LeanDev.ITree.ITree.ret hv) ops arg_hvs⌝ -∗
        ([∗list] p ∈ vs.zip (arg_fs.zip (arg_llbcs.zip (arg_hvs.zip (arg_pls.zip u_anons)))),
          LLBC.Iris.HasValConcretizes p.2.2.1 p.2.2.2.2.1 ∗
          (p.2.2.2.2.2 ↦anon[γt] p.2.2.1) ∗
          symRawShrBagOf γt S_sym (valAllSymBs p.1) ∗
          (∃ ρ_arg, OwnValFrac γt L S ρ_arg p.2.1 p.1 p.2.2.1 p.2.2.2.1 S_sym)) -∗
        OwnIntermNested γt E L S S_sym uMap bMap ctx fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool' (arg_fs.foldl FracMap.add f_held) qTargets ls_pool
          (symBs_held ++ vs.flatMap valAllSymBs) L_ext S_ext S_fin.Ω S_fin.ρ -∗
        LLBC.Iris.LWP γt (PL.Iris.Expr.call fnName (PL.Iris.EctxItem.valExprs (before ++ arg_pls))) s E Φ) -∗
      CallArgsLWP (s := s) (E := E) γt fnName Φ before
        (ops.map (LLBC.Iris.toRuntimeOperand env ∘ ofSymbolicOperand)) := by
  intro S_cur S_fin ops vs fracsEnv f_pool f_held symBs_held ρ_tr before heval hall huniq hclean hshr_bor
    hwf hstep_tr hfind_tr hprog_tr hsym_tr
  induction heval generalizing fracsEnv f_pool f_held symBs_held before with
  | nil S_e =>
    simp only [List.map_nil]; dsimp only [CallArgsLWP]
    iintro Hst Hcont
    ihave Hcall := Hcont $$ %([] : List LLBC.Val) %([] : List DataVal) %([] : List PL.PLVal)
      %([] : List LLBC.Unnamed) %([] : List FracMap) %f_pool %fracsEnv
    irevert Hcall; dsimp only [List.foldl]; rw [List.flatMap_nil, List.append_nil, List.append_nil]; iintro Hcall
    iapply Hcall $$ [] [] Hst
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, .nil⟩
    · simp; ipureintro; trivial
  | @cons S_a S_b S_c op ops' v vs' he₀ hrest ih =>
    simp only [List.map_cons, Function.comp_apply]; dsimp only [CallArgsLWP]
    iintro Hst Hcont
    iapply LLBC.Iris.ltwp_to_lwp
    iapply (evalOp_nested_sound hall_tr huniq_tr he₀ hall huniq hclean hshr_bor hwf
      hstep_tr hfind_tr hprog_tr hsym_tr henv) $$ Hst
    iintro %u_anon %v_llbc %vs_pl %hv %f_pool₁ %f_res %fracsEnv₁ ⟨%hsz, %hv_len, %hsome₀, %hev_hv⟩
      #Hconc Hanon Hvf Hsb Hst₁
    iexists vs_pl; isplitl []; · ipureintro; rfl
    have he₀_op := he₀.toEvalOp
    have he₀_rel := EvalOpEnvI.envStepRel_and_abs he₀
    have hall₁ : S_b.Ω.AllUniqueAbs := by unfold LLBCSharp.State.AllUniqueAbs; rw [he₀_rel.2]; exact hall
    obtain ⟨huniq₁, hclean₁, hf₀⟩ := he₀_op.preserves_loanShr hall huniq hclean
    have hshr_bor₁ := EvalOp.preserves_sharedLoansBorrowsHaveLoan he₀_op hall huniq hclean hshr_bor
    have hwf₁ := he₀.preserves_semWF hwf
    have hstep₁ := EnvStepRel.trans hstep_tr he₀_rel.1
    have hfind₁ : ∀ ℓ, Ω_tr.findSharedLoanVal? ℓ = S_b.Ω.findSharedLoanVal? ℓ :=
      fun ℓ => (hfind_tr ℓ).trans (hf₀ ℓ).symm
    have hprog₁ : ∀ x, ρ_tr.getVar (.prog x) = S_b.ρ.getVar (.prog x) := fun x =>
      (hprog_tr x).trans (EvalOpEnvI.lookup?_eq_of_ne_sym he₀ (fun σ => identKey_ne_sym (.var x) σ)).symm
    have hsym₁ : ∀ σ, S_b.Ω.containsSym σ → ρ_tr.getVar (.sym σ) = S_b.ρ.getVar (.sym σ) := fun σ hcon =>
      (hsym_tr σ (EvalOpEnvI.containsSym_mono_rev he₀ hcon)).trans
        (EvalOpEnvI.lookup?_symVar_eq_of_containsSym he₀ (EvalOpEnvI.containsSym_mono_rev he₀ hcon)).symm
    iapply (ih hall₁ huniq₁ hclean₁ hshr_bor₁ hwf₁ hstep₁ hfind₁ hprog₁ hsym₁) $$ Hst₁
    iintro %r_llbcs %r_hvs %r_pls %r_anons %r_fs %f_pool₂ %fracsEnv_fin
      ⟨%hl1, %hl2, %hl3, %hl4, %hl5, %hsome₁, %hfa_op⟩ Hlist Hst_fin
    have heq_b : (before ++ [vs_pl]) ++ r_pls = before ++ vs_pl :: r_pls := by simp
    rw [heq_b]
    ihave Hres := Hcont $$ %(v_llbc :: r_llbcs) %(hv :: r_hvs) %(vs_pl :: r_pls)
      %(u_anon :: r_anons) %(f_res :: r_fs) %f_pool₂ %fracsEnv_fin
    irevert Hres; dsimp only [List.foldl]; rw [List.flatMap_cons, ← List.append_assoc]; iintro Hres
    iapply Hres $$ [] [Hanon Hvf Hsb Hlist] Hst_fin
    · ipureintro; exact ⟨by simp [hl1], by simp [hl2], by simp [hl3], by simp [hl4],
        by simp [hl5], fun ℓ => (hsome₁ ℓ).trans (hsome₀ ℓ), .cons hev_hv hfa_op⟩
    · simp only [List.zip_cons_cons]
      isplitl [Hanon Hvf Hsb]
      · isplitl []; · iexact Hconc
        isplitl [Hanon]; · iexact Hanon
        isplitl [Hsb]; · iexact Hsb
        · iexists S_b.ρ.vars; iexact Hvf
      · iexact Hlist

end EvalOpArgsNested

section AssignFinishAndWF

open LeanDev.LLBC.Iris

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

private theorem val_containsSym_of_lookup_nl {v u : LLBCSharp.Val} {σ : LLBCSharp.SymId} :
    ∀ (vh : LLBCSharp.ValHole), v.lookup vh = some u → u.containsSym σ = true → v.containsSym σ = true
  | .here, hl, hc => by
    simp only [LLBCSharp.Val.lookup] at hl; cases hl; exact hc
  | .step vh δ, hl, hc => by
    cases δ <;> simp only [LLBCSharp.Val.lookup] at hl
    all_goals
      cases hup : v.lookup vh with
      | none => rw [hup] at hl; cases hl
      | some w =>
        rw [hup] at hl
        refine val_containsSym_of_lookup_nl vh hup ?_
        cases w <;> simp at hl
        all_goals try (subst hl; simp [LLBCSharp.Val.containsSym, hc])

private theorem val_containsSym_update_nl {σ : LLBCSharp.SymId} :
    ∀ {vh : LLBCSharp.ValHole} {v w v' : LLBCSharp.Val},
      v.update vh w = some v' → v'.containsSym σ = true →
      v.containsSym σ = true ∨ w.containsSym σ = true
  | .here, _, _, _, hupd, hc => by
    simp only [LLBCSharp.Val.update, Option.some.injEq] at hupd
    subst hupd; exact Or.inr hc
  | .step vh δ, v, w, v', hupd, hc => by
    cases δ with
    | fst =>
      dsimp only [LLBCSharp.Val.update] at hupd; split at hupd <;> try cases hupd
      rename_i v₀ v₁ hlk
      rcases val_containsSym_update_nl hupd hc with hv | hpw
      · exact Or.inl hv
      · simp only [LLBCSharp.Val.containsSym, Bool.or_eq_true] at hpw
        rcases hpw with hw | hv₁
        · exact Or.inr hw
        · exact Or.inl (val_containsSym_of_lookup_nl vh hlk (by simp [LLBCSharp.Val.containsSym, hv₁]))
    | snd =>
      dsimp only [LLBCSharp.Val.update] at hupd; split at hupd <;> try cases hupd
      rename_i v₀ v₁ hlk
      rcases val_containsSym_update_nl hupd hc with hv | hpw
      · exact Or.inl hv
      · simp only [LLBCSharp.Val.containsSym, Bool.or_eq_true] at hpw
        rcases hpw with hv₀ | hw
        · exact Or.inl (val_containsSym_of_lookup_nl vh hlk (by simp [LLBCSharp.Val.containsSym, hv₀]))
        · exact Or.inr hw
    | left =>
      dsimp only [LLBCSharp.Val.update] at hupd; split at hupd <;> try cases hupd
      simpa [LLBCSharp.Val.containsSym] using val_containsSym_update_nl hupd hc
    | right =>
      dsimp only [LLBCSharp.Val.update] at hupd; split at hupd <;> try cases hupd
      simpa [LLBCSharp.Val.containsSym] using val_containsSym_update_nl hupd hc
    | borrowMut =>
      dsimp only [LLBCSharp.Val.update] at hupd; split at hupd <;> try cases hupd
      simpa [LLBCSharp.Val.containsSym] using val_containsSym_update_nl hupd hc
    | loanShr =>
      dsimp only [LLBCSharp.Val.update] at hupd; split at hupd <;> try cases hupd
      simpa [LLBCSharp.Val.containsSym] using val_containsSym_update_nl hupd hc

private theorem val_containsLoanMut_of_lookup_nl {ℓ : LLBCSharp.Loan} :
    ∀ {vh : LLBCSharp.ValHole} {v u : LLBCSharp.Val},
      v.lookup vh = some u → u.containsLoanMut ℓ = true → v.containsLoanMut ℓ = true
  | .here, _, _, hl, hc => by simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hl; subst hl; exact hc
  | .step vh δ, v, u, hl, hc => by
    cases δ <;> simp only [LLBCSharp.Val.lookup] at hl
    all_goals
      rcases hm : v.lookup vh with _ | w <;> rw [hm] at hl
      · cases hl
      · cases w <;> cases hl
        exact val_containsLoanMut_of_lookup_nl hm (by simp_all [LLBCSharp.Val.containsLoanMut])

private theorem state_containsLoanShr_of_findSharedLoanVal?_nl {Ω : LLBCSharp.State} {w : Val} {ℓ : Loan}
    (hf : Ω.findSharedLoanVal? ℓ = some w) : Ω.containsLoanShr ℓ := by
  simp only [State.findSharedLoanVal?, HOrElse.hOrElse, OrElse.orElse] at hf
  cases h₁ : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome?
      (fun (_, v) => v.findSharedLoan? ℓ) with
  | some _ =>
    obtain ⟨⟨id, v⟩, hmem, hfv⟩ := List.exists_of_findSome?_eq_some h₁
    exact .inl ⟨id, v, (Iris.Std.LawfulFiniteMap.toList_get (M := StateF)).mp hmem,
      Val.containsLoanShr_iff_countLoanShr_pos.mpr (Val.countLoanShr_pos_of_findSharedLoan? hfv)⟩
  | none =>
    rw [h₁] at hf
    obtain ⟨A, hmemA, hfA⟩ := List.exists_of_findSome?_eq_some hf
    obtain ⟨v, hmemv, hfv⟩ := List.exists_of_findSome?_eq_some hfA
    exact .inr ⟨A, hmemA, List.any_eq_true.mpr ⟨v, hmemv,
      Val.containsLoanShr_iff_countLoanShr_pos.mpr (Val.countLoanShr_pos_of_findSharedLoan? hfv)⟩⟩

private theorem valContainsSymWithTy_exists_of_containsSym_nl {v : Val} {σ : SymId}
    (h : v.containsSym σ = Bool.true) :
    ∃ τ, valContainsSymWithTy v σ τ = Bool.true := by
  induction v with
  | sym σ' τ' | symB σ' τ' =>
    simp only [Val.containsSym] at h; exact ⟨τ', by simp [valContainsSymWithTy, beq_iff_eq.mp h]⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsSym, Bool.or_eq_true] at h
    rcases h with h₀ | h₁
    · obtain ⟨τ, hτ⟩ := ih₀ h₀; exact ⟨τ, by simp [valContainsSymWithTy, hτ]⟩
    · obtain ⟨τ, hτ⟩ := ih₁ h₁; exact ⟨τ, by simp [valContainsSymWithTy, hτ]⟩
  | left v _ ih | right v _ ih | borrowMut _ v ih | loanShr _ v ih => exact ih h
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.containsSym] at h

private theorem sym_bound_of_stateSymWT_nl {Ω : LLBCSharp.State} {ρ : SemEnv Eff}
    (hwt : StateSymWT Ω ρ) :
    ∀ σ, Ω.containsValsSym σ → ∃ v, ρ.getVar (.sym σ) = some v := by
  intro σ hcon
  have hst : ∃ τ, stateContainsSymWithTy Ω σ τ := by
    rcases hcon with ⟨id, v, hget, hsym⟩ | ⟨A, hA, hsym⟩
    · obtain ⟨τ, hτ⟩ := valContainsSymWithTy_exists_of_containsSym_nl hsym
      exact ⟨τ, .inl ⟨id, v, hget, hτ⟩⟩
    · simp only [RegionAbs.containsValsSym, List.any_eq_true] at hsym
      obtain ⟨v, hv, hsym⟩ := hsym
      obtain ⟨τ, hτ⟩ := valContainsSymWithTy_exists_of_containsSym_nl hsym
      exact ⟨τ, .inr ⟨A, hA, v, hv, hτ⟩⟩
  obtain ⟨τ, hc⟩ := hst
  obtain ⟨hv, hρ, _⟩ := hwt σ τ hc
  exact ⟨hv, hρ⟩

private theorem evalVal_congr_state_env_nl {Ω Ω' : LLBCSharp.State} {ρ ρ' : DataEnv}
    (hfind_eq : ∀ ℓ, Ω'.findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ)
    (hρ_agree : ∀ σ, ¬ Ω.FreshSym σ → ρ'.lookup? (.sym σ) = ρ.lookup? (.sym σ))
    {u : LLBCSharp.Val} {dv? : Option DataVal} (heval : EvalValData Ω ρ u dv?) :
    (∀ σ, u.containsSym σ = true → ¬ Ω.FreshSym σ) →
    ∀ dv, dv? = some dv → EvalValData Ω' ρ' u (some dv) := by
  induction heval with
  | lit l => intro _ dv hs; cases hs; exact .lit l
  | rawPtr bi off τ => intro _ dv hs; cases hs; exact .rawPtr bi off τ
  | bot _ | loanMut _ _ | ignored _ => intro _ dv hs; cases hs
  | sym σ' τ' =>
    intro hu dv hs
    have hfr := hu σ' (by simp [LLBCSharp.Val.containsSym])
    have hlu : ρ'.lookup? (.sym σ') = some dv := (hρ_agree σ' hfr).trans hs
    simpa [hlu] using (EvalValData.sym (Ω := Ω') (ρ := ρ') σ' τ')
  | symB σ' τ' =>
    intro hu dv hs
    have hfr := hu σ' (by simp [LLBCSharp.Val.containsSym])
    have hlu : ρ'.lookup? (.sym σ') = some dv := (hρ_agree σ' hfr).trans hs
    simpa [hlu] using (EvalValData.symB (Ω := Ω') (ρ := ρ') σ' τ')
  | pair _ _ ih₀ ih₁ =>
    intro hu dv hs; dsimp only [pairDataOpt] at hs; split at hs
    · cases hs
      exact .pair (ih₀ (fun σ' hc => hu σ' (by simp [LLBCSharp.Val.containsSym, hc])) _ rfl)
        (ih₁ (fun σ' hc => hu σ' (by simp [LLBCSharp.Val.containsSym, hc])) _ rfl)
    · cases hs
  | left τ _ ih =>
    intro hu dv hs; rcases Option.map_eq_some_iff.mp hs with ⟨dv₀, h0, rfl⟩; exact .left τ (ih hu _ h0)
  | right τ _ ih =>
    intro hu dv hs; rcases Option.map_eq_some_iff.mp hs with ⟨dv₁, h0, rfl⟩; exact .right τ (ih hu _ h0)
  | borrowMut ℓ _ ih => intro hu dv hs; exact .borrowMut ℓ (ih hu dv hs)
  | loanShr ℓ _ ih => intro hu dv hs; exact .loanShr ℓ (ih hu dv hs)
  | borrowShr τ hfind _ ih =>
    intro _ dv hs
    exact .borrowShr τ (by rw [hfind_eq]; exact hfind)
      (ih (fun σ' hc => not_freshSym_of_findSharedLoanVal? hfind hc) dv hs)
  | borrowRes τ hfind _ ih =>
    intro _ dv hs
    exact .borrowRes τ (by rw [hfind_eq]; exact hfind)
      (ih (fun σ' hc => not_freshSym_of_findSharedLoanVal? hfind hc) dv hs)

private theorem stateF_delete_insert_nl (m : LLBCSharp.StateF LLBCSharp.Val)
    (k : LLBCSharp.Ident) (v : LLBCSharp.Val) :
    Iris.Std.delete (Iris.Std.insert m k v) k = Iris.Std.delete m k := by
  apply Std.ExtTreeMap.ext_getElem?; intro k'
  change Iris.Std.get? (Iris.Std.delete (Iris.Std.insert m k v) k) k' =
    Iris.Std.get? (Iris.Std.delete m k) k'
  by_cases hk : k = k'
  · simp [Iris.Std.LawfulPartialMap.get?_delete, hk]
  · simp [Iris.Std.LawfulPartialMap.get?_delete, Iris.Std.get?_insert_ne hk, hk]

theorem OwnIntermNested.move_root_to_unnamed_ag
    {γt : LLBC.ThreadId} {E : CoPset} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_held qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {symBs_held : List LLBCSharp.SymId}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : SemEnv Eff} {x : LLBC.Var} {v_root : LLBCSharp.Val}
    {u : LLBCSharp.Unnamed}
    (hroot : Ω.get? (.var x) = some v_root) (hu_none : Ω.get? (.unnamed u) = none) :
    OwnIntermNested (GF := GF) γt E L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool f_held qTargets ls_pool symBs_held L_ext S_ext Ω ρ ⊢
      OwnIdEntry γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv (.var x) v_root ∗
        ∀ (w w_u : LLBCSharp.Val) (f_w f_u fl_w fl_u : FracMap) (ρ' : SemEnv Eff) (u_pl : LLBC.Unnamed),
          ⌜(valAllSymBs v_root ++ symBs_held).Perm (valAllSymBs w ++ valAllSymBs w_u) ∧
            (∀ ℓ, (w.containsLoanShr ℓ || w_u.containsLoanShr ℓ) = v_root.containsLoanShr ℓ) ∧
            (∀ ℓ, w.containsLoanMut ℓ = Bool.true ∨ w_u.containsLoanMut ℓ = Bool.true →
              v_root.containsLoanMut ℓ = Bool.true) ∧
            (∀ ℓ, ((Ω.set (.var x) w).set (.unnamed u) w_u).findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ) ∧
            (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → ((Ω.set (.var x) w).set (.unnamed u) w_u).containsLoan ℓ) ∧
            f_w.add f_u = f_held.add (fracsEnv (.var x)) ∧
            fl_w.add fl_u = loanFracsEnv (.var x) ∧
            (∀ σ, ¬ Ω.FreshSym σ → ρ'.getVar (.sym σ) = ρ.getVar (.sym σ)) ∧
            (∀ id u', Ω.get? id = some u' → id ≠ .var x → u'.isBot = false →
              ρ'.getVar (identKey id) = ρ.getVar (identKey id)) ∧
            (∀ A, A ∈ Ω.abs → ρ'.getBack A.absId = ρ.getBack A.absId)⌝ -∗
          symRawShrBagOf γt S_sym symBs_held -∗
          OwnIdEntry γt L S S_sym ρ'.vars (fun u' => if u' == u then some u_pl else uMap u') bMap
            (fun id' => if id' == .unnamed u then f_u else if id' == .var x then f_w else fracsEnv id')
            (fun id' => if id' == .unnamed u then fl_u else if id' == .var x then fl_w else loanFracsEnv id')
            (.var x) w -∗
          OwnIdEntry γt L S S_sym ρ'.vars (fun u' => if u' == u then some u_pl else uMap u') bMap
            (fun id' => if id' == .unnamed u then f_u else if id' == .var x then f_w else fracsEnv id')
            (fun id' => if id' == .unnamed u then fl_u else if id' == .var x then fl_w else loanFracsEnv id')
            (.unnamed u) w_u -∗
          OwnStateNested γt E L S S_sym (fun u' => if u' == u then some u_pl else uMap u') bMap ctx
            (fun id' => if id' == .unnamed u then f_u else if id' == .var x then f_w else fracsEnv id')
            (fun id' => if id' == .unnamed u then fl_u else if id' == .var x then fl_w else loanFracsEnv id')
            fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext
            ((Ω.set (.var x) w).set (.unnamed u) w_u) ρ' := by
  unfold OwnIntermNested
  iintro ⟨%edges, ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hpool, %hres, %henv_l, %habs_l,
      %hqt, %hS, %hval, %hagree, %hLext, %hSext, %hdag⟩, %hedge⟩,
    Henv, Habs, Hpool, Hsb⟩
  icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hroot).1 $$ Henv with ⟨Hx, Hrest⟩
  icases OwnIdEntry.frac_isSome_iff_keep $$ Hx with ⟨Hx, %hiff_old⟩
  isplitl [Hx]; · iexact Hx
  iintro %w %w_u %f_w %f_u %fl_w %fl_u %ρ' %u_pl
    ⟨%hp_sb, %hlshr, %hlmut, %hfind, %hL_ext_dom, %hf_eq, %hfl_eq, %hsym_eq, %hid_eq, %hback_eq⟩
    Hsb_held Hw Hu
  have hnone_env : Iris.Std.PartialMap.get? (M := LLBCSharp.StateF) (Ω.set (.var x) w).env (.unnamed u) = none := by
    change (Ω.set (.var x) w).get? (.unnamed u) = none
    rw [LLBCSharp.State.set_ne _ _ (fun h => by cases h)]; exact hu_none
  have hperm_final : (stateValSymBs Ω ++ symBs_held).Perm
      (stateValSymBs ((Ω.set (.var x) w).set (.unnamed u) w_u)) := by
    have hp1 : (stateValSymBs Ω ++ symBs_held).Perm
        (stateValSymBs (Ω.set (.var x) w) ++ valAllSymBs w_u) :=
      stateValSymBs_set_perm hroot hp_sb
    have hp2 : (stateValSymBs ((Ω.set (.var x) w).set (.unnamed u) w_u)).Perm
        (valAllSymBs w_u ++ stateValSymBs (Ω.set (.var x) w)) := by
      dsimp only [stateValSymBs, LLBCSharp.State.set]
      have hi := List.Perm.append_right
        (Ω.abs.flatMap fun A => A.vals.flatMap valAllSymBs)
        (stateEnvSymBs_insert (v := w_u) hnone_env)
      simpa only [LLBCSharp.State.set, List.append_assoc] using hi
    exact hp1.trans (List.perm_append_comm.trans hp2.symm)
  have hsb_nd' : (stateValSymBs ((Ω.set (.var x) w).set (.unnamed u) w_u) ++ []).Nodup := by
    rw [List.append_nil]; exact hsb_nd.perm hperm_final
  have hsb_some' : ∀ σ ∈ stateValSymBs ((Ω.set (.var x) w).set (.unnamed u) w_u) ++ [],
      (S_sym σ).isSome = Bool.true := by
    intro σ hσ; rw [List.append_nil] at hσ
    exact hsb_some σ (hperm_final.mem_iff.mpr hσ)
  icases OwnIdEntry.frac_isSome_iff_keep $$ Hw with ⟨Hw, %hiff_w⟩
  icases OwnIdEntry.frac_isSome_iff_keep $$ Hu with ⟨Hu, %hiff_u⟩
  have hiff_w' : ∀ ℓ, (f_w ℓ).isSome = w.containsBorrowShrRes ℓ := fun ℓ => by simpa using hiff_w ℓ
  have hiff_u' : ∀ ℓ, (f_u ℓ).isSome = w_u.containsBorrowShrRes ℓ := fun ℓ => by simpa using hiff_u ℓ
  have hcons := foldEnvFrac_move_ag (w := w) (w_u := w_u) (f_pool := f_pool) hroot hu_none hf_eq
  have hcons_loan : foldEnvFrac ((Ω.set (.var x) w).set (.unnamed u) w_u).env
      (fun id' => if id' == .unnamed u then fl_u else if id' == .var x then fl_w else loanFracsEnv id') =
      foldEnvFrac Ω.env loanFracsEnv := by
    have hfl' : fl_w.add fl_u = FracMap.empty.add (loanFracsEnv (.var x)) := by
      rw [FracMap.empty_add]; exact hfl_eq
    have h0 := foldEnvFrac_move0_ag (w := w) (w_u := w_u) (f_pool := FracMap.empty) hroot hu_none hfl'
    simpa only [FracMap.empty_add] using h0
  have hg_u : ((Ω.set (.var x) w).set (.unnamed u) w_u).get? (.unnamed u) = some w_u :=
    LLBCSharp.State.set_self _ _ _
  have hg_x : ((Ω.set (.var x) w).set (.unnamed u) w_u).get? (.var x) = some w := by
    rw [LLBCSharp.State.set_ne _ _ (fun h => by cases h), LLBCSharp.State.set_self]
  have hfind_eq : ∀ ℓ, ((Ω.set (.var x) w).set (.unnamed u) w_u).findSharedLoanVal? ℓ =
      Ω.findSharedLoanVal? ℓ := hfind
  have hcontains_eq : ∀ ℓ,
      (∃ id' u', ((Ω.set (.var x) w).set (.unnamed u) w_u).get? id' = some u' ∧
        u'.containsLoanShr ℓ = true) ↔
      (∃ id' u', Ω.get? id' = some u' ∧ u'.containsLoanShr ℓ = true) := by
    intro ℓ; constructor
    · rintro ⟨id', u', hu', hc'⟩
      rcases state_get?_move_ag hu' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, _, hu''⟩
      · exact ⟨.var x, v_root, hroot, by rw [← hlshr ℓ, hc', Bool.or_true]⟩
      · exact ⟨.var x, v_root, hroot, by rw [← hlshr ℓ, hc', Bool.true_or]⟩
      · exact ⟨id', u', hu'', hc'⟩
    · rintro ⟨id', u', hu', hc'⟩
      by_cases hx : id' = .var x
      · subst hx; rw [hroot] at hu'; cases hu'
        rw [← hlshr ℓ, Bool.or_eq_true] at hc'
        rcases hc' with hc' | hc'
        · exact ⟨.var x, w, hg_x, hc'⟩
        · exact ⟨.unnamed u, w_u, hg_u, hc'⟩
      · have hne : id' ≠ .unnamed u := fun heq => by
          rw [heq] at hu'; change Ω.get? (.unnamed u) = some u' at hu'; rw [hu_none] at hu'; cases hu'
        exact ⟨id', u', (state_get?_move_of_ne_ag hne hx).trans hu', hc'⟩
  have hlshr_iff : ∀ ℓ, ((Ω.set (.var x) w).set (.unnamed u) w_u).containsLoanShr ℓ ↔ Ω.containsLoanShr ℓ :=
    fun ℓ => or_congr_left (hcontains_eq ℓ)
  have hbor : ∀ ℓ, (Ω.containsBorrowShrRes ℓ ∨ (f_held ℓ).isSome = true) →
      ((Ω.set (.var x) w).set (.unnamed u) w_u).containsBorrowShrRes ℓ ∨
        (FracMap.empty ℓ).isSome = true := by
    intro ℓ hor
    have from_sum : (FracMap.add f_held (fracsEnv (.var x)) ℓ).isSome = true →
        ((Ω.set (.var x) w).set (.unnamed u) w_u).containsBorrowShrRes ℓ := by
      intro hs; rw [← hf_eq, FracMap.isSome_add, Bool.or_eq_true] at hs
      rcases hs with hw' | hu'
      · exact Or.inl ⟨.var x, w, hg_x, (hiff_w' ℓ).symm.trans hw'⟩
      · exact Or.inl ⟨.unnamed u, w_u, hg_u, (hiff_u' ℓ).symm.trans hu'⟩
    refine Or.inl ?_
    rcases hor with (⟨id', u', hu', hc'⟩ | habs) | hheld
    · by_cases hx : id' = .var x
      · subst hx; rw [hroot] at hu'; cases hu'
        exact from_sum (by rw [FracMap.isSome_add, hiff_old ℓ, hc', Bool.or_true])
      · have hne : id' ≠ .unnamed u := fun heq => by
          rw [heq] at hu'; change Ω.get? (.unnamed u) = some u' at hu'; rw [hu_none] at hu'; cases hu'
        exact Or.inl ⟨id', u', (state_get?_move_of_ne_ag hne hx).trans hu', hc'⟩
    · exact Or.inr habs
    · exact from_sum (by rw [FracMap.isSome_add, hheld, Bool.true_or])
  have habs_eq : ((Ω.set (.var x) w).set (.unnamed u) w_u).abs = Ω.abs := rfl
  have hlmut_imp : ∀ ℓ, ((Ω.set (.var x) w).set (.unnamed u) w_u).containsLoanMut ℓ → Ω.containsLoanMut ℓ := by
    intro ℓ hm
    rcases hm with ⟨id', u', hu', hc'⟩ | habs
    · rcases state_get?_move_ag hu' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, _, hu''⟩
      · exact Or.inl ⟨.var x, v_root, hroot, hlmut ℓ (Or.inr hc')⟩
      · exact Or.inl ⟨.var x, v_root, hroot, hlmut ℓ (Or.inl hc')⟩
      · exact Or.inl ⟨id', u', hu'', hc'⟩
    · exact Or.inr habs
  iapply (OwnIntermNested.to_state hL_ext_dom)
  unfold OwnIntermNested
  iexists edges; isplitl []
  · ipureintro
    refine ⟨⟨hnd, hsb_nd', hsb_some', by rw [habs_eq]; exact hproj_some, hls, hpool, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hSext,
      by simpa [LLBCSharp.State.set] using hdag⟩,
      by dsimp only [HandoffEdgesWF] at hedge ⊢; rw [habs_eq]; exact hedge⟩
    · intro ℓ hc; exact hres ℓ ((hlshr_iff ℓ).mp hc)
    · intro ℓ hℓ; rw [habs_eq, hcons, hcons_loan]; exact henv_l ℓ ((hcontains_eq ℓ).mp hℓ)
    · intro ℓ A hA hc; rw [habs_eq, hcons]; exact habs_l ℓ A hA hc
    · intro ℓ q hq; obtain ⟨hb, hnl, hfq⟩ := hqt ℓ q hq
      refine ⟨hbor ℓ hb, fun hc => hnl ((hlshr_iff ℓ).mp hc), ?_⟩
      rw [habs_eq, hcons]; exact hfq
    · intro ℓ hs; rw [habs_eq, hcons] at hs; exact hS ℓ hs
    · intro ℓ v_shr hf_s; rw [hfind_eq ℓ] at hf_s
      obtain ⟨u_pl', hv_s, hSℓ, hns_pl, hm⟩ := hval ℓ v_shr hf_s
      exact ⟨u_pl', hv_s, hSℓ, hns_pl, ValMatchesLLBCShr.congr_env
        (fun σ hc => (hsym_eq σ (not_freshSym_of_findSharedLoanVal? hf_s hc)).symm) hm⟩
    · intro ℓ u_pl' hv_s hq0 hS_eq
      rcases hagree ℓ u_pl' hv_s hq0 hS_eq with ⟨u_s, hfind_u, hev⟩
      refine ⟨u_s, (hfind_eq ℓ).trans hfind_u, ?_⟩
      exact evalVal_congr_state_env_nl hfind_eq hsym_eq hev
        (fun σ hc => not_freshSym_of_findSharedLoanVal? hfind_u hc) hv_s rfl
    · intro ℓ ℓ_pl hLe
      obtain ⟨hnls, hnlm, hLeq⟩ := hLext ℓ ℓ_pl hLe
      exact ⟨fun hc => hnls ((hlshr_iff ℓ).mp hc), fun hc => hnlm (hlmut_imp ℓ hc), hLeq⟩
  have hnone : (Ω.set (.var x) w).get? (.unnamed u) = none := by
    rw [LLBCSharp.State.set_ne _ _ (fun h => by cases h)]; exact hu_none
  isplitl [Hrest Hw Hu]
  · rw [show ((Ω.set (.var x) w).set (.unnamed u) w_u).env =
        Iris.Std.insert (Ω.set (.var x) w).env (.unnamed u) w_u from rfl]
    iapply (BI.BigSepM.bigSepM_insert (M := LLBCSharp.StateF) hnone).mpr
    isplitl [Hu]; · iexact Hu
    rw [show (Ω.set (.var x) w).env = Iris.Std.insert Ω.env (.var x) w from rfl]
    iapply (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) (m := Iris.Std.insert Ω.env (.var x) w)
      (i := .var x) (x := w) (Iris.Std.get?_insert_eq rfl)).mpr
    isplitl [Hw]; · iexact Hw
    · rw [stateF_delete_insert_nl]
      iapply (BI.BigSepM.bigSepM_mono (M := LLBCSharp.StateF) fun {id' u'} hget' => ?_) $$ Hrest
      have hne : id' ≠ .var x := fun heq => by
        rw [heq, Iris.Std.LawfulPartialMap.get?_delete] at hget'; simp at hget'
      have hg_orig : Ω.get? id' = some u' := by
        change Iris.Std.get? (Iris.Std.delete Ω.env (.var x)) id' = some u' at hget'
        rwa [Iris.Std.LawfulPartialMap.get?_delete, ite_eq_right (fun heq => absurd heq hne.symm)] at hget'
      have hneu : id' ≠ .unnamed u := fun heq => by rw [heq, hu_none] at hg_orig; cases hg_orig
      have h1 : OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id' u' ⊢
          OwnIdEntry γt L S S_sym ρ'.vars uMap bMap fracsEnv loanFracsEnv id' u' :=
        OwnIdEntry.congr_env (fun hnb => hid_eq id' u' hg_orig hne hnb)
          (fun σ hc => (hsym_eq σ fun hfr => hfr (Or.inl ⟨id', u', hg_orig, hc⟩)).symm)
      have h2 : OwnIdEntry (GF := GF) γt L S S_sym ρ'.vars uMap bMap fracsEnv loanFracsEnv id' u' ⊢
          OwnIdEntry γt L S S_sym ρ'.vars (fun u'' => if u'' == u then some u_pl else uMap u'') bMap fracsEnv loanFracsEnv id' u' :=
        OwnIdEntry.congr_uMap fun u'' heq => by
          subst heq; have hne_u : u'' ≠ u := fun h => hneu (by rw [h]); simp [hne_u]
      exact h1.trans (h2.trans (OwnIdEntry.congr_frac (γt := γt) (by simp [hne, hneu]) (by simp [hne, hneu])))
  isplitl [Habs]
  · rw [habs_eq]; iapply (OwnAbsListNested.congr_env hback_eq); iexact Habs
  isplitl [Hpool]; · iexact Hpool
  · dsimp only [LLBCSharp.State.set] at hperm_final ⊢
    iapply (symRawShrBagOf_perm hperm_final).mp
    iapply (symRawShrBagOf_append _ _).mpr
    iframe Hsb Hsb_held

theorem stmt_assign_nested_finish
    {γt : LLBC.ThreadId} {s : Iris.Stuckness} {E : CoPset}
    {env : PL.Iris.VarEnv} {L' : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv_rv loanFracsEnv_rv : LLBCSharp.Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {S₁ : LLBCSharp.EnvStateITree Eff} {p : LLBCSharp.Place} {h : LLBCSharp.Hole}
    {v v_p v_root w_root : LLBCSharp.Val} {u : LLBCSharp.Unnamed}
    {bi : PL.BlockId} {v_llbc v_llbc_rv : LLBC.Val} {hv_root hv_rv hv_p hv_upd : DataVal}
    {vs_rv : PL.PLVal} {u_anon : LLBC.Unnamed} {f_res : FracMap} {ρ_final : SemEnv Eff}
    {Φ : PL.Iris.RtVal → Iris.IProp GF}
    (hr : LLBCSharp.ResolvePlace S₁.Ω .mut p h)
    (hlook : S₁.Ω.lookup h = some v_p) (hupd : S₁.Ω.update h v = some (S₁.Ω.set (.var p.rootVar) w_root))
    (huniq : S₁.Ω.UniqueLoanShr)
    (hroot : S₁.Ω.get? (.var p.rootVar) = some v_root)
    (hv_look : v_root.lookup (holeToValHole h) = some v_p)
    (hns_vh : (toLLBCValHole (holeToValHole h)).insideSharedValue = false)
    (hv_p_ow : v_p.canOverwriteInAssign = true)
    (hv_nosh : valHasNoLoanShr v = true) (hv_lmut : ∀ ℓ, v.containsLoanMut ℓ = Bool.false)
    (hv_upd_sharp : v_root.update (holeToValHole h) v = some w_root)
    (hu_none : (S₁.Ω.set (.var p.rootVar) w_root).get? (.unnamed u) = none)
    (hv_p_sz : v_p.sizeof = p.ty.sizeof) (hv_sz : v.sizeof = p.ty.sizeof)
    (hb : bMap p.rootVar = some bi) (he_bi : env p.rootVar = some bi)
    (hhu_upd : dataValUpdate? hv_root (holeToValHole h) hv_rv = some hv_upd)
    (hhu_p : v_p.isBot = false → dataValLookup? hv_root (holeToValHole h) = some hv_p)
    (hρ_anon : v_p.isBot = false → ρ_final.getVar (.anon u) = some hv_p)
    (hρ_root_upd : ρ_final.getVar (.prog p.rootVar) = some hv_upd)
    (hρ_sym_S₁ : ∀ σ, ¬ S₁.Ω.FreshSym σ → ρ_final.getVar (.sym σ) = S₁.ρ.getVar (.sym σ))
    (_hρ_sym_v : ∀ σ, v.containsSym σ = true → ρ_final.getVar (.sym σ) = S₁.ρ.getVar (.sym σ))
    (hρ_id : ∀ id' u', S₁.Ω.get? id' = some u' → id' ≠ .var p.rootVar → u'.isBot = false →
      ρ_final.getVar (identKey id') = S₁.ρ.getVar (identKey id'))
    (hρ_back : ∀ A, A ∈ S₁.Ω.abs → ρ_final.getBack A.absId = S₁.ρ.getBack A.absId)
    (hL_ext_dom : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      ((S₁.Ω.set (.var p.rootVar) w_root).set (.unnamed u) v_p).containsLoan ℓ) :
    (∀ (uMap' : LLBCSharp.Unnamed → Option LLBC.Unnamed)
       (fracsEnv' loanFracsEnv' : LLBCSharp.Ident → FracMap),
      OwnStateNested (GF := GF) γt E L' S S_sym uMap' bMap ctx fracsEnv' loanFracsEnv' fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext ((S₁.Ω.set (.var p.rootVar) w_root).set (.unnamed u) v_p) ρ_final -∗ Φ .unit) -∗
      LLBC.Iris.HasValConcretizes v_llbc_rv vs_rv -∗
      (u_anon ↦anon[γt] v_llbc_rv) -∗ OwnValFrac γt L' S S₁.ρ.vars f_res v v_llbc_rv hv_rv S_sym -∗
      symRawShrBagOf γt S_sym (valAllSymBs v) -∗
      (LLBC.Iris.RtLoc.block bi ↦llbc[γt]{Iris.DFrac.own 1} v_llbc) -∗
      OwnValLoanFrac γt L' S S₁.ρ.vars (fracsEnv_rv (.var p.rootVar)) (loanFracsEnv_rv (.var p.rootVar)) v_root v_llbc hv_root S_sym -∗
      (∀ (w w_u : LLBCSharp.Val) (f_w f_u fl_w fl_u : FracMap) (ρ' : SemEnv Eff) (u_pl : LLBC.Unnamed),
          ⌜(valAllSymBs v_root ++ valAllSymBs v).Perm (valAllSymBs w ++ valAllSymBs w_u) ∧
            (∀ ℓ, (w.containsLoanShr ℓ || w_u.containsLoanShr ℓ) = v_root.containsLoanShr ℓ) ∧
            (∀ ℓ, w.containsLoanMut ℓ = Bool.true ∨ w_u.containsLoanMut ℓ = Bool.true →
              v_root.containsLoanMut ℓ = Bool.true) ∧
            (∀ ℓ, ((S₁.Ω.set (.var p.rootVar) w).set (.unnamed u) w_u).findSharedLoanVal? ℓ = S₁.Ω.findSharedLoanVal? ℓ) ∧
            (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → ((S₁.Ω.set (.var p.rootVar) w).set (.unnamed u) w_u).containsLoan ℓ) ∧
            f_w.add f_u = f_res.add (fracsEnv_rv (.var p.rootVar)) ∧
            fl_w.add fl_u = loanFracsEnv_rv (.var p.rootVar) ∧
            (∀ σ, ¬ S₁.Ω.FreshSym σ → ρ'.getVar (.sym σ) = S₁.ρ.getVar (.sym σ)) ∧
            (∀ id u', S₁.Ω.get? id = some u' → id ≠ .var p.rootVar → u'.isBot = false →
              ρ'.getVar (identKey id) = S₁.ρ.getVar (identKey id)) ∧
            (∀ A, A ∈ S₁.Ω.abs → ρ'.getBack A.absId = S₁.ρ.getBack A.absId)⌝ -∗
          symRawShrBagOf γt S_sym (valAllSymBs v) -∗
          OwnIdEntry γt L' S S_sym ρ'.vars (fun u' => if u' == u then some u_pl else uMap u') bMap
            (fun id' => if id' == .unnamed u then f_u else if id' == .var p.rootVar then f_w else fracsEnv_rv id')
            (fun id' => if id' == .unnamed u then fl_u else if id' == .var p.rootVar then fl_w else loanFracsEnv_rv id')
            (.var p.rootVar) w -∗
          OwnIdEntry γt L' S S_sym ρ'.vars (fun u' => if u' == u then some u_pl else uMap u') bMap
            (fun id' => if id' == .unnamed u then f_u else if id' == .var p.rootVar then f_w else fracsEnv_rv id')
            (fun id' => if id' == .unnamed u then fl_u else if id' == .var p.rootVar then fl_w else loanFracsEnv_rv id')
            (.unnamed u) w_u -∗
          OwnStateNested γt E L' S S_sym (fun u' => if u' == u then some u_pl else uMap u') bMap ctx
            (fun id' => if id' == .unnamed u then f_u else if id' == .var p.rootVar then f_w else fracsEnv_rv id')
            (fun id' => if id' == .unnamed u then fl_u else if id' == .var p.rootVar then fl_w else loanFracsEnv_rv id')
            fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext
            ((S₁.Ω.set (.var p.rootVar) w).set (.unnamed u) w_u) ρ') -∗
      LLBC.Iris.LTWP γt ((LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)).store (.val (.val vs_rv))) s E Φ := by
  iintro Hpost_p #Hvc_rv Hanon Hvf_rv Hsb_rv Hpt Hv Hclose
  have hvh_ns : (holeToValHole h).insideSharedValue = false := by rwa [← toLLBCValHole_insideSharedValue]
  irevert Hvf_rv; unfold OwnValFrac; iintro ⟨%fl_rv, Hvf_rv⟩
  ihave %hfl_rv := OwnValLoanFrac.frac_loan_eq_empty_of_valHasNoLoanShr hv_nosh $$ Hvf_rv
  subst hfl_rv
  rw [← show (PL.Iris.EctxItem.storeL vs_rv).fillItem (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)) =
      (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)).store (.val (.val vs_rv)) from rfl]
  iapply (LLBC.Iris.ltwp_bind_fillItem (.storeL vs_rv))
  iapply (ltwp_resolvePlace_owned_loanFrac hr (by decide) hroot he_bi) $$ Hpt Hv
  iintro %a #Hha Hpt Hv
  dsimp only [PL.Iris.EctxItem.fillItem]
  icases OwnValLoanFrac.lookup_update_acc hv_look hvh_ns $$ Hv with
    ⟨%v_old, %hu_old, %f_old, %f_ctx, %fl_old, %fl_ctx, ⟨%hllbc_lk, %hhu_lk, %hfrac_eq, %hlfrac_eq, _⟩, Hold, Hrestore⟩
  have hv_p_outer : v_p.hasOuterLoan = false := by
    cases h_ow : v_p.hasOuterLoan with
    | false => rfl
    | true => exfalso; simp [LLBCSharp.Val.canOverwriteInAssign, h_ow] at hv_p_ow
  ihave %houter_old := OwnValLoanFrac.hasOuterLoan_false hv_p_outer $$ Hold
  ihave %hsz_old := OwnValLoanFrac.sizeof_eq $$ Hold
  ihave %hsz_rv := OwnValLoanFrac.sizeof_eq $$ Hvf_rv
  have hsz_eq : v_llbc_rv.sizeof = v_old.sizeof := by rw [hsz_rv, hsz_old, hv_sz, hv_p_sz]
  icases Hrestore $$ %L' %S %S₁.ρ.vars %v %v_llbc_rv %hv_rv %f_res %FracMap.empty %w_root [] Hvf_rv with
    ⟨%v_llbc_upd, %hv_upd', ⟨%hllbc_upd, %hhu_upd'⟩, Hw_root⟩
  · ipureintro; exact ⟨hv_upd_sharp, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  irevert Hw_root; rw [FracMap.empty_add]; iintro Hw_root
  rw [hhu_upd] at hhu_upd'; cases hhu_upd'
  iapply (LLBC.Iris.ltwp_assign_from_anon_store hllbc_lk houter_old hllbc_upd hsz_eq hns_vh) $$
    Hha Hvc_rv Hpt Hanon
  iintro Hpt' Hanon'
  ihave Hw_entry0 : OwnIdEntry γt L' S S_sym ρ_final.vars uMap bMap
      (fun id' => if id' == .var p.rootVar then f_res.add f_ctx else fracsEnv_rv id')
      (fun id' => if id' == .var p.rootVar then fl_ctx else loanFracsEnv_rv id')
      (.var p.rootVar) w_root $$ [Hpt' Hw_root]
  · unfold OwnIdEntry OwnVarEntry LLBC.Iris.pointsToVar; iexists bi, v_llbc_upd, hv_upd; simp only [beq_self_eq_true, ↓reduceIte]
    isplitl []
    · ipureintro; exact ⟨hb, fun _ => hρ_root_upd⟩
    · isplitl [Hpt']; · iexact Hpt'
      · iapply OwnValLoanFrac.congr_env ?_ $$ Hw_root
        intro σ hc; rcases val_containsSym_update_nl hv_upd_sharp hc with hvr | hv_c
        · exact (hρ_sym_S₁ σ (Classical.not_not.mpr (Or.inl ⟨.var p.rootVar, v_root, hroot, hvr⟩))).symm
        · exact (_hρ_sym_v σ hv_c).symm
  ihave Hw_entry : OwnIdEntry γt L' S S_sym ρ_final.vars (fun u' => if u' == u then some u_anon else uMap u') bMap
      (fun id' => if id' == .unnamed u then f_old else if id' == .var p.rootVar then f_res.add f_ctx else fracsEnv_rv id')
      (fun id' => if id' == .unnamed u then fl_old else if id' == .var p.rootVar then fl_ctx else loanFracsEnv_rv id')
      (.var p.rootVar) w_root $$ [Hw_entry0]
  · iapply (OwnIdEntry.congr_uMap (γt := γt) (fun _ heq => by cases heq))
    iapply (OwnIdEntry.congr_frac (γt := γt)
      (fracs := fun id' => if id' == .var p.rootVar then f_res.add f_ctx else fracsEnv_rv id')
      (fracs' := fun id' => if id' == .unnamed u then f_old else if id' == .var p.rootVar then f_res.add f_ctx else fracsEnv_rv id')
      (loanFracs := fun id' => if id' == .var p.rootVar then fl_ctx else loanFracsEnv_rv id')
      (loanFracs' := fun id' => if id' == .unnamed u then fl_old else if id' == .var p.rootVar then fl_ctx else loanFracsEnv_rv id')
      (by simp) (by simp)); iexact Hw_entry0
  ihave Hu_entry : OwnIdEntry γt L' S S_sym ρ_final.vars (fun u' => if u' == u then some u_anon else uMap u') bMap
      (fun id' => if id' == .unnamed u then f_old else if id' == .var p.rootVar then f_res.add f_ctx else fracsEnv_rv id')
      (fun id' => if id' == .unnamed u then fl_old else if id' == .var p.rootVar then fl_ctx else loanFracsEnv_rv id')
      (.unnamed u) v_p $$ [Hanon' Hold]
  · unfold OwnIdEntry OwnAnonEntry; simp only [beq_self_eq_true, ↓reduceIte]
    iexists v_old, hu_old
    isplitl []
    · ipureintro; intro hnb
      have heq_p := hhu_p hnb; rw [heq_p] at hhu_lk; cases hhu_lk; exact hρ_anon hnb
    · isplitl [Hanon']; · iexact Hanon'
      · iapply OwnValLoanFrac.congr_env ?_ $$ Hold
        intro σ hc
        exact (hρ_sym_S₁ σ (Classical.not_not.mpr (Or.inl ⟨.var p.rootVar, v_root, hroot, val_containsSym_of_lookup_nl _ hv_look hc⟩))).symm
  have hv0 : ∀ ℓ, v.countLoanShr ℓ = 0 := countLoanShr_zero_of_valHasNoLoanShr_ag hv_nosh
  have hbal : ∀ ℓ, w_root.countLoanShr ℓ + v_p.countLoanShr ℓ = v_root.countLoanShr ℓ := fun ℓ => by
    have := val_countLoanShr_update_add_ag hv_look hv_upd_sharp ℓ; rw [hv0 ℓ] at this; omega
  have hu_S₁ : S₁.Ω.get? (.unnamed u) = none := by
    rw [LLBCSharp.State.set_ne _ _ (fun h => by cases h)] at hu_none; exact hu_none
  have huniq_h : h.UniqueAbsIn S₁.Ω := LLBCSharp.Hole.uniqueAbsIn_of_insideAbs_false
    (hole_insideAbs_false_of_root_id (ResolvePlace.root_of_ne_imm hr (by decide)))
  have hfind : ∀ ℓ, ((S₁.Ω.set (.var p.rootVar) w_root).set (.unnamed u) v_p).findSharedLoanVal? ℓ =
      S₁.Ω.findSharedLoanVal? ℓ := fun ℓ =>
    findSharedLoanVal?_move_ag hroot hu_S₁ (hbal ℓ) (huniq ℓ)
      (LLBCSharp.AtMostOneOf.of_hole_move_to_set (LLBCSharp.valHoleAdditive_countLoanShr ℓ) (huniq ℓ)
        hlook hupd huniq_h (hv0 ℓ) hu_none (Nat.le_refl _))
      (fun w₁ hf => LLBCSharp.State.findSharedLoanVal?_of_lookup (huniq ℓ) hlook huniq_h hf)
      (fun h0 => val_findSharedLoan?_update_of_eq_at_ag ℓ hvh_ns hv_look hv_upd_sharp (by
        rw [val_findSharedLoan?_eq_none_of_valHasNoLoanShr ℓ hv_nosh,
          LLBCSharp.Val.findSharedLoan?_eq_none_iff.mpr h0]))
  have hlmut : ∀ ℓ, w_root.containsLoanMut ℓ = Bool.true ∨ v_p.containsLoanMut ℓ = Bool.true →
      v_root.containsLoanMut ℓ = Bool.true := fun ℓ hor =>
    hor.elim (val_containsLoanMut_update_of_false hv_look hv_upd_sharp (hv_lmut ℓ))
      (val_containsLoanMut_of_lookup_nl hv_look)
  iapply Hpost_p
  iapply Hclose $$ %w_root %v_p %(f_res.add f_ctx) %f_old %fl_ctx %fl_old %ρ_final %u_anon [] Hsb_rv Hw_entry Hu_entry
  ipureintro
  refine ⟨valAllSymBs_lookup_update hv_look hv_upd_sharp,
    fun ℓ => containsLoanShr_eq_of_count_ag (hbal ℓ), hlmut, hfind, hL_ext_dom, ?_, ?_,
    hρ_sym_S₁, hρ_id, hρ_back⟩
  · rw [hfrac_eq]; ac_rfl
  · rw [hlfrac_eq, FracMap.add_comm]

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem OwnShrPayload.extract_envSymWTAt_nl
    {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv} {S_sym : SymCtx}
    {q_amb : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal} :
    OwnShrPayload (GF := GF) γt L S ρ q_amb a f_bor f_loan v v_llbc hv S_sym ⊢
      ⌜(∀ σ τ, valContainsSymWithTy v σ τ = Bool.true → ∃ hv', ρ.lookup? (.sym σ) = some hv' ∧ DataValHasTy hv' (eraseTyData τ)) ∧
        (∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s))⌝ ∗
      OwnShrPayload γt L S ρ q_amb a f_bor f_loan v v_llbc hv S_sym := by
  induction v generalizing q_amb a f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | ignored _ =>
    iintro H; isplitl []
    · ipureintro; exact ⟨fun _ _ hc => by simp [valContainsSymWithTy] at hc,
        fun _ hc => by simp [Val.containsBorrowShrRes] at hc⟩
    · iexact H
  | borrowShr ℓ₀ _ | borrowRes ℓ₀ _ =>
    dsimp only [OwnShrPayload]; iintro ⟨%q, %a_pl, %u_pl, %hv_s, %hp, Htok, Haddr, Hcells⟩
    isplitl []
    · ipureintro; refine ⟨fun _ _ hc => by simp [valContainsSymWithTy] at hc, fun ℓ hc => ?_⟩
      simp only [Val.containsBorrowShrRes, beq_iff_eq] at hc; subst hc; exact ⟨u_pl, hv_s, hp.2.1⟩
    · iexists q, a_pl, u_pl, hv_s; isplitl []; · ipureintro; exact hp
      · iframe Htok Haddr Hcells
  | sym σ' τ' =>
    dsimp only [OwnShrPayload]; iintro ⟨%hp, Hcells⟩
    isplitl []
    · ipureintro; refine ⟨fun σ τ hc => ?_, fun _ hc => by simp [Val.containsBorrowShrRes] at hc⟩
      simp only [valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨rfl, rfl⟩; exact ⟨hv, hp.1, hp.2.1.valHasType⟩
    · isplitl []; · ipureintro; exact hp
      · iexact Hcells
  | symB σ' τ' =>
    dsimp only [OwnShrPayload]; iintro ⟨%shrOrig, %hp, Hcells⟩
    isplitl []
    · ipureintro; refine ⟨fun σ τ hc => ?_, fun _ hc => by simp [Val.containsBorrowShrRes] at hc⟩
      simp only [valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨rfl, rfl⟩; exact ⟨hv, hp.1, hp.2.2.1.valHasType⟩
    · iexists shrOrig; isplitl []; · ipureintro; exact hp
      · iexact Hcells
  | left _ _ ih | right _ _ ih =>
    dsimp only [OwnShrPayload]; iintro ⟨%w, %τ', %hv₀, %hp, Htag, H0, Hpad⟩
    icases ih $$ H0 with ⟨%hwt, H0'⟩
    isplitl []; · ipureintro; exact hwt
    · iexists w, τ', hv₀; isplitl []; · ipureintro; exact hp
      · iframe Htag H0' Hpad
  | borrowMut _ _ ih =>
    dsimp only [OwnShrPayload]; iintro ⟨%a', %w, %hp, Haddr, Hptr, H0⟩
    icases ih $$ H0 with ⟨%hwt, H0'⟩
    isplitl []; · ipureintro; exact hwt
    · iexists a', w; isplitl []; · ipureintro; exact hp
      · iframe Haddr Hptr H0'
  | loanShr _ _ ih =>
    dsimp only [OwnShrPayload]; iintro ⟨%qk, %qo, %w, %fli, %hp, Haddr, H0⟩
    icases ih $$ H0 with ⟨%hwt, H0'⟩
    isplitl []; · ipureintro; exact hwt
    · iexists qk, qo, w, fli; isplitl []; · ipureintro; exact hp
      · iframe Haddr H0'
  | pair _ _ ih₀ ih₁ =>
    dsimp only [OwnShrPayload]; iintro ⟨%w₀, %w₁, %hw₀, %hw₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H0, H1⟩
    icases ih₀ $$ H0 with ⟨⟨%hwt₀, %hs₀⟩, H0'⟩
    icases ih₁ $$ H1 with ⟨⟨%hwt₁, %hs₁⟩, H1'⟩
    isplitl []
    · ipureintro; refine ⟨fun σ τ hc => ?_, fun ℓ hc => ?_⟩
      · simp only [valContainsSymWithTy, Bool.or_eq_true] at hc; exact hc.elim (hwt₀ σ τ) (hwt₁ σ τ)
      · simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hc; exact hc.elim (hs₀ ℓ) (hs₁ ℓ)
    · iexists w₀, w₁, hw₀, hw₁, fb₀, fb₁, fl₀, fl₁; isplitl []; · ipureintro; exact hp
      · iframe H0' H1'

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem OwnValLoanFrac.extract_envSymWTAt_nl
    {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv} {S_sym : SymCtx}
    {f_bor f_loan : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal} :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v v_llbc hv S_sym ⊢
      ⌜(∀ σ τ, valContainsSymWithTy v σ τ = Bool.true → ∃ hv', ρ.lookup? (.sym σ) = some hv' ∧ DataValHasTy hv' (eraseTyData τ)) ∧
        (∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s))⌝ ∗
      OwnValLoanFrac γt L S ρ f_bor f_loan v v_llbc hv S_sym := by
  induction v generalizing f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | ignored _ =>
    iintro H; isplitl []
    · ipureintro; exact ⟨fun _ _ hc => by simp [valContainsSymWithTy] at hc,
        fun _ hc => by simp [Val.containsBorrowShrRes] at hc⟩
    · iexact H
  | borrowShr ℓ₀ _ | borrowRes ℓ₀ _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%q, %a_pl, %u_pl, %hv_s, %hp, Htok, Haddr⟩
    isplitl []
    · ipureintro; refine ⟨fun _ _ hc => by simp [valContainsSymWithTy] at hc, fun ℓ hc => ?_⟩
      simp only [Val.containsBorrowShrRes, beq_iff_eq] at hc; subst hc; exact ⟨u_pl, hv_s, hp.2.1⟩
    · iexists q, a_pl, u_pl, hv_s; isplitl []; · ipureintro; exact hp
      · iframe Htok Haddr
  | sym σ' τ' =>
    dsimp only [OwnValLoanFrac]; iintro %hp
    isplitl []
    · ipureintro; refine ⟨fun σ τ hc => ?_, fun _ hc => by simp [Val.containsBorrowShrRes] at hc⟩
      simp only [valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨rfl, rfl⟩; exact ⟨hv, hp.1, hp.2.1.valHasType⟩
    · ipureintro; exact hp
  | symB σ' τ' =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%shrOrig, %hp⟩
    isplitl []
    · ipureintro; refine ⟨fun σ τ hc => ?_, fun _ hc => by simp [Val.containsBorrowShrRes] at hc⟩
      simp only [valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨rfl, rfl⟩; exact ⟨hv, hp.1, hp.2.2.1.valHasType⟩
    · iexists shrOrig; ipureintro; exact hp
  | left _ _ ih | right _ _ ih =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%w, %τ', %hv₀, %hp, H0⟩
    icases ih $$ H0 with ⟨%hwt, H0'⟩
    isplitl []; · ipureintro; exact hwt
    · iexists w, τ', hv₀; isplitl []; · ipureintro; exact hp
      · iexact H0'
  | borrowMut _ _ ih =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%w, %hp, H0⟩
    icases ih $$ H0 with ⟨%hwt, H0'⟩
    isplitl []; · ipureintro; exact hwt
    · iexists w; isplitl []; · ipureintro; exact hp
      · iexact H0'
  | loanShr _ _ _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%qk, %qo, %a, %w, %fli, %hp, Haddr, H0⟩
    icases OwnShrPayload.extract_envSymWTAt_nl $$ H0 with ⟨%hwt, H0'⟩
    isplitl []; · ipureintro; exact hwt
    · iexists qk, qo, a, w, fli; isplitl []; · ipureintro; exact hp
      · iframe Haddr H0'
  | pair _ _ ih₀ ih₁ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%w₀, %w₁, %hw₀, %hw₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H0, H1⟩
    icases ih₀ $$ H0 with ⟨⟨%hwt₀, %hs₀⟩, H0'⟩
    icases ih₁ $$ H1 with ⟨⟨%hwt₁, %hs₁⟩, H1'⟩
    isplitl []
    · ipureintro; refine ⟨fun σ τ hc => ?_, fun ℓ hc => ?_⟩
      · simp only [valContainsSymWithTy, Bool.or_eq_true] at hc; exact hc.elim (hwt₀ σ τ) (hwt₁ σ τ)
      · simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hc; exact hc.elim (hs₀ ℓ) (hs₁ ℓ)
    · iexists w₀, w₁, hw₀, hw₁, fb₀, fb₁, fl₀, fl₁; isplitl []; · ipureintro; exact hp
      · iframe H0' H1'

theorem OwnStateNestedBaseFrameAt.extract_envSymWT_nl
    {γt : LLBC.ThreadId} {E : CoPset} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    {Ω : State} {ρ : SemEnv Eff} {S_sym_ext : SymCtx} :
    OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext ⊢
      ⌜(∀ id v, Ω id = some v → ∀ σ τ, valContainsSymWithTy v σ τ = Bool.true →
          ∃ hv, ρ.getVar (.sym σ) = some hv ∧ DataValHasTy hv (eraseTyData τ)) ∧
        (∀ id v ℓ, Ω id = some v → v.containsBorrowShrRes ℓ = Bool.true →
          qTargets ℓ = none → Ω.containsLoan ℓ)⌝ ∗
      OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext := by
  unfold OwnStateNestedBaseFrameAt OwnStateNested
  iintro ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool,
    %hpin, %edges, %hp, Henv, Habs, Hpool, Hsb⟩
  rcases hp with ⟨⟨hnd, hsb_nd, hsb_some, hproj_some, hls, hpool_sub, hpool_res, hshr_e, hshr_a,
    hqt, hS, hval, hagree, hL_ext, hS_ext, hdag⟩, hedge⟩
  have hid_ex : ∀ {id : Ident} {v : Val},
      OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id v ⊢
        ⌜(∀ σ τ, valContainsSymWithTy v σ τ = Bool.true →
            ∃ hv, ρ.getVar (.sym σ) = some hv ∧ DataValHasTy hv (eraseTyData τ)) ∧
          (∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s))⌝ ∗
        OwnIdEntry γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id v := by
    intro id v; cases id with
    | var x =>
      dsimp only [OwnIdEntry, OwnVarEntry]; iintro ⟨%bi, %v_llbc, %hv, %hpm, Hpt, Hov⟩
      icases OwnValLoanFrac.extract_envSymWTAt_nl $$ Hov with ⟨%hwt, Hov'⟩
      isplitl []; · ipureintro; exact hwt
      · iexists bi, v_llbc, hv; isplitl []; · ipureintro; exact hpm
        · iframe Hpt Hov'
    | unnamed u =>
      dsimp only [OwnIdEntry, OwnAnonEntry]; cases hu : uMap u with
      | some u_pl =>
        iintro ⟨%v_llbc, %hv, %hpm, Han, Hov⟩
        icases OwnValLoanFrac.extract_envSymWTAt_nl $$ Hov with ⟨%hwt, Hov'⟩
        isplitl []; · ipureintro; exact hwt
        · iexists v_llbc, hv; isplitl []; · ipureintro; exact hpm
          · iframe Han Hov'
      | none =>
        iintro ⟨%v_llbc, %hv, %hpm, Hov⟩
        icases OwnValLoanFrac.extract_envSymWTAt_nl $$ Hov with ⟨%hwt, Hov'⟩
        isplitl []; · ipureintro; exact hwt
        · iexists v_llbc, hv; isplitl []; · ipureintro; exact hpm
          · iexact Hov'
  have hmap : ([∗map] id ↦ v ∈ Ω.env, OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id v) ⊢
      ([∗map] id ↦ v ∈ Ω.env, OwnIdEntry γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id v) ∗
      ⌜∀ id v, Ω id = some v →
        (∀ σ τ, valContainsSymWithTy v σ τ = Bool.true →
          ∃ hv, ρ.getVar (.sym σ) = some hv ∧ DataValHasTy hv (eraseTyData τ)) ∧
        (∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s))⌝ := by
    refine (BI.BigSepM.bigSepM_mono fun _ => hid_ex.trans BI.sep_comm.mp).trans ?_
    rw [BI.BigSepM.bigSepM_sep_eq]
    exact BI.sep_mono_right (BI.BigSepM.bigSepM_pure_intro.trans (BI.pure_mono fun h => h))
  icases hmap $$ Henv with ⟨Henv', %henvWT⟩
  isplitl []
  · ipureintro; refine ⟨fun id v hg => (henvWT id v hg).1, fun id v ℓ hg hc hqn => ?_⟩
    obtain ⟨u_pl, hv_s, hSℓ⟩ := (henvWT id v hg).2 ℓ hc
    rcases hagree ℓ u_pl hv_s hqn hSℓ with ⟨_, hfind, _⟩
    exact State.containsLoan_of_containsLoanShr (state_containsLoanShr_of_findSharedLoanVal?_nl hfind)
  · iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
    isplitl []; · ipureintro; exact hpin
    · iexists edges; isplitl []
      · ipureintro
        exact ⟨⟨hnd, hsb_nd, hsb_some, hproj_some, hls, hpool_sub, hpool_res, hshr_e, hshr_a,
          hqt, hS, hval, hagree, hL_ext, hS_ext, hdag⟩, hedge⟩
      · iframe Henv' Habs Hpool Hsb

theorem NestedReorgBaseWF.of_frame_and_abs_nl
    {γt : LLBC.ThreadId} {E : CoPset} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    {Ω : State} {ρ : SemEnv Eff} {S_sym_ext : SymCtx}
    (hwf : PartialStateWF Ω) (hu : Ω.UniqueLoanShr) (hclean : Ω.LoanShrClean)
    (henv_bor : Ω.EnvBorrowsHaveLoan) (hshr_bor : Ω.SharedLoansBorrowsHaveLoan)
    (habs_sym : ∀ σ τ, (∃ A ∈ Ω.abs, ∃ w ∈ A.vals, valContainsSymWithTy w σ τ = Bool.true) →
      ∃ hv, ρ.getVar (.sym σ) = some hv ∧ DataValHasTy hv (eraseTyData τ))
    (hproj : StateProjWF Ω) (hwaits : Ω.WaitsOnWF) (hpend : Ω.PendingProjWF)
    (hslot : Ω.PendingProjSlotWF)
    (habs_nr : ∀ A ∈ Ω.abs, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true) :
    OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext ⊢
      ⌜NestedReorgBaseWF Ω ρ⌝ ∗
      OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext := by
  iintro Hfr
  icases OwnStateNestedBaseFrameAt.extract_envSymWT_nl $$ Hfr with ⟨⟨%henvWT, _⟩, Hfr'⟩
  isplitl []
  · ipureintro
    refine ⟨hwf, hu, hclean, henv_bor, hshr_bor, ?_, hproj, hwaits, hpend, hslot, habs_nr⟩
    intro σ τ hcon
    rcases hcon with ⟨id, v, hg, hc⟩ | hA
    · exact (henvWT id v hg) σ τ hc
    · exact habs_sym σ τ hA
  · iexact Hfr'

theorem OwnStateNestedBaseFrameAt.extract_semWF_nl
    {γt : LLBC.ThreadId} {E : CoPset} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    {Ω : State} {ρ : SemEnv Eff} {S_sym_ext : SymCtx} (hwf : NestedReorgBaseWF Ω ρ) :
    OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext ⊢
      ⌜({ Ω := Ω, ρ := ρ } : EnvStateITree Eff).SemWF⌝ ∗
      OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext := by
  unfold OwnStateNestedBaseFrameAt OwnStateNested
  iintro ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool,
    %hpin, %edges, %hp, Henv, Habs, Hpool, Hsym⟩
  have hmono : OwnAbsListNested (GF := GF) γt E L S S_sym ρ ctx fracsReq fracsOut Ω.abs
        (edgesExtraOuts edges) (edgesExtraIns edges)
        (edgesExtraShrOuts edges) (edgesExtraShrIns edges) ⊢
      ⌜∀ B ∈ Ω.abs, ∃ f, ρ.getBack B.absId = some f⌝ ∗
      OwnAbsListNested γt E L S S_sym ρ ctx fracsReq fracsOut Ω.abs
        (edgesExtraOuts edges) (edgesExtraIns edges)
        (edgesExtraShrOuts edges) (edgesExtraShrIns edges) := by
    have hent : ∀ {A : RegionAbs},
        OwnAbsEntryNested (GF := GF) γt E L S S_sym ρ ctx (fracsReq A.absId) (fracsOut A.absId) A
          (edgesExtraOuts edges A.absId) (edgesExtraIns edges A.absId)
          (edgesExtraShrOuts edges A.absId) (edgesExtraShrIns edges A.absId) ⊢
          ⌜∃ f, ρ.getBack A.absId = some f⌝ ∗
          OwnAbsEntryNested γt E L S S_sym ρ ctx (fracsReq A.absId) (fracsOut A.absId) A
            (edgesExtraOuts edges A.absId) (edgesExtraIns edges A.absId)
            (edgesExtraShrOuts edges A.absId) (edgesExtraShrIns edges A.absId) := by
      intro A; dsimp only [OwnAbsEntryNested]
      iintro ⟨Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
        ⟨%hback, %hq, %hdisj, %hext⟩, Hraw, Hpsh, Hpmut, Hres, Hboth⟩
      isplitl []; · ipureintro; exact ⟨v_back, hback⟩
      · iframe Hag
        iexists v_back, rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
        isplitl []; · ipureintro; exact ⟨hback, hq, hdisj, hext⟩
        · iframe Hraw Hpsh Hpmut Hres Hboth
    dsimp only [OwnAbsListNested]
    refine (BI.BigSepL.bigSepL_mono fun {_ _} _ => hent).trans ?_
    refine BI.BigSepL.bigSepL_sep_eqv.1.trans (BI.sep_mono_left ?_)
    exact BI.BigSepL.bigSepL_pure_intro.trans (BI.pure_mono fun h B hB =>
      let ⟨k, hk⟩ := List.mem_iff_getElem?.mp hB; h k B hk)
  icases hmono $$ Habs with ⟨%habs_bound, Habs'⟩
  isplitl []
  · ipureintro; exact ⟨sym_bound_of_stateSymWT_nl hwf.symWT, habs_bound⟩
  · iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
    isplitl []; · ipureintro; exact hpin
    · iexists edges; isplitl []; · ipureintro; exact hp
      · iframe Henv Habs' Hpool Hsym

end AssignFinishAndWF

/-! ## Section 2D: Nested Call Execution Helpers & `WaitsOnWF`/`PendingProjWF`/`ProjOutputNested` WF -/

section CallExecHelpersNL

open LeanDev.LLBC.Iris

private theorem copyVal_containsSym_false_nl {m : LLBCSharp.SymMode} {Ω : LLBCSharp.State}
    {σ : LLBCSharp.SymId} (hnot : ¬ Ω.FreshSym σ) :
    ∀ {u v_c : LLBCSharp.Val}, LLBCSharp.CopyVal m Ω u v_c → u.containsSym σ = Bool.false →
      v_c.containsSym σ = Bool.false := by
  intro u v_c hcopy hu
  induction hcopy with
  | scalar _ | rawPtr _ _ _ => exact hu
  | sharedBorrow _ _ => exact hu
  | sharedLoan _ ih => exact ih hu
  | sumLeft _ ih | sumRight _ ih => exact ih hu
  | pair _ _ _ ih₀ ih₁ =>
    simp only [LLBCSharp.Val.containsSym, Bool.or_eq_false_iff] at hu ⊢
    exact ⟨ih₀ hu.1, ih₁ hu.2⟩
  | sym _ hfresh _ =>
    simp only [LLBCSharp.Val.containsSym, beq_eq_false_iff_ne]
    exact fun he => hnot (he ▸ hfresh)

private theorem val_containsSym_update_bot_fwd_nl {σ : LLBCSharp.SymId} {τ_b : LLBCSharp.Ty}
    {vh : LLBCSharp.ValHole} {v w' : LLBCSharp.Val}
    (hupd : v.update vh (.bot τ_b) = some w')
    (hc : w'.containsSym σ = Bool.true) : v.containsSym σ = Bool.true := by
  rcases val_containsSym_update_nl hupd hc with h | hbot
  · exact h
  · simp [LLBCSharp.Val.containsSym] at hbot

private theorem extSymCtxPin_of_update_nonAbs_bot_nl {S_sym_ext S_sym : SymCtx}
    {Ω Ω' : LLBCSharp.State} {h : LLBCSharp.Hole} {u : LLBCSharp.Val} {τ_b : LLBCSharp.Ty}
    (hna : h.insideAbs = Bool.false) (hpin : ExtSymCtxPin S_sym_ext S_sym Ω)
    (hlook : Ω.lookup h = some u) (hupd : Ω.update h (.bot τ_b) = some Ω') :
    ExtSymCtxPin S_sym_ext S_sym Ω' := by
  intro σ sr hs
  obtain ⟨⟨A, hA, τ, R, hp⟩, hnl, hnv, hss⟩ := hpin σ sr hs
  obtain ⟨id₀, v_r, v_r', _, hid, _, hvu, rfl⟩ :=
    id_lookup_update_of_insideAbs_false hna hlook hupd
  refine ⟨⟨A, by simpa [LLBCSharp.State.set_abs] using hA, τ, R, hp⟩,
    fun A' hA' => hnl A' (by simpa [LLBCSharp.State.set_abs] using hA'), ?_, hss⟩
  rintro (⟨id', w', hg', hc'⟩ | ⟨B, hB, hc'⟩)
  · rw [LLBCSharp.State.set_apply] at hg'; split at hg'
    · rename_i heq; rw [beq_iff_eq] at heq; subst id'; cases hg'
      exact hnv (.inl ⟨id₀, v_r, hid, val_containsSym_update_bot_fwd_nl hvu hc'⟩)
    · exact hnv (.inl ⟨id', w', hg', hc'⟩)
  · exact hnv (.inr ⟨B, by simpa [LLBCSharp.State.set_abs] using hB, hc'⟩)

theorem evalOp_preserves_extSymCtxPin_nl {m : LLBCSharp.SymMode} {S_sym_ext S_sym : SymCtx}
    {Ω Ω' : LLBCSharp.State} {op : LLBCSharp.Operand} {v : LLBCSharp.Val}
    (hpin : ExtSymCtxPin S_sym_ext S_sym Ω) (hev : LLBCSharp.EvalOp m Ω op v Ω') :
    ExtSymCtxPin S_sym_ext S_sym Ω' ∧ (∀ σ sr, S_sym_ext σ = some sr → v.containsSym σ = Bool.false) := by
  induction hev with
  | @move Ω_a Ω_b p h u hr hl _ hu _ =>
    have hna := ResolvePlace.insideAbs_false_of_ne_imm hr (by decide)
    refine ⟨extSymCtxPin_of_update_nonAbs_bot_nl hna hpin hl hu, fun σ sr hs => ?_⟩
    exact Bool.eq_false_iff.mpr fun hc =>
      (hpin σ sr hs).2.2.1 (EnvStateITree.containsValsSym_of_lookup hl hc)
  | @copy Ω_a p u v_c hread hcopy =>
    refine ⟨hpin, fun σ sr hs => ?_⟩
    obtain ⟨⟨A, hA, τ, R, hp⟩, _, hnv, _⟩ := hpin σ sr hs
    cases hread with | @mk h _ hl _ =>
    have hv₀ : u.containsSym σ = Bool.false :=
      Bool.eq_false_iff.mpr fun hc => hnv (EnvStateITree.containsValsSym_of_lookup hl hc)
    have hcon : Ω_a.containsSym σ := .inr ⟨A, hA, by
      simp only [LLBCSharp.RegionAbs.containsSym, LLBCSharp.RegionAbs.containsProjsSym,
        Bool.or_eq_true, List.any_eq_true]
      exact .inr ⟨_, hp, by simp [LLBCSharp.AbsProj.containsSym]⟩⟩
    exact copyVal_containsSym_false_nl (fun hfr => hfr hcon) hcopy hv₀
  | const _ => exact ⟨hpin, fun _ _ _ => rfl⟩
  | sumLeft _ ih | sumRight _ ih => exact ih hpin
  | pair _ _ _ ih₀ ih₁ =>
    obtain ⟨hpin₁, hv₀⟩ := ih₀ hpin
    obtain ⟨hpin₂, hv₁⟩ := ih₁ hpin₁
    exact ⟨hpin₂, fun σ sr hs => by simp [LLBCSharp.Val.containsSym, hv₀ σ sr hs, hv₁ σ sr hs]⟩

theorem evalArgs_preserves_extSymCtxPin_nl {m : LLBCSharp.SymMode} {S_sym_ext S_sym : SymCtx} :
    ∀ {Ω₀ Ω₁ : LLBCSharp.State} {ops : List LLBCSharp.Operand} {vs : List LLBCSharp.Val},
      ExtSymCtxPin S_sym_ext S_sym Ω₀ →
      LLBCSharp.EvalArgs m Ω₀ ops vs Ω₁ →
      ExtSymCtxPin S_sym_ext S_sym Ω₁ ∧
        (∀ σ sr, S_sym_ext σ = some sr → ∀ v ∈ vs, v.containsSym σ = Bool.false)
  | _, _, _, _, hpin, .nil _ => ⟨hpin, fun _ _ _ _ hv => by cases hv⟩
  | _, _, _, _, hpin, .cons h₀ hrest => by
    obtain ⟨hpin₁, hv₀⟩ := evalOp_preserves_extSymCtxPin_nl hpin h₀
    obtain ⟨hpin₂, hvs⟩ := evalArgs_preserves_extSymCtxPin_nl hpin₁ hrest
    exact ⟨hpin₂, fun σ sr hs v hv => by
      rcases List.mem_cons.mp hv with rfl | htl
      · exact hv₀ σ sr hs
      · exact hvs σ sr hs v htl⟩

private theorem evalOp_containsSym_mono_nl {m : LLBCSharp.SymMode} {Ω₀ Ω₁ : LLBCSharp.State}
    {op : LLBCSharp.Operand} {v : LLBCSharp.Val} (heval : LLBCSharp.EvalOp m Ω₀ op v Ω₁) :
    ∀ {σ : LLBCSharp.SymId}, Ω₁.containsSym σ → Ω₀.containsSym σ := by
  induction heval with
  | copy | const => exact fun h => h
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ => exact fun h => ih₀ (ih₁ h)
  | move hr hl _ hu _ =>
    intro σ hc
    have hna := ResolvePlace.insideAbs_false_of_ne_imm hr (by decide)
    obtain ⟨id₀, v_r, v_r', _, hid, _, hvu, rfl⟩ := id_lookup_update_of_insideAbs_false hna hl hu
    rcases hc with ⟨id', w', hg', hc'⟩ | ⟨A, hA, hc'⟩
    · rw [State.set_apply] at hg'; split at hg'
      · rename_i heq; rw [beq_iff_eq] at heq; subst id'; cases hg'
        exact .inl ⟨id₀, v_r, hid, val_containsSym_update_bot_fwd_nl hvu hc'⟩
      · exact .inl ⟨id', w', hg', hc'⟩
    · exact .inr ⟨A, by simpa [State.set_abs] using hA, hc'⟩

private theorem evalArgs_containsSym_mono_nl {m : LLBCSharp.SymMode} :
    ∀ {Ω₀ Ω₁ : LLBCSharp.State} {ops : List LLBCSharp.Operand} {vs : List LLBCSharp.Val},
      LLBCSharp.EvalArgs m Ω₀ ops vs Ω₁ →
      ∀ {σ : LLBCSharp.SymId}, Ω₁.containsSym σ → Ω₀.containsSym σ
  | _, _, _, _, .nil _, _, h => h
  | _, _, _, _, .cons h₀ hrest, _, h =>
    evalOp_containsSym_mono_nl h₀ (evalArgs_containsSym_mono_nl hrest h)

theorem evalArgsEnvI_props_nl {E : LeanDev.ITree.Effect} {m : LLBCSharp.SymMode} :
    ∀ {S₀ S₁ : LLBCSharp.EnvStateITree E} {ops : List LLBCSharp.Operand} {vs : List LLBCSharp.Val},
      LLBCSharp.EvalArgsEnvI m S₀ ops vs S₁ →
      EnvStepRel S₀.Ω S₁.Ω ∧ S₁.Ω.abs = S₀.Ω.abs ∧
      (∀ a, S₁.ρ.getBack a = S₀.ρ.getBack a) ∧
      (∀ x, S₁.ρ.getVar x ≠ S₀.ρ.getVar x → ∃ σ, x = .sym σ ∧ S₁.Ω.FreshSym σ) ∧
      (∀ y, (∀ σ, y ≠ .sym σ) → S₁.ρ.getVar y = S₀.ρ.getVar y)
  | S₀, _, _, _, .nil _ => ⟨EnvStepRel.refl _, rfl, fun _ => rfl, fun _ h => False.elim (h rfl), fun _ _ => rfl⟩
  | S₀, S₂, _, _, @LLBCSharp.EvalArgsEnvI.cons _ _ _ S_mid _ _ _ _ _ h₀ hrest => by
    obtain ⟨hstep₀, habs₀⟩ := EvalOpEnvI.envStepRel_and_abs h₀
    obtain ⟨hstep₁, habs₁, hback₁, hchg₁, hne₁⟩ := evalArgsEnvI_props_nl hrest
    refine ⟨EnvStepRel.trans hstep₀ hstep₁, habs₁.trans habs₀,
      fun a => (hback₁ a).trans (EvalOpEnvI.getBack_eq h₀ a), ?_,
      fun y hy => (hne₁ y hy).trans (EvalOpEnvI.lookup?_eq_of_ne_sym h₀ hy)⟩
    intro x hx
    cases x with
    | prog _ => exact absurd ((hne₁ _ (fun _ h => by cases h)).trans
        (EvalOpEnvI.lookup?_eq_of_ne_sym h₀ (fun _ h => by cases h))) hx
    | anon _ => exact absurd ((hne₁ _ (fun _ h => by cases h)).trans
        (EvalOpEnvI.lookup?_eq_of_ne_sym h₀ (fun _ h => by cases h))) hx
    | sym σ =>
      by_cases hmid : S₂.ρ.getVar (.sym σ) = S_mid.ρ.getVar (.sym σ)
      · have hne0 : S_mid.ρ.getVar (.sym σ) ≠ S₀.ρ.getVar (.sym σ) := hmid ▸ hx
        have hfr := EvalOpEnvI.lookup?_symVar_of_changed h₀ hne0
        exact ⟨σ, rfl, fun hc => hfr.2
          (evalOp_containsSym_mono_nl h₀.toEvalOp
            (evalArgs_containsSym_mono_nl (EvalArgsEnvI.toEvalArgs hrest) hc))⟩
      · obtain ⟨σ', hσ, hfr₁⟩ := hchg₁ (.sym σ) hmid
        cases hσ; exact ⟨σ, rfl, hfr₁⟩

theorem state_lookup_pushAbsList_of_insideAbs_false_nl (Ω : LLBCSharp.State) (As : List RegionAbs) :
    ∀ {h : Hole}, h.insideAbs = Bool.false →
      (Ω.pushAbsList As).lookup h = Ω.lookup h
  | .id _, _ => rfl
  | .abs _ _, habs => by simp [Hole.insideAbs] at habs
  | .step h' δ, habs => by
    simp only [Hole.insideAbs] at habs
    cases δ <;> simp only [State.lookup, state_lookup_pushAbsList_of_insideAbs_false_nl Ω As habs]

theorem resolvePlace_pushAbsList_of_ne_imm_nl {Ω : LLBCSharp.State} {As : List RegionAbs}
    {k : Cap} {p : Place} {h : Hole} (hk : k ≠ .imm) (hr : ResolvePlace (Ω.pushAbsList As) k p h) :
    ResolvePlace Ω k p h := by
  refine (@ResolvePlace.rec (Ω.pushAbsList As)
    (fun k p h _ => k ≠ .imm → h.insideAbs = Bool.false ∧ ResolvePlace Ω k p h)
    (fun k p h _ => k ≠ .imm → h.insideAbs = Bool.false ∧ ResolvePlaceIn Ω k p h)
    (fun {k' x τ} hdom _ => ⟨rfl, .base (by simpa [State.inDom, State.pushAbsList, State.get?] using hdom)⟩)
    (fun _ _ ih hk' => ⟨(ih hk').1, .projPairFst (ih hk').2
      (by rwa [← state_lookup_pushAbsList_of_insideAbs_false_nl Ω As (ih hk').1])⟩)
    (fun _ _ hfst ih hk' => ⟨(ih hk').1, .projPairSnd (ih hk').2
      (by rwa [← state_lookup_pushAbsList_of_insideAbs_false_nl Ω As (ih hk').1]) hfst⟩)
    (fun _ _ ih hk' => ⟨(ih hk').1, .projSumLeft (ih hk').2
      (by rwa [← state_lookup_pushAbsList_of_insideAbs_false_nl Ω As (ih hk').1])⟩)
    (fun _ _ ih hk' => ⟨(ih hk').1, .projSumRight (ih hk').2
      (by rwa [← state_lookup_pushAbsList_of_insideAbs_false_nl Ω As (ih hk').1])⟩)
    (fun hkm _ _ ih hk' => ⟨(ih hk').1, .derefMutBorrow hkm (ih hk').2
      (by rwa [← state_lookup_pushAbsList_of_insideAbs_false_nl Ω As (ih hk').1])⟩)
    (fun _ _ _ _ hk' => absurd rfl hk')
    (fun _ ih hk' => ⟨(ih hk').1, .sub (ih hk').2⟩)
    (fun _ _ _ hk' => absurd rfl hk') _ _ _ hr hk).2

section IrisCallExecHelpersNL

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

theorem lwp_call_cps_or_panic_nl {γt : LLBC.ThreadId} {s : Iris.Stuckness} {E : CoPset}
    {dest : PL.Iris.Expr} {fnName : LLBCSharp.FunName} {args : List PL.Iris.Expr}
    {Φ : PL.Iris.RtVal → IProp GF} :
    LLBC.Iris.LWP γt (PL.Iris.Expr.call fnName args) s E (fun w =>
      iprop((∃ v, ⌜w = .val v⌝ ∗ LLBC.Iris.LWP γt (.store dest (.val (.val v))) s E Φ) ∨
            (⌜w = .eff .panic⌝ ∗ Φ (.eff .panic)))) ⊢
      LLBC.Iris.LWP γt (.store dest (.call fnName args)) s E Φ := by
  change _ ⊢ LLBC.Iris.LWP γt ((PL.Iris.EctxItem.storeR dest).fillItem (.call fnName args)) s E Φ
  iintro Hcall
  iapply (lwp_bind_fillItem (.storeR dest))
  iapply lwp_wand $$ Hcall
  iintro %w Hw
  icases Hw with (Hval | Hpan)
  · icases Hval with ⟨%v, %hw, Hcont⟩
    subst hw
    dsimp only [PL.Iris.EctxItem.fillItem]
    iexact Hcont
  · icases Hpan with ⟨%hw, Hpan⟩
    subst hw
    unfold LWP; iintro Hth
    iapply (PL.Iris.wp_bubble_eff (Ki := .storeR dest) rfl)
    iintro !>; iframe Hth Hpan

theorem unpack_anon_ownVal_list_nl {γt : LLBC.ThreadId} {E : CoPset} :
    ∀ {pls : List PL.PLVal} {llbcs : List LLBC.Val} {anons : List LLBC.Unnamed},
      pls.length = llbcs.length → pls.length = anons.length →
      ([∗list] p ∈ pls.zip (llbcs.zip anons),
        LLBC.Iris.HasValConcretizes p.2.1 p.1 ∗ (p.2.2 ↦anon[γt] p.2.1)) ⊢
      LLBC.Iris.LUpd γt E
        iprop(⌜∀ v ∈ llbcs, v.isLLBC = Bool.true⌝ ∗
          ([∗list] p ∈ pls.zip llbcs, LLBC.Iris.ownVal (GF := GF) γt p.2 p.1))
  | [], [], [], _, _ => by
    simp only [List.zip_nil_left, BI.bigSepL]
    iintro _
    iapply LLBC.Iris.LUpd_intro
    isplitl []
    · ipureintro; intro _ h; cases h
    · exact .rfl
  | _ :: pls', _ :: llbcs', _ :: anons', hp, ha => by
    simp only [List.zip_cons_cons, BI.bigSepL]
    iintro ⟨⟨Hvc, Han⟩, Hrest⟩
    unfold LLBC.Iris.LUpd
    iintro Hth
    ihave H1 := llbcThread_unpack_anon_ownVal_bupd (GF := GF) (γt := γt) $$ Hth Hvc Han
    imod H1 with ⟨Hth', %his, Hown⟩
    have Hrest' := unpack_anon_ownVal_list_nl (γt := γt) (E := E) (Nat.succ.inj hp) (Nat.succ.inj ha)
    unfold LLBC.Iris.LUpd at Hrest'
    ihave H2 := Hrest' $$ Hrest Hth'
    imod H2 with ⟨Hth'', %his_rest, Howns⟩
    imodintro; iframe Hth''; isplitl []
    · ipureintro; intro v hv
      rcases List.mem_cons.mp hv with rfl | htl
      · exact his
      · exact his_rest v htl
    · iframe Hown Howns
  | [], _ :: _, _, hp, _ | _ :: _, [], _, hp, _ | [], _, _ :: _, _, hp
  | _ :: _, _, [], _, hp => by simp at hp

theorem callSymbolic_peek_dest_nl
    {γt : LLBC.ThreadId} {M : CoPset} {env : PL.Iris.VarEnv}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_held qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {symBs_held : List LLBCSharp.SymId}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω₀ Ω_n Ω_abs : LLBCSharp.State} {ρ₀ : SemEnv Eff}
    {dest : LLBCSharp.Place} {h : LLBCSharp.Hole} {v_p : LLBCSharp.Val} {As : List LLBCSharp.RegionAbs}
    (henv : EnvMatchesBMap bMap env)
    (hstep : EnvStepRel Ω₀ Ω_n)
    (habs : Ω_abs = Ω_n.pushAbsList As)
    (hres : LLBCSharp.ResolvePlace Ω_abs .mut dest h)
    (hlook : Ω_abs.lookup h = some v_p)
    (hoverwrite : v_p.canOverwriteInAssign = Bool.true) :
    OwnIntermNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool f_held qTargets ls_pool symBs_held L_ext S_ext Ω₀ ρ₀ ⊢
      OwnIntermNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool f_held qTargets ls_pool symBs_held L_ext S_ext Ω₀ ρ₀ ∗
      ⌜v_p.isBot = Bool.false →
        ∃ hv_p, LLBCSharp.translatePlaceITree Ω₀ dest ρ₀ = LeanDev.ITree.ITree.ret hv_p ∧
          ∃ hv_r, ρ₀.getVar (.prog dest.rootVar) = some hv_r ∧
            dataValLookup? hv_r (holeToValHole h) = some hv_p⌝ := by
  have hna : h.insideAbs = Bool.false :=
    ResolvePlace.insideAbs_false_of_ne_imm hres (by decide)
  have hlook_n : Ω_n.lookup h = some v_p := by
    rw [habs] at hlook
    exact (state_lookup_pushAbsList_of_insideAbs_false_nl Ω_n As hna).symm.trans hlook
  have hres_n : LLBCSharp.ResolvePlace Ω_n .mut dest h := by
    rw [habs] at hres
    exact resolvePlace_pushAbsList_of_ne_imm_nl (by decide) hres
  obtain ⟨hres₀, hlk₀⟩ := ResolvePlace.of_envStepRel_ne_imm hstep (by decide) hres_n
  obtain ⟨v_p₀, hlook₀, hrel_p⟩ := hlk₀ v_p hlook_n
  obtain ⟨v_root₀, hv_root₀⟩ := ResolvePlace.rootVar_lookup_isSome hres₀
  iintro Hint
  icases OwnIntermNested.focus_var_env (x := dest.rootVar) henv hv_root₀ $$ Hint with
    ⟨%bi, %v_llbc, %hv_root, ⟨%hb, %_, %hρ_root⟩, Hpt, Hv, Hclose⟩
  icases ownValLoanFrac_valMatchesLLBC_peek_nl $$ Hv with ⟨Hv, %hvm⟩
  have hlu_pure : v_p.isBot = Bool.false →
      ∃ hv_p, LLBCSharp.translatePlaceITree Ω₀ dest ρ₀ = LeanDev.ITree.ITree.ret hv_p ∧
        ∃ hv_r, ρ₀.getVar (.prog dest.rootVar) = some hv_r ∧
          dataValLookup? hv_r (holeToValHole h) = some hv_p := by
    intro hnb
    have hv_strip : v_p.stripLoans = v_p := by
      cases v_p with
      | loanShr _ _ => simp [LLBCSharp.Val.canOverwriteInAssign, LLBCSharp.Val.hasOuterLoan] at hoverwrite
      | _ => rfl
    have hnb_s : v_p.stripLoans.isBot = false ∧ ∀ ℓ τ, v_p.stripLoans ≠ .loanMut ℓ τ := by
      refine ⟨by rw [hv_strip]; exact hnb, fun ℓ τ hc => ?_⟩
      rw [hv_strip] at hc; subst hc
      simp [LLBCSharp.Val.canOverwriteInAssign, LLBCSharp.Val.hasOuterLoan] at hoverwrite
    obtain ⟨hnb₀, hnm₀⟩ := hrel_p.stripLoans_not_bot_not_loanMut hnb_s.1 hnb_s.2
    have hnb_r₀ : v_root₀.isBot = false :=
      ResolvePlace.root_isBot_false hres₀ hlook₀ hnb₀ hv_root₀
    have hρ₀ : ρ₀.getVar (.prog dest.rootVar) = some hv_root := hρ_root hnb_r₀
    obtain ⟨hv_p, hd_lu, htr_p⟩ := ValMatchesLLBC.translatePlace_of_envStepRel hvm
      (EnvStepRel.refl Ω₀) hres₀ (by decide) hv_root₀ hlook₀ hnb₀ hnm₀ hρ₀
      (by simpa [SemEnv.getVar] using hρ₀) (fun _ _ => rfl)
    exact ⟨hv_p, htr_p, hv_root, hρ₀, hd_lu⟩
  isplitl [Hpt Hv Hclose]
  · iapply Hclose; iframe Hpt Hv
  · ipureintro; exact hlu_pure

end IrisCallExecHelpersNL

end CallExecHelpersNL

end LeanDev.LLBCSharp.IrisWP
