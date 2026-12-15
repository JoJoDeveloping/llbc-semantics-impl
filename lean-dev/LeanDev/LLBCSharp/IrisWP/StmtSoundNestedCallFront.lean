import LeanDev.LLBCSharp.IrisWP.StmtSoundNestedCallTop
import LeanDev.LLBCSharp.IrisWP.StmtSoundNestedDriver

/-!
# Stage 1b Shared Call Front-End (`StmtSoundNestedCallFront`)

Shared call-site front-end bridging `StmtSoundNestedDriver.CallNestedSoundProp` to the two
post-call assignment hooks:
- `FlatCallPostHook`: matches `call_flat_in_nested_post_assign` (`InstSig.mk` / `nestedInner = []`),
- `NestedCallPostHook`: matches `call_nested_post_assign` (`InstSig.mkNested` / `nestedInner ≠ []`),

executing `evalArgs_lwp_nested_sound` → `callArgsNested_extract` → `ProgFnSpecsNested`
(`lwp_call_eval_args`, `lwp_call_cps_or_panic_nl`, `funSpecPostNested`) and dispatching into
the flat or nested post-call hook.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

section NestedCallFrontHooks

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

/-- Local alias for `OwnStateNested.UniversalNestedCtxWF`. -/
abbrev UniversalNestedCtxWFFront {GF : BundledGFunctors} (ctx : NestedResCtx GF) : Prop :=
  UniversalNestedCtxWF ctx

/-- Hook type matching `call_flat_in_nested_post_assign` (`StmtSoundNestedCallFinal`). -/
def FlatCallPostHook (GF : BundledGFunctors) [LLBC.Iris.LLBCGS hlc GF]
    (Eff : LeanDev.ITree.Effect) [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (CtxWF : NestedResCtx GF → Prop) : Prop :=
  ∀ {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset} {env : PL.Iris.VarEnv}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {ctx : NestedResCtx GF}
    {fracsEnv' loanFracsEnv : Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool' : FracMap} {ls_pool : List Loan}
    {inSymBs : List SymId}
    {Ω₀ Ω_n Ω_abs Ω' : State} {ρ_n ρ_backs : SemEnv Eff}
    {fd : FunDecl} {args : List Operand} {argVals : List Val} {arg_llbcs : List LLBC.Val}
    {As : List RegionAbs} {v_out v_p : Val} {dest : Place} {h : Hole} {u : Unnamed}
    {v_ret_llbc : LLBC.Val} {vs_ret : PL.PLVal} {hv_ret dv_p : DataVal}
    {backHVs : List (BackClosure Eff)}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {symShrs allShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {R : Type} {k : ContITree Eff R} {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Ψ : R → IProp GF},
    (∀ (ctx : NestedResCtx GF) consumers' edgeChildTys',
      CtxWF ctx → CtxWF { ctx with consumers := consumers', edgeChildTys := edgeChildTys' }) →
    CtxWF ctx →
    EnvMatchesBMap bMap env →
    EnvStepRel Ω₀ Ω_n →
    (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → Ω₀.containsLoan ℓ) →
    ExtSymCtxPin S_sym_ext S_sym Ω₀ →
    PartialStateWF Ω₀ → Ω₀.UniqueLoanShr → Ω₀.LoanShrClean →
    Ω₀.EnvBorrowsHaveLoan → Ω₀.SharedLoansBorrowsHaveLoan →
    StateProjWF Ω₀ → Ω₀.WaitsOnWF → Ω₀.PendingProjWF →
    Ω₀.PendingProjSlotWF →
    (∀ A ∈ Ω₀.abs, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true) →
    Ω₀.StaticRegionsWF →
    Ω_n.abs = Ω₀.abs →
    fd.regions.Nodup →
    (∀ ρ ∈ fd.retTy.nonStaticRegions, ρ ∈ fd.regions) →
    nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = [] →
    wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true →
    (fd.params.map Prod.snd).all (fun τ => !τ.hasNestedMut) = Bool.true →
    fd.retTy.hasNestedMut = Bool.false →
    (∀ A ∈ As, A.isStatic = Bool.false → LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true →
      A.noPureShr = Bool.false → !fd.emitBack = Bool.true) →
    EvalArgs .llbcSharp Ω₀ args argVals Ω_n →
    InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As v_out →
    Ω_abs = Ω_n.pushAbsList As →
    ResolvePlace Ω_abs .mut dest h → Ω_abs.lookup h = some v_p →
    v_p.canOverwriteInAssign = Bool.true →
    Ω_abs.update h v_out = some Ω' → Ω' (.unnamed u) = none →
    v_p.sizeof = dest.ty.sizeof → v_out.sizeof = dest.ty.sizeof →
    (v_ret_llbc.isLLBC = Bool.true ∧ v_ret_llbc.hasOuterLoan = Bool.false ∧
      v_ret_llbc.sizeof = fd.retTy.sizeof ∧ vs_ret.length = fd.retTy.sizeof) →
    TyMatchesLLBC fd.retTy v_ret_llbc hv_ret →
    ShrTokMatch shrRets (llbcShrLeaves fd.retTy v_ret_llbc hv_ret) →
    backHVs.length = (if fd.hasNonStaticMutSignature = Bool.true then fd.regions.length else 0) →
    (∀ x, ρ_backs.getVar (.prog x) = ρ_n.getVar (.prog x)) →
    (∀ σ, ρ_backs.getVar (.sym σ) = ρ_n.getVar (.sym σ)) →
    (∀ u', ρ_backs.getVar (.anon u') = ρ_n.getVar (.anon u')) →
    (∀ A ∈ Ω_n.abs, ρ_backs.getBack A.absId = ρ_n.getBack A.absId) →
    (let effBackHVs := if fd.hasNonStaticMutSignature = Bool.true then backHVs
      else fd.regions.map (fun _ => unitBackITreeNested)
     ∀ (idx : Nat) (A : RegionAbs) b, (As.filter (!·.isStatic))[idx]? = some A → effBackHVs[idx]? = some b →
      ρ_backs.getBack A.absId = some b) →
    (∀ A ∈ As, A.isStatic = Bool.true → (ρ_backs.getBack A.absId).isSome = Bool.true) →
    (v_p.isBot = Bool.false →
      ρ_n.getVar (.anon u) = some dv_p ∧
      ∃ hv_r, ρ_n.getVar (.prog dest.rootVar) = some hv_r ∧
        dataValLookup? hv_r (holeToValHole h) = some dv_p) →
    (∀ σ τ, (∃ A ∈ Ω_n.abs, ∃ w ∈ A.vals, valContainsSymWithTy w σ τ = Bool.true) →
      ∃ hv, ρ_n.getVar (.sym σ) = some hv ∧ DataValHasTy hv (eraseTyData τ)) →
    fd.params.length = arg_llbcs.length →
    (allShrs.filter (·.1 != staticRegion)).Perm (inShrs.map (fun x => (x.1, L x.2.1, x.2.2)) ++ symShrs) →
    (∀ x ∈ inShrs, x.1 ∈ fd.regions ∧ Ω_n.containsLoanShr x.2.1 ∧
      ∃ hv_s, S x.2.1 = some (x.2.2.2, hv_s)) →
    (∀ x ∈ symShrs, x.1 ∈ fd.regions) →
    (∀ σ, σ ∈ argVals.flatMap valAllSymBs → σ ∈ inSymBs) →
    (∀ r ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        ps_dir ps_nest projs_in pipe_in →
      ∀ p ∈ projs_in, p.isPending = Bool.false →
        ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true)) →
    (∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        ps_dir ps_nest projs_in pipe_in →
      ∀ ℓ, (ps_dir ++ ps_nest).any (Val.containsBorrowShrRes ℓ) = Bool.true ↔
        ∃ x ∈ inShrs, x.1 = r ∧ x.2.1 = ℓ) →
    (∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        ps_dir ps_nest projs_in pipe_in →
      (projs_in.filterMap AbsProj.projBorrowsSlotData?).length =
        ((fd.params.zip arg_llbcs |>.flatMap (fun q => llbcMutProjSlotsAt r q.1.2 q.2)) ++
          (fd.params.zip (argVals.zip arg_llbcs) |>.flatMap
            (fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2))).length) →
    (∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        ps_dir ps_nest projs_in pipe_in →
      List.Forall₂
        (fun kp sl => kp.1 = L sl.1 ∧ kp.2 = sl.2)
        (llbcBorrowsOutListAtNested r fd.params arg_llbcs)
        (ps_dir.flatMap activeBorrowMutTys)) →
    (∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        ps_dir ps_nest projs_in pipe_in →
      ∀ hvs : List DataVal,
        hvs.length = ((fd.params.zip arg_llbcs |>.flatMap (fun q => llbcMutProjSlotsAt r q.1.2 q.2)) ++
          (fd.params.zip (argVals.zip arg_llbcs) |>.flatMap
            (fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2))).length →
        concreteProjMut (GF := GF) γt r
          ((fd.params.zip arg_llbcs |>.flatMap (fun q => llbcMutProjSlotsAt r q.1.2 q.2)) ++
           (fd.params.zip (argVals.zip arg_llbcs) |>.flatMap
            (fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2))) hvs ⊢
          absProjMutOutputs (GF := GF) γt S_sym projs_in hvs) →
    (∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        ps_dir ps_nest projs_in pipe_in →
      rawShrTokBag (GF := GF) γt (shrTokAt r symShrs) ∗
        concreteProjShr γt r (fd.params.zip arg_llbcs |>.flatMap
          (fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2)) ⊢
        absProjShrOutputs (GF := GF) γt S_sym projs_in) →
    (let effBackHVs := if fd.hasNonStaticMutSignature = Bool.true then backHVs
      else fd.regions.map (fun _ => unitBackITreeNested)
     OwnIntermNested (GF := GF) γt E L S S_sym uMap bMap ctx fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool' (shrFoldNested inShrs) qTargets ls_pool inSymBs L_ext S_ext Ω_n ρ_n -∗
      LLBC.Iris.ownVal γt v_ret_llbc vs_ret -∗
      rawShrTokBag γt (shrRets.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) -∗
      ([∗list] p ∈ fd.regions.zip effBackHVs,
        if fd.hasProjSig = Bool.true then
          ConcreteAbsInterpProjG γt E p.1 (llbcLoansAt p.1 fd.retTy v_ret_llbc)
            (llbcMutProjSlotsAt p.1 fd.retTy v_ret_llbc) (adtShrSlotsAt p.1 fd.retTy v_ret_llbc)
            (llbcBorrowsOutListAt p.1 fd.params arg_llbcs)
            (fd.params.zip arg_llbcs |>.flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
            (fd.params.zip arg_llbcs |>.flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
            (shrTokAt p.1 shrRets) (shrTokAt p.1 allShrs) p.2 !fd.emitBack
        else
          ConcreteAbsInterpG γt E (llbcLoansAt p.1 fd.retTy v_ret_llbc)
            (fd.params.zip arg_llbcs |>.flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
            (shrTokAt p.1 shrRets) (shrTokAt p.1 allShrs) p.2 !fd.emitBack) -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail
        (bindValSymsValITree (v_out.expandShrLoans As) hv_ret
          (fun ρ_sym => LeanDev.ITree.ITree.bind
            (translatePlaceUpdateITree Ω₀ dest (fun _ => .ret hv_ret) ρ_sym)
            fun dv_upd => k (ρ_sym.setVar (.prog dest.rootVar) dv_upd))
          ρ_backs)
        Ψ -∗
      LLBC.Iris.LWP γt
        ((LLBC.Iris.toRuntimePlace env (ofSymbolicPlace dest)).store (.val (.val vs_ret))) st E
        (fun w => branchPostSingleNested CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext
          (Ω'.set (.unnamed u) v_p) k Φ_fail Ψ w))

/-- Hook type matching `call_nested_post_assign` (`StmtSoundNestedCallMkNested`). -/
def NestedCallPostHook (GF : BundledGFunctors) [LLBC.Iris.LLBCGS hlc GF]
    (Eff : LeanDev.ITree.Effect) [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (CtxWF : NestedResCtx GF → Prop) : Prop :=
  ∀ {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset} {env : PL.Iris.VarEnv}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {ctx : NestedResCtx GF}
    {fracsEnv' loanFracsEnv : Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool' : FracMap} {ls_pool : List Loan}
    {inSymBs : List SymId}
    {Ω₀ Ω_n Ω_abs Ω' : State} {ρ_n ρ_backs : SemEnv Eff}
    {dest : Place} {h : Hole} {u : Unnamed} {fd : FunDecl}
    {args : List Operand} {argVals : List Val} {As : List RegionAbs} {v_out v_p : Val}
    {arg_llbcs : List LLBC.Val}
    {v_ret_llbc : LLBC.Val} {vs_ret : PL.PLVal} {hv_ret dv_p : DataVal}
    {backHVs : List (BackClosure Eff)}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {symShrs allShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {outerChildEdgeShr : RegionVar → RegionVar → IProp GF}
    {R : Type} {k : ContITree Eff R} {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Ψ : R → IProp GF},
    (∀ (ctx : NestedResCtx GF) resBor' resLoan' consumers' edgeChildTys'
        remAbs' remAbsShr' loanChildSlot',
      CtxWF ctx →
      (∀ ℓ, (∀ v shr, resBor' ℓ v shr ⊢ resBor' ℓ v shr ∗ resBor' ℓ v shr) ∨ resBor' ℓ = ctx.resBor ℓ) →
      (∀ ℓ, (∀ v shr hv₁ hv₂, resLoan' ℓ v shr hv₁ ⊢ resLoan' ℓ v shr hv₂) ∨ resLoan' ℓ = ctx.resLoan ℓ) →
      (∀ ℓ, (∀ v shr hv, resLoan' ℓ v shr hv ⊢ resLoan' ℓ v shr hv ∗ resLoan' ℓ v shr hv) ∨ resLoan' ℓ = ctx.resLoan ℓ) →
      (∀ ℓ k, loanChildSlot' ℓ = some k →
        (∃ p c i, k = LLBCSharp.SlotKey.childOut p c i) ∨ ctx.loanChildSlot? ℓ = some k) →
      CtxWF ⟨resBor', resLoan', consumers', edgeChildTys', remAbs', remAbsShr', loanChildSlot'⟩) →
    CtxWF ctx →
    EnvMatchesBMap bMap env →
    EnvStepRel Ω₀ Ω_n →
    (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → Ω₀.containsLoan ℓ) →
    ExtSymCtxPin S_sym_ext S_sym Ω₀ →
    PartialStateWF Ω₀ → Ω₀.UniqueLoanShr → Ω₀.LoanShrClean →
    Ω₀.EnvBorrowsHaveLoan → Ω₀.SharedLoansBorrowsHaveLoan →
    StateProjWF Ω₀ → Ω₀.WaitsOnWF → Ω₀.PendingProjWF →
    Ω₀.PendingProjSlotWF →
    (∀ A ∈ Ω₀.abs, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true) →
    Ω₀.StaticRegionsWF →
    (∀ τ ∈ fd.params.map Prod.snd, τ.noRefInRef = Bool.true) →
    Ω_n.abs = Ω₀.abs →
    fd.regions.Nodup →
    (∀ ρ ∈ fd.retTy.nonStaticRegions, ρ ∈ fd.regions) →
    nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy ≠ [] →
    wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true →
    retNestedChildMatchesErase fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true →
    (∀ A ∈ As, A.isStatic = Bool.false → ITree.Iris.pureShrM GF Eff = Bool.true → A.noPureShr = Bool.false →
      (!fd.emitBack && !fd.hasNonStaticMutSignature) = Bool.true) →
    EvalArgs .llbcSharp Ω₀ args argVals Ω_n →
    InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As v_out →
    (As.filter (!·.isStatic)).map RegionAbs.childOutTys = fd.callExpectedChildTys →
    Ω_abs = Ω_n.pushAbsList As →
    ResolvePlace Ω_abs .mut dest h → Ω_abs.lookup h = some v_p →
    v_p.canOverwriteInAssign = Bool.true →
    Ω_abs.update h v_out = some Ω' → Ω' (.unnamed u) = none →
    v_p.sizeof = dest.ty.sizeof → v_out.sizeof = dest.ty.sizeof →
    (v_ret_llbc.isLLBC = Bool.true ∧ v_ret_llbc.hasOuterLoan = Bool.false ∧
      v_ret_llbc.sizeof = fd.retTy.sizeof ∧ vs_ret.length = fd.retTy.sizeof) →
    TyMatchesLLBC fd.retTy v_ret_llbc hv_ret →
    ShrTokMatch shrRets (llbcShrLeavesNested fd.retTy v_ret_llbc hv_ret) →
    (∀ ℓ v shr hv₁ hv₂, resLoan ℓ v shr hv₁ ⊢ resLoan ℓ v shr hv₂) →
    (∀ ℓ v shr, resBor ℓ v shr ⊢ resBor ℓ v shr ∗ resBor ℓ v shr) →
    (∀ ℓ v shr hv, resLoan ℓ v shr hv ⊢ resLoan ℓ v shr hv ∗ resLoan ℓ v shr hv) →
    backHVs.length = fd.regions.length +
      (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).length →
    (∀ x, ρ_backs.getVar (.prog x) = ρ_n.getVar (.prog x)) →
    (∀ σ, ρ_backs.getVar (.sym σ) = ρ_n.getVar (.sym σ)) →
    (∀ u', ρ_backs.getVar (.anon u') = ρ_n.getVar (.anon u')) →
    (∀ A ∈ Ω_n.abs, ρ_backs.getBack A.absId = ρ_n.getBack A.absId) →
    bindCallBacksNestedAux fd fd.regions (As.filter (!·.isStatic)) backHVs (bindStaticCallBacks As ρ_n) = some ρ_backs →
    (v_p.isBot = Bool.false →
      ρ_n.getVar (.anon u) = some dv_p ∧
      ∃ hv_r, ρ_n.getVar (.prog dest.rootVar) = some hv_r ∧
        dataValLookup? hv_r (holeToValHole h) = some dv_p) →
    (∀ σ τ, (∃ A ∈ Ω_n.abs, ∃ w ∈ A.vals, valContainsSymWithTy w σ τ = Bool.true) →
      ∃ hv, ρ_n.getVar (.sym σ) = some hv ∧ DataValHasTy hv (eraseTyData τ)) →
    fd.params.length = arg_llbcs.length →
    (allShrs.filter (·.1 != staticRegion)).Perm (inShrs.map (fun x => (x.1, L x.2.1, x.2.2)) ++ symShrs) →
    (∀ x ∈ inShrs, x.1 ∈ fd.regions ∧ Ω_n.containsLoanShr x.2.1 ∧
      ∃ hv_s, S x.2.1 = some (x.2.2.2, hv_s)) →
    (∀ x ∈ symShrs, x.1 ∈ fd.regions) →
    (∀ σ, σ ∈ argVals.flatMap valAllSymBs → σ ∈ inSymBs) →
    (∀ r ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        ps_dir ps_nest projs_in pipe_in →
      ∀ p ∈ projs_in, p.isPending = Bool.false →
        ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true)) →
    (∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        ps_dir ps_nest projs_in pipe_in →
      ∀ ℓ, (ps_dir ++ ps_nest).any (Val.containsBorrowShrRes ℓ) = Bool.true ↔
        ∃ x ∈ inShrs, x.1 = r ∧ x.2.1 = ℓ) →
    (∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        ps_dir ps_nest projs_in pipe_in →
      List.Forall₂
        (fun kp sl => kp.1 = L sl.1 ∧ kp.2 = sl.2)
        (llbcBorrowsOutListAtNested r fd.params arg_llbcs)
        (ps_dir.flatMap activeBorrowMutTys) ∧
      ((fd.params.zip arg_llbcs).flatMap fun q => llbcNestedPendingLoansAt r q.1.2 q.2) =
        pipe_in.filterMap (fun p => match p with | .pendingProjLoans ℓ τ_in _ => some (L ℓ, τ_in) | _ => none) ∧
      (∀ p ∈ pipe_in, ∃ ℓ τ_in, p = .pendingProjLoans ℓ τ_in [r]) ∧
      ((fd.params.zip arg_llbcs).flatMap fun q => llbcNestedParamMutSlotsAt r q.1.2 q.2) =
        ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2) ++
        ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2) ∧
      TyFlattenTargetMatchList r
        (((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
          llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2).map Prod.fst)
        ((ps_nest.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) ∧
      (∀ p ∈ ps_nest.flatMap activeBorrowMutTys, isNestedMutSlot p.2 = Bool.false) ∧
      TyFlattenTargetMatchList r
        ((((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
          ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
            llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2)).map Prod.fst)
        ((projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd)) →
    (∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        ps_dir ps_nest projs_in pipe_in →
      ∀ (ctx_cur : NestedResCtx GF) (hvs : List DataVal),
        hvs.length =
          ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
            llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2).length →
        concreteProjMut (GF := GF) γt r
          ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
            llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2) hvs ⊢
          absMutBorrowOutputsNested (GF := GF) γt L ctx_cur
            (ps_nest.flatMap activeBorrowMutTys)
            (flattenDataValsToTys
              (((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
                llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2).map fun q => giveBackDataTy [r] q.1)
              ((ps_nest.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) hvs)) →
    (∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        ps_dir ps_nest projs_in pipe_in →
      ∀ hvs : List DataVal,
        hvs.length =
          (((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
           ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
            llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2)).length →
        concreteProjMut (GF := GF) γt r
          (((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
           ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
            llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2)) hvs ⊢
          absProjMutOutputs (GF := GF) γt S_sym projs_in
            (flattenDataValsToTys
              ((((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
                  llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2)).map fun q => giveBackDataTy [r] q.1)
              ((projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs)) →
    (∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        ps_dir ps_nest projs_in pipe_in →
      rawShrTokBag (GF := GF) γt (shrTokAt r symShrs) ∗
        concreteProjShr γt r ((fd.params.zip arg_llbcs).flatMap fun q =>
          adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2) ⊢
        absProjShrOutputs (GF := GF) γt S_sym projs_in) →
    (let paramTys := fd.params.map Prod.snd
     let nestedInner := nestedInnerRegionsOf fd.regions paramTys fd.retTy
     let outerOf := outerRegionsOfInnerTys paramTys fd.retTy
     OwnIntermNested (GF := GF) γt E L S S_sym uMap bMap ctx fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool' (shrFoldNested inShrs) qTargets ls_pool inSymBs L_ext S_ext Ω_n ρ_n -∗
      LLBC.Iris.ownVal γt v_ret_llbc vs_ret -∗
      rawShrTokBag γt (shrRets.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) -∗
      ([∗list] entry ∈ pairRegionsWithNestedBacks fd.regions nestedInner backHVs,
        let r := entry.1
        if entry.2.1 then
          match entry.2.2 with
          | [b_pipe, b_main] =>
              let outerParents := ((outerOf r).filter (fun ρ' => fd.regions.contains ρ')).map
                (fun ρ' => (ρ', (fd.outerChildDataTysAt ρ').length))
              iprop(ConcreteAbsInterpPipeG γt E resBor resLoan remAbs outerChildEdge
                remAbsShr outerChildEdgeShr r
                (llbcNestedPendingLoansListAt r fd.params arg_llbcs)
                outerParents
                (llbcNestedPendingBorrowsAt r fd.retTy v_ret_llbc)
                (fd.remSlotTysFor r).length
                b_pipe (!fd.emitBack && !fd.hasNonStaticMutSignature) ∗
              ConcreteAbsInterpMainNestedG γt E remAbs remAbsShr r
                (llbcLoansAt r fd.retTy v_ret_llbc)
                (llbcMutProjSlotsAt r fd.retTy v_ret_llbc ++
                  llbcNestedRetMutProjSlotsAt r fd.retTy v_ret_llbc)
                (adtShrSlotsAt r fd.retTy v_ret_llbc ++
                  llbcNestedAdtShrSlotsAt r fd.retTy v_ret_llbc)
                (fd.remSlotTysFor r).length
                (llbcBorrowsOutListAtNested r fd.params arg_llbcs)
                (((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                  ((fd.params.zip arg_llbcs).flatMap fun q => llbcNestedParamMutSlotsAt r q.1.2 q.2))
                ((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2 ++
                  llbcNestedAdtShrSlotsAt r q.1.2 q.2)
                (shrTokAt r shrRets) (shrTokAt r allShrs)
                b_main (!fd.emitBack && !fd.hasNonStaticMutSignature))
          | _ => iprop(False)
        else
          match entry.2.2 with
          | [b_main] =>
              let waitingInners := nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains r)
              ConcreteAbsInterpOuterNestedG γt E resBor resLoan outerChildEdge outerChildEdgeShr r waitingInners
                (llbcLoansAt r fd.retTy v_ret_llbc)
                (llbcMutProjSlotsAt r fd.retTy v_ret_llbc)
                (adtShrSlotsAt r fd.retTy v_ret_llbc)
                (llbcBorrowsOutListAtNested r fd.params arg_llbcs)
                ((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2)
                ((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2)
                (shrTokAt r shrRets) (shrTokAt r allShrs)
                (fd.outerChildDataTysAt r).length
                b_main (!fd.emitBack && !fd.hasNonStaticMutSignature)
          | _ => iprop(False)) -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail
        (bindValSymsValITree (v_out.expandShrLoans As) hv_ret
          (fun ρ_sym => LeanDev.ITree.ITree.bind
            (translatePlaceUpdateITree Ω₀ dest (fun _ => .ret hv_ret) ρ_sym)
            fun dv_upd => k (ρ_sym.setVar (.prog dest.rootVar) dv_upd))
          ρ_backs)
        Ψ -∗
      LLBC.Iris.LWP γt
        ((LLBC.Iris.toRuntimePlace env (ofSymbolicPlace dest)).store (.val (.val vs_ret))) st E
        (fun w => branchPostSingleNested CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext
          (Ω'.set (.unnamed u) v_p) k Φ_fail Ψ w))

end NestedCallFrontHooks

section NestedCallFrontHelpers

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem forall₂_param_tyMatches_of_map_snd
    {ps : List (Var × Ty)} {zs : List (LLBC.Val × DataVal)}
    (h : List.Forall₂ (fun τ v_hv => TyMatchesLLBC τ v_hv.1 v_hv.2) (ps.map Prod.snd) zs) :
    List.Forall₂ (fun p v_hv => TyMatchesLLBC p.2 v_hv.1 v_hv.2) ps zs := by
  induction ps generalizing zs with
  | nil => cases h; exact .nil
  | cons p ps ih =>
    cases zs with
    | nil => cases h
    | cons z zs =>
      cases h with
      | cons hhd htl => exact .cons hhd (ih htl)

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem flatMap_leaves_map_snd {α : Type} (f : Ty → LLBC.Val → DataVal → List α) :
    ∀ (ps : List (Var × Ty)) (zs : List (LLBC.Val × DataVal)),
      ((ps.map Prod.snd).zip zs).flatMap (fun q => f q.1 q.2.1 q.2.2) =
      (ps.zip zs).flatMap (fun q => f q.1.2 q.2.1 q.2.2)
  | [], _ => rfl
  | _ :: tl, [] => rfl
  | _ :: tl, _ :: ztl => by
    simp only [List.map_cons, List.zip_cons_cons, List.flatMap_cons]
    rw [flatMap_leaves_map_snd f tl ztl]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem ownVal_list_add_isLLBC_front {γt : LLBC.ThreadId} :
    ∀ {pls : List PL.PLVal} {llbcs : List LLBC.Val},
      (∀ v ∈ llbcs, v.isLLBC = Bool.true) →
      ([∗list] p ∈ pls.zip llbcs, LLBC.Iris.ownVal (GF := GF) γt p.2 p.1) ⊢
      ([∗list] p ∈ pls.zip llbcs, ⌜p.2.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal (GF := GF) γt p.2 p.1)
  | [], _, _ | _, [], _ => by
    simp only [List.zip_nil_left, List.zip_nil_right]
    iintro _
    iapply BI.BigSepL.bigSepL_nil.mpr
    ipureintro; trivial
  | pl :: pls, v :: llbcs, hall => by
    simp only [List.zip_cons_cons]
    iintro ⟨Hhd, Htl⟩
    isplitl [Hhd]
    · isplitl []; · ipureintro; exact hall v List.mem_cons_self
      · iexact Hhd
    · iapply (ownVal_list_add_isLLBC_front (fun w hw => hall w (List.mem_cons_of_mem _ hw)))
      iexact Htl

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem env_unnamed_none_of_call_upd
    {Ω_n Ω_abs Ω' : State} {As : List RegionAbs} {dest : Place} {h : Hole} {v_out v_p : Val} {u : Unnamed}
    (habs : Ω_abs = Ω_n.pushAbsList As)
    (hres : ResolvePlace Ω_abs .mut dest h)
    (hlook : Ω_abs.lookup h = some v_p)
    (hupd : Ω_abs.update h v_out = some Ω')
    (hfresh : Ω' (.unnamed u) = none) :
    Ω_n (.unnamed u) = none := by
  have hna : h.insideAbs = Bool.false :=
    ResolvePlace.insideAbs_false_of_ne_imm hres (by decide)
  have hroot : h.root = .id (.var dest.rootVar) :=
    (resolvePlace_owned_hole_facts hres (by decide)).1
  obtain ⟨id₀, _, v_root', hr, _, _, _, hΩ'_eq⟩ :=
    id_lookup_update_of_insideAbs_false hna hlook hupd
  rw [hroot] at hr; cases hr
  have hne : (Ident.unnamed u) ≠ Ident.var dest.rootVar := fun hc => by cases hc
  rw [hΩ'_eq] at hfresh
  have hget_abs : Ω_abs (.unnamed u) = none := by
    have hset_eq : (Ω_abs.set (.var dest.rootVar) v_root') (.unnamed u) = Ω_abs (.unnamed u) :=
      Iris.Std.LawfulPartialMap.get?_insert_ne (M := StateF) hne.symm
    rwa [← hset_eq]
  rw [habs] at hget_abs
  simpa [State.pushAbsList, State.get?] using hget_abs

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projInput_projBorrowsData_eq_nil_of_hasMutBorrows_false {Ω : State} {r : RegionVar}
    {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj}
    (h : ProjInput Ω r v τ vals projs) (hnoMut : τ.hasMutBorrows = Bool.false) :
    projs.filterMap AbsProj.projBorrowsSlotData? = [] := by
  induction h with
  | ignore | shared | sharedOpaque => rfl
  | @sharedNested _ _ _ τ_in _ _ _ _ hunf _ _ _ ih =>
    exact ih (Ty.canUnfoldShared_hasMutBorrows_false hunf)
  | «mut» => simp [Ty.hasMutBorrows] at hnoMut
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hnoMut
    simp [List.filterMap_append, ih₀ hnoMut.1, ih₁ hnoMut.2]
  | sumLeft _ _ _ ih =>
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hnoMut
    exact ih hnoMut.1
  | sumRight _ _ _ ih =>
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hnoMut
    exact ih hnoMut.2
  | @symProj σ τ_sv τ₀ _ _ _ hhead _ =>
    have hproj_nil := Ty.projMutDataTysAt_eq_nil_of_hasMutBorrows_false r hnoMut
    have hnone : giveBackDataTy? [r] τ₀ = none := by
      cases τ₀ with
      | adt s =>
        dsimp only [Ty.projMutDataTysAt] at hproj_nil
        cases hgb : giveBackDataTy? [r] (.adt s) with
        | none => rfl
        | some d => rw [hgb] at hproj_nil; cases hproj_nil
      | sum τa τb =>
        dsimp only [Ty.projMutDataTysAt] at hproj_nil
        cases hgb : giveBackDataTy? [r] (.sum τa τb) with
        | none => rfl
        | some d => rw [hgb] at hproj_nil; cases hproj_nil
      | _ => simp [Ty.isSymProjHead] at hhead
    simp [AbsProj.projBorrowsSlotData?, hnone]

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projInputs_projBorrowsData_eq_nil_of_hasMutBorrows_false
    {Ω : State} {r : RegionVar}
    {vs : List Val} {τs : List Ty} {vals : List Val} {projs : List AbsProj}
    (h : ProjInputs Ω r vs τs vals projs)
    (hnoMut : ∀ τ ∈ τs, τ.hasMutBorrows = Bool.false) :
    projs.filterMap AbsProj.projBorrowsSlotData? = [] := by
  induction h with
  | nil => rfl
  | cons hh _ ih =>
    simp [List.filterMap_append,
      projInput_projBorrowsData_eq_nil_of_hasMutBorrows_false hh (hnoMut _ (.head _)),
      ih (fun τ hτ => hnoMut τ (.tail _ hτ))]

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projInput_activeBorrowsMutData_eq_nil_of_hasNonStaticMutBorrows_false
    {Ω : State} {r : RegionVar} (hr_ns : r ≠ staticRegion)
    {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj}
    (h : ProjInput Ω r v τ vals projs)
    (hnoMut : τ.hasNonStaticMutBorrows = Bool.false) :
    vals.flatMap Val.activeBorrowsMutData = [] := by
  induction h with
  | ignore | symProj => rfl
  | shared => rfl
  | sharedOpaque => split <;> rfl
  | @sharedNested ℓ' ρ_b _ τ_in _ _ _ _ hunf _ _ hinner _ =>
    have h1 : (if r == ρ_b then [Val.borrowShr ℓ' τ_in] else []).flatMap Val.activeBorrowsMutData = [] := by
      split <;> rfl
    rw [List.flatMap_append, h1,
      ProjInput.activeBorrowsMutData_eq_nil_of_hasMutBorrows_false hinner (Ty.canUnfoldShared_hasMutBorrows_false hunf)]
    rfl
  | «mut» =>
    simp [Ty.hasNonStaticMutBorrows, bne_iff_ne.mpr hr_ns] at hnoMut
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff] at hnoMut
    simp [List.flatMap_append, ih₀ hnoMut.1, ih₁ hnoMut.2]
  | sumLeft _ _ _ ih =>
    simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff] at hnoMut
    exact ih hnoMut.1
  | sumRight _ _ _ ih =>
    simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff] at hnoMut
    exact ih hnoMut.2

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projInputs_activeBorrowsMutData_eq_nil_of_hasNonStaticMutBorrows_false
    {Ω : State} {r : RegionVar} (hr_ns : r ≠ staticRegion)
    {vs : List Val} {τs : List Ty} {vals : List Val} {projs : List AbsProj}
    (h : ProjInputs Ω r vs τs vals projs)
    (hnoMut : ∀ τ ∈ τs, τ.hasNonStaticMutBorrows = Bool.false) :
    vals.flatMap Val.activeBorrowsMutData = [] := by
  induction h with
  | nil => rfl
  | cons hh _ ih =>
    simp [List.flatMap_append,
      projInput_activeBorrowsMutData_eq_nil_of_hasNonStaticMutBorrows_false hr_ns hh (hnoMut _ (.head _)),
      ih (fun τ hτ => hnoMut τ (.tail _ hτ))]

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projInput_projBorrowsData_eq_nil_of_hasNonStaticMutBorrows_false
    {Ω : State} {r : RegionVar} (hr_ns : r ≠ staticRegion)
    {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj}
    (h : ProjInput Ω r v τ vals projs)
    (hshape : τ.staticShapeOk = Bool.true)
    (hnoMut : τ.hasNonStaticMutBorrows = Bool.false) :
    projs.filterMap AbsProj.projBorrowsSlotData? = [] := by
  induction h with
  | ignore | shared | sharedOpaque => rfl
  | @sharedNested _ _ _ τ_in _ _ _ _ hunf _ _ hinner _ =>
    exact projInput_projBorrowsData_eq_nil_of_hasMutBorrows_false hinner
      (Ty.canUnfoldShared_hasMutBorrows_false hunf)
  | «mut» =>
    simp [Ty.hasNonStaticMutBorrows, bne_iff_ne.mpr hr_ns] at hnoMut
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hshape
    simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff] at hnoMut
    simp [List.filterMap_append, ih₀ hshape.1 hnoMut.1, ih₁ hshape.2 hnoMut.2]
  | sumLeft _ _ _ ih =>
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hshape
    simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff] at hnoMut
    exact ih hshape.1.2 hnoMut.1
  | sumRight _ _ _ ih =>
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hshape
    simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff] at hnoMut
    exact ih hshape.2 hnoMut.2
  | @symProj σ τ_sv τ₀ _ _ _ hhead _ =>
    have hnc := Ty.containsRegion_static_false_of_isSymProjHead hhead hshape
    have hmut_f : τ₀.hasMutBorrows = Bool.false := by
      rwa [← Ty.hasNonStaticMutBorrows_eq_hasMutBorrows_of_not_containsStatic (by simp [hnc])]
    exact projInput_projBorrowsData_eq_nil_of_hasMutBorrows_false (Ω := Ω)
      (ProjInput.symProj ‹_› ‹_› ‹_› hhead ‹_›) hmut_f

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projInputs_projBorrowsData_eq_nil_of_hasNonStaticMutBorrows_false
    {Ω : State} {r : RegionVar} (hr_ns : r ≠ staticRegion)
    {vs : List Val} {τs : List Ty} {vals : List Val} {projs : List AbsProj}
    (h : ProjInputs Ω r vs τs vals projs)
    (hshape : τs.all Ty.staticShapeOk = Bool.true)
    (hnoMut : ∀ τ ∈ τs, τ.hasNonStaticMutBorrows = Bool.false) :
    projs.filterMap AbsProj.projBorrowsSlotData? = [] := by
  induction h with
  | nil => rfl
  | cons hh _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hshape
    simp [List.filterMap_append,
      projInput_projBorrowsData_eq_nil_of_hasNonStaticMutBorrows_false hr_ns hh hshape.1 (hnoMut _ (.head _)),
      ih hshape.2 (fun τ hτ => hnoMut τ (.tail _ hτ))]

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem flatCall_borrowMutTys_eq_nil_of_hasNonStaticMut_false {Ω_n : State}
    {fd : FunDecl} {argVals : List Val} {As : List RegionAbs} {v_out : Val}
    (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As v_out)
    (hnested : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = [])
    (hms : fd.hasNonStaticMutSignature = Bool.false) :
    ∀ A ∈ As, A.borrowMutDataTys = [] := by
  obtain ⟨_, hm, _⟩ := (FunDecl.hasNonStaticMutSignature_eq_false_iff fd).mp hms
  rcases InstSig.abs_spec hinst hnested with
    ⟨absIds, A_in, A_out, _, staticId, _, _, _, _, hin, hout, _, _, _, _, _, _, hnoStaticReg, hpShape, _, rfl⟩
  intro A hA
  rcases List.mem_append.mp hA with hA | hst
  · rcases List.mem_map.mp hA with ⟨⟨absId, r⟩, hz, rfl⟩
    have hr : r ∈ fd.regions := (List.of_mem_zip hz).2
    have hr_ns : r ≠ staticRegion := ne_staticRegion_of_mem_of_not_contains hnoStaticReg hr
    have hnoMut : ∀ τ ∈ fd.params.map Prod.snd, τ.hasNonStaticMutBorrows = Bool.false := by
      intro τ hτ
      rcases List.mem_map.mp hτ with ⟨p, hp, rfl⟩
      simp only [List.any_eq_false] at hm
      exact Bool.eq_false_iff.mpr (hm p hp)
    have hbm_in := projInputs_activeBorrowsMutData_eq_nil_of_hasNonStaticMutBorrows_false hr_ns (hin r hr) hnoMut
    have hbm_out := ProjOutput.activeBorrowsMutData_nil hout r
    have hpb_in := projInputs_projBorrowsData_eq_nil_of_hasNonStaticMutBorrows_false hr_ns (hin r hr) hpShape hnoMut
    have hpb_out := ProjOutput.projBorrowsData_nil hout r
    simp [RegionAbs.borrowMutDataTys, RegionAbs.outSlotData, RegionAbs.borrowsMutData,
      RegionAbs.projBorrowsData, List.flatMap_append, List.filterMap_append,
      hbm_in, hbm_out, hpb_in, hpb_out]
  · obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hst
    have hbm_out := ProjOutput.activeBorrowsMutData_nil hout staticRegion
    simp [RegionAbs.borrowMutDataTys, RegionAbs.outSlotData, RegionAbs.borrowsMutData,
      RegionAbs.projBorrowsData, hbm_out]

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projInput_eq_nil_of_containsRegion_false {Ω : State} {r : RegionVar} :
    ∀ {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj},
      ProjInput Ω r v τ vals projs →
      τ.containsRegion r = Bool.false →
      vals = [] ∧ projs = []
  | _, _, _, _, .ignore _, _ => ⟨rfl, rfl⟩
  | _, _, _, _, .pair h₀ h₁, hc => by
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hc
    obtain ⟨hv0, hp0⟩ := projInput_eq_nil_of_containsRegion_false h₀ hc.1
    obtain ⟨hv1, hp1⟩ := projInput_eq_nil_of_containsRegion_false h₁ hc.2
    simp [hv0, hp0, hv1, hp1]
  | _, _, _, _, .sumLeft hi _ _, hc => by
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hc
    exact projInput_eq_nil_of_containsRegion_false hi hc.1
  | _, _, _, _, .sumRight hi _ _, hc => by
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hc
    exact projInput_eq_nil_of_containsRegion_false hi hc.2
  | _, _, _, _, .shared _, hc => by simp [Ty.containsRegion] at hc
  | _, _, _, _, .sharedOpaque hmem _ _ _ _, hc => by
    simp only [Ty.containsRegion, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hc
    rcases hmem with rfl | hmem
    · exact False.elim (hc.1 rfl)
    · rw [hmem] at hc; cases hc.2
  | _, _, _, _, .sharedNested _ _ _ _ hinner, hc => by
    simp only [Ty.containsRegion, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hc
    obtain ⟨hv, hp⟩ := projInput_eq_nil_of_containsRegion_false hinner hc.2
    simp [beq_false_of_ne hc.1, hv, hp]
  | _, _, _, _, .«mut» _, hc => by simp [Ty.containsRegion] at hc
  | _, _, _, _, .symProj hreg _ _ _ _, hc => by rw [hreg] at hc; cases hc

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projInputNested_eq_nil_of_containsRegion_false {Ω : State} {r : RegionVar} :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty} {ps_dir ps_nest : List Val} {projs pipe : List AbsProj},
      ProjInputNested Ω r allowAny v τ ps_dir ps_nest projs pipe →
      τ.containsRegion r = Bool.false →
      ps_dir = [] ∧ ps_nest = [] ∧ projs = [] ∧ pipe = []
  | _, _, _, _, _, _, _, .base hb, hc => by
    obtain ⟨h1, h2⟩ := projInput_eq_nil_of_containsRegion_false hb hc
    exact ⟨h1, rfl, h2, rfl⟩
  | _, _, _, _, _, _, _, .pair h₀ h₁, hc => by
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hc
    obtain ⟨a0, b0, c0, d0⟩ := projInputNested_eq_nil_of_containsRegion_false h₀ hc.1
    obtain ⟨a1, b1, c1, d1⟩ := projInputNested_eq_nil_of_containsRegion_false h₁ hc.2
    simp [a0, b0, c0, d0, a1, b1, c1, d1]
  | _, _, _, _, _, _, _, .sumLeft hi _ _, hc => by
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hc
    exact projInputNested_eq_nil_of_containsRegion_false hi hc.1
  | _, _, _, _, _, _, _, .sumRight hi _ _, hc => by
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hc
    exact projInputNested_eq_nil_of_containsRegion_false hi hc.2
  | _, _, _, _, _, _, _, .mutNested _ _ _ hi, hc => by
    simp only [Ty.containsRegion, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hc
    obtain ⟨a, b, c, _⟩ := projInputNested_eq_nil_of_containsRegion_false hi hc.2
    have hbeq : (r == _) = Bool.false := beq_false_of_ne hc.1
    simp [hbeq, a, b, c, hc.2]
  | _, _, _, _, _, _, _, .symProjInner hreg _ _ _, hc => by rw [hreg] at hc; cases hc

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projInputsNested_eq_nil_of_containsRegion_false {Ω : State} {r : RegionVar} :
    ∀ {vs : List Val} {τs : List Ty} {ps_dir ps_nest : List Val}
      {projs pipe : List AbsProj},
      ProjInputsNested Ω r vs τs ps_dir ps_nest projs pipe →
      (∀ τ ∈ τs, τ.containsRegion r = Bool.false) →
      ps_dir = [] ∧ ps_nest = [] ∧ projs = [] ∧ pipe = []
  | _, _, _, _, _, _, .nil, _ => ⟨rfl, rfl, rfl, rfl⟩
  | _, _, _, _, _, _, .cons hh ht, hc => by
    obtain ⟨a0, b0, c0, d0⟩ := projInputNested_eq_nil_of_containsRegion_false hh (hc _ (.head _))
    obtain ⟨a1, b1, c1, d1⟩ := projInputsNested_eq_nil_of_containsRegion_false ht (fun τ hτ => hc τ (.tail _ hτ))
    simp [a0, b0, c0, d0, a1, b1, c1, d1]

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem llbcNestedParamMutSlotsSym_eq_nil_of_containsRegion_false {r : RegionVar} :
    ∀ (τ : Ty) (v : Val) (v_llbc : LLBC.Val),
      τ.containsRegion r = Bool.false →
      llbcNestedParamMutSlotsSym r τ v v_llbc = [] := by
  intro τ
  induction τ with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro v v_llbc hc
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hc
    cases v <;> cases v_llbc <;>
      simp [llbcNestedParamMutSlotsSym, ih₀ _ _ hc.1, ih₁ _ _ hc.2]
  | refMut ρ' τ_in _ =>
    intro v v_llbc hc
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hc
    cases v <;> cases v_llbc <;> simp [llbcNestedParamMutSlotsSym, hc.2]
  | bool | int | unit | rawPtr _ | sum _ _ | ref _ _ | unsafeCell _ | adt _ =>
    intro v v_llbc _; cases v <;> cases v_llbc <;> rfl

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem llbcNestedAdtShrSlotsAt_eq_nil_of_containsRegion_false {r : RegionVar} :
    ∀ (τ : Ty) (v_llbc : LLBC.Val),
      τ.containsRegion r = Bool.false →
      llbcNestedAdtShrSlotsAt r τ v_llbc = [] := by
  intro τ
  induction τ with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro v_llbc hc
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hc
    cases v_llbc <;> simp [llbcNestedAdtShrSlotsAt, ih₀ _ hc.1, ih₁ _ hc.2]
  | refMut ρ' τ_in _ =>
    intro v_llbc hc
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hc
    cases v_llbc <;> simp [llbcNestedAdtShrSlotsAt, hc.2]
  | bool | int | unit | rawPtr _ | sum _ _ | ref _ _ | unsafeCell _ | adt _ =>
    intro v_llbc _; cases v_llbc <;> rfl

mutual
private theorem llbcTyList_containsRegion_mem_allRegions (r : RegionVar) :
    ∀ (τs : LLBC.TyList), τs.containsRegion r = Bool.true → r ∈ τs.allRegions
  | .nil, h => by simp [LLBC.TyList.containsRegion] at h
  | .cons τ τs, h => by
    simp only [LLBC.TyList.containsRegion, Bool.or_eq_true, LLBC.TyList.allRegions, List.mem_append] at h ⊢
    exact h.imp (llbcTy_containsRegion_mem_allRegions r τ) (llbcTyList_containsRegion_mem_allRegions r τs)

private theorem llbcAdtSpec_containsRegion_mem_allRegions (r : RegionVar) :
    ∀ (s : LLBC.AdtSpec), s.containsRegion r = Bool.true → r ∈ s.allRegions
  | .mk n args szm1 m f rs bms, h => by
    simp only [LLBC.AdtSpec.containsRegion, Bool.or_eq_true, LLBC.AdtSpec.allRegions,
      List.mem_append, List.contains_eq_mem] at h ⊢
    exact h.imp (fun hm => by simpa using hm) (llbcTyList_containsRegion_mem_allRegions r args)

private theorem llbcTy_containsRegion_mem_allRegions (r : RegionVar) :
    ∀ (τ : LLBC.Ty), τ.containsRegion r = Bool.true → r ∈ τ.allRegions
  | .bool, h | .int, h | .unit, h | .rawPtr _, h => by simp [LLBC.Ty.containsRegion] at h
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [LLBC.Ty.containsRegion, Bool.or_eq_true, LLBC.Ty.allRegions, List.mem_append] at h ⊢
    exact h.imp (llbcTy_containsRegion_mem_allRegions r τ₀) (llbcTy_containsRegion_mem_allRegions r τ₁)
  | .ref _ τ, h | .refMut _ τ, h => by
    simp only [LLBC.Ty.containsRegion, Bool.or_eq_true, beq_iff_eq, LLBC.Ty.allRegions, List.mem_cons] at h ⊢
    exact h.imp id (llbcTy_containsRegion_mem_allRegions r τ)
  | .unsafeCell τ, h => llbcTy_containsRegion_mem_allRegions r τ h
  | .adt s, h => llbcAdtSpec_containsRegion_mem_allRegions r s h
end

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem containsRegion_mem_allRegions {r : RegionVar} :
    ∀ (τ : Ty), τ.containsRegion r = Bool.true → r ∈ τ.allRegions
  | .bool, h | .int, h | .unit, h | .rawPtr _, h => by simp [Ty.containsRegion] at h
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [Ty.containsRegion, Bool.or_eq_true, Ty.allRegions, List.mem_append] at h ⊢
    exact h.imp (containsRegion_mem_allRegions τ₀) (containsRegion_mem_allRegions τ₁)
  | .ref _ τ, h | .refMut _ τ, h => by
    simp only [Ty.containsRegion, Bool.or_eq_true, beq_iff_eq, Ty.allRegions, List.mem_cons] at h ⊢
    exact h.imp id (containsRegion_mem_allRegions τ)
  | .unsafeCell τ, h => containsRegion_mem_allRegions τ h
  | .adt s, h => llbcAdtSpec_containsRegion_mem_allRegions r s h

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem allRegions_containsRegion_false_of_not_mem {τ : Ty} {regions : List RegionVar}
    (hcov : ∀ ρ ∈ τ.allRegions, ρ ∈ regions) {r : RegionVar} (hnr : r ∉ regions) :
    τ.containsRegion r = Bool.false := by
  cases hc : τ.containsRegion r with
  | false => rfl
  | true => exact False.elim (hnr (hcov r (containsRegion_mem_allRegions τ hc)))

theorem BranchPostNested_mono_cons
    {CtxWF : NestedResCtx GF → Prop} {γt : LLBC.ThreadId} {E : CoPset} {bMap : Var → Option PL.BlockId}
    {qTargets : FracMap} {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {r : Outcome} {Ω : State} {R : Type} {S : List (Outcome × State)}
    {k : ContITree Eff R} {K : List (ContITree Eff R)}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Ψ : R → IProp GF} :
    ∀ w,
      BranchPostNested CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext S K Φ_fail Ψ w ⊢
        BranchPostNested CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext ((r, Ω) :: S) (k :: K) Φ_fail Ψ w := by
  intro w
  dsimp only [BranchPostNested]
  iintro (⟨%hw, Hab⟩ | ⟨%i, %hi, %hk, %ρ', %ctx', ⟨%hw, %hwf, %hctx⟩, Hfr, Hwp⟩)
  · ileft; isplitl []; · ipureintro; exact hw
    · iexact Hab
  · iright
    iexists (i + 1), (by simp [hi]), (by simp [hk]), ρ', ctx'
    simp only [List.getElem_cons_succ]
    isplitl []
    · ipureintro; exact ⟨hw, hwf, hctx⟩
    · iframe Hfr Hwp

theorem branchPostSingleNested_to_BranchPostNested_cons
    {CtxWF : NestedResCtx GF → Prop} {γt : LLBC.ThreadId} {E : CoPset} {bMap : Var → Option PL.BlockId}
    {qTargets : FracMap} {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω' : State} {R : Type} {k : ContITree Eff R}
    {S_tail : List (Outcome × State)} {K_tail : List (ContITree Eff R)}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Ψ : R → IProp GF} :
    ∀ w,
      branchPostSingleNested CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext Ω' k Φ_fail Ψ w ⊢
        ⌜w ≠ .eff .panic⌝ ∗
          |={E}=> BranchPostNested CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext
            ((.unit, Ω') :: S_tail) (k :: K_tail) Φ_fail Ψ w := by
  intro w
  dsimp only [branchPostSingleNested, BranchPostNested]
  iintro (⟨%hw, Hab⟩ | ⟨%ρ', %ctx', ⟨%hw, %hwf, %hctx⟩, Hst, Hwp⟩)
  · isplitl []
    · ipureintro; subst hw; intro hc; cases hc
    · imodintro; ileft; isplitl []; · ipureintro; exact hw
      · iexact Hab
  · isplitl []
    · ipureintro; subst hw; intro hc; cases hc
    · imodintro; iright
      iexists 0, (by simp), (by simp), ρ', ctx'
      isplitl []
      · ipureintro; exact ⟨hw, hwf, hctx⟩
      · simp only [List.getElem_cons_zero]
        iframe Hst Hwp

theorem branchPostSingleNested_to_BranchPostNested_front
    {CtxWF : NestedResCtx GF → Prop} {γt : LLBC.ThreadId} {E : CoPset} {bMap : Var → Option PL.BlockId}
    {qTargets : FracMap} {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω' : State} {R : Type} {k : ContITree Eff R}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Ψ : R → IProp GF} :
    ∀ w,
      branchPostSingleNested CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext Ω' k Φ_fail Ψ w ⊢
      BranchPostNested CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext [(.unit, Ω')] [k] Φ_fail Ψ w := by
  intro w
  dsimp only [branchPostSingleNested, BranchPostNested]
  iintro H
  icases H with (Hab | Hunit)
  · ileft; iexact Hab
  · iright
    icases Hunit with ⟨%ρ', %ctx', ⟨%hw, %hwf, %hctx⟩, Hst, Hwp⟩
    iexists 0, (by simp), (by simp), ρ', ctx'
    isplitl []
    · ipureintro; exact ⟨hw, hwf, hctx⟩
    · simp only [List.getElem_cons_zero]
      isplitl [Hst]
      · iexact Hst
      · iexact Hwp

theorem funSpecPostNested_panic_psi {prog : Prog} {γt : LLBC.ThreadId} {E : CoPset}
    (idx : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog) :
    funSpecPostNested γt E idx (.eff .panic) ⊢
      ∃ panicBacks, |={E}=> idx.Ψ_itree (.inr panicBacks) := by
  dsimp only [funSpecPostNested]
  split
  · iintro ⟨%pbs, _, HΨ, _⟩
    iexists (if idx.fd.hasNonStaticMutSignature then pbs else [])
    iexact HΨ
  · split
    · iintro ⟨%pbs, %_, %_, %_, %_, %_, %_, _, HΨ, _⟩
      iexists (if idx.fd.hasNonStaticMutSignature then pbs else [])
      iexact HΨ
    · iintro ⟨%pbs, %_, %_, %_, %_, %_, %_, %_, %_, _, HΨ, _⟩
      iexists (if idx.fd.hasNonStaticMutSignature then pbs else [])
      iexact HΨ

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem hasNestedMut_false_guards_front (r : RegionVar) :
    ∀ {τ : Ty}, τ.hasNestedMut = Bool.false →
      τ.nestedMutInnerDataTysAt r = [] ∧ τ.nestedParamInnerClean r = Bool.true
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ => ⟨rfl, rfl⟩
  | .ref _ τ₀, h | .unsafeCell τ₀, h => by
    simp only [Ty.hasNestedMut] at h
    exact ⟨rfl, rfl⟩
  | .pair τ₀ τ₁, h => by
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at h
    obtain ⟨h0a, h0b⟩ := hasNestedMut_false_guards_front r h.1
    obtain ⟨h1a, h1b⟩ := hasNestedMut_false_guards_front r h.2
    exact ⟨by simp [Ty.nestedMutInnerDataTysAt, h0a, h1a],
      by simp [Ty.nestedParamInnerClean, h0b, h1b]⟩
  | .sum _ _, _ => ⟨rfl, rfl⟩
  | .refMut ρ' τ_in, h => by
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at h
    refine ⟨?_, ?_⟩
    · simp only [Ty.nestedMutInnerDataTysAt]
      rcases h.1 with hb | hf
      · simp [hb]
      · simp [hf]
    · simp only [Ty.nestedParamInnerClean]
      rcases h.1 with hb | hf
      · simp [hb]
      · simp [hf]

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem nestedArgMutOrderAux_of_hasNestedMut_false_front (r : RegionVar) :
    ∀ {v : Val} {τ : Ty}, τ.hasNestedMut = Bool.false →
      valHasConcreteNestedMutAt r v τ = Bool.false ∧
      valHasSymNestedMutAt r v τ = Bool.false ∧
      nestedArgMutOrderAux r v τ = Bool.true
  | v, .pair τ₀ τ₁, h => by
    cases v with
    | pair v₀ v₁ =>
      simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at h
      obtain ⟨hc0, hs0, ho0⟩ := nestedArgMutOrderAux_of_hasNestedMut_false_front r (v := v₀) (τ := τ₀) h.1
      obtain ⟨hc1, hs1, ho1⟩ := nestedArgMutOrderAux_of_hasNestedMut_false_front r (v := v₁) (τ := τ₁) h.2
      refine ⟨?_, ?_, ?_⟩
      · simp only [valHasConcreteNestedMutAt, Bool.or_eq_false_iff]; exact ⟨hc0, hc1⟩
      · simp only [valHasSymNestedMutAt, Bool.or_eq_false_iff]; exact ⟨hs0, hs1⟩
      · simp only [nestedArgMutOrderAux, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff]
        exact ⟨⟨ho0, ho1⟩, .inl hs0⟩
    | _ => simp [valHasConcreteNestedMutAt, valHasSymNestedMutAt, nestedArgMutOrderAux]
  | v, .refMut ρ' τ_in, h => by
    cases v with
    | borrowMut _ v_in =>
      simp only [Ty.hasNestedMut, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at h
      rcases h.1 with hb | hf
      · exact ⟨by simp [valHasConcreteNestedMutAt, hb], by simp [valHasSymNestedMutAt, hb],
          by simp [nestedArgMutOrderAux, hb]⟩
      · exact ⟨by simp [valHasConcreteNestedMutAt, hf], by simp [valHasSymNestedMutAt, hf],
          by simp [nestedArgMutOrderAux, hf]⟩
    | _ => simp [valHasConcreteNestedMutAt, valHasSymNestedMutAt, nestedArgMutOrderAux]
  | _, .bool, _ | _, .int, _ | _, .unit, _ | _, .rawPtr _, _ | _, .sum _ _, _
  | _, .ref _ _, _ | _, .unsafeCell _, _ | _, .adt _, _ =>
    ⟨by cases ‹Val› <;> rfl, by cases ‹Val› <;> rfl, by cases ‹Val› <;> rfl⟩

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem nestedArgMutOrderListAux_of_hasNestedMut_false_front (r : RegionVar) :
    ∀ {vs : List Val} {τs : List Ty}, vs.length = τs.length →
      τs.all (fun τ => !τ.hasNestedMut) = Bool.true →
      nestedArgMutOrderListAux r vs τs = Bool.true
  | [], [], _, _ => rfl
  | v :: vs, τ :: τs, hlen, hnn => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hnn
    obtain ⟨_, hs, ho⟩ := nestedArgMutOrderAux_of_hasNestedMut_false_front r (v := v) (τ := τ) hnn.1
    have hrest := nestedArgMutOrderListAux_of_hasNestedMut_false_front r (Nat.succ.inj hlen) hnn.2
    simp only [nestedArgMutOrderListAux, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨⟨ho, ?_⟩, hrest⟩
    simp [hs]
  | [], _ :: _, hlen, _ | _ :: _, [], hlen, _ => by simp at hlen

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem wellTypedArgsNested_length_eq {Ω : State} {regions : List RegionVar} :
    ∀ {vs : List Val} {τs : List Ty},
      WellTypedArgsNested Ω regions vs τs → vs.length = τs.length
  | _, _, .nil => rfl
  | _, _, .cons _ ht => congrArg Nat.succ (wellTypedArgsNested_length_eq ht)

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem buildNestedAbsList_length_front (regions nestedInner : List RegionVar)
    (absIds pipeIds : List AbsId) (outerOf : RegionVar → List RegionVar)
    (pipeVals : RegionVar → List Val) (pipeProjs : RegionVar → List AbsProj)
    (mainVals : RegionVar → List Val) (mainProjs : RegionVar → List AbsProj)
    (pipeChildTys : RegionVar → List DataTy := fun _ => [])
    (outerEdgeTys : RegionVar → RegionVar → List DataTy := fun _ _ => [])
    (noPureShr : Bool := Bool.false) :
    (buildNestedAbsList regions nestedInner absIds pipeIds outerOf pipeVals pipeProjs mainVals mainProjs
      pipeChildTys outerEdgeTys noPureShr).length =
      regions.length + (regions.filter (fun r => nestedInner.contains r)).length := by
  dsimp only [buildNestedAbsList]
  have aux : ∀ (l : List RegionVar),
      (l.flatMap fun ρ =>
        let id_main := (lookupRegionAbsId? (absIds.zip regions) ρ).getD 0
        (if nestedInner.contains ρ then
          let id_pipe := (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ).getD 0
          let pipeWaits := (outerOf ρ).filterMap (lookupRegionAbsId? (absIds.zip regions))
          [ { absId := id_pipe, regions := [ρ], vals := pipeVals ρ, projs := pipeProjs ρ,
              waitsOn := pipeWaits, edgeOutTys := [(id_main, pipeChildTys ρ)], noPureShr := noPureShr },
            { absId := id_main, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ,
              waitsOn := [id_pipe], edgeOutTys := [], noPureShr := noPureShr } ]
        else
          let outEdges := (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap fun r_in =>
            (lookupRegionAbsId? (pipeIds.zip nestedInner) r_in).map fun id_pipe => (id_pipe, outerEdgeTys ρ r_in)
          [ { absId := id_main, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ,
              waitsOn := [], edgeOutTys := outEdges, noPureShr := noPureShr } ] : List RegionAbs)).length =
      l.length + (l.filter (fun r => nestedInner.contains r)).length := by
    intro l
    induction l with
    | nil => simp
    | cons r rs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.filter_cons]
      by_cases hc : nestedInner.contains r = Bool.true
      · simp only [hc, ↓reduceIte, List.length_cons, List.length_nil]
        rw [ih]; omega
      · have hcf : nestedInner.contains r = Bool.false := Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]
        rw [ih]; omega
  exact aux regions

end NestedCallFrontHelpers

section NestedCallFrontMain

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

/-- Shared Stage 1b call-site soundness bridging `evalArgs_lwp_nested_sound`,
    `callArgsNested_extract`, `ProgFnSpecsNested`, and the two post-call hooks
    (`FlatCallPostHook` and `NestedCallPostHook`). -/
theorem stmt_callSymbolic_nested_of_postHooks
    {CtxWF : NestedResCtx GF → Prop}
    (hCtx_flat : ∀ (ctx : NestedResCtx GF) consumers' edgeChildTys',
      CtxWF ctx → CtxWF { ctx with consumers := consumers', edgeChildTys := edgeChildTys' })
    (hCtx_nested : ∀ (ctx : NestedResCtx GF) resBor' resLoan' consumers' edgeChildTys'
        remAbs' remAbsShr' loanChildSlot',
      CtxWF ctx →
      (∀ ℓ, (∀ v shr, resBor' ℓ v shr ⊢ resBor' ℓ v shr ∗ resBor' ℓ v shr) ∨ resBor' ℓ = ctx.resBor ℓ) →
      (∀ ℓ, (∀ v shr hv₁ hv₂, resLoan' ℓ v shr hv₁ ⊢ resLoan' ℓ v shr hv₂) ∨ resLoan' ℓ = ctx.resLoan ℓ) →
      (∀ ℓ, (∀ v shr hv, resLoan' ℓ v shr hv ⊢ resLoan' ℓ v shr hv ∗ resLoan' ℓ v shr hv) ∨ resLoan' ℓ = ctx.resLoan ℓ) →
      (∀ ℓ k, loanChildSlot' ℓ = some k →
        (∃ p c i, k = LLBCSharp.SlotKey.childOut p c i) ∨ ctx.loanChildSlot? ℓ = some k) →
      CtxWF ⟨resBor', resLoan', consumers', edgeChildTys', remAbs', remAbsShr', loanChildSlot'⟩)
    (Hflat_post : FlatCallPostHook GF Eff CtxWF)
    (Hnested_post : NestedCallPostHook GF Eff CtxWF)
    (prog : Prog)
    (hprog_wf : ∀ (fn : FunName) (fd : FunDecl), prog.findFun? fn = some fd →
      fd.regions.Nodup ∧
      (∀ p ∈ fd.params, ∀ ρ ∈ p.2.nonStaticRegions, ρ ∈ fd.regions) ∧
      (∀ ρ ∈ fd.retTy.nonStaticRegions, ρ ∈ fd.regions) ∧
      (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = [] →
        (fd.params.map Prod.snd).all (fun τ => !τ.hasNestedMut) = Bool.true ∧
        fd.retTy.hasNestedMut = Bool.false) ∧
      (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy ≠ [] →
        (fd.params.map Prod.snd).all Ty.noRefInRef = Bool.true)) :
    CallNestedSoundProp GF Eff CtxWF prog := by
  intro R γt st E fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω₀ Ω_n Ω_abs Ω'
    dest fnName args onUnwind fd argVals As v_out v_p h u k
    hsub _hregions henv hfn hargs hinst habs hres hlook hoverwrite hupd hfresh hsize_p hsize_v
    _htys hret_regs _hcompat_out _hcompat_in _hcompat_bor hchild_call hnoPureShr hout_fd
  dsimp only [StmtGoalNested]
  iintro #HfnSpecs %ρ₀ %ctx %Φ_fail %Ψ ⟨%hwf₀, %hctx₀⟩ Hst Hwp
  obtain ⟨hndR, _hparam_regs, _hret_regs', hflat_wf, hnested_noRef⟩ := hprog_wf fnName fd hfn
  icases (OwnStateNestedBaseFrameAt.extract_semWF (GF := GF) (Eff := Eff) hwf₀) $$ Hst with
    ⟨%hsemWF₀, Hst⟩
  dsimp only [OwnStateNestedBaseFrameAt]
  icases Hst with ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsAbsReq, %fracsAbsOut,
    %f_pool, %ls_pool, %hpin₀, Hst⟩
  icases OwnStateNested.keep_pure_dom $$ Hst with ⟨Hst, %hL_ext_dom, %hq_bor⟩
  ihave Hinterm := OwnStateNested.to_interm $$ Hst
  obtain ⟨ρ_args, heval_env⟩ := EvalArgs.exists_envI (S₀ := { Ω := Ω₀, ρ := ρ₀ }) hargs hsemWF₀
  have hev_props := evalArgsEnvI_props_nl heval_env
  have hstep_n : EnvStepRel Ω₀ Ω_n := hev_props.1
  have habs_n : Ω_n.abs = Ω₀.abs := hev_props.2.1
  have hu_fresh_n : Ω_n (.unnamed u) = none := env_unnamed_none_of_call_upd habs hres hlook hupd hfresh
  have hres_n : ResolvePlace Ω_n .mut dest h :=
    resolvePlace_pushAbsList_of_ne_imm_nl (by decide) (habs ▸ hres)
  icases (callSymbolic_peek_dest_nl henv hstep_n habs hres hlook hoverwrite) $$ Hinterm with
    ⟨Hinterm, %hpeek_raw⟩
  have hpeek : ∃ dv_p : DataVal,
      v_p.isBot = Bool.false →
        translatePlaceITree Ω₀ dest ρ₀ = LeanDev.ITree.ITree.ret dv_p ∧
        ∃ hv_r, ρ₀.getVar (.prog dest.rootVar) = some hv_r ∧
          dataValLookup? hv_r (holeToValHole h) = some dv_p := by
    by_cases hnb : v_p.isBot = Bool.false
    · obtain ⟨dv_p, htr, hv_r, hget, hlu⟩ := hpeek_raw hnb
      exact ⟨dv_p, fun _ => ⟨htr, hv_r, hget, hlu⟩⟩
    · exact ⟨.unit, fun hcon => False.elim (hnb hcon)⟩
  obtain ⟨dv_p, hpeek_dest⟩ := hpeek
  let ρ_anon : SemEnv Eff := if v_p.isBot then ρ₀ else ρ₀.setVar (.anon u) dv_p
  dsimp only [ofSymbolicStmt]
  iapply (lwp_call_cps_onUnwind_or_abort_nl (γt := γt) (s := st) (E := E)
    (env := env) (dest := ofSymbolicPlace dest) (fnName := fnName)
    (args := args.map ofSymbolicOperand) (onUnwind := ofSymbolicStmt onUnwind)
    (Φ := BranchPostNested CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext
      [(Outcome.unit, Ω'.set (.unnamed u) v_p)] [k] Φ_fail Ψ))
  rw [List.map_map,
    ← List.nil_append (args.map (LLBC.Iris.toRuntimeOperand env ∘ ofSymbolicOperand)),
    ← show PL.Iris.EctxItem.valExprs [] = [] from rfl]
  iapply lwp_call_eval_args
  iapply (evalArgs_lwp_nested_sound (hlc := hlc) (GF := GF) (Eff := Eff)
    (γt := γt) (s := st) (E := E) (env := env) (bMap := bMap) (fnName := fnName)
    (Ω_tr := Ω₀) (ρ_tr := ρ₀) (S_cur := { Ω := Ω₀, ρ := ρ₀ })
    (S_fin := { Ω := Ω_n, ρ := ρ_args })
    henv hwf₀.wf.allUniqueAbs hwf₀.uniqueLoanShr heval_env hwf₀.wf.allUniqueAbs
    hwf₀.uniqueLoanShr hwf₀.loanShrClean hwf₀.sharedLoansBorrowsHaveLoan hsemWF₀
    (EnvStepRel.refl Ω₀) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)) $$ Hinterm
  iintro %arg_llbcs %arg_hvs %arg_pls %u_anons %arg_fs %f_pool' %fracsEnv'
    ⟨%hl1, %hl2, %hl3, %hl4, %hl5, %hf_pool', %hfa_op⟩ Hlist Hinterm_n
  have hargs_itree : EvalArgsListITree Ω₀ args ρ₀ = LeanDev.ITree.ITree.ret arg_hvs :=
    EvalArgsListITree_eq_ret_of_forall2 Ω₀ ρ₀ hfa_op
  cases hfn_sem : fnEnv fnName with
  | none =>
    irevert Hwp
    dsimp only [LeanDev.ITree.Iris.wpMWithFail]
    rw [wpWithFail_applyCallSymbolicITree_none _ E Φ_fail fnEnv Ω₀ dest fnName args fd As v_out v_p u k
      ρ₀ dv_p (fun hnb => (hpeek_dest hnb).1) hargs_itree hfn_sem Ψ]
    iintro Hwp
    imod Hwp
    iexfalso
    iexact Hwp
  | some f_sem =>
    irevert Hwp
    dsimp only [LeanDev.ITree.Iris.wpMWithFail]
    rw [wpWithFail_applyCallSymbolicITree _ E Φ_fail fnEnv Ω₀ dest fnName args fd As v_out v_p u k
      ρ₀ dv_p (fun hnb => (hpeek_dest hnb).1) hargs_itree hfn_sem Ψ]
    iintro Hwp
    imod Hwp
    obtain ⟨hall_n, huniq_n, hclean_n, _⟩ :=
      hargs.preserves_loanShr hwf₀.wf.allUniqueAbs hwf₀.uniqueLoanShr hwf₀.loanShrClean
    have hnd_As : (As.map RegionAbs.absId).Nodup := InstSig.abs_nodup hinst
    have hρ_anon_prog : ∀ x, ρ_anon.getVar (.prog x) = ρ₀.getVar (.prog x) := fun x => by
      dsimp only [ρ_anon]; split <;> simp [SemEnv.getVar, SemEnv.setVar]
    have hρ_anon_sym : ∀ σ, ρ_anon.getVar (.sym σ) = ρ₀.getVar (.sym σ) := fun σ => by
      dsimp only [ρ_anon]; split <;> simp [SemEnv.getVar, SemEnv.setVar]
    have hρ_anon_back : ∀ a, ρ_anon.getBack a = ρ₀.getBack a := fun a => by
      dsimp only [ρ_anon]; split <;> simp [SemEnv.getBack, SemEnv.setVar]
    have hρ_anon_peek : v_p.isBot = Bool.false →
        ρ_anon.getVar (.anon u) = some dv_p ∧
        ∃ hv_r, ρ_anon.getVar (.prog dest.rootVar) = some hv_r ∧
          dataValLookup? hv_r (holeToValHole h) = some dv_p := by
      intro hnb
      obtain ⟨_, hv_r, hget, hlu⟩ := hpeek_dest hnb
      refine ⟨?_, hv_r, by rw [hρ_anon_prog, hget], hlu⟩
      dsimp only [ρ_anon]; rw [hnb]; simp [SemEnv.getVar, SemEnv.setVar]
    ihave Hinterm_anon := (OwnIntermNested.congr_env
      (ρ' := ρ_anon)
      (fun σ hnf => by
        rw [hρ_anon_sym]
        exact Classical.byContradiction fun hne => by
          obtain ⟨σ', heq, hfr⟩ := hev_props.2.2.2.1 (.sym σ) (Ne.symm hne)
          cases heq
          exact hnf hfr)
      (fun id v hget _ => by
        cases id with
        | var x =>
          dsimp only [identKey]; rw [hρ_anon_prog]
          exact (hev_props.2.2.2.2 (.prog x) (fun _ hc => by cases hc)).symm
        | unnamed u' =>
          have hne_u : u' ≠ u := fun heq => by
            subst heq; rw [hu_fresh_n] at hget; cases hget
          have hget_anon : ρ_anon.getVar (.anon u') = ρ₀.getVar (.anon u') := by
            dsimp only [ρ_anon]; split
            · rfl
            · simp [SemEnv.getVar, SemEnv.setVar, hne_u]
          dsimp only [identKey]; rw [hget_anon]
          exact (hev_props.2.2.2.2 (.anon u') (fun _ hc => by cases hc)).symm)
      (fun A _ => by
        rw [hρ_anon_back]
        exact (hev_props.2.2.1 A.absId).symm)) $$ Hinterm_n
    icases OwnIntermNested.symBs_nodup $$ Hinterm_anon with ⟨%hsym_nodup, Hinterm_anon⟩
    icases ownIntermNested_focus_pool_static huniq_n $$ Hinterm_anon with
      ⟨⟨%hpool_nodup, %hf_pool_mem, %hshr_pos, %hfind_shr⟩, Hpool, Hclose_pool⟩
    have ⟨hlen_argVals, hws2, hnoStaticReg, hpShape_fd, hrShape_fd⟩ :
        argVals.length = (fd.params.map Prod.snd).length ∧
        wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true ∧
        fd.regions.contains staticRegion = Bool.false ∧
        (fd.params.map Prod.snd).all Ty.staticShapeOk = Bool.true ∧
        fd.retTy.staticShapeOk = Bool.true := by
      by_cases hne : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = []
      · obtain ⟨_, _, _, _, _, _, _, _, hwt_flat, _, _, _, _, _, _, _, _, hnoSt, hpSh, hrSh, _⟩ :=
          InstSig.abs_spec hinst hne
        refine ⟨wellTypedArgsNested_length_eq (WellTypedArgs.to_nested hwt_flat), ?_, hnoSt, hpSh, hrSh⟩
        dsimp only [wellShapedNested2Sig]; rw [hne]; rfl
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwt_n, _, _, _, _, _, _, _, hws2, _, _, _, hnoSt, hpSh, hrSh, _⟩ :=
          InstSig.abs_nested_spec hinst hne
        exact ⟨wellTypedArgsNested_length_eq hwt_n, hws2, hnoSt, hpSh, hrSh⟩
    have hlen_params_argVals : argVals.length = fd.params.length := by
      simpa [List.length_map] using hlen_argVals
    have hlen_llbcs : fd.params.length = arg_llbcs.length := by omega
    have hlen_pls_llbcs : arg_pls.length = arg_llbcs.length := by omega
    have hlen_pls_u : arg_pls.length = u_anons.length := by omega
    have hnd_bms : ∀ ℓ, (argVals.map (Val.countBorrowMut ℓ)).sum ≤ 1 := fun ℓ => by
      rcases (EvalArgs.borrowMut_inv_cw_nl hwf₀.wf hargs ℓ).1 with ⟨_, hle⟩ | ⟨_, hz⟩ <;> omega
    have h_ext :
        (([∗list] p ∈ argVals.zip (arg_fs.zip (arg_llbcs.zip (arg_hvs.zip (arg_pls.zip u_anons)))),
          LLBC.Iris.HasValConcretizes p.2.2.1 p.2.2.2.2.1 ∗ (p.2.2.2.2.2 ↦anon[γt] p.2.2.1) ∗
          symRawShrBagOf γt S_sym (valAllSymBs p.1) ∗
          (∃ ρ_arg, OwnValFrac (GF := GF) γt L S ρ_arg p.2.1 p.1 p.2.2.1 p.2.2.2.1 S_sym)) ∗
          shrTokBag (GF := GF) γt L S f_pool' ls_pool) ⊢
        ∃ (envInShrs poolInShrs : List (RegionVar × Loan × PosFrac × LLBC.Val))
          (symShrs allShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
          (f_pool'' : FracMap),
          ⌜List.Forall₂ (fun τ v_hv => TyMatchesLLBC τ v_hv.1 v_hv.2)
              (fd.params.map Prod.snd) (arg_llbcs.zip arg_hvs) ∧
            ShrTokMatch allShrs
              (((fd.params.map Prod.snd).zip (arg_llbcs.zip arg_hvs)).flatMap
                fun q => llbcShrLeavesNested q.1 q.2.1 q.2.2) ∧
            ((fd.params.map Prod.snd).all (fun τ => !τ.hasNestedMut) = Bool.true →
              ShrTokMatch allShrs
                (((fd.params.map Prod.snd).zip (arg_llbcs.zip arg_hvs)).flatMap
                  fun q => llbcShrLeaves q.1 q.2.1 q.2.2)) ∧
            allShrs.Perm ((envInShrs ++ poolInShrs).map (fun x => (x.1, L x.2.1, x.2.2)) ++ symShrs) ∧
            (∀ acc, arg_fs.foldl FracMap.add acc = FracMap.add acc (shrFoldNested envInShrs)) ∧
            f_pool' = FracMap.add (shrFoldNested poolInShrs) f_pool'' ∧
            (∀ ℓ, (f_pool'' ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
            (∀ ℓ, Ω_n.containsLoanShr ℓ → optFracIsPos (f_pool'' ℓ)) ∧
            (∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in (ps : List (Var × Ty)),
              ps.map Prod.snd = fd.params.map Prod.snd →
              ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
                ps_dir ps_nest projs_in pipe_in →
              List.Forall₂ (fun kp sl => kp.1 = L sl.1 ∧ kp.2 = sl.2)
                (llbcBorrowsOutListAtNested r ps arg_llbcs)
                (ps_dir.flatMap activeBorrowMutTys) ∧
              ((ps.zip arg_llbcs).flatMap fun q => llbcNestedPendingLoansAt r q.1.2 q.2) =
                pipe_in.filterMap (fun p => match p with | .pendingProjLoans ℓ τ_in _ => some (L ℓ, τ_in) | _ => none) ∧
              (∀ p ∈ pipe_in, ∃ ℓ τ_in, p = .pendingProjLoans ℓ τ_in [r]) ∧
              ((ps.zip arg_llbcs).flatMap fun q => llbcNestedParamMutSlotsAt r q.1.2 q.2) =
                ((ps.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2) ++
                ((ps.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2) ∧
              (∀ p ∈ ps_nest.flatMap activeBorrowMutTys, isNestedMutSlot p.2 = Bool.false) ∧
              (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = [] →
                (projs_in.filterMap AbsProj.projBorrowsSlotData?).length =
                  (((ps.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                    ((ps.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2)).length) ∧
              (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy ≠ [] →
                TyFlattenTargetMatchList r
                  (((ps.zip (argVals.zip arg_llbcs)).flatMap fun q =>
                    llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2).map Prod.fst)
                  ((ps_nest.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) ∧
                TyFlattenTargetMatchList r
                  ((((ps.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                    ((ps.zip (argVals.zip arg_llbcs)).flatMap fun q =>
                      llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2)).map Prod.fst)
                  ((projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd))) ∧
            (∀ r ps_dir ps_nest projs_in pipe_in,
              ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
                ps_dir ps_nest projs_in pipe_in →
              ∀ ℓ, ((ps_dir ++ ps_nest).any (Val.containsBorrowShrRes ℓ)) = Bool.true ↔
                ∃ x ∈ envInShrs ++ poolInShrs, x.1 = r ∧ x.2.1 = ℓ) ∧
            (∀ x ∈ envInShrs ++ poolInShrs,
              (x.1 ∈ fd.regions ∨
                (x.1 = staticRegion ∧ ∃ A ∈ Ω_n.abs, A.isStatic = Bool.true ∧ A.containsLoanShr x.2.1 = Bool.true)) ∧
              Ω_n.containsLoanShr x.2.1 ∧
              ∃ hv_s, S x.2.1 = some (x.2.2.2, hv_s)) ∧
            (∀ x ∈ symShrs, x.1 ∈ fd.regions)⌝ ∗
          ([∗list] p ∈ arg_pls.zip (arg_llbcs.zip u_anons),
            LLBC.Iris.HasValConcretizes p.2.1 p.1 ∗ (p.2.2 ↦anon[γt] p.2.1)) ∗
          rawShrTokBag γt (allShrs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
          shrTokBag (GF := GF) γt L S f_pool'' ls_pool ∗
          ⌜nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy ≠ [] →
            ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in (ps : List (Var × Ty)),
              ps.map Prod.snd = fd.params.map Prod.snd →
              ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
                ps_dir ps_nest projs_in pipe_in →
              ∀ (ctx : NestedResCtx GF) hvs,
                hvs.length =
                  ((ps.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2).length →
                concreteProjMut (GF := GF) γt r
                  ((ps.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2) hvs ⊢
                  absMutBorrowOutputsNested (GF := GF) γt L ctx
                    (ps_nest.flatMap activeBorrowMutTys)
                    (flattenDataValsToTys
                      (((ps.zip (argVals.zip arg_llbcs)).flatMap fun q =>
                        llbcNestedParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2).map fun q => giveBackDataTy [r] q.1)
                      ((ps_nest.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) hvs)⌝ ∗
          ⌜(nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = [] →
              ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in (ps : List (Var × Ty)),
                ps.map Prod.snd = fd.params.map Prod.snd →
                ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
                  ps_dir ps_nest projs_in pipe_in →
                ∀ hvs, hvs.length =
                  (((ps.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                    ((ps.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2)).length →
                  concreteProjMut (GF := GF) γt r
                    (((ps.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                      ((ps.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2)) hvs ⊢
                    absProjMutOutputs (GF := GF) γt S_sym projs_in hvs) ∧
            (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy ≠ [] →
              ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in (ps : List (Var × Ty)),
                ps.map Prod.snd = fd.params.map Prod.snd →
                ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
                  ps_dir ps_nest projs_in pipe_in →
                ∀ hvs, hvs.length =
                  (((ps.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                    ((ps.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2)).length →
                  concreteProjMut (GF := GF) γt r
                    (((ps.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                      ((ps.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2)) hvs ⊢
                    absProjMutOutputs (GF := GF) γt S_sym projs_in
                      (flattenDataValsToTys
                        ((((ps.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                          ((ps.zip (argVals.zip arg_llbcs)).flatMap fun q =>
                            llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2)).map fun q => giveBackDataTy [r] q.1)
                        ((projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs))⌝ ∗
          ⌜∀ r ps_dir ps_nest projs_in pipe_in (ps : List (Var × Ty)),
            ps.map Prod.snd = fd.params.map Prod.snd →
            ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
              ps_dir ps_nest projs_in pipe_in →
            rawShrTokBag (GF := GF) γt (shrTokAt r symShrs) ∗
              concreteProjShr γt r
                ((ps.zip arg_llbcs).flatMap fun q =>
                  adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2) ⊢
              absProjShrOutputs γt S_sym projs_in⌝ := by
      iintro ⟨H_in, H_pool⟩
      by_cases hne : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = []
      · obtain ⟨_, _, _, _, _, _, _, _, hwt_flat, _⟩ := InstSig.abs_spec hinst hne
        obtain ⟨hnn, _⟩ := hflat_wf hne
        icases callArgsFlatInNested_extract (γt := γt) (L := L) (S := S) (S_sym := S_sym)
          (Ω := Ω_n) (regions := fd.regions)
          (ρ_s := ρ_anon.vars) hfind_shr hall_n huniq_n hpool_nodup hwt_flat hnn
          hl5 hl1 hl2 hl3 hl4 hf_pool_mem hshr_pos $$ [H_in H_pool] with
          ⟨%envInShrs, %poolInShrs, %symShrs, %allShrs, %f_pool'',
            ⟨%hp_e, Hconcs, Hshr_all, Hpool'', %_hpm_n, %hpm_o, %hps_o⟩⟩
        · iframe H_in H_pool
        rcases hp_e with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
        iexists envInShrs, poolInShrs, symShrs, allShrs, f_pool''
        isplitl []
        · ipureintro
          refine ⟨h1, h2, h3, h4, h5, h6, h7, h8,
            fun r hr ps_dir ps_nest projs_in pipe_in ps hps hpj => ?_,
            h10, h11, h12⟩
          have hq := h9 r hr ps_dir ps_nest projs_in pipe_in ps hps hpj
          exact ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.2.1,
            fun _ => hq.2.2.2.2.2.2, fun hne' => absurd hne hne'⟩
        isplitl [Hconcs]; · iexact Hconcs
        isplitl [Hshr_all]; · iexact Hshr_all
        isplitl [Hpool'']; · iexact Hpool''
        isplitl []; · ipureintro; intro hne'; exact absurd hne hne'
        isplitl []; · ipureintro; exact ⟨fun _ => hpm_o, fun hne' => absurd hne hne'⟩
        · ipureintro; exact hps_o
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwt_n, _, _, _, _, _, _, _, hws2', hord, _⟩ :=
          InstSig.abs_nested_spec hinst hne
        have hlen_av : argVals.length = (fd.params.map Prod.snd).length :=
          wellTypedArgsNested_length_eq hwt_n
        obtain ⟨hnsum, hbms, hnoMix⟩ := ws2_callArgsNested_guards hws2' hne hlen_av
        have hord_n : ∀ r ∈ fd.regions, nestedArgMutOrderListAux r argVals (fd.params.map Prod.snd) = Bool.true := by
          dsimp only [nestedArgMutOrderOk] at hord
          exact fun r hr => List.all_eq_true.mp hord r hr
        icases callArgsNested_extract (GF := GF) (γt := γt) (L := L) (S := S) (S_sym := S_sym)
          (Ω := Ω_n) (regions := fd.regions)
          (ρ_s := ρ_anon.vars) hfind_shr hall_n huniq_n hpool_nodup hwt_n hnsum
          hbms hnoMix hord_n hl5 hl1 hl2 hl3 hl4 hf_pool_mem hshr_pos $$ [H_in H_pool] with
          ⟨%envInShrs, %poolInShrs, %symShrs, %allShrs, %f_pool'',
            ⟨%hp_e, Hconcs, Hshr_all, Hpool'', %hpm_n, %hpm_o, %hps_o⟩⟩
        · iframe H_in H_pool
        rcases hp_e with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
        iexists envInShrs, poolInShrs, symShrs, allShrs, f_pool''
        isplitl []
        · ipureintro
          refine ⟨h1, h2, h3, h4, h5, h6, h7, h8,
            fun r hr ps_dir ps_nest projs_in pipe_in ps hps hpj => ?_,
            h10, h11, h12⟩
          have hq := h9 r hr ps_dir ps_nest projs_in pipe_in ps hps hpj
          exact ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.2.1,
            fun hne' => absurd hne' hne, fun _ => ⟨hq.2.2.2.2.1, hq.2.2.2.2.2.2⟩⟩
        isplitl [Hconcs]; · iexact Hconcs
        isplitl [Hshr_all]; · iexact Hshr_all
        isplitl [Hpool'']; · iexact Hpool''
        isplitl []; · ipureintro; intro _; exact hpm_n
        isplitl []; · ipureintro; exact ⟨fun hne' => absurd hne' hne, fun _ => hpm_o⟩
        · ipureintro; exact hps_o
    icases (ownValFrac_list_valMatchesLLBC_peek (GF := GF) (γt := γt) (L := L) (S := S) (S_sym := S_sym) _) $$ Hlist with
      ⟨Hlist, %hm_args⟩
    have hin_projs_spine : ∀ r ps_dir ps_nest projs_in pipe_in,
        ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
          ps_dir ps_nest projs_in pipe_in →
        ∀ p ∈ projs_in, p.isPending = Bool.false →
          ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) := by
      intro r ps_dir ps_nest projs_in pipe_in hpj p hp hnp
      let us := (arg_llbcs.zip arg_hvs).map fun q => (q.1.stripShrLoans, q.2)
      refine valMatchesLLBCOwn_projInputsNested_shrSpine (L := L) (S := S) (us := us) (fun q hq => ?_)
        (by simp [us, List.length_zip]; omega) hpj p hp hnp
      obtain ⟨k, hk, hqk⟩ := List.getElem_of_mem hq
      have hk1 : k < argVals.length := by simp [List.length_zip, us] at hk; omega
      have hmem_k := List.getElem_mem
        (l := argVals.zip (arg_fs.zip (arg_llbcs.zip (arg_hvs.zip (arg_pls.zip u_anons)))))
        (n := k) (by simp [List.length_zip]; omega)
      obtain ⟨ρ_arg, hvm⟩ := hm_args _ hmem_k
      simp only [List.getElem_zip, List.getElem_map, us] at hqk hvm
      rw [← hqk]
      exact ⟨ρ_arg, hvm⟩
    icases h_ext $$ [Hlist Hpool] with
      ⟨%envInShrs, %poolInShrs, %symShrs, %allShrs, %f_pool'', Hrest⟩
    · iframe Hlist Hpool
    icases Hrest with
      ⟨%h_extract_pure, Hconcs, Hshr_all, Hpool'', %h_ext_pm_nest, %h_ext_pm_out, %h_ext_ps_out⟩
    obtain ⟨htm_args, hshr_args_nest, hshr_args_flat, hperm, hfold_acc, hf_pool_split,
      hf_pool''_cov, hf_pool''_pos, h_region_all, h_inShr_dom, hin_ok, hsym_ok⟩ := h_extract_pure
    let rawInShrs := envInShrs ++ poolInShrs
    let inShrs := rawInShrs.filter (fun x => x.1 != staticRegion)
    let dropShrs := rawInShrs.filter (fun x => x.1 == staticRegion)
    obtain ⟨hpart_shr, hperm_filt, hin_inShrs, hdrop_static, hheld_imp_env, hdom_iff⟩ :=
      shrFoldNested_split_static hnoStaticReg hperm hin_ok hsym_ok
    have hfold_eq : List.foldl FracMap.add FracMap.empty arg_fs = shrFoldNested envInShrs := by
      rw [hfold_acc FracMap.empty, FracMap.empty_add]
    have hheld_imp : ∀ ℓ, ((arg_fs.foldl FracMap.add FracMap.empty) ℓ).isSome = Bool.true →
        (shrFoldNested inShrs ℓ).isSome = Bool.true ∨ (shrFoldNested dropShrs ℓ).isSome = Bool.true := by
      intro ℓ hs
      rw [hfold_eq] at hs
      exact hheld_imp_env ℓ hs
    have hsum_pool_eq :
        FracMap.add (FracMap.add (shrFoldNested inShrs) (shrFoldNested dropShrs)) f_pool'' =
          FracMap.add (arg_fs.foldl FracMap.add FracMap.empty) f_pool' := by
      rw [hpart_shr, hfold_eq, shrFoldNested_append, FracMap.add_assoc, ← hf_pool_split]
    have h_inShr_dom_fin : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
        ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd) ps_dir ps_nest projs_in pipe_in →
        ∀ ℓ, ((ps_dir ++ ps_nest).any (Val.containsBorrowShrRes ℓ)) = Bool.true ↔
          ∃ x ∈ inShrs, x.1 = r ∧ x.2.1 = ℓ :=
      fun r hr ps_dir ps_nest projs_in pipe_in hpj ℓ =>
        (h_inShr_dom r ps_dir ps_nest projs_in pipe_in hpj ℓ).trans (hdom_iff r hr ℓ)
    ihave Hinterm_fin := Hclose_pool $$ %f_pool'' %(shrFoldNested inShrs) %(shrFoldNested dropShrs)
      %⟨hf_pool''_cov, hf_pool''_pos, hdrop_static, hheld_imp, hsum_pool_eq⟩ Hpool''
    irevert Hinterm_fin; rw [List.nil_append]; iintro Hinterm_fin
    imod (unpack_anon_ownVal_list_nl (E := E) hlen_pls_llbcs hlen_pls_u) $$ Hconcs with ⟨%hval_llbcs, Hown_args⟩
    let paramTys := fd.params.map Prod.snd
    let nestedInner := nestedInnerRegionsOf fd.regions paramTys fd.retTy
    let idx : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog :=
      { fnName := fnName
        fd := fd
        hfd := hfn
        arg_pls := arg_pls
        arg_llbcs := arg_llbcs
        arg_hvs := arg_hvs
        shrArgs := allShrs
        hlen_pls := by omega
        Φ_fail := Φ_fail
        Ψ_itree := fun
          | .inl (hv_ret, backs) =>
            LeanDev.ITree.Iris.wpMWithFail E Φ_fail
              (runCallOkBranch Ω₀ dest fd As v_out hv_ret backs k ρ_anon) Ψ
          | .inr _ => iprop(|={E}=> False) }
    rw [show ([] ++ arg_pls) = idx.arg_pls from rfl]
    irevert HfnSpecs
    dsimp only [ProgFnSpecsNested, LLBC.Iris.LAllFnSpecs]
    iintro #HfnSpecs
    ihave Hpre : funSpecPreNested γt E fnEnv idx $$ [Hown_args Hshr_all Hwp]
    · dsimp only [funSpecPreNested, idx]
      iexists f_sem
      isplitl []
      · ipureintro
        by_cases his : (!(nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).isEmpty) = Bool.true
        · have his_empty : (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).isEmpty = Bool.false := by
            simpa using his
          have hisN2 : fd.isStage1bNested2Sig = Bool.true :=
            isStage1bNested2Sig_of_ws2_outlives_empty fd his_empty hws2 hout_fd
          have hfl_f : fd.isStage1aFlatSig = Bool.false :=
            FunDecl.isStage1aFlatSig_false_of_isStage1bNested2Sig hisN2
          refine ⟨hfn_sem, by omega, by omega, ?_, ?_, ?_⟩
          · simp only [hfl_f, hisN2, Bool.false_eq_true, ↓reduceIte]; exact hws2
          · simpa [hfl_f, hisN2] using forall₂_param_tyMatches_of_map_snd htm_args
          · simp only [hfl_f, hisN2, Bool.false_eq_true, ↓reduceIte]
            rw [← flatMap_leaves_map_snd llbcShrLeavesNested]
            exact hshr_args_nest
        · have his_f : (!(nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).isEmpty) = Bool.false :=
            Bool.eq_false_iff.mpr his
          have hne_nil : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = [] := by
            cases hni : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy with
            | nil => rfl
            | cons _ _ => rw [hni] at his_f; simp at his_f
          have hnn_p := (hflat_wf hne_nil).1
          have hnn_ret := (hflat_wf hne_nil).2
          have hfl_t : fd.isStage1aFlatSig = Bool.true :=
            isStage1aFlatSig_of_hasNestedMut_false_outlives_empty fd
              (fun τ hτ => by simpa [Bool.not_eq_true'] using List.all_eq_true.mp hnn_p τ hτ)
              hnn_ret hout_fd
          refine ⟨hfn_sem, by omega, by omega, ?_, ?_, ?_⟩
          · simp only [hfl_t, ↓reduceIte]
          · simpa [hfl_t] using forall₂_param_tyMatches_of_map_snd htm_args
          · simp only [hfl_t, ↓reduceIte]
            rw [← flatMap_leaves_map_snd llbcShrLeaves]
            exact hshr_args_flat hnn_p
      isplitl [Hown_args]
      · iapply (ownVal_list_add_isLLBC_front hval_llbcs)
        iexact Hown_args
      isplitl [Hshr_all]
      · iexact Hshr_all
      · iexact Hwp
    ihave Hcall := HfnSpecs $$ %idx Hpre
    irevert Hcall; dsimp only [funSpecFnNested, funSpecArgsNested]; iintro Hcall
    iapply LLBC.Iris.lwp_wand $$ Hcall
    · iintro %w_call Hpost
      cases w_call with
      | eff e =>
        cases e with
        | panic =>
          icases funSpecPostNested_panic_psi idx $$ Hpost with ⟨%_pbs, HΨ⟩
          imod HΨ
          irevert HΨ; dsimp only [idx]; iintro HΨ
          imod HΨ
          iexfalso; iexact HΨ
        | abort =>
          irevert Hpost; dsimp only [funSpecPostNested, idx]; iintro Hpost
          imod Hpost
          imodintro
          iright; iright
          isplitl []; · ipureintro; rfl
          · unfold BranchPostNested
            ileft; isplitl []; · ipureintro; rfl
            · iexact Hpost
        | _ =>
          irevert Hpost; dsimp only [funSpecPostNested, idx]; iintro Hpost
          iexfalso; iexact Hpost
      | val vs_ret =>
        imodintro
        ileft
        iexists vs_ret
        isplitl []
        · ipureintro; rfl
        iapply LLBC.Iris.fupd_lwp
        iapply (LLBC.Iris.lwp_mono
          (branchPostSingleNested_to_BranchPostNested_cons (CtxWF := CtxWF) (γt := γt) (E := E)
            (bMap := bMap) (qTargets := qTargets) (L_ext := L_ext) (S_ext := S_ext)
            (S_sym_ext := S_sym_ext) (Ω' := Ω'.set (.unnamed u) v_p) (k := k)
            (S_tail := []) (K_tail := []) (Φ_fail := Φ_fail) (Ψ := Ψ)))
        have h_bor_fa : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
            ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
              ps_dir ps_nest projs_in pipe_in →
            List.Forall₂
              (fun kp sl => kp.1 = L sl.1 ∧ kp.2 = sl.2)
              (llbcBorrowsOutListAtNested r fd.params arg_llbcs)
              (ps_dir.flatMap activeBorrowMutTys) :=
          fun r hr ps_dir ps_nest projs_in pipe_in hpj =>
            (h_region_all r hr ps_dir ps_nest projs_in pipe_in fd.params rfl hpj).1
        by_cases hne_ni : nestedInnerRegionsOf fd.regions paramTys fd.retTy = []
        · have h_proj_len : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
              ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
                ps_dir ps_nest projs_in pipe_in →
              (projs_in.filterMap AbsProj.projBorrowsSlotData?).length =
                ((fd.params.zip arg_llbcs |>.flatMap (fun q => llbcMutProjSlotsAt r q.1.2 q.2)) ++
                  (fd.params.zip (argVals.zip arg_llbcs) |>.flatMap
                    (fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2))).length :=
            fun r hr ps_dir ps_nest projs_in pipe_in hpj =>
              (h_region_all r hr ps_dir ps_nest projs_in pipe_in fd.params rfl hpj).2.2.2.2.2.1 hne_ni
          have ⟨hnn_p, hnn_ret⟩ := hflat_wf hne_ni
          have hfl_t : fd.isStage1aFlatSig = Bool.true :=
            isStage1aFlatSig_of_hasNestedMut_false_outlives_empty fd
              (fun τ hτ => by simpa [Bool.not_eq_true'] using List.all_eq_true.mp hnn_p τ hτ)
              hnn_ret hout_fd
          irevert Hpost; dsimp only [funSpecPostNested, idx]; rw [hfl_t]; simp only [↓reduceIte]; iintro Hpost
          icases Hpost with ⟨%v_ret_llbc, %hv_ret, %backHVs, %shrRets,
            ⟨%hvs_len, %hvret_llbc, %hvret_nool, %hvret_sz, %htm_ret, %hback_len, %hshr_ret⟩,
            Hown_ret, Hshr_rets, HΨ, Hconc⟩
          imod HΨ
          imodintro
          irevert HΨ; dsimp only [runCallOkBranch]; iintro HΨ
          have hpure_flat : ∀ A ∈ As, A.isStatic = Bool.false → ITree.Iris.pureShrM GF Eff = Bool.true →
              A.noPureShr = Bool.false → !fd.emitBack = Bool.true := fun A hA hns _ hnp => by
            have hni_fd : fd.nestedInnerRegions = [] := (funDecl_nestedInnerRegions_eq fd).trans hne_ni
            have h1 := hnoPureShr A hA
            rw [hnp, hns, List.isEmpty_iff.mpr hni_fd] at h1
            simp only [Bool.false_eq_true, ↓reduceIte] at h1
            have h2 : fd.isPureShrCallee = Bool.true := by
              cases hpc : fd.isPureShrCallee
              · simp only [hpc, Bool.not_false] at h1; exact Bool.noConfusion h1
              · rfl
            rw [FunDecl.isPureShrCallee_eq, Bool.and_eq_true] at h2
            exact h2.2
          have hni_fd : fd.nestedInnerRegions = [] := (funDecl_nestedInnerRegions_eq fd).trans hne_ni
          have hAs_filt_len : (As.filter (!·.isStatic)).length = fd.regions.length := by
            obtain ⟨absIds, A_in, A_out, noPureShr, staticId, hlen_a, _, _, _, _, _, _, _, _, _, _, _, hnoSt, _, _, rfl⟩ :=
              InstSig.abs_spec hinst hne_ni
            rw [List.filter_append, filter_not_isStatic_zip_map _ hnoSt (fun _ _ => rfl),
              mkStaticOutAbs_filter_not_isStatic, List.append_nil]
            simp [List.length_map, hlen_a]
          have hnd_As_filt : ((As.filter (!·.isStatic)).map RegionAbs.absId).Nodup := by
            have hsub : List.Sublist ((As.filter (!·.isStatic)).map RegionAbs.absId) (As.map RegionAbs.absId) :=
              (List.filter_sublist).map RegionAbs.absId
            exact hsub.nodup hnd_As
          by_cases hms : fd.hasNonStaticMutSignature = Bool.true
          · simp only [hms, ↓reduceIte] at hback_len ⊢
            obtain ⟨ρ_backs, hbind⟩ := bindCallBacks_exists_of_length_eq (As.filter (!·.isStatic)) backHVs
              (bindStaticCallBacks As ρ_anon) (hAs_filt_len.trans hback_len.symm)
            have hbindFor : bindCallBacksFor fd As backHVs ρ_anon = some ρ_backs := by
              rw [bindCallBacksFor_of_empty fd As backHVs ρ_anon hni_fd]; exact hbind
            irevert HΨ; rw [hbindFor]; iintro HΨ
            have hρ_backs_prog : ∀ x, ρ_backs.getVar (.prog x) = ρ_anon.getVar (.prog x) :=
              fun x => getVar_bindCallBacksFor hbindFor (.prog x)
            have hρ_backs_sym : ∀ σ, ρ_backs.getVar (.sym σ) = ρ_anon.getVar (.sym σ) :=
              fun σ => getVar_bindCallBacksFor hbindFor (.sym σ)
            have hρ_backs_anon : ∀ u', ρ_backs.getVar (.anon u') = ρ_anon.getVar (.anon u') :=
              fun u' => getVar_bindCallBacksFor hbindFor (.anon u')
            have hρ_backs_old : ∀ A ∈ Ω_n.abs, ρ_backs.getBack A.absId = ρ_anon.getBack A.absId := by
              intro A hA
              apply getBack_bindCallBacksFor_of_not_mem hbindFor
              intro hm
              obtain ⟨B, hB, hBid⟩ := List.mem_map.mp hm
              exact InstSig.freshAbs hinst B hB ⟨A, hA, hBid.symm⟩
            have hρ_backs_new : ∀ (k_i : Nat) (A : RegionAbs) b,
                (As.filter (!·.isStatic))[k_i]? = some A → backHVs[k_i]? = some b →
                ρ_backs.getBack A.absId = some b :=
              fun _ _ _ hA hb => getBack_bindCallBacks_of_nodup hbind hnd_As_filt hA hb
            have hρ_backs_static : ∀ A ∈ As, A.isStatic = Bool.true →
                (ρ_backs.getBack A.absId).isSome = Bool.true :=
              fun A hA hs => getBack_bindCallBacksFor_static_isSome hbindFor hnd_As hA hs
            have hws2_flat : wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true := hws2
            have hflat_inst := @Hflat_post γt st E env bMap qTargets L_ext S_ext S_sym_ext L S S_sym uMap ctx
              fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut f_pool'' ls_pool (argVals.flatMap valAllSymBs)
              Ω₀ Ω_n Ω_abs Ω' ρ_anon ρ_backs fd args argVals arg_llbcs As v_out v_p dest h u
              v_ret_llbc vs_ret hv_ret dv_p backHVs shrRets inShrs symShrs allShrs R k Φ_fail Ψ
              hCtx_flat hctx₀ henv hstep_n hL_ext_dom hpin₀ hwf₀.wf hwf₀.uniqueLoanShr hwf₀.loanShrClean
              hwf₀.envBorrowsHaveLoan hwf₀.sharedLoansBorrowsHaveLoan hwf₀.projWF hwf₀.waitsOnWF hwf₀.pendingProjWF
              hwf₀.pendingProjSlotWF hwf₀.absNoNestedRef hwf₀.staticRegionsWF
              habs_n hndR hret_regs hne_ni hws2_flat hnn_p hnn_ret hpure_flat hargs hinst habs
              hres hlook hoverwrite hupd hfresh hsize_p hsize_v
              ⟨hvret_llbc, hvret_nool, hvret_sz, hvs_len⟩ htm_ret hshr_ret (by simpa [hms] using hback_len)
              hρ_backs_prog hρ_backs_sym hρ_backs_anon hρ_backs_old (by simpa [hms] using hρ_backs_new)
              hρ_backs_static
              hρ_anon_peek (fun σ τ h_ex => by
                obtain ⟨A, hA, w, hw, hct⟩ := h_ex
                rw [habs_n] at hA
                obtain ⟨hv, hget, hty⟩ := hwf₀.symWT σ τ (.inr ⟨A, hA, w, hw, hct⟩)
                exact ⟨hv, by rw [hρ_anon_sym, hget], hty⟩)
              hlen_llbcs hperm_filt hin_inShrs hsym_ok (fun _ h => h) hin_projs_spine
              h_inShr_dom_fin
              h_proj_len h_bor_fa
              (fun r hr ps_dir ps_nest projs_in pipe_in hpj hvs hlen =>
                h_ext_pm_out.1 hne_ni r hr ps_dir ps_nest projs_in pipe_in fd.params rfl hpj hvs hlen)
              (fun r _ ps_dir ps_nest projs_in pipe_in hpj =>
                h_ext_ps_out r ps_dir ps_nest projs_in pipe_in fd.params rfl hpj)
            dsimp only at hflat_inst
            simp only [hms, ↓reduceIte] at hflat_inst
            iapply hflat_inst $$ Hinterm_fin Hown_ret Hshr_rets Hconc HΨ
          · have hms_f : fd.hasNonStaticMutSignature = Bool.false := Bool.eq_false_iff.mpr hms
            simp only [hms_f, Bool.false_eq_true, ↓reduceIte] at hback_len ⊢
            let ρ_backs := bindDefaultCallBacks As ρ_anon
            have hbm_nil : ∀ A ∈ As, A.borrowMutDataTys = [] :=
              flatCall_borrowMutTys_eq_nil_of_hasNonStaticMut_false hinst hne_ni hms_f
            have hρ_backs_prog : ∀ x, ρ_backs.getVar (.prog x) = ρ_anon.getVar (.prog x) :=
              fun x => getVar_bindDefaultCallBacks As ρ_anon (.prog x)
            have hρ_backs_sym : ∀ σ, ρ_backs.getVar (.sym σ) = ρ_anon.getVar (.sym σ) :=
              fun σ => getVar_bindDefaultCallBacks As ρ_anon (.sym σ)
            have hρ_backs_anon : ∀ u', ρ_backs.getVar (.anon u') = ρ_anon.getVar (.anon u') :=
              fun u' => getVar_bindDefaultCallBacks As ρ_anon (.anon u')
            have hρ_backs_old : ∀ A ∈ Ω_n.abs, ρ_backs.getBack A.absId = ρ_anon.getBack A.absId := by
              intro A hA
              apply getBack_bindDefaultCallBacks_of_not_mem As ρ_anon
              intro hm
              obtain ⟨B, hB, hBid⟩ := List.mem_map.mp hm
              exact InstSig.freshAbs hinst B hB ⟨A, hA, hBid.symm⟩
            have hρ_backs_new : ∀ (k_i : Nat) (A : RegionAbs) b,
                (As.filter (!·.isStatic))[k_i]? = some A →
                (fd.regions.map (fun _ => unitBackITreeNested))[k_i]? = some b →
                ρ_backs.getBack A.absId = some b := by
              intro k_i A b hA_f hb
              have hA_mem : A ∈ As := (List.mem_filter.mp (List.mem_of_getElem? hA_f)).1
              obtain ⟨j, hj, hAj⟩ := List.mem_iff_getElem.mp hA_mem
              have hgb := getBack_bindDefaultCallBacks_of_nodup As ρ_anon hnd_As
                (List.getElem?_eq_some_iff.mpr ⟨hj, hAj⟩)
              have hbm := hbm_nil A hA_mem
              have hb_eq : b = unitBackITreeNested := by
                simp only [List.getElem?_map] at hb
                cases hreg : fd.regions[k_i]? with
                | none => rw [hreg] at hb; cases hb
                | some _ => rw [hreg] at hb; cases hb; rfl
              dsimp only [ρ_backs]
              rw [hb_eq, hgb, hbm]; rfl
            have hρ_backs_static : ∀ A ∈ As, A.isStatic = Bool.true →
                (ρ_backs.getBack A.absId).isSome = Bool.true :=
              fun A hA _ => getBack_bindDefaultCallBacks_isSome As ρ_anon hnd_As hA
            have hws2_flat : wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true := hws2
            have hflat_inst := @Hflat_post γt st E env bMap qTargets L_ext S_ext S_sym_ext L S S_sym uMap ctx
              fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut f_pool'' ls_pool (argVals.flatMap valAllSymBs)
              Ω₀ Ω_n Ω_abs Ω' ρ_anon ρ_backs fd args argVals arg_llbcs As v_out v_p dest h u
              v_ret_llbc vs_ret hv_ret dv_p backHVs shrRets inShrs symShrs allShrs R k Φ_fail Ψ
              hCtx_flat hctx₀ henv hstep_n hL_ext_dom hpin₀ hwf₀.wf hwf₀.uniqueLoanShr hwf₀.loanShrClean
              hwf₀.envBorrowsHaveLoan hwf₀.sharedLoansBorrowsHaveLoan hwf₀.projWF hwf₀.waitsOnWF hwf₀.pendingProjWF
              hwf₀.pendingProjSlotWF hwf₀.absNoNestedRef hwf₀.staticRegionsWF
              habs_n hndR hret_regs hne_ni hws2_flat hnn_p hnn_ret hpure_flat hargs hinst habs
              hres hlook hoverwrite hupd hfresh hsize_p hsize_v
              ⟨hvret_llbc, hvret_nool, hvret_sz, hvs_len⟩ htm_ret hshr_ret (by simpa [hms_f] using hback_len)
              hρ_backs_prog hρ_backs_sym hρ_backs_anon hρ_backs_old (by simpa [hms_f] using hρ_backs_new)
              hρ_backs_static
              hρ_anon_peek (fun σ τ h_ex => by
                obtain ⟨A, hA, w, hw, hct⟩ := h_ex
                rw [habs_n] at hA
                obtain ⟨hv, hget, hty⟩ := hwf₀.symWT σ τ (.inr ⟨A, hA, w, hw, hct⟩)
                exact ⟨hv, by rw [hρ_anon_sym, hget], hty⟩)
              hlen_llbcs hperm_filt hin_inShrs hsym_ok (fun _ h => h) hin_projs_spine
              h_inShr_dom_fin
              h_proj_len h_bor_fa
              (fun r hr ps_dir ps_nest projs_in pipe_in hpj hvs hlen =>
                h_ext_pm_out.1 hne_ni r hr ps_dir ps_nest projs_in pipe_in fd.params rfl hpj hvs hlen)
              (fun r _ ps_dir ps_nest projs_in pipe_in hpj =>
                h_ext_ps_out r ps_dir ps_nest projs_in pipe_in fd.params rfl hpj)
            dsimp only at hflat_inst
            simp only [hms_f, Bool.false_eq_true, ↓reduceIte] at hflat_inst
            iapply hflat_inst $$ Hinterm_fin Hown_ret Hshr_rets Hconc HΨ
        · have hne_ni' : nestedInnerRegionsOf fd.regions paramTys fd.retTy ≠ [] := hne_ni
          have his_empty : (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).isEmpty = Bool.false := by
            change (nestedInnerRegionsOf fd.regions paramTys fd.retTy).isEmpty = Bool.false
            cases hni : nestedInnerRegionsOf fd.regions paramTys fd.retTy with
            | nil => exact absurd hni hne_ni'
            | cons _ _ => rfl
          have hmut : fd.hasNonStaticMutSignature = Bool.true :=
            hasNonStaticMutSignature_true_of_nestedInner_ne_nil_call rfl rfl hpShape_fd hrShape_fd hne_ni'
          have hisN2 : fd.isStage1bNested2Sig = Bool.true :=
            isStage1bNested2Sig_of_ws2_outlives_empty fd his_empty hws2 hout_fd
          have hfl_f : fd.isStage1aFlatSig = Bool.false :=
            FunDecl.isStage1aFlatSig_false_of_isStage1bNested2Sig hisN2
          irevert Hpost; dsimp only [funSpecPostNested, idx]; rw [hfl_f, hisN2]
          simp only [Bool.false_eq_true, ↓reduceIte, hmut]; iintro Hpost
          icases Hpost with ⟨%v_ret_llbc, %hv_ret, %backHVs, %shrRets, %resBor, %resLoan, %remAbs, %outerChildEdge,
            %remAbsShr, %outerChildEdgeShr,
            ⟨%hvs_len, %hvret_llbc, %hvret_nool, %hvret_sz, %htm_ret, %hback_len, %hshr_ret,
              %hresLoan_indep, %hresBor_dup, %hresLoan_dup⟩,
            Hown_ret, Hshr_rets, HΨ, Hconc⟩
          imod HΨ
          imodintro
          irevert HΨ; dsimp only [runCallOkBranch]; iintro HΨ
          obtain ⟨absIds, pipeIds, A_in, A_out, A_in_dir, A_in_nest, P_in, P_out, pipeChildTys, outerEdgeTys, noPureShr,
              staticId, _, _, hlenA, hlenP, _, _, _, _, _, _, _, _, _, _, hws2, _, _, _, hnoSt, _, _, hAs_eq⟩ :=
            InstSig.abs_nested_spec hinst hne_ni'
          have hni_fd : fd.nestedInnerRegions = nestedInnerRegionsOf fd.regions paramTys fd.retTy :=
            funDecl_nestedInnerRegions_eq fd
          have hlen_backs_filt : backHVs.length = fd.regions.length +
              (fd.regions.filter (fun r => fd.nestedInnerRegions.contains r)).length := by
            rw [hback_len, hni_fd]
            congr 2
            dsimp only [nestedInnerRegionsOf, paramTys]
            apply List.filter_congr
            intro r hr
            simp [hr]
          have hAs_filt_eq : As.filter (!·.isStatic) =
              buildNestedAbsList fd.regions fd.nestedInnerRegions absIds pipeIds
                (outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy)
                (fun _ => []) (fun r => P_in r ++ P_out r)
                (fun r => (A_in r).1 ++ (A_out r).1) (fun r => (A_in r).2 ++ (A_out r).2)
                pipeChildTys outerEdgeTys noPureShr := by
            rw [hAs_eq, List.filter_append, buildNestedAbsList_filter_not_isStatic hnoSt,
              mkStaticOutAbs_filter_not_isStatic, List.append_nil, hni_fd]
          obtain ⟨ρ_backs, hbind⟩ := bindCallBacksNestedAux_exists_of_buildNestedAbsList
            (As.filter (!·.isStatic)) hAs_filt_eq backHVs (bindStaticCallBacks As ρ_anon) hlen_backs_filt
          have his_empty_fd : fd.nestedInnerRegions.isEmpty = Bool.false := by
            rw [hni_fd]; exact his_empty
          have hbindFor : bindCallBacksFor fd As backHVs ρ_anon = some ρ_backs := by
            dsimp only [bindCallBacksFor]; rw [his_empty_fd]; exact hbind
          irevert HΨ
          rw [hbindFor]
          simp only [hmut, ↓reduceIte]
          iintro HΨ
          have hρ_backs_prog : ∀ x, ρ_backs.getVar (.prog x) = ρ_anon.getVar (.prog x) :=
            fun x => getVar_bindCallBacksFor hbindFor (.prog x)
          have hρ_backs_sym : ∀ σ, ρ_backs.getVar (.sym σ) = ρ_anon.getVar (.sym σ) :=
            fun σ => getVar_bindCallBacksFor hbindFor (.sym σ)
          have hρ_backs_anon : ∀ u', ρ_backs.getVar (.anon u') = ρ_anon.getVar (.anon u') :=
            fun u' => getVar_bindCallBacksFor hbindFor (.anon u')
          have hρ_backs_old : ∀ A ∈ Ω_n.abs, ρ_backs.getBack A.absId = ρ_anon.getBack A.absId := by
            intro A hA
            apply getBack_bindCallBacksFor_of_not_mem hbindFor
            intro hm
            obtain ⟨B, hB, hBid⟩ := List.mem_map.mp hm
            exact InstSig.freshAbs hinst B hB ⟨A, hA, hBid.symm⟩
          have hret_child : retNestedChildMatchesErase fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true := by
            have hws' := hws2
            dsimp only [wellShapedNested2Sig] at hws'
            rw [his_empty] at hws'
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hws'
            exact hws'.2
          have hpure_nested : ∀ A ∈ As, A.isStatic = Bool.false → ITree.Iris.pureShrM GF Eff = Bool.true →
              A.noPureShr = Bool.false → (!fd.emitBack && !fd.hasNonStaticMutSignature) = Bool.true :=
            fun A hA hns _ hnp => by
              have h1 := hnoPureShr A hA
              rw [hnp, hns, his_empty_fd] at h1
              simp only [Bool.false_eq_true, ↓reduceIte, hmut, Bool.true_or] at h1
          have hconc_eq : (!fd.emitBack && !true) = (!fd.emitBack && !fd.hasNonStaticMutSignature) := by rw [hmut]
          irevert Hconc; rw [hconc_eq]; iintro Hconc
          iapply (@Hnested_post γt st E env bMap qTargets L_ext S_ext S_sym_ext L S S_sym uMap ctx
            fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut f_pool'' ls_pool (argVals.flatMap valAllSymBs)
            Ω₀ Ω_n Ω_abs Ω' ρ_anon ρ_backs dest h u fd args argVals As v_out v_p arg_llbcs
            v_ret_llbc vs_ret hv_ret dv_p backHVs shrRets inShrs symShrs allShrs
            resBor resLoan remAbs outerChildEdge remAbsShr outerChildEdgeShr R k Φ_fail Ψ
            hCtx_nested hctx₀ henv hstep_n hL_ext_dom hpin₀ hwf₀.wf hwf₀.uniqueLoanShr hwf₀.loanShrClean
            hwf₀.envBorrowsHaveLoan hwf₀.sharedLoansBorrowsHaveLoan hwf₀.projWF hwf₀.waitsOnWF hwf₀.pendingProjWF
            hwf₀.pendingProjSlotWF hwf₀.absNoNestedRef hwf₀.staticRegionsWF
            (fun τ hτ => List.all_eq_true.mp (hnested_noRef hne_ni') τ hτ)
            habs_n hndR hret_regs hne_ni' hws2 hret_child hpure_nested hargs hinst hchild_call habs hres hlook hoverwrite hupd hfresh
            hsize_p hsize_v ⟨hvret_llbc, hvret_nool, hvret_sz, hvs_len⟩ htm_ret hshr_ret hresLoan_indep hresBor_dup hresLoan_dup hback_len
            hρ_backs_prog hρ_backs_sym hρ_backs_anon hρ_backs_old hbind hρ_anon_peek
            (fun σ τ h_ex => by
              obtain ⟨A, hA, w, hw, hct⟩ := h_ex
              rw [habs_n] at hA
              obtain ⟨hv, hget, hty⟩ := hwf₀.symWT σ τ (.inr ⟨A, hA, w, hw, hct⟩)
              exact ⟨hv, by rw [hρ_anon_sym, hget], hty⟩)
            hlen_llbcs hperm_filt hin_inShrs hsym_ok (fun _ h => h) hin_projs_spine
            h_inShr_dom_fin
            (fun r hr ps_dir ps_nest projs_in pipe_in hpj =>
              let hq := h_region_all r hr ps_dir ps_nest projs_in pipe_in fd.params rfl hpj
              let hni := hq.2.2.2.2.2.2 hne_ni'
              ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hni.1, hq.2.2.2.2.1, hni.2⟩)
            (fun r hr ps_dir ps_nest projs_in pipe_in hpj ctx_cur hvs hlen =>
              h_ext_pm_nest hne_ni' r hr ps_dir ps_nest projs_in pipe_in fd.params rfl hpj ctx_cur hvs hlen)
            (fun r hr ps_dir ps_nest projs_in pipe_in hpj hvs hlen =>
              h_ext_pm_out.2 hne_ni' r hr ps_dir ps_nest projs_in pipe_in fd.params rfl hpj hvs hlen)
            (fun r _ ps_dir ps_nest projs_in pipe_in hpj =>
              h_ext_ps_out r ps_dir ps_nest projs_in pipe_in fd.params rfl hpj)) $$
            Hinterm_fin Hown_ret Hshr_rets Hconc HΨ

/-- `CallNestedSoundProp` specialization over `UniversalNestedCtxWFFront`
    (definitionally equal to `StateRelCompleteNested.UniversalNestedCtxWF`). -/
theorem stmt_callSymbolic_nested_callProp_of_postHooks
    (Hflat_post : FlatCallPostHook GF Eff UniversalNestedCtxWFFront)
    (Hnested_post : NestedCallPostHook GF Eff UniversalNestedCtxWFFront)
    (prog : Prog)
    (hprog_wf : ∀ (fn : FunName) (fd : FunDecl), prog.findFun? fn = some fd →
      fd.regions.Nodup ∧
      (∀ p ∈ fd.params, ∀ ρ ∈ p.2.nonStaticRegions, ρ ∈ fd.regions) ∧
      (∀ ρ ∈ fd.retTy.nonStaticRegions, ρ ∈ fd.regions) ∧
      (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = [] →
        (fd.params.map Prod.snd).all (fun τ => !τ.hasNestedMut) = Bool.true ∧
        fd.retTy.hasNestedMut = Bool.false) ∧
      (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy ≠ [] →
        (fd.params.map Prod.snd).all Ty.noRefInRef = Bool.true)) :
    CallNestedSoundProp GF Eff UniversalNestedCtxWFFront prog :=
  stmt_callSymbolic_nested_of_postHooks
    (CtxWF := UniversalNestedCtxWFFront)
    (fun _ _ _ hctx =>
      { loanChildSlot_isChildOut := hctx.loanChildSlot_isChildOut
        hresLoan_indep := hctx.hresLoan_indep
        hresLoan_dup := hctx.hresLoan_dup
        hresBor_dup := hctx.hresBor_dup })
    (fun _ _ _ _ _ _ _ _ hctx hbor hloan hloan_dup hmono =>
      { loanChildSlot_isChildOut := fun ℓ k hk =>
          (hmono ℓ k hk).elim id (hctx.loanChildSlot_isChildOut ℓ k)
        hresLoan_indep := fun ℓ v shr hv₁ hv₂ =>
          (hloan ℓ).elim (fun h => h v shr hv₁ hv₂)
            (fun heq => by dsimp only; rw [heq]; exact hctx.hresLoan_indep ℓ v shr hv₁ hv₂)
        hresLoan_dup := fun ℓ v shr hv =>
          (hloan_dup ℓ).elim (fun h => h v shr hv)
            (fun heq => by dsimp only; rw [heq]; exact hctx.hresLoan_dup ℓ v shr hv)
        hresBor_dup := fun ℓ v shr =>
          (hbor ℓ).elim (fun h => h v shr)
            (fun heq => by dsimp only; rw [heq]; exact hctx.hresBor_dup ℓ v shr) })
    Hflat_post Hnested_post prog hprog_wf

end NestedCallFrontMain

end LeanDev.LLBCSharp.IrisWP
