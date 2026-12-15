import LeanDev.LLBCSharp.Generic.SubstTop

/-!
# Flat Generic Instantiation Allowing Nested-Inner Callees (`SubstTopNestedCall.lean`)

Companion extension to `SubstTop.lean` relaxing `symEvalStmtGen_valid`'s `.callSymbolic`
guard from `fd.nestedInnerRegions = []` to:
1. `∀ c ∈ fd.nestedInnerRegions, noNestBeforeDirList c (fd.params.map Prod.snd) = true`, and
2. `fd.callExpectedChildTys = List.replicate newAbs_c.length []`.

This allows flat Stage 1a generic functions such as `swap_via_guards` to call Stage 1b
nested-inner externs such as `guard_deref_mut<'1, '0, T>` while reusing `synthGenFnSemFlat`,
`FunDeclFlatSubstWF`, and `GenDerivFlatExitValid` directly from `SubstTop.lean`.
-/

namespace LeanDev.LLBCSharp.Generic

open LeanDev.ITree
open SubstGInstSigMain SubstInstSig

/-! ## Section 1: Generalized `.callSymbolic` Lowering -/

theorem symEvalStmtGen_callSymbolic_lower_gen {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (htp_nodup : (tps.map TyParamDecl.id).Nodup)
    (hflat_tvar : ∀ tp ∈ tps, SubstInstSig.flatTvarShapeOk false (LLBCSharp.toSymbolicTy (θ tp.id)) = true)
    (htvar_ns : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).noNestedMutInSum = true)
    {Ω₀ Ω_n Ω_abs Ω' : GState} {dest : GPlace} {fnName : LLBC.FunName}
    {args : List GOperand} {onUnwind : GStmt} {sig : GFunSig} {tyInst : TyVar → GTy}
    {regMap : LLBC.RegionVar → LLBC.RegionVar}
    {argVals : List GVal} {newAbs : List GRegionAbs} {v_out v_p : GVal} {u : LLBCSharp.Unnamed}
    {fd : LLBCSharp.FunDecl}
    (her : ErasedAbsEmptyVals tps θ Ω₀)
    (hfd : prog.findFun? fnName = some fd)
    (hfd_regs : fd.regions = (sig.regions.map regMap ++ implicitRegsGen tps).flatMap (mapRegion tps θ))
    (hfd_params : fd.params.map Prod.snd =
      (sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ))
    (hfd_retTy : fd.retTy = substGTySym θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)))
    (hfd_outlives : fd.outlives = [])
    (hfd_pure : fd.isPureShrCallee = (sig.pureShrOk && !sig.emitBack))
    (hfd_nested_pure : fd.nestedInnerRegions ≠ [] → fd.isPureShrCallee = false)
    (hargs : EvalArgsGen tps Ω₀ args argVals Ω_n)
    (htys_args : (substGState tps θ Ω₀).envTypesPreserved (substGState tps θ Ω_n) = Bool.true)
    (hinst : GInstSig tps sig tyInst regMap Ω_n argVals v_out newAbs Ω_abs)
    (hupd : UpdatePlaceGen Ω_abs dest v_out v_p Ω')
    (hfresh : Ω'.lookupIdent? (.unnamed u) = none)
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
    (htvar_er : ∀ tp ∈ tps, tp.noBorrows = false → ∀ r_tp ∈ tp.implicitRegion,
      ((mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).nestedMutInnerDataTysGen tps r_tp).isEmpty = false →
      ∀ c ∈ (substGTySym θ (.tvar tp.id)).allRegions,
        LLBCSharp.giveBackDataTy? [c] (substGTySym θ (.tvar tp.id)) =
          some (LLBCSharp.eraseTyData (substGTySym θ (.tvar tp.id))))
    (habs_sc : ∀ A ∈ Ω_n.abs, ∀ σ τ R, GAbsProj.projLoans σ τ R ∈ A.projs →
      τ.nestedMutShapeOkGen tps = true ∧
      (∀ ρ ∈ τ.allExplicitRegions, SubstInstSig.ExplicitRegScoped tps θ ρ) ∧
      (∀ r, τ.containsRegion tps r = true → SubstGInstSig.ScopedReg tps θ r) ∧
      (∀ r ∈ R, SubstGInstSig.ScopedReg tps θ r) ∧ (∀ r ∈ R, τ.containsRegion tps r = true))
    (hfreshEdges : ∀ A ∈ Ω_n.abs, ∀ id ∈ A.waitsOn ++ A.edgeOutIds, ¬ Ω_n.FreshAbsId id)
    (hnbd_fd : ∀ c ∈ LLBCSharp.nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy,
      SubstInstSig.noNestBeforeDirList c (fd.params.map Prod.snd) = true)
    (hchild_eq : fd.callExpectedChildTys =
      List.replicate ((newAbs.filterMap (substGRegionAbs? tps θ
        ((newAbs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId))).filter (!·.isStatic)).length [])
    (k : LLBCSharp.ContITree E R) :
    let keepIds := (newAbs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    let newAbs_c := newAbs.filterMap (substGRegionAbs? tps θ keepIds)
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGState tps θ Ω₀)
      (substGStmtSym θ (.call dest fnName args onUnwind))
      [(.unit, substGState tps θ (Ω'.setIdent (.unnamed u) v_p))] [k]
      (LLBCSharp.applyCallSymbolicITree fnEnv (substGState tps θ Ω₀) (substGPlaceSym θ dest)
        fnName (args.map (substGOperandSym θ)) fd newAbs_c (substGVal θ v_out) (substGVal θ v_p) u k) ∧
    ErasedAbsEmptyVals tps θ (Ω'.setIdent (.unnamed u) v_p) := by
  have her_n := evalArgsGen_erasedAbsEmptyVals tps θ her hargs
  have hargs_c := evalArgsGen_substWith false (fun _ => 0) hval her hargs
  have hnbd : ∀ c ∈ LLBCSharp.nestedInnerRegionsOf
      ((sig.regions.map regMap ++ implicitRegsGen tps).flatMap (mapRegion tps θ))
      ((sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ))
      (substGTySym θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy))),
      SubstInstSig.noNestBeforeDirList c
        ((sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ)) = true := by
    intro c hc
    rw [← hfd_regs, ← hfd_params, ← hfd_retTy] at hc
    rw [← hfd_params]
    exact hnbd_fd c hc
  obtain ⟨hinst_c, habs_eq, hmeta⟩ := gInstSig_subst hval himp himp_none himp_uniq htp_uniq
    htp_nodup hflat_tvar htvar_ns hinst her_n hreg_disj hp_nv hp_nt hp_sh hp_exp hp_regs
    hr_sh hr_exp hr_regs htvar_er habs_sc hfreshEdges hnbd
  have her_abs : ErasedAbsEmptyVals tps θ Ω_abs :=
    gInstSig_erasedAbsEmptyVals hval himp himp_none himp_uniq htp_uniq hflat_tvar hinst her_n
      hreg_disj hp_exp hr_sh hr_exp hr_regs
  have her_post : ErasedAbsEmptyVals tps θ (Ω'.setIdent (.unnamed u) v_p) :=
    erasedAbsEmptyVals_setIdent tps θ (erasedAbsEmptyVals_updatePlaceGen tps θ her_abs hupd)
      (.unnamed u) v_p
  obtain ⟨hc, hres_c, hlook_c, hover_c, hupd_c, hsize_p, hsize_v, hty_p_eq, hty_out_eq⟩ :=
    updatePlaceGen_substWith false (fun _ => 0) tps θ her_abs hupd
  have hfresh_c : (substGState tps θ Ω') (.unnamed u) = none := by
    simp [substGState_lookupIdent?, hfresh]
  have hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true := by
    cases hinst; assumption
  have hret_regs_c : ∀ ρ ∈ fd.retTy.nonStaticRegions, ρ ∈ fd.regions := by
    intro ρ hρ
    dsimp only [LLBCSharp.Ty.nonStaticRegions] at hρ
    obtain ⟨hρ_all, hρ_ne⟩ := List.mem_filter.mp hρ
    rw [bne_iff_ne] at hρ_ne
    rw [hfd_retTy] at hρ_all
    rw [substGTySym_allRegions_eq_flatMap hval himp himp_uniq _ hr_sh (fun r hr => (hr_exp r hr).1),
      List.mem_flatMap] at hρ_all
    rcases hρ_all with ⟨r, hr_mem, hρ_map⟩
    have hr_cont := (containsRegion_gen_iff_mem_allRegionsGen himp_none r _).mpr hr_mem
    rcases hr_regs r hr_cont with rfl | hr_in
    · rw [SubstInitFinal.mapRegion_static θ hnoImpStatic, List.mem_singleton] at hρ_map
      exact absurd hρ_map hρ_ne
    · rw [hfd_regs, List.mem_flatMap]
      exact ⟨r, hr_in, hρ_map⟩
  have hty_out : LLBCSharp.EqUpToRegions
      (LLBCSharp.stateValTy (substGState tps θ Ω_abs) (substGVal θ v_out))
      (substGPlaceSym θ dest).ty := by
    rw [LLBCSharp.eqUpToRegions_stateValTy_iff]
    exact hty_out_eq
  have hty_p : ∀ _ : (substGVal θ v_p).isBot = Bool.false ∨ ∀ id, hc ≠ .id id,
      LLBCSharp.eraseTyData (LLBCSharp.stateValTy (substGState tps θ Ω_abs) (substGVal θ v_p)) =
        LLBCSharp.eraseTyData (substGPlaceSym θ dest).ty := by
    intro _
    rw [LLBCSharp.stateValTy_eq, LLBCSharp.eraseTyData_eraseRegions]
    exact LLBCSharp.eraseTyData_eq_of_eqUpToRegions hty_p_eq
  have hty_bor : ∀ _ : hc.insideBorrowedValue = Bool.true,
      LLBCSharp.EqUpToRegions (substGVal θ v_out).ty (substGVal θ v_p).ty := fun _ =>
    LLBCSharp.EqUpToRegions.trans hty_out_eq hty_p_eq.symm
  have hchild_call :
      ((newAbs.filterMap (substGRegionAbs? tps θ
        ((newAbs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId))).filter (!·.isStatic)).map
        LLBCSharp.RegionAbs.childOutTys = fd.callExpectedChildTys := by
    rw [hchild_eq, List.map_eq_replicate_iff]
    intro A hA
    exact (hmeta A (List.mem_filter.mp hA).1).2
  have hnoPureShr_call : ∀ A ∈ newAbs.filterMap (substGRegionAbs? tps θ
      ((newAbs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId)),
      A.noPureShr =
        (if A.isStatic then Bool.false
         else if fd.nestedInnerRegions.isEmpty then !fd.isPureShrCallee
         else (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)) := by
    intro A hA
    have ha : A.noPureShr = (if A.isStatic then Bool.false else !fd.isPureShrCallee) := by
      rw [hfd_pure]
      exact (hmeta A hA).1
    rw [ha]
    cases A.isStatic
    · by_cases hne : fd.nestedInnerRegions = []
      · simp [hne]
      · have hp := hfd_nested_pure hne
        rw [hp]
        simp [hne]
    · rfl
  rw [← hfd_params, ← hfd_regs, ← hfd_retTy] at hinst_c
  have hargs_c' : LLBCSharp.EvalArgs .llbcSharp (substGState tps θ Ω₀)
      (args.map (substGOperandSym θ)) (argVals.map (substGVal θ)) (substGState tps θ Ω_n) :=
    hargs_c
  have hres_c' : LLBCSharp.ResolvePlace (substGState tps θ Ω_abs) .mut (substGPlaceSym θ dest) hc :=
    hres_c
  have hlook_c' : (substGState tps θ Ω_abs).lookup hc = some (substGVal θ v_p) := hlook_c
  have hover_c' : (substGVal θ v_p).canOverwriteInAssign = true := hover_c
  have hupd_c' : (substGState tps θ Ω_abs).update hc (substGVal θ v_out) =
      some (substGState tps θ Ω') := hupd_c
  have hcall_eq : substGStmtSym θ (.call dest fnName args onUnwind) =
      LLBCSharp.Stmt.call (substGPlaceSym θ dest) fnName (args.map (substGOperandSym θ))
        (substGStmtSym θ onUnwind) := by
    simp [substGStmtSym, substGStmt, LLBCSharp.toSymbolicStmt, Function.comp_def]
  refine ⟨?_, her_post⟩
  rw [hcall_eq, substGState_setIdent]
  exact LLBCSharp.SymEvalStmtITree.callSymbolic (fnEnv := fnEnv) (k := k)
    hfd hargs_c' hinst_c habs_eq
    hres_c' hlook_c' hover_c' hupd_c' hfresh_c hsize_p hsize_v htys_args
    hret_regs_c hty_out hty_p hty_bor hchild_call hnoPureShr_call hfd_outlives

theorem symEvalStmtGen_callSymbolicWithPanic_lower_gen {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (htp_nodup : (tps.map TyParamDecl.id).Nodup)
    (hflat_tvar : ∀ tp ∈ tps, SubstInstSig.flatTvarShapeOk false (LLBCSharp.toSymbolicTy (θ tp.id)) = true)
    (htvar_ns : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).noNestedMutInSum = true)
    {Ω₀ Ω_n Ω_abs Ω_panic_abs Ω' : GState} {dest : GPlace} {fnName : LLBC.FunName}
    {args : List GOperand} {onUnwind : GStmt} {sig : GFunSig} {tyInst : TyVar → GTy}
    {regMap : LLBC.RegionVar → LLBC.RegionVar}
    {argVals : List GVal} {newAbs newAbs_panic : List GRegionAbs} {v_out v_p : GVal}
    {u : LLBCSharp.Unnamed} {fd : LLBCSharp.FunDecl}
    {S_unw_c : List (LLBCSharp.Outcome × LLBCSharp.State)}
    {K_unw : List (LLBCSharp.ContITree E R)} {k_ok k_unw : LLBCSharp.ContITree E R}
    (her : ErasedAbsEmptyVals tps θ Ω₀)
    (hfd : prog.findFun? fnName = some fd)
    (hfd_regs : fd.regions = (sig.regions.map regMap ++ implicitRegsGen tps).flatMap (mapRegion tps θ))
    (hfd_params : fd.params.map Prod.snd =
      (sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ))
    (hfd_retTy : fd.retTy = substGTySym θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)))
    (hfd_outlives : fd.outlives = [])
    (hfd_pure : fd.isPureShrCallee = (sig.pureShrOk && !sig.emitBack))
    (hfd_nested_pure : fd.nestedInnerRegions ≠ [] → fd.isPureShrCallee = false)
    (hargs : EvalArgsGen tps Ω₀ args argVals Ω_n)
    (htys_args : (substGState tps θ Ω₀).envTypesPreserved (substGState tps θ Ω_n) = Bool.true)
    (hinst : GInstSig tps sig tyInst regMap Ω_n argVals v_out newAbs Ω_abs)
    (hupd : UpdatePlaceGen Ω_abs dest v_out v_p Ω')
    (hfresh : Ω'.lookupIdent? (.unnamed u) = none)
    (hinst_panic : GInstSigPanic tps sig tyInst regMap Ω_n argVals newAbs_panic Ω_panic_abs)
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
    (hr_proj_fd : LLBCSharp.nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy ≠ [] →
      isProjOutputShapeGen tps (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)) = true)
    (htvar_er : ∀ tp ∈ tps, tp.noBorrows = false → ∀ r_tp ∈ tp.implicitRegion,
      ((mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).nestedMutInnerDataTysGen tps r_tp).isEmpty = false →
      ∀ c ∈ (substGTySym θ (.tvar tp.id)).allRegions,
        LLBCSharp.giveBackDataTy? [c] (substGTySym θ (.tvar tp.id)) =
          some (LLBCSharp.eraseTyData (substGTySym θ (.tvar tp.id))))
    (habs_sc : ∀ A ∈ Ω_n.abs, ∀ σ τ R, GAbsProj.projLoans σ τ R ∈ A.projs →
      τ.nestedMutShapeOkGen tps = true ∧
      (∀ ρ ∈ τ.allExplicitRegions, SubstInstSig.ExplicitRegScoped tps θ ρ) ∧
      (∀ r, τ.containsRegion tps r = true → SubstGInstSig.ScopedReg tps θ r) ∧
      (∀ r ∈ R, SubstGInstSig.ScopedReg tps θ r) ∧ (∀ r ∈ R, τ.containsRegion tps r = true))
    (hfreshEdges : ∀ A ∈ Ω_n.abs, ∀ id ∈ A.waitsOn ++ A.edgeOutIds, ¬ Ω_n.FreshAbsId id)
    (hnbd_fd : ∀ c ∈ LLBCSharp.nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy,
      SubstInstSig.noNestBeforeDirList c (fd.params.map Prod.snd) = true)
    (hchild_eq : fd.callExpectedChildTys =
      List.replicate ((newAbs.filterMap (substGRegionAbs? tps θ
        ((newAbs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId))).filter (!·.isStatic)).length [])
    (hchild_panic_eq : fd.callExpectedChildTysPanic =
      List.replicate (newAbs_panic.filterMap (substGRegionAbs? tps θ
        ((newAbs_panic.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId))).length [])
    (hunw_c : LLBCSharp.SymEvalStmtITree prog fnEnv (substGState tps θ Ω_panic_abs)
      (substGStmtSym θ onUnwind) S_unw_c K_unw k_unw) :
    let keepIds := (newAbs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    let newAbs_c := newAbs.filterMap (substGRegionAbs? tps θ keepIds)
    let keepIds_p := (newAbs_panic.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    let newAbs_p_c := newAbs_panic.filterMap (substGRegionAbs? tps θ keepIds_p)
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGState tps θ Ω₀)
      (substGStmtSym θ (.call dest fnName args onUnwind))
      ((.unit, substGState tps θ (Ω'.setIdent (.unnamed u) v_p)) :: S_unw_c) (k_ok :: K_unw)
      (LLBCSharp.applyCallSymbolicWithPanicITree fnEnv (substGState tps θ Ω₀) (substGPlaceSym θ dest)
        fnName (args.map (substGOperandSym θ)) fd newAbs_c newAbs_p_c
        (substGVal θ v_out) (substGVal θ v_p) u k_ok k_unw) := by
  have her_n := evalArgsGen_erasedAbsEmptyVals tps θ her hargs
  have hargs_c := evalArgsGen_substWith false (fun _ => 0) hval her hargs
  have hnbd : ∀ c ∈ LLBCSharp.nestedInnerRegionsOf
      ((sig.regions.map regMap ++ implicitRegsGen tps).flatMap (mapRegion tps θ))
      ((sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ))
      (substGTySym θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy))),
      SubstInstSig.noNestBeforeDirList c
        ((sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ)) = true := by
    intro c hc
    rw [← hfd_regs, ← hfd_params, ← hfd_retTy] at hc
    rw [← hfd_params]
    exact hnbd_fd c hc
  have hr_proj :
      LLBCSharp.nestedInnerRegionsOf
        ((sig.regions.map regMap ++ implicitRegsGen tps).flatMap (mapRegion tps θ))
        ((sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ))
        (substGTySym θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy))) ≠ [] →
      isProjOutputShapeGen tps (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)) = true := by
    intro hne
    rw [← hfd_regs, ← hfd_params, ← hfd_retTy] at hne
    exact hr_proj_fd hne
  obtain ⟨hinst_c, habs_eq, hmeta⟩ := gInstSig_subst hval himp himp_none himp_uniq htp_uniq
    htp_nodup hflat_tvar htvar_ns hinst her_n hreg_disj hp_nv hp_nt hp_sh hp_exp hp_regs
    hr_sh hr_exp hr_regs htvar_er habs_sc hfreshEdges hnbd
  obtain ⟨hinst_p_c, habs_p_eq, hmeta_p⟩ := SubstPanicCore.substGInstSigPanic hval himp himp_none himp_uniq htp_uniq
    htp_nodup hflat_tvar htvar_ns hinst_panic her_n hreg_disj hp_nv hp_nt hp_sh hp_exp hp_regs
    hr_sh hr_exp hr_regs hr_proj htvar_er habs_sc hfreshEdges hnbd
  have her_abs : ErasedAbsEmptyVals tps θ Ω_abs :=
    gInstSig_erasedAbsEmptyVals hval himp himp_none himp_uniq htp_uniq hflat_tvar hinst her_n
      hreg_disj hp_exp hr_sh hr_exp hr_regs
  obtain ⟨hc, hres_c, hlook_c, hover_c, hupd_c, hsize_p, hsize_v, hty_p_eq, hty_out_eq⟩ :=
    updatePlaceGen_substWith false (fun _ => 0) tps θ her_abs hupd
  have hfresh_c : (substGState tps θ Ω') (.unnamed u) = none := by
    simp [substGState_lookupIdent?, hfresh]
  have hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true := by
    cases hinst; assumption
  have hret_regs_c : ∀ ρ ∈ fd.retTy.nonStaticRegions, ρ ∈ fd.regions := by
    intro ρ hρ
    dsimp only [LLBCSharp.Ty.nonStaticRegions] at hρ
    obtain ⟨hρ_all, hρ_ne⟩ := List.mem_filter.mp hρ
    rw [bne_iff_ne] at hρ_ne
    rw [hfd_retTy] at hρ_all
    rw [substGTySym_allRegions_eq_flatMap hval himp himp_uniq _ hr_sh (fun r hr => (hr_exp r hr).1),
      List.mem_flatMap] at hρ_all
    rcases hρ_all with ⟨r, hr_mem, hρ_map⟩
    have hr_cont := (containsRegion_gen_iff_mem_allRegionsGen himp_none r _).mpr hr_mem
    rcases hr_regs r hr_cont with rfl | hr_in
    · rw [SubstInitFinal.mapRegion_static θ hnoImpStatic, List.mem_singleton] at hρ_map
      exact absurd hρ_map hρ_ne
    · rw [hfd_regs, List.mem_flatMap]
      exact ⟨r, hr_in, hρ_map⟩
  have hty_out : LLBCSharp.EqUpToRegions
      (LLBCSharp.stateValTy (substGState tps θ Ω_abs) (substGVal θ v_out))
      (substGPlaceSym θ dest).ty := by
    rw [LLBCSharp.eqUpToRegions_stateValTy_iff]
    exact hty_out_eq
  have hty_p : ∀ _ : (substGVal θ v_p).isBot = Bool.false ∨ ∀ id, hc ≠ .id id,
      LLBCSharp.eraseTyData (LLBCSharp.stateValTy (substGState tps θ Ω_abs) (substGVal θ v_p)) =
        LLBCSharp.eraseTyData (substGPlaceSym θ dest).ty := by
    intro _
    rw [LLBCSharp.stateValTy_eq, LLBCSharp.eraseTyData_eraseRegions]
    exact LLBCSharp.eraseTyData_eq_of_eqUpToRegions hty_p_eq
  have hty_bor : ∀ _ : hc.insideBorrowedValue = Bool.true,
      LLBCSharp.EqUpToRegions (substGVal θ v_out).ty (substGVal θ v_p).ty := fun _ =>
    LLBCSharp.EqUpToRegions.trans hty_out_eq hty_p_eq.symm
  have hchild_call :
      ((newAbs.filterMap (substGRegionAbs? tps θ
        ((newAbs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId))).filter (!·.isStatic)).map
        LLBCSharp.RegionAbs.childOutTys = fd.callExpectedChildTys := by
    rw [hchild_eq, List.map_eq_replicate_iff]
    intro A hA
    exact (hmeta A (List.mem_filter.mp hA).1).2
  have hnoPureShr_call : ∀ A ∈ newAbs.filterMap (substGRegionAbs? tps θ
      ((newAbs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId)),
      A.noPureShr =
        (if A.isStatic then Bool.false
         else if fd.nestedInnerRegions.isEmpty then !fd.isPureShrCallee
         else (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)) := by
    intro A hA
    have ha : A.noPureShr = (if A.isStatic then Bool.false else !fd.isPureShrCallee) := by
      rw [hfd_pure]
      exact (hmeta A hA).1
    rw [ha]
    cases A.isStatic
    · by_cases hne : fd.nestedInnerRegions = []
      · simp [hne]
      · have hp := hfd_nested_pure hne
        rw [hp]
        simp [hne]
    · rfl
  have hchild_panic :
      (newAbs_panic.filterMap (substGRegionAbs? tps θ
        ((newAbs_panic.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId))).map
        LLBCSharp.RegionAbs.childOutTys = fd.callExpectedChildTysPanic := by
    rw [hchild_panic_eq, List.map_eq_replicate_iff]
    intro A hA
    exact (hmeta_p A hA).2.1
  have hnoPureShr_panic : ∀ A ∈ newAbs_panic.filterMap (substGRegionAbs? tps θ
      ((newAbs_panic.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId)),
      A.noPureShr = (if fd.nestedInnerRegions.isEmpty then !fd.isPureShrCallee
        else (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)) := by
    intro A hA
    have ha : A.noPureShr = !fd.isPureShrCallee := by
      rw [hfd_pure]
      exact (hmeta_p A hA).1
    rw [ha]
    by_cases hne : fd.nestedInnerRegions = []
    · simp [hne]
    · have hp := hfd_nested_pure hne
      rw [hp]
      simp [hne]
  rw [← hfd_params, ← hfd_regs, ← hfd_retTy] at hinst_c hinst_p_c
  rw [habs_p_eq] at hunw_c
  have hcall_eq : substGStmtSym θ (.call dest fnName args onUnwind) =
      LLBCSharp.Stmt.call (substGPlaceSym θ dest) fnName (args.map (substGOperandSym θ))
        (substGStmtSym θ onUnwind) := by
    simp [substGStmtSym, substGStmt, LLBCSharp.toSymbolicStmt, Function.comp_def]
  rw [hcall_eq, substGState_setIdent]
  exact LLBCSharp.SymEvalStmtITree.callSymbolicWithPanic (fnEnv := fnEnv) (k_ok := k_ok) (k_unw := k_unw)
    hfd hargs_c hinst_c habs_eq
    hres_c hlook_c hover_c hupd_c hfresh_c hsize_p hsize_v htys_args
    hret_regs_c hty_out hty_p hty_bor hchild_call hnoPureShr_call hfd_outlives
    hinst_p_c hchild_panic hnoPureShr_panic hunw_c

/-! ## Section 2: Generalized Mutual Lowering Validity & Soundness -/

private theorem list_eq_singleton_headD_nc {α : Type _} :
    ∀ (l : List α) (d : α), l.length = 1 → [l.headD d] = l
  | [_], _, _ => rfl

private theorem implicitRegion_eq_of_id_nodup_nc {tps : List TyParamDecl}
    (hnd : (tps.map TyParamDecl.id).Nodup) :
    ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion := by
  induction tps with
  | nil => intro _ h₁; cases h₁
  | cons tp rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    intro tp₁ h₁ tp₂ h₂ hid
    simp only [List.mem_cons] at h₁ h₂
    rcases h₁ with rfl | h₁ <;> rcases h₂ with rfl | h₂
    · rfl
    · exact absurd ⟨tp₂, h₂, hid.symm⟩ hnd.1
    · exact absurd ⟨tp₁, h₁, hid⟩ hnd.1
    · exact ih hnd.2 tp₁ h₁ tp₂ h₂ hid

mutual

def symEvalStmtGen_valid_nc {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnRegs : List LLBC.RegionVar) (θ : TySubst) :
    ∀ {Ω : GState} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)},
      SymEvalStmtGen tps gprog gexterns Ω s S → Prop
  | _, _, _, .reorg hreorg heval =>
    hreorg.noSplitPending ∧ hreorg.shrReleasesOk tps θ ∧
    symEvalStmtGen_valid_nc reorgHint relHint prog fnRegs θ heval
  | _, _, _, .skip _ => True
  | _, _, _, .seq heval₀ hcont =>
    symEvalStmtGen_valid_nc reorgHint relHint prog fnRegs θ heval₀ ∧
    symEvalContGen_valid_nc reorgHint relHint prog fnRegs θ hcont
  | _, _, _, .ifTrue hcond heval =>
    hcond.MoveTyEq ∧ symEvalStmtGen_valid_nc reorgHint relHint prog fnRegs θ heval
  | _, _, _, .ifFalse hcond heval =>
    hcond.MoveTyEq ∧ symEvalStmtGen_valid_nc reorgHint relHint prog fnRegs θ heval
  | _, _, _, .ifSymbolic (Ω' := Ω') (σ := σ) hcond _ heval₀ heval₁ =>
    hcond.MoveTyEq ∧ Ω'.noSymB σ ∧
    Ω'.symSizeMatchesAt θ σ (.lit (.bool true)) ∧
    Ω'.symSizeMatchesAt θ σ (.lit (.bool false)) ∧
    symEvalStmtGen_valid_nc reorgHint relHint prog fnRegs θ heval₀ ∧
    symEvalStmtGen_valid_nc reorgHint relHint prog fnRegs θ heval₁
  | _, _, _, .matchSumLeft _ _ heval =>
    symEvalStmtGen_valid_nc reorgHint relHint prog fnRegs θ heval
  | _, _, _, .matchSumRight _ _ heval =>
    symEvalStmtGen_valid_nc reorgHint relHint prog fnRegs θ heval
  | _, _, _, .output _ _ => True
  | _, _, _, .assign hrv _ _ => hrv.MoveTyEq
  | _, _, _, .ret _ | _, _, _, .panic _ | _, _, _, .abort _ | _, _, _, .brk _ _ | _, _, _, .cont _ _ => True
  | _, _, _, .callSymbolic (Ω_n := Ω_n) (fnName := fnName) (sig := sig) (tyInst := tyInst)
      (regMap := regMap) (argVals := argVals) (newAbs := newAbs) (hargs := hargs) .. =>
    hargs.MoveTyEq ∧
    (∀ tp ∈ tps, tp.noBorrows = false →
      SubstInstSig.flatTvarShapeOk false (LLBCSharp.toSymbolicTy (θ tp.id)) = true) ∧
    (∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).noNestedMutInSum = true) ∧
    ∃ fd, prog.findFun? fnName = some fd ∧
      fd.regions = (sig.regions.map regMap ++ implicitRegsGen tps).flatMap (mapRegion tps θ) ∧
      fd.params.map Prod.snd =
        (sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ) ∧
      fd.retTy = substGTySym θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)) ∧
      fd.outlives = [] ∧
      fd.isPureShrCallee = (sig.pureShrOk && !sig.emitBack) ∧
      (fd.nestedInnerRegions ≠ [] → fd.isPureShrCallee = false) ∧
      (∀ r ∈ sig.regions.map regMap, SubstInstSig.ExplicitRegScoped tps θ r) ∧
      (∀ v ∈ argVals, v.noRawPtrRegionsOf tps = true) ∧
      (∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
        τ.noRawPtrRegionsOf tps = true) ∧
      (∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
        τ.nestedMutShapeOkGen tps = true) ∧
      (∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
        ∀ ρ ∈ τ.allExplicitRegions, SubstInstSig.ExplicitRegScoped tps θ ρ) ∧
      (∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
        ∀ r, τ.containsRegion tps r = true →
          r = LLBCSharp.staticRegion ∨ r ∈ sig.regions.map regMap ++ implicitRegsGen tps) ∧
      (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).nestedMutShapeOkGen tps = true ∧
      (∀ ρ ∈ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).allExplicitRegions,
        SubstInstSig.ExplicitRegScoped tps θ ρ) ∧
      (∀ r, (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).containsRegion tps r = true →
        r = LLBCSharp.staticRegion ∨ r ∈ sig.regions.map regMap ++ implicitRegsGen tps) ∧
      (∀ tp ∈ tps, tp.noBorrows = false → ∀ r_tp ∈ tp.implicitRegion,
        ((mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).nestedMutInnerDataTysGen tps r_tp).isEmpty = false →
        ∀ c ∈ (substGTySym θ (.tvar tp.id)).allRegions,
          LLBCSharp.giveBackDataTy? [c] (substGTySym θ (.tvar tp.id)) =
            some (LLBCSharp.eraseTyData (substGTySym θ (.tvar tp.id)))) ∧
      (∀ A ∈ Ω_n.abs, ∀ σ τ R, GAbsProj.projLoans σ τ R ∈ A.projs →
        τ.nestedMutShapeOkGen tps = true ∧
        (∀ ρ ∈ τ.allExplicitRegions, SubstInstSig.ExplicitRegScoped tps θ ρ) ∧
        (∀ r, τ.containsRegion tps r = true → SubstGInstSig.ScopedReg tps θ r) ∧
        (∀ r ∈ R, SubstGInstSig.ScopedReg tps θ r) ∧ (∀ r ∈ R, τ.containsRegion tps r = true)) ∧
      (∀ A ∈ Ω_n.abs, ∀ id ∈ A.waitsOn ++ A.edgeOutIds, ¬ Ω_n.FreshAbsId id) ∧
      (∀ c ∈ LLBCSharp.nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy,
        SubstInstSig.noNestBeforeDirList c (fd.params.map Prod.snd) = true) ∧
      fd.callExpectedChildTys = List.replicate ((newAbs.filterMap (substGRegionAbs? tps θ
        ((newAbs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId))).filter (!·.isStatic)).length []
  | _, _, _, .callSymbolicWithPanic (Ω_n := Ω_n) (fnName := fnName) (sig := sig) (tyInst := tyInst)
      (regMap := regMap) (argVals := argVals) (newAbs := newAbs) (newAbs_panic := newAbs_panic)
      (hargs := hargs) (hunw := hunw) .. =>
    (hargs.MoveTyEq ∧
     (∀ tp ∈ tps, tp.noBorrows = false →
       SubstInstSig.flatTvarShapeOk false (LLBCSharp.toSymbolicTy (θ tp.id)) = true) ∧
     (∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).noNestedMutInSum = true) ∧
     ∃ fd, prog.findFun? fnName = some fd ∧
       fd.regions = (sig.regions.map regMap ++ implicitRegsGen tps).flatMap (mapRegion tps θ) ∧
       fd.params.map Prod.snd =
         (sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ) ∧
       fd.retTy = substGTySym θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)) ∧
       fd.outlives = [] ∧
       fd.isPureShrCallee = (sig.pureShrOk && !sig.emitBack) ∧
       (fd.nestedInnerRegions ≠ [] → fd.isPureShrCallee = false) ∧
       (∀ r ∈ sig.regions.map regMap, SubstInstSig.ExplicitRegScoped tps θ r) ∧
       (∀ v ∈ argVals, v.noRawPtrRegionsOf tps = true) ∧
       (∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
         τ.noRawPtrRegionsOf tps = true) ∧
       (∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
         τ.nestedMutShapeOkGen tps = true) ∧
       (∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
         ∀ ρ ∈ τ.allExplicitRegions, SubstInstSig.ExplicitRegScoped tps θ ρ) ∧
       (∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
         ∀ r, τ.containsRegion tps r = true →
           r = LLBCSharp.staticRegion ∨ r ∈ sig.regions.map regMap ++ implicitRegsGen tps) ∧
       (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).nestedMutShapeOkGen tps = true ∧
       (∀ ρ ∈ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).allExplicitRegions,
         SubstInstSig.ExplicitRegScoped tps θ ρ) ∧
       (∀ r, (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).containsRegion tps r = true →
         r = LLBCSharp.staticRegion ∨ r ∈ sig.regions.map regMap ++ implicitRegsGen tps) ∧
       (LLBCSharp.nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy ≠ [] →
         isProjOutputShapeGen tps (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)) = true) ∧
       (∀ tp ∈ tps, tp.noBorrows = false → ∀ r_tp ∈ tp.implicitRegion,
         ((mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).nestedMutInnerDataTysGen tps r_tp).isEmpty = false →
         ∀ c ∈ (substGTySym θ (.tvar tp.id)).allRegions,
           LLBCSharp.giveBackDataTy? [c] (substGTySym θ (.tvar tp.id)) =
             some (LLBCSharp.eraseTyData (substGTySym θ (.tvar tp.id)))) ∧
       (∀ A ∈ Ω_n.abs, ∀ σ τ R, GAbsProj.projLoans σ τ R ∈ A.projs →
         τ.nestedMutShapeOkGen tps = true ∧
         (∀ ρ ∈ τ.allExplicitRegions, SubstInstSig.ExplicitRegScoped tps θ ρ) ∧
         (∀ r, τ.containsRegion tps r = true → SubstGInstSig.ScopedReg tps θ r) ∧
         (∀ r ∈ R, SubstGInstSig.ScopedReg tps θ r) ∧ (∀ r ∈ R, τ.containsRegion tps r = true)) ∧
       (∀ A ∈ Ω_n.abs, ∀ id ∈ A.waitsOn ++ A.edgeOutIds, ¬ Ω_n.FreshAbsId id) ∧
       (∀ c ∈ LLBCSharp.nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy,
         SubstInstSig.noNestBeforeDirList c (fd.params.map Prod.snd) = true) ∧
       fd.callExpectedChildTys = List.replicate ((newAbs.filterMap (substGRegionAbs? tps θ
         ((newAbs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId))).filter (!·.isStatic)).length [] ∧
       fd.callExpectedChildTysPanic = List.replicate (newAbs_panic.filterMap (substGRegionAbs? tps θ
         ((newAbs_panic.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId))).length []) ∧
    symEvalStmtGen_valid_nc reorgHint relHint prog fnRegs θ hunw
  | _, _, _, .postReorg (S₀ := S₀) (S := S) heval hreorg hback =>
    symEvalStmtGen_valid_nc reorgHint relHint prog fnRegs θ heval ∧
    (∀ (i : Nat) (hi : i < S₀.length),
      let w := pickReorgBranch reorgHint (hreorg (S₀[i]'hi) (List.getElem_mem hi))
      w.2.2.noSplitPending ∧ w.2.2.shrReleasesOk tps θ) ∧
    (∀ (q : LLBCSharp.Outcome × GState) (hq : q ∈ S),
      let w := pickReorgBack reorgHint (hback q hq)
      w.2.2.2.noSplitPending ∧ w.2.2.2.shrReleasesOk tps θ)
  | _, _, _, .join (S₀ := S₀) (S := S) heval hjoin hback =>
    symEvalStmtGen_valid_nc reorgHint relHint prog fnRegs θ heval ∧
    (∀ (i : Nat) (hi : i < S₀.length),
      (pickRelBranch relHint (hjoin (S₀[i]'hi) (List.getElem_mem hi))).2.2.validForConcrete
        false (fun _ => 0) tps fnRegs θ) ∧
    (∀ (q : LLBCSharp.Outcome × GState) (hq : q ∈ S),
      (pickRelBack relHint (hback q hq)).2.2.2.validForConcrete
        false (fun _ => 0) tps fnRegs θ)
  | _, _, _, .postSplitPendingAndClear (Ω₂ := Ω₂) (aid := aid) (pre := pre) (ℓ := ℓ)
      (τ_in := τ_in) (v_gb := v_gb) (targets := targets) heval .. =>
    symEvalStmtGen_valid_nc reorgHint relHint prog fnRegs θ heval ∧
    ((substGTySym θ τ_in).hasBorrows = true →
      ReorgGen.splitPendingValid tps θ Ω₂ (.inAbs aid pre.length .hole) ℓ τ_in v_gb targets)

def symEvalContGen_valid_nc {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnRegs : List LLBC.RegionVar) (θ : TySubst) :
    ∀ {S₀ : List (LLBCSharp.Outcome × GState)} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)},
      SymEvalContGen tps gprog gexterns S₀ s S → Prop
  | _, _, _, .nil _ => True
  | _, _, _, .consUnit heval₁ hrest =>
    symEvalStmtGen_valid_nc reorgHint relHint prog fnRegs θ heval₁ ∧
    symEvalContGen_valid_nc reorgHint relHint prog fnRegs θ hrest
  | _, _, _, .consOther _ hrest =>
    symEvalContGen_valid_nc reorgHint relHint prog fnRegs θ hrest

end

mutual

theorem symEvalStmtGen_erasedAbsEmptyVals_nc {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {gprog : GProg} {gexterns : List GFunSig}
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (θ : TySubst)
    (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion) :
    ∀ {Ω : GState} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}
      (d : SymEvalStmtGen tps gprog gexterns Ω s S),
      ErasedAbsEmptyVals tps θ Ω →
      symEvalStmtGen_valid_nc reorgHint relHint prog fnRegs θ d →
      ∀ p ∈ S, ErasedAbsEmptyVals tps θ p.2
  | _, _, _, .reorg hreorg heval, her, hvalid, p, hp =>
    symEvalStmtGen_erasedAbsEmptyVals_nc reorgHint relHint prog θ hval himp himp_none himp_uniq htp_uniq
      heval (reorgGen_erasedAbsEmptyVals_of_noSplit tps θ hreorg her hvalid.1) hvalid.2.2 p hp
  | _, _, _, .skip _, her, _, p, hp => by
    rw [List.mem_singleton] at hp; subst hp; exact her
  | _, _, _, .seq heval₀ hcont, her, hvalid, p, hp =>
    symEvalContGen_erasedAbsEmptyVals_nc reorgHint relHint prog θ hval himp himp_none himp_uniq htp_uniq
      hcont
      (symEvalStmtGen_erasedAbsEmptyVals_nc reorgHint relHint prog θ hval himp himp_none himp_uniq htp_uniq
        heval₀ her hvalid.1)
      hvalid.2 p hp
  | _, _, _, .ifTrue hcond heval, her, hvalid, p, hp =>
    symEvalStmtGen_erasedAbsEmptyVals_nc reorgHint relHint prog θ hval himp himp_none himp_uniq htp_uniq
      heval (evalOpGen_erasedAbsEmptyVals tps θ her hcond) hvalid.2 p hp
  | _, _, _, .ifFalse hcond heval, her, hvalid, p, hp =>
    symEvalStmtGen_erasedAbsEmptyVals_nc reorgHint relHint prog θ hval himp himp_none himp_uniq htp_uniq
      heval (evalOpGen_erasedAbsEmptyVals tps θ her hcond) hvalid.2 p hp
  | _, _, _, .ifSymbolic hcond _ heval₀ heval₁, her, hvalid, p, hp => by
    have her' := evalOpGen_erasedAbsEmptyVals tps θ her hcond
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · exact symEvalStmtGen_erasedAbsEmptyVals_nc reorgHint relHint prog θ hval himp himp_none himp_uniq htp_uniq
        heval₀ (erasedAbsEmptyVals_substSym tps θ _ _ _ her') hvalid.2.2.2.2.1 p hp₀
    · exact symEvalStmtGen_erasedAbsEmptyVals_nc reorgHint relHint prog θ hval himp himp_none himp_uniq htp_uniq
        heval₁ (erasedAbsEmptyVals_substSym tps θ _ _ _ her') hvalid.2.2.2.2.2 p hp₁
  | _, _, _, .matchSumLeft _ _ heval, her, hvalid, p, hp =>
    symEvalStmtGen_erasedAbsEmptyVals_nc reorgHint relHint prog θ hval himp himp_none himp_uniq htp_uniq
      heval her hvalid p hp
  | _, _, _, .matchSumRight _ _ heval, her, hvalid, p, hp =>
    symEvalStmtGen_erasedAbsEmptyVals_nc reorgHint relHint prog θ hval himp himp_none himp_uniq htp_uniq
      heval her hvalid p hp
  | _, _, _, .output _ _, her, _, p, hp => by
    rw [List.mem_singleton] at hp; subst hp; exact her
  | _, _, _, .assign hrv hupd _, her, _, p, hp => by
    rw [List.mem_singleton] at hp; subst hp
    exact erasedAbsEmptyVals_assign tps θ her hrv hupd
  | _, _, _, .ret _, her, _, p, hp => by rw [List.mem_singleton] at hp; subst hp; exact her
  | _, _, _, .panic _, her, _, p, hp => by rw [List.mem_singleton] at hp; subst hp; exact her
  | _, _, _, .abort _, _, _, _, hp => by cases hp
  | _, _, _, .brk _ _, her, _, p, hp => by rw [List.mem_singleton] at hp; subst hp; exact her
  | _, _, _, .cont _ _, her, _, p, hp => by rw [List.mem_singleton] at hp; subst hp; exact her
  | _, _, _, .callSymbolic _ _ _ _ _ _ _ hargs hinst hupd _ _, her, hvalid, p, hp => by
    rw [List.mem_singleton] at hp; subst hp
    have hft : ∀ tp ∈ tps, SubstInstSig.flatTvarShapeOk false (LLBCSharp.toSymbolicTy (θ tp.id)) = true := by
      intro tp htp
      cases hnb : tp.noBorrows
      · exact hvalid.2.1 tp htp hnb
      · obtain ⟨_, _, _, _, _, _, _, _, _, hnoB, _⟩ := hval tp htp
        simp [SubstInstSig.flatTvarShapeOk, hnoB hnb]
    obtain ⟨_, _, _, _, _, _, _, _, hreg_disj, _, _, _, hp_exp, _, hr_sh, hr_exp, hr_regs, _, _, _, _⟩ :=
      hvalid.2.2.2
    have her_n := evalArgsGen_erasedAbsEmptyVals tps θ her hargs
    have her_abs := gInstSig_erasedAbsEmptyVals hval himp himp_none himp_uniq htp_uniq hft
      hinst her_n hreg_disj hp_exp hr_sh hr_exp hr_regs
    exact erasedAbsEmptyVals_setIdent tps θ (erasedAbsEmptyVals_updatePlaceGen tps θ her_abs hupd) _ _
  | _, _, _, .callSymbolicWithPanic _ _ _ _ _ _ _ hargs hinst hupd _ hinst_panic hunw,
      her, hvalid, p, hp => by
    have her_n := evalArgsGen_erasedAbsEmptyVals tps θ her hargs
    obtain ⟨_, _, _, _, _, _, _, _, hreg_disj, _, _, _, hp_exp, _, hr_sh, hr_exp, hr_regs, _⟩ :=
      hvalid.1.2.2.2
    rcases List.mem_cons.mp hp with rfl | hp_unw
    · have hft : ∀ tp ∈ tps, SubstInstSig.flatTvarShapeOk false (LLBCSharp.toSymbolicTy (θ tp.id)) = true := by
        intro tp htp
        cases hnb : tp.noBorrows
        · exact hvalid.1.2.1 tp htp hnb
        · obtain ⟨_, _, _, _, _, _, _, _, _, hnoB, _⟩ := hval tp htp
          simp [SubstInstSig.flatTvarShapeOk, hnoB hnb]
      have her_abs := gInstSig_erasedAbsEmptyVals hval himp himp_none himp_uniq htp_uniq hft
        hinst her_n hreg_disj hp_exp hr_sh hr_exp hr_regs
      exact erasedAbsEmptyVals_setIdent tps θ (erasedAbsEmptyVals_updatePlaceGen tps θ her_abs hupd) _ _
    · have her_panic := SubstPanicCore.gInstSigPanic_erasedAbsEmptyVals hinst_panic her_n hp_exp
      exact symEvalStmtGen_erasedAbsEmptyVals_nc reorgHint relHint prog θ hval himp himp_none
        himp_uniq htp_uniq hunw her_panic hvalid.2 p hp_unw
  | _, _, _, .postReorg heval _ hback, her, hvalid, q, hq => by
    let w := pickReorgBack reorgHint (hback q hq)
    have her_p := symEvalStmtGen_erasedAbsEmptyVals_nc reorgHint relHint prog θ hval himp himp_none himp_uniq
      htp_uniq heval her hvalid.1 w.1 w.2.1.down
    have hns := (hvalid.2.2 q hq).1
    exact reorgGen_erasedAbsEmptyVals_of_noSplit tps θ w.2.2.2 her_p hns
  | _, _, _, .join heval _ hback, her, hvalid, q, hq => by
    let w := pickRelBack relHint (hback q hq)
    have her_p := symEvalStmtGen_erasedAbsEmptyVals_nc reorgHint relHint prog θ hval himp himp_none himp_uniq
      htp_uniq heval her hvalid.1 w.1 w.2.1.down
    exact stateRelGen_erasedAbsEmptyVals w.2.2.2 her_p
  | _, _, _, .postSplitPendingAndClear (heval := heval) (hpipe_ne := hpipe_ne) (hA := hA)
      (hA_vals := hA_vals) (huniqA := huniqA) (hnotInAbs := hnotInAbs) (hupd₁ := hupd₁)
      (hupd₂ := hupd₂) (hpipes := hpipes) (hfree_end := hfree_end) ..,
      her, hvalid, p, hp => by
    rw [List.mem_singleton] at hp; subst hp
    have her_mid := symEvalStmtGen_erasedAbsEmptyVals_nc reorgHint relHint prog θ hval himp himp_none
      himp_uniq htp_uniq heval her hvalid.1 _ List.mem_cons_self
    exact postSplitPendingAndClear_erasedAbsEmptyVals himp_uniq her_mid hpipe_ne hA hA_vals
      huniqA hnotInAbs hupd₁ hupd₂ hpipes hfree_end hvalid.2

theorem symEvalContGen_erasedAbsEmptyVals_nc {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {gprog : GProg} {gexterns : List GFunSig}
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (θ : TySubst)
    (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion) :
    ∀ {S₀ : List (LLBCSharp.Outcome × GState)} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}
      (c : SymEvalContGen tps gprog gexterns S₀ s S),
      (∀ p ∈ S₀, ErasedAbsEmptyVals tps θ p.2) →
      symEvalContGen_valid_nc reorgHint relHint prog fnRegs θ c →
      ∀ p ∈ S, ErasedAbsEmptyVals tps θ p.2
  | _, _, _, .nil _, _, _, _, hp => by cases hp
  | _, _, _, .consUnit heval₁ hrest, her₀, hvalid, p, hp => by
    rcases List.mem_append.mp hp with hp₁ | hp_rest
    · exact symEvalStmtGen_erasedAbsEmptyVals_nc reorgHint relHint prog θ hval himp himp_none himp_uniq
        htp_uniq heval₁ (her₀ _ List.mem_cons_self) hvalid.1 p hp₁
    · exact symEvalContGen_erasedAbsEmptyVals_nc reorgHint relHint prog θ hval himp himp_none himp_uniq
        htp_uniq hrest (fun q hq => her₀ q (List.mem_cons_of_mem _ hq)) hvalid.2 p hp_rest
  | _, _, _, .consOther _ hrest, her₀, hvalid, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp_rest
    · exact her₀ _ List.mem_cons_self
    · exact symEvalContGen_erasedAbsEmptyVals_nc reorgHint relHint prog θ hval himp himp_none himp_uniq
        htp_uniq hrest (fun q hq => her₀ q (List.mem_cons_of_mem _ hq)) hvalid p hp_rest

end

mutual

theorem symEvalStmtGen_subst_nc {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {gprog : GProg} {gexterns : List GFunSig}
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_fn : ∀ tp ∈ tps, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ fnRegs)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (htp_nodup : (tps.map TyParamDecl.id).Nodup) :
    ∀ {Ω : GState} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}
      (d : SymEvalStmtGen tps gprog gexterns Ω s S) (ks : List (LLBCSharp.ContITree E R)),
      ks.length = S.length →
      ErasedAbsEmptyVals tps θ Ω →
      symEvalStmtGen_valid_nc reorgHint relHint prog fnRegs θ d →
      SymEvalStmtGenSplitTaintOk θ [] false d →
      LLBCSharp.SymEvalStmtITree prog fnEnv (substGState tps θ Ω) (substGStmtSym θ s)
        (S.map fun p => (p.1, substGState tps θ p.2)) ks
        (synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ d ks)
  | _, _, _, .reorg hreorg heval, ks, hlen, her, hvalid, hst => by
    have her₁ := reorgGen_erasedAbsEmptyVals_of_noSplit tps θ hreorg her hvalid.1
    have heval_c := symEvalStmtGen_subst_nc reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
      himp_uniq htp_uniq htp_nodup heval ks hlen her₁ hvalid.2.2 hst
    exact symEvalStmtGen_reorg_lower hval hreorg her hvalid.1 hvalid.2.1 heval_c
  | Ω, _, _, .skip _, ks, hlen, _, _, _ => by
    rw [← list_eq_singleton_headD_nc ks (fun _ => ITree.ub) hlen]
    exact symEvalStmtGen_skip_lower tps θ Ω (ks.headD (fun _ => ITree.ub))
  | _, _, _, .seq heval₀ hcont, ks, hlen, her, hvalid, hst => by
    have hcont_c := symEvalContGen_subst_nc reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
      himp_uniq htp_uniq htp_nodup hcont ks hlen
      (symEvalStmtGen_erasedAbsEmptyVals_nc reorgHint relHint prog θ hval himp himp_none himp_uniq
        htp_uniq heval₀ her hvalid.1)
      hvalid.2 hst.2
    have heval_c := symEvalStmtGen_subst_nc reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
      himp_uniq htp_uniq htp_nodup heval₀
      (synthSymEvalContGenITree reorgHint relHint prog fnEnv θ hcont ks) hcont_c.1 her hvalid.1 hst.1
    exact LLBCSharp.SymEvalStmtITree.seq heval_c hcont_c.2
  | Ω, _, _, .ifTrue hcond heval, ks, hlen, her, hvalid, hst => by
    have htys := evalOpGen_envTypesPreserved tps θ hcond her hvalid.1
    have her' := evalOpGen_erasedAbsEmptyVals tps θ her hcond
    have heval_c := symEvalStmtGen_subst_nc reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
      himp_uniq htp_uniq htp_nodup heval ks hlen her' hvalid.2 hst
    exact symEvalStmtGen_ifTrue_lower hval her hcond htys heval_c
  | Ω, _, _, .ifFalse hcond heval, ks, hlen, her, hvalid, hst => by
    have htys := evalOpGen_envTypesPreserved tps θ hcond her hvalid.1
    have her' := evalOpGen_erasedAbsEmptyVals tps θ her hcond
    have heval_c := symEvalStmtGen_subst_nc reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
      himp_uniq htp_uniq htp_nodup heval ks hlen her' hvalid.2 hst
    exact symEvalStmtGen_ifFalse_lower hval her hcond htys heval_c
  | Ω, _, _, .ifSymbolic (S₀ := S₀) (S₁ := S₁) hcond hsym heval₀ heval₁, ks, hlen, her, hvalid, hst => by
    simp only [List.length_append] at hlen
    have hlen₀ : (ks.take S₀.length).length = S₀.length := List.length_take_of_le (by omega)
    have hlen₁ : (ks.drop S₀.length).length = S₁.length := by rw [List.length_drop]; omega
    have htys := evalOpGen_envTypesPreserved tps θ hcond her hvalid.1
    have her' := evalOpGen_erasedAbsEmptyVals tps θ her hcond
    have heval₀_c := symEvalStmtGen_subst_nc reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
      himp_uniq htp_uniq htp_nodup heval₀ (ks.take S₀.length) hlen₀
      (erasedAbsEmptyVals_substSym tps θ _ _ _ her') hvalid.2.2.2.2.1 hst.1
    have heval₁_c := symEvalStmtGen_subst_nc reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
      himp_uniq htp_uniq htp_nodup heval₁ (ks.drop S₀.length) hlen₁
      (erasedAbsEmptyVals_substSym tps θ _ _ _ her') hvalid.2.2.2.2.2 hst.2
    have hif := symEvalStmtGen_ifSymbolic_lower hval her hcond hsym
      hvalid.2.1 hvalid.2.2.1 hvalid.2.2.2.1 htys heval₀_c heval₁_c
    rw [List.take_append_drop, ← List.map_append] at hif
    exact hif
  | Ω, _, _, .matchSumLeft hread hleft heval, ks, hlen, her, hvalid, hst =>
    symEvalStmtGen_matchSumLeft_lower tps θ her hread hleft
      (symEvalStmtGen_subst_nc reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
        himp_uniq htp_uniq htp_nodup heval ks hlen her hvalid hst)
  | Ω, _, _, .matchSumRight hread hright heval, ks, hlen, her, hvalid, hst =>
    symEvalStmtGen_matchSumRight_lower tps θ her hread hright
      (symEvalStmtGen_subst_nc reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
        himp_uniq htp_uniq htp_nodup heval ks hlen her hvalid hst)
  | Ω, _, _, .output hread hcopy, ks, hlen, her, _, _ => by
    rw [← list_eq_singleton_headD_nc ks (fun _ => ITree.ub) hlen]
    exact symEvalStmtGen_output_lower hval her hread hcopy (ks.headD (fun _ => ITree.ub))
  | Ω, _, _, .assign hrv hupd hfresh, ks, hlen, her, hvalid, _ => by
    rw [← list_eq_singleton_headD_nc ks (fun _ => ITree.ub) hlen]
    have htys := evalRvalGen_envTypesPreserved tps θ hrv her hvalid
    exact symEvalStmtGen_assign_lower hval her hrv hupd hfresh htys (ks.headD (fun _ => ITree.ub))
  | Ω, _, _, .ret _, ks, hlen, _, _, _ => by
    rw [← list_eq_singleton_headD_nc ks (fun _ => ITree.ub) hlen]
    exact symEvalStmtGen_ret_lower tps θ Ω (ks.headD (fun _ => ITree.ub))
  | Ω, _, _, .panic _, ks, hlen, _, _, _ => by
    rw [← list_eq_singleton_headD_nc ks (fun _ => ITree.ub) hlen]
    exact symEvalStmtGen_panic_lower tps θ Ω (ks.headD (fun _ => ITree.ub))
  | Ω, _, _, .abort _, ks, hlen, _, _, _ => by
    cases ks with
    | nil => exact symEvalStmtGen_abort_lower tps θ Ω
    | cons _ _ => simp at hlen
  | _, _, _, .brk Ω i, ks, hlen, _, _, _ => by
    rw [← list_eq_singleton_headD_nc ks (fun _ => ITree.ub) hlen]
    exact symEvalStmtGen_brk_lower tps θ Ω i (ks.headD (fun _ => ITree.ub))
  | _, _, _, .cont Ω i, ks, hlen, _, _, _ => by
    rw [← list_eq_singleton_headD_nc ks (fun _ => ITree.ub) hlen]
    exact symEvalStmtGen_cont_lower tps θ Ω i (ks.headD (fun _ => ITree.ub))
  | _, _, _, .callSymbolic (onUnwind := onUnwind) _ _ _ _ _ _ _ hargs hinst hupd hfresh _, ks, hlen, her, hvalid, _ => by
    obtain ⟨hmt, hft', htvar_ns, fd, hfd, hfd_regs, hfd_params, hfd_retTy, hfd_outlives, hfd_pure,
      hfd_nested_pure, hreg_disj, hp_nv, hp_nt, hp_sh, hp_exp, hp_regs, hr_sh, hr_exp, hr_regs, htvar_er,
      habs_sc, hfreshEdges, hnbd_fd, hchild_eq⟩ := hvalid
    have hft : ∀ tp ∈ tps, SubstInstSig.flatTvarShapeOk false (LLBCSharp.toSymbolicTy (θ tp.id)) = true := by
      intro tp htp
      cases hnb : tp.noBorrows
      · exact hft' tp htp hnb
      · obtain ⟨_, _, _, _, _, _, _, _, _, hnoB, _⟩ := hval tp htp
        simp [SubstInstSig.flatTvarShapeOk, hnoB hnb]
    have htys_args := evalArgsGen_envTypesPreserved tps θ hargs her hmt
    have hcall := symEvalStmtGen_callSymbolic_lower_gen (fnEnv := fnEnv) (onUnwind := onUnwind)
      hval himp himp_none himp_uniq htp_uniq
      htp_nodup hft htvar_ns her hfd hfd_regs hfd_params hfd_retTy hfd_outlives hfd_pure hfd_nested_pure
      hargs htys_args hinst hupd hfresh hreg_disj hp_nv hp_nt hp_sh hp_exp hp_regs
      hr_sh hr_exp hr_regs htvar_er habs_sc hfreshEdges hnbd_fd hchild_eq (ks.headD (fun _ => ITree.ub))
    rw [← list_eq_singleton_headD_nc ks (fun _ => ITree.ub) hlen]
    dsimp only [synthSymEvalStmtGenITree]
    rw [hfd]
    exact hcall.1
  | _, _, _, .callSymbolicWithPanic _ _ _ _ _ _ _ hargs hinst hupd hfresh hinst_panic hunw,
      ks, hlen, her, hvalid, hst => by
    cases ks with
    | nil => simp at hlen
    | cons k_ok K_unw =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      obtain ⟨⟨hmt, hft', htvar_ns, fd, hfd, hfd_regs, hfd_params, hfd_retTy, hfd_outlives, hfd_pure,
        hfd_nested_pure, hreg_disj, hp_nv, hp_nt, hp_sh, hp_exp, hp_regs, hr_sh, hr_exp, hr_regs, hr_proj_fd,
        htvar_er, habs_sc, hfreshEdges, hnbd_fd, hchild_eq, hchild_panic_eq⟩, hv_unw⟩ := hvalid
      have hft : ∀ tp ∈ tps, SubstInstSig.flatTvarShapeOk false (LLBCSharp.toSymbolicTy (θ tp.id)) = true := by
        intro tp htp
        cases hnb : tp.noBorrows
        · exact hft' tp htp hnb
        · obtain ⟨_, _, _, _, _, _, _, _, _, hnoB, _⟩ := hval tp htp
          simp [SubstInstSig.flatTvarShapeOk, hnoB hnb]
      have htys_args := evalArgsGen_envTypesPreserved tps θ hargs her hmt
      have her_n := evalArgsGen_erasedAbsEmptyVals tps θ her hargs
      have her_panic := SubstPanicCore.gInstSigPanic_erasedAbsEmptyVals hinst_panic her_n hp_exp
      have hunw_c := symEvalStmtGen_subst_nc reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
        himp_uniq htp_uniq htp_nodup hunw K_unw hlen her_panic hv_unw hst
      have hcall := symEvalStmtGen_callSymbolicWithPanic_lower_gen (fnEnv := fnEnv) (k_ok := k_ok)
        hval himp himp_none himp_uniq htp_uniq htp_nodup hft htvar_ns her hfd hfd_regs hfd_params
        hfd_retTy hfd_outlives hfd_pure hfd_nested_pure hargs htys_args hinst hupd hfresh hinst_panic
        hreg_disj hp_nv hp_nt hp_sh hp_exp hp_regs hr_sh hr_exp hr_regs hr_proj_fd htvar_er habs_sc
        hfreshEdges hnbd_fd hchild_eq hchild_panic_eq hunw_c
      dsimp only [synthSymEvalStmtGenITree, List.headD_cons, List.drop_succ_cons, List.drop_zero]
      rw [hfd]
      exact hcall
  | _, _, _, .postReorg (S₀ := S₀) (S := S) heval hreorg hback, ks, hlen, her, hvalid, hst => by
    let K₀ : List (LLBCSharp.ContITree E R) := (List.finRange S₀.length).map fun i =>
      let w := pickReorgBranch reorgHint (hreorg (S₀[i.1]'i.2) (List.getElem_mem i.2))
      lowerReorgGenCont tps θ w.2.2 (ks.getD w.1.1 (fun _ => ITree.ub))
    have hlen₀ : S₀.length = K₀.length := by simp [K₀]
    have heval_c := symEvalStmtGen_subst_nc reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
      himp_uniq htp_uniq htp_nodup heval K₀ hlen₀.symm her hvalid.1 hst
    refine symEvalStmtGen_postReorg_lower hval heval_c hlen₀ hlen.symm ?_ ?_
    · intro i hi
      let w := pickReorgBranch reorgHint (hreorg (S₀[i]'hi) (List.getElem_mem hi))
      have hw_lt : w.1.1 < S.length := w.1.2
      have hw_v := hvalid.2.1 i hi
      have her_i := symEvalStmtGen_erasedAbsEmptyVals_nc reorgHint relHint prog θ hval himp himp_none
        himp_uniq htp_uniq heval her hvalid.1 (S₀[i]'hi) (List.getElem_mem hi)
      have hget_ks : ks.getD w.1.1 (fun _ => ITree.ub) = ks[w.1.1]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : w.1.1 < ks.length)]; rfl
      have hget_K₀ : K₀[i]'(by omega) = lowerReorgGenCont tps θ w.2.2 (ks[w.1.1]'(by omega)) := by
        dsimp only [K₀]
        rw [List.getElem_map, List.getElem_finRange]
        exact congrArg (lowerReorgGenCont tps θ w.2.2) hget_ks
      exact ⟨w.1.1, hw_lt, w.2.1.down, w.2.2, her_i, hw_v.1, hw_v.2, hget_K₀.symm⟩
    · intro r Ω₁ hr_mem
      let w := pickReorgBack reorgHint (hback (r, Ω₁) hr_mem)
      have hw_v := hvalid.2.2 (r, Ω₁) hr_mem
      have hp_eq : (r, w.1.2) = w.1 := Prod.ext w.2.2.1.down.symm rfl
      have hp_mem : (r, w.1.2) ∈ S₀ := hp_eq ▸ w.2.1.down
      have her_p := symEvalStmtGen_erasedAbsEmptyVals_nc reorgHint relHint prog θ hval himp himp_none
        himp_uniq htp_uniq heval her hvalid.1 w.1 w.2.1.down
      exact ⟨w.1.2, w.2.2.2, hp_mem, her_p, hw_v.1, hw_v.2⟩
  | _, _, _, .join (S₀ := S₀) (S := S) heval hjoin hback, ks, hlen, her, hvalid, hst => by
    let K₀ : List (LLBCSharp.ContITree E R) := (List.finRange S₀.length).map fun i =>
      let w := pickRelBranch relHint (hjoin (S₀[i.1]'i.2) (List.getElem_mem i.2))
      synthStateRelGenITree false (fun _ => 0) tps θ w.2.2 (ks.getD w.1.1 (fun _ => ITree.ub))
    have hlen₀ : S₀.length = K₀.length := by simp [K₀]
    have heval_c := symEvalStmtGen_subst_nc reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
      himp_uniq htp_uniq htp_nodup heval K₀ hlen₀.symm her hvalid.1 hst
    refine LLBCSharp.SymEvalStmtITree.join heval_c (by simp [hlen₀]) (by simp [hlen]) ?_ ?_
    · intro i hi
      have hi₀ : i < S₀.length := by simpa using hi
      let w := pickRelBranch relHint (hjoin (S₀[i]'hi₀) (List.getElem_mem hi₀))
      have hw_lt : w.1.1 < S.length := w.1.2
      have her_i := symEvalStmtGen_erasedAbsEmptyVals_nc reorgHint relHint prog θ hval himp himp_none
        himp_uniq htp_uniq heval her hvalid.1 (S₀[i]'hi₀) (List.getElem_mem hi₀)
      have hsr := stateRelGen_subst hval himp_uniq
        (fun keptIds v' As' hta hexp hdist =>
          toAbsGen_subst hval himp himp_fn himp_uniq keptIds hta hexp hdist)
        (fun keptIds B₀ B₁ B B₀' B₁' B' hm h0 h1 hB hreg hnr =>
          mergeAbsGen_subst hval keptIds hm h0 h1 hB hreg hnr)
        w.2.2 her_i (hvalid.2.1 i hi₀) (ks[w.1.1]'(by omega))
      have hget_ks : ks.getD w.1.1 (fun _ => ITree.ub) = ks[w.1.1]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : w.1.1 < ks.length)]; rfl
      have hget_K₀ : K₀[i]'(by omega) =
          synthStateRelGenITree false (fun _ => 0) tps θ w.2.2 (ks[w.1.1]'(by omega)) := by
        dsimp only [K₀]
        rw [List.getElem_map, List.getElem_finRange]
        exact congrArg (synthStateRelGenITree false (fun _ => 0) tps θ w.2.2) hget_ks
      refine ⟨w.1.1, by simpa using hw_lt, by simpa using w.2.1.down, ?_⟩
      simpa [hget_K₀] using hsr
    · intro r Ω₁_c hr_mem
      simp only [List.mem_map] at hr_mem
      rcases hr_mem with ⟨⟨r', Ω₁⟩, hq_mem, hEq⟩
      cases hEq
      let w := pickRelBack relHint (hback (r', Ω₁) hq_mem)
      have hp_eq : (r', w.1.2) = w.1 := Prod.ext w.2.2.1.down.symm rfl
      have hp_mem : (r', w.1.2) ∈ S₀ := hp_eq ▸ w.2.1.down
      have her_p := symEvalStmtGen_erasedAbsEmptyVals_nc reorgHint relHint prog θ hval himp himp_none
        himp_uniq htp_uniq heval her hvalid.1 w.1 w.2.1.down
      have hsr := stateRelGen_subst hval himp_uniq
        (fun keptIds v' As' hta hexp hdist =>
          toAbsGen_subst hval himp himp_fn himp_uniq keptIds hta hexp hdist)
        (fun keptIds B₀ B₁ B B₀' B₁' B' hm h0 h1 hB hreg hnr =>
          mergeAbsGen_subst hval keptIds hm h0 h1 hB hreg hnr)
        w.2.2.2 her_p (hvalid.2.2 (r', Ω₁) hq_mem) (fun _ => (ITree.ub : ITree (BaseE ⊕ₑ E) R))
      exact ⟨substGState tps θ w.1.2, _, _, List.mem_map.mpr ⟨(r', w.1.2), hp_mem, rfl⟩, hsr⟩
  | _, s, _, .postSplitPendingAndClear (Ω₀ := Ω₀) (Ω := Ω) (Ω₂ := Ω₂) (r := r) (aid := aid) (pre := pre) (suf := suf)
      (h_borrow := h_borrow) (ℓ := ℓ) (τ_in := τ_in) (v_gb := v_gb) (targets := targets)
      heval hne hnd _ hpipe_ne hA hA_vals huniqA hbor hnotInBor hnotInAbs _ _ _
      hsize hty_gb hsplit_ign hupd₁ hupd₂ hpipes hother_pend hfree_end hnotStatic, ks, hlen, her, hvalid, hst => by
    let k_r := ks.headD (fun _ => ITree.ub)
    let k_mid := synthPostSplitPendingClearITree tps θ Ω aid pre.length h_borrow ℓ τ_in targets k_r
    have heval_c := symEvalStmtGen_subst_nc reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
      himp_uniq htp_uniq htp_nodup heval [k_mid] rfl her hvalid.1 hst.1
    have her_mid := symEvalStmtGen_erasedAbsEmptyVals_nc reorgHint relHint prog θ hval himp himp_none
      himp_uniq htp_uniq heval her hvalid.1 _ List.mem_cons_self
    have hpsp := postSplitPendingAndClear_subst_itree himp_uniq (fun _ htp => hval.not_containsStatic htp)
      her_mid hne hnd hpipe_ne hA hA_vals
      huniqA hbor hnotInBor hnotInAbs hsize hty_gb hsplit_ign hupd₁ hupd₂ hpipes hother_pend hfree_end
      hnotStatic hvalid.2 (fun hb => (hst.2 hb).2 rfl) k_r
    have heval_mid : LLBCSharp.SymEvalStmtITree prog fnEnv (substGState tps θ Ω₀) (substGStmtSym θ s)
        [(r, postSplitPendingClearMidState tps θ Ω₂ aid pre suf τ_in v_gb targets)] [k_r]
        (synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ heval [k_mid]) := by
      refine LLBCSharp.SymEvalStmtITree.postReorg heval_c rfl rfl ?_ ?_
      · intro i hi
        have hi0 : i = 0 := Nat.lt_one_iff.mp (by simpa using hi)
        subst hi0
        exact ⟨0, Nat.zero_lt_one, rfl, hpsp.1⟩
      · intro r' Ω' hm
        rw [List.mem_singleton] at hm
        injection hm with hr' hΩ'
        subst hr' hΩ'
        exact ⟨substGState tps θ Ω, k_r, k_mid, List.mem_singleton.mpr rfl, hpsp.1⟩
    have heval_fin : LLBCSharp.SymEvalStmtITree prog fnEnv (substGState tps θ Ω₀) (substGStmtSym θ s)
        [(r, substGState tps θ ((updateGAbsListMulti tps Ω₂ targets v_gb τ_in).updateAbsVals aid (pre ++ suf)))]
        [k_r] (synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ heval [k_mid]) := by
      refine LLBCSharp.SymEvalStmtITree.join heval_mid rfl rfl ?_ ?_
      · intro i hi
        have hi0 : i = 0 := Nat.lt_one_iff.mp (by simpa using hi)
        subst hi0
        exact ⟨0, Nat.zero_lt_one, rfl, hpsp.2⟩
      · intro r' Ω' hm
        rw [List.mem_singleton] at hm
        injection hm with hr' hΩ'
        subst hr' hΩ'
        exact ⟨postSplitPendingClearMidState tps θ Ω₂ aid pre suf τ_in v_gb targets, k_r, k_r,
          List.mem_singleton.mpr rfl, hpsp.2⟩
    rw [← list_eq_singleton_headD_nc ks (fun _ => ITree.ub) hlen]
    exact heval_fin

theorem symEvalContGen_subst_nc {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {gprog : GProg} {gexterns : List GFunSig}
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_fn : ∀ tp ∈ tps, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ fnRegs)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (htp_nodup : (tps.map TyParamDecl.id).Nodup) :
    ∀ {S₀ : List (LLBCSharp.Outcome × GState)} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}
      (c : SymEvalContGen tps gprog gexterns S₀ s S) (ks : List (LLBCSharp.ContITree E R)),
      ks.length = S.length →
      (∀ p ∈ S₀, ErasedAbsEmptyVals tps θ p.2) →
      symEvalContGen_valid_nc reorgHint relHint prog fnRegs θ c →
      SymEvalContGenSplitTaintOk θ [] false c →
      (synthSymEvalContGenITree reorgHint relHint prog fnEnv θ c ks).length = S₀.length ∧
      LLBCSharp.SymEvalContITree prog fnEnv
        (S₀.map fun p => (p.1, substGState tps θ p.2))
        (substGStmtSym θ s)
        (S.map fun p => (p.1, substGState tps θ p.2))
        ks
        (synthSymEvalContGenITree reorgHint relHint prog fnEnv θ c ks)
  | _, _, _, .nil s₁, ks, hlen, _, _, _ => by
    cases ks with
    | nil => exact ⟨rfl, .nil (substGStmtSym θ s₁)⟩
    | cons _ _ => simp at hlen
  | _, _, _, .consUnit (S₁ := S₁) (S := S_rest) heval₁ hrest, ks, hlen, her₀, hvalid, hst => by
    simp only [List.length_append] at hlen
    have hlen₁ : (ks.take S₁.length).length = S₁.length := List.length_take_of_le (by omega)
    have hlen_rest : (ks.drop S₁.length).length = S_rest.length := by rw [List.length_drop]; omega
    have he₁ := symEvalStmtGen_subst_nc reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
      himp_uniq htp_uniq htp_nodup heval₁ (ks.take S₁.length) hlen₁
      (her₀ _ List.mem_cons_self) hvalid.1 hst.1
    have hcr := symEvalContGen_subst_nc reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
      himp_uniq htp_uniq htp_nodup hrest (ks.drop S₁.length) hlen_rest
      (fun q hq => her₀ q (List.mem_cons_of_mem _ hq)) hvalid.2 hst.2
    refine ⟨by simp [synthSymEvalContGenITree, hcr.1], ?_⟩
    have hc := LLBCSharp.SymEvalContITree.consUnit he₁ hcr.2
    rw [List.take_append_drop, ← List.map_append] at hc
    exact hc
  | _, _, _, .consOther (S := S_rest) hne hrest, ks, hlen, her₀, hvalid, hst => by
    cases ks with
    | nil => simp at hlen
    | cons k k_rest =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hcr := symEvalContGen_subst_nc reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
        himp_uniq htp_uniq htp_nodup hrest k_rest hlen
        (fun q hq => her₀ q (List.mem_cons_of_mem _ hq)) hvalid hst
      refine ⟨by simp [synthSymEvalContGenITree, hcr.1], ?_⟩
      exact LLBCSharp.SymEvalContITree.consNonUnit hne hcr.2

end

/-! ## Section 3: Top-Level Flat Assembly with Nested-Inner Callees -/

theorem borrowChecksSem_of_genDeriv_flat_nc_with {E : Effect}
    {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl}
    (reorgHint : ReorgHint gfd.tyParams) (relHint : RelHint gfd.tyParams)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (hwf : FunDeclFlatSubstWF gfd θ)
    (d : GenDeriv gprog gexterns gfd)
    (finalHint : FinalHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of)
    (hvalid : symEvalStmtGen_valid_nc reorgHint relHint prog gfd.regions θ d.hevalOf)
    (hexit_v : GenDerivFlatExitValid finalHint θ d.hinitOf d.hexitOf)
    (hsplit_taint : SymEvalStmtGenSplitTaintOk θ [] false d.hevalOf := by
      dsimp only [GenDeriv.hevalOf, SymEvalStmtGenSplitTaintOk, SymEvalContGenSplitTaintOk]
      repeat' apply And.intro
      all_goals first
        | exact True.intro
        | (intro h; (conv at h => lhs; whnf); cases h)
        | (intro _; constructor
           · intro hf; cases hf
           · intro _ A hA t hfind; decide))
    (finalPanicHint : FinalPanicHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of := fun _ => none)
    (hexit_panic_v : GenDerivFlatPanicExitValid finalPanicHint θ d.hinitOf d.hexitOf := by
      substTopAutoPanicExitValid) :
    LLBCSharp.BorrowChecksSem prog fnEnv (substGFunDecl θ gfd).toSymbolicFunDecl
      (synthGenFnSemFlat reorgHint relHint prog fnEnv θ d finalHint finalPanicHint) := by
  obtain ⟨hval, hnd_id, himp, himp_none, himp_fn, himp_uniq, hflatTvar,
    hparamTvars, hretTvars, hparamExp, hretExp, hparamNoMut, hretNoMut,
    hparamAdt, hretAdt, hout, htpOut, hnoStaticReg, htpOutlStatic,
    hparamShape, hlocalShape, hretShape, hbodyShape⟩ := hwf
  have himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true := by
    intro tp htp hnb
    obtain ⟨r_tp, hr⟩ := himp tp htp hnb
    simp [hr]
  have htp_uniq := implicitRegion_eq_of_id_nodup_nc hnd_id
  have himp_uniq_r : ∀ tp₁ ∈ gfd.tyParams, ∀ tp₂ ∈ gfd.tyParams, ∀ r,
      tp₁.implicitRegion = some r → tp₂.implicitRegion = some r → tp₁.id = tp₂.id := by
    intro tp₁ htp₁ tp₂ htp₂ r hr₁ hr₂
    exact Classical.byContradiction fun hne =>
      himp_uniq tp₂ htp₂ tp₁ htp₁ hne (by simp [hr₂]) (hr₁.trans hr₂.symm)
  rcases d with ⟨hinit, heval, hexit⟩
  rename_i absIds A_ext P_ext M_ext paramVals Ω₀ S
  dsimp only [GenDeriv.absIdsOf, GenDeriv.A_extOf, GenDeriv.P_extOf, GenDeriv.M_extOf,
    GenDeriv.paramValsOf, GenDeriv.Ω₀Of, GenDeriv.SOf, GenDeriv.hinitOf,
    GenDeriv.hevalOf, GenDeriv.hexitOf] at finalHint finalPanicHint hvalid hexit_v hexit_panic_v hsplit_taint ⊢
  have hinit_extract := hinit
  cases hinit_extract with
  | @mk _ _ _ _ _ _ _ hlenAbs _ _ _ _ hnodupRegs hext _ _ _ _ _ _ _ hnoImpStatic _ _ =>
  let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
  let absIds_c := SubstInitFinal.flatAbsIds gfd θ absIds (SubstInitFinal.initMainImpIdsOf hinit)
  let A_ext_c := _root_.LeanDev.LLBCSharp.Generic.lowerFlatAbsMap false (fun _ => 0) gfd.tyParams θ A_ext M_ext
  let paramVals_c := paramVals.map (substGVal θ)
  let Ω₀_c := substGState gfd.tyParams θ Ω₀
  let S_c := S.map fun p => (p.1, substGState gfd.tyParams θ p.2)
  let K_c : List (LLBCSharp.ContITree E (LLBCSharp.FnOutcome E)) :=
    synthExitContsFlat finalHint θ hinit hexit finalPanicHint
  let e_body := synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ heval K_c
  have hlenK : K_c.length = S.length := by simp [K_c, synthExitContsFlat]
  have hlen_c : S_c.length = K_c.length := by simp [S_c, hlenK]
  have hinit_c : LLBCSharp.InitSym fd absIds_c A_ext_c paramVals_c Ω₀_c :=
    initSymGen_subst_flat false (fun _ => 0) gfd θ hinit
      hval hnd_id himp_none himp_complete hflatTvar hparamTvars hretTvars hparamExp hretExp
      hparamNoMut hretNoMut hparamAdt hout htpOut (fun h => by cases h) (fun h => by cases h)
  have her₀ := initSymGen_erasedAbsEmptyVals (θ := θ) hinit
  have heval_c : LLBCSharp.SymEvalStmtITree prog fnEnv Ω₀_c fd.body S_c K_c e_body :=
    symEvalStmtGen_subst_nc reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn
      himp_uniq htp_uniq hnd_id heval K_c hlenK her₀ hvalid hsplit_taint
  have hstaticWF : fd.regionsStaticWF = true :=
    SubstInitFinal.regionsStaticWF_substGFunDecl gfd θ hval hnoStaticReg (by simp [hout])
      htpOutlStatic hparamTvars hretTvars hparamExp hretExp
      hparamShape hlocalShape hretShape hbodyShape
  have hni : fd.nestedInnerRegions = [] :=
    (SubstInitFinal.nestedInnerRegions_substGFunDecl_eq_nil gfd θ hval
      hparamTvars hretTvars hparamNoMut hretNoMut).1
  have hout_c : fd.outlives = [] :=
    SubstInitFinal.outlives_substGFunDecl_eq_nil gfd θ hval hout htpOut
  have hno_active_outer : ∀ q ∈ gfd.implicitRegions,
      (LLBCSharp.toSymbolicTy (θ q.1.id)).hasBorrows = true → gfd.outerRegionsOfImplicit q.2 = [] := by
    intro ⟨tp, r_tp⟩ hq hbor
    obtain ⟨tp', htp', hmap⟩ := List.mem_filterMap.mp hq
    cases hnb : tp'.noBorrows
    · simp only [hnb, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hmap
      obtain ⟨r', hr', heq⟩ := hmap
      cases heq
      exact SubstInitFinal.outerRegionsOfImplicit_eq_nil_of_hasBorrows hval hnd_id himp_uniq_r
        himp_none hnodupRegs hnoImpStatic hparamTvars hretTvars hparamExp hretExp
        hparamNoMut hretNoMut htp' hr' hbor
    · simp [hnb] at hmap
  refine ⟨absIds_c, A_ext_c, paramVals_c, Ω₀_c, S_c, K_c, e_body,
    hinit_c, heval_c, hlen_c, hstaticWF, ?_, ?_, hni⟩
  · intro _; rfl
  · intro i hi
    have hi_S : i < S.length := by simpa [S_c] using hi
    have hS_get : S_c[i]'hi = ((S[i]'hi_S).1, substGState gfd.tyParams θ (S[i]'hi_S).2) := by
      simp [S_c]
    have her_exit := symEvalStmtGen_erasedAbsEmptyVals_nc reorgHint relHint prog θ hval himp
      himp_none himp_uniq htp_uniq heval her₀ hvalid (S[i]'hi_S) (List.getElem_mem hi_S)
    rcases hexit (S[i]'hi_S) (List.getElem_mem hi_S) with ⟨_, hpan, _⟩ | ⟨_, hret, _⟩
    · left
      let wp := pickFinalPanic finalPanicHint hexit (List.getElem_mem hi_S) hpan
      have hfin_p := SubstPanicCore.substFinalSymPanic_flat gfd θ wp.2 hlenAbs hnodupRegs
        hval hnd_id himp_none himp_complete false (fun _ => 0) hext hni hout_c hno_active_outer
        Ω₀_c (substGState gfd.tyParams θ (S[i]'hi_S).2)
      have hv_pan := hexit_panic_v (S[i]'hi_S) (List.getElem_mem hi_S) hpan
      have habs_p_eq :
          SubstPanicCore.flatAbsIds gfd θ absIds (finalPanicMainImpIdsOf wp.2) = absIds_c :=
        congrArg (SubstInitFinal.flatAbsIds gfd θ absIds) hv_pan.1
      dsimp only at hfin_p
      rw [habs_p_eq] at hfin_p
      have hsr_p := stateRelGen_subst hval himp_uniq
        (fun keptIds v' As' hta hexp hdist =>
          toAbsGen_subst hval himp himp_fn himp_uniq keptIds hta hexp hdist)
        (fun keptIds B₀ B₁ B B₀' B₁' B' hm h0 h1 hB hreg hnr =>
          mergeAbsGen_subst hval keptIds hm h0 h1 hB hreg hnr)
        (finalPanicSymRelOf wp.2) her_exit hv_pan.2
        (LLBCSharp.finalContPanicITree (E := E) fd absIds_c)
      refine ⟨substGState gfd.tyParams θ (S[i]'hi_S).2, substGState gfd.tyParams θ wp.1, ?_, hfin_p, ?_⟩
      · rw [hS_get, hpan]
      · have hk0 : K_c[i]'(by omega) = (S.attach.map fun ⟨p, hp⟩ =>
            match h : p.1 with
            | .ret =>
              let w := pickFinalRet finalHint hexit hp h
              synthStateRelGenITree false (fun _ => 0) gfd.tyParams θ (finalSymRelOf w.2)
                (LLBCSharp.finalContITree fd absIds_c)
            | .panic =>
              let wp := pickFinalPanic finalPanicHint hexit hp h
              synthStateRelGenITree false (fun _ => 0) gfd.tyParams θ (finalPanicSymRelOf wp.2)
                (LLBCSharp.finalContPanicITree fd absIds_c)
            | _ => fun _ => ITree.ub)[i]'(by simp [hi_S]) := rfl
        rw [hk0, List.getElem_map, List.getElem_attach]
        dsimp only
        split
        · next hret' => cases hpan.symm.trans hret'
        · exact hsr_p
        · next _ hne => exact absurd hpan hne
    · right
      let w := pickFinalRet finalHint hexit (List.getElem_mem hi_S) hret
      have hfin_c := finalSymGen_subst_flat false (fun _ => 0) gfd θ
        w.2 hlenAbs hnodupRegs hext hval hnd_id himp_none himp_complete hflatTvar
        hparamTvars hretTvars hparamExp hretExp hparamNoMut hretNoMut hretAdt hout htpOut
        (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
      have hv_ex := hexit_v (S[i]'hi_S) (List.getElem_mem hi_S) hret
      have habs_eq :
          SubstInitFinal.flatAbsIds gfd θ absIds (SubstInitFinal.finalMainImpIdsOf w.2) = absIds_c :=
        congrArg (SubstInitFinal.flatAbsIds gfd θ absIds) hv_ex.1
      rw [habs_eq] at hfin_c
      have hsr := stateRelGen_subst hval himp_uniq
        (fun keptIds v' As' hta hexp hdist =>
          toAbsGen_subst hval himp himp_fn himp_uniq keptIds hta hexp hdist)
        (fun keptIds B₀ B₁ B B₀' B₁' B' hm h0 h1 hB hreg hnr =>
          mergeAbsGen_subst hval keptIds hm h0 h1 hB hreg hnr)
        (finalSymRelOf w.2) her_exit hv_ex.2 (LLBCSharp.finalContITree (E := E) fd absIds_c)
      refine ⟨substGState gfd.tyParams θ (S[i]'hi_S).2, substGState gfd.tyParams θ w.1, ?_, hfin_c, ?_⟩
      · rw [hS_get, hret]
      · have hk0 : K_c[i]'(by omega) = (S.attach.map fun ⟨p, hp⟩ =>
            match h : p.1 with
            | .ret =>
              let w := pickFinalRet finalHint hexit hp h
              synthStateRelGenITree false (fun _ => 0) gfd.tyParams θ (finalSymRelOf w.2)
                (LLBCSharp.finalContITree fd absIds_c)
            | .panic =>
              let wp := pickFinalPanic finalPanicHint hexit hp h
              synthStateRelGenITree false (fun _ => 0) gfd.tyParams θ (finalPanicSymRelOf wp.2)
                (LLBCSharp.finalContPanicITree fd absIds_c)
            | _ => fun _ => ITree.ub)[i]'(by simp [hi_S]) := rfl
        rw [hk0, List.getElem_map, List.getElem_attach]
        dsimp only
        split
        · exact hsr
        · next hpan' => cases hret.symm.trans hpan'
        · next hne _ => exact absurd hret hne

theorem borrowChecksSafeNested_of_genDeriv_flat_nc_with {E : Effect}
    {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl}
    (reorgHint : ReorgHint gfd.tyParams) (relHint : RelHint gfd.tyParams)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (hwf : FunDeclFlatSubstWF gfd θ)
    (d : GenDeriv gprog gexterns gfd)
    (finalHint : FinalHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of)
    (hvalid : symEvalStmtGen_valid_nc reorgHint relHint prog gfd.regions θ d.hevalOf)
    (hexit_v : GenDerivFlatExitValid finalHint θ d.hinitOf d.hexitOf)
    (hsplit_taint : SymEvalStmtGenSplitTaintOk θ [] false d.hevalOf := by
      dsimp only [GenDeriv.hevalOf, SymEvalStmtGenSplitTaintOk, SymEvalContGenSplitTaintOk]
      repeat' apply And.intro
      all_goals first
        | exact True.intro
        | (intro h; (conv at h => lhs; whnf); cases h)
        | (intro _; constructor
           · intro hf; cases hf
           · intro _ A hA t hfind; decide))
    (finalPanicHint : FinalPanicHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of := fun _ => none)
    (hexit_panic_v : GenDerivFlatPanicExitValid finalPanicHint θ d.hinitOf d.hexitOf := by
      substTopAutoPanicExitValid) :
    LeanDev.BorrowChecksSafeNested prog fnEnv (substGFunDecl θ gfd).toSymbolicFunDecl
      (synthGenFnSemFlat reorgHint relHint prog fnEnv θ d finalHint finalPanicHint) :=
  LeanDev.borrowChecksSafeNested_of_flat_compiled
    (borrowChecksSem_of_genDeriv_flat_nc_with reorgHint relHint prog fnEnv θ
      hwf d finalHint hvalid hexit_v hsplit_taint finalPanicHint hexit_panic_v)

end LeanDev.LLBCSharp.Generic
