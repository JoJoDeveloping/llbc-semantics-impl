import LeanDev.LLBCSharp.Generic.SubstInitFinalDagFanoutAbs

/-!
# Top-Level Generic `InitSymGen` → `InitSymDag` & `FinalSymGen` → `FinalSymDag` Fan-Out Lowering

Assembles the final top-level Stage 3b-3 Wave 2 Track 2A theorems lowering open generic
`InitSymGen` and `FinalSymGen` derivations under `ValidTySubstMulti` (`substGStateFanout`)
to concrete Stage 2b `LLBCSharp.InitSymDag` and `LLBCSharp.FinalSymDag` derivations, along with
`fanoutDagAllAbsIds_nodup` and `remSlotTys*` helpers.
-/

namespace LeanDev.LLBCSharp.Generic

open LLBCSharp

namespace SubstInitFinalDagFanout

/-! ## Section 1: Projections & Pure Helpers -/

/-- Extract `pipeIds` from an `InitSymGen` derivation. -/
def initPipeIdsOf {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj} {paramVals : List GVal} {Ω₀ : GState} :
    InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀ → List LLBCSharp.AbsId
  | .mk (pipeIds := pids) .. => pids

/-- Extract `mainImpIds` from an `InitSymGen` derivation. -/
def initMainImpIdsOf {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj} {paramVals : List GVal} {Ω₀ : GState} :
    InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀ → List LLBCSharp.AbsId
  | .mk (mainImpIds := mids) .. => mids

/-- Extract `mainImpIds` from a `FinalSymGen` derivation. -/
def finalMainImpIdsOf {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj} {Ω₀ Ω' Ω₁ : GState} :
    FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁ → List LLBCSharp.AbsId
  | .mk (mainImpIds := mids) .. => mids

/-- Extract `pipeIds` from a `FinalSymGen` derivation. -/
def finalPipeIdsOf {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj} {Ω₀ Ω' Ω₁ : GState} :
    FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁ → List LLBCSharp.AbsId
  | .mk (pipeIds := pids) .. => pids

/-- Extract `impLinks` from a `FinalSymGen` derivation. -/
def finalImpLinksOf {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj} {Ω₀ Ω' Ω₁ : GState} :
    FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁ →
      (LLBC.RegionVar → List GInternalLink)
  | .mk (impLinks := ls) .. => ls

private theorem taintAllNoPureShr_get? (b : Bool) (S : LLBCSharp.State) (id : LLBCSharp.Ident) :
    (taintAllNoPureShr b S) id = S id := by
  cases b <;> rfl

private theorem onlyAtRegions_append {regs : List LLBC.RegionVar}
    {A₀ A₁ : LLBC.RegionVar → List GVal × List GAbsProj}
    (h₀ : OnlyAtRegions regs A₀) (h₁ : OnlyAtRegions regs A₁) :
    OnlyAtRegions regs (fun r => ((A₀ r).1 ++ (A₁ r).1, (A₀ r).2 ++ (A₁ r).2)) := by
  intro r hr
  dsimp only
  rw [h₀ r hr, h₁ r hr]; rfl

private theorem projAtImplicit_append {tps : List TyParamDecl}
    {P₀ P₁ : LLBC.RegionVar → List GAbsProj}
    (h₀ : ProjAtImplicit tps P₀) (h₁ : ProjAtImplicit tps P₁) :
    ProjAtImplicit tps (fun r => P₀ r ++ P₁ r) := by
  intro r p hp
  rcases List.mem_append.mp hp with hp₀ | hp₁
  · exact h₀ r p hp₀
  · exact h₁ r p hp₁

theorem dataTy_substGInternalLink_isSome_of_gLinkLLBCTy? {θ : TySubst} {c : LLBC.RegionVar}
    {l : GInternalLink} (h : (gLinkLLBCTy? θ c l).isSome = true) :
    ((substGInternalLink θ l).dataTy c).isSome = true := by
  cases l with
  | mutLoan _ _ => rfl
  | symProj _ τ => exact giveBackDataTy?_isSome_of_giveBackLLBCTy?_isSome [c] h

theorem hasSelfNestedMutDagTys_eq_hasSelfNestedMut (fd : LLBCSharp.FunDecl) :
    LLBCSharp.hasSelfNestedMutDagTys (fd.params.map Prod.snd) fd.retTy =
      LLBCSharp.hasSelfNestedMut fd.params fd.retTy := by
  simp only [LLBCSharp.hasSelfNestedMutDagTys, LLBCSharp.hasSelfNestedMut, List.any_map]
  rfl

theorem substGFunDecl_regions (θ : TySubst) (gfd : GFunDecl) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.regions =
      instRegions gfd.tyParams gfd.regions θ := rfl

theorem substGFunDecl_params (θ : TySubst) (gfd : GFunDecl) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.params =
      gfd.params.map (fun (x, τ) => (x, substGTySym θ τ)) := by
  simp [substGFunDecl, SafeFunDecl.toSymbolicFunDecl, LLBCSharp.toSymbolicFunDecl,
    LLBCSharp.toSymbolicVarTy, List.map_map, Function.comp_def, substGTySym]

theorem substGFunDecl_locals (θ : TySubst) (gfd : GFunDecl) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.locals =
      gfd.locals.map (fun (x, τ) => (x, substGTySym θ τ)) := by
  simp [substGFunDecl, SafeFunDecl.toSymbolicFunDecl, LLBCSharp.toSymbolicFunDecl,
    LLBCSharp.toSymbolicVarTy, List.map_map, Function.comp_def, substGTySym]

theorem substGFunDecl_outlives (θ : TySubst) (gfd : GFunDecl) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.outlives =
      instOutlives gfd.tyParams gfd.outlives θ := rfl

private theorem containsRegion_of_giveBackLLBCTy?_isSome (c : LLBC.RegionVar) :
    ∀ {τ : LLBC.Ty},
      (giveBackLLBCTy? [c] τ).isSome = true →
      (LLBCSharp.toSymbolicTy τ).containsRegion c = true
  | .bool, h | .int, h | .unit, h | .rawPtr _, h
  | .unsafeCell _, h | .ref _ _, h | .sum _ _, h | .adt _, h => by
    simp [giveBackLLBCTy?] at h
  | .refMut ρ τ_in, h => by
    dsimp only [giveBackLLBCTy?] at h
    by_cases hc : [c].contains ρ = true
    · have hrc : ρ = c := List.mem_singleton.mp (List.contains_iff_mem.mp hc)
      subst hrc
      simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.containsRegion]
    · have hcf : [c].contains ρ = false := Bool.eq_false_iff.mpr hc
      rw [hcf] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      have ih := containsRegion_of_giveBackLLBCTy?_isSome c h
      simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.containsRegion, ih]
  | .pair τ₀ τ₁, h => by
    dsimp only [giveBackLLBCTy?] at h
    cases hg0 : giveBackLLBCTy? [c] τ₀ <;> cases hg1 : giveBackLLBCTy? [c] τ₁ <;>
      simp only [hg0, hg1] at h
    · cases h
    · have ih := containsRegion_of_giveBackLLBCTy?_isSome c (by rw [hg1]; rfl)
      simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.containsRegion, ih]
    · have ih := containsRegion_of_giveBackLLBCTy?_isSome c (by rw [hg0]; rfl)
      simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.containsRegion, ih]
    · have ih := containsRegion_of_giveBackLLBCTy?_isSome c (by rw [hg0]; rfl)
      simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.containsRegion, ih]

private theorem substGStateFanoutWith_bindVars (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst) :
    ∀ (ps : List (LLBC.Var × GVal)) (Ω : GState) (S : LLBCSharp.State),
      substGStateFanoutWith expandRefMut loanOf tps θ Ω = S →
      substGStateFanoutWith expandRefMut loanOf tps θ (Ω.bindVars ps) =
        S.bindVars (ps.map (fun (x, v) => (x, substGValWith expandRefMut loanOf θ v)))
  | [], _, _, h => h
  | (x, v) :: rest, Ω, S, h => by
    dsimp only [GState.bindVars, List.map_cons, LLBCSharp.State.bindVars]
    apply substGStateFanoutWith_bindVars expandRefMut loanOf tps θ rest
    rw [substGStateFanoutWith_setIdent, h]

private theorem substGStateFanoutWith_bindBotVars (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst) :
    ∀ (ps : List (LLBC.Var × GTy)) (Ω : GState) (S : LLBCSharp.State),
      substGStateFanoutWith expandRefMut loanOf tps θ Ω = S →
      substGStateFanoutWith expandRefMut loanOf tps θ (Ω.bindBotVars ps) =
        S.bindBotVars (ps.map (fun (x, τ) => (x, substGTySym θ τ)))
  | [], _, _, h => h
  | (x, τ) :: rest, Ω, S, h => by
    dsimp only [GState.bindBotVars, List.map_cons, LLBCSharp.State.bindBotVars]
    apply substGStateFanoutWith_bindBotVars expandRefMut loanOf tps θ rest
    rw [substGStateFanoutWith_setIdent, h]
    rfl

private theorem substGStateFanoutWith_initSymState
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (b : Bool) (gfd : GFunDecl) (θ : TySubst)
    (paramVals : List GVal) (A_in : List GRegionAbs) (A_in_c : List LLBCSharp.RegionAbs)
    (habs : (taintAllNoPureShr b { LLBCSharp.State.empty with
        abs := substGAbsListFanout expandRefMut loanOf gfd.tyParams θ A_in }).abs = A_in_c) :
    taintAllNoPureShr b (substGStateFanoutWith expandRefMut loanOf gfd.tyParams θ
      ((((GState.mk [] [] 0 0 0).bindVars ((gfd.params.map Prod.fst).zip paramVals)).bindBotVars
        gfd.locals).setIdent (.var gfd.retVar) (.bot gfd.retTy) |>.pushAbsList A_in)) =
      (substGFunDecl θ gfd).toSymbolicFunDecl.initSymState
        (paramVals.map (substGValWith expandRefMut loanOf θ)) A_in_c := by
  let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
  have hzip : (fd.params.map Prod.fst).zip (paramVals.map (substGValWith expandRefMut loanOf θ)) =
      ((gfd.params.map Prod.fst).zip paramVals).map
        (fun (x, v) => (x, substGValWith expandRefMut loanOf θ v)) := by
    have hp : fd.params.map Prod.fst = gfd.params.map Prod.fst := by
      simp [fd, substGFunDecl, SafeFunDecl.toSymbolicFunDecl, LLBCSharp.toSymbolicFunDecl,
        LLBCSharp.toSymbolicVarTy, List.map_map, Function.comp_def]
    rw [hp]
    clear hp habs
    induction gfd.params.map Prod.fst generalizing paramVals with
    | nil => simp
    | cons x xs ih =>
      cases paramVals with
      | nil => simp
      | cons v vs => simp [ih vs]
  have hloc : fd.locals = gfd.locals.map (fun (x, τ) => (x, substGTySym θ τ)) :=
    substGFunDecl_locals θ gfd
  have hempty : substGStateFanoutWith expandRefMut loanOf gfd.tyParams θ (GState.mk [] [] 0 0 0) =
      LLBCSharp.State.empty := by
    apply LLBCSharp.State.ext
    · intro id
      rw [substGStateFanoutWith_lookupIdent?]
      rfl
    · rfl
  have hb1 := substGStateFanoutWith_bindVars expandRefMut loanOf gfd.tyParams θ
    ((gfd.params.map Prod.fst).zip paramVals) (GState.mk [] [] 0 0 0) LLBCSharp.State.empty hempty
  have hb2 := substGStateFanoutWith_bindBotVars expandRefMut loanOf gfd.tyParams θ gfd.locals
    _ _ hb1
  have hset := substGStateFanoutWith_setIdent expandRefMut loanOf gfd.tyParams θ
    ((((GState.mk [] [] 0 0 0).bindVars ((gfd.params.map Prod.fst).zip paramVals)).bindBotVars
      gfd.locals)) (.var gfd.retVar) (.bot gfd.retTy)
  rw [hb2] at hset
  apply LLBCSharp.State.ext
  · intro id
    rw [taintAllNoPureShr_get?]
    have henv_push : ∀ Ω' : GState, (substGStateFanoutWith expandRefMut loanOf gfd.tyParams θ
        (Ω'.pushAbsList A_in)).env = (substGStateFanoutWith expandRefMut loanOf gfd.tyParams θ Ω').env :=
      fun _ => rfl
    change Iris.Std.PartialMap.get? (M := LLBCSharp.StateF)
      (substGStateFanoutWith expandRefMut loanOf gfd.tyParams θ
        (((({ } : GState).bindVars ((gfd.params.map Prod.fst).zip paramVals)).bindBotVars gfd.locals).setIdent
          (LLBCSharp.Ident.var gfd.retVar) (GVal.bot gfd.retTy) |>.pushAbsList A_in)).env id = _
    rw [henv_push, hset]
    dsimp only [LLBCSharp.FunDecl.initSymState, LLBCSharp.State.pushAbsList_apply]
    rw [hzip, hloc]
    rfl
  · have habs_nil : ∀ (Ω : GState), Ω.abs = [] →
        (substGStateFanoutWith expandRefMut loanOf gfd.tyParams θ (Ω.pushAbsList A_in)).abs =
          substGAbsListFanout expandRefMut loanOf gfd.tyParams θ A_in := by
      intro Ω hΩ; simp [substGStateFanoutWith, GState.pushAbsList, hΩ]
    have hbase_abs : ((((GState.mk [] [] 0 0 0).bindVars
        ((gfd.params.map Prod.fst).zip paramVals)).bindBotVars gfd.locals).setIdent
        (.var gfd.retVar) (.bot gfd.retTy)).abs = [] := by
      have h1 : ∀ (ps : List (LLBC.Var × GVal)) (Ω : GState), Ω.abs = [] → (Ω.bindVars ps).abs = [] := by
        intro ps; induction ps <;> intro Ω h <;> simp_all [GState.bindVars, GState.setIdent]
      have h2 : ∀ (ps : List (LLBC.Var × GTy)) (Ω : GState), Ω.abs = [] → (Ω.bindBotVars ps).abs = [] := by
        intro ps; induction ps <;> intro Ω h <;> simp_all [GState.bindBotVars, GState.setIdent]
      exact h2 _ _ (h1 _ _ rfl)
    have hpush := habs_nil _ hbase_abs
    rw [LLBCSharp.FunDecl.initSymState_abs]
    rw [taintAllNoPureShr_abs]
    rw [taintAllNoPureShr_abs] at habs
    rw [hpush]; exact habs

theorem substGStateFanoutWith_finalSymState
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (b : Bool) (gfd : GFunDecl) (θ : TySubst)
    (v_out : GVal) (A_sig : List GRegionAbs) (A_sig_c : List LLBCSharp.RegionAbs)
    (habs : (taintAllNoPureShr b { LLBCSharp.State.empty with
        abs := substGAbsListFanout expandRefMut loanOf gfd.tyParams θ A_sig }).abs = A_sig_c) :
    taintAllNoPureShr b (substGStateFanoutWith expandRefMut loanOf gfd.tyParams θ
      ((((GState.mk [] [] 0 0 0).bindBotVars gfd.params).bindBotVars
        gfd.locals).setIdent (.var gfd.retVar) v_out |>.pushAbsList A_sig)) =
      (substGFunDecl θ gfd).toSymbolicFunDecl.finalSymState
        (substGValWith expandRefMut loanOf θ v_out) A_sig_c := by
  let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
  have hpar : fd.params = gfd.params.map (fun (x, τ) => (x, substGTySym θ τ)) :=
    substGFunDecl_params θ gfd
  have hloc : fd.locals = gfd.locals.map (fun (x, τ) => (x, substGTySym θ τ)) :=
    substGFunDecl_locals θ gfd
  have hempty : substGStateFanoutWith expandRefMut loanOf gfd.tyParams θ (GState.mk [] [] 0 0 0) =
      LLBCSharp.State.empty := by
    apply LLBCSharp.State.ext
    · intro id
      rw [substGStateFanoutWith_lookupIdent?]
      rfl
    · rfl
  have hb1 := substGStateFanoutWith_bindBotVars expandRefMut loanOf gfd.tyParams θ
    gfd.params (GState.mk [] [] 0 0 0) LLBCSharp.State.empty hempty
  have hb2 := substGStateFanoutWith_bindBotVars expandRefMut loanOf gfd.tyParams θ
    gfd.locals _ _ hb1
  have hset := substGStateFanoutWith_setIdent expandRefMut loanOf gfd.tyParams θ
    ((((GState.mk [] [] 0 0 0).bindBotVars gfd.params).bindBotVars gfd.locals))
    (.var gfd.retVar) v_out
  rw [hb2] at hset
  apply LLBCSharp.State.ext
  · intro id
    rw [taintAllNoPureShr_get?]
    have henv_push : ∀ Ω' : GState, (substGStateFanoutWith expandRefMut loanOf gfd.tyParams θ
        (Ω'.pushAbsList A_sig)).env = (substGStateFanoutWith expandRefMut loanOf gfd.tyParams θ Ω').env :=
      fun _ => rfl
    change Iris.Std.PartialMap.get? (M := LLBCSharp.StateF)
      (substGStateFanoutWith expandRefMut loanOf gfd.tyParams θ
        (((({ } : GState).bindBotVars gfd.params).bindBotVars gfd.locals).setIdent
          (LLBCSharp.Ident.var gfd.retVar) v_out |>.pushAbsList A_sig)).env id = _
    rw [henv_push, hset]
    dsimp only [LLBCSharp.FunDecl.finalSymState, LLBCSharp.State.pushAbsList_apply]
    rw [hpar, hloc]
    rfl
  · have habs_nil : ∀ (Ω : GState), Ω.abs = [] →
        (substGStateFanoutWith expandRefMut loanOf gfd.tyParams θ (Ω.pushAbsList A_sig)).abs =
          substGAbsListFanout expandRefMut loanOf gfd.tyParams θ A_sig := by
      intro Ω hΩ; simp [substGStateFanoutWith, GState.pushAbsList, hΩ]
    have hbase_abs : ((((GState.mk [] [] 0 0 0).bindBotVars gfd.params).bindBotVars gfd.locals).setIdent
        (.var gfd.retVar) v_out).abs = [] := by
      have h2 : ∀ (ps : List (LLBC.Var × GTy)) (Ω : GState), Ω.abs = [] → (Ω.bindBotVars ps).abs = [] := by
        intro ps; induction ps <;> intro Ω h <;> simp_all [GState.bindBotVars, GState.setIdent]
      exact h2 _ _ (h2 _ _ rfl)
    have hpush := habs_nil _ hbase_abs
    have hfin_abs : (fd.finalSymState (substGValWith expandRefMut loanOf θ v_out) A_sig_c).abs = A_sig_c := by
      simp [LLBCSharp.FunDecl.finalSymState, LLBCSharp.State.pushAbsList]
    rw [hfin_abs, taintAllNoPureShr_abs]
    rw [taintAllNoPureShr_abs] at habs
    rw [hpush]; exact habs

private theorem map_substGVal_any_containsSym (θ : TySubst) (σ : LLBCSharp.SymId) (vs : List GVal) :
    ((vs.map (substGVal θ)).any (LLBCSharp.Val.containsSym σ)) = vs.any (GVal.containsSym σ) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons, List.any_cons, ih]
    dsimp only [substGVal]
    rw [substGValWith_containsSym false (fun _ => 0) θ σ v]

private theorem map_substGVal_any_containsLoan (θ : TySubst) (ℓ : LLBC.Loan) (vs : List GVal) :
    ((vs.map (substGVal θ)).any (LLBCSharp.Val.containsLoan ℓ)) = vs.any (GVal.containsLoan ℓ) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons, List.any_cons, ih]
    rw [substGVal_containsLoan θ ℓ v]

theorem mutBeforeSymProjDag_substGInternalLink_multi {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ) :
    ∀ {ls : List GInternalLink},
      GInternalLink.mutBeforeSymProjGen tps ls = true →
      LLBCSharp.InternalLink.mutBeforeSymProjDag
        (ls.map (substGInternalLink θ)) = true
  | [], _ => rfl
  | .mutLoan ℓ τ :: rest, hord => by
    simp only [GInternalLink.mutBeforeSymProjGen, Bool.and_eq_true, Bool.not_eq_true'] at hord
    have hb : (substGTySym θ τ).hasBorrows = false :=
      substGTySym_hasBorrows_false_multi hval hord.1
    have ih := mutBeforeSymProjDag_substGInternalLink_multi hval hord.2
    simp only [List.map_cons, substGInternalLink,
      LLBCSharp.InternalLink.mutBeforeSymProjDag, hb, Bool.not_false, Bool.true_or,
      Bool.true_and]
    exact ih
  | .symProj σ τ :: rest, hord => by
    simp only [GInternalLink.mutBeforeSymProjGen, List.all_eq_true] at hord
    simp only [List.map_cons, substGInternalLink,
      LLBCSharp.InternalLink.mutBeforeSymProjDag, List.all_eq_true, List.mem_map]
    rintro l' ⟨l, hl, rfl⟩
    have hlo := hord l hl
    cases l with
    | mutLoan _ _ => cases hlo
    | symProj _ _ => rfl

private theorem substGAbsProjAt?_preserves_isPendingProjLoans
    (tps : List TyParamDecl) (θ : TySubst) (ρ : LLBC.RegionVar)
    {p : GAbsProj} {q : LLBCSharp.AbsProj}
    (h : substGAbsProjAt? tps θ ρ p = some q) :
    q.isPendingProjLoans = p.isPendingProjLoans := by
  cases p with
  | projLoans _ _ _ =>
    dsimp only [substGAbsProjAt?] at h; split at h <;> cases h; rfl
  | projBorrows _ _ _ =>
    dsimp only [substGAbsProjAt?] at h; split at h <;> cases h; rfl
  | pendingProjLoans _ _ _ =>
    dsimp only [substGAbsProjAt?] at h; split at h <;> cases h; rfl
  | pendingProjBorrows _ _ _ =>
    dsimp only [substGAbsProjAt?] at h; split at h <;> cases h; rfl

theorem filter_isPendingProjLoans_filterMap_substGAbsProjAt?
    (tps : List TyParamDecl) (θ : TySubst) (ρ : LLBC.RegionVar) :
    ∀ (ps : List GAbsProj),
      (ps.filterMap (substGAbsProjAt? tps θ ρ)).filter LLBCSharp.AbsProj.isPendingProjLoans =
        (ps.filter GAbsProj.isPendingProjLoans).filterMap (substGAbsProjAt? tps θ ρ)
  | [] => rfl
  | p :: ps => by
    have ih := filter_isPendingProjLoans_filterMap_substGAbsProjAt? tps θ ρ ps
    cases hp : substGAbsProjAt? tps θ ρ p with
    | none =>
      cases hpend : p.isPendingProjLoans <;>
        simp only [List.filterMap_cons, hp, List.filter_cons, hpend] <;>
        simp [hp, ih]
    | some q =>
      have hq := substGAbsProjAt?_preserves_isPendingProjLoans tps θ ρ hp
      cases hpend : p.isPendingProjLoans <;>
        simp only [List.filterMap_cons, hp, List.filter_cons, hpend]
      · have hqf : q.isPendingProjLoans = false := hq.trans hpend
        simp only [hqf, Bool.false_eq_true, ↓reduceIte]; exact ih
      · have hqt : q.isPendingProjLoans = true := hq.trans hpend
        simp only [hqt, ↓reduceIte, List.filterMap_cons, hp]; congr 1

/-! ## Section 2: `fanoutDagAllAbsIds_nodup` & `AbsId` Helpers -/

private theorem nodup_map_fanout_zero {xs : List LLBCSharp.AbsId} (hnd : xs.Nodup) :
    (xs.map (fun aid => fanoutAbsId aid 0)).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih hnd.2⟩
    rintro ⟨y, hy, heq⟩
    exact hnd.1 ((fanoutAbsId_inj heq).1 ▸ hy)

private theorem mem_map_fanout_zero_fst {aid idx : Nat} {xs : List LLBCSharp.AbsId}
    (h : fanoutAbsId aid idx ∈ xs.map (fun a => fanoutAbsId a 0)) : aid ∈ xs := by
  rw [List.mem_map] at h
  rcases h with ⟨a, ha, heq⟩
  exact (fanoutAbsId_inj heq).1 ▸ ha

private theorem nodup_flatMap_fanout_imp (emptyCond : LLBC.RegionVar → Bool)
    (θ : TySubst) :
    ∀ (ids : List LLBCSharp.AbsId) (imps : List (TyParamDecl × LLBC.RegionVar)),
      ids.length = imps.length → ids.Nodup →
      ((ids.zip imps).flatMap fun (aid, (tp, r_tp)) =>
        if emptyCond r_tp then []
        else (List.range (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.length).map
          (fanoutAbsId aid)).Nodup
  | [], [], _, _ => .nil
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | aid :: ids, (tp, r_tp) :: imps, hlen, hnd => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    rw [List.nodup_cons] at hnd
    simp only [List.zip_cons_cons, List.flatMap_cons]
    apply List.nodup_append.mpr
    have hih := nodup_flatMap_fanout_imp emptyCond θ ids imps hlen hnd.2
    cases hcond : emptyCond r_tp
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hhead : ((List.range (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.length).map
          (fanoutAbsId aid)).Nodup := by
        induction (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.length with
        | zero => exact .nil
        | succ n ihn =>
          simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil]
          rw [List.nodup_append]
          refine ⟨ihn, by simp, fun x hx y hy heq => ?_⟩
          simp only [List.mem_singleton] at hy; subst hy
          rw [List.mem_map] at hx
          rcases hx with ⟨k, hk, hkeq⟩
          rw [List.mem_range] at hk
          have := (fanoutAbsId_inj (hkeq.trans heq)).2
          omega
      refine ⟨hhead, hih, fun x hx y hy heq => ?_⟩
      subst heq
      rw [List.mem_map] at hx
      rcases hx with ⟨k, _, rfl⟩
      rw [List.mem_flatMap] at hy
      rcases hy with ⟨⟨aid', ⟨tp', r_tp'⟩⟩, hzip', hmem'⟩
      have haid'_mem : aid' ∈ ids := (List.of_mem_zip hzip').1
      cases hcond' : emptyCond r_tp'
      · simp only [hcond', Bool.false_eq_true, ↓reduceIte, List.mem_map] at hmem'
        rcases hmem' with ⟨k', _, hkeq⟩
        exact hnd.1 ((fanoutAbsId_inj hkeq).1 ▸ haid'_mem)
      · simp [hcond'] at hmem'
    · simp only [↓reduceIte]
      exact ⟨.nil, hih, fun _ h => by cases h⟩

private theorem mem_flatMap_fanout_imp_fst (emptyCond : LLBC.RegionVar → Bool)
    (θ : TySubst) {aid idx : Nat}
    {ids : List LLBCSharp.AbsId} {imps : List (TyParamDecl × LLBC.RegionVar)}
    (h : fanoutAbsId aid idx ∈ (ids.zip imps).flatMap fun (a, (tp, r_tp)) =>
      if emptyCond r_tp then []
      else (List.range (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.length).map (fanoutAbsId a)) :
    aid ∈ ids := by
  rw [List.mem_flatMap] at h
  rcases h with ⟨⟨a, ⟨tp, r_tp⟩⟩, hzip, hm⟩
  cases hcond : emptyCond r_tp
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, List.mem_map] at hm
    rcases hm with ⟨k, _, heq⟩
    exact (fanoutAbsId_inj heq).1 ▸ (List.of_mem_zip hzip).1
  · simp [hcond] at hm

/-- All concrete `AbsId`s produced by fan-out (`fanoutDagAllAbsIds`) are pairwise distinct. -/
theorem fanoutDagAllAbsIds_nodup (gfd : GFunDecl) (θ : TySubst)
    {absIds pipeIds mainImpIds : List LLBCSharp.AbsId}
    (hlenPipe : pipeIds.length = gfd.implicitRegions.length)
    (hlenImp : mainImpIds.length = gfd.implicitRegions.length)
    (hnodupAll : (absIds ++ pipeIds ++ mainImpIds).Nodup) :
    (fanoutDagAllAbsIds gfd θ absIds pipeIds mainImpIds).Nodup := by
  have h1 := List.nodup_append.mp hnodupAll
  have h2 := List.nodup_append.mp h1.1
  have hnd_abs : absIds.Nodup := h2.1
  have hnd_pipe : pipeIds.Nodup := h2.2.1
  have hnd_main : mainImpIds.Nodup := h1.2.1
  have hdisj_ap : ∀ a ∈ absIds, ∀ p ∈ pipeIds, a ≠ p := h2.2.2
  have hdisj_am : ∀ a ∈ absIds, ∀ m ∈ mainImpIds, a ≠ m := fun a ha m hm heq =>
    h1.2.2 a (List.mem_append_left _ ha) m hm heq
  have hdisj_pm : ∀ p ∈ pipeIds, ∀ m ∈ mainImpIds, p ≠ m := fun p hp m hm heq =>
    h1.2.2 p (List.mem_append_right _ hp) m hm heq
  dsimp only [fanoutDagAllAbsIds, fanoutDagAbsIds, fanoutDagPipeIds]
  apply List.nodup_append.mpr
  refine ⟨?_, ?_, ?_⟩
  · apply List.nodup_append.mpr
    have hnd_m := nodup_flatMap_fanout_imp (fun _ => false) θ mainImpIds gfd.implicitRegions hlenImp hnd_main
    dsimp only [Bool.false_eq_true, ↓reduceIte] at hnd_m
    refine ⟨nodup_map_fanout_zero hnd_abs, hnd_m, fun x hx y hy heq => ?_⟩
    subst heq
    rw [List.mem_map] at hx
    rcases hx with ⟨a, ha, rfl⟩
    exact hdisj_am a ha a (mem_flatMap_fanout_imp_fst (fun _ => false) θ hy) rfl
  · exact nodup_flatMap_fanout_imp (fun r_tp => (gfd.outerRegionsOfImplicit r_tp).isEmpty)
      θ pipeIds gfd.implicitRegions hlenPipe hnd_pipe
  · intro x hx y hy heq
    subst heq
    rw [List.mem_flatMap] at hy
    rcases hy with ⟨⟨pid, ⟨tp, r_tp⟩⟩, hzip_p, hm_p⟩
    have hpid_mem : pid ∈ pipeIds := (List.of_mem_zip hzip_p).1
    cases he : (gfd.outerRegionsOfImplicit r_tp).isEmpty
    · simp only [he, Bool.false_eq_true, ↓reduceIte, List.mem_map] at hm_p
      rcases hm_p with ⟨idx, _, rfl⟩
      rcases List.mem_append.mp hx with hxa | hxm
      · exact hdisj_ap pid (mem_map_fanout_zero_fst hxa) pid hpid_mem rfl
      · exact hdisj_pm pid hpid_mem pid (mem_flatMap_fanout_imp_fst (fun _ => false) θ hxm) rfl
    · simp [he] at hm_p

theorem fanoutAbsId_zero_not_mem_fanoutDagAllAbsIds (gfd : GFunDecl) (θ : TySubst)
    {absIds pipeIds mainImpIds : List LLBCSharp.AbsId} {staticId : LLBCSharp.AbsId}
    (hdisj : staticId ∉ absIds ++ pipeIds ++ mainImpIds) :
    fanoutAbsId staticId 0 ∉
      fanoutDagAbsIds gfd θ absIds mainImpIds ++ fanoutDagPipeIds gfd θ pipeIds := by
  intro hm
  dsimp only [fanoutDagAbsIds, fanoutDagPipeIds] at hm
  rcases List.mem_append.mp hm with hmain | hpipe
  · rcases List.mem_append.mp hmain with hexp | himp
    · exact hdisj (List.mem_append_left _ (List.mem_append_left _ (mem_map_fanout_zero_fst hexp)))
    · exact hdisj (List.mem_append_right _ (mem_flatMap_fanout_imp_fst (fun _ => false) θ himp))
  · exact hdisj (List.mem_append_left _ (List.mem_append_right _
      (mem_flatMap_fanout_imp_fst (fun r_tp => (gfd.outerRegionsOfImplicit r_tp).isEmpty) θ hpipe)))

/-- Interleaved concrete `absId` list emitted by `initSymGen_subst_dag_fanout`
    (permutation of `fanoutDagAllAbsIds`). -/
def fanoutDagBuildAbsIds (gfd : GFunDecl) (θ : TySubst)
    (absIds pipeIds mainImpIds : List LLBCSharp.AbsId) : List LLBCSharp.AbsId :=
  absIds.map (fun aid => fanoutAbsId aid 0) ++
  ((pipeIds.zip mainImpIds).zip gfd.implicitRegions).flatMap fun ((pid, mid), (tp, r_tp)) =>
    let n := (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.length
    if (gfd.outerRegionsOfImplicit r_tp).isEmpty then
      (List.range n).map (fanoutAbsId mid)
    else
      (List.range n).flatMap (fun idx => [fanoutAbsId pid idx, fanoutAbsId mid idx])

private theorem zipIdx_map_snd_eq_range (k : Nat) :
    ∀ (xs : List LLBC.RegionVar), (xs.zipIdx k).map Prod.snd = (List.range xs.length).map (fun j => k + j)
  | [] => rfl
  | _ :: xs => by
    simp only [List.zipIdx_cons, List.map_cons, List.length_cons, zipIdx_map_snd_eq_range (k + 1) xs]
    have hr : (List.range (xs.length + 1)).map (fun j => k + j) =
        k :: (List.range xs.length).map (fun j => (k + 1) + j) := by
      generalize xs.length = n
      induction n with
      | zero => rfl
      | succ m ihm =>
        rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, ihm,
          List.range_succ, List.map_append, List.map_cons, List.map_nil]
        simp only [List.cons_append, Nat.add_assoc, Nat.add_comm 1 m]
    rw [hr]

private theorem interleavePairs_map_absId (pid mid : LLBCSharp.AbsId) :
    ∀ (ks : List Nat),
      (interleavePairs (ks.map (fun idx => (fanoutAbsId pid idx)))
          (ks.map (fun idx => (fanoutAbsId mid idx)))) =
        ks.flatMap (fun idx => [fanoutAbsId pid idx, fanoutAbsId mid idx])
  | [] => rfl
  | k :: ks => by
    simp only [List.map_cons, interleavePairs, List.flatMap_cons,
      interleavePairs_map_absId pid mid ks]
    rfl

private theorem substGRegionAbsOne_absId (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (metaList : List FanoutMeta)
    (A : GRegionAbs) (idx : Nat) (regs : List LLBC.RegionVar) (cOpt : Option LLBC.RegionVar) :
    (substGRegionAbsOne expandRefMut loanOf tps θ metaList A idx regs cOpt).absId =
      fanoutAbsId A.absId idx := rfl

private theorem substGRegionAbsFanout?_map_absId (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (metaList : List FanoutMeta) (A : GRegionAbs) :
    (substGRegionAbsFanout? expandRefMut loanOf tps θ metaList A).map LLBCSharp.RegionAbs.absId =
      if A.isErased tps θ then []
      else if A.isFannedOut then
        (List.range (A.fanoutRegions tps θ).length).map (fanoutAbsId A.absId)
      else [fanoutAbsId A.absId 0] := by
  dsimp only [substGRegionAbsFanout?]
  cases A.isErased tps θ
  · cases A.isFannedOut
    · simp [substGRegionAbsOne_absId]
    · simp only [Bool.false_eq_true, ↓reduceIte, List.map_map,
        Function.comp_def, substGRegionAbsOne_absId]
      have hzip := zipIdx_map_snd_eq_range 0 (A.fanoutRegions tps θ)
      have h1 : ((A.fanoutRegions tps θ).zipIdx 0).map (fun x => fanoutAbsId A.absId x.2) =
          ((A.fanoutRegions tps θ).zipIdx 0).map (fanoutAbsId A.absId ∘ Prod.snd) := rfl
      rw [h1, ← List.map_map, hzip, List.map_map]
      simp [Function.comp_def]
  · rfl

private theorem substGAbsListFanoutAux_append_not_fanned_top
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (metaList : List FanoutMeta) :
    ∀ {xs ys : List GRegionAbs},
      (∀ A ∈ xs, A.isFannedOut = false) →
      substGAbsListFanoutAux expandRefMut loanOf tps θ metaList (xs ++ ys) =
        xs.flatMap (substGRegionAbsFanout? expandRefMut loanOf tps θ metaList) ++
        substGAbsListFanoutAux expandRefMut loanOf tps θ metaList ys
  | [], _, _ => rfl
  | x :: xs, ys, hxs => by
    have hx := hxs x List.mem_cons_self
    have htl := substGAbsListFanoutAux_append_not_fanned_top expandRefMut loanOf tps θ metaList
      (fun A hA => hxs A (List.mem_cons_of_mem _ hA)) (ys := ys)
    cases hxy : xs ++ ys with
    | nil =>
      have hxs_nil : xs = [] := (List.append_eq_nil_iff.mp hxy).1
      have hys_nil : ys = [] := (List.append_eq_nil_iff.mp hxy).2
      subst hxs_nil hys_nil
      simp [substGAbsListFanoutAux]
    | cons w ws =>
      have hpair : isFanoutPipeMainPair x w = false := by simp [isFanoutPipeMainPair, hx]
      simp only [List.cons_append, List.flatMap_cons]
      rw [hxy]
      dsimp only [substGAbsListFanoutAux]
      rw [hpair, ← hxy]
      simp only [Bool.false_eq_true, ↓reduceIte, htl, List.append_assoc]

private theorem find?_zip_unique_fst_top {α β : Type} [BEq β] [LawfulBEq β] :
    ∀ {xs : List α} {ys : List β} (hlen : xs.length = ys.length) (_hnd : ys.Nodup)
      {i : Nat} (hi : i < ys.length),
      ((xs.zip ys).find? (fun p => p.2 == ys[i])).map Prod.fst =
        some (xs[i]'(hlen ▸ hi))
  | [], [], _, _, _, hi => by cases hi
  | _ :: _, [], hlen, _, _, _ => by simp at hlen
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | x :: xs, y :: ys, hlen, hnd, 0, _ => by
    simp [List.zip_cons_cons]
  | x :: xs, y :: ys, hlen, hnd, i + 1, hi => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    rw [List.nodup_cons] at hnd
    have hi' : i < ys.length := Nat.lt_of_succ_lt_succ hi
    have hne : (y == ys[i]'hi') = false :=
      beq_false_of_ne (fun h => hnd.1 (h ▸ List.getElem_mem hi'))
    simp only [List.zip_cons_cons, List.find?_cons, List.getElem_cons_succ, hne]
    exact find?_zip_unique_fst_top hlen hnd.2 hi'

private theorem getD_find?_imp_of_mem_zip_top {mid : LLBCSharp.AbsId}
    {tp : TyParamDecl} {r_tp : LLBC.RegionVar} :
    ∀ {ids : List LLBCSharp.AbsId} {imps : List (TyParamDecl × LLBC.RegionVar)},
      ids.length = imps.length → (imps.map Prod.snd).Nodup →
      (mid, (tp, r_tp)) ∈ ids.zip imps →
      (((ids.zip (imps.map Prod.snd)).find? (fun p => p.2 == r_tp)).map Prod.fst).getD 0 = mid
  | [], [], _, _, hm => by cases hm
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen
  | id :: ids, (tp', r_tp') :: imps, hlen, hnd, hm => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.zip_cons_cons, List.mem_cons] at hm
    rcases hm with ⟨rfl, rfl⟩ | hm'
    · simp
    · have hmem_r : r_tp ∈ imps.map Prod.snd :=
        List.mem_map_of_mem (f := Prod.snd) (List.of_mem_zip hm').2
      have hne : (r_tp' == r_tp) = false := beq_false_of_ne (fun h => hnd.1 (h ▸ hmem_r))
      simp only [List.map_cons, List.zip_cons_cons, List.find?_cons, hne]
      exact getD_find?_imp_of_mem_zip_top hlen hnd.2 hm'

private theorem mem_find?_zip_fst {α β : Type} [BEq β] :
    ∀ {xs : List α} {ys : List β} {r : β} {a : α},
      ((xs.zip ys).find? (fun p => p.2 == r)).map Prod.fst = some a → a ∈ xs
  | [], _, _, _, h => by simp at h
  | x :: xs, [], _, _, h => by simp at h
  | x :: xs, y :: ys, r, a, h => by
    simp only [List.zip_cons_cons, List.find?_cons] at h
    split at h
    · simp only [Option.map_some, Option.some.injEq] at h
      exact h ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_find?_zip_fst h)

private theorem getD_find?_zip_fst_mem {ys : List LLBC.RegionVar}
    {xs : List LLBCSharp.AbsId} {r : LLBC.RegionVar}
    (hlen : xs.length = ys.length) (hnd : ys.Nodup) (hr : r ∈ ys) :
    (((xs.zip ys).find? (fun p => p.2 == r)).map Prod.fst).getD 0 ∈ xs := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
  obtain ⟨hi_lt, hget⟩ := List.getElem?_eq_some_iff.mp hi
  have hf := find?_zip_unique_fst_top hlen hnd hi_lt
  rw [hget] at hf
  rw [hf]
  exact List.getElem_mem _

theorem buildGenAbsList_noWait_noEdge {gfd : GFunDecl}
    {absIds pipeIds mainImpIds : List LLBCSharp.AbsId}
    (A_main : LLBC.RegionVar → List GVal × List GAbsProj)
    (P_pipe M_imp : LLBC.RegionVar → List GAbsProj)
    (pipeVals : LLBC.RegionVar → List GVal)
    (impLinks : LLBC.RegionVar → List GInternalLink)
    {staticId : LLBCSharp.AbsId}
    (hlenPipe : pipeIds.length = gfd.implicitRegions.length)
    (hlenImp : mainImpIds.length = gfd.implicitRegions.length)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hdisj : staticId ∉ absIds ++ pipeIds ++ mainImpIds) :
    (∀ B ∈ buildGenAbsList gfd absIds pipeIds mainImpIds A_main P_pipe M_imp pipeVals impLinks,
      staticId ∉ B.waitsOn) ∧
    (∀ B ∈ buildGenAbsList gfd absIds pipeIds mainImpIds A_main P_pipe M_imp pipeVals impLinks,
      staticId ∉ B.edgeOutIds) := by
  have hnd_imp : (gfd.implicitRegions.map Prod.snd).Nodup := (List.nodup_append.mp hnodupRegs).2.1
  constructor <;> intro B hB hm <;> dsimp only [buildGenAbsList] at hB
  · rcases List.mem_append.mp hB with hexp | himp
    · obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hexp
      cases hm
    · obtain ⟨r_tp, hr_mem, hmem⟩ := List.mem_flatMap.mp himp
      split at hmem
      · simp only [List.mem_singleton] at hmem; subst hmem; cases hm
      · rcases List.mem_cons.mp hmem with rfl | hmem2
        · obtain ⟨ρ, _, hfind⟩ := List.mem_filterMap.mp hm
          exact hdisj (List.mem_append_left _ (List.mem_append_left _ (mem_find?_zip_fst hfind)))
        · simp only [List.mem_singleton] at hmem2; subst hmem2
          simp only [List.mem_singleton] at hm; subst hm
          exact hdisj (List.mem_append_left _ (List.mem_append_right _
            (getD_find?_zip_fst_mem (by simpa using hlenPipe) hnd_imp hr_mem)))
  · rcases List.mem_append.mp hB with hexp | himp
    · obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hexp
      obtain ⟨r_in, _, hfind⟩ := List.mem_filterMap.mp hm
      exact hdisj (List.mem_append_left _ (List.mem_append_right _ (mem_find?_zip_fst hfind)))
    · obtain ⟨r_tp, hr_mem, hmem⟩ := List.mem_flatMap.mp himp
      split at hmem
      · simp only [List.mem_singleton] at hmem; subst hmem; cases hm
      · rcases List.mem_cons.mp hmem with rfl | hmem2
        · simp only [List.mem_singleton] at hm; subst hm
          exact hdisj (List.mem_append_right _
            (getD_find?_zip_fst_mem (by simpa using hlenImp) hnd_imp hr_mem))
        · simp only [List.mem_singleton] at hmem2; subst hmem2; cases hm

private theorem taintAllNoPureShr_abs_append_mkStaticOutAbs
    (b : Bool) (Cs : List LLBCSharp.RegionAbs) (sid : LLBCSharp.AbsId) (vs : List LLBCSharp.Val) :
    (taintAllNoPureShr b { LLBCSharp.State.empty with
      abs := Cs ++ LLBCSharp.mkStaticOutAbs sid vs }).abs =
      (taintAllNoPureShr b { LLBCSharp.State.empty with abs := Cs }).abs ++
        LLBCSharp.mkStaticOutAbs sid vs := by
  cases b with
  | false => simp [taintAllNoPureShr]
  | true =>
    simp only [taintAllNoPureShr, ↓reduceIte, List.map_append]
    congr 1
    cases vs <;> simp [LLBCSharp.mkStaticOutAbs]

/-- Exact non-static `allAbsIds` list on `taintAllNoPureShr b (substGStateFanout gfd.tyParams θ Ω₀)` in DAG mode. -/
theorem initSymGen_absIds_dag_fanout
    (gfd : GFunDecl) (θ : TySubst) (b : Bool)
    {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ : GState}
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀)
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (_hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (_hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true)
    (hretExp : explicitRegsIn gfd.regions gfd.retTy = true)
    (hparamDag : ∀ p ∈ gfd.params, gtyDagShapeOk gfd.tyParams p.2 = true)
    (hretDag : gtyDagShapeOk gfd.tyParams gfd.retTy = true) :
    ((taintAllNoPureShr b (substGStateFanout gfd.tyParams θ Ω₀)).abs.filter (!·.isStatic)).map
        LLBCSharp.RegionAbs.absId =
      fanoutDagBuildAbsIds gfd θ absIds (initPipeIdsOf hinit) (initMainImpIdsOf hinit) := by
  cases hinit with
  | @mk pipeIds mainImpIds A_out P_out M_out A_in staticId hlenAbs hlenPipe hlenImp hnodupAll _
      hnodupRegs' _ _ _ _ hA_in hΩ hstaticDisj hnoStaticReg hnoImpStatic _ =>
  change ((taintAllNoPureShr b (substGStateFanout gfd.tyParams θ Ω₀)).abs.filter (!·.isStatic)).map
      LLBCSharp.RegionAbs.absId =
    fanoutDagBuildAbsIds gfd θ absIds pipeIds mainImpIds
  have htaint : ((taintAllNoPureShr b (substGStateFanout gfd.tyParams θ Ω₀)).abs.filter (!·.isStatic)).map
      LLBCSharp.RegionAbs.absId =
      ((substGStateFanout gfd.tyParams θ Ω₀).abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId := by
    cases b with
    | false => rfl
    | true =>
      dsimp only [taintAllNoPureShr, ↓reduceIte]
      have hfl : ∀ (xs : List LLBCSharp.RegionAbs),
          ((xs.map fun A => { A with noPureShr := A.noPureShr || !A.regions.contains LLBCSharp.staticRegion }).filter
            (!·.isStatic)).map LLBCSharp.RegionAbs.absId =
          (xs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId := by
        intro xs
        induction xs with
        | nil => rfl
        | cons x xs ih =>
          rw [List.map_cons, List.filter_cons, List.filter_cons]
          have his : ({ x with noPureShr := x.noPureShr || !x.regions.contains LLBCSharp.staticRegion } :
              LLBCSharp.RegionAbs).isStatic = x.isStatic := rfl
          rw [his]
          cases (!x.isStatic) <;> simp only [↓reduceIte, Bool.false_eq_true, List.map_cons, ih]
      exact hfl _
  rw [htaint, hΩ]
  have hbase_abs : ((((({ } : GState).bindVars ((gfd.params.map Prod.fst).zip paramVals)).bindBotVars
      gfd.locals).setIdent (LLBCSharp.Ident.var gfd.retVar) (GVal.bot gfd.retTy)).abs) = [] := by
    have h1 : ∀ (ps : List (LLBC.Var × GVal)) (Ω : GState), Ω.abs = [] → (Ω.bindVars ps).abs = [] := by
      intro ps; induction ps <;> intro Ω h <;> simp_all [GState.bindVars, GState.setIdent]
    have h2 : ∀ (ps : List (LLBC.Var × GTy)) (Ω : GState), Ω.abs = [] → (Ω.bindBotVars ps).abs = [] := by
      intro ps; induction ps <;> intro Ω h <;> simp_all [GState.bindBotVars, GState.setIdent]
    exact h2 _ _ (h1 _ _ rfl)
  have hpush_abs : (substGStateFanout gfd.tyParams θ
      (((((({ } : GState).bindVars ((gfd.params.map Prod.fst).zip paramVals)).bindBotVars
        gfd.locals).setIdent (LLBCSharp.Ident.var gfd.retVar) (GVal.bot gfd.retTy)).pushAbsList A_in))).abs =
      substGAbsListFanout false (fun _ => 0) gfd.tyParams θ A_in := by
    simp [substGStateFanout, substGStateFanoutWith, GState.pushAbsList, hbase_abs]
  rw [hpush_abs, hA_in]
  have ⟨hnoW, hnoE⟩ := buildGenAbsList_noWait_noEdge
    (fun r => ((A_ext r).1 ++ (A_out r).1, (A_ext r).2 ++ (A_out r).2))
    (fun r => P_ext r ++ P_out r) (fun r => M_ext r ++ M_out r) (fun _ => []) (fun _ => [])
    hlenPipe hlenImp hnodupRegs' hstaticDisj
  rw [substGAbsListFanout_append_mkStaticOutGAbs false (fun _ => 0) θ hnoImpStatic _ staticId
    (A_out LLBCSharp.staticRegion).1 hnoW hnoE]
  rw [List.filter_append, LLBCSharp.filter_not_isStatic_mkStaticOutAbs, List.append_nil]
  have hfilt_self : (substGAbsListFanout false (fun _ => 0) gfd.tyParams θ
      (buildGenAbsList gfd absIds pipeIds mainImpIds
        (fun r => ((A_ext r).1 ++ (A_out r).1, (A_ext r).2 ++ (A_out r).2))
        (fun r => P_ext r ++ P_out r) (fun r => M_ext r ++ M_out r))).filter (!·.isStatic) =
      substGAbsListFanout false (fun _ => 0) gfd.tyParams θ
      (buildGenAbsList gfd absIds pipeIds mainImpIds
        (fun r => ((A_ext r).1 ++ (A_out r).1, (A_ext r).2 ++ (A_out r).2))
        (fun r => P_ext r ++ P_out r) (fun r => M_ext r ++ M_out r)) := by
    rw [List.filter_eq_self]
    intro C hC
    have hns := substGAbsListFanout_not_containsStatic false (fun _ => 0)
      (fun _ htp => hval.not_containsStatic htp)
      (buildGenAbsList_not_containsStatic absIds pipeIds mainImpIds
        (fun r => ((A_ext r).1 ++ (A_out r).1, (A_ext r).2 ++ (A_out r).2))
        (fun r => P_ext r ++ P_out r) (fun r => M_ext r ++ M_out r) (fun _ => []) (fun _ => [])
        hnoStaticReg hnoImpStatic) C hC
    have hnot_st : C.isStatic = false := by
      dsimp only [LLBCSharp.RegionAbs.isStatic]
      rw [beq_eq_false_iff_ne]
      intro heq
      rw [heq] at hns
      simp at hns
    simp [hnot_st]
  rw [hfilt_self]
  dsimp only [substGAbsListFanout]
  let metaList := mkFanoutMeta gfd.tyParams θ (buildGenAbsList gfd absIds pipeIds mainImpIds
    (fun r => ((A_ext r).1 ++ (A_out r).1, (A_ext r).2 ++ (A_out r).2))
    (fun r => P_ext r ++ P_out r) (fun r => M_ext r ++ M_out r))
  change (substGAbsListFanoutAux false (fun _ => 0) gfd.tyParams θ metaList
    (buildGenAbsList gfd absIds pipeIds mainImpIds
      (fun r => ((A_ext r).1 ++ (A_out r).1, (A_ext r).2 ++ (A_out r).2))
      (fun r => P_ext r ++ P_out r) (fun r => M_ext r ++ M_out r))).map LLBCSharp.RegionAbs.absId = _
  dsimp only [buildGenAbsList]
  have hexp_nf : ∀ A ∈ (absIds.zip gfd.regions).map (fun (x : LLBCSharp.AbsId × LLBC.RegionVar) =>
      ({ absId := x.1, regions := [x.2],
         vals := (A_ext x.2).1 ++ (A_out x.2).1, projs := (A_ext x.2).2 ++ (A_out x.2).2,
         waitsOn := [],
         edgeOutIds := ((gfd.implicitRegions.map Prod.snd).filter (fun r_in =>
           (gfd.outerRegionsOfImplicit r_in).contains x.2)).filterMap fun r_in =>
           ((pipeIds.zip (gfd.implicitRegions.map Prod.snd)).find?
             (fun (p : LLBCSharp.AbsId × LLBC.RegionVar) => p.2 == r_in)).map Prod.fst,
         isImplicit := false, isPipe := false : GRegionAbs })),
      A.isFannedOut = false := by
    intro A hA; rw [List.mem_map] at hA; rcases hA with ⟨⟨_, _⟩, _, rfl⟩; simp [GRegionAbs.isFannedOut]
  rw [substGAbsListFanoutAux_append_not_fanned_top false (fun _ => 0) gfd.tyParams θ metaList hexp_nf]
  rw [List.map_append]
  dsimp only [fanoutDagBuildAbsIds]
  congr 1
  · have hflat : ∀ (xs : List (LLBCSharp.AbsId × LLBC.RegionVar)),
        ((xs.map (fun (x : LLBCSharp.AbsId × LLBC.RegionVar) =>
          ({ absId := x.1, regions := [x.2],
             vals := (A_ext x.2).1 ++ (A_out x.2).1, projs := (A_ext x.2).2 ++ (A_out x.2).2,
             waitsOn := [],
             edgeOutIds := ((gfd.implicitRegions.map Prod.snd).filter (fun r_in =>
               (gfd.outerRegionsOfImplicit r_in).contains x.2)).filterMap fun r_in =>
               ((pipeIds.zip (gfd.implicitRegions.map Prod.snd)).find?
                 (fun (p : LLBCSharp.AbsId × LLBC.RegionVar) => p.2 == r_in)).map Prod.fst,
             isImplicit := false, isPipe := false : GRegionAbs }))).flatMap
          (substGRegionAbsFanout? false (fun _ => 0) gfd.tyParams θ metaList)).map
            LLBCSharp.RegionAbs.absId = xs.map (fun (x : LLBCSharp.AbsId × LLBC.RegionVar) => fanoutAbsId x.1 0) := by
      intro xs
      induction xs with
      | nil => rfl
      | cons p xs ih =>
        rcases p with ⟨aid, ρ⟩
        simp only [List.map_cons, List.flatMap_cons, List.map_append, ih]
        rw [substGRegionAbsFanout?_map_absId]
        simp [GRegionAbs.isErased, GRegionAbs.isFannedOut]
    rw [hflat]
    clear hflat hexp_nf metaList hpush_abs hbase_abs htaint
    have hflat_id : ∀ (xs : List LLBCSharp.AbsId) (rs : List LLBC.RegionVar),
        xs.length = rs.length →
        (xs.zip rs).map (fun (x : LLBCSharp.AbsId × LLBC.RegionVar) => fanoutAbsId x.1 0) =
          xs.map (fun aid => fanoutAbsId aid 0) := by
      intro xs
      induction xs with
      | nil => intro rs _; cases rs <;> rfl
      | cons aid xs' ih =>
        intro rs hl
        cases rs with
        | nil => simp at hl
        | cons ρ rs' =>
          simp only [List.length_cons, Nat.succ.injEq] at hl
          simp only [List.zip_cons_cons, List.map_cons, ih rs' hl]
    exact hflat_id absIds gfd.regions hlenAbs
  · have hnd_exp := (List.nodup_append.mp hnodupRegs').1
    have hnd_imp := (List.nodup_append.mp hnodupRegs').2.1
    have houters_empty : ∀ r_tp,
        ((gfd.outerRegionsOfImplicit r_tp).filterMap fun ρ =>
          ((absIds.zip gfd.regions).find? (fun p => p.2 == ρ)).map Prod.fst).isEmpty =
        (gfd.outerRegionsOfImplicit r_tp).isEmpty := by
      intro r_tp
      cases h0 : gfd.outerRegionsOfImplicit r_tp with
      | nil => rfl
      | cons ρ rest =>
        have hρ : ρ ∈ gfd.regions :=
          outerRegionsOfImplicit_subset_regions hnone hparamExp hretExp hparamDag hretDag
            (h0 ▸ List.mem_cons_self)
        have hidx : ∃ i, gfd.regions[i]? = some ρ := List.mem_iff_getElem?.mp hρ
        rcases hidx with ⟨i, hi⟩
        rcases List.getElem?_eq_some_iff.mp hi with ⟨hi_lt, hget⟩
        have hf := find?_zip_unique_fst_top hlenAbs hnd_exp hi_lt
        rw [hget] at hf
        simp [hf]
    have himp_zip : ∀ (pids mids : List LLBCSharp.AbsId) (imps : List (TyParamDecl × LLBC.RegionVar)),
        pids.length = imps.length → mids.length = imps.length →
        (∀ p ∈ pids.zip imps, p ∈ pipeIds.zip gfd.implicitRegions) →
        (∀ p ∈ mids.zip imps, p ∈ mainImpIds.zip gfd.implicitRegions) →
        (substGAbsListFanoutAux false (fun _ => 0) gfd.tyParams θ metaList
          ((imps.map Prod.snd).flatMap fun r_tp =>
            if ((gfd.outerRegionsOfImplicit r_tp).filterMap fun ρ =>
                ((absIds.zip gfd.regions).find? (fun p => p.2 == ρ)).map Prod.fst).isEmpty then
              [{ absId := (((mainImpIds.zip (gfd.implicitRegions.map Prod.snd)).find?
                    (fun p => p.2 == r_tp)).map Prod.fst).getD 0,
                 regions := [r_tp],
                 vals := ([] : List GInternalLink).flatMap GInternalLink.mainVals,
                 projs := M_ext r_tp ++ M_out r_tp ++ ([] : List GInternalLink).flatMap (GInternalLink.mainProjs r_tp),
                 waitsOn := [], edgeOutIds := [], isImplicit := true, isPipe := false }]
            else
              [{ absId := (((pipeIds.zip (gfd.implicitRegions.map Prod.snd)).find?
                    (fun p => p.2 == r_tp)).map Prod.fst).getD 0,
                 regions := [r_tp],
                 vals := [] ++ ([] : List GInternalLink).flatMap GInternalLink.pipeVals,
                 projs := P_ext r_tp ++ P_out r_tp ++ ([] : List GInternalLink).flatMap (GInternalLink.pipeProjs r_tp),
                 waitsOn := (gfd.outerRegionsOfImplicit r_tp).filterMap fun ρ =>
                   ((absIds.zip gfd.regions).find? (fun p => p.2 == ρ)).map Prod.fst,
                 edgeOutIds := [(((mainImpIds.zip (gfd.implicitRegions.map Prod.snd)).find?
                    (fun p => p.2 == r_tp)).map Prod.fst).getD 0],
                 isImplicit := true, isPipe := true },
               { absId := (((mainImpIds.zip (gfd.implicitRegions.map Prod.snd)).find?
                    (fun p => p.2 == r_tp)).map Prod.fst).getD 0,
                 regions := [r_tp],
                 vals := ([] : List GInternalLink).flatMap GInternalLink.mainVals,
                 projs := M_ext r_tp ++ M_out r_tp ++ ([] : List GInternalLink).flatMap (GInternalLink.mainProjs r_tp),
                 waitsOn := [(((pipeIds.zip (gfd.implicitRegions.map Prod.snd)).find?
                    (fun p => p.2 == r_tp)).map Prod.fst).getD 0],
                 edgeOutIds := [], isImplicit := true, isPipe := false }])).map
            LLBCSharp.RegionAbs.absId =
          ((pids.zip mids).zip imps).flatMap fun ((pid, mid), (tp, r_tp)) =>
            let n := (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.length
            if (gfd.outerRegionsOfImplicit r_tp).isEmpty then
              (List.range n).map (fanoutAbsId mid)
            else
              (List.range n).flatMap (fun idx => [fanoutAbsId pid idx, fanoutAbsId mid idx]) := by
      intro pids mids imps hp hm hsub_p hsub_m
      induction pids generalizing mids imps with
      | nil =>
        cases mids with
        | nil =>
          cases imps with
          | nil => rfl
          | cons _ _ => simp at hp
        | cons _ _ =>
          cases imps with
          | nil => simp at hm
          | cons _ _ => simp at hp
      | cons pid pids ih =>
        cases mids with
        | nil =>
          cases imps with
          | nil => simp at hp
          | cons _ _ => simp at hm
        | cons mid mids =>
          cases imps with
          | nil => simp at hp
          | cons tp_r imps =>
            rcases tp_r with ⟨tp, r_tp⟩
            simp only [List.length_cons, Nat.succ.injEq] at hp hm
            have hmem_p : (pid, (tp, r_tp)) ∈ pipeIds.zip gfd.implicitRegions :=
              hsub_p _ List.mem_cons_self
            have hmem_m : (mid, (tp, r_tp)) ∈ mainImpIds.zip gfd.implicitRegions :=
              hsub_m _ List.mem_cons_self
            have hp_reg := mem_implicitRegions_iff.mp (List.of_mem_zip hmem_p).2
            have hid_main : (((mainImpIds.zip (gfd.implicitRegions.map Prod.snd)).find?
                (fun p => p.2 == r_tp)).map Prod.fst).getD 0 = mid :=
              getD_find?_imp_of_mem_zip_top hlenImp hnd_imp hmem_m
            have hid_pipe : (((pipeIds.zip (gfd.implicitRegions.map Prod.snd)).find?
                (fun p => p.2 == r_tp)).map Prod.fst).getD 0 = pid :=
              getD_find?_imp_of_mem_zip_top hlenPipe hnd_imp hmem_p
            have hmap_r : mapRegion gfd.tyParams θ r_tp =
                (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions :=
              mapRegion_implicit hnodupRegs' hnone θ hp_reg.1 hp_reg.2.2
            have hih := ih mids imps hp hm
              (fun p hp' => hsub_p p (List.mem_cons_of_mem _ hp'))
              (fun p hm' => hsub_m p (List.mem_cons_of_mem _ hm'))
            simp only [List.map_cons, List.flatMap_cons, List.zip_cons_cons]
            rw [hid_main, houters_empty r_tp]
            cases hou : (gfd.outerRegionsOfImplicit r_tp).isEmpty
            · simp only [Bool.false_eq_true, ↓reduceIte, hid_pipe]
              have hcons2 : ∀ (a b : GRegionAbs) (xs : List GRegionAbs),
                  [a, b] ++ xs = a :: b :: xs := fun _ _ _ => rfl
              rw [hcons2]
              let Ap : GRegionAbs :=
                { absId := pid, regions := [r_tp],
                  vals := [] ++ ([] : List GInternalLink).flatMap GInternalLink.pipeVals,
                  projs := P_ext r_tp ++ P_out r_tp ++ ([] : List GInternalLink).flatMap (GInternalLink.pipeProjs r_tp),
                  waitsOn := (gfd.outerRegionsOfImplicit r_tp).filterMap fun ρ =>
                    ((absIds.zip gfd.regions).find? (fun p => p.2 == ρ)).map Prod.fst,
                  edgeOutIds := [mid], isImplicit := true, isPipe := true }
              let Am : GRegionAbs :=
                { absId := mid, regions := [r_tp],
                  vals := ([] : List GInternalLink).flatMap GInternalLink.mainVals,
                  projs := M_ext r_tp ++ M_out r_tp ++ ([] : List GInternalLink).flatMap (GInternalLink.mainProjs r_tp),
                  waitsOn := [pid], edgeOutIds := [], isImplicit := true, isPipe := false }
              have hpair : isFanoutPipeMainPair Ap Am = true := by
                simp [isFanoutPipeMainPair, GRegionAbs.isFannedOut, Ap, Am]
              have hstep : ∀ Z : List GRegionAbs,
                  substGAbsListFanoutAux false (fun _ => 0) gfd.tyParams θ metaList (Ap :: Am :: Z) =
                    interleavePairs
                      (substGRegionAbsFanout? false (fun _ => 0) gfd.tyParams θ metaList Ap)
                      (substGRegionAbsFanout? false (fun _ => 0) gfd.tyParams θ metaList Am) ++
                    substGAbsListFanoutAux false (fun _ => 0) gfd.tyParams θ metaList Z := by
                intro Z; cases Z <;> (dsimp only [substGAbsListFanoutAux]; rw [hpair]; simp)
              change (substGAbsListFanoutAux false (fun _ => 0) gfd.tyParams θ metaList
                  (Ap :: Am :: _)).map LLBCSharp.RegionAbs.absId = _
              rw [hstep, List.map_append, hih]
              congr 1
              cases hregs_emp : (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.isEmpty
              · have hAp_er : Ap.isErased gfd.tyParams θ = false := by
                  simp [GRegionAbs.isErased, Ap, hmap_r, hregs_emp]
                have hAm_er : Am.isErased gfd.tyParams θ = false := by
                  simp [GRegionAbs.isErased, Am, hmap_r, hregs_emp]
                have hfr_p : Ap.fanoutRegions gfd.tyParams θ =
                    (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups := by
                  simp only [GRegionAbs.fanoutRegions, Ap, List.flatMap_singleton, mapRegionDedup, hmap_r]
                  exact eraseDups_eq_self_of_nodup (nodup_eraseDups _)
                have hfr_m : Am.fanoutRegions gfd.tyParams θ =
                    (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups := by
                  simp only [GRegionAbs.fanoutRegions, Am, List.flatMap_singleton, mapRegionDedup, hmap_r]
                  exact eraseDups_eq_self_of_nodup (nodup_eraseDups _)
                have hAp_id : (substGRegionAbsFanout? false (fun _ => 0) gfd.tyParams θ metaList Ap).map
                    LLBCSharp.RegionAbs.absId =
                    (List.range (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.length).map
                      (fanoutAbsId pid) := by
                  rw [substGRegionAbsFanout?_map_absId, hAp_er]
                  have hAp_f : Ap.isFannedOut = true := by simp [GRegionAbs.isFannedOut, Ap]
                  rw [hAp_f]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hfr_p]
                have hAm_id : (substGRegionAbsFanout? false (fun _ => 0) gfd.tyParams θ metaList Am).map
                    LLBCSharp.RegionAbs.absId =
                    (List.range (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.length).map
                      (fanoutAbsId mid) := by
                  rw [substGRegionAbsFanout?_map_absId, hAm_er]
                  have hAm_f : Am.isFannedOut = true := by simp [GRegionAbs.isFannedOut, Am]
                  rw [hAm_f]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hfr_m]
                have hinter_map : ∀ (xs ys : List LLBCSharp.RegionAbs),
                    (interleavePairs xs ys).map LLBCSharp.RegionAbs.absId =
                      interleavePairs (xs.map LLBCSharp.RegionAbs.absId)
                        (ys.map LLBCSharp.RegionAbs.absId) := by
                  intro xs; induction xs with
                  | nil => intro ys; cases ys <;> rfl
                  | cons x xs ihx =>
                    intro ys; cases ys with
                    | nil => simp [interleavePairs]
                    | cons y ys => simp [interleavePairs, ihx ys]
                rw [hinter_map, hAp_id, hAm_id, interleavePairs_map_absId]
              · have hlen0 : (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.length = 0 := by
                  rw [List.isEmpty_iff.mp hregs_emp]; rfl
                have hAp_er : Ap.isErased gfd.tyParams θ = true := by
                  simp [GRegionAbs.isErased, Ap, hmap_r, hregs_emp]
                have hAm_er : Am.isErased gfd.tyParams θ = true := by
                  simp [GRegionAbs.isErased, Am, hmap_r, hregs_emp]
                simp [substGRegionAbsFanout?, hAp_er, hAm_er, interleavePairs, hlen0]
            · simp only [↓reduceIte, List.singleton_append]
              let Am : GRegionAbs :=
                { absId := mid, regions := [r_tp],
                  vals := ([] : List GInternalLink).flatMap GInternalLink.mainVals,
                  projs := M_ext r_tp ++ M_out r_tp ++ ([] : List GInternalLink).flatMap (GInternalLink.mainProjs r_tp),
                  waitsOn := [], edgeOutIds := [], isImplicit := true, isPipe := false }
              have hstep : ∀ Z : List GRegionAbs,
                  substGAbsListFanoutAux false (fun _ => 0) gfd.tyParams θ metaList (Am :: Z) =
                    substGRegionAbsFanout? false (fun _ => 0) gfd.tyParams θ metaList Am ++
                    substGAbsListFanoutAux false (fun _ => 0) gfd.tyParams θ metaList Z := by
                intro Z; cases Z with
                | nil => simp [substGAbsListFanoutAux]
                | cons W Ws =>
                  have hp0 : isFanoutPipeMainPair Am W = false := by simp [isFanoutPipeMainPair, Am]
                  dsimp only [substGAbsListFanoutAux]; rw [hp0]; rfl
              change (substGAbsListFanoutAux false (fun _ => 0) gfd.tyParams θ metaList
                  (Am :: _)).map LLBCSharp.RegionAbs.absId = _
              rw [hstep, List.map_append, hih]
              congr 1
              rw [substGRegionAbsFanout?_map_absId]
              cases hregs_emp : (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.isEmpty
              · have hAm_er : Am.isErased gfd.tyParams θ = false := by
                  simp [GRegionAbs.isErased, Am, hmap_r, hregs_emp]
                have hfr_m : Am.fanoutRegions gfd.tyParams θ =
                    (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups := by
                  simp only [GRegionAbs.fanoutRegions, Am, List.flatMap_singleton, mapRegionDedup, hmap_r]
                  exact eraseDups_eq_self_of_nodup (nodup_eraseDups _)
                rw [hAm_er]
                have hAm_f : Am.isFannedOut = true := by simp [GRegionAbs.isFannedOut, Am]
                rw [hAm_f]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hfr_m]
              · have hlen0 : (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.length = 0 := by
                  rw [List.isEmpty_iff.mp hregs_emp]; rfl
                have hAm_er : Am.isErased gfd.tyParams θ = true := by
                  simp [GRegionAbs.isErased, Am, hmap_r, hregs_emp]
                rw [hAm_er]
                simp [hlen0]
    have hres := himp_zip pipeIds mainImpIds gfd.implicitRegions hlenPipe hlenImp
      (fun _ h => h) (fun _ h => h)
    rw [hres]

/-- Every abstraction in `InitSymGen` sitting at an implicit region has `isImplicit = true`. -/
theorem initSymGen_pipe_isImplicit
    {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ : GState}
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup) :
    ∀ A ∈ Ω₀.abs, (∃ r ∈ gfd.implicitRegions.map Prod.snd, A.regions = [r]) →
      A.isImplicit = true := by
  cases hinit with
  | @mk pipeIds mainImpIds A_out P_out M_out A_in staticId _ _ _ _ _ _ _ _ _ _ hA_in hΩ _ _ hnoImpStatic _ =>
  intro A hA_mem ⟨r, hr, hA_regs⟩
  have hnd := List.nodup_append.mp hnodupRegs
  have hdisj : ∀ ρ ∈ gfd.regions, ρ ≠ r := fun ρ hρ heq =>
    hnd.2.2 ρ hρ r hr heq
  have hA_in_mem : A ∈ A_in := by
    rw [hΩ] at hA_mem
    have h1 : ∀ (ps : List (LLBC.Var × GVal)) (Ω : GState), Ω.abs = [] → (Ω.bindVars ps).abs = [] := by
      intro ps; induction ps <;> intro Ω h <;> simp_all [GState.bindVars, GState.setIdent]
    have h2 : ∀ (ps : List (LLBC.Var × GTy)) (Ω : GState), Ω.abs = [] → (Ω.bindBotVars ps).abs = [] := by
      intro ps; induction ps <;> intro Ω h <;> simp_all [GState.bindBotVars, GState.setIdent]
    have hbase : ((((({ } : GState).bindVars ((gfd.params.map Prod.fst).zip paramVals)).bindBotVars
        gfd.locals).setIdent (LLBCSharp.Ident.var gfd.retVar) (GVal.bot gfd.retTy)).abs) = [] :=
      h2 _ _ (h1 _ _ rfl)
    dsimp only [GState.pushAbsList] at hA_mem
    rw [hbase, List.nil_append] at hA_mem
    exact hA_mem
  rw [hA_in] at hA_in_mem
  rcases List.mem_append.mp hA_in_mem with hbuild | hst
  · dsimp only [buildGenAbsList] at hbuild
    rcases List.mem_append.mp hbuild with hexp | himp
    · rw [List.mem_map] at hexp
      rcases hexp with ⟨⟨aid, ρ⟩, hzip, rfl⟩
      have hρ : ρ ∈ gfd.regions := (List.of_mem_zip hzip).2
      dsimp only at hA_regs
      have hρeq : ρ = r := List.mem_singleton.mp (hA_regs ▸ List.mem_cons_self)
      exact absurd hρeq (hdisj ρ hρ)
    · rw [List.mem_flatMap] at himp
      rcases himp with ⟨r_tp, _, hmem⟩
      split at hmem
      · simp only [List.mem_singleton] at hmem; subst hmem; rfl
      · rcases List.mem_cons.mp hmem with rfl | hmem2
        · rfl
        · simp only [List.mem_singleton] at hmem2; subst hmem2; rfl
  · exfalso
    obtain ⟨_, rfl⟩ := mem_mkStaticOutGAbs hst
    dsimp only at hA_regs
    have hst_eq : r = LLBCSharp.staticRegion := (List.mem_singleton.mp (hA_regs ▸ List.mem_cons_self)).symm
    subst hst_eq
    obtain ⟨⟨tp, r_tp⟩, hmem_imp, hr_eq⟩ := List.mem_map.mp hr
    dsimp only at hr_eq; subst hr_eq
    have hp := mem_implicitRegions_iff.mp hmem_imp
    have hall := List.all_eq_true.mp hnoImpStatic tp hp.1
    rw [hp.2.2] at hall
    simp at hall

/-! ## Section 3: Top-Level `InitSymGen → InitSymDag` & `FinalSymGen → FinalSymDag` -/

/-- Lower an `InitSymGen` derivation under `ValidTySubstMulti` into concrete Stage 2b DAG
    `LLBCSharp.InitSymDag.mk` using `substGStateFanout` and `taintAllNoPureShr`. -/
theorem initSymGen_subst_dag_fanout
    (gfd : GFunDecl) (θ : TySubst)
    {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ : GState}
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀)
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true)
    (hparamTvars : ∀ p ∈ gfd.params, tvarIn gfd.tyParams p.2 = true)
    (hretTvars : tvarIn gfd.tyParams gfd.retTy = true)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true)
    (hretExp : explicitRegsIn gfd.regions gfd.retTy = true)
    (hparamDag : ∀ p ∈ gfd.params, gtyDagShapeOk gfd.tyParams p.2 = true)
    (hretDag : gtyDagShapeOk gfd.tyParams gfd.retTy = true)
    (hparamAdt : ∀ p ∈ gfd.params, adtTyArgsNoBorrows gfd.tyParams p.2 = true)
    (hretAdt : adtTyArgsNoBorrows gfd.tyParams gfd.retTy = true)
    (hexpNoNest : explicitNotNestedInMut gfd = true)
    (htvarSym : ∀ p ∈ gfd.params, tvarSymProjOk gfd.tyParams θ p.2 = true)
    (hout : gfd.outlives = [])
    (htpOut : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → ∀ r_tp, tp.implicitRegion = some r_tp →
      (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = true →
      ∀ rs ∈ tp.outlivesRegions, rs ∈ gfd.outerRegionsOfImplicit r_tp)
    (hdag : let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
      ¬ (fd.nestedInnerRegionsDag = [] ∧ fd.outlives = []))
    (hwsDag : let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
      LLBCSharp.wellShapedDagSig fd.regions (fd.params.map Prod.snd) fd.retTy fd.outlives = true) :
    let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
    LLBCSharp.InitSymDag fd
      (fanoutDagAbsIds gfd θ absIds (initMainImpIdsOf hinit))
      (lowerFanoutAbsMap gfd.tyParams θ A_ext M_ext)
      (paramVals.map (substGVal θ))
      (taintAllNoPureShr (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)
        (substGStateFanout gfd.tyParams θ Ω₀)) := by
  cases hinit with
  | @mk pipeIds mainImpIds A_out P_out M_out A_in staticId hlenAbs hlenPipe hlenImp hnodupAll hnodupVars
      hnodupRegs hext hparams hdisjExtParams hdisjExtParamsSym hA_in hΩ
      hstaticDisj hnoStaticReg hnoImpStatic _ hparamShape =>
  let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
  let b := fd.hasNonStaticMutSignature || !fd.isPureShrCallee
  change LLBCSharp.InitSymDag fd (fanoutDagAbsIds gfd θ absIds mainImpIds) _ _ _
  have hdag_unf : ¬ (LLBCSharp.nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy = [] ∧
      fd.outlives = []) := hdag
  have hwsUnf := LLBCSharp.wellShapedDagSig_unfold_ne hdag_unf hwsDag
  have hnd_fdRegs : fd.regions.Nodup := hwsUnf.1
  have hself : LLBCSharp.hasSelfNestedMut fd.params fd.retTy = false := by
    rw [← hasSelfNestedMutDagTys_eq_hasSelfNestedMut]; exact hwsUnf.2.1
  have hlenAbs' : (fanoutDagAbsIds gfd θ absIds mainImpIds).length = fd.regions.length :=
    fanoutDagAbsIds_length gfd θ hval hnd_id hnodupRegs himp_complete hlenAbs hlenImp
  have hlenPipe' : (fanoutDagPipeIds gfd θ pipeIds).length = fd.nestedInnerRegionsDag.length :=
    fanoutDagPipeIds_length gfd θ hval hnd_id hnodupRegs hnone himp_complete hnoImpStatic
      hparamTvars hretTvars hparamExp hretExp hparamAdt hretAdt hparamDag hretDag hexpNoNest hlenPipe
  have hnodupAbs' : (fanoutDagAbsIds gfd θ absIds mainImpIds ++ fanoutDagPipeIds gfd θ pipeIds).Nodup :=
    fanoutDagAllAbsIds_nodup gfd θ hlenPipe hlenImp hnodupAll
  have hparam_tv : ∀ τ ∈ gfd.params.map Prod.snd, tvarIn gfd.tyParams τ = true := by
    intro τ hτ; obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hτ; exact hparamTvars (x, _) hx
  have hparam_exp : ∀ τ ∈ gfd.params.map Prod.snd, explicitRegsIn gfd.regions τ = true := by
    intro τ hτ; obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hτ; exact hparamExp (x, _) hx
  have hparam_sym : ∀ τ ∈ gfd.params.map Prod.snd, tvarSymProjOk gfd.tyParams θ τ = true := by
    intro τ hτ; obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hτ; exact htvarSym (x, _) hx
  have hparam_adt : ∀ τ ∈ gfd.params.map Prod.snd, adtTyArgsNoBorrows gfd.tyParams τ = true := by
    intro τ hτ; obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hτ; exact hparamAdt (x, _) hx
  have hext_c := initExternGenList_subst_dag_fanout b hval hnd_id hnodupRegs hnone hnoImpStatic
    hext hparam_tv hparam_exp hparam_adt hparam_sym
  have hparams_c := projOutputGenList_subst_dag_fanout b hval hnd_id hnodupRegs hnone hnoImpStatic
    hparams hparam_tv hparam_exp hparam_adt hparam_sym
  have hst_empty : taintAllNoPureShr b (substGStateFanout gfd.tyParams θ { }) = LLBCSharp.State.empty := by
    apply LLBCSharp.State.ext
    · intro id; rw [taintAllNoPureShr_get?, substGStateFanout, substGStateFanoutWith_lookupIdent?]; rfl
    · cases b <;> rfl
  have hfd_params : fd.params.map Prod.snd = gfd.params.map (fun p => substGTySym θ p.2) := by
    dsimp only [fd]; rw [substGFunDecl_params, List.map_map]; rfl
  have hext_c' : LLBCSharp.InitExternDagList LLBCSharp.State.empty (fd.params.map Prod.snd)
      (lowerFanoutAbsMap gfd.tyParams θ A_ext M_ext)
      (lowerFanoutDagPipeMap gfd.tyParams θ P_ext) := by
    rw [hfd_params]
    simpa [List.map_map, Function.comp_def, hst_empty] using hext_c
  have hparams_c' : LLBCSharp.ProjOutputDagList LLBCSharp.State.empty (fd.params.map Prod.snd)
      (paramVals.map (substGVal θ))
      (lowerFanoutAbsMap gfd.tyParams θ A_out M_out)
      (lowerFanoutDagPipeMap gfd.tyParams θ P_out) := by
    rw [hfd_params]
    simpa [List.map_map, Function.comp_def, hst_empty] using hparams_c
  have hdisj_loan_c : ∀ ℓ,
      (LLBCSharp.AbsMapDag.containsLoan (lowerFanoutAbsMap gfd.tyParams θ A_ext M_ext) ℓ ∨
        LLBCSharp.PipeProjMapDag.containsLoan (lowerFanoutDagPipeMap gfd.tyParams θ P_ext) ℓ) →
      ((paramVals.map (substGVal θ)).any (fun v => v.containsLoan ℓ)) = false ∧
        ¬ LLBCSharp.AbsMapDag.containsLoan (lowerFanoutAbsMap gfd.tyParams θ A_out M_out) ℓ ∧
        ¬ LLBCSharp.PipeProjMapDag.containsLoan (lowerFanoutDagPipeMap gfd.tyParams θ P_out) ℓ := by
    intro ℓ ha
    have hg : GAbsMap.containsLoan A_ext P_ext M_ext ℓ := by
      rcases ha with hl | hp
      · rcases lowerFanoutAbsMap_containsLoan hl with ⟨r, hr⟩
        exact ⟨r, hr.elim Or.inl (fun h2 => h2.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr))⟩
      · rcases lowerFanoutDagPipeMap_containsLoan hp with ⟨r, hr⟩
        exact ⟨r, Or.inr (Or.inr (Or.inl hr))⟩
    have hd := hdisjExtParams ℓ hg
    refine ⟨?_, fun h1 => ?_, fun h2 => ?_⟩
    · rw [Bool.eq_false_iff]; intro hany
      rw [map_substGVal_any_containsLoan, hd.1] at hany; cases hany
    · rcases lowerFanoutAbsMap_containsLoan h1 with ⟨r, hr⟩
      exact hd.2 ⟨r, hr.elim Or.inl (fun h2 => h2.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr))⟩
    · rcases lowerFanoutDagPipeMap_containsLoan h2 with ⟨r, hr⟩
      exact hd.2 ⟨r, Or.inr (Or.inr (Or.inl hr))⟩
  have hdisj_sym_c : ∀ σ,
      (LLBCSharp.AbsMapDag.containsSym (lowerFanoutAbsMap gfd.tyParams θ A_ext M_ext) σ ∨
        LLBCSharp.PipeProjMapDag.containsSym (lowerFanoutDagPipeMap gfd.tyParams θ P_ext) σ) →
      ((paramVals.map (substGVal θ)).any (fun v => v.containsSym σ)) = false ∧
        ¬ LLBCSharp.AbsMapDag.containsSym (lowerFanoutAbsMap gfd.tyParams θ A_out M_out) σ ∧
        ¬ LLBCSharp.PipeProjMapDag.containsSym (lowerFanoutDagPipeMap gfd.tyParams θ P_out) σ := by
    intro σ ha
    have hg : GAbsMap.containsSym A_ext P_ext M_ext σ := by
      rcases ha with hs | hp
      · rcases lowerFanoutAbsMap_containsSym hs with ⟨r, hr⟩
        exact ⟨r, hr.elim Or.inl (fun h2 => h2.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr))⟩
      · rcases lowerFanoutDagPipeMap_containsSym hp with ⟨r, hr⟩
        exact ⟨r, Or.inr (Or.inr (Or.inl hr))⟩
    have hd := hdisjExtParamsSym σ hg
    refine ⟨?_, fun h1 => ?_, fun h2 => ?_⟩
    · rw [Bool.eq_false_iff]; intro hany
      rw [map_substGVal_any_containsSym, hd.1] at hany; cases hany
    · rcases lowerFanoutAbsMap_containsSym h1 with ⟨r, hr⟩
      exact hd.2 ⟨r, hr.elim Or.inl (fun h2 => h2.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr))⟩
    · rcases lowerFanoutDagPipeMap_containsSym h2 with ⟨r, hr⟩
      exact hd.2 ⟨r, Or.inr (Or.inr (Or.inl hr))⟩
  have hA_exp : ExplicitProjsAtRegion gfd.tyParams θ
      (fun r => ((A_ext r).1 ++ (A_out r).1, (A_ext r).2 ++ (A_out r).2)) :=
    explicitProjsAtRegion_append
      (initExternGenList_explicitProjs hval hnd_id hnodupRegs hnone hext hparam_tv hparam_exp hparam_adt)
      (projOutputGenList_explicitProjs hval hnd_id hnodupRegs hnone hparams hparam_tv hparam_exp hparam_adt)
  obtain ⟨hAe_meta, hPe_meta, hMe_meta⟩ := initExternGenList_regions_meta hext hparam_exp
  obtain ⟨hAo_meta, hPo_meta, hMo_meta⟩ := projOutputGenList_regions_meta hparams hparam_exp
  have hA_meta := onlyAtRegions_append hAe_meta hAo_meta
  have hP_meta := projAtImplicit_append hPe_meta hPo_meta
  have hM_meta := projAtImplicit_append hMe_meta hMo_meta
  have hA_in_build := buildGenAbsList_subst_dag_fanout b absIds pipeIds mainImpIds
    (fun r => ((A_ext r).1 ++ (A_out r).1, (A_ext r).2 ++ (A_out r).2))
    (fun r => P_ext r ++ P_out r) (fun r => M_ext r ++ M_out r) (fun _ => [])
    hlenAbs hlenPipe hlenImp hnodupAll hval hnd_id hnodupRegs hnone himp_complete
    hnoStaticReg hnoImpStatic
    hparamTvars hretTvars hparamExp hretExp hparamAdt hretAdt hparamDag hretDag hexpNoNest
    hout htpOut hA_exp hA_meta hP_meta hM_meta (fun _ _ => rfl) (fun _ _ _ l hl => by cases hl)
    (fun _ _ _ _ l hl => by cases hl)
  dsimp only at hA_in_build
  have ⟨hnoW_in, hnoE_in⟩ := buildGenAbsList_noWait_noEdge
    (fun r => ((A_ext r).1 ++ (A_out r).1, (A_ext r).2 ++ (A_out r).2))
    (fun r => P_ext r ++ P_out r) (fun r => M_ext r ++ M_out r) (fun _ => []) (fun _ => [])
    hlenPipe hlenImp hnodupRegs hstaticDisj
  have hA_in_c : (taintAllNoPureShr b { LLBCSharp.State.empty with
      abs := substGAbsListFanout false (fun _ => 0) gfd.tyParams θ A_in }).abs =
      LLBCSharp.buildDagAbsList fd.regions fd.nestedInnerRegionsDag
        (fanoutDagAbsIds gfd θ absIds mainImpIds) (fanoutDagPipeIds gfd θ pipeIds)
        fd.outerRegionsOfInnerDag fd.outlives
        (fun ρ => (lowerPipeLinks gfd.tyParams θ (fun _ => []) ρ).flatMap LLBCSharp.InternalLink.pipeVals)
        (fun ρ => lowerFanoutDagPipeMap gfd.tyParams θ (fun r => P_ext r ++ P_out r) ρ ++
          (lowerPipeLinks gfd.tyParams θ (fun _ => []) ρ).flatMap (LLBCSharp.InternalLink.pipeProjs ρ))
        (fun ρ => (lowerFanoutAbsMap gfd.tyParams θ
            (fun r => ((A_ext r).1 ++ (A_out r).1, (A_ext r).2 ++ (A_out r).2))
            (fun r => M_ext r ++ M_out r) ρ).1 ++
          (lowerPipeLinks gfd.tyParams θ (fun _ => []) ρ).flatMap LLBCSharp.InternalLink.mainVals)
        (fun ρ => (lowerFanoutAbsMap gfd.tyParams θ
            (fun r => ((A_ext r).1 ++ (A_out r).1, (A_ext r).2 ++ (A_out r).2))
            (fun r => M_ext r ++ M_out r) ρ).2 ++
          (lowerPipeLinks gfd.tyParams θ (fun _ => []) ρ).flatMap (LLBCSharp.InternalLink.mainProjs ρ))
        (fun _ => []) (fun _ _ => []) (fun _ _ => []) b ++
      LLBCSharp.mkStaticOutAbs (fanoutAbsId staticId 0)
        (lowerFanoutAbsMap gfd.tyParams θ A_out M_out LLBCSharp.staticRegion).1 := by
    rw [hA_in,
      substGAbsListFanout_append_mkStaticOutGAbs false (fun _ => 0) θ hnoImpStatic _ staticId
        (A_out LLBCSharp.staticRegion).1 hnoW_in hnoE_in,
      taintAllNoPureShr_abs_append_mkStaticOutAbs, hA_in_build]
    congr 1
    simp [lowerFanoutAbsMap, unmapRegion_static_none hval, substGVal]
  have hΩ_eq := substGStateFanoutWith_initSymState false (fun _ => 0) b gfd θ
    paramVals A_in _ hA_in_c
  change taintAllNoPureShr b (substGStateFanout gfd.tyParams θ _) = _ at hΩ_eq
  rw [← hΩ] at hΩ_eq
  rw [hΩ_eq]
  have hndVars_c : (fd.retVar :: (fd.params.map Prod.fst ++ fd.locals.map Prod.fst)).Nodup := by
    simp only [fd, substGFunDecl_params, substGFunDecl_locals, List.map_map, Function.comp_def]
    exact hnodupVars
  have hA_in_dag :
      LLBCSharp.buildDagAbsList fd.regions fd.nestedInnerRegionsDag
        (fanoutDagAbsIds gfd θ absIds mainImpIds)
        (fanoutDagPipeIds gfd θ pipeIds)
        fd.outerRegionsOfInnerDag fd.outlives
        (fun ρ => (lowerPipeLinks gfd.tyParams θ (fun _ => []) ρ).flatMap LLBCSharp.InternalLink.pipeVals)
        (fun ρ => lowerFanoutDagPipeMap gfd.tyParams θ (fun r => P_ext r ++ P_out r) ρ ++
          (lowerPipeLinks gfd.tyParams θ (fun _ => []) ρ).flatMap (LLBCSharp.InternalLink.pipeProjs ρ))
        (fun ρ => (lowerFanoutAbsMap gfd.tyParams θ
            (fun r => ((A_ext r).1 ++ (A_out r).1, (A_ext r).2 ++ (A_out r).2))
            (fun r => M_ext r ++ M_out r) ρ).1 ++
          (lowerPipeLinks gfd.tyParams θ (fun _ => []) ρ).flatMap LLBCSharp.InternalLink.mainVals)
        (fun ρ => (lowerFanoutAbsMap gfd.tyParams θ
            (fun r => ((A_ext r).1 ++ (A_out r).1, (A_ext r).2 ++ (A_out r).2))
            (fun r => M_ext r ++ M_out r) ρ).2 ++
          (lowerPipeLinks gfd.tyParams θ (fun _ => []) ρ).flatMap (LLBCSharp.InternalLink.mainProjs ρ))
        (fun _ => []) (fun _ _ => []) (fun _ _ => []) b ++
      LLBCSharp.mkStaticOutAbs (fanoutAbsId staticId 0)
        (lowerFanoutAbsMap gfd.tyParams θ A_out M_out LLBCSharp.staticRegion).1 =
      LLBCSharp.buildDagAbsList fd.regions fd.nestedInnerRegionsDag
        (fanoutDagAbsIds gfd θ absIds mainImpIds)
        (fanoutDagPipeIds gfd θ pipeIds)
        fd.outerRegionsOfInnerDag fd.outlives
        (fun _ => [])
        (fun ρ => lowerFanoutDagPipeMap gfd.tyParams θ P_ext ρ ++
          lowerFanoutDagPipeMap gfd.tyParams θ P_out ρ)
        (fun ρ => (lowerFanoutAbsMap gfd.tyParams θ A_ext M_ext ρ).1 ++
          (lowerFanoutAbsMap gfd.tyParams θ A_out M_out ρ).1)
        (fun ρ => (lowerFanoutAbsMap gfd.tyParams θ A_ext M_ext ρ).2 ++
          (lowerFanoutAbsMap gfd.tyParams θ A_out M_out ρ).2)
        (fun _ => []) (fun _ _ => []) (fun _ _ => []) b ++
      LLBCSharp.mkStaticOutAbs (fanoutAbsId staticId 0)
        (lowerFanoutAbsMap gfd.tyParams θ A_out M_out LLBCSharp.staticRegion).1 := by
    congr 1
    have hlp_empty : ∀ ρ, lowerPipeLinks gfd.tyParams θ (fun _ => []) ρ = [] := by
      intro ρ; dsimp only [lowerPipeLinks]; cases unmapRegion gfd.tyParams θ ρ <;> rfl
    simp only [hlp_empty, List.flatMap_nil, List.append_nil,
      lowerFanoutDagPipeMap_append,
      lowerFanoutAbsMap_append hnodupRegs hnone hnoImpStatic hAe_meta hAo_meta hMe_meta hMo_meta]
  have hstaticDisj' : fanoutAbsId staticId 0 ∉
      fanoutDagAbsIds gfd θ absIds mainImpIds ++ fanoutDagPipeIds gfd θ pipeIds :=
    fanoutAbsId_zero_not_mem_fanoutDagAllAbsIds gfd θ hstaticDisj
  have hnoStaticReg' : fd.regions.contains LLBCSharp.staticRegion = false := by
    rw [substGFunDecl_regions]
    exact instRegions_not_contains_static θ hnoStaticReg
  have hparamShape' : (fd.params.map Prod.snd).all LLBCSharp.Ty.staticShapeOk = true := by
    rw [hfd_params, List.all_map]
    rw [List.all_map] at hparamShape
    exact List.all_eq_true.mpr fun p hp =>
      substGTySym_staticShapeOk_multi hval (List.all_eq_true.mp hparamShape p hp)
  exact LLBCSharp.InitSymDag.mk hdag hself hlenAbs' hlenPipe' hnodupAbs'
    hext_c' hparams_c' hdisj_loan_c hdisj_sym_c hA_in_dag hndVars_c hnd_fdRegs hwsDag
    hstaticDisj' hnoStaticReg' hparamShape'

theorem mem_fanoutDagPipeIds_zip_nested_inv
    {gfd : GFunDecl} {θ : TySubst} :
    ∀ (ps : List LLBCSharp.AbsId) (imps : List (TyParamDecl × LLBC.RegionVar)),
      ps.length = imps.length →
      ∀ {id_p c},
        (id_p, c) ∈ ((ps.zip imps).flatMap (fun (pid, (tp, r_tp)) =>
          if (gfd.outerRegionsOfImplicit r_tp).isEmpty then []
          else (List.range (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.length).map
            (fanoutAbsId pid))).zip
          (imps.flatMap (fun (tp, r_tp) =>
            if (gfd.outerRegionsOfImplicit r_tp).isEmpty then []
            else (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups)) →
        ∃ pid tp r_tp idx,
          (pid, (tp, r_tp)) ∈ ps.zip imps ∧
          (c, idx) ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.zipIdx ∧
          id_p = fanoutAbsId pid idx ∧
          gfd.outerRegionsOfImplicit r_tp ≠ []
  | [], [], _, _, _, hm => by cases hm
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _ => by simp at hlen
  | pid' :: ps, (tp', r_tp') :: imps, hlen, id_p, c, hm => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [List.zip_cons_cons, List.flatMap_cons] at hm
    cases he : (gfd.outerRegionsOfImplicit r_tp').isEmpty
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at hm
      have hlen_hd : ((List.range (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions.eraseDups.length).map
          (fanoutAbsId pid')).length =
          (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions.eraseDups.length := by
        simp [List.length_map, List.length_range]
      rw [List.zip_append hlen_hd, List.mem_append] at hm
      rcases hm with hhd | htl
      · have hpair : ∀ (xs : List LLBC.RegionVar) (k : Nat),
            (id_p, c) ∈ ((List.range xs.length).map (fun j => fanoutAbsId pid' (k + j))).zip xs →
            ∃ idx, (c, idx) ∈ xs.zipIdx k ∧ id_p = fanoutAbsId pid' idx := by
          intro xs
          induction xs with
          | nil => intro k h; cases h
          | cons z zs ihz =>
            intro k h
            have hrng : (List.range (z :: zs).length).map (fun j => fanoutAbsId pid' (k + j)) =
                fanoutAbsId pid' k ::
                  (List.range zs.length).map (fun j => fanoutAbsId pid' ((k + 1) + j)) := by
              clear h ihz
              have h0 : ∀ n : Nat, (List.range (n + 1)).map (fun j => fanoutAbsId pid' (k + j)) =
                  fanoutAbsId pid' k ::
                    (List.range n).map (fun j => fanoutAbsId pid' ((k + 1) + j)) := by
                intro n
                induction n with
                | zero => rfl
                | succ m ihm =>
                  rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, ihm,
                    List.range_succ, List.map_append, List.map_cons, List.map_nil]
                  simp only [List.cons_append, Nat.add_assoc, Nat.add_comm 1 m]
              exact h0 zs.length
            rw [hrng, List.zip_cons_cons, List.mem_cons] at h
            rcases h with ⟨rfl, rfl⟩ | h'
            · exact ⟨k, List.mem_cons_self, rfl⟩
            · obtain ⟨idx, hidx, hid⟩ := ihz (k + 1) h'
              exact ⟨idx, List.mem_cons_of_mem _ hidx, hid⟩
        have hhd' : (id_p, c) ∈ ((List.range (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions.eraseDups.length).map
            (fun j => fanoutAbsId pid' (0 + j))).zip (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions.eraseDups := by
          simpa only [Nat.zero_add] using hhd
        obtain ⟨idx, hidx, hid⟩ := hpair (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions.eraseDups 0 hhd'
        exact ⟨pid', tp', r_tp', idx, List.mem_cons_self, hidx, hid,
          fun h0 => by simp [h0] at he⟩
      · obtain ⟨pid, tp, r_tp, idx, hz, hidx, hid, hne⟩ :=
          mem_fanoutDagPipeIds_zip_nested_inv ps imps hlen htl
        exact ⟨pid, tp, r_tp, idx, List.mem_cons_of_mem _ hz, hidx, hid, hne⟩
    · simp only [he, ↓reduceIte, List.nil_append] at hm
      obtain ⟨pid, tp, r_tp, idx, hz, hidx, hid, hne⟩ :=
        mem_fanoutDagPipeIds_zip_nested_inv ps imps hlen hm
      exact ⟨pid, tp, r_tp, idx, List.mem_cons_of_mem _ hz, hidx, hid, hne⟩

/-- Lower a `FinalSymGen` derivation under `ValidTySubstMulti` into concrete Stage 2b DAG
    `LLBCSharp.FinalSymDag.mk` using `substGStateFanout` and `taintAllNoPureShr`. -/
theorem finalSymGen_subst_dag_fanout
    (gfd : GFunDecl) (θ : TySubst)
    {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {Ω₀ Ω' Ω₁ : GState}
    (hfin : FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁)
    (hlenAbs : absIds.length = gfd.regions.length)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true)
    (hparamTvars : ∀ p ∈ gfd.params, tvarIn gfd.tyParams p.2 = true)
    (hretTvars : tvarIn gfd.tyParams gfd.retTy = true)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true)
    (hretExp : explicitRegsIn gfd.regions gfd.retTy = true)
    (hparamDag : ∀ p ∈ gfd.params, gtyDagShapeOk gfd.tyParams p.2 = true)
    (hretDag : gtyDagShapeOk gfd.tyParams gfd.retTy = true)
    (hparamAdt : ∀ p ∈ gfd.params, adtTyArgsNoBorrows gfd.tyParams p.2 = true)
    (hretAdt : adtTyArgsNoBorrows gfd.tyParams gfd.retTy = true)
    (hexpNoNest : explicitNotNestedInMut gfd = true)
    (htvarSymRet : tvarSymProjOk gfd.tyParams θ gfd.retTy = true)
    (hout : gfd.outlives = [])
    (htpOut : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → ∀ r_tp, tp.implicitRegion = some r_tp →
      (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = true →
      ∀ rs ∈ tp.outlivesRegions, rs ∈ gfd.outerRegionsOfImplicit r_tp)
    (hpipeImp₀ : ∀ A ∈ Ω₀.abs,
      (∃ r ∈ gfd.implicitRegions.map Prod.snd, A.regions = [r]) → A.isImplicit = true)
    (hext : InitExternGenList gfd.tyParams { } (gfd.params.map Prod.snd) A_ext P_ext M_ext)
    (hdag : let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
      ¬ (fd.nestedInnerRegionsDag = [] ∧ fd.outlives = []))
    (hwsDag : let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
      LLBCSharp.wellShapedDagSig fd.regions (fd.params.map Prod.snd) fd.retTy fd.outlives = true)
    (himpLinksValid : ∀ p ∈ gfd.implicitRegions,
      ∀ c ∈ (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions,
      gfd.outerRegionsOfImplicit p.2 ≠ [] →
      ∀ l ∈ finalImpLinksOf hfin p.2,
        ((substGFunDecl θ gfd).toSymbolicFunDecl.hasNonStaticMutSignature = true ∨
         (gLinkLLBCTy? θ c l).isSome = true) ∧
        (match l with
         | .symProj _ τ => (substGTySym θ τ).containsRegion c = true
         | .mutLoan _ _ => True))
    (hbig_noMut : ∀ p ∈ gfd.implicitRegions,
      1 < (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions.eraseDups.length →
      ∀ l ∈ finalImpLinksOf hfin p.2,
        match l with | .mutLoan _ _ => False | .symProj _ _ => True)
    (hremMatch : ∀ c ∈ (substGFunDecl θ gfd).toSymbolicFunDecl.nestedInnerRegionsDag,
      (substGFunDecl θ gfd).toSymbolicFunDecl.remSlotTysFor c =
        ((lowerPipeLinks gfd.tyParams θ (finalImpLinksOf hfin) c).filterMap
          (LLBCSharp.InternalLink.dataTy c)))
    (hnoMutRem : let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
      fd.hasNonStaticMutSignature = false → fd.remSlotTys = [] ∧ fd.remEdgeSlotTys = []) :
    let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
    let b := fd.hasNonStaticMutSignature || !fd.isPureShrCallee
    LLBCSharp.FinalSymDag fd
      (fanoutDagAbsIds gfd θ absIds (finalMainImpIdsOf hfin))
      (lowerFanoutAbsMap gfd.tyParams θ A_ext M_ext)
      (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ Ω₀))
      (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ Ω'))
      (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ Ω₁)) := by
  cases hfin with
  | @mk pipeIds mainImpIds A_out P_out M_out impLinks v_out A_sig staticId hlenPipe hlenImp hnodupAll
      hpipe₀ hret₀ hret' hlinksOrder houter_links hA_sig hΩ₁ _
      hstaticDisj hnoStaticReg hnoImpStatic hretShape =>
  let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
  let b := fd.hasNonStaticMutSignature || !fd.isPureShrCallee
  change LLBCSharp.FinalSymDag fd (fanoutDagAbsIds gfd θ absIds mainImpIds) _ _ _ _
  have hdag_unf : ¬ (LLBCSharp.nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy = [] ∧
      fd.outlives = []) := hdag
  have hwsUnf := LLBCSharp.wellShapedDagSig_unfold_ne hdag_unf hwsDag
  have hnd_fdRegs : fd.regions.Nodup := hwsUnf.1
  have hself : LLBCSharp.hasSelfNestedMut fd.params fd.retTy = false := by
    rw [← hasSelfNestedMutDagTys_eq_hasSelfNestedMut]; exact hwsUnf.2.1
  have hnest_eq := dagNestedInner_substGFunDecl_eq_multi hval hnd_id hnone himp_complete
    hnodupRegs hnoImpStatic hparamTvars hretTvars hparamExp hretExp hparamAdt hretAdt hparamDag hretDag hexpNoNest
  have hlenPipe' : (fanoutDagPipeIds gfd θ pipeIds).length = fd.nestedInnerRegionsDag.length :=
    fanoutDagPipeIds_length gfd θ hval hnd_id hnodupRegs hnone himp_complete hnoImpStatic
      hparamTvars hretTvars hparamExp hretExp hparamAdt hretAdt hparamDag hretDag hexpNoNest hlenPipe
  have hnodupAll' : (fanoutDagAbsIds gfd θ absIds mainImpIds ++ fanoutDagPipeIds gfd θ pipeIds).Nodup :=
    fanoutDagAllAbsIds_nodup gfd θ hlenPipe hlenImp hnodupAll
  have hpipe₀_c : ∀ p ∈ (fanoutDagPipeIds gfd θ pipeIds).zip fd.nestedInnerRegionsDag,
      ∃ A ∈ (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ Ω₀)).abs,
        A.absId = p.1 ∧ A.regions = [p.2] ∧
        A.projs.filter LLBCSharp.AbsProj.isPendingProjLoans =
          lowerFanoutDagPipeMap gfd.tyParams θ P_ext p.2 := by
    intro ⟨id_p, c⟩ hp
    rw [hnest_eq] at hp
    obtain ⟨pid, tp, r_tp, idx, hmem_zip, hzip_c, rfl, hne_list⟩ :=
      mem_fanoutDagPipeIds_zip_nested_inv pipeIds gfd.implicitRegions hlenPipe hp
    have himp_mem := (List.of_mem_zip hmem_zip).2
    have htp := mem_implicitRegions_iff.mp himp_mem
    have hp_zip_snd : (pid, r_tp) ∈ pipeIds.zip (gfd.implicitRegions.map Prod.snd) := by
      have hzip_map : ∀ {xs : List LLBCSharp.AbsId} {ys : List (TyParamDecl × LLBC.RegionVar)},
          (pid, (tp, r_tp)) ∈ xs.zip ys → (pid, r_tp) ∈ xs.zip (ys.map Prod.snd) := by
        intro xs ys h
        induction xs generalizing ys with
        | nil => cases h
        | cons x xs ih =>
          cases ys with
          | nil => cases h
          | cons y ys =>
            simp only [List.zip_cons_cons, List.mem_cons] at h ⊢
            rcases h with ⟨rfl, rfl⟩ | h'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ih h')
      exact hzip_map hmem_zip
    obtain ⟨A, hA_mem, hAid, hAregs, hAprojs⟩ := hpipe₀ (pid, r_tp) hp_zip_snd hne_list
    have hA_imp : A.isImplicit = true :=
      hpipeImp₀ A hA_mem ⟨r_tp, List.mem_map_of_mem himp_mem, hAregs⟩
    have hc_mem : c ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions := by
      have hmem_fst : ∀ {zs : List LLBC.RegionVar} {m : Nat}, (c, idx) ∈ zs.zipIdx m → c ∈ zs := by
        intro zs m hm
        induction zs generalizing m with
        | nil => cases hm
        | cons z zs ihz =>
          rw [List.zipIdx_cons, List.mem_cons] at hm
          rcases hm with ⟨rfl, _⟩ | hm'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ihz hm')
      exact List.mem_eraseDups.mp (hmem_fst hzip_c)
    have hmap_rt : mapRegion gfd.tyParams θ r_tp =
        (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions :=
      mapRegion_implicit hnodupRegs hnone θ htp.1 htp.2.2
    have hun : unmapRegion gfd.tyParams θ c = some (tp, r_tp) :=
      unmapRegion_implicit_eq hval hnd_id htp.1 htp.2.1 htp.2.2 hc_mem
    have hA_regs' : A.regions = [r_tp] := hAregs
    have hfanned : A.isFannedOut = true := by simp [GRegionAbs.isFannedOut, hA_imp, hA_regs']
    have her : A.isErased gfd.tyParams θ = false := by
      have hne_all : (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.isEmpty = false := by
        cases hall : (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions with
        | nil => rw [hall] at hc_mem; cases hc_mem
        | cons _ _ => rfl
      simp [GRegionAbs.isErased, hA_regs', hmap_rt, hne_all]
    let metaList := mkFanoutMeta gfd.tyParams θ Ω₀.abs
    let A_c := substGRegionAbsOne false (fun _ => 0) gfd.tyParams θ metaList A idx [c] (some c)
    have hfr_eq : A.fanoutRegions gfd.tyParams θ =
        (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups := by
      simp only [GRegionAbs.fanoutRegions, hA_regs', List.flatMap_singleton, mapRegionDedup, hmap_rt]
      exact eraseDups_eq_self_of_nodup (nodup_eraseDups _)
    have hAc_sub : A_c ∈ substGRegionAbsFanout? false (fun _ => 0) gfd.tyParams θ metaList A := by
      dsimp only [substGRegionAbsFanout?]
      rw [her, hfanned, hfr_eq]
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_map]
      exact ⟨(c, idx), hzip_c, rfl⟩
    have hAc_fan : A_c ∈ (substGStateFanout gfd.tyParams θ Ω₀).abs := by
      dsimp only [substGStateFanout, substGStateFanoutWith]
      rw [mem_substGAbsListFanout_iff]
      exact ⟨A, hA_mem, hAc_sub⟩
    have hAc_props : A_c.absId = fanoutAbsId pid idx ∧ A_c.regions = [c] ∧
        A_c.projs.filter LLBCSharp.AbsProj.isPendingProjLoans =
          lowerFanoutDagPipeMap gfd.tyParams θ P_ext c := by
      refine ⟨?_, rfl, ?_⟩
      · simp [A_c, substGRegionAbsOne, hAid]
      · dsimp only [A_c, substGRegionAbsOne, fanoutMappedProjs]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [filter_isPendingProjLoans_filterMap_substGAbsProjAt?, hAprojs]
        simp [lowerFanoutDagPipeMap, hun]
    cases hb : b
    · rw [taintAllNoPureShr_false]
      exact ⟨A_c, hAc_fan, hAc_props⟩
    · refine ⟨{ A_c with noPureShr := true }, ?_, hAc_props⟩
      rw [taintAllNoPureShr_abs]
      simp only [↓reduceIte, List.mem_map]
      have hc_not_st : A_c.regions.contains LLBCSharp.staticRegion = false := by
        change [c].contains LLBCSharp.staticRegion = false
        rw [Bool.eq_false_iff]
        intro hm
        have hst : LLBCSharp.staticRegion = c := List.mem_singleton.mp (List.contains_iff_mem.mp hm)
        rw [← hst] at hc_mem
        exact Bool.noConfusion
          ((mem_allRegions_iff_containsRegion.mp hc_mem).symm.trans (hval.not_containsStatic htp.1))
      refine ⟨A_c, hAc_fan, ?_⟩
      rw [hc_not_st]; simp
  have hret₀_c := projOutputGen_subst_dag_fanout b hval hnd_id hnodupRegs hnone hnoImpStatic
    hret₀ hretTvars hretExp hretAdt htvarSymRet
  have hret'_c := projOutputGen_subst_dag_fanout b hval hnd_id hnodupRegs hnone hnoImpStatic
    hret' hretTvars hretExp hretAdt htvarSymRet
  have hnested_unfold : ∀ ρ ∈ fd.nestedInnerRegionsDag,
      ∃ tp r_tp, (tp, r_tp) ∈ gfd.implicitRegions ∧ tp ∈ gfd.tyParams ∧ tp.noBorrows = false ∧
        tp.implicitRegion = some r_tp ∧ gfd.outerRegionsOfImplicit r_tp ≠ [] ∧
        ρ ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions := by
    intro ρ hρ
    rw [hnest_eq, List.mem_flatMap] at hρ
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
    have hun := unmapRegion_implicit_eq hval hnd_id htp hnb hreg hmem_ρ
    simp only [lowerPipeLinks, hun, List.mem_map] at hl
    rcases hl with ⟨gl, hgl, rfl⟩
    rcases (himpLinksValid (tp, r_tp) hm ρ hmem_ρ hne gl hgl).1 with hmut | hopt
    · exact Or.inl hmut
    · exact Or.inr (dataTy_substGInternalLink_isSome_of_gLinkLLBCTy? hopt)
  have hlinkTys : ∀ ρ ∈ fd.nestedInnerRegionsDag,
      ((lowerPipeLinks gfd.tyParams θ impLinks ρ).filterMap (LLBCSharp.InternalLink.dataTy ρ)) =
        fd.remSlotTysFor ρ :=
    fun c hc => (hremMatch c hc).symm
  have houter_links_c : ∀ ρ, ρ ∉ fd.nestedInnerRegionsDag →
      lowerPipeLinks gfd.tyParams θ impLinks ρ = [] := by
    intro ρ hnot
    dsimp only [lowerPipeLinks]
    cases hun : unmapRegion gfd.tyParams θ ρ with
    | none => rfl
    | some pair =>
      rcases pair with ⟨tp, r_tp⟩
      obtain ⟨htp, hnb, hreg, hmem_ρ⟩ := unmapRegion_some_mem hun
      have himp : (tp, r_tp) ∈ gfd.implicitRegions := mem_implicitRegions_iff.mpr ⟨htp, hnb, hreg⟩
      by_cases he : (gfd.outerRegionsOfImplicit r_tp).isEmpty
      · have hnil := houter_links r_tp (.inr (List.isEmpty_iff.mp he))
        simp [hnil]
      · exfalso; apply hnot
        rw [hnest_eq, List.mem_flatMap]
        exact ⟨(tp, r_tp), himp, by simp [he, hmem_ρ]⟩
  have hlinksOrder_c : ∀ ρ ∈ fd.nestedInnerRegionsDag,
      LLBCSharp.InternalLink.mutBeforeSymProjDag
        (lowerPipeLinks gfd.tyParams θ impLinks ρ) = true := by
    intro ρ hρ
    obtain ⟨tp, r_tp, hm, htp, hnb, hreg, _, hmem_ρ⟩ := hnested_unfold ρ hρ
    have hun := unmapRegion_implicit_eq hval hnd_id htp hnb hreg hmem_ρ
    simp only [lowerPipeLinks, hun]
    exact mutBeforeSymProjDag_substGInternalLink_multi hval (hlinksOrder (tp, r_tp) hm)
  have houtl_nil := outlivesChildrenFor_substGFunDecl_eq_nil_multi hval hnd_id hnone
    himp_complete hnodupRegs hnoImpStatic hparamTvars hretTvars hparamExp hretExp hparamAdt hretAdt
    hparamDag hretDag hexpNoNest hout htpOut
  have houtlLinksValid : ∀ r_long ∈ fd.regions,
      ∀ r_short ∈ LLBCSharp.outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
        fd.outerRegionsOfInnerDag fd.outlives r_long,
      ∀ l ∈ ([] : List LLBCSharp.InternalLink), (l.dataTy r_short).isSome = true := by
    intro r_long _ r_short hrs; rw [houtl_nil] at hrs; cases hrs
  have houtlLinkTys : ∀ r_long ∈ fd.regions,
      ∀ r_short ∈ LLBCSharp.outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
        fd.outerRegionsOfInnerDag fd.outlives r_long,
      (([] : List LLBCSharp.InternalLink).filterMap (LLBCSharp.InternalLink.dataTy r_short)) =
        fd.remEdgeSlotTysFor r_short r_long := by
    intro r_long _ r_short hrs; rw [houtl_nil] at hrs; cases hrs
  have houtlLinksOther : ∀ r_short r_long,
      ¬ (r_long ∈ fd.regions ∧
        r_short ∈ LLBCSharp.outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
          fd.outerRegionsOfInnerDag fd.outlives r_long) →
      ([] : List LLBCSharp.InternalLink) = [] := fun _ _ _ => rfl
  have houtlLinksOrder : ∀ r_long ∈ fd.regions,
      ∀ r_short ∈ LLBCSharp.outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
        fd.outerRegionsOfInnerDag fd.outlives r_long,
      LLBCSharp.InternalLink.mutBeforeSymProjDag ([] : List LLBCSharp.InternalLink) = true := by
    intro r_long _ r_short hrs; rw [houtl_nil] at hrs; cases hrs
  have houtlOutLinksOrder : ∀ r_short ∈ fd.regions,
      let outlChildren := LLBCSharp.outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
        fd.outerRegionsOfInnerDag fd.outlives
      LLBCSharp.InternalLink.mutBeforeSymProjDag
        ((fd.regions.filter (fun rl => (outlChildren rl).contains r_short)).flatMap
          (fun _ => ([] : List LLBCSharp.InternalLink))) = true := by
    intro r_short _
    have hfl : ((fd.regions.filter (fun rl => (LLBCSharp.outlivesChildrenFor fd.regions
        fd.nestedInnerRegionsDag fd.outerRegionsOfInnerDag fd.outlives rl).contains r_short)).flatMap
        (fun _ => ([] : List LLBCSharp.InternalLink))) = [] :=
      List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
    dsimp only; rw [hfl]; rfl
  have houtlInLinksOrder : ∀ r_long ∈ fd.regions,
      let outlChildren := LLBCSharp.outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
        fd.outerRegionsOfInnerDag fd.outlives
      LLBCSharp.InternalLink.mutBeforeSymProjDag
        ((outlChildren r_long).flatMap (fun _ => ([] : List LLBCSharp.InternalLink))) = true := by
    intro r_long _
    have hfl : ((LLBCSharp.outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
        fd.outerRegionsOfInnerDag fd.outlives r_long).flatMap
        (fun _ => ([] : List LLBCSharp.InternalLink))) = [] :=
      List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
    dsimp only; rw [hfl]; rfl
  have hparam_tv : ∀ τ ∈ gfd.params.map Prod.snd, tvarIn gfd.tyParams τ = true := by
    intro τ hτ; obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hτ; exact hparamTvars (x, _) hx
  have hparam_exp : ∀ τ ∈ gfd.params.map Prod.snd, explicitRegsIn gfd.regions τ = true := by
    intro τ hτ; obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hτ; exact hparamExp (x, _) hx
  have hparam_adt : ∀ τ ∈ gfd.params.map Prod.snd, adtTyArgsNoBorrows gfd.tyParams τ = true := by
    intro τ hτ; obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hτ; exact hparamAdt (x, _) hx
  have hA_exp : ExplicitProjsAtRegion gfd.tyParams θ
      (fun r => ((A_out r).1 ++ (A_ext r).1, (A_out r).2 ++ (A_ext r).2)) :=
    explicitProjsAtRegion_append
      (projOutputGen_explicitProjs hval hnd_id hnodupRegs hnone hret₀ hretTvars hretExp hretAdt)
      (initExternGenList_explicitProjs hval hnd_id hnodupRegs hnone hext hparam_tv hparam_exp hparam_adt)
  obtain ⟨hAo_meta, hPo_meta, hMo_meta⟩ := projOutputGen_regions_meta hret₀ hretExp
  obtain ⟨hAe_meta, hPe_meta, hMe_meta⟩ := initExternGenList_regions_meta hext hparam_exp
  have hA_meta := onlyAtRegions_append hAo_meta hAe_meta
  have hP_meta := projAtImplicit_append hPo_meta hPe_meta
  have hM_meta := projAtImplicit_append hMo_meta hMe_meta
  have himp_symProj_cr : ∀ p ∈ gfd.implicitRegions,
      ∀ c ∈ (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions,
      ∀ l ∈ impLinks p.2, match l with
        | .symProj _ τ => (substGTySym θ τ).containsRegion c = true
        | .mutLoan _ _ => True := by
    intro ⟨tp, r_tp⟩ hm c hc_mem l hl
    cases l with
    | mutLoan _ _ => trivial
    | symProj σ τ =>
      by_cases h0 : gfd.outerRegionsOfImplicit r_tp = []
      · have hnil := houter_links r_tp (.inr h0)
        rw [hnil] at hl; cases hl
      · exact (himpLinksValid (tp, r_tp) hm c hc_mem h0 (.symProj σ τ) hl).2
  have hA_sig_build := buildGenAbsList_subst_dag_fanout b absIds pipeIds mainImpIds
    (fun r => ((A_out r).1 ++ (A_ext r).1, (A_out r).2 ++ (A_ext r).2))
    (fun r => P_out r ++ P_ext r) (fun r => M_out r ++ M_ext r) impLinks
    hlenAbs hlenPipe hlenImp hnodupAll hval hnd_id hnodupRegs hnone himp_complete
    hnoStaticReg hnoImpStatic
    hparamTvars hretTvars hparamExp hretExp hparamAdt hretAdt hparamDag hretDag hexpNoNest
    hout htpOut hA_exp hA_meta hP_meta hM_meta houter_links hbig_noMut himp_symProj_cr
  dsimp only at hA_sig_build
  have ⟨hnoW_sig, hnoE_sig⟩ := buildGenAbsList_noWait_noEdge
    (fun r => ((A_out r).1 ++ (A_ext r).1, (A_out r).2 ++ (A_ext r).2))
    (fun r => P_out r ++ P_ext r) (fun r => M_out r ++ M_ext r) (fun _ => []) impLinks
    hlenPipe hlenImp hnodupRegs hstaticDisj
  have hA_sig_c : (taintAllNoPureShr b { LLBCSharp.State.empty with
      abs := substGAbsListFanout false (fun _ => 0) gfd.tyParams θ A_sig }).abs =
      LLBCSharp.buildDagAbsList fd.regions fd.nestedInnerRegionsDag
        (fanoutDagAbsIds gfd θ absIds mainImpIds) (fanoutDagPipeIds gfd θ pipeIds)
        fd.outerRegionsOfInnerDag fd.outlives
        (fun ρ => (lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap LLBCSharp.InternalLink.pipeVals)
        (fun ρ => lowerFanoutDagPipeMap gfd.tyParams θ (fun r => P_out r ++ P_ext r) ρ ++
          (lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap (LLBCSharp.InternalLink.pipeProjs ρ))
        (fun ρ => (lowerFanoutAbsMap gfd.tyParams θ
            (fun r => ((A_out r).1 ++ (A_ext r).1, (A_out r).2 ++ (A_ext r).2))
            (fun r => M_out r ++ M_ext r) ρ).1 ++
          (lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap LLBCSharp.InternalLink.mainVals)
        (fun ρ => (lowerFanoutAbsMap gfd.tyParams θ
            (fun r => ((A_out r).1 ++ (A_ext r).1, (A_out r).2 ++ (A_ext r).2))
            (fun r => M_out r ++ M_ext r) ρ).2 ++
          (lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap (LLBCSharp.InternalLink.mainProjs ρ))
        (fun _ => []) (fun _ _ => []) (fun _ _ => []) b ++
      LLBCSharp.mkStaticOutAbs (fanoutAbsId staticId 0)
        (lowerFanoutAbsMap gfd.tyParams θ A_out M_out LLBCSharp.staticRegion).1 := by
    rw [hA_sig,
      substGAbsListFanout_append_mkStaticOutGAbs false (fun _ => 0) θ hnoImpStatic _ staticId
        (A_out LLBCSharp.staticRegion).1 hnoW_sig hnoE_sig,
      taintAllNoPureShr_abs_append_mkStaticOutAbs, hA_sig_build]
    congr 1
    simp [lowerFanoutAbsMap, unmapRegion_static_none hval, substGVal]
  have hΩ₁_eq := substGStateFanoutWith_finalSymState false (fun _ => 0) b gfd θ
    v_out A_sig _ hA_sig_c
  change taintAllNoPureShr b (substGStateFanout gfd.tyParams θ _) = _ at hΩ₁_eq
  rw [← hΩ₁] at hΩ₁_eq
  rw [hΩ₁_eq]
  have hA_sig_dag :
      LLBCSharp.buildDagAbsList fd.regions fd.nestedInnerRegionsDag
        (fanoutDagAbsIds gfd θ absIds mainImpIds) (fanoutDagPipeIds gfd θ pipeIds)
        fd.outerRegionsOfInnerDag fd.outlives
        (fun ρ => (lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap LLBCSharp.InternalLink.pipeVals)
        (fun ρ => lowerFanoutDagPipeMap gfd.tyParams θ (fun r => P_out r ++ P_ext r) ρ ++
          (lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap (LLBCSharp.InternalLink.pipeProjs ρ))
        (fun ρ => (lowerFanoutAbsMap gfd.tyParams θ
            (fun r => ((A_out r).1 ++ (A_ext r).1, (A_out r).2 ++ (A_ext r).2))
            (fun r => M_out r ++ M_ext r) ρ).1 ++
          (lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap LLBCSharp.InternalLink.mainVals)
        (fun ρ => (lowerFanoutAbsMap gfd.tyParams θ
            (fun r => ((A_out r).1 ++ (A_ext r).1, (A_out r).2 ++ (A_ext r).2))
            (fun r => M_out r ++ M_ext r) ρ).2 ++
          (lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap (LLBCSharp.InternalLink.mainProjs ρ))
        (fun _ => []) (fun _ _ => []) (fun _ _ => []) b ++
      LLBCSharp.mkStaticOutAbs (fanoutAbsId staticId 0)
        (lowerFanoutAbsMap gfd.tyParams θ A_out M_out LLBCSharp.staticRegion).1 =
      (let outlChildren := LLBCSharp.outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
        fd.outerRegionsOfInnerDag fd.outlives
      LLBCSharp.buildDagAbsList fd.regions fd.nestedInnerRegionsDag
        (fanoutDagAbsIds gfd θ absIds mainImpIds) (fanoutDagPipeIds gfd θ pipeIds)
        fd.outerRegionsOfInnerDag fd.outlives
        (fun ρ => (lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap LLBCSharp.InternalLink.pipeVals)
        (fun ρ => lowerFanoutDagPipeMap gfd.tyParams θ P_out ρ ++
          lowerFanoutDagPipeMap gfd.tyParams θ P_ext ρ ++
          (lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap (LLBCSharp.InternalLink.pipeProjs ρ))
        (fun ρ => (lowerFanoutAbsMap gfd.tyParams θ A_out M_out ρ).1 ++
          (lowerFanoutAbsMap gfd.tyParams θ A_ext M_ext ρ).1 ++
          (lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap LLBCSharp.InternalLink.mainVals ++
          (outlChildren ρ).flatMap (fun _ => ([] : List LLBCSharp.InternalLink).flatMap LLBCSharp.InternalLink.mainVals) ++
          (fd.regions.filter (fun rl => (outlChildren rl).contains ρ)).flatMap
            (fun _ => ([] : List LLBCSharp.InternalLink).flatMap LLBCSharp.InternalLink.pipeVals))
        (fun ρ => (lowerFanoutAbsMap gfd.tyParams θ A_out M_out ρ).2 ++
          (lowerFanoutAbsMap gfd.tyParams θ A_ext M_ext ρ).2 ++
          (lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap (LLBCSharp.InternalLink.mainProjs ρ) ++
          (outlChildren ρ).flatMap (fun rs => ([] : List LLBCSharp.InternalLink).flatMap (LLBCSharp.InternalLink.mainProjs rs)) ++
          (fd.regions.filter (fun rl => (outlChildren rl).contains ρ)).flatMap
            (fun _ => ([] : List LLBCSharp.InternalLink).flatMap (LLBCSharp.InternalLink.pipeProjs ρ)))
        (fun _ => []) (fun _ _ => []) (fun _ _ => []) b) ++
      LLBCSharp.mkStaticOutAbs (fanoutAbsId staticId 0)
        (lowerFanoutAbsMap gfd.tyParams θ A_out M_out LLBCSharp.staticRegion).1 := by
    congr 1
    have hnil_fl : ∀ {α β : Type _} (l : List α), l.flatMap (fun _ => ([] : List β)) = [] :=
      fun l => List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
    simp only [lowerFanoutDagPipeMap_append,
      lowerFanoutAbsMap_append hnodupRegs hnone hnoImpStatic hAo_meta hAe_meta hMo_meta hMe_meta,
      List.flatMap_nil]
    have hfn1 : (fun ρ =>
        (lowerFanoutAbsMap gfd.tyParams θ A_out M_out ρ).1 ++
          (lowerFanoutAbsMap gfd.tyParams θ A_ext M_ext ρ).1 ++
          (lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap LLBCSharp.InternalLink.mainVals) =
      (fun ρ =>
        (lowerFanoutAbsMap gfd.tyParams θ A_out M_out ρ).1 ++
          (lowerFanoutAbsMap gfd.tyParams θ A_ext M_ext ρ).1 ++
          (lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap LLBCSharp.InternalLink.mainVals ++
          (LLBCSharp.outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
            fd.outerRegionsOfInnerDag fd.outlives ρ).flatMap (fun _ => ([] : List LLBCSharp.Val)) ++
          (fd.regions.filter (fun rl => (LLBCSharp.outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
            fd.outerRegionsOfInnerDag fd.outlives rl).contains ρ)).flatMap (fun _ => ([] : List LLBCSharp.Val))) := by
      funext ρ; rw [hnil_fl, hnil_fl]; simp only [List.append_nil]
    have hfn2 : (fun ρ =>
        (lowerFanoutAbsMap gfd.tyParams θ A_out M_out ρ).2 ++
          (lowerFanoutAbsMap gfd.tyParams θ A_ext M_ext ρ).2 ++
          (lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap (LLBCSharp.InternalLink.mainProjs ρ)) =
      (fun ρ =>
        (lowerFanoutAbsMap gfd.tyParams θ A_out M_out ρ).2 ++
          (lowerFanoutAbsMap gfd.tyParams θ A_ext M_ext ρ).2 ++
          (lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap (LLBCSharp.InternalLink.mainProjs ρ) ++
          (LLBCSharp.outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
            fd.outerRegionsOfInnerDag fd.outlives ρ).flatMap (fun _ => ([] : List LLBCSharp.AbsProj)) ++
          (fd.regions.filter (fun rl => (LLBCSharp.outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
            fd.outerRegionsOfInnerDag fd.outlives rl).contains ρ)).flatMap (fun _ => ([] : List LLBCSharp.AbsProj))) := by
      funext ρ; rw [hnil_fl, hnil_fl]; simp only [List.append_nil]
    rw [hfn1, hfn2]
  have hstaticDisj' : fanoutAbsId staticId 0 ∉
      fanoutDagAbsIds gfd θ absIds mainImpIds ++ fanoutDagPipeIds gfd θ pipeIds :=
    fanoutAbsId_zero_not_mem_fanoutDagAllAbsIds gfd θ hstaticDisj
  have hnoStaticReg' : fd.regions.contains LLBCSharp.staticRegion = false := by
    rw [substGFunDecl_regions]
    exact instRegions_not_contains_static θ hnoStaticReg
  have hretShape' : fd.retTy.staticShapeOk = true := by
    have hfd_ret : fd.retTy = substGTySym θ gfd.retTy := rfl
    rw [hfd_ret]
    exact substGTySym_staticShapeOk_multi hval hretShape
  exact LLBCSharp.FinalSymDag.mk (outlLinks := fun _ => []) hdag hself hlenPipe' hnodupAll'
    hpipe₀_c hret₀_c hret'_c hlinksValid hlinkTys houter_links_c hlinksOrder_c
    houtlLinksValid houtlLinkTys houtlLinksOther houtlLinksOrder
    houtlOutLinksOrder houtlInLinksOrder hnoMutRem hA_sig_dag
    hstaticDisj' hnoStaticReg' hretShape'

/-! ## Section 4: `dag_nonempty`, `InitExternGenList` Extractor, & `remSlotTys` Helpers -/

/-- Extract `InitExternGenList` from an `InitSymGen` derivation. -/
def initExternOf {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj} {paramVals : List GVal} {Ω₀ : GState} :
    InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀ →
      InitExternGenList gfd.tyParams { } (gfd.params.map Prod.snd) A_ext P_ext M_ext
  | .mk (hext := he) .. => he

mutual
private theorem hasBorrows_llbc_false_of_allRegions_eq_nil :
    ∀ {τ : LLBC.Ty}, τ.allRegions = [] → τ.hasBorrows = false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .ref _ _, h | .refMut _ _, h => by simp [LLBC.Ty.allRegions] at h
  | .unsafeCell τ', h => hasBorrows_llbc_false_of_allRegions_eq_nil (τ := τ') h
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [LLBC.Ty.allRegions, List.append_eq_nil_iff] at h
    simp [LLBC.Ty.hasBorrows, hasBorrows_llbc_false_of_allRegions_eq_nil h.1,
      hasBorrows_llbc_false_of_allRegions_eq_nil h.2]
  | .adt (.mk nm args szm m fl rs bms), h => by
    simp only [LLBC.Ty.allRegions, LLBC.AdtSpec.allRegions_eq,
      LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs, List.append_eq_nil_iff] at h
    rcases h with ⟨rfl, hargs⟩
    simp [LLBC.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq,
      LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs,
      allRegionsList_eq_nil_imp_hasBorrows_false hargs]
termination_by τ => sizeOf τ
decreasing_by all_goals (simp_wf; try omega)

private theorem allRegionsList_eq_nil_imp_hasBorrows_false :
    ∀ {xs : LLBC.TyList}, xs.allRegions = [] → xs.hasBorrows = false
  | .nil, _ => rfl
  | .cons x xs, h => by
    simp only [LLBC.TyList.allRegions, List.append_eq_nil_iff] at h
    simp [LLBC.TyList.hasBorrows, hasBorrows_llbc_false_of_allRegions_eq_nil h.1,
      allRegionsList_eq_nil_imp_hasBorrows_false h.2]
termination_by xs => sizeOf xs
decreasing_by all_goals (simp_wf; try omega)
end

private theorem hasBorrows_false_of_allRegions_eq_nil
    {τ : LLBCSharp.Ty} (h : τ.allRegions = []) : τ.hasBorrows = false := by
  have h1 : (LLBCSharp.ofSymbolicTy τ).allRegions = [] := by
    rw [← allRegions_toSymbolicTy, LLBCSharp.toSymbolicTy_ofSymbolicTy]; exact h
  have h2 := hasBorrows_llbc_false_of_allRegions_eq_nil h1
  rw [← LLBCSharp.toSymbolicTy_ofSymbolicTy τ, hasBorrows_toSymbolicTy]
  exact h2

/-- Whenever some borrow-bearing instantiated `tp` (free of `'static`) has `tp.outlivesRegions ≠ []`,
    the instantiated concrete `fd.outlives` is non-empty. -/
theorem outlives_substGFunDecl_ne_nil_fanout
    (gfd : GFunDecl) (θ : TySubst)
    {tp : TyParamDecl}
    (htp : tp ∈ gfd.tyParams)
    (hnc : (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    (hbor : (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = true)
    (hne : tp.outlivesRegions ≠ []) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.outlives ≠ [] := by
  intro h0
  rw [substGFunDecl_outlives] at h0
  simp only [instOutlives, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at h0
  have hns_eq : (LLBCSharp.toSymbolicTy (θ tp.id)).nonStaticRegions =
      (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions :=
    LLBCSharp.Ty.nonStaticRegions_eq_allRegions (by simp [hnc])
  cases hregs : (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions with
  | nil =>
    have hnb := hasBorrows_false_of_allRegions_eq_nil hregs
    rw [hnb] at hbor; cases hbor
  | cons ρ_in _ =>
    have hm := h0.2 tp htp ρ_in
      (List.mem_eraseDups.mpr (by rw [hns_eq, hregs]; exact List.mem_cons_self))
    cases ho : tp.outlivesRegions with
    | nil => exact hne ho
    | cons _ _ => simp [ho] at hm

/-- Either non-empty instantiated `fd.outlives` or an active nested implicit pipe makes
    `¬ (fd.nestedInnerRegionsDag = [] ∧ fd.outlives = [])` hold under `ValidTySubstMulti`. -/
theorem dag_nonempty_of_substGFunDecl_fanout
    (gfd : GFunDecl) (θ : TySubst)
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hnoImpStatic : gfd.tyParams.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (hparamTvars : ∀ p ∈ gfd.params, tvarIn gfd.tyParams p.2 = true)
    (hretTvars : tvarIn gfd.tyParams gfd.retTy = true)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true)
    (hretExp : explicitRegsIn gfd.regions gfd.retTy = true)
    (hparamDag : ∀ p ∈ gfd.params, gtyDagShapeOk gfd.tyParams p.2 = true)
    (hretDag : gtyDagShapeOk gfd.tyParams gfd.retTy = true)
    (hparamAdt : ∀ p ∈ gfd.params, adtTyArgsNoBorrows gfd.tyParams p.2 = true)
    (hretAdt : adtTyArgsNoBorrows gfd.tyParams gfd.retTy = true)
    (hexpNoNest : explicitNotNestedInMut gfd = true)
    (hact : (substGFunDecl θ gfd).toSymbolicFunDecl.outlives ≠ [] ∨
      ∃ p ∈ gfd.implicitRegions, gfd.outerRegionsOfImplicit p.2 ≠ [] ∧
        (LLBCSharp.toSymbolicTy (θ p.1.id)).hasBorrows = true) :
    let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
    ¬ (fd.nestedInnerRegionsDag = [] ∧ fd.outlives = []) := by
  intro fd hboth
  rcases hact with hout | ⟨⟨tp, r_tp⟩, hm, houter, hbor⟩
  · exact hout hboth.2
  · have hnest_eq := dagNestedInner_substGFunDecl_eq_multi hval hnd_id hnone himp_complete
      hnodupRegs hnoImpStatic hparamTvars hretTvars hparamExp hretExp hparamAdt hretAdt hparamDag hretDag hexpNoNest
    cases hregs : (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions with
    | nil =>
      have h0 := hasBorrows_false_of_allRegions_eq_nil hregs
      rw [h0] at hbor; cases hbor
    | cons c _ =>
      have hc_in : c ∈ fd.nestedInnerRegionsDag := by
        rw [hnest_eq, List.mem_flatMap]
        have hne : (gfd.outerRegionsOfImplicit r_tp).isEmpty = false := by
          cases he : (gfd.outerRegionsOfImplicit r_tp).isEmpty
          · rfl
          · exact absurd (List.isEmpty_iff.mp he) houter
        exact ⟨(tp, r_tp), hm, by simp [hne, hregs]⟩
      rw [hboth.1] at hc_in
      cases hc_in

private theorem hasMutBorrows_true_of_collectNestedOuterRegionsDag_ne_nil (c : LLBC.RegionVar)
    {τ : LLBCSharp.Ty} (h : τ.collectNestedOuterRegionsDag c ≠ []) :
    τ.hasMutBorrows = true := by
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ =>
    simp [LLBCSharp.Ty.collectNestedOuterRegionsDag] at h
  | refMut _ _ => rfl
  | ref _ τ ih | unsafeCell τ ih =>
    exact ih h
  | pair τ₀ τ₁ ih₀ ih₁ | sum τ₀ τ₁ ih₀ ih₁ =>
    have hnot : ¬ (τ₀.collectNestedOuterRegionsDag c = [] ∧ τ₁.collectNestedOuterRegionsDag c = []) := by
      intro ⟨h0, h1⟩
      apply h
      simp only [LLBCSharp.Ty.collectNestedOuterRegionsDag, h0, h1, List.append_nil]
      rfl
    by_cases h0 : τ₀.collectNestedOuterRegionsDag c = []
    · dsimp only [LLBCSharp.Ty.hasMutBorrows]
      rw [Bool.or_eq_true]; exact .inr (ih₁ (fun h1 => hnot ⟨h0, h1⟩))
    · dsimp only [LLBCSharp.Ty.hasMutBorrows]
      rw [Bool.or_eq_true]; exact .inl (ih₀ h0)

/-- Whenever `fd.nestedInnerRegionsDag` is non-empty, `fd.hasMutSignature = true`. -/
theorem hasMutSignature_substGFunDecl_true_of_nestedInner_fanout
    {fd : LLBCSharp.FunDecl} {c : LLBC.RegionVar}
    (hc : c ∈ fd.nestedInnerRegionsDag) :
    fd.hasMutSignature = true := by
  have hne : LLBCSharp.outerRegionsOfInnerDag ((fd.params.map Prod.snd).map (fun τ => ("", τ))) fd.retTy c ≠ [] := by
    intro h0
    have hf := (List.mem_filter.mp hc).2
    simp only [LLBCSharp.isNestedInnerRegionDag, List.map_map, Function.comp_def] at hf
    simp only [List.map_map, Function.comp_def] at h0
    simp [h0] at hf
  simp only [LLBCSharp.FunDecl.hasMutSignature, Bool.or_eq_true, List.any_eq_true]
  by_cases hret : fd.retTy.collectNestedOuterRegionsDag c = []
  · by_cases hpar : fd.params.any (fun (_, τ) => τ.hasMutBorrows) = true
    · exact .inl (.inr (List.any_eq_true.mp hpar))
    · exfalso; apply hne
      rw [LLBCSharp.outerRegionsOfInnerDag, ← List.isEmpty_iff, eraseDups_eq_nil_iff,
        List.append_eq_nil_iff, List.flatMap_eq_nil_iff]
      refine ⟨fun p hp => ?_, hret⟩
      rw [List.mem_map] at hp
      obtain ⟨τ, hτ, rfl⟩ := hp
      rw [List.mem_map] at hτ
      obtain ⟨⟨x, τ'⟩, hmem, rfl⟩ := hτ
      cases hne_τ : τ'.collectNestedOuterRegionsDag c with
      | nil => simp [hne_τ]
      | cons _ _ =>
        exfalso
        exact hpar (List.any_eq_true.mpr ⟨(x, τ'), hmem,
          hasMutBorrows_true_of_collectNestedOuterRegionsDag_ne_nil c (by simp [hne_τ])⟩)
  · exact .inr (hasMutBorrows_true_of_collectNestedOuterRegionsDag_ne_nil c hret)

private theorem collectNestedOuterRegionsDag_nil_of_hasBorrows_false (c : LLBC.RegionVar) :
    ∀ {τ : LLBCSharp.Ty}, τ.hasBorrows = false → τ.collectNestedOuterRegionsDag c = [] := by
  intro τ h
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ => rfl
  | ref _ _ _ | refMut _ _ _ => simp [LLBCSharp.Ty.hasBorrows] at h
  | unsafeCell _ ih => exact ih h
  | pair τ₀ τ₁ ih₀ ih₁ | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.collectNestedOuterRegionsDag, ih₀ h.1, ih₁ h.2]

private theorem hasNonStaticMutBorrows_true_of_collectNestedOuterRegionsDag_ne_nil (c : LLBC.RegionVar)
    {τ : LLBCSharp.Ty} (hshape : τ.staticShapeOk = true)
    (h : τ.collectNestedOuterRegionsDag c ≠ []) :
    τ.hasNonStaticMutBorrows = true := by
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ =>
    simp [LLBCSharp.Ty.collectNestedOuterRegionsDag] at h
  | ref ρ τ ih =>
    dsimp only [LLBCSharp.Ty.staticShapeOk] at hshape
    dsimp only [LLBCSharp.Ty.collectNestedOuterRegionsDag] at h
    split at hshape
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hshape
      exact False.elim (h (collectNestedOuterRegionsDag_nil_of_hasBorrows_false c hshape.1))
    · simp only [Bool.and_eq_true] at hshape
      exact ih hshape.2 h
  | unsafeCell τ ih =>
    simp only [LLBCSharp.Ty.staticShapeOk, Bool.and_eq_true] at hshape
    exact ih hshape.2 h
  | refMut ρ τ _ =>
    dsimp only [LLBCSharp.Ty.staticShapeOk] at hshape
    by_cases hst : (ρ == LLBCSharp.staticRegion) = true
    · rw [hst] at hshape
      simp only [↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hshape
      exfalso
      apply h
      dsimp only [LLBCSharp.Ty.collectNestedOuterRegionsDag]
      rw [hshape.1, collectNestedOuterRegionsDag_nil_of_hasBorrows_false c hshape.1]
      simp
    · have hne : (ρ != LLBCSharp.staticRegion) = true := by
        cases h0 : ρ == LLBCSharp.staticRegion
        · simp [bne, h0]
        · exact absurd h0 hst
      simp [LLBCSharp.Ty.hasNonStaticMutBorrows, hne]
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.staticShapeOk, Bool.and_eq_true] at hshape
    by_cases h0 : τ₀.collectNestedOuterRegionsDag c = []
    · have h1 : τ₁.collectNestedOuterRegionsDag c ≠ [] := fun h1 => h (by
        simp [LLBCSharp.Ty.collectNestedOuterRegionsDag, h0, h1])
      simp [LLBCSharp.Ty.hasNonStaticMutBorrows, ih₁ hshape.2 h1]
    · simp [LLBCSharp.Ty.hasNonStaticMutBorrows, ih₀ hshape.1 h0]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.staticShapeOk, Bool.and_eq_true] at hshape
    by_cases h0 : τ₀.collectNestedOuterRegionsDag c = []
    · have h1 : τ₁.collectNestedOuterRegionsDag c ≠ [] := fun h1 => h (by
        simp [LLBCSharp.Ty.collectNestedOuterRegionsDag, h0, h1])
      simp [LLBCSharp.Ty.hasNonStaticMutBorrows, ih₁ hshape.2 h1]
    · simp [LLBCSharp.Ty.hasNonStaticMutBorrows, ih₀ hshape.1.2 h0]

/-- Whenever `fd.nestedInnerRegionsDag` is non-empty and `fd`'s signature types satisfy
    `Ty.staticShapeOk`, `fd.hasNonStaticMutSignature = true`. -/
theorem hasNonStaticMutSignature_substGFunDecl_true_of_nestedInner_fanout
    {fd : LLBCSharp.FunDecl} {c : LLBC.RegionVar}
    (hc : c ∈ fd.nestedInnerRegionsDag)
    (hparamShape : ∀ p ∈ fd.params, p.2.staticShapeOk = true)
    (hretShape : fd.retTy.staticShapeOk = true) :
    fd.hasNonStaticMutSignature = true := by
  have hne : LLBCSharp.outerRegionsOfInnerDag ((fd.params.map Prod.snd).map (fun τ => ("", τ))) fd.retTy c ≠ [] := by
    intro h0
    have hf := (List.mem_filter.mp hc).2
    simp only [LLBCSharp.isNestedInnerRegionDag, List.map_map, Function.comp_def] at hf
    simp only [List.map_map, Function.comp_def] at h0
    simp [h0] at hf
  simp only [LLBCSharp.FunDecl.hasNonStaticMutSignature, Bool.or_eq_true, List.any_eq_true]
  by_cases hret : fd.retTy.collectNestedOuterRegionsDag c = []
  · by_cases hpar : fd.params.any (fun (_, τ) => τ.hasNonStaticMutBorrows) = true
    · exact .inl (.inr (List.any_eq_true.mp hpar))
    · exfalso; apply hne
      rw [LLBCSharp.outerRegionsOfInnerDag, ← List.isEmpty_iff, eraseDups_eq_nil_iff,
        List.append_eq_nil_iff, List.flatMap_eq_nil_iff]
      refine ⟨fun p hp => ?_, hret⟩
      rw [List.mem_map] at hp
      obtain ⟨τ, hτ, rfl⟩ := hp
      rw [List.mem_map] at hτ
      obtain ⟨⟨x, τ'⟩, hmem, rfl⟩ := hτ
      cases hne_τ : τ'.collectNestedOuterRegionsDag c with
      | nil => simp [hne_τ]
      | cons _ _ =>
        exfalso
        exact hpar (List.any_eq_true.mpr ⟨(x, τ'), hmem,
          hasNonStaticMutBorrows_true_of_collectNestedOuterRegionsDag_ne_nil c
            (hparamShape (x, τ') hmem) (by simp [hne_τ])⟩)
  · exact .inr (hasNonStaticMutBorrows_true_of_collectNestedOuterRegionsDag_ne_nil c hretShape hret)

/-! ## Section 4: Single-Region (`ValidTySubst`) ↔ Fan-Out (`substGAbsListFanout`) Bridge -/

namespace SingleRegBridge

def keptImpMainIds (gfd : GFunDecl) (θ : TySubst) (mainImpIds : List LLBCSharp.AbsId) :
    List LLBCSharp.AbsId :=
  ((mainImpIds.zip gfd.implicitRegions).filter (fun (_, (tp, _)) =>
    (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows)).map Prod.fst

def flatAbsIds (gfd : GFunDecl) (θ : TySubst) (absIds mainImpIds : List LLBCSharp.AbsId) :
    List LLBCSharp.AbsId :=
  absIds ++ keptImpMainIds gfd θ mainImpIds

def keptPipeIds (gfd : GFunDecl) (θ : TySubst) (pipeIds : List LLBCSharp.AbsId) :
    List LLBCSharp.AbsId :=
  ((pipeIds.zip gfd.implicitRegions).filter (fun (_, (tp, r_tp)) =>
    (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows &&
    !(gfd.outerRegionsOfImplicit r_tp).isEmpty)).map Prod.fst

def dagAllAbsIds (gfd : GFunDecl) (θ : TySubst)
    (absIds pipeIds mainImpIds : List LLBCSharp.AbsId) : List LLBCSharp.AbsId :=
  absIds ++
    (((pipeIds.zip mainImpIds).zip gfd.implicitRegions).flatMap fun ((id_p, id_m), (tp, r_tp)) =>
      if (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows then
        if (gfd.outerRegionsOfImplicit r_tp).isEmpty then [id_m] else [id_p, id_m]
      else [])

def lowerFlatAbsMap (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst)
    (A : LLBC.RegionVar → List GVal × List GAbsProj) (M : LLBC.RegionVar → List GAbsProj) :
    LLBC.RegionVar → List LLBCSharp.Val × List LLBCSharp.AbsProj :=
  fun r =>
    match tps.find? (fun tp =>
        !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [r]) with
    | some tp =>
      match tp.implicitRegion with
      | some r_tp =>
        let projs := M r_tp
        let extraVals : List LLBCSharp.Val :=
          if expandRefMut then
            projs.filterMap fun
              | .projBorrows σ τ R =>
                let R' := R.flatMap (mapRegion tps θ)
                match substGTySym θ τ with
                | .refMut _ τ_in =>
                  if !R'.isEmpty && !τ_in.hasBorrows then some (.borrowMut (loanOf σ) (.ignored τ_in)) else none
                | _ => none
              | .projLoans σ τ R =>
                let R' := R.flatMap (mapRegion tps θ)
                match substGTySym θ τ with
                | .refMut _ τ_in =>
                  if !R'.isEmpty && !τ_in.hasBorrows then some (.loanMut (loanOf σ) τ_in) else none
                | _ => none
              | _ => none
          else []
        let mappedProjs : List LLBCSharp.AbsProj :=
          if expandRefMut then
            projs.filterMap fun p =>
              match p with
              | .projBorrows _ τ R =>
                let R' := R.flatMap (mapRegion tps θ)
                match substGTySym θ τ with
                | .refMut _ τ_in =>
                  if !R'.isEmpty && !τ_in.hasBorrows then none else substGAbsProj? tps θ p
                | _ => substGAbsProj? tps θ p
              | .projLoans _ τ R =>
                let R' := R.flatMap (mapRegion tps θ)
                match substGTySym θ τ with
                | .refMut _ τ_in =>
                  if !R'.isEmpty && !τ_in.hasBorrows then none else substGAbsProj? tps θ p
                | _ => substGAbsProj? tps θ p
              | _ => substGAbsProj? tps θ p
          else projs.filterMap (substGAbsProj? tps θ)
        (extraVals, mappedProjs)
      | none => ([], [])
    | none =>
      ((A r).1.map (substGValWith expandRefMut loanOf θ),
       (A r).2.filterMap (substGAbsProj? tps θ))

def lowerDagPipeMap (tps : List TyParamDecl) (θ : TySubst)
    (P : LLBC.RegionVar → List GAbsProj) : LLBC.RegionVar → List LLBCSharp.AbsProj :=
  fun r =>
    match tps.find? (fun tp =>
        !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [r]) with
    | some tp =>
      match tp.implicitRegion with
      | some r_tp => (P r_tp).filterMap (substGAbsProj? tps θ)
      | none => []
    | none => []

def lowerPipeLinks (tps : List TyParamDecl) (θ : TySubst)
    (impLinks : LLBC.RegionVar → List GInternalLink) :
    LLBC.RegionVar → List LLBCSharp.InternalLink :=
  fun c =>
    match tps.find? (fun tp =>
        !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [c]) with
    | some tp =>
      match tp.implicitRegion with
      | some r_tp => (impLinks r_tp).map (SubstInitFinalDagFanout.substGInternalLink θ)
      | none => []
    | none => []

def shiftRegionAbs0 (A : LLBCSharp.RegionAbs) : LLBCSharp.RegionAbs :=
  { A with
    absId := fanoutAbsId A.absId 0
    waitsOn := A.waitsOn.map (fanoutAbsId · 0)
    edgeOutTys := A.edgeOutTys.map (fun (id, tys) => (fanoutAbsId id 0, tys)) }

theorem list_map_inj {α β : Type} {f : α → β} (hf : Function.Injective f) :
    ∀ {l₁ l₂ : List α}, l₁.map f = l₂.map f → l₁ = l₂
  | [], [], _ => rfl
  | _ :: _, [], h | [], _ :: _, h => by cases h
  | _ :: _, _ :: _, h => by injection h with hhd htl; rw [hf hhd, list_map_inj hf htl]

theorem list_filterMap_congr {α β : Type} {f g : α → Option β} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.filterMap f = xs.filterMap g
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h x List.mem_cons_self,
      list_filterMap_congr fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem list_flatMap_congr_mem {α β : Type} (f g : α → List β) :
    ∀ (xs : List α), (∀ x ∈ xs, f x = g x) → xs.flatMap f = xs.flatMap g
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h x List.mem_cons_self,
      list_flatMap_congr_mem f g xs fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem list_nodup_of_map {α β : Type} (f : α → β) :
    ∀ {xs : List α}, (xs.map f).Nodup → xs.Nodup
  | [], _ => .nil
  | _ :: _, h => by
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun hx => h.1 (List.mem_map_of_mem hx), list_nodup_of_map f h.2⟩

theorem shiftRegionAbs0_inj : Function.Injective shiftRegionAbs0 := by
  intro ⟨id₁, r₁, v₁, p₁, w₁, e₁, n₁⟩ ⟨id₂, r₂, v₂, p₂, w₂, e₂, n₂⟩ h
  dsimp only [shiftRegionAbs0] at h
  injection h with hid hr hv hp hw he hn; subst hr hv hp hn
  have hid' := (fanoutAbsId_inj hid).1
  have hw' : w₁ = w₂ := list_map_inj (fun _ _ h0 => (fanoutAbsId_inj h0).1) hw
  have he' : e₁ = e₂ := list_map_inj
    (fun ⟨_, _⟩ ⟨_, _⟩ h0 => by
      injection h0 with ha ht; subst ht; exact congrArg (·, _) (fanoutAbsId_inj ha).1) he
  subst hid' hw' he'; rfl

theorem allRegions_cases_of_validTySubst {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    {tp : TyParamDecl} (htp : tp ∈ tps) :
    ((LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = false ∧
      (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions = []) ∨
    ∃ c, (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = true ∧
      (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions = [c] := by
  have hv := hval tp htp
  let τ := LLBCSharp.toSymbolicTy (θ tp.id)
  cases hr : τ.allRegions with
  | nil =>
    refine .inl ⟨?_, rfl⟩
    have hno : ∀ t : LLBCSharp.Ty, t.flatMut = true → t.isFlatSymForget = true →
        t.allRegions = [] → t.hasBorrows = false := by
      intro t; induction t with
      | bool | int | unit | rawPtr _ => intros; rfl
      | ref _ _ | refMut _ _ => intro _ _ h; simp [LLBCSharp.Ty.allRegions] at h
      | unsafeCell _ _ => intro hf _ _; simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at hf; exact hf
      | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
        intro hf hg ha
        simp only [LLBCSharp.Ty.flatMut, LLBCSharp.Ty.isFlatSymForget, Bool.and_eq_true] at hf hg
        simp only [LLBCSharp.Ty.allRegions, List.append_eq_nil_iff] at ha
        simp [LLBCSharp.Ty.hasBorrows, ih₀ hf.1 hg.1 ha.1, ih₁ hf.2 hg.2 ha.2]
      | adt _ =>
        intro _ hg ha
        simp only [LLBCSharp.Ty.isFlatSymForget, Bool.not_eq_true'] at hg
        simp only [LLBCSharp.Ty.allRegions, LLBC.AdtSpec.allRegions_eq, List.append_eq_nil_iff] at ha
        simp [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq, ha.1, hg]
    exact hno τ hv.2.1 hv.2.2.1 hr
  | cons c tl =>
    have hlen : τ.allRegions.length ≤ 1 := hv.2.2.2.2.1
    rw [hr] at hlen
    cases tl with
    | cons _ _ => simp at hlen
    | nil =>
      refine .inr ⟨c, ?_, rfl⟩
      cases hb : τ.hasBorrows
      · rw [SubstInitFinalDagFanout.allRegions_eq_nil_of_hasBorrows_false hb] at hr; cases hr
      · rfl

theorem mapRegionDedup_eq_mapRegion_of_validTySubst {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (r : LLBC.RegionVar) : mapRegionDedup tps θ r = mapRegion tps θ r := by
  dsimp only [mapRegionDedup, mapRegion]
  cases hfind : tps.find? (fun tp => tp.implicitRegion == some r) with
  | none => rfl
  | some tp =>
    change (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups =
      (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions
    rcases allRegions_cases_of_validTySubst hval (List.mem_of_find?_eq_some hfind) with ⟨_, hr⟩ | ⟨_, _, hr⟩ <;>
      (rw [hr]; rfl)

theorem mapRegion_singleton_cases_of_validTySubst {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (r : LLBC.RegionVar) : mapRegion tps θ r = [] ∨ ∃ c, mapRegion tps θ r = [c] := by
  dsimp only [mapRegion]
  cases hfind : tps.find? (fun tp => tp.implicitRegion == some r) with
  | none => exact .inr ⟨r, rfl⟩
  | some tp =>
    rcases allRegions_cases_of_validTySubst hval (List.mem_of_find?_eq_some hfind) with ⟨_, hr⟩ | ⟨c, _, hr⟩
    · exact .inl hr
    · exact .inr ⟨c, hr⟩

theorem fanoutRegions_singleton_of_validTySubst {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    {A : GRegionAbs} {r : LLBC.RegionVar} (hAr : A.regions = [r]) :
    A.fanoutRegions tps θ = mapRegion tps θ r := by
  simp only [GRegionAbs.fanoutRegions, hAr, List.flatMap_singleton,
    mapRegionDedup_eq_mapRegion_of_validTySubst hval r]
  rcases mapRegion_singleton_cases_of_validTySubst hval r with h0 | ⟨c, hc⟩
  · rw [h0]; rfl
  · rw [hc]; rfl

private theorem mkFanoutMeta_find?_of_nodup {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) :
    ∀ {As : List GRegionAbs}, (As.map GRegionAbs.absId).Nodup →
      (∀ B ∈ As, ∃ r, B.regions = [r] ∧ (B.isImplicit = false → mapRegion tps θ r = [r])) →
      ∀ tid : LLBCSharp.AbsId,
        (((As.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId).contains tid = false ∧
          (mkFanoutMeta tps θ As).find? (fun e => e.1 == tid) = none) ∨
        (((As.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId).contains tid = true ∧
          ∃ dstF dstR, (mkFanoutMeta tps θ As).find? (fun e => e.1 == tid) = some (tid, dstF, dstR, 1))
  | [], _, _, _ => .inl ⟨rfl, rfl⟩
  | B :: Bs, hnd, hregs, tid => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have ih := mkFanoutMeta_find?_of_nodup hval hnd.2 (fun C hC => hregs C (List.mem_cons_of_mem _ hC)) tid
    obtain ⟨r, hBr, _⟩ := hregs B List.mem_cons_self
    unfold mkFanoutMeta
    rw [List.filterMap_cons, List.filter_cons]
    cases her : B.isErased tps θ
    · have hcnt : B.fanoutCount tps θ = 1 := by
        dsimp only [GRegionAbs.fanoutCount]; rw [her]; simp only [Bool.false_eq_true, ↓reduceIte]
        cases hf : B.isFannedOut
        · rfl
        · rw [fanoutRegions_singleton_of_validTySubst hval hBr]
          have himp : B.isImplicit = true := by
            dsimp only [GRegionAbs.isFannedOut] at hf; exact (Bool.and_eq_true _ _ |>.mp hf).1
          rcases mapRegion_singleton_cases_of_validTySubst hval r with h0 | ⟨c, hc⟩
          · dsimp only [GRegionAbs.isErased] at her; simp [himp, hBr, h0] at her
          · simp [hc]
      rw [hcnt]
      simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.contains_cons, List.find?_cons]
      by_cases heq : B.absId == tid
      · have hBeq := beq_iff_eq.mp heq; subst hBeq
        exact .inr ⟨by simp, B.isFannedOut, B.regions, by simp⟩
      · have hbf : (B.absId == tid) = false := Bool.eq_false_iff.mpr heq
        have hbf' : (tid == B.absId) = false := beq_false_of_ne fun h => heq (h ▸ beq_self_eq_true _)
        rw [hbf, hbf', Bool.false_or]
        exact ih
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ih

private theorem flatMap_mapFanoutTargetIds_eq_filter_map {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    {As : List GRegionAbs} (hnd : (As.map GRegionAbs.absId).Nodup)
    (hregs : ∀ B ∈ As, ∃ r, B.regions = [r] ∧ (B.isImplicit = false → mapRegion tps θ r = [r]))
    (srcF : Bool) (srcR : List LLBC.RegionVar) (xs : List LLBCSharp.AbsId) :
    xs.flatMap (mapFanoutTargetIds (mkFanoutMeta tps θ As) srcF srcR 0) =
      (xs.filter (((As.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId).contains ·)).map
        (fanoutAbsId · 0) := by
  induction xs with
  | nil => rfl
  | cons tid rest ih =>
    rw [List.flatMap_cons, List.filter_cons, ih]
    rcases mkFanoutMeta_find?_of_nodup hval hnd hregs tid with ⟨hf, hnone⟩ | ⟨ht, dstF, dstR, hsome⟩
    · rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte, mapFanoutTargetIds, hnone]; rfl
    · rw [ht]; simp only [↓reduceIte, List.map_cons, mapFanoutTargetIds, hsome]
      cases dstF <;> cases (srcF && (srcR == dstR)) <;> rfl

private theorem substGRegionAbsFanout?_eq_shiftRegionAbs0 {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    {As : List GRegionAbs} (hnd : (As.map GRegionAbs.absId).Nodup)
    (hregs : ∀ B ∈ As, ∃ r, B.regions = [r] ∧ (B.isImplicit = false → mapRegion tps θ r = [r]))
    {A : GRegionAbs} (hA : A ∈ As)
    (hproj : ∀ r, A.regions = [r] → ∀ c, mapRegion tps θ r = [c] →
      (A.isImplicit = false → A.projs.filterMap (substGAbsProjDedup? tps θ) = A.projs.filterMap (substGAbsProj? tps θ)) ∧
      (A.isImplicit = true → A.projs.filterMap (substGAbsProjAt? tps θ c) = A.projs.filterMap (substGAbsProj? tps θ))) :
    let keptIds := (As.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    substGRegionAbsFanout? false (fun _ => 0) tps θ (mkFanoutMeta tps θ As) A =
      ((substGRegionAbs? tps θ keptIds A).toList).map shiftRegionAbs0 := by
  intro keptIds
  obtain ⟨r, hAr, hexp_r⟩ := hregs A hA
  dsimp only [substGRegionAbsFanout?, substGRegionAbs?, substGRegionAbsWith?]
  cases her : A.isErased tps θ
  · simp only [Bool.false_eq_true, ↓reduceIte, Option.toList_some, List.map_singleton]
    have hw := flatMap_mapFanoutTargetIds_eq_filter_map hval hnd hregs A.isFannedOut A.regions A.waitsOn
    have he := flatMap_mapFanoutTargetIds_eq_filter_map hval hnd hregs A.isFannedOut A.regions A.edgeOutIds
    have hfr := fanoutRegions_singleton_of_validTySubst hval hAr
    cases himp : A.isImplicit
    · have hmr := hexp_r himp
      have hfo : A.isFannedOut = false := by simp [GRegionAbs.isFannedOut, himp]
      have hp := (hproj r hAr r hmr).1 himp
      have hcond : (if A.isFannedOut = true then
          (A.fanoutRegions tps θ).zipIdx.map fun (c, idx) =>
            substGRegionAbsOne false (fun _ => 0) tps θ (mkFanoutMeta tps θ As) A idx [c] (some c)
        else [substGRegionAbsOne false (fun _ => 0) tps θ (mkFanoutMeta tps θ As) A 0 (A.fanoutRegions tps θ) none]) =
        [substGRegionAbsOne false (fun _ => 0) tps θ (mkFanoutMeta tps θ As) A 0 (A.fanoutRegions tps θ) none] := by
        rw [hfo]; rfl
      rw [hcond]
      dsimp only [substGRegionAbsOne, fanoutExtraVals, fanoutMappedProjs, shiftRegionAbs0]
      rw [hw, he, hfr, hmr, hp, hAr]; simp [keptIds, hmr, List.map_map, Function.comp_def]
    · have hfo : A.isFannedOut = true := by simp [GRegionAbs.isFannedOut, himp, hAr]
      rcases mapRegion_singleton_cases_of_validTySubst hval r with h0 | ⟨c, hmr⟩
      · dsimp only [GRegionAbs.isErased] at her; simp [himp, hAr, h0] at her
      · have hp := (hproj r hAr c hmr).2 himp
        have hcond : (if A.isFannedOut = true then
            (A.fanoutRegions tps θ).zipIdx.map fun (c, idx) =>
              substGRegionAbsOne false (fun _ => 0) tps θ (mkFanoutMeta tps θ As) A idx [c] (some c)
          else [substGRegionAbsOne false (fun _ => 0) tps θ (mkFanoutMeta tps θ As) A 0 (A.fanoutRegions tps θ) none]) =
          [substGRegionAbsOne false (fun _ => 0) tps θ (mkFanoutMeta tps θ As) A 0 [c] (some c)] := by
          rw [hfo, hfr, hmr]; rfl
        rw [hcond]
        dsimp only [substGRegionAbsOne, fanoutExtraVals, fanoutMappedProjs, shiftRegionAbs0]
        rw [hw, he, hp, hAr]; simp [keptIds, hmr, List.map_map, Function.comp_def]
  · rfl

theorem substGAbsListFanout_eq_map_shiftRegionAbs0 {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    {As : List GRegionAbs} (hnd : (As.map GRegionAbs.absId).Nodup)
    (hregs : ∀ B ∈ As, ∃ r, B.regions = [r] ∧ (B.isImplicit = false → mapRegion tps θ r = [r]))
    (hprojs : ∀ B ∈ As, ∀ r, B.regions = [r] → ∀ c, mapRegion tps θ r = [c] →
      (B.isImplicit = false → B.projs.filterMap (substGAbsProjDedup? tps θ) = B.projs.filterMap (substGAbsProj? tps θ)) ∧
      (B.isImplicit = true → B.projs.filterMap (substGAbsProjAt? tps θ c) = B.projs.filterMap (substGAbsProj? tps θ))) :
    let keptIds := (As.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    substGAbsListFanout false (fun _ => 0) tps θ As =
      (As.filterMap (substGRegionAbs? tps θ keptIds)).map shiftRegionAbs0 := by
  intro keptIds
  have haux : ∀ (n : Nat) (sub : List GRegionAbs), sub.length ≤ n → (∀ B ∈ sub, B ∈ As) →
      substGAbsListFanoutAux false (fun _ => 0) tps θ (mkFanoutMeta tps θ As) sub =
        (sub.filterMap (substGRegionAbs? tps θ keptIds)).map shiftRegionAbs0 := by
    intro n; induction n with
    | zero => intro sub hlen _; cases sub with | nil => rfl | cons _ _ => simp at hlen
    | succ n ih =>
      intro sub hlen hsub
      match sub with
      | [] => rfl
      | [A] =>
        have hA := substGRegionAbsFanout?_eq_shiftRegionAbs0 hval hnd hregs (hsub A List.mem_cons_self)
          (hprojs A (hsub A List.mem_cons_self))
        dsimp only [substGAbsListFanoutAux, List.filterMap_cons, List.filterMap_nil] at hA ⊢
        rw [hA]; cases substGRegionAbs? tps θ keptIds A <;> rfl
      | A₁ :: A₂ :: rest =>
        have h1 := substGRegionAbsFanout?_eq_shiftRegionAbs0 hval hnd hregs (hsub A₁ List.mem_cons_self)
          (hprojs A₁ (hsub A₁ List.mem_cons_self))
        have h2 := substGRegionAbsFanout?_eq_shiftRegionAbs0 hval hnd hregs
          (hsub A₂ (List.mem_cons_of_mem _ List.mem_cons_self))
          (hprojs A₂ (hsub A₂ (List.mem_cons_of_mem _ List.mem_cons_self)))
        dsimp only [substGAbsListFanoutAux] at h1 h2 ⊢
        split
        · next hpair =>
          have hp := hpair
          simp only [isFanoutPipeMainPair, GRegionAbs.isFannedOut, Bool.and_eq_true, beq_iff_eq] at hp
          have her_eq : A₁.isErased tps θ = A₂.isErased tps θ := by
            simp [GRegionAbs.isErased, hp.1.1.1.1.1.1, hp.1.1.1.2.1, hp.1.2]
          have htail := ih rest (by simp at hlen; omega)
            (fun X hX => hsub X (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hX)))
          rw [h1, h2, htail]
          dsimp only [List.filterMap_cons, substGRegionAbs?, substGRegionAbsWith?]
          rw [← her_eq]; cases A₁.isErased tps θ <;> rfl
        · have htail := ih (A₂ :: rest) (by simp at hlen; omega)
            (fun X hX => hsub X (List.mem_cons_of_mem _ hX))
          rw [h1, htail]; dsimp only [List.filterMap_cons]
          cases substGRegionAbs? tps θ keptIds A₁ <;> rfl
  exact haux As.length As (Nat.le_refl _) (fun _ h => h)

theorem buildDagAbsList_map_shiftRegionAbs0
    (regions nestedInner : List LLBC.RegionVar) (absIds pipeIds : List LLBCSharp.AbsId)
    (outerOf : LLBC.RegionVar → List LLBC.RegionVar)
    (outlives : List (LLBC.RegionVar × LLBC.RegionVar))
    (pipeVals : LLBC.RegionVar → List LLBCSharp.Val)
    (pipeProjs : LLBC.RegionVar → List LLBCSharp.AbsProj)
    (mainVals : LLBC.RegionVar → List LLBCSharp.Val)
    (mainProjs : LLBC.RegionVar → List LLBCSharp.AbsProj)
    (pipeChildTys : LLBC.RegionVar → List LLBCSharp.DataTy)
    (outerEdgeTys outlivesEdgeTys : LLBC.RegionVar → LLBC.RegionVar → List LLBCSharp.DataTy)
    (noPureShr : Bool) :
    (LLBCSharp.buildDagAbsList regions nestedInner absIds pipeIds outerOf outlives
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlivesEdgeTys noPureShr).map
      shiftRegionAbs0 =
    LLBCSharp.buildDagAbsList regions nestedInner
      (absIds.map (fanoutAbsId · 0)) (pipeIds.map (fanoutAbsId · 0)) outerOf outlives
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlivesEdgeTys noPureShr := by
  have hzip_sh : ∀ (ids : List LLBCSharp.AbsId) (rs : List LLBC.RegionVar),
      (ids.map (fanoutAbsId · 0)).zip rs = (ids.zip rs).map (fun (id, r) => (fanoutAbsId id 0, r)) := by
    intro ids; induction ids with
    | nil => intro _; rfl
    | cons _ _ ih => intro rs; cases rs with | nil => rfl | cons _ _ => simp [ih]
  have hlk_sh : ∀ (ps : List (LLBCSharp.AbsId × LLBC.RegionVar)) (ρ : LLBC.RegionVar),
      LLBCSharp.lookupDagAbsId? (ps.map (fun (id, r) => (fanoutAbsId id 0, r))) ρ =
        (LLBCSharp.lookupDagAbsId? ps ρ).map (fanoutAbsId · 0) := by
    intro ps ρ; induction ps with
    | nil => rfl
    | cons p ps ih =>
      rcases p with ⟨id, r⟩
      dsimp only [LLBCSharp.lookupDagAbsId?] at ih ⊢
      rw [List.map_cons, List.findSome?_cons, List.findSome?_cons]; dsimp only
      by_cases h : (r == ρ) = true
      · simp only [h, ↓reduceIte, Option.map_some]
      · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte]; exact ih
  have hgetD_sh : ∀ o : Option LLBCSharp.AbsId,
      ((o.map (fanoutAbsId · 0)).getD 0) = fanoutAbsId (o.getD 0) 0 := by intro o; cases o <;> rfl
  have hfm_id : ∀ (xs : List LLBC.RegionVar) (ps : List (LLBCSharp.AbsId × LLBC.RegionVar)),
      xs.filterMap (LLBCSharp.lookupDagAbsId? (ps.map (fun (id, r) => (fanoutAbsId id 0, r)))) =
        (xs.filterMap (LLBCSharp.lookupDagAbsId? ps)).map (fanoutAbsId · 0) := by
    intro xs ps; induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filterMap_cons, hlk_sh ps x]; cases LLBCSharp.lookupDagAbsId? ps x <;> simp [ih]
  have hfm_edge : ∀ (xs : List LLBC.RegionVar) (ps : List (LLBCSharp.AbsId × LLBC.RegionVar))
      (tys : LLBC.RegionVar → List LLBCSharp.DataTy),
      xs.filterMap (fun r =>
        (LLBCSharp.lookupDagAbsId? (ps.map (fun (id, r') => (fanoutAbsId id 0, r'))) r).map
          fun id => (id, tys r)) =
      (xs.filterMap (fun r => (LLBCSharp.lookupDagAbsId? ps r).map fun id => (id, tys r))).map
        (fun (id, t) => (fanoutAbsId id 0, t)) := by
    intro xs ps tys; induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filterMap_cons, hlk_sh ps x]; cases LLBCSharp.lookupDagAbsId? ps x <;> simp [ih]
  dsimp only [LLBCSharp.buildDagAbsList]
  rw [List.map_flatMap, hzip_sh absIds regions, hzip_sh pipeIds nestedInner]
  refine list_flatMap_congr_mem _ _ regions fun ρ _ => ?_
  rw [hlk_sh (absIds.zip regions) ρ, hgetD_sh,
    hfm_id (LLBCSharp.outlivesChildrenFor regions nestedInner outerOf outlives ρ) (absIds.zip regions),
    hfm_edge, hfm_edge]
  split
  · rw [hlk_sh (pipeIds.zip nestedInner) ρ, hgetD_sh, hfm_id]; simp [shiftRegionAbs0, List.map_append]
  · simp [shiftRegionAbs0, List.map_append]

theorem find?_zip_unique_fst {α β : Type} [BEq β] [LawfulBEq β]
    {ids : List α} {rs : List β} (hlen : ids.length = rs.length)
    (hnd : rs.Nodup) {i : Nat} (hi : i < rs.length) :
    ((ids.zip rs).find? (fun p => p.2 == rs[i])).map Prod.fst = some (ids[i]'(hlen ▸ hi)) := by
  induction ids generalizing rs i with
  | nil => cases rs <;> simp at hlen hi
  | cons id ids ih =>
    cases rs with
    | nil => simp at hlen
    | cons r rs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen; rw [List.nodup_cons] at hnd
      cases i with
      | zero => simp
      | succ j =>
        have hj : j < rs.length := Nat.lt_of_succ_lt_succ hi
        have hne : (r == rs[j]) = false := beq_false_of_ne fun h => hnd.1 (h ▸ List.getElem_mem hj)
        simp only [List.zip_cons_cons, List.find?_cons, List.getElem_cons_succ, hne]
        exact ih hlen hnd.2 hj

theorem buildGenAbsList_absIds_nodup (gfd : GFunDecl)
    (absIds pipeIds mainImpIds : List LLBCSharp.AbsId)
    (A_main : LLBC.RegionVar → List GVal × List GAbsProj)
    (P_pipe M_imp : LLBC.RegionVar → List GAbsProj)
    (impLinks : LLBC.RegionVar → List GInternalLink)
    (hlenAbs : absIds.length = gfd.regions.length)
    (hlenPipe : pipeIds.length = gfd.implicitRegions.length)
    (hlenImp : mainImpIds.length = gfd.implicitRegions.length)
    (hnodupAll : (absIds ++ pipeIds ++ mainImpIds).Nodup)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup) :
    ((buildGenAbsList gfd absIds pipeIds mainImpIds A_main P_pipe M_imp (fun _ => []) impLinks).map
      GRegionAbs.absId).Nodup := by
  let imps := gfd.implicitRegions.map Prod.snd
  have hnd_imp : imps.Nodup := (List.nodup_append.mp hnodupRegs).2.1
  have hnd_ab := (List.nodup_append.mp hnodupAll).1
  have hnd_pm : (pipeIds ++ mainImpIds).Nodup := by
    rw [List.nodup_append]
    exact ⟨(List.nodup_append.mp hnd_ab).2.1, (List.nodup_append.mp hnodupAll).2.1,
      fun x hx y hy hxy => (List.nodup_append.mp hnodupAll).2.2 x (List.mem_append_right _ hx) y hy hxy⟩
  dsimp only [buildGenAbsList]
  rw [List.map_append, List.map_map]
  have hexp_ids : (absIds.zip gfd.regions).map
      ((GRegionAbs.absId) ∘ fun (p : LLBCSharp.AbsId × LLBC.RegionVar) =>
        ({ absId := p.1, regions := [p.2], vals := (A_main p.2).1, projs := (A_main p.2).2,
           waitsOn := [],
           edgeOutIds := (imps.filter (fun r_in => (gfd.outerRegionsOfImplicit r_in).contains p.2)).filterMap
             fun r_in => ((pipeIds.zip imps).find? (fun q => q.2 == r_in)).map Prod.fst,
           isImplicit := false, isPipe := false } : GRegionAbs)) = absIds :=
    List.map_fst_zip (Nat.le_of_eq hlenAbs)
  rw [hexp_ids, List.nodup_append]
  let mkImp : LLBC.RegionVar → List GRegionAbs := fun r_tp =>
    let outers := (gfd.outerRegionsOfImplicit r_tp).filterMap (fun ρ =>
      ((absIds.zip gfd.regions).find? (fun p => p.2 == ρ)).map Prod.fst)
    let id_main := (((mainImpIds.zip imps).find? (fun p => p.2 == r_tp)).map Prod.fst).getD 0
    if outers.isEmpty then
      [{ absId := id_main, regions := [r_tp], vals := (impLinks r_tp).flatMap GInternalLink.mainVals,
         projs := M_imp r_tp ++ (impLinks r_tp).flatMap (GInternalLink.mainProjs r_tp),
         waitsOn := [], edgeOutIds := [], isImplicit := true, isPipe := false }]
    else
      let id_pipe := (((pipeIds.zip imps).find? (fun p => p.2 == r_tp)).map Prod.fst).getD 0
      [{ absId := id_pipe, regions := [r_tp], vals := [] ++ (impLinks r_tp).flatMap GInternalLink.pipeVals,
         projs := P_pipe r_tp ++ (impLinks r_tp).flatMap (GInternalLink.pipeProjs r_tp),
         waitsOn := outers, edgeOutIds := [id_main], isImplicit := true, isPipe := true },
       { absId := id_main, regions := [r_tp], vals := (impLinks r_tp).flatMap GInternalLink.mainVals,
         projs := M_imp r_tp ++ (impLinks r_tp).flatMap (GInternalLink.mainProjs r_tp),
         waitsOn := [id_pipe], edgeOutIds := [], isImplicit := true, isPipe := false }]
  have himp_go : ∀ (rs : List LLBC.RegionVar) (pids mids : List LLBCSharp.AbsId)
      (hlp : pids.length = rs.length) (hlm : mids.length = rs.length), (pids ++ mids).Nodup →
      (∀ i (hi : i < rs.length),
        ((pipeIds.zip imps).find? (fun p => p.2 == rs[i])).map Prod.fst = some (pids[i]'(hlp ▸ hi)) ∧
        ((mainImpIds.zip imps).find? (fun p => p.2 == rs[i])).map Prod.fst = some (mids[i]'(hlm ▸ hi))) →
      (((rs.flatMap mkImp).map GRegionAbs.absId).Nodup ∧
        ∀ x ∈ (rs.flatMap mkImp).map GRegionAbs.absId, x ∈ pids ++ mids) := by
    intro rs; induction rs with
    | nil => intro pids mids _ _ _ _; exact ⟨.nil, fun _ h => nomatch h⟩
    | cons r rs ih =>
      intro pids mids hlp hlm hnd hfind
      cases pids with
      | nil => simp at hlp
      | cons pid pids =>
        cases mids with
        | nil => simp at hlm
        | cons mid mids =>
          simp only [List.length_cons, Nat.succ.injEq] at hlp hlm
          rw [List.cons_append, List.nodup_cons] at hnd
          have hnd_m_mid : mid ∉ pids ++ mids := fun hm => by
            rcases List.mem_append.mp hm with hp | hm'
            · exact (List.nodup_append.mp hnd.2).2.2 mid hp mid List.mem_cons_self rfl
            · exact (List.nodup_cons.mp (List.nodup_append.mp hnd.2).2.1).1 hm'
          have hnd_tail : (pids ++ mids).Nodup := List.nodup_append.mpr
            ⟨(List.nodup_append.mp hnd.2).1, (List.nodup_cons.mp (List.nodup_append.mp hnd.2).2.1).2,
             fun a ha b hb => (List.nodup_append.mp hnd.2).2.2 a ha b (List.mem_cons_of_mem _ hb)⟩
          have hne_pm : pid ≠ mid := fun h => hnd.1 (h ▸ List.mem_append_right _ List.mem_cons_self)
          have hnd_p_tail : pid ∉ pids ++ mids := fun hm => by
            rcases List.mem_append.mp hm with hp | hm'
            · exact hnd.1 (List.mem_append_left _ hp)
            · exact hnd.1 (List.mem_append_right _ (List.mem_cons_of_mem _ hm'))
          obtain ⟨hfp0, hfm0⟩ := hfind 0 (Nat.zero_lt_succ _)
          dsimp only [List.getElem_cons_zero] at hfp0 hfm0
          obtain ⟨ih_nd, ih_sub⟩ := ih pids mids hlp hlm hnd_tail
            (fun i hi => hfind (i + 1) (Nat.succ_lt_succ hi))
          rw [List.flatMap_cons, List.map_append]
          have hhead : ((mkImp r).map GRegionAbs.absId = [mid] ∨
              (mkImp r).map GRegionAbs.absId = [pid, mid]) := by
            dsimp only [mkImp]; rw [hfm0, hfp0]; split
            · exact .inl rfl
            · exact .inr rfl
          rcases hhead with hh | hh <;> rw [hh]
          · refine ⟨List.nodup_cons.mpr ⟨fun h => hnd_m_mid (ih_sub _ h), ih_nd⟩, fun x hx => ?_⟩
            rcases List.mem_cons.mp hx with rfl | htl
            · exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
            · rcases List.mem_append.mp (ih_sub x htl) with hp | hm
              · exact List.mem_cons_of_mem _ (List.mem_append_left _ hp)
              · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hm))
          · refine ⟨List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨fun h => hnd_m_mid (ih_sub _ h), ih_nd⟩⟩,
              fun x hx => ?_⟩
            · rcases List.mem_cons.mp h with rfl | htl
              · exact hne_pm rfl
              · exact hnd_p_tail (ih_sub _ htl)
            · rcases List.mem_cons.mp hx with rfl | hx'
              · exact List.mem_cons_self
              · rcases List.mem_cons.mp hx' with rfl | htl
                · exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
                · rcases List.mem_append.mp (ih_sub x htl) with hp | hm
                  · exact List.mem_cons_of_mem _ (List.mem_append_left _ hp)
                  · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hm))
  obtain ⟨himp_nd, himp_sub⟩ := himp_go imps pipeIds mainImpIds
    (by simpa [imps] using hlenPipe) (by simpa [imps] using hlenImp) hnd_pm
    (fun i hi => ⟨find?_zip_unique_fst (by simpa [imps] using hlenPipe) hnd_imp hi,
                  find?_zip_unique_fst (by simpa [imps] using hlenImp) hnd_imp hi⟩)
  refine ⟨(List.nodup_append.mp hnd_ab).1, himp_nd, fun a ha b hb hab => ?_⟩
  subst hab
  rcases List.mem_append.mp (himp_sub a hb) with hp | hm
  · exact (List.nodup_append.mp hnd_ab).2.2 a ha a hp rfl
  · exact (List.nodup_append.mp hnodupAll).2.2 a (List.mem_append_left _ ha) a hm rfl

theorem unmapRegion_eq_find?_of_validTySubst {gfd : GFunDecl} {θ : TySubst}
    (hval : ValidTySubst gfd.tyParams gfd.regions θ)
    (himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true)
    (ρ : LLBC.RegionVar) :
    unmapRegion gfd.tyParams θ ρ =
      (gfd.tyParams.find? fun tp =>
        !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [ρ]).bind
        (fun tp => tp.implicitRegion.map (tp, ·)) := by
  dsimp only [unmapRegion]
  suffices hfind : gfd.tyParams.find? (fun tp =>
      !tp.noBorrows && tp.implicitRegion.isSome &&
      (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.contains ρ) =
    gfd.tyParams.find? (fun tp =>
      !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [ρ]) by rw [hfind]
  have hgo : ∀ xs : List TyParamDecl, (∀ tp ∈ xs, tp ∈ gfd.tyParams) →
      xs.find? (fun tp =>
        !tp.noBorrows && tp.implicitRegion.isSome &&
        (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.contains ρ) =
      xs.find? (fun tp =>
        !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [ρ]) := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons tp rest ih =>
      intro hsub
      have htp := hsub tp List.mem_cons_self
      have hpred : (!tp.noBorrows && tp.implicitRegion.isSome &&
          (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.contains ρ) =
        (!tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [ρ]) := by
        cases hnb : tp.noBorrows
        · rw [himp_complete tp htp hnb]
          rcases allRegions_cases_of_validTySubst hval htp with ⟨_, hr⟩ | ⟨c, _, hr⟩
          · rw [hr]; rfl
          · rw [hr]
            by_cases hc : c = ρ
            · subst hc; simp
            · simp [hc, Ne.symm hc]
        · rfl
      simp only [List.find?_cons, hpred]
      cases (!tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [ρ])
      · exact ih fun y hy => hsub y (List.mem_cons_of_mem _ hy)
      · rfl
  exact hgo gfd.tyParams fun _ h => h

theorem fanoutDagAbsIds_eq_map_flatAbsIds {gfd : GFunDecl} {θ : TySubst}
    (hval : ValidTySubst gfd.tyParams gfd.regions θ)
    (absIds mainImpIds : List LLBCSharp.AbsId) :
    fanoutDagAbsIds gfd θ absIds mainImpIds =
      (flatAbsIds gfd θ absIds mainImpIds).map (fanoutAbsId · 0) := by
  dsimp only [fanoutDagAbsIds, flatAbsIds, keptImpMainIds]
  rw [List.map_append]; congr 1
  have hgo : ∀ ps : List (LLBCSharp.AbsId × (TyParamDecl × LLBC.RegionVar)),
      (∀ p ∈ ps, p.2.1 ∈ gfd.tyParams) →
      (ps.flatMap fun (mid, (tp, _)) =>
        (List.range (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.length).map (fanoutAbsId mid)) =
      ((ps.filter fun (_, (tp, _)) => (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows).map Prod.fst).map
        (fanoutAbsId · 0) := by
    intro ps; induction ps with
    | nil => intro _; rfl
    | cons p rest ih =>
      rcases p with ⟨mid, tp, r_tp⟩
      intro hsub
      have htp : tp ∈ gfd.tyParams := hsub (mid, tp, r_tp) List.mem_cons_self
      rw [List.flatMap_cons, List.filter_cons, ih (fun q hq => hsub q (List.mem_cons_of_mem _ hq))]
      rcases allRegions_cases_of_validTySubst hval htp with ⟨hb, hr⟩ | ⟨_, hb, hr⟩ <;> simp [hb, hr] <;> rfl
  exact hgo (mainImpIds.zip gfd.implicitRegions) fun p hp =>
    (mem_implicitRegions_iff.mp (List.of_mem_zip hp).2).1

theorem fanoutDagPipeIds_eq_map_keptPipeIds {gfd : GFunDecl} {θ : TySubst}
    (hval : ValidTySubst gfd.tyParams gfd.regions θ) (pipeIds : List LLBCSharp.AbsId) :
    fanoutDagPipeIds gfd θ pipeIds =
      (keptPipeIds gfd θ pipeIds).map (fanoutAbsId · 0) := by
  dsimp only [fanoutDagPipeIds, keptPipeIds]
  have hgo : ∀ ps : List (LLBCSharp.AbsId × (TyParamDecl × LLBC.RegionVar)),
      (∀ p ∈ ps, p.2.1 ∈ gfd.tyParams) →
      (ps.flatMap fun (pid, (tp, r_tp)) =>
        if (gfd.outerRegionsOfImplicit r_tp).isEmpty then []
        else (List.range (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.length).map (fanoutAbsId pid)) =
      ((ps.filter fun (_, (tp, r_tp)) =>
        (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows && !(gfd.outerRegionsOfImplicit r_tp).isEmpty).map
        Prod.fst).map (fanoutAbsId · 0) := by
    intro ps; induction ps with
    | nil => intro _; rfl
    | cons p rest ih =>
      rcases p with ⟨pid, tp, r_tp⟩
      intro hsub
      have htp : tp ∈ gfd.tyParams := hsub (pid, tp, r_tp) List.mem_cons_self
      rw [List.flatMap_cons, List.filter_cons, ih (fun q hq => hsub q (List.mem_cons_of_mem _ hq))]
      rcases allRegions_cases_of_validTySubst hval htp with ⟨hb, hr⟩ | ⟨_, hb, hr⟩ <;>
        cases he : (gfd.outerRegionsOfImplicit r_tp).isEmpty <;> simp [hb, hr, he] <;> rfl
  exact hgo (pipeIds.zip gfd.implicitRegions) fun p hp =>
    (mem_implicitRegions_iff.mp (List.of_mem_zip hp).2).1

theorem substGAbsProjAt?_eq_substGAbsProj?_of_singleton {tps : List TyParamDecl} {θ : TySubst}
    {r c : LLBC.RegionVar} (hmr : mapRegion tps θ r = [c]) {p : GAbsProj} (hp : p.regions = [r])
    (hcr : (substGTySym θ p.ty).containsRegion c = true) :
    substGAbsProjAt? tps θ c p = substGAbsProj? tps θ p := by
  cases p <;> dsimp only [GAbsProj.regions, GAbsProj.ty] at hp hcr <;> subst hp <;>
    simp [substGAbsProjAt?, substGAbsProj?, hmr, hcr]

theorem substGAbsProjDedup?_eq_substGAbsProj?_of_singleton {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    {r c : LLBC.RegionVar} (hmr : mapRegion tps θ r = [c]) {p : GAbsProj} (hp : p.regions = [r]) :
    substGAbsProjDedup? tps θ p = substGAbsProj? tps θ p := by
  have hmd := (mapRegionDedup_eq_mapRegion_of_validTySubst hval r).trans hmr
  cases p <;> dsimp only [GAbsProj.regions] at hp <;> subst hp <;>
    simp only [substGAbsProjDedup?, substGAbsProj?, List.flatMap_singleton, hmd, hmr] <;> rfl

theorem filter_isPendingProjLoans_filterMap_substGAbsProj? (tps : List TyParamDecl) (θ : TySubst) :
    ∀ ps : List GAbsProj,
      (ps.filterMap (substGAbsProj? tps θ)).filter LLBCSharp.AbsProj.isPendingProjLoans =
        (ps.filter GAbsProj.isPendingProjLoans).filterMap (substGAbsProj? tps θ)
  | [] => rfl
  | p :: ps => by
    have ih := filter_isPendingProjLoans_filterMap_substGAbsProj? tps θ ps
    cases p with
    | projLoans σ τ R | projBorrows σ τ R | pendingProjLoans ℓ τ R | pendingProjBorrows ℓ τ R =>
      simp only [List.filterMap_cons, List.filter_cons, GAbsProj.isPendingProjLoans, ↓reduceIte, Bool.false_eq_true]
      dsimp only [substGAbsProj?]
      by_cases he : (R.flatMap (mapRegion tps θ)).isEmpty = true <;>
        simp [he, List.filter_cons, LLBCSharp.AbsProj.isPendingProjLoans, ih]

private theorem initExternGen_A_projs_adt {tps : List TyParamDecl} {Ω : GState}
    {τ : GTy} {A : LLBC.RegionVar → List GVal × List GAbsProj}
    {P M : LLBC.RegionVar → List GAbsProj}
    (h : InitExternGen tps Ω τ A P M) :
    ∀ r, ∀ p ∈ (A r).2, ∃ σ s, p = .projBorrows σ (.adt s) [r] := by
  induction h with
  | symbolic _ | shared _ _ | mutPlain _ _ | mutNestedTvar _ _ _ _ _ _ | symProjTvar _ _ _ _ =>
    intro _ _ hp; cases hp
  | pair _ _ _ _ ih₀ ih₁ =>
    intro r p hp; exact (List.mem_append.mp hp).elim (ih₀ r p) (ih₁ r p)
  | @symProjAdt s σ _ _ _ =>
    intro r p hp; dsimp only at hp; split at hp
    · simp only [List.mem_singleton] at hp; exact ⟨σ, s, hp⟩
    · cases hp

theorem initExternGenList_A_projs_adt {tps : List TyParamDecl} {Ω : GState}
    {τs : List GTy} {A : LLBC.RegionVar → List GVal × List GAbsProj}
    {P M : LLBC.RegionVar → List GAbsProj}
    (h : InitExternGenList tps Ω τs A P M) :
    ∀ r, ∀ p ∈ (A r).2, ∃ σ s, p = .projBorrows σ (.adt s) [r] := by
  induction h with
  | nil => intro _ _ hp; cases hp
  | cons hh _ _ _ ih =>
    intro r p hp; exact (List.mem_append.mp hp).elim (initExternGen_A_projs_adt hh r p) (ih r p)

private theorem initExternGen_PM_tvar {tps : List TyParamDecl} {Ω : GState}
    {τ : GTy} {A : LLBC.RegionVar → List GVal × List GAbsProj}
    {P M : LLBC.RegionVar → List GAbsProj}
    (h : InitExternGen tps Ω τ A P M) :
    ∀ r, ∀ p ∈ P r ++ M r,
      ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some r ∧
        p.ty = .tvar tp.id ∧ p.regions = [r] := by
  induction h with
  | symbolic _ | shared _ _ | mutPlain _ _ | symProjAdt _ _ _ =>
    intro _ _ hp; cases hp
  | pair _ _ _ _ ih₀ ih₁ =>
    intro r p hp
    rcases List.mem_append.mp hp with hpP | hpM
    · rcases List.mem_append.mp hpP with h0 | h1
      · exact ih₀ r p (List.mem_append_left _ h0)
      · exact ih₁ r p (List.mem_append_left _ h1)
    · rcases List.mem_append.mp hpM with h0 | h1
      · exact ih₀ r p (List.mem_append_right _ h0)
      · exact ih₁ r p (List.mem_append_right _ h1)
  | @mutNestedTvar _ tp r_tp _ _ htp hnb hreg _ _ _ =>
    intro r p hp; dsimp only at hp
    by_cases hr : r == r_tp
    · have heq := beq_iff_eq.mp hr; subst heq
      simp only [beq_self_eq_true, ↓reduceIte, List.singleton_append, List.mem_cons,
        List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact ⟨tp, htp, hnb, hreg, rfl, rfl⟩
    · simp [hr] at hp
  | @symProjTvar tp r_tp _ htp hnb hreg _ =>
    intro r p hp; dsimp only at hp
    by_cases hr : r == r_tp
    · have heq := beq_iff_eq.mp hr; subst heq
      simp only [beq_self_eq_true, ↓reduceIte, List.nil_append, List.mem_singleton] at hp
      subst hp; exact ⟨tp, htp, hnb, hreg, rfl, rfl⟩
    · simp [hr] at hp

theorem initExternGenList_PM_tvar {tps : List TyParamDecl} {Ω : GState}
    {τs : List GTy} {A : LLBC.RegionVar → List GVal × List GAbsProj}
    {P M : LLBC.RegionVar → List GAbsProj}
    (h : InitExternGenList tps Ω τs A P M) :
    ∀ r, ∀ p ∈ P r ++ M r,
      ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some r ∧
        p.ty = .tvar tp.id ∧ p.regions = [r] := by
  induction h with
  | nil => intro _ _ hp; cases hp
  | cons hh _ _ _ ih =>
    intro r p hp
    rcases List.mem_append.mp hp with hpP | hpM
    · rcases List.mem_append.mp hpP with h0 | h1
      · exact initExternGen_PM_tvar hh r p (List.mem_append_left _ h0)
      · exact ih r p (List.mem_append_left _ h1)
    · rcases List.mem_append.mp hpM with h0 | h1
      · exact initExternGen_PM_tvar hh r p (List.mem_append_right _ h0)
      · exact ih r p (List.mem_append_right _ h1)

theorem buildGenAbsList_subst_flat_ext
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (gfd : GFunDecl) (θ : TySubst)
    {absIds pipeIds mainImpIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {impLinks : LLBC.RegionVar → List GInternalLink}
    (hlenAbs : absIds.length = gfd.regions.length)
    (hlenImp : mainImpIds.length = gfd.implicitRegions.length)
    (hnodupAll : (absIds ++ pipeIds ++ mainImpIds).Nodup)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hval : ValidTySubst gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true)
    (hext : InitExternGenList gfd.tyParams { } (gfd.params.map Prod.snd) A_ext P_ext M_ext)
    (houter_links : ∀ r, ((∀ p ∈ gfd.implicitRegions, p.2 ≠ r) ∨ gfd.outerRegionsOfImplicit r = []) → impLinks r = [])
    (hno_active_outer : ∀ p ∈ gfd.implicitRegions,
      (LLBCSharp.toSymbolicTy (θ p.1.id)).hasBorrows = true →
      gfd.outerRegionsOfImplicit p.2 = []) :
    let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
    let genAbs := buildGenAbsList gfd absIds pipeIds mainImpIds A_ext P_ext M_ext (fun _ => []) impLinks
    let keptIds := (genAbs.filter (fun B => !B.isErased gfd.tyParams θ)).map GRegionAbs.absId
    genAbs.filterMap (substGRegionAbsWith? expandRefMut loanOf gfd.tyParams θ keptIds) =
      ((flatAbsIds gfd θ absIds mainImpIds).zip fd.regions).map (fun (id, ρ) =>
        { absId := id, regions := [ρ],
          vals := (lowerFlatAbsMap expandRefMut loanOf gfd.tyParams θ A_ext M_ext ρ).1,
          projs := (lowerFlatAbsMap expandRefMut loanOf gfd.tyParams θ A_ext M_ext ρ).2,
          noPureShr := !fd.isPureShrCallee }) := by
  intro fd genAbs keptIds
  have hval_m : ValidTySubstMulti gfd.tyParams gfd.regions θ := ValidTySubstMulti.of_validTySubst hval
  let mkExp : LLBCSharp.AbsId × LLBC.RegionVar → GRegionAbs := fun (aid, ρ) =>
    let outEdges := ((gfd.implicitRegions.map Prod.snd).filter (fun r_in =>
        (gfd.outerRegionsOfImplicit r_in).contains ρ)).filterMap fun r_in =>
      ((pipeIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => p.2 == r_in)).map Prod.fst
    { absId := aid, regions := [ρ], vals := (A_ext ρ).1, projs := (A_ext ρ).2,
      waitsOn := [], edgeOutIds := outEdges, isImplicit := false, isPipe := false }
  let mkImp : LLBC.RegionVar → List GRegionAbs := fun r_tp =>
    let outers := (gfd.outerRegionsOfImplicit r_tp).filterMap (fun ρ =>
      ((absIds.zip gfd.regions).find? (fun p => p.2 == ρ)).map Prod.fst)
    let id_main := (((mainImpIds.zip (gfd.implicitRegions.map Prod.snd)).find?
      (fun p => p.2 == r_tp)).map Prod.fst).getD 0
    if outers.isEmpty then
      [{ absId := id_main, regions := [r_tp], vals := (impLinks r_tp).flatMap GInternalLink.mainVals,
         projs := M_ext r_tp ++ (impLinks r_tp).flatMap (GInternalLink.mainProjs r_tp),
         waitsOn := [], edgeOutIds := [], isImplicit := true, isPipe := false }]
    else
      let id_pipe := (((pipeIds.zip (gfd.implicitRegions.map Prod.snd)).find?
        (fun p => p.2 == r_tp)).map Prod.fst).getD 0
      [{ absId := id_pipe, regions := [r_tp], vals := [] ++ (impLinks r_tp).flatMap GInternalLink.pipeVals,
         projs := P_ext r_tp ++ (impLinks r_tp).flatMap (GInternalLink.pipeProjs r_tp),
         waitsOn := outers, edgeOutIds := [id_main], isImplicit := true, isPipe := true },
       { absId := id_main, regions := [r_tp], vals := (impLinks r_tp).flatMap GInternalLink.mainVals,
         projs := M_ext r_tp ++ (impLinks r_tp).flatMap (GInternalLink.mainProjs r_tp),
         waitsOn := [id_pipe], edgeOutIds := [], isImplicit := true, isPipe := false }]
  let mkFlat : LLBCSharp.AbsId × LLBC.RegionVar → LLBCSharp.RegionAbs := fun (id, ρ) =>
    { absId := id, regions := [ρ],
      vals := (lowerFlatAbsMap expandRefMut loanOf gfd.tyParams θ A_ext M_ext ρ).1,
      projs := (lowerFlatAbsMap expandRefMut loanOf gfd.tyParams θ A_ext M_ext ρ).2,
      noPureShr := !fd.isPureShrCallee }
  have hpure : (!fd.isPureShrCallee) = false := rfl
  have hpipe_not_kept : ∀ pid ∈ pipeIds, keptIds.contains pid = false := by
    intro pid hpid; rw [Bool.eq_false_iff]; intro hc
    obtain ⟨B, hBf, hBid⟩ := List.mem_map.mp (List.contains_iff_mem.mp hc)
    obtain ⟨hB, hner⟩ := List.mem_filter.mp hBf
    rw [Bool.not_eq_true'] at hner
    dsimp only [genAbs, buildGenAbsList] at hB
    rcases List.mem_append.mp hB with hex | him
    · obtain ⟨⟨aid, _⟩, hz, rfl⟩ := List.mem_map.mp hex
      exact (List.nodup_append.mp (List.nodup_append.mp hnodupAll).1).2.2
        aid (List.of_mem_zip hz).1 pid hpid hBid
    · obtain ⟨r_tp, hr_mem, hmem⟩ := List.mem_flatMap.mp him
      obtain ⟨⟨tp, r_tp'⟩, htp_mem, heq_r⟩ := List.mem_map.mp hr_mem
      dsimp only at heq_r; subst heq_r
      have htp := mem_implicitRegions_iff.mp htp_mem
      have hmr := mapRegion_implicit hnodupRegs hnone θ htp.1 htp.2.2
      have hb_true : (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = true := by
        rcases allRegions_cases_of_validTySubst hval htp.1 with ⟨_, hr⟩ | ⟨_, hb, _⟩
        · have hB_ir : B.isImplicit = true ∧ B.regions = [r_tp'] := by
            split at hmem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            · subst hmem; exact ⟨rfl, rfl⟩
            · rcases hmem with rfl | rfl <;> exact ⟨rfl, rfl⟩
          dsimp only [GRegionAbs.isErased] at hner
          simp [hB_ir.1, hB_ir.2, hmr, hr] at hner
        · exact hb
      rw [hno_active_outer (tp, r_tp') htp_mem hb_true] at hmem
      simp only [List.filterMap_nil, List.isEmpty_nil, ↓reduceIte, List.mem_singleton] at hmem
      subst hmem; dsimp only at hBid
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hr_mem
      have hf_mid := find?_zip_unique_fst (ids := mainImpIds)
        (rs := gfd.implicitRegions.map Prod.snd) (by simpa using hlenImp)
        (List.nodup_append.mp hnodupRegs).2.1 hi
      rw [hget] at hf_mid
      have hmid_mem : pid ∈ mainImpIds := by rw [← hBid, hf_mid]; exact List.getElem_mem _
      exact (List.nodup_append.mp hnodupAll).2.2 pid (List.mem_append_right _ hpid) pid hmid_mem rfl
  have hexp_part : ((absIds.zip gfd.regions).map mkExp).filterMap
      (substGRegionAbsWith? expandRefMut loanOf gfd.tyParams θ keptIds) =
      (absIds.zip gfd.regions).map mkFlat := by
    have hcongr : ∀ {α β : Type} {xs : List α} {f : α → Option β} {g : α → β},
        (∀ x ∈ xs, f x = some (g x)) → xs.filterMap f = xs.map g := by
      intro α β xs f g; induction xs with
      | nil => intro _; rfl
      | cons x xs ih => intro h; rw [List.filterMap_cons, h x List.mem_cons_self, List.map_cons,
          ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    rw [List.filterMap_map]
    refine hcongr fun ⟨aid, ρ⟩ hz => ?_
    have hρ : ρ ∈ gfd.regions := (List.of_mem_zip hz).2
    have hmr : mapRegion gfd.tyParams θ ρ = [ρ] := mapRegion_explicit hnodupRegs hnone θ hρ
    have hf_none : gfd.tyParams.find? (fun tp =>
        !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions == [ρ]) = none := by
      apply List.find?_eq_none.mpr; intro tp htp hsat
      simp only [Bool.and_eq_true, beq_iff_eq] at hsat
      exact (hval tp htp).2.2.2.2.2.2.2.2.2.2.1 ρ (by rw [hsat.2]; exact List.mem_cons_self) hρ
    have hedge_nil : ((((gfd.implicitRegions.map Prod.snd).filter (fun r_in =>
        (gfd.outerRegionsOfImplicit r_in).contains ρ)).filterMap fun r_in =>
          ((pipeIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => p.2 == r_in)).map Prod.fst).filter
        (keptIds.contains ·)) = [] := by
      apply List.filter_eq_nil_iff.mpr; intro pid hpid
      obtain ⟨_, _, hfind⟩ := List.mem_filterMap.mp hpid
      obtain ⟨⟨pid', _⟩, hfp, rfl⟩ := Option.map_eq_some_iff.mp hfind
      rw [hpipe_not_kept pid' (List.of_mem_zip (List.mem_of_find?_eq_some hfp)).1]; intro h; cases h
    have hadt := initExternGenList_A_projs_adt hext ρ
    have her_f : (mkExp (aid, ρ)).isErased gfd.tyParams θ = false := by
      simp [mkExp, GRegionAbs.isErased, hmr]
    dsimp only [Function.comp_def, substGRegionAbsWith?]
    rw [her_f]
    simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
    dsimp only [mkExp, mkFlat, lowerFlatAbsMap]
    rw [hf_none, hedge_nil, hpure]
    dsimp only
    cases expandRefMut with
    | false => simp [hmr]
    | true =>
      simp only [↓reduceIte, hmr, List.flatMap_singleton, List.filter_nil, List.map_nil]
      congr 1
      · rw [List.append_right_eq_self, List.filterMap_eq_nil_iff]
        intro p hp; obtain ⟨_, _, rfl⟩ := hadt p hp; rfl
      · exact list_filterMap_congr fun p hp => by obtain ⟨_, _, rfl⟩ := hadt p hp; rfl
  have himp_part : ((gfd.implicitRegions.map Prod.snd).flatMap mkImp).filterMap
      (substGRegionAbsWith? expandRefMut loanOf gfd.tyParams θ keptIds) =
      ((keptImpMainIds gfd θ mainImpIds).zip
        (gfd.implicitRegions.flatMap (fun (tp, _) => (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups))).map
        mkFlat := by
    have hgo : ∀ (mids : List LLBCSharp.AbsId) (imps : List (TyParamDecl × LLBC.RegionVar))
        (hlen : mids.length = imps.length),
        (∀ p ∈ imps, p ∈ gfd.implicitRegions) →
        (∀ i (hi : i < imps.length),
          ((mainImpIds.zip (gfd.implicitRegions.map Prod.snd)).find?
            (fun p => p.2 == (imps[i]'hi).2)).map Prod.fst = some (mids[i]'(hlen.symm ▸ hi))) →
        ((imps.map Prod.snd).flatMap mkImp).filterMap
          (substGRegionAbsWith? expandRefMut loanOf gfd.tyParams θ keptIds) =
        ((((mids.zip imps).filter fun (_, (tp, _)) => (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows).map
          Prod.fst).zip
          (imps.flatMap (fun (tp, _) => (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups))).map
          mkFlat := by
      intro mids imps; induction imps generalizing mids with
      | nil => intro hlen _ _; cases mids with | nil => rfl | cons _ _ => simp at hlen
      | cons pair rest ih =>
        intro hlen hsub hfind_i
        cases mids with
        | nil => simp at hlen
        | cons mid mids' =>
          rcases pair with ⟨tp, r_tp⟩
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          have hmem_head := hsub (tp, r_tp) List.mem_cons_self
          have htp := mem_implicitRegions_iff.mp hmem_head
          have hmr_base := mapRegion_implicit hnodupRegs hnone θ htp.1 htp.2.2
          have hf0 := hfind_i 0 (Nat.zero_lt_succ _)
          dsimp only [List.getElem_cons_zero] at hf0
          have htail := ih mids' hlen (fun p hp => hsub p (List.mem_cons_of_mem _ hp))
            (fun i hi => hfind_i (i + 1) (Nat.succ_lt_succ hi))
          rw [List.map_cons, List.flatMap_cons, List.filterMap_append, htail,
            List.zip_cons_cons, List.filter_cons, List.flatMap_cons]
          dsimp only
          rcases allRegions_cases_of_validTySubst hval htp.1 with ⟨hb, hr⟩ | ⟨c, hb, hr⟩
          · have hmr_nil : mapRegion gfd.tyParams θ r_tp = [] := hmr_base.trans hr
            have hhead_nil : (mkImp r_tp).filterMap
                (substGRegionAbsWith? expandRefMut loanOf gfd.tyParams θ keptIds) = [] := by
              dsimp only [mkImp]; split <;> simp [substGRegionAbsWith?, GRegionAbs.isErased, hmr_nil]
            rw [hhead_nil]; simp [hb, hr]
          · have hmr_c : mapRegion gfd.tyParams θ r_tp = [c] := hmr_base.trans hr
            have hou_nil := hno_active_outer (tp, r_tp) hmem_head hb
            have hln_nil := houter_links r_tp (.inr hou_nil)
            have hf_tp : gfd.tyParams.find? (fun tp' =>
                !tp'.noBorrows && (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions == [c]) = some tp := by
              apply find?_eq_some_of_unique _ htp.1 (by simp [htp.2.1, hr])
              intro tp' htp' hsat'
              simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hsat'
              by_cases hid : tp'.id = tp.id
              · have h1 := SubstInitFinalDagFanout.find?_id_eq_some hnd_id htp'
                have h2 := SubstInitFinalDagFanout.find?_id_eq_some hnd_id htp.1
                rw [hid] at h1; rw [h1] at h2; exact Option.some.inj h2
              · exfalso
                exact (hval tp htp.1).2.2.2.2.2.2.2.2.2.2.2.1 tp' htp' hid c
                  (by rw [hr]; exact List.mem_cons_self) (by rw [hsat'.2]; exact List.mem_cons_self)
            have hmk_c : mkImp r_tp =
                [{ absId := mid, regions := [r_tp], vals := [], projs := M_ext r_tp,
                   waitsOn := [], edgeOutIds := [], isImplicit := true, isPipe := false }] := by
              dsimp only [mkImp]; simp [hou_nil, hln_nil, hf0]
            have her_f : GRegionAbs.isErased gfd.tyParams θ
                { absId := mid, regions := [r_tp], vals := [], projs := M_ext r_tp,
                  waitsOn := [], edgeOutIds := [], isImplicit := true, isPipe := false } = false := by
              simp [GRegionAbs.isErased, hmr_c]
            have hsub_c : substGRegionAbsWith? expandRefMut loanOf gfd.tyParams θ keptIds
                { absId := mid, regions := [r_tp], vals := [], projs := M_ext r_tp,
                  waitsOn := [], edgeOutIds := [], isImplicit := true, isPipe := false } =
                some (mkFlat (mid, c)) := by
              dsimp only [substGRegionAbsWith?]; rw [her_f]
              simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
              dsimp only [mkFlat, lowerFlatAbsMap]; rw [hf_tp]; dsimp only
              rw [htp.2.2, hpure]
              simp only [hmr_c, List.flatMap_singleton, List.map_nil, List.nil_append, List.filter_nil]
              rfl
            have hcz : ([c] : List LLBC.RegionVar).eraseDups = [c] := rfl
            rw [hmk_c, List.filterMap_cons, List.filterMap_nil, hsub_c]
            simp only [hb, hr, hcz, ↓reduceIte, List.map_cons, List.cons_append, List.nil_append, List.zip_cons_cons]
    exact hgo mainImpIds gfd.implicitRegions hlenImp (fun _ h => h) fun i hi => by
      have hf := find?_zip_unique_fst (ids := mainImpIds)
        (rs := gfd.implicitRegions.map Prod.snd) (by simpa using hlenImp)
        (List.nodup_append.mp hnodupRegs).2.1 (by simpa using hi)
      simpa using hf
  have hzip_append : ∀ {α β : Type} (xs₁ xs₂ : List α) (ys₁ ys₂ : List β),
      xs₁.length = ys₁.length → (xs₁ ++ xs₂).zip (ys₁ ++ ys₂) = xs₁.zip ys₁ ++ xs₂.zip ys₂ := by
    intro α β xs₁; induction xs₁ with
    | nil => intro _ ys₁ _ h; cases ys₁ with | nil => rfl | cons _ _ => simp at h
    | cons _ _ ih =>
      intro _ ys₁ _ h; cases ys₁ with
      | nil => simp at h
      | cons _ _ => simp only [List.length_cons, Nat.succ.injEq] at h; simp [ih _ _ _ h]
  have hfd_regs : fd.regions = gfd.regions ++
      gfd.implicitRegions.flatMap (fun (tp, _) => (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups) := by
    rw [substGFunDecl_regions]; exact instRegions_eq_append_flat_multi hval_m hnd_id himp_complete
  change (((absIds.zip gfd.regions).map mkExp) ++ ((gfd.implicitRegions.map Prod.snd).flatMap mkImp)).filterMap
      (substGRegionAbsWith? expandRefMut loanOf gfd.tyParams θ keptIds) = _
  rw [List.filterMap_append, hexp_part, himp_part, hfd_regs, flatAbsIds,
    hzip_append _ _ _ _ hlenAbs, List.map_append]

end SingleRegBridge

end SubstInitFinalDagFanout

end LeanDev.LLBCSharp.Generic
