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

private theorem eraseDups_eq_self_of_nodup_top :
    ∀ {xs : List LLBC.RegionVar}, xs.Nodup → xs.eraseDups = xs
  | [], _ => rfl
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.eraseDups_cons]
    have hflt : xs.filter (fun b => !b == x) = xs := by
      rw [List.filter_eq_self]
      intro b hb
      have hne : b ≠ x := fun h => hnd.1 (h ▸ hb)
      simp [hne]
    rw [hflt, eraseDups_eq_self_of_nodup_top hnd.2]

private theorem dataTy_substGInternalLink_isSome_of_gLinkLLBCTy? {θ : TySubst} {c : LLBC.RegionVar}
    {l : GInternalLink} (h : (gLinkLLBCTy? θ c l).isSome = true) :
    ((substGInternalLink θ l).dataTy c).isSome = true := by
  cases l with
  | mutLoan _ _ => rfl
  | symProj _ τ => exact giveBackDataTy?_isSome_of_giveBackLLBCTy?_isSome [c] h

private theorem hasSelfNestedMutDagTys_eq_hasSelfNestedMut (fd : LLBCSharp.FunDecl) :
    LLBCSharp.hasSelfNestedMutDagTys (fd.params.map Prod.snd) fd.retTy =
      LLBCSharp.hasSelfNestedMut fd.params fd.retTy := by
  simp only [LLBCSharp.hasSelfNestedMutDagTys, LLBCSharp.hasSelfNestedMut, List.any_map]
  rfl

private theorem substGFunDecl_regions (θ : TySubst) (gfd : GFunDecl)
    (rem : List (LLBC.RegionVar × List LLBC.Ty))
    (remE : List ((LLBC.RegionVar × LLBC.RegionVar) × List LLBC.Ty)) :
    (substGFunDecl θ gfd rem remE).toSymbolicFunDecl.regions =
      instRegions gfd.tyParams gfd.regions θ := rfl

private theorem substGFunDecl_params (θ : TySubst) (gfd : GFunDecl)
    (rem : List (LLBC.RegionVar × List LLBC.Ty))
    (remE : List ((LLBC.RegionVar × LLBC.RegionVar) × List LLBC.Ty)) :
    (substGFunDecl θ gfd rem remE).toSymbolicFunDecl.params =
      gfd.params.map (fun (x, τ) => (x, substGTySym θ τ)) := by
  simp [substGFunDecl, SafeFunDecl.toSymbolicFunDecl, LLBCSharp.toSymbolicFunDecl,
    LLBCSharp.toSymbolicVarTy, List.map_map, Function.comp_def, substGTySym]

private theorem substGFunDecl_locals (θ : TySubst) (gfd : GFunDecl)
    (rem : List (LLBC.RegionVar × List LLBC.Ty))
    (remE : List ((LLBC.RegionVar × LLBC.RegionVar) × List LLBC.Ty)) :
    (substGFunDecl θ gfd rem remE).toSymbolicFunDecl.locals =
      gfd.locals.map (fun (x, τ) => (x, substGTySym θ τ)) := by
  simp [substGFunDecl, SafeFunDecl.toSymbolicFunDecl, LLBCSharp.toSymbolicFunDecl,
    LLBCSharp.toSymbolicVarTy, List.map_map, Function.comp_def, substGTySym]

private theorem substGFunDecl_outlives (θ : TySubst) (gfd : GFunDecl)
    (rem : List (LLBC.RegionVar × List LLBC.Ty))
    (remE : List ((LLBC.RegionVar × LLBC.RegionVar) × List LLBC.Ty)) :
    (substGFunDecl θ gfd rem remE).toSymbolicFunDecl.outlives =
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
    (rem : List (LLBC.RegionVar × List LLBC.Ty))
    (remE : List ((LLBC.RegionVar × LLBC.RegionVar) × List LLBC.Ty))
    (paramVals : List GVal) (A_in : List GRegionAbs) (A_in_c : List LLBCSharp.RegionAbs)
    (habs : (taintAllNoPureShr b { LLBCSharp.State.empty with
        abs := substGAbsListFanout expandRefMut loanOf gfd.tyParams θ A_in }).abs = A_in_c) :
    taintAllNoPureShr b (substGStateFanoutWith expandRefMut loanOf gfd.tyParams θ
      ((((GState.mk [] [] 0 0 0).bindVars ((gfd.params.map Prod.fst).zip paramVals)).bindBotVars
        gfd.locals).setIdent (.var gfd.retVar) (.bot gfd.retTy) |>.pushAbsList A_in)) =
      (substGFunDecl θ gfd rem remE).toSymbolicFunDecl.initSymState
        (paramVals.map (substGValWith expandRefMut loanOf θ)) A_in_c := by
  let fd := (substGFunDecl θ gfd rem remE).toSymbolicFunDecl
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
    substGFunDecl_locals θ gfd rem remE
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

private theorem substGStateFanoutWith_finalSymState
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (b : Bool) (gfd : GFunDecl) (θ : TySubst)
    (rem : List (LLBC.RegionVar × List LLBC.Ty))
    (remE : List ((LLBC.RegionVar × LLBC.RegionVar) × List LLBC.Ty))
    (v_out : GVal) (A_sig : List GRegionAbs) (A_sig_c : List LLBCSharp.RegionAbs)
    (habs : (taintAllNoPureShr b { LLBCSharp.State.empty with
        abs := substGAbsListFanout expandRefMut loanOf gfd.tyParams θ A_sig }).abs = A_sig_c) :
    taintAllNoPureShr b (substGStateFanoutWith expandRefMut loanOf gfd.tyParams θ
      ((((GState.mk [] [] 0 0 0).bindBotVars gfd.params).bindBotVars
        gfd.locals).setIdent (.var gfd.retVar) v_out |>.pushAbsList A_sig)) =
      (substGFunDecl θ gfd rem remE).toSymbolicFunDecl.finalSymState
        (substGValWith expandRefMut loanOf θ v_out) A_sig_c := by
  let fd := (substGFunDecl θ gfd rem remE).toSymbolicFunDecl
  have hpar : fd.params = gfd.params.map (fun (x, τ) => (x, substGTySym θ τ)) :=
    substGFunDecl_params θ gfd rem remE
  have hloc : fd.locals = gfd.locals.map (fun (x, τ) => (x, substGTySym θ τ)) :=
    substGFunDecl_locals θ gfd rem remE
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

private theorem mutBeforeSymProjDag_substGInternalLink_multi {tps : List TyParamDecl}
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

private theorem filter_isPendingProjLoans_filterMap_substGAbsProjAt?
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

/-- Exact `allAbsIds` list on `taintAllNoPureShr b (substGStateFanout gfd.tyParams θ Ω₀)` in DAG mode. -/
theorem initSymGen_absIds_dag_fanout
    (gfd : GFunDecl) (θ : TySubst) (b : Bool)
    {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ : GState}
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀)
    (_hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (_hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (_hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true)
    (hretExp : explicitRegsIn gfd.regions gfd.retTy = true) :
    (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ Ω₀)).abs.map LLBCSharp.RegionAbs.absId =
      fanoutDagBuildAbsIds gfd θ absIds (initPipeIdsOf hinit) (initMainImpIdsOf hinit) := by
  cases hinit with
  | @mk pipeIds mainImpIds A_out P_out M_out A_in hlenAbs hlenPipe hlenImp _ _
      hnodupRegs' _ _ _ _ hA_in hΩ =>
  change (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ Ω₀)).abs.map
      LLBCSharp.RegionAbs.absId =
    fanoutDagBuildAbsIds gfd θ absIds pipeIds mainImpIds
  have htaint : (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ Ω₀)).abs.map
      LLBCSharp.RegionAbs.absId =
      (substGStateFanout gfd.tyParams θ Ω₀).abs.map LLBCSharp.RegionAbs.absId := by
    cases b <;> simp [taintAllNoPureShr_abs, List.map_map, Function.comp_def]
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
          outerRegionsOfImplicit_subset_regions hparamExp hretExp (h0 ▸ List.mem_cons_self)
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
                  exact eraseDups_eq_self_of_nodup_top (nodup_eraseDups _)
                have hfr_m : Am.fanoutRegions gfd.tyParams θ =
                    (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups := by
                  simp only [GRegionAbs.fanoutRegions, Am, List.flatMap_singleton, mapRegionDedup, hmap_r]
                  exact eraseDups_eq_self_of_nodup_top (nodup_eraseDups _)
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
                  exact eraseDups_eq_self_of_nodup_top (nodup_eraseDups _)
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
  | @mk pipeIds mainImpIds A_out P_out M_out A_in _ _ _ _ _ _ _ _ _ _ hA_in hΩ =>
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
  dsimp only [buildGenAbsList] at hA_in_mem
  rw [List.mem_append] at hA_in_mem
  rcases hA_in_mem with hexp | himp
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

/-! ## Section 3: Top-Level `InitSymGen → InitSymDag` & `FinalSymGen → FinalSymDag` -/

/-- Lower an `InitSymGen` derivation under `ValidTySubstMulti` into concrete Stage 2b DAG
    `LLBCSharp.InitSymDag.mk` using `substGStateFanout` and `taintAllNoPureShr`. -/
theorem initSymGen_subst_dag_fanout
    (gfd : GFunDecl) (θ : TySubst)
    (rem : List (LLBC.RegionVar × List LLBC.Ty))
    (remE : List ((LLBC.RegionVar × LLBC.RegionVar) × List LLBC.Ty))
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
    (hdag : let fd := (substGFunDecl θ gfd rem remE).toSymbolicFunDecl
      ¬ (fd.nestedInnerRegionsDag = [] ∧ fd.outlives = []))
    (hwsDag : let fd := (substGFunDecl θ gfd rem remE).toSymbolicFunDecl
      LLBCSharp.wellShapedDagSig fd.regions (fd.params.map Prod.snd) fd.retTy fd.outlives = true) :
    let fd := (substGFunDecl θ gfd rem remE).toSymbolicFunDecl
    LLBCSharp.InitSymDag fd
      (fanoutDagAbsIds gfd θ absIds (initMainImpIdsOf hinit))
      (lowerFanoutAbsMap gfd.tyParams θ A_ext M_ext)
      (paramVals.map (substGVal θ))
      (taintAllNoPureShr (fd.hasMutSignature || !fd.isPureShrCallee)
        (substGStateFanout gfd.tyParams θ Ω₀)) := by
  cases hinit with
  | @mk pipeIds mainImpIds A_out P_out M_out A_in hlenAbs hlenPipe hlenImp hnodupAll hnodupVars
      hnodupRegs hext hparams hdisjExtParams hdisjExtParamsSym hA_in hΩ =>
  let fd := (substGFunDecl θ gfd rem remE).toSymbolicFunDecl
  let b := fd.hasMutSignature || !fd.isPureShrCallee
  change LLBCSharp.InitSymDag fd (fanoutDagAbsIds gfd θ absIds mainImpIds) _ _ _
  have hdag_unf : ¬ (LLBCSharp.nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy = [] ∧
      fd.outlives = []) := hdag
  have hwsUnf := LLBCSharp.wellShapedDagSig_unfold_ne hdag_unf hwsDag
  have hnd_fdRegs : fd.regions.Nodup := hwsUnf.1
  have hself : LLBCSharp.hasSelfNestedMut fd.params fd.retTy = false := by
    rw [← hasSelfNestedMutDagTys_eq_hasSelfNestedMut]; exact hwsUnf.2.1
  have hlenAbs' : (fanoutDagAbsIds gfd θ absIds mainImpIds).length = fd.regions.length :=
    fanoutDagAbsIds_length gfd θ rem remE hval hnd_id hnodupRegs himp_complete hlenAbs hlenImp
  have hlenPipe' : (fanoutDagPipeIds gfd θ pipeIds).length = fd.nestedInnerRegionsDag.length :=
    fanoutDagPipeIds_length gfd θ rem remE hval hnd_id hnodupRegs hnone himp_complete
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
  have hext_c := initExternGenList_subst_dag_fanout b hval hnd_id hnodupRegs hnone
    hext hparam_tv hparam_exp hparam_adt hparam_sym
  have hparams_c := projOutputGenList_subst_dag_fanout b hval hnd_id hnodupRegs hnone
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
  have hA_in_c := buildGenAbsList_subst_dag_fanout b rem remE absIds pipeIds mainImpIds
    (fun r => ((A_ext r).1 ++ (A_out r).1, (A_ext r).2 ++ (A_out r).2))
    (fun r => P_ext r ++ P_out r) (fun r => M_ext r ++ M_out r) (fun _ => [])
    hlenAbs hlenPipe hlenImp hnodupAll hval hnd_id hnodupRegs hnone himp_complete
    hparamTvars hretTvars hparamExp hretExp hparamAdt hretAdt hparamDag hretDag hexpNoNest
    hout htpOut hA_exp hA_meta hP_meta hM_meta (fun _ _ => rfl) (fun _ _ _ l hl => by cases hl)
    (fun _ _ _ _ l hl => by cases hl)
  dsimp only at hA_in_c
  rw [← hA_in] at hA_in_c
  have hΩ_eq := substGStateFanoutWith_initSymState false (fun _ => 0) b gfd θ rem remE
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
        (fun _ => []) (fun _ _ => []) (fun _ _ => []) b =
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
        (fun _ => []) (fun _ _ => []) (fun _ _ => []) b := by
    have hlp_empty : ∀ ρ, lowerPipeLinks gfd.tyParams θ (fun _ => []) ρ = [] := by
      intro ρ; dsimp only [lowerPipeLinks]; cases unmapRegion gfd.tyParams θ ρ <;> rfl
    simp only [hlp_empty, List.flatMap_nil, List.append_nil,
      lowerFanoutDagPipeMap_append,
      lowerFanoutAbsMap_append hnodupRegs hnone hAe_meta hAo_meta hMe_meta hMo_meta]
  exact LLBCSharp.InitSymDag.mk hdag hself hlenAbs' hlenPipe' hnodupAbs'
    hext_c' hparams_c' hdisj_loan_c hdisj_sym_c hA_in_dag hndVars_c hnd_fdRegs hwsDag

private theorem mem_fanoutDagPipeIds_zip_nested_inv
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
    (rem : List (LLBC.RegionVar × List LLBC.Ty))
    (remE : List ((LLBC.RegionVar × LLBC.RegionVar) × List LLBC.Ty))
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
    (hdag : let fd := (substGFunDecl θ gfd rem remE).toSymbolicFunDecl
      ¬ (fd.nestedInnerRegionsDag = [] ∧ fd.outlives = []))
    (hwsDag : let fd := (substGFunDecl θ gfd rem remE).toSymbolicFunDecl
      LLBCSharp.wellShapedDagSig fd.regions (fd.params.map Prod.snd) fd.retTy fd.outlives = true)
    (himpLinksValid : ∀ p ∈ gfd.implicitRegions,
      ∀ c ∈ (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions,
      gfd.outerRegionsOfImplicit p.2 ≠ [] →
      ∀ l ∈ finalImpLinksOf hfin p.2,
        ((substGFunDecl θ gfd rem remE).toSymbolicFunDecl.hasMutSignature = true ∨
         (gLinkLLBCTy? θ c l).isSome = true) ∧
        (match l with
         | .symProj _ τ => (substGTySym θ τ).containsRegion c = true
         | .mutLoan _ _ => True))
    (hbig_noMut : ∀ p ∈ gfd.implicitRegions,
      1 < (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions.eraseDups.length →
      ∀ l ∈ finalImpLinksOf hfin p.2,
        match l with | .mutLoan _ _ => False | .symProj _ _ => True)
    (hremMatch : ∀ c ∈ (substGFunDecl θ gfd rem remE).toSymbolicFunDecl.nestedInnerRegionsDag,
      (substGFunDecl θ gfd rem remE).toSymbolicFunDecl.remSlotTysFor c =
        ((lowerPipeLinks gfd.tyParams θ (finalImpLinksOf hfin) c).filterMap
          (LLBCSharp.InternalLink.dataTy c)))
    (hnoMutRem : let fd := (substGFunDecl θ gfd rem remE).toSymbolicFunDecl
      fd.hasMutSignature = false → fd.remSlotTys = [] ∧ fd.remEdgeSlotTys = []) :
    let fd := (substGFunDecl θ gfd rem remE).toSymbolicFunDecl
    let b := fd.hasMutSignature || !fd.isPureShrCallee
    LLBCSharp.FinalSymDag fd
      (fanoutDagAbsIds gfd θ absIds (finalMainImpIdsOf hfin))
      (lowerFanoutAbsMap gfd.tyParams θ A_ext M_ext)
      (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ Ω₀))
      (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ Ω'))
      (taintAllNoPureShr b (substGStateFanout gfd.tyParams θ Ω₁)) := by
  cases hfin with
  | @mk pipeIds mainImpIds A_out P_out M_out impLinks v_out A_sig hlenPipe hlenImp hnodupAll
      hpipe₀ hret₀ hret' hlinksOrder houter_links hA_sig hΩ₁ _ =>
  let fd := (substGFunDecl θ gfd rem remE).toSymbolicFunDecl
  let b := fd.hasMutSignature || !fd.isPureShrCallee
  change LLBCSharp.FinalSymDag fd (fanoutDagAbsIds gfd θ absIds mainImpIds) _ _ _ _
  have hdag_unf : ¬ (LLBCSharp.nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy = [] ∧
      fd.outlives = []) := hdag
  have hwsUnf := LLBCSharp.wellShapedDagSig_unfold_ne hdag_unf hwsDag
  have hnd_fdRegs : fd.regions.Nodup := hwsUnf.1
  have hself : LLBCSharp.hasSelfNestedMut fd.params fd.retTy = false := by
    rw [← hasSelfNestedMutDagTys_eq_hasSelfNestedMut]; exact hwsUnf.2.1
  have hnest_eq := dagNestedInner_substGFunDecl_eq_multi rem remE hval hnd_id hnone himp_complete
    hnodupRegs hparamTvars hretTvars hparamExp hretExp hparamAdt hretAdt hparamDag hretDag hexpNoNest
  have hlenPipe' : (fanoutDagPipeIds gfd θ pipeIds).length = fd.nestedInnerRegionsDag.length :=
    fanoutDagPipeIds_length gfd θ rem remE hval hnd_id hnodupRegs hnone himp_complete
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
      exact eraseDups_eq_self_of_nodup_top (nodup_eraseDups _)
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
      exact ⟨A_c, hAc_fan, rfl⟩
  have hret₀_c := projOutputGen_subst_dag_fanout b hval hnd_id hnodupRegs hnone
    hret₀ hretTvars hretExp hretAdt htvarSymRet
  have hret'_c := projOutputGen_subst_dag_fanout b hval hnd_id hnodupRegs hnone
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
        fd.hasMutSignature = true ∨ (l.dataTy ρ).isSome = true := by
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
  have houtl_nil := outlivesChildrenFor_substGFunDecl_eq_nil_multi rem remE hval hnd_id hnone
    himp_complete hnodupRegs hparamTvars hretTvars hparamExp hretExp hparamAdt hretAdt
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
  have hA_sig_c := buildGenAbsList_subst_dag_fanout b rem remE absIds pipeIds mainImpIds
    (fun r => ((A_out r).1 ++ (A_ext r).1, (A_out r).2 ++ (A_ext r).2))
    (fun r => P_out r ++ P_ext r) (fun r => M_out r ++ M_ext r) impLinks
    hlenAbs hlenPipe hlenImp hnodupAll hval hnd_id hnodupRegs hnone himp_complete
    hparamTvars hretTvars hparamExp hretExp hparamAdt hretAdt hparamDag hretDag hexpNoNest
    hout htpOut hA_exp hA_meta hP_meta hM_meta houter_links hbig_noMut himp_symProj_cr
  dsimp only at hA_sig_c
  rw [← hA_sig] at hA_sig_c
  have hΩ₁_eq := substGStateFanoutWith_finalSymState false (fun _ => 0) b gfd θ rem remE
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
        (fun _ => []) (fun _ _ => []) (fun _ _ => []) b =
      let outlChildren := LLBCSharp.outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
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
        (fun _ => []) (fun _ _ => []) (fun _ _ => []) b := by
    have hnil_fl : ∀ {α β : Type _} (l : List α), l.flatMap (fun _ => ([] : List β)) = [] :=
      fun l => List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
    simp only [lowerFanoutDagPipeMap_append,
      lowerFanoutAbsMap_append hnodupRegs hnone hAo_meta hAe_meta hMo_meta hMe_meta, List.flatMap_nil]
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
  exact LLBCSharp.FinalSymDag.mk (outlLinks := fun _ => []) hdag hself hlenPipe' hnodupAll'
    hpipe₀_c hret₀_c hret'_c hlinksValid hlinkTys houter_links_c hlinksOrder_c
    houtlLinksValid houtlLinkTys houtlLinksOther houtlLinksOrder
    houtlOutLinksOrder houtlInLinksOrder hnoMutRem hA_sig_dag

/-! ## Section 4: `dag_nonempty`, `InitExternGenList` Extractor, & `remSlotTys` Helpers -/

/-- Extract `InitExternGenList` from an `InitSymGen` derivation. -/
def initExternOf {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj} {paramVals : List GVal} {Ω₀ : GState} :
    InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀ →
      InitExternGenList gfd.tyParams { } (gfd.params.map Prod.snd) A_ext P_ext M_ext
  | .mk (hext := he) .. => he

/-- `wellShapedDagSig` depends only on `regions`, `params`, `retTy`, `outlives` (not `rem`/`remE`). -/
theorem wellShapedDagSig_substGFunDecl_congr_fanout
    (gfd : GFunDecl) (θ : TySubst)
    (rem₁ rem₂ : List (LLBC.RegionVar × List LLBC.Ty))
    (remE₁ remE₂ : List ((LLBC.RegionVar × LLBC.RegionVar) × List LLBC.Ty)) :
    let fd₁ := (substGFunDecl θ gfd rem₁ remE₁).toSymbolicFunDecl
    let fd₂ := (substGFunDecl θ gfd rem₂ remE₂).toSymbolicFunDecl
    LLBCSharp.wellShapedDagSig fd₁.regions (fd₁.params.map Prod.snd) fd₁.retTy fd₁.outlives =
      LLBCSharp.wellShapedDagSig fd₂.regions (fd₂.params.map Prod.snd) fd₂.retTy fd₂.outlives := rfl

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

/-- Whenever some borrow-bearing instantiated `tp` has `tp.outlivesRegions ≠ []`,
    the instantiated concrete `fd.outlives` is non-empty. -/
theorem outlives_substGFunDecl_ne_nil_fanout
    (gfd : GFunDecl) (θ : TySubst)
    (rem : List (LLBC.RegionVar × List LLBC.Ty))
    (remE : List ((LLBC.RegionVar × LLBC.RegionVar) × List LLBC.Ty))
    {tp : TyParamDecl}
    (htp : tp ∈ gfd.tyParams)
    (hbor : (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = true)
    (hne : tp.outlivesRegions ≠ []) :
    (substGFunDecl θ gfd rem remE).toSymbolicFunDecl.outlives ≠ [] := by
  intro h0
  rw [substGFunDecl_outlives] at h0
  simp only [instOutlives, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at h0
  cases hregs : (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions with
  | nil =>
    have hnb := hasBorrows_false_of_allRegions_eq_nil hregs
    rw [hnb] at hbor; cases hbor
  | cons ρ_in _ =>
    have hm := h0.2 tp htp ρ_in (List.mem_eraseDups.mpr (by rw [hregs]; exact List.mem_cons_self))
    cases ho : tp.outlivesRegions with
    | nil => exact hne ho
    | cons _ _ => simp [ho] at hm

/-- Either non-empty instantiated `fd.outlives` or an active nested implicit pipe makes
    `¬ (fd.nestedInnerRegionsDag = [] ∧ fd.outlives = [])` hold under `ValidTySubstMulti`. -/
theorem dag_nonempty_of_substGFunDecl_fanout
    (gfd : GFunDecl) (θ : TySubst)
    (rem : List (LLBC.RegionVar × List LLBC.Ty))
    (remE : List ((LLBC.RegionVar × LLBC.RegionVar) × List LLBC.Ty))
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hparamTvars : ∀ p ∈ gfd.params, tvarIn gfd.tyParams p.2 = true)
    (hretTvars : tvarIn gfd.tyParams gfd.retTy = true)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true)
    (hretExp : explicitRegsIn gfd.regions gfd.retTy = true)
    (hparamDag : ∀ p ∈ gfd.params, gtyDagShapeOk gfd.tyParams p.2 = true)
    (hretDag : gtyDagShapeOk gfd.tyParams gfd.retTy = true)
    (hparamAdt : ∀ p ∈ gfd.params, adtTyArgsNoBorrows gfd.tyParams p.2 = true)
    (hretAdt : adtTyArgsNoBorrows gfd.tyParams gfd.retTy = true)
    (hexpNoNest : explicitNotNestedInMut gfd = true)
    (hact : (substGFunDecl θ gfd rem remE).toSymbolicFunDecl.outlives ≠ [] ∨
      ∃ p ∈ gfd.implicitRegions, gfd.outerRegionsOfImplicit p.2 ≠ [] ∧
        (LLBCSharp.toSymbolicTy (θ p.1.id)).hasBorrows = true) :
    let fd := (substGFunDecl θ gfd rem remE).toSymbolicFunDecl
    ¬ (fd.nestedInnerRegionsDag = [] ∧ fd.outlives = []) := by
  intro fd hboth
  rcases hact with hout | ⟨⟨tp, r_tp⟩, hm, houter, hbor⟩
  · exact hout hboth.2
  · have hnest_eq := dagNestedInner_substGFunDecl_eq_multi rem remE hval hnd_id hnone himp_complete
      hnodupRegs hparamTvars hretTvars hparamExp hretExp hparamAdt hretAdt hparamDag hretDag hexpNoNest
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

/-- Concrete `fd.remSlotTysFor c` matches `(lowerPipeLinks ... c).filterMap InternalLink.dataTy`
    when `rem := remSlotTysForSubstFanout gfd θ gLinks` and `gfd.remSlotTys = []`. -/
theorem remSlotTysFor_substGFunDecl_of_remSlotTysForSubst_fanout
    (gfd : GFunDecl) (θ : TySubst)
    (gLinks : LLBC.RegionVar → List GInternalLink)
    (remE : List ((LLBC.RegionVar × LLBC.RegionVar) × List LLBC.Ty))
    (hrem_nil : gfd.remSlotTys = [])
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hvalid : ∀ p ∈ gfd.implicitRegions, ∀ c ∈ (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions,
      ∀ l ∈ gLinks p.2,
        (gLinkLLBCTy? θ c l).map (LLBCSharp.eraseTyData ∘ LLBCSharp.toSymbolicTy) =
          (substGInternalLink θ l).dataTy c)
    {c : LLBC.RegionVar}
    (hc_tp : ∃ tp r_tp, (tp, r_tp) ∈ gfd.implicitRegions ∧
      c ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions) :
    (substGFunDecl θ gfd (remSlotTysForSubstFanout gfd θ gLinks) remE).toSymbolicFunDecl.remSlotTysFor c =
      (lowerPipeLinks gfd.tyParams θ gLinks c).filterMap
        (LLBCSharp.InternalLink.dataTy c) := by
  obtain ⟨tp, r_tp, hm, hmem_c⟩ := hc_tp
  have htp := mem_implicitRegions_iff.mp hm
  have hnd_imps := (List.nodup_append.mp hnodupRegs).2.1
  have hun := unmapRegion_implicit_eq hval hnd_id htp.1 htp.2.1 htp.2.2 hmem_c
  have hlinks : lowerPipeLinks gfd.tyParams θ gLinks c = (gLinks r_tp).map (substGInternalLink θ) := by
    simp [lowerPipeLinks, hun]
  rw [hlinks]
  have hrhs : ((gLinks r_tp).map (substGInternalLink θ)).filterMap
      (LLBCSharp.InternalLink.dataTy c) =
      ((gLinks r_tp).filterMap (gLinkLLBCTy? θ c)).map
        (fun t => LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy t)) := by
    have hgen : ∀ ls : List GInternalLink,
        (∀ l ∈ ls,
          (gLinkLLBCTy? θ c l).map (LLBCSharp.eraseTyData ∘ LLBCSharp.toSymbolicTy) =
            (substGInternalLink θ l).dataTy c) →
        (ls.map (substGInternalLink θ)).filterMap (LLBCSharp.InternalLink.dataTy c) =
          (ls.filterMap (gLinkLLBCTy? θ c)).map
            (fun t => LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy t)) := by
      intro ls hls
      induction ls with
      | nil => rfl
      | cons l ls ih =>
        have heq := hls l List.mem_cons_self
        have htl := ih (fun x hx => hls x (List.mem_cons_of_mem _ hx))
        cases hg : gLinkLLBCTy? θ c l with
        | none =>
          rw [hg] at heq
          simp only [Option.map_none] at heq
          simp only [List.map_cons, List.filterMap_cons, ← heq, hg, htl]
        | some t =>
          rw [hg] at heq
          simp only [Option.map_some, Function.comp_def] at heq
          simp only [List.map_cons, List.filterMap_cons, ← heq, hg, List.map_cons, htl]
    exact hgen (gLinks r_tp) (hvalid (tp, r_tp) hm c hmem_c)
  rw [hrhs]
  have hrem_eq : (substGFunDecl θ gfd (remSlotTysForSubstFanout gfd θ gLinks) remE).toSymbolicFunDecl.remSlotTys =
      (remSlotTysForSubstFanout gfd θ gLinks).map (fun (ρ, τs) => (ρ, τs.map LLBCSharp.toSymbolicTy)) := by
    simp [substGFunDecl, SafeFunDecl.toSymbolicFunDecl, hrem_nil]
  have hfind_map : ∀ l : List (LLBC.RegionVar × List LLBC.Ty),
      ((l.map (fun (ρ, τs) => (ρ, τs.map LLBCSharp.toSymbolicTy))).find? (fun p => p.1 == c)) =
        (l.find? (fun p => p.1 == c)).map (fun (ρ, τs) => (ρ, τs.map LLBCSharp.toSymbolicTy)) := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rcases x with ⟨k, τs⟩
      simp only [List.map_cons, List.find?_cons]
      by_cases h : (k == c) = true <;> simp [h, ih]
  simp only [LLBCSharp.FunDecl.remSlotTysFor, LLBCSharp.lookupErasedSlotTys, hrem_eq, hfind_map]
  have hfind_regs : ∀ (rs : List LLBC.RegionVar) (r_tp' : LLBC.RegionVar),
      rs.Nodup →
      (rs.filterMap (fun c' =>
        let tys := (gLinks r_tp').filterMap (gLinkLLBCTy? θ c')
        if tys.isEmpty then none else some (c', tys))).find? (fun p => p.1 == c) =
      if c ∈ rs then
        let tys := (gLinks r_tp').filterMap (gLinkLLBCTy? θ c)
        if tys.isEmpty then none else some (c, tys)
      else none := by
    intro rs r_tp' hnd
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      rw [List.nodup_cons] at hnd
      dsimp only [List.filterMap_cons]
      by_cases he : ((gLinks r_tp').filterMap (gLinkLLBCTy? θ r)).isEmpty
      · simp only [he, ↓reduceIte, ih hnd.2]
        by_cases hrc : r = c
        · subst hrc; have hnm : r ∉ rs := hnd.1; simp [hnm, he]
        · simp [List.mem_cons, Ne.symm hrc]
      · simp only [he, Bool.false_eq_true, ↓reduceIte]
        rw [List.find?_cons]
        by_cases hrc : r = c
        · subst hrc
          have hbe : (r == r) = true := beq_self_eq_true r
          rw [hbe]; dsimp only
          have hne_emp : ((gLinks r_tp').filterMap (gLinkLLBCTy? θ r)).isEmpty = false :=
            Bool.eq_false_iff.mpr he
          simp [hne_emp]
        · have hbe : (r == c) = false := beq_false_of_ne hrc
          rw [hbe]; dsimp only; rw [ih hnd.2]
          have hm_iff : c ∈ r :: rs ↔ c ∈ rs := ⟨fun h => by
              rcases List.mem_cons.mp h with rfl | hr
              · exact absurd rfl hrc
              · exact hr,
            List.mem_cons_of_mem _⟩
          by_cases hm_c : c ∈ rs
          · have hm_c' : c ∈ r :: rs := List.mem_cons_of_mem _ hm_c
            simp [hm_c, hm_c']
          · have hm_c' : c ∉ r :: rs := fun h => hm_c (hm_iff.mp h)
            simp [hm_c, hm_c']
  have hfind_imps : ∀ (imps : List (TyParamDecl × LLBC.RegionVar)),
      (imps.map (fun p => p.1.id)).Nodup →
      (∀ q ∈ imps, q ∈ gfd.implicitRegions) →
      ((imps.flatMap fun (tp', r_tp') =>
        (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions.eraseDups.filterMap fun c' =>
          let tys := (gLinks r_tp').filterMap (gLinkLLBCTy? θ c')
          if tys.isEmpty then none else some (c', tys)).find? (fun p => p.1 == c)) =
      if (tp, r_tp) ∈ imps then
        let tys := (gLinks r_tp).filterMap (gLinkLLBCTy? θ c)
        if tys.isEmpty then none else some (c, tys)
      else none := by
    intro imps hnd_ids himps
    induction imps with
    | nil => rfl
    | cons q qs ih =>
      rcases q with ⟨tp', r_tp'⟩
      simp only [List.map_cons, List.nodup_cons] at hnd_ids
      have hq_mem := himps (tp', r_tp') List.mem_cons_self
      have hq_tp := mem_implicitRegions_iff.mp hq_mem
      have hih := ih hnd_ids.2 (fun z hz => himps z (List.mem_cons_of_mem _ hz))
      simp only [List.flatMap_cons, List.find?_append]
      rw [hfind_regs (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions.eraseDups r_tp' (nodup_eraseDups _)]
      by_cases heq : (tp', r_tp') = (tp, r_tp)
      · cases heq
        have hmem_c_er : c ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups :=
          List.mem_eraseDups.mpr hmem_c
        simp only [hmem_c_er, ↓reduceIte, List.mem_cons, true_or]
        by_cases he : ((gLinks r_tp).filterMap (gLinkLLBCTy? θ c)).isEmpty
        · simp only [he, ↓reduceIte, Option.none_or]
          have hnot_in : (tp, r_tp) ∉ qs := fun hm' => hnd_ids.1 (List.mem_map_of_mem hm')
          rw [hih]; simp [hnot_in]
        · simp [he]
      · have hne_id : tp'.id ≠ tp.id := by
          intro hid
          have h1 := find?_id_eq_some hnd_id hq_tp.1
          have h2 := find?_id_eq_some hnd_id htp.1
          rw [hid, h2] at h1
          have htp_eq := Option.some.inj h1
          subst htp_eq
          rw [htp.2.2] at hq_tp
          exact heq (by rw [Option.some.inj hq_tp.2.2.symm])
        have hc_not : c ∉ (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions.eraseDups := fun hc' =>
          (hval tp htp.1).2.2.2.2.2.2.2.2.2.2 tp' hq_tp.1 hne_id c hmem_c (List.mem_eraseDups.mp hc')
        have hfalse : (if c ∈ (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions.eraseDups then
            let tys := (gLinks r_tp').filterMap (gLinkLLBCTy? θ c)
            if tys.isEmpty then none else some (c, tys)
          else none) = none := by simp [hc_not]
        rw [hfalse, Option.none_or, hih]
        have hne_sym : (tp, r_tp) ≠ (tp', r_tp') := fun h => heq h.symm
        by_cases hmem_qs : (tp, r_tp) ∈ qs
        · have hmem_cons : (tp, r_tp) ∈ (tp', r_tp') :: qs := List.mem_cons_of_mem _ hmem_qs
          simp [hmem_qs, hmem_cons]
        · have hmem_cons : (tp, r_tp) ∉ (tp', r_tp') :: qs := by
            intro hm; rcases List.mem_cons.mp hm with h1 | h2
            · exact hne_sym h1
            · exact hmem_qs h2
          simp [hmem_qs, hmem_cons]
  have hnd_ids_imps : (gfd.implicitRegions.map (fun p => p.1.id)).Nodup := by
    have hgen : ∀ (tps : List TyParamDecl), (tps.map TyParamDecl.id).Nodup →
        ((tps.filterMap (fun tp => if tp.noBorrows then none else tp.implicitRegion.map (tp, ·))).map
          (fun p => p.1.id)).Nodup := by
      intro tps hnd
      induction tps with
      | nil => exact .nil
      | cons a as ih =>
        simp only [List.map_cons, List.nodup_cons] at hnd
        dsimp only [List.filterMap_cons]
        cases ha : a.noBorrows
        · cases hreg : a.implicitRegion
          · simp only [Bool.false_eq_true, ↓reduceIte, Option.map_none]
            exact ih hnd.2
          · simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some,
              List.map_cons, List.nodup_cons]
            refine ⟨fun hm => ?_, ih hnd.2⟩
            rw [List.mem_map] at hm
            rcases hm with ⟨⟨b, rb⟩, hbm, hbeq⟩
            rw [List.mem_filterMap] at hbm
            rcases hbm with ⟨c', hc', hcopt⟩
            cases hcb : c'.noBorrows <;> simp only [hcb, Bool.false_eq_true, ↓reduceIte] at hcopt
            · cases hcr : c'.implicitRegion <;> simp only [hcr, Option.map_none, Option.map_some] at hcopt
              · cases hcopt
              · cases hcopt
                exact hnd.1 (hbeq.symm ▸ List.mem_map_of_mem hc')
            · cases hcopt
        · simp only [↓reduceIte]; exact ih hnd.2
    exact hgen gfd.tyParams hnd_id
  dsimp only [remSlotTysForSubstFanout]
  rw [hfind_imps gfd.implicitRegions hnd_ids_imps (fun _ h => h)]
  simp only [hm, ↓reduceIte]
  cases he : ((gLinks r_tp).filterMap (gLinkLLBCTy? θ c)).isEmpty
  · simp
  · rw [List.isEmpty_iff.mp he]; simp

/-- When `gfd.remSlotTys = []`, `gfd.remEdgeSlotTys = []`, and `remE = []`, `fd.remEdgeSlotTysFor`
    is `[]` whenever `fd.outerRegionsOfInner ρ_child` has length ≥ 2 (or `fd.remSlotTysFor = []`). -/
theorem remEdgeSlotTysFor_substGFunDecl_nil_fanout
    (gfd : GFunDecl) (θ : TySubst)
    (rem : List (LLBC.RegionVar × List LLBC.Ty))
    (hremE : gfd.remEdgeSlotTys = [])
    (ρ_child ρ_parent : LLBC.RegionVar)
    (hfallback : ((substGFunDecl θ gfd rem []).toSymbolicFunDecl.outerRegionsOfInner ρ_child).length ≤ 1 →
      (substGFunDecl θ gfd rem []).toSymbolicFunDecl.remSlotTysFor ρ_child = []) :
    (substGFunDecl θ gfd rem []).toSymbolicFunDecl.remEdgeSlotTysFor ρ_child ρ_parent = [] := by
  have he : (substGFunDecl θ gfd rem []).toSymbolicFunDecl.remEdgeSlotTys = [] := by
    simp [substGFunDecl, SafeFunDecl.toSymbolicFunDecl, hremE]
  simp only [LLBCSharp.FunDecl.remEdgeSlotTysFor, he, List.find?_nil]
  split
  · exact hfallback ‹_›
  · rfl

/-- When `gfd.remSlotTys = []`, `gfd.remEdgeSlotTys = []`, `rem = remSlotTysForSubstFanout gfd θ gLinks`,
    and `remE = []`, `fd.hasMutSignature = false` forces `fd.remSlotTys = [] ∧ fd.remEdgeSlotTys = []`. -/
theorem remSlotTys_substGFunDecl_eq_nil_of_hasMutSignature_false_fanout
    (gfd : GFunDecl) (θ : TySubst)
    (gLinks : LLBC.RegionVar → List GInternalLink)
    (hrem_nil : gfd.remSlotTys = []) (hremE_nil : gfd.remEdgeSlotTys = [])
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hparamTvars : ∀ p ∈ gfd.params, tvarIn gfd.tyParams p.2 = true)
    (hretTvars : tvarIn gfd.tyParams gfd.retTy = true)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true)
    (hretExp : explicitRegsIn gfd.regions gfd.retTy = true)
    (hparamDag : ∀ p ∈ gfd.params, gtyDagShapeOk gfd.tyParams p.2 = true)
    (hretDag : gtyDagShapeOk gfd.tyParams gfd.retTy = true)
    (hparamAdt : ∀ p ∈ gfd.params, adtTyArgsNoBorrows gfd.tyParams p.2 = true)
    (hretAdt : adtTyArgsNoBorrows gfd.tyParams gfd.retTy = true)
    (hexpNoNest : explicitNotNestedInMut gfd = true)
    (houter_links : ∀ r, ((∀ p ∈ gfd.implicitRegions, p.2 ≠ r) ∨ gfd.outerRegionsOfImplicit r = []) →
      gLinks r = [])
    (hnoMut : (substGFunDecl θ gfd (remSlotTysForSubstFanout gfd θ gLinks) []).toSymbolicFunDecl.hasMutSignature = false) :
    (substGFunDecl θ gfd (remSlotTysForSubstFanout gfd θ gLinks) []).toSymbolicFunDecl.remSlotTys = [] ∧
      (substGFunDecl θ gfd (remSlotTysForSubstFanout gfd θ gLinks) []).toSymbolicFunDecl.remEdgeSlotTys = [] := by
  have he : (substGFunDecl θ gfd (remSlotTysForSubstFanout gfd θ gLinks) []).toSymbolicFunDecl.remEdgeSlotTys = [] := by
    simp [substGFunDecl, SafeFunDecl.toSymbolicFunDecl, hremE_nil]
  refine ⟨?_, he⟩
  have hnest_eq := dagNestedInner_substGFunDecl_eq_multi (remSlotTysForSubstFanout gfd θ gLinks) []
    hval hnd_id hnone himp_complete hnodupRegs hparamTvars hretTvars hparamExp hretExp
    hparamAdt hretAdt hparamDag hretDag hexpNoNest
  have hr : (substGFunDecl θ gfd (remSlotTysForSubstFanout gfd θ gLinks) []).toSymbolicFunDecl.remSlotTys =
      (remSlotTysForSubstFanout gfd θ gLinks).map (fun (ρ, τs) => (ρ, τs.map LLBCSharp.toSymbolicTy)) := by
    simp [substGFunDecl, SafeFunDecl.toSymbolicFunDecl, hrem_nil]
  rw [hr, List.map_eq_nil_iff]
  dsimp only [remSlotTysForSubstFanout]
  rw [List.flatMap_eq_nil_iff]
  intro ⟨tp, r_tp⟩ hm
  rw [List.filterMap_eq_nil_iff]
  intro c hc_mem
  by_cases h0 : gfd.outerRegionsOfImplicit r_tp = []
  · have hnil := houter_links r_tp (.inr h0)
    simp [hnil]
  · exfalso
    have hne : (gfd.outerRegionsOfImplicit r_tp).isEmpty = false := by
      cases he' : (gfd.outerRegionsOfImplicit r_tp).isEmpty
      · rfl
      · exact absurd (List.isEmpty_iff.mp he') h0
    have hc_in : c ∈ (substGFunDecl θ gfd (remSlotTysForSubstFanout gfd θ gLinks) []).toSymbolicFunDecl.nestedInnerRegionsDag := by
      rw [hnest_eq, List.mem_flatMap]
      exact ⟨(tp, r_tp), hm, by simp [hne, hc_mem]⟩
    have hmut := hasMutSignature_substGFunDecl_true_of_nestedInner_fanout hc_in
    rw [hnoMut] at hmut
    cases hmut

end SubstInitFinalDagFanout

end LeanDev.LLBCSharp.Generic
