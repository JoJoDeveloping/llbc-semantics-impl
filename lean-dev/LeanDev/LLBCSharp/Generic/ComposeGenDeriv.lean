import LeanDev.LLBCSharp.Generic.BorrowCheck
import LeanDev.LLBCSharp.Generic.Decls
import LeanDev.LLBCSharp.Generic.SubstTop

/-!
# Generic-Calling-Generic Single-Pass `GenDeriv` (`Generic/ComposeGenDeriv.lean`)

First generic-function-calling-generic-function (`GFunDecl → GFunDecl` via `Or.inr` in
`SymEvalStmtGen.callSymbolic`) single-pass `GenDeriv` over an unconstrained borrow-bearing
type parameter `T`:
- `applyIdTwiceGenDecl`:
  `fn apply_id_twice<T>(x : T) -> T { y := id(move x); ret := id(move y); return }`
- `composeGProg : GProg := [Decls.idGenDecl, applyIdTwiceGenDecl]`
- `applyIdTwiceGenDeriv : GenDeriv composeGProg [] applyIdTwiceGenDecl` &
  `applyIdTwiceGen_borrowChecksGen : BorrowChecksGen composeGProg [] applyIdTwiceGenDecl`
- Public `applyIdTwiceFinalHint` + `@[simp] applyIdTwiceFinalHint_exit`
- `ValidTySubst` witnesses for `T = Int` (`Decls.θ_int`), `T = Cell<Int>` (`Decls.θ_cellInt`),
  `T = &'2 Int` (`Decls.θ_shrInt 2`), and `T = MutexGuard<'2, Int>` (`Decls.θ_mutexGuardInt 2`).
-/

namespace LeanDev.LLBCSharp.Generic

/-! ## Section 1: `applyIdTwiceGenDecl` & `composeGProg` -/

/-- `fn apply_id_twice<T>(x : T) -> T { y := id(move x); ret := id(move y); return }`
    over unconstrained borrow-bearing `T` (`noBorrows = false`, `outlivesRegions = []`). -/
def applyIdTwiceGenDecl : GFunDecl :=
  { name := "apply_id_twice"
    tyParams := [{ id := 0, implicitRegion := some 10 }]
    regions := []
    params := [("x", .tvar 0)]
    locals := [("y", .tvar 0)]
    retVar := "ret"
    retTy := .tvar 0
    body :=
      .seq (.call (.var "y" (.tvar 0)) "id" [.move (.var "x" (.tvar 0))])
        (.seq (.call (.var "ret" (.tvar 0)) "id" [.move (.var "y" (.tvar 0))]) .ret) }

/-- Generic program context containing `[Decls.idGenDecl, applyIdTwiceGenDecl]`. -/
def composeGProg : GProg :=
  [Decls.idGenDecl, applyIdTwiceGenDecl]

/-- `GFunSig` view of `Decls.idGenDecl` for `Or.inr` in `SymEvalStmtGen.callSymbolic`. -/
def idGenSig : GFunSig :=
  { name := Decls.idGenDecl.name
    tyParams := Decls.idGenDecl.tyParams
    regions := Decls.idGenDecl.regions
    params := Decls.idGenDecl.params
    retTy := Decls.idGenDecl.retTy
    outlives := Decls.idGenDecl.outlives }

/-! ## Section 2: Small Generic Derivation Helpers -/

theorem applyIdTwice_sizeEqBool_of_eqUpToRegions {τ₁ τ₂ : GTy} (h : τ₁.eqUpToRegions τ₂ = true) :
    sizeEqBool τ₁ τ₂ = true := by
  unfold sizeEqBool sizeEqBoolAux
  simp [h]

theorem applyIdTwice_not_containsLoan_empty (ℓ : LLBC.Loan) :
    ¬ GAbsMap.containsLoan (fun _ => ([], [])) (fun _ => []) (fun _ => []) ℓ := by
  rintro ⟨_, h | h | h | h⟩ <;> simp at h

theorem applyIdTwice_not_containsSym_empty (σ : LLBCSharp.SymId) :
    ¬ GAbsMap.containsSym (fun _ => ([], [])) (fun _ => []) (fun _ => []) σ := by
  rintro ⟨_, h | h | h | h⟩ <;> simp at h

def applyIdTwice_initExternList_cast {tps : List TyParamDecl} {Ω : GState} {τs : List GTy}
    {A₀ A₁ : LLBC.RegionVar → List GVal × List GAbsProj}
    {P₀ P₁ M₀ M₁ : LLBC.RegionVar → List GAbsProj}
    (hA : A₀ = A₁) (hP : P₀ = P₁) (hM : M₀ = M₁)
    (hx : InitExternGenList tps Ω τs A₀ P₀ M₀) :
    InitExternGenList tps Ω τs A₁ P₁ M₁ :=
  hA ▸ hP ▸ hM ▸ hx

def applyIdTwice_projOutputList_cast {tps : List TyParamDecl} {Ω : GState} {τs : List GTy}
    {vs : List GVal}
    {A₀ A₁ : LLBC.RegionVar → List GVal × List GAbsProj}
    {P₀ P₁ M₀ M₁ : LLBC.RegionVar → List GAbsProj}
    (hA : A₀ = A₁) (hP : P₀ = P₁) (hM : M₀ = M₁)
    (hx : ProjOutputGenList tps Ω τs vs A₀ P₀ M₀) :
    ProjOutputGenList tps Ω τs vs A₁ P₁ M₁ :=
  hA ▸ hP ▸ hM ▸ hx

theorem applyIdTwice_projsTy_of_bool {tps : List TyParamDecl} {Ω : GState}
    {σ : LLBCSharp.SymId} {τ : GTy}
    (h : Ω.abs.all (fun A => A.projs.all (fun p =>
      !p.containsSym σ || (A.isImplicit && decide (p.ty = τ) &&
        p.regions.all (fun r => decide (r ∈ τ.allRegionsGen tps))))) = true) :
    ∀ A ∈ Ω.abs, ∀ p ∈ A.projs, p.containsSym σ = true →
      A.isImplicit = true ∧ p.ty = τ ∧ ∀ r ∈ p.regions, r ∈ τ.allRegionsGen tps := by
  intro A hA p hp hcs
  rw [List.all_eq_true] at h
  have hpall := h A hA
  rw [List.all_eq_true] at hpall
  have hok := hpall p hp
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hok
  rcases hok with hfalse | ⟨⟨himp, hty⟩, hregs⟩
  · rw [hcs] at hfalse; cases hfalse
  · exact ⟨himp, hty, hregs⟩

/-! ## Section 3: `InitSymGen` (`applyIdTwice_init`) -/

def applyIdTwice_A_ext : LLBC.RegionVar → List GVal × List GAbsProj := fun _ => ([], [])
def applyIdTwice_P_ext : LLBC.RegionVar → List GAbsProj := fun _ => []
def applyIdTwice_M_ext : LLBC.RegionVar → List GAbsProj :=
  fun r => if r == 10 then [.projBorrows 1 (.tvar 0) [10]] else []

def applyIdTwice_A_out0 : LLBC.RegionVar → List GVal × List GAbsProj := fun _ => ([], [])
def applyIdTwice_P_out0 : LLBC.RegionVar → List GAbsProj := fun _ => []
def applyIdTwice_M_out0 : LLBC.RegionVar → List GAbsProj :=
  fun r => if r == 10 then [.projLoans 0 (.tvar 0) [10]] else []

def applyIdTwice_abs_in : List GRegionAbs :=
  buildGenAbsList applyIdTwiceGenDecl [] [0] [1]
    (fun r => ((applyIdTwice_A_ext r).1 ++ (applyIdTwice_A_out0 r).1,
               (applyIdTwice_A_ext r).2 ++ (applyIdTwice_A_out0 r).2))
    (fun r => applyIdTwice_P_ext r ++ applyIdTwice_P_out0 r)
    (fun r => applyIdTwice_M_ext r ++ applyIdTwice_M_out0 r)

def applyIdTwice_Ω₀ : GState :=
  ((((GState.mk [] [] 0 0 0).bindVars [("x", .symB 0 (.tvar 0))]).bindBotVars
    applyIdTwiceGenDecl.locals).setIdent (.var applyIdTwiceGenDecl.retVar)
    (.bot applyIdTwiceGenDecl.retTy)).pushAbsList applyIdTwice_abs_in

def applyIdTwice_init :
    InitSymGen applyIdTwiceGenDecl [] applyIdTwice_A_ext applyIdTwice_P_ext applyIdTwice_M_ext
      [.symB 0 (.tvar 0)] applyIdTwice_Ω₀ := by
  have hext0 : InitExternGen applyIdTwiceGenDecl.tyParams (GState.mk [] [] 0 0 0) (.tvar 0)
      applyIdTwice_A_ext applyIdTwice_P_ext applyIdTwice_M_ext :=
    InitExternGen.symProjTvar (tp := { id := 0, implicitRegion := some 10 })
      (by decide) rfl rfl rfl
  have hout0 : ProjOutputGen applyIdTwiceGenDecl.tyParams (GState.mk [] [] 0 0 0) (.tvar 0)
      (.symB 0 (.tvar 0)) applyIdTwice_A_out0 applyIdTwice_P_out0 applyIdTwice_M_out0 :=
    ProjOutputGen.symProjTvar (tp := { id := 0, implicitRegion := some 10 })
      (by decide) rfl rfl rfl
  refine InitSymGen.mk (pipeIds := [0]) (mainImpIds := [1])
    (A_out := applyIdTwice_A_out0) (P_out := applyIdTwice_P_out0) (M_out := applyIdTwice_M_out0)
    (A_in := applyIdTwice_abs_in)
    rfl rfl rfl (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ rfl rfl
  · refine applyIdTwice_initExternList_cast
      (by funext r; simp [applyIdTwice_A_ext])
      (by funext r; simp [applyIdTwice_P_ext])
      (by funext r; simp [applyIdTwice_M_ext])
      (InitExternGenList.cons hext0 .nil ?_ ?_)
    · intro ℓ _; exact applyIdTwice_not_containsLoan_empty ℓ
    · intro σ _; exact applyIdTwice_not_containsSym_empty σ
  · refine applyIdTwice_projOutputList_cast
      (by funext r; simp [applyIdTwice_A_out0])
      (by funext r; simp [applyIdTwice_P_out0])
      (by funext r; simp [applyIdTwice_M_out0])
      (ProjOutputGenList.cons hout0 .nil ?_)
    · refine ⟨fun ℓ _ => ⟨rfl, applyIdTwice_not_containsLoan_empty ℓ⟩,
              fun σ _ => ⟨rfl, applyIdTwice_not_containsSym_empty σ⟩⟩
  · intro ℓ h
    simp only [GAbsMap.containsLoan, applyIdTwice_A_ext, applyIdTwice_P_ext,
      applyIdTwice_M_ext, List.any_nil] at h
    rcases h with ⟨r, hr⟩
    by_cases hr10 : r = 10
    · subst hr10; simp [GAbsProj.containsLoan] at hr
    · simp [hr10] at hr
  · intro σ h
    have hσ : σ = 1 := by
      simp only [GAbsMap.containsSym, applyIdTwice_A_ext, applyIdTwice_P_ext,
        applyIdTwice_M_ext, List.any_nil] at h
      rcases h with ⟨r, hr⟩
      by_cases hr10 : r = 10
      · subst hr10; simpa [GAbsProj.containsSym] using hr
      · simp [hr10] at hr
    subst hσ
    refine ⟨rfl, fun hcon => ?_⟩
    simp only [GAbsMap.containsSym, applyIdTwice_A_out0, applyIdTwice_P_out0,
      applyIdTwice_M_out0, List.any_nil] at hcon
    rcases hcon with ⟨r', hr'⟩
    by_cases hr'10 : r' = 10
    · subst hr'10; simp [GAbsProj.containsSym] at hr'
    · simp [hr'10] at hr'

/-! ## Section 4: Generic-to-Generic Symbolic Calls (`applyIdTwice_eval`) -/

theorem applyIdTwice_validTyInst_id :
    ValidTyInstGen applyIdTwiceGenDecl.tyParams (idGenSig.regions.map id)
      idGenSig.tyParams (fun _ => .tvar 0) id := by
  intro tp htp
  simp only [idGenSig, Decls.idGenDecl, List.mem_singleton] at htp
  subst htp
  refine ⟨rfl, rfl, rfl, rfl, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; exact absurd rfl h
  · intro ρ hρ hmem; simp [idGenSig, Decls.idGenDecl] at hmem
  · intro tp' htp' hne
    simp only [idGenSig, Decls.idGenDecl, List.mem_singleton] at htp'
    subst htp'
    exact False.elim (hne rfl)

-- Call 1: `y := id(move x)`
def applyIdTwice_Ω₁_n : GState :=
  (applyIdTwice_Ω₀.updateHole? (.inVar (.var "x") .hole) (.bot (.tvar 0))).getD applyIdTwice_Ω₀

def applyIdTwice_call1_abs : GRegionAbs :=
  { absId := 2, regions := [10],
    projs := [.projBorrows 0 (.tvar 0) [10], .projLoans 2 (.tvar 0) [10]],
    isImplicit := true, isPipe := false }

def applyIdTwice_Ω₁_abs : GState :=
  applyIdTwice_Ω₁_n.pushAbsList [applyIdTwice_call1_abs]

def applyIdTwice_Ω₁_u : GState :=
  (applyIdTwice_Ω₁_abs.updateHole? (.inVar (.var "y") .hole) (.symB 2 (.tvar 0))).getD
    applyIdTwice_Ω₁_abs

def applyIdTwice_Ω₁ : GState :=
  applyIdTwice_Ω₁_u.setIdent (.unnamed 0) (.bot (.tvar 0))

def applyIdTwice_step1 :
    SymEvalStmtGen applyIdTwiceGenDecl.tyParams composeGProg []
      applyIdTwice_Ω₀ (.call (.var "y" (.tvar 0)) "id" [.move (.var "x" (.tvar 0))])
      [(.unit, applyIdTwice_Ω₁)] := by
  have hx : EvalOpGen applyIdTwiceGenDecl.tyParams applyIdTwice_Ω₀
      (.move (.var "x" (.tvar 0))) (.symB 0 (.tvar 0)) applyIdTwice_Ω₁_n :=
    EvalOpGen.move rfl (ResolvePlaceGen.base rfl) rfl rfl rfl
      (applyIdTwice_sizeEqBool_of_eqUpToRegions (by decide))
  have hwt : WellTypedArgsGen applyIdTwiceGenDecl.tyParams applyIdTwice_Ω₁_n [10]
      [.symB 0 (.tvar 0)] [.tvar 0] :=
    WellTypedArgsGen.cons
      (WellTypedArgGen.symProj rfl rfl
        (fun r hr => by
          have hr' : 10 = r := by
            dsimp [applyIdTwiceGenDecl, GTy.containsRegion] at hr
            simpa using hr
          exact List.mem_singleton.mpr hr'.symm)
        rfl (Or.inr (Or.inr ⟨0, rfl⟩)) rfl rfl)
      .nil
  let A_in_projs₁ : LLBC.RegionVar → List GAbsProj :=
    fun r => if r == 10 then [.projBorrows 0 (.tvar 0) [10]] else []
  have hin : ∀ ρ ∈ ([] : List LLBC.RegionVar) ++ implicitRegsGen applyIdTwiceGenDecl.tyParams,
      Nonempty (ProjInputsGen applyIdTwiceGenDecl.tyParams ρ [.symB 0 (.tvar 0)] [.tvar 0]
        [] (A_in_projs₁ ρ) []) := by
    intro ρ hρ
    have hρ10 : ρ = 10 := by
      simpa [implicitRegsGen, applyIdTwiceGenDecl] using hρ
    subst hρ10
    exact ⟨ProjInputsGen.cons (ProjInputGen.symProj (by decide) rfl rfl rfl) .nil⟩
  have hout : ProjOutputGen applyIdTwiceGenDecl.tyParams applyIdTwice_Ω₁_n (.tvar 0)
      (.symB 2 (.tvar 0)) (fun _ => ([], [])) (fun _ => [])
      (fun r => if r == 10 then [.projLoans 2 (.tvar 0) [10]] else []) :=
    ProjOutputGen.symProjTvar (tp := { id := 0, implicitRegion := some 10 })
      (by decide) rfl rfl rfl
  have hinst : GInstSig applyIdTwiceGenDecl.tyParams idGenSig (fun _ => .tvar 0) id
      applyIdTwice_Ω₁_n [.symB 0 (.tvar 0)] (.symB 2 (.tvar 0))
      [applyIdTwice_call1_abs] applyIdTwice_Ω₁_abs := by
    refine GInstSig.mk (absIds := []) (pipeIds := []) (mainImpIds := [2])
      (A_in_vals := fun _ => []) (A_in_projs := A_in_projs₁) (P_in := fun _ => [])
      rfl rfl (by decide) rfl rfl rfl (by decide) ?_ hwt hin hout ?_ ?_
      (applyIdTwice_sizeEqBool_of_eqUpToRegions (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
    · intro id hm; simp at hm; subst hm; rfl
    · intro v hv _ hc; simp at hv; subst hv; cases hc
    · intro v hv _ _; simp at hv; subst hv; rfl
  have hupd : UpdatePlaceGen applyIdTwice_Ω₁_abs (.var "y" (.tvar 0)) (.symB 2 (.tvar 0))
      (.bot (.tvar 0)) applyIdTwice_Ω₁_u :=
    UpdatePlaceGen.mk rfl (ResolvePlaceGen.base rfl) rfl rfl rfl
      (applyIdTwice_sizeEqBool_of_eqUpToRegions (by decide))
      (applyIdTwice_sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl
  exact SymEvalStmtGen.callSymbolic (sig := idGenSig) (tyInst := fun _ => .tvar 0)
    (regMap := id) (u := 0)
    rfl (Or.inr ⟨Decls.idGenDecl, List.mem_cons_self, rfl⟩) rfl (by decide)
    (fun _ _ _ _ _ h => by simp [idGenSig, Decls.idGenDecl] at h)
    applyIdTwice_validTyInst_id
    (fun _ h => by simp [idGenSig, Decls.idGenDecl, GTy.allExplicitRegions] at h)
    (EvalArgsGen.cons hx (.nil _)) hinst hupd rfl

-- Call 2: `ret := id(move y)`
def applyIdTwice_Ω₂_n : GState :=
  (applyIdTwice_Ω₁.updateHole? (.inVar (.var "y") .hole) (.bot (.tvar 0))).getD applyIdTwice_Ω₁

def applyIdTwice_call2_abs : GRegionAbs :=
  { absId := 3, regions := [10],
    projs := [.projBorrows 2 (.tvar 0) [10], .projLoans 3 (.tvar 0) [10]],
    isImplicit := true, isPipe := false }

def applyIdTwice_Ω₂_abs : GState :=
  applyIdTwice_Ω₂_n.pushAbsList [applyIdTwice_call2_abs]

def applyIdTwice_Ω₂_u : GState :=
  (applyIdTwice_Ω₂_abs.updateHole? (.inVar (.var "ret") .hole) (.symB 3 (.tvar 0))).getD
    applyIdTwice_Ω₂_abs

def applyIdTwice_Ω_exit : GState :=
  applyIdTwice_Ω₂_u.setIdent (.unnamed 1) (.bot (.tvar 0))

def applyIdTwice_step2 :
    SymEvalStmtGen applyIdTwiceGenDecl.tyParams composeGProg []
      applyIdTwice_Ω₁ (.call (.var "ret" (.tvar 0)) "id" [.move (.var "y" (.tvar 0))])
      [(.unit, applyIdTwice_Ω_exit)] := by
  have hy : EvalOpGen applyIdTwiceGenDecl.tyParams applyIdTwice_Ω₁
      (.move (.var "y" (.tvar 0))) (.symB 2 (.tvar 0)) applyIdTwice_Ω₂_n :=
    EvalOpGen.move rfl (ResolvePlaceGen.base rfl) rfl rfl rfl
      (applyIdTwice_sizeEqBool_of_eqUpToRegions (by decide))
  have hwt : WellTypedArgsGen applyIdTwiceGenDecl.tyParams applyIdTwice_Ω₂_n [10]
      [.symB 2 (.tvar 0)] [.tvar 0] :=
    WellTypedArgsGen.cons
      (WellTypedArgGen.symProj rfl rfl
        (fun r hr => by
          have hr' : 10 = r := by
            dsimp [applyIdTwiceGenDecl, GTy.containsRegion] at hr
            simpa using hr
          exact List.mem_singleton.mpr hr'.symm)
        rfl (Or.inr (Or.inr ⟨0, rfl⟩)) rfl rfl)
      .nil
  let A_in_projs₂ : LLBC.RegionVar → List GAbsProj :=
    fun r => if r == 10 then [.projBorrows 2 (.tvar 0) [10]] else []
  have hin : ∀ ρ ∈ ([] : List LLBC.RegionVar) ++ implicitRegsGen applyIdTwiceGenDecl.tyParams,
      Nonempty (ProjInputsGen applyIdTwiceGenDecl.tyParams ρ [.symB 2 (.tvar 0)] [.tvar 0]
        [] (A_in_projs₂ ρ) []) := by
    intro ρ hρ
    have hρ10 : ρ = 10 := by
      simpa [implicitRegsGen, applyIdTwiceGenDecl] using hρ
    subst hρ10
    exact ⟨ProjInputsGen.cons (ProjInputGen.symProj (by decide) rfl rfl rfl) .nil⟩
  have hout : ProjOutputGen applyIdTwiceGenDecl.tyParams applyIdTwice_Ω₂_n (.tvar 0)
      (.symB 3 (.tvar 0)) (fun _ => ([], [])) (fun _ => [])
      (fun r => if r == 10 then [.projLoans 3 (.tvar 0) [10]] else []) :=
    ProjOutputGen.symProjTvar (tp := { id := 0, implicitRegion := some 10 })
      (by decide) rfl rfl rfl
  have hinst : GInstSig applyIdTwiceGenDecl.tyParams idGenSig (fun _ => .tvar 0) id
      applyIdTwice_Ω₂_n [.symB 2 (.tvar 0)] (.symB 3 (.tvar 0))
      [applyIdTwice_call2_abs] applyIdTwice_Ω₂_abs := by
    refine GInstSig.mk (absIds := []) (pipeIds := []) (mainImpIds := [3])
      (A_in_vals := fun _ => []) (A_in_projs := A_in_projs₂) (P_in := fun _ => [])
      rfl rfl (by decide) rfl rfl rfl (by decide) ?_ hwt hin hout ?_ ?_
      (applyIdTwice_sizeEqBool_of_eqUpToRegions (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
    · intro id hm; simp at hm; subst hm; rfl
    · intro v hv _ hc; simp at hv; subst hv; cases hc
    · intro v hv _ _; simp at hv; subst hv; rfl
  have hupd : UpdatePlaceGen applyIdTwice_Ω₂_abs (.var "ret" (.tvar 0)) (.symB 3 (.tvar 0))
      (.bot (.tvar 0)) applyIdTwice_Ω₂_u :=
    UpdatePlaceGen.mk rfl (ResolvePlaceGen.base rfl) rfl rfl rfl
      (applyIdTwice_sizeEqBool_of_eqUpToRegions (by decide))
      (applyIdTwice_sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl
  exact SymEvalStmtGen.callSymbolic (sig := idGenSig) (tyInst := fun _ => .tvar 0)
    (regMap := id) (u := 1)
    rfl (Or.inr ⟨Decls.idGenDecl, List.mem_cons_self, rfl⟩) rfl (by decide)
    (fun _ _ _ _ _ h => by simp [idGenSig, Decls.idGenDecl] at h)
    applyIdTwice_validTyInst_id
    (fun _ h => by simp [idGenSig, Decls.idGenDecl, GTy.allExplicitRegions] at h)
    (EvalArgsGen.cons hy (.nil _)) hinst hupd rfl

def applyIdTwice_eval :
    SymEvalStmtGen applyIdTwiceGenDecl.tyParams composeGProg []
      applyIdTwice_Ω₀ applyIdTwiceGenDecl.body [(.ret, applyIdTwice_Ω_exit)] :=
  SymEvalStmtGen.seq applyIdTwice_step1
    (SymEvalContGen.consUnit
      (SymEvalStmtGen.seq applyIdTwice_step2
        (SymEvalContGen.consUnit (SymEvalStmtGen.ret applyIdTwice_Ω_exit) (.nil .ret)))
      (.nil _))

/-! ## Section 5: `FinalSymGen` via Dual `MergeAbsGen.projCancel`, Hints, & `GenDeriv` -/

def applyIdTwice_M_out_f : LLBC.RegionVar → List GAbsProj :=
  fun r => if r == 10 then [.projLoans 4 (.tvar 0) [10]] else []

def applyIdTwice_A_sig : List GRegionAbs :=
  buildGenAbsList applyIdTwiceGenDecl [] [0] [1]
    (fun r => ((applyIdTwice_A_ext r).1, (applyIdTwice_A_ext r).2))
    (fun r => applyIdTwice_P_ext r)
    (fun r => applyIdTwice_M_out_f r ++ applyIdTwice_M_ext r)

def applyIdTwiceFinalState : GState :=
  ((((GState.mk [] [] 0 0 0).bindBotVars applyIdTwiceGenDecl.params).bindBotVars
    applyIdTwiceGenDecl.locals).setIdent (.var applyIdTwiceGenDecl.retVar)
    (.symB 4 (.tvar 0))).pushAbsList applyIdTwice_A_sig

def applyIdTwice_init_abs : GRegionAbs :=
  { absId := 1, regions := [10],
    projs := [.projBorrows 1 (.tvar 0) [10], .projLoans 0 (.tvar 0) [10]],
    isImplicit := true, isPipe := false }

def applyIdTwice_merged12_abs : GRegionAbs :=
  { absId := 1, regions := [10],
    projs := [.projBorrows 1 (.tvar 0) [10], .projLoans 2 (.tvar 0) [10]],
    isImplicit := true, isPipe := false }

def applyIdTwice_merged123_abs : GRegionAbs :=
  { absId := 1, regions := [10],
    projs := [.projBorrows 1 (.tvar 0) [10], .projLoans 3 (.tvar 0) [10]],
    isImplicit := true, isPipe := false }

def applyIdTwice_Ω_er0 : GState :=
  applyIdTwice_Ω_exit.eraseIdent (.unnamed 0)

def applyIdTwice_Ω_er : GState :=
  applyIdTwice_Ω_er0.eraseIdent (.unnamed 1)

def applyIdTwice_Ω_m1 : GState :=
  ((applyIdTwice_Ω_er.removeAbs 1).removeAbs 2).pushAbs applyIdTwice_merged12_abs

def applyIdTwice_Ω_m2 : GState :=
  ((applyIdTwice_Ω_m1.removeAbs 1).removeAbs 3).pushAbs applyIdTwice_merged123_abs

def applyIdTwice_Ω_sub : GState :=
  applyIdTwice_Ω_m2.substSymB 4 3

def applyIdTwice_rel_final :
    StateRelGen applyIdTwiceGenDecl.tyParams applyIdTwice_Ω_exit applyIdTwiceFinalState := by
  have hu0 : StateRelGen applyIdTwiceGenDecl.tyParams applyIdTwice_Ω_exit applyIdTwice_Ω_er0 :=
    StateRelGen.toAbs (u := 0) (v := .bot (.tvar 0)) (As := [])
      rfl (.empty rfl) (by decide) (fun _ hmem => by cases hmem)
  have hu1 : StateRelGen applyIdTwiceGenDecl.tyParams applyIdTwice_Ω_er0 applyIdTwice_Ω_er :=
    StateRelGen.toAbs (u := 1) (v := .bot (.tvar 0)) (As := [])
      rfl (.empty rfl) (by decide) (fun _ hmem => by cases hmem)
  have hm1 : StateRelGen applyIdTwiceGenDecl.tyParams applyIdTwice_Ω_er applyIdTwice_Ω_m1 := by
    refine StateRelGen.mergeAbs
      (A₀ := applyIdTwice_init_abs) (A₁ := applyIdTwice_call1_abs)
      (A := applyIdTwice_merged12_abs)
      rfl rfl (by decide) ?_
      (by unfold GState.UniqueAbsAt; decide) (by unfold GState.UniqueAbsAt; decide)
      (by unfold GState.FreshAbsId GState.hasAbsId; decide)
      (fun _ hc => by cases hc) (fun _ hc => by cases hc) (fun _ hc _ => by cases hc)
      ?_ ?_ (by decide) rfl rfl
      (by intro C hC _ _; revert C hC; decide)
      ?_ ?_ (by decide) (by decide) rfl rfl
    · exact MergeAbsGen.projCancel
        (pre₀ := [.projBorrows 1 (.tvar 0) [10]]) (suf₀ := [])
        (pre₁ := []) (suf₁ := [.projLoans 2 (.tvar 0) [10]])
        rfl rfl (applyIdTwice_sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl rfl
        (MergeAbsGen.union _ _ 1 ⟨(fun h => by cases h), (fun h => by cases h)⟩ ⟨rfl, rfl⟩)
    · intro σ τ₀ τ₁ R₀ R₁ hp₀ hp₁
      simp only [applyIdTwice_init_abs, List.mem_cons, List.not_mem_nil, or_false] at hp₀
      simp only [applyIdTwice_call1_abs, List.mem_cons, List.not_mem_nil, or_false] at hp₁
      rcases hp₀ with hp₀ | hp₀ <;> cases hp₀
      rcases hp₁ with hp₁ | hp₁ <;> cases hp₁
      decide
    · intro p hp q hq
      revert p hp q hq
      decide
    · intro _ _ _ _ h; rcases h with h | h <;> cases h
    · intro _ _ _ _ h; rcases h with h | h <;> cases h
  have hm2 : StateRelGen applyIdTwiceGenDecl.tyParams applyIdTwice_Ω_m1 applyIdTwice_Ω_m2 := by
    refine StateRelGen.mergeAbs
      (A₀ := applyIdTwice_merged12_abs) (A₁ := applyIdTwice_call2_abs)
      (A := applyIdTwice_merged123_abs)
      rfl rfl (by decide) ?_
      (by unfold GState.UniqueAbsAt; decide) (by unfold GState.UniqueAbsAt; decide)
      (by unfold GState.FreshAbsId GState.hasAbsId; decide)
      (fun _ hc => by cases hc) (fun _ hc => by cases hc) (fun _ hc _ => by cases hc)
      ?_ ?_ (by decide) rfl rfl
      (by intro C hC _ _; revert C hC; decide)
      ?_ ?_ (by decide) (by decide) rfl rfl
    · exact MergeAbsGen.projCancel
        (pre₀ := [.projBorrows 1 (.tvar 0) [10]]) (suf₀ := [])
        (pre₁ := []) (suf₁ := [.projLoans 3 (.tvar 0) [10]])
        rfl rfl (applyIdTwice_sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl rfl
        (MergeAbsGen.union _ _ 1 ⟨(fun h => by cases h), (fun h => by cases h)⟩ ⟨rfl, rfl⟩)
    · intro σ τ₀ τ₁ R₀ R₁ hp₀ hp₁
      simp only [applyIdTwice_merged12_abs, List.mem_cons, List.not_mem_nil, or_false] at hp₀
      simp only [applyIdTwice_call2_abs, List.mem_cons, List.not_mem_nil, or_false] at hp₁
      rcases hp₀ with hp₀ | hp₀ <;> cases hp₀
      rcases hp₁ with hp₁ | hp₁ <;> cases hp₁
      decide
    · intro p hp q hq
      revert p hp q hq
      decide
    · intro _ _ _ _ h; rcases h with h | h <;> cases h
    · intro _ _ _ _ h; rcases h with h | h <;> cases h
  have hsub : StateRelGen applyIdTwiceGenDecl.tyParams applyIdTwice_Ω_m2 applyIdTwice_Ω_sub :=
    StateRelGen.substSymBAt (.inVar (.var "ret") .hole) 4 3 (.tvar 0)
      rfl rfl rfl rfl (applyIdTwice_projsTy_of_bool (by decide)) rfl
  let A_sub : GRegionAbs :=
    { absId := 1, regions := [10],
      projs := [.projBorrows 1 (.tvar 0) [10], .projLoans 4 (.tvar 0) [10]],
      isImplicit := true, isPipe := false }
  have hA_sub : applyIdTwice_Ω_sub.lookupAbs? 1 = some A_sub := rfl
  have hperm : StateRelGen applyIdTwiceGenDecl.tyParams applyIdTwice_Ω_sub
      applyIdTwiceFinalState :=
    StateRelGen.absPermProjs (Ω_l := applyIdTwice_Ω_sub) (A := A_sub) hA_sub
      (List.Perm.swap _ _ _) (by decide) (by unfold GState.UniqueAbsAt; decide)
  exact .trans hu0 (.trans hu1 (.trans hm1 (.trans hm2 (.trans hsub hperm))))

def applyIdTwiceFinal :
    FinalSymGen applyIdTwiceGenDecl [] applyIdTwice_A_ext applyIdTwice_P_ext applyIdTwice_M_ext
      applyIdTwice_Ω₀ applyIdTwice_Ω_exit applyIdTwiceFinalState := by
  refine FinalSymGen.mk (pipeIds := [0]) (mainImpIds := [1])
    (A_out := fun _ => ([], [])) (P_out := fun _ => []) (M_out := applyIdTwice_M_out_f)
    (impLinks := fun _ => []) (v_out := .symB 4 (.tvar 0)) (A_sig := applyIdTwice_A_sig)
    rfl rfl (by decide) ?_ ?_ ?_ ?_ ?_ rfl rfl applyIdTwice_rel_final
  · intro p hp hne
    simp [applyIdTwiceGenDecl, GFunDecl.outerRegionsOfImplicit, GTy.collectOuterOfImplicit] at hne
  · exact ProjOutputGen.symProjTvar (tp := { id := 0, implicitRegion := some 10 })
      (by decide) rfl rfl rfl
  · exact ProjOutputGen.symProjTvar (tp := { id := 0, implicitRegion := some 10 })
      (by decide) rfl rfl rfl
  · intro p hp; simp [GInternalLink.mutBeforeSymProjGen]
  · intro r _; rfl

def applyIdTwiceReorgHint : ReorgHint applyIdTwiceGenDecl.tyParams :=
  fun _ _ => none

def applyIdTwiceRelHint : RelHint applyIdTwiceGenDecl.tyParams :=
  fun _ _ => none

def applyIdTwiceFinalHint (Ω' : GState) :
    Option (PSigma fun Ω₁ =>
      FinalSymGen applyIdTwiceGenDecl [] applyIdTwice_A_ext applyIdTwice_P_ext
        applyIdTwice_M_ext applyIdTwice_Ω₀ Ω' Ω₁) :=
  if h : Ω' = applyIdTwice_Ω_exit then some (h ▸ ⟨applyIdTwiceFinalState, applyIdTwiceFinal⟩)
  else none

@[simp] theorem applyIdTwiceFinalHint_exit :
    applyIdTwiceFinalHint applyIdTwice_Ω_exit = some ⟨applyIdTwiceFinalState, applyIdTwiceFinal⟩ := by
  simp only [applyIdTwiceFinalHint, dite_true]

def applyIdTwiceGenDeriv : GenDeriv composeGProg [] applyIdTwiceGenDecl := by
  refine GenDeriv.mk applyIdTwice_init applyIdTwice_eval ?_
  intro p hp
  simp only [List.mem_singleton] at hp
  subst hp
  exact Or.inr ⟨applyIdTwiceFinalState, rfl, ⟨applyIdTwiceFinal⟩⟩

theorem applyIdTwiceGenDeriv_indices_eq :
    (match applyIdTwiceGenDeriv with
      | @GenDeriv.mk _ _ _ absIds A_ext P_ext M_ext _ Ω₀ .. =>
          (absIds, A_ext, P_ext, M_ext, Ω₀)) =
      ([], applyIdTwice_A_ext, applyIdTwice_P_ext, applyIdTwice_M_ext, applyIdTwice_Ω₀) := rfl

theorem applyIdTwiceGen_borrowChecksGen :
    BorrowChecksGen composeGProg [] applyIdTwiceGenDecl :=
  ⟨applyIdTwiceGenDeriv⟩

/-! ## Section 6: Concrete `ValidTySubst` Witnesses -/

theorem validTySubst_applyIdTwice_int :
    ValidTySubst applyIdTwiceGenDecl.tyParams applyIdTwiceGenDecl.regions Decls.θ_int :=
  validTySubstBool_sound (by decide)

theorem validTySubst_applyIdTwice_cellInt :
    ValidTySubst applyIdTwiceGenDecl.tyParams applyIdTwiceGenDecl.regions Decls.θ_cellInt :=
  validTySubstBool_sound (by decide)

theorem validTySubst_applyIdTwice_shrInt :
    ValidTySubst applyIdTwiceGenDecl.tyParams applyIdTwiceGenDecl.regions (Decls.θ_shrInt 2) :=
  validTySubstBool_sound (by decide)

theorem validTySubst_applyIdTwice_mutexGuardInt :
    ValidTySubst applyIdTwiceGenDecl.tyParams applyIdTwiceGenDecl.regions
      (Decls.θ_mutexGuardInt 2) :=
  validTySubstBool_sound (by decide)

end LeanDev.LLBCSharp.Generic
