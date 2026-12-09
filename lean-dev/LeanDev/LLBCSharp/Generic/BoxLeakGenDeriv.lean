import LeanDev.LLBCSharp.Generic.BorrowCheck
import LeanDev.LLBCSharp.Generic.Decls

/-!
# Polymorphic `Box::leak` Generic Signature, Client, & Single-Pass `GenDeriv` (`Generic/BoxLeakGenDeriv.lean`)

Stage 4 generic formalization of `box_leak_val<'0, T: 'static>(x: T) -> &'0 mut T` and its
polymorphic safe client `leak_and_swap<'0, T: 'static>(x: T, y: T) -> &'0 mut T`:
1. `gBoxLeakValSig` & `gBoxLeakExternSigs := [gBoxLeakValSig, Decls.gMemSwapSig]`.
2. `leakAndSwapGenDecl`: single polymorphic `GFunDecl` with `noBorrows := true` (`T: 'static`).
3. `leakAndSwapGenDeriv : GenDeriv [leakAndSwapGenDecl] gBoxLeakExternSigs leakAndSwapGenDecl` &
   `leakAndSwapGen_borrowChecksGen`, checked once at the generic level for instantiation at
   multiple concrete `'static` types (`Int`, `Cell<Int>`).
-/

namespace LeanDev.LLBCSharp.Generic.BoxLeak

open LeanDev.LLBCSharp.Generic

/-! ## Section 1: `gBoxLeakValSig`, `leakAndSwapGenDecl`, & `InitSymGen` -/

/-- Generic signature for `box_leak_val<'0, T: 'static>(x: T) -> &'0 mut T` (`emitBack := false`). -/
def gBoxLeakValSig : GFunSig :=
  { name := "box_leak_val"
    tyParams := [{ id := 0, noBorrows := true }]
    regions := [0]
    params := [("x", .tvar 0)]
    retTy := .refMut 0 (.tvar 0)
    emitBack := false }

/-- Generic extern signatures used by `leak_and_swap`: `box_leak_val` and `mem_swap`. -/
def gBoxLeakExternSigs : List GFunSig :=
  [gBoxLeakValSig, Decls.gMemSwapSig]

/-- Polymorphic client:
    `fn leak_and_swap<'0, T: 'static>(x: T, y: T) -> &'0 mut T`
    leaks `x` via `box_leak_val`, swaps `*r1` with local `y_loc` via `mem_swap`, and returns `r1`. -/
def leakAndSwapGenDecl : GFunDecl :=
  let rTy : GTy := .refMut 0 (.tvar 0)
  let rbTy : GTy := .refMut 1 (.tvar 0)
  let r2Ty : GTy := .refMut 2 (.tvar 0)
  { name := "leak_and_swap"
    tyParams := [{ id := 0, noBorrows := true }]
    regions := [0]
    params := [("x", .tvar 0), ("y", .tvar 0)]
    locals := [("r1", rTy), ("y_loc", .tvar 0), ("r1_rb", rbTy), ("r2", r2Ty), ("u", .unit)]
    retVar := "ret"
    retTy := rTy
    body :=
      .seq (.call (.var "r1" rTy) "box_leak_val" [.move (.var "x" (.tvar 0))])
        (.seq (.assign (.var "y_loc" (.tvar 0)) (.op (.move (.var "y" (.tvar 0)))))
          (.seq (.assign (.var "r1_rb" rbTy) (.mutBorrow (.deref (.var "r1" rTy))))
            (.seq (.assign (.var "r2" r2Ty) (.mutBorrow (.var "y_loc" (.tvar 0))))
              (.seq (.call (.var "u" .unit) "mem_swap"
                  [.move (.var "r1_rb" rbTy), .move (.var "r2" r2Ty)])
                (.seq (.assign (.var "ret" rTy) (.op (.move (.var "r1" rTy)))) .ret))))) }

private abbrev las_tps : List TyParamDecl := leakAndSwapGenDecl.tyParams
private abbrev las_rTy : GTy := .refMut 0 (.tvar 0)
private abbrev las_rbTy : GTy := .refMut 1 (.tvar 0)
private abbrev las_r2Ty : GTy := .refMut 2 (.tvar 0)
private def las_prog : GProg := [leakAndSwapGenDecl]

private def las_A_ext : LLBC.RegionVar → List GVal × List GAbsProj := fun _ => ([], [])
private def las_P_ext : LLBC.RegionVar → List GAbsProj := fun _ => []
private def las_M_ext : LLBC.RegionVar → List GAbsProj := fun _ => []

private theorem sizeEqBool_of_eqUpToRegions {τ₁ τ₂ : GTy} (h : τ₁.eqUpToRegions τ₂ = true) :
    sizeEqBool τ₁ τ₂ = true := by
  unfold sizeEqBool sizeEqBoolAux; simp [h]

private def las_stateRel_clearUnnamedEmpty {Ω : GState} (u : LLBCSharp.Unnamed) (v : GVal)
    (hlook : Ω.lookupIdent? (.unnamed u) = some v) (hplain : v.hasNoLoansOrBorrows las_tps = true) :
    StateRelGen las_tps Ω (Ω.eraseIdent (.unnamed u)) := by
  have hrel := StateRelGen.toAbs (tps := las_tps) (Ω_l := Ω) (u := u) (v := v) (As := [])
    hlook (.empty hplain) (by simp) (fun _ hmem => by cases hmem)
  simpa [GState.pushAbsList] using hrel

private def las_initExternList_cast {Ω : GState} {τs : List GTy}
    {A₀ A₁ : LLBC.RegionVar → List GVal × List GAbsProj}
    {P₀ P₁ M₀ M₁ : LLBC.RegionVar → List GAbsProj}
    (hA : A₀ = A₁) (hP : P₀ = P₁) (hM : M₀ = M₁)
    (hx : InitExternGenList las_tps Ω τs A₀ P₀ M₀) :
    InitExternGenList las_tps Ω τs A₁ P₁ M₁ :=
  hA ▸ hP ▸ hM ▸ hx

private def las_projOutputList_cast {Ω : GState} {τs : List GTy} {vs : List GVal}
    {A₀ A₁ : LLBC.RegionVar → List GVal × List GAbsProj}
    {P₀ P₁ M₀ M₁ : LLBC.RegionVar → List GAbsProj}
    (hA : A₀ = A₁) (hP : P₀ = P₁) (hM : M₀ = M₁)
    (hx : ProjOutputGenList las_tps Ω τs vs A₀ P₀ M₀) :
    ProjOutputGenList las_tps Ω τs vs A₁ P₁ M₁ :=
  hA ▸ hP ▸ hM ▸ hx

private theorem las_not_containsLoan_empty (ℓ : LLBC.Loan) :
    ¬ GAbsMap.containsLoan (fun _ => ([], [])) (fun _ => []) (fun _ => []) ℓ := by
  rintro ⟨_, h | h | h | h⟩ <;> simp at h

private theorem las_not_containsSym_empty (σ : LLBCSharp.SymId) :
    ¬ GAbsMap.containsSym (fun _ => ([], [])) (fun _ => []) (fun _ => []) σ := by
  rintro ⟨_, h | h | h | h⟩ <;> simp at h

def las_Ω₀ : GState :=
  { env :=
      [ (.var "x", .sym 0 (.tvar 0)), (.var "y", .sym 1 (.tvar 0)),
        (.var "r1", .bot las_rTy), (.var "y_loc", .bot (.tvar 0)),
        (.var "r1_rb", .bot las_rbTy), (.var "r2", .bot las_r2Ty),
        (.var "u", .bot .unit), (.var "ret", .bot las_rTy) ]
    abs :=
      [ { absId := 0, regions := [0], vals := [], projs := [],
          waitsOn := [], edgeOutIds := [], isImplicit := false, isPipe := false, noPureShr := false } ]
    nextLoan := 0, nextSym := 0, nextAbs := 0 }

private theorem las_Ω₀_eq :
    ((((GState.mk [] [] 0 0 0).bindVars
        ((leakAndSwapGenDecl.params.map Prod.fst).zip [.sym 0 (.tvar 0), .sym 1 (.tvar 0)])).bindBotVars
        leakAndSwapGenDecl.locals).setIdent (.var leakAndSwapGenDecl.retVar) (.bot las_rTy)).pushAbsList
      (buildGenAbsList leakAndSwapGenDecl [0] [] [] (fun _ => ([], [])) (fun _ => []) (fun _ => [])) =
    las_Ω₀ := by decide

private def las_init :
    InitSymGen leakAndSwapGenDecl [0] las_A_ext las_P_ext las_M_ext
      [.sym 0 (.tvar 0), .sym 1 (.tvar 0)] las_Ω₀ := by
  refine InitSymGen.mk (pipeIds := []) (mainImpIds := [])
    (A_out := fun _ => ([], [])) (P_out := fun _ => []) (M_out := fun _ => [])
    (A_in := buildGenAbsList leakAndSwapGenDecl [0] [] [] (fun _ => ([], [])) (fun _ => []) (fun _ => []))
    rfl (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ rfl las_Ω₀_eq.symm
  · refine las_initExternList_cast (by funext _; rfl) (by funext _; rfl) (by funext _; rfl)
      (InitExternGenList.cons (.symbolic rfl)
        (InitExternGenList.cons (.symbolic rfl) .nil
          (fun ℓ _ => las_not_containsLoan_empty ℓ) (fun σ _ => las_not_containsSym_empty σ))
        (fun ℓ _ => las_not_containsLoan_empty ℓ) (fun σ _ => las_not_containsSym_empty σ))
  · refine las_projOutputList_cast (by funext _; rfl) (by funext _; rfl) (by funext _; rfl)
      (ProjOutputGenList.cons (.symbolic rfl rfl)
        (ProjOutputGenList.cons (.symbolic rfl rfl) .nil
          ⟨(fun ℓ h => by rcases h with h | h; simp [GVal.containsLoan] at h; exact absurd h (las_not_containsLoan_empty ℓ)),
           (fun σ _ => ⟨rfl, las_not_containsSym_empty σ⟩)⟩)
        ⟨(fun ℓ h => by rcases h with h | h; simp [GVal.containsLoan] at h; exact absurd h (las_not_containsLoan_empty ℓ)),
         (fun σ h => by
           rcases h with h | h
           · simp only [GVal.containsSym, beq_iff_eq] at h; subst h
             exact ⟨rfl, las_not_containsSym_empty 0⟩
           · exact absurd h (las_not_containsSym_empty σ))⟩)
  · intro ℓ hc; exact absurd hc (las_not_containsLoan_empty ℓ)
  · intro σ hc; exact absurd hc (las_not_containsSym_empty σ)

/-! ## Section 2: Symbolic Steps 1–4 (`box_leak_val`, `y_loc`, Reborrow `*r1`, Borrow `y_loc`) -/

private theorem las_validTyInst_boxLeak (sigRegs : List LLBC.RegionVar)
    (regMap : LLBC.RegionVar → LLBC.RegionVar) :
    ValidTyInstGen las_tps sigRegs gBoxLeakValSig.tyParams (fun _ => .tvar 0) regMap := by
  intro tp htp
  simp only [gBoxLeakValSig, List.mem_singleton] at htp
  subst htp
  refine ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl, Nat.zero_le 1, (fun h => by cases h),
    (fun h => by cases h), (fun h => by cases h), (fun h => by cases h), fun _ => rfl,
    (fun ρ h => by simp [las_tps, leakAndSwapGenDecl, GTy.allRegionsGen, mapRegionsGTy] at h),
    (fun _ _ _ ρ h => by simp [las_tps, leakAndSwapGenDecl, GTy.allRegionsGen, mapRegionsGTy] at h)⟩

private theorem las_validTyInst_memSwap (sigRegs : List LLBC.RegionVar)
    (regMap : LLBC.RegionVar → LLBC.RegionVar) :
    ValidTyInstGen las_tps sigRegs Decls.gMemSwapSig.tyParams (fun _ => .tvar 0) regMap := by
  intro tp htp
  simp only [Decls.gMemSwapSig, List.mem_singleton] at htp
  subst htp
  refine ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl, Nat.zero_le 1, (fun h => by cases h),
    (fun h => by cases h), (fun h => by cases h), (fun h => by cases h), fun _ => rfl,
    (fun ρ h => by simp [las_tps, leakAndSwapGenDecl, GTy.allRegionsGen, mapRegionsGTy] at h),
    (fun _ _ _ ρ h => by simp [las_tps, leakAndSwapGenDecl, GTy.allRegionsGen, mapRegionsGTy] at h)⟩

private def las_Ω₁_n : GState :=
  (las_Ω₀.updateHole? (.inVar (.var "x") .hole) (.bot (.tvar 0))).getD las_Ω₀
private def las_abs₁ : GRegionAbs :=
  { absId := 1, regions := [0], vals := [.loanMut 0 (.tvar 0)],
    projs := [], waitsOn := [], edgeOutIds := [], isImplicit := false, isPipe := false, noPureShr := false }
private def las_Ω₁_abs : GState := las_Ω₁_n.pushAbsList [las_abs₁]
private def las_Ω₁_u : GState :=
  (las_Ω₁_abs.updateHole? (.inVar (.var "r1") .hole) (.borrowMut 0 (.sym 2 (.tvar 0)))).getD las_Ω₁_abs
private def las_Ω₁ : GState := las_Ω₁_u.setIdent (.unnamed 0) (.bot las_rTy)

private def las_step1 : SymEvalStmtGen las_tps las_prog gBoxLeakExternSigs
    las_Ω₀ (.call (.var "r1" las_rTy) "box_leak_val" [.move (.var "x" (.tvar 0))]) [(.unit, las_Ω₁)] := by
  have hx : EvalOpGen las_tps las_Ω₀ (.move (.var "x" (.tvar 0))) (.sym 0 (.tvar 0)) las_Ω₁_n :=
    EvalOpGen.move rfl (ResolvePlaceGen.base rfl) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide))
  have hwt : WellTypedArgsGen las_tps las_Ω₁_n [0] [.sym 0 (.tvar 0)] [.tvar 0] :=
    WellTypedArgsGen.cons (.symbolic rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl) .nil
  have hin : ∀ ρ ∈ [0], Nonempty (ProjInputsGen las_tps ρ [.sym 0 (.tvar 0)] [.tvar 0] [] [] []) := by
    intro ρ hρ; simp at hρ; subst hρ
    exact ⟨ProjInputsGen.cons (.ignore (by decide)) .nil⟩
  let A_out₁ : LLBC.RegionVar → List GVal × List GAbsProj :=
    fun r => (if r == 0 then [.loanMut 0 (.tvar 0)] else [], [])
  have hout : ProjOutputGen las_tps las_Ω₁_n (.refMut 0 (.tvar 0)) (.borrowMut 0 (.sym 2 (.tvar 0)))
      A_out₁ (fun _ => []) (fun _ => []) :=
    ProjOutputGen.mutPlain (ρ := 0) (τ := .tvar 0) (σ := 2) (ℓ := 0) rfl
      (by unfold GState.FreshSym; decide) (by unfold GState.FreshLoan; decide)
  have hinst : GInstSig las_tps gBoxLeakValSig (fun _ => .tvar 0) id las_Ω₁_n
      [.sym 0 (.tvar 0)] (.borrowMut 0 (.sym 2 (.tvar 0))) [las_abs₁] las_Ω₁_abs := by
    refine GInstSig.mk (absIds := [1]) (pipeIds := []) (mainImpIds := [])
      rfl rfl (by decide) rfl rfl rfl (by decide) ?_ hwt hin hout ?_ ?_
      (sizeEqBool_of_eqUpToRegions (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) rfl
    · intro id hm; simp at hm; subst hm; rfl
    · intro v hv _ hc; simp at hv; subst hv; cases hc
    · intro v hv _ _; simp at hv; subst hv; rfl
  have hupd : UpdatePlaceGen las_Ω₁_abs (.var "r1" las_rTy) (.borrowMut 0 (.sym 2 (.tvar 0)))
      (.bot las_rTy) las_Ω₁_u :=
    UpdatePlaceGen.mk rfl (ResolvePlaceGen.base (by unfold GState.inDom; decide)) rfl rfl rfl
      (sizeEqBool_of_eqUpToRegions (by decide)) (sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl
  exact SymEvalStmtGen.callSymbolic (sig := gBoxLeakValSig) (tyInst := fun _ => .tvar 0) (regMap := id) (u := 0)
    rfl (Or.inl (by decide)) rfl (by decide)
    (fun tp htp hnb => by simp [las_tps, leakAndSwapGenDecl] at htp; subst htp; cases hnb)
    (las_validTyInst_boxLeak [0] id) (fun _ h => by simp [gBoxLeakValSig] at h; exact h)
    (EvalArgsGen.cons hx (.nil _)) hinst hupd rfl

private def las_Ω₂_n : GState :=
  (las_Ω₁.updateHole? (.inVar (.var "y") .hole) (.bot (.tvar 0))).getD las_Ω₁
private def las_Ω₂_u : GState :=
  (las_Ω₂_n.updateHole? (.inVar (.var "y_loc") .hole) (.sym 1 (.tvar 0))).getD las_Ω₂_n
private def las_Ω₂ : GState := las_Ω₂_u.setIdent (.unnamed 1) (.bot (.tvar 0))

private def las_step2 : SymEvalStmtGen las_tps las_prog gBoxLeakExternSigs
    las_Ω₁ (.assign (.var "y_loc" (.tvar 0)) (.op (.move (.var "y" (.tvar 0))))) [(.unit, las_Ω₂)] := by
  have hy : EvalOpGen las_tps las_Ω₁ (.move (.var "y" (.tvar 0))) (.sym 1 (.tvar 0)) las_Ω₂_n :=
    EvalOpGen.move rfl (ResolvePlaceGen.base rfl) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide))
  have hupd : UpdatePlaceGen las_Ω₂_n (.var "y_loc" (.tvar 0)) (.sym 1 (.tvar 0)) (.bot (.tvar 0)) las_Ω₂_u :=
    UpdatePlaceGen.mk rfl (ResolvePlaceGen.base rfl) rfl rfl rfl
      (sizeEqBool_of_eqUpToRegions (by decide)) (sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl
  exact SymEvalStmtGen.assign (.op hy) hupd rfl

private def las_Ω₃_n : GState :=
  (las_Ω₂.updateHole? (.inVar (.var "r1") (.borrowMut 0 .hole)) (.loanMut 1 (.tvar 0))).getD las_Ω₂
private def las_Ω₃_u : GState :=
  (las_Ω₃_n.updateHole? (.inVar (.var "r1_rb") .hole) (.borrowMut 1 (.sym 2 (.tvar 0)))).getD las_Ω₃_n
private def las_Ω₃ : GState := las_Ω₃_u.setIdent (.unnamed 2) (.bot las_rbTy)

private def las_step3 : SymEvalStmtGen las_tps las_prog gBoxLeakExternSigs
    las_Ω₂ (.assign (.var "r1_rb" las_rbTy) (.mutBorrow (.deref (.var "r1" las_rTy)))) [(.unit, las_Ω₃)] := by
  have hres : ResolvePlaceGen las_Ω₂ .mut (.deref (.var "r1" las_rTy)) (.inVar (.var "r1") (.borrowMut 0 .hole)) :=
    ResolvePlaceGen.derefMutBorrow (Or.inr rfl) (.sub (.base (by unfold GState.inDom; decide))) rfl
  have hrv : EvalRvalGen las_tps las_Ω₂ (.mutBorrow (.deref (.var "r1" las_rTy)))
      (.borrowMut 1 (.sym 2 (.tvar 0))) las_Ω₃_n :=
    EvalRvalGen.mutBorrow (τ := .tvar 0) rfl hres rfl rfl (by unfold GState.FreshLoan; decide) rfl
      (sizeEqBool_of_eqUpToRegions (by decide)) (by decide)
  have hupd : UpdatePlaceGen las_Ω₃_n (.var "r1_rb" las_rbTy) (.borrowMut 1 (.sym 2 (.tvar 0)))
      (.bot las_rbTy) las_Ω₃_u :=
    UpdatePlaceGen.mk rfl (ResolvePlaceGen.base rfl) rfl rfl rfl
      (sizeEqBool_of_eqUpToRegions (by decide)) (sizeEqBool_of_eqUpToRegions (by decide)) (by decide) (by decide)
  exact SymEvalStmtGen.assign hrv hupd rfl

private def las_Ω₄_n : GState :=
  (las_Ω₃.updateHole? (.inVar (.var "y_loc") .hole) (.loanMut 2 (.tvar 0))).getD las_Ω₃
private def las_Ω₄_u : GState :=
  (las_Ω₄_n.updateHole? (.inVar (.var "r2") .hole) (.borrowMut 2 (.sym 1 (.tvar 0)))).getD las_Ω₄_n
private def las_Ω₄ : GState := las_Ω₄_u.setIdent (.unnamed 3) (.bot las_r2Ty)

private def las_step4 : SymEvalStmtGen las_tps las_prog gBoxLeakExternSigs
    las_Ω₃ (.assign (.var "r2" las_r2Ty) (.mutBorrow (.var "y_loc" (.tvar 0)))) [(.unit, las_Ω₄)] := by
  have hrv : EvalRvalGen las_tps las_Ω₃ (.mutBorrow (.var "y_loc" (.tvar 0)))
      (.borrowMut 2 (.sym 1 (.tvar 0))) las_Ω₄_n :=
    EvalRvalGen.mutBorrow (τ := .tvar 0) rfl (ResolvePlaceGen.base rfl) rfl rfl
      (by unfold GState.FreshLoan; decide) rfl
      (sizeEqBool_of_eqUpToRegions (by decide)) (by decide)
  have hupd : UpdatePlaceGen las_Ω₄_n (.var "r2" las_r2Ty) (.borrowMut 2 (.sym 1 (.tvar 0)))
      (.bot las_r2Ty) las_Ω₄_u :=
    UpdatePlaceGen.mk rfl (ResolvePlaceGen.base rfl) rfl rfl rfl
      (sizeEqBool_of_eqUpToRegions (by decide)) (sizeEqBool_of_eqUpToRegions (by decide)) (by decide) (by decide)
  exact SymEvalStmtGen.assign hrv hupd rfl

/-! ## Section 3: `mem_swap`, Local Abstraction Ending (`ReorgGen`), Exit, & `las_eval` -/

private def las_Ω₅_n1 : GState :=
  (las_Ω₄.updateHole? (.inVar (.var "r1_rb") .hole) (.bot las_rbTy)).getD las_Ω₄
private def las_Ω₅_n2 : GState :=
  (las_Ω₅_n1.updateHole? (.inVar (.var "r2") .hole) (.bot las_r2Ty)).getD las_Ω₅_n1
private def las_abs₂ : GRegionAbs :=
  { absId := 2, regions := [0], vals := [.borrowMut 1 (.ignored (.tvar 0))],
    projs := [], waitsOn := [], edgeOutIds := [], isImplicit := false, isPipe := false, noPureShr := false }
private def las_abs₃ : GRegionAbs :=
  { absId := 3, regions := [1], vals := [.borrowMut 2 (.ignored (.tvar 0))],
    projs := [], waitsOn := [], edgeOutIds := [], isImplicit := false, isPipe := false, noPureShr := false }
private def las_Ω₅_abs : GState := las_Ω₅_n2.pushAbsList [las_abs₂, las_abs₃]
private def las_Ω₅_u : GState :=
  (las_Ω₅_abs.updateHole? (.inVar (.var "u") .hole) (.sym 3 .unit)).getD las_Ω₅_abs
private def las_Ω₅ : GState := las_Ω₅_u.setIdent (.unnamed 4) (.bot .unit)

private def las_step5 : SymEvalStmtGen las_tps las_prog gBoxLeakExternSigs
    las_Ω₄ (.call (.var "u" .unit) "mem_swap" [.move (.var "r1_rb" las_rbTy), .move (.var "r2" las_r2Ty)])
    [(.unit, las_Ω₅)] := by
  have hr1 : EvalOpGen las_tps las_Ω₄ (.move (.var "r1_rb" las_rbTy)) (.borrowMut 1 (.sym 2 (.tvar 0))) las_Ω₅_n1 :=
    EvalOpGen.move rfl (ResolvePlaceGen.base (by unfold GState.inDom; decide)) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide))
  have hr2 : EvalOpGen las_tps las_Ω₅_n1 (.move (.var "r2" las_r2Ty)) (.borrowMut 2 (.sym 1 (.tvar 0))) las_Ω₅_n2 :=
    EvalOpGen.move rfl (ResolvePlaceGen.base (by unfold GState.inDom; decide)) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide))
  have hwt : WellTypedArgsGen las_tps las_Ω₅_n2 [0, 1]
      [.borrowMut 1 (.sym 2 (.tvar 0)), .borrowMut 2 (.sym 1 (.tvar 0))]
      [.refMut 0 (.tvar 0), .refMut 1 (.tvar 0)] :=
    WellTypedArgsGen.cons (.mutPlain (by decide) rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl)
      (WellTypedArgsGen.cons (.mutPlain (by decide) rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl) .nil)
  let A_in_v : LLBC.RegionVar → List GVal := fun ρ =>
    if ρ == 0 then [.borrowMut 1 (.ignored (.tvar 0))]
    else if ρ == 1 then [.borrowMut 2 (.ignored (.tvar 0))] else []
  have hin : ∀ ρ ∈ [0, 1], Nonempty (ProjInputsGen las_tps ρ
      [.borrowMut 1 (.sym 2 (.tvar 0)), .borrowMut 2 (.sym 1 (.tvar 0))]
      [.refMut 0 (.tvar 0), .refMut 1 (.tvar 0)]
      (A_in_v ρ) [] []) := by
    intro ρ hρ
    rcases List.mem_cons.mp hρ with rfl | hρ
    · exact ⟨ProjInputsGen.cons (ProjInputGen.mutPlain rfl rfl) (ProjInputsGen.cons (ProjInputGen.ignore (by decide)) .nil)⟩
    · simp at hρ; subst hρ
      exact ⟨ProjInputsGen.cons (ProjInputGen.ignore (by decide)) (ProjInputsGen.cons (ProjInputGen.mutPlain rfl rfl) .nil)⟩
  have hout : ProjOutputGen las_tps las_Ω₅_n2 .unit (.sym 3 .unit)
      (fun _ => ([], [])) (fun _ => []) (fun _ => []) :=
    ProjOutputGen.symbolic rfl (by unfold GState.FreshSym; decide)
  have hinst : GInstSig las_tps Decls.gMemSwapSig (fun _ => .tvar 0) id
      las_Ω₅_n2 [.borrowMut 1 (.sym 2 (.tvar 0)), .borrowMut 2 (.sym 1 (.tvar 0))] (.sym 3 .unit)
      [las_abs₂, las_abs₃] las_Ω₅_abs := by
    refine GInstSig.mk (absIds := [2, 3]) (pipeIds := []) (mainImpIds := [])
      rfl rfl (by decide) rfl rfl rfl (by decide) ?_ hwt hin hout ?_ ?_
      (sizeEqBool_of_eqUpToRegions (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) rfl
    · intro id hm; rcases List.mem_cons.mp hm with rfl | hm; rfl; simp at hm; subst hm; rfl
    · intro v hv _ hc; rcases List.mem_cons.mp hv with rfl | hv; cases hc; simp at hv; subst hv; cases hc
    · intro v hv _ hc
      rcases List.mem_cons.mp hv with rfl | hv
      · rcases hc with hc | hc; simp [GVal.containsLoan] at hc; exact absurd hc (las_not_containsLoan_empty _)
      · simp at hv; subst hv
        rcases hc with hc | hc; simp [GVal.containsLoan] at hc; exact absurd hc (las_not_containsLoan_empty _)
  have hupd : UpdatePlaceGen las_Ω₅_abs (.var "u" .unit) (.sym 3 .unit) (.bot .unit) las_Ω₅_u :=
    UpdatePlaceGen.mk rfl (ResolvePlaceGen.base (by unfold GState.inDom; decide)) rfl rfl rfl
      (sizeEqBool_of_eqUpToRegions (by decide)) (sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl
  exact SymEvalStmtGen.callSymbolic (sig := Decls.gMemSwapSig) (tyInst := fun _ => .tvar 0)
    (regMap := id) (u := 4)
    rfl (Or.inl (by decide))
    rfl (by decide) (fun tp htp hnb => by simp [las_tps, leakAndSwapGenDecl] at htp; subst htp; cases hnb)
    (las_validTyInst_memSwap [0, 1] id) (fun _ h => by cases h)
    (EvalArgsGen.cons hr1 (EvalArgsGen.cons hr2 (.nil _))) hinst hupd rfl

private def las_Ω₅_a : GState :=
  (las_Ω₅.removeAbs 2).setIdent (.unnamed 5) (.borrowMut 1 (.sym 4 (.tvar 0)))
private def las_Ω₅_b : GState :=
  (las_Ω₅_a.removeAbs 3).setIdent (.unnamed 6) (.borrowMut 2 (.sym 5 (.tvar 0)))
private def las_Ω₅_c1 : GState :=
  (las_Ω₅_b.updateHole? (.inVar (.unnamed 5) .hole) (.bot (.refMut 0 (.tvar 0)))).getD las_Ω₅_b
private def las_Ω₅_c : GState :=
  (las_Ω₅_c1.updateHole? (.inVar (.var "r1") (.borrowMut 0 .hole)) (.sym 4 (.tvar 0))).getD las_Ω₅_c1
private def las_Ω₅_d1 : GState :=
  (las_Ω₅_c.updateHole? (.inVar (.unnamed 6) .hole) (.bot (.refMut 0 (.tvar 0)))).getD las_Ω₅_c
private def las_Ω₅_d : GState :=
  (las_Ω₅_d1.updateHole? (.inVar (.var "y_loc") .hole) (.sym 5 (.tvar 0))).getD las_Ω₅_d1

def las_reorg : ReorgGen las_tps las_Ω₅ las_Ω₅_d := by
  have h1 : ReorgGen las_tps las_Ω₅ las_Ω₅_a := by
    refine ReorgGen.endAbstraction (Ω := las_Ω₅) (A := las_abs₂)
      (rels := [(5, .borrowMut 1 (.sym 4 (.tvar 0)))])
      rfl rfl rfl (by intro C hC; revert C hC; decide) (by intro C hC _; revert C hC; decide)
      ?_ rfl (by unfold GState.UniqueAbsAt; decide)
    exact ReleaseAbsValsGen.mutBorrow (u := 5) (σ := 4) (τ := .tvar 0)
      rfl (by unfold GState.FreshSym; decide) rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl rfl (.nil _)
  have h2 : ReorgGen las_tps las_Ω₅_a las_Ω₅_b := by
    refine ReorgGen.endAbstraction (Ω := las_Ω₅_a) (A := las_abs₃)
      (rels := [(6, .borrowMut 2 (.sym 5 (.tvar 0)))])
      rfl rfl rfl (by intro C hC; revert C hC; decide) (by intro C hC _; revert C hC; decide)
      ?_ rfl (by unfold GState.UniqueAbsAt; decide)
    exact ReleaseAbsValsGen.mutBorrow (u := 6) (σ := 5) (τ := .tvar 0)
      rfl (by unfold GState.FreshSym; decide) rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl rfl (.nil _)
  have h3 : ReorgGen las_tps las_Ω₅_b las_Ω₅_c :=
    ReorgGen.endMutBorrow (h_loan := .inVar (.var "r1") (.borrowMut 0 .hole))
      (h_borrow := .inVar (.unnamed 5) .hole)
      rfl rfl rfl rfl rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) (by decide)
      (fun h => by cases h) (fun h => by cases h) trivial (by intro B hB p hp; revert B hB p hp; decide)
  have h4 : ReorgGen las_tps las_Ω₅_c las_Ω₅_d :=
    ReorgGen.endMutBorrow (h_loan := .inVar (.var "y_loc") .hole)
      (h_borrow := .inVar (.unnamed 6) .hole)
      rfl rfl rfl rfl rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) (by decide)
      (fun h => by cases h) (fun h => by cases h) trivial (by intro B hB p hp; revert B hB p hp; decide)
  exact .trans h1 (.trans h2 (.trans h3 h4))

private def las_Ω₆_n : GState :=
  (las_Ω₅_d.updateHole? (.inVar (.var "r1") .hole) (.bot las_rTy)).getD las_Ω₅_d
private def las_Ω₆_u : GState :=
  (las_Ω₆_n.updateHole? (.inVar (.var "ret") .hole) (.borrowMut 0 (.sym 4 (.tvar 0)))).getD las_Ω₆_n
def las_Ω_exit : GState := las_Ω₆_u.setIdent (.unnamed 7) (.bot las_rTy)

private def las_step6 : SymEvalStmtGen las_tps las_prog gBoxLeakExternSigs
    las_Ω₅_d (.seq (.assign (.var "ret" las_rTy) (.op (.move (.var "r1" las_rTy)))) .ret)
    [(.ret, las_Ω_exit)] := by
  have hev : SymEvalStmtGen las_tps las_prog gBoxLeakExternSigs
      las_Ω₅_d (.assign (.var "ret" las_rTy) (.op (.move (.var "r1" las_rTy)))) [(.unit, las_Ω_exit)] := by
    refine SymEvalStmtGen.assign (u := 7) (.op (EvalOpGen.move rfl
      (ResolvePlaceGen.base (by unfold GState.inDom; decide)) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)))) ?_ rfl
    exact UpdatePlaceGen.mk rfl (ResolvePlaceGen.base (by unfold GState.inDom; decide)) rfl rfl rfl
      (sizeEqBool_of_eqUpToRegions (by decide)) (sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl
  exact SymEvalStmtGen.seq hev (SymEvalContGen.consUnit (SymEvalStmtGen.ret las_Ω_exit) (.nil .ret))

private def las_eval : SymEvalStmtGen las_tps las_prog gBoxLeakExternSigs
    las_Ω₀ leakAndSwapGenDecl.body [(.ret, las_Ω_exit)] := by
  have h56 : SymEvalStmtGen las_tps las_prog gBoxLeakExternSigs las_Ω₄
      (.seq (.call (.var "u" .unit) "mem_swap" [.move (.var "r1_rb" las_rbTy), .move (.var "r2" las_r2Ty)])
        (.seq (.assign (.var "ret" las_rTy) (.op (.move (.var "r1" las_rTy)))) .ret))
      [(.ret, las_Ω_exit)] :=
    SymEvalStmtGen.seq
      (SymEvalStmtGen.postReorg las_step5
        (fun p hp => by simp at hp; subst hp; exact ⟨(.unit, las_Ω₅_d), List.mem_singleton.mpr rfl, rfl, ⟨las_reorg⟩⟩)
        (fun q hq => by simp at hq; subst hq; exact ⟨(.unit, las_Ω₅), List.mem_singleton.mpr rfl, rfl, ⟨las_reorg⟩⟩))
      (SymEvalContGen.consUnit las_step6 (.nil _))
  have h4 := SymEvalStmtGen.seq las_step4 (SymEvalContGen.consUnit h56 (.nil _))
  have h3 := SymEvalStmtGen.seq las_step3 (SymEvalContGen.consUnit h4 (.nil _))
  have h2 := SymEvalStmtGen.seq las_step2 (SymEvalContGen.consUnit h3 (.nil _))
  exact SymEvalStmtGen.seq las_step1 (SymEvalContGen.consUnit h2 (.nil _))

/-! ## Section 4: `FinalSymGen`, Hints, & `leakAndSwapGenDeriv` -/

private theorem las_mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] {k : α} {v : β} :
    ∀ {l : List (α × β)}, l.lookup k = some v → (k, v) ∈ l
  | [], h => by simp [List.lookup] at h
  | (k', v') :: rest, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hb; simp only [Option.some.injEq] at h; subst h
      have := beq_iff_eq.mp hb; subst this; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (las_mem_of_lookup h)

private theorem las_len_ge2_of_mem_ne {α : Type} {a b : α} {l : List α}
    (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : 2 ≤ l.length := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with h | hb'
      · exact absurd h.symm hne
      · have := List.length_pos_of_mem hb'; simp; omega
    · rcases List.mem_cons.mp hb with rfl | hb'
      · have := List.length_pos_of_mem ha'; simp; omega
      · have := ih ha' hb'; simp; omega

private theorem las_validSubstLoan_mut {Ω : GState} {ℓ : LLBC.Loan}
    (hl : Ω.containsLoanMut ℓ = true)
    (h1 : Ω.env.all (fun p => decide (p.2.countBorrowMut ℓ ≤ 1)) = true)
    (h2 : (Ω.env.filter (fun p => p.2.containsBorrowMut ℓ)).length ≤ 1)
    (h3 : Ω.absCountBorrowMut ℓ = 0)
    (hls : Ω.containsLoanShr ℓ = false) (hbs : Ω.containsBorrowShrRes ℓ = false) :
    Ω.ValidSubstLoan ℓ := by
  left
  refine ⟨hl, ⟨?_, ?_, by omega, ?_⟩, hls, hbs⟩
  · intro id v hlook; rw [List.all_eq_true] at h1
    simpa [decide_eq_true_eq] using h1 (id, v) (las_mem_of_lookup hlook)
  · intro id₁ id₂ v₁ v₂ hne hl₁ hl₂ hb₁
    cases hb₂ : v₂.containsBorrowMut ℓ with
    | false => rfl
    | true =>
      have hm₁ : (id₁, v₁) ∈ Ω.env.filter (fun p => p.2.containsBorrowMut ℓ) :=
        List.mem_filter.mpr ⟨las_mem_of_lookup hl₁, hb₁⟩
      have hm₂ : (id₂, v₂) ∈ Ω.env.filter (fun p => p.2.containsBorrowMut ℓ) :=
        List.mem_filter.mpr ⟨las_mem_of_lookup hl₂, hb₂⟩
      have := las_len_ge2_of_mem_ne hm₁ hm₂ (fun h => hne (congrArg Prod.fst h)); omega
  · rintro ⟨_, hlt⟩; omega

private def las_A_out_f : LLBC.RegionVar → List GVal × List GAbsProj :=
  fun r => (if r == 0 then [.loanMut 3 (.tvar 0)] else [], [])

private def las_A_sig : List GRegionAbs :=
  buildGenAbsList leakAndSwapGenDecl [0] [] []
    (fun r => ((las_A_out_f r).1 ++ (las_A_ext r).1, (las_A_out_f r).2 ++ (las_A_ext r).2))
    (fun r => las_P_ext r) (fun r => las_M_ext r)

def lasFinalState : GState :=
  ((((GState.mk [] [] 0 0 0).bindBotVars leakAndSwapGenDecl.params).bindBotVars
    leakAndSwapGenDecl.locals).setIdent (.var leakAndSwapGenDecl.retVar)
    (.borrowMut 3 (.sym 6 (.tvar 0)))).pushAbsList las_A_sig

private def las_Ω_clean_vars : GState :=
  { env :=
      [ (.var "x", .bot (.tvar 0)), (.var "y", .bot (.tvar 0)),
        (.var "r1", .bot las_rTy), (.var "y_loc", .bot (.tvar 0)),
        (.var "r1_rb", .bot las_rbTy), (.var "r2", .bot las_r2Ty),
        (.var "u", .bot .unit), (.var "ret", .borrowMut 0 (.sym 4 (.tvar 0))) ]
    abs := las_Ω_exit.abs
    nextLoan := 0, nextSym := 0, nextAbs := 0 }

private def las_abs₀ : GRegionAbs :=
  { absId := 0, regions := [0], vals := [], projs := [],
    waitsOn := [], edgeOutIds := [], isImplicit := false, isPipe := false, noPureShr := false }
private def las_abs_m : GRegionAbs :=
  { absId := 0, regions := [0], vals := [.loanMut 0 (.tvar 0)], projs := [],
    waitsOn := [], edgeOutIds := [], isImplicit := false, isPipe := false, noPureShr := false }
private def las_Ω_merged : GState :=
  ((las_Ω_clean_vars.removeAbs 0).removeAbs 1).pushAbs las_abs_m
private def las_Ω_loan3 : GState := las_Ω_merged.substLoan 3 0

private theorem las_Ω_final_eq :
    (las_Ω_loan3.updateHole? (.inVar (.var "ret") (.borrowMut 3 .hole)) (.sym 6 (.tvar 0))).getD las_Ω_loan3 =
    lasFinalState := by decide

private def las_Ω_u7_raw : GState :=
  (((((((las_Ω_exit.eraseIdent (.unnamed 0)).eraseIdent (.unnamed 1)).eraseIdent (.unnamed 2)).eraseIdent (.unnamed 3)).eraseIdent (.unnamed 4)).eraseIdent (.unnamed 5)).eraseIdent (.unnamed 6)).eraseIdent (.unnamed 7)

private def las_Ω_u7 : GState :=
  { env :=
      [ (.var "x", .bot (.tvar 0)), (.var "y", .bot (.tvar 0)),
        (.var "r1", .bot las_rTy), (.var "y_loc", .sym 5 (.tvar 0)),
        (.var "r1_rb", .bot las_rbTy), (.var "r2", .bot las_r2Ty),
        (.var "u", .sym 3 .unit), (.var "ret", .borrowMut 0 (.sym 4 (.tvar 0))) ]
    abs := las_Ω_exit.abs
    nextLoan := 0, nextSym := 0, nextAbs := 0 }

private theorem las_Ω_u7_eq : las_Ω_u7_raw = las_Ω_u7 := by decide

private def las_Ω_cy_raw : GState :=
  let Ω₁ := (las_Ω_u7.updateHole? (.inVar (.var "y_loc") .hole) (.bot (.tvar 0))).getD las_Ω_u7
  (Ω₁.setIdent (.unnamed 8) (.sym 5 (.tvar 0))).eraseIdent (.unnamed 8)

private def las_Ω_cy : GState :=
  { env :=
      [ (.var "x", .bot (.tvar 0)), (.var "y", .bot (.tvar 0)),
        (.var "r1", .bot las_rTy), (.var "y_loc", .bot (.tvar 0)),
        (.var "r1_rb", .bot las_rbTy), (.var "r2", .bot las_r2Ty),
        (.var "u", .sym 3 .unit), (.var "ret", .borrowMut 0 (.sym 4 (.tvar 0))) ]
    abs := las_Ω_exit.abs
    nextLoan := 0, nextSym := 0, nextAbs := 0 }

private theorem las_Ω_cy_eq : las_Ω_cy_raw = las_Ω_cy := by decide

private def las_Ω_clean_vars_step_raw : GState :=
  let Ω₁ := (las_Ω_cy.updateHole? (.inVar (.var "u") .hole) (.bot .unit)).getD las_Ω_cy
  (Ω₁.setIdent (.unnamed 8) (.sym 3 .unit)).eraseIdent (.unnamed 8)

private theorem las_Ω_clean_vars_step_eq : las_Ω_clean_vars_step_raw = las_Ω_clean_vars := by decide

private def las_rel_vars1 : StateRelGen las_tps las_Ω_exit las_Ω_u7 := by
  have hu0 := las_stateRel_clearUnnamedEmpty (Ω := las_Ω_exit) 0 (.bot las_rTy) rfl rfl
  have hu1 := las_stateRel_clearUnnamedEmpty (Ω := las_Ω_exit.eraseIdent (.unnamed 0)) 1 (.bot (.tvar 0)) rfl rfl
  have hu2 := las_stateRel_clearUnnamedEmpty (Ω := (las_Ω_exit.eraseIdent (.unnamed 0)).eraseIdent (.unnamed 1))
    2 (.bot las_rbTy) rfl rfl
  have hu3 := las_stateRel_clearUnnamedEmpty
    (Ω := ((las_Ω_exit.eraseIdent (.unnamed 0)).eraseIdent (.unnamed 1)).eraseIdent (.unnamed 2))
    3 (.bot las_r2Ty) rfl rfl
  let Ωu3 := (((las_Ω_exit.eraseIdent (.unnamed 0)).eraseIdent (.unnamed 1)).eraseIdent (.unnamed 2)).eraseIdent (.unnamed 3)
  have hu4 := las_stateRel_clearUnnamedEmpty (Ω := Ωu3) 4 (.bot .unit) rfl rfl
  have hu5 := las_stateRel_clearUnnamedEmpty (Ω := Ωu3.eraseIdent (.unnamed 4)) 5 (.bot (.refMut 0 (.tvar 0))) rfl rfl
  have hu6 := las_stateRel_clearUnnamedEmpty (Ω := (Ωu3.eraseIdent (.unnamed 4)).eraseIdent (.unnamed 5))
    6 (.bot (.refMut 0 (.tvar 0))) rfl rfl
  have hu7 := las_stateRel_clearUnnamedEmpty
    (Ω := ((Ωu3.eraseIdent (.unnamed 4)).eraseIdent (.unnamed 5)).eraseIdent (.unnamed 6))
    7 (.bot las_rTy) rfl rfl
  exact las_Ω_u7_eq ▸ .trans hu0 (.trans hu1 (.trans hu2 (.trans hu3 (.trans hu4 (.trans hu5 (.trans hu6 hu7))))))

private def las_rel_vars2 : StateRelGen las_tps las_Ω_u7 las_Ω_clean_vars := by
  have hcy : StateRelGen las_tps las_Ω_u7 las_Ω_cy := las_Ω_cy_eq ▸ .trans
    (StateRelGen.moveValue (h := .inVar (.var "y_loc") .hole) (u := 8) (τ := .tvar 0)
      rfl rfl rfl rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl)
    (las_stateRel_clearUnnamedEmpty 8 (.sym 5 (.tvar 0)) rfl rfl)
  have hcu : StateRelGen las_tps las_Ω_cy las_Ω_clean_vars := las_Ω_clean_vars_step_eq ▸ .trans
    (StateRelGen.moveValue (h := .inVar (.var "u") .hole) (u := 8) (τ := .unit)
      rfl rfl rfl rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl)
    (las_stateRel_clearUnnamedEmpty 8 (.sym 3 .unit) rfl rfl)
  exact .trans hcy hcu

def las_rel_final : StateRelGen las_tps las_Ω_exit lasFinalState := by
  have hclean : StateRelGen las_tps las_Ω_exit las_Ω_clean_vars :=
    .trans las_rel_vars1 las_rel_vars2
  have hm : StateRelGen las_tps las_Ω_clean_vars las_Ω_merged := by
    refine StateRelGen.mergeAbs (A₀ := las_abs₀) (A₁ := las_abs₁) (A := las_abs_m)
      rfl rfl (by decide) ?_ (by unfold GState.UniqueAbsAt; decide) (by unfold GState.UniqueAbsAt; decide)
      (by unfold GState.FreshAbsId GState.hasAbsId; decide) ?_ ?_ ?_ ?_ ?_ (by decide) rfl rfl
      (by intro C hC _ _; revert C hC; decide) ?_ ?_ (fun _ h => by cases h) (fun _ h => by cases h) rfl rfl
    · exact MergeAbsGen.union las_abs₀ las_abs₁ 0 ⟨(fun h => by cases h), (fun h => by cases h)⟩ ⟨rfl, rfl⟩
    · intro ℓ hc; cases hc
    · intro ℓ hc; cases hc
    · intro ℓ hc _; cases hc
    · intro _ _ _ _ _ h _; cases h
    · intro p hp; cases hp
    · intro _ _ _ _ h; rcases h with h | h; cases h; cases h with | tail _ ht => cases ht
    · intro _ _ _ ⟨C, hC, hp⟩ _
      have hp_nil : ∀ C ∈ las_Ω_clean_vars.abs, C.projs = [] := by decide
      rw [hp_nil C hC] at hp; cases hp
  have hsl : StateRelGen las_tps las_Ω_merged las_Ω_loan3 :=
    StateRelGen.substLoan 3 0 (by unfold GState.FreshLoan; decide)
      (las_validSubstLoan_mut rfl (by decide) (by decide) (by unfold GState.absCountBorrowMut; decide) rfl rfl)
  have hts : StateRelGen las_tps las_Ω_loan3 lasFinalState := las_Ω_final_eq ▸
    StateRelGen.toSymbolic (h := .inVar (.var "ret") (.borrowMut 3 .hole)) (σ := 6) (τ := .tvar 0)
      rfl rfl rfl (by unfold GState.FreshSym; decide) rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl trivial
  exact .trans hclean (.trans hm (.trans hsl hts))

def lasFinal :
    FinalSymGen leakAndSwapGenDecl [0] las_A_ext las_P_ext las_M_ext las_Ω₀ las_Ω_exit lasFinalState := by
  refine FinalSymGen.mk (pipeIds := []) (mainImpIds := [])
    (A_out := las_A_out_f) (P_out := fun _ => []) (M_out := fun _ => [])
    (impLinks := fun _ => []) (v_out := .borrowMut 3 (.sym 6 (.tvar 0))) (A_sig := las_A_sig)
    rfl rfl (by decide) (fun p hp => by simp [leakAndSwapGenDecl, GFunDecl.implicitRegions] at hp)
    (ProjOutputGen.mutPlain rfl (by unfold GState.FreshSym; decide) (by unfold GState.FreshLoan; decide))
    (ProjOutputGen.mutPlain rfl (by unfold GState.FreshSym; decide) (by unfold GState.FreshLoan; decide))
    (fun p hp => by simp [leakAndSwapGenDecl, GFunDecl.implicitRegions] at hp)
    (fun _ _ => rfl) rfl (by decide) las_rel_final

def leakAndSwapReorgHint (Ω₀ Ω₁ : GState) : Option (ReorgGen leakAndSwapGenDecl.tyParams Ω₀ Ω₁) :=
  if h0 : Ω₀ = las_Ω₅ then
    if h1 : Ω₁ = las_Ω₅_d then some (h0 ▸ h1 ▸ las_reorg) else none
  else none

def leakAndSwapRelHint (Ω₀ Ω₁ : GState) : Option (StateRelGen leakAndSwapGenDecl.tyParams Ω₀ Ω₁) :=
  if h0 : Ω₀ = las_Ω_exit then
    if h1 : Ω₁ = lasFinalState then some (h0 ▸ h1 ▸ las_rel_final) else none
  else none

def leakAndSwapFinalHint (Ω' : GState) :
    Option (PSigma fun Ω₁ => FinalSymGen leakAndSwapGenDecl [0] las_A_ext las_P_ext las_M_ext las_Ω₀ Ω' Ω₁) :=
  if h : Ω' = las_Ω_exit then some (h ▸ ⟨lasFinalState, lasFinal⟩) else none

def leakAndSwapGenDeriv : GenDeriv [leakAndSwapGenDecl] gBoxLeakExternSigs leakAndSwapGenDecl := by
  refine GenDeriv.mk las_init las_eval ?_
  intro p hp
  simp only [List.mem_singleton] at hp
  subst hp
  exact Or.inr ⟨lasFinalState, rfl, ⟨lasFinal⟩⟩

theorem leakAndSwapGen_borrowChecksGen :
    BorrowChecksGen [leakAndSwapGenDecl] gBoxLeakExternSigs leakAndSwapGenDecl :=
  ⟨leakAndSwapGenDeriv⟩

end LeanDev.LLBCSharp.Generic.BoxLeak
