import LeanDev.Examples.Lib.PanicUnwind
import LeanDev.LLBCSharp.Generic.SubstTop
import LeanDev.LLBCSharp.Generic.SubstTopExpandCall
import LeanDev.LLBCSharp.Generic.SubstTopFanoutCall
import LeanDev.LLBCSharp.Generic.ComposeGenDeriv
import LeanDev.LLBCSharp.Generic.GenDerivs
import LeanDev.Examples.NormITreeLhs
import LeanDev.LinkedProgNestedAdequacy
import LeanDev.UnsafeAutomation
import LeanDev.ITree.Iris.Tactics

/-!
# Polymorphic Generic `BorrowChecksGen` + `catch_unwind` & Generic Call-`onUnwind` Lowering (`Examples/PanicUnwindGeneric.lean`)

Wave W6b Case Study 6 (`cs6_generic_catch_unwind` from `PLAN_PANIC_UNWIND.md` §5.3 & §6.1.6):
1. **Polymorphic `GFunDecl`s & Single-Pass `GenDeriv` (`BorrowChecksGen`) Proofs** (zero monomorphic
   `#compile_llbc_prog` re-borrow-checking of any generic function):
   - `runGuardedGenDecl` (`fn run_guarded<Env>(env: Env) -> Bool`): calls `gCatchUnwindSig` and
     `gResultIsOkSig` over an unrestricted borrow-capable type parameter `Env`.
   - `runGuarded2GenDecl` (`fn run_guarded2<E1, E2>(env: (E1, E2)) -> Bool`): calls
     `gCatchUnwind2Sig` and `gResultIsOkSig` over two independent borrow-capable type parameters.
   - `runGuardedMutGenDecl` (`fn run_guarded_mut<'0, T>(env: &'0 mut T) -> Bool`) &
     `withCleanupUnwindGenDecl` (`fn with_cleanup_unwind<'0, T>(x: &'0 mut T) -> ()`): call
     `gCatchUnwindMutSig` and exercise generic `GStmt.call` with a non-trivial `onUnwind` cleanup
     edge (`SymEvalStmtGen.callSymbolicWithPanic` + `FinalSymGenPanic`).
   - `runGuardedNestedMutGenDecl` (`fn run_guarded_nested_mut<'0, '1, T: NoBorrows, U>(r: &'1 mut T, ctx: &'0 mut U) -> Bool`):
     polymorphic caller holding a Stage 1b/2b nested `ctx: &'0 mut U` parameter across `gCatchUnwindMutSig(r)` and `gResultIsOkSig`.
2. **Concrete Lowerings via `SubstTop*` & Closed `.NotStuck` `PL.Iris` Adequacy Theorems**:
   - `cs6a_run_guarded_mut_int_adequate` (`Env = &'0 mut Int` via `SubstTopExpandCall`)
   - `cs6b_run_guarded2_pair_mut_adequate` (`E1 = &'0 mut Int, E2 = &'1 mut Int` via `SubstTopExpandCall`)
   - `cs6c_run_guarded_mut_t_int_adequate` (`T = Int` via `SubstTop`, executing generic `onUnwind` cleanup)
   - `cs6d_run_guarded_nested_mut_adequate` (`T = Int, U = (&'2 mut Int, &'3 mut Int)` via `SubstTopFanoutCall`,
     preserving `ctx: &'0 mut (&'2 mut Int, &'3 mut Int)` across `catch_unwind_mut(r)` while catching `cb_cs6d`'s pre-panic mutation on `r`)
   - `cs6_generic_catch_unwind` (umbrella conjunction) & `runPanicUnwindGeneric : IO Unit`.
-/

namespace LeanDev.LLBC.PanicUnwind

open LeanDev LeanDev.ITree LeanDev.ITree.Iris LeanDev.LLBC Ergonomics LeanDev.LLBCSharp
open LeanDev.LLBCSharp.Generic LeanDev.LLBCSharp.Generic.Decls LeanDev.LLBCSharp.Generic.PolyShowcase
open LeanDev.LLBC.PanicUnwindLib LeanDev.LLBC.NormITreeLhs _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 1: Polymorphic Helper `GFunSig`s & `GFunDecl`s -/

/-- Non-unwinding helper signature converting `Result<(), ()>` (`.sum .unit .unit`) to `Bool`. -/
def gResultIsOkSig : GFunSig :=
  { name := "result_is_ok", tyParams := [], regions := [], params := [("r", .sum .unit .unit)],
    retTy := .bool, emitBack := false, pureShrOk := true, noUnwind := Bool.true }
/-- Non-unwinding helper signature `fn result_is_ok_ref<'9>(r: &'9 Result<(), ()>) -> Bool`. -/
def gResultIsOkRefSig : GFunSig :=
  { name := "result_is_ok_ref", tyParams := [], regions := [9], params := [("r", .ref 9 (.sum .unit .unit))],
    retTy := .bool, emitBack := false, pureShrOk := true, noUnwind := Bool.true }
/-- May-unwind generic callee signature `fn may_panic_mut<'0, T>(x: &'0 mut T) -> ()` (`noUnwind := false`). -/
def gMayPanicMutSig : GFunSig :=
  { name := "may_panic_mut", tyParams := [{ id := 0 }], regions := [0], params := [("x", .refMut 0 (.tvar 0))],
    retTy := .unit, emitBack := false, pureShrOk := true, noUnwind := Bool.false }
/-- Generic cleanup callee signature `fn cleanup_mut<'0, T>(x: &'0 mut T) -> ()` (`noUnwind := false`,
    called with `onUnwind := .abort` / `UnwindTerminate(InCleanup)` in `withCleanupUnwindGenDecl`). -/
def gCleanupMutSig : GFunSig :=
  { name := "cleanup_mut", tyParams := [{ id := 0 }], regions := [0], params := [("x", .refMut 0 (.tvar 0))],
    retTy := .unit, emitBack := false, pureShrOk := true, noUnwind := Bool.false }
/-- External generic signature table for Case Study 6 polymorphic borrow-checking. -/
def gPanicUnwindExternSigs : List GFunSig :=
  [gCatchUnwindSig, gCatchUnwind2Sig, gCatchUnwindMutSig, gResultIsOkSig, gResultIsOkRefSig, gMayPanicMutSig, gCleanupMutSig]

/-- `fn run_guarded<Env>(env: Env) -> Bool`: calls `catch_unwind(move env)` + `result_is_ok_ref(&res)`. -/
def runGuardedGenDecl : GFunDecl :=
  let (resTy, rResTy) : GTy × GTy := (.sum .unit .unit, .ref 9 (.sum .unit .unit))
  { name := "run_guarded", tyParams := [{ id := 0, implicitRegion := some 10 }], regions := [],
    params := [("env", .tvar 0)], locals := [("res", resTy), ("r_res", rResTy)], retVar := "ret", retTy := .bool,
    body := .seq (.call (.var "res" resTy) "catch_unwind" [.move (.var "env" (.tvar 0))])
      (.seq (.assign (.var "r_res" rResTy) (.sharedBorrow (.var "res" resTy)))
        (.seq (.call (.var "ret" .bool) "result_is_ok_ref" [.move (.var "r_res" rResTy)]) .ret)) }
/-- `fn run_guarded2<E1, E2>(env: (E1, E2)) -> Bool`: calls `catch_unwind2(move env)` + `result_is_ok_ref(&res)`. -/
def runGuarded2GenDecl : GFunDecl :=
  let (envTy, resTy, rResTy) : GTy × GTy × GTy := (.pair (.tvar 0) (.tvar 1), .sum .unit .unit, .ref 9 (.sum .unit .unit))
  { name := "run_guarded2", tyParams := [{ id := 0, implicitRegion := some 10 }, { id := 1, implicitRegion := some 11 }],
    regions := [], params := [("env", envTy)], locals := [("res", resTy), ("r_res", rResTy)], retVar := "ret", retTy := .bool,
    body := .seq (.call (.var "res" resTy) "catch_unwind2" [.move (.var "env" envTy)])
      (.seq (.assign (.var "r_res" rResTy) (.sharedBorrow (.var "res" resTy)))
        (.seq (.call (.var "ret" .bool) "result_is_ok_ref" [.move (.var "r_res" rResTy)]) .ret)) }
/-- `fn run_guarded_mut<'0, T>(env: &'0 mut T) -> Bool`: calls `catch_unwind_mut(move env)` + `result_is_ok`. -/
def runGuardedMutGenDecl : GFunDecl :=
  let (envTy, resTy) : GTy × GTy := (.refMut 0 (.tvar 0), .sum .unit .unit)
  { name := "run_guarded_mut", tyParams := [{ id := 0, noBorrows := true }], regions := [0],
    params := [("env", envTy)], locals := [("res", resTy)], retVar := "ret", retTy := .bool,
    body := .seq (.call (.var "res" resTy) "catch_unwind_mut" [.move (.var "env" envTy)])
      (.seq (.call (.var "ret" .bool) "result_is_ok" [.move (.var "res" resTy)]) .ret) }
/-- `fn with_cleanup_unwind<'0, T>(x: &'0 mut T) -> ()`: generic `GStmt.call` with `onUnwind` cleanup edge
    and nested `onUnwind := .abort` (`GStmt.abort` / `UnwindTerminate(InCleanup)`) double-panic guard. -/
def withCleanupUnwindGenDecl : GFunDecl :=
  let rTy : GTy := .refMut 0 (.tvar 0)
  { name := "with_cleanup_unwind", tyParams := [{ id := 0, noBorrows := true }], regions := [0],
    params := [("x", rTy)], locals := [("r1", rTy), ("u1", .unit), ("u2", .unit)], retVar := "ret", retTy := .unit,
    body := .seq (.assign (.var "r1" rTy) (.mutBorrow (.deref (.var "x" rTy))))
      (.seq (.call (.var "u1" .unit) "may_panic_mut" [.move (.var "r1" rTy)]
          (.seq (.call (.var "u2" .unit) "cleanup_mut" [.move (.var "x" rTy)] .abort) .panic))
        (.seq (.assign (.var "ret" .unit) (.op (.lit .unit))) .ret)) }
/-- `fn run_guarded_nested_mut<'0, '1, T: NoBorrows, U>(r: &'1 mut T, ctx: &'0 mut U) -> Bool`:
    Stage 1b/2b nested `&'0 mut U` caller invoking `gCatchUnwindMutSig` and `gResultIsOkSig`. -/
def runGuardedNestedMutGenDecl : GFunDecl :=
  let (rTy, ctxTy, resTy) := (GTy.refMut 1 (.tvar 0), GTy.refMut 0 (.tvar 1), GTy.sum .unit .unit)
  { name := "run_guarded_nested_mut",
    tyParams := [{ id := 0, noBorrows := true }, { id := 1, implicitRegion := some 11, outlivesRegions := [0] }],
    regions := [0, 1], params := [("r", rTy), ("ctx", ctxTy)], locals := [("slot", rTy), ("res", resTy)], retVar := "ret", retTy := .bool,
    body := .seq (.assign (.var "slot" rTy) (.op (.move (.var "r" rTy))))
      (.seq (.call (.var "res" resTy) "catch_unwind_mut" [.move (.var "slot" rTy)])
        (.seq (.call (.var "ret" .bool) "result_is_ok" [.move (.var "res" resTy)]) .ret)) }

/-! ## Section 2: Single-Pass Polymorphic `GenDeriv`s (`BorrowChecksGen`) -/

/-! ### 2.1 `run_guarded<Env>(env: Env) -> Bool` (`runGuardedGenDeriv`) -/

def rg_A_ext : LLBC.RegionVar → List GVal × List GAbsProj := fun _ => ([], [])
def rg_P_ext : LLBC.RegionVar → List GAbsProj := fun _ => []
def rg_M_ext : LLBC.RegionVar → List GAbsProj := fun r => if r == 10 then [.projBorrows 1 (.tvar 0) [10]] else []
private def rg_M_out0 : LLBC.RegionVar → List GAbsProj := fun r => if r == 10 then [.projLoans 0 (.tvar 0) [10]] else []
private def rg_abs_in : List GRegionAbs :=
  buildGenAbsList runGuardedGenDecl [] [0] [1] (fun _ => ([], [])) (fun _ => []) (fun r => rg_M_ext r ++ rg_M_out0 r)
def rg_Ω₀ : GState := ((((GState.mk [] [] 0 0 0).bindVars [("env", .symB 0 (.tvar 0))]).bindBotVars
  runGuardedGenDecl.locals).setIdent (.var runGuardedGenDecl.retVar) (.bot runGuardedGenDecl.retTy)).pushAbsList rg_abs_in
def rg_init : InitSymGen runGuardedGenDecl [] rg_A_ext rg_P_ext rg_M_ext [.symB 0 (.tvar 0)] rg_Ω₀ := by
  have hext0 : InitExternGen runGuardedGenDecl.tyParams (GState.mk [] [] 0 0 0) (.tvar 0) rg_A_ext rg_P_ext rg_M_ext :=
    InitExternGen.symProjTvar (tp := { id := 0, implicitRegion := some 10 }) (by decide) rfl rfl rfl
  have hout0 : ProjOutputGen runGuardedGenDecl.tyParams (GState.mk [] [] 0 0 0) (.tvar 0)
      (.symB 0 (.tvar 0)) (fun _ => ([], [])) (fun _ => []) rg_M_out0 :=
    ProjOutputGen.symProjTvar (tp := { id := 0, implicitRegion := some 10 }) (by decide) rfl rfl rfl
  refine InitSymGen.mk (pipeIds := [0]) (mainImpIds := [1]) (staticId := 100) (A_out := fun _ => ([], [])) (P_out := fun _ => [])
    (M_out := rg_M_out0) (A_in := rg_abs_in) rfl rfl rfl (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ rfl rfl
  · exact initExternList_cast (by funext r; rfl) (by funext r; rfl) (by funext r; simp [rg_M_ext])
      (InitExternGenList.cons hext0 .nil (fun ℓ _ => not_containsLoan_empty ℓ) (fun σ _ => not_containsSym_empty σ))
  · exact projOutputList_cast (by funext r; rfl) (by funext r; rfl) (by funext r; simp [rg_M_out0])
      (ProjOutputGenList.cons hout0 .nil ⟨fun ℓ _ => ⟨rfl, not_containsLoan_empty ℓ⟩, fun σ _ => ⟨rfl, not_containsSym_empty σ⟩⟩)
  · intro ℓ ⟨r, hr⟩; by_cases h10 : r = 10 <;> simp [rg_A_ext, rg_P_ext, rg_M_ext, h10, GAbsProj.containsLoan] at hr
  · intro σ ⟨r, hr⟩
    have hσ : σ = 1 := by by_cases h10 : r = 10 <;> simp [rg_A_ext, rg_P_ext, rg_M_ext, h10, GAbsProj.containsSym] at hr; exact hr
    subst hσ; refine ⟨rfl, fun ⟨r', hr'⟩ => ?_⟩; by_cases h10 : r' = 10 <;> simp [rg_M_out0, h10, GAbsProj.containsSym] at hr'

def rg_init_abs : GRegionAbs := { absId := 1, regions := [10], projs := [.projBorrows 1 (.tvar 0) [10], .projLoans 0 (.tvar 0) [10]], isImplicit := true }
def rg_call1_abs : GRegionAbs := { absId := 2, regions := [10], projs := [.projBorrows 0 (.tvar 0) [10]], isImplicit := true }
def rg_call2_abs9 : GRegionAbs := { absId := 3, regions := [9], vals := [.borrowShr 0 (.sum .unit .unit)], projs := [], isImplicit := false }
def rg_call2_abs10 : GRegionAbs := { absId := 4, regions := [10], projs := [], isImplicit := true }
def rg_Ω₁_n : GState := (rg_Ω₀.updateHole? (.inVar (.var "env") .hole) (.bot (.tvar 0))).getD rg_Ω₀
def rg_Ω₁_abs : GState := rg_Ω₁_n.pushAbsList [rg_call1_abs]
def rg_Ω₁_u : GState := (rg_Ω₁_abs.updateHole? (.inVar (.var "res") .hole) (.sym 2 (.sum .unit .unit))).getD rg_Ω₁_abs
def rg_Ω₁ : GState := rg_Ω₁_u.setIdent (.unnamed 0) (.bot (.sum .unit .unit))
private def rg_tyInst_cu : TyVar → GTy := fun i => if i == 0 then .tvar 0 else .unit
def rg_step1 : SymEvalStmtGen runGuardedGenDecl.tyParams [] gPanicUnwindExternSigs
    rg_Ω₀ (.call (.var "res" (.sum .unit .unit)) "catch_unwind" [.move (.var "env" (.tvar 0))]) [(.unit, rg_Ω₁)] := by
  have henv : EvalOpGen runGuardedGenDecl.tyParams rg_Ω₀ (.move (.var "env" (.tvar 0))) (.symB 0 (.tvar 0)) rg_Ω₁_n :=
    EvalOpGen.move rfl (ResolvePlaceGen.base rfl) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide))
  have hwt : WellTypedArgsGen runGuardedGenDecl.tyParams rg_Ω₁_n [10] [.symB 0 (.tvar 0)] [.tvar 0] :=
    WellTypedArgsGen.cons (WellTypedArgGen.symProj rfl rfl (fun r hr => by
      have hr' : 10 = r := by dsimp [runGuardedGenDecl, GTy.containsRegion] at hr; simpa using hr
      exact List.mem_singleton.mpr hr'.symm) rfl (Or.inr (Or.inr ⟨0, rfl⟩)) rfl rfl) .nil
  let A_in_p : LLBC.RegionVar → List GAbsProj := fun r => if r == 10 then [.projBorrows 0 (.tvar 0) [10]] else []
  have hin : ∀ ρ ∈ ([] : List LLBC.RegionVar) ++ implicitRegsGen runGuardedGenDecl.tyParams,
      Nonempty (ProjInputsGen runGuardedGenDecl.tyParams ρ [.symB 0 (.tvar 0)] [.tvar 0] [] (A_in_p ρ) []) := by
    intro ρ hρ; have hρ10 : ρ = 10 := by simpa [implicitRegsGen, runGuardedGenDecl] using hρ
    subst hρ10; exact ⟨ProjInputsGen.cons (ProjInputGen.symProj (by decide) rfl rfl rfl) .nil⟩
  have hout : ProjOutputGen runGuardedGenDecl.tyParams rg_Ω₁_n (.sum .unit .unit) (.sym 2 (.sum .unit .unit)) (fun _ => ([], [])) (fun _ => []) (fun _ => []) :=
    ProjOutputGen.symbolic rfl (by unfold GState.FreshSym; decide)
  have hinst : GInstSig runGuardedGenDecl.tyParams gCatchUnwindSig rg_tyInst_cu id
      rg_Ω₁_n [.symB 0 (.tvar 0)] (.sym 2 (.sum .unit .unit)) [rg_call1_abs] rg_Ω₁_abs :=
    GInstSig.mk (absIds := []) (pipeIds := []) (mainImpIds := [2]) (staticId := 100) (hstaticId := ⟨by decide, by unfold GState.FreshAbsId GState.hasAbsId; decide⟩)
      (A_in_vals := fun _ => []) (A_in_projs := A_in_p) (P_in := fun _ => []) rfl rfl (by decide) rfl rfl rfl (by decide)
      (fun id hm => by simp at hm; subst hm; rfl) hwt hin hout (fun v hv _ hc => by simp at hv; subst hv; cases hc)
      (fun v hv _ _ => by simp at hv; subst hv; rfl) (sizeEqBool_of_eqUpToRegions (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
  have hupd : UpdatePlaceGen rg_Ω₁_abs (.var "res" (.sum .unit .unit)) (.sym 2 (.sum .unit .unit)) (.bot (.sum .unit .unit)) rg_Ω₁_u :=
    UpdatePlaceGen.mk rfl (ResolvePlaceGen.base rfl) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) (sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl
  exact SymEvalStmtGen.callSymbolic (sig := gCatchUnwindSig) (tyInst := rg_tyInst_cu) (regMap := id) (u := 0)
    rfl (Or.inl (by decide)) rfl (by decide) (fun _ _ _ _ _ h => by simp [gCatchUnwindSig] at h)
    (validTyInstGen_of_bool (by decide)) (fun _ h => by simp [gCatchUnwindSig, GTy.allExplicitRegions] at h) (EvalArgsGen.cons henv (.nil _)) hinst hupd rfl

def rg_Ω₁_sh : GState := (rg_Ω₁.updateHole? (.inVar (.var "res") .hole) (.loanShr 0 (.sym 2 (.sum .unit .unit)))).getD rg_Ω₁
def rg_Ω₁_bu : GState := (rg_Ω₁_sh.updateHole? (.inVar (.var "r_res") .hole) (.borrowShr 0 (.sum .unit .unit))).getD rg_Ω₁_sh
def rg_Ω₁_b : GState := rg_Ω₁_bu.setIdent (.unnamed 1) (.bot (.ref 9 (.sum .unit .unit)))
def rg_step_bor : SymEvalStmtGen runGuardedGenDecl.tyParams [] gPanicUnwindExternSigs
    rg_Ω₁ (.assign (.var "r_res" (.ref 9 (.sum .unit .unit))) (.sharedBorrow (.var "res" (.sum .unit .unit)))) [(.unit, rg_Ω₁_b)] :=
  SymEvalStmtGen.assign (u := 1) (EvalRvalGen.sharedBorrow rfl (ResolvePlaceGen.base rfl) rfl rfl (SharedLoanStepGen.fresh (fun _ _ h => by cases h) rfl) rfl trivial)
    (UpdatePlaceGen.mk rfl (ResolvePlaceGen.base rfl) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) (sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl) rfl

def rg_Ω₂_n : GState := (rg_Ω₁_b.updateHole? (.inVar (.var "r_res") .hole) (.bot (.ref 9 (.sum .unit .unit)))).getD rg_Ω₁_b
def rg_Ω₂_abs : GState := rg_Ω₂_n.pushAbsList [rg_call2_abs9, rg_call2_abs10]
def rg_Ω₂_u : GState := (rg_Ω₂_abs.updateHole? (.inVar (.var "ret") .hole) (.sym 3 .bool)).getD rg_Ω₂_abs
def rg_Ω₂ : GState := rg_Ω₂_u.setIdent (.unnamed 2) (.bot .bool)
def rg_Ω₂_e3 : GState := (rg_Ω₂.removeAbs 3).setIdent (.unnamed 3) (.borrowShr 0 (.sum .unit .unit))
def rg_Ω₂_e4 : GState := rg_Ω₂_e3.removeAbs 4
def rg_Ω₂_esb : GState := (rg_Ω₂_e4.updateHole? (.inVar (.unnamed 3) .hole) (.bot (GVal.borrowShr 0 (.sum .unit .unit)).ty)).getD rg_Ω₂_e4
def rg_Ω_exit : GState := (rg_Ω₂_esb.updateHole? (.inVar (.var "res") .hole) (.sym 2 (.sum .unit .unit))).getD rg_Ω₂_esb
def rg_reorg_end34 : ReorgGen runGuardedGenDecl.tyParams rg_Ω₂ rg_Ω_exit :=
  .trans (ReorgGen.endAbstraction (Ω := rg_Ω₂) (A := rg_call2_abs9) (rels := [(3, .borrowShr 0 (.sum .unit .unit))])
      rfl rfl rfl (by intro C hC; revert C hC; decide) (by intro C hC _; revert C hC; decide) (.sharedBorrow rfl (.nil _)) rfl (by unfold GState.UniqueAbsAt; decide))
    (.trans (ReorgGen.endAbstraction (Ω := rg_Ω₂_e3) (A := rg_call2_abs10) (rels := [])
        rfl rfl rfl (by intro C hC; revert C hC; decide) (by intro C hC _; revert C hC; decide) (.nil _) rfl (by unfold GState.UniqueAbsAt; decide))
      (.trans (ReorgGen.endShrBorrow (h := .inVar (.unnamed 3) .hole) (h_loan := .inVar (.var "res") .hole)
          (ℓ := 0) (v := .borrowShr 0 (.sum .unit .unit)) (v' := .sym 2 (.sum .unit .unit)) rfl ⟨.sum .unit .unit, .inl rfl⟩ rfl rfl rfl rfl)
        (ReorgGen.endSharedLoan (h := .inVar (.var "res") .hole) (ℓ := 0) (v := .sym 2 (.sum .unit .unit))
          rfl (by decide) rfl (fun h => by cases h) (fun h => by cases h) trivial)))

def rg_step2 : SymEvalStmtGen runGuardedGenDecl.tyParams [] gPanicUnwindExternSigs
    rg_Ω₁_b (.call (.var "ret" .bool) "result_is_ok_ref" [.move (.var "r_res" (.ref 9 (.sum .unit .unit)))]) [(.unit, rg_Ω₂)] := by
  have hres : EvalOpGen runGuardedGenDecl.tyParams rg_Ω₁_b (.move (.var "r_res" (.ref 9 (.sum .unit .unit)))) (.borrowShr 0 (.sum .unit .unit)) rg_Ω₂_n :=
    EvalOpGen.move rfl (ResolvePlaceGen.base rfl) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide))
  have hwt : WellTypedArgsGen runGuardedGenDecl.tyParams rg_Ω₂_n [9, 10] [.borrowShr 0 (.sum .unit .unit)] [.ref 9 (.sum .unit .unit)] :=
    WellTypedArgsGen.cons (.shared (by decide) rfl (h_loan := .inVar (.var "res") .hole) rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl) .nil
  let A_in_v : LLBC.RegionVar → List GVal := fun r => if r == 9 then [.borrowShr 0 (.sum .unit .unit)] else []
  have hin : ∀ ρ ∈ ([9] : List LLBC.RegionVar) ++ implicitRegsGen runGuardedGenDecl.tyParams,
      Nonempty (ProjInputsGen runGuardedGenDecl.tyParams ρ [.borrowShr 0 (.sum .unit .unit)] [.ref 9 (.sum .unit .unit)] (A_in_v ρ) [] []) := by
    intro ρ hρ; have hρ' : ρ = 9 ∨ ρ = 10 := by simpa [implicitRegsGen, runGuardedGenDecl] using hρ
    rcases hρ' with rfl | rfl; · exact ⟨ProjInputsGen.cons (.shared rfl) .nil⟩
    · exact ⟨ProjInputsGen.cons (.ignore (by decide)) .nil⟩
  have hout : ProjOutputGen runGuardedGenDecl.tyParams rg_Ω₂_n .bool (.sym 3 .bool) (fun _ => ([], [])) (fun _ => []) (fun _ => []) :=
    ProjOutputGen.symbolic rfl (by unfold GState.FreshSym; decide)
  have hinst : GInstSig runGuardedGenDecl.tyParams gResultIsOkRefSig (fun _ => .unit) id
      rg_Ω₂_n [.borrowShr 0 (.sum .unit .unit)] (.sym 3 .bool) [rg_call2_abs9, rg_call2_abs10] rg_Ω₂_abs :=
    GInstSig.mk (absIds := [3]) (pipeIds := []) (mainImpIds := [4]) (staticId := 100) (hstaticId := ⟨by decide, by unfold GState.FreshAbsId GState.hasAbsId; decide⟩)
      (A_in_vals := A_in_v) (A_in_projs := fun _ => []) (P_in := fun _ => []) rfl rfl (by decide) rfl rfl rfl (by decide)
      (fun id hm => by simp at hm; rcases hm with rfl | rfl <;> rfl) hwt hin hout
      (fun v hv ℓ hc => by simp only [List.mem_singleton] at hv; subst hv; simp only [GVal.containsBorrowShrRes, beq_iff_eq] at hc; subst hc; exact ⟨.inVar (.var "res") .hole, .sym 2 (.sum .unit .unit), rfl⟩)
      (fun v hv _ h => by simp [GVal.containsLoan, GAbsMap.containsLoan] at h)
      (sizeEqBool_of_eqUpToRegions (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
  have hupd : UpdatePlaceGen rg_Ω₂_abs (.var "ret" .bool) (.sym 3 .bool) (.bot .bool) rg_Ω₂_u :=
    UpdatePlaceGen.mk rfl (ResolvePlaceGen.base rfl) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) (sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl
  exact SymEvalStmtGen.callSymbolic (sig := gResultIsOkRefSig) (tyInst := fun _ => .unit) (regMap := id) (u := 2)
    rfl (Or.inl (by decide)) rfl (by decide) (fun tp htp _ r hr => by simp [runGuardedGenDecl] at htp; subst htp; cases hr; decide)
    (validTyInstGen_of_bool (by decide)) (fun _ h => by simp [gResultIsOkRefSig, GTy.allExplicitRegions] at h) (EvalArgsGen.cons hres (.nil _)) hinst hupd rfl

def rg_eval : SymEvalStmtGen runGuardedGenDecl.tyParams [] gPanicUnwindExternSigs rg_Ω₀ runGuardedGenDecl.body [(.ret, rg_Ω_exit)] :=
  .seq rg_step1 (.consUnit (.seq rg_step_bor (.consUnit (.seq rg_step2 (.consUnit (.reorg rg_reorg_end34 (.ret rg_Ω_exit)) (.nil .ret))) (.nil _))) (.nil _))
def rg_final_abs : GRegionAbs := { absId := 1, regions := [10], projs := [.projBorrows 1 (.tvar 0) [10]], isImplicit := true }
def rg_A_sig : List GRegionAbs := buildGenAbsList runGuardedGenDecl [] [0] [1] (fun _ => ([], [])) (fun _ => []) rg_M_ext
def rgFinalState : GState := ((((GState.mk [] [] 0 0 0).bindBotVars runGuardedGenDecl.params).bindBotVars
  runGuardedGenDecl.locals).setIdent (.var runGuardedGenDecl.retVar) (.sym 4 .bool)).pushAbsList rg_A_sig
def rg_Ω_mv : GState := ((rg_Ω_exit.updateHole? (.inVar (.var "res") .hole) (.bot (.sum .unit .unit))).getD rg_Ω_exit).setIdent (.unnamed 4) (.sym 2 (.sum .unit .unit))
def rg_Ω_er0 : GState := rg_Ω_mv.eraseIdent (.unnamed 0)
def rg_Ω_er1 : GState := rg_Ω_er0.eraseIdent (.unnamed 1)
def rg_Ω_er2 : GState := rg_Ω_er1.eraseIdent (.unnamed 2)
def rg_Ω_er3 : GState := rg_Ω_er2.eraseIdent (.unnamed 3)
def rg_Ω_er : GState := rg_Ω_er3.eraseIdent (.unnamed 4)
def rg_Ω_m1 : GState := ((rg_Ω_er.removeAbs 1).removeAbs 2).pushAbs rg_final_abs
def rg_rel_final : StateRelGen runGuardedGenDecl.tyParams rg_Ω_exit rgFinalState := by
  have hmv : StateRelGen runGuardedGenDecl.tyParams rg_Ω_exit rg_Ω_mv :=
    .moveValue (h := .inVar (.var "res") .hole) (v := .sym 2 (.sum .unit .unit)) (u := 4) (τ := .sum .unit .unit) rfl rfl rfl rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl (by decide)
  have hu0 : StateRelGen runGuardedGenDecl.tyParams rg_Ω_mv rg_Ω_er0 := .toAbs (u := 0) (v := .bot (.sum .unit .unit)) (As := []) rfl (.empty rfl) (by decide) (fun _ h => by cases h)
  have hu1 : StateRelGen runGuardedGenDecl.tyParams rg_Ω_er0 rg_Ω_er1 := .toAbs (u := 1) (v := .bot (.ref 9 (.sum .unit .unit))) (As := []) rfl (.empty rfl) (by decide) (fun _ h => by cases h)
  have hu2 : StateRelGen runGuardedGenDecl.tyParams rg_Ω_er1 rg_Ω_er2 := .toAbs (u := 2) (v := .bot .bool) (As := []) rfl (.empty rfl) (by decide) (fun _ h => by cases h)
  have hu3 : StateRelGen runGuardedGenDecl.tyParams rg_Ω_er2 rg_Ω_er3 := .toAbs (u := 3) (v := .bot (GVal.borrowShr 0 (.sum .unit .unit)).ty) (As := []) rfl (.empty rfl) (by decide) (fun _ h => by cases h)
  have hu4 : StateRelGen runGuardedGenDecl.tyParams rg_Ω_er3 rg_Ω_er := .toAbs (u := 4) (v := .sym 2 (.sum .unit .unit)) (As := []) rfl (.empty rfl) (by decide) (fun _ h => by cases h)
  have hm1 : StateRelGen runGuardedGenDecl.tyParams rg_Ω_er rg_Ω_m1 := by
    refine StateRelGen.mergeAbs (A₀ := rg_init_abs) (A₁ := rg_call1_abs) (A := rg_final_abs)
      rfl rfl (by decide) ?_ (by unfold GState.UniqueAbsAt; decide) (by unfold GState.UniqueAbsAt; decide)
      (by unfold GState.FreshAbsId GState.hasAbsId; decide) (fun _ hc => by cases hc) (fun _ hc => by cases hc) (fun _ hc _ => by cases hc)
      ?_ ?_ (by decide) rfl rfl (by intro C hC _ _; revert C hC; decide)
      (fun _ _ _ _ h => by rcases h with h | h <;> cases h) (fun _ _ _ _ h => by rcases h with h | h <;> cases h) (by decide) (by decide) rfl rfl
    · exact MergeAbsGen.projCancel (pre₀ := [.projBorrows 1 (.tvar 0) [10]]) (suf₀ := []) (pre₁ := []) (suf₁ := [])
        rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl rfl (MergeAbsGen.union _ _ 1 ⟨(fun h => by cases h), (fun h => by cases h)⟩ ⟨rfl, rfl⟩)
    · intro σ τ₀ τ₁ R₀ R₁ hp₀ hp₁; simp only [rg_init_abs, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp₀
      simp only [rg_call1_abs, List.mem_singleton] at hp₁; rcases hp₀ with hp₀ | hp₀ <;> cases hp₀; cases hp₁; decide
    · intro p hp q hq; revert p hp q hq; decide
  have hsym : StateRelGen runGuardedGenDecl.tyParams rg_Ω_m1 rgFinalState :=
    .toSymbolic (h := .inVar (.var "ret") .hole) (v := .sym 3 .bool) (σ := 4) (τ := .bool) rfl rfl rfl (by unfold GState.FreshSym; decide) rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl trivial
  exact .trans hmv (.trans hu0 (.trans hu1 (.trans hu2 (.trans hu3 (.trans hu4 (.trans hm1 hsym))))))

def rgFinal : FinalSymGen runGuardedGenDecl [] rg_A_ext rg_P_ext rg_M_ext rg_Ω₀ rg_Ω_exit rgFinalState :=
  FinalSymGen.mk (pipeIds := [0]) (mainImpIds := [1]) (staticId := 100) (A_out := fun _ => ([], [])) (P_out := fun _ => [])
    (M_out := fun _ => []) (impLinks := fun _ => []) (v_out := .sym 4 .bool) (A_sig := rg_A_sig) rfl rfl (by decide)
    (fun _ _ hne => by simp [runGuardedGenDecl, GFunDecl.outerRegionsOfImplicit, GTy.collectOuterOfImplicit] at hne)
    (ProjOutputGen.symbolic rfl (by unfold GState.FreshSym; decide)) (ProjOutputGen.symbolic rfl (by unfold GState.FreshSym; decide))
    (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl rg_rel_final
def rgFinalHint (Ω' : GState) : Option (PSigma fun Ω₁ => FinalSymGen runGuardedGenDecl [] rg_A_ext rg_P_ext rg_M_ext rg_Ω₀ Ω' Ω₁) :=
  if h : Ω' = rg_Ω_exit then some (h ▸ ⟨rgFinalState, rgFinal⟩) else none
@[simp] theorem rgFinalHint_exit : rgFinalHint rg_Ω_exit = some ⟨rgFinalState, rgFinal⟩ := by simp only [rgFinalHint, dite_true]
def runGuardedGenDeriv : GenDeriv [] gPanicUnwindExternSigs runGuardedGenDecl :=
  GenDeriv.mk rg_init rg_eval fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact Or.inr ⟨rgFinalState, rfl, ⟨rgFinal⟩⟩
theorem runGuarded_borrowChecksGen : BorrowChecksGen [] gPanicUnwindExternSigs runGuardedGenDecl := ⟨runGuardedGenDeriv⟩

/-! ### 2.2 `run_guarded2<E1, E2>(env: (E1, E2)) -> Bool` (`runGuarded2GenDeriv`) -/

def rg2_A_ext : LLBC.RegionVar → List GVal × List GAbsProj := fun _ => ([], [])
def rg2_P_ext : LLBC.RegionVar → List GAbsProj := fun _ => []
def rg2_M_ext : LLBC.RegionVar → List GAbsProj := fun r => if r == 10 then [.projBorrows 2 (.tvar 0) [10]] else if r == 11 then [.projBorrows 3 (.tvar 1) [11]] else []
private def rg2_M_out0 : LLBC.RegionVar → List GAbsProj := fun r => if r == 10 then [.projLoans 0 (.tvar 0) [10]] else if r == 11 then [.projLoans 1 (.tvar 1) [11]] else []
private def rg2_abs_in : List GRegionAbs :=
  buildGenAbsList runGuarded2GenDecl [] [0, 1] [2, 3] (fun _ => ([], [])) (fun _ => []) (fun r => rg2_M_ext r ++ rg2_M_out0 r)
private abbrev rg2_envVal : GVal := .pair (.symB 0 (.tvar 0)) (.symB 1 (.tvar 1))
def rg2_Ω₀ : GState := ((((GState.mk [] [] 0 0 0).bindVars [("env", rg2_envVal)]).bindBotVars
  runGuarded2GenDecl.locals).setIdent (.var runGuarded2GenDecl.retVar) (.bot runGuarded2GenDecl.retTy)).pushAbsList rg2_abs_in
def rg2_init : InitSymGen runGuarded2GenDecl [] rg2_A_ext rg2_P_ext rg2_M_ext [rg2_envVal] rg2_Ω₀ := by
  let M_e0 : LLBC.RegionVar → List GAbsProj := fun r => if r == 10 then [.projBorrows 2 (.tvar 0) [10]] else []
  let M_e1 : LLBC.RegionVar → List GAbsProj := fun r => if r == 11 then [.projBorrows 3 (.tvar 1) [11]] else []
  have he0 : InitExternGen runGuarded2GenDecl.tyParams (GState.mk [] [] 0 0 0) (.tvar 0) (fun _ => ([], [])) (fun _ => []) M_e0 :=
    InitExternGen.symProjTvar (tp := { id := 0, implicitRegion := some 10 }) (by decide) rfl rfl rfl
  have he1 : InitExternGen runGuarded2GenDecl.tyParams (GState.mk [] [] 0 0 0) (.tvar 1) (fun _ => ([], [])) (fun _ => []) M_e1 :=
    InitExternGen.symProjTvar (tp := { id := 1, implicitRegion := some 11 }) (by decide) rfl rfl rfl
  have hext_pair : InitExternGen runGuarded2GenDecl.tyParams (GState.mk [] [] 0 0 0) (.pair (.tvar 0) (.tvar 1)) rg2_A_ext rg2_P_ext rg2_M_ext := by
    refine cast ?_ (InitExternGen.pair he0 he1 ?_ ?_)
    · congr 1; funext r; by_cases h10 : r = 10 <;> by_cases h11 : r = 11 <;> simp [rg2_M_ext, M_e0, M_e1, h10, h11]
    · intro ℓ ⟨r, hr⟩; by_cases h10 : r = 10 <;> simp [M_e0, h10, GAbsProj.containsLoan] at hr
    · intro σ ⟨r, hr⟩ ⟨r', hr'⟩
      have hσ : σ = 2 := by by_cases h10 : r = 10 <;> simp [M_e0, h10, GAbsProj.containsSym] at hr; exact hr
      subst hσ; by_cases h11 : r' = 11 <;> simp [M_e1, h11, GAbsProj.containsSym] at hr'
  let M_o0 : LLBC.RegionVar → List GAbsProj := fun r => if r == 10 then [.projLoans 0 (.tvar 0) [10]] else []
  let M_o1 : LLBC.RegionVar → List GAbsProj := fun r => if r == 11 then [.projLoans 1 (.tvar 1) [11]] else []
  have ho0 : ProjOutputGen runGuarded2GenDecl.tyParams (GState.mk [] [] 0 0 0) (.tvar 0) (.symB 0 (.tvar 0)) (fun _ => ([], [])) (fun _ => []) M_o0 :=
    ProjOutputGen.symProjTvar (tp := { id := 0, implicitRegion := some 10 }) (by decide) rfl rfl rfl
  have ho1 : ProjOutputGen runGuarded2GenDecl.tyParams (GState.mk [] [] 0 0 0) (.tvar 1) (.symB 1 (.tvar 1)) (fun _ => ([], [])) (fun _ => []) M_o1 :=
    ProjOutputGen.symProjTvar (tp := { id := 1, implicitRegion := some 11 }) (by decide) rfl rfl rfl
  have hout_pair : ProjOutputGen runGuarded2GenDecl.tyParams (GState.mk [] [] 0 0 0) (.pair (.tvar 0) (.tvar 1)) rg2_envVal (fun _ => ([], [])) (fun _ => []) rg2_M_out0 := by
    refine cast ?_ (ProjOutputGen.pair ho0 ho1 ⟨?_, ?_⟩)
    · congr 1; funext r; by_cases h10 : r = 10 <;> by_cases h11 : r = 11 <;> simp [rg2_M_out0, M_o0, M_o1, h10, h11]
    · intro ℓ h; rcases h with h | ⟨r, hr⟩; · simp [GVal.containsLoan] at h
      · by_cases h10 : r = 10 <;> simp [M_o0, h10, GAbsProj.containsLoan] at hr
    · intro σ h
      have hσ : σ = 0 := by
        rcases h with h | ⟨r, hr⟩; · simpa [GVal.containsSym] using h
        · by_cases h10 : r = 10 <;> simp [M_o0, h10, GAbsProj.containsSym] at hr; exact hr
      subst hσ; refine ⟨rfl, fun ⟨r', hr'⟩ => ?_⟩; by_cases h11 : r' = 11 <;> simp [M_o1, h11, GAbsProj.containsSym] at hr'
  refine InitSymGen.mk (pipeIds := [0, 1]) (mainImpIds := [2, 3]) (staticId := 100) (A_out := fun _ => ([], [])) (P_out := fun _ => [])
    (M_out := rg2_M_out0) (A_in := rg2_abs_in) rfl rfl rfl (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ rfl rfl
  · exact initExternList_cast (by funext r; rfl) (by funext r; rfl) (by funext r; simp [rg2_M_ext])
      (InitExternGenList.cons hext_pair .nil (fun ℓ _ => not_containsLoan_empty ℓ) (fun σ _ => not_containsSym_empty σ))
  · exact projOutputList_cast (by funext r; rfl) (by funext r; rfl) (by funext r; simp [rg2_M_out0])
      (ProjOutputGenList.cons hout_pair .nil ⟨fun ℓ _ => ⟨rfl, not_containsLoan_empty ℓ⟩, fun σ _ => ⟨rfl, not_containsSym_empty σ⟩⟩)
  · intro ℓ ⟨r, hr⟩; by_cases h10 : r = 10 <;> by_cases h11 : r = 11 <;> simp [rg2_A_ext, rg2_P_ext, rg2_M_ext, h10, h11, GAbsProj.containsLoan] at hr
  · intro σ ⟨r, hr⟩
    have hσ : σ = 2 ∨ σ = 3 := by
      by_cases h10 : r = 10; · subst h10; left; simpa [rg2_A_ext, rg2_P_ext, rg2_M_ext, GAbsProj.containsSym] using hr
      · by_cases h11 : r = 11; · subst h11; right; simpa [rg2_A_ext, rg2_P_ext, rg2_M_ext, GAbsProj.containsSym] using hr
        · simp [rg2_A_ext, rg2_P_ext, rg2_M_ext, h10, h11] at hr
    rcases hσ with rfl | rfl <;> refine ⟨rfl, fun ⟨r', hr'⟩ => ?_⟩ <;>
      (by_cases h10 : r' = 10 <;> by_cases h11 : r' = 11 <;> simp [rg2_M_out0, h10, h11, GAbsProj.containsSym] at hr')

def rg2_init_abs10 : GRegionAbs := { absId := 2, regions := [10], projs := [.projBorrows 2 (.tvar 0) [10], .projLoans 0 (.tvar 0) [10]], isImplicit := true }
def rg2_init_abs11 : GRegionAbs := { absId := 3, regions := [11], projs := [.projBorrows 3 (.tvar 1) [11], .projLoans 1 (.tvar 1) [11]], isImplicit := true }
def rg2_call1_abs10 : GRegionAbs := { absId := 4, regions := [10], projs := [.projBorrows 0 (.tvar 0) [10]], isImplicit := true }
def rg2_call1_abs11 : GRegionAbs := { absId := 5, regions := [11], projs := [.projBorrows 1 (.tvar 1) [11]], isImplicit := true }
def rg2_call2_abs9 : GRegionAbs := { absId := 6, regions := [9], vals := [.borrowShr 0 (.sum .unit .unit)], projs := [], isImplicit := false }
def rg2_call2_abs10 : GRegionAbs := { absId := 7, regions := [10], projs := [], isImplicit := true }
def rg2_call2_abs11 : GRegionAbs := { absId := 8, regions := [11], projs := [], isImplicit := true }
def rg2_Ω₁_n : GState := (rg2_Ω₀.updateHole? (.inVar (.var "env") .hole) (.bot (.pair (.tvar 0) (.tvar 1)))).getD rg2_Ω₀
def rg2_Ω₁_abs : GState := rg2_Ω₁_n.pushAbsList [rg2_call1_abs10, rg2_call1_abs11]
def rg2_Ω₁_u : GState := (rg2_Ω₁_abs.updateHole? (.inVar (.var "res") .hole) (.sym 4 (.sum .unit .unit))).getD rg2_Ω₁_abs
def rg2_Ω₁ : GState := rg2_Ω₁_u.setIdent (.unnamed 0) (.bot (.sum .unit .unit))
private def rg2_tyInst_cu : TyVar → GTy := fun i => if i == 0 then .tvar 0 else if i == 1 then .tvar 1 else .unit
def rg2_step1 : SymEvalStmtGen runGuarded2GenDecl.tyParams [] gPanicUnwindExternSigs
    rg2_Ω₀ (.call (.var "res" (.sum .unit .unit)) "catch_unwind2" [.move (.var "env" (.pair (.tvar 0) (.tvar 1)))]) [(.unit, rg2_Ω₁)] := by
  have henv : EvalOpGen runGuarded2GenDecl.tyParams rg2_Ω₀ (.move (.var "env" (.pair (.tvar 0) (.tvar 1)))) rg2_envVal rg2_Ω₁_n :=
    EvalOpGen.move rfl (ResolvePlaceGen.base rfl) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide))
  have hwt0 : WellTypedArgGen runGuarded2GenDecl.tyParams rg2_Ω₁_n [10, 11] false (.symB 0 (.tvar 0)) (.tvar 0) :=
    WellTypedArgGen.symProj rfl rfl (fun r hr => by
      have hr' : 10 = r := by dsimp [runGuarded2GenDecl, GTy.containsRegion] at hr; simpa using hr
      subst hr'; decide) rfl (Or.inr (Or.inr ⟨0, rfl⟩)) rfl rfl
  have hwt1 : WellTypedArgGen runGuarded2GenDecl.tyParams rg2_Ω₁_n [10, 11] false (.symB 1 (.tvar 1)) (.tvar 1) :=
    WellTypedArgGen.symProj rfl rfl (fun r hr => by
      have hr' : 11 = r := by dsimp [runGuarded2GenDecl, GTy.containsRegion] at hr; simpa using hr
      subst hr'; decide) rfl (Or.inr (Or.inr ⟨1, rfl⟩)) rfl rfl
  have hwt : WellTypedArgsGen runGuarded2GenDecl.tyParams rg2_Ω₁_n [10, 11] [rg2_envVal] [.pair (.tvar 0) (.tvar 1)] := WellTypedArgsGen.cons (.pair hwt0 hwt1) .nil
  let A_in_p : LLBC.RegionVar → List GAbsProj := fun r => if r == 10 then [.projBorrows 0 (.tvar 0) [10]] else if r == 11 then [.projBorrows 1 (.tvar 1) [11]] else []
  have hin : ∀ ρ ∈ ([] : List LLBC.RegionVar) ++ implicitRegsGen runGuarded2GenDecl.tyParams,
      Nonempty (ProjInputsGen runGuarded2GenDecl.tyParams ρ [rg2_envVal] [.pair (.tvar 0) (.tvar 1)] [] (A_in_p ρ) []) := by
    intro ρ hρ; have hρ' : ρ = 10 ∨ ρ = 11 := by simpa [implicitRegsGen, runGuarded2GenDecl] using hρ
    rcases hρ' with rfl | rfl; · exact ⟨ProjInputsGen.cons (.pair (.symProj (by decide) rfl rfl rfl) (.ignore (by decide))) .nil⟩
    · exact ⟨ProjInputsGen.cons (.pair (.ignore (by decide)) (.symProj (by decide) rfl rfl rfl)) .nil⟩
  have hout : ProjOutputGen runGuarded2GenDecl.tyParams rg2_Ω₁_n (.sum .unit .unit) (.sym 4 (.sum .unit .unit)) (fun _ => ([], [])) (fun _ => []) (fun _ => []) :=
    ProjOutputGen.symbolic rfl (by unfold GState.FreshSym; decide)
  have hinst : GInstSig runGuarded2GenDecl.tyParams gCatchUnwind2Sig rg2_tyInst_cu id
      rg2_Ω₁_n [rg2_envVal] (.sym 4 (.sum .unit .unit)) [rg2_call1_abs10, rg2_call1_abs11] rg2_Ω₁_abs :=
    GInstSig.mk (absIds := []) (pipeIds := []) (mainImpIds := [4, 5]) (staticId := 100) (hstaticId := ⟨by decide, by unfold GState.FreshAbsId GState.hasAbsId; decide⟩)
      (A_in_vals := fun _ => []) (A_in_projs := A_in_p) (P_in := fun _ => []) rfl rfl (by decide) rfl rfl rfl (by decide)
      (fun id hm => by simp at hm; rcases hm with rfl | rfl <;> rfl) hwt hin hout (fun v hv _ hc => by simp at hv; subst hv; cases hc)
      (fun v hv _ _ => by simp at hv; subst hv; rfl) (sizeEqBool_of_eqUpToRegions (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
  have hupd : UpdatePlaceGen rg2_Ω₁_abs (.var "res" (.sum .unit .unit)) (.sym 4 (.sum .unit .unit)) (.bot (.sum .unit .unit)) rg2_Ω₁_u :=
    UpdatePlaceGen.mk rfl (ResolvePlaceGen.base rfl) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) (sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl
  exact SymEvalStmtGen.callSymbolic (sig := gCatchUnwind2Sig) (tyInst := rg2_tyInst_cu) (regMap := id) (u := 0)
    rfl (Or.inl (by decide)) rfl (by decide) (fun _ _ _ _ _ h => by simp [gCatchUnwind2Sig] at h)
    (validTyInstGen_of_bool (by decide)) (fun _ h => by simp [gCatchUnwind2Sig, GTy.allExplicitRegions] at h) (EvalArgsGen.cons henv (.nil _)) hinst hupd rfl

def rg2_Ω₁_sh : GState := (rg2_Ω₁.updateHole? (.inVar (.var "res") .hole) (.loanShr 0 (.sym 4 (.sum .unit .unit)))).getD rg2_Ω₁
def rg2_Ω₁_bu : GState := (rg2_Ω₁_sh.updateHole? (.inVar (.var "r_res") .hole) (.borrowShr 0 (.sum .unit .unit))).getD rg2_Ω₁_sh
def rg2_Ω₁_b : GState := rg2_Ω₁_bu.setIdent (.unnamed 1) (.bot (.ref 9 (.sum .unit .unit)))
def rg2_step_bor : SymEvalStmtGen runGuarded2GenDecl.tyParams [] gPanicUnwindExternSigs
    rg2_Ω₁ (.assign (.var "r_res" (.ref 9 (.sum .unit .unit))) (.sharedBorrow (.var "res" (.sum .unit .unit)))) [(.unit, rg2_Ω₁_b)] :=
  SymEvalStmtGen.assign (u := 1) (EvalRvalGen.sharedBorrow rfl (ResolvePlaceGen.base rfl) rfl rfl (SharedLoanStepGen.fresh (fun _ _ h => by cases h) rfl) rfl trivial)
    (UpdatePlaceGen.mk rfl (ResolvePlaceGen.base rfl) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) (sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl) rfl

def rg2_Ω₂_n : GState := (rg2_Ω₁_b.updateHole? (.inVar (.var "r_res") .hole) (.bot (.ref 9 (.sum .unit .unit)))).getD rg2_Ω₁_b
def rg2_Ω₂_abs : GState := rg2_Ω₂_n.pushAbsList [rg2_call2_abs9, rg2_call2_abs10, rg2_call2_abs11]
def rg2_Ω₂_u : GState := (rg2_Ω₂_abs.updateHole? (.inVar (.var "ret") .hole) (.sym 5 .bool)).getD rg2_Ω₂_abs
def rg2_Ω₂ : GState := rg2_Ω₂_u.setIdent (.unnamed 2) (.bot .bool)
def rg2_Ω₂_e6 : GState := (rg2_Ω₂.removeAbs 6).setIdent (.unnamed 3) (.borrowShr 0 (.sum .unit .unit))
def rg2_Ω₂_e7 : GState := rg2_Ω₂_e6.removeAbs 7
def rg2_Ω₂_e8 : GState := rg2_Ω₂_e7.removeAbs 8
def rg2_Ω₂_esb : GState := (rg2_Ω₂_e8.updateHole? (.inVar (.unnamed 3) .hole) (.bot (GVal.borrowShr 0 (.sum .unit .unit)).ty)).getD rg2_Ω₂_e8
def rg2_Ω_exit : GState := (rg2_Ω₂_esb.updateHole? (.inVar (.var "res") .hole) (.sym 4 (.sum .unit .unit))).getD rg2_Ω₂_esb
def rg2_reorg_end678 : ReorgGen runGuarded2GenDecl.tyParams rg2_Ω₂ rg2_Ω_exit :=
  .trans (ReorgGen.endAbstraction (Ω := rg2_Ω₂) (A := rg2_call2_abs9) (rels := [(3, .borrowShr 0 (.sum .unit .unit))])
      rfl rfl rfl (by intro C hC; revert C hC; decide) (by intro C hC _; revert C hC; decide) (.sharedBorrow rfl (.nil _)) rfl (by unfold GState.UniqueAbsAt; decide))
    (.trans (ReorgGen.endAbstraction (Ω := rg2_Ω₂_e6) (A := rg2_call2_abs10) (rels := [])
        rfl rfl rfl (by intro C hC; revert C hC; decide) (by intro C hC _; revert C hC; decide) (.nil _) rfl (by unfold GState.UniqueAbsAt; decide))
      (.trans (ReorgGen.endAbstraction (Ω := rg2_Ω₂_e7) (A := rg2_call2_abs11) (rels := [])
          rfl rfl rfl (by intro C hC; revert C hC; decide) (by intro C hC _; revert C hC; decide) (.nil _) rfl (by unfold GState.UniqueAbsAt; decide))
        (.trans (ReorgGen.endShrBorrow (h := .inVar (.unnamed 3) .hole) (h_loan := .inVar (.var "res") .hole)
            (ℓ := 0) (v := .borrowShr 0 (.sum .unit .unit)) (v' := .sym 4 (.sum .unit .unit)) rfl ⟨.sum .unit .unit, .inl rfl⟩ rfl rfl rfl rfl)
          (ReorgGen.endSharedLoan (h := .inVar (.var "res") .hole) (ℓ := 0) (v := .sym 4 (.sum .unit .unit))
            rfl (by decide) rfl (fun h => by cases h) (fun h => by cases h) trivial))))

def rg2_step2 : SymEvalStmtGen runGuarded2GenDecl.tyParams [] gPanicUnwindExternSigs
    rg2_Ω₁_b (.call (.var "ret" .bool) "result_is_ok_ref" [.move (.var "r_res" (.ref 9 (.sum .unit .unit)))]) [(.unit, rg2_Ω₂)] := by
  have hres : EvalOpGen runGuarded2GenDecl.tyParams rg2_Ω₁_b (.move (.var "r_res" (.ref 9 (.sum .unit .unit)))) (.borrowShr 0 (.sum .unit .unit)) rg2_Ω₂_n :=
    EvalOpGen.move rfl (ResolvePlaceGen.base rfl) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide))
  have hwt : WellTypedArgsGen runGuarded2GenDecl.tyParams rg2_Ω₂_n [9, 10, 11] [.borrowShr 0 (.sum .unit .unit)] [.ref 9 (.sum .unit .unit)] :=
    WellTypedArgsGen.cons (.shared (by decide) rfl (h_loan := .inVar (.var "res") .hole) rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl) .nil
  let A_in_v : LLBC.RegionVar → List GVal := fun r => if r == 9 then [.borrowShr 0 (.sum .unit .unit)] else []
  have hin : ∀ ρ ∈ ([9] : List LLBC.RegionVar) ++ implicitRegsGen runGuarded2GenDecl.tyParams,
      Nonempty (ProjInputsGen runGuarded2GenDecl.tyParams ρ [.borrowShr 0 (.sum .unit .unit)] [.ref 9 (.sum .unit .unit)] (A_in_v ρ) [] []) := by
    intro ρ hρ; have hρ' : ρ = 9 ∨ ρ = 10 ∨ ρ = 11 := by simpa [implicitRegsGen, runGuarded2GenDecl] using hρ
    rcases hρ' with rfl | rfl | rfl; · exact ⟨ProjInputsGen.cons (.shared rfl) .nil⟩
    · exact ⟨ProjInputsGen.cons (.ignore (by decide)) .nil⟩
    · exact ⟨ProjInputsGen.cons (.ignore (by decide)) .nil⟩
  have hout : ProjOutputGen runGuarded2GenDecl.tyParams rg2_Ω₂_n .bool (.sym 5 .bool) (fun _ => ([], [])) (fun _ => []) (fun _ => []) :=
    ProjOutputGen.symbolic rfl (by unfold GState.FreshSym; decide)
  have hinst : GInstSig runGuarded2GenDecl.tyParams gResultIsOkRefSig (fun _ => .unit) id
      rg2_Ω₂_n [.borrowShr 0 (.sum .unit .unit)] (.sym 5 .bool) [rg2_call2_abs9, rg2_call2_abs10, rg2_call2_abs11] rg2_Ω₂_abs :=
    GInstSig.mk (absIds := [6]) (pipeIds := []) (mainImpIds := [7, 8]) (staticId := 100) (hstaticId := ⟨by decide, by unfold GState.FreshAbsId GState.hasAbsId; decide⟩)
      (A_in_vals := A_in_v) (A_in_projs := fun _ => []) (P_in := fun _ => []) rfl rfl (by decide) rfl rfl rfl (by decide)
      (fun id hm => by simp at hm; rcases hm with rfl | rfl | rfl <;> rfl) hwt hin hout
      (fun v hv ℓ hc => by simp only [List.mem_singleton] at hv; subst hv; simp only [GVal.containsBorrowShrRes, beq_iff_eq] at hc; subst hc; exact ⟨.inVar (.var "res") .hole, .sym 4 (.sum .unit .unit), rfl⟩)
      (fun v hv _ h => by simp [GVal.containsLoan, GAbsMap.containsLoan] at h)
      (sizeEqBool_of_eqUpToRegions (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
  have hupd : UpdatePlaceGen rg2_Ω₂_abs (.var "ret" .bool) (.sym 5 .bool) (.bot .bool) rg2_Ω₂_u :=
    UpdatePlaceGen.mk rfl (ResolvePlaceGen.base rfl) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) (sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl
  exact SymEvalStmtGen.callSymbolic (sig := gResultIsOkRefSig) (tyInst := fun _ => .unit) (regMap := id) (u := 2)
    rfl (Or.inl (by decide)) rfl (by decide) (fun tp htp _ r hr => by simp [runGuarded2GenDecl] at htp; rcases htp with rfl | rfl <;> cases hr <;> decide)
    (validTyInstGen_of_bool (by decide)) (fun _ h => by simp [gResultIsOkRefSig, GTy.allExplicitRegions] at h) (EvalArgsGen.cons hres (.nil _)) hinst hupd rfl

def rg2_eval : SymEvalStmtGen runGuarded2GenDecl.tyParams [] gPanicUnwindExternSigs rg2_Ω₀ runGuarded2GenDecl.body [(.ret, rg2_Ω_exit)] :=
  .seq rg2_step1 (.consUnit (.seq rg2_step_bor (.consUnit (.seq rg2_step2 (.consUnit (.reorg rg2_reorg_end678 (.ret rg2_Ω_exit)) (.nil .ret))) (.nil _))) (.nil _))
def rg2_final_abs10 : GRegionAbs := { absId := 2, regions := [10], projs := [.projBorrows 2 (.tvar 0) [10]], isImplicit := true }
def rg2_final_abs11 : GRegionAbs := { absId := 3, regions := [11], projs := [.projBorrows 3 (.tvar 1) [11]], isImplicit := true }
def rg2_A_sig : List GRegionAbs := buildGenAbsList runGuarded2GenDecl [] [0, 1] [2, 3] (fun _ => ([], [])) (fun _ => []) rg2_M_ext
def rg2FinalState : GState := ((((GState.mk [] [] 0 0 0).bindBotVars runGuarded2GenDecl.params).bindBotVars
  runGuarded2GenDecl.locals).setIdent (.var runGuarded2GenDecl.retVar) (.sym 6 .bool)).pushAbsList rg2_A_sig
def rg2_Ω_mv : GState := ((rg2_Ω_exit.updateHole? (.inVar (.var "res") .hole) (.bot (.sum .unit .unit))).getD rg2_Ω_exit).setIdent (.unnamed 4) (.sym 4 (.sum .unit .unit))
def rg2_Ω_er0 : GState := rg2_Ω_mv.eraseIdent (.unnamed 0)
def rg2_Ω_er1 : GState := rg2_Ω_er0.eraseIdent (.unnamed 1)
def rg2_Ω_er2 : GState := rg2_Ω_er1.eraseIdent (.unnamed 2)
def rg2_Ω_er3 : GState := rg2_Ω_er2.eraseIdent (.unnamed 3)
def rg2_Ω_er : GState := rg2_Ω_er3.eraseIdent (.unnamed 4)
def rg2_Ω_m1 : GState := ((rg2_Ω_er.removeAbs 2).removeAbs 4).pushAbs rg2_final_abs10
def rg2_Ω_m2 : GState := ((rg2_Ω_m1.removeAbs 3).removeAbs 5).pushAbs rg2_final_abs11
def rg2_rel_final : StateRelGen runGuarded2GenDecl.tyParams rg2_Ω_exit rg2FinalState := by
  have hmv : StateRelGen runGuarded2GenDecl.tyParams rg2_Ω_exit rg2_Ω_mv :=
    .moveValue (h := .inVar (.var "res") .hole) (v := .sym 4 (.sum .unit .unit)) (u := 4) (τ := .sum .unit .unit) rfl rfl rfl rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl (by decide)
  have hu0 : StateRelGen runGuarded2GenDecl.tyParams rg2_Ω_mv rg2_Ω_er0 := .toAbs (u := 0) (v := .bot (.sum .unit .unit)) (As := []) rfl (.empty rfl) (by decide) (fun _ h => by cases h)
  have hu1 : StateRelGen runGuarded2GenDecl.tyParams rg2_Ω_er0 rg2_Ω_er1 := .toAbs (u := 1) (v := .bot (.ref 9 (.sum .unit .unit))) (As := []) rfl (.empty rfl) (by decide) (fun _ h => by cases h)
  have hu2 : StateRelGen runGuarded2GenDecl.tyParams rg2_Ω_er1 rg2_Ω_er2 := .toAbs (u := 2) (v := .bot .bool) (As := []) rfl (.empty rfl) (by decide) (fun _ h => by cases h)
  have hu3 : StateRelGen runGuarded2GenDecl.tyParams rg2_Ω_er2 rg2_Ω_er3 := .toAbs (u := 3) (v := .bot (GVal.borrowShr 0 (.sum .unit .unit)).ty) (As := []) rfl (.empty rfl) (by decide) (fun _ h => by cases h)
  have hu4 : StateRelGen runGuarded2GenDecl.tyParams rg2_Ω_er3 rg2_Ω_er := .toAbs (u := 4) (v := .sym 4 (.sum .unit .unit)) (As := []) rfl (.empty rfl) (by decide) (fun _ h => by cases h)
  have hm1 : StateRelGen runGuarded2GenDecl.tyParams rg2_Ω_er rg2_Ω_m1 := by
    refine StateRelGen.mergeAbs (A₀ := rg2_init_abs10) (A₁ := rg2_call1_abs10) (A := rg2_final_abs10)
      rfl rfl (by decide) ?_ (by unfold GState.UniqueAbsAt; decide) (by unfold GState.UniqueAbsAt; decide)
      (by unfold GState.FreshAbsId GState.hasAbsId; decide) (fun _ hc => by cases hc) (fun _ hc => by cases hc) (fun _ hc _ => by cases hc)
      ?_ ?_ (by decide) rfl rfl (by intro C hC _ _; revert C hC; decide)
      (fun _ _ _ _ h => by rcases h with h | h <;> cases h) (fun _ _ _ _ h => by rcases h with h | h <;> cases h) (by decide) (by decide) rfl rfl
    · exact MergeAbsGen.projCancel (pre₀ := [.projBorrows 2 (.tvar 0) [10]]) (suf₀ := []) (pre₁ := []) (suf₁ := [])
        rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl rfl (MergeAbsGen.union _ _ 2 ⟨(fun h => by cases h), (fun h => by cases h)⟩ ⟨rfl, rfl⟩)
    · intro σ τ₀ τ₁ R₀ R₁ hp₀ hp₁; simp only [rg2_init_abs10, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp₀
      simp only [rg2_call1_abs10, List.mem_singleton] at hp₁; rcases hp₀ with hp₀ | hp₀ <;> cases hp₀; cases hp₁; decide
    · intro p hp q hq; revert p hp q hq; decide
  have hm2 : StateRelGen runGuarded2GenDecl.tyParams rg2_Ω_m1 rg2_Ω_m2 := by
    refine StateRelGen.mergeAbs (A₀ := rg2_init_abs11) (A₁ := rg2_call1_abs11) (A := rg2_final_abs11)
      rfl rfl (by decide) ?_ (by unfold GState.UniqueAbsAt; decide) (by unfold GState.UniqueAbsAt; decide)
      (by unfold GState.FreshAbsId GState.hasAbsId; decide) (fun _ hc => by cases hc) (fun _ hc => by cases hc) (fun _ hc _ => by cases hc)
      ?_ ?_ (by decide) rfl rfl (by intro C hC _ _; revert C hC; decide)
      (fun _ _ _ _ h => by rcases h with h | h <;> cases h) (fun _ _ _ _ h => by rcases h with h | h <;> cases h) (by decide) (by decide) rfl rfl
    · exact MergeAbsGen.projCancel (pre₀ := [.projBorrows 3 (.tvar 1) [11]]) (suf₀ := []) (pre₁ := []) (suf₁ := [])
        rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl rfl (MergeAbsGen.union _ _ 3 ⟨(fun h => by cases h), (fun h => by cases h)⟩ ⟨rfl, rfl⟩)
    · intro σ τ₀ τ₁ R₀ R₁ hp₀ hp₁; simp only [rg2_init_abs11, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp₀
      simp only [rg2_call1_abs11, List.mem_singleton] at hp₁; rcases hp₀ with hp₀ | hp₀ <;> cases hp₀; cases hp₁; decide
    · intro p hp q hq; revert p hp q hq; decide
  have hsym : StateRelGen runGuarded2GenDecl.tyParams rg2_Ω_m2 rg2FinalState :=
    .toSymbolic (h := .inVar (.var "ret") .hole) (v := .sym 5 .bool) (σ := 6) (τ := .bool) rfl rfl rfl (by unfold GState.FreshSym; decide) rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl trivial
  exact .trans hmv (.trans hu0 (.trans hu1 (.trans hu2 (.trans hu3 (.trans hu4 (.trans hm1 (.trans hm2 hsym)))))))

def rg2Final : FinalSymGen runGuarded2GenDecl [] rg2_A_ext rg2_P_ext rg2_M_ext rg2_Ω₀ rg2_Ω_exit rg2FinalState :=
  FinalSymGen.mk (pipeIds := [0, 1]) (mainImpIds := [2, 3]) (staticId := 100) (A_out := fun _ => ([], [])) (P_out := fun _ => [])
    (M_out := fun _ => []) (impLinks := fun _ => []) (v_out := .sym 6 .bool) (A_sig := rg2_A_sig) rfl rfl (by decide)
    (fun _ _ hne => by simp [runGuarded2GenDecl, GFunDecl.outerRegionsOfImplicit, GTy.collectOuterOfImplicit] at hne)
    (ProjOutputGen.symbolic rfl (by unfold GState.FreshSym; decide)) (ProjOutputGen.symbolic rfl (by unfold GState.FreshSym; decide))
    (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl rg2_rel_final
def rg2FinalHint (Ω' : GState) : Option (PSigma fun Ω₁ => FinalSymGen runGuarded2GenDecl [] rg2_A_ext rg2_P_ext rg2_M_ext rg2_Ω₀ Ω' Ω₁) :=
  if h : Ω' = rg2_Ω_exit then some (h ▸ ⟨rg2FinalState, rg2Final⟩) else none
@[simp] theorem rg2FinalHint_exit : rg2FinalHint rg2_Ω_exit = some ⟨rg2FinalState, rg2Final⟩ := by simp only [rg2FinalHint, dite_true]
def runGuarded2GenDeriv : GenDeriv [] gPanicUnwindExternSigs runGuarded2GenDecl :=
  GenDeriv.mk rg2_init rg2_eval fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact Or.inr ⟨rg2FinalState, rfl, ⟨rg2Final⟩⟩
theorem runGuarded2_borrowChecksGen : BorrowChecksGen [] gPanicUnwindExternSigs runGuarded2GenDecl := ⟨runGuarded2GenDeriv⟩

/-! ### 2.3 `run_guarded_mut<'0, T>(env: &'0 mut T) -> Bool` (`runGuardedMutGenDeriv`) -/

private def clearUnnamed {tps : List TyParamDecl} {Ω : GState} (u : LLBCSharp.Unnamed) (v : GVal)
    (hlook : Ω.lookupIdent? (.unnamed u) = some v) (hp : v.hasNoLoansOrBorrows tps = true) :
    StateRelGen tps Ω (Ω.eraseIdent (.unnamed u)) := by
  simpa [GState.pushAbsList] using StateRelGen.toAbs (tps := tps) (Ω_l := Ω) (u := u) (v := v) (As := [])
    hlook (.empty hp) (by decide) (fun _ hm => by cases hm)
private def clearPlainVar {tps : List TyParamDecl} {Ω Ω₁ : GState} (x : LLBC.Var) (v : GVal) (τ : GTy) (u : LLBCSharp.Unnamed)
    (hlook : Ω.lookupHole? (.inVar (.var x) .hole) = some v) (hno : v.hasOuterLoan = false) (hnb : v.isBot = false)
    (hp : v.hasNoLoansOrBorrows tps = true) (hupd : Ω.updateHole? (.inVar (.var x) .hole) (.bot τ) = some Ω₁)
    (hf : Ω₁.lookupIdent? (.unnamed u) = none) (hsz : sizeEqBool v.ty τ = true) (hty : v.ty.eqUpToRegions τ = true)
    (hset : (Ω₁.setIdent (.unnamed u) v).lookupIdent? (.unnamed u) = some v) :
    StateRelGen tps Ω ((Ω₁.setIdent (.unnamed u) v).eraseIdent (.unnamed u)) :=
  .trans (.moveValue hlook hno rfl rfl hupd hf hsz hnb hty) (clearUnnamed u v hset hp)

def rgm_A_ext : LLBC.RegionVar → List GVal × List GAbsProj := fun r => (if r == 0 then [.borrowMut 0 (.ignored (.tvar 0))] else [], [])
def rgm_P_ext : LLBC.RegionVar → List GAbsProj := fun _ => []
def rgm_M_ext : LLBC.RegionVar → List GAbsProj := fun _ => []
private def rgm_A_out0 : LLBC.RegionVar → List GVal × List GAbsProj := fun r => (if r == 0 then [.loanMut 1 (.tvar 0)] else [], [])
private def rgm_abs_in : List GRegionAbs :=
  buildGenAbsList runGuardedMutGenDecl [0] [] [] (fun r => ((rgm_A_ext r).1 ++ (rgm_A_out0 r).1, [])) (fun _ => []) (fun _ => [])
def rgm_Ω₀ : GState := ((((GState.mk [] [] 0 0 0).bindVars [("env", .borrowMut 1 (.sym 0 (.tvar 0)))]).bindBotVars
  runGuardedMutGenDecl.locals).setIdent (.var runGuardedMutGenDecl.retVar) (.bot runGuardedMutGenDecl.retTy)).pushAbsList rgm_abs_in

def rgm_init : InitSymGen runGuardedMutGenDecl [0] rgm_A_ext rgm_P_ext rgm_M_ext [.borrowMut 1 (.sym 0 (.tvar 0))] rgm_Ω₀ := by
  have he0 : InitExternGen runGuardedMutGenDecl.tyParams (GState.mk [] [] 0 0 0) (.refMut 0 (.tvar 0)) rgm_A_ext rgm_P_ext rgm_M_ext :=
    InitExternGen.mutPlain (ℓ := 0) rfl rfl
  have ho0 : ProjOutputGen runGuardedMutGenDecl.tyParams (GState.mk [] [] 0 0 0) (.refMut 0 (.tvar 0))
      (.borrowMut 1 (.sym 0 (.tvar 0))) rgm_A_out0 (fun _ => []) (fun _ => []) := ProjOutputGen.mutPlain (σ := 0) (ℓ := 1) rfl rfl rfl
  refine InitSymGen.mk (pipeIds := []) (mainImpIds := []) (staticId := 100) (A_out := rgm_A_out0) (P_out := fun _ => [])
    (M_out := fun _ => []) (A_in := rgm_abs_in) rfl rfl rfl (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ rfl rfl
  · exact initExternList_cast (by funext r; by_cases hr : r = 0 <;> simp [rgm_A_ext, hr]) (by funext r; rfl) (by funext r; rfl)
      (InitExternGenList.cons he0 .nil (fun ℓ _ => not_containsLoan_empty ℓ) (fun σ _ => not_containsSym_empty σ))
  · exact projOutputList_cast (by funext r; by_cases hr : r = 0 <;> simp [rgm_A_out0, hr]) (by funext r; rfl) (by funext r; rfl)
      (ProjOutputGenList.cons ho0 .nil ⟨fun ℓ _ => ⟨rfl, not_containsLoan_empty ℓ⟩, fun σ _ => ⟨rfl, not_containsSym_empty σ⟩⟩)
  · intro ℓ ⟨r, hr⟩
    have hℓ : ℓ = 0 := by by_cases h0 : r = 0 <;> simp [rgm_A_ext, rgm_P_ext, rgm_M_ext, h0, GVal.containsLoan] at hr; exact hr
    subst hℓ; refine ⟨rfl, fun ⟨r', hr'⟩ => ?_⟩; by_cases h0 : r' = 0 <;> simp [rgm_A_out0, h0, GVal.containsLoan] at hr'
  · intro σ ⟨r, hr⟩; by_cases h0 : r = 0 <;> simp [rgm_A_ext, rgm_P_ext, rgm_M_ext, h0, GVal.containsSym] at hr

def rgm_call1_abs : GRegionAbs := { absId := 1, regions := [0], vals := [.borrowMut 1 (.ignored (.tvar 0))] }
def rgm_Ω₁_n : GState := (rgm_Ω₀.updateHole? (.inVar (.var "env") .hole) (.bot (.refMut 0 (.tvar 0)))).getD rgm_Ω₀
def rgm_Ω₁_abs : GState := rgm_Ω₁_n.pushAbsList [rgm_call1_abs]
def rgm_Ω₁_u : GState := (rgm_Ω₁_abs.updateHole? (.inVar (.var "res") .hole) (.sym 1 (.sum .unit .unit))).getD rgm_Ω₁_abs
def rgm_Ω₁ : GState := rgm_Ω₁_u.setIdent (.unnamed 0) (.bot (.sum .unit .unit))
def rgm_step1 : SymEvalStmtGen runGuardedMutGenDecl.tyParams [] gPanicUnwindExternSigs
    rgm_Ω₀ (.call (.var "res" (.sum .unit .unit)) "catch_unwind_mut" [.move (.var "env" (.refMut 0 (.tvar 0)))]) [(.unit, rgm_Ω₁)] := by
  have henv : EvalOpGen runGuardedMutGenDecl.tyParams rgm_Ω₀ (.move (.var "env" (.refMut 0 (.tvar 0)))) (.borrowMut 1 (.sym 0 (.tvar 0))) rgm_Ω₁_n :=
    EvalOpGen.move rfl (ResolvePlaceGen.base rfl) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide))
  have hwt : WellTypedArgsGen runGuardedMutGenDecl.tyParams rgm_Ω₁_n [0] [.borrowMut 1 (.sym 0 (.tvar 0))] [.refMut 0 (.tvar 0)] :=
    WellTypedArgsGen.cons (.mutPlain (by decide) rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl) .nil
  let A_in_v : LLBC.RegionVar → List GVal := fun r => if r == 0 then [.borrowMut 1 (.ignored (.tvar 0))] else []
  have hin : ∀ ρ ∈ [0], Nonempty (ProjInputsGen runGuardedMutGenDecl.tyParams ρ [.borrowMut 1 (.sym 0 (.tvar 0))] [.refMut 0 (.tvar 0)] (A_in_v ρ) [] []) := by
    intro ρ hρ; simp at hρ; subst hρ; exact ⟨ProjInputsGen.cons (.mutPlain rfl rfl) .nil⟩
  have hout : ProjOutputGen runGuardedMutGenDecl.tyParams rgm_Ω₁_n (.sum .unit .unit) (.sym 1 (.sum .unit .unit)) (fun _ => ([], [])) (fun _ => []) (fun _ => []) :=
    ProjOutputGen.symbolic rfl (by unfold GState.FreshSym; decide)
  have hinst : GInstSig runGuardedMutGenDecl.tyParams gCatchUnwindMutSig rg_tyInst_cu id
      rgm_Ω₁_n [.borrowMut 1 (.sym 0 (.tvar 0))] (.sym 1 (.sum .unit .unit)) [rgm_call1_abs] rgm_Ω₁_abs :=
    GInstSig.mk (absIds := [1]) (pipeIds := []) (mainImpIds := []) (staticId := 100) (hstaticId := ⟨by decide, by unfold GState.FreshAbsId GState.hasAbsId; decide⟩)
      (A_in_vals := A_in_v) (A_in_projs := fun _ => []) (P_in := fun _ => []) rfl rfl (by decide) rfl rfl rfl (by decide)
      (fun id hm => by simp at hm; subst hm; rfl) hwt hin hout (fun v hv _ hc => by simp at hv; subst hv; cases hc)
      (fun v hv _ hc => by simp at hv; subst hv; rcases hc with hc | hc; simp [GVal.containsLoan] at hc; exact absurd hc (not_containsLoan_empty _))
      (sizeEqBool_of_eqUpToRegions (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
  have hupd : UpdatePlaceGen rgm_Ω₁_abs (.var "res" (.sum .unit .unit)) (.sym 1 (.sum .unit .unit)) (.bot (.sum .unit .unit)) rgm_Ω₁_u :=
    UpdatePlaceGen.mk rfl (ResolvePlaceGen.base rfl) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) (sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl
  exact SymEvalStmtGen.callSymbolic (sig := gCatchUnwindMutSig) (tyInst := rg_tyInst_cu) (regMap := id) (u := 0)
    rfl (Or.inl (by decide)) rfl (by decide) (fun tp htp hnb => by simp [runGuardedMutGenDecl] at htp; subst htp; cases hnb)
    (validTyInstGen_of_bool (by decide)) (fun _ h => by simp [gCatchUnwindMutSig, GTy.allExplicitRegions] at h) (EvalArgsGen.cons henv (.nil _)) hinst hupd rfl

def rgm_Ω₁_a : GState := (rgm_Ω₁.removeAbs 1).setIdent (.unnamed 1) (.borrowMut 1 (.sym 2 (.tvar 0)))
def rgm_Ω₁_b0 : GState := (rgm_Ω₁_a.updateHole? (.inVar (.unnamed 1) .hole) (.bot (.refMut 0 (.tvar 0)))).getD rgm_Ω₁_a
def rgm_Ω₁_b : GState := (rgm_Ω₁_b0.updateHole? (.inAbs 0 1 .hole) (.sym 2 (.tvar 0))).getD rgm_Ω₁_b0
def rgm_reorg1 : ReorgGen runGuardedMutGenDecl.tyParams rgm_Ω₁ rgm_Ω₁_b :=
  .trans (ReorgGen.endAbstraction (Ω := rgm_Ω₁) (A := rgm_call1_abs) (rels := [(1, .borrowMut 1 (.sym 2 (.tvar 0)))])
      rfl rfl rfl (by intro C hC; revert C hC; decide) (by intro C hC _; revert C hC; decide)
      (ReleaseAbsValsGen.mutBorrow (u := 1) (σ := 2) (τ := .tvar 0) rfl (by unfold GState.FreshSym; decide) rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl rfl (.nil _))
      rfl (by unfold GState.UniqueAbsAt; decide))
    (ReorgGen.endMutBorrow (h_loan := .inAbs 0 1 .hole) (h_borrow := .inVar (.unnamed 1) .hole)
      rfl rfl rfl rfl rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) (by decide)
      (fun _ => ⟨rfl, rfl⟩) (fun _ => rfl) (by dsimp [GHole.UniqueAbsIn, GHole.absId?]; unfold GState.UniqueAbsAt; decide)
      (by intro B hB p hp; revert B hB p hp; decide))

def rgm_Ω₂_n : GState := (rgm_Ω₁_b.updateHole? (.inVar (.var "res") .hole) (.bot (.sum .unit .unit))).getD rgm_Ω₁_b
def rgm_Ω₂_abs : GState := rgm_Ω₂_n.pushAbsList []
def rgm_Ω₂_u : GState := (rgm_Ω₂_abs.updateHole? (.inVar (.var "ret") .hole) (.sym 3 .bool)).getD rgm_Ω₂_abs
def rgm_Ω_exit : GState := rgm_Ω₂_u.setIdent (.unnamed 2) (.bot .bool)
def rgm_step2 : SymEvalStmtGen runGuardedMutGenDecl.tyParams [] gPanicUnwindExternSigs
    rgm_Ω₁_b (.call (.var "ret" .bool) "result_is_ok" [.move (.var "res" (.sum .unit .unit))]) [(.unit, rgm_Ω_exit)] := by
  have hres : EvalOpGen runGuardedMutGenDecl.tyParams rgm_Ω₁_b (.move (.var "res" (.sum .unit .unit))) (.sym 1 (.sum .unit .unit)) rgm_Ω₂_n :=
    EvalOpGen.move rfl (ResolvePlaceGen.base rfl) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide))
  have hwt : WellTypedArgsGen runGuardedMutGenDecl.tyParams rgm_Ω₂_n [] [.sym 1 (.sum .unit .unit)] [.sum .unit .unit] :=
    WellTypedArgsGen.cons (.symbolic rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl) .nil
  have hout : ProjOutputGen runGuardedMutGenDecl.tyParams rgm_Ω₂_n .bool (.sym 3 .bool) (fun _ => ([], [])) (fun _ => []) (fun _ => []) :=
    ProjOutputGen.symbolic rfl (by unfold GState.FreshSym; decide)
  have hinst : GInstSig runGuardedMutGenDecl.tyParams gResultIsOkSig (fun _ => .unit) id rgm_Ω₂_n [.sym 1 (.sum .unit .unit)] (.sym 3 .bool) [] rgm_Ω₂_abs :=
    GInstSig.mk (absIds := []) (pipeIds := []) (mainImpIds := []) (staticId := 100) (hstaticId := ⟨by decide, by unfold GState.FreshAbsId GState.hasAbsId; decide⟩)
      (A_in_vals := fun _ => []) (A_in_projs := fun _ => []) (P_in := fun _ => []) rfl rfl (by decide) rfl rfl rfl (by decide)
      (fun _ h => by cases h) hwt (fun _ h => by cases h) hout
      (fun v hv _ hc => by simp at hv; subst hv; cases hc) (fun v hv _ _ => by simp at hv; subst hv; rfl)
      (sizeEqBool_of_eqUpToRegions (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
  have hupd : UpdatePlaceGen rgm_Ω₂_abs (.var "ret" .bool) (.sym 3 .bool) (.bot .bool) rgm_Ω₂_u :=
    UpdatePlaceGen.mk rfl (ResolvePlaceGen.base rfl) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) (sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl
  exact SymEvalStmtGen.callSymbolic (sig := gResultIsOkSig) (tyInst := fun _ => .unit) (regMap := id) (u := 2)
    rfl (Or.inl (by decide)) rfl (by decide) (fun tp htp hnb => by simp [runGuardedMutGenDecl] at htp; subst htp; cases hnb)
    (validTyInstGen_of_bool (by decide)) (fun _ h => by simp [gResultIsOkSig, GTy.allExplicitRegions] at h) (EvalArgsGen.cons hres (.nil _)) hinst hupd rfl

def rgm_eval : SymEvalStmtGen runGuardedMutGenDecl.tyParams [] gPanicUnwindExternSigs rgm_Ω₀ runGuardedMutGenDecl.body [(.ret, rgm_Ω_exit)] :=
  .seq rgm_step1 (.consUnit (.reorg rgm_reorg1 (.seq rgm_step2 (.consUnit (.ret rgm_Ω_exit) (.nil .ret)))) (.nil _))
def rgm_A_sig : List GRegionAbs := buildGenAbsList runGuardedMutGenDecl [0] [] [] rgm_A_ext (fun _ => []) (fun _ => [])
def rgmFinalState : GState := ((((GState.mk [] [] 0 0 0).bindBotVars runGuardedMutGenDecl.params).bindBotVars
  runGuardedMutGenDecl.locals).setIdent (.var runGuardedMutGenDecl.retVar) (.sym 4 .bool)).pushAbsList rgm_A_sig
def rgm_rel_final : StateRelGen runGuardedMutGenDecl.tyParams rgm_Ω_exit rgmFinalState := by
  have hu0 := clearUnnamed (tps := runGuardedMutGenDecl.tyParams) (Ω := rgm_Ω_exit) 0 (.bot (.sum .unit .unit)) rfl rfl
  let Ωa := rgm_Ω_exit.eraseIdent (.unnamed 0)
  have hu1 := clearUnnamed (tps := runGuardedMutGenDecl.tyParams) (Ω := Ωa) 1 (.bot (.refMut 0 (.tvar 0))) rfl rfl
  let Ωb := Ωa.eraseIdent (.unnamed 1)
  have hu2 := clearUnnamed (tps := runGuardedMutGenDecl.tyParams) (Ω := Ωb) 2 (.bot .bool) rfl rfl
  let Ωc := Ωb.eraseIdent (.unnamed 2)
  let Ac0 : GRegionAbs := { absId := 0, regions := [0], vals := [.borrowMut 0 (.ignored (.tvar 0)), .sym 2 (.tvar 0)] }
  have hcl : StateRelGen runGuardedMutGenDecl.tyParams Ωc (Ωc.updateAbsVals 0 ([.borrowMut 0 (.ignored (.tvar 0))] ++ [])) :=
    .absClearValue (Ω_l := Ωc) (A := Ac0) (v := .sym 2 (.tvar 0)) (pre := [.borrowMut 0 (.ignored (.tvar 0))]) (suf := []) rfl rfl rfl (by unfold GState.UniqueAbsAt; decide)
  let Ωd := Ωc.updateAbsVals 0 [.borrowMut 0 (.ignored (.tvar 0))]
  have hsym : StateRelGen runGuardedMutGenDecl.tyParams Ωd rgmFinalState :=
    .toSymbolic (h := .inVar (.var "ret") .hole) (v := .sym 3 .bool) (σ := 4) (τ := .bool)
      rfl rfl rfl (by unfold GState.FreshSym; decide) rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl trivial
  exact .trans hu0 (.trans hu1 (.trans hu2 (.trans hcl hsym)))
def rgmFinal : FinalSymGen runGuardedMutGenDecl [0] rgm_A_ext rgm_P_ext rgm_M_ext rgm_Ω₀ rgm_Ω_exit rgmFinalState :=
  FinalSymGen.mk (pipeIds := []) (mainImpIds := []) (staticId := 100) (A_out := fun _ => ([], [])) (P_out := fun _ => [])
    (M_out := fun _ => []) (impLinks := fun _ => []) (v_out := .sym 4 .bool) (A_sig := rgm_A_sig) rfl rfl (by decide) (fun _ hp => by cases hp)
    (ProjOutputGen.symbolic rfl (by unfold GState.FreshSym; decide)) (ProjOutputGen.symbolic rfl (by unfold GState.FreshSym; decide))
    (fun _ hp => by simp [runGuardedMutGenDecl, GFunDecl.implicitRegions] at hp) (fun _ _ => rfl) rfl rfl rgm_rel_final
def rgmFinalHint (Ω' : GState) : Option (PSigma fun Ω₁ => FinalSymGen runGuardedMutGenDecl [0] rgm_A_ext rgm_P_ext rgm_M_ext rgm_Ω₀ Ω' Ω₁) :=
  if h : Ω' = rgm_Ω_exit then some (h ▸ ⟨rgmFinalState, rgmFinal⟩) else none
@[simp] theorem rgmFinalHint_exit : rgmFinalHint rgm_Ω_exit = some ⟨rgmFinalState, rgmFinal⟩ := by simp only [rgmFinalHint, dite_true]
def runGuardedMutGenDeriv : GenDeriv [] gPanicUnwindExternSigs runGuardedMutGenDecl :=
  GenDeriv.mk rgm_init rgm_eval fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact Or.inr ⟨rgmFinalState, rfl, ⟨rgmFinal⟩⟩
theorem runGuardedMut_borrowChecksGen : BorrowChecksGen [] gPanicUnwindExternSigs runGuardedMutGenDecl := ⟨runGuardedMutGenDeriv⟩

/-! ### 2.4 `with_cleanup_unwind<'0, T>(x: &'0 mut T) -> ()` (`withCleanupUnwindGenDeriv`) -/

def wcu_A_ext : LLBC.RegionVar → List GVal × List GAbsProj := fun r => (if r == 0 then [.borrowMut 0 (.ignored (.tvar 0))] else [], [])
def wcu_P_ext : LLBC.RegionVar → List GAbsProj := fun _ => []
def wcu_M_ext : LLBC.RegionVar → List GAbsProj := fun _ => []
private def wcu_A_out0 : LLBC.RegionVar → List GVal × List GAbsProj := fun r => (if r == 0 then [.loanMut 1 (.tvar 0)] else [], [])
private def wcu_abs_in : List GRegionAbs :=
  buildGenAbsList withCleanupUnwindGenDecl [0] [] [] (fun r => ((wcu_A_ext r).1 ++ (wcu_A_out0 r).1, [])) (fun _ => []) (fun _ => [])
def wcu_Ω₀ : GState := ((((GState.mk [] [] 0 0 0).bindVars [("x", .borrowMut 1 (.sym 0 (.tvar 0)))]).bindBotVars
  withCleanupUnwindGenDecl.locals).setIdent (.var withCleanupUnwindGenDecl.retVar) (.bot withCleanupUnwindGenDecl.retTy)).pushAbsList wcu_abs_in
def wcu_init : InitSymGen withCleanupUnwindGenDecl [0] wcu_A_ext wcu_P_ext wcu_M_ext [.borrowMut 1 (.sym 0 (.tvar 0))] wcu_Ω₀ := by
  have he0 : InitExternGen withCleanupUnwindGenDecl.tyParams (GState.mk [] [] 0 0 0) (.refMut 0 (.tvar 0)) wcu_A_ext wcu_P_ext wcu_M_ext :=
    InitExternGen.mutPlain (ℓ := 0) rfl rfl
  have ho0 : ProjOutputGen withCleanupUnwindGenDecl.tyParams (GState.mk [] [] 0 0 0) (.refMut 0 (.tvar 0))
      (.borrowMut 1 (.sym 0 (.tvar 0))) wcu_A_out0 (fun _ => []) (fun _ => []) := ProjOutputGen.mutPlain (σ := 0) (ℓ := 1) rfl rfl rfl
  refine InitSymGen.mk (pipeIds := []) (mainImpIds := []) (staticId := 100) (A_out := wcu_A_out0) (P_out := fun _ => [])
    (M_out := fun _ => []) (A_in := wcu_abs_in) rfl rfl rfl (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ rfl rfl
  · exact initExternList_cast (by funext r; by_cases hr : r = 0 <;> simp [wcu_A_ext, hr]) (by funext r; rfl) (by funext r; rfl)
      (InitExternGenList.cons he0 .nil (fun ℓ _ => not_containsLoan_empty ℓ) (fun σ _ => not_containsSym_empty σ))
  · exact projOutputList_cast (by funext r; by_cases hr : r = 0 <;> simp [wcu_A_out0, hr]) (by funext r; rfl) (by funext r; rfl)
      (ProjOutputGenList.cons ho0 .nil ⟨fun ℓ _ => ⟨rfl, not_containsLoan_empty ℓ⟩, fun σ _ => ⟨rfl, not_containsSym_empty σ⟩⟩)
  · intro ℓ ⟨r, hr⟩
    have hℓ : ℓ = 0 := by by_cases h0 : r = 0 <;> simp [wcu_A_ext, wcu_P_ext, wcu_M_ext, h0, GVal.containsLoan] at hr; exact hr
    subst hℓ; refine ⟨rfl, fun ⟨r', hr'⟩ => ?_⟩; by_cases h0 : r' = 0 <;> simp [wcu_A_out0, h0, GVal.containsLoan] at hr'
  · intro σ ⟨r, hr⟩; by_cases h0 : r = 0 <;> simp [wcu_A_ext, wcu_P_ext, wcu_M_ext, h0, GVal.containsSym] at hr

private abbrev wcu_rTy : GTy := .refMut 0 (.tvar 0)
def wcu_Ω₁_n : GState := (wcu_Ω₀.updateHole? (.inVar (.var "x") (.borrowMut 1 .hole)) (.loanMut 2 (.tvar 0))).getD wcu_Ω₀
def wcu_Ω₁_u : GState := (wcu_Ω₁_n.updateHole? (.inVar (.var "r1") .hole) (.borrowMut 2 (.sym 0 (.tvar 0)))).getD wcu_Ω₁_n
def wcu_Ω₁ : GState := wcu_Ω₁_u.setIdent (.unnamed 0) (.bot wcu_rTy)
def wcu_step1 : SymEvalStmtGen withCleanupUnwindGenDecl.tyParams [] gPanicUnwindExternSigs
    wcu_Ω₀ (.assign (.var "r1" wcu_rTy) (.mutBorrow (.deref (.var "x" wcu_rTy)))) [(.unit, wcu_Ω₁)] :=
  SymEvalStmtGen.assign
    (EvalRvalGen.mutBorrow (τ := .tvar 0) rfl (ResolvePlaceGen.derefMutBorrow (Or.inr rfl) (.sub (.base (by unfold GState.inDom; decide))) rfl)
      rfl rfl (by unfold GState.FreshLoan; decide) rfl (sizeEqBool_of_eqUpToRegions (by decide)) (by decide))
    (UpdatePlaceGen.mk rfl (ResolvePlaceGen.base rfl) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) (sizeEqBool_of_eqUpToRegions (by decide)) (by decide) (by decide)) rfl

def wcu_call1_abs : GRegionAbs := { absId := 1, regions := [0], vals := [.borrowMut 2 (.ignored (.tvar 0))] }
def wcu_clean_abs : GRegionAbs := { absId := 2, regions := [0], vals := [.borrowMut 1 (.ignored (.tvar 0))] }
def wcu_Ω₂_n : GState := (wcu_Ω₁.updateHole? (.inVar (.var "r1") .hole) (.bot wcu_rTy)).getD wcu_Ω₁
def wcu_Ω₂_abs : GState := wcu_Ω₂_n.pushAbsList [wcu_call1_abs]
def wcu_Ω₂_u : GState := (wcu_Ω₂_abs.updateHole? (.inVar (.var "u1") .hole) (.sym 1 .unit)).getD wcu_Ω₂_abs
def wcu_Ω₂_ok : GState := wcu_Ω₂_u.setIdent (.unnamed 1) (.bot .unit)
def wcu_Ω_p1 : GState := (wcu_Ω₂_abs.removeAbs 1).setIdent (.unnamed 1) (.borrowMut 2 (.sym 2 (.tvar 0)))
def wcu_Ω_p2_0 : GState := (wcu_Ω_p1.updateHole? (.inVar (.unnamed 1) .hole) (.bot wcu_rTy)).getD wcu_Ω_p1
def wcu_Ω_p2 : GState := (wcu_Ω_p2_0.updateHole? (.inVar (.var "x") (.borrowMut 1 .hole)) (.sym 2 (.tvar 0))).getD wcu_Ω_p2_0
def wcu_reorg_p1 : ReorgGen withCleanupUnwindGenDecl.tyParams wcu_Ω₂_abs wcu_Ω_p2 :=
  .trans (ReorgGen.endAbstraction (Ω := wcu_Ω₂_abs) (A := wcu_call1_abs) (rels := [(1, .borrowMut 2 (.sym 2 (.tvar 0)))])
      rfl rfl rfl (by intro C hC; revert C hC; decide) (by intro C hC _; revert C hC; decide)
      (ReleaseAbsValsGen.mutBorrow (u := 1) (σ := 2) (τ := .tvar 0) rfl (by unfold GState.FreshSym; decide) rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl rfl (.nil _))
      rfl (by unfold GState.UniqueAbsAt; decide))
    (ReorgGen.endMutBorrow (h_loan := .inVar (.var "x") (.borrowMut 1 .hole)) (h_borrow := .inVar (.unnamed 1) .hole)
      rfl rfl rfl rfl rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) (by decide)
      (fun h => by cases h) (fun h => by cases h) (by simp [GHole.UniqueAbsIn, GHole.absId?]) (by intro B hB p hp; revert B hB p hp; decide))

def wcu_Ω_p3_n : GState := (wcu_Ω_p2.updateHole? (.inVar (.var "x") .hole) (.bot wcu_rTy)).getD wcu_Ω_p2
def wcu_Ω_p3_abs : GState := wcu_Ω_p3_n.pushAbsList [wcu_clean_abs]
def wcu_Ω_p3_u : GState := (wcu_Ω_p3_abs.updateHole? (.inVar (.var "u2") .hole) (.sym 3 .unit)).getD wcu_Ω_p3_abs
def wcu_Ω_p3 : GState := wcu_Ω_p3_u.setIdent (.unnamed 2) (.bot .unit)
def wcu_Ω_p4 : GState := (wcu_Ω_p3.removeAbs 2).setIdent (.unnamed 3) (.borrowMut 1 (.sym 4 (.tvar 0)))
def wcu_Ω_p5_0 : GState := (wcu_Ω_p4.updateHole? (.inVar (.unnamed 3) .hole) (.bot wcu_rTy)).getD wcu_Ω_p4
def wcu_Ω_panic_exit : GState := (wcu_Ω_p5_0.updateHole? (.inAbs 0 1 .hole) (.sym 4 (.tvar 0))).getD wcu_Ω_p5_0
def wcu_reorg_p2 : ReorgGen withCleanupUnwindGenDecl.tyParams wcu_Ω_p3 wcu_Ω_panic_exit :=
  .trans (ReorgGen.endAbstraction (Ω := wcu_Ω_p3) (A := wcu_clean_abs) (rels := [(3, .borrowMut 1 (.sym 4 (.tvar 0)))])
      rfl rfl rfl (by intro C hC; revert C hC; decide) (by intro C hC _; revert C hC; decide)
      (ReleaseAbsValsGen.mutBorrow (u := 3) (σ := 4) (τ := .tvar 0) rfl (by unfold GState.FreshSym; decide) rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl rfl (.nil _))
      rfl (by unfold GState.UniqueAbsAt; decide))
    (ReorgGen.endMutBorrow (h_loan := .inAbs 0 1 .hole) (h_borrow := .inVar (.unnamed 3) .hole)
      rfl rfl rfl rfl rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) (by decide)
      (fun _ => ⟨rfl, rfl⟩) (fun _ => rfl) (by dsimp [GHole.UniqueAbsIn, GHole.absId?]; unfold GState.UniqueAbsAt; decide)
      (by intro B hB p hp; revert B hB p hp; decide))

def wcu_unw_eval : SymEvalStmtGen withCleanupUnwindGenDecl.tyParams [] gPanicUnwindExternSigs
    wcu_Ω₂_abs (.seq (.call (.var "u2" .unit) "cleanup_mut" [.move (.var "x" wcu_rTy)] .abort) .panic) [(.panic, wcu_Ω_panic_exit)] := by
  have hx : EvalOpGen withCleanupUnwindGenDecl.tyParams wcu_Ω_p2 (.move (.var "x" wcu_rTy)) (.borrowMut 1 (.sym 2 (.tvar 0))) wcu_Ω_p3_n :=
    EvalOpGen.move rfl (ResolvePlaceGen.base rfl) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide))
  have hwt : WellTypedArgsGen withCleanupUnwindGenDecl.tyParams wcu_Ω_p3_n [0] [.borrowMut 1 (.sym 2 (.tvar 0))] [wcu_rTy] :=
    WellTypedArgsGen.cons (.mutPlain (by decide) rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl) .nil
  let A_in_v : LLBC.RegionVar → List GVal := fun r => if r == 0 then [.borrowMut 1 (.ignored (.tvar 0))] else []
  have hin : ∀ ρ ∈ [0], Nonempty (ProjInputsGen withCleanupUnwindGenDecl.tyParams ρ [.borrowMut 1 (.sym 2 (.tvar 0))] [wcu_rTy] (A_in_v ρ) [] []) := by
    intro ρ hρ; simp at hρ; subst hρ; exact ⟨ProjInputsGen.cons (.mutPlain rfl rfl) .nil⟩
  have hout : ProjOutputGen withCleanupUnwindGenDecl.tyParams wcu_Ω_p3_n .unit (.sym 3 .unit) (fun _ => ([], [])) (fun _ => []) (fun _ => []) :=
    ProjOutputGen.symbolic rfl (by unfold GState.FreshSym; decide)
  have hinst : GInstSig withCleanupUnwindGenDecl.tyParams gCleanupMutSig (fun _ => .tvar 0) id
      wcu_Ω_p3_n [.borrowMut 1 (.sym 2 (.tvar 0))] (.sym 3 .unit) [wcu_clean_abs] wcu_Ω_p3_abs :=
    GInstSig.mk (absIds := [2]) (pipeIds := []) (mainImpIds := []) (staticId := 100) (hstaticId := ⟨by decide, by unfold GState.FreshAbsId GState.hasAbsId; decide⟩)
      (A_in_vals := A_in_v) (A_in_projs := fun _ => []) (P_in := fun _ => []) rfl rfl (by decide) rfl rfl rfl (by decide)
      (fun id hm => by simp at hm; subst hm; rfl) hwt hin hout (fun v hv _ hc => by simp at hv; subst hv; cases hc)
      (fun v hv _ hc => by simp at hv; subst hv; rcases hc with hc | hc; simp [GVal.containsLoan] at hc; exact absurd hc (not_containsLoan_empty _))
      (sizeEqBool_of_eqUpToRegions (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
  have hinst_p : GInstSigPanic withCleanupUnwindGenDecl.tyParams gCleanupMutSig (fun _ => .tvar 0) id
      wcu_Ω_p3_n [.borrowMut 1 (.sym 2 (.tvar 0))] [wcu_clean_abs] wcu_Ω_p3_abs :=
    GInstSigPanic.mk (absIds := [2]) (pipeIds := []) (mainImpIds := []) (A_in_vals := A_in_v) (A_in_projs := fun _ => []) (P_in := fun _ => [])
      rfl rfl (by decide) rfl rfl rfl (by decide) (fun id hm => by simp at hm; subst hm; rfl) hwt hin
      (fun v hv _ hc => by simp at hv; subst hv; cases hc) (by decide) (by decide) (by decide) (by decide) rfl rfl
  have hupd : UpdatePlaceGen wcu_Ω_p3_abs (.var "u2" .unit) (.sym 3 .unit) (.bot .unit) wcu_Ω_p3_u :=
    UpdatePlaceGen.mk rfl (ResolvePlaceGen.base rfl) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) (sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl
  have hcall : SymEvalStmtGen withCleanupUnwindGenDecl.tyParams [] gPanicUnwindExternSigs
      wcu_Ω_p2 (.call (.var "u2" .unit) "cleanup_mut" [.move (.var "x" wcu_rTy)] .abort) [(.unit, wcu_Ω_p3)] :=
    .callSymbolicWithPanic (sig := gCleanupMutSig) (tyInst := fun _ => .tvar 0) (regMap := id) (u := 2)
      rfl (Or.inl (by decide)) rfl (by decide) (fun tp htp hnb => by simp [withCleanupUnwindGenDecl] at htp; subst htp; cases hnb)
      (validTyInstGen_of_bool (by decide)) (fun _ h => by simp [gCleanupMutSig, GTy.allExplicitRegions] at h) (EvalArgsGen.cons hx (.nil _)) hinst hupd rfl hinst_p (.abort wcu_Ω_p3_abs)
  exact .reorg wcu_reorg_p1 (.seq hcall (.consUnit (.reorg wcu_reorg_p2 (.panic wcu_Ω_panic_exit)) (.nil .panic)))

def wcu_step2 : SymEvalStmtGen withCleanupUnwindGenDecl.tyParams [] gPanicUnwindExternSigs
    wcu_Ω₁ (.call (.var "u1" .unit) "may_panic_mut" [.move (.var "r1" wcu_rTy)]
      (.seq (.call (.var "u2" .unit) "cleanup_mut" [.move (.var "x" wcu_rTy)] .abort) .panic))
    [(.unit, wcu_Ω₂_ok), (.panic, wcu_Ω_panic_exit)] := by
  have hr1 : EvalOpGen withCleanupUnwindGenDecl.tyParams wcu_Ω₁ (.move (.var "r1" wcu_rTy)) (.borrowMut 2 (.sym 0 (.tvar 0))) wcu_Ω₂_n :=
    EvalOpGen.move rfl (ResolvePlaceGen.base rfl) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide))
  have hwt : WellTypedArgsGen withCleanupUnwindGenDecl.tyParams wcu_Ω₂_n [0] [.borrowMut 2 (.sym 0 (.tvar 0))] [wcu_rTy] :=
    WellTypedArgsGen.cons (.mutPlain (by decide) rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl) .nil
  let A_in_v : LLBC.RegionVar → List GVal := fun r => if r == 0 then [.borrowMut 2 (.ignored (.tvar 0))] else []
  have hin : ∀ ρ ∈ [0], Nonempty (ProjInputsGen withCleanupUnwindGenDecl.tyParams ρ [.borrowMut 2 (.sym 0 (.tvar 0))] [wcu_rTy] (A_in_v ρ) [] []) := by
    intro ρ hρ; simp at hρ; subst hρ; exact ⟨ProjInputsGen.cons (.mutPlain rfl rfl) .nil⟩
  have hout : ProjOutputGen withCleanupUnwindGenDecl.tyParams wcu_Ω₂_n .unit (.sym 1 .unit) (fun _ => ([], [])) (fun _ => []) (fun _ => []) :=
    ProjOutputGen.symbolic rfl (by unfold GState.FreshSym; decide)
  have hinst : GInstSig withCleanupUnwindGenDecl.tyParams gMayPanicMutSig (fun _ => .tvar 0) id
      wcu_Ω₂_n [.borrowMut 2 (.sym 0 (.tvar 0))] (.sym 1 .unit) [wcu_call1_abs] wcu_Ω₂_abs :=
    GInstSig.mk (absIds := [1]) (pipeIds := []) (mainImpIds := []) (staticId := 100) (hstaticId := ⟨by decide, by unfold GState.FreshAbsId GState.hasAbsId; decide⟩)
      (A_in_vals := A_in_v) (A_in_projs := fun _ => []) (P_in := fun _ => []) rfl rfl (by decide) rfl rfl rfl (by decide)
      (fun id hm => by simp at hm; subst hm; rfl) hwt hin hout (fun v hv _ hc => by simp at hv; subst hv; cases hc)
      (fun v hv _ hc => by simp at hv; subst hv; rcases hc with hc | hc; simp [GVal.containsLoan] at hc; exact absurd hc (not_containsLoan_empty _))
      (sizeEqBool_of_eqUpToRegions (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
  have hinst_p : GInstSigPanic withCleanupUnwindGenDecl.tyParams gMayPanicMutSig (fun _ => .tvar 0) id
      wcu_Ω₂_n [.borrowMut 2 (.sym 0 (.tvar 0))] [wcu_call1_abs] wcu_Ω₂_abs :=
    GInstSigPanic.mk (absIds := [1]) (pipeIds := []) (mainImpIds := []) (A_in_vals := A_in_v) (A_in_projs := fun _ => []) (P_in := fun _ => [])
      rfl rfl (by decide) rfl rfl rfl (by decide) (fun id hm => by simp at hm; subst hm; rfl) hwt hin
      (fun v hv _ hc => by simp at hv; subst hv; cases hc) (by decide) (by decide) (by decide) (by decide) rfl rfl
  have hupd : UpdatePlaceGen wcu_Ω₂_abs (.var "u1" .unit) (.sym 1 .unit) (.bot .unit) wcu_Ω₂_u :=
    UpdatePlaceGen.mk rfl (ResolvePlaceGen.base rfl) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) (sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl
  exact .callSymbolicWithPanic (sig := gMayPanicMutSig) (tyInst := fun _ => .tvar 0) (regMap := id) (u := 1)
    rfl (Or.inl (by decide)) rfl (by decide) (fun tp htp hnb => by simp [withCleanupUnwindGenDecl] at htp; subst htp; cases hnb)
    (validTyInstGen_of_bool (by decide)) (fun _ h => by simp [gMayPanicMutSig, GTy.allExplicitRegions] at h) (EvalArgsGen.cons hr1 (.nil _)) hinst hupd rfl hinst_p wcu_unw_eval

def wcu_Ω₃_a : GState := (wcu_Ω₂_ok.removeAbs 1).setIdent (.unnamed 2) (.borrowMut 2 (.sym 2 (.tvar 0)))
def wcu_Ω₃_b0 : GState := (wcu_Ω₃_a.updateHole? (.inVar (.unnamed 2) .hole) (.bot wcu_rTy)).getD wcu_Ω₃_a
def wcu_Ω₃_b : GState := (wcu_Ω₃_b0.updateHole? (.inVar (.var "x") (.borrowMut 1 .hole)) (.sym 2 (.tvar 0))).getD wcu_Ω₃_b0
def wcu_Ω₃_c0 : GState := (wcu_Ω₃_b.updateHole? (.inVar (.var "x") .hole) (.bot wcu_rTy)).getD wcu_Ω₃_b
def wcu_Ω₃_c : GState := (wcu_Ω₃_c0.updateHole? (.inAbs 0 1 .hole) (.sym 2 (.tvar 0))).getD wcu_Ω₃_c0
def wcu_reorg_ok : ReorgGen withCleanupUnwindGenDecl.tyParams wcu_Ω₂_ok wcu_Ω₃_c :=
  .trans (ReorgGen.endAbstraction (Ω := wcu_Ω₂_ok) (A := wcu_call1_abs) (rels := [(2, .borrowMut 2 (.sym 2 (.tvar 0)))])
      rfl rfl rfl (by intro C hC; revert C hC; decide) (by intro C hC _; revert C hC; decide)
      (ReleaseAbsValsGen.mutBorrow (u := 2) (σ := 2) (τ := .tvar 0) rfl (by unfold GState.FreshSym; decide) rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl rfl (.nil _))
      rfl (by unfold GState.UniqueAbsAt; decide))
    (.trans (ReorgGen.endMutBorrow (h_loan := .inVar (.var "x") (.borrowMut 1 .hole)) (h_borrow := .inVar (.unnamed 2) .hole)
        rfl rfl rfl rfl rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) (by decide)
        (fun h => by cases h) (fun h => by cases h) (by simp [GHole.UniqueAbsIn, GHole.absId?]) (by intro B hB p hp; revert B hB p hp; decide))
      (ReorgGen.endMutBorrow (h_loan := .inAbs 0 1 .hole) (h_borrow := .inVar (.var "x") .hole)
        rfl rfl rfl rfl rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) (by decide)
        (fun _ => ⟨rfl, rfl⟩) (fun _ => rfl) (by dsimp [GHole.UniqueAbsIn, GHole.absId?]; unfold GState.UniqueAbsAt; decide)
        (by intro B hB p hp; revert B hB p hp; decide)))
def wcu_Ω₄_u : GState := (wcu_Ω₃_c.updateHole? (.inVar (.var "ret") .hole) (.lit .unit)).getD wcu_Ω₃_c
def wcu_Ω_ret_exit : GState := wcu_Ω₄_u.setIdent (.unnamed 3) (.bot .unit)
def wcu_step3 : SymEvalStmtGen withCleanupUnwindGenDecl.tyParams [] gPanicUnwindExternSigs
    wcu_Ω₂_ok (.seq (.assign (.var "ret" .unit) (.op (.lit .unit))) .ret) [(.ret, wcu_Ω_ret_exit)] :=
  .reorg wcu_reorg_ok (.seq (.assign (.op (.const _)) (UpdatePlaceGen.mk rfl (ResolvePlaceGen.base rfl) rfl rfl rfl
      (sizeEqBool_of_eqUpToRegions (by decide)) (sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl) rfl)
    (.consUnit (.ret wcu_Ω_ret_exit) (.nil .ret)))
def wcu_eval : SymEvalStmtGen withCleanupUnwindGenDecl.tyParams [] gPanicUnwindExternSigs
    wcu_Ω₀ withCleanupUnwindGenDecl.body [(.ret, wcu_Ω_ret_exit), (.panic, wcu_Ω_panic_exit)] :=
  .seq wcu_step1 (.consUnit (.seq wcu_step2 (.consUnit wcu_step3 (.consOther (by decide) (.nil _)))) (.nil _))

def wcu_A_sig : List GRegionAbs := buildGenAbsList withCleanupUnwindGenDecl [0] [] [] wcu_A_ext (fun _ => []) (fun _ => [])
def wcuFinalRetState : GState := ((((GState.mk [] [] 0 0 0).bindBotVars withCleanupUnwindGenDecl.params).bindBotVars
  withCleanupUnwindGenDecl.locals).setIdent (.var withCleanupUnwindGenDecl.retVar) (.sym 5 .unit)).pushAbsList wcu_A_sig
def wcuFinalPanicState : GState := ((((GState.mk [] [] 0 0 0).bindBotVars withCleanupUnwindGenDecl.params).bindBotVars
  withCleanupUnwindGenDecl.locals).setIdent (.var withCleanupUnwindGenDecl.retVar) (.bot .unit)).pushAbsList wcu_A_sig
def wcu_rel_ret : StateRelGen withCleanupUnwindGenDecl.tyParams wcu_Ω_ret_exit wcuFinalRetState := by
  have hu0 := clearUnnamed (tps := withCleanupUnwindGenDecl.tyParams) (Ω := wcu_Ω_ret_exit) 0 (.bot wcu_rTy) rfl rfl
  let Ωa := wcu_Ω_ret_exit.eraseIdent (.unnamed 0)
  have hu1 := clearUnnamed (tps := withCleanupUnwindGenDecl.tyParams) (Ω := Ωa) 1 (.bot .unit) rfl rfl
  let Ωb := Ωa.eraseIdent (.unnamed 1)
  have hu2 := clearUnnamed (tps := withCleanupUnwindGenDecl.tyParams) (Ω := Ωb) 2 (.bot wcu_rTy) rfl rfl
  let Ωc := Ωb.eraseIdent (.unnamed 2)
  have hu3 := clearUnnamed (tps := withCleanupUnwindGenDecl.tyParams) (Ω := Ωc) 3 (.bot .unit) rfl rfl
  let Ωd := Ωc.eraseIdent (.unnamed 3)
  let Ωd1 := (Ωd.updateHole? (.inVar (.var "u1") .hole) (.bot .unit)).getD Ωd
  have hcl_u1 := clearPlainVar (tps := withCleanupUnwindGenDecl.tyParams) (Ω := Ωd) (Ω₁ := Ωd1)
    "u1" (.sym 1 .unit) .unit 0 rfl rfl rfl rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl
  let Ωe := (Ωd1.setIdent (.unnamed 0) (.sym 1 .unit)).eraseIdent (.unnamed 0)
  let Ae0 : GRegionAbs := { absId := 0, regions := [0], vals := [.borrowMut 0 (.ignored (.tvar 0)), .sym 2 (.tvar 0)] }
  have hcl_a : StateRelGen withCleanupUnwindGenDecl.tyParams Ωe (Ωe.updateAbsVals 0 ([.borrowMut 0 (.ignored (.tvar 0))] ++ [])) :=
    .absClearValue (Ω_l := Ωe) (A := Ae0) (v := .sym 2 (.tvar 0)) (pre := [.borrowMut 0 (.ignored (.tvar 0))]) (suf := []) rfl rfl rfl (by unfold GState.UniqueAbsAt; decide)
  let Ωf := Ωe.updateAbsVals 0 [.borrowMut 0 (.ignored (.tvar 0))]
  have hsym : StateRelGen withCleanupUnwindGenDecl.tyParams Ωf wcuFinalRetState :=
    .toSymbolic (h := .inVar (.var "ret") .hole) (v := .lit .unit) (σ := 5) (τ := .unit)
      rfl rfl rfl (by unfold GState.FreshSym; decide) rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl trivial
  exact .trans hu0 (.trans hu1 (.trans hu2 (.trans hu3 (.trans hcl_u1 (.trans hcl_a hsym)))))
def wcu_rel_panic : StateRelGen withCleanupUnwindGenDecl.tyParams wcu_Ω_panic_exit wcuFinalPanicState := by
  have hu0 := clearUnnamed (tps := withCleanupUnwindGenDecl.tyParams) (Ω := wcu_Ω_panic_exit) 0 (.bot wcu_rTy) rfl rfl
  let Ωa := wcu_Ω_panic_exit.eraseIdent (.unnamed 0)
  have hu1 := clearUnnamed (tps := withCleanupUnwindGenDecl.tyParams) (Ω := Ωa) 1 (.bot wcu_rTy) rfl rfl
  let Ωb := Ωa.eraseIdent (.unnamed 1)
  have hu2 := clearUnnamed (tps := withCleanupUnwindGenDecl.tyParams) (Ω := Ωb) 2 (.bot .unit) rfl rfl
  let Ωc := Ωb.eraseIdent (.unnamed 2)
  have hu3 := clearUnnamed (tps := withCleanupUnwindGenDecl.tyParams) (Ω := Ωc) 3 (.bot wcu_rTy) rfl rfl
  let Ωd := Ωc.eraseIdent (.unnamed 3)
  let Ωd1 := (Ωd.updateHole? (.inVar (.var "u2") .hole) (.bot .unit)).getD Ωd
  have hcl_u2 := clearPlainVar (tps := withCleanupUnwindGenDecl.tyParams) (Ω := Ωd) (Ω₁ := Ωd1)
    "u2" (.sym 3 .unit) .unit 0 rfl rfl rfl rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl
  let Ωe := (Ωd1.setIdent (.unnamed 0) (.sym 3 .unit)).eraseIdent (.unnamed 0)
  let Ae0 : GRegionAbs := { absId := 0, regions := [0], vals := [.borrowMut 0 (.ignored (.tvar 0)), .sym 4 (.tvar 0)] }
  have hcl_a : StateRelGen withCleanupUnwindGenDecl.tyParams Ωe wcuFinalPanicState :=
    .absClearValue (Ω_l := Ωe) (A := Ae0) (v := .sym 4 (.tvar 0)) (pre := [.borrowMut 0 (.ignored (.tvar 0))]) (suf := []) rfl rfl rfl (by unfold GState.UniqueAbsAt; decide)
  exact .trans hu0 (.trans hu1 (.trans hu2 (.trans hu3 (.trans hcl_u2 hcl_a))))

def wcuFinalRet : FinalSymGen withCleanupUnwindGenDecl [0] wcu_A_ext wcu_P_ext wcu_M_ext wcu_Ω₀ wcu_Ω_ret_exit wcuFinalRetState :=
  FinalSymGen.mk (pipeIds := []) (mainImpIds := []) (staticId := 100) (A_out := fun _ => ([], [])) (P_out := fun _ => [])
    (M_out := fun _ => []) (impLinks := fun _ => []) (v_out := .sym 5 .unit) (A_sig := wcu_A_sig) rfl rfl (by decide) (fun _ hp => by cases hp)
    (ProjOutputGen.symbolic rfl (by unfold GState.FreshSym; decide)) (ProjOutputGen.symbolic rfl (by unfold GState.FreshSym; decide))
    (fun _ hp => by simp [withCleanupUnwindGenDecl, GFunDecl.implicitRegions] at hp) (fun _ _ => rfl) rfl rfl wcu_rel_ret
def wcuFinalPanic : FinalSymGenPanic withCleanupUnwindGenDecl [0] wcu_A_ext wcu_P_ext wcu_M_ext wcu_Ω₀ wcu_Ω_panic_exit wcuFinalPanicState :=
  FinalSymGenPanic.mk (pipeIds := []) (mainImpIds := []) (impLinks := fun _ => []) (A_sig := wcu_A_sig)
    rfl rfl (by decide) (fun _ hp => by cases hp) (fun _ hp => by simp [withCleanupUnwindGenDecl, GFunDecl.implicitRegions] at hp) (fun _ _ => rfl) rfl rfl wcu_rel_panic
def wcuFinalHint (Ω' : GState) : Option (PSigma fun Ω₁ => FinalSymGen withCleanupUnwindGenDecl [0] wcu_A_ext wcu_P_ext wcu_M_ext wcu_Ω₀ Ω' Ω₁) :=
  if h : Ω' = wcu_Ω_ret_exit then some (h ▸ ⟨wcuFinalRetState, wcuFinalRet⟩) else none
@[simp] theorem wcuFinalHint_exit : wcuFinalHint wcu_Ω_ret_exit = some ⟨wcuFinalRetState, wcuFinalRet⟩ := by simp only [wcuFinalHint, dite_true]
def wcuFinalPanicHint (Ω' : GState) : Option (PSigma fun Ω₁ => FinalSymGenPanic withCleanupUnwindGenDecl [0] wcu_A_ext wcu_P_ext wcu_M_ext wcu_Ω₀ Ω' Ω₁) :=
  if h : Ω' = wcu_Ω_panic_exit then some (h ▸ ⟨wcuFinalPanicState, wcuFinalPanic⟩) else none
@[simp] theorem wcuFinalPanicHint_exit : wcuFinalPanicHint wcu_Ω_panic_exit = some ⟨wcuFinalPanicState, wcuFinalPanic⟩ := by simp only [wcuFinalPanicHint, dite_true]
def withCleanupUnwindGenDeriv : GenDeriv [] gPanicUnwindExternSigs withCleanupUnwindGenDecl :=
  GenDeriv.mk wcu_init wcu_eval fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp; rcases hp with rfl | rfl
    · exact Or.inr ⟨wcuFinalRetState, rfl, ⟨wcuFinalRet⟩⟩
    · exact Or.inl ⟨wcuFinalPanicState, rfl, ⟨wcuFinalPanic⟩⟩
theorem withCleanupUnwind_borrowChecksGen : BorrowChecksGen [] gPanicUnwindExternSigs withCleanupUnwindGenDecl := ⟨withCleanupUnwindGenDeriv⟩

/-! ### 2.5 `run_guarded_nested_mut<'0, '1, T, U>` (`runGuardedNestedMutGenDeriv`) -/

private abbrev rgn_tps : List TyParamDecl := runGuardedNestedMutGenDecl.tyParams
private abbrev rgn_rTy : GTy := .refMut 1 (.tvar 0)
private abbrev rgn_ctxTy : GTy := .refMut 0 (.tvar 1)
private abbrev rgn_resTy : GTy := .sum .unit .unit
private abbrev rgn_tp1 : TyParamDecl := { id := 1, implicitRegion := some 11, outlivesRegions := [0] }
def rgn_A_ext : LLBC.RegionVar → List GVal × List GAbsProj :=
  fun r => (if r == 1 then [.borrowMut 0 (.ignored (.tvar 0))] else if r == 0 then [.borrowMut 2 (.ignored (.tvar 1))] else [], [])
def rgn_P_ext : LLBC.RegionVar → List GAbsProj := fun r => if r == 11 then [.pendingProjLoans 2 (.tvar 1) [11]] else []
def rgn_M_ext : LLBC.RegionVar → List GAbsProj := fun r => if r == 11 then [.projBorrows 1 (.tvar 1) [11]] else []
private def rgn_A_out0 : LLBC.RegionVar → List GVal × List GAbsProj :=
  fun r => (if r == 1 then [.loanMut 1 (.tvar 0)] else if r == 0 then [.loanMut 3 (.tvar 1)] else [], [])
private def rgn_P_out0 : LLBC.RegionVar → List GAbsProj := fun r => if r == 11 then [.pendingProjBorrows 3 (.tvar 1) [11]] else []
private def rgn_M_out0 : LLBC.RegionVar → List GAbsProj := fun r => if r == 11 then [.projLoans 2 (.tvar 1) [11]] else []
private def rgn_abs_in : List GRegionAbs := buildGenAbsList runGuardedNestedMutGenDecl [0, 1] [3] [4]
  (fun r => ((rgn_A_ext r).1 ++ (rgn_A_out0 r).1, [])) (fun r => rgn_P_ext r ++ rgn_P_out0 r) (fun r => rgn_M_ext r ++ rgn_M_out0 r)
def rgn_Ω₀ : GState := ((((GState.mk [] [] 0 0 0).bindVars [("r", .borrowMut 1 (.sym 0 (.tvar 0))), ("ctx", .borrowMut 3 (.symB 2 (.tvar 1)))]).bindBotVars
  runGuardedNestedMutGenDecl.locals).setIdent (.var runGuardedNestedMutGenDecl.retVar) (.bot runGuardedNestedMutGenDecl.retTy)).pushAbsList rgn_abs_in

def rgn_init : InitSymGen runGuardedNestedMutGenDecl [0, 1] rgn_A_ext rgn_P_ext rgn_M_ext
    [.borrowMut 1 (.sym 0 (.tvar 0)), .borrowMut 3 (.symB 2 (.tvar 1))] rgn_Ω₀ := by
  let A_e0 : LLBC.RegionVar → List GVal × List GAbsProj := fun r => (if r == 1 then [.borrowMut 0 (.ignored (.tvar 0))] else [], [])
  let A_e1 : LLBC.RegionVar → List GVal × List GAbsProj := fun r => (if r == 0 then [.borrowMut 2 (.ignored (.tvar 1))] else [], [])
  have he0 : InitExternGen rgn_tps (GState.mk [] [] 0 0 0) rgn_rTy A_e0 (fun _ => []) (fun _ => []) := InitExternGen.mutPlain (ℓ := 0) rfl rfl
  have he1 : InitExternGen rgn_tps (GState.mk [] [] 0 0 0) rgn_ctxTy A_e1 rgn_P_ext rgn_M_ext :=
    InitExternGen.mutNestedTvar (tp := rgn_tp1) (r_tp := 11) (ℓ_ext := 2) (σ_ext := 1) (by decide) rfl rfl (by decide) rfl rfl
  let A_o0 : LLBC.RegionVar → List GVal × List GAbsProj := fun r => (if r == 1 then [.loanMut 1 (.tvar 0)] else [], [])
  let A_o1 : LLBC.RegionVar → List GVal × List GAbsProj := fun r => (if r == 0 then [.loanMut 3 (.tvar 1)] else [], [])
  have ho0 : ProjOutputGen rgn_tps (GState.mk [] [] 0 0 0) rgn_rTy (.borrowMut 1 (.sym 0 (.tvar 0))) A_o0 (fun _ => []) (fun _ => []) :=
    ProjOutputGen.mutPlain (σ := 0) (ℓ := 1) rfl rfl rfl
  have ho1 : ProjOutputGen rgn_tps (GState.mk [] [] 0 0 0) rgn_ctxTy (.borrowMut 3 (.symB 2 (.tvar 1))) A_o1 rgn_P_out0 rgn_M_out0 :=
    ProjOutputGen.mutNestedTvar (tp := rgn_tp1) (r_tp := 11) (ℓ := 3) (σ := 2) (by decide) rfl rfl (by decide) rfl rfl
  refine InitSymGen.mk (pipeIds := [3]) (mainImpIds := [4]) (staticId := 100) (A_out := rgn_A_out0) (P_out := rgn_P_out0)
    (M_out := rgn_M_out0) (A_in := rgn_abs_in) rfl rfl rfl (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ rfl rfl
  · refine initExternList_cast (by funext r; by_cases h1 : r = 1 <;> by_cases h0 : r = 0 <;> simp [rgn_A_ext, A_e0, A_e1, h1, h0])
      (by funext r; simp) (by funext r; simp)
      (InitExternGenList.cons he0 (InitExternGenList.cons he1 .nil (fun ℓ _ => not_containsLoan_empty ℓ) (fun σ _ => not_containsSym_empty σ)) ?_ ?_)
    · intro ℓ h0 h1
      have hb0 := gabsMap_containsLoan_of_support (R := [1]) (fun r hr => by simp at hr; simp [A_e0, hr]) h0
      have hb1 := gabsMap_containsLoan_of_support (R := [0, 11]) (fun r hr => by simp at hr; simp [A_e1, rgn_P_ext, rgn_M_ext, hr.1, hr.2]) h1
      have hℓ : ℓ = 0 := by simpa [A_e0, GVal.containsLoan] using hb0
      subst hℓ; revert hb1; decide
    · intro σ h0 _; have hb0 := gabsMap_containsSym_of_support (R := [1]) (fun r hr => by simp at hr; simp [A_e0, hr]) h0; simp [A_e0, GVal.containsSym] at hb0
  · refine projOutputList_cast (by funext r; by_cases h1 : r = 1 <;> by_cases h0 : r = 0 <;> simp [rgn_A_out0, A_o0, A_o1, h1, h0])
      (by funext r; simp) (by funext r; simp)
      (ProjOutputGenList.cons ho0 (ProjOutputGenList.cons ho1 .nil ⟨fun ℓ _ => ⟨rfl, not_containsLoan_empty ℓ⟩, fun σ _ => ⟨rfl, not_containsSym_empty σ⟩⟩) ⟨?_, ?_⟩)
    · intro ℓ h
      have hℓ : ℓ = 1 := by
        rcases h with h | h; · simpa [GVal.containsLoan] using h
        · simpa [A_o0, GVal.containsLoan] using gabsMap_containsLoan_of_support (R := [1]) (fun r hr => by simp at hr; simp [A_o0, hr]) h
      subst hℓ; refine ⟨by decide, fun hc => ?_⟩
      have hb := gabsMap_containsLoan_of_support (R := [0, 11]) (fun r hr => by simp at hr; simp [A_o1, rgn_P_out0, rgn_M_out0, hr.1, hr.2]) hc
      revert hb; decide
    · intro σ h
      have hσ : σ = 0 := by
        rcases h with h | h; · simpa [GVal.containsSym] using h
        · have hb := gabsMap_containsSym_of_support (R := [1]) (fun r hr => by simp at hr; simp [A_o0, hr]) h; simp [A_o0, GVal.containsSym] at hb
      subst hσ; refine ⟨by decide, fun hc => ?_⟩
      have hb := gabsMap_containsSym_of_support (R := [0, 11]) (fun r hr => by simp at hr; simp [A_o1, rgn_P_out0, rgn_M_out0, hr.1, hr.2]) hc
      revert hb; decide
  · intro ℓ h
    have hb := gabsMap_containsLoan_of_support (R := [1, 0, 11]) (fun r hr => by simp at hr; simp [rgn_A_ext, rgn_P_ext, rgn_M_ext, hr.1, hr.2.1, hr.2.2]) h
    have hmem : ℓ = 0 ∨ ℓ = 2 := by simpa [rgn_A_ext, rgn_P_ext, rgn_M_ext, GVal.containsLoan, GAbsProj.containsLoan] using hb
    refine ⟨by rcases hmem with rfl | rfl <;> decide, fun hc => ?_⟩
    have hbc := gabsMap_containsLoan_of_support (R := [1, 0, 11]) (fun r hr => by simp at hr; simp [rgn_A_out0, rgn_P_out0, rgn_M_out0, hr.1, hr.2.1, hr.2.2]) hc
    rcases hmem with rfl | rfl <;> (revert hbc; decide)
  · intro σ h
    have hb := gabsMap_containsSym_of_support (R := [1, 0, 11]) (fun r hr => by simp at hr; simp [rgn_A_ext, rgn_P_ext, rgn_M_ext, hr.1, hr.2.1, hr.2.2]) h
    have hσ : σ = 1 := by simpa [rgn_A_ext, rgn_P_ext, rgn_M_ext, GVal.containsSym, GAbsProj.containsSym] using hb
    subst hσ; refine ⟨by decide, fun hc => ?_⟩
    have hbc := gabsMap_containsSym_of_support (R := [1, 0, 11]) (fun r hr => by simp at hr; simp [rgn_A_out0, rgn_P_out0, rgn_M_out0, hr.1, hr.2.1, hr.2.2]) hc
    revert hbc; decide

private def rgn_tgt : GSplitPendingTarget := { pipeId := 3, R_reg := [11], pre_p := [.pendingProjLoans 2 (.tvar 1) [11]], suf_p := [] }
def rgn_Ω₁_n : GState := (rgn_Ω₀.updateHole? (.inVar (.var "r") .hole) (.bot rgn_rTy)).getD rgn_Ω₀
def rgn_Ω₁_u : GState := (rgn_Ω₁_n.updateHole? (.inVar (.var "slot") .hole) (.borrowMut 1 (.sym 0 (.tvar 0)))).getD rgn_Ω₁_n
def rgn_Ω₁_raw : GState := rgn_Ω₁_u.setIdent (.unnamed 0) (.bot rgn_rTy)
def rgn_Ω₁_s1 : GState := (rgn_Ω₁_raw.updateHole? (.inVar (.var "ctx") .hole) (.bot (.refMut 0 (.tvar 1)))).getD rgn_Ω₁_raw
def rgn_Ω₁_s2 : GState := (rgn_Ω₁_s1.updateHole? (.inAbs 0 1 .hole) (.ignored (.tvar 1))).getD rgn_Ω₁_s1
def rgn_Ω₁ : GState := (updateGAbsListMulti rgn_tps rgn_Ω₁_s2 [rgn_tgt] (.symB 2 (.tvar 1)) (.tvar 1)).updateAbsVals 0 [.borrowMut 2 (.ignored (.tvar 1))]
def rgn_step1 : SymEvalStmtGen rgn_tps [] gPanicUnwindExternSigs rgn_Ω₀ (.assign (.var "slot" rgn_rTy) (.op (.move (.var "r" rgn_rTy)))) [(.unit, rgn_Ω₁)] := by
  have hass : SymEvalStmtGen rgn_tps [] gPanicUnwindExternSigs rgn_Ω₀ (.assign (.var "slot" rgn_rTy) (.op (.move (.var "r" rgn_rTy)))) [(.unit, rgn_Ω₁_raw)] :=
    .assign (.op (.move rfl (ResolvePlaceGen.base rfl) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide))))
      (UpdatePlaceGen.mk rfl (ResolvePlaceGen.base rfl) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) (sizeEqBool_of_eqUpToRegions (by decide)) (by decide) (by decide)) rfl
  let A0 : GRegionAbs := { absId := 0, regions := [0], vals := [.borrowMut 2 (.ignored (.tvar 1)), .loanMut 3 (.tvar 1)], edgeOutIds := [3] }
  let Ap3 : GRegionAbs := { absId := 3, regions := [11], projs := [.pendingProjLoans 2 (.tvar 1) [11], .pendingProjBorrows 3 (.tvar 1) [11]], waitsOn := [0], edgeOutIds := [4], isImplicit := true, isPipe := true }
  refine .postSplitPendingAndClear hass (Ω₁ := rgn_Ω₁_s1) (Ω₂ := rgn_Ω₁_s2) (aid := 0) (A := A0)
    (pre := [.borrowMut 2 (.ignored (.tvar 1))]) (suf := []) (h_borrow := .inVar (.var "ctx") .hole)
    (ℓ := 3) (τ_in := .tvar 1) (v_gb := .symB 2 (.tvar 1)) (targets := [rgn_tgt])
    (by decide) (by decide) (List.pairwise_singleton _ _) (by decide) rfl rfl (by unfold GState.UniqueAbsAt; decide)
    rfl rfl rfl rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) (by decide) rfl rfl rfl
    (fun t ht => by simp only [List.mem_singleton] at ht; subst ht; exact ⟨Ap3, rfl, by unfold GState.UniqueAbsAt; decide, rfl, rfl⟩)
    (by intro B hB p hp ⟨his, hrest⟩; clear hrest; revert B hB p hp his; decide)
    (Or.inr ⟨rfl, fun t ht => by
      simp only [List.mem_singleton] at ht; subst ht; refine ⟨Ap3, rfl, rfl, fun r hr => ?_⟩
      simp only [rgn_tgt, List.mem_singleton] at hr; subst hr; exact ⟨by simp [Ap3], rgn_tp1, by decide, rfl, rfl, rfl⟩⟩)

private def rgn_c1_Av : LLBC.RegionVar → List GVal := fun r => if r == 1 then [.borrowMut 1 (.ignored (.tvar 0))] else []
def rgn_call1_abs : List GRegionAbs :=
  buildCallAbsList rgn_tps [1] [5] [] [6] [rgn_rTy] rgn_resTy rgn_c1_Av (fun _ => []) (fun _ => []) (fun _ => ([], [])) (fun _ => []) (fun _ => []) false
def rgn_Ω₂_n : GState := (rgn_Ω₁.updateHole? (.inVar (.var "slot") .hole) (.bot rgn_rTy)).getD rgn_Ω₁
def rgn_Ω₂_abs : GState := rgn_Ω₂_n.pushAbsList rgn_call1_abs
def rgn_Ω₂_u : GState := (rgn_Ω₂_abs.updateHole? (.inVar (.var "res") .hole) (.sym 3 rgn_resTy)).getD rgn_Ω₂_abs
def rgn_Ω₂ : GState := rgn_Ω₂_u.setIdent (.unnamed 1) (.bot rgn_resTy)
def rgn_step2 : SymEvalStmtGen rgn_tps [] gPanicUnwindExternSigs
    rgn_Ω₁ (.call (.var "res" rgn_resTy) "catch_unwind_mut" [.move (.var "slot" rgn_rTy)]) [(.unit, rgn_Ω₂)] := by
  have hslot : EvalOpGen rgn_tps rgn_Ω₁ (.move (.var "slot" rgn_rTy)) (.borrowMut 1 (.sym 0 (.tvar 0))) rgn_Ω₂_n :=
    EvalOpGen.move rfl (ResolvePlaceGen.base rfl) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide))
  have hwt : WellTypedArgsGen rgn_tps rgn_Ω₂_n [1, 11] [.borrowMut 1 (.sym 0 (.tvar 0))] [rgn_rTy] :=
    WellTypedArgsGen.cons (.mutPlain (by decide) rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl) .nil
  have hin : ∀ ρ ∈ ([1, 11] : List LLBC.RegionVar), Nonempty (ProjInputsGen rgn_tps ρ [.borrowMut 1 (.sym 0 (.tvar 0))] [rgn_rTy] (rgn_c1_Av ρ) [] []) := by
    intro ρ hρ; rcases List.mem_cons.mp hρ with rfl | hρ; · exact ⟨ProjInputsGen.cons (.mutPlain rfl rfl) .nil⟩
    · simp at hρ; subst hρ; exact ⟨ProjInputsGen.cons (.ignore rfl) .nil⟩
  have hout : ProjOutputGen rgn_tps rgn_Ω₂_n rgn_resTy (.sym 3 rgn_resTy) (fun _ => ([], [])) (fun _ => []) (fun _ => []) :=
    ProjOutputGen.symbolic rfl (by unfold GState.FreshSym; decide)
  have hinst : GInstSig rgn_tps gCatchUnwindMutSig (fun i => if i == 0 then .tvar 0 else .unit) (fun _ => 1)
      rgn_Ω₂_n [.borrowMut 1 (.sym 0 (.tvar 0))] (.sym 3 rgn_resTy) rgn_call1_abs rgn_Ω₂_abs :=
    GInstSig.mk (absIds := [5]) (pipeIds := []) (mainImpIds := [6]) (staticId := 100) (hstaticId := ⟨by decide, by unfold GState.FreshAbsId GState.hasAbsId; decide⟩)
      (A_in_vals := rgn_c1_Av) (A_in_projs := fun _ => []) (P_in := fun _ => []) rfl rfl (by decide) rfl rfl rfl (by decide)
      (by intro id hm; unfold GState.FreshAbsId GState.hasAbsId; revert id hm; decide) hwt hin hout
      (fun v hv _ hc => by simp at hv; subst hv; cases hc)
      (fun v hv _ hc => by simp at hv; subst hv; rcases hc with hc | hc; simp [GVal.containsLoan] at hc; exact absurd hc (not_containsLoan_empty _))
      (sizeEqBool_of_eqUpToRegions (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
  have hupd : UpdatePlaceGen rgn_Ω₂_abs (.var "res" rgn_resTy) (.sym 3 rgn_resTy) (.bot rgn_resTy) rgn_Ω₂_u :=
    UpdatePlaceGen.mk rfl (ResolvePlaceGen.base rfl) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) (sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl
  exact .callSymbolic (sig := gCatchUnwindMutSig) (tyInst := fun i => if i == 0 then .tvar 0 else .unit) (regMap := fun _ => 1) (u := 1)
    rfl (Or.inl (by decide)) rfl (by decide) (by intro tp htp hnb r hr; revert tp htp hnb r hr; decide)
    (validTyInstGen_of_bool (by decide)) (fun _ h => by simp [gCatchUnwindMutSig, GTy.allExplicitRegions] at h) (EvalArgsGen.cons hslot (.nil _)) hinst hupd rfl

def rgn_Ω₂_a : GState := rgn_Ω₂.removeAbs 6
def rgn_Ω₂_b : GState := (rgn_Ω₂_a.removeAbs 5).setIdent (.unnamed 2) (.borrowMut 1 (.sym 4 (.tvar 0)))
def rgn_Ω₂_c0 : GState := (rgn_Ω₂_b.updateHole? (.inVar (.unnamed 2) .hole) (.bot (.refMut 0 (.tvar 0)))).getD rgn_Ω₂_b
def rgn_Ω₂_c : GState := (rgn_Ω₂_c0.updateHole? (.inAbs 1 1 .hole) (.sym 4 (.tvar 0))).getD rgn_Ω₂_c0
def rgn_reorgA : ReorgGen rgn_tps rgn_Ω₂ rgn_Ω₂_c := by
  let B6 : GRegionAbs := { absId := 6, regions := [11], isImplicit := true }
  let B5 : GRegionAbs := { absId := 5, regions := [1], vals := [.borrowMut 1 (.ignored (.tvar 0))] }
  have h1 : ReorgGen rgn_tps rgn_Ω₂ rgn_Ω₂_a := .endAbstraction (Ω := rgn_Ω₂) (A := B6) (rels := []) rfl rfl rfl
    (by intro C hC; revert C hC; decide) (by intro C hC _; revert C hC; decide) (.nil _) rfl (by unfold GState.UniqueAbsAt; decide)
  have h2 : ReorgGen rgn_tps rgn_Ω₂_a rgn_Ω₂_b := .endAbstraction (Ω := rgn_Ω₂_a) (A := B5) (rels := [(2, .borrowMut 1 (.sym 4 (.tvar 0)))]) rfl rfl rfl
    (by intro C hC; revert C hC; decide) (by intro C hC _; revert C hC; decide)
    (ReleaseAbsValsGen.mutBorrow (u := 2) (σ := 4) (τ := .tvar 0) rfl (by unfold GState.FreshSym; decide) rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl rfl (.nil _))
    rfl (by unfold GState.UniqueAbsAt; decide)
  have h3 : ReorgGen rgn_tps rgn_Ω₂_b rgn_Ω₂_c := .endMutBorrow (h_loan := .inAbs 1 1 .hole) (h_borrow := .inVar (.unnamed 2) .hole)
    rfl rfl rfl rfl rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) (by decide)
    (fun _ => ⟨rfl, rfl⟩) (fun _ => rfl) (by dsimp [GHole.UniqueAbsIn, GHole.absId?]; unfold GState.UniqueAbsAt; decide)
    (by intro B hB p hp; revert B hB p hp; decide)
  exact .trans h1 (.trans h2 h3)

def rgn_call2_abs : List GRegionAbs := [{ absId := 7, regions := [11], isImplicit := true }]
def rgn_Ω₃_n : GState := (rgn_Ω₂_c.updateHole? (.inVar (.var "res") .hole) (.bot rgn_resTy)).getD rgn_Ω₂_c
def rgn_Ω₃_abs : GState := rgn_Ω₃_n.pushAbsList rgn_call2_abs
def rgn_Ω₃_u : GState := (rgn_Ω₃_abs.updateHole? (.inVar (.var "ret") .hole) (.sym 5 .bool)).getD rgn_Ω₃_abs
def rgn_Ω₃ : GState := rgn_Ω₃_u.setIdent (.unnamed 3) (.bot .bool)
def rgn_step3 : SymEvalStmtGen rgn_tps [] gPanicUnwindExternSigs
    rgn_Ω₂_c (.call (.var "ret" .bool) "result_is_ok" [.move (.var "res" rgn_resTy)]) [(.unit, rgn_Ω₃)] := by
  have hres : EvalOpGen rgn_tps rgn_Ω₂_c (.move (.var "res" rgn_resTy)) (.sym 3 rgn_resTy) rgn_Ω₃_n :=
    EvalOpGen.move rfl (ResolvePlaceGen.base rfl) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide))
  have hwt : WellTypedArgsGen rgn_tps rgn_Ω₃_n [11] [.sym 3 rgn_resTy] [rgn_resTy] :=
    WellTypedArgsGen.cons (.symbolic rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl) .nil
  have hin : ∀ ρ ∈ ([11] : List LLBC.RegionVar), Nonempty (ProjInputsGen rgn_tps ρ [.sym 3 rgn_resTy] [rgn_resTy] [] [] []) := by
    intro ρ hρ; simp at hρ; subst hρ; exact ⟨ProjInputsGen.cons (.ignore rfl) .nil⟩
  have hout : ProjOutputGen rgn_tps rgn_Ω₃_n .bool (.sym 5 .bool) (fun _ => ([], [])) (fun _ => []) (fun _ => []) :=
    ProjOutputGen.symbolic rfl (by unfold GState.FreshSym; decide)
  have hinst : GInstSig rgn_tps gResultIsOkSig (fun _ => .unit) id rgn_Ω₃_n [.sym 3 rgn_resTy] (.sym 5 .bool) rgn_call2_abs rgn_Ω₃_abs :=
    GInstSig.mk (absIds := []) (pipeIds := []) (mainImpIds := [7]) (staticId := 100) (hstaticId := ⟨by decide, by unfold GState.FreshAbsId GState.hasAbsId; decide⟩)
      (A_in_vals := fun _ => []) (A_in_projs := fun _ => []) (P_in := fun _ => []) rfl rfl (by decide) rfl rfl rfl (by decide)
      (fun id hm => by simp at hm; subst hm; unfold GState.FreshAbsId GState.hasAbsId; decide) hwt hin hout
      (fun v hv _ hc => by simp at hv; subst hv; cases hc)
      (fun v hv _ hc => by simp at hv; subst hv; rcases hc with hc | hc; simp [GVal.containsLoan] at hc; exact absurd hc (not_containsLoan_empty _))
      (sizeEqBool_of_eqUpToRegions (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
  have hupd : UpdatePlaceGen rgn_Ω₃_abs (.var "ret" .bool) (.sym 5 .bool) (.bot .bool) rgn_Ω₃_u :=
    UpdatePlaceGen.mk rfl (ResolvePlaceGen.base rfl) rfl rfl rfl (sizeEqBool_of_eqUpToRegions (by decide)) (sizeEqBool_of_eqUpToRegions (by decide)) rfl rfl
  exact .callSymbolic (sig := gResultIsOkSig) (tyInst := fun _ => .unit) (regMap := id) (u := 3)
    rfl (Or.inl (by decide)) rfl (by decide) (by intro tp htp hnb r hr; simp [gResultIsOkSig])
    (validTyInstGen_of_bool (by decide)) (fun _ h => by simp [gResultIsOkSig, GTy.allExplicitRegions] at h) (EvalArgsGen.cons hres (.nil _)) hinst hupd rfl

def rgn_Ω_exit : GState := rgn_Ω₃.removeAbs 7
def rgn_reorgB : ReorgGen rgn_tps rgn_Ω₃ rgn_Ω_exit :=
  .endAbstraction (Ω := rgn_Ω₃) (A := { absId := 7, regions := [11], isImplicit := true }) (rels := []) rfl rfl rfl
    (by intro C hC; revert C hC; decide) (by intro C hC _; revert C hC; decide) (.nil _) rfl (by unfold GState.UniqueAbsAt; decide)
def rgn_eval : SymEvalStmtGen rgn_tps [] gPanicUnwindExternSigs rgn_Ω₀ runGuardedNestedMutGenDecl.body [(.ret, rgn_Ω_exit)] :=
  .seq rgn_step1 (.consUnit (.seq rgn_step2 (.consUnit (.reorg rgn_reorgA (.seq rgn_step3 (.consUnit (.reorg rgn_reorgB (.ret rgn_Ω_exit)) (.nil .ret)))) (.nil _))) (.nil _))

def rgn_impLinks : LLBC.RegionVar → List GInternalLink := fun r => if r == 11 then [.symProj 2 (.tvar 1)] else []
def rgn_A_sig : List GRegionAbs := buildGenAbsList runGuardedNestedMutGenDecl [0, 1] [3] [4] rgn_A_ext rgn_P_ext rgn_M_ext (fun _ => []) rgn_impLinks
def rgnFinalState : GState := ((((GState.mk [] [] 0 0 0).bindBotVars runGuardedNestedMutGenDecl.params).bindBotVars
  runGuardedNestedMutGenDecl.locals).setIdent (.var runGuardedNestedMutGenDecl.retVar) (.sym 6 .bool)).pushAbsList rgn_A_sig
def rgn_rel_final : StateRelGen rgn_tps rgn_Ω_exit rgnFinalState := by
  have hu0 := clearUnnamed (tps := rgn_tps) (Ω := rgn_Ω_exit) 0 (.bot rgn_rTy) rfl rfl
  let Ωa := rgn_Ω_exit.eraseIdent (.unnamed 0)
  have hu1 := clearUnnamed (tps := rgn_tps) (Ω := Ωa) 1 (.bot rgn_resTy) rfl rfl
  let Ωb := Ωa.eraseIdent (.unnamed 1)
  have hu2 := clearUnnamed (tps := rgn_tps) (Ω := Ωb) 2 (.bot (.refMut 0 (.tvar 0))) rfl rfl
  let Ωc := Ωb.eraseIdent (.unnamed 2)
  have hu3 := clearUnnamed (tps := rgn_tps) (Ω := Ωc) 3 (.bot .bool) rfl rfl
  let Ωd := Ωc.eraseIdent (.unnamed 3)
  let Ad1 : GRegionAbs := { absId := 1, regions := [1], vals := [.borrowMut 0 (.ignored (.tvar 0)), .sym 4 (.tvar 0)] }
  have hcl_a : StateRelGen rgn_tps Ωd (Ωd.updateAbsVals 1 ([.borrowMut 0 (.ignored (.tvar 0))] ++ [])) :=
    .absClearValue (Ω_l := Ωd) (A := Ad1) (v := .sym 4 (.tvar 0)) (pre := [.borrowMut 0 (.ignored (.tvar 0))]) (suf := []) rfl rfl rfl (by unfold GState.UniqueAbsAt; decide)
  let Ωe := Ωd.updateAbsVals 1 [.borrowMut 0 (.ignored (.tvar 0))]
  have hsym : StateRelGen rgn_tps Ωe rgnFinalState :=
    .toSymbolic (h := .inVar (.var "ret") .hole) (v := .sym 5 .bool) (σ := 6) (τ := .bool)
      rfl rfl rfl (by unfold GState.FreshSym; decide) rfl (sizeEqBool_of_eqUpToRegions (by decide)) rfl trivial
  exact .trans hu0 (.trans hu1 (.trans hu2 (.trans hu3 (.trans hcl_a hsym))))
def rgnFinal : FinalSymGen runGuardedNestedMutGenDecl [0, 1] rgn_A_ext rgn_P_ext rgn_M_ext rgn_Ω₀ rgn_Ω_exit rgnFinalState := by
  refine FinalSymGen.mk (pipeIds := [3]) (mainImpIds := [4]) (staticId := 100) (A_out := fun _ => ([], [])) (P_out := fun _ => [])
    (M_out := fun _ => []) (impLinks := rgn_impLinks) (v_out := .sym 6 .bool) (A_sig := rgn_A_sig) rfl rfl (by decide) ?_
    (ProjOutputGen.symbolic rfl (by unfold GState.FreshSym; decide)) (ProjOutputGen.symbolic rfl (by unfold GState.FreshSym; decide))
    (fun p hp => by have : p.2 = 11 := by { revert p hp; decide }; rw [this]; rfl)
    (fun r hr => by
      by_cases h11 : r = 11; · subst h11; rcases hr with hr | hr; exact absurd rfl (hr (rgn_tp1, 11) (by decide)); revert hr; decide
      · simp [rgn_impLinks, h11]) rfl rfl rgn_rel_final
  intro p hp _; have hp_eq : p = (3, 11) := by revert p hp; decide
  subst hp_eq
  exact ⟨{ absId := 3, regions := [11], projs := [.pendingProjLoans 2 (.tvar 1) [11], .pendingProjBorrows 3 (.tvar 1) [11]],
           waitsOn := [0], edgeOutIds := [4], isImplicit := true, isPipe := true }, by decide, rfl, rfl, rfl⟩
def rgnFinalHint (Ω' : GState) : Option (PSigma fun Ω₁ => FinalSymGen runGuardedNestedMutGenDecl [0, 1] rgn_A_ext rgn_P_ext rgn_M_ext rgn_Ω₀ Ω' Ω₁) :=
  if h : Ω' = rgn_Ω_exit then some (h ▸ ⟨rgnFinalState, rgnFinal⟩) else none
@[simp] theorem rgnFinalHint_exit : rgnFinalHint rgn_Ω_exit = some ⟨rgnFinalState, rgnFinal⟩ := by simp only [rgnFinalHint, dite_true]
def runGuardedNestedMutGenDeriv : GenDeriv [] gPanicUnwindExternSigs runGuardedNestedMutGenDecl :=
  GenDeriv.mk rgn_init rgn_eval fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact Or.inr ⟨rgnFinalState, rfl, ⟨rgnFinal⟩⟩
theorem runGuardedNestedMut_borrowChecksGen : BorrowChecksGen [] gPanicUnwindExternSigs runGuardedNestedMutGenDecl := ⟨runGuardedNestedMutGenDeriv⟩

/-! ## Section 3: Concrete Lowerings via `SubstTop*` & Closed `.NotStuck` Adequacy Theorems -/

private abbrev noPol : LLBCSharp.State → LLBCSharp.Stmt → Option (List ReorgStep) := fun _ _ => none
private abbrev noReorgHint (tps : List TyParamDecl) : ReorgHint tps := fun _ _ => none
private abbrev noRelHint (tps : List TyParamDecl) : RelHint tps := fun _ _ => none
private theorem borrowChecksSafeNested_of_synthSome {E : Effect}
    (prog : LLBCSharp.Prog) (fnEnv : FnEnv E) (fd : LLBCSharp.FunDecl) (fuel : Nat)
    (hsome : (synthesizeFunSemITree? noPol prog fnEnv fd fuel).isSome = true := by rfl) :
    BorrowChecksSafeNested prog fnEnv fd ((synthesizeFunSemITree? noPol prog fnEnv fd fuel).get hsome) :=
  borrowChecksSafeNested_of_flat_compiled (borrowChecksSem_of_synthesizeFunSemITree? (Option.some_get hsome).symm)
private theorem borrowChecksSafeNested_of_synthNestedSome {E : Effect}
    (prog : LLBCSharp.Prog) (fnEnv : FnEnv E) (fd : LLBCSharp.FunDecl) (fuel : Nat)
    (hsome : (synthesizeFunSemNestedITree? noPol prog fnEnv fd fuel).isSome = true := by rfl) :
    BorrowChecksSafeNested prog fnEnv fd ((synthesizeFunSemNestedITree? noPol prog fnEnv fd fuel).get hsome) :=
  borrowChecksSafeNested_of_nested_compiled (borrowChecksSemNested_of_synthesizeFunSemNestedITree? (Option.some_get hsome).symm)

/-- Parametric concrete `result_is_ok` converting `Result<(), ()>` (`.sum .unit .unit`) to `Bool`. -/
def resultIsOkDecl (regs : List LLBC.RegionVar) : LLBC.FunDecl :=
  let (r, ret) := (Var.of "r" (.sum .unit .unit), Var.of "ret" .bool)
  { name := "result_is_ok", regions := regs, params := [r.decl], locals := [], retVar := ret, retTy := .bool,
    body := .matchSum (.var "r" (.sum .unit .unit))
      (seq [ret.assign_to (.op (.lit (.bool true))), .ret]) (seq [ret.assign_to (.op (.lit (.bool false))), .ret]) }
/-- Parametric concrete `result_is_ok_ref` converting `&'9 Result<(), ()>` to `Bool`. -/
def resultIsOkRefDecl (regs : List LLBC.RegionVar) : LLBC.FunDecl :=
  let (r, ret) := (Var.of "r" (.ref 9 (.sum .unit .unit)), Var.of "ret" .bool)
  { name := "result_is_ok_ref", regions := regs, params := [r.decl], locals := [], retVar := ret, retTy := .bool,
    body := .matchSum (.deref (.var "r" (.ref 9 (.sum .unit .unit))))
      (seq [ret.assign_to (.op (.lit (.bool true))), .ret]) (seq [ret.assign_to (.op (.lit (.bool false))), .ret]) }

/-! ### 3.1 `cs6c`: `run_guarded_mut<Int>` & `with_cleanup_unwind<Int>` via `SubstTop` -/

def θ_cs6c : TySubst := fun _ => .int
def runGuardedMutIntSafeDecl : SafeFunDecl := substGFunDecl θ_cs6c runGuardedMutGenDecl
def withCleanupUnwindIntSafeDecl : SafeFunDecl := substGFunDecl θ_cs6c withCleanupUnwindGenDecl
def mayPanicMutIntDecl : LLBC.FunDecl :=
  let (x, ret) := (Var.of "x" (.refMut 0 .int), Var.of "ret" .unit)
  { name := "may_panic_mut", regions := [0], params := [x.decl], locals := [], retVar := ret, retTy := .unit,
    body := seq [x.deref.assign_to (i 20), .panic] }
def cleanupMutIntDecl : LLBC.FunDecl :=
  let (x, ret) := (Var.of "x" (.refMut 0 .int), Var.of "ret" .unit)
  { name := "cleanup_mut", regions := [0], params := [x.decl], locals := [], retVar := ret, retTy := .unit,
    body := seq [x.deref.assign_to (x.deref.copied.add (i 22)), ret.assign_to (.op (.lit .unit)), .ret] }
def mainCs6cDecl : LLBC.FunDecl :=
  let (x, ok, env) := (Var.of "x" .int, Var.of "ok" .bool, Var.of "env" (.refMut 0 .int))
  let (c1, c2, ret) := (Var.of "c1" .bool, Var.of "c2" .bool, Var.of "ret" .int)
  { name := "main_cs6c", regions := [0], params := [], locals := [x.decl, env.decl, ok.decl, c1.decl, c2.decl],
    retVar := ret, retTy := .int,
    body := seq [x.assign_to (i 10), env.assign_to (x.borrowed Mut), call ok "run_guarded_mut" [env.moved],
      c1.assign_to (.unop .not ok.copied), assert_ c1.copied, c2.assign_to (x.copied.eq (i 42)),
      assert_ c2.copied, ret.assign_to x.copied, .ret] }
def cs6cCuStub : LLBCSharp.FunDecl :=
  ExternFunNested.stubOfSig (catchUnwindSig withCleanupUnwindIntSafeDecl.decl.sig "catch_unwind_mut")
def cs6cSafeFuns : List SafeFunDecl :=
  [SafeFunDecl.ofDecl (resultIsOkDecl []), SafeFunDecl.ofDecl mayPanicMutIntDecl,
   SafeFunDecl.ofDecl cleanupMutIntDecl, withCleanupUnwindIntSafeDecl, runGuardedMutIntSafeDecl, SafeFunDecl.ofDecl mainCs6cDecl]
def cs6cProg : LLBCSharp.Prog := SafeProg.toSymbolicProg cs6cSafeFuns ++ [cs6cCuStub]
private theorem fSemResultIsOk0_some :
    (synthesizeFunSemITree? (E := EmptyE) noPol cs6cProg (fun _ => none)
      (SafeFunDecl.ofDecl (resultIsOkDecl [])).toSymbolicFunDecl 80).isSome = true := by decide
def fSemResultIsOk0 : FnSem EmptyE :=
  (synthesizeFunSemITree? noPol cs6cProg (fun _ => none) (SafeFunDecl.ofDecl (resultIsOkDecl [])).toSymbolicFunDecl 80).get fSemResultIsOk0_some
private theorem fSemMayPanicMutInt_some :
    (synthesizeFunSemITree? (E := EmptyE) noPol cs6cProg (fun _ => none)
      (SafeFunDecl.ofDecl mayPanicMutIntDecl).toSymbolicFunDecl 80).isSome = true := by decide
def fSemMayPanicMutInt : FnSem EmptyE :=
  (synthesizeFunSemITree? noPol cs6cProg (fun _ => none) (SafeFunDecl.ofDecl mayPanicMutIntDecl).toSymbolicFunDecl 80).get fSemMayPanicMutInt_some
private theorem fSemCleanupMutInt_some :
    (synthesizeFunSemITree? (E := EmptyE) noPol cs6cProg (fun _ => none)
      (SafeFunDecl.ofDecl cleanupMutIntDecl).toSymbolicFunDecl 80).isSome = true := by decide
def fSemCleanupMutInt : FnSem EmptyE :=
  (synthesizeFunSemITree? noPol cs6cProg (fun _ => none) (SafeFunDecl.ofDecl cleanupMutIntDecl).toSymbolicFunDecl 80).get fSemCleanupMutInt_some
noncomputable def wcuIntSem (fnEnv : FnEnv EmptyE) : FnSem EmptyE :=
  synthGenFnSemFlat (noReorgHint _) (noRelHint _) cs6cProg fnEnv θ_cs6c withCleanupUnwindGenDeriv wcuFinalHint wcuFinalPanicHint
noncomputable def fSemWcuInt : FnSem EmptyE :=
  wcuIntSem (fun nm => if nm == "may_panic_mut" then some fSemMayPanicMutInt else if nm == "cleanup_mut" then some fSemCleanupMutInt else none)
noncomputable def cs6cCuExtern : ExternFunNested EmptyE := catchUnwindExtern withCleanupUnwindIntSafeDecl.decl.sig fSemWcuInt "catch_unwind_mut"
noncomputable def rgmIntSem (fnEnv : FnEnv EmptyE) : FnSem EmptyE :=
  synthGenFnSemFlat (noReorgHint _) (noRelHint _) cs6cProg fnEnv θ_cs6c runGuardedMutGenDeriv rgmFinalHint
noncomputable def fSemRgmInt : FnSem EmptyE :=
  rgmIntSem (fun nm => if nm == "catch_unwind_mut" then some cs6cCuExtern.fSem else if nm == "result_is_ok" then some fSemResultIsOk0 else none)
private noncomputable def cs6cMainBaseEnv : FnEnv EmptyE := fun nm => if nm == "run_guarded_mut" then some fSemRgmInt else none
private theorem fSemMainCs6c_some (fnEnv : FnEnv EmptyE) :
    (synthesizeFunSemITree? noPol cs6cProg fnEnv (SafeFunDecl.ofDecl mainCs6cDecl).toSymbolicFunDecl 120).isSome = true := rfl
def fSemMainCs6c (fnEnv : FnEnv EmptyE) : FnSem EmptyE :=
  (synthesizeFunSemITree? noPol cs6cProg fnEnv (SafeFunDecl.ofDecl mainCs6cDecl).toSymbolicFunDecl 120).get (fSemMainCs6c_some fnEnv)
noncomputable def cs6cSafeFnEnv : FnEnv EmptyE := fun nm =>
  if nm == "result_is_ok" then some fSemResultIsOk0 else if nm == "may_panic_mut" then some fSemMayPanicMutInt
  else if nm == "cleanup_mut" then some fSemCleanupMutInt else if nm == "with_cleanup_unwind" then some fSemWcuInt
  else if nm == "run_guarded_mut" then some fSemRgmInt else if nm == "main_cs6c" then some (fSemMainCs6c cs6cMainBaseEnv) else none
noncomputable def cs6cLP : LinkedProgNested EmptyE :=
  { externFuns := [cs6cCuExtern], safeFuns := cs6cSafeFuns, safeFnEnv := cs6cSafeFnEnv }

private theorem rgmInt_wf : FunDeclFlatSubstWF runGuardedMutGenDecl θ_cs6c := by
  refine ⟨validTySubstBool_sound (by decide), by decide, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, rfl, ?_, rfl, rfl, by decide, by decide, rfl, by decide⟩
  all_goals intro tp htp; simp [runGuardedMutGenDecl] at htp; subst htp
  · intro hnb; cases hnb
  · intro _; rfl
  · intro _ hr; cases hr
  · intro tp' htp' hne _; simp [runGuardedMutGenDecl] at htp'; subst htp'; exact absurd rfl hne
  · intro hnb; cases hnb
  · intro hnb; cases hnb
private theorem wcuInt_wf : FunDeclFlatSubstWF withCleanupUnwindGenDecl θ_cs6c := by
  refine ⟨validTySubstBool_sound (by decide), by decide, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, rfl, ?_, rfl, rfl, by decide, by decide, rfl, by decide⟩
  all_goals intro tp htp; simp [withCleanupUnwindGenDecl] at htp; subst htp
  · intro hnb; cases hnb
  · intro _; rfl
  · intro _ hr; cases hr
  · intro tp' htp' hne _; simp [withCleanupUnwindGenDecl] at htp'; subst htp'; exact absurd rfl hne
  · intro hnb; cases hnb
  · intro hnb; cases hnb

private abbrev cs6cTps : List TyParamDecl := [{ id := 0, noBorrows := true }]
private theorem explicitRegScoped_noBorrows0 (r : LLBC.RegionVar) : SubstInstSig.ExplicitRegScoped cs6cTps θ_cs6c r :=
  ⟨fun tp htp => by simp [cs6cTps] at htp; subst htp; simp, fun tp htp => by simp [cs6cTps] at htp; subst htp; intro h; cases h⟩

private theorem cs6c_call_valid (fnName : LLBC.FunName) (sig : GFunSig) (tyInst : TyVar → GTy)
    (Ω_n : GState) (argVals : List GVal) (fd : LLBCSharp.FunDecl)
    (hfind : cs6cProg.findFun? fnName = some fd := by decide)
    (hregs : fd.regions = (sig.regions.map id ++ implicitRegsGen cs6cTps).flatMap (mapRegion cs6cTps θ_cs6c) := by decide)
    (hparams : fd.params.map Prod.snd = (sig.params.map (fun (_, τ) => mapRegionsGTy id (substGTyGen tyInst τ))).map (substGTySym θ_cs6c) := by decide)
    (hret : fd.retTy = substGTySym θ_cs6c (mapRegionsGTy id (substGTyGen tyInst sig.retTy)) := by decide)
    (hout : fd.outlives = [] := by decide) (hpure : fd.isPureShrCallee = (sig.pureShrOk && !sig.emitBack) := by decide)
    (hnv : ∀ v ∈ argVals, v.noRawPtrRegionsOf cs6cTps = true := by decide)
    (hnt : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy id (substGTyGen tyInst τ)), τ.noRawPtrRegionsOf cs6cTps = true := by decide)
    (hsh : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy id (substGTyGen tyInst τ)), τ.nestedMutShapeOkGen cs6cTps = true := by decide)
    (hp_reg : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy id (substGTyGen tyInst τ)),
      ∀ r, τ.containsRegion cs6cTps r = true → r = LLBCSharp.staticRegion ∨ r ∈ sig.regions.map id ++ implicitRegsGen cs6cTps)
    (hr_sh : (mapRegionsGTy id (substGTyGen tyInst sig.retTy)).nestedMutShapeOkGen cs6cTps = true := by decide)
    (hr_reg : ∀ r, (mapRegionsGTy id (substGTyGen tyInst sig.retTy)).containsRegion cs6cTps r = true →
      r = LLBCSharp.staticRegion ∨ r ∈ sig.regions.map id ++ implicitRegsGen cs6cTps)
    (hnoProj : Ω_n.abs.all (fun A => A.projs.isEmpty) = true := by decide)
    (hnoEdges : Ω_n.abs.all (fun A => (A.waitsOn ++ A.edgeOutIds).isEmpty) = true := by decide)
    (hni : LLBCSharp.nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = [] := by decide) :
    (∀ tp ∈ cs6cTps, tp.noBorrows = false → SubstInstSig.flatTvarShapeOk false (LLBCSharp.toSymbolicTy (θ_cs6c tp.id)) = true) ∧
    (∀ tp ∈ cs6cTps, (LLBCSharp.toSymbolicTy (θ_cs6c tp.id)).noNestedMutInSum = true) ∧
    ∃ fd', cs6cProg.findFun? fnName = some fd' ∧
      fd'.regions = (sig.regions.map id ++ implicitRegsGen cs6cTps).flatMap (mapRegion cs6cTps θ_cs6c) ∧
      fd'.params.map Prod.snd = (sig.params.map (fun (_, τ) => mapRegionsGTy id (substGTyGen tyInst τ))).map (substGTySym θ_cs6c) ∧
      fd'.retTy = substGTySym θ_cs6c (mapRegionsGTy id (substGTyGen tyInst sig.retTy)) ∧
      fd'.outlives = [] ∧ fd'.isPureShrCallee = (sig.pureShrOk && !sig.emitBack) ∧
      (∀ r ∈ sig.regions.map id, SubstInstSig.ExplicitRegScoped cs6cTps θ_cs6c r) ∧
      (∀ v ∈ argVals, v.noRawPtrRegionsOf cs6cTps = true) ∧
      (∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy id (substGTyGen tyInst τ)), τ.noRawPtrRegionsOf cs6cTps = true) ∧
      (∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy id (substGTyGen tyInst τ)), τ.nestedMutShapeOkGen cs6cTps = true) ∧
      (∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy id (substGTyGen tyInst τ)), ∀ ρ ∈ τ.allExplicitRegions, SubstInstSig.ExplicitRegScoped cs6cTps θ_cs6c ρ) ∧
      (∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy id (substGTyGen tyInst τ)),
        ∀ r, τ.containsRegion cs6cTps r = true → r = LLBCSharp.staticRegion ∨ r ∈ sig.regions.map id ++ implicitRegsGen cs6cTps) ∧
      (mapRegionsGTy id (substGTyGen tyInst sig.retTy)).nestedMutShapeOkGen cs6cTps = true ∧
      (∀ ρ ∈ (mapRegionsGTy id (substGTyGen tyInst sig.retTy)).allExplicitRegions, SubstInstSig.ExplicitRegScoped cs6cTps θ_cs6c ρ) ∧
      (∀ r, (mapRegionsGTy id (substGTyGen tyInst sig.retTy)).containsRegion cs6cTps r = true →
        r = LLBCSharp.staticRegion ∨ r ∈ sig.regions.map id ++ implicitRegsGen cs6cTps) ∧
      (∀ tp ∈ cs6cTps, tp.noBorrows = false → ∀ r_tp ∈ tp.implicitRegion,
        ((mapRegionsGTy id (substGTyGen tyInst sig.retTy)).nestedMutInnerDataTysGen cs6cTps r_tp).isEmpty = false →
        ∀ c ∈ (substGTySym θ_cs6c (.tvar tp.id)).allRegions,
          LLBCSharp.giveBackDataTy? [c] (substGTySym θ_cs6c (.tvar tp.id)) = some (LLBCSharp.eraseTyData (substGTySym θ_cs6c (.tvar tp.id)))) ∧
      (∀ A ∈ Ω_n.abs, ∀ σ τ R, GAbsProj.projLoans σ τ R ∈ A.projs →
        τ.nestedMutShapeOkGen cs6cTps = true ∧ (∀ ρ ∈ τ.allExplicitRegions, SubstInstSig.ExplicitRegScoped cs6cTps θ_cs6c ρ) ∧
        (∀ r, τ.containsRegion cs6cTps r = true → SubstGInstSig.ScopedReg cs6cTps θ_cs6c r) ∧
        (∀ r ∈ R, SubstGInstSig.ScopedReg cs6cTps θ_cs6c r) ∧ (∀ r ∈ R, τ.containsRegion cs6cTps r = true)) ∧
      (∀ A ∈ Ω_n.abs, ∀ id ∈ A.waitsOn ++ A.edgeOutIds, ¬ Ω_n.FreshAbsId id) ∧
      LLBCSharp.nestedInnerRegionsOf fd'.regions (fd'.params.map Prod.snd) fd'.retTy = [] := by
  refine ⟨by decide, by decide, fd, hfind, hregs, hparams, hret, hout, hpure,
    (fun r _ => explicitRegScoped_noBorrows0 r), hnv, hnt, hsh, (fun _ _ ρ _ => explicitRegScoped_noBorrows0 ρ),
    hp_reg, hr_sh, (fun ρ _ => explicitRegScoped_noBorrows0 ρ), hr_reg,
    (fun tp htp hnb => by simp [cs6cTps] at htp; subst htp; cases hnb), ?_, ?_, hni⟩
  · intro A hA _ _ _ hp; rw [List.isEmpty_iff.mp (List.all_eq_true.mp hnoProj A hA)] at hp; cases hp
  · intro A hA id hid; rw [List.isEmpty_iff.mp (List.all_eq_true.mp hnoEdges A hA)] at hid; cases hid

private theorem rgmInt_hbc (fnEnv : FnEnv EmptyE) :
    BorrowChecksSafeNested cs6cProg fnEnv runGuardedMutIntSafeDecl.toSymbolicFunDecl (rgmIntSem fnEnv) := by
  refine borrowChecksSafeNested_of_genDeriv_flat_with
    (noReorgHint _) (noRelHint _) cs6cProg fnEnv θ_cs6c rgmInt_wf runGuardedMutGenDeriv rgmFinalHint ?_ ?_
    (hexit_panic_v := fun p hp hpan => by
      dsimp only [GenDeriv.SOf, runGuardedMutGenDeriv] at hp hpan; rw [List.mem_singleton] at hp; subst hp; cases hpan)
  · dsimp only [runGuardedMutGenDeriv, GenDeriv.hevalOf, rgm_eval, rgm_step1, rgm_step2, symEvalStmtGen_valid, symEvalContGen_valid]
    refine ⟨⟨⟨rfl, trivial⟩, cs6c_call_valid _ _ _ _ _ cs6cCuStub
      (hp_reg := fun τ hτ r hr => by
        simp [gCatchUnwindMutSig, rg_tyInst_cu, mapRegionsGTy, substGTyGen] at hτ; subst hτ
        by_cases h0 : r = 0; · subst h0; exact Or.inr (by decide)
        · simp [GTy.containsRegion, h0] at hr)
      (hr_reg := fun r hr => by cases hr)⟩,
      ⟨⟨trivial, trivial⟩, ⟨fun _ => rfl, trivial⟩,
       ⟨⟨⟨rfl, trivial⟩, cs6c_call_valid _ _ _ _ _ (SafeFunDecl.ofDecl (resultIsOkDecl [])).toSymbolicFunDecl
         (hp_reg := fun τ hτ r hr => by simp [gResultIsOkSig, mapRegionsGTy, substGTyGen] at hτ; subst hτ; cases hr)
         (hr_reg := fun r hr => by cases hr)⟩, trivial, trivial⟩⟩, trivial⟩
  · intro p hp hret; dsimp only [GenDeriv.SOf, runGuardedMutGenDeriv] at hp; rw [List.mem_singleton] at hp; subst hp
    dsimp only [pickFinalRet, runGuardedMutGenDeriv, GenDeriv.absIdsOf, GenDeriv.A_extOf,
      GenDeriv.P_extOf, GenDeriv.M_extOf, GenDeriv.Ω₀Of, GenDeriv.hinitOf, GenDeriv.hexitOf]
    rw [pickFinal_some rgmFinalHint_exit]; exact ⟨rfl, stateRelValidBool_sound _ _ _ _ (by decide)⟩

private theorem wcuInt_hbc (fnEnv : FnEnv EmptyE) :
    BorrowChecksSafeNested cs6cProg fnEnv withCleanupUnwindIntSafeDecl.toSymbolicFunDecl (wcuIntSem fnEnv) := by
  refine borrowChecksSafeNested_of_genDeriv_flat_with
    (noReorgHint _) (noRelHint _) cs6cProg fnEnv θ_cs6c wcuInt_wf withCleanupUnwindGenDeriv wcuFinalHint
    ?_ ?_ (finalPanicHint := wcuFinalPanicHint) (hexit_panic_v := ?_)
  · dsimp only [withCleanupUnwindGenDeriv, GenDeriv.hevalOf, wcu_eval, wcu_step1, wcu_step2,
      wcu_unw_eval, wcu_step3, symEvalStmtGen_valid, symEvalContGen_valid]
    refine ⟨trivial,
      ⟨⟨⟨⟨rfl, trivial⟩, cs6c_call_valid _ _ _ _ _ (SafeFunDecl.ofDecl mayPanicMutIntDecl).toSymbolicFunDecl
          (hp_reg := fun τ hτ r hr => by
            simp [gMayPanicMutSig, mapRegionsGTy, substGTyGen] at hτ; subst hτ
            by_cases h0 : r = 0; · subst h0; exact Or.inr (by decide)
            · simp [GTy.containsRegion, h0] at hr) (hr_reg := fun r hr => by cases hr)⟩,
        ⟨⟨trivial, trivial⟩, ⟨fun _ => rfl, trivial⟩,
         ⟨⟨⟨⟨rfl, trivial⟩, cs6c_call_valid _ _ _ _ _ (SafeFunDecl.ofDecl cleanupMutIntDecl).toSymbolicFunDecl
            (hp_reg := fun τ hτ r hr => by
              simp [gCleanupMutSig, mapRegionsGTy, substGTyGen] at hτ; subst hτ
              by_cases h0 : r = 0; · subst h0; exact Or.inr (by decide)
              · simp [GTy.containsRegion, h0] at hr) (hr_reg := fun r hr => by cases hr)⟩, trivial⟩,
          ⟨⟨trivial, trivial⟩, ⟨fun _ => rfl, trivial⟩, trivial⟩, trivial⟩⟩⟩,
       ⟨⟨⟨trivial, trivial, trivial⟩, ⟨fun _ => rfl, trivial, trivial⟩, ⟨trivial, trivial, trivial⟩⟩, trivial⟩⟩, trivial⟩
  · intro p hp hret; dsimp only [GenDeriv.SOf, withCleanupUnwindGenDeriv] at hp
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp; rcases hp with rfl | rfl
    · dsimp only [pickFinalRet, withCleanupUnwindGenDeriv, GenDeriv.absIdsOf, GenDeriv.A_extOf,
        GenDeriv.P_extOf, GenDeriv.M_extOf, GenDeriv.Ω₀Of, GenDeriv.hinitOf, GenDeriv.hexitOf]
      rw [pickFinal_some wcuFinalHint_exit]; exact ⟨rfl, stateRelValidBool_sound _ _ _ _ (by decide)⟩
    · cases hret
  · intro p hp hpan; dsimp only [GenDeriv.SOf, withCleanupUnwindGenDeriv] at hp
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp; rcases hp with rfl | rfl
    · cases hpan
    · dsimp only [pickFinalPanic, withCleanupUnwindGenDeriv, GenDeriv.absIdsOf, GenDeriv.A_extOf,
        GenDeriv.P_extOf, GenDeriv.M_extOf, GenDeriv.Ω₀Of, GenDeriv.hinitOf, GenDeriv.hexitOf]
      rw [pickFinalPanicCore_some wcuFinalPanicHint_exit]; exact ⟨rfl, stateRelValidBool_sound _ _ _ _ (by decide)⟩

private theorem fSemResultIsOk0_wp {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢ LeanDev.ITree.Iris.wp (GF := GF) (E := EmptyE) MagicSpecs.empty ⊤
        (fSemResultIsOk0 [.inr (.lit .unit)]) (fun r => iprop(⌜r = .inl (.lit (.bool false), [])⌝)) := by
  istart; unfold fSemResultIsOk0; dsimp only [Option.get]; step_wp_itree
private theorem fSemMayPanicMutInt_wp {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] (x : Int) :
    ⊢ LeanDev.ITree.Iris.wp (GF := GF) (E := EmptyE) MagicSpecs.empty ⊤ (fSemMayPanicMutInt [.lit (.int x)])
        (fun r => iprop(∃ b, ⌜r = .inr [b]⌝ ∗ LeanDev.ITree.Iris.wp MagicSpecs.empty ⊤ (b []) (fun outs => iprop(⌜outs = [.lit (.int 20)]⌝)))) := by
  istart; unfold fSemMayPanicMutInt; dsimp only [Option.get]; step_wp_itree; imodintro; iexists _; isplitl []; · ipureintro; rfl
  step_wp_itree
private theorem fSemCleanupMutInt_wp {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢ LeanDev.ITree.Iris.wp (GF := GF) (E := EmptyE) MagicSpecs.empty ⊤ (fSemCleanupMutInt [.lit (.int 20)])
        (fun r => iprop(∃ b, ⌜r = .inl (.lit .unit, [b])⌝ ∗ LeanDev.ITree.Iris.wp MagicSpecs.empty ⊤ (b []) (fun outs => iprop(⌜outs = [.lit (.int 42)]⌝)))) := by
  istart; unfold fSemCleanupMutInt; dsimp only [Option.get]; step_wp_itree; imodintro; iexists _; isplitl []; · ipureintro; rfl
  step_wp_itree

private theorem wcuInt_wp_gen {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (fnEnv : FnEnv EmptyE) (hmp : fnEnv "may_panic_mut" = some fSemMayPanicMutInt)
    (hcl : fnEnv "cleanup_mut" = some fSemCleanupMutInt) (x : Int) :
    ⊢ LeanDev.ITree.Iris.wp (GF := GF) (E := EmptyE) MagicSpecs.empty ⊤ (wcuIntSem fnEnv [.lit (.int x)])
        (fun r => iprop(∃ b, ⌜r = .inr [b]⌝ ∗ LeanDev.ITree.Iris.wp MagicSpecs.empty ⊤ (b []) (fun outs => iprop(⌜outs = [.lit (.int 42)]⌝)))) := by
  istart; unfold wcuIntSem synthGenFnSemFlat; (conv => arg 2; arg 3; congr; · whnf)
  step_wp_itree; rw [hmp]; dsimp only; wp_bind; wp_step_later
  iapply (LeanDev.ITree.Iris.wp_wand (MSpecs := MagicSpecs.empty) (M := ⊤)
    (Φ₁ := fun r => iprop(∃ b, ⌜r = .inr [b]⌝ ∗ LeanDev.ITree.Iris.wp MagicSpecs.empty ⊤ (b []) (fun outs => iprop(⌜outs = [.lit (.int 20)]⌝)))))
  · iintro %r1 ⟨%b1, %hr1, Hb1⟩; subst hr1; step_wp_itree; wp_bind
    iapply (LeanDev.ITree.Iris.wp_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 20)]⌝))) $$ [] Hb1
    iintro %outs1 %houts1; subst houts1; step_wp_itree; rw [hcl]; dsimp only; wp_bind; wp_step_later
    iapply (LeanDev.ITree.Iris.wp_wand (MSpecs := MagicSpecs.empty) (M := ⊤)
      (Φ₁ := fun r => iprop(∃ b, ⌜r = .inl (.lit .unit, [b])⌝ ∗ LeanDev.ITree.Iris.wp MagicSpecs.empty ⊤ (b []) (fun outs => iprop(⌜outs = [.lit (.int 42)]⌝)))))
    · iintro %r2 ⟨%b2, %hr2, Hb2⟩; subst hr2; step_wp_itree; wp_bind
      iapply (LeanDev.ITree.Iris.wp_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 42)]⌝))) $$ [] Hb2
      iintro %outs2 %houts2; subst houts2; step_wp_itree; imodintro; iexists _; isplitl []; · ipureintro; rfl
      step_wp_itree
    · exact fSemCleanupMutInt_wp
  · exact fSemMayPanicMutInt_wp x

private theorem rgmInt_wp_gen {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (fnEnv : FnEnv EmptyE) (hcu : fnEnv "catch_unwind_mut" = some cs6cCuExtern.fSem)
    (hok : fnEnv "result_is_ok" = some fSemResultIsOk0) (x : Int) :
    ⊢ LeanDev.ITree.Iris.wp (GF := GF) (E := EmptyE) MagicSpecs.empty ⊤ (rgmIntSem fnEnv [.lit (.int x)])
        (fun r => iprop(∃ b, ⌜r = .inl (.lit (.bool false), [b])⌝ ∗ LeanDev.ITree.Iris.wp MagicSpecs.empty ⊤ (b []) (fun outs => iprop(⌜outs = [.lit (.int 42)]⌝)))) := by
  istart; unfold rgmIntSem synthGenFnSemFlat; (conv => arg 2; arg 3; congr; · whnf)
  step_wp_itree; rw [hcu]; dsimp only [cs6cCuExtern, catchUnwindExtern]; wp_bind; wp_step_later; iapply wp_catchUnwindSem
  iapply (LeanDev.ITree.Iris.wp_wand (MSpecs := MagicSpecs.empty) (M := ⊤)
    (Φ₁ := fun r => iprop(∃ b, ⌜r = .inr [b]⌝ ∗ LeanDev.ITree.Iris.wp MagicSpecs.empty ⊤ (b []) (fun outs => iprop(⌜outs = [.lit (.int 42)]⌝)))))
  · iintro %r1 ⟨%b1, %hr1, Hb1⟩; subst hr1; imodintro; step_wp_itree; wp_bind
    iapply (LeanDev.ITree.Iris.wp_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 42)]⌝))) $$ [] Hb1
    iintro %outs1 %houts1; subst houts1; step_wp_itree; rw [hok]; dsimp only; wp_bind; wp_step_later
    iapply (LeanDev.ITree.Iris.wp_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ₁ := fun r => iprop(⌜r = .inl (.lit (.bool false), [])⌝)))
    · iintro %r2 %hr2; subst hr2; step_wp_itree; imodintro; iexists _; isplitl []; · ipureintro; rfl
      step_wp_itree
    · exact fSemResultIsOk0_wp
  · exact wcuInt_wp_gen _ rfl rfl x

private theorem mainCs6c_wp_gen {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (fnEnv : FnEnv EmptyE) (hrgm : fnEnv "run_guarded_mut" = some fSemRgmInt) :
    ⊢ LeanDev.ITree.Iris.wp (GF := GF) (E := EmptyE) MagicSpecs.empty ⊤
        (fSemMainCs6c fnEnv []) (fun r => iprop(⌜r = .inl (.lit (.int 42), [])⌝)) := by
  istart; unfold fSemMainCs6c; (conv => arg 2; arg 3; congr; · whnf)
  dsimp only [Option.get]; step_wp_itree; rw [hrgm]; dsimp only; wp_bind; wp_step_later
  iapply (LeanDev.ITree.Iris.wp_wand (MSpecs := MagicSpecs.empty) (M := ⊤)
    (Φ₁ := fun r => iprop(∃ b, ⌜r = .inl (.lit (.bool false), [b])⌝ ∗ LeanDev.ITree.Iris.wp MagicSpecs.empty ⊤ (b []) (fun outs => iprop(⌜outs = [.lit (.int 42)]⌝)))))
  · iintro %r1 ⟨%b1, %hr1, Hb1⟩; subst hr1; step_wp_itree; wp_bind
    iapply (LeanDev.ITree.Iris.wp_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 42)]⌝))) $$ [] Hb1
    iintro %outs1 %houts1; subst houts1; step_wp_itree
  · exact rgmInt_wp_gen _ rfl rfl 10

private theorem mainCs6c_hbc (fnEnv : FnEnv EmptyE) :
    BorrowChecksSafeNested cs6cProg fnEnv (SafeFunDecl.ofDecl mainCs6cDecl).toSymbolicFunDecl (fSemMainCs6c fnEnv) :=
  borrowChecksSafeNested_of_synthSome cs6cProg fnEnv _ 120 (fSemMainCs6c_some fnEnv)
private theorem cs6cSafeFuns_wf : ∀ fd ∈ cs6cSafeFuns, funDeclNestedSigWF fd.toSymbolicFunDecl = true := List.all_eq_true.mp (by decide)
private theorem cs6c_nodup : (cs6cLP.allSigs.map (·.name)).Nodup := by
  change ["result_is_ok", "may_panic_mut", "cleanup_mut", "with_cleanup_unwind", "run_guarded_mut", "main_cs6c", "catch_unwind_mut"].Nodup; decide
private theorem cs6c_fnEnv_eq (nm : String) :
    cs6cLP.fnEnv nm = if "catch_unwind_mut" == nm then some cs6cCuExtern.fSem else cs6cSafeFnEnv nm := by
  dsimp only [cs6cLP, LinkedProgNested.fnEnv, List.find?]
  have hname : cs6cCuExtern.sig.name = "catch_unwind_mut" := rfl
  rw [hname]; cases "catch_unwind_mut" == nm <;> rfl

private theorem cs6c_hbc : ∀ fd ∈ cs6cLP.safeFuns, ∃ f_sem, cs6cLP.fnEnv fd.decl.name = some f_sem ∧
    BorrowChecksSafeNested cs6cLP.toSymbolicProg cs6cLP.fnEnv fd.toSymbolicFunDecl f_sem := by
  have hprog_eq : cs6cLP.toSymbolicProg = cs6cProg := rfl
  have hn_wcu : withCleanupUnwindIntSafeDecl.decl.name = "with_cleanup_unwind" := rfl
  have hn_rgm : runGuardedMutIntSafeDecl.decl.name = "run_guarded_mut" := rfl
  intro fd hfd; rw [hprog_eq]; simp only [cs6cLP, cs6cSafeFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hfd
  rcases hfd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fSemResultIsOk0, by simp [cs6c_fnEnv_eq, cs6cSafeFnEnv, resultIsOkDecl],
      BorrowChecksSafeNested.congr_fnEnv (fun _ hfn => nomatch hfn) (borrowChecksSafeNested_of_synthSome cs6cProg (fun _ => none) _ 80 fSemResultIsOk0_some)⟩
  · exact ⟨fSemMayPanicMutInt, by simp [cs6c_fnEnv_eq, cs6cSafeFnEnv, mayPanicMutIntDecl],
      BorrowChecksSafeNested.congr_fnEnv (fun _ hfn => nomatch hfn) (borrowChecksSafeNested_of_synthSome cs6cProg (fun _ => none) _ 80 fSemMayPanicMutInt_some)⟩
  · exact ⟨fSemCleanupMutInt, by simp [cs6c_fnEnv_eq, cs6cSafeFnEnv, cleanupMutIntDecl],
      BorrowChecksSafeNested.congr_fnEnv (fun _ hfn => nomatch hfn) (borrowChecksSafeNested_of_synthSome cs6cProg (fun _ => none) _ 80 fSemCleanupMutInt_some)⟩
  · refine ⟨fSemWcuInt, by simp [cs6c_fnEnv_eq, cs6cSafeFnEnv, hn_wcu], BorrowChecksSafeNested.congr_fnEnv (fun fn hfn => ?_) (wcuInt_hbc _)⟩
    have hcf : withCleanupUnwindIntSafeDecl.toSymbolicFunDecl.body.calledFuns = ["may_panic_mut", "cleanup_mut"] := rfl
    rw [hcf] at hfn; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hfn; rcases hfn with rfl | rfl <;> simp [cs6c_fnEnv_eq, cs6cSafeFnEnv]
  · refine ⟨fSemRgmInt, by simp [cs6c_fnEnv_eq, cs6cSafeFnEnv, hn_rgm], BorrowChecksSafeNested.congr_fnEnv (fun fn hfn => ?_) (rgmInt_hbc _)⟩
    have hcf : runGuardedMutIntSafeDecl.toSymbolicFunDecl.body.calledFuns = ["catch_unwind_mut", "result_is_ok"] := rfl
    rw [hcf] at hfn; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hfn; rcases hfn with rfl | rfl <;> simp [cs6c_fnEnv_eq, cs6cSafeFnEnv]
  · refine ⟨fSemMainCs6c cs6cMainBaseEnv, by simp [cs6c_fnEnv_eq, cs6cSafeFnEnv, mainCs6cDecl], BorrowChecksSafeNested.congr_fnEnv (fun fn hfn => ?_) (mainCs6c_hbc cs6cMainBaseEnv)⟩
    have hcf : (SafeFunDecl.ofDecl mainCs6cDecl).toSymbolicFunDecl.body.calledFuns = ["run_guarded_mut"] := rfl
    rw [hcf] at hfn; simp only [List.mem_singleton] at hfn; subst hfn; simp [cs6c_fnEnv_eq, cs6cSafeFnEnv, cs6cMainBaseEnv]

private theorem cs6c_ext_sound [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS] : ∀ ef ∈ cs6cLP.externFuns,
    ExternFnBodySoundNested .NotStuck (fun _ => MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)) cs6cLP ef := by
  have hn_wcu : withCleanupUnwindIntSafeDecl.decl.sig.name = "with_cleanup_unwind" := rfl
  have hprog_eq : cs6cLP.toSymbolicProg = cs6cProg := rfl
  intro ef hef; simp only [cs6cLP, List.mem_singleton] at hef; subst hef
  exact catchUnwindExtern_sound_of_mem .NotStuck (fun _ => MagicSpecs.empty) cs6cLP
    fSemWcuInt "catch_unwind_mut" (List.Pairwise.cons (fun _ h => nomatch h) .nil) (List.mem_singleton.mpr rfl)
    (cbFd := withCleanupUnwindIntSafeDecl.toSymbolicFunDecl) (by rw [hprog_eq, hn_wcu]; decide) rfl
    (by simp [cs6c_fnEnv_eq, cs6cSafeFnEnv, withCleanupUnwindIntSafeDecl, withCleanupUnwindGenDecl, substGFunDecl, LLBC.FunDecl.sig])

/-- Closed `.NotStuck` adequacy for `cs6c`: lowers `run_guarded_mut<'0, T>` AND
    `with_cleanup_unwind<'0, T>` at `T = Int` via `SubstTop`, executes `with_cleanup_unwind`'s
    polymorphic `onUnwind` cleanup edge live under `catch_unwind_mut`, and observes
    `ok == false` and `x == 42` (`20 + 22`). -/
theorem cs6c_run_guarded_mut_t_int_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main_cs6c" [])
      (initPLProgRtState cs6cLP.toPLProg) (fun v _ => v = .val [.lit (.int 42)]) := by
  have hext_wf : ∀ ef ∈ cs6cLP.externFuns, ef.WellFormed := by
    intro ef hef; simp only [cs6cLP, List.mem_singleton] at hef; subst hef; exact catchUnwindExtern_wf fSemWcuInt "catch_unwind_mut"
  have hfind_sig : cs6cLP.findSig? mainCs6cDecl.sig.name = some mainCs6cDecl.sig := by
    dsimp only [cs6cLP, cs6cSafeFuns, LinkedProgNested.findSig?, LinkedProgNested.allSigs]
    have h1 : (resultIsOkDecl []).name = "result_is_ok" := rfl
    have h2 : mayPanicMutIntDecl.name = "may_panic_mut" := rfl
    have h3 : cleanupMutIntDecl.name = "cleanup_mut" := rfl
    have h4 : withCleanupUnwindIntSafeDecl.decl.name = "with_cleanup_unwind" := rfl
    have h5 : runGuardedMutIntSafeDecl.decl.name = "run_guarded_mut" := rfl
    have h6 : mainCs6cDecl.name = "main_cs6c" := rfl
    simp [List.find?, LLBC.FunDecl.sig, h1, h2, h3, h4, h5, h6]
  refine pl_adequate_lit_of_linkedProgNested_wp (GF := LLBC.Iris.LLBCS)
    (lp := cs6cLP) cs6c_nodup hext_wf cs6cSafeFuns_wf cs6c_hbc (.int 42) (sig := mainCs6cDecl.sig) hfind_sig rfl rfl
    (f_sem := fSemMainCs6c cs6cMainBaseEnv) (by simp [cs6c_fnEnv_eq, cs6cSafeFnEnv, mainCs6cDecl, LLBC.FunDecl.sig]) (fun [_] _ => ?_) rfl
  imodintro; iexists (fun _ => MagicSpecs.empty); isplitl []
  · ipureintro; exact cs6c_ext_sound
  · iapply (LeanDev.ITree.Iris.wp_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ₁ := fun r => iprop(⌜r = .inl (.lit (.int 42), [])⌝)))
    · iintro %r %hr; ipureintro; subst hr; rfl
    · exact mainCs6c_wp_gen cs6cMainBaseEnv rfl

/-! ### 3.2 `cs6a`: `run_guarded<&'0 mut Int>` via `SubstTopExpandCall` -/

private abbrev cs6LoanOf : LLBCSharp.SymId → LLBC.Loan := fun σ => σ + 100
private theorem cs6LoanOf_inj : Function.Injective cs6LoanOf := fun _ _ h => Nat.add_right_cancel (h : _ + 100 = _ + 100)

private theorem mergeConcreteValid_oneStep_helper {tps : List TyParamDecl} {θ : TySubst} {r_c : LLBC.RegionVar}
    {Ω_l : GState} {A₀ A₁ A_out : GRegionAbs} {ℓ₀ ℓ₁ : LLBC.Loan}
    (hner₀ : A₀.isErased tps θ = false) (hner₁ : A₁.isErased tps θ = false)
    (hnoEdge : ∀ B ∈ Ω_l.abs, B.absId ≠ A₀.absId → B.absId ≠ A₁.absId → A₀.absId ∉ B.edgeOutIds ∧ A₁.absId ∉ B.edgeOutIds)
    (hnoWC : ∀ B ∈ Ω_l.abs, A_out.absId ∉ B.waitsOn ∧ A_out.absId ∉ B.edgeOutIds)
    (hdisjReg : ∀ r₁ ∈ A₀.regions ++ A₁.regions, ∀ r₂ ∈ A₀.regions ++ A₁.regions, r₁ ≠ r₂ → ∀ c ∈ mapRegion tps θ r₁, c ∉ mapRegion tps θ r₂)
    (hnoRaw : ∀ σ τ R, GAbsProj.projLoans σ τ R ∈ A₀.projs → τ.noRawPtrRegionsOf tps = true)
    (hfind₀ : (substGStateWith true cs6LoanOf tps θ Ω_l).findAbs? A₀.absId =
      some { absId := A₀.absId, regions := [r_c], vals := [.borrowMut ℓ₀ (.ignored .int), .loanMut ℓ₁ .int], projs := [], waitsOn := [], edgeOutTys := [], noPureShr := false })
    (hfind₁ : (substGStateWith true cs6LoanOf tps θ Ω_l).findAbs? A₁.absId =
      some { absId := A₁.absId, regions := [r_c], vals := [.borrowMut ℓ₁ (.ignored .int)], projs := [], waitsOn := [], edgeOutTys := [], noPureShr := false })
    (hsubA : substGRegionAbsWith? true cs6LoanOf tps θ
      ((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId ++ [A_out.absId]) A_out =
      some { absId := A_out.absId, regions := [r_c], vals := [.borrowMut ℓ₀ (.ignored .int)], projs := [], waitsOn := [], edgeOutTys := [], noPureShr := false })
    (hfresh : ((substGStateWith true cs6LoanOf tps θ Ω_l).removeAbs A₀.absId |>.removeAbs A₁.absId).FreshLoan ℓ₁)
    (hne01 : ℓ₀ ≠ ℓ₁) (hnoPend : ∀ C ∈ (substGStateWith true cs6LoanOf tps θ Ω_l).abs, ∀ p ∈ C.projs, p.isPending = false) :
    MergeConcreteValid true cs6LoanOf tps θ Ω_l A₀ A₁ A_out false false := by
  constructor
  · intro h; cases h <;> contradiction
  · right; refine ⟨hner₀, hner₁, hnoEdge, hnoWC, hdisjReg, hnoRaw, (fun h => by cases h), ?_⟩
    dsimp only; rw [hfind₀, hfind₁, hsubA]; simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, (fun h => False.elim h), (fun h => False.elim h), ?_⟩
    · intro ℓ h0 _; simp [LLBCSharp.RegionAbs.containsBorrowShrRes, LLBCSharp.Val.containsBorrowShrRes] at h0
    · intro ℓ h0 _
      simp only [LLBCSharp.RegionAbs.containsLoanMut, List.any_cons, List.any_nil, Bool.or_false,
        LLBCSharp.Val.containsLoanMut, beq_iff_eq, Bool.false_or] at h0
      subst h0; refine ⟨hfresh, ?_⟩
      simp [LLBCSharp.RegionAbs.containsLoan, LLBCSharp.RegionAbs.containsValsLoan, LLBCSharp.RegionAbs.containsProjsLoan, LLBCSharp.Val.containsLoan, hne01.symm]
    · intro ℓ _ _; rfl
    · intro _ _ _ _ _ hp _; cases hp
    · intro p hp; cases hp
    · intro ℓ τ R ⟨C, hC, hmem⟩ _; cases hnoPend C hC _ hmem
    · intro ℓ τ R ⟨C, hC, hmem⟩ _; cases hnoPend C hC _ hmem
    · intro _ p hp; cases hp

def θ_cs6a : TySubst := fun _ => .refMut 0 .int
def runGuardedMutEnvSafeDecl : SafeFunDecl := substGFunDecl θ_cs6a runGuardedGenDecl
def cbCs6aDecl : LLBC.FunDecl :=
  let (x, ret) := (Var.of "x" (.refMut 0 .int), Var.of "ret" .unit)
  { name := "cb_cs6a", regions := [0], params := [x.decl], locals := [], retVar := ret, retTy := .unit,
    body := seq [x.deref.assign_to (i 42), .panic] }
def mainCs6aDecl : LLBC.FunDecl :=
  let (x, ok, env) := (Var.of "x" .int, Var.of "ok" .bool, Var.of "env" (.refMut 0 .int))
  let (c1, c2, ret) := (Var.of "c1" .bool, Var.of "c2" .bool, Var.of "ret" .int)
  { name := "main_cs6a", regions := [0], params := [], locals := [x.decl, env.decl, ok.decl, c1.decl, c2.decl],
    retVar := ret, retTy := .int,
    body := seq [x.assign_to (i 10), env.assign_to (x.borrowed Mut), call ok "run_guarded" [env.moved],
      c1.assign_to (.unop .not ok.copied), assert_ c1.copied, c2.assign_to (x.copied.eq (i 42)),
      assert_ c2.copied, ret.assign_to x.copied, .ret] }
def cs6aCuStub : LLBCSharp.FunDecl := ExternFunNested.stubOfSig (catchUnwindSig cbCs6aDecl.sig "catch_unwind")
def cs6aSafeFuns : List SafeFunDecl :=
  [SafeFunDecl.ofDecl (resultIsOkRefDecl [9, 0]), SafeFunDecl.ofDecl cbCs6aDecl, runGuardedMutEnvSafeDecl, SafeFunDecl.ofDecl mainCs6aDecl]
def cs6aProg : LLBCSharp.Prog := SafeProg.toSymbolicProg cs6aSafeFuns ++ [cs6aCuStub]
private theorem fSemResultIsOk_cs6a_some :
    (synthesizeFunSemITree? (E := EmptyE) noPol cs6aProg (fun _ => none)
      (SafeFunDecl.ofDecl (resultIsOkRefDecl [9, 0])).toSymbolicFunDecl 80).isSome = true := by decide
def fSemResultIsOk_cs6a : FnSem EmptyE :=
  (synthesizeFunSemITree? noPol cs6aProg (fun _ => none) (SafeFunDecl.ofDecl (resultIsOkRefDecl [9, 0])).toSymbolicFunDecl 80).get fSemResultIsOk_cs6a_some
private theorem fSemCbCs6a_some :
    (synthesizeFunSemITree? (E := EmptyE) noPol cs6aProg (fun _ => none)
      (SafeFunDecl.ofDecl cbCs6aDecl).toSymbolicFunDecl 80).isSome = true := by decide
def fSemCbCs6a : FnSem EmptyE :=
  (synthesizeFunSemITree? noPol cs6aProg (fun _ => none) (SafeFunDecl.ofDecl cbCs6aDecl).toSymbolicFunDecl 80).get fSemCbCs6a_some
noncomputable def cs6aCuExtern : ExternFunNested EmptyE := catchUnwindExtern cbCs6aDecl.sig fSemCbCs6a "catch_unwind"
noncomputable def rgMutEnvSem (fnEnv : FnEnv EmptyE) : FnSem EmptyE :=
  synthGenFnSemFlatExpandCall cs6LoanOf (noReorgHint _) (noRelHint _) cs6aProg fnEnv θ_cs6a runGuardedGenDeriv rgFinalHint
noncomputable def fSemRgMutEnv : FnSem EmptyE :=
  rgMutEnvSem (fun nm => if nm == "catch_unwind" then some cs6aCuExtern.fSem else if nm == "result_is_ok_ref" then some fSemResultIsOk_cs6a else none)
private noncomputable def cs6aMainBaseEnv : FnEnv EmptyE := fun nm => if nm == "run_guarded" then some fSemRgMutEnv else none
private theorem fSemMainCs6a_some (fnEnv : FnEnv EmptyE) :
    (synthesizeFunSemITree? noPol cs6aProg fnEnv (SafeFunDecl.ofDecl mainCs6aDecl).toSymbolicFunDecl 120).isSome = true := rfl
def fSemMainCs6a (fnEnv : FnEnv EmptyE) : FnSem EmptyE :=
  (synthesizeFunSemITree? noPol cs6aProg fnEnv (SafeFunDecl.ofDecl mainCs6aDecl).toSymbolicFunDecl 120).get (fSemMainCs6a_some fnEnv)
noncomputable def cs6aSafeFnEnv : FnEnv EmptyE := fun nm =>
  if nm == "result_is_ok_ref" then some fSemResultIsOk_cs6a else if nm == "cb_cs6a" then some fSemCbCs6a
  else if nm == "run_guarded" then some fSemRgMutEnv else if nm == "main_cs6a" then some (fSemMainCs6a cs6aMainBaseEnv) else none
noncomputable def cs6aLP : LinkedProgNested EmptyE :=
  { externFuns := [cs6aCuExtern], safeFuns := cs6aSafeFuns, safeFnEnv := cs6aSafeFnEnv }

private theorem rgMutEnv_wf : FunDeclFlatSubstWFExpand runGuardedGenDecl θ_cs6a := by
  refine ⟨validTySubstBool_sound (by decide), by decide, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, rfl, ?_, rfl, by decide, by decide, by decide, by decide, by decide⟩
  · intro tp htp _; simp [runGuardedGenDecl] at htp; subst htp; exact ⟨10, rfl⟩
  · intro tp htp hnb; simp [runGuardedGenDecl] at htp; subst htp; cases hnb
  · intro tp htp r_tp hr; simp [runGuardedGenDecl] at htp; subst htp; cases hr; decide
  · intro tp htp tp' htp' hne _; simp [runGuardedGenDecl] at htp htp'; subst htp htp'; exact absurd rfl hne
  · intro tp htp _; simp [runGuardedGenDecl] at htp; subst htp; decide
  · intro tp htp _ _; simp [runGuardedGenDecl] at htp; subst htp; rfl

private theorem rg_Ω_er_c_abs : (substGStateWith true cs6LoanOf runGuardedGenDecl.tyParams θ_cs6a rg_Ω_er).abs =
    [{ absId := 1, regions := [0], vals := [.borrowMut 101 (.ignored .int), .loanMut 100 .int], projs := [], waitsOn := [], edgeOutTys := [], noPureShr := false },
     { absId := 2, regions := [0], vals := [.borrowMut 100 (.ignored .int)], projs := [], waitsOn := [], edgeOutTys := [], noPureShr := false }] := by decide

private theorem rgMutEnv_hbc (fnEnv : FnEnv EmptyE) :
    BorrowChecksSafeNested cs6aProg fnEnv runGuardedMutEnvSafeDecl.toSymbolicFunDecl (rgMutEnvSem fnEnv) := by
  refine borrowChecksSafeNested_of_genDeriv_flat_expand_call_with cs6LoanOf (noReorgHint _) (noRelHint _)
    cs6aProg fnEnv θ_cs6a cs6LoanOf_inj rgMutEnv_wf runGuardedGenDeriv rgFinalHint
    (fun σ => by dsimp only [GenDeriv.Ω₀Of, runGuardedGenDeriv, GState.FreshLoan, GState.containsLoan, rg_Ω₀]; conv => lhs; whnf)
    ?_ ?_ (hexit_panic_v := fun p hp hpan => by
      dsimp only [GenDeriv.SOf, runGuardedGenDeriv] at hp; rw [List.mem_singleton] at hp; subst hp; cases hpan)
  · have hreg10 : ∀ r, (GTy.tvar 0).containsRegion runGuardedGenDecl.tyParams r = true →
        r ∈ ([] : List LLBC.RegionVar) ++ implicitRegsGen runGuardedGenDecl.tyParams := by
      intro r hr; dsimp [runGuardedGenDecl, GTy.containsRegion] at hr; simp at hr; subst hr; decide
    have hsc10 : SubstGInstSig.ScopedReg runGuardedGenDecl.tyParams θ_cs6a 10 :=
      Or.inr ⟨{ id := 0, implicitRegion := some 10 }, List.mem_singleton.mpr rfl, rfl, rfl⟩
    have hexp9 : SubstInstSig.ExplicitRegScoped runGuardedGenDecl.tyParams θ_cs6a 9 :=
      ⟨fun tp htp => by simp [runGuardedGenDecl] at htp; subst htp; decide,
       fun tp htp => by simp [runGuardedGenDecl] at htp; subst htp; decide⟩
    have hft : ∀ tp ∈ runGuardedGenDecl.tyParams, tp.noBorrows = false →
        SubstInstSig.flatTvarShapeOk true (LLBCSharp.toSymbolicTy (θ_cs6a tp.id)) = true := by
      intro tp htp _; simp [runGuardedGenDecl] at htp; subst htp; decide
    have hproj_ok : ∀ {σ τ R}, GAbsProj.projLoans σ τ R ∈ rg_init_abs.projs →
        τ.nestedMutShapeOkGen runGuardedGenDecl.tyParams = true ∧
        (∀ ρ ∈ τ.allExplicitRegions, SubstInstSig.ExplicitRegScoped runGuardedGenDecl.tyParams θ_cs6a ρ) ∧
        (∀ r, τ.containsRegion runGuardedGenDecl.tyParams r = true → SubstGInstSig.ScopedReg runGuardedGenDecl.tyParams θ_cs6a r) ∧
        (∀ r ∈ R, SubstGInstSig.ScopedReg runGuardedGenDecl.tyParams θ_cs6a r) ∧
        (∀ r ∈ R, τ.containsRegion runGuardedGenDecl.tyParams r = true) := by
      intro σ τ R hp; simp only [rg_init_abs, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
      rcases hp with hp | hp <;> cases hp
      exact ⟨by decide, (fun _ h => by cases h),
        (fun r hr => by have := hreg10 r hr; simp [implicitRegsGen, runGuardedGenDecl] at this; subst this; exact hsc10),
        (fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact hsc10),
        (fun r hr => by rw [List.mem_singleton] at hr; subst hr; decide)⟩
    dsimp only [runGuardedGenDeriv, GenDeriv.hevalOf, rg_eval, rg_step1, rg_step_bor, rg_step2,
      rg_reorg_end34, symEvalStmtGen_validExpandCall, symEvalContGen_validExpandCall,
      ReorgGen.canLowerExpand, ReorgGen.validForConcrete]
    refine ⟨?_, ⟨⟨⟨trivial, fun σ h => Nat.succ_ne_zero (σ + 99) h, fun _ => rfl⟩,
      ⟨?_, ⟨⟨⟨fun _ => by decide, fun _ => rfl, trivial, trivial⟩,
        ⟨fun _ => trivial, fun _ => trivial, trivial, fun h => by cases h⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩⟩
    · refine ⟨⟨rfl, trivial⟩, hft,
        (fun σ => by dsimp only [GState.FreshLoan, GState.containsLoan, rg_Ω₁_n]; conv => lhs; whnf),
        (fun v hv _ => by simp at hv; subst hv; rfl), (fun _ => rfl),
        (fun B hB _ => by simp at hB; subst hB; exact ⟨rfl, by simp [rg_call1_abs, GAbsProj.containsLoan]⟩),
        (fun v hv σ hvs => by
          simp only [List.mem_singleton] at hv; subst hv; simp only [GVal.containsSym, beq_iff_eq] at hvs; subst hvs
          intro h; dsimp only [GState.FreshSym] at h; rw [(by decide : rg_Ω₁_n.containsSym 0 = true)] at h; cases h),
        cs6aCuStub, by decide, by decide, by decide, by decide, rfl, rfl, (fun _ h => by cases h), by decide, by decide, by decide,
        (fun τ hτ ρ hρ => by simp [gCatchUnwindSig, rg_tyInst_cu, mapRegionsGTy, substGTyGen] at hτ; subst hτ; cases hρ),
        (fun τ hτ r hr => by simp [gCatchUnwindSig, rg_tyInst_cu, mapRegionsGTy, substGTyGen] at hτ; subst hτ; exact .inr (hreg10 r hr)),
        by decide, (fun _ h => by cases h), (fun _ hr => by cases hr),
        (fun A hA _ _ _ hp => by have : rg_Ω₁_n.abs = [rg_init_abs] := rfl; rw [this, List.mem_singleton] at hA; subst hA; exact hproj_ok hp),
        (fun A hA _ hid => by have : rg_Ω₁_n.abs = [rg_init_abs] := rfl; rw [this, List.mem_singleton] at hA; subst hA; cases hid), by decide⟩
    · refine ⟨⟨rfl, trivial⟩, hft,
        (fun σ => by dsimp only [GState.FreshLoan, GState.containsLoan, rg_Ω₂_n]; conv => lhs; whnf),
        (fun v hv σ => by simp only [List.mem_singleton] at hv; subst hv; exact _root_.beq_false_of_ne (Nat.succ_ne_zero (σ + 99))),
        (fun _ => rfl),
        (fun B hB σ => by
          simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hB; rcases hB with rfl | rfl
          · exact ⟨by dsimp [rg_call2_abs9, GVal.containsLoan, cs6LoanOf]; rw [_root_.beq_false_of_ne (Nat.succ_ne_zero (σ + 99))], rfl⟩
          · exact ⟨rfl, rfl⟩),
        (fun v hv _ hvs => by simp at hv; subst hv; cases hvs),
        (SafeFunDecl.ofDecl (resultIsOkRefDecl [9, 0])).toSymbolicFunDecl, by decide, by decide, by decide, by decide, rfl, rfl,
        (fun r hr => by simp [gResultIsOkRefSig] at hr; subst hr; exact hexp9), by decide, by decide, by decide,
        (fun τ hτ ρ hρ => by simp [gResultIsOkRefSig, mapRegionsGTy, substGTyGen] at hτ; subst hτ; simp [GTy.allExplicitRegions] at hρ; subst hρ; exact hexp9),
        (fun τ hτ r hr => by simp [gResultIsOkRefSig, mapRegionsGTy, substGTyGen] at hτ; subst hτ; simp [GTy.containsRegion] at hr; subst hr; decide),
        by decide, (fun _ h => by cases h), (fun _ hr => by cases hr),
        (fun A hA _ _ _ hp => by
          have : rg_Ω₂_n.abs = [rg_init_abs, rg_call1_abs] := rfl
          rw [this] at hA; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hA
          rcases hA with rfl | rfl; · exact hproj_ok hp
          · simp [rg_call1_abs] at hp),
        (fun A hA _ hid => by
          have : rg_Ω₂_n.abs = [rg_init_abs, rg_call1_abs] := rfl
          rw [this] at hA; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hA
          rcases hA with rfl | rfl <;> cases hid), by decide⟩
  · intro p hp hret; dsimp only [GenDeriv.SOf, GenDeriv.hinitOf, runGuardedGenDeriv] at hp ⊢
    rw [List.mem_singleton] at hp; subst hp
    dsimp only [pickFinalRet, runGuardedGenDeriv, GenDeriv.absIdsOf, GenDeriv.A_extOf,
      GenDeriv.P_extOf, GenDeriv.M_extOf, GenDeriv.Ω₀Of, GenDeriv.hexitOf]
    rw [pickFinal_some rgFinalHint_exit]
    dsimp only [finalSymRelOf, rgFinal, rg_rel_final, StateRelGen.validForConcrete, StateRelGen.mergeExpandOk]
    have habs_er : rg_Ω_er.abs = [rg_init_abs, rg_call1_abs] := by decide
    refine ⟨rfl, ⟨trivial, trivial, trivial, trivial, trivial, trivial, fun _ _ => .inl rfl, trivial⟩,
      ⟨trivial,
       ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩,
       ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩,
       ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩,
       ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩,
       ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩, ?_, trivial⟩,
      (fun σ => by dsimp only [GState.FreshLoan, GState.containsLoan, rg_Ω_exit]; conv => lhs; whnf),
      (fun σ => by dsimp only [GState.FreshLoan, GState.containsLoan, rgFinalState]; conv => lhs; whnf)⟩
    exact mergeConcreteValid_oneStep_helper (r_c := 0) (ℓ₀ := 101) (ℓ₁ := 100)
      rfl rfl (by rw [habs_er]; decide) (by rw [habs_er]; decide) (by decide)
      (fun _ _ _ hp => by simp only [rg_init_abs, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp; rcases hp with hp | hp <;> cases hp; rfl)
      (by dsimp only [LLBCSharp.State.findAbs?]; rw [rg_Ω_er_c_abs]; decide)
      (by dsimp only [LLBCSharp.State.findAbs?]; rw [rg_Ω_er_c_abs]; decide)
      (by decide) (LLBCSharp.State.freshLoan_of_hasLoan_false (by decide)) (by decide)
      (fun C hC _ hp => by rw [rg_Ω_er_c_abs] at hC; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hC; rcases hC with rfl | rfl <;> cases hp)

private theorem fSemResultIsOk_cs6a_wp {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢ LeanDev.ITree.Iris.wp (GF := GF) (E := EmptyE) MagicSpecs.empty ⊤
        (fSemResultIsOk_cs6a [.inr (.lit .unit)]) (fun r => iprop(⌜r = .inl (.lit (.bool false), [])⌝)) := by
  istart; unfold fSemResultIsOk_cs6a; dsimp only [Option.get]; step_wp_itree
private theorem fSemCbCs6a_wp {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] (x : Int) :
    ⊢ LeanDev.ITree.Iris.wp (GF := GF) (E := EmptyE) MagicSpecs.empty ⊤ (fSemCbCs6a [.lit (.int x)])
        (fun r => iprop(∃ b, ⌜r = .inr [b]⌝ ∗ LeanDev.ITree.Iris.wp MagicSpecs.empty ⊤ (b []) (fun outs => iprop(⌜outs = [.lit (.int 42)]⌝)))) := by
  istart; unfold fSemCbCs6a; dsimp only [Option.get]; step_wp_itree; imodintro; iexists _; isplitl []; · ipureintro; rfl
  step_wp_itree

private theorem rgMutEnv_wp_gen {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (fnEnv : FnEnv EmptyE) (hcu : fnEnv "catch_unwind" = some cs6aCuExtern.fSem)
    (hok : fnEnv "result_is_ok_ref" = some fSemResultIsOk_cs6a) (x : Int) :
    ⊢ LeanDev.ITree.Iris.wp (GF := GF) (E := EmptyE) MagicSpecs.empty ⊤ (rgMutEnvSem fnEnv [.lit (.int x)])
        (fun r => iprop(∃ b, ⌜r = .inl (.lit (.bool false), [b])⌝ ∗ LeanDev.ITree.Iris.wp MagicSpecs.empty ⊤ (b []) (fun outs => iprop(⌜outs = [.lit (.int 42)]⌝)))) := by
  istart; unfold rgMutEnvSem synthGenFnSemFlatExpandCall; (conv => arg 2; arg 3; congr; · whnf)
  step_wp_itree; rw [hcu]; dsimp only [cs6aCuExtern, catchUnwindExtern]; wp_bind; wp_step_later; iapply wp_catchUnwindSem
  iapply (LeanDev.ITree.Iris.wp_wand (MSpecs := MagicSpecs.empty) (M := ⊤)
    (Φ₁ := fun r => iprop(∃ b, ⌜r = .inr [b]⌝ ∗ LeanDev.ITree.Iris.wp MagicSpecs.empty ⊤ (b []) (fun outs => iprop(⌜outs = [.lit (.int 42)]⌝)))))
  · iintro %r1 ⟨%b1, %hr1, Hb1⟩; subst hr1; imodintro; step_wp_itree; rw [hok]; dsimp only; wp_bind; wp_step_later
    ihave Hw2 : LeanDev.ITree.Iris.wp MagicSpecs.empty ⊤ (fSemResultIsOk_cs6a [.inr (.lit .unit)]) (fun r => iprop(⌜r = .inl (.lit (.bool false), [])⌝)) $$ []
    · exact fSemResultIsOk_cs6a_wp
    iapply (LeanDev.ITree.Iris.wp_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ₁ := fun r => iprop(⌜r = .inl (.lit (.bool false), [])⌝))) $$ [Hb1] Hw2
    iintro %r2 %hr2; subst hr2; step_wp_itree; imodintro; iexists _; isplitl []; · ipureintro; rfl
    step_wp_itree; wp_bind
    iapply (LeanDev.ITree.Iris.wp_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ₁ := fun (outs : List DataVal) => iprop(⌜outs = [.lit (.int 42)]⌝))) $$ [] Hb1
    iintro %outs1 %houts1; subst houts1; simp only [LLBCSharp.cancelProjOutTable, List.filterMap, List.nil_append]; step_wp_itree
  · exact fSemCbCs6a_wp x

private theorem mainCs6a_wp_gen {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (fnEnv : FnEnv EmptyE) (hrg : fnEnv "run_guarded" = some fSemRgMutEnv) :
    ⊢ LeanDev.ITree.Iris.wp (GF := GF) (E := EmptyE) MagicSpecs.empty ⊤
        (fSemMainCs6a fnEnv []) (fun r => iprop(⌜r = .inl (.lit (.int 42), [])⌝)) := by
  istart; unfold fSemMainCs6a; (conv => arg 2; arg 3; congr; · whnf)
  dsimp only [Option.get]; step_wp_itree; rw [hrg]; dsimp only; wp_bind; wp_step_later
  iapply (LeanDev.ITree.Iris.wp_wand (MSpecs := MagicSpecs.empty) (M := ⊤)
    (Φ₁ := fun r => iprop(∃ b, ⌜r = .inl (.lit (.bool false), [b])⌝ ∗ LeanDev.ITree.Iris.wp MagicSpecs.empty ⊤ (b []) (fun outs => iprop(⌜outs = [.lit (.int 42)]⌝)))))
  · iintro %r1 ⟨%b1, %hr1, Hb1⟩; subst hr1; step_wp_itree; wp_bind
    iapply (LeanDev.ITree.Iris.wp_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ₁ := fun (outs : List DataVal) => iprop(⌜outs = [.lit (.int 42)]⌝))) $$ [] Hb1
    iintro %outs1 %houts1; subst houts1; step_wp_itree
  · exact rgMutEnv_wp_gen _ rfl rfl 10

private theorem mainCs6a_hbc (fnEnv : FnEnv EmptyE) :
    BorrowChecksSafeNested cs6aProg fnEnv (SafeFunDecl.ofDecl mainCs6aDecl).toSymbolicFunDecl (fSemMainCs6a fnEnv) :=
  borrowChecksSafeNested_of_synthSome cs6aProg fnEnv _ 120 (fSemMainCs6a_some fnEnv)
private theorem cs6aSafeFuns_wf : ∀ fd ∈ cs6aSafeFuns, funDeclNestedSigWF fd.toSymbolicFunDecl = true := List.all_eq_true.mp (by decide)
private theorem cs6a_nodup : (cs6aLP.allSigs.map (·.name)).Nodup := by
  change ["result_is_ok_ref", "cb_cs6a", "run_guarded", "main_cs6a", "catch_unwind"].Nodup; decide
private theorem cs6a_fnEnv_eq (nm : String) :
    cs6aLP.fnEnv nm = if "catch_unwind" == nm then some cs6aCuExtern.fSem else cs6aSafeFnEnv nm := by
  dsimp only [cs6aLP, LinkedProgNested.fnEnv, List.find?]
  have hname : cs6aCuExtern.sig.name = "catch_unwind" := rfl
  rw [hname]; cases "catch_unwind" == nm <;> rfl

private theorem cs6a_hbc : ∀ fd ∈ cs6aLP.safeFuns, ∃ f_sem, cs6aLP.fnEnv fd.decl.name = some f_sem ∧
    BorrowChecksSafeNested cs6aLP.toSymbolicProg cs6aLP.fnEnv fd.toSymbolicFunDecl f_sem := by
  have hprog_eq : cs6aLP.toSymbolicProg = cs6aProg := rfl
  have hn_rg : runGuardedMutEnvSafeDecl.decl.name = "run_guarded" := rfl
  intro fd hfd; rw [hprog_eq]; simp only [cs6aLP, cs6aSafeFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hfd
  rcases hfd with rfl | rfl | rfl | rfl
  · exact ⟨fSemResultIsOk_cs6a, by simp [cs6a_fnEnv_eq, cs6aSafeFnEnv, resultIsOkRefDecl],
      BorrowChecksSafeNested.congr_fnEnv (fun _ hfn => nomatch hfn) (borrowChecksSafeNested_of_synthSome cs6aProg (fun _ => none) _ 80 fSemResultIsOk_cs6a_some)⟩
  · exact ⟨fSemCbCs6a, by simp [cs6a_fnEnv_eq, cs6aSafeFnEnv, cbCs6aDecl],
      BorrowChecksSafeNested.congr_fnEnv (fun _ hfn => nomatch hfn) (borrowChecksSafeNested_of_synthSome cs6aProg (fun _ => none) _ 80 fSemCbCs6a_some)⟩
  · refine ⟨fSemRgMutEnv, by simp [cs6a_fnEnv_eq, cs6aSafeFnEnv, hn_rg], BorrowChecksSafeNested.congr_fnEnv (fun fn hfn => ?_) (rgMutEnv_hbc _)⟩
    have hcf : runGuardedMutEnvSafeDecl.toSymbolicFunDecl.body.calledFuns = ["catch_unwind", "result_is_ok_ref"] := rfl
    rw [hcf] at hfn; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hfn; rcases hfn with rfl | rfl <;> simp [cs6a_fnEnv_eq, cs6aSafeFnEnv]
  · refine ⟨fSemMainCs6a cs6aMainBaseEnv, by simp [cs6a_fnEnv_eq, cs6aSafeFnEnv, mainCs6aDecl], BorrowChecksSafeNested.congr_fnEnv (fun fn hfn => ?_) (mainCs6a_hbc cs6aMainBaseEnv)⟩
    have hcf : (SafeFunDecl.ofDecl mainCs6aDecl).toSymbolicFunDecl.body.calledFuns = ["run_guarded"] := rfl
    rw [hcf] at hfn; simp only [List.mem_singleton] at hfn; subst hfn; simp [cs6a_fnEnv_eq, cs6aSafeFnEnv, cs6aMainBaseEnv]

private theorem cs6a_ext_sound [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS] : ∀ ef ∈ cs6aLP.externFuns,
    ExternFnBodySoundNested .NotStuck (fun _ => MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)) cs6aLP ef := by
  have hn_cb : cbCs6aDecl.sig.name = "cb_cs6a" := rfl
  have hprog_eq : cs6aLP.toSymbolicProg = cs6aProg := rfl
  intro ef hef; simp only [cs6aLP, List.mem_singleton] at hef; subst hef
  exact catchUnwindExtern_sound_of_mem .NotStuck (fun _ => MagicSpecs.empty) cs6aLP
    fSemCbCs6a "catch_unwind" (List.Pairwise.cons (fun _ h => nomatch h) .nil) (List.mem_singleton.mpr rfl)
    (cbFd := (SafeFunDecl.ofDecl cbCs6aDecl).toSymbolicFunDecl) (by rw [hprog_eq, hn_cb]; decide) rfl
    (by simp [cs6a_fnEnv_eq, cs6aSafeFnEnv, cbCs6aDecl, LLBC.FunDecl.sig])

/-- Closed `.NotStuck` adequacy for `cs6a`: lowers `run_guarded<Env>` at `Env = &'0 mut Int`
    via `SubstTopExpandCall`, links with panicking callback `cb_cs6a` writing `*x = 42; .panic`,
    and proves `main_cs6a` observes `ok == false` and `x == 42` (`v = .val [.lit (.int 42)]`). -/
theorem cs6a_run_guarded_mut_int_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main_cs6a" [])
      (initPLProgRtState cs6aLP.toPLProg) (fun v _ => v = .val [.lit (.int 42)]) := by
  have hext_wf : ∀ ef ∈ cs6aLP.externFuns, ef.WellFormed := by
    intro ef hef; simp only [cs6aLP, List.mem_singleton] at hef; subst hef; exact catchUnwindExtern_wf fSemCbCs6a "catch_unwind"
  have hfind_sig : cs6aLP.findSig? mainCs6aDecl.sig.name = some mainCs6aDecl.sig := by
    dsimp only [cs6aLP, cs6aSafeFuns, LinkedProgNested.findSig?, LinkedProgNested.allSigs]
    have h1 : (resultIsOkRefDecl [9, 0]).name = "result_is_ok_ref" := rfl
    have h2 : cbCs6aDecl.name = "cb_cs6a" := rfl
    have h3 : runGuardedMutEnvSafeDecl.decl.name = "run_guarded" := rfl
    have h4 : mainCs6aDecl.name = "main_cs6a" := rfl
    simp [List.find?, LLBC.FunDecl.sig, h1, h2, h3, h4]
  refine pl_adequate_lit_of_linkedProgNested_wp (GF := LLBC.Iris.LLBCS)
    (lp := cs6aLP) cs6a_nodup hext_wf cs6aSafeFuns_wf cs6a_hbc (.int 42) (sig := mainCs6aDecl.sig) hfind_sig rfl rfl
    (f_sem := fSemMainCs6a cs6aMainBaseEnv) (by simp [cs6a_fnEnv_eq, cs6aSafeFnEnv, mainCs6aDecl, LLBC.FunDecl.sig]) (fun [_] _ => ?_) rfl
  imodintro; iexists (fun _ => MagicSpecs.empty); isplitl []
  · ipureintro; exact cs6a_ext_sound
  · iapply (LeanDev.ITree.Iris.wp_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ₁ := fun r => iprop(⌜r = .inl (.lit (.int 42), [])⌝)))
    · iintro %r %hr; ipureintro; subst hr; rfl
    · exact mainCs6a_wp_gen cs6aMainBaseEnv rfl

/-! ### 3.3 `cs6b`: `run_guarded2<&'0 mut Int, &'1 mut Int>` via `SubstTopExpandCall` -/

def θ_cs6b : TySubst := fun i => if i == 0 then .refMut 0 .int else .refMut 1 .int
def runGuarded2PairMutSafeDecl : SafeFunDecl := substGFunDecl θ_cs6b runGuarded2GenDecl
def cbCs6bDecl : LLBC.FunDecl :=
  let envTy : LLBC.Ty := .pair (.refMut 0 .int) (.refMut 1 .int)
  let (env, ret) := (Var.of "env" envTy, Var.of "ret" .unit)
  { name := "cb_cs6b", regions := [0, 1], params := [env.decl], locals := [], retVar := ret, retTy := .unit,
    body := seq [.assign (.deref (.proj (.var "env" envTy) .fst)) (.op (.lit (.int 40))),
      .assign (.deref (.proj (.var "env" envTy) .snd)) (.op (.lit (.int 2))), .panic] }
def mainCs6bDecl : LLBC.FunDecl :=
  let (x, y, ok, s) := (Var.of "x" .int, Var.of "y" .int, Var.of "ok" .bool, Var.of "s" .int)
  let (rx, ry) := (Var.of "rx" (.refMut 0 .int), Var.of "ry" (.refMut 1 .int))
  let (c1, c2, ret) := (Var.of "c1" .bool, Var.of "c2" .bool, Var.of "ret" .int)
  { name := "main_cs6b", regions := [0, 1], params := [],
    locals := [x.decl, y.decl, rx.decl, ry.decl, ok.decl, s.decl, c1.decl, c2.decl], retVar := ret, retTy := .int,
    body := seq [x.assign_to (i 10), y.assign_to (i 20), rx.assign_to (x.borrowed Mut), ry.assign_to (y.borrowed Mut),
      call ok "run_guarded2" [.pair rx.moved ry.moved], c1.assign_to (.unop .not ok.copied), assert_ c1.copied,
      s.assign_to (x.copied.add y.copied), c2.assign_to (s.copied.eq (i 42)), assert_ c2.copied, ret.assign_to s.copied, .ret] }
def cs6bCuStub : LLBCSharp.FunDecl := ExternFunNested.stubOfSig (catchUnwindSig cbCs6bDecl.sig "catch_unwind2")
def cs6bSafeFuns : List SafeFunDecl :=
  [SafeFunDecl.ofDecl (resultIsOkRefDecl [9, 0, 1]), SafeFunDecl.ofDecl cbCs6bDecl,
   runGuarded2PairMutSafeDecl, SafeFunDecl.ofDecl mainCs6bDecl]
def cs6bProg : LLBCSharp.Prog := SafeProg.toSymbolicProg cs6bSafeFuns ++ [cs6bCuStub]
private theorem fSemResultIsOk_cs6b_some :
    (synthesizeFunSemITree? (E := EmptyE) noPol cs6bProg (fun _ => none)
      (SafeFunDecl.ofDecl (resultIsOkRefDecl [9, 0, 1])).toSymbolicFunDecl 80).isSome = true := by decide
def fSemResultIsOk_cs6b : FnSem EmptyE :=
  (synthesizeFunSemITree? noPol cs6bProg (fun _ => none) (SafeFunDecl.ofDecl (resultIsOkRefDecl [9, 0, 1])).toSymbolicFunDecl 80).get fSemResultIsOk_cs6b_some
private theorem fSemCbCs6b_some :
    (synthesizeFunSemITree? (E := EmptyE) noPol cs6bProg (fun _ => none)
      (SafeFunDecl.ofDecl cbCs6bDecl).toSymbolicFunDecl 80).isSome = true := by decide
def fSemCbCs6b : FnSem EmptyE :=
  (synthesizeFunSemITree? noPol cs6bProg (fun _ => none) (SafeFunDecl.ofDecl cbCs6bDecl).toSymbolicFunDecl 80).get fSemCbCs6b_some
noncomputable def cs6bCuExtern : ExternFunNested EmptyE := catchUnwindExtern cbCs6bDecl.sig fSemCbCs6b "catch_unwind2"
noncomputable def rg2PairMutSem (fnEnv : FnEnv EmptyE) : FnSem EmptyE :=
  synthGenFnSemFlatExpandCall cs6LoanOf (noReorgHint _) (noRelHint _) cs6bProg fnEnv θ_cs6b runGuarded2GenDeriv rg2FinalHint
noncomputable def fSemRg2PairMut : FnSem EmptyE :=
  rg2PairMutSem (fun nm => if nm == "catch_unwind2" then some cs6bCuExtern.fSem else if nm == "result_is_ok_ref" then some fSemResultIsOk_cs6b else none)
private noncomputable def cs6bMainBaseEnv : FnEnv EmptyE := fun nm => if nm == "run_guarded2" then some fSemRg2PairMut else none
private theorem fSemMainCs6b_some (fnEnv : FnEnv EmptyE) :
    (synthesizeFunSemITree? noPol cs6bProg fnEnv (SafeFunDecl.ofDecl mainCs6bDecl).toSymbolicFunDecl 140).isSome = true := rfl
def fSemMainCs6b (fnEnv : FnEnv EmptyE) : FnSem EmptyE :=
  (synthesizeFunSemITree? noPol cs6bProg fnEnv (SafeFunDecl.ofDecl mainCs6bDecl).toSymbolicFunDecl 140).get (fSemMainCs6b_some fnEnv)
noncomputable def cs6bSafeFnEnv : FnEnv EmptyE := fun nm =>
  if nm == "result_is_ok_ref" then some fSemResultIsOk_cs6b else if nm == "cb_cs6b" then some fSemCbCs6b
  else if nm == "run_guarded2" then some fSemRg2PairMut else if nm == "main_cs6b" then some (fSemMainCs6b cs6bMainBaseEnv) else none
noncomputable def cs6bLP : LinkedProgNested EmptyE :=
  { externFuns := [cs6bCuExtern], safeFuns := cs6bSafeFuns, safeFnEnv := cs6bSafeFnEnv }

private theorem rg2PairMut_wf : FunDeclFlatSubstWFExpand runGuarded2GenDecl θ_cs6b := by
  refine ⟨validTySubstBool_sound (by decide), by decide, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, rfl, ?_, rfl, by decide, by decide, by decide, by decide, by decide⟩
  · intro tp htp _; simp [runGuarded2GenDecl] at htp; rcases htp with rfl | rfl; exact ⟨10, rfl⟩; exact ⟨11, rfl⟩
  · intro tp htp hnb; simp [runGuarded2GenDecl] at htp; rcases htp with rfl | rfl <;> cases hnb
  · intro tp htp r_tp hr; simp [runGuarded2GenDecl] at htp; rcases htp with rfl | rfl <;> cases hr <;> decide
  · intro tp htp tp' htp' hne _; simp [runGuarded2GenDecl] at htp htp'
    rcases htp with rfl | rfl <;> rcases htp' with rfl | rfl <;> first | exact absurd rfl hne | decide
  · intro tp htp _; simp [runGuarded2GenDecl] at htp; rcases htp with rfl | rfl <;> decide
  · intro tp htp _ _; simp [runGuarded2GenDecl] at htp; rcases htp with rfl | rfl <;> rfl

private theorem rg2_Ω_er_c_abs : (substGStateWith true cs6LoanOf runGuarded2GenDecl.tyParams θ_cs6b rg2_Ω_er).abs =
    [{ absId := 2, regions := [0], vals := [.borrowMut 102 (.ignored .int), .loanMut 100 .int], projs := [], waitsOn := [], edgeOutTys := [], noPureShr := false },
     { absId := 3, regions := [1], vals := [.borrowMut 103 (.ignored .int), .loanMut 101 .int], projs := [], waitsOn := [], edgeOutTys := [], noPureShr := false },
     { absId := 4, regions := [0], vals := [.borrowMut 100 (.ignored .int)], projs := [], waitsOn := [], edgeOutTys := [], noPureShr := false },
     { absId := 5, regions := [1], vals := [.borrowMut 101 (.ignored .int)], projs := [], waitsOn := [], edgeOutTys := [], noPureShr := false }] := by decide
private theorem rg2_Ω_m1_c_abs : (substGStateWith true cs6LoanOf runGuarded2GenDecl.tyParams θ_cs6b rg2_Ω_m1).abs =
    [{ absId := 3, regions := [1], vals := [.borrowMut 103 (.ignored .int), .loanMut 101 .int], projs := [], waitsOn := [], edgeOutTys := [], noPureShr := false },
     { absId := 5, regions := [1], vals := [.borrowMut 101 (.ignored .int)], projs := [], waitsOn := [], edgeOutTys := [], noPureShr := false },
     { absId := 2, regions := [0], vals := [.borrowMut 102 (.ignored .int)], projs := [], waitsOn := [], edgeOutTys := [], noPureShr := false }] := by decide

private theorem rg2PairMut_hbc (fnEnv : FnEnv EmptyE) :
    BorrowChecksSafeNested cs6bProg fnEnv runGuarded2PairMutSafeDecl.toSymbolicFunDecl (rg2PairMutSem fnEnv) := by
  refine borrowChecksSafeNested_of_genDeriv_flat_expand_call_with cs6LoanOf (noReorgHint _) (noRelHint _)
    cs6bProg fnEnv θ_cs6b cs6LoanOf_inj rg2PairMut_wf runGuarded2GenDeriv rg2FinalHint
    (fun σ => by dsimp only [GenDeriv.Ω₀Of, runGuarded2GenDeriv, GState.FreshLoan, GState.containsLoan, rg2_Ω₀]; conv => lhs; whnf)
    ?_ ?_ (hexit_panic_v := fun p hp hpan => by
      dsimp only [GenDeriv.SOf, runGuarded2GenDeriv] at hp; rw [List.mem_singleton] at hp; subst hp; cases hpan)
  · have hsc10 : SubstGInstSig.ScopedReg runGuarded2GenDecl.tyParams θ_cs6b 10 :=
      Or.inr ⟨{ id := 0, implicitRegion := some 10 }, by simp [runGuarded2GenDecl], rfl, rfl⟩
    have hsc11 : SubstGInstSig.ScopedReg runGuarded2GenDecl.tyParams θ_cs6b 11 :=
      Or.inr ⟨{ id := 1, implicitRegion := some 11 }, by simp [runGuarded2GenDecl], rfl, rfl⟩
    have hexp9 : SubstInstSig.ExplicitRegScoped runGuarded2GenDecl.tyParams θ_cs6b 9 :=
      ⟨fun tp htp => by simp [runGuarded2GenDecl] at htp; rcases htp with rfl | rfl <;> decide,
       fun tp htp => by simp [runGuarded2GenDecl] at htp; rcases htp with rfl | rfl <;> decide⟩
    have hft : ∀ tp ∈ runGuarded2GenDecl.tyParams, tp.noBorrows = false →
        SubstInstSig.flatTvarShapeOk true (LLBCSharp.toSymbolicTy (θ_cs6b tp.id)) = true := by
      intro tp htp _; simp [runGuarded2GenDecl] at htp; rcases htp with rfl | rfl <;> decide
    have hproj10 : ∀ {σ τ R}, GAbsProj.projLoans σ τ R ∈ rg2_init_abs10.projs →
        τ.nestedMutShapeOkGen runGuarded2GenDecl.tyParams = true ∧
        (∀ ρ ∈ τ.allExplicitRegions, SubstInstSig.ExplicitRegScoped runGuarded2GenDecl.tyParams θ_cs6b ρ) ∧
        (∀ r, τ.containsRegion runGuarded2GenDecl.tyParams r = true → SubstGInstSig.ScopedReg runGuarded2GenDecl.tyParams θ_cs6b r) ∧
        (∀ r ∈ R, SubstGInstSig.ScopedReg runGuarded2GenDecl.tyParams θ_cs6b r) ∧
        (∀ r ∈ R, τ.containsRegion runGuarded2GenDecl.tyParams r = true) := by
      intro σ τ R hp; simp only [rg2_init_abs10, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
      rcases hp with hp | hp <;> cases hp
      exact ⟨by decide, (fun _ h => by cases h),
        (fun r hr => by dsimp [runGuarded2GenDecl, GTy.containsRegion] at hr; simp at hr; subst hr; exact hsc10),
        (fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact hsc10),
        (fun r hr => by rw [List.mem_singleton] at hr; subst hr; decide)⟩
    have hproj11 : ∀ {σ τ R}, GAbsProj.projLoans σ τ R ∈ rg2_init_abs11.projs →
        τ.nestedMutShapeOkGen runGuarded2GenDecl.tyParams = true ∧
        (∀ ρ ∈ τ.allExplicitRegions, SubstInstSig.ExplicitRegScoped runGuarded2GenDecl.tyParams θ_cs6b ρ) ∧
        (∀ r, τ.containsRegion runGuarded2GenDecl.tyParams r = true → SubstGInstSig.ScopedReg runGuarded2GenDecl.tyParams θ_cs6b r) ∧
        (∀ r ∈ R, SubstGInstSig.ScopedReg runGuarded2GenDecl.tyParams θ_cs6b r) ∧
        (∀ r ∈ R, τ.containsRegion runGuarded2GenDecl.tyParams r = true) := by
      intro σ τ R hp; simp only [rg2_init_abs11, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
      rcases hp with hp | hp <;> cases hp
      exact ⟨by decide, (fun _ h => by cases h),
        (fun r hr => by dsimp [runGuarded2GenDecl, GTy.containsRegion] at hr; simp at hr; subst hr; exact hsc11),
        (fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact hsc11),
        (fun r hr => by rw [List.mem_singleton] at hr; subst hr; decide)⟩
    dsimp only [runGuarded2GenDeriv, GenDeriv.hevalOf, rg2_eval, rg2_step1, rg2_step_bor, rg2_step2,
      rg2_reorg_end678, symEvalStmtGen_validExpandCall, symEvalContGen_validExpandCall,
      ReorgGen.canLowerExpand, ReorgGen.validForConcrete]
    refine ⟨?_, ⟨⟨⟨trivial, fun σ h => Nat.succ_ne_zero (σ + 99) h, fun _ => rfl⟩,
      ⟨?_, ⟨⟨⟨fun _ => by decide, fun _ => rfl, fun _ => rfl, trivial, trivial⟩,
        ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial, trivial, fun h => by cases h⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩⟩
    · refine ⟨⟨rfl, trivial⟩, hft,
        (fun σ => by dsimp only [GState.FreshLoan, GState.containsLoan, rg2_Ω₁_n]; conv => lhs; whnf),
        (fun v hv _ => by simp at hv; subst hv; rfl), (fun _ => rfl),
        (fun B hB _ => by simp at hB; rcases hB with rfl | rfl <;> exact ⟨rfl, by simp [rg2_call1_abs10, rg2_call1_abs11, GAbsProj.containsLoan]⟩),
        (fun v hv σ hvs => by
          simp only [List.mem_singleton] at hv; subst hv; simp only [GVal.containsSym, Bool.or_eq_true, beq_iff_eq] at hvs
          intro h; dsimp only [GState.FreshSym] at h; rcases hvs with rfl | rfl
          · rw [(by decide : rg2_Ω₁_n.containsSym 0 = true)] at h; cases h
          · rw [(by decide : rg2_Ω₁_n.containsSym 1 = true)] at h; cases h),
        cs6bCuStub, by decide, by decide, by decide, by decide, rfl, rfl, (fun _ h => by cases h), by decide, by decide, by decide,
        (fun τ hτ ρ hρ => by simp [gCatchUnwind2Sig, rg2_tyInst_cu, mapRegionsGTy, substGTyGen] at hτ; subst hτ; cases hρ),
        (fun τ hτ r hr => by
          simp [gCatchUnwind2Sig, rg2_tyInst_cu, mapRegionsGTy, substGTyGen] at hτ; subst hτ
          dsimp [runGuarded2GenDecl, GTy.containsRegion] at hr; simp [Bool.or_eq_true, beq_iff_eq] at hr
          rcases hr with rfl | rfl <;> exact .inr (by decide)),
        by decide, (fun _ h => by cases h), (fun _ hr => by cases hr),
        (fun A hA _ _ _ hp => by
          have : rg2_Ω₁_n.abs = [rg2_init_abs10, rg2_init_abs11] := rfl
          rw [this] at hA; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hA
          rcases hA with rfl | rfl; exact hproj10 hp; exact hproj11 hp),
        (fun A hA _ hid => by
          have : rg2_Ω₁_n.abs = [rg2_init_abs10, rg2_init_abs11] := rfl
          rw [this] at hA; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hA
          rcases hA with rfl | rfl <;> cases hid), by decide⟩
    · refine ⟨⟨rfl, trivial⟩, hft,
        (fun σ => by dsimp only [GState.FreshLoan, GState.containsLoan, rg2_Ω₂_n]; conv => lhs; whnf),
        (fun v hv σ => by simp only [List.mem_singleton] at hv; subst hv; exact _root_.beq_false_of_ne (Nat.succ_ne_zero (σ + 99))),
        (fun _ => rfl),
        (fun B hB σ => by
          simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hB; rcases hB with rfl | rfl | rfl
          · exact ⟨by dsimp [rg2_call2_abs9, GVal.containsLoan, cs6LoanOf]; rw [_root_.beq_false_of_ne (Nat.succ_ne_zero (σ + 99))], rfl⟩
          · exact ⟨rfl, rfl⟩
          · exact ⟨rfl, rfl⟩),
        (fun v hv _ hvs => by simp at hv; subst hv; cases hvs),
        (SafeFunDecl.ofDecl (resultIsOkRefDecl [9, 0, 1])).toSymbolicFunDecl,
        by decide, by decide, by decide, by decide, rfl, rfl,
        (fun r hr => by simp [gResultIsOkRefSig] at hr; subst hr; exact hexp9), by decide, by decide, by decide,
        (fun τ hτ ρ hρ => by simp [gResultIsOkRefSig, mapRegionsGTy, substGTyGen] at hτ; subst hτ; simp [GTy.allExplicitRegions] at hρ; subst hρ; exact hexp9),
        (fun τ hτ r hr => by simp [gResultIsOkRefSig, mapRegionsGTy, substGTyGen] at hτ; subst hτ; simp [GTy.containsRegion] at hr; subst hr; decide),
        by decide, (fun _ h => by cases h), (fun _ hr => by cases hr),
        (fun A hA _ _ _ hp => by
          have : rg2_Ω₂_n.abs = [rg2_init_abs10, rg2_init_abs11, rg2_call1_abs10, rg2_call1_abs11] := rfl
          rw [this] at hA; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hA
          rcases hA with rfl | rfl | rfl | rfl
          · exact hproj10 hp
          · exact hproj11 hp
          · simp [rg2_call1_abs10] at hp
          · simp [rg2_call1_abs11] at hp),
        (fun A hA _ hid => by
          have : rg2_Ω₂_n.abs = [rg2_init_abs10, rg2_init_abs11, rg2_call1_abs10, rg2_call1_abs11] := rfl
          rw [this] at hA; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hA
          rcases hA with rfl | rfl | rfl | rfl <;> cases hid), by decide⟩
  · intro p hp hret; dsimp only [GenDeriv.SOf, GenDeriv.hinitOf, runGuarded2GenDeriv] at hp ⊢
    rw [List.mem_singleton] at hp; subst hp
    dsimp only [pickFinalRet, runGuarded2GenDeriv, GenDeriv.absIdsOf, GenDeriv.A_extOf,
      GenDeriv.P_extOf, GenDeriv.M_extOf, GenDeriv.Ω₀Of, GenDeriv.hexitOf]
    rw [pickFinal_some rg2FinalHint_exit]
    dsimp only [finalSymRelOf, rg2Final, rg2_rel_final, StateRelGen.validForConcrete, StateRelGen.mergeExpandOk]
    have habs_er : rg2_Ω_er.abs = [rg2_init_abs10, rg2_init_abs11, rg2_call1_abs10, rg2_call1_abs11] := by decide
    have habs_m1 : rg2_Ω_m1.abs = [rg2_init_abs11, rg2_call1_abs11, rg2_final_abs10] := by decide
    refine ⟨rfl, ⟨trivial, trivial, trivial, trivial, trivial, trivial, fun _ _ => .inl rfl, fun _ _ => .inl rfl, trivial⟩,
      ⟨trivial,
       ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩,
       ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩,
       ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩,
       ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩,
       ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩,
       ?_, ?_, trivial⟩,
      (fun σ => by dsimp only [GState.FreshLoan, GState.containsLoan, rg2_Ω_exit]; conv => lhs; whnf),
      (fun σ => by dsimp only [GState.FreshLoan, GState.containsLoan, rg2FinalState]; conv => lhs; whnf)⟩
    · exact mergeConcreteValid_oneStep_helper (r_c := 0) (ℓ₀ := 102) (ℓ₁ := 100)
        rfl rfl (by rw [habs_er]; decide) (by rw [habs_er]; decide) (by decide)
        (fun _ _ _ hp => by simp only [rg2_init_abs10, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp; rcases hp with hp | hp <;> cases hp; rfl)
        (by dsimp only [LLBCSharp.State.findAbs?]; rw [rg2_Ω_er_c_abs]; decide)
        (by dsimp only [LLBCSharp.State.findAbs?]; rw [rg2_Ω_er_c_abs]; decide)
        (by decide) (LLBCSharp.State.freshLoan_of_hasLoan_false (by decide)) (by decide)
        (fun C hC _ hp => by rw [rg2_Ω_er_c_abs] at hC; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hC; rcases hC with rfl | rfl | rfl | rfl <;> cases hp)
    · exact mergeConcreteValid_oneStep_helper (r_c := 1) (ℓ₀ := 103) (ℓ₁ := 101)
        rfl rfl (by rw [habs_m1]; decide) (by rw [habs_m1]; decide) (by decide)
        (fun _ _ _ hp => by simp only [rg2_init_abs11, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp; rcases hp with hp | hp <;> cases hp; rfl)
        (by dsimp only [LLBCSharp.State.findAbs?]; rw [rg2_Ω_m1_c_abs]; decide)
        (by dsimp only [LLBCSharp.State.findAbs?]; rw [rg2_Ω_m1_c_abs]; decide)
        (by decide) (LLBCSharp.State.freshLoan_of_hasLoan_false (by decide)) (by decide)
        (fun C hC _ hp => by rw [rg2_Ω_m1_c_abs] at hC; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hC; rcases hC with rfl | rfl | rfl <;> cases hp)

private theorem fSemResultIsOk_cs6b_wp {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢ LeanDev.ITree.Iris.wp (GF := GF) (E := EmptyE) MagicSpecs.empty ⊤
        (fSemResultIsOk_cs6b [.inr (.lit .unit)]) (fun r => iprop(⌜r = .inl (.lit (.bool false), [])⌝)) := by
  istart; unfold fSemResultIsOk_cs6b; dsimp only [Option.get]; step_wp_itree
private theorem fSemCbCs6b_wp {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] (x y : Int) :
    ⊢ LeanDev.ITree.Iris.wp (GF := GF) (E := EmptyE) MagicSpecs.empty ⊤ (fSemCbCs6b [.pair (.lit (.int x)) (.lit (.int y))])
        (fun r => iprop(∃ b0 b1, ⌜r = .inr [b0, b1]⌝ ∗
          LeanDev.ITree.Iris.wp MagicSpecs.empty ⊤ (b0 []) (fun (outs : List DataVal) => iprop(⌜outs = [.lit (.int 40)]⌝)) ∗
          LeanDev.ITree.Iris.wp MagicSpecs.empty ⊤ (b1 []) (fun (outs : List DataVal) => iprop(⌜outs = [.lit (.int 2)]⌝)))) := by
  istart; unfold fSemCbCs6b; dsimp only [Option.get]; step_wp_itree; imodintro; iexists _, _; isplitl []; · ipureintro; rfl
  isplitl []; · step_wp_itree
  · step_wp_itree

private theorem rg2PairMut_wp_gen {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (fnEnv : FnEnv EmptyE) (hcu : fnEnv "catch_unwind2" = some cs6bCuExtern.fSem)
    (hok : fnEnv "result_is_ok_ref" = some fSemResultIsOk_cs6b) (x y : Int) :
    ⊢ LeanDev.ITree.Iris.wp (GF := GF) (E := EmptyE) MagicSpecs.empty ⊤ (rg2PairMutSem fnEnv [.pair (.lit (.int x)) (.lit (.int y))])
        (fun r => iprop(∃ b0 b1, ⌜r = .inl (.lit (.bool false), [b0, b1])⌝ ∗
          LeanDev.ITree.Iris.wp MagicSpecs.empty ⊤ (b0 []) (fun (outs : List DataVal) => iprop(⌜outs = [.lit (.int 40)]⌝)) ∗
          LeanDev.ITree.Iris.wp MagicSpecs.empty ⊤ (b1 []) (fun (outs : List DataVal) => iprop(⌜outs = [.lit (.int 2)]⌝)))) := by
  istart; unfold rg2PairMutSem synthGenFnSemFlatExpandCall; (conv => arg 2; arg 3; congr; · whnf)
  step_wp_itree; rw [hcu]; dsimp only [cs6bCuExtern, catchUnwindExtern]; wp_bind; wp_step_later; iapply wp_catchUnwindSem
  iapply (LeanDev.ITree.Iris.wp_wand (MSpecs := MagicSpecs.empty) (M := ⊤)
    (Φ₁ := fun r => iprop(∃ b0 b1, ⌜r = .inr [b0, b1]⌝ ∗
      LeanDev.ITree.Iris.wp MagicSpecs.empty ⊤ (b0 []) (fun (outs : List DataVal) => iprop(⌜outs = [.lit (.int 40)]⌝)) ∗
      LeanDev.ITree.Iris.wp MagicSpecs.empty ⊤ (b1 []) (fun (outs : List DataVal) => iprop(⌜outs = [.lit (.int 2)]⌝)))))
  · iintro %r1 ⟨%b0, %b1, %hr1, Hb0, Hb1⟩; subst hr1; imodintro; step_wp_itree; rw [hok]; dsimp only; wp_bind; wp_step_later
    ihave Hw2 : LeanDev.ITree.Iris.wp MagicSpecs.empty ⊤ (fSemResultIsOk_cs6b [.inr (.lit .unit)])
      (fun r => iprop(⌜r = .inl (.lit (.bool false), [])⌝)) $$ []
    · exact fSemResultIsOk_cs6b_wp
    iapply (LeanDev.ITree.Iris.wp_wand (MSpecs := MagicSpecs.empty) (M := ⊤)
      (Φ₁ := fun r => iprop(⌜r = .inl (.lit (.bool false), [])⌝))) $$ [Hb0 Hb1] Hw2
    iintro %r2 %hr2; subst hr2; step_wp_itree; imodintro; iexists _, _; isplitl []; · ipureintro; rfl
    isplitl [Hb0]
    · step_wp_itree; wp_bind
      iapply (LeanDev.ITree.Iris.wp_wand (MSpecs := MagicSpecs.empty) (M := ⊤)
        (Φ₁ := fun (outs : List DataVal) => iprop(⌜outs = [.lit (.int 40)]⌝))) $$ [] Hb0
      iintro %outs0 %houts0; subst houts0; simp only [LLBCSharp.cancelProjOutTable, List.filterMap, List.nil_append]; step_wp_itree
    · step_wp_itree; wp_bind
      iapply (LeanDev.ITree.Iris.wp_wand (MSpecs := MagicSpecs.empty) (M := ⊤)
        (Φ₁ := fun (outs : List DataVal) => iprop(⌜outs = [.lit (.int 2)]⌝))) $$ [] Hb1
      iintro %outs1 %houts1; subst houts1; simp only [LLBCSharp.cancelProjOutTable, List.filterMap, List.nil_append]; step_wp_itree
  · exact fSemCbCs6b_wp x y

private theorem mainCs6b_wp_gen {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (fnEnv : FnEnv EmptyE) (hrg : fnEnv "run_guarded2" = some fSemRg2PairMut) :
    ⊢ LeanDev.ITree.Iris.wp (GF := GF) (E := EmptyE) MagicSpecs.empty ⊤
        (fSemMainCs6b fnEnv []) (fun r => iprop(⌜r = .inl (.lit (.int 42), [])⌝)) := by
  istart; unfold fSemMainCs6b; (conv => arg 2; arg 3; congr; · whnf)
  dsimp only [Option.get]; step_wp_itree; rw [hrg]; dsimp only; wp_bind; wp_step_later
  iapply (LeanDev.ITree.Iris.wp_wand (MSpecs := MagicSpecs.empty) (M := ⊤)
    (Φ₁ := fun r => iprop(∃ b0 b1, ⌜r = .inl (.lit (.bool false), [b0, b1])⌝ ∗
      LeanDev.ITree.Iris.wp MagicSpecs.empty ⊤ (b0 []) (fun (outs : List DataVal) => iprop(⌜outs = [.lit (.int 40)]⌝)) ∗
      LeanDev.ITree.Iris.wp MagicSpecs.empty ⊤ (b1 []) (fun (outs : List DataVal) => iprop(⌜outs = [.lit (.int 2)]⌝)))))
  · iintro %r1 ⟨%b0, %b1, %hr1, Hb0, Hb1⟩; subst hr1; step_wp_itree; wp_bind
    iapply (LeanDev.ITree.Iris.wp_wand (MSpecs := MagicSpecs.empty) (M := ⊤)
      (Φ₁ := fun (outs : List DataVal) => iprop(⌜outs = [.lit (.int 40)]⌝))) $$ [Hb1] Hb0
    iintro %outs0 %houts0; subst houts0; step_wp_itree; wp_bind
    iapply (LeanDev.ITree.Iris.wp_wand (MSpecs := MagicSpecs.empty) (M := ⊤)
      (Φ₁ := fun (outs : List DataVal) => iprop(⌜outs = [.lit (.int 2)]⌝))) $$ [] Hb1
    iintro %outs1 %houts1; subst houts1; step_wp_itree
  · exact rg2PairMut_wp_gen _ rfl rfl 10 20

private theorem mainCs6b_hbc (fnEnv : FnEnv EmptyE) :
    BorrowChecksSafeNested cs6bProg fnEnv (SafeFunDecl.ofDecl mainCs6bDecl).toSymbolicFunDecl (fSemMainCs6b fnEnv) :=
  borrowChecksSafeNested_of_synthSome cs6bProg fnEnv _ 140 (fSemMainCs6b_some fnEnv)
private theorem cs6bSafeFuns_wf : ∀ fd ∈ cs6bSafeFuns, funDeclNestedSigWF fd.toSymbolicFunDecl = true := List.all_eq_true.mp (by decide)
private theorem cs6b_nodup : (cs6bLP.allSigs.map (·.name)).Nodup := by
  change ["result_is_ok_ref", "cb_cs6b", "run_guarded2", "main_cs6b", "catch_unwind2"].Nodup; decide
private theorem cs6b_fnEnv_eq (nm : String) :
    cs6bLP.fnEnv nm = if "catch_unwind2" == nm then some cs6bCuExtern.fSem else cs6bSafeFnEnv nm := by
  dsimp only [cs6bLP, LinkedProgNested.fnEnv, List.find?]
  have hname : cs6bCuExtern.sig.name = "catch_unwind2" := rfl
  rw [hname]; cases "catch_unwind2" == nm <;> rfl

private theorem cs6b_hbc : ∀ fd ∈ cs6bLP.safeFuns, ∃ f_sem, cs6bLP.fnEnv fd.decl.name = some f_sem ∧
    BorrowChecksSafeNested cs6bLP.toSymbolicProg cs6bLP.fnEnv fd.toSymbolicFunDecl f_sem := by
  have hprog_eq : cs6bLP.toSymbolicProg = cs6bProg := rfl
  have hn_rg : runGuarded2PairMutSafeDecl.decl.name = "run_guarded2" := rfl
  intro fd hfd; rw [hprog_eq]; simp only [cs6bLP, cs6bSafeFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hfd
  rcases hfd with rfl | rfl | rfl | rfl
  · exact ⟨fSemResultIsOk_cs6b, by simp [cs6b_fnEnv_eq, cs6bSafeFnEnv, resultIsOkRefDecl],
      BorrowChecksSafeNested.congr_fnEnv (fun _ hfn => nomatch hfn) (borrowChecksSafeNested_of_synthSome cs6bProg (fun _ => none) _ 80 fSemResultIsOk_cs6b_some)⟩
  · exact ⟨fSemCbCs6b, by simp [cs6b_fnEnv_eq, cs6bSafeFnEnv, cbCs6bDecl],
      BorrowChecksSafeNested.congr_fnEnv (fun _ hfn => nomatch hfn) (borrowChecksSafeNested_of_synthSome cs6bProg (fun _ => none) _ 80 fSemCbCs6b_some)⟩
  · refine ⟨fSemRg2PairMut, by simp [cs6b_fnEnv_eq, cs6bSafeFnEnv, hn_rg], BorrowChecksSafeNested.congr_fnEnv (fun fn hfn => ?_) (rg2PairMut_hbc _)⟩
    have hcf : runGuarded2PairMutSafeDecl.toSymbolicFunDecl.body.calledFuns = ["catch_unwind2", "result_is_ok_ref"] := rfl
    rw [hcf] at hfn; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hfn; rcases hfn with rfl | rfl <;> simp [cs6b_fnEnv_eq, cs6bSafeFnEnv]
  · refine ⟨fSemMainCs6b cs6bMainBaseEnv, by simp [cs6b_fnEnv_eq, cs6bSafeFnEnv, mainCs6bDecl], BorrowChecksSafeNested.congr_fnEnv (fun fn hfn => ?_) (mainCs6b_hbc cs6bMainBaseEnv)⟩
    have hcf : (SafeFunDecl.ofDecl mainCs6bDecl).toSymbolicFunDecl.body.calledFuns = ["run_guarded2"] := rfl
    rw [hcf] at hfn; simp only [List.mem_singleton] at hfn; subst hfn; simp [cs6b_fnEnv_eq, cs6bSafeFnEnv, cs6bMainBaseEnv]

private theorem cs6b_ext_sound [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS] : ∀ ef ∈ cs6bLP.externFuns,
    ExternFnBodySoundNested .NotStuck (fun _ => MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)) cs6bLP ef := by
  have hn_cb : cbCs6bDecl.sig.name = "cb_cs6b" := rfl
  have hprog_eq : cs6bLP.toSymbolicProg = cs6bProg := rfl
  intro ef hef; simp only [cs6bLP, List.mem_singleton] at hef; subst hef
  exact catchUnwindExtern_sound_of_mem .NotStuck (fun _ => MagicSpecs.empty) cs6bLP
    fSemCbCs6b "catch_unwind2" (List.Pairwise.cons (fun _ h => nomatch h) .nil) (List.mem_singleton.mpr rfl)
    (cbFd := (SafeFunDecl.ofDecl cbCs6bDecl).toSymbolicFunDecl) (by rw [hprog_eq, hn_cb]; decide) rfl
    (by simp [cs6b_fnEnv_eq, cs6bSafeFnEnv, cbCs6bDecl, LLBC.FunDecl.sig])

/-- Closed `.NotStuck` adequacy for `cs6b`: lowers `run_guarded2<E1, E2>` at
    `E1 = &'0 mut Int, E2 = &'1 mut Int` via `SubstTopExpandCall`, links with panicking callback
    `cb_cs6b` writing `*x = 40; *y = 2; .panic`, and proves `main_cs6b` observes `ok == false`
    and `x + y == 42` (`v = .val [.lit (.int 42)]`). -/
theorem cs6b_run_guarded2_pair_mut_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main_cs6b" [])
      (initPLProgRtState cs6bLP.toPLProg) (fun v _ => v = .val [.lit (.int 42)]) := by
  have hext_wf : ∀ ef ∈ cs6bLP.externFuns, ef.WellFormed := by
    intro ef hef; simp only [cs6bLP, List.mem_singleton] at hef; subst hef; exact catchUnwindExtern_wf fSemCbCs6b "catch_unwind2"
  have hfind_sig : cs6bLP.findSig? mainCs6bDecl.sig.name = some mainCs6bDecl.sig := by
    dsimp only [cs6bLP, cs6bSafeFuns, LinkedProgNested.findSig?, LinkedProgNested.allSigs]
    have h1 : (resultIsOkRefDecl [9, 0, 1]).name = "result_is_ok_ref" := rfl
    have h2 : cbCs6bDecl.name = "cb_cs6b" := rfl
    have h3 : runGuarded2PairMutSafeDecl.decl.name = "run_guarded2" := rfl
    have h4 : mainCs6bDecl.name = "main_cs6b" := rfl
    simp [List.find?, LLBC.FunDecl.sig, h1, h2, h3, h4]
  refine pl_adequate_lit_of_linkedProgNested_wp (GF := LLBC.Iris.LLBCS)
    (lp := cs6bLP) cs6b_nodup hext_wf cs6bSafeFuns_wf cs6b_hbc (.int 42) (sig := mainCs6bDecl.sig) hfind_sig rfl rfl
    (f_sem := fSemMainCs6b cs6bMainBaseEnv) (by simp [cs6b_fnEnv_eq, cs6bSafeFnEnv, mainCs6bDecl, LLBC.FunDecl.sig]) (fun [_] _ => ?_) rfl
  imodintro; iexists (fun _ => MagicSpecs.empty); isplitl []
  · ipureintro; exact cs6b_ext_sound
  · iapply (LeanDev.ITree.Iris.wp_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ₁ := fun r => iprop(⌜r = .inl (.lit (.int 42), [])⌝)))
    · iintro %r %hr; ipureintro; subst hr; rfl
    · exact mainCs6b_wp_gen cs6bMainBaseEnv rfl

/-! ### 3.4 `cs6d`: Nested `&'0 mut U` (`U = (&'2 mut Int, &'3 mut Int)`) via `SubstTopFanoutCall` -/

def θ_cs6d : TySubst := fun i => if i == 0 then .int else .pair (.refMut 2 .int) (.refMut 3 .int)
def runGuardedNestedMutSafeDecl : SafeFunDecl := substGFunDecl θ_cs6d runGuardedNestedMutGenDecl
def cbCs6dDecl : LLBC.FunDecl :=
  let (env, ret) := (Var.of "env" (.refMut 1 .int), Var.of "ret" .unit)
  { name := "cb_cs6d", regions := [1, 2, 3], params := [env.decl], locals := [], retVar := ret, retTy := .unit,
    body := seq [env.deref.assign_to (i 42), .panic] }
def mainCs6dDecl : LLBC.FunDecl :=
  let uTy : LLBC.Ty := .pair (.refMut 2 .int) (.refMut 3 .int)
  let (x, a, b, ok, ab) := (Var.of "x" .int, Var.of "a" .int, Var.of "b" .int, Var.of "ok" .bool, Var.of "ab" .int)
  let (r, ra, rb) := (Var.of "r" (.refMut 1 .int), Var.of "ra" (.refMut 2 .int), Var.of "rb" (.refMut 3 .int))
  let (pr, ctx, c1, c2, c3, ret) := (Var.of "pr" uTy, Var.of "ctx" (.refMut 0 uTy), Var.of "c1" .bool, Var.of "c2" .bool, Var.of "c3" .bool, Var.of "ret" .int)
  { name := "main_cs6d", regions := [0, 1, 2, 3], params := [],
    locals := [x.decl, a.decl, b.decl, ab.decl, r.decl, ra.decl, rb.decl, pr.decl, ctx.decl, ok.decl, c1.decl, c2.decl, c3.decl], retVar := ret, retTy := .int,
    body := seq [x.assign_to (i 10), a.assign_to (i 1), b.assign_to (i 2),
      r.assign_to (x.borrowed Mut), ra.assign_to (a.borrowed Mut), rb.assign_to (b.borrowed Mut),
      pr.assign_to (p ra.moved rb.moved), ctx.assign_to (pr.borrowed Mut),
      call ok "run_guarded_nested_mut" [r.moved, ctx.moved], c1.assign_to (.unop .not ok.copied), assert_ c1.copied,
      c2.assign_to (x.copied.eq (i 42)), assert_ c2.copied,
      ab.assign_to (a.copied.add b.copied), c3.assign_to (ab.copied.eq (i 3)), assert_ c3.copied,
      ret.assign_to x.copied, .ret] }
def cs6dCuStub : LLBCSharp.FunDecl := ExternFunNested.stubOfSig (catchUnwindSig cbCs6dDecl.sig "catch_unwind_mut")
def cs6dSafeFuns : List SafeFunDecl :=
  [SafeFunDecl.ofDecl (resultIsOkDecl [2, 3]), SafeFunDecl.ofDecl cbCs6dDecl, runGuardedNestedMutSafeDecl, SafeFunDecl.ofDecl mainCs6dDecl]
def cs6dProg : LLBCSharp.Prog := SafeProg.toSymbolicProg cs6dSafeFuns ++ [cs6dCuStub]
private theorem fSemResultIsOk_cs6d_some :
    (synthesizeFunSemITree? (E := EmptyE) noPol cs6dProg (fun _ => none)
      (SafeFunDecl.ofDecl (resultIsOkDecl [2, 3])).toSymbolicFunDecl 80).isSome = true := by decide
def fSemResultIsOk_cs6d : FnSem EmptyE :=
  (synthesizeFunSemITree? noPol cs6dProg (fun _ => none) (SafeFunDecl.ofDecl (resultIsOkDecl [2, 3])).toSymbolicFunDecl 80).get fSemResultIsOk_cs6d_some
private theorem fSemCbCs6d_some :
    (synthesizeFunSemITree? (E := EmptyE) noPol cs6dProg (fun _ => none)
      (SafeFunDecl.ofDecl cbCs6dDecl).toSymbolicFunDecl 80).isSome = true := by decide
def fSemCbCs6d : FnSem EmptyE :=
  (synthesizeFunSemITree? noPol cs6dProg (fun _ => none) (SafeFunDecl.ofDecl cbCs6dDecl).toSymbolicFunDecl 80).get fSemCbCs6d_some
noncomputable def cs6dCuExtern : ExternFunNested EmptyE := catchUnwindExtern cbCs6dDecl.sig fSemCbCs6d "catch_unwind_mut"
noncomputable def rgnNestedSem (fnEnv : FnEnv EmptyE) : FnSem EmptyE :=
  synthGenFnSemDagFanoutCall (noReorgHint _) (noRelHint _) cs6dProg fnEnv θ_cs6d runGuardedNestedMutGenDeriv rgnFinalHint
noncomputable def fSemRgnNested : FnSem EmptyE :=
  rgnNestedSem (fun nm => if nm == "catch_unwind_mut" then some cs6dCuExtern.fSem else if nm == "result_is_ok" then some fSemResultIsOk_cs6d else none)
private noncomputable def cs6dMainBaseEnv : FnEnv EmptyE := fun nm => if nm == "run_guarded_nested_mut" then some fSemRgnNested else none
set_option maxRecDepth 2048 in
private theorem fSemMainCs6d_some (fnEnv : FnEnv EmptyE) :
    (synthesizeFunSemITree? noPol cs6dProg fnEnv (SafeFunDecl.ofDecl mainCs6dDecl).toSymbolicFunDecl 200).isSome = true := rfl
set_option maxRecDepth 2048 in
def fSemMainCs6d (fnEnv : FnEnv EmptyE) : FnSem EmptyE :=
  (synthesizeFunSemITree? noPol cs6dProg fnEnv (SafeFunDecl.ofDecl mainCs6dDecl).toSymbolicFunDecl 200).get (fSemMainCs6d_some fnEnv)
noncomputable def cs6dSafeFnEnv : FnEnv EmptyE := fun nm =>
  if nm == "result_is_ok" then some fSemResultIsOk_cs6d else if nm == "cb_cs6d" then some fSemCbCs6d
  else if nm == "run_guarded_nested_mut" then some fSemRgnNested else if nm == "main_cs6d" then some (fSemMainCs6d cs6dMainBaseEnv) else none
noncomputable def cs6dLP : LinkedProgNested EmptyE :=
  { externFuns := [cs6dCuExtern], safeFuns := cs6dSafeFuns, safeFnEnv := cs6dSafeFnEnv }

private theorem rgnNested_wf : FunDeclDagSubstWFFanout runGuardedNestedMutGenDecl θ_cs6d := by
  have htvar_p : ∀ p ∈ runGuardedNestedMutGenDecl.params, SubstInitFinalDagFanout.tvarIn runGuardedNestedMutGenDecl.tyParams p.2 = true := by
    intro p hp; simp only [runGuardedNestedMutGenDecl, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
    rcases hp with rfl | rfl <;> simp [runGuardedNestedMutGenDecl, SubstInitFinalDagFanout.tvarIn]
  have hexp_p : ∀ p ∈ runGuardedNestedMutGenDecl.params, SubstInitFinalDagFanout.explicitRegsIn runGuardedNestedMutGenDecl.regions p.2 = true := by
    intro p hp; simp only [runGuardedNestedMutGenDecl, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
    rcases hp with rfl | rfl <;> simp [runGuardedNestedMutGenDecl, SubstInitFinalDagFanout.explicitRegsIn]
  have hadt_p : ∀ p ∈ runGuardedNestedMutGenDecl.params, SubstInitFinalDagFanout.adtTyArgsNoBorrows runGuardedNestedMutGenDecl.tyParams p.2 = true := by
    intro p hp; simp only [runGuardedNestedMutGenDecl, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
    rcases hp with rfl | rfl <;> simp [runGuardedNestedMutGenDecl, SubstInitFinalDagFanout.adtTyArgsNoBorrows]
  refine ⟨validTySubstMultiBool_sound (by decide), by decide, ?_, ?_, ?_, ?_,
    htvar_p, by simp [runGuardedNestedMutGenDecl, SubstInitFinalDagFanout.tvarIn],
    hexp_p, by simp [runGuardedNestedMutGenDecl, SubstInitFinalDagFanout.explicitRegsIn], by decide, by decide,
    hadt_p, by simp [runGuardedNestedMutGenDecl, SubstInitFinalDagFanout.adtTyArgsNoBorrows],
    by decide, by decide, by decide, rfl, ?_, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩
  · intro tp htp hnb; simp [runGuardedNestedMutGenDecl] at htp; rcases htp with rfl | rfl; cases hnb; exact ⟨11, rfl⟩
  · intro tp htp hnb; simp [runGuardedNestedMutGenDecl] at htp; rcases htp with rfl | rfl; rfl; cases hnb
  · intro tp htp r_tp hr; simp [runGuardedNestedMutGenDecl] at htp; rcases htp with rfl | rfl <;> cases hr; decide
  · intro tp htp tp' htp' hne; simp [runGuardedNestedMutGenDecl] at htp htp'
    rcases htp with rfl | rfl <;> rcases htp' with rfl | rfl <;> first | exact absurd rfl hne | decide
  · intro tp htp hnb r_tp hr _ rs hrs; simp [runGuardedNestedMutGenDecl] at htp; rcases htp with rfl | rfl; cases hnb
    cases hr; revert rs hrs; decide

private def isRgnProjLoanOk (B : GRegionAbs) (p : GAbsProj) : Bool :=
  match p with | .projLoans _ _ _ => decide (p = .projLoans 2 (.tvar 1) [11] ∧ B.regions = [11]) | _ => true

private theorem rgnNested_eval_valid :
    symEvalStmtGen_validFanoutCall (noReorgHint _) (noRelHint _) cs6dProg θ_cs6d runGuardedNestedMutGenDeriv.hevalOf := by
  have hexp : ∀ r ∈ ([1, 0] : List LLBC.RegionVar), SubstGInstSigFanout.ExplicitRegScoped rgn_tps θ_cs6d r := by
    intro r hr; refine ⟨fun tp htp => ?_, fun tp htp => ?_⟩ <;>
      (simp [rgn_tps, runGuardedNestedMutGenDecl] at htp; rcases htp with rfl | rfl <;> (revert r hr; decide))
  have hsc11 : SubstGInstSigFanout.ScopedReg rgn_tps θ_cs6d 11 := Or.inr ⟨rgn_tp1, by decide, rfl, rfl⟩
  have hproj_ok : ∀ Ω : GState, (∀ B ∈ Ω.abs, ∀ p ∈ B.projs, isRgnProjLoanOk B p = true) →
      ∀ A ∈ Ω.abs, ∀ σ τ R, GAbsProj.projLoans σ τ R ∈ A.projs →
        τ.nestedMutShapeOkGen rgn_tps = true ∧
        (∀ ρ ∈ τ.allExplicitRegions, SubstGInstSigFanout.ExplicitRegScoped rgn_tps θ_cs6d ρ) ∧
        (∀ r, τ.containsRegion rgn_tps r = true → SubstGInstSigFanout.ScopedReg rgn_tps θ_cs6d r) ∧
        (∀ r ∈ R, SubstGInstSigFanout.ScopedReg rgn_tps θ_cs6d r) ∧
        (∀ r ∈ R, τ.containsRegion rgn_tps r = true) ∧ (A.isImplicit = true → ∀ r ∈ R, r ∈ A.regions) := by
    intro Ω hΩ A hA σ τ R hp; obtain ⟨heq, hreg⟩ := of_decide_eq_true (hΩ A hA _ hp); cases heq
    exact ⟨rfl, (fun _ h => by cases h),
      (fun r hr => by simp [GTy.containsRegion, rgn_tps, runGuardedNestedMutGenDecl] at hr; subst hr; exact hsc11),
      (fun r hr => by simp at hr; subst hr; exact hsc11),
      (fun r hr => by simp at hr; subst hr; rfl), (fun _ r hr => by rw [hreg]; exact hr)⟩
  have hv_step2 : symEvalStmtGen_validFanoutCall (noReorgHint _) (noRelHint _) cs6dProg θ_cs6d rgn_step2 := by
    dsimp only [rgn_step2, symEvalStmtGen_validFanoutCall, EvalArgsGen.MoveTyEqFanout, EvalOpGen.MoveTyEqFanout]
    exact ⟨⟨by decide, trivial⟩, ⟨cs6dCuStub, by decide, by decide, by decide, rfl, rfl, rfl,
      (fun r hr => hexp r (by revert r hr; decide)), by decide, by decide, by decide,
      (fun τ hτ ρ hρ => by
        simp [gCatchUnwindMutSig, mapRegionsGTy, substGTyGen] at hτ; subst hτ
        exact hexp ρ (by revert ρ hρ; decide)),
      (fun τ hτ r hr => by
        simp [gCatchUnwindMutSig, mapRegionsGTy, substGTyGen] at hτ; subst hτ
        simp [GTy.containsRegion, rgn_tps, runGuardedNestedMutGenDecl] at hr; subst hr; exact Or.inr (by decide)),
      by decide, by decide, (fun _ h => by cases h), (fun _ h => by cases h), by decide,
      (fun _ _ _ _ _ he => by cases he), hproj_ok rgn_Ω₂_n (by decide),
      (by intro A hA id hid; unfold GState.FreshAbsId GState.hasAbsId; revert A hA id hid; decide),
      (by intro c hc; revert c hc; decide), (fun _ => by decide), (fun h => absurd rfl h)⟩⟩
  have hv_step3 : symEvalStmtGen_validFanoutCall (noReorgHint _) (noRelHint _) cs6dProg θ_cs6d rgn_step3 := by
    dsimp only [rgn_step3, symEvalStmtGen_validFanoutCall, EvalArgsGen.MoveTyEqFanout, EvalOpGen.MoveTyEqFanout]
    exact ⟨⟨by decide, trivial⟩, ⟨(SafeFunDecl.ofDecl (resultIsOkDecl [2, 3])).toSymbolicFunDecl,
      by decide, by decide, by decide, rfl, rfl, rfl, (fun _ h => by cases h), by decide, by decide, by decide,
      (fun τ hτ _ hρ => by simp [gResultIsOkSig, mapRegionsGTy, substGTyGen] at hτ; subst hτ; cases hρ),
      (fun τ hτ _ hr => by simp [gResultIsOkSig, mapRegionsGTy, substGTyGen] at hτ; subst hτ; cases hr),
      by decide, by decide, (fun _ h => by cases h), (fun _ h => by cases h), by decide,
      (fun _ _ _ _ _ he => by cases he), hproj_ok rgn_Ω₃_n (by decide),
      (by intro A hA id hid; unfold GState.FreshAbsId GState.hasAbsId; revert A hA id hid; decide),
      (by intro c hc; revert c hc; decide), (fun _ => by decide), (fun h => absurd rfl h)⟩⟩
  have hv_reorgA : rgn_reorgA.validFanout false rgn_tps θ_cs6d := by
    dsimp only [rgn_reorgA, ReorgGen.validFanout, ReleaseAbsValsGen.validFanout, ReleaseAbsProjsGen.validFanout]
    repeat' (first | intro _ | apply And.intro | exact trivial | rfl | decide)
  have hv_reorgB : rgn_reorgB.validFanout false rgn_tps θ_cs6d := by
    dsimp only [rgn_reorgB, ReorgGen.validFanout, ReleaseAbsValsGen.validFanout, ReleaseAbsProjsGen.validFanout]
    repeat' (first | intro _ | apply And.intro | exact trivial | rfl | decide)
  dsimp only [runGuardedNestedMutGenDeriv, GenDeriv.hevalOf, rgn_eval, rgn_step1,
    symEvalStmtGen_validFanoutCall, symEvalContGen_validFanoutCall, EvalRvalGen.MoveTyEqFanout, EvalOpGen.MoveTyEqFanout]
  refine ⟨⟨by decide, fun _ => ?_⟩, ⟨⟨hv_step2, ⟨⟨hv_reorgA, ⟨hv_step3, ⟨⟨hv_reorgB, trivial⟩, trivial⟩⟩⟩, trivial⟩⟩, trivial⟩⟩
  dsimp only [ReorgGen.splitPendingValidFanout]
  refine ⟨by decide, by decide, ?_, ⟨rfl, rfl⟩, rfl, rfl,
    LLBCSharp.State.ext (fun _ => by dsimp only [taintFloorState]; rfl) (by decide),
    (fun t ht => by simp only [List.mem_singleton] at ht; subst ht; exact ⟨_, rfl, rfl⟩),
    (fun t ht => ?_), rfl, (fun B hB p hp h => by have his := h.1; clear h; revert B hB p hp his; decide), by decide, by decide⟩
  · refine List.Pairwise.cons (fun t ht a ha1 ha2 => ?_) (List.pairwise_singleton _ _); revert t ht a ha1 ha2; decide
  · cases hf : (substGStateFanout rgn_tps θ_cs6d rgn_Ω₁_s2).findAbs? t.pipeId with
    | none => exfalso; revert t ht hf; decide
    | some Ap => exact ⟨Ap, rfl, by clear Ap hf; unfold LLBCSharp.State.UniqueAbsAt; revert t ht; decide,
        by revert t ht Ap hf; decide, by revert t ht Ap hf; decide⟩

private theorem rgnNested_exit_valid :
    GenDerivDagExitValidFanout rgnFinalHint θ_cs6d runGuardedNestedMutGenDeriv.hinitOf runGuardedNestedMutGenDeriv.hexitOf := by
  intro p hp hret; dsimp only [GenDeriv.SOf, GenDeriv.hinitOf, GenDeriv.hexitOf, runGuardedNestedMutGenDeriv] at hp ⊢
  rw [List.mem_singleton] at hp; subst hp; dsimp only [pickFinalRet, pickFinal]; rw [rgnFinalHint_exit]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · dsimp only [finalSymRelOf, rgnFinal, rgn_rel_final, clearUnnamed, StateRelGen.validFanout]
    repeat' apply And.intro
    all_goals first | exact trivial | (intro _ h; cases h) | rfl | decide
  · intro q hq c hc _ l hl
    have hqe : q = (rgn_tp1, 11) := (by decide : ∀ x ∈ runGuardedNestedMutGenDecl.implicitRegions, x = (rgn_tp1, 11)) q hq
    subst hqe
    have hcc : c = 2 ∨ c = 3 := (by decide : ∀ x ∈ (LLBCSharp.toSymbolicTy (θ_cs6d rgn_tp1.id)).allRegions, x = 2 ∨ x = 3) c hc
    change l ∈ [GInternalLink.symProj 2 (.tvar 1)] at hl; rw [List.mem_singleton] at hl; subst hl
    rcases hcc with rfl | rfl <;> exact ⟨by decide, by decide⟩
  · intro q hq _ l hl
    have hqe : q = (rgn_tp1, 11) := (by decide : ∀ x ∈ runGuardedNestedMutGenDecl.implicitRegions, x = (rgn_tp1, 11)) q hq
    subst hqe; change l ∈ [GInternalLink.symProj 2 (.tvar 1)] at hl; rw [List.mem_singleton] at hl; subst hl; decide
  · intro c hc
    have hce : c = 2 ∨ c = 3 := (by decide : ∀ x ∈ (substGFunDecl θ_cs6d runGuardedNestedMutGenDecl).toSymbolicFunDecl.nestedInnerRegionsDag, x = 2 ∨ x = 3) c hc
    rcases hce with rfl | rfl <;> rfl

private theorem cs6d_find_cu : cs6dProg.findFun? "catch_unwind_mut" = some cs6dCuStub := by decide
private theorem cs6d_find_ok : cs6dProg.findFun? "result_is_ok" = some (SafeFunDecl.ofDecl (resultIsOkDecl [2, 3])).toSymbolicFunDecl := by decide
private theorem cs6d_taint_ids_eq :
    ((if (substGFunDecl θ_cs6d runGuardedNestedMutGenDecl).toSymbolicFunDecl.hasNonStaticMutSignature ||
        !(substGFunDecl θ_cs6d runGuardedNestedMutGenDecl).toSymbolicFunDecl.isPureShrCallee
      then runGuardedNestedMutGenDeriv.Ω₀Of.abs.map GRegionAbs.absId else []) ++
      collectCallTaintIdsFanoutCall cs6dProg runGuardedNestedMutGenDeriv.hevalOf) =
    runGuardedNestedMutGenDeriv.Ω₀Of.abs.map GRegionAbs.absId := by
  have hb : ((substGFunDecl θ_cs6d runGuardedNestedMutGenDecl).toSymbolicFunDecl.hasNonStaticMutSignature ||
      !(substGFunDecl θ_cs6d runGuardedNestedMutGenDecl).toSymbolicFunDecl.isPureShrCallee) = true := by decide
  have hc : collectCallTaintIdsFanoutCall cs6dProg runGuardedNestedMutGenDeriv.hevalOf = [] := by
    dsimp only [runGuardedNestedMutGenDeriv, rgn_eval, rgn_step1, rgn_step2, rgn_reorgA, rgn_step3, rgn_reorgB,
      GenDeriv.hevalOf, collectCallTaintIdsFanoutCall, collectCallTaintIdsContFanoutCall, callTaintIdsFanout]
    rw [cs6d_find_cu, cs6d_find_ok]; decide
  rw [hb, hc]; simp

private theorem rgnNested_eval_taint :
    SymEvalStmtGenCallTaintOk_fan (noRelHint _) cs6dProg
      ((if (substGFunDecl θ_cs6d runGuardedNestedMutGenDecl).toSymbolicFunDecl.hasNonStaticMutSignature ||
          !(substGFunDecl θ_cs6d runGuardedNestedMutGenDecl).toSymbolicFunDecl.isPureShrCallee
        then runGuardedNestedMutGenDeriv.Ω₀Of.abs.map GRegionAbs.absId else []) ++
        collectCallTaintIdsFanoutCall cs6dProg runGuardedNestedMutGenDeriv.hevalOf) runGuardedNestedMutGenDeriv.hevalOf := by
  rw [cs6d_taint_ids_eq]
  dsimp only [runGuardedNestedMutGenDeriv, rgn_eval, rgn_step1, rgn_step2, rgn_reorgA, rgn_step3, rgn_reorgB,
    GenDeriv.hevalOf, GenDeriv.Ω₀Of, SymEvalStmtGenCallTaintOk_fan, SymEvalContGenCallTaintOk_fan]
  rw [cs6d_find_cu, cs6d_find_ok]; repeat' apply And.intro
  all_goals first | exact True.intro | decide

private theorem rgnNested_exit_taint :
    ∀ p (hp : p ∈ runGuardedNestedMutGenDeriv.SOf) (hret : p.1 = .ret),
      StateRelGenTaintOk_fan
        ((if (substGFunDecl θ_cs6d runGuardedNestedMutGenDecl).toSymbolicFunDecl.hasNonStaticMutSignature ||
            !(substGFunDecl θ_cs6d runGuardedNestedMutGenDecl).toSymbolicFunDecl.isPureShrCallee
          then runGuardedNestedMutGenDeriv.Ω₀Of.abs.map GRegionAbs.absId else []) ++
          collectCallTaintIdsFanoutCall cs6dProg runGuardedNestedMutGenDeriv.hevalOf)
        true (finalSymRelOf (pickFinalRet rgnFinalHint runGuardedNestedMutGenDeriv.hexitOf hp hret).2) := by
  rw [cs6d_taint_ids_eq]; intro p hp hret
  dsimp only [GenDeriv.SOf, GenDeriv.Ω₀Of, GenDeriv.hexitOf, runGuardedNestedMutGenDeriv] at hp hret ⊢
  rw [List.mem_singleton] at hp; subst hp; dsimp only [pickFinalRet, pickFinal]; rw [rgnFinalHint_exit]
  dsimp only [finalSymRelOf, rgnFinal, rgn_rel_final, StateRelGenTaintOk_fan]
  refine ⟨?_, ?_, ?_, ?_, True.intro, True.intro⟩ <;> ((conv => arg 3; whnf); simp [StateRelGenTaintOk_fan])

private theorem rgnNested_split_taint :
    SymEvalStmtGenSplitTaintOk_fan θ_cs6d
      ((if (substGFunDecl θ_cs6d runGuardedNestedMutGenDecl).toSymbolicFunDecl.hasNonStaticMutSignature ||
          !(substGFunDecl θ_cs6d runGuardedNestedMutGenDecl).toSymbolicFunDecl.isPureShrCallee
        then runGuardedNestedMutGenDeriv.Ω₀Of.abs.map GRegionAbs.absId else []) ++
        collectCallTaintIdsFanoutCall cs6dProg runGuardedNestedMutGenDeriv.hevalOf)
      true runGuardedNestedMutGenDeriv.hevalOf := by
  rw [cs6d_taint_ids_eq]
  dsimp only [runGuardedNestedMutGenDeriv, rgn_eval, rgn_step1, rgn_step2, rgn_reorgA, rgn_step3, rgn_reorgB,
    GenDeriv.hevalOf, GenDeriv.Ω₀Of, SymEvalStmtGenSplitTaintOk_fan, SymEvalContGenSplitTaintOk_fan]
  refine ⟨⟨True.intro, fun _ => ⟨fun _ t ht => ?_, fun hf => by cases hf⟩⟩,
    ⟨True.intro, ⟨⟨True.intro, ⟨True.intro, True.intro⟩⟩, True.intro⟩⟩, True.intro⟩
  revert t ht; decide

private theorem rgnNested_hbc (fnEnv : FnEnv EmptyE) :
    BorrowChecksSafeNested cs6dProg fnEnv runGuardedNestedMutSafeDecl.toSymbolicFunDecl (rgnNestedSem fnEnv) :=
  borrowChecksSafeNested_of_genDeriv_dag_fanout_call_with
    (noReorgHint _) (noRelHint _) cs6dProg fnEnv θ_cs6d rgnNested_wf runGuardedNestedMutGenDeriv rgnFinalHint
    rgnNested_eval_valid rgnNested_exit_valid
    (hdisj_call := by
      have hc : collectCallTaintIdsFanoutCall cs6dProg runGuardedNestedMutGenDeriv.hevalOf = [] := by
        dsimp only [runGuardedNestedMutGenDeriv, rgn_eval, rgn_step1, rgn_step2, rgn_reorgA, rgn_step3, rgn_reorgB,
          GenDeriv.hevalOf, collectCallTaintIdsFanoutCall, collectCallTaintIdsContFanoutCall, callTaintIdsFanout]
        rw [cs6d_find_cu, cs6d_find_ok]; decide
      rw [hc]; intro _ _ h; cases h)
    (heval_taint := rgnNested_eval_taint) (hexit_taint := rgnNested_exit_taint) (hsplit_taint := rgnNested_split_taint)

private theorem fSemResultIsOk_cs6d_wp {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢ LeanDev.ITree.Iris.wp (GF := GF) (E := EmptyE) MagicSpecs.empty ⊤
        (fSemResultIsOk_cs6d [.inr (.lit .unit)]) (fun r => iprop(⌜r = .inl (.lit (.bool false), [])⌝)) := by
  istart; unfold fSemResultIsOk_cs6d; dsimp only [Option.get]; step_wp_itree
private theorem fSemCbCs6d_wp {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] (x : Int) :
    ⊢ LeanDev.ITree.Iris.wp (GF := GF) (E := EmptyE) MagicSpecs.empty ⊤ (fSemCbCs6d [.lit (.int x)])
        (fun r => iprop(∃ b0 b1 b2, ⌜r = .inr [b0, b1, b2]⌝ ∗
          LeanDev.ITree.Iris.wp MagicSpecs.empty ⊤ (b0 []) (fun (outs : List DataVal) => iprop(⌜outs = [.lit (.int 42)]⌝)) ∗
          LeanDev.ITree.Iris.wp MagicSpecs.empty ⊤ (b1 []) (fun (outs : List DataVal) => iprop(⌜outs = []⌝)) ∗
          LeanDev.ITree.Iris.wp MagicSpecs.empty ⊤ (b2 []) (fun (outs : List DataVal) => iprop(⌜outs = []⌝)))) := by
  istart; unfold fSemCbCs6d; dsimp only [Option.get]; step_wp_itree; imodintro; iexists _, _, _; isplitl []; · ipureintro; rfl
  isplitl []; · step_wp_itree
  isplitl []; · step_wp_itree
  step_wp_itree

private theorem rgnNested_wp_gen {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (fnEnv : FnEnv EmptyE) (hcu : fnEnv "catch_unwind_mut" = some cs6dCuExtern.fSem)
    (hok : fnEnv "result_is_ok" = some fSemResultIsOk_cs6d) (x a b : Int) :
    ⊢ LeanDev.ITree.Iris.wp (GF := GF) (E := EmptyE) MagicSpecs.empty ⊤
        (rgnNestedSem fnEnv [.lit (.int x), .pair (.lit (.int a)) (.lit (.int b))])
        (fun r => iprop(∃ b0 b1 bp2 bm2 bp3 bm3,
          ⌜r = .inl (.lit (.bool false), [b0, b1, bp2, bm2, bp3, bm3])⌝ ∗
          LeanDev.ITree.Iris.wp MagicSpecs.empty ⊤ (b0 []) (fun (outs : List DataVal) => iprop(⌜outs = [.pair (.lit (.int a)) (.lit (.int b))]⌝)) ∗
          LeanDev.ITree.Iris.wp MagicSpecs.empty ⊤ (b1 []) (fun (outs : List DataVal) => iprop(⌜outs = [.lit (.int 42)]⌝)) ∗
          (∀ p2 : Int, LeanDev.ITree.Iris.wp MagicSpecs.empty ⊤ (bp2 [.lit (.int p2)]) (fun (outs : List DataVal) => iprop(⌜outs = [.lit (.int p2)]⌝))) ∗
          (∀ w2 : Int, LeanDev.ITree.Iris.wp MagicSpecs.empty ⊤ (bm2 [.lit (.int w2)]) (fun (outs : List DataVal) => iprop(⌜outs = [.lit (.int w2)]⌝))) ∗
          (∀ p3 : Int, LeanDev.ITree.Iris.wp MagicSpecs.empty ⊤ (bp3 [.lit (.int p3)]) (fun (outs : List DataVal) => iprop(⌜outs = [.lit (.int p3)]⌝))) ∗
          (∀ w3 : Int, LeanDev.ITree.Iris.wp MagicSpecs.empty ⊤ (bm3 [.lit (.int w3)]) (fun (outs : List DataVal) => iprop(⌜outs = [.lit (.int w3)]⌝))))) := by
  istart; unfold rgnNestedSem synthGenFnSemDagFanoutCall; (conv => arg 2; arg 3; congr; · whnf)
  step_wp_itree; rw [hcu]; dsimp only [cs6dCuExtern, catchUnwindExtern]; wp_bind; wp_step_later; iapply wp_catchUnwindSem
  iapply (LeanDev.ITree.Iris.wp_wand (MSpecs := MagicSpecs.empty) (M := ⊤)
    (Φ₁ := fun r => iprop(∃ c0 c1 c2, ⌜r = .inr [c0, c1, c2]⌝ ∗
      LeanDev.ITree.Iris.wp MagicSpecs.empty ⊤ (c0 []) (fun (outs : List DataVal) => iprop(⌜outs = [.lit (.int 42)]⌝)) ∗
      LeanDev.ITree.Iris.wp MagicSpecs.empty ⊤ (c1 []) (fun (outs : List DataVal) => iprop(⌜outs = []⌝)) ∗
      LeanDev.ITree.Iris.wp MagicSpecs.empty ⊤ (c2 []) (fun (outs : List DataVal) => iprop(⌜outs = []⌝)))))
  · iintro %r1 ⟨%c0, %c1, %c2, %hr1, Hc0, Hc1, Hc2⟩; subst hr1; imodintro; step_wp_itree; wp_bind
    iapply (LeanDev.ITree.Iris.wp_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ₁ := fun (outs : List DataVal) => iprop(⌜outs = []⌝))) $$ [Hc0 Hc2] Hc1
    iintro %o1 %ho1; subst ho1; step_wp_itree; wp_bind
    iapply (LeanDev.ITree.Iris.wp_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ₁ := fun (outs : List DataVal) => iprop(⌜outs = []⌝))) $$ [Hc0] Hc2
    iintro %o2 %ho2; subst ho2; step_wp_itree; wp_bind
    iapply (LeanDev.ITree.Iris.wp_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ₁ := fun (outs : List DataVal) => iprop(⌜outs = [.lit (.int 42)]⌝))) $$ [] Hc0
    iintro %o0 %ho0; subst ho0; step_wp_itree; rw [hok]; dsimp only; wp_bind; wp_step_later
    iapply (LeanDev.ITree.Iris.wp_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ₁ := fun r => iprop(⌜r = .inl (.lit (.bool false), [])⌝)))
    · iintro %r2 %hr2; subst hr2; step_wp_itree; imodintro; iexists _, _, _, _, _, _; isplitl []; · ipureintro; rfl
      isplitl []; · simp only [pickFinalRet, pickFinal, rgnFinalHint_exit]; (conv => arg 2; arg 3; norm_itree_lhs); step_wp_itree
      isplitl []; · simp only [pickFinalRet, pickFinal, rgnFinalHint_exit]; step_wp_itree
      isplitl []; · iintro %p2; step_wp_itree
      isplitl []; · iintro %w2; simp only [pickFinalRet, pickFinal, rgnFinalHint_exit]; step_wp_itree
      isplitl []; · iintro %p3; step_wp_itree
      iintro %w3; simp only [pickFinalRet, pickFinal, rgnFinalHint_exit]; step_wp_itree
    · exact fSemResultIsOk_cs6d_wp
  · exact fSemCbCs6d_wp x

private theorem mainCs6d_wp_gen {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (fnEnv : FnEnv EmptyE) (hrgn : fnEnv "run_guarded_nested_mut" = some fSemRgnNested) :
    ⊢ LeanDev.ITree.Iris.wp (GF := GF) (E := EmptyE) MagicSpecs.empty ⊤
        (fSemMainCs6d fnEnv []) (fun r => iprop(⌜r = .inl (.lit (.int 42), [])⌝)) := by
  istart; unfold fSemMainCs6d; (conv => arg 2; arg 3; congr; · whnf)
  dsimp only [Option.get]; step_wp_itree; rw [hrgn]; dsimp only; wp_bind; wp_step_later
  iapply (LeanDev.ITree.Iris.wp_wand (MSpecs := MagicSpecs.empty) (M := ⊤)
    (Φ₁ := fun r => iprop(∃ b0 b1 bp2 bm2 bp3 bm3,
      ⌜r = .inl (.lit (.bool false), [b0, b1, bp2, bm2, bp3, bm3])⌝ ∗
      LeanDev.ITree.Iris.wp MagicSpecs.empty ⊤ (b0 []) (fun (outs : List DataVal) => iprop(⌜outs = [.pair (.lit (.int 1)) (.lit (.int 2))]⌝)) ∗
      LeanDev.ITree.Iris.wp MagicSpecs.empty ⊤ (b1 []) (fun (outs : List DataVal) => iprop(⌜outs = [.lit (.int 42)]⌝)) ∗
      (∀ p2 : Int, LeanDev.ITree.Iris.wp MagicSpecs.empty ⊤ (bp2 [.lit (.int p2)]) (fun (outs : List DataVal) => iprop(⌜outs = [.lit (.int p2)]⌝))) ∗
      (∀ w2 : Int, LeanDev.ITree.Iris.wp MagicSpecs.empty ⊤ (bm2 [.lit (.int w2)]) (fun (outs : List DataVal) => iprop(⌜outs = [.lit (.int w2)]⌝))) ∗
      (∀ p3 : Int, LeanDev.ITree.Iris.wp MagicSpecs.empty ⊤ (bp3 [.lit (.int p3)]) (fun (outs : List DataVal) => iprop(⌜outs = [.lit (.int p3)]⌝))) ∗
      (∀ w3 : Int, LeanDev.ITree.Iris.wp MagicSpecs.empty ⊤ (bm3 [.lit (.int w3)]) (fun (outs : List DataVal) => iprop(⌜outs = [.lit (.int w3)]⌝))))))
  · iintro %r1 ⟨%b0, %b1, %bp2, %bm2, %bp3, %bm3, %hr1, Hb0, Hb1, Hbp2, Hbm2, Hbp3, Hbm3⟩; subst hr1; step_wp_itree; wp_bind
    iapply (LeanDev.ITree.Iris.wp_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ₁ := fun (outs : List DataVal) => iprop(⌜outs = [.lit (.int 42)]⌝))) $$ [Hb0 Hbp2 Hbm2 Hbp3 Hbm3] Hb1
    iintro %o1 %ho1; subst ho1; step_wp_itree; wp_bind
    iapply (LeanDev.ITree.Iris.wp_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ₁ := fun (outs : List DataVal) => iprop(⌜outs = [.pair (.lit (.int 1)) (.lit (.int 2))]⌝))) $$ [Hbp2 Hbm2 Hbp3 Hbm3] Hb0
    iintro %o0 %ho0; subst ho0; step_wp_itree; wp_bind; ispecialize Hbp2 $$ %(1 : Int)
    iapply (LeanDev.ITree.Iris.wp_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ₁ := fun (outs : List DataVal) => iprop(⌜outs = [.lit (.int 1)]⌝))) $$ [Hbm2 Hbp3 Hbm3] Hbp2
    iintro %op2 %hop2; subst hop2; step_wp_itree; wp_bind; ispecialize Hbm2 $$ %(1 : Int)
    iapply (LeanDev.ITree.Iris.wp_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ₁ := fun (outs : List DataVal) => iprop(⌜outs = [.lit (.int 1)]⌝))) $$ [Hbp3 Hbm3] Hbm2
    iintro %om2 %hom2; subst hom2; step_wp_itree; wp_bind; ispecialize Hbp3 $$ %(2 : Int)
    iapply (LeanDev.ITree.Iris.wp_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ₁ := fun (outs : List DataVal) => iprop(⌜outs = [.lit (.int 2)]⌝))) $$ [Hbm3] Hbp3
    iintro %op3 %hop3; subst hop3; step_wp_itree; wp_bind; ispecialize Hbm3 $$ %(2 : Int)
    iapply (LeanDev.ITree.Iris.wp_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ₁ := fun (outs : List DataVal) => iprop(⌜outs = [.lit (.int 2)]⌝))) $$ [] Hbm3
    iintro %om3 %hom3; subst hom3; step_wp_itree
  · exact rgnNested_wp_gen _ rfl rfl 10 1 2

private theorem mainCs6d_hbc (fnEnv : FnEnv EmptyE) :
    BorrowChecksSafeNested cs6dProg fnEnv (SafeFunDecl.ofDecl mainCs6dDecl).toSymbolicFunDecl (fSemMainCs6d fnEnv) :=
  borrowChecksSafeNested_of_synthSome cs6dProg fnEnv _ 200 (fSemMainCs6d_some fnEnv)
private theorem cs6dSafeFuns_wf : ∀ fd ∈ cs6dSafeFuns, funDeclDagSigWF fd.toSymbolicFunDecl = true := List.all_eq_true.mp (by decide)
private theorem cs6d_nodup : (cs6dLP.allSigs.map (·.name)).Nodup := by
  change ["result_is_ok", "cb_cs6d", "run_guarded_nested_mut", "main_cs6d", "catch_unwind_mut"].Nodup; decide
private theorem cs6d_fnEnv_eq (nm : String) :
    cs6dLP.fnEnv nm = if "catch_unwind_mut" == nm then some cs6dCuExtern.fSem else cs6dSafeFnEnv nm := by
  dsimp only [cs6dLP, LinkedProgNested.fnEnv, List.find?]
  have hname : cs6dCuExtern.sig.name = "catch_unwind_mut" := rfl
  rw [hname]; cases "catch_unwind_mut" == nm <;> rfl

private theorem cs6d_hbc : ∀ fd ∈ cs6dLP.safeFuns, ∃ f_sem, cs6dLP.fnEnv fd.decl.name = some f_sem ∧
    BorrowChecksSafeNested cs6dLP.toSymbolicProg cs6dLP.fnEnv fd.toSymbolicFunDecl f_sem := by
  have hprog_eq : cs6dLP.toSymbolicProg = cs6dProg := rfl
  have hn_rgn : runGuardedNestedMutSafeDecl.decl.name = "run_guarded_nested_mut" := rfl
  intro fd hfd; rw [hprog_eq]; simp only [cs6dLP, cs6dSafeFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hfd
  rcases hfd with rfl | rfl | rfl | rfl
  · exact ⟨fSemResultIsOk_cs6d, by simp [cs6d_fnEnv_eq, cs6dSafeFnEnv, resultIsOkDecl],
      BorrowChecksSafeNested.congr_fnEnv (fun _ hfn => nomatch hfn) (borrowChecksSafeNested_of_synthSome cs6dProg (fun _ => none) _ 80 fSemResultIsOk_cs6d_some)⟩
  · exact ⟨fSemCbCs6d, by simp [cs6d_fnEnv_eq, cs6dSafeFnEnv, cbCs6dDecl],
      BorrowChecksSafeNested.congr_fnEnv (fun _ hfn => nomatch hfn) (borrowChecksSafeNested_of_synthSome cs6dProg (fun _ => none) _ 80 fSemCbCs6d_some)⟩
  · refine ⟨fSemRgnNested, by simp [cs6d_fnEnv_eq, cs6dSafeFnEnv, hn_rgn], BorrowChecksSafeNested.congr_fnEnv (fun fn hfn => ?_) (rgnNested_hbc _)⟩
    have hcf : runGuardedNestedMutSafeDecl.toSymbolicFunDecl.body.calledFuns = ["catch_unwind_mut", "result_is_ok"] := rfl
    rw [hcf] at hfn; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hfn; rcases hfn with rfl | rfl <;> simp [cs6d_fnEnv_eq, cs6dSafeFnEnv]
  · refine ⟨fSemMainCs6d cs6dMainBaseEnv, by simp [cs6d_fnEnv_eq, cs6dSafeFnEnv, mainCs6dDecl], BorrowChecksSafeNested.congr_fnEnv (fun fn hfn => ?_) (mainCs6d_hbc cs6dMainBaseEnv)⟩
    have hcf : (SafeFunDecl.ofDecl mainCs6dDecl).toSymbolicFunDecl.body.calledFuns = ["run_guarded_nested_mut"] := rfl
    rw [hcf] at hfn; simp only [List.mem_singleton] at hfn; subst hfn; simp [cs6d_fnEnv_eq, cs6dSafeFnEnv, cs6dMainBaseEnv]

private theorem cs6d_ext_sound [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS] : ∀ ef ∈ cs6dLP.externFuns,
    ExternFnBodySoundNested .NotStuck (fun _ => MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)) cs6dLP ef := by
  have hn_cb : cbCs6dDecl.sig.name = "cb_cs6d" := rfl
  have hprog_eq : cs6dLP.toSymbolicProg = cs6dProg := rfl
  intro ef hef; simp only [cs6dLP, List.mem_singleton] at hef; subst hef
  exact catchUnwindExtern_sound_of_mem .NotStuck (fun _ => MagicSpecs.empty) cs6dLP
    fSemCbCs6d "catch_unwind_mut" (List.Pairwise.cons (fun _ h => nomatch h) .nil) (List.mem_singleton.mpr rfl)
    (cbFd := (SafeFunDecl.ofDecl cbCs6dDecl).toSymbolicFunDecl) (by rw [hprog_eq, hn_cb]; decide) rfl
    (by simp [cs6d_fnEnv_eq, cs6dSafeFnEnv, cbCs6dDecl, LLBC.FunDecl.sig])

/-- Closed `.NotStuck` adequacy for `cs6d`: lowers `run_guarded_nested_mut` at nested borrow
    substitution `T = Int, U = (&'2 mut Int, &'3 mut Int)` via `SubstTopFanoutCall`, links with
    panicking callback `cb_cs6d` writing `*env = 42; .panic` on `r`, and proves `main_cs6d` observes
    `ok == false`, `x == 42`, and `a + b == 3` after `ctx` ends (`v = .val [.lit (.int 42)]`). -/
theorem cs6d_run_guarded_nested_mut_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main_cs6d" [])
      (initPLProgRtState cs6dLP.toPLProg) (fun v _ => v = .val [.lit (.int 42)]) := by
  have hext_wf : ∀ ef ∈ cs6dLP.externFuns, ef.WellFormedDag := by
    intro ef hef; simp only [cs6dLP, List.mem_singleton] at hef; subst hef; exact catchUnwindExtern_wfDag fSemCbCs6d "catch_unwind_mut"
  have hfind_sig : cs6dLP.findSig? mainCs6dDecl.sig.name = some mainCs6dDecl.sig := by
    dsimp only [cs6dLP, cs6dSafeFuns, LinkedProgNested.findSig?, LinkedProgNested.allSigs]
    have h1 : (resultIsOkDecl [2, 3]).name = "result_is_ok" := rfl
    have h2 : cbCs6dDecl.name = "cb_cs6d" := rfl
    have h3 : runGuardedNestedMutSafeDecl.decl.name = "run_guarded_nested_mut" := rfl
    have h4 : mainCs6dDecl.name = "main_cs6d" := rfl
    simp [List.find?, LLBC.FunDecl.sig, h1, h2, h3, h4]
  refine pl_adequate_lit_of_linkedProgDag_wp (GF := LLBC.Iris.LLBCS)
    (lp := cs6dLP) cs6d_nodup hext_wf cs6dSafeFuns_wf cs6d_hbc (.int 42) (sig := mainCs6dDecl.sig) hfind_sig rfl rfl
    (f_sem := fSemMainCs6d cs6dMainBaseEnv) (by simp [cs6d_fnEnv_eq, cs6dSafeFnEnv, mainCs6dDecl, LLBC.FunDecl.sig]) (fun [_] _ => ?_) rfl
  imodintro; iexists (fun _ => MagicSpecs.empty); isplitl []
  · ipureintro; exact cs6d_ext_sound
  · iapply (LeanDev.ITree.Iris.wp_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ₁ := fun r => iprop(⌜r = .inl (.lit (.int 42), [])⌝)))
    · iintro %r %hr; ipureintro; subst hr; rfl
    · exact mainCs6d_wp_gen cs6dMainBaseEnv rfl

/-! ## Section 4: Umbrella `cs6_generic_catch_unwind` Adequacy & Runner -/

/-- Umbrella adequacy theorem for Wave W6b Case Study 6 (`cs6_generic_catch_unwind`):
    all four polymorphic `BorrowChecksGen` + `catch_unwind` & generic call-`onUnwind` lowerings
    execute without getting stuck and preserve pre-panic / `onUnwind`-cleanup mutations. -/
theorem cs6_generic_catch_unwind :
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main_cs6a" []) (initPLProgRtState cs6aLP.toPLProg) (fun v _ => v = .val [.lit (.int 42)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main_cs6b" []) (initPLProgRtState cs6bLP.toPLProg) (fun v _ => v = .val [.lit (.int 42)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main_cs6c" []) (initPLProgRtState cs6cLP.toPLProg) (fun v _ => v = .val [.lit (.int 42)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main_cs6d" []) (initPLProgRtState cs6dLP.toPLProg) (fun v _ => v = .val [.lit (.int 42)]) :=
  ⟨cs6a_run_guarded_mut_int_adequate, cs6b_run_guarded2_pair_mut_adequate,
   cs6c_run_guarded_mut_t_int_adequate, cs6d_run_guarded_nested_mut_adequate⟩

/-- Executable summary runner for `PanicUnwindGeneric.lean`. -/
def runPanicUnwindGeneric : IO Unit :=
  IO.println "PanicUnwindGeneric: verified cs6a, cs6b, cs6c, cs6d, and cs6_generic_catch_unwind (.NotStuck PL adequacy)."

end LeanDev.LLBC.PanicUnwind
