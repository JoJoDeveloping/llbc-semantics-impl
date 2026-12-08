import LeanDev.Examples.GenericSafeCallersMutex
import LeanDev.Examples.Lib.MutexGuard
import LeanDev.Examples.Lib.Cell
import LeanDev.Examples.Lib.MemSwap
import LeanDev.UnsafeAutomationProj
import LeanDev.ITree.Iris.Tactics

/-!
# End-to-End Parametric Iris `.NotStuck` Adequacy for `Mutex`, `MutexGuard`, & `swap_via_guards` Callers (`Examples/GenericSafeAdequacyMutex.lean`)

Proves parametric end-to-end `_root_.Iris.ProgramLogic.adequate .NotStuck` return-value
theorems for all 8 callers in `Examples/GenericSafeCallersMutex.lean`:
1. `mainIdMutex_adequate` (`42`)
2. `mainIdMutexGuard_adequate` (`42`)
3. `mainSwapMutex_adequate` (`99`)
4. `mainChooseMutex_adequate` (`77`)
5. `mainFMut2Mutex_adequate` (`20`)
6. `mainSwapViaGuardsInt_adequate` (`10`)
7. `mainSwapViaGuardsCell_adequate` (`10`)
8. `mainSwapViaGuardsMutex_adequate` (`10`)
-/

namespace LeanDev.LLBC.GenericSafeAdequacyMutex

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.IrisWP
open LeanDev.LLBC.UnsafeCellLib
open LeanDev.LLBC.CellLib
open LeanDev.LLBC.MutexGuardLib
open LeanDev.LLBC.MemSwapLib
open LeanDev.LLBC.GenericSafeExterns
open LeanDev.LLBC.GenericSafeCallersMutex
open LeanDev.UnsafeAutomation
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 1: Shared `LinkedProgNested` Construction & Adequacy Helpers -/

section Helpers

noncomputable def mkTwoFunBaseFnEnv
    (externs : List (ExternFunNested SpecE))
    (calleeName : String) (f_sem_callee : LLBCSharp.FnSem SpecE) :
    LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    ((externs.map fun ef => (ef.sig.name, ef.fSem)) ++ [(calleeName, f_sem_callee)])
    (fun _ => none)

noncomputable def mkTwoFunLP
    (externs : List (ExternFunNested SpecE))
    (calleeSafe mainSafe : LLBCSharp.SafeFunDecl)
    (f_sem_callee main_sem : LLBCSharp.FnSem SpecE) :
    LinkedProgNested SpecE :=
  { externFuns := externs
    safeFuns := [calleeSafe, mainSafe]
    safeFnEnv := LLBCSharp.buildFnEnv
      [(calleeSafe.decl.name, f_sem_callee), (mainSafe.decl.name, main_sem)]
      (fun _ => none)
    adtEnv := fun {_ _ _} => dynMgCellAdtEnv
    adtEnv_wf := fun {_ _ _} => dynMgCellAdtEnv_wf }

private theorem dynMgCell_hasMutexGuardAdtEnv {hlc : HasLC}
    [_instBase : LLBC.Iris.LLBCBaseGS hlc MgCellS] :
    let hMC : Nonempty (MutexGuardGpreS MgCellS × CellGpreS MgCellS) :=
      ⟨⟨instMutexGuardGpreS_MgCellS, instCellGpreS_MgCellS⟩⟩
    letI : MutexGuardGpreS MgCellS := (Classical.choice hMC).1
    letI : CellGpreS MgCellS := (Classical.choice hMC).2
    HasMutexGuardAdtEnv (hlc := hlc) (GF := MgCellS)
      (dynMgCellAdtEnv (hlc := hlc) (GF := MgCellS)) := by
  intro hMC
  letI : MutexGuardGpreS MgCellS := (Classical.choice hMC).1
  letI : CellGpreS MgCellS := (Classical.choice hMC).2
  change HasMutexGuardAdtEnv (hlc := hlc) (GF := MgCellS)
    (dynMgCellAdtEnv (hlc := hlc) (GF := MgCellS))
  rw [dynMgCellAdtEnv_eq hMC]
  exact mgCellAdtEnv_hasMutexGuardAdtEnv

private theorem dynMgCell_hasCellAdtEnv {hlc : HasLC}
    [_instBase : LLBC.Iris.LLBCBaseGS hlc MgCellS] :
    let hMC : Nonempty (MutexGuardGpreS MgCellS × CellGpreS MgCellS) :=
      ⟨⟨instMutexGuardGpreS_MgCellS, instCellGpreS_MgCellS⟩⟩
    letI : MutexGuardGpreS MgCellS := (Classical.choice hMC).1
    letI : CellGpreS MgCellS := (Classical.choice hMC).2
    HasCellAdtEnv (dynMgCellAdtEnv (hlc := hlc) (GF := MgCellS)) := by
  intro hMC
  letI : MutexGuardGpreS MgCellS := (Classical.choice hMC).1
  letI : CellGpreS MgCellS := (Classical.choice hMC).2
  change HasCellAdtEnv (dynMgCellAdtEnv (hlc := hlc) (GF := MgCellS))
  rw [dynMgCellAdtEnv_eq hMC]
  exact mgCellAdtEnv_hasCellAdtEnv

private theorem buildFnEnv_find?_eq {Eff : Effect} (xs : List (ExternFunNested Eff))
    (extra : List (String × LLBCSharp.FnSem Eff)) (base : LLBCSharp.FnEnv Eff) (nm : String) :
    LLBCSharp.buildFnEnv ((xs.map fun ef => (ef.sig.name, ef.fSem)) ++ extra) base nm =
      match xs.find? (·.sig.name == nm) with
      | some ef => some ef.fSem
      | none => LLBCSharp.buildFnEnv extra base nm := by
  induction xs with
  | nil => rfl
  | cons ef rest ih =>
    simp only [List.map_cons, List.cons_append, LLBCSharp.buildFnEnv, List.find?_cons] at ih ⊢
    by_cases hnm : ef.sig.name = nm
    · subst hnm; simp
    · have hbeq : (ef.sig.name == nm) = false := beq_false_of_ne hnm
      simp only [hbeq] at ih ⊢
      exact ih

private theorem mkTwoFunLP_fnEnv_eq_base {externs : List (ExternFunNested SpecE)}
    {calleeSafe mainSafe : LLBCSharp.SafeFunDecl} {f_sem_callee main_sem : LLBCSharp.FnSem SpecE}
    {nm : String} (hne_main : nm ≠ mainSafe.decl.name) :
    (mkTwoFunLP externs calleeSafe mainSafe f_sem_callee main_sem).fnEnv nm =
      mkTwoFunBaseFnEnv externs calleeSafe.decl.name f_sem_callee nm := by
  dsimp only [LinkedProgNested.fnEnv, mkTwoFunLP, mkTwoFunBaseFnEnv]
  rw [buildFnEnv_find?_eq externs [(calleeSafe.decl.name, f_sem_callee)] _ nm]
  cases externs.find? (·.sig.name == nm) with
  | some _ => rfl
  | none =>
    simp only [LLBCSharp.buildFnEnv]
    by_cases hc : calleeSafe.decl.name = nm
    · subst hc; simp
    · simp [hc, beq_false_of_ne (Ne.symm hne_main)]

private theorem mkTwoFunLP_fnEnv_main {externs : List (ExternFunNested SpecE)}
    {calleeSafe mainSafe : LLBCSharp.SafeFunDecl} {f_sem_callee main_sem : LLBCSharp.FnSem SpecE}
    (hnot_ext : externs.find? (·.sig.name == mainSafe.decl.name) = none)
    (hne_cal : calleeSafe.decl.name ≠ mainSafe.decl.name) :
    (mkTwoFunLP externs calleeSafe mainSafe f_sem_callee main_sem).fnEnv mainSafe.decl.name =
      some main_sem := by
  dsimp only [LinkedProgNested.fnEnv, mkTwoFunLP]
  rw [hnot_ext]
  simp [LLBCSharp.buildFnEnv, beq_false_of_ne hne_cal]

private theorem mkTwoFunLP_borrowChecks
    (externs : List (ExternFunNested SpecE))
    (calleeSafe mainSafe : LLBCSharp.SafeFunDecl)
    (f_sem_callee main_sem : LLBCSharp.FnSem SpecE)
    (hlook_callee : (mkTwoFunLP externs calleeSafe mainSafe f_sem_callee main_sem).fnEnv
      calleeSafe.decl.name = some f_sem_callee)
    (hlook_main : (mkTwoFunLP externs calleeSafe mainSafe f_sem_callee main_sem).fnEnv
      mainSafe.decl.name = some main_sem)
    (hbc_callee : BorrowChecksSafeNested
      (mkTwoFunLP externs calleeSafe mainSafe f_sem_callee main_sem).toSymbolicProg
      (mkTwoFunLP externs calleeSafe mainSafe f_sem_callee main_sem).fnEnv
      calleeSafe.toSymbolicFunDecl f_sem_callee)
    (hbc_main : BorrowChecksSafeNested
      (mkTwoFunLP externs calleeSafe mainSafe f_sem_callee main_sem).toSymbolicProg
      (mkTwoFunLP externs calleeSafe mainSafe f_sem_callee main_sem).fnEnv
      mainSafe.toSymbolicFunDecl main_sem) :
    ∀ fd ∈ (mkTwoFunLP externs calleeSafe mainSafe f_sem_callee main_sem).safeFuns,
      ∃ f_sem, (mkTwoFunLP externs calleeSafe mainSafe f_sem_callee main_sem).fnEnv fd.decl.name = some f_sem ∧
        BorrowChecksSafeNested
          (mkTwoFunLP externs calleeSafe mainSafe f_sem_callee main_sem).toSymbolicProg
          (mkTwoFunLP externs calleeSafe mainSafe f_sem_callee main_sem).fnEnv
          fd.toSymbolicFunDecl f_sem := by
  intro fd hfd
  simp only [mkTwoFunLP, List.mem_cons, List.not_mem_nil, or_false] at hfd
  rcases hfd with rfl | rfl
  · exact ⟨f_sem_callee, hlook_callee, hbc_callee⟩
  · exact ⟨main_sem, hlook_main, hbc_main⟩

private theorem adequate_of_twoFunLP_wp
    (externs : List (ExternFunNested SpecE))
    (calleeSafe : LLBCSharp.SafeFunDecl) (mainDecl : LLBC.FunDecl)
    (expected : Int)
    (f_sem_callee main_sem : LLBCSharp.FnSem SpecE)
    (hnodup : ((mkTwoFunLP externs calleeSafe (SafeFunDecl.ofDecl mainDecl)
      f_sem_callee main_sem).allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ externs, ef.WellFormed)
    (hsafe_wf : ∀ fd ∈ (mkTwoFunLP externs calleeSafe (SafeFunDecl.ofDecl mainDecl)
      f_sem_callee main_sem).safeFuns, funDeclNestedSigWF fd.toSymbolicFunDecl = Bool.true)
    (hfind_sig : (mkTwoFunLP externs calleeSafe (SafeFunDecl.ofDecl mainDecl)
      f_sem_callee main_sem).findSig? mainDecl.name = some mainDecl.sig)
    (hparams : mainDecl.sig.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy mainDecl.sig.retTy).hasBorrows = Bool.false := by rfl)
    (hout : mainDecl.sig.outlives = [] := by rfl)
    (hlook_callee : (mkTwoFunLP externs calleeSafe (SafeFunDecl.ofDecl mainDecl)
      f_sem_callee main_sem).fnEnv calleeSafe.decl.name = some f_sem_callee)
    (hlook_main : (mkTwoFunLP externs calleeSafe (SafeFunDecl.ofDecl mainDecl)
      f_sem_callee main_sem).fnEnv mainDecl.name = some main_sem)
    (hbc_callee : BorrowChecksSafeNested
      (mkTwoFunLP externs calleeSafe (SafeFunDecl.ofDecl mainDecl) f_sem_callee main_sem).toSymbolicProg
      (mkTwoFunLP externs calleeSafe (SafeFunDecl.ofDecl mainDecl) f_sem_callee main_sem).fnEnv
      calleeSafe.toSymbolicFunDecl f_sem_callee)
    (hbc_main : BorrowChecksSafeNested
      (mkTwoFunLP externs calleeSafe (SafeFunDecl.ofDecl mainDecl) f_sem_callee main_sem).toSymbolicProg
      (mkTwoFunLP externs calleeSafe (SafeFunDecl.ofDecl mainDecl) f_sem_callee main_sem).fnEnv
      (SafeFunDecl.ofDecl mainDecl).toSymbolicFunDecl main_sem)
    (hext_sound :
      let hMC : Nonempty (MutexGuardGpreS MgCellS × CellGpreS MgCellS) :=
        ⟨⟨instMutexGuardGpreS_MgCellS, instCellGpreS_MgCellS⟩⟩
      let instMG : MutexGuardGpreS MgCellS := (Classical.choice hMC).1
      let instC : CellGpreS MgCellS := (Classical.choice hMC).2
      let lp := mkTwoFunLP externs calleeSafe (SafeFunDecl.ofDecl mainDecl) f_sem_callee main_sem
      ∀ [_instBase : LLBC.Iris.LLBCBaseGS .hasLC MgCellS] (ef : ExternFunNested SpecE),
        ef ∈ externs →
        let _ : LLBC.Iris.LLBCGS .hasLC MgCellS := lpNestedGS lp
        @ExternFnBodySoundNested .hasLC .NotStuck MgCellS _ SpecE
          (fun γt => @mgCellMagicSpecs .hasLC MgCellS
            (lpNestedGS lp) (@PL.Iris.PLGS.invGS .hasLC MgCellS _) instMG instC γt)
          lp ef)
    (hwp :
      let hMC : Nonempty (MutexGuardGpreS MgCellS × CellGpreS MgCellS) :=
        ⟨⟨instMutexGuardGpreS_MgCellS, instCellGpreS_MgCellS⟩⟩
      let instMG : MutexGuardGpreS MgCellS := (Classical.choice hMC).1
      let instC : CellGpreS MgCellS := (Classical.choice hMC).2
      let lp := mkTwoFunLP externs calleeSafe (SafeFunDecl.ofDecl mainDecl) f_sem_callee main_sem
      ∀ [_instBase : LLBC.Iris.LLBCBaseGS .hasLC MgCellS] (γt : LLBC.ThreadId),
        ⊢@{IProp MgCellS}
          wp (@mgCellMagicSpecs .hasLC MgCellS
            (lpNestedGS lp) (@PL.Iris.PLGS.invGS .hasLC MgCellS _) instMG instC γt)
            ⊤ (main_sem []) (fun r => iprop(⌜r.1 = .lit (.int expected)⌝))) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call mainDecl.name [])
      (initPLProgRtState (mkTwoFunLP externs calleeSafe (SafeFunDecl.ofDecl mainDecl)
        f_sem_callee main_sem).toPLProg)
      (fun v _ => v = .val [.lit (.int expected)]) := by
  let hMC : Nonempty (MutexGuardGpreS MgCellS × CellGpreS MgCellS) :=
    ⟨⟨instMutexGuardGpreS_MgCellS, instCellGpreS_MgCellS⟩⟩
  let instMG : MutexGuardGpreS MgCellS := (Classical.choice hMC).1
  let instC : CellGpreS MgCellS := (Classical.choice hMC).2
  let lp := mkTwoFunLP externs calleeSafe (SafeFunDecl.ofDecl mainDecl) f_sem_callee main_sem
  have hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem :=
    mkTwoFunLP_borrowChecks externs calleeSafe (SafeFunDecl.ofDecl mainDecl)
      f_sem_callee main_sem hlook_callee hlook_main hbc_callee hbc_main
  refine pl_adequate_lit_of_linkedProgNested_wp_gen
    (GF := MgCellS) (lp := lp) hnodup hext_wf hbc
    (sig := mainDecl.sig) (.int expected)
    hfind_sig hparams hnb (f_sem := main_sem) hlook_main (fun {inst} γt => ?_) hout
  let MSpecs : LLBC.ThreadId → MagicSpecs MgCellS SpecE := fun γt' =>
    @mgCellMagicSpecs .hasLC MgCellS
      (lpNestedGS lp) (@PL.Iris.PLGS.invGS .hasLC MgCellS _) instMG instC γt'
  imodintro
  iexists MSpecs
  isplitl []
  · ipureintro
    refine ⟨safeFnBodySoundNestedProp_of_stage1b MSpecs hext_wf hsafe_wf hbc, ?_⟩
    exact fun ef hef => hext_sound ef hef
  · exact hwp γt

private theorem dataValHasTy_int (n : Int) :
    LLBCSharp.DataValHasTy (LLBCSharp.toDataVal (toSymbolicTy .int) n)
      (LLBCSharp.eraseTyData (toSymbolicTy .int)) :=
  LLBCSharp.toDataVal_hasTy (toSymbolicTy .int) n

private theorem dataValHasTy_cellInt (cid : Nat) :
    LLBCSharp.DataValHasTy (.adt "Cell" (.nat cid))
      (LLBCSharp.eraseTyData (toSymbolicTy (.adt (cellSpec .int)))) :=
  LLBCSharp.toDataVal_hasTy (toSymbolicTy (.adt (cellSpec .int))) cid

private theorem dataValHasTy_mutexInt (mid : Nat) :
    LLBCSharp.DataValHasTy (.adt "Mutex" (.nat mid))
      (LLBCSharp.eraseTyData (toSymbolicTy (.adt (mutexSpec .int)))) :=
  LLBCSharp.toDataVal_hasTy (toSymbolicTy (.adt (mutexSpec .int))) mid

private def mgIntExterns : List (ExternFunNested SpecE) :=
  mgExternFunsOf .int rfl

private theorem mgIntExterns_wf : ∀ ef ∈ mgIntExterns, ef.WellFormed :=
  mgExternFunsOf_wf .int rfl (by decide)

private theorem adequate_of_mgInt_wp
    (calleeSafe : LLBCSharp.SafeFunDecl) (mainDecl : LLBC.FunDecl)
    (expected : Int)
    (f_sem_callee main_sem : LLBCSharp.FnSem SpecE)
    (hnodup : ((mkTwoFunLP mgIntExterns calleeSafe (SafeFunDecl.ofDecl mainDecl)
      f_sem_callee main_sem).allSigs.map (·.name)).Nodup)
    (hsafe_callee : funDeclNestedSigWF calleeSafe.toSymbolicFunDecl = Bool.true)
    (hsafe_main : funDeclNestedSigWF (SafeFunDecl.ofDecl mainDecl).toSymbolicFunDecl = Bool.true)
    (hfind_sig : (mkTwoFunLP mgIntExterns calleeSafe (SafeFunDecl.ofDecl mainDecl)
      f_sem_callee main_sem).findSig? mainDecl.name = some mainDecl.sig)
    (hparams : mainDecl.sig.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy mainDecl.sig.retTy).hasBorrows = Bool.false := by rfl)
    (hout : mainDecl.sig.outlives = [] := by rfl)
    (hlook_callee : (mkTwoFunLP mgIntExterns calleeSafe (SafeFunDecl.ofDecl mainDecl)
      f_sem_callee main_sem).fnEnv calleeSafe.decl.name = some f_sem_callee)
    (hlook_main : (mkTwoFunLP mgIntExterns calleeSafe (SafeFunDecl.ofDecl mainDecl)
      f_sem_callee main_sem).fnEnv mainDecl.name = some main_sem)
    (hbc_callee : BorrowChecksSafeNested
      (mkTwoFunLP mgIntExterns calleeSafe (SafeFunDecl.ofDecl mainDecl) f_sem_callee main_sem).toSymbolicProg
      (mkTwoFunLP mgIntExterns calleeSafe (SafeFunDecl.ofDecl mainDecl) f_sem_callee main_sem).fnEnv
      calleeSafe.toSymbolicFunDecl f_sem_callee)
    (hbc_main : BorrowChecksSafeNested
      (mkTwoFunLP mgIntExterns calleeSafe (SafeFunDecl.ofDecl mainDecl) f_sem_callee main_sem).toSymbolicProg
      (mkTwoFunLP mgIntExterns calleeSafe (SafeFunDecl.ofDecl mainDecl) f_sem_callee main_sem).fnEnv
      (SafeFunDecl.ofDecl mainDecl).toSymbolicFunDecl main_sem)
    (hwp :
      let hMC : Nonempty (MutexGuardGpreS MgCellS × CellGpreS MgCellS) :=
        ⟨⟨instMutexGuardGpreS_MgCellS, instCellGpreS_MgCellS⟩⟩
      let instMG : MutexGuardGpreS MgCellS := (Classical.choice hMC).1
      let instC : CellGpreS MgCellS := (Classical.choice hMC).2
      let lp := mkTwoFunLP mgIntExterns calleeSafe (SafeFunDecl.ofDecl mainDecl) f_sem_callee main_sem
      ∀ [_instBase : LLBC.Iris.LLBCBaseGS .hasLC MgCellS] (γt : LLBC.ThreadId),
        ⊢@{IProp MgCellS}
          wp (@mgCellMagicSpecs .hasLC MgCellS
            (lpNestedGS lp) (@PL.Iris.PLGS.invGS .hasLC MgCellS _) instMG instC γt)
            ⊤ (main_sem []) (fun r => iprop(⌜r.1 = .lit (.int expected)⌝))) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call mainDecl.name [])
      (initPLProgRtState (mkTwoFunLP mgIntExterns calleeSafe (SafeFunDecl.ofDecl mainDecl)
        f_sem_callee main_sem).toPLProg)
      (fun v _ => v = .val [.lit (.int expected)]) := by
  let hMC : Nonempty (MutexGuardGpreS MgCellS × CellGpreS MgCellS) :=
    ⟨⟨instMutexGuardGpreS_MgCellS, instCellGpreS_MgCellS⟩⟩
  let instMG : MutexGuardGpreS MgCellS := (Classical.choice hMC).1
  let instC : CellGpreS MgCellS := (Classical.choice hMC).2
  refine adequate_of_twoFunLP_wp mgIntExterns calleeSafe mainDecl expected f_sem_callee main_sem
    hnodup mgIntExterns_wf
    (fun fd hfd => by
      simp only [mkTwoFunLP, List.mem_cons, List.not_mem_nil, _root_.or_false] at hfd
      rcases hfd with rfl | rfl <;> assumption)
    hfind_sig hparams hnb hout hlook_callee hlook_main hbc_callee hbc_main
    (fun {inst} ef hef => by
      letI : MutexGuardGpreS MgCellS := instMG
      letI : CellGpreS MgCellS := instC
      letI : LLBC.Iris.LLBCGS .hasLC MgCellS :=
        lpNestedGS (mkTwoFunLP mgIntExterns calleeSafe (SafeFunDecl.ofDecl mainDecl) f_sem_callee main_sem)
      exact mgExternFunsOf_sound .int rfl rfl rfl rfl (fun _ => rfl)
        (fun _ h => h) hnodup dynMgCell_hasMutexGuardAdtEnv mgCellMagicSpecs_hasMutexGuardMagicSpecs ef hef)
    hwp

end Helpers

/-! ### Fast Head-Only `ITree` Normalization Engine (`norm_itree_lhs` / `step_wp_itree`) -/

section ITreeNorm

private def isITreeStopConst (c : Lean.Name) : Bool :=
  c == ``ITree.bind || c == ``ITree.ret || c == ``ITree.later ||
  c == ``ITree.panic || c == ``ITree.ub || c == ``ITree.trigger

private theorem applyProjLinksITree_nil {E : Effect} (table : List ((SlotKey × DataTy) × DataVal))
    (ρ : SemEnv E) :
    LLBCSharp.applyProjLinksITree table [] ρ = some ρ := rfl

private theorem getVar_applyChildOutsITree {E : Effect} (prodId : AbsId)
    (edgeSlices : AbsId → List DataVal) (edgeChildTys : AbsId → AbsId → List DataTy)
    (absList : List RegionAbs) (ρ : SemEnv E) (k : VarKey) :
    (LLBCSharp.applyChildOutsITree prodId edgeSlices edgeChildTys absList ρ).getVar k =
      ρ.getVar k := by
  induction absList generalizing ρ with
  | nil => rfl
  | cons C rest ih =>
    dsimp only [LLBCSharp.applyChildOutsITree]
    split
    · cases h : ρ.getBack C.absId <;> simp [ih, LLBCSharp.SemEnv.getVar_setBack]
    · exact ih ρ

private partial def normModelVal (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let e ← Lean.Meta.whnf e
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``ModelVal.prod && args.size == 2 then
    let a ← normModelVal args[0]!
    let b ← normModelVal args[1]!
    return Lean.mkAppN fn ((args.set! 0 a).set! 1 b)
  return e

private partial def normDataVal (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let e ← Lean.Meta.whnf e
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``DataVal.lit && args.size == 1 then
    let l ← Lean.Meta.whnf args[0]!
    return Lean.mkAppN fn (args.set! 0 l)
  if fn.isConstOf ``DataVal.pair && args.size == 2 then
    let a ← normDataVal args[0]!
    let b ← normDataVal args[1]!
    return Lean.mkAppN fn ((args.set! 0 a).set! 1 b)
  if fn.isConstOf ``DataVal.adt && args.size == 2 then
    let nm ← Lean.Meta.whnf args[0]!
    let mv ← normModelVal args[1]!
    return Lean.mkAppN fn ((args.set! 0 nm).set! 1 mv)
  return e

private partial def normDataValList (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let e ← Lean.Meta.whnf e
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``List.cons && args.size == 3 then
    let hd ← normDataVal args[1]!
    let tl ← normDataValList args[2]!
    return Lean.mkAppN fn ((args.set! 1 hd).set! 2 tl)
  return e

private partial def isPureMetaTy (ty : Lean.Expr) : Bool :=
  let fn := ty.getAppFn
  let args := ty.getAppArgs
  if fn.isConstOf ``Bool || fn.isConstOf ``Nat ||
     fn.isConstOf ``LLBCSharp.RegionAbs || fn.isConstOf ``LLBCSharp.ProjReleaseLink ||
     fn.isConstOf ``LLBCSharp.DataTy || fn.isConstOf ``LLBC.Ty ||
     fn.isConstOf ``LLBCSharp.SlotKey || fn.isConstOf ``LLBC.RegionVar ||
     fn.isConstOf ``LLBCSharp.AbsId || fn.isConstOf ``LLBCSharp.SymId then
    true
  else if (fn.isConstOf ``List || fn.isConstOf ``Option) && args.size == 1 then
    isPureMetaTy args[0]!
  else if fn.isConstOf ``Prod && args.size == 2 then
    isPureMetaTy args[0]! && isPureMetaTy args[1]!
  else if ty.isForall then
    let body := ty.bindingBody!
    if body.isForall then
      isPureMetaTy body.bindingBody!
    else false
  else
    false

private partial def reducePureClosedMeta (e : Lean.Expr) : Lean.MetaM Lean.Expr :=
  Lean.Meta.transform e fun sub => do
    if sub.hasFVar || sub.hasLooseBVars then
      return .continue
    if sub.isLit || sub.isSort || sub.isForall then
      return .done sub
    let fn := sub.getAppFn
    if fn.isConstOf ``Nat.zero || fn.isConstOf ``Nat.succ ||
       fn.isConstOf ``Bool.true || fn.isConstOf ``Bool.false ||
       fn.isConstOf ``List.nil || fn.isConstOf ``Option.none ||
       fn.isConstOf ``OfNat.ofNat then
      return .done sub
    let ty ← Lean.Meta.inferType sub
    if ty.isSort then
      return .done sub
    if (← Lean.Meta.isProof sub) then
      return .done sub
    if isPureMetaTy ty then
      let sub' ← Lean.Meta.reduce (skipTypes := true) (skipProofs := true) sub
      return .done sub'
    return .continue

private def isFSemHead (f : Lean.Expr) : Bool :=
  f.isConstOf ``ExternFunNested.fSem || f.isConstOf ``ExternFun.fSem ||
  match f with
  | .proj s _ _ => s == ``ExternFunNested || s == ``ExternFun
  | _ => false

mutual
  private partial def normDataValFast (fuel : Nat) (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
    if fuel == 0 then return e
    let r ← whnfNoITree fuel e
    let e := r.expr
    let fn := e.getAppFn
    let args := e.getAppArgs
    if fn.isConstOf ``DataVal.lit && args.size == 1 then
      let l ← Lean.Meta.whnf args[0]!
      return Lean.mkAppN fn (args.set! 0 l)
    if fn.isConstOf ``DataVal.pair && args.size == 2 then
      let a ← normDataValFast (fuel - 1) args[0]!
      let b ← normDataValFast (fuel - 1) args[1]!
      return Lean.mkAppN fn ((args.set! 0 a).set! 1 b)
    if fn.isConstOf ``DataVal.adt && args.size == 2 then
      let nm ← Lean.Meta.whnf args[0]!
      let mv ← normModelVal args[1]!
      return Lean.mkAppN fn ((args.set! 0 nm).set! 1 mv)
    return e

  private partial def normDataEnv (fuel : Nat) (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
    if fuel == 0 then return e
    let e := (← whnfNoITree fuel e).expr
    let fn := e.getAppFn
    let args := e.getAppArgs
    if fn.isConstOf ``List.cons && args.size == 3 then
      let hd := (← whnfNoITree fuel args[1]!).expr
      let hdFn := hd.getAppFn
      let hdArgs := hd.getAppArgs
      let hd' ←
        if hdFn.isConstOf ``Prod.mk && hdArgs.size == 4 then
          let k' := (← whnfNoITree fuel hdArgs[2]!).expr
          let v' ← normDataValFast fuel hdArgs[3]!
          pure (Lean.mkAppN hdFn ((hdArgs.set! 2 k').set! 3 v'))
        else pure hd
      let tl' ← normDataEnv (fuel - 1) args[2]!
      return Lean.mkAppN fn ((args.set! 1 hd').set! 2 tl')
    return e

  private partial def normBackEnv (fuel : Nat) (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
    if fuel == 0 then return e
    let e := (← whnfNoITree fuel e).expr
    let fn := e.getAppFn
    let args := e.getAppArgs
    if fn.isConstOf ``List.cons && args.size == 3 then
      let hd := (← whnfNoITree fuel args[1]!).expr
      let hdFn := hd.getAppFn
      let hdArgs := hd.getAppArgs
      let hd' ←
        if hdFn.isConstOf ``Prod.mk && hdArgs.size == 4 then
          let k' := (← whnfNoITree fuel hdArgs[2]!).expr
          pure (Lean.mkAppN hdFn (hdArgs.set! 2 k'))
        else pure hd
      let tl' ← normBackEnv (fuel - 1) args[2]!
      return Lean.mkAppN fn ((args.set! 1 hd').set! 2 tl')
    return e

  private partial def normSemEnv (fuel : Nat) (ρ : Lean.Expr) : Lean.MetaM Lean.Expr := do
    let varsExpr ← Lean.Meta.mkAppM ``LLBCSharp.SemEnv.vars #[ρ]
    let backsExpr ← Lean.Meta.mkAppM ``LLBCSharp.SemEnv.backs #[ρ]
    let vars' ← normDataEnv fuel varsExpr
    let backs' ← normBackEnv fuel backsExpr
    Lean.Meta.mkAppM ``LLBCSharp.SemEnv.mk #[vars', backs']

  private partial def whnfNoITree (fuel : Nat) (e : Lean.Expr) : Lean.MetaM Lean.Meta.Simp.Result := do
    match fuel with
    | 0 => throwError "whnfNoITree fuel out at: {e.getAppFn}"
    | fuel + 1 =>
      if isFSemHead e.getAppFn then
        return { expr := e }
      let e ← Lean.Meta.whnfCore e
      let fn := e.getAppFn
      if isFSemHead fn then
        return { expr := e }
      if let .const n _ := fn then
        if isITreeStopConst n then
          return { expr := e }
        if n == ``LLBCSharp.applyProjLinksITree && e.getAppNumArgs == 4 then
          let args := e.getAppArgs
          if args[2]!.consumeMData.isAppOfArity ``List.nil 1 then
            let res ← Lean.Meta.mkAppM ``Option.some #[args[3]!]
            let prf ← Lean.Meta.mkAppM ``applyProjLinksITree_nil #[args[1]!, args[3]!]
            return { expr := res, proof? := some prf }
      if let some m ← Lean.Meta.matchMatcherApp? e then
        if m.discrs.size == 1 then
          let d := m.discrs[0]!
          let dTy ← Lean.Meta.whnf (← Lean.Meta.inferType d)
          if !dTy.isAppOf ``ITree then
            let rDisc ← whnfNoITree fuel d
            let d' := rDisc.expr
            if d' != d then
              let mut pMatch? : Option Lean.Expr := none
              if let some prf := rDisc.proof? then
                let motiveW ← Lean.Meta.whnf m.motive
                if let .lam _ _ motiveBody _ := motiveW then
                  if !motiveBody.hasLooseBVars then
                    pMatch? ← Lean.Meta.withLocalDeclD `d dTy fun x => do
                      let mX := { m with discrs := #[x] }.toExpr
                      let f ← Lean.Meta.mkLambdaFVars #[x] mX
                      let u ← Lean.Meta.getLevel dTy
                      let v ← Lean.Meta.getLevel motiveBody
                      return some (Lean.mkAppN (Lean.mkConst ``congrArg [u, v])
                        #[dTy, motiveBody, d, d', f, prf])
              let m' := { m with discrs := #[d'] }.toExpr
              if rDisc.proof?.isNone || pMatch?.isSome then
                let rest ← whnfNoITree fuel m'
                let pTot? ← match pMatch?, rest.proof? with
                  | none, p => pure p
                  | some p1, none => pure (some p1)
                  | some p1, some p2 => some <$> Lean.Meta.mkEqTrans p1 p2
                return { expr := rest.expr, proof? := pTot? }
      if let .const n _ := fn then
        if n == ``LLBCSharp.applyProjLinksITree || n == ``LLBCSharp.applyProjLinksNestedITree ||
           n == ``LLBCSharp.applyPendingLoanWrapsITree || n == ``LLBCSharp.applyChildOutsITree ||
           n == ``LLBCSharp.applyReorgEndAbsITree || n == ``LLBCSharp.applyReorgEndAbsNestedITree ||
           n == ``LLBCSharp.applyReorgEndMutITree || n == ``LLBCSharp.applyAssignITree ||
           n == ``LLBCSharp.applyCallSymbolicITree || n == ``LLBCSharp.evalHoleITree ||
           n == ``LLBCSharp.holeUpdateITree || n == ``LLBCSharp.holeToITreeState ||
           n == ``LLBCSharp.translatePlaceUpdateITree || n == ``LLBCSharp.SemEnv.getVar ||
           n == ``LLBCSharp.SemEnv.getBack || n == ``LLBCSharp.bindEndAbsPairs ||
           n == ``LLBCSharp.bindValSymsValITree || n == ``LLBCSharp.EvalArgsListITree then
          let args := e.getAppArgs
          for i in [:args.size] do
            let a := args[i]!
            let aTy ← Lean.Meta.whnf (← Lean.Meta.inferType a)
            let afn := a.getAppFn
            if aTy.isAppOf ``LLBCSharp.SemEnv && !a.isFVar &&
               !afn.isConstOf ``LLBCSharp.SemEnv.mk then
              let a' ← normSemEnv fuel a
              if a' != a then
                return ← whnfNoITree fuel (Lean.mkAppN fn (args.set! i a'))
            if isPureMetaTy aTy && !a.hasFVar &&
               !afn.isConstOf ``LLBCSharp.RegionAbs.mk && !afn.isConstOf ``List.nil &&
               !afn.isConstOf ``List.cons then
              let a' ← Lean.Meta.reduce (skipTypes := true) (skipProofs := true) a
              if a' != a then
                return ← whnfNoITree fuel (Lean.mkAppN fn (args.set! i a'))
            if afn.isConstOf ``ite || afn.isConstOf ``dite ||
               (← Lean.Meta.matchMatcherApp? a).isSome then
              let ra ← whnfNoITree fuel a
              if ra.expr != a && ra.proof?.isNone then
                return ← whnfNoITree fuel (Lean.mkAppN fn (args.set! i ra.expr))
      if let some e' ← Lean.Meta.unfoldDefinition? e then
        return ← whnfNoITree fuel e'
      return { expr := e }
end

private partial def normITreeProofFuel (fuel : Nat) (e : Lean.Expr) : Lean.MetaM Lean.Meta.Simp.Result := do
  if fuel == 0 then
    throwError "normITreeProof fuel out at: {e.getAppFn}"
  let fuel' := fuel - 1
  let r₁ ← whnfNoITree 500 e
  let e₁ := r₁.expr
  let p₁? := r₁.proof?
  let fn := e₁.getAppFn
  let args := e₁.getAppArgs
  let wrap := fun (r : Lean.Meta.Simp.Result) => do
    match p₁?, r.proof? with
    | none, _ => return r
    | some p1, none => return { expr := r.expr, proof? := some p1 }
    | some p1, some p2 => return { expr := r.expr, proof? := some (← Lean.Meta.mkEqTrans p1 p2) }
  if fn.isConstOf ``ITree.later && args.size == 3 then
    let res ← normITreeProofFuel fuel' args[2]!
    match res.proof? with
    | none => return ← wrap { expr := Lean.mkAppN fn (args.set! 2 res.expr) }
    | some p =>
      let f := Lean.mkAppN fn (args.extract 0 2)
      return ← wrap { expr := Lean.mkApp f res.expr, proof? := some (← Lean.Meta.mkCongrArg f p) }
  if fn.isConstOf ``ITree.bind && args.size == 5 then
    let t := args[3]!
    let k := args[4]!
    let rt ← normITreeProofFuel fuel' t
    let t' := rt.expr
    let p_step1? ← match rt.proof? with
      | none => pure none
      | some pt =>
        let f := Lean.mkAppN fn (args.extract 0 3)
        let pf ← Lean.Meta.mkCongrArg f pt
        pure (some (← Lean.Meta.mkCongrFun pf k))
    let tfn := t'.getAppFn
    let targs := t'.getAppArgs
    if tfn.isConstOf ``ITree.ret && targs.size == 3 then
      let r := targs[2]!
      let p_br ← Lean.Meta.mkAppM ``ITree.bind_ret #[r, k]
      let k' ← Lean.Meta.whnfCore (k.beta #[r])
      let rk ← normITreeProofFuel fuel' k'
      let p1 ← match p_step1? with
        | none => pure p_br
        | some p1 => Lean.Meta.mkEqTrans p1 p_br
      let p_tot ← match rk.proof? with
        | none => pure p1
        | some p2 => Lean.Meta.mkEqTrans p1 p2
      return ← wrap { expr := rk.expr, proof? := some p_tot }
    if tfn.isConstOf ``ITree.bind && targs.size == 5 then
      let p_assoc ← Lean.Meta.mkAppM ``ITree.bind_assoc #[targs[3]!, targs[4]!, k]
      let fnTy ← Lean.Meta.whnf (← Lean.Meta.inferType targs[4]!)
      let rTy := fnTy.bindingDomain!
      let next ← Lean.Meta.withLocalDeclD `r rTy fun x => do
        let b ← Lean.Meta.mkAppM ``ITree.bind #[← Lean.Meta.whnfCore (targs[4]!.beta #[x]), k]
        Lean.Meta.mkLambdaFVars #[x] b
      let nextBind ← Lean.Meta.mkAppM ``ITree.bind #[targs[3]!, next]
      let rn ← normITreeProofFuel fuel' nextBind
      let p1 ← match p_step1? with
        | none => pure p_assoc
        | some p1 => Lean.Meta.mkEqTrans p1 p_assoc
      let p_tot ← match rn.proof? with
        | none => pure p1
        | some p2 => Lean.Meta.mkEqTrans p1 p2
      return ← wrap { expr := rn.expr, proof? := some p_tot }
    if tfn.isConstOf ``ITree.later && targs.size == 3 then
      let p_lat ← Lean.Meta.mkAppM ``ITree.bind_later #[targs[2]!, k]
      let nextBind ← Lean.Meta.mkAppM ``ITree.bind #[targs[2]!, k]
      let rn ← normITreeProofFuel fuel' nextBind
      let inner := Lean.mkAppN tfn ((targs.extract 0 2).push rn.expr)
      let p_lat' ← match rn.proof? with
        | none => pure p_lat
        | some pn =>
          let lf := Lean.mkAppN tfn (targs.extract 0 2)
          Lean.Meta.mkEqTrans p_lat (← Lean.Meta.mkCongrArg lf pn)
      let p_tot ← match p_step1? with
        | none => pure p_lat'
        | some p1 => Lean.Meta.mkEqTrans p1 p_lat'
      return ← wrap { expr := inner, proof? := some p_tot }
    return ← wrap { expr := Lean.mkAppN fn ((args.set! 3 t').set! 4 k), proof? := p_step1? }
  if fn.isFVar || isFSemHead fn then
    let mut changed := false
    let mut newArgs := args
    for i in [:args.size] do
      let a := args[i]!
      if (← Lean.Meta.inferType a).isAppOf ``List then
        let a' ← normDataValList a
        if a' != a then
          newArgs := newArgs.set! i a'
          changed := true
    if changed then
      let e' := Lean.mkAppN fn newArgs
      return ← wrap { expr := e', proof? := some (← Lean.Meta.mkEqRefl e') }
    return ← wrap { expr := e₁ }
  return ← wrap { expr := e₁ }

elab "norm_itree_lhs" : conv => do
  let lhs ← Lean.Elab.Tactic.Conv.getLhs
  let lhs0 ← reducePureClosedMeta lhs
  let res ← normITreeProofFuel 150 lhs0
  let expr' ← reducePureClosedMeta res.expr
  Lean.Elab.Tactic.Conv.applySimpResult { expr := expr', proof? := res.proof? }

end ITreeNorm

local macro "mg_wp_bind" : tactic =>
  `(tactic| rw [LeanDev.ITree.Iris.wpWith_bind_eq])

local macro "mg_wp_step_later" : tactic =>
  `(tactic| (rw [LeanDev.ITree.Iris.wpWith_later]; imodintro; inext))

local macro "step_wp_itree" : tactic =>
  `(tactic|
    ((first
       | (conv => arg 2; arg 4; norm_itree_lhs)
       | (conv => arg 1; arg 4; norm_itree_lhs)
       | (conv => arg 2; arg 3; norm_itree_lhs)
       | (conv => arg 1; arg 3; norm_itree_lhs));
     try wp_val))

section ExternFSemWP

private theorem mutex3New_int_fSem_eq (n : Int) (name : String) :
    (mutex3NewExternOf .int name).toNested.fSem [.lit (.int n)] =
      ITree.bind (SpecE.call "mutex3" "new" [.lit (.int n)]
        (.data (.adt "Mutex" .nat)) (some (1, .bot .int)))
        (fun mid => ITree.ret (.adt "Mutex" (.nat mid), [])) := rfl

private theorem wp_mutex3New_int_fSem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (n : Int) (name : String)
    (Q : LLBC.DataVal × List (LLBCSharp.BackClosure SpecE) → IProp GF) :
    ⊢@{IProp GF}
      (∀ mid : Nat,
        mutex3Model mid (1 : _root_.Iris.Qp).half (.lit (.int n), 0) -∗
        mutex3LockFlag mid (1 : _root_.Iris.Qp).half false -∗
        Q (.adt "Mutex" (.nat mid), [])) -∗
      wpWith MSpec M Φ_panic
        ((mutex3NewExternOf .int name).toNested.fSem [.lit (.int n)]) Q := by
  iintro HQ
  rw [mutex3New_int_fSem_eq, wpWith_bind_eq]
  have h1 := wp_mutex3_new_trigger (hlc := hlc) (GF := GF) hm (M := M) (Φ_panic := Φ_panic) .int n
  dsimp only [toSymbolicTy, toDataVal] at h1
  ihave H1 := h1 $$ %(dataValHasTy_int n)
  iapply (wpWith_wand (MSpecs := MSpec) (M := M)) $$ [HQ] H1
  iintro %mid ⟨Hmod, Hlf⟩
  rw [wpWith_ret]; imodintro
  iapply HQ $$ Hmod Hlf

private theorem mutex3IntoInner_int_fSem_eq (mid : Nat) (name : String) :
    (mutex3IntoInnerExternOf .int name).toNested.fSem [.adt "Mutex" (.nat mid)] =
      ITree.bind (ITree.bind (SpecE.call "mutex3" "into_inner" [.adt "Mutex" (.nat mid)]
        (.data .int) (some (1, .bot .int))) (fun z => .ret (dataToEraseTy .int z)))
        (fun res => ITree.ret (.lit (.int res), [])) := rfl

private theorem wp_mutex3IntoInner_int_fSem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (mid : Nat) (n : Int) (name : String)
    (Q : LLBC.DataVal × List (LLBCSharp.BackClosure SpecE) → IProp GF) :
    ⊢@{IProp GF}
      mutex3Model mid (1 : _root_.Iris.Qp).half (.lit (.int n), 0) -∗
      mutex3LockFlag mid (1 : _root_.Iris.Qp).half false -∗
      Q (.lit (.int n), []) -∗
      wpWith MSpec M Φ_panic
        ((mutex3IntoInnerExternOf .int name).toNested.fSem [.adt "Mutex" (.nat mid)]) Q := by
  iintro Hmod Hlf HQ
  rw [mutex3IntoInner_int_fSem_eq, wpWith_bind_eq, wpWith_bind_eq]
  have h1 := wp_mutex3_into_inner_unlocked_trigger (hlc := hlc) (GF := GF) hm
    (M := M) (Φ_panic := Φ_panic) .int mid (.lit (.int n))
  dsimp only [toSymbolicTy, eraseTyData] at h1
  ihave H1 := h1 $$ %(dataValHasTy_int n) Hmod Hlf
  iapply (wpWith_wand (MSpecs := MSpec) (M := M)) $$ [HQ] H1
  iintro %z %hz
  have hdv : dataToEraseTy .int z = n := by
    have hz' : toDataValD (eraseTyData (toSymbolicTy .int)) z = .lit (.int n) := hz
    simp only [toSymbolicTy, eraseTyData, toDataValD] at hz'
    injection hz' with hl; injection hl
  rw [hdv, wpWith_ret]; imodintro
  rw [wpWith_ret]; imodintro
  iexact HQ

private theorem mutex3Lock_int_fSem_eq (mid : Nat) (name : String) :
    (mutex3LockExternOf .int rfl name).toNested.fSem [.adt "Mutex" (.nat mid)] =
      ITree.bind (mutex3LockCore .int mid)
        (fun p => ITree.ret (.adt "MutexGuard" (.prod (.nat p.1) (.nat p.2)), [])) := rfl

private theorem wp_mutex3Lock_int_fSem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (mid : Nat) (n : Int) (name : String)
    (Q : LLBC.DataVal × List (LLBCSharp.BackClosure SpecE) → IProp GF) :
    ⊢@{IProp GF}
      mutex3Model mid (1 : _root_.Iris.Qp).half (.lit (.int n), 0) -∗
      mutex3LockFlag mid (1 : _root_.Iris.Qp).half false -∗
      (∀ mgid : Nat,
        mutexGuardModel mgid (1 : _root_.Iris.Qp).half (.lit (.int n)) -∗
        mutexGuardCinvTok .int mid mgid -∗
        mutex3LockFlag mid (1 : _root_.Iris.Qp).half true -∗
        Q (.adt "MutexGuard" (.prod (.nat mid) (.nat mgid)), [])) -∗
      wpWith MSpec M Φ_panic
        ((mutex3LockExternOf .int rfl name).toNested.fSem [.adt "Mutex" (.nat mid)]) Q := by
  iintro Hmod Hlf HQ
  rw [mutex3Lock_int_fSem_eq, wpWith_bind_eq]
  have h1 := wp_mutex3_lock_trigger (hlc := hlc) (GF := GF) hm (M := M) (Φ_panic := Φ_panic)
    .int rfl mid n
  dsimp only [toSymbolicTy, toDataVal] at h1
  ihave H1 := h1 $$ %(dataValHasTy_int n) Hmod Hlf
  iapply (wpWith_wand (MSpecs := MSpec) (M := M)) $$ [HQ] H1
  iintro %p ⟨%hp, Hmg, Htok, Hlf'⟩
  rcases p with ⟨mid', mgid⟩
  dsimp only at hp; subst hp
  rw [wpWith_ret]; imodintro
  iapply HQ $$ Hmg Htok Hlf'

private theorem guardDrop_int_fSem_eq (mid mgid : Nat) (name : String) :
    (guardDropExternOf .int rfl name).toNested.fSem
      [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))] =
      ITree.bind (guardDropCore .int (mid, mgid))
        (fun _ => ITree.ret (.lit .unit, [])) := rfl

private theorem wp_guardDrop_int_fSem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (mid mgid : Nat) (n : Int) (name : String)
    (Q : LLBC.DataVal × List (LLBCSharp.BackClosure SpecE) → IProp GF) :
    ⊢@{IProp GF}
      mutexGuardModel mgid (1 : _root_.Iris.Qp).half (.lit (.int n)) -∗
      mutexGuardCinvTok .int mid mgid -∗
      mutex3LockFlag mid (1 : _root_.Iris.Qp).half true -∗
      (mutex3Model mid (1 : _root_.Iris.Qp).half (.lit (.int n), 0) -∗
        mutex3LockFlag mid (1 : _root_.Iris.Qp).half false -∗
        Q (.lit .unit, [])) -∗
      wpWith MSpec M Φ_panic
        ((guardDropExternOf .int rfl name).toNested.fSem
          [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))]) Q := by
  iintro Hmg Htok Hlf HQ
  rw [guardDrop_int_fSem_eq, wpWith_bind_eq]
  have h1 := wp_guard_drop_trigger (hlc := hlc) (GF := GF) hm (M := M) (Φ_panic := Φ_panic)
    .int mid mgid n
  dsimp only [toSymbolicTy, toDataVal] at h1
  ihave H1 := h1 $$ %(dataValHasTy_int n) Hmg Htok Hlf
  iapply (wpWith_wand (MSpecs := MSpec) (M := M)) $$ [HQ] H1
  iintro %_ ⟨Hmod', Hlf'⟩
  rw [wpWith_ret]; imodintro
  iapply HQ $$ Hmod' Hlf'

private theorem wrapReturnDataNested_guardDerefMut_int_eq
    (x : LLBCSharp.eraseTy (toSymbolicTy .int))
    (b₁ : EraseBackClosure SpecE [eraseTyData (toSymbolicTy .int)] [.adt "MutexGuard" (.prod .nat .nat)])
    (bp bm : EraseBackClosure SpecE [] []) :
    LLBCSharp.wrapReturnDataNested (guardDerefMutSigOf .int "guard_deref_mut").toSymbolicStub
      (cast (eraseReturnNested_guardDerefMut .int rfl rfl (fun _ => rfl) "guard_deref_mut").symm
        (x, (b₁, (bp, bm)))) =
      (LLBCSharp.toDataVal (toSymbolicTy .int) x,
        [LLBCSharp.wrapBackClosure [eraseTyData (toSymbolicTy .int)] [.adt "MutexGuard" (.prod .nat .nat)] b₁,
         LLBCSharp.wrapBackClosure [] [] bp,
         LLBCSharp.wrapBackClosure [] [] bm]) := rfl

private theorem wp_guardDerefMut_int_fSem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (mid mgid : Nat) (n : Int)
    (Q : LLBC.DataVal × List (LLBCSharp.BackClosure SpecE) → IProp GF) :
    ⊢@{IProp GF}
      mutexGuardModel mgid (1 : _root_.Iris.Qp).half (.lit (.int n)) -∗
      (∀ (x_cur : Int) (b_main b_pipe b_zero : LLBCSharp.BackClosure SpecE),
        ⌜x_cur = n⌝ -∗
        (∀ (x_new : Int) P,
          (mutexGuardModel mgid (1 : _root_.Iris.Qp).half (.lit (.int x_new)) -∗
            P [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))]) -∗
          wpWith MSpec M Φ_panic (b_main [.lit (.int x_new)]) P) -∗
        (∀ P, P [] -∗ wpWith MSpec M Φ_panic (b_pipe []) P) -∗
        (∀ P, P [] -∗ wpWith MSpec M Φ_panic (b_zero []) P) -∗
        Q (.lit (.int x_cur), [b_main, b_pipe, b_zero])) -∗
      wpWith MSpec M Φ_panic
        ((guardDerefMutExternOf .int rfl "guard_deref_mut" rfl (fun _ => rfl)).fSem
          [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))]) Q := by
  iintro Hmg HQ
  have hsem_unfold :
      (guardDerefMutExternOf .int rfl "guard_deref_mut" rfl (fun _ => rfl)).fSem
          [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))] =
        ITree.bind (guardDerefMutFnOf .int rfl "guard_deref_mut" rfl (fun _ => rfl) (mid, mgid)) fun res =>
          .ret (LLBCSharp.wrapReturnDataNested (guardDerefMutSigOf .int "guard_deref_mut").toSymbolicStub res) := rfl
  rw [hsem_unfold]
  dsimp only [guardDerefMutFnOf]
  have hcore_eq :
      ITree.bind
          (cast (congrArg (ITree (BaseE ⊕ₑ SpecE))
              (eraseReturnNested_guardDerefMut .int rfl rfl (fun _ => rfl) "guard_deref_mut").symm)
            (guardDerefMutCore .int (mid, mgid)))
          (fun res =>
            .ret (LLBCSharp.wrapReturnDataNested (guardDerefMutSigOf .int "guard_deref_mut").toSymbolicStub res)) =
        ITree.bind (guardDerefMutCore .int (mid, mgid)) (fun res =>
          .ret (LLBCSharp.wrapReturnDataNested (guardDerefMutSigOf .int "guard_deref_mut").toSymbolicStub
            (cast (eraseReturnNested_guardDerefMut .int rfl rfl (fun _ => rfl) "guard_deref_mut").symm res))) := by
    have hgen : ∀ (A B : Type) (h : A = B) (t : ITree (BaseE ⊕ₑ SpecE) B)
        (f : A → ITree (BaseE ⊕ₑ SpecE) (FnRetData SpecE)),
        ITree.bind (cast (congrArg (ITree (BaseE ⊕ₑ SpecE)) h.symm) t) f =
          ITree.bind t (fun r => f (cast h.symm r)) := by
      intro A B h t f; subst h; rfl
    exact hgen _ _ (eraseReturnNested_guardDerefMut .int rfl rfl (fun _ => rfl) "guard_deref_mut") _ _
  rw [hcore_eq]
  dsimp only [guardDerefMutCore]
  rw [ITree.bind_assoc, wpWith_bind_eq]
  have hme := wp_guard_mut_enter_trigger (hlc := hlc) (GF := GF) hm (M := M) (Φ_panic := Φ_panic)
    .int mid mgid (.lit (.int n))
  ihave Hme := hme $$ Hmg
  iapply (wpWith_wand (MSpecs := MSpec) (M := M)) $$ [HQ]
  rotate_left 1
  · iexact Hme
  · iintro %z_cur %hz
    have hz_eq : dataToEraseTy (toSymbolicTy .int) z_cur = n := by
      have hz' : toDataValD (eraseTyData (toSymbolicTy .int)) z_cur = .lit (.int n) := hz
      simp only [toSymbolicTy, eraseTyData, toDataValD] at hz'
      injection hz' with hl; injection hl
    rw [ITree.bind_ret, wpWith_ret]; imodintro
    erw [wrapReturnDataNested_guardDerefMut_int_eq (dataToEraseTy (toSymbolicTy .int) z_cur)
      (fun x_new =>
        ITree.bind (SpecE.call "mutexguard" "mut_exit"
          [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid)), toDataValD (eraseTyData (toSymbolicTy .int)) x_new]
          (.data .unit) none) fun _ => .ret (mid, mgid))
      (fun _ => .ret ()) (fun _ => .ret ())]
    rw [hz_eq]
    dsimp only [toSymbolicTy, toDataVal]
    iapply HQ $$ %n
    · ipureintro; rfl
    · iintro %x_new %P HP
      simp only [wrapBackClosure, eraseTyData, fromDataTupleD, toDataValD, fromDataValD,
        ofDataValD, Option.getD, Functor.map, toDataTupleD, List.headD]
      rw [ITree.bind_assoc, wpWith_bind_eq]
      have hmx := wp_guard_mut_exit_trigger (hlc := hlc) (GF := GF) hm (M := M) (Φ_panic := Φ_panic)
        mid mgid (.lit (.int x_new))
      ihave Hmx := hmx
      iapply (wpWith_wand (MSpecs := MSpec) (M := M)) $$ [HP] Hmx
      iintro %_ Hmg'
      itree_steps
      dsimp only [toModelVal]
      iapply HP $$ Hmg'
    · iintro %P HP
      dsimp only [wrapBackClosure, ofDataTupleD, Functor.map, toDataTupleD]
      itree_steps
      iexact HP
    · iintro %P HP
      dsimp only [wrapBackClosure, ofDataTupleD, Functor.map, toDataTupleD]
      itree_steps
      iexact HP

private abbrev cellIntNormAdt : LLBC.AdtSpec :=
  .mk "Cell" (.cons .int .nil) 0 .nat { isFreeze := false, isSend := true, isSync := false }

private abbrev cellIntNormTy : LLBC.Ty := .adt cellIntNormAdt

private abbrev mutexIntNormAdt : LLBC.AdtSpec :=
  .mk "Mutex" (.cons .int .nil) 1 .nat { isFreeze := false, isSend := true, isSync := true }

private abbrev mutexIntNormTy : LLBC.Ty := .adt mutexIntNormAdt

private theorem mutex3New_cellInt_fSem_eq (cid : Nat) (name : String) :
    (mutex3NewExternOf cellIntNormTy name).toNested.fSem [.adt "Cell" (.nat cid)] =
      ITree.bind (SpecE.call "mutex3" "new" [.adt "Cell" (.nat cid)]
        (.data (.adt "Mutex" .nat)) (some (1, .bot cellIntNormTy)))
        (fun mid => ITree.ret (.adt "Mutex" (.nat mid), [])) := rfl

private theorem wp_mutex3New_cellInt_fSem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (cid : Nat) (name : String)
    (Q : LLBC.DataVal × List (LLBCSharp.BackClosure SpecE) → IProp GF) :
    ⊢@{IProp GF}
      (∀ mid : Nat,
        mutex3Model mid (1 : _root_.Iris.Qp).half (.adt "Cell" (.nat cid), 0) -∗
        mutex3LockFlag mid (1 : _root_.Iris.Qp).half false -∗
        Q (.adt "Mutex" (.nat mid), [])) -∗
      wpWith MSpec M Φ_panic
        ((mutex3NewExternOf cellIntNormTy name).toNested.fSem [.adt "Cell" (.nat cid)]) Q := by
  iintro HQ
  rw [mutex3New_cellInt_fSem_eq, wpWith_bind_eq]
  have h1 := wp_mutex3_new_trigger (hlc := hlc) (GF := GF) hm (M := M) (Φ_panic := Φ_panic)
    cellIntNormTy cid
  dsimp only [toSymbolicTy, toDataVal, toModelVal] at h1
  rw [show LLBCSharp.DataVal.adt cellIntNormAdt.name (toModelVal cellIntNormAdt.model cid) =
    .adt "Cell" (.nat cid) from rfl] at h1
  ihave H1 := h1 $$ %(dataValHasTy_cellInt cid)
  iapply (wpWith_wand (MSpecs := MSpec) (M := M)) $$ [HQ] H1
  iintro %mid ⟨Hmod, Hlf⟩
  rw [wpWith_ret]; imodintro
  iapply HQ $$ Hmod Hlf

private theorem mutex3IntoInner_cellInt_fSem_eq (mid : Nat) (name : String) :
    (mutex3IntoInnerExternOf cellIntNormTy name).toNested.fSem [.adt "Mutex" (.nat mid)] =
      ITree.bind (ITree.bind (SpecE.call "mutex3" "into_inner" [.adt "Mutex" (.nat mid)]
        (.data (.adt "Cell" .nat)) (some (1, .bot cellIntNormTy)))
        (fun z => .ret (dataToEraseTy (toSymbolicTy cellIntNormTy) z)))
        (fun res => ITree.ret (.adt "Cell" (.nat res), [])) := rfl

private theorem wp_mutex3IntoInner_cellInt_fSem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (mid cid : Nat) (name : String)
    (Q : LLBC.DataVal × List (LLBCSharp.BackClosure SpecE) → IProp GF) :
    ⊢@{IProp GF}
      mutex3Model mid (1 : _root_.Iris.Qp).half (.adt "Cell" (.nat cid), 0) -∗
      mutex3LockFlag mid (1 : _root_.Iris.Qp).half false -∗
      Q (.adt "Cell" (.nat cid), []) -∗
      wpWith MSpec M Φ_panic
        ((mutex3IntoInnerExternOf cellIntNormTy name).toNested.fSem [.adt "Mutex" (.nat mid)]) Q := by
  iintro Hmod Hlf HQ
  rw [mutex3IntoInner_cellInt_fSem_eq, wpWith_bind_eq, wpWith_bind_eq]
  have h1 := wp_mutex3_into_inner_unlocked_trigger (hlc := hlc) (GF := GF) hm
    (M := M) (Φ_panic := Φ_panic) cellIntNormTy mid (.adt "Cell" (.nat cid))
  dsimp only [toSymbolicTy, eraseTyData] at h1
  rw [show LLBCSharp.DataTy.adt cellIntNormAdt.name cellIntNormAdt.model = .adt "Cell" .nat from rfl] at h1
  ihave H1 := h1 $$ %(dataValHasTy_cellInt cid) Hmod Hlf
  iapply (wpWith_wand (MSpecs := MSpec) (M := M)) $$ [HQ] H1
  iintro %z %hz
  have hdv : dataToEraseTy (toSymbolicTy cellIntNormTy) z = cid := by
    have hz' : toDataValD (eraseTyData (toSymbolicTy cellIntNormTy)) z = .adt "Cell" (.nat cid) := hz
    simp only [toSymbolicTy, eraseTyData, toDataValD] at hz'
    injection hz' with _ hm; injection hm
  rw [hdv]
  itree_steps
  iexact HQ

private theorem mutex3New_mutexInt_fSem_eq (innerMid : Nat) (name : String) :
    (mutex3NewExternOf mutexIntNormTy name).toNested.fSem [.adt "Mutex" (.nat innerMid)] =
      ITree.bind (SpecE.call "mutex3" "new" [.adt "Mutex" (.nat innerMid)]
        (.data (.adt "Mutex" .nat)) (some (1, .bot mutexIntNormTy)))
        (fun mid => ITree.ret (.adt "Mutex" (.nat mid), [])) := rfl

private theorem wp_mutex3New_mutexInt_fSem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (innerMid : Nat) (name : String)
    (Q : LLBC.DataVal × List (LLBCSharp.BackClosure SpecE) → IProp GF) :
    ⊢@{IProp GF}
      (∀ mid : Nat,
        mutex3Model mid (1 : _root_.Iris.Qp).half (.adt "Mutex" (.nat innerMid), 0) -∗
        mutex3LockFlag mid (1 : _root_.Iris.Qp).half false -∗
        Q (.adt "Mutex" (.nat mid), [])) -∗
      wpWith MSpec M Φ_panic
        ((mutex3NewExternOf mutexIntNormTy name).toNested.fSem [.adt "Mutex" (.nat innerMid)]) Q := by
  iintro HQ
  rw [mutex3New_mutexInt_fSem_eq, wpWith_bind_eq]
  have h1 := wp_mutex3_new_trigger (hlc := hlc) (GF := GF) hm (M := M) (Φ_panic := Φ_panic)
    mutexIntNormTy innerMid
  dsimp only [toSymbolicTy, toDataVal, toModelVal] at h1
  rw [show LLBCSharp.DataVal.adt mutexIntNormAdt.name (toModelVal mutexIntNormAdt.model innerMid) =
    .adt "Mutex" (.nat innerMid) from rfl] at h1
  ihave H1 := h1 $$ %(dataValHasTy_mutexInt innerMid)
  iapply (wpWith_wand (MSpecs := MSpec) (M := M)) $$ [HQ] H1
  iintro %mid ⟨Hmod, Hlf⟩
  rw [wpWith_ret]; imodintro
  iapply HQ $$ Hmod Hlf

private theorem mutex3IntoInner_mutexInt_fSem_eq (mid : Nat) (name : String) :
    (mutex3IntoInnerExternOf mutexIntNormTy name).toNested.fSem [.adt "Mutex" (.nat mid)] =
      ITree.bind (ITree.bind (SpecE.call "mutex3" "into_inner" [.adt "Mutex" (.nat mid)]
        (.data (.adt "Mutex" .nat)) (some (1, .bot mutexIntNormTy)))
        (fun z => .ret (dataToEraseTy (toSymbolicTy mutexIntNormTy) z)))
        (fun res => ITree.ret (.adt "Mutex" (.nat res), [])) := rfl

private theorem wp_mutex3IntoInner_mutexInt_fSem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (mid innerMid : Nat) (name : String)
    (Q : LLBC.DataVal × List (LLBCSharp.BackClosure SpecE) → IProp GF) :
    ⊢@{IProp GF}
      mutex3Model mid (1 : _root_.Iris.Qp).half (.adt "Mutex" (.nat innerMid), 0) -∗
      mutex3LockFlag mid (1 : _root_.Iris.Qp).half false -∗
      Q (.adt "Mutex" (.nat innerMid), []) -∗
      wpWith MSpec M Φ_panic
        ((mutex3IntoInnerExternOf mutexIntNormTy name).toNested.fSem [.adt "Mutex" (.nat mid)]) Q := by
  iintro Hmod Hlf HQ
  rw [mutex3IntoInner_mutexInt_fSem_eq, wpWith_bind_eq, wpWith_bind_eq]
  have h1 := wp_mutex3_into_inner_unlocked_trigger (hlc := hlc) (GF := GF) hm
    (M := M) (Φ_panic := Φ_panic) mutexIntNormTy mid (.adt "Mutex" (.nat innerMid))
  dsimp only [toSymbolicTy, eraseTyData] at h1
  rw [show LLBCSharp.DataTy.adt mutexIntNormAdt.name mutexIntNormAdt.model = .adt "Mutex" .nat from rfl] at h1
  ihave H1 := h1 $$ %(dataValHasTy_mutexInt innerMid) Hmod Hlf
  iapply (wpWith_wand (MSpecs := MSpec) (M := M)) $$ [HQ] H1
  iintro %z %hz
  have hdv : dataToEraseTy (toSymbolicTy mutexIntNormTy) z = innerMid := by
    have hz' : toDataValD (eraseTyData (toSymbolicTy mutexIntNormTy)) z = .adt "Mutex" (.nat innerMid) := hz
    simp only [toSymbolicTy, eraseTyData, toDataValD] at hz'
    injection hz' with _ hm; injection hm
  rw [hdv]
  itree_steps
  iexact HQ

private theorem cellNew_int_fSem_eq (n : Int) (name : String) :
    (cellNewExternOf .int name).toNested.fSem [.lit (.int n)] =
      ITree.bind (SpecE.call "cell" "new" [.lit (.int n)]
        (.data (.adt "Cell" .nat)) (some (1, .bot .int)))
        (fun cid => ITree.ret (.adt "Cell" (.nat cid), [])) := rfl

private theorem wp_cellNew_int_fSem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [CellGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hc : CellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (n : Int) (name : String)
    (Q : LLBC.DataVal × List (LLBCSharp.BackClosure SpecE) → IProp GF) :
    ⊢@{IProp GF}
      (∀ cid : Nat, cellModel cid (.lit (.int n)) -∗ Q (.adt "Cell" (.nat cid), [])) -∗
      wpWith MSpec M Φ_panic
        ((cellNewExternOf .int name).toNested.fSem [.lit (.int n)]) Q := by
  iintro HQ
  rw [cellNew_int_fSem_eq, wpWith_bind_eq]
  have h1 := wp_cell_new_trigger (hlc := hlc) (GF := GF) hc (M := M) (Φ_panic := Φ_panic) .int n
  dsimp only [toSymbolicTy, toDataVal] at h1
  rw [SpecE.call]
  ihave H1 := h1
  iapply (wpWith_wand (MSpecs := MSpec) (M := M)) $$ [HQ] H1
  iintro %cid Hmod
  rw [wpWith_ret]; imodintro
  iapply HQ $$ Hmod

private theorem cellIntoInner_int_fSem_eq (cid : Nat) (name : String) :
    (cellIntoInnerExternOf .int name).toNested.fSem [.adt "Cell" (.nat cid)] =
      ITree.bind (ITree.bind (SpecE.call "cell" "into_inner" [.adt "Cell" (.nat cid)]
        (.data .int) (some (1, .bot .int))) (fun z => .ret (dataToEraseTy .int z)))
        (fun res => ITree.ret (.lit (.int res), [])) := rfl

private theorem wp_cellIntoInner_int_fSem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [CellGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hc : CellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (cid : Nat) (n : Int) (name : String)
    (Q : LLBC.DataVal × List (LLBCSharp.BackClosure SpecE) → IProp GF) :
    ⊢@{IProp GF}
      cellModel cid (.lit (.int n)) -∗
      Q (.lit (.int n), []) -∗
      wpWith MSpec M Φ_panic
        ((cellIntoInnerExternOf .int name).toNested.fSem [.adt "Cell" (.nat cid)]) Q := by
  iintro Hmod HQ
  rw [cellIntoInner_int_fSem_eq, wpWith_bind_eq, wpWith_bind_eq]
  have h1 := wp_cell_into_inner_trigger (hlc := hlc) (GF := GF) hc (M := M) (Φ_panic := Φ_panic)
    .int .int cid n
  dsimp only [toSymbolicTy, eraseTyData, toDataVal, fromDataValD] at h1
  rw [SpecE.call]
  ihave H1 := h1 $$ Hmod
  iapply (wpWith_wand (MSpecs := MSpec) (M := M)) $$ [HQ] H1
  iintro %z %hz
  rw [hz]
  simp only [dataToEraseTy, ofDataValD, Option.getD]
  rw [wpWith_ret]; imodintro
  rw [wpWith_ret]; imodintro
  iexact HQ

end ExternFSemWP

/-! ## Section 2: Caller 1 — `main_id_mutex` (`id<Mutex<Int>>`, returns `42`) -/

section MainIdMutex

noncomputable def mainIdMutexLP (f_sem_id : LLBCSharp.FnSem SpecE) : LinkedProgNested SpecE :=
  mkTwoFunLP mgIntExterns idMutexIntSafeDecl (SafeFunDecl.ofDecl mainIdMutexDecl)
    f_sem_id (mainIdMutexSem (mkTwoFunBaseFnEnv mgIntExterns "id" f_sem_id))

private theorem mainIdMutexLP_nodup (f_sem_id : LLBCSharp.FnSem SpecE) :
    ((mainIdMutexLP f_sem_id).allSigs.map (·.name)).Nodup := by
  dsimp only [mainIdMutexLP, mkTwoFunLP, LinkedProgNested.allSigs, mgIntExterns, mgExternFunsOf]
  decide

private theorem wp_main_id_mutex {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF] [CellGpreS GF]
    (γt : LLBC.ThreadId) (f_sem_id : LLBCSharp.FnSem SpecE)
    (hwp_id : ∀ (mid : Nat)
      (Q : LLBCSharp.DataVal × List (LLBCSharp.BackClosure SpecE) → IProp GF),
      ⊢@{IProp GF} (∀ backs, Q (.adt "Mutex" (.nat mid), backs)) -∗
        wpWith (mgCellMagicSpecs (hlc := hlc) (GF := GF) γt) ⊤ iprop(False)
          (f_sem_id [.adt "Mutex" (.nat mid)]) Q) :
    ⊢@{IProp GF}
      wp (mgCellMagicSpecs (hlc := hlc) (GF := GF) γt) ⊤
        (mainIdMutexSem (mkTwoFunBaseFnEnv mgIntExterns "id" f_sem_id) [])
        (fun r => iprop(⌜r.1 = .lit (.int 42)⌝)) := by
  let hm := mgCellMagicSpecs_mutexGuardMagicSpecsIn (hlc := hlc) (GF := GF) γt
  istart
  unfold LeanDev.ITree.Iris.wp
  step_wp_itree
  -- 1. `mutex_new(42)`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_mutex3New_int_fSem hm 42 "mutex_new")
  iintro %mid Hmod Hlf
  step_wp_itree
  -- 2. `id(m)`
  mg_wp_step_later
  mg_wp_bind
  iapply (hwp_id mid)
  iintro %backs
  step_wp_itree
  -- 3. `mutex_into_inner(m2)`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_mutex3IntoInner_int_fSem hm mid 42 "mutex_into_inner") $$ Hmod Hlf
  step_wp_itree

theorem mainIdMutex_adequate
    (f_sem_id : LLBCSharp.FnSem SpecE)
    (hbc_id :
      let lp := mainIdMutexLP f_sem_id
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv
        idMutexIntSafeDecl.toSymbolicFunDecl f_sem_id)
    (hwp_id :
      let hMC : Nonempty (MutexGuardGpreS MgCellS × CellGpreS MgCellS) :=
        ⟨⟨instMutexGuardGpreS_MgCellS, instCellGpreS_MgCellS⟩⟩
      let instMG : MutexGuardGpreS MgCellS := (Classical.choice hMC).1
      let instC : CellGpreS MgCellS := (Classical.choice hMC).2
      let lp := mainIdMutexLP f_sem_id
      ∀ [_instBase : LLBC.Iris.LLBCBaseGS .hasLC MgCellS] (γt : LLBC.ThreadId)
        (mid : Nat) (Q : LLBCSharp.DataVal × List (LLBCSharp.BackClosure SpecE) → IProp MgCellS),
        ⊢@{IProp MgCellS}
          (∀ backs, Q (.adt "Mutex" (.nat mid), backs)) -∗
          wpWith (@mgCellMagicSpecs .hasLC MgCellS
            (lpNestedGS lp) (@PL.Iris.PLGS.invGS .hasLC MgCellS _) instMG instC γt)
            ⊤ iprop(False) (f_sem_id [.adt "Mutex" (.nat mid)]) Q) :
    let lp := mainIdMutexLP f_sem_id
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_mutex" [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) := by
  let hMC : Nonempty (MutexGuardGpreS MgCellS × CellGpreS MgCellS) :=
    ⟨⟨instMutexGuardGpreS_MgCellS, instCellGpreS_MgCellS⟩⟩
  let instMG : MutexGuardGpreS MgCellS := (Classical.choice hMC).1
  let instC : CellGpreS MgCellS := (Classical.choice hMC).2
  refine adequate_of_twoFunLP_wp mgIntExterns idMutexIntSafeDecl mainIdMutexDecl 42
    f_sem_id (mainIdMutexSem (mkTwoFunBaseFnEnv mgIntExterns "id" f_sem_id))
    (mainIdMutexLP_nodup f_sem_id) mgIntExterns_wf
    (fun fd hfd => by
      simp only [mkTwoFunLP, List.mem_cons, List.not_mem_nil, or_false] at hfd
      rcases hfd with rfl | rfl
      · exact idMutexIntSafeDecl_wf
      · decide)
    (by
      dsimp only [mainIdMutexLP, mkTwoFunLP, LinkedProgNested.findSig?, LinkedProgNested.allSigs,
        mgIntExterns, mgExternFunsOf]
      decide)
    rfl rfl rfl
    (by rw [mkTwoFunLP_fnEnv_eq_base (by decide)]; rfl)
    (mkTwoFunLP_fnEnv_main (by decide) (by decide))
    hbc_id
    (borrowChecksSafeNested_of_flat_congr
      (fun _ _ => rfl)
      (fun fn hmem => by
        have hne : fn ≠ mainIdMutexDecl.name := by
          have hall : ∀ x ∈ (toSymbolicFunDecl mainIdMutexDecl).body.calledFuns,
              x = "mutex_new" ∨ x = "id" ∨ x = "mutex_into_inner" := by decide
          rcases hall fn hmem with rfl | rfl | rfl <;> decide
        exact mkTwoFunLP_fnEnv_eq_base hne)
      (mainIdMutex_borrowChecksSem (mkTwoFunBaseFnEnv mgIntExterns "id" f_sem_id)))
    (fun {inst} ef hef => by
      letI : MutexGuardGpreS MgCellS := instMG
      letI : CellGpreS MgCellS := instC
      letI : LLBC.Iris.LLBCGS .hasLC MgCellS :=
        lpNestedGS (mkTwoFunLP mgIntExterns idMutexIntSafeDecl (SafeFunDecl.ofDecl mainIdMutexDecl)
          f_sem_id (mainIdMutexSem (mkTwoFunBaseFnEnv mgIntExterns "id" f_sem_id)))
      exact mgExternFunsOf_sound .int rfl rfl rfl rfl (fun _ => rfl)
        (fun _ h => h) (mainIdMutexLP_nodup f_sem_id) dynMgCell_hasMutexGuardAdtEnv
        mgCellMagicSpecs_hasMutexGuardMagicSpecs ef hef)
    (fun {inst} γt => by
      letI : MutexGuardGpreS MgCellS := instMG
      letI : CellGpreS MgCellS := instC
      letI : LLBC.Iris.LLBCGS .hasLC MgCellS := lpNestedGS (mainIdMutexLP f_sem_id)
      exact wp_main_id_mutex γt f_sem_id (fun mid Q => hwp_id γt mid Q))

end MainIdMutex

/-! ## Section 3: Caller 2 — `main_id_mutex_guard` (`id<MutexGuard<'2, Int>>`, returns `42`) -/

section MainIdMutexGuard

noncomputable def mainIdMutexGuardLP (f_sem_id : LLBCSharp.FnSem SpecE) : LinkedProgNested SpecE :=
  mkTwoFunLP mgIntExterns idMutexGuardIntSafeDecl (SafeFunDecl.ofDecl mainIdMutexGuardDecl)
    f_sem_id (mainIdMutexGuardSem (mkTwoFunBaseFnEnv mgIntExterns "id" f_sem_id))

private theorem mainIdMutexGuardLP_nodup (f_sem_id : LLBCSharp.FnSem SpecE) :
    ((mainIdMutexGuardLP f_sem_id).allSigs.map (·.name)).Nodup := by
  dsimp only [mainIdMutexGuardLP, mkTwoFunLP, LinkedProgNested.allSigs, mgIntExterns, mgExternFunsOf]
  decide

private theorem wp_main_id_mutex_guard {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF] [CellGpreS GF]
    (γt : LLBC.ThreadId) (f_sem_id : LLBCSharp.FnSem SpecE)
    (hwp_id : ∀ (mid mgid : Nat)
      (Q : LLBCSharp.DataVal × List (LLBCSharp.BackClosure SpecE) → IProp GF),
      ⊢@{IProp GF} (∀ backs, Q (.adt "MutexGuard" (.prod (.nat mid) (.nat mgid)), backs)) -∗
        wpWith (mgCellMagicSpecs (hlc := hlc) (GF := GF) γt) ⊤ iprop(False)
          (f_sem_id [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))]) Q) :
    ⊢@{IProp GF}
      wp (mgCellMagicSpecs (hlc := hlc) (GF := GF) γt) ⊤
        (mainIdMutexGuardSem (mkTwoFunBaseFnEnv mgIntExterns "id" f_sem_id) [])
        (fun r => iprop(⌜r.1 = .lit (.int 42)⌝)) := by
  let hm := mgCellMagicSpecs_mutexGuardMagicSpecsIn (hlc := hlc) (GF := GF) γt
  istart
  unfold LeanDev.ITree.Iris.wp
  unfold mainIdMutexGuardSem
  conv => arg 2; arg 4; congr; · whnf
  dsimp only [Option.get]
  step_wp_itree
  -- 1. `mutex_new(10)`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_mutex3New_int_fSem hm 10 "mutex_new")
  iintro %mid Hmod Hlf
  step_wp_itree
  -- 2. `mutex_lock(rm)`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_mutex3Lock_int_fSem hm mid 10 "mutex_lock") $$ Hmod Hlf
  iintro %mgid Hmg Htok Hlf'
  step_wp_itree
  -- 3. `id(g)`
  mg_wp_step_later
  mg_wp_bind
  iapply (hwp_id mid mgid)
  iintro %backs
  step_wp_itree
  -- 4. `guard_deref_mut(gm)`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_guardDerefMut_int_fSem hm mid mgid 10) $$ Hmg
  iintro %x_cur %b_main %b_pipe %b_zero %hx Hb_main Hb_pipe Hb_zero
  step_wp_itree
  -- 4b. `b_main(42)`
  mg_wp_bind
  ispecialize Hb_main $$ %42
  iapply Hb_main
  iintro Hmg'
  step_wp_itree
  -- 5. `guard_drop(g2)`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_guardDrop_int_fSem hm mid mgid 42 "guard_drop") $$ Hmg' Htok Hlf'
  iintro Hmod' Hlf''
  step_wp_itree
  -- 5b. `b_pipe([])`
  mg_wp_bind
  iapply Hb_pipe
  step_wp_itree
  -- 5c. `b_zero([])`
  mg_wp_bind
  iapply Hb_zero
  step_wp_itree
  -- 6. `mutex_into_inner(m)`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_mutex3IntoInner_int_fSem hm mid 42 "mutex_into_inner") $$ Hmod' Hlf''
  step_wp_itree

theorem mainIdMutexGuard_adequate
    (f_sem_id : LLBCSharp.FnSem SpecE)
    (hbc_id :
      let lp := mainIdMutexGuardLP f_sem_id
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv
        idMutexGuardIntSafeDecl.toSymbolicFunDecl f_sem_id)
    (hwp_id :
      let hMC : Nonempty (MutexGuardGpreS MgCellS × CellGpreS MgCellS) :=
        ⟨⟨instMutexGuardGpreS_MgCellS, instCellGpreS_MgCellS⟩⟩
      let instMG : MutexGuardGpreS MgCellS := (Classical.choice hMC).1
      let instC : CellGpreS MgCellS := (Classical.choice hMC).2
      let lp := mainIdMutexGuardLP f_sem_id
      ∀ [_instBase : LLBC.Iris.LLBCBaseGS .hasLC MgCellS] (γt : LLBC.ThreadId)
        (mid mgid : Nat) (Q : LLBCSharp.DataVal × List (LLBCSharp.BackClosure SpecE) → IProp MgCellS),
        ⊢@{IProp MgCellS}
          (∀ backs, Q (.adt "MutexGuard" (.prod (.nat mid) (.nat mgid)), backs)) -∗
          wpWith (@mgCellMagicSpecs .hasLC MgCellS
            (lpNestedGS lp) (@PL.Iris.PLGS.invGS .hasLC MgCellS _) instMG instC γt)
            ⊤ iprop(False) (f_sem_id [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))]) Q) :
    let lp := mainIdMutexGuardLP f_sem_id
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_mutex_guard" [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) := by
  let hMC : Nonempty (MutexGuardGpreS MgCellS × CellGpreS MgCellS) :=
    ⟨⟨instMutexGuardGpreS_MgCellS, instCellGpreS_MgCellS⟩⟩
  let instMG : MutexGuardGpreS MgCellS := (Classical.choice hMC).1
  let instC : CellGpreS MgCellS := (Classical.choice hMC).2
  refine adequate_of_twoFunLP_wp mgIntExterns idMutexGuardIntSafeDecl mainIdMutexGuardDecl 42
    f_sem_id (mainIdMutexGuardSem (mkTwoFunBaseFnEnv mgIntExterns "id" f_sem_id))
    (mainIdMutexGuardLP_nodup f_sem_id) mgIntExterns_wf
    (fun fd hfd => by
      simp only [mkTwoFunLP, List.mem_cons, List.not_mem_nil, or_false] at hfd
      rcases hfd with rfl | rfl
      · exact idMutexGuardIntSafeDecl_wf
      · decide)
    (by
      dsimp only [mainIdMutexGuardLP, mkTwoFunLP, LinkedProgNested.findSig?,
        LinkedProgNested.allSigs, mgIntExterns, mgExternFunsOf]
      decide)
    rfl rfl rfl
    (by rw [mkTwoFunLP_fnEnv_eq_base (by decide)]; rfl)
    (mkTwoFunLP_fnEnv_main (by decide) (by decide))
    hbc_id
    (borrowChecksSafeNested_of_flat_congr
      (fun _ _ => rfl)
      (fun fn hmem => by
        have hne : fn ≠ mainIdMutexGuardDecl.name := by
          have hall : ∀ x ∈ (toSymbolicFunDecl mainIdMutexGuardDecl).body.calledFuns,
              x = "mutex_new" ∨ x = "mutex_lock" ∨ x = "id" ∨
              x = "guard_deref_mut" ∨ x = "guard_drop" ∨ x = "mutex_into_inner" := by decide
          rcases hall fn hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact mkTwoFunLP_fnEnv_eq_base hne)
      (mainIdMutexGuard_borrowChecksSem (mkTwoFunBaseFnEnv mgIntExterns "id" f_sem_id)))
    (fun {inst} ef hef => by
      letI : MutexGuardGpreS MgCellS := instMG
      letI : CellGpreS MgCellS := instC
      letI : LLBC.Iris.LLBCGS .hasLC MgCellS := lpNestedGS (mainIdMutexGuardLP f_sem_id)
      exact mgExternFunsOf_sound .int rfl rfl rfl rfl (fun _ => rfl)
        (fun _ h => h) (mainIdMutexGuardLP_nodup f_sem_id) dynMgCell_hasMutexGuardAdtEnv
        mgCellMagicSpecs_hasMutexGuardMagicSpecs ef hef)
    (fun {inst} γt => by
      letI : MutexGuardGpreS MgCellS := instMG
      letI : CellGpreS MgCellS := instC
      letI : LLBC.Iris.LLBCGS .hasLC MgCellS := lpNestedGS (mainIdMutexGuardLP f_sem_id)
      exact wp_main_id_mutex_guard γt f_sem_id (fun mid mgid Q => hwp_id γt mid mgid Q))

end MainIdMutexGuard

/-! ## Section 4: Caller 3 — `main_swap_mutex` (`swap<'0, Mutex<Int>>`, returns `99`) -/

section MainSwapMutex

noncomputable def mainSwapMutexLP (f_sem_swap : LLBCSharp.FnSem SpecE) : LinkedProgNested SpecE :=
  mkTwoFunLP mgIntExterns swapMutexIntSafeDecl (SafeFunDecl.ofDecl mainSwapMutexDecl)
    f_sem_swap (mainSwapMutexSem (mkTwoFunBaseFnEnv mgIntExterns "swap" f_sem_swap))

private theorem mainSwapMutexLP_nodup (f_sem_swap : LLBCSharp.FnSem SpecE) :
    ((mainSwapMutexLP f_sem_swap).allSigs.map (·.name)).Nodup := by
  dsimp only [mainSwapMutexLP, mkTwoFunLP, LinkedProgNested.allSigs, mgIntExterns, mgExternFunsOf]
  decide

private theorem wp_main_swap_mutex {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF] [CellGpreS GF]
    (γt : LLBC.ThreadId) (f_sem_swap : LLBCSharp.FnSem SpecE)
    (hwp_swap : ∀ (mid1 mid2 : Nat),
      ⊢@{IProp GF}
        wpWith (mgCellMagicSpecs (hlc := hlc) (GF := GF) γt) ⊤ iprop(False)
          (f_sem_swap [.adt "Mutex" (.nat mid1), .adt "Mutex" (.nat mid2)])
          (fun r => iprop(
            ⌜r.1 = .pair (.adt "Mutex" (.nat mid2)) (.adt "Mutex" (.nat mid1))⌝ ∗
            ∃ back, ⌜r.2 = [back]⌝ ∗
              (∀ (wx wy : Nat),
                wpWith (mgCellMagicSpecs (hlc := hlc) (GF := GF) γt) ⊤ iprop(False)
                  (back [.adt "Mutex" (.nat wx), .adt "Mutex" (.nat wy)])
                  (fun outs => iprop(⌜outs = [.adt "Mutex" (.nat wy), .adt "Mutex" (.nat wx)]⌝)))))) :
    ⊢@{IProp GF}
      wp (mgCellMagicSpecs (hlc := hlc) (GF := GF) γt) ⊤
        (mainSwapMutexSem (mkTwoFunBaseFnEnv mgIntExterns "swap" f_sem_swap) [])
        (fun r => iprop(⌜r.1 = .lit (.int 99)⌝)) := by
  let hm := mgCellMagicSpecs_mutexGuardMagicSpecsIn (hlc := hlc) (GF := GF) γt
  istart
  unfold LeanDev.ITree.Iris.wp
  unfold mainSwapMutexSem
  conv => arg 2; arg 4; congr; · whnf
  dsimp only [Option.get]
  step_wp_itree
  -- 1. `mutex_new(10)`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_mutex3New_int_fSem hm 10 "mutex_new")
  iintro %mid1 Hmod1 Hlf1
  step_wp_itree
  -- 2. `mutex_new(20)`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_mutex3New_int_fSem hm 20 "mutex_new")
  iintro %mid2 Hmod2 Hlf2
  step_wp_itree
  -- 3. `swap(r1, r2)`
  mg_wp_step_later
  mg_wp_bind
  ihave Hsw := hwp_swap mid1 mid2
  iapply (wpWith_wand (MSpecs := mgCellMagicSpecs (hlc := hlc) (GF := GF) γt)
    (M := ⊤) (Φ_panic := iprop(False))) $$ [Hmod1 Hlf1 Hmod2 Hlf2] Hsw
  iintro %res ⟨%hres, %back, %hbacks, Hback⟩
  rcases res with ⟨rv, bs⟩
  dsimp only at hres hbacks
  subst hres; subst hbacks
  step_wp_itree
  -- 4. `mutex_lock(rm)` (lock `mid2`)
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_mutex3Lock_int_fSem hm mid2 20 "mutex_lock") $$ Hmod2 Hlf2
  iintro %mgid Hmg Htok Hlf2'
  step_wp_itree
  -- 5. `guard_deref_mut(gm)`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_guardDerefMut_int_fSem hm mid2 mgid 20) $$ Hmg
  iintro %x_cur %b_main %b_pipe %b_zero %hx Hb_main Hb_pipe Hb_zero
  step_wp_itree
  -- 5b. `b_main(99)`
  mg_wp_bind
  ispecialize Hb_main $$ %99
  iapply Hb_main
  iintro Hmg'
  step_wp_itree
  -- 6. `guard_drop(g)`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_guardDrop_int_fSem hm mid2 mgid 99 "guard_drop") $$ Hmg' Htok Hlf2'
  iintro Hmod2' Hlf2''
  step_wp_itree
  -- 6b. `b_pipe([])`
  mg_wp_bind
  iapply Hb_pipe
  step_wp_itree
  -- 6c. `b_zero([])`
  mg_wp_bind
  iapply Hb_zero
  step_wp_itree
  -- 7. `back([mid2, mid1])`
  mg_wp_bind
  ispecialize Hback $$ %mid2 %mid1
  iapply (wpWith_wand (MSpecs := mgCellMagicSpecs (hlc := hlc) (GF := GF) γt)
    (M := ⊤) (Φ_panic := iprop(False))) $$ [Hmod2' Hlf2''] Hback
  iintro %outs %houts
  subst houts
  step_wp_itree
  -- 8. `mutex_into_inner(m2)`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_mutex3IntoInner_int_fSem hm mid2 99 "mutex_into_inner") $$ Hmod2' Hlf2''
  step_wp_itree

theorem mainSwapMutex_adequate
    (f_sem_swap : LLBCSharp.FnSem SpecE)
    (hbc_swap :
      let lp := mainSwapMutexLP f_sem_swap
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv
        swapMutexIntSafeDecl.toSymbolicFunDecl f_sem_swap)
    (hwp_swap :
      let hMC : Nonempty (MutexGuardGpreS MgCellS × CellGpreS MgCellS) :=
        ⟨⟨instMutexGuardGpreS_MgCellS, instCellGpreS_MgCellS⟩⟩
      let instMG : MutexGuardGpreS MgCellS := (Classical.choice hMC).1
      let instC : CellGpreS MgCellS := (Classical.choice hMC).2
      let lp := mainSwapMutexLP f_sem_swap
      ∀ [_instBase : LLBC.Iris.LLBCBaseGS .hasLC MgCellS] (γt : LLBC.ThreadId)
        (mid1 mid2 : Nat),
        ⊢@{IProp MgCellS}
          wpWith (@mgCellMagicSpecs .hasLC MgCellS
            (lpNestedGS lp) (@PL.Iris.PLGS.invGS .hasLC MgCellS _) instMG instC γt)
            ⊤ iprop(False) (f_sem_swap [.adt "Mutex" (.nat mid1), .adt "Mutex" (.nat mid2)])
            (fun r => iprop(
              ⌜r.1 = .pair (.adt "Mutex" (.nat mid2)) (.adt "Mutex" (.nat mid1))⌝ ∗
              ∃ back, ⌜r.2 = [back]⌝ ∗
                (∀ (wx wy : Nat),
                  wpWith (@mgCellMagicSpecs .hasLC MgCellS
                    (lpNestedGS lp) (@PL.Iris.PLGS.invGS .hasLC MgCellS _) instMG instC γt)
                    ⊤ iprop(False) (back [.adt "Mutex" (.nat wx), .adt "Mutex" (.nat wy)])
                    (fun outs => iprop(⌜outs = [.adt "Mutex" (.nat wy), .adt "Mutex" (.nat wx)]⌝)))))) :
    let lp := mainSwapMutexLP f_sem_swap
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_swap_mutex" [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (.int 99)]) := by
  let hMC : Nonempty (MutexGuardGpreS MgCellS × CellGpreS MgCellS) :=
    ⟨⟨instMutexGuardGpreS_MgCellS, instCellGpreS_MgCellS⟩⟩
  let instMG : MutexGuardGpreS MgCellS := (Classical.choice hMC).1
  let instC : CellGpreS MgCellS := (Classical.choice hMC).2
  refine adequate_of_mgInt_wp swapMutexIntSafeDecl mainSwapMutexDecl 99
    f_sem_swap (mainSwapMutexSem (mkTwoFunBaseFnEnv mgIntExterns "swap" f_sem_swap))
    (mainSwapMutexLP_nodup f_sem_swap) swapMutexIntSafeDecl_wf (by decide)
    (by
      dsimp only [mainSwapMutexLP, mkTwoFunLP, LinkedProgNested.findSig?,
        LinkedProgNested.allSigs, mgIntExterns, mgExternFunsOf]
      decide)
    rfl rfl rfl
    (by rw [mkTwoFunLP_fnEnv_eq_base (by decide)]; rfl)
    (mkTwoFunLP_fnEnv_main (by decide) (by decide))
    hbc_swap
    (borrowChecksSafeNested_of_flat_congr
      (fun _ _ => rfl)
      (fun fn hmem => by
        have hne : fn ≠ mainSwapMutexDecl.name := by
          have hall : ∀ x ∈ (toSymbolicFunDecl mainSwapMutexDecl).body.calledFuns,
              x = "mutex_new" ∨ x = "swap" ∨ x = "mutex_lock" ∨
              x = "guard_deref_mut" ∨ x = "guard_drop" ∨ x = "mutex_into_inner" := by decide
          rcases hall fn hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact mkTwoFunLP_fnEnv_eq_base hne)
      (mainSwapMutex_borrowChecksSem (mkTwoFunBaseFnEnv mgIntExterns "swap" f_sem_swap)))
    (fun {inst} γt => by
      letI : MutexGuardGpreS MgCellS := instMG
      letI : CellGpreS MgCellS := instC
      letI : LLBC.Iris.LLBCGS .hasLC MgCellS := lpNestedGS (mainSwapMutexLP f_sem_swap)
      exact wp_main_swap_mutex γt f_sem_swap (fun mid1 mid2 => hwp_swap γt mid1 mid2))

end MainSwapMutex

/-! ## Section 5: Caller 4 — `main_choose_mutex` (`choose<'0, Mutex<Int>>`, returns `77`) -/

section MainChooseMutex

noncomputable def mainChooseMutexLP (f_sem_choose : LLBCSharp.FnSem SpecE) : LinkedProgNested SpecE :=
  mkTwoFunLP mgIntExterns chooseMutexIntSafeDecl (SafeFunDecl.ofDecl mainChooseMutexDecl)
    f_sem_choose (mainChooseMutexSem (mkTwoFunBaseFnEnv mgIntExterns "choose" f_sem_choose))

private theorem mainChooseMutexLP_nodup (f_sem_choose : LLBCSharp.FnSem SpecE) :
    ((mainChooseMutexLP f_sem_choose).allSigs.map (·.name)).Nodup := by
  dsimp only [mainChooseMutexLP, mkTwoFunLP, LinkedProgNested.allSigs, mgIntExterns, mgExternFunsOf]
  decide

private theorem wp_main_choose_mutex {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF] [CellGpreS GF]
    (γt : LLBC.ThreadId) (f_sem_choose : LLBCSharp.FnSem SpecE)
    (hwp_choose : ∀ (mid1 mid2 : Nat),
      ⊢@{IProp GF}
        wpWith (mgCellMagicSpecs (hlc := hlc) (GF := GF) γt) ⊤ iprop(False)
          (f_sem_choose [.lit (.bool true), .adt "Mutex" (.nat mid1), .adt "Mutex" (.nat mid2)])
          (fun r => iprop(
            ⌜r.1 = .adt "Mutex" (.nat mid1)⌝ ∗
            ∃ back, ⌜r.2 = [back]⌝ ∗
              (∀ (w : Nat),
                wpWith (mgCellMagicSpecs (hlc := hlc) (GF := GF) γt) ⊤ iprop(False)
                  (back [.adt "Mutex" (.nat w)])
                  (fun outs => iprop(⌜outs = [.adt "Mutex" (.nat w), .adt "Mutex" (.nat mid2)]⌝)))))) :
    ⊢@{IProp GF}
      wp (mgCellMagicSpecs (hlc := hlc) (GF := GF) γt) ⊤
        (mainChooseMutexSem (mkTwoFunBaseFnEnv mgIntExterns "choose" f_sem_choose) [])
        (fun r => iprop(⌜r.1 = .lit (.int 77)⌝)) := by
  let hm := mgCellMagicSpecs_mutexGuardMagicSpecsIn (hlc := hlc) (GF := GF) γt
  istart
  unfold LeanDev.ITree.Iris.wp
  unfold mainChooseMutexSem
  conv => arg 2; arg 4; congr; · whnf
  dsimp only [Option.get]
  step_wp_itree
  -- 1. `mutex_new(10)`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_mutex3New_int_fSem hm 10 "mutex_new")
  iintro %mid1 Hmod1 Hlf1
  step_wp_itree
  -- 2. `mutex_new(20)`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_mutex3New_int_fSem hm 20 "mutex_new")
  iintro %mid2 Hmod2 Hlf2
  step_wp_itree
  -- 3. `choose(true, r1, r2)`
  mg_wp_step_later
  mg_wp_bind
  ihave Hch := hwp_choose mid1 mid2
  iapply (wpWith_wand (MSpecs := mgCellMagicSpecs (hlc := hlc) (GF := GF) γt)
    (M := ⊤) (Φ_panic := iprop(False))) $$ [Hmod1 Hlf1 Hmod2 Hlf2] Hch
  iintro %res ⟨%hres, %back, %hbacks, Hback⟩
  rcases res with ⟨rv, bs⟩
  dsimp only at hres hbacks
  subst hres; subst hbacks
  step_wp_itree
  -- 4. `mutex_lock(rm)` (lock `mid1`)
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_mutex3Lock_int_fSem hm mid1 10 "mutex_lock") $$ Hmod1 Hlf1
  iintro %mgid Hmg Htok Hlf1'
  step_wp_itree
  -- 5. `guard_deref_mut(gm)`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_guardDerefMut_int_fSem hm mid1 mgid 10) $$ Hmg
  iintro %x_cur %b_main %b_pipe %b_zero %hx Hb_main Hb_pipe Hb_zero
  step_wp_itree
  -- 5b. `b_main(77)`
  mg_wp_bind
  ispecialize Hb_main $$ %77
  iapply Hb_main
  iintro Hmg'
  step_wp_itree
  -- 6. `guard_drop(g)`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_guardDrop_int_fSem hm mid1 mgid 77 "guard_drop") $$ Hmg' Htok Hlf1'
  iintro Hmod1' Hlf1''
  step_wp_itree
  -- 6b. `b_pipe([])`
  mg_wp_bind
  iapply Hb_pipe
  step_wp_itree
  -- 6c. `b_zero([])`
  mg_wp_bind
  iapply Hb_zero
  step_wp_itree
  -- 7. `back([mid1])`
  mg_wp_bind
  ispecialize Hback $$ %mid1
  iapply (wpWith_wand (MSpecs := mgCellMagicSpecs (hlc := hlc) (GF := GF) γt)
    (M := ⊤) (Φ_panic := iprop(False))) $$ [Hmod1' Hlf1''] Hback
  iintro %outs %houts
  subst houts
  step_wp_itree
  -- 8. `mutex_into_inner(m1)`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_mutex3IntoInner_int_fSem hm mid1 77 "mutex_into_inner") $$ Hmod1' Hlf1''
  step_wp_itree

theorem mainChooseMutex_adequate
    (f_sem_choose : LLBCSharp.FnSem SpecE)
    (hbc_choose :
      let lp := mainChooseMutexLP f_sem_choose
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv
        chooseMutexIntSafeDecl.toSymbolicFunDecl f_sem_choose)
    (hwp_choose :
      let hMC : Nonempty (MutexGuardGpreS MgCellS × CellGpreS MgCellS) :=
        ⟨⟨instMutexGuardGpreS_MgCellS, instCellGpreS_MgCellS⟩⟩
      let instMG : MutexGuardGpreS MgCellS := (Classical.choice hMC).1
      let instC : CellGpreS MgCellS := (Classical.choice hMC).2
      let lp := mainChooseMutexLP f_sem_choose
      ∀ [_instBase : LLBC.Iris.LLBCBaseGS .hasLC MgCellS] (γt : LLBC.ThreadId)
        (mid1 mid2 : Nat),
        ⊢@{IProp MgCellS}
          wpWith (@mgCellMagicSpecs .hasLC MgCellS
            (lpNestedGS lp) (@PL.Iris.PLGS.invGS .hasLC MgCellS _) instMG instC γt)
            ⊤ iprop(False)
            (f_sem_choose [.lit (.bool true), .adt "Mutex" (.nat mid1), .adt "Mutex" (.nat mid2)])
            (fun r => iprop(
              ⌜r.1 = .adt "Mutex" (.nat mid1)⌝ ∗
              ∃ back, ⌜r.2 = [back]⌝ ∗
                (∀ (w : Nat),
                  wpWith (@mgCellMagicSpecs .hasLC MgCellS
                    (lpNestedGS lp) (@PL.Iris.PLGS.invGS .hasLC MgCellS _) instMG instC γt)
                    ⊤ iprop(False) (back [.adt "Mutex" (.nat w)])
                    (fun outs => iprop(⌜outs = [.adt "Mutex" (.nat w), .adt "Mutex" (.nat mid2)]⌝)))))) :
    let lp := mainChooseMutexLP f_sem_choose
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_choose_mutex" [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (.int 77)]) := by
  let hMC : Nonempty (MutexGuardGpreS MgCellS × CellGpreS MgCellS) :=
    ⟨⟨instMutexGuardGpreS_MgCellS, instCellGpreS_MgCellS⟩⟩
  let instMG : MutexGuardGpreS MgCellS := (Classical.choice hMC).1
  let instC : CellGpreS MgCellS := (Classical.choice hMC).2
  refine adequate_of_mgInt_wp chooseMutexIntSafeDecl mainChooseMutexDecl 77
    f_sem_choose (mainChooseMutexSem (mkTwoFunBaseFnEnv mgIntExterns "choose" f_sem_choose))
    (mainChooseMutexLP_nodup f_sem_choose) chooseMutexIntSafeDecl_wf (by decide)
    (by
      dsimp only [mainChooseMutexLP, mkTwoFunLP, LinkedProgNested.findSig?,
        LinkedProgNested.allSigs, mgIntExterns, mgExternFunsOf]
      decide)
    rfl rfl rfl
    (by rw [mkTwoFunLP_fnEnv_eq_base (by decide)]; rfl)
    (mkTwoFunLP_fnEnv_main (by decide) (by decide))
    hbc_choose
    (borrowChecksSafeNested_of_flat_congr
      (fun _ _ => rfl)
      (fun fn hmem => by
        have hne : fn ≠ mainChooseMutexDecl.name := by
          have hall : ∀ x ∈ (toSymbolicFunDecl mainChooseMutexDecl).body.calledFuns,
              x = "mutex_new" ∨ x = "choose" ∨ x = "mutex_lock" ∨
              x = "guard_deref_mut" ∨ x = "guard_drop" ∨ x = "mutex_into_inner" := by decide
          rcases hall fn hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact mkTwoFunLP_fnEnv_eq_base hne)
      (mainChooseMutex_borrowChecksSem (mkTwoFunBaseFnEnv mgIntExterns "choose" f_sem_choose)))
    (fun {inst} γt => by
      letI : MutexGuardGpreS MgCellS := instMG
      letI : CellGpreS MgCellS := instC
      letI : LLBC.Iris.LLBCGS .hasLC MgCellS := lpNestedGS (mainChooseMutexLP f_sem_choose)
      exact wp_main_choose_mutex γt f_sem_choose (fun mid1 mid2 => hwp_choose γt mid1 mid2))

end MainChooseMutex

/-! ## Section 6: Caller 5 — `main_f_mut2_mutex` (`f_mut2<'0, '1, Mutex<Int>>`, returns `20`) -/

section MainFMut2Mutex

noncomputable def mainFMut2MutexLP (f_sem_fmut2 : LLBCSharp.FnSem SpecE) : LinkedProgNested SpecE :=
  mkTwoFunLP mgIntExterns fMut2MutexIntSafeDecl (SafeFunDecl.ofDecl mainFMut2MutexDecl)
    f_sem_fmut2 (mainFMut2MutexSem (mkTwoFunBaseFnEnv mgIntExterns "f_mut2" f_sem_fmut2))

private theorem mainFMut2MutexLP_nodup (f_sem_fmut2 : LLBCSharp.FnSem SpecE) :
    ((mainFMut2MutexLP f_sem_fmut2).allSigs.map (·.name)).Nodup := by
  dsimp only [mainFMut2MutexLP, mkTwoFunLP, LinkedProgNested.allSigs, mgIntExterns, mgExternFunsOf]
  decide

private theorem wp_main_f_mut2_mutex {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF] [CellGpreS GF]
    (γt : LLBC.ThreadId) (f_sem_fmut2 : LLBCSharp.FnSem SpecE)
    (hwp_fmut2 : ∀ (mid1 mid2 : Nat),
      ⊢@{IProp GF}
        wpWith (mgCellMagicSpecs (hlc := hlc) (GF := GF) γt) ⊤ iprop(False)
          (f_sem_fmut2 [.adt "Mutex" (.nat mid1), .adt "Mutex" (.nat mid2)])
          (fun r => iprop(
            ⌜r.1 = .pair (.adt "Mutex" (.nat mid1)) (.adt "Mutex" (.nat mid2))⌝ ∗
            ∃ b₀ b₁, ⌜r.2 = [b₀, b₁]⌝ ∗
              (∀ (wx : Nat),
                wpWith (mgCellMagicSpecs (hlc := hlc) (GF := GF) γt) ⊤ iprop(False)
                  (b₀ [.adt "Mutex" (.nat wx)])
                  (fun outs => iprop(⌜outs = [.adt "Mutex" (.nat wx)]⌝))) ∗
              (∀ (wy : Nat),
                wpWith (mgCellMagicSpecs (hlc := hlc) (GF := GF) γt) ⊤ iprop(False)
                  (b₁ [.adt "Mutex" (.nat wy)])
                  (fun outs => iprop(⌜outs = [.adt "Mutex" (.nat wy)]⌝)))))) :
    ⊢@{IProp GF}
      wp (mgCellMagicSpecs (hlc := hlc) (GF := GF) γt) ⊤
        (mainFMut2MutexSem (mkTwoFunBaseFnEnv mgIntExterns "f_mut2" f_sem_fmut2) [])
        (fun r => iprop(⌜r.1 = .lit (.int 20)⌝)) := by
  let hm := mgCellMagicSpecs_mutexGuardMagicSpecsIn (hlc := hlc) (GF := GF) γt
  istart
  unfold LeanDev.ITree.Iris.wp
  unfold mainFMut2MutexSem
  conv => arg 2; arg 4; congr; · whnf
  dsimp only [Option.get]
  step_wp_itree
  -- 1. `mutex_new(10)`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_mutex3New_int_fSem hm 10 "mutex_new")
  iintro %mid1 Hmod1 Hlf1
  step_wp_itree
  -- 2. `mutex_new(20)`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_mutex3New_int_fSem hm 20 "mutex_new")
  iintro %mid2 Hmod2 Hlf2
  step_wp_itree
  -- 3. `f_mut2(r1, r2)`
  mg_wp_step_later
  mg_wp_bind
  ihave Hfm := hwp_fmut2 mid1 mid2
  iapply (wpWith_wand (MSpecs := mgCellMagicSpecs (hlc := hlc) (GF := GF) γt)
    (M := ⊤) (Φ_panic := iprop(False))) $$ [Hmod1 Hlf1 Hmod2 Hlf2] Hfm
  iintro %res ⟨%hres, %b₀, %b₁, %hbacks, Hb₀, Hb₁⟩
  rcases res with ⟨rv, bs⟩
  dsimp only at hres hbacks
  subst hres; subst hbacks
  step_wp_itree
  -- 4. `mutex_lock(rm)` (lock `mid1`)
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_mutex3Lock_int_fSem hm mid1 10 "mutex_lock") $$ Hmod1 Hlf1
  iintro %mgid Hmg Htok Hlf1'
  step_wp_itree
  -- 5. `guard_deref_mut(gm)`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_guardDerefMut_int_fSem hm mid1 mgid 10) $$ Hmg
  iintro %x_cur %b_main %b_pipe %b_zero %hx Hb_main Hb_pipe Hb_zero
  step_wp_itree
  -- 5b. `b_main(55)`
  mg_wp_bind
  ispecialize Hb_main $$ %55
  iapply Hb_main
  iintro Hmg'
  step_wp_itree
  -- 6. `guard_drop(g)`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_guardDrop_int_fSem hm mid1 mgid 55 "guard_drop") $$ Hmg' Htok Hlf1'
  iintro Hmod1' Hlf1''
  step_wp_itree
  -- 6b. `b₁([mid2])`
  mg_wp_bind
  ispecialize Hb₁ $$ %mid2
  iapply (wpWith_wand (MSpecs := mgCellMagicSpecs (hlc := hlc) (GF := GF) γt)
    (M := ⊤) (Φ_panic := iprop(False))) $$ [Hb_pipe Hb_zero Hb₀ Hmod2 Hlf2] Hb₁
  iintro %outs₁ %houts₁
  subst houts₁
  step_wp_itree
  -- 7. `mutex_into_inner(m2)` (returns `20`)
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_mutex3IntoInner_int_fSem hm mid2 20 "mutex_into_inner") $$ Hmod2 Hlf2
  step_wp_itree
  -- 8a. `b_pipe([])`
  mg_wp_bind
  iapply Hb_pipe
  step_wp_itree
  -- 8b. `b_zero([])`
  mg_wp_bind
  iapply Hb_zero
  step_wp_itree
  -- 8c. `b₀([mid1])`
  mg_wp_bind
  ispecialize Hb₀ $$ %mid1
  iapply (wpWith_wand (MSpecs := mgCellMagicSpecs (hlc := hlc) (GF := GF) γt)
    (M := ⊤) (Φ_panic := iprop(False))) $$ [] Hb₀
  iintro %outs₀ %houts₀
  subst houts₀
  step_wp_itree

theorem mainFMut2Mutex_adequate
    (f_sem_fmut2 : LLBCSharp.FnSem SpecE)
    (hbc_fmut2 :
      let lp := mainFMut2MutexLP f_sem_fmut2
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv
        fMut2MutexIntSafeDecl.toSymbolicFunDecl f_sem_fmut2)
    (hwp_fmut2 :
      let hMC : Nonempty (MutexGuardGpreS MgCellS × CellGpreS MgCellS) :=
        ⟨⟨instMutexGuardGpreS_MgCellS, instCellGpreS_MgCellS⟩⟩
      let instMG : MutexGuardGpreS MgCellS := (Classical.choice hMC).1
      let instC : CellGpreS MgCellS := (Classical.choice hMC).2
      let lp := mainFMut2MutexLP f_sem_fmut2
      ∀ [_instBase : LLBC.Iris.LLBCBaseGS .hasLC MgCellS] (γt : LLBC.ThreadId)
        (mid1 mid2 : Nat),
        ⊢@{IProp MgCellS}
          wpWith (@mgCellMagicSpecs .hasLC MgCellS
            (lpNestedGS lp) (@PL.Iris.PLGS.invGS .hasLC MgCellS _) instMG instC γt)
            ⊤ iprop(False)
            (f_sem_fmut2 [.adt "Mutex" (.nat mid1), .adt "Mutex" (.nat mid2)])
            (fun r => iprop(
              ⌜r.1 = .pair (.adt "Mutex" (.nat mid1)) (.adt "Mutex" (.nat mid2))⌝ ∗
              ∃ b₀ b₁, ⌜r.2 = [b₀, b₁]⌝ ∗
                (∀ (wx : Nat),
                  wpWith (@mgCellMagicSpecs .hasLC MgCellS
                    (lpNestedGS lp) (@PL.Iris.PLGS.invGS .hasLC MgCellS _) instMG instC γt)
                    ⊤ iprop(False) (b₀ [.adt "Mutex" (.nat wx)])
                    (fun outs => iprop(⌜outs = [.adt "Mutex" (.nat wx)]⌝))) ∗
                (∀ (wy : Nat),
                  wpWith (@mgCellMagicSpecs .hasLC MgCellS
                    (lpNestedGS lp) (@PL.Iris.PLGS.invGS .hasLC MgCellS _) instMG instC γt)
                    ⊤ iprop(False) (b₁ [.adt "Mutex" (.nat wy)])
                    (fun outs => iprop(⌜outs = [.adt "Mutex" (.nat wy)]⌝)))))) :
    let lp := mainFMut2MutexLP f_sem_fmut2
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_f_mut2_mutex" [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (.int 20)]) := by
  let hMC : Nonempty (MutexGuardGpreS MgCellS × CellGpreS MgCellS) :=
    ⟨⟨instMutexGuardGpreS_MgCellS, instCellGpreS_MgCellS⟩⟩
  let instMG : MutexGuardGpreS MgCellS := (Classical.choice hMC).1
  let instC : CellGpreS MgCellS := (Classical.choice hMC).2
  refine adequate_of_mgInt_wp fMut2MutexIntSafeDecl mainFMut2MutexDecl 20
    f_sem_fmut2 (mainFMut2MutexSem (mkTwoFunBaseFnEnv mgIntExterns "f_mut2" f_sem_fmut2))
    (mainFMut2MutexLP_nodup f_sem_fmut2) fMut2MutexIntSafeDecl_wf (by decide)
    (by
      dsimp only [mainFMut2MutexLP, mkTwoFunLP, LinkedProgNested.findSig?,
        LinkedProgNested.allSigs, mgIntExterns, mgExternFunsOf]
      decide)
    rfl rfl rfl
    (by rw [mkTwoFunLP_fnEnv_eq_base (by decide)]; rfl)
    (mkTwoFunLP_fnEnv_main (by decide) (by decide))
    hbc_fmut2
    (borrowChecksSafeNested_of_flat_congr
      (fun _ _ => rfl)
      (fun fn hmem => by
        have hne : fn ≠ mainFMut2MutexDecl.name := by
          have hall : ∀ x ∈ (toSymbolicFunDecl mainFMut2MutexDecl).body.calledFuns,
              x = "mutex_new" ∨ x = "f_mut2" ∨ x = "mutex_lock" ∨
              x = "guard_deref_mut" ∨ x = "guard_drop" ∨ x = "mutex_into_inner" := by decide
          rcases hall fn hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact mkTwoFunLP_fnEnv_eq_base hne)
      (mainFMut2Mutex_borrowChecksSem (mkTwoFunBaseFnEnv mgIntExterns "f_mut2" f_sem_fmut2)))
    (fun {inst} γt => by
      letI : MutexGuardGpreS MgCellS := instMG
      letI : CellGpreS MgCellS := instC
      letI : LLBC.Iris.LLBCGS .hasLC MgCellS := lpNestedGS (mainFMut2MutexLP f_sem_fmut2)
      exact wp_main_f_mut2_mutex γt f_sem_fmut2 (fun mid1 mid2 => hwp_fmut2 γt mid1 mid2))

end MainFMut2Mutex

/-! ## Section 7: Caller 6 — `main_swap_via_guards_int` (returns `10`) -/

section MainSwapViaGuardsInt

private def svgIntExterns : List (ExternFunNested SpecE) :=
  swapViaGuardsExternsOf .int rfl

private theorem svgIntExterns_wf : ∀ ef ∈ svgIntExterns, ef.WellFormed :=
  swapViaGuardsExternsOf_wf .int rfl rfl (fun _ => rfl) (by decide)

noncomputable def mainSwapViaGuardsIntLP (f_sem_svg : LLBCSharp.FnSem SpecE) : LinkedProgNested SpecE :=
  mkTwoFunLP svgIntExterns swapViaGuardsIntSafeDecl (SafeFunDecl.ofDecl mainSwapViaGuardsIntDecl)
    f_sem_svg (mainSwapViaGuardsIntSem (mkTwoFunBaseFnEnv svgIntExterns "swap_via_guards" f_sem_svg))

private theorem mainSwapViaGuardsIntLP_nodup (f_sem_svg : LLBCSharp.FnSem SpecE) :
    ((mainSwapViaGuardsIntLP f_sem_svg).allSigs.map (·.name)).Nodup := by
  dsimp only [mainSwapViaGuardsIntLP, mkTwoFunLP, LinkedProgNested.allSigs, svgIntExterns,
    swapViaGuardsExternsOf, mgExternFunsOf]
  decide

private theorem wp_main_swap_via_guards_int {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF] [CellGpreS GF]
    (γt : LLBC.ThreadId) (f_sem_svg : LLBCSharp.FnSem SpecE)
    (hwp_svg : ∀ (mid1 mid2 : Nat) (v1 v2 : Int),
      ⊢@{IProp GF}
        mutex3Model mid1 (1 : _root_.Iris.Qp).half (.lit (.int v1), 0) -∗
        mutex3LockFlag mid1 (1 : _root_.Iris.Qp).half false -∗
        mutex3Model mid2 (1 : _root_.Iris.Qp).half (.lit (.int v2), 0) -∗
        mutex3LockFlag mid2 (1 : _root_.Iris.Qp).half false -∗
        wpWith (mgCellMagicSpecs (hlc := hlc) (GF := GF) γt) ⊤ iprop(False)
          (f_sem_svg [.adt "Mutex" (.nat mid1), .adt "Mutex" (.nat mid2)])
          (fun r => iprop(
            ⌜r.1 = .lit .unit⌝ ∗
            mutex3Model mid1 (1 : _root_.Iris.Qp).half (.lit (.int v2), 0) ∗
            mutex3LockFlag mid1 (1 : _root_.Iris.Qp).half false ∗
            mutex3Model mid2 (1 : _root_.Iris.Qp).half (.lit (.int v1), 0) ∗
            mutex3LockFlag mid2 (1 : _root_.Iris.Qp).half false))) :
    ⊢@{IProp GF}
      wp (mgCellMagicSpecs (hlc := hlc) (GF := GF) γt) ⊤
        (mainSwapViaGuardsIntSem (mkTwoFunBaseFnEnv svgIntExterns "swap_via_guards" f_sem_svg) [])
        (fun r => iprop(⌜r.1 = .lit (.int 10)⌝)) := by
  let hm := mgCellMagicSpecs_mutexGuardMagicSpecsIn (hlc := hlc) (GF := GF) γt
  istart
  unfold LeanDev.ITree.Iris.wp
  unfold mainSwapViaGuardsIntSem
  conv => arg 2; arg 4; congr; · whnf
  dsimp only [Option.get]
  step_wp_itree
  -- 1. `mutex_new(10)`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_mutex3New_int_fSem hm 10 "mutex_new")
  iintro %mid1 Hmod1 Hlf1
  step_wp_itree
  -- 2. `mutex_new(20)`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_mutex3New_int_fSem hm 20 "mutex_new")
  iintro %mid2 Hmod2 Hlf2
  step_wp_itree
  -- 3. `swap_via_guards(r1, r2)`
  mg_wp_step_later
  mg_wp_bind
  ihave Hsvg := (hwp_svg mid1 mid2 10 20) $$ Hmod1 Hlf1 Hmod2 Hlf2
  iapply (wpWith_wand (MSpecs := mgCellMagicSpecs (hlc := hlc) (GF := GF) γt)
    (M := ⊤) (Φ_panic := iprop(False))) $$ [] Hsvg
  iintro %res ⟨%hres, Hmod1', Hlf1', Hmod2', Hlf2'⟩
  rcases res with ⟨rv, bs⟩
  dsimp only at hres
  subst hres
  step_wp_itree
  -- 4. `mutex_into_inner(m1)` -> `20`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_mutex3IntoInner_int_fSem hm mid1 20 "mutex_into_inner") $$ Hmod1' Hlf1'
  step_wp_itree
  -- 5. `mutex_into_inner(m2)` -> `10`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_mutex3IntoInner_int_fSem hm mid2 10 "mutex_into_inner") $$ Hmod2' Hlf2'
  step_wp_itree

theorem mainSwapViaGuardsInt_adequate
    (f_sem_svg : LLBCSharp.FnSem SpecE)
    (hbc_svg :
      let lp := mainSwapViaGuardsIntLP f_sem_svg
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv
        swapViaGuardsIntSafeDecl.toSymbolicFunDecl f_sem_svg)
    (hwp_svg :
      let hMC : Nonempty (MutexGuardGpreS MgCellS × CellGpreS MgCellS) :=
        ⟨⟨instMutexGuardGpreS_MgCellS, instCellGpreS_MgCellS⟩⟩
      let instMG : MutexGuardGpreS MgCellS := (Classical.choice hMC).1
      let instC : CellGpreS MgCellS := (Classical.choice hMC).2
      let lp := mainSwapViaGuardsIntLP f_sem_svg
      ∀ [_instBase : LLBC.Iris.LLBCBaseGS .hasLC MgCellS] (γt : LLBC.ThreadId)
        (mid1 mid2 : Nat) (v1 v2 : Int),
        ⊢@{IProp MgCellS}
          mutex3Model mid1 (1 : _root_.Iris.Qp).half (.lit (.int v1), 0) -∗
          mutex3LockFlag mid1 (1 : _root_.Iris.Qp).half false -∗
          mutex3Model mid2 (1 : _root_.Iris.Qp).half (.lit (.int v2), 0) -∗
          mutex3LockFlag mid2 (1 : _root_.Iris.Qp).half false -∗
          wpWith (@mgCellMagicSpecs .hasLC MgCellS
            (lpNestedGS lp) (@PL.Iris.PLGS.invGS .hasLC MgCellS _) instMG instC γt)
            ⊤ iprop(False) (f_sem_svg [.adt "Mutex" (.nat mid1), .adt "Mutex" (.nat mid2)])
            (fun r => iprop(
              ⌜r.1 = .lit .unit⌝ ∗
              mutex3Model mid1 (1 : _root_.Iris.Qp).half (.lit (.int v2), 0) ∗
              mutex3LockFlag mid1 (1 : _root_.Iris.Qp).half false ∗
              mutex3Model mid2 (1 : _root_.Iris.Qp).half (.lit (.int v1), 0) ∗
              mutex3LockFlag mid2 (1 : _root_.Iris.Qp).half false))) :
    let lp := mainSwapViaGuardsIntLP f_sem_svg
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_swap_via_guards_int" [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (.int 10)]) := by
  let hMC : Nonempty (MutexGuardGpreS MgCellS × CellGpreS MgCellS) :=
    ⟨⟨instMutexGuardGpreS_MgCellS, instCellGpreS_MgCellS⟩⟩
  let instMG : MutexGuardGpreS MgCellS := (Classical.choice hMC).1
  let instC : CellGpreS MgCellS := (Classical.choice hMC).2
  refine adequate_of_twoFunLP_wp svgIntExterns swapViaGuardsIntSafeDecl mainSwapViaGuardsIntDecl 10
    f_sem_svg (mainSwapViaGuardsIntSem (mkTwoFunBaseFnEnv svgIntExterns "swap_via_guards" f_sem_svg))
    (mainSwapViaGuardsIntLP_nodup f_sem_svg) svgIntExterns_wf
    (fun fd hfd => by
      simp only [mkTwoFunLP, List.mem_cons, List.not_mem_nil, _root_.or_false] at hfd
      rcases hfd with rfl | rfl
      · exact swapViaGuardsIntSafeDecl_wf
      · decide)
    (by
      dsimp only [mainSwapViaGuardsIntLP, mkTwoFunLP, LinkedProgNested.findSig?,
        LinkedProgNested.allSigs, svgIntExterns, swapViaGuardsExternsOf, mgExternFunsOf]
      decide)
    rfl rfl rfl
    (by rw [mkTwoFunLP_fnEnv_eq_base (by decide)]; rfl)
    (mkTwoFunLP_fnEnv_main (by decide) (by decide))
    hbc_svg
    (borrowChecksSafeNested_of_flat_congr
      (fun _ _ => rfl)
      (fun fn hmem => by
        have hne : fn ≠ mainSwapViaGuardsIntDecl.name := by
          have hall : ∀ x ∈ (toSymbolicFunDecl mainSwapViaGuardsIntDecl).body.calledFuns,
              x = "mutex_new" ∨ x = "swap_via_guards" ∨ x = "mutex_into_inner" := by decide
          rcases hall fn hmem with rfl | rfl | rfl <;> decide
        exact mkTwoFunLP_fnEnv_eq_base hne)
      (mainSwapViaGuardsInt_borrowChecksSem (mkTwoFunBaseFnEnv svgIntExterns "swap_via_guards" f_sem_svg)))
    (fun {inst} ef hef => by
      letI : MutexGuardGpreS MgCellS := instMG
      letI : CellGpreS MgCellS := instC
      letI : LLBC.Iris.LLBCGS .hasLC MgCellS := lpNestedGS (mainSwapViaGuardsIntLP f_sem_svg)
      exact swapViaGuardsExternsOf_sound .int rfl rfl rfl rfl (fun _ => rfl)
        (fun _ h => h) (mainSwapViaGuardsIntLP_nodup f_sem_svg) dynMgCell_hasMutexGuardAdtEnv
        mgCellMagicSpecs_hasMutexGuardMagicSpecs ef hef)
    (fun {inst} γt => by
      letI : MutexGuardGpreS MgCellS := instMG
      letI : CellGpreS MgCellS := instC
      letI : LLBC.Iris.LLBCGS .hasLC MgCellS := lpNestedGS (mainSwapViaGuardsIntLP f_sem_svg)
      exact wp_main_swap_via_guards_int γt f_sem_svg (fun mid1 mid2 v1 v2 => hwp_svg γt mid1 mid2 v1 v2))

end MainSwapViaGuardsInt

/-! ## Section 8: Caller 7 — `main_swap_via_guards_cell` (returns `10`) -/

section MainSwapViaGuardsCell

noncomputable def mainSwapViaGuardsCellLP (f_sem_svg : LLBCSharp.FnSem SpecE) : LinkedProgNested SpecE :=
  mkTwoFunLP swapViaGuardsCellExterns swapViaGuardsCellIntSafeDecl (SafeFunDecl.ofDecl mainSwapViaGuardsCellDecl)
    f_sem_svg (mainSwapViaGuardsCellSem (mkTwoFunBaseFnEnv swapViaGuardsCellExterns "swap_via_guards" f_sem_svg))

private theorem mainSwapViaGuardsCellLP_nodup (f_sem_svg : LLBCSharp.FnSem SpecE) :
    ((mainSwapViaGuardsCellLP f_sem_svg).allSigs.map (·.name)).Nodup := by
  dsimp only [mainSwapViaGuardsCellLP, mkTwoFunLP, LinkedProgNested.allSigs, swapViaGuardsCellExterns,
    swapViaGuardsExternsOf, mgExternFunsOf, cellExternFunsInt]
  decide

private theorem wp_main_swap_via_guards_cell {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF] [CellGpreS GF]
    (γt : LLBC.ThreadId) (f_sem_svg : LLBCSharp.FnSem SpecE)
    (hwp_svg : ∀ (mid1 mid2 cid1 cid2 : Nat),
      ⊢@{IProp GF}
        mutex3Model mid1 (1 : _root_.Iris.Qp).half (.adt "Cell" (.nat cid1), 0) -∗
        mutex3LockFlag mid1 (1 : _root_.Iris.Qp).half false -∗
        mutex3Model mid2 (1 : _root_.Iris.Qp).half (.adt "Cell" (.nat cid2), 0) -∗
        mutex3LockFlag mid2 (1 : _root_.Iris.Qp).half false -∗
        wpWith (mgCellMagicSpecs (hlc := hlc) (GF := GF) γt) ⊤ iprop(False)
          (f_sem_svg [.adt "Mutex" (.nat mid1), .adt "Mutex" (.nat mid2)])
          (fun r => iprop(
            ⌜r.1 = .lit .unit⌝ ∗
            mutex3Model mid1 (1 : _root_.Iris.Qp).half (.adt "Cell" (.nat cid2), 0) ∗
            mutex3LockFlag mid1 (1 : _root_.Iris.Qp).half false ∗
            mutex3Model mid2 (1 : _root_.Iris.Qp).half (.adt "Cell" (.nat cid1), 0) ∗
            mutex3LockFlag mid2 (1 : _root_.Iris.Qp).half false))) :
    ⊢@{IProp GF}
      wp (mgCellMagicSpecs (hlc := hlc) (GF := GF) γt) ⊤
        (mainSwapViaGuardsCellSem (mkTwoFunBaseFnEnv swapViaGuardsCellExterns "swap_via_guards" f_sem_svg) [])
        (fun r => iprop(⌜r.1 = .lit (.int 10)⌝)) := by
  let hm := mgCellMagicSpecs_mutexGuardMagicSpecsIn (hlc := hlc) (GF := GF) γt
  let hc := mgCellMagicSpecs_cellMagicSpecsIn (hlc := hlc) (GF := GF) γt
  istart
  unfold LeanDev.ITree.Iris.wp
  unfold mainSwapViaGuardsCellSem
  conv => arg 2; arg 4; congr; · whnf
  dsimp only [Option.get]
  step_wp_itree
  -- 1. `cell_new(10)`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_cellNew_int_fSem hc 10 "cell_new")
  iintro %cid1 Hc1
  step_wp_itree
  -- 2. `cell_new(20)`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_cellNew_int_fSem hc 20 "cell_new")
  iintro %cid2 Hc2
  step_wp_itree
  -- 3. `mutex_new(c1)`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_mutex3New_cellInt_fSem hm cid1 "mutex_new")
  iintro %mid1 Hmod1 Hlf1
  step_wp_itree
  -- 4. `mutex_new(c2)`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_mutex3New_cellInt_fSem hm cid2 "mutex_new")
  iintro %mid2 Hmod2 Hlf2
  step_wp_itree
  -- 5. `swap_via_guards(r1, r2)`
  mg_wp_step_later
  mg_wp_bind
  ihave Hsvg := (hwp_svg mid1 mid2 cid1 cid2) $$ Hmod1 Hlf1 Hmod2 Hlf2
  iapply (wpWith_wand (MSpecs := mgCellMagicSpecs (hlc := hlc) (GF := GF) γt)
    (M := ⊤) (Φ_panic := iprop(False))) $$ [Hc1 Hc2] Hsvg
  iintro %res ⟨%hres, Hmod1', Hlf1', Hmod2', Hlf2'⟩
  rcases res with ⟨rv, bs⟩
  dsimp only at hres
  subst hres
  step_wp_itree
  -- 6. `mutex_into_inner(m1)` -> `cid2`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_mutex3IntoInner_cellInt_fSem hm mid1 cid2 "mutex_into_inner") $$ Hmod1' Hlf1'
  step_wp_itree
  -- 7. `mutex_into_inner(m2)` -> `cid1`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_mutex3IntoInner_cellInt_fSem hm mid2 cid1 "mutex_into_inner") $$ Hmod2' Hlf2'
  step_wp_itree
  -- 8. `cell_into_inner(c1_out)` -> `20`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_cellIntoInner_int_fSem hc cid2 20 "cell_into_inner") $$ Hc2
  step_wp_itree
  -- 9. `cell_into_inner(c2_out)` -> `10`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_cellIntoInner_int_fSem hc cid1 10 "cell_into_inner") $$ Hc1
  step_wp_itree

theorem mainSwapViaGuardsCell_adequate
    (f_sem_svg : LLBCSharp.FnSem SpecE)
    (hbc_svg :
      let lp := mainSwapViaGuardsCellLP f_sem_svg
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv
        swapViaGuardsCellIntSafeDecl.toSymbolicFunDecl f_sem_svg)
    (hwp_svg :
      let hMC : Nonempty (MutexGuardGpreS MgCellS × CellGpreS MgCellS) :=
        ⟨⟨instMutexGuardGpreS_MgCellS, instCellGpreS_MgCellS⟩⟩
      let instMG : MutexGuardGpreS MgCellS := (Classical.choice hMC).1
      let instC : CellGpreS MgCellS := (Classical.choice hMC).2
      let lp := mainSwapViaGuardsCellLP f_sem_svg
      ∀ [_instBase : LLBC.Iris.LLBCBaseGS .hasLC MgCellS] (γt : LLBC.ThreadId)
        (mid1 mid2 cid1 cid2 : Nat),
        ⊢@{IProp MgCellS}
          mutex3Model mid1 (1 : _root_.Iris.Qp).half (.adt "Cell" (.nat cid1), 0) -∗
          mutex3LockFlag mid1 (1 : _root_.Iris.Qp).half false -∗
          mutex3Model mid2 (1 : _root_.Iris.Qp).half (.adt "Cell" (.nat cid2), 0) -∗
          mutex3LockFlag mid2 (1 : _root_.Iris.Qp).half false -∗
          wpWith (@mgCellMagicSpecs .hasLC MgCellS
            (lpNestedGS lp) (@PL.Iris.PLGS.invGS .hasLC MgCellS _) instMG instC γt)
            ⊤ iprop(False) (f_sem_svg [.adt "Mutex" (.nat mid1), .adt "Mutex" (.nat mid2)])
            (fun r => iprop(
              ⌜r.1 = .lit .unit⌝ ∗
              mutex3Model mid1 (1 : _root_.Iris.Qp).half (.adt "Cell" (.nat cid2), 0) ∗
              mutex3LockFlag mid1 (1 : _root_.Iris.Qp).half false ∗
              mutex3Model mid2 (1 : _root_.Iris.Qp).half (.adt "Cell" (.nat cid1), 0) ∗
              mutex3LockFlag mid2 (1 : _root_.Iris.Qp).half false))) :
    let lp := mainSwapViaGuardsCellLP f_sem_svg
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_swap_via_guards_cell" [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (.int 10)]) := by
  let hMC : Nonempty (MutexGuardGpreS MgCellS × CellGpreS MgCellS) :=
    ⟨⟨instMutexGuardGpreS_MgCellS, instCellGpreS_MgCellS⟩⟩
  let instMG : MutexGuardGpreS MgCellS := (Classical.choice hMC).1
  let instC : CellGpreS MgCellS := (Classical.choice hMC).2
  refine adequate_of_twoFunLP_wp swapViaGuardsCellExterns swapViaGuardsCellIntSafeDecl
    mainSwapViaGuardsCellDecl 10 f_sem_svg
    (mainSwapViaGuardsCellSem (mkTwoFunBaseFnEnv swapViaGuardsCellExterns "swap_via_guards" f_sem_svg))
    (mainSwapViaGuardsCellLP_nodup f_sem_svg) swapViaGuardsCellExterns_wf
    (fun fd hfd => by
      simp only [mkTwoFunLP, List.mem_cons, List.not_mem_nil, _root_.or_false] at hfd
      rcases hfd with rfl | rfl
      · exact swapViaGuardsCellIntSafeDecl_wf
      · decide)
    (by
      dsimp only [mainSwapViaGuardsCellLP, mkTwoFunLP, LinkedProgNested.findSig?,
        LinkedProgNested.allSigs, swapViaGuardsCellExterns, swapViaGuardsExternsOf,
        mgExternFunsOf, cellExternFunsInt]
      decide)
    rfl rfl rfl
    (by rw [mkTwoFunLP_fnEnv_eq_base (by decide)]; rfl)
    (mkTwoFunLP_fnEnv_main (by decide) (by decide))
    hbc_svg
    (borrowChecksSafeNested_of_flat_congr
      (fun _ _ => rfl)
      (fun fn hmem => by
        have hne : fn ≠ mainSwapViaGuardsCellDecl.name := by
          have hall : ∀ x ∈ (toSymbolicFunDecl mainSwapViaGuardsCellDecl).body.calledFuns,
              x = "cell_new" ∨ x = "mutex_new" ∨ x = "swap_via_guards" ∨
              x = "mutex_into_inner" ∨ x = "cell_into_inner" := by decide
          rcases hall fn hmem with rfl | rfl | rfl | rfl | rfl <;> decide
        exact mkTwoFunLP_fnEnv_eq_base hne)
      (mainSwapViaGuardsCell_borrowChecksSem
        (mkTwoFunBaseFnEnv swapViaGuardsCellExterns "swap_via_guards" f_sem_svg)))
    (fun {inst} ef hef => by
      letI : MutexGuardGpreS MgCellS := instMG
      letI : CellGpreS MgCellS := instC
      letI : LLBC.Iris.LLBCGS .hasLC MgCellS := lpNestedGS (mainSwapViaGuardsCellLP f_sem_svg)
      exact swapViaGuardsCellExterns_sound rfl (mainSwapViaGuardsCellLP_nodup f_sem_svg)
        dynMgCell_hasMutexGuardAdtEnv dynMgCell_hasCellAdtEnv
        mgCellMagicSpecs_hasMutexGuardMagicSpecs mgCellMagicSpecs_hasCellMagicSpecs ef hef)
    (fun {inst} γt => by
      letI : MutexGuardGpreS MgCellS := instMG
      letI : CellGpreS MgCellS := instC
      letI : LLBC.Iris.LLBCGS .hasLC MgCellS := lpNestedGS (mainSwapViaGuardsCellLP f_sem_svg)
      exact wp_main_swap_via_guards_cell γt f_sem_svg (fun mid1 mid2 cid1 cid2 => hwp_svg γt mid1 mid2 cid1 cid2))

end MainSwapViaGuardsCell

/-! ## Section 9: Caller 8 — `main_swap_via_guards_mutex` (returns `10`) -/

section MainSwapViaGuardsMutex

noncomputable def mainSwapViaGuardsMutexLP (f_sem_svg : LLBCSharp.FnSem SpecE) : LinkedProgNested SpecE :=
  mkTwoFunLP swapViaGuardsMutexExterns swapViaGuardsMutexIntSafeDecl (SafeFunDecl.ofDecl mainSwapViaGuardsMutexDecl)
    f_sem_svg (mainSwapViaGuardsMutexSem (mkTwoFunBaseFnEnv swapViaGuardsMutexExterns "swap_via_guards" f_sem_svg))

private theorem mainSwapViaGuardsMutexLP_nodup (f_sem_svg : LLBCSharp.FnSem SpecE) :
    ((mainSwapViaGuardsMutexLP f_sem_svg).allSigs.map (·.name)).Nodup := by
  dsimp only [mainSwapViaGuardsMutexLP, mkTwoFunLP, LinkedProgNested.allSigs, swapViaGuardsMutexExterns,
    swapViaGuardsExternsOf, mgExternFunsOf]
  decide

private theorem wp_main_swap_via_guards_mutex {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF] [CellGpreS GF]
    (γt : LLBC.ThreadId) (f_sem_svg : LLBCSharp.FnSem SpecE)
    (hwp_svg : ∀ (mid1 mid2 in1 in2 : Nat),
      ⊢@{IProp GF}
        mutex3Model mid1 (1 : _root_.Iris.Qp).half (.adt "Mutex" (.nat in1), 0) -∗
        mutex3LockFlag mid1 (1 : _root_.Iris.Qp).half false -∗
        mutex3Model mid2 (1 : _root_.Iris.Qp).half (.adt "Mutex" (.nat in2), 0) -∗
        mutex3LockFlag mid2 (1 : _root_.Iris.Qp).half false -∗
        wpWith (mgCellMagicSpecs (hlc := hlc) (GF := GF) γt) ⊤ iprop(False)
          (f_sem_svg [.adt "Mutex" (.nat mid1), .adt "Mutex" (.nat mid2)])
          (fun r => iprop(
            ⌜r.1 = .lit .unit⌝ ∗
            mutex3Model mid1 (1 : _root_.Iris.Qp).half (.adt "Mutex" (.nat in2), 0) ∗
            mutex3LockFlag mid1 (1 : _root_.Iris.Qp).half false ∗
            mutex3Model mid2 (1 : _root_.Iris.Qp).half (.adt "Mutex" (.nat in1), 0) ∗
            mutex3LockFlag mid2 (1 : _root_.Iris.Qp).half false))) :
    ⊢@{IProp GF}
      wp (mgCellMagicSpecs (hlc := hlc) (GF := GF) γt) ⊤
        (mainSwapViaGuardsMutexSem (mkTwoFunBaseFnEnv swapViaGuardsMutexExterns "swap_via_guards" f_sem_svg) [])
        (fun r => iprop(⌜r.1 = .lit (.int 10)⌝)) := by
  let hm := mgCellMagicSpecs_mutexGuardMagicSpecsIn (hlc := hlc) (GF := GF) γt
  istart
  unfold LeanDev.ITree.Iris.wp
  unfold mainSwapViaGuardsMutexSem
  conv => arg 2; arg 4; congr; · whnf
  dsimp only [Option.get]
  step_wp_itree
  -- 1. `mutex_new_int(10)`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_mutex3New_int_fSem hm 10 "mutex_new_int")
  iintro %in1 Hin1 HlfIn1
  step_wp_itree
  -- 2. `mutex_new_int(20)`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_mutex3New_int_fSem hm 20 "mutex_new_int")
  iintro %in2 Hin2 HlfIn2
  step_wp_itree
  -- 3. `mutex_new(in1)`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_mutex3New_mutexInt_fSem hm in1 "mutex_new")
  iintro %mid1 Hmod1 Hlf1
  step_wp_itree
  -- 4. `mutex_new(in2)`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_mutex3New_mutexInt_fSem hm in2 "mutex_new")
  iintro %mid2 Hmod2 Hlf2
  step_wp_itree
  -- 5. `swap_via_guards(r1, r2)`
  mg_wp_step_later
  mg_wp_bind
  ihave Hsvg := (hwp_svg mid1 mid2 in1 in2) $$ Hmod1 Hlf1 Hmod2 Hlf2
  iapply (wpWith_wand (MSpecs := mgCellMagicSpecs (hlc := hlc) (GF := GF) γt)
    (M := ⊤) (Φ_panic := iprop(False))) $$ [Hin1 HlfIn1 Hin2 HlfIn2] Hsvg
  iintro %res ⟨%hres, Hmod1', Hlf1', Hmod2', Hlf2'⟩
  rcases res with ⟨rv, bs⟩
  dsimp only at hres
  subst hres
  step_wp_itree
  -- 6. `mutex_into_inner(m1)` -> `in2`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_mutex3IntoInner_mutexInt_fSem hm mid1 in2 "mutex_into_inner") $$ Hmod1' Hlf1'
  step_wp_itree
  -- 7. `mutex_into_inner(m2)` -> `in1`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_mutex3IntoInner_mutexInt_fSem hm mid2 in1 "mutex_into_inner") $$ Hmod2' Hlf2'
  step_wp_itree
  -- 8. `mutex_into_inner_int(in1_out)` -> `20`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_mutex3IntoInner_int_fSem hm in2 20 "mutex_into_inner_int") $$ Hin2 HlfIn2
  step_wp_itree
  -- 9. `mutex_into_inner_int(in2_out)` -> `10`
  mg_wp_step_later
  mg_wp_bind
  iapply (wp_mutex3IntoInner_int_fSem hm in1 10 "mutex_into_inner_int") $$ Hin1 HlfIn1
  step_wp_itree

theorem mainSwapViaGuardsMutex_adequate
    (f_sem_svg : LLBCSharp.FnSem SpecE)
    (hbc_svg :
      let lp := mainSwapViaGuardsMutexLP f_sem_svg
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv
        swapViaGuardsMutexIntSafeDecl.toSymbolicFunDecl f_sem_svg)
    (hwp_svg :
      let hMC : Nonempty (MutexGuardGpreS MgCellS × CellGpreS MgCellS) :=
        ⟨⟨instMutexGuardGpreS_MgCellS, instCellGpreS_MgCellS⟩⟩
      let instMG : MutexGuardGpreS MgCellS := (Classical.choice hMC).1
      let instC : CellGpreS MgCellS := (Classical.choice hMC).2
      let lp := mainSwapViaGuardsMutexLP f_sem_svg
      ∀ [_instBase : LLBC.Iris.LLBCBaseGS .hasLC MgCellS] (γt : LLBC.ThreadId)
        (mid1 mid2 in1 in2 : Nat),
        ⊢@{IProp MgCellS}
          mutex3Model mid1 (1 : _root_.Iris.Qp).half (.adt "Mutex" (.nat in1), 0) -∗
          mutex3LockFlag mid1 (1 : _root_.Iris.Qp).half false -∗
          mutex3Model mid2 (1 : _root_.Iris.Qp).half (.adt "Mutex" (.nat in2), 0) -∗
          mutex3LockFlag mid2 (1 : _root_.Iris.Qp).half false -∗
          wpWith (@mgCellMagicSpecs .hasLC MgCellS
            (lpNestedGS lp) (@PL.Iris.PLGS.invGS .hasLC MgCellS _) instMG instC γt)
            ⊤ iprop(False) (f_sem_svg [.adt "Mutex" (.nat mid1), .adt "Mutex" (.nat mid2)])
            (fun r => iprop(
              ⌜r.1 = .lit .unit⌝ ∗
              mutex3Model mid1 (1 : _root_.Iris.Qp).half (.adt "Mutex" (.nat in2), 0) ∗
              mutex3LockFlag mid1 (1 : _root_.Iris.Qp).half false ∗
              mutex3Model mid2 (1 : _root_.Iris.Qp).half (.adt "Mutex" (.nat in1), 0) ∗
              mutex3LockFlag mid2 (1 : _root_.Iris.Qp).half false))) :
    let lp := mainSwapViaGuardsMutexLP f_sem_svg
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_swap_via_guards_mutex" [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (.int 10)]) := by
  let hMC : Nonempty (MutexGuardGpreS MgCellS × CellGpreS MgCellS) :=
    ⟨⟨instMutexGuardGpreS_MgCellS, instCellGpreS_MgCellS⟩⟩
  let instMG : MutexGuardGpreS MgCellS := (Classical.choice hMC).1
  let instC : CellGpreS MgCellS := (Classical.choice hMC).2
  refine adequate_of_twoFunLP_wp swapViaGuardsMutexExterns swapViaGuardsMutexIntSafeDecl
    mainSwapViaGuardsMutexDecl 10 f_sem_svg
    (mainSwapViaGuardsMutexSem (mkTwoFunBaseFnEnv swapViaGuardsMutexExterns "swap_via_guards" f_sem_svg))
    (mainSwapViaGuardsMutexLP_nodup f_sem_svg) swapViaGuardsMutexExterns_wf
    (fun fd hfd => by
      simp only [mkTwoFunLP, List.mem_cons, List.not_mem_nil, _root_.or_false] at hfd
      rcases hfd with rfl | rfl
      · exact swapViaGuardsMutexIntSafeDecl_wf
      · decide)
    (by
      dsimp only [mainSwapViaGuardsMutexLP, mkTwoFunLP, LinkedProgNested.findSig?,
        LinkedProgNested.allSigs, swapViaGuardsMutexExterns, swapViaGuardsExternsOf,
        mgExternFunsOf]
      decide)
    rfl rfl rfl
    (by rw [mkTwoFunLP_fnEnv_eq_base (by decide)]; rfl)
    (mkTwoFunLP_fnEnv_main (by decide) (by decide))
    hbc_svg
    (borrowChecksSafeNested_of_flat_congr
      (fun _ _ => rfl)
      (fun fn hmem => by
        have hne : fn ≠ mainSwapViaGuardsMutexDecl.name := by
          have hall : ∀ x ∈ (toSymbolicFunDecl mainSwapViaGuardsMutexDecl).body.calledFuns,
              x = "mutex_new_int" ∨ x = "mutex_new" ∨ x = "swap_via_guards" ∨
              x = "mutex_into_inner" ∨ x = "mutex_into_inner_int" := by decide
          rcases hall fn hmem with rfl | rfl | rfl | rfl | rfl <;> decide
        exact mkTwoFunLP_fnEnv_eq_base hne)
      (mainSwapViaGuardsMutex_borrowChecksSem
        (mkTwoFunBaseFnEnv swapViaGuardsMutexExterns "swap_via_guards" f_sem_svg)))
    (fun {inst} ef hef => by
      letI : MutexGuardGpreS MgCellS := instMG
      letI : CellGpreS MgCellS := instC
      letI : LLBC.Iris.LLBCGS .hasLC MgCellS := lpNestedGS (mainSwapViaGuardsMutexLP f_sem_svg)
      exact swapViaGuardsMutexExterns_sound rfl (mainSwapViaGuardsMutexLP_nodup f_sem_svg)
        dynMgCell_hasMutexGuardAdtEnv mgCellMagicSpecs_hasMutexGuardMagicSpecs ef hef)
    (fun {inst} γt => by
      letI : MutexGuardGpreS MgCellS := instMG
      letI : CellGpreS MgCellS := instC
      letI : LLBC.Iris.LLBCGS .hasLC MgCellS := lpNestedGS (mainSwapViaGuardsMutexLP f_sem_svg)
      exact wp_main_swap_via_guards_mutex γt f_sem_svg (fun mid1 mid2 in1 in2 => hwp_svg γt mid1 mid2 in1 in2))

end MainSwapViaGuardsMutex

end LeanDev.LLBC.GenericSafeAdequacyMutex
