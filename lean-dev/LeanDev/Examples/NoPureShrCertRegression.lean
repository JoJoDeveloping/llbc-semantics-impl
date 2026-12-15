import LeanDev.Adequacy
import LeanDev.Examples.Lib.MutexGuardSound
import LeanDev.LinkedProgNestedAdequacy
import LeanDev.LLBCSharp.Generic.BorrowCheck

/-!
# `[P1 / S2]` `noPureShr` Certificate-Replay & `[P2 / S2]` `ValidTyInstGen` `outlivesRegions` Regressions

Comprehensive kernel-checked regression suite covering:
1. **`[P1 / S2]` `collectFinalSteps?` `noPureShr := !fd.isPureShrCallee` Certificate-Replay Regressions**:
   - `chooseImpureMutSymDecl` (`choose_impure_mut<'0>(b: bool, x: &'0 mut Int, y: &'0 mut Int) -> &'0 mut Int`
     with `pureShrOk := false`, `!fd.isPureShrCallee = true`): branch join creates a fresh abstraction
     `A_join` (`noPureShr = false`) merged into `A_0` (`noPureShr = true`); pre-fix `collectFinalSteps?`
     omitted `noPureShr := !fd.isPureShrCallee` on `A_sig` (`false`), which `true` can never reach.
   - `emptyRegionImpureSymDecl` (`empty_region_impure<'0>(x: Int) -> Int` with `pureShrOk := false`
     and `endEmptyRegionAtRetPolicy`): at `.ret`, empty `A_0` ends (`ReorgStep.endAbs 0`) and is
     reconstructed via `.pushEmptyAbs 0 [0]` (`noPureShr = false`), forcing `collectFinalSteps?` to
     emit explicit `.absTaintNoPureShr 0` inside `finals` so `synthesizeFunSemWithCertITree?` succeeds
     (and fails with `none` when `.absTaintNoPureShr` is stripped, matching pre-fix `collectFinalSteps?`).
   - Closed `.NotStuck` `PL` adequacy `main_no_pure_shr_cert_adequate` returning `142`.
2. **Second `[P1 / S2]` Regression — Region-Parameterized `add_via_mutex<'0>` Calling `emitBack = true`
   `Mutex<Int>` (`main_mutex_impure_region_adequate`, returning `52`)**:
   - Verifies certified replay (`extractSynthCerts?` + `synthesizeFunSemWithCertITree?`) on both
     `addViaMutexImpureSymDecl` (`pureShrOk := false`) and `addViaMutexSafeDecl.toSymbolicFunDecl`,
     plus closed `.NotStuck` `PL` adequacy returning `52`.
3. **`[P2 / S2]` `ValidTyInstGen` `tp.outlivesRegions` (`T : 'a`) Kernel Regression Theorems**:
   - `bad_wrap_outlives_rejected` and `good_wrap_static_accepted`.
-/

namespace LeanDev.LLBC.NoPureShrCertRegression

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.IrisWP
open LeanDev.LLBC.UnsafeCellLib
open LeanDev.LLBC.MutexGuardLib
open LeanDev.UnsafeAutomation
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 1: `[P1 / S2]` `pureShrOk := false` Certificate-Replay Regressions & `142` Adequacy -/

def CIM_B   : TypedVar := Var.of "b" .bool
def CIM_X   : TypedVar := Var.of "x" (.refMut 0 .int)
def CIM_Y   : TypedVar := Var.of "y" (.refMut 0 .int)
def CIM_R   : TypedVar := Var.of "r" (.refMut 0 .int)
def CIM_RET : TypedVar := Var.of "ret" (.refMut 0 .int)

def chooseImpureMutDecl : LLBC.FunDecl :=
  { name := "choose_impure_mut"
    regions := [0]
    params := [CIM_B.decl, CIM_X.decl, CIM_Y.decl]
    locals := [CIM_R.decl]
    retVar := CIM_RET
    retTy := .refMut 0 .int
    body := seq [
      ifthen CIM_B.copied
        (CIM_R.assign_to CIM_X.moved)
        (CIM_R.assign_to CIM_Y.moved),
      CIM_RET.assign_to CIM_R.moved,
      ret
    ] }

def chooseImpureMutSafeDecl : LLBCSharp.SafeFunDecl :=
  LLBCSharp.SafeFunDecl.ofDecl chooseImpureMutDecl

/-- Flat Stage 1a symbolic declaration for `choose_impure_mut<'0>` with `pureShrOk := false`
    (`!isPureShrCallee = true`), directly exercising `noPureShr := !fd.isPureShrCallee` in
    `finalFlatStateAuto?` / `collectFinalSteps?`. -/
def chooseImpureMutSymDecl : LLBCSharp.FunDecl :=
  { chooseImpureMutSafeDecl.toSymbolicFunDecl with pureShrOk := false }

theorem chooseImpureMutSymDecl_not_isPureShrCallee :
    chooseImpureMutSymDecl.isPureShrCallee = false := rfl

def chooseImpureMutCerts? :
    Option (List (List Nat × LLBCSharp.JoinCert) ×
      List (Option (List LLBCSharp.StateRelStep))) :=
  LLBCSharp.extractSynthCerts? (E := EmptyE) (fun _ _ => none)
    [chooseImpureMutSymDecl] (fun _ => none) chooseImpureMutSymDecl

theorem chooseImpureMut_extractCerts_isSome :
    chooseImpureMutCerts?.isSome = true := by decide

/-- Certificate-replay regression for `chooseImpureMutSymDecl` (`pureShrOk := false`):
    `extractSynthCerts?` produces `some (joins, finals)` and replaying `(joins, finals)` through
    `synthesizeFunSemWithCertITree?` succeeds (`isSome = true`). -/
theorem chooseImpureMut_cert_replay_ok :
    chooseImpureMutCerts?.isSome = true ∧
    (chooseImpureMutCerts?.bind fun (joins, finals) =>
      LLBCSharp.synthesizeFunSemWithCertITree? (E := EmptyE) joins finals
        (fun _ _ => none) [chooseImpureMutSymDecl] (fun _ => none)
        chooseImpureMutSymDecl).isSome = true := by
  decide

theorem chooseImpureMutSymDecl_borrowChecksSem :
    ∃ fnSem : LLBCSharp.FnSem EmptyE,
      LLBCSharp.BorrowChecksSem [chooseImpureMutSymDecl] (fun _ => none)
        chooseImpureMutSymDecl fnSem := by
  have h := chooseImpureMut_cert_replay_ok.2
  cases hc : chooseImpureMutCerts? with
  | none => simp [hc] at h
  | some jf =>
    simp only [hc, Option.bind_some] at h
    exact ⟨_, LLBCSharp.borrowChecksSem_of_synthesizeFunSemWithCertITree?
      (Option.some_get h).symm⟩

/-! ### Explicit `.absTaintNoPureShr` in `finals` (`emptyRegionImpureSymDecl`, `pureShrOk := false`) -/

def ERI_X   : TypedVar := Var.of "x" .int
def ERI_RET : TypedVar := Var.of "ret" .int

def emptyRegionImpureDecl : LLBC.FunDecl :=
  { name := "empty_region_impure"
    regions := [0]
    params := [ERI_X.decl]
    locals := []
    retVar := ERI_RET
    retTy := .int
    body := seq [
      ERI_RET.assign_to (ERI_X.copied.add (i 1)),
      ret
    ] }

/-- Flat `regions := [0]`, `pureShrOk := false` symbolic declaration whose empty signature
    abstraction `A_0` is ended before `.ret` via `endEmptyRegionAtRetPolicy`, forcing
    `collectFinalSteps?` to reconstruct `A_0` via `.pushEmptyAbs 0 [0]` (`noPureShr = false`)
    followed by explicit `.absTaintNoPureShr 0` to match `finalFlatStateAuto?` (`noPureShr = true`). -/
def emptyRegionImpureSymDecl : LLBCSharp.FunDecl :=
  { LLBCSharp.toSymbolicFunDecl emptyRegionImpureDecl with pureShrOk := false }

def endEmptyRegionAtRetPolicy (Ω : LLBCSharp.State) (s : LLBCSharp.Stmt) :
    Option (List LLBCSharp.ReorgStep) :=
  match s with
  | .ret => if Ω.hasAbsId 0 then some [.endAbs 0] else none
  | _ => none

def isAbsTaintNoPureShrStep : LLBCSharp.StateRelStep → Bool
  | .absTaintNoPureShr _ => true
  | _ => false

def finalsContainAbsTaintNoPureShr
    (finals : List (Option (List LLBCSharp.StateRelStep))) : Bool :=
  finals.any fun st? =>
    match st? with
    | some steps => steps.any isAbsTaintNoPureShrStep
    | none => false

def stripAbsTaintNoPureShr
    (finals : List (Option (List LLBCSharp.StateRelStep))) :
    List (Option (List LLBCSharp.StateRelStep)) :=
  finals.map (Option.map (List.filter fun s => !isAbsTaintNoPureShrStep s))

def emptyRegionImpureCerts? :
    Option (List (List Nat × LLBCSharp.JoinCert) ×
      List (Option (List LLBCSharp.StateRelStep))) :=
  LLBCSharp.extractSynthCerts? (E := EmptyE) endEmptyRegionAtRetPolicy
    [emptyRegionImpureSymDecl] (fun _ => none) emptyRegionImpureSymDecl

/-- Explicit `.absTaintNoPureShr`-in-`finals` certificate-replay regression:
    1. `extractSynthCerts?` produces `some (joins, finals)` on `emptyRegionImpureSymDecl` (`pureShrOk := false`),
    2. `finals` explicitly contains `.absTaintNoPureShr`,
    3. replaying `(joins, finals)` through `synthesizeFunSemWithCertITree?` succeeds (`isSome = true`), and
    4. stripping `.absTaintNoPureShr` from `finals` (matching pre-fix `collectFinalSteps?`, which targeted
       `noPureShr = false` and therefore omitted `.absTaintNoPureShr`) fails (`isNone = true`). -/
theorem emptyRegionImpure_cert_replay_ok :
    ∃ joins finals,
      emptyRegionImpureCerts? = some (joins, finals) ∧
      finalsContainAbsTaintNoPureShr finals = true ∧
      (LLBCSharp.synthesizeFunSemWithCertITree? (E := EmptyE) joins finals
        endEmptyRegionAtRetPolicy [emptyRegionImpureSymDecl] (fun _ => none)
        emptyRegionImpureSymDecl).isSome = true ∧
      (LLBCSharp.synthesizeFunSemWithCertITree? (E := EmptyE) joins
        (stripAbsTaintNoPureShr finals)
        endEmptyRegionAtRetPolicy [emptyRegionImpureSymDecl] (fun _ => none)
        emptyRegionImpureSymDecl).isNone = true := by
  have h :
      (match emptyRegionImpureCerts? with
       | some (joins, finals) =>
         finalsContainAbsTaintNoPureShr finals &&
         (LLBCSharp.synthesizeFunSemWithCertITree? (E := EmptyE) joins finals
           endEmptyRegionAtRetPolicy [emptyRegionImpureSymDecl] (fun _ => none)
           emptyRegionImpureSymDecl).isSome &&
         (LLBCSharp.synthesizeFunSemWithCertITree? (E := EmptyE) joins
           (stripAbsTaintNoPureShr finals)
           endEmptyRegionAtRetPolicy [emptyRegionImpureSymDecl] (fun _ => none)
           emptyRegionImpureSymDecl).isNone
       | none => false) = true := by decide
  cases hc : emptyRegionImpureCerts? with
  | none => simp [hc] at h
  | some jf =>
    rcases jf with ⟨joins, finals⟩
    simp only [hc, Bool.and_eq_true] at h
    exact ⟨joins, finals, rfl, h.1.1, h.1.2, h.2⟩

theorem emptyRegionImpureSymDecl_borrowChecksSem :
    ∃ fnSem : LLBCSharp.FnSem EmptyE,
      LLBCSharp.BorrowChecksSem [emptyRegionImpureSymDecl] (fun _ => none)
        emptyRegionImpureSymDecl fnSem := by
  obtain ⟨joins, finals, _, _, hsome, _⟩ := emptyRegionImpure_cert_replay_ok
  exact ⟨_, LLBCSharp.borrowChecksSem_of_synthesizeFunSemWithCertITree?
    (Option.some_get hsome).symm⟩

/-! ### Closed Caller `main_no_pure_shr_cert` & `.NotStuck` `PL` Adequacy (`142`) -/

def MN_A    : TypedVar := Var.of "a" .int
def MN_BVAL : TypedVar := Var.of "b_val" .int
def MN_PA1  : TypedVar := Var.of "pa1" (.refMut 0 .int)
def MN_PB1  : TypedVar := Var.of "pb1" (.refMut 0 .int)
def MN_R1   : TypedVar := Var.of "r1" (.refMut 0 .int)
def MN_PA2  : TypedVar := Var.of "pa2" (.refMut 1 .int)
def MN_PB2  : TypedVar := Var.of "pb2" (.refMut 1 .int)
def MN_R2   : TypedVar := Var.of "r2" (.refMut 1 .int)
def MN_C1   : TypedVar := Var.of "c1" .bool
def MN_C2   : TypedVar := Var.of "c2" .bool
def MN_RET  : TypedVar := Var.of "ret" .int

def mainNoPureShrCertDecl : LLBC.FunDecl :=
  { name := "main_no_pure_shr_cert"
    regions := []
    params := []
    locals := [MN_A.decl, MN_BVAL.decl, MN_PA1.decl, MN_PB1.decl, MN_R1.decl,
               MN_PA2.decl, MN_PB2.decl, MN_R2.decl, MN_C1.decl, MN_C2.decl]
    retVar := MN_RET
    retTy := .int
    body := seq [
      MN_A.assign_to (i 10),
      MN_BVAL.assign_to (i 20),
      MN_PA1.assign_to (MN_A.borrowed Mut),
      MN_PB1.assign_to (MN_BVAL.borrowed Mut),
      call MN_R1 "choose_impure_mut" [b true, MN_PA1.moved, MN_PB1.moved],
      MN_R1.toPlace.deref.assign_to (i 100),
      MN_PA2.assign_to (MN_A.borrowed Mut),
      MN_PB2.assign_to (MN_BVAL.borrowed Mut),
      call MN_R2 "choose_impure_mut" [b false, MN_PA2.moved, MN_PB2.moved],
      MN_R2.toPlace.deref.assign_to (i 42),
      MN_C1.assign_to (MN_A.copied.eq (i 100)),
      assert_ MN_C1.copied,
      MN_C2.assign_to (MN_BVAL.copied.eq (i 42)),
      assert_ MN_C2.copied,
      MN_RET.assign_to (MN_A.copied.add MN_BVAL.copied),
      ret
    ] }

def noPureShrCertSafeProg : LLBCSharp.SafeProg :=
  [chooseImpureMutSafeDecl, LLBCSharp.SafeFunDecl.ofDecl mainNoPureShrCertDecl]

#compile_llbc_prog noPureShrCertSafeProg

def noPureShrCertLinkedProg : LinkedProgNested EmptyE :=
  { externFuns := []
    safeFuns := noPureShrCertSafeProg
    safeFnEnv := noPureShrCertSafeProg_fnEnv }

theorem wp_choose_impure_mut {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (c : Bool) (x y : Int) :
    ⊢@{IProp GF} wpPure ⊤ (choose_impure_mut (c, x, y)) (fun r =>
      iprop(⌜r.1 = if c then x else y⌝ ∗
        ∀ z : Int, wpPure ⊤ (r.2 z) (fun r' =>
          iprop(⌜r' = (if c then z else x, if c then y else z)⌝)))) := by
  dsimp only [choose_impure_mut]
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    erw [wpPure_ret]
    imodintro
    isplitl []
    · ipureintro; rfl
    · iintro %z; erw [wpPure_ret]; wp_pures
  · simp only [↓reduceIte]
    erw [wpPure_ret]
    imodintro
    isplitl []
    · ipureintro; rfl
    · iintro %z; erw [wpPure_ret]; wp_pures

theorem wp_main_no_pure_shr_cert {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main_no_pure_shr_cert ()) (fun r => iprop(⌜r = (142 : Int)⌝)) := by
  dsimp only [main_no_pure_shr_cert, choose_impure_mut]
  wp_step_later
  simp only [↓reduceIte]
  erw [LeanDev.ITree.bind_ret, LeanDev.ITree.bind_ret]
  wp_step_later
  simp only [Bool.false_eq_true, ↓reduceIte]
  erw [LeanDev.ITree.bind_ret, LeanDev.ITree.bind_ret]
  wp_pures
  simp only [↓reduceIte]
  erw [wpPure_ret]
  imodintro; ipureintro; rfl

/-- Closed end-to-end Iris `.NotStuck` `PL` adequacy for `main_no_pure_shr_cert` (`142`). -/
theorem main_no_pure_shr_cert_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_no_pure_shr_cert" [])
      (initPLProgRtState noPureShrCertLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 142)]) :=
  pl_adequate_int_of_itree_wp (prog := [chooseImpureMutDecl, mainNoPureShrCertDecl])
    (fd := mainNoPureShrCertDecl) 142 main_no_pure_shr_cert
    noPureShrCertSafeProg_borrow_checks
    (by simp) ⟨_, noPureShrCertSafeProg_fnEnv_main_no_pure_shr_cert, rfl⟩
    (fun {_} => wp_main_no_pure_shr_cert)

/-! ## Section 2: Region-Parameterized `add_via_mutex<'0>` Calling `emitBack = true` `Mutex<Int>` -/

def AVM_M     : TypedVar := Var.of "m" (.ref 0 (.adt (mutexSpec .int)))
def AVM_DELTA : TypedVar := Var.of "delta" (.ref 0 .int)
def AVM_G     : TypedVar := Var.of "g" (.adt (mutexGuardSpec 0 .int))
def AVM_RG    : TypedVar := Var.of "rg" (.refMut 1 (.adt (mutexGuardSpec 0 .int)))
def AVM_P     : TypedVar := Var.of "p" (.refMut 1 .int)
def AVM_V     : TypedVar := Var.of "v" .int
def AVM_U     : TypedVar := Var.of "u" .unit
def AVM_RET   : TypedVar := Var.of "ret" .int

def addViaMutexDecl : LLBC.FunDecl :=
  { name := "add_via_mutex"
    regions := [0]
    params := [AVM_M.decl, AVM_DELTA.decl]
    locals := [AVM_G.decl, AVM_RG.decl, AVM_P.decl, AVM_V.decl, AVM_U.decl]
    retVar := AVM_RET
    retTy := .int
    body := seq [
      call AVM_G "mutex_lock" [AVM_M.moved],
      AVM_RG.assign_to (AVM_G.borrowed Mut),
      call AVM_P "guard_deref_mut" [AVM_RG.moved],
      (AVM_P.toPlace.deref).assign_to
        (AVM_P.toPlace.deref.copied.add AVM_DELTA.toPlace.deref.copied),
      AVM_V.assign_to AVM_P.toPlace.deref.copied,
      call AVM_U "guard_drop" [AVM_G.moved],
      AVM_RET.assign_to AVM_V.copied,
      ret
    ] }

def addViaMutexSafeDecl : LLBCSharp.SafeFunDecl :=
  LLBCSharp.SafeFunDecl.ofDecl addViaMutexDecl

/-- Symbolic declaration of `add_via_mutex<'0>` with `pureShrOk := false` (`!isPureShrCallee = true`). -/
def addViaMutexImpureSymDecl : LLBCSharp.FunDecl :=
  { addViaMutexSafeDecl.toSymbolicFunDecl with pureShrOk := false }

def MM_M    : TypedVar := Var.of "m" (.adt (mutexSpec .int))
def MM_D1   : TypedVar := Var.of "d1" .int
def MM_D2   : TypedVar := Var.of "d2" .int
def MM_RM1  : TypedVar := Var.of "rm1" (.ref 0 (.adt (mutexSpec .int)))
def MM_RD1  : TypedVar := Var.of "rd1" (.ref 0 .int)
def MM_V1   : TypedVar := Var.of "v1" .int
def MM_RM2  : TypedVar := Var.of "rm2" (.ref 1 (.adt (mutexSpec .int)))
def MM_RD2  : TypedVar := Var.of "rd2" (.ref 1 .int)
def MM_V2   : TypedVar := Var.of "v2" .int
def MM_C1   : TypedVar := Var.of "c1" .bool
def MM_FIN  : TypedVar := Var.of "final" .int
def MM_C2   : TypedVar := Var.of "c2" .bool
def MM_RET  : TypedVar := Var.of "ret" .int

def mainMutexImpureRegionDecl : LLBC.FunDecl :=
  { name := "main_mutex_impure_region"
    regions := []
    params := []
    locals := [MM_M.decl, MM_D1.decl, MM_D2.decl, MM_RM1.decl, MM_RD1.decl, MM_V1.decl,
               MM_RM2.decl, MM_RD2.decl, MM_V2.decl, MM_C1.decl, MM_FIN.decl, MM_C2.decl]
    retVar := MM_RET
    retTy := .int
    body := seq [
      call MM_M "mutex_new" [i 10],
      MM_D1.assign_to (i 15),
      MM_D2.assign_to (i 27),
      MM_RM1.assign_to (MM_M.borrowed Shr),
      MM_RD1.assign_to (MM_D1.borrowed Shr),
      call MM_V1 "add_via_mutex" [MM_RM1.moved, MM_RD1.moved],
      MM_RM2.assign_to (MM_M.borrowed Shr),
      MM_RD2.assign_to (MM_D2.borrowed Shr),
      call MM_V2 "add_via_mutex" [MM_RM2.moved, MM_RD2.moved],
      MM_C1.assign_to (MM_V1.copied.eq (i 25)),
      assert_ MM_C1.copied,
      call MM_FIN "mutex_into_inner" [MM_M.moved],
      MM_C2.assign_to (MM_FIN.copied.eq (i 52)),
      assert_ MM_C2.copied,
      MM_RET.assign_to MM_V2.copied,
      ret
    ] }

def mutexImpureSymProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg [addViaMutexDecl, mainMutexImpureRegionDecl] ++
    mgExternFuns.map (·.sig.toSymbolicStub)

def mutexImpureFlaggedSymProg : LLBCSharp.Prog :=
  [addViaMutexImpureSymDecl, LLBCSharp.toSymbolicFunDecl mainMutexImpureRegionDecl] ++
    mgExternFuns.map (·.sig.toSymbolicStub)

/-- Certified replay (`extractSynthCerts?` + `synthesizeFunSemWithCertITree?`) succeeds on
    `addViaMutexImpureSymDecl` (`pureShrOk := false`)! -/
theorem addViaMutexImpure_cert_replay_ok :
    (LLBCSharp.extractSynthCerts? (E := SpecE) (fun _ _ => none)
      mutexImpureFlaggedSymProg mgExternFnEnv addViaMutexImpureSymDecl).isSome = true ∧
    ((LLBCSharp.extractSynthCerts? (E := SpecE) (fun _ _ => none)
      mutexImpureFlaggedSymProg mgExternFnEnv addViaMutexImpureSymDecl).bind fun (joins, finals) =>
      LLBCSharp.synthesizeFunSemWithCertITree? (E := SpecE) joins finals
        (fun _ _ => none) mutexImpureFlaggedSymProg mgExternFnEnv
        addViaMutexImpureSymDecl).isSome = true :=
  ⟨rfl, rfl⟩

theorem addViaMutexImpure_borrowChecksSem :
    ∃ fnSem : LLBCSharp.FnSem SpecE,
      LLBCSharp.BorrowChecksSem mutexImpureFlaggedSymProg mgExternFnEnv
        addViaMutexImpureSymDecl fnSem := by
  have h := addViaMutexImpure_cert_replay_ok.2
  cases hc : LLBCSharp.extractSynthCerts? (E := SpecE) (fun _ _ => none)
      mutexImpureFlaggedSymProg mgExternFnEnv addViaMutexImpureSymDecl with
  | none => simp [hc] at h
  | some jf =>
    simp only [hc, Option.bind_some] at h
    exact ⟨_, LLBCSharp.borrowChecksSem_of_synthesizeFunSemWithCertITree?
      (Option.some_get h).symm⟩

/-- Certified replay (`extractSynthCerts?` + `synthesizeFunSemWithCertITree?`) also succeeds on
    `addViaMutexSafeDecl.toSymbolicFunDecl`. -/
theorem addViaMutexSafe_cert_replay_ok :
    (LLBCSharp.extractSynthCerts? (E := SpecE) (fun _ _ => none)
      mutexImpureSymProg mgExternFnEnv addViaMutexSafeDecl.toSymbolicFunDecl).isSome = true ∧
    ((LLBCSharp.extractSynthCerts? (E := SpecE) (fun _ _ => none)
      mutexImpureSymProg mgExternFnEnv addViaMutexSafeDecl.toSymbolicFunDecl).bind
      fun (joins, finals) =>
        LLBCSharp.synthesizeFunSemWithCertITree? (E := SpecE) joins finals
          (fun _ _ => none) mutexImpureSymProg mgExternFnEnv
          addViaMutexSafeDecl.toSymbolicFunDecl).isSome = true :=
  ⟨rfl, rfl⟩

#compile_llbc (eff := SpecE)
  (fnEnv := mgExternFnEnv)
  mutexImpureSymProg
  addViaMutexSafeDecl.toSymbolicFunDecl

noncomputable def mutexImpureClientFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [ ("add_via_mutex",
        LLBCSharp.wrapFnToSem addViaMutexSafeDecl.toSymbolicFunDecl add_via_mutex) ]
    mgExternFnEnv

#compile_llbc (eff := SpecE)
  (fnEnv := mutexImpureClientFnEnv)
  mutexImpureSymProg
  (LLBCSharp.toSymbolicFunDecl mainMutexImpureRegionDecl)

abbrev mutexImpureSafeProg : LLBCSharp.SafeProg :=
  [addViaMutexSafeDecl, LLBCSharp.SafeFunDecl.ofDecl mainMutexImpureRegionDecl]

noncomputable def mutexImpureLinkedProg : LinkedProgNested SpecE :=
  { externFuns := mgExternFuns
    safeFuns := mutexImpureSafeProg
    safeFnEnv := LLBCSharp.buildFnEnv
      [ ("add_via_mutex",
          LLBCSharp.wrapFnToSem addViaMutexSafeDecl.toSymbolicFunDecl add_via_mutex),
        ("main_mutex_impure_region",
          LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainMutexImpureRegionDecl)
            main_mutex_impure_region) ]
      fun _ => none
    adtEnv := fun {_ _ _} => dynMutexGuardAdtEnv
    adtEnv_wf := fun {_ _ _} => dynMutexGuardAdtEnv_wf }

theorem add_via_mutex_borrowChecksSem :
    LLBCSharp.BorrowChecksSem mutexImpureLinkedProg.toSymbolicProg mutexImpureLinkedProg.fnEnv
      addViaMutexSafeDecl.toSymbolicFunDecl
      (LLBCSharp.wrapFnToSem addViaMutexSafeDecl.toSymbolicFunDecl add_via_mutex) := by
  prove_borrow_checks add_via_mutex_borrow_checks

theorem main_mutex_impure_region_borrowChecksSem :
    LLBCSharp.BorrowChecksSem mutexImpureLinkedProg.toSymbolicProg mutexImpureLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl mainMutexImpureRegionDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainMutexImpureRegionDecl)
        main_mutex_impure_region) := by
  prove_borrow_checks main_mutex_impure_region_borrow_checks

private theorem wp_main_mutex_impure_region {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF] (γt : LLBC.ThreadId) :
    ⊢@{IProp GF} wp (mutexGuardAllMagicSpecs (hlc := hlc) (GF := GF) γt) ⊤
      (main_mutex_impure_region ()) (fun r => iprop(⌜r = (52 : Int)⌝)) := by
  let hm := mutexGuardMagicSpecsIn_self (hlc := hlc) (GF := GF) γt
  have hdt_int : ∀ z : Int, LLBCSharp.DataValHasTy (LLBCSharp.toDataVal (toSymbolicTy .int) z)
      (LLBCSharp.eraseTyData (toSymbolicTy .int)) := dataValHasTy_toDataVal_int
  unfold LeanDev.ITree.Iris.wp
  dsimp only [main_mutex_impure_region]
  -- 1. `mutex_new(10)`
  itree_steps
  iapply wpWith_bind
  wp_apply (wp_mutex3_new_trigger hm .int (show eraseTy (toSymbolicTy .int) from (10 : Int))) $$ %(hdt_int 10)
  iintro %mid ⟨Hmod10, Hlf10⟩
  -- 2. `v1 = add_via_mutex(&m, &d1)` (`10 + 15 = 25`)
  itree_steps
  rw [← ITree.bind_assoc]; iapply wpWith_bind
  have h1 := wp_mutex3_lock_trigger (hlc := hlc) (GF := GF) hm (M := ⊤) (Φ_panic := iprop(False))
    .int rfl mid (show eraseTy (toSymbolicTy .int) from (10 : Int))
  dsimp only [mutex3LockCore, SpecE.call] at h1
  ihave H1 := h1 $$ %(hdt_int 10) Hmod10 Hlf10
  iapply (wpWith_wand (MSpecs := mutexGuardAllMagicSpecs γt) (M := ⊤)) $$ [] H1
  iintro %p1 ⟨%hp1, Hmg1, Htok1, Hlf1⟩
  rcases p1 with ⟨mid1, mgid1⟩
  dsimp only at hp1; subst hp1
  itree_steps
  iapply wpWith_bind
  have hme1 := wp_guard_mut_enter_trigger (hlc := hlc) (GF := GF) hm (M := ⊤) (Φ_panic := iprop(False))
    .int mid1 mgid1 (LLBCSharp.toDataVal (toSymbolicTy .int) (10 : Int))
  dsimp only [SpecE.call] at hme1
  ihave Hme1 := hme1 $$ Hmg1
  iapply (wpWith_wand (MSpecs := mutexGuardAllMagicSpecs γt) (M := ⊤)) $$ [Htok1 Hlf1] Hme1
  iintro %z1 %hz1
  have hz1_val : dataToEraseTy (toSymbolicTy .int) z1 = (10 : Int) := int_eq_of_toDataValD_eq hz1
  have hsum1 : @HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd)
      (dataToEraseTy (toSymbolicTy .int) z1) (15 : Int) = (25 : Int) := by
    rw [hz1_val]; rfl
  have hdv1 : toDataValD (eraseTyData (toSymbolicTy .int)) (25 : Int) =
      LLBCSharp.toDataVal (toSymbolicTy .int) (25 : Int) := rfl
  rw [hsum1, hdv1]; iapply wpWith_bind
  have hmx1 := wp_guard_mut_exit_trigger (hlc := hlc) (GF := GF) hm (M := ⊤) (Φ_panic := iprop(False))
    mid1 mgid1 (LLBCSharp.toDataVal (toSymbolicTy .int) (25 : Int))
  dsimp only [SpecE.call] at hmx1
  ihave Hmx1 := hmx1
  iapply (wpWith_wand (MSpecs := mutexGuardAllMagicSpecs γt) (M := ⊤)) $$ [Htok1 Hlf1] Hmx1
  iintro %_ Hmg1'
  itree_steps
  rw [← ITree.bind_assoc]; iapply wpWith_bind
  have hdrop1 := wp_guard_drop_trigger (hlc := hlc) (GF := GF) hm (M := ⊤) (Φ_panic := iprop(False))
    .int mid1 mgid1 (show eraseTy (toSymbolicTy .int) from (25 : Int))
  dsimp only [guardDropCore, SpecE.call] at hdrop1
  ihave Hdrop1 := hdrop1 $$ %(hdt_int 25) Hmg1' Htok1 Hlf1
  iapply (wpWith_wand (MSpecs := mutexGuardAllMagicSpecs γt) (M := ⊤)) $$ [] Hdrop1
  iintro %_ ⟨Hmod25, Hlf25⟩
  -- 3. `v2 = add_via_mutex(&m, &d2)` (`25 + 27 = 52`)
  itree_steps
  rw [← ITree.bind_assoc]; iapply wpWith_bind
  have h2 := wp_mutex3_lock_trigger (hlc := hlc) (GF := GF) hm (M := ⊤) (Φ_panic := iprop(False))
    .int rfl mid1 (show eraseTy (toSymbolicTy .int) from (25 : Int))
  dsimp only [mutex3LockCore, SpecE.call] at h2
  ihave H2 := h2 $$ %(hdt_int 25) Hmod25 Hlf25
  iapply (wpWith_wand (MSpecs := mutexGuardAllMagicSpecs γt) (M := ⊤)) $$ [] H2
  iintro %p2 ⟨%hp2, Hmg2, Htok2, Hlf2⟩
  rcases p2 with ⟨mid2, mgid2⟩
  dsimp only at hp2; subst hp2
  itree_steps
  iapply wpWith_bind
  have hme2 := wp_guard_mut_enter_trigger (hlc := hlc) (GF := GF) hm (M := ⊤) (Φ_panic := iprop(False))
    .int mid2 mgid2 (LLBCSharp.toDataVal (toSymbolicTy .int) (25 : Int))
  dsimp only [SpecE.call] at hme2
  ihave Hme2 := hme2 $$ Hmg2
  iapply (wpWith_wand (MSpecs := mutexGuardAllMagicSpecs γt) (M := ⊤)) $$ [Htok2 Hlf2] Hme2
  iintro %z2 %hz2
  have hz2_val : dataToEraseTy (toSymbolicTy .int) z2 = (25 : Int) := int_eq_of_toDataValD_eq hz2
  have hsum2 : @HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd)
      (dataToEraseTy (toSymbolicTy .int) z2) (27 : Int) = (52 : Int) := by
    rw [hz2_val]; rfl
  have hdv2 : toDataValD (eraseTyData (toSymbolicTy .int)) (52 : Int) =
      LLBCSharp.toDataVal (toSymbolicTy .int) (52 : Int) := rfl
  rw [hsum2, hdv2]; iapply wpWith_bind
  have hmx2 := wp_guard_mut_exit_trigger (hlc := hlc) (GF := GF) hm (M := ⊤) (Φ_panic := iprop(False))
    mid2 mgid2 (LLBCSharp.toDataVal (toSymbolicTy .int) (52 : Int))
  dsimp only [SpecE.call] at hmx2
  ihave Hmx2 := hmx2
  iapply (wpWith_wand (MSpecs := mutexGuardAllMagicSpecs γt) (M := ⊤)) $$ [Htok2 Hlf2] Hmx2
  iintro %_ Hmg2'
  itree_steps
  rw [← ITree.bind_assoc]; iapply wpWith_bind
  have hdrop2 := wp_guard_drop_trigger (hlc := hlc) (GF := GF) hm (M := ⊤) (Φ_panic := iprop(False))
    .int mid2 mgid2 (show eraseTy (toSymbolicTy .int) from (52 : Int))
  dsimp only [guardDropCore, SpecE.call] at hdrop2
  ihave Hdrop2 := hdrop2 $$ %(hdt_int 52) Hmg2' Htok2 Hlf2
  iapply (wpWith_wand (MSpecs := mutexGuardAllMagicSpecs γt) (M := ⊤)) $$ [] Hdrop2
  iintro %_ ⟨Hmod52, Hlf52⟩
  -- 4. `assert!(v1 == 25)`, `final = mutex_into_inner(m)`, `assert!(final == 52)`, `return v2`
  simp only [↓reduceIte]
  itree_steps
  iapply wpWith_bind
  wp_apply (wp_mutex3_into_inner_unlocked_trigger hm .int mid2
    (LLBCSharp.toDataVal (toSymbolicTy .int) (52 : Int))) $$ %(hdt_int 52) Hmod52 Hlf52
  iintro %z_fin %hz_fin
  have hz_fin_val : dataToEraseTy (toSymbolicTy .int) z_fin = (52 : Int) :=
    int_eq_of_toDataValD_eq hz_fin
  rw [hz_fin_val]
  simp only [↓reduceIte]
  iapply wpWith_ret
  imodintro; ipureintro; rfl

private theorem mutexImpureLinkedProg_externs_sound :
    let hMG : Nonempty (MutexGuardGpreS MutexGuardS) := ⟨instMutexGuardGpreS_MutexGuardS⟩
    let instMG : MutexGuardGpreS MutexGuardS := chosenMutexGuardGpreS MutexGuardS hMG
    ∀ [_instBase : LLBC.Iris.LLBCBaseGS .hasLC MutexGuardS] (ef : ExternFunNested SpecE),
      ef ∈ mutexImpureLinkedProg.externFuns →
      let _ : LLBC.Iris.LLBCGS .hasLC MutexGuardS := lpNestedGS mutexImpureLinkedProg
      @ExternFnBodySoundNested .hasLC .NotStuck MutexGuardS _ SpecE
        (fun γt => @mutexGuardAllMagicSpecs .hasLC MutexGuardS
          (lpNestedGS mutexImpureLinkedProg) (@PL.Iris.PLGS.invGS .hasLC MutexGuardS _) instMG γt)
        mutexImpureLinkedProg ef := by
  intro hMG instMG _instBase ef hef
  letI : MutexGuardGpreS MutexGuardS := instMG
  letI : LLBC.Iris.LLBCGS .hasLC MutexGuardS := lpNestedGS mutexImpureLinkedProg
  have hadt : HasMutexGuardAdtEnv (hlc := .hasLC) (GF := MutexGuardS) mutexImpureLinkedProg.adtEnv := by
    change HasMutexGuardAdtEnv (hlc := .hasLC) (GF := MutexGuardS)
      (dynMutexGuardAdtEnv (hlc := .hasLC) (GF := MutexGuardS))
    rw [dynMutexGuardAdtEnv_eq hMG]
    exact mutexGuardAdtEnv_hasMutexGuardAdtEnv
  exact mgExternFuns_sound rfl (by decide) hadt
    (hasMutexGuardMagicSpecs_self (hlc := .hasLC) (GF := MutexGuardS)) ef hef

private theorem mutexImpureLinkedProg_borrow_checks :
    ∀ fd ∈ mutexImpureLinkedProg.safeFuns, ∃ f_sem, mutexImpureLinkedProg.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested mutexImpureLinkedProg.toSymbolicProg mutexImpureLinkedProg.fnEnv
        fd.toSymbolicFunDecl f_sem := by
  intro fd hfd
  simp only [mutexImpureLinkedProg, List.mem_cons, List.not_mem_nil, _root_.or_false] at hfd
  rcases hfd with rfl | rfl
  · exact ⟨_, rfl, .inl add_via_mutex_borrowChecksSem⟩
  · exact ⟨_, rfl, .inl main_mutex_impure_region_borrowChecksSem⟩

private theorem mutexImpureLinkedProg_safe_sound {hlc : HasLC} {st : _root_.Iris.Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    (MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE) :
    SafeFnBodySoundNestedProp st GF mutexImpureLinkedProg MSpecs :=
  safeFnBodySoundNestedProp_of_stage1b MSpecs mgExternFuns_wf (by decide)
    mutexImpureLinkedProg_borrow_checks

/-- End-to-end Iris `.NotStuck` `PL` adequacy theorem for `main_mutex_impure_region` (`52`). -/
theorem main_mutex_impure_region_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_mutex_impure_region" [])
      (initPLProgRtState mutexImpureLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 52)]) := by
  let hMG : Nonempty (MutexGuardGpreS MutexGuardS) := ⟨instMutexGuardGpreS_MutexGuardS⟩
  let instMG : MutexGuardGpreS MutexGuardS := chosenMutexGuardGpreS MutexGuardS hMG
  refine pl_adequate_lit_of_linkedProgNested_wp_gen
    (GF := MutexGuardS) (lp := mutexImpureLinkedProg)
    (by decide) mgExternFuns_wf mutexImpureLinkedProg_borrow_checks
    (sig := mainMutexImpureRegionDecl.sig) (.int 52)
    rfl rfl rfl
    (f_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainMutexImpureRegionDecl)
      main_mutex_impure_region)
    rfl (fun {inst} γt => ?_)
  let MSpecs : LLBC.ThreadId → MagicSpecs MutexGuardS SpecE := fun γt' =>
    @mutexGuardAllMagicSpecs .hasLC MutexGuardS
      (lpNestedGS mutexImpureLinkedProg) (@PL.Iris.PLGS.invGS .hasLC MutexGuardS _) instMG γt'
  imodintro
  iexists MSpecs
  isplitl []
  · ipureintro
    exact ⟨mutexImpureLinkedProg_safe_sound MSpecs,
      fun ef hef => mutexImpureLinkedProg_externs_sound ef hef⟩
  · have hwrap :
        LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainMutexImpureRegionDecl)
          main_mutex_impure_region [] =
          ITree.bind (main_mutex_impure_region ()).catchUnwind (fun
            | .inl r => .ret (.inl (.lit (.int r), []))
            | .inr () => .ret (.inr [])) :=
      wrapFnToSem_nil_int_eq rfl rfl HEq.rfl
    rw [hwrap]
    iapply (wp_bind_catchUnwind_lit_of_wp .int 52 (MSpecs γt) ⊤ (main_mutex_impure_region ()) (fun _ => rfl))
    iapply (@wp_main_mutex_impure_region .hasLC MutexGuardS
      (lpNestedGS mutexImpureLinkedProg) instMG γt)

/-! ## Section 3: `[P2 / S2]` `ValidTyInstGen` `tp.outlivesRegions` (`T : 'a`) Regressions -/

/-- Negative regression: `ValidTyInstGen` rejects instantiating a callee type parameter
    `T : '0 + Send` (`outlivesRegions := [0]`) with an unbounded caller type parameter
    `U : Send` (`implicitRegion := some 10`, `noBorrows = false`). -/
theorem bad_wrap_outlives_rejected :
    ¬ LLBCSharp.Generic.ValidTyInstGen
        [{ id := 0, isSend := true, implicitRegion := some 10 }]
        [0]
        [{ id := 0, isSend := true, outlivesRegions := [0] }]
        (fun _ => .tvar 0)
        id := by
  intro h
  have htp := h { id := 0, isSend := true, outlivesRegions := [0] } List.mem_cons_self
  have hnb : (LLBCSharp.Generic.mapRegionsGTy id (.tvar 0)).hasBorrowsOf
      [{ id := 0, isSend := true, implicitRegion := some 10 }] = false :=
    htp.2.2.2.2.2.2.2.2.2.2.1 (by simp)
  exact Bool.noConfusion hnb

/-- Positive companion: `ValidTyInstGen` accepts instantiating `T : '0 + Send`
    (`outlivesRegions := [0]`) when caller type parameter `U : 'static + Send` (`noBorrows := true`). -/
theorem good_wrap_static_accepted :
    LLBCSharp.Generic.ValidTyInstGen
      [{ id := 0, isSend := true, noBorrows := true }]
      [0]
      [{ id := 0, isSend := true, outlivesRegions := [0] }]
      (fun _ => .tvar 0)
      id := by
  intro tp htp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at htp
  subst htp
  refine ⟨rfl, rfl, rfl, rfl, by decide, nofun, nofun, fun _ => rfl, nofun,
    fun _ => rfl, fun _ => rfl, ?_, ?_, rfl, nofun, fun _ => rfl, nofun⟩
  · intro ρ hρ
    cases hρ
  · intro tp' htp' hne
    simp only [List.mem_cons, List.not_mem_nil, or_false] at htp'
    subst htp'
    exact absurd rfl hne

def example_no_pure_shr_cert_regression : IO Unit :=
  IO.println "NoPureShrCertRegression: [P1] noPureShr cert replay (142, 52) & [P2] ValidTyInstGen outlivesRegions verified!"

end LeanDev.LLBC.NoPureShrCertRegression
