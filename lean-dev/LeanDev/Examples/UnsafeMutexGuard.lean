import LeanDev.Examples.Lib.UnsafeCell
import LeanDev.Examples.Lib.Arc
import LeanDev.Examples.Lib.MutexGuardSound
import LeanDev.Examples.Lib.SpawnSound
import LeanDev.LinkedProg
import LeanDev.LinkedProgNested
import LeanDev.LinkedProgNestedLift
import LeanDev.Examples.Utils
import LeanDev.UnsafeAutomationProj
import LeanDev.Elab.CompileLLBC
import Iris.Algebra.Lib.DFracAgree

/-!
# `Mutex<T>` / `MutexGuard<'a, T>` Clients & Concurrent `Arc<Mutex<Int>>` + `spawn` Adequacy (`UnsafeMutexGuard`)

Thin client module importing the reusable 3-state `Mutex<T>` / `MutexGuard<'a, T>`, `Arc<T>`, and
`spawn` / `JoinHandle<T>` libraries (`Examples/Lib/MutexGuardSound`, `Examples/Lib/Arc`,
`Examples/Lib/SpawnSound`) and verifying three end-to-end Iris `.NotStuck` adequacy theorems:
1. `mutex_guard_main` (`mutex_guard_main_adequate`): `mutex_lock`, `guard_deref_mut`, `guard_deref`,
   `guard_drop`, and `mutex_into_inner` (`assert == 42`).
2. `forget_guard_main` (`forget_guard_adequate`): `ToAbs` forgetting `MutexGuard` without
   `guard_drop` (`Locked → Leaked`) followed by `mutex_into_inner` (`assert == 42`).
3. `arc_mutex_guard_spawn_main` (`arc_mutex_guard_spawn_adequate`): concurrent `Arc<Mutex<Int>>` +
   `spawn_worker` (`spawnJoinableExtern`) + `join_unit` (`joinExtern .unit`) returning `130`.
-/

namespace LeanDev.LLBC.UnsafeMutexGuard

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.IrisWP
open LeanDev.LLBC.UnsafeCellLib hiding toLLBCTy_toSymbolicTy
open LeanDev.LLBC.MutexGuardLib
open LeanDev.UnsafeAutomation
open LeanDev.Examples.Lib.GhostKit (NatMapF)
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 5: Flagship Clients 1 & 2 (`mutex_guard_main`, `forget_guard_main`) -/

local macro "mg_steps" : tactic =>
  `(tactic|
    (try (dsimp only [LeanDev.ITree.Iris.wp, LeanDev.ITree.Iris.wpWith, LeanDev.ITree.Iris.wpWithFail,
           LeanDev.ITree.Iris.wpMWithFail, LeanDev.ITree.Iris.wpPure, LeanDev.ITree.Iris.wpPureWithFail];
          wp_pures);
     try simp only [↓reduceIte];
     repeat (
       wp_later;
       imodintro;
       (first | iapply _root_.Iris.BI.later_intro | inext);
       try wp_pures;
       try simp only [↓reduceIte])))

section Clients1And2

/-! ### Client 1: `mutex_guard_main` (`mutex_lock`, `guard_deref_mut`, `guard_deref`, `guard_drop`, `mutex_into_inner`) -/

def MG_M   : TypedVar := Var.of "m" (.adt (mutexSpec .int))
def MG_R1  : TypedVar := Var.of "r1" (.ref 0 (.adt (mutexSpec .int)))
def MG_G1  : TypedVar := Var.of "g1" (.adt (mutexGuardSpec 0 .int))
def MG_GM1 : TypedVar := Var.of "gm1" (.refMut 1 (.adt (mutexGuardSpec 0 .int)))
def MG_P1  : TypedVar := Var.of "p1" (.refMut 1 .int)
def MG_GS1 : TypedVar := Var.of "gs1" (.ref 1 (.adt (mutexGuardSpec 0 .int)))
def MG_V1  : TypedVar := Var.of "v1" (.ref 1 .int)
def MG_U1  : TypedVar := Var.of "u1" .unit
def MG_R2  : TypedVar := Var.of "r2" (.ref 0 (.adt (mutexSpec .int)))
def MG_G2  : TypedVar := Var.of "g2" (.adt (mutexGuardSpec 0 .int))
def MG_GM2 : TypedVar := Var.of "gm2" (.refMut 1 (.adt (mutexGuardSpec 0 .int)))
def MG_P2  : TypedVar := Var.of "p2" (.refMut 1 .int)
def MG_U2  : TypedVar := Var.of "u2" .unit
def MG_FIN : TypedVar := Var.of "fin" .int
def MG_C   : TypedVar := Var.of "c" .bool
def MG_RET : TypedVar := Var.of "ret" .unit

def mutexGuardMainDecl : LLBC.FunDecl :=
  { name := "mutex_guard_main"
    regions := []
    params := []
    locals := [MG_M.decl, MG_R1.decl, MG_G1.decl, MG_GM1.decl, MG_P1.decl, MG_GS1.decl, MG_V1.decl,
      MG_U1.decl, MG_R2.decl, MG_G2.decl, MG_GM2.decl, MG_P2.decl, MG_U2.decl, MG_FIN.decl, MG_C.decl]
    retVar := MG_RET
    retTy := .unit
    body := seq [
      call MG_M "mutex_new" [i 10],
      MG_R1.assign_to (MG_M.borrowed Shr),
      call MG_G1 "mutex_lock" [MG_R1.moved],
      MG_GM1.assign_to (MG_G1.borrowed Mut),
      call MG_P1 "guard_deref_mut" [MG_GM1.moved],
      (MG_P1.toPlace.deref).assign_to (MG_P1.toPlace.deref.copied.add (i 5)),
      MG_GS1.assign_to (MG_G1.borrowed Shr),
      call MG_V1 "guard_deref" [MG_GS1.moved],
      MG_C.assign_to (MG_V1.toPlace.deref.copied.eq (i 15)),
      call MG_U1 "guard_drop" [MG_G1.moved],
      assert_ MG_C.copied,
      MG_R2.assign_to (MG_M.borrowed Shr),
      call MG_G2 "mutex_lock" [MG_R2.moved],
      MG_GM2.assign_to (MG_G2.borrowed Mut),
      call MG_P2 "guard_deref_mut" [MG_GM2.moved],
      (MG_P2.toPlace.deref).assign_to (MG_P2.toPlace.deref.copied.add (i 27)),
      call MG_U2 "guard_drop" [MG_G2.moved],
      call MG_FIN "mutex_into_inner" [MG_M.moved],
      MG_C.assign_to (MG_FIN.copied.eq (i 42)),
      assert_ MG_C.copied,
      MG_RET.assign_to u,
      ret
    ] }

/-! ### Client 2: `forget_guard_main` (`ToAbs` forgetting `MutexGuard` without `guard_drop` -> `Leaked` -> `mutex_into_inner`) -/

def forgetGuardHelperDecl : LLBC.FunDecl :=
  { name := "forget_guard"
    regions := [0]
    params := [("g", .adt (mutexGuardSpec 0 .int))]
    locals := []
    retVar := MG_RET
    retTy := .unit
    body := seq [MG_RET.assign_to u, ret] }

def forgetGuardMainDecl : LLBC.FunDecl :=
  { name := "forget_guard_main"
    regions := []
    params := []
    locals := [MG_M.decl, MG_R1.decl, MG_G1.decl, MG_GM1.decl, MG_P1.decl, MG_U1.decl, MG_FIN.decl, MG_C.decl]
    retVar := MG_RET
    retTy := .unit
    body := seq [
      call MG_M "mutex_new" [i 10],
      MG_R1.assign_to (MG_M.borrowed Shr),
      call MG_G1 "mutex_lock" [MG_R1.moved],
      MG_GM1.assign_to (MG_G1.borrowed Mut),
      call MG_P1 "guard_deref_mut" [MG_GM1.moved],
      (MG_P1.toPlace.deref).assign_to (MG_P1.toPlace.deref.copied.add (i 32)),
      call MG_U1 "forget_guard" [MG_G1.moved],
      call MG_FIN "mutex_into_inner" [MG_M.moved],
      MG_C.assign_to (MG_FIN.copied.eq (i 42)),
      assert_ MG_C.copied,
      MG_RET.assign_to u,
      ret
    ] }

def mgSymProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg [forgetGuardHelperDecl, mutexGuardMainDecl, forgetGuardMainDecl] ++
    mgExternFuns.map (·.sig.toSymbolicStub)

private theorem noUnwind_cast_itree {α β : Type} {h : α = β} {P : β → Prop}
    {t : ITree (BaseE ⊕ₑ SpecE) α} (ht : ITree.NoUnwindWith (fun a => P (cast h a)) t) :
    ITree.NoUnwindWith P (cast (congrArg (ITree (BaseE ⊕ₑ SpecE)) h) t) := by
  subst h; exact ht

def mutexNewIntFn :
    LLBCSharp.FnLean SpecE (mutexNewSigOf .int "mutex_new").toSymbolicStub :=
  mutex3NewFnOf .int "mutex_new"

theorem mutexNewIntFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind mutexNewIntFn := by
  intro x
  dsimp only [LLBCSharp.HasDeepNoUnwind.deepNoUnwind, mutexNewIntFn, mutex3NewFnOf,
    mutex3NewCore, SpecE.call]
  apply noUnwind_cast_itree (h := rfl)
  exact LLBCSharp.noUnwindWith_vis_inr _ fun _ => LLBCSharp.noUnwindWith_ret trivial

def mutexIntoInnerIntFn :
    LLBCSharp.FnLean SpecE (mutexIntoInnerSigOf .int "mutex_into_inner").toSymbolicStub :=
  mutex3IntoInnerFnOf .int "mutex_into_inner"

theorem mutexIntoInnerIntFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind mutexIntoInnerIntFn := by
  intro mid
  dsimp only [LLBCSharp.HasDeepNoUnwind.deepNoUnwind, mutexIntoInnerIntFn, mutex3IntoInnerFnOf,
    mutex3IntoInnerCore, SpecE.call]
  apply noUnwind_cast_itree (h := rfl)
  refine LLBCSharp.noUnwindWith_bind (P := fun _ => True) ?_ fun _ _ => LLBCSharp.noUnwindWith_ret trivial
  exact LLBCSharp.noUnwindWith_vis_inr _ fun _ => LLBCSharp.noUnwindWith_ret trivial

def mutexLockIntFn :
    LLBCSharp.FnLean SpecE (mutexLockSigOf .int "mutex_lock").toSymbolicStub :=
  mutex3LockFnOf .int rfl "mutex_lock"

theorem mutexLockIntFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind mutexLockIntFn := by
  intro mid
  dsimp only [LLBCSharp.HasDeepNoUnwind.deepNoUnwind, mutexLockIntFn, mutex3LockFnOf,
    mutex3LockCore, SpecE.call]
  apply noUnwind_cast_itree (h := rfl)
  refine LLBCSharp.noUnwindWith_bind (P := fun _ => True) ?_ fun _ _ => ?_
  · exact LLBCSharp.noUnwindWith_vis_inr _ fun _ => LLBCSharp.noUnwindWith_ret trivial
  · exact LLBCSharp.noUnwindWith_vis_inr _ fun _ => LLBCSharp.noUnwindWith_ret trivial

def guardDerefIntFn :
    LLBCSharp.FnLean SpecE (guardDerefSigOf .int "guard_deref").toSymbolicStub :=
  guardDerefFnOf .int rfl "guard_deref"

theorem guardDerefIntFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind guardDerefIntFn := by
  intro mg
  dsimp only [LLBCSharp.HasDeepNoUnwind.deepNoUnwind, guardDerefIntFn, guardDerefFnOf,
    guardDerefCore, SpecE.call]
  apply noUnwind_cast_itree (h := rfl)
  refine LLBCSharp.noUnwindWith_bind (P := fun _ => True) ?_ fun _ _ => LLBCSharp.noUnwindWith_ret trivial
  exact LLBCSharp.noUnwindWith_vis_inr _ fun _ => LLBCSharp.noUnwindWith_ret trivial

def guardDropIntFn :
    LLBCSharp.FnLean SpecE (guardDropSigOf .int "guard_drop").toSymbolicStub :=
  guardDropFnOf .int rfl "guard_drop"

theorem guardDropIntFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind guardDropIntFn := by
  intro mg
  dsimp only [LLBCSharp.HasDeepNoUnwind.deepNoUnwind, guardDropIntFn, guardDropFnOf,
    guardDropCore, SpecE.call]
  apply noUnwind_cast_itree (h := rfl)
  refine LLBCSharp.noUnwindWith_bind (P := fun _ => True) ?_ fun _ _ => ?_
  · exact LLBCSharp.noUnwindWith_vis_inr _ fun _ => LLBCSharp.noUnwindWith_ret trivial
  · exact LLBCSharp.noUnwindWith_vis_inr _ fun _ => LLBCSharp.noUnwindWith_ret trivial

noncomputable def compileMgExternFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [ ("mutex_new", LLBCSharp.wrapFnToSem _ mutexNewIntFn),
      ("mutex_into_inner", LLBCSharp.wrapFnToSem _ mutexIntoInnerIntFn),
      ("mutex_lock", LLBCSharp.wrapFnToSem _ mutexLockIntFn),
      ("guard_deref", LLBCSharp.wrapFnToSem _ guardDerefIntFn),
      ("guard_drop", LLBCSharp.wrapFnToSem _ guardDropIntFn) ]
    mgExternFnEnv

#compile_llbc (eff := SpecE)
  (fnEnv := compileMgExternFnEnv)
  mgSymProg
  (LLBCSharp.toSymbolicFunDecl forgetGuardHelperDecl)

noncomputable def mgClientFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [("forget_guard", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl forgetGuardHelperDecl) forget_guard)]
    mgExternFnEnv

noncomputable def compileMgClientFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [("forget_guard", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl forgetGuardHelperDecl) forget_guard)]
    compileMgExternFnEnv

#compile_llbc (eff := SpecE)
  (fnEnv := compileMgClientFnEnv)
  mgSymProg
  (LLBCSharp.toSymbolicFunDecl mutexGuardMainDecl)

#compile_llbc (eff := SpecE)
  (fnEnv := compileMgClientFnEnv)
  mgSymProg
  (LLBCSharp.toSymbolicFunDecl forgetGuardMainDecl)

noncomputable def mgLinkedProg : LinkedProgNested SpecE :=
  { externFuns := mgExternFuns
    safeFuns := [forgetGuardHelperDecl, mutexGuardMainDecl, forgetGuardMainDecl].map
      LLBCSharp.SafeFunDecl.ofDecl
    safeFnEnv := LLBCSharp.buildFnEnv
      [ ("forget_guard",
          LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl forgetGuardHelperDecl) forget_guard),
        ("mutex_guard_main",
          LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mutexGuardMainDecl) mutex_guard_main),
        ("forget_guard_main",
          LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl forgetGuardMainDecl) forget_guard_main) ]
      fun _ => none
    adtEnv := fun {_ _ _} => dynMutexGuardAdtEnv
    adtEnv_wf := fun {_ _ _} => dynMutexGuardAdtEnv_wf }

theorem forget_guard_borrowChecksSem :
    LLBCSharp.BorrowChecksSem mgLinkedProg.toSymbolicProg mgLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl forgetGuardHelperDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl forgetGuardHelperDecl) forget_guard) := by
  prove_borrow_checks forget_guard_borrow_checks

theorem mutex_guard_main_borrowChecksSem :
    LLBCSharp.BorrowChecksSem mgLinkedProg.toSymbolicProg mgLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl mutexGuardMainDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mutexGuardMainDecl) mutex_guard_main) := by
  prove_borrow_checks mutex_guard_main_borrow_checks

theorem forget_guard_main_borrowChecksSem :
    LLBCSharp.BorrowChecksSem mgLinkedProg.toSymbolicProg mgLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl forgetGuardMainDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl forgetGuardMainDecl) forget_guard_main) := by
  prove_borrow_checks forget_guard_main_borrow_checks

private theorem wp_mutex3_lock_enter_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (mid : Nat) (hv : LLBCSharp.DataVal) :
    ⊢@{IProp GF}
      ⌜LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ -∗
      mutex3Model mid (1 : _root_.Iris.Qp).half (hv, 0) -∗
      mutex3LockFlag mid (1 : _root_.Iris.Qp).half false -∗
      wpWith MSpec M Φ_panic
        (SpecE.call "mutex3" "lock_enter" [.adt "Mutex" (.nat mid)]
          (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
        (fun z => iprop(⌜LLBC.toDataValD (eraseTyData (toSymbolicTy τ)) z = hv⌝ ∗
          mutex3LockFlag mid (1 : _root_.Iris.Qp).half true)) := by
  iintro %hdt Hmod Hlf
  dsimp only [SpecE.call]
  rw [wpWith_trigger_inr (E := SpecE)]
  iapply (hm.1 _ M _ (rfl : _ = "mutex3"))
  dsimp only [mutex3MagicSpecs]
  simp only [_root_.true_or, ↓reduceIte, atomicOrHoare, MagicSpecs.ofAtomic,
    mutex3LockScopedSpec, mutex3LockAtomicSpec_enter]
  imodintro; ileft; imodintro
  iapply (_root_.Iris.fupd_mask_intro _root_.Iris.Std.LawfulSet.empty_subset)
  iintro Hmask
  iexists hv
  isplitl [Hmod Hlf]
  · isplitl []; · ipureintro; exact ⟨trivial, hdt⟩
    iframe Hmod Hlf
  · iintro %z ⟨%hz, Hlf'⟩
    imod Hmask; imodintro; isplitl []; · ipureintro; exact hz
    · iexact Hlf'

private theorem wp_mutexguard_new_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (mid : Nat) (hv : LLBCSharp.DataVal) :
    ⊢@{IProp GF}
      wpWith MSpec M Φ_panic
        (SpecE.call "mutexguard" "new" [.adt "Mutex" (.nat mid), hv]
          (.data (.adt "MutexGuard" (.prod .nat .nat))) (some (1, .bot τ)))
        (fun p : Nat × Nat => iprop(⌜p.1 = mid⌝ ∗
          mutexGuardModel p.2 (1 : _root_.Iris.Qp).half hv ∗
          mutexGuardCinvTok τ mid p.2)) := by
  dsimp only [SpecE.call]
  rw [wpWith_trigger_inr (E := SpecE)]
  iapply (hm.2 _ M _ (rfl : _ = "mutexguard"))
  simp only [MagicSpecs.ofHoare, mutexGuardMagicSpec]
  imodintro; iexists ()
  isplitl []; · ipureintro; trivial
  · iintro %p ⟨%hp1, Hmg, Htok⟩
    imodintro; isplitl []; · ipureintro; exact hp1
    · iframe Hmg Htok

private theorem wp_mutex3_lock_exit_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (mid : Nat) (hv_cur : LLBCSharp.DataVal) :
    ⊢@{IProp GF}
      ⌜LLBCSharp.DataValHasTy hv_cur (eraseTyData (toSymbolicTy τ))⌝ -∗
      mutex3LockFlag mid (1 : _root_.Iris.Qp).half true -∗
      wpWith MSpec M Φ_panic
        (SpecE.call "mutex3" "lock_exit" [.adt "Mutex" (.nat mid), hv_cur]
          (.data .unit) (some (1, .bot τ)))
        (fun _ : Unit => iprop(mutex3Model mid (1 : _root_.Iris.Qp).half (hv_cur, 0) ∗
          mutex3LockFlag mid (1 : _root_.Iris.Qp).half false)) := by
  iintro %hdt Hlf
  dsimp only [SpecE.call]
  rw [wpWith_trigger_inr (E := SpecE)]
  iapply (hm.1 _ M _ (rfl : _ = "mutex3"))
  dsimp only [mutex3MagicSpecs]
  simp only [_root_.or_true, ↓reduceIte, atomicOrHoare, MagicSpecs.ofAtomic,
    mutex3LockScopedSpec, mutex3LockAtomicSpec_exit]
  imodintro; ileft; imodintro
  iapply (_root_.Iris.fupd_mask_intro _root_.Iris.Std.LawfulSet.empty_subset)
  iintro Hmask
  iexists ()
  isplitl [Hlf]
  · isplitl []; · ipureintro; exact hdt
    iexact Hlf
  · iintro %_ ⟨Hmod, Hlf'⟩
    imod Hmask; imodintro; iframe Hmod Hlf'

private theorem wp_mutex_guard_main {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF] (γt : LLBC.ThreadId) :
    ⊢@{IProp GF} wp (mutexGuardAllMagicSpecs (hlc := hlc) (GF := GF) γt) ⊤
      (mutex_guard_main ()) (fun r => iprop(⌜r = ()⌝)) := by
  let hm := mutexGuardMagicSpecsIn_self (hlc := hlc) (GF := GF) γt
  have hdt_lit : ∀ z : Int, LLBCSharp.DataValHasTy (.lit (.int z))
      (LLBCSharp.eraseTyData (toSymbolicTy .int)) := by
    intro z; simp [toSymbolicTy]; constructor
  ihave #Hdt10 : ⌜LLBCSharp.DataValHasTy (LLBCSharp.toDataVal (toSymbolicTy .int) (10 : Int))
      (LLBCSharp.eraseTyData (toSymbolicTy .int))⌝ $$ []
  · ipureintro; exact dataValHasTy_toDataVal_int 10
  ihave #Hdt15 : ⌜LLBCSharp.DataValHasTy (LLBCSharp.toDataVal (toSymbolicTy .int) (15 : Int))
      (LLBCSharp.eraseTyData (toSymbolicTy .int))⌝ $$ []
  · ipureintro; exact dataValHasTy_toDataVal_int 15
  ihave #Hdt42 : ⌜LLBCSharp.DataValHasTy (LLBCSharp.toDataVal (toSymbolicTy .int) (42 : Int))
      (LLBCSharp.eraseTyData (toSymbolicTy .int))⌝ $$ []
  · ipureintro; exact dataValHasTy_toDataVal_int 42
  ihave #Hdt42_lit : ⌜LLBCSharp.DataValHasTy (.lit (.int 42))
      (LLBCSharp.eraseTyData (toSymbolicTy .int))⌝ $$ []
  · ipureintro; exact hdt_lit 42
  unfold LeanDev.ITree.Iris.wp
  dsimp only [mutex_guard_main]
  -- 1. `mutex_new(10)`
  mg_steps
  wp_bind
  wp_apply (wp_mutex3_new_trigger hm .int (10 : Int)) $$ Hdt10
  iintro %mid ⟨Hmod, Hlf⟩
  mg_steps
  -- 2. `mutex_lock` #1 (`lock_enter` + `mutexguard.new`)
  wp_bind
  wp_apply (wp_mutex3_lock_enter_trigger hm .int mid (LLBCSharp.toDataVal (toSymbolicTy .int) (10 : Int))) $$ Hdt10 Hmod Hlf
  iintro %z0 ⟨%hz0, Hlf1⟩
  have hhv0 : LLBCSharp.toDataVal (toSymbolicTy .int) (dataToEraseTy (toSymbolicTy .int) z0) =
      LLBCSharp.toDataVal (toSymbolicTy .int) (10 : Int) := by
    rw [toDataVal_dataToEraseTy]; exact hz0
  mg_steps
  erw [hhv0]
  wp_bind
  wp_apply (wp_mutexguard_new_trigger hm .int mid (LLBCSharp.toDataVal (toSymbolicTy .int) (10 : Int)))
  iintro %p1 ⟨%hp1, Hmg1, Htok1⟩
  rcases p1 with ⟨mid1, mgid1⟩
  dsimp only at hp1; subst hp1
  mg_steps
  -- 3. `guard_deref_mut` #1 (`10 + 5 = 15`)
  wp_bind
  wp_apply (wp_guard_mut_enter_trigger hm .int mid1 mgid1 (LLBCSharp.toDataVal (toSymbolicTy .int) (10 : Int))) $$ Hmg1
  iintro %z1 %hz1
  have hz1_val : dataToEraseTy (toSymbolicTy .int) z1 =
      (show eraseTy (toSymbolicTy .int) from (10 : Int)) := int_eq_of_toDataValD_eq hz1
  mg_steps
  erw [hz1_val]
  wp_bind
  wp_apply (wp_guard_mut_exit_trigger hm mid1 mgid1
    (LLBC.toDataValD (LLBCSharp.eraseTyData (toSymbolicTy .int)) ((10 : Int) + 5)))
  iintro %_ Hmg1'
  irevert Hmg1'
  rw [show LLBC.toDataValD (LLBCSharp.eraseTyData (toSymbolicTy .int)) ((10 : Int) + 5) =
      LLBCSharp.toDataVal (toSymbolicTy .int) (15 : Int) by rfl]
  iintro Hmg1'
  mg_steps
  -- 4. `guard_deref` (`== 15`)
  wp_bind
  wp_apply (wp_guard_deref_call_trigger hm .int mid1 mgid1 (LLBCSharp.toDataVal (toSymbolicTy .int) (15 : Int))) $$ Hmg1'
  iintro %z1d ⟨%hz1d, Hmg1''⟩
  have hz1d_val : dataToEraseTy (toSymbolicTy .int) z1d =
      (show eraseTy (toSymbolicTy .int) from (15 : Int)) := int_eq_of_toDataValD_eq hz1d
  mg_steps
  -- 5. `guard_drop` #1 (`mutexguard.drop` + `mutex3.lock_exit`) + `assert == 15`
  wp_bind
  wp_apply (wp_guard_drop_call_trigger hm .int mid1 mgid1 (LLBCSharp.toDataVal (toSymbolicTy .int) (15 : Int))) $$ Hmg1'' Htok1
  iintro %z1_drop %hz1_drop
  have hhv1 : LLBCSharp.toDataVal (toSymbolicTy .int) (dataToEraseTy (toSymbolicTy .int) z1_drop) =
      LLBCSharp.toDataVal (toSymbolicTy .int) (15 : Int) := by
    rw [toDataVal_dataToEraseTy]; exact hz1_drop
  mg_steps
  erw [hhv1]
  wp_bind
  wp_apply (wp_mutex3_lock_exit_trigger hm .int mid1 (LLBCSharp.toDataVal (toSymbolicTy .int) (15 : Int))) $$ Hdt15 Hlf1
  iintro %_ ⟨Hmod15, Hlf15⟩
  mg_steps
  erw [hz1d_val]
  mg_steps
  -- 6. `mutex_lock` #2
  wp_bind
  wp_apply (wp_mutex3_lock_enter_trigger hm .int mid1 (LLBCSharp.toDataVal (toSymbolicTy .int) (15 : Int))) $$ Hdt15 Hmod15 Hlf15
  iintro %z1_lk ⟨%hz1_lk, Hlf2⟩
  have hhv1_lk : LLBCSharp.toDataVal (toSymbolicTy .int) (dataToEraseTy (toSymbolicTy .int) z1_lk) =
      LLBCSharp.toDataVal (toSymbolicTy .int) (15 : Int) := by
    rw [toDataVal_dataToEraseTy]; exact hz1_lk
  mg_steps
  erw [hhv1_lk]
  wp_bind
  wp_apply (wp_mutexguard_new_trigger hm .int mid1 (LLBCSharp.toDataVal (toSymbolicTy .int) (15 : Int)))
  iintro %p2 ⟨%hp2, Hmg2, Htok2⟩
  rcases p2 with ⟨mid2, mgid2⟩
  dsimp only at hp2; subst hp2
  mg_steps
  -- 7. `guard_deref_mut` #2 (`15 + 27 = 42`)
  wp_bind
  wp_apply (wp_guard_mut_enter_trigger hm .int mid2 mgid2 (LLBCSharp.toDataVal (toSymbolicTy .int) (15 : Int))) $$ Hmg2
  iintro %z2 %hz2
  have hz2_val : dataToEraseTy (toSymbolicTy .int) z2 =
      (show eraseTy (toSymbolicTy .int) from (15 : Int)) := int_eq_of_toDataValD_eq hz2
  mg_steps
  erw [hz2_val]
  wp_bind
  wp_apply (wp_guard_mut_exit_trigger hm mid2 mgid2
    (LLBC.toDataValD (LLBCSharp.eraseTyData (toSymbolicTy .int)) ((15 : Int) + 27)))
  iintro %_ Hmg2'
  irevert Hmg2'
  rw [show LLBC.toDataValD (LLBCSharp.eraseTyData (toSymbolicTy .int)) ((15 : Int) + 27) =
      LLBCSharp.toDataVal (toSymbolicTy .int) (42 : Int) by rfl]
  iintro Hmg2'
  mg_steps
  -- 8. `guard_drop` #2
  wp_bind
  wp_apply (wp_guard_drop_call_trigger hm .int mid2 mgid2 (LLBCSharp.toDataVal (toSymbolicTy .int) (42 : Int))) $$ Hmg2' Htok2
  iintro %z2_drop %hz2_drop
  have hhv2 : LLBCSharp.toDataVal (toSymbolicTy .int) (dataToEraseTy (toSymbolicTy .int) z2_drop) =
      LLBCSharp.toDataVal (toSymbolicTy .int) (42 : Int) := by
    rw [toDataVal_dataToEraseTy]; exact hz2_drop
  mg_steps
  erw [hhv2]
  wp_bind
  wp_apply (wp_mutex3_lock_exit_trigger hm .int mid2 (LLBCSharp.toDataVal (toSymbolicTy .int) (42 : Int))) $$ Hdt42 Hlf2
  iintro %_ ⟨Hmod42, Hlf42⟩
  mg_steps
  -- 9. `mutex_into_inner` (`Unlocked`, `assert == 42`)
  irevert Hmod42
  rw [show LLBCSharp.toDataVal (toSymbolicTy .int) (42 : Int) = .lit (.int 42) from rfl]
  iintro Hmod42
  wp_bind
  wp_apply (wp_mutex3_into_inner_unlocked_trigger hm .int mid2 (.lit (.int 42))) $$ Hdt42_lit Hmod42 Hlf42
  iintro %z_fin %hz_fin
  have hz_fin_val : dataToEraseTy (toSymbolicTy .int) z_fin =
      (show eraseTy (toSymbolicTy .int) from (42 : Int)) := int_eq_of_toDataValD_eq hz_fin
  mg_steps
  erw [hz_fin_val]
  itree_steps
  exact BI.true_intro

private theorem wp_forget_guard_main {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF] (γt : LLBC.ThreadId) :
    ⊢@{IProp GF} wp (mutexGuardAllMagicSpecs (hlc := hlc) (GF := GF) γt) ⊤
      (forget_guard_main ()) (fun r => iprop(⌜r = ()⌝)) := by
  let hm := mutexGuardMagicSpecsIn_self (hlc := hlc) (GF := GF) γt
  have hdt_lit : ∀ z : Int, LLBCSharp.DataValHasTy (.lit (.int z))
      (LLBCSharp.eraseTyData (toSymbolicTy .int)) := by
    intro z; simp [toSymbolicTy]; constructor
  ihave #Hdt10 : ⌜LLBCSharp.DataValHasTy (LLBCSharp.toDataVal (toSymbolicTy .int) (10 : Int))
      (LLBCSharp.eraseTyData (toSymbolicTy .int))⌝ $$ []
  · ipureintro; exact dataValHasTy_toDataVal_int 10
  ihave #Hdt42_lit : ⌜LLBCSharp.DataValHasTy (.lit (.int 42))
      (LLBCSharp.eraseTyData (toSymbolicTy .int))⌝ $$ []
  · ipureintro; exact hdt_lit 42
  unfold LeanDev.ITree.Iris.wp
  dsimp only [forget_guard_main]
  -- 1. `mutex_new(10)`
  itree_steps
  wp_bind
  wp_apply (wp_mutex3_new_trigger hm .int (10 : Int)) $$ Hdt10
  iintro %mid ⟨Hmod, Hlf⟩
  itree_steps
  -- 2. `mutex_lock`
  wp_bind
  wp_apply (wp_mutex3_lock_enter_trigger hm .int mid (LLBCSharp.toDataVal (toSymbolicTy .int) (10 : Int))) $$ Hdt10 Hmod Hlf
  iintro %z0 ⟨%hz0, _⟩
  have hhv0 : LLBCSharp.toDataVal (toSymbolicTy .int) (dataToEraseTy (toSymbolicTy .int) z0) =
      LLBCSharp.toDataVal (toSymbolicTy .int) (10 : Int) := by
    rw [toDataVal_dataToEraseTy]; exact hz0
  itree_steps
  erw [hhv0]
  wp_bind
  wp_apply (wp_mutexguard_new_trigger hm .int mid (LLBCSharp.toDataVal (toSymbolicTy .int) (10 : Int)))
  iintro %p1 ⟨%hp1, Hmg1, Htok1⟩
  rcases p1 with ⟨mid1, mgid1⟩
  dsimp only at hp1; subst hp1
  itree_steps
  -- 3. `guard_deref_mut` (`10 + 32 = 42`), then `forget_guard` (`ToAbs` forgets `MutexGuard` without `guard_drop`!)
  wp_bind
  wp_apply (wp_guard_mut_enter_trigger hm .int mid1 mgid1 (LLBCSharp.toDataVal (toSymbolicTy .int) (10 : Int))) $$ Hmg1
  iintro %z1 %hz1
  have hz1_val : dataToEraseTy (toSymbolicTy .int) z1 =
      (show eraseTy (toSymbolicTy .int) from (10 : Int)) := int_eq_of_toDataValD_eq hz1
  itree_steps
  erw [hz1_val]
  wp_bind
  wp_apply (wp_guard_mut_exit_trigger hm mid1 mgid1
    (LLBC.toDataValD (LLBCSharp.eraseTyData (toSymbolicTy .int)) ((10 : Int) + 32)))
  iintro %_ Hmg1'
  irevert Hmg1'
  rw [show LLBC.toDataValD (LLBCSharp.eraseTyData (toSymbolicTy .int)) ((10 : Int) + 32) =
      .lit (.int 42) by rfl]
  iintro Hmg1'
  itree_steps
  -- 4. `mutex_into_inner` on `Leaked` mutex (`assert == 42`)
  wp_bind
  wp_apply (wp_mutex3_into_inner_leaked_trigger hm .int mid1 mgid1 (.lit (.int 42))) $$ Hdt42_lit Hmg1' Htok1
  iintro %z_fin %hz_fin
  have hz_fin_val : dataToEraseTy (toSymbolicTy .int) z_fin =
      (show eraseTy (toSymbolicTy .int) from (42 : Int)) := int_eq_of_toDataValD_eq hz_fin
  itree_steps
  erw [hz_fin_val]
  itree_steps
  exact BI.true_intro

private theorem mgLinkedProg_externs_sound :
    let hMG : Nonempty (MutexGuardGpreS MutexGuardS) := ⟨instMutexGuardGpreS_MutexGuardS⟩
    let instMG : MutexGuardGpreS MutexGuardS := chosenMutexGuardGpreS MutexGuardS hMG
    ∀ [_instBase : LLBC.Iris.LLBCBaseGS .hasLC MutexGuardS] (ef : ExternFunNested SpecE),
      ef ∈ mgLinkedProg.externFuns →
      let _ : LLBC.Iris.LLBCGS .hasLC MutexGuardS := lpNestedGS mgLinkedProg
      @ExternFnBodySoundNested .hasLC .NotStuck MutexGuardS _ SpecE
        (fun γt => @mutexGuardAllMagicSpecs .hasLC MutexGuardS
          (lpNestedGS mgLinkedProg) (@PL.Iris.PLGS.invGS .hasLC MutexGuardS _) instMG γt)
        mgLinkedProg ef := by
  intro hMG instMG _instBase ef hef
  letI : MutexGuardGpreS MutexGuardS := instMG
  letI : LLBC.Iris.LLBCGS .hasLC MutexGuardS := lpNestedGS mgLinkedProg
  have hadt : HasMutexGuardAdtEnv (hlc := .hasLC) (GF := MutexGuardS) mgLinkedProg.adtEnv := by
    change HasMutexGuardAdtEnv (hlc := .hasLC) (GF := MutexGuardS)
      (dynMutexGuardAdtEnv (hlc := .hasLC) (GF := MutexGuardS))
    rw [dynMutexGuardAdtEnv_eq hMG]
    exact mutexGuardAdtEnv_hasMutexGuardAdtEnv
  exact mgExternFuns_sound rfl (by decide) hadt
    (hasMutexGuardMagicSpecs_self (hlc := .hasLC) (GF := MutexGuardS)) ef hef

private theorem mgLinkedProg_borrow_checks :
    ∀ fd ∈ mgLinkedProg.safeFuns, ∃ f_sem, mgLinkedProg.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested mgLinkedProg.toSymbolicProg mgLinkedProg.fnEnv
        fd.toSymbolicFunDecl f_sem := by
  intro fd hfd
  simp only [mgLinkedProg, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    _root_.or_false] at hfd
  rcases hfd with rfl | rfl | rfl
  · exact ⟨_, rfl, .inl forget_guard_borrowChecksSem⟩
  · exact ⟨_, rfl, .inl mutex_guard_main_borrowChecksSem⟩
  · exact ⟨_, rfl, .inl forget_guard_main_borrowChecksSem⟩

private theorem mgLinkedProg_safe_sound {hlc : HasLC} {st : _root_.Iris.Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    (MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE) :
    SafeFnBodySoundNestedProp st GF mgLinkedProg MSpecs :=
  safeFnBodySoundNestedProp_of_stage1b MSpecs mgExternFuns_wf (by decide)
    mgLinkedProg_borrow_checks

/-- End-to-end Iris `.NotStuck` `PL` adequacy theorem for Client 1 (`mutex_guard_main`). -/
theorem mutex_guard_main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "mutex_guard_main" [])
      (initPLProgRtState mgLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit .unit]) := by
  let hMG : Nonempty (MutexGuardGpreS MutexGuardS) := ⟨instMutexGuardGpreS_MutexGuardS⟩
  let instMG : MutexGuardGpreS MutexGuardS := chosenMutexGuardGpreS MutexGuardS hMG
  refine pl_adequate_lit_of_linkedProgNested_wp_gen
    (GF := MutexGuardS) (lp := mgLinkedProg)
    (by decide) mgExternFuns_wf mgLinkedProg_borrow_checks
    (sig := mutexGuardMainDecl.sig) .unit
    rfl rfl rfl
    (f_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mutexGuardMainDecl) mutex_guard_main)
    rfl (fun {inst} γt => ?_)
  let MSpecs : LLBC.ThreadId → MagicSpecs MutexGuardS SpecE := fun γt' =>
    @mutexGuardAllMagicSpecs .hasLC MutexGuardS
      (lpNestedGS mgLinkedProg) (@PL.Iris.PLGS.invGS .hasLC MutexGuardS _) instMG γt'
  imodintro
  iexists MSpecs
  isplitl []
  · ipureintro
    exact ⟨mgLinkedProg_safe_sound MSpecs, fun ef hef => mgLinkedProg_externs_sound ef hef⟩
  · have hwrap :
        LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mutexGuardMainDecl) mutex_guard_main [] =
          ITree.bind (mutex_guard_main ()).catchUnwind (fun
            | .inl () => .ret (.inl (.lit .unit, []))
            | .inr () => .ret (.inr [])) :=
      wrapFnToSem_llbc_nil_unit_eq rfl rfl HEq.rfl
    rw [hwrap]
    iapply (wp_bind_catchUnwind_lit_of_wp (fun () => .unit) () (MSpecs γt) ⊤ (mutex_guard_main ())
      (fun u => by cases u; rfl))
    iapply (@wp_mutex_guard_main .hasLC MutexGuardS (lpNestedGS mgLinkedProg) instMG γt)

/-- End-to-end Iris `.NotStuck` `PL` adequacy theorem for Client 2 (`forget_guard_main`). -/
theorem forget_guard_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "forget_guard_main" [])
      (initPLProgRtState mgLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit .unit]) := by
  let hMG : Nonempty (MutexGuardGpreS MutexGuardS) := ⟨instMutexGuardGpreS_MutexGuardS⟩
  let instMG : MutexGuardGpreS MutexGuardS := chosenMutexGuardGpreS MutexGuardS hMG
  refine pl_adequate_lit_of_linkedProgNested_wp_gen
    (GF := MutexGuardS) (lp := mgLinkedProg)
    (by decide) mgExternFuns_wf mgLinkedProg_borrow_checks
    (sig := forgetGuardMainDecl.sig) .unit
    rfl rfl rfl
    (f_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl forgetGuardMainDecl) forget_guard_main)
    rfl (fun {inst} γt => ?_)
  let MSpecs : LLBC.ThreadId → MagicSpecs MutexGuardS SpecE := fun γt' =>
    @mutexGuardAllMagicSpecs .hasLC MutexGuardS
      (lpNestedGS mgLinkedProg) (@PL.Iris.PLGS.invGS .hasLC MutexGuardS _) instMG γt'
  imodintro
  iexists MSpecs
  isplitl []
  · ipureintro
    exact ⟨mgLinkedProg_safe_sound MSpecs, fun ef hef => mgLinkedProg_externs_sound ef hef⟩
  · have hwrap :
        LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl forgetGuardMainDecl) forget_guard_main [] =
          ITree.bind (forget_guard_main ()).catchUnwind (fun
            | .inl () => .ret (.inl (.lit .unit, []))
            | .inr () => .ret (.inr [])) :=
      wrapFnToSem_llbc_nil_unit_eq rfl rfl HEq.rfl
    rw [hwrap]
    iapply (wp_bind_catchUnwind_lit_of_wp (fun () => .unit) () (MSpecs γt) ⊤ (forget_guard_main ())
      (fun u => by cases u; rfl))
    iapply (@wp_forget_guard_main .hasLC MutexGuardS (lpNestedGS mgLinkedProg) instMG γt)

end Clients1And2

/-! ## Section 6: Client 3 — `Arc<Mutex<Int>>` + `spawn` + `JoinHandle<Unit>` (`130`) -/

section Client3ArcSpawn

open LeanDev.LLBC.ArcLib
open LeanDev.LLBC.SpawnLib

/-! ### Ghost State (`ContribF`, `AmgGpreS`, `AmgS`) -/

abbrev ContribF : _root_.Iris.COFE.OFunctorPre :=
  _root_.Iris.constOF (_root_.Iris.DFracAgree.DFracAgreeR (_root_.Iris.DiscreteO Int))

class AmgGpreS (GF : BundledGFunctors) where
  contribElem : _root_.Iris.ElemG GF ContribF

attribute [reducible, instance] AmgGpreS.contribElem

def AmgS : BundledGFunctors :=
  extendLLBCS
    [⟨MutexGuardRdF⟩, ⟨MutexParkF⟩, ⟨Mutex3StateF⟩, ⟨MutexGuardStateF⟩, ⟨MutexGuardShrValF⟩,
     ⟨ArcRegF⟩, ⟨ArcCloneMapF⟩, ⟨ArcDerefMapF⟩, ⟨ArcDeadF⟩,
     ⟨JRegF⟩, ⟨ChanF⟩, ⟨PanicF⟩, ⟨ContribF⟩]

instance instLLBCBaseGpreS_AmgS : LLBC.Iris.LLBCBaseGpreS .hasLC AmgS :=
  instLLBCBaseGpreS_extendLLBCS _

instance instMutexGuardGpreS_AmgS : MutexGuardGpreS AmgS where
  mutexGuardRdElem     := ⟨⟨13, rfl⟩⟩
  mutexParkElem        := ⟨14, rfl⟩
  mutex3StateElem      := ⟨15, rfl⟩
  mutexGuardStateElem  := ⟨16, rfl⟩
  mutexGuardShrValElem := ⟨17, rfl⟩

instance instArcGpreS_AmgS : ArcGpreS AmgS where
  arcRegElem   := ⟨18, rfl⟩
  arcCloneElem := ⟨⟨19, rfl⟩⟩
  arcDerefElem := ⟨⟨20, rfl⟩⟩
  arcDeadElem  := ⟨21, rfl⟩

instance instSpawnGpreS_AmgS : SpawnGpreS AmgS where
  jregElem  := ⟨22, rfl⟩
  chanElem  := ⟨23, rfl⟩
  panicElem := ⟨24, rfl⟩

instance instAmgGpreS_AmgS : AmgGpreS AmgS where
  contribElem := ⟨25, rfl⟩

class AmgAllGpreS (GF : BundledGFunctors) where
  toMutexGuard : MutexGuardGpreS GF
  toArc        : ArcGpreS GF
  toSpawn      : SpawnGpreS GF
  toAmg        : AmgGpreS GF

attribute [reducible, instance] AmgAllGpreS.toMutexGuard AmgAllGpreS.toArc
  AmgAllGpreS.toSpawn AmgAllGpreS.toAmg

instance instAmgAllGpreS_AmgS : AmgAllGpreS AmgS where
  toMutexGuard := instMutexGuardGpreS_AmgS
  toArc        := instArcGpreS_AmgS
  toSpawn      := instSpawnGpreS_AmgS
  toAmg        := instAmgGpreS_AmgS

@[instance_reducible]
noncomputable def chosenAmgAllGpreS (GF : BundledGFunctors)
    (h : Nonempty (AmgAllGpreS GF)) : AmgAllGpreS GF :=
  Classical.choice h

section AmgGhostLemmas

variable {GF : BundledGFunctors} [A : AmgGpreS GF]

def contribHalf (γ : _root_.Iris.GName) (k : Int) : IProp GF :=
  _root_.Iris.iOwn (E := A.contribElem) γ
    (_root_.Iris.DFracAgree.Frac.mk (A := _root_.Iris.DiscreteO Int) (1 : _root_.Iris.Qp).half ⟨k⟩)

instance instTimelessContribHalf (γ : _root_.Iris.GName) (k : Int) :
    BI.Timeless (PROP := IProp GF) (contribHalf γ k) := by
  unfold contribHalf; infer_instance

theorem contrib_alloc (k : Int) :
    ⊢@{IProp GF} |==> ∃ γ : _root_.Iris.GName, contribHalf γ k ∗ contribHalf γ k := by
  let a_m : ContribF.ap (IProp GF) :=
    _root_.Iris.DFracAgree.Frac.mk (A := _root_.Iris.DiscreteO Int) (1 : _root_.Iris.Qp).half ⟨k⟩
  have hop : a_m • a_m =
      _root_.Iris.DFracAgree.Frac.mk (A := _root_.Iris.DiscreteO Int) (1 : _root_.Iris.Qp) ⟨k⟩ := by
    rw [← _root_.Iris.DFracAgree.Frac.mk_op, _root_.Iris.Qp.half_add_half]
  have hv : ✓ (a_m • a_m) := by
    rw [hop]; exact ⟨_root_.Iris.DFrac.valid_own_one, _root_.Iris.Agree.toAgree_valid⟩
  imod (_root_.Iris.iOwn_alloc (E := A.contribElem) (a_m • a_m) hv) with ⟨%γ, Hown⟩
  imodintro; iexists γ
  icases (_root_.Iris.iOwn_op (E := A.contribElem)).mp $$ Hown with ⟨H1, H2⟩
  unfold contribHalf; iframe H1 H2

theorem contrib_agree {γ : _root_.Iris.GName} {k₁ k₂ : Int} :
    ⊢@{IProp GF} contribHalf γ k₁ -∗ contribHalf γ k₂ -∗ ⌜k₁ = k₂⌝ := by
  unfold contribHalf
  iintro H1 H2
  ihave %hv := (_root_.Iris.iOwn_cmraValid_op (E := A.contribElem) (γ := γ)) $$ [$H1 $H2]
  ipureintro
  exact congrArg _root_.Iris.DiscreteO.car ((_root_.Iris.DFracAgree.Frac.op_valid).mp hv).2

theorem contrib_update {γ : _root_.Iris.GName} {k₁ k₂ : Int} (k' : Int) :
    ⊢@{IProp GF} contribHalf γ k₁ -∗ contribHalf γ k₂ ==∗ contribHalf γ k' ∗ contribHalf γ k' := by
  unfold contribHalf
  iintro H1 H2
  have hupd := _root_.Iris.DFracAgree.Frac.update₂
    (A := _root_.Iris.DiscreteO Int) (a₁ := ⟨k₁⟩) (a₂ := ⟨k₂⟩) (a' := ⟨k'⟩)
    (_root_.Iris.Qp.half_add_half 1)
  imod (_root_.Iris.iOwn_update_op (E := A.contribElem) hupd) $$ [H1 H2] with H'
  · iframe H1 H2
  imodintro
  icases (_root_.Iris.iOwn_op (E := A.contribElem)).mp $$ H' with ⟨H1', H2'⟩
  iframe H1' H2'

end AmgGhostLemmas

/-! ### Combined `amgAdtEnv` (`Mutex<T>`, `MutexGuard<'ρ, T>`, `Arc<T>`, `JoinHandle<T>`) -/

section AmgAdt

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]

def amgAdtEnv [MutexGuardGpreS GF] [ArcGpreS GF] [SpawnGpreS GF] : LLBC.Iris.SemAdtEnv hlc GF
  | s, args =>
    match args with
    | [(τ', _I_T)] =>
      match s.typeArgs, s.regionArgs with
      | .cons τ .nil, [] =>
        if hτ : s = mutexSpec τ then
          cast (congrArg (LLBC.Iris.SemAdtEntry hlc GF) hτ.symm) (mutex3SemAdtEntry τ _I_T)
        else if hτ' : s = arcSpec τ ∧ τ' = τ then
          hτ'.1 ▸ arcSemAdtEntry τ
        else if hjh : s = joinHandleSpec τ ∧ τ' = τ then
          hjh.1 ▸ joinHandleSemAdtEntry τ
        else LLBC.Iris.SemAdtEntry.empty s
      | .cons τ .nil, [ρ] =>
        if hτ : s = mutexGuardSpec ρ τ then
          cast (congrArg (LLBC.Iris.SemAdtEntry hlc GF) hτ.symm) (mutexGuardSemAdtEntry ρ τ _I_T)
        else LLBC.Iris.SemAdtEntry.empty s
      | _, _ => LLBC.Iris.SemAdtEntry.empty s
    | _ => LLBC.Iris.SemAdtEntry.empty s

theorem amgAdtEnv_wf [MutexGuardGpreS GF] [ArcGpreS GF] [SpawnGpreS GF] :
    LLBC.Iris.WellFormedSemAdtEnv (amgAdtEnv (hlc := hlc) (GF := GF)) :=
  LLBC.Iris.WellFormedSemAdtEnv.ofEntries _

theorem amgAdtEnv_hasMutexGuardAdtEnv [MutexGuardGpreS GF] [ArcGpreS GF] [SpawnGpreS GF] :
    HasMutexGuardAdtEnv (amgAdtEnv (hlc := hlc) (GF := GF)) := by
  constructor
  · intro τ
    rw [LLBC.Iris.evalAdtSpecSem_eq]
    dsimp only [amgAdtEnv, LLBC.Iris.evalTyListSem]
    have hta : (mutexSpec τ).typeArgs = .cons τ .nil := rfl
    have hra : (mutexSpec τ).regionArgs = [] := rfl
    rw [hta, hra]
    dsimp only [LLBC.Iris.evalTyListSem]
    rw [dite_eq_left_of_eq_true (eq_true rfl)]
    exact cast_eq _ _
  · intro ρ τ
    rw [LLBC.Iris.evalAdtSpecSem_eq]
    dsimp only [amgAdtEnv, LLBC.Iris.evalTyListSem]
    have hta : (mutexGuardSpec ρ τ).typeArgs = .cons τ .nil := rfl
    have hra : (mutexGuardSpec ρ τ).regionArgs = [ρ] := rfl
    rw [hta, hra]
    dsimp only [LLBC.Iris.evalTyListSem]
    rw [dite_eq_left_of_eq_true (eq_true rfl)]
    exact cast_eq _ _

theorem amgAdtEnv_hasArcAdtEnv [MutexGuardGpreS GF] [ArcGpreS GF] [SpawnGpreS GF] :
    HasArcAdtEnv (amgAdtEnv (hlc := hlc) (GF := GF)) := by
  intro τ
  rw [LLBC.Iris.evalAdtSpecSem_eq]
  dsimp only [amgAdtEnv, LLBC.Iris.evalTyListSem]
  have hta : (arcSpec τ).typeArgs = .cons τ .nil := rfl
  have hra : (arcSpec τ).regionArgs = [] := rfl
  rw [hta, hra]
  dsimp only [LLBC.Iris.evalTyListSem]
  have hne : arcSpec τ ≠ mutexSpec τ := by
    intro h
    have hnm := congrArg LLBC.AdtSpec.name h
    change ("Arc" : String) = "Mutex" at hnm
    exact absurd hnm (by decide)
  rw [dite_eq_right_of_eq_false (eq_false hne)]
  exact dite_eq_left_of_eq_true (eq_true ⟨rfl, rfl⟩)

theorem amgAdtEnv_hasJoinHandleAdtEnv [MutexGuardGpreS GF] [ArcGpreS GF] [SpawnGpreS GF] :
    HasJoinHandleAdtEnv (amgAdtEnv (hlc := hlc) (GF := GF)) := by
  intro τ
  rw [LLBC.Iris.evalAdtSpecSem_eq]
  dsimp only [amgAdtEnv, LLBC.Iris.evalTyListSem]
  have hta : (joinHandleSpec τ).typeArgs = .cons τ .nil := rfl
  have hra : (joinHandleSpec τ).regionArgs = [] := rfl
  rw [hta, hra]
  dsimp only [LLBC.Iris.evalTyListSem]
  have hne_m : joinHandleSpec τ ≠ mutexSpec τ := by
    intro h; have hnm := congrArg LLBC.AdtSpec.name h
    change ("JoinHandle" : String) = "Mutex" at hnm
    exact absurd hnm (by decide)
  have hne_a : ¬ (joinHandleSpec τ = arcSpec τ ∧ τ = τ) := by
    intro ⟨h, _⟩; have hnm := congrArg LLBC.AdtSpec.name h
    change ("JoinHandle" : String) = "Arc" at hnm
    exact absurd hnm (by decide)
  rw [dite_eq_right_of_eq_false (eq_false hne_m),
      dite_eq_right_of_eq_false (eq_false hne_a)]
  exact dite_eq_left_of_eq_true (eq_true ⟨rfl, rfl⟩)

noncomputable def dynAmgAdtEnv : LLBC.Iris.SemAdtEnv hlc GF :=
  @dite _ (Nonempty (AmgAllGpreS GF)) (Classical.propDecidable _)
    (fun h =>
      let instAll := chosenAmgAllGpreS GF h
      @amgAdtEnv hlc GF _ instAll.toMutexGuard instAll.toArc instAll.toSpawn)
    (fun _ => LLBC.Iris.SemAdtEnv.empty)

theorem dynAmgAdtEnv_wf :
    LLBC.Iris.WellFormedSemAdtEnv (dynAmgAdtEnv (hlc := hlc) (GF := GF)) := by
  unfold dynAmgAdtEnv
  by_cases h : Nonempty (AmgAllGpreS GF)
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    exact @amgAdtEnv_wf hlc GF _ (chosenAmgAllGpreS GF h).toMutexGuard
      (chosenAmgAllGpreS GF h).toArc (chosenAmgAllGpreS GF h).toSpawn
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    exact LLBC.Iris.WellFormedSemAdtEnv.empty

theorem dynAmgAdtEnv_eq (h : Nonempty (AmgAllGpreS GF)) :
    let instAll := chosenAmgAllGpreS GF h
    letI : MutexGuardGpreS GF := instAll.toMutexGuard
    letI : ArcGpreS GF := instAll.toArc
    letI : SpawnGpreS GF := instAll.toSpawn
    dynAmgAdtEnv (hlc := hlc) (GF := GF) = amgAdtEnv (hlc := hlc) (GF := GF) := by
  unfold dynAmgAdtEnv
  rw [dite_eq_left_of_eq_true (eq_true h)]

end AmgAdt

/-! ### Combined `amgMSpecs` via `MagicSpecs.ofDomainsFix` -/

section AmgCombinedSpecs

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  [MutexGuardGpreS GF] [ArcGpreS GF] [SpawnGpreS GF]

def amgBaseSpecs [invGS : _root_.Iris.InvGS_gen hlc GF] :
    LLBC.ThreadId → String → MagicSpecs GF SpecE :=
  fun γt dom =>
    if dom = "mutex3" then mutex3MagicSpecs γt
    else if dom = "mutexguard" then MagicSpecs.ofHoare (E := SpecE) (mutexGuardMagicSpec γt)
    else if dom = "arc" then arcMagicSpecs
    else if dom = "join" then joinMagicSpecs
    else MagicSpecs.empty

@[reducible] def amgExtraSpecs [invGS : _root_.Iris.InvGS_gen hlc GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) :
    ThreadMagicSpecs GF SpecE → LLBC.ThreadId → String → MagicSpecs GF SpecE :=
  fun self _ dom =>
    if dom = "spawn" then spawnExtraSpecs fnEnv self
    else MagicSpecs.empty

noncomputable def amgMSpecs [invGS : _root_.Iris.InvGS_gen hlc GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) : ThreadMagicSpecs GF SpecE :=
  MagicSpecs.ofDomainsFix amgBaseSpecs (amgExtraSpecs fnEnv)

theorem amgMSpecs_hasMutexGuardMagicSpecs [invGS : _root_.Iris.InvGS_gen hlc GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) :
    HasMutexGuardMagicSpecs (amgMSpecs (hlc := hlc) (GF := GF) fnEnv) := by
  constructor
  · intro γt c M Ψ hc
    have h := ofDomainsFix_base_only amgBaseSpecs (amgExtraSpecs fnEnv) γt c M Ψ (by
      rw [hc]; dsimp only [amgExtraSpecs]
      simp only [show ¬ (("mutex3" : String) = "spawn") by decide, ↓reduceIte, MagicSpecs.empty_run]
      exact BI.entails_refl)
    simpa [amgMSpecs, amgBaseSpecs, hc] using h
  · intro γt c M Ψ hc
    have h := ofDomainsFix_base_only amgBaseSpecs (amgExtraSpecs fnEnv) γt c M Ψ (by
      rw [hc]; dsimp only [amgExtraSpecs]
      simp only [show ¬ (("mutexguard" : String) = "spawn") by decide, ↓reduceIte, MagicSpecs.empty_run]
      exact BI.entails_refl)
    simpa [amgMSpecs, amgBaseSpecs, hc,
      show ¬ (("mutexguard" : String) = "mutex3") by decide] using h

theorem amgMSpecs_hasArcMagicSpecs [invGS : _root_.Iris.InvGS_gen hlc GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) :
    HasArcMagicSpecs (amgMSpecs (hlc := hlc) (GF := GF) fnEnv) := by
  refine hasArcMagicSpecs_ofDomainsFix amgBaseSpecs (amgExtraSpecs fnEnv) ?_ ?_
  · intro γt
    dsimp only [amgBaseSpecs]
    simp only [show ¬ (("arc" : String) = "mutex3") by decide,
      show ¬ (("arc" : String) = "mutexguard") by decide, ↓reduceIte]
  · intro self γt
    dsimp only [amgExtraSpecs]
    simp only [show ¬ (("arc" : String) = "spawn") by decide, ↓reduceIte]

theorem amgMSpecs_hasJoinMagicSpecs [invGS : _root_.Iris.InvGS_gen hlc GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) :
    HasJoinMagicSpecs (amgMSpecs (hlc := hlc) (GF := GF) fnEnv) :=
  hasJoinMagicSpecs_ofDomainsFix amgBaseSpecs (amgExtraSpecs fnEnv)
    (fun _ => rfl) (fun _ _ => rfl)

theorem amgMSpecs_hasSpawnMagicSpecs [invGS : _root_.Iris.InvGS_gen hlc GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) :
    HasSpawnMagicSpecs fnEnv (amgMSpecs (hlc := hlc) (GF := GF) fnEnv) :=
  hasSpawnMagicSpecs_ofDomainsFix fnEnv amgBaseSpecs (amgExtraSpecs fnEnv)
    (fun _ => rfl) (fun _ _ => rfl)

theorem amgMSpecs_mutexGuardMagicSpecsIn [invGS : _root_.Iris.InvGS_gen hlc GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId) :
    MutexGuardMagicSpecsIn γt (amgMSpecs (hlc := hlc) (GF := GF) fnEnv γt) := by
  constructor
  · intro c M Ψ hc
    have h := MagicSpecs.ofDomainsFix_base amgBaseSpecs (amgExtraSpecs fnEnv) γt c M Ψ
    dsimp only [amgBaseSpecs] at h
    rw [hc] at h
    rw [amgMSpecs]
    simpa only [↓reduceIte] using h
  · intro c M Ψ hc
    have h := MagicSpecs.ofDomainsFix_base amgBaseSpecs (amgExtraSpecs fnEnv) γt c M Ψ
    dsimp only [amgBaseSpecs] at h
    rw [hc] at h
    rw [amgMSpecs]
    simpa only [show ¬ (("mutexguard" : String) = "mutex3") by decide, ↓reduceIte] using h

theorem amgMSpecs_arcMagicSpecsIn [invGS : _root_.Iris.InvGS_gen hlc GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId) :
    ArcMagicSpecsIn (amgMSpecs (hlc := hlc) (GF := GF) fnEnv γt) := by
  refine arcMagicSpecsIn_ofDomainsFix amgBaseSpecs (amgExtraSpecs fnEnv) γt ?_
  dsimp only [amgBaseSpecs]
  simp only [show ¬ (("arc" : String) = "mutex3") by decide,
    show ¬ (("arc" : String) = "mutexguard") by decide, ↓reduceIte]

end AmgCombinedSpecs

/-! ### Client 3 Program, `#compile_llbc`, `amgLinkedProg`, & Extern Soundness -/

def AMG_W_A   : TypedVar := Var.of "env" (.adt (arcSpec (.adt (mutexSpec .int))))
def AMG_W_RA  : TypedVar := Var.of "ra" (.ref 0 (.adt (arcSpec (.adt (mutexSpec .int)))))
def AMG_W_RM  : TypedVar := Var.of "rm" (.ref 0 (.adt (mutexSpec .int)))
def AMG_W_G   : TypedVar := Var.of "g" (.adt (mutexGuardSpec 0 .int))
def AMG_W_GM  : TypedVar := Var.of "gm" (.refMut 1 (.adt (mutexGuardSpec 0 .int)))
def AMG_W_P   : TypedVar := Var.of "p" (.refMut 1 .int)
def AMG_W_U1  : TypedVar := Var.of "u1" .unit
def AMG_W_U2  : TypedVar := Var.of "u2" .unit
def AMG_W_RET : TypedVar := Var.of "ret" .unit

def amgWorkerDecl : LLBC.FunDecl :=
  { name := "amg_worker"
    regions := []
    params := [AMG_W_A.decl]
    locals := [AMG_W_RA.decl, AMG_W_RM.decl, AMG_W_G.decl, AMG_W_GM.decl,
      AMG_W_P.decl, AMG_W_U1.decl, AMG_W_U2.decl]
    retVar := AMG_W_RET
    retTy := .unit
    body := seq [
      AMG_W_RA.assign_to (AMG_W_A.borrowed Shr),
      call AMG_W_RM "arc_deref" [AMG_W_RA.moved],
      call AMG_W_G "mutex_lock" [AMG_W_RM.moved],
      AMG_W_GM.assign_to (AMG_W_G.borrowed Mut),
      call AMG_W_P "guard_deref_mut" [AMG_W_GM.moved],
      (AMG_W_P.toPlace.deref).assign_to (AMG_W_P.toPlace.deref.copied.add (i 50)),
      call AMG_W_U1 "guard_drop" [AMG_W_G.moved],
      call AMG_W_U2 "arc_drop" [AMG_W_A.moved],
      AMG_W_RET.assign_to u,
      ret
    ] }

def AMG_M_M   : TypedVar := Var.of "m" (.adt (mutexSpec .int))
def AMG_M_A1  : TypedVar := Var.of "a1" (.adt (arcSpec (.adt (mutexSpec .int))))
def AMG_M_RA1 : TypedVar := Var.of "ra1" (.ref 0 (.adt (arcSpec (.adt (mutexSpec .int)))))
def AMG_M_A2  : TypedVar := Var.of "a2" (.adt (arcSpec (.adt (mutexSpec .int))))
def AMG_M_JH  : TypedVar := Var.of "jh" (.adt (joinHandleSpec .unit))
def AMG_M_RA2 : TypedVar := Var.of "ra2" (.ref 0 (.adt (arcSpec (.adt (mutexSpec .int)))))
def AMG_M_RM1 : TypedVar := Var.of "rm1" (.ref 0 (.adt (mutexSpec .int)))
def AMG_M_G1  : TypedVar := Var.of "g1" (.adt (mutexGuardSpec 0 .int))
def AMG_M_GM1 : TypedVar := Var.of "gm1" (.refMut 1 (.adt (mutexGuardSpec 0 .int)))
def AMG_M_P1  : TypedVar := Var.of "p1" (.refMut 1 .int)
def AMG_M_U1  : TypedVar := Var.of "u1" .unit
def AMG_M_U2  : TypedVar := Var.of "u2" .unit
def AMG_M_RA3 : TypedVar := Var.of "ra3" (.ref 0 (.adt (arcSpec (.adt (mutexSpec .int)))))
def AMG_M_RM2 : TypedVar := Var.of "rm2" (.ref 0 (.adt (mutexSpec .int)))
def AMG_M_G2  : TypedVar := Var.of "g2" (.adt (mutexGuardSpec 0 .int))
def AMG_M_GR2 : TypedVar := Var.of "gr2" (.ref 1 (.adt (mutexGuardSpec 0 .int)))
def AMG_M_P2  : TypedVar := Var.of "p2" (.ref 1 .int)
def AMG_M_U3  : TypedVar := Var.of "u3" .unit
def AMG_M_U4  : TypedVar := Var.of "u4" .unit
def AMG_M_RET : TypedVar := Var.of "ret" .int

def arcMutexGuardSpawnMainDecl : LLBC.FunDecl :=
  { name := "arc_mutex_guard_spawn_main"
    regions := []
    params := []
    locals := [AMG_M_M.decl, AMG_M_A1.decl, AMG_M_RA1.decl, AMG_M_A2.decl, AMG_M_JH.decl,
      AMG_M_RA2.decl, AMG_M_RM1.decl, AMG_M_G1.decl, AMG_M_GM1.decl, AMG_M_P1.decl,
      AMG_M_U1.decl, AMG_M_U2.decl, AMG_M_RA3.decl, AMG_M_RM2.decl, AMG_M_G2.decl,
      AMG_M_GR2.decl, AMG_M_P2.decl, AMG_M_U3.decl, AMG_M_U4.decl]
    retVar := AMG_M_RET
    retTy := .int
    body := seq [
      call AMG_M_M "mutex_new" [i 0],
      call AMG_M_A1 "arc_new" [AMG_M_M.moved],
      AMG_M_RA1.assign_to (AMG_M_A1.borrowed Shr),
      call AMG_M_A2 "arc_clone" [AMG_M_RA1.moved],
      call AMG_M_JH "spawn_worker" [AMG_M_A2.moved],
      AMG_M_RA2.assign_to (AMG_M_A1.borrowed Shr),
      call AMG_M_RM1 "arc_deref" [AMG_M_RA2.moved],
      call AMG_M_G1 "mutex_lock" [AMG_M_RM1.moved],
      AMG_M_GM1.assign_to (AMG_M_G1.borrowed Mut),
      call AMG_M_P1 "guard_deref_mut" [AMG_M_GM1.moved],
      (AMG_M_P1.toPlace.deref).assign_to (AMG_M_P1.toPlace.deref.copied.add (i 80)),
      call AMG_M_U1 "guard_drop" [AMG_M_G1.moved],
      call AMG_M_U2 "join_unit" [AMG_M_JH.moved],
      AMG_M_RA3.assign_to (AMG_M_A1.borrowed Shr),
      call AMG_M_RM2 "arc_deref" [AMG_M_RA3.moved],
      call AMG_M_G2 "mutex_lock" [AMG_M_RM2.moved],
      AMG_M_GR2.assign_to (AMG_M_G2.borrowed Shr),
      call AMG_M_P2 "guard_deref" [AMG_M_GR2.moved],
      AMG_M_RET.assign_to AMG_M_P2.toPlace.deref.copied,
      call AMG_M_U3 "guard_drop" [AMG_M_G2.moved],
      call AMG_M_U4 "arc_drop" [AMG_M_A1.moved],
      ret
    ] }

def amgFlatExternFuns : List (ExternFun SpecE) :=
  [ mutex3NewExternOf .int "mutex_new",
    mutex3LockExternOf .int rfl "mutex_lock",
    guardDerefExternOf .int rfl "guard_deref",
    guardDropExternOf .int rfl "guard_drop",
    arcNewExternOf (.adt (mutexSpec .int)) "arc_new",
    arcCloneExternOf (.adt (mutexSpec .int)) "arc_clone",
    arcDerefExternOf (.adt (mutexSpec .int)) rfl "arc_deref",
    arcDropExternOf (.adt (mutexSpec .int)) "arc_drop",
    spawnJoinableExtern "amg_worker" (.adt (arcSpec (.adt (mutexSpec .int)))) .unit "spawn_worker",
    joinExtern .unit "join_unit" ]

def amgExternFuns : List (ExternFunNested SpecE) :=
  [ (mutex3NewExternOf .int "mutex_new").toNested,
    (mutex3LockExternOf .int rfl "mutex_lock").toNested,
    guardDerefMutExternOf .int rfl "guard_deref_mut",
    (guardDerefExternOf .int rfl "guard_deref").toNested,
    (guardDropExternOf .int rfl "guard_drop").toNested,
    (arcNewExternOf (.adt (mutexSpec .int)) "arc_new").toNested,
    (arcCloneExternOf (.adt (mutexSpec .int)) "arc_clone").toNested,
    (arcDerefExternOf (.adt (mutexSpec .int)) rfl "arc_deref").toNested,
    (arcDropExternOf (.adt (mutexSpec .int)) "arc_drop").toNested,
    (spawnJoinableExtern "amg_worker" (.adt (arcSpec (.adt (mutexSpec .int)))) .unit "spawn_worker").toNested,
    (joinExtern .unit "join_unit").toNested ]

theorem amgExternFuns_wf : ∀ ef ∈ amgExternFuns, ef.WellFormed := by
  intro ef hef
  simp only [amgExternFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
  rcases hef with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ExternFun.toNested_wellFormed (mutex3NewExtern_wf .int "mutex_new") (by decide)
  · exact ExternFun.toNested_wellFormed (mutex3LockExtern_wf .int rfl "mutex_lock") (by decide)
  · exact guardDerefMutExtern_wf .int rfl "guard_deref_mut"
  · exact ExternFun.toNested_wellFormed (guardDerefExtern_wf .int rfl "guard_deref") (by decide)
  · exact ExternFun.toNested_wellFormed (guardDropExtern_wf .int rfl "guard_drop") (by decide)
  · exact ExternFun.toNested_wellFormed (arcNew_wellFormed (.adt (mutexSpec .int)) "arc_new") (by decide)
  · exact ExternFun.toNested_wellFormed (arcClone_wellFormed (.adt (mutexSpec .int)) "arc_clone") (by decide)
  · exact ExternFun.toNested_wellFormed (arcDeref_wellFormed (.adt (mutexSpec .int)) rfl "arc_deref") (by decide)
  · exact ExternFun.toNested_wellFormed (arcDrop_wellFormed (.adt (mutexSpec .int)) "arc_drop") (by decide)
  · exact ExternFun.toNested_wellFormed
      (spawnJoinableExtern_wf "amg_worker" (.adt (arcSpec (.adt (mutexSpec .int)))) .unit "spawn_worker")
      (by decide)
  · exact ExternFun.toNested_wellFormed (joinExtern_wf .unit "join_unit") (by decide)

noncomputable def amgExternFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv (amgExternFuns.map fun ef => (ef.sig.name, ef.fSem)) fun _ => none

def amgSymProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg [amgWorkerDecl, arcMutexGuardSpawnMainDecl] ++
    amgExternFuns.map (·.sig.toSymbolicStub)

def arcNewMutexFn :
    LLBCSharp.FnLean SpecE (arcNewSigOf (.adt (mutexSpec .int)) "arc_new").toSymbolicStub :=
  arcNewFnOf (.adt (mutexSpec .int)) "arc_new"

theorem arcNewMutexFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind arcNewMutexFn := by
  intro x
  dsimp only [LLBCSharp.HasDeepNoUnwind.deepNoUnwind, arcNewMutexFn, arcNewFnOf,
    arcNewCore, SpecE.call]
  apply noUnwind_cast_itree (h := rfl)
  exact LLBCSharp.noUnwindWith_vis_inr _ fun _ => LLBCSharp.noUnwindWith_ret trivial

def arcCloneMutexFn :
    LLBCSharp.FnLean SpecE (arcCloneSigOf (.adt (mutexSpec .int)) "arc_clone").toSymbolicStub :=
  arcCloneFnOf (.adt (mutexSpec .int)) "arc_clone"

theorem arcCloneMutexFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind arcCloneMutexFn := by
  intro p
  dsimp only [LLBCSharp.HasDeepNoUnwind.deepNoUnwind, arcCloneMutexFn, arcCloneFnOf]
  split
  · dsimp only [arcCloneCore, SpecE.call]
    apply noUnwind_cast_itree (h := rfl)
    exact LLBCSharp.noUnwindWith_vis_inr _ fun _ => LLBCSharp.noUnwindWith_ret trivial
  · exact LLBCSharp.noUnwindWith_ub

def arcDerefMutexFn :
    LLBCSharp.FnLean SpecE (arcDerefSigOf (.adt (mutexSpec .int)) "arc_deref").toSymbolicStub :=
  arcDerefFnOf (.adt (mutexSpec .int)) rfl "arc_deref"

theorem arcDerefMutexFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind arcDerefMutexFn := by
  intro p
  dsimp only [LLBCSharp.HasDeepNoUnwind.deepNoUnwind, arcDerefMutexFn, arcDerefFnOf,
    arcDerefCore, SpecE.call]
  apply noUnwind_cast_itree (h := rfl)
  refine LLBCSharp.noUnwindWith_bind (P := fun _ => True) ?_ fun _ _ => LLBCSharp.noUnwindWith_ret trivial
  exact LLBCSharp.noUnwindWith_vis_inr _ fun _ => LLBCSharp.noUnwindWith_ret trivial

def arcDropMutexFn :
    LLBCSharp.FnLean SpecE (arcDropSigOf (.adt (mutexSpec .int)) "arc_drop").toSymbolicStub :=
  arcDropFnOf (.adt (mutexSpec .int)) "arc_drop"

theorem arcDropMutexFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind arcDropMutexFn := by
  intro p
  dsimp only [LLBCSharp.HasDeepNoUnwind.deepNoUnwind, arcDropMutexFn, arcDropFnOf,
    arcDropCore, SpecE.call]
  apply noUnwind_cast_itree (h := rfl)
  exact LLBCSharp.noUnwindWith_vis_inr _ fun _ => LLBCSharp.noUnwindWith_ret trivial

noncomputable def compileAmgExternFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [ ("mutex_new", LLBCSharp.wrapFnToSem _ mutexNewIntFn),
      ("mutex_lock", LLBCSharp.wrapFnToSem _ mutexLockIntFn),
      ("guard_deref", LLBCSharp.wrapFnToSem _ guardDerefIntFn),
      ("guard_drop", LLBCSharp.wrapFnToSem _ guardDropIntFn),
      ("arc_new", LLBCSharp.wrapFnToSem _ arcNewMutexFn),
      ("arc_clone", LLBCSharp.wrapFnToSem _ arcCloneMutexFn),
      ("arc_deref", LLBCSharp.wrapFnToSem _ arcDerefMutexFn),
      ("arc_drop", LLBCSharp.wrapFnToSem _ arcDropMutexFn) ]
    amgExternFnEnv

#compile_llbc (eff := SpecE)
  (externMayUnwind := fun _ => false)
  (fnEnv := compileAmgExternFnEnv)
  amgSymProg
  (LLBCSharp.toSymbolicFunDecl amgWorkerDecl)

noncomputable def amgClientFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [("amg_worker", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl amgWorkerDecl) amg_worker)]
    amgExternFnEnv

noncomputable def compileAmgClientFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [("amg_worker", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl amgWorkerDecl) amg_worker)]
    compileAmgExternFnEnv

set_option maxRecDepth 2048 in
#compile_llbc (eff := SpecE)
  (externMayUnwind := fun fn => fn == "join_unit")
  (fnEnv := compileAmgClientFnEnv)
  amgSymProg
  (LLBCSharp.toSymbolicFunDecl arcMutexGuardSpawnMainDecl)

noncomputable def amgLinkedProg : LinkedProgNested SpecE :=
  { externFuns := amgExternFuns
    safeFuns := [amgWorkerDecl, arcMutexGuardSpawnMainDecl].map LLBCSharp.SafeFunDecl.ofDecl
    safeFnEnv := LLBCSharp.buildFnEnv
      [ ("amg_worker",
          LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl amgWorkerDecl) amg_worker),
        ("arc_mutex_guard_spawn_main",
          LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl arcMutexGuardSpawnMainDecl)
            arc_mutex_guard_spawn_main) ]
      fun _ => none
    adtEnv := fun {_ _ _} => dynAmgAdtEnv
    adtEnv_wf := fun {_ _ _} => dynAmgAdtEnv_wf }

theorem amg_worker_borrowChecksSem :
    LLBCSharp.BorrowChecksSem amgLinkedProg.toSymbolicProg amgLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl amgWorkerDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl amgWorkerDecl) amg_worker) := by
  prove_borrow_checks amg_worker_borrow_checks

theorem arc_mutex_guard_spawn_main_borrowChecksSem :
    LLBCSharp.BorrowChecksSem amgLinkedProg.toSymbolicProg amgLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl arcMutexGuardSpawnMainDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl arcMutexGuardSpawnMainDecl)
        arc_mutex_guard_spawn_main) := by
  prove_borrow_checks arc_mutex_guard_spawn_main_borrow_checks

private noncomputable def amgFlatSubProg : LinkedProg SpecE :=
  amgLinkedProg.toFlatSubProg amgFlatExternFuns amgLinkedProg.safeFuns.toLLBCProg amgLinkedProg.fnEnv

private theorem amgFlatSubProg_fnEnv_eq : amgFlatSubProg.fnEnv = amgLinkedProg.fnEnv := by
  funext nm
  dsimp only [amgFlatSubProg, LinkedProgNested.toFlatSubProg, LinkedProg.fnEnv]
  cases h : amgFlatExternFuns.find? (fun e => e.sig.name == nm) with
  | none => rfl
  | some ef =>
    have hmem := List.mem_of_find?_eq_some h
    have hbeq := List.find?_some h
    have hnm : ef.sig.name = nm := beq_iff_eq.mp (by simpa using hbeq)
    subst hnm
    simp only [amgFlatExternFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem amgLinkedProg_externs_sound :
    let hAll : Nonempty (AmgAllGpreS AmgS) := ⟨instAmgAllGpreS_AmgS⟩
    let instAll : AmgAllGpreS AmgS := chosenAmgAllGpreS AmgS hAll
    ∀ [_instBase : LLBC.Iris.LLBCBaseGS .hasLC AmgS] (ef : ExternFunNested SpecE),
      ef ∈ amgLinkedProg.externFuns →
      let _ : LLBC.Iris.LLBCGS .hasLC AmgS := lpNestedGS amgLinkedProg
      @ExternFnBodySoundNested .hasLC .NotStuck AmgS _ SpecE
        (@amgMSpecs .hasLC AmgS (lpNestedGS amgLinkedProg)
          instAll.toMutexGuard instAll.toArc instAll.toSpawn
          (@PL.Iris.PLGS.invGS .hasLC AmgS _) amgLinkedProg.fnEnv)
        amgLinkedProg ef := by
  intro hAll instAll _instBase ef hef
  letI : MutexGuardGpreS AmgS := instAll.toMutexGuard
  letI : ArcGpreS AmgS := instAll.toArc
  letI : SpawnGpreS AmgS := instAll.toSpawn
  letI : LLBC.Iris.LLBCGS .hasLC AmgS := lpNestedGS amgLinkedProg
  have hadt_mg : HasMutexGuardAdtEnv (hlc := .hasLC) (GF := AmgS) amgLinkedProg.adtEnv := by
    change HasMutexGuardAdtEnv (hlc := .hasLC) (GF := AmgS) (dynAmgAdtEnv (hlc := .hasLC) (GF := AmgS))
    rw [dynAmgAdtEnv_eq hAll]
    exact amgAdtEnv_hasMutexGuardAdtEnv
  have hadt_arc : HasArcAdtEnv (hlc := .hasLC) (GF := AmgS) amgLinkedProg.adtEnv := by
    change HasArcAdtEnv (hlc := .hasLC) (GF := AmgS) (dynAmgAdtEnv (hlc := .hasLC) (GF := AmgS))
    rw [dynAmgAdtEnv_eq hAll]
    exact amgAdtEnv_hasArcAdtEnv
  have hadt_jh : HasJoinHandleAdtEnv (hlc := .hasLC) (GF := AmgS) amgLinkedProg.adtEnv := by
    change HasJoinHandleAdtEnv (hlc := .hasLC) (GF := AmgS) (dynAmgAdtEnv (hlc := .hasLC) (GF := AmgS))
    rw [dynAmgAdtEnv_eq hAll]
    exact amgAdtEnv_hasJoinHandleAdtEnv
  have hm_mg := amgMSpecs_hasMutexGuardMagicSpecs (hlc := .hasLC) (GF := AmgS) amgLinkedProg.fnEnv
  have hm_arc := amgMSpecs_hasArcMagicSpecs (hlc := .hasLC) (GF := AmgS) amgLinkedProg.fnEnv
  have hm_join := amgMSpecs_hasJoinMagicSpecs (hlc := .hasLC) (GF := AmgS) amgLinkedProg.fnEnv
  have hm_spawn := amgMSpecs_hasSpawnMagicSpecs (hlc := .hasLC) (GF := AmgS) amgLinkedProg.fnEnv
  have hnd : (amgLinkedProg.allSigs.map (·.name)).Nodup := by decide
  have hms_sub : ∀ (lp_s : LinkedProg SpecE)
      (hgs : lpNestedGS amgLinkedProg = linkedProgGS (hlc := .hasLC) (GF := AmgS) lp_s),
      (@amgMSpecs .hasLC AmgS (lpNestedGS amgLinkedProg)
        instAll.toMutexGuard instAll.toArc instAll.toSpawn
        (@PL.Iris.PLGS.invGS .hasLC AmgS _) amgLinkedProg.fnEnv) =
      (@amgMSpecs .hasLC AmgS (linkedProgGS (hlc := .hasLC) (GF := AmgS) lp_s)
        instAll.toMutexGuard instAll.toArc instAll.toSpawn
        (@LLBC.Iris.LLBCBaseGS.invGS .hasLC AmgS _instBase) amgLinkedProg.fnEnv) := by
    intro lp_s hgs
    rw [hgs]
  simp only [amgLinkedProg, amgExternFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
  rcases hef with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
      (by simp [amgLinkedProg, amgExternFuns]) ?_
    exact mutex3New_externFnBodySound hadt_mg .int rfl rfl rfl hm_mg
  · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
      (by simp [amgLinkedProg, amgExternFuns]) ?_
    exact mutex3Lock_externFnBodySound hadt_mg .int rfl rfl hm_mg
  · exact guardDerefMut_externFnBodySoundNested hadt_mg .int rfl rfl rfl (fun _ => rfl) rfl hm_mg
  · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
      (by simp [amgLinkedProg, amgExternFuns]) ?_
    exact guardDeref_externFnBodySound hadt_mg .int rfl rfl rfl hm_mg
  · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
      (by simp [amgLinkedProg, amgExternFuns]) ?_
    exact guardDrop_externFnBodySound hadt_mg .int rfl rfl rfl hm_mg
  · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
      (by simp [amgLinkedProg, amgExternFuns]) ?_
    exact arcNew_externFnBodySound (.adt (mutexSpec .int)) rfl rfl hadt_arc hm_arc
  · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
      (by simp [amgLinkedProg, amgExternFuns]) ?_
    exact arcClone_externFnBodySound (.adt (mutexSpec .int)) rfl hadt_arc hm_arc rfl
  · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
      (by simp [amgLinkedProg, amgExternFuns]) ?_
    exact arcDeref_externFnBodySound (.adt (mutexSpec .int)) rfl rfl hadt_arc hm_arc
  · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
      (by simp [amgLinkedProg, amgExternFuns]) ?_
    exact arcDrop_externFnBodySound (.adt (mutexSpec .int)) rfl hadt_arc hm_arc rfl
  · refine externFnBodySound_toNested_of_sub (lp := amgLinkedProg)
      (externs := amgFlatExternFuns) (safes := amgLinkedProg.safeFuns.toLLBCProg)
      (fnEnv := amgLinkedProg.fnEnv)
      (ef := spawnJoinableExtern "amg_worker" (.adt (arcSpec (.adt (mutexSpec .int)))) .unit "spawn_worker")
      ?_ ?_ rfl (by simpa [amgFlatSubProg] using congrFun amgFlatSubProg_fnEnv_eq "spawn_worker")
      (by decide) ?_
    · intro d hd
      simp only [LinkedProgNested.toFlatSubProg, LinkedProg.toPLProg, LinkedProgNested.toPLProg,
        PL.compileProg, List.mem_append] at hd ⊢
      rcases hd with hd_s | hd_e
      · exact .inl hd_s
      · refine .inr ?_
        obtain ⟨ef₀, hef₀, rfl⟩ := List.mem_map.mp hd_e
        simp only [amgFlatExternFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef₀
        rcases hef₀ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [amgLinkedProg, amgExternFuns]
    · intro fn fd_s hf
      simp only [LinkedProgNested.toFlatSubProg, LinkedProg.toSymbolicProg] at hf
      have hfn_eq : (amgLinkedProg.toFlatSubProg amgFlatExternFuns amgLinkedProg.safeFuns.toLLBCProg amgLinkedProg.fnEnv).fnEnv fn =
          amgLinkedProg.fnEnv fn := congrFun amgFlatSubProg_fnEnv_eq fn
      simp only [LLBCSharp.Prog.findFun?, List.find?_append] at hf
      cases hsafe : (LLBCSharp.toSymbolicProg amgLinkedProg.safeFuns.toLLBCProg).find? (fun d => d.name == fn) with
      | some fd' =>
        rw [hsafe, Option.some_or] at hf; cases hf
        refine ⟨?_, hfn_eq, ?_⟩
        · have hsp_eq : amgLinkedProg.safeFuns.toSymbolicProg =
              LLBCSharp.toSymbolicProg amgLinkedProg.safeFuns.toLLBCProg := rfl
          simp [LinkedProgNested.toSymbolicProg, LLBCSharp.Prog.findFun?, hsp_eq, hsafe]
        · simp only [LLBCSharp.toSymbolicProg, LLBCSharp.SafeProg.toLLBCProg, amgLinkedProg,
            List.map_cons, List.map_nil, List.find?_cons] at hsafe
          split at hsafe
          · cases hsafe; rename_i h_eq; rw [beq_iff_eq] at h_eq; subst h_eq; decide
          · split at hsafe
            · cases hsafe; rename_i h_eq; rw [beq_iff_eq] at h_eq; subst h_eq; decide
            · cases hsafe
      | none =>
        rw [hsafe, Option.none_or] at hf
        simp only [amgFlatExternFuns, List.map_cons, List.map_nil, List.find?_cons] at hf
        repeat'
          split at hf
          · cases hf; rename_i h_eq; rw [beq_iff_eq] at h_eq; subst h_eq
            refine ⟨by decide, hfn_eq, by decide⟩
        cases hf
    · have hspawn := @spawnJoinable_sound .hasLC .NotStuck AmgS _instBase instAll.toSpawn
        amgFlatSubProg
        (@amgMSpecs .hasLC AmgS (linkedProgGS amgFlatSubProg)
          instAll.toMutexGuard instAll.toArc instAll.toSpawn
          (@LLBC.Iris.LLBCBaseGS.invGS .hasLC AmgS _instBase) amgLinkedProg.fnEnv)
        "amg_worker" amgWorkerDecl.sig
        (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl amgWorkerDecl) amg_worker)
        (amgWorkerDecl.locals.map (fun (v, τ) => (v, toSymbolicTy τ)))
        amgWorkerDecl.retVar (LLBCSharp.toSymbolicStmt amgWorkerDecl.body)
        (.adt (arcSpec (.adt (mutexSpec .int)))) .unit "spawn_worker"
        (by rw [amgFlatSubProg_fnEnv_eq]; rfl)
        rfl
        (by rw [amgFlatSubProg_fnEnv_eq]; rfl)
        rfl rfl rfl rfl rfl (hadt_jh .unit)
        (by rw [amgFlatSubProg_fnEnv_eq]
            exact hasSpawnMagicSpecs_of_gs_eq rfl hm_spawn)
      dsimp only [amgFlatSubProg] at hspawn
      rw [hms_sub amgFlatSubProg rfl]
      exact hspawn
  · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
      (by simp [amgLinkedProg, amgExternFuns]) ?_
    let lp_j := amgLinkedProg.toFlatSubProg [joinExtern .unit "join_unit"] [] (fun _ => none)
    have hjoin := @join_sound .hasLC .NotStuck AmgS _instBase instAll.toSpawn
      lp_j
      (@amgMSpecs .hasLC AmgS (linkedProgGS lp_j)
        instAll.toMutexGuard instAll.toArc instAll.toSpawn
        (@LLBC.Iris.LLBCBaseGS.invGS .hasLC AmgS _instBase) amgLinkedProg.fnEnv)
      .unit "join_unit" rfl rfl (hadt_jh .unit)
      (hasJoinMagicSpecs_of_gs_eq rfl hm_join)
    rw [hms_sub lp_j rfl]
    exact hjoin

/-! ### Client 3 Single-Trigger Helpers, Concurrent WP Proofs, & `arc_mutex_guard_spawn_adequate` -/

private theorem wp_spawn_unit_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    [MutexGuardGpreS GF] [ArcGpreS GF] [SpawnGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) {γt : LLBC.ThreadId}
    {M : CoPset} {Φ_panic : IProp GF}
    (cbName : LLBC.FunName) (cb_sem : LLBCSharp.FnSem SpecE) (hcb : fnEnv cbName = some cb_sem)
    (hv_env : LLBC.DataVal) (Φ_child : Option LLBC.DataVal → IProp GF) :
    ⊢@{IProp GF}
      (∀ γt_child : LLBC.ThreadId,
        ▷ wpWith (amgMSpecs fnEnv γt_child) ⊤ (Φ_child none) (cb_sem [hv_env])
          (fun | .inl (r_hv, _) => Φ_child (some r_hv) | .inr _ => Φ_child none)) -∗
      wpWith (amgMSpecs fnEnv γt) M Φ_panic
        (SpecE.call "spawn" "joinable" [.adt cbName .unit, hv_env, encodeTy .unit]
          (.data (.adt "JoinHandle" .nat)))
        (fun jid => joinToken jid .unit Φ_child) := by
  iintro Hchild
  dsimp only [SpecE.call]
  rw [wpWith_trigger_inr (E := SpecE), amgMSpecs]
  iapply (MagicSpecs.ofDomainsFix_extra amgBaseSpecs (amgExtraSpecs fnEnv) γt
    ⟨"spawn", "joinable", [.adt cbName .unit, hv_env, encodeTy .unit], none,
      .data (.adt "JoinHandle" .nat)⟩ M _)
  dsimp only [amgExtraSpecs]
  simp only [↓reduceIte, spawnExtraSpecs, magicSpecsOfCont, spawnContTbl]
  rw [condContSpec_run (GF := GF)]
  simp only [_root_.and_self, ↓reduceIte]
  rw [optContSpec_run (GF := GF), decodeTy_encode]
  dsimp only
  rw [optContSpec_run (GF := GF), hcb]
  dsimp only [spawnJoinableContSpec]
  imodintro
  iexists Φ_child
  isplitl [Hchild]
  · iintro %γt_child
    ihave Hc := Hchild $$ %γt_child
    inext
    iapply (wpWith_wand (MSpecs := MagicSpecs.ofDomainsFix amgBaseSpecs (amgExtraSpecs fnEnv) γt_child) (M := ⊤)) $$ [] Hc
    iintro %x Hx
    rcases x with ⟨r_hv, _⟩ | _ <;> iexact Hx
  · iintro %jid Htok
    imodintro; iexact Htok

private theorem wp_join_unit_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    [MutexGuardGpreS GF] [ArcGpreS GF] [SpawnGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) {γt : LLBC.ThreadId}
    {M : CoPset} {Φ_panic : IProp GF}
    (jid : Nat) (Φ_child : Option LLBC.DataVal → IProp GF) :
    ⊢@{IProp GF}
      joinToken jid .unit Φ_child -∗
      wpWith (amgMSpecs fnEnv γt) M Φ_panic
        (SpecE.call "join" "join" [.adt "JoinHandle" (.nat jid), encodeTy .unit]
          (.optData (LLBC.eraseTyDataLLBC .unit)))
        (fun opt => Φ_child (opt.map (LLBC.toDataValD (LLBC.eraseTyDataLLBC .unit)))) := by
  iintro Htok
  dsimp only [SpecE.call]
  rw [wpWith_trigger_inr (E := SpecE), amgMSpecs]
  iapply (MagicSpecs.ofDomainsFix_base amgBaseSpecs (amgExtraSpecs fnEnv) γt
    ⟨"join", "join", [.adt "JoinHandle" (.nat jid), encodeTy .unit], none,
      .optData (LLBC.eraseTyDataLLBC .unit)⟩ M _)
  dsimp only [amgBaseSpecs]
  simp only [show ¬ (("join" : String) = "mutex3") by decide,
    show ¬ (("join" : String) = "mutexguard") by decide,
    show ¬ (("join" : String) = "arc") by decide, ↓reduceIte]
  erw [show joinMagicSpecs.run
      ⟨"join", "join", [.adt "JoinHandle" (.nat jid), encodeTy .unit], none,
        .optData (LLBC.eraseTyDataLLBC .unit)⟩ M _ =
      (condContSpec (GF := GF) (("join" : String) = "join" ∧ ("JoinHandle" : String) = "JoinHandle")
        (optContSpec (decodeTy (encodeTy .unit)) fun τ =>
          joinContSpec jid τ (LLBC.eraseTyDataLLBC .unit) "join"
            [.adt "JoinHandle" (.nat jid), encodeTy .unit] none)).run M _ from rfl]
  rw [condContSpec_run (GF := GF)]
  simp only [_root_.and_self, ↓reduceIte]
  rw [optContSpec_run (GF := GF), decodeTy_encode]
  dsimp only [joinContSpec, hoareToContSpec, joinHoare]
  imodintro
  iexists Φ_child
  isplitl [Htok]
  · isplitl []; · ipureintro; rfl
    iexact Htok
  · iintro %opt HΦ
    imodintro; iexact HΦ

private def amgMutexPred {GF : BundledGFunctors} [AmgGpreS GF]
    (γ_main γ_child : _root_.Iris.GName) (hv : LLBCSharp.DataVal) : IProp GF := iprop%
  ∃ (m c n : Int), ⌜hv = .lit (.int n) ∧ n = m + c⌝ ∗ contribHalf γ_main m ∗ contribHalf γ_child c

private theorem amgMutexPred_timeless {GF : BundledGFunctors} [AmgGpreS GF]
    (γ_main γ_child : _root_.Iris.GName) (hv : LLBCSharp.DataVal) :
    BI.Timeless (PROP := IProp GF) (amgMutexPred γ_main γ_child hv) := by
  unfold amgMutexPred
  repeat first
    | (refine @BI.exists_timeless _ _ _ _ ?_; intro _)
    | (refine @BI.sep_timeless _ _ _ _ ?_ ?_)
    | infer_instance

private theorem fupd_wpWith_apply {hlc : HasLC} {GF : BundledGFunctors} [_root_.Iris.InvGS_gen hlc GF]
    {E : Effect} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    {R : Type _} (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    (|={M}=> wpWith MSpecs M Φ_panic t Φ) ⊢ wpWith MSpecs M Φ_panic t Φ := by
  rw [fupd_wpWith]

private theorem wp_amg_worker {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF]
    [MutexGuardGpreS GF] [ArcGpreS GF] [SpawnGpreS GF] [AmgGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId) (Φ_panic : IProp GF)
    (arcid cid mid γ_u γ_main γ_child : Nat) :
    ⊢@{IProp GF}
      ArcCtx (.adt (mutexSpec .int)) arcid
        (LLBCSharp.toDataVal (toSymbolicTy (.adt (mutexSpec .int))) mid) -∗
      _root_.Iris.CancelableInvariant.cinv (userAmgN .@ mid) γ_u
        (scopeMutexBody3 mid (amgMutexPred γ_main γ_child) iprop(True)) -∗
      _root_.Iris.CancelableInvariant.own γ_u (1 : _root_.Iris.Qp).half -∗
      contribHalf γ_child 0 -∗
      wpWith (amgMSpecs fnEnv γt) ⊤ Φ_panic (amg_worker (arcid, cid))
        (fun _ => iprop(_root_.Iris.CancelableInvariant.own γ_u (1 : _root_.Iris.Qp).half ∗
          contribHalf γ_child 50)) := by
  have hm := amgMSpecs_mutexGuardMagicSpecsIn (hlc := hlc) (GF := GF) fnEnv γt
  have ha := amgMSpecs_arcMagicSpecsIn (hlc := hlc) (GF := GF) fnEnv γt
  have htrue_tl : BI.Timeless (PROP := IProp GF) iprop(True) := inferInstance
  iintro #Harc #Hcu Hou Hc0
  dsimp only [amg_worker]
  -- 1. `arc_deref`
  itree_steps
  wp_bind
  wp_apply (wp_arc_deref_trigger ha (.adt (mutexSpec .int))
    (eraseTyData (toSymbolicTy (.adt (mutexSpec .int))))
    (arcid, cid) mid rfl rfl) $$ Harc
  iintro %z_m %hz_m
  have hz_m_nat : ArcLib.dataToEraseTy (toSymbolicTy (.adt (mutexSpec .int))) z_m = mid := by
    rw [hz_m]; rfl
  itree_steps
  erw [hz_m_nat]
  -- 2. `mutex_lock`: `lock_enter` (scoped) + `mutexguard.new`
  wp_bind
  wp_apply (wp_mutex3_lock_enter_scoped_trigger hm .int mid γ_u
    (1 : _root_.Iris.Qp).half (amgMutexPred γ_main γ_child) iprop(True)
    (amgMutexPred_timeless γ_main γ_child) htrue_tl) $$ Hcu Hou []
  · ipureintro; trivial
  iintro %z_enter ⟨%hdt_enter, Hou', HP⟩
  iunfold amgMutexPred at HP
  icases HP with ⟨%m_inv, %c_inv, %n_cur, %⟨hn_eq, hsum⟩, Hm_inv, Hc_inv⟩
  icases contrib_agree $$ Hc0 Hc_inv with %hc_eq
  subst hc_eq
  have hn_eq_m : n_cur = m_inv := by omega
  subst hn_eq_m
  have hhv_n : LLBC.toDataValD (eraseTyData (toSymbolicTy .int)) z_enter = .lit (.int n_cur) := by
    simpa [toSymbolicTy] using hn_eq
  have hhv_z : LLBCSharp.toDataVal (toSymbolicTy .int)
      (UnsafeCellLib.dataToEraseTy (toSymbolicTy .int) z_enter) = .lit (.int n_cur) := by
    rw [UnsafeCellLib.toDataVal_dataToEraseTy]; exact hhv_n
  itree_steps
  erw [hhv_z]
  wp_bind
  wp_apply (wp_mutexguard_new_trigger hm .int mid (.lit (.int n_cur)))
  iintro %p_g ⟨%hp1_eq, Hmg, Htok⟩
  rcases p_g with ⟨mid1, mgid1⟩
  dsimp only at hp1_eq
  rw [hp1_eq]
  itree_steps
  -- 3. `guard_deref_mut`: `mut_enter` + `mut_exit`
  wp_bind
  wp_apply (wp_guard_mut_enter_trigger hm .int mid mgid1 (.lit (.int n_cur))) $$ Hmg
  iintro %r_cur %hr_cur
  have hr_eq : UnsafeCellLib.dataToEraseTy (toSymbolicTy .int) r_cur = n_cur := by
    change LLBCSharp.fromDataValD (eraseTyData (toSymbolicTy .int))
      (LLBC.toDataValD (eraseTyData (toSymbolicTy .int)) r_cur) = n_cur
    rw [hr_cur]; rfl
  itree_steps
  erw [hr_eq]
  wp_bind
  wp_apply (wp_guard_mut_exit_trigger hm mid mgid1 (.lit (.int (n_cur + 50))))
  iintro %_ Hmg'
  itree_steps
  -- 4. `guard_drop`: `mutexguard.drop` + `lock_exit` (scoped)
  wp_bind
  wp_apply (wp_guard_drop_call_trigger hm .int mid mgid1 (.lit (.int (n_cur + 50)))) $$ Hmg' Htok
  iintro %r_fin %hr_fin
  have hhv_fin : LLBCSharp.toDataVal (toSymbolicTy .int)
      (UnsafeCellLib.dataToEraseTy (toSymbolicTy .int) r_fin) = .lit (.int (n_cur + 50)) := by
    rw [UnsafeCellLib.toDataVal_dataToEraseTy]; exact hr_fin
  itree_steps
  erw [hhv_fin]
  wp_bind
  iapply fupd_wpWith_apply
  imod (contrib_update (50 : Int)) $$ Hc0 Hc_inv with ⟨Hc_50, Hc_50_inv⟩
  imodintro
  ihave HP_new : amgMutexPred γ_main γ_child (.lit (.int (n_cur + 50))) $$ [Hm_inv Hc_50_inv]
  · iunfold amgMutexPred
    iexists n_cur, 50, (n_cur + 50)
    isplitl []; · ipureintro; exact ⟨rfl, rfl⟩
    iframe Hm_inv Hc_50_inv
  have hdt_new : LLBCSharp.DataValHasTy (.lit (.int (n_cur + 50))) (eraseTyData (toSymbolicTy .int)) := by
    simp [toSymbolicTy]; constructor
  wp_apply (wp_mutex3_lock_exit_scoped_trigger hm .int mid γ_u
    (1 : _root_.Iris.Qp).half (amgMutexPred γ_main γ_child) iprop(True)
    (amgMutexPred_timeless γ_main γ_child) htrue_tl
    (.lit (.int (n_cur + 50)))) $$ [] Hcu Hou' HP_new
  · ipureintro; exact hdt_new
  iintro %_ ⟨Hou'', _⟩
  itree_steps
  -- 5. `arc_drop` + `ret`
  wp_bind
  wp_apply (wp_arc_drop_trigger ha (.adt (mutexSpec .int)) (arcid, cid) mid rfl) $$ Harc
  iintro %_ _
  itree_steps
  iframe Hou'' Hc_50

private theorem wp_amg_worker_call {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    [MutexGuardGpreS GF] [ArcGpreS GF] [SpawnGpreS GF] [AmgGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId) (Φ_panic : IProp GF)
    (pa2 : Nat × Nat) (mid γ_u γ_main γ_child : Nat) :
    ⊢@{IProp GF}
      ArcCtx (.adt (mutexSpec .int)) pa2.1 (.adt "Mutex" (.nat mid)) -∗
      _root_.Iris.CancelableInvariant.cinv (userAmgN .@ mid) γ_u
        (scopeMutexBody3 mid (amgMutexPred γ_main γ_child) iprop(True)) -∗
      _root_.Iris.CancelableInvariant.own γ_u (1 : _root_.Iris.Qp).half -∗
      contribHalf γ_child 0 -∗
      wpWith (amgMSpecs fnEnv γt) ⊤ Φ_panic
        (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl amgWorkerDecl) amg_worker
          [LLBCSharp.toDataVal (arcCloneSigOf (.adt (mutexSpec .int))).toSymbolicStub.retTy pa2])
        (fun
          | .inl (_, _) => iprop(_root_.Iris.CancelableInvariant.own γ_u (1 : _root_.Iris.Qp).half ∗
              contribHalf γ_child 50)
          | .inr _ => Φ_panic) := by
  iintro #Harc #Hcu Hou Hc0
  have h_sem :
      LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl amgWorkerDecl) amg_worker
        [LLBCSharp.toDataVal (arcCloneSigOf (.adt (mutexSpec .int))).toSymbolicStub.retTy pa2] =
      ITree.bind (amg_worker pa2).catchUnwind (fun
        | .inl () => ITree.ret (.inl (LLBCSharp.DataVal.unit, []))
        | .inr () => ITree.ret (.inr [])) := by
    dsimp only [LLBCSharp.wrapFnToSem]
    have harg_tup : LLBCSharp.ofDataTuple
        (List.map Prod.snd (LLBCSharp.toSymbolicFunDecl amgWorkerDecl).params)
        [LLBCSharp.toDataVal (arcCloneSigOf (.adt (mutexSpec .int))).toSymbolicStub.retTy pa2] =
        some pa2 := by cases pa2; rfl
    have hmut_f : (LLBCSharp.toSymbolicFunDecl amgWorkerDecl).hasNonStaticMutSignature = Bool.false := rfl
    rw [harg_tup, hmut_f]
    simp only [Bool.false_eq_true, ↓reduceIte]
    congr 1
    funext s
    cases s with
    | inl u => cases u; rfl
    | inr u => cases u; rfl
  rw [h_sem, wpWith_bind_eq, wpWith_catchUnwind_eq]
  dsimp only
  iapply (wpWith_wand (MSpecs := amgMSpecs fnEnv γt) (M := ⊤)
    (Φ_panic := _)
    (Φ₁ := fun _ => iprop(_root_.Iris.CancelableInvariant.own γ_u (1 : _root_.Iris.Qp).half ∗ contribHalf γ_child 50))
    (t := amg_worker pa2)) $$ [] [Hcu Hou Hc0]
  · iintro %u ⟨Hou', Hc50⟩
    cases u
    rw [wpWith_ret]
    dsimp only
    imodintro; iframe Hou' Hc50
  · iapply (wp_amg_worker fnEnv γt _ pa2.1 pa2.2 mid γ_u γ_main γ_child) $$ [] Hcu Hou Hc0
    irevert Harc
    rw [show (LLBCSharp.DataVal.adt "Mutex" (.nat mid) : LLBCSharp.DataVal) =
      LLBCSharp.toDataVal (toSymbolicTy (.adt (mutexSpec .int))) mid from rfl]
    iintro #Harc; iexact Harc

private theorem wp_arc_mutex_guard_spawn_main {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    [MutexGuardGpreS GF] [ArcGpreS GF] [SpawnGpreS GF] [AmgGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE)
    (hworker_fn : fnEnv "amg_worker" =
      some (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl amgWorkerDecl) amg_worker))
    (γt : LLBC.ThreadId) :
    ⊢@{IProp GF}
      wp (amgMSpecs fnEnv γt) ⊤
        (arc_mutex_guard_spawn_main ()) (fun r => iprop(⌜r = 130⌝)) := by
  have hm := amgMSpecs_mutexGuardMagicSpecsIn (hlc := hlc) (GF := GF) fnEnv γt
  have ha := amgMSpecs_arcMagicSpecsIn (hlc := hlc) (GF := GF) fnEnv γt
  have htrue_tl : BI.Timeless (PROP := IProp GF) iprop(True) := inferInstance
  ihave #Hdt0 : ⌜LLBCSharp.DataValHasTy (LLBCSharp.toDataVal (toSymbolicTy .int) (0 : Int))
      (LLBCSharp.eraseTyData (toSymbolicTy .int))⌝ $$ []
  · ipureintro; exact dataValHasTy_toDataVal_int 0
  unfold LeanDev.ITree.Iris.wp
  dsimp only [arc_mutex_guard_spawn_main]
  -- 1. `mutex_new 0`
  mg_steps
  wp_bind
  wp_apply (wp_mutex3_new_trigger hm .int (0 : Int)) $$ Hdt0
  iintro %mid ⟨Hmod, Hlf⟩
  change Nat at mid
  dsimp only
  mg_steps
  iclear Hdt0
  have hhv_0_eq : LLBCSharp.toDataVal (toSymbolicTy .int) (0 : Int) = .lit (.int 0) := rfl
  irevert Hmod
  rw [hhv_0_eq]
  iintro Hmod
  -- Allocate ghost contributions + CancelableInvariant
  wp_bind
  iapply fupd_wpWith_apply
  imod (contrib_alloc (GF := GF) 0) with ⟨%γ_main, Hm_inv0, Hm_ext0⟩
  imod (contrib_alloc (GF := GF) 0) with ⟨%γ_child, Hc_inv0, Hc_ext0⟩
  ihave HP0 : amgMutexPred γ_main γ_child (.lit (.int 0)) $$ [Hm_inv0 Hc_inv0]
  · iunfold amgMutexPred
    iexists 0, 0, 0
    isplitl []; · ipureintro; exact ⟨rfl, rfl⟩
    iframe Hm_inv0 Hc_inv0
  imod (_root_.Iris.CancelableInvariant.alloc_cofinite [] ⊤ (userAmgN .@ mid))
    with ⟨%γ_u, _, Ho_u_full, Halloc_u⟩
  imod Halloc_u $$ %(scopeMutexBody3 mid (amgMutexPred γ_main γ_child) iprop(True))
      [Hlf Hmod HP0] with #Hcu
  · inext; iunfold scopeMutexBody3; ileft
    iexists (.lit (.int 0)); iframe Hlf Hmod HP0
  have ho_u_comb := Fractional.fractional
    (Φ := fun q => _root_.Iris.CancelableInvariant.own (GF := GF) γ_u q)
    (1 : _root_.Iris.Qp).half (1 : _root_.Iris.Qp).half
  rw [_root_.Iris.Qp.half_add_half] at ho_u_comb
  icases ho_u_comb.mp $$ Ho_u_full with ⟨Ho_u_main, Ho_u_child⟩
  imodintro
  let mid_e : LLBCSharp.eraseTy (toSymbolicTy (.adt (mutexSpec .int))) := mid
  -- 2. `arc_new`
  wp_apply (wp_arc_new_trigger ha (.adt (mutexSpec .int)) mid_e)
  iintro %pa1 #Harc1
  dsimp only
  mg_steps
  -- 3. `arc_clone`
  wp_bind
  wp_apply (wp_arc_clone_trigger ha (.adt (mutexSpec .int)) pa1 mid_e rfl) $$ Harc1
  iintro %pa2 ⟨%hpa2_eq, #Harc2⟩
  dsimp only
  mg_steps
  -- 4. `spawn_worker`
  wp_bind
  let Φ_child : Option LLBC.DataVal → IProp GF := fun opt =>
    match opt with
    | some _ =>
      iprop(_root_.Iris.CancelableInvariant.own γ_u (1 : _root_.Iris.Qp).half ∗ contribHalf γ_child 50)
    | none => iprop(False)
  wp_apply (wp_spawn_unit_trigger fnEnv "amg_worker"
    (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl amgWorkerDecl) amg_worker)
    hworker_fn (LLBCSharp.toDataVal (arcCloneSigOf (.adt (mutexSpec .int))).toSymbolicStub.retTy pa2)
    Φ_child) $$ [Ho_u_child Hc_ext0]
  · iintro %γt_child !>
    dsimp only [Φ_child]
    iapply (wp_amg_worker_call fnEnv γt_child iprop(False)
      pa2 mid γ_u γ_main γ_child) $$ [Harc2] Hcu Ho_u_child Hc_ext0
    rw [hpa2_eq]
    irevert Harc1
    rw [show LLBCSharp.toDataVal (toSymbolicTy (.adt (mutexSpec .int))) mid_e =
      (.adt "Mutex" (.nat mid) : LLBCSharp.DataVal) from rfl]
    iintro #Harc1; iexact Harc1
  iintro %jid Htok_ju
  dsimp only
  mg_steps
  -- 5. main mutates `+80`
  wp_bind
  wp_apply (wp_arc_deref_trigger ha (.adt (mutexSpec .int))
    (eraseTyData (toSymbolicTy (.adt (mutexSpec .int)))) pa1 mid_e rfl rfl) $$ Harc1
  iintro %zm1 %hzm1
  have hzm1_nat : ArcLib.dataToEraseTy (toSymbolicTy (.adt (mutexSpec .int))) zm1 = mid := by
    rw [hzm1]; rfl
  mg_steps
  erw [hzm1_nat]
  wp_bind
  wp_apply (wp_mutex3_lock_enter_scoped_trigger hm .int mid γ_u
    (1 : _root_.Iris.Qp).half (amgMutexPred γ_main γ_child) iprop(True)
    (amgMutexPred_timeless γ_main γ_child) htrue_tl) $$ Hcu Ho_u_main []
  · ipureintro; trivial
  iintro %ze1 ⟨_, Hou_m1, HP1⟩
  iunfold amgMutexPred at HP1
  icases HP1 with ⟨%m1, %c1, %n1, %⟨hn1_eq, hsum1⟩, Hm1_inv, Hc1_inv⟩
  icases contrib_agree $$ Hm_ext0 Hm1_inv with %hm1_eq
  subst hm1_eq
  have hn1_eq_c1 : n1 = c1 := by omega
  subst n1
  have hhv_n1 : LLBC.toDataValD (eraseTyData (toSymbolicTy .int)) ze1 = .lit (.int c1) := by
    simpa [toSymbolicTy] using hn1_eq
  have hhv_z1 : LLBCSharp.toDataVal (toSymbolicTy .int)
      (UnsafeCellLib.dataToEraseTy (toSymbolicTy .int) ze1) = .lit (.int c1) := by
    rw [UnsafeCellLib.toDataVal_dataToEraseTy]; exact hhv_n1
  mg_steps
  erw [hhv_z1]
  wp_bind
  wp_apply (wp_mutexguard_new_trigger hm .int mid (.lit (.int c1)))
  iintro %pg1 ⟨%hpg1_eq, Hmg1, Htok1⟩
  rcases pg1 with ⟨mid_pg1, mgid_pg1⟩
  dsimp only at hpg1_eq
  rw [hpg1_eq]
  mg_steps
  wp_bind
  wp_apply (wp_guard_mut_enter_trigger hm .int mid mgid_pg1 (.lit (.int c1))) $$ Hmg1
  iintro %rc1 %hrc1
  have hrc1_eq : UnsafeCellLib.dataToEraseTy (toSymbolicTy .int) rc1 = c1 := by
    change LLBCSharp.fromDataValD (eraseTyData (toSymbolicTy .int))
      (LLBC.toDataValD (eraseTyData (toSymbolicTy .int)) rc1) = c1
    rw [hrc1]; rfl
  mg_steps
  erw [hrc1_eq]
  wp_bind
  wp_apply (wp_guard_mut_exit_trigger hm mid mgid_pg1 (.lit (.int (c1 + 80))))
  iintro %_ Hmg1'
  mg_steps
  wp_bind
  wp_apply (wp_guard_drop_call_trigger hm .int mid mgid_pg1 (.lit (.int (c1 + 80)))) $$ Hmg1' Htok1
  iintro %rfin1 %hrfin1
  have hhv_fin1 : LLBCSharp.toDataVal (toSymbolicTy .int)
      (UnsafeCellLib.dataToEraseTy (toSymbolicTy .int) rfin1) = .lit (.int (c1 + 80)) := by
    rw [UnsafeCellLib.toDataVal_dataToEraseTy]; exact hrfin1
  mg_steps
  erw [hhv_fin1]
  wp_bind
  imod (contrib_update (80 : Int)) $$ Hm_ext0 Hm1_inv with ⟨Hm_ext80, Hm_inv80⟩
  ihave HP1_new : amgMutexPred γ_main γ_child (.lit (.int (c1 + 80))) $$ [Hm_inv80 Hc1_inv]
  · iunfold amgMutexPred
    iexists 80, c1, (c1 + 80)
    isplitl []; · ipureintro; exact ⟨rfl, by omega⟩
    iframe Hm_inv80 Hc1_inv
  have hdt_new1 : LLBCSharp.DataValHasTy (.lit (.int (c1 + 80))) (eraseTyData (toSymbolicTy .int)) := by
    simp [toSymbolicTy]; constructor
  wp_apply (wp_mutex3_lock_exit_scoped_trigger hm .int mid γ_u
    (1 : _root_.Iris.Qp).half (amgMutexPred γ_main γ_child) iprop(True)
    (amgMutexPred_timeless γ_main γ_child) htrue_tl
    (.lit (.int (c1 + 80)))) $$ [] Hcu Hou_m1 HP1_new
  · ipureintro; exact hdt_new1
  iintro %_ ⟨Hou_m2, _⟩
  mg_steps
  -- 6. `join_unit`
  wp_bind
  wp_apply (wp_join_unit_trigger fnEnv jid Φ_child) $$ Htok_ju
  iintro %opt_j HΦ_j
  cases opt_j with
  | none =>
    irevert HΦ_j; dsimp only [Option.map, Φ_child]; iintro %hbad
    cases hbad
  | some r_u =>
    irevert HΦ_j; dsimp only [Option.map, Φ_child]; iintro ⟨Hou_c, Hc_ext50⟩
    mg_steps
    -- 7. final lock + `guard_deref` -> `130` + `guard_drop` + `arc_drop`
    wp_bind
    wp_apply (wp_arc_deref_trigger ha (.adt (mutexSpec .int))
      (eraseTyData (toSymbolicTy (.adt (mutexSpec .int)))) pa1 mid_e rfl rfl) $$ Harc1
    iintro %zm2 %hzm2
    have hzm2_nat : ArcLib.dataToEraseTy (toSymbolicTy (.adt (mutexSpec .int))) zm2 = mid := by
      rw [hzm2]; rfl
    mg_steps
    erw [hzm2_nat]
    wp_bind
    wp_apply (wp_mutex3_lock_enter_scoped_trigger hm .int mid γ_u
      (1 : _root_.Iris.Qp).half (amgMutexPred γ_main γ_child) iprop(True)
      (amgMutexPred_timeless γ_main γ_child) htrue_tl) $$ Hcu Hou_m2 []
    · ipureintro; trivial
    iintro %ze2 ⟨_, Hou_m3, HP2⟩
    iunfold amgMutexPred at HP2
    icases HP2 with ⟨%m2, %c2, %n2, %⟨hn2_eq, hsum2⟩, Hm2_inv, Hc2_inv⟩
    icases contrib_agree $$ Hm_ext80 Hm2_inv with %hm2_eq
    icases contrib_agree $$ Hc_ext50 Hc2_inv with %hc2_eq
    subst hm2_eq; subst hc2_eq
    obtain rfl : n2 = 130 := by omega
    have hhv_n2 : LLBC.toDataValD (eraseTyData (toSymbolicTy .int)) ze2 = .lit (.int 130) := by
      simpa [toSymbolicTy] using hn2_eq
    have hhv_z2 : LLBCSharp.toDataVal (toSymbolicTy .int)
        (UnsafeCellLib.dataToEraseTy (toSymbolicTy .int) ze2) = .lit (.int 130) := by
      rw [UnsafeCellLib.toDataVal_dataToEraseTy]; exact hhv_n2
    mg_steps
    erw [hhv_z2]
    wp_bind
    wp_apply (wp_mutexguard_new_trigger hm .int mid (.lit (.int 130)))
    iintro %pg2 ⟨%hpg2_eq, Hmg2, Htok2⟩
    rcases pg2 with ⟨mid_pg2, mgid_pg2⟩
    dsimp only at hpg2_eq
    rw [hpg2_eq]
    mg_steps
    wp_bind
    wp_apply (wp_guard_deref_call_trigger hm .int mid mgid_pg2 (.lit (.int 130))) $$ Hmg2
    iintro %r_read ⟨%hr_read, Hmg2'⟩
    have hr_read_eq : UnsafeCellLib.dataToEraseTy (toSymbolicTy .int) r_read = (130 : Int) := by
      change LLBCSharp.fromDataValD (eraseTyData (toSymbolicTy .int))
        (LLBC.toDataValD (eraseTyData (toSymbolicTy .int)) r_read) = (130 : Int)
      rw [hr_read]; rfl
    mg_steps
    erw [hr_read_eq]
    wp_bind
    wp_apply (wp_guard_drop_call_trigger hm .int mid mgid_pg2 (.lit (.int 130))) $$ Hmg2' Htok2
    iintro %rfin2 %hrfin2
    have hhv_fin2 : LLBCSharp.toDataVal (toSymbolicTy .int)
        (UnsafeCellLib.dataToEraseTy (toSymbolicTy .int) rfin2) = .lit (.int 130) := by
      rw [UnsafeCellLib.toDataVal_dataToEraseTy]; exact hrfin2
    mg_steps
    erw [hhv_fin2]
    wp_bind
    ihave HP2_new : amgMutexPred γ_main γ_child (.lit (.int 130)) $$ [Hm2_inv Hc2_inv]
    · iunfold amgMutexPred
      iexists 80, 50, 130
      isplitl []; · ipureintro; exact ⟨rfl, rfl⟩
      iframe Hm2_inv Hc2_inv
    have hdt_new2 : LLBCSharp.DataValHasTy (.lit (.int 130)) (eraseTyData (toSymbolicTy .int)) := by
      simp [toSymbolicTy]; constructor
    wp_apply (wp_mutex3_lock_exit_scoped_trigger hm .int mid γ_u
      (1 : _root_.Iris.Qp).half (amgMutexPred γ_main γ_child) iprop(True)
      (amgMutexPred_timeless γ_main γ_child) htrue_tl
      (.lit (.int 130))) $$ [] Hcu Hou_m3 HP2_new
    · ipureintro; exact hdt_new2
    iintro %_ ⟨Hou_m4, _⟩
    mg_steps
    wp_bind
    ihave Hdrop := wp_arc_drop_trigger (hlc := hlc) (GF := GF) ha
      (M := ⊤) (Φ_panic := iprop(False))
      (.adt (mutexSpec .int)) (pa1.fst, pa1.snd) mid_e rfl $$ Harc1
    iapply (wpWith_wand (MSpecs := amgMSpecs fnEnv γt) (M := ⊤)) $$ [] Hdrop
    iintro %_ _
    erw [wpWithAbort_ret]
    imodintro; ipureintro; rfl

private theorem amgLinkedProg_borrow_checks :
    ∀ fd ∈ amgLinkedProg.safeFuns, ∃ f_sem, amgLinkedProg.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested amgLinkedProg.toSymbolicProg amgLinkedProg.fnEnv
        fd.toSymbolicFunDecl f_sem := by
  intro fd hfd
  simp only [amgLinkedProg, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    _root_.or_false] at hfd
  rcases hfd with rfl | rfl
  · exact ⟨_, rfl, .inl amg_worker_borrowChecksSem⟩
  · exact ⟨_, rfl, .inl arc_mutex_guard_spawn_main_borrowChecksSem⟩

private theorem amgLinkedProg_safe_sound {hlc : HasLC} {st : _root_.Iris.Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    (MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE) :
    SafeFnBodySoundNestedProp st GF amgLinkedProg MSpecs :=
  safeFnBodySoundNestedProp_of_stage1b MSpecs amgExternFuns_wf (by decide)
    amgLinkedProg_borrow_checks

/-- End-to-end Iris `.NotStuck` `PL` adequacy theorem for Client 3 (`arc_mutex_guard_spawn_main`,
    returning `.val [.lit (.int 130)]`). -/
theorem arc_mutex_guard_spawn_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "arc_mutex_guard_spawn_main" [])
      (initPLProgRtState amgLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 130)]) := by
  let hAll : Nonempty (AmgAllGpreS AmgS) := ⟨instAmgAllGpreS_AmgS⟩
  let instAll : AmgAllGpreS AmgS := chosenAmgAllGpreS AmgS hAll
  refine pl_adequate_lit_of_linkedProgNested_wp_gen
    (GF := AmgS) (lp := amgLinkedProg)
    (by decide) amgExternFuns_wf amgLinkedProg_borrow_checks
    (sig := arcMutexGuardSpawnMainDecl.sig) (.int 130)
    rfl rfl rfl
    (f_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl arcMutexGuardSpawnMainDecl)
      arc_mutex_guard_spawn_main)
    rfl (fun {inst} γt => ?_)
  let MSpecs : LLBC.ThreadId → MagicSpecs AmgS SpecE := fun γt' =>
    @amgMSpecs .hasLC AmgS (lpNestedGS amgLinkedProg)
      instAll.toMutexGuard instAll.toArc instAll.toSpawn
      (@PL.Iris.PLGS.invGS .hasLC AmgS _) amgLinkedProg.fnEnv γt'
  imodintro
  iexists MSpecs
  isplitl []
  · ipureintro
    exact ⟨amgLinkedProg_safe_sound MSpecs, fun ef hef => amgLinkedProg_externs_sound ef hef⟩
  · have hwrap :
        LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl arcMutexGuardSpawnMainDecl)
            arc_mutex_guard_spawn_main [] =
          ITree.bind (arc_mutex_guard_spawn_main ()).catchUnwind (fun
            | .inl r => .ret (.inl (.lit (.int r), []))
            | .inr () => .ret (.inr [])) :=
      wrapFnToSem_nil_int_eq rfl rfl HEq.rfl
    rw [hwrap]
    iapply (wp_bind_catchUnwind_lit_of_wp .int 130 (MSpecs γt) ⊤ (arc_mutex_guard_spawn_main ())
      (fun _ => rfl))
    iapply (@wp_arc_mutex_guard_spawn_main .hasLC AmgS (lpNestedGS amgLinkedProg)
      instAll.toMutexGuard instAll.toArc instAll.toSpawn instAll.toAmg
      amgLinkedProg.fnEnv rfl γt)

end Client3ArcSpawn

def example_unsafe_mutex_guard : IO Unit :=
  IO.println "UnsafeMutexGuard: mutex_guard_main, forget_guard_main, arc_mutex_guard_spawn_main (130) verified!"

end LeanDev.LLBC.UnsafeMutexGuard
