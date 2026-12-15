import LeanDev.Examples.Lib.MutexGuardSound
import LeanDev.Examples.NormITreeLhs
import LeanDev.Examples.NormITreeMulti
import LeanDev.UnsafeAutomationProj

/-!
# Looped `MutexGuard<'a, T>` Client (`loop_guard_main`) & End-to-End `PL` Adequacy

Verifies a looped `MutexGuard<'0, Int>` client (`loop_guard_main`) that allocates a `Mutex<Int>`,
acquires `MutexGuard<'0, Int>` once, repeatedly borrows `&'1 mut MutexGuard<'0, Int>` via
`guard_deref_mut` inside an LLBC `looping`/`break_n`/`continue_n` loop (chaining
`mergeParentChildWaits` updates and closing the loop fixpoint via `substSymB` on `MutexGuard`'s `symB`),
verifies `*guard_deref(&g) == 5`, drops the guard, and unwraps `mutex_into_inner(m) == 5` with a
closed Iris `.NotStuck` adequacy theorem.
-/

namespace LeanDev.LLBC.UnsafeMutexGuardLoop

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.IrisWP
open LeanDev.LLBC.UnsafeCellLib
open LeanDev.LLBC.MutexGuardLib
open LeanDev.UnsafeAutomation
open LeanDev.LLBC.NormITreeLhs
open LeanDev.LLBC.NormITreeMulti
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 1: Looped `MutexGuard` LLBC Program (`loop_guard_main`) -/

def LM_M    : TypedVar := Var.of "m" (.adt (mutexSpec .int))
def LM_R    : TypedVar := Var.of "r" (.ref 0 (.adt (mutexSpec .int)))
def LM_G    : TypedVar := Var.of "g" (.adt (mutexGuardSpec 0 .int))
def LM_K    : TypedVar := Var.of "k" .int
def LM_COND : TypedVar := Var.of "cond" .bool
def LM_GM   : TypedVar := Var.of "gm" (.refMut 1 (.adt (mutexGuardSpec 0 .int)))
def LM_P    : TypedVar := Var.of "p" (.refMut 1 .int)
def LM_GS   : TypedVar := Var.of "gs" (.ref 1 (.adt (mutexGuardSpec 0 .int)))
def LM_V    : TypedVar := Var.of "v" (.ref 1 .int)
def LM_U    : TypedVar := Var.of "u" .unit
def LM_FIN  : TypedVar := Var.of "fin" .int
def LM_C    : TypedVar := Var.of "c" .bool
def LM_RET  : TypedVar := Var.of "ret" .unit

def loopGuardMainDecl : LLBC.FunDecl :=
  { name := "loop_guard_main"
    regions := []
    params := []
    locals := [LM_M.decl, LM_R.decl, LM_G.decl, LM_K.decl, LM_COND.decl,
      LM_GM.decl, LM_P.decl, LM_GS.decl, LM_V.decl, LM_U.decl, LM_FIN.decl, LM_C.decl]
    retVar := LM_RET
    retTy := .unit
    body := seq [
      call LM_M "mutex_new" [i 0],
      LM_R.assign_to (LM_M.borrowed Shr),
      call LM_G "mutex_lock" [LM_R.moved],
      LM_K.assign_to (i 0),
      looping (seq [
        LM_COND.assign_to (LM_K.copied.eq (i 5)),
        ifthen LM_COND.copied
          (break_n 0)
          (seq [
            LM_GM.assign_to (LM_G.borrowed Mut),
            call LM_P "guard_deref_mut" [LM_GM.moved],
            (LM_P.toPlace.deref).assign_to (LM_P.toPlace.deref.copied.add (i 1)),
            LM_K.assign_to (LM_K.copied.add (i 1)),
            continue_n 0
          ])
      ]),
      LM_GS.assign_to (LM_G.borrowed Shr),
      call LM_V "guard_deref" [LM_GS.moved],
      LM_C.assign_to (LM_V.toPlace.deref.copied.eq (i 5)),
      call LM_U "guard_drop" [LM_G.moved],
      assert_ LM_C.copied,
      call LM_FIN "mutex_into_inner" [LM_M.moved],
      LM_C.assign_to (LM_FIN.copied.eq (i 5)),
      assert_ LM_C.copied,
      LM_RET.assign_to u,
      ret
    ] }

def loopMgSymProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg [loopGuardMainDecl] ++
    mgExternFuns.map (·.sig.toSymbolicStub)

private def loopMgCleanSymProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg [loopGuardMainDecl] ++
    [ (mutexNewSigOf .int "mutex_new").toSymbolicStub,
      (mutexIntoInnerSigOf .int "mutex_into_inner").toSymbolicStub,
      (mutexLockSigOf .int "mutex_lock").toSymbolicStub,
      (guardDerefMutSigOf .int "guard_deref_mut").toSymbolicStub,
      (guardDerefSigOf .int "guard_deref").toSymbolicStub,
      (guardDropSigOf .int "guard_drop").toSymbolicStub ]

private theorem tyInt_sym_hasBorrows_false : (toSymbolicTy .int).hasBorrows = Bool.false := rfl
private theorem tyInt_hasBorrows_false : LLBC.Ty.int.hasBorrows = Bool.false := rfl
private theorem tyInt_containsRegion_false (ρ : LLBC.RegionVar) :
    LLBC.Ty.int.containsRegion ρ = Bool.false := rfl

@[irreducible] private noncomputable def loopGuardDerefMutSem : LLBCSharp.FnSem SpecE :=
  (guardDerefMutExternOf .int tyInt_sym_hasBorrows_false "guard_deref_mut"
    tyInt_hasBorrows_false tyInt_containsRegion_false).fSem

private noncomputable def loopMgCleanFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [ ("mutex_new", (mutex3NewExternOf .int "mutex_new").toNested.fSem),
      ("mutex_into_inner", (mutex3IntoInnerExternOf .int "mutex_into_inner").toNested.fSem),
      ("mutex_lock", (mutex3LockExternOf .int tyInt_sym_hasBorrows_false "mutex_lock").toNested.fSem),
      ("guard_deref_mut", loopGuardDerefMutSem),
      ("guard_deref", (guardDerefExternOf .int tyInt_sym_hasBorrows_false "guard_deref").toNested.fSem),
      ("guard_drop", (guardDropExternOf .int tyInt_sym_hasBorrows_false "guard_drop").toNested.fSem) ]
    fun _ => none

set_option maxRecDepth 2048 in
private theorem loop_guard_main_synth_isSome :
    (LLBCSharp.synthesizeFunSemITree? (fun _ _ => none)
      loopMgCleanSymProg loopMgCleanFnEnv
      (LLBCSharp.toSymbolicFunDecl loopGuardMainDecl) 60 (fun _ => false)).isSome = Bool.true :=
  rfl

noncomputable def loop_guard_main_sem : LLBCSharp.FnSem SpecE :=
  (LLBCSharp.synthesizeFunSemITree? (fun _ _ => none)
    loopMgCleanSymProg loopMgCleanFnEnv
    (LLBCSharp.toSymbolicFunDecl loopGuardMainDecl) 60 (fun _ => false)).get
    loop_guard_main_synth_isSome

set_option maxRecDepth 2048 in
private noncomputable def loop_guard_main_body :
    ITree (BaseE ⊕ₑ SpecE) (LLBCSharp.FnOutcome SpecE) := by
  mk_multi_caller_body (loop_guard_main_sem [])

set_option maxRecDepth 2048 in
private theorem loop_guard_main_body_eq :
    loop_guard_main_sem [] = loop_guard_main_body := rfl

noncomputable def loopMgLinkedProg : LinkedProgNested SpecE :=
  { externFuns := mgExternFuns
    safeFuns := [LLBCSharp.SafeFunDecl.ofDecl loopGuardMainDecl]
    safeFnEnv := LLBCSharp.buildFnEnv
      [ ("loop_guard_main", loop_guard_main_sem) ]
      fun _ => none
    adtEnv := fun {_ _ _} => dynMutexGuardAdtEnv
    adtEnv_wf := fun {_ _ _} => dynMutexGuardAdtEnv_wf }

theorem loop_guard_main_borrowChecksSem :
    LLBCSharp.BorrowChecksSem loopMgLinkedProg.toSymbolicProg loopMgLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl loopGuardMainDecl)
      loop_guard_main_sem := by
  have h : LLBCSharp.synthesizeFunSemITree? (fun _ _ => none)
      loopMgCleanSymProg loopMgCleanFnEnv
      (LLBCSharp.toSymbolicFunDecl loopGuardMainDecl) 60 (fun _ => false) =
      some loop_guard_main_sem := (Option.some_get loop_guard_main_synth_isSome).symm
  have hprog : loopMgCleanSymProg = loopMgLinkedProg.toSymbolicProg := rfl
  rw [← hprog]
  refine LLBCSharp.BorrowChecksSem.congr_fnEnv (fun fn hc => ?_)
    (LLBCSharp.borrowChecksSem_of_synthesizeFunSemITree? h)
  have hmem : fn ∈ (LLBCSharp.toSymbolicFunDecl loopGuardMainDecl).body.calledFuns :=
    LLBCSharp.Stmt.callsFun?_mem_calledFuns _ fn hc
  have hcf : (LLBCSharp.toSymbolicFunDecl loopGuardMainDecl).body.calledFuns =
      ["mutex_new", "mutex_lock", "guard_deref_mut", "guard_deref", "guard_drop",
        "mutex_into_inner"] := rfl
  rw [hcf] at hmem
  rcases List.mem_cons.mp hmem with rfl | hmem'
  · rfl
  rcases List.mem_cons.mp hmem' with rfl | hmem'
  · rfl
  rcases List.mem_cons.mp hmem' with rfl | hmem'
  · dsimp only [loopMgLinkedProg, loopMgCleanFnEnv, LLBCSharp.buildFnEnv, LinkedProgNested.fnEnv,
      mgExternFuns, List.map]; unfold loopGuardDerefMutSem; rfl
  rcases List.mem_cons.mp hmem' with rfl | hmem'
  · rfl
  rcases List.mem_cons.mp hmem' with rfl | hmem'
  · rfl
  rcases List.mem_cons.mp hmem' with rfl | hmem'
  · rfl
  cases hmem'

/-! ## Section 2: `ExternFunNested.fSem` Helpers, Loop `WP` & `.NotStuck` Adequacy -/

private theorem wpWith_mg_mutex_new_fSem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (n : Int) (Q : LLBCSharp.FnOutcome SpecE → IProp GF) :
    ⊢@{IProp GF}
      (∀ mid : Nat,
        mutex3Model mid (1 : _root_.Iris.Qp).half (.lit (.int n), 0) -∗
        mutex3LockFlag mid (1 : _root_.Iris.Qp).half false -∗
        Q (.inl (.adt "Mutex" (.nat mid), []))) -∗
      wpWith MSpec M Φ_panic
        ((mutex3NewExternOf .int "mutex_new").toNested.fSem [.lit (.int n)]) Q := by
  iintro HQ
  have heq : (mutex3NewExternOf .int "mutex_new").toNested.fSem [.lit (.int n)] =
      ITree.bind (mutex3NewCore .int n).catchUnwind (fun s =>
        Sum.casesOn (motive := fun _ => ITree (BaseE ⊕ₑ SpecE) (LLBCSharp.FnOutcome SpecE)) s
          (fun mid => .ret (.inl (.adt "Mutex" (.nat mid), [])))
          (fun _ => .ret (.inr []))) := by
    dsimp only [mutex3NewExternOf, ExternFun.toNested, ExternFun.ofFnLean]
    exact LLBCSharp.wrapFnToSem_toDataTuple_tier1 (mutexNewSigOf .int "mutex_new").toSymbolicStub
      (mutex3NewFnOf .int "mutex_new") rfl n
  rw [heq, wpWith_bind_eq, wpWith_catchUnwind_eq]
  have h1 := wp_mutex3_new_trigger (hlc := hlc) (GF := GF) hm (M := M) (Φ_panic := iprop(False)) .int n
  dsimp only [mutex3NewCore, SpecE.call] at h1 ⊢
  ihave #Hdt : ⌜LLBCSharp.DataValHasTy (LLBCSharp.toDataVal (toSymbolicTy .int) n)
      (LLBCSharp.eraseTyData (toSymbolicTy .int))⌝ $$ []
  · ipureintro; exact dataValHasTy_toDataVal_int n
  ihave H1 := h1 $$ Hdt
  iapply (wpWith_wand₂ (MSpecs := MSpec) (M := M)) $$ [] [HQ] H1
  · iintro %hf; exact False.elim hf
  · dsimp only [toSymbolicTy, LLBCSharp.toDataVal]
    iintro %mid ⟨Hmod, Hlf⟩
    rw [wpWith_ret]; imodintro
    iapply HQ $$ Hmod Hlf

private theorem wpWith_mg_mutex_lock_fSem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (mid : Nat) (n : Int) (Q : LLBCSharp.FnOutcome SpecE → IProp GF) :
    ⊢@{IProp GF}
      mutex3Model mid (1 : _root_.Iris.Qp).half (.lit (.int n), 0) -∗
      mutex3LockFlag mid (1 : _root_.Iris.Qp).half false -∗
      (∀ mgid : Nat,
        mutexGuardModel mgid (1 : _root_.Iris.Qp).half (.lit (.int n)) -∗
        mutexGuardCinvTok .int mid mgid -∗
        mutex3LockFlag mid (1 : _root_.Iris.Qp).half true -∗
        Q (.inl (.adt "MutexGuard" (.prod (.nat mid) (.nat mgid)), []))) -∗
      wpWith MSpec M Φ_panic
        ((mutex3LockExternOf .int rfl "mutex_lock").toNested.fSem [.adt "Mutex" (.nat mid)]) Q := by
  iintro Hmod Hlf HQ
  have heq : (mutex3LockExternOf .int rfl "mutex_lock").toNested.fSem [.adt "Mutex" (.nat mid)] =
      ITree.bind (mutex3LockCore .int mid).catchUnwind (fun s =>
        Sum.casesOn (motive := fun _ => ITree (BaseE ⊕ₑ SpecE) (LLBCSharp.FnOutcome SpecE)) s
          (fun p => .ret (.inl (.adt "MutexGuard" (.prod (.nat p.1) (.nat p.2)), [])))
          (fun _ => .ret (.inr []))) := by
    dsimp only [mutex3LockExternOf, ExternFun.toNested, ExternFun.ofFnLean]
    exact LLBCSharp.wrapFnToSem_toDataTuple_tier1 (mutexLockSigOf .int "mutex_lock").toSymbolicStub
      (mutex3LockFnOf .int rfl "mutex_lock") rfl mid
  rw [heq, wpWith_bind_eq, wpWith_catchUnwind_eq]
  have h2 := wp_mutex3_lock_trigger (hlc := hlc) (GF := GF) hm (M := M) (Φ_panic := iprop(False)) .int rfl mid n
  dsimp only [mutex3LockCore, SpecE.call] at h2 ⊢
  have hdt : LLBCSharp.DataValHasTy (LLBCSharp.toDataVal (toSymbolicTy .int) n)
      (LLBCSharp.eraseTyData (toSymbolicTy .int)) := dataValHasTy_toDataVal_int n
  ihave #Hdt : ⌜LLBCSharp.DataValHasTy (.lit (.int n)) (LLBCSharp.eraseTyData LLBCSharp.Ty.int)⌝ $$ []
  · ipureintro; exact hdt
  dsimp only [toSymbolicTy, LLBCSharp.toDataVal] at h2 ⊢
  ihave H2 := h2 $$ Hdt Hmod Hlf
  iapply (wpWith_wand₂ (MSpecs := MSpec) (M := M)) $$ [] [HQ] H2
  · iintro %hf; exact False.elim hf
  · iintro %p1 ⟨%hp1, Hmg1, Htok1, Hlf1⟩
    rcases p1 with ⟨mid1, mgid1⟩
    dsimp only at hp1 ⊢; subst hp1
    rw [wpWith_ret]; imodintro
    iapply HQ $$ Hmg1 Htok1 Hlf1

private theorem wpWith_mg_guard_deref_fSem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (mid mgid : Nat) (n : Int) (Q : LLBCSharp.FnOutcome SpecE → IProp GF) :
    ⊢@{IProp GF}
      mutexGuardModel mgid (1 : _root_.Iris.Qp).half (.lit (.int n)) -∗
      (mutexGuardModel mgid (1 : _root_.Iris.Qp).half (.lit (.int n)) -∗
        Q (.inl (.lit (.int n), []))) -∗
      wpWith MSpec M Φ_panic
        ((guardDerefExternOf .int rfl "guard_deref").toNested.fSem
          [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))]) Q := by
  iintro Hmg HQ
  have heq : (guardDerefExternOf .int rfl "guard_deref").toNested.fSem
        [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))] =
      ITree.bind (guardDerefCore .int (mid, mgid)).catchUnwind (fun s =>
        Sum.casesOn (motive := fun _ => ITree (BaseE ⊕ₑ SpecE) (LLBCSharp.FnOutcome SpecE)) s
          (fun v => .ret (.inl (.lit (.int v), [])))
          (fun _ => .ret (.inr []))) := by
    dsimp only [guardDerefExternOf, ExternFun.toNested, ExternFun.ofFnLean]
    exact LLBCSharp.wrapFnToSem_toDataTuple_tier1 (guardDerefSigOf .int "guard_deref").toSymbolicStub
      (guardDerefFnOf .int rfl "guard_deref") rfl (mid, mgid)
  rw [heq, wpWith_bind_eq, wpWith_catchUnwind_eq]
  dsimp only [guardDerefCore]
  rw [wpWith_bind_eq]
  have h4 := wp_guard_deref_call_trigger (hlc := hlc) (GF := GF) hm (M := M) (Φ_panic := iprop(False))
    .int mid mgid (LLBCSharp.toDataVal (toSymbolicTy .int) n)
  dsimp only [SpecE.call, toSymbolicTy, LLBCSharp.toDataVal] at h4 ⊢
  ihave H4 := h4 $$ Hmg
  iapply (wpWith_wand₂ (MSpecs := MSpec) (M := M)) $$ [] [HQ] H4
  · iintro %hf; exact False.elim hf
  · iintro %zd ⟨%hzd, Hmg'⟩
    have hzd_val : dataToEraseTy (toSymbolicTy .int) zd = n :=
      int_eq_of_toDataValD_eq hzd
    dsimp only [toSymbolicTy] at hzd_val
    rw [wpWith_ret]; imodintro
    erw [hzd_val]
    rw [wpWith_ret]; imodintro
    iapply HQ $$ Hmg'

private theorem wpWith_mg_guard_drop_fSem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (mid mgid : Nat) (n : Int) (Q : LLBCSharp.FnOutcome SpecE → IProp GF) :
    ⊢@{IProp GF}
      mutexGuardModel mgid (1 : _root_.Iris.Qp).half (.lit (.int n)) -∗
      mutexGuardCinvTok .int mid mgid -∗
      mutex3LockFlag mid (1 : _root_.Iris.Qp).half true -∗
      (mutex3Model mid (1 : _root_.Iris.Qp).half (.lit (.int n), 0) -∗
        mutex3LockFlag mid (1 : _root_.Iris.Qp).half false -∗
        Q (.inl (.lit .unit, []))) -∗
      wpWith MSpec M Φ_panic
        ((guardDropExternOf .int rfl "guard_drop").toNested.fSem
          [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))]) Q := by
  iintro Hmg Htok Hlf HQ
  have heq : (guardDropExternOf .int rfl "guard_drop").toNested.fSem
        [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))] =
      ITree.bind (guardDropCore .int (mid, mgid)).catchUnwind (fun s =>
        Sum.casesOn (motive := fun _ => ITree (BaseE ⊕ₑ SpecE) (LLBCSharp.FnOutcome SpecE)) s
          (fun _ => .ret (.inl (.lit .unit, [])))
          (fun _ => .ret (.inr []))) := by
    dsimp only [guardDropExternOf, ExternFun.toNested, ExternFun.ofFnLean]
    exact LLBCSharp.wrapFnToSem_toDataTuple_tier1 (guardDropSigOf .int "guard_drop").toSymbolicStub
      (guardDropFnOf .int rfl "guard_drop") rfl (mid, mgid)
  rw [heq, wpWith_bind_eq, wpWith_catchUnwind_eq]
  have h5 := wp_guard_drop_trigger (hlc := hlc) (GF := GF) hm (M := M) (Φ_panic := iprop(False))
    .int mid mgid n
  have hdt : LLBCSharp.DataValHasTy (LLBCSharp.toDataVal (toSymbolicTy .int) n)
      (LLBCSharp.eraseTyData (toSymbolicTy .int)) := dataValHasTy_toDataVal_int n
  ihave #Hdt : ⌜LLBCSharp.DataValHasTy (.lit (.int n)) (LLBCSharp.eraseTyData LLBCSharp.Ty.int)⌝ $$ []
  · ipureintro; exact hdt
  dsimp only [guardDropCore, SpecE.call, toSymbolicTy, LLBCSharp.toDataVal] at h5 ⊢
  ihave H5 := h5 $$ Hdt Hmg Htok Hlf
  iapply (wpWith_wand₂ (MSpecs := MSpec) (M := M)) $$ [] [HQ] H5
  · iintro %hf; exact False.elim hf
  · iintro %_ ⟨Hmod, Hlf'⟩
    rw [wpWith_ret]; imodintro
    iapply HQ $$ Hmod Hlf'

private theorem wpWith_mg_mutex_into_inner_fSem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (mid : Nat) (n : Int) (Q : LLBCSharp.FnOutcome SpecE → IProp GF) :
    ⊢@{IProp GF}
      mutex3Model mid (1 : _root_.Iris.Qp).half (.lit (.int n), 0) -∗
      mutex3LockFlag mid (1 : _root_.Iris.Qp).half false -∗
      (Q (.inl (.lit (.int n), []))) -∗
      wpWith MSpec M Φ_panic
        ((mutex3IntoInnerExternOf .int "mutex_into_inner").toNested.fSem
          [.adt "Mutex" (.nat mid)]) Q := by
  iintro Hmod Hlf HQ
  have heq : (mutex3IntoInnerExternOf .int "mutex_into_inner").toNested.fSem
        [.adt "Mutex" (.nat mid)] =
      ITree.bind (mutex3IntoInnerCore .int mid).catchUnwind (fun s =>
        Sum.casesOn (motive := fun _ => ITree (BaseE ⊕ₑ SpecE) (LLBCSharp.FnOutcome SpecE)) s
          (fun v => .ret (.inl (.lit (.int v), [])))
          (fun _ => .ret (.inr []))) := by
    dsimp only [mutex3IntoInnerExternOf, ExternFun.toNested, ExternFun.ofFnLean]
    exact LLBCSharp.wrapFnToSem_toDataTuple_tier1
      (mutexIntoInnerSigOf .int "mutex_into_inner").toSymbolicStub
      (mutex3IntoInnerFnOf .int "mutex_into_inner") rfl mid
  rw [heq, wpWith_bind_eq, wpWith_catchUnwind_eq]
  dsimp only [mutex3IntoInnerCore]
  rw [wpWith_bind_eq]
  have h6 := wp_mutex3_into_inner_unlocked_trigger (hlc := hlc) (GF := GF) hm (M := M) (Φ_panic := iprop(False))
    .int mid (LLBCSharp.toDataVal (toSymbolicTy .int) n)
  have hdt : LLBCSharp.DataValHasTy (LLBCSharp.toDataVal (toSymbolicTy .int) n)
      (LLBCSharp.eraseTyData (toSymbolicTy .int)) := dataValHasTy_toDataVal_int n
  ihave #Hdt : ⌜LLBCSharp.DataValHasTy (.lit (.int n)) (LLBCSharp.eraseTyData LLBCSharp.Ty.int)⌝ $$ []
  · ipureintro; exact hdt
  dsimp only [SpecE.call, toSymbolicTy, LLBCSharp.toDataVal] at h6 ⊢
  ihave H6 := h6 $$ Hdt Hmod Hlf
  iapply (wpWith_wand₂ (MSpecs := MSpec) (M := M)) $$ [] [HQ] H6
  · iintro %hf; exact False.elim hf
  · iintro %z_fin %hz_fin
    have hz_val : dataToEraseTy (toSymbolicTy .int) z_fin = n :=
      int_eq_of_toDataValD_eq hz_fin
    dsimp only [toSymbolicTy] at hz_val
    rw [wpWith_ret]; imodintro
    erw [hz_val]
    rw [wpWith_ret]; imodintro
    iexact HQ

private def guardMutExitBack (mid mgid : Nat) : LLBCSharp.BackClosure SpecE :=
  LLBCSharp.wrapBackClosure [LLBCSharp.eraseTyData (toSymbolicTy .int)]
    [.adt "MutexGuard" (.prod .nat .nat)]
    (fun x_new =>
      let hv_new := LLBCSharp.toDataValD (LLBCSharp.eraseTyData (toSymbolicTy .int)) x_new
      ITree.bind
        (SpecE.call "mutexguard" "mut_exit"
          [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid)), hv_new]
          (.data .unit) none)
        fun _ => .ret (mid, mgid))

private def guardUnitBack : LLBCSharp.BackClosure SpecE :=
  LLBCSharp.wrapBackClosure [] [] (fun _ => .ret ())

private theorem wpWith_mg_guard_deref_mut_fSem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (mid mgid : Nat) (n : Int) (Q : LLBCSharp.FnOutcome SpecE → IProp GF) :
    ⊢@{IProp GF}
      mutexGuardModel mgid (1 : _root_.Iris.Qp).half (.lit (.int n)) -∗
      (Q (.inl (.lit (.int n), [guardMutExitBack mid mgid, guardUnitBack, guardUnitBack]))) -∗
      wpWith MSpec M Φ_panic
        (loopGuardDerefMutSem
          [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))]) Q := by
  unfold loopGuardDerefMutSem
  iintro Hmg HQ
  have heq : (guardDerefMutExternOf .int rfl "guard_deref_mut").fSem
        [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))] =
      ITree.bind (guardDerefMutCore .int (mid, mgid))
        (fun res => .ret (.inl (.lit (.int res.1),
          [LLBCSharp.wrapBackClosure [LLBCSharp.eraseTyData (toSymbolicTy .int)]
            [.adt "MutexGuard" (.prod .nat .nat)] res.2.1,
           LLBCSharp.wrapBackClosure [] [] res.2.2.1,
           LLBCSharp.wrapBackClosure [] [] res.2.2.2]))) := by
    dsimp only [guardDerefMutExternOf, ExternFunNested.ofFnLeanNested_fSem]
    exact LLBCSharp.wrapFnToSemNested_toDataTuple_tier2
      (guardDerefMutSigOf .int "guard_deref_mut").toSymbolicStub
      (guardDerefMutFnOf .int rfl "guard_deref_mut") rfl (mid, mgid)
  rw [heq, wpWith_bind_eq]
  dsimp only [guardDerefMutCore]
  rw [wpWith_bind_eq]
  have h_me := wp_guard_mut_enter_trigger (hlc := hlc) (GF := GF) hm (M := M) (Φ_panic := iprop(False))
    .int mid mgid (LLBCSharp.toDataVal (toSymbolicTy .int) n)
  dsimp only [SpecE.call, toSymbolicTy, LLBCSharp.toDataVal] at h_me ⊢
  ihave Hme := h_me $$ Hmg
  iapply (wpWith_wand₂ (MSpecs := MSpec) (M := M)) $$ [] [HQ] Hme
  · iintro %hf; exact False.elim hf
  · iintro %x_cur %hx_cur
    have hx_val : dataToEraseTy (toSymbolicTy .int) x_cur = n :=
      int_eq_of_toDataValD_eq hx_cur
    dsimp only [toSymbolicTy] at hx_val
    rw [wpWith_ret]; imodintro
    erw [hx_val]
    rw [wpWith_ret]; imodintro
    dsimp only [guardMutExitBack, guardUnitBack, toSymbolicTy, SpecE.call]
    iexact HQ

private theorem wpWith_mg_mut_exit_wand {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (mid mgid : Nat) (hv_target : LLBCSharp.DataVal)
    {t : ITree (BaseE ⊕ₑ SpecE) Unit} {Q : Unit → IProp GF}
    (ht : t = ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
      { domain := "mutexguard", op := "mut_exit",
        args := [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid)), hv_target],
        ret := .data .unit, extra := none }) :
    ⊢@{IProp GF}
      (mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_target -∗ Q ()) -∗
      wpWith MSpec M Φ_panic t Q := by
  subst ht
  iintro HQ
  have h := wp_guard_mut_exit_trigger (hlc := hlc) (GF := GF) hm (M := M) (Φ_panic := iprop(False))
    mid mgid hv_target
  dsimp only [SpecE.call] at h
  ihave H := h
  iapply (wpWith_wand₂ (MSpecs := MSpec) (M := M)) $$ [] [HQ] H
  · iintro %hf; exact False.elim hf
  · iintro %u Hmg; cases u; iapply HQ $$ Hmg

private theorem fold_coind_loop {E : Effect} {A B : Type}
    (body : A → ITree E (A ⊕ B)) (a₀ : A) (h) :
    CoInd.mk (CoInd.cofix_approx (ITreeF E B) (ITree.loopStep body) (body a₀)) h =
      ITree.loop body a₀ := rfl

private theorem wpWith_bind_coind_loop_invariant {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {A B C : Type} (I : A → IProp GF)
    (body : A → ITree (BaseE ⊕ₑ E) (A ⊕ B)) (a₀ : A) (h)
    (k : B → ITree (BaseE ⊕ₑ E) C)
    (Φ : C → IProp GF) {MSpecs : MagicSpecs GF E} {M : CoPset} {Φ_panic : IProp GF} :
    ⊢ (□ ∀ a, I a -∗ wpWith MSpecs M Φ_panic (body a)
          (Sum.elim (fun a' => iprop(▷ I a')) (fun b => wpWith MSpecs M Φ_panic (k b) Φ))) -∗
      I a₀ -∗
      wpWith MSpecs M Φ_panic
        (ITree.bind (CoInd.mk (CoInd.cofix_approx (ITreeF (BaseE ⊕ₑ E) B) (ITree.loopStep body) (body a₀)) h) k) Φ := by
  iintro #Hbody Ha₀
  rw [fold_coind_loop, wpWith_bind_eq]
  iapply (wpWith_loop_invariant I body a₀ (fun b => wpWith MSpecs M Φ_panic (k b) Φ)) $$ [] Ha₀
  iintro !> %a Ha
  ihave Hb := Hbody $$ %a Ha
  iapply (wpWith_wand (MSpecs := MSpecs) (M := M)) $$ [] Hb
  iintro %y Hy; cases y <;> dsimp only [Sum.elim] <;> iexact Hy

private def mkLoopRawSemEnv (mid mgid k : Nat)
    (b2 : LLBCSharp.BackClosure SpecE) : LLBCSharp.SemEnv SpecE :=
  (((((((LLBCSharp.SemEnv.empty
    |>.setVar (.prog "m") (.adt "Mutex" (.nat mid)))
    |>.setVar (.sym 0) (.adt "Mutex" (.nat mid)))
    |>.setVar (.prog "g") (.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))))
    |>.setVar (.sym 8) (.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))))
    |>.setVar (.prog "k") (.lit (.int (k : Int))))
    |>.setVar (.sym 9) (.lit (.int (k : Int))))
    |>.setBack 2 b2)

private def mkLoopEnv (Ω_inv : LLBCSharp.State) (mid mgid k : Nat)
    (b2 : LLBCSharp.BackClosure SpecE) : LLBCSharp.SemEnv SpecE :=
  LLBCSharp.SemEnv.restrictToState Ω_inv (mkLoopRawSemEnv mid mgid k b2)

private theorem restrictToState_eq_mkLoopEnv {Ω_inv : LLBCSharp.State}
    (hids : (Iris.Std.FiniteMap.toList (M := LLBCSharp.StateF) Ω_inv.env).all (fun p =>
      if p.2.isBot = Bool.false then
        ([.var "m", .var "g", .var "k"] : List LLBCSharp.Ident).contains p.1
      else Bool.true) = Bool.true)
    (hsyms : Ω_inv.allSymsI.all (fun σ => ([0, 8, 9] : List LLBCSharp.SymId).contains σ) = Bool.true)
    (habs : ∀ A ∈ Ω_inv.abs,
      (A.regions = [LLBCSharp.staticRegion] ∧ A.absId ∈ ([] : List LLBCSharp.AbsId)) ∨
      (A.isStatic = Bool.false ∧ A.absId ∈ ([2] : List LLBCSharp.AbsId)))
    (ρ : LLBCSharp.SemEnv SpecE) (mid mgid k : Nat) (b2 : LLBCSharp.BackClosure SpecE)
    (hm : ρ.getVar (.prog "m") = some (.adt "Mutex" (.nat mid)))
    (hs0 : ρ.getVar (.sym 0) = some (.adt "Mutex" (.nat mid)))
    (hg : ρ.getVar (.prog "g") = some (.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))))
    (hs8 : ρ.getVar (.sym 8) = some (.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))))
    (hk : ρ.getVar (.prog "k") = some (.lit (.int (k : Int))))
    (hs9 : ρ.getVar (.sym 9) = some (.lit (.int (k : Int))))
    (hb2 : ρ.getBack 2 = some b2) :
    ρ.restrictToState Ω_inv = mkLoopEnv Ω_inv mid mgid k b2 := by
  refine LLBCSharp.restrictToState_eq_of_lists Ω_inv ρ (mkLoopRawSemEnv mid mgid k b2)
    [.var "m", .var "g", .var "k"] [0, 8, 9] [2] [] hids hsyms habs ?_ ?_ ?_ ?_
  · intro id hid
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hid
    rcases hid with rfl | rfl | rfl
    · exact hm
    · exact hg
    · exact hk
  · intro σ hσ
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hσ
    rcases hσ with rfl | rfl | rfl
    · exact hs0
    · exact hs8
    · exact hs9
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at ha
    subst ha; exact hb2
  · intro a ha; cases ha

private theorem wpWith_bind_coind_loop_restrict_invariant {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {E : Effect} {B C : Type} {Ω_inv : LLBCSharp.State}
    (I : LLBCSharp.State → LLBCSharp.SemEnv E → IProp GF)
    (body : LLBCSharp.SemEnv E → ITree (BaseE ⊕ₑ E) (LLBCSharp.SemEnv E ⊕ B))
    (ρ_init : LLBCSharp.SemEnv E) (h)
    (k : B → ITree (BaseE ⊕ₑ E) C)
    (Φ : C → IProp GF) {MSpecs : MagicSpecs GF E} {M : CoPset} {Φ_panic : IProp GF} :
    ⊢ (□ ∀ ρ, I Ω_inv ρ -∗ wpWith MSpecs M Φ_panic (body ρ)
          (Sum.elim (fun ρ' => iprop(▷ I Ω_inv ρ')) (fun b => wpWith MSpecs M Φ_panic (k b) Φ))) -∗
      I Ω_inv (LLBCSharp.SemEnv.restrictToState Ω_inv ρ_init) -∗
      wpWith MSpecs M Φ_panic
        (ITree.bind (CoInd.mk (CoInd.cofix_approx (ITreeF (BaseE ⊕ₑ E) B) (ITree.loopStep body)
          (body (LLBCSharp.SemEnv.restrictToState Ω_inv ρ_init))) h) k) Φ := by
  iintro #Hbody Ha₀
  iapply (wpWith_bind_coind_loop_invariant (I Ω_inv) body
    (LLBCSharp.SemEnv.restrictToState Ω_inv ρ_init) h k Φ) $$ [] Ha₀
  iintro !> %a Ha
  iapply Hbody $$ %a Ha

private theorem my_wpWith_later_eq {hlc : HasLC} {GF : BundledGFunctors.{0}} [InvGS_gen hlc GF]
    {E : Effect.{0}} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic (ITree.later t) Φ = iprop(|={M}=> ▷ wpWith MSpecs M Φ_panic t Φ) :=
  wpWith_later t Φ

private theorem my_wpWith_bind_eq {hlc : HasLC} {GF : BundledGFunctors.{0}} [InvGS_gen hlc GF]
    {E : Effect.{0}} {S : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    (R : Type) (t : ITree (BaseE ⊕ₑ E) R) (k : R → ITree (BaseE ⊕ₑ E) S) (Φ : S → IProp GF) :
    wpWith MSpecs M Φ_panic (ITree.bind t k) Φ =
      wpWith MSpecs M Φ_panic t (fun r => wpWith MSpecs M Φ_panic (k r) Φ) :=
  wpWith_bind_eq t k Φ

private theorem my_wpWith_ret_eq {hlc : HasLC} {GF : BundledGFunctors.{0}} [InvGS_gen hlc GF]
    {E : Effect.{0}} {R : Type} (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    (r : R) (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic (ITree.ret r) Φ = iprop(|={M}=> Φ r) :=
  wpWith_ret r Φ

private theorem ctx_prop_congr {GF : BundledGFunctors.{0}} {P Q : IProp GF}
    (C : IProp GF → Prop) (heq : P = Q) (h : C Q) : C P :=
  heq ▸ h

local elab "wp_later_direct" : tactic => Lean.Elab.Tactic.withMainContext do
  let mvarId ← Lean.Elab.Tactic.getMainGoal
  let tgt := (← Lean.instantiateMVars (← mvarId.getType)).consumeMData
  let cFn := tgt.appFn!
  let wpExpr := tgt.appArg!.consumeMData
  let wpArgs := wpExpr.getAppArgs
  let t := wpArgs[8]!.consumeMData
  let pf := Lean.mkAppN (Lean.mkConst ``my_wpWith_later_eq [])
    (wpArgs.extract 0 8 ++ #[t.appArg!, wpArgs[9]!])
  let rhs := (← Lean.Meta.inferType pf).appArg!
  let newMVar ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (Lean.mkApp cFn rhs)
  mvarId.assign (Lean.mkAppN (Lean.mkConst ``ctx_prop_congr [])
    #[wpArgs[1]!, wpExpr, rhs, cFn, pf, newMVar])
  Lean.Elab.Tactic.replaceMainGoal [newMVar.mvarId!]

local elab "wp_bind_direct" : tactic => Lean.Elab.Tactic.withMainContext do
  let mvarId ← Lean.Elab.Tactic.getMainGoal
  let tgt := (← Lean.instantiateMVars (← mvarId.getType)).consumeMData
  let cFn := tgt.appFn!
  let wpExpr := tgt.appArg!.consumeMData
  let wpArgs := wpExpr.getAppArgs
  let bArgs := wpArgs[8]!.consumeMData.getAppArgs
  let pf := Lean.mkAppN (Lean.mkConst ``my_wpWith_bind_eq [])
    (wpArgs.extract 0 8 ++ #[bArgs[1]!, bArgs[3]!, bArgs[4]!, wpArgs[9]!])
  let rhs := (← Lean.Meta.inferType pf).appArg!
  let newMVar ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (Lean.mkApp cFn rhs)
  mvarId.assign (Lean.mkAppN (Lean.mkConst ``ctx_prop_congr [])
    #[wpArgs[1]!, wpExpr, rhs, cFn, pf, newMVar])
  Lean.Elab.Tactic.replaceMainGoal [newMVar.mvarId!]

local elab "wp_ret_direct" : tactic => Lean.Elab.Tactic.withMainContext do
  let mvarId ← Lean.Elab.Tactic.getMainGoal
  let tgt := (← Lean.instantiateMVars (← mvarId.getType)).consumeMData
  let cFn := tgt.appFn!
  let wpExpr := tgt.appArg!.consumeMData
  let wpArgs := wpExpr.getAppArgs
  let t := wpArgs[8]!.consumeMData
  let pf := Lean.mkAppN (Lean.mkConst ``my_wpWith_ret_eq [])
    (wpArgs.extract 0 8 ++ #[t.appArg!, wpArgs[9]!])
  let rhs := (← Lean.Meta.inferType pf).appArg!
  let newMVar ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (Lean.mkApp cFn rhs)
  mvarId.assign (Lean.mkAppN (Lean.mkConst ``ctx_prop_congr [])
    #[wpArgs[1]!, wpExpr, rhs, cFn, pf, newMVar])
  Lean.Elab.Tactic.replaceMainGoal [newMVar.mvarId!]

private theorem ctx_wpWith_congr {hlc : HasLC} {GF : BundledGFunctors.{0}} [InvGS_gen hlc GF]
    {E : Effect.{0}} {R : Type} {MSpecs : MagicSpecs GF E} {M : CoPset} {Φ_panic : IProp GF}
    {t t' : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} (C : IProp GF → Prop)
    (heq : t = t') (h : C (wpWith MSpecs M Φ_panic t' Φ)) :
    C (wpWith MSpecs M Φ_panic t Φ) :=
  heq ▸ h

private theorem eq_trans_left {α : Type} {a b c : α} (h₁ : a = b) (h₂ : b = c) : a = c :=
  h₁.trans h₂

private def isLiveLoopKey (k : Lean.Expr) : Bool :=
  if k.isAppOfArity ``LLBCSharp.VarKey.prog 1 then
    match k.appArg!.consumeMData with
    | .lit (.strVal s) => s == "m" || s == "g" || s == "k"
    | _ => false
  else if k.isAppOfArity ``LLBCSharp.VarKey.sym 1 then
    k.appArg!.nat? == some 0 || k.appArg!.nat? == some 8 || k.appArg!.nat? == some 9
  else false

private partial def flattenDataEnvDefEq (fuel : Nat) (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  if fuel == 0 then return e
  let isListCtor (x : Lean.Expr) : Bool :=
    x.isAppOf ``List.cons || x.isAppOf ``List.nil
  let e ← Lean.Meta.whnfHeadPred e (fun x => pure (!isListCtor x))
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``List.cons && args.size == 3 then
    let hd ← Lean.Meta.whnfHeadPred args[1]! (fun x => pure (!x.isAppOf ``Prod.mk))
    let hd' ←
      if hd.isAppOfArity ``Prod.mk 4 then
        let hArgs := hd.getAppArgs
        let k' ← Lean.Meta.whnf hArgs[2]!
        let v' ←
          if isLiveLoopKey k' then
            let isDataValCtor (x : Lean.Expr) : Bool :=
              x.isAppOf ``LLBCSharp.DataVal.lit ||
              x.isAppOf ``LLBCSharp.DataVal.adt ||
              x.isAppOf ``LLBCSharp.DataVal.pair
            let v0 ← Lean.Meta.whnfHeadPred hArgs[3]! (fun x => pure (!isDataValCtor x))
            if v0.isAppOfArity ``LLBCSharp.DataVal.lit 1 then
              let l0 ← Lean.Meta.whnfCore v0.appArg!
              pure (Lean.mkApp v0.appFn! l0)
            else pure v0
          else pure hArgs[3]!
        pure (Lean.mkAppN hd.getAppFn ((hArgs.set! 2 k').set! 3 v'))
      else pure hd
    let tl' ← flattenDataEnvDefEq (fuel - 1) args[2]!
    return Lean.mkAppN fn ((args.set! 1 hd').set! 2 tl')
  return e

private partial def flattenBackEnvDefEq (fuel : Nat) (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  if fuel == 0 then return e
  let e ← Lean.Meta.whnf e
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``List.cons && args.size == 3 then
    let hd ← Lean.Meta.whnf args[1]!
    let hd' ←
      if hd.isAppOfArity ``Prod.mk 4 then
        let hArgs := hd.getAppArgs
        let k' ← Lean.Meta.whnf hArgs[2]!
        pure (Lean.mkAppN hd.getAppFn (hArgs.set! 2 k'))
      else pure hd
    let tl' ← flattenBackEnvDefEq (fuel - 1) args[2]!
    return Lean.mkAppN fn ((args.set! 1 hd').set! 2 tl')
  return e

local elab "flat_env_hyp " hId:ident : tactic => Lean.Elab.Tactic.withMainContext do
  let mvarId ← Lean.Elab.Tactic.getMainGoal
  let ldecl ← Lean.Meta.getLocalDeclFromUserName hId.getId
  let hTy ← Lean.instantiateMVars ldecl.type
  let some (eqTy, lhs, rhs) := hTy.eq? | throwError "flat_env_hyp: expected equality"
  let effE := eqTy.appArg!
  let varsFlat ← flattenDataEnvDefEq 30 (Lean.mkApp2 (Lean.mkConst ``LLBCSharp.SemEnv.vars) effE rhs)
  let backsFlat ← flattenBackEnvDefEq 15 (Lean.mkApp2 (Lean.mkConst ``LLBCSharp.SemEnv.backs) effE rhs)
  let rhsFlat := Lean.mkApp3 (Lean.mkConst ``LLBCSharp.SemEnv.mk) effE varsFlat backsFlat
  let newEqTy ← Lean.Meta.mkEq lhs rhsFlat
  let pf ← Lean.Meta.mkExpectedTypeHint ldecl.toExpr newEqTy
  let (_, mvarId') ← (← mvarId.assert hId.getId newEqTy pf).intro1P
  let mvarId'' ← mvarId'.tryClear ldecl.fvarId
  Lean.Elab.Tactic.replaceMainGoal [mvarId'']

local elab "elim_cond_false_direct " hId:ident : tactic => Lean.Elab.Tactic.withMainContext do
  let mvarId ← Lean.Elab.Tactic.getMainGoal
  let hPrf := (← Lean.Meta.getLocalDeclFromUserName hId.getId).toExpr
  let hTy := (← Lean.instantiateMVars (← Lean.Meta.inferType hPrf)).consumeMData
  let some (_, _, dFalse) := hTy.eq? | throwError "elim_cond_false_direct: expected equality hyp"
  let tgt := (← Lean.instantiateMVars (← mvarId.getType)).consumeMData
  let cFn := tgt.appFn!
  let wpExpr := tgt.appArg!.consumeMData
  let wpArgs := wpExpr.getAppArgs
  let tOrig := wpArgs[8]!.consumeMData
  let some m ← Lean.Meta.matchMatcherApp? tOrig
    | throwError "elim_cond_false_direct: expected matcher at head of wpWith, got {tOrig.getAppFn}"
  unless m.discrs.size == 1 do
    throwError "elim_cond_false_direct: expected 1 discriminant"
  let dOrig := m.discrs[0]!
  let dTy ← Lean.Meta.inferType dOrig
  let hPrf' ← Lean.Meta.mkExpectedTypeHint hPrf (← Lean.Meta.mkEq dOrig dFalse)
  let f ← Lean.Meta.withLocalDeclD `d dTy fun x => do
    Lean.Meta.mkLambdaFVars #[x] ({ m with discrs := #[x] }.toExpr)
  let pCong ← Lean.Meta.mkCongrArg f hPrf'
  let mFalse := { m with discrs := #[dFalse] }.toExpr
  let tElse ← Lean.Meta.whnfCore mFalse
  let pCong' ← Lean.Meta.mkExpectedTypeHint pCong (← Lean.Meta.mkEq tOrig tElse)
  let wpNew := Lean.mkAppN wpExpr.getAppFn (wpArgs.set! 8 tElse)
  let newMVar ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (Lean.mkApp cFn wpNew)
  mvarId.assign (Lean.mkAppN (Lean.mkConst ``ctx_wpWith_congr [])
    (wpArgs.extract 0 8 ++ #[tOrig, tElse, wpArgs[9]!, cFn, pCong', newMVar]))
  Lean.Elab.Tactic.replaceMainGoal [newMVar.mvarId!]

private theorem my_exists_ret_ret {E : Effect.{0}} {A : Type} (a : A) :
    ∃ v, (ITree.ret a : ITree E A) = ITree.ret v :=
  ⟨a, rfl⟩

private theorem my_exists_ret_bind {E : Effect.{0}} {A B : Type}
    (t : ITree E A) (k : A → ITree E B)
    (ht : ∃ a, t = ITree.ret a) (hk : ∀ a, ∃ b, k a = ITree.ret b) :
    ∃ b, ITree.bind t k = ITree.ret b := by
  rcases ht with ⟨a, rfl⟩
  simpa only [ITree.bind_ret] using hk a

private partial def proveExistsRet (fuel : Nat) (b2FVar hb2Prf : Lean.Expr)
    (tOrig : Lean.Expr) : Lean.MetaM Lean.Expr := do
  if fuel == 0 then
    throwError "proveExistsRet: out of fuel at {tOrig.getAppFn}"
  let isStop (e : Lean.Expr) : Bool :=
    e.getAppFn == b2FVar ||
    e.isAppOfArity ``ITree.ret 3 ||
    e.isAppOfArity ``ITree.bind 5
  let t ← Lean.Meta.whnfHeadPred tOrig (fun e => pure (!isStop e))
  let tTy ← Lean.Meta.whnfHeadPred (← Lean.Meta.inferType t) (fun e => pure (!e.isAppOf ``ITree))
  unless tTy.isAppOfArity ``ITree 2 do
    throwError "proveExistsRet: expected ITree type, got {tTy}"
  let effE := tTy.appFn!.appArg!
  let rTy := tTy.appArg!
  let mkGoalTy (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
    let eqBody ← Lean.Meta.withLocalDeclD `v rTy fun v => do
      let retV ← Lean.Meta.mkAppOptM ``ITree.ret #[some effE, some rTy, some v]
      Lean.Meta.mkLambdaFVars #[v] (← Lean.Meta.mkEq e retV)
    Lean.Meta.mkAppM ``Exists #[eqBody]
  let prf ←
    if t.isAppOfArity ``ITree.ret 3 then
      let args := t.getAppArgs
      pure (Lean.mkAppN (Lean.mkConst ``my_exists_ret_ret []) #[args[0]!, args[1]!, args[2]!])
    else if t.getAppFn == b2FVar && t.getAppNumArgs == 1 then
      pure (Lean.mkApp hb2Prf t.appArg!)
    else if t.isAppOfArity ``ITree.bind 5 then
      let bArgs := t.getAppArgs
      let p1 ← proveExistsRet (fuel - 1) b2FVar hb2Prf bArgs[3]!
      let aTy := bArgs[1]!
      let kFn := bArgs[4]!
      let p2 ← Lean.Meta.withLocalDeclD `a aTy fun a => do
        let ka := (Lean.mkApp kFn a).headBeta
        let pa ← proveExistsRet (fuel - 1) b2FVar hb2Prf ka
        Lean.Meta.mkLambdaFVars #[a] pa
      pure (Lean.mkAppN (Lean.mkConst ``my_exists_ret_bind [])
        #[bArgs[0]!, bArgs[1]!, bArgs[2]!, bArgs[3]!, kFn, p1, p2])
    else
      throwError "proveExistsRet: unexpected ITree head {t.getAppFn}"
  if t == tOrig then
    return prf
  else
    Lean.Meta.mkExpectedTypeHint prf (← mkGoalTy tOrig)

local elab "close_exists_ret " b2Id:ident hb2Id:ident : tactic => Lean.Elab.Tactic.withMainContext do
  let mvarId ← Lean.Elab.Tactic.getMainGoal
  let b2Expr := (← Lean.Meta.getLocalDeclFromUserName b2Id.getId).toExpr
  let hb2Expr := (← Lean.Meta.getLocalDeclFromUserName hb2Id.getId).toExpr
  let tgt := (← Lean.instantiateMVars (← mvarId.getType)).consumeMData
  unless tgt.isAppOfArity ``Exists 2 do
    throwError "close_exists_ret: expected Exists goal"
  let lam ← Lean.Meta.whnfCore tgt.appArg!
  let .lam _ _ body _ := lam | throwError "close_exists_ret: expected lambda under Exists"
  let some (_, tOrig, _) := body.consumeMData.eq? | throwError "close_exists_ret: expected equality under Exists"
  if tOrig.hasLooseBVars then
    throwError "close_exists_ret: LHS has loose bvars"
  let prf ← proveExistsRet 40 b2Expr hb2Expr tOrig
  mvarId.assign (← Lean.Meta.mkExpectedTypeHint prf tgt)
  Lean.Elab.Tactic.replaceMainGoal []

private def varKeyEqBool (a b : LLBCSharp.VarKey) : Bool := decide (a = b)

private theorem lookup_cons_hit {k y : LLBCSharp.VarKey} (v v' : LLBCSharp.DataVal)
    (rest : LLBCSharp.DataEnv) (hk : varKeyEqBool k y = Bool.true) (hv : v = v') :
    LLBCSharp.DataEnv.lookup? ((k, v) :: rest) y = some v' := by
  have hky : k = y := of_decide_eq_true hk
  subst hky hv; simp [LLBCSharp.DataEnv.lookup?]

private theorem lookup_cons_miss {k y : LLBCSharp.VarKey} (v : LLBCSharp.DataVal)
    (rest : LLBCSharp.DataEnv) (hne : varKeyEqBool k y = Bool.false) :
    LLBCSharp.DataEnv.lookup? ((k, v) :: rest) y = rest.lookup? y := by
  have hky : k ≠ y := of_decide_eq_false hne
  simp [LLBCSharp.DataEnv.lookup?, hky]

private theorem lookup_erase_miss {x y : LLBCSharp.VarKey}
    (rest : LLBCSharp.DataEnv) (hne : varKeyEqBool y x = Bool.false) :
    LLBCSharp.DataEnv.lookup? (rest.erase x) y = rest.lookup? y := by
  have hyx : y ≠ x := of_decide_eq_false hne
  simp [LLBCSharp.DataEnv.lookup?_erase, hyx]

private partial def proveLookup (fuel : Nat) (optTy : Lean.Expr)
    (vs y targetVal : Lean.Expr) (hvProof? : Option Lean.Expr) : Lean.MetaM Lean.Expr := do
  if fuel == 0 then
    throwError "proveLookup: out of fuel at {vs.getAppFn}"
  let vs := vs.consumeMData
  let mkLookup (l : Lean.Expr) : Lean.Expr :=
    Lean.mkApp2 (Lean.mkConst ``LLBCSharp.DataEnv.lookup?) l y
  let someTarget := Lean.mkApp2 (Lean.mkConst ``Option.some [Lean.Level.zero])
    (Lean.mkConst ``LLBCSharp.DataVal) targetVal
  if vs.isAppOfArity ``LLBCSharp.DataEnv.erase 2 then
    let vArgs := vs.getAppArgs
    let rest := vArgs[0]!
    let x := vArgs[1]!
    let decExpr := Lean.mkApp2 (Lean.mkConst ``varKeyEqBool []) y x
    let rDec ← normPureCbv decExpr
    unless rDec.expr.isConstOf ``Bool.false do
      throwError "proveLookup: erase key matched target key {y}"
    let pDec ← match rDec.proof? with | some p => pure p | none => Lean.Meta.mkEqRefl decExpr
    let pStep := Lean.mkAppN (Lean.mkConst ``lookup_erase_miss []) #[x, y, rest, pDec]
    let pRest ← proveLookup (fuel - 1) optTy rest y targetVal hvProof?
    return Lean.mkAppN (Lean.mkConst ``eq_trans_left [])
      #[optTy, mkLookup vs, mkLookup rest, someTarget, pStep, pRest]
  if vs.isAppOfArity ``List.cons 3 then
    let cArgs := vs.getAppArgs
    let hd ← Lean.Meta.whnfHeadPred cArgs[1]! (fun e => pure (!e.isAppOf ``Prod.mk))
    unless hd.isAppOfArity ``Prod.mk 4 do
      throwError "proveLookup: expected Prod.mk in List.cons"
    let pArgs := hd.getAppArgs
    let k := pArgs[2]!
    let v := pArgs[3]!
    let tl := cArgs[2]!
    let decExpr := Lean.mkApp2 (Lean.mkConst ``varKeyEqBool []) k y
    let rDec ← normPureCbv decExpr
    let pDec ← match rDec.proof? with | some p => pure p | none => Lean.Meta.mkEqRefl decExpr
    if rDec.expr.isConstOf ``Bool.true then
      let hv ← match hvProof? with
        | some h => Lean.Meta.mkExpectedTypeHint h (← Lean.Meta.mkEq v targetVal)
        | none => Lean.Meta.mkExpectedTypeHint (← Lean.Meta.mkEqRefl targetVal) (← Lean.Meta.mkEq v targetVal)
      return Lean.mkAppN (Lean.mkConst ``lookup_cons_hit []) #[k, y, v, targetVal, tl, pDec, hv]
    else if rDec.expr.isConstOf ``Bool.false then
      let pStep := Lean.mkAppN (Lean.mkConst ``lookup_cons_miss []) #[k, y, v, tl, pDec]
      let pRest ← proveLookup (fuel - 1) optTy tl y targetVal hvProof?
      return Lean.mkAppN (Lean.mkConst ``eq_trans_left [])
        #[optTy, mkLookup vs, mkLookup tl, someTarget, pStep, pRest]
    else
      throwError "proveLookup: decide ({k} = {y}) did not reduce to bool: {rDec.expr}"
  throwError "proveLookup: unexpected DataEnv head {vs.getAppFn}"

local elab "prove_getVar" : tactic => Lean.Elab.Tactic.withMainContext do
  let mvarId ← Lean.Elab.Tactic.getMainGoal
  let tgt := (← Lean.instantiateMVars (← mvarId.getType)).consumeMData
  let some (optTy, lhs, rhs) := tgt.eq? | throwError "prove_getVar: expected equality"
  let lhs := lhs.consumeMData
  let rhs := rhs.consumeMData
  unless lhs.isAppOfArity ``LLBCSharp.SemEnv.getVar 3 && rhs.isAppOfArity ``Option.some 2 do
    throwError "prove_getVar: expected SemEnv.getVar ρ y = some val"
  let lArgs := lhs.getAppArgs
  let env := lArgs[1]!.consumeMData
  let y := lArgs[2]!
  unless env.isAppOfArity ``LLBCSharp.SemEnv.mk 3 do
    throwError "prove_getVar: expected SemEnv.mk"
  let vs := env.getAppArgs[1]!
  let targetVal := rhs.appArg!
  let prf ← proveLookup 60 optTy vs y targetVal none
  mvarId.assign (← Lean.Meta.mkExpectedTypeHint prf tgt)
  Lean.Elab.Tactic.replaceMainGoal []

local elab "prove_getVar_cast " hId:ident : tactic => Lean.Elab.Tactic.withMainContext do
  let mvarId ← Lean.Elab.Tactic.getMainGoal
  let hPrf := (← Lean.Meta.getLocalDeclFromUserName hId.getId).toExpr
  let tgt := (← Lean.instantiateMVars (← mvarId.getType)).consumeMData
  let some (optTy, lhs, rhs) := tgt.eq? | throwError "prove_getVar_cast: expected equality"
  let lhs := lhs.consumeMData
  let rhs := rhs.consumeMData
  unless lhs.isAppOfArity ``LLBCSharp.SemEnv.getVar 3 && rhs.isAppOfArity ``Option.some 2 do
    throwError "prove_getVar_cast: expected SemEnv.getVar ρ y = some val"
  let lArgs := lhs.getAppArgs
  let env := lArgs[1]!.consumeMData
  let y := lArgs[2]!
  unless env.isAppOfArity ``LLBCSharp.SemEnv.mk 3 do
    throwError "prove_getVar_cast: expected SemEnv.mk"
  let vs := env.getAppArgs[1]!
  let targetVal := rhs.appArg!
  let prf ← proveLookup 60 optTy vs y targetVal (some hPrf)
  mvarId.assign (← Lean.Meta.mkExpectedTypeHint prf tgt)
  Lean.Elab.Tactic.replaceMainGoal []

local elab "norm_restrict_arg" : tactic => Lean.Elab.Tactic.withMainContext do
  let mvarId ← Lean.Elab.Tactic.getMainGoal
  let tgt := (← Lean.instantiateMVars (← mvarId.getType)).consumeMData
  let some (eqTy, lhs, rhs) := tgt.eq? | throwError "norm_restrict_arg: expected equality"
  let lhs := lhs.consumeMData
  unless lhs.isAppOfArity ``LLBCSharp.SemEnv.restrictToState 3 do
    throwError "norm_restrict_arg: expected restrictToState on LHS"
  let args := lhs.getAppArgs
  let rIn ← normSemEnvFast 200 args[2]!
  let mid1 := Lean.mkAppN lhs.getAppFn (args.set! 2 rIn.expr)
  let newTgt ← Lean.Meta.mkEq mid1 rhs
  let newMVar ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar newTgt
  match rIn.proof? with
  | none => mvarId.assign newMVar
  | some pIn =>
    let p1 ← Lean.Meta.mkCongrArg lhs.appFn! pIn
    mvarId.assign (Lean.mkAppN (Lean.mkConst ``eq_trans_left [])
      #[eqTy, lhs, mid1, rhs, p1, newMVar])
  Lean.Elab.Tactic.replaceMainGoal [newMVar.mvarId!]

local elab "peel_bind_ret_direct" : tactic => Lean.Elab.Tactic.withMainContext do
  let isStop (e : Lean.Expr) : Bool :=
    match e.getAppFn.constName? with
    | some n => isITreeStop n
    | none => false
  let mvarId ← Lean.Elab.Tactic.getMainGoal
  let tgt := (← Lean.instantiateMVars (← mvarId.getType)).consumeMData
  let cFn := tgt.appFn!
  let wpExpr := tgt.appArg!.consumeMData
  let wpArgs := wpExpr.getAppArgs
  let tOrig := wpArgs[8]!.consumeMData
  let tTy ← Lean.Meta.inferType tOrig
  let mut cur := tOrig
  let mut pf? : Option Lean.Expr := none
  for _ in [:30] do
    cur ← Lean.Meta.whnfHeadPred cur (fun e => pure (!isStop e))
    if cur.isAppOfArity ``ITree.bind 5 then
      let bArgs := cur.getAppArgs
      let wl ← Lean.Meta.whnfHeadPred bArgs[3]! (fun e => pure (!isStop e))
      if wl.isAppOfArity ``ITree.ret 3 then
        let rVal := wl.appArg!
        let pBr := Lean.mkAppN (Lean.mkConst ``ITree.bind_ret cur.getAppFn.constLevels!)
          #[bArgs[0]!, bArgs[1]!, bArgs[2]!, rVal, bArgs[4]!]
        let next := (← Lean.Meta.inferType pBr).appArg!
        pf? ← joinEqProofsKnown tTy tOrig cur next pf? (some pBr)
        cur := next
      else if wl.isAppOfArity ``ITree.bind 5 then
        let iArgs := wl.getAppArgs
        let pBa := Lean.mkAppN (Lean.mkConst ``ITree.bind_assoc cur.getAppFn.constLevels!)
          #[bArgs[0]!, iArgs[1]!, iArgs[2]!, bArgs[2]!, iArgs[3]!, iArgs[4]!, bArgs[4]!]
        let next := (← Lean.Meta.inferType pBa).appArg!
        pf? ← joinEqProofsKnown tTy tOrig cur next pf? (some pBa)
        cur := next
      else
        break
    else
      break
  let wpNew := Lean.mkAppN wpExpr.getAppFn (wpArgs.set! 8 cur)
  let tgtNew := Lean.mkApp cFn wpNew
  let newMVar ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar tgtNew
  match pf? with
  | none => mvarId.assign newMVar
  | some pf =>
    mvarId.assign (Lean.mkAppN (Lean.mkConst ``ctx_wpWith_congr [])
      (wpArgs.extract 0 8 ++ #[tOrig, cur, wpArgs[9]!, cFn, pf, newMVar]))
  Lean.Elab.Tactic.replaceMainGoal [newMVar.mvarId!]

local elab "step_wp_direct" : tactic => Lean.Elab.Tactic.withMainContext do
  let mvarId ← Lean.Elab.Tactic.getMainGoal
  let tgt := (← Lean.instantiateMVars (← mvarId.getType)).consumeMData
  let cFn := tgt.appFn!
  let wpExpr := tgt.appArg!.consumeMData
  let wpArgs := wpExpr.getAppArgs
  let t := wpArgs[8]!.consumeMData
  let tTy ← Lean.Meta.inferType t
  let res ← normITreeCbvFuel 400 tTy t
  let wpNew := Lean.mkAppN wpExpr.getAppFn (wpArgs.set! 8 res.expr)
  let tgtNew := Lean.mkApp cFn wpNew
  let newMVar ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar tgtNew
  match res.proof? with
  | none =>
    mvarId.assign newMVar
  | some pf =>
    let pfApp := Lean.mkAppN (Lean.mkConst ``ctx_wpWith_congr [])
      (wpArgs.extract 0 8 ++ #[t, res.expr, wpArgs[9]!, cFn, pf, newMVar])
    mvarId.assign pfApp
  Lean.Elab.Tactic.replaceMainGoal [newMVar.mvarId!]

private theorem wp_loop_guard_main {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF] (γt : LLBC.ThreadId) :
    ⊢@{IProp GF} wp (mutexGuardAllMagicSpecs (hlc := hlc) (GF := GF) γt) ⊤
      (loop_guard_main_sem [])
      (fun r => iprop(⌜Sum.casesOn r (fun ret => ret.1 = .lit .unit) (fun _ => False)⌝)) := by
  let hm := mutexGuardMagicSpecsIn_self (hlc := hlc) (GF := GF) γt
  rw [loop_guard_main_body_eq]
  unfold LeanDev.ITree.Iris.wp loop_guard_main_body
  step_wp_itree
  wp_later; imodintro; inext
  wp_bind
  iapply (wpWith_mg_mutex_new_fSem hm 0)
  iintro %mid Hmod Hlf
  step_wp_itree
  wp_later; imodintro; inext
  wp_bind
  iapply (wpWith_mg_mutex_lock_fSem hm mid 0) $$ Hmod Hlf
  iintro %mgid Hmg Htok Hlf
  step_wp_itree
  iapply (wpWith_bind_coind_loop_restrict_invariant (fun Ω_inv ρ => iprop(
    ∃ (k : Nat) (b2 : LLBCSharp.BackClosure SpecE),
      ⌜k ≤ 5 ∧
        ρ = mkLoopEnv Ω_inv mid mgid k b2 ∧
        (∀ xs, ∃ vs, b2 xs = ITree.ret vs)⌝ ∗
      mutexGuardModel mgid (1 : _root_.Iris.Qp).half (.lit (.int (k : Int))) ∗
      mutexGuardCinvTok .int mid mgid ∗
      mutex3LockFlag mid (1 : _root_.Iris.Qp).half true)))
  · iintro !> %ρ ⟨%k, %b2, ⟨%hk, %hρ, %hb2_ret⟩, Hmg, Htok, Hlf⟩
    flat_env_hyp hρ
    subst hρ
    step_wp_itree
    by_cases hk5 : k = 5
    · subst hk5
      step_wp_itree
      dsimp only [Sum.elim]; imodintro
      step_wp_itree
      wp_later; imodintro; inext
      wp_bind
      iapply (wpWith_mg_guard_deref_fSem hm mid mgid 5) $$ Hmg
      iintro Hmg
      step_wp_itree
      wp_later; imodintro; inext
      wp_bind
      iapply (wpWith_mg_guard_drop_fSem hm mid mgid 5) $$ Hmg Htok Hlf
      iintro Hmod Hlf
      step_wp_itree
      obtain ⟨vs_b, hvs_b⟩ := hb2_ret []
      conv => arg 2; arg 4; arg 1; rw [hvs_b]
      step_wp_itree
      wp_later; imodintro; inext
      wp_bind
      iapply (wpWith_mg_mutex_into_inner_fSem hm mid 5) $$ Hmod Hlf
      step_wp_itree
    · have hcond : LLBCSharp.DataVal.lit (.bool (decide ((k : Int) = 5))) =
          .lit (.bool Bool.false) := by
        rw [decide_eq_false (by omega)]
      elim_cond_false_direct hcond
      peel_bind_ret_direct
      wp_bind_direct
      wp_later_direct; imodintro; inext
      iapply (wpWith_mg_guard_deref_mut_fSem hm mid mgid (k : Int)) $$ Hmg
      step_wp_direct
      wp_bind_direct
      have hcast : LLBCSharp.DataVal.lit (.int ((k : Int) + 1)) =
          .lit (.int ((k + 1 : Nat) : Int)) :=
        congrArg (fun z => LLBCSharp.DataVal.lit (.int z)) (by omega)
      iapply (wpWith_mg_mut_exit_wand hm mid mgid (.lit (.int ((k + 1 : Nat) : Int)))
        (by rw [← hcast]; rfl))
      iintro Hmg'
      step_wp_direct
      wp_ret_direct
      imodintro
      dsimp only [Sum.elim]
      inext
      iexists (k + 1), _
      isplitl []
      · ipureintro
        refine ⟨by omega, ?_, ?_⟩
        · norm_restrict_arg
          refine restrictToState_eq_mkLoopEnv rfl rfl (fun A hA => ?_) _ mid mgid (k + 1) _
            ?_ ?_ ?_ ?_ ?_ ?_ rfl
          · simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hA
            subst hA; exact .inr ⟨rfl, List.Mem.head _⟩
          · prove_getVar
          · prove_getVar
          · prove_getVar
          · prove_getVar
          · prove_getVar_cast hcast
          · prove_getVar_cast hcast
        · intro xs
          close_exists_ret b2 hb2_ret
      · iframe Hmg' Htok Hlf
  · iexists 0, _
    isplitl []
    · ipureintro
      refine ⟨by omega, ?_, ?_⟩
      · norm_restrict_arg
        refine restrictToState_eq_mkLoopEnv rfl rfl (fun A hA => ?_) _ mid mgid 0 _
          rfl rfl rfl rfl rfl rfl rfl
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hA
        subst hA; exact .inr ⟨rfl, List.Mem.head _⟩
      · intro xs
        simp only [ITree.bind_ret]
        exact ⟨_, rfl⟩
    · iframe Hmg Htok Hlf

private theorem loopMgLinkedProg_externs_sound :
    let hMG : Nonempty (MutexGuardGpreS MutexGuardS) := ⟨instMutexGuardGpreS_MutexGuardS⟩
    let instMG : MutexGuardGpreS MutexGuardS := chosenMutexGuardGpreS MutexGuardS hMG
    ∀ [_instBase : LLBC.Iris.LLBCBaseGS .hasLC MutexGuardS] (ef : ExternFunNested SpecE),
      ef ∈ loopMgLinkedProg.externFuns →
      let _ : LLBC.Iris.LLBCGS .hasLC MutexGuardS := lpNestedGS loopMgLinkedProg
      @ExternFnBodySoundNested .hasLC .NotStuck MutexGuardS _ SpecE
        (fun γt => @mutexGuardAllMagicSpecs .hasLC MutexGuardS
          (lpNestedGS loopMgLinkedProg) (@PL.Iris.PLGS.invGS .hasLC MutexGuardS _) instMG γt)
        loopMgLinkedProg ef := by
  intro hMG instMG _instBase ef hef
  letI : MutexGuardGpreS MutexGuardS := instMG
  letI : LLBC.Iris.LLBCGS .hasLC MutexGuardS := lpNestedGS loopMgLinkedProg
  have hadt : HasMutexGuardAdtEnv (hlc := .hasLC) (GF := MutexGuardS) loopMgLinkedProg.adtEnv := by
    change HasMutexGuardAdtEnv (hlc := .hasLC) (GF := MutexGuardS)
      (dynMutexGuardAdtEnv (hlc := .hasLC) (GF := MutexGuardS))
    rw [dynMutexGuardAdtEnv_eq hMG]
    exact mutexGuardAdtEnv_hasMutexGuardAdtEnv
  exact mgExternFuns_sound rfl (by decide) hadt
    (hasMutexGuardMagicSpecs_self (hlc := .hasLC) (GF := MutexGuardS)) ef hef

private theorem loopMgLinkedProg_borrow_checks :
    ∀ fd ∈ loopMgLinkedProg.safeFuns, ∃ f_sem, loopMgLinkedProg.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested loopMgLinkedProg.toSymbolicProg loopMgLinkedProg.fnEnv
        fd.toSymbolicFunDecl f_sem := by
  intro fd hfd
  simp only [loopMgLinkedProg, List.mem_cons, List.not_mem_nil, _root_.or_false] at hfd
  rcases hfd with rfl
  exact ⟨_, rfl, .inl loop_guard_main_borrowChecksSem⟩

private theorem loopMgLinkedProg_safe_sound {hlc : HasLC} {st : _root_.Iris.Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    (MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE) :
    SafeFnBodySoundNestedProp st GF loopMgLinkedProg MSpecs :=
  safeFnBodySoundNestedProp_of_stage1b MSpecs mgExternFuns_wf (by decide)
    loopMgLinkedProg_borrow_checks

/-- End-to-end Iris `.NotStuck` `PL` adequacy theorem for `loop_guard_main`. -/
theorem loop_guard_main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "loop_guard_main" [])
      (initPLProgRtState loopMgLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit .unit]) := by
  let hMG : Nonempty (MutexGuardGpreS MutexGuardS) := ⟨instMutexGuardGpreS_MutexGuardS⟩
  let instMG : MutexGuardGpreS MutexGuardS := chosenMutexGuardGpreS MutexGuardS hMG
  refine pl_adequate_lit_of_linkedProgNested_wp_gen
    (GF := MutexGuardS) (lp := loopMgLinkedProg)
    (by decide) mgExternFuns_wf loopMgLinkedProg_borrow_checks
    (sig := loopGuardMainDecl.sig) .unit
    rfl rfl rfl
    (f_sem := loop_guard_main_sem)
    rfl (fun {inst} γt => ?_)
  let MSpecs : LLBC.ThreadId → MagicSpecs MutexGuardS SpecE := fun γt' =>
    @mutexGuardAllMagicSpecs .hasLC MutexGuardS
      (lpNestedGS loopMgLinkedProg) (@PL.Iris.PLGS.invGS .hasLC MutexGuardS _) instMG γt'
  imodintro
  iexists MSpecs
  isplitl []
  · ipureintro
    exact ⟨loopMgLinkedProg_safe_sound MSpecs, fun ef hef => loopMgLinkedProg_externs_sound ef hef⟩
  · iapply (@wp_loop_guard_main .hasLC MutexGuardS (lpNestedGS loopMgLinkedProg) instMG γt)

def example_unsafe_mutex_guard_loop : IO Unit :=
  IO.println "UnsafeMutexGuardLoop: loop_guard_main (5 guard_deref_mut iterations, mergeParentChildWaits + substSymB) verified!"

end LeanDev.LLBC.UnsafeMutexGuardLoop
