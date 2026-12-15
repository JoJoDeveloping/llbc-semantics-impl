import LeanDev.Examples.Lib.PanicUnwind
import LeanDev.Examples.Lib.BoxLeakVal
import LeanDev.Examples.Lib.MutexGuardSound
import LeanDev.Examples.Lib.RefMutSound
import LeanDev.Examples.UnsafeExternIntVec
import LeanDev.LinkedProgNestedAdequacy
import LeanDev.Elab.CompileLLBC
import LeanDev.Examples.Utils

/-!
# Flagship RAII Unwind-Drop, `ManuallyDrop` Leak, Custom `Vec` Cleanup, & Double-Panic Abort (`PanicUnwindRAII`)

Implements Wave W6b flagship case studies from `PLAN_PANIC_UNWIND.md` (§6.1.5a, §6.1.5b, §6.1.8a, §6.1.8b):
1. **`cs5a_mutex_unwind_drop_adequate` & `cs5a_static_mutex_unwind_drop_adequate` (§6.1.5a)**:
   Real `guard_drop` on a `callUnwind` unwind edge unlocking `&'0 Mutex<Int>` and `'static`
   `&'static Mutex<Int>` (coerced `'static ↦ '0`, alongside `'static` `&'static mut Int` reborrowed as `&'0 mut Int`)
   so `main` re-locks the mutex after `catch_unwind` and observes the pre-panic mutation (`42`).
2. **`cs5b_refcell_unwind_drop_adequate` & `cs5b_refcell_leak_caught_double_borrow_adequate` (§6.1.5b)**:
   (i) `refmut_drop` on a `callUnwind` unwind edge restoring `RefCell` flag `-1 → 0` so `main`
   borrows mutably again after `catch_unwind` (`42 + 8 = 50`);
   (ii) `ManuallyDrop`-style leak (`onUnwind := .panic`, `ToAbs.symB`) leaving `RefCell` in
   `LeakedMut` (`flag = -1`), followed by a second `catch_unwind` catching the `flag ≠ 0`
   double-borrow panic on `refcell_borrow_mut` and `refcell_into_inner` recovering `42`.
3. **`cs8a_custom_unwind_vec_loop_adequate` (§6.1.8a)**:
   Custom `onUnwind` block popping a heap-allocated `Vec<Int>` in a `loop`, freeing its backing
   buffer via `vec_free`, and mutating caller `&'0 mut Int` (`0 + 10 + 100 = 110`) before `.panic`.
4. **`cs8b_double_panic_abort_adequate` (§6.1.8b)**:
   Rust double-panic during unwind cleanup (`onUnwind := .abort` / `UnwindTerminate(InCleanup)`)
   terminating at `.eff .abort` and bypassing an outer `catch_unwind`.
-/

namespace LeanDev.LLBC.PanicUnwind

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.IrisWP
open LeanDev.LLBC.PanicUnwindLib
open LeanDev.UnsafeAutomation
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Shared Panicking Helpers (`might_panic_mut`, `might_panic_unit`) & `wpWith_cut_unwind` -/

/-- Cut rule for a panicking `catch_unwind` callback `t`: splits `wpWith MSpecs M Φ_panic t Φ`
    into proving `wpWith MSpecs M P t (fun _ => False)` (with compact unwind invariant `P`)
    and `P -∗ Φ_panic` (the `Err(())` continuation). -/
private theorem wpWith_cut_unwind {hlc : HasLC} {GF : BundledGFunctors}
    [_root_.Iris.InvGS_gen hlc GF] {Eff : Effect}
    {MSpecs : MagicSpecs GF Eff} {M : CoPset} {R : Type}
    (P : IProp GF) {Φ_panic : IProp GF} {Φ : R → IProp GF}
    {t : ITree (BaseE ⊕ₑ Eff) R} :
    ⊢ (P -∗ Φ_panic) -∗
      wpWith MSpecs M P t (fun _ => iprop(False)) -∗
      wpWith MSpecs M Φ_panic t Φ := by
  iintro HP Hwp
  iapply wpWithAbort_wand_fupd $$ [HP] [] [] Hwp
  · iintro Hp; imodintro; iapply HP $$ Hp
  · iintro H; iexfalso; iexact H
  · iintro %_ H; iexfalso; iexact H

private def MPM_P   : TypedVar := Var.of "p" (.refMut 0 .int)
private def MPM_RET : TypedVar := Var.of "ret" .unit

/-- `fn might_panic_mut<'0>(p: &'0 mut Int) -> ()`: unconditionally panics while holding `p`,
    exercising `ReorgITree` loan termination of `p` before running the caller's `onUnwind` edge. -/
def mightPanicMutDecl : LLBC.FunDecl :=
  { name := "might_panic_mut"
    regions := [0]
    params := [MPM_P.decl]
    locals := []
    retVar := MPM_RET
    retTy := .unit
    body := panic }

private def MPU_RET : TypedVar := Var.of "ret" .unit

/-- `fn might_panic_unit() -> ()`: unconditionally panics. -/
def mightPanicUnitDecl : LLBC.FunDecl :=
  { name := "might_panic_unit"
    regions := []
    params := []
    locals := []
    retVar := MPU_RET
    retTy := .unit
    body := panic }

/-! ## Section 1: `cs5a` — Real `MutexGuard::drop` on Call Unwind Edge (§6.1.5a) -/

section CS5aMutex

open LeanDev.LLBC.UnsafeCellLib hiding toLLBCTy_toSymbolicTy
open LeanDev.LLBC.MutexGuardLib
open LeanDev.LLBC.BoxLeakValLib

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

/-! ### Subcase 5a(i): Finite `&'0 Mutex<Int>` Unwind-Edge `guard_drop` -/

private def C5A_CB_M    : TypedVar := Var.of "m" (.ref 0 (.adt (mutexSpec .int)))
private def C5A_CB_G    : TypedVar := Var.of "g" (.adt (mutexGuardSpec 0 .int))
private def C5A_CB_GM   : TypedVar := Var.of "gm" (.refMut 1 (.adt (mutexGuardSpec 0 .int)))
private def C5A_CB_P    : TypedVar := Var.of "p" (.refMut 1 .int)
private def C5A_CB_TMP  : TypedVar := Var.of "tmp" .unit
private def C5A_CB_UOK  : TypedVar := Var.of "u_ok" .unit
private def C5A_CB_UUNW : TypedVar := Var.of "u_unw" .unit
private def C5A_CB_RET  : TypedVar := Var.of "ret" .unit

/-- Callback `cs5a_cb<'0>(m: &'0 Mutex<Int>) -> ()`:
    locks `m` into `g`, writes `*p = 42` via `guard_deref_mut(&mut g)`, and calls
    `might_panic_mut(move p)` with `onUnwind := { guard_drop(move g) [onUnwind := abort]; panic }`
    (and `guard_drop(move g)` on the normal path). -/
def cs5aCbDecl : LLBC.FunDecl :=
  { name := "cs5a_cb"
    regions := [0]
    params := [C5A_CB_M.decl]
    locals := [C5A_CB_G.decl, C5A_CB_GM.decl, C5A_CB_P.decl, C5A_CB_TMP.decl,
      C5A_CB_UOK.decl, C5A_CB_UUNW.decl]
    retVar := C5A_CB_RET
    retTy := .unit
    body := seq [
      call C5A_CB_G "mutex_lock" [C5A_CB_M.moved],
      C5A_CB_GM.assign_to (C5A_CB_G.borrowed Mut),
      call C5A_CB_P "guard_deref_mut" [C5A_CB_GM.moved],
      (C5A_CB_P.toPlace.deref).assign_to (i 42),
      callUnwind C5A_CB_TMP "might_panic_mut" [C5A_CB_P.moved]
        (seq [
          callUnwind C5A_CB_UUNW "guard_drop" [C5A_CB_G.moved] abort,
          panic
        ]),
      call C5A_CB_UOK "guard_drop" [C5A_CB_G.moved],
      C5A_CB_RET.assign_to u,
      ret
    ] }

private def C5A_M   : TypedVar := Var.of "m" (.adt (mutexSpec .int))
private def C5A_R1  : TypedVar := Var.of "r1" (.ref 0 (.adt (mutexSpec .int)))
private def C5A_RES : TypedVar := Var.of "res" (.sum .unit .unit)
private def C5A_R2  : TypedVar := Var.of "r2" (.ref 0 (.adt (mutexSpec .int)))
private def C5A_G2  : TypedVar := Var.of "g2" (.adt (mutexGuardSpec 0 .int))
private def C5A_GS2 : TypedVar := Var.of "gs2" (.ref 1 (.adt (mutexGuardSpec 0 .int)))
private def C5A_V2  : TypedVar := Var.of "v2" (.ref 1 .int)
private def C5A_VAL : TypedVar := Var.of "val" .int
private def C5A_U2  : TypedVar := Var.of "u2" .unit
private def C5A_FIN : TypedVar := Var.of "fin" .int
private def C5A_C   : TypedVar := Var.of "c" .bool
private def C5A_RET : TypedVar := Var.of "ret" .int

/-- `cs5a_main() -> Int`: wraps `cs5a_cb(&m)` in `catch_unwind_cs5a`, asserts `Err(())`,
    re-locks `m` (`mutex_lock`!), verifies `*v2 == 42` via `guard_deref`, drops `g2`,
    calls `mutex_into_inner`, and returns `42`. -/
def cs5aMainDecl : LLBC.FunDecl :=
  { name := "cs5a_main"
    regions := []
    params := []
    locals := [C5A_M.decl, C5A_R1.decl, C5A_RES.decl, C5A_R2.decl, C5A_G2.decl,
      C5A_GS2.decl, C5A_V2.decl, C5A_VAL.decl, C5A_U2.decl, C5A_FIN.decl, C5A_C.decl]
    retVar := C5A_RET
    retTy := .int
    body := seq [
      call C5A_M "mutex_new" [i 10],
      C5A_R1.assign_to (C5A_M.borrowed Shr),
      call C5A_RES "catch_unwind_cs5a" [C5A_R1.moved],
      C5A_R2.assign_to (C5A_M.borrowed Shr),
      call C5A_G2 "mutex_lock" [C5A_R2.moved],
      C5A_GS2.assign_to (C5A_G2.borrowed Shr),
      call C5A_V2 "guard_deref" [C5A_GS2.moved],
      C5A_VAL.assign_to C5A_V2.toPlace.deref.copied,
      call C5A_U2 "guard_drop" [C5A_G2.moved],
      call C5A_FIN "mutex_into_inner" [C5A_M.moved],
      matchon C5A_RES.toPlace panic skip,
      C5A_C.assign_to (C5A_VAL.copied.eq (i 42)),
      assert_ C5A_C.copied,
      C5A_C.assign_to (C5A_FIN.copied.eq (i 42)),
      assert_ C5A_C.copied,
      C5A_RET.assign_to C5A_FIN.copied,
      ret
    ] }

def cs5aSymProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg [mightPanicMutDecl, cs5aCbDecl, cs5aMainDecl] ++
    (ExternFunNested.stubOfSig (catchUnwindSig cs5aCbDecl.sig "catch_unwind_cs5a") ::
      mgExternFuns.map (·.toSymbolicStub))

#compile_llbc (eff := SpecE) (fuel := 35)
  (externMayUnwind := fun _ => Bool.false)
  (fnEnv := mgExternFnEnv)
  cs5aSymProg
  (LLBCSharp.toSymbolicFunDecl mightPanicMutDecl)

noncomputable def cs5aCbBaseFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [("might_panic_mut",
      LLBCSharp.wrapFnToSemPanic (LLBCSharp.toSymbolicFunDecl mightPanicMutDecl) might_panic_mut)]
    mgExternFnEnv

#compile_llbc (eff := SpecE) (fuel := 35)
  (externMayUnwind := fun _ => Bool.false)
  (fnEnv := cs5aCbBaseFnEnv)
  cs5aSymProg
  (LLBCSharp.toSymbolicFunDecl cs5aCbDecl)

noncomputable def cs5aExternFuns : List (ExternFunNested SpecE) :=
  catchUnwindExtern cs5aCbDecl.sig
    (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl cs5aCbDecl) cs5a_cb)
    "catch_unwind_cs5a" :: mgExternFuns

theorem cs5aExternFuns_wf : ∀ ef ∈ cs5aExternFuns, ef.WellFormed := by
  intro ef hef
  simp only [cs5aExternFuns, List.mem_cons] at hef
  rcases hef with rfl | hmg
  · exact catchUnwindExtern_wf _ "catch_unwind_cs5a"
  · exact mgExternFuns_wf ef hmg

noncomputable def cs5aMainBaseFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [("catch_unwind_cs5a",
      (catchUnwindExtern cs5aCbDecl.sig
        (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl cs5aCbDecl) cs5a_cb)
        "catch_unwind_cs5a").fSem)]
    cs5aCbBaseFnEnv

#compile_llbc (eff := SpecE) (fuel := 35)
  (externMayUnwind := fun _ => Bool.false)
  (fnEnv := cs5aMainBaseFnEnv)
  cs5aSymProg
  (LLBCSharp.toSymbolicFunDecl cs5aMainDecl)

noncomputable def cs5aLinkedProg : LinkedProgNested SpecE :=
  { externFuns := cs5aExternFuns
    safeFuns := [mightPanicMutDecl, cs5aCbDecl, cs5aMainDecl].map LLBCSharp.SafeFunDecl.ofDecl
    safeFnEnv := LLBCSharp.buildFnEnv
      [ ("might_panic_mut",
          LLBCSharp.wrapFnToSemPanic (LLBCSharp.toSymbolicFunDecl mightPanicMutDecl) might_panic_mut),
        ("cs5a_cb",
          LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl cs5aCbDecl) cs5a_cb),
        ("cs5a_main",
          LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl cs5aMainDecl) cs5a_main) ]
      fun _ => none
    adtEnv := fun {_ _ _} => dynMutexGuardAdtEnv
    adtEnv_wf := fun {_ _ _} => dynMutexGuardAdtEnv_wf }

private theorem cs5aLinkedProg_bc :
    ∀ fd ∈ cs5aLinkedProg.safeFuns, ∃ f_sem, cs5aLinkedProg.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested cs5aLinkedProg.toSymbolicProg cs5aLinkedProg.fnEnv
        fd.toSymbolicFunDecl f_sem := by
  intro fd hfd
  simp only [cs5aLinkedProg, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    _root_.or_false] at hfd
  rcases hfd with rfl | rfl | rfl
  · refine ⟨_, rfl, .inl ((might_panic_mut_borrow_checks.congr_fnEnv_called ?_).to_borrowChecksSem)⟩
    intro fn hmem
    have hc : (LLBCSharp.toSymbolicFunDecl mightPanicMutDecl).body.calledFuns = [] := by decide
    rw [hc] at hmem; cases hmem
  · exact ⟨_, rfl, .inl (by prove_borrow_checks cs5a_cb_borrow_checks)⟩
  · exact ⟨_, rfl, .inl (by prove_borrow_checks cs5a_main_borrow_checks)⟩

private theorem wp_cs5a_main {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF] (γt : LLBC.ThreadId) :
    ⊢@{IProp GF} wp (mutexGuardAllMagicSpecs (hlc := hlc) (GF := GF) γt) ⊤
      (cs5a_main ()) (fun r => iprop(⌜r = 42⌝)) := by
  let hm := mutexGuardMagicSpecsIn_self (hlc := hlc) (GF := GF) γt
  have hdt_lit : ∀ z : Int, LLBCSharp.DataValHasTy (.lit (.int z))
      (LLBCSharp.eraseTyData (toSymbolicTy .int)) := by
    intro z; simp [toSymbolicTy]; constructor
  ihave #Hdt10 : ⌜LLBCSharp.DataValHasTy (LLBCSharp.toDataVal (toSymbolicTy .int) (10 : Int))
      (LLBCSharp.eraseTyData (toSymbolicTy .int))⌝ $$ []
  · ipureintro; exact dataValHasTy_toDataVal_int 10
  ihave #Hdt42_dv : ⌜LLBCSharp.DataValHasTy (LLBCSharp.toDataVal (toSymbolicTy .int) (42 : Int))
      (LLBCSharp.eraseTyData (toSymbolicTy .int))⌝ $$ []
  · ipureintro; exact dataValHasTy_toDataVal_int 42
  ihave #Hdt42 : ⌜LLBCSharp.DataValHasTy (.lit (.int 42))
      (LLBCSharp.eraseTyData (toSymbolicTy .int))⌝ $$ []
  · ipureintro; exact hdt_lit 42
  unfold LeanDev.ITree.Iris.wp
  dsimp only [cs5a_main, cs5a_cb, might_panic_mut]
  itree_steps
  wp_bind
  wp_apply (wp_mutex3_new_trigger hm .int (10 : Int)) $$ Hdt10
  iintro %mid ⟨Hmod, Hlf⟩
  itree_steps
  iapply (wpWith_cut_unwind iprop(
    mutex3Model mid (1 : _root_.Iris.Qp).half (LLBCSharp.toDataVal (toSymbolicTy .int) (42 : Int), 0) ∗
    mutex3LockFlag mid (1 : _root_.Iris.Qp).half false)) $$ []
  · -- After `catch_unwind_cs5a` catches unwind as `Err(())`, `cs5a_main` re-locks `m` and reads `42`:
    iintro ⟨Hmod42, Hlf42⟩
    itree_steps
    wp_bind
    wp_apply (wp_mutex3_lock_enter_trigger hm .int mid (LLBCSharp.toDataVal (toSymbolicTy .int) (42 : Int))) $$ Hdt42_dv Hmod42 Hlf42
    iintro %z2 ⟨%hz2, Hlf2⟩
    have hhv2 : LLBCSharp.toDataVal (toSymbolicTy .int) (dataToEraseTy (toSymbolicTy .int) z2) =
        LLBCSharp.toDataVal (toSymbolicTy .int) (42 : Int) := by
      rw [toDataVal_dataToEraseTy]; exact hz2
    itree_steps
    rw [hhv2]
    wp_bind
    wp_apply (wp_mutexguard_new_trigger hm .int mid (LLBCSharp.toDataVal (toSymbolicTy .int) (42 : Int)))
    iintro %p2 ⟨%hp2, Hmg2, Htok2⟩
    rcases p2 with ⟨mid2, mgid2⟩
    dsimp only at hp2; subst hp2
    itree_steps
    wp_bind
    wp_apply (wp_guard_deref_call_trigger hm .int mid2 mgid2 (LLBCSharp.toDataVal (toSymbolicTy .int) (42 : Int))) $$ Hmg2
    iintro %z2d ⟨%hz2d, Hmg2'⟩
    have hz2d_val : dataToEraseTy (toSymbolicTy .int) z2d = (42 : Int) := int_eq_of_toDataValD_eq hz2d
    itree_steps
    wp_bind
    wp_apply (wp_guard_drop_call_trigger hm .int mid2 mgid2 (LLBCSharp.toDataVal (toSymbolicTy .int) (42 : Int))) $$ Hmg2' Htok2
    iintro %zd2 %hzd2
    have hhv2_drop : LLBCSharp.toDataVal (toSymbolicTy .int) (dataToEraseTy (toSymbolicTy .int) zd2) =
        LLBCSharp.toDataVal (toSymbolicTy .int) (42 : Int) := by
      rw [toDataVal_dataToEraseTy]; exact hzd2
    itree_steps
    rw [hhv2_drop]
    wp_bind
    wp_apply (wp_mutex3_lock_exit_trigger hm .int mid2 (LLBCSharp.toDataVal (toSymbolicTy .int) (42 : Int))) $$ Hdt42_dv Hlf2
    iintro %_ ⟨Hmod42', Hlf42'⟩
    itree_steps
    irevert Hmod42'
    rw [show LLBCSharp.toDataVal (toSymbolicTy .int) (42 : Int) = .lit (.int 42) from rfl]
    iintro Hmod42'
    wp_bind
    wp_apply (wp_mutex3_into_inner_unlocked_trigger hm .int mid2 (.lit (.int 42))) $$ Hdt42 Hmod42' Hlf42'
    iintro %z_fin %hz_fin
    have hz_fin_val : dataToEraseTy (toSymbolicTy .int) z_fin = (42 : Int) := int_eq_of_toDataValD_eq hz_fin
    rw [hz2d_val, hz_fin_val]
    simp only [↓reduceIte]
    itree_steps
    ipureintro; trivial
  · -- Inside `cs5a_cb(&m)`: lock `m`, write `*p = 42`, panic, and run `guard_drop` on `onUnwind`!
    wp_bind
    wp_apply (wp_mutex3_lock_enter_trigger hm .int mid (LLBCSharp.toDataVal (toSymbolicTy .int) (10 : Int))) $$ Hdt10 Hmod Hlf
    iintro %z0 ⟨%hz0, Hlf1⟩
    have hhv0 : LLBCSharp.toDataVal (toSymbolicTy .int) (dataToEraseTy (toSymbolicTy .int) z0) =
        LLBCSharp.toDataVal (toSymbolicTy .int) (10 : Int) := by
      rw [toDataVal_dataToEraseTy]; exact hz0
    itree_steps
    rw [hhv0]
    wp_bind
    wp_apply (wp_mutexguard_new_trigger hm .int mid (LLBCSharp.toDataVal (toSymbolicTy .int) (10 : Int)))
    iintro %p1 ⟨%hp1, Hmg1, Htok1⟩
    rcases p1 with ⟨mid1, mgid1⟩
    dsimp only at hp1; subst hp1
    itree_steps
    wp_bind
    wp_apply (wp_guard_mut_enter_trigger hm .int mid1 mgid1 (LLBCSharp.toDataVal (toSymbolicTy .int) (10 : Int))) $$ Hmg1
    iintro %_ %_
    itree_steps
    wp_bind
    wp_apply (wp_guard_mut_exit_trigger hm mid1 mgid1
      (LLBC.toDataValD (LLBCSharp.eraseTyData (toSymbolicTy .int)) (42 : Int)))
    iintro %_ Hmg1'
    irevert Hmg1'
    rw [show LLBC.toDataValD (LLBCSharp.eraseTyData (toSymbolicTy .int)) (42 : Int) =
        LLBCSharp.toDataVal (toSymbolicTy .int) (42 : Int) by rfl]
    iintro Hmg1'
    itree_steps
    wp_bind
    wp_apply (wp_guard_drop_call_trigger hm .int mid1 mgid1 (LLBCSharp.toDataVal (toSymbolicTy .int) (42 : Int))) $$ Hmg1' Htok1
    iintro %zd1 %hzd1
    have hhv1 : LLBCSharp.toDataVal (toSymbolicTy .int) (dataToEraseTy (toSymbolicTy .int) zd1) =
        LLBCSharp.toDataVal (toSymbolicTy .int) (42 : Int) := by
      rw [toDataVal_dataToEraseTy]; exact hzd1
    itree_steps
    rw [hhv1]
    wp_bind
    wp_apply (wp_mutex3_lock_exit_trigger hm .int mid1 (LLBCSharp.toDataVal (toSymbolicTy .int) (42 : Int))) $$ Hdt42_dv Hlf1

/-- **Flagship `cs5a` (i) (§6.1.5a)**: Closed Iris `.NotStuck` `PL` adequacy for finite `&'0 Mutex<Int>`
    RAII `guard_drop` on a `callUnwind` unwind edge across `catch_unwind`, re-locking `m` after
    `Err(())` and returning `.val [.lit (.int 42)]`. -/
theorem cs5a_mutex_unwind_drop_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "cs5a_main" [])
      (initPLProgRtState cs5aLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) := by
  let hMG : Nonempty (MutexGuardGpreS MutexGuardS) := ⟨instMutexGuardGpreS_MutexGuardS⟩
  let instMG : MutexGuardGpreS MutexGuardS := chosenMutexGuardGpreS MutexGuardS hMG
  refine LLBC.pl_adequate_lit_of_linkedProgNested_wp
    (GF := MutexGuardS) (lp := cs5aLinkedProg)
    (by decide) cs5aExternFuns_wf (by decide) cs5aLinkedProg_bc
    (sig := cs5aMainDecl.sig) (.int 42) rfl rfl rfl
    (f_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl cs5aMainDecl) cs5a_main)
    rfl (fun [_] γt => ?_)
  letI : MutexGuardGpreS MutexGuardS := instMG
  letI : LLBC.Iris.LLBCGS .hasLC MutexGuardS := lpNestedGS cs5aLinkedProg
  let MSpecs : LLBC.ThreadId → MagicSpecs MutexGuardS SpecE :=
    fun γt' => mutexGuardAllMagicSpecs (hlc := .hasLC) (GF := MutexGuardS) γt'
  have hadt : HasMutexGuardAdtEnv (hlc := .hasLC) (GF := MutexGuardS) cs5aLinkedProg.adtEnv := by
    change HasMutexGuardAdtEnv (hlc := .hasLC) (GF := MutexGuardS)
      (dynMutexGuardAdtEnv (hlc := .hasLC) (GF := MutexGuardS))
    rw [dynMutexGuardAdtEnv_eq hMG]
    exact mutexGuardAdtEnv_hasMutexGuardAdtEnv
  have hm : HasMutexGuardMagicSpecs (hlc := .hasLC) (GF := MutexGuardS) MSpecs :=
    hasMutexGuardMagicSpecs_self
  have hnd : (cs5aLinkedProg.allSigs.map (·.name)).Nodup := by decide
  imodintro
  iexists MSpecs
  isplitl []
  · ipureintro
    intro ef hef
    simp only [cs5aLinkedProg, cs5aExternFuns, mgExternFuns, List.mem_cons, List.not_mem_nil,
      _root_.or_false] at hef
    rcases hef with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact catchUnwindExtern_sound_of_mem .NotStuck MSpecs cs5aLinkedProg
        (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl cs5aCbDecl) cs5a_cb)
        "catch_unwind_cs5a" (by decide)
        (by simp [cs5aLinkedProg, cs5aExternFuns]) rfl rfl rfl
    · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
        (by simp [cs5aLinkedProg, cs5aExternFuns, mgExternFuns]) ?_
      exact mutex3New_externFnBodySound hadt .int rfl rfl rfl hm
    · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
        (by simp [cs5aLinkedProg, cs5aExternFuns, mgExternFuns]) ?_
      exact mutex3IntoInner_externFnBodySound hadt .int rfl rfl hm
    · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
        (by simp [cs5aLinkedProg, cs5aExternFuns, mgExternFuns]) ?_
      exact mutex3Lock_externFnBodySound hadt .int rfl rfl hm
    · exact guardDerefMut_externFnBodySoundNested hadt .int rfl rfl rfl (fun _ => rfl) rfl hm
    · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
        (by simp [cs5aLinkedProg, cs5aExternFuns, mgExternFuns]) ?_
      exact guardDeref_externFnBodySound hadt .int rfl rfl rfl hm
    · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
        (by simp [cs5aLinkedProg, cs5aExternFuns, mgExternFuns]) ?_
      exact guardDrop_externFnBodySound hadt .int rfl rfl rfl hm
  · have hsem_eq :
        LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl cs5aMainDecl) cs5a_main [] =
          ITree.bind (cs5a_main ()).catchUnwind (fun
            | .inl r => .ret (.inl (.lit (.int r), []))
            | .inr () => .ret (.inr [])) :=
      wrapFnToSem_nil_int_eq rfl rfl HEq.rfl
    rw [hsem_eq]
    iapply (wp_bind_catchUnwind_lit_of_wp .int 42 (MSpecs γt) ⊤ (cs5a_main ()) (by intro _; rfl))
    iapply (wp_cs5a_main (hlc := .hasLC) (GF := MutexGuardS) γt)

/-! ### Subcase 5a(ii): `'static` `&'static Mutex<Int>` + `&'static mut Int` Unwind-Edge `guard_drop` -/

private def C5AS_ENV_TY : LLBC.Ty :=
  .pair (.ref LLBCSharp.staticRegion (.adt (mutexSpec .int))) (.refMut 0 .int)

private def C5AS_CB_ENV  : TypedVar := Var.of "env" C5AS_ENV_TY
private def C5AS_CB_MS   : TypedVar := Var.of "ms" (.ref LLBCSharp.staticRegion (.adt (mutexSpec .int)))
private def C5AS_CB_LOG  : TypedVar := Var.of "log" (.refMut 0 .int)
private def C5AS_CB_G    : TypedVar := Var.of "g" (.adt (mutexGuardSpec 1 .int))
private def C5AS_CB_GM   : TypedVar := Var.of "gm" (.refMut 2 (.adt (mutexGuardSpec 1 .int)))
private def C5AS_CB_P    : TypedVar := Var.of "p" (.refMut 2 .int)
private def C5AS_CB_TMP  : TypedVar := Var.of "tmp" .unit
private def C5AS_CB_UOK  : TypedVar := Var.of "u_ok" .unit
private def C5AS_CB_UUNW : TypedVar := Var.of "u_unw" .unit
private def C5AS_CB_RET  : TypedVar := Var.of "ret" .unit

/-- Callback `cs5a_static_cb<'0>(env: (&'static Mutex<Int>, &'0 mut Int)) -> ()`:
    mutates `*log += 58`, locks `&'static Mutex<Int>` via `'static ↦ '0` call coercion into `g`,
    writes `*p = 42`, and drops `g` via `guard_drop` on `might_panic_mut`'s `onUnwind` edge. -/
def cs5aStaticCbDecl : LLBC.FunDecl :=
  { name := "cs5a_static_cb"
    regions := [0]
    params := [C5AS_CB_ENV.decl]
    locals := [C5AS_CB_MS.decl, C5AS_CB_LOG.decl, C5AS_CB_G.decl, C5AS_CB_GM.decl,
      C5AS_CB_P.decl, C5AS_CB_TMP.decl, C5AS_CB_UOK.decl, C5AS_CB_UUNW.decl]
    retVar := C5AS_CB_RET
    retTy := .unit
    body := seq [
      C5AS_CB_MS.assign_to ((C5AS_CB_ENV.field Fst).copied),
      C5AS_CB_LOG.assign_to ((C5AS_CB_ENV.field Snd).moved),
      (C5AS_CB_LOG.toPlace.deref).assign_to ((C5AS_CB_LOG.toPlace.deref.copied).add (i 58)),
      call C5AS_CB_G "mutex_lock" [C5AS_CB_MS.copied],
      C5AS_CB_GM.assign_to (C5AS_CB_G.borrowed Mut),
      call C5AS_CB_P "guard_deref_mut" [C5AS_CB_GM.moved],
      (C5AS_CB_P.toPlace.deref).assign_to (i 42),
      callUnwind C5AS_CB_TMP "might_panic_mut" [C5AS_CB_P.moved]
        (seq [
          callUnwind C5AS_CB_UUNW "guard_drop" [C5AS_CB_G.moved] abort,
          panic
        ]),
      call C5AS_CB_UOK "guard_drop" [C5AS_CB_G.moved],
      C5AS_CB_RET.assign_to u,
      ret
    ] }

private def C5AS_MRAW : TypedVar := Var.of "m_raw" (.adt (mutexSpec .int))
private def C5AS_MPTR : TypedVar := Var.of "m_ptr" (.refMut LLBCSharp.staticRegion (.adt (mutexSpec .int)))
private def C5AS_MS   : TypedVar := Var.of "ms" (.ref LLBCSharp.staticRegion (.adt (mutexSpec .int)))
private def C5AS_CNT  : TypedVar := Var.of "cnt" (.refMut LLBCSharp.staticRegion .int)
private def C5AS_RCNT : TypedVar := Var.of "r_cnt" (.refMut 0 .int)
private def C5AS_ENV  : TypedVar := Var.of "env" C5AS_ENV_TY
private def C5AS_RES  : TypedVar := Var.of "res" (.sum .unit .unit)
private def C5AS_G2   : TypedVar := Var.of "g2" (.adt (mutexGuardSpec 0 .int))
private def C5AS_GS2  : TypedVar := Var.of "gs2" (.ref 1 (.adt (mutexGuardSpec 0 .int)))
private def C5AS_V2   : TypedVar := Var.of "v2" (.ref 1 .int)
private def C5AS_VALM : TypedVar := Var.of "val_m" .int
private def C5AS_VALC : TypedVar := Var.of "val_c" .int
private def C5AS_U2   : TypedVar := Var.of "u2" .unit
private def C5AS_C    : TypedVar := Var.of "c" .bool
private def C5AS_RET  : TypedVar := Var.of "ret" .int

/-- `cs5a_static_main() -> Int`: allocates `&'static Mutex<Int>` (`10`, via `box_leak_mutex` +
    `freezeStatic`) and `&'static mut Int` (`0`, via `box_leak_int`), passes `(ms, &mut *cnt)` to
    `catch_unwind_cs5a_static`, catches the unwind, re-locks `ms` (`'static ↦ '0` coercion),
    verifies `*v2 == 42` and `*cnt == 58`, and returns `100`. -/
def cs5aStaticMainDecl : LLBC.FunDecl :=
  { name := "cs5a_static_main"
    regions := []
    params := []
    locals := [C5AS_MRAW.decl, C5AS_MPTR.decl, C5AS_MS.decl, C5AS_CNT.decl, C5AS_RCNT.decl,
      C5AS_ENV.decl, C5AS_RES.decl, C5AS_G2.decl, C5AS_GS2.decl, C5AS_V2.decl,
      C5AS_VALM.decl, C5AS_VALC.decl, C5AS_U2.decl, C5AS_C.decl]
    retVar := C5AS_RET
    retTy := .int
    body := seq [
      call C5AS_MRAW "mutex_new" [i 10],
      call C5AS_MPTR "box_leak_mutex" [C5AS_MRAW.moved],
      C5AS_MS.assign_to (C5AS_MPTR.toPlace.deref.borrowed Shr),
      call C5AS_CNT "box_leak_int" [i 0],
      C5AS_RCNT.assign_to (C5AS_CNT.toPlace.deref.borrowed Mut),
      C5AS_ENV.assign_to (p C5AS_MS.copied C5AS_RCNT.moved),
      call C5AS_RES "catch_unwind_cs5a_static" [C5AS_ENV.moved],
      call C5AS_G2 "mutex_lock" [C5AS_MS.copied],
      C5AS_GS2.assign_to (C5AS_G2.borrowed Shr),
      call C5AS_V2 "guard_deref" [C5AS_GS2.moved],
      C5AS_VALM.assign_to C5AS_V2.toPlace.deref.copied,
      call C5AS_U2 "guard_drop" [C5AS_G2.moved],
      C5AS_VALC.assign_to C5AS_CNT.toPlace.deref.copied,
      matchon C5AS_RES.toPlace panic skip,
      C5AS_C.assign_to (C5AS_VALM.copied.eq (i 42)),
      assert_ C5AS_C.copied,
      C5AS_C.assign_to (C5AS_VALC.copied.eq (i 58)),
      assert_ C5AS_C.copied,
      C5AS_RET.assign_to (Operand.add C5AS_VALM.copied C5AS_VALC.copied),
      ret
    ] }

def cs5aStaticLeafExterns : List (ExternFunNested SpecE) :=
  (boxLeakStaticExternOf (Eff := SpecE) (.adt (mutexSpec .int)) "box_leak_mutex").toNested ::
  (boxLeakStaticExternOf (Eff := SpecE) .int "box_leak_int").toNested ::
  mgExternFuns

noncomputable def cs5aStaticLeafFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv (cs5aStaticLeafExterns.map fun ef => (ef.sig.name, ef.fSem)) fun _ => none

def cs5aStaticSymProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg [mightPanicMutDecl, cs5aStaticCbDecl, cs5aStaticMainDecl] ++
    (ExternFunNested.stubOfSig (catchUnwindSig cs5aStaticCbDecl.sig "catch_unwind_cs5a_static") ::
      cs5aStaticLeafExterns.map (·.toSymbolicStub))

#compile_llbc (name := might_panic_mut_s) (eff := SpecE) (fuel := 35)
  (externMayUnwind := fun _ => Bool.false)
  (fnEnv := cs5aStaticLeafFnEnv)
  cs5aStaticSymProg
  (LLBCSharp.toSymbolicFunDecl mightPanicMutDecl)

noncomputable def cs5aStaticCbBaseFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [("might_panic_mut",
      LLBCSharp.wrapFnToSemPanic (LLBCSharp.toSymbolicFunDecl mightPanicMutDecl) might_panic_mut_s)]
    cs5aStaticLeafFnEnv

#compile_llbc (eff := SpecE) (fuel := 35)
  (externMayUnwind := fun _ => Bool.false)
  (fnEnv := cs5aStaticCbBaseFnEnv)
  cs5aStaticSymProg
  (LLBCSharp.toSymbolicFunDecl cs5aStaticCbDecl)

noncomputable def cs5aStaticExternFuns : List (ExternFunNested SpecE) :=
  catchUnwindExtern cs5aStaticCbDecl.sig
    (LLBCSharp.wrapFnToSemPanic (LLBCSharp.toSymbolicFunDecl cs5aStaticCbDecl) cs5a_static_cb)
    "catch_unwind_cs5a_static" :: cs5aStaticLeafExterns

theorem cs5aStaticExternFuns_wf : ∀ ef ∈ cs5aStaticExternFuns, ef.WellFormed := by
  intro ef hef
  simp only [cs5aStaticExternFuns, cs5aStaticLeafExterns, List.mem_cons] at hef
  rcases hef with rfl | rfl | rfl | hmg
  · exact catchUnwindExtern_wf _ "catch_unwind_cs5a_static"
  · exact boxLeakStaticExternOf_toNested_wellFormed (.adt (mutexSpec .int)) rfl "box_leak_mutex"
  · exact boxLeakStaticExternOf_toNested_wellFormed .int rfl "box_leak_int"
  · exact mgExternFuns_wf ef hmg

noncomputable def cs5aStaticMainBaseFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [("catch_unwind_cs5a_static",
      (catchUnwindExtern cs5aStaticCbDecl.sig
        (LLBCSharp.wrapFnToSemPanic (LLBCSharp.toSymbolicFunDecl cs5aStaticCbDecl) cs5a_static_cb)
        "catch_unwind_cs5a_static").fSem)]
    cs5aStaticCbBaseFnEnv

#compile_llbc (eff := SpecE) (fuel := 35)
  (externMayUnwind := fun _ => Bool.false)
  (fnEnv := cs5aStaticMainBaseFnEnv)
  cs5aStaticSymProg
  (LLBCSharp.toSymbolicFunDecl cs5aStaticMainDecl)

noncomputable def cs5aStaticLinkedProg : LinkedProgNested SpecE :=
  { externFuns := cs5aStaticExternFuns
    safeFuns := [mightPanicMutDecl, cs5aStaticCbDecl, cs5aStaticMainDecl].map
      LLBCSharp.SafeFunDecl.ofDecl
    safeFnEnv := LLBCSharp.buildFnEnv
      [ ("might_panic_mut",
          LLBCSharp.wrapFnToSemPanic (LLBCSharp.toSymbolicFunDecl mightPanicMutDecl) might_panic_mut_s),
        ("cs5a_static_cb",
          LLBCSharp.wrapFnToSemPanic (LLBCSharp.toSymbolicFunDecl cs5aStaticCbDecl) cs5a_static_cb),
        ("cs5a_static_main",
          LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl cs5aStaticMainDecl) cs5a_static_main) ]
      fun _ => none
    adtEnv := fun {_ _ _} => dynMutexGuardAdtEnv
    adtEnv_wf := fun {_ _ _} => dynMutexGuardAdtEnv_wf }

private theorem cs5aStaticLinkedProg_bc :
    ∀ fd ∈ cs5aStaticLinkedProg.safeFuns, ∃ f_sem, cs5aStaticLinkedProg.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested cs5aStaticLinkedProg.toSymbolicProg cs5aStaticLinkedProg.fnEnv
        fd.toSymbolicFunDecl f_sem := by
  intro fd hfd
  simp only [cs5aStaticLinkedProg, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    _root_.or_false] at hfd
  rcases hfd with rfl | rfl | rfl
  · refine ⟨_, rfl, .inl ((might_panic_mut_s_borrow_checks.congr_fnEnv_called ?_).to_borrowChecksSem)⟩
    intro fn hmem
    have hc : (LLBCSharp.toSymbolicFunDecl mightPanicMutDecl).body.calledFuns = [] := by decide
    rw [hc] at hmem; cases hmem
  · refine ⟨_, rfl, .inl ((cs5a_static_cb_borrow_checks.congr_fnEnv_called ?_).to_borrowChecksSem)⟩
    intro fn hmem
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl cs5aStaticCbDecl).body.calledFuns,
        f = "mutex_lock" ∨ f = "guard_deref_mut" ∨ f = "might_panic_mut" ∨ f = "guard_drop" := by decide
    rcases hc fn hmem with rfl | rfl | rfl | rfl <;> rfl
  · exact ⟨_, rfl, .inl (by prove_borrow_checks cs5a_static_main_borrow_checks)⟩

private theorem wp_cs5a_static_main {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF] (γt : LLBC.ThreadId) :
    ⊢@{IProp GF} wp (mutexGuardAllMagicSpecs (hlc := hlc) (GF := GF) γt) ⊤
      (cs5a_static_main ()) (fun r => iprop(⌜r = 100⌝)) := by
  let hm := mutexGuardMagicSpecsIn_self (hlc := hlc) (GF := GF) γt
  ihave #Hdt10 : ⌜LLBCSharp.DataValHasTy (LLBCSharp.toDataVal (toSymbolicTy .int) (10 : Int))
      (LLBCSharp.eraseTyData (toSymbolicTy .int))⌝ $$ []
  · ipureintro; exact dataValHasTy_toDataVal_int 10
  ihave #Hdt42_dv : ⌜LLBCSharp.DataValHasTy (LLBCSharp.toDataVal (toSymbolicTy .int) (42 : Int))
      (LLBCSharp.eraseTyData (toSymbolicTy .int))⌝ $$ []
  · ipureintro; exact dataValHasTy_toDataVal_int 42
  unfold LeanDev.ITree.Iris.wp
  dsimp only [cs5a_static_main, cs5a_static_cb, might_panic_mut_s]
  itree_steps
  wp_bind
  wp_apply (wp_mutex3_new_trigger hm .int (10 : Int)) $$ Hdt10
  iintro %mid ⟨Hmod, Hlf⟩
  itree_steps
  -- Inside `catch_unwind_cs5a_static`: lock `&'static Mutex<Int>`, mutate `*p = 42` & `*log = 58`,
  -- panic, and run `guard_drop` on `onUnwind`!
  wp_bind
  wp_apply (wp_mutex3_lock_enter_trigger hm .int mid (LLBCSharp.toDataVal (toSymbolicTy .int) (10 : Int))) $$ Hdt10 Hmod Hlf
  iintro %z0 ⟨%hz0, Hlf1⟩
  have hhv0 : LLBCSharp.toDataVal (toSymbolicTy .int) (dataToEraseTy (toSymbolicTy .int) z0) =
      LLBCSharp.toDataVal (toSymbolicTy .int) (10 : Int) := by
    rw [toDataVal_dataToEraseTy]; exact hz0
  itree_steps
  rw [hhv0]
  wp_bind
  wp_apply (wp_mutexguard_new_trigger hm .int mid (LLBCSharp.toDataVal (toSymbolicTy .int) (10 : Int)))
  iintro %p1 ⟨%hp1, Hmg1, Htok1⟩
  rcases p1 with ⟨mid1, mgid1⟩
  dsimp only at hp1; subst hp1
  itree_steps
  wp_bind
  wp_apply (wp_guard_mut_enter_trigger hm .int mid1 mgid1 (LLBCSharp.toDataVal (toSymbolicTy .int) (10 : Int))) $$ Hmg1
  iintro %_ %_
  itree_steps
  wp_bind
  wp_apply (wp_guard_mut_exit_trigger hm mid1 mgid1
    (LLBC.toDataValD (LLBCSharp.eraseTyData (toSymbolicTy .int)) (42 : Int)))
  iintro %_ Hmg1'
  irevert Hmg1'
  rw [show LLBC.toDataValD (LLBCSharp.eraseTyData (toSymbolicTy .int)) (42 : Int) =
      LLBCSharp.toDataVal (toSymbolicTy .int) (42 : Int) by rfl]
  iintro Hmg1'
  itree_steps
  wp_bind
  wp_apply (wp_guard_drop_call_trigger hm .int mid1 mgid1 (LLBCSharp.toDataVal (toSymbolicTy .int) (42 : Int))) $$ Hmg1' Htok1
  iintro %zd1 %hzd1
  have hhv1 : LLBCSharp.toDataVal (toSymbolicTy .int) (dataToEraseTy (toSymbolicTy .int) zd1) =
      LLBCSharp.toDataVal (toSymbolicTy .int) (42 : Int) := by
    rw [toDataVal_dataToEraseTy]; exact hzd1
  itree_steps
  rw [hhv1]
  wp_bind
  wp_apply (wp_mutex3_lock_exit_trigger hm .int mid1 (LLBCSharp.toDataVal (toSymbolicTy .int) (42 : Int))) $$ Hdt42_dv Hlf1
  iintro %_ ⟨Hmod42, Hlf42⟩
  -- After `catch_unwind_cs5a_static` returns `Err(())` + backward closure updating `*cnt = 58`,
  -- `cs5a_static_main` re-locks `&'static Mutex<Int>` and verifies `42` and `58`:
  itree_steps
  wp_bind
  wp_apply (wp_mutex3_lock_enter_trigger hm .int mid1 (LLBCSharp.toDataVal (toSymbolicTy .int) (42 : Int))) $$ Hdt42_dv Hmod42 Hlf42
  iintro %z2 ⟨%hz2, Hlf2⟩
  have hhv2 : LLBCSharp.toDataVal (toSymbolicTy .int) (dataToEraseTy (toSymbolicTy .int) z2) =
      LLBCSharp.toDataVal (toSymbolicTy .int) (42 : Int) := by
    rw [toDataVal_dataToEraseTy]; exact hz2
  itree_steps
  rw [hhv2]
  wp_bind
  wp_apply (wp_mutexguard_new_trigger hm .int mid1 (LLBCSharp.toDataVal (toSymbolicTy .int) (42 : Int)))
  iintro %p2 ⟨%hp2, Hmg2, Htok2⟩
  rcases p2 with ⟨mid2, mgid2⟩
  dsimp only at hp2; subst hp2
  itree_steps
  wp_bind
  wp_apply (wp_guard_deref_call_trigger hm .int mid2 mgid2 (LLBCSharp.toDataVal (toSymbolicTy .int) (42 : Int))) $$ Hmg2
  iintro %z2d ⟨%hz2d, Hmg2'⟩
  have hz2d_val : dataToEraseTy (toSymbolicTy .int) z2d = (42 : Int) := int_eq_of_toDataValD_eq hz2d
  itree_steps
  wp_bind
  wp_apply (wp_guard_drop_call_trigger hm .int mid2 mgid2 (LLBCSharp.toDataVal (toSymbolicTy .int) (42 : Int))) $$ Hmg2' Htok2
  iintro %zd2 %hzd2
  have hhv2_drop : LLBCSharp.toDataVal (toSymbolicTy .int) (dataToEraseTy (toSymbolicTy .int) zd2) =
      LLBCSharp.toDataVal (toSymbolicTy .int) (42 : Int) := by
    rw [toDataVal_dataToEraseTy]; exact hzd2
  itree_steps
  rw [hhv2_drop]
  wp_bind
  wp_apply (wp_mutex3_lock_exit_trigger hm .int mid2 (LLBCSharp.toDataVal (toSymbolicTy .int) (42 : Int))) $$ Hdt42_dv Hlf2
  iintro %_ _
  rw [hz2d_val]
  simp only [↓reduceIte]
  itree_steps
  ipureintro; trivial

/-- **Flagship `cs5a` (ii) (§6.1.5a)**: Closed Iris `.NotStuck` `PL` adequacy for `'static`
    `&'static Mutex<Int>` (coerced `'static ↦ '0`) + `'static` `&'static mut Int` (reborrowed as
    `&'0 mut Int` in `(&'static Mutex<Int>, &'0 mut Int)`) mutated across `catch_unwind` with RAII
    `guard_drop` on the call unwind edge, returning `.val [.lit (.int 100)]`. -/
theorem cs5a_static_mutex_unwind_drop_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "cs5a_static_main" [])
      (initPLProgRtState cs5aStaticLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 100)]) := by
  let hMG : Nonempty (MutexGuardGpreS MutexGuardS) := ⟨instMutexGuardGpreS_MutexGuardS⟩
  let instMG : MutexGuardGpreS MutexGuardS := chosenMutexGuardGpreS MutexGuardS hMG
  refine LLBC.pl_adequate_lit_of_linkedProgNested_wp
    (GF := MutexGuardS) (lp := cs5aStaticLinkedProg)
    (by decide) cs5aStaticExternFuns_wf (by decide) cs5aStaticLinkedProg_bc
    (sig := cs5aStaticMainDecl.sig) (.int 100) rfl rfl rfl
    (f_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl cs5aStaticMainDecl) cs5a_static_main)
    rfl (fun [_] γt => ?_)
  letI : MutexGuardGpreS MutexGuardS := instMG
  letI : LLBC.Iris.LLBCGS .hasLC MutexGuardS := lpNestedGS cs5aStaticLinkedProg
  let MSpecs : LLBC.ThreadId → MagicSpecs MutexGuardS SpecE :=
    fun γt' => mutexGuardAllMagicSpecs (hlc := .hasLC) (GF := MutexGuardS) γt'
  have hadt : HasMutexGuardAdtEnv (hlc := .hasLC) (GF := MutexGuardS) cs5aStaticLinkedProg.adtEnv := by
    change HasMutexGuardAdtEnv (hlc := .hasLC) (GF := MutexGuardS)
      (dynMutexGuardAdtEnv (hlc := .hasLC) (GF := MutexGuardS))
    rw [dynMutexGuardAdtEnv_eq hMG]
    exact mutexGuardAdtEnv_hasMutexGuardAdtEnv
  have hm : HasMutexGuardMagicSpecs (hlc := .hasLC) (GF := MutexGuardS) MSpecs :=
    hasMutexGuardMagicSpecs_self
  have hnd : (cs5aStaticLinkedProg.allSigs.map (·.name)).Nodup := by decide
  imodintro
  iexists MSpecs
  isplitl []
  · ipureintro
    intro ef hef
    simp only [cs5aStaticLinkedProg, cs5aStaticExternFuns, cs5aStaticLeafExterns, mgExternFuns,
      List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
    rcases hef with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact catchUnwindExtern_sound_of_mem .NotStuck MSpecs cs5aStaticLinkedProg
        (LLBCSharp.wrapFnToSemPanic (LLBCSharp.toSymbolicFunDecl cs5aStaticCbDecl) cs5a_static_cb)
        "catch_unwind_cs5a_static" (by decide)
        (by simp [cs5aStaticLinkedProg, cs5aStaticExternFuns]) rfl rfl rfl
    · exact boxLeakStaticExternOf_externFnBodySoundNested_of_mem MSpecs (.adt (mutexSpec .int)) rfl
        hnd (by simp [cs5aStaticLinkedProg, cs5aStaticExternFuns, cs5aStaticLeafExterns])
    · exact boxLeakStaticExternOf_externFnBodySoundNested_of_mem MSpecs .int rfl
        hnd (by simp [cs5aStaticLinkedProg, cs5aStaticExternFuns, cs5aStaticLeafExterns])
    · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
        (by simp [cs5aStaticLinkedProg, cs5aStaticExternFuns, cs5aStaticLeafExterns, mgExternFuns]) ?_
      exact mutex3New_externFnBodySound hadt .int rfl rfl rfl hm
    · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
        (by simp [cs5aStaticLinkedProg, cs5aStaticExternFuns, cs5aStaticLeafExterns, mgExternFuns]) ?_
      exact mutex3IntoInner_externFnBodySound hadt .int rfl rfl hm
    · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
        (by simp [cs5aStaticLinkedProg, cs5aStaticExternFuns, cs5aStaticLeafExterns, mgExternFuns]) ?_
      exact mutex3Lock_externFnBodySound hadt .int rfl rfl hm
    · exact guardDerefMut_externFnBodySoundNested hadt .int rfl rfl rfl (fun _ => rfl) rfl hm
    · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
        (by simp [cs5aStaticLinkedProg, cs5aStaticExternFuns, cs5aStaticLeafExterns, mgExternFuns]) ?_
      exact guardDeref_externFnBodySound hadt .int rfl rfl rfl hm
    · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
        (by simp [cs5aStaticLinkedProg, cs5aStaticExternFuns, cs5aStaticLeafExterns, mgExternFuns]) ?_
      exact guardDrop_externFnBodySound hadt .int rfl rfl rfl hm
  · have hsem_eq :
        LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl cs5aStaticMainDecl) cs5a_static_main [] =
          ITree.bind (cs5a_static_main ()).catchUnwind (fun
            | .inl r => .ret (.inl (.lit (.int r), []))
            | .inr () => .ret (.inr [])) :=
      wrapFnToSem_nil_int_eq rfl rfl HEq.rfl
    rw [hsem_eq]
    iapply (wp_bind_catchUnwind_lit_of_wp .int 100 (MSpecs γt) ⊤ (cs5a_static_main ()) (by intro _; rfl))
    iapply (wp_cs5a_static_main (hlc := .hasLC) (GF := MutexGuardS) γt)

end CS5aMutex

/-! ## Section 2: `cs5b` — Real `RefMut::drop` on Call Unwind Edge vs. `ManuallyDrop` Leak (§6.1.5b) -/

section CS5bRefCell

open LeanDev.LLBC.UnsafeCellLib
open LeanDev.LLBC.RefMutLib

def cs5bLeafExterns : List (ExternFunNested SpecE) :=
  [ (refcell3NewExternOf .int).toNested,
    (refcell3IntoInnerExternOf .int).toNested,
    (refcell3BorrowMutExternOf .int rfl).toNested,
    refmutDerefMutExternOf .int rfl,
    (refmutDropExternOf .int rfl).toNested ]

theorem cs5bLeafExterns_wf : ∀ ef ∈ cs5bLeafExterns, ef.WellFormed := by
  intro ef hef
  simp only [cs5bLeafExterns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
  rcases hef with rfl | rfl | rfl | rfl | rfl
  · exact ExternFun.toNested_wellFormed (refcell3New_wellFormed .int) (by decide)
  · exact ExternFun.toNested_wellFormed (refcell3IntoInner_wellFormed .int) (by decide)
  · exact ExternFun.toNested_wellFormed (refcell3BorrowMut_wellFormed .int rfl) (by decide)
  · exact refmutDerefMut_wellFormed .int rfl
  · exact ExternFun.toNested_wellFormed (refmutDrop_wellFormed .int rfl) (by decide)

noncomputable def cs5bLeafFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv (cs5bLeafExterns.map fun ef => (ef.sig.name, ef.fSem)) fun _ => none

private theorem wp_refcell3_mut_enter_step {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : RefMutMagicSpecsIn γt MSpec)
    (τ : LLBC.Ty) (rcid : Nat) (hv : LLBCSharp.DataVal)
    (hty : LLBCSharp.DataValHasTy hv (LLBCSharp.eraseTyData (toSymbolicTy τ)))
    (E : CoPset) (Φ_panic : IProp GF)
    (Ψ : Option (LLBCSharp.eraseDataTy (LLBCSharp.eraseTyData (toSymbolicTy τ))) → IProp GF) :
    ⊢@{IProp GF}
      (refCell3Model rcid (1 : _root_.Iris.Qp).half (hv, 0) -∗
      (∀ z : Option (LLBCSharp.eraseDataTy (LLBCSharp.eraseTyData (toSymbolicTy τ))),
        ⌜∃ r, z = some r ∧ LLBC.toDataValD (LLBCSharp.eraseTyData (toSymbolicTy τ)) r = hv⌝ -∗
        |={E}=> Ψ z) -∗
      wpWith MSpec E Φ_panic
        (SpecE.call "refcell3" "mut_enter" [.adt "RefCell" (.nat rcid)]
          (.optData (LLBCSharp.eraseTyData (toSymbolicTy τ))) (some (1, .bot τ))) Ψ) := by
  iintro Hmod Hcont
  rw [MagicSpecs.wpWith_specE_call (extra := some (1, .bot τ))]
  iapply (hm _ _ _ (.inl rfl))
  simp [refMutAllMagicSpecs, MagicSpecs.ofDomains_run, MagicSpecs.ofHoare, refCell3MagicSpec]
  imodintro
  iexists hv
  isplitl [Hmod]
  · isplitl []; · ipureintro; exact hty
    · iexact Hmod
  · iintro %opt_z Hopt
    cases opt_z with
    | none => iexfalso; iexact Hopt
    | some z =>
      irevert Hopt
      iintro %hz_eq
      iapply Hcont
      ipureintro
      exact ⟨z, rfl, hz_eq⟩

private theorem wp_refmut_new_step {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : RefMutMagicSpecsIn γt MSpec)
    (τ : LLBC.Ty) (rcid : Nat) (hv : LLBCSharp.DataVal)
    (E : CoPset) (Φ_panic : IProp GF) (Ψ : (Nat × Nat) → IProp GF) :
    ⊢@{IProp GF}
      ((∀ p : Nat × Nat,
        ⌜p.1 = rcid⌝ -∗
        refMutModel p.2 (1 : _root_.Iris.Qp).half hv -∗
        refMutGuardCinvTok τ γt rcid p.2 -∗ |={E}=> Ψ p) -∗
      wpWith MSpec E Φ_panic
        (SpecE.call "refmut" "new" [.adt "RefCell" (.nat rcid), hv]
          (.data (.adt "RefMut" (.prod .nat .nat))) (some (1, .bot τ))) Ψ) := by
  iintro Hcont
  rw [MagicSpecs.wpWith_specE_call (extra := some (1, .bot τ))]
  iapply (hm _ _ _ (.inr rfl))
  simp [refMutAllMagicSpecs, MagicSpecs.ofDomains_run, MagicSpecs.ofHoare, refMutMagicSpec]
  imodintro
  iexists ()
  isplitl []; · ipureintro; trivial
  · iintro %p ⟨%hp1, Hrm_mod, Htok⟩
    ispecialize Hcont $$ %p
    iapply Hcont $$ [] Hrm_mod Htok
    ipureintro; exact hp1

private theorem wp_refmut_mut_enter_step {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : RefMutMagicSpecsIn γt MSpec)
    (τ : LLBC.Ty) (rcid rmid : Nat) (hv : LLBCSharp.DataVal)
    (E : CoPset) (Φ_panic : IProp GF)
    (Ψ : LLBCSharp.eraseDataTy (LLBCSharp.eraseTyData (toSymbolicTy τ)) → IProp GF) :
    ⊢@{IProp GF}
      (refMutModel rmid (1 : _root_.Iris.Qp).half hv -∗
      (∀ z : LLBCSharp.eraseDataTy (LLBCSharp.eraseTyData (toSymbolicTy τ)),
        ⌜LLBC.toDataValD (LLBCSharp.eraseTyData (toSymbolicTy τ)) z = hv⌝ -∗ |={E}=> Ψ z) -∗
      wpWith MSpec E Φ_panic
        (SpecE.call "refmut" "mut_enter"
          [.adt "RefMut" (.prod (.nat rcid) (.nat rmid))]
          (.data (LLBCSharp.eraseTyData (toSymbolicTy τ))) (some (1, .bot τ))) Ψ) := by
  iintro Hmod Hcont
  rw [MagicSpecs.wpWith_specE_call (extra := some (1, .bot τ))]
  iapply (hm _ _ _ (.inr rfl))
  simp [refMutAllMagicSpecs, MagicSpecs.ofDomains_run, MagicSpecs.ofHoare, refMutMagicSpec]
  imodintro
  iexists hv
  isplitl [Hmod]; · iexact Hmod
  iexact Hcont

private theorem wp_refmut_mut_exit_step {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : RefMutMagicSpecsIn γt MSpec)
    (rcid rmid : Nat) (hv_new : LLBCSharp.DataVal)
    (E : CoPset) (Φ_panic : IProp GF) (Ψ : Unit → IProp GF) :
    ⊢@{IProp GF}
      ((refMutModel rmid (1 : _root_.Iris.Qp).half hv_new -∗ |={E}=> Ψ ()) -∗
      wpWith MSpec E Φ_panic
        (SpecE.call "refmut" "mut_exit"
          [.adt "RefMut" (.prod (.nat rcid) (.nat rmid)), hv_new] (.data .unit) none) Ψ) := by
  iintro Hcont
  rw [MagicSpecs.wpWith_specE_call (extra := none)]
  iapply (hm _ _ _ (.inr rfl))
  simp [refMutAllMagicSpecs, MagicSpecs.ofDomains_run, MagicSpecs.ofHoare, refMutMagicSpec]
  imodintro
  iexists ()
  isplitl []; · ipureintro; trivial
  · iintro %_ Hmod_new
    iapply Hcont $$ Hmod_new

private theorem wp_refmut_drop_step {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : RefMutMagicSpecsIn γt MSpec)
    (τ : LLBC.Ty) (rcid rmid : Nat) (hv : LLBCSharp.DataVal)
    (E : CoPset) (Φ_panic : IProp GF)
    (Ψ : LLBCSharp.eraseDataTy (LLBCSharp.eraseTyData (toSymbolicTy τ)) → IProp GF) :
    ⊢@{IProp GF}
      (refMutModel rmid (1 : _root_.Iris.Qp).half hv -∗
      refMutGuardCinvTok τ γt rcid rmid -∗
      (∀ z : LLBCSharp.eraseDataTy (LLBCSharp.eraseTyData (toSymbolicTy τ)),
        ⌜LLBC.toDataValD (LLBCSharp.eraseTyData (toSymbolicTy τ)) z = hv⌝ -∗ |={E}=> Ψ z) -∗
      wpWith MSpec E Φ_panic
        (SpecE.call "refmut" "drop" [.adt "RefMut" (.prod (.nat rcid) (.nat rmid))]
          (.data (LLBCSharp.eraseTyData (toSymbolicTy τ))) (some (1, .bot τ))) Ψ) := by
  iintro Hmod Htok Hcont
  rw [MagicSpecs.wpWith_specE_call (extra := some (1, .bot τ))]
  iapply (hm _ _ _ (.inr rfl))
  simp [refMutAllMagicSpecs, MagicSpecs.ofDomains_run, MagicSpecs.ofHoare, refMutMagicSpec]
  imodintro
  iexists hv
  isplitl [Hmod Htok]; · iframe Hmod Htok
  iexact Hcont

private theorem wp_refcell3_mut_exit_step {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : RefMutMagicSpecsIn γt MSpec)
    (τ : LLBC.Ty) (rcid : Nat) (hv_new : LLBCSharp.DataVal)
    (hty : LLBCSharp.DataValHasTy hv_new (LLBCSharp.eraseTyData (toSymbolicTy τ)))
    (E : CoPset) (Φ_panic : IProp GF) (Ψ : Unit → IProp GF) :
    ⊢@{IProp GF}
      ((refCell3Model rcid (1 : _root_.Iris.Qp).half (hv_new, 0) -∗ |={E}=> Ψ ()) -∗
      wpWith MSpec E Φ_panic
        (SpecE.call "refcell3" "mut_exit" [.adt "RefCell" (.nat rcid), hv_new]
          (.data .unit) (some (1, .bot τ))) Ψ) := by
  iintro Hcont
  rw [MagicSpecs.wpWith_specE_call (extra := some (1, .bot τ))]
  iapply (hm _ _ _ (.inl rfl))
  simp [refMutAllMagicSpecs, MagicSpecs.ofDomains_run, MagicSpecs.ofHoare, refCell3MagicSpec]
  imodintro
  iexists ()
  isplitl []; · ipureintro; exact hty
  · iintro %_ Hrc_mod
    iapply Hcont $$ Hrc_mod

private theorem wp_refcell3_into_inner_idle_step {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : RefMutMagicSpecsIn γt MSpec)
    (τ : LLBC.Ty) (rcid : Nat) (hv : LLBCSharp.DataVal)
    (hty : LLBCSharp.DataValHasTy hv (LLBCSharp.eraseTyData (toSymbolicTy τ)))
    (E : CoPset) (Φ_panic : IProp GF)
    (Ψ : LLBCSharp.eraseDataTy (LLBCSharp.eraseTyData (toSymbolicTy τ)) → IProp GF) :
    ⊢@{IProp GF}
      (refCell3Model rcid (1 : _root_.Iris.Qp).half (hv, 0) -∗
      (∀ y : LLBCSharp.eraseDataTy (LLBCSharp.eraseTyData (toSymbolicTy τ)),
        ⌜LLBC.toDataValD (LLBCSharp.eraseTyData (toSymbolicTy τ)) y = hv⌝ -∗ |={E}=> Ψ y) -∗
      wpWith MSpec E Φ_panic
        (SpecE.call "refcell3" "into_inner" [.adt "RefCell" (.nat rcid)]
          (.data (LLBCSharp.eraseTyData (toSymbolicTy τ))) (some (1, .bot τ))) Ψ) := by
  iintro Hmod Hcont
  rw [MagicSpecs.wpWith_specE_call (extra := some (1, .bot τ))]
  iapply (hm _ _ _ (.inl rfl))
  simp [refMutAllMagicSpecs, MagicSpecs.ofDomains_run, MagicSpecs.ofHoare, refCell3MagicSpec]
  imodintro
  iexists (.inl hv)
  isplitl [Hmod]
  · dsimp only
    isplitl []; · ipureintro; exact hty
    · iexact Hmod
  · iexact Hcont

private theorem wp_refcell3_into_inner_leaked_step {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : RefMutMagicSpecsIn γt MSpec)
    (τ : LLBC.Ty) (rcid rmid : Nat) (hv : LLBCSharp.DataVal)
    (hty : LLBCSharp.DataValHasTy hv (LLBCSharp.eraseTyData (toSymbolicTy τ)))
    (E : CoPset) (Φ_panic : IProp GF)
    (Ψ : LLBCSharp.eraseDataTy (LLBCSharp.eraseTyData (toSymbolicTy τ)) → IProp GF) :
    ⊢@{IProp GF}
      (refMutModel rmid (1 : _root_.Iris.Qp).half hv -∗
      refMutGuardCinvTok τ γt rcid rmid -∗
      (∀ y : LLBCSharp.eraseDataTy (LLBCSharp.eraseTyData (toSymbolicTy τ)),
        ⌜LLBC.toDataValD (LLBCSharp.eraseTyData (toSymbolicTy τ)) y = hv⌝ -∗ |={E}=> Ψ y) -∗
      wpWith MSpec E Φ_panic
        (SpecE.call "refcell3" "into_inner" [.adt "RefCell" (.nat rcid)]
          (.data (LLBCSharp.eraseTyData (toSymbolicTy τ))) (some (1, .bot τ))) Ψ) := by
  iintro Hmod Htok Hcont
  rw [MagicSpecs.wpWith_specE_call (extra := some (1, .bot τ))]
  iapply (hm _ _ _ (.inl rfl))
  simp [refMutAllMagicSpecs, MagicSpecs.ofDomains_run, MagicSpecs.ofHoare, refCell3MagicSpec]
  imodintro
  iexists (.inr (rmid, hv))
  isplitl [Hmod Htok]
  · dsimp only
    isplitl []; · ipureintro; exact hty
    · iframe Hmod Htok
  · iexact Hcont

/-! ### Subcase 5b(i): Unwind-Edge `refmut_drop` Restoring `RefCell` Flag `-1 → 0` -/

private def C5BD_CB_RC   : TypedVar := Var.of "rc" (.ref 0 (.adt (refCellSpec .int)))
private def C5BD_CB_RM   : TypedVar := Var.of "rm" (.adt (refMutSpec 0 .int))
private def C5BD_CB_RMM  : TypedVar := Var.of "rm_mut" (.refMut 1 (.adt (refMutSpec 0 .int)))
private def C5BD_CB_P    : TypedVar := Var.of "p" (.refMut 1 .int)
private def C5BD_CB_TMP  : TypedVar := Var.of "tmp" .unit
private def C5BD_CB_UOK  : TypedVar := Var.of "u_ok" .unit
private def C5BD_CB_UUNW : TypedVar := Var.of "u_unw" .unit
private def C5BD_CB_RET  : TypedVar := Var.of "ret" .unit

/-- Callback `cs5b_drop_cb<'0>(rc: &'0 RefCell<Int>) -> ()`:
    borrows `rc` mutably (`rm`), writes `*p = 42`, and calls `might_panic_mut(move p)` with
    `onUnwind := { refmut_drop(move rm) [onUnwind := abort]; panic }` (restoring `flag = 0`). -/
def cs5bDropCbDecl : LLBC.FunDecl :=
  { name := "cs5b_drop_cb"
    regions := [0]
    params := [C5BD_CB_RC.decl]
    locals := [C5BD_CB_RM.decl, C5BD_CB_RMM.decl, C5BD_CB_P.decl, C5BD_CB_TMP.decl,
      C5BD_CB_UOK.decl, C5BD_CB_UUNW.decl]
    retVar := C5BD_CB_RET
    retTy := .unit
    body := seq [
      call C5BD_CB_RM "refcell_borrow_mut" [C5BD_CB_RC.moved],
      C5BD_CB_RMM.assign_to (C5BD_CB_RM.borrowed Mut),
      call C5BD_CB_P "refmut_deref_mut" [C5BD_CB_RMM.moved],
      (C5BD_CB_P.toPlace.deref).assign_to (i 42),
      callUnwind C5BD_CB_TMP "might_panic_mut" [C5BD_CB_P.moved]
        (seq [
          callUnwind C5BD_CB_UUNW "refmut_drop" [C5BD_CB_RM.moved] abort,
          panic
        ]),
      call C5BD_CB_UOK "refmut_drop" [C5BD_CB_RM.moved],
      C5BD_CB_RET.assign_to u,
      ret
    ] }

private def C5BD_RC   : TypedVar := Var.of "rc" (.adt (refCellSpec .int))
private def C5BD_R1   : TypedVar := Var.of "r1" (.ref 0 (.adt (refCellSpec .int)))
private def C5BD_RES  : TypedVar := Var.of "res" (.sum .unit .unit)
private def C5BD_R2   : TypedVar := Var.of "r2" (.ref 0 (.adt (refCellSpec .int)))
private def C5BD_RM2  : TypedVar := Var.of "rm2" (.adt (refMutSpec 0 .int))
private def C5BD_RMM2 : TypedVar := Var.of "rm2_mut" (.refMut 1 (.adt (refMutSpec 0 .int)))
private def C5BD_P2   : TypedVar := Var.of "p2" (.refMut 1 .int)
private def C5BD_U2   : TypedVar := Var.of "u2" .unit
private def C5BD_FIN  : TypedVar := Var.of "fin" .int
private def C5BD_C    : TypedVar := Var.of "c" .bool
private def C5BD_RET  : TypedVar := Var.of "ret" .int

/-- `cs5b_drop_main() -> Int`: wraps `cs5b_drop_cb(&rc)` in `catch_unwind_cs5b_drop`, catches
    `Err(())`, mutably borrows `rc` AGAIN (`refcell_borrow_mut` succeeds because `flag = 0`!),
    adds `+ 8` (`42 + 8 = 50`), drops `rm2`, calls `refcell_into_inner`, and returns `50`. -/
def cs5bDropMainDecl : LLBC.FunDecl :=
  { name := "cs5b_drop_main"
    regions := []
    params := []
    locals := [C5BD_RC.decl, C5BD_R1.decl, C5BD_RES.decl, C5BD_R2.decl, C5BD_RM2.decl,
      C5BD_RMM2.decl, C5BD_P2.decl, C5BD_U2.decl, C5BD_FIN.decl, C5BD_C.decl]
    retVar := C5BD_RET
    retTy := .int
    body := seq [
      call C5BD_RC "refcell_new" [i 10],
      C5BD_R1.assign_to (C5BD_RC.borrowed Shr),
      call C5BD_RES "catch_unwind_cs5b_drop" [C5BD_R1.moved],
      C5BD_R2.assign_to (C5BD_RC.borrowed Shr),
      call C5BD_RM2 "refcell_borrow_mut" [C5BD_R2.moved],
      C5BD_RMM2.assign_to (C5BD_RM2.borrowed Mut),
      call C5BD_P2 "refmut_deref_mut" [C5BD_RMM2.moved],
      (C5BD_P2.toPlace.deref).assign_to (C5BD_P2.toPlace.deref.copied.add (i 8)),
      call C5BD_U2 "refmut_drop" [C5BD_RM2.moved],
      call C5BD_FIN "refcell_into_inner" [C5BD_RC.moved],
      matchon C5BD_RES.toPlace panic skip,
      C5BD_C.assign_to (C5BD_FIN.copied.eq (i 50)),
      assert_ C5BD_C.copied,
      C5BD_RET.assign_to C5BD_FIN.copied,
      ret
    ] }

def cs5bDropSymProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg [mightPanicMutDecl, cs5bDropCbDecl, cs5bDropMainDecl] ++
    (ExternFunNested.stubOfSig (catchUnwindSig cs5bDropCbDecl.sig "catch_unwind_cs5b_drop") ::
      cs5bLeafExterns.map (·.toSymbolicStub))

#compile_llbc (name := might_panic_mut_rc1) (eff := SpecE) (fuel := 35)
  (externMayUnwind := fun fn => fn == "refcell_borrow_mut")
  (fnEnv := cs5bLeafFnEnv)
  cs5bDropSymProg
  (LLBCSharp.toSymbolicFunDecl mightPanicMutDecl)

noncomputable def cs5bDropCbBaseFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [("might_panic_mut",
      LLBCSharp.wrapFnToSemPanic (LLBCSharp.toSymbolicFunDecl mightPanicMutDecl) might_panic_mut_rc1)]
    cs5bLeafFnEnv

#compile_llbc (eff := SpecE) (fuel := 35)
  (externMayUnwind := fun fn => fn == "refcell_borrow_mut")
  (fnEnv := cs5bDropCbBaseFnEnv)
  cs5bDropSymProg
  (LLBCSharp.toSymbolicFunDecl cs5bDropCbDecl)

noncomputable def cs5bDropExternFuns : List (ExternFunNested SpecE) :=
  catchUnwindExtern cs5bDropCbDecl.sig
    (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl cs5bDropCbDecl) cs5b_drop_cb)
    "catch_unwind_cs5b_drop" :: cs5bLeafExterns

theorem cs5bDropExternFuns_wf : ∀ ef ∈ cs5bDropExternFuns, ef.WellFormed := by
  intro ef hef
  simp only [cs5bDropExternFuns, List.mem_cons] at hef
  rcases hef with rfl | hrc
  · exact catchUnwindExtern_wf _ "catch_unwind_cs5b_drop"
  · exact cs5bLeafExterns_wf ef hrc

noncomputable def cs5bDropMainBaseFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [("catch_unwind_cs5b_drop",
      (catchUnwindExtern cs5bDropCbDecl.sig
        (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl cs5bDropCbDecl) cs5b_drop_cb)
        "catch_unwind_cs5b_drop").fSem)]
    cs5bDropCbBaseFnEnv

#compile_llbc (eff := SpecE) (fuel := 35)
  (externMayUnwind := fun fn => fn == "refcell_borrow_mut")
  (fnEnv := cs5bDropMainBaseFnEnv)
  cs5bDropSymProg
  (LLBCSharp.toSymbolicFunDecl cs5bDropMainDecl)

noncomputable def cs5bDropLinkedProg : LinkedProgNested SpecE :=
  { externFuns := cs5bDropExternFuns
    safeFuns := [mightPanicMutDecl, cs5bDropCbDecl, cs5bDropMainDecl].map LLBCSharp.SafeFunDecl.ofDecl
    safeFnEnv := LLBCSharp.buildFnEnv
      [ ("might_panic_mut",
          LLBCSharp.wrapFnToSemPanic (LLBCSharp.toSymbolicFunDecl mightPanicMutDecl) might_panic_mut_rc1),
        ("cs5b_drop_cb",
          LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl cs5bDropCbDecl) cs5b_drop_cb),
        ("cs5b_drop_main",
          LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl cs5bDropMainDecl) cs5b_drop_main) ]
      fun _ => none
    adtEnv := fun {_ _ _} => refMutAdtEnvOrEmpty
    adtEnv_wf := fun {_ _ _} => refMutAdtEnvOrEmpty_wf }

private theorem cs5bDropLinkedProg_bc :
    ∀ fd ∈ cs5bDropLinkedProg.safeFuns, ∃ f_sem, cs5bDropLinkedProg.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested cs5bDropLinkedProg.toSymbolicProg cs5bDropLinkedProg.fnEnv
        fd.toSymbolicFunDecl f_sem := by
  intro fd hfd
  simp only [cs5bDropLinkedProg, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    _root_.or_false] at hfd
  rcases hfd with rfl | rfl | rfl
  · refine ⟨_, rfl, .inl ((might_panic_mut_rc1_borrow_checks.congr_fnEnv_called ?_).to_borrowChecksSem)⟩
    intro fn hmem
    have hc : (LLBCSharp.toSymbolicFunDecl mightPanicMutDecl).body.calledFuns = [] := by decide
    rw [hc] at hmem; cases hmem
  · refine ⟨_, rfl, .inl ((cs5b_drop_cb_borrow_checks.congr_fnEnv_called ?_).to_borrowChecksSem)⟩
    intro fn hmem
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl cs5bDropCbDecl).body.calledFuns,
        f = "refcell_borrow_mut" ∨ f = "refmut_deref_mut" ∨ f = "might_panic_mut" ∨ f = "refmut_drop" := by decide
    rcases hc fn hmem with rfl | rfl | rfl | rfl <;> rfl
  · refine ⟨_, rfl, .inl ((cs5b_drop_main_borrow_checks.congr_fnEnv_called ?_).to_borrowChecksSem)⟩
    intro fn hmem
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl cs5bDropMainDecl).body.calledFuns,
        f = "refcell_new" ∨ f = "catch_unwind_cs5b_drop" ∨ f = "refcell_borrow_mut" ∨
        f = "refmut_deref_mut" ∨ f = "refmut_drop" ∨ f = "refcell_into_inner" := by decide
    rcases hc fn hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem wp_cs5b_drop_main {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF]
    (γt : LLBC.ThreadId) :
    ⊢@{IProp GF} ITree.Iris.wp (refMutAllMagicSpecs (hlc := hlc) (GF := GF) γt) ⊤
      (cs5b_drop_main ()) (fun r => iprop(⌜r = 50⌝)) := by
  let hm := refMutMagicSpecsIn_self (hlc := hlc) (GF := GF) γt
  unfold ITree.Iris.wp
  dsimp only [cs5b_drop_main, cs5b_drop_cb, might_panic_mut_rc1]
  itree_steps
  wp_bind
  wp_apply (wp_refcell3_new_core hm .int (10 : Int))
  iintro %rcid Hmod10
  itree_steps
  iapply (wpWith_cut_unwind iprop(
    refCell3Model rcid (1 : _root_.Iris.Qp).half (toDataVal (toSymbolicTy .int) (42 : Int), 0))) $$ []
  · -- After `catch_unwind_cs5b_drop` returns `Err(())`, `cs5b_drop_main` borrows `rc` mutably again:
    iintro Hmod42
    itree_steps
    wp_bind
    wp_apply (wp_refcell3_mut_enter_step hm .int rcid (toDataVal (toSymbolicTy .int) (42 : Int))
      (toDataVal_hasTy _ _)) $$ Hmod42
    iintro %opt2 ⟨%z2, %hopt2, %hz2⟩
    subst hopt2
    dsimp only [Option.rec]
    dsimp only [toSymbolicTy, toDataVal, LLBCSharp.toDataValD, LLBCSharp.eraseTyData] at hz2
    injection hz2 with hz2'; injection hz2' with hz2''; subst hz2''
    wp_bind
    wp_apply (wp_refmut_new_step hm .int rcid _)
    iintro %p2 %hp2 Hrm2 Htok2
    rcases p2 with ⟨rcid2, rmid2⟩
    dsimp only at hp2; subst hp2
    itree_steps
    wp_bind
    wp_apply (wp_refmut_mut_enter_step hm .int rcid2 rmid2 _) $$ Hrm2
    iintro %v2 %hv2
    dsimp only [toSymbolicTy, toDataVal, LLBCSharp.toDataValD, LLBCSharp.eraseTyData] at hv2
    injection hv2 with hv2'; injection hv2' with hv2''; subst hv2''
    wp_bind
    wp_apply (wp_refmut_mut_exit_step hm rcid2 rmid2 _)
    iintro Hrm2'
    itree_steps
    wp_bind
    wp_apply (wp_refmut_drop_step hm .int rcid2 rmid2 _) $$ Hrm2' Htok2
    iintro %d2 %hd2
    dsimp only [toSymbolicTy, toDataVal, LLBCSharp.toDataValD, LLBCSharp.eraseTyData] at hd2
    injection hd2 with hd2'; injection hd2' with hd2''; subst hd2''
    wp_bind
    wp_apply (wp_refcell3_mut_exit_step hm .int rcid2 (toDataVal (toSymbolicTy .int) (50 : Int))
      (toDataVal_hasTy _ _))
    iintro Hmod50
    itree_steps
    wp_bind
    wp_apply (wp_refcell3_into_inner_idle_step hm .int rcid2
      (toDataVal (toSymbolicTy .int) (50 : Int)) (toDataVal_hasTy _ _)) $$ Hmod50
    iintro %z_fin %hz_fin
    dsimp only [toSymbolicTy, toDataVal, LLBCSharp.toDataValD, LLBCSharp.eraseTyData] at hz_fin
    injection hz_fin with hz_lit; injection hz_lit with hz_val
    subst hz_val
    itree_steps
    ipureintro; rfl
  · -- Inside `cs5b_drop_cb(&rc)`: borrow mutably, write `*p = 42`, panic, and run `refmut_drop` on `onUnwind`!
    wp_bind
    wp_apply (wp_refcell3_mut_enter_step hm .int rcid (toDataVal (toSymbolicTy .int) (10 : Int))
      (toDataVal_hasTy _ _)) $$ Hmod10
    iintro %opt1 ⟨%z1, %hopt1, %hz1⟩
    subst hopt1
    dsimp only [Option.rec]
    dsimp only [toSymbolicTy, toDataVal, LLBCSharp.toDataValD, LLBCSharp.eraseTyData] at hz1
    injection hz1 with hz1'; injection hz1' with hz1''; subst hz1''
    wp_bind
    wp_apply (wp_refmut_new_step hm .int rcid _)
    iintro %p1 %hp1 Hrm1 Htok1
    rcases p1 with ⟨rcid1, rmid1⟩
    dsimp only at hp1; subst hp1
    itree_steps
    wp_bind
    wp_apply (wp_refmut_mut_enter_step hm .int rcid1 rmid1 _) $$ Hrm1
    iintro %v1 %hv1
    dsimp only [toSymbolicTy, toDataVal, LLBCSharp.toDataValD, LLBCSharp.eraseTyData] at hv1
    injection hv1 with hv1'; injection hv1' with hv1''; subst hv1''
    itree_steps
    wp_bind
    wp_apply (wp_refmut_mut_exit_step hm rcid1 rmid1 _)
    iintro Hrm1'
    itree_steps
    wp_bind
    wp_apply (wp_refmut_drop_step hm .int rcid1 rmid1 _) $$ Hrm1' Htok1
    iintro %d1 %hd1
    dsimp only [toSymbolicTy, toDataVal, LLBCSharp.toDataValD, LLBCSharp.eraseTyData] at hd1
    injection hd1 with hd1'; injection hd1' with hd1''; subst hd1''
    wp_bind
    wp_apply (wp_refcell3_mut_exit_step hm .int rcid1 (toDataVal (toSymbolicTy .int) (42 : Int))
      (toDataVal_hasTy _ _))
    iintro Hmod42
    itree_steps
    iexact Hmod42

/-- **Flagship `cs5b` (i) (§6.1.5b)**: Closed Iris `.NotStuck` `PL` adequacy for `RefMut::drop`
    on a `callUnwind` unwind edge restoring `RefCell` flag `-1 → 0`, allowing a second
    `refcell_borrow_mut` after `catch_unwind` (`42 + 8 = 50`) and returning `.val [.lit (.int 50)]`. -/
theorem cs5b_refcell_unwind_drop_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "cs5b_drop_main" [])
      (initPLProgRtState cs5bDropLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 50)]) := by
  let hRM : Nonempty (RefMutGpreS RefMutS) := ⟨instRefMutGpreS_RefMutS⟩
  let instRM : RefMutGpreS RefMutS := Classical.choice hRM
  refine LLBC.pl_adequate_lit_of_linkedProgNested_wp
    (GF := RefMutS) (lp := cs5bDropLinkedProg)
    (by decide) cs5bDropExternFuns_wf (by decide) cs5bDropLinkedProg_bc
    (sig := cs5bDropMainDecl.sig) (.int 50) rfl rfl rfl
    (f_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl cs5bDropMainDecl) cs5b_drop_main)
    rfl (fun [_] γt => ?_)
  letI : RefMutGpreS RefMutS := instRM
  letI : LLBC.Iris.LLBCGS .hasLC RefMutS := lpNestedGS cs5bDropLinkedProg
  let MSpecs : LLBC.ThreadId → MagicSpecs RefMutS SpecE :=
    fun γt' => @refMutAllMagicSpecs .hasLC RefMutS
      (lpNestedGS cs5bDropLinkedProg) (@PL.Iris.PLGS.invGS .hasLC RefMutS _) instRM γt'
  have hadt : HasRefMutAdtEnv (hlc := .hasLC) (GF := RefMutS) cs5bDropLinkedProg.adtEnv :=
    refMutAdtEnvOrEmpty_hasRefMutAdtEnv hRM
  have hm := hasRefMutMagicSpecs_self (hlc := .hasLC) (GF := RefMutS)
  have hnd : (cs5bDropLinkedProg.allSigs.map (·.name)).Nodup := by decide
  imodintro
  iexists MSpecs
  isplitl []
  · ipureintro
    intro ef hef
    simp only [cs5bDropLinkedProg, cs5bDropExternFuns, cs5bLeafExterns, List.mem_cons,
      List.not_mem_nil, _root_.or_false] at hef
    rcases hef with rfl | rfl | rfl | rfl | rfl | rfl
    · exact catchUnwindExtern_sound_of_mem .NotStuck MSpecs cs5bDropLinkedProg
        (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl cs5bDropCbDecl) cs5b_drop_cb)
        "catch_unwind_cs5b_drop" (by decide)
        (by simp [cs5bDropLinkedProg, cs5bDropExternFuns]) rfl rfl rfl
    · refine externFnBodySound_toNested_leaf_of_mem (ef := refcell3NewExternOf .int)
        (by decide) hnd (by simp [cs5bDropLinkedProg, cs5bDropExternFuns, cs5bLeafExterns]) ?_
      exact refcell3New_externFnBodySound hadt .int rfl (by rfl) hm
    · refine externFnBodySound_toNested_leaf_of_mem (ef := refcell3IntoInnerExternOf .int)
        (by decide) hnd (by simp [cs5bDropLinkedProg, cs5bDropExternFuns, cs5bLeafExterns]) ?_
      exact refcell3IntoInner_externFnBodySound hadt .int rfl (by rfl) hm
    · refine externFnBodySound_toNested_leaf_of_mem (ef := refcell3BorrowMutExternOf .int rfl)
        (by decide) hnd (by simp [cs5bDropLinkedProg, cs5bDropExternFuns, cs5bLeafExterns]) ?_
      exact refcell3BorrowMut_externFnBodySound hadt .int rfl (by rfl) hm
    · exact refmutDerefMut_externFnBodySoundNested hadt .int rfl rfl rfl hm
    · refine externFnBodySound_toNested_leaf_of_mem (ef := refmutDropExternOf .int rfl)
        (by decide) hnd (by simp [cs5bDropLinkedProg, cs5bDropExternFuns, cs5bLeafExterns]) ?_
      exact refmutDrop_externFnBodySound hadt .int rfl rfl (by rfl) hm
  · have hsem_eq :
        LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl cs5bDropMainDecl) cs5b_drop_main [] =
          ITree.bind (cs5b_drop_main ()).catchUnwind (fun
            | .inl r => .ret (.inl (.lit (.int r), []))
            | .inr () => .ret (.inr [])) :=
      wrapFnToSem_nil_int_eq rfl rfl HEq.rfl
    rw [hsem_eq]
    iapply (wp_bind_catchUnwind_lit_of_wp .int 50 (MSpecs γt) ⊤ (cs5b_drop_main ()) (by intro _; rfl))
    iapply (@wp_cs5b_drop_main .hasLC RefMutS
      (lpNestedGS cs5bDropLinkedProg) (@PL.Iris.PLGS.invGS .hasLC RefMutS _) instRM γt)

/-! ### Subcase 5b(ii): `ManuallyDrop` Leak (`onUnwind := .panic`) + Caught Double-Borrow Panic -/

private def C5BL_MDU : TypedVar := Var.of "md_u" .unit

/-- Safe `ManuallyDrop::new` / `mem::forget` helper `manually_drop_refmut<'0>(g: RefMut<'0, Int>) -> ()`:
    absorbs `g` without calling `refmut_drop` via `ToAbs.symB`. -/
def manuallyDropRefmutDecl : LLBC.FunDecl :=
  { name := "manually_drop_refmut"
    regions := [0]
    params := [("g", .adt (refMutSpec 0 .int))]
    locals := []
    retVar := C5BD_CB_RET
    retTy := .unit
    body := seq [C5BD_CB_RET.assign_to u, ret] }

/-- First callback `cs5b_leak_cb<'0>(rc: &'0 RefCell<Int>) -> ()`:
    borrows `rc` mutably (`rm`), writes `*p = 42`, leaks `rm` via `manually_drop_refmut(move rm)`
    (`ToAbs.symB`, ending `&mut rm` with `42` while leaving `RefCell` in `LeakedMut` `flag = -1`),
    and calls `might_panic_unit()` with default `onUnwind := .panic`. -/
def cs5bLeakCbDecl : LLBC.FunDecl :=
  { name := "cs5b_leak_cb"
    regions := [0]
    params := [C5BD_CB_RC.decl]
    locals := [C5BD_CB_RM.decl, C5BD_CB_RMM.decl, C5BD_CB_P.decl, C5BL_MDU.decl, C5BD_CB_TMP.decl]
    retVar := C5BD_CB_RET
    retTy := .unit
    body := seq [
      call C5BD_CB_RM "refcell_borrow_mut" [C5BD_CB_RC.moved],
      C5BD_CB_RMM.assign_to (C5BD_CB_RM.borrowed Mut),
      call C5BD_CB_P "refmut_deref_mut" [C5BD_CB_RMM.moved],
      (C5BD_CB_P.toPlace.deref).assign_to (i 42),
      call C5BL_MDU "manually_drop_refmut" [C5BD_CB_RM.moved],
      callUnwind C5BD_CB_TMP "might_panic_unit" [] panic,
      C5BD_CB_RET.assign_to u,
      ret
    ] }

/-- Second callback `cs5b_double_borrow_cb<'0>(rc: &'0 RefCell<Int>) -> ()`:
    attempts `refcell_borrow_mut(rc)`, which panics because `flag = -1 ≠ 0`! -/
def cs5bDoubleBorrowCbDecl : LLBC.FunDecl :=
  { name := "cs5b_double_borrow_cb"
    regions := [0]
    params := [C5BD_CB_RC.decl]
    locals := [C5BD_CB_RM.decl, C5BD_CB_UOK.decl]
    retVar := C5BD_CB_RET
    retTy := .unit
    body := seq [
      call C5BD_CB_RM "refcell_borrow_mut" [C5BD_CB_RC.moved],
      call C5BD_CB_UOK "refmut_drop" [C5BD_CB_RM.moved],
      C5BD_CB_RET.assign_to u,
      ret
    ] }

private def C5BL_RES1 : TypedVar := Var.of "res1" (.sum .unit .unit)
private def C5BL_RES2 : TypedVar := Var.of "res2" (.sum .unit .unit)

/-- `cs5b_leak_main() -> Int`:
    1. First `catch_unwind` catches `cs5b_leak_cb(&rc)` (`Err(())`, leaving `RefCell` in `LeakedMut` `42`);
    2. Second `catch_unwind` catches `cs5b_double_borrow_cb(&rc)` (`Err(())` double-borrow panic!);
    3. `refcell_into_inner(move rc)` recovers `42` from `LeakedMut` and returns `42`. -/
def cs5bLeakMainDecl : LLBC.FunDecl :=
  { name := "cs5b_leak_main"
    regions := []
    params := []
    locals := [C5BD_RC.decl, C5BD_R1.decl, C5BL_RES1.decl, C5BD_R2.decl, C5BL_RES2.decl,
      C5BD_FIN.decl, C5BD_C.decl]
    retVar := C5BD_RET
    retTy := .int
    body := seq [
      call C5BD_RC "refcell_new" [i 10],
      C5BD_R1.assign_to (C5BD_RC.borrowed Shr),
      call C5BL_RES1 "catch_unwind_cs5b_leak" [C5BD_R1.moved],
      C5BD_R2.assign_to (C5BD_RC.borrowed Shr),
      call C5BL_RES2 "catch_unwind_cs5b_double" [C5BD_R2.moved],
      call C5BD_FIN "refcell_into_inner" [C5BD_RC.moved],
      matchon C5BL_RES1.toPlace panic skip,
      matchon C5BL_RES2.toPlace panic skip,
      C5BD_C.assign_to (C5BD_FIN.copied.eq (i 42)),
      assert_ C5BD_C.copied,
      C5BD_RET.assign_to C5BD_FIN.copied,
      ret
    ] }

def cs5bLeakSymProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg [manuallyDropRefmutDecl, mightPanicUnitDecl, cs5bLeakCbDecl,
      cs5bDoubleBorrowCbDecl, cs5bLeakMainDecl] ++
    (ExternFunNested.stubOfSig (catchUnwindSig cs5bLeakCbDecl.sig "catch_unwind_cs5b_leak") ::
     ExternFunNested.stubOfSig (catchUnwindSig cs5bDoubleBorrowCbDecl.sig "catch_unwind_cs5b_double") ::
     cs5bLeafExterns.map (·.toSymbolicStub))

#compile_llbc (eff := SpecE) (fuel := 35)
  (externMayUnwind := fun fn => fn == "refcell_borrow_mut")
  (fnEnv := cs5bLeafFnEnv)
  cs5bLeakSymProg
  (LLBCSharp.toSymbolicFunDecl manuallyDropRefmutDecl)

#compile_llbc (name := might_panic_unit_rc2) (eff := SpecE) (fuel := 35)
  (externMayUnwind := fun fn => fn == "refcell_borrow_mut")
  (fnEnv := cs5bLeafFnEnv)
  cs5bLeakSymProg
  (LLBCSharp.toSymbolicFunDecl mightPanicUnitDecl)

noncomputable def cs5bLeakCbBaseFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [ ("manually_drop_refmut",
        LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl manuallyDropRefmutDecl) manually_drop_refmut),
      ("might_panic_unit",
        LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mightPanicUnitDecl) might_panic_unit_rc2) ]
    cs5bLeafFnEnv

#compile_llbc (eff := SpecE) (fuel := 35)
  (externMayUnwind := fun fn => fn == "refcell_borrow_mut")
  (fnEnv := cs5bLeakCbBaseFnEnv)
  cs5bLeakSymProg
  (LLBCSharp.toSymbolicFunDecl cs5bLeakCbDecl)

#compile_llbc (eff := SpecE) (fuel := 35)
  (externMayUnwind := fun fn => fn == "refcell_borrow_mut")
  (fnEnv := cs5bLeakCbBaseFnEnv)
  cs5bLeakSymProg
  (LLBCSharp.toSymbolicFunDecl cs5bDoubleBorrowCbDecl)

noncomputable def cs5bLeakExternFuns : List (ExternFunNested SpecE) :=
  catchUnwindExtern cs5bLeakCbDecl.sig
    (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl cs5bLeakCbDecl) cs5b_leak_cb)
    "catch_unwind_cs5b_leak" ::
  catchUnwindExtern cs5bDoubleBorrowCbDecl.sig
    (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl cs5bDoubleBorrowCbDecl) cs5b_double_borrow_cb)
    "catch_unwind_cs5b_double" ::
  cs5bLeafExterns

theorem cs5bLeakExternFuns_wf : ∀ ef ∈ cs5bLeakExternFuns, ef.WellFormed := by
  intro ef hef
  simp only [cs5bLeakExternFuns, List.mem_cons] at hef
  rcases hef with rfl | rfl | hrc
  · exact catchUnwindExtern_wf _ "catch_unwind_cs5b_leak"
  · exact catchUnwindExtern_wf _ "catch_unwind_cs5b_double"
  · exact cs5bLeafExterns_wf ef hrc

noncomputable def cs5bLeakMainBaseFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [ ("catch_unwind_cs5b_leak",
        (catchUnwindExtern cs5bLeakCbDecl.sig
          (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl cs5bLeakCbDecl) cs5b_leak_cb)
          "catch_unwind_cs5b_leak").fSem),
      ("catch_unwind_cs5b_double",
        (catchUnwindExtern cs5bDoubleBorrowCbDecl.sig
          (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl cs5bDoubleBorrowCbDecl) cs5b_double_borrow_cb)
          "catch_unwind_cs5b_double").fSem) ]
    cs5bLeakCbBaseFnEnv

#compile_llbc (eff := SpecE) (fuel := 35)
  (externMayUnwind := fun fn => fn == "refcell_borrow_mut")
  (fnEnv := cs5bLeakMainBaseFnEnv)
  cs5bLeakSymProg
  (LLBCSharp.toSymbolicFunDecl cs5bLeakMainDecl)

noncomputable def cs5bLeakLinkedProg : LinkedProgNested SpecE :=
  { externFuns := cs5bLeakExternFuns
    safeFuns := [manuallyDropRefmutDecl, mightPanicUnitDecl, cs5bLeakCbDecl,
      cs5bDoubleBorrowCbDecl, cs5bLeakMainDecl].map LLBCSharp.SafeFunDecl.ofDecl
    safeFnEnv := LLBCSharp.buildFnEnv
      [ ("manually_drop_refmut",
          LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl manuallyDropRefmutDecl) manually_drop_refmut),
        ("might_panic_unit",
          LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mightPanicUnitDecl) might_panic_unit_rc2),
        ("cs5b_leak_cb",
          LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl cs5bLeakCbDecl) cs5b_leak_cb),
        ("cs5b_double_borrow_cb",
          LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl cs5bDoubleBorrowCbDecl) cs5b_double_borrow_cb),
        ("cs5b_leak_main",
          LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl cs5bLeakMainDecl) cs5b_leak_main) ]
      fun _ => none
    adtEnv := fun {_ _ _} => refMutAdtEnvOrEmpty
    adtEnv_wf := fun {_ _ _} => refMutAdtEnvOrEmpty_wf }

private theorem cs5bLeakLinkedProg_bc :
    ∀ fd ∈ cs5bLeakLinkedProg.safeFuns, ∃ f_sem, cs5bLeakLinkedProg.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested cs5bLeakLinkedProg.toSymbolicProg cs5bLeakLinkedProg.fnEnv
        fd.toSymbolicFunDecl f_sem := by
  intro fd hfd
  simp only [cs5bLeakLinkedProg, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    _root_.or_false] at hfd
  rcases hfd with rfl | rfl | rfl | rfl | rfl
  · refine ⟨_, rfl, .inl ((manually_drop_refmut_borrow_checks.congr_fnEnv_called ?_).to_borrowChecksSem)⟩
    intro fn hmem
    have hc : (LLBCSharp.toSymbolicFunDecl manuallyDropRefmutDecl).body.calledFuns = [] := by decide
    rw [hc] at hmem; cases hmem
  · refine ⟨_, rfl, .inl ((might_panic_unit_rc2_borrow_checks.congr_fnEnv_called ?_).to_borrowChecksSem)⟩
    intro fn hmem
    have hc : (LLBCSharp.toSymbolicFunDecl mightPanicUnitDecl).body.calledFuns = [] := by decide
    rw [hc] at hmem; cases hmem
  · refine ⟨_, rfl, .inl ((cs5b_leak_cb_borrow_checks.congr_fnEnv_called ?_).to_borrowChecksSem)⟩
    intro fn hmem
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl cs5bLeakCbDecl).body.calledFuns,
        f = "refcell_borrow_mut" ∨ f = "refmut_deref_mut" ∨ f = "manually_drop_refmut" ∨
        f = "might_panic_unit" := by decide
    rcases hc fn hmem with rfl | rfl | rfl | rfl <;> rfl
  · refine ⟨_, rfl, .inl ((cs5b_double_borrow_cb_borrow_checks.congr_fnEnv_called ?_).to_borrowChecksSem)⟩
    intro fn hmem
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl cs5bDoubleBorrowCbDecl).body.calledFuns,
        f = "refcell_borrow_mut" ∨ f = "refmut_drop" := by decide
    rcases hc fn hmem with rfl | rfl <;> rfl
  · refine ⟨_, rfl, .inl ((cs5b_leak_main_borrow_checks.congr_fnEnv_called ?_).to_borrowChecksSem)⟩
    intro fn hmem
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl cs5bLeakMainDecl).body.calledFuns,
        f = "refcell_new" ∨ f = "catch_unwind_cs5b_leak" ∨ f = "catch_unwind_cs5b_double" ∨
        f = "refcell_into_inner" := by decide
    rcases hc fn hmem with rfl | rfl | rfl | rfl <;> rfl

private theorem wp_cs5b_leak_main {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF]
    (γt : LLBC.ThreadId) :
    ⊢@{IProp GF} ITree.Iris.wp (refMutAllMagicSpecs (hlc := hlc) (GF := GF) γt) ⊤
      (cs5b_leak_main ()) (fun r => iprop(⌜r = 42⌝)) := by
  let hm := refMutMagicSpecsIn_self (hlc := hlc) (GF := GF) γt
  unfold ITree.Iris.wp
  dsimp only [cs5b_leak_main, cs5b_leak_cb, cs5b_double_borrow_cb,
    manually_drop_refmut, might_panic_unit_rc2]
  itree_steps
  wp_bind
  wp_apply (wp_refcell3_new_core hm .int (10 : Int))
  iintro %rcid Hmod10
  itree_steps
  -- 1st `catch_unwind` (`cs5b_leak_cb(&rc)`): mutates `*p = 42`, leaks `rm` (`flag = -1`), and panics!
  iapply (wpWith_cut_unwind iprop(∃ rmid : Nat,
    refMutModel rmid (1 : _root_.Iris.Qp).half (toDataVal (toSymbolicTy .int) (42 : Int)) ∗
    refMutGuardCinvTok .int γt rcid rmid)) $$ []
  · iintro ⟨%rmid1, Hrm1', Htok1⟩
    itree_steps
    -- 2nd `catch_unwind` (`cs5b_double_borrow_cb(&rc)`): `refcell_borrow_mut` panics on `flag = -1 ≠ 0`!
    iapply (wpWith_cut_unwind iprop(
      refMutModel rmid1 (1 : _root_.Iris.Qp).half (toDataVal (toSymbolicTy .int) (42 : Int)) ∗
      refMutGuardCinvTok .int γt rcid rmid1)) $$ []
    · iintro ⟨Hrm1'', Htok1'⟩
      itree_steps
      -- `refcell_into_inner(move rc)` recovers `42` from `LeakedMut`!
      wp_bind
      wp_apply (wp_refcell3_into_inner_leaked_step hm .int rcid rmid1
        (toDataVal (toSymbolicTy .int) (42 : Int)) (toDataVal_hasTy _ _)) $$ Hrm1'' Htok1'
      iintro %z_fin %hz_fin
      dsimp only [toSymbolicTy, toDataVal, LLBCSharp.toDataValD, LLBCSharp.eraseTyData] at hz_fin
      injection hz_fin with hz_lit; injection hz_lit with hz_val
      subst hz_val
      itree_steps
      ipureintro; rfl
    · wp_bind
      wp_apply (wp_refcell3_mut_enter_panic_step hm .int rcid rmid1) $$ Htok1
      iintro Htok1'
      dsimp only [Option.rec]
      itree_steps
      iframe Hrm1' Htok1'
  · wp_bind
    wp_apply (wp_refcell3_mut_enter_step hm .int rcid (toDataVal (toSymbolicTy .int) (10 : Int))
      (toDataVal_hasTy _ _)) $$ Hmod10
    iintro %opt1 ⟨%z1, %hopt1, %hz1⟩
    subst hopt1
    dsimp only [Option.rec]
    dsimp only [toSymbolicTy, toDataVal, LLBCSharp.toDataValD, LLBCSharp.eraseTyData] at hz1
    injection hz1 with hz1'; injection hz1' with hz1''; subst hz1''
    wp_bind
    wp_apply (wp_refmut_new_step hm .int rcid _)
    iintro %p1 %hp1 Hrm1 Htok1
    rcases p1 with ⟨rcid1, rmid1⟩
    dsimp only at hp1; subst hp1
    itree_steps
    wp_bind
    wp_apply (wp_refmut_mut_enter_step hm .int rcid1 rmid1 _) $$ Hrm1
    iintro %v1 %hv1
    dsimp only [toSymbolicTy, toDataVal, LLBCSharp.toDataValD, LLBCSharp.eraseTyData] at hv1
    injection hv1 with hv1'; injection hv1' with hv1''; subst hv1''
    itree_steps
    wp_bind
    wp_apply (wp_refmut_mut_exit_step hm rcid1 rmid1 _)
    iintro Hrm1'
    irevert Hrm1'
    rw [show LLBC.toDataValD (LLBCSharp.eraseTyData (toSymbolicTy .int)) (42 : Int) =
        toDataVal (toSymbolicTy .int) (42 : Int) from rfl]
    iintro Hrm1'
    itree_steps
    iexists rmid1
    iframe Hrm1' Htok1

/-- **Flagship `cs5b` (ii) (§6.1.5b)**: Closed Iris `.NotStuck` `PL` adequacy for `ManuallyDrop`-style
    `RefMut` leak (`onUnwind := .panic`, `ToAbs.symB`) leaving `RefCell` in `LeakedMut` (`flag = -1`),
    followed by a second `catch_unwind` catching the `flag ≠ 0` double-borrow panic on
    `refcell_borrow_mut` (`Err(())`) and `refcell_into_inner` recovering `.val [.lit (.int 42)]`. -/
theorem cs5b_refcell_leak_caught_double_borrow_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "cs5b_leak_main" [])
      (initPLProgRtState cs5bLeakLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) := by
  let hRM : Nonempty (RefMutGpreS RefMutS) := ⟨instRefMutGpreS_RefMutS⟩
  let instRM : RefMutGpreS RefMutS := Classical.choice hRM
  refine LLBC.pl_adequate_lit_of_linkedProgNested_wp
    (GF := RefMutS) (lp := cs5bLeakLinkedProg)
    (by decide) cs5bLeakExternFuns_wf (by decide) cs5bLeakLinkedProg_bc
    (sig := cs5bLeakMainDecl.sig) (.int 42) rfl rfl rfl
    (f_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl cs5bLeakMainDecl) cs5b_leak_main)
    rfl (fun [_] γt => ?_)
  letI : RefMutGpreS RefMutS := instRM
  letI : LLBC.Iris.LLBCGS .hasLC RefMutS := lpNestedGS cs5bLeakLinkedProg
  let MSpecs : LLBC.ThreadId → MagicSpecs RefMutS SpecE :=
    fun γt' => @refMutAllMagicSpecs .hasLC RefMutS
      (lpNestedGS cs5bLeakLinkedProg) (@PL.Iris.PLGS.invGS .hasLC RefMutS _) instRM γt'
  have hadt : HasRefMutAdtEnv (hlc := .hasLC) (GF := RefMutS) cs5bLeakLinkedProg.adtEnv :=
    refMutAdtEnvOrEmpty_hasRefMutAdtEnv hRM
  have hm := hasRefMutMagicSpecs_self (hlc := .hasLC) (GF := RefMutS)
  have hnd : (cs5bLeakLinkedProg.allSigs.map (·.name)).Nodup := by decide
  imodintro
  iexists MSpecs
  isplitl []
  · ipureintro
    intro ef hef
    simp only [cs5bLeakLinkedProg, cs5bLeakExternFuns, cs5bLeafExterns, List.mem_cons,
      List.not_mem_nil, _root_.or_false] at hef
    rcases hef with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact catchUnwindExtern_sound_of_mem .NotStuck MSpecs cs5bLeakLinkedProg
        (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl cs5bLeakCbDecl) cs5b_leak_cb)
        "catch_unwind_cs5b_leak" (by decide)
        (by simp [cs5bLeakLinkedProg, cs5bLeakExternFuns]) rfl rfl rfl
    · exact catchUnwindExtern_sound_of_mem .NotStuck MSpecs cs5bLeakLinkedProg
        (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl cs5bDoubleBorrowCbDecl) cs5b_double_borrow_cb)
        "catch_unwind_cs5b_double" (by decide)
        (by simp [cs5bLeakLinkedProg, cs5bLeakExternFuns]) rfl rfl rfl
    · refine externFnBodySound_toNested_leaf_of_mem (ef := refcell3NewExternOf .int)
        (by decide) hnd (by simp [cs5bLeakLinkedProg, cs5bLeakExternFuns, cs5bLeafExterns]) ?_
      exact refcell3New_externFnBodySound hadt .int rfl (by rfl) hm
    · refine externFnBodySound_toNested_leaf_of_mem (ef := refcell3IntoInnerExternOf .int)
        (by decide) hnd (by simp [cs5bLeakLinkedProg, cs5bLeakExternFuns, cs5bLeafExterns]) ?_
      exact refcell3IntoInner_externFnBodySound hadt .int rfl (by rfl) hm
    · refine externFnBodySound_toNested_leaf_of_mem (ef := refcell3BorrowMutExternOf .int rfl)
        (by decide) hnd (by simp [cs5bLeakLinkedProg, cs5bLeakExternFuns, cs5bLeafExterns]) ?_
      exact refcell3BorrowMut_externFnBodySound hadt .int rfl (by rfl) hm
    · exact refmutDerefMut_externFnBodySoundNested hadt .int rfl rfl rfl hm
    · refine externFnBodySound_toNested_leaf_of_mem (ef := refmutDropExternOf .int rfl)
        (by decide) hnd (by simp [cs5bLeakLinkedProg, cs5bLeakExternFuns, cs5bLeafExterns]) ?_
      exact refmutDrop_externFnBodySound hadt .int rfl rfl (by rfl) hm
  · have hsem_eq :
        LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl cs5bLeakMainDecl) cs5b_leak_main [] =
          ITree.bind (cs5b_leak_main ()).catchUnwind (fun
            | .inl r => .ret (.inl (.lit (.int r), []))
            | .inr () => .ret (.inr [])) :=
      wrapFnToSem_nil_int_eq rfl rfl HEq.rfl
    rw [hsem_eq]
    iapply (wp_bind_catchUnwind_lit_of_wp .int 42 (MSpecs γt) ⊤ (cs5b_leak_main ()) (by intro _; rfl))
    iapply (@wp_cs5b_leak_main .hasLC RefMutS
      (lpNestedGS cs5bLeakLinkedProg) (@PL.Iris.PLGS.invGS .hasLC RefMutS _) instRM γt)

end CS5bRefCell

/-! ## Section 3: `cs8a` — Custom Unwind-Edge Loop Freeing `Vec<Int>` + Mutating `&'0 mut Int` (§6.1.8a) -/

section CS8aCustomUnwindVec

open LeanDev.LLBC.UnsafeExternIntVec

def cs8aLeafExterns : List (ExternFunNested EmptyE) :=
  [ vecNewExtern.toNested,
    vecPushExtern.toNested,
    vecPopExtern.toNested,
    vecFreeExtern.toNested ]

theorem cs8aLeafExterns_wf : ∀ ef ∈ cs8aLeafExterns, ef.WellFormed := by
  intro ef hef
  simp only [cs8aLeafExterns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
  rcases hef with rfl | rfl | rfl | rfl
  · exact ExternFun.toNested_wellFormed vecNew_wellFormed (by decide)
  · exact ExternFun.toNested_wellFormed vecPush_wellFormed (by decide)
  · exact ExternFun.toNested_wellFormed vecPop_wellFormed (by decide)
  · exact ExternFun.toNested_wellFormed vecFree_wellFormed (by decide)

private def C8A_CB_LOG  : TypedVar := Var.of "log" (.refMut 0 .int)
private def C8A_CB_V    : TypedVar := Var.of "v" (.adt intVecSpec)
private def C8A_CB_VTMP : TypedVar := Var.of "v_tmp" (.adt intVecSpec)
private def C8A_CB_M    : TypedVar := Var.of "m" (.refMut 1 (.adt intVecSpec))
private def C8A_CB_POP  : TypedVar := Var.of "pop_res" (.sum .unit .int)
private def C8A_CB_ELEM : TypedVar := Var.of "elem" .int
private def C8A_CB_UTMP : TypedVar := Var.of "u_tmp" .unit
private def C8A_CB_TMP  : TypedVar := Var.of "tmp" .unit
private def C8A_CB_UUNW : TypedVar := Var.of "u_unw" .unit
private def C8A_CB_UOK  : TypedVar := Var.of "u_ok" .unit
private def C8A_CB_RET  : TypedVar := Var.of "ret" .unit

/-- Callback `work_with_vec<'0>(log: &'0 mut Int) -> ()`:
    writes `*log += 10`, allocates `v = vec_new()`, pushes `1` and `2`, and calls
    `might_panic_unit()` whose `onUnwind` edge pops `v` in a `loop`, frees `v` via `vec_free`,
    writes `*log += 100`, and resumes unwinding (`.panic`). -/
def workWithVecDecl : LLBC.FunDecl :=
  { name := "work_with_vec"
    regions := [0]
    params := [C8A_CB_LOG.decl]
    locals := [C8A_CB_V.decl, C8A_CB_VTMP.decl, C8A_CB_M.decl, C8A_CB_POP.decl,
      C8A_CB_ELEM.decl, C8A_CB_UTMP.decl, C8A_CB_TMP.decl, C8A_CB_UUNW.decl, C8A_CB_UOK.decl]
    retVar := C8A_CB_RET
    retTy := .unit
    body := seq [
      (C8A_CB_LOG.toPlace.deref).assign_to (C8A_CB_LOG.toPlace.deref.copied.add (i 10)),
      call C8A_CB_V "vec_new" [],
      C8A_CB_M.assign_to (C8A_CB_V.borrowed Mut),
      call C8A_CB_UTMP "vec_push" [C8A_CB_M.moved, i 1],
      C8A_CB_M.assign_to (C8A_CB_V.borrowed Mut),
      call C8A_CB_UTMP "vec_push" [C8A_CB_M.moved, i 2],
      C8A_CB_VTMP.assign_to C8A_CB_V.moved,
      C8A_CB_V.assign_to C8A_CB_VTMP.moved,
      callUnwind C8A_CB_TMP "might_panic_unit" []
        (seq [
          looping (seq [
            C8A_CB_M.assign_to (C8A_CB_V.borrowed Mut),
            call C8A_CB_POP "vec_pop" [C8A_CB_M.moved],
            matchon C8A_CB_POP.toPlace
              (seq [C8A_CB_UTMP.assign_to (C8A_CB_POP.field Left |>.moved), break_n 0])
              (seq [C8A_CB_ELEM.assign_to (C8A_CB_POP.field Right |>.copied), continue_n 0])
          ]),
          callUnwind C8A_CB_UUNW "vec_free" [C8A_CB_V.moved] abort,
          (C8A_CB_LOG.toPlace.deref).assign_to (C8A_CB_LOG.toPlace.deref.copied.add (i 100)),
          panic
        ]),
      call C8A_CB_UOK "vec_free" [C8A_CB_V.moved],
      C8A_CB_RET.assign_to u,
      ret
    ] }

private def C8A_LOG  : TypedVar := Var.of "log" .int
private def C8A_RLOG : TypedVar := Var.of "r_log" (.refMut 0 .int)
private def C8A_RES  : TypedVar := Var.of "res" (.sum .unit .unit)
private def C8A_C    : TypedVar := Var.of "c" .bool
private def C8A_RET  : TypedVar := Var.of "ret" .int

/-- `cs8a_main() -> Int`: starts with `log = 0`, invokes `catch_unwind_cs8a(&mut log)`, catches
    `Err(())` after the `onUnwind` loop pops and calls `vec_free` on the `Vec<Int>`, verifies
    `log == 110` (`0 + 10 + 100`), and returns `110`. -/
def cs8aMainDecl : LLBC.FunDecl :=
  { name := "cs8a_main"
    regions := []
    params := []
    locals := [C8A_LOG.decl, C8A_RLOG.decl, C8A_RES.decl, C8A_C.decl]
    retVar := C8A_RET
    retTy := .int
    body := seq [
      C8A_LOG.assign_to (i 0),
      C8A_RLOG.assign_to (C8A_LOG.borrowed Mut),
      call C8A_RES "catch_unwind_cs8a" [C8A_RLOG.moved],
      matchon C8A_RES.toPlace panic skip,
      C8A_C.assign_to (C8A_LOG.copied.eq (i 110)),
      assert_ C8A_C.copied,
      C8A_RET.assign_to C8A_LOG.copied,
      ret
    ] }

def cs8aSymProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg [mightPanicUnitDecl, workWithVecDecl, cs8aMainDecl] ++
    (ExternFunNested.stubOfSig (catchUnwindSig workWithVecDecl.sig "catch_unwind_cs8a") ::
      cs8aLeafExterns.map (·.toSymbolicStub))

#compile_llbc (name := might_panic_unit_v) (eff := EmptyE) (fuel := 35)
  (externMayUnwind := fun _ => Bool.false)
  (fnEnv := fun _ => none)
  cs8aSymProg
  (LLBCSharp.toSymbolicFunDecl mightPanicUnitDecl)

#compile_llbc (eff := EmptyE) (fuel := 35)
  (externMayUnwind := fun _ => Bool.false)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("might_panic_unit",
        LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mightPanicUnitDecl) might_panic_unit_v),
      ("vec_new", LLBCSharp.wrapFnToSem vecNewSig.toSymbolicStub vecNewFn),
      ("vec_push", LLBCSharp.wrapFnToSem vecPushSig.toSymbolicStub vecPushFn),
      ("vec_pop", LLBCSharp.wrapFnToSem vecPopSig.toSymbolicStub vecPopFn),
      ("vec_free", LLBCSharp.wrapFnToSem vecFreeSig.toSymbolicStub vecFreeFn) ]
    fun _ => none)
  cs8aSymProg
  (LLBCSharp.toSymbolicFunDecl workWithVecDecl)

def cs8aExternFuns : List (ExternFunNested EmptyE) :=
  catchUnwindExtern workWithVecDecl.sig
    (LLBCSharp.wrapFnToSemPanic (LLBCSharp.toSymbolicFunDecl workWithVecDecl) work_with_vec)
    "catch_unwind_cs8a" :: cs8aLeafExterns

theorem cs8aExternFuns_wf : ∀ ef ∈ cs8aExternFuns, ef.WellFormed := by
  intro ef hef
  simp only [cs8aExternFuns, List.mem_cons] at hef
  rcases hef with rfl | hv
  · exact catchUnwindExtern_wf _ "catch_unwind_cs8a"
  · exact cs8aLeafExterns_wf ef hv

#compile_llbc (eff := EmptyE) (fuel := 35)
  (externMayUnwind := fun _ => Bool.false)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("catch_unwind_cs8a",
        (catchUnwindExtern workWithVecDecl.sig
          (LLBCSharp.wrapFnToSemPanic (LLBCSharp.toSymbolicFunDecl workWithVecDecl) work_with_vec)
          "catch_unwind_cs8a").fSem),
      ("might_panic_unit",
        LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mightPanicUnitDecl) might_panic_unit_v),
      ("vec_new", LLBCSharp.wrapFnToSem vecNewSig.toSymbolicStub vecNewFn),
      ("vec_push", LLBCSharp.wrapFnToSem vecPushSig.toSymbolicStub vecPushFn),
      ("vec_pop", LLBCSharp.wrapFnToSem vecPopSig.toSymbolicStub vecPopFn),
      ("vec_free", LLBCSharp.wrapFnToSem vecFreeSig.toSymbolicStub vecFreeFn) ]
    fun _ => none)
  cs8aSymProg
  (LLBCSharp.toSymbolicFunDecl cs8aMainDecl)

def cs8aLinkedProg : LinkedProgNested EmptyE :=
  { externFuns := cs8aExternFuns
    safeFuns := [mightPanicUnitDecl, workWithVecDecl, cs8aMainDecl].map LLBCSharp.SafeFunDecl.ofDecl
    safeFnEnv := LLBCSharp.buildFnEnv
      [ ("might_panic_unit",
          LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mightPanicUnitDecl) might_panic_unit_v),
        ("work_with_vec",
          LLBCSharp.wrapFnToSemPanic (LLBCSharp.toSymbolicFunDecl workWithVecDecl) work_with_vec),
        ("cs8a_main",
          LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl cs8aMainDecl) cs8a_main) ]
      fun _ => none
    adtEnv := fun {_ _ _} => intVecAdtEnv
    adtEnv_wf := fun {_ _ _} => intVecAdtEnv_wf }

private theorem cs8aLinkedProg_bc :
    ∀ fd ∈ cs8aLinkedProg.safeFuns, ∃ f_sem, cs8aLinkedProg.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested cs8aLinkedProg.toSymbolicProg cs8aLinkedProg.fnEnv
        fd.toSymbolicFunDecl f_sem := by
  intro fd hfd
  simp only [cs8aLinkedProg, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    _root_.or_false] at hfd
  rcases hfd with rfl | rfl | rfl
  · refine ⟨_, rfl, .inl ((might_panic_unit_v_borrow_checks.congr_fnEnv_called ?_).to_borrowChecksSem)⟩
    intro fn hmem
    have hc : (LLBCSharp.toSymbolicFunDecl mightPanicUnitDecl).body.calledFuns = [] := by decide
    rw [hc] at hmem; cases hmem
  · refine ⟨_, rfl, .inl ((work_with_vec_borrow_checks.congr_fnEnv_called ?_).to_borrowChecksSem)⟩
    intro fn hmem
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl workWithVecDecl).body.calledFuns,
        f = "vec_new" ∨ f = "vec_push" ∨ f = "might_panic_unit" ∨
        f = "vec_pop" ∨ f = "vec_free" := by decide
    rcases hc fn hmem with rfl | rfl | rfl | rfl | rfl <;> rfl
  · refine ⟨_, rfl, .inl ((cs8a_main_borrow_checks.congr_fnEnv_called ?_).to_borrowChecksSem)⟩
    intro fn hmem
    have hc : (LLBCSharp.toSymbolicFunDecl cs8aMainDecl).body.calledFuns = ["catch_unwind_cs8a"] := by decide
    rw [hc] at hmem
    have := List.mem_singleton.mp hmem; subst this; rfl

private theorem wp_cs8a_main {hlc : HasLC} {GF : BundledGFunctors}
    [_root_.Iris.InvGS_gen hlc GF] :
    ⊢@{IProp GF} ITree.Iris.wpPure ⊤ (cs8a_main ()) (fun r => iprop(⌜r = 110⌝)) := by
  unfold ITree.Iris.wpPure
  dsimp only [cs8a_main, work_with_vec, might_panic_unit_v, vecNewFn, vecPushFn, vecFreeFn]
  itree_steps
  wp_bind
  -- Iteration 1 of `onUnwind` pop loop (`[1, 2] → [1]`):
  rw [wpWithAbort_loop_unfold]
  simp only [vecPopFn, show ([] ++ [1] ++ [2] : List Int) ≠ [] by decide, ↓reduceDIte,
    show (([] ++ [1] ++ [2] : List Int).dropLast) = [1] from rfl]
  itree_steps
  -- Iteration 2 of `onUnwind` pop loop (`[1] → []`):
  rw [wpWithAbort_loop_unfold]
  simp only [show ([1] : List Int) ≠ [] by decide, ↓reduceDIte,
    show (([1] : List Int).dropLast) = [] from rfl]
  itree_steps
  -- Iteration 3 of `onUnwind` pop loop (`[] → Left () → break`):
  rw [wpWithAbort_loop_unfold]
  simp only [↓reduceDIte]
  itree_steps
  ipureintro; rfl

/-- **Flagship `cs8a` (§6.1.8a)**: Closed Iris `.NotStuck` `PL` adequacy for custom unwind-edge
    cleanup popping a dynamically allocated `Vec<Int>` in a `loop`, freeing its heap buffer via
    `vec_free`, and composing pre-panic (`+ 10`) and unwind-edge (`+ 100`) `&'0 mut Int` mutations
    across `catch_unwind` to return `.val [.lit (.int 110)]`. -/
theorem cs8a_custom_unwind_vec_loop_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "cs8a_main" [])
      (initPLProgRtState cs8aLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 110)]) := by
  refine LLBC.pl_adequate_lit_of_linkedProgNested_wp
    (GF := LLBC.Iris.LLBCS) (lp := cs8aLinkedProg)
    (by decide) cs8aExternFuns_wf (by decide) cs8aLinkedProg_bc
    (sig := cs8aMainDecl.sig) (.int 110) rfl rfl rfl
    (f_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl cs8aMainDecl) cs8a_main)
    rfl (fun [_] _γt => ?_)
  letI : LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS := lpNestedGS cs8aLinkedProg
  let MSpecs : LLBC.ThreadId → MagicSpecs LLBC.Iris.LLBCS EmptyE :=
    fun _ => MagicSpecs.empty
  have hnd : (cs8aLinkedProg.allSigs.map (·.name)).Nodup := by decide
  imodintro
  iexists MSpecs
  isplitl []
  · ipureintro
    intro ef hef
    simp only [cs8aLinkedProg, cs8aExternFuns, cs8aLeafExterns, List.mem_cons,
      List.not_mem_nil, _root_.or_false] at hef
    rcases hef with rfl | rfl | rfl | rfl | rfl
    · exact catchUnwindExtern_sound_of_mem .NotStuck MSpecs cs8aLinkedProg
        (LLBCSharp.wrapFnToSemPanic (LLBCSharp.toSymbolicFunDecl workWithVecDecl) work_with_vec)
        "catch_unwind_cs8a" (by decide)
        (by simp [cs8aLinkedProg, cs8aExternFuns]) rfl rfl rfl
    · refine externFnBodySound_toNested_leaf_of_mem (ef := vecNewExtern)
        (by decide) hnd (by simp [cs8aLinkedProg, cs8aExternFuns, cs8aLeafExterns]) ?_
      exact vecNew_externFnBodySound rfl rfl
    · refine externFnBodySound_toNested_leaf_of_mem (ef := vecPushExtern)
        (by decide) hnd (by simp [cs8aLinkedProg, cs8aExternFuns, cs8aLeafExterns]) ?_
      exact vecPush_externFnBodySound rfl rfl
    · refine externFnBodySound_toNested_leaf_of_mem (ef := vecPopExtern)
        (by decide) hnd (by simp [cs8aLinkedProg, cs8aExternFuns, cs8aLeafExterns]) ?_
      exact vecPop_externFnBodySound rfl rfl
    · refine externFnBodySound_toNested_leaf_of_mem (ef := vecFreeExtern)
        (by decide) hnd (by simp [cs8aLinkedProg, cs8aExternFuns, cs8aLeafExterns]) ?_
      exact vecFree_externFnBodySound rfl rfl
  · have hsem_eq :
        LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl cs8aMainDecl) cs8a_main [] =
          ITree.bind (cs8a_main ()).catchUnwind (fun
            | .inl r => .ret (.inl (.lit (.int r), []))
            | .inr () => .ret (.inr [])) :=
      wrapFnToSem_nil_int_eq rfl rfl HEq.rfl
    rw [hsem_eq]
    iapply (wp_bind_catchUnwind_lit_of_wp .int 110 MagicSpecs.empty ⊤ (cs8a_main ()) (by intro _; rfl))
    iapply wp_cs8a_main

end CS8aCustomUnwindVec

/-! ## Section 4: `cs8b` — Rust Double-Panic During Unwind Cleanup → `.abort` (§6.1.8b) -/

section CS8bDoublePanicAbort

private def C8B_ENV   : TypedVar := Var.of "env" .unit
private def C8B_U1    : TypedVar := Var.of "u1" .unit
private def C8B_U2    : TypedVar := Var.of "u2" .unit
private def C8B_RET_U : TypedVar := Var.of "ret" .unit
private def C8B_RES   : TypedVar := Var.of "res" (.sum .unit .unit)
private def C8B_RET   : TypedVar := Var.of "ret" .int

/-- `fn panicking_drop() -> ()`: cleanup drop function that itself panics! -/
def panickingDropDecl : LLBC.FunDecl :=
  { name := "panicking_drop"
    regions := []
    params := []
    locals := []
    retVar := C8B_RET_U
    retTy := .unit
    body := panic }

/-- `fn inner_work(env: ()) -> ()`: calls `might_panic_unit()` whose `onUnwind` cleanup calls
    `panicking_drop()` with `onUnwind := .abort` (`UnwindTerminate(InCleanup)`). -/
def innerWorkDecl : LLBC.FunDecl :=
  { name := "inner_work"
    regions := []
    params := [C8B_ENV.decl]
    locals := [C8B_U1.decl, C8B_U2.decl]
    retVar := C8B_RET_U
    retTy := .unit
    body := seq [
      callUnwind C8B_U1 "might_panic_unit" []
        (seq [
          callUnwind C8B_U2 "panicking_drop" [] abort,
          panic
        ]),
      C8B_RET_U.assign_to u,
      ret
    ] }

/-- `fn main_cs8b() -> Int`: wraps `inner_work` inside `catch_unwind_cs8b`. Because the cleanup
    double-panics into `.abort`, execution aborts immediately and bypasses `catch_unwind_cs8b`! -/
def mainCs8bDecl : LLBC.FunDecl :=
  { name := "main_cs8b"
    regions := []
    params := []
    locals := [C8B_RES.decl]
    retVar := C8B_RET
    retTy := .int
    body := seq [
      call C8B_RES "catch_unwind_cs8b" [u],
      C8B_RET.assign_to (i 0),
      ret
    ] }

def cs8bSymProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg [mightPanicUnitDecl, panickingDropDecl, innerWorkDecl, mainCs8bDecl] ++
    [ExternFunNested.stubOfSig (catchUnwindSig innerWorkDecl.sig "catch_unwind_cs8b")]

#compile_llbc (name := might_panic_unit_8b) (eff := EmptyE) (fuel := 35)
  (externMayUnwind := fun _ => Bool.false)
  (fnEnv := fun _ => none)
  cs8bSymProg
  (LLBCSharp.toSymbolicFunDecl mightPanicUnitDecl)

#compile_llbc (eff := EmptyE) (fuel := 35)
  (externMayUnwind := fun _ => Bool.false)
  (fnEnv := fun _ => none)
  cs8bSymProg
  (LLBCSharp.toSymbolicFunDecl panickingDropDecl)

def cs8bInnerBaseFnEnv : LLBCSharp.FnEnv EmptyE :=
  LLBCSharp.buildFnEnv
    [ ("might_panic_unit",
        LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mightPanicUnitDecl) might_panic_unit_8b),
      ("panicking_drop",
        LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl panickingDropDecl) panicking_drop) ]
    fun _ => none

#compile_llbc (eff := EmptyE) (fuel := 35)
  (externMayUnwind := fun _ => Bool.false)
  (fnEnv := cs8bInnerBaseFnEnv)
  cs8bSymProg
  (LLBCSharp.toSymbolicFunDecl innerWorkDecl)

def cs8bExternFuns : List (ExternFunNested EmptyE) :=
  [ catchUnwindExtern innerWorkDecl.sig
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl innerWorkDecl) inner_work)
      "catch_unwind_cs8b" ]

theorem cs8bExternFuns_wf : ∀ ef ∈ cs8bExternFuns, ef.WellFormed := by
  intro ef hef
  simp only [cs8bExternFuns, List.mem_singleton] at hef
  subst hef
  exact catchUnwindExtern_wf _ "catch_unwind_cs8b"

def cs8bMainBaseFnEnv : LLBCSharp.FnEnv EmptyE :=
  LLBCSharp.buildFnEnv
    [("catch_unwind_cs8b",
      (catchUnwindExtern innerWorkDecl.sig
        (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl innerWorkDecl) inner_work)
        "catch_unwind_cs8b").fSem)]
    cs8bInnerBaseFnEnv

#compile_llbc (eff := EmptyE) (fuel := 35)
  (externMayUnwind := fun _ => Bool.false)
  (fnEnv := cs8bMainBaseFnEnv)
  cs8bSymProg
  (LLBCSharp.toSymbolicFunDecl mainCs8bDecl)

def cs8bLinkedProg : LinkedProgNested EmptyE :=
  { externFuns := cs8bExternFuns
    safeFuns := [mightPanicUnitDecl, panickingDropDecl, innerWorkDecl, mainCs8bDecl].map
      LLBCSharp.SafeFunDecl.ofDecl
    safeFnEnv := LLBCSharp.buildFnEnv
      [ ("might_panic_unit",
          LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mightPanicUnitDecl) might_panic_unit_8b),
        ("panicking_drop",
          LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl panickingDropDecl) panicking_drop),
        ("inner_work",
          LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl innerWorkDecl) inner_work),
        ("main_cs8b",
          LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainCs8bDecl) main_cs8b) ]
      fun _ => none }

private theorem cs8bLinkedProg_bc :
    ∀ fd ∈ cs8bLinkedProg.safeFuns, ∃ f_sem, cs8bLinkedProg.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested cs8bLinkedProg.toSymbolicProg cs8bLinkedProg.fnEnv
        fd.toSymbolicFunDecl f_sem := by
  intro fd hfd
  simp only [cs8bLinkedProg, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    _root_.or_false] at hfd
  rcases hfd with rfl | rfl | rfl | rfl
  · refine ⟨_, rfl, .inl ((might_panic_unit_8b_borrow_checks.congr_fnEnv_called ?_).to_borrowChecksSem)⟩
    intro fn hmem
    have hc : (LLBCSharp.toSymbolicFunDecl mightPanicUnitDecl).body.calledFuns = [] := by decide
    rw [hc] at hmem; cases hmem
  · refine ⟨_, rfl, .inl ((panicking_drop_borrow_checks.congr_fnEnv_called ?_).to_borrowChecksSem)⟩
    intro fn hmem
    have hc : (LLBCSharp.toSymbolicFunDecl panickingDropDecl).body.calledFuns = [] := by decide
    rw [hc] at hmem; cases hmem
  · refine ⟨_, rfl, .inl ((inner_work_borrow_checks.congr_fnEnv_called ?_).to_borrowChecksSem)⟩
    intro fn hmem
    have hc : ∀ f ∈ (LLBCSharp.toSymbolicFunDecl innerWorkDecl).body.calledFuns,
        f = "might_panic_unit" ∨ f = "panicking_drop" := by decide
    rcases hc fn hmem with rfl | rfl <;> rfl
  · refine ⟨_, rfl, .inl ((main_cs8b_borrow_checks.congr_fnEnv_called ?_).to_borrowChecksSem)⟩
    intro fn hmem
    have hc : (LLBCSharp.toSymbolicFunDecl mainCs8bDecl).body.calledFuns = ["catch_unwind_cs8b"] := by decide
    rw [hc] at hmem
    have := List.mem_singleton.mp hmem; subst this; rfl

private theorem wp_main_cs8b_abort {hlc : HasLC} {GF : BundledGFunctors}
    [_root_.Iris.InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpWithAbort (MagicSpecs.empty (hlc := hlc) (GF := GF)) ⊤
      iprop(False) iprop(True)
      ((LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainCs8bDecl) main_cs8b) [])
      (fun _ => iprop(False)) := by
  have hsem_eq :
      LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainCs8bDecl) main_cs8b [] =
        ITree.bind (main_cs8b ()).catchUnwind (fun
          | .inl r => .ret (.inl (.lit (.int r), []))
          | .inr () => .ret (.inr [])) :=
    wrapFnToSem_nil_int_eq rfl rfl HEq.rfl
  rw [hsem_eq, wpWithAbort_bind_eq, wpWithAbort_catchUnwind_eq]
  dsimp only [main_cs8b, inner_work, might_panic_unit_8b, panicking_drop]
  itree_steps

/-- **Flagship `cs8b` (§6.1.8b)**: Closed Iris `.NotStuck` `PL` adequacy proving that a Rust
    double-panic during unwind cleanup (`onUnwind := .abort` / `UnwindTerminate(InCleanup)`)
    terminates at `.eff .abort`, bypassing the outer `catch_unwind`! -/
theorem cs8b_double_panic_abort_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_cs8b" [])
      (initPLProgRtState cs8bLinkedProg.toPLProg)
      (fun v _ => v = .eff .abort) := by
  refine LLBC.pl_adequate_abort_of_linkedProgNested_wp
    (GF := LLBC.Iris.LLBCS) (lp := cs8bLinkedProg)
    (by decide) cs8bExternFuns_wf (by decide) cs8bLinkedProg_bc
    (sig := mainCs8bDecl.sig) rfl rfl rfl
    (f_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainCs8bDecl) main_cs8b)
    rfl (fun [_] _γt => ?_)
  letI : LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS := lpNestedGS cs8bLinkedProg
  let MSpecs : LLBC.ThreadId → MagicSpecs LLBC.Iris.LLBCS EmptyE :=
    fun _ => MagicSpecs.empty
  imodintro
  iexists MSpecs
  isplitl []
  · ipureintro
    intro ef hef
    simp only [cs8bLinkedProg, cs8bExternFuns, List.mem_singleton] at hef
    subst hef
    exact catchUnwindExtern_sound_of_mem .NotStuck MSpecs cs8bLinkedProg
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl innerWorkDecl) inner_work)
      "catch_unwind_cs8b" (by decide)
      (by simp [cs8bLinkedProg, cs8bExternFuns]) rfl rfl rfl
  · iapply wp_main_cs8b_abort

end CS8bDoublePanicAbort

/-! ## Section 5: Runner (`runPanicUnwindRAII`) -/

def runPanicUnwindRAII : IO Unit := do
  IO.println "=== panic_unwind_raii (§6.1.5a, §6.1.5b, §6.1.8a, §6.1.8b) ==="
  IO.println s!"[cs5a(i) MutexGuard::drop on unwind edge] LLBC:\n{Prog.toStr [mightPanicMutDecl, cs5aCbDecl, cs5aMainDecl]}\n"
  IO.println s!"[cs5a(ii) 'static MutexGuard::drop + 'static mut Int] LLBC:\n{Prog.toStr [mightPanicMutDecl, cs5aStaticCbDecl, cs5aStaticMainDecl]}\n"
  IO.println s!"[cs5b(i) RefMut::drop on unwind edge] LLBC:\n{Prog.toStr [mightPanicMutDecl, cs5bDropCbDecl, cs5bDropMainDecl]}\n"
  IO.println s!"[cs5b(ii) ManuallyDrop leak + caught double-borrow panic] LLBC:\n{Prog.toStr [manuallyDropRefmutDecl, mightPanicUnitDecl, cs5bLeakCbDecl, cs5bDoubleBorrowCbDecl, cs5bLeakMainDecl]}\n"
  IO.println s!"[cs8a Custom unwind-edge Vec<Int> pop/free loop + &mut Int] LLBC:\n{Prog.toStr [mightPanicUnitDecl, workWithVecDecl, cs8aMainDecl]}\n"
  IO.println s!"[cs8b Double-panic during unwind cleanup -> .abort] LLBC:\n{Prog.toStr [mightPanicUnitDecl, panickingDropDecl, innerWorkDecl, mainCs8bDecl]}\n"

end LeanDev.LLBC.PanicUnwind
