import LeanDev.Examples.Lib.BoxLeakVal
import LeanDev.Examples.Lib.MutexGuard
import LeanDev.Examples.Lib.AtomicMutex
import LeanDev.Examples.Lib.SpawnStaticSound
import LeanDev.LLBCSharp.Generic.SubstStatic
import LeanDev.AdequacyNested
import LeanDev.Elab.CompileLLBC
import LeanDev.LinkedProgNestedAdequacy

/-!
# First-Class `'static` Lifetimes Flagship Suite (`LeanDev/Examples/StaticLifetimes.lean`)

End-to-end verification of all four flagship `'static` lifetime programs with closed
`_root_.Iris.ProgramLogic.adequate .NotStuck` return-value adequacy theorems, plus negative
decidable borrow-checker rejection tests:

1. **`static_box_leak_mut_adequate`**: regionless `Box::leak` (`&'static mut Int`, `0` backward
   closures), direct mutation, finite `'0` reborrow into `add_ten<'0>(&'0 mut Int)`, symbolic
   `if/else` branch join unifying two branch-local `box_leak_val` `&'static mut Int` allocations
   (`substLoan` + `toSymbolic`), and `'static` borrow/loan drops (`dropStaticMut`,
   `dropStaticLoanMut`, `clearStaticAbs`), returning `52`.
2. **`static_mutex_freeze_adequate`**: safe helper `make_static_mutex(x: Int) -> &'static Mutex<Int>`
   (`regions = []`, `0` backward closures, `boxLeakStaticExternOf` + demand-driven `freezeStatic`)
   and regionless `main` locking `&'static Mutex<Int>` twice via `'static ↦ '0` call coercion into
   `mutex_lock<'0>` / `guard_deref_mut` / `guard_deref` / `guard_drop`, returning `42`.
3. **`static_spawn_detached_adequate`**: leaking `atomic_new(0)` and `mutex_new(10)` into
   `&'static AtomicI32` and `&'static Mutex<Int>`, spawning a detached worker capturing
   `(&'static AtomicI32, &'static Mutex<Int>)` via `spawnDetachedStatic_sound`, polling the atomic
   flag until `1`, locking the `'static` mutex, and returning `42`.
4. **`static_poly_id_pair_swap_adequate`**: monomorphizing `idStaticGenDecl` and
   `pairSwapStaticGenDecl` (`Generic/SubstStatic.lean`) at borrow-bearing `'static` types
   `&'static Int` and `&'static mut Int` (`validStaticTySubstBool` by `decide`), mutating through
   the swapped `&'static mut Int` using the swapped `&'static Int`, and returning `42`.
5. **Negative borrow-checker tests (`by decide`)**: rejecting `'a ↦ 'static` lifetime escalation
   and ill-formed nested `'static` shapes (`&'0 mut (&'static Int)`, `&'static (&'0 Int)`,
   `Option<&'static mut Int>`, `regions = [staticRegion]`).
-/

namespace LeanDev.LLBC.StaticLifetimes

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.IrisWP
open LeanDev.LLBC.BoxLeakValLib
open LeanDev.LLBC.UnsafeCellLib hiding toLLBCTy_toSymbolicTy
open LeanDev.LLBC.MutexGuardLib
open LeanDev.LLBC.SpawnLib
open LeanDev.LLBCSharp.Generic
open LeanDev.UnsafeAutomation
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 1: `static_box_leak_mut_adequate` (`&'static mut Int`, `'0` Reborrow, `if/else` Join, Drops) -/

section BoxLeakMutStatic

private def AT_R   : TypedVar := Var.of "r" (.refMut 0 .int)
private def AT_RET : TypedVar := Var.of "ret" .unit

def addTenDecl : LLBC.FunDecl :=
  { name := "add_ten"
    regions := [0]
    params := [AT_R.decl]
    locals := []
    retVar := AT_RET
    retTy := .unit
    body := seq [
      (AT_R.toPlace.deref).assign_to (AT_R.toPlace.deref.copied.add (i 10)),
      AT_RET.assign_to u,
      ret
    ] }

private def BSL_B    : TypedVar := Var.of "b" .bool
private def BSL_BASE : TypedVar := Var.of "base" .int
private def BSL_Q    : TypedVar := Var.of "q" (.refMut LLBCSharp.staticRegion .int)
private def BSL_RET  : TypedVar := Var.of "ret" .int

/-- Symbolic `if/else` helper (`regions := []`) allocating two distinct branch-local
    `&'static mut Int` borrows via `box_leak_val`, unified at the join via pre-join
    `substLoan` + `toSymbolic`, then read and dropped via `dropStaticMut` + `dropStaticLoanMut` +
    `clearStaticAbs`. -/
def branchStaticLeakDecl : LLBC.FunDecl :=
  { name := "branch_static_leak"
    regions := []
    params := [BSL_B.decl, BSL_BASE.decl]
    locals := [BSL_Q.decl]
    retVar := BSL_RET
    retTy := .int
    body := seq [
      ifthen BSL_B.copied
        (call BSL_Q "box_leak_val" [BSL_BASE.copied])
        (call BSL_Q "box_leak_val" [i 0]),
      BSL_RET.assign_to BSL_Q.toPlace.deref.copied,
      ret
    ] }

private def SBLM_P   : TypedVar := Var.of "p" (.refMut LLBCSharp.staticRegion .int)
private def SBLM_R   : TypedVar := Var.of "r" (.refMut 0 .int)
private def SBLM_U   : TypedVar := Var.of "u" .unit
private def SBLM_RES : TypedVar := Var.of "res" .int
private def SBLM_C   : TypedVar := Var.of "c" .bool
private def SBLM_RET : TypedVar := Var.of "ret" .int

/-- Regionless `main` (`regions := []`): leaks `10` as `&'static mut Int` (`0` backward closures),
    mutates `*p := *p + 32` (`42`), reborrows `&mut *p` into `add_ten<'0>(&'0 mut Int)` (`52`),
    calls `branch_static_leak(true, *p)` (`52`), drops `'static` mutable borrows cleanly, asserts
    `52`, and returns `52`. -/
def staticBoxLeakMutMainDecl : LLBC.FunDecl :=
  { name := "static_box_leak_mut_main"
    regions := []
    params := []
    locals := [SBLM_P.decl, SBLM_R.decl, SBLM_U.decl, SBLM_RES.decl, SBLM_C.decl]
    retVar := SBLM_RET
    retTy := .int
    body := seq [
      call SBLM_P "box_leak_val" [i 10],
      (SBLM_P.toPlace.deref).assign_to (SBLM_P.toPlace.deref.copied.add (i 32)),
      SBLM_R.assign_to (SBLM_P.toPlace.deref.borrowed Mut),
      call SBLM_U "add_ten" [SBLM_R.moved],
      call SBLM_RES "branch_static_leak" [b true, SBLM_P.toPlace.deref.copied],
      SBLM_C.assign_to (SBLM_P.toPlace.deref.copied.eq (i 52)),
      assert_ SBLM_C.copied,
      SBLM_C.assign_to (SBLM_RES.copied.eq (i 52)),
      assert_ SBLM_C.copied,
      SBLM_RET.assign_to SBLM_RES.copied,
      ret
    ] }

def sblmExternFuns : List (ExternFunNested EmptyE) :=
  [ (boxLeakStaticExternOf (Eff := EmptyE) .int "box_leak_val").toNested ]

theorem sblmExternFuns_wf : ∀ ef ∈ sblmExternFuns, ef.WellFormed := by
  intro ef hef
  simp only [sblmExternFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
  subst hef
  exact boxLeakStaticExternOf_toNested_wellFormed .int rfl "box_leak_val"

def sblmExternFnEnv : LLBCSharp.FnEnv EmptyE :=
  LLBCSharp.buildFnEnv [("box_leak_val", (boxLeakStaticExternOf (Eff := EmptyE) .int "box_leak_val").fSem)]
    fun _ => none

def sblmSymProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg [addTenDecl, branchStaticLeakDecl, staticBoxLeakMutMainDecl] ++
    sblmExternFuns.map (·.toSymbolicStub)

#compile_llbc (eff := EmptyE)
  (fnEnv := sblmExternFnEnv)
  sblmSymProg
  (LLBCSharp.toSymbolicFunDecl addTenDecl)

#compile_llbc (eff := EmptyE)
  (fnEnv := sblmExternFnEnv)
  sblmSymProg
  (LLBCSharp.toSymbolicFunDecl branchStaticLeakDecl)

def sblmHelperFnEnv : LLBCSharp.FnEnv EmptyE :=
  LLBCSharp.buildFnEnv
    [ ("add_ten", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl addTenDecl) add_ten),
      ("branch_static_leak",
        LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl branchStaticLeakDecl) branch_static_leak) ]
    sblmExternFnEnv

#compile_llbc (eff := EmptyE)
  (fnEnv := sblmHelperFnEnv)
  sblmSymProg
  (LLBCSharp.toSymbolicFunDecl staticBoxLeakMutMainDecl)

def sblmLinkedProg : LinkedProgNested EmptyE :=
  { externFuns := sblmExternFuns
    safeFuns := [addTenDecl, branchStaticLeakDecl, staticBoxLeakMutMainDecl].map
      LLBCSharp.SafeFunDecl.ofDecl
    safeFnEnv := LLBCSharp.buildFnEnv
      [ ("add_ten", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl addTenDecl) add_ten),
        ("branch_static_leak",
          LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl branchStaticLeakDecl) branch_static_leak),
        ("static_box_leak_mut_main",
          LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl staticBoxLeakMutMainDecl)
            static_box_leak_mut_main) ]
      fun _ => none }

private theorem sblmLinkedProg_bc :
    ∀ fd ∈ sblmLinkedProg.safeFuns, ∃ f_sem, sblmLinkedProg.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested sblmLinkedProg.toSymbolicProg sblmLinkedProg.fnEnv
        fd.toSymbolicFunDecl f_sem := by
  intro fd hfd
  simp only [sblmLinkedProg, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    _root_.or_false] at hfd
  rcases hfd with rfl | rfl | rfl
  · exact ⟨_, rfl, .inl (by prove_borrow_checks add_ten_borrow_checks)⟩
  · exact ⟨_, rfl, .inl (by prove_borrow_checks branch_static_leak_borrow_checks)⟩
  · exact ⟨_, rfl, .inl (by prove_borrow_checks static_box_leak_mut_main_borrow_checks)⟩

private theorem wp_static_box_leak_mut_main {hlc : HasLC} {GF : BundledGFunctors}
    [_root_.Iris.InvGS_gen hlc GF] :
    ⊢@{IProp GF} wp (MagicSpecs.empty (hlc := hlc) (GF := GF)) ⊤
      (static_box_leak_mut_main ()) (fun r => iprop(⌜r = 52⌝)) := by
  unfold LeanDev.ITree.Iris.wp
  dsimp only [static_box_leak_mut_main, add_ten, branch_static_leak]
  itree_steps
  ipureintro; rfl

/-- Flagship 1: End-to-end Iris `.NotStuck` `PL` adequacy for `static_box_leak_mut_main`,
    verifying concrete return value `.val [.lit (.int 52)]`. -/
theorem static_box_leak_mut_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "static_box_leak_mut_main" [])
      (initPLProgRtState sblmLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 52)]) := by
  refine LLBC.pl_adequate_lit_of_linkedProgNested_wp
    (GF := LLBC.Iris.LLBCS) (lp := sblmLinkedProg)
    (by decide) sblmExternFuns_wf (by decide) sblmLinkedProg_bc
    (sig := staticBoxLeakMutMainDecl.sig) (.int 52) rfl rfl rfl
    (f_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl staticBoxLeakMutMainDecl)
      static_box_leak_mut_main)
    rfl (fun [_] _γt => ?_)
  imodintro
  iexists (fun _ => MagicSpecs.empty)
  isplitl []
  · ipureintro
    intro ef hef
    simp only [sblmLinkedProg, sblmExternFuns, List.mem_cons, List.not_mem_nil,
      _root_.or_false] at hef
    subst hef
    exact boxLeakStaticExternOf_externFnBodySoundNested_of_mem
      (fun _ => MagicSpecs.empty) .int rfl (by decide) (by simp [sblmLinkedProg, sblmExternFuns])
  · have hwrap :
        LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl staticBoxLeakMutMainDecl)
            static_box_leak_mut_main [] =
          ITree.bind (static_box_leak_mut_main ()).catchUnwind (fun
            | .inl r => .ret (.inl (.lit (.int r), []))
            | .inr () => .ret (.inr [])) :=
      wrapFnToSem_nil_int_eq rfl rfl HEq.rfl
    rw [hwrap]
    iapply (wp_bind_catchUnwind_lit_of_wp .int 52 MagicSpecs.empty ⊤ (static_box_leak_mut_main ())
      (fun _ => rfl))
    iapply (wp_static_box_leak_mut_main (hlc := .hasLC) (GF := LLBC.Iris.LLBCS))

end BoxLeakMutStatic

/-! ## Section 2: `static_mutex_freeze_adequate` (`make_static_mutex` + `freezeStatic` + `'static ↦ '0` Call Coercion) -/

section StaticMutexFreeze

private def MSM_X   : TypedVar := Var.of "x" .int
private def MSM_M   : TypedVar := Var.of "m" (.adt (mutexSpec .int))
private def MSM_P   : TypedVar := Var.of "p" (.refMut LLBCSharp.staticRegion (.adt (mutexSpec .int)))
private def MSM_RET : TypedVar := Var.of "ret" (.ref LLBCSharp.staticRegion (.adt (mutexSpec .int)))

/-- Safe regionless helper `make_static_mutex(x: Int) -> &'static Mutex<Int>` (`regions = []`,
    `0` backward closures): creates `mutex_new(x)`, leaks via `box_leak_mutex`, borrows `&*p`, and
    freezes via demand-driven `freezeStatic`. -/
def makeStaticMutexDecl : LLBC.FunDecl :=
  { name := "make_static_mutex"
    regions := []
    params := [MSM_X.decl]
    locals := [MSM_M.decl, MSM_P.decl]
    retVar := MSM_RET
    retTy := .ref LLBCSharp.staticRegion (.adt (mutexSpec .int))
    body := seq [
      call MSM_M "mutex_new" [MSM_X.copied],
      call MSM_P "box_leak_mutex" [MSM_M.moved],
      MSM_RET.assign_to (MSM_P.toPlace.deref.borrowed Shr),
      ret
    ] }

private def SMF_MS  : TypedVar := Var.of "ms" (.ref LLBCSharp.staticRegion (.adt (mutexSpec .int)))
private def SMF_G1  : TypedVar := Var.of "g1" (.adt (mutexGuardSpec 0 .int))
private def SMF_GM1 : TypedVar := Var.of "gm1" (.refMut 1 (.adt (mutexGuardSpec 0 .int)))
private def SMF_P1  : TypedVar := Var.of "p1" (.refMut 1 .int)
private def SMF_U1  : TypedVar := Var.of "u1" .unit
private def SMF_G2  : TypedVar := Var.of "g2" (.adt (mutexGuardSpec 0 .int))
private def SMF_GM2 : TypedVar := Var.of "gm2" (.refMut 1 (.adt (mutexGuardSpec 0 .int)))
private def SMF_P2  : TypedVar := Var.of "p2" (.refMut 1 .int)
private def SMF_GS2 : TypedVar := Var.of "gs2" (.ref 1 (.adt (mutexGuardSpec 0 .int)))
private def SMF_V2  : TypedVar := Var.of "v2" (.ref 1 .int)
private def SMF_RES : TypedVar := Var.of "res" .int
private def SMF_U2  : TypedVar := Var.of "u2" .unit
private def SMF_C   : TypedVar := Var.of "c" .bool
private def SMF_RET : TypedVar := Var.of "ret" .int

/-- Regionless `main` (`regions = []`): calls `make_static_mutex(10) -> &'static Mutex<Int>` and
    locks `ms` twice by passing `ms.copied` directly to `mutex_lock<'0>(&'0 Mutex<Int>)`
    (`'static ↦ '0` call-argument coercion!), accumulating `10 + 12 + 20 = 42`. -/
def staticMutexFreezeMainDecl : LLBC.FunDecl :=
  { name := "static_mutex_freeze_main"
    regions := []
    params := []
    locals := [SMF_MS.decl, SMF_G1.decl, SMF_GM1.decl, SMF_P1.decl, SMF_U1.decl,
      SMF_G2.decl, SMF_GM2.decl, SMF_P2.decl, SMF_GS2.decl, SMF_V2.decl,
      SMF_RES.decl, SMF_U2.decl, SMF_C.decl]
    retVar := SMF_RET
    retTy := .int
    body := seq [
      call SMF_MS "make_static_mutex" [i 10],
      call SMF_G1 "mutex_lock" [SMF_MS.copied],
      SMF_GM1.assign_to (SMF_G1.borrowed Mut),
      call SMF_P1 "guard_deref_mut" [SMF_GM1.moved],
      (SMF_P1.toPlace.deref).assign_to (SMF_P1.toPlace.deref.copied.add (i 12)),
      call SMF_U1 "guard_drop" [SMF_G1.moved],
      call SMF_G2 "mutex_lock" [SMF_MS.copied],
      SMF_GM2.assign_to (SMF_G2.borrowed Mut),
      call SMF_P2 "guard_deref_mut" [SMF_GM2.moved],
      (SMF_P2.toPlace.deref).assign_to (SMF_P2.toPlace.deref.copied.add (i 20)),
      SMF_GS2.assign_to (SMF_G2.borrowed Shr),
      call SMF_V2 "guard_deref" [SMF_GS2.moved],
      SMF_RES.assign_to SMF_V2.toPlace.deref.copied,
      call SMF_U2 "guard_drop" [SMF_G2.moved],
      SMF_C.assign_to (SMF_RES.copied.eq (i 42)),
      assert_ SMF_C.copied,
      SMF_RET.assign_to SMF_RES.copied,
      ret
    ] }

def smfExternFuns : List (ExternFunNested SpecE) :=
  (boxLeakStaticExternOf (Eff := SpecE) (.adt (mutexSpec .int)) "box_leak_mutex").toNested ::
    mgExternFuns

theorem smfExternFuns_wf : ∀ ef ∈ smfExternFuns, ef.WellFormed := by
  intro ef hef
  simp only [smfExternFuns, List.mem_cons] at hef
  rcases hef with rfl | hmg
  · exact boxLeakStaticExternOf_toNested_wellFormed (.adt (mutexSpec .int)) rfl "box_leak_mutex"
  · exact mgExternFuns_wf ef hmg

noncomputable def smfExternFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv (smfExternFuns.map fun ef => (ef.sig.name, ef.fSem)) fun _ => none

def smfSymProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg [makeStaticMutexDecl, staticMutexFreezeMainDecl] ++
    smfExternFuns.map (·.toSymbolicStub)

private theorem noUnwind_cast_itree_sl {α β : Type} {h : α = β} {P : β → Prop}
    {t : ITree (BaseE ⊕ₑ SpecE) α} (ht : ITree.NoUnwindWith (fun a => P (cast h a)) t) :
    ITree.NoUnwindWith P (cast (congrArg (ITree (BaseE ⊕ₑ SpecE)) h) t) := by
  subst h; exact ht

def slMutexNewIntFn : Int → ITree (BaseE ⊕ₑ SpecE) Nat :=
  mutex3NewFnOf .int "mutex_new"

theorem slMutexNewIntFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind slMutexNewIntFn := by
  intro x
  dsimp only [LLBCSharp.HasDeepNoUnwind.deepNoUnwind, slMutexNewIntFn, mutex3NewFnOf,
    mutex3NewCore, SpecE.call]
  apply noUnwind_cast_itree_sl (h := rfl)
  exact LLBCSharp.noUnwindWith_vis_inr _ fun _ => LLBCSharp.noUnwindWith_ret trivial

def slMutexLockIntFn :
    LLBCSharp.FnLean SpecE (mutexLockSigOf .int "mutex_lock").toSymbolicStub :=
  mutex3LockFnOf .int rfl "mutex_lock"

theorem slMutexLockIntFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind slMutexLockIntFn := by
  intro mid
  dsimp only [LLBCSharp.HasDeepNoUnwind.deepNoUnwind, slMutexLockIntFn, mutex3LockFnOf,
    mutex3LockCore, SpecE.call]
  apply noUnwind_cast_itree_sl (h := rfl)
  refine LLBCSharp.noUnwindWith_bind (P := fun _ => True) ?_ fun _ _ => ?_
  · exact LLBCSharp.noUnwindWith_vis_inr _ fun _ => LLBCSharp.noUnwindWith_ret trivial
  · exact LLBCSharp.noUnwindWith_vis_inr _ fun _ => LLBCSharp.noUnwindWith_ret trivial

def slGuardDerefIntFn :
    LLBCSharp.FnLean SpecE (guardDerefSigOf .int "guard_deref").toSymbolicStub :=
  guardDerefFnOf .int rfl "guard_deref"

theorem slGuardDerefIntFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind slGuardDerefIntFn := by
  intro mg
  dsimp only [LLBCSharp.HasDeepNoUnwind.deepNoUnwind, slGuardDerefIntFn, guardDerefFnOf,
    guardDerefCore, SpecE.call]
  apply noUnwind_cast_itree_sl (h := rfl)
  refine LLBCSharp.noUnwindWith_bind (P := fun _ => True) ?_ fun _ _ => LLBCSharp.noUnwindWith_ret trivial
  exact LLBCSharp.noUnwindWith_vis_inr _ fun _ => LLBCSharp.noUnwindWith_ret trivial

def slGuardDropIntFn :
    LLBCSharp.FnLean SpecE (guardDropSigOf .int "guard_drop").toSymbolicStub :=
  guardDropFnOf .int rfl "guard_drop"

theorem slGuardDropIntFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind slGuardDropIntFn := by
  intro mg
  dsimp only [LLBCSharp.HasDeepNoUnwind.deepNoUnwind, slGuardDropIntFn, guardDropFnOf,
    guardDropCore, SpecE.call]
  apply noUnwind_cast_itree_sl (h := rfl)
  refine LLBCSharp.noUnwindWith_bind (P := fun _ => True) ?_ fun _ _ => ?_
  · exact LLBCSharp.noUnwindWith_vis_inr _ fun _ => LLBCSharp.noUnwindWith_ret trivial
  · exact LLBCSharp.noUnwindWith_vis_inr _ fun _ => LLBCSharp.noUnwindWith_ret trivial

#compile_llbc (eff := SpecE)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("mutex_new", LLBCSharp.wrapFnToSem (mutexNewSigOf .int "mutex_new").toSymbolicStub slMutexNewIntFn),
      ("mutex_lock", LLBCSharp.wrapFnToSem _ slMutexLockIntFn),
      ("guard_deref", LLBCSharp.wrapFnToSem _ slGuardDerefIntFn),
      ("guard_drop", LLBCSharp.wrapFnToSem _ slGuardDropIntFn) ]
    smfExternFnEnv)
  smfSymProg
  (LLBCSharp.toSymbolicFunDecl makeStaticMutexDecl)

noncomputable def smfHelperFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [("make_static_mutex",
      LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl makeStaticMutexDecl) make_static_mutex)]
    smfExternFnEnv

#compile_llbc (eff := SpecE)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("make_static_mutex",
        LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl makeStaticMutexDecl) make_static_mutex),
      ("mutex_new", LLBCSharp.wrapFnToSem (mutexNewSigOf .int "mutex_new").toSymbolicStub slMutexNewIntFn),
      ("mutex_lock", LLBCSharp.wrapFnToSem _ slMutexLockIntFn),
      ("guard_deref", LLBCSharp.wrapFnToSem _ slGuardDerefIntFn),
      ("guard_drop", LLBCSharp.wrapFnToSem _ slGuardDropIntFn) ]
    smfExternFnEnv)
  smfSymProg
  (LLBCSharp.toSymbolicFunDecl staticMutexFreezeMainDecl)

noncomputable def smfLinkedProg : LinkedProgNested SpecE :=
  { externFuns := smfExternFuns
    safeFuns := [makeStaticMutexDecl, staticMutexFreezeMainDecl].map LLBCSharp.SafeFunDecl.ofDecl
    safeFnEnv := LLBCSharp.buildFnEnv
      [ ("make_static_mutex",
          LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl makeStaticMutexDecl) make_static_mutex),
        ("static_mutex_freeze_main",
          LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl staticMutexFreezeMainDecl)
            static_mutex_freeze_main) ]
      fun _ => none
    adtEnv := fun {_ _ _} => dynMutexGuardAdtEnv
    adtEnv_wf := fun {_ _ _} => dynMutexGuardAdtEnv_wf }

private theorem smfLinkedProg_bc :
    ∀ fd ∈ smfLinkedProg.safeFuns, ∃ f_sem, smfLinkedProg.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested smfLinkedProg.toSymbolicProg smfLinkedProg.fnEnv
        fd.toSymbolicFunDecl f_sem := by
  intro fd hfd
  simp only [smfLinkedProg, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    _root_.or_false] at hfd
  rcases hfd with rfl | rfl
  · exact ⟨_, rfl, .inl (by prove_borrow_checks make_static_mutex_borrow_checks)⟩
  · exact ⟨_, rfl, .inl (by prove_borrow_checks static_mutex_freeze_main_borrow_checks)⟩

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

local macro "sl_steps" : tactic =>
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

private theorem wp_static_mutex_freeze_main {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF] (γt : LLBC.ThreadId) :
    ⊢@{IProp GF} wp (mutexGuardAllMagicSpecs (hlc := hlc) (GF := GF) γt) ⊤
      (static_mutex_freeze_main ()) (fun r => iprop(⌜r = 42⌝)) := by
  let hm := mutexGuardMagicSpecsIn_self (hlc := hlc) (GF := GF) γt
  have hdt_lit : ∀ z : Int, LLBCSharp.DataValHasTy (.lit (.int z))
      (LLBCSharp.eraseTyData (toSymbolicTy .int)) := by
    intro z; simp [toSymbolicTy]; constructor
  ihave #Hdt10 : ⌜LLBCSharp.DataValHasTy (LLBCSharp.toDataVal (toSymbolicTy .int) (10 : Int))
      (LLBCSharp.eraseTyData (toSymbolicTy .int))⌝ $$ []
  · ipureintro; exact dataValHasTy_toDataVal_int 10
  ihave #Hdt22 : ⌜LLBCSharp.DataValHasTy (.lit (.int 22))
      (LLBCSharp.eraseTyData (toSymbolicTy .int))⌝ $$ []
  · ipureintro; exact hdt_lit 22
  ihave #Hdt42 : ⌜LLBCSharp.DataValHasTy (.lit (.int 42))
      (LLBCSharp.eraseTyData (toSymbolicTy .int))⌝ $$ []
  · ipureintro; exact hdt_lit 42
  unfold LeanDev.ITree.Iris.wp
  dsimp only [static_mutex_freeze_main, make_static_mutex, slMutexNewIntFn, mutex3NewFnOf,
    mutex3NewCore, SpecE.call]
  sl_steps
  wp_bind
  wp_apply (wp_mutex3_new_trigger hm .int (10 : Int)) $$ Hdt10
  iintro %mid ⟨Hmod, Hlf⟩
  sl_steps
  -- Lock #1
  wp_bind
  wp_apply (wp_mutex3_lock_enter_trigger hm .int mid (LLBCSharp.toDataVal (toSymbolicTy .int) (10 : Int))) $$ Hdt10 Hmod Hlf
  iintro %ze1 ⟨%hze1, Hlf1⟩
  have hhv_ze1 : LLBCSharp.toDataVal (toSymbolicTy .int)
      (dataToEraseTy (toSymbolicTy .int) ze1) = .lit (.int 10) := by
    rw [toDataVal_dataToEraseTy]; exact hze1
  sl_steps
  rw [hhv_ze1]
  wp_bind
  wp_apply (wp_mutexguard_new_trigger hm .int mid (.lit (.int 10)))
  iintro %p1 ⟨%hp1, Hmg1, Htok1⟩
  rcases p1 with ⟨mid1, mgid1⟩; dsimp only at hp1; rw [hp1]
  sl_steps
  wp_bind
  wp_apply (wp_guard_mut_enter_trigger hm .int mid mgid1 (.lit (.int 10))) $$ Hmg1
  iintro %z1 %hz1
  have hz1_val : dataToEraseTy (toSymbolicTy .int) z1 = (10 : Int) :=
    int_eq_of_toDataValD_eq hz1
  sl_steps
  rw [hz1_val]
  wp_bind
  wp_apply (wp_guard_mut_exit_trigger hm mid mgid1 (.lit (.int 22)))
  iintro %_ Hmg1'
  sl_steps
  wp_bind
  wp_apply (wp_guard_drop_call_trigger hm .int mid mgid1 (.lit (.int 22))) $$ Hmg1' Htok1
  iintro %zd1 %hzd1
  have hhv_zd1 : LLBCSharp.toDataVal (toSymbolicTy .int)
      (dataToEraseTy (toSymbolicTy .int) zd1) = .lit (.int 22) := by
    rw [toDataVal_dataToEraseTy]; exact hzd1
  sl_steps
  rw [hhv_zd1]
  wp_bind
  wp_apply (wp_mutex3_lock_exit_trigger hm .int mid (.lit (.int 22))) $$ Hdt22 Hlf1
  iintro %_ ⟨Hmod22, Hlf22⟩
  sl_steps
  -- Lock #2
  wp_bind
  wp_apply (wp_mutex3_lock_enter_trigger hm .int mid (.lit (.int 22))) $$ Hdt22 Hmod22 Hlf22
  iintro %ze2 ⟨%hze2, Hlf2⟩
  have hhv_ze2 : LLBCSharp.toDataVal (toSymbolicTy .int)
      (dataToEraseTy (toSymbolicTy .int) ze2) = .lit (.int 22) := by
    rw [toDataVal_dataToEraseTy]; exact hze2
  sl_steps
  rw [hhv_ze2]
  wp_bind
  wp_apply (wp_mutexguard_new_trigger hm .int mid (.lit (.int 22)))
  iintro %p2 ⟨%hp2, Hmg2, Htok2⟩
  rcases p2 with ⟨mid2, mgid2⟩; dsimp only at hp2; rw [hp2]
  sl_steps
  wp_bind
  wp_apply (wp_guard_mut_enter_trigger hm .int mid mgid2 (.lit (.int 22))) $$ Hmg2
  iintro %z2 %hz2
  have hz2_val : dataToEraseTy (toSymbolicTy .int) z2 = (22 : Int) :=
    int_eq_of_toDataValD_eq hz2
  sl_steps
  rw [hz2_val]
  wp_bind
  wp_apply (wp_guard_mut_exit_trigger hm mid mgid2 (.lit (.int 42)))
  iintro %_ Hmg2'
  sl_steps
  wp_bind
  wp_apply (wp_guard_deref_call_trigger hm .int mid mgid2 (.lit (.int 42))) $$ Hmg2'
  iintro %zd ⟨%hzd, Hmg2''⟩
  have hzd_val : dataToEraseTy (toSymbolicTy .int) zd = (42 : Int) :=
    int_eq_of_toDataValD_eq hzd
  sl_steps
  wp_bind
  wp_apply (wp_guard_drop_call_trigger hm .int mid mgid2 (.lit (.int 42))) $$ Hmg2'' Htok2
  iintro %zd2 %hzd2
  have hhv_zd2 : LLBCSharp.toDataVal (toSymbolicTy .int)
      (dataToEraseTy (toSymbolicTy .int) zd2) = .lit (.int 42) := by
    rw [UnsafeCellLib.toDataVal_dataToEraseTy]; exact hzd2
  sl_steps
  rw [hhv_zd2]
  wp_bind
  wp_apply (wp_mutex3_lock_exit_trigger hm .int mid (.lit (.int 42))) $$ Hdt42 Hlf2
  iintro %_ _
  rw [hzd_val]
  simp only [↓reduceIte]
  erw [wpWithAbort_ret]
  imodintro; ipureintro; trivial

/-- Flagship 2: End-to-end Iris `.NotStuck` `PL` adequacy for `static_mutex_freeze_main`,
    verifying concrete return value `.val [.lit (.int 42)]`. -/
theorem static_mutex_freeze_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "static_mutex_freeze_main" [])
      (initPLProgRtState smfLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) := by
  let hMG : Nonempty (MutexGuardGpreS MutexGuardS) := ⟨instMutexGuardGpreS_MutexGuardS⟩
  let instMG : MutexGuardGpreS MutexGuardS := chosenMutexGuardGpreS MutexGuardS hMG
  refine LLBC.pl_adequate_lit_of_linkedProgNested_wp
    (GF := MutexGuardS) (lp := smfLinkedProg)
    (by decide) smfExternFuns_wf (by decide) smfLinkedProg_bc
    (sig := staticMutexFreezeMainDecl.sig) (.int 42) rfl rfl rfl
    (f_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl staticMutexFreezeMainDecl)
      static_mutex_freeze_main)
    rfl (fun [_] γt => ?_)
  letI : MutexGuardGpreS MutexGuardS := instMG
  letI : LLBC.Iris.LLBCGS .hasLC MutexGuardS := lpNestedGS smfLinkedProg
  let MSpecs : LLBC.ThreadId → MagicSpecs MutexGuardS SpecE :=
    fun γt' => mutexGuardAllMagicSpecs (hlc := .hasLC) (GF := MutexGuardS) γt'
  have hadt : HasMutexGuardAdtEnv (hlc := .hasLC) (GF := MutexGuardS) smfLinkedProg.adtEnv := by
    change HasMutexGuardAdtEnv (hlc := .hasLC) (GF := MutexGuardS)
      (dynMutexGuardAdtEnv (hlc := .hasLC) (GF := MutexGuardS))
    rw [dynMutexGuardAdtEnv_eq hMG]
    exact mutexGuardAdtEnv_hasMutexGuardAdtEnv
  have hm : HasMutexGuardMagicSpecs (hlc := .hasLC) (GF := MutexGuardS) MSpecs :=
    hasMutexGuardMagicSpecs_self
  have hnd : (smfLinkedProg.allSigs.map (·.name)).Nodup := by decide
  imodintro
  iexists MSpecs
  isplitl []
  · ipureintro
    intro ef hef
    simp only [smfLinkedProg, smfExternFuns, mgExternFuns, List.mem_cons, List.not_mem_nil,
      _root_.or_false] at hef
    rcases hef with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact boxLeakStaticExternOf_externFnBodySoundNested_of_mem MSpecs (.adt (mutexSpec .int)) rfl
        hnd (by simp [smfLinkedProg, smfExternFuns])
    · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
        (by simp [smfLinkedProg, smfExternFuns, mgExternFuns]) ?_
      exact mutex3New_externFnBodySound hadt .int rfl rfl rfl hm
    · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
        (by simp [smfLinkedProg, smfExternFuns, mgExternFuns]) ?_
      exact mutex3IntoInner_externFnBodySound hadt .int rfl rfl hm
    · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
        (by simp [smfLinkedProg, smfExternFuns, mgExternFuns]) ?_
      exact mutex3Lock_externFnBodySound hadt .int rfl rfl hm
    · exact guardDerefMut_externFnBodySoundNested hadt .int rfl rfl rfl (fun _ => rfl) rfl hm
    · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
        (by simp [smfLinkedProg, smfExternFuns, mgExternFuns]) ?_
      exact guardDeref_externFnBodySound hadt .int rfl rfl rfl hm
    · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
        (by simp [smfLinkedProg, smfExternFuns, mgExternFuns]) ?_
      exact guardDrop_externFnBodySound hadt .int rfl rfl rfl hm
  · have hwrap :
        LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl staticMutexFreezeMainDecl)
            static_mutex_freeze_main [] =
          ITree.bind (static_mutex_freeze_main ()).catchUnwind (fun
            | .inl r => .ret (.inl (.lit (.int r), []))
            | .inr () => .ret (.inr [])) :=
      wrapFnToSem_nil_int_eq rfl rfl HEq.rfl
    rw [hwrap]
    iapply (wp_bind_catchUnwind_lit_of_wp .int 42 (MSpecs γt) ⊤ (static_mutex_freeze_main ())
      (fun _ => rfl))
    iapply (@wp_static_mutex_freeze_main .hasLC MutexGuardS (lpNestedGS smfLinkedProg) instMG γt)

end StaticMutexFreeze

/-! ## Section 3: `static_spawn_detached_adequate` (`&'static AtomicI32` + `&'static Mutex<Int>` + `spawnDetachedStatic_sound`) -/

section StaticSpawnDetached

class StaticSpawnAllGpreS (GF : BundledGFunctors) where
  toMutexGuard : MutexGuardGpreS GF
  toAtomic     : MutexLib.AtomicMutexGpreS GF
  toSpawn      : SpawnGpreS GF

def StaticSpawnS : BundledGFunctors :=
  extendLLBCS
    [ ⟨MutexGuardRdF⟩, ⟨MutexParkF⟩, ⟨Mutex3StateF⟩, ⟨MutexGuardStateF⟩, ⟨MutexGuardShrValF⟩,
      ⟨MutexLib.AtomicModelF⟩, ⟨MutexLib.MutexF⟩,
      ⟨JRegF⟩, ⟨ChanF⟩, ⟨PanicF⟩ ]

instance instLLBCBaseGpreS_StaticSpawnS : LLBC.Iris.LLBCBaseGpreS .hasLC StaticSpawnS :=
  instLLBCBaseGpreS_extendLLBCS _

instance instMutexGuardGpreS_StaticSpawnS : MutexGuardGpreS StaticSpawnS where
  mutexGuardRdElem     := ⟨⟨13, rfl⟩⟩
  mutexParkElem        := ⟨14, rfl⟩
  mutex3StateElem      := ⟨15, rfl⟩
  mutexGuardStateElem  := ⟨16, rfl⟩
  mutexGuardShrValElem := ⟨17, rfl⟩

instance instAtomicMutexGpreS_StaticSpawnS : MutexLib.AtomicMutexGpreS StaticSpawnS where
  atomicElem := ⟨18, rfl⟩
  mutexElem  := ⟨19, rfl⟩

instance instSpawnGpreS_StaticSpawnS : SpawnGpreS StaticSpawnS where
  jregElem  := ⟨20, rfl⟩
  chanElem  := ⟨21, rfl⟩
  panicElem := ⟨22, rfl⟩

instance instStaticSpawnAllGpreS_StaticSpawnS : StaticSpawnAllGpreS StaticSpawnS where
  toMutexGuard := inferInstance
  toAtomic     := inferInstance
  toSpawn      := inferInstance

@[instance_reducible]
noncomputable def chosenStaticSpawnAllGpreS (GF : BundledGFunctors)
    (h : Nonempty (StaticSpawnAllGpreS GF)) : StaticSpawnAllGpreS GF :=
  Classical.choice h

section StaticSpawnAdt

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]

def staticSpawnAdtEnv [MutexGuardGpreS GF] [MutexLib.AtomicMutexGpreS GF] :
    LLBC.Iris.SemAdtEnv hlc GF
  | s, args =>
    if h : s = MutexLib.atomicI32Spec then
      cast (congrArg (LLBC.Iris.SemAdtEntry hlc GF) h.symm) MutexLib.atomicSemAdtEntry
    else match args with
    | [(_, _I_T)] =>
      match s.typeArgs, s.regionArgs with
      | .cons τ .nil, [] =>
        if hτ : s = mutexSpec τ then
          cast (congrArg (LLBC.Iris.SemAdtEntry hlc GF) hτ.symm) (mutex3SemAdtEntry τ _I_T)
        else LLBC.Iris.SemAdtEntry.empty s
      | .cons τ .nil, [ρ] =>
        if hτ : s = mutexGuardSpec ρ τ then
          cast (congrArg (LLBC.Iris.SemAdtEntry hlc GF) hτ.symm) (mutexGuardSemAdtEntry ρ τ _I_T)
        else LLBC.Iris.SemAdtEntry.empty s
      | _, _ => LLBC.Iris.SemAdtEntry.empty s
    | _ => LLBC.Iris.SemAdtEntry.empty s

theorem staticSpawnAdtEnv_wf [MutexGuardGpreS GF] [MutexLib.AtomicMutexGpreS GF] :
    LLBC.Iris.WellFormedSemAdtEnv (staticSpawnAdtEnv (hlc := hlc) (GF := GF)) :=
  LLBC.Iris.WellFormedSemAdtEnv.ofEntries _

theorem staticSpawnAdtEnv_atomic [MutexGuardGpreS GF] [MutexLib.AtomicMutexGpreS GF] :
    LLBC.Iris.evalAdtSpecSem (staticSpawnAdtEnv (hlc := hlc) (GF := GF))
      MutexLib.atomicI32Spec = MutexLib.atomicSemAdtEntry := by
  rw [LLBC.Iris.evalAdtSpecSem_eq]
  dsimp only [staticSpawnAdtEnv]
  rw [dite_eq_left_of_eq_true (eq_true rfl)]
  exact cast_eq _ _

theorem staticSpawnAdtEnv_hasMutexGuardAdtEnv [MutexGuardGpreS GF] [MutexLib.AtomicMutexGpreS GF] :
    HasMutexGuardAdtEnv (staticSpawnAdtEnv (hlc := hlc) (GF := GF)) := by
  constructor
  · intro τ
    rw [LLBC.Iris.evalAdtSpecSem_eq]
    dsimp only [staticSpawnAdtEnv, LLBC.Iris.evalTyListSem]
    have hne : mutexSpec τ ≠ MutexLib.atomicI32Spec := by
      intro h; have hnm := congrArg LLBC.AdtSpec.name h
      change ("Mutex" : String) = "AtomicI32" at hnm
      exact absurd hnm (by decide)
    rw [dite_eq_right_of_eq_false (eq_false hne)]
    have hta : (mutexSpec τ).typeArgs = .cons τ .nil := rfl
    have hra : (mutexSpec τ).regionArgs = [] := rfl
    rw [hta, hra]; dsimp only [LLBC.Iris.evalTyListSem]
    rw [dite_eq_left_of_eq_true (eq_true rfl)]
    exact cast_eq _ _
  · intro ρ τ
    rw [LLBC.Iris.evalAdtSpecSem_eq]
    dsimp only [staticSpawnAdtEnv, LLBC.Iris.evalTyListSem]
    have hne : mutexGuardSpec ρ τ ≠ MutexLib.atomicI32Spec := by
      intro h; have hnm := congrArg LLBC.AdtSpec.name h
      change ("MutexGuard" : String) = "AtomicI32" at hnm
      exact absurd hnm (by decide)
    rw [dite_eq_right_of_eq_false (eq_false hne)]
    have hta : (mutexGuardSpec ρ τ).typeArgs = .cons τ .nil := rfl
    have hra : (mutexGuardSpec ρ τ).regionArgs = [ρ] := rfl
    rw [hta, hra]; dsimp only [LLBC.Iris.evalTyListSem]
    rw [dite_eq_left_of_eq_true (eq_true rfl)]
    exact cast_eq _ _

noncomputable def dynStaticSpawnAdtEnv : LLBC.Iris.SemAdtEnv hlc GF :=
  @dite _ (Nonempty (StaticSpawnAllGpreS GF)) (Classical.propDecidable _)
    (fun h =>
      let instAll := chosenStaticSpawnAllGpreS GF h
      @staticSpawnAdtEnv hlc GF _ instAll.toMutexGuard instAll.toAtomic)
    (fun _ => LLBC.Iris.SemAdtEnv.empty)

theorem dynStaticSpawnAdtEnv_wf :
    LLBC.Iris.WellFormedSemAdtEnv (dynStaticSpawnAdtEnv (hlc := hlc) (GF := GF)) := by
  unfold dynStaticSpawnAdtEnv
  by_cases h : Nonempty (StaticSpawnAllGpreS GF)
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    exact @staticSpawnAdtEnv_wf hlc GF _
      (chosenStaticSpawnAllGpreS GF h).toMutexGuard (chosenStaticSpawnAllGpreS GF h).toAtomic
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    exact LLBC.Iris.WellFormedSemAdtEnv.empty

theorem dynStaticSpawnAdtEnv_eq (h : Nonempty (StaticSpawnAllGpreS GF)) :
    let instAll := chosenStaticSpawnAllGpreS GF h
    letI : MutexGuardGpreS GF := instAll.toMutexGuard
    letI : MutexLib.AtomicMutexGpreS GF := instAll.toAtomic
    dynStaticSpawnAdtEnv (hlc := hlc) (GF := GF) = staticSpawnAdtEnv (hlc := hlc) (GF := GF) := by
  unfold dynStaticSpawnAdtEnv
  rw [dite_eq_left_of_eq_true (eq_true h)]

end StaticSpawnAdt

section StaticSpawnSpecs

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  [MutexGuardGpreS GF] [MutexLib.AtomicMutexGpreS GF] [SpawnGpreS GF]

def staticSpawnBaseSpecs [invGS : _root_.Iris.InvGS_gen hlc GF] :
    LLBC.ThreadId → String → MagicSpecs GF SpecE :=
  fun γt dom =>
    if dom = "mutex3" then mutex3MagicSpecs γt
    else if dom = "mutexguard" then MagicSpecs.ofHoare (E := SpecE) (mutexGuardMagicSpec γt)
    else if dom = "atomic" then MutexLib.atomicMagicSpecs
    else MagicSpecs.empty

@[reducible] def staticSpawnExtraSpecs [invGS : _root_.Iris.InvGS_gen hlc GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) :
    ThreadMagicSpecs GF SpecE → LLBC.ThreadId → String → MagicSpecs GF SpecE :=
  fun self _ dom =>
    if dom = "spawn" then spawnExtraSpecs fnEnv self
    else MagicSpecs.empty

noncomputable def staticSpawnMSpecs [invGS : _root_.Iris.InvGS_gen hlc GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) : ThreadMagicSpecs GF SpecE :=
  MagicSpecs.ofDomainsFix staticSpawnBaseSpecs (staticSpawnExtraSpecs fnEnv)

theorem staticSpawnMSpecs_hasMutexGuardMagicSpecs [invGS : _root_.Iris.InvGS_gen hlc GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) :
    HasMutexGuardMagicSpecs (staticSpawnMSpecs (hlc := hlc) (GF := GF) fnEnv) := by
  constructor
  · intro γt c M Ψ hc
    have h := ofDomainsFix_base_only staticSpawnBaseSpecs (staticSpawnExtraSpecs fnEnv) γt c M Ψ (by
      rw [hc]; dsimp only [staticSpawnExtraSpecs]
      simp only [show ¬ (("mutex3" : String) = "spawn") by decide, ↓reduceIte, MagicSpecs.empty_run]
      exact BI.entails_refl)
    simpa [staticSpawnMSpecs, staticSpawnBaseSpecs, hc] using h
  · intro γt c M Ψ hc
    have h := ofDomainsFix_base_only staticSpawnBaseSpecs (staticSpawnExtraSpecs fnEnv) γt c M Ψ (by
      rw [hc]; dsimp only [staticSpawnExtraSpecs]
      simp only [show ¬ (("mutexguard" : String) = "spawn") by decide, ↓reduceIte,
        MagicSpecs.empty_run]
      exact BI.entails_refl)
    simpa [staticSpawnMSpecs, staticSpawnBaseSpecs, hc,
      show ¬ (("mutexguard" : String) = "mutex3") by decide] using h

theorem staticSpawnMSpecs_mutexGuardMagicSpecsIn [invGS : _root_.Iris.InvGS_gen hlc GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId) :
    MutexGuardMagicSpecsIn γt (staticSpawnMSpecs (hlc := hlc) (GF := GF) fnEnv γt) := by
  constructor
  · intro c M Ψ hc
    have h := MagicSpecs.ofDomainsFix_base staticSpawnBaseSpecs (staticSpawnExtraSpecs fnEnv) γt c M Ψ
    dsimp only [staticSpawnBaseSpecs] at h
    rw [hc] at h; rw [staticSpawnMSpecs]
    simpa only [↓reduceIte] using h
  · intro c M Ψ hc
    have h := MagicSpecs.ofDomainsFix_base staticSpawnBaseSpecs (staticSpawnExtraSpecs fnEnv) γt c M Ψ
    dsimp only [staticSpawnBaseSpecs] at h
    rw [hc] at h; rw [staticSpawnMSpecs]
    simpa only [show ¬ (("mutexguard" : String) = "mutex3") by decide, ↓reduceIte] using h

theorem staticSpawnMSpecs_domain_atomic [invGS : _root_.Iris.InvGS_gen hlc GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF) (hc : c.domain = "atomic") :
    (staticSpawnMSpecs (hlc := hlc) (GF := GF) fnEnv γt).run c M Ψ ⊢
      MutexLib.atomicMagicSpecs.run c M Ψ := by
  have h := ofDomainsFix_base_only staticSpawnBaseSpecs (staticSpawnExtraSpecs fnEnv) γt c M Ψ (by
    rw [hc]; dsimp only [staticSpawnExtraSpecs]
    simp only [show ¬ (("atomic" : String) = "spawn") by decide, ↓reduceIte, MagicSpecs.empty_run]
    exact BI.entails_refl)
  simpa [staticSpawnMSpecs, staticSpawnBaseSpecs, hc,
    show ¬ (("atomic" : String) = "mutex3") by decide,
    show ¬ (("atomic" : String) = "mutexguard") by decide] using h

theorem staticSpawnMSpecs_atomicIn [invGS : _root_.Iris.InvGS_gen hlc GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF) (hc : c.domain = "atomic") :
    MutexLib.atomicMagicSpecs.run c M Ψ ⊢
      (staticSpawnMSpecs (hlc := hlc) (GF := GF) fnEnv γt).run c M Ψ := by
  have h := MagicSpecs.ofDomainsFix_base staticSpawnBaseSpecs (staticSpawnExtraSpecs fnEnv) γt c M Ψ
  dsimp only [staticSpawnBaseSpecs] at h
  rw [hc] at h; rw [staticSpawnMSpecs]
  simpa only [show ¬ (("atomic" : String) = "mutex3") by decide,
    show ¬ (("atomic" : String) = "mutexguard") by decide, ↓reduceIte] using h

theorem staticSpawnMSpecs_hasSpawnMagicSpecs [invGS : _root_.Iris.InvGS_gen hlc GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) :
    HasSpawnMagicSpecs fnEnv (staticSpawnMSpecs (hlc := hlc) (GF := GF) fnEnv) :=
  hasSpawnMagicSpecs_ofDomainsFix fnEnv staticSpawnBaseSpecs (staticSpawnExtraSpecs fnEnv)
    (fun _ => rfl) (fun _ _ => rfl)

end StaticSpawnSpecs

abbrev staticWorkerEnvTy : LLBC.Ty :=
  .pair (.ref LLBCSharp.staticRegion (.adt MutexLib.atomicI32Spec))
        (.ref LLBCSharp.staticRegion (.adt (mutexSpec .int)))

private def MSA_X   : TypedVar := Var.of "x" .int
private def MSA_A   : TypedVar := Var.of "a" (.adt MutexLib.atomicI32Spec)
private def MSA_PA  : TypedVar := Var.of "pa" (.refMut LLBCSharp.staticRegion (.adt MutexLib.atomicI32Spec))
private def MSA_RET : TypedVar := Var.of "ret" (.ref LLBCSharp.staticRegion (.adt MutexLib.atomicI32Spec))

/-- Safe regionless helper `make_static_atomic(x: Int) -> &'static AtomicI32`:
    creates `atomic_new(x)`, leaks via `box_leak_atomic`, borrows `&*pa`, and freezes via `freezeStatic`. -/
def makeStaticAtomicDecl : LLBC.FunDecl :=
  { name := "make_static_atomic"
    regions := []
    params := [MSA_X.decl]
    locals := [MSA_A.decl, MSA_PA.decl]
    retVar := MSA_RET
    retTy := .ref LLBCSharp.staticRegion (.adt MutexLib.atomicI32Spec)
    body := seq [
      call MSA_A "atomic_new" [MSA_X.copied],
      call MSA_PA "box_leak_atomic" [MSA_A.moved],
      MSA_RET.assign_to (MSA_PA.toPlace.deref.borrowed Shr),
      ret
    ] }

private def SDW_ENV : TypedVar := Var.of "env" staticWorkerEnvTy
private def SDW_RA  : TypedVar := Var.of "ra" (.ref LLBCSharp.staticRegion (.adt MutexLib.atomicI32Spec))
private def SDW_RM  : TypedVar := Var.of "rm" (.ref LLBCSharp.staticRegion (.adt (mutexSpec .int)))
private def SDW_G   : TypedVar := Var.of "g" (.adt (mutexGuardSpec 0 .int))
private def SDW_GM  : TypedVar := Var.of "gm" (.refMut 1 (.adt (mutexGuardSpec 0 .int)))
private def SDW_P   : TypedVar := Var.of "p" (.refMut 1 .int)
private def SDW_U1  : TypedVar := Var.of "u1" .unit
private def SDW_U2  : TypedVar := Var.of "u2" .unit
private def SDW_RET : TypedVar := Var.of "ret" .unit

/-- Detached worker (`regions = []`): captures `(&'static AtomicI32, &'static Mutex<Int>)`, locks
    the `'static` mutex, writes `42`, drops the guard, and stores `1` to the `'static` atomic flag. -/
def staticDetachedWorkerDecl : LLBC.FunDecl :=
  { name := "static_detached_worker"
    regions := []
    params := [SDW_ENV.decl]
    locals := [SDW_RA.decl, SDW_RM.decl, SDW_G.decl, SDW_GM.decl, SDW_P.decl, SDW_U1.decl, SDW_U2.decl]
    retVar := SDW_RET
    retTy := .unit
    body := seq [
      SDW_RA.assign_to (SDW_ENV.field Fst).copied,
      SDW_RM.assign_to (SDW_ENV.field Snd).copied,
      call SDW_G "mutex_lock" [SDW_RM.copied],
      SDW_GM.assign_to (SDW_G.borrowed Mut),
      call SDW_P "guard_deref_mut" [SDW_GM.moved],
      (SDW_P.toPlace.deref).assign_to (i 42),
      call SDW_U1 "guard_drop" [SDW_G.moved],
      call SDW_U2 "atomic_store" [SDW_RA.copied, i 1],
      SDW_RET.assign_to u,
      ret
    ] }

private def SSD_RA   : TypedVar := Var.of "ra" (.ref LLBCSharp.staticRegion (.adt MutexLib.atomicI32Spec))
private def SSD_RM   : TypedVar := Var.of "rm" (.ref LLBCSharp.staticRegion (.adt (mutexSpec .int)))
private def SSD_ENV  : TypedVar := Var.of "env" staticWorkerEnvTy
private def SSD_U0   : TypedVar := Var.of "u0" .unit
private def SSD_FLAG : TypedVar := Var.of "flag" .int
private def SSD_COND : TypedVar := Var.of "cond" .bool
private def SSD_G    : TypedVar := Var.of "g" (.adt (mutexGuardSpec 0 .int))
private def SSD_GS   : TypedVar := Var.of "gs" (.ref 1 (.adt (mutexGuardSpec 0 .int)))
private def SSD_V    : TypedVar := Var.of "v" (.ref 1 .int)
private def SSD_RES  : TypedVar := Var.of "res" .int
private def SSD_U1   : TypedVar := Var.of "u1" .unit
private def SSD_C    : TypedVar := Var.of "c" .bool
private def SSD_RET  : TypedVar := Var.of "ret" .int

/-- Regionless parent `main` (`regions = []`): leaks `&'static AtomicI32` (`0`) and
    `&'static Mutex<Int>` (`10`), spawns `static_detached_worker((ra, rm))`, polls `atomic_load(ra)`
    until `1`, locks `rm`, asserts `42`, and returns `42`. -/
def staticSpawnDetachedMainDecl : LLBC.FunDecl :=
  { name := "static_spawn_detached_main"
    regions := []
    params := []
    locals := [SSD_RA.decl, SSD_RM.decl, SSD_ENV.decl, SSD_U0.decl, SSD_FLAG.decl, SSD_COND.decl,
      SSD_G.decl, SSD_GS.decl, SSD_V.decl, SSD_RES.decl, SSD_U1.decl, SSD_C.decl]
    retVar := SSD_RET
    retTy := .int
    body := seq [
      call SSD_RA "make_static_atomic" [i 0],
      call SSD_RM "make_static_mutex" [i 10],
      SSD_ENV.assign_to (p SSD_RA.copied SSD_RM.copied),
      call SSD_U0 "spawn_detached_static_worker" [SSD_ENV.moved],
      looping (seq [
        call SSD_FLAG "atomic_load" [SSD_RA.copied],
        SSD_COND.assign_to (SSD_FLAG.copied.eq (i 1)),
        ifthen SSD_COND.copied
          (break_n 0)
          (continue_n 0)
      ]),
      call SSD_G "mutex_lock" [SSD_RM.copied],
      SSD_GS.assign_to (SSD_G.borrowed Shr),
      call SSD_V "guard_deref" [SSD_GS.moved],
      SSD_RES.assign_to SSD_V.toPlace.deref.copied,
      call SSD_U1 "guard_drop" [SSD_G.moved],
      SSD_C.assign_to (SSD_RES.copied.eq (i 42)),
      assert_ SSD_C.copied,
      SSD_RET.assign_to SSD_RES.copied,
      ret
    ] }

def spawnStaticWorkerExtern : ExternFun SpecE :=
  spawnDetachedExtern "static_detached_worker" staticWorkerEnvTy "spawn_detached_static_worker"

def ssdExternFuns : List (ExternFunNested SpecE) :=
  [ (boxLeakStaticExternOf (Eff := SpecE) (.adt MutexLib.atomicI32Spec) "box_leak_atomic").toNested,
    (boxLeakStaticExternOf (Eff := SpecE) (.adt (mutexSpec .int)) "box_leak_mutex").toNested,
    MutexLib.atomicNewExtern.toNested,
    MutexLib.atomicLoadExtern.toNested,
    MutexLib.atomicStoreExtern.toNested,
    spawnStaticWorkerExtern.toNested ] ++ mgExternFuns

theorem ssdExternFuns_wf : ∀ ef ∈ ssdExternFuns, ef.WellFormed := by
  intro ef hef
  simp only [ssdExternFuns, List.mem_append, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
  rcases hef with (rfl | rfl | rfl | rfl | rfl | rfl) | hmg
  · exact boxLeakStaticExternOf_toNested_wellFormed (.adt MutexLib.atomicI32Spec) rfl "box_leak_atomic"
  · exact boxLeakStaticExternOf_toNested_wellFormed (.adt (mutexSpec .int)) rfl "box_leak_mutex"
  · exact ExternFun.toNested_wellFormed
      (MutexLib.atomicExternFuns_wf _ (by simp [MutexLib.atomicExternFuns])) (by decide)
  · exact ExternFun.toNested_wellFormed
      (MutexLib.atomicExternFuns_wf _ (by simp [MutexLib.atomicExternFuns])) (by decide)
  · exact ExternFun.toNested_wellFormed
      (MutexLib.atomicExternFuns_wf _ (by simp [MutexLib.atomicExternFuns])) (by decide)
  · exact spawnDetachedStatic_toNested_wellFormed
      "static_detached_worker" staticWorkerEnvTy "spawn_detached_static_worker"
  · exact mgExternFuns_wf ef hmg

noncomputable def ssdExternFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv (ssdExternFuns.map fun ef => (ef.sig.name, ef.fSem)) fun _ => none

def ssdSymProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg
    [makeStaticAtomicDecl, makeStaticMutexDecl, staticDetachedWorkerDecl, staticSpawnDetachedMainDecl] ++
    ssdExternFuns.map (·.toSymbolicStub)

def ssdMutexNewIntFn : Int → ITree (BaseE ⊕ₑ SpecE) Nat :=
  mutex3NewFnOf .int "mutex_new"

theorem ssdMutexNewIntFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind ssdMutexNewIntFn := by
  intro x
  dsimp only [LLBCSharp.HasDeepNoUnwind.deepNoUnwind, ssdMutexNewIntFn, mutex3NewFnOf,
    mutex3NewCore, SpecE.call]
  refine (by
    have h : ∀ {α β : Type} (heq : α = β) (P : β → Prop) (t : ITree (BaseE ⊕ₑ SpecE) α),
        ITree.NoUnwindWith (fun a => P (cast heq a)) t →
        ITree.NoUnwindWith P (cast (congrArg (ITree (BaseE ⊕ₑ SpecE)) heq) t) := by
      intro _ _ heq _ _ ht; subst heq; exact ht
    apply h rfl
    exact LLBCSharp.noUnwindWith_vis_inr _ fun _ => LLBCSharp.noUnwindWith_ret trivial)

def ssdAtomicNewIntFn : Int → ITree (BaseE ⊕ₑ SpecE) Nat :=
  MutexLib.atomicNewFn

theorem ssdAtomicNewIntFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind ssdAtomicNewIntFn := by
  intro x
  dsimp only [LLBCSharp.HasDeepNoUnwind.deepNoUnwind, ssdAtomicNewIntFn, MutexLib.atomicNewFn, SpecE.call]
  exact LLBCSharp.noUnwindWith_vis_inr _ fun _ => LLBCSharp.noUnwindWith_ret trivial

def ssdAtomicLoadIntFn :
    LLBCSharp.FnLean SpecE MutexLib.atomicLoadSig.toSymbolicStub :=
  MutexLib.atomicLoadFn

theorem ssdAtomicLoadIntFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind ssdAtomicLoadIntFn := by
  intro aid
  dsimp only [LLBCSharp.HasDeepNoUnwind.deepNoUnwind, ssdAtomicLoadIntFn, MutexLib.atomicLoadFn, SpecE.call]
  exact LLBCSharp.noUnwindWith_vis_inr _ fun _ => LLBCSharp.noUnwindWith_ret trivial

def ssdAtomicStoreIntFn :
    LLBCSharp.FnLean SpecE MutexLib.atomicStoreSig.toSymbolicStub :=
  MutexLib.atomicStoreFn

theorem ssdAtomicStoreIntFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind ssdAtomicStoreIntFn := by
  intro x
  dsimp only [LLBCSharp.HasDeepNoUnwind.deepNoUnwind, ssdAtomicStoreIntFn, MutexLib.atomicStoreFn, SpecE.call]
  exact LLBCSharp.noUnwindWith_vis_inr _ fun _ => LLBCSharp.noUnwindWith_ret trivial

def ssdMutexLockIntFn :
    LLBCSharp.FnLean SpecE (mutexLockSigOf .int "mutex_lock").toSymbolicStub :=
  mutex3LockFnOf .int rfl "mutex_lock"

theorem ssdMutexLockIntFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind ssdMutexLockIntFn := by
  intro mid
  dsimp only [LLBCSharp.HasDeepNoUnwind.deepNoUnwind, ssdMutexLockIntFn, mutex3LockFnOf,
    mutex3LockCore, SpecE.call]
  have h : ∀ {α β : Type} (heq : α = β) (P : β → Prop) (t : ITree (BaseE ⊕ₑ SpecE) α),
      ITree.NoUnwindWith (fun a => P (cast heq a)) t →
      ITree.NoUnwindWith P (cast (congrArg (ITree (BaseE ⊕ₑ SpecE)) heq) t) := by
    intro _ _ heq _ _ ht; subst heq; exact ht
  apply h rfl
  refine LLBCSharp.noUnwindWith_bind (P := fun _ => True) ?_ fun _ _ => ?_
  · exact LLBCSharp.noUnwindWith_vis_inr _ fun _ => LLBCSharp.noUnwindWith_ret trivial
  · exact LLBCSharp.noUnwindWith_vis_inr _ fun _ => LLBCSharp.noUnwindWith_ret trivial

def ssdGuardDerefIntFn :
    LLBCSharp.FnLean SpecE (guardDerefSigOf .int "guard_deref").toSymbolicStub :=
  guardDerefFnOf .int rfl "guard_deref"

theorem ssdGuardDerefIntFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind ssdGuardDerefIntFn := by
  intro mg
  dsimp only [LLBCSharp.HasDeepNoUnwind.deepNoUnwind, ssdGuardDerefIntFn, guardDerefFnOf,
    guardDerefCore, SpecE.call]
  have h : ∀ {α β : Type} (heq : α = β) (P : β → Prop) (t : ITree (BaseE ⊕ₑ SpecE) α),
      ITree.NoUnwindWith (fun a => P (cast heq a)) t →
      ITree.NoUnwindWith P (cast (congrArg (ITree (BaseE ⊕ₑ SpecE)) heq) t) := by
    intro _ _ heq _ _ ht; subst heq; exact ht
  apply h rfl
  refine LLBCSharp.noUnwindWith_bind (P := fun _ => True) ?_ fun _ _ => LLBCSharp.noUnwindWith_ret trivial
  exact LLBCSharp.noUnwindWith_vis_inr _ fun _ => LLBCSharp.noUnwindWith_ret trivial

def ssdGuardDropIntFn :
    LLBCSharp.FnLean SpecE (guardDropSigOf .int "guard_drop").toSymbolicStub :=
  guardDropFnOf .int rfl "guard_drop"

theorem ssdGuardDropIntFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind ssdGuardDropIntFn := by
  intro mg
  dsimp only [LLBCSharp.HasDeepNoUnwind.deepNoUnwind, ssdGuardDropIntFn, guardDropFnOf,
    guardDropCore, SpecE.call]
  have h : ∀ {α β : Type} (heq : α = β) (P : β → Prop) (t : ITree (BaseE ⊕ₑ SpecE) α),
      ITree.NoUnwindWith (fun a => P (cast heq a)) t →
      ITree.NoUnwindWith P (cast (congrArg (ITree (BaseE ⊕ₑ SpecE)) heq) t) := by
    intro _ _ heq _ _ ht; subst heq; exact ht
  apply h rfl
  refine LLBCSharp.noUnwindWith_bind (P := fun _ => True) ?_ fun _ _ => ?_
  · exact LLBCSharp.noUnwindWith_vis_inr _ fun _ => LLBCSharp.noUnwindWith_ret trivial
  · exact LLBCSharp.noUnwindWith_vis_inr _ fun _ => LLBCSharp.noUnwindWith_ret trivial

#compile_llbc (eff := SpecE)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("atomic_new", LLBCSharp.wrapFnToSem MutexLib.atomicNewSig.toSymbolicStub ssdAtomicNewIntFn),
      ("atomic_load", LLBCSharp.wrapFnToSem _ ssdAtomicLoadIntFn),
      ("atomic_store", LLBCSharp.wrapFnToSem _ ssdAtomicStoreIntFn),
      ("mutex_new", LLBCSharp.wrapFnToSem (mutexNewSigOf .int "mutex_new").toSymbolicStub ssdMutexNewIntFn),
      ("mutex_lock", LLBCSharp.wrapFnToSem _ ssdMutexLockIntFn),
      ("guard_deref", LLBCSharp.wrapFnToSem _ ssdGuardDerefIntFn),
      ("guard_drop", LLBCSharp.wrapFnToSem _ ssdGuardDropIntFn) ]
    ssdExternFnEnv)
  ssdSymProg
  (LLBCSharp.toSymbolicFunDecl makeStaticAtomicDecl)

#compile_llbc (name := ssd_make_static_mutex) (eff := SpecE)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("atomic_new", LLBCSharp.wrapFnToSem MutexLib.atomicNewSig.toSymbolicStub ssdAtomicNewIntFn),
      ("atomic_load", LLBCSharp.wrapFnToSem _ ssdAtomicLoadIntFn),
      ("atomic_store", LLBCSharp.wrapFnToSem _ ssdAtomicStoreIntFn),
      ("mutex_new", LLBCSharp.wrapFnToSem (mutexNewSigOf .int "mutex_new").toSymbolicStub ssdMutexNewIntFn),
      ("mutex_lock", LLBCSharp.wrapFnToSem _ ssdMutexLockIntFn),
      ("guard_deref", LLBCSharp.wrapFnToSem _ ssdGuardDerefIntFn),
      ("guard_drop", LLBCSharp.wrapFnToSem _ ssdGuardDropIntFn) ]
    ssdExternFnEnv)
  ssdSymProg
  (LLBCSharp.toSymbolicFunDecl makeStaticMutexDecl)

#compile_llbc (eff := SpecE)
  (externMayUnwind := fun _ => false)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("atomic_new", LLBCSharp.wrapFnToSem MutexLib.atomicNewSig.toSymbolicStub ssdAtomicNewIntFn),
      ("atomic_load", LLBCSharp.wrapFnToSem _ ssdAtomicLoadIntFn),
      ("atomic_store", LLBCSharp.wrapFnToSem _ ssdAtomicStoreIntFn),
      ("mutex_new", LLBCSharp.wrapFnToSem (mutexNewSigOf .int "mutex_new").toSymbolicStub ssdMutexNewIntFn),
      ("mutex_lock", LLBCSharp.wrapFnToSem _ ssdMutexLockIntFn),
      ("guard_deref", LLBCSharp.wrapFnToSem _ ssdGuardDerefIntFn),
      ("guard_drop", LLBCSharp.wrapFnToSem _ ssdGuardDropIntFn) ]
    ssdExternFnEnv)
  ssdSymProg
  (LLBCSharp.toSymbolicFunDecl staticDetachedWorkerDecl)

noncomputable def ssdHelperFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [ ("make_static_atomic",
        LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl makeStaticAtomicDecl) make_static_atomic),
      ("make_static_mutex",
        LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl makeStaticMutexDecl) ssd_make_static_mutex),
      ("static_detached_worker",
        LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl staticDetachedWorkerDecl)
          static_detached_worker) ]
    ssdExternFnEnv

#compile_llbc (eff := SpecE)
  (externMayUnwind := fun _ => false)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("make_static_atomic",
        LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl makeStaticAtomicDecl) make_static_atomic),
      ("make_static_mutex",
        LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl makeStaticMutexDecl) ssd_make_static_mutex),
      ("static_detached_worker",
        LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl staticDetachedWorkerDecl)
          static_detached_worker),
      ("atomic_new", LLBCSharp.wrapFnToSem MutexLib.atomicNewSig.toSymbolicStub ssdAtomicNewIntFn),
      ("atomic_load", LLBCSharp.wrapFnToSem _ ssdAtomicLoadIntFn),
      ("atomic_store", LLBCSharp.wrapFnToSem _ ssdAtomicStoreIntFn),
      ("mutex_new", LLBCSharp.wrapFnToSem (mutexNewSigOf .int "mutex_new").toSymbolicStub ssdMutexNewIntFn),
      ("mutex_lock", LLBCSharp.wrapFnToSem _ ssdMutexLockIntFn),
      ("guard_deref", LLBCSharp.wrapFnToSem _ ssdGuardDerefIntFn),
      ("guard_drop", LLBCSharp.wrapFnToSem _ ssdGuardDropIntFn) ]
    ssdExternFnEnv)
  ssdSymProg
  (LLBCSharp.toSymbolicFunDecl staticSpawnDetachedMainDecl)

noncomputable def ssdLinkedProg : LinkedProgNested SpecE :=
  { externFuns := ssdExternFuns
    safeFuns := [makeStaticAtomicDecl, makeStaticMutexDecl, staticDetachedWorkerDecl,
      staticSpawnDetachedMainDecl].map LLBCSharp.SafeFunDecl.ofDecl
    safeFnEnv := LLBCSharp.buildFnEnv
      [ ("make_static_atomic",
          LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl makeStaticAtomicDecl) make_static_atomic),
        ("make_static_mutex",
          LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl makeStaticMutexDecl) ssd_make_static_mutex),
        ("static_detached_worker",
          LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl staticDetachedWorkerDecl)
            static_detached_worker),
        ("static_spawn_detached_main",
          LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl staticSpawnDetachedMainDecl)
            static_spawn_detached_main) ]
      fun _ => none
    adtEnv := fun {_ _ _} => dynStaticSpawnAdtEnv
    adtEnv_wf := fun {_ _ _} => dynStaticSpawnAdtEnv_wf }

private theorem ssdLinkedProg_bc :
    ∀ fd ∈ ssdLinkedProg.safeFuns, ∃ f_sem, ssdLinkedProg.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested ssdLinkedProg.toSymbolicProg ssdLinkedProg.fnEnv
        fd.toSymbolicFunDecl f_sem := by
  intro fd hfd
  simp only [ssdLinkedProg, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    _root_.or_false] at hfd
  rcases hfd with rfl | rfl | rfl | rfl
  · exact ⟨_, rfl, .inl (by prove_borrow_checks make_static_atomic_borrow_checks)⟩
  · exact ⟨_, rfl, .inl (by prove_borrow_checks ssd_make_static_mutex_borrow_checks)⟩
  · exact ⟨_, rfl, .inl (by prove_borrow_checks static_detached_worker_borrow_checks)⟩
  · exact ⟨_, rfl, .inl (by prove_borrow_checks static_spawn_detached_main_borrow_checks)⟩

def userStaticSpawnN : Namespace := nroot .@ "userStaticSpawn"

theorem userStaticSpawnN_disj_syncN : userStaticSpawnN ## LLBC.Iris.syncN :=
  ndot_ne_disjoint nroot (by decide)

theorem userStaticSpawnN_sub_diff_syncN :
    (↑userStaticSpawnN : CoPset) ⊆ ⊤ \ ↑LLBC.Iris.syncN := fun x hx =>
  _root_.Iris.Std.LawfulSet.mem_diff.mpr
    ⟨CoPset.subseteq_top _ hx, fun hs => userStaticSpawnN_disj_syncN x ⟨hx, hs⟩⟩

def ssdHandoffInv {GF : BundledGFunctors}
    [MutexGuardGpreS GF] [MutexLib.AtomicMutexGpreS GF] [SpawnGpreS GF]
    (aid mid γ_h : GName) : IProp GF := iprop%
  MutexLib.atomicModel aid 0 ∨
  (MutexLib.atomicModel aid 1 ∗
    ((mutex3Model mid (1 : _root_.Iris.Qp).half (.lit (.int 42), 0) ∗
      mutex3LockFlag mid (1 : _root_.Iris.Qp).half false) ∨
     panicTok γ_h))

private theorem wp_ssd_atomic_new_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF]
    [MutexGuardGpreS GF] [MutexLib.AtomicMutexGpreS GF] [SpawnGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId) {Φ_panic : IProp GF} (n : Int) :
    ⊢@{IProp GF}
      wpWith (staticSpawnMSpecs fnEnv γt) ⊤ Φ_panic
        (SpecE.call "atomic" "new" [.lit (.int n)] (.data (.adt "AtomicI32" .nat)))
        (fun aid : Nat => MutexLib.atomicModel aid n) := by
  dsimp only [SpecE.call]
  rw [wpWith_trigger_inr (E := SpecE)]
  iapply (staticSpawnMSpecs_atomicIn fnEnv γt _ ⊤ _ rfl)
  have h_lh :
      MutexLib.atomicLifeHoare (GF := GF)
        ⟨"atomic", "new", [.lit (.int n)], none, .data (.adt "AtomicI32" .nat)⟩ =
        { Idx := Unit, Pre := fun _ => iprop(True), Post := fun _ (aid : Nat) => MutexLib.atomicModel aid n } := rfl
  simp only [MutexLib.atomicMagicSpecs, MutexLib.atomicLifeSpecs, MagicSpecs.ofHoareAll,
    MagicSpecs.ofHoare, _root_.true_or, ↓reduceIte]
  erw [h_lh]
  imodintro
  iexists ()
  isplitl []; · ipureintro; trivial
  iintro %aid Haid; imodintro; iexact Haid

private theorem wp_ssd_atomic_store_release {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF]
    [MutexGuardGpreS GF] [MutexLib.AtomicMutexGpreS GF] [SpawnGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId) {Φ_panic : IProp GF}
    (aid mid γ_h : Nat) :
    ⊢@{IProp GF}
      _root_.Iris.inv userStaticSpawnN (ssdHandoffInv aid mid γ_h) -∗
      mutex3Model mid (1 : _root_.Iris.Qp).half (.lit (.int 42), 0) -∗
      mutex3LockFlag mid (1 : _root_.Iris.Qp).half false -∗
      wpWith (staticSpawnMSpecs fnEnv γt) ⊤ Φ_panic
        (SpecE.call "atomic" "store" [.adt "AtomicI32" (.nat aid), .lit (.int 1)] (.data .unit))
        (fun _ : Unit => iprop(True)) := by
  iintro #Hinv Hmod42 Hlf42
  dsimp only [SpecE.call]
  rw [wpWith_trigger_inr (E := SpecE)]
  iapply (staticSpawnMSpecs_atomicIn fnEnv γt _ ⊤ _ rfl)
  have hne_st : ¬ (("store" : String) = "new" ∨ "store" = "into_inner") := by decide
  have h_as :
      MutexLib.atomicAtomicSpec (GF := GF)
        ⟨"atomic", "store", [.adt "AtomicI32" (.nat aid), .lit (.int 1)], none, .data .unit⟩ =
        { Idx := Int, Pre := fun old => MutexLib.atomicModel aid old,
          Post := fun _ (_ : Unit) => MutexLib.atomicModel aid 1 } := rfl
  simp only [MutexLib.atomicMagicSpecs, MutexLib.atomicOpSpecs, MagicSpecs.ofAtomic,
    hne_st, ↓reduceIte]
  erw [h_as]
  imodintro
  imod (_root_.Iris.inv_acc userStaticSpawnN_sub_diff_syncN) $$ Hinv with ⟨Hbody, Hclose⟩
  iunfold ssdHandoffInv at Hbody
  icases Hbody with (Haid0 | ⟨Haid1, _⟩)
  · imod Haid0
    imod (_root_.Iris.fupd_mask_subseteq _root_.Iris.Std.LawfulSet.empty_subset) with Hback
    imodintro
    iexists (0 : Int)
    isplitl [Haid0]; · iexact Haid0
    iintro %_ Haid1'
    imod Hback
    imod Hclose $$ [Haid1' Hmod42 Hlf42]
    · iintro !>; iunfold ssdHandoffInv; iright
      isplitl [Haid1']; · iexact Haid1'
      ileft; iframe Hmod42 Hlf42
    imodintro; imodintro; ipureintro; trivial
  · imod Haid1
    imod (_root_.Iris.fupd_mask_subseteq _root_.Iris.Std.LawfulSet.empty_subset) with Hback
    imodintro
    iexists (1 : Int)
    isplitl [Haid1]; · iexact Haid1
    iintro %_ Haid1'
    imod Hback
    imod Hclose $$ [Haid1' Hmod42 Hlf42]
    · iintro !>; iunfold ssdHandoffInv; iright
      isplitl [Haid1']; · iexact Haid1'
      ileft; iframe Hmod42 Hlf42
    imodintro; imodintro; ipureintro; trivial

private theorem wp_ssd_atomic_load_acquire {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF]
    [MutexGuardGpreS GF] [MutexLib.AtomicMutexGpreS GF] [SpawnGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId) {Φ_panic : IProp GF}
    (aid mid γ_h : Nat) :
    ⊢@{IProp GF}
      _root_.Iris.inv userStaticSpawnN (ssdHandoffInv aid mid γ_h) -∗
      panicTok γ_h -∗
      wpWith (staticSpawnMSpecs fnEnv γt) ⊤ Φ_panic
        (SpecE.call "atomic" "load" [.adt "AtomicI32" (.nat aid)] (.data .int))
        (fun r : Int => iprop(
          (⌜r = 0⌝ ∗ panicTok γ_h) ∨
          (⌜r = 1⌝ ∗
            mutex3Model mid (1 : _root_.Iris.Qp).half (.lit (.int 42), 0) ∗
            mutex3LockFlag mid (1 : _root_.Iris.Qp).half false))) := by
  iintro #Hinv Htok
  dsimp only [SpecE.call]
  rw [wpWith_trigger_inr (E := SpecE)]
  iapply (staticSpawnMSpecs_atomicIn fnEnv γt _ ⊤ _ rfl)
  have hne_ld : ¬ (("load" : String) = "new" ∨ "load" = "into_inner") := by decide
  have h_al :
      MutexLib.atomicAtomicSpec (GF := GF)
        ⟨"atomic", "load", [.adt "AtomicI32" (.nat aid)], none, .data .int⟩ =
        { Idx := Int, Pre := fun n => MutexLib.atomicModel aid n,
          Post := fun n (r : Int) => iprop(⌜r = n⌝ ∗ MutexLib.atomicModel aid n) } := rfl
  simp only [MutexLib.atomicMagicSpecs, MutexLib.atomicOpSpecs, MagicSpecs.ofAtomic,
    hne_ld, ↓reduceIte]
  erw [h_al]
  imodintro
  imod (_root_.Iris.inv_acc userStaticSpawnN_sub_diff_syncN) $$ Hinv with ⟨Hbody, Hclose⟩
  iunfold ssdHandoffInv at Hbody
  icases Hbody with (Haid0 | ⟨Haid1, Hdisj⟩)
  · imod Haid0
    imod (_root_.Iris.fupd_mask_subseteq _root_.Iris.Std.LawfulSet.empty_subset) with Hback
    imodintro
    iexists (0 : Int)
    isplitl [Haid0]; · iexact Haid0
    iintro %r ⟨%hr, Haid0'⟩
    imod Hback
    imod Hclose $$ [Haid0']
    · iintro !>; iunfold ssdHandoffInv; ileft; iexact Haid0'
    imodintro; imodintro; ileft
    isplitl []; · ipureintro; exact hr
    iexact Htok
  · imod Haid1
    icases Hdisj with (⟨Hmod42, Hlf42⟩ | Htok2)
    · imod Hmod42; imod Hlf42
      imod (_root_.Iris.fupd_mask_subseteq _root_.Iris.Std.LawfulSet.empty_subset) with Hback
      imodintro
      iexists (1 : Int)
      isplitl [Haid1]; · iexact Haid1
      iintro %r ⟨%hr, Haid1'⟩
      imod Hback
      imod Hclose $$ [Haid1' Htok]
      · iintro !>; iunfold ssdHandoffInv; iright
        isplitl [Haid1']; · iexact Haid1'
        iright; iexact Htok
      imodintro; imodintro; iright
      isplitl []; · ipureintro; exact hr
      iframe Hmod42 Hlf42
    · imod Htok2
      icases panicTok_excl $$ Htok Htok2 with %hbad
      cases hbad

private theorem wp_ssd_spawn_detached {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF]
    [MutexGuardGpreS GF] [MutexLib.AtomicMutexGpreS GF] [SpawnGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId) {Φ_panic : IProp GF}
    (cbName : LLBC.FunName) (cb_sem : LLBCSharp.FnSem SpecE) (hv_env : LLBC.DataVal)
    (hcb : fnEnv cbName = some cb_sem) :
    ⊢@{IProp GF}
      (∀ γt_child : LLBC.ThreadId,
        ▷ wpWith (staticSpawnMSpecs fnEnv γt_child) ⊤ iprop(True)
            (cb_sem [hv_env]) (fun _ => iprop(True))) -∗
      wpWith (staticSpawnMSpecs fnEnv γt) ⊤ Φ_panic
        (SpecE.call "spawn" "detached" [.adt cbName .unit, hv_env] (.data .unit))
        (fun _ : Unit => iprop(True)) := by
  iintro Hchild
  dsimp only [SpecE.call]
  rw [wpWith_trigger_inr (E := SpecE), staticSpawnMSpecs]
  iapply (MagicSpecs.ofDomainsFix_extra staticSpawnBaseSpecs (staticSpawnExtraSpecs fnEnv) γt)
  dsimp only [staticSpawnExtraSpecs]
  simp only [↓reduceIte, spawnExtraSpecs, magicSpecsOfCont, spawnContTbl]
  rw [condContSpec_run]
  simp only [↓reduceIte]
  rw [optContSpec_run, hcb]
  dsimp only [spawnDetachedContSpec]
  imodintro
  isplitl [Hchild]; · iexact Hchild
  · ipureintro; trivial

private theorem wp_static_detached_worker {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    [MutexGuardGpreS GF] [MutexLib.AtomicMutexGpreS GF] [SpawnGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (aid mid γ_h : Nat) :
    ⊢@{IProp GF}
      _root_.Iris.inv userStaticSpawnN (ssdHandoffInv aid mid γ_h) -∗
      mutex3Model mid (1 : _root_.Iris.Qp).half (LLBCSharp.toDataVal (toSymbolicTy .int) (10 : Int), 0) -∗
      mutex3LockFlag mid (1 : _root_.Iris.Qp).half false -∗
      wpWith (staticSpawnMSpecs fnEnv γt) ⊤ iprop(True)
        (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl staticDetachedWorkerDecl)
          static_detached_worker
          [.pair (.adt "AtomicI32" (.nat aid)) (.adt "Mutex" (.nat mid))])
        (fun _ => iprop(True)) := by
  let hm := staticSpawnMSpecs_mutexGuardMagicSpecsIn (hlc := hlc) (GF := GF) fnEnv γt
  have hdt_lit : ∀ z : Int, LLBCSharp.DataValHasTy (.lit (.int z))
      (LLBCSharp.eraseTyData (toSymbolicTy .int)) := by
    intro z; simp [toSymbolicTy]; constructor
  ihave #Hdt10 : ⌜LLBCSharp.DataValHasTy (LLBCSharp.toDataVal (toSymbolicTy .int) (10 : Int))
      (LLBCSharp.eraseTyData (toSymbolicTy .int))⌝ $$ []
  · ipureintro; exact dataValHasTy_toDataVal_int 10
  ihave #Hdt42 : ⌜LLBCSharp.DataValHasTy (.lit (.int 42))
      (LLBCSharp.eraseTyData (toSymbolicTy .int))⌝ $$ []
  · ipureintro; exact hdt_lit 42
  iintro #Hinv Hmod10 Hlf10
  have hsem :
      LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl staticDetachedWorkerDecl)
        static_detached_worker
        [.pair (.adt "AtomicI32" (.nat aid)) (.adt "Mutex" (.nat mid))] =
      ITree.bind (static_detached_worker (aid, mid)).catchUnwind (fun
        | .inl () => ITree.ret (.inl (LLBCSharp.DataVal.unit, []))
        | .inr () => ITree.ret (.inr [])) := by
    dsimp only [LLBCSharp.wrapFnToSem]
    have harg_tup : LLBCSharp.ofDataTuple
        (List.map Prod.snd (LLBCSharp.toSymbolicFunDecl staticDetachedWorkerDecl).params)
        [.pair (.adt "AtomicI32" (.nat aid)) (.adt "Mutex" (.nat mid))] =
        some (aid, mid) := rfl
    have hmut_f : (LLBCSharp.toSymbolicFunDecl staticDetachedWorkerDecl).hasNonStaticMutSignature = Bool.false := rfl
    rw [harg_tup, hmut_f]
    simp only [Bool.false_eq_true, ↓reduceIte]
    congr 1
    funext s
    cases s with
    | inl u => cases u; rfl
    | inr u => cases u; rfl
  rw [hsem, wpWith_bind_eq, wpWith_catchUnwind_eq]
  dsimp only [static_detached_worker]
  itree_steps
  wp_bind
  wp_apply (wp_mutex3_lock_enter_trigger hm .int mid
    (LLBCSharp.toDataVal (toSymbolicTy .int) (10 : Int))) $$ Hdt10 Hmod10 Hlf10
  iintro %ze ⟨%hze, Hlf⟩
  have hhv_ze : LLBCSharp.toDataVal (toSymbolicTy .int)
      (dataToEraseTy (toSymbolicTy .int) ze) = .lit (.int 10) := by
    rw [toDataVal_dataToEraseTy]; exact hze
  itree_steps
  rw [hhv_ze]
  wp_bind
  wp_apply (wp_mutexguard_new_trigger hm .int mid (.lit (.int 10)))
  iintro %pg ⟨%hpg, Hmg, Htok⟩
  rcases pg with ⟨mid1, mgid1⟩; dsimp only at hpg; rw [hpg]
  itree_steps
  wp_bind
  wp_apply (wp_guard_mut_enter_trigger hm .int mid mgid1 (.lit (.int 10))) $$ Hmg
  iintro %_ _
  itree_steps
  wp_bind
  wp_apply (wp_guard_mut_exit_trigger hm mid mgid1 (.lit (.int 42)))
  iintro %_ Hmg'
  itree_steps
  wp_bind
  wp_apply (wp_guard_drop_call_trigger hm .int mid mgid1 (.lit (.int 42))) $$ Hmg' Htok
  iintro %zd ⟨%hzd⟩
  have hhv_zd : LLBCSharp.toDataVal (toSymbolicTy .int)
      (dataToEraseTy (toSymbolicTy .int) zd) = .lit (.int 42) := by
    rw [toDataVal_dataToEraseTy]; exact hzd
  itree_steps
  rw [hhv_zd]
  wp_bind
  wp_apply (wp_mutex3_lock_exit_trigger hm .int mid (.lit (.int 42))) $$ Hdt42 Hlf
  iintro %_ ⟨Hmod42, Hlf42⟩
  itree_steps
  wp_bind
  wp_apply (wp_ssd_atomic_store_release fnEnv γt aid mid γ_h) $$ Hinv Hmod42 Hlf42

private theorem wp_static_spawn_detached_main {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    [MutexGuardGpreS GF] [MutexLib.AtomicMutexGpreS GF] [SpawnGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE)
    (hworker : fnEnv "static_detached_worker" =
      some (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl staticDetachedWorkerDecl)
        static_detached_worker))
    (γt : LLBC.ThreadId) :
    ⊢@{IProp GF}
      wp (staticSpawnMSpecs fnEnv γt) ⊤
        (static_spawn_detached_main ()) (fun r => iprop(⌜r = 42⌝)) := by
  let hm := staticSpawnMSpecs_mutexGuardMagicSpecsIn (hlc := hlc) (GF := GF) fnEnv γt
  have hdt_lit : ∀ z : Int, LLBCSharp.DataValHasTy (.lit (.int z))
      (LLBCSharp.eraseTyData (toSymbolicTy .int)) := by
    intro z; simp [toSymbolicTy]; constructor
  ihave #Hdt10 : ⌜LLBCSharp.DataValHasTy (LLBCSharp.toDataVal (toSymbolicTy .int) (10 : Int))
      (LLBCSharp.eraseTyData (toSymbolicTy .int))⌝ $$ []
  · ipureintro; exact dataValHasTy_toDataVal_int 10
  ihave #Hdt42 : ⌜LLBCSharp.DataValHasTy (.lit (.int 42))
      (LLBCSharp.eraseTyData (toSymbolicTy .int))⌝ $$ []
  · ipureintro; exact hdt_lit 42
  unfold LeanDev.ITree.Iris.wp
  dsimp only [static_spawn_detached_main, make_static_atomic, ssd_make_static_mutex,
    ssdAtomicNewIntFn, MutexLib.atomicNewFn, ssdMutexNewIntFn, mutex3NewFnOf, mutex3NewCore,
    SpecE.call]
  itree_steps
  wp_bind
  wp_apply (wp_ssd_atomic_new_trigger fnEnv γt 0)
  iintro %aid Haid0
  itree_steps
  wp_bind
  wp_apply (wp_mutex3_new_trigger hm .int (10 : Int)) $$ Hdt10
  iintro %mid ⟨Hmod10, Hlf10⟩
  iclear Hdt10
  itree_steps
  wp_bind
  iapply fupd_wpWith
  imod (panicTok_alloc (GF := GF)) with ⟨%γ_h, Htok_h⟩
  imod (_root_.Iris.inv_alloc userStaticSpawnN ⊤ (ssdHandoffInv aid mid γ_h)) $$ [Haid0] with #Hinv
  · iintro !>; iunfold ssdHandoffInv; ileft; iexact Haid0
  imodintro
  wp_apply (wp_ssd_spawn_detached fnEnv γt "static_detached_worker"
    (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl staticDetachedWorkerDecl)
      static_detached_worker)
    (.pair (.adt "AtomicI32" (.nat aid)) (.adt "Mutex" (.nat mid))) hworker) $$ [Hmod10 Hlf10]
  · iintro %γt_child !>
    iapply (wp_static_detached_worker fnEnv γt_child aid mid γ_h) $$ Hinv Hmod10 Hlf10
  iintro %_ _
  itree_steps
  -- Polling loop (`while atomic_load(ra) != 1 { continue }`)
  wp_bind
  iapply (wpWith_loop_invariant
    (fun a => iprop(⌜a.1 = aid ∧ a.2.1 = mid⌝ ∗ panicTok γ_h)) _ _ _
    (MSpecs := staticSpawnMSpecs fnEnv γt) (M := ⊤) (Φ_panic := iprop(False)))
  · iintro !> %a ⟨%⟨ha_aid, ha_mid⟩, Htok⟩
    rw [wpWith_later]; imodintro; inext
    wp_bind
    rw [ha_aid]
    wp_apply (wp_ssd_atomic_load_acquire fnEnv γt aid mid γ_h) $$ Hinv Htok
    iintro %r (⟨%hr0, Htok'⟩ | ⟨%hr1, Hmod42, Hlf42⟩)
    · subst hr0
      simp only [show ¬ ((0 : Int) = 1) by decide, ↓reduceIte]
      rw [wpWith_ret]; imodintro; inext
      isplitl []
      · ipureintro; exact ⟨rfl, ha_mid⟩
      · iexact Htok'
    · subst hr1
      simp only [↓reduceIte]
      rw [wpWith_ret]; imodintro
      dsimp only
      rw [ha_mid]
      -- Post-loop: lock `rm`, read `42`, drop guard, return `42`
      itree_steps
      wp_bind
      wp_apply (wp_mutex3_lock_enter_trigger hm .int mid (.lit (.int 42))) $$ Hdt42 Hmod42 Hlf42
      iintro %ze ⟨%hze, Hlf⟩
      have hhv_ze : LLBCSharp.toDataVal (toSymbolicTy .int)
          (dataToEraseTy (toSymbolicTy .int) ze) = .lit (.int 42) := by
        rw [toDataVal_dataToEraseTy]; exact hze
      itree_steps
      rw [hhv_ze]
      wp_bind
      wp_apply (wp_mutexguard_new_trigger hm .int mid (.lit (.int 42)))
      iintro %pg ⟨%hpg, Hmg, Htok_g⟩
      rcases pg with ⟨mid1, mgid1⟩; dsimp only at hpg; rw [hpg]
      itree_steps
      wp_bind
      wp_apply (wp_guard_deref_call_trigger hm .int mid mgid1 (.lit (.int 42))) $$ Hmg
      iintro %zd ⟨%hzd, Hmg'⟩
      have hzd_val : dataToEraseTy (toSymbolicTy .int) zd = (42 : Int) :=
        int_eq_of_toDataValD_eq hzd
      itree_steps
      wp_bind
      wp_apply (wp_guard_drop_call_trigger hm .int mid mgid1 (.lit (.int 42))) $$ Hmg' Htok_g
      iintro %zd2 %hzd2
      have hhv_zd2 : LLBCSharp.toDataVal (toSymbolicTy .int)
          (dataToEraseTy (toSymbolicTy .int) zd2) = .lit (.int 42) := by
        rw [toDataVal_dataToEraseTy]; exact hzd2
      itree_steps
      rw [hhv_zd2]
      wp_bind
      wp_apply (wp_mutex3_lock_exit_trigger hm .int mid (.lit (.int 42))) $$ Hdt42 Hlf
      iintro %_ _
      rw [hzd_val]
      simp only [↓reduceIte]
      itree_steps
      ipureintro; trivial
  · isplitl []; · ipureintro; exact ⟨rfl, rfl⟩
    iexact Htok_h

/-- Flagship 3: End-to-end Iris `.NotStuck` `PL` adequacy for `static_spawn_detached_main`,
    verifying concurrent `'static` detached worker handoff and return value `.val [.lit (.int 42)]`. -/
theorem static_spawn_detached_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "static_spawn_detached_main" [])
      (initPLProgRtState ssdLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) := by
  let hAll : Nonempty (StaticSpawnAllGpreS StaticSpawnS) := ⟨instStaticSpawnAllGpreS_StaticSpawnS⟩
  let instAll : StaticSpawnAllGpreS StaticSpawnS := chosenStaticSpawnAllGpreS StaticSpawnS hAll
  refine LLBC.pl_adequate_lit_of_linkedProgNested_wp
    (GF := StaticSpawnS) (lp := ssdLinkedProg)
    (by decide) ssdExternFuns_wf (by decide) ssdLinkedProg_bc
    (sig := staticSpawnDetachedMainDecl.sig) (.int 42) rfl rfl rfl
    (f_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl staticSpawnDetachedMainDecl)
      static_spawn_detached_main)
    rfl (fun [_] γt => ?_)
  letI : MutexGuardGpreS StaticSpawnS := instAll.toMutexGuard
  letI : MutexLib.AtomicMutexGpreS StaticSpawnS := instAll.toAtomic
  letI : SpawnGpreS StaticSpawnS := instAll.toSpawn
  letI : LLBC.Iris.LLBCGS .hasLC StaticSpawnS := lpNestedGS ssdLinkedProg
  let MSpecs : LLBC.ThreadId → MagicSpecs StaticSpawnS SpecE :=
    fun γt' => staticSpawnMSpecs (hlc := .hasLC) (GF := StaticSpawnS) ssdLinkedProg.fnEnv γt'
  have hadt_mg : HasMutexGuardAdtEnv (hlc := .hasLC) (GF := StaticSpawnS) ssdLinkedProg.adtEnv := by
    change HasMutexGuardAdtEnv (hlc := .hasLC) (GF := StaticSpawnS)
      (dynStaticSpawnAdtEnv (hlc := .hasLC) (GF := StaticSpawnS))
    rw [dynStaticSpawnAdtEnv_eq hAll]
    exact staticSpawnAdtEnv_hasMutexGuardAdtEnv
  have hadt_atomic :
      LLBC.Iris.evalAdtSpecSem (ssdLinkedProg.adtEnv (hlc := .hasLC) (GF := StaticSpawnS))
        MutexLib.atomicI32Spec = MutexLib.atomicSemAdtEntry := by
    change LLBC.Iris.evalAdtSpecSem (dynStaticSpawnAdtEnv (hlc := .hasLC) (GF := StaticSpawnS))
      MutexLib.atomicI32Spec = MutexLib.atomicSemAdtEntry
    rw [dynStaticSpawnAdtEnv_eq hAll]
    exact staticSpawnAdtEnv_atomic
  have hm : HasMutexGuardMagicSpecs (hlc := .hasLC) (GF := StaticSpawnS) MSpecs :=
    staticSpawnMSpecs_hasMutexGuardMagicSpecs ssdLinkedProg.fnEnv
  have hspawn : HasSpawnMagicSpecs ssdLinkedProg.fnEnv MSpecs :=
    staticSpawnMSpecs_hasSpawnMagicSpecs ssdLinkedProg.fnEnv
  have hnd : (ssdLinkedProg.allSigs.map (·.name)).Nodup := by decide
  imodintro
  iexists MSpecs
  isplitl []
  · ipureintro
    intro ef hef
    simp only [ssdLinkedProg, ssdExternFuns, mgExternFuns, List.mem_append, List.mem_cons,
      List.not_mem_nil, _root_.or_false] at hef
    rcases hef with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact boxLeakStaticExternOf_externFnBodySoundNested_of_mem MSpecs
        (.adt MutexLib.atomicI32Spec) rfl hnd (by simp [ssdLinkedProg, ssdExternFuns])
    · exact boxLeakStaticExternOf_externFnBodySoundNested_of_mem MSpecs
        (.adt (mutexSpec .int)) rfl hnd (by simp [ssdLinkedProg, ssdExternFuns])
    · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
        (by simp [ssdLinkedProg, ssdExternFuns]) ?_
      exact MutexLib.atomicNew_sound hadt_atomic rfl (fun γt' c M Ψ hc =>
        staticSpawnMSpecs_domain_atomic ssdLinkedProg.fnEnv γt' c M Ψ hc)
    · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
        (by simp [ssdLinkedProg, ssdExternFuns]) ?_
      exact MutexLib.atomicLoad_sound hadt_atomic rfl (fun γt' c M Ψ hc =>
        staticSpawnMSpecs_domain_atomic ssdLinkedProg.fnEnv γt' c M Ψ hc)
    · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
        (by simp [ssdLinkedProg, ssdExternFuns]) ?_
      exact MutexLib.atomicStore_sound hadt_atomic rfl (fun γt' c M Ψ hc =>
        staticSpawnMSpecs_domain_atomic ssdLinkedProg.fnEnv γt' c M Ψ hc)
    · exact spawnDetachedStatic_sound MSpecs (lp := ssdLinkedProg)
        (cbName := "static_detached_worker")
        (cb_fd := LLBCSharp.toSymbolicFunDecl staticDetachedWorkerDecl)
        (cb_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl staticDetachedWorkerDecl)
          static_detached_worker)
        rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) hspawn
    · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
        (by simp [ssdLinkedProg, ssdExternFuns, mgExternFuns]) ?_
      exact mutex3New_externFnBodySound hadt_mg .int rfl rfl rfl hm
    · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
        (by simp [ssdLinkedProg, ssdExternFuns, mgExternFuns]) ?_
      exact mutex3IntoInner_externFnBodySound hadt_mg .int rfl rfl hm
    · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
        (by simp [ssdLinkedProg, ssdExternFuns, mgExternFuns]) ?_
      exact mutex3Lock_externFnBodySound hadt_mg .int rfl rfl hm
    · exact guardDerefMut_externFnBodySoundNested hadt_mg .int rfl rfl rfl (fun _ => rfl) rfl hm
    · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
        (by simp [ssdLinkedProg, ssdExternFuns, mgExternFuns]) ?_
      exact guardDeref_externFnBodySound hadt_mg .int rfl rfl rfl hm
    · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
        (by simp [ssdLinkedProg, ssdExternFuns, mgExternFuns]) ?_
      exact guardDrop_externFnBodySound hadt_mg .int rfl rfl rfl hm
  · have hwrap :
        LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl staticSpawnDetachedMainDecl)
            static_spawn_detached_main [] =
          ITree.bind (static_spawn_detached_main ()).catchUnwind (fun
            | .inl r => .ret (.inl (.lit (.int r), []))
            | .inr () => .ret (.inr [])) :=
      wrapFnToSem_nil_int_eq rfl rfl HEq.rfl
    rw [hwrap]
    iapply (wp_bind_catchUnwind_lit_of_wp .int 42 (MSpecs γt) ⊤ (static_spawn_detached_main ())
      (fun _ => rfl))
    iapply (wp_static_spawn_detached_main (hlc := .hasLC) (GF := StaticSpawnS)
      ssdLinkedProg.fnEnv rfl γt)

end StaticSpawnDetached

/-! ## Section 4: `static_poly_id_pair_swap_adequate` (`idStaticGenDecl` + `pairSwapStaticGenDecl` at `&'static Int`, `&'static mut Int`) -/

section StaticPolyIdPairSwap

def θIdStaticPair : TySubst :=
  fun _ => .pair (.ref LLBCSharp.staticRegion .int) (.refMut LLBCSharp.staticRegion .int)

def θPairSwapStatic : TySubst :=
  fun
    | 0 => .ref LLBCSharp.staticRegion .int
    | _ => .refMut LLBCSharp.staticRegion .int

theorem θIdStaticPair_validBool :
    validStaticTySubstBool idStaticGenDecl.tyParams θIdStaticPair = Bool.true := by decide

theorem θPairSwapStatic_validBool :
    validStaticTySubstBool pairSwapStaticGenDecl.tyParams θPairSwapStatic = Bool.true := by decide

def idStaticMonoDecl : LLBCSharp.SafeFunDecl :=
  substGFunDecl θIdStaticPair idStaticGenDecl

def pairSwapStaticMonoDecl : LLBCSharp.SafeFunDecl :=
  substGFunDecl θPairSwapStatic pairSwapStaticGenDecl

private def SP_P10   : TypedVar := Var.of "p10" (.refMut LLBCSharp.staticRegion .int)
private def SP_RSHR  : TypedVar := Var.of "r_shr" (.ref LLBCSharp.staticRegion .int)
private def SP_RMUT  : TypedVar := Var.of "r_mut" (.refMut LLBCSharp.staticRegion .int)
private def SP_IN    : TypedVar := Var.of "pair_in"
  (.pair (.ref LLBCSharp.staticRegion .int) (.refMut LLBCSharp.staticRegion .int))
private def SP_MID   : TypedVar := Var.of "pair_mid"
  (.pair (.ref LLBCSharp.staticRegion .int) (.refMut LLBCSharp.staticRegion .int))
private def SP_OUT   : TypedVar := Var.of "pair_out"
  (.pair (.refMut LLBCSharp.staticRegion .int) (.ref LLBCSharp.staticRegion .int))
private def SP_PMUT  : TypedVar := Var.of "p_mut" (.refMut LLBCSharp.staticRegion .int)
private def SP_PSHR  : TypedVar := Var.of "p_shr" (.ref LLBCSharp.staticRegion .int)
private def SP_RES   : TypedVar := Var.of "res" .int
private def SP_C     : TypedVar := Var.of "c" .bool
private def SP_RET   : TypedVar := Var.of "ret" .int

/-- Regionless `main` (`regions = []`): leaks `&'static Int` (`10`, frozen via `freezeStatic`) and
    `&'static mut Int` (`32`), passes them through monomorphized `id_static`, swaps
    `(&'static Int, &'static mut Int) -> (&'static mut Int, &'static Int)` via monomorphized
    `pair_swap_static`, mutates `*p_mut := *p_mut + *p_shr` (`42`), drops all `'static` borrows,
    and returns `42`. -/
def staticPolyMainDecl : LLBC.FunDecl :=
  { name := "static_poly_id_pair_swap_main"
    regions := []
    params := []
    locals := [SP_P10.decl, SP_RSHR.decl, SP_RMUT.decl, SP_IN.decl, SP_MID.decl,
      SP_OUT.decl, SP_PMUT.decl, SP_PSHR.decl, SP_RES.decl, SP_C.decl]
    retVar := SP_RET
    retTy := .int
    body := seq [
      call SP_P10 "box_leak_val" [i 10],
      SP_RSHR.assign_to (SP_P10.toPlace.deref.borrowed Shr),
      call SP_RMUT "box_leak_val" [i 32],
      SP_IN.assign_to (p SP_RSHR.copied SP_RMUT.moved),
      call SP_MID "id_static" [SP_IN.moved],
      call SP_OUT "pair_swap_static" [SP_MID.moved],
      SP_PMUT.assign_to (SP_OUT.field Fst).moved,
      SP_PSHR.assign_to (SP_OUT.field Snd).copied,
      (SP_PMUT.toPlace.deref).assign_to
        (SP_PMUT.toPlace.deref.copied.add SP_PSHR.toPlace.deref.copied),
      SP_RES.assign_to SP_PMUT.toPlace.deref.copied,
      SP_C.assign_to (SP_RES.copied.eq (i 42)),
      assert_ SP_C.copied,
      SP_RET.assign_to SP_RES.copied,
      ret
    ] }

def spExternFuns : List (ExternFunNested EmptyE) :=
  [ (boxLeakStaticExternOf (Eff := EmptyE) .int "box_leak_val").toNested ]

theorem spExternFuns_wf : ∀ ef ∈ spExternFuns, ef.WellFormed :=
  sblmExternFuns_wf

def spSymProg : LLBCSharp.Prog :=
  [ idStaticMonoDecl.toSymbolicFunDecl,
    pairSwapStaticMonoDecl.toSymbolicFunDecl,
    LLBCSharp.toSymbolicFunDecl staticPolyMainDecl ] ++
    spExternFuns.map (·.toSymbolicStub)

def spBaseFnEnv : LLBCSharp.FnEnv EmptyE :=
  LLBCSharp.buildFnEnv
    [ ("box_leak_val", (boxLeakStaticExternOf (Eff := EmptyE) .int "box_leak_val").fSem),
      ("id_static", idStaticSem (E := EmptyE)),
      ("pair_swap_static", pairSwapStaticSem (E := EmptyE)) ]
    fun _ => none

#compile_llbc (eff := EmptyE)
  (fnEnv := spBaseFnEnv)
  spSymProg
  (LLBCSharp.toSymbolicFunDecl staticPolyMainDecl)

def spLinkedProg : LinkedProgNested EmptyE :=
  { externFuns := spExternFuns
    safeFuns := [ idStaticMonoDecl, pairSwapStaticMonoDecl,
      LLBCSharp.SafeFunDecl.ofDecl staticPolyMainDecl ]
    safeFnEnv := LLBCSharp.buildFnEnv
      [ ("id_static", idStaticSem (E := EmptyE)),
        ("pair_swap_static", pairSwapStaticSem (E := EmptyE)),
        ("static_poly_id_pair_swap_main",
          LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl staticPolyMainDecl)
            static_poly_id_pair_swap_main) ]
      fun _ => none }

private theorem spLinkedProg_bc :
    ∀ fd ∈ spLinkedProg.safeFuns, ∃ f_sem, spLinkedProg.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested spLinkedProg.toSymbolicProg spLinkedProg.fnEnv
        fd.toSymbolicFunDecl f_sem := by
  intro fd hfd
  simp only [spLinkedProg, List.mem_cons, List.not_mem_nil, _root_.or_false] at hfd
  rcases hfd with rfl | rfl | rfl
  · exact ⟨_, rfl, Or.inl (idStatic_borrowChecksSem spLinkedProg.toSymbolicProg spLinkedProg.fnEnv
      (validStaticTySubst_of_bool θIdStaticPair_validBool))⟩
  · exact ⟨_, rfl, Or.inl (pairSwapStatic_borrowChecksSem spLinkedProg.toSymbolicProg
      spLinkedProg.fnEnv (validStaticTySubst_of_bool θPairSwapStatic_validBool))⟩
  · exact ⟨_, rfl, .inl (by prove_borrow_checks static_poly_id_pair_swap_main_borrow_checks)⟩

private theorem wp_static_poly_main {hlc : HasLC} {GF : BundledGFunctors}
    [_root_.Iris.InvGS_gen hlc GF] :
    ⊢@{IProp GF} wp (MagicSpecs.empty (hlc := hlc) (GF := GF)) ⊤
      (static_poly_id_pair_swap_main ()) (fun r => iprop(⌜r = 42⌝)) := by
  unfold LeanDev.ITree.Iris.wp
  dsimp only [static_poly_id_pair_swap_main]
  itree_steps
  ipureintro; rfl

/-- Flagship 4: End-to-end Iris `.NotStuck` `PL` adequacy for `static_poly_id_pair_swap_main`,
    verifying concrete return value `.val [.lit (.int 42)]`. -/
theorem static_poly_id_pair_swap_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "static_poly_id_pair_swap_main" [])
      (initPLProgRtState spLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) := by
  refine LLBC.pl_adequate_lit_of_linkedProgNested_wp
    (GF := LLBC.Iris.LLBCS) (lp := spLinkedProg)
    (by decide) spExternFuns_wf (by decide) spLinkedProg_bc
    (sig := staticPolyMainDecl.sig) (.int 42) rfl rfl rfl
    (f_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl staticPolyMainDecl)
      static_poly_id_pair_swap_main)
    rfl (fun [_] _γt => ?_)
  imodintro
  iexists (fun _ => MagicSpecs.empty)
  isplitl []
  · ipureintro
    intro ef hef
    simp only [spLinkedProg, spExternFuns, List.mem_cons, List.not_mem_nil,
      _root_.or_false] at hef
    subst hef
    exact boxLeakStaticExternOf_externFnBodySoundNested_of_mem
      (fun _ => MagicSpecs.empty) .int rfl (by decide) (by simp [spLinkedProg, spExternFuns])
  · have hwrap :
        LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl staticPolyMainDecl)
            static_poly_id_pair_swap_main [] =
          ITree.bind (static_poly_id_pair_swap_main ()).catchUnwind (fun
            | .inl r => .ret (.inl (.lit (.int r), []))
            | .inr () => .ret (.inr [])) :=
      wrapFnToSem_nil_int_eq rfl rfl HEq.rfl
    rw [hwrap]
    iapply (wp_bind_catchUnwind_lit_of_wp .int 42 MagicSpecs.empty ⊤
      (static_poly_id_pair_swap_main ()) (fun _ => rfl))
    iapply (wp_static_poly_main (hlc := .hasLC) (GF := LLBC.Iris.LLBCS))

end StaticPolyIdPairSwap

/-! ## Section 5: Negative Borrow-Checker Tests (`by decide`) -/

section NegativeStaticTests

/-! ### 5.1 Reject `'a ↦ 'static` Lifetime Escalation (`wellTypedArg?` & `synthesizeFunSemITree?`) -/

/-- Stack mutable loan (`x ↦ loan^m 0 Int`) cannot satisfy callee parameter `&'static mut Int`. -/
example :
    LLBCSharp.wellTypedArg?
      (LLBCSharp.State.empty.set (.var "x") (.loanMut 0 .int))
      []
      (.borrowMut 0 (.lit (.int 10)))
      (.refMut LLBCSharp.staticRegion .int) = Bool.false := by decide

/-- Stack shared loan (`x ↦ loan^s 0 10`) cannot satisfy callee parameter `&'static Int`. -/
example :
    LLBCSharp.wellTypedArg?
      (LLBCSharp.State.empty.set (.var "x") (.loanShr 0 (.lit (.int 10))))
      []
      (.borrowShr 0 .int)
      (.ref LLBCSharp.staticRegion .int) = Bool.false := by decide

/-- Finite `'0` region-abstraction mutable loan cannot escalate to `&'static mut Int`. -/
example :
    LLBCSharp.wellTypedArg?
      (LLBCSharp.State.empty.pushAbsList
        [{ absId := 0, regions := [0], vals := [.loanMut 0 .int], projs := [] }])
      []
      (.borrowMut 0 (.sym 0 .int))
      (.refMut LLBCSharp.staticRegion .int) = Bool.false := by decide

/-- Finite `'0` region-abstraction shared loan cannot escalate to `&'static Int`. -/
example :
    LLBCSharp.wellTypedArg?
      (LLBCSharp.State.empty.pushAbsList
        [{ absId := 0, regions := [0], vals := [.loanShr 0 (.sym 0 .int)], projs := [] }])
      []
      (.borrowShr 0 .int)
      (.ref LLBCSharp.staticRegion .int) = Bool.false := by decide

private def takeStaticMutStub : LLBCSharp.FunDecl :=
  { name := "take_static_mut"
    regions := []
    params := [("p", .refMut LLBCSharp.staticRegion .int)]
    locals := []
    retVar := "ret"
    retTy := .unit
    body := .ret }

private def takeStaticShrStub : LLBCSharp.FunDecl :=
  { name := "take_static_shr"
    regions := []
    params := [("p", .ref LLBCSharp.staticRegion .int)]
    locals := []
    retVar := "ret"
    retTy := .unit
    body := .ret }

private def NEG_X    : TypedVar := Var.of "x" .int
private def NEG_PMUT : TypedVar := Var.of "p" (.refMut 0 .int)
private def NEG_PSHR : TypedVar := Var.of "p" (.ref 0 .int)
private def NEG_U    : TypedVar := Var.of "u" .unit
private def NEG_RET  : TypedVar := Var.of "ret" .unit

/-- Bad caller #1: passes stack `&mut x` to `take_static_mut(&'static mut Int)`. -/
private def badEscalateStackMutDecl : LLBCSharp.FunDecl :=
  LLBCSharp.toSymbolicFunDecl
    { name := "bad_escalate_stack_mut"
      regions := []
      params := []
      locals := [NEG_X.decl, NEG_PMUT.decl, NEG_U.decl]
      retVar := NEG_RET
      retTy := .unit
      body := seq [
        NEG_X.assign_to (i 1),
        NEG_PMUT.assign_to (NEG_X.borrowed Mut),
        call NEG_U "take_static_mut" [NEG_PMUT.moved],
        ret
      ] }

/-- Bad caller #2: passes stack `&x` to `take_static_shr(&'static Int)`. -/
private def badEscalateStackShrDecl : LLBCSharp.FunDecl :=
  LLBCSharp.toSymbolicFunDecl
    { name := "bad_escalate_stack_shr"
      regions := []
      params := []
      locals := [NEG_X.decl, NEG_PSHR.decl, NEG_U.decl]
      retVar := NEG_RET
      retTy := .unit
      body := seq [
        NEG_X.assign_to (i 1),
        NEG_PSHR.assign_to (NEG_X.borrowed Shr),
        call NEG_U "take_static_shr" [NEG_PSHR.moved],
        ret
      ] }

/-- Bad caller #3: passes finite `&'0 mut Int` parameter to `take_static_mut(&'static mut Int)`. -/
private def badEscalateParamMutDecl : LLBCSharp.FunDecl :=
  LLBCSharp.toSymbolicFunDecl
    { name := "bad_escalate_param_mut"
      regions := [0]
      params := [("p", .refMut 0 .int)]
      locals := [("u", .unit)]
      retVar := "ret"
      retTy := .unit
      body := .seq (.call (.var "u") "take_static_mut" [.move (.var "p")]) .ret }

/-- Bad caller #4: passes finite `&'0 Int` parameter to `take_static_shr(&'static Int)`. -/
private def badEscalateParamShrDecl : LLBCSharp.FunDecl :=
  LLBCSharp.toSymbolicFunDecl
    { name := "bad_escalate_param_shr"
      regions := [0]
      params := [("p", .ref 0 .int)]
      locals := [("u", .unit)]
      retVar := "ret"
      retTy := .unit
      body := .seq (.call (.var "u") "take_static_shr" [.move (.var "p")]) .ret }

private def negStubEnv : LLBCSharp.FnEnv EmptyE :=
  LLBCSharp.buildFnEnv
    [ ("take_static_mut", fun _ => .ret (.inl (.unit, []))),
      ("take_static_shr", fun _ => .ret (.inl (.unit, []))) ]
    fun _ => none

example :
    (LLBCSharp.synthesizeFunSemITree? (E := EmptyE) (fun _ _ => none)
      [takeStaticMutStub, badEscalateStackMutDecl] negStubEnv
      badEscalateStackMutDecl).isNone = Bool.true := by decide

example :
    (LLBCSharp.synthesizeFunSemITree? (E := EmptyE) (fun _ _ => none)
      [takeStaticShrStub, badEscalateStackShrDecl] negStubEnv
      badEscalateStackShrDecl).isNone = Bool.true := by decide

example :
    (LLBCSharp.synthesizeFunSemITree? (E := EmptyE) (fun _ _ => none)
      [takeStaticMutStub, badEscalateParamMutDecl] negStubEnv
      badEscalateParamMutDecl).isNone = Bool.true := by decide

example :
    (LLBCSharp.synthesizeFunSemITree? (E := EmptyE) (fun _ _ => none)
      [takeStaticShrStub, badEscalateParamShrDecl] negStubEnv
      badEscalateParamShrDecl).isNone = Bool.true := by decide

/-! ### 5.2 Reject Nested `'static` Shapes & Explicit `staticRegion` Quantification (`by decide`) -/

/-- Reject `&'0 mut (&'static Int)`. -/
example :
    (LLBCSharp.Ty.refMut 0 (.ref LLBCSharp.staticRegion .int)).staticShapeOk =
      Bool.false := by decide

/-- Reject `&'static (&'0 Int)`. -/
example :
    (LLBCSharp.Ty.ref LLBCSharp.staticRegion (.ref 0 .int)).staticShapeOk =
      Bool.false := by decide

/-- Reject `Option<&'static mut Int>` (`.sum .unit (.refMut staticRegion .int)`). -/
example :
    (LLBCSharp.Ty.sum .unit (.refMut LLBCSharp.staticRegion .int)).staticShapeOk =
      Bool.false := by decide

/-- Reject `fd.regions = [staticRegion]`. -/
example :
    ({ name := "bad_static_region_param"
       regions := [LLBCSharp.staticRegion]
       params := []
       locals := []
       retVar := "ret"
       retTy := .unit
       body := .ret } : LLBCSharp.FunDecl).regionsStaticWF = Bool.false := by decide

end NegativeStaticTests

def example_static_lifetimes : IO Unit :=
  IO.println "StaticLifetimes: static_box_leak_mut (52), static_mutex_freeze (42), static_spawn_detached (42), static_poly_id_pair_swap (42) verified!"

end LeanDev.LLBC.StaticLifetimes
