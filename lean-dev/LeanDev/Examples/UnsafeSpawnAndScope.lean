import LeanDev.Examples.Lib.AtomicMutex
import LeanDev.Examples.Lib.MutexScope
import LeanDev.Examples.Lib.SpawnSound
import LeanDev.Examples.NormITreeLhs
import Iris.Instances.Lib.GhostVar
import LeanDev.UnsafeAutomationProj

namespace LeanDev.LLBC.UnsafeSpawnAndScope

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.UnsafeAutomation
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp (SpecE SpecCall SpecRetShape)
open LeanDev.LLBCSharp.IrisWP
open LeanDev.LLBC.MutexLib
open LeanDev.LLBC.SpawnLib
open LeanDev.LLBC.NormITreeLhs
open _root_.Iris _root_.Iris.Std _root_.Iris.Std.LawfulSet _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode _root_.Iris.ProgramLogic

/-!
# Concurrency: `spawn`, `JoinHandle<T>`, and `thread::scope` (`UnsafeSpawnAndScope.lean`)

Flagship concurrency clients & end-to-end `PL` `.NotStuck` adequacy built on top of the
reusable libraries `Lib/AtomicMutex`, `Lib/MutexScope`, and `Lib/SpawnSound`:
1. **Composition Glue (`SpawnScopeGpreS`, `SpawnScopeS`, `spawnScopeAdtEnv`, `spawnScopeMSpecs`)**.
2. **Part 8.1**: Detached `spawn` (`detached_spawn_main` + `detached_spawn_adequate`).
3. **Part 8.2**: Joinable `spawn` + `JoinHandle<Int>` (`joinable_spawn_main` + `joinable_spawn_adequate`).
4. **Part 8.3**: Scoped threads sharing `&'env Int`, `&'env mut Int`, and `&'env Mutex<Int>`
   (`scope_mutex_main` + `scope_mutex_adequate`).
-/

/-! ## Section 1: Composition Glue (`SpawnScopeGpreS`, `SpawnScopeS`, `spawnScopeAdtEnv`, `spawnScopeMSpecs`) -/

section CompositionGlue

/-- Combined pre-initialization ghost-state class for `AtomicI32`, `Mutex<T>`, `JoinHandle<T>`,
    `spawn`, `thread::scope`, and client `GhostVar Int`. -/
class SpawnScopeGpreS (GF : BundledGFunctors)
    extends AtomicMutexGpreS GF, SpawnGpreS GF where
  ghostInt : GhostVarG GF Int

attribute [reducible, instance] SpawnScopeGpreS.ghostInt

/-- Canonical `BundledGFunctors` extending `LLBC` base functors (`0..12`) with
    `AtomicModelF` (`13`), `MutexF` (`14`), `JRegF` (`15`), `ChanF` (`16`),
    `PanicF` (`17`), and `GhostVarF Int` (`18`). -/
def SpawnScopeS : BundledGFunctors :=
  extendLLBCS [⟨AtomicModelF⟩, ⟨MutexF⟩, ⟨JRegF⟩, ⟨ChanF⟩, ⟨PanicF⟩, ⟨GhostVarF Int⟩]

instance instLLBCBaseGpreS_SpawnScopeS : LLBC.Iris.LLBCBaseGpreS .hasLC SpawnScopeS :=
  instLLBCBaseGpreS_extendLLBCS _

@[instance_reducible]
def instAtomicMutexGpreS_SpawnScopeS : AtomicMutexGpreS SpawnScopeS where
  atomicElem := ⟨13, rfl⟩
  mutexElem := ⟨14, rfl⟩

@[instance_reducible]
def instSpawnGpreS_SpawnScopeS : SpawnGpreS SpawnScopeS where
  jregElem := ⟨15, rfl⟩
  chanElem := ⟨16, rfl⟩
  panicElem := ⟨17, rfl⟩

instance instSpawnScopeGpreS_SpawnScopeS : SpawnScopeGpreS SpawnScopeS where
  toAtomicMutexGpreS := instAtomicMutexGpreS_SpawnScopeS
  toSpawnGpreS := instSpawnGpreS_SpawnScopeS
  ghostInt := @GhostVarG.mk _ _ ⟨18, rfl⟩

@[instance_reducible]
noncomputable def chosenSpawnScopeGpreS (GF : BundledGFunctors)
    (h : Nonempty (SpawnScopeGpreS GF)) : SpawnScopeGpreS GF :=
  Classical.choice h

/-- Combined `SemAdtEnv` supporting `AtomicI32`, `Mutex<T>`, and `JoinHandle<T>`. -/
def spawnScopeAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [SpawnScopeGpreS GF] :
    LLBC.Iris.SemAdtEnv hlc GF
  | s, args =>
    if h : s = atomicI32Spec then
      cast (congrArg (LLBC.Iris.SemAdtEntry hlc GF) h.symm) atomicSemAdtEntry
    else match args with
    | [(_, I_T)] =>
      match s.typeArgs with
      | .cons τ .nil =>
        if hμ : s = mutexSpec τ then
          cast (congrArg (LLBC.Iris.SemAdtEntry hlc GF) hμ.symm) (mutexSemAdtEntry τ I_T)
        else if hj : s = joinHandleSpec τ then
          cast (congrArg (LLBC.Iris.SemAdtEntry hlc GF) hj.symm) (joinHandleSemAdtEntry τ)
        else
          LLBC.Iris.SemAdtEntry.empty s
      | _ => LLBC.Iris.SemAdtEntry.empty s
    | _ => LLBC.Iris.SemAdtEntry.empty s

theorem spawnScopeAdtEnv_wf {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [SpawnScopeGpreS GF] :
    LLBC.Iris.WellFormedSemAdtEnv (spawnScopeAdtEnv (hlc := hlc) (GF := GF)) :=
  LLBC.Iris.WellFormedSemAdtEnv.ofEntries _

@[simp]
theorem evalAdtSpecSem_ss_mutex {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [SpawnScopeGpreS GF] (τ : LLBC.Ty) :
    LLBC.Iris.evalAdtSpecSem (spawnScopeAdtEnv (hlc := hlc) (GF := GF)) (mutexSpec τ) =
      mutexSemAdtEntry τ (LLBC.Iris.evalTySem (spawnScopeAdtEnv (hlc := hlc) (GF := GF)) τ) := by
  rw [LLBC.Iris.evalAdtSpecSem_eq]
  dsimp only [spawnScopeAdtEnv, LLBC.Iris.evalTyListSem]
  have hne : mutexSpec τ ≠ atomicI32Spec := by
    intro h
    have hname : ("Mutex" : String) = "AtomicI32" := congrArg LLBC.AdtSpec.name h
    exact absurd hname (by decide)
  rw [dite_eq_right_of_eq_false (eq_false hne)]
  have hta : (mutexSpec τ).typeArgs = .cons τ .nil := rfl
  rw [hta]; dsimp only [LLBC.Iris.evalTyListSem]
  rw [dite_eq_left_of_eq_true (eq_true rfl)]
  exact cast_eq _ _

@[simp]
theorem evalAdtSpecSem_ss_joinHandle {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [SpawnScopeGpreS GF] (τ : LLBC.Ty) :
    LLBC.Iris.evalAdtSpecSem (spawnScopeAdtEnv (hlc := hlc) (GF := GF)) (joinHandleSpec τ) =
      joinHandleSemAdtEntry τ := by
  rw [LLBC.Iris.evalAdtSpecSem_eq]
  dsimp only [spawnScopeAdtEnv, LLBC.Iris.evalTyListSem]
  have hne_a : joinHandleSpec τ ≠ atomicI32Spec := by
    intro h
    have hname : ("JoinHandle" : String) = "AtomicI32" := congrArg LLBC.AdtSpec.name h
    exact absurd hname (by decide)
  have hne_m : joinHandleSpec τ ≠ mutexSpec τ := by
    intro h
    have hname : ("JoinHandle" : String) = "Mutex" := congrArg LLBC.AdtSpec.name h
    exact absurd hname (by decide)
  rw [dite_eq_right_of_eq_false (eq_false hne_a)]
  have hta : (joinHandleSpec τ).typeArgs = .cons τ .nil := rfl
  rw [hta]; dsimp only [LLBC.Iris.evalTyListSem]
  rw [dite_eq_right_of_eq_false (eq_false hne_m), dite_eq_left_of_eq_true (eq_true rfl)]
  exact cast_eq _ _

/-- `SemAdtEnv` adapter for `LinkedProg.adtEnv`: dispatches to `spawnScopeAdtEnv`
    whenever `SpawnScopeGpreS GF` is inhabited. -/
noncomputable def dynSpawnScopeAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] : LLBC.Iris.SemAdtEnv hlc GF :=
  @dite _ (Nonempty (SpawnScopeGpreS GF)) (Classical.propDecidable _)
    (fun h => @spawnScopeAdtEnv hlc GF _ (chosenSpawnScopeGpreS GF h))
    (fun _ => LLBC.Iris.SemAdtEnv.empty)

theorem dynSpawnScopeAdtEnv_wf {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] :
    LLBC.Iris.WellFormedSemAdtEnv (dynSpawnScopeAdtEnv (hlc := hlc) (GF := GF)) := by
  unfold dynSpawnScopeAdtEnv
  by_cases h : Nonempty (SpawnScopeGpreS GF)
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    exact @spawnScopeAdtEnv_wf hlc GF _ (chosenSpawnScopeGpreS GF h)
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    exact LLBC.Iris.WellFormedSemAdtEnv.empty

theorem dynSpawnScopeAdtEnv_eq {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] (h : Nonempty (SpawnScopeGpreS GF)) :
    dynSpawnScopeAdtEnv (hlc := hlc) (GF := GF) =
      @spawnScopeAdtEnv hlc GF _ (chosenSpawnScopeGpreS GF h) :=
  dite_eq_left_of_eq_true (eq_true h)

section DomainComposition

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  [invGS : InvGS_gen hlc GF] [SpawnScopeGpreS GF]

/-- Non-recursive `base` domains (`"atomic"`, `"mutex"`, `"join"`) parameterized by `mutexSpecs`. -/
def spawnScopeBaseWith (mutexSpecs : MagicSpecs GF SpecE) :
    LLBC.ThreadId → String → MagicSpecs GF SpecE :=
  fun _ dom =>
    if dom = "atomic" then atomicMagicSpecs
    else if dom = "mutex" then mutexSpecs
    else if dom = "join" then joinMagicSpecs
    else MagicSpecs.empty

/-- Non-recursive `base` domains (`"atomic"`, `"mutex"`, `"join"`). -/
def spawnScopeBase : LLBC.ThreadId → String → MagicSpecs GF SpecE :=
  spawnScopeBaseWith mutexMagicSpecs

/-- Thread-indexed `MagicSpecs GF SpecE` built via `MagicSpecs.ofDomainsFix` with a custom
    `"mutex"` domain specification `mutexSpecs`. -/
noncomputable def spawnScopeMSpecsWith (mutexSpecs : MagicSpecs GF SpecE)
    (fnEnv : LLBCSharp.FnEnv SpecE) : ThreadMagicSpecs GF SpecE :=
  MagicSpecs.ofDomainsFix (spawnScopeBaseWith mutexSpecs) (spawnScopeExtra fnEnv)

/-- Combined thread-indexed `MagicSpecs GF SpecE` built via `MagicSpecs.ofDomainsFix`. -/
noncomputable def spawnScopeMSpecs (fnEnv : LLBCSharp.FnEnv SpecE) :
    ThreadMagicSpecs GF SpecE :=
  spawnScopeMSpecsWith mutexMagicSpecs fnEnv

theorem spawnScopeMSpecsWith_domain_mutex (mutexSpecs : MagicSpecs GF SpecE)
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF) (hc : c.domain = "mutex") :
    (spawnScopeMSpecsWith mutexSpecs fnEnv γt).run c M Ψ ⊢ mutexSpecs.run c M Ψ := by
  have h := ofDomainsFix_base_only (spawnScopeBaseWith mutexSpecs) (spawnScopeExtra fnEnv) γt c M Ψ
    (by rw [hc]; dsimp only [spawnScopeExtra]; simp [MagicSpecs.empty_run])
  simpa [spawnScopeMSpecsWith, spawnScopeBaseWith, hc] using h

theorem spawnScopeMSpecs_hasJoin (fnEnv : LLBCSharp.FnEnv SpecE) :
    HasJoinMagicSpecs (spawnScopeMSpecs (hlc := hlc) (GF := GF) fnEnv) :=
  hasJoinMagicSpecs_ofDomainsFix spawnScopeBase (spawnScopeExtra fnEnv)
    (fun _ => rfl) (fun _ _ => rfl)

theorem spawnScopeMSpecs_hasSpawn (fnEnv : LLBCSharp.FnEnv SpecE) :
    HasSpawnMagicSpecs fnEnv (spawnScopeMSpecs (hlc := hlc) (GF := GF) fnEnv) :=
  hasSpawnMagicSpecs_ofDomainsFix fnEnv spawnScopeBase (spawnScopeExtra fnEnv)
    (fun _ => rfl) (fun _ _ => rfl)

theorem spawnScopeMSpecsWith_hasScope (mutexSpecs : MagicSpecs GF SpecE)
    (fnEnv : LLBCSharp.FnEnv SpecE) :
    HasScopeMagicSpecs fnEnv (spawnScopeMSpecsWith (hlc := hlc) (GF := GF) mutexSpecs fnEnv) :=
  hasScopeMagicSpecs_ofDomainsFix fnEnv (spawnScopeBaseWith mutexSpecs) (spawnScopeExtra fnEnv)
    (fun _ => rfl) (fun _ _ => rfl)

end DomainComposition

end CompositionGlue

/-! ## Section 2: Verified `LLBC` Clients & End-to-End `PL` Adequacy -/

section ClientsAndAdequacy

/-! ### Part 8.1: Detached `spawn` Client (`detached_spawn_main`) + `detached_spawn_adequate` -/

def ENV_DW : TypedVar := Var.of "env" .int
def C_DW : TypedVar := Var.of "c" .bool
def RET_DW : TypedVar := Var.of "ret" .unit

def detachedWorkerDecl : LLBC.FunDecl :=
  { name := "detached_worker"
    regions := []
    params := [ENV_DW.decl]
    locals := [C_DW.decl]
    retVar := RET_DW
    retTy := .unit
    body := seq [
      C_DW.assign_to (ENV_DW.copied.eq (i 41)),
      assert_ C_DW.copied,
      RET_DW.assign_to u,
      ret
    ] }

def U_DM : TypedVar := Var.of "u" .unit
def RET_DM : TypedVar := Var.of "ret" .unit

def spawnDetachedWorkerExtern : ExternFun SpecE :=
  spawnDetachedExtern "detached_worker" .int "spawn_detached_worker"

def detachedMainDecl : LLBC.FunDecl :=
  { name := "detached_spawn_main"
    regions := []
    params := []
    locals := [U_DM.decl]
    retVar := RET_DM
    retTy := .unit
    body := seq [
      call U_DM "spawn_detached_worker" [i 41],
      RET_DM.assign_to u,
      ret
    ] }

def detachedExternFuns : List (ExternFun SpecE) := [spawnDetachedWorkerExtern]

def detachedSymProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg [detachedWorkerDecl, detachedMainDecl] ++
    detachedExternFuns.map (fun ef => ef.sig.toSymbolicStub)

#compile_llbc (eff := SpecE)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("spawn_detached_worker", spawnDetachedWorkerExtern.fSem) ]
    fun _ => none)
  detachedSymProg
  (LLBCSharp.toSymbolicFunDecl detachedWorkerDecl)

#compile_llbc (eff := SpecE)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("spawn_detached_worker", spawnDetachedWorkerExtern.fSem),
      ("detached_worker", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl detachedWorkerDecl) detached_worker) ]
    fun _ => none)
  detachedSymProg
  (LLBCSharp.toSymbolicFunDecl detachedMainDecl)

noncomputable def detachedLinkedProg : LinkedProg SpecE :=
  { externFuns := detachedExternFuns
    safeFuns := [detachedWorkerDecl, detachedMainDecl]
    safeFnEnv := LLBCSharp.buildFnEnv
      [ ("detached_worker", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl detachedWorkerDecl) detached_worker),
        ("detached_spawn_main", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl detachedMainDecl) detached_spawn_main) ]
      fun _ => none
    adtEnv := fun {_ _ _} => dynSpawnScopeAdtEnv
    adtEnv_wf := fun {_ _ _} => dynSpawnScopeAdtEnv_wf }

theorem detached_worker_borrowChecksSem :
    LLBCSharp.BorrowChecksSem detachedLinkedProg.toSymbolicProg detachedLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl detachedWorkerDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl detachedWorkerDecl) detached_worker) := by
  prove_borrow_checks detached_worker_borrow_checks

theorem detached_spawn_main_borrowChecksSem :
    LLBCSharp.BorrowChecksSem detachedLinkedProg.toSymbolicProg detachedLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl detachedMainDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl detachedMainDecl) detached_spawn_main) := by
  prove_borrow_checks detached_spawn_main_borrow_checks

theorem wp_detached_worker {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (MSpecs : MagicSpecs GF SpecE) :
    ⊢@{IProp GF} LeanDev.ITree.Iris.wp MSpecs ⊤ (detached_worker 41) (fun _ => iprop(True)) := by
  dsimp only [detached_worker]
  itree_steps
  ipureintro; trivial

private theorem wp_spawn_detached {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [SpawnScopeGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (cbName : LLBC.FunName) (cb_sem : LLBCSharp.FnSem SpecE) (hv_env : LLBC.DataVal)
    (hcb : fnEnv cbName = some cb_sem) :
    ⊢@{IProp GF}
      (∀ γt_child : LLBC.ThreadId,
        ▷ LeanDev.ITree.Iris.wpWith (spawnScopeMSpecs fnEnv γt_child) ⊤ iprop(True)
            (cb_sem [hv_env]) (fun _ => iprop(True))) -∗
        LeanDev.ITree.Iris.wp (spawnScopeMSpecs fnEnv γt) ⊤
          (SpecE.call "spawn" "detached" [.adt cbName .unit, hv_env] (.data .unit))
          (fun _ : Unit => iprop(True)) := by
  iintro Hchild
  erw [MagicSpecs.wp_specE_call]
  dsimp only [spawnScopeMSpecs, spawnScopeMSpecsWith]
  iapply (MagicSpecs.ofDomainsFix_extra (spawnScopeBaseWith mutexMagicSpecs) (spawnScopeExtra fnEnv) γt)
  dsimp only [spawnScopeExtra]
  simp only [↓reduceIte, spawnExtraSpecs, magicSpecsOfCont, spawnContTbl]
  rw [condContSpec_run]
  simp only [↓reduceIte]
  rw [optContSpec_run, hcb]
  dsimp only [spawnDetachedContSpec]
  imodintro
  isplitl [Hchild]; · iexact Hchild
  · ipureintro; trivial

theorem wp_detached_spawn_main {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [SpawnScopeGpreS GF] (γt : LLBC.ThreadId) :
    let _ : LLBC.Iris.LLBCGS hlc GF := UnsafeAutomation.lpLLBCGS detachedLinkedProg;
    ⊢@{IProp GF} LeanDev.ITree.Iris.wp (spawnScopeMSpecs detachedLinkedProg.fnEnv γt) ⊤
      (detached_spawn_main ()) (fun r => iprop(⌜r = ()⌝)) := by
  letI : LLBC.Iris.LLBCGS hlc GF := UnsafeAutomation.lpLLBCGS detachedLinkedProg
  dsimp only [detached_spawn_main, spawnDetachedWorkerExtern, spawnDetachedExtern, spawnDetachedSem]
  wp_apply (wp_spawn_detached detachedLinkedProg.fnEnv γt "detached_worker"
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl detachedWorkerDecl) detached_worker)
      (.lit (.int 41)) rfl)
  · iintro %γt_child !>
    simp only [LLBCSharp.wrapFnToSem, LLBCSharp.ofDataTuple, LLBCSharp.ofDataVal,
      LLBCSharp.FunDecl.hasNonStaticMutSignature, LLBCSharp.Ty.hasNonStaticMutBorrows,
      LLBCSharp.wrapReturnData, LLBCSharp.toDataVal,
      LLBCSharp.toSymbolicFunDecl, LLBCSharp.toSymbolicVarTy, LLBCSharp.toSymbolicTy,
      detachedWorkerDecl, ENV_DW, Var.of, TypedVar.decl,
      List.map, List.any, List.isEmpty, Bool.or_false, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, ↓reduceDIte]
    dsimp only [detached_worker, LLBCSharp.EraseReturn, LLBCSharp.eraseTy]
    simp only [↓reduceIte]
    erw [LeanDev.ITree.catchUnwind_ret, LeanDev.ITree.bind_ret]
    itree_steps
  · iintro %_ _
    itree_steps

/-- End-to-end Iris `.NotStuck` `PL` adequacy for the detached `spawn` demo (`detached_spawn_main`). -/
theorem detached_spawn_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "detached_spawn_main" [])
      (initPLProgRtState detachedLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit .unit]) := by
  let hSS : Nonempty (SpawnScopeGpreS SpawnScopeS) := ⟨instSpawnScopeGpreS_SpawnScopeS⟩
  let instSS : SpawnScopeGpreS SpawnScopeS := chosenSpawnScopeGpreS SpawnScopeS hSS
  refine pl_adequate_unit_of_linkedProg_wp_gen'
    (GF := SpawnScopeS) (lp := detachedLinkedProg) (sig := detachedMainDecl.sig)
    (by decide)
    (fun ef hef => by
      extern_mem_cases
      exact spawnDetachedExtern_wf "detached_worker" .int "spawn_detached_worker")
    (fun fd hfd => by
      extern_mem_cases
      · exact ⟨_, rfl, detached_worker_borrowChecksSem⟩
      · exact ⟨_, rfl, detached_spawn_main_borrowChecksSem⟩)
    (fun {inst} γt' =>
      letI : SpawnScopeGpreS SpawnScopeS := instSS
      letI : SpawnGpreS SpawnScopeS := instSS.toSpawnGpreS
      letI : AtomicMutexGpreS SpawnScopeS := instSS.toAtomicMutexGpreS
      letI : LLBC.Iris.LLBCGS .hasLC SpawnScopeS := @UnsafeAutomation.lpLLBCGS .hasLC SpawnScopeS inst SpecE detachedLinkedProg
      spawnScopeMSpecs detachedLinkedProg.fnEnv γt')
    (fun {inst} ef hef => by
      letI : SpawnScopeGpreS SpawnScopeS := instSS
      letI : SpawnGpreS SpawnScopeS := instSS.toSpawnGpreS
      letI : AtomicMutexGpreS SpawnScopeS := instSS.toAtomicMutexGpreS
      letI : LLBC.Iris.LLBCGS .hasLC SpawnScopeS := @UnsafeAutomation.lpLLBCGS .hasLC SpawnScopeS inst SpecE detachedLinkedProg
      extern_mem_cases
      have hspawn : HasSpawnMagicSpecs detachedLinkedProg.fnEnv
          (fun γt => spawnScopeMSpecs detachedLinkedProg.fnEnv γt) :=
        spawnScopeMSpecs_hasSpawn (GF := SpawnScopeS) detachedLinkedProg.fnEnv
      exact spawnDetached_sound
        (fun γt => spawnScopeMSpecs detachedLinkedProg.fnEnv γt)
        (lp := detachedLinkedProg) (cbName := "detached_worker")
        (cb_sig := detachedWorkerDecl.sig)
        (cb_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl detachedWorkerDecl) detached_worker)
        rfl rfl rfl rfl rfl rfl hspawn)
    rfl rfl rfl detached_spawn_main
    (f_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl detachedMainDecl) detached_spawn_main)
    rfl
    (wrapFnToSem_nil_unit_eq rfl rfl rfl HEq.rfl)
    (fun {inst} γt => by
      letI : SpawnScopeGpreS SpawnScopeS := instSS
      letI : SpawnGpreS SpawnScopeS := instSS.toSpawnGpreS
      letI : AtomicMutexGpreS SpawnScopeS := instSS.toAtomicMutexGpreS
      exact @wp_detached_spawn_main .hasLC SpawnScopeS inst instSS γt)

/-! ### Part 8.2: Joinable `spawn` + `JoinHandle<Int>` Client (`joinable_spawn_main`) + `joinable_spawn_adequate` -/

def ENV_JW : TypedVar := Var.of "env" .int
def RET_JW : TypedVar := Var.of "ret" .int

def joinWorkerDecl : LLBC.FunDecl :=
  { name := "join_worker"
    regions := []
    params := [ENV_JW.decl]
    locals := []
    retVar := RET_JW
    retTy := .int
    body := seq [
      RET_JW.assign_to (ENV_JW.copied.add (i 1)),
      ret
    ] }

def H_JM : TypedVar := Var.of "h" (.adt (joinHandleSpec .int))
def X_JM : TypedVar := Var.of "x" .int
def C_JM : TypedVar := Var.of "c" .bool
def RET_JM : TypedVar := Var.of "ret" .unit

def spawnJoinableWorkerExtern : ExternFun SpecE :=
  spawnJoinableExtern "join_worker" .int .int "spawn_joinable_worker"

def joinIntExtern : ExternFun SpecE :=
  joinExtern .int "join_int"

def joinableMainDecl : LLBC.FunDecl :=
  { name := "joinable_spawn_main"
    regions := []
    params := []
    locals := [H_JM.decl, X_JM.decl, C_JM.decl]
    retVar := RET_JM
    retTy := .unit
    body := seq [
      call H_JM "spawn_joinable_worker" [i 41],
      call X_JM "join_int" [H_JM.moved],
      C_JM.assign_to (X_JM.copied.eq (i 42)),
      assert_ C_JM.copied,
      RET_JM.assign_to u,
      ret
    ] }

def joinableExternFuns : List (ExternFun SpecE) :=
  [spawnJoinableWorkerExtern, joinIntExtern]

def joinableSymProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg [joinWorkerDecl, joinableMainDecl] ++
    joinableExternFuns.map (fun ef => ef.sig.toSymbolicStub)

#compile_llbc (eff := SpecE)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("spawn_joinable_worker", spawnJoinableWorkerExtern.fSem),
      ("join_int", joinIntExtern.fSem) ]
    fun _ => none)
  joinableSymProg
  (LLBCSharp.toSymbolicFunDecl joinWorkerDecl)

#compile_llbc (eff := SpecE)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("spawn_joinable_worker", spawnJoinableWorkerExtern.fSem),
      ("join_int", joinIntExtern.fSem),
      ("join_worker", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl joinWorkerDecl) join_worker) ]
    fun _ => none)
  joinableSymProg
  (LLBCSharp.toSymbolicFunDecl joinableMainDecl)

noncomputable def joinableLinkedProg : LinkedProg SpecE :=
  { externFuns := joinableExternFuns
    safeFuns := [joinWorkerDecl, joinableMainDecl]
    safeFnEnv := LLBCSharp.buildFnEnv
      [ ("join_worker", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl joinWorkerDecl) join_worker),
        ("joinable_spawn_main", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl joinableMainDecl) joinable_spawn_main) ]
      fun _ => none
    adtEnv := fun {_ _ _} => dynSpawnScopeAdtEnv
    adtEnv_wf := fun {_ _ _} => dynSpawnScopeAdtEnv_wf }

theorem join_worker_borrowChecksSem :
    LLBCSharp.BorrowChecksSem joinableLinkedProg.toSymbolicProg joinableLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl joinWorkerDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl joinWorkerDecl) join_worker) := by
  prove_borrow_checks join_worker_borrow_checks

theorem joinable_spawn_main_borrowChecksSem :
    LLBCSharp.BorrowChecksSem joinableLinkedProg.toSymbolicProg joinableLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl joinableMainDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl joinableMainDecl) joinable_spawn_main) := by
  prove_borrow_checks joinable_spawn_main_borrow_checks

theorem wp_join_worker {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (MSpecs : MagicSpecs GF SpecE) (n : Int) :
    ⊢@{IProp GF} LeanDev.ITree.Iris.wp MSpecs ⊤ (join_worker n) (fun r => iprop(⌜r = n + 1⌝)) := by
  dsimp only [join_worker]
  itree_steps

private theorem wp_spawn_joinable {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [SpawnScopeGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (cbName : LLBC.FunName) (cb_sem : LLBCSharp.FnSem SpecE)
    (hv_env : LLBC.DataVal) (τ_R : LLBC.Ty) (Φ_child : Option LLBC.DataVal → IProp GF)
    (hcb : fnEnv cbName = some cb_sem) :
    ⊢@{IProp GF}
      (∀ γt_child : LLBC.ThreadId,
        ▷ LeanDev.ITree.Iris.wpWith (spawnScopeMSpecs fnEnv γt_child) ⊤ (Φ_child none)
            (cb_sem [hv_env])
            (fun
              | .inl (r_hv, _) => Φ_child (some r_hv)
              | .inr _ => Φ_child none)) -∗
        LeanDev.ITree.Iris.wp (spawnScopeMSpecs fnEnv γt) ⊤
          (SpecE.call "spawn" "joinable"
            [.adt cbName .unit, hv_env, encodeTy τ_R] (.data (.adt "JoinHandle" .nat)))
          (fun jid : Nat => joinToken jid τ_R Φ_child) := by
  iintro Hchild
  erw [MagicSpecs.wp_specE_call]
  dsimp only [spawnScopeMSpecs, spawnScopeMSpecsWith]
  iapply (MagicSpecs.ofDomainsFix_extra (spawnScopeBaseWith mutexMagicSpecs) (spawnScopeExtra fnEnv) γt)
  dsimp only [spawnScopeExtra]
  simp only [↓reduceIte, spawnExtraSpecs, magicSpecsOfCont, spawnContTbl]
  rw [condContSpec_run]
  simp only [_root_.and_self, ↓reduceIte]
  rw [optContSpec_run, decodeTy_encode]
  dsimp only
  rw [optContSpec_run, hcb]
  dsimp only [spawnJoinableContSpec]
  imodintro
  iexists Φ_child
  isplitl [Hchild]
  · iintro %γt_child
    ihave Hc := Hchild $$ %γt_child
    inext
    iapply (LeanDev.ITree.Iris.wpWith_wand (Φ₁ := _)) $$ [] Hc
    iintro %x Hx
    cases x with
    | inl p => rcases p with ⟨_, _⟩; iexact Hx
    | inr _ => iexact Hx
  · iintro %jid Htok; imodintro; iexact Htok

private theorem wp_join_handle {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [SpawnScopeGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (jid : Nat) (τ_R : LLBC.Ty) (τ_D : LLBC.DataTy)
    (Φ_child : Option LLBC.DataVal → IProp GF)
    (hτ_D : LLBC.eraseTyDataLLBC τ_R = τ_D := by rfl) :
    ⊢@{IProp GF} joinToken jid τ_R Φ_child -∗
      LeanDev.ITree.Iris.wp (spawnScopeMSpecs fnEnv γt) ⊤
        (SpecE.call "join" "join" [.adt "JoinHandle" (.nat jid), encodeTy τ_R]
          (.optData τ_D))
        (fun opt => iprop(▷ Φ_child (opt.map (LLBC.toDataValD τ_D)))) := by
  iintro Htok
  erw [MagicSpecs.wp_specE_call]
  dsimp only [spawnScopeMSpecs, spawnScopeMSpecsWith]
  iapply (MagicSpecs.ofDomainsFix_base (spawnScopeBaseWith mutexMagicSpecs) (spawnScopeExtra fnEnv) γt)
  dsimp only [spawnScopeBase, spawnScopeBaseWith]
  simp only [show ¬ (("join" : String) = "atomic") by decide,
    show ¬ (("join" : String) = "mutex") by decide, ↓reduceIte]
  erw [show joinMagicSpecs.run
      ⟨"join", "join", [.adt "JoinHandle" (.nat jid), encodeTy τ_R], none,
        .optData τ_D⟩ ⊤ _ =
      (condContSpec (("join" : String) = "join" ∧ ("JoinHandle" : String) = "JoinHandle")
        (optContSpec (decodeTy (encodeTy τ_R)) fun τ =>
          joinContSpec jid τ τ_D "join"
            [.adt "JoinHandle" (.nat jid), encodeTy τ_R] none)).run ⊤ _ from rfl]
  rw [condContSpec_run]
  simp only [_root_.and_self, ↓reduceIte]
  rw [optContSpec_run, decodeTy_encode]
  dsimp only [joinContSpec, hoareToContSpec, joinHoare]
  imodintro
  iexists Φ_child
  isplitl [Htok]
  · isplit; · ipureintro; exact hτ_D
    · iexact Htok
  · iintro %opt HΦ
    imodintro
    iexact HΦ

theorem wp_joinable_spawn_main {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [SpawnScopeGpreS GF] (γt : LLBC.ThreadId) :
    let _ : LLBC.Iris.LLBCGS hlc GF := UnsafeAutomation.lpLLBCGS joinableLinkedProg;
    ⊢@{IProp GF} LeanDev.ITree.Iris.wp (spawnScopeMSpecs joinableLinkedProg.fnEnv γt) ⊤
      (joinable_spawn_main ()) (fun r => iprop(⌜r = ()⌝)) := by
  letI : LLBC.Iris.LLBCGS hlc GF := UnsafeAutomation.lpLLBCGS joinableLinkedProg
  dsimp only [joinable_spawn_main, spawnJoinableWorkerExtern, spawnJoinableExtern,
    spawnJoinableSem, joinIntExtern, joinExtern, joinSem,
    LLBC.eraseTyDataLLBC, LLBCSharp.eraseTyData, LLBCSharp.toSymbolicTy]
  let Φ_child : Option LLBC.DataVal → IProp GF := fun opt => iprop(⌜opt = some (.lit (.int 42))⌝)
  wp_apply (wp_spawn_joinable joinableLinkedProg.fnEnv γt "join_worker"
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl joinWorkerDecl) join_worker)
      (.lit (.int 41)) .int Φ_child rfl)
  · iintro %γt_child !>
    simp only [LLBCSharp.wrapFnToSem, LLBCSharp.ofDataTuple, LLBCSharp.ofDataVal,
      LLBCSharp.FunDecl.hasNonStaticMutSignature, LLBCSharp.Ty.hasNonStaticMutBorrows,
      LLBCSharp.wrapReturnData, LLBCSharp.toDataVal,
      LLBCSharp.toSymbolicFunDecl, LLBCSharp.toSymbolicVarTy, LLBCSharp.toSymbolicTy,
      joinWorkerDecl, ENV_JW, Var.of, TypedVar.decl,
      List.map, List.any, List.isEmpty, Bool.or_false, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, ↓reduceDIte]
    dsimp only [join_worker, LLBCSharp.EraseReturn, LLBCSharp.eraseTy]
    erw [LeanDev.ITree.catchUnwind_ret, LeanDev.ITree.bind_ret]
    itree_steps
    imodintro
    ipureintro
    rfl
  · iintro %jid Htok_join
    wp_apply (wp_join_handle joinableLinkedProg.fnEnv γt jid .int .int Φ_child) $$ Htok_join
    iintro %opt HΦ
    icases HΦ with >%hopt
    cases opt with
    | none => simp at hopt
    | some m =>
      dsimp only [Φ_child, Option.map, LLBC.toDataValD, LLBC.toModelVal] at hopt
      injection hopt with h1
      injection h1 with h2
      injection h2 with hm
      subst hm
      simp only [↓reduceIte]
      itree_steps

/-- End-to-end Iris `.NotStuck` `PL` adequacy for the joinable `spawn` + `JoinHandle<Int>`
    demo (`joinable_spawn_main`). -/
theorem joinable_spawn_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "joinable_spawn_main" [])
      (initPLProgRtState joinableLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit .unit]) := by
  let hSS : Nonempty (SpawnScopeGpreS SpawnScopeS) := ⟨instSpawnScopeGpreS_SpawnScopeS⟩
  let instSS : SpawnScopeGpreS SpawnScopeS := chosenSpawnScopeGpreS SpawnScopeS hSS
  refine pl_adequate_unit_of_linkedProg_wp_gen'
    (GF := SpawnScopeS) (lp := joinableLinkedProg) (sig := joinableMainDecl.sig)
    (by decide)
    (fun ef hef => by
      extern_mem_cases
      · exact spawnJoinableExtern_wf "join_worker" .int .int "spawn_joinable_worker"
      · exact joinExtern_wf .int "join_int")
    (fun fd hfd => by
      extern_mem_cases
      · exact ⟨_, rfl, join_worker_borrowChecksSem⟩
      · exact ⟨_, rfl, joinable_spawn_main_borrowChecksSem⟩)
    (fun {inst} γt' =>
      letI : SpawnScopeGpreS SpawnScopeS := instSS
      letI : SpawnGpreS SpawnScopeS := instSS.toSpawnGpreS
      letI : AtomicMutexGpreS SpawnScopeS := instSS.toAtomicMutexGpreS
      letI : LLBC.Iris.LLBCGS .hasLC SpawnScopeS := @UnsafeAutomation.lpLLBCGS .hasLC SpawnScopeS inst SpecE joinableLinkedProg
      spawnScopeMSpecs joinableLinkedProg.fnEnv γt')
    (fun {inst} ef hef => by
      letI : SpawnScopeGpreS SpawnScopeS := instSS
      letI : SpawnGpreS SpawnScopeS := instSS.toSpawnGpreS
      letI : AtomicMutexGpreS SpawnScopeS := instSS.toAtomicMutexGpreS
      letI : LLBC.Iris.LLBCGS .hasLC SpawnScopeS := @UnsafeAutomation.lpLLBCGS .hasLC SpawnScopeS inst SpecE joinableLinkedProg
      have hadt_jh :
          LLBC.Iris.evalAdtSpecSem (joinableLinkedProg.adtEnv (hlc := .hasLC) (GF := SpawnScopeS))
            (joinHandleSpec .int) = joinHandleSemAdtEntry .int := by
        change LLBC.Iris.evalAdtSpecSem (dynSpawnScopeAdtEnv (hlc := .hasLC) (GF := SpawnScopeS))
            (joinHandleSpec .int) = joinHandleSemAdtEntry .int
        rw [dynSpawnScopeAdtEnv_eq hSS]
        exact evalAdtSpecSem_ss_joinHandle .int
      have hspawn : HasSpawnMagicSpecs joinableLinkedProg.fnEnv
          (fun γt => spawnScopeMSpecs joinableLinkedProg.fnEnv γt) :=
        spawnScopeMSpecs_hasSpawn (GF := SpawnScopeS) joinableLinkedProg.fnEnv
      have hjoin : HasJoinMagicSpecs
          (fun γt => spawnScopeMSpecs joinableLinkedProg.fnEnv γt) :=
        spawnScopeMSpecs_hasJoin (GF := SpawnScopeS) joinableLinkedProg.fnEnv
      extern_mem_cases
      · exact spawnJoinable_sound
          (fun γt => spawnScopeMSpecs joinableLinkedProg.fnEnv γt)
          (lp := joinableLinkedProg) (cbName := "join_worker")
          (cb_sig := joinWorkerDecl.sig)
          (cb_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl joinWorkerDecl) join_worker)
          rfl rfl rfl rfl rfl rfl rfl rfl hadt_jh hspawn
      · exact join_sound
          (fun γt => spawnScopeMSpecs joinableLinkedProg.fnEnv γt)
          (lp := joinableLinkedProg) (τ_R := .int) rfl rfl hadt_jh hjoin)
    rfl rfl rfl joinable_spawn_main
    (f_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl joinableMainDecl) joinable_spawn_main)
    rfl
    (wrapFnToSem_nil_unit_eq rfl rfl rfl HEq.rfl)
    (fun {inst} γt => by
      letI : SpawnScopeGpreS SpawnScopeS := instSS
      letI : SpawnGpreS SpawnScopeS := instSS.toSpawnGpreS
      letI : AtomicMutexGpreS SpawnScopeS := instSS.toAtomicMutexGpreS
      exact @wp_joinable_spawn_main .hasLC SpawnScopeS inst instSS γt)


/-! ### Part 8.3: Scoped Threads Sharing `&'env Int`, `&'env mut Int`, and `&'env Mutex<Int>` (`scope_mutex_main`) + `scope_mutex_adequate` -/

abbrev scopeEnv1Ty : LLBC.Ty :=
  .pair (.ref 0 .int) (.pair (.refMut 0 .int) (.ref 0 (.adt (mutexSpec .int))))

abbrev scopeEnv2Ty : LLBC.Ty :=
  .pair (.ref 0 .int) (.ref 0 (.adt (mutexSpec .int)))

def ENV_SW1 : TypedVar := Var.of "env" scopeEnv1Ty
def RX_SW1 : TypedVar := Var.of "rx" (.ref 0 .int)
def RY_SW1 : TypedVar := Var.of "ry" (.refMut 0 .int)
def RM_SW1 : TypedVar := Var.of "rm" (.ref 0 (.adt (mutexSpec .int)))
def XV_SW1 : TypedVar := Var.of "x_val" .int
def YV_SW1 : TypedVar := Var.of "y_val" .int
def BUMP_SW1 : TypedVar := Var.of "bump_res" .int
def RET_SW1 : TypedVar := Var.of "ret" .int

/-- Scoped worker 1: receives `(&'0 Int, (&'0 mut Int, &'0 Mutex<Int>))`, reads `x`,
    mutates `*y += x`, increments the shared `Mutex<Int>` by `7`, and returns the result. -/
def scopeWorker1Decl : LLBC.FunDecl :=
  { name := "scope_worker1"
    regions := [0]
    params := [ENV_SW1.decl]
    locals := [RX_SW1.decl, RY_SW1.decl, RM_SW1.decl, XV_SW1.decl, YV_SW1.decl, BUMP_SW1.decl]
    retVar := RET_SW1
    retTy := .int
    body := seq [
      RX_SW1.assign_to ((ENV_SW1.field Fst).moved),
      RY_SW1.assign_to (((ENV_SW1.field Snd).field Fst).moved),
      RM_SW1.assign_to (((ENV_SW1.field Snd).field Snd).moved),
      XV_SW1.assign_to (RX_SW1.deref.copied),
      YV_SW1.assign_to (RY_SW1.deref.copied),
      RY_SW1.deref.assign_to (YV_SW1.copied.add XV_SW1.copied),
      call BUMP_SW1 "mutex_with_lock_bump" [RM_SW1.moved, i 7],
      RET_SW1.assign_to (i 1),
      ret
    ] }

def ENV_SW2 : TypedVar := Var.of "env" scopeEnv2Ty
def RX_SW2 : TypedVar := Var.of "rx" (.ref 0 .int)
def RM_SW2 : TypedVar := Var.of "rm" (.ref 0 (.adt (mutexSpec .int)))
def XV_SW2 : TypedVar := Var.of "x_val" .int
def C_SW2 : TypedVar := Var.of "c" .bool
def BUMP_SW2 : TypedVar := Var.of "bump_res" .int
def RET_SW2 : TypedVar := Var.of "ret" .int

/-- Scoped worker 2: receives `(&'0 Int, &'0 Mutex<Int>)`, asserts `*x == 10`,
    concurrently increments the shared `Mutex<Int>` by `23`, and returns the result. -/
def scopeWorker2Decl : LLBC.FunDecl :=
  { name := "scope_worker2"
    regions := [0]
    params := [ENV_SW2.decl]
    locals := [RX_SW2.decl, RM_SW2.decl, XV_SW2.decl, C_SW2.decl, BUMP_SW2.decl]
    retVar := RET_SW2
    retTy := .int
    body := seq [
      RX_SW2.assign_to ((ENV_SW2.field Fst).moved),
      RM_SW2.assign_to ((ENV_SW2.field Snd).moved),
      XV_SW2.assign_to (RX_SW2.deref.copied),
      C_SW2.assign_to (XV_SW2.copied.eq (i 10)),
      assert_ C_SW2.copied,
      call BUMP_SW2 "mutex_with_lock_bump" [RM_SW2.moved, i 23],
      RET_SW2.assign_to (i 2),
      ret
    ] }

def VAL_BL : TypedVar := Var.of "val" (.refMut 0 .int)
def ENV_BL : TypedVar := Var.of "env" .int
def V_BL : TypedVar := Var.of "v_cur" .int
def RET_BL : TypedVar := Var.of "ret" .int

def bumpLockedDecl : LLBC.FunDecl :=
  { name := "bump_locked"
    regions := [0]
    params := [VAL_BL.decl, ENV_BL.decl]
    locals := [V_BL.decl]
    retVar := RET_BL
    retTy := .int
    body := seq [
      V_BL.assign_to (VAL_BL.toPlace.deref.copied),
      (VAL_BL.toPlace.deref).assign_to (V_BL.copied.add ENV_BL.copied),
      RET_BL.assign_to (VAL_BL.toPlace.deref.copied),
      ret
    ] }

def scopeWorkersExtern : ExternFun SpecE :=
  scope2Extern 0 "scope_worker1" "scope_worker2" scopeEnv1Ty scopeEnv2Ty .int .int "scope_workers"

def mutexWithLockBumpSig : LLBC.FunSig :=
  mutexWithLockSig .int [] .int .int "mutex_with_lock_bump"

def X_SM : TypedVar := Var.of "x" .int
def Y_SM : TypedVar := Var.of "y" .int
def M_SM : TypedVar := Var.of "m" (.adt (mutexSpec .int))
def RX1_SM : TypedVar := Var.of "rx1" (.ref 0 .int)
def RY_SM : TypedVar := Var.of "ry" (.refMut 0 .int)
def RM1_SM : TypedVar := Var.of "rm1" (.ref 0 (.adt (mutexSpec .int)))
def RX2_SM : TypedVar := Var.of "rx2" (.ref 0 .int)
def RM2_SM : TypedVar := Var.of "rm2" (.ref 0 (.adt (mutexSpec .int)))
def P_INNER_SM : TypedVar := Var.of "p_inner" (.pair (.refMut 0 .int) (.ref 0 (.adt (mutexSpec .int))))
def ENV1_SM : TypedVar := Var.of "env1" scopeEnv1Ty
def ENV2_SM : TypedVar := Var.of "env2" scopeEnv2Ty
def PAIR_SM : TypedVar := Var.of "pair_res" (.pair .int .int)
def C_SM : TypedVar := Var.of "c" .bool
def FIN_SM : TypedVar := Var.of "fin" .int
def RET_SM : TypedVar := Var.of "ret" .unit

/-- Main client for `thread::scope`: shares `&x` (`10`), `&mut y` (`20`), and `&Mutex::new(100)`
    across two concurrent scoped threads, then checks `y == 30`, `x == 10`, and `fin == 130`. -/
def scopeMutexMainDecl : LLBC.FunDecl :=
  { name := "scope_mutex_main"
    regions := []
    params := []
    locals := [X_SM.decl, Y_SM.decl, M_SM.decl, RX1_SM.decl, RY_SM.decl, RM1_SM.decl,
      RX2_SM.decl, RM2_SM.decl, P_INNER_SM.decl, ENV1_SM.decl, ENV2_SM.decl,
      PAIR_SM.decl, C_SM.decl, FIN_SM.decl]
    retVar := RET_SM
    retTy := .unit
    body := seq [
      X_SM.assign_to (i 10),
      Y_SM.assign_to (i 20),
      call M_SM "mutex_new" [i 100],
      RX1_SM.assign_to (X_SM.borrowed Shr),
      RY_SM.assign_to (Y_SM.borrowed Mut),
      RM1_SM.assign_to (M_SM.borrowed Shr),
      P_INNER_SM.assign_to (p RY_SM.moved RM1_SM.moved),
      ENV1_SM.assign_to (p RX1_SM.moved P_INNER_SM.moved),
      RX2_SM.assign_to (X_SM.borrowed Shr),
      RM2_SM.assign_to (M_SM.borrowed Shr),
      ENV2_SM.assign_to (p RX2_SM.moved RM2_SM.moved),
      call PAIR_SM "scope_workers" [ENV1_SM.moved, ENV2_SM.moved],
      C_SM.assign_to (Y_SM.copied.eq (i 30)),
      assert_ C_SM.copied,
      C_SM.assign_to (X_SM.copied.eq (i 10)),
      assert_ C_SM.copied,
      call FIN_SM "mutex_into_inner" [M_SM.moved],
      C_SM.assign_to (FIN_SM.copied.eq (i 130)),
      assert_ C_SM.copied,
      RET_SM.assign_to u,
      ret
    ] }

def scopeMutexSymProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg [bumpLockedDecl, scopeWorker1Decl, scopeWorker2Decl, scopeMutexMainDecl] ++
    [scopeWorkersExtern.sig, mutexNewSig .int, mutexIntoInnerSig .int, mutexWithLockBumpSig].map
      LLBC.FunSig.toSymbolicStub

#compile_llbc (eff := SpecE)
  (fnEnv := fun _ => none)
  scopeMutexSymProg
  (LLBCSharp.toSymbolicFunDecl bumpLockedDecl)

theorem wp_bump_locked {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] (MSpecs : MagicSpecs GF SpecE) (v delta : Int) :
    ⊢@{IProp GF} LeanDev.ITree.Iris.wp MSpecs ⊤ (bump_locked (v, delta))
      (fun res => iprop(⌜res.1 = v + delta⌝ ∗
        LeanDev.ITree.Iris.wp MSpecs ⊤ (res.2 ()) (fun v' => iprop(⌜v' = v + delta⌝)))) := by
  dsimp only [bump_locked]
  itree_steps
  imodintro
  isplitl []
  · ipureintro; trivial
  · itree_steps

def mutexWithLockBumpExtern : ExternFun SpecE :=
  mutexWithLockExtern .int [] .int .int "bump_locked" "mutex_with_lock_bump"
    (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bumpLockedDecl) bump_locked)

def scopeMutexExternFuns : List (ExternFun SpecE) :=
  [ scopeWorkersExtern,
    mutexNewExtern .int,
    mutexIntoInnerExtern .int,
    mutexWithLockBumpExtern ]

noncomputable def scopeExternFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [ ("scope_workers", scopeWorkersExtern.fSem),
      ("mutex_new", (mutexNewExtern .int).fSem),
      ("mutex_into_inner", (mutexIntoInnerExtern .int).fSem),
      ("mutex_with_lock_bump", mutexWithLockBumpExtern.fSem) ]
    fun _ => none

theorem scopeWorker1Sem_isSome :
    (LLBCSharp.synthesizeFunSemWithCertITree? [] [] (fun _ _ => none) scopeMutexSymProg
      scopeExternFnEnv (LLBCSharp.toSymbolicFunDecl scopeWorker1Decl) 200).isSome = Bool.true := by
  rfl

noncomputable def scopeWorker1Sem : LLBCSharp.FnSem SpecE :=
  (LLBCSharp.synthesizeFunSemWithCertITree? [] [] (fun _ _ => none) scopeMutexSymProg
    scopeExternFnEnv (LLBCSharp.toSymbolicFunDecl scopeWorker1Decl) 200).get
    scopeWorker1Sem_isSome

theorem scopeWorker2Sem_isSome :
    (LLBCSharp.synthesizeFunSemWithCertITree? [] [] (fun _ _ => none) scopeMutexSymProg
      scopeExternFnEnv (LLBCSharp.toSymbolicFunDecl scopeWorker2Decl) 200).isSome = Bool.true := by
  rfl

noncomputable def scopeWorker2Sem : LLBCSharp.FnSem SpecE :=
  (LLBCSharp.synthesizeFunSemWithCertITree? [] [] (fun _ _ => none) scopeMutexSymProg
    scopeExternFnEnv (LLBCSharp.toSymbolicFunDecl scopeWorker2Decl) 200).get
    scopeWorker2Sem_isSome

theorem scopeMutexMainSem_isSome :
    (LLBCSharp.synthesizeFunSemWithCertITree? [] [] (fun _ _ => none) scopeMutexSymProg
      scopeExternFnEnv (LLBCSharp.toSymbolicFunDecl scopeMutexMainDecl) 200).isSome = Bool.true := by
  rfl

noncomputable def scopeMutexMainSem : LLBCSharp.FnSem SpecE :=
  (LLBCSharp.synthesizeFunSemWithCertITree? [] [] (fun _ _ => none) scopeMutexSymProg
    scopeExternFnEnv (LLBCSharp.toSymbolicFunDecl scopeMutexMainDecl) 200).get
    scopeMutexMainSem_isSome

noncomputable def scopeMutexLinkedProg : LinkedProg SpecE :=
  { externFuns := scopeMutexExternFuns
    safeFuns :=
      [bumpLockedDecl, scopeWorker1Decl, scopeWorker2Decl, scopeMutexMainDecl]
    safeFnEnv := LLBCSharp.buildFnEnv
      [ ("bump_locked",
          LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bumpLockedDecl)
            bump_locked),
        ("scope_worker1", scopeWorker1Sem),
        ("scope_worker2", scopeWorker2Sem),
        ("scope_mutex_main", scopeMutexMainSem) ]
      fun _ => none
    adtEnv := fun {_ _ _} => dynSpawnScopeAdtEnv
    adtEnv_wf := fun {_ _ _} => dynSpawnScopeAdtEnv_wf }

theorem bump_locked_scope_borrowChecksSem :
    LLBCSharp.BorrowChecksSem scopeMutexLinkedProg.toSymbolicProg scopeMutexLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl bumpLockedDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bumpLockedDecl) bump_locked) := by
  refine LLBCSharp.BorrowChecksSem.congr_fnEnv (fun fn hc => ?_)
    bump_locked_borrow_checks.to_borrowChecksSem
  have hmem := LLBCSharp.Stmt.callsFun?_mem_calledFuns _ fn hc
  have hall : (LLBCSharp.toSymbolicFunDecl bumpLockedDecl).body.calledFuns = [] := by decide
  rw [hall] at hmem; cases hmem

theorem scope_worker1_borrowChecksSem :
    LLBCSharp.BorrowChecksSem scopeMutexLinkedProg.toSymbolicProg scopeMutexLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl scopeWorker1Decl) scopeWorker1Sem := by
  refine LLBCSharp.BorrowChecksSem.congr_fnEnv (fun fn hc => ?_)
    (LLBCSharp.borrowChecksSem_of_synthesizeFunSemWithCertITree?
      (Option.some_get scopeWorker1Sem_isSome).symm)
  have hfn : fn = "mutex_with_lock_bump" := by
    have hmem := LLBCSharp.Stmt.callsFun?_mem_calledFuns _ fn hc
    have hall : ∀ x ∈ (LLBCSharp.toSymbolicFunDecl scopeWorker1Decl).body.calledFuns,
        x = "mutex_with_lock_bump" := by decide
    exact hall fn hmem
  subst hfn; rfl

theorem scope_worker2_borrowChecksSem :
    LLBCSharp.BorrowChecksSem scopeMutexLinkedProg.toSymbolicProg scopeMutexLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl scopeWorker2Decl) scopeWorker2Sem := by
  refine LLBCSharp.BorrowChecksSem.congr_fnEnv (fun fn hc => ?_)
    (LLBCSharp.borrowChecksSem_of_synthesizeFunSemWithCertITree?
      (Option.some_get scopeWorker2Sem_isSome).symm)
  have hfn := LLBCSharp.Stmt.callsFun?_mem_calledFuns _ fn hc
  have hall : ∀ x ∈ (LLBCSharp.toSymbolicFunDecl scopeWorker2Decl).body.calledFuns,
      x = "mutex_with_lock_bump" := by decide
  rw [hall fn hfn]; rfl

theorem scope_mutex_main_borrowChecksSem :
    LLBCSharp.BorrowChecksSem scopeMutexLinkedProg.toSymbolicProg scopeMutexLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl scopeMutexMainDecl) scopeMutexMainSem := by
  refine LLBCSharp.BorrowChecksSem.congr_fnEnv (fun fn hc => ?_)
    (LLBCSharp.borrowChecksSem_of_synthesizeFunSemWithCertITree?
      (Option.some_get scopeMutexMainSem_isSome).symm)
  have hfn := LLBCSharp.Stmt.callsFun?_mem_calledFuns _ fn hc
  have hall : ∀ x ∈ (LLBCSharp.toSymbolicFunDecl scopeMutexMainDecl).body.calledFuns,
      x = "mutex_new" ∨ x = "scope_workers" ∨ x = "mutex_into_inner" := by decide
  rcases hall fn hfn with rfl | rfl | rfl <;> rfl

/-- GhostVar invariant predicate for unlocked `Mutex<Int>` in `scope_mutex_main`. -/
def scopeMutexPred {GF : BundledGFunctors} [SpawnScopeGpreS GF]
    (γ_c1 γ_c2 γ_sum : GName) (hv : LLBC.DataVal) : IProp GF :=
  iprop(∃ c1 c2 sum : Int,
    ⌜hv = .lit (.int sum) ∧ sum = 100 + c1 + c2⌝ ∗
    (γ_c1 ↪VAR{.own (1 : Qp).half} c1) ∗
    (γ_c2 ↪VAR{.own (1 : Qp).half} c2) ∗
    (γ_sum ↪VAR{.own (1 : Qp)} sum))

/-- GhostVar invariant predicate while `Mutex<Int>` is locked in `scope_mutex_main`. -/
def scopeMutexLockInv {GF : BundledGFunctors} [SpawnScopeGpreS GF]
    (γ_c1 γ_c2 γ_sum : GName) : IProp GF :=
  iprop(∃ c1 c2 sum : Int,
    ⌜sum = 100 + c1 + c2⌝ ∗
    (γ_c1 ↪VAR{.own (1 : Qp).half} c1) ∗
    (γ_c2 ↪VAR{.own (1 : Qp).half} c2) ∗
    (γ_sum ↪VAR{.own (1 : Qp).half} sum))

local instance instTimelessScopeMutexPred {GF : BundledGFunctors} [SpawnScopeGpreS GF]
    (γ_c1 γ_c2 γ_sum : GName) (hv : LLBC.DataVal) :
    BI.Timeless (PROP := IProp GF) (scopeMutexPred γ_c1 γ_c2 γ_sum hv) := by
  unfold scopeMutexPred; infer_instance

local instance instTimelessScopeMutexLockInv {GF : BundledGFunctors} [SpawnScopeGpreS GF]
    (γ_c1 γ_c2 γ_sum : GName) :
    BI.Timeless (PROP := IProp GF) (scopeMutexLockInv γ_c1 γ_c2 γ_sum) := by
  unfold scopeMutexLockInv; infer_instance

private theorem ghost_var_split_half {GF : BundledGFunctors} {A : Type} [GhostVarG GF A]
    (γ : GName) (a : A) :
    (γ ↪VAR{.own (1 : Qp)} a : IProp GF) ⊣⊢
      (γ ↪VAR{.own (1 : Qp).half} a) ∗ (γ ↪VAR{.own (1 : Qp).half} a) :=
  fractional_half_split (fun q : Qp => (γ ↪VAR{.own q} a : IProp GF)) (1 : Qp)

private theorem wp_mutex_new_scope {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [SpawnScopeGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId) (hv : LLBC.DataVal) :
    ⊢@{IProp GF} LeanDev.ITree.Iris.wp
      (spawnScopeMSpecsWith mutexScopeMagicSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
      (SpecE.call "mutex" "new" [hv] (.data (.adt "Mutex" .nat)))
      (fun mid : Nat => mutexModel mid hv) := by
  erw [MagicSpecs.wp_specE_call]
  dsimp only [spawnScopeMSpecsWith]
  iapply (MagicSpecs.ofDomainsFix_base (spawnScopeBaseWith mutexScopeMagicSpecs)
    (spawnScopeExtra fnEnv) γt)
  dsimp only [spawnScopeBaseWith, mutexScopeMagicSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare]
  simp only [show ¬ (("mutex" : String) = "atomic") by decide, ↓reduceIte]
  erw [show mutexScopeHoare ⟨"mutex", "new", [hv], none, .data (.adt "Mutex" .nat)⟩ =
      { Idx := Unit, Pre := fun _ => iprop(True), Post := fun _ (mid : Nat) => mutexModel mid hv } from rfl]
  dsimp only
  imodintro
  iexists ()
  isplitl []; · itrivial
  iintro %mid Hmod
  imodintro
  iexact Hmod

private theorem wp_mutex_into_inner_scope {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [SpawnScopeGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (mid : Nat) (γ_u : GName) (P : LLBC.DataVal → IProp GF) (L_inv : IProp GF)
    (τ_D : LLBC.DataTy) :
    □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u (scopeMutexBody mid P L_inv) -∗
      CancelableInvariant.own γ_u 1 -∗
      LeanDev.ITree.Iris.wp
        (spawnScopeMSpecsWith mutexScopeMagicSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (SpecE.call "mutex" "into_inner" [.adt "Mutex" (.nat mid)] (.data τ_D))
        (fun r => P (LLBC.toDataValD τ_D r)) := by
  iintro #Hcinv Ho_u
  erw [MagicSpecs.wp_specE_call]
  dsimp only [spawnScopeMSpecsWith]
  iapply (MagicSpecs.ofDomainsFix_base (spawnScopeBaseWith mutexScopeMagicSpecs)
    (spawnScopeExtra fnEnv) γt)
  dsimp only [spawnScopeBaseWith, mutexScopeMagicSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare]
  simp only [show ¬ (("mutex" : String) = "atomic") by decide, ↓reduceIte]
  erw [show mutexScopeHoare ⟨"mutex", "into_inner", [.adt "Mutex" (.nat mid)], none, .data τ_D⟩ =
      { Idx := LLBC.DataVal ⊕ MutexIntoInnerIdx GF
        Pre := Sum.elim
          (fun hv => mutexModel mid hv)
          (fun idx => iprop(
            □ CancelableInvariant.cinv (userScopeN .@ mid) idx.γ_u
                (scopeMutexBody mid idx.P idx.L_inv) ∗
            CancelableInvariant.own idx.γ_u 1))
        Post := fun x r => Sum.elim
          (fun hv => iprop(⌜LLBC.toDataValD τ_D r = hv⌝))
          (fun idx => idx.P (LLBC.toDataValD τ_D r)) x } from rfl]
  dsimp only
  let idx_into : MutexIntoInnerIdx GF := { γ_u := γ_u, P := P, L_inv := L_inv }
  imodintro
  iexists (.inr idx_into)
  isplitl [Ho_u]
  · dsimp only [Sum.elim, idx_into]
    isplitl []; · iexact Hcinv
    iexact Ho_u
  · iintro %r_fin Hpost
    irevert Hpost; dsimp only [Sum.elim, idx_into]; iintro Hpost
    imodintro; iexact Hpost

private theorem wp_mutex_acquire_scope {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [SpawnScopeGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (mid : Nat) (γ_u : GName) (q_u : Qp)
    (P : LLBC.DataVal → IProp GF) (L_inv : IProp GF) (R : LLBC.DataVal → IProp GF)
    (ht_P : ∀ hv, BI.Timeless (P hv)) (ht_L : BI.Timeless L_inv)
    (τ_D : LLBC.DataTy) :
    □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u (scopeMutexBody mid P L_inv) -∗
      CancelableInvariant.own γ_u q_u -∗
      (∀ hv, P hv ==∗ L_inv ∗ R hv) -∗
      LeanDev.ITree.Iris.wp
        (spawnScopeMSpecsWith mutexScopeMagicSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (SpecE.call "mutex" "acquire" [.adt "Mutex" (.nat mid)] (.data τ_D))
        (fun r => iprop(CancelableInvariant.own γ_u q_u ∗ ∃ hv, ⌜LLBC.toDataValD τ_D r = hv⌝ ∗ R hv)) := by
  iintro #Hcinv Ho_u Hvs
  erw [MagicSpecs.wp_specE_call]
  dsimp only [spawnScopeMSpecsWith]
  iapply (MagicSpecs.ofDomainsFix_base (spawnScopeBaseWith mutexScopeMagicSpecs)
    (spawnScopeExtra fnEnv) γt)
  dsimp only [spawnScopeBaseWith, mutexScopeMagicSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare]
  simp only [show ¬ (("mutex" : String) = "atomic") by decide, ↓reduceIte]
  erw [show mutexScopeHoare ⟨"mutex", "acquire", [.adt "Mutex" (.nat mid)], none, .data τ_D⟩ =
      { Idx := MutexLockAcquireIdx GF
        Pre := fun idx => iprop(
          □ CancelableInvariant.cinv (userScopeN .@ mid) idx.γ_u (scopeMutexBody mid idx.P idx.L_inv) ∗
          CancelableInvariant.own idx.γ_u idx.q_u ∗
          (∀ hv, idx.P hv ==∗ idx.L_inv ∗ idx.R hv))
        Post := fun idx r => iprop(
          CancelableInvariant.own idx.γ_u idx.q_u ∗
          ∃ hv, ⌜LLBC.toDataValD τ_D r = hv⌝ ∗ idx.R hv) } from rfl]
  dsimp only
  let idx_acq : MutexLockAcquireIdx GF :=
    { γ_u := γ_u, q_u := q_u, P := P, L_inv := L_inv, R := R, ht_P := ht_P, ht_L := ht_L }
  imodintro
  iexists idx_acq
  isplitl [Ho_u Hvs]
  · isplitl []; · iexact Hcinv
    iframe Ho_u Hvs
  · iintro %r_old Hpost
    imodintro; iexact Hpost

private theorem wp_mutex_release_scope {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [SpawnScopeGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (mid : Nat) (γ_u : GName) (q_u : Qp)
    (P : LLBC.DataVal → IProp GF) (L_inv Q_rel S_out : IProp GF)
    (ht_P : ∀ hv, BI.Timeless (P hv)) (ht_L : BI.Timeless L_inv)
    (hv' : LLBC.DataVal) :
    □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u (scopeMutexBody mid P L_inv) -∗
      CancelableInvariant.own γ_u q_u -∗
      Q_rel -∗
      (Q_rel -∗ L_inv ==∗ P hv' ∗ S_out) -∗
      LeanDev.ITree.Iris.wp
        (spawnScopeMSpecsWith mutexScopeMagicSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (SpecE.call "mutex" "release" [.adt "Mutex" (.nat mid), hv'] (.data .unit))
        (fun _ : Unit => iprop(CancelableInvariant.own γ_u q_u ∗ S_out)) := by
  iintro #Hcinv Ho_u HQ Hvs
  erw [MagicSpecs.wp_specE_call]
  dsimp only [spawnScopeMSpecsWith]
  iapply (MagicSpecs.ofDomainsFix_base (spawnScopeBaseWith mutexScopeMagicSpecs)
    (spawnScopeExtra fnEnv) γt)
  dsimp only [spawnScopeBaseWith, mutexScopeMagicSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare]
  simp only [show ¬ (("mutex" : String) = "atomic") by decide, ↓reduceIte]
  erw [show mutexScopeHoare ⟨"mutex", "release", [.adt "Mutex" (.nat mid), hv'], none, .data .unit⟩ =
      { Idx := MutexLockReleaseIdx GF
        Pre := fun idx => iprop(
          □ CancelableInvariant.cinv (userScopeN .@ mid) idx.γ_u (scopeMutexBody mid idx.P idx.L_inv) ∗
          CancelableInvariant.own idx.γ_u idx.q_u ∗
          idx.Q_rel ∗
          (idx.Q_rel -∗ idx.L_inv ==∗ idx.P hv' ∗ idx.S_out))
        Post := fun idx (_ : Unit) => iprop(
          CancelableInvariant.own idx.γ_u idx.q_u ∗ idx.S_out) } from rfl]
  dsimp only
  let idx_rel : MutexLockReleaseIdx GF :=
    { γ_u := γ_u, q_u := q_u, P := P, L_inv := L_inv, Q_rel := Q_rel, S_out := S_out,
      ht_P := ht_P, ht_L := ht_L }
  imodintro
  iexists idx_rel
  isplitl [Ho_u HQ Hvs]
  · isplitl []; · iexact Hcinv
    iframe Ho_u HQ Hvs
  · iintro %_ Hpost
    imodintro; iexact Hpost

private theorem wp_scope2_ok {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [SpawnScopeGpreS GF]
    (mutexSpecs : MagicSpecs GF SpecE) (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (hm1 hm2 : Bool) (cb1 cb2 : LLBC.FunName) (cb1_sem cb2_sem : LLBCSharp.FnSem SpecE)
    (hv1 hv2 : LLBC.DataVal)
    (Φ1_ok Φ2_ok : LLBC.DataVal × List LLBC.DataVal → IProp GF)
    (hcb1 : fnEnv cb1 = some cb1_sem) (hcb2 : fnEnv cb2 = some cb2_sem) :
    ⊢@{IProp GF}
      (∀ γt1 : LLBC.ThreadId,
        ▷ LeanDev.ITree.Iris.wp (spawnScopeMSpecsWith mutexSpecs fnEnv γt1) ⊤
            (scopeBranchITree hm1 cb1_sem hv1) Φ1_ok) -∗
        (∀ γt2 : LLBC.ThreadId,
          ▷ LeanDev.ITree.Iris.wp (spawnScopeMSpecsWith mutexSpecs fnEnv γt2) ⊤
              (scopeBranchITree hm2 cb2_sem hv2) Φ2_ok) -∗
        LeanDev.ITree.Iris.wp (spawnScopeMSpecsWith mutexSpecs fnEnv γt) ⊤
          (SpecE.call "scope" "scope2" [.adt cb1 (.bool hm1), hv1, .adt cb2 (.bool hm2), hv2] .scopeJoin)
          (fun opt => iprop(∃ r1 retHVs1 r2 retHVs2,
            ⌜opt = some [(r1, retHVs1), (r2, retHVs2)]⌝ ∗ Φ1_ok (r1, retHVs1) ∗ Φ2_ok (r2, retHVs2))) := by
  iintro Hw1 Hw2
  erw [MagicSpecs.wp_specE_call]
  dsimp only [spawnScopeMSpecsWith]
  iapply (MagicSpecs.ofDomainsFix_extra (spawnScopeBaseWith mutexSpecs)
    (spawnScopeExtra fnEnv) γt)
  dsimp only [spawnScopeExtra]
  simp only [show ¬ (("scope" : String) = "spawn") by decide, ↓reduceIte]
  dsimp only [scopeExtraSpecs, magicSpecsOfCont, scopeContTbl]
  rw [condContSpec_run]
  simp only [↓reduceIte]
  rw [optContSpec_run, hcb1]
  dsimp only
  rw [optContSpec_run, hcb2]
  dsimp only [scope2ContSpec]
  let Φ1 : Option (LLBC.DataVal × List LLBC.DataVal) → IProp GF := fun opt =>
    match opt with | none => iprop(False) | some x => Φ1_ok x
  let Φ2 : Option (LLBC.DataVal × List LLBC.DataVal) → IProp GF := fun opt =>
    match opt with | none => iprop(False) | some x => Φ2_ok x
  imodintro
  iexists Φ1, Φ2
  isplitl [Hw1]; · iexact Hw1
  isplitl [Hw2]; · iexact Hw2
  isplit
  · iintro %r1 %retHVs1 %r2 %retHVs2 H1 H2
    imodintro
    iexists r1, retHVs1, r2, retHVs2
    isplit; · ipureintro; rfl
    iframe H1 H2
  isplit
  · iintro %r1 %retHVs1 _ Hfalse
    iexfalso; iexact Hfalse
  isplit
  · iintro %r2 %retHVs2 Hfalse _
    iexfalso; iexact Hfalse
  · iintro Hfalse _
    iexfalso; iexact Hfalse

private theorem wp_mutex_with_lock_bump_scope {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [SpawnScopeGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (mid : Nat) (γ_u γ_c1 γ_c2 γ_sum : GName) (q_u : Qp) (w1 : Bool) :
    let γ_mine := if w1 then γ_c1 else γ_c2
    let delta : Int := if w1 then 7 else 23
    □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u
        (scopeMutexBody mid (scopeMutexPred γ_c1 γ_c2 γ_sum) (scopeMutexLockInv γ_c1 γ_c2 γ_sum)) -∗
      CancelableInvariant.own γ_u q_u -∗
      (γ_mine ↪VAR{.own (1 : Qp).half} (0 : Int)) -∗
      LeanDev.ITree.Iris.wp
        (spawnScopeMSpecsWith mutexScopeMagicSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (mutexWithLockBumpExtern.fSem [.adt "Mutex" (.nat mid), .lit (.int delta)])
        (fun
          | .inl res => iprop(
            ⌜∃ n : Int, res.1 = .lit (.int n)⌝ ∗
            ⌜res.2 = []⌝ ∗
            CancelableInvariant.own γ_u q_u ∗
            (γ_mine ↪VAR{.own (1 : Qp).half} delta))
          | .inr _ => iprop(False)) := by
  intro γ_mine delta
  iintro #Hcinv Ho_u Hmine
  dsimp only [mutexWithLockBumpExtern, mutexWithLockExtern,
    mutexWithLockSem, LLBC.eraseTyDataLLBC]
  let R : LLBC.DataVal → IProp GF := fun hv =>
    iprop(∃ sum : Int, ⌜hv = .lit (.int sum)⌝ ∗ (γ_sum ↪VAR{.own (1 : Qp).half} sum))
  wp_apply (wp_mutex_acquire_scope fnEnv γt mid γ_u q_u
      (scopeMutexPred γ_c1 γ_c2 γ_sum) (scopeMutexLockInv γ_c1 γ_c2 γ_sum) R
      (instTimelessScopeMutexPred γ_c1 γ_c2 γ_sum)
      (instTimelessScopeMutexLockInv γ_c1 γ_c2 γ_sum) .int) $$ Hcinv Ho_u []
  · iintro %hv HP
    iunfold scopeMutexPred at HP
    icases HP with ⟨%c1, %c2, %sum, ⟨%hv_eq, %hsum_eq⟩, Hc1, Hc2, Hsum⟩
    icases (ghost_var_split_half γ_sum sum).mp $$ Hsum with ⟨Hsum1, Hsum2⟩
    imodintro
    isplitl [Hc1 Hc2 Hsum1]
    · iunfold scopeMutexLockInv; iexists c1, c2, sum
      isplit; · ipureintro; exact hsum_eq
      iframe Hc1 Hc2 Hsum1
    · iexists sum; isplit; · ipureintro; exact hv_eq
      iexact Hsum2
  · iintro %r_old ⟨Ho_u, %hv, %hr_eq, %sum, %hv_sum, Hsum_h⟩
    rw [← hr_eq] at hv_sum
    injection hv_sum with hlit
    injection hlit with heq_r
    subst heq_r
    dsimp only
    have hcb_eq :
        LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bumpLockedDecl)
          bump_locked [LLBC.toDataValD .int r_old, .lit (.int delta)] =
        ITree.bind (bump_locked (r_old, delta)) fun r =>
          .ret (.inl (.lit (.int r.1), [fun _ => ITree.bind (r.2 ()) fun v => .ret [.lit (.int v)]])) := rfl
    erw [hcb_eq]
    wp_apply (wp_bump_locked _ r_old delta)
    iintro %res ⟨%hres1, Hk_cb⟩
    rcases res with ⟨v_new, k_cb⟩
    dsimp only at hres1 ⊢
    subst hres1
    try simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasNonStaticMutBorrows,
      Bool.false_eq_true, ↓reduceIte]
    wp_apply Hk_cb
    iintro %v' %hv'
    subst hv'
    wp_apply (wp_mutex_release_scope fnEnv γt mid γ_u q_u
        (scopeMutexPred γ_c1 γ_c2 γ_sum) (scopeMutexLockInv γ_c1 γ_c2 γ_sum)
        iprop((γ_mine ↪VAR{.own (1 : Qp).half} (0 : Int)) ∗ (γ_sum ↪VAR{.own (1 : Qp).half} r_old))
        iprop(γ_mine ↪VAR{.own (1 : Qp).half} delta)
        (instTimelessScopeMutexPred γ_c1 γ_c2 γ_sum)
        (instTimelessScopeMutexLockInv γ_c1 γ_c2 γ_sum) (.lit (.int (r_old + delta))))
      $$ Hcinv Ho_u [Hmine Hsum_h] []
    · iframe Hmine Hsum_h
    · iintro ⟨Hmine_r, Hsum_r⟩ HL
      iunfold scopeMutexLockInv at HL
      icases HL with ⟨%c1, %c2, %sum', %hsum_eq, Hc1_l, Hc2_l, Hsum_l⟩
      icases _root_.Iris.ghost_var_agree $$ Hsum_r Hsum_l with %heq_sum
      subst heq_sum
      imod (_root_.Iris.ghost_var_update_halves (r_old + delta)) $$ Hsum_r Hsum_l with ⟨Hsum_r', Hsum_l'⟩
      ihave Hsum_full : (γ_sum ↪VAR{.own (1 : Qp)} (r_old + delta)) $$ [Hsum_r' Hsum_l']
      · iapply (ghost_var_split_half γ_sum (r_old + delta)).mpr; iframe Hsum_r' Hsum_l'
      cases w1
      · irevert Hmine_r; dsimp only [γ_mine, delta]
        simp only [Bool.false_eq_true, ↓reduceIte]; iintro Hmine_r
        icases _root_.Iris.ghost_var_agree $$ Hmine_r Hc2_l with %heq_c2
        subst heq_c2
        imod (_root_.Iris.ghost_var_update_halves (23 : Int)) $$ Hmine_r Hc2_l with ⟨Hc2_r', Hc2_l'⟩
        imodintro
        isplitl [Hc1_l Hc2_l' Hsum_full]
        · iunfold scopeMutexPred
          iexists c1, 23, (r_old + 23)
          isplit; · ipureintro; exact ⟨rfl, by omega⟩
          iframe Hc1_l Hc2_l' Hsum_full
        · iexact Hc2_r'
      · irevert Hmine_r; dsimp only [γ_mine, delta]
        simp only [↓reduceIte]; iintro Hmine_r
        icases _root_.Iris.ghost_var_agree $$ Hmine_r Hc1_l with %heq_c1
        subst heq_c1
        imod (_root_.Iris.ghost_var_update_halves (7 : Int)) $$ Hmine_r Hc1_l with ⟨Hc1_r', Hc1_l'⟩
        imodintro
        isplitl [Hc1_l' Hc2_l Hsum_full]
        · iunfold scopeMutexPred
          iexists 7, c2, (r_old + 7)
          isplit; · ipureintro; exact ⟨rfl, by omega⟩
          iframe Hc1_l' Hc2_l Hsum_full
        · iexact Hc1_r'
    · iintro %_ ⟨Ho_u, Hmine'⟩
      itree_steps
      imodintro
      isplit; · ipureintro; exact ⟨r_old + delta, rfl⟩
      isplit; · ipureintro; trivial
      iframe Ho_u Hmine'

local macro "llbc_simp" : tactic =>
  `(tactic|
    simp only [LeanDev.ITree.bind_ret, LeanDev.ITree.bind_later, LeanDev.ITree.bind_vis,
      LeanDev.ITree.bind_ret_right, LeanDev.ITree.bind_assoc,
      LLBCSharp.applyAssignITree, LLBCSharp.applyCallSymbolicITree,
      LLBCSharp.applyCallSymbolicWithPanicITree, LLBCSharp.runCallOkBranch,
      LLBCSharp.postReorgPanicBranchITree,
      LLBCSharp.finalContITree, LLBCSharp.finalContPanicITree,
      LLBCSharp.bindCallPanicBacksFor, LLBCSharp.bindCallPanicBacksNestedAux,
      LLBCSharp.translateRvalITree, LLBCSharp.translateOperandITree,
      LLBCSharp.translatePlaceITree, LLBCSharp.translatePlaceUpdateITree,
      LLBCSharp.bindValSymsValITree, LLBCSharp.EvalArgsListITree,
      LLBCSharp.bindCallBacksFor, LLBCSharp.bindStaticCallBacks, LLBCSharp.bindCallBacksNestedAux,
      LLBCSharp.bindCallBacks, LLBCSharp.bindDefaultCallBacks, LLBCSharp.lookupBacksITree,
      LLBCSharp.initSymWrapITree, LLBCSharp.RegionAbs.isStatic, LLBCSharp.staticRegion,
      LLBCSharp.FunDecl.nestedInnerRegions, LLBCSharp.isNestedInnerRegion,
      LLBCSharp.outerRegionsOfInner, LLBCSharp.Ty.collectNestedOuterRegions,
      LLBCSharp.normalizeFinalBacks, LLBCSharp.normalizeBackIn,
      LLBCSharp.reconstructBorrowedValITree,
      LLBCSharp.evalLitData, LLBCSharp.evalUnOpData, LLBCSharp.evalBinOpData,
      LLBCSharp.translateUnOpI, LLBCSharp.translateBinOpI,
      LLBCSharp.toSymbolicRval, LLBCSharp.toSymbolicOperand, LLBCSharp.toSymbolicPlace,
      LLBCSharp.toSymbolicField, LLBCSharp.toSymbolicLit,
      LLBCSharp.toSymbolicUnOp, LLBCSharp.toSymbolicBinOp,
      LLBCSharp.toSymbolicTy, LLBCSharp.toSymbolicFunDecl, LLBCSharp.toSymbolicVarTy,
      LLBCSharp.FunDecl.initSymState_abs, LLBCSharp.FunDecl.initAbs, LLBCSharp.FunDecl.extLoanCount,
      LLBCSharp.mkStaticOutAbs, LLBCSharp.FunDecl.outParamAbs, LLBCSharp.projOutputListAbs,
      LLBCSharp.FunDecl.extSymCount, LLBCSharp.initExternSymCountList, LLBCSharp.Ty.initExternSymCount,
      LLBCSharp.FunDecl.paramTys,
      Nat.zero_ne_add_one,
      LLBCSharp.Ty.projLoanCount, LLBCSharp.Ty.projSymCount,
      LLBCSharp.Val.isBot,
      LLBCSharp.Val.expandShrLoans_lit, LLBCSharp.Val.expandShrLoans_rawPtr,
      LLBCSharp.Val.expandShrLoans_left, LLBCSharp.Val.expandShrLoans_right,
      LLBCSharp.Val.expandShrLoans_pair, LLBCSharp.Val.expandShrLoans_bot,
      LLBCSharp.Val.expandShrLoans_loanMut, LLBCSharp.Val.expandShrLoans_borrowMut,
      LLBCSharp.Val.expandShrLoans_loanShr, LLBCSharp.Val.expandShrLoans_borrowRes,
      LLBCSharp.Val.expandShrLoans_sym, LLBCSharp.Val.expandShrLoans_symB,
      LLBCSharp.Val.expandShrLoans_ignored, LLBCSharp.Val.expandShrLoans_mkSym,
      LLBCSharp.Val.expandShrLoans_borrowShr,
      LLBCSharp.withStateIf, LLBCSharp.projStateIfNeeded, LLBCSharp.Ty.hasUnfoldableRef,
      LLBCSharp.SemEnv.getVar_setVar, LLBCSharp.SemEnv.getVar_setBack,
      LLBCSharp.SemEnv.getBack_setBack, LLBCSharp.SemEnv.getBack_setVar,
      LLBCSharp.FunDecl.hasNonStaticMutSignature, LLBCSharp.Ty.hasNonStaticMutBorrows,
      LLBCSharp.FunDecl.hasNonStaticMutSignature, LLBCSharp.Ty.hasNonStaticMutBorrows,
      LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows, LLBCSharp.Place.rootVar,
      LLBCSharp.applyReorgEndAbsITree, LLBCSharp.bindEndAbsPairs,
      LLBCSharp.applyReorgEndShrLoanITree, LLBCSharp.applyReorgEndMutITree,
      LLBCSharp.holeToITreeState, LLBCSharp.holeUpdateITree,
      LLBCSharp.synthesizeToAbsMutBorrowITree, LLBCSharp.synthesizeToAbsSharedLoanITree,
      LLBCSharp.synthesizeToAbsSymBITree, LLBCSharp.synthesizeToAbsWithBorrowsITree,
      LLBCSharp.synthesizeMergeAbsITree, LLBCSharp.synthesizeAbsPermITree,
      LLBCSharp.synthesizeAbsPermProjsITree, LLBCSharp.cancelProjOutTable,
      LLBCSharp.RegionAbs.inSlotData, LLBCSharp.RegionAbs.outSlotData,
      LLBCSharp.lookupSlotDataVal, LLBCSharp.giveBackDataTy?, LLBCSharp.projMaskMatch,
      LLBCSharp.RegionAbs.borrowMutDataTys,
      LLBCSharp.RegionAbs.borrowsMutData,
      LLBCSharp.projOutputAbs, LLBCSharp.projLoanCountList, LLBCSharp.Val.flattenProjInput,
      LLBCSharp.projInputsMap, LLBCSharp.projInputs?, LLBCSharp.projInput?,
      LLBCSharp.Val.activeBorrowsMutData, LLBCSharp.defaultValOfDataTy, List.flatten, Function.comp,
      LLBCSharp.Ty.containsRegion, LLBCSharp.Ty.hasBorrows, LLBCSharp.Val.ty,
      LLBCSharp.Ty.canUnfoldShared, LLBCSharp.Ty.hasTopRef, LLBCSharp.Ty.flatMut,
      LLBCSharp.Ty.isSymProjHead, LLBCSharp.Ty.noRefInRef, LLBCSharp.State.findSharedLoanVal?, LLBCSharp.Val.hasNoBorrows,
      LLBC.Ty.isSend, LLBC.Ty.isSync, LLBC.Ty.sizeof,
      LLBC.Ty.hasBorrows, LLBC.Ty.hasMutBorrowsIn, LLBC.Ty.allRegions, LLBC.Ty.flatMut, LLBC.Ty.containsRegion,
      LLBC.AdtSpec.sizeof, LLBC.AdtSpec.flags, LLBC.AdtFlags.isSend, LLBC.AdtFlags.isSync,
      LLBC.AdtSpec.hasMutBorrowsIn, LLBC.AdtSpec.allRegions, LLBC.AdtSpec.regionArgs,
      LLBC.AdtSpec.typeArgs, LLBC.AdtSpec.regionBackModels, LLBC.AdtSpec.hasBorrows,
      LLBC.AdtSpec.flatMut, LLBC.AdtSpec.containsRegion,
      LLBC.TyList.allRegions, LLBC.TyList.hasMutBorrowsIn, LLBC.TyList.hasBorrows,
      LLBC.TyList.flatMut, LLBC.TyList.containsRegion,
      mutexSpec,
      LLBCSharp.VarKey.prog.injEq, LLBCSharp.VarKey.sym.injEq, LLBCSharp.VarKey.anon.injEq,
      Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false,
      Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true, Nat.reduceBEq,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false,
      _root_.and_self, decide_eq_true_eq, List.isEmpty, reduceCtorEq,
      TypedVar.field, TypedVar.moved, TypedVar.copied, TypedVar.deref,
      TypedVar.toPlace, TypedVar.name, TypedVar.ty, TypedVar.decl,
      Place.field, Place.moved, Place.copied, Place.deref,
      Operand.add, Operand.eq, Var.of, scopeEnv1Ty, scopeEnv2Ty,
      ENV_SW1, RX_SW1, RY_SW1, RM_SW1, XV_SW1, YV_SW1, BUMP_SW1, RET_SW1,
      ENV_SW2, RX_SW2, RM_SW2, XV_SW2, C_SW2, BUMP_SW2, RET_SW2,
      scopeWorker1Decl, scopeWorker2Decl,
      List.nil_append, List.cons_append, List.append_nil, List.beq,
      List.foldl, List.foldr, List.map, List.filter, List.flatMap, List.eraseDups, List.append,
      List.find?, Option.any, List.zip, List.zipWith, List.any, bne, BEq.beq, ↓reduceIte])

local macro "llbc_conv_simp" : conv =>
  `(conv|
    simp [LeanDev.ITree.bind_ret, LeanDev.ITree.bind_later, LeanDev.ITree.bind_vis,
      LeanDev.ITree.bind_ret_right, LeanDev.ITree.bind_assoc,
      LLBCSharp.applyAssignITree, LLBCSharp.applyCallSymbolicITree,
      LLBCSharp.applyCallSymbolicWithPanicITree, LLBCSharp.runCallOkBranch,
      LLBCSharp.postReorgPanicBranchITree,
      LLBCSharp.finalContITree, LLBCSharp.finalContPanicITree,
      LLBCSharp.bindCallPanicBacksFor, LLBCSharp.bindCallPanicBacksNestedAux,
      LLBCSharp.translateRvalITree, LLBCSharp.translateOperandITree,
      LLBCSharp.translatePlaceITree, LLBCSharp.translatePlaceUpdateITree,
      LLBCSharp.bindValSymsValITree, LLBCSharp.EvalArgsListITree,
      LLBCSharp.bindCallBacksFor, LLBCSharp.bindStaticCallBacks, LLBCSharp.bindCallBacksNestedAux,
      LLBCSharp.bindCallBacks, LLBCSharp.bindDefaultCallBacks, LLBCSharp.lookupBacksITree,
      LLBCSharp.initSymWrapITree, LLBCSharp.RegionAbs.isStatic, LLBCSharp.staticRegion,
      LLBCSharp.FunDecl.nestedInnerRegions, LLBCSharp.isNestedInnerRegion,
      LLBCSharp.outerRegionsOfInner, LLBCSharp.Ty.collectNestedOuterRegions,
      LLBCSharp.normalizeFinalBacks, LLBCSharp.normalizeBackIn,
      LLBCSharp.reconstructBorrowedValITree,
      LLBCSharp.evalLitData, LLBCSharp.evalUnOpData, LLBCSharp.evalBinOpData,
      LLBCSharp.translateUnOpI, LLBCSharp.translateBinOpI,
      LLBCSharp.toSymbolicRval, LLBCSharp.toSymbolicOperand, LLBCSharp.toSymbolicPlace,
      LLBCSharp.toSymbolicField, LLBCSharp.toSymbolicLit,
      LLBCSharp.toSymbolicUnOp, LLBCSharp.toSymbolicBinOp,
      LLBCSharp.toSymbolicTy, LLBCSharp.toSymbolicFunDecl, LLBCSharp.toSymbolicVarTy,
      LLBCSharp.FunDecl.initSymState_abs, LLBCSharp.FunDecl.initAbs, LLBCSharp.FunDecl.extLoanCount,
      LLBCSharp.mkStaticOutAbs, LLBCSharp.FunDecl.outParamAbs, LLBCSharp.projOutputListAbs,
      LLBCSharp.FunDecl.extSymCount, LLBCSharp.initExternSymCountList, LLBCSharp.Ty.initExternSymCount,
      LLBCSharp.FunDecl.paramTys,
      Nat.zero_ne_add_one,
      LLBCSharp.Ty.projLoanCount, LLBCSharp.Ty.projSymCount,
      LLBCSharp.Val.isBot,
      LLBCSharp.Val.substSym, LLBCSharp.RegionAbs.substSym, LLBCSharp.Val.true,
      LLBCSharp.withStateIf, LLBCSharp.projStateIfNeeded, LLBCSharp.Ty.hasUnfoldableRef,
      LLBCSharp.SemEnv.getVar_setVar, LLBCSharp.SemEnv.getVar_setBack,
      LLBCSharp.SemEnv.getBack_setBack, LLBCSharp.SemEnv.getBack_setVar,
      LLBCSharp.FunDecl.hasNonStaticMutSignature, LLBCSharp.Ty.hasNonStaticMutBorrows,
      LLBCSharp.FunDecl.hasNonStaticMutSignature, LLBCSharp.Ty.hasNonStaticMutBorrows,
      LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows, LLBCSharp.Place.rootVar,
      LLBCSharp.applyReorgEndAbsITree, LLBCSharp.bindEndAbsPairs,
      LLBCSharp.applyReorgEndShrLoanITree, LLBCSharp.applyReorgEndMutITree,
      LLBCSharp.holeToITreeState, LLBCSharp.holeUpdateITree,
      LLBCSharp.synthesizeToAbsMutBorrowITree, LLBCSharp.synthesizeToAbsSharedLoanITree,
      LLBCSharp.synthesizeToAbsSymBITree, LLBCSharp.synthesizeToAbsWithBorrowsITree,
      LLBCSharp.synthesizeMergeAbsITree, LLBCSharp.synthesizeAbsPermITree,
      LLBCSharp.synthesizeAbsPermProjsITree, LLBCSharp.cancelProjOutTable,
      LLBCSharp.RegionAbs.inSlotData, LLBCSharp.RegionAbs.outSlotData,
      LLBCSharp.lookupSlotDataVal, LLBCSharp.giveBackDataTy?, LLBCSharp.projMaskMatch,
      LLBCSharp.RegionAbs.borrowMutDataTys,
      LLBCSharp.RegionAbs.borrowsMutData,
      LLBCSharp.projOutputAbs, LLBCSharp.projLoanCountList, LLBCSharp.Val.flattenProjInput,
      LLBCSharp.projInputsMap, LLBCSharp.projInputs?, LLBCSharp.projInput?,
      LLBCSharp.Val.activeBorrowsMutData, LLBCSharp.defaultValOfDataTy, List.flatten, Function.comp,
      LLBCSharp.Ty.containsRegion, LLBCSharp.Ty.hasBorrows, LLBCSharp.Val.ty,
      LLBCSharp.Ty.canUnfoldShared, LLBCSharp.Ty.hasTopRef, LLBCSharp.Ty.flatMut,
      LLBCSharp.Ty.isSymProjHead, LLBCSharp.Ty.noRefInRef, LLBCSharp.State.findSharedLoanVal?, LLBCSharp.Val.hasNoBorrows,
      LLBC.Ty.isSend, LLBC.Ty.isSync, LLBC.Ty.sizeof,
      LLBC.Ty.hasBorrows, LLBC.Ty.hasMutBorrowsIn, LLBC.Ty.allRegions, LLBC.Ty.flatMut, LLBC.Ty.containsRegion,
      LLBC.AdtSpec.sizeof, LLBC.AdtSpec.flags, LLBC.AdtFlags.isSend, LLBC.AdtFlags.isSync,
      LLBC.AdtSpec.hasMutBorrowsIn, LLBC.AdtSpec.allRegions, LLBC.AdtSpec.regionArgs,
      LLBC.AdtSpec.typeArgs, LLBC.AdtSpec.regionBackModels, LLBC.AdtSpec.hasBorrows,
      LLBC.AdtSpec.flatMut, LLBC.AdtSpec.containsRegion,
      LLBC.TyList.allRegions, LLBC.TyList.hasMutBorrowsIn, LLBC.TyList.hasBorrows,
      LLBC.TyList.flatMut, LLBC.TyList.containsRegion,
      mutexSpec,
      Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false,
      Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true, Nat.reduceBEq,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false,
      _root_.and_self, decide_eq_true_eq, List.isEmpty,
      LLBCSharp.VarKey.prog.injEq, LLBCSharp.VarKey.sym.injEq, LLBCSharp.VarKey.anon.injEq,
      LLBC.FunSig.toSymbolicStub,
      mutexWithLockBumpExtern, mutexWithLockExtern,
      mutexWithLockBumpSig, mutexWithLockSig,
      mutexNewSig, mutexIntoInnerSig, scope2Sig, List.beq,
      TypedVar.field, TypedVar.moved, TypedVar.copied, TypedVar.deref, TypedVar.borrowed,
      TypedVar.toPlace, TypedVar.name, TypedVar.ty, TypedVar.decl,
      Place.field, Place.moved, Place.copied, Place.deref, Place.borrowed,
      Operand.add, Operand.eq, Var.of, scopeEnv1Ty, scopeEnv2Ty,
      ENV_SW1, RX_SW1, RY_SW1, RM_SW1, XV_SW1, YV_SW1, BUMP_SW1, RET_SW1,
      ENV_SW2, RX_SW2, RM_SW2, XV_SW2, C_SW2, BUMP_SW2, RET_SW2,
      X_SM, Y_SM, M_SM, RX1_SM, RY_SM, RM1_SM, RX2_SM, RM2_SM,
      P_INNER_SM, ENV1_SM, ENV2_SM, PAIR_SM, C_SM, FIN_SM, RET_SM,
      scopeWorker1Decl, scopeWorker2Decl, scopeMutexMainDecl])

private theorem wp_eq_wpWith_false {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {R : Type} (MSpecs : MagicSpecs GF SpecE) (M : CoPset)
    (t : ITree (BaseE ⊕ₑ SpecE) R) (Φ : R → IProp GF) :
    LeanDev.ITree.Iris.wp MSpecs M t Φ =
      LeanDev.ITree.Iris.wpWith MSpecs M iprop(False) t Φ := rfl

private theorem wp_scope_worker1 {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [SpawnScopeGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (xv y_in : Int) (mid : Nat) (γ_u γ_c1 γ_c2 γ_sum : GName) (q_u : Qp) :
    let MSpecs := spawnScopeMSpecsWith mutexScopeMagicSpecs (hlc := hlc) (GF := GF) fnEnv γt
    □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u
        (scopeMutexBody mid (scopeMutexPred γ_c1 γ_c2 γ_sum) (scopeMutexLockInv γ_c1 γ_c2 γ_sum)) -∗
      CancelableInvariant.own γ_u q_u -∗
      (γ_c1 ↪VAR{.own (1 : Qp).half} (0 : Int)) -∗
      LeanDev.ITree.Iris.wp MSpecs ⊤
        (scopeWorker1Sem [.pair (.lit (.int xv)) (.pair (.lit (.int y_in)) (.adt "Mutex" (.nat mid)))])
        (fun
          | .inl res => iprop(
            ⌜res.1 = .lit (.int 1)⌝ ∗
            (∃ b, ⌜res.2 = [b]⌝ ∗
              ∀ vs, LeanDev.ITree.Iris.wp MSpecs ⊤ (b vs)
                (fun outs => iprop(⌜outs = [.lit (.int (y_in + xv))]⌝))) ∗
            CancelableInvariant.own γ_u q_u ∗
            (γ_c1 ↪VAR{.own (1 : Qp).half} (7 : Int)))
          | .inr _ => iprop(False)) := by
  intro MSpecs
  iintro #Hcinv Ho_u Hc1
  rw [wp_eq_wpWith_false]
  erw [LeanDev.ITree.Iris.wpWith_bind_eq]
  llbc_simp
  rw [LeanDev.ITree.Iris.wpWith_ret]
  imodintro
  conv => arg 2; arg 4; llbc_conv_simp
  rw [show scopeExternFnEnv "mutex_with_lock_bump" =
      some mutexWithLockBumpExtern.fSem from rfl]
  dsimp only
  rw [LeanDev.ITree.Iris.wpWith_later]
  imodintro
  inext
  rw [LeanDev.ITree.Iris.wpWith_bind_eq]
  iapply (LeanDev.ITree.Iris.wpWith_wand
      (Φ₁ := fun
        | .inl res => iprop(
          ⌜∃ n : Int, res.1 = .lit (.int n)⌝ ∗
          ⌜res.2 = []⌝ ∗
          CancelableInvariant.own γ_u q_u ∗
          (γ_c1 ↪VAR{.own (1 : Qp).half} (7 : Int)))
        | .inr _ => iprop(False))) $$ [] [Ho_u Hc1]
  · iintro %out Hout
    cases out with
    | inr _ => iexfalso; iexact Hout
    | inl res =>
    icases Hout with ⟨⟨%n, %hres1⟩, %hres2, Ho_u, Hc1'⟩
    rcases res with ⟨rv, bs⟩
    dsimp only at hres1 hres2 ⊢
    subst hres1; subst hres2
    conv => arg 2; arg 4; llbc_conv_simp
    erw [LeanDev.ITree.Iris.wpWith_bind_eq]
    erw [LeanDev.ITree.Iris.wpWith_ret]
    imodintro
    conv => arg 2; arg 4; llbc_conv_simp
    erw [LeanDev.ITree.Iris.wpWith_ret]
    imodintro
    isplit; · ipureintro; rfl
    isplitl []
    · iexists _
      isplit; · ipureintro; rfl
      · iintro %vs
        rw [wp_eq_wpWith_false]
        conv => arg 2; arg 4; llbc_conv_simp
        try erw [LeanDev.ITree.Iris.wpWith_bind_eq]
        try (erw [LeanDev.ITree.Iris.wpWith_ret]; imodintro)
        ipureintro
        dsimp only [LLBCSharp.lookupLoanDataVal, LLBCSharp.Val.activeBorrowsMutData,
          LLBCSharp.RegionAbs.loansMutData, LLBCSharp.FunDecl.outParamAbs,
          LLBCSharp.FunDecl.extAbs, LLBCSharp.Ty.mutBorrowDataTysAt,
          LLBCSharp.toSymbolicFunDecl, LLBCSharp.toSymbolicTy,
          LLBCSharp.toSymbolicStmt, scopeWorker1Decl, List.take, List.drop,
          List.flatMap, List.map, List.zip]
        rfl
    iframe Ho_u Hc1'
  · have h_w1 := wp_mutex_with_lock_bump_scope (hlc := hlc) (GF := GF)
      fnEnv γt mid γ_u γ_c1 γ_c2 γ_sum q_u true
    dsimp only at h_w1
    simp only [↓reduceIte] at h_w1
    ihave Hw1 := h_w1 $$ Hcinv Ho_u Hc1
    iexact Hw1

private theorem wp_scope_worker2 {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [SpawnScopeGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (mid : Nat) (γ_u γ_c1 γ_c2 γ_sum : GName) (q_u : Qp) :
    let MSpecs := spawnScopeMSpecsWith mutexScopeMagicSpecs (hlc := hlc) (GF := GF) fnEnv γt
    □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u
        (scopeMutexBody mid (scopeMutexPred γ_c1 γ_c2 γ_sum) (scopeMutexLockInv γ_c1 γ_c2 γ_sum)) -∗
      CancelableInvariant.own γ_u q_u -∗
      (γ_c2 ↪VAR{.own (1 : Qp).half} (0 : Int)) -∗
      LeanDev.ITree.Iris.wp MSpecs ⊤
        (scopeWorker2Sem [.pair (.lit (.int 10)) (.adt "Mutex" (.nat mid))])
        (fun
          | .inl res => iprop(
            ⌜res.1 = .lit (.int 2)⌝ ∗
            ⌜res.2 = []⌝ ∗
            CancelableInvariant.own γ_u q_u ∗
            (γ_c2 ↪VAR{.own (1 : Qp).half} (23 : Int)))
          | .inr _ => iprop(False)) := by
  intro MSpecs
  iintro #Hcinv Ho_u Hc2
  rw [wp_eq_wpWith_false]
  erw [LeanDev.ITree.Iris.wpWith_bind_eq]
  llbc_simp
  rw [LeanDev.ITree.Iris.wpWith_ret]
  imodintro
  conv => arg 2; arg 4; llbc_conv_simp
  rw [show scopeExternFnEnv "mutex_with_lock_bump" =
      some mutexWithLockBumpExtern.fSem from rfl]
  dsimp only
  rw [LeanDev.ITree.Iris.wpWith_later]
  imodintro
  inext
  rw [LeanDev.ITree.Iris.wpWith_bind_eq]
  iapply (LeanDev.ITree.Iris.wpWith_wand
      (Φ₁ := fun
        | .inl res => iprop(
          ⌜∃ n : Int, res.1 = .lit (.int n)⌝ ∗
          ⌜res.2 = []⌝ ∗
          CancelableInvariant.own γ_u q_u ∗
          (γ_c2 ↪VAR{.own (1 : Qp).half} (23 : Int)))
        | .inr _ => iprop(False))) $$ [] [Ho_u Hc2]
  · iintro %out Hout
    cases out with
    | inr _ => iexfalso; iexact Hout
    | inl res =>
    icases Hout with ⟨⟨%n, %hres1⟩, %hres2, Ho_u, Hc2'⟩
    rcases res with ⟨rv, bs⟩
    dsimp only at hres1 hres2 ⊢
    subst hres1; subst hres2
    conv => arg 2; arg 4; llbc_conv_simp
    try erw [LeanDev.ITree.Iris.wpWith_bind_eq]
    erw [LeanDev.ITree.Iris.wpWith_ret]
    imodintro
    isplit; · ipureintro; rfl
    isplit; · ipureintro; rfl
    iframe Ho_u Hc2'
  · have h_w2 := wp_mutex_with_lock_bump_scope (hlc := hlc) (GF := GF)
      fnEnv γt mid γ_u γ_c1 γ_c2 γ_sum q_u false
    dsimp only at h_w2
    simp only [Bool.false_eq_true, ↓reduceIte] at h_w2
    ihave Hw2 := h_w2 $$ Hcinv Ho_u Hc2
    iexact Hw2

private theorem wp_scope_branch1 {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [SpawnScopeGpreS GF]
    (mid : Nat) (γ_u γ_c1 γ_c2 γ_sum : GName) :
    let _ : LLBC.Iris.LLBCGS hlc GF := UnsafeAutomation.lpLLBCGS scopeMutexLinkedProg;
    ⊢@{IProp GF}
      □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u
          (scopeMutexBody mid (scopeMutexPred γ_c1 γ_c2 γ_sum) (scopeMutexLockInv γ_c1 γ_c2 γ_sum)) -∗
      CancelableInvariant.own γ_u (1 : Qp).half -∗
      (γ_c1 ↪VAR{.own (1 : Qp).half} (0 : Int)) -∗
      (∀ γt1 : LLBC.ThreadId,
        ▷ LeanDev.ITree.Iris.wp
            (spawnScopeMSpecsWith mutexScopeMagicSpecs scopeMutexLinkedProg.fnEnv γt1) ⊤
            (scopeBranchITree
              (LLBCSharp.toSymbolicTy scopeEnv1Ty).hasNonStaticMutBorrows
              scopeWorker1Sem
              (.pair (.lit (.int 10)) (.pair (.lit (.int 20)) (.adt "Mutex" (.nat mid)))))
            (fun (r, hvs) => iprop(⌜r = .lit (.int 1) ∧ hvs = [.lit (.int 30)]⌝ ∗
              CancelableInvariant.own γ_u (1 : Qp).half ∗
              (γ_c1 ↪VAR{.own (1 : Qp).half} (7 : Int))))) := by
  letI : LLBC.Iris.LLBCGS hlc GF := UnsafeAutomation.lpLLBCGS scopeMutexLinkedProg
  iintro #Hcinv Ho_u1 Hc1_w1 %γt1 !>
  dsimp only [scopeBranchITree]
  have hm1 : (LLBCSharp.toSymbolicTy scopeEnv1Ty).hasNonStaticMutBorrows = Bool.true := by decide
  simp only [hm1, ↓reduceIte]
  have hw1 := wp_scope_worker1 (hlc := hlc) (GF := GF)
    scopeMutexLinkedProg.fnEnv γt1 10 20 mid γ_u γ_c1 γ_c2 γ_sum (1 : Qp).half
  rw [show (20 : Int) + 10 = 30 from rfl] at hw1
  wp_bind
  wp_apply_wand hw1 $$ Hcinv Ho_u1 Hc1_w1
  iintro %out1 Hout1
  cases out1 with
  | inr _ => iexfalso; iexact Hout1
  | inl res1 =>
  icases Hout1 with ⟨%hr1, ⟨%b1, %hbs1, Hb1⟩, Ho_u1', Hc1'⟩
  rcases res1 with ⟨r1, bs1⟩
  dsimp only at hr1 hbs1 ⊢
  subst hr1; subst hbs1
  dsimp only
  wp_bind
  iapply (LeanDev.ITree.Iris.wpWith_wand (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 30)]⌝)))
    $$ [Ho_u1' Hc1'] [Hb1]
  · iintro %outs %houts
    subst houts
    itree_steps
    imodintro
    isplit; · ipureintro; exact ⟨trivial, trivial⟩
    iframe Ho_u1' Hc1'
  · iapply Hb1

private theorem wp_scope_branch2 {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [SpawnScopeGpreS GF]
    (mid : Nat) (γ_u γ_c1 γ_c2 γ_sum : GName) :
    let _ : LLBC.Iris.LLBCGS hlc GF := UnsafeAutomation.lpLLBCGS scopeMutexLinkedProg;
    ⊢@{IProp GF}
      □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u
          (scopeMutexBody mid (scopeMutexPred γ_c1 γ_c2 γ_sum) (scopeMutexLockInv γ_c1 γ_c2 γ_sum)) -∗
      CancelableInvariant.own γ_u (1 : Qp).half -∗
      (γ_c2 ↪VAR{.own (1 : Qp).half} (0 : Int)) -∗
      (∀ γt2 : LLBC.ThreadId,
        ▷ LeanDev.ITree.Iris.wp
            (spawnScopeMSpecsWith mutexScopeMagicSpecs scopeMutexLinkedProg.fnEnv γt2) ⊤
            (scopeBranchITree
              (LLBCSharp.toSymbolicTy scopeEnv2Ty).hasNonStaticMutBorrows
              scopeWorker2Sem
              (.pair (.lit (.int 10)) (.adt "Mutex" (.nat mid))))
            (fun (r, hvs) => iprop(⌜r = .lit (.int 2) ∧ hvs = []⌝ ∗
              CancelableInvariant.own γ_u (1 : Qp).half ∗
              (γ_c2 ↪VAR{.own (1 : Qp).half} (23 : Int))))) := by
  letI : LLBC.Iris.LLBCGS hlc GF := UnsafeAutomation.lpLLBCGS scopeMutexLinkedProg
  iintro #Hcinv Ho_u2 Hc2_w2 %γt2 !>
  dsimp only [scopeBranchITree]
  have hm2 : (LLBCSharp.toSymbolicTy scopeEnv2Ty).hasNonStaticMutBorrows = Bool.false := by decide
  simp only [hm2, Bool.false_eq_true, ↓reduceIte]
  have hw2 := wp_scope_worker2 (hlc := hlc) (GF := GF)
    scopeMutexLinkedProg.fnEnv γt2 mid γ_u γ_c1 γ_c2 γ_sum (1 : Qp).half
  wp_bind
  wp_apply_wand hw2 $$ Hcinv Ho_u2 Hc2_w2
  iintro %out2 Hout2
  cases out2 with
  | inr _ => iexfalso; iexact Hout2
  | inl res2 =>
  icases Hout2 with ⟨%hr2, %hbs2, Ho_u2', Hc2'⟩
  rcases res2 with ⟨r2, bs2⟩
  dsimp only at hr2 hbs2 ⊢
  subst hr2; subst hbs2
  itree_steps
  imodintro
  isplit; · ipureintro; exact ⟨trivial, trivial⟩
  iframe Ho_u2' Hc2'

private theorem scopeMutexLinkedProg_fnEnv_w1 :
    scopeMutexLinkedProg.fnEnv "scope_worker1" = some scopeWorker1Sem := by
  dsimp only [LinkedProg.fnEnv, scopeMutexLinkedProg, scopeMutexExternFuns,
    scopeWorkersExtern, scope2Extern, scope2Sig,
    mutexNewExtern, mutexNewSig, mutexIntoInnerExtern, mutexIntoInnerSig,
    mutexWithLockBumpExtern, mutexWithLockExtern,
    mutexWithLockSig, LLBCSharp.buildFnEnv]
  rfl

private theorem scopeMutexLinkedProg_fnEnv_w2 :
    scopeMutexLinkedProg.fnEnv "scope_worker2" = some scopeWorker2Sem := by
  dsimp only [LinkedProg.fnEnv, scopeMutexLinkedProg, scopeMutexExternFuns,
    scopeWorkersExtern, scope2Extern, scope2Sig,
    mutexNewExtern, mutexNewSig, mutexIntoInnerExtern, mutexIntoInnerSig,
    mutexWithLockBumpExtern, mutexWithLockExtern,
    mutexWithLockSig, LLBCSharp.buildFnEnv]
  rfl

theorem wp_scope_mutex_main {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [SpawnScopeGpreS GF] (γt : LLBC.ThreadId) :
    let _ : LLBC.Iris.LLBCGS hlc GF := UnsafeAutomation.lpLLBCGS scopeMutexLinkedProg;
    ⊢@{IProp GF} LeanDev.ITree.Iris.wp
      (spawnScopeMSpecsWith mutexScopeMagicSpecs (hlc := hlc) (GF := GF)
        scopeMutexLinkedProg.fnEnv γt) ⊤
      (scopeMutexMainSem [])
      (fun r => iprop(⌜Sum.casesOn r (fun ret => ret.1 = .lit .unit) (fun _ => False)⌝)) := by
  letI : LLBC.Iris.LLBCGS hlc GF := UnsafeAutomation.lpLLBCGS scopeMutexLinkedProg
  istart
  rw [wp_eq_wpWith_false]
  unfold scopeMutexMainSem
  dsimp only [Option.get]
  conv => arg 2; arg 4; norm_itree_lhs
  dsimp only [mutexNewExtern, mutexNewSem, LLBC.eraseTyDataLLBC]
  conv => arg 2; arg 4; norm_itree_lhs
  itree_steps
  wp_bind
  wp_apply_wand (wp_mutex_new_scope scopeMutexLinkedProg.fnEnv γt (.lit (.int 100)))
  iintro %mid Hmod
  dsimp only
  conv => arg 2; arg 4; norm_itree_lhs
  iapply LeanDev.ITree.Iris.fupd_wpWith
  imod (_root_.Iris.ghost_var_alloc (0 : Int)) with ⟨%γ_c1, Hc1_full⟩
  imod (_root_.Iris.ghost_var_alloc (0 : Int)) with ⟨%γ_c2, Hc2_full⟩
  imod (_root_.Iris.ghost_var_alloc (100 : Int)) with ⟨%γ_sum, Hsum_full⟩
  icases (ghost_var_split_half γ_c1 (0 : Int)).mp $$ Hc1_full with ⟨Hc1_inv, Hc1_w1⟩
  icases (ghost_var_split_half γ_c2 (0 : Int)).mp $$ Hc2_full with ⟨Hc2_inv, Hc2_w2⟩
  imod (CancelableInvariant.alloc_cofinite (GF := GF) [] ⊤ (userScopeN .@ mid))
    with ⟨%γ_u, _, Ho_u_full, Halloc_u⟩
  imod Halloc_u $$ %(scopeMutexBody mid (scopeMutexPred γ_c1 γ_c2 γ_sum)
      (scopeMutexLockInv γ_c1 γ_c2 γ_sum))
    [Hmod Hc1_inv Hc2_inv Hsum_full] with #Hcinv
  · inext; iunfold scopeMutexBody; ileft; iexists (.lit (.int 100))
    isplitl [Hmod]; · iexact Hmod
    iunfold scopeMutexPred; iexists 0, 0, 100
    isplit; · ipureintro; exact ⟨rfl, by omega⟩
    iframe Hc1_inv Hc2_inv Hsum_full
  isplit_half Ho_u_full with Ho_u1 Ho_u2
  imodintro
  itree_steps
  dsimp only [scopeWorkersExtern, scope2Extern, scope2Sem, LLBC.eraseTyDataLLBC]
  wp_bind
  iapply (LeanDev.ITree.Iris.wpWith_wand (Φ₁ := fun opt => iprop(∃ r1 retHVs1 r2 retHVs2,
    ⌜opt = some [(r1, retHVs1), (r2, retHVs2)]⌝ ∗
    (⌜r1 = .lit (.int 1) ∧ retHVs1 = [.lit (.int 30)]⌝ ∗
      CancelableInvariant.own γ_u (1 : Qp).half ∗
      (γ_c1 ↪VAR{.own (1 : Qp).half} (7 : Int))) ∗
    (⌜r2 = .lit (.int 2) ∧ retHVs2 = []⌝ ∗
      CancelableInvariant.own γ_u (1 : Qp).half ∗
      (γ_c2 ↪VAR{.own (1 : Qp).half} (23 : Int)))))) $$ [] [Ho_u1 Hc1_w1 Ho_u2 Hc2_w2]
  · iintro %opt ⟨%r1, %retHVs1, %r2, %retHVs2, %hopt,
      ⟨⟨%hr1, %hhvs1⟩, Ho_u1', Hc1_fin⟩, ⟨⟨%hr2, %hhvs2⟩, Ho_u2', Hc2_fin⟩⟩
    subst hopt; subst hr1; subst hhvs1; subst hr2; subst hhvs2
    icombine_half Ho_u1' Ho_u2' as Ho_u_full
    conv => arg 2; arg 4; norm_itree_lhs
    dsimp only [mutexIntoInnerExtern, mutexIntoInnerSem, LLBC.eraseTyDataLLBC]
    conv => arg 2; arg 4; norm_itree_lhs
    itree_steps
    wp_bind
    wp_apply_wand (wp_mutex_into_inner_scope scopeMutexLinkedProg.fnEnv γt mid γ_u
      (scopeMutexPred γ_c1 γ_c2 γ_sum) (scopeMutexLockInv γ_c1 γ_c2 γ_sum) .int) $$ Hcinv Ho_u_full
    iintro %r_fin HP
    iunfold scopeMutexPred at HP
    icases HP with ⟨%c1, %c2, %sum, ⟨%hr_eq, %hsum_eq⟩, Hc1_p, Hc2_p, _⟩
    icases _root_.Iris.ghost_var_agree $$ Hc1_fin Hc1_p with %hc1_eq
    icases _root_.Iris.ghost_var_agree $$ Hc2_fin Hc2_p with %hc2_eq
    subst hc1_eq; subst hc2_eq
    dsimp only [LLBC.toDataValD, LLBC.toModelVal, SpecRetShape.TypeOf, LLBCSharp.eraseDataTy] at r_fin hr_eq
    injection hr_eq with hlit_eq
    injection hlit_eq with hr_int_eq
    have h130 : r_fin = 130 := by omega
    subst h130
    dsimp only
    conv => arg 2; arg 4; norm_itree_lhs
    itree_steps
  · ihave Hw1_pf := wp_scope_branch1 (hlc := hlc) (GF := GF) mid γ_u γ_c1 γ_c2 γ_sum $$
      Hcinv Ho_u1 Hc1_w1
    ihave Hw2_pf := wp_scope_branch2 (hlc := hlc) (GF := GF) mid γ_u γ_c1 γ_c2 γ_sum $$
      Hcinv Ho_u2 Hc2_w2
    iapply (wp_scope2_ok mutexScopeMagicSpecs scopeMutexLinkedProg.fnEnv γt
        (LLBCSharp.toSymbolicTy scopeEnv1Ty).hasNonStaticMutBorrows
        (LLBCSharp.toSymbolicTy scopeEnv2Ty).hasNonStaticMutBorrows
        "scope_worker1" "scope_worker2" scopeWorker1Sem scopeWorker2Sem
        (.pair (.lit (.int 10)) (.pair (.lit (.int 20)) (.adt "Mutex" (.nat mid))))
        (.pair (.lit (.int 10)) (.adt "Mutex" (.nat mid)))
        (fun (r, hvs) => iprop(⌜r = .lit (.int 1) ∧ hvs = [.lit (.int 30)]⌝ ∗
          CancelableInvariant.own γ_u (1 : Qp).half ∗
          (γ_c1 ↪VAR{.own (1 : Qp).half} (7 : Int))))
        (fun (r, hvs) => iprop(⌜r = .lit (.int 2) ∧ hvs = []⌝ ∗
          CancelableInvariant.own γ_u (1 : Qp).half ∗
          (γ_c2 ↪VAR{.own (1 : Qp).half} (23 : Int))))
        scopeMutexLinkedProg_fnEnv_w1 scopeMutexLinkedProg_fnEnv_w2) $$ Hw1_pf Hw2_pf

private noncomputable def scopeMutexMSpecsFor {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS .hasLC GF] (instSS : SpawnScopeGpreS GF) :
    LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF SpecE :=
  letI : AtomicMutexGpreS GF := instSS.toAtomicMutexGpreS
  letI : LLBC.Iris.LLBCGS .hasLC GF := UnsafeAutomation.lpLLBCGS scopeMutexLinkedProg
  spawnScopeMSpecsWith mutexScopeMagicSpecs scopeMutexLinkedProg.fnEnv

private theorem scopeMutex_extern_sound {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS .hasLC GF] (instSS : SpawnScopeGpreS GF)
    (hadt_mutex :
      let _ : AtomicMutexGpreS GF := instSS.toAtomicMutexGpreS
      LLBC.Iris.evalAdtSpecSem (scopeMutexLinkedProg.adtEnv (hlc := .hasLC) (GF := GF))
          (mutexSpec .int) =
        mutexSemAdtEntry .int
          (LLBC.Iris.evalTySem (scopeMutexLinkedProg.adtEnv (hlc := .hasLC) (GF := GF)) .int)) :
    ∀ ef ∈ scopeMutexLinkedProg.externFuns,
      ExternFnBodySound .NotStuck (scopeMutexMSpecsFor instSS) scopeMutexLinkedProg ef := by
  letI : SpawnScopeGpreS GF := instSS
  letI : AtomicMutexGpreS GF := instSS.toAtomicMutexGpreS
  letI : LLBC.Iris.LLBCGS .hasLC GF := UnsafeAutomation.lpLLBCGS scopeMutexLinkedProg
  intro ef hef
  have hscope : HasScopeMagicSpecs scopeMutexLinkedProg.fnEnv (scopeMutexMSpecsFor instSS) :=
    spawnScopeMSpecsWith_hasScope mutexScopeMagicSpecs scopeMutexLinkedProg.fnEnv
  have hdom_mutex : ∀ (γt : LLBC.ThreadId) (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF),
      c.domain = "mutex" →
      (scopeMutexMSpecsFor instSS γt).run c M Ψ ⊢ mutexScopeMagicSpecs.run c M Ψ :=
    fun γt c M Ψ hc => spawnScopeMSpecsWith_domain_mutex mutexScopeMagicSpecs
      scopeMutexLinkedProg.fnEnv γt c M Ψ hc
  extern_mem_cases
  · exact scope2_sound (scopeMutexMSpecsFor instSS) (lp := scopeMutexLinkedProg)
      (r_env := 0) (cb1Name := "scope_worker1") (cb2Name := "scope_worker2")
      (τ_Env1 := scopeEnv1Ty) (τ_Env2 := scopeEnv2Ty) (τ_R1 := .int) (τ_R2 := .int)
      (name := "scope_workers")
      (cb1_sem := scopeWorker1Sem) (cb2_sem := scopeWorker2Sem)
      (hfind_sem := rfl) (hcb1_fd := rfl) (hcb2_fd := rfl)
      (hcb1_sem := rfl) (hcb2_sem := rfl)
      (hsig1_eq := rfl) (hsig2_eq := rfl)
      (hret1_nb := by decide) (hret2_nb := by decide)
      (henv1_send := by decide) (henv2_send := by decide)
      (hret1_send := by decide) (hret2_send := by decide) hscope
  · exact mutexNewScope_sound (scopeMutexMSpecsFor instSS) hdom_mutex
      (by decide) (by decide) hadt_mutex rfl
  · exact mutexIntoInnerScope_sound (scopeMutexMSpecsFor instSS) hdom_mutex
      (by decide) hadt_mutex rfl
  · exact mutexWithLockScope_sound (scopeMutexMSpecsFor instSS) hdom_mutex
      (by decide) (by decide) (by decide) rfl rfl hadt_mutex rfl

/-- End-to-end PL adequacy for `thread::scope` sharing `&'env Int`, `&'env mut Int`, and
    `&'env Mutex<Int>` (`scope_mutex_main`). -/
theorem scope_mutex_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "scope_mutex_main" [])
      (initPLProgRtState scopeMutexLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit .unit]) := by
  let hSS : Nonempty (SpawnScopeGpreS SpawnScopeS) := ⟨instSpawnScopeGpreS_SpawnScopeS⟩
  let instSS : SpawnScopeGpreS SpawnScopeS := chosenSpawnScopeGpreS SpawnScopeS hSS
  letI : SpawnScopeGpreS SpawnScopeS := instSS
  refine pl_adequate_lit_of_linkedProg_wp_gen'
    (GF := SpawnScopeS) (lp := scopeMutexLinkedProg) (sig := scopeMutexMainDecl.sig)
    (l := .unit)
    (by decide)
    (fun ef hef => by
      extern_mem_cases
      · exact scope2Extern_wf 0 "scope_worker1" "scope_worker2" scopeEnv1Ty scopeEnv2Ty .int .int
          "scope_workers"
      · exact mutexNewExtern_wf .int
      · exact mutexIntoInnerExtern_wf .int
      · exact mutexWithLockExtern_wf .int .int .int
          "bump_locked" "mutex_with_lock_bump" _ List.not_mem_nil List.nodup_nil)
    (fun fd hfd => by
      extern_mem_cases
      · exact ⟨_, rfl, bump_locked_scope_borrowChecksSem⟩
      · exact ⟨_, rfl, scope_worker1_borrowChecksSem⟩
      · exact ⟨_, rfl, scope_worker2_borrowChecksSem⟩
      · exact ⟨_, rfl, scope_mutex_main_borrowChecksSem⟩)
    (fun {inst} => @scopeMutexMSpecsFor SpawnScopeS inst instSS)
    (fun {inst} => by
      refine @scopeMutex_extern_sound SpawnScopeS inst instSS ?_
      change LLBC.Iris.evalAdtSpecSem (dynSpawnScopeAdtEnv (hlc := .hasLC) (GF := SpawnScopeS))
          (mutexSpec .int) =
        @mutexSemAdtEntry .hasLC SpawnScopeS _ instSS.toAtomicMutexGpreS .int
          (LLBC.Iris.evalTySem (dynSpawnScopeAdtEnv (hlc := .hasLC) (GF := SpawnScopeS)) .int)
      rw [dynSpawnScopeAdtEnv_eq hSS]
      exact @evalAdtSpecSem_ss_mutex .hasLC SpawnScopeS _ instSS .int)
    rfl rfl (by decide) (f_sem := scopeMutexMainSem) rfl
    (fun {inst} γt => by
      letI : AtomicMutexGpreS SpawnScopeS := instSS.toAtomicMutexGpreS
      exact @wp_scope_mutex_main .hasLC SpawnScopeS inst instSS γt)

end ClientsAndAdequacy

/-- Printable summary of all verified LLBC and PL programs in `UnsafeSpawnAndScope`. -/
def example_unsafe_spawn_and_scope : IO Unit := do
  IO.println "=== unsafe_spawn_and_scope (spawn, JoinHandle<T>, thread::scope) ==="
  IO.println ("Detached spawn (LLBC):\n" ++ LLBC.Prog.toStr [detachedWorkerDecl, detachedMainDecl])
  IO.println ("Detached spawn (PL):\n" ++
    PL.Prog.toStr (PL.compileProg [detachedWorkerDecl, detachedMainDecl] ++ detachedExternFuns.map (·.plDecl)))
  IO.println ("JoinHandle<Int> (LLBC):\n" ++ LLBC.Prog.toStr [joinableMainDecl])
  IO.println ("JoinHandle<Int> (PL):\n" ++
    PL.Prog.toStr (PL.compileProg [joinableMainDecl] ++ joinableExternFuns.map (·.plDecl)))
  IO.println ("thread::scope + Mutex<Int> (LLBC):\n" ++
    LLBC.Prog.toStr [bumpLockedDecl, scopeWorker1Decl, scopeWorker2Decl, scopeMutexMainDecl])
  IO.println ("thread::scope + Mutex<Int> (PL):\n" ++
    PL.Prog.toStr
      (PL.compileProg [bumpLockedDecl, scopeWorker1Decl, scopeWorker2Decl, scopeMutexMainDecl] ++
        scopeMutexExternFuns.map (·.plDecl)))

end LeanDev.LLBC.UnsafeSpawnAndScope
