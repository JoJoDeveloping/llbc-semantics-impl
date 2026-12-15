import LeanDev.Examples.Lib.Arc
import LeanDev.Examples.Lib.Cell
import LeanDev.Examples.Lib.AtomicMutex
import LeanDev.Examples.Lib.MutexScope
import LeanDev.Examples.Lib.SpawnSound
import LeanDev.UnsafeAutomationProj
import Iris.Instances.Lib.GhostVar

/-!
# End-to-End Concurrent `Arc<T>` Client Suite (`UnsafeArc`)

Composes the open `Cell<T>`, `AtomicI32`, `Mutex<T>`, `JoinHandle<T>`, and `Arc<T>` libraries
via `extendLLBCS` (`ArcDemoS`), `arcDemoAdtEnv`, and `MagicSpecs.ofDomainsFix` (`arcDemoMSpecs`),
and verifies four end-to-end concurrent Rust/LLBC adequacy theorems:
1. `arc_mutex_joinable_adequate`: `Arc<Mutex<Int>>` shared with a joinable `thread::spawn` worker.
2. `arc_mutex_detached_adequate`: `Arc<Mutex<Int>>` shared with a detached `thread::spawn` worker.
3. `arc_atomic_spawn_adequate`: `Arc<AtomicI32>` CAS spin-loop concurrency with client invariant `userAtomicArcN`.
4. `arc_mutex_cell_adequate`: `Arc<Mutex<Cell<Int>>>` demonstrating `Send + !Sync` promotion to `Arc : Send + Sync`.
-/

namespace LeanDev.LLBC.UnsafeArc

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.UnsafeAutomation
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp (SpecE SpecCall SpecRetShape)
open LeanDev.LLBCSharp.IrisWP
open LeanDev.Examples.Lib.GhostKit (NatMapF)
open LeanDev.LLBC.ArcLib
open LeanDev.LLBC.CellLib
open LeanDev.LLBC.MutexLib
open LeanDev.LLBC.SpawnLib
open _root_.Iris _root_.Iris.Std _root_.Iris.Std.LawfulSet _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode _root_.Iris.ProgramLogic

/-! ## Section 1: Composed Ghost State (`ArcDemoGpreS`, `ArcDemoS`) -/

section GhostFunctors

/-- Combined pre-initialization ghost-state class for `Cell<T>`, `AtomicI32`, `Mutex<T>`,
    `JoinHandle<T>`, `spawn`, `GhostVar Int`, and `Arc<T>`. -/
class ArcDemoGpreS (GF : BundledGFunctors)
    extends CellGpreS GF, AtomicMutexGpreS GF, SpawnGpreS GF, ArcGpreS GF, GhostVarG GF Int

/-- Canonical `BundledGFunctors` extending `LLBC.Iris.LLBCS` (`0..12`) at indices `13..23`:
    - `13`: `CellModelF`
    - `14..15`: `AtomicModelF`, `MutexF`
    - `16..19`: `JRegF`, `ChanF`, `PanicF`, `GhostVarF Int`
    - `20..23`: `ArcRegF`, `ArcCloneMapF`, `ArcDerefMapF`, `ArcDeadF` -/
def ArcDemoS : BundledGFunctors :=
  extendLLBCS
    [ ⟨CellModelF⟩
    , ⟨AtomicModelF⟩, ⟨MutexF⟩
    , ⟨JRegF⟩, ⟨ChanF⟩, ⟨PanicF⟩, ⟨GhostVarF Int⟩
    , ⟨ArcRegF⟩, ⟨ArcCloneMapF⟩, ⟨ArcDerefMapF⟩, ⟨ArcDeadF⟩ ]

instance instLLBCBaseGpreS_ArcDemoS : LLBC.Iris.LLBCBaseGpreS .hasLC ArcDemoS :=
  instLLBCBaseGpreS_extendLLBCS _

instance instCellGpreS_ArcDemoS : CellGpreS ArcDemoS where
  cellElem := ⟨13, rfl⟩

instance instAtomicMutexGpreS_ArcDemoS : AtomicMutexGpreS ArcDemoS where
  atomicElem := ⟨14, rfl⟩
  mutexElem := ⟨15, rfl⟩

instance instSpawnGpreS_ArcDemoS : SpawnGpreS ArcDemoS where
  jregElem := ⟨16, rfl⟩
  chanElem := ⟨17, rfl⟩
  panicElem := ⟨18, rfl⟩

instance instGhostVarInt_ArcDemoS : GhostVarG ArcDemoS Int :=
  @GhostVarG.mk _ _ ⟨19, rfl⟩

instance instArcGpreS_ArcDemoS : ArcGpreS ArcDemoS where
  arcRegElem := ⟨20, rfl⟩
  arcCloneElem := ⟨⟨21, rfl⟩⟩
  arcDerefElem := ⟨⟨22, rfl⟩⟩
  arcDeadElem := ⟨23, rfl⟩

instance instArcDemoGpreS_ArcDemoS : ArcDemoGpreS ArcDemoS where

@[instance_reducible]
noncomputable def chosenArcDemoGpreS (GF : BundledGFunctors)
    (h : Nonempty (ArcDemoGpreS GF)) : ArcDemoGpreS GF :=
  Classical.choice h

end GhostFunctors

/-! ## Section 2: Composed Open `SemAdtEnv` (`arcDemoAdtEnv`, `dynArcDemoAdtEnv`) -/

section ComposedAdtEnv

/-- Combined open `SemAdtEnv` dispatching across `AtomicI32`, `Cell<T>`, `Mutex<T>`,
    `JoinHandle<T>`, and `Arc<T>`. -/
def arcDemoAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [ArcDemoGpreS GF] :
    LLBC.Iris.SemAdtEnv hlc GF := fun s args =>
  if h : s = atomicI32Spec then
    cast (congrArg (LLBC.Iris.SemAdtEntry hlc GF) h.symm) atomicSemAdtEntry
  else match args with
  | [(_, I_T)] =>
    match s.typeArgs with
    | .cons τ .nil =>
      if hc : s = cellSpec τ then
        cast (congrArg (LLBC.Iris.SemAdtEntry hlc GF) hc.symm) (cellSemAdtEntry τ I_T)
      else if hm : s = mutexSpec τ then
        cast (congrArg (LLBC.Iris.SemAdtEntry hlc GF) hm.symm) (mutexSemAdtEntry τ I_T)
      else if hj : s = joinHandleSpec τ then
        cast (congrArg (LLBC.Iris.SemAdtEntry hlc GF) hj.symm) (joinHandleSemAdtEntry τ)
      else if ha : s = arcSpec τ then
        cast (congrArg (LLBC.Iris.SemAdtEntry hlc GF) ha.symm) (arcSemAdtEntry τ)
      else LLBC.Iris.SemAdtEntry.empty s
    | _ => LLBC.Iris.SemAdtEntry.empty s
  | _ => LLBC.Iris.SemAdtEntry.empty s

theorem arcDemoAdtEnv_wf {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [ArcDemoGpreS GF] :
    LLBC.Iris.WellFormedSemAdtEnv (arcDemoAdtEnv (hlc := hlc) (GF := GF)) :=
  LLBC.Iris.WellFormedSemAdtEnv.ofEntries _

private theorem adtSpec_ne_of_name_eq_false {s₁ s₂ : LLBC.AdtSpec}
    (hne : (s₁.name == s₂.name) = false) : s₁ ≠ s₂ := by
  intro h
  have h1 : (s₁.name == s₂.name) = true := beq_iff_eq.mpr (congrArg LLBC.AdtSpec.name h)
  rw [h1] at hne
  cases hne

@[simp]
theorem evalAdtSpecSem_arcDemo_atomicI32 {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [ArcDemoGpreS GF] :
    LLBC.Iris.evalAdtSpecSem (arcDemoAdtEnv (hlc := hlc) (GF := GF)) atomicI32Spec =
      atomicSemAdtEntry := by
  rw [LLBC.Iris.evalAdtSpecSem_eq]
  dsimp only [arcDemoAdtEnv]
  rw [dite_eq_left_of_eq_true (eq_true rfl)]
  exact cast_eq _ _

theorem arcDemoAdtEnv_hasCellAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [ArcDemoGpreS GF] :
    HasCellAdtEnv (arcDemoAdtEnv (hlc := hlc) (GF := GF)) := by
  intro τ
  rw [LLBC.Iris.evalAdtSpecSem_eq]
  dsimp only [arcDemoAdtEnv, LLBC.Iris.evalTyListSem]
  have h1 : cellSpec τ ≠ atomicI32Spec := adtSpec_ne_of_name_eq_false rfl
  rw [dite_eq_right_of_eq_false (eq_false h1)]
  have hta : (cellSpec τ).typeArgs = .cons τ .nil := rfl
  rw [hta]
  dsimp only [LLBC.Iris.evalTyListSem]
  rw [dite_eq_left_of_eq_true (eq_true rfl)]
  exact cast_eq _ _

@[simp]
theorem evalAdtSpecSem_arcDemo_mutex {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [ArcDemoGpreS GF] (τ : LLBC.Ty) :
    LLBC.Iris.evalAdtSpecSem (arcDemoAdtEnv (hlc := hlc) (GF := GF)) (mutexSpec τ) =
      mutexSemAdtEntry τ (LLBC.Iris.evalTySem (arcDemoAdtEnv (hlc := hlc) (GF := GF)) τ) := by
  rw [LLBC.Iris.evalAdtSpecSem_eq]
  dsimp only [arcDemoAdtEnv, LLBC.Iris.evalTyListSem]
  have h1 : mutexSpec τ ≠ atomicI32Spec := adtSpec_ne_of_name_eq_false rfl
  have h2 : mutexSpec τ ≠ cellSpec τ := adtSpec_ne_of_name_eq_false rfl
  rw [dite_eq_right_of_eq_false (eq_false h1)]
  have hta : (mutexSpec τ).typeArgs = .cons τ .nil := rfl
  rw [hta]
  dsimp only [LLBC.Iris.evalTyListSem]
  rw [dite_eq_right_of_eq_false (eq_false h2), dite_eq_left_of_eq_true (eq_true rfl)]
  exact cast_eq _ _

@[simp]
theorem evalAdtSpecSem_arcDemo_joinHandle {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [ArcDemoGpreS GF] (τ : LLBC.Ty) :
    LLBC.Iris.evalAdtSpecSem (arcDemoAdtEnv (hlc := hlc) (GF := GF)) (joinHandleSpec τ) =
      joinHandleSemAdtEntry τ := by
  rw [LLBC.Iris.evalAdtSpecSem_eq]
  dsimp only [arcDemoAdtEnv, LLBC.Iris.evalTyListSem]
  have h1 : joinHandleSpec τ ≠ atomicI32Spec := adtSpec_ne_of_name_eq_false rfl
  have h2 : joinHandleSpec τ ≠ cellSpec τ := adtSpec_ne_of_name_eq_false rfl
  have h3 : joinHandleSpec τ ≠ mutexSpec τ := adtSpec_ne_of_name_eq_false rfl
  rw [dite_eq_right_of_eq_false (eq_false h1)]
  have hta : (joinHandleSpec τ).typeArgs = .cons τ .nil := rfl
  rw [hta]
  dsimp only [LLBC.Iris.evalTyListSem]
  rw [dite_eq_right_of_eq_false (eq_false h2), dite_eq_right_of_eq_false (eq_false h3),
    dite_eq_left_of_eq_true (eq_true rfl)]
  exact cast_eq _ _

theorem arcDemoAdtEnv_hasArcAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [ArcDemoGpreS GF] :
    HasArcAdtEnv (arcDemoAdtEnv (hlc := hlc) (GF := GF)) := by
  intro τ
  rw [LLBC.Iris.evalAdtSpecSem_eq]
  dsimp only [arcDemoAdtEnv, LLBC.Iris.evalTyListSem]
  have h1 : arcSpec τ ≠ atomicI32Spec := adtSpec_ne_of_name_eq_false rfl
  have h2 : arcSpec τ ≠ cellSpec τ := adtSpec_ne_of_name_eq_false rfl
  have h3 : arcSpec τ ≠ mutexSpec τ := adtSpec_ne_of_name_eq_false rfl
  have h4 : arcSpec τ ≠ joinHandleSpec τ := adtSpec_ne_of_name_eq_false rfl
  rw [dite_eq_right_of_eq_false (eq_false h1)]
  have hta : (arcSpec τ).typeArgs = .cons τ .nil := rfl
  rw [hta]
  dsimp only [LLBC.Iris.evalTyListSem]
  rw [dite_eq_right_of_eq_false (eq_false h2), dite_eq_right_of_eq_false (eq_false h3),
    dite_eq_right_of_eq_false (eq_false h4), dite_eq_left_of_eq_true (eq_true rfl)]
  exact cast_eq _ _

/-- `SemAdtEnv` adapter for `LinkedProg.adtEnv`, dispatching to `arcDemoAdtEnv` when `ArcDemoGpreS GF` holds. -/
noncomputable def dynArcDemoAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] : LLBC.Iris.SemAdtEnv hlc GF :=
  @dite _ (Nonempty (ArcDemoGpreS GF)) (Classical.propDecidable _)
    (fun h => @arcDemoAdtEnv hlc GF _ (chosenArcDemoGpreS GF h))
    (fun _ => LLBC.Iris.SemAdtEnv.empty)

theorem dynArcDemoAdtEnv_wf {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] :
    LLBC.Iris.WellFormedSemAdtEnv (dynArcDemoAdtEnv (hlc := hlc) (GF := GF)) := by
  unfold dynArcDemoAdtEnv
  by_cases h : Nonempty (ArcDemoGpreS GF)
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    exact @arcDemoAdtEnv_wf hlc GF _ (chosenArcDemoGpreS GF h)
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    exact LLBC.Iris.WellFormedSemAdtEnv.empty

theorem dynArcDemoAdtEnv_eq {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] (h : Nonempty (ArcDemoGpreS GF)) :
    dynArcDemoAdtEnv (hlc := hlc) (GF := GF) =
      @arcDemoAdtEnv hlc GF _ (chosenArcDemoGpreS GF h) := by
  unfold dynArcDemoAdtEnv
  exact dite_eq_left_of_eq_true (eq_true h)

end ComposedAdtEnv

/-! ## Section 3: Composed `ThreadMagicSpecs` via `MagicSpecs.ofDomainsFix` -/

section ContSpecsAndComposedMSpecs

section Domains

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]

local instance instInvGS_arcDemo : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS

/-- Non-recursive `base` domains (`"cell"`, `"atomic"`, `"mutex"`, `"join"`, `"arc"`)
    for `MagicSpecs.ofDomainsFix`. -/
def arcDemoBase : LLBC.ThreadId → String → MagicSpecs GF SpecE :=
  fun γt dom =>
    if dom = "cell" then cellMagicSpecs γt
    else if dom = "atomic" then atomicMagicSpecs
    else if dom = "mutex" then mutexScopeMagicSpecs
    else if dom = "join" then joinMagicSpecs
    else if dom = "arc" then arcMagicSpecs
    else MagicSpecs.empty

/-- Recursive `extra` domain (`"spawn"`) for `MagicSpecs.ofDomainsFix`. -/
def arcSpawnExtra (fnEnv : LLBCSharp.FnEnv SpecE) :
    ThreadMagicSpecs GF SpecE → LLBC.ThreadId → String → MagicSpecs GF SpecE :=
  fun self _ dom =>
    if dom = "spawn" then spawnExtraSpecs fnEnv self
    else MagicSpecs.empty

instance instContractiveArcSpawnExtra (fnEnv : LLBCSharp.FnEnv SpecE) :
    OFE.Contractive (arcSpawnExtra (hlc := hlc) (GF := GF) fnEnv) :=
  instContractiveSpawnExtra (hlc := hlc) (GF := GF) fnEnv

/-- Composed guarded fixed-point `ThreadMagicSpecs` for all `Arc<T>` concurrent demos. -/
noncomputable def arcDemoMSpecs (fnEnv : LLBCSharp.FnEnv SpecE) : ThreadMagicSpecs GF SpecE :=
  MagicSpecs.ofDomainsFix arcDemoBase (arcSpawnExtra fnEnv)

theorem hasCellMagicSpecs_arcDemo (fnEnv : LLBCSharp.FnEnv SpecE) :
    HasCellMagicSpecs (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv) := by
  intro γt c M Ψ hc
  rw [arcDemoMSpecs, MagicSpecs.ofDomainsFix_unfold]
  dsimp only [MagicSpecs.ofDomains, MagicSpecs.or, arcDemoBase, arcSpawnExtra]
  rw [hc]
  simp only [↓reduceIte, show ¬ (("cell" : String) = "spawn") by decide, MagicSpecs.empty_run]
  iintro H
  imod H
  icases H with (H | H)
  · imodintro; iexact H
  · imod H; iexfalso; iexact H

theorem cellMagicSpecsIn_arcDemo (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId) :
    CellMagicSpecsIn γt (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) := by
  intro c M Ψ hc
  dsimp only [arcDemoMSpecs]
  iintro H
  iapply (MagicSpecs.ofDomainsFix_base arcDemoBase (arcSpawnExtra fnEnv) γt)
  dsimp only [arcDemoBase]
  rw [hc]
  simp only [↓reduceIte]
  iexact H

theorem hasArcMagicSpecs_arcDemo (fnEnv : LLBCSharp.FnEnv SpecE) :
    HasArcMagicSpecs (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv) :=
  hasArcMagicSpecs_ofDomainsFix arcDemoBase (arcSpawnExtra fnEnv)
    (fun _ => rfl) (fun _ _ => rfl)

theorem arcMagicSpecsIn_arcDemo (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId) :
    ArcMagicSpecsIn (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) :=
  arcMagicSpecsIn_ofDomainsFix arcDemoBase (arcSpawnExtra fnEnv) γt rfl

theorem hasJoinMagicSpecs_arcDemo (fnEnv : LLBCSharp.FnEnv SpecE) :
    HasJoinMagicSpecs (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv) :=
  hasJoinMagicSpecs_ofDomainsFix arcDemoBase (arcSpawnExtra fnEnv)
    (fun _ => rfl) (fun _ _ => rfl)

theorem hasSpawnMagicSpecs_arcDemo (fnEnv : LLBCSharp.FnEnv SpecE) :
    HasSpawnMagicSpecs fnEnv (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv) :=
  hasSpawnMagicSpecs_ofDomainsFix fnEnv arcDemoBase (arcSpawnExtra fnEnv)
    (fun _ => rfl) (fun _ _ => rfl)

theorem arcDemoMSpecs_domain_atomic (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF) (hc : c.domain = "atomic") :
    (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt).run c M Ψ ⊢ atomicMagicSpecs.run c M Ψ := by
  rw [arcDemoMSpecs, MagicSpecs.ofDomainsFix_unfold]
  dsimp only [MagicSpecs.ofDomains, MagicSpecs.or, arcDemoBase, arcSpawnExtra]
  rw [hc]
  simp only [show ¬ (("atomic" : String) = "cell") by decide, ↓reduceIte,
    show ¬ (("atomic" : String) = "spawn") by decide, MagicSpecs.empty_run]
  iintro H
  iapply atomicMagicSpecs.fupd_absorb
  imod H
  icases H with (H | H)
  · imodintro; iexact H
  · imod H; iexfalso; iexact H

theorem arcDemoMSpecs_domain_mutex (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF) (hc : c.domain = "mutex") :
    (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt).run c M Ψ ⊢
      mutexScopeMagicSpecs.run c M Ψ := by
  rw [arcDemoMSpecs, MagicSpecs.ofDomainsFix_unfold]
  dsimp only [MagicSpecs.ofDomains, MagicSpecs.or, arcDemoBase, arcSpawnExtra]
  rw [hc]
  simp only [show ¬ (("mutex" : String) = "cell") by decide,
    show ¬ (("mutex" : String) = "atomic") by decide, ↓reduceIte,
    show ¬ (("mutex" : String) = "spawn") by decide, MagicSpecs.empty_run]
  iintro H
  iapply (mutexScopeMagicSpecs (hlc := hlc) (GF := GF)).fupd_absorb
  imod H
  icases H with (H | H)
  · imodintro; iexact H
  · imod H; iexfalso; iexact H

/-! ### Client ITree WP Triggers for `spawn`, `join`, and `mutexScope` in `arcDemoMSpecs` -/

theorem wp_arc_spawn_detached (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (cbName : LLBC.FunName) (cb_sem : LLBCSharp.FnSem SpecE) (hv_env : LLBC.DataVal)
    (hcb : fnEnv cbName = some cb_sem) :
    ⊢@{IProp GF}
      (∀ γt_child : LLBC.ThreadId,
        ▷ wpWith (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt_child) ⊤ iprop(True)
            (cb_sem [hv_env]) (fun _ => iprop(True))) -∗
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (SpecE.call "spawn" "detached" [.adt cbName .unit, hv_env] (.data .unit))
        (fun _ => iprop(True)) := by
  iintro Hchild
  erw [MagicSpecs.wp_specE_call]
  dsimp only [arcDemoMSpecs]
  iapply (MagicSpecs.ofDomainsFix_extra arcDemoBase (arcSpawnExtra fnEnv) γt)
  dsimp only [arcSpawnExtra]
  simp only [↓reduceIte, spawnExtraSpecs_run, spawnContTbl]
  rw [condContSpec_run]
  simp only [↓reduceIte]
  rw [optContSpec_run, hcb]
  dsimp only [spawnDetachedContSpec]
  imodintro
  iframe Hchild

theorem wp_arc_spawn_joinable (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (cbName : LLBC.FunName) (cb_sem : LLBCSharp.FnSem SpecE) (hv_env : LLBC.DataVal)
    (τ_R : LLBC.Ty) (Φ_child : Option LLBC.DataVal → IProp GF)
    (hcb : fnEnv cbName = some cb_sem) :
    ⊢@{IProp GF}
      (∀ γt_child : LLBC.ThreadId,
        ▷ wpWith (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt_child) ⊤ (Φ_child none)
            (cb_sem [hv_env])
            (fun
              | .inl (r_hv, _) => Φ_child (some r_hv)
              | .inr _ => Φ_child none)) -∗
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (SpecE.call "spawn" "joinable" [.adt cbName .unit, hv_env, encodeTy τ_R]
          (.data (.adt "JoinHandle" .nat)))
        (fun jid : Nat => joinToken jid τ_R Φ_child) := by
  iintro Hchild
  erw [MagicSpecs.wp_specE_call]
  dsimp only [arcDemoMSpecs]
  iapply (MagicSpecs.ofDomainsFix_extra arcDemoBase (arcSpawnExtra fnEnv) γt)
  dsimp only [arcSpawnExtra]
  simp only [↓reduceIte, spawnExtraSpecs_run, spawnContTbl]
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
    iapply (wpWith_wand (Φ₁ := _)) $$ [] Hc
    iintro %x Hx
    cases x with
    | inl p => rcases p with ⟨_, _⟩; iexact Hx
    | inr _ => iexact Hx
  · iintro %jid Htok
    imodintro; iexact Htok

theorem wp_arc_join (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (jid : Nat) (τ : LLBC.Ty) (Φ_child : Option LLBC.DataVal → IProp GF) :
    joinToken jid τ Φ_child -∗
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (SpecE.call "join" "join" [.adt "JoinHandle" (.nat jid), encodeTy τ]
          (.optData (LLBC.eraseTyDataLLBC τ)))
        (fun opt_r => Φ_child (opt_r.map (LLBC.toDataValD (LLBC.eraseTyDataLLBC τ)))) := by
  iintro Htok
  erw [MagicSpecs.wp_specE_call]
  dsimp only [arcDemoMSpecs]
  iapply (MagicSpecs.ofDomainsFix_base arcDemoBase (arcSpawnExtra fnEnv) γt)
  dsimp only [arcDemoBase]
  simp only [show ¬ (("join" : String) = "cell") by decide,
    show ¬ (("join" : String) = "atomic") by decide,
    show ¬ (("join" : String) = "mutex") by decide, ↓reduceIte,
    joinMagicSpecs_run, joinMagicSpecsTbl]
  rw [condContSpec_run]
  simp only [_root_.and_self, ↓reduceIte]
  rw [optContSpec_run, decodeTy_encode]
  dsimp only [joinContSpec, hoareToContSpec, joinHoare]
  imodintro
  iexists Φ_child
  isplitl [Htok]
  · isplit; · ipureintro; rfl
    iexact Htok
  · iintro %opt_r HΦ
    imodintro; iexact HΦ

theorem wp_arc_mutex_into_inner_scope (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (mid : Nat) (γ_u : GName) (P : LLBC.DataVal → IProp GF) (L_inv : IProp GF)
    (τ_D : LLBC.DataTy) :
    □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u (scopeMutexBody mid P L_inv) -∗
      CancelableInvariant.own γ_u 1 -∗
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (SpecE.call "mutex" "into_inner" [.adt "Mutex" (.nat mid)] (.data τ_D))
        (fun r => P (LLBC.toDataValD τ_D r)) := by
  iintro #Hcinv Ho_u
  erw [MagicSpecs.wp_specE_call]
  dsimp only [arcDemoMSpecs]
  iapply (MagicSpecs.ofDomainsFix_base arcDemoBase (arcSpawnExtra fnEnv) γt)
  dsimp only [arcDemoBase, mutexScopeMagicSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare]
  simp only [show ¬ (("mutex" : String) = "cell") by decide,
    show ¬ (("mutex" : String) = "atomic") by decide, ↓reduceIte]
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

theorem wp_arc_mutex_acquire_scope (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (mid : Nat) (γ_u : GName) (q_u : Qp)
    (P : LLBC.DataVal → IProp GF) (L_inv : IProp GF) (R : LLBC.DataVal → IProp GF)
    (ht_P : ∀ hv, BI.Timeless (P hv)) (ht_L : BI.Timeless L_inv)
    (τ_D : LLBC.DataTy) :
    □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u (scopeMutexBody mid P L_inv) -∗
      CancelableInvariant.own γ_u q_u -∗
      (∀ hv, P hv ==∗ L_inv ∗ R hv) -∗
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (SpecE.call "mutex" "acquire" [.adt "Mutex" (.nat mid)] (.data τ_D))
        (fun r => iprop(CancelableInvariant.own γ_u q_u ∗ ∃ hv, ⌜LLBC.toDataValD τ_D r = hv⌝ ∗ R hv)) := by
  iintro #Hcinv Ho_u Hvs
  erw [MagicSpecs.wp_specE_call]
  dsimp only [arcDemoMSpecs]
  iapply (MagicSpecs.ofDomainsFix_base arcDemoBase (arcSpawnExtra fnEnv) γt)
  dsimp only [arcDemoBase, mutexScopeMagicSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare]
  simp only [show ¬ (("mutex" : String) = "cell") by decide,
    show ¬ (("mutex" : String) = "atomic") by decide, ↓reduceIte]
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

theorem wp_arc_mutex_release_scope (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (mid : Nat) (γ_u : GName) (q_u : Qp)
    (P : LLBC.DataVal → IProp GF) (L_inv Q_rel S_out : IProp GF)
    (ht_P : ∀ hv, BI.Timeless (P hv)) (ht_L : BI.Timeless L_inv)
    (hv' : LLBC.DataVal) :
    □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u (scopeMutexBody mid P L_inv) -∗
      CancelableInvariant.own γ_u q_u -∗
      Q_rel -∗
      (Q_rel -∗ L_inv ==∗ P hv' ∗ S_out) -∗
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (SpecE.call "mutex" "release" [.adt "Mutex" (.nat mid), hv'] (.data .unit))
        (fun _ : Unit => iprop(CancelableInvariant.own γ_u q_u ∗ S_out)) := by
  iintro #Hcinv Ho_u HQ Hvs
  erw [MagicSpecs.wp_specE_call]
  dsimp only [arcDemoMSpecs]
  iapply (MagicSpecs.ofDomainsFix_base arcDemoBase (arcSpawnExtra fnEnv) γt)
  dsimp only [arcDemoBase, mutexScopeMagicSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare]
  simp only [show ¬ (("mutex" : String) = "cell") by decide,
    show ¬ (("mutex" : String) = "atomic") by decide, ↓reduceIte]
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

private theorem cast_cast_eq' {α β : Sort _} (h1 : β = α) (h2 : α = β) (x : α) :
    cast h1 (cast h2 x) = x :=
  eq_of_heq ((cast_heq h1 _).trans (cast_heq h2 x))

private theorem bind_cast_itree' {E : LeanDev.ITree.Effect} {α β γ : Type}
    (h : ITree E α = ITree E β) (he : α = β) (t : ITree E α) (k : β → ITree E γ) :
    ITree.bind (cast h t) k = ITree.bind t (fun x => k (cast he x)) := by
  cases he; rfl

private theorem noUnwind_cast_itree' {E : LeanDev.ITree.Effect} {α β : Type}
    (h : ITree (BaseE ⊕ₑ E) α = ITree (BaseE ⊕ₑ E) β) (he : α = β)
    {t : ITree (BaseE ⊕ₑ E) α} (ht : LLBCSharp.ITree.NoUnwind t) :
    LLBCSharp.ITree.NoUnwind (cast h t) := by
  cases he; exact ht

private theorem noUnwind_specE_call (domain op : String) (args : List LLBC.DataVal)
    (ret : SpecRetShape) (extra : Option (_root_.Iris.Qp × LLBC.Val) := none) :
    LLBCSharp.ITree.NoUnwind (SpecE.call domain op args ret extra) := by
  dsimp only [SpecE.call, ITree.trigger, LeanDev.ITree.Subeffect.map]
  exact LLBCSharp.noUnwindWith_vis_inr (E := SpecE) (P := fun _ => True)
    ({ domain, op, args, extra, ret } : SpecCall)
    (fun _ => LLBCSharp.noUnwindWith_ret (P := fun _ => True) trivial)

private theorem wp_eq_wpWith {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : LeanDev.ITree.Effect.{0}} {R : Type}
    (MSpecs : MagicSpecs GF E) (M : CoPset)
    (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    LeanDev.ITree.Iris.wp MSpecs M t Φ =
      LeanDev.ITree.Iris.wpWith MSpecs M iprop(False) t Φ := rfl

private theorem wpWithAbort_false_eq_wpWith {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : LeanDev.ITree.Effect.{0}} {R : Type}
    (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_panic : IProp GF)
    (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    LeanDev.ITree.Iris.wpWithAbort MSpecs M Φ_panic iprop(False) t Φ =
      LeanDev.ITree.Iris.wpWith MSpecs M Φ_panic t Φ := rfl

theorem wp_arc_new_extern (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (τ : LLBC.Ty) (name : String) (hv : LLBC.DataVal)
    (x : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ))
    (hx : LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) x = hv)
    (hnb : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false)
    (hval : LLBCSharp.DataValHasTy hv (LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy τ))) :
    ⊢@{IProp GF}
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        ((arcNewExternOf τ name).fSem [hv])
        (fun res => iprop(∃ p : Nat × Nat,
          ⌜res = .inl (.adt "Arc" (.prod (.nat p.1) (.nat p.2)), [])⌝ ∗ ArcCtx τ p.1 hv)) := by
  have h1 : (LLBCSharp.Ty.adt (arcSpec τ)).hasMutBorrows = Bool.false :=
    LLBCSharp.IrisWP.hasMutBorrows_false_of_hasBorrows_false (by
      simp [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows,
        LLBC.TyList.hasBorrows, ← hasBorrows_toSymbolicTy, hnb])
  have h1' : (arcSpec τ).hasMutBorrowsIn (arcSpec τ).allRegions = Bool.false := h1
  have h2 : (LLBCSharp.toSymbolicTy τ).hasMutBorrows = Bool.false :=
    hasMutBorrows_false_of_hasBorrows_false hnb
  have hno_mut : (arcNewSigOf τ name).toSymbolicStub.hasMutSignature = Bool.false := by
    dsimp only [arcNewSigOf, LLBC.FunSig.toSymbolicStub]
    simp only [LLBCSharp.FunDecl.hasMutSignature, List.map, List.any, LLBCSharp.toSymbolicTy,
      LLBCSharp.Ty.hasMutBorrows, Bool.or_false, h1', h2]
  have hno_ns_mut : (arcNewSigOf τ name).toSymbolicStub.hasNonStaticMutSignature = Bool.false :=
    UnsafeAutomation.hasNonStaticMutSignature_false_of_hasMutSignature_false hno_mut
  have hno_uw : LLBCSharp.ITree.NoUnwind (arcNewFnOf τ name x) :=
    noUnwind_cast_itree' _ (eraseReturn_noRegions (E := SpecE) rfl).symm
      (noUnwind_specE_call _ _ _ _ _)
  have hf :
      (arcNewExternOf τ name).fSem [hv] =
        ITree.bind (arcNewCore τ x) fun p =>
          .ret (.inl (LLBCSharp.wrapReturnData (arcNewSigOf τ name).toSymbolicStub
            (cast (eraseReturn_noRegions (E := SpecE) rfl).symm p))) := by
    dsimp only [arcNewExternOf, ExternFun.ofFnLean]
    rw [← hx]
    erw [LLBCSharp.wrapFnToSem_toDataTuple_tier1_noUnwind (arcNewSigOf τ name).toSymbolicStub
      (arcNewFnOf τ name) hno_ns_mut x hno_uw]
    dsimp only [arcNewFnOf]
    erw [bind_cast_itree' _ (eraseReturn_noRegions (E := SpecE) rfl).symm]
    rfl
  rw [hf]
  iapply wpWith_bind
  iapply (wpWith_arc_new (GF := GF) (arcMagicSpecsIn_arcDemo fnEnv γt) (M := ⊤) (Φ_panic := iprop(False)) τ x
    (fun p => iprop(wpWith (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤ iprop(False)
      (.ret (.inl (LLBCSharp.wrapReturnData (arcNewSigOf τ name).toSymbolicStub
        (cast (eraseReturn_noRegions (E := SpecE) rfl).symm p))))
      (fun res : LLBCSharp.FnOutcome SpecE => iprop(∃ p : Nat × Nat,
        ⌜res = .inl (.adt "Arc" (.prod (.nat p.1) (.nat p.2)), [])⌝ ∗ ArcCtx τ p.1 hv))))
    (hx ▸ hval))
  iintro %p #Hctx
  imodintro
  rw [wpWith_ret]
  imodintro
  iexists p
  isplitl []
  · ipureintro
    dsimp only [LLBCSharp.wrapReturnData]
    rw [dite_eq_right (fun hbad => by simp [hno_ns_mut] at hbad)]
    erw [cast_cast_eq']
    rfl
  · rw [← hx]; iexact Hctx

theorem wp_arc_clone_extern (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (τ : LLBC.Ty) (name : String) (p : Nat × Nat) (hv : LLBC.DataVal)
    (hval : LLBCSharp.DataValHasTy hv (LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy τ)))
    (hnb : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false := by decide) :
    ArcCtx τ p.1 hv -∗
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        ((arcCloneExternOf τ name).fSem [.adt "Arc" (.prod (.nat p.1) (.nat p.2))])
        (fun res => iprop(∃ p' : Nat × Nat,
          ⌜res = .inl (.adt "Arc" (.prod (.nat p'.1) (.nat p'.2)), []) ∧ p'.1 = p.1⌝ ∗ ArcCtx τ p'.1 hv)) := by
  iintro #Hctx
  have h1 : (LLBCSharp.Ty.adt (arcSpec τ)).hasMutBorrows = Bool.false :=
    LLBCSharp.IrisWP.hasMutBorrows_false_of_hasBorrows_false (by
      simp [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows,
        LLBC.TyList.hasBorrows, ← hasBorrows_toSymbolicTy, hnb])
  have h1' : (arcSpec τ).hasMutBorrowsIn (arcSpec τ).allRegions = Bool.false := h1
  have hno_mut : (arcCloneSigOf τ name).toSymbolicStub.hasMutSignature = Bool.false := by
    dsimp only [arcCloneSigOf, LLBC.FunSig.toSymbolicStub]
    simp only [LLBCSharp.FunDecl.hasMutSignature, List.map, List.any, LLBCSharp.toSymbolicTy,
      LLBCSharp.Ty.hasMutBorrows, Bool.or_false, h1']
  have hno_ns_mut : (arcCloneSigOf τ name).toSymbolicStub.hasNonStaticMutSignature = Bool.false :=
    UnsafeAutomation.hasNonStaticMutSignature_false_of_hasMutSignature_false hno_mut
  have hret_eq :
      (Nat × Nat) = LLBCSharp.EraseReturn SpecE (arcCloneSigOf τ name).toSymbolicStub := by
    rw [LLBCSharp.EraseReturn, hno_ns_mut]
    simp [LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy, arcSpec, LLBCSharp.eraseTy,
      LLBC.AdtSpec.model, LLBC.ModelTy.LeanTy]
  have hno_uw : LLBCSharp.ITree.NoUnwind (arcCloneFnOf τ name p) := by
    dsimp only [arcCloneFnOf]
    rw [dite_eq_left_of_eq_true (eq_true hno_mut)]
    exact noUnwind_cast_itree' _ hret_eq (noUnwind_specE_call _ _ _ _ _)
  have hf :
      (arcCloneExternOf τ name).fSem [.adt "Arc" (.prod (.nat p.1) (.nat p.2))] =
        ITree.bind (arcCloneCore τ p) fun p' =>
          .ret (.inl (LLBCSharp.wrapReturnData (arcCloneSigOf τ name).toSymbolicStub
            (cast hret_eq p'))) := by
    dsimp only [arcCloneExternOf, ExternFun.ofFnLean]
    erw [LLBCSharp.wrapFnToSem_toDataTuple_tier1_noUnwind (arcCloneSigOf τ name).toSymbolicStub
      (arcCloneFnOf τ name) hno_ns_mut p hno_uw]
    dsimp only [arcCloneFnOf]
    rw [dite_eq_left_of_eq_true (eq_true hno_mut)]
    erw [bind_cast_itree' _ hret_eq]
  rw [hf]
  iapply wpWith_bind
  iapply (wpWith_arc_clone (GF := GF) (arcMagicSpecsIn_arcDemo fnEnv γt) (M := ⊤) (Φ_panic := iprop(False)) τ p hv hval
    (fun p' => iprop(wpWith (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤ iprop(False)
      (.ret (.inl (LLBCSharp.wrapReturnData (arcCloneSigOf τ name).toSymbolicStub (cast hret_eq p'))))
      (fun res : LLBCSharp.FnOutcome SpecE => iprop(∃ p' : Nat × Nat,
        ⌜res = .inl (.adt "Arc" (.prod (.nat p'.1) (.nat p'.2)), []) ∧ p'.1 = p.1⌝ ∗ ArcCtx τ p'.1 hv)))))
    $$ Hctx
  iintro %p' %hp' #Hctx'
  imodintro
  rw [wpWith_ret]
  imodintro
  iexists p'
  isplitl []
  · ipureintro
    refine ⟨?_, hp'⟩
    dsimp only [LLBCSharp.wrapReturnData]
    rw [dite_eq_right (fun hbad => by simp [hno_ns_mut] at hbad)]
    erw [cast_cast_eq']
    rfl
  · rw [hp']; iexact Hctx'

theorem wp_arc_deref_extern (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (τ : LLBC.Ty) (hnb : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String) (p : Nat × Nat) (hv : LLBC.DataVal)
    (hval : LLBCSharp.DataValHasTy hv (LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy τ))) :
    ArcCtx τ p.1 hv -∗
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        ((arcDerefExternOf τ hnb name).fSem [.adt "Arc" (.prod (.nat p.1) (.nat p.2))])
        (fun res => iprop(⌜res = .inl (hv, [])⌝)) := by
  iintro #Hctx
  have h1 : (LLBCSharp.Ty.adt (arcSpec τ)).hasMutBorrows = Bool.false :=
    LLBCSharp.IrisWP.hasMutBorrows_false_of_hasBorrows_false (by
      simp [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows,
        LLBC.TyList.hasBorrows, ← hasBorrows_toSymbolicTy, hnb])
  have h1' : (arcSpec τ).hasMutBorrowsIn (arcSpec τ).allRegions = Bool.false := h1
  have h2 : (LLBCSharp.toSymbolicTy τ).hasMutBorrows = Bool.false :=
    hasMutBorrows_false_of_hasBorrows_false hnb
  have hno_mut : (arcDerefSigOf τ name).toSymbolicStub.hasMutSignature = Bool.false := by
    dsimp only [arcDerefSigOf, LLBC.FunSig.toSymbolicStub]
    simp only [LLBCSharp.FunDecl.hasMutSignature, List.map, List.any, LLBCSharp.toSymbolicTy,
      LLBCSharp.Ty.hasMutBorrows, Bool.or_false, h1', h2]
  have hno_ns_mut : (arcDerefSigOf τ name).toSymbolicStub.hasNonStaticMutSignature = Bool.false :=
    UnsafeAutomation.hasNonStaticMutSignature_false_of_hasMutSignature_false hno_mut
  have hret_eq :
      LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ) =
        LLBCSharp.EraseReturn SpecE (arcDerefSigOf τ name).toSymbolicStub := by
    rw [LLBCSharp.EraseReturn, hno_ns_mut]
    simp [LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy]
  have hno_uw : LLBCSharp.ITree.NoUnwind (arcDerefFnOf τ hnb name p) :=
    noUnwind_cast_itree' _ hret_eq
      (LLBCSharp.noUnwindWith_bind (noUnwind_specE_call _ _ _ _ _)
        (fun _ _ => LLBCSharp.noUnwindWith_ret trivial))
  have hf :
      (arcDerefExternOf τ hnb name).fSem [.adt "Arc" (.prod (.nat p.1) (.nat p.2))] =
        ITree.bind (arcDerefCore τ p) fun x =>
          .ret (.inl (LLBCSharp.wrapReturnData (arcDerefSigOf τ name).toSymbolicStub
            (cast hret_eq x))) := by
    dsimp only [arcDerefExternOf, ExternFun.ofFnLean]
    erw [LLBCSharp.wrapFnToSem_toDataTuple_tier1_noUnwind (arcDerefSigOf τ name).toSymbolicStub
      (arcDerefFnOf τ hnb name) hno_ns_mut p hno_uw]
    dsimp only [arcDerefFnOf]
    erw [bind_cast_itree' _ hret_eq]
  rw [hf]
  iapply wpWith_bind
  iapply (wpWith_arc_deref (GF := GF) (arcMagicSpecsIn_arcDemo fnEnv γt) (M := ⊤) (Φ_panic := iprop(False)) τ p hv hval
    (fun x => iprop(wpWith (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤ iprop(False)
      (.ret (.inl (LLBCSharp.wrapReturnData (arcDerefSigOf τ name).toSymbolicStub (cast hret_eq x))))
      (fun res : LLBCSharp.FnOutcome SpecE => iprop(⌜res = .inl (hv, [])⌝)))))
    $$ Hctx
  iintro %x %hx
  imodintro
  rw [wpWith_ret]
  imodintro
  ipureintro
  dsimp only [LLBCSharp.wrapReturnData]
  rw [dite_eq_right (fun hbad => by simp [hno_ns_mut] at hbad)]
  erw [cast_cast_eq']
  rw [toDataValD_eraseTyToData] at hx
  exact congrArg Sum.inl (Prod.ext hx rfl)

theorem wp_arc_drop_extern (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (τ : LLBC.Ty) (name : String) (p : Nat × Nat) (hv : LLBC.DataVal)
    (hval : LLBCSharp.DataValHasTy hv (LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy τ)))
    (hnb : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false := by decide) :
    ArcCtx τ p.1 hv -∗
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        ((arcDropExternOf τ name).fSem [.adt "Arc" (.prod (.nat p.1) (.nat p.2))])
        (fun res => iprop(⌜res = .inl (.lit .unit, [])⌝)) := by
  iintro #Hctx
  have h1 : (LLBCSharp.Ty.adt (arcSpec τ)).hasMutBorrows = Bool.false :=
    LLBCSharp.IrisWP.hasMutBorrows_false_of_hasBorrows_false (by
      simp [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows,
        LLBC.TyList.hasBorrows, ← hasBorrows_toSymbolicTy, hnb])
  have h1' : (arcSpec τ).hasMutBorrowsIn (arcSpec τ).allRegions = Bool.false := h1
  have hno_mut : (arcDropSigOf τ name).toSymbolicStub.hasMutSignature = Bool.false := by
    dsimp only [arcDropSigOf, LLBC.FunSig.toSymbolicStub]
    simp only [LLBCSharp.FunDecl.hasMutSignature, List.map, List.any, LLBCSharp.toSymbolicTy,
      LLBCSharp.Ty.hasMutBorrows, Bool.or_false, h1']
  have hno_ns_mut : (arcDropSigOf τ name).toSymbolicStub.hasNonStaticMutSignature = Bool.false :=
    UnsafeAutomation.hasNonStaticMutSignature_false_of_hasMutSignature_false hno_mut
  have hno_uw : LLBCSharp.ITree.NoUnwind (arcDropFnOf τ name p) :=
    noUnwind_cast_itree' _ (eraseReturn_noRegions (E := SpecE) rfl).symm
      (noUnwind_specE_call _ _ _ _ _)
  have hf :
      (arcDropExternOf τ name).fSem [.adt "Arc" (.prod (.nat p.1) (.nat p.2))] =
        ITree.bind (arcDropCore τ p) fun u =>
          .ret (.inl (LLBCSharp.wrapReturnData (arcDropSigOf τ name).toSymbolicStub
            (cast (eraseReturn_noRegions (E := SpecE) rfl).symm u))) := by
    dsimp only [arcDropExternOf, ExternFun.ofFnLean]
    erw [LLBCSharp.wrapFnToSem_toDataTuple_tier1_noUnwind (arcDropSigOf τ name).toSymbolicStub
      (arcDropFnOf τ name) hno_ns_mut p hno_uw]
    dsimp only [arcDropFnOf]
    erw [bind_cast_itree' _ (eraseReturn_noRegions (E := SpecE) rfl).symm]
    rfl
  rw [hf]
  iapply wpWith_bind
  iapply (wpWith_arc_drop (GF := GF) (arcMagicSpecsIn_arcDemo fnEnv γt) (M := ⊤) (Φ_panic := iprop(False)) τ p hv hval
    (fun u => iprop(wpWith (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤ iprop(False)
      (.ret (.inl (LLBCSharp.wrapReturnData (arcDropSigOf τ name).toSymbolicStub
        (cast (eraseReturn_noRegions (E := SpecE) rfl).symm u))))
      (fun res : LLBCSharp.FnOutcome SpecE => iprop(⌜res = .inl (.lit .unit, [])⌝)))))
    $$ Hctx
  imodintro
  rw [wpWith_ret]
  imodintro
  ipureintro
  dsimp only [LLBCSharp.wrapReturnData]
  rw [dite_eq_right (fun hbad => by simp [hno_ns_mut] at hbad)]
  erw [cast_cast_eq']
  rfl

theorem wp_arc_try_unwrap_extern (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (τ : LLBC.Ty) (hnb : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String) (p : Nat × Nat) (hv : LLBC.DataVal)
    (hval : LLBCSharp.DataValHasTy hv (LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy τ))) :
    ArcCtx τ p.1 hv -∗
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        ((arcTryUnwrapExternOf τ name).fSem [.adt "Arc" (.prod (.nat p.1) (.nat p.2))])
        (fun res => iprop(⌜res = .inl (.inl hv, [])⌝ ∨
          ∃ p' : Nat × Nat, ⌜res = .inl (.inr (.adt "Arc" (.prod (.nat p'.1) (.nat p'.2))), []) ∧ p'.1 = p.1⌝ ∗
            ArcCtx τ p'.1 hv)) := by
  iintro #Hctx
  have h1 : (LLBCSharp.Ty.adt (arcSpec τ)).hasMutBorrows = Bool.false :=
    LLBCSharp.IrisWP.hasMutBorrows_false_of_hasBorrows_false (by
      simp [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows,
        LLBC.TyList.hasBorrows, ← hasBorrows_toSymbolicTy, hnb])
  have h1' : (arcSpec τ).hasMutBorrowsIn (arcSpec τ).allRegions = Bool.false := h1
  have h2 : (LLBCSharp.toSymbolicTy τ).hasMutBorrows = Bool.false :=
    hasMutBorrows_false_of_hasBorrows_false hnb
  have hno_mut : (arcTryUnwrapSigOf τ name).toSymbolicStub.hasMutSignature = Bool.false := by
    dsimp only [arcTryUnwrapSigOf, LLBC.FunSig.toSymbolicStub]
    simp only [LLBCSharp.FunDecl.hasMutSignature, List.map, List.any, LLBCSharp.toSymbolicTy,
      LLBCSharp.Ty.hasMutBorrows, Bool.or_false, h1', h2]
  have hno_ns_mut : (arcTryUnwrapSigOf τ name).toSymbolicStub.hasNonStaticMutSignature = Bool.false :=
    UnsafeAutomation.hasNonStaticMutSignature_false_of_hasMutSignature_false hno_mut
  have hno_uw : LLBCSharp.ITree.NoUnwind (arcTryUnwrapFnOf τ name p) :=
    noUnwind_cast_itree' _ (eraseReturn_noRegions (E := SpecE) rfl).symm
      (LLBCSharp.noUnwindWith_bind (noUnwind_specE_call _ _ _ _ _)
        (fun z _ => by cases z <;> exact LLBCSharp.noUnwindWith_ret trivial))
  have hf :
      (arcTryUnwrapExternOf τ name).fSem [.adt "Arc" (.prod (.nat p.1) (.nat p.2))] =
        ITree.bind (arcTryUnwrapCore τ p) fun r =>
          .ret (.inl (LLBCSharp.wrapReturnData (arcTryUnwrapSigOf τ name).toSymbolicStub
            (cast (eraseReturn_noRegions (E := SpecE) rfl).symm r))) := by
    dsimp only [arcTryUnwrapExternOf, ExternFun.ofFnLean]
    erw [LLBCSharp.wrapFnToSem_toDataTuple_tier1_noUnwind (arcTryUnwrapSigOf τ name).toSymbolicStub
      (arcTryUnwrapFnOf τ name) hno_ns_mut p hno_uw]
    dsimp only [arcTryUnwrapFnOf]
    erw [bind_cast_itree' _ (eraseReturn_noRegions (E := SpecE) rfl).symm]
    rfl
  rw [hf]
  iapply wpWith_bind
  iapply (wpWith_arc_try_unwrap (GF := GF) (arcMagicSpecsIn_arcDemo fnEnv γt) (M := ⊤) (Φ_panic := iprop(False)) τ p hv hval
    (fun r => iprop(wpWith (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤ iprop(False)
      (.ret (.inl (LLBCSharp.wrapReturnData (arcTryUnwrapSigOf τ name).toSymbolicStub
        (cast (eraseReturn_noRegions (E := SpecE) rfl).symm r))))
      (fun res : LLBCSharp.FnOutcome SpecE => iprop(⌜res = .inl (.inl hv, [])⌝ ∨
        ∃ p' : Nat × Nat, ⌜res = .inl (.inr (.adt "Arc" (.prod (.nat p'.1) (.nat p'.2))), []) ∧ p'.1 = p.1⌝ ∗
          ArcCtx τ p'.1 hv)))))
    $$ Hctx
  · iintro %x %hx
    imodintro
    rw [wpWith_ret]
    imodintro
    ileft; ipureintro
    dsimp only [LLBCSharp.wrapReturnData]
    rw [dite_eq_right (fun hbad => by simp [hno_ns_mut] at hbad)]
    erw [cast_cast_eq']
    apply congrArg Sum.inl
    change (LLBCSharp.toDataVal (.sum (LLBCSharp.toSymbolicTy τ) (.adt (arcSpec τ))) (.inl x), []) =
      (.inl hv, [])
    dsimp only [LLBCSharp.toDataVal]
    rw [toDataValD_eraseTyToData] at hx
    rw [hx]
  · iintro %p' %hp' #Hctx'
    imodintro
    rw [wpWith_ret]
    imodintro
    iright; iexists p'
    isplitl []
    · ipureintro
      refine ⟨?_, hp'⟩
      dsimp only [LLBCSharp.wrapReturnData]
      rw [dite_eq_right (fun hbad => by simp [hno_ns_mut] at hbad)]
      erw [cast_cast_eq']
      rfl
    · rw [hp']; iexact Hctx'

end Domains

end ContSpecsAndComposedMSpecs

local macro "llbc_conv_simp" : conv =>
  `(conv|
    simp [LeanDev.ITree.bind_ret, LeanDev.ITree.bind_later, LeanDev.ITree.bind_vis,
      LeanDev.ITree.bind_ret_right, LeanDev.ITree.bind_assoc,
      LLBCSharp.applyAssignITree, LLBCSharp.applyCallSymbolicITree, LLBCSharp.runCallOkBranch,
      LLBCSharp.finalContITree, LLBCSharp.translateRvalITree, LLBCSharp.translateOperandITree,
      LLBCSharp.translatePlaceITree, LLBCSharp.translatePlaceUpdateITree,
      LLBCSharp.readPlace?, LLBCSharp.resolvePlace?, LLBCSharp.stripSharedLoans,
      LLBCSharp.State.lookup, LLBCSharp.Val.stripLoans, LLBCSharp.State.substSymFast_eq_substSym,
      LLBCSharp.projInputs?, LLBCSharp.projInput?, LLBCSharp.Val.activeBorrowsMutData,
      LLBCSharp.defaultValOfDataTy, List.flatten, Function.comp,
      LLBC.Ty.isSend, LLBC.Ty.isSync,
      LLBCSharp.Val.sizeof, LLBCSharp.Ty.sizeof, LLBCSharp.Ty.projTy,
      LLBCSharp.Ty.containsRegion, LLBCSharp.Ty.hasBorrows, LLBCSharp.Val.ty,
      LLBCSharp.Ty.canUnfoldShared, LLBCSharp.Ty.hasTopRef, LLBCSharp.Ty.flatMut,
      LLBCSharp.Ty.noRefInRef, LLBCSharp.State.findSharedLoanVal?, LLBCSharp.Val.hasNoBorrows,
      LLBC.Ty.hasBorrows, LLBC.Ty.hasMutBorrowsIn, LLBC.Ty.allRegions, LLBC.Ty.flatMut,
      LLBC.AdtSpec.sizeof, LLBC.AdtSpec.flags, LLBC.AdtFlags.isSend, LLBC.AdtFlags.isSync,
      LLBC.AdtSpec.hasMutBorrowsIn, LLBC.AdtSpec.allRegions, LLBC.AdtSpec.regionArgs,
      LLBC.AdtSpec.typeArgs, LLBC.AdtSpec.regionBackModels, LLBC.AdtSpec.hasBorrows,
      LLBC.AdtSpec.flatMut,
      LLBC.TyList.allRegions, LLBC.TyList.hasMutBorrowsIn, LLBC.TyList.hasBorrows,
      LLBC.TyList.flatMut,
      arcSpec, mutexSpec, atomicI32Spec, joinHandleSpec, cellSpec,
      Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false,
      Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true, Nat.reduceBEq,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false,
      _root_.and_self, decide_eq_true_eq,
      LLBCSharp.bindValSymsValITree, LLBCSharp.EvalArgsListITree, LLBCSharp.runCallOkBranch,
      LLBCSharp.bindCallBacksFor, LLBCSharp.bindStaticCallBacks, LLBCSharp.bindCallBacksNestedAux,
      LLBCSharp.initSymWrapITree, LLBCSharp.RegionAbs.isStatic, LLBCSharp.staticRegion,
      LLBCSharp.FunDecl.nestedInnerRegions,
      LLBCSharp.isNestedInnerRegion, LLBCSharp.outerRegionsOfInner,
      LLBCSharp.Ty.collectNestedOuterRegions,
      LLBCSharp.bindCallBacks, LLBCSharp.bindDefaultCallBacks, LLBCSharp.lookupBacksITree,
      LLBCSharp.normalizeFinalBacks, LLBCSharp.normalizeBackIn,
      LLBCSharp.evalLitData, LLBCSharp.evalUnOpData, LLBCSharp.evalBinOpData,
      LLBCSharp.translateUnOpI, LLBCSharp.translateBinOpI,
      LLBCSharp.toSymbolicRval, LLBCSharp.toSymbolicOperand, LLBCSharp.toSymbolicPlace,
      LLBCSharp.toSymbolicField, LLBCSharp.toSymbolicLit,
      LLBCSharp.toSymbolicUnOp, LLBCSharp.toSymbolicBinOp,
      LLBCSharp.toSymbolicTy, LLBCSharp.toSymbolicFunDecl, LLBCSharp.toSymbolicVarTy,
      LLBCSharp.identKey,
      LLBCSharp.FunDecl.initSymState_abs, LLBCSharp.FunDecl.initAbs, LLBCSharp.FunDecl.extLoanCount,
      LLBCSharp.mkStaticOutAbs, LLBCSharp.projOutputListAbs,
      LLBCSharp.FunDecl.extSymCount, LLBCSharp.initExternSymCountList, LLBCSharp.Ty.initExternSymCount,
      LLBCSharp.FunDecl.paramTys, LLBCSharp.Ty.isSymProjHead,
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
      LLBCSharp.Val.substSym, LLBCSharp.RegionAbs.substSym, LLBCSharp.Val.true,
      LLBCSharp.SemEnv.getVar_setVar, LLBCSharp.SemEnv.getVar_setBack,
      LLBCSharp.SemEnv.getBack_setBack, LLBCSharp.SemEnv.getBack_setVar,
      LLBCSharp.FunDecl.hasNonStaticMutSignature, LLBCSharp.Ty.hasNonStaticMutBorrows,
      LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.FunDecl.hasProjSig,
      LLBCSharp.Ty.hasMutBorrows, LLBCSharp.Ty.hasProjTy, LLBCSharp.Place.rootVar,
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
      LLBCSharp.FunDecl.outParamAbs, LLBCSharp.FunDecl.extAbs,
      LLBCSharp.Ty.mutBorrowDataTysAt,
      LLBCSharp.projOutputAbs, LLBCSharp.projLoanCountList, LLBCSharp.Val.flattenProjInput,
      LLBCSharp.projInputsMap,
      LLBCSharp.VarKey.prog.injEq, LLBCSharp.VarKey.sym.injEq, LLBCSharp.VarKey.anon.injEq,
      LLBC.FunSig.toSymbolicStub,
      TypedVar.field, TypedVar.moved, TypedVar.copied, TypedVar.deref, TypedVar.borrowed,
      TypedVar.toPlace, TypedVar.name, TypedVar.ty, TypedVar.decl,
      Place.field, Place.moved, Place.copied, Place.deref, Place.borrowed,
      Var.of, List.beq, List.filter, List.flatMap, List.eraseDups, List.append, List.find?, List.findSome?, Option.any,
      List.isEmpty, List.foldl, List.foldr, List.map, List.zip, List.zipWith, List.any, bne, BEq.beq, ↓reduceIte])

/-! ## Section 5: Demo 1 — `Arc<Mutex<Int>>` + Joinable `thread::spawn` (`arc_mutex_joinable_adequate`) -/

section Demo1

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

def bumpSymProg : LLBCSharp.Prog := LLBCSharp.toSymbolicProg [bumpLockedDecl]

#compile_llbc (eff := SpecE)
  (fnEnv := fun _ => none)
  bumpSymProg
  (LLBCSharp.toSymbolicFunDecl bumpLockedDecl)

private theorem ghost_var_split_half {GF : BundledGFunctors} {A : Type} [GhostVarG GF A]
    (γ : GName) (a : A) :
    (γ ↪VAR{.own (1 : Qp)} a : IProp GF) ⊣⊢
      (γ ↪VAR{.own (1 : Qp).half} a) ∗ (γ ↪VAR{.own (1 : Qp).half} a) :=
  fractional_half_split (fun q : Qp => (γ ↪VAR{.own q} a : IProp GF)) (1 : Qp)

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

abbrev arcMutexIntTy : LLBC.Ty := .adt (arcSpec (.adt (mutexSpec .int)))

def AMJ_ENV : TypedVar := Var.of "env" arcMutexIntTy
def AMJ_R : TypedVar := Var.of "r_arc" (.ref 0 arcMutexIntTy)
def AMJ_RM : TypedVar := Var.of "r_mut" (.ref 0 (.adt (mutexSpec .int)))
def AMJ_BUMP : TypedVar := Var.of "bump_res" .int
def AMJ_DU : TypedVar := Var.of "drop_u" .unit
def AMJ_RET_W : TypedVar := Var.of "ret" .unit

/-- Worker for Demo 1: borrows `Arc<Mutex<Int>>`, bumps mutex `+7`, drops its `Arc` handle. -/
def amjWorkerDecl : LLBC.FunDecl :=
  { name := "amj_worker"
    regions := []
    params := [AMJ_ENV.decl]
    locals := [AMJ_R.decl, AMJ_RM.decl, AMJ_BUMP.decl, AMJ_DU.decl]
    retVar := AMJ_RET_W
    retTy := .unit
    body := seq [
      AMJ_R.assign_to (AMJ_ENV.borrowed Shr),
      call AMJ_RM "arc_deref_am" [AMJ_R.moved],
      call AMJ_BUMP "mutex_with_lock_bump" [AMJ_RM.moved, i 7],
      call AMJ_DU "arc_drop_am" [AMJ_ENV.moved],
      AMJ_RET_W.assign_to u,
      ret
    ] }

abbrev arcNewAmExtern : ExternFun SpecE := arcNewExternOf (.adt (mutexSpec .int)) "arc_new_am"
abbrev arcCloneAmExtern : ExternFun SpecE := arcCloneExternOf (.adt (mutexSpec .int)) "arc_clone_am"
abbrev arcDerefAmExtern : ExternFun SpecE := arcDerefExternOf (.adt (mutexSpec .int)) rfl "arc_deref_am"
abbrev arcDropAmExtern : ExternFun SpecE := arcDropExternOf (.adt (mutexSpec .int)) "arc_drop_am"
abbrev arcTryUnwrapAmExtern : ExternFun SpecE := arcTryUnwrapExternOf (.adt (mutexSpec .int)) "arc_try_unwrap_am"

abbrev mutexNewIntExtern : ExternFun SpecE := mutexNewExtern .int "mutex_new"
abbrev mutexIntoInnerIntExtern : ExternFun SpecE := mutexIntoInnerExtern .int "mutex_into_inner"
def mutexWithLockBumpAmExtern : ExternFun SpecE :=
  mutexWithLockExtern .int [] .int .int "bump_locked" "mutex_with_lock_bump"
    (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bumpLockedDecl) bump_locked)

abbrev spawnAmjWorkerExtern : ExternFun SpecE :=
  spawnJoinableExtern "amj_worker" arcMutexIntTy .unit "spawn_joinable_amj_worker"
abbrev joinUnitExtern : ExternFun SpecE := joinExtern .unit "join_unit"

def amjM0 : TypedVar := Var.of "m0" (.adt (mutexSpec .int))
def amjA : TypedVar := Var.of "a" arcMutexIntTy
def amjR0 : TypedVar := Var.of "r0" (.ref 0 arcMutexIntTy)
def amjAcl : TypedVar := Var.of "a_clone" arcMutexIntTy
def amjJh : TypedVar := Var.of "jh" (.adt (joinHandleSpec .unit))
def amjR1 : TypedVar := Var.of "r1" (.ref 0 arcMutexIntTy)
def amjRm1 : TypedVar := Var.of "rm1" (.ref 0 (.adt (mutexSpec .int)))
def amjB1 : TypedVar := Var.of "b1" .int
def amjJu : TypedVar := Var.of "ju" .unit
def amjUnwrapArg : TypedVar := Var.of "a" arcMutexIntTy
def amjUnw : TypedVar := Var.of "unw" (.sum (.adt (mutexSpec .int)) arcMutexIntTy)
def amjMin : TypedVar := Var.of "m_in" (.adt (mutexSpec .int))
def amjArem : TypedVar := Var.of "a_rem" arcMutexIntTy
def amjR2 : TypedVar := Var.of "r2" (.ref 0 arcMutexIntTy)
def amjRm2 : TypedVar := Var.of "rm2" (.ref 0 (.adt (mutexSpec .int)))
def amjDu2 : TypedVar := Var.of "du2" .unit
def amjRet : TypedVar := Var.of "ret" .int

/-- `.inr` fallback helper for `amjUnwrapReadDecl` (when another clone is still alive). -/
def amjUnwrapReadInrDecl : LLBC.FunDecl :=
  { name := "amj_unwrap_read_inr"
    regions := []
    params := [amjArem.decl]
    locals := [amjR2.decl, amjRm2.decl, amjDu2.decl]
    retVar := amjRet
    retTy := .int
    body := seq [
      amjR2.assign_to (amjArem.borrowed Shr),
      call amjRm2 "arc_deref_am" [amjR2.moved],
      call amjRet "mutex_with_lock_bump" [amjRm2.moved, i 0],
      call amjDu2 "arc_drop_am" [amjArem.moved],
      ret
    ] }

/-- Helper for Demo 1: consumes `Arc<Mutex<Int>>` via `arc_try_unwrap`, handling both `.inl`
    (`mutex_into_inner`) and `.inr` (`amj_unwrap_read_inr`). -/
def amjUnwrapReadDecl : LLBC.FunDecl :=
  { name := "amj_unwrap_read"
    regions := []
    params := [amjUnwrapArg.decl]
    locals := [amjUnw.decl, amjMin.decl, amjArem.decl]
    retVar := amjRet
    retTy := .int
    body := seq [
      call amjUnw "arc_try_unwrap_am" [amjUnwrapArg.moved],
      matchon amjUnw.toPlace
        (seq [
          amjMin.assign_to (amjUnw.field Left).moved,
          call amjRet "mutex_into_inner" [amjMin.moved],
          ret
        ])
        (seq [
          amjArem.assign_to (amjUnw.field Right).moved,
          call amjRet "amj_unwrap_read_inr" [amjArem.moved],
          ret
        ])
    ] }

def amjJhArg : TypedVar := Var.of "jh" (.adt (joinHandleSpec .unit))

/-- Helper for Demo 1: bumps main's `+23`, joins the worker `JoinHandle<()>`,
    and unwraps/reads the final `130` via `amj_unwrap_read`. -/
def amjBumpJoinUnwrapDecl : LLBC.FunDecl :=
  { name := "amj_bump_join_unwrap"
    regions := []
    params := [amjUnwrapArg.decl, amjJhArg.decl]
    locals := [amjR1.decl, amjRm1.decl, amjB1.decl, amjJu.decl]
    retVar := amjRet
    retTy := .int
    body := seq [
      amjR1.assign_to (amjUnwrapArg.borrowed Shr),
      call amjRm1 "arc_deref_am" [amjR1.moved],
      call amjB1 "mutex_with_lock_bump" [amjRm1.moved, i 23],
      call amjJu "join_unit" [amjJhArg.moved],
      call amjRet "amj_unwrap_read" [amjUnwrapArg.moved],
      ret
    ] }

/-- Main program for Demo 1 (`arc_mutex_joinable_main() -> 130`):
    creates `Arc::new(Mutex::new(100))`, spawns worker (`+7`), and delegates
    bump/join/unwrap to `amj_bump_join_unwrap`. -/
def amjMainDecl : LLBC.FunDecl :=
  { name := "arc_mutex_joinable_main"
    regions := []
    params := []
    locals := [amjM0.decl, amjA.decl, amjR0.decl, amjAcl.decl, amjJh.decl]
    retVar := amjRet
    retTy := .int
    body := seq [
      call amjM0 "mutex_new" [i 100],
      call amjA "arc_new_am" [amjM0.moved],
      amjR0.assign_to (amjA.borrowed Shr),
      call amjAcl "arc_clone_am" [amjR0.moved],
      call amjJh "spawn_joinable_amj_worker" [amjAcl.moved],
      call amjRet "amj_bump_join_unwrap" [amjA.moved, amjJh.moved],
      ret
    ] }

def amjExternFuns : List (ExternFun SpecE) :=
  [ mutexNewIntExtern, mutexIntoInnerIntExtern, mutexWithLockBumpAmExtern,
    arcNewAmExtern, arcCloneAmExtern, arcDerefAmExtern, arcDropAmExtern, arcTryUnwrapAmExtern,
    spawnAmjWorkerExtern, joinUnitExtern ]

def amjSymProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg
    [bumpLockedDecl, amjWorkerDecl, amjUnwrapReadInrDecl, amjUnwrapReadDecl,
      amjBumpJoinUnwrapDecl, amjMainDecl] ++
    amjExternFuns.map (fun ef => ef.sig.toSymbolicStub)

noncomputable def amjExternFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [ ("mutex_new", mutexNewIntExtern.fSem),
      ("mutex_into_inner", mutexIntoInnerIntExtern.fSem),
      ("mutex_with_lock_bump", mutexWithLockBumpAmExtern.fSem),
      ("arc_new_am", arcNewAmExtern.fSem),
      ("arc_clone_am", arcCloneAmExtern.fSem),
      ("arc_deref_am", arcDerefAmExtern.fSem),
      ("arc_drop_am", arcDropAmExtern.fSem),
      ("arc_try_unwrap_am", arcTryUnwrapAmExtern.fSem),
      ("spawn_joinable_amj_worker", spawnAmjWorkerExtern.fSem),
      ("join_unit", joinUnitExtern.fSem) ]
    fun _ => none

theorem amjWorkerSem_isSome :
    (LLBCSharp.synthesizeFunSemWithCertITree? [] [] (fun _ _ => none) amjSymProg
      amjExternFnEnv (LLBCSharp.toSymbolicFunDecl amjWorkerDecl) 200).isSome = Bool.true := by
  rfl

noncomputable def amjWorkerSem : LLBCSharp.FnSem SpecE :=
  (LLBCSharp.synthesizeFunSemWithCertITree? [] [] (fun _ _ => none) amjSymProg
    amjExternFnEnv (LLBCSharp.toSymbolicFunDecl amjWorkerDecl) 200).get
    amjWorkerSem_isSome

theorem amjUnwrapReadInrSem_isSome :
    (LLBCSharp.synthesizeFunSemWithCertITree? [] [] (fun _ _ => none) amjSymProg
      amjExternFnEnv (LLBCSharp.toSymbolicFunDecl amjUnwrapReadInrDecl) 200).isSome = Bool.true := by
  rfl

noncomputable def amjUnwrapReadInrSem : LLBCSharp.FnSem SpecE :=
  (LLBCSharp.synthesizeFunSemWithCertITree? [] [] (fun _ _ => none) amjSymProg
    amjExternFnEnv (LLBCSharp.toSymbolicFunDecl amjUnwrapReadInrDecl) 200).get
    amjUnwrapReadInrSem_isSome

theorem amjUnwrapReadSem_isSome :
    (LLBCSharp.synthesizeFunSemWithCertITree? [] [] (fun _ _ => none) amjSymProg
      (LLBCSharp.buildFnEnv [("amj_unwrap_read_inr", amjUnwrapReadInrSem)] amjExternFnEnv)
      (LLBCSharp.toSymbolicFunDecl amjUnwrapReadDecl) 200).isSome = Bool.true := by
  rfl

noncomputable def amjUnwrapReadSem : LLBCSharp.FnSem SpecE :=
  (LLBCSharp.synthesizeFunSemWithCertITree? [] [] (fun _ _ => none) amjSymProg
    (LLBCSharp.buildFnEnv [("amj_unwrap_read_inr", amjUnwrapReadInrSem)] amjExternFnEnv)
    (LLBCSharp.toSymbolicFunDecl amjUnwrapReadDecl) 200).get
    amjUnwrapReadSem_isSome

theorem amjBumpJoinUnwrapSem_isSome :
    (LLBCSharp.synthesizeFunSemWithCertITree? [] [] (fun _ _ => none) amjSymProg
      (LLBCSharp.buildFnEnv [("amj_unwrap_read", amjUnwrapReadSem)] amjExternFnEnv)
      (LLBCSharp.toSymbolicFunDecl amjBumpJoinUnwrapDecl) 200).isSome = Bool.true := by
  rfl

noncomputable def amjBumpJoinUnwrapSem : LLBCSharp.FnSem SpecE :=
  (LLBCSharp.synthesizeFunSemWithCertITree? [] [] (fun _ _ => none) amjSymProg
    (LLBCSharp.buildFnEnv [("amj_unwrap_read", amjUnwrapReadSem)] amjExternFnEnv)
    (LLBCSharp.toSymbolicFunDecl amjBumpJoinUnwrapDecl) 200).get
    amjBumpJoinUnwrapSem_isSome

theorem amjMainSem_isSome :
    (LLBCSharp.synthesizeFunSemWithCertITree? [] [] (fun _ _ => none) amjSymProg
      (LLBCSharp.buildFnEnv [("amj_bump_join_unwrap", amjBumpJoinUnwrapSem)] amjExternFnEnv)
      (LLBCSharp.toSymbolicFunDecl amjMainDecl) 200).isSome = Bool.true := by
  rfl

noncomputable def amjMainSem : LLBCSharp.FnSem SpecE :=
  (LLBCSharp.synthesizeFunSemWithCertITree? [] [] (fun _ _ => none) amjSymProg
    (LLBCSharp.buildFnEnv [("amj_bump_join_unwrap", amjBumpJoinUnwrapSem)] amjExternFnEnv)
    (LLBCSharp.toSymbolicFunDecl amjMainDecl) 200).get
    amjMainSem_isSome

noncomputable def amjLinkedProg : LinkedProg SpecE :=
  { externFuns := amjExternFuns
    safeFuns := [bumpLockedDecl, amjWorkerDecl, amjUnwrapReadInrDecl, amjUnwrapReadDecl,
      amjBumpJoinUnwrapDecl, amjMainDecl]
    safeFnEnv := LLBCSharp.buildFnEnv
      [ ("bump_locked", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bumpLockedDecl) bump_locked),
        ("amj_worker", amjWorkerSem),
        ("amj_unwrap_read_inr", amjUnwrapReadInrSem),
        ("amj_unwrap_read", amjUnwrapReadSem),
        ("amj_bump_join_unwrap", amjBumpJoinUnwrapSem),
        ("arc_mutex_joinable_main", amjMainSem) ]
      fun _ => none
    adtEnv := fun {_ _ _} => dynArcDemoAdtEnv
    adtEnv_wf := fun {_ _ _} => dynArcDemoAdtEnv_wf }

private theorem amj_bump_locked_borrowChecksSem :
    LLBCSharp.BorrowChecksSem amjLinkedProg.toSymbolicProg amjLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl bumpLockedDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bumpLockedDecl) bump_locked) :=
  borrowChecksSem_congr_prog_noCalls (by decide) (by decide) bump_locked_borrow_checks.to_borrowChecksSem

private theorem amj_worker_borrowChecksSem :
    LLBCSharp.BorrowChecksSem amjLinkedProg.toSymbolicProg amjLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl amjWorkerDecl) amjWorkerSem := by
  refine LLBCSharp.BorrowChecksSem.congr_fnEnv (fun fn hc => ?_)
    (LLBCSharp.borrowChecksSem_of_synthesizeFunSemWithCertITree?
      (Option.some_get amjWorkerSem_isSome).symm)
  have hfn := LLBCSharp.Stmt.callsFun?_mem_calledFuns _ fn hc
  have hall : ∀ x ∈ (LLBCSharp.toSymbolicFunDecl amjWorkerDecl).body.calledFuns,
      x = "arc_deref_am" ∨ x = "mutex_with_lock_bump" ∨ x = "arc_drop_am" := by decide
  rcases hall fn hfn with rfl | rfl | rfl <;> rfl

private theorem amj_unwrap_read_inr_borrowChecksSem :
    LLBCSharp.BorrowChecksSem amjLinkedProg.toSymbolicProg amjLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl amjUnwrapReadInrDecl) amjUnwrapReadInrSem := by
  refine LLBCSharp.BorrowChecksSem.congr_fnEnv (fun fn hc => ?_)
    (LLBCSharp.borrowChecksSem_of_synthesizeFunSemWithCertITree?
      (Option.some_get amjUnwrapReadInrSem_isSome).symm)
  have hfn := LLBCSharp.Stmt.callsFun?_mem_calledFuns _ fn hc
  have hall : ∀ x ∈ (LLBCSharp.toSymbolicFunDecl amjUnwrapReadInrDecl).body.calledFuns,
      x = "arc_deref_am" ∨ x = "mutex_with_lock_bump" ∨ x = "arc_drop_am" := by decide
  rcases hall fn hfn with rfl | rfl | rfl <;> rfl

private theorem amj_unwrap_read_borrowChecksSem :
    LLBCSharp.BorrowChecksSem amjLinkedProg.toSymbolicProg amjLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl amjUnwrapReadDecl) amjUnwrapReadSem := by
  refine LLBCSharp.BorrowChecksSem.congr_fnEnv (fun fn hc => ?_)
    (LLBCSharp.borrowChecksSem_of_synthesizeFunSemWithCertITree?
      (Option.some_get amjUnwrapReadSem_isSome).symm)
  have hfn := LLBCSharp.Stmt.callsFun?_mem_calledFuns _ fn hc
  have hall : ∀ x ∈ (LLBCSharp.toSymbolicFunDecl amjUnwrapReadDecl).body.calledFuns,
      x = "arc_try_unwrap_am" ∨ x = "mutex_into_inner" ∨ x = "amj_unwrap_read_inr" := by decide
  rcases hall fn hfn with rfl | rfl | rfl <;> rfl

private theorem amj_bump_join_unwrap_borrowChecksSem :
    LLBCSharp.BorrowChecksSem amjLinkedProg.toSymbolicProg amjLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl amjBumpJoinUnwrapDecl) amjBumpJoinUnwrapSem := by
  refine LLBCSharp.BorrowChecksSem.congr_fnEnv (fun fn hc => ?_)
    (LLBCSharp.borrowChecksSem_of_synthesizeFunSemWithCertITree?
      (Option.some_get amjBumpJoinUnwrapSem_isSome).symm)
  have hfn := LLBCSharp.Stmt.callsFun?_mem_calledFuns _ fn hc
  have hall : ∀ x ∈ (LLBCSharp.toSymbolicFunDecl amjBumpJoinUnwrapDecl).body.calledFuns,
      x = "arc_deref_am" ∨ x = "mutex_with_lock_bump" ∨ x = "join_unit" ∨
      x = "amj_unwrap_read" := by decide
  rcases hall fn hfn with rfl | rfl | rfl | rfl <;> rfl

private theorem amj_main_borrowChecksSem :
    LLBCSharp.BorrowChecksSem amjLinkedProg.toSymbolicProg amjLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl amjMainDecl) amjMainSem := by
  refine LLBCSharp.BorrowChecksSem.congr_fnEnv (fun fn hc => ?_)
    (LLBCSharp.borrowChecksSem_of_synthesizeFunSemWithCertITree?
      (Option.some_get amjMainSem_isSome).symm)
  have hfn := LLBCSharp.Stmt.callsFun?_mem_calledFuns _ fn hc
  have hall : ∀ x ∈ (LLBCSharp.toSymbolicFunDecl amjMainDecl).body.calledFuns,
      x = "mutex_new" ∨ x = "arc_new_am" ∨ x = "arc_clone_am" ∨
      x = "spawn_joinable_amj_worker" ∨ x = "amj_bump_join_unwrap" := by
    decide
  rcases hall fn hfn with rfl | rfl | rfl | rfl | rfl <;> rfl

private def amjMutexPred {GF : BundledGFunctors} [ArcDemoGpreS GF]
    (γ_c1 γ_c2 γ_sum : GName) : LLBC.DataVal → IProp GF :=
  fun hv => iprop(∃ c1 c2 sum : Int,
    ⌜hv = .lit (.int sum) ∧ sum = 100 + c1 + c2⌝ ∗
    (γ_c1 ↪VAR{.own (1 : Qp).half} c1) ∗
    (γ_c2 ↪VAR{.own (1 : Qp).half} c2) ∗
    (γ_sum ↪VAR sum))

private def amjMutexLockInv {GF : BundledGFunctors} [ArcDemoGpreS GF]
    (γ_c1 γ_c2 γ_sum : GName) : IProp GF :=
  iprop(∃ c1 c2 sum : Int,
    ⌜sum = 100 + c1 + c2⌝ ∗
    (γ_c1 ↪VAR{.own (1 : Qp).half} c1) ∗
    (γ_c2 ↪VAR{.own (1 : Qp).half} c2) ∗
    (γ_sum ↪VAR{.own (1 : Qp).half} sum))

private theorem amjMutexPred_timeless {GF : BundledGFunctors} [ArcDemoGpreS GF]
    (γ_c1 γ_c2 γ_sum : GName) :
    ∀ hv, BI.Timeless (amjMutexPred (GF := GF) γ_c1 γ_c2 γ_sum hv) := by
  intro hv; unfold amjMutexPred; infer_instance

private theorem amjMutexLockInv_timeless {GF : BundledGFunctors} [ArcDemoGpreS GF]
    (γ_c1 γ_c2 γ_sum : GName) :
    BI.Timeless (amjMutexLockInv (GF := GF) γ_c1 γ_c2 γ_sum) := by
  unfold amjMutexLockInv; infer_instance

private theorem wp_amj_bump {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (mid : Nat) (γ_u γ_c1 γ_c2 γ_sum : GName) (q_u : Qp) (isW : Bool) (delta : Int) :
    let γ_mine := if isW then γ_c1 else γ_c2
    □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u
        (scopeMutexBody mid (amjMutexPred γ_c1 γ_c2 γ_sum) (amjMutexLockInv γ_c1 γ_c2 γ_sum)) -∗
      CancelableInvariant.own γ_u q_u -∗
      (γ_mine ↪VAR{.own (1 : Qp).half} (0 : Int)) -∗
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (mutexWithLockBumpAmExtern.fSem [.adt "Mutex" (.nat mid), .lit (.int delta)])
        (fun res => iprop(
          ⌜∃ n : Int, res = .inl (.lit (.int n), [])⌝ ∗
          CancelableInvariant.own γ_u q_u ∗
          (γ_mine ↪VAR{.own (1 : Qp).half} delta))) := by
  intro γ_mine
  iintro #Hcinv Ho_u Hmine
  dsimp only [mutexWithLockBumpAmExtern, mutexWithLockExtern, mutexWithLockSem, LLBC.eraseTyDataLLBC]
  let R : LLBC.DataVal → IProp GF := fun hv =>
    iprop(∃ sum : Int, ⌜hv = .lit (.int sum)⌝ ∗ (γ_sum ↪VAR{.own (1 : Qp).half} sum))
  wp_apply (wp_arc_mutex_acquire_scope fnEnv γt mid γ_u q_u
      (amjMutexPred γ_c1 γ_c2 γ_sum) (amjMutexLockInv γ_c1 γ_c2 γ_sum) R
      (amjMutexPred_timeless γ_c1 γ_c2 γ_sum) (amjMutexLockInv_timeless γ_c1 γ_c2 γ_sum) .int)
    $$ Hcinv Ho_u []
  · iintro %hv HP
    iunfold amjMutexPred at HP
    icases HP with ⟨%c1, %c2, %sum, ⟨%hv_eq, %hsum_eq⟩, Hc1, Hc2, Hsum⟩
    icases (ghost_var_split_half γ_sum sum).mp $$ Hsum with ⟨Hsum_l, Hsum_r⟩
    imodintro
    isplitl [Hc1 Hc2 Hsum_l]
    · iunfold amjMutexLockInv; iexists c1, c2, sum
      isplit; · ipureintro; exact hsum_eq
      iframe Hc1 Hc2 Hsum_l
    · iexists sum; isplit; · ipureintro; exact hv_eq
      iexact Hsum_r
  iintro %r_old ⟨Ho_u, %hv_acq, %hr_eq, %sum, %hhv_sum, Hsum_r⟩
  rw [← hr_eq] at hhv_sum
  injection hhv_sum with hlit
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
  wp_apply Hk_cb
  iintro %v' %hv'
  subst hv'
  wp_apply (wp_arc_mutex_release_scope fnEnv γt mid γ_u q_u
      (amjMutexPred γ_c1 γ_c2 γ_sum) (amjMutexLockInv γ_c1 γ_c2 γ_sum)
      iprop((γ_mine ↪VAR{.own (1 : Qp).half} (0 : Int)) ∗ (γ_sum ↪VAR{.own (1 : Qp).half} r_old))
      iprop(γ_mine ↪VAR{.own (1 : Qp).half} delta)
      (amjMutexPred_timeless γ_c1 γ_c2 γ_sum) (amjMutexLockInv_timeless γ_c1 γ_c2 γ_sum)
      (.lit (.int (r_old + delta)))) $$ Hcinv Ho_u [Hmine Hsum_r] []
  · iframe Hmine Hsum_r
  · iintro ⟨Hmine_r, Hsum_r⟩ HL
    iunfold amjMutexLockInv at HL
    icases HL with ⟨%c1, %c2, %sum', %hsum_eq, Hc1_l, Hc2_l, Hsum_l⟩
    icases _root_.Iris.ghost_var_agree $$ Hsum_r Hsum_l with %heq_sum
    subst heq_sum
    imod (_root_.Iris.ghost_var_update_halves (r_old + delta)) $$ Hsum_r Hsum_l with ⟨Hsum_r', Hsum_l'⟩
    ihave Hsum_full : (γ_sum ↪VAR{.own (1 : Qp)} (r_old + delta)) $$ [Hsum_r' Hsum_l']
    · iapply (ghost_var_split_half γ_sum (r_old + delta)).mpr; iframe Hsum_r' Hsum_l'
    cases isW
    · irevert Hmine_r; dsimp only [γ_mine]
      simp only [Bool.false_eq_true, ↓reduceIte]; iintro Hmine_r
      icases _root_.Iris.ghost_var_agree $$ Hmine_r Hc2_l with %heq_c2
      subst heq_c2
      imod (_root_.Iris.ghost_var_update_halves delta) $$ Hmine_r Hc2_l with ⟨Hc2_r', Hc2_l'⟩
      imodintro
      isplitl [Hc1_l Hc2_l' Hsum_full]
      · iunfold amjMutexPred
        iexists c1, delta, (r_old + delta)
        isplit; · ipureintro; exact ⟨rfl, by omega⟩
        iframe Hc1_l Hc2_l' Hsum_full
      · iexact Hc2_r'
    · irevert Hmine_r; dsimp only [γ_mine]
      simp only [↓reduceIte]; iintro Hmine_r
      icases _root_.Iris.ghost_var_agree $$ Hmine_r Hc1_l with %heq_c1
      subst heq_c1
      imod (_root_.Iris.ghost_var_update_halves delta) $$ Hmine_r Hc1_l with ⟨Hc1_r', Hc1_l'⟩
      imodintro
      isplitl [Hc1_l' Hc2_l Hsum_full]
      · iunfold amjMutexPred
        iexists delta, c2, (r_old + delta)
        isplit; · ipureintro; exact ⟨rfl, by omega⟩
        iframe Hc1_l' Hc2_l Hsum_full
      · iexact Hc1_r'
  · iintro %_ ⟨Ho_u, Hmine'⟩
    itree_steps
    imodintro
    isplit; · ipureintro; exact ⟨r_old + delta, rfl⟩
    iframe Ho_u Hmine'

private theorem wp_amj_read_130 {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (mid : Nat) (γ_u γ_c1 γ_c2 γ_sum : GName) (q_u : Qp) :
    □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u
        (scopeMutexBody mid (amjMutexPred γ_c1 γ_c2 γ_sum) (amjMutexLockInv γ_c1 γ_c2 γ_sum)) -∗
      CancelableInvariant.own γ_u q_u -∗
      (γ_c1 ↪VAR{.own (1 : Qp).half} (7 : Int)) -∗
      (γ_c2 ↪VAR{.own (1 : Qp).half} (23 : Int)) -∗
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (mutexWithLockBumpAmExtern.fSem [.adt "Mutex" (.nat mid), .lit (.int 0)])
        (fun res => iprop(⌜res = .inl (.lit (.int 130), [])⌝)) := by
  iintro #Hcinv Ho_u Hc1_r Hc2_r
  dsimp only [mutexWithLockBumpAmExtern, mutexWithLockExtern, mutexWithLockSem, LLBC.eraseTyDataLLBC]
  let R : LLBC.DataVal → IProp GF := fun hv =>
    iprop(⌜hv = .lit (.int 130)⌝ ∗
      (γ_c1 ↪VAR{.own (1 : Qp).half} (7 : Int)) ∗
      (γ_c2 ↪VAR{.own (1 : Qp).half} (23 : Int)) ∗
      (γ_sum ↪VAR{.own (1 : Qp).half} (130 : Int)))
  wp_apply (wp_arc_mutex_acquire_scope fnEnv γt mid γ_u q_u
      (amjMutexPred γ_c1 γ_c2 γ_sum) (amjMutexLockInv γ_c1 γ_c2 γ_sum) R
      (amjMutexPred_timeless γ_c1 γ_c2 γ_sum) (amjMutexLockInv_timeless γ_c1 γ_c2 γ_sum) .int)
    $$ Hcinv Ho_u [Hc1_r Hc2_r]
  · iintro %hv HP
    iunfold amjMutexPred at HP
    icases HP with ⟨%c1, %c2, %sum, ⟨%hv_eq, %hsum_eq⟩, Hc1, Hc2, Hsum⟩
    icases _root_.Iris.ghost_var_agree $$ Hc1_r Hc1 with %heq_c1
    icases _root_.Iris.ghost_var_agree $$ Hc2_r Hc2 with %heq_c2
    subst heq_c1 heq_c2
    have hsum130 : sum = 130 := by omega
    subst hsum130
    icases (ghost_var_split_half γ_sum 130).mp $$ Hsum with ⟨Hsum_l, Hsum_r⟩
    imodintro
    isplitl [Hc1 Hc2 Hsum_l]
    · iunfold amjMutexLockInv; iexists 7, 23, 130
      isplit; · ipureintro; exact hsum_eq
      iframe Hc1 Hc2 Hsum_l
    · isplit; · ipureintro; exact hv_eq
      iframe Hc1_r Hc2_r Hsum_r
  iintro %r_old ⟨Ho_u, %hv_acq, %hr_eq, %hv_130, Hc1_r, Hc2_r, Hsum_r⟩
  rw [← hr_eq] at hv_130
  injection hv_130 with hlit
  injection hlit with heq_r
  subst heq_r
  dsimp only
  have hcb_eq :
      LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bumpLockedDecl)
        bump_locked [LLBC.toDataValD .int 130, .lit (.int 0)] =
      ITree.bind (bump_locked (130, 0)) fun r =>
        .ret (.inl (.lit (.int r.1), [fun _ => ITree.bind (r.2 ()) fun v => .ret [.lit (.int v)]])) := rfl
  erw [hcb_eq]
  wp_apply (wp_bump_locked _ 130 0)
  iintro %res ⟨%hres1, Hk_cb⟩
  rcases res with ⟨v_new, k_cb⟩
  dsimp only at hres1 ⊢
  subst hres1
  wp_apply Hk_cb
  iintro %v' %hv'
  subst hv'
  wp_apply (wp_arc_mutex_release_scope fnEnv γt mid γ_u q_u
      (amjMutexPred γ_c1 γ_c2 γ_sum) (amjMutexLockInv γ_c1 γ_c2 γ_sum)
      iprop((γ_c1 ↪VAR{.own (1 : Qp).half} (7 : Int)) ∗
            (γ_c2 ↪VAR{.own (1 : Qp).half} (23 : Int)) ∗
            (γ_sum ↪VAR{.own (1 : Qp).half} (130 : Int)))
      iprop(True)
      (amjMutexPred_timeless γ_c1 γ_c2 γ_sum) (amjMutexLockInv_timeless γ_c1 γ_c2 γ_sum)
      (.lit (.int (130 + 0)))) $$ Hcinv Ho_u [Hc1_r Hc2_r Hsum_r] []
  · iframe Hc1_r Hc2_r Hsum_r
  · iintro ⟨Hc1_r', Hc2_r', Hsum_r'⟩ HL
    iunfold amjMutexLockInv at HL
    icases HL with ⟨%c1', %c2', %sum', %hsum_eq', Hc1_l, Hc2_l, Hsum_l⟩
    icases _root_.Iris.ghost_var_agree $$ Hc1_r' Hc1_l with %hc1
    icases _root_.Iris.ghost_var_agree $$ Hc2_r' Hc2_l with %hc2
    icases _root_.Iris.ghost_var_agree $$ Hsum_r' Hsum_l with %hs
    subst hc1 hc2 hs
    ihave Hsum_f : (γ_sum ↪VAR{.own (1 : Qp)} (130 : Int)) $$ [Hsum_r' Hsum_l]
    · iapply (ghost_var_split_half γ_sum 130).mpr; iframe Hsum_r' Hsum_l
    imodintro
    isplitl [Hc1_l Hc2_l Hsum_f]
    · iunfold amjMutexPred
      iexists 7, 23, 130
      isplit; · ipureintro; exact ⟨rfl, by decide⟩
      iframe Hc1_l Hc2_l Hsum_f
    · ipureintro; trivial
  · iintro %_ _
    itree_steps

private theorem mutexNewIntExtern_sig :
    mutexNewIntExtern.sig = mutexNewSig .int "mutex_new" := rfl
private theorem mutexIntoInnerIntExtern_sig :
    mutexIntoInnerIntExtern.sig = mutexIntoInnerSig .int "mutex_into_inner" := rfl
private theorem mutexWithLockBumpAmExtern_sig :
    mutexWithLockBumpAmExtern.sig = mutexWithLockSig .int [] .int .int "mutex_with_lock_bump" := rfl
private theorem arcNewAmExtern_sig :
    arcNewAmExtern.sig = arcNewSigOf (.adt (mutexSpec .int)) "arc_new_am" := rfl
private theorem arcCloneAmExtern_sig :
    arcCloneAmExtern.sig = arcCloneSigOf (.adt (mutexSpec .int)) "arc_clone_am" := rfl
private theorem arcDerefAmExtern_sig :
    arcDerefAmExtern.sig = arcDerefSigOf (.adt (mutexSpec .int)) "arc_deref_am" := rfl
private theorem arcDropAmExtern_sig :
    arcDropAmExtern.sig = arcDropSigOf (.adt (mutexSpec .int)) "arc_drop_am" := rfl
private theorem arcTryUnwrapAmExtern_sig :
    arcTryUnwrapAmExtern.sig = arcTryUnwrapSigOf (.adt (mutexSpec .int)) "arc_try_unwrap_am" := rfl
private theorem spawnAmjWorkerExtern_sig :
    spawnAmjWorkerExtern.sig =
      spawnJoinableSig "amj_worker" arcMutexIntTy .unit "spawn_joinable_amj_worker" := rfl
private theorem joinUnitExtern_sig :
    joinUnitExtern.sig = joinSig .unit "join_unit" := rfl

private def holdITree {α : Type _} (x : α) : α := x

@[congr]
private theorem holdITree_congr {α : Type _} (x : α) : holdITree x = holdITree x := rfl

private theorem wpWith_if_pos {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {M : MagicSpecs GF SpecE} {Co : CoPset} {Φ : IProp GF} {R : Type _} {Ψ : R → IProp GF}
    {c : Prop} [Decidable c] {t e : ITree (BaseE ⊕ₑ SpecE) R} (hc : c) :
    wpWith M Co Φ t Ψ ⊢ wpWith M Co Φ (if c then t else e) Ψ := by
  simp [hc]

private theorem wpWith_if_neg {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {M : MagicSpecs GF SpecE} {Co : CoPset} {Φ : IProp GF} {R : Type _} {Ψ : R → IProp GF}
    {c : Prop} [Decidable c] {t e : ITree (BaseE ⊕ₑ SpecE) R} (hc : ¬ c) :
    wpWith M Co Φ e Ψ ⊢ wpWith M Co Φ (if c then t else e) Ψ := by
  simp [hc]

private theorem wpWith_if_cont_true' {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {M : MagicSpecs GF SpecE} {Co : CoPset} {Φ : IProp GF} {R : Type _} {Ψ : R → IProp GF}
    {b : Bool} {t e : LLBCSharp.ContITree SpecE R} {ρ : LLBCSharp.SemEnv SpecE} (hb : b = Bool.true) :
    wpWith M Co Φ (t ρ) Ψ ⊢ wpWith M Co Φ ((if b then t else e) ρ) Ψ := by
  rw [hb]; simp only [↓reduceIte]; iintro H; iexact H

private theorem wpWith_if_cont_false' {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {M : MagicSpecs GF SpecE} {Co : CoPset} {Φ : IProp GF} {R : Type _} {Ψ : R → IProp GF}
    {b : Bool} {t e : LLBCSharp.ContITree SpecE R} {ρ : LLBCSharp.SemEnv SpecE} (hb : b = Bool.false) :
    wpWith M Co Φ (e ρ) Ψ ⊢ wpWith M Co Φ ((if b then t else e) ρ) Ψ := by
  rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]; iintro H; iexact H

private theorem postReorgPanicBranchITree_ret_snd {E : LeanDev.ITree.Effect} {R : Type}
    (fixedAbs : List LLBCSharp.AbsId) (Ω : LLBCSharp.State) :
    (LLBCSharp.postReorgPanicBranchITree (E := E) (R := R) fixedAbs .ret Ω).2 = fun k => k :=
  rfl

private theorem wpWith_bind_abs {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {M : MagicSpecs GF SpecE} {Co : CoPset} {Φ : IProp GF}
    {A B : Type _} {Ψ : B → IProp GF}
    {lhs : ITree (BaseE ⊕ₑ SpecE) A} {cont : A → ITree (BaseE ⊕ₑ SpecE) B} :
    (∀ k : A → ITree (BaseE ⊕ₑ SpecE) B, ⌜k = cont⌝ -∗ wpWith M Co Φ (ITree.bind lhs k) Ψ) ⊢
      wpWith M Co Φ (ITree.bind lhs cont) Ψ := by
  iintro H; iapply H; ipureintro; rfl

private theorem wpWith_bindValSymsVal_abs {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {M : MagicSpecs GF SpecE} {Co : CoPset} {Φ : IProp GF}
    {R : Type _} {Ψ : R → IProp GF}
    {v : LLBCSharp.Val} {dv : LLBC.DataVal}
    {cont : LLBCSharp.SemEnv SpecE → ITree (BaseE ⊕ₑ SpecE) R}
    {ρ : LLBCSharp.SemEnv SpecE} :
    (∀ k : LLBCSharp.SemEnv SpecE → ITree (BaseE ⊕ₑ SpecE) R, ⌜k = cont⌝ -∗
      wpWith M Co Φ (LLBCSharp.bindValSymsValITree v dv k ρ) Ψ) ⊢
      wpWith M Co Φ (LLBCSharp.bindValSymsValITree v dv cont ρ) Ψ := by
  iintro H; iapply H; ipureintro; rfl

private theorem wpWith_applyAssign_abs {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {M : MagicSpecs GF SpecE} {Co : CoPset} {Φ : IProp GF}
    {R : Type _} {Ψ : R → IProp GF}
    {ρ lhs rv v bot n cont ρ_sym} :
    (∀ k : LLBCSharp.SemEnv SpecE → ITree (BaseE ⊕ₑ SpecE) R,
      ⌜k = cont⌝ -∗
      wpWith M Co Φ (LLBCSharp.applyAssignITree ρ lhs rv v bot n k ρ_sym) Ψ) ⊢
      wpWith M Co Φ (LLBCSharp.applyAssignITree ρ lhs rv v bot n cont ρ_sym) Ψ := by
  iintro H; iapply H; ipureintro; rfl

private theorem wpWith_applyCall_abs {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {M : MagicSpecs GF SpecE} {Co : CoPset} {Φ : IProp GF}
    {R : Type _} {Ψ : R → IProp GF}
    {fnEnv : LLBCSharp.FnEnv SpecE} {ρ lhs fn args sig abs sym bot n cont ρ_sym} :
    (∀ k : LLBCSharp.SemEnv SpecE → ITree (BaseE ⊕ₑ SpecE) R,
      ⌜k = cont⌝ -∗
      wpWith M Co Φ (LLBCSharp.applyCallSymbolicITree fnEnv ρ lhs fn args sig abs sym bot n k ρ_sym) Ψ) ⊢
      wpWith M Co Φ (LLBCSharp.applyCallSymbolicITree fnEnv ρ lhs fn args sig abs sym bot n cont ρ_sym) Ψ := by
  iintro H; iapply H; ipureintro; rfl

private theorem ITree_bind_pure {E : Effect} {A B : Type _} (a : A) (k : A → ITree E B) :
    ITree.bind (pure a) k = k a := LeanDev.ITree.bind_ret a k

private theorem ITree_pure_eq_ret {E : Effect} {A : Type _} (a : A) :
    (pure a : ITree E A) = ITree.ret a := rfl

local macro "amj_prep_conv" : conv =>
  `(conv|
    (dsimp only [amjWorkerDecl, amjUnwrapReadDecl, amjBumpJoinUnwrapDecl, amjMainDecl,
       AMJ_ENV, AMJ_R, AMJ_RM, AMJ_BUMP, AMJ_DU, AMJ_RET_W,
       amjUnwrapArg, amjJhArg, amjM0, amjA, amjR0, amjAcl, amjJh, amjR1, amjRm1, amjB1, amjJu,
       amjUnw, amjMin, amjArem, amjR2, amjRm2, amjDu2, amjRet, arcMutexIntTy,
       List.range', List.zip, List.map, List.flatMap, List.foldl, List.foldr];
     simp only [mutexNewIntExtern_sig, mutexIntoInnerIntExtern_sig, mutexWithLockBumpAmExtern_sig,
       arcNewAmExtern_sig, arcCloneAmExtern_sig, arcDerefAmExtern_sig, arcDropAmExtern_sig,
       arcTryUnwrapAmExtern_sig, spawnAmjWorkerExtern_sig, joinUnitExtern_sig,
       arcNewSigOf, arcCloneSigOf, arcDerefSigOf, arcDropSigOf, arcTryUnwrapSigOf,
       mutexNewSig, mutexIntoInnerSig, mutexWithLockSig, spawnJoinableSig, joinSig,
       LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasNonStaticMutSignature, LLBCSharp.Ty.hasNonStaticMutBorrows,
       LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows,
       LLBCSharp.toSymbolicTy, LLBCSharp.toSymbolicFunDecl, LLBCSharp.toSymbolicVarTy,
       LLBCSharp.identKey,
       LLBCSharp.FunDecl.initSymState_abs, LLBCSharp.FunDecl.initAbs, LLBCSharp.FunDecl.extLoanCount,
       LLBCSharp.mkStaticOutAbs, LLBCSharp.FunDecl.outParamAbs, LLBCSharp.FunDecl.extAbs, LLBCSharp.projOutputListAbs,
       LLBCSharp.FunDecl.extSymCount, LLBCSharp.initExternSymCountList, LLBCSharp.Ty.initExternSymCount,
       LLBCSharp.FunDecl.paramTys, LLBCSharp.Ty.isSymProjHead, LLBCSharp.Ty.projLoanCount, LLBCSharp.Ty.projSymCount,
       LLBCSharp.initSymWrapITree, LLBCSharp.runCallOkBranch, LLBCSharp.bindCallBacksFor, LLBCSharp.bindStaticCallBacks,
       LLBCSharp.bindCallBacksNestedAux, LLBCSharp.RegionAbs.isStatic, LLBCSharp.staticRegion,
       LLBCSharp.FunDecl.nestedInnerRegions, LLBCSharp.isNestedInnerRegion,
       LLBCSharp.outerRegionsOfInner, LLBCSharp.Ty.collectNestedOuterRegions,
       LLBCSharp.bindCallBacks, LLBCSharp.bindDefaultCallBacks, LLBCSharp.bindValSymsValITree,
       LLBCSharp.lookupBacksITree, LLBCSharp.normalizeFinalBacks, LLBCSharp.normalizeBackIn,
       LLBCSharp.applyReorgEndAbsITree, LLBCSharp.bindEndAbsPairs,
       LLBCSharp.applyReorgEndShrLoanITree, LLBCSharp.applyReorgEndMutITree,
       LLBCSharp.projOutputAbs, LLBCSharp.Val.flattenProjInput, LLBCSharp.projInputsMap,
       LLBCSharp.Val.true,
       LLBCSharp.Val.expandShrLoans_lit, LLBCSharp.Val.expandShrLoans_rawPtr,
       LLBCSharp.Val.expandShrLoans_left, LLBCSharp.Val.expandShrLoans_right,
       LLBCSharp.Val.expandShrLoans_pair, LLBCSharp.Val.expandShrLoans_bot,
       LLBCSharp.Val.expandShrLoans_loanMut, LLBCSharp.Val.expandShrLoans_borrowMut,
       LLBCSharp.Val.expandShrLoans_loanShr, LLBCSharp.Val.expandShrLoans_borrowRes,
       LLBCSharp.Val.expandShrLoans_sym, LLBCSharp.Val.expandShrLoans_symB,
       LLBCSharp.Val.expandShrLoans_ignored, LLBCSharp.Val.expandShrLoans_mkSym,
       LLBCSharp.Val.expandShrLoans_borrowShr,
       LLBCSharp.withStateIf, LLBCSharp.projStateIfNeeded, LLBCSharp.Ty.hasUnfoldableRef,
       LLBCSharp.Val.isBot,
       LLBCSharp.Val.substSym, LLBCSharp.RegionAbs.substSym,
       LLBCSharp.SemEnv.getVar_setVar, LLBCSharp.SemEnv.getVar_setBack,
       LLBCSharp.SemEnv.getBack_setBack, LLBCSharp.SemEnv.getBack_setVar,
       LLBCSharp.VarKey.prog.injEq, LLBCSharp.VarKey.sym.injEq, LLBCSharp.VarKey.anon.injEq,
       LeanDev.ITree.bind_ret, ITree_bind_pure, LeanDev.ITree.bind_later, LeanDev.ITree.bind_vis,
       LeanDev.ITree.bind_ret_right, LeanDev.ITree.bind_assoc,
       Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false,
       Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true,
       Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, Nat.reduceBEq,
       List.nil_append, List.cons_append, List.append_nil, List.beq, List.isEmpty,
       List.filter, List.flatMap, List.eraseDups, List.append, List.find?, Option.any, bne, BEq.beq,
       List.range', List.foldl, List.foldr, List.map, List.zip, List.zipWith, List.any, ↓reduceIte]))

private theorem amjMain_params : (LLBCSharp.toSymbolicFunDecl amjMainDecl).params = [] := rfl
private theorem amjMain_regions : (LLBCSharp.toSymbolicFunDecl amjMainDecl).regions = [] := rfl
private theorem amjMain_retVar : (LLBCSharp.toSymbolicFunDecl amjMainDecl).retVar = amjRet := rfl
private theorem amjMain_retTy : (LLBCSharp.toSymbolicFunDecl amjMainDecl).retTy = .int := rfl
private theorem amjMain_hasMut : (LLBCSharp.toSymbolicFunDecl amjMainDecl).hasNonStaticMutSignature = Bool.false := rfl
private theorem amjMain_d_params : amjMainDecl.params = [] := rfl
private theorem amjMain_d_regions : amjMainDecl.regions = [] := rfl
private theorem amjMain_d_retVar : amjMainDecl.retVar = amjRet := rfl
private theorem amjMain_d_retTy : amjMainDecl.retTy = .int := rfl
private theorem amjWorker_params :
    (LLBCSharp.toSymbolicFunDecl amjWorkerDecl).params =
      [("env", LLBCSharp.toSymbolicTy arcMutexIntTy)] := rfl
private theorem amjWorker_regions : (LLBCSharp.toSymbolicFunDecl amjWorkerDecl).regions = [] := rfl
private theorem amjWorker_retVar : (LLBCSharp.toSymbolicFunDecl amjWorkerDecl).retVar = AMJ_RET_W := rfl
private theorem amjWorker_retTy : (LLBCSharp.toSymbolicFunDecl amjWorkerDecl).retTy = .unit := rfl
private theorem amjWorker_hasMut : (LLBCSharp.toSymbolicFunDecl amjWorkerDecl).hasNonStaticMutSignature = Bool.false := rfl
private theorem amjWorker_d_params : amjWorkerDecl.params = [("env", arcMutexIntTy)] := rfl
private theorem amjWorker_d_regions : amjWorkerDecl.regions = [] := rfl
private theorem amjWorker_d_retVar : amjWorkerDecl.retVar = AMJ_RET_W := rfl
private theorem amjWorker_d_retTy : amjWorkerDecl.retTy = .unit := rfl
private theorem amjUnwrapReadInr_params :
    (LLBCSharp.toSymbolicFunDecl amjUnwrapReadInrDecl).params =
      [("a_rem", LLBCSharp.toSymbolicTy arcMutexIntTy)] := rfl
private theorem amjUnwrapReadInr_regions :
    (LLBCSharp.toSymbolicFunDecl amjUnwrapReadInrDecl).regions = [] := rfl
private theorem amjUnwrapReadInr_retVar :
    (LLBCSharp.toSymbolicFunDecl amjUnwrapReadInrDecl).retVar = amjRet := rfl
private theorem amjUnwrapReadInr_retTy :
    (LLBCSharp.toSymbolicFunDecl amjUnwrapReadInrDecl).retTy = .int := rfl
private theorem amjUnwrapReadInr_hasMut :
    (LLBCSharp.toSymbolicFunDecl amjUnwrapReadInrDecl).hasNonStaticMutSignature = Bool.false := rfl
private theorem amjUnwrapReadInr_d_params : amjUnwrapReadInrDecl.params = [("a_rem", arcMutexIntTy)] := rfl
private theorem amjUnwrapReadInr_d_regions : amjUnwrapReadInrDecl.regions = [] := rfl
private theorem amjUnwrapReadInr_d_retVar : amjUnwrapReadInrDecl.retVar = amjRet := rfl
private theorem amjUnwrapReadInr_d_retTy : amjUnwrapReadInrDecl.retTy = .int := rfl

private theorem amjUnwrapRead_params :
    (LLBCSharp.toSymbolicFunDecl amjUnwrapReadDecl).params =
      [("a", LLBCSharp.toSymbolicTy arcMutexIntTy)] := rfl
private theorem amjUnwrapRead_regions :
    (LLBCSharp.toSymbolicFunDecl amjUnwrapReadDecl).regions = [] := rfl
private theorem amjUnwrapRead_retVar :
    (LLBCSharp.toSymbolicFunDecl amjUnwrapReadDecl).retVar = amjRet := rfl
private theorem amjUnwrapRead_retTy :
    (LLBCSharp.toSymbolicFunDecl amjUnwrapReadDecl).retTy = .int := rfl
private theorem amjUnwrapRead_hasMut :
    (LLBCSharp.toSymbolicFunDecl amjUnwrapReadDecl).hasNonStaticMutSignature = Bool.false := rfl
private theorem amjUnwrapRead_d_params : amjUnwrapReadDecl.params = [("a", arcMutexIntTy)] := rfl
private theorem amjUnwrapRead_d_regions : amjUnwrapReadDecl.regions = [] := rfl
private theorem amjUnwrapRead_d_retVar : amjUnwrapReadDecl.retVar = amjRet := rfl
private theorem amjUnwrapRead_d_retTy : amjUnwrapReadDecl.retTy = .int := rfl
private theorem amjBumpJoinUnwrap_params :
    (LLBCSharp.toSymbolicFunDecl amjBumpJoinUnwrapDecl).params =
      [("a", LLBCSharp.toSymbolicTy arcMutexIntTy),
       ("jh", LLBCSharp.toSymbolicTy (.adt (joinHandleSpec .unit)))] := rfl
private theorem amjBumpJoinUnwrap_regions :
    (LLBCSharp.toSymbolicFunDecl amjBumpJoinUnwrapDecl).regions = [] := rfl
private theorem amjBumpJoinUnwrap_retVar :
    (LLBCSharp.toSymbolicFunDecl amjBumpJoinUnwrapDecl).retVar = amjRet := rfl
private theorem amjBumpJoinUnwrap_retTy :
    (LLBCSharp.toSymbolicFunDecl amjBumpJoinUnwrapDecl).retTy = .int := rfl
private theorem amjBumpJoinUnwrap_hasMut :
    (LLBCSharp.toSymbolicFunDecl amjBumpJoinUnwrapDecl).hasNonStaticMutSignature = Bool.false := rfl
private theorem amjBumpJoinUnwrap_d_params :
    amjBumpJoinUnwrapDecl.params = [("a", arcMutexIntTy), ("jh", .adt (joinHandleSpec .unit))] := rfl
private theorem amjBumpJoinUnwrap_d_regions : amjBumpJoinUnwrapDecl.regions = [] := rfl
private theorem amjBumpJoinUnwrap_d_retVar : amjBumpJoinUnwrapDecl.retVar = amjRet := rfl
private theorem amjBumpJoinUnwrap_d_retTy : amjBumpJoinUnwrapDecl.retTy = .int := rfl

private theorem wpWith_ret_wp {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {M : MagicSpecs GF SpecE} {Co : CoPset} {Φ_panic : IProp GF} {A B : Type _}
    {x : A} {k : A → ITree (BaseE ⊕ₑ SpecE) B} {Ψ : B → IProp GF} :
    wpWith M Co Φ_panic (k x) Ψ ⊢
      wpWith M Co Φ_panic (ITree.ret x) (fun r => wpWith M Co Φ_panic (k r) Ψ) := by
  iintro H; iapply LeanDev.ITree.Iris.wpWith_ret; imodintro; iexact H

private theorem wpWith_pure_wp {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {M : MagicSpecs GF SpecE} {Co : CoPset} {Φ_panic : IProp GF} {A B : Type _}
    {x : A} {k : A → ITree (BaseE ⊕ₑ SpecE) B} {Ψ : B → IProp GF} :
    wpWith M Co Φ_panic (k x) Ψ ⊢
      wpWith M Co Φ_panic (pure x) (fun r => wpWith M Co Φ_panic (k r) Ψ) :=
  wpWith_ret_wp

section AmjHeadGuards
open Lean Elab Tactic in
private partial def amjExtractWpTerm? (e : Lean.Expr) : Option Lean.Expr :=
  let e := e.consumeMData
  if e.isAppOf ``LeanDev.ITree.Iris.wpWith || e.isAppOf ``LeanDev.ITree.Iris.wp then
    let args := e.getAppArgs
    if args.size ≥ 2 then some args[args.size - 2]!.consumeMData else none
  else if e.isApp then
    amjExtractWpTerm? e.appArg!
  else
    none

open Lean Elab Tactic in
elab "amj_guard_head " nm:ident : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let some t := amjExtractWpTerm? tgt | failure
  let cname ← resolveGlobalConstNoOverload nm
  unless t.getAppFn.constName? == some cname do
    failure

open Lean Elab Tactic in
elab "amj_guard_beta_let" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let some t := amjExtractWpTerm? tgt | failure
  unless t.isLet || (t.isApp && t.appFn!.consumeMData.isLambda) do
    failure

open Lean Elab Tactic in
elab "amj_guard_match" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let some t := amjExtractWpTerm? tgt | failure
  let some c := t.getAppFn.constName? | failure
  let s := c.toString
  if c == ``Option.casesOn || (s.splitOn "unfoldCallSymbolicBody").length > 1 then
    failure
  unless s.endsWith "casesOn" || (s.splitOn "match_").length > 1 do
    failure

open Lean Elab Tactic in
elab "amj_progress " tac:tactic : tactic => do
  let tgt0 ← instantiateMVars (← getMainTarget)
  evalTactic tac
  let tgt1 ← instantiateMVars (← getMainTarget)
  if tgt0 == tgt1 then
    failure

private partial def amjHasWpOrAbort (e : Lean.Expr) : Bool :=
  let e := e.consumeMData
  if e.isAppOf ``LeanDev.ITree.Iris.wp || e.isAppOf ``LeanDev.ITree.Iris.wpWithAbort then true
  else if e.isAppOf ``LeanDev.ITree.Iris.wpWith then false
  else if e.isApp then amjHasWpOrAbort e.appArg!
  else false

open Lean Elab Tactic in
elab "amj_guard_is_wp" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  unless amjHasWpOrAbort tgt do failure

private def extractHeadPostReorg? (t : Lean.Expr) : Option (Lean.Expr × Lean.Expr) :=
  let t := t.consumeMData
  let args := t.getAppArgs
  let fn := t.getAppFn.consumeMData
  let checkPr (pr k ρ : Lean.Expr) : Option (Lean.Expr × Lean.Expr) :=
    let pr := pr.consumeMData
    if pr.isAppOf ``LLBCSharp.postReorgPanicBranchITree &&
        pr.getAppArgs.any (fun a => a.consumeMData.isConstOf ``LLBCSharp.Outcome.ret) then
      some (k, ρ)
    else none
  if args.size == 2 && fn.isProj && fn.projIdx! == 1 then
    checkPr fn.projExpr! args[0]! args[1]!
  else if args.size == 5 && fn.isConstOf ``Prod.snd then
    checkPr args[2]! args[3]! args[4]!
  else none

open Lean Elab Tactic in
elab "amj_guard_post_reorg" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let some t := amjExtractWpTerm? tgt | failure
  unless (extractHeadPostReorg? t).isSome do failure

open Lean Meta Elab Tactic in
elab "amj_reduce_post_reorg" : conv => do
  let lhs ← instantiateMVars (← Conv.getLhs)
  let some (k, ρ) := extractHeadPostReorg? lhs | failure
  Conv.changeLhs (mkApp k ρ)

open Lean Meta Elab Tactic in
elab "amj_reduce_opt_match" : conv => do
  let lhs ← instantiateMVars (← Conv.getLhs)
  let args := lhs.getAppArgs
  if args.size ≥ 3 then
    let scrut := args[args.size - 3]!
    let scrut' ← whnf scrut
    if scrut'.isAppOfArity ``Option.some 2 then
      let rawVal := scrut'.appArg!.consumeMData
      let val :=
        if rawVal.isProj && rawVal.projIdx! == 1 &&
            rawVal.projExpr!.consumeMData.isAppOfArity ``Prod.mk 4 then
          rawVal.projExpr!.consumeMData.appArg!
        else if rawVal.isAppOfArity ``Prod.snd 3 &&
            rawVal.appArg!.consumeMData.isAppOfArity ``Prod.mk 4 then
          rawVal.appArg!.consumeMData.appArg!
        else rawVal
      let rhs := (args[args.size - 1]!).beta #[val]
      if ← isDefEq lhs rhs then
        Conv.changeLhs rhs
        return
  failure
end AmjHeadGuards

private theorem wpWith_if_bool_true {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {M : MagicSpecs GF SpecE} {Co : CoPset} {Φ : IProp GF} {R : Type _} {Ψ : R → IProp GF}
    {b : Bool} {t e : ITree (BaseE ⊕ₑ SpecE) R} (hb : b = Bool.true) :
    wpWith M Co Φ t Ψ ⊢ wpWith M Co Φ (if b then t else e) Ψ := by
  rw [hb]; simp only [↓reduceIte]; iintro H; iexact H

private theorem wpWith_if_bool_false {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {M : MagicSpecs GF SpecE} {Co : CoPset} {Φ : IProp GF} {R : Type _} {Ψ : R → IProp GF}
    {b : Bool} {t e : ITree (BaseE ⊕ₑ SpecE) R} (hb : b = Bool.false) :
    wpWith M Co Φ e Ψ ⊢ wpWith M Co Φ (if b then t else e) Ψ := by
  rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]; iintro H; iexact H

private theorem wpWith_if_cont_true {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {M : MagicSpecs GF SpecE} {Co : CoPset} {Φ : IProp GF} {R : Type _} {Ψ : R → IProp GF}
    {b : Bool} {t e : LLBCSharp.ContITree SpecE R} {ρ : LLBCSharp.SemEnv SpecE} (hb : b = Bool.true) :
    wpWith M Co Φ (t ρ) Ψ ⊢ wpWith M Co Φ ((if b then t else e) ρ) Ψ := by
  rw [hb]; simp only [↓reduceIte]; iintro H; iexact H

private theorem wpWith_if_cont_false {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {M : MagicSpecs GF SpecE} {Co : CoPset} {Φ : IProp GF} {R : Type _} {Ψ : R → IProp GF}
    {b : Bool} {t e : LLBCSharp.ContITree SpecE R} {ρ : LLBCSharp.SemEnv SpecE} (hb : b = Bool.false) :
    wpWith M Co Φ (e ρ) Ψ ⊢ wpWith M Co Φ ((if b then t else e) ρ) Ψ := by
  rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]; iintro H; iexact H

private theorem wpWith_endShrLoan_wp {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {M : MagicSpecs GF SpecE} {Co : CoPset} {Φ : IProp GF} {R : Type _} {Ψ : R → IProp GF}
    {Ω : LLBCSharp.State} {h : LLBCSharp.Hole} {k : LLBCSharp.ContITree SpecE R}
    {ρ : LLBCSharp.SemEnv SpecE} :
    wpWith M Co Φ (k ρ) Ψ ⊢ wpWith M Co Φ (LLBCSharp.applyReorgEndShrLoanITree Ω h k ρ) Ψ := by
  unfold LLBCSharp.applyReorgEndShrLoanITree; iintro H; iexact H

@[reducible] private def unfoldEndAbsBody {E : Effect} {R : Type}
    (A : LLBCSharp.RegionAbs) (links : List LLBCSharp.ProjReleaseLink)
    (pairs : List (LLBCSharp.Unnamed × LLBCSharp.SymId × LLBCSharp.Ty))
    (k : LLBCSharp.ContITree E R) (ρ : LLBCSharp.SemEnv E) : ITree (BaseE ⊕ₑ E) R :=
  match ρ.getBack A.absId with
  | some backA =>
    ITree.bind (backA []) fun outVals =>
      let ρ₁ := LLBCSharp.bindEndAbsPairs outVals pairs 0 ρ
      match LLBCSharp.applyProjLinksITree (A.outSlotData.zip outVals) links ρ₁ with
      | some ρ₂ => k ρ₂
      | none => ITree.ub
  | none => ITree.ub

private theorem wpWith_endAbs_abs {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {M : MagicSpecs GF SpecE} {Co : CoPset} {Φ : IProp GF} {R : Type} {Ψ : R → IProp GF}
    {A : LLBCSharp.RegionAbs} {links : List LLBCSharp.ProjReleaseLink}
    {pairs : List (LLBCSharp.Unnamed × LLBCSharp.SymId × LLBCSharp.Ty)}
    {k_shr : LLBCSharp.ContITree SpecE R} {ρ : LLBCSharp.SemEnv SpecE} :
    (∀ k : LLBCSharp.ContITree SpecE R, ⌜k = k_shr⌝ -∗
      wpWith M Co Φ (unfoldEndAbsBody A links pairs k ρ) Ψ) ⊢
      wpWith M Co Φ (LLBCSharp.applyReorgEndAbsITree A links pairs k_shr ρ) Ψ := by
  have heq : LLBCSharp.applyReorgEndAbsITree A links pairs k_shr ρ =
      unfoldEndAbsBody A links pairs k_shr ρ := by
    unfold LLBCSharp.applyReorgEndAbsITree unfoldEndAbsBody
    cases ρ.getBack A.absId with
    | none => rfl
    | some backA => congr 1
  rw [heq]; iintro H; iapply H; ipureintro; rfl

private theorem getVar_bindDefaultCallBacks {E : Effect} (As : List LLBCSharp.RegionAbs)
    (ρ : LLBCSharp.SemEnv E) (k : LLBCSharp.VarKey) :
    (LLBCSharp.bindDefaultCallBacks As ρ).getVar k = ρ.getVar k := by
  induction As generalizing ρ with
  | nil => rfl
  | cons A As ih =>
    simp only [LLBCSharp.bindDefaultCallBacks, ih, LLBCSharp.SemEnv.getVar_setBack]

private theorem wpWith_endAbs_ret_nil {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {M : MagicSpecs GF SpecE} {Co : CoPset} {Φ : IProp GF} {R : Type} {Ψ : R → IProp GF}
    {A : LLBCSharp.RegionAbs} {k_shr : LLBCSharp.ContITree SpecE R} {ρ : LLBCSharp.SemEnv SpecE} :
    iprop(⌜ρ.getBack A.absId = some (fun _ => ITree.ret [])⌝ ∗ wpWith M Co Φ (k_shr ρ) Ψ) ⊢
      wpWith M Co Φ (LLBCSharp.applyReorgEndAbsITree A [] [] k_shr ρ) Ψ := by
  iintro ⟨%hback, Hwp⟩
  have heq : LLBCSharp.applyReorgEndAbsITree A [] [] k_shr ρ = k_shr ρ := by
    unfold LLBCSharp.applyReorgEndAbsITree
    rw [hback]; dsimp only
    rw [LeanDev.ITree.bind_ret]
    rfl
  rw [heq]; iexact Hwp

private theorem wpWith_bindValSymsVal_sym {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {M : MagicSpecs GF SpecE} {Co : CoPset} {Φ : IProp GF} {R : Type} {Ψ : R → IProp GF}
    {σ : LLBCSharp.SymId} {τ : LLBCSharp.Ty} {dv : LLBC.DataVal}
    {k : LLBCSharp.ContITree SpecE R} {ρ : LLBCSharp.SemEnv SpecE} :
    wpWith M Co Φ (k (ρ.setVar (.sym σ) dv)) Ψ ⊢
      wpWith M Co Φ (LLBCSharp.bindValSymsValITree (.sym σ τ) dv k ρ) Ψ :=
  BI.entails_refl

@[reducible] private def unfoldCallSymbolicBody {E : Effect} {R : Type}
    (fnEnv : LLBCSharp.FnEnv E) (Ω : LLBCSharp.State)
    (dest : LLBCSharp.Place) (fnName : LLBCSharp.FunName)
    (args : List LLBCSharp.Operand) (fd : LLBCSharp.FunDecl)
    (As : List LLBCSharp.RegionAbs) (v_out v_p : LLBCSharp.Val) (u : LLBCSharp.Unnamed)
    (k : LLBCSharp.ContITree E R) (ρ : LLBCSharp.SemEnv E) : ITree (BaseE ⊕ₑ E) R :=
  if v_p.isBot then
    ITree.bind (LLBCSharp.EvalArgsListITree Ω args ρ) fun argVals =>
      match fnEnv fnName with
      | none => ITree.ub
      | some fnSem =>
        ITree.bind (ITree.later (fnSem argVals)) fun
          | .inl (dv_ret, backs) =>
            let runCont (ρ_backs : LLBCSharp.SemEnv E) : ITree (BaseE ⊕ₑ E) R :=
              LLBCSharp.bindValSymsValITree (v_out.expandShrLoans As) dv_ret
                (fun ρ_sym =>
                  ITree.bind (LLBCSharp.translatePlaceUpdateITree Ω dest (fun _ => .ret dv_ret) ρ_sym)
                    fun dv_upd => k (ρ_sym.setVar (.prog dest.rootVar) dv_upd))
                ρ_backs
            if fd.hasNonStaticMutSignature then
              match LLBCSharp.bindCallBacksFor fd As backs ρ with
              | some ρ_backs => runCont ρ_backs
              | none => ITree.ub
            else
              runCont (LLBCSharp.bindDefaultCallBacks As ρ)
          | .inr _ => ITree.ub
  else
    ITree.bind (LLBCSharp.translatePlaceITree Ω dest ρ) fun dv_p =>
      let ρ₀ := ρ.setVar (.anon u) dv_p
      ITree.bind (LLBCSharp.EvalArgsListITree Ω args ρ₀) fun argVals =>
        match fnEnv fnName with
        | none => ITree.ub
        | some fnSem =>
          ITree.bind (ITree.later (fnSem argVals)) fun
            | .inl (dv_ret, backs) =>
              let runCont (ρ_backs : LLBCSharp.SemEnv E) : ITree (BaseE ⊕ₑ E) R :=
                LLBCSharp.bindValSymsValITree (v_out.expandShrLoans As) dv_ret
                  (fun ρ_sym =>
                    ITree.bind (LLBCSharp.translatePlaceUpdateITree Ω dest (fun _ => .ret dv_ret) ρ_sym)
                      fun dv_upd => k (ρ_sym.setVar (.prog dest.rootVar) dv_upd))
                  ρ_backs
              if fd.hasNonStaticMutSignature then
                match LLBCSharp.bindCallBacksFor fd As backs ρ₀ with
                | some ρ_backs => runCont ρ_backs
                | none => ITree.ub
              else
                runCont (LLBCSharp.bindDefaultCallBacks As ρ₀)
            | .inr _ => ITree.ub

private theorem applyCallSymbolicITree_unfold_app2 {E : Effect} {R : Type}
    (fnEnv : LLBCSharp.FnEnv E) (Ω : LLBCSharp.State)
    (dest : LLBCSharp.Place) (fnName : LLBCSharp.FunName)
    (args : List LLBCSharp.Operand) (fd : LLBCSharp.FunDecl)
    (As : List LLBCSharp.RegionAbs) (v_out v_p : LLBCSharp.Val) (u : LLBCSharp.Unnamed)
    (k : LLBCSharp.ContITree E R) (ρ : LLBCSharp.SemEnv E) :
    LLBCSharp.applyCallSymbolicITree fnEnv Ω dest fnName args fd As v_out v_p u k ρ =
      unfoldCallSymbolicBody fnEnv Ω dest fnName args fd As v_out v_p u k ρ := by
  unfold LLBCSharp.applyCallSymbolicITree unfoldCallSymbolicBody; cases v_p.isBot <;> rfl

private theorem wpWith_callSymbolic_wp {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {M : MagicSpecs GF SpecE} {Co : CoPset} {Φ : IProp GF} {R : Type} {Ψ : R → IProp GF}
    {fnEnv : LLBCSharp.FnEnv SpecE} {Ω : LLBCSharp.State}
    {dest : LLBCSharp.Place} {fnName : LLBCSharp.FunName}
    {args : List LLBCSharp.Operand} {fd : LLBCSharp.FunDecl}
    {As : List LLBCSharp.RegionAbs} {v_out v_p : LLBCSharp.Val} {u : LLBCSharp.Unnamed}
    {k : LLBCSharp.ContITree SpecE R} {ρ : LLBCSharp.SemEnv SpecE} :
    wpWith M Co Φ (unfoldCallSymbolicBody fnEnv Ω dest fnName args fd As v_out v_p u k ρ) Ψ ⊢
      wpWith M Co Φ (LLBCSharp.applyCallSymbolicITree fnEnv Ω dest fnName args fd As v_out v_p u k ρ) Ψ := by
  rw [applyCallSymbolicITree_unfold_app2]

private theorem wpWith_bind_ret_wp {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {M : MagicSpecs GF SpecE} {Co : CoPset} {Φ : IProp GF} {A B : Type _}
    {x : A} {k : A → ITree (BaseE ⊕ₑ SpecE) B} {Ψ : B → IProp GF} :
    wpWith M Co Φ (k x) Ψ ⊢ wpWith M Co Φ (ITree.bind (.ret x) k) Ψ := by
  rw [LeanDev.ITree.bind_ret]

private theorem wpWith_bind_pure_wp {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {M : MagicSpecs GF SpecE} {Co : CoPset} {Φ : IProp GF} {A B : Type _}
    {x : A} {k : A → ITree (BaseE ⊕ₑ SpecE) B} {Ψ : B → IProp GF} :
    wpWith M Co Φ (k x) Ψ ⊢ wpWith M Co Φ (ITree.bind (pure x) k) Ψ :=
  wpWith_bind_ret_wp

open Lean Meta Elab Tactic in
elab "aa_expose_head" : conv => do
  let lhs ← Conv.getLhs
  let stopSet : List Name :=
    [``LeanDev.ITree.ITree.bind, ``LeanDev.ITree.ITree.ret, ``Pure.pure, ``ite,
     ``LLBCSharp.applyCallSymbolicITree, ``LLBCSharp.applyAssignITree,
     ``LLBCSharp.applyReorgEndAbsITree, ``LLBCSharp.applyReorgEndShrLoanITree,
     ``LLBCSharp.bindValSymsValITree, ``LLBCSharp.finalContITree]
  let isStop (e : Expr) : Bool :=
    if e.isLet || (e.isApp && e.appFn!.consumeMData.isLambda) then true
    else if let some nm := e.getAppFn.constName? then
      let s := nm.toString
      stopSet.contains nm ||
        ((s.endsWith "casesOn" || (s.splitOn "match_").length > 1) && !(s.startsWith "Option."))
    else false
  if isStop lhs then failure
  let mut cur := lhs
  for _ in [:40] do
    if isStop cur then break
    let cur' ← whnfCore cur
    if cur' != cur then
      cur := cur'
      if isStop cur then break
    let some next ← unfoldDefinition? cur | break
    cur := next
  if cur == lhs then failure
  Conv.changeLhs cur

open Lean Meta Elab Tactic in
elab "fast_whnf_to_ret" : conv => do
  let lhs ← instantiateMVars (← Conv.getLhs)
  let isStop (e : Expr) : Bool :=
    let e := e.consumeMData
    e.isAppOf ``LeanDev.ITree.ITree.ret ||
      e.isAppOf ``Pure.pure ||
      e.isAppOf ``LeanDev.ITree.ITree.bind ||
      e.isAppOf ``Bind.bind
  let mut cur := lhs
  for _ in [:40] do
    if isStop cur then break
    let cur' ← whnfCore cur
    if cur' != cur then
      cur := cur'
      if isStop cur then break
    let some next ← unfoldDefinition? cur | break
    cur := next
  if isStop cur then
    Conv.changeLhs cur
  else
    failure

open Lean Elab Tactic in
elab "aa_guard_bind_not_later" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let some t := amjExtractWpTerm? tgt | failure
  let fn := t.getAppFn.constName?
  unless fn == some ``LeanDev.ITree.ITree.bind || fn == some ``Bind.bind do failure
  if t.getAppArgs.any (fun a => a.consumeMData.isAppOf ``LeanDev.ITree.ITree.later) then
    failure

private theorem val_bot_isBot (τ : LLBCSharp.Ty) : (LLBCSharp.Val.bot τ).isBot = Bool.true := rfl

private theorem ite_bool_true {α : Sort _} {b : Bool} {t e : α} (hb : b = Bool.true) :
    (if b = Bool.true then t else e) = t := by
  rw [hb]; rfl

private theorem ite_bool_false {α : Sort _} {b : Bool} {t e : α} (hb : b = Bool.false) :
    (if b = Bool.true then t else e) = e := by
  rw [hb]; rfl

private partial def aaHasWp (e : Lean.Expr) : Bool :=
  let e := e.consumeMData
  if e.isAppOf ``LeanDev.ITree.Iris.wp || e.isAppOf ``LeanDev.ITree.Iris.wpWithAbort then true
  else if e.isAppOf ``LeanDev.ITree.Iris.wpWith then false
  else if e.isApp then aaHasWp e.appArg!
  else false

open Lean Elab Tactic in
elab "aa_guard_is_wp" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  unless aaHasWp tgt do failure

open Lean Elab Tactic in
elab "aa_guard_ite_cont" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let some t := amjExtractWpTerm? tgt | failure
  unless t.getAppFn.constName? == some ``ite && t.getAppNumArgs == 6 do failure

open Lean Elab Tactic in
elab "aa_guard_ite_tree" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let some t := amjExtractWpTerm? tgt | failure
  unless t.getAppFn.constName? == some ``ite && t.getAppNumArgs == 5 do failure

open Lean Meta Elab Tactic in
elab "amj_reduce_ite" : conv => do
  let lhs ← instantiateMVars (← Conv.getLhs)
  if lhs.isAppOfArity ``ite 6 then
    let args := lhs.getAppArgs
    let c := args[1]!
    if c.isAppOfArity ``Eq 3 && (c.getAppArgs[2]!).isConstOf ``Bool.true then
      let b ← whnf (c.getAppArgs[1]!)
      if b.isConstOf ``Bool.true then
        Conv.changeLhs (mkApp args[3]! args[5]!)
      else if b.isConstOf ``Bool.false then
        Conv.changeLhs (mkApp args[4]! args[5]!)
      else failure
    else failure
  else if lhs.isAppOfArity ``ite 5 then
    let args := lhs.getAppArgs
    let c := args[1]!
    if c.isAppOfArity ``Eq 3 && (c.getAppArgs[2]!).isConstOf ``Bool.true then
      let b ← whnf (c.getAppArgs[1]!)
      if b.isConstOf ``Bool.true then
        Conv.changeLhs args[3]!
      else if b.isConstOf ``Bool.false then
        Conv.changeLhs args[4]!
      else failure
    else failure
  else failure

open Lean Meta Elab Tactic in
elab "mc_reduce_ite" : conv => do
  let lhs ← instantiateMVars (← Conv.getLhs)
  if lhs.isAppOfArity ``ite 6 then
    let args := lhs.getAppArgs
    let c := args[1]!
    if c.isAppOfArity ``Eq 3 && (c.getAppArgs[2]!).isConstOf ``Bool.true then
      let b ← whnf (c.getAppArgs[1]!)
      if b.isConstOf ``Bool.true then
        Conv.changeLhs (mkApp args[3]! args[5]!)
        return
      else if b.isConstOf ``Bool.false then
        Conv.changeLhs (mkApp args[4]! args[5]!)
        return
    let inst' ← whnf args[2]!
    if inst'.isAppOfArity ``Decidable.isTrue 2 then
      Conv.changeLhs (mkApp args[3]! args[5]!)
    else if inst'.isAppOfArity ``Decidable.isFalse 2 then
      Conv.changeLhs (mkApp args[4]! args[5]!)
    else failure
  else if lhs.isAppOfArity ``ite 5 then
    let args := lhs.getAppArgs
    let c := args[1]!
    if c.isAppOfArity ``Eq 3 && (c.getAppArgs[2]!).isConstOf ``Bool.true then
      let b ← whnf (c.getAppArgs[1]!)
      if b.isConstOf ``Bool.true then
        Conv.changeLhs args[3]!
        return
      else if b.isConstOf ``Bool.false then
        Conv.changeLhs args[4]!
        return
    let inst' ← whnf args[2]!
    if inst'.isAppOfArity ``Decidable.isTrue 2 then
      Conv.changeLhs args[3]!
    else if inst'.isAppOfArity ``Decidable.isFalse 2 then
      Conv.changeLhs args[4]!
    else failure
  else failure

local macro "amj_step_conv" : conv =>
  `(conv|
    ((try dsimp only [amjWorkerDecl, amjUnwrapReadInrDecl, amjUnwrapReadDecl,
       amjBumpJoinUnwrapDecl, amjMainDecl,
       AMJ_ENV, AMJ_R, AMJ_RM, AMJ_BUMP, AMJ_DU, AMJ_RET_W,
       amjUnwrapArg, amjJhArg, amjM0, amjA, amjR0, amjAcl, amjJh, amjR1, amjRm1, amjB1, amjJu, amjUnw,
       amjMin, amjArem, amjR2, amjRm2, amjDu2, amjRet, arcMutexIntTy,
       List.range', List.zip, List.map, List.flatMap]);
     (try simp only [amjMain_params, amjMain_regions, amjMain_retVar, amjMain_retTy, amjMain_hasMut,
       amjMain_d_params, amjMain_d_regions, amjMain_d_retVar, amjMain_d_retTy,
       amjWorker_params, amjWorker_regions, amjWorker_retVar, amjWorker_retTy, amjWorker_hasMut,
       amjWorker_d_params, amjWorker_d_regions, amjWorker_d_retVar, amjWorker_d_retTy,
       amjUnwrapReadInr_params, amjUnwrapReadInr_regions, amjUnwrapReadInr_retVar, amjUnwrapReadInr_retTy, amjUnwrapReadInr_hasMut,
       amjUnwrapReadInr_d_params, amjUnwrapReadInr_d_regions, amjUnwrapReadInr_d_retVar, amjUnwrapReadInr_d_retTy,
       amjUnwrapRead_params, amjUnwrapRead_regions, amjUnwrapRead_retVar, amjUnwrapRead_retTy, amjUnwrapRead_hasMut,
       amjUnwrapRead_d_params, amjUnwrapRead_d_regions, amjUnwrapRead_d_retVar, amjUnwrapRead_d_retTy,
       amjBumpJoinUnwrap_params, amjBumpJoinUnwrap_regions,
       amjBumpJoinUnwrap_retVar, amjBumpJoinUnwrap_retTy, amjBumpJoinUnwrap_hasMut,
       amjBumpJoinUnwrap_d_params, amjBumpJoinUnwrap_d_regions, amjBumpJoinUnwrap_d_retVar, amjBumpJoinUnwrap_d_retTy,
       AMJ_RET_W, amjRet, Var.of, TypedVar.name,
       mutexNewIntExtern_sig, mutexIntoInnerIntExtern_sig, mutexWithLockBumpAmExtern_sig,
       arcNewAmExtern_sig, arcCloneAmExtern_sig, arcDerefAmExtern_sig, arcDropAmExtern_sig,
       arcTryUnwrapAmExtern_sig, spawnAmjWorkerExtern_sig, joinUnitExtern_sig,
       arcNewSigOf, arcCloneSigOf, arcDerefSigOf, arcDropSigOf, arcTryUnwrapSigOf,
       mutexNewSig, mutexIntoInnerSig, mutexWithLockSig, spawnJoinableSig, joinSig,
       LLBC.FunSig.toSymbolicStub_name, LLBC.FunSig.toSymbolicStub_regions,
       LLBC.FunSig.toSymbolicStub_params, LLBC.FunSig.toSymbolicStub_retTy,
       LLBC.FunSig.toSymbolicStub_emitBack]);
     (try llbc_conv_simp)))

local macro "amj_conv_simp" : conv =>
  `(conv| amj_step_conv)

local macro "amj_step_wp_conv" : tactic =>
  `(tactic| (first | (conv => arg 2; arg 4; amj_step_conv) | (conv => arg 1; arg 4; amj_step_conv)))

local macro "amj_step_wp_lhs_conv" : tactic =>
  `(tactic| (first | (conv => arg 2; arg 4; arg 1; amj_step_conv) | (conv => arg 1; arg 4; arg 1; amj_step_conv)))

local macro "amj_dsimp_wp" : tactic =>
  `(tactic|
    (first
      | (conv => arg 2; arg 4; dsimp +zetaDelta only)
      | (conv => arg 1; arg 4; dsimp +zetaDelta only)))

local macro "amj_advance" : tactic =>
  `(tactic|
    (repeat (first
       | (amj_guard_is_wp; (first | rw [wp_eq_wpWith] | rw [wpWithAbort_false_eq_wpWith]))
       | (amj_guard_post_reorg; amj_progress (first | (conv => arg 2; arg 4; amj_reduce_post_reorg) | (conv => arg 1; arg 4; amj_reduce_post_reorg)))
       | (amj_guard_beta_let; amj_progress amj_dsimp_wp)
       | (aa_guard_bind_not_later;
          (first
            | rw [LeanDev.ITree.bind_ret]
            | rw [ITree_bind_pure]
            | (iapply wpWith_bind_abs; iintro %k_adv %hk_adv;
               amj_step_wp_lhs_conv;
               (first | rw [LeanDev.ITree.bind_ret] | rw [ITree_bind_pure]);
               (try amj_dsimp_wp); (try simp only [hk_adv]); (try clear hk_adv k_adv))))
       | (amj_guard_head LLBCSharp.bindValSymsValITree;
          (first
            | iapply wpWith_bindValSymsVal_sym
            | (iapply wpWith_bindValSymsVal_abs; iintro %k_adv %hk_adv;
               amj_step_wp_conv; (try simp only [hk_adv]); (try clear hk_adv k_adv))))
       | (amj_guard_head LLBCSharp.applyAssignITree;
          iapply wpWith_applyAssign_abs; iintro %k_adv %hk_adv;
          amj_step_wp_conv; (try simp only [hk_adv]); (try clear hk_adv k_adv))
       | (amj_guard_head ite;
          amj_progress
            (first
              | (conv => arg 2; arg 4; mc_reduce_ite)
              | (conv => arg 1; arg 4; mc_reduce_ite)))
       | (aa_guard_ite_tree; (first | iapply (wpWith_if_pos (by decide)) | iapply (wpWith_if_neg (by decide))))
       | (amj_guard_head ITree.ret; iapply wpWith_ret_wp)
       | (amj_guard_head Pure.pure; iapply wpWith_pure_wp)
       | (amj_guard_head LLBCSharp.translatePlaceITree; amj_progress amj_step_wp_conv)
       | (amj_guard_head LLBCSharp.translatePlaceUpdateITree; amj_progress amj_step_wp_conv)
       | (amj_guard_head LLBCSharp.applyReorgEndShrLoanITree; iapply wpWith_endShrLoan_wp)
       | (amj_guard_head LLBCSharp.applyReorgEndAbsITree;
          amj_progress
            (first
              | (iapply wpWith_endAbs_ret_nil; isplitl []; next => ipureintro; rfl)
              | (iapply wpWith_endAbs_abs; iintro %k_adv %hk_adv;
                 (first | (conv => arg 2; arg 4; dsimp only [unfoldEndAbsBody]; amj_step_conv)
                        | (conv => arg 1; arg 4; dsimp only [unfoldEndAbsBody]; amj_step_conv));
                 (try (first | (conv => arg 2; arg 4; dsimp +zetaDelta only [LLBCSharp.applyProjLinksITree, LLBCSharp.bindEndAbsPairs])
                             | (conv => arg 1; arg 4; dsimp +zetaDelta only [LLBCSharp.applyProjLinksITree, LLBCSharp.bindEndAbsPairs])));
                 (try simp only [hk_adv]); (try clear hk_adv k_adv))))
       | (amj_guard_head LLBCSharp.applyReorgEndMutITree; amj_progress amj_step_wp_conv)
       | (amj_guard_head LLBCSharp.lookupBacksITree; amj_progress amj_step_wp_conv)
       | (amj_guard_head LLBCSharp.normalizeFinalBacks; amj_progress amj_step_wp_conv)
       | (amj_guard_head LLBCSharp.finalContITree; amj_progress amj_step_wp_conv)
       | (amj_guard_match; amj_progress amj_step_wp_conv))
     (try (amj_guard_head LLBCSharp.applyCallSymbolicITree;
           iapply wpWith_applyCall_abs; iintro %k_adv %hk_adv;
           amj_step_wp_conv; (try simp only [hk_adv]); (try clear hk_adv k_adv)))))

local macro "amj_step_call" : tactic =>
  `(tactic|
    (iapply wpWith_applyCall_abs; iintro %k_adv %hk_adv;
     (conv => arg 2; arg 4; amj_step_conv);
     (try simp only [hk_adv]); (try clear hk_adv k_adv);
     (try itree_steps)))

private theorem wp_amj_worker {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (arcid cid : Nat) (mid : Nat) (γ_u γ_c1 γ_c2 γ_sum : GName) :
    ArcCtx (.adt (mutexSpec .int)) arcid (.adt "Mutex" (.nat mid)) -∗
      □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u
          (scopeMutexBody mid (amjMutexPred γ_c1 γ_c2 γ_sum) (amjMutexLockInv γ_c1 γ_c2 γ_sum)) -∗
      CancelableInvariant.own γ_u (1 : Qp).half -∗
      (γ_c1 ↪VAR{.own (1 : Qp).half} (0 : Int)) -∗
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (amjWorkerSem [.adt "Arc" (.prod (.nat arcid) (.nat cid))])
        (fun res => iprop(⌜res = .inl (.unit, [])⌝ ∗
          CancelableInvariant.own γ_u (1 : Qp).half ∗
          (γ_c1 ↪VAR{.own (1 : Qp).half} (7 : Int)))) := by
  iintro #Harc #Hcinv Ho_u Hc1
  (first | rw [wp_eq_wpWith] | rw [wpWithAbort_false_eq_wpWith])
  erw [LeanDev.ITree.Iris.wpWith_bind_eq]
  conv => arg 2; arg 4; amj_conv_simp
  amj_advance
  try rw [show amjExternFnEnv "arc_deref_am" = some arcDerefAmExtern.fSem from rfl]
  try dsimp only
  (try wp_step_later); wp_bind; (try wp_step_later)
  wp_apply_wand (wp_arc_deref_extern fnEnv γt (.adt (mutexSpec .int)) rfl "arc_deref_am"
      (arcid, cid) (.adt "Mutex" (.nat mid)) (.adt rfl (.nat mid))) $$ Harc
  iintro %r_d %hres
  subst hres
  dsimp only
  itree_steps
  amj_advance
  try rw [show amjExternFnEnv "mutex_with_lock_bump" = some mutexWithLockBumpAmExtern.fSem from rfl]
  itree_steps
  wp_bind
  have hbump := wp_amj_bump (hlc := hlc) (GF := GF) fnEnv γt mid γ_u γ_c1 γ_c2 γ_sum (1 : Qp).half true 7
  simp only [↓reduceIte] at hbump
  wp_apply hbump $$ Hcinv Ho_u Hc1
  iintro %res ⟨⟨%n_b, %hres_b⟩, Ho_u, Hc1'⟩
  subst hres_b
  itree_steps
  amj_advance
  try rw [show amjExternFnEnv "arc_drop_am" = some arcDropAmExtern.fSem from rfl]
  try dsimp only
  (try wp_step_later); wp_bind; (try wp_step_later)
  wp_apply_wand (wp_arc_drop_extern fnEnv γt (.adt (mutexSpec .int)) "arc_drop_am"
      (arcid, cid) (.adt "Mutex" (.nat mid)) (.adt rfl (.nat mid))) $$ Harc
  iintro %r_dr %h_dr
  subst h_dr
  try dsimp only
  itree_steps
  amj_advance
  try itree_steps
  try imodintro
  isplit; · ipureintro; (first | rfl | trivial)
  iframe Ho_u Hc1'

private theorem wp_amj_unwrap_read_inr {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (p_rem : Nat × Nat) (mid : Nat) (γ_u γ_c1 γ_c2 γ_sum : GName) :
    let P_m := amjMutexPred (GF := GF) γ_c1 γ_c2 γ_sum
    let L_m := amjMutexLockInv (GF := GF) γ_c1 γ_c2 γ_sum
    ArcCtx (.adt (mutexSpec .int)) p_rem.1 (.adt "Mutex" (.nat mid)) -∗
      □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u (scopeMutexBody mid P_m L_m) -∗
      CancelableInvariant.own γ_u (1 : Qp) -∗
      (γ_c1 ↪VAR{.own (1 : Qp).half} (7 : Int)) -∗
      (γ_c2 ↪VAR{.own (1 : Qp).half} (23 : Int)) -∗
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (amjUnwrapReadInrSem [.adt "Arc" (.prod (.nat p_rem.1) (.nat p_rem.2))])
        (fun r => iprop(⌜r = .inl (.lit (.int 130), [])⌝)) := by
  intro P_m L_m
  iintro #Harc_rem #Hcinv_m Ho_u_full Hc1' Hc2'
  (first | rw [wp_eq_wpWith] | rw [wpWithAbort_false_eq_wpWith])
  erw [LeanDev.ITree.Iris.wpWith_bind_eq]
  conv => arg 2; arg 4; amj_conv_simp
  amj_advance
  try rw [show amjExternFnEnv "arc_deref_am" = some arcDerefAmExtern.fSem from rfl]
  try dsimp only
  (try wp_step_later); wp_bind; (try wp_step_later)
  wp_apply_wand (wp_arc_deref_extern fnEnv γt (.adt (mutexSpec .int)) rfl "arc_deref_am"
      p_rem (.adt "Mutex" (.nat mid)) (.adt rfl (.nat mid))) $$ Harc_rem
  iintro %r_d2 %hr_d2
  subst hr_d2
  dsimp only
  itree_steps
  amj_advance
  try rw [show amjExternFnEnv "mutex_with_lock_bump" = some mutexWithLockBumpAmExtern.fSem from rfl]
  itree_steps
  wp_bind
  wp_apply (wp_amj_read_130 fnEnv γt mid γ_u γ_c1 γ_c2 γ_sum (1 : Qp)) $$ Hcinv_m Ho_u_full Hc1' Hc2'
  iintro %res_r %hres_r
  subst hres_r
  itree_steps
  amj_advance
  try rw [show amjExternFnEnv "arc_drop_am" = some arcDropAmExtern.fSem from rfl]
  try dsimp only
  (try wp_step_later); wp_bind; (try wp_step_later)
  wp_apply_wand (wp_arc_drop_extern fnEnv γt (.adt (mutexSpec .int)) "arc_drop_am"
      p_rem (.adt "Mutex" (.nat mid)) (.adt rfl (.nat mid))) $$ Harc_rem
  iintro %r_dr2 %h_dr2
  subst h_dr2
  try dsimp only
  itree_steps
  amj_advance
  try itree_steps
  try imodintro
  try (ipureintro; (first | rfl | simp))

private theorem wp_amj_unwrap_read {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (arcid cid : Nat) (mid : Nat) (γ_u γ_c1 γ_c2 γ_sum : GName) :
    let P_m := amjMutexPred (GF := GF) γ_c1 γ_c2 γ_sum
    let L_m := amjMutexLockInv (GF := GF) γ_c1 γ_c2 γ_sum
    ArcCtx (.adt (mutexSpec .int)) arcid (.adt "Mutex" (.nat mid)) -∗
      □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u (scopeMutexBody mid P_m L_m) -∗
      CancelableInvariant.own γ_u (1 : Qp) -∗
      (γ_c1 ↪VAR{.own (1 : Qp).half} (7 : Int)) -∗
      (γ_c2 ↪VAR{.own (1 : Qp).half} (23 : Int)) -∗
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (amjUnwrapReadSem [.adt "Arc" (.prod (.nat arcid) (.nat cid))])
        (fun r => iprop(⌜r = .inl (.lit (.int 130), [])⌝)) := by
  intro P_m L_m
  iintro #Harc #Hcinv_m Ho_u_full Hc1' Hc2'
  (first | rw [wp_eq_wpWith] | rw [wpWithAbort_false_eq_wpWith])
  erw [LeanDev.ITree.Iris.wpWith_bind_eq]
  conv => arg 2; arg 4; amj_conv_simp
  amj_advance
  try rw [show (LLBCSharp.buildFnEnv [("amj_unwrap_read_inr", amjUnwrapReadInrSem)] amjExternFnEnv)
      "arc_try_unwrap_am" = some arcTryUnwrapAmExtern.fSem from rfl]
  try dsimp only
  (try wp_step_later); wp_bind; (try wp_step_later)
  wp_apply_wand (wp_arc_try_unwrap_extern fnEnv γt (.adt (mutexSpec .int)) rfl "arc_try_unwrap_am"
      (arcid, cid) (.adt "Mutex" (.nat mid)) (.adt rfl (.nat mid))) $$ Harc
  iintro %r_unw (%h_unw_l | ⟨%p_rem, ⟨%h_unw_r, %hp_rem⟩, #Harc_rem⟩)
  · subst h_unw_l
    itree_steps
    amj_advance
    try rw [show (LLBCSharp.buildFnEnv [("amj_unwrap_read_inr", amjUnwrapReadInrSem)] amjExternFnEnv)
        "mutex_into_inner" = some mutexIntoInnerIntExtern.fSem from rfl]
    try dsimp only [mutexIntoInnerIntExtern, mutexNewExtern, mutexIntoInnerExtern, mutexIntoInnerSem, LLBC.eraseTyDataLLBC]
    itree_steps
    wp_bind
    wp_apply (wp_arc_mutex_into_inner_scope fnEnv γt mid γ_u P_m L_m .int) $$ Hcinv_m Ho_u_full
    iintro %fin HP_fin
    iunfold P_m at HP_fin; iunfold amjMutexPred at HP_fin
    icases HP_fin with ⟨%c1_f, %c2_f, %sum_f, ⟨%heq_fin, %hsum_f⟩, Hc1_f, Hc2_f, -⟩
    icases _root_.Iris.ghost_var_agree $$ Hc1' Hc1_f with %hc1_eq
    icases _root_.Iris.ghost_var_agree $$ Hc2' Hc2_f with %hc2_eq
    subst hc1_eq hc2_eq
    have hsum130 : sum_f = 130 := by omega
    subst hsum130
    dsimp only [LLBC.eraseDataTy, LLBC.eraseTyDataLLBC, LLBC.toDataValD] at fin heq_fin
    injection heq_fin with hfin_lit
    injection hfin_lit with hfin_eq
    subst hfin_eq
    itree_steps
    amj_advance
    try itree_steps
    try imodintro
    try (ipureintro; (first | rfl | simp))
  · subst h_unw_r
    itree_steps
    amj_advance
    try rw [show (LLBCSharp.buildFnEnv [("amj_unwrap_read_inr", amjUnwrapReadInrSem)] amjExternFnEnv)
        "amj_unwrap_read_inr" = some amjUnwrapReadInrSem from rfl]
    try dsimp only
    (try wp_step_later); wp_bind; (try wp_step_later)
    wp_apply_wand (wp_amj_unwrap_read_inr fnEnv γt p_rem mid γ_u γ_c1 γ_c2 γ_sum) $$ Harc_rem Hcinv_m Ho_u_full Hc1' Hc2'
    iintro %res_r %hres_r
    subst hres_r
    itree_steps
    amj_advance
    try itree_steps
    try imodintro
    try (ipureintro; (first | rfl | simp))

private theorem wp_amj_bump_join_unwrap {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (arcid cid mid jid : Nat) (γ_u γ_c1 γ_c2 γ_sum : GName)
    (Φ_child : Option LLBC.DataVal → IProp GF) :
    let P_m := amjMutexPred (GF := GF) γ_c1 γ_c2 γ_sum
    let L_m := amjMutexLockInv (GF := GF) γ_c1 γ_c2 γ_sum
    ArcCtx (.adt (mutexSpec .int)) arcid (.adt "Mutex" (.nat mid)) -∗
      □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u (scopeMutexBody mid P_m L_m) -∗
      CancelableInvariant.own γ_u (1 : Qp).half -∗
      (γ_c2 ↪VAR{.own (1 : Qp).half} (0 : Int)) -∗
      joinToken jid .unit Φ_child -∗
      (∀ opt_r : Option (LLBCSharp.eraseDataTy (LLBC.eraseTyDataLLBC .unit)),
        Φ_child (opt_r.map (LLBC.toDataValD (LLBC.eraseTyDataLLBC .unit))) -∗
          iprop(∃ r_j : LLBCSharp.eraseDataTy (LLBC.eraseTyDataLLBC .unit), ⌜opt_r = some r_j⌝ ∗
            CancelableInvariant.own γ_u (1 : Qp).half ∗
            (γ_c1 ↪VAR{.own (1 : Qp).half} (7 : Int)))) -∗
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (amjBumpJoinUnwrapSem [.adt "Arc" (.prod (.nat arcid) (.nat cid)), .adt "JoinHandle" (.nat jid)])
        (fun r => iprop(⌜r = .inl (.lit (.int 130), [])⌝)) := by
  intro P_m L_m
  iintro #Harc #Hcinv_m Ho_u_m Hc2_r Htok_join Hjoin_elim
  (first | rw [wp_eq_wpWith] | rw [wpWithAbort_false_eq_wpWith])
  erw [LeanDev.ITree.Iris.wpWith_bind_eq]
  conv => arg 2; arg 4; amj_conv_simp
  amj_advance
  try rw [show (LLBCSharp.buildFnEnv [("amj_unwrap_read", amjUnwrapReadSem)] amjExternFnEnv)
      "arc_deref_am" = some arcDerefAmExtern.fSem from rfl]
  try dsimp only
  (try wp_step_later); wp_bind; (try wp_step_later)
  wp_apply_wand (wp_arc_deref_extern fnEnv γt (.adt (mutexSpec .int)) rfl "arc_deref_am"
      (arcid, cid) (.adt "Mutex" (.nat mid)) (.adt rfl (.nat mid))) $$ Harc
  iintro %r_d1 %hr_d1
  subst hr_d1
  try dsimp only
  itree_steps
  amj_advance
  try rw [show (LLBCSharp.buildFnEnv [("amj_unwrap_read", amjUnwrapReadSem)] amjExternFnEnv)
      "mutex_with_lock_bump" = some mutexWithLockBumpAmExtern.fSem from rfl]
  itree_steps
  wp_bind
  have hbump2 := wp_amj_bump (hlc := hlc) (GF := GF) fnEnv γt mid γ_u γ_c1 γ_c2 γ_sum (1 : Qp).half false 23
  simp only [Bool.false_eq_true, ↓reduceIte] at hbump2
  wp_apply hbump2 $$ Hcinv_m Ho_u_m Hc2_r
  iintro %res_b ⟨⟨%n_b, %hres_b⟩, Ho_u_m', Hc2'⟩
  subst hres_b
  itree_steps
  amj_advance
  try rw [show (LLBCSharp.buildFnEnv [("amj_unwrap_read", amjUnwrapReadSem)] amjExternFnEnv)
      "join_unit" = some joinUnitExtern.fSem from rfl]
  dsimp only [joinUnitExtern, joinExtern, joinSem]
  itree_steps
  wp_bind
  wp_apply (wp_arc_join fnEnv γt jid .unit Φ_child) $$ Htok_join
  iintro %opt_r HΦ_c
  icases Hjoin_elim $$ %opt_r HΦ_c with ⟨%r_j, %hopt_eq, Ho_u_w', Hc1'⟩
  subst hopt_eq
  dsimp only [Option.map]
  ihave Ho_u_full : CancelableInvariant.own γ_u (1 : Qp) $$ [Ho_u_w' Ho_u_m']
  · have hhalf := (Fractional.fractional (Φ := fun q => CancelableInvariant.own (GF := GF) γ_u q)
        (1 : Qp).half (1 : Qp).half).mpr
    rw [Qp.half_add_half] at hhalf
    iapply hhalf
    iframe Ho_u_w' Ho_u_m'
  itree_steps
  amj_advance
  try rw [show (LLBCSharp.buildFnEnv [("amj_unwrap_read", amjUnwrapReadSem)] amjExternFnEnv)
      "amj_unwrap_read" = some amjUnwrapReadSem from rfl]
  try dsimp only
  (try wp_step_later); wp_bind; (try wp_step_later)
  wp_apply_wand (wp_amj_unwrap_read fnEnv γt arcid cid mid γ_u γ_c1 γ_c2 γ_sum) $$
    Harc Hcinv_m Ho_u_full Hc1' Hc2'
  iintro %res_u %hres_u
  subst hres_u
  itree_steps
  amj_advance
  try itree_steps
  try imodintro
  try (ipureintro; (first | rfl | simp))

theorem wp_amj_main {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (hworker : fnEnv "amj_worker" = some amjWorkerSem) :
    ⊢@{IProp GF}
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (amjMainSem [])
        (fun r => iprop(⌜Sum.casesOn r (fun ret => ret.1 = .lit (.int 130)) (fun _ => False)⌝)) := by
  istart
  (first | rw [wp_eq_wpWith] | rw [wpWithAbort_false_eq_wpWith])
  erw [LeanDev.ITree.Iris.wpWith_bind_eq]
  -- 1. mutex_new(100)
  conv => arg 2; arg 4; amj_conv_simp
  amj_advance
  try rw [show (LLBCSharp.buildFnEnv [("amj_bump_join_unwrap", amjBumpJoinUnwrapSem)] amjExternFnEnv)
      "mutex_new" = some mutexNewIntExtern.fSem from rfl]
  try dsimp only [mutexNewIntExtern, mutexNewExtern, mutexNewSem, LLBC.eraseTyDataLLBC]
  itree_steps
  wp_bind
  try rw [wpWithAbort_false_eq_wpWith]
  erw [MagicSpecs.wpWith_specE_call]
  conv => arg 2; arg 1; dsimp only [arcDemoMSpecs]
  wp_apply (MagicSpecs.ofDomainsFix_base arcDemoBase (arcSpawnExtra fnEnv) γt)
  dsimp only [arcDemoBase, mutexScopeMagicSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare]
  simp only [show ¬ (("mutex" : String) = "cell") by decide,
    show ¬ (("mutex" : String) = "atomic") by decide, ↓reduceIte]
  erw [show mutexScopeHoare ⟨"mutex", "new", [.lit (.int 100)], none, .data (.adt "Mutex" .nat)⟩ =
      { Idx := Unit, Pre := fun _ => iprop(True), Post := fun _ (mid : Nat) => mutexModel mid (.lit (.int 100)) }
    from rfl]
  imodintro; iexists (); isplit; · ipureintro; trivial
  iintro %mid Hmod_m
  imodintro
  itree_steps
  -- 2. Allocate γ_c1, γ_c2, γ_sum and CancelableInvariant at userScopeN .@ mid
  try rw [wpWithAbort_false_eq_wpWith]
  iapply LeanDev.ITree.Iris.fupd_wpWith
  imod (_root_.Iris.ghost_var_alloc (GF := GF) (0 : Int)) with ⟨%γ_c1, Hc1⟩
  imod (_root_.Iris.ghost_var_alloc (GF := GF) (0 : Int)) with ⟨%γ_c2, Hc2⟩
  imod (_root_.Iris.ghost_var_alloc (GF := GF) (100 : Int)) with ⟨%γ_sum, Hsum⟩
  icases (ghost_var_split_half γ_c1 0).mp $$ Hc1 with ⟨Hc1_l, Hc1_r⟩
  icases (ghost_var_split_half γ_c2 0).mp $$ Hc2 with ⟨Hc2_l, Hc2_r⟩
  let P_m := amjMutexPred (GF := GF) γ_c1 γ_c2 γ_sum
  let L_m := amjMutexLockInv (GF := GF) γ_c1 γ_c2 γ_sum
  imod (CancelableInvariant.alloc (⊤ : CoPset) (userScopeN .@ mid) (scopeMutexBody mid P_m L_m))
    $$ [Hmod_m Hc1_l Hc2_l Hsum] with ⟨%γ_u, #Hcinv_m, Ho_u⟩
  · inext; iunfold scopeMutexBody; ileft; iexists (.lit (.int 100)); iframe Hmod_m
    iunfold P_m; iunfold amjMutexPred; iexists 0, 0, 100
    isplit; · ipureintro; exact ⟨rfl, by decide⟩
    iframe Hc1_l Hc2_l Hsum
  isplit_half Ho_u with Ho_u_w Ho_u_m
  imodintro
  -- 3. arc_new_am(mid)
  amj_advance
  try rw [show (LLBCSharp.buildFnEnv [("amj_bump_join_unwrap", amjBumpJoinUnwrapSem)] amjExternFnEnv)
      "arc_new_am" = some arcNewAmExtern.fSem from rfl]
  try dsimp only
  (try wp_step_later); wp_bind; (try wp_step_later)
  wp_apply_wand (wp_arc_new_extern fnEnv γt (.adt (mutexSpec .int)) "arc_new_am"
      (.adt "Mutex" (.nat mid)) mid rfl rfl (.adt rfl (.nat mid)))
  iintro %r_nw ⟨%p0, %hr_nw, #Harc⟩
  subst hr_nw
  try dsimp only
  itree_steps
  -- 4. arc_clone_am(p0)
  amj_advance
  try rw [show (LLBCSharp.buildFnEnv [("amj_bump_join_unwrap", amjBumpJoinUnwrapSem)] amjExternFnEnv)
      "arc_clone_am" = some arcCloneAmExtern.fSem from rfl]
  try dsimp only
  (try wp_step_later); wp_bind; (try wp_step_later)
  wp_apply_wand (wp_arc_clone_extern fnEnv γt (.adt (mutexSpec .int)) "arc_clone_am"
      p0 (.adt "Mutex" (.nat mid)) (.adt rfl (.nat mid))) $$ Harc
  iintro %r_cl ⟨%p_cl, ⟨%hr_cl, %hp_cl⟩, #Harc_cl⟩
  subst hr_cl
  try dsimp only
  itree_steps
  -- 5. spawn_joinable_amj_worker(p_cl)
  amj_advance
  try rw [show (LLBCSharp.buildFnEnv [("amj_bump_join_unwrap", amjBumpJoinUnwrapSem)] amjExternFnEnv)
      "spawn_joinable_amj_worker" = some spawnAmjWorkerExtern.fSem from rfl]
  try dsimp only [spawnAmjWorkerExtern, spawnJoinableExtern, spawnJoinableSem]
  itree_steps
  wp_bind
  let Φ_child : Option LLBC.DataVal → IProp GF := fun opt =>
    match opt with
    | none => iprop(False)
    | some _ => iprop(CancelableInvariant.own γ_u (1 : Qp).half ∗ (γ_c1 ↪VAR{.own (1 : Qp).half} (7 : Int)))
  wp_apply (wp_arc_spawn_joinable fnEnv γt "amj_worker" amjWorkerSem (.adt "Arc" (.prod (.nat p_cl.1) (.nat p_cl.2)))
      .unit Φ_child hworker) $$ [Ho_u_w Hc1_r]
  · iintro %γt_child !>
    iapply (LeanDev.ITree.Iris.wpWith_wand
      (Φ₁ := fun res => iprop(⌜res = .inl (.unit, [])⌝ ∗
        CancelableInvariant.own γ_u (1 : Qp).half ∗
        (γ_c1 ↪VAR{.own (1 : Qp).half} (7 : Int))))) $$ [] [Hcinv_m Ho_u_w Hc1_r]
    · iintro %res ⟨%hres, Ho_u_w', Hc1'⟩
      rw [hres]; dsimp only [Φ_child]; iframe Ho_u_w' Hc1'
    · iapply (wp_amj_worker fnEnv γt_child p_cl.1 p_cl.2 mid γ_u γ_c1 γ_c2 γ_sum) $$
        Harc_cl Hcinv_m Ho_u_w Hc1_r
  iintro %jid Htok_join
  itree_steps
  -- 6. amj_bump_join_unwrap(p0, jid)
  amj_advance
  try rw [show (LLBCSharp.buildFnEnv [("amj_bump_join_unwrap", amjBumpJoinUnwrapSem)] amjExternFnEnv)
      "amj_bump_join_unwrap" = some amjBumpJoinUnwrapSem from rfl]
  try dsimp only
  (try wp_step_later); wp_bind; (try wp_step_later)
  wp_apply_wand (wp_amj_bump_join_unwrap fnEnv γt p0.1 p0.2 mid jid γ_u γ_c1 γ_c2 γ_sum Φ_child) $$
    Harc Hcinv_m Ho_u_m Hc2_r Htok_join []
  · iintro %opt_r HΦ_c
    rcases opt_r with _ | ⟨r_j⟩
    · irevert HΦ_c; dsimp only [Option.map, Φ_child]; iintro HΦ_c
      iexfalso; iexact HΦ_c
    irevert HΦ_c; dsimp only [Option.map, Φ_child]; iintro HΦ_c
    icases HΦ_c with ⟨Ho_u_w', Hc1'⟩
    iexists r_j; isplit; · ipureintro; rfl
    iframe Ho_u_w' Hc1'
  iintro %res_u %hres_u
  subst hres_u
  itree_steps
  amj_advance
  try itree_steps
  try imodintro
  try (ipureintro; (first | rfl | simp))

private theorem amj_externs_sound {GF : BundledGFunctors}
    [inst : LLBC.Iris.LLBCBaseGS .hasLC GF] [instAD : ArcDemoGpreS GF]
    (hadt_eq : amjLinkedProg.adtEnv (hlc := .hasLC) (GF := GF) =
      arcDemoAdtEnv (hlc := .hasLC) (GF := GF)) :
    letI : LLBC.Iris.LLBCGS .hasLC GF := linkedProgGS amjLinkedProg
    ∀ ef ∈ amjLinkedProg.externFuns,
      ExternFnBodySound .NotStuck
        (arcDemoMSpecs (hlc := .hasLC) (GF := GF) amjLinkedProg.fnEnv) amjLinkedProg ef := by
  letI : LLBC.Iris.LLBCGS .hasLC GF := linkedProgGS amjLinkedProg
  have hadt_arc : HasArcAdtEnv (amjLinkedProg.adtEnv (hlc := .hasLC) (GF := GF)) := by
    rw [hadt_eq]; exact arcDemoAdtEnv_hasArcAdtEnv
  have hadt_mutex :
      LLBC.Iris.evalAdtSpecSem (amjLinkedProg.adtEnv (hlc := .hasLC) (GF := GF)) (mutexSpec .int) =
        mutexSemAdtEntry .int
          (LLBC.Iris.evalTySem (amjLinkedProg.adtEnv (hlc := .hasLC) (GF := GF)) .int) := by
    rw [hadt_eq]; exact evalAdtSpecSem_arcDemo_mutex .int
  have hadt_jh :
      LLBC.Iris.evalAdtSpecSem (amjLinkedProg.adtEnv (hlc := .hasLC) (GF := GF))
          (joinHandleSpec .unit) = joinHandleSemAdtEntry .unit := by
    rw [hadt_eq]; exact evalAdtSpecSem_arcDemo_joinHandle .unit
  have harc_ms :
      HasArcMagicSpecs (arcDemoMSpecs (hlc := .hasLC) (GF := GF) amjLinkedProg.fnEnv) :=
    hasArcMagicSpecs_arcDemo amjLinkedProg.fnEnv
  intro ef hef
  let wfd := LLBCSharp.toSymbolicFunDecl amjWorkerDecl
  extern_mem_cases
  · exact mutexNewScope_sound (arcDemoMSpecs _) (arcDemoMSpecs_domain_mutex _) (by decide) (by decide) hadt_mutex rfl
  · exact mutexIntoInnerScope_sound (arcDemoMSpecs _) (arcDemoMSpecs_domain_mutex _) (by decide) hadt_mutex rfl
  · exact mutexWithLockScope_sound (arcDemoMSpecs _) (arcDemoMSpecs_domain_mutex _) (by decide) (by decide) (by decide) rfl rfl hadt_mutex rfl
  · exact arcNew_externFnBodySound (.adt (mutexSpec .int)) (by decide) rfl hadt_arc harc_ms
  · exact arcClone_externFnBodySound (.adt (mutexSpec .int)) rfl hadt_arc harc_ms
  · exact arcDeref_externFnBodySound (.adt (mutexSpec .int)) (by decide) rfl hadt_arc harc_ms
  · exact arcDrop_externFnBodySound (.adt (mutexSpec .int)) rfl hadt_arc harc_ms
  · exact arcTryUnwrap_externFnBodySound (.adt (mutexSpec .int)) (by decide) rfl hadt_arc harc_ms
  · exact spawnJoinable_sound (GF := GF) (arcDemoMSpecs (GF := GF) amjLinkedProg.fnEnv)
      (cbName := "amj_worker") (cb_sig := amjWorkerDecl.sig) (cb_locals := wfd.locals)
      (cb_retVar := wfd.retVar) (cb_body := wfd.body)
      rfl (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide) hadt_jh
      (hasSpawnMagicSpecs_arcDemo amjLinkedProg.fnEnv)
  · exact join_sound (GF := GF) (arcDemoMSpecs (GF := GF) amjLinkedProg.fnEnv) rfl (by decide) hadt_jh
      (hasJoinMagicSpecs_arcDemo amjLinkedProg.fnEnv)

theorem arc_mutex_joinable_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "arc_mutex_joinable_main" [])
      (initPLProgRtState amjLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 130)]) := by
  let hAD : Nonempty (ArcDemoGpreS ArcDemoS) := ⟨instArcDemoGpreS_ArcDemoS⟩
  let instAD : ArcDemoGpreS ArcDemoS := chosenArcDemoGpreS ArcDemoS hAD
  letI : ArcDemoGpreS ArcDemoS := instAD
  refine pl_adequate_lit_of_linkedProg_wp_gen'
    (GF := ArcDemoS) (lp := amjLinkedProg) (sig := amjMainDecl.sig) (l := .int 130)
    (by decide)
    (fun ef hef => by
      extern_mem_cases
      · exact mutexNewExtern_wf .int
      · exact mutexIntoInnerExtern_wf .int
      · exact mutexWithLockExtern_wf .int .int .int "bump_locked" "mutex_with_lock_bump" _
          List.not_mem_nil List.nodup_nil
      · exact arcNew_wellFormed (.adt (mutexSpec .int)) "arc_new_am"
      · exact arcClone_wellFormed (.adt (mutexSpec .int)) "arc_clone_am"
      · exact arcDeref_wellFormed (.adt (mutexSpec .int)) rfl "arc_deref_am"
      · exact arcDrop_wellFormed (.adt (mutexSpec .int)) "arc_drop_am"
      · exact arcTryUnwrap_wellFormed (.adt (mutexSpec .int)) "arc_try_unwrap_am"
      · exact spawnJoinableExtern_wf "amj_worker" arcMutexIntTy .unit "spawn_joinable_amj_worker"
      · exact joinExtern_wf .unit "join_unit")
    (fun fd hfd => by
      extern_mem_cases
      · exact ⟨_, rfl, amj_bump_locked_borrowChecksSem⟩
      · exact ⟨_, rfl, amj_worker_borrowChecksSem⟩
      · exact ⟨_, rfl, amj_unwrap_read_inr_borrowChecksSem⟩
      · exact ⟨_, rfl, amj_unwrap_read_borrowChecksSem⟩
      · exact ⟨_, rfl, amj_bump_join_unwrap_borrowChecksSem⟩
      · exact ⟨_, rfl, amj_main_borrowChecksSem⟩)
    (fun {inst} => @arcDemoMSpecs .hasLC ArcDemoS (linkedProgGS amjLinkedProg) instAD amjLinkedProg.fnEnv)
    (fun {inst} => @amj_externs_sound ArcDemoS inst instAD (dynArcDemoAdtEnv_eq hAD))
    rfl rfl (by decide)
    (f_sem := amjMainSem) rfl
    (fun {inst} γt => by
      letI : LLBC.Iris.LLBCGS .hasLC ArcDemoS := linkedProgGS amjLinkedProg
      exact wp_amj_main amjLinkedProg.fnEnv γt rfl)

end Demo1

/-! ### Demo 2: `Arc<Mutex<Int>>` + Detached `thread::spawn` (`arc_mutex_detached_adequate`) -/

section Demo2

def amdEnv : TypedVar := Var.of "env" arcMutexIntTy
def amdR : TypedVar := Var.of "r" (.ref 0 arcMutexIntTy)
def amdRm : TypedVar := Var.of "rm" (.ref 0 (.adt (mutexSpec .int)))
def amdBump : TypedVar := Var.of "b" .int
def amdDu : TypedVar := Var.of "du" .unit
def amdRetU : TypedVar := Var.of "ret" .unit
def amdM0 : TypedVar := Var.of "m0" (.adt (mutexSpec .int))
def amdA : TypedVar := Var.of "a" arcMutexIntTy
def amdR0 : TypedVar := Var.of "r0" (.ref 0 arcMutexIntTy)
def amdAcl : TypedVar := Var.of "acl" arcMutexIntTy
def amdSd : TypedVar := Var.of "sd" .unit

/-- Detached worker for Demo 2: takes owned `Arc<Mutex<Int>>`, bumps `+5`, calls `arc_drop`. -/
def amdWorkerDecl : LLBC.FunDecl :=
  { name := "amd_worker"
    regions := []
    params := [amdEnv.decl]
    locals := [amdR.decl, amdRm.decl, amdBump.decl, amdDu.decl]
    retVar := amdRetU
    retTy := .unit
    body := seq [
      amdR.assign_to (amdEnv.borrowed Shr),
      call amdRm "arc_deref_am" [amdR.moved],
      call amdBump "mutex_with_lock_bump" [amdRm.moved, i 5],
      call amdDu "arc_drop_am" [amdEnv.moved],
      amdRetU.assign_to u,
      ret
    ] }

/-- Main-thread tail for Demo 2: takes owned `Arc<Mutex<Int>>`, bumps `+20`, calls `arc_drop`. -/
def amdMainBumpDropDecl : LLBC.FunDecl :=
  { name := "amd_main_bump_drop"
    regions := []
    params := [amdEnv.decl]
    locals := [amdR.decl, amdRm.decl, amdBump.decl, amdDu.decl]
    retVar := amdRetU
    retTy := .unit
    body := seq [
      amdR.assign_to (amdEnv.borrowed Shr),
      call amdRm "arc_deref_am" [amdR.moved],
      call amdBump "mutex_with_lock_bump" [amdRm.moved, i 20],
      call amdDu "arc_drop_am" [amdEnv.moved],
      amdRetU.assign_to u,
      ret
    ] }

/-- Main program for Demo 2 (`arc_mutex_detached_main() -> ()`):
    creates `Arc::new(Mutex::new(10))`, spawns detached worker (`+5` + `arc_drop`),
    and runs `+20` + `arc_drop` on the main thread. -/
def amdMainDecl : LLBC.FunDecl :=
  { name := "arc_mutex_detached_main"
    regions := []
    params := []
    locals := [amdM0.decl, amdA.decl, amdR0.decl, amdAcl.decl, amdSd.decl]
    retVar := amdRetU
    retTy := .unit
    body := seq [
      call amdM0 "mutex_new" [i 10],
      call amdA "arc_new_am" [amdM0.moved],
      amdR0.assign_to (amdA.borrowed Shr),
      call amdAcl "arc_clone_am" [amdR0.moved],
      call amdSd "spawn_detached_amd_worker" [amdAcl.moved],
      call amdRetU "amd_main_bump_drop" [amdA.moved],
      ret
    ] }

def spawnAmdWorkerExtern : ExternFun SpecE :=
  spawnDetachedExtern "amd_worker" arcMutexIntTy "spawn_detached_amd_worker"

def amdExternFuns : List (ExternFun SpecE) :=
  [ mutexNewIntExtern, mutexWithLockBumpAmExtern,
    arcNewAmExtern, arcCloneAmExtern, arcDerefAmExtern, arcDropAmExtern,
    spawnAmdWorkerExtern ]

def amdSymProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg [bumpLockedDecl, amdWorkerDecl, amdMainBumpDropDecl, amdMainDecl] ++
    amdExternFuns.map (fun ef => ef.sig.toSymbolicStub)

noncomputable def amdExternFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [ ("mutex_new", mutexNewIntExtern.fSem),
      ("mutex_with_lock_bump", mutexWithLockBumpAmExtern.fSem),
      ("arc_new_am", arcNewAmExtern.fSem),
      ("arc_clone_am", arcCloneAmExtern.fSem),
      ("arc_deref_am", arcDerefAmExtern.fSem),
      ("arc_drop_am", arcDropAmExtern.fSem),
      ("spawn_detached_amd_worker", spawnAmdWorkerExtern.fSem) ]
    fun _ => none

theorem amdWorkerSem_isSome :
    (LLBCSharp.synthesizeFunSemWithCertITree? [] [] (fun _ _ => none) amdSymProg
      amdExternFnEnv (LLBCSharp.toSymbolicFunDecl amdWorkerDecl) 200).isSome = Bool.true := by
  rfl

noncomputable def amdWorkerSem : LLBCSharp.FnSem SpecE :=
  (LLBCSharp.synthesizeFunSemWithCertITree? [] [] (fun _ _ => none) amdSymProg
    amdExternFnEnv (LLBCSharp.toSymbolicFunDecl amdWorkerDecl) 200).get
    amdWorkerSem_isSome

theorem amdMainBumpDropSem_isSome :
    (LLBCSharp.synthesizeFunSemWithCertITree? [] [] (fun _ _ => none) amdSymProg
      amdExternFnEnv (LLBCSharp.toSymbolicFunDecl amdMainBumpDropDecl) 200).isSome = Bool.true := by
  rfl

noncomputable def amdMainBumpDropSem : LLBCSharp.FnSem SpecE :=
  (LLBCSharp.synthesizeFunSemWithCertITree? [] [] (fun _ _ => none) amdSymProg
    amdExternFnEnv (LLBCSharp.toSymbolicFunDecl amdMainBumpDropDecl) 200).get
    amdMainBumpDropSem_isSome

theorem amdMainSem_isSome :
    (LLBCSharp.synthesizeFunSemWithCertITree? [] [] (fun _ _ => none) amdSymProg
      (LLBCSharp.buildFnEnv [("amd_main_bump_drop", amdMainBumpDropSem)] amdExternFnEnv)
      (LLBCSharp.toSymbolicFunDecl amdMainDecl) 200).isSome = Bool.true := by
  rfl

noncomputable def amdMainSem : LLBCSharp.FnSem SpecE :=
  (LLBCSharp.synthesizeFunSemWithCertITree? [] [] (fun _ _ => none) amdSymProg
    (LLBCSharp.buildFnEnv [("amd_main_bump_drop", amdMainBumpDropSem)] amdExternFnEnv)
    (LLBCSharp.toSymbolicFunDecl amdMainDecl) 200).get
    amdMainSem_isSome

noncomputable def amdLinkedProg : LinkedProg SpecE :=
  { externFuns := amdExternFuns
    safeFuns := [bumpLockedDecl, amdWorkerDecl, amdMainBumpDropDecl, amdMainDecl]
    safeFnEnv := LLBCSharp.buildFnEnv
      [ ("bump_locked", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bumpLockedDecl) bump_locked),
        ("amd_worker", amdWorkerSem),
        ("amd_main_bump_drop", amdMainBumpDropSem),
        ("arc_mutex_detached_main", amdMainSem) ]
      fun _ => none
    adtEnv := fun {_ _ _} => dynArcDemoAdtEnv
    adtEnv_wf := fun {_ _ _} => dynArcDemoAdtEnv_wf }

private theorem amd_bump_locked_borrowChecksSem :
    LLBCSharp.BorrowChecksSem amdLinkedProg.toSymbolicProg amdLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl bumpLockedDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bumpLockedDecl) bump_locked) :=
  borrowChecksSem_congr_prog_noCalls (by decide) (by decide) bump_locked_borrow_checks.to_borrowChecksSem

private theorem amd_worker_borrowChecksSem :
    LLBCSharp.BorrowChecksSem amdLinkedProg.toSymbolicProg amdLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl amdWorkerDecl) amdWorkerSem := by
  refine LLBCSharp.BorrowChecksSem.congr_fnEnv (fun fn hc => ?_)
    (LLBCSharp.borrowChecksSem_of_synthesizeFunSemWithCertITree?
      (Option.some_get amdWorkerSem_isSome).symm)
  have hfn := LLBCSharp.Stmt.callsFun?_mem_calledFuns _ fn hc
  have hall : ∀ x ∈ (LLBCSharp.toSymbolicFunDecl amdWorkerDecl).body.calledFuns,
      x = "arc_deref_am" ∨ x = "mutex_with_lock_bump" ∨ x = "arc_drop_am" := by decide
  rcases hall fn hfn with rfl | rfl | rfl <;> rfl

private theorem amd_main_bump_drop_borrowChecksSem :
    LLBCSharp.BorrowChecksSem amdLinkedProg.toSymbolicProg amdLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl amdMainBumpDropDecl) amdMainBumpDropSem := by
  refine LLBCSharp.BorrowChecksSem.congr_fnEnv (fun fn hc => ?_)
    (LLBCSharp.borrowChecksSem_of_synthesizeFunSemWithCertITree?
      (Option.some_get amdMainBumpDropSem_isSome).symm)
  have hfn := LLBCSharp.Stmt.callsFun?_mem_calledFuns _ fn hc
  have hall : ∀ x ∈ (LLBCSharp.toSymbolicFunDecl amdMainBumpDropDecl).body.calledFuns,
      x = "arc_deref_am" ∨ x = "mutex_with_lock_bump" ∨ x = "arc_drop_am" := by decide
  rcases hall fn hfn with rfl | rfl | rfl <;> rfl

private theorem amd_main_borrowChecksSem :
    LLBCSharp.BorrowChecksSem amdLinkedProg.toSymbolicProg amdLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl amdMainDecl) amdMainSem := by
  refine LLBCSharp.BorrowChecksSem.congr_fnEnv (fun fn hc => ?_)
    (LLBCSharp.borrowChecksSem_of_synthesizeFunSemWithCertITree?
      (Option.some_get amdMainSem_isSome).symm)
  have hfn := LLBCSharp.Stmt.callsFun?_mem_calledFuns _ fn hc
  have hall : ∀ x ∈ (LLBCSharp.toSymbolicFunDecl amdMainDecl).body.calledFuns,
      x = "mutex_new" ∨ x = "arc_new_am" ∨ x = "arc_clone_am" ∨
      x = "spawn_detached_amd_worker" ∨ x = "amd_main_bump_drop" := by
    decide
  rcases hall fn hfn with rfl | rfl | rfl | rfl | rfl <;> rfl

private def amdMutexPred {GF : BundledGFunctors} : LLBC.DataVal → IProp GF :=
  fun hv => iprop(∃ v : Int, ⌜hv = .lit (.int v)⌝)

private theorem amdMutexPred_timeless {GF : BundledGFunctors} :
    ∀ hv, BI.Timeless (amdMutexPred (GF := GF) hv) := by
  intro hv; unfold amdMutexPred; infer_instance

private theorem amdTrue_timeless {GF : BundledGFunctors} :
    BI.Timeless (iprop(True) : IProp GF) := by
  infer_instance

private theorem spawnAmdWorkerExtern_sig :
    spawnAmdWorkerExtern.sig = spawnDetachedSig "amd_worker" arcMutexIntTy "spawn_detached_amd_worker" :=
  rfl

private theorem amdMain_params : (LLBCSharp.toSymbolicFunDecl amdMainDecl).params = [] := rfl
private theorem amdMain_regions : (LLBCSharp.toSymbolicFunDecl amdMainDecl).regions = [] := rfl
private theorem amdMain_retVar : (LLBCSharp.toSymbolicFunDecl amdMainDecl).retVar = amdRetU := rfl
private theorem amdMain_retTy : (LLBCSharp.toSymbolicFunDecl amdMainDecl).retTy = .unit := rfl
private theorem amdMain_hasMut : (LLBCSharp.toSymbolicFunDecl amdMainDecl).hasNonStaticMutSignature = Bool.false := rfl
private theorem amdMain_d_params : amdMainDecl.params = [] := rfl
private theorem amdMain_d_regions : amdMainDecl.regions = [] := rfl
private theorem amdMain_d_retVar : amdMainDecl.retVar = amdRetU := rfl
private theorem amdMain_d_retTy : amdMainDecl.retTy = .unit := rfl
private theorem amdWorker_params :
    (LLBCSharp.toSymbolicFunDecl amdWorkerDecl).params =
      [("env", LLBCSharp.toSymbolicTy arcMutexIntTy)] := rfl
private theorem amdWorker_regions : (LLBCSharp.toSymbolicFunDecl amdWorkerDecl).regions = [] := rfl
private theorem amdWorker_retVar : (LLBCSharp.toSymbolicFunDecl amdWorkerDecl).retVar = amdRetU := rfl
private theorem amdWorker_retTy : (LLBCSharp.toSymbolicFunDecl amdWorkerDecl).retTy = .unit := rfl
private theorem amdWorker_hasMut : (LLBCSharp.toSymbolicFunDecl amdWorkerDecl).hasNonStaticMutSignature = Bool.false := rfl
private theorem amdWorker_d_params : amdWorkerDecl.params = [("env", arcMutexIntTy)] := rfl
private theorem amdWorker_d_regions : amdWorkerDecl.regions = [] := rfl
private theorem amdWorker_d_retVar : amdWorkerDecl.retVar = amdRetU := rfl
private theorem amdWorker_d_retTy : amdWorkerDecl.retTy = .unit := rfl
private theorem amdMainBumpDrop_params :
    (LLBCSharp.toSymbolicFunDecl amdMainBumpDropDecl).params =
      [("env", LLBCSharp.toSymbolicTy arcMutexIntTy)] := rfl
private theorem amdMainBumpDrop_regions : (LLBCSharp.toSymbolicFunDecl amdMainBumpDropDecl).regions = [] := rfl
private theorem amdMainBumpDrop_retVar : (LLBCSharp.toSymbolicFunDecl amdMainBumpDropDecl).retVar = amdRetU := rfl
private theorem amdMainBumpDrop_retTy : (LLBCSharp.toSymbolicFunDecl amdMainBumpDropDecl).retTy = .unit := rfl
private theorem amdMainBumpDrop_hasMut :
    (LLBCSharp.toSymbolicFunDecl amdMainBumpDropDecl).hasNonStaticMutSignature = Bool.false := rfl
private theorem amdMainBumpDrop_d_params : amdMainBumpDropDecl.params = [("env", arcMutexIntTy)] := rfl
private theorem amdMainBumpDrop_d_regions : amdMainBumpDropDecl.regions = [] := rfl
private theorem amdMainBumpDrop_d_retVar : amdMainBumpDropDecl.retVar = amdRetU := rfl
private theorem amdMainBumpDrop_d_retTy : amdMainBumpDropDecl.retTy = .unit := rfl

local macro "amd_prep_conv" : conv =>
  `(conv|
    (dsimp only [amdWorkerDecl, amdMainBumpDropDecl, amdMainDecl,
       amdEnv, amdR, amdRm, amdBump, amdDu, amdRetU,
       amdM0, amdA, amdR0, amdAcl, amdSd, arcMutexIntTy,
       List.range', List.zip, List.map, List.flatMap, List.foldl, List.foldr];
     simp only [mutexNewIntExtern_sig, mutexWithLockBumpAmExtern_sig,
       arcNewAmExtern_sig, arcCloneAmExtern_sig, arcDerefAmExtern_sig, arcDropAmExtern_sig,
       spawnAmdWorkerExtern_sig,
       arcNewSigOf, arcCloneSigOf, arcDerefSigOf, arcDropSigOf,
       mutexNewSig, mutexWithLockSig, spawnDetachedSig,
       LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasNonStaticMutSignature, LLBCSharp.Ty.hasNonStaticMutBorrows,
       LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows,
       LLBCSharp.toSymbolicTy, LLBCSharp.toSymbolicFunDecl, LLBCSharp.toSymbolicVarTy,
       LLBCSharp.identKey,
       LLBCSharp.FunDecl.initSymState_abs, LLBCSharp.FunDecl.initAbs, LLBCSharp.FunDecl.extLoanCount,
       LLBCSharp.mkStaticOutAbs, LLBCSharp.FunDecl.outParamAbs, LLBCSharp.FunDecl.extAbs, LLBCSharp.projOutputListAbs,
       LLBCSharp.FunDecl.extSymCount, LLBCSharp.initExternSymCountList, LLBCSharp.Ty.initExternSymCount,
       LLBCSharp.FunDecl.paramTys, LLBCSharp.Ty.isSymProjHead, LLBCSharp.Ty.projLoanCount, LLBCSharp.Ty.projSymCount,
       LLBCSharp.initSymWrapITree, LLBCSharp.runCallOkBranch, LLBCSharp.bindCallBacksFor, LLBCSharp.bindStaticCallBacks,
       LLBCSharp.bindCallBacksNestedAux, LLBCSharp.RegionAbs.isStatic, LLBCSharp.staticRegion,
       LLBCSharp.FunDecl.nestedInnerRegions, LLBCSharp.isNestedInnerRegion,
       LLBCSharp.outerRegionsOfInner, LLBCSharp.Ty.collectNestedOuterRegions,
       LLBCSharp.bindCallBacks, LLBCSharp.bindDefaultCallBacks, LLBCSharp.bindValSymsValITree,
       LLBCSharp.lookupBacksITree, LLBCSharp.normalizeFinalBacks, LLBCSharp.normalizeBackIn,
       LLBCSharp.applyReorgEndAbsITree, LLBCSharp.bindEndAbsPairs,
       LLBCSharp.applyReorgEndShrLoanITree, LLBCSharp.applyReorgEndMutITree,
       LLBCSharp.projOutputAbs, LLBCSharp.Val.flattenProjInput, LLBCSharp.projInputsMap,
       LLBCSharp.Val.true,
       LLBCSharp.Val.expandShrLoans_lit, LLBCSharp.Val.expandShrLoans_rawPtr,
       LLBCSharp.Val.expandShrLoans_left, LLBCSharp.Val.expandShrLoans_right,
       LLBCSharp.Val.expandShrLoans_pair, LLBCSharp.Val.expandShrLoans_bot,
       LLBCSharp.Val.expandShrLoans_loanMut, LLBCSharp.Val.expandShrLoans_borrowMut,
       LLBCSharp.Val.expandShrLoans_loanShr, LLBCSharp.Val.expandShrLoans_borrowRes,
       LLBCSharp.Val.expandShrLoans_sym, LLBCSharp.Val.expandShrLoans_symB,
       LLBCSharp.Val.expandShrLoans_ignored, LLBCSharp.Val.expandShrLoans_mkSym,
       LLBCSharp.Val.expandShrLoans_borrowShr,
       LLBCSharp.withStateIf, LLBCSharp.projStateIfNeeded, LLBCSharp.Ty.hasUnfoldableRef,
       LLBCSharp.Val.isBot,
       LLBCSharp.Val.substSym, LLBCSharp.RegionAbs.substSym,
       LLBCSharp.SemEnv.getVar_setVar, LLBCSharp.SemEnv.getVar_setBack,
       LLBCSharp.SemEnv.getBack_setBack, LLBCSharp.SemEnv.getBack_setVar,
       LLBCSharp.VarKey.prog.injEq, LLBCSharp.VarKey.sym.injEq, LLBCSharp.VarKey.anon.injEq,
       LeanDev.ITree.bind_ret, ITree_bind_pure, LeanDev.ITree.bind_later, LeanDev.ITree.bind_vis,
       LeanDev.ITree.bind_ret_right, LeanDev.ITree.bind_assoc,
       Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false,
       Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true,
       Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, Nat.reduceBEq,
       List.nil_append, List.cons_append, List.append_nil, List.beq, List.isEmpty,
       List.filter, List.flatMap, List.eraseDups, List.append, List.find?, Option.any, bne, BEq.beq,
       List.range', List.foldl, List.foldr, List.map, List.zip, List.zipWith, List.any, ↓reduceIte]))

local macro "amd_step_conv" : conv =>
  `(conv|
    ((try dsimp only [amdWorkerDecl, amdMainBumpDropDecl, amdMainDecl,
       amdEnv, amdR, amdRm, amdBump, amdDu, amdRetU,
       amdM0, amdA, amdR0, amdAcl, amdSd, arcMutexIntTy,
       List.range', List.zip, List.map, List.flatMap]);
     (try simp only [amdMain_params, amdMain_regions, amdMain_retVar, amdMain_retTy, amdMain_hasMut,
       amdMain_d_params, amdMain_d_regions, amdMain_d_retVar, amdMain_d_retTy,
       amdWorker_params, amdWorker_regions, amdWorker_retVar, amdWorker_retTy, amdWorker_hasMut,
       amdWorker_d_params, amdWorker_d_regions, amdWorker_d_retVar, amdWorker_d_retTy,
       amdMainBumpDrop_params, amdMainBumpDrop_regions, amdMainBumpDrop_retVar,
       amdMainBumpDrop_retTy, amdMainBumpDrop_hasMut,
       amdMainBumpDrop_d_params, amdMainBumpDrop_d_regions, amdMainBumpDrop_d_retVar, amdMainBumpDrop_d_retTy,
       Var.of, TypedVar.name,
       mutexNewIntExtern_sig, mutexWithLockBumpAmExtern_sig,
       arcNewAmExtern_sig, arcCloneAmExtern_sig, arcDerefAmExtern_sig, arcDropAmExtern_sig,
       spawnAmdWorkerExtern_sig,
       arcNewSigOf, arcCloneSigOf, arcDerefSigOf, arcDropSigOf,
       mutexNewSig, mutexWithLockSig, spawnDetachedSig,
       LLBC.FunSig.toSymbolicStub_name, LLBC.FunSig.toSymbolicStub_regions,
       LLBC.FunSig.toSymbolicStub_params, LLBC.FunSig.toSymbolicStub_retTy,
       LLBC.FunSig.toSymbolicStub_emitBack]);
     (try llbc_conv_simp)))

local macro "amd_conv_simp" : conv =>
  `(conv| amd_step_conv)

local macro "amd_step_wp_conv" : tactic =>
  `(tactic| (first | (conv => arg 2; arg 4; amd_step_conv) | (conv => arg 1; arg 4; amd_step_conv)))

local macro "amd_step_wp_lhs_conv" : tactic =>
  `(tactic| (first | (conv => arg 2; arg 4; arg 1; amd_step_conv) | (conv => arg 1; arg 4; arg 1; amd_step_conv)))

local macro "amd_dsimp_wp" : tactic =>
  `(tactic|
    (first
      | (conv => arg 2; arg 4; dsimp +zetaDelta only)
      | (conv => arg 1; arg 4; dsimp +zetaDelta only)))

local macro "amd_advance" : tactic =>
  `(tactic|
    (repeat (first
       | (amj_guard_is_wp; (first | rw [wp_eq_wpWith] | rw [wpWithAbort_false_eq_wpWith]))
       | (amj_guard_post_reorg; amj_progress (first | (conv => arg 2; arg 4; amj_reduce_post_reorg) | (conv => arg 1; arg 4; amj_reduce_post_reorg)))
       | (amj_guard_beta_let; amj_progress amd_dsimp_wp)
       | (aa_guard_bind_not_later;
          (first
            | rw [LeanDev.ITree.bind_ret]
            | rw [ITree_bind_pure]
            | (iapply wpWith_bind_abs; iintro %k_adv %hk_adv;
               amd_step_wp_lhs_conv;
               (first | rw [LeanDev.ITree.bind_ret] | rw [ITree_bind_pure]);
               (try amd_dsimp_wp); (try simp only [hk_adv]); (try clear hk_adv k_adv))))
       | (amj_guard_head LLBCSharp.bindValSymsValITree;
          (first
            | iapply wpWith_bindValSymsVal_sym
            | (iapply wpWith_bindValSymsVal_abs; iintro %k_adv %hk_adv;
               amd_step_wp_conv; (try simp only [hk_adv]); (try clear hk_adv k_adv))))
       | (amj_guard_head LLBCSharp.applyAssignITree;
          iapply wpWith_applyAssign_abs; iintro %k_adv %hk_adv;
          amd_step_wp_conv; (try simp only [hk_adv]); (try clear hk_adv k_adv))
       | (amj_guard_head ite;
          amj_progress
            (first
              | (conv => arg 2; arg 4; mc_reduce_ite)
              | (conv => arg 1; arg 4; mc_reduce_ite)))
       | (aa_guard_ite_tree; (first | iapply (wpWith_if_pos (by decide)) | iapply (wpWith_if_neg (by decide))))
       | (amj_guard_head ITree.ret; iapply wpWith_ret_wp)
       | (amj_guard_head Pure.pure; iapply wpWith_pure_wp)
       | (amj_guard_head LLBCSharp.translatePlaceITree; amj_progress amd_step_wp_conv)
       | (amj_guard_head LLBCSharp.translatePlaceUpdateITree; amj_progress amd_step_wp_conv)
       | (amj_guard_head LLBCSharp.applyReorgEndShrLoanITree; iapply wpWith_endShrLoan_wp)
       | (amj_guard_head LLBCSharp.applyReorgEndAbsITree;
          amj_progress
            (first
              | (iapply wpWith_endAbs_ret_nil; isplitl []; next => ipureintro; rfl)
              | (iapply wpWith_endAbs_abs; iintro %k_adv %hk_adv;
                 (first | (conv => arg 2; arg 4; dsimp only [unfoldEndAbsBody]; amd_step_conv)
                        | (conv => arg 1; arg 4; dsimp only [unfoldEndAbsBody]; amd_step_conv));
                 (try (first | (conv => arg 2; arg 4; dsimp +zetaDelta only [LLBCSharp.applyProjLinksITree, LLBCSharp.bindEndAbsPairs])
                             | (conv => arg 1; arg 4; dsimp +zetaDelta only [LLBCSharp.applyProjLinksITree, LLBCSharp.bindEndAbsPairs])));
                 (try simp only [hk_adv]); (try clear hk_adv k_adv))))
       | (amj_guard_head LLBCSharp.applyReorgEndMutITree; amj_progress amd_step_wp_conv)
       | (amj_guard_head LLBCSharp.lookupBacksITree; amj_progress amd_step_wp_conv)
       | (amj_guard_head LLBCSharp.normalizeFinalBacks; amj_progress amd_step_wp_conv)
       | (amj_guard_head LLBCSharp.finalContITree; amj_progress amd_step_wp_conv)
       | (amj_guard_match; amj_progress amd_step_wp_conv))
     (try (amj_guard_head LLBCSharp.applyCallSymbolicITree;
           iapply wpWith_applyCall_abs; iintro %k_adv %hk_adv;
           amd_step_wp_conv; (try simp only [hk_adv]); (try clear hk_adv k_adv)))))

private theorem wp_amd_bump {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (mid : Nat) (γ_u : GName) (q_u : Qp) (delta : Int) :
    □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u
        (scopeMutexBody mid (amdMutexPred (GF := GF)) iprop(True)) -∗
      CancelableInvariant.own γ_u q_u -∗
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (mutexWithLockBumpAmExtern.fSem [.adt "Mutex" (.nat mid), .lit (.int delta)])
        (fun res => iprop(∃ v_out : Int, ⌜res = .inl (.lit (.int v_out), [])⌝ ∗
          CancelableInvariant.own γ_u q_u)) := by
  iintro #Hcinv Ho_u
  have hwf :
      (mutexWithLockBumpAmExtern.fSem [.adt "Mutex" (.nat mid), .lit (.int delta)]) =
        ITree.bind
          (SpecE.call "mutex" "acquire" [.adt "Mutex" (.nat mid)] (.data .int))
          fun v_got =>
            ITree.bind (bump_locked (v_got, delta)) fun r =>
              ITree.bind (r.2 ()) fun v' =>
                ITree.bind
                  (SpecE.call "mutex" "release"
                    [.adt "Mutex" (.nat mid), .lit (.int v')]
                    (.data .unit))
                  fun _ => .ret (.inl (.lit (.int r.1), [])) := by
    dsimp only [mutexWithLockBumpAmExtern, mutexWithLockExtern, ExternFun.ofFnLean,
      LLBCSharp.wrapFnToSem, mutexWithLockSig, LLBC.FunSig.toSymbolicStub]
    rfl
  rw [hwf]
  (first | rw [wp_eq_wpWith] | rw [wpWithAbort_false_eq_wpWith])
  erw [LeanDev.ITree.Iris.wpWith_bind_eq]
  wp_apply (wp_arc_mutex_acquire_scope fnEnv γt mid γ_u q_u
      (amdMutexPred (GF := GF)) iprop(True) (amdMutexPred (GF := GF))
      amdMutexPred_timeless amdTrue_timeless .int) $$ Hcinv Ho_u []
  · iintro %hv HP
    imodintro
    isplitl []; · ipureintro; trivial
    · iexact HP
  iintro %v_got ⟨Ho_u, %hv_got, %heq_got, HR⟩
  iunfold amdMutexPred at HR
  icases HR with ⟨%sum, %hsum⟩
  have hv_eq : v_got = sum := by
    have h1 : DataVal.lit (.int v_got) = DataVal.lit (.int sum) := heq_got.trans hsum
    injection h1 with h2; injection h2
  subst hv_eq
  wp_bind
  wp_apply (wp_arc_mutex_release_scope fnEnv γt mid γ_u q_u
      (amdMutexPred (GF := GF)) iprop(True) iprop(True) iprop(True)
      amdMutexPred_timeless amdTrue_timeless
      (.lit (.int (v_got + delta)))) $$ Hcinv Ho_u [] []
  · ipureintro; trivial
  · iintro - -
    imodintro
    isplitl []
    · iunfold amdMutexPred; iexists (v_got + delta); ipureintro; rfl
    · ipureintro; trivial
  iintro %_ ⟨Ho_u', -⟩
  rw [LeanDev.ITree.Iris.wpWith_ret]
  imodintro
  iexists (v_got + delta)
  isplit; · ipureintro; rfl
  iexact Ho_u'

private theorem wp_amd_worker {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (arcid cid mid : Nat) (γ_u : GName) :
    ArcCtx (.adt (mutexSpec .int)) arcid (.adt "Mutex" (.nat mid)) -∗
      □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u
          (scopeMutexBody mid (amdMutexPred (GF := GF)) iprop(True)) -∗
      CancelableInvariant.own γ_u (1 : Qp).half -∗
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (amdWorkerSem [.adt "Arc" (.prod (.nat arcid) (.nat cid))])
        (fun res => iprop(⌜res = .inl (.unit, [])⌝)) := by
  iintro #Harc #Hcinv Ho_u
  (first | rw [wp_eq_wpWith] | rw [wpWithAbort_false_eq_wpWith])
  erw [LeanDev.ITree.Iris.wpWith_bind_eq]
  conv => arg 2; arg 4; amd_conv_simp
  amd_advance
  try rw [show amdExternFnEnv "arc_deref_am" = some arcDerefAmExtern.fSem from rfl]
  try dsimp only
  (try wp_step_later); wp_bind; (try wp_step_later)
  wp_apply_wand (wp_arc_deref_extern fnEnv γt (.adt (mutexSpec .int)) rfl "arc_deref_am"
      (arcid, cid) (.adt "Mutex" (.nat mid)) (.adt rfl (.nat mid))) $$ Harc
  iintro %r_d %hres
  subst hres
  dsimp only
  itree_steps
  amd_advance
  try rw [show amdExternFnEnv "mutex_with_lock_bump" = some mutexWithLockBumpAmExtern.fSem from rfl]
  itree_steps
  wp_bind
  wp_apply (wp_amd_bump fnEnv γt mid γ_u (1 : Qp).half 5) $$ Hcinv Ho_u
  iintro %res ⟨%v_out, %hres_eq, Ho_u⟩
  subst hres_eq
  itree_steps
  amd_advance
  try rw [show amdExternFnEnv "arc_drop_am" = some arcDropAmExtern.fSem from rfl]
  try dsimp only
  (try wp_step_later); wp_bind; (try wp_step_later)
  wp_apply_wand (wp_arc_drop_extern fnEnv γt (.adt (mutexSpec .int)) "arc_drop_am"
      (arcid, cid) (.adt "Mutex" (.nat mid)) (.adt rfl (.nat mid))) $$ Harc
  iintro %r_dr %h_dr
  subst h_dr
  try dsimp only
  itree_steps
  amd_advance
  try itree_steps
  try imodintro
  try (ipureintro; simp)
  try itrivial

private theorem wp_amd_main_bump_drop {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (arcid cid mid : Nat) (γ_u : GName) :
    ArcCtx (.adt (mutexSpec .int)) arcid (.adt "Mutex" (.nat mid)) -∗
      □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u
          (scopeMutexBody mid (amdMutexPred (GF := GF)) iprop(True)) -∗
      CancelableInvariant.own γ_u (1 : Qp).half -∗
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (amdMainBumpDropSem [.adt "Arc" (.prod (.nat arcid) (.nat cid))])
        (fun res => iprop(⌜res = .inl (.unit, [])⌝)) := by
  iintro #Harc #Hcinv Ho_u
  (first | rw [wp_eq_wpWith] | rw [wpWithAbort_false_eq_wpWith])
  erw [LeanDev.ITree.Iris.wpWith_bind_eq]
  conv => arg 2; arg 4; amd_conv_simp
  amd_advance
  try rw [show amdExternFnEnv "arc_deref_am" = some arcDerefAmExtern.fSem from rfl]
  try dsimp only
  (try wp_step_later); wp_bind; (try wp_step_later)
  wp_apply_wand (wp_arc_deref_extern fnEnv γt (.adt (mutexSpec .int)) rfl "arc_deref_am"
      (arcid, cid) (.adt "Mutex" (.nat mid)) (.adt rfl (.nat mid))) $$ Harc
  iintro %r_d %hres
  subst hres
  dsimp only
  itree_steps
  amd_advance
  try rw [show amdExternFnEnv "mutex_with_lock_bump" = some mutexWithLockBumpAmExtern.fSem from rfl]
  itree_steps
  wp_bind
  wp_apply (wp_amd_bump fnEnv γt mid γ_u (1 : Qp).half 20) $$ Hcinv Ho_u
  iintro %res ⟨%v_out, %hres_eq, Ho_u⟩
  subst hres_eq
  itree_steps
  amd_advance
  try rw [show amdExternFnEnv "arc_drop_am" = some arcDropAmExtern.fSem from rfl]
  try dsimp only
  (try wp_step_later); wp_bind; (try wp_step_later)
  wp_apply_wand (wp_arc_drop_extern fnEnv γt (.adt (mutexSpec .int)) "arc_drop_am"
      (arcid, cid) (.adt "Mutex" (.nat mid)) (.adt rfl (.nat mid))) $$ Harc
  iintro %r_dr %h_dr
  subst h_dr
  try dsimp only
  itree_steps
  amd_advance
  try itree_steps
  try imodintro
  try (ipureintro; simp)
  try itrivial

private theorem wpWith_mono_panic {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect.{0}} {MSpecs : MagicSpecs GF E} {M : CoPset} {R : Type}
    (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF)
    (Φ_p₁ Φ_p₂ : IProp GF) (hp : ⊢@{IProp GF} Φ_p₁ -∗ Φ_p₂) :
    wpWith MSpecs M Φ_p₁ t Φ ⊢ wpWith MSpecs M Φ_p₂ t Φ := by
  iintro Ht
  iapply (LeanDev.ITree.Iris.wpWith_coind (MSpecs := MSpecs) (M := M)
    (Φ_panic := Φ_p₂) (Φ := Φ) (fun w => wpWith MSpecs M Φ_p₁ w Φ)) $$ [] %t Ht
  iintro !> %t' Ht
  cases hu : t'.unfold with
  | ret r =>
    have ht' : t' = ITree.ret r := by rw [← ITree.fold_unfold t', hu, LeanDev.ITree.fold_ret]
    subst ht'; dsimp only [LeanDev.ITree.Iris.wpPre]; rw [LeanDev.ITree.unfold_ret]
    irevert Ht; rw [LeanDev.ITree.Iris.wpWith_ret]; iintro Ht; iexact Ht
  | later t'' =>
    have ht' : t' = ITree.later t'' := by rw [← ITree.fold_unfold t', hu, LeanDev.ITree.fold_later]
    subst ht'; dsimp only [LeanDev.ITree.Iris.wpPre]; rw [LeanDev.ITree.unfold_later]
    irevert Ht; rw [LeanDev.ITree.Iris.wpWith_later]; iintro Ht; imod Ht; imodintro; inext; ileft; iexact Ht
  | vis i k' =>
    have ht' : t' = ITree.vis i k' := by rw [← ITree.fold_unfold t', hu, LeanDev.ITree.fold_vis]
    subst ht'; cases i with
    | inl b =>
      cases b with
      | unwind =>
        dsimp only [LeanDev.ITree.Iris.wpPre]; erw [LeanDev.ITree.unfold_vis]
        irevert Ht; erw [LeanDev.ITree.Iris.wpWith_vis_unwind]; iintro Ht; iapply hp; iexact Ht
      | abort =>
        dsimp only [LeanDev.ITree.Iris.wpPre]; erw [LeanDev.ITree.unfold_vis]
        irevert Ht; erw [LeanDev.ITree.Iris.wpWith_vis_abort]; iintro Ht; iexact Ht
      | ub =>
        dsimp only [LeanDev.ITree.Iris.wpPre]; erw [LeanDev.ITree.unfold_vis]
        irevert Ht; erw [LeanDev.ITree.Iris.wpWith_vis_ub]; iintro Ht; iexact Ht
    | inr e =>
      dsimp only [LeanDev.ITree.Iris.wpPre]; erw [LeanDev.ITree.unfold_vis]
      irevert Ht; erw [LeanDev.ITree.Iris.wpWith_vis_inr]; iintro Ht
      imodintro; iapply (MSpecs.wand e M) $$ [] Ht; iintro %o Ho; ileft; iexact Ho

private theorem wp_amd_main {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (hcb_sem : fnEnv "amd_worker" = some amdWorkerSem) :
    ⊢@{IProp GF} wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (amdMainSem [])
        (fun r => iprop(⌜Sum.casesOn r (fun ret => ret.1 = .lit .unit) (fun _ => False)⌝)) := by
  istart
  (first | rw [wp_eq_wpWith] | rw [wpWithAbort_false_eq_wpWith])
  erw [LeanDev.ITree.Iris.wpWith_bind_eq]
  conv => arg 2; arg 4; amd_conv_simp
  amd_advance
  try rw [show (LLBCSharp.buildFnEnv [("amd_main_bump_drop", amdMainBumpDropSem)] amdExternFnEnv)
      "mutex_new" = some mutexNewIntExtern.fSem from rfl]
  try dsimp only [mutexNewIntExtern, mutexNewExtern, mutexNewSem, LLBC.eraseTyDataLLBC]
  itree_steps
  wp_bind
  try rw [wpWithAbort_false_eq_wpWith]
  erw [MagicSpecs.wpWith_specE_call]
  conv => arg 2; arg 1; dsimp only [arcDemoMSpecs]
  iapply (MagicSpecs.ofDomainsFix_base arcDemoBase (arcSpawnExtra fnEnv) γt)
  dsimp only [arcDemoBase, mutexScopeMagicSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare]
  simp only [show ¬ (("mutex" : String) = "cell") by decide,
    show ¬ (("mutex" : String) = "atomic") by decide, ↓reduceIte]
  erw [show mutexScopeHoare ⟨"mutex", "new", [.lit (.int 10)], none, .data (.adt "Mutex" .nat)⟩ =
      { Idx := Unit, Pre := fun _ => iprop(True),
        Post := fun _ (mid : Nat) => mutexModel mid (.lit (.int 10)) } from rfl]
  dsimp only
  imodintro
  iexists ()
  isplit; · ipureintro; trivial
  iintro %mid Hmod
  imodintro
  itree_steps
  try rw [wpWithAbort_false_eq_wpWith]
  iapply LeanDev.ITree.Iris.fupd_wpWith
  imod (CancelableInvariant.alloc_cofinite [] ⊤ (userScopeN .@ mid)) with ⟨%γ_u, _, Ho_u_full, Halloc⟩
  imod Halloc $$ %(scopeMutexBody mid (amdMutexPred (GF := GF)) iprop(True)) [Hmod] with #Hcinv_m
  · inext; iunfold scopeMutexBody; ileft; iexists (.lit (.int 10)); iframe Hmod
    iunfold amdMutexPred; iexists 10; ipureintro; rfl
  isplit_half Ho_u_full with Ho_u_w Ho_u_m
  imodintro
  amd_advance
  try rw [show (LLBCSharp.buildFnEnv [("amd_main_bump_drop", amdMainBumpDropSem)] amdExternFnEnv)
      "arc_new_am" = some arcNewAmExtern.fSem from rfl]
  try dsimp only
  (try wp_step_later); wp_bind; (try wp_step_later)
  wp_apply_wand (wp_arc_new_extern fnEnv γt (.adt (mutexSpec .int)) "arc_new_am"
      (.adt "Mutex" (.nat mid)) mid rfl rfl (.adt rfl (.nat mid)))
  iintro %r_nw ⟨%p, %hp_ret, #Harc⟩
  subst hp_ret
  dsimp only
  itree_steps
  amd_advance
  try rw [show (LLBCSharp.buildFnEnv [("amd_main_bump_drop", amdMainBumpDropSem)] amdExternFnEnv)
      "arc_clone_am" = some arcCloneAmExtern.fSem from rfl]
  try dsimp only
  (try wp_step_later); wp_bind; (try wp_step_later)
  wp_apply_wand (wp_arc_clone_extern fnEnv γt (.adt (mutexSpec .int)) "arc_clone_am"
      p (.adt "Mutex" (.nat mid)) (.adt rfl (.nat mid))) $$ Harc
  iintro %r_cl ⟨%p_cl, ⟨%hp_cl, %hp_cl1⟩, #Harc_cl⟩
  subst hp_cl
  dsimp only
  itree_steps
  amd_advance
  try rw [show (LLBCSharp.buildFnEnv [("amd_main_bump_drop", amdMainBumpDropSem)] amdExternFnEnv)
      "spawn_detached_amd_worker" = some spawnAmdWorkerExtern.fSem from rfl]
  dsimp only [spawnAmdWorkerExtern, spawnDetachedExtern, ExternFun.ofFnLean, LLBCSharp.wrapFnToSem,
    spawnDetachedSem, spawnDetachedSig, LLBC.FunSig.toSymbolicStub, LLBC.eraseTyDataLLBC]
  itree_steps
  wp_bind
  try rw [wpWithAbort_false_eq_wpWith]
  erw [MagicSpecs.wpWith_specE_call]
  conv => arg 2; arg 1; dsimp only [arcDemoMSpecs]
  iapply (MagicSpecs.ofDomainsFix_extra arcDemoBase (arcSpawnExtra fnEnv) γt)
  dsimp only [arcSpawnExtra]
  simp only [↓reduceIte, spawnExtraSpecs_run, spawnContTbl]
  rw [condContSpec_run]
  simp only [↓reduceIte]
  rw [optContSpec_run, hcb_sem]
  dsimp only [spawnDetachedContSpec]
  imodintro
  isplitl [Ho_u_w]
  · iintro %γt_child
    inext
    iapply (wpWith_wand (Φ₁ := fun res => iprop(⌜res = .inl (.unit, [])⌝)) (Φ_panic := iprop(True)))
    · iintro %_ -; ipureintro; trivial
    · iapply (wpWith_mono_panic _ _ iprop(False) iprop(True) (by iintro H; iexfalso; iexact H))
      erw [show MagicSpecs.ofDomainsFix arcDemoBase (arcSpawnExtra fnEnv) γt_child =
        arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt_child from rfl]
      iapply (wp_amd_worker (GF := GF) fnEnv γt_child p_cl.1 p_cl.2 mid γ_u) $$ Harc_cl Hcinv_m Ho_u_w
  itree_steps
  amd_advance
  try rw [show (LLBCSharp.buildFnEnv [("amd_main_bump_drop", amdMainBumpDropSem)] amdExternFnEnv)
      "amd_main_bump_drop" = some amdMainBumpDropSem from rfl]
  try dsimp only
  (try wp_step_later); wp_bind; (try wp_step_later)
  wp_apply_wand (wp_amd_main_bump_drop fnEnv γt p.1 p.2 mid γ_u) $$ Harc Hcinv_m Ho_u_m
  iintro %res_u %hres_u
  subst hres_u
  try dsimp only
  itree_steps
  amd_advance
  try itree_steps
  try imodintro
  try (ipureintro; (first | rfl | simp))

private theorem amd_externs_sound {GF : BundledGFunctors}
    [inst : LLBC.Iris.LLBCBaseGS .hasLC GF] [instAD : ArcDemoGpreS GF]
    (hadt_eq : amdLinkedProg.adtEnv (hlc := .hasLC) (GF := GF) =
      arcDemoAdtEnv (hlc := .hasLC) (GF := GF)) :
    letI : LLBC.Iris.LLBCGS .hasLC GF := linkedProgGS amdLinkedProg
    ∀ ef ∈ amdLinkedProg.externFuns,
      ExternFnBodySound .NotStuck
        (arcDemoMSpecs (hlc := .hasLC) (GF := GF) amdLinkedProg.fnEnv) amdLinkedProg ef := by
  letI : LLBC.Iris.LLBCGS .hasLC GF := linkedProgGS amdLinkedProg
  have hadt_arc : HasArcAdtEnv (amdLinkedProg.adtEnv (hlc := .hasLC) (GF := GF)) := by
    rw [hadt_eq]; exact arcDemoAdtEnv_hasArcAdtEnv
  have hadt_mutex :
      LLBC.Iris.evalAdtSpecSem (amdLinkedProg.adtEnv (hlc := .hasLC) (GF := GF)) (mutexSpec .int) =
        mutexSemAdtEntry .int
          (LLBC.Iris.evalTySem (amdLinkedProg.adtEnv (hlc := .hasLC) (GF := GF)) .int) := by
    rw [hadt_eq]; exact evalAdtSpecSem_arcDemo_mutex .int
  have harc_ms :
      HasArcMagicSpecs (arcDemoMSpecs (hlc := .hasLC) (GF := GF) amdLinkedProg.fnEnv) :=
    hasArcMagicSpecs_arcDemo amdLinkedProg.fnEnv
  intro ef hef
  let wfd := LLBCSharp.toSymbolicFunDecl amdWorkerDecl
  extern_mem_cases
  · exact mutexNewScope_sound (arcDemoMSpecs _) (arcDemoMSpecs_domain_mutex _) (by decide) (by decide) hadt_mutex rfl
  · exact mutexWithLockScope_sound (arcDemoMSpecs _) (arcDemoMSpecs_domain_mutex _) (by decide) (by decide) (by decide) rfl rfl hadt_mutex rfl
  · exact arcNew_externFnBodySound (.adt (mutexSpec .int)) (by decide) rfl hadt_arc harc_ms
  · exact arcClone_externFnBodySound (.adt (mutexSpec .int)) rfl hadt_arc harc_ms
  · exact arcDeref_externFnBodySound (.adt (mutexSpec .int)) (by decide) rfl hadt_arc harc_ms
  · exact arcDrop_externFnBodySound (.adt (mutexSpec .int)) rfl hadt_arc harc_ms
  · exact spawnDetached_sound (GF := GF) (arcDemoMSpecs (GF := GF) amdLinkedProg.fnEnv)
      (cbName := "amd_worker") (cb_sig := amdWorkerDecl.sig) (cb_locals := wfd.locals)
      (cb_retVar := wfd.retVar) (cb_body := wfd.body)
      rfl (by decide) rfl rfl (by decide) (by decide)
      (hasSpawnMagicSpecs_arcDemo amdLinkedProg.fnEnv)

/-- Demo 2 end-to-end Iris `.NotStuck` `PL` adequacy theorem:
    `Arc<Mutex<Int>>` shared across `spawn_detached`, where either thread may run the
    final `1 → 0` release + `unshare` + `free`. -/
theorem arc_mutex_detached_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "arc_mutex_detached_main" [])
      (initPLProgRtState amdLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit .unit]) := by
  let hAD : Nonempty (ArcDemoGpreS ArcDemoS) := ⟨instArcDemoGpreS_ArcDemoS⟩
  let instAD : ArcDemoGpreS ArcDemoS := chosenArcDemoGpreS ArcDemoS hAD
  letI : ArcDemoGpreS ArcDemoS := instAD
  refine pl_adequate_lit_of_linkedProg_wp_gen'
    (GF := ArcDemoS) (lp := amdLinkedProg) (sig := amdMainDecl.sig) (l := .unit)
    (by decide)
    (fun ef hef => by
      extern_mem_cases
      · exact mutexNewExtern_wf .int
      · exact mutexWithLockExtern_wf .int .int .int "bump_locked" "mutex_with_lock_bump" _
          List.not_mem_nil List.nodup_nil
      · exact arcNew_wellFormed (.adt (mutexSpec .int)) "arc_new_am"
      · exact arcClone_wellFormed (.adt (mutexSpec .int)) "arc_clone_am"
      · exact arcDeref_wellFormed (.adt (mutexSpec .int)) rfl "arc_deref_am"
      · exact arcDrop_wellFormed (.adt (mutexSpec .int)) "arc_drop_am"
      · exact spawnDetachedExtern_wf "amd_worker" arcMutexIntTy "spawn_detached_amd_worker")
    (fun fd hfd => by
      extern_mem_cases
      · exact ⟨_, rfl, amd_bump_locked_borrowChecksSem⟩
      · exact ⟨_, rfl, amd_worker_borrowChecksSem⟩
      · exact ⟨_, rfl, amd_main_bump_drop_borrowChecksSem⟩
      · exact ⟨_, rfl, amd_main_borrowChecksSem⟩)
    (fun {inst} => @arcDemoMSpecs .hasLC ArcDemoS (linkedProgGS amdLinkedProg) instAD amdLinkedProg.fnEnv)
    (fun {inst} => @amd_externs_sound ArcDemoS inst instAD (dynArcDemoAdtEnv_eq hAD))
    rfl rfl (by decide)
    (f_sem := amdMainSem) rfl
    (fun {inst} γt => by
      letI : LLBC.Iris.LLBCGS .hasLC ArcDemoS := linkedProgGS amdLinkedProg
      exact wp_amd_main amdLinkedProg.fnEnv γt rfl)

end Demo2

/-! ### Demo 3: `Arc<AtomicI32>` + Joinable `thread::spawn` (`arc_atomic_spawn_adequate`) -/

section Demo3

private theorem wp_aa_loop_inv {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect} {MSpecs : MagicSpecs GF E} {M : CoPset}
    {A B : Type} (I : A → IProp GF)
    (body : A → ITree (BaseE ⊕ₑ E) (A ⊕ B)) (a₀ : A) (Φ : B → IProp GF) (P : IProp GF)
    (hbody : ∀ a, I a ⊢ wp MSpecs M (body a) (fun | .inl a' => iprop(▷ I a') | .inr b => Φ b))
    (hinit : P ⊢ I a₀) :
    P ⊢ wp MSpecs M (ITree.loop body a₀) Φ := by
  iintro HP
  iapply (wp_loop_invariant I body a₀ Φ)
  · iintro !> %a Ha
    istop
    exact hbody a
  · istop
    exact hinit

abbrev arcAtomicTy : LLBC.Ty := .adt (arcSpec (.adt atomicI32Spec))
abbrev arcNewAaExtern : ExternFun SpecE := arcNewExternOf (.adt atomicI32Spec) "arc_new_aa"
abbrev arcCloneAaExtern : ExternFun SpecE := arcCloneExternOf (.adt atomicI32Spec) "arc_clone_aa"
abbrev arcDerefAaExtern : ExternFun SpecE := arcDerefExternOf (.adt atomicI32Spec) rfl "arc_deref_aa"
abbrev arcDropAaExtern : ExternFun SpecE := arcDropExternOf (.adt atomicI32Spec) "arc_drop_aa"
abbrev spawnAaWorkerExtern : ExternFun SpecE :=
  spawnJoinableExtern "aa_worker" arcAtomicTy .unit "spawn_joinable_aa_worker"
abbrev joinUnitAaExtern : ExternFun SpecE := joinExtern .unit "join_unit"

def aaExternFuns : List (ExternFun SpecE) :=
  [ atomicNewExtern, atomicLoadExtern, atomicCasExtern,
    arcNewAaExtern, arcCloneAaExtern, arcDerefAaExtern, arcDropAaExtern,
    spawnAaWorkerExtern, joinUnitAaExtern ]

theorem aaExternFuns_wf : ∀ ef ∈ aaExternFuns, ef.WellFormed := by
  intro ef hef
  simp only [aaExternFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
  rcases hef with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> prove_extern_wf

def aaEnv : TypedVar := Var.of "env" arcAtomicTy
def aaDelta : TypedVar := Var.of "delta" .int
def aaRetA : TypedVar := Var.of "ret_a" arcAtomicTy
def aaCur : TypedVar := Var.of "cur" .int
def aaDes : TypedVar := Var.of "des" .int
def aaOk : TypedVar := Var.of "ok" .bool
def aaX : TypedVar := Var.of "x" arcAtomicTy
def aaR : TypedVar := Var.of "r" (.ref 0 arcAtomicTy)
def aaRa : TypedVar := Var.of "ra" (.ref 0 (.adt atomicI32Spec))
def aaDu : TypedVar := Var.of "du" .unit
def aaRetU : TypedVar := Var.of "ret_u" .unit
def aaAt0 : TypedVar := Var.of "at0" (.adt atomicI32Spec)
def aaA : TypedVar := Var.of "a" arcAtomicTy
def aaAcl : TypedVar := Var.of "acl" arcAtomicTy
def aaJh : TypedVar := Var.of "jh" (.adt (joinHandleSpec .unit))
def aaOpt : TypedVar := Var.of "opt" .unit
def aaRes : TypedVar := Var.of "res" .int

/-- Atomic CAS-add loop over a borrowed `Arc<AtomicI32>`. -/
def aaCasAddDecl : LLBC.FunDecl :=
  { name := "aa_cas_add", regions := [], params := [aaEnv.decl, aaDelta.decl],
    locals := [aaCur.decl, aaDes.decl, aaOk.decl, aaX.decl, aaR.decl, aaRa.decl],
    retVar := aaRetA, retTy := arcAtomicTy,
    body := seq [
      aaCur.assign_to (i 0), aaDes.assign_to (i 0), aaOk.assign_to (b false),
      .loop (seq [
        aaX.assign_to aaEnv.moved, aaR.assign_to (aaX.borrowed Shr),
        call aaRa "arc_deref_aa" [aaR.moved], call aaCur "atomic_load" [aaRa.copied],
        aaDes.assign_to (.binop .add aaCur.copied aaDelta.copied),
        call aaOk "atomic_cas" [aaRa.moved, aaCur.copied, aaDes.copied],
        aaEnv.assign_to aaX.moved, .ite aaOk.copied (.brk 0) (.cont 0)
      ]), aaRetA.assign_to aaEnv.moved, ret ] }

/-- Worker for Demo 3: atomically adds `+12` via `aa_cas_add`, then drops its `Arc<AtomicI32>`. -/
def aaWorkerDecl : LLBC.FunDecl :=
  { name := "aa_worker", regions := [], params := [aaEnv.decl],
    locals := [aaA.decl, aaDu.decl],
    retVar := aaRetU, retTy := .unit,
    body := seq [
      call aaA "aa_cas_add" [aaEnv.moved, i 12],
      call aaDu "arc_drop_aa" [aaA.moved],
      aaRetU.assign_to u,
      ret
    ] }

/-- Tail helper for Demo 3: main adds `+20`, joins worker, loads `42`, drops `Arc<AtomicI32>`. -/
def aaMainTailDecl : LLBC.FunDecl :=
  { name := "aa_main_tail", regions := [], params := [aaA.decl, aaJh.decl],
    locals := [aaX.decl, aaOpt.decl, aaR.decl, aaRa.decl, aaDu.decl],
    retVar := aaRes, retTy := .int,
    body := seq [
      call aaX "aa_cas_add" [aaA.moved, i 20],
      call aaOpt "join_unit" [aaJh.moved],
      aaR.assign_to (aaX.borrowed Shr),
      call aaRa "arc_deref_aa" [aaR.moved],
      call aaRes "atomic_load" [aaRa.moved],
      call aaDu "arc_drop_aa" [aaX.moved],
      ret
    ] }

/-- Main program for Demo 3 (`arc_atomic_spawn_main() -> 42`). -/
def aaMainDecl : LLBC.FunDecl :=
  { name := "arc_atomic_spawn_main", regions := [], params := [],
    locals := [aaAt0.decl, aaA.decl, aaR.decl, aaAcl.decl, aaJh.decl],
    retVar := aaRes, retTy := .int,
    body := seq [
      call aaAt0 "atomic_new" [i 10],
      call aaA "arc_new_aa" [aaAt0.moved],
      aaR.assign_to (aaA.borrowed Shr),
      call aaAcl "arc_clone_aa" [aaR.moved],
      call aaJh "spawn_joinable_aa_worker" [aaAcl.moved],
      call aaRes "aa_main_tail" [aaA.moved, aaJh.moved],
      ret
    ] }

def aaSymProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg [aaCasAddDecl, aaWorkerDecl, aaMainTailDecl, aaMainDecl] ++
    aaExternFuns.map (fun ef => ef.sig.toSymbolicStub)

theorem _root_.LeanDev.LLBC.MutexLib.atomicNewFn_noUnwind :
    LLBCSharp.HasDeepNoUnwind.deepNoUnwind atomicNewFn := by
  intro x; dsimp only [LLBCSharp.HasDeepNoUnwind.deepNoUnwind, atomicNewFn]
  exact noUnwind_specE_call _ _ _ (.data (.adt "AtomicI32" .nat))

theorem _root_.LeanDev.LLBC.MutexLib.atomicLoadFn_noUnwind :
    LLBCSharp.HasDeepNoUnwind.deepNoUnwind atomicLoadFn := by
  intro x; dsimp only [LLBCSharp.HasDeepNoUnwind.deepNoUnwind, atomicLoadFn]
  exact noUnwind_specE_call _ _ _ (.data .int)

theorem _root_.LeanDev.LLBC.MutexLib.atomicCasFn_noUnwind :
    LLBCSharp.HasDeepNoUnwind.deepNoUnwind atomicCasFn := by
  intro x; dsimp only [LLBCSharp.HasDeepNoUnwind.deepNoUnwind, atomicCasFn]
  exact noUnwind_specE_call _ _ _ (.data .bool)

def arcDerefAaFn :
    LLBCSharp.FnLean SpecE (arcDerefSigOf (.adt atomicI32Spec) "arc_deref_aa").toSymbolicStub :=
  arcDerefFnOf (.adt atomicI32Spec) rfl "arc_deref_aa"

theorem arcDerefAaFn_noUnwind :
    LLBCSharp.HasDeepNoUnwind.deepNoUnwind arcDerefAaFn := by
  intro p
  dsimp only [arcDerefAaFn, arcDerefFnOf]
  exact noUnwind_cast_itree' _ rfl
    (LLBCSharp.noUnwindWith_bind (noUnwind_specE_call _ _ _ _ _)
      (fun _ _ => LLBCSharp.noUnwindWith_ret trivial))

def arcDropAaFn :
    LLBCSharp.FnLean SpecE (arcDropSigOf (.adt atomicI32Spec) "arc_drop_aa").toSymbolicStub :=
  arcDropFnOf (.adt atomicI32Spec) "arc_drop_aa"

theorem arcDropAaFn_noUnwind :
    LLBCSharp.HasDeepNoUnwind.deepNoUnwind arcDropAaFn := by
  intro p
  dsimp only [arcDropAaFn, arcDropFnOf]
  exact noUnwind_cast_itree' _ (eraseReturn_noRegions (E := SpecE) rfl).symm
    (noUnwind_specE_call _ _ _ _ _)

noncomputable def aaExternFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [ ("atomic_new", atomicNewExtern.fSem), ("atomic_load", atomicLoadExtern.fSem),
      ("atomic_cas", atomicCasExtern.fSem), ("arc_new_aa", arcNewAaExtern.fSem),
      ("arc_clone_aa", arcCloneAaExtern.fSem),
      ("arc_deref_aa", LLBCSharp.wrapFnToSem (arcDerefSigOf (.adt atomicI32Spec) "arc_deref_aa").toSymbolicStub arcDerefAaFn),
      ("arc_drop_aa", LLBCSharp.wrapFnToSem (arcDropSigOf (.adt atomicI32Spec) "arc_drop_aa").toSymbolicStub arcDropAaFn),
      ("spawn_joinable_aa_worker", spawnAaWorkerExtern.fSem),
      ("join_unit", joinUnitAaExtern.fSem) ] fun _ => none

local instance : LLBCSharp.HasDeepNoUnwind
    (LLBCSharp.eraseTy (LLBCSharp.toSymbolicVarTy aaEnv.decl).snd) :=
  inferInstanceAs (LLBCSharp.HasDeepNoUnwind (Nat × Nat))

local instance : LLBCSharp.PureDeepNoUnwind
    (LLBCSharp.eraseTy (LLBCSharp.toSymbolicVarTy aaEnv.decl).snd) :=
  inferInstanceAs (LLBCSharp.PureDeepNoUnwind (Nat × Nat))

#compile_llbc (eff := SpecE) (externEnv := aaExternFnEnv) aaSymProg (LLBCSharp.toSymbolicFunDecl aaCasAddDecl)

#compile_llbc (eff := SpecE)
  (externEnv := LLBCSharp.buildFnEnv
    [("aa_cas_add", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl aaCasAddDecl) aa_cas_add)]
    aaExternFnEnv)
  aaSymProg (LLBCSharp.toSymbolicFunDecl aaWorkerDecl)

noncomputable def aaFnEnv1 : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [ ("aa_cas_add", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl aaCasAddDecl) aa_cas_add),
      ("aa_worker", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl aaWorkerDecl) aa_worker) ]
    aaExternFnEnv

theorem aaMainTailSem_isSome :
    (LLBCSharp.synthesizeFunSemWithCertITree? [] [] (fun _ _ => none) aaSymProg
      aaFnEnv1 (LLBCSharp.toSymbolicFunDecl aaMainTailDecl) 200).isSome = Bool.true := by
  rfl

noncomputable def aaMainTailSem : LLBCSharp.FnSem SpecE :=
  (LLBCSharp.synthesizeFunSemWithCertITree? [] [] (fun _ _ => none) aaSymProg
    aaFnEnv1 (LLBCSharp.toSymbolicFunDecl aaMainTailDecl) 200).get
    aaMainTailSem_isSome

noncomputable def aaFnEnv2 : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [ ("aa_cas_add", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl aaCasAddDecl) aa_cas_add),
      ("aa_worker", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl aaWorkerDecl) aa_worker),
      ("aa_main_tail", aaMainTailSem) ]
    aaExternFnEnv

theorem aaMainSem_isSome :
    (LLBCSharp.synthesizeFunSemWithCertITree? [] [] (fun _ _ => none) aaSymProg
      aaFnEnv2 (LLBCSharp.toSymbolicFunDecl aaMainDecl) 200).isSome = Bool.true := by
  rfl

noncomputable def aaMainSem : LLBCSharp.FnSem SpecE :=
  (LLBCSharp.synthesizeFunSemWithCertITree? [] [] (fun _ _ => none) aaSymProg
    aaFnEnv2 (LLBCSharp.toSymbolicFunDecl aaMainDecl) 200).get
    aaMainSem_isSome

noncomputable def aaLinkedProg : LinkedProg SpecE :=
  { externFuns := aaExternFuns
    safeFuns := [aaCasAddDecl, aaWorkerDecl, aaMainTailDecl, aaMainDecl]
    safeFnEnv := LLBCSharp.buildFnEnv
      [ ("aa_cas_add", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl aaCasAddDecl) aa_cas_add),
        ("aa_worker", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl aaWorkerDecl) aa_worker),
        ("aa_main_tail", aaMainTailSem),
        ("arc_atomic_spawn_main", aaMainSem) ]
      fun _ => none
    adtEnv := fun {_ _ _} => dynArcDemoAdtEnv
    adtEnv_wf := fun {_ _ _} => dynArcDemoAdtEnv_wf }

private theorem aa_cas_add_borrowChecksSem :
    LLBCSharp.BorrowChecksSem aaLinkedProg.toSymbolicProg aaLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl aaCasAddDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl aaCasAddDecl) aa_cas_add) := by
  refine LLBCSharp.BorrowChecksSem.congr_fnEnv (fun fn hc => ?_)
    aa_cas_add_borrow_checks.to_borrowChecksSem
  have hfn := LLBCSharp.Stmt.callsFun?_mem_calledFuns _ fn hc
  have hall : ∀ x ∈ (LLBCSharp.toSymbolicFunDecl aaCasAddDecl).body.calledFuns,
      x = "arc_deref_aa" ∨ x = "atomic_load" ∨ x = "atomic_cas" := by decide
  rcases hall fn hfn with rfl | rfl | rfl <;> rfl

private theorem aa_worker_borrowChecksSem :
    LLBCSharp.BorrowChecksSem aaLinkedProg.toSymbolicProg aaLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl aaWorkerDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl aaWorkerDecl) aa_worker) := by
  refine LLBCSharp.BorrowChecksSem.congr_fnEnv (fun fn hc => ?_)
    aa_worker_borrow_checks.to_borrowChecksSem
  have hfn := LLBCSharp.Stmt.callsFun?_mem_calledFuns _ fn hc
  have hall : ∀ x ∈ (LLBCSharp.toSymbolicFunDecl aaWorkerDecl).body.calledFuns,
      x = "aa_cas_add" ∨ x = "arc_drop_aa" := by decide
  rcases hall fn hfn with rfl | rfl <;> rfl

private theorem aa_main_tail_borrowChecksSem :
    LLBCSharp.BorrowChecksSem aaLinkedProg.toSymbolicProg aaLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl aaMainTailDecl) aaMainTailSem := by
  refine LLBCSharp.BorrowChecksSem.congr_fnEnv (fun fn hc => ?_)
    (LLBCSharp.borrowChecksSem_of_synthesizeFunSemWithCertITree?
      (Option.some_get aaMainTailSem_isSome).symm)
  have hfn := LLBCSharp.Stmt.callsFun?_mem_calledFuns _ fn hc
  have hall : ∀ x ∈ (LLBCSharp.toSymbolicFunDecl aaMainTailDecl).body.calledFuns,
      x = "aa_cas_add" ∨ x = "join_unit" ∨ x = "arc_deref_aa" ∨
      x = "atomic_load" ∨ x = "arc_drop_aa" := by decide
  rcases hall fn hfn with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem aa_main_borrowChecksSem :
    LLBCSharp.BorrowChecksSem aaLinkedProg.toSymbolicProg aaLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl aaMainDecl) aaMainSem := by
  refine LLBCSharp.BorrowChecksSem.congr_fnEnv (fun fn hc => ?_)
    (LLBCSharp.borrowChecksSem_of_synthesizeFunSemWithCertITree?
      (Option.some_get aaMainSem_isSome).symm)
  have hfn := LLBCSharp.Stmt.callsFun?_mem_calledFuns _ fn hc
  have hall : ∀ x ∈ (LLBCSharp.toSymbolicFunDecl aaMainDecl).body.calledFuns,
      x = "atomic_new" ∨ x = "arc_new_aa" ∨ x = "arc_clone_aa" ∨
      x = "spawn_joinable_aa_worker" ∨ x = "aa_main_tail" := by decide
  rcases hall fn hfn with rfl | rfl | rfl | rfl | rfl <;> rfl

private def userAtomicN : Namespace := nroot .@ "user"

private theorem userAtomicN_disj_syncN : userAtomicN ## LLBC.Iris.syncN :=
  ndot_ne_disjoint nroot (by decide)

private theorem userAtomicN_sub_diff_syncN :
    (↑userAtomicN : CoPset) ⊆ ⊤ \ ↑LLBC.Iris.syncN := fun x hx =>
  LawfulSet.mem_diff.mpr ⟨CoPset.subseteq_top _ hx, fun hs => userAtomicN_disj_syncN x ⟨hx, hs⟩⟩

private def aaAtomicInv {GF : BundledGFunctors} [AtomicMutexGpreS GF] [GhostVarG GF Int]
    (aid : Nat) (γ_w γ_m : GName) : IProp GF :=
  iprop(∃ v c_w c_m : Int, ⌜v = 10 + c_w + c_m⌝ ∗ atomicModel aid v ∗
    (γ_w ↪VAR{DFrac.own (Qp.half 1)} c_w) ∗ (γ_m ↪VAR{DFrac.own (Qp.half 1)} c_m))

private instance aaAtomicInv_timeless {GF : BundledGFunctors} [AtomicMutexGpreS GF] [GhostVarG GF Int]
    (aid : Nat) (γ_w γ_m : GName) : BI.Timeless (aaAtomicInv (GF := GF) aid γ_w γ_m) := by
  unfold aaAtomicInv; infer_instance

private theorem wp_aa_atomic_load {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (aid : Nat) (γ_w γ_m : GName) :
    inv userAtomicN (aaAtomicInv (GF := GF) aid γ_w γ_m) -∗
      LeanDev.ITree.Iris.wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
          ({ domain := "atomic", op := "load", args := [.adt "AtomicI32" (.nat aid)],
             extra := none, ret := .data .int } : SpecCall))
        (fun _ : Int => iprop(True)) := by
  iintro #Hinv
  erw [MagicSpecs.wp_specE_call]
  dsimp only [arcDemoMSpecs]
  iapply (MagicSpecs.ofDomainsFix_base arcDemoBase (arcSpawnExtra fnEnv) γt)
  dsimp only [arcDemoBase]
  have hne : ¬ (("load" : String) = "new" ∨ "load" = "into_inner") := by decide
  simp only [show ¬ (("atomic" : String) = "cell") by decide, ↓reduceIte,
    atomicMagicSpecs, hne, atomicOpSpecs, MagicSpecs.ofAtomic]
  erw [show atomicAtomicSpec ⟨"atomic", "load", [.adt "AtomicI32" (.nat aid)], none, .data .int⟩ =
      { Idx := Int, Pre := fun n => atomicModel aid n,
        Post := fun n (r : Int) => iprop(⌜r = n⌝ ∗ atomicModel aid n) } from rfl]
  imodintro
  imod inv_acc (E := ⊤ \ ↑LLBC.Iris.syncN) userAtomicN_sub_diff_syncN $$ Hinv with ⟨Hinv_open, Hinv_close⟩
  imod fupd_mask_subseteq (E1 := (⊤ \ ↑LLBC.Iris.syncN) \ ↑userAtomicN) (E2 := ∅)
    LawfulSet.empty_subset with Hback
  imod Hinv_open
  iunfold aaAtomicInv at Hinv_open
  icases Hinv_open with ⟨%v, %cw, %cm, %hv_eq, Hat, Hcw, Hcm⟩
  imodintro
  iexists v
  iframe Hat
  iintro %_r ⟨%_hr, Hat'⟩
  imod Hback
  imod Hinv_close $$ [Hat' Hcw Hcm]
  · iunfold aaAtomicInv; iexists v, cw, cm; isplit; · ipureintro; exact hv_eq
    iframe Hat' Hcw Hcm
  · imodintro; ipureintro; trivial

private theorem wp_aa_atomic_load_exact {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (aid : Nat) (γ_w γ_m : GName) :
    inv userAtomicN (aaAtomicInv (GF := GF) aid γ_w γ_m) -∗
      (γ_w ↪VAR{DFrac.own (Qp.half 1)} (12 : Int)) -∗
      (γ_m ↪VAR{DFrac.own (Qp.half 1)} (20 : Int)) -∗
      LeanDev.ITree.Iris.wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
          ({ domain := "atomic", op := "load", args := [.adt "AtomicI32" (.nat aid)],
             extra := none, ret := .data .int } : SpecCall))
        (fun r : Int => iprop(⌜r = 42⌝ ∗
          (γ_w ↪VAR{DFrac.own (Qp.half 1)} (12 : Int)) ∗
          (γ_m ↪VAR{DFrac.own (Qp.half 1)} (20 : Int)))) := by
  iintro #Hinv Hw Hm
  erw [MagicSpecs.wp_specE_call]
  dsimp only [arcDemoMSpecs]
  iapply (MagicSpecs.ofDomainsFix_base arcDemoBase (arcSpawnExtra fnEnv) γt)
  dsimp only [arcDemoBase]
  have hne : ¬ (("load" : String) = "new" ∨ "load" = "into_inner") := by decide
  simp only [show ¬ (("atomic" : String) = "cell") by decide, ↓reduceIte,
    atomicMagicSpecs, hne, atomicOpSpecs, MagicSpecs.ofAtomic]
  erw [show atomicAtomicSpec ⟨"atomic", "load", [.adt "AtomicI32" (.nat aid)], none, .data .int⟩ =
      { Idx := Int, Pre := fun n => atomicModel aid n,
        Post := fun n (r : Int) => iprop(⌜r = n⌝ ∗ atomicModel aid n) } from rfl]
  imodintro
  imod inv_acc (E := ⊤ \ ↑LLBC.Iris.syncN) userAtomicN_sub_diff_syncN $$ Hinv with ⟨Hinv_open, Hinv_close⟩
  imod fupd_mask_subseteq (E1 := (⊤ \ ↑LLBC.Iris.syncN) \ ↑userAtomicN) (E2 := ∅)
    LawfulSet.empty_subset with Hback
  imod Hinv_open
  iunfold aaAtomicInv at Hinv_open
  icases Hinv_open with ⟨%v, %cw, %cm, %hv_eq, Hat, Hcw, Hcm⟩
  icases ghost_var_agree $$ Hcw Hw with %hcw
  icases ghost_var_agree $$ Hcm Hm with %hcm
  have hv42 : v = 42 := by subst hcw hcm; omega
  imodintro
  iexists v
  iframe Hat
  iintro %r ⟨%hr, Hat'⟩
  imod Hback
  imod Hinv_close $$ [Hat' Hcw Hcm]
  · iunfold aaAtomicInv; iexists v, cw, cm; isplit; · ipureintro; exact hv_eq
    iframe Hat' Hcw Hcm
  · imodintro; imodintro; isplitl []; · ipureintro; subst hr; exact hv42
    iframe Hw Hm

private theorem wp_aa_cas_add {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (a_arc : Nat × Nat) (aid : Nat) (γ_w γ_m : GName) (isMain : Bool)
    (c_init delta : Int) :
    inv userAtomicN (aaAtomicInv (GF := GF) aid γ_w γ_m) -∗
      ArcCtx (.adt atomicI32Spec) a_arc.1 (.adt "AtomicI32" (.nat aid)) -∗
      ((if isMain then γ_m else γ_w) ↪VAR{DFrac.own (Qp.half 1)} c_init) -∗
      LeanDev.ITree.Iris.wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (aa_cas_add (a_arc, delta))
        (fun res => iprop(⌜res = a_arc⌝ ∗
          ((if isMain then γ_m else γ_w) ↪VAR{DFrac.own (Qp.half 1)} (c_init + delta)))) := by
  iintro #Hinv #Harc Hme
  dsimp only [aa_cas_add, arcDerefAaFn, arcDerefFnOf, arcDerefCore]
  wp_bind
  let I : Int × Int × Int × (Nat × Nat) × Bool × Int × Int × Int × (Nat × Nat) × Bool → IProp GF :=
    fun s => iprop(inv userAtomicN (aaAtomicInv (GF := GF) aid γ_w γ_m) ∗
      ArcCtx (.adt atomicI32Spec) a_arc.1 (.adt "AtomicI32" (.nat aid)) ∗
      ⌜s.2.1 = delta ∧ s.2.2.2.1 = a_arc⌝ ∗
      ((if isMain then γ_m else γ_w) ↪VAR{DFrac.own (Qp.half 1)} c_init))
  iapply (wp_wand (Φ₁ := fun t => iprop(⌜t.2.2.2.1 = a_arc⌝ ∗
      ((if isMain then γ_m else γ_w) ↪VAR{DFrac.own (Qp.half 1)} (c_init + delta))))) $$ [] [Hme]
  · iintro %t ⟨%ht_eq, Hme'⟩
    itree_steps
    imodintro
    isplit; · ipureintro; exact ht_eq
    iexact Hme'
  · istop
    refine wp_aa_loop_inv I _ _ _ _ ?_ ?_
    · intro s
      iintro ⟨#Hinv', #Harc', ⟨%hs_d, %hs_a⟩, Hme'⟩
      itree_steps
      rw [hs_a]
      wp_bind
      wp_apply (wp_arc_deref_trigger (arcMagicSpecsIn_arcDemo (GF := GF) fnEnv γt) (.adt atomicI32Spec)
          (LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy (.adt atomicI32Spec))) a_arc aid) $$ Harc'
      iintro %x %hx
      itree_steps
      wp_bind
      have hx_erase : dataToEraseTy (LLBCSharp.toSymbolicTy (.adt atomicI32Spec)) x = aid := by
        subst hx; rfl
      rw [hx_erase]
      wp_apply (wp_aa_atomic_load (GF := GF) fnEnv γt aid γ_w γ_m) $$ Hinv'
      iintro %x1 _
      itree_steps
      wp_bind
      (first | rw [wp_eq_wpWith] | rw [wpWithAbort_false_eq_wpWith])
      try rw [← SpecE.call_eq_trigger]
      erw [MagicSpecs.wpWith_specE_call]
      dsimp only [arcDemoMSpecs]
      iapply (MagicSpecs.ofDomainsFix_base arcDemoBase (arcSpawnExtra fnEnv) γt)
      dsimp only [arcDemoBase]
      have hne_cas : ¬ (("cas" : String) = "new" ∨ "cas" = "into_inner") := by decide
      simp only [show ¬ (("atomic" : String) = "cell") by decide, ↓reduceIte,
        atomicMagicSpecs, hne_cas, atomicOpSpecs, MagicSpecs.ofAtomic]
      erw [show atomicAtomicSpec ⟨"atomic", "cas",
          [.adt "AtomicI32" (.nat aid), .lit (.int x1), .lit (.int (x1 + s.2.1))], none, .data .bool⟩ =
          { Idx := Int, Pre := fun cur => atomicModel aid cur,
            Post := fun cur (b : Bool) =>
              iprop(⌜b = decide (cur = x1)⌝ ∗ atomicModel aid (if cur = x1 then x1 + s.2.1 else cur)) } from rfl]
      imodintro
      imod inv_acc (E := ⊤ \ ↑LLBC.Iris.syncN) userAtomicN_sub_diff_syncN $$ Hinv'
        with ⟨Hinv_open, Hinv_close⟩
      imod fupd_mask_subseteq (E1 := (⊤ \ ↑LLBC.Iris.syncN) \ ↑userAtomicN) (E2 := ∅)
        LawfulSet.empty_subset with Hback
      imod Hinv_open
      iunfold aaAtomicInv at Hinv_open
      icases Hinv_open with ⟨%v, %cw, %cm, %hv_eq, Hat, Hcw, Hcm⟩
      imodintro
      iexists v
      iframe Hat
      iintro %b ⟨%hb_eq, Hat'⟩
      cases b with
      | true =>
        have hv_x1 : v = x1 := of_decide_eq_true hb_eq.symm
        subst x1
        simp only [↓reduceIte]
        cases isMain with
        | true =>
          irevert Hme'; simp only [↓reduceIte]; iintro Hme'
          icases ghost_var_agree $$ Hcm Hme' with %hc_eq
          subst cm
          imod ghost_var_update_halves (c_init + s.2.1) $$ Hcm Hme' with ⟨Hcm', Hme''⟩
          imod Hback
          imod Hinv_close $$ [Hat' Hcw Hcm']
          · iunfold aaAtomicInv; iexists (v + s.2.1), cw, (c_init + s.2.1)
            isplit
            · ipureintro; rw [hv_eq]; omega
            · iframe Hat' Hcw Hcm'
          · imodintro
            simp only [hs_d]
            itree_steps
            imodintro
            isplit; · ipureintro; trivial
            iexact Hme''
        | false =>
          irevert Hme'; simp only [Bool.false_eq_true, ↓reduceIte]; iintro Hme'
          icases ghost_var_agree $$ Hcw Hme' with %hc_eq
          subst cw
          imod ghost_var_update_halves (c_init + s.2.1) $$ Hcw Hme' with ⟨Hcw', Hme''⟩
          imod Hback
          imod Hinv_close $$ [Hat' Hcw' Hcm]
          · iunfold aaAtomicInv; iexists (v + s.2.1), (c_init + s.2.1), cm
            isplit
            · ipureintro; rw [hv_eq]; omega
            · iframe Hat' Hcw' Hcm
          · imodintro
            simp only [hs_d]
            itree_steps
            imodintro
            isplit; · ipureintro; trivial
            iexact Hme''
      | false =>
        have hv_ne : v ≠ x1 := of_decide_eq_false hb_eq.symm
        simp only [hv_ne, ↓reduceIte]
        imod Hback
        imod Hinv_close $$ [Hat' Hcw Hcm]
        · iunfold aaAtomicInv; iexists v, cw, cm
          isplit; · ipureintro; exact hv_eq
          · iframe Hat' Hcw Hcm
        · imodintro
          simp only [Bool.false_eq_true, ↓reduceIte]
          itree_steps
          imodintro
          isplitl []; · iexact Hinv'
          isplitl []; · iexact Harc'
          isplitl []
          · ipureintro; simp only [hs_d]; trivial
          · iexact Hme'
    · iintro ⟨⟨#Hinv', #Harc'⟩, Hme⟩
      isplitl []; · iexact Hinv'
      isplitl []; · iexact Harc'
      isplitl []; · ipureintro; exact ⟨rfl, rfl⟩
      iexact Hme

private theorem wp_aa_worker {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (a_arc : Nat × Nat) (aid : Nat) (γ_w γ_m : GName) :
    inv userAtomicN (aaAtomicInv (GF := GF) aid γ_w γ_m) -∗
      ArcCtx (.adt atomicI32Spec) a_arc.1 (.adt "AtomicI32" (.nat aid)) -∗
      (γ_w ↪VAR{DFrac.own (Qp.half 1)} (0 : Int)) -∗
      LeanDev.ITree.Iris.wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (aa_worker a_arc)
        (fun _ : PUnit => iprop(γ_w ↪VAR{DFrac.own (Qp.half 1)} (12 : Int))) := by
  iintro #Hinv #Harc Hw
  dsimp only [aa_worker, arcDropAaFn, arcDropFnOf, arcDropCore]
  itree_steps
  wp_bind
  iapply (wp_wand (Φ₁ := fun res => iprop(⌜res = a_arc⌝ ∗
      (γ_w ↪VAR{DFrac.own (Qp.half 1)} ((0 : Int) + 12))))) $$ [] [Hw]
  · iintro %res ⟨%hres, Hw'⟩
    subst res
    itree_steps
    wp_bind
    wp_apply (wp_arc_drop_trigger (arcMagicSpecsIn_arcDemo (GF := GF) fnEnv γt) (.adt atomicI32Spec) a_arc aid) $$ Harc
    iintro %_ _
    itree_steps
    rw [show (0 : Int) + 12 = 12 from rfl]
    iexact Hw'
  · have hstep := wp_aa_cas_add (GF := GF) fnEnv γt a_arc aid γ_w γ_m false 0 12
    simp only [Bool.false_eq_true, ↓reduceIte] at hstep
    iapply hstep $$ Hinv Harc Hw

private theorem atomicNewExtern_sig : atomicNewExtern.sig = atomicNewSig := rfl
private theorem atomicLoadExtern_sig : atomicLoadExtern.sig = atomicLoadSig := rfl
private theorem atomicCasExtern_sig : atomicCasExtern.sig = atomicCasSig := rfl
private theorem arcNewAaExtern_sig : arcNewAaExtern.sig = arcNewSigOf (.adt atomicI32Spec) "arc_new_aa" := rfl
private theorem arcCloneAaExtern_sig : arcCloneAaExtern.sig = arcCloneSigOf (.adt atomicI32Spec) "arc_clone_aa" := rfl
private theorem arcDerefAaExtern_sig : arcDerefAaExtern.sig = arcDerefSigOf (.adt atomicI32Spec) "arc_deref_aa" := rfl
private theorem arcDropAaExtern_sig : arcDropAaExtern.sig = arcDropSigOf (.adt atomicI32Spec) "arc_drop_aa" := rfl
private theorem spawnAaWorkerExtern_sig :
    spawnAaWorkerExtern.sig = spawnJoinableSig "aa_worker" arcAtomicTy .unit "spawn_joinable_aa_worker" := rfl
private theorem joinUnitAaExtern_sig : joinUnitAaExtern.sig = joinSig .unit "join_unit" := rfl

private theorem applyCallSymbolicITree_unfold {E : Effect} {R : Type}
    (fnEnv : LLBCSharp.FnEnv E) (Ω : LLBCSharp.State)
    (dest : LLBCSharp.Place) (fnName : LLBCSharp.FunName)
    (args : List LLBCSharp.Operand) (fd : LLBCSharp.FunDecl)
    (As : List LLBCSharp.RegionAbs) (v_out v_p : LLBCSharp.Val) (u : LLBCSharp.Unnamed)
    (k : LLBCSharp.ContITree E R) :
    LLBCSharp.applyCallSymbolicITree fnEnv Ω dest fnName args fd As v_out v_p u k =
      let k_call : LLBCSharp.ContITree E R := fun ρ =>
        ITree.bind (LLBCSharp.EvalArgsListITree Ω args ρ) fun argVals =>
          match fnEnv fnName with
          | none => ITree.ub
          | some fnSem =>
            ITree.bind (ITree.later (fnSem argVals)) fun
              | .inl (dv_ret, backs) =>
                let runCont (ρ_backs : LLBCSharp.SemEnv E) : ITree (BaseE ⊕ₑ E) R :=
                  LLBCSharp.bindValSymsValITree (v_out.expandShrLoans As) dv_ret
                    (fun ρ_sym =>
                      ITree.bind (LLBCSharp.translatePlaceUpdateITree Ω dest (fun _ => .ret dv_ret) ρ_sym)
                        fun dv_upd => k (ρ_sym.setVar (.prog dest.rootVar) dv_upd))
                    ρ_backs
                if fd.hasNonStaticMutSignature then
                  match LLBCSharp.bindCallBacksFor fd As backs ρ with
                  | some ρ_backs => runCont ρ_backs
                  | none => ITree.ub
                else
                  runCont (LLBCSharp.bindDefaultCallBacks As ρ)
              | .inr _ => ITree.ub
      if v_p.isBot then k_call
      else fun ρ => ITree.bind (LLBCSharp.translatePlaceITree Ω dest ρ) fun dv_p => k_call (ρ.setVar (.anon u) dv_p) := rfl

private theorem applyCallSymbolicITree_unfold_app {E : Effect} {R : Type}
    (fnEnv : LLBCSharp.FnEnv E) (Ω : LLBCSharp.State)
    (dest : LLBCSharp.Place) (fnName : LLBCSharp.FunName)
    (args : List LLBCSharp.Operand) (fd : LLBCSharp.FunDecl)
    (As : List LLBCSharp.RegionAbs) (v_out v_p : LLBCSharp.Val) (u : LLBCSharp.Unnamed)
    (k : LLBCSharp.ContITree E R) (ρ : LLBCSharp.SemEnv E) :
    LLBCSharp.applyCallSymbolicITree fnEnv Ω dest fnName args fd As v_out v_p u k ρ =
      let k_call : LLBCSharp.ContITree E R := fun ρ₀ =>
        ITree.bind (LLBCSharp.EvalArgsListITree Ω args ρ₀) fun argVals =>
          match fnEnv fnName with
          | none => ITree.ub
          | some fnSem =>
            ITree.bind (ITree.later (fnSem argVals)) fun
              | .inl (dv_ret, backs) =>
                let runCont (ρ_backs : LLBCSharp.SemEnv E) : ITree (BaseE ⊕ₑ E) R :=
                  LLBCSharp.bindValSymsValITree (v_out.expandShrLoans As) dv_ret
                    (fun ρ_sym =>
                      ITree.bind (LLBCSharp.translatePlaceUpdateITree Ω dest (fun _ => .ret dv_ret) ρ_sym)
                        fun dv_upd => k (ρ_sym.setVar (.prog dest.rootVar) dv_upd))
                    ρ_backs
                if fd.hasNonStaticMutSignature then
                  match LLBCSharp.bindCallBacksFor fd As backs ρ₀ with
                  | some ρ_backs => runCont ρ_backs
                  | none => ITree.ub
                else
                  runCont (LLBCSharp.bindDefaultCallBacks As ρ₀)
              | .inr _ => ITree.ub
      if v_p.isBot then k_call ρ
      else ITree.bind (LLBCSharp.translatePlaceITree Ω dest ρ) fun dv_p => k_call (ρ.setVar (.anon u) dv_p) := by
  unfold LLBCSharp.applyCallSymbolicITree
  split <;> rfl

private theorem applyReorgEndShrLoanITree_unfold_app {E : Effect} {R : Type}
    (Ω : LLBCSharp.State) (h : LLBCSharp.Hole) (k : LLBCSharp.ContITree E R) (ρ : LLBCSharp.SemEnv E) :
    LLBCSharp.applyReorgEndShrLoanITree Ω h k ρ = k ρ := rfl

private theorem applyReorgEndAbsITree_unfold_app {E : Effect} {R : Type}
    (A : LLBCSharp.RegionAbs) (links : List LLBCSharp.ProjReleaseLink)
    (pairs : List (LLBCSharp.Unnamed × LLBCSharp.SymId × LLBCSharp.Ty))
    (k_shr : LLBCSharp.ContITree E R) (ρ : LLBCSharp.SemEnv E) :
    LLBCSharp.applyReorgEndAbsITree A links pairs k_shr ρ =
      match ρ.getBack A.absId with
      | some backA =>
        ITree.bind (backA []) fun outVals =>
          let ρ₁ := LLBCSharp.bindEndAbsPairs outVals pairs 0 ρ
          match LLBCSharp.applyProjLinksITree (A.outSlotData.zip outVals) links ρ₁ with
          | some ρ₂ => k_shr ρ₂
          | none => ITree.ub
      | none => ITree.ub := rfl

private theorem arcAtomicSpec_hasBorrows :
    (arcSpec (.adt atomicI32Spec)).hasBorrows = Bool.false := rfl
private theorem arcAtomicSpec_containsRegion (r : LLBC.RegionVar) :
    LLBC.AdtSpec.containsRegion r (arcSpec (.adt atomicI32Spec)) = Bool.false := rfl
private theorem atomicI32Spec_hasBorrows :
    atomicI32Spec.hasBorrows = Bool.false := rfl
private theorem atomicI32Spec_containsRegion (r : LLBC.RegionVar) :
    LLBC.AdtSpec.containsRegion r atomicI32Spec = Bool.false := rfl
private theorem atomicI32Spec_mkSym (σ : LLBCSharp.SymId) :
    LLBCSharp.Val.mkSym σ (.adt atomicI32Spec) = .sym σ (.adt atomicI32Spec) := rfl

local macro "aa_llbc_simp" : conv =>
  `(conv|
    simp only [LeanDev.ITree.pure_eq_ret, LeanDev.ITree.bind_eq_bind,
      LeanDev.ITree.bind_ret, ITree_bind_pure, LeanDev.ITree.bind_later,
      LeanDev.ITree.bind_vis, LeanDev.ITree.bind_ret_right, LeanDev.ITree.bind_assoc,
      Nat.succ_eq_add_one, Nat.reduceAdd, Nat.add_zero, Nat.succ.injEq, Nat.reduceEqDiff,
      arcAtomicSpec_hasBorrows, arcAtomicSpec_containsRegion,
      atomicI32Spec_hasBorrows, atomicI32Spec_containsRegion, atomicI32Spec_mkSym,
      LLBCSharp.Ty.containsRegion, LLBCSharp.Ty.hasBorrows, LLBCSharp.Val.ty,
      LLBCSharp.projInputsMap, LLBCSharp.projInputs?, LLBCSharp.projInput?, Option.getD,
      LLBCSharp.projOutputAbs, LLBCSharp.mkStaticOutAbs, LLBCSharp.Val.mkSym,
      LLBCSharp.Val.expandShrLoansAux_sym, LLBCSharp.Val.expandShrLoansAux_symB,
      LLBCSharp.Val.expandShrLoansAux_lit, LLBCSharp.Val.expandShrLoansAux_bot,
      LLBCSharp.Val.expandShrLoansAux_pair, LLBCSharp.Val.expandShrLoansAux_left,
      LLBCSharp.Val.expandShrLoansAux_right, LLBCSharp.Val.expandShrLoansAux_mkSym,
      LLBCSharp.Val.findSharedLoan?, LLBCSharp.Val.expandShrLoansAux,
      LLBCSharp.absListLoanShrCount, LLBCSharp.valListLoanShrCount, LLBCSharp.Val.countLoanShrNodes,
      LLBCSharp.applyAssignITree, LLBCSharp.finalContITree,
      LLBCSharp.translateRvalITree, LLBCSharp.translateOperandITree,
      LLBCSharp.translatePlaceITree, LLBCSharp.translatePlaceUpdateITree,
      LLBCSharp.EvalArgsListITree, LLBCSharp.bindValSymsValITree,
      getVar_bindDefaultCallBacks, LLBCSharp.bindCallBacks,
      LLBCSharp.bindStaticCallBacks, LLBCSharp.lookupBacksITree,
      LLBCSharp.normalizeFinalBacks, LLBCSharp.normalizeBackIn,
      LLBCSharp.RegionAbs.isStatic, LLBCSharp.staticRegion,
      LLBCSharp.RegionAbs.inSlotData, LLBCSharp.RegionAbs.outSlotData,
      LLBCSharp.RegionAbs.borrowsMutData, LLBCSharp.RegionAbs.borrowMutDataTys,
      LLBCSharp.RegionAbs.projBorrowsData, LLBCSharp.AbsProj.projBorrowsSlotData?,
      LLBCSharp.Val.activeBorrowsMutData, LLBCSharp.defaultValOfDataTy,
      LLBCSharp.evalLitData, LLBCSharp.evalBinOpData, LLBCSharp.translateBinOpI,
      LLBCSharp.identKey, LLBCSharp.Place.rootVar,
      LLBCSharp.toSymbolicRval, LLBCSharp.toSymbolicOperand,
      LLBCSharp.toSymbolicPlace, LLBCSharp.toSymbolicField, LLBCSharp.toSymbolicLit,
      LLBCSharp.toSymbolicBinOp, LLBCSharp.toSymbolicFunDecl, LLBCSharp.toSymbolicVarTy,
      LLBCSharp.toSymbolicTy, LLBCSharp.Val.isBot,
      LLBCSharp.Val.expandShrLoans_lit, LLBCSharp.Val.expandShrLoans_rawPtr,
      LLBCSharp.Val.expandShrLoans_left, LLBCSharp.Val.expandShrLoans_right,
      LLBCSharp.Val.expandShrLoans_pair, LLBCSharp.Val.expandShrLoans_bot,
      LLBCSharp.Val.expandShrLoans_loanMut, LLBCSharp.Val.expandShrLoans_borrowMut,
      LLBCSharp.Val.expandShrLoans_loanShr, LLBCSharp.Val.expandShrLoans_borrowRes,
      LLBCSharp.Val.expandShrLoans_sym, LLBCSharp.Val.expandShrLoans_symB,
      LLBCSharp.Val.expandShrLoans_ignored, LLBCSharp.Val.expandShrLoans_mkSym,
      LLBCSharp.Val.expandShrLoans_borrowShr,
      LLBCSharp.SemEnv.getVar_setVar, LLBCSharp.SemEnv.getVar_setBack,
      LLBCSharp.SemEnv.getBack_setBack, LLBCSharp.SemEnv.getBack_setVar,
      LLBCSharp.FunDecl.hasNonStaticMutSignature, LLBCSharp.Ty.hasNonStaticMutBorrows,
      LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows,
      LLBCSharp.applyReorgEndAbsITree, LLBCSharp.bindEndAbsPairs,
      LLBCSharp.applyProjLinksITree, LLBCSharp.applyReorgEndShrLoanITree,
      LLBCSharp.translateValCoreITree, LLBCSharp.evalHoleITree,
      LLBCSharp.holeToITreeState, LLBCSharp.holeUpdateITree,
      LLBCSharp.synthesizeToAbsMutBorrowITree, LLBCSharp.synthesizeToAbsSharedLoanITree,
      LLBCSharp.synthesizeToAbsSymBITree, LLBCSharp.synthesizeToAbsWithBorrowsITree,
      LLBCSharp.synthesizeMergeAbsITree, LLBCSharp.synthesizeAbsPermITree,
      LLBCSharp.synthesizeAbsPermProjsITree, LLBCSharp.cancelProjOutTable,
      LLBCSharp.VarKey.prog.injEq, LLBCSharp.VarKey.sym.injEq, LLBCSharp.VarKey.anon.injEq,
      TypedVar.field, TypedVar.moved, TypedVar.copied, TypedVar.deref, TypedVar.borrowed,
      TypedVar.toPlace, TypedVar.name, TypedVar.ty, TypedVar.decl,
      Place.field, Place.moved, Place.copied, Place.deref, Place.borrowed,
      Var.of, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false,
      Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true, Nat.reduceBEq,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false,
      _root_.eq_self, _root_.and_self, beq_self_eq_true, decide_true, decide_false, decide_eq_true_eq, Function.comp,
      List.length_cons, List.length_nil, List.range', List.nil_append, List.cons_append, List.append_nil,
      List.beq, List.filter, List.filterMap, List.flatMap, List.flatten,
      List.append, List.find?, List.findSome?, Option.any,
      List.isEmpty, List.foldl, List.foldr, List.map, List.zip, List.zipWith, List.any,
      bne, BEq.beq, ↓reduceIte])

private theorem aaCasAdd_params :
    (LLBCSharp.toSymbolicFunDecl aaCasAddDecl).params =
      [("env", LLBCSharp.toSymbolicTy arcAtomicTy), ("delta", .int)] := rfl
private theorem aaCasAdd_regions : (LLBCSharp.toSymbolicFunDecl aaCasAddDecl).regions = [] := rfl
private theorem aaCasAdd_retVar : (LLBCSharp.toSymbolicFunDecl aaCasAddDecl).retVar = aaRetA := rfl
private theorem aaCasAdd_retTy :
    (LLBCSharp.toSymbolicFunDecl aaCasAddDecl).retTy = LLBCSharp.toSymbolicTy arcAtomicTy := rfl
private theorem aaCasAdd_hasMut :
    (LLBCSharp.toSymbolicFunDecl aaCasAddDecl).hasNonStaticMutSignature = Bool.false := rfl
private theorem aaCasAdd_d_params : aaCasAddDecl.params = [aaEnv.decl, aaDelta.decl] := rfl
private theorem aaCasAdd_d_regions : aaCasAddDecl.regions = [] := rfl
private theorem aaCasAdd_d_retVar : aaCasAddDecl.retVar = aaRetA := rfl
private theorem aaCasAdd_d_retTy : aaCasAddDecl.retTy = arcAtomicTy := rfl

private theorem aaWorker_params :
    (LLBCSharp.toSymbolicFunDecl aaWorkerDecl).params =
      [("env", LLBCSharp.toSymbolicTy arcAtomicTy)] := rfl
private theorem aaWorker_regions : (LLBCSharp.toSymbolicFunDecl aaWorkerDecl).regions = [] := rfl
private theorem aaWorker_retVar : (LLBCSharp.toSymbolicFunDecl aaWorkerDecl).retVar = aaRetU := rfl
private theorem aaWorker_retTy : (LLBCSharp.toSymbolicFunDecl aaWorkerDecl).retTy = .unit := rfl
private theorem aaWorker_hasMut :
    (LLBCSharp.toSymbolicFunDecl aaWorkerDecl).hasNonStaticMutSignature = Bool.false := rfl
private theorem aaWorker_d_params : aaWorkerDecl.params = [aaEnv.decl] := rfl
private theorem aaWorker_d_regions : aaWorkerDecl.regions = [] := rfl
private theorem aaWorker_d_retVar : aaWorkerDecl.retVar = aaRetU := rfl
private theorem aaWorker_d_retTy : aaWorkerDecl.retTy = .unit := rfl

private theorem aaMainTail_params :
    (LLBCSharp.toSymbolicFunDecl aaMainTailDecl).params =
      [("a", LLBCSharp.toSymbolicTy arcAtomicTy),
       ("jh", LLBCSharp.toSymbolicTy (.adt (joinHandleSpec .unit)))] := rfl
private theorem aaMainTail_regions : (LLBCSharp.toSymbolicFunDecl aaMainTailDecl).regions = [] := rfl
private theorem aaMainTail_retVar : (LLBCSharp.toSymbolicFunDecl aaMainTailDecl).retVar = aaRes := rfl
private theorem aaMainTail_retTy : (LLBCSharp.toSymbolicFunDecl aaMainTailDecl).retTy = .int := rfl
private theorem aaMainTail_hasMut :
    (LLBCSharp.toSymbolicFunDecl aaMainTailDecl).hasNonStaticMutSignature = Bool.false := rfl
private theorem aaMainTail_d_params : aaMainTailDecl.params = [aaA.decl, aaJh.decl] := rfl
private theorem aaMainTail_d_regions : aaMainTailDecl.regions = [] := rfl
private theorem aaMainTail_d_retVar : aaMainTailDecl.retVar = aaRes := rfl
private theorem aaMainTail_d_retTy : aaMainTailDecl.retTy = .int := rfl

private theorem aaMain_params : (LLBCSharp.toSymbolicFunDecl aaMainDecl).params = [] := rfl
private theorem aaMain_regions : (LLBCSharp.toSymbolicFunDecl aaMainDecl).regions = [] := rfl
private theorem aaMain_retVar : (LLBCSharp.toSymbolicFunDecl aaMainDecl).retVar = aaRes := rfl
private theorem aaMain_retTy : (LLBCSharp.toSymbolicFunDecl aaMainDecl).retTy = .int := rfl
private theorem aaMain_hasMut :
    (LLBCSharp.toSymbolicFunDecl aaMainDecl).hasNonStaticMutSignature = Bool.false := rfl
private theorem aaMain_d_params : aaMainDecl.params = [] := rfl
private theorem aaMain_d_regions : aaMainDecl.regions = [] := rfl
private theorem aaMain_d_retVar : aaMainDecl.retVar = aaRes := rfl
private theorem aaMain_d_retTy : aaMainDecl.retTy = .int := rfl

private theorem atomicNew_hasMut : atomicNewExtern.sig.toSymbolicStub.hasNonStaticMutSignature = Bool.false := by
  rw [atomicNewExtern_sig]; decide
private theorem atomicLoad_hasMut : atomicLoadExtern.sig.toSymbolicStub.hasNonStaticMutSignature = Bool.false := by
  rw [atomicLoadExtern_sig]; decide
private theorem arcNewAa_hasMut : arcNewAaExtern.sig.toSymbolicStub.hasNonStaticMutSignature = Bool.false := by
  rw [arcNewAaExtern_sig]; decide
private theorem arcCloneAa_hasMut : arcCloneAaExtern.sig.toSymbolicStub.hasNonStaticMutSignature = Bool.false := by
  rw [arcCloneAaExtern_sig]; decide
private theorem arcDerefAa_hasMut : arcDerefAaExtern.sig.toSymbolicStub.hasNonStaticMutSignature = Bool.false := by
  rw [arcDerefAaExtern_sig]; decide
private theorem arcDropAa_hasMut : arcDropAaExtern.sig.toSymbolicStub.hasNonStaticMutSignature = Bool.false := by
  rw [arcDropAaExtern_sig]; decide
private theorem spawnAaWorker_hasMut : spawnAaWorkerExtern.sig.toSymbolicStub.hasNonStaticMutSignature = Bool.false := by
  rw [spawnAaWorkerExtern_sig]; decide
private theorem joinUnitAa_hasMut : joinUnitAaExtern.sig.toSymbolicStub.hasNonStaticMutSignature = Bool.false := by
  rw [joinUnitAaExtern_sig]; decide

local macro "aa_step_conv" : conv =>
  `(conv|
    ((try dsimp only [LLBCSharp.toSymbolicFunDecl, Ergonomics.i, Ergonomics.u, Ergonomics.b,
       aaEnv, aaDelta, aaRetA, aaCur, aaDes, aaOk, aaX, aaR, aaRa, aaDu, aaRetU,
       aaAt0, aaA, aaAcl, aaJh, aaOpt, aaRes, arcAtomicTy,
       List.range', List.zip, List.map, List.flatMap, List.foldl, List.foldr]);
     (try simp only [Var.of, TypedVar.name, TypedVar.decl,
       aaCasAdd_params, aaCasAdd_regions, aaCasAdd_retVar, aaCasAdd_retTy, aaCasAdd_hasMut,
       aaCasAdd_d_params, aaCasAdd_d_regions, aaCasAdd_d_retVar, aaCasAdd_d_retTy,
       aaWorker_params, aaWorker_regions, aaWorker_retVar, aaWorker_retTy, aaWorker_hasMut,
       aaWorker_d_params, aaWorker_d_regions, aaWorker_d_retVar, aaWorker_d_retTy,
       aaMainTail_params, aaMainTail_regions, aaMainTail_retVar, aaMainTail_retTy, aaMainTail_hasMut,
       aaMainTail_d_params, aaMainTail_d_regions, aaMainTail_d_retVar, aaMainTail_d_retTy,
       aaMain_params, aaMain_regions, aaMain_retVar, aaMain_retTy, aaMain_hasMut,
       aaMain_d_params, aaMain_d_regions, aaMain_d_retVar, aaMain_d_retTy,
       atomicNewExtern_sig, atomicLoadExtern_sig, atomicCasExtern_sig,
       arcNewAaExtern_sig, arcCloneAaExtern_sig, arcDerefAaExtern_sig, arcDropAaExtern_sig,
       spawnAaWorkerExtern_sig, joinUnitAaExtern_sig,
       arcNewSigOf, arcCloneSigOf, arcDerefSigOf, arcDropSigOf,
       atomicNewSig, atomicLoadSig, atomicCasSig, spawnJoinableSig, joinSig,
       LLBC.FunSig.toSymbolicStub_name, LLBC.FunSig.toSymbolicStub_regions,
       LLBC.FunSig.toSymbolicStub_params, LLBC.FunSig.toSymbolicStub_retTy,
       LLBC.FunSig.toSymbolicStub_emitBack,
       LLBCSharp.FunDecl.initSymState_abs,
       ITree_bind_pure]);
     (try aa_llbc_simp)))

local macro "aa_advance" : tactic =>
  `(tactic|
    (repeat (first
       | (aa_guard_is_wp; (first | rw [wp_eq_wpWith] | rw [wpWithAbort_false_eq_wpWith]))
       | (amj_guard_post_reorg; amj_progress (first | (conv => arg 2; arg 4; amj_reduce_post_reorg) | (conv => arg 1; arg 4; amj_reduce_post_reorg)))
       | (amj_guard_head LLBCSharp.applyReorgEndShrLoanITree; iapply wpWith_endShrLoan_wp)
       | (amj_guard_head LLBCSharp.applyReorgEndAbsITree;
          amj_progress
            (first
              | (iapply wpWith_endAbs_ret_nil; isplitl []; next => ipureintro; rfl)
              | (iapply wpWith_endAbs_abs; iintro %k_adv %hk_adv;
                 (first | (conv => arg 2; arg 4; dsimp only [unfoldEndAbsBody]; simp only [LLBCSharp.bindDefaultCallBacks, LLBC.FunSig.toSymbolicStub_regions, LLBC.FunSig.toSymbolicStub_retTy, LLBC.FunSig.toSymbolicStub_params, spawnJoinableSig, arcCloneAaExtern_sig, arcCloneSigOf, arcNewAaExtern_sig, arcNewSigOf, LLBCSharp.mkStaticOutAbs, LLBCSharp.projOutputAbs, LLBCSharp.projInputsMap, List.range']; aa_step_conv)
                        | (conv => arg 1; arg 4; dsimp only [unfoldEndAbsBody]; simp only [LLBCSharp.bindDefaultCallBacks, LLBC.FunSig.toSymbolicStub_regions, LLBC.FunSig.toSymbolicStub_retTy, LLBC.FunSig.toSymbolicStub_params, spawnJoinableSig, arcCloneAaExtern_sig, arcCloneSigOf, arcNewAaExtern_sig, arcNewSigOf, LLBCSharp.mkStaticOutAbs, LLBCSharp.projOutputAbs, LLBCSharp.projInputsMap, List.range']; aa_step_conv));
                 (try (first | (conv => arg 2; arg 4; dsimp +zetaDelta only [LLBCSharp.applyProjLinksITree, LLBCSharp.bindEndAbsPairs])
                             | (conv => arg 1; arg 4; dsimp +zetaDelta only [LLBCSharp.applyProjLinksITree, LLBCSharp.bindEndAbsPairs])));
                 (try simp only [hk_adv]); (try clear hk_adv k_adv))))
       | (amj_guard_head LLBCSharp.applyCallSymbolicITree;
          iapply wpWith_callSymbolic_wp;
          (try (first | (conv => arg 2; arg 4; dsimp +zetaDelta only) | (conv => arg 1; arg 4; dsimp +zetaDelta only))))
       | (amj_guard_beta_let;
          amj_progress
            (first
              | (conv => arg 2; arg 4; dsimp +zetaDelta only [LLBCSharp.applyProjLinksITree, LLBCSharp.bindEndAbsPairs])
              | (conv => arg 1; arg 4; dsimp +zetaDelta only [LLBCSharp.applyProjLinksITree, LLBCSharp.bindEndAbsPairs])))
       | (aa_guard_bind_not_later;
          amj_progress
            (iapply wpWith_bind_abs; iintro %k_adv %hk_adv;
             (first
               | ((first
                     | (conv => arg 2; arg 4; arg 1; fast_whnf_to_ret; (try dsimp only [LLBCSharp.evalLitData, LLBCSharp.toSymbolicLit, Ergonomics.i, Ergonomics.u, Ergonomics.b]))
                     | (conv => arg 1; arg 4; arg 1; fast_whnf_to_ret; (try dsimp only [LLBCSharp.evalLitData, LLBCSharp.toSymbolicLit, Ergonomics.i, Ergonomics.u, Ergonomics.b])));
                  (first
                    | ((first | iapply wpWith_bind_ret_wp | iapply wpWith_bind_pure_wp);
                       (try simp only [hk_adv]); (try clear hk_adv k_adv);
                       (try (first | (conv => arg 2; arg 4; dsimp +zetaDelta only) | (conv => arg 1; arg 4; dsimp +zetaDelta only))))
                    | (rw [LeanDev.ITree.bind_assoc];
                       (try simp only [hk_adv]); (try clear hk_adv k_adv))))
               | ((first | (conv => arg 2; arg 4; arg 1; aa_step_conv) | (conv => arg 1; arg 4; arg 1; aa_step_conv));
                  (first | iapply wpWith_bind_ret_wp | iapply wpWith_bind_pure_wp);
                  (try (first | (conv => arg 2; arg 4; dsimp +zetaDelta only) | (conv => arg 1; arg 4; dsimp +zetaDelta only)));
                  (try simp only [hk_adv]); (try clear hk_adv k_adv)))))
       | (amj_guard_head LLBCSharp.bindValSymsValITree;
          amj_progress
            (first
              | iapply wpWith_bindValSymsVal_sym
              | (iapply wpWith_bindValSymsVal_abs; iintro %k_adv %hk_adv;
                 (first | (conv => arg 2; arg 4; aa_step_conv) | (conv => arg 1; arg 4; aa_step_conv));
                 (try simp only [hk_adv]); (try clear hk_adv k_adv))))
       | (amj_guard_head LLBCSharp.applyAssignITree;
          amj_progress
            (iapply wpWith_applyAssign_abs; iintro %k_adv %hk_adv;
             (first | (conv => arg 2; arg 4; aa_step_conv) | (conv => arg 1; arg 4; aa_step_conv));
             (try simp only [hk_adv]); (try clear hk_adv k_adv)))
       | (amj_guard_head ite;
          amj_progress
            (first
              | (conv => arg 2; arg 4; mc_reduce_ite)
              | (conv => arg 1; arg 4; mc_reduce_ite)))
       | (aa_guard_ite_tree;
          (first
            | iapply (wpWith_if_bool_true (val_bot_isBot _))
            | iapply (wpWith_if_bool_false aaCasAdd_hasMut)
            | iapply (wpWith_if_bool_false aaWorker_hasMut)
            | iapply (wpWith_if_bool_false aaMainTail_hasMut)
            | iapply (wpWith_if_bool_false aaMain_hasMut)
            | iapply (wpWith_if_bool_false atomicNew_hasMut)
            | iapply (wpWith_if_bool_false atomicLoad_hasMut)
            | iapply (wpWith_if_bool_false arcNewAa_hasMut)
            | iapply (wpWith_if_bool_false arcCloneAa_hasMut)
            | iapply (wpWith_if_bool_false arcDerefAa_hasMut)
            | iapply (wpWith_if_bool_false arcDropAa_hasMut)
            | iapply (wpWith_if_bool_false spawnAaWorker_hasMut)
            | iapply (wpWith_if_bool_false joinUnitAa_hasMut)
            | iapply (wpWith_if_bool_true rfl)
            | iapply (wpWith_if_bool_false rfl)))
       | (amj_guard_head ITree.ret; iapply wpWith_ret_wp)
       | (amj_guard_head Pure.pure; iapply wpWith_pure_wp)
       | (amj_guard_match;
          amj_progress
            (first
              | (conv => arg 2; arg 4; dsimp +zetaDelta only [LLBCSharp.applyProjLinksITree, LLBCSharp.bindEndAbsPairs])
              | (conv => arg 1; arg 4; dsimp +zetaDelta only [LLBCSharp.applyProjLinksITree, LLBCSharp.bindEndAbsPairs])
              | (conv => arg 2; arg 4; arg 2; aa_step_conv)
              | (conv => arg 1; arg 4; arg 2; aa_step_conv)))
       | (amj_guard_head LLBCSharp.finalContITree; amj_progress (first | (conv => arg 2; arg 4; aa_step_conv) | (conv => arg 1; arg 4; aa_step_conv)))
       | amj_progress (first | (conv => arg 2; arg 4; aa_expose_head) | (conv => arg 1; arg 4; aa_expose_head)))))

private theorem wp_aa_cas_add_step {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (p0 : Nat × Nat) (aid : Nat) (γ_w γ_m : GName)
    (Φ : LLBCSharp.FnOutcome SpecE → IProp GF) :
    inv userAtomicN (aaAtomicInv (GF := GF) aid γ_w γ_m) -∗
      ArcCtx (.adt atomicI32Spec) p0.1 (.adt "AtomicI32" (.nat aid)) -∗
      (γ_m ↪VAR{DFrac.own (Qp.half 1)} (0 : Int)) -∗
      ((γ_m ↪VAR{DFrac.own (Qp.half 1)} ((0 : Int) + 20)) -∗
        Φ (.inl (.adt "Arc" (.prod (.nat p0.1) (.nat p0.2)), []))) -∗
      wpWith (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤ iprop(False)
        (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl aaCasAddDecl) aa_cas_add
          [.adt "Arc" (.prod (.nat p0.1) (.nat p0.2)), .lit (.int 20)]) Φ := by
  iintro #Hinv #Harc Hm Hcont
  have hwrap_cas :
      LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl aaCasAddDecl) aa_cas_add
        [.adt "Arc" (.prod (.nat p0.1) (.nat p0.2)), .lit (.int 20)] =
      ITree.bind (aa_cas_add (p0, (20 : Int))) fun r =>
        .ret (.inl (.adt "Arc" (.prod (.nat r.1) (.nat r.2)), [])) :=
    LLBCSharp.wrapFnToSem_toDataTuple_tier1_noUnwind
      (LLBCSharp.toSymbolicFunDecl aaCasAddDecl) aa_cas_add rfl
      ((p0, (20 : Int)) : LLBCSharp.EraseTuple ((LLBCSharp.toSymbolicFunDecl aaCasAddDecl).params.map Prod.snd))
      (aa_cas_add_noUnwind ((p0, (20 : Int)) : LLBCSharp.EraseTuple ((LLBCSharp.toSymbolicFunDecl aaCasAddDecl).params.map Prod.snd)))
  rw [hwrap_cas]
  wp_bind
  have hcas := wp_aa_cas_add (GF := GF) fnEnv γt p0 aid γ_w γ_m true 0 20
  simp only [↓reduceIte] at hcas
  wp_apply hcas $$ Hinv Harc Hm
  iintro %res_cas ⟨%hres_cas, Hm'⟩
  subst res_cas
  itree_steps
  iapply Hcont $$ Hm'

private theorem wp_aa_join_step {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (jid : Nat) (γ_w : GName)
    (Φ_child : Option LLBC.DataVal → IProp GF)
    (Φ : LLBCSharp.FnOutcome SpecE → IProp GF) :
    joinToken jid .unit Φ_child -∗
      (∀ opt_r : Option (LLBCSharp.eraseDataTy (LLBC.eraseTyDataLLBC .unit)),
        Φ_child (opt_r.map (LLBC.toDataValD (LLBC.eraseTyDataLLBC .unit))) -∗
          iprop(∃ r_j : LLBCSharp.eraseDataTy (LLBC.eraseTyDataLLBC .unit), ⌜opt_r = some r_j⌝ ∗
            (γ_w ↪VAR{DFrac.own (Qp.half 1)} (12 : Int)))) -∗
      (∀ r_j : LLBCSharp.eraseDataTy (LLBC.eraseTyDataLLBC .unit),
        (γ_w ↪VAR{DFrac.own (Qp.half 1)} (12 : Int)) -∗
          Φ (.inl (LLBC.toDataValD (LLBC.eraseTyDataLLBC .unit) r_j, []))) -∗
      wpWith (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤ iprop(False)
        (joinUnitAaExtern.fSem [.adt "JoinHandle" (.nat jid)]) Φ := by
  iintro Htok Hjoin_elim Hcont
  dsimp only [joinUnitAaExtern, joinExtern, joinSem]
  wp_bind
  wp_apply (wp_arc_join fnEnv γt jid .unit Φ_child) $$ Htok
  iintro %opt_r HΦ_c
  icases Hjoin_elim $$ %opt_r HΦ_c with ⟨%r_j, %hopt_eq, Hw'⟩
  subst hopt_eq
  dsimp only [Option.map]
  itree_steps
  iapply Hcont $$ %r_j Hw'

private theorem wp_aa_atomic_load_step {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (aid : Nat) (γ_w γ_m : GName)
    (Φ : LLBCSharp.FnOutcome SpecE → IProp GF) :
    inv userAtomicN (aaAtomicInv (GF := GF) aid γ_w γ_m) -∗
      (γ_w ↪VAR{DFrac.own (Qp.half 1)} (12 : Int)) -∗
      (γ_m ↪VAR{DFrac.own (Qp.half 1)} ((0 : Int) + 20)) -∗
      Φ (.inl (.lit (.int 42), [])) -∗
      wpWith (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤ iprop(False)
        (atomicLoadExtern.fSem [.adt "AtomicI32" (.nat aid)]) Φ := by
  iintro #Hinv Hw' Hm' Hcont
  have hload_sem :
      atomicLoadExtern.fSem [.adt "AtomicI32" (.nat aid)] =
        ITree.bind (SpecE.call "atomic" "load" [.adt "AtomicI32" (.nat aid)] (.data .int))
          fun r => .ret (.inl (.lit (.int r), [])) :=
    LLBCSharp.wrapFnToSem_toDataTuple_tier1_noUnwind
      atomicLoadSig.toSymbolicStub atomicLoadFn rfl
      (aid : LLBCSharp.EraseTuple (atomicLoadSig.toSymbolicStub.params.map Prod.snd))
      (atomicLoadFn_noUnwind (aid : LLBCSharp.EraseTuple (atomicLoadSig.toSymbolicStub.params.map Prod.snd)))
  rw [hload_sem]
  wp_bind
  have hload_ex := wp_aa_atomic_load_exact (GF := GF) fnEnv γt aid γ_w γ_m
  rw [show (20 : Int) = (0 : Int) + 20 from rfl] at hload_ex
  wp_apply hload_ex $$ Hinv Hw' Hm'
  iintro %v_load ⟨%hv_load, _Hw, _Hm⟩
  subst hv_load
  itree_steps
  iexact Hcont

private theorem wp_aa_arc_deref_step {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (p0 : Nat × Nat) (aid : Nat)
    (Φ : LLBCSharp.FnOutcome SpecE → IProp GF) :
    ArcCtx (.adt atomicI32Spec) p0.1 (.adt "AtomicI32" (.nat aid)) -∗
      Φ (.inl (.adt "AtomicI32" (.nat aid), [])) -∗
      wpWith (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤ iprop(False)
        (arcDerefAaExtern.fSem [.adt "Arc" (.prod (.nat p0.1) (.nat p0.2))]) Φ := by
  iintro #Harc Hcont
  wp_apply_wand (wp_arc_deref_extern fnEnv γt (.adt atomicI32Spec) rfl "arc_deref_aa"
      p0 (.adt "AtomicI32" (.nat aid)) (.adt rfl (.nat aid))) $$ Harc
  iintro %r_d %hr_d; subst hr_d; iexact Hcont

private theorem wp_aa_arc_drop_step {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (p0 : Nat × Nat) (aid : Nat)
    (Φ : LLBCSharp.FnOutcome SpecE → IProp GF) :
    ArcCtx (.adt atomicI32Spec) p0.1 (.adt "AtomicI32" (.nat aid)) -∗
      Φ (.inl (.lit .unit, [])) -∗
      wpWith (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤ iprop(False)
        (arcDropAaExtern.fSem [.adt "Arc" (.prod (.nat p0.1) (.nat p0.2))]) Φ := by
  iintro #Harc Hcont
  wp_apply_wand (wp_arc_drop_extern fnEnv γt (.adt atomicI32Spec) "arc_drop_aa"
      p0 (.adt "AtomicI32" (.nat aid)) (.adt rfl (.nat aid)) rfl) $$ Harc
  iintro %res_dr %hres_dr; subst hres_dr; iexact Hcont

private theorem wp_aa_main_tail {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (p0 : Nat × Nat) (aid jid : Nat) (γ_w γ_m : GName)
    (Φ_child : Option LLBC.DataVal → IProp GF) :
    inv userAtomicN (aaAtomicInv (GF := GF) aid γ_w γ_m) -∗
      ArcCtx (.adt atomicI32Spec) p0.1 (.adt "AtomicI32" (.nat aid)) -∗
      (γ_m ↪VAR{DFrac.own (Qp.half 1)} (0 : Int)) -∗
      joinToken jid .unit Φ_child -∗
      (∀ opt_r : Option (LLBCSharp.eraseDataTy (LLBC.eraseTyDataLLBC .unit)),
        Φ_child (opt_r.map (LLBC.toDataValD (LLBC.eraseTyDataLLBC .unit))) -∗
          iprop(∃ r_j : LLBCSharp.eraseDataTy (LLBC.eraseTyDataLLBC .unit), ⌜opt_r = some r_j⌝ ∗
            (γ_w ↪VAR{DFrac.own (Qp.half 1)} (12 : Int)))) -∗
      LeanDev.ITree.Iris.wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (aaMainTailSem [.adt "Arc" (.prod (.nat p0.1) (.nat p0.2)), .adt "JoinHandle" (.nat jid)])
        (fun r => iprop(⌜r = .inl (.lit (.int 42), [])⌝)) := by
  iintro #Hinv #Harc Hm Htok Hjoin_elim
  (first | rw [wp_eq_wpWith] | rw [wpWithAbort_false_eq_wpWith])
  aa_advance
  (try (first | (conv => arg 2; arg 4; amj_reduce_opt_match) | (conv => arg 1; arg 4; amj_reduce_opt_match)))
  iapply wpWith_bind_abs; iintro %k_1 %hk_1
  (try rw [LeanDev.ITree.bind_later])
  (try (rw [LeanDev.ITree.Iris.wpWith_later]; imodintro; inext))
  rw [LeanDev.ITree.Iris.wpWith_bind_eq]
  iapply (wp_aa_cas_add_step fnEnv γt p0 aid γ_w γ_m) $$ Hinv Harc Hm [Htok Hjoin_elim]
  iintro Hm'
  try dsimp only
  rw [hk_1]; clear hk_1 k_1
  aa_advance
  (try (first | (conv => arg 2; arg 4; amj_reduce_opt_match) | (conv => arg 1; arg 4; amj_reduce_opt_match)))
  iapply wpWith_bind_abs; iintro %k_2 %hk_2
  (try rw [LeanDev.ITree.bind_later])
  (try (rw [LeanDev.ITree.Iris.wpWith_later]; imodintro; inext))
  rw [LeanDev.ITree.Iris.wpWith_bind_eq]
  iapply (wp_aa_join_step fnEnv γt jid γ_w Φ_child) $$ Htok Hjoin_elim [Hm']
  iintro %r_j Hw'
  try dsimp only
  rw [hk_2]; clear hk_2 k_2
  aa_advance
  (try (first | (conv => arg 2; arg 4; amj_reduce_opt_match) | (conv => arg 1; arg 4; amj_reduce_opt_match)))
  iapply wpWith_bind_abs; iintro %k_3 %hk_3
  (try rw [LeanDev.ITree.bind_later])
  (try (rw [LeanDev.ITree.Iris.wpWith_later]; imodintro; inext))
  rw [LeanDev.ITree.Iris.wpWith_bind_eq]
  try rw [show LLBCSharp.wrapFnToSem (arcDerefSigOf (.adt atomicI32Spec) "arc_deref_aa").toSymbolicStub arcDerefAaFn =
      arcDerefAaExtern.fSem from rfl]
  iapply (wp_aa_arc_deref_step fnEnv γt p0 aid) $$ Harc [Hm' Hw']
  try dsimp only
  rw [hk_3]; clear hk_3 k_3
  aa_advance
  (try (first | (conv => arg 2; arg 4; amj_reduce_opt_match) | (conv => arg 1; arg 4; amj_reduce_opt_match)))
  iapply wpWith_bind_abs; iintro %k_4 %hk_4
  (try rw [LeanDev.ITree.bind_later])
  (try (rw [LeanDev.ITree.Iris.wpWith_later]; imodintro; inext))
  rw [LeanDev.ITree.Iris.wpWith_bind_eq]
  iapply (wp_aa_atomic_load_step fnEnv γt aid γ_w γ_m) $$ Hinv Hw' Hm' []
  try dsimp only
  rw [hk_4]; clear hk_4 k_4
  aa_advance
  (try (first | (conv => arg 2; arg 4; amj_reduce_opt_match) | (conv => arg 1; arg 4; amj_reduce_opt_match)))
  iapply wpWith_bind_abs; iintro %k_5 %hk_5
  (try rw [LeanDev.ITree.bind_later])
  (try (rw [LeanDev.ITree.Iris.wpWith_later]; imodintro; inext))
  rw [LeanDev.ITree.Iris.wpWith_bind_eq]
  try rw [show LLBCSharp.wrapFnToSem (arcDropSigOf (.adt atomicI32Spec) "arc_drop_aa").toSymbolicStub arcDropAaFn =
      arcDropAaExtern.fSem from rfl]
  iapply (wp_aa_arc_drop_step fnEnv γt p0 aid) $$ Harc []
  try dsimp only
  rw [hk_5]; clear hk_5 k_5
  aa_advance
  try erw [ite_self]
  try rw [ITree_pure_eq_ret]
  try itree_steps
  try imodintro
  try (ipureintro; (first | rfl | simp))

private theorem wp_aa_atomic_new_step {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (Φ : LLBCSharp.FnOutcome SpecE → IProp GF) :
    (∀ (aid : Nat) (γ_w γ_m : GName),
      inv userAtomicN (aaAtomicInv (GF := GF) aid γ_w γ_m) -∗
        (γ_w ↪VAR{DFrac.own (Qp.half 1)} (0 : Int)) -∗
        (γ_m ↪VAR{DFrac.own (Qp.half 1)} (0 : Int)) -∗
        Φ (.inl (.adt "AtomicI32" (.nat aid), []))) -∗
      wpWith (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤ iprop(False)
        (atomicNewExtern.fSem [.lit (.int 10)]) Φ := by
  iintro Hcont
  have hnew :
      atomicNewExtern.fSem [.lit (.int 10)] =
        ITree.bind (SpecE.call "atomic" "new" [.lit (.int 10)] (.data (.adt "AtomicI32" .nat)))
          fun aid => .ret (.inl (.adt "AtomicI32" (.nat aid), [])) :=
    LLBCSharp.wrapFnToSem_toDataTuple_tier1_noUnwind
      atomicNewSig.toSymbolicStub atomicNewFn rfl
      ((10 : Int) : LLBCSharp.EraseTuple (atomicNewSig.toSymbolicStub.params.map Prod.snd))
      (atomicNewFn_noUnwind ((10 : Int) : LLBCSharp.EraseTuple (atomicNewSig.toSymbolicStub.params.map Prod.snd)))
  rw [hnew]
  wp_bind
  erw [MagicSpecs.wpWith_specE_call]
  conv => arg 2; arg 1; dsimp only [arcDemoMSpecs]
  wp_apply (MagicSpecs.ofDomainsFix_base arcDemoBase (arcSpawnExtra fnEnv) γt)
  dsimp only [arcDemoBase, atomicMagicSpecs, atomicLifeSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare]
  simp only [show ¬ (("atomic" : String) = "cell") by decide, _root_.true_or, ↓reduceIte]
  erw [show atomicLifeHoare ⟨"atomic", "new", [.lit (.int 10)], none, .data (.adt "AtomicI32" .nat)⟩ =
      { Idx := Unit, Pre := fun _ => iprop(True), Post := fun _ (aid : Nat) => atomicModel aid 10 } from rfl]
  imodintro; iexists (); isplit; · ipureintro; trivial
  iintro %aid Hat0
  imodintro
  itree_steps
  imod (_root_.Iris.ghost_var_alloc (GF := GF) (0 : Int)) with ⟨%γ_w, Hw⟩
  imod (_root_.Iris.ghost_var_alloc (GF := GF) (0 : Int)) with ⟨%γ_m, Hm⟩
  icases (ghost_var_split_half γ_w 0).mp $$ Hw with ⟨Hw_inv, Hw_own⟩
  icases (ghost_var_split_half γ_m 0).mp $$ Hm with ⟨Hm_inv, Hm_own⟩
  imod (inv_alloc userAtomicN ⊤ (aaAtomicInv (GF := GF) aid γ_w γ_m)) $$ [Hat0 Hw_inv Hm_inv] with #Hinv
  · inext; iunfold aaAtomicInv; iexists 10, 0, 0; isplit; · ipureintro; rfl
    iframe Hat0 Hw_inv Hm_inv
  imodintro
  iapply Hcont $$ %aid %γ_w %γ_m Hinv Hw_own Hm_own

private theorem wp_aa_spawn_worker_step {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (hworker : fnEnv "aa_worker" = some (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl aaWorkerDecl) aa_worker))
    (p_cl : Nat × Nat) (aid : Nat) (γ_w γ_m : GName)
    (Φ_child : Option LLBC.DataVal → IProp GF)
    (hΦ_child : Φ_child = fun opt => match opt with
      | none => iprop(False)
      | some _ => iprop(γ_w ↪VAR{.own (1 : Qp).half} (12 : Int)))
    (Φ : LLBCSharp.FnOutcome SpecE → IProp GF) :
    inv userAtomicN (aaAtomicInv (GF := GF) aid γ_w γ_m) -∗
      ArcCtx (.adt atomicI32Spec) p_cl.1 (.adt "AtomicI32" (.nat aid)) -∗
      (γ_w ↪VAR{DFrac.own (Qp.half 1)} (0 : Int)) -∗
      (∀ jid : Nat, joinToken jid .unit Φ_child -∗ Φ (.inl (.adt "JoinHandle" (.nat jid), []))) -∗
      wpWith (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤ iprop(False)
        (spawnAaWorkerExtern.fSem [.adt "Arc" (.prod (.nat p_cl.1) (.nat p_cl.2))]) Φ := by
  iintro #Hinv #Harc_cl Hw_own Hcont
  subst hΦ_child
  dsimp only [spawnAaWorkerExtern, spawnJoinableExtern, spawnJoinableSem]
  wp_bind
  wp_apply (wp_arc_spawn_joinable fnEnv γt "aa_worker"
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl aaWorkerDecl) aa_worker)
      (.adt "Arc" (.prod (.nat p_cl.1) (.nat p_cl.2))) .unit
      (fun opt => match opt with
        | none => iprop(False)
        | some _ => iprop(γ_w ↪VAR{.own (1 : Qp).half} (12 : Int))) hworker) $$ [Hw_own]
  · iintro %γt_child !>
    have hwrap_eq :
        LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl aaWorkerDecl)
          aa_worker [.adt "Arc" (.prod (.nat p_cl.1) (.nat p_cl.2))] =
        ITree.bind (aa_worker p_cl) fun _ => .ret (.inl (.unit, [])) :=
      LLBCSharp.wrapFnToSem_toDataTuple_tier1_noUnwind
        (LLBCSharp.toSymbolicFunDecl aaWorkerDecl) aa_worker rfl
        (p_cl : LLBCSharp.EraseTuple ((LLBCSharp.toSymbolicFunDecl aaWorkerDecl).params.map Prod.snd))
        (aa_worker_noUnwind (p_cl : LLBCSharp.EraseTuple ((LLBCSharp.toSymbolicFunDecl aaWorkerDecl).params.map Prod.snd)))
    rw [hwrap_eq]
    wp_bind
    iapply (LeanDev.ITree.Iris.wpWith_wand
      (Φ₁ := fun _ : PUnit => iprop(γ_w ↪VAR{.own (1 : Qp).half} (12 : Int)))) $$ [] [Hw_own]
    · iintro %_ Hw'
      itree_steps
      iexact Hw'
    · iapply (wp_aa_worker fnEnv γt_child p_cl aid γ_w γ_m) $$ Hinv Harc_cl Hw_own
  iintro %jid Htok_join
  itree_steps
  iapply Hcont $$ %jid Htok_join

private theorem wp_aa_main {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (hworker : fnEnv "aa_worker" = some (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl aaWorkerDecl) aa_worker)) :
    ⊢@{IProp GF}
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (aaMainSem [])
        (fun r => iprop(⌜Sum.casesOn r (fun ret => ret.1 = .lit (.int 42)) (fun _ => False)⌝)) := by
  istart
  (first | rw [wp_eq_wpWith] | rw [wpWithAbort_false_eq_wpWith])
  aa_advance
  (try (first | (conv => arg 2; arg 4; amj_reduce_opt_match) | (conv => arg 1; arg 4; amj_reduce_opt_match)))
  iapply wpWith_bind_abs; iintro %k_1 %hk_1
  (try rw [LeanDev.ITree.bind_later])
  (try (rw [LeanDev.ITree.Iris.wpWith_later]; imodintro; inext))
  rw [LeanDev.ITree.Iris.wpWith_bind_eq]
  iapply (wp_aa_atomic_new_step fnEnv γt) $$ []
  iintro %aid %γ_w %γ_m #Hinv Hw_own Hm_own
  try dsimp only
  rw [hk_1]; clear hk_1 k_1
  aa_advance
  (try (first | (conv => arg 2; arg 4; amj_reduce_opt_match) | (conv => arg 1; arg 4; amj_reduce_opt_match)))
  iapply wpWith_bind_abs; iintro %k_2 %hk_2
  (try rw [LeanDev.ITree.bind_later])
  (try (rw [LeanDev.ITree.Iris.wpWith_later]; imodintro; inext))
  rw [LeanDev.ITree.Iris.wpWith_bind_eq]
  wp_apply_wand (wp_arc_new_extern fnEnv γt (.adt atomicI32Spec) "arc_new_aa"
      (.adt "AtomicI32" (.nat aid)) aid rfl rfl (.adt rfl (.nat aid)))
  iintro %r_nw ⟨%p0, %hr_nw, #Harc⟩
  subst hr_nw
  try dsimp only
  rw [hk_2]; clear hk_2 k_2
  aa_advance
  (try (first | (conv => arg 2; arg 4; amj_reduce_opt_match) | (conv => arg 1; arg 4; amj_reduce_opt_match)))
  iapply wpWith_bind_abs; iintro %k_3 %hk_3
  (try rw [LeanDev.ITree.bind_later])
  (try (rw [LeanDev.ITree.Iris.wpWith_later]; imodintro; inext))
  rw [LeanDev.ITree.Iris.wpWith_bind_eq]
  wp_apply_wand (wp_arc_clone_extern fnEnv γt (.adt atomicI32Spec) "arc_clone_aa"
      p0 (.adt "AtomicI32" (.nat aid)) (.adt rfl (.nat aid))) $$ Harc
  iintro %r_cl ⟨%p_cl, ⟨%hr_cl, %hp_cl⟩, #Harc_cl⟩
  subst hr_cl
  try dsimp only
  rw [hk_3]; clear hk_3 k_3
  aa_advance
  (try (first | (conv => arg 2; arg 4; amj_reduce_opt_match) | (conv => arg 1; arg 4; amj_reduce_opt_match)))
  iapply wpWith_bind_abs; iintro %k_4 %hk_4
  (try rw [LeanDev.ITree.bind_later])
  (try (rw [LeanDev.ITree.Iris.wpWith_later]; imodintro; inext))
  rw [LeanDev.ITree.Iris.wpWith_bind_eq]
  let Φ_child : Option LLBC.DataVal → IProp GF := fun opt =>
    match opt with
    | none => iprop(False)
    | some _ => iprop(γ_w ↪VAR{.own (1 : Qp).half} (12 : Int))
  iapply (wp_aa_spawn_worker_step fnEnv γt hworker p_cl aid γ_w γ_m Φ_child rfl) $$
    Hinv Harc_cl Hw_own [Hm_own]
  iintro %jid Htok_join
  try dsimp only
  rw [hk_4]; clear hk_4 k_4
  aa_advance
  (try (first | (conv => arg 2; arg 4; amj_reduce_opt_match) | (conv => arg 1; arg 4; amj_reduce_opt_match)))
  iapply wpWith_bind_abs; iintro %k_5 %hk_5
  (try rw [LeanDev.ITree.bind_later])
  (try (rw [LeanDev.ITree.Iris.wpWith_later]; imodintro; inext))
  rw [LeanDev.ITree.Iris.wpWith_bind_eq]
  wp_apply_wand (wp_aa_main_tail fnEnv γt p0 aid jid γ_w γ_m Φ_child) $$ Hinv Harc Hm_own Htok_join []
  · iintro %opt_r HΦ_c
    rcases opt_r with _ | ⟨r_j⟩
    · irevert HΦ_c; dsimp only [Option.map, Φ_child]; iintro HΦ_c
      iexfalso; iexact HΦ_c
    irevert HΦ_c; dsimp only [Option.map, Φ_child]; iintro HΦ_c
    iexists r_j; isplit; · ipureintro; rfl
    iexact HΦ_c
  iintro %res_u %hres_u
  subst hres_u
  try dsimp only
  rw [hk_5]; clear hk_5 k_5
  aa_advance
  try erw [ite_self]
  try rw [ITree_pure_eq_ret]
  try itree_steps
  try imodintro
  try (ipureintro; (first | rfl | simp))

private theorem aa_externs_sound {GF : BundledGFunctors}
    [inst : LLBC.Iris.LLBCBaseGS .hasLC GF] [instAD : ArcDemoGpreS GF]
    (hadt_eq : aaLinkedProg.adtEnv (hlc := .hasLC) (GF := GF) =
      arcDemoAdtEnv (hlc := .hasLC) (GF := GF)) :
    letI : LLBC.Iris.LLBCGS .hasLC GF := linkedProgGS aaLinkedProg
    ∀ ef ∈ aaLinkedProg.externFuns,
      ExternFnBodySound .NotStuck
        (arcDemoMSpecs (hlc := .hasLC) (GF := GF) aaLinkedProg.fnEnv) aaLinkedProg ef := by
  letI : LLBC.Iris.LLBCGS .hasLC GF := linkedProgGS aaLinkedProg
  have hadt_arc : HasArcAdtEnv (aaLinkedProg.adtEnv (hlc := .hasLC) (GF := GF)) := by
    rw [hadt_eq]; exact arcDemoAdtEnv_hasArcAdtEnv
  have hadt_atomic :
      LLBC.Iris.evalAdtSpecSem (aaLinkedProg.adtEnv (hlc := .hasLC) (GF := GF)) atomicI32Spec =
        atomicSemAdtEntry := by
    rw [hadt_eq]; exact evalAdtSpecSem_arcDemo_atomicI32
  have hadt_jh :
      LLBC.Iris.evalAdtSpecSem (aaLinkedProg.adtEnv (hlc := .hasLC) (GF := GF))
          (joinHandleSpec .unit) = joinHandleSemAdtEntry .unit := by
    rw [hadt_eq]; exact evalAdtSpecSem_arcDemo_joinHandle .unit
  have harc_ms :
      HasArcMagicSpecs (arcDemoMSpecs (hlc := .hasLC) (GF := GF) aaLinkedProg.fnEnv) :=
    hasArcMagicSpecs_arcDemo aaLinkedProg.fnEnv
  intro ef hef
  let wfd := LLBCSharp.toSymbolicFunDecl aaWorkerDecl
  extern_mem_cases
  · exact atomicNew_sound hadt_atomic rfl (arcDemoMSpecs_domain_atomic _)
  · exact atomicLoad_sound hadt_atomic rfl (arcDemoMSpecs_domain_atomic _)
  · exact atomicCas_sound hadt_atomic rfl (arcDemoMSpecs_domain_atomic _)
  · exact arcNew_externFnBodySound (.adt atomicI32Spec) (by decide) rfl hadt_arc harc_ms
  · exact arcClone_externFnBodySound (.adt atomicI32Spec) rfl hadt_arc harc_ms
  · exact arcDeref_externFnBodySound (.adt atomicI32Spec) (by decide) rfl hadt_arc harc_ms
  · exact arcDrop_externFnBodySound (.adt atomicI32Spec) rfl hadt_arc harc_ms
  · exact spawnJoinable_sound (GF := GF) (arcDemoMSpecs (GF := GF) aaLinkedProg.fnEnv)
      (cbName := "aa_worker") (cb_sig := aaWorkerDecl.sig) (cb_locals := wfd.locals)
      (cb_retVar := wfd.retVar) (cb_body := wfd.body)
      rfl (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide) hadt_jh
      (hasSpawnMagicSpecs_arcDemo aaLinkedProg.fnEnv)
  · exact join_sound (GF := GF) (arcDemoMSpecs (GF := GF) aaLinkedProg.fnEnv) rfl (by decide) hadt_jh
      (hasJoinMagicSpecs_arcDemo aaLinkedProg.fnEnv)

/-- Demo 3 end-to-end Iris `.NotStuck` adequacy theorem:
    `Arc<AtomicI32>` shared with a joinable `thread::spawn` worker (`10 + 12 + 20 = 42`). -/
theorem arc_atomic_spawn_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "arc_atomic_spawn_main" [])
      (initPLProgRtState aaLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) := by
  let hAD : Nonempty (ArcDemoGpreS ArcDemoS) := ⟨instArcDemoGpreS_ArcDemoS⟩
  let instAD : ArcDemoGpreS ArcDemoS := chosenArcDemoGpreS ArcDemoS hAD
  letI : ArcDemoGpreS ArcDemoS := instAD
  refine pl_adequate_lit_of_linkedProg_wp_gen'
    (GF := ArcDemoS) (lp := aaLinkedProg) (sig := aaMainDecl.sig) (l := .int 42)
    (by decide) aaExternFuns_wf
    (fun fd hfd => by
      extern_mem_cases
      · exact ⟨_, rfl, aa_cas_add_borrowChecksSem⟩
      · exact ⟨_, rfl, aa_worker_borrowChecksSem⟩
      · exact ⟨_, rfl, aa_main_tail_borrowChecksSem⟩
      · exact ⟨_, rfl, aa_main_borrowChecksSem⟩)
    (fun {inst} => @arcDemoMSpecs .hasLC ArcDemoS (linkedProgGS aaLinkedProg) instAD aaLinkedProg.fnEnv)
    (fun {inst} => @aa_externs_sound ArcDemoS inst instAD (dynArcDemoAdtEnv_eq hAD))
    rfl rfl (by decide)
    (f_sem := aaMainSem) rfl
    (fun {inst} γt => by
      letI : LLBC.Iris.LLBCGS .hasLC ArcDemoS := linkedProgGS aaLinkedProg
      exact wp_aa_main aaLinkedProg.fnEnv γt rfl)

end Demo3

/-! ### Demo 4: `Arc<Mutex<Cell<Int>>>` + Joinable `thread::spawn` (`arc_mutex_cell_adequate`) -/

section Demo4

abbrev cellIntTy : LLBC.Ty := .adt (cellSpec .int)
abbrev mutexCellIntTy : LLBC.Ty := .adt (mutexSpec cellIntTy)
abbrev arcMutexCellIntTy : LLBC.Ty := .adt (arcSpec mutexCellIntTy)

/-- Classic Rust `Send + !Sync` promotion sanity check:
    `Cell<Int>` is `!Sync`, so `Arc<Cell<Int>>` is `!Send` (`isSend = false`). -/
theorem arc_cell_isSend_false :
    (arcSpec (.adt (cellSpec .int))).flags.isSend = false := rfl

/-- Wrapping `Cell<Int>` in `Mutex<_>` restores `Send + Sync`,
    so `Arc<Mutex<Cell<Int>>>` is `Send` (`isSend = true`). -/
theorem arc_mutex_cell_isSend_true :
    (arcSpec (.adt (mutexSpec (.adt (cellSpec .int))))).flags.isSend = true := rfl

abbrev cellNewIntExtern : ExternFun SpecE := cellNewExternOf .int "cell_new"
abbrev cellGetIntExtern : ExternFun SpecE := cellGetExternOf .int rfl "cell_get"
abbrev cellReplaceIntExtern : ExternFun SpecE := cellReplaceExternOf .int rfl "cell_replace"
abbrev cellIntoInnerIntExtern : ExternFun SpecE := cellIntoInnerExternOf .int "cell_into_inner"

def mcVal : TypedVar := Var.of "val" (.refMut 0 cellIntTy)
def mcEnvI : TypedVar := Var.of "env" .int
def mcEnvU : TypedVar := Var.of "env" .unit
def mcRc : TypedVar := Var.of "rc" (.ref 0 cellIntTy)
def mcOld : TypedVar := Var.of "old" .int
def mcRetI : TypedVar := Var.of "ret_i" .int

/-- `Mutex` callback that reborrows `&*val : &Cell<Int>` and calls `cell_replace(rc, env)`. -/
def mcReplaceLockedDecl : LLBC.FunDecl :=
  { name := "mc_replace_locked", regions := [0],
    params := [mcVal.decl, mcEnvI.decl],
    locals := [mcRc.decl],
    retVar := mcOld, retTy := .int,
    body := seq [
      mcRc.assign_to (mcVal.toPlace.deref.borrowed Shr),
      call mcOld "cell_replace" [mcRc.moved, mcEnvI.moved],
      ret ] }

/-- `Mutex` callback that reborrows `&*val : &Cell<Int>` and reads via `cell_get(rc)`. -/
def mcReadLockedDecl : LLBC.FunDecl :=
  { name := "mc_read_locked", regions := [0],
    params := [mcVal.decl, mcEnvU.decl],
    locals := [mcRc.decl],
    retVar := mcRetI, retTy := .int,
    body := seq [
      mcRc.assign_to (mcVal.toPlace.deref.borrowed Shr),
      call mcRetI "cell_get" [mcRc.moved],
      ret ] }

def mcEnv : TypedVar := Var.of "env" arcMutexCellIntTy
def mcR : TypedVar := Var.of "r_arc" (.ref 0 arcMutexCellIntTy)
def mcRm : TypedVar := Var.of "r_mut" (.ref 0 mutexCellIntTy)
def mcDu : TypedVar := Var.of "du" .unit
def mcRetU : TypedVar := Var.of "ret_u" .unit
def mcA : TypedVar := Var.of "a" arcMutexCellIntTy
def mcAcl : TypedVar := Var.of "a_clone" arcMutexCellIntTy
def mcJh : TypedVar := Var.of "jh" (.adt (joinHandleSpec .unit))
def mcUnw : TypedVar := Var.of "unw" (.sum mutexCellIntTy arcMutexCellIntTy)
def mcMin : TypedVar := Var.of "m_in" mutexCellIntTy
def mcCin : TypedVar := Var.of "c_in" cellIntTy
def mcArem : TypedVar := Var.of "a_rem" arcMutexCellIntTy
def mcC0 : TypedVar := Var.of "c0" cellIntTy
def mcM0 : TypedVar := Var.of "m0" mutexCellIntTy
def mcJu : TypedVar := Var.of "ju" .unit

/-- Worker for Demo 4: locks `Mutex<Cell<Int>>`, calls `cell_replace` to `42` on `γt_child`, drops `Arc`. -/
def mcWorkerDecl : LLBC.FunDecl :=
  { name := "mc_worker", regions := [], params := [mcEnv.decl],
    locals := [mcR.decl, mcRm.decl, mcOld.decl, mcDu.decl],
    retVar := mcRetU, retTy := .unit,
    body := seq [
      mcR.assign_to (mcEnv.borrowed Shr),
      call mcRm "arc_deref_amc" [mcR.moved],
      call mcOld "mutex_with_lock_mc_replace" [mcRm.moved, i 42],
      call mcDu "arc_drop_amc" [mcEnv.moved],
      mcRetU.assign_to u,
      ret ] }

/-- Fallback `.inr` arm for `arc_try_unwrap`: reads `Cell<Int>` under lock and drops `Arc`. -/
def mcUnwrapReadInrDecl : LLBC.FunDecl :=
  { name := "mc_unwrap_read_inr", regions := [], params := [mcArem.decl],
    locals := [mcR.decl, mcRm.decl, mcDu.decl],
    retVar := mcRetI, retTy := .int,
    body := seq [
      mcR.assign_to (mcArem.borrowed Shr),
      call mcRm "arc_deref_amc" [mcR.moved],
      call mcRetI "mutex_with_lock_mc_read" [mcRm.moved, u],
      call mcDu "arc_drop_amc" [mcArem.moved],
      ret ] }

/-- Unwraps `Arc<Mutex<Cell<Int>>>` handling both `SpecE` arms without panicking. -/
def mcUnwrapReadDecl : LLBC.FunDecl :=
  { name := "mc_unwrap_read", regions := [], params := [mcA.decl],
    locals := [mcUnw.decl, mcMin.decl, mcCin.decl, mcArem.decl],
    retVar := mcRetI, retTy := .int,
    body := seq [
      call mcUnw "arc_try_unwrap_amc" [mcA.moved],
      .matchSum mcUnw.toPlace
        (seq [
          mcMin.assign_to (mcUnw.field Left).moved,
          call mcCin "mutex_into_inner_cell" [mcMin.moved],
          call mcRetI "cell_into_inner" [mcCin.moved],
          ret ])
        (seq [
          mcArem.assign_to (mcUnw.field Right).moved,
          call mcRetI "mc_unwrap_read_inr" [mcArem.moved],
          ret ]) ] }

/-- Tail helper for Demo 4: joins worker and reads final `42` via `mc_unwrap_read`. -/
def mcMainTailDecl : LLBC.FunDecl :=
  { name := "mc_main_tail", regions := [], params := [mcA.decl, mcJh.decl],
    locals := [mcJu.decl],
    retVar := mcRetI, retTy := .int,
    body := seq [
      call mcJu "join_unit_mc" [mcJh.moved],
      call mcRetI "mc_unwrap_read" [mcA.moved],
      ret ] }

/-- Main program for Demo 4 (`arc_mutex_cell_main() -> 42`). -/
def mcMainDecl : LLBC.FunDecl :=
  { name := "arc_mutex_cell_main", regions := [], params := [],
    locals := [mcC0.decl, mcM0.decl, mcA.decl, mcR.decl, mcAcl.decl, mcJh.decl],
    retVar := mcRetI, retTy := .int,
    body := seq [
      call mcC0 "cell_new" [i 10],
      call mcM0 "mutex_new_cell" [mcC0.moved],
      call mcA "arc_new_amc" [mcM0.moved],
      mcR.assign_to (mcA.borrowed Shr),
      call mcAcl "arc_clone_amc" [mcR.moved],
      call mcJh "spawn_joinable_mc_worker" [mcAcl.moved],
      call mcRetI "mc_main_tail" [mcA.moved, mcJh.moved],
      ret ] }

abbrev mutexNewCellExtern : ExternFun SpecE := mutexNewExtern cellIntTy "mutex_new_cell"
abbrev mutexIntoInnerCellExtern : ExternFun SpecE := mutexIntoInnerExtern cellIntTy "mutex_into_inner_cell"
abbrev arcNewAmcExtern : ExternFun SpecE := arcNewExternOf mutexCellIntTy "arc_new_amc"
abbrev arcCloneAmcExtern : ExternFun SpecE := arcCloneExternOf mutexCellIntTy "arc_clone_amc"
abbrev arcDerefAmcExtern : ExternFun SpecE := arcDerefExternOf mutexCellIntTy rfl "arc_deref_amc"
abbrev arcDropAmcExtern : ExternFun SpecE := arcDropExternOf mutexCellIntTy "arc_drop_amc"
abbrev arcTryUnwrapAmcExtern : ExternFun SpecE := arcTryUnwrapExternOf mutexCellIntTy "arc_try_unwrap_amc"
abbrev spawnMcWorkerExtern : ExternFun SpecE :=
  spawnJoinableExtern "mc_worker" arcMutexCellIntTy .unit "spawn_joinable_mc_worker"
abbrev joinUnitMcExtern : ExternFun SpecE := joinExtern .unit "join_unit_mc"

def mcExternSigs : List LLBC.FunSig :=
  [ cellNewIntExtern.sig, cellGetIntExtern.sig, cellReplaceIntExtern.sig, cellIntoInnerIntExtern.sig,
    mutexNewCellExtern.sig, mutexIntoInnerCellExtern.sig,
    mutexWithLockSig cellIntTy [] .int .int "mutex_with_lock_mc_replace",
    mutexWithLockSig cellIntTy [] .unit .int "mutex_with_lock_mc_read",
    arcNewAmcExtern.sig, arcCloneAmcExtern.sig, arcDerefAmcExtern.sig, arcDropAmcExtern.sig,
    arcTryUnwrapAmcExtern.sig, spawnMcWorkerExtern.sig, joinUnitMcExtern.sig ]

def mcSymProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg
    [mcReplaceLockedDecl, mcReadLockedDecl, mcWorkerDecl, mcUnwrapReadInrDecl,
      mcUnwrapReadDecl, mcMainTailDecl, mcMainDecl] ++
    mcExternSigs.map (fun s => s.toSymbolicStub)

def cellGetIntFn :
    LLBCSharp.FnLean SpecE (cellGetSigOf .int "cell_get").toSymbolicStub :=
  cellGetFnOf .int rfl "cell_get"

theorem cellGetIntFn_noUnwind :
    LLBCSharp.HasDeepNoUnwind.deepNoUnwind cellGetIntFn := by
  intro cid
  dsimp only [cellGetIntFn, cellGetFnOf]
  exact noUnwind_cast_itree' _ rfl
    (LLBCSharp.noUnwindWith_bind (noUnwind_specE_call _ _ _ _ _)
      (fun _ _ => LLBCSharp.noUnwindWith_ret trivial))

def cellReplaceIntFn :
    LLBCSharp.FnLean SpecE (cellReplaceSigOf .int "cell_replace").toSymbolicStub :=
  cellReplaceFnOf .int rfl "cell_replace"

theorem cellReplaceIntFn_noUnwind :
    LLBCSharp.HasDeepNoUnwind.deepNoUnwind cellReplaceIntFn := by
  intro args
  dsimp only [cellReplaceIntFn, cellReplaceFnOf]
  exact noUnwind_cast_itree' _ rfl
    (LLBCSharp.noUnwindWith_bind (noUnwind_specE_call _ _ _ _ _)
      (fun _ _ => LLBCSharp.noUnwindWith_ret trivial))

noncomputable def mcCellFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [ ("cell_get", LLBCSharp.wrapFnToSem (cellGetSigOf .int "cell_get").toSymbolicStub cellGetIntFn),
      ("cell_replace", LLBCSharp.wrapFnToSem (cellReplaceSigOf .int "cell_replace").toSymbolicStub cellReplaceIntFn) ]
    fun _ => none

#compile_llbc (eff := SpecE) (externEnv := mcCellFnEnv) mcSymProg (LLBCSharp.toSymbolicFunDecl mcReplaceLockedDecl)
#compile_llbc (eff := SpecE) (externEnv := mcCellFnEnv) mcSymProg (LLBCSharp.toSymbolicFunDecl mcReadLockedDecl)

def mutexWithLockMcReplaceExtern : ExternFun SpecE :=
  mutexWithLockExtern cellIntTy [] .int .int "mc_replace_locked" "mutex_with_lock_mc_replace"
    (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mcReplaceLockedDecl) mc_replace_locked)
def mutexWithLockMcReadExtern : ExternFun SpecE :=
  mutexWithLockExtern cellIntTy [] .unit .int "mc_read_locked" "mutex_with_lock_mc_read"
    (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mcReadLockedDecl) mc_read_locked)

def mcExternFuns : List (ExternFun SpecE) :=
  [ cellNewIntExtern, cellGetIntExtern, cellReplaceIntExtern, cellIntoInnerIntExtern,
    mutexNewCellExtern, mutexIntoInnerCellExtern,
    mutexWithLockMcReplaceExtern, mutexWithLockMcReadExtern,
    arcNewAmcExtern, arcCloneAmcExtern, arcDerefAmcExtern, arcDropAmcExtern, arcTryUnwrapAmcExtern,
    spawnMcWorkerExtern, joinUnitMcExtern ]

theorem mcExternFuns_wf : ∀ ef ∈ mcExternFuns, ef.WellFormed := by
  intro ef hef
  simp only [mcExternFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
  rcases hef with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cellNew_wellFormed .int "cell_new"
  · exact cellGet_wellFormed .int rfl "cell_get"
  · exact cellReplace_wellFormed .int rfl "cell_replace"
  · exact cellIntoInner_wellFormed .int "cell_into_inner"
  · exact mutexNewExtern_wf cellIntTy "mutex_new_cell"
  · exact mutexIntoInnerExtern_wf cellIntTy "mutex_into_inner_cell"
  · exact mutexWithLockExtern_wf cellIntTy .int .int "mc_replace_locked" "mutex_with_lock_mc_replace" _
      List.not_mem_nil List.nodup_nil
  · exact mutexWithLockExtern_wf cellIntTy .unit .int "mc_read_locked" "mutex_with_lock_mc_read" _
      List.not_mem_nil List.nodup_nil
  · exact arcNew_wellFormed mutexCellIntTy "arc_new_amc"
  · exact arcClone_wellFormed mutexCellIntTy "arc_clone_amc"
  · exact arcDeref_wellFormed mutexCellIntTy rfl "arc_deref_amc"
  · exact arcDrop_wellFormed mutexCellIntTy "arc_drop_amc"
  · exact arcTryUnwrap_wellFormed mutexCellIntTy "arc_try_unwrap_amc"
  · exact spawnJoinableExtern_wf "mc_worker" arcMutexCellIntTy .unit "spawn_joinable_mc_worker"
  · exact joinExtern_wf .unit "join_unit_mc"

noncomputable def mcExternFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [ ("cell_new", cellNewIntExtern.fSem),
      ("cell_get", cellGetIntExtern.fSem),
      ("cell_replace", cellReplaceIntExtern.fSem),
      ("cell_into_inner", cellIntoInnerIntExtern.fSem),
      ("mutex_new_cell", mutexNewCellExtern.fSem),
      ("mutex_into_inner_cell", mutexIntoInnerCellExtern.fSem),
      ("mutex_with_lock_mc_replace", mutexWithLockMcReplaceExtern.fSem),
      ("mutex_with_lock_mc_read", mutexWithLockMcReadExtern.fSem),
      ("arc_new_amc", arcNewAmcExtern.fSem),
      ("arc_clone_amc", arcCloneAmcExtern.fSem),
      ("arc_deref_amc", arcDerefAmcExtern.fSem),
      ("arc_drop_amc", arcDropAmcExtern.fSem),
      ("arc_try_unwrap_amc", arcTryUnwrapAmcExtern.fSem),
      ("spawn_joinable_mc_worker", spawnMcWorkerExtern.fSem),
      ("join_unit_mc", joinUnitMcExtern.fSem) ] fun _ => none

theorem mcWorkerSem_isSome :
    (LLBCSharp.synthesizeFunSemWithCertITree? [] [] (fun _ _ => none) mcSymProg
      mcExternFnEnv (LLBCSharp.toSymbolicFunDecl mcWorkerDecl) 200).isSome = Bool.true := by
  rfl

noncomputable def mcWorkerSem : LLBCSharp.FnSem SpecE :=
  (LLBCSharp.synthesizeFunSemWithCertITree? [] [] (fun _ _ => none) mcSymProg
    mcExternFnEnv (LLBCSharp.toSymbolicFunDecl mcWorkerDecl) 200).get
    mcWorkerSem_isSome

theorem mcUnwrapReadInrSem_isSome :
    (LLBCSharp.synthesizeFunSemWithCertITree? [] [] (fun _ _ => none) mcSymProg
      mcExternFnEnv (LLBCSharp.toSymbolicFunDecl mcUnwrapReadInrDecl) 200).isSome = Bool.true := by
  rfl

noncomputable def mcUnwrapReadInrSem : LLBCSharp.FnSem SpecE :=
  (LLBCSharp.synthesizeFunSemWithCertITree? [] [] (fun _ _ => none) mcSymProg
    mcExternFnEnv (LLBCSharp.toSymbolicFunDecl mcUnwrapReadInrDecl) 200).get
    mcUnwrapReadInrSem_isSome

theorem mcUnwrapReadSem_isSome :
    (LLBCSharp.synthesizeFunSemWithCertITree? [] [] (fun _ _ => none) mcSymProg
      (LLBCSharp.buildFnEnv [("mc_unwrap_read_inr", mcUnwrapReadInrSem)] mcExternFnEnv)
      (LLBCSharp.toSymbolicFunDecl mcUnwrapReadDecl) 200).isSome = Bool.true := by
  rfl

noncomputable def mcUnwrapReadSem : LLBCSharp.FnSem SpecE :=
  (LLBCSharp.synthesizeFunSemWithCertITree? [] [] (fun _ _ => none) mcSymProg
    (LLBCSharp.buildFnEnv [("mc_unwrap_read_inr", mcUnwrapReadInrSem)] mcExternFnEnv)
    (LLBCSharp.toSymbolicFunDecl mcUnwrapReadDecl) 200).get
    mcUnwrapReadSem_isSome

theorem mcMainTailSem_isSome :
    (LLBCSharp.synthesizeFunSemWithCertITree? [] [] (fun _ _ => none) mcSymProg
      (LLBCSharp.buildFnEnv [("mc_unwrap_read", mcUnwrapReadSem)] mcExternFnEnv)
      (LLBCSharp.toSymbolicFunDecl mcMainTailDecl) 200).isSome = Bool.true := by
  rfl

noncomputable def mcMainTailSem : LLBCSharp.FnSem SpecE :=
  (LLBCSharp.synthesizeFunSemWithCertITree? [] [] (fun _ _ => none) mcSymProg
    (LLBCSharp.buildFnEnv [("mc_unwrap_read", mcUnwrapReadSem)] mcExternFnEnv)
    (LLBCSharp.toSymbolicFunDecl mcMainTailDecl) 200).get
    mcMainTailSem_isSome

theorem mcMainSem_isSome :
    (LLBCSharp.synthesizeFunSemWithCertITree? [] [] (fun _ _ => none) mcSymProg
      (LLBCSharp.buildFnEnv [("mc_main_tail", mcMainTailSem)] mcExternFnEnv)
      (LLBCSharp.toSymbolicFunDecl mcMainDecl) 200).isSome = Bool.true := by
  rfl

noncomputable def mcMainSem : LLBCSharp.FnSem SpecE :=
  (LLBCSharp.synthesizeFunSemWithCertITree? [] [] (fun _ _ => none) mcSymProg
    (LLBCSharp.buildFnEnv [("mc_main_tail", mcMainTailSem)] mcExternFnEnv)
    (LLBCSharp.toSymbolicFunDecl mcMainDecl) 200).get
    mcMainSem_isSome

noncomputable def mcLinkedProg : LinkedProg SpecE :=
  { externFuns := mcExternFuns
    safeFuns := [mcReplaceLockedDecl, mcReadLockedDecl, mcWorkerDecl, mcUnwrapReadInrDecl,
      mcUnwrapReadDecl, mcMainTailDecl, mcMainDecl]
    safeFnEnv := LLBCSharp.buildFnEnv
      [ ("mc_replace_locked", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mcReplaceLockedDecl) mc_replace_locked),
        ("mc_read_locked", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mcReadLockedDecl) mc_read_locked),
        ("mc_worker", mcWorkerSem),
        ("mc_unwrap_read_inr", mcUnwrapReadInrSem),
        ("mc_unwrap_read", mcUnwrapReadSem),
        ("mc_main_tail", mcMainTailSem),
        ("arc_mutex_cell_main", mcMainSem) ]
      fun _ => none
    adtEnv := fun {_ _ _} => dynArcDemoAdtEnv
    adtEnv_wf := fun {_ _ _} => dynArcDemoAdtEnv_wf }

private theorem mcLinkedProg_toSymbolicProg_eq :
    mcLinkedProg.toSymbolicProg = mcSymProg := rfl

private theorem mc_replace_locked_borrowChecksSem :
    LLBCSharp.BorrowChecksSem mcLinkedProg.toSymbolicProg mcLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl mcReplaceLockedDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mcReplaceLockedDecl) mc_replace_locked) := by
  rw [mcLinkedProg_toSymbolicProg_eq]
  refine LLBCSharp.BorrowChecksSem.congr_fnEnv (fun fn hc => ?_)
    mc_replace_locked_borrow_checks.to_borrowChecksSem
  have hfn := LLBCSharp.Stmt.callsFun?_mem_calledFuns _ fn hc
  have hall : ∀ x ∈ (LLBCSharp.toSymbolicFunDecl mcReplaceLockedDecl).body.calledFuns,
      x = "cell_replace" := by decide
  rcases hall fn hfn with rfl; rfl

private theorem mc_read_locked_borrowChecksSem :
    LLBCSharp.BorrowChecksSem mcLinkedProg.toSymbolicProg mcLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl mcReadLockedDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mcReadLockedDecl) mc_read_locked) := by
  rw [mcLinkedProg_toSymbolicProg_eq]
  refine LLBCSharp.BorrowChecksSem.congr_fnEnv (fun fn hc => ?_)
    mc_read_locked_borrow_checks.to_borrowChecksSem
  have hfn := LLBCSharp.Stmt.callsFun?_mem_calledFuns _ fn hc
  have hall : ∀ x ∈ (LLBCSharp.toSymbolicFunDecl mcReadLockedDecl).body.calledFuns,
      x = "cell_get" := by decide
  rcases hall fn hfn with rfl; rfl

private theorem mc_worker_borrowChecksSem :
    LLBCSharp.BorrowChecksSem mcLinkedProg.toSymbolicProg mcLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl mcWorkerDecl) mcWorkerSem := by
  rw [mcLinkedProg_toSymbolicProg_eq]
  refine LLBCSharp.BorrowChecksSem.congr_fnEnv (fun fn hc => ?_)
    (LLBCSharp.borrowChecksSem_of_synthesizeFunSemWithCertITree?
      (Option.some_get mcWorkerSem_isSome).symm)
  have hfn := LLBCSharp.Stmt.callsFun?_mem_calledFuns _ fn hc
  have hall : ∀ x ∈ (LLBCSharp.toSymbolicFunDecl mcWorkerDecl).body.calledFuns,
      x = "arc_deref_amc" ∨ x = "mutex_with_lock_mc_replace" ∨ x = "arc_drop_amc" := by decide
  rcases hall fn hfn with rfl | rfl | rfl <;> rfl

private theorem mc_unwrap_read_inr_borrowChecksSem :
    LLBCSharp.BorrowChecksSem mcLinkedProg.toSymbolicProg mcLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl mcUnwrapReadInrDecl) mcUnwrapReadInrSem := by
  rw [mcLinkedProg_toSymbolicProg_eq]
  refine LLBCSharp.BorrowChecksSem.congr_fnEnv (fun fn hc => ?_)
    (LLBCSharp.borrowChecksSem_of_synthesizeFunSemWithCertITree?
      (Option.some_get mcUnwrapReadInrSem_isSome).symm)
  have hfn := LLBCSharp.Stmt.callsFun?_mem_calledFuns _ fn hc
  have hall : ∀ x ∈ (LLBCSharp.toSymbolicFunDecl mcUnwrapReadInrDecl).body.calledFuns,
      x = "arc_deref_amc" ∨ x = "mutex_with_lock_mc_read" ∨ x = "arc_drop_amc" := by decide
  rcases hall fn hfn with rfl | rfl | rfl <;> rfl

private theorem mc_unwrap_read_borrowChecksSem :
    LLBCSharp.BorrowChecksSem mcLinkedProg.toSymbolicProg mcLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl mcUnwrapReadDecl) mcUnwrapReadSem := by
  rw [mcLinkedProg_toSymbolicProg_eq]
  refine LLBCSharp.BorrowChecksSem.congr_fnEnv (fun fn hc => ?_)
    (LLBCSharp.borrowChecksSem_of_synthesizeFunSemWithCertITree?
      (Option.some_get mcUnwrapReadSem_isSome).symm)
  have hfn := LLBCSharp.Stmt.callsFun?_mem_calledFuns _ fn hc
  have hall : ∀ x ∈ (LLBCSharp.toSymbolicFunDecl mcUnwrapReadDecl).body.calledFuns,
      x = "arc_try_unwrap_amc" ∨ x = "mutex_into_inner_cell" ∨ x = "cell_into_inner" ∨
      x = "mc_unwrap_read_inr" := by decide
  rcases hall fn hfn with rfl | rfl | rfl | rfl <;> rfl

private theorem mc_main_tail_borrowChecksSem :
    LLBCSharp.BorrowChecksSem mcLinkedProg.toSymbolicProg mcLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl mcMainTailDecl) mcMainTailSem := by
  rw [mcLinkedProg_toSymbolicProg_eq]
  refine LLBCSharp.BorrowChecksSem.congr_fnEnv (fun fn hc => ?_)
    (LLBCSharp.borrowChecksSem_of_synthesizeFunSemWithCertITree?
      (Option.some_get mcMainTailSem_isSome).symm)
  have hfn := LLBCSharp.Stmt.callsFun?_mem_calledFuns _ fn hc
  have hall : ∀ x ∈ (LLBCSharp.toSymbolicFunDecl mcMainTailDecl).body.calledFuns,
      x = "join_unit_mc" ∨ x = "mc_unwrap_read" := by decide
  rcases hall fn hfn with rfl | rfl <;> rfl

private theorem mc_main_borrowChecksSem :
    LLBCSharp.BorrowChecksSem mcLinkedProg.toSymbolicProg mcLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl mcMainDecl) mcMainSem := by
  rw [mcLinkedProg_toSymbolicProg_eq]
  refine LLBCSharp.BorrowChecksSem.congr_fnEnv (fun fn hc => ?_)
    (LLBCSharp.borrowChecksSem_of_synthesizeFunSemWithCertITree?
      (Option.some_get mcMainSem_isSome).symm)
  have hfn := LLBCSharp.Stmt.callsFun?_mem_calledFuns _ fn hc
  have hall : ∀ x ∈ (LLBCSharp.toSymbolicFunDecl mcMainDecl).body.calledFuns,
      x = "cell_new" ∨ x = "mutex_new_cell" ∨ x = "arc_new_amc" ∨ x = "arc_clone_amc" ∨
      x = "spawn_joinable_mc_worker" ∨ x = "mc_main_tail" := by decide
  rcases hall fn hfn with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem cellNewInt_fSem_eq (v : Int) :
    cellNewIntExtern.fSem [.lit (.int v)] =
      ITree.bind (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
        { domain := "cell", op := "new", args := [.lit (.int v)],
          extra := some (1, .bot .int), ret := .data (.adt "Cell" .nat) })
        fun cid => .ret (.inl (.adt "Cell" (.nat cid), [])) := by
  let v' : LLBCSharp.EraseTuple ((cellNewSigOf .int "cell_new").toSymbolicStub.params.map Prod.snd) := v
  have hno : LLBCSharp.ITree.NoUnwind (cellNewFnOf .int "cell_new" v') :=
    noUnwind_cast_itree' _ (eraseReturn_noRegions (E := SpecE) rfl).symm
      (noUnwind_specE_call _ _ _ _ _)
  have hw :
      cellNewIntExtern.fSem [.lit (.int v)] =
        ITree.bind (cellNewFnOf .int "cell_new" v') fun res =>
          .ret (.inl (LLBCSharp.wrapReturnData (cellNewSigOf .int "cell_new").toSymbolicStub res)) :=
    LLBCSharp.wrapFnToSem_toDataTuple_tier1_noUnwind
      (cellNewSigOf .int "cell_new").toSymbolicStub (cellNewFnOf .int "cell_new") rfl v' hno
  rw [hw]
  dsimp only [cellNewFnOf, cellNewCore, SpecE.call]
  erw [bind_cast_itree' _ rfl]

private theorem wp_cell_new_int_extern {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId) (v : Int) :
    ⊢@{IProp GF}
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (cellNewIntExtern.fSem [.lit (.int v)])
        (fun res => iprop(∃ cid : Nat, ⌜res = .inl (.adt "Cell" (.nat cid), [])⌝ ∗
          cellModel cid (.lit (.int v)))) := by
  rw [cellNewInt_fSem_eq]
  wp_bind
  wp_apply (wp_cell_new_trigger (cellMagicSpecsIn_arcDemo fnEnv γt) .int v)
  iintro %cid Hcell
  itree_steps
  iexists cid; isplit; · ipureintro; rfl
  dsimp only [LLBCSharp.toSymbolicTy, LLBCSharp.toDataVal]
  iexact Hcell

private theorem wp_cell_into_inner_int_extern {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId) (cid : Nat) (v : Int) :
    cellModel cid (.lit (.int v)) -∗
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (cellIntoInnerIntExtern.fSem [.adt "Cell" (.nat cid)])
        (fun res => iprop(⌜res = .inl (.lit (.int v), [])⌝)) := by
  iintro Hcell
  let cid' : LLBCSharp.EraseTuple ((cellIntoInnerSigOf .int "cell_into_inner").toSymbolicStub.params.map Prod.snd) := cid
  have hno : LLBCSharp.ITree.NoUnwind (cellIntoInnerFnOf .int "cell_into_inner" cid') :=
    noUnwind_cast_itree' _ (eraseReturn_noRegions (E := SpecE) rfl).symm
      (LLBCSharp.noUnwindWith_bind (noUnwind_specE_call _ _ _ _ _)
        (fun _ _ => LLBCSharp.noUnwindWith_ret trivial))
  have hf :
      cellIntoInnerIntExtern.fSem [.adt "Cell" (.nat cid)] =
        ITree.bind (cellIntoInnerFnOf .int "cell_into_inner" cid') fun r =>
          .ret (.inl (LLBCSharp.wrapReturnData (cellIntoInnerSigOf .int "cell_into_inner").toSymbolicStub r)) :=
    LLBCSharp.wrapFnToSem_toDataTuple_tier1_noUnwind
      (cellIntoInnerSigOf .int "cell_into_inner").toSymbolicStub
      (cellIntoInnerFnOf .int "cell_into_inner") rfl cid' hno
  rw [hf]
  (first | rw [wp_eq_wpWith] | rw [wpWithAbort_false_eq_wpWith])
  erw [LeanDev.ITree.Iris.wpWith_bind_eq]
  dsimp only [cellIntoInnerFnOf]
  have hret_eq :
      LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy .int) =
        LLBCSharp.EraseReturn (E := SpecE) (cellIntoInnerSigOf .int "cell_into_inner").toSymbolicStub := rfl
  erw [wpWith_cast_ret _ hret_eq]
  dsimp only [cellIntoInnerCore, SpecE.call, LLBCSharp.toSymbolicTy, LLBCSharp.eraseTyData]
  wp_bind
  iapply (wpWith_wand (Φ₁ := fun z => iprop(⌜z = LLBCSharp.fromDataValD .int (.lit (.int v))⌝))) $$ [] [Hcell]
  · iintro %z %hz
    rw [LeanDev.ITree.Iris.wpWith_ret, LeanDev.ITree.Iris.wpWith_ret]
    dsimp only [LLBCSharp.fromDataValD] at hz
    subst hz
    imodintro; ipureintro; rfl
  · wp_apply (wp_cell_into_inner_trigger (cellMagicSpecsIn_arcDemo fnEnv γt) .int .int cid v) $$ Hcell

private theorem wp_mc_replace_locked {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (cid : Nat) (v_old v_new : Int) :
    cellModel cid (.lit (.int v_old)) -∗
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (mc_replace_locked (cid, v_new))
        (fun res => iprop(⌜res.1 = v_old⌝ ∗
          wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤ (res.2 ())
            (fun r_b => iprop(⌜r_b = cid⌝ ∗ cellModel cid (.lit (.int v_new)))))) := by
  iintro Hcell
  dsimp only [mc_replace_locked, cellReplaceIntFn, cellReplaceFnOf, cellReplaceCore,
    LLBCSharp.toSymbolicTy, LLBCSharp.eraseTyData]
  itree_steps
  wp_bind
  wp_apply (wp_cell_replace_trigger (cellMagicSpecsIn_arcDemo fnEnv γt) .int .int cid v_old v_new) $$ Hcell
  iintro %z ⟨%hz, Hcell'⟩
  dsimp only [LLBCSharp.fromDataValD] at hz
  subst hz
  itree_steps
  isplit; · ipureintro; trivial
  itree_steps
  imodintro
  isplit; · ipureintro; trivial
  dsimp only [LLBCSharp.toSymbolicTy, LLBCSharp.toDataVal]
  iexact Hcell'

private theorem wp_mc_read_locked {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (cid : Nat) (v_cur : Int) :
    cellModel cid (.lit (.int v_cur)) -∗
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (mc_read_locked (cid, ()))
        (fun res => iprop(⌜res.1 = v_cur⌝ ∗
          wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤ (res.2 ())
            (fun r_b => iprop(⌜r_b = cid⌝ ∗ cellModel cid (.lit (.int v_cur)))))) := by
  iintro Hcell
  dsimp only [mc_read_locked, cellGetIntFn, cellGetFnOf, cellGetCore,
    LLBCSharp.toSymbolicTy, LLBCSharp.eraseTyData]
  itree_steps
  wp_bind
  wp_apply (wp_cell_get_trigger (cellMagicSpecsIn_arcDemo fnEnv γt) .int .int cid v_cur) $$ Hcell
  iintro %z ⟨%hz, Hcell'⟩
  dsimp only [LLBCSharp.fromDataValD] at hz
  subst hz
  itree_steps
  isplit; · ipureintro; trivial
  itree_steps
  imodintro
  isplit; · ipureintro; trivial
  iexact Hcell'

private def mcMutexPred {GF : BundledGFunctors} [CellGpreS GF] [GhostVarG GF Int]
    (γ_w : GName) (hv : LLBC.DataVal) : IProp GF :=
  iprop(∃ cid : Nat, ∃ w v : Int,
    ⌜hv = .adt "Cell" (.nat cid) ∧ (w = 1 → v = 42)⌝ ∗
    cellModel cid (.lit (.int v)) ∗
    (γ_w ↪VAR{.own (1 : Qp).half} w))

private instance mcMutexPred_timeless {GF : BundledGFunctors} [CellGpreS GF] [GhostVarG GF Int]
    (γ_w : GName) (hv : LLBC.DataVal) : BI.Timeless (mcMutexPred (GF := GF) γ_w hv) := by
  unfold mcMutexPred; infer_instance

private theorem wp_mc_replace_mut {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (mid : Nat) (γ_u γ_w : GName) (q_u : Qp) :
    □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u
        (scopeMutexBody mid (mcMutexPred γ_w) iprop(True)) -∗
      CancelableInvariant.own γ_u q_u -∗
      (γ_w ↪VAR{.own (1 : Qp).half} (0 : Int)) -∗
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (mutexWithLockMcReplaceExtern.fSem [.adt "Mutex" (.nat mid), .lit (.int 42)])
        (fun res => iprop(⌜∃ old : Int, res = .inl (.lit (.int old), [])⌝ ∗
          CancelableInvariant.own γ_u q_u ∗
          (γ_w ↪VAR{.own (1 : Qp).half} (1 : Int)))) := by
  iintro #Hcinv Ho_u Hw
  dsimp only [mutexWithLockMcReplaceExtern, mutexWithLockExtern, mutexWithLockSem,
    LLBC.eraseTyDataLLBC, cellSpec, LLBC.AdtSpec.name, LLBC.AdtSpec.model]
  let R : LLBC.DataVal → IProp GF := fun hv =>
    iprop(∃ cid : Nat, ∃ w v : Int, ⌜hv = .adt "Cell" (.nat cid)⌝ ∗
      cellModel cid (.lit (.int v)) ∗ (γ_w ↪VAR{.own (1 : Qp).half} w))
  wp_apply (wp_arc_mutex_acquire_scope fnEnv γt mid γ_u q_u
      (mcMutexPred γ_w) iprop(True) R
      (mcMutexPred_timeless γ_w) (by infer_instance) (.adt "Cell" .nat))
    $$ Hcinv Ho_u []
  · iintro %hv HP
    iunfold mcMutexPred at HP
    icases HP with ⟨%cid, %w, %v, ⟨%hv_eq, %_⟩, Hcell, Hw_inv⟩
    imodintro
    isplitl []; · ipureintro; trivial
    iexists cid, w, v; isplit; · ipureintro; exact hv_eq
    iframe Hcell Hw_inv
  iintro %r_old ⟨Ho_u, %hv_acq, %hr_eq, %cid, %w, %v, %hhv_cell, Hcell, Hw_inv⟩
  rw [← hr_eq] at hhv_cell
  dsimp only [LLBC.toDataValD, LLBC.toModelVal] at hhv_cell
  injection hhv_cell with _ hmv
  injection hmv with heq_cid
  subst r_old
  dsimp only
  have hcb_eq :
      LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mcReplaceLockedDecl)
        mc_replace_locked [LLBC.toDataValD (.adt "Cell" .nat) cid, .lit (.int 42)] =
      ITree.bind (mc_replace_locked (cid, 42)) fun r =>
        .ret (.inl (.lit (.int r.1), [fun _ => ITree.bind (r.2 ()) fun c => .ret [.adt "Cell" (.nat c)]])) := rfl
  erw [hcb_eq]
  wp_apply (wp_mc_replace_locked fnEnv γt cid v 42) $$ Hcell
  iintro %res ⟨%hres1, Hk_cb⟩
  rcases res with ⟨v_old, k_cb⟩
  dsimp only at hres1 ⊢
  subst hres1
  wp_apply Hk_cb
  iintro %c_b ⟨%hc_b, Hcell'⟩
  subst c_b
  icases _root_.Iris.ghost_var_agree $$ Hw Hw_inv with %hw_eq
  subst hw_eq
  iapply LeanDev.ITree.Iris.fupd_wp
  imod (_root_.Iris.ghost_var_update_halves (1 : Int)) $$ Hw Hw_inv with ⟨Hw', Hw_inv'⟩
  imodintro
  wp_apply (wp_arc_mutex_release_scope fnEnv γt mid γ_u q_u
      (mcMutexPred γ_w) iprop(True)
      iprop(cellModel cid (.lit (.int 42)) ∗ (γ_w ↪VAR{.own (1 : Qp).half} (1 : Int)))
      iprop(True)
      (mcMutexPred_timeless γ_w) (by infer_instance)
      (.adt "Cell" (.nat cid))) $$ Hcinv Ho_u [Hcell' Hw_inv'] []
  · iframe Hcell' Hw_inv'
  · iintro ⟨Hcell_r, Hw_r⟩ _
    imodintro
    isplitl [Hcell_r Hw_r]
    · iunfold mcMutexPred; iexists cid, 1, 42
      isplit; · ipureintro; exact ⟨rfl, fun _ => rfl⟩
      iframe Hcell_r Hw_r
    · ipureintro; trivial
  · iintro %_ ⟨Ho_u', _⟩
    itree_steps
    imodintro
    isplit; · ipureintro; exact ⟨v_old, rfl⟩
    iframe Ho_u' Hw'

private theorem wp_mc_read_mut {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (mid : Nat) (γ_u γ_w : GName) (q_u : Qp) :
    □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u
        (scopeMutexBody mid (mcMutexPred γ_w) iprop(True)) -∗
      CancelableInvariant.own γ_u q_u -∗
      (γ_w ↪VAR{.own (1 : Qp).half} (1 : Int)) -∗
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (mutexWithLockMcReadExtern.fSem [.adt "Mutex" (.nat mid), .lit .unit])
        (fun res => iprop(⌜res = .inl (.lit (.int 42), [])⌝ ∗
          CancelableInvariant.own γ_u q_u ∗
          (γ_w ↪VAR{.own (1 : Qp).half} (1 : Int)))) := by
  iintro #Hcinv Ho_u Hw
  dsimp only [mutexWithLockMcReadExtern, mutexWithLockExtern, mutexWithLockSem,
    LLBC.eraseTyDataLLBC, cellSpec, LLBC.AdtSpec.name, LLBC.AdtSpec.model]
  let R : LLBC.DataVal → IProp GF := fun hv =>
    iprop(∃ cid : Nat, ∃ w v : Int,
      ⌜hv = .adt "Cell" (.nat cid) ∧ (w = 1 → v = 42)⌝ ∗
      cellModel cid (.lit (.int v)) ∗ (γ_w ↪VAR{.own (1 : Qp).half} w))
  wp_apply (wp_arc_mutex_acquire_scope fnEnv γt mid γ_u q_u
      (mcMutexPred γ_w) iprop(True) R
      (mcMutexPred_timeless γ_w) (by infer_instance) (.adt "Cell" .nat))
    $$ Hcinv Ho_u []
  · iintro %hv HP
    iunfold mcMutexPred at HP
    icases HP with ⟨%cid, %w, %v, ⟨%hv_eq, %hw_v⟩, Hcell, Hw_inv⟩
    imodintro
    isplitl []; · ipureintro; trivial
    iexists cid, w, v; isplit; · ipureintro; exact ⟨hv_eq, hw_v⟩
    iframe Hcell Hw_inv
  iintro %r_old ⟨Ho_u, %hv_acq, %hr_eq, %cid, %w, %v, ⟨%hhv_cell, %hw_v⟩, Hcell, Hw_inv⟩
  rw [← hr_eq] at hhv_cell
  dsimp only [LLBC.toDataValD, LLBC.toModelVal] at hhv_cell
  injection hhv_cell with _ hmv
  injection hmv with heq_cid
  subst r_old
  icases _root_.Iris.ghost_var_agree $$ Hw Hw_inv with %hw_eq
  have hv42 : v = 42 := hw_v hw_eq.symm
  subst hv42
  dsimp only
  have hcb_eq :
      LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mcReadLockedDecl)
        mc_read_locked [LLBC.toDataValD (.adt "Cell" .nat) cid, .lit .unit] =
      ITree.bind (mc_read_locked (cid, ())) fun r =>
        .ret (.inl (.lit (.int r.1), [fun _ => ITree.bind (r.2 ()) fun c => .ret [.adt "Cell" (.nat c)]])) := rfl
  erw [hcb_eq]
  wp_apply (wp_mc_read_locked fnEnv γt cid 42) $$ Hcell
  iintro %res ⟨%hres1, Hk_cb⟩
  rcases res with ⟨v_got, k_cb⟩
  dsimp only at hres1 ⊢
  subst hres1
  wp_apply Hk_cb
  iintro %c_b ⟨%hc_b, Hcell'⟩
  subst c_b
  wp_apply (wp_arc_mutex_release_scope fnEnv γt mid γ_u q_u
      (mcMutexPred γ_w) iprop(True)
      iprop(cellModel cid (.lit (.int 42)) ∗ (γ_w ↪VAR{.own (1 : Qp).half} w))
      iprop(True)
      (mcMutexPred_timeless γ_w) (by infer_instance)
      (.adt "Cell" (.nat cid))) $$ Hcinv Ho_u [Hcell' Hw_inv] []
  · iframe Hcell' Hw_inv
  · iintro ⟨Hcell_r, Hw_r⟩ _
    imodintro
    isplitl [Hcell_r Hw_r]
    · iunfold mcMutexPred; iexists cid, w, 42
      isplit; · ipureintro; exact ⟨rfl, fun _ => rfl⟩
      iframe Hcell_r Hw_r
    · ipureintro; trivial
  · iintro %_ ⟨Ho_u', _⟩
    itree_steps
    imodintro
    isplit; · ipureintro; rfl
    iframe Ho_u' Hw

private theorem cellNewIntExtern_sig : cellNewIntExtern.sig = cellNewSigOf .int "cell_new" := rfl
private theorem cellGetIntExtern_sig : cellGetIntExtern.sig = cellGetSigOf .int "cell_get" := rfl
private theorem cellReplaceIntExtern_sig : cellReplaceIntExtern.sig = cellReplaceSigOf .int "cell_replace" := rfl
private theorem cellIntoInnerIntExtern_sig : cellIntoInnerIntExtern.sig = cellIntoInnerSigOf .int "cell_into_inner" := rfl
private theorem mutexNewCellExtern_sig : mutexNewCellExtern.sig = mutexNewSig cellIntTy "mutex_new_cell" := rfl
private theorem mutexIntoInnerCellExtern_sig :
    mutexIntoInnerCellExtern.sig = mutexIntoInnerSig cellIntTy "mutex_into_inner_cell" := rfl
private theorem mutexWithLockMcReplaceExtern_sig :
    mutexWithLockMcReplaceExtern.sig = mutexWithLockSig cellIntTy [] .int .int "mutex_with_lock_mc_replace" := rfl
private theorem mutexWithLockMcReadExtern_sig :
    mutexWithLockMcReadExtern.sig = mutexWithLockSig cellIntTy [] .unit .int "mutex_with_lock_mc_read" := rfl
private theorem arcNewAmcExtern_sig : arcNewAmcExtern.sig = arcNewSigOf mutexCellIntTy "arc_new_amc" := rfl
private theorem arcCloneAmcExtern_sig : arcCloneAmcExtern.sig = arcCloneSigOf mutexCellIntTy "arc_clone_amc" := rfl
private theorem arcDerefAmcExtern_sig : arcDerefAmcExtern.sig = arcDerefSigOf mutexCellIntTy "arc_deref_amc" := rfl
private theorem arcDropAmcExtern_sig : arcDropAmcExtern.sig = arcDropSigOf mutexCellIntTy "arc_drop_amc" := rfl
private theorem arcTryUnwrapAmcExtern_sig :
    arcTryUnwrapAmcExtern.sig = arcTryUnwrapSigOf mutexCellIntTy "arc_try_unwrap_amc" := rfl
private theorem spawnMcWorkerExtern_sig :
    spawnMcWorkerExtern.sig = spawnJoinableSig "mc_worker" arcMutexCellIntTy .unit "spawn_joinable_mc_worker" := rfl
private theorem joinUnitMcExtern_sig : joinUnitMcExtern.sig = joinSig .unit "join_unit_mc" := rfl

local macro "mc_step_conv" : conv =>
  `(conv|
    ((try dsimp only [mcReplaceLockedDecl, mcReadLockedDecl, mcWorkerDecl,
       mcUnwrapReadInrDecl, mcUnwrapReadDecl, mcMainTailDecl, mcMainDecl,
       mcVal, mcEnvI, mcEnvU, mcRc, mcOld, mcRetI,
       mcEnv, mcR, mcRm, mcDu, mcRetU, mcA, mcAcl, mcJh, mcUnw, mcMin, mcCin, mcArem,
       mcC0, mcM0, mcJu, cellIntTy, mutexCellIntTy, arcMutexCellIntTy,
       List.range', List.zip, List.map, List.flatMap, List.foldl, List.foldr]);
     (try simp only [Var.of, TypedVar.name,
       cellNewIntExtern_sig, cellGetIntExtern_sig, cellReplaceIntExtern_sig, cellIntoInnerIntExtern_sig,
       mutexNewCellExtern_sig, mutexIntoInnerCellExtern_sig,
       mutexWithLockMcReplaceExtern_sig, mutexWithLockMcReadExtern_sig,
       arcNewAmcExtern_sig, arcCloneAmcExtern_sig, arcDerefAmcExtern_sig,
       arcDropAmcExtern_sig, arcTryUnwrapAmcExtern_sig, spawnMcWorkerExtern_sig, joinUnitMcExtern_sig,
       cellNewSigOf, cellGetSigOf, cellReplaceSigOf, cellIntoInnerSigOf,
       mutexNewSig, mutexIntoInnerSig, mutexWithLockSig,
       arcNewSigOf, arcCloneSigOf, arcDerefSigOf, arcDropSigOf, arcTryUnwrapSigOf,
       spawnJoinableSig, joinSig, cellSpec,
       LLBC.AdtSpec.name, LLBC.AdtSpec.model,
       LLBC.AdtSpec.sizeof, LLBC.AdtSpec.flags, LLBC.AdtFlags.isSend, LLBC.AdtFlags.isSync,
       LLBC.Ty.isSend, LLBC.Ty.isSync,
       Bool.true_and, Bool.and_true, _root_.and_self, decide_eq_true_eq,
       ITree_bind_pure]);
     (try llbc_conv_simp)))

local macro "mc_advance" : tactic =>
  `(tactic|
    (repeat (first
       | (amj_guard_is_wp; (first | rw [wp_eq_wpWith] | rw [wpWithAbort_false_eq_wpWith]))
       | (amj_guard_post_reorg; amj_progress (first | (conv => arg 2; arg 4; amj_reduce_post_reorg) | (conv => arg 1; arg 4; amj_reduce_post_reorg)))
       | (amj_guard_beta_let; amj_progress (first | (conv => arg 2; arg 4; dsimp +zetaDelta only) | (conv => arg 1; arg 4; dsimp +zetaDelta only)))
       | (aa_guard_bind_not_later;
          (first
            | rw [LeanDev.ITree.bind_ret]
            | rw [ITree_bind_pure]
            | (iapply wpWith_bind_abs; iintro %k_adv %hk_adv;
               (first | (conv => arg 2; arg 4; arg 1; mc_step_conv) | (conv => arg 1; arg 4; arg 1; mc_step_conv));
               (first | rw [LeanDev.ITree.bind_ret] | rw [ITree_bind_pure]);
               (try (first | (conv => arg 2; arg 4; dsimp +zetaDelta only) | (conv => arg 1; arg 4; dsimp +zetaDelta only)));
               (try simp only [hk_adv]); (try clear hk_adv k_adv))))
       | (amj_guard_head LLBCSharp.bindValSymsValITree;
          (first
            | iapply wpWith_bindValSymsVal_sym
            | (iapply wpWith_bindValSymsVal_abs; iintro %k_adv %hk_adv;
               (first | (conv => arg 2; arg 4; mc_step_conv) | (conv => arg 1; arg 4; mc_step_conv));
               (try simp only [hk_adv]); (try clear hk_adv k_adv))))
       | (amj_guard_head LLBCSharp.applyAssignITree;
          iapply wpWith_applyAssign_abs; iintro %k_adv %hk_adv;
          (first | (conv => arg 2; arg 4; mc_step_conv) | (conv => arg 1; arg 4; mc_step_conv));
          (try simp only [hk_adv]); (try clear hk_adv k_adv))
       | (amj_guard_head ite;
          amj_progress
            (first
              | (conv => arg 2; arg 4; mc_reduce_ite)
              | (conv => arg 1; arg 4; mc_reduce_ite)))
       | (aa_guard_ite_tree; (first | iapply (wpWith_if_pos (by decide)) | iapply (wpWith_if_neg (by decide))))
       | (amj_guard_head ITree.ret; iapply wpWith_ret_wp)
       | (amj_guard_head Pure.pure; iapply wpWith_pure_wp)
       | (amj_guard_head LLBCSharp.translatePlaceITree; amj_progress (first | (conv => arg 2; arg 4; mc_step_conv) | (conv => arg 1; arg 4; mc_step_conv)))
       | (amj_guard_head LLBCSharp.translatePlaceUpdateITree; amj_progress (first | (conv => arg 2; arg 4; mc_step_conv) | (conv => arg 1; arg 4; mc_step_conv)))
       | (amj_guard_head LLBCSharp.applyReorgEndShrLoanITree; iapply wpWith_endShrLoan_wp)
       | (amj_guard_head LLBCSharp.applyReorgEndAbsITree;
          amj_progress
            (first
              | (iapply wpWith_endAbs_ret_nil; isplitl []; next => ipureintro; rfl)
              | (iapply wpWith_endAbs_abs; iintro %k_adv %hk_adv;
                 (first | (conv => arg 2; arg 4; dsimp only [unfoldEndAbsBody]; mc_step_conv)
                        | (conv => arg 1; arg 4; dsimp only [unfoldEndAbsBody]; mc_step_conv));
                 (try (first | (conv => arg 2; arg 4; dsimp +zetaDelta only [LLBCSharp.applyProjLinksITree, LLBCSharp.bindEndAbsPairs])
                             | (conv => arg 1; arg 4; dsimp +zetaDelta only [LLBCSharp.applyProjLinksITree, LLBCSharp.bindEndAbsPairs])));
                 (try simp only [hk_adv]); (try clear hk_adv k_adv))))
       | (amj_guard_head LLBCSharp.applyReorgEndMutITree; amj_progress (first | (conv => arg 2; arg 4; mc_step_conv) | (conv => arg 1; arg 4; mc_step_conv)))
       | (amj_guard_head LLBCSharp.lookupBacksITree; amj_progress (first | (conv => arg 2; arg 4; mc_step_conv) | (conv => arg 1; arg 4; mc_step_conv)))
       | (amj_guard_head LLBCSharp.normalizeFinalBacks; amj_progress (first | (conv => arg 2; arg 4; mc_step_conv) | (conv => arg 1; arg 4; mc_step_conv)))
       | (amj_guard_head LLBCSharp.finalContITree; amj_progress (first | (conv => arg 2; arg 4; mc_step_conv) | (conv => arg 1; arg 4; mc_step_conv)))
       | (amj_guard_match; amj_progress (first | (conv => arg 2; arg 4; mc_step_conv) | (conv => arg 1; arg 4; mc_step_conv))))
     (try (amj_guard_head LLBCSharp.applyCallSymbolicITree;
           iapply wpWith_applyCall_abs; iintro %k_adv %hk_adv;
           (first | (conv => arg 2; arg 4; mc_step_conv) | (conv => arg 1; arg 4; mc_step_conv));
           (try simp only [hk_adv]); (try clear hk_adv k_adv)))))

private theorem wp_mc_worker {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (arcid cid mid : Nat) (γ_u γ_w : GName) :
    ArcCtx mutexCellIntTy arcid (.adt "Mutex" (.nat mid)) -∗
      □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u
          (scopeMutexBody mid (mcMutexPred γ_w) iprop(True)) -∗
      CancelableInvariant.own γ_u (1 : Qp).half -∗
      (γ_w ↪VAR{.own (1 : Qp).half} (0 : Int)) -∗
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (mcWorkerSem [.adt "Arc" (.prod (.nat arcid) (.nat cid))])
        (fun res => iprop(⌜res = .inl (.unit, [])⌝ ∗
          CancelableInvariant.own γ_u (1 : Qp).half ∗
          (γ_w ↪VAR{.own (1 : Qp).half} (1 : Int)))) := by
  iintro #Harc #Hcinv Ho_u Hw
  (first | rw [wp_eq_wpWith] | rw [wpWithAbort_false_eq_wpWith])
  erw [LeanDev.ITree.Iris.wpWith_bind_eq]
  conv => arg 2; arg 4; mc_step_conv
  mc_advance
  (try (first | (conv => arg 2; arg 4; amj_reduce_opt_match) | (conv => arg 1; arg 4; amj_reduce_opt_match)))
  (try wp_step_later); wp_bind; (try wp_step_later)
  wp_apply_wand (wp_arc_deref_extern fnEnv γt mutexCellIntTy (by decide) "arc_deref_amc"
      (arcid, cid) (.adt "Mutex" (.nat mid)) (.adt rfl (.nat mid))) $$ Harc
  iintro %r_d %hr_d
  subst hr_d
  itree_steps
  mc_advance
  (try (first | (conv => arg 2; arg 4; amj_reduce_opt_match) | (conv => arg 1; arg 4; amj_reduce_opt_match)))
  itree_steps
  wp_bind
  wp_apply (wp_mc_replace_mut fnEnv γt mid γ_u γ_w (1 : Qp).half) $$ Hcinv Ho_u Hw
  iintro %res_m ⟨⟨%v_old, %hres_m⟩, Ho_u', Hw'⟩
  subst hres_m
  itree_steps
  mc_advance
  (try (first | (conv => arg 2; arg 4; amj_reduce_opt_match) | (conv => arg 1; arg 4; amj_reduce_opt_match)))
  (try wp_step_later); wp_bind; (try wp_step_later)
  wp_apply_wand (wp_arc_drop_extern fnEnv γt mutexCellIntTy "arc_drop_amc"
      (arcid, cid) (.adt "Mutex" (.nat mid)) (.adt rfl (.nat mid))) $$ Harc
  iintro %r_dr %hr_dr
  subst hr_dr
  itree_steps
  mc_advance
  try itree_steps
  try imodintro
  isplit; · ipureintro; (first | rfl | trivial)
  iframe Ho_u' Hw'

private theorem wp_mc_unwrap_read_inr {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (p_rem : Nat × Nat) (mid : Nat) (γ_u γ_w : GName) :
    ArcCtx mutexCellIntTy p_rem.1 (.adt "Mutex" (.nat mid)) -∗
      □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u
          (scopeMutexBody mid (mcMutexPred γ_w) iprop(True)) -∗
      CancelableInvariant.own γ_u (1 : Qp) -∗
      (γ_w ↪VAR{.own (1 : Qp).half} (1 : Int)) -∗
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (mcUnwrapReadInrSem [.adt "Arc" (.prod (.nat p_rem.1) (.nat p_rem.2))])
        (fun r => iprop(⌜r = .inl (.lit (.int 42), [])⌝)) := by
  iintro #Harc #Hcinv Ho_u Hw
  (first | rw [wp_eq_wpWith] | rw [wpWithAbort_false_eq_wpWith])
  erw [LeanDev.ITree.Iris.wpWith_bind_eq]
  conv => arg 2; arg 4; mc_step_conv
  mc_advance
  (try (first | (conv => arg 2; arg 4; amj_reduce_opt_match) | (conv => arg 1; arg 4; amj_reduce_opt_match)))
  (try wp_step_later); wp_bind; (try wp_step_later)
  wp_apply_wand (wp_arc_deref_extern fnEnv γt mutexCellIntTy (by decide) "arc_deref_amc"
      p_rem (.adt "Mutex" (.nat mid)) (.adt rfl (.nat mid))) $$ Harc
  iintro %r_d %hr_d
  subst hr_d
  itree_steps
  mc_advance
  (try (first | (conv => arg 2; arg 4; amj_reduce_opt_match) | (conv => arg 1; arg 4; amj_reduce_opt_match)))
  itree_steps
  wp_bind
  wp_apply (wp_mc_read_mut fnEnv γt mid γ_u γ_w (1 : Qp)) $$ Hcinv Ho_u Hw
  iintro %res_m ⟨%hres_m, _Ho_u', _Hw'⟩
  subst hres_m
  itree_steps
  mc_advance
  (try (first | (conv => arg 2; arg 4; amj_reduce_opt_match) | (conv => arg 1; arg 4; amj_reduce_opt_match)))
  (try wp_step_later); wp_bind; (try wp_step_later)
  wp_apply_wand (wp_arc_drop_extern fnEnv γt mutexCellIntTy "arc_drop_amc"
      p_rem (.adt "Mutex" (.nat mid)) (.adt rfl (.nat mid))) $$ Harc
  iintro %r_dr %hr_dr
  subst hr_dr
  itree_steps
  mc_advance
  try itree_steps
  try imodintro
  try (ipureintro; (first | rfl | simp))

private theorem wp_mc_unwrap_read {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (arcid cid mid : Nat) (γ_u γ_w : GName) :
    ArcCtx mutexCellIntTy arcid (.adt "Mutex" (.nat mid)) -∗
      □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u
          (scopeMutexBody mid (mcMutexPred γ_w) iprop(True)) -∗
      CancelableInvariant.own γ_u (1 : Qp) -∗
      (γ_w ↪VAR{.own (1 : Qp).half} (1 : Int)) -∗
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (mcUnwrapReadSem [.adt "Arc" (.prod (.nat arcid) (.nat cid))])
        (fun r => iprop(⌜r = .inl (.lit (.int 42), [])⌝)) := by
  iintro #Harc #Hcinv_m Ho_u_full Hw
  (first | rw [wp_eq_wpWith] | rw [wpWithAbort_false_eq_wpWith])
  erw [LeanDev.ITree.Iris.wpWith_bind_eq]
  conv => arg 2; arg 4; mc_step_conv
  mc_advance
  (try (first | (conv => arg 2; arg 4; amj_reduce_opt_match) | (conv => arg 1; arg 4; amj_reduce_opt_match)))
  (try wp_step_later); wp_bind; (try wp_step_later)
  wp_apply_wand (wp_arc_try_unwrap_extern fnEnv γt mutexCellIntTy (by decide) "arc_try_unwrap_amc"
      (arcid, cid) (.adt "Mutex" (.nat mid)) (.adt rfl (.nat mid))) $$ Harc
  iintro %r_unw (%h_unw_l | ⟨%p_rem, ⟨%h_unw_r, %_⟩, #Harc_rem⟩)
  · subst h_unw_l
    itree_steps
    mc_advance
    (try (first | (conv => arg 2; arg 4; amj_reduce_opt_match) | (conv => arg 1; arg 4; amj_reduce_opt_match)))
    dsimp only [mutexIntoInnerCellExtern, mutexIntoInnerExtern, mutexIntoInnerSem,
      LLBC.eraseTyDataLLBC, cellSpec, LLBC.AdtSpec.name, LLBC.AdtSpec.model]
    itree_steps
    wp_bind
    wp_apply (wp_arc_mutex_into_inner_scope fnEnv γt mid γ_u (mcMutexPred γ_w) iprop(True) (.adt "Cell" .nat))
      $$ Hcinv_m Ho_u_full
    iintro %fin HP_fin
    iunfold mcMutexPred at HP_fin
    icases HP_fin with ⟨%cid_f, %w_f, %v_f, ⟨%heq_fin, %hw_v⟩, Hcell_f, Hw_f⟩
    icases _root_.Iris.ghost_var_agree $$ Hw Hw_f with %hw_eq
    have hv42 : v_f = 42 := hw_v hw_eq.symm
    subst hv42
    dsimp only [LLBC.eraseDataTy, LLBC.eraseTyDataLLBC, LLBC.toDataValD, LLBC.toModelVal] at fin heq_fin
    injection heq_fin with _ hmv_f
    injection hmv_f with hcid_eq
    subst fin
    itree_steps
    mc_advance
    (try (first | (conv => arg 2; arg 4; amj_reduce_opt_match) | (conv => arg 1; arg 4; amj_reduce_opt_match)))
    (try wp_step_later); wp_bind; (try wp_step_later)
    wp_apply_wand (wp_cell_into_inner_int_extern fnEnv γt cid_f 42) $$ Hcell_f
    iintro %r_c %hr_c
    subst hr_c
    itree_steps
    mc_advance
    try itree_steps
    try imodintro
    try (ipureintro; (first | rfl | simp))
  · subst h_unw_r
    itree_steps
    mc_advance
    (try (first | (conv => arg 2; arg 4; amj_reduce_opt_match) | (conv => arg 1; arg 4; amj_reduce_opt_match)))
    (try wp_step_later); wp_bind; (try wp_step_later)
    wp_apply_wand (wp_mc_unwrap_read_inr fnEnv γt p_rem mid γ_u γ_w) $$ Harc_rem Hcinv_m Ho_u_full Hw
    iintro %res_r %hres_r
    subst hres_r
    itree_steps
    mc_advance
    try itree_steps
    try imodintro
    try (ipureintro; (first | rfl | simp))

private theorem wp_mc_main_tail {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (arcid cid mid jid : Nat) (γ_u γ_w : GName)
    (Φ_child : Option LLBC.DataVal → IProp GF) :
    ArcCtx mutexCellIntTy arcid (.adt "Mutex" (.nat mid)) -∗
      □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u
          (scopeMutexBody mid (mcMutexPred γ_w) iprop(True)) -∗
      CancelableInvariant.own γ_u (1 : Qp).half -∗
      joinToken jid .unit Φ_child -∗
      (∀ opt_r : Option (LLBCSharp.eraseDataTy (LLBC.eraseTyDataLLBC .unit)),
        Φ_child (opt_r.map (LLBC.toDataValD (LLBC.eraseTyDataLLBC .unit))) -∗
          iprop(∃ r_j : LLBCSharp.eraseDataTy (LLBC.eraseTyDataLLBC .unit), ⌜opt_r = some r_j⌝ ∗
            CancelableInvariant.own γ_u (1 : Qp).half ∗
            (γ_w ↪VAR{.own (1 : Qp).half} (1 : Int)))) -∗
      LeanDev.ITree.Iris.wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (mcMainTailSem [.adt "Arc" (.prod (.nat arcid) (.nat cid)), .adt "JoinHandle" (.nat jid)])
        (fun r => iprop(⌜r = .inl (.lit (.int 42), [])⌝)) := by
  iintro #Harc #Hcinv_m Ho_u_m Htok Hjoin_elim
  (first | rw [wp_eq_wpWith] | rw [wpWithAbort_false_eq_wpWith])
  erw [LeanDev.ITree.Iris.wpWith_bind_eq]
  conv => arg 2; arg 4; mc_step_conv
  mc_advance
  (try (first | (conv => arg 2; arg 4; amj_reduce_opt_match) | (conv => arg 1; arg 4; amj_reduce_opt_match)))
  dsimp only [joinUnitMcExtern, joinExtern, joinSem]
  itree_steps
  wp_bind
  wp_apply (wp_arc_join fnEnv γt jid .unit Φ_child) $$ Htok
  iintro %opt_r HΦ_c
  icases Hjoin_elim $$ %opt_r HΦ_c with ⟨%r_j, %hopt_eq, Ho_u_w', Hw'⟩
  subst hopt_eq
  dsimp only [Option.map]
  ihave Ho_u_full : CancelableInvariant.own γ_u (1 : Qp) $$ [Ho_u_w' Ho_u_m]
  · have hhalf := (Fractional.fractional (Φ := fun q => CancelableInvariant.own (GF := GF) γ_u q)
        (1 : Qp).half (1 : Qp).half).mpr
    rw [Qp.half_add_half] at hhalf
    iapply hhalf
    iframe Ho_u_w' Ho_u_m
  itree_steps
  mc_advance
  (try (first | (conv => arg 2; arg 4; amj_reduce_opt_match) | (conv => arg 1; arg 4; amj_reduce_opt_match)))
  (try wp_step_later); wp_bind; (try wp_step_later)
  wp_apply_wand (wp_mc_unwrap_read fnEnv γt arcid cid mid γ_u γ_w) $$ Harc Hcinv_m Ho_u_full Hw'
  iintro %res_u %hres_u
  subst hres_u
  itree_steps
  mc_advance
  try itree_steps
  try imodintro
  try (ipureintro; (first | rfl | simp))

local macro "mc_main_llbc_simp" : conv =>
  `(conv|
    simp only [LeanDev.ITree.pure_eq_ret, LeanDev.ITree.bind_eq_bind,
      LeanDev.ITree.bind_ret, ITree_bind_pure, LeanDev.ITree.bind_later,
      LeanDev.ITree.bind_vis, LeanDev.ITree.bind_ret_right, LeanDev.ITree.bind_assoc,
      Nat.succ_eq_add_one, Nat.reduceAdd, Nat.succ.injEq,
      LLBCSharp.applyAssignITree, LLBCSharp.finalContITree,
      LLBCSharp.translateRvalITree, LLBCSharp.translateOperandITree,
      LLBCSharp.translatePlaceITree, LLBCSharp.translatePlaceUpdateITree,
      LLBCSharp.EvalArgsListITree, LLBCSharp.bindValSymsValITree,
      getVar_bindDefaultCallBacks, LLBCSharp.bindCallBacks,
      LLBCSharp.bindStaticCallBacks, LLBCSharp.lookupBacksITree,
      LLBCSharp.normalizeFinalBacks, LLBCSharp.normalizeBackIn,
      LLBCSharp.RegionAbs.isStatic, LLBCSharp.staticRegion,
      LLBCSharp.RegionAbs.inSlotData, LLBCSharp.RegionAbs.outSlotData,
      LLBCSharp.RegionAbs.borrowsMutData, LLBCSharp.RegionAbs.borrowMutDataTys,
      LLBCSharp.RegionAbs.projBorrowsData, LLBCSharp.AbsProj.projBorrowsSlotData?,
      LLBCSharp.Val.activeBorrowsMutData, LLBCSharp.defaultValOfDataTy,
      LLBCSharp.evalLitData, LLBCSharp.identKey, LLBCSharp.Place.rootVar,
      LLBCSharp.toSymbolicRval, LLBCSharp.toSymbolicOperand,
      LLBCSharp.toSymbolicPlace, LLBCSharp.toSymbolicField, LLBCSharp.toSymbolicLit,
      LLBCSharp.toSymbolicFunDecl, LLBCSharp.toSymbolicVarTy, LLBCSharp.toSymbolicTy,
      LLBCSharp.Val.isBot,
      LLBCSharp.Val.expandShrLoans_lit, LLBCSharp.Val.expandShrLoans_rawPtr,
      LLBCSharp.Val.expandShrLoans_left, LLBCSharp.Val.expandShrLoans_right,
      LLBCSharp.Val.expandShrLoans_pair, LLBCSharp.Val.expandShrLoans_bot,
      LLBCSharp.Val.expandShrLoans_loanMut, LLBCSharp.Val.expandShrLoans_borrowMut,
      LLBCSharp.Val.expandShrLoans_loanShr, LLBCSharp.Val.expandShrLoans_borrowRes,
      LLBCSharp.Val.expandShrLoans_sym, LLBCSharp.Val.expandShrLoans_symB,
      LLBCSharp.Val.expandShrLoans_ignored, LLBCSharp.Val.expandShrLoans_mkSym,
      LLBCSharp.Val.expandShrLoans_borrowShr,
      LLBCSharp.SemEnv.getVar_setVar, LLBCSharp.SemEnv.getVar_setBack,
      LLBCSharp.SemEnv.getBack_setBack, LLBCSharp.SemEnv.getBack_setVar,
      LLBCSharp.FunDecl.hasNonStaticMutSignature, LLBCSharp.Ty.hasNonStaticMutBorrows,
      LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows,
      LLBCSharp.applyReorgEndAbsITree, LLBCSharp.bindEndAbsPairs,
      LLBCSharp.applyProjLinksITree, LLBCSharp.applyReorgEndShrLoanITree,
      LLBCSharp.translateValCoreITree, LLBCSharp.evalHoleITree,
      LLBCSharp.holeToITreeState, LLBCSharp.holeUpdateITree,
      LLBCSharp.synthesizeToAbsMutBorrowITree, LLBCSharp.synthesizeToAbsSharedLoanITree,
      LLBCSharp.synthesizeToAbsSymBITree, LLBCSharp.synthesizeToAbsWithBorrowsITree,
      LLBCSharp.synthesizeMergeAbsITree, LLBCSharp.synthesizeAbsPermITree,
      LLBCSharp.synthesizeAbsPermProjsITree, LLBCSharp.cancelProjOutTable,
      LLBCSharp.VarKey.prog.injEq, LLBCSharp.VarKey.sym.injEq, LLBCSharp.VarKey.anon.injEq,
      TypedVar.field, TypedVar.moved, TypedVar.copied, TypedVar.deref, TypedVar.borrowed,
      TypedVar.toPlace, TypedVar.name, TypedVar.ty, TypedVar.decl,
      Place.field, Place.moved, Place.copied, Place.deref, Place.borrowed,
      Var.of, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false,
      Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true, Nat.reduceBEq,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false,
      _root_.eq_self, _root_.and_self, decide_eq_true_eq, Function.comp,
      List.beq, List.filter, List.filterMap, List.flatMap, List.flatten,
      List.append, List.find?, List.findSome?, Option.any,
      List.isEmpty, List.foldl, List.foldr, List.map, List.zip, List.zipWith, List.any,
      bne, BEq.beq, ↓reduceIte])

local macro "mc_main_conv" : conv =>
  `(conv|
    ((try dsimp only [mcMainDecl,
       mcVal, mcEnvI, mcEnvU, mcRc, mcOld, mcRetI,
       mcEnv, mcR, mcRm, mcDu, mcRetU, mcA, mcAcl, mcJh, mcUnw, mcMin, mcCin, mcArem,
       mcC0, mcM0, mcJu, Ergonomics.i,
       List.range', List.zip, List.map, List.flatMap, List.foldl, List.foldr]);
     (try mc_main_llbc_simp);
     (try dsimp only)))

local macro "mc_main_advance" : tactic =>
  `(tactic|
    (repeat (first
       | (aa_guard_is_wp; (first | rw [wp_eq_wpWith] | rw [wpWithAbort_false_eq_wpWith]))
       | (amj_guard_post_reorg; amj_progress (first | (conv => arg 2; arg 4; amj_reduce_post_reorg) | (conv => arg 1; arg 4; amj_reduce_post_reorg)))
       | (amj_guard_head LLBCSharp.applyReorgEndShrLoanITree; iapply wpWith_endShrLoan_wp)
       | (amj_guard_head LLBCSharp.applyReorgEndAbsITree;
          amj_progress
            (first
              | (iapply wpWith_endAbs_ret_nil; isplitl []; next => ipureintro; rfl)
              | (iapply wpWith_endAbs_abs; iintro %k_adv %hk_adv;
                 (first | (conv => arg 2; arg 4; dsimp only [unfoldEndAbsBody]; simp only [LLBCSharp.bindDefaultCallBacks, LLBC.FunSig.toSymbolicStub_regions, LLBC.FunSig.toSymbolicStub_retTy, LLBC.FunSig.toSymbolicStub_params, spawnJoinableSig, arcCloneAmcExtern_sig, arcCloneSigOf, arcNewAmcExtern_sig, arcNewSigOf, LLBCSharp.mkStaticOutAbs, LLBCSharp.projOutputAbs, LLBCSharp.projInputsMap, List.range']; mc_main_conv)
                        | (conv => arg 1; arg 4; dsimp only [unfoldEndAbsBody]; simp only [LLBCSharp.bindDefaultCallBacks, LLBC.FunSig.toSymbolicStub_regions, LLBC.FunSig.toSymbolicStub_retTy, LLBC.FunSig.toSymbolicStub_params, spawnJoinableSig, arcCloneAmcExtern_sig, arcCloneSigOf, arcNewAmcExtern_sig, arcNewSigOf, LLBCSharp.mkStaticOutAbs, LLBCSharp.projOutputAbs, LLBCSharp.projInputsMap, List.range']; mc_main_conv));
                 (try (first | (conv => arg 2; arg 4; dsimp +zetaDelta only [LLBCSharp.applyProjLinksITree, LLBCSharp.bindEndAbsPairs])
                             | (conv => arg 1; arg 4; dsimp +zetaDelta only [LLBCSharp.applyProjLinksITree, LLBCSharp.bindEndAbsPairs])));
                 (try simp only [hk_adv]); (try clear hk_adv k_adv))))
       | (amj_guard_head LLBCSharp.applyCallSymbolicITree;
          iapply wpWith_callSymbolic_wp;
          (try (first | (conv => arg 2; arg 4; dsimp +zetaDelta only) | (conv => arg 1; arg 4; dsimp +zetaDelta only))))
       | (amj_guard_beta_let; amj_progress (first | (conv => arg 2; arg 4; dsimp +zetaDelta only [LLBCSharp.applyProjLinksITree, LLBCSharp.bindEndAbsPairs]) | (conv => arg 1; arg 4; dsimp +zetaDelta only [LLBCSharp.applyProjLinksITree, LLBCSharp.bindEndAbsPairs])))
       | (aa_guard_bind_not_later;
          amj_progress
            (iapply wpWith_bind_abs; iintro %k_adv %hk_adv;
             (first
               | ((first | (conv => arg 2; arg 4; arg 1; fast_whnf_to_ret) | (conv => arg 1; arg 4; arg 1; fast_whnf_to_ret));
                  (first
                    | ((first | iapply wpWith_bind_ret_wp | iapply wpWith_bind_pure_wp);
                       (try simp only [hk_adv]); (try clear hk_adv k_adv);
                       (try (first | (conv => arg 2; arg 4; dsimp +zetaDelta only) | (conv => arg 1; arg 4; dsimp +zetaDelta only))))
                    | (rw [LeanDev.ITree.bind_assoc];
                       (try simp only [hk_adv]); (try clear hk_adv k_adv))))
               | ((first | (conv => arg 2; arg 4; arg 1; mc_main_conv) | (conv => arg 1; arg 4; arg 1; mc_main_conv));
                  (first | iapply wpWith_bind_ret_wp | iapply wpWith_bind_pure_wp);
                  (try simp only [hk_adv]); (try clear hk_adv k_adv);
                  (try (first | (conv => arg 2; arg 4; dsimp +zetaDelta only) | (conv => arg 1; arg 4; dsimp +zetaDelta only)))))))
       | (amj_guard_head LLBCSharp.bindValSymsValITree;
          amj_progress
            (first
              | iapply wpWith_bindValSymsVal_sym
              | (iapply wpWith_bindValSymsVal_abs; iintro %k_adv %hk_adv;
                 (first | (conv => arg 2; arg 4; mc_main_conv) | (conv => arg 1; arg 4; mc_main_conv));
                 (try simp only [hk_adv]); (try clear hk_adv k_adv))))
       | (amj_guard_head LLBCSharp.applyAssignITree;
          amj_progress
            (iapply wpWith_applyAssign_abs; iintro %k_adv %hk_adv;
             (first | (conv => arg 2; arg 4; mc_main_conv) | (conv => arg 1; arg 4; mc_main_conv));
             (try simp only [hk_adv]); (try clear hk_adv k_adv)))
       | (amj_guard_head ite;
          amj_progress
            (first
              | (conv => arg 2; arg 4; mc_reduce_ite)
              | (conv => arg 1; arg 4; mc_reduce_ite)))
       | (amj_guard_head ITree.ret; iapply wpWith_ret_wp)
       | (amj_guard_head Pure.pure; iapply wpWith_pure_wp)
       | (amj_guard_match;
          amj_progress
            (first
              | (conv => arg 2; arg 4; dsimp +zetaDelta only [LLBCSharp.applyProjLinksITree, LLBCSharp.bindEndAbsPairs])
              | (conv => arg 1; arg 4; dsimp +zetaDelta only [LLBCSharp.applyProjLinksITree, LLBCSharp.bindEndAbsPairs])
              | (conv => arg 2; arg 4; arg 2; mc_main_conv)
              | (conv => arg 1; arg 4; arg 2; mc_main_conv)))
       | (amj_guard_head LLBCSharp.finalContITree; amj_progress (first | (conv => arg 2; arg 4; mc_main_conv) | (conv => arg 1; arg 4; mc_main_conv)))
       | amj_progress (first | (conv => arg 2; arg 4; aa_expose_head) | (conv => arg 1; arg 4; aa_expose_head)))))

private theorem mcMainFnEnv_cell_new :
    (LLBCSharp.buildFnEnv [("mc_main_tail", mcMainTailSem)] mcExternFnEnv) "cell_new" =
      some cellNewIntExtern.fSem := rfl

private theorem mcMainFnEnv_mutex_new_cell :
    (LLBCSharp.buildFnEnv [("mc_main_tail", mcMainTailSem)] mcExternFnEnv) "mutex_new_cell" =
      some mutexNewCellExtern.fSem := rfl

private theorem mcMainFnEnv_arc_new_amc :
    (LLBCSharp.buildFnEnv [("mc_main_tail", mcMainTailSem)] mcExternFnEnv) "arc_new_amc" =
      some arcNewAmcExtern.fSem := rfl

private theorem mcMainFnEnv_arc_clone_amc :
    (LLBCSharp.buildFnEnv [("mc_main_tail", mcMainTailSem)] mcExternFnEnv) "arc_clone_amc" =
      some arcCloneAmcExtern.fSem := rfl

private theorem mcMainFnEnv_spawn_mc_worker :
    (LLBCSharp.buildFnEnv [("mc_main_tail", mcMainTailSem)] mcExternFnEnv) "spawn_joinable_mc_worker" =
      some spawnMcWorkerExtern.fSem := rfl

private theorem mcMainFnEnv_mc_main_tail :
    (LLBCSharp.buildFnEnv [("mc_main_tail", mcMainTailSem)] mcExternFnEnv) "mc_main_tail" =
      some mcMainTailSem := rfl

private theorem mcMainTail_hasMut_false :
    ((false || (List.map LLBCSharp.toSymbolicVarTy mcMainTailDecl.params).any fun x => x.snd.hasNonStaticMutBorrows) ||
        (LLBCSharp.toSymbolicTy mcMainTailDecl.retTy).hasNonStaticMutBorrows) = false := rfl

private theorem wp_mc_mutex_new_cell_step {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId) (cid : Nat)
    (Φ : LLBCSharp.FnOutcome SpecE → IProp GF) :
    cellModel cid (.lit (.int 10)) -∗
      (∀ (mid : Nat) (γ_u γ_w : GName),
        □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u
            (scopeMutexBody mid (mcMutexPred γ_w) iprop(True)) -∗
          CancelableInvariant.own γ_u (1 : Qp).half -∗
          CancelableInvariant.own γ_u (1 : Qp).half -∗
          (γ_w ↪VAR{.own (1 : Qp).half} (0 : Int)) -∗
          Φ (.inl (.adt "Mutex" (.nat mid), []))) -∗
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (mutexNewCellExtern.fSem [.adt "Cell" (.nat cid)]) Φ := by
  iintro Hcell Hcont
  dsimp only [mutexNewCellExtern, mutexNewExtern, mutexNewSem, LLBC.eraseTyDataLLBC]
  (first | rw [wp_eq_wpWith] | rw [wpWithAbort_false_eq_wpWith])
  wp_bind
  try rw [wpWithAbort_false_eq_wpWith]
  erw [MagicSpecs.wpWith_specE_call]
  conv => arg 2; arg 1; dsimp only [arcDemoMSpecs]
  wp_apply (MagicSpecs.ofDomainsFix_base arcDemoBase (arcSpawnExtra fnEnv) γt)
  dsimp only [arcDemoBase, mutexScopeMagicSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare]
  simp only [show ¬ (("mutex" : String) = "cell") by decide,
    show ¬ (("mutex" : String) = "atomic") by decide, ↓reduceIte]
  erw [show mutexScopeHoare ⟨"mutex", "new", [.adt "Cell" (.nat cid)], none, .data (.adt "Mutex" .nat)⟩ =
      { Idx := Unit, Pre := fun _ => iprop(True), Post := fun _ (mid : Nat) => mutexModel mid (.adt "Cell" (.nat cid)) }
    from rfl]
  imodintro; iexists (); isplit; · ipureintro; trivial
  iintro %mid Hmod_m
  imodintro
  imod (_root_.Iris.ghost_var_alloc (GF := GF) (0 : Int)) with ⟨%γ_w, Hw⟩
  icases (ghost_var_split_half γ_w (0 : Int)).mp $$ Hw with ⟨Hw_inv, Hw_own⟩
  let P_mc := mcMutexPred (GF := GF) γ_w
  imod (CancelableInvariant.alloc (⊤ : CoPset) (userScopeN .@ mid) (scopeMutexBody mid P_mc iprop(True)))
    $$ [Hmod_m Hcell Hw_inv] with ⟨%γ_u, #Hcinv_m, Ho_u⟩
  · inext; iunfold scopeMutexBody; ileft; iexists (.adt "Cell" (.nat cid)); iframe Hmod_m
    iunfold P_mc; iunfold mcMutexPred; iexists cid, 0, 10
    isplit; · ipureintro; exact ⟨rfl, fun h => absurd h (by decide)⟩
    iframe Hcell Hw_inv
  isplit_half Ho_u with Ho_u_w Ho_u_m
  imodintro
  iapply Hcont $$ Hcinv_m Ho_u_w Ho_u_m Hw_own

private theorem wp_mc_spawn_worker_step {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (p_cl : Nat × Nat) (mid : Nat) (γ_u γ_w : GName)
    (hworker : fnEnv "mc_worker" = some mcWorkerSem)
    (Φ_child : Option LLBC.DataVal → IProp GF)
    (hΦ_child : Φ_child = fun opt => match opt with
      | none => iprop(False)
      | some _ => iprop(CancelableInvariant.own γ_u (1 : Qp).half ∗ (γ_w ↪VAR{.own (1 : Qp).half} (1 : Int)))) :
    ArcCtx mutexCellIntTy p_cl.1 (.adt "Mutex" (.nat mid)) -∗
      □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u
          (scopeMutexBody mid (mcMutexPred γ_w) iprop(True)) -∗
      CancelableInvariant.own γ_u (1 : Qp).half -∗
      (γ_w ↪VAR{.own (1 : Qp).half} (0 : Int)) -∗
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (spawnMcWorkerExtern.fSem [.adt "Arc" (.prod (.nat p_cl.1) (.nat p_cl.2))])
        (fun res => iprop(∃ jid : Nat, ⌜res = .inl (.adt "JoinHandle" (.nat jid), [])⌝ ∗
          joinToken jid .unit Φ_child)) := by
  iintro #Harc_cl #Hcinv_m Ho_u_w Hw_own
  dsimp only [spawnMcWorkerExtern, spawnJoinableExtern, spawnJoinableSem]
  subst hΦ_child
  (first | rw [wp_eq_wpWith] | rw [wpWithAbort_false_eq_wpWith])
  wp_bind
  wp_apply (wp_arc_spawn_joinable fnEnv γt "mc_worker" mcWorkerSem
      (.adt "Arc" (.prod (.nat p_cl.1) (.nat p_cl.2))) .unit
      (fun opt => match opt with
        | none => iprop(False)
        | some _ => iprop(CancelableInvariant.own γ_u (1 : Qp).half ∗ (γ_w ↪VAR{.own (1 : Qp).half} (1 : Int))))
      hworker) $$ [Ho_u_w Hw_own]
  · iintro %γt_child !>
    iapply (LeanDev.ITree.Iris.wpWith_wand
      (Φ₁ := fun res => iprop(⌜res = .inl (.unit, [])⌝ ∗
        CancelableInvariant.own γ_u (1 : Qp).half ∗
        (γ_w ↪VAR{.own (1 : Qp).half} (1 : Int))))) $$ [] [Ho_u_w Hw_own]
    · iintro %res ⟨%hres, Ho_u_w', Hw'⟩
      rw [hres]; dsimp only; iframe Ho_u_w' Hw'
    · iapply (wp_mc_worker fnEnv γt_child p_cl.1 p_cl.2 mid γ_u γ_w) $$ Harc_cl Hcinv_m Ho_u_w Hw_own
  iintro %jid Htok_join
  itree_steps
  iexists jid; isplit; · ipureintro; rfl
  iexact Htok_join

private theorem wp_mc_main_tail_step {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (p0 : Nat × Nat) (mid jid : Nat) (γ_u γ_w : GName)
    (Φ_child : Option LLBC.DataVal → IProp GF)
    (hΦ_child : Φ_child = fun opt => match opt with
      | none => iprop(False)
      | some _ => iprop(CancelableInvariant.own γ_u (1 : Qp).half ∗ (γ_w ↪VAR{.own (1 : Qp).half} (1 : Int)))) :
    ArcCtx mutexCellIntTy p0.1 (.adt "Mutex" (.nat mid)) -∗
      □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u
          (scopeMutexBody mid (mcMutexPred γ_w) iprop(True)) -∗
      CancelableInvariant.own γ_u (1 : Qp).half -∗
      joinToken jid .unit Φ_child -∗
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (mcMainTailSem [.adt "Arc" (.prod (.nat p0.1) (.nat p0.2)), .adt "JoinHandle" (.nat jid)])
        (fun r => iprop(⌜r = .inl (.lit (.int 42), [])⌝)) := by
  iintro #Harc #Hcinv_m Ho_u_m Htok_join
  subst hΦ_child
  iapply (wp_mc_main_tail fnEnv γt p0.1 p0.2 mid jid γ_u γ_w
      (fun opt => match opt with
        | none => iprop(False)
        | some _ => iprop(CancelableInvariant.own γ_u (1 : Qp).half ∗ (γ_w ↪VAR{.own (1 : Qp).half} (1 : Int))))) $$
    Harc Hcinv_m Ho_u_m Htok_join []
  iintro %opt_r HΦ_c
  rcases opt_r with _ | ⟨r_j⟩
  · irevert HΦ_c; dsimp only [Option.map]; iintro HΦ_c
    iexfalso; iexact HΦ_c
  irevert HΦ_c; dsimp only [Option.map]; iintro HΦ_c
  icases HΦ_c with ⟨Ho_u_w', Hw'⟩
  iexists r_j; isplit; · ipureintro; rfl
  iframe Ho_u_w' Hw'

private theorem wp_mc_main {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (hworker : fnEnv "mc_worker" = some mcWorkerSem) :
    ⊢@{IProp GF}
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (mcMainSem [])
        (fun r => iprop(⌜Sum.casesOn r (fun ret => ret.1 = .lit (.int 42)) (fun _ => False)⌝)) := by
  istart
  (first | rw [wp_eq_wpWith] | rw [wpWithAbort_false_eq_wpWith])
  mc_main_advance
  (try (first | (conv => arg 2; arg 4; amj_reduce_opt_match) | (conv => arg 1; arg 4; amj_reduce_opt_match)))
  iapply wpWith_bind_abs; iintro %k_c0 %hk_c0
  (try rw [LeanDev.ITree.bind_later])
  (try (rw [LeanDev.ITree.Iris.wpWith_later]; imodintro; inext))
  wp_bind
  wp_apply_wand (wp_cell_new_int_extern fnEnv γt 10)
  iintro %r_c0 ⟨%cid, %hcid_eq, Hcell⟩
  subst hcid_eq
  try dsimp only
  rw [hk_c0]; clear hk_c0 k_c0
  mc_main_advance
  (try (first | (conv => arg 2; arg 4; amj_reduce_opt_match) | (conv => arg 1; arg 4; amj_reduce_opt_match)))
  iapply wpWith_bind_abs; iintro %k_m0 %hk_m0
  (try rw [LeanDev.ITree.bind_later])
  (try (rw [LeanDev.ITree.Iris.wpWith_later]; imodintro; inext))
  wp_bind
  iapply (wp_mc_mutex_new_cell_step fnEnv γt cid) $$ Hcell []
  iintro %mid %γ_u %γ_w #Hcinv_m Ho_u_w Ho_u_m Hw_own
  rw [hk_m0]; clear hk_m0 k_m0
  mc_main_advance
  (try (first | (conv => arg 2; arg 4; amj_reduce_opt_match) | (conv => arg 1; arg 4; amj_reduce_opt_match)))
  iapply wpWith_bind_abs; iintro %k_nw %hk_nw
  (try rw [LeanDev.ITree.bind_later])
  (try (rw [LeanDev.ITree.Iris.wpWith_later]; imodintro; inext))
  wp_bind
  wp_apply_wand (wp_arc_new_extern fnEnv γt mutexCellIntTy "arc_new_amc"
      (.adt "Mutex" (.nat mid)) mid rfl rfl (.adt rfl (.nat mid)))
  iintro %r_nw ⟨%p0, %hr_nw, #Harc⟩
  subst hr_nw
  try dsimp only
  rw [hk_nw]; clear hk_nw k_nw
  mc_main_advance
  (try (first | (conv => arg 2; arg 4; amj_reduce_opt_match) | (conv => arg 1; arg 4; amj_reduce_opt_match)))
  iapply wpWith_bind_abs; iintro %k_cl %hk_cl
  (try rw [LeanDev.ITree.bind_later])
  (try (rw [LeanDev.ITree.Iris.wpWith_later]; imodintro; inext))
  wp_bind
  wp_apply_wand (wp_arc_clone_extern fnEnv γt mutexCellIntTy "arc_clone_amc"
      p0 (.adt "Mutex" (.nat mid)) (.adt rfl (.nat mid))) $$ Harc
  iintro %r_cl ⟨%p_cl, ⟨%hr_cl, %hp_cl⟩, #Harc_cl⟩
  subst hr_cl
  try dsimp only
  rw [hk_cl]; clear hk_cl k_cl
  mc_main_advance
  (try (first | (conv => arg 2; arg 4; amj_reduce_opt_match) | (conv => arg 1; arg 4; amj_reduce_opt_match)))
  iapply wpWith_bind_abs; iintro %k_sp %hk_sp
  (try rw [LeanDev.ITree.bind_later])
  (try (rw [LeanDev.ITree.Iris.wpWith_later]; imodintro; inext))
  wp_bind
  let Φ_child : Option LLBC.DataVal → IProp GF := fun opt =>
    match opt with
    | none => iprop(False)
    | some _ => iprop(CancelableInvariant.own γ_u (1 : Qp).half ∗ (γ_w ↪VAR{.own (1 : Qp).half} (1 : Int)))
  wp_apply_wand (wp_mc_spawn_worker_step fnEnv γt p_cl mid γ_u γ_w hworker Φ_child rfl) $$
    Harc_cl Hcinv_m Ho_u_w Hw_own
  iintro %r_sp ⟨%jid, %hr_sp, Htok_join⟩
  subst hr_sp
  try dsimp only
  rw [hk_sp]; clear hk_sp k_sp
  mc_main_advance
  (try (first | (conv => arg 2; arg 4; amj_reduce_opt_match) | (conv => arg 1; arg 4; amj_reduce_opt_match)))
  iapply wpWith_bind_abs; iintro %k_tl %hk_tl
  (try rw [LeanDev.ITree.bind_later])
  (try wp_step_later)
  (first | rw [LeanDev.ITree.Iris.wpWith_bind_eq] | wp_bind)
  (try wp_step_later)
  wp_apply_wand (wp_mc_main_tail_step fnEnv γt p0 mid jid γ_u γ_w Φ_child rfl) $$
    Harc Hcinv_m Ho_u_m Htok_join
  iintro %res_u %hres_u
  subst hres_u
  try dsimp only
  rw [hk_tl]; clear hk_tl k_tl
  mc_main_advance
  try rw [ITree_pure_eq_ret]
  (first | rw [LeanDev.ITree.Iris.wpWith_ret] | itree_steps)
  try imodintro
  try (ipureintro; (first | rfl | simp))

private theorem mc_externs_sound {GF : BundledGFunctors}
    [inst : LLBC.Iris.LLBCBaseGS .hasLC GF] [instAD : ArcDemoGpreS GF]
    (hadt_eq : mcLinkedProg.adtEnv (hlc := .hasLC) (GF := GF) =
      arcDemoAdtEnv (hlc := .hasLC) (GF := GF)) :
    letI : LLBC.Iris.LLBCGS .hasLC GF := linkedProgGS mcLinkedProg
    ∀ ef ∈ mcLinkedProg.externFuns,
      ExternFnBodySound .NotStuck
        (arcDemoMSpecs (hlc := .hasLC) (GF := GF) mcLinkedProg.fnEnv) mcLinkedProg ef := by
  letI : LLBC.Iris.LLBCGS .hasLC GF := linkedProgGS mcLinkedProg
  have hadt_cell : HasCellAdtEnv (mcLinkedProg.adtEnv (hlc := .hasLC) (GF := GF)) := by
    rw [hadt_eq]; exact arcDemoAdtEnv_hasCellAdtEnv
  have hadt_arc : HasArcAdtEnv (mcLinkedProg.adtEnv (hlc := .hasLC) (GF := GF)) := by
    rw [hadt_eq]; exact arcDemoAdtEnv_hasArcAdtEnv
  have hadt_mutex :
      LLBC.Iris.evalAdtSpecSem (mcLinkedProg.adtEnv (hlc := .hasLC) (GF := GF)) (mutexSpec cellIntTy) =
        mutexSemAdtEntry cellIntTy
          (LLBC.Iris.evalTySem (mcLinkedProg.adtEnv (hlc := .hasLC) (GF := GF)) cellIntTy) := by
    rw [hadt_eq]; exact evalAdtSpecSem_arcDemo_mutex cellIntTy
  have hadt_jh :
      LLBC.Iris.evalAdtSpecSem (mcLinkedProg.adtEnv (hlc := .hasLC) (GF := GF))
          (joinHandleSpec .unit) = joinHandleSemAdtEntry .unit := by
    rw [hadt_eq]; exact evalAdtSpecSem_arcDemo_joinHandle .unit
  have hcell_ms :
      HasCellMagicSpecs (arcDemoMSpecs (hlc := .hasLC) (GF := GF) mcLinkedProg.fnEnv) :=
    hasCellMagicSpecs_arcDemo mcLinkedProg.fnEnv
  have harc_ms :
      HasArcMagicSpecs (arcDemoMSpecs (hlc := .hasLC) (GF := GF) mcLinkedProg.fnEnv) :=
    hasArcMagicSpecs_arcDemo mcLinkedProg.fnEnv
  intro ef hef
  let wfd := LLBCSharp.toSymbolicFunDecl mcWorkerDecl
  extern_mem_cases
  · exact cellNew_externFnBodySound .int (by decide) rfl hadt_cell hcell_ms
  · exact cellGet_externFnBodySound .int rfl (by decide) rfl hadt_cell hcell_ms
  · exact cellReplace_externFnBodySound .int (by decide) rfl hadt_cell hcell_ms
  · exact cellIntoInner_externFnBodySound .int (by decide) rfl hadt_cell hcell_ms
  · exact mutexNewScope_sound (arcDemoMSpecs _) (arcDemoMSpecs_domain_mutex _) (by decide) (by decide) hadt_mutex rfl
  · exact mutexIntoInnerScope_sound (arcDemoMSpecs _) (arcDemoMSpecs_domain_mutex _) (by decide) hadt_mutex rfl
  · exact mutexWithLockScope_sound (arcDemoMSpecs _) (arcDemoMSpecs_domain_mutex _) (by decide) (by decide) (by decide) rfl rfl hadt_mutex rfl
  · exact mutexWithLockScope_sound (arcDemoMSpecs _) (arcDemoMSpecs_domain_mutex _) (by decide) (by decide) (by decide) rfl rfl hadt_mutex rfl
  · exact arcNew_externFnBodySound mutexCellIntTy (by decide) rfl hadt_arc harc_ms
  · exact arcClone_externFnBodySound mutexCellIntTy rfl hadt_arc harc_ms
  · exact arcDeref_externFnBodySound mutexCellIntTy (by decide) rfl hadt_arc harc_ms
  · exact arcDrop_externFnBodySound mutexCellIntTy rfl hadt_arc harc_ms
  · exact arcTryUnwrap_externFnBodySound mutexCellIntTy (by decide) rfl hadt_arc harc_ms
  · exact spawnJoinable_sound (GF := GF) (arcDemoMSpecs (GF := GF) mcLinkedProg.fnEnv)
      (cbName := "mc_worker") (cb_sig := mcWorkerDecl.sig) (cb_locals := wfd.locals)
      (cb_retVar := wfd.retVar) (cb_body := wfd.body)
      rfl (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide) hadt_jh
      (hasSpawnMagicSpecs_arcDemo mcLinkedProg.fnEnv)
  · exact join_sound (GF := GF) (arcDemoMSpecs (GF := GF) mcLinkedProg.fnEnv) rfl (by decide) hadt_jh
      (hasJoinMagicSpecs_arcDemo mcLinkedProg.fnEnv)

/-- Demo 4 end-to-end Iris `.NotStuck` adequacy theorem:
    `Arc<Mutex<Cell<Int>>>` shared with a joinable `thread::spawn` worker (`Send + !Sync` promotion -> `42`). -/
theorem arc_mutex_cell_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "arc_mutex_cell_main" [])
      (initPLProgRtState mcLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) := by
  let hAD : Nonempty (ArcDemoGpreS ArcDemoS) := ⟨instArcDemoGpreS_ArcDemoS⟩
  let instAD : ArcDemoGpreS ArcDemoS := chosenArcDemoGpreS ArcDemoS hAD
  letI : ArcDemoGpreS ArcDemoS := instAD
  refine pl_adequate_lit_of_linkedProg_wp_gen'
    (GF := ArcDemoS) (lp := mcLinkedProg) (sig := mcMainDecl.sig) (l := .int 42)
    (by decide) mcExternFuns_wf
    (fun fd hfd => by
      extern_mem_cases
      · exact ⟨_, rfl, mc_replace_locked_borrowChecksSem⟩
      · exact ⟨_, rfl, mc_read_locked_borrowChecksSem⟩
      · exact ⟨_, rfl, mc_worker_borrowChecksSem⟩
      · exact ⟨_, rfl, mc_unwrap_read_inr_borrowChecksSem⟩
      · exact ⟨_, rfl, mc_unwrap_read_borrowChecksSem⟩
      · exact ⟨_, rfl, mc_main_tail_borrowChecksSem⟩
      · exact ⟨_, rfl, mc_main_borrowChecksSem⟩)
    (fun {inst} => @arcDemoMSpecs .hasLC ArcDemoS (linkedProgGS mcLinkedProg) instAD mcLinkedProg.fnEnv)
    (fun {inst} => @mc_externs_sound ArcDemoS inst instAD (dynArcDemoAdtEnv_eq hAD))
    rfl rfl (by decide)
    (f_sem := mcMainSem) rfl
    (fun {inst} γt => by
      letI : LLBC.Iris.LLBCGS .hasLC ArcDemoS := linkedProgGS mcLinkedProg
      exact wp_mc_main mcLinkedProg.fnEnv γt rfl)

end Demo4

/-- Printable summary of all verified concurrent `Arc<T>` LLBC and PL programs in `UnsafeArc`. -/
def example_unsafe_arc : IO Unit := do
  IO.println "=== unsafe_arc (Arc<T>, Send + Sync, Mutex, AtomicI32, Cell, spawn) ==="
  IO.println ("Demo 1 Arc<Mutex<Int>> + joinable spawn (LLBC):\n" ++
    LLBC.Prog.toStr [bumpLockedDecl, amjWorkerDecl, amjUnwrapReadInrDecl,
      amjUnwrapReadDecl, amjBumpJoinUnwrapDecl, amjMainDecl])
  IO.println ("Demo 1 Arc<Mutex<Int>> + joinable spawn (PL):\n" ++
    PL.Prog.toStr (PL.compileProg [bumpLockedDecl, amjWorkerDecl,
      amjUnwrapReadInrDecl, amjUnwrapReadDecl, amjBumpJoinUnwrapDecl, amjMainDecl] ++
      amjExternFuns.map (·.plDecl)))
  IO.println ("Demo 2 Arc<Mutex<Int>> + detached spawn (LLBC):\n" ++
    LLBC.Prog.toStr [bumpLockedDecl, amdWorkerDecl, amdMainDecl])
  IO.println ("Demo 2 Arc<Mutex<Int>> + detached spawn (PL):\n" ++
    PL.Prog.toStr (PL.compileProg [bumpLockedDecl, amdWorkerDecl, amdMainDecl] ++
      amdExternFuns.map (·.plDecl)))
  IO.println ("Demo 3 Arc<AtomicI32> + joinable spawn (LLBC):\n" ++
    LLBC.Prog.toStr [aaCasAddDecl, aaWorkerDecl, aaMainTailDecl, aaMainDecl])
  IO.println ("Demo 3 Arc<AtomicI32> + joinable spawn (PL):\n" ++
    PL.Prog.toStr (PL.compileProg [aaCasAddDecl, aaWorkerDecl, aaMainTailDecl, aaMainDecl] ++
      aaExternFuns.map (·.plDecl)))
  IO.println ("Demo 4 Arc<Mutex<Cell<Int>>> + joinable spawn (LLBC):\n" ++
    LLBC.Prog.toStr [mcReplaceLockedDecl, mcReadLockedDecl, mcWorkerDecl, mcUnwrapReadInrDecl,
      mcUnwrapReadDecl, mcMainTailDecl, mcMainDecl])
  IO.println ("Demo 4 Arc<Mutex<Cell<Int>>> + joinable spawn (PL):\n" ++
    PL.Prog.toStr (PL.compileProg [mcReplaceLockedDecl, mcReadLockedDecl, mcWorkerDecl,
      mcUnwrapReadInrDecl, mcUnwrapReadDecl, mcMainTailDecl, mcMainDecl] ++
      mcExternFuns.map (·.plDecl)))

end LeanDev.LLBC.UnsafeArc
