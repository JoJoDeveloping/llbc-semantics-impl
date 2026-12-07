import LeanDev.Examples.Lib.Arc
import LeanDev.Examples.UnsafeCellAndCell
import LeanDev.Examples.UnsafeAtomicAndMutex
import LeanDev.Examples.UnsafeSpawnAndScope
import LeanDev.UnsafeAutomation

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
open LeanDev.LLBC.ArcLib
open LeanDev.LLBC.UnsafeCellAndCell.PartB
open LeanDev.LLBC.UnsafeAtomicAndMutex
open LeanDev.LLBC.UnsafeSpawnAndScope
open _root_.Iris _root_.Iris.Std _root_.Iris.Std.LawfulSet _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode _root_.Iris.ProgramLogic

/-! ## Section 1: Composed Ghost State (`ArcDemoGpreS`, `ArcDemoS`) -/

section GhostFunctors

/-- Combined pre-initialization ghost-state class for `Cell<T>`, `AtomicI32`, `Mutex<T>`,
    `JoinHandle<T>`, `spawn`, `GhostVar Int`, and `Arc<T>`. -/
class ArcDemoGpreS (GF : BundledGFunctors)
    extends CellGpreS GF, SpawnScopeGpreS GF, ArcGpreS GF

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

instance instSpawnScopeGpreS_ArcDemoS : SpawnScopeGpreS ArcDemoS where
  jregElem := ⟨16, rfl⟩
  chanElem := ⟨17, rfl⟩
  panicElem := ⟨18, rfl⟩
  ghostInt := @GhostVarG.mk _ _ ⟨19, rfl⟩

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

private structure ContSpec {hlc : HasLC} (GF : BundledGFunctors) [InvGS_gen hlc GF]
    (E : LeanDev.ITree.Effect.{0}) (i : E.I) where
  run : CoPset → (E.O i → IProp GF) → IProp GF
  ne : ∀ M n {Ψ₁ Ψ₂}, (∀ o, Ψ₁ o ≡{n}≡ Ψ₂ o) → run M Ψ₁ ≡{n}≡ run M Ψ₂
  wand_fupd : ∀ M Ψ₁ Ψ₂, ⊢ (∀ o, Ψ₁ o ={M}=∗ Ψ₂ o) -∗ run M Ψ₁ ={M}=∗ run M Ψ₂
  fupd_absorb : ∀ M Ψ, iprop(|={M}=> run M Ψ) ⊢ run M Ψ
  mask_mono : ∀ {M₁ M₂}, M₁ ⊆ M₂ → ∀ Ψ, run M₁ Ψ ⊢ run M₂ Ψ

private def contSpecEmpty {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : LeanDev.ITree.Effect.{0}} (i : E.I) : ContSpec GF E i where
  run M _ := iprop(|={M}=> False)
  ne _ _ _ := fun _ => .rfl
  wand_fupd _ _ _ :=
    wand_intro (sep_elim_right.trans (wand_intro (sep_elim_right.trans fupd_intro)))
  fupd_absorb M _ := by rw [fupd_idem_eq]
  mask_mono hsub _ := fupd_mask_mono hsub

private def magicSpecsOfCont {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : LeanDev.ITree.Effect.{0}} (tbl : ∀ i : E.I, ContSpec GF E i) :
    MagicSpecs GF E where
  run i M Ψ := (tbl i).run M Ψ
  ne i M n _ _ h := (tbl i).ne M n h
  wand_fupd i M Ψ₁ Ψ₂ := (tbl i).wand_fupd M Ψ₁ Ψ₂
  fupd_absorb i M Ψ := (tbl i).fupd_absorb M Ψ
  mask_mono i _ _ hsub Ψ := (tbl i).mask_mono hsub Ψ

private def condContSpec {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : LeanDev.ITree.Effect.{0}} {i : E.I} (p : Prop) [Decidable p]
    (cs : ContSpec GF E i) : ContSpec GF E i where
  run M Ψ := if p then cs.run M Ψ else iprop(|={M}=> False)
  ne M n {Ψ₁ Ψ₂} hΨ := by
    by_cases hp : p
    · simp only [hp, ↓reduceIte]; exact cs.ne M n hΨ
    · simp only [hp, ↓reduceIte]; exact .rfl
  wand_fupd M Ψ₁ Ψ₂ := by
    by_cases hp : p
    · simp only [hp, ↓reduceIte]; exact cs.wand_fupd M Ψ₁ Ψ₂
    · simp only [hp, ↓reduceIte]; exact (contSpecEmpty i).wand_fupd M Ψ₁ Ψ₂
  fupd_absorb M Ψ := by
    by_cases hp : p
    · simp only [hp, ↓reduceIte]; exact cs.fupd_absorb M Ψ
    · simp only [hp, ↓reduceIte]; exact (contSpecEmpty i).fupd_absorb M Ψ
  mask_mono {_ _} hsub Ψ := by
    by_cases hp : p
    · simp only [hp, ↓reduceIte]; exact cs.mask_mono hsub Ψ
    · simp only [hp, ↓reduceIte]; exact (contSpecEmpty i).mask_mono hsub Ψ

private def optContSpec {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : LeanDev.ITree.Effect.{0}} {i : E.I} {α : Type _} (o : Option α)
    (cs : α → ContSpec GF E i) : ContSpec GF E i where
  run M Ψ := match o with | some a => (cs a).run M Ψ | none => iprop(|={M}=> False)
  ne M n {Ψ₁ Ψ₂} hΨ := by
    cases o with
    | none => exact .rfl
    | some a => exact (cs a).ne M n hΨ
  wand_fupd M Ψ₁ Ψ₂ := by
    cases o with
    | none => exact (contSpecEmpty i).wand_fupd M Ψ₁ Ψ₂
    | some a => exact (cs a).wand_fupd M Ψ₁ Ψ₂
  fupd_absorb M Ψ := by
    cases o with
    | none => exact (contSpecEmpty i).fupd_absorb M Ψ
    | some a => exact (cs a).fupd_absorb M Ψ
  mask_mono {_ _} hsub Ψ := by
    cases o with
    | none => exact (contSpecEmpty i).mask_mono hsub Ψ
    | some a => exact (cs a).mask_mono hsub Ψ

private theorem condContSpec_run {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : LeanDev.ITree.Effect.{0}} {i : E.I} (p : Prop) [Decidable p]
    (cs : ContSpec GF E i) (M : CoPset) (Ψ : E.O i → IProp GF) :
    (condContSpec p cs).run M Ψ = if p then cs.run M Ψ else iprop(|={M}=> False) := rfl

private theorem optContSpec_run {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : LeanDev.ITree.Effect.{0}} {i : E.I} {α : Type _} (o : Option α)
    (cs : α → ContSpec GF E i) (M : CoPset) (Ψ : E.O i → IProp GF) :
    (optContSpec o cs).run M Ψ =
      match o with | some a => (cs a).run M Ψ | none => iprop(|={M}=> False) := rfl

section Domains

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]

local instance instInvGS_arcDemo : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS

private def arcJoinContSpec (jid : Nat) (τ : LLBC.Ty) (τ_D : LLBC.DataTy) (op : String)
    (args : List LLBC.DataVal) (extra : Option (Qp × LLBC.Val)) :
    ContSpec GF SpecE ⟨"join", op, args, extra, .optData τ_D⟩ where
  run M Ψ :=
    iprop(|={M}=> ∃ (Φ_child : Option LLBC.DataVal → IProp GF),
      ⌜LLBC.eraseTyDataLLBC τ = τ_D⌝ ∗
      joinToken jid τ Φ_child ∗
      (∀ opt_r : Option (LLBC.eraseDataTy τ_D),
        Φ_child (opt_r.map (LLBC.toDataValD τ_D)) ={M}=∗ Ψ opt_r))
  ne M n _ _ hΨ := by
    refine BIFUpdate.ne.ne (exists_ne fun Φ_child =>
      sep_ne.ne .rfl (sep_ne.ne .rfl ?_))
    exact forall_ne fun o => wand_ne.ne .rfl (BIFUpdate.ne.ne (hΨ o))
  wand_fupd M _ _ := by
    iintro Hw H
    imod H
    icases H with ⟨%Φ_child, %hτ, Htok, Hk⟩
    imodintro; imodintro
    iexists Φ_child
    isplit; · ipureintro; exact hτ
    iframe Htok
    iintro %o HΦ
    imod Hk $$ %o HΦ with HΨ₁
    iapply Hw $$ %o HΨ₁
  fupd_absorb M _ := by rw [fupd_idem_eq]
  mask_mono {_ _} hsub _ := by
    refine (fupd_mask_mono hsub).trans (fupd_mono (exists_mono fun Φ_child =>
      sep_mono_right (sep_mono_right ?_)))
    exact forall_mono fun o => wand_mono_right (fupd_mask_mono hsub)

private def arcJoinMagicSpecsTbl : ∀ c : SpecCall, ContSpec GF SpecE c
  | ⟨"join", op, [.adt nm (.nat jid), encτ], none, .optData τ_D⟩ =>
    condContSpec (op = "join" ∧ nm = "JoinHandle") <|
      optContSpec (decodeTy encτ) fun τ =>
        arcJoinContSpec jid τ τ_D op [.adt nm (.nat jid), encτ] none
  | _ => contSpecEmpty _

/-- Non-recursive `join` domain spec (`MagicSpecs GF SpecE`) for `"join"` / `"join"`. -/
def arcJoinMagicSpecs : MagicSpecs GF SpecE :=
  magicSpecsOfCont arcJoinMagicSpecsTbl

/-- Non-recursive `base` domains (`"cell"`, `"atomic"`, `"mutex"`, `"join"`, `"arc"`)
    for `MagicSpecs.ofDomainsFix`. -/
def arcDemoBase : LLBC.ThreadId → String → MagicSpecs GF SpecE :=
  fun γt dom =>
    if dom = "cell" then cellMagicSpecs γt
    else if dom = "atomic" then atomicMagicSpecs
    else if dom = "mutex" then mutexScopeMagicSpecs
    else if dom = "join" then arcJoinMagicSpecs
    else if dom = "arc" then arcMagicSpecs
    else MagicSpecs.empty

private def arcSpawnDetachedContSpec (cb_sem : LLBCSharp.FnSem SpecE) (hv_env : LLBC.DataVal)
    (self : ThreadMagicSpecs GF SpecE) (dom op : String) (args : List LLBC.DataVal)
    (extra : Option (Qp × LLBC.Val)) :
    ContSpec GF SpecE ⟨dom, op, args, extra, .data .unit⟩ where
  run M Ψ :=
    iprop(|={M}=>
      (∀ γt_child : LLBC.ThreadId,
        ▷ wpWith (self γt_child) ⊤ iprop(True) (cb_sem [hv_env]) (fun _ => iprop(True))) ∗
      Ψ ())
  ne M n _ _ hΨ := BIFUpdate.ne.ne (sep_ne.ne .rfl (hΨ ()))
  wand_fupd M _ _ := by
    iintro Hw H
    imod H; icases H with ⟨Hchild, HΨ⟩
    imod Hw $$ %() HΨ with HΨ'
    imodintro; iframe Hchild HΨ'
  fupd_absorb M _ := by rw [fupd_idem_eq]
  mask_mono {_ _} hsub _ := fupd_mask_mono hsub

private def arcSpawnJoinableContSpec (τ_R : LLBC.Ty) (aname : String)
    (cb_sem : LLBCSharp.FnSem SpecE) (hv_env : LLBC.DataVal)
    (self : ThreadMagicSpecs GF SpecE) (dom op : String) (args : List LLBC.DataVal)
    (extra : Option (Qp × LLBC.Val)) :
    ContSpec GF SpecE ⟨dom, op, args, extra, .data (.adt aname .nat)⟩ where
  run M Ψ :=
    iprop(|={M}=> ∃ (Φ_child : Option LLBC.DataVal → IProp GF),
      (∀ γt_child : LLBC.ThreadId,
        ▷ wpWith (self γt_child) ⊤ (Φ_child none) (cb_sem [hv_env])
          (fun (r_hv, _) => Φ_child (some r_hv))) ∗
      (∀ jid : Nat, joinToken jid τ_R Φ_child ={M}=∗ Ψ jid))
  ne M n _ _ hΨ := by
    refine BIFUpdate.ne.ne (exists_ne fun Φ_child => sep_ne.ne .rfl ?_)
    exact forall_ne fun jid => wand_ne.ne .rfl (BIFUpdate.ne.ne (hΨ jid))
  wand_fupd M _ _ := by
    iintro Hw H
    imod H; icases H with ⟨%Φ_child, Hchild, Hk⟩
    imodintro; imodintro
    iexists Φ_child; iframe Hchild
    iintro %jid Htok
    imod Hk $$ %jid Htok with HΨ
    iapply Hw $$ %jid HΨ
  fupd_absorb M _ := by rw [fupd_idem_eq]
  mask_mono {_ _} hsub _ := by
    refine (fupd_mask_mono hsub).trans (fupd_mono (exists_mono fun Φ_child =>
      sep_mono_right (forall_mono fun jid => wand_mono_right (fupd_mask_mono hsub))))

private def arcSpawnContTbl (fnEnv : LLBCSharp.FnEnv SpecE) (self : ThreadMagicSpecs GF SpecE) :
    ∀ c : SpecCall, ContSpec GF SpecE c
  | ⟨dom, op, args, extra, ret⟩ =>
    match extra with
    | some _ => contSpecEmpty _
    | none =>
      match ret with
      | .data retD =>
        match retD with
        | .unit =>
          condContSpec (op = "detached") <|
            match args with
            | [a0, hv_env] =>
              match a0 with
              | .adt cbName .unit =>
                optContSpec (fnEnv cbName) fun cb_sem =>
                  arcSpawnDetachedContSpec cb_sem hv_env self dom op [.adt cbName .unit, hv_env] none
              | _ => contSpecEmpty _
            | _ => contSpecEmpty _
        | .adt aname amodel =>
          match amodel with
          | .nat =>
            condContSpec (aname = "JoinHandle" ∧ op = "joinable") <|
              match args with
              | [a0, hv_env, encτ] =>
                match a0 with
                | .adt cbName .unit =>
                  optContSpec (decodeTy encτ) fun τ_R =>
                    optContSpec (fnEnv cbName) fun cb_sem =>
                      arcSpawnJoinableContSpec τ_R aname cb_sem hv_env self dom op
                        [.adt cbName .unit, hv_env, encτ] none
                | _ => contSpecEmpty _
              | _ => contSpecEmpty _
          | _ => contSpecEmpty _
        | _ => contSpecEmpty _
      | _ => contSpecEmpty _

private def arcSpawnExtraSpecs (fnEnv : LLBCSharp.FnEnv SpecE) (self : ThreadMagicSpecs GF SpecE) :
    MagicSpecs GF SpecE :=
  magicSpecsOfCont (arcSpawnContTbl fnEnv self)

private theorem arcSpawnExtraSpecs_run (fnEnv : LLBCSharp.FnEnv SpecE)
    (self : ThreadMagicSpecs GF SpecE) (c : SpecCall) (M : CoPset)
    (Ψ : c.ret.TypeOf → IProp GF) :
    (arcSpawnExtraSpecs (hlc := hlc) (GF := GF) fnEnv self).run c M Ψ =
      (arcSpawnContTbl fnEnv self c).run M Ψ := rfl

/-- Recursive `extra` domain (`"spawn"`) for `MagicSpecs.ofDomainsFix`. -/
def arcSpawnExtra (fnEnv : LLBCSharp.FnEnv SpecE) :
    ThreadMagicSpecs GF SpecE → LLBC.ThreadId → String → MagicSpecs GF SpecE :=
  fun self _ dom =>
    if dom = "spawn" then arcSpawnExtraSpecs fnEnv self
    else MagicSpecs.empty

instance instContractiveArcSpawnExtra (fnEnv : LLBCSharp.FnEnv SpecE) :
    OFE.Contractive (arcSpawnExtra (hlc := hlc) (GF := GF) fnEnv) where
  distLater_dist {n x y} h γt dom c M Ψ := by
    dsimp only [arcSpawnExtra]
    by_cases hsp : dom = "spawn"
    · simp only [hsp, ↓reduceIte, arcSpawnExtraSpecs_run]
      rcases c with ⟨cdom, op, args, extra, ret⟩
      dsimp only [arcSpawnContTbl]
      cases extra with
      | some _ => dsimp only; exact .rfl
      | none =>
      cases ret with
      | data retD =>
        cases retD with
        | unit =>
          rw [condContSpec_run, condContSpec_run]
          by_cases hop : op = "detached"
          · simp only [hop, ↓reduceIte]
            rcases args with _ | ⟨a0, _ | ⟨hv_env, _ | _⟩⟩
            · dsimp only; exact .rfl
            · dsimp only; exact .rfl
            · cases a0 with
              | adt cbName mv =>
                cases mv with
                | unit =>
                  rw [optContSpec_run, optContSpec_run]
                  cases fnEnv cbName with
                  | none => dsimp only; exact .rfl
                  | some cb_sem =>
                    dsimp only [arcSpawnDetachedContSpec]
                    refine BIFUpdate.ne.ne (sep_ne.ne (forall_ne fun γt_child => ?_) .rfl)
                    exact (ThreadMagicSpecs.instContractiveLaterWpWithThread γt_child ⊤ iprop(True)
                      (cb_sem [hv_env]) (fun _ => iprop(True))).distLater_dist h
                | _ => dsimp only; exact .rfl
              | _ => dsimp only; exact .rfl
            · dsimp only; exact .rfl
          · simp only [hop, ↓reduceIte]; exact .rfl
        | adt aname amodel =>
          cases amodel with
          | nat =>
            rw [condContSpec_run, condContSpec_run]
            by_cases hcond : aname = "JoinHandle" ∧ op = "joinable"
            · simp only [hcond]
              rcases args with _ | ⟨a0, _ | ⟨hv_env, _ | ⟨encτ, _ | _⟩⟩⟩
              · dsimp only; exact .rfl
              · dsimp only; exact .rfl
              · dsimp only; exact .rfl
              · cases a0 with
                | adt cbName mv =>
                  cases mv with
                  | unit =>
                    rw [optContSpec_run, optContSpec_run]
                    cases decodeTy encτ with
                    | none => dsimp only; exact .rfl
                    | some τ_R =>
                      dsimp only
                      rw [optContSpec_run, optContSpec_run]
                      cases fnEnv cbName with
                      | none => dsimp only; exact .rfl
                      | some cb_sem =>
                        dsimp only [arcSpawnJoinableContSpec]
                        refine BIFUpdate.ne.ne (exists_ne fun Φ_child =>
                          sep_ne.ne (forall_ne fun γt_child => ?_) .rfl)
                        exact (ThreadMagicSpecs.instContractiveLaterWpWithThread γt_child ⊤
                          (Φ_child none) (cb_sem [hv_env])
                          (fun (r_hv, _) => Φ_child (some r_hv))).distLater_dist h
                  | _ => dsimp only; exact .rfl
                | _ => dsimp only; exact .rfl
              · dsimp only; exact .rfl
            · simp only [hcond, ↓reduceIte]; exact .rfl
          | _ => dsimp only; exact .rfl
        | _ => dsimp only; exact .rfl
      | _ => dsimp only; exact .rfl
    · simp only [hsp, ↓reduceIte, MagicSpecs.empty_run]; exact .rfl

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

theorem arcDemoMSpecs_domain_join (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF) (hc : c.domain = "join") :
    (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt).run c M Ψ ⊢
      arcJoinMagicSpecs.run c M Ψ := by
  rw [arcDemoMSpecs, MagicSpecs.ofDomainsFix_unfold]
  dsimp only [MagicSpecs.ofDomains, MagicSpecs.or, arcDemoBase, arcSpawnExtra]
  rw [hc]
  simp only [show ¬ (("join" : String) = "cell") by decide,
    show ¬ (("join" : String) = "atomic") by decide,
    show ¬ (("join" : String) = "mutex") by decide, ↓reduceIte,
    show ¬ (("join" : String) = "spawn") by decide, MagicSpecs.empty_run]
  iintro H
  iapply arcJoinMagicSpecs.fupd_absorb
  imod H
  icases H with (H | H)
  · imodintro; iexact H
  · imod H; iexfalso; iexact H

theorem arcDemoMSpecs_domain_spawn (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF) (hc : c.domain = "spawn") :
    (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt).run c M Ψ ⊢
      (arcSpawnExtraSpecs fnEnv (arcDemoMSpecs fnEnv)).run c M Ψ := by
  have hunf : (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt).run c M Ψ =
      (MagicSpecs.ofDomains fun dom => MagicSpecs.or (arcDemoBase γt dom)
        (arcSpawnExtra fnEnv (arcDemoMSpecs fnEnv) γt dom)).run c M Ψ := by
    conv => rhs; unfold arcDemoMSpecs
    conv => lhs; rw [arcDemoMSpecs, MagicSpecs.ofDomainsFix_unfold]
  rw [hunf]
  dsimp only [MagicSpecs.ofDomains, MagicSpecs.or, arcDemoBase, arcSpawnExtra]
  rw [hc]
  simp only [show ¬ (("spawn" : String) = "cell") by decide,
    show ¬ (("spawn" : String) = "atomic") by decide,
    show ¬ (("spawn" : String) = "mutex") by decide,
    show ¬ (("spawn" : String) = "join") by decide,
    show ¬ (("spawn" : String) = "arc") by decide, ↓reduceIte, MagicSpecs.empty_run]
  iintro H
  iapply (arcSpawnExtraSpecs fnEnv (arcDemoMSpecs fnEnv)).fupd_absorb
  imod H
  icases H with (H | H)
  · imod H; iexfalso; iexact H
  · imodintro; iexact H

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
  dsimp only [arcSpawnExtra, arcSpawnExtraSpecs, magicSpecsOfCont, arcSpawnContTbl]
  simp only [↓reduceIte]
  rw [condContSpec_run]
  simp only [↓reduceIte]
  rw [optContSpec_run, hcb]
  dsimp only [arcSpawnDetachedContSpec]
  imodintro
  iframe Hchild

theorem wp_arc_spawn_joinable (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (cbName : LLBC.FunName) (cb_sem : LLBCSharp.FnSem SpecE) (hv_env : LLBC.DataVal)
    (τ_R : LLBC.Ty) (Φ_child : Option LLBC.DataVal → IProp GF)
    (hcb : fnEnv cbName = some cb_sem) :
    ⊢@{IProp GF}
      (∀ γt_child : LLBC.ThreadId,
        ▷ wpWith (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt_child) ⊤ (Φ_child none)
            (cb_sem [hv_env]) (fun (r_hv, _) => Φ_child (some r_hv))) -∗
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (SpecE.call "spawn" "joinable" [.adt cbName .unit, hv_env, encodeTy τ_R]
          (.data (.adt "JoinHandle" .nat)))
        (fun jid : Nat => joinToken jid τ_R Φ_child) := by
  iintro Hchild
  erw [MagicSpecs.wp_specE_call]
  dsimp only [arcDemoMSpecs]
  iapply (MagicSpecs.ofDomainsFix_extra arcDemoBase (arcSpawnExtra fnEnv) γt)
  dsimp only [arcSpawnExtra, arcSpawnExtraSpecs, magicSpecsOfCont, arcSpawnContTbl]
  simp only [↓reduceIte]
  rw [condContSpec_run]
  simp only [_root_.and_self, ↓reduceIte]
  rw [optContSpec_run, decodeTy_encode]
  dsimp only
  rw [optContSpec_run, hcb]
  dsimp only [arcSpawnJoinableContSpec]
  imodintro
  iexists Φ_child
  iframe Hchild
  iintro %jid Htok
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
  dsimp only [arcDemoBase, arcJoinMagicSpecs, magicSpecsOfCont, arcJoinMagicSpecsTbl]
  simp only [show ¬ (("join" : String) = "cell") by decide,
    show ¬ (("join" : String) = "atomic") by decide,
    show ¬ (("join" : String) = "mutex") by decide, ↓reduceIte]
  rw [condContSpec_run]
  simp only [_root_.and_self, ↓reduceIte]
  rw [optContSpec_run, decodeTy_encode]
  dsimp only [arcJoinContSpec]
  imodintro
  iexists Φ_child
  isplit; · ipureintro; rfl
  iframe Htok
  iintro %opt_r HΦ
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

end Domains

end ContSpecsAndComposedMSpecs

/-! ## Section 4: `ExternFnBodySound` for `spawn`, `join`, and Polymorphic `mutexScope` in `arcDemoMSpecs` -/

section SoundnessInArcDemo

private theorem toLLBCTy_toSymbolicTy :
    ∀ (τ : LLBC.Ty), LLBCSharp.IrisWP.toLLBCTy (LLBCSharp.toSymbolicTy τ) = τ
  | .bool => rfl
  | .int => rfl
  | .unit => rfl
  | .pair τ₀ τ₁ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.toLLBCTy,
        toLLBCTy_toSymbolicTy τ₀, toLLBCTy_toSymbolicTy τ₁]
  | .sum τ₀ τ₁ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.toLLBCTy,
        toLLBCTy_toSymbolicTy τ₀, toLLBCTy_toSymbolicTy τ₁]
  | .ref r τ => by simp only [LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.toLLBCTy, toLLBCTy_toSymbolicTy τ]
  | .refMut r τ => by simp only [LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.toLLBCTy, toLLBCTy_toSymbolicTy τ]
  | .rawPtr τ => by simp only [LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.toLLBCTy, toLLBCTy_toSymbolicTy τ]
  | .unsafeCell τ => by simp only [LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.toLLBCTy, toLLBCTy_toSymbolicTy τ]
  | .adt _ => rfl

private theorem hasBorrows_toSymbolicTy :
    ∀ (τ : LLBC.Ty), (LLBCSharp.toSymbolicTy τ).hasBorrows = τ.hasBorrows
  | .bool => rfl
  | .int => rfl
  | .unit => rfl
  | .pair τ₀ τ₁ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, LLBC.Ty.hasBorrows,
        hasBorrows_toSymbolicTy τ₀, hasBorrows_toSymbolicTy τ₁]
  | .sum τ₀ τ₁ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, LLBC.Ty.hasBorrows,
        hasBorrows_toSymbolicTy τ₀, hasBorrows_toSymbolicTy τ₁]
  | .ref _ _ => rfl
  | .refMut _ _ => rfl
  | .rawPtr _ => rfl
  | .unsafeCell τ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, LLBC.Ty.hasBorrows,
        hasBorrows_toSymbolicTy τ]
  | .adt _ => rfl

mutual
private theorem isSend_toSymbolicTy :
    ∀ (τ : LLBC.Ty), (LLBCSharp.toSymbolicTy τ).isSend = τ.isSend
  | .bool | .int | .unit | .rawPtr _ | .adt _ => rfl
  | .pair τ₀ τ₁ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isSend, LLBC.Ty.isSend,
        isSend_toSymbolicTy τ₀, isSend_toSymbolicTy τ₁]
  | .sum τ₀ τ₁ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isSend, LLBC.Ty.isSend,
        isSend_toSymbolicTy τ₀, isSend_toSymbolicTy τ₁]
  | .unsafeCell τ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isSend, LLBC.Ty.isSend, isSend_toSymbolicTy τ]
  | .ref _ τ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isSend, LLBC.Ty.isSend, isSync_toSymbolicTy τ]
  | .refMut _ τ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isSend, LLBC.Ty.isSend, isSend_toSymbolicTy τ]

private theorem isSync_toSymbolicTy :
    ∀ (τ : LLBC.Ty), (LLBCSharp.toSymbolicTy τ).isSync = τ.isSync
  | .bool | .int | .unit | .rawPtr _ | .adt _ => rfl
  | .pair τ₀ τ₁ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isSync, LLBC.Ty.isSync,
        isSync_toSymbolicTy τ₀, isSync_toSymbolicTy τ₁]
  | .sum τ₀ τ₁ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isSync, LLBC.Ty.isSync,
        isSync_toSymbolicTy τ₀, isSync_toSymbolicTy τ₁]
  | .unsafeCell _ => rfl
  | .ref _ τ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isSync, LLBC.Ty.isSync, isSync_toSymbolicTy τ]
  | .refMut _ τ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isSync, LLBC.Ty.isSync, isSync_toSymbolicTy τ]
end

private theorem sizeof_toSymbolicTy :
    ∀ (τ : LLBC.Ty), (LLBCSharp.toSymbolicTy τ).sizeof = τ.sizeof
  | .bool | .int | .unit | .ref _ _ | .refMut _ _ | .rawPtr _ | .adt _ => rfl
  | .pair τ₀ τ₁ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.sizeof, LLBC.Ty.sizeof,
        sizeof_toSymbolicTy τ₀, sizeof_toSymbolicTy τ₁]
  | .sum τ₀ τ₁ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.sizeof, LLBC.Ty.sizeof,
        sizeof_toSymbolicTy τ₀, sizeof_toSymbolicTy τ₁]
  | .unsafeCell τ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.sizeof, LLBC.Ty.sizeof, sizeof_toSymbolicTy τ]

private theorem hasMutBorrows_false_of_hasBorrows_false
    {τ : LLBCSharp.Ty} (h : τ.hasBorrows = Bool.false) : τ.hasMutBorrows = Bool.false :=
  LLBCSharp.IrisWP.hasMutBorrows_false_of_hasBorrows_false h

private theorem tyMatchesLLBC_to_ownPlainValTy
    {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : LLBC.DataVal}
    (hnb : τ.hasBorrows = Bool.false)
    (htm : LLBCSharp.IrisWP.TyMatchesLLBC τ v hv) :
    LLBCSharp.IrisWP.OwnPlainValTy τ v hv :=
  LLBCSharp.IrisWP.TyMatchesLLBC.inv_plain hnb htm

private theorem tyMatchesLLBC_to_ownPlainValTyLLBC {τ : LLBC.Ty} {v : LLBC.Val} {hv : LLBC.DataVal}
    (hnb : τ.hasBorrows = Bool.false)
    (htm : LLBCSharp.IrisWP.TyMatchesLLBC (LLBCSharp.toSymbolicTy τ) v hv) :
    LLBC.OwnPlainValTyLLBC τ v hv := by
  have hnb_sym : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false :=
    (hasBorrows_toSymbolicTy τ).trans hnb
  have hown := tyMatchesLLBC_to_ownPlainValTy hnb_sym htm
  have hll := LLBCSharp.IrisWP.OwnPlainValTy.to_llbc.mp hown
  rwa [toLLBCTy_toSymbolicTy τ] at hll

private theorem llbcShrLeaves_eq_nil_aux (τ : LLBCSharp.Ty) (v_llbc : LLBC.Val) (hv : LLBC.DataVal)
    (hnb : τ.hasBorrows = Bool.false) : LLBCSharp.IrisWP.llbcShrLeaves τ v_llbc hv = [] := by
  induction τ generalizing v_llbc hv with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    cases v_llbc <;> cases hv <;> simp [LLBCSharp.IrisWP.llbcShrLeaves, ih₀, ih₁, hnb.1, hnb.2]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    cases v_llbc <;> cases hv <;> simp [LLBCSharp.IrisWP.llbcShrLeaves, ih₀, ih₁, hnb.1, hnb.2]
  | ref _ _ | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at hnb
  | bool | int | unit | rawPtr _ _ | unsafeCell _ | adt _ =>
    cases v_llbc <;> cases hv <;> rfl

private theorem llbcShrLeaves_eq_nil_of_hasBorrows {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : LLBC.DataVal}
    (hnb : τ.hasBorrows = Bool.false)
    (_htm : LLBCSharp.IrisWP.TyMatchesLLBC τ v hv) :
    LLBCSharp.IrisWP.llbcShrLeaves τ v hv = [] :=
  llbcShrLeaves_eq_nil_aux τ v hv hnb

private theorem llbcLoansAt_eq_nil_of_hasBorrows (ρ : LLBC.RegionVar)
    {τ : LLBCSharp.Ty} {v : LLBC.Val} (hnb : τ.hasBorrows = Bool.false) :
    LLBCSharp.IrisWP.llbcLoansAt ρ τ v = [] := by
  induction τ generalizing v with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    cases v <;> simp [LLBCSharp.IrisWP.llbcLoansAt, ih₀ hnb.1, ih₁ hnb.2]
  | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at hnb
  | bool | int | unit | rawPtr _ _ | unsafeCell _ | adt _ | sum _ _ | ref _ _ =>
    cases v <;> rfl

private theorem tyMatchesLLBC_sizeof_eq
    {τ : LLBCSharp.Ty} {v_llbc : LLBC.Val} {hv : LLBC.DataVal}
    (htm : LLBCSharp.IrisWP.TyMatchesLLBC τ v_llbc hv) : v_llbc.sizeof = τ.sizeof :=
  LLBCSharp.IrisWP.TyMatchesLLBC.sizeof_eq htm

private theorem ownPlainValTyLLBC_exists_raw :
    ∀ {τ : LLBC.Ty} {v : LLBC.Val} {hv : LLBC.DataVal},
      LLBC.OwnPlainValTyLLBC τ v hv →
      ∃ r : LLBC.eraseDataTy (LLBC.eraseTyDataLLBC τ),
        LLBC.toDataValD (LLBC.eraseTyDataLLBC τ) r = hv
  | _, _, _, .bool b => ⟨b, rfl⟩
  | _, _, _, .int n => ⟨n, rfl⟩
  | _, _, _, .unit => ⟨(), rfl⟩
  | _, _, _, .rawPtr a off _ => ⟨⟨a, off⟩, by simp [LLBC.toDataValD]⟩
  | _, _, _, .unsafeCell (cid := cid) _ => ⟨cid, rfl⟩
  | _, _, _, .adt hmv _ => by
      have ex : ∀ {mv : LLBC.ModelVal} {m : LLBC.ModelTy},
          LLBC.ModelValHasTy mv m → ∃ r : m.LeanTy, LLBC.toModelVal m r = mv := by
        intro mv m hmv
        induction hmv with
        | nat n => exact ⟨n, rfl⟩
        | int n => exact ⟨n, rfl⟩
        | bool b => exact ⟨b, rfl⟩
        | unit => exact ⟨(), rfl⟩
        | prod _ _ ih0 ih1 =>
            obtain ⟨r0, h0⟩ := ih0; obtain ⟨r1, h1⟩ := ih1
            exact ⟨(r0, r1), by dsimp only [LLBC.toModelVal]; rw [h0, h1]⟩
        | inl _ ih => obtain ⟨r, h⟩ := ih; exact ⟨.inl r, by dsimp only [LLBC.toModelVal]; rw [h]⟩
        | inr _ ih => obtain ⟨r, h⟩ := ih; exact ⟨.inr r, by dsimp only [LLBC.toModelVal]; rw [h]⟩
        | listNil => exact ⟨[], rfl⟩
        | listCons _ _ ih0 ih1 =>
            obtain ⟨r0, h0⟩ := ih0; obtain ⟨r1, h1⟩ := ih1
            exact ⟨r0 :: r1, by change (LLBC.toModelVal _ r0).listCons (LLBC.toModelVal _ r1) = _; rw [h0, h1]⟩
      obtain ⟨r, hr⟩ := ex hmv
      exact ⟨r, by simp [LLBC.toDataValD, hr]⟩
  | _, _, _, .pair h0 h1 =>
      let ⟨r0, hr0⟩ := ownPlainValTyLLBC_exists_raw h0
      let ⟨r1, hr1⟩ := ownPlainValTyLLBC_exists_raw h1
      ⟨(r0, r1), by simp [LLBC.toDataValD, hr0, hr1]⟩
  | _, _, _, .left h _ =>
      let ⟨r, hr⟩ := ownPlainValTyLLBC_exists_raw h
      ⟨.inl r, by simp [LLBC.toDataValD, hr]⟩
  | _, _, _, .right h _ =>
      let ⟨r, hr⟩ := ownPlainValTyLLBC_exists_raw h
      ⟨.inr r, by simp [LLBC.toDataValD, hr]⟩

private theorem wp_callWrap_bind {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {s : Iris.Stuckness} {E : CoPset} {Φ : PL.Iris.RtVal → IProp GF}
    {lbs : List PL.BlockId} {retBlock : PL.BlockId} {retSz : Nat} {e : PL.Iris.Expr} :
    WP e @ s; E {{ w,
      WP (PL.Iris.Expr.callWrap lbs retBlock retSz (.val w)) @ s; E {{ Φ }} }} ⊢
      WP (PL.Iris.Expr.callWrap lbs retBlock retSz e) @ s; E {{ Φ }} :=
  PL.Iris.wp_bind_fillItem (.callWrap lbs retBlock retSz) e

private theorem wp_callWrap_twp {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {lbs : List PL.BlockId} {retBlock : PL.BlockId} {retSz : Nat}
    {e : PL.Iris.Expr} {Φ : PL.Iris.RtVal → IProp GF} :
    ⊢@{IProp GF}
      WP e @ st ; E [{ v, WP (PL.Iris.Expr.callWrap lbs retBlock retSz (.val v)) @ st ; E {{ Φ }} }] -∗
      WP (PL.Iris.Expr.callWrap lbs retBlock retSz e) @ st ; E {{ Φ }} := by
  iintro H
  have hb : PL.Iris.Expr.callWrap lbs retBlock retSz e =
      (PL.Iris.EctxItem.callWrap lbs retBlock retSz).fillItem e := rfl
  rw [hb]
  iapply (PL.Iris.wp_bind_fillItem (.callWrap lbs retBlock retSz))
  iapply _root_.Iris.twp.to_wp
  dsimp only [PL.Iris.EctxItem.fillItem]
  iexact H

private theorem qp_half_add_quarter : (1 : Qp).half + Qp.quarter = Qp.threeQuarters :=
  Subtype.ext (by grind)

private theorem qp_quarter_add_quarter : Qp.quarter + Qp.quarter = (1 : Qp).half :=
  Subtype.ext (by grind)

private theorem qp_threeQuarters_add_quarter : Qp.threeQuarters + Qp.quarter = 1 :=
  Subtype.ext (by grind)

private theorem chan_n0_sub {cid : Nat} {E : CoPset} (hsub : ↑LLBC.Iris.syncN ⊆ E) :
    (↑((LLBC.Iris.chanN .@ cid) .@ (0 : Nat)) : CoPset) ⊆ E :=
  CoPset.subseteq_trans (nclose_subseteq _ _)
    (CoPset.subseteq_trans (nclose_subseteq _ _)
      (CoPset.subseteq_trans LLBC.Iris.chanN_sub_syncN hsub))

private theorem chan_n1_sub {cid : Nat} {E : CoPset} (hsub : ↑LLBC.Iris.syncN ⊆ E) :
    (↑((LLBC.Iris.chanN .@ cid) .@ (1 : Nat)) : CoPset) ⊆ E :=
  CoPset.subseteq_trans (nclose_subseteq _ _)
    (CoPset.subseteq_trans (nclose_subseteq _ _)
      (CoPset.subseteq_trans LLBC.Iris.chanN_sub_syncN hsub))

private theorem syncN_sub_top : (↑LLBC.Iris.syncN : CoPset) ⊆ ⊤ :=
  CoPset.subseteq_top

private theorem subset_union_diff {A B : CoPset} (h : B ⊆ A) : (A \ B) ∪ B = A := by
  ext x; simp only [LawfulSet.mem_union, LawfulSet.mem_diff]
  constructor
  · rintro (⟨hxA, _⟩ | hxB)
    · exact hxA
    · exact h x hxB
  · intro hxA
    by_cases hxB : x ∈ B
    · exact Or.inr hxB
    · exact Or.inl ⟨hxA, hxB⟩

private theorem pcellN_sub_diff_libSyncN (cid : LLBC.CellId) (mid : Nat) {E : CoPset}
    (hsub : ↑LLBC.Iris.syncN ⊆ E) :
    (↑(LLBC.Iris.pcellN .@ cid) : CoPset) ⊆ E \ ↑(LLBC.Iris.libSyncN .@ mid) := by
  intro x hx
  have hns : (↑(LLBC.Iris.pcellN : CoPset) : CoPset) ## (↑(LLBC.Iris.libSyncN : CoPset) : CoPset) :=
    LLBC.Iris.pcellN_disj_libSyncN
  refine LawfulSet.mem_diff.mpr ⟨hsub x (LLBC.Iris.pcellN_cid_sub_syncN cid x hx), fun hm => ?_⟩
  exact hns x ⟨nclose_subseteq _ _ x hx, nclose_subseteq _ _ x hm⟩

private theorem libSyncN_mid_sub_syncN (mid : Nat) :
    (↑(LLBC.Iris.libSyncN .@ mid) : CoPset) ⊆ (↑LLBC.Iris.syncN : CoPset) :=
  CoPset.subseteq_trans (nclose_subseteq _ _) LLBC.Iris.libSyncN_sub_syncN

private theorem mutexPark_op_half {GF : BundledGFunctors} [AM : AtomicMutexGpreS GF]
    {mid : Nat} {q : Qp} :
    mutexPark (GF := GF) mid 1 q ⊣⊢
      mutexPark (GF := GF) mid (1 : Qp).half q ∗ mutexPark (GF := GF) mid (1 : Qp).half q := by
  unfold mutexPark
  have heq : ∀ {α : Type} [CMRA α] {β : Type} [OFE β] (x : β),
      ((none, some ((1 : Qp).half, Iris.toAgree x)) •
       (none, some ((1 : Qp).half, Iris.toAgree x)) : Option α × Option (Qp × Iris.Agree β)) =
      (none, some ((1 : Qp), Iris.toAgree x)) := by
    intro α _ β _ x
    apply Prod.ext
    · rfl
    · change some ((1 : Qp).half + (1 : Qp).half, Iris.toAgree x • Iris.toAgree x) =
          some ((1 : Qp), Iris.toAgree x)
      congr 1; apply Prod.ext
      · exact Iris.Qp.half_add_half 1
      · exact _root_.Iris.OFE.eq_dist_2 fun _ => _root_.Iris.Agree.idemp.dist
  rw [← heq]
  exact _root_.Iris.iOwn_op

private theorem mutexPark_update_split {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [AM : AtomicMutexGpreS GF]
    {E : CoPset} {mid : Nat} {q_i q_p : Qp} :
    mutexPark (GF := GF) mid 1 q_i ⊢@{IProp GF} |={E}=>
      mutexPark (GF := GF) mid (1 : Qp).half q_p ∗ mutexPark (GF := GF) mid (1 : Qp).half q_p := by
  refine _root_.Iris.BI.entails_trans ?_ _root_.Iris.BIUpdateFUpdate.fupd_of_bupd
  refine _root_.Iris.BI.entails_trans ?_
    (_root_.Iris.BIUpdate.mono (mutexPark_op_half (GF := GF) (mid := mid) (q := q_p)).1)
  unfold mutexPark
  apply _root_.Iris.iOwn_update
  intro n mf hval
  rcases mf with _ | ⟨mf1, mf2⟩
  · refine ⟨trivial, ?_⟩
    exact ⟨(by decide : (1 : Rat) ≤ 1), trivial⟩
  · rcases hval with ⟨h1, h2⟩
    have hmf2 : mf2 = none := by
      rcases mf2 with _ | ⟨qf, agf⟩
      · rfl
      · exfalso
        have hle : ((1 : Qp) + qf).val ≤ 1 := h2.1
        have hpos : (0 : Rat) < qf.val := qf.property
        change (1 : Rat) + qf.val ≤ 1 at hle
        grind
    subst hmf2
    refine ⟨h1, ?_⟩
    exact ⟨(by decide : (1 : Rat) ≤ 1), trivial⟩

private theorem mutexPark_join_agree {GF : BundledGFunctors} [AM : AtomicMutexGpreS GF]
    {mid : Nat} {q1 q2 : Qp} :
    mutexPark (GF := GF) mid (1 : Qp).half q1 ∗ mutexPark (GF := GF) mid (1 : Qp).half q2 ⊢@{IProp GF}
    ⌜q1 = q2⌝ ∗ mutexPark (GF := GF) mid 1 q1 := by
  unfold mutexPark
  refine (_root_.Iris.iOwn_op.mpr.trans _root_.Iris.iOwn_valid_l).trans ?_
  iintro ⟨%hval, H12⟩
  have heq : q1 = q2 := by
    have hag : _ := hval.2.2
    have hcar := _root_.Iris.toAgree_op_valid_iff_eq.mp hag
    exact congrArg (·.car) hcar
  subst heq
  isplitr; · ipureintro; rfl
  have heq_op : ∀ {α : Type} [CMRA α] {β : Type} [OFE β] (x : β),
      ((none, some ((1 : Qp).half, Iris.toAgree x)) •
       (none, some ((1 : Qp).half, Iris.toAgree x)) : Option α × Option (Qp × Iris.Agree β)) =
      (none, some ((1 : Qp), Iris.toAgree x)) := by
    intro α _ β _ x
    apply Prod.ext; · rfl
    change some ((1 : Qp).half + (1 : Qp).half, Iris.toAgree x • Iris.toAgree x) =
        some ((1 : Qp), Iris.toAgree x)
    congr 1; apply Prod.ext
    · exact Iris.Qp.half_add_half 1
    · exact _root_.Iris.OFE.eq_dist_2 fun _ => _root_.Iris.Agree.idemp.dist
  rw [← heq_op]
  iexact H12

private theorem mutexGhost_op_half {GF : BundledGFunctors} [AM : AtomicMutexGpreS GF]
    {mid : Nat} {st : Option LLBC.DataVal} :
    mutexGhost (GF := GF) mid 1 st ⊣⊢
      mutexGhost (GF := GF) mid (1 : Qp).half st ∗ mutexGhost (GF := GF) mid (1 : Qp).half st :=
  ⟨@mutexGhost_split GF AM mid st, by
    have hc := @mutexGhost_combine GF AM mid (1 : Qp).half (1 : Qp).half st
    rw [Qp.half_add_half 1] at hc
    exact hc⟩

private theorem mutexGhost_agree_update {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [AM : AtomicMutexGpreS GF]
    {E : CoPset} {mid : Nat} {st1 st2 st3 : Option LLBC.DataVal} :
    mutexGhost (GF := GF) mid (1 : Qp).half st1 ∗ mutexGhost (GF := GF) mid (1 : Qp).half st2
      ⊢@{IProp GF} |={E}=>
      ⌜st1 = st2⌝ ∗
      mutexGhost (GF := GF) mid (1 : Qp).half st3 ∗
      mutexGhost (GF := GF) mid (1 : Qp).half st3 := by
  iintro ⟨H1, H2⟩
  icases mutexGhost_agree $$ H1 H2 with %heq
  subst heq
  ihave Hfull : mutexGhost (GF := GF) mid 1 st1 $$ [H1 H2]
  · have hhalf : mutexGhost (GF := GF) mid 1 st1 ⊣⊢
        mutexGhost (GF := GF) mid (1 : Qp).half st1 ∗ mutexGhost (GF := GF) mid (1 : Qp).half st1 :=
      @mutexGhost_op_half GF AM mid st1
    iapply hhalf.2
    iframe H1 H2
  have hup : ⊢@{IProp GF} mutexGhost (GF := GF) mid 1 st1 ==∗ mutexGhost (GF := GF) mid 1 st3 :=
    mutexGhost_update (GF := GF) (mid := mid) (st := st1) st3
  ihave Hfupd : (|={E}=> mutexGhost (GF := GF) mid 1 st3) $$ [Hfull]
  · iapply (_root_.Iris.BIUpdateFUpdate.fupd_of_bupd (E := E)); iapply hup; iexact Hfull
  imod Hfupd with Hnew
  imodintro
  isplitr; · ipureintro; rfl
  have hhalf3 : mutexGhost (GF := GF) mid 1 st3 ⊣⊢
      mutexGhost (GF := GF) mid (1 : Qp).half st3 ∗ mutexGhost (GF := GF) mid (1 : Qp).half st3 :=
    @mutexGhost_op_half GF AM mid st3
  iapply hhalf3.1
  iexact Hnew

private theorem scopeMutexBody_timeless {GF : BundledGFunctors} [AM : AtomicMutexGpreS GF]
    (mid : Nat) (P : LLBC.DataVal → IProp GF) (L_inv : IProp GF)
    (ht_P : ∀ hv, BI.Timeless (P hv)) (ht_L : BI.Timeless L_inv) :
    BI.Timeless (scopeMutexBody (GF := GF) mid P L_inv) := by
  unfold scopeMutexBody
  infer_instance

/-! ### 4.1 `spawn_detached` and `spawn_joinable` and `join` Soundness for `arcDemoMSpecs` -/

theorem arcSpawnDetached_sound {hlc : HasLC} {st : Iris.Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [ArcDemoGpreS GF]
    {lp : LinkedProg SpecE}
    {cbName : LLBC.FunName} {cb_sig : LLBC.FunSig} {cb_sem : LLBCSharp.FnSem SpecE}
    {cb_locals : List (LLBCSharp.Var × LLBCSharp.Ty)} {cb_retVar : LLBCSharp.Var}
    {cb_body : LLBCSharp.Stmt}
    {τ_Env : LLBC.Ty} {name : String}
    (hfind_sem : lp.fnEnv name = some (spawnDetachedExtern cbName τ_Env name).fSem)
    (hcb_fd : lp.toSymbolicProg.findFun? cbName =
      some { cb_sig.toSymbolicStub with locals := cb_locals, retVar := cb_retVar, body := cb_body })
    (hcb_sem : lp.fnEnv cbName = some cb_sem)
    (hsig_eq : cb_sig =
      { name := cbName, regions := [], params := [("env", τ_Env)], retTy := .unit, emitBack := Bool.false })
    (henv_nb : τ_Env.hasBorrows = Bool.false)
    (henv_send : τ_Env.isSend = Bool.true) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS lp;
    ExternFnBodySound st (GF := GF)
      (fun γt => arcDemoMSpecs (hlc := hlc) (GF := GF) lp.fnEnv γt)
      lp (spawnDetachedExtern cbName τ_Env name) := by
  letI : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS lp
  have henv_nb_sym : (LLBCSharp.toSymbolicTy τ_Env).hasBorrows = Bool.false :=
    (hasBorrows_toSymbolicTy τ_Env).trans henv_nb
  have henv_send_sym : (LLBCSharp.toSymbolicTy τ_Env).isSend = Bool.true :=
    (isSend_toSymbolicTy τ_Env).trans henv_send
  have henv_mut_sym : (LLBCSharp.toSymbolicTy τ_Env).hasMutBorrows = Bool.false :=
    hasMutBorrows_false_of_hasBorrows_false henv_nb_sym
  refine externFnBodySound_fSem_unary_plain (hlc := hlc) (st := st) (GF := GF)
    (lp := lp) (ef := spawnDetachedExtern cbName τ_Env name) hfind_sem rfl henv_nb_sym rfl ?_
  intro _ γt E hsub i hi_fn hi_fd hv_env vs_env v_env hvs_eq hv_eq hhv_eq hshr_nil
    hplain_sym calleeEnv b_env localBlocks' retBlock hlb_len hcal
  letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
  letI : LeanDev.ITree.Iris.HasMagicSpecs GF SpecE := { mspecs := arcDemoMSpecs lp.fnEnv γt }
  have hplain_env : LLBC.OwnPlainValTyLLBC τ_Env v_env hv_env := by
    have h := LLBCSharp.IrisWP.OwnPlainValTy.to_llbc.mp hplain_sym
    rwa [toLLBCTy_toSymbolicTy τ_Env] at h
  have htm_env : LLBCSharp.IrisWP.TyMatchesLLBC (LLBCSharp.toSymbolicTy τ_Env) v_env hv_env :=
    .plain henv_nb_sym hplain_sym
  have hleaves_env :
      LLBCSharp.IrisWP.llbcShrLeaves (LLBCSharp.toSymbolicTy τ_Env) v_env hv_env = [] :=
    llbcShrLeaves_eq_nil_of_hasBorrows henv_nb_sym htm_env
  have hll_env : v_env.isLLBC = true ∧ v_env.hasOuterLoan = false :=
    ⟨hplain_env.to_ownPlainValLLBC.isLLBC, hplain_env.to_ownPlainValLLBC.hasOuterLoan_false⟩
  iintro #Hprog #HAll Hown_env Hwp Hret_sz Hret_sl Hbenv_sz Hbenv_sl Hloc
  unpack_callee_frame
  iunfold LLBC.Iris.ownVal at Hown_env
  icases Hown_env with ⟨Hc_env, Hno_env⟩
  ihave %hlen_v := LLBC.Iris.HasValConcretizes.length_eq $$ Hc_env
  ihave Hown_env : LLBC.Iris.ownVal γt v_env vs_env $$ [Hc_env Hno_env]
  · iunfold LLBC.Iris.ownVal; iframe Hc_env Hno_env
  have hlen_env : vs_env.length = τ_Env.sizeof := hlen_v.trans hplain_env.sizeof_eq
  have hpos_env : 1 ≤ τ_Env.sizeof := LLBC.Ty.sizeof_pos τ_Env
  have hne_env : vs_env ≠ [] := by
    intro hnil; rw [hnil, List.length_nil] at hlen_env; omega
  irevert Hwp
  dsimp only [spawnDetachedExtern, spawnDetachedSem]
  erw [LeanDev.ITree.Iris.wpWith_bind_eq, MagicSpecs.wpWith_specE_call]
  iintro Hwp
  ihave Hspec := (arcDemoMSpecs_domain_spawn lp.fnEnv γt
    (SpecCall.mk "spawn" "detached" [.adt cbName .unit, hv_env] none (.data .unit))
    E _ rfl) $$ Hwp
  irevert Hspec
  dsimp only [arcSpawnExtraSpecs, magicSpecsOfCont, arcSpawnContTbl]
  rw [condContSpec_run]
  simp only [↓reduceIte]
  rw [optContSpec_run, hcb_sem]
  dsimp only [arcSpawnDetachedContSpec]
  iintro Hspec
  iapply LLBC.Iris.lwp_of_wp
  iapply (wp_callWrap_bind (lbs := [b_env]) (retBlock := retBlock) (retSz := LLBC.Ty.unit.sizeof))
  dsimp only [List.map, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [h_env, h_ret]
  dsimp only
  iapply PL.Iris.wp_seq
  rw [show [(PL.Iris.Expr.val (.val [.ptr ⟨b_env, 0⟩])).load τ_Env.sizeof] =
      PL.Iris.EctxItem.valExprs [] ++ [(PL.Iris.Expr.val (.val [.ptr ⟨b_env, 0⟩])).load τ_Env.sizeof] from rfl]
  iapply PL.Iris.wp_fork_detached_eval
  dsimp only [PL.Iris.ForkDetachedArgsWP]
  iapply (PL.Iris.wp_load hlen_env hne_env) $$ Hbenv_sl
  iintro !> Hbenv_sl
  dsimp only [PL.Iris.ForkDetachedArgsWP, List.nil_append]
  iapply _root_.Iris.fupd_wp
  imod Hspec with ⟨Hchild_it, Hwp_ret⟩
  imod LLBC.Iris.llbcThread_alloc_empty with ⟨%γt_child, Hth_c⟩
  ihave Hown_env_c : LLBC.Iris.ownVal γt_child v_env vs_env $$ [Hown_env]
  · iapply (LLBCSharp.IrisWP.tyMatchesLLBC_send henv_send_sym htm_env)
    iexact Hown_env
  irevert Hwp_ret
  rw [LeanDev.ITree.Iris.wpWith_ret]
  iintro HΨ
  imod HΨ
  imodintro
  iapply (PL.Iris.wp_fork_detached)
    $$ [HΨ Hret_sz Hret_sl Hbenv_sz Hbenv_sl] [Hth_c Hown_env_c Hchild_it]
  · iintro !> !>
    pl_steps
    have hplain_u : LLBC.OwnPlainValTyLLBC .unit (.lit .unit) .unit := .unit
    have htm_u : LLBCSharp.IrisWP.TyMatchesLLBC (LLBCSharp.toSymbolicTy .unit) (.lit .unit) .unit :=
      .plain rfl (LLBCSharp.IrisWP.OwnPlainValTy.to_llbc.mpr hplain_u)
    iapply (@extern_post_plain hlc GF _ SpecE { mspecs := arcDemoMSpecs lp.fnEnv γt }
      γt E lp.toSymbolicProg i [.lit .unit] (.lit .unit) .unit
      (by rw [hi_fd]; simp [LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
        LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows, henv_mut_sym])
      (by rw [hi_fd]; rfl) rfl rfl (by rw [hi_fd]; rfl) (by rw [hi_fd]; exact htm_u)
      (by rw [hi_fd]; rfl))
      $$ [] [HΨ] []
    · iunfold LLBC.Iris.ownVal; dsimp only [LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
      isplit <;> (ipureintro; trivial)
    · imodintro; iexact HΨ
    · rw [hi_fd]; dsimp only [spawnDetachedExtern, spawnDetachedSig, LLBC.FunSig.toSymbolicStub, List.map]
      simp only [List.zip_nil_left, BI.BigSepL.bigSepL_nil.to_eq]; itrivial
  · letI : LeanDev.ITree.Iris.HasMagicSpecs GF SpecE := { mspecs := arcDemoMSpecs lp.fnEnv γt_child }
    let cb_fd : LLBCSharp.FunDecl :=
      { cb_sig.toSymbolicStub with locals := cb_locals, retVar := cb_retVar, body := cb_body }
    let cb_idx : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := SpecE) lp.toSymbolicProg :=
      { fnName := cbName
        fd := cb_fd
        hfd := hcb_fd
        arg_pls := [vs_env]
        arg_llbcs := [v_env]
        arg_hvs := [hv_env]
        shrArgs := []
        hlen_pls := by dsimp only [cb_fd, LLBC.FunSig.toSymbolicStub]; rw [hsig_eq]; rfl
        Φ_panic := iprop(True)
        Ψ_itree := fun _ => iprop(True) }
    ihave HAll1 := (_root_.Iris.BI.forall_elim γt_child) $$ HAll
    ihave HAll2 := (_root_.Iris.BI.forall_elim (⊤ : CoPset)) $$ HAll1
    ihave HProgSpec := HAll2 $$ %syncN_sub_top
    iunfold LLBCSharp.IrisWP.ProgFnSpecs at HProgSpec
    iunfold LLBC.Iris.LAllFnSpecs at HProgSpec
    ihave Hlwp_cb0 := (_root_.Iris.BI.forall_elim cb_idx) $$ HProgSpec
    ihave Hchild_it_w := (_root_.Iris.BI.forall_elim γt_child) $$ Hchild_it
    iintro !>
    ihave Hpre_cb : LLBCSharp.IrisWP.funSpecPre γt_child ⊤ lp.fnEnv cb_idx
        $$ [Hown_env_c Hchild_it_w]
    · unfold LLBCSharp.IrisWP.funSpecPre
      dsimp only [cb_idx]
      iexists cb_sem
      isplitr
      · ipureintro
        have hparams_eq : cb_fd.params = [("env", LLBCSharp.toSymbolicTy τ_Env)] := by
          dsimp only [cb_fd, LLBC.FunSig.toSymbolicStub]; rw [hsig_eq]; rfl
        have htm_cb : List.Forall₂
            (fun p v_hv => LLBCSharp.IrisWP.TyMatchesLLBC p.2 v_hv.1 v_hv.2)
            cb_fd.params ([v_env].zip [hv_env]) := by
          rw [hparams_eq]; exact .cons htm_env .nil
        have hshr_cb : LLBCSharp.IrisWP.ShrTokMatch []
            ((cb_fd.params.zip ([v_env].zip [hv_env])).flatMap
              fun q => LLBCSharp.IrisWP.llbcShrLeaves q.1.2 q.2.1 q.2.2) := by
          rw [hparams_eq]
          simp only [List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons,
            List.flatMap_nil, List.append_nil, hleaves_env]
          exact .nil
        exact ⟨hcb_sem, by rw [hparams_eq]; rfl, by rw [hparams_eq]; rfl, htm_cb, hshr_cb⟩
      isplitl [Hown_env_c]
      · simp only [List.zip_cons_cons, List.zip_nil_left, BI.BigSepL.bigSepL_cons.to_eq,
          BI.BigSepL.bigSepL_nil.to_eq]
        isplitl [Hown_env_c]
        · isplit
          · ipureintro; exact hll_env.1
          · iexact Hown_env_c
        · itrivial
      isplitl []; · dsimp only [cb_idx, List.map]; unfold LLBCSharp.IrisWP.rawShrTokBag; itrivial
      iintro !>
      iexact Hchild_it_w
    ihave Hlwp_call := Hlwp_cb0 $$ Hpre_cb
    irevert Hlwp_call
    unfold LLBC.Iris.LWP
    dsimp only [LLBCSharp.IrisWP.funSpecFn, LLBCSharp.IrisWP.funSpecArgs, cb_idx]
    iintro Hlwp_call
    ihave Hwp_call := Hlwp_call $$ Hth_c
    iapply _root_.Iris.wp_wand $$ Hwp_call
    iintro %w _; ipureintro; trivial

theorem arcSpawnJoinable_sound {hlc : HasLC} {st : Iris.Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [ArcDemoGpreS GF]
    {lp : LinkedProg SpecE}
    {cbName : LLBC.FunName} {cb_sig : LLBC.FunSig} {cb_sem : LLBCSharp.FnSem SpecE}
    {cb_locals : List (LLBCSharp.Var × LLBCSharp.Ty)} {cb_retVar : LLBCSharp.Var}
    {cb_body : LLBCSharp.Stmt}
    {τ_Env τ_R : LLBC.Ty} {name : String}
    (hfind_sem : lp.fnEnv name = some (spawnJoinableExtern cbName τ_Env τ_R name).fSem)
    (hcb_fd : lp.toSymbolicProg.findFun? cbName =
      some { cb_sig.toSymbolicStub with locals := cb_locals, retVar := cb_retVar, body := cb_body })
    (hcb_sem : lp.fnEnv cbName = some cb_sem)
    (hsig_eq : cb_sig =
      { name := cbName, regions := [], params := [("env", τ_Env)], retTy := τ_R, emitBack := Bool.false })
    (henv_nb : τ_Env.hasBorrows = Bool.false)
    (hret_nb : τ_R.hasBorrows = Bool.false)
    (henv_send : τ_Env.isSend = Bool.true)
    (hret_send : τ_R.isSend = Bool.true)
    (hadt_jh :
      LLBC.Iris.evalAdtSpecSem (lp.adtEnv (hlc := hlc) (GF := GF)) (joinHandleSpec τ_R) =
        joinHandleSemAdtEntry τ_R) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS lp;
    ExternFnBodySound st (GF := GF)
      (fun γt => arcDemoMSpecs (hlc := hlc) (GF := GF) lp.fnEnv γt)
      lp (spawnJoinableExtern cbName τ_Env τ_R name) := by
  letI : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS lp
  have henv_nb_sym : (LLBCSharp.toSymbolicTy τ_Env).hasBorrows = Bool.false :=
    (hasBorrows_toSymbolicTy τ_Env).trans henv_nb
  have henv_send_sym : (LLBCSharp.toSymbolicTy τ_Env).isSend = Bool.true :=
    (isSend_toSymbolicTy τ_Env).trans henv_send
  have henv_mut_sym : (LLBCSharp.toSymbolicTy τ_Env).hasMutBorrows = Bool.false :=
    hasMutBorrows_false_of_hasBorrows_false henv_nb_sym
  refine externFnBodySound_fSem_unary_plain (hlc := hlc) (st := st) (GF := GF)
    (lp := lp) (ef := spawnJoinableExtern cbName τ_Env τ_R name) hfind_sem rfl henv_nb_sym rfl ?_
  intro _ γt E hsub i hi_fn hi_fd hv_env vs_env v_env hvs_eq hv_eq hhv_eq hshr_nil
    hplain_sym calleeEnv b_env localBlocks' retBlock hlb_len hcal
  letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
  letI : LeanDev.ITree.Iris.HasMagicSpecs GF SpecE := { mspecs := arcDemoMSpecs lp.fnEnv γt }
  have hplain_env : LLBC.OwnPlainValTyLLBC τ_Env v_env hv_env := by
    have h := LLBCSharp.IrisWP.OwnPlainValTy.to_llbc.mp hplain_sym
    rwa [toLLBCTy_toSymbolicTy τ_Env] at h
  have htm_env : LLBCSharp.IrisWP.TyMatchesLLBC (LLBCSharp.toSymbolicTy τ_Env) v_env hv_env :=
    .plain henv_nb_sym hplain_sym
  have hleaves_env :
      LLBCSharp.IrisWP.llbcShrLeaves (LLBCSharp.toSymbolicTy τ_Env) v_env hv_env = [] :=
    llbcShrLeaves_eq_nil_of_hasBorrows henv_nb_sym htm_env
  dsimp only [spawnJoinableExtern, spawnJoinablePLDecl, List.length] at hlb_len
  obtain ⟨b_ch, rfl⟩ := list_exists_1_of_len_eq hlb_len
  iintro #Hprog #HAll Hown_env Hwp Hret_sz Hret_sl Hbenv_sz Hbenv_sl Hloc
  irevert Hloc
  dsimp only [spawnJoinableExtern, spawnJoinablePLDecl, List.zip, List.zipWith, List.map,
    List.replicate]
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
  iintro ⟨Hbch_sz, Hbch_sl, _⟩
  unpack_callee_frame
  iunfold LLBC.Iris.ownVal at Hown_env
  icases Hown_env with ⟨Hc_env, Hno_env⟩
  ihave %hlen_v := LLBC.Iris.HasValConcretizes.length_eq $$ Hc_env
  ihave Hown_env : LLBC.Iris.ownVal γt v_env vs_env $$ [Hc_env Hno_env]
  · iunfold LLBC.Iris.ownVal; iframe Hc_env Hno_env
  have hlen_env : vs_env.length = τ_Env.sizeof := hlen_v.trans hplain_env.sizeof_eq
  have hpos_env : 1 ≤ τ_Env.sizeof := LLBC.Ty.sizeof_pos τ_Env
  have hne_env : vs_env ≠ [] := by
    intro hnil; rw [hnil, List.length_nil] at hlen_env; omega
  irevert Hwp
  dsimp only [spawnJoinableExtern, spawnJoinableSem]
  erw [LeanDev.ITree.Iris.wpWith_bind_eq, MagicSpecs.wpWith_specE_call]
  iintro Hwp
  ihave Hspec := (arcDemoMSpecs_domain_spawn lp.fnEnv γt
    (SpecCall.mk "spawn" "joinable" [.adt cbName .unit, hv_env, encodeTy τ_R]
      none (.data (.adt "JoinHandle" .nat)))
    E _ rfl) $$ Hwp
  irevert Hspec
  dsimp only [arcSpawnExtraSpecs, magicSpecsOfCont, arcSpawnContTbl]
  rw [condContSpec_run]
  simp only [_root_.and_self, ↓reduceIte]
  rw [optContSpec_run, decodeTy_encode]
  dsimp only
  rw [optContSpec_run, hcb_sem]
  dsimp only [arcSpawnJoinableContSpec]
  iintro Hspec
  icases (PL.Iris.pointsToSlice_singleton ⟨b_ch, 0⟩ (.own 1) .bot).mp $$ Hbch_sl with Hbch_cell
  iapply LLBC.Iris.lwp_of_wp
  iapply (wp_callWrap_bind (lbs := [b_env, b_ch]) (retBlock := retBlock)
    (retSz := (joinHandleSpec τ_R).sizeof))
  dsimp only [List.map, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [h_env, h_ch, h_ret]
  dsimp only
  pl_steps
  iintro %bi_chan Hbi_sz Hbi_sl
  have hrep_split : List.replicate (1 + τ_R.sizeof) PL.Cell.bot =
      PL.Cell.bot :: List.replicate τ_R.sizeof PL.Cell.bot := by
    rw [Nat.add_comm 1 τ_R.sizeof, List.replicate_succ]
  irevert Hbi_sl
  rw [hrep_split, PL.Iris.pointsToSlice_cons]
  iintro ⟨Hcell0, Hsl_pad⟩
  irevert Hsl_pad
  rw [show ({ blockId := bi_chan } : PL.Addr).shift 1 = ⟨bi_chan, 1⟩ from rfl]
  iintro Hsl_pad
  pl_steps
  iapply _root_.Iris.fupd_wp
  imod Hspec with ⟨%Φ_child, Hchild_it, Hk⟩
  imod LLBC.Iris.llbcThread_alloc_empty with ⟨%γt_child, Hth_c⟩
  imod chan_alloc with ⟨%γ_ch, Htok, Hpend⟩
  let Ψ_res : Option (LLBC.DataVal × List LLBC.DataVal) → IProp GF :=
    fun opt => match opt with | none => Φ_child none | some (r, _) => Φ_child (some r)
  imod (CancelableInvariant.alloc_cofinite [] E ((LLBC.Iris.chanN .@ γ_ch) .@ (1 : Nat)))
    with ⟨%γ_res, _, Ho_res_full, Halloc_res⟩
  imod Halloc_res $$ %(chanResInv γ_ch γ_res Ψ_res) [Htok] with #Hcinv1
  · inext; iunfold chanResInv; ileft; iexact Htok
  isplit_half Ho_res_full with Ho_res_p Ho_res_c
  imod (CancelableInvariant.alloc_cofinite [] E ((LLBC.Iris.chanN .@ γ_ch) .@ (0 : Nat)))
    with ⟨%γ_chan, _, Ho_chan_full, Halloc_chan⟩
  imod Halloc_chan $$ %(chanPhysInv τ_R bi_chan γ_chan γ_ch) [Hcell0] with #Hcinv0
  · inext; iunfold chanPhysInv; ileft; iexact Hcell0
  isplit_half Ho_chan_full with Ho_chan_jh Ho_chan_h2
  icases (Fractional.fractional (Φ := fun q => CancelableInvariant.own (GF := GF) γ_chan q)
      Qp.quarter Qp.quarter).mp $$ [Ho_chan_h2] with ⟨Ho_chan_p, Ho_chan_c⟩
  · rw [qp_quarter_add_quarter]; iexact Ho_chan_h2
  imod (jregTok_alloc bi_chan γ_chan) with ⟨%jid, #Hreg⟩
  ihave Htok_join : joinToken jid τ_R Φ_child $$ [Ho_chan_p Ho_res_p]
  · iunfold joinToken
    iexists bi_chan, γ_chan, γ_ch, γ_res
    isplit; · ipureintro; exact hret_send
    iframe Hreg Hcinv0 Ho_chan_p Hcinv1 Ho_res_p
  imod Hk $$ %jid Htok_join with Hwp_ret
  irevert Hwp_ret
  rw [LeanDev.ITree.Iris.wpWith_ret]
  iintro HΨ
  imod HΨ
  imodintro
  have hown_send : LLBC.Iris.ownVal (GF := GF) γt v_env vs_env ⊢
      LLBC.Iris.ownVal (GF := GF) γt_child v_env vs_env :=
    LLBCSharp.IrisWP.tyMatchesLLBC_send henv_send_sym htm_env
  ihave Hown_env_c : LLBC.Iris.ownVal γt_child v_env vs_env $$ [Hown_env]
  · iapply hown_send; iexact Hown_env
  rw [show [PL.Iris.Expr.val (.val vs_env)] = PL.Iris.EctxItem.valExprs [vs_env] from rfl]
  iapply PL.Iris.wp_fork_chan
    $$ [HΨ Hbi_sz Ho_chan_jh Hbch_sz Hbch_cell Hbenv_sz Hbenv_sl Hret_sz Hret_sl]
       [Hth_c Hown_env_c Hsl_pad Ho_chan_c Ho_res_c Hpend Hchild_it]
  · iintro !> !>
    pl_steps
    let v_jh : LLBC.Val :=
      .adt (joinHandleSpec τ_R) (.nat jid) (.prod (.nat bi_chan) (.nat γ_chan)) [.ptr ⟨bi_chan, 0⟩]
    let hv_jh : LLBC.DataVal := .adt "JoinHandle" (.nat jid)
    have hplain_jh : LLBC.OwnPlainValTyLLBC (.adt (joinHandleSpec τ_R)) v_jh hv_jh :=
      .adt (s := joinHandleSpec τ_R) (.nat jid) rfl
    have htm_jh : LLBCSharp.IrisWP.TyMatchesLLBC
        (LLBCSharp.toSymbolicTy (.adt (joinHandleSpec τ_R))) v_jh hv_jh :=
      .plain
        (by simpa [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, joinHandleSpec,
          LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs, LLBC.TyList.hasBorrows] using hret_nb)
        (LLBCSharp.IrisWP.OwnPlainValTy.to_llbc.mpr hplain_jh)
    ihave Hown_jh : LLBC.Iris.ownVal γt v_jh [.ptr ⟨bi_chan, 0⟩] $$ [Hbi_sz Ho_chan_jh]
    · iunfold LLBC.Iris.ownVal
      iunfold LLBC.Iris.HasValConcretizes
      iunfold LLBC.Iris.ownValCellsNoAddr
      isplit; · ipureintro; exact ⟨rfl, rfl⟩
      isplit; · ipureintro; rfl
      rw [show LLBC.Iris.evalAdtSpecSem LLBC.Iris.LLBCGS.adtEnv (joinHandleSpec τ_R) =
          LLBC.Iris.evalAdtSpecSem lp.adtEnv (joinHandleSpec τ_R) from rfl, hadt_jh]
      dsimp only [joinHandleSemAdtEntry]
      isplit; · ipureintro; rfl
      iframe Hreg Hbi_sz Ho_chan_jh
    have hjh_mut : (joinHandleSpec τ_R).hasMutBorrowsIn (joinHandleSpec τ_R).allRegions = Bool.false :=
      hasMutBorrows_false_of_hasBorrows_false (τ := .adt (joinHandleSpec τ_R))
        (by simpa [LLBCSharp.Ty.hasBorrows, joinHandleSpec, LLBC.AdtSpec.regionArgs,
          LLBC.AdtSpec.typeArgs, LLBC.TyList.hasBorrows, ← hasBorrows_toSymbolicTy τ_R] using hret_nb)
    iapply (@extern_post_plain hlc GF _ SpecE { mspecs := arcDemoMSpecs lp.fnEnv γt }
      γt E lp.toSymbolicProg i [.ptr ⟨bi_chan, 0⟩] v_jh hv_jh
      (by rw [hi_fd]
          simp only [LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
            LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows, List.map, List.any,
            henv_mut_sym, hjh_mut, Bool.or_false])
      (by rw [hi_fd]; rfl) hplain_jh.to_ownPlainValLLBC.isLLBC
      hplain_jh.to_ownPlainValLLBC.hasOuterLoan_false
      (by rw [hi_fd]; rfl) (by rw [hi_fd]; exact htm_jh) (by rw [hi_fd]; rfl))
      $$ Hown_jh [HΨ] []
    · imodintro; iexact HΨ
    · rw [hi_fd]; dsimp only [spawnJoinableExtern, spawnJoinableSig, LLBC.FunSig.toSymbolicStub, List.map]
      simp only [List.zip_nil_left, BI.BigSepL.bigSepL_nil.to_eq]; itrivial
  · have hll_c : v_env.isLLBC = Bool.true := hplain_env.to_ownPlainValLLBC.isLLBC
    have htm_c : LLBCSharp.IrisWP.TyMatchesLLBC (LLBCSharp.toSymbolicTy τ_Env) v_env hv_env :=
      .plain henv_nb_sym hplain_sym
    have hsm_c : LLBCSharp.IrisWP.ShrTokMatch ([] : List _)
        (LLBCSharp.IrisWP.llbcShrLeaves (LLBCSharp.toSymbolicTy τ_Env) v_env hv_env) := by
      rw [hleaves_env]; exact .nil
    iapply (wp_threadRoot_chan_child_with (arcDemoMSpecs lp.fnEnv)
        hcb_fd hcb_sem hsig_eq (Or.inl rfl) hret_nb henv_send (fun _ => henv_mut_sym)
        (henv_noproj := LLBCSharp.IrisWP.Ty.hasProjTy_eq_false_of_hasBorrows_false henv_nb_sym)
        hll_c htm_c hsm_c (hm := Bool.false)
        (hm_eq := henv_mut_sym.symm)
        (cid := γ_ch) (bi_chan := bi_chan) (γ_chan := γ_chan) (γ_ch := γ_ch) (γ_res := γ_res)
        (Φ_child := fun opt => match opt with | none => Φ_child none | some (r, _) => Φ_child (some r))
        (Ψ_res := Ψ_res)
        (Hpack_none := BI.entails_refl)
        (Hpack_some := fun r_hv retHVs => by
          simp only [List.isEmpty_nil, ↓reduceIte]
          iintro _ $))
      $$ HAll Hth_c Hown_env_c [] Hsl_pad Hcinv0 Ho_chan_c Hcinv1 Ho_res_c Hpend [Hchild_it]
    · dsimp only [List.map]; unfold LLBCSharp.IrisWP.rawShrTokBag; itrivial
    · iintro !>
      ihave Hchild_it_w := (_root_.Iris.BI.forall_elim γt_child) $$ Hchild_it
      simp only [List.isEmpty_nil, ↓reduceIte]
      dsimp only [LeanDev.ITree.Iris.wpMWith]
      erw [LeanDev.ITree.Iris.wpWith_bind_eq]
      iapply (LeanDev.ITree.Iris.wpWith_wand
        (Φ₁ := fun x : LLBC.DataVal × List (LLBCSharp.BackClosure SpecE) => Φ_child (some x.1)))
      · iintro %x HΦ
        rcases x with ⟨r_hv, _⟩
        rw [LeanDev.ITree.Iris.wpWith_ret]
        imodintro; iexact HΦ
      · iexact Hchild_it_w

theorem arcJoin_sound {hlc : HasLC} {st : Iris.Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [ArcDemoGpreS GF]
    {lp : LinkedProg SpecE} {τ_R : LLBC.Ty} {name : String}
    (hret_nb : τ_R.hasBorrows = Bool.false)
    (hfind_sem : lp.fnEnv name = some (joinExtern τ_R name).fSem)
    (hadt_jh :
      LLBC.Iris.evalAdtSpecSem (lp.adtEnv (hlc := hlc) (GF := GF)) (joinHandleSpec τ_R) =
        joinHandleSemAdtEntry τ_R) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS lp;
    ExternFnBodySound st (GF := GF)
      (fun γt => arcDemoMSpecs (hlc := hlc) (GF := GF) lp.fnEnv γt)
      lp (joinExtern τ_R name) := by
  letI : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS lp
  have hret_nb_sym : (LLBCSharp.toSymbolicTy τ_R).hasBorrows = Bool.false :=
    (hasBorrows_toSymbolicTy τ_R).trans hret_nb
  have hret_mut_sym : (LLBCSharp.toSymbolicTy τ_R).hasMutBorrows = Bool.false :=
    hasMutBorrows_false_of_hasBorrows_false hret_nb_sym
  refine externFnBodySound_fSem_unary_plain (hlc := hlc) (st := st) (GF := GF)
    (lp := lp) (ef := joinExtern τ_R name) hfind_sem rfl
    (by simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, joinHandleSpec,
      LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows, hret_nb])
    rfl ?_
  intro _ γt E hsub i hi_fn hi_fd hv_h vs_h v_h hvs_eq hv_eq hhv_eq hshr_nil
    hplain_sym calleeEnv b_h localBlocks' retBlock hlb_len hcal
  letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
  letI : LeanDev.ITree.Iris.HasMagicSpecs GF SpecE := { mspecs := arcDemoMSpecs lp.fnEnv γt }
  have hplain_h : LLBC.OwnPlainValTyLLBC (.adt (joinHandleSpec τ_R)) v_h hv_h := by
    have h := LLBCSharp.IrisWP.OwnPlainValTy.to_llbc.mp hplain_sym
    rwa [toLLBCTy_toSymbolicTy (.adt (joinHandleSpec τ_R))] at h
  cases hplain_h with
  | adt hmv hlen_jh =>
  rename_i ownAux_h vs_jh
  cases hmv with
  | nat jid =>
  dsimp only [joinExtern, joinPLDecl, List.length] at hlb_len
  obtain ⟨b_tag, b_cond, b_ok, rfl⟩ := list_exists_3_of_len_eq hlb_len
  iintro #Hprog #HAll Hown_h Hwp Hret_sz Hret_sl Hbh_sz Hbh_sl Hloc
  irevert Hloc
  dsimp only [joinExtern, joinPLDecl, List.zip, List.zipWith, List.map, List.replicate]
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
  iintro ⟨Htag_sz, Htag_sl, Hcond_sz, Hcond_sl, Hok_sz, Hok_sl, _⟩
  unpack_callee_frame
  iunfold LLBC.Iris.ownVal at Hown_h
  iunfold LLBC.Iris.HasValConcretizes at Hown_h
  iunfold LLBC.Iris.ownValCellsNoAddr at Hown_h
  icases Hown_h with ⟨%hconc_jh, _, Hown_h⟩
  obtain ⟨hvs_jh_eq, _⟩ := hconc_jh
  subst hvs_jh_eq
  irevert Hown_h
  erw [hadt_jh]
  iintro Hown_h
  decode_model_val ownAux_h using [joinHandleSemAdtEntry]
  rename_i bi_reg γ_chan_reg
  dsimp only [joinHandleSemAdtEntry]
  icases Hown_h with ⟨%hvs_h_eq, #Hreg_h, Hbi_sz, Ho_chan_jh⟩
  irevert Hwp
  dsimp only [joinExtern, joinSem]
  erw [LeanDev.ITree.Iris.wpWith_bind_eq, MagicSpecs.wpWith_specE_call]
  iintro Hwp
  ihave Hspec := (arcDemoMSpecs_domain_join lp.fnEnv γt
    (SpecCall.mk "join" "join" [.adt "JoinHandle" (.nat jid), encodeTy τ_R]
      none (.optData (LLBC.eraseTyDataLLBC τ_R)))
    E _ rfl) $$ Hwp
  irevert Hspec
  erw [show arcJoinMagicSpecs.run
      ⟨"join", "join", [.adt "JoinHandle" (.nat jid), encodeTy τ_R], none,
        .optData (LLBC.eraseTyDataLLBC τ_R)⟩ E _ =
      (condContSpec (("join" : String) = "join" ∧ ("JoinHandle" : String) = "JoinHandle")
        (optContSpec (decodeTy (encodeTy τ_R)) fun τ =>
          arcJoinContSpec jid τ (LLBC.eraseTyDataLLBC τ_R) "join"
            [.adt "JoinHandle" (.nat jid), encodeTy τ_R] none)).run E _ from rfl]
  rw [condContSpec_run]
  simp only [_root_.and_self, ↓reduceIte]
  rw [optContSpec_run, decodeTy_encode]
  dsimp only [arcJoinContSpec]
  iintro Hspec
  injection hvs_h_eq with h_elem
  subst h_elem
  icases (PL.Iris.pointsToSlice_singleton ⟨b_h, 0⟩ (.own 1) (.ptr ⟨bi_reg, 0⟩)).mp
    $$ Hbh_sl with Hbh_cell
  icases (PL.Iris.pointsToSlice_singleton ⟨b_tag, 0⟩ (.own 1) .bot).mp
    $$ Htag_sl with Htag_cell
  icases (PL.Iris.pointsToSlice_singleton ⟨b_cond, 0⟩ (.own 1) .bot).mp
    $$ Hcond_sl with Hcond_cell
  icases (PL.Iris.pointsToSlice_singleton ⟨b_ok, 0⟩ (.own 1) .bot).mp
    $$ Hok_sl with Hok_cell
  iapply LLBC.Iris.lwp_of_wp
  iapply (wp_callWrap_bind (lbs := [b_h, b_tag, b_cond, b_ok]) (retBlock := retBlock)
    (retSz := τ_R.sizeof))
  iapply _root_.Iris.fupd_wp
  imod Hspec with ⟨%Φ_child, -, Htok_join, Hk⟩
  iunfold joinToken at Htok_join
  icases Htok_join with ⟨%bi_chan, %γ_chan, %γ_ch, %γ_res, %hsend_τ, #Hreg_j, #Hcinv0, Ho_chan_q, #Hcinv1, Ho_res_h⟩
  icases jregTok_agree $$ Hreg_h Hreg_j with ⟨%hbi_eq, %hgc_eq⟩
  subst bi_reg; subst γ_chan_reg
  ihave Ho_chan_3q : CancelableInvariant.own γ_chan Qp.threeQuarters $$ [Ho_chan_jh Ho_chan_q]
  · have hcomb := Fractional.fractional
      (Φ := fun q => CancelableInvariant.own (GF := GF) γ_chan q) (1 : Qp).half Qp.quarter
    rw [qp_half_add_quarter] at hcomb
    iapply hcomb.mpr; iframe Ho_chan_jh Ho_chan_q
  imodintro
  dsimp only [List.map, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [h_h, h_tag, h_ok, h_ret]
  dsimp only
  iapply PL.Iris.wp_seq
  iapply (_root_.Iris.wp_wand) $$ [Ho_chan_3q Hbh_cell Htag_cell Hcond_cell]
  · iapply (wp_chan_poll_loop hsub calleeEnv "h" "tag" "cond" h_h h_tag h_cond)
      $$ Hcinv0 Ho_chan_3q Hbh_cell Htag_cell Hcond_cell
  iintro %w ⟨%tag, %vs_pad, %c_cond', %⟨rfl, htag_cases, hlen_pad⟩,
    Hbh_cell, Htag_cell, Hcond_cell, Hbi_cell0, Hbi_sl1, Htok_ch, Hres_branch⟩
  dsimp only
  iintro !>
  pl_steps
  rcases htag_cases with rfl | rfl
  · simp only [↓reduceIte]
    icases Hres_branch with ⟨%v_ret, %r_hv, %retHVs, %γt_src, %hplain_ret, Hown_ret, #Hshot⟩
    have hpos_r : 1 ≤ τ_R.sizeof := LLBC.Ty.sizeof_pos τ_R
    have hne_pad : vs_pad ≠ [] := by
      intro hnil; rw [hnil, List.length_nil] at hlen_pad; omega
    have hne_rep_r : List.replicate τ_R.sizeof PL.Cell.bot ≠ [] := by
      intro h; have h1 := congrArg List.length h; simp at h1; omega
    have hlen_ret_eq : vs_pad.length = (List.replicate τ_R.sizeof PL.Cell.bot).length := by
      simpa [List.length_replicate] using hlen_pad
    pl_steps
    dsimp only [PL.PLVal.int, ↓reduceIte]
    pl_steps
    iapply _root_.Iris.fupd_wp
    imod (chan_cancel_res hsub (cid := γ_ch) (γ_ch := γ_ch) (γ_res := γ_res)
        (Φ_child := fun opt => match opt with | none => Φ_child none | some (r, _) => Φ_child (some r))
        (opt_r := some (r_hv, retHVs))) $$ Hcinv1 Ho_res_h Htok_ch Hshot with HΦ_child
    imodintro
    ihave Hbi_sl_full : (⟨bi_chan, 0⟩ ↦slice{.own 1} (.lit (.int 1) :: vs_pad)) $$ [Hbi_cell0 Hbi_sl1]
    · rw [PL.Iris.pointsToSlice_cons, show ({ blockId := bi_chan } : PL.Addr).shift 1 = ⟨bi_chan, 1⟩ from rfl]
      iframe Hbi_cell0 Hbi_sl1
    iapply (PL.Iris.wp_free (bi := bi_chan) (sz := 1 + τ_R.sizeof) (vs := .lit (.int 1) :: vs_pad)
        (by simp only [List.length_cons, hlen_pad, Nat.add_comm])) $$ Hbi_sz Hbi_sl_full
    iintro !> !>
    obtain ⟨r_raw, hr_raw_eq⟩ := LLBC.exists_of_dataValHasTy hplain_ret.valHasType
    iapply _root_.Iris.fupd_wp
    irevert Hk HΦ_child
    dsimp only [Option.map]
    rw [← hr_raw_eq]
    iintro Hk HΦ_child
    imod Hk $$ %(some r_raw) HΦ_child with Hwp_ret
    irevert Hwp_ret
    dsimp only
    rw [LeanDev.ITree.Iris.wpWith_ret]
    iintro HΨ
    imod HΨ
    imodintro
    pl_steps
    have hown_send : LLBC.Iris.ownVal (GF := GF) γt_src v_ret vs_pad ⊢
        LLBC.Iris.ownVal (GF := GF) γt v_ret vs_pad :=
      LLBC.Iris.ownVal_send hsend_τ hplain_ret
    ihave Hown_ret_p : LLBC.Iris.ownVal γt v_ret vs_pad $$ [Hown_ret]
    · iapply hown_send; iexact Hown_ret
    have hsz_sym : (LLBCSharp.toSymbolicTy τ_R).sizeof = τ_R.sizeof := sizeof_toSymbolicTy τ_R
    have hplain_sym := (@LLBCSharp.IrisWP.OwnPlainValTy.to_llbc
      (LLBCSharp.toSymbolicTy τ_R) v_ret (LLBC.toDataValD (LLBC.eraseTyDataLLBC τ_R) r_raw)).mpr
      (by rw [toLLBCTy_toSymbolicTy τ_R, hr_raw_eq]; exact hplain_ret)
    have htm_ret : LLBCSharp.IrisWP.TyMatchesLLBC (LLBCSharp.toSymbolicTy τ_R) v_ret
        (LLBC.toDataValD (LLBC.eraseTyDataLLBC τ_R) r_raw) :=
      .plain hret_nb_sym hplain_sym
    have hleaves_ret : LLBCSharp.IrisWP.llbcShrLeaves (LLBCSharp.toSymbolicTy τ_R) v_ret
        (LLBC.toDataValD (LLBC.eraseTyDataLLBC τ_R) r_raw) = [] :=
      llbcShrLeaves_eq_nil_of_hasBorrows hret_nb_sym htm_ret
    have hjh_mut : (joinHandleSpec τ_R).hasMutBorrowsIn (joinHandleSpec τ_R).allRegions = Bool.false :=
      hasMutBorrows_false_of_hasBorrows_false (τ := .adt (joinHandleSpec τ_R))
        (by simpa [LLBCSharp.Ty.hasBorrows, joinHandleSpec, LLBC.AdtSpec.regionArgs,
          LLBC.AdtSpec.typeArgs, LLBC.TyList.hasBorrows, ← hasBorrows_toSymbolicTy τ_R] using hret_nb)
    iapply (@extern_post_plain hlc GF _ SpecE { mspecs := arcDemoMSpecs lp.fnEnv γt }
      γt E lp.toSymbolicProg i vs_pad v_ret (LLBC.toDataValD (LLBC.eraseTyDataLLBC τ_R) r_raw)
      (by rw [hi_fd]
          simp only [LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
            LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows, List.map, List.any,
            hret_mut_sym, hjh_mut, Bool.or_false])
      (by rw [hi_fd]; exact hlen_pad.trans hsz_sym.symm)
      hplain_ret.to_ownPlainValLLBC.isLLBC hplain_ret.to_ownPlainValLLBC.hasOuterLoan_false
      (by rw [hi_fd]; exact hplain_ret.sizeof_eq.trans hsz_sym.symm)
      (by rw [hi_fd]; exact htm_ret)
      (by rw [hi_fd]; exact hleaves_ret))
      $$ Hown_ret_p [HΨ] []
    · imodintro; iexact HΨ
    · rw [hi_fd]; dsimp only [joinExtern, joinSig, LLBC.FunSig.toSymbolicStub, List.map]
      simp only [List.zip_nil_left, BI.BigSepL.bigSepL_nil.to_eq]; itrivial
  · simp only [show ¬ ((-1 : Int) = 1) by decide, ↓reduceIte]
    pl_steps
    dsimp only [PL.PLVal.int, ↓reduceIte]
    pl_steps
    iapply _root_.Iris.fupd_wp
    imod (chan_cancel_res hsub (cid := γ_ch) (γ_ch := γ_ch) (γ_res := γ_res)
        (Φ_child := fun opt => match opt with | none => Φ_child none | some (r, _) => Φ_child (some r))
        (opt_r := none)) $$ Hcinv1 Ho_res_h Htok_ch Hres_branch with HΦ_none
    imodintro
    ihave Hbi_sl_full : (⟨bi_chan, 0⟩ ↦slice{.own 1} (.lit (.int (-1)) :: vs_pad)) $$ [Hbi_cell0 Hbi_sl1]
    · rw [PL.Iris.pointsToSlice_cons, show ({ blockId := bi_chan } : PL.Addr).shift 1 = ⟨bi_chan, 1⟩ from rfl]
      iframe Hbi_cell0 Hbi_sl1
    iapply (PL.Iris.wp_free (bi := bi_chan) (sz := 1 + τ_R.sizeof) (vs := .lit (.int (-1)) :: vs_pad)
        (by simp only [List.length_cons, hlen_pad, Nat.add_comm])) $$ Hbi_sz Hbi_sl_full
    iintro !> !>
    iapply _root_.Iris.fupd_wp
    imod Hk $$ %none [HΦ_none] with Hwp_pan
    · dsimp only [Option.map]; iexact HΦ_none
    irevert Hwp_pan
    dsimp only
    rw [LeanDev.ITree.Iris.wpWith_panic]
    iintro Hpan
    imodintro
    pl_steps
    unfold LLBCSharp.IrisWP.funSpecPost
    iexact Hpan

/-! ### 4.2 Generic Polymorphic `mutexScopeMagicSpecs` Soundness for `arcDemoMSpecs` -/

theorem mutexNewScope_sound {hlc : HasLC} {st : Iris.Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [ArcDemoGpreS GF]
    {lp : LinkedProg SpecE} {τ : LLBC.Ty} {name : String}
    (hsend : τ.isSend = Bool.true) (hnb : τ.hasBorrows = Bool.false)
    (hadt_mutex : LLBC.Iris.evalAdtSpecSem (lp.adtEnv (hlc := hlc) (GF := GF)) (mutexSpec τ) =
      mutexSemAdtEntry τ (LLBC.Iris.evalTySem (lp.adtEnv (hlc := hlc) (GF := GF)) τ))
    (hfind : lp.fnEnv name = some (mutexNewExtern τ name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS lp;
    ExternFnBodySound st (GF := GF)
      (fun γt => arcDemoMSpecs (hlc := hlc) (GF := GF) lp.fnEnv γt)
      lp (mutexNewExtern τ name) := by
  letI : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS lp
  refine externFnBodySound_fSem_unary_plain (hlc := hlc) (st := st) (GF := GF)
    (MSpecs := fun γt => arcDemoMSpecs lp.fnEnv γt) (ef := mutexNewExtern τ name) hfind
    (hnb := (hasBorrows_toSymbolicTy τ).trans hnb) (hbody := ?_)
  intro _ γt E hsub i hi_fn hfd hv_x vs_x v_x
    hi_pls hi_ll hhv_eq hi_shr htm_x calleeEnv b_x localBlocks' retBlock hlb hlu
  letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
  letI : LeanDev.ITree.Iris.HasMagicSpecs GF SpecE := { mspecs := arcDemoMSpecs lp.fnEnv γt }
  have hnb_sym : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false :=
    (hasBorrows_toSymbolicTy τ).trans hnb
  have hplain_x : LLBC.OwnPlainValTyLLBC τ v_x hv_x := by
    have h := LLBCSharp.IrisWP.OwnPlainValTy.to_llbc.mp htm_x
    rwa [toLLBCTy_toSymbolicTy τ] at h
  unpack_callee_frame
  iintro _ _ Hown_x Hwp Hret_sz Hret_sl Hbx_sz Hbx_sl _
  unfold LLBC.Iris.ownVal
  icases Hown_x with ⟨Hc_x, Hown_x⟩
  ihave %hlen_vx := LLBC.Iris.HasValConcretizes.length_eq $$ Hc_x
  have hlen_x : vs_x.length = τ.sizeof := hlen_vx.trans hplain_x.sizeof_eq
  have hne_x : vs_x ≠ [] := by
    intro h; rw [h] at hlen_x
    simp only [List.length_nil] at hlen_x
    have hpos := τ.sizeof_pos; omega
  have hne_rep : List.replicate (mutexSpec τ).sizeof PL.Cell.bot ≠ [] := by
    intro h; have h1 := (mutexSpec τ).sizeof_pos
    have h2 := congrArg List.length h; simp at h2; omega
  have hlen_ret_vs : (PL.Cell.lit (.int 0) :: vs_x).length = (mutexSpec τ).sizeof := by
    simp [LLBC.AdtSpec.sizeof, hlen_x, Nat.add_comm]
  have hlen_ret_eq : (PL.Cell.lit (.int 0) :: vs_x).length =
      (List.replicate (mutexSpec τ).sizeof PL.Cell.bot).length := by
    simpa [List.length_replicate] using hlen_ret_vs
  irevert Hwp
  dsimp only [mutexNewSem]
  erw [LeanDev.ITree.Iris.wpWith_bind_eq, MagicSpecs.wpWith_specE_call]
  iintro Hwp
  ihave Hspec := (arcDemoMSpecs_domain_mutex lp.fnEnv γt
    (SpecCall.mk "mutex" "new" [hv_x] none (.data (.adt "Mutex" .nat))) E _ rfl) $$ Hwp
  irevert Hspec
  dsimp only [mutexScopeMagicSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare]
  erw [show mutexScopeHoare ⟨"mutex", "new", [hv_x], none, .data (.adt "Mutex" .nat)⟩ =
      { Idx := Unit, Pre := fun _ => iprop(True), Post := fun _ (mid : Nat) => mutexModel mid hv_x }
    from rfl]
  dsimp only
  iintro Hspec
  iapply LLBC.Iris.lwp_of_wp
  iapply (wp_callWrap_twp (lbs := [b_x]) (retBlock := retBlock) (retSz := (mutexSpec τ).sizeof))
  dsimp only [PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [h_x, h_ret]
  dsimp only
  pl_step; pl_step; pl_step
  iapply (PL.Iris.twp_load hlen_x hne_x) $$ Hbx_sl
  iintro Hbx_sl
  pl_step; pl_step
  iapply (PL.Iris.twp_store hne_rep hlen_ret_eq) $$ Hret_sl
  iintro Hret_sl
  dsimp only
  pl_step
  iapply _root_.Iris.fupd_wp
  imod Hspec with ⟨%u_idx, -, Hpost⟩
  imod (LLBC.Iris.pcell_alloc [.lit (.int 0)]) with ⟨%cid_lk, Hauth_lk, Hfrag_lk, Hpark_lk⟩
  imod (LLBC.Iris.pcell_alloc vs_x) with ⟨%cid_v, Hauth_v, Hfrag_v, Hpark_v⟩
  imod (mutex_alloc hv_x) with ⟨%mid, Hgh_m, Hmod_m, Hpark_m⟩
  imod Hpost $$ %mid Hmod_m with Hwp_ret
  irevert Hwp_ret
  rw [LeanDev.ITree.Iris.wpWith_ret]
  iintro HΨ
  imod HΨ
  imodintro
  pl_steps
  let v_ret_llbc : LLBC.Val :=
    .adt (mutexSpec τ) (.nat mid) (.prod (.nat cid_lk) (.nat cid_v)) (.lit (.int 0) :: vs_x)
  have hplain_ret : LLBC.OwnPlainValTyLLBC (.adt (mutexSpec τ)) v_ret_llbc (.adt "Mutex" (.nat mid)) :=
    .adt (s := mutexSpec τ) (mv := .nat mid) (.nat mid) hlen_ret_vs
  have htm_ret : LLBCSharp.IrisWP.TyMatchesLLBC
      (LLBCSharp.toSymbolicTy (.adt (mutexSpec τ))) v_ret_llbc (.adt "Mutex" (.nat mid)) :=
    .plain
      (by simpa [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, mutexSpec,
        LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs, LLBC.TyList.hasBorrows] using hnb)
      (LLBCSharp.IrisWP.OwnPlainValTy.to_llbc.mpr hplain_ret)
  have hll_ret : v_ret_llbc.isLLBC = Bool.true := hplain_ret.to_ownPlainValLLBC.isLLBC
  have hol_ret : v_ret_llbc.hasOuterLoan = Bool.false := hplain_ret.to_ownPlainValLLBC.hasOuterLoan_false
  have hsz_ret : v_ret_llbc.sizeof = (LLBCSharp.Ty.adt (mutexSpec τ)).sizeof := hplain_ret.sizeof_eq
  have hmut_x : (LLBCSharp.toSymbolicTy τ).hasMutBorrows = Bool.false :=
    hasMutBorrows_false_of_hasBorrows_false hnb_sym
  have hm_mut : (mutexSpec τ).hasMutBorrowsIn (mutexSpec τ).allRegions = Bool.false :=
    hasMutBorrows_false_of_hasBorrows_false (τ := .adt (mutexSpec τ))
      (by simpa [LLBCSharp.Ty.hasBorrows, mutexSpec, LLBC.AdtSpec.regionArgs,
        LLBC.AdtSpec.typeArgs, LLBC.TyList.hasBorrows, ← hasBorrows_toSymbolicTy τ] using hnb)
  iapply (extern_post_plain v_ret_llbc (.adt "Mutex" (.nat mid))
    (by rw [hfd]
        simp only [LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
          LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows, List.map, List.any,
          hmut_x, hm_mut, Bool.or_false])
    (by rw [hfd]; exact hlen_ret_vs) hll_ret hol_ret (by rw [hfd]; exact hsz_ret)
    (by rw [hfd]; exact htm_ret) (by rw [hfd]; rfl))
    $$ [Hc_x Hown_x Hauth_lk Hpark_lk Hfrag_lk Hauth_v Hpark_v Hfrag_v Hgh_m Hpark_m] [HΨ] []
  · iunfold LLBC.Iris.ownVal
    iunfold LLBC.Iris.HasValConcretizes
    isplit; · ipureintro; exact ⟨rfl, hlen_ret_vs⟩
    dsimp only [v_ret_llbc]
    iunfold LLBC.Iris.ownValCellsNoAddr
    rw [show LLBC.Iris.evalAdtSpecSem LLBC.Iris.LLBCGS.adtEnv (mutexSpec τ) =
        LLBC.Iris.evalAdtSpecSem lp.adtEnv (mutexSpec τ) from rfl, hadt_mutex]
    dsimp only [mutexSemAdtEntry]
    isplit; · ipureintro; exact hlen_ret_vs
    iexists v_x, hv_x, vs_x
    isplit; · ipureintro; exact ⟨hsend, LLBC.Iris.evalTySem_send hsend, hplain_x, rfl, hlen_x⟩
    iframe Hauth_lk Hfrag_lk Hauth_v Hgh_m
    isplitl [Hpark_lk]; · iexists 1; iexact Hpark_lk
    isplitl [Hpark_v]; · iexists 1; iexact Hpark_v
    isplitl [Hc_x Hown_x Hfrag_v]
    · unfold unsafeCellPermSem
      iexists vs_x; iframe Hfrag_v
      iapply (LLBC.Iris.evalTySem_own_iff_ownVal hplain_x).mpr
      iunfold LLBC.Iris.ownVal; iframe Hc_x Hown_x
    · iexists 1; iexact Hpark_m
  · imodintro; iexact HΨ
  · rw [hfd]; simp [LLBC.FunSig.toSymbolicStub]; itrivial

theorem mutexIntoInnerScope_sound {hlc : HasLC} {st : Iris.Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [ArcDemoGpreS GF]
    {lp : LinkedProg SpecE} {τ : LLBC.Ty} {name : String}
    (hnb : τ.hasBorrows = Bool.false)
    (hadt_mutex : LLBC.Iris.evalAdtSpecSem (lp.adtEnv (hlc := hlc) (GF := GF)) (mutexSpec τ) =
      mutexSemAdtEntry τ (LLBC.Iris.evalTySem (lp.adtEnv (hlc := hlc) (GF := GF)) τ))
    (hfind : lp.fnEnv name = some (mutexIntoInnerExtern τ name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS lp;
    ExternFnBodySound st (GF := GF)
      (fun γt => arcDemoMSpecs (hlc := hlc) (GF := GF) lp.fnEnv γt)
      lp (mutexIntoInnerExtern τ name) := by
  letI : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS lp
  refine externFnBodySound_fSem_unary_plain (hlc := hlc) (st := st) (GF := GF)
    (MSpecs := fun γt => arcDemoMSpecs lp.fnEnv γt) (ef := mutexIntoInnerExtern τ name) hfind
    (hnb := by simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, mutexSpec,
      LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows, hnb])
    (hbody := ?_)
  intro _ γt E hsub i hi_fn hfd hv_m vs_m v_m
    hi_pls hi_ll hhv_eq hi_shr htm_m calleeEnv b_m localBlocks' retBlock hlb hlu
  letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
  letI : LeanDev.ITree.Iris.HasMagicSpecs GF SpecE := { mspecs := arcDemoMSpecs lp.fnEnv γt }
  have hplain_m : LLBC.OwnPlainValTyLLBC (.adt (mutexSpec τ)) v_m hv_m := by
    have h := LLBCSharp.IrisWP.OwnPlainValTy.to_llbc.mp htm_m
    rwa [toLLBCTy_toSymbolicTy (.adt (mutexSpec τ))] at h
  unpack_callee_frame
  iintro _ _ Hown_m Hwp Hret_sz Hret_sl Hbm_sz Hbm_sl _
  cases hplain_m with
  | @adt _ mv ownAux vs' hmv hlen =>
    cases hmv with
    | nat mid =>
      irevert Hown_m
      unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
      rw [show LLBC.Iris.evalAdtSpecSem LLBC.Iris.LLBCGS.adtEnv (mutexSpec τ) =
          LLBC.Iris.evalAdtSpecSem lp.adtEnv (mutexSpec τ) from rfl, hadt_mutex]
      cases ownAux with
      | prod a1 b1 =>
        cases a1 with
        | nat cid_lk =>
          cases b1 with
          | nat cid_v =>
            dsimp only [mutexSemAdtEntry]
            iintro ⟨⟨%hvs_m, -⟩, _, %v_v, %hv_v, %vs_v, ⟨%hsend, %hSemSend, %hplain_v, %hvs', %hlen_v⟩,
              Hauth_lk, Hpark_lk, Hfrag_lk, Hauth_v, Hpark_v, Hperm_v, Hgh_m, Hpark_m⟩
            subst hvs'
            subst hvs_m
            unfold unsafeCellPermSem
            icases Hperm_v with ⟨%vs_v', Hfrag_v, Hown_T⟩
            icases LLBC.Iris.pcellAuth_frag_agree $$ Hauth_v Hfrag_v with %heq_vs
            injection heq_vs with heq_vs'
            subst heq_vs'
            have hne_v : vs_v ≠ [] := by
              intro h; rw [h] at hlen_v
              simp only [List.length_nil] at hlen_v
              have hpos := τ.sizeof_pos; omega
            have hne_rep : List.replicate τ.sizeof PL.Cell.bot ≠ [] := by
              intro h; have h1 := τ.sizeof_pos
              have h2 := congrArg List.length h; simp at h2; omega
            have hlen_rep_eq : vs_v.length = (List.replicate τ.sizeof PL.Cell.bot).length := by
              simpa [List.length_replicate] using hlen_v
            irevert Hwp
            dsimp only [mutexIntoInnerSem]
            erw [LeanDev.ITree.Iris.wpWith_bind_eq, MagicSpecs.wpWith_specE_call]
            iintro Hwp
            let τ_D := LLBC.eraseTyDataLLBC τ
            ihave Hspec := (arcDemoMSpecs_domain_mutex lp.fnEnv γt
              (SpecCall.mk "mutex" "into_inner" [.adt "Mutex" (.nat mid)] none (.data τ_D)) E _ rfl) $$ Hwp
            irevert Hspec
            dsimp only [mutexScopeMagicSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare]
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
            iintro Hspec
            icases (BIBase.BiEntails.of_eq
                (PL.Iris.pointsToSlice_cons ⟨b_m, 0⟩ (.own 1) (.lit (.int 0)) vs_v)).mp $$ Hbm_sl
              with ⟨Hcell_lk, Hsl_v⟩
            iapply LLBC.Iris.lwp_of_wp
            iapply _root_.Iris.fupd_wp
            imod Hspec with ⟨%idx, Hpre, Hpost⟩
            obtain ⟨r_raw, hr_eq⟩ := ownPlainValTyLLBC_exists_raw hplain_v
            have hplain_sym := (@LLBCSharp.IrisWP.OwnPlainValTy.to_llbc
              (LLBCSharp.toSymbolicTy τ) v_v hv_v).mpr (by rwa [toLLBCTy_toSymbolicTy τ])
            have hnb_sym : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false :=
              (hasBorrows_toSymbolicTy τ).trans hnb
            have hmut_ret : (LLBCSharp.toSymbolicTy τ).hasMutBorrows = Bool.false :=
              hasMutBorrows_false_of_hasBorrows_false hnb_sym
            have htm_ret : LLBCSharp.IrisWP.TyMatchesLLBC (LLBCSharp.toSymbolicTy τ) v_v hv_v :=
              .plain hnb_sym hplain_sym
            have hll_ret : v_v.isLLBC = Bool.true := hplain_v.to_ownPlainValLLBC.isLLBC
            have hol_ret : v_v.hasOuterLoan = Bool.false := hplain_v.to_ownPlainValLLBC.hasOuterLoan_false
            have hsz_sym : (LLBCSharp.toSymbolicTy τ).sizeof = τ.sizeof := sizeof_toSymbolicTy τ
            have hsz_ret : v_v.sizeof = (LLBCSharp.toSymbolicTy τ).sizeof :=
              hplain_v.sizeof_eq.trans hsz_sym.symm
            have hlen_v_sym : vs_v.length = (LLBCSharp.toSymbolicTy τ).sizeof :=
              hlen_v.trans hsz_sym.symm
            have hleaves_ret : LLBCSharp.IrisWP.llbcShrLeaves (LLBCSharp.toSymbolicTy τ) v_v hv_v = [] :=
              llbcShrLeaves_eq_nil_of_hasBorrows hnb_sym htm_ret
            rcases idx with hv_log | idx
            · irevert Hpre Hpost; dsimp only [Sum.elim]; iintro Hmod Hpost
              icases mutexGhost_agree $$ Hgh_m Hmod with %heq_hv
              injection heq_hv with heq_hv'; subst heq_hv'
              imod Hpost $$ %r_raw %hr_eq with Hwp_ret
              irevert Hwp_ret; rw [LeanDev.ITree.Iris.wpWith_ret]; iintro HΨ
              imod HΨ
              imodintro
              iapply (wp_callWrap_twp (lbs := [b_m]) (retBlock := retBlock) (retSz := τ.sizeof))
              dsimp only [PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
                PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
              rw [h_m, h_ret]
              dsimp only
              pl_step; pl_step; pl_step; pl_step
              iapply (PL.Iris.twp_load hlen_v hne_v) $$ Hsl_v
              iintro Hsl_v
              iapply (PL.Iris.twp_store hne_rep hlen_rep_eq) $$ Hret_sl
              iintro Hret_sl
              dsimp only
              pl_step
              ihave Hbm_sl' : ⟨b_m, 0⟩ ↦slice{.own 1} (.lit (.int 0) :: vs_v) $$ [Hcell_lk Hsl_v]
              · rw [PL.Iris.pointsToSlice_cons]; dsimp only [PL.Addr.shift]; iframe Hcell_lk Hsl_v
              pl_steps
              have hm_mut : (mutexSpec τ).hasMutBorrowsIn (mutexSpec τ).allRegions = Bool.false :=
                hasMutBorrows_false_of_hasBorrows_false (τ := .adt (mutexSpec τ))
                  (by simpa [LLBCSharp.Ty.hasBorrows, mutexSpec, LLBC.AdtSpec.regionArgs,
                    LLBC.AdtSpec.typeArgs, LLBC.TyList.hasBorrows, ← hasBorrows_toSymbolicTy τ] using hnb)
              iapply (extern_post_plain v_v hv_v
                (by rw [hfd]
                    simp only [LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
                      LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows, List.map, List.any,
                      hmut_ret, hm_mut, Bool.or_false])
                (by rw [hfd]; exact hlen_v_sym) hll_ret hol_ret (by rw [hfd]; exact hsz_ret)
                (by rw [hfd]; exact htm_ret) (by rw [hfd]; exact hleaves_ret))
                $$ [Hown_T] [HΨ] []
              · iapply (LLBC.Iris.evalTySem_own_iff_ownVal hplain_v).mp $$ Hown_T
              · imodintro; rw [hr_eq]; iexact HΨ
              · rw [hfd]; simp [LLBC.FunSig.toSymbolicStub]; itrivial
            · irevert Hpre Hpost; dsimp only [Sum.elim]; iintro ⟨#Hcinv, Ho_u⟩ Hpost
              have hsub_u : (↑(userScopeN .@ mid) : CoPset) ⊆ E :=
                CoPset.subseteq_trans (userScopeN_mid_sub_syncN mid) hsub
              imod (CancelableInvariant.acc_strong E (userScopeN .@ mid) idx.γ_u (1 : Qp)
                  (scopeMutexBody mid idx.P idx.L_inv) hsub_u) $$ Hcinv Ho_u
                with ⟨Hbody, Ho_u, Hclose⟩
              imod Hclose $$ %(E \ ↑(userScopeN .@ mid)) [Ho_u] with -
              · iright; iexact Ho_u
              rw [show (↑(userScopeN .@ mid) : CoPset) ∪ E \ ↑(userScopeN .@ mid) = E from by
                ext x; simp only [LawfulSet.mem_union, LawfulSet.mem_diff]
                constructor
                · rintro (h | ⟨h, _⟩)
                  · exact hsub_u x h
                  · exact h
                · intro hE; by_cases hx : x ∈ (↑(userScopeN .@ mid) : CoPset)
                  · exact Or.inl hx
                  · exact Or.inr ⟨hE, hx⟩]
              imodintro
              iapply (wp_callWrap_bind (lbs := [b_m]) (retBlock := retBlock) (retSz := τ.sizeof))
              dsimp only [PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
                PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
              rw [h_m, h_ret]
              dsimp only
              pl_step; pl_step; pl_step; pl_step
              iapply (PL.Iris.wp_load hlen_v hne_v) $$ Hsl_v
              iintro !> Hsl_v
              iapply (PL.Iris.wp_store hne_rep hlen_rep_eq) $$ Hret_sl
              iintro !> Hret_sl
              dsimp only
              iintro !>
              ihave Hbm_sl' : ⟨b_m, 0⟩ ↦slice{.own 1} (.lit (.int 0) :: vs_v) $$ [Hcell_lk Hsl_v]
              · rw [PL.Iris.pointsToSlice_cons]; dsimp only [PL.Addr.shift]; iframe Hcell_lk Hsl_v
              pl_steps
              have hm_mut : (mutexSpec τ).hasMutBorrowsIn (mutexSpec τ).allRegions = Bool.false :=
                hasMutBorrows_false_of_hasBorrows_false (τ := .adt (mutexSpec τ))
                  (by simpa [LLBCSharp.Ty.hasBorrows, mutexSpec, LLBC.AdtSpec.regionArgs,
                    LLBC.AdtSpec.typeArgs, LLBC.TyList.hasBorrows, ← hasBorrows_toSymbolicTy τ] using hnb)
              iapply (extern_post_plain v_v hv_v
                (by rw [hfd]
                    simp only [LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
                      LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows, List.map, List.any,
                      hmut_ret, hm_mut, Bool.or_false])
                (by rw [hfd]; exact hlen_v_sym) hll_ret hol_ret (by rw [hfd]; exact hsz_ret)
                (by rw [hfd]; exact htm_ret) (by rw [hfd]; exact hleaves_ret))
                $$ [Hown_T] [Hbody Hgh_m Hpost] []
              · iapply (LLBC.Iris.evalTySem_own_iff_ownVal hplain_v).mp $$ Hown_T
              · iunfold scopeMutexBody at Hbody
                icases Hbody with (Hfree | Hlocked)
                · icases Hfree with ⟨%hv_body, Hmodel_body, HP_body⟩
                  icases mutexGhost_agree $$ Hgh_m Hmodel_body with %heq_hv
                  injection heq_hv with heq_hv'; subst heq_hv'
                  imod Hpost $$ %r_raw [HP_body] with Hwp_ret
                  · rw [hr_eq]; iexact HP_body
                  · irevert Hwp_ret; rw [LeanDev.ITree.Iris.wpWith_ret]; rw [hr_eq]; iintro $
                · icases Hlocked with ⟨Hgh_bad, _⟩
                  icases mutexGhost_agree $$ Hgh_m Hgh_bad with %hbad
                  cases hbad
              · rw [hfd]; simp [LLBC.FunSig.toSymbolicStub]; itrivial
          | _ => dsimp only [mutexSemAdtEntry]; iintro ⟨_, _, H⟩; iexfalso; iexact H
        | _ => dsimp only [mutexSemAdtEntry]; iintro ⟨_, _, H⟩; iexfalso; iexact H
      | _ => dsimp only [mutexSemAdtEntry]; iintro ⟨_, _, H⟩; iexfalso; iexact H

private theorem shrValCells_mutex_elim {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [AtomicMutexGpreS GF] {τ : LLBC.Ty}
    (hadt : LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
      (mutexSpec τ) =
      mutexSemAdtEntry τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ))
    {γt : LLBC.ThreadId} {q : Qp} {a : PL.Addr} {u : LLBC.Val} {mid : Nat}
    (hp : LLBCSharp.IrisWP.ShrPlainValTy (.adt (mutexSpec τ)) u (.adt "Mutex" (.nat mid))) :
    LLBC.Iris.shrValCells (GF := GF) γt q a u ⊢
      ∃ (cid_lk cid_v : LLBC.CellId) (γ_sh_lk γ_sh_v γ_m : GName),
        ⌜u = .adtShr (mutexSpec τ) (.nat mid)
            (.prod (.nat cid_lk) (.prod (.nat cid_v) (.prod (.nat γ_sh_lk) (.prod (.nat γ_sh_v) (.nat γ_m))))) ∧
          τ.isSend = Bool.true ∧
          LLBC.Iris.IsSemSend τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)⌝ ∗
        CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_lk) γ_sh_lk
          (LLBC.Iris.P_pcell a .int cid_lk γ_sh_lk) ∗
        CancelableInvariant.own γ_sh_lk q ∗
        CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_v) γ_sh_v
          (LLBC.Iris.P_pcell (a.shift 1) τ cid_v γ_sh_v) ∗
        CancelableInvariant.own γ_sh_v q ∗
        CancelableInvariant.cinv (LLBC.Iris.libSyncN .@ mid) γ_m
          (mutexSyncInv τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
            cid_lk cid_v mid γ_m γ_sh_v) ∗
        CancelableInvariant.own γ_m q := by
  obtain ⟨mv, shrAux, rfl, heq, _⟩ := hp.inv_adt
  injection heq with _ hmv
  subst hmv
  dsimp only [LLBC.Iris.shrValCells]
  rw [hadt]
  cases shrAux with
  | prod a1 b1 =>
    cases a1 with
    | nat cid_lk =>
      cases b1 with
      | prod a2 b2 =>
        cases a2 with
        | nat cid_v =>
          cases b2 with
          | prod a3 b3 =>
            cases a3 with
            | nat γ_sh_lk =>
              cases b3 with
              | prod a4 b4 =>
                cases a4 with
                | nat γ_sh_v =>
                  cases b4 with
                  | nat γ_m =>
                    dsimp only [mutexSemAdtEntry]
                    iintro ⟨%hs, #Hc1, Ho1, #Hc2, Ho2, #Hc3, Ho3⟩
                    iexists cid_lk, cid_v, γ_sh_lk, γ_sh_v, γ_m
                    isplit; · ipureintro; exact ⟨rfl, hs⟩
                    iframe Hc1 Ho1 Hc2 Ho2 Hc3 Ho3
                  | _ => dsimp only [mutexSemAdtEntry]; iintro H; iexfalso; iexact H
                | _ => dsimp only [mutexSemAdtEntry]; iintro H; iexfalso; iexact H
              | _ => dsimp only [mutexSemAdtEntry]; iintro H; iexfalso; iexact H
            | _ => dsimp only [mutexSemAdtEntry]; iintro H; iexfalso; iexact H
          | _ => dsimp only [mutexSemAdtEntry]; iintro H; iexfalso; iexact H
        | _ => dsimp only [mutexSemAdtEntry]; iintro H; iexfalso; iexact H
      | _ => dsimp only [mutexSemAdtEntry]; iintro H; iexfalso; iexact H
    | _ => dsimp only [mutexSemAdtEntry]; iintro H; iexfalso; iexact H
  | _ => dsimp only [mutexSemAdtEntry]; iintro H; iexfalso; iexact H

private theorem shrValCells_mutex_intro {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [AtomicMutexGpreS GF] {τ : LLBC.Ty}
    (hadt : LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
      (mutexSpec τ) =
      mutexSemAdtEntry τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ))
    {γt : LLBC.ThreadId} {q : Qp} {a : PL.Addr} {mid : Nat}
    {cid_lk cid_v : LLBC.CellId} {γ_sh_lk γ_sh_v γ_m : GName} :
    (⌜τ.isSend = Bool.true ∧
        LLBC.Iris.IsSemSend τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)⌝ ∗
      CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_lk) γ_sh_lk
        (LLBC.Iris.P_pcell a .int cid_lk γ_sh_lk) ∗
      CancelableInvariant.own γ_sh_lk q ∗
      CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_v) γ_sh_v
        (LLBC.Iris.P_pcell (a.shift 1) τ cid_v γ_sh_v) ∗
      CancelableInvariant.own γ_sh_v q ∗
      CancelableInvariant.cinv (LLBC.Iris.libSyncN .@ mid) γ_m
        (mutexSyncInv τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
          cid_lk cid_v mid γ_m γ_sh_v) ∗
      CancelableInvariant.own γ_m q) ⊢@{IProp GF}
      LLBC.Iris.shrValCells (GF := GF) γt q a
        (.adtShr (mutexSpec τ) (.nat mid)
          (.prod (.nat cid_lk) (.prod (.nat cid_v) (.prod (.nat γ_sh_lk) (.prod (.nat γ_sh_v) (.nat γ_m)))))) := by
  dsimp only [LLBC.Iris.shrValCells]
  rw [hadt]
  dsimp only [mutexSemAdtEntry]
  exact BI.entails_refl

private theorem shrArg_mutex_elim {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [AtomicMutexGpreS GF] {τ : LLBC.Ty}
    (hadt : LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
      (mutexSpec τ) =
      mutexSemAdtEntry τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ))
    {γt : LLBC.ThreadId} {ℓ_pl : LLBC.Loan} {F : LLBCSharp.IrisWP.PosFrac}
    {v_in : LLBC.Val} {mid : Nat} {vs_m : PL.PLVal}
    (hown_in : LLBCSharp.IrisWP.ShrPlainValTy (.adt (mutexSpec τ)) v_in (.adt "Mutex" (.nat mid))) :
    LLBC.Iris.ownVal (GF := GF) γt (.borrowShr ℓ_pl) vs_m -∗
    LLBCSharp.IrisWP.rawShrTok (GF := GF) γt ℓ_pl F.toShrFrac v_in -∗
    ∃ (a : PL.Addr) (cid_lk cid_v : LLBC.CellId) (γ_sh_lk γ_sh_v γ_m : GName) (q : Qp),
      ⌜vs_m = [.ptr a] ∧
        v_in = LLBC.Val.adtShr (mutexSpec τ) (.nat mid)
          (.prod (.nat cid_lk) (.prod (.nat cid_v) (.prod (.nat γ_sh_lk) (.prod (.nat γ_sh_v) (.nat γ_m))))) ∧
        τ.isSend = Bool.true ∧
        LLBC.Iris.IsSemSend τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)⌝ ∗
      CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_lk) γ_sh_lk
        (LLBC.Iris.P_pcell a .int cid_lk γ_sh_lk) ∗
      CancelableInvariant.own γ_sh_lk q ∗
      CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_v) γ_sh_v
        (LLBC.Iris.P_pcell (a.shift 1) τ cid_v γ_sh_v) ∗
      CancelableInvariant.own γ_sh_v q ∗
      CancelableInvariant.cinv (LLBC.Iris.libSyncN .@ mid) γ_m
        (mutexSyncInv τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
          cid_lk cid_v mid γ_m γ_sh_v) ∗
      CancelableInvariant.own γ_m q ∗
      ((CancelableInvariant.own γ_sh_lk q -∗
        CancelableInvariant.own γ_sh_v q -∗
        CancelableInvariant.own γ_m q -∗
        LLBCSharp.IrisWP.rawShrTok (GF := GF) γt ℓ_pl F.toShrFrac
          (.adtShr (mutexSpec τ) (.nat mid)
            (.prod (.nat cid_lk) (.prod (.nat cid_v) (.prod (.nat γ_sh_lk) (.prod (.nat γ_sh_v) (.nat γ_m)))))))) := by
  unfold LLBC.Iris.ownVal LLBCSharp.IrisWP.rawShrTok
  dsimp only [LLBC.Iris.HasValConcretizes]
  iintro ⟨⟨%a, #Haddr, %hvs_m⟩, _⟩ ⟨%a_pl, Htok_frac, #Haddr_pl⟩
  icases (LLBCSharp.IrisWP.shrLoanTokFrac_extract_uniform γt ℓ_pl F v_in) $$ Htok_frac with ⟨%q, Hshr_q, Hrem⟩
  irevert Hshr_q; unfold LLBC.Iris.shrLoanTok; iintro ⟨%a', #Haddr', Hshr_cells⟩
  icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr Haddr' with %ha_eq
  subst ha_eq
  icases (shrValCells_mutex_elim hadt hown_in) $$ Hshr_cells with
    ⟨%cid_lk, %cid_v, %γ_sh_lk, %γ_sh_v, %γ_m, ⟨%hv_eq, %hsend, %hSemSend⟩,
      #Hc_lk, Ho_lk, #Hc_v, Ho_v, #Hc_m, Ho_m⟩
  iexists a, cid_lk, cid_v, γ_sh_lk, γ_sh_v, γ_m, q
  isplit; · ipureintro; exact ⟨hvs_m, hv_eq, hsend, hSemSend⟩
  iframe Hc_lk Ho_lk Hc_v Ho_v Hc_m Ho_m
  iintro Ho_lk' Ho_v' Ho_m'
  rw [← hv_eq]
  iexists a
  isplitr []
  · iapply Hrem
    iexists a
    iframe Haddr'
    rw [hv_eq]
    iapply (shrValCells_mutex_intro hadt)
    isplit; · ipureintro; exact ⟨hsend, hSemSend⟩
    iframe Hc_lk Ho_lk' Hc_v Ho_v' Hc_m Ho_m'
  · iexact Haddr

private theorem mutex_cinvs_lk_acc {hlc : HasLC} {E : CoPset} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [AtomicMutexGpreS GF] {τ : LLBC.Ty}
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {a : PL.Addr} {cid_lk cid_v : LLBC.CellId} {mid γ_sh_lk γ_sh_v γ_m : GName} {q_lk q_m : Qp} :
    CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_lk) γ_sh_lk
        (LLBC.Iris.P_pcell a .int cid_lk γ_sh_lk) -∗
      CancelableInvariant.own γ_sh_lk q_lk -∗
      CancelableInvariant.cinv (LLBC.Iris.libSyncN .@ mid) γ_m
        (mutexSyncInv τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
          cid_lk cid_v mid γ_m γ_sh_v) -∗
      CancelableInvariant.own γ_m q_m ={E, E \ ↑LLBC.Iris.syncN}=∗
      ∃ lk : Int,
        CancelableInvariant.own γ_m q_m ∗
        (a ↦cell .lit (.int lk)) ∗
        (if lk = 0 then
          ∃ (v : LLBC.Val) (hv : LLBC.DataVal) (γt_src : LLBC.ThreadId),
            ⌜LLBC.OwnPlainValTyLLBC τ v hv⌝ ∗
            unsafeCellPermSem (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
              γt_src cid_v v ∗
            mutexGhost mid (1 : Qp).half (some hv) ∗
            (∃ q_i : Qp, mutexPark mid 1 q_i)
        else
          ∃ q_p : Qp,
            ⌜lk = 1⌝ ∗
            mutexPark mid (1 : Qp).half q_p ∗
            CancelableInvariant.own γ_m q_p ∗
            CancelableInvariant.own γ_sh_v q_p) ∗
        (∀ lk' : Int,
          (a ↦cell .lit (.int lk')) -∗
          (if lk' = 0 then
            ∃ (v : LLBC.Val) (hv : LLBC.DataVal) (γt_src : LLBC.ThreadId),
              ⌜LLBC.OwnPlainValTyLLBC τ v hv⌝ ∗
              unsafeCellPermSem (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
                γt_src cid_v v ∗
              mutexGhost mid (1 : Qp).half (some hv) ∗
              (∃ q_i : Qp, mutexPark mid 1 q_i)
          else
            ∃ q_p : Qp,
              ⌜lk' = 1⌝ ∗
              mutexPark mid (1 : Qp).half q_p ∗
              CancelableInvariant.own γ_m q_p ∗
              CancelableInvariant.own γ_sh_v q_p)
          ={E \ ↑LLBC.Iris.syncN, E}=∗
          CancelableInvariant.own γ_sh_lk q_lk) := by
  have hsub_m := CoPset.subseteq_trans (libSyncN_mid_sub_syncN mid) hsub
  have hsub_p := pcellN_sub_diff_libSyncN cid_lk mid hsub
  have hsub_sync : E \ ↑LLBC.Iris.syncN ⊆ (E \ ↑(LLBC.Iris.libSyncN .@ mid)) \ ↑(LLBC.Iris.pcellN .@ cid_lk) := by
    intro x hx
    rcases LawfulSet.mem_diff.mp hx with ⟨hxE, hxS⟩
    refine LawfulSet.mem_diff.mpr ⟨LawfulSet.mem_diff.mpr ⟨hxE, ?_⟩, ?_⟩
    · intro hxm; exact hxS (LLBC.Iris.libSyncN_sub_syncN x (nclose_subseteq _ _ x hxm))
    · intro hxp; exact hxS (LLBC.Iris.pcellN_cid_sub_syncN cid_lk x hxp)
  iintro #Hc_lk Ho_lk #Hc_m Ho_m
  imod CancelableInvariant.acc hsub_m $$ Hc_m Ho_m with ⟨>Hbody_m, Ho_m, Hclose_m⟩
  iunfold mutexSyncInv at Hbody_m
  icases Hbody_m with (⟨Hfrag_lk, %v₀, %hv₀, %γt₀, %hpl₀, Hperm₀, Hgh₀, Hpark₀⟩ |
      ⟨Hfrag_lk, %q_p₀, Hpark_p₀, Ho_m_p₀, Ho_v_p₀⟩)
  · imod (LLBC.Iris.pcell_atomic_acc (τ := .int) hsub_p) $$ Hc_lk Ho_lk Hfrag_lk
      with ⟨%hlen, Hsl, Hclose_p⟩
    icases (PL.Iris.pointsToSlice_singleton a (.own 1) (.lit (.int 0))).mp $$ Hsl with Hcell
    imod fupd_mask_subseteq hsub_sync with Hback_sync
    imodintro
    iexists 0; iframe Ho_m; isplitl [Hcell]; · iexact Hcell
    isplitl [Hperm₀ Hgh₀ Hpark₀]
    · simp only [↓reduceIte]
      iexists v₀, hv₀, γt₀; iframe Hperm₀ Hgh₀ Hpark₀; ipureintro; exact hpl₀
    · iintro %lk' Hcell' Hbody'
      imod Hback_sync
      icases (PL.Iris.pointsToSlice_singleton a (.own 1) (.lit (.int lk'))).mpr $$ Hcell' with Hsl'
      have hlen' : ([PL.Cell.lit (PL.Lit.int lk')] : PL.PLVal).length = LLBC.Ty.int.sizeof := rfl
      imod Hclose_p $$ %([.lit (.int lk')]) %hlen' Hsl' with ⟨Hfrag', Ho_lk'⟩
      imod Hclose_m $$ [Hfrag' Hbody'] with -
      · inext; unfold mutexSyncInv
        by_cases h0 : lk' = 0
        · subst h0; irevert Hbody'; simp only [↓reduceIte]; iintro Hbody'; ileft; iframe Hfrag' Hbody'
        · irevert Hbody'; simp only [h0, ↓reduceIte]; iintro ⟨%q_p, %hlk1, Hpark_p, Ho_m_p, Ho_v_p⟩
          subst hlk1; iright; iframe Hfrag'; iexists q_p; iframe Hpark_p Ho_m_p Ho_v_p
      imodintro; iexact Ho_lk'
  · imod (LLBC.Iris.pcell_atomic_acc (τ := .int) hsub_p) $$ Hc_lk Ho_lk Hfrag_lk
      with ⟨%hlen, Hsl, Hclose_p⟩
    icases (PL.Iris.pointsToSlice_singleton a (.own 1) (.lit (.int 1))).mp $$ Hsl with Hcell
    imod fupd_mask_subseteq hsub_sync with Hback_sync
    imodintro
    iexists 1; iframe Ho_m; isplitl [Hcell]; · iexact Hcell
    isplitl [Hpark_p₀ Ho_m_p₀ Ho_v_p₀]
    · have hne : ¬ ((1 : Int) = 0) := by decide
      simp only [hne, ↓reduceIte]
      iexists q_p₀; isplit; · ipureintro; trivial
      iframe Hpark_p₀ Ho_m_p₀ Ho_v_p₀
    · iintro %lk' Hcell' Hbody'
      imod Hback_sync
      icases (PL.Iris.pointsToSlice_singleton a (.own 1) (.lit (.int lk'))).mpr $$ Hcell' with Hsl'
      have hlen' : ([PL.Cell.lit (PL.Lit.int lk')] : PL.PLVal).length = LLBC.Ty.int.sizeof := rfl
      imod Hclose_p $$ %([.lit (.int lk')]) %hlen' Hsl' with ⟨Hfrag', Ho_lk'⟩
      imod Hclose_m $$ [Hfrag' Hbody'] with -
      · inext; unfold mutexSyncInv
        by_cases h0 : lk' = 0
        · subst h0; irevert Hbody'; simp only [↓reduceIte]; iintro Hbody'; ileft; iframe Hfrag' Hbody'
        · irevert Hbody'; simp only [h0, ↓reduceIte]; iintro ⟨%q_p, %hlk1, Hpark_p, Ho_m_p, Ho_v_p⟩
          subst hlk1; iright; iframe Hfrag'; iexists q_p; iframe Hpark_p Ho_m_p Ho_v_p
      imodintro; iexact Ho_lk'

private theorem wp_mutex_spin_loop_scope {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    {lp : LinkedProg SpecE} {γt : LLBC.ThreadId}
    {τ : LLBC.Ty} {i : LLBCSharp.IrisWP.FunSpecIdx lp.toSymbolicProg}
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {b_m b_cas : PL.BlockId} {a : PL.Addr} {cid_lk cid_v : LLBC.CellId}
    {mid γ_sh_lk γ_sh_v γ_m : GName} {q : Qp} (idx_acq : MutexLockAcquireIdx GF)
    (K_it : LLBC.DataVal → ITree (BaseE ⊕ₑ SpecE) (LLBC.DataVal × List (LLBCSharp.BackClosure SpecE))) :
    letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS;
    let τ_D := LLBC.eraseTyDataLLBC τ;
    let loopBody : PL.Iris.Expr :=
      .seq
        ((PL.Iris.Expr.val (.val [.ptr ⟨b_cas, 0⟩])).store
          (((PL.Iris.Expr.val (.val [.ptr ⟨b_m, 0⟩])).load 1).cas
            (.val (.val [.lit (.int 0)])) (.val (.val [.lit (.int 1)]))))
        (((PL.Iris.Expr.val (.val [.ptr ⟨b_cas, 0⟩])).load 1).ite
          (.val (.eff (.brk 0))) (.val (.eff (.cont 0))));
    ⊢@{IProp GF}
      CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_lk) γ_sh_lk
        (LLBC.Iris.P_pcell a .int cid_lk γ_sh_lk) -∗
      CancelableInvariant.cinv (LLBC.Iris.libSyncN .@ mid) γ_m
        (mutexSyncInv τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
          cid_lk cid_v mid γ_m γ_sh_v) -∗
      □ CancelableInvariant.cinv (userScopeN .@ mid) idx_acq.γ_u
        (scopeMutexBody mid idx_acq.P idx_acq.L_inv) -∗
      (⟨b_m, 0⟩ ↦cell .ptr a) -∗
      (∃ c_cas0 : PL.Cell, ⟨b_cas, 0⟩ ↦cell c_cas0) -∗
      CancelableInvariant.own γ_sh_lk q -∗
      CancelableInvariant.own γ_sh_v q.half -∗
      CancelableInvariant.own γ_m q.half -∗
      CancelableInvariant.own γ_m q.half -∗
      CancelableInvariant.own idx_acq.γ_u idx_acq.q_u -∗
      (∀ hv, idx_acq.P hv ==∗ idx_acq.L_inv ∗ idx_acq.R hv) -∗
      (∀ r : LLBC.eraseDataTy τ_D,
        (CancelableInvariant.own idx_acq.γ_u idx_acq.q_u ∗
          ∃ hv, ⌜LLBC.toDataValD τ_D r = hv⌝ ∗ idx_acq.R hv) ={E}=∗
        LeanDev.ITree.Iris.wpWith (arcDemoMSpecs lp.fnEnv γt) E i.Φ_panic
          (K_it (LLBC.toDataValD τ_D r)) i.Ψ_itree) -∗
      WP (PL.Iris.Expr.loop loopBody loopBody) @ st; E {{ w,
        ∃ (c_cas : PL.Cell) (v_v : LLBC.Val) (hv_v : LLBC.DataVal) (γt_src : LLBC.ThreadId),
          ⌜w = .unit ∧ LLBC.OwnPlainValTyLLBC τ v_v hv_v⌝ ∗
          (⟨b_m, 0⟩ ↦cell .ptr a) ∗
          (⟨b_cas, 0⟩ ↦cell c_cas) ∗
          CancelableInvariant.own γ_sh_lk q ∗
          CancelableInvariant.own γ_m q.half ∗
          mutexPark mid (1 : Qp).half q.half ∗
          unsafeCellPermSem (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
            γt_src cid_v v_v ∗
          mutexGhost mid (1 : Qp).half none ∗
          LeanDev.ITree.Iris.wpWith (arcDemoMSpecs lp.fnEnv γt) E i.Φ_panic
            (K_it hv_v) i.Ψ_itree }} := by
  letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
  intro τ_D loopBody
  iintro #Hc_lk #Hc_m #Hc_u Hbm_c Hbcas_ex Ho_lk Ho_v_inv Ho_m_inv Ho_m_mine Ho_u_acq Hfupd_acq Hcont_acq
  irevert Hbm_c Hbcas_ex Ho_lk Ho_v_inv Ho_m_inv Ho_m_mine Ho_u_acq Hfupd_acq Hcont_acq
  iloeb as IH
  iintro Hbm_c ⟨%c_cas0, Hbcas_c⟩ Ho_lk Ho_v_inv Ho_m_inv Ho_m_mine Ho_u_acq Hfupd_acq Hcont_acq
  rw [← show (PL.Iris.EctxItem.loop loopBody).fillItem loopBody = PL.Iris.Expr.loop loopBody loopBody from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.loop loopBody) loopBody)
  dsimp only [loopBody]
  iapply PL.Iris.wp_seq
  rw [← show (PL.Iris.EctxItem.storeR (.val (.val [.ptr ⟨b_cas, 0⟩]))).fillItem
      (((PL.Iris.Expr.val (.val [.ptr ⟨b_m, 0⟩])).load 1).cas
        (.val (.val [.lit (.int 0)])) (.val (.val [.lit (.int 1)]))) =
      (PL.Iris.Expr.val (.val [.ptr ⟨b_cas, 0⟩])).store
        (((PL.Iris.Expr.val (.val [.ptr ⟨b_m, 0⟩])).load 1).cas
          (.val (.val [.lit (.int 0)])) (.val (.val [.lit (.int 1)]))) from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.storeR (.val (.val [.ptr ⟨b_cas, 0⟩]))))
  rw [← show (PL.Iris.EctxItem.casPtrCtx (.val (.val [.lit (.int 0)])) (.val (.val [.lit (.int 1)]))).fillItem
      ((PL.Iris.Expr.val (.val [.ptr ⟨b_m, 0⟩])).load 1) =
      ((PL.Iris.Expr.val (.val [.ptr ⟨b_m, 0⟩])).load 1).cas
        (.val (.val [.lit (.int 0)])) (.val (.val [.lit (.int 1)])) from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.casPtrCtx (.val (.val [.lit (.int 0)])) (.val (.val [.lit (.int 1)]))))
  iapply PL.Iris.wp_load_cell $$ Hbm_c
  iintro !> Hbm_c
  dsimp only [PL.Iris.EctxItem.fillItem]
  ihave Hcas :
      WP (PL.Iris.Expr.cas (.val (.val [.ptr a]))
          (.val (.val [.lit (.int 0)])) (.val (.val [.lit (.int 1)]))) @ st; E
        {{ w_cas,
          (⌜w_cas = .val [PL.Cell.true]⌝ ∗
            (∃ (v_v : LLBC.Val) (hv_v : LLBC.DataVal) (γt_src : LLBC.ThreadId),
              ⌜LLBC.OwnPlainValTyLLBC τ v_v hv_v⌝ ∗
              CancelableInvariant.own γ_sh_lk q ∗
              CancelableInvariant.own γ_m q.half ∗
              mutexPark mid (1 : Qp).half q.half ∗
              unsafeCellPermSem (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
                γt_src cid_v v_v ∗
              mutexGhost mid (1 : Qp).half (some hv_v))) ∨
          (⌜w_cas = .val [PL.Cell.false]⌝ ∗
            CancelableInvariant.own γ_sh_lk q ∗
            CancelableInvariant.own γ_m q.half ∗
            CancelableInvariant.own γ_m q.half ∗
            CancelableInvariant.own γ_sh_v q.half) }} $$ [Ho_lk Ho_m_inv Ho_m_mine Ho_v_inv]
  · iapply (_root_.Iris.wp_atomic (E1 := E) (E2 := E \ ↑LLBC.Iris.syncN))
    imod (mutex_cinvs_lk_acc (τ := τ) hsub) $$ Hc_lk Ho_lk Hc_m Ho_m_inv with
      ⟨%lk_val, Ho_m_inv, Hcell_lk, Hbody, Hclose_lk⟩
    by_cases hlk : lk_val = 0
    · subst hlk
      simp only [↓reduceIte]
      icases Hbody with ⟨%v_u, %hv_u, %γt_u, %hplain_u, Hperm_u, Hmg_u, %q_i, Hpark_u⟩
      imodintro
      iapply (PL.Iris.wp_cas (s := st) (E := E \ ↑LLBC.Iris.syncN) (addr := a)
        (c := .lit (.int 0)) (c_exp := .lit (.int 0)) (c_des := .lit (.int 1))) $$ Hcell_lk
      iintro !> Hcell_lk'
      simp only [↓reduceIte]
      imod (mutexPark_update_split (q_i := q_i) (q_p := q.half)) $$ Hpark_u with ⟨Hpark_inv, Hpark_mine⟩
      imod Hclose_lk $$ %1 Hcell_lk' [Hpark_inv Ho_m_mine Ho_v_inv] with Ho_lk'
      · simp only [show ¬ ((1 : Int) = 0) by decide, ↓reduceIte]
        iexists q.half; isplit; · ipureintro; trivial
        iframe Hpark_inv Ho_m_mine Ho_v_inv
      imodintro; ileft
      isplit; · ipureintro; trivial
      iexists v_u, hv_u, γt_u
      isplit; · ipureintro; exact hplain_u
      iframe Ho_lk' Ho_m_inv Hpark_mine Hperm_u Hmg_u
    · simp only [hlk, ↓reduceIte]
      icases Hbody with ⟨%q_p, %hlk1, Hpark_l, Ho_m_l, Ho_v_l⟩
      subst hlk1
      have hne_cell : PL.Cell.lit (.int 1) ≠ PL.Cell.lit (.int 0) := by intro h; cases h
      imodintro
      iapply (PL.Iris.wp_cas_ne (s := st) (E := E \ ↑LLBC.Iris.syncN) (addr := a)
        (c := .lit (.int 1)) (c_exp := .lit (.int 0)) (c_des := .lit (.int 1)) hne_cell) $$ Hcell_lk
      iintro !> Hcell_lk'
      imod Hclose_lk $$ %1 Hcell_lk' [Hpark_l Ho_m_l Ho_v_l] with Ho_lk'
      · simp only [show ¬ ((1 : Int) = 0) by decide, ↓reduceIte]
        iexists q_p; isplit; · ipureintro; trivial
        iframe Hpark_l Ho_m_l Ho_v_l
      imodintro; iright
      isplit; · ipureintro; trivial
      iframe Ho_lk' Ho_m_inv Ho_m_mine Ho_v_inv
  iapply _root_.Iris.wp_wand $$ Hcas
  iintro %w_cas (Hwin | Hlose)
  · icases Hwin with ⟨%hw_true, %v_v, %hv_v, %γt_src, %hplain_v,
        Ho_lk', Ho_m_inv', Hpark_mine, Hperm_v, Hmg_phys⟩
    subst hw_true
    try dsimp only [PL.Iris.EctxItem.fillItem]
    iapply PL.Iris.wp_store_cell $$ Hbcas_c
    iintro !> Hbcas_c
    dsimp only
    iintro !>
    iapply _root_.Iris.fupd_wp
    have hsub_u : (↑(userScopeN .@ mid) : CoPset) ⊆ E :=
      CoPset.subseteq_trans (userScopeN_mid_sub_syncN mid) hsub
    imod (CancelableInvariant.acc hsub_u) $$ Hc_u Ho_u_acq with ⟨Hbody_acq, Ho_u_acq, Hclose_u_acq⟩
    haveI : BI.Timeless (scopeMutexBody (GF := GF) mid idx_acq.P idx_acq.L_inv) :=
      scopeMutexBody_timeless mid idx_acq.P idx_acq.L_inv idx_acq.ht_P idx_acq.ht_L
    imod Hbody_acq with Hbody_acq
    iunfold scopeMutexBody at Hbody_acq
    icases Hbody_acq with (Hfree_acq | Hlocked_acq)
    · icases Hfree_acq with ⟨%hv_m, Hmodel_m, HP_acq⟩
      imod (mutexGhost_agree_update (st3 := none)) $$ [Hmodel_m Hmg_phys] with
        ⟨%hst_eq, Hmg_u1, Hmg_u2⟩
      · isplitl [Hmodel_m]; · iexact Hmodel_m
        iexact Hmg_phys
      injection hst_eq with hhv_m_eq
      subst hhv_m_eq
      ihave Hfupd_run := (_root_.Iris.BI.forall_elim hv_m) $$ Hfupd_acq
      imod Hfupd_run $$ HP_acq with ⟨HL_acq, HR_acq⟩
      imod Hclose_u_acq $$ [Hmg_u1 HL_acq] with -
      · inext; iunfold scopeMutexBody
        iapply _root_.Iris.BI.or_intro_r
        iframe Hmg_u1 HL_acq
      obtain ⟨r_raw, hr_raw⟩ := ownPlainValTyLLBC_exists_raw hplain_v
      ihave Hcont1 := (_root_.Iris.BI.forall_elim r_raw) $$ Hcont_acq
      imod Hcont1 $$ [Ho_u_acq HR_acq] with Hwp_cb
      · isplitl [Ho_u_acq]; · iexact Ho_u_acq
        iexists hv_m
        isplit; · ipureintro; exact hr_raw
        iexact HR_acq
      irevert Hwp_cb; rw [hr_raw]; iintro Hwp_cb
      imodintro
      rw [← show (PL.Iris.EctxItem.ite (.val (.eff (.brk 0))) (.val (.eff (.cont 0)))).fillItem
          ((PL.Iris.Expr.val (.val [.ptr ⟨b_cas, 0⟩])).load 1) =
          ((PL.Iris.Expr.val (.val [.ptr ⟨b_cas, 0⟩])).load 1).ite
            (.val (.eff (.brk 0))) (.val (.eff (.cont 0))) from rfl]
      iapply (PL.Iris.wp_bind_fillItem (.ite (.val (.eff (.brk 0))) (.val (.eff (.cont 0)))))
      iapply PL.Iris.wp_load_cell $$ Hbcas_c
      iintro !> Hbcas_c
      dsimp only [PL.Iris.EctxItem.fillItem]
      pl_steps
      iapply PL.Iris.wp_loop_brk_zero
      iintro !>
      iexists PL.Cell.true, v_v, hv_m, γt_src
      isplit; · ipureintro; exact ⟨rfl, hplain_v⟩
      iframe Hbm_c Hbcas_c Ho_lk' Ho_m_inv' Hpark_mine Hperm_v Hmg_u2 Hwp_cb
    · icases Hlocked_acq with ⟨Hmg_bad, -⟩
      icases mutexGhost_agree $$ Hmg_bad Hmg_phys with %hbad
      cases hbad
  · icases Hlose with ⟨%hw_false, Ho_lk', Ho_m_inv', Ho_m_mine', Ho_v_inv'⟩
    subst hw_false
    try dsimp only [PL.Iris.EctxItem.fillItem]
    iapply PL.Iris.wp_store_cell $$ Hbcas_c
    iintro !> Hbcas_c
    dsimp only
    iintro !>
    rw [← show (PL.Iris.EctxItem.ite (.val (.eff (.brk 0))) (.val (.eff (.cont 0)))).fillItem
        ((PL.Iris.Expr.val (.val [.ptr ⟨b_cas, 0⟩])).load 1) =
        ((PL.Iris.Expr.val (.val [.ptr ⟨b_cas, 0⟩])).load 1).ite
          (.val (.eff (.brk 0))) (.val (.eff (.cont 0))) from rfl]
    iapply (PL.Iris.wp_bind_fillItem (.ite (.val (.eff (.brk 0))) (.val (.eff (.cont 0)))))
    iapply PL.Iris.wp_load_cell $$ Hbcas_c
    iintro !> Hbcas_c
    dsimp only [PL.Iris.EctxItem.fillItem]
    pl_steps
    iapply PL.Iris.wp_loop_cont_zero
    inext
    iapply IH $$ Hbm_c [Hbcas_c] Ho_lk' Ho_v_inv' Ho_m_inv' Ho_m_mine' Ho_u_acq Hfupd_acq Hcont_acq
    iexists PL.Cell.false; iexact Hbcas_c

theorem mutexWithLockScope_sound {hlc : HasLC} {st : Iris.Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [ArcDemoGpreS GF]
    {lp : LinkedProg SpecE} {τ τ_Env τ_R : LLBC.Ty} {cbName name : String}
    {cb_sem : LLBCSharp.FnSem SpecE}
    {cb_locals : List (LLBCSharp.Var × LLBCSharp.Ty)}
    {cb_retVar : LLBCSharp.Var} {cb_body : LLBCSharp.Stmt}
    (hnb : τ.hasBorrows = Bool.false)
    (henv_nb : τ_Env.hasBorrows = Bool.false)
    (hret_nb : τ_R.hasBorrows = Bool.false)
    (hcb_fd : lp.toSymbolicProg.findFun? cbName =
      some { (mutexCallbackSig τ [] τ_Env τ_R cbName).toSymbolicStub with
        locals := cb_locals, retVar := cb_retVar, body := cb_body })
    (hcb_sem : lp.fnEnv cbName = some cb_sem)
    (hadt_mutex : LLBC.Iris.evalAdtSpecSem (lp.adtEnv (hlc := hlc) (GF := GF)) (mutexSpec τ) =
      mutexSemAdtEntry τ (LLBC.Iris.evalTySem (lp.adtEnv (hlc := hlc) (GF := GF)) τ))
    (hfind : lp.fnEnv name = some (mutexWithLockExtern τ [] τ_Env τ_R cbName name cb_sem).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS lp;
    ExternFnBodySound st (GF := GF)
      (fun γt => arcDemoMSpecs (hlc := hlc) (GF := GF) lp.fnEnv γt)
      lp (mutexWithLockExtern τ [] τ_Env τ_R cbName name cb_sem) := by
  letI : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS lp
  refine externFnBodySound_of_fSem (hlc := hlc) (st := st) (GF := GF)
    (MSpecs := fun γt => arcDemoMSpecs lp.fnEnv γt)
    (ef := mutexWithLockExtern τ [] τ_Env τ_R cbName name cb_sem) hfind ?_
  intro instGS γt E hsub i _ hfd hlen_ll hlen_hv htm hshr
  letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
  letI : LeanDev.ITree.Iris.HasMagicSpecs GF SpecE := { mspecs := arcDemoMSpecs lp.fnEnv γt }
  dsimp only [mutexWithLockExtern, mutexWithLockSig, LLBC.FunSig.toSymbolicStub, List.length]
    at hlen_ll hlen_hv
  have hlen_pls : i.arg_pls.length = 2 := by
    simpa [hfd, mutexWithLockExtern, mutexWithLockSig] using i.hlen_pls
  obtain ⟨vs_m, vs_env, hvs_eq⟩ := list_exists_2_of_len_eq hlen_pls
  obtain ⟨v_m, v_env, hv_eq⟩ := list_exists_2_of_len_eq hlen_ll
  obtain ⟨hv_m, hv_env, hhv_eq⟩ := list_exists_2_of_len_eq hlen_hv
  rw [hv_eq, hhv_eq] at htm hshr
  dsimp only [mutexWithLockExtern, mutexWithLockSig, LLBC.FunSig.toSymbolicStub,
    List.map, LLBCSharp.toSymbolicTy, List.zip_cons_cons, List.zip_nil_left] at htm hshr
  cases htm with
  | cons htm_m htm_rest =>
    cases htm_rest with
    | cons htm_env _ =>
        obtain ⟨ℓ_m, rfl, -⟩ := htm_m.inv_shr_ref
        have henv_nb_sym : (LLBCSharp.toSymbolicTy τ_Env).hasBorrows = Bool.false :=
          (hasBorrows_toSymbolicTy τ_Env).trans henv_nb
        have hplain_env : LLBC.OwnPlainValTyLLBC τ_Env v_env hv_env :=
          tyMatchesLLBC_to_ownPlainValTyLLBC henv_nb htm_env
        have hleaves_env : LLBCSharp.IrisWP.llbcShrLeaves (LLBCSharp.toSymbolicTy τ_Env) v_env hv_env = [] :=
          llbcShrLeaves_eq_nil_of_hasBorrows henv_nb_sym htm_env
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hleaves_env,
          LLBCSharp.IrisWP.llbcShrLeaves] at hshr
        rcases hx : i.shrArgs with _ | ⟨s_m, shr_env⟩
        · rw [hx] at hshr; simp at hshr
        · rw [hx] at hshr
          rcases s_m with ⟨ρ_s, ℓ_s, F, u_m⟩
          have hm_bor : (LLBCSharp.Ty.adt (mutexSpec τ)).hasBorrows = Bool.false := by
            simpa [LLBCSharp.Ty.hasBorrows, mutexSpec, LLBC.AdtSpec.regionArgs,
              LLBC.AdtSpec.typeArgs, LLBC.TyList.hasBorrows, ← hasBorrows_toSymbolicTy τ] using hnb
          have hm_noref : (LLBCSharp.Ty.adt (mutexSpec τ)).hasRef = Bool.false :=
            LLBCSharp.Ty.hasRef_eq_false_of_hasBorrows_false hm_bor
          rw [LLBCSharp.IrisWP.ShrTokMatch_cons_cons] at hshr
          rcases hshr with ⟨hρ_eq, hℓ_eq, hown_m_shr, _, hshr_env⟩
          simp only [hm_noref, Bool.false_eq_true, ↓reduceIte,
            LLBCSharp.IrisWP.ShrTokMatch.nil_iff] at hshr_env
          subst hshr_env
          simp only [hm_bor, Bool.false_eq_true, ↓reduceIte] at hown_m_shr
          subst hρ_eq; subst ℓ_s
          obtain ⟨mv_m, shrAux_m, rfl, heq_hv_m, hmv_ty_m⟩ := hown_m_shr.inv_adt
          subst heq_hv_m
          cases hmv_ty_m with
          | nat mid =>
            rw [hvs_eq, hv_eq]
            dsimp only [List.zip, List.zipWith]
            iintro #Hprog #HAll ⟨⟨%hll_m, Hown_m⟩, ⟨%hll_env, Hown_env⟩, _⟩ Hshr_bag Hwp
              %calleeEnv %paramBlocks %localBlocks' %retBlock ⟨%hpb, %hlb, %hlu⟩
            rcases paramBlocks with _ | ⟨b_m, _ | ⟨b_env, _ | _⟩⟩ <;> try cases hpb
            rcases localBlocks' with _ | ⟨b_cas, _ | ⟨b_vref, _ | _⟩⟩ <;> try cases hlb
            simp only [List.zipWith, List.map]
            iintro Hret_sz Hret_sl Hown
            have hm : calleeEnv "m" = some b_m := by
              simpa [mutexWithLockExtern, mutexWithLockPLDecl, PL.Iris.lookupVarBlock] using hlu "m"
            have henv : calleeEnv "env" = some b_env := by
              simpa [mutexWithLockExtern, mutexWithLockPLDecl, PL.Iris.lookupVarBlock] using hlu "env"
            have hcas : calleeEnv "cas_ok" = some b_cas := by
              simpa [mutexWithLockExtern, mutexWithLockPLDecl, PL.Iris.lookupVarBlock] using hlu "cas_ok"
            have hvref : calleeEnv "v_ref" = some b_vref := by
              simpa [mutexWithLockExtern, mutexWithLockPLDecl, PL.Iris.lookupVarBlock] using hlu "v_ref"
            have hret : calleeEnv "ret" = some retBlock := by
              simpa [mutexWithLockExtern, mutexWithLockPLDecl, PL.Iris.lookupVarBlock] using hlu "ret"
            irevert Hshr_bag
            dsimp only [LLBCSharp.IrisWP.rawShrTokBag]
            iintro ⟨Hshr_m, -⟩
            icases (shrArg_mutex_elim hadt_mutex hown_m_shr) $$ Hown_m Hshr_m with
              ⟨%a, %cid_lk, %cid_v, %γ_sh_lk, %γ_sh_v, %γ_m, %q,
                ⟨%hvs_m, %hu_m_eq, %hsend_τ, %hSemSend⟩,
                #Hcinv_lk, Hown_lk, #Hcinv_v, Hown_v, #Hcinv_m, Hown_m, Hrepack⟩
            subst hvs_m
            injection hu_m_eq with _ _ hu_m_eq'
            subst hu_m_eq'
            irevert Hown
            simp only [mutexWithLockPLDecl, List.cons_append, List.nil_append, List.zipWith, List.map,
              List.replicate, PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
            iintro ⟨Hbm_sz, Hbm_sl, Hbenv_sz, Hbenv_sl, Hbcas_sz, Hbcas_sl, Hbvref_sz, Hbvref_sl, _⟩
            icases (PL.Iris.pointsToSlice_singleton ⟨b_m, 0⟩ (.own 1) (.ptr a)).mp $$ Hbm_sl with Hbm_c
            icases (PL.Iris.pointsToSlice_singleton ⟨b_cas, 0⟩ (.own 1) .bot).mp $$ Hbcas_sl with Hbcas_c
            icases (PL.Iris.pointsToSlice_singleton ⟨b_vref, 0⟩ (.own 1) .bot).mp $$ Hbvref_sl with Hbvref_c
            iunfold LLBC.Iris.ownVal at Hown_env
            icases Hown_env with ⟨Hc_env, Hno_env⟩
            ihave %hlen_v_env := LLBC.Iris.HasValConcretizes.length_eq $$ Hc_env
            have hlen_env : vs_env.length = τ_Env.sizeof :=
              hlen_v_env.trans ((tyMatchesLLBC_sizeof_eq htm_env).trans (sizeof_toSymbolicTy τ_Env))
            have hne_env : vs_env ≠ [] := by
              intro h; rw [h] at hlen_env; simp only [List.length_nil] at hlen_env
              have hpos := τ_Env.sizeof_pos; omega
            have hne_rep_r : List.replicate τ_R.sizeof PL.Cell.bot ≠ [] := by
              intro h; have h1 := τ_R.sizeof_pos
              have h2 := congrArg List.length h; simp at h2; omega
            let τ_D := LLBC.eraseTyDataLLBC τ
            irevert Hwp
            rw [hhv_eq]
            dsimp only [mutexWithLockExtern, mutexWithLockSem]
            erw [LeanDev.ITree.Iris.wpWith_bind_eq, MagicSpecs.wpWith_specE_call]
            iintro Hwp
            ihave Hspec_acq := (arcDemoMSpecs_domain_mutex lp.fnEnv γt
              (SpecCall.mk "mutex" "acquire" [.adt "Mutex" (.nat mid)] none (.data τ_D)) E _ rfl) $$ Hwp
            irevert Hspec_acq
            dsimp only [mutexScopeMagicSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare]
            erw [show mutexScopeHoare ⟨"mutex", "acquire", [.adt "Mutex" (.nat mid)], none, .data τ_D⟩ =
                { Idx := MutexLockAcquireIdx GF
                  Pre := fun idx => iprop(
                    □ CancelableInvariant.cinv (userScopeN .@ mid) idx.γ_u
                        (scopeMutexBody mid idx.P idx.L_inv) ∗
                    CancelableInvariant.own idx.γ_u idx.q_u ∗
                    (∀ hv, idx.P hv ==∗ idx.L_inv ∗ idx.R hv))
                  Post := fun idx r => iprop(
                    CancelableInvariant.own idx.γ_u idx.q_u ∗
                    ∃ hv, ⌜LLBC.toDataValD τ_D r = hv⌝ ∗ idx.R hv) } from rfl]
            dsimp only
            iintro Hspec_acq
            unfold LLBC.Iris.LWP
            iintro Hth
            iapply _root_.Iris.fupd_wp
            imod Hspec_acq with ⟨%idx_acq, ⟨#Hc_u_acq, Ho_u_acq, Hfupd_acq⟩, Hcont_acq⟩
            imodintro
            isplit_half Hown_m with Hown_m_inv Hown_m_mine
            isplit_half Hown_v with Hown_v_inv Hown_v_mine
            have hfill_cw : ∀ e',
                PL.Iris.Expr.callWrap [b_m, b_env, b_cas, b_vref] retBlock τ_R.sizeof e' =
                (PL.Iris.EctxItem.callWrap [b_m, b_env, b_cas, b_vref] retBlock τ_R.sizeof).fillItem e' :=
              fun _ => rfl
            rw [hfill_cw]
            iapply (PL.Iris.wp_bind_fillItem (.callWrap [b_m, b_env, b_cas, b_vref] retBlock τ_R.sizeof))
            dsimp only [mutexWithLockPLDecl, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
              PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace, List.map]
            rw [hm, henv, hcas, hvref, hret]
            dsimp only
            iapply PL.Iris.wp_seq
            let K_cb : LLBC.DataVal →
                ITree (BaseE ⊕ₑ SpecE) (LLBC.DataVal × List (LLBCSharp.BackClosure SpecE)) :=
              fun hv_arg =>
                ITree.bind (cb_sem [hv_arg, hv_env])
                  (fun (hv_ret, backs_cb) =>
                    match backs_cb with
                    | back_0 :: _ =>
                      ITree.bind (back_0 []) (fun outs_0 =>
                        match outs_0 with
                        | [hv_val'] =>
                          ITree.bind
                            (SpecE.call "mutex" "release"
                              [.adt "Mutex" (.nat mid), hv_val'] (.data .unit))
                            (fun _ => .ret (hv_ret, []))
                        | _ => ITree.panic)
                    | [] => ITree.panic)
            have henv_mut_sym : (LLBCSharp.toSymbolicTy τ_Env).hasMutBorrows = Bool.false :=
              hasMutBorrows_false_of_hasBorrows_false ((hasBorrows_toSymbolicTy τ_Env).trans henv_nb)
            irevert Hcont_acq
            simp only [henv_mut_sym, Bool.false_eq_true, ↓reduceIte]
            iintro Hcont_acq
            ihave Hloop := wp_mutex_spin_loop_scope (lp := lp) (γt := γt) (τ := τ)
                (i := i) (st := st) (E := E) hsub idx_acq K_cb
              $$ Hcinv_lk Hcinv_m Hc_u_acq Hbm_c [Hbcas_c] Hown_lk Hown_v_inv Hown_m_inv
                 Hown_m_mine Ho_u_acq Hfupd_acq Hcont_acq
            · iexists PL.Cell.bot; iexact Hbcas_c
            iapply _root_.Iris.wp_wand $$ Hloop
            iintro %w_loop ⟨%c_cas, %v_v, %hv_v, %γt_src, ⟨%hw_loop, %hplain_v⟩,
              Hbm_c, Hbcas_c, Hown_lk, Hown_m_keep, Hpark_keep, Hperm_v, Hmg_phys, Hwp_cb⟩
            subst hw_loop
            dsimp only
            pl_steps
            rw [show [PL.Iris.Expr.val (.val [.ptr (a.shift 1)]), PL.Iris.Expr.val (.val vs_env)] =
                PL.Iris.EctxItem.valExprs [[.ptr (a.shift 1)], vs_env] from rfl]
            have hsub_pv : ↑(LLBC.Iris.pcellN .@ cid_v) ⊆ E :=
              CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN cid_v) hsub
            unfold unsafeCellPermSem
            icases Hperm_v with ⟨%vs_v, Hfrag_v, Hown_T_src⟩
            ihave Hown_T : (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ).own
                γt v_v vs_v $$ [Hown_T_src]
            · iapply hSemSend hv_v v_v vs_v γt_src γt hplain_v $$ Hown_T_src
            iapply _root_.Iris.fupd_wp
            imod (LLBC.Iris.pcell_checkout (q := q.half) hsub_pv) $$ Hcinv_v Hown_v_mine Hfrag_v
              with ⟨%hlen_v_chk, Hsl_v, Hfrag_none, Hpark_v_keep, Hown_v_half⟩
            imod (LLBC.Iris.loanAddrTok_alloc (a.shift 1)) with ⟨%ℓ_v, #Haddr_v⟩
            imodintro
            have henv_mut_sym : (LLBCSharp.toSymbolicTy τ_Env).hasMutBorrows = Bool.false :=
              hasMutBorrows_false_of_hasBorrows_false henv_nb_sym
            let idx_cb : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := SpecE) lp.toSymbolicProg :=
              { fnName := cbName
                fd := { (mutexCallbackSig τ [] τ_Env τ_R cbName).toSymbolicStub with
                  locals := cb_locals, retVar := cb_retVar, body := cb_body }
                hfd := hcb_fd
                arg_pls := [[.ptr (a.shift 1)], vs_env]
                arg_llbcs := [.borrowMut ℓ_v v_v, v_env]
                arg_hvs := [hv_v, hv_env]
                shrArgs := []
                hlen_pls := rfl
                Φ_panic := i.Φ_panic
                Ψ_itree := fun (hv_ret, backs_cb) =>
                  LeanDev.ITree.Iris.wpWith (arcDemoMSpecs lp.fnEnv γt) E i.Φ_panic
                    (match backs_cb with
                    | back_0 :: _ =>
                      ITree.bind (back_0 []) (fun outs_0 =>
                        match outs_0 with
                        | [hv_val'] =>
                          ITree.bind
                            (SpecE.call "mutex" "release"
                              [.adt "Mutex" (.nat mid), hv_val'] (.data .unit))
                            (fun _ => .ret (hv_ret, []))
                        | _ => ITree.panic)
                    | [] => ITree.panic)
                    i.Ψ_itree }
            ihave HProg := HAll $$ %γt %E []
            · ipureintro; exact hsub
            iunfold LLBCSharp.IrisWP.ProgFnSpecs at HProg
            iunfold LLBC.Iris.LAllFnSpecs at HProg
            iunfold LLBC.Iris.LWP at HProg
            ihave Hcb_call := HProg $$ %idx_cb [Hown_T Hsl_v Hc_env Hno_env Hwp_cb] Hth
            · unfold LLBCSharp.IrisWP.funSpecPre
              iexists cb_sem
              have hnb_sym : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false :=
                (hasBorrows_toSymbolicTy τ).trans hnb
              have hplain_sym_v := (@LLBCSharp.IrisWP.OwnPlainValTy.to_llbc
                (LLBCSharp.toSymbolicTy τ) v_v hv_v).mpr (by rwa [toLLBCTy_toSymbolicTy τ])
              have htm_cb : List.Forall₂
                  (fun p v_hv => LLBCSharp.IrisWP.TyMatchesLLBC p.2 v_hv.1 v_hv.2)
                  idx_cb.fd.params (idx_cb.arg_llbcs.zip idx_cb.arg_hvs) := by
                dsimp only [idx_cb, mutexCallbackSig, LLBC.FunSig.toSymbolicStub, List.map,
                  LLBCSharp.toSymbolicTy, List.zip_cons_cons, List.zip_nil_left]
                exact .cons (.mut hnb_sym hplain_sym_v) (.cons htm_env .nil)
              have hshr_cb : LLBCSharp.IrisWP.ShrTokMatch idx_cb.shrArgs
                  ((idx_cb.fd.params.zip (idx_cb.arg_llbcs.zip idx_cb.arg_hvs)).flatMap
                    fun q => LLBCSharp.IrisWP.llbcShrLeaves q.1.2 q.2.1 q.2.2) := by
                simp only [idx_cb, LLBC.FunSig.toSymbolicStub, List.map,
                  LLBCSharp.toSymbolicTy, List.zip_cons_cons, List.zip_nil_left,
                  List.flatMap_cons, List.flatMap_nil, List.append_nil, hleaves_env,
                  LLBCSharp.IrisWP.llbcShrLeaves,
                  LLBCSharp.Ty.hasRef_eq_false_of_hasBorrows_false hnb_sym,
                  Bool.false_eq_true, ↓reduceIte, LLBCSharp.IrisWP.ShrTokMatch_nil_nil]
              isplit; · ipureintro; exact ⟨hcb_sem, rfl, rfl, htm_cb, hshr_cb⟩
              isplitl [Hown_T Hsl_v Hc_env Hno_env]
              · dsimp only [idx_cb, List.zip, List.zipWith]
                iapply BI.BigSepL.bigSepL_cons.mpr
                isplitl [Hown_T Hsl_v]
                · isplit; · ipureintro; simp [LLBC.Val.isLLBC, hplain_v.to_ownPlainValLLBC.isLLBC]
                  · iunfold LLBC.Iris.ownVal
                    iunfold LLBC.Iris.HasValConcretizes
                    isplitl []
                    · iexists (a.shift 1); isplit; · iexact Haddr_v
                      ipureintro; rfl
                    iunfold LLBC.Iris.ownValCellsNoAddr
                    iexists (a.shift 1); isplit; · iexact Haddr_v
                    iapply (LLBC.Iris.ownValCells_iff_ownVal hplain_v.to_ownPlainValLLBC.hasOuterLoan_false).mpr
                    iexists vs_v; iframe Hsl_v
                    iapply (LLBC.Iris.evalTySem_own_iff_ownVal hplain_v).mp $$ Hown_T
                · iapply BI.BigSepL.bigSepL_cons.mpr
                  isplitl [Hc_env Hno_env]
                  · isplit; · ipureintro; exact hll_env
                    · iunfold LLBC.Iris.ownVal; iframe Hc_env Hno_env
                  · iapply BI.BigSepL.bigSepL_nil.mpr; itrivial
              isplitl []; · dsimp only [idx_cb, List.map]; unfold LLBCSharp.IrisWP.rawShrTokBag; itrivial
              · iintro !>
                irevert Hwp_cb
                dsimp only [idx_cb]
                try simp only [henv_mut_sym, Bool.false_eq_true, ↓reduceIte]
                erw [LeanDev.ITree.Iris.wpWith_bind_eq]
                iintro Hwp_cb; iexact Hwp_cb
            irevert Hcb_call
            dsimp only [LLBCSharp.IrisWP.funSpecFn, LLBCSharp.IrisWP.funSpecArgs, idx_cb]
            iintro Hcb_call
            iapply _root_.Iris.wp_wand $$ Hcb_call
            iintro %w_call ⟨Hth, Hpost_cb⟩
            cases w_call with
            | eff eff =>
              cases eff with
              | panic =>
                irevert Hpost_cb
                dsimp only [LLBCSharp.IrisWP.funSpecPost, idx_cb]
                iintro Hpanic
                iapply _root_.Iris.fupd_wp
                imod Hpanic
                imodintro
                rw [← show (PL.Iris.EctxItem.storeR (.val (.val [.ptr ⟨retBlock, 0⟩]))).fillItem
                    (.val (.eff .panic)) =
                    (PL.Iris.Expr.val (.val [.ptr ⟨retBlock, 0⟩])).store (.val (.eff .panic)) from rfl]
                iapply (PL.Iris.wp_bubble_eff (Ki := .storeR _) rfl)
                iintro !>
                dsimp only
                iintro !>
                iapply PL.Iris.wp_callWrap_panic
                iintro !>
                iframe Hth
                dsimp only
                imodintro; iexact Hpanic
              | ret | brk _ | cont _ =>
                irevert Hpost_cb; dsimp only [LLBCSharp.IrisWP.funSpecPost]; iintro Hbad; iexfalso; iexact Hbad
            | val vs_ret =>
              irevert Hpost_cb
              dsimp only [LLBCSharp.IrisWP.funSpecPost]
              iintro ⟨%v_ret_llbc, %hv_ret, %backHVs, %shrRets,
                ⟨%hlen_ret, %hll_ret, %hol_ret, %hsz_ret, %htm_ret, %hlen_b, %hsm_ret⟩,
                Hown_ret, Hraw_ret, Hfupd_tup, Hconc_list⟩
              have hcb_mut : idx_cb.fd.hasMutSignature = Bool.true := by
                dsimp only [idx_cb, mutexCallbackSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
                  List.map, List.any, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows]
                simp only [Bool.true_or, Bool.false_or]
              rw [hcb_mut] at hlen_b
              dsimp only [idx_cb, mutexCallbackSig, LLBC.FunSig.toSymbolicStub, List.length] at hlen_b
              rcases backHVs with _ | ⟨back_0, tl_b⟩
              · cases hlen_b
              cases tl_b with
              | cons _ _ => cases hlen_b
              | nil =>
              have hcb_noproj : idx_cb.fd.hasProjSig = Bool.false := by
                dsimp only [idx_cb, mutexCallbackSig, LLBC.FunSig.toSymbolicStub,
                  LLBCSharp.FunDecl.hasProjSig, List.map, List.any, List.isEmpty,
                  LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasProjTy]
                rw [LLBCSharp.IrisWP.Ty.hasProjTy_eq_false_of_hasBorrows_false
                    ((hasBorrows_toSymbolicTy τ_R).trans hret_nb),
                  (hasBorrows_toSymbolicTy τ).trans hnb,
                  LLBCSharp.IrisWP.Ty.hasProjTy_eq_false_of_hasBorrows_false henv_nb_sym]
                rfl
              irevert Hfupd_tup Hconc_list
              rw [hcb_mut, hcb_noproj]
              simp only [Bool.false_eq_true, ↓reduceIte, LLBC.FunSig.toSymbolicStub,
                List.zip_cons_cons, List.zip_nil_left,
                BI.BigSepL.bigSepL_cons.to_eq, BI.BigSepL.bigSepL_nil.to_eq]
              iintro Hfupd_tup ⟨Hconc_0, -⟩
              iunfold LLBCSharp.IrisWP.ConcreteAbsInterpG at Hconc_0
              icases Hconc_0 with ⟨-, Hconc_0_b⟩
              have hret_nb_sym : (LLBCSharp.toSymbolicTy τ_R).hasBorrows = Bool.false :=
                (hasBorrows_toSymbolicTy τ_R).trans hret_nb
              have hret_loans0 : ∀ ρ,
                  LLBCSharp.IrisWP.llbcLoansAt ρ (LLBCSharp.toSymbolicTy τ_R) v_ret_llbc = [] :=
                fun ρ => llbcLoansAt_eq_nil_of_hasBorrows ρ hret_nb_sym
              dsimp only [mutexCallbackSig, LLBC.FunSig.toSymbolicStub] at hlen_ret hsz_ret htm_ret hsm_ret
              have hshrRets_nil : shrRets = [] := by
                have hleaves := llbcShrLeaves_eq_nil_of_hasBorrows hret_nb_sym htm_ret
                rw [hleaves] at hsm_ret
                exact LLBCSharp.IrisWP.ShrTokMatch.nil_iff.mp hsm_ret
              subst hshrRets_nil
              have henv_loans0 : LLBCSharp.IrisWP.llbcLoansAt 0 (LLBCSharp.toSymbolicTy τ_Env) v_env = [] :=
                llbcLoansAt_eq_nil_of_hasBorrows 0 henv_nb_sym
              have hcb_in_loans0 :
                  (([( "val", LLBCSharp.Ty.refMut 0 (LLBCSharp.toSymbolicTy τ)),
                      ("env", LLBCSharp.toSymbolicTy τ_Env)].zip [.borrowMut ℓ_v v_v, v_env]).flatMap
                    fun q => LLBCSharp.IrisWP.llbcLoansAt 0 q.1.2 q.2) = [(ℓ_v, LLBCSharp.toSymbolicTy τ)] := by
                simp only [List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons, List.flatMap_nil,
                  List.append_nil, LLBCSharp.IrisWP.llbcLoansAt, beq_self_eq_true, ↓reduceIte, henv_loans0]
              have hshr_nil0 : LLBCSharp.IrisWP.shrTokAt (0 : LLBC.RegionVar) ([] : List _) = [] := rfl
              irevert Hconc_0_b
              dsimp only [List.map, LLBCSharp.toSymbolicTy]
              rw [hret_loans0 0, hcb_in_loans0, hshr_nil0]
              iintro Hconc_0_b
              iapply _root_.Iris.fupd_wp
              imod Hfupd_tup
              irevert Hfupd_tup
              erw [LeanDev.ITree.Iris.wpWith_bind_eq]
              iintro Hwp_back0
              imod Hconc_0_b $$ %(@List.nil LLBC.DataVal) %i.Φ_panic
                %(fun outs_0 => LeanDev.ITree.Iris.wpWith (arcDemoMSpecs lp.fnEnv γt) E i.Φ_panic
                  (match outs_0 with
                  | [hv_val'] =>
                    ITree.bind
                      (SpecE.call "mutex" "release"
                        [.adt "Mutex" (.nat mid), hv_val'] (.data .unit))
                      (fun _ => .ret (hv_ret, []))
                  | _ => ITree.panic)
                  i.Ψ_itree)
                %rfl Hwp_back0 [] []
                with ⟨%retHVs, %hlen_outs, Hwp_rel, Hborr_0, -⟩
              · unfold LLBCSharp.IrisWP.absMutLoanInputs; ipureintro; trivial
              · unfold LLBCSharp.IrisWP.rawShrTokBag; ipureintro; trivial
              rcases retHVs with _ | ⟨hv_val', _ | _⟩ <;> try (simp at hlen_outs)
              iunfold LLBCSharp.IrisWP.absMutBorrowOutputs at Hborr_0
              icases Hborr_0 with ⟨⟨%v_out, Hmut_out, %hplain_out_sym⟩, -⟩
              have hplain_out : LLBC.OwnPlainValTyLLBC τ v_out hv_val' := by
                have h := LLBCSharp.IrisWP.OwnPlainValTy.to_llbc.mp hplain_out_sym
                rwa [toLLBCTy_toSymbolicTy τ] at h
              ihave Hv_cells :
                  (LLBC.Iris.loanAddrTok ℓ_v (a.shift 1)) ∗ LLBC.Iris.ownValCells γt (a.shift 1) v_out
                  $$ [Hmut_out]
              · iapply (LLBC.Iris.mutLoanTok_addr_equiv).mp
                isplitl []; · iexact Haddr_v
                · irevert Hmut_out; dsimp only [id]; iintro Hmut_out; iexact Hmut_out
              icases Hv_cells with ⟨-, Hv_cells⟩
              icases (LLBC.Iris.ownValCells_iff_ownVal hplain_out.to_ownPlainValLLBC.hasOuterLoan_false).mp
                $$ Hv_cells with ⟨%vs_out, Hsl_out, Hown_out⟩
              iunfold LLBC.Iris.ownVal at Hown_out
              icases Hown_out with ⟨Hc_out, Hno_out⟩
              ihave %hlen_out_cells := LLBC.Iris.HasValConcretizes.length_eq $$ Hc_out
              have hlen_out : vs_out.length = τ.sizeof := hlen_out_cells.trans hplain_out.sizeof_eq
              ihave Hown_out_ty :
                  (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ).own
                    γt v_out vs_out $$ [Hc_out Hno_out]
              · iapply (LLBC.Iris.evalTySem_own_iff_ownVal hplain_out).mpr
                iunfold LLBC.Iris.ownVal; iframe Hc_out Hno_out
              imod (LLBC.Iris.pcell_checkin (q := q.half) hsub_pv)
                $$ Hcinv_v %hlen_out Hsl_out Hfrag_none Hpark_v_keep Hown_v_half
                with ⟨Hfrag_v', Hown_v'⟩
              irevert Hwp_rel
              dsimp only
              erw [LeanDev.ITree.Iris.wpWith_bind_eq, MagicSpecs.wpWith_specE_call]
              iintro Hwp_rel
              ihave Hspec_rel := (arcDemoMSpecs_domain_mutex lp.fnEnv γt
                (SpecCall.mk "mutex" "release" [.adt "Mutex" (.nat mid), hv_val'] none (.data .unit))
                E _ rfl) $$ Hwp_rel
              irevert Hspec_rel
              dsimp only [mutexScopeMagicSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare]
              erw [show mutexScopeHoare ⟨"mutex", "release", [.adt "Mutex" (.nat mid), hv_val'], none, .data .unit⟩ =
                  { Idx := MutexLockReleaseIdx GF
                    Pre := fun idx => iprop(
                      □ CancelableInvariant.cinv (userScopeN .@ mid) idx.γ_u
                          (scopeMutexBody mid idx.P idx.L_inv) ∗
                      CancelableInvariant.own idx.γ_u idx.q_u ∗
                      idx.Q_rel ∗
                      (idx.Q_rel -∗ idx.L_inv ==∗ idx.P hv_val' ∗ idx.S_out))
                    Post := fun idx (_ : Unit) =>
                      iprop(CancelableInvariant.own idx.γ_u idx.q_u ∗ idx.S_out) } from rfl]
              dsimp only
              iintro Hspec_rel
              imod Hspec_rel with ⟨%idx_rel, ⟨#Hc_u_rel, Ho_u_rel, HQ_rel, Hfupd_rel⟩, Hcont_rel⟩
              have hsub_u : (↑(userScopeN .@ mid) : CoPset) ⊆ E :=
                CoPset.subseteq_trans (userScopeN_mid_sub_syncN mid) hsub
              imod (CancelableInvariant.acc hsub_u) $$ Hc_u_rel Ho_u_rel with
                ⟨Hbody_rel, Ho_u_rel, Hclose_u_rel⟩
              haveI : BI.Timeless (scopeMutexBody (GF := GF) mid idx_rel.P idx_rel.L_inv) :=
                scopeMutexBody_timeless mid idx_rel.P idx_rel.L_inv idx_rel.ht_P idx_rel.ht_L
              imod Hbody_rel with Hbody_rel
              iunfold scopeMutexBody at Hbody_rel
              icases Hbody_rel with (Hfree_rel | Hlocked_rel)
              · icases Hfree_rel with ⟨%hv_bad, Hmod_bad, -⟩
                icases mutexGhost_agree $$ Hmod_bad Hmg_phys with %hbad
                cases hbad
              · icases Hlocked_rel with ⟨Hmg_rel, HL_rel⟩
                imod (mutexGhost_agree_update (st3 := some hv_val')) $$ [Hmg_rel Hmg_phys] with
                  ⟨-, Hmodel_new, Hmg_new⟩
                · isplitl [Hmg_rel]; · iexact Hmg_rel
                  iexact Hmg_phys
                imod Hfupd_rel $$ HQ_rel HL_rel with ⟨HP_new, HS_out⟩
                imod Hclose_u_rel $$ [Hmodel_new HP_new] with -
                · inext; iunfold scopeMutexBody
                  iapply _root_.Iris.BI.or_intro_l
                  iexists hv_val'; iframe Hmodel_new HP_new
                ihave Hcont_rel1 := (_root_.Iris.BI.forall_elim ()) $$ Hcont_rel
                imod Hcont_rel1 $$ [Ho_u_rel HS_out] with Hwp_ret
                · iframe Ho_u_rel HS_out
                imodintro
                have hlen_ret_eq : (List.replicate τ_R.sizeof PL.Cell.bot).length = vs_ret.length := by
                  rw [List.length_replicate, hlen_ret, sizeof_toSymbolicTy τ_R]
                iapply (PL.Iris.wp_store hne_rep_r hlen_ret_eq.symm) $$ Hret_sl
                iintro !> Hret_sl
                dsimp only
                pl_steps
                iapply _root_.Iris.wp_atomic
                imod (mutex_cinvs_lk_acc (τ := τ) hsub) $$ Hcinv_lk Hown_lk Hcinv_m Hown_m_keep
                  with ⟨%lk_val, Hown_m_keep, Hcell_lk, Hbody, Hclose_lk⟩
                by_cases hlk : lk_val = 0
                · subst hlk
                  simp only [↓reduceIte]
                  icases Hbody with ⟨%v_b, %hv_b, %γt_b, -, -, -, %q_i, Hpark_bad⟩
                  iexfalso
                  iapply mutexPark_one_l $$ Hpark_bad Hpark_keep
                · simp only [hlk, ↓reduceIte]
                  icases Hbody with ⟨%q_p, %hlk1, Hpark_inv, Ho_m_inv, Ho_v_inv⟩
                  subst hlk1
                  icases mutexPark_agree $$ Hpark_inv Hpark_keep with %hq_eq
                  subst hq_eq
                  ihave Hpark_full : mutexPark (GF := GF) mid 1 q.half $$ [Hpark_inv Hpark_keep]
                  · have hcomb := mutexPark_combine (GF := GF) (mid := mid)
                      (q_f1 := (1 : Qp).half) (q_f2 := (1 : Qp).half) (q_p := q.half)
                    rw [Qp.half_add_half] at hcomb
                    iapply hcomb; iframe Hpark_inv Hpark_keep
                  icombine_half Ho_m_inv Hown_m_keep as Ho_m_full
                  icombine_half Hown_v' Ho_v_inv as Ho_v_full
                  imodintro
                  iapply (PL.Iris.wp_atomic_store (s := st) (E := E \ ↑LLBC.Iris.syncN) (addr := a)
                    (old_c := .lit (.int 1)) (c := .lit (.int 0))) $$ Hcell_lk
                  iintro !> Hcell_lk'
                  imod Hclose_lk $$ %0 Hcell_lk' [Hfrag_v' Hown_out_ty Hmg_new Hpark_full]
                    with Hown_lk'
                  · simp only [↓reduceIte]
                    iexists v_out, hv_val', γt
                    isplit; · ipureintro; exact hplain_out
                    isplitl [Hfrag_v' Hown_out_ty]
                    · iunfold unsafeCellPermSem; iexists vs_out; iframe Hfrag_v' Hown_out_ty
                    iframe Hmg_new
                    iexists q.half; iexact Hpark_full
                  imodintro
                  repeat (first | iapply _root_.Iris.BI.later_intro | pl_step)
                  ihave Hshr_m_back := Hrepack $$ Hown_lk' Ho_v_full Ho_m_full
                  irevert Hwp_ret
                  rw [LeanDev.ITree.Iris.wpWith_ret]
                  iintro HΦ_rel
                  let u_m_out : LLBC.Val :=
                    .adtShr (mutexSpec τ) (.nat mid)
                      (.prod (.nat cid_lk) (.prod (.nat cid_v) (.prod (.nat γ_sh_lk) (.prod (.nat γ_sh_v) (.nat γ_m)))))
                  have hm_mut : (mutexSpec τ).hasMutBorrowsIn (mutexSpec τ).allRegions = Bool.false :=
                    hasMutBorrows_false_of_hasBorrows_false (τ := .adt (mutexSpec τ))
                      (by simpa [LLBCSharp.Ty.hasBorrows, mutexSpec, LLBC.AdtSpec.regionArgs,
                        LLBC.AdtSpec.typeArgs, LLBC.TyList.hasBorrows, ← hasBorrows_toSymbolicTy τ] using hnb)
                  have hm_bor : (mutexSpec τ).hasBorrows = Bool.false := by
                    simpa [mutexSpec, LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs,
                      LLBC.TyList.hasBorrows, ← hasBorrows_toSymbolicTy τ] using hnb
                  have hmut_wl : (mutexWithLockSig τ [] τ_Env τ_R name).toSymbolicStub.hasMutSignature =
                      Bool.false := by
                    dsimp only [mutexWithLockSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
                      List.map, List.any, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows]
                    rw [hm_mut, hasMutBorrows_false_of_hasBorrows_false hret_nb_sym,
                        hasMutBorrows_false_of_hasBorrows_false henv_nb_sym]
                    rfl
                  have hnoproj_wl : (mutexWithLockSig τ [] τ_Env τ_R name).toSymbolicStub.hasProjSig =
                      Bool.false := by
                    dsimp only [mutexWithLockSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasProjSig,
                      List.map, List.any, List.isEmpty, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasProjTy,
                      LLBCSharp.Ty.hasBorrows]
                    rw [hm_bor,
                      LLBCSharp.IrisWP.Ty.hasProjTy_eq_false_of_hasBorrows_false hret_nb_sym,
                      LLBCSharp.IrisWP.Ty.hasProjTy_eq_false_of_hasBorrows_false henv_nb_sym]
                    rfl
                  have hloans_0_wl :
                      ([(("m", LLBCSharp.Ty.ref 0 (.adt (mutexSpec τ))), LLBC.Val.borrowShr ℓ_m),
                        (("env", LLBCSharp.toSymbolicTy τ_Env), v_env)].flatMap
                        fun q => LLBCSharp.IrisWP.llbcLoansAt 0 q.1.2 q.2) = [] := by
                    simp only [List.flatMap_cons, List.flatMap_nil,
                      List.append_nil, LLBCSharp.IrisWP.llbcLoansAt, henv_loans0]
                  have hshr_0_wl : LLBCSharp.IrisWP.shrTokAt 0 [(0, ℓ_m, F, u_m_out)] =
                      [(ℓ_m, F.toShrFrac, u_m_out)] := by
                    dsimp only [LLBCSharp.IrisWP.shrTokAt, List.filter]
                    simp only [beq_self_eq_true, List.map_cons, List.map_nil]
                  iframe Hth
                  rw [hfd]
                  dsimp only [mutexWithLockExtern]
                  rw [hmut_wl, hnoproj_wl]
                  dsimp only [mutexWithLockSig, LLBC.FunSig.toSymbolicStub,
                    LLBCSharp.toSymbolicTy, List.length]
                  iexists v_ret_llbc, hv_ret, [], []
                  have hlen_ret_sym : vs_ret.length = (LLBCSharp.toSymbolicTy τ_R).sizeof := hlen_ret
                  isplit
                  · ipureintro; exact ⟨hlen_ret_sym, hll_ret, hol_ret, hsz_ret, htm_ret, rfl, hsm_ret⟩
                  isplitl [Hown_ret]; · iexact Hown_ret
                  isplitl [Hraw_ret]; · dsimp only [List.map]; iexact Hraw_ret
                  isplitl [HΦ_rel]; · try simp only [Bool.false_eq_true, ↓reduceIte]; iexact HΦ_rel
                  have hshr_wl_nil : LLBCSharp.IrisWP.shrTokAt (0 : LLBC.RegionVar) ([] : List _) = [] := rfl
                  rw [hv_eq, hx]
                  dsimp only [List.map, LLBCSharp.toSymbolicTy]
                  simp only [Bool.false_eq_true, ↓reduceIte, List.zip_cons_cons, List.zip_nil_left]
                  iapply BI.BigSepL.bigSepL_singleton.mpr
                  dsimp only [Prod.fst, Prod.snd]
                  simp only [Bool.not_false]
                  rw [hret_loans0 0, hloans_0_wl, hshr_wl_nil, hshr_0_wl]
                  irevert Hshr_m_back; unfold LLBCSharp.IrisWP.rawShrTok
                  iintro ⟨%a_m_out, Htok_m, #Haddr_m_out⟩
                  iapply (concreteAbsInterpG_shr_keep γt E ℓ_m a_m_out F _) $$ Haddr_m_out Htok_m

private theorem ghost_var_split_half {GF : BundledGFunctors} {A : Type} [GhostVarG GF A]
    (γ : GName) (a : A) :
    (γ ↪VAR{.own (1 : Qp)} a : IProp GF) ⊣⊢
      (γ ↪VAR{.own (1 : Qp).half} a) ∗ (γ ↪VAR{.own (1 : Qp).half} a) :=
  fractional_half_split (fun q : Qp => (γ ↪VAR{.own q} a : IProp GF)) (1 : Qp)

mutual

private theorem symEvalStmtITree_congr_noCalls {E : Effect} {prog₀ prog₁ : LLBCSharp.Prog}
    {fnEnv₀ fnEnv₁ : LLBCSharp.FnEnv E} {Ω : LLBCSharp.State} {s : LLBCSharp.Stmt}
    {S : List (LLBCSharp.Outcome × LLBCSharp.State)} {R : Type}
    {K : List (LLBCSharp.ContITree E R)} {k : LLBCSharp.ContITree E R}
    (hno : ∀ fn, s.callsFun? fn = Bool.false)
    (heval : LLBCSharp.SymEvalStmtITree prog₀ fnEnv₀ Ω s S K k) :
    LLBCSharp.SymEvalStmtITree prog₁ fnEnv₁ Ω s S K k :=
  match heval with
  | .reorg hreorg heval' => .reorg hreorg (symEvalStmtITree_congr_noCalls hno heval')
  | .skip Ω k => .skip Ω k
  | .seq heval₀ hcont =>
    .seq
      (symEvalStmtITree_congr_noCalls (fun fn => by
        have h := hno fn; simp only [LLBCSharp.Stmt.callsFun?, Bool.or_eq_false_iff] at h; exact h.1) heval₀)
      (symEvalContITree_congr_noCalls (fun fn => by
        have h := hno fn; simp only [LLBCSharp.Stmt.callsFun?, Bool.or_eq_false_iff] at h; exact h.2) hcont)
  | .ifTrue hcond heval' htys =>
    .ifTrue hcond (symEvalStmtITree_congr_noCalls (fun fn => by
      have h := hno fn; simp only [LLBCSharp.Stmt.callsFun?, Bool.or_eq_false_iff] at h; exact h.1) heval') htys
  | .ifFalse hcond heval' htys =>
    .ifFalse hcond (symEvalStmtITree_congr_noCalls (fun fn => by
      have h := hno fn; simp only [LLBCSharp.Stmt.callsFun?, Bool.or_eq_false_iff] at h; exact h.2) heval') htys
  | .ifSymbolic hcond hsym heval₀ heval₁ htys =>
    .ifSymbolic hcond hsym
      (symEvalStmtITree_congr_noCalls (fun fn => by
        have h := hno fn; simp only [LLBCSharp.Stmt.callsFun?, Bool.or_eq_false_iff] at h; exact h.1) heval₀)
      (symEvalStmtITree_congr_noCalls (fun fn => by
        have h := hno fn; simp only [LLBCSharp.Stmt.callsFun?, Bool.or_eq_false_iff] at h; exact h.2) heval₁) htys
  | .matchSum hread hbranch heval' =>
    .matchSum hread hbranch (symEvalStmtITree_congr_noCalls (fun fn => by
      have h := hno fn
      rcases hbranch with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
        simp only [LLBCSharp.Stmt.callsFun?, Bool.or_eq_false_iff] at h
      · exact h.1
      · exact h.2) heval')
  | .matchSymbolic hread hsym hfresh₀ hfresh₁ heval₀ heval₁ =>
    .matchSymbolic hread hsym hfresh₀ hfresh₁
      (symEvalStmtITree_congr_noCalls (fun fn => by
        have h := hno fn; simp only [LLBCSharp.Stmt.callsFun?, Bool.or_eq_false_iff] at h; exact h.1) heval₀)
      (symEvalStmtITree_congr_noCalls (fun fn => by
        have h := hno fn; simp only [LLBCSharp.Stmt.callsFun?, Bool.or_eq_false_iff] at h; exact h.2) heval₁)
  | .output hread hcopy => .output hread hcopy
  | .assign hrv hres hlook hover hupd hfresh hszp hszv htyrv htyv htyp htyb =>
    .assign hrv hres hlook hover hupd hfresh hszp hszv htyrv htyv htyp htyb
  | .ret Ω k => .ret Ω k
  | .panic Ω k => .panic Ω k
  | .brk Ω i k => .brk Ω i k
  | .cont Ω i k => .cont Ω i k
  | .loop hbody hcont =>
    .loop
      (symEvalStmtITree_congr_noCalls (fun fn => by simpa [LLBCSharp.Stmt.callsFun?] using hno fn) hbody)
      (symEvalLoopContITree_congr_noCalls (fun fn => by simpa [LLBCSharp.Stmt.callsFun?] using hno fn) hcont)
  | .callSymbolic (fnName := fnName) .. => by
    have h := hno fnName; simp [LLBCSharp.Stmt.callsFun?] at h
  | .callSymbolicDag (fnName := fnName) .. => by
    have h := hno fnName; simp [LLBCSharp.Stmt.callsFun?] at h
  | .expandSymSum hlook hfresh₀ hfresh₁ hupd₀ hupd₁ huniq heval₀ heval₁ habsShr =>
    .expandSymSum hlook hfresh₀ hfresh₁ hupd₀ hupd₁ huniq
      (symEvalStmtITree_congr_noCalls hno heval₀)
      (symEvalStmtITree_congr_noCalls hno heval₁) habsShr
  | .join heval' hlen₀ hlen hjoin hback =>
    .join (symEvalStmtITree_congr_noCalls hno heval') hlen₀ hlen hjoin hback
  | .loopFixpoint hinit hbody hlen hinv hexit hcont =>
    .loopFixpoint hinit
      (symEvalStmtITree_congr_noCalls (fun fn => by simpa [LLBCSharp.Stmt.callsFun?] using hno fn) hbody)
      hlen hinv hexit
      (symEvalLoopContITree_congr_noCalls (fun fn => by simpa [LLBCSharp.Stmt.callsFun?] using hno fn) hcont)
  | .postReorg heval' hlen₀ hlen hreorg hback =>
    .postReorg (symEvalStmtITree_congr_noCalls hno heval') hlen₀ hlen hreorg hback
  | .congr heval' heq => .congr (symEvalStmtITree_congr_noCalls hno heval') heq
termination_by structural heval

private theorem symEvalContITree_congr_noCalls {E : Effect} {prog₀ prog₁ : LLBCSharp.Prog}
    {fnEnv₀ fnEnv₁ : LLBCSharp.FnEnv E} {S₀ S : List (LLBCSharp.Outcome × LLBCSharp.State)}
    {s₁ : LLBCSharp.Stmt} {R : Type} {K K₀ : List (LLBCSharp.ContITree E R)}
    (hno : ∀ fn, s₁.callsFun? fn = Bool.false)
    (hcont : LLBCSharp.SymEvalContITree prog₀ fnEnv₀ S₀ s₁ S K K₀) :
    LLBCSharp.SymEvalContITree prog₁ fnEnv₁ S₀ s₁ S K K₀ :=
  match hcont with
  | .nil s₁ => .nil s₁
  | .consUnit heval₁ hrest =>
    .consUnit (symEvalStmtITree_congr_noCalls hno heval₁) (symEvalContITree_congr_noCalls hno hrest)
  | .consNonUnit hr hrest => .consNonUnit hr (symEvalContITree_congr_noCalls hno hrest)
termination_by structural hcont

private theorem symEvalLoopContITree_congr_noCalls {E : Effect} {prog₀ prog₁ : LLBCSharp.Prog}
    {fnEnv₀ fnEnv₁ : LLBCSharp.FnEnv E} {S_exit S : List (LLBCSharp.Outcome × LLBCSharp.State)}
    {s : LLBCSharp.Stmt} {R : Type} {K K_exit : List (LLBCSharp.ContITree E R)}
    (hno : ∀ fn, s.callsFun? fn = Bool.false)
    (hcont : LLBCSharp.SymEvalLoopContITree prog₀ fnEnv₀ S_exit s S K K_exit) :
    LLBCSharp.SymEvalLoopContITree prog₁ fnEnv₁ S_exit s S K K_exit :=
  match hcont with
  | .nil s => .nil s
  | .consBreakInner hrest => .consBreakInner (symEvalLoopContITree_congr_noCalls hno hrest)
  | .consBreakOuter hrest => .consBreakOuter (symEvalLoopContITree_congr_noCalls hno hrest)
  | .consContinueInner hloop hrest =>
    .consContinueInner
      (symEvalStmtITree_congr_noCalls (fun fn => by simpa [LLBCSharp.Stmt.callsFun?] using hno fn) hloop)
      (symEvalLoopContITree_congr_noCalls hno hrest)
  | .consContinueOuter hrest => .consContinueOuter (symEvalLoopContITree_congr_noCalls hno hrest)
  | .consPanic hrest => .consPanic (symEvalLoopContITree_congr_noCalls hno hrest)
  | .consReturn hrest => .consReturn (symEvalLoopContITree_congr_noCalls hno hrest)
termination_by structural hcont

end

private theorem borrowChecksSem_congr_prog_noCalls {E : Effect} {prog₀ prog₁ : LLBCSharp.Prog}
    {fnEnv₀ fnEnv₁ : LLBCSharp.FnEnv E} {fd : LLBCSharp.FunDecl} {fnSem : LLBCSharp.FnSem E}
    (hno : fd.body.calledFuns = [])
    (_hnosh : fd.params.any (fun (_, τ) => τ.hasShrBorrows) = Bool.false)
    (h : LLBCSharp.BorrowChecksSem prog₀ fnEnv₀ fd fnSem) :
    LLBCSharp.BorrowChecksSem prog₁ fnEnv₁ fd fnSem := by
  have hnc : ∀ fn, fd.body.callsFun? fn = Bool.false := by
    intro fn
    cases hc : fd.body.callsFun? fn
    · rfl
    · have hm := LLBCSharp.Stmt.callsFun?_mem_calledFuns _ fn hc
      rw [hno] at hm; cases hm
  rcases h with ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hlen, hpr, hrr, hfn, hbr, hflat⟩
  exact ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit,
    symEvalStmtITree_congr_noCalls hnc heval, hlen, hpr, hrr, hfn, hbr, hflat⟩

end SoundnessInArcDemo

local macro "llbc_conv_simp" : conv =>
  `(conv|
    simp [LeanDev.ITree.bind_ret, LeanDev.ITree.bind_later, LeanDev.ITree.bind_vis,
      LeanDev.ITree.bind_ret_right, LeanDev.ITree.bind_assoc,
      LLBCSharp.applyAssignITree, LLBCSharp.applyCallSymbolicITree,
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
      Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false,
      _root_.and_self, decide_eq_true_eq,
      LLBCSharp.bindValSymsValITree, LLBCSharp.EvalArgsListITree,
      LLBCSharp.bindCallBacksFor, LLBCSharp.FunDecl.nestedInnerRegions,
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
      LLBCSharp.FunDecl.initSymState, LLBCSharp.FunDecl.initAbs, LLBCSharp.FunDecl.extLoanCount,
      LLBCSharp.Ty.projLoanCount, LLBCSharp.Ty.projSymCount,
      LLBCSharp.Val.isBot,
      LLBCSharp.withStateIf, LLBCSharp.projStateIfNeeded, LLBCSharp.Ty.hasUnfoldableRef,
      LLBCSharp.Val.substSym, LLBCSharp.RegionAbs.substSym, LLBCSharp.Val.true,
      LLBCSharp.SemEnv.getVar_setVar, LLBCSharp.SemEnv.getVar_setBack,
      LLBCSharp.SemEnv.getBack_setBack, LLBCSharp.SemEnv.getBack_setVar,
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
      Var.of, List.isEmpty, List.foldl, List.foldr, List.map, List.zip, List.zipWith, List.any, ↓reduceIte])

private theorem cast_cast_eq {α β : Type} (h1 : α = β) (h2 : β = α) (x : α) :
    cast h2 (cast h1 x) = x := by
  subst h1; rfl

private theorem wp_arc_new_extern {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (τ : LLBC.Ty) (name : String) (hv : LLBC.DataVal)
    (x : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ))
    (harg : LLBCSharp.ofDataVal (LLBCSharp.toSymbolicTy τ) hv = some x)
    (hx_hv : LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) x = hv)
    (hval : LLBCSharp.DataValHasTy hv (LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy τ))) :
    ⊢@{IProp GF}
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        ((arcNewExternOf τ name).fSem [hv])
        (fun res => iprop(∃ p : Nat × Nat,
          ⌜res = (.adt "Arc" (.prod (.nat p.1) (.nat p.2)), [])⌝ ∗
          ArcCtx τ p.1 hv)) := by
  have hot :
      LLBCSharp.ofDataTuple
        (List.map Prod.snd (arcNewSigOf τ name).toSymbolicStub.params) [hv] = some x := by
    dsimp only [arcNewSigOf, LLBC.FunSig.toSymbolicStub, List.map, Prod.snd, LLBCSharp.ofDataTuple]
    exact harg
  dsimp only [arcNewExternOf, ExternFun.ofFnLean, LLBCSharp.wrapFnToSem]
  rw [hot]
  dsimp only
  unfold LeanDev.ITree.Iris.wp
  erw [LeanDev.ITree.Iris.wpWith_bind_eq]
  dsimp only [arcNewFnOf]
  have hret_eq :
      (Nat × Nat) =
        LLBCSharp.EraseReturn (E := SpecE) (arcNewSigOf τ name).toSymbolicStub := by
    rw [LLBCSharp.EraseReturn]
    simp [LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
      arcSpec, LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy, LLBC.AdtSpec.model, LLBC.ModelTy.LeanTy]
  erw [wpWith_cast_ret _ hret_eq]
  iapply (wpWith_arc_new (arcMagicSpecsIn_arcDemo fnEnv γt) τ x _ (hx_hv.symm ▸ hval))
  iintro %p #Hctx
  rw [LeanDev.ITree.Iris.wpWith_ret]
  imodintro
  iexists p
  isplitl []
  · ipureintro
    dsimp only [LLBCSharp.wrapReturnData]
    rw [dite_eq_right (fun hbad => by
      simp [LLBCSharp.FunDecl.hasMutSignature, arcSpec] at hbad)]
    erw [cast_cast_eq]
    rfl
  · rw [hx_hv]; iexact Hctx

private theorem wp_arc_clone_extern {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (τ : LLBC.Ty) (name : String) (p : Nat × Nat) (hv : LLBC.DataVal)
    (hval : LLBCSharp.DataValHasTy hv (LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy τ)))
    (hnb : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false := by decide) :
    ArcCtx τ p.1 hv -∗
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        ((arcCloneExternOf τ name).fSem [.adt "Arc" (.prod (.nat p.1) (.nat p.2))])
        (fun res => iprop(∃ p' : Nat × Nat,
          ⌜res = (.adt "Arc" (.prod (.nat p'.1) (.nat p'.2)), []) ∧ p'.1 = p.1⌝ ∗
          ArcCtx τ p'.1 hv)) := by
  iintro #Hctx
  have harc_nb : (arcSpec τ).hasBorrows = Bool.false := by
    dsimp only [arcSpec, LLBC.AdtSpec.hasBorrows, LLBC.AdtSpec.regionArgs,
      LLBC.AdtSpec.typeArgs, LLBC.TyList.hasBorrows]
    rw [Bool.false_or, Bool.or_false, ← hasBorrows_toSymbolicTy τ]
    exact hnb
  have harc_mut : (arcSpec τ).hasMutBorrowsIn (arcSpec τ).allRegions = Bool.false :=
    hasMutBorrows_false_of_hasBorrows_false (τ := .adt (arcSpec τ)) harc_nb
  have hf :
      (arcCloneExternOf τ name).fSem [.adt "Arc" (.prod (.nat p.1) (.nat p.2))] =
        ITree.bind (arcCloneFnOf τ name p) (fun res =>
          .ret (LLBCSharp.wrapReturnData (arcCloneSigOf τ name).toSymbolicStub res)) := rfl
  rw [hf]
  unfold LeanDev.ITree.Iris.wp
  erw [LeanDev.ITree.Iris.wpWith_bind_eq]
  dsimp only [arcCloneFnOf]
  have hclone_nomut : (arcCloneSigOf τ name).toSymbolicStub.hasMutSignature = Bool.false := by
    dsimp only [arcCloneSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
      LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows, List.map, List.any]
    rw [show (arcSpec τ).hasMutBorrowsIn (arcSpec τ).allRegions = Bool.false from harc_mut]
    rfl
  simp only [hclone_nomut, ↓reduceDIte]
  have hret_eq :
      (Nat × Nat) =
        LLBCSharp.EraseReturn (E := SpecE) (arcCloneSigOf τ name).toSymbolicStub := by
    rw [LLBCSharp.EraseReturn]
    simp only [LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
      LLBCSharp.Ty.hasMutBorrows, List.map, List.any, harc_mut, LLBCSharp.toSymbolicTy,
      LLBCSharp.eraseTy, arcSpec, LLBC.AdtSpec.model, LLBC.ModelTy.LeanTy,
      Bool.or_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  erw [wpWith_cast_ret _ hret_eq]
  iapply (wpWith_arc_clone (arcMagicSpecsIn_arcDemo fnEnv γt) τ p hv hval) $$ Hctx
  iintro %p' %hp' #Hctx'
  rw [LeanDev.ITree.Iris.wpWith_ret]
  imodintro
  iexists p'
  isplitl []
  · ipureintro
    refine ⟨?_, hp'⟩
    dsimp only [LLBCSharp.wrapReturnData]
    rw [dite_eq_right (fun hbad => by
      simp only [LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
        LLBCSharp.Ty.hasMutBorrows, List.map, List.any, LLBCSharp.toSymbolicTy,
        harc_mut, Bool.or_false] at hbad
      cases hbad)]
    erw [cast_cast_eq]
    rfl
  · rw [hp']; iexact Hctx'

private theorem wp_arc_deref_extern {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (τ : LLBC.Ty) (hnb : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String) (p : Nat × Nat) (hv : LLBC.DataVal)
    (hval : LLBCSharp.DataValHasTy hv (LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy τ))) :
    ArcCtx τ p.1 hv -∗
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        ((arcDerefExternOf τ hnb name).fSem [.adt "Arc" (.prod (.nat p.1) (.nat p.2))])
        (fun res => iprop(⌜res = (hv, [])⌝)) := by
  iintro #Hctx
  have harc_nb : (arcSpec τ).hasBorrows = Bool.false := by
    dsimp only [arcSpec, LLBC.AdtSpec.hasBorrows, LLBC.AdtSpec.regionArgs,
      LLBC.AdtSpec.typeArgs, LLBC.TyList.hasBorrows]
    rw [Bool.false_or, Bool.or_false, ← hasBorrows_toSymbolicTy τ]
    exact hnb
  have harc_mut : (arcSpec τ).hasMutBorrowsIn (arcSpec τ).allRegions = Bool.false :=
    hasMutBorrows_false_of_hasBorrows_false (τ := .adt (arcSpec τ)) harc_nb
  have hf :
      (arcDerefExternOf τ hnb name).fSem [.adt "Arc" (.prod (.nat p.1) (.nat p.2))] =
        ITree.bind (arcDerefFnOf τ hnb name p) (fun res =>
          .ret (LLBCSharp.wrapReturnData (arcDerefSigOf τ name).toSymbolicStub res)) := rfl
  rw [hf]
  unfold LeanDev.ITree.Iris.wp
  erw [LeanDev.ITree.Iris.wpWith_bind_eq]
  dsimp only [arcDerefFnOf]
  have hret_eq :
      LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ) =
        LLBCSharp.EraseReturn (E := SpecE) (arcDerefSigOf τ name).toSymbolicStub := by
    rw [LLBCSharp.EraseReturn]
    simp only [LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
      LLBCSharp.Ty.hasMutBorrows, List.map, List.any, LLBCSharp.toSymbolicTy, harc_mut,
      hasMutBorrows_false_of_hasBorrows_false hnb, Bool.or_false,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  erw [wpWith_cast_ret _ hret_eq]
  iapply (wpWith_arc_deref (arcMagicSpecsIn_arcDemo fnEnv γt) τ p hv hval) $$ Hctx
  iintro %x %hx
  rw [LeanDev.ITree.Iris.wpWith_ret]
  imodintro
  ipureintro
  dsimp only [LLBCSharp.wrapReturnData]
  rw [dite_eq_right (fun hbad => by
    simp only [LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
      LLBCSharp.Ty.hasMutBorrows, List.map, List.any, LLBCSharp.toSymbolicTy, harc_mut,
      hasMutBorrows_false_of_hasBorrows_false hnb, Bool.or_false] at hbad
    cases hbad)]
  erw [cast_cast_eq]
  change (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) x, []) = (hv, [])
  rw [toDataValD_eraseTyToData] at hx
  rw [hx]

private theorem wp_arc_drop_extern {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (τ : LLBC.Ty) (name : String) (p : Nat × Nat) (hv : LLBC.DataVal)
    (hval : LLBCSharp.DataValHasTy hv (LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy τ))) :
    ArcCtx τ p.1 hv -∗
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        ((arcDropExternOf τ name).fSem [.adt "Arc" (.prod (.nat p.1) (.nat p.2))])
        (fun res => iprop(⌜res = (.lit .unit, [])⌝)) := by
  iintro #Hctx
  have hf :
      (arcDropExternOf τ name).fSem [.adt "Arc" (.prod (.nat p.1) (.nat p.2))] =
        ITree.bind (arcDropFnOf τ name p) (fun res =>
          .ret (LLBCSharp.wrapReturnData (arcDropSigOf τ name).toSymbolicStub res)) := rfl
  rw [hf]
  unfold LeanDev.ITree.Iris.wp
  erw [LeanDev.ITree.Iris.wpWith_bind_eq]
  dsimp only [arcDropFnOf]
  have hret_eq :
      Unit =
        LLBCSharp.EraseReturn (E := SpecE) (arcDropSigOf τ name).toSymbolicStub := by
    rw [LLBCSharp.EraseReturn]
    simp [LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature, arcSpec,
      LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy]
  erw [wpWith_cast_ret _ hret_eq]
  iapply (wpWith_arc_drop (arcMagicSpecsIn_arcDemo fnEnv γt) τ p hv hval) $$ Hctx
  imodintro
  rw [LeanDev.ITree.Iris.wpWith_ret]
  imodintro
  ipureintro
  dsimp only [LLBCSharp.wrapReturnData]
  rw [dite_eq_right (fun hbad => by
    simp [LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows,
      LLBCSharp.toSymbolicTy, arcSpec] at hbad)]
  rfl

private theorem wp_arc_try_unwrap_extern {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (τ : LLBC.Ty) (hnb : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String) (p : Nat × Nat) (hv : LLBC.DataVal)
    (hval : LLBCSharp.DataValHasTy hv (LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy τ))) :
    ArcCtx τ p.1 hv -∗
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        ((arcTryUnwrapExternOf τ name).fSem [.adt "Arc" (.prod (.nat p.1) (.nat p.2))])
        (fun res =>
          iprop(⌜res = (.inl hv, [])⌝ ∨
            (∃ p' : Nat × Nat,
              ⌜res = (.inr (.adt "Arc" (.prod (.nat p'.1) (.nat p'.2))), []) ∧ p'.1 = p.1⌝ ∗
              ArcCtx τ p'.1 hv))) := by
  iintro #Hctx
  have hf :
      (arcTryUnwrapExternOf τ name).fSem [.adt "Arc" (.prod (.nat p.1) (.nat p.2))] =
        ITree.bind (arcTryUnwrapFnOf τ name p) (fun res =>
          .ret (LLBCSharp.wrapReturnData (arcTryUnwrapSigOf τ name).toSymbolicStub res)) := rfl
  rw [hf]
  unfold LeanDev.ITree.Iris.wp
  erw [LeanDev.ITree.Iris.wpWith_bind_eq]
  dsimp only [arcTryUnwrapFnOf]
  have hret_eq :
      (LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ) ⊕ (Nat × Nat)) =
        LLBCSharp.EraseReturn (E := SpecE) (arcTryUnwrapSigOf τ name).toSymbolicStub := by
    rw [LLBCSharp.EraseReturn]
    simp [LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
      LLBCSharp.Ty.hasMutBorrows, hasMutBorrows_false_of_hasBorrows_false hnb,
      arcSpec, LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy, LLBC.AdtSpec.model, LLBC.ModelTy.LeanTy]
  erw [wpWith_cast_ret _ hret_eq]
  iapply (wpWith_arc_try_unwrap (arcMagicSpecsIn_arcDemo fnEnv γt) τ p hv hval) $$ Hctx
  · iintro %x %hx
    rw [LeanDev.ITree.Iris.wpWith_ret]
    imodintro
    ileft; ipureintro
    dsimp only [LLBCSharp.wrapReturnData]
    rw [dite_eq_right (fun hbad => by
      simp [LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows,
        LLBCSharp.toSymbolicTy, hasMutBorrows_false_of_hasBorrows_false hnb, arcSpec] at hbad)]
    erw [cast_cast_eq]
    change (LLBCSharp.toDataVal (.sum (LLBCSharp.toSymbolicTy τ) (.adt (arcSpec τ))) (.inl x), []) =
      (.inl hv, [])
    dsimp only [LLBCSharp.toDataVal]
    rw [toDataValD_eraseTyToData] at hx
    rw [hx]
  · iintro %p' %hp' #Hctx'
    rw [LeanDev.ITree.Iris.wpWith_ret]
    imodintro
    iright; iexists p'
    isplitl []
    · ipureintro
      refine ⟨?_, hp'⟩
      dsimp only [LLBCSharp.wrapReturnData]
      rw [dite_eq_right (fun hbad => by
        simp [LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows,
          LLBCSharp.toSymbolicTy, hasMutBorrows_false_of_hasBorrows_false hnb, arcSpec] at hbad)]
      erw [cast_cast_eq]
      rfl
    · rw [hp']; iexact Hctx'

/-! ## Section 5: Demo 1 — `Arc<Mutex<Int>>` + Joinable `thread::spawn` (`arc_mutex_joinable_adequate`) -/

section Demo1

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
          ⌜∃ n : Int, res.1 = .lit (.int n)⌝ ∗
          ⌜res.2 = []⌝ ∗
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
        .ret (.lit (.int r.1), [fun _ => ITree.bind (r.2 ()) fun v => .ret [.lit (.int v)]]) := rfl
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
    isplit; · ipureintro; rfl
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
        (fun res => iprop(⌜res.1 = .lit (.int 130)⌝ ∗ ⌜res.2 = []⌝)) := by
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
        .ret (.lit (.int r.1), [fun _ => ITree.bind (r.2 ()) fun v => .ret [.lit (.int v)]]) := rfl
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
    imodintro
    ipureintro; exact ⟨rfl, rfl⟩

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
    {Ψ : (LLBC.DataVal × List (LLBCSharp.BackClosure SpecE)) → IProp GF}
    {ρ lhs rv v bot n cont ρ_sym} :
    (∀ k : LLBCSharp.SemEnv SpecE → ITree (BaseE ⊕ₑ SpecE) (LLBC.DataVal × List (LLBCSharp.BackClosure SpecE)),
      ⌜k = cont⌝ -∗
      wpWith M Co Φ (LLBCSharp.applyAssignITree ρ lhs rv v bot n k ρ_sym) Ψ) ⊢
      wpWith M Co Φ (LLBCSharp.applyAssignITree ρ lhs rv v bot n cont ρ_sym) Ψ := by
  iintro H; iapply H; ipureintro; rfl

private theorem wpWith_applyCall_abs {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {M : MagicSpecs GF SpecE} {Co : CoPset} {Φ : IProp GF}
    {Ψ : (LLBC.DataVal × List (LLBCSharp.BackClosure SpecE)) → IProp GF}
    {fnEnv : LLBCSharp.FnEnv SpecE} {ρ lhs fn args sig abs sym bot n cont ρ_sym} :
    (∀ k : LLBCSharp.SemEnv SpecE → ITree (BaseE ⊕ₑ SpecE) (LLBC.DataVal × List (LLBCSharp.BackClosure SpecE)),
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
       LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows,
       LLBCSharp.toSymbolicTy, LLBCSharp.toSymbolicFunDecl, LLBCSharp.toSymbolicVarTy,
       LLBCSharp.identKey,
       LLBCSharp.FunDecl.initSymState, LLBCSharp.FunDecl.initAbs,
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
       List.range', List.foldl, List.foldr, List.map, List.zip, List.zipWith, List.any, ↓reduceIte]))

private theorem amjMain_params : (LLBCSharp.toSymbolicFunDecl amjMainDecl).params = [] := rfl
private theorem amjMain_regions : (LLBCSharp.toSymbolicFunDecl amjMainDecl).regions = [] := rfl
private theorem amjMain_retVar : (LLBCSharp.toSymbolicFunDecl amjMainDecl).retVar = amjRet := rfl
private theorem amjMain_retTy : (LLBCSharp.toSymbolicFunDecl amjMainDecl).retTy = .int := rfl
private theorem amjMain_hasMut : (LLBCSharp.toSymbolicFunDecl amjMainDecl).hasMutSignature = Bool.false := rfl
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
private theorem amjWorker_hasMut : (LLBCSharp.toSymbolicFunDecl amjWorkerDecl).hasMutSignature = Bool.false := rfl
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
    (LLBCSharp.toSymbolicFunDecl amjUnwrapReadInrDecl).hasMutSignature = Bool.false := rfl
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
    (LLBCSharp.toSymbolicFunDecl amjUnwrapReadDecl).hasMutSignature = Bool.false := rfl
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
    (LLBCSharp.toSymbolicFunDecl amjBumpJoinUnwrapDecl).hasMutSignature = Bool.false := rfl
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
  unless c.toString.endsWith "casesOn" || (c.toString.splitOn "match_").length > 1 do
    failure

open Lean Elab Tactic in
elab "amj_progress " tac:tactic : tactic => do
  let tgt0 ← instantiateMVars (← getMainTarget)
  evalTactic tac
  let tgt1 ← instantiateMVars (← getMainTarget)
  if tgt0 == tgt1 then
    failure
end AmjHeadGuards

local macro "amj_step_conv" : conv =>
  `(conv|
    ((try dsimp only [AMJ_ENV, AMJ_R, AMJ_RM, AMJ_BUMP, AMJ_DU, AMJ_RET_W,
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
       | (amj_guard_beta_let; amj_progress amj_dsimp_wp)
       | (amj_guard_head ITree.bind;
          (first
            | rw [LeanDev.ITree.bind_ret]
            | rw [ITree_bind_pure]
            | (iapply wpWith_bind_abs; iintro %k_adv %hk_adv;
               amj_step_wp_lhs_conv;
               (first | rw [LeanDev.ITree.bind_ret] | rw [ITree_bind_pure]);
               (try amj_dsimp_wp); (try simp only [hk_adv]); (try clear hk_adv k_adv))))
       | (amj_guard_head Bind.bind;
          iapply wpWith_bind_abs; iintro %k_adv %hk_adv;
          amj_step_wp_lhs_conv;
          (first | rw [LeanDev.ITree.bind_ret] | rw [ITree_bind_pure]);
          (try amj_dsimp_wp); (try simp only [hk_adv]); (try clear hk_adv k_adv))
       | (amj_guard_head LLBCSharp.bindValSymsValITree;
          iapply wpWith_bindValSymsVal_abs; iintro %k_adv %hk_adv;
          amj_step_wp_conv; (try simp only [hk_adv]); (try clear hk_adv k_adv))
       | (amj_guard_head LLBCSharp.applyAssignITree;
          iapply wpWith_applyAssign_abs; iintro %k_adv %hk_adv;
          amj_step_wp_conv; (try simp only [hk_adv]); (try clear hk_adv k_adv))
       | (amj_guard_head ite; (first | iapply (wpWith_if_pos (by decide)) | iapply (wpWith_if_neg (by decide))))
       | (amj_guard_head ITree.ret; iapply wpWith_ret_wp)
       | (amj_guard_head Pure.pure; iapply wpWith_pure_wp)
       | (amj_guard_head LLBCSharp.translatePlaceITree; amj_progress amj_step_wp_conv)
       | (amj_guard_head LLBCSharp.translatePlaceUpdateITree; amj_progress amj_step_wp_conv)
       | (amj_guard_head LLBCSharp.applyReorgEndAbsITree; amj_progress amj_step_wp_conv)
       | (amj_guard_head LLBCSharp.applyReorgEndShrLoanITree; amj_progress amj_step_wp_conv)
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
        (fun res => iprop(⌜res = (.unit, [])⌝ ∗
          CancelableInvariant.own γ_u (1 : Qp).half ∗
          (γ_c1 ↪VAR{.own (1 : Qp).half} (7 : Int)))) := by
  iintro #Harc #Hcinv Ho_u Hc1
  unfold LeanDev.ITree.Iris.wp
  erw [LeanDev.ITree.Iris.wpWith_bind_eq]
  try iapply wpWith_hold_applyAssign
  conv => arg 2; arg 4; amj_conv_simp
  try dsimp only [holdITree]
  try iapply wpWith_hold_applyCall
  itree_steps
  conv => arg 2; arg 4; amj_conv_simp
  try dsimp only [holdITree]
  try rw [show amjExternFnEnv "arc_deref_am" = some arcDerefAmExtern.fSem from rfl]
  itree_steps
  wp_bind
  wp_apply (wp_arc_deref_extern fnEnv γt (.adt (mutexSpec .int)) rfl "arc_deref_am"
      (arcid, cid) (.adt "Mutex" (.nat mid)) (.adt rfl (.nat mid))) $$ Harc
  iintro %r_d %hres
  subst hres
  dsimp only
  itree_steps
  conv => arg 2; arg 4; amj_prep_conv
  try (first | iapply wpWith_hold_applyCall | iapply wpWith_hold_applyAssign)
  conv => arg 2; arg 4; amj_step_conv
  try dsimp only [holdITree]
  try rw [show amjExternFnEnv "mutex_with_lock_bump" = some mutexWithLockBumpAmExtern.fSem from rfl]
  itree_steps
  wp_bind
  have hbump := wp_amj_bump (hlc := hlc) (GF := GF) fnEnv γt mid γ_u γ_c1 γ_c2 γ_sum (1 : Qp).half true 7
  simp only [↓reduceIte] at hbump
  wp_apply hbump $$ Hcinv Ho_u Hc1
  iintro %res ⟨%_, %_, Ho_u, Hc1'⟩
  rcases res with ⟨rv, bs⟩
  itree_steps
  conv => arg 2; arg 4; amj_prep_conv
  try (first | iapply wpWith_hold_applyCall | iapply wpWith_hold_applyAssign)
  conv => arg 2; arg 4; amj_step_conv
  try dsimp only [holdITree]
  try rw [show amjExternFnEnv "arc_drop_am" = some arcDropAmExtern.fSem from rfl]
  itree_steps
  wp_bind
  wp_apply (wp_arc_drop_extern fnEnv γt (.adt (mutexSpec .int)) "arc_drop_am"
      (arcid, cid) (.adt "Mutex" (.nat mid)) (.adt rfl (.nat mid))) $$ Harc
  iintro %r_dr %h_dr
  subst h_dr
  try dsimp only
  itree_steps
  try (conv => arg 2; arg 4; amj_prep_conv)
  try (first | iapply wpWith_hold_applyCall | iapply wpWith_hold_applyAssign)
  try (conv => arg 2; arg 4; amj_step_conv)
  try dsimp only [holdITree]
  try itree_steps
  try imodintro
  isplit; · ipureintro; trivial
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
        (fun r => iprop(⌜r.1 = .lit (.int 130)⌝ ∗ ⌜r.2 = []⌝)) := by
  intro P_m L_m
  iintro #Harc_rem #Hcinv_m Ho_u_full Hc1' Hc2'
  unfold LeanDev.ITree.Iris.wp
  erw [LeanDev.ITree.Iris.wpWith_bind_eq]
  try iapply wpWith_hold_applyAssign
  conv => arg 2; arg 4; amj_conv_simp
  try dsimp only [holdITree]
  try iapply wpWith_hold_applyCall
  itree_steps
  conv => arg 2; arg 4; amj_conv_simp
  try dsimp only [holdITree]
  try rw [show amjExternFnEnv "arc_deref_am" = some arcDerefAmExtern.fSem from rfl]
  itree_steps
  wp_bind
  wp_apply (wp_arc_deref_extern fnEnv γt (.adt (mutexSpec .int)) rfl "arc_deref_am"
      p_rem (.adt "Mutex" (.nat mid)) (.adt rfl (.nat mid))) $$ Harc_rem
  iintro %r_d2 %hr_d2
  subst hr_d2
  dsimp only
  itree_steps
  conv => arg 2; arg 4; amj_prep_conv
  try (first | iapply wpWith_hold_applyCall | iapply wpWith_hold_applyAssign)
  conv => arg 2; arg 4; amj_step_conv
  try dsimp only [holdITree]
  try rw [show amjExternFnEnv "mutex_with_lock_bump" = some mutexWithLockBumpAmExtern.fSem from rfl]
  itree_steps
  wp_bind
  wp_apply (wp_amj_read_130 fnEnv γt mid γ_u γ_c1 γ_c2 γ_sum (1 : Qp)) $$ Hcinv_m Ho_u_full Hc1' Hc2'
  iintro %res_r ⟨%hr1, %hr2⟩
  rcases res_r with ⟨rr_v, rr_bs⟩
  dsimp only at hr1 hr2
  subst hr1; subst hr2
  itree_steps
  conv => arg 2; arg 4; amj_prep_conv
  try (first | iapply wpWith_hold_applyCall | iapply wpWith_hold_applyAssign)
  conv => arg 2; arg 4; amj_step_conv
  try dsimp only [holdITree]
  try rw [show amjExternFnEnv "arc_drop_am" = some arcDropAmExtern.fSem from rfl]
  itree_steps
  wp_bind
  wp_apply (wp_arc_drop_extern fnEnv γt (.adt (mutexSpec .int)) "arc_drop_am"
      p_rem (.adt "Mutex" (.nat mid)) (.adt rfl (.nat mid))) $$ Harc_rem
  iintro %r_dr2 %h_dr2
  subst h_dr2
  try dsimp only
  itree_steps
  try (conv => arg 2; arg 4; amj_prep_conv)
  try (first | iapply wpWith_hold_applyCall | iapply wpWith_hold_applyAssign)
  try (conv => arg 2; arg 4; amj_step_conv)
  try dsimp only [holdITree]
  try itree_steps
  try imodintro
  ipureintro; simp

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
        (fun r => iprop(⌜r.1 = .lit (.int 130)⌝ ∗ ⌜r.2 = []⌝)) := by
  intro P_m L_m
  iintro #Harc #Hcinv_m Ho_u_full Hc1' Hc2'
  unfold LeanDev.ITree.Iris.wp
  erw [LeanDev.ITree.Iris.wpWith_bind_eq]
  conv => arg 2; arg 4; amj_conv_simp
  try rw [show (LLBCSharp.buildFnEnv [("amj_unwrap_read_inr", amjUnwrapReadInrSem)] amjExternFnEnv)
      "arc_try_unwrap_am" = some arcTryUnwrapAmExtern.fSem from rfl]
  itree_steps
  wp_bind
  wp_apply (wp_arc_try_unwrap_extern fnEnv γt (.adt (mutexSpec .int)) rfl "arc_try_unwrap_am"
      (arcid, cid) (.adt "Mutex" (.nat mid)) (.adt rfl (.nat mid))) $$ Harc
  iintro %r_unw (%h_unw_l | ⟨%p_rem, ⟨%h_unw_r, %hp_rem⟩, #Harc_rem⟩)
  · subst h_unw_l
    try dsimp only
    try imodintro
    try unfold LeanDev.ITree.Iris.wp
    try (conv => arg 2; arg 4; amj_prep_conv)
    try (first | iapply wpWith_hold_applyCall | iapply wpWith_hold_applyAssign)
    try (conv => arg 2; arg 4; amj_step_conv)
    try dsimp only [holdITree]
    itree_steps
    try rw [show (LLBCSharp.buildFnEnv [("amj_unwrap_read_inr", amjUnwrapReadInrSem)] amjExternFnEnv)
        "mutex_into_inner" = some mutexIntoInnerIntExtern.fSem from rfl]
    try dsimp only [mutexIntoInnerIntExtern, mutexIntoInnerExtern]
    itree_steps
    try dsimp only [mutexIntoInnerSem, LLBC.eraseTyDataLLBC]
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
    try itree_steps
    try imodintro
    try unfold LeanDev.ITree.Iris.wp
    try (conv => arg 2; amj_prep_conv; amj_step_conv)
    repeat (first | rw [LeanDev.ITree.bind_ret] | rw [ITree_bind_pure] | rw [ITree_pure_eq_ret])
    try (conv => arg 2; amj_prep_conv; amj_step_conv)
    try dsimp only [LLBC.toDataValD]
    try itree_steps
    try imodintro
    ipureintro; simp
  · subst h_unw_r
    try dsimp only
    try itree_steps
    try imodintro
    try unfold LeanDev.ITree.Iris.wp
    try (conv => arg 2; arg 4; amj_prep_conv)
    try (first | iapply wpWith_hold_applyCall | iapply wpWith_hold_applyAssign)
    try (conv => arg 2; arg 4; amj_step_conv)
    try dsimp only [holdITree]
    try rw [show (LLBCSharp.buildFnEnv [("amj_unwrap_read_inr", amjUnwrapReadInrSem)] amjExternFnEnv)
        "amj_unwrap_read_inr" = some amjUnwrapReadInrSem from rfl]
    itree_steps
    wp_bind
    wp_apply (wp_amj_unwrap_read_inr fnEnv γt p_rem mid γ_u γ_c1 γ_c2 γ_sum) $$ Harc_rem Hcinv_m Ho_u_full Hc1' Hc2'
    iintro %res_r ⟨%hr1, %hr2⟩
    rcases res_r with ⟨rr_v, rr_bs⟩
    dsimp only at hr1 hr2
    subst hr1; subst hr2
    try imodintro
    try unfold LeanDev.ITree.Iris.wp
    try (conv => arg 2; arg 4; amj_prep_conv; amj_step_conv)
    try rw [ITree_pure_eq_ret]
    try dsimp only [LLBC.toDataValD]
    try itree_steps
    try imodintro
    ipureintro; simp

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
        (fun r => iprop(⌜r.1 = .lit (.int 130)⌝ ∗ ⌜r.2 = []⌝)) := by
  intro P_m L_m
  iintro #Harc #Hcinv_m Ho_u_m Hc2_r Htok_join Hjoin_elim
  unfold LeanDev.ITree.Iris.wp
  erw [LeanDev.ITree.Iris.wpWith_bind_eq]
  conv => arg 2; arg 4; amj_conv_simp
  amj_advance
  try rw [show (LLBCSharp.buildFnEnv [("amj_unwrap_read", amjUnwrapReadSem)] amjExternFnEnv)
      "arc_deref_am" = some arcDerefAmExtern.fSem from rfl]
  itree_steps
  wp_bind
  wp_apply (wp_arc_deref_extern fnEnv γt (.adt (mutexSpec .int)) rfl "arc_deref_am"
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
  iintro %res_b ⟨%_, %_, Ho_u_m', Hc2'⟩
  rcases res_b with ⟨rb_v, rb_bs⟩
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
  itree_steps
  wp_bind
  wp_apply (wp_amj_unwrap_read fnEnv γt arcid cid mid γ_u γ_c1 γ_c2 γ_sum) $$
    Harc Hcinv_m Ho_u_full Hc1' Hc2'
  iintro %res_u ⟨%hru1, %hru2⟩
  rcases res_u with ⟨ru_v, ru_bs⟩
  dsimp only at hru1 hru2
  subst hru1; subst hru2
  itree_steps
  amj_advance
  try imodintro
  ipureintro; simp

theorem wp_amj_main {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (hworker : fnEnv "amj_worker" = some amjWorkerSem) :
    ⊢@{IProp GF}
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (amjMainSem []) (fun r => iprop(⌜r.1 = .lit (.int 130)⌝)) := by
  istart
  unfold LeanDev.ITree.Iris.wp
  erw [LeanDev.ITree.Iris.wpWith_bind_eq]
  -- 1. mutex_new(100)
  conv => arg 2; arg 4; amj_conv_simp
  try rw [show amjExternFnEnv "mutex_new" = some mutexNewIntExtern.fSem from rfl]
  try dsimp only [mutexNewIntExtern, mutexNewExtern]
  itree_steps
  try dsimp only [mutexNewSem, LLBC.eraseTyDataLLBC]
  wp_bind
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
  try rw [show amjExternFnEnv "arc_new_am" = some arcNewAmExtern.fSem from rfl]
  itree_steps
  wp_bind
  wp_apply (wp_arc_new_extern fnEnv γt (.adt (mutexSpec .int)) "arc_new_am"
      (.adt "Mutex" (.nat mid)) mid rfl rfl (.adt rfl (.nat mid)))
  iintro %r_nw ⟨%p0, %hr_nw, #Harc⟩
  subst hr_nw
  try dsimp only
  itree_steps
  -- 4. arc_clone_am(p0)
  amj_advance
  try rw [show amjExternFnEnv "arc_clone_am" = some arcCloneAmExtern.fSem from rfl]
  itree_steps
  wp_bind
  wp_apply (wp_arc_clone_extern fnEnv γt (.adt (mutexSpec .int)) "arc_clone_am"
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
      (Φ₁ := fun res => iprop(⌜res = (.unit, [])⌝ ∗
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
  itree_steps
  wp_bind
  wp_apply (wp_amj_bump_join_unwrap fnEnv γt p0.1 p0.2 mid jid γ_u γ_c1 γ_c2 γ_sum Φ_child) $$
    Harc Hcinv_m Ho_u_m Hc2_r Htok_join []
  · iintro %opt_r HΦ_c
    rcases opt_r with _ | ⟨r_j⟩
    · irevert HΦ_c; dsimp only [Option.map, Φ_child]; iintro HΦ_c
      iexfalso; iexact HΦ_c
    irevert HΦ_c; dsimp only [Option.map, Φ_child]; iintro HΦ_c
    icases HΦ_c with ⟨Ho_u_w', Hc1'⟩
    iexists r_j; isplit; · ipureintro; rfl
    iframe Ho_u_w' Hc1'
  iintro %res_u ⟨%hru1, %hru2⟩
  rcases res_u with ⟨ru_v, ru_bs⟩
  dsimp only at hru1 hru2
  subst hru1; subst hru2
  itree_steps
  amj_advance
  try imodintro
  ipureintro; simp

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
  · exact mutexNewScope_sound (by decide) (by decide) hadt_mutex rfl
  · exact mutexIntoInnerScope_sound (by decide) hadt_mutex rfl
  · exact mutexWithLockScope_sound (by decide) (by decide) (by decide) rfl rfl hadt_mutex rfl
  · exact arcNew_externFnBodySound (.adt (mutexSpec .int)) (by decide) rfl hadt_arc harc_ms
  · exact arcClone_externFnBodySound (.adt (mutexSpec .int)) rfl hadt_arc harc_ms
  · exact arcDeref_externFnBodySound (.adt (mutexSpec .int)) (by decide) rfl hadt_arc harc_ms
  · exact arcDrop_externFnBodySound (.adt (mutexSpec .int)) rfl hadt_arc harc_ms
  · exact arcTryUnwrap_externFnBodySound (.adt (mutexSpec .int)) (by decide) rfl hadt_arc harc_ms
  · exact arcSpawnJoinable_sound (cbName := "amj_worker") (cb_locals := wfd.locals)
      (cb_retVar := wfd.retVar) (cb_body := wfd.body)
      (τ_Env := arcMutexIntTy) (τ_R := .unit) (name := "spawn_joinable_amj_worker")
      rfl (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide) hadt_jh
  · exact arcJoin_sound (by decide) rfl hadt_jh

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
private theorem amdMain_hasMut : (LLBCSharp.toSymbolicFunDecl amdMainDecl).hasMutSignature = Bool.false := rfl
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
private theorem amdWorker_hasMut : (LLBCSharp.toSymbolicFunDecl amdWorkerDecl).hasMutSignature = Bool.false := rfl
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
    (LLBCSharp.toSymbolicFunDecl amdMainBumpDropDecl).hasMutSignature = Bool.false := rfl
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
       LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows,
       LLBCSharp.toSymbolicTy, LLBCSharp.toSymbolicFunDecl, LLBCSharp.toSymbolicVarTy,
       LLBCSharp.identKey,
       LLBCSharp.FunDecl.initSymState, LLBCSharp.FunDecl.initAbs,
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
       List.range', List.foldl, List.foldr, List.map, List.zip, List.zipWith, List.any, ↓reduceIte]))

local macro "amd_step_conv" : conv =>
  `(conv|
    ((try dsimp only [amdEnv, amdR, amdRm, amdBump, amdDu, amdRetU,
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

private theorem wp_amd_bump {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (mid : Nat) (γ_u : GName) (q_u : Qp) (delta : Int) :
    □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u
        (scopeMutexBody mid (amdMutexPred (GF := GF)) iprop(True)) -∗
      CancelableInvariant.own γ_u q_u -∗
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (mutexWithLockBumpAmExtern.fSem [.adt "Mutex" (.nat mid), .lit (.int delta)])
        (fun res => iprop(∃ v_out : Int, ⌜res = (.lit (.int v_out), [])⌝ ∗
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
                  fun _ => .ret (.lit (.int r.1), []) := by
    dsimp only [mutexWithLockBumpAmExtern, mutexWithLockExtern, ExternFun.ofFnLean,
      LLBCSharp.wrapFnToSem, mutexWithLockSig, LLBC.FunSig.toSymbolicStub]
    rfl
  rw [hwf]
  unfold LeanDev.ITree.Iris.wp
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
        (fun res => iprop(⌜res = (.unit, [])⌝)) := by
  iintro #Harc #Hcinv Ho_u
  unfold LeanDev.ITree.Iris.wp
  erw [LeanDev.ITree.Iris.wpWith_bind_eq]
  try iapply wpWith_hold_applyAssign
  conv => arg 2; arg 4; amd_conv_simp
  try dsimp only [holdITree]
  try iapply wpWith_hold_applyCall
  itree_steps
  conv => arg 2; arg 4; amd_conv_simp
  try dsimp only [holdITree]
  try rw [show amdExternFnEnv "arc_deref_am" = some arcDerefAmExtern.fSem from rfl]
  itree_steps
  wp_bind
  wp_apply (wp_arc_deref_extern fnEnv γt (.adt (mutexSpec .int)) rfl "arc_deref_am"
      (arcid, cid) (.adt "Mutex" (.nat mid)) (.adt rfl (.nat mid))) $$ Harc
  iintro %r_d %hres
  subst hres
  dsimp only
  itree_steps
  conv => arg 2; arg 4; amd_prep_conv
  try (first | iapply wpWith_hold_applyCall | iapply wpWith_hold_applyAssign)
  conv => arg 2; arg 4; amd_step_conv
  try dsimp only [holdITree]
  try rw [show amdExternFnEnv "mutex_with_lock_bump" = some mutexWithLockBumpAmExtern.fSem from rfl]
  itree_steps
  wp_bind
  wp_apply (wp_amd_bump fnEnv γt mid γ_u (1 : Qp).half 5) $$ Hcinv Ho_u
  iintro %res ⟨%v_out, %hres_eq, Ho_u⟩
  subst hres_eq
  itree_steps
  conv => arg 2; arg 4; amd_prep_conv
  try (first | iapply wpWith_hold_applyCall | iapply wpWith_hold_applyAssign)
  conv => arg 2; arg 4; amd_step_conv
  try dsimp only [holdITree]
  try rw [show amdExternFnEnv "arc_drop_am" = some arcDropAmExtern.fSem from rfl]
  itree_steps
  wp_bind
  wp_apply (wp_arc_drop_extern fnEnv γt (.adt (mutexSpec .int)) "arc_drop_am"
      (arcid, cid) (.adt "Mutex" (.nat mid)) (.adt rfl (.nat mid))) $$ Harc
  iintro %r_dr %h_dr
  subst h_dr
  try dsimp only
  itree_steps
  try (conv => arg 2; arg 4; amd_prep_conv)
  try (first | iapply wpWith_hold_applyCall | iapply wpWith_hold_applyAssign)
  try (conv => arg 2; arg 4; amd_step_conv)
  try dsimp only [holdITree]
  try itree_steps
  try (conv => arg 2; arg 4; amd_prep_conv)
  try (first | iapply wpWith_hold_applyCall | iapply wpWith_hold_applyAssign)
  try (conv => arg 2; arg 4; amd_step_conv)
  try dsimp only [holdITree]
  try itree_steps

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
        (fun res => iprop(⌜res = (.unit, [])⌝)) := by
  iintro #Harc #Hcinv Ho_u
  unfold LeanDev.ITree.Iris.wp
  erw [LeanDev.ITree.Iris.wpWith_bind_eq]
  try iapply wpWith_hold_applyAssign
  conv => arg 2; arg 4; amd_conv_simp
  try dsimp only [holdITree]
  try iapply wpWith_hold_applyCall
  itree_steps
  conv => arg 2; arg 4; amd_conv_simp
  try dsimp only [holdITree]
  try rw [show amdExternFnEnv "arc_deref_am" = some arcDerefAmExtern.fSem from rfl]
  itree_steps
  wp_bind
  wp_apply (wp_arc_deref_extern fnEnv γt (.adt (mutexSpec .int)) rfl "arc_deref_am"
      (arcid, cid) (.adt "Mutex" (.nat mid)) (.adt rfl (.nat mid))) $$ Harc
  iintro %r_d %hres
  subst hres
  dsimp only
  itree_steps
  conv => arg 2; arg 4; amd_prep_conv
  try (first | iapply wpWith_hold_applyCall | iapply wpWith_hold_applyAssign)
  conv => arg 2; arg 4; amd_step_conv
  try dsimp only [holdITree]
  try rw [show amdExternFnEnv "mutex_with_lock_bump" = some mutexWithLockBumpAmExtern.fSem from rfl]
  itree_steps
  wp_bind
  wp_apply (wp_amd_bump fnEnv γt mid γ_u (1 : Qp).half 20) $$ Hcinv Ho_u
  iintro %res ⟨%v_out, %hres_eq, Ho_u⟩
  subst hres_eq
  itree_steps
  conv => arg 2; arg 4; amd_prep_conv
  try (first | iapply wpWith_hold_applyCall | iapply wpWith_hold_applyAssign)
  conv => arg 2; arg 4; amd_step_conv
  try dsimp only [holdITree]
  try rw [show amdExternFnEnv "arc_drop_am" = some arcDropAmExtern.fSem from rfl]
  itree_steps
  wp_bind
  wp_apply (wp_arc_drop_extern fnEnv γt (.adt (mutexSpec .int)) "arc_drop_am"
      (arcid, cid) (.adt "Mutex" (.nat mid)) (.adt rfl (.nat mid))) $$ Harc
  iintro %r_dr %h_dr
  subst h_dr
  try dsimp only
  itree_steps
  try (conv => arg 2; arg 4; amd_prep_conv)
  try (first | iapply wpWith_hold_applyCall | iapply wpWith_hold_applyAssign)
  try (conv => arg 2; arg 4; amd_step_conv)
  try dsimp only [holdITree]
  try itree_steps
  try (conv => arg 2; arg 4; amd_prep_conv)
  try (first | iapply wpWith_hold_applyCall | iapply wpWith_hold_applyAssign)
  try (conv => arg 2; arg 4; amd_step_conv)
  try dsimp only [holdITree]
  try itree_steps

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
      | panic =>
        dsimp only [LeanDev.ITree.Iris.wpPre]; erw [LeanDev.ITree.unfold_vis]
        irevert Ht; erw [LeanDev.ITree.Iris.wpWith_vis_panic]; iintro Ht; iapply hp; iexact Ht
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
        (fun r => iprop(⌜r.1 = .lit .unit⌝)) := by
  istart
  unfold LeanDev.ITree.Iris.wp
  conv => arg 2; arg 4; amd_conv_simp
  erw [LeanDev.ITree.Iris.wpWith_bind_eq]
  conv => arg 2; arg 4; amd_conv_simp
  itree_steps
  try rw [show (LLBCSharp.buildFnEnv [("amd_main_bump_drop", amdMainBumpDropSem)] amdExternFnEnv)
      "mutex_new" = some mutexNewIntExtern.fSem from rfl]
  try dsimp only [mutexNewIntExtern, mutexNewExtern]
  itree_steps
  try dsimp only [mutexNewSem, LLBC.eraseTyDataLLBC]
  wp_bind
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
  iapply LeanDev.ITree.Iris.fupd_wpWith
  imod (CancelableInvariant.alloc_cofinite [] ⊤ (userScopeN .@ mid)) with ⟨%γ_u, _, Ho_u_full, Halloc⟩
  imod Halloc $$ %(scopeMutexBody mid (amdMutexPred (GF := GF)) iprop(True)) [Hmod] with #Hcinv_m
  · inext; iunfold scopeMutexBody; ileft; iexists (.lit (.int 10)); iframe Hmod
    iunfold amdMutexPred; iexists 10; ipureintro; rfl
  isplit_half Ho_u_full with Ho_u_w Ho_u_m
  imodintro
  itree_steps
  conv => arg 2; arg 4; amd_prep_conv
  try (first | iapply wpWith_hold_applyCall | iapply wpWith_hold_applyAssign)
  conv => arg 2; arg 4; amd_step_conv
  try dsimp only [holdITree]
  try rw [show (LLBCSharp.buildFnEnv [("amd_main_bump_drop", amdMainBumpDropSem)] amdExternFnEnv)
      "arc_new_am" = some arcNewAmExtern.fSem from rfl]
  itree_steps
  wp_bind
  wp_apply (wp_arc_new_extern fnEnv γt (.adt (mutexSpec .int)) "arc_new_am"
      (.adt "Mutex" (.nat mid)) mid rfl rfl (.adt rfl (.nat mid)))
  iintro %r_nw ⟨%p, %hp_ret, #Harc⟩
  subst hp_ret
  dsimp only
  itree_steps
  conv => arg 2; arg 4; amd_prep_conv
  try (first | iapply wpWith_hold_applyCall | iapply wpWith_hold_applyAssign)
  conv => arg 2; arg 4; amd_step_conv
  try dsimp only [holdITree]
  try iapply wpWith_hold_applyCall
  itree_steps
  conv => arg 2; arg 4; amd_conv_simp
  try dsimp only [holdITree]
  try rw [show (LLBCSharp.buildFnEnv [("amd_main_bump_drop", amdMainBumpDropSem)] amdExternFnEnv)
      "arc_clone_am" = some arcCloneAmExtern.fSem from rfl]
  itree_steps
  wp_bind
  wp_apply (wp_arc_clone_extern fnEnv γt (.adt (mutexSpec .int)) "arc_clone_am"
      p (.adt "Mutex" (.nat mid)) (.adt rfl (.nat mid))) $$ Harc
  iintro %r_cl ⟨%p_cl, ⟨%hp_cl, %hp_cl1⟩, #Harc_cl⟩
  subst hp_cl
  dsimp only
  itree_steps
  conv => arg 2; arg 4; amd_prep_conv
  try (first | iapply wpWith_hold_applyCall | iapply wpWith_hold_applyAssign)
  conv => arg 2; arg 4; amd_step_conv
  try dsimp only [holdITree]
  try rw [show (LLBCSharp.buildFnEnv [("amd_main_bump_drop", amdMainBumpDropSem)] amdExternFnEnv)
      "spawn_detached_amd_worker" = some spawnAmdWorkerExtern.fSem from rfl]
  dsimp only [spawnAmdWorkerExtern, spawnDetachedExtern, ExternFun.ofFnLean, LLBCSharp.wrapFnToSem,
    spawnDetachedSem, spawnDetachedSig, LLBC.FunSig.toSymbolicStub, LLBC.eraseTyDataLLBC]
  itree_steps
  wp_bind
  erw [MagicSpecs.wpWith_specE_call]
  conv => arg 2; arg 1; dsimp only [arcDemoMSpecs]
  iapply (MagicSpecs.ofDomainsFix_extra arcDemoBase (arcSpawnExtra fnEnv) γt)
  dsimp only [arcSpawnExtra, arcSpawnExtraSpecs, magicSpecsOfCont, arcSpawnContTbl]
  simp only [↓reduceIte]
  rw [condContSpec_run]
  simp only [↓reduceIte]
  rw [optContSpec_run, hcb_sem]
  dsimp only [arcSpawnDetachedContSpec]
  imodintro
  isplitl [Ho_u_w]
  · iintro %γt_child
    inext
    iapply (wpWith_wand (Φ₁ := fun res => iprop(⌜res = (.unit, [])⌝)) (Φ_panic := iprop(True)))
    · iintro %_ -; ipureintro; trivial
    · iapply (wpWith_mono_panic _ _ iprop(False) iprop(True) (by iintro H; iexfalso; iexact H))
      erw [show MagicSpecs.ofDomainsFix arcDemoBase (arcSpawnExtra fnEnv) γt_child =
        arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt_child from rfl]
      iapply (wp_amd_worker (GF := GF) fnEnv γt_child p_cl.1 p_cl.2 mid γ_u) $$ Harc_cl Hcinv_m Ho_u_w
  itree_steps
  conv => arg 2; arg 4; amd_prep_conv
  try (first | iapply wpWith_hold_applyCall | iapply wpWith_hold_applyAssign)
  conv => arg 2; arg 4; amd_step_conv
  try dsimp only [holdITree]
  try rw [show (LLBCSharp.buildFnEnv [("amd_main_bump_drop", amdMainBumpDropSem)] amdExternFnEnv)
      "amd_main_bump_drop" = some amdMainBumpDropSem from rfl]
  itree_steps
  wp_bind
  wp_apply (wp_amd_main_bump_drop fnEnv γt p.1 p.2 mid γ_u) $$ Harc Hcinv_m Ho_u_m
  iintro %res_u %hres_u
  subst hres_u
  try dsimp only
  itree_steps
  try (conv => arg 2; arg 4; amd_prep_conv)
  try (first | iapply wpWith_hold_applyCall | iapply wpWith_hold_applyAssign)
  try (conv => arg 2; arg 4; amd_step_conv)
  try dsimp only [holdITree]
  try itree_steps
  try imodintro
  ipureintro; simp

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
  · exact mutexNewScope_sound (by decide) (by decide) hadt_mutex rfl
  · exact mutexWithLockScope_sound (by decide) (by decide) (by decide) rfl rfl hadt_mutex rfl
  · exact arcNew_externFnBodySound (.adt (mutexSpec .int)) (by decide) rfl hadt_arc harc_ms
  · exact arcClone_externFnBodySound (.adt (mutexSpec .int)) rfl hadt_arc harc_ms
  · exact arcDeref_externFnBodySound (.adt (mutexSpec .int)) (by decide) rfl hadt_arc harc_ms
  · exact arcDrop_externFnBodySound (.adt (mutexSpec .int)) rfl hadt_arc harc_ms
  · exact arcSpawnDetached_sound (cbName := "amd_worker") (cb_locals := wfd.locals)
      (cb_retVar := wfd.retVar) (cb_body := wfd.body)
      (τ_Env := arcMutexIntTy) (name := "spawn_detached_amd_worker")
      rfl (by decide) rfl rfl (by decide) (by decide)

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

noncomputable def aaExternFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [ ("atomic_new", atomicNewExtern.fSem), ("atomic_load", atomicLoadExtern.fSem),
      ("atomic_cas", atomicCasExtern.fSem), ("arc_new_aa", arcNewAaExtern.fSem),
      ("arc_clone_aa", arcCloneAaExtern.fSem), ("arc_deref_aa", arcDerefAaExtern.fSem),
      ("arc_drop_aa", arcDropAaExtern.fSem), ("spawn_joinable_aa_worker", spawnAaWorkerExtern.fSem),
      ("join_unit", joinUnitAaExtern.fSem) ] fun _ => none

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
  dsimp only [aa_cas_add]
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
  dsimp only [aa_worker]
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

local macro "aa_step_conv" : conv =>
  `(conv|
    ((try dsimp only [aaCasAddDecl, aaWorkerDecl, aaMainTailDecl, aaMainDecl,
       aaEnv, aaDelta, aaRetA, aaCur, aaDes, aaOk, aaX, aaR, aaRa, aaDu, aaRetU,
       aaAt0, aaA, aaAcl, aaJh, aaOpt, aaRes, arcAtomicTy,
       List.range', List.zip, List.map, List.flatMap, List.foldl, List.foldr]);
     (try simp only [Var.of, TypedVar.name,
       atomicNewExtern_sig, atomicLoadExtern_sig, atomicCasExtern_sig,
       arcNewAaExtern_sig, arcCloneAaExtern_sig, arcDerefAaExtern_sig, arcDropAaExtern_sig,
       spawnAaWorkerExtern_sig, joinUnitAaExtern_sig,
       arcNewSigOf, arcCloneSigOf, arcDerefSigOf, arcDropSigOf,
       atomicNewSig, atomicLoadSig, atomicCasSig, spawnJoinableSig, joinSig,
       LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows,
       LLBCSharp.toSymbolicTy, LLBCSharp.toSymbolicFunDecl, LLBCSharp.toSymbolicVarTy,
       LLBCSharp.identKey,
       LLBCSharp.FunDecl.initSymState, LLBCSharp.FunDecl.initAbs,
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
       List.range', List.foldl, List.foldr, List.map, List.zip, List.zipWith, List.any, ↓reduceIte]);
     (try llbc_conv_simp)))

local macro "aa_advance" : tactic =>
  `(tactic|
    (repeat (first
       | (amj_guard_beta_let; amj_progress (first | (conv => arg 2; arg 4; dsimp +zetaDelta only) | (conv => arg 1; arg 4; dsimp +zetaDelta only)))
       | (amj_guard_head ITree.bind;
          (first
            | rw [LeanDev.ITree.bind_ret]
            | rw [ITree_bind_pure]
            | (iapply wpWith_bind_abs; iintro %k_adv %hk_adv;
               (first | (conv => arg 2; arg 4; arg 1; aa_step_conv) | (conv => arg 1; arg 4; arg 1; aa_step_conv));
               (first | rw [LeanDev.ITree.bind_ret] | rw [ITree_bind_pure]);
               (try (first | (conv => arg 2; arg 4; dsimp +zetaDelta only) | (conv => arg 1; arg 4; dsimp +zetaDelta only)));
               (try simp only [hk_adv]); (try clear hk_adv k_adv))))
       | (amj_guard_head LLBCSharp.bindValSymsValITree;
          iapply wpWith_bindValSymsVal_abs; iintro %k_adv %hk_adv;
          (first | (conv => arg 2; arg 4; aa_step_conv) | (conv => arg 1; arg 4; aa_step_conv));
          (try simp only [hk_adv]); (try clear hk_adv k_adv))
       | (amj_guard_head LLBCSharp.applyAssignITree;
          iapply wpWith_applyAssign_abs; iintro %k_adv %hk_adv;
          (first | (conv => arg 2; arg 4; aa_step_conv) | (conv => arg 1; arg 4; aa_step_conv));
          (try simp only [hk_adv]); (try clear hk_adv k_adv))
       | (amj_guard_head ITree.ret; iapply wpWith_ret_wp)
       | amj_progress (first | (conv => arg 2; arg 4; aa_step_conv) | (conv => arg 1; arg 4; aa_step_conv)))))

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
        (fun r => iprop(⌜r.1 = .lit (.int 42)⌝ ∗ ⌜r.2 = []⌝)) := by
  iintro #Hinv #Harc Hm Htok Hjoin_elim
  unfold LeanDev.ITree.Iris.wp
  erw [LeanDev.ITree.Iris.wpWith_bind_eq]
  conv => arg 2; arg 4; aa_step_conv
  aa_advance
  try rw [show aaFnEnv1 "aa_cas_add" =
      some (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl aaCasAddDecl) aa_cas_add) from rfl]
  itree_steps
  wp_bind
  have hwrap_cas :
      LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl aaCasAddDecl) aa_cas_add
        [.adt "Arc" (.prod (.nat p0.1) (.nat p0.2)), .lit (.int 20)] =
      ITree.bind (aa_cas_add (p0, 20)) fun r =>
        .ret (.adt "Arc" (.prod (.nat r.1) (.nat r.2)), []) := rfl
  erw [hwrap_cas]
  wp_bind
  have hcas := wp_aa_cas_add (GF := GF) fnEnv γt p0 aid γ_w γ_m true 0 20
  simp only [↓reduceIte] at hcas
  wp_apply hcas $$ Hinv Harc Hm
  iintro %res_cas ⟨%hres_cas, Hm'⟩
  subst res_cas
  itree_steps
  aa_advance
  try rw [show aaFnEnv1 "join_unit" = some joinUnitAaExtern.fSem from rfl]
  dsimp only [joinUnitAaExtern, joinExtern, joinSem]
  itree_steps
  wp_bind
  wp_apply (wp_arc_join fnEnv γt jid .unit Φ_child) $$ Htok
  iintro %opt_r HΦ_c
  icases Hjoin_elim $$ %opt_r HΦ_c with ⟨%r_j, %hopt_eq, Hw'⟩
  subst hopt_eq
  dsimp only [Option.map]
  itree_steps
  aa_advance
  try rw [show aaFnEnv1 "arc_deref_aa" = some arcDerefAaExtern.fSem from rfl]
  itree_steps
  wp_bind
  wp_apply (wp_arc_deref_extern fnEnv γt (.adt atomicI32Spec) rfl "arc_deref_aa"
      p0 (.adt "AtomicI32" (.nat aid)) (.adt rfl (.nat aid))) $$ Harc
  iintro %r_d %hr_d
  subst hr_d
  dsimp only
  itree_steps
  aa_advance
  try rw [show aaFnEnv1 "atomic_load" = some atomicLoadExtern.fSem from rfl]
  itree_steps
  erw [show LLBCSharp.wrapFnToSem
      { name := "atomic_load", regions := [0],
        params := [("a", LLBCSharp.Ty.ref 0 (LLBCSharp.Ty.adt atomicI32Spec))],
        locals := [], retVar := "_extern_ret", retTy := LLBCSharp.Ty.int, body := LLBCSharp.Stmt.panic }
      atomicLoadFn [.adt "AtomicI32" (.nat aid)] =
      ITree.bind (SpecE.call "atomic" "load" [.adt "AtomicI32" (.nat aid)] (.data .int))
        fun r => .ret (.lit (.int r), []) from rfl]
  wp_bind
  have hload_ex := wp_aa_atomic_load_exact (GF := GF) fnEnv γt aid γ_w γ_m
  rw [show (20 : Int) = (0 : Int) + 20 from rfl] at hload_ex
  wp_apply hload_ex $$ Hinv Hw' Hm'
  iintro %v_load ⟨%hv_load, _Hw, _Hm⟩
  subst hv_load
  itree_steps
  aa_advance
  try rw [show aaFnEnv1 "arc_drop_aa" = some arcDropAaExtern.fSem from rfl]
  itree_steps
  wp_bind
  wp_apply (wp_arc_drop_extern fnEnv γt (.adt atomicI32Spec) "arc_drop_aa"
      p0 (.adt "AtomicI32" (.nat aid)) (.adt rfl (.nat aid))) $$ Harc
  iintro %res_dr %hres_dr
  subst hres_dr
  itree_steps
  aa_advance
  try imodintro
  ipureintro; simp

private theorem wp_aa_main {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (hworker : fnEnv "aa_worker" = some (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl aaWorkerDecl) aa_worker)) :
    ⊢@{IProp GF}
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (aaMainSem []) (fun r => iprop(⌜r.1 = .lit (.int 42)⌝)) := by
  istart
  unfold LeanDev.ITree.Iris.wp
  erw [LeanDev.ITree.Iris.wpWith_bind_eq]
  conv => arg 2; arg 4; aa_step_conv
  aa_advance
  try rw [show aaFnEnv2 "atomic_new" = some atomicNewExtern.fSem from rfl]
  itree_steps
  have hnew :
      atomicNewExtern.fSem [.lit (.int 10)] =
        ITree.bind (SpecE.call "atomic" "new" [.lit (.int 10)] (.data (.adt "AtomicI32" .nat)))
          fun aid => .ret (.adt "AtomicI32" (.nat aid), []) := rfl
  first
  | erw [hnew]
  | erw [show LLBCSharp.wrapFnToSem atomicNewSig.toSymbolicStub atomicNewFn [.lit (.int 10)] =
      ITree.bind (SpecE.call "atomic" "new" [.lit (.int 10)] (.data (.adt "AtomicI32" .nat)))
        fun aid => .ret (.adt "AtomicI32" (.nat aid), []) from rfl]
  wp_bind
  erw [MagicSpecs.wpWith_specE_call]
  conv => arg 2; arg 1; dsimp only [arcDemoMSpecs]
  wp_apply (MagicSpecs.ofDomainsFix_base arcDemoBase (arcSpawnExtra fnEnv) γt)
  dsimp only [arcDemoBase, atomicMagicSpecs, atomicLifeSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare]
  simp only [show ¬ (("atomic" : String) = "cell") by decide, true_or, ↓reduceIte]
  erw [show atomicLifeHoare ⟨"atomic", "new", [.lit (.int 10)], none, .data (.adt "AtomicI32" .nat)⟩ =
      { Idx := Unit, Pre := fun _ => iprop(True), Post := fun _ (aid : Nat) => atomicModel aid 10 } from rfl]
  imodintro; iexists (); isplit; · ipureintro; trivial
  iintro %aid Hat0
  imodintro
  itree_steps
  iapply LeanDev.ITree.Iris.fupd_wpWith
  imod (_root_.Iris.ghost_var_alloc (GF := GF) (0 : Int)) with ⟨%γ_w, Hw⟩
  imod (_root_.Iris.ghost_var_alloc (GF := GF) (0 : Int)) with ⟨%γ_m, Hm⟩
  icases (ghost_var_split_half γ_w 0).mp $$ Hw with ⟨Hw_inv, Hw_own⟩
  icases (ghost_var_split_half γ_m 0).mp $$ Hm with ⟨Hm_inv, Hm_own⟩
  imod (inv_alloc userAtomicN ⊤ (aaAtomicInv (GF := GF) aid γ_w γ_m)) $$ [Hat0 Hw_inv Hm_inv] with #Hinv
  · inext; iunfold aaAtomicInv; iexists 10, 0, 0; isplit; · ipureintro; rfl
    iframe Hat0 Hw_inv Hm_inv
  imodintro
  aa_advance
  try rw [show aaFnEnv2 "arc_new_aa" = some arcNewAaExtern.fSem from rfl]
  itree_steps
  wp_bind
  wp_apply (wp_arc_new_extern fnEnv γt (.adt atomicI32Spec) "arc_new_aa"
      (.adt "AtomicI32" (.nat aid)) aid rfl rfl (.adt rfl (.nat aid)))
  iintro %r_nw ⟨%p0, %hr_nw, #Harc⟩
  subst hr_nw
  dsimp only
  itree_steps
  aa_advance
  try rw [show aaFnEnv2 "arc_clone_aa" = some arcCloneAaExtern.fSem from rfl]
  itree_steps
  wp_bind
  wp_apply (wp_arc_clone_extern fnEnv γt (.adt atomicI32Spec) "arc_clone_aa"
      p0 (.adt "AtomicI32" (.nat aid)) (.adt rfl (.nat aid))) $$ Harc
  iintro %r_cl ⟨%p_cl, ⟨%hr_cl, %hp_cl⟩, #Harc_cl⟩
  subst hr_cl
  dsimp only
  itree_steps
  aa_advance
  try rw [show aaFnEnv2 "spawn_joinable_aa_worker" = some spawnAaWorkerExtern.fSem from rfl]
  dsimp only [spawnAaWorkerExtern, spawnJoinableExtern, spawnJoinableSem]
  itree_steps
  wp_bind
  let Φ_child : Option LLBC.DataVal → IProp GF := fun opt =>
    match opt with
    | none => iprop(False)
    | some _ => iprop(γ_w ↪VAR{.own (1 : Qp).half} (12 : Int))
  wp_apply (wp_arc_spawn_joinable fnEnv γt "aa_worker"
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl aaWorkerDecl) aa_worker)
      (.adt "Arc" (.prod (.nat p_cl.1) (.nat p_cl.2))) .unit Φ_child hworker) $$ [Hw_own]
  · iintro %γt_child !>
    have hwrap_eq :
        LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl aaWorkerDecl)
          aa_worker [.adt "Arc" (.prod (.nat p_cl.1) (.nat p_cl.2))] =
        ITree.bind (aa_worker p_cl) fun _ => .ret (.unit, []) := rfl
    erw [hwrap_eq]
    wp_bind
    iapply (LeanDev.ITree.Iris.wpWith_wand
      (Φ₁ := fun _ : PUnit => iprop(γ_w ↪VAR{.own (1 : Qp).half} (12 : Int)))) $$ [] [Hw_own]
    · iintro %_ Hw'
      itree_steps
      dsimp only [Φ_child]
      iexact Hw'
    · iapply (wp_aa_worker fnEnv γt_child p_cl aid γ_w γ_m) $$ Hinv Harc_cl Hw_own
  iintro %jid Htok_join
  itree_steps
  aa_advance
  try rw [show aaFnEnv2 "aa_main_tail" = some aaMainTailSem from rfl]
  itree_steps
  wp_bind
  wp_apply (wp_aa_main_tail fnEnv γt p0 aid jid γ_w γ_m Φ_child) $$ Hinv Harc Hm_own Htok_join []
  · iintro %opt_r HΦ_c
    rcases opt_r with _ | ⟨r_j⟩
    · irevert HΦ_c; dsimp only [Option.map, Φ_child]; iintro HΦ_c
      iexfalso; iexact HΦ_c
    irevert HΦ_c; dsimp only [Option.map, Φ_child]; iintro HΦ_c
    iexists r_j; isplit; · ipureintro; rfl
    iexact HΦ_c
  iintro %res_u ⟨%hru1, %hru2⟩
  rcases res_u with ⟨ru_v, ru_bs⟩
  dsimp only at hru1 hru2
  subst hru1; subst hru2
  itree_steps
  aa_advance
  try imodintro
  ipureintro; simp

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
  · exact arcSpawnJoinable_sound (cbName := "aa_worker") (cb_locals := wfd.locals)
      (cb_retVar := wfd.retVar) (cb_body := wfd.body)
      (τ_Env := arcAtomicTy) (τ_R := .unit) (name := "spawn_joinable_aa_worker")
      rfl (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide) hadt_jh
  · exact arcJoin_sound (by decide) rfl hadt_jh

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

noncomputable def mcCellFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [("cell_get", cellGetIntExtern.fSem), ("cell_replace", cellReplaceIntExtern.fSem)]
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
        fun cid => .ret (.adt "Cell" (.nat cid), []) := by
  dsimp only [cellNewIntExtern, cellNewExternOf, ExternFun.ofFnLean, LLBCSharp.wrapFnToSem,
    cellNewFnOf, cellNewCore]
  rfl

private theorem wp_cell_new_int_extern {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId) (v : Int) :
    ⊢@{IProp GF}
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (cellNewIntExtern.fSem [.lit (.int v)])
        (fun res => iprop(∃ cid : Nat, ⌜res = (.adt "Cell" (.nat cid), [])⌝ ∗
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
        (fun res => iprop(⌜res = (.lit (.int v), [])⌝)) := by
  iintro Hcell
  have hf :
      cellIntoInnerIntExtern.fSem [.adt "Cell" (.nat cid)] =
        ITree.bind (cellIntoInnerFnOf .int "cell_into_inner" cid) fun r =>
          .ret (LLBCSharp.wrapReturnData (cellIntoInnerSigOf .int "cell_into_inner").toSymbolicStub r) := rfl
  rw [hf]
  unfold LeanDev.ITree.Iris.wp
  erw [LeanDev.ITree.Iris.wpWith_bind_eq]
  dsimp only [cellIntoInnerFnOf]
  have hret_eq :
      LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy .int) =
        LLBCSharp.EraseReturn (E := SpecE) (cellIntoInnerSigOf .int "cell_into_inner").toSymbolicStub := by
    rw [LLBCSharp.EraseReturn]; rfl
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
  dsimp only [mc_replace_locked, LLBCSharp.toSymbolicTy, LLBCSharp.eraseTyData]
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
  dsimp only [mc_read_locked, LLBCSharp.toSymbolicTy, LLBCSharp.eraseTyData]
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
        (fun res => iprop(⌜∃ old : Int, res = (.lit (.int old), [])⌝ ∗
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
        .ret (.lit (.int r.1), [fun _ => ITree.bind (r.2 ()) fun c => .ret [.adt "Cell" (.nat c)]]) := rfl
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
        (fun res => iprop(⌜res = (.lit (.int 42), [])⌝ ∗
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
        .ret (.lit (.int r.1), [fun _ => ITree.bind (r.2 ()) fun c => .ret [.adt "Cell" (.nat c)]]) := rfl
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
       | (amj_guard_beta_let; amj_progress (first | (conv => arg 2; arg 4; dsimp +zetaDelta only) | (conv => arg 1; arg 4; dsimp +zetaDelta only)))
       | (amj_guard_head ITree.bind;
          (first
            | rw [LeanDev.ITree.bind_ret]
            | rw [ITree_bind_pure]
            | (iapply wpWith_bind_abs; iintro %k_adv %hk_adv;
               (first | (conv => arg 2; arg 4; arg 1; mc_step_conv) | (conv => arg 1; arg 4; arg 1; mc_step_conv));
               (first | rw [LeanDev.ITree.bind_ret] | rw [ITree_bind_pure]);
               (try (first | (conv => arg 2; arg 4; dsimp +zetaDelta only) | (conv => arg 1; arg 4; dsimp +zetaDelta only)));
               (try simp only [hk_adv]); (try clear hk_adv k_adv))))
       | (amj_guard_head LLBCSharp.bindValSymsValITree;
          iapply wpWith_bindValSymsVal_abs; iintro %k_adv %hk_adv;
          (first | (conv => arg 2; arg 4; mc_step_conv) | (conv => arg 1; arg 4; mc_step_conv));
          (try simp only [hk_adv]); (try clear hk_adv k_adv))
       | (amj_guard_head LLBCSharp.applyAssignITree;
          iapply wpWith_applyAssign_abs; iintro %k_adv %hk_adv;
          (first | (conv => arg 2; arg 4; mc_step_conv) | (conv => arg 1; arg 4; mc_step_conv));
          (try simp only [hk_adv]); (try clear hk_adv k_adv))
       | (amj_guard_head ite; (first | iapply (wpWith_if_pos (by decide)) | iapply (wpWith_if_neg (by decide))))
       | (amj_guard_head ITree.ret; iapply wpWith_ret_wp)
       | (amj_guard_head Pure.pure; iapply wpWith_pure_wp)
       | (amj_guard_match; amj_progress (first | (conv => arg 2; arg 4; mc_step_conv) | (conv => arg 1; arg 4; mc_step_conv)))
       | amj_progress (first | (conv => arg 2; arg 4; mc_step_conv) | (conv => arg 1; arg 4; mc_step_conv)))))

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
        (fun res => iprop(⌜res = (.unit, [])⌝ ∗
          CancelableInvariant.own γ_u (1 : Qp).half ∗
          (γ_w ↪VAR{.own (1 : Qp).half} (1 : Int)))) := by
  iintro #Harc #Hcinv Ho_u Hw
  unfold LeanDev.ITree.Iris.wp
  erw [LeanDev.ITree.Iris.wpWith_bind_eq]
  conv => arg 2; arg 4; mc_step_conv
  mc_advance
  try rw [show mcExternFnEnv "arc_deref_amc" = some arcDerefAmcExtern.fSem from rfl]
  itree_steps
  wp_bind
  wp_apply (wp_arc_deref_extern fnEnv γt mutexCellIntTy (by decide) "arc_deref_amc"
      (arcid, cid) (.adt "Mutex" (.nat mid)) (.adt rfl (.nat mid))) $$ Harc
  iintro %r_d %hr_d
  subst hr_d
  itree_steps
  mc_advance
  try rw [show mcExternFnEnv "mutex_with_lock_mc_replace" = some mutexWithLockMcReplaceExtern.fSem from rfl]
  itree_steps
  wp_bind
  wp_apply (wp_mc_replace_mut fnEnv γt mid γ_u γ_w (1 : Qp).half) $$ Hcinv Ho_u Hw
  iintro %res_m ⟨⟨%v_old, %hres_m⟩, Ho_u', Hw'⟩
  subst hres_m
  itree_steps
  mc_advance
  try rw [show mcExternFnEnv "arc_drop_amc" = some arcDropAmcExtern.fSem from rfl]
  itree_steps
  wp_bind
  wp_apply (wp_arc_drop_extern fnEnv γt mutexCellIntTy "arc_drop_amc"
      (arcid, cid) (.adt "Mutex" (.nat mid)) (.adt rfl (.nat mid))) $$ Harc
  iintro %r_dr %hr_dr
  subst hr_dr
  itree_steps
  mc_advance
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
        (fun r => iprop(⌜r.1 = .lit (.int 42)⌝ ∗ ⌜r.2 = []⌝)) := by
  iintro #Harc #Hcinv Ho_u Hw
  unfold LeanDev.ITree.Iris.wp
  erw [LeanDev.ITree.Iris.wpWith_bind_eq]
  conv => arg 2; arg 4; mc_step_conv
  mc_advance
  try rw [show mcExternFnEnv "arc_deref_amc" = some arcDerefAmcExtern.fSem from rfl]
  itree_steps
  wp_bind
  wp_apply (wp_arc_deref_extern fnEnv γt mutexCellIntTy (by decide) "arc_deref_amc"
      p_rem (.adt "Mutex" (.nat mid)) (.adt rfl (.nat mid))) $$ Harc
  iintro %r_d %hr_d
  subst hr_d
  itree_steps
  mc_advance
  try rw [show mcExternFnEnv "mutex_with_lock_mc_read" = some mutexWithLockMcReadExtern.fSem from rfl]
  itree_steps
  wp_bind
  wp_apply (wp_mc_read_mut fnEnv γt mid γ_u γ_w (1 : Qp)) $$ Hcinv Ho_u Hw
  iintro %res_m ⟨%hres_m, _Ho_u', _Hw'⟩
  subst hres_m
  itree_steps
  mc_advance
  try rw [show mcExternFnEnv "arc_drop_amc" = some arcDropAmcExtern.fSem from rfl]
  itree_steps
  wp_bind
  wp_apply (wp_arc_drop_extern fnEnv γt mutexCellIntTy "arc_drop_amc"
      p_rem (.adt "Mutex" (.nat mid)) (.adt rfl (.nat mid))) $$ Harc
  iintro %r_dr %hr_dr
  subst hr_dr
  itree_steps
  mc_advance
  try imodintro
  ipureintro; simp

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
        (fun r => iprop(⌜r.1 = .lit (.int 42)⌝ ∗ ⌜r.2 = []⌝)) := by
  iintro #Harc #Hcinv_m Ho_u_full Hw
  unfold LeanDev.ITree.Iris.wp
  erw [LeanDev.ITree.Iris.wpWith_bind_eq]
  conv => arg 2; arg 4; mc_step_conv
  mc_advance
  try rw [show (LLBCSharp.buildFnEnv [("mc_unwrap_read_inr", mcUnwrapReadInrSem)] mcExternFnEnv)
      "arc_try_unwrap_amc" = some arcTryUnwrapAmcExtern.fSem from rfl]
  itree_steps
  wp_bind
  wp_apply (wp_arc_try_unwrap_extern fnEnv γt mutexCellIntTy (by decide) "arc_try_unwrap_amc"
      (arcid, cid) (.adt "Mutex" (.nat mid)) (.adt rfl (.nat mid))) $$ Harc
  iintro %r_unw (%h_unw_l | ⟨%p_rem, ⟨%h_unw_r, %_⟩, #Harc_rem⟩)
  · subst h_unw_l
    itree_steps
    mc_advance
    try rw [show (LLBCSharp.buildFnEnv [("mc_unwrap_read_inr", mcUnwrapReadInrSem)] mcExternFnEnv)
        "mutex_into_inner_cell" = some mutexIntoInnerCellExtern.fSem from rfl]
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
    try rw [show (LLBCSharp.buildFnEnv [("mc_unwrap_read_inr", mcUnwrapReadInrSem)] mcExternFnEnv)
        "cell_into_inner" = some cellIntoInnerIntExtern.fSem from rfl]
    itree_steps
    wp_bind
    wp_apply (wp_cell_into_inner_int_extern fnEnv γt cid_f 42) $$ Hcell_f
    iintro %r_c %hr_c
    subst hr_c
    itree_steps
    mc_advance
    try imodintro
    ipureintro; simp
  · subst h_unw_r
    itree_steps
    mc_advance
    try rw [show (LLBCSharp.buildFnEnv [("mc_unwrap_read_inr", mcUnwrapReadInrSem)] mcExternFnEnv)
        "mc_unwrap_read_inr" = some mcUnwrapReadInrSem from rfl]
    itree_steps
    wp_bind
    wp_apply (wp_mc_unwrap_read_inr fnEnv γt p_rem mid γ_u γ_w) $$ Harc_rem Hcinv_m Ho_u_full Hw
    iintro %res_r ⟨%hr1, %hr2⟩
    rcases res_r with ⟨rr_v, rr_bs⟩
    dsimp only at hr1 hr2
    subst hr1; subst hr2
    itree_steps
    mc_advance
    try imodintro
    ipureintro; simp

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
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (mcMainTailSem [.adt "Arc" (.prod (.nat arcid) (.nat cid)), .adt "JoinHandle" (.nat jid)])
        (fun r => iprop(⌜r.1 = .lit (.int 42)⌝ ∗ ⌜r.2 = []⌝)) := by
  iintro #Harc #Hcinv_m Ho_u_m Htok Hjoin_elim
  unfold LeanDev.ITree.Iris.wp
  erw [LeanDev.ITree.Iris.wpWith_bind_eq]
  conv => arg 2; arg 4; mc_step_conv
  mc_advance
  try rw [show (LLBCSharp.buildFnEnv [("mc_unwrap_read", mcUnwrapReadSem)] mcExternFnEnv)
      "join_unit_mc" = some joinUnitMcExtern.fSem from rfl]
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
  try rw [show (LLBCSharp.buildFnEnv [("mc_unwrap_read", mcUnwrapReadSem)] mcExternFnEnv)
      "mc_unwrap_read" = some mcUnwrapReadSem from rfl]
  itree_steps
  wp_bind
  wp_apply (wp_mc_unwrap_read fnEnv γt arcid cid mid γ_u γ_w) $$ Harc Hcinv_m Ho_u_full Hw'
  iintro %res_u ⟨%hru1, %hru2⟩
  rcases res_u with ⟨ru_v, ru_bs⟩
  dsimp only at hru1 hru2
  subst hru1; subst hru2
  itree_steps
  mc_advance
  try imodintro
  ipureintro; simp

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
            ITree.bind (ITree.later (fnSem argVals)) fun (dv_ret, backs) =>
              let runCont (ρ_backs : LLBCSharp.SemEnv E) : ITree (BaseE ⊕ₑ E) R :=
                LLBCSharp.bindValSymsValITree (v_out.expandShrLoans As) dv_ret
                  (fun ρ_sym =>
                    ITree.bind (LLBCSharp.translatePlaceUpdateITree Ω dest (fun _ => .ret dv_ret) ρ_sym)
                      fun dv_upd => k (ρ_sym.setVar (.prog dest.rootVar) dv_upd))
                  ρ_backs
              if fd.hasMutSignature then
                match LLBCSharp.bindCallBacksFor fd As backs ρ with
                | some ρ_backs => runCont ρ_backs
                | none => ITree.panic
              else
                runCont (LLBCSharp.bindDefaultCallBacks As ρ)
      if v_p.isBot then k_call
      else fun ρ => ITree.bind (LLBCSharp.translatePlaceITree Ω dest ρ) fun dv_p => k_call (ρ.setVar (.anon u) dv_p) := rfl

local macro "mc_main_llbc_simp" : conv =>
  `(conv|
    simp [LeanDev.ITree.bind_ret, LeanDev.ITree.bind_later, LeanDev.ITree.bind_vis,
      LeanDev.ITree.bind_ret_right, LeanDev.ITree.bind_assoc,
      LLBCSharp.applyAssignITree,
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
      Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false,
      _root_.and_self, decide_eq_true_eq,
      LLBCSharp.bindValSymsValITree, LLBCSharp.EvalArgsListITree,
      LLBCSharp.bindCallBacksFor, LLBCSharp.FunDecl.nestedInnerRegions,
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
      LLBCSharp.FunDecl.initSymState, LLBCSharp.FunDecl.initAbs, LLBCSharp.FunDecl.extLoanCount,
      LLBCSharp.Ty.projLoanCount, LLBCSharp.Ty.projSymCount,
      LLBCSharp.Val.isBot,
      LLBCSharp.withStateIf, LLBCSharp.projStateIfNeeded, LLBCSharp.Ty.hasUnfoldableRef,
      LLBCSharp.Val.substSym, LLBCSharp.RegionAbs.substSym, LLBCSharp.Val.true,
      LLBCSharp.SemEnv.getVar_setVar, LLBCSharp.SemEnv.getVar_setBack,
      LLBCSharp.SemEnv.getBack_setBack, LLBCSharp.SemEnv.getBack_setVar,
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
      Var.of, List.isEmpty, List.foldl, List.foldr, List.map, List.zip, List.zipWith, List.any, ↓reduceIte])

local macro "mc_main_conv" : conv =>
  `(conv|
    ((try dsimp only [mcMainDecl,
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
     (try mc_main_llbc_simp)))

local macro "mc_main_advance" : tactic =>
  `(tactic|
    (repeat (first
       | (amj_guard_head LLBCSharp.applyCallSymbolicITree;
          first
          | rw [applyCallSymbolicITree_unfold]
          | erw [applyCallSymbolicITree_unfold])
       | (amj_guard_beta_let; amj_progress (first | (conv => arg 2; arg 4; dsimp +zetaDelta only) | (conv => arg 1; arg 4; dsimp +zetaDelta only)))
       | (amj_guard_head ITree.bind;
          (first
            | rw [LeanDev.ITree.bind_ret]
            | rw [ITree_bind_pure]
            | (iapply wpWith_bind_abs; iintro %k_adv %hk_adv;
               (first | (conv => arg 2; arg 4; arg 1; mc_main_conv) | (conv => arg 1; arg 4; arg 1; mc_main_conv));
               (first | rw [LeanDev.ITree.bind_ret] | rw [ITree_bind_pure]);
               (try (first | (conv => arg 2; arg 4; dsimp +zetaDelta only) | (conv => arg 1; arg 4; dsimp +zetaDelta only)));
               (try simp only [hk_adv]); (try clear hk_adv k_adv))))
       | (amj_guard_head LLBCSharp.bindValSymsValITree;
          iapply wpWith_bindValSymsVal_abs; iintro %k_adv %hk_adv;
          (first | (conv => arg 2; arg 4; mc_main_conv) | (conv => arg 1; arg 4; mc_main_conv));
          (try simp only [hk_adv]); (try clear hk_adv k_adv))
       | (amj_guard_head LLBCSharp.applyAssignITree;
          iapply wpWith_applyAssign_abs; iintro %k_adv %hk_adv;
          (first | (conv => arg 2; arg 4; mc_main_conv) | (conv => arg 1; arg 4; mc_main_conv));
          (try simp only [hk_adv]); (try clear hk_adv k_adv))
       | (amj_guard_head ite; (first | iapply (wpWith_if_pos (by decide)) | iapply (wpWith_if_neg (by decide))))
       | (amj_guard_head ITree.ret; iapply wpWith_ret_wp)
       | (amj_guard_head Pure.pure; iapply wpWith_pure_wp)
       | (amj_guard_match; amj_progress (first | (conv => arg 2; arg 4; mc_main_conv) | (conv => arg 1; arg 4; mc_main_conv)))
       | amj_progress (first | (conv => arg 2; arg 4; mc_main_conv) | (conv => arg 1; arg 4; mc_main_conv)))))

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
    ((false || (List.map LLBCSharp.toSymbolicVarTy mcMainTailDecl.params).any fun x => x.snd.hasMutBorrows) ||
        (LLBCSharp.toSymbolicTy mcMainTailDecl.retTy).hasMutBorrows) = false := rfl

private theorem wp_mc_mutex_new_cell_step {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [ArcDemoGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId) (cid : Nat)
    (Φ : LLBCSharp.FnRetData SpecE → IProp GF) :
    cellModel cid (.lit (.int 10)) -∗
      (∀ (mid : Nat) (γ_u γ_w : GName),
        □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u
            (scopeMutexBody mid (mcMutexPred γ_w) iprop(True)) -∗
          CancelableInvariant.own γ_u (1 : Qp).half -∗
          CancelableInvariant.own γ_u (1 : Qp).half -∗
          (γ_w ↪VAR{.own (1 : Qp).half} (0 : Int)) -∗
          Φ (.adt "Mutex" (.nat mid), [])) -∗
      wp (arcDemoMSpecs (hlc := hlc) (GF := GF) fnEnv γt) ⊤
        (mutexNewCellExtern.fSem [.adt "Cell" (.nat cid)]) Φ := by
  iintro Hcell Hcont
  dsimp only [mutexNewCellExtern, mutexNewExtern, mutexNewSem, LLBC.eraseTyDataLLBC]
  unfold LeanDev.ITree.Iris.wp
  wp_bind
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
        (fun res => iprop(∃ jid : Nat, ⌜res = (.adt "JoinHandle" (.nat jid), [])⌝ ∗
          joinToken jid .unit Φ_child)) := by
  iintro #Harc_cl #Hcinv_m Ho_u_w Hw_own
  dsimp only [spawnMcWorkerExtern, spawnJoinableExtern, spawnJoinableSem]
  subst hΦ_child
  unfold LeanDev.ITree.Iris.wp
  wp_bind
  wp_apply (wp_arc_spawn_joinable fnEnv γt "mc_worker" mcWorkerSem
      (.adt "Arc" (.prod (.nat p_cl.1) (.nat p_cl.2))) .unit
      (fun opt => match opt with
        | none => iprop(False)
        | some _ => iprop(CancelableInvariant.own γ_u (1 : Qp).half ∗ (γ_w ↪VAR{.own (1 : Qp).half} (1 : Int))))
      hworker) $$ [Ho_u_w Hw_own]
  · iintro %γt_child !>
    iapply (LeanDev.ITree.Iris.wpWith_wand
      (Φ₁ := fun res => iprop(⌜res = (.unit, [])⌝ ∗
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
        (fun r => iprop(⌜r.1 = .lit (.int 42)⌝ ∗ ⌜r.2 = []⌝)) := by
  iintro #Harc #Hcinv_m Ho_u_m Htok_join
  subst hΦ_child
  wp_apply (wp_mc_main_tail fnEnv γt p0.1 p0.2 mid jid γ_u γ_w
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
        (mcMainSem []) (fun r => iprop(⌜r.1 = .lit (.int 42)⌝)) := by
  istart
  unfold LeanDev.ITree.Iris.wp
  erw [LeanDev.ITree.Iris.wpWith_bind_eq]
  conv => arg 2; arg 4; mc_main_conv
  mc_main_advance
  try rw [mcMainFnEnv_cell_new]
  try (wp_later; imodintro; inext)
  iapply wpWith_bind_abs; iintro %k_c0 %hk_c0
  wp_bind
  wp_apply (wp_cell_new_int_extern fnEnv γt 10)
  iintro %r_c0 ⟨%cid, %hcid_eq, Hcell⟩
  subst hcid_eq
  dsimp only
  rw [hk_c0]; clear hk_c0 k_c0
  mc_main_advance
  try rw [mcMainFnEnv_mutex_new_cell]
  try (wp_later; imodintro; inext)
  iapply wpWith_bind_abs; iintro %k_m0 %hk_m0
  wp_bind
  wp_apply (wp_mc_mutex_new_cell_step fnEnv γt cid) $$ Hcell []
  iintro %mid %γ_u %γ_w #Hcinv_m Ho_u_w Ho_u_m Hw_own
  rw [hk_m0]; clear hk_m0 k_m0
  mc_main_advance
  try rw [mcMainFnEnv_arc_new_amc]
  try (wp_later; imodintro; inext)
  iapply wpWith_bind_abs; iintro %k_nw %hk_nw
  wp_bind
  wp_apply (wp_arc_new_extern fnEnv γt mutexCellIntTy "arc_new_amc"
      (.adt "Mutex" (.nat mid)) mid rfl rfl (.adt rfl (.nat mid)))
  iintro %r_nw ⟨%p0, %hr_nw, #Harc⟩
  subst hr_nw
  dsimp only
  rw [hk_nw]; clear hk_nw k_nw
  mc_main_advance
  try rw [mcMainFnEnv_arc_clone_amc]
  try (wp_later; imodintro; inext)
  iapply wpWith_bind_abs; iintro %k_cl %hk_cl
  wp_bind
  wp_apply (wp_arc_clone_extern fnEnv γt mutexCellIntTy "arc_clone_amc"
      p0 (.adt "Mutex" (.nat mid)) (.adt rfl (.nat mid))) $$ Harc
  iintro %r_cl ⟨%p_cl, ⟨%hr_cl, %hp_cl⟩, #Harc_cl⟩
  subst hr_cl
  dsimp only
  rw [hk_cl]; clear hk_cl k_cl
  mc_main_advance
  try rw [mcMainFnEnv_spawn_mc_worker]
  try (wp_later; imodintro; inext)
  iapply wpWith_bind_abs; iintro %k_sp %hk_sp
  wp_bind
  let Φ_child : Option LLBC.DataVal → IProp GF := fun opt =>
    match opt with
    | none => iprop(False)
    | some _ => iprop(CancelableInvariant.own γ_u (1 : Qp).half ∗ (γ_w ↪VAR{.own (1 : Qp).half} (1 : Int)))
  wp_apply (wp_mc_spawn_worker_step fnEnv γt p_cl mid γ_u γ_w hworker Φ_child rfl) $$
    Harc_cl Hcinv_m Ho_u_w Hw_own
  iintro %r_sp ⟨%jid, %hr_sp, Htok_join⟩
  subst hr_sp
  dsimp only
  rw [hk_sp]; clear hk_sp k_sp
  mc_main_advance
  try rw [mcMainFnEnv_mc_main_tail]
  try (wp_later; imodintro; inext)
  iapply wpWith_bind_abs; iintro %k_tl %hk_tl
  wp_bind
  wp_apply (wp_mc_main_tail_step fnEnv γt p0 mid jid γ_u γ_w Φ_child rfl) $$
    Harc Hcinv_m Ho_u_m Htok_join
  iintro %res_u ⟨%hru1, %hru2⟩
  rcases res_u with ⟨ru_v, ru_bs⟩
  dsimp only at hru1 hru2
  subst hru1; subst hru2
  dsimp only
  rw [hk_tl]; clear hk_tl k_tl
  mc_main_advance
  have hc_tail :
      ¬ (((false || (List.map LLBCSharp.toSymbolicVarTy mcMainTailDecl.params).any fun x => x.snd.hasMutBorrows) ||
          (LLBCSharp.toSymbolicTy mcMainTailDecl.retTy).hasMutBorrows) = true) := by
    rw [mcMainTail_hasMut_false]; decide
  erw [ite_eq_right_iff.mpr (fun h => absurd h hc_tail)]
  erw [LeanDev.ITree.Iris.wpWith_ret]
  try imodintro
  ipureintro; simp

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
  · exact mutexNewScope_sound (by decide) (by decide) hadt_mutex rfl
  · exact mutexIntoInnerScope_sound (by decide) hadt_mutex rfl
  · exact mutexWithLockScope_sound (by decide) (by decide) (by decide) rfl rfl hadt_mutex rfl
  · exact mutexWithLockScope_sound (by decide) (by decide) (by decide) rfl rfl hadt_mutex rfl
  · exact arcNew_externFnBodySound mutexCellIntTy (by decide) rfl hadt_arc harc_ms
  · exact arcClone_externFnBodySound mutexCellIntTy rfl hadt_arc harc_ms
  · exact arcDeref_externFnBodySound mutexCellIntTy (by decide) rfl hadt_arc harc_ms
  · exact arcDrop_externFnBodySound mutexCellIntTy rfl hadt_arc harc_ms
  · exact arcTryUnwrap_externFnBodySound mutexCellIntTy (by decide) rfl hadt_arc harc_ms
  · exact arcSpawnJoinable_sound (cbName := "mc_worker") (cb_locals := wfd.locals)
      (cb_retVar := wfd.retVar) (cb_body := wfd.body)
      (τ_Env := arcMutexCellIntTy) (τ_R := .unit) (name := "spawn_joinable_mc_worker")
      rfl (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide) hadt_jh
  · exact arcJoin_sound (by decide) rfl hadt_jh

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
    LLBC.Prog.toStr [UnsafeAtomicAndMutex.bumpLockedDecl, amjWorkerDecl, amjUnwrapReadInrDecl,
      amjUnwrapReadDecl, amjBumpJoinUnwrapDecl, amjMainDecl])
  IO.println ("Demo 1 Arc<Mutex<Int>> + joinable spawn (PL):\n" ++
    PL.Prog.toStr (PL.compileProg [UnsafeAtomicAndMutex.bumpLockedDecl, amjWorkerDecl,
      amjUnwrapReadInrDecl, amjUnwrapReadDecl, amjBumpJoinUnwrapDecl, amjMainDecl] ++
      amjExternFuns.map (·.plDecl)))
  IO.println ("Demo 2 Arc<Mutex<Int>> + detached spawn (LLBC):\n" ++
    LLBC.Prog.toStr [UnsafeAtomicAndMutex.bumpLockedDecl, amdWorkerDecl, amdMainDecl])
  IO.println ("Demo 2 Arc<Mutex<Int>> + detached spawn (PL):\n" ++
    PL.Prog.toStr (PL.compileProg [UnsafeAtomicAndMutex.bumpLockedDecl, amdWorkerDecl, amdMainDecl] ++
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
