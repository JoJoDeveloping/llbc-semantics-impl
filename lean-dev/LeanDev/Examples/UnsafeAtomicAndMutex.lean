import LeanDev.LinkedProg
import LeanDev.LLBCSharp.SpecE
import LeanDev.Elab.CompileLLBC
import LeanDev.Examples.Utils

namespace LeanDev.LLBC.UnsafeAtomicAndMutex

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp (SpecE SpecCall SpecRetShape)
open LeanDev.LLBCSharp.IrisWP
open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode _root_.Iris.ProgramLogic

/-!
# Wave 2B-1B: `AtomicI32` and Spin-Locked `Mutex<T>` (`UnsafeAtomicAndMutex.lean`)

Implements and verifies two thread-safe (`Sync`) interior-mutability abstractions on top of
VerusBelt `UnsafeCell<T>` (`PCellF`, `P_pcell`, `UnsafeCellPermSem`), cross-thread
`CancelableInvariant.cinv`, 1-step `PL` atomics (`atomicLoad`, `atomicStore`, `cas`),
and logically-atomic `MagicSpecs.ofAtomic`:

1. **Reusable Ghost State (`AtomicMutexGpreS`, `AtomicMutexS`)**:
   - `AtomicModelF` (`ExclAuthUR (DiscreteO Int)`): logical value of `AtomicI32`.
   - `MutexF` (`(Option (Qp × Agree (DiscreteO (Option DataVal)))) × (Option (Qp × Agree (DiscreteO Qp)))`):
     fractional logical value (`mutexModel` / `mutexLocked`) + `Qp`-based exclusive park token (`mutexPark`).
2. **Part A — `AtomicI32` (`Sync` + `Send` + Logically Atomic `MagicSpecs.ofAtomic`)**:
   - `atomicI32Spec`, `atomicSemAdtEntry`, `atomic_new`, `atomic_into_inner`, `atomic_load`,
     `atomic_store`, `atomic_cas`, and a safe client opening `inv userN` (`userN ## syncN`)
     inside the `(E \ ↑syncN, ∅)` logical AU.
3. **Part B — Reusable Spin-Locked `Mutex<T>` (`unsafe impl Sync` when `T : Send`)**:
   - `mutexSpec τ`, `mutexSemAdtEntry`, `mutex_new`, `mutex_into_inner`, and monomorphized
     spin-locked `mutex_with_lock_<cb>` (`emitBack := false`), plus a safe client mutating
     through `&Mutex<Int>` twice with end-to-end Iris `.NotStuck` adequacy.
-/

/-! ## Section 1: Reusable Ghost State (`AtomicMutexGpreS`, `AtomicMutexS`) -/

section GhostFunctors

/-- Authoritative exclusive ghost functor for `AtomicI32` logical integer state. -/
abbrev AtomicModelF : COFE.OFunctorPre :=
  ExclAuth.ExclAuthURF (constOF (DiscreteO Int))

/-- Combined ghost functor for `Mutex<T>`:
    - First slot: fractional agreement on `Option LLBC.DataVal` (`some hv` unlocked, `none` locked).
    - Second slot: `Qp`-based exclusive park token (`mutexPark mid q_f q_p`). -/
abbrev MutexF : COFE.OFunctorPre :=
  ProdOF
    (constOF (Option (Prod Qp (Agree (DiscreteO (Option LLBC.DataVal))))))
    (constOF (Option (Prod Qp (Agree (DiscreteO Qp)))))

/-- Reusable pre-initialization ghost-state class for `AtomicI32` and `Mutex<T>`,
    suitable for inclusion in larger `GF` bundles (such as `UnsafeSpawnAndScope`). -/
class AtomicMutexGpreS (GF : BundledGFunctors) where
  atomicElem : ElemG GF AtomicModelF
  mutexElem : ElemG GF MutexF

attribute [reducible, instance] AtomicMutexGpreS.atomicElem AtomicMutexGpreS.mutexElem

/-- Canonical `BundledGFunctors` extending `LLBC.Iris.LLBCS` (indices `0..12`)
    with `AtomicModelF` (`13`) and `MutexF` (`14`). -/
def AtomicMutexS : BundledGFunctors
  | 0 => ⟨InvMapF⟩
  | 1 => ⟨constOF CoPsetDisjL⟩
  | 2 => ⟨constOF (DisjointLeibnizSet PosSet)⟩
  | 3 => ⟨Auth.AuthURF (constOF Credit)⟩
  | 4 => ⟨constOF (HeapView PL.FunName (Agree (DiscreteO PL.FunDecl)) PL.Iris.FnEnvF)⟩
  | 5 => ⟨constOF (HeapView PL.BlockId (Agree (DiscreteO Nat)) PL.MemF)⟩
  | 6 => ⟨constOF PL.Iris.NaHeapView⟩
  | 7 => ⟨constOF (HeapView LLBC.Iris.RtLoc (Agree (DiscreteO LLBC.Val)) LLBC.Iris.RtStateF)⟩
  | 8 => ⟨LLBC.Iris.LoanAddrF⟩
  | 9 => ⟨LLBC.Iris.PCellF⟩
  | 10 => ⟨NaInvF⟩
  | 11 => ⟨LLBC.Iris.NaCInv.NaCInvF⟩
  | 12 => ⟨CInvF⟩
  | 13 => ⟨AtomicModelF⟩
  | 14 => ⟨MutexF⟩
  | _ => ⟨constOF Unit⟩

instance instLLBCBaseGpreS_AtomicMutexS : LLBC.Iris.LLBCBaseGpreS .hasLC AtomicMutexS where
  toWsatGpreS := by
    constructor
    · exists 0
    · exists 1
    · exists 2
  toLcGpreS := by
    constructor
    · exists 3
  fn_pre := ⟨⟨4, rfl⟩⟩
  size_pre := ⟨⟨5, rfl⟩⟩
  cell_pre := ⟨6, rfl⟩
  loc_pre := ⟨⟨7, rfl⟩⟩
  loanAddrElem := ⟨8, rfl⟩
  pcellElem := ⟨9, rfl⟩
  naCInvG := { inv := ⟨10, rfl⟩, slot := ⟨11, rfl⟩ }
  cinvG := ⟨⟨12, rfl⟩⟩

instance instAtomicMutexGpreS_AtomicMutexS : AtomicMutexGpreS AtomicMutexS where
  atomicElem := ⟨13, rfl⟩
  mutexElem := ⟨14, rfl⟩

end GhostFunctors

section AtomicAndMutexTokens

variable {GF : BundledGFunctors} [AM : AtomicMutexGpreS GF]

/-! ### `AtomicI32` Ghost Tokens -/

/-- Authoritative `AtomicI32` state token (held inside `adtOwn` and `atomicSyncInv`). -/
def atomicAuth (aid : Nat) (n : Int) : IProp GF :=
  iOwn (E := AM.atomicElem) aid (ExclAuth.auth (DiscreteO.mk n))

/-- Client logical state token `atomicModel aid n` for `AtomicI32`. -/
def atomicModel (aid : Nat) (n : Int) : IProp GF :=
  iOwn (E := AM.atomicElem) aid (ExclAuth.frag (DiscreteO.mk n))

instance instTimelessAtomicAuth (aid : Nat) (n : Int) :
    BI.Timeless (PROP := IProp GF) (atomicAuth aid n) := by
  unfold atomicAuth; infer_instance

instance instTimelessAtomicModel (aid : Nat) (n : Int) :
    BI.Timeless (PROP := IProp GF) (atomicModel aid n) := by
  unfold atomicModel; infer_instance

theorem atomic_alloc (n : Int) :
    ⊢@{IProp GF} |==> ∃ aid : Nat, atomicAuth aid n ∗ atomicModel aid n := by
  have hv : ✓ ((ExclAuth.auth (DiscreteO.mk n) : ExclAuth.ExclAuthUR (A := DiscreteO Int)) •
      ExclAuth.frag (DiscreteO.mk n)) :=
    ExclAuth.valid
  imod iOwn_alloc (E := AM.atomicElem)
    (ExclAuth.auth (DiscreteO.mk n) • ExclAuth.frag (DiscreteO.mk n)) hv with ⟨%aid, Hown⟩
  imodintro
  iexists aid
  unfold atomicAuth atomicModel
  icases iOwn_op.mp $$ Hown with ⟨Ha, Hf⟩
  iframe Ha Hf

theorem atomic_agree {aid : Nat} {n₁ n₂ : Int} :
    ⊢@{IProp GF} atomicAuth aid n₁ -∗ atomicModel aid n₂ -∗ ⌜n₁ = n₂⌝ := by
  unfold atomicAuth atomicModel
  iintro Ha Hf
  icombine Ha Hf as H
  ihave %hv := iOwn_cmraValid $$ H
  ipureintro
  exact DiscreteO.eqv_inj (ExclAuth.agree hv)

theorem atomic_update {aid : Nat} {n₁ n₂ : Int} (n' : Int) :
    ⊢@{IProp GF} atomicAuth aid n₁ -∗ atomicModel aid n₂ ==∗
      atomicAuth aid n' ∗ atomicModel aid n' := by
  unfold atomicAuth atomicModel
  iintro Ha Hf
  have hupd :
      ((ExclAuth.auth (DiscreteO.mk n₁) : ExclAuth.ExclAuthUR (A := DiscreteO Int)) •
        ExclAuth.frag (DiscreteO.mk n₂)) ~~>
      (ExclAuth.auth (DiscreteO.mk n') • ExclAuth.frag (DiscreteO.mk n')) :=
    ExclAuth.update
  icombine Ha Hf as H
  imod iOwn_update hupd $$ H with H'
  imodintro
  icases iOwn_op.mp $$ H' with ⟨Ha', Hf'⟩
  iframe Ha' Hf'

theorem atomicModel_excl {aid : Nat} {n₁ n₂ : Int} :
    ⊢@{IProp GF} atomicModel aid n₁ -∗ atomicModel aid n₂ -∗ False := by
  unfold atomicModel
  iintro H1 H2
  icombine H1 H2 as H
  ihave %hv := iOwn_cmraValid $$ H
  iexfalso
  ipureintro
  exact (ExclAuth.frag_op_valid (A := DiscreteO Int)).mp hv

/-! ### `Mutex<T>` Ghost Tokens -/

/-- Fractional logical `Mutex` state token (`some hv` unlocked, `none` locked). -/
def mutexGhost (mid : Nat) (q : Qp) (st : Option LLBC.DataVal) : IProp GF :=
  iOwn (E := AM.mutexElem) mid (some (q, toAgree (DiscreteO.mk st)), none)

/-- Client logical `Mutex` model token when unlocked with value `hv`. -/
abbrev mutexModel (mid : Nat) (hv : LLBC.DataVal) : IProp GF :=
  mutexGhost mid (1 : Qp).half (some hv)

/-- Exclusive client logical `Mutex` token while the lock is held (`q = 1`, `none`). -/
abbrev mutexLocked (mid : Nat) : IProp GF :=
  mutexGhost mid (1 : Qp) none

/-- `Qp`-based exclusive parking agreement token for `Mutex` lock/unlock. -/
def mutexPark (mid : Nat) (q_f q_p : Qp) : IProp GF :=
  iOwn (E := AM.mutexElem) mid (none, some (q_f, toAgree (DiscreteO.mk q_p)))

instance instTimelessMutexGhost (mid : Nat) (q : Qp) (st : Option LLBC.DataVal) :
    BI.Timeless (PROP := IProp GF) (mutexGhost mid q st) := by
  unfold mutexGhost; infer_instance

instance instTimelessMutexPark (mid : Nat) (q_f q_p : Qp) :
    BI.Timeless (PROP := IProp GF) (mutexPark mid q_f q_p) := by
  unfold mutexPark; infer_instance

theorem mutexGhost_valid {mid : Nat} {q₁ q₂ : Qp} {st₁ st₂ : Option LLBC.DataVal} :
    ⊢@{IProp GF} mutexGhost mid q₁ st₁ -∗ mutexGhost mid q₂ st₂ -∗
      ⌜(q₁ + q₂).val ≤ 1 ∧ st₁ = st₂⌝ := by
  unfold mutexGhost
  iintro H1 H2
  icombine H1 H2 as H
  ihave %hv := iOwn_cmraValid $$ H
  ipureintro
  have hv1 := hv.1
  exact ⟨hv1.1, DiscreteO.eqv_inj (toAgree_op_valid_iff_eq.mp hv1.2)⟩

theorem mutexGhost_agree {mid : Nat} {q₁ q₂ : Qp} {st₁ st₂ : Option LLBC.DataVal} :
    ⊢@{IProp GF} mutexGhost mid q₁ st₁ -∗ mutexGhost mid q₂ st₂ -∗ ⌜st₁ = st₂⌝ := by
  iintro H1 H2
  icases mutexGhost_valid $$ H1 H2 with ⟨-, $⟩

theorem mutexGhost_one_l {mid : Nat} {q : Qp} {st₁ st₂ : Option LLBC.DataVal} :
    ⊢@{IProp GF} mutexGhost mid 1 st₁ -∗ mutexGhost mid q st₂ -∗ False := by
  iintro H1 H2
  icases mutexGhost_valid $$ H1 H2 with ⟨%hle, -⟩
  exact absurd hle (by have := q.2; have : (1 : Qp).val = 1 := rfl; grind)

theorem mutexGhost_combine {mid : Nat} {q₁ q₂ : Qp} {st : Option LLBC.DataVal} :
    mutexGhost (GF := GF) mid q₁ st ∗ mutexGhost mid q₂ st ⊢
      mutexGhost mid (q₁ + q₂) st := by
  unfold mutexGhost
  have heq :
      ((some (q₁ + q₂, toAgree (DiscreteO.mk st)),
          (none : Option (Prod Qp (Agree (DiscreteO Qp))))) : MutexF.ap (IProp GF)) =
      (some (q₁, toAgree (DiscreteO.mk st)), (none : Option (Prod Qp (Agree (DiscreteO Qp))))) •
      (some (q₂, toAgree (DiscreteO.mk st)), (none : Option (Prod Qp (Agree (DiscreteO Qp))))) :=
    Prod.ext (congrArg some (Prod.ext rfl Agree.idemp.symm)) rfl
  rw [heq]
  exact iOwn_op.mpr

theorem mutexGhost_split {mid : Nat} {st : Option LLBC.DataVal} :
    mutexGhost (GF := GF) mid 1 st ⊢
      mutexGhost mid (1 : Qp).half st ∗ mutexGhost mid (1 : Qp).half st := by
  unfold mutexGhost
  have heq :
      ((some ((1 : Qp), toAgree (DiscreteO.mk st)),
          (none : Option (Prod Qp (Agree (DiscreteO Qp))))) : MutexF.ap (IProp GF)) =
      (some ((1 : Qp).half, toAgree (DiscreteO.mk st)), (none : Option (Prod Qp (Agree (DiscreteO Qp))))) •
      (some ((1 : Qp).half, toAgree (DiscreteO.mk st)), (none : Option (Prod Qp (Agree (DiscreteO Qp))))) :=
    Prod.ext (congrArg some (Prod.ext (Qp.half_add_half 1).symm Agree.idemp.symm)) rfl
  rw [heq]
  exact iOwn_op.mp

theorem mutexGhost_update {mid : Nat} {st : Option LLBC.DataVal} (st' : Option LLBC.DataVal) :
    ⊢@{IProp GF} mutexGhost mid 1 st ==∗ mutexGhost mid 1 st' := by
  unfold mutexGhost
  iintro H
  have hupd_inner : ((1 : Qp), toAgree (DiscreteO.mk st)) ~~>
      ((1 : Qp), toAgree (DiscreteO.mk st')) := by
    refine Update.discrete.mpr fun mz hv => ?_
    match mz with
    | none => exact ⟨Qp.valid_one, Agree.toAgree_valid⟩
    | some z =>
      have hle : ((1 : Qp) + z.1).val ≤ 1 := hv.1
      have hpos : (0 : Rat) < z.1.val := z.1.2
      have h1 : (1 : Qp).val = 1 := rfl
      grind
  have hupd :
      ((some ((1 : Qp), toAgree (DiscreteO.mk st)),
          (none : Option (Prod Qp (Agree (DiscreteO Qp))))) : MutexF.ap (IProp GF)) ~~>
      (some ((1 : Qp), toAgree (DiscreteO.mk st')), none) :=
    Update.prod _ (.option _ _ hupd_inner) .id
  iapply iOwn_update hupd $$ H

theorem mutexPark_valid {mid : Nat} {q_f1 q_f2 q_p1 q_p2 : Qp} :
    ⊢@{IProp GF} mutexPark mid q_f1 q_p1 -∗ mutexPark mid q_f2 q_p2 -∗
      ⌜(q_f1 + q_f2).val ≤ 1 ∧ q_p1 = q_p2⌝ := by
  unfold mutexPark
  iintro H1 H2
  icombine H1 H2 as H
  ihave %hv := iOwn_cmraValid $$ H
  ipureintro
  have hv2 := hv.2
  exact ⟨hv2.1, DiscreteO.eqv_inj (toAgree_op_valid_iff_eq.mp hv2.2)⟩

theorem mutexPark_agree {mid : Nat} {q_f1 q_f2 q_p1 q_p2 : Qp} :
    ⊢@{IProp GF} mutexPark mid q_f1 q_p1 -∗ mutexPark mid q_f2 q_p2 -∗ ⌜q_p1 = q_p2⌝ := by
  iintro H1 H2
  icases mutexPark_valid $$ H1 H2 with ⟨-, $⟩

theorem mutexPark_one_l {mid : Nat} {q_f q_p1 q_p2 : Qp} :
    ⊢@{IProp GF} mutexPark mid 1 q_p1 -∗ mutexPark mid q_f q_p2 -∗ False := by
  iintro H1 H2
  icases mutexPark_valid $$ H1 H2 with ⟨%hle, -⟩
  exact absurd hle (by have := q_f.2; have : (1 : Qp).val = 1 := rfl; grind)

theorem mutexPark_combine {mid : Nat} {q_f1 q_f2 q_p : Qp} :
    mutexPark (GF := GF) mid q_f1 q_p ∗ mutexPark mid q_f2 q_p ⊢
      mutexPark mid (q_f1 + q_f2) q_p := by
  unfold mutexPark
  have heq :
      (((none : Option (Prod Qp (Agree (DiscreteO (Option LLBC.DataVal))))),
          some (q_f1 + q_f2, toAgree (DiscreteO.mk q_p))) : MutexF.ap (IProp GF)) =
      ((none : Option (Prod Qp (Agree (DiscreteO (Option LLBC.DataVal))))), some (q_f1, toAgree (DiscreteO.mk q_p))) •
      ((none : Option (Prod Qp (Agree (DiscreteO (Option LLBC.DataVal))))), some (q_f2, toAgree (DiscreteO.mk q_p))) :=
    Prod.ext rfl (congrArg some (Prod.ext rfl Agree.idemp.symm))
  rw [heq]
  exact iOwn_op.mpr

theorem mutexPark_update {mid : Nat} {q_old q_new : Qp} :
    ⊢@{IProp GF} mutexPark mid 1 q_old ==∗
      mutexPark mid (1 : Qp).half q_new ∗ mutexPark mid (1 : Qp).half q_new := by
  unfold mutexPark
  iintro Hpark
  have hupd_inner : ((1 : Qp), toAgree (DiscreteO.mk q_old)) ~~>
      ((1 : Qp), toAgree (DiscreteO.mk q_new)) := by
    refine Update.discrete.mpr fun mz hv => ?_
    match mz with
    | none => exact ⟨Qp.valid_one, Agree.toAgree_valid⟩
    | some z =>
      have hle : ((1 : Qp) + z.1).val ≤ 1 := hv.1
      have hpos : (0 : Rat) < z.1.val := z.1.2
      have h1 : (1 : Qp).val = 1 := rfl
      grind
  have hupd :
      (((none : Option (Prod Qp (Agree (DiscreteO (Option LLBC.DataVal))))),
          some ((1 : Qp), toAgree (DiscreteO.mk q_old))) : MutexF.ap (IProp GF)) ~~>
      (none, some ((1 : Qp), toAgree (DiscreteO.mk q_new))) :=
    Update.prod _ .id (.option _ _ hupd_inner)
  imod iOwn_update hupd $$ Hpark with Hpark'
  have heq :
      (((none : Option (Prod Qp (Agree (DiscreteO (Option LLBC.DataVal))))),
          some ((1 : Qp), toAgree (DiscreteO.mk q_new))) : MutexF.ap (IProp GF)) =
      ((none : Option (Prod Qp (Agree (DiscreteO (Option LLBC.DataVal))))), some ((1 : Qp).half, toAgree (DiscreteO.mk q_new))) •
      ((none : Option (Prod Qp (Agree (DiscreteO (Option LLBC.DataVal))))), some ((1 : Qp).half, toAgree (DiscreteO.mk q_new))) :=
    Prod.ext rfl (congrArg some (Prod.ext (Qp.half_add_half 1).symm Agree.idemp.symm))
  rw [heq]
  imodintro
  icases iOwn_op.mp $$ Hpark' with ⟨H1, H2⟩
  iframe H1 H2

theorem mutex_alloc (hv : LLBC.DataVal) :
    ⊢@{IProp GF} |==> ∃ mid : Nat,
      mutexGhost mid (1 : Qp).half (some hv) ∗ mutexModel mid hv ∗ mutexPark mid 1 1 := by
  let a_half : Option (Prod Qp (Agree (DiscreteO (Option LLBC.DataVal)))) ×
      Option (Prod Qp (Agree (DiscreteO Qp))) :=
    (some ((1 : Qp).half, toAgree (DiscreteO.mk (some hv))), none)
  let a_pk : Option (Prod Qp (Agree (DiscreteO (Option LLBC.DataVal)))) ×
      Option (Prod Qp (Agree (DiscreteO Qp))) :=
    (none, some ((1 : Qp), toAgree (DiscreteO.mk (1 : Qp))))
  have hv_all : ✓ ((a_half • a_half) • a_pk) := by
    have heq_half : a_half • a_half =
        (some ((1 : Qp), toAgree (DiscreteO.mk (some hv))),
          (none : Option (Prod Qp (Agree (DiscreteO Qp))))) :=
      Prod.ext (congrArg some (Prod.ext (Qp.half_add_half 1) Agree.idemp)) rfl
    rw [heq_half]
    exact ⟨⟨Qp.valid_one, Agree.toAgree_valid⟩, ⟨Qp.valid_one, Agree.toAgree_valid⟩⟩
  imod iOwn_alloc (E := AM.mutexElem) ((a_half • a_half) • a_pk) hv_all with ⟨%mid, Hown⟩
  imodintro
  iexists mid
  icases iOwn_op.mp $$ Hown with ⟨Hgh, Hpk⟩
  icases iOwn_op.mp $$ Hgh with ⟨Hgh1, Hgh2⟩
  unfold mutexModel mutexGhost mutexPark
  iframe Hgh1 Hgh2 Hpk

end AtomicAndMutexTokens

/-! ## Section 2: `SemAdtEntry` for `AtomicI32` and `Mutex<T>`, and `atomicMutexAdtEnv` -/

section SemAdtEntries

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [AtomicMutexGpreS GF]

local instance instInvGS_adt [inst : PL.Iris.PLGS hlc GF] : InvGS_gen hlc GF := inst.invGS

/-- `LLBC.AdtSpec` for `AtomicI32`: 1-cell `!Freeze`, `Send`, `Sync` wrapper with `Nat` model (`aid`). -/
@[reducible] def atomicI32Spec : LLBC.AdtSpec :=
  .mk "AtomicI32" .nil 0 .nat { isFreeze := Bool.false, isSend := Bool.true, isSync := Bool.true }

/-- Cross-thread synchronization invariant body for `&AtomicI32`:
    couples VerusBelt `pcellFrag cid (some [.lit (.int n)])` with authoritative `atomicAuth aid n`. -/
def atomicSyncInv (cid : LLBC.CellId) (aid : Nat) : IProp GF :=
  iprop(∃ n : Int, LLBC.Iris.pcellFrag cid (some [.lit (.int n)]) ∗ atomicAuth aid n)

instance instTimelessAtomicSyncInv (cid : LLBC.CellId) (aid : Nat) :
    BI.Timeless (PROP := IProp GF) (atomicSyncInv cid aid) := by
  unfold atomicSyncInv; infer_instance

/-- `SemAdtEntry` for `AtomicI32`:
    - `adtOwn`: `γt`-independent (`Send` by `rfl`), owns `pcellAuth`/`pcellPark`/`pcellFrag` and `atomicAuth`.
    - `adtShr`: `γt`-independent (`unsafe impl Sync` by `rfl`), delegates `a` to `P_pcell` and
      wraps `atomicSyncInv` in `CancelableInvariant.cinv (libSyncN .@ aid)`. -/
def atomicSemAdtEntry : LLBC.Iris.SemAdtEntry hlc GF atomicI32Spec where
  adtOwn _ mv aux vs :=
    match mv, aux with
    | .nat aid, .nat cid =>
      iprop(∃ n : Int, ⌜vs = [.lit (.int n)]⌝ ∗
        LLBC.Iris.pcellAuth cid (some [.lit (.int n)]) ∗
        (∃ q_i, LLBC.Iris.pcellPark cid 1 q_i) ∗
        LLBC.Iris.pcellFrag cid (some [.lit (.int n)]) ∗
        atomicAuth aid n)
    | _, _ => iprop(False)
  adtShr _ q a mv aux :=
    match mv, aux with
    | .nat aid, .prod (.nat cid) (.prod (.nat γ_sh) (.nat γ_a)) =>
      iprop(
        CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid) γ_sh
          (LLBC.Iris.P_pcell a .int cid γ_sh) ∗
        CancelableInvariant.own γ_sh q ∗
        CancelableInvariant.cinv (LLBC.Iris.libSyncN .@ aid) γ_a (atomicSyncInv cid aid) ∗
        CancelableInvariant.own γ_a q)
    | _, _ => iprop(False)
  timeless_own _ mv aux _ := by
    cases mv <;> cases aux <;> infer_instance
  fractional_shr _ a mv aux := by
    cases mv with
    | nat aid =>
      cases aux with
      | prod cid_v rest =>
        cases cid_v with
        | nat cid =>
          cases rest with
          | prod gsh_v ga_v =>
            cases gsh_v with
            | nat γ_sh =>
              cases ga_v with
              | nat γ_a =>
                dsimp only
                refine ⟨fun p q => ⟨?_, ?_⟩⟩
                · iintro ⟨#Hc1, Ho1, #Hc2, Ho2⟩
                  icases (Fractional.fractional (Φ := fun r => CancelableInvariant.own (GF := GF) γ_sh r) p q).mp
                    $$ Ho1 with ⟨Ho1a, Ho1b⟩
                  icases (Fractional.fractional (Φ := fun r => CancelableInvariant.own (GF := GF) γ_a r) p q).mp
                    $$ Ho2 with ⟨Ho2a, Ho2b⟩
                  isplitl [Ho1a Ho2a] <;> (iframe Hc1 Hc2; iframe)
                · iintro ⟨⟨#Hc1, Ho1a, #Hc2, Ho2a⟩, ⟨_, Ho1b, _, Ho2b⟩⟩
                  iframe Hc1 Hc2
                  isplitl [Ho1a Ho1b]
                  · iapply (Fractional.fractional (Φ := fun r => CancelableInvariant.own (GF := GF) γ_sh r) p q).mpr
                    iframe Ho1a Ho1b
                  · iapply (Fractional.fractional (Φ := fun r => CancelableInvariant.own (GF := GF) γ_a r) p q).mpr
                    iframe Ho2a Ho2b
              | _ => exact ⟨fun _ _ => ⟨by iintro H; iexfalso; iexact H, by iintro ⟨H, _⟩; iexact H⟩⟩
            | _ => exact ⟨fun _ _ => ⟨by iintro H; iexfalso; iexact H, by iintro ⟨H, _⟩; iexact H⟩⟩
          | _ => exact ⟨fun _ _ => ⟨by iintro H; iexfalso; iexact H, by iintro ⟨H, _⟩; iexact H⟩⟩
        | _ => exact ⟨fun _ _ => ⟨by iintro H; iexfalso; iexact H, by iintro ⟨H, _⟩; iexact H⟩⟩
      | _ => exact ⟨fun _ _ => ⟨by iintro H; iexfalso; iexact H, by iintro ⟨H, _⟩; iexact H⟩⟩
    | _ => exact ⟨fun _ _ => ⟨by iintro H; iexfalso; iexact H, by iintro ⟨H, _⟩; iexact H⟩⟩
  share := by
    intro E γt a mv ownAux vs _
    cases mv with
    | nat aid =>
      cases ownAux with
      | nat cid =>
        iintro ⟨Hsl, %n, %hvs, Hauth, Hpark, Hfrag, Ha_auth⟩
        subst hvs
        imod LLBC.Iris.pcell_share (τ := .int) $$ Hsl [] Hauth Hpark with ⟨%γ_sh, #Hcinv_p, Hown_p⟩
        · ipureintro; rfl
        imod CancelableInvariant.alloc E (LLBC.Iris.libSyncN .@ aid) (atomicSyncInv cid aid)
          $$ [Hfrag Ha_auth] with ⟨%γ_a, #Hcinv_a, Hown_a⟩
        · inext; unfold atomicSyncInv; iexists n; iframe Hfrag Ha_auth
        imodintro
        iexists (.prod (.nat cid) (.prod (.nat γ_sh) (.nat γ_a)))
        dsimp only
        iframe Hcinv_p Hown_p Hcinv_a Hown_a
      | _ => iintro ⟨_, H⟩; iexfalso; iexact H
    | _ => iintro ⟨_, H⟩; iexfalso; iexact H
  unshare := by
    intro E γt a mv shrAux hsub
    cases mv with
    | nat aid =>
      cases shrAux with
      | prod cid_v rest =>
        cases cid_v with
        | nat cid =>
          cases rest with
          | prod gsh_v ga_v =>
            cases gsh_v with
            | nat γ_sh =>
              cases ga_v with
              | nat γ_a =>
                iintro ⟨#Hcinv_p, Hown_p, #Hcinv_a, Hown_a⟩
                imod LLBC.Iris.pcell_unshare hsub $$ Hcinv_p Hown_p
                  with ⟨%vs', %hlen', Hsl, Hauth, Hpark⟩
                have hsub_a : ↑(LLBC.Iris.libSyncN .@ aid) ⊆ E :=
                  CoPset.subseteq_trans (nclose_subseteq _ _)
                    (CoPset.subseteq_trans LLBC.Iris.libSyncN_sub_syncN hsub)
                imod CancelableInvariant.cancel E hsub_a $$ Hcinv_a Hown_a with >Hinv
                unfold atomicSyncInv
                icases Hinv with ⟨%n, Hfrag, Ha_auth⟩
                icases LLBC.Iris.pcellAuth_frag_agree $$ Hauth Hfrag with %heq_vs
                injection heq_vs with heq_vs'
                subst heq_vs'
                imodintro
                iexists (.nat cid), [.lit (.int n)]
                isplit; · ipureintro; rfl
                iframe Hsl
                dsimp only
                iexists n
                isplit; · ipureintro; rfl
                iframe Hauth Hpark Hfrag Ha_auth
              | _ => iintro H; iexfalso; iexact H
            | _ => iintro H; iexfalso; iexact H
          | _ => iintro H; iexfalso; iexact H
        | _ => iintro H; iexfalso; iexact H
      | _ => iintro H; iexfalso; iexact H
    | _ => iintro H; iexfalso; iexact H
  hSend _ _ _ _ _ _ _ := BI.entails_refl
  hSync _ _ _ _ _ _ _ _ := BI.entails_refl

/-- Open `UnsafeCell` cell permission over any `SemTyInterp` using only `[LLBCBaseGS hlc GF]`.
    Definitionally equal to `LLBC.Iris.UnsafeCellPermSem` whenever `[LLBC.Iris.LLBCGS hlc GF]` is in scope. -/
def unsafeCellPermSem (I_T : LLBC.Iris.SemTyInterp hlc GF) (γt : LLBC.ThreadId)
    (cid : LLBC.CellId) (v : LLBC.Val) : IProp GF :=
  iprop(∃ vs : PL.PLVal, LLBC.Iris.pcellFrag cid (some vs) ∗ I_T.own γt v vs)

instance instTimelessUnsafeCellPermSemLocal (I_T : LLBC.Iris.SemTyInterp hlc GF)
    (γt : LLBC.ThreadId) (cid : CellId) (v : LLBC.Val) :
    BI.Timeless (PROP := IProp GF) (unsafeCellPermSem I_T γt cid v) := by
  unfold unsafeCellPermSem
  haveI := fun vs => I_T.timeless_own γt v vs
  infer_instance

omit [AtomicMutexGpreS GF] in
theorem unsafeCellPermSem_send {τ : LLBC.Ty} {I_T : LLBC.Iris.SemTyInterp hlc GF} {cid : CellId}
    {v : LLBC.Val} {hv : LLBC.DataVal} {γt γt' : LLBC.ThreadId}
    (hsend : LLBC.Iris.IsSemSend τ I_T) (hplain : LLBC.OwnPlainValTyLLBC τ v hv) :
    unsafeCellPermSem I_T γt cid v ⊢@{IProp GF} unsafeCellPermSem I_T γt' cid v := by
  unfold unsafeCellPermSem
  iintro ⟨%vs, Hfrag, Hown⟩
  iexists vs; iframe Hfrag
  iapply hsend hv v vs γt γt' hplain $$ Hown

/-- `LLBC.AdtSpec` for `Mutex<T>`: `(1 + τ.sizeof)`-cell `!Freeze` wrapper with
    `isSend := τ.isSend` and `isSync := τ.isSend` (`unsafe impl Sync` when `T : Send`). -/
@[reducible] def mutexSpec (τ : LLBC.Ty) : LLBC.AdtSpec :=
  .mk "Mutex" (.cons τ .nil) τ.sizeof .nat
    { isFreeze := Bool.false, isSend := τ.isSend, isSync := τ.isSend }

/-- Cross-thread synchronization invariant body for `&Mutex<T>`:
    - Unlocked: `lk = 0`, valid `v`/`hv` on some `γt_src`, `unsafeCellPermSem I_T γt_src cid_v v`,
      `mutexGhost mid (1.half) (some hv)`, and `∃ q_i, mutexPark mid 1 q_i`.
    - Locked: `lk = 1`, `mutexPark mid (1.half) q_p`, `cinv.own γ_m q_p`, and `cinv.own γ_sh_v q_p`. -/
def mutexSyncInv (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF)
    (cid_lk cid_v : LLBC.CellId) (mid γ_m γ_sh_v : GName) : IProp GF :=
  iprop(
    (LLBC.Iris.pcellFrag cid_lk (some [.lit (.int 0)]) ∗
      ∃ (v : LLBC.Val) (hv : LLBC.DataVal) (γt_src : LLBC.ThreadId),
        ⌜LLBC.OwnPlainValTyLLBC τ v hv⌝ ∗
        unsafeCellPermSem I_T γt_src cid_v v ∗
        mutexGhost mid (1 : Qp).half (some hv) ∗
        (∃ q_i : Qp, mutexPark mid 1 q_i)) ∨
    (LLBC.Iris.pcellFrag cid_lk (some [.lit (.int 1)]) ∗
      ∃ q_p : Qp,
        mutexPark mid (1 : Qp).half q_p ∗
        CancelableInvariant.own γ_m q_p ∗
        CancelableInvariant.own γ_sh_v q_p))

instance instTimelessMutexSyncInv (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF)
    (cid_lk cid_v : LLBC.CellId) (mid γ_m γ_sh_v : GName) :
    BI.Timeless (PROP := IProp GF) (mutexSyncInv τ I_T cid_lk cid_v mid γ_m γ_sh_v) := by
  unfold mutexSyncInv
  haveI := fun (γt_src : LLBC.ThreadId) (v : LLBC.Val) =>
    instTimelessUnsafeCellPermSemLocal I_T γt_src cid_v v
  infer_instance

/-- `SemAdtEntry` for `Mutex<T>` parameterized by inner type `τ` and semantic interpretation `I_T`. -/
def mutexSemAdtEntry (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF) :
    LLBC.Iris.SemAdtEntry hlc GF (mutexSpec τ) where
  adtOwn γt mv aux vs :=
    match mv, aux with
    | .nat mid, .prod (.nat cid_lk) (.nat cid_v) =>
      iprop(∃ (v : LLBC.Val) (hv : LLBC.DataVal) (vs_v : PL.PLVal),
        ⌜τ.isSend = Bool.true ∧ LLBC.Iris.IsSemSend τ I_T ∧
          LLBC.OwnPlainValTyLLBC τ v hv ∧
          vs = .lit (.int 0) :: vs_v ∧ vs_v.length = τ.sizeof⌝ ∗
        LLBC.Iris.pcellAuth cid_lk (some [.lit (.int 0)]) ∗
        (∃ q_i, LLBC.Iris.pcellPark cid_lk 1 q_i) ∗
        LLBC.Iris.pcellFrag cid_lk (some [.lit (.int 0)]) ∗
        LLBC.Iris.pcellAuth cid_v (some vs_v) ∗
        (∃ q_i, LLBC.Iris.pcellPark cid_v 1 q_i) ∗
        unsafeCellPermSem I_T γt cid_v v ∗
        mutexGhost mid (1 : Qp).half (some hv) ∗
        (∃ q_i, mutexPark mid 1 q_i))
    | _, _ => iprop(False)
  adtShr _ q a mv aux :=
    match mv, aux with
    | .nat mid, .prod (.nat cid_lk) (.prod (.nat cid_v) (.prod (.nat γ_sh_lk) (.prod (.nat γ_sh_v) (.nat γ_m)))) =>
      iprop(
        ⌜τ.isSend = Bool.true ∧ LLBC.Iris.IsSemSend τ I_T⌝ ∗
        CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_lk) γ_sh_lk
          (LLBC.Iris.P_pcell a .int cid_lk γ_sh_lk) ∗
        CancelableInvariant.own γ_sh_lk q ∗
        CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_v) γ_sh_v
          (LLBC.Iris.P_pcell (a.shift 1) τ cid_v γ_sh_v) ∗
        CancelableInvariant.own γ_sh_v q ∗
        CancelableInvariant.cinv (LLBC.Iris.libSyncN .@ mid) γ_m
          (mutexSyncInv τ I_T cid_lk cid_v mid γ_m γ_sh_v) ∗
        CancelableInvariant.own γ_m q)
    | _, _ => iprop(False)
  timeless_own γt mv aux _ := by
    haveI := fun (v : LLBC.Val) (cid_v : LLBC.CellId) =>
      instTimelessUnsafeCellPermSemLocal I_T γt cid_v v
    cases mv with
    | nat _ =>
      cases aux with
      | prod a b => cases a <;> cases b <;> infer_instance
      | _ => infer_instance
    | _ => infer_instance
  fractional_shr _ a mv aux := by
    cases mv with
    | nat mid =>
      cases aux with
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
                        dsimp only
                        refine ⟨fun p q => ⟨?_, ?_⟩⟩
                        · iintro ⟨#Hpure, #Hc1, Ho1, #Hc2, Ho2, #Hc3, Ho3⟩
                          icases (Fractional.fractional (Φ := fun r => CancelableInvariant.own (GF := GF) γ_sh_lk r) p q).mp
                            $$ Ho1 with ⟨Ho1a, Ho1b⟩
                          icases (Fractional.fractional (Φ := fun r => CancelableInvariant.own (GF := GF) γ_sh_v r) p q).mp
                            $$ Ho2 with ⟨Ho2a, Ho2b⟩
                          icases (Fractional.fractional (Φ := fun r => CancelableInvariant.own (GF := GF) γ_m r) p q).mp
                            $$ Ho3 with ⟨Ho3a, Ho3b⟩
                          isplitl [Ho1a Ho2a Ho3a] <;> (iframe Hpure Hc1 Hc2 Hc3; iframe)
                        · iintro ⟨⟨#Hpure, #Hc1, Ho1a, #Hc2, Ho2a, #Hc3, Ho3a⟩,
                                  ⟨_, _, Ho1b, _, Ho2b, _, Ho3b⟩⟩
                          iframe Hpure Hc1 Hc2 Hc3
                          isplitl [Ho1a Ho1b]
                          · iapply (Fractional.fractional (Φ := fun r => CancelableInvariant.own (GF := GF) γ_sh_lk r) p q).mpr
                            iframe Ho1a Ho1b
                          isplitl [Ho2a Ho2b]
                          · iapply (Fractional.fractional (Φ := fun r => CancelableInvariant.own (GF := GF) γ_sh_v r) p q).mpr
                            iframe Ho2a Ho2b
                          · iapply (Fractional.fractional (Φ := fun r => CancelableInvariant.own (GF := GF) γ_m r) p q).mpr
                            iframe Ho3a Ho3b
                      | _ => exact ⟨fun _ _ => ⟨by iintro H; iexfalso; iexact H, by iintro ⟨H, _⟩; iexact H⟩⟩
                    | _ => exact ⟨fun _ _ => ⟨by iintro H; iexfalso; iexact H, by iintro ⟨H, _⟩; iexact H⟩⟩
                  | _ => exact ⟨fun _ _ => ⟨by iintro H; iexfalso; iexact H, by iintro ⟨H, _⟩; iexact H⟩⟩
                | _ => exact ⟨fun _ _ => ⟨by iintro H; iexfalso; iexact H, by iintro ⟨H, _⟩; iexact H⟩⟩
              | _ => exact ⟨fun _ _ => ⟨by iintro H; iexfalso; iexact H, by iintro ⟨H, _⟩; iexact H⟩⟩
            | _ => exact ⟨fun _ _ => ⟨by iintro H; iexfalso; iexact H, by iintro ⟨H, _⟩; iexact H⟩⟩
          | _ => exact ⟨fun _ _ => ⟨by iintro H; iexfalso; iexact H, by iintro ⟨H, _⟩; iexact H⟩⟩
        | _ => exact ⟨fun _ _ => ⟨by iintro H; iexfalso; iexact H, by iintro ⟨H, _⟩; iexact H⟩⟩
      | _ => exact ⟨fun _ _ => ⟨by iintro H; iexfalso; iexact H, by iintro ⟨H, _⟩; iexact H⟩⟩
    | _ => exact ⟨fun _ _ => ⟨by iintro H; iexfalso; iexact H, by iintro ⟨H, _⟩; iexact H⟩⟩
  share := by
    intro E γt a mv ownAux vs _
    cases mv with
    | nat mid =>
      cases ownAux with
      | prod a1 b1 =>
        cases a1 with
        | nat cid_lk =>
          cases b1 with
          | nat cid_v =>
            iintro ⟨Hsl, %v, %hv, %vs_v, ⟨%hsend, %hSemSend, %hplain, %hvs, %hlen_v⟩,
              Hauth_lk, Hpark_lk, Hfrag_lk, Hauth_v, Hpark_v, Hperm_v, Hgh, Hpark_m⟩
            subst hvs
            icases (BIBase.BiEntails.of_eq
                (PL.Iris.pointsToSlice_cons a (.own 1) (.lit (.int 0)) vs_v)).mp $$ Hsl
              with ⟨Hcell_lk, Hsl_v⟩
            have Hsl_lk : (a ↦slice{.own 1} [.lit (.int 0)]) ⊣⊢@{IProp GF} (a ↦cell .lit (.int 0)) :=
              PL.Iris.pointsToSlice_singleton a (.own 1) (.lit (.int 0))
            ihave Hsl_lk' := Hsl_lk.mpr $$ Hcell_lk
            imod LLBC.Iris.pcell_share (τ := .int) $$ Hsl_lk' [] Hauth_lk Hpark_lk
              with ⟨%γ_sh_lk, #Hcinv_lk, Hown_lk⟩
            · ipureintro; rfl
            imod LLBC.Iris.pcell_share (τ := τ) $$ Hsl_v [] Hauth_v Hpark_v
              with ⟨%γ_sh_v, #Hcinv_v, Hown_v⟩
            · ipureintro; exact hlen_v
            imod CancelableInvariant.alloc_strong (fun _ => True) PredInfinite.true E
              (LLBC.Iris.libSyncN .@ mid) with ⟨%γ_m, _, Hown_m, Halloc_m⟩
            imod Halloc_m $$ %(mutexSyncInv τ I_T cid_lk cid_v mid γ_m γ_sh_v)
                [Hfrag_lk Hperm_v Hgh Hpark_m] with #Hcinv_m
            · inext
              unfold mutexSyncInv
              ileft
              iframe Hfrag_lk
              iexists v, hv, γt
              iframe Hperm_v Hgh Hpark_m
              ipureintro; exact hplain
            imodintro
            iexists (.prod (.nat cid_lk) (.prod (.nat cid_v) (.prod (.nat γ_sh_lk) (.prod (.nat γ_sh_v) (.nat γ_m)))))
            dsimp only
            iframe Hcinv_lk Hown_lk Hcinv_v Hown_v Hcinv_m Hown_m
            ipureintro; exact ⟨hsend, hSemSend⟩
          | _ => iintro ⟨_, H⟩; iexfalso; iexact H
        | _ => iintro ⟨_, H⟩; iexfalso; iexact H
      | _ => iintro ⟨_, H⟩; iexfalso; iexact H
    | _ => iintro ⟨_, H⟩; iexfalso; iexact H
  unshare := by
    intro E γt a mv shrAux hsub
    cases mv with
    | nat mid =>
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
                        iintro ⟨⟨%hsend, %hSemSend⟩,
                          #Hcinv_lk, Hown_lk, #Hcinv_v, Hown_v, #Hcinv_m, Hown_m⟩
                        have hsub_m : ↑(LLBC.Iris.libSyncN .@ mid) ⊆ E :=
                          CoPset.subseteq_trans (nclose_subseteq _ _)
                            (CoPset.subseteq_trans LLBC.Iris.libSyncN_sub_syncN hsub)
                        imod CancelableInvariant.cancel E hsub_m $$ Hcinv_m Hown_m with >Hbody
                        unfold mutexSyncInv
                        icases Hbody with (⟨Hfrag_lk, %v, %hv, %γt_src, %hplain, Hperm_v, Hgh, Hpark_m⟩ |
                            ⟨_, %q_p, -, -, Hown_v_bad⟩)
                        · imod LLBC.Iris.pcell_unshare hsub $$ Hcinv_lk Hown_lk
                            with ⟨%vs_lk, %hlen_lk, Hsl_lk, Hauth_lk, Hpark_lk⟩
                          icases LLBC.Iris.pcellAuth_frag_agree $$ Hauth_lk Hfrag_lk with %heq_lk
                          injection heq_lk with heq_lk'
                          subst heq_lk'
                          imod LLBC.Iris.pcell_unshare hsub $$ Hcinv_v Hown_v
                            with ⟨%vs_v, %hlen_v, Hsl_v, Hauth_v, Hpark_v⟩
                          ihave Hperm_v' : unsafeCellPermSem I_T γt cid_v v $$ [Hperm_v]
                          · iapply (unsafeCellPermSem_send hSemSend hplain) $$ Hperm_v
                          have Hsl_lk_cell : (a ↦slice{.own 1} [.lit (.int 0)]) ⊣⊢@{IProp GF}
                              (a ↦cell .lit (.int 0)) :=
                            PL.Iris.pointsToSlice_singleton a (.own 1) (.lit (.int 0))
                          icases Hsl_lk_cell.mp $$ Hsl_lk with Hcell_lk
                          imodintro
                          iexists (.prod (.nat cid_lk) (.nat cid_v)), (.lit (.int 0) :: vs_v)
                          isplit
                          · ipureintro; simp [LLBC.AdtSpec.sizeof, hlen_v]
                          isplitl [Hcell_lk Hsl_v]
                          · rw [PL.Iris.pointsToSlice_cons]
                            iframe Hcell_lk Hsl_v
                          · dsimp only
                            iexists v, hv, vs_v
                            iframe Hauth_lk Hpark_lk Hfrag_lk Hauth_v Hpark_v Hperm_v' Hgh Hpark_m
                            ipureintro; exact ⟨hsend, hSemSend, hplain, rfl, hlen_v⟩
                        · iexfalso
                          iapply CancelableInvariant.own_one_l $$ Hown_v Hown_v_bad
                      | _ => iintro H; iexfalso; iexact H
                    | _ => iintro H; iexfalso; iexact H
                  | _ => iintro H; iexfalso; iexact H
                | _ => iintro H; iexfalso; iexact H
              | _ => iintro H; iexfalso; iexact H
            | _ => iintro H; iexfalso; iexact H
          | _ => iintro H; iexfalso; iexact H
        | _ => iintro H; iexfalso; iexact H
      | _ => iintro H; iexfalso; iexact H
    | _ => iintro H; iexfalso; iexact H
  hSend _ mv aux _ γt γt' _ := by
    cases mv with
    | nat mid =>
      cases aux with
      | prod a1 b1 =>
        cases a1 with
        | nat cid_lk =>
          cases b1 with
          | nat cid_v =>
            iintro ⟨%v, %hv, %vs_v, ⟨%hsend, %hSemSend, %hplain, %hvs, %hlen_v⟩,
              Hauth_lk, Hpark_lk, Hfrag_lk, Hauth_v, Hpark_v, Hperm_v, Hgh, Hpark_m⟩
            iexists v, hv, vs_v
            iframe Hauth_lk Hpark_lk Hfrag_lk Hauth_v Hpark_v Hgh Hpark_m
            isplit; · ipureintro; exact ⟨hsend, hSemSend, hplain, hvs, hlen_v⟩
            iapply (unsafeCellPermSem_send hSemSend hplain) $$ Hperm_v
          | _ => exact BI.entails_refl
        | _ => exact BI.entails_refl
      | _ => exact BI.entails_refl
    | _ => exact BI.entails_refl
  hSync _ _ _ _ _ _ _ _ := BI.entails_refl

/-- Combined `SemAdtEnv` for `AtomicI32` and `Mutex<T>`. -/
def atomicMutexAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [AtomicMutexGpreS GF] :
    LLBC.Iris.SemAdtEnv hlc GF
  | s, args =>
    if h : s = atomicI32Spec then
      cast (congrArg (LLBC.Iris.SemAdtEntry hlc GF) h.symm) atomicSemAdtEntry
    else match args with
    | [(_, I_T)] =>
      match s.typeArgs with
      | .cons τ .nil =>
        if hτ : s = mutexSpec τ then
          cast (congrArg (LLBC.Iris.SemAdtEntry hlc GF) hτ.symm) (mutexSemAdtEntry τ I_T)
        else
          LLBC.Iris.SemAdtEntry.empty s
      | _ => LLBC.Iris.SemAdtEntry.empty s
    | _ => LLBC.Iris.SemAdtEntry.empty s

theorem atomicMutexAdtEnv_wf {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [AtomicMutexGpreS GF] :
    LLBC.Iris.WellFormedSemAdtEnv (atomicMutexAdtEnv (hlc := hlc) (GF := GF)) :=
  LLBC.Iris.WellFormedSemAdtEnv.ofEntries _

@[simp]
theorem evalAdtSpecSem_atomicI32 {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [AtomicMutexGpreS GF] :
    LLBC.Iris.evalAdtSpecSem (atomicMutexAdtEnv (hlc := hlc) (GF := GF)) atomicI32Spec =
      atomicSemAdtEntry := by
  rw [LLBC.Iris.evalAdtSpecSem_eq]
  dsimp only [atomicMutexAdtEnv]
  rw [dite_eq_left_of_eq_true (eq_true rfl)]
  exact cast_eq _ _

@[simp]
theorem evalAdtSpecSem_mutex {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [AtomicMutexGpreS GF] (τ : LLBC.Ty) :
    LLBC.Iris.evalAdtSpecSem (atomicMutexAdtEnv (hlc := hlc) (GF := GF)) (mutexSpec τ) =
      mutexSemAdtEntry τ (LLBC.Iris.evalTySem (atomicMutexAdtEnv (hlc := hlc) (GF := GF)) τ) := by
  rw [LLBC.Iris.evalAdtSpecSem_eq]
  dsimp only [atomicMutexAdtEnv, LLBC.Iris.evalTyListSem]
  have hne : mutexSpec τ ≠ atomicI32Spec := by
    intro h
    have hname : ("Mutex" : String) = "AtomicI32" := congrArg LLBC.AdtSpec.name h
    exact absurd hname (by decide)
  rw [dite_eq_right_of_eq_false (eq_false hne)]
  have hta : (mutexSpec τ).typeArgs = .cons τ .nil := rfl
  rw [hta]
  dsimp only [LLBC.Iris.evalTyListSem]
  rw [dite_eq_left_of_eq_true (eq_true rfl)]
  exact cast_eq _ _

/-- Canonical `AtomicMutexGpreS GF` picked from `Nonempty (AtomicMutexGpreS GF)` so
    `LinkedProg.adtEnv` (which only receives `[LLBCBaseGS hlc GF]`) agrees with the
    instance used inside `pl_adequate_*_gen`. -/
@[instance_reducible]
noncomputable def chosenAtomicMutexGpreS (GF : BundledGFunctors)
    (h : Nonempty (AtomicMutexGpreS GF)) : AtomicMutexGpreS GF :=
  Classical.choice h

/-- `SemAdtEnv` adapter for `LinkedProg.adtEnv`: dispatches to `atomicMutexAdtEnv` whenever
    `AtomicMutexGpreS GF` is inhabited, and falls back to `SemAdtEnv.empty` otherwise. -/
noncomputable def dynAtomicMutexAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] : LLBC.Iris.SemAdtEnv hlc GF :=
  @dite _ (Nonempty (AtomicMutexGpreS GF)) (Classical.propDecidable _)
    (fun h => @atomicMutexAdtEnv hlc GF _ (chosenAtomicMutexGpreS GF h))
    (fun _ => LLBC.Iris.SemAdtEnv.empty)

theorem dynAtomicMutexAdtEnv_wf {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] :
    LLBC.Iris.WellFormedSemAdtEnv (dynAtomicMutexAdtEnv (hlc := hlc) (GF := GF)) := by
  unfold dynAtomicMutexAdtEnv
  by_cases h : Nonempty (AtomicMutexGpreS GF)
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    exact @atomicMutexAdtEnv_wf hlc GF _ (chosenAtomicMutexGpreS GF h)
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    exact LLBC.Iris.WellFormedSemAdtEnv.empty

theorem dynAtomicMutexAdtEnv_eq {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] (h : Nonempty (AtomicMutexGpreS GF)) :
    dynAtomicMutexAdtEnv (hlc := hlc) (GF := GF) =
      @atomicMutexAdtEnv hlc GF _ (chosenAtomicMutexGpreS GF h) := by
  unfold dynAtomicMutexAdtEnv
  exact dite_eq_left_of_eq_true (eq_true h)

end SemAdtEntries

/-! ## Section 3: Part A — `AtomicI32` Externs, `MagicSpecs.ofAtomic`, and Soundness -/

section AtomicI32Externs

/-! ### `LLBC` Signatures, `PL` Implementations, and Typed `SpecE` `FnLean` Models -/

@[reducible] def atomicNewSig : LLBC.FunSig :=
  { name := "atomic_new", regions := [], params := [("n", .int)], retTy := .adt atomicI32Spec }

@[reducible] def atomicIntoInnerSig : LLBC.FunSig :=
  { name := "atomic_into_inner", regions := [], params := [("a", .adt atomicI32Spec)], retTy := .int }

@[reducible] def atomicLoadSig : LLBC.FunSig :=
  { name := "atomic_load", regions := [0], params := [("a", .ref 0 (.adt atomicI32Spec))], retTy := .int }

@[reducible] def atomicStoreSig : LLBC.FunSig :=
  { name := "atomic_store", regions := [0],
    params := [("a", .ref 0 (.adt atomicI32Spec)), ("v", .int)], retTy := .unit }

@[reducible] def atomicCasSig : LLBC.FunSig :=
  { name := "atomic_cas", regions := [0],
    params := [("a", .ref 0 (.adt atomicI32Spec)), ("expected", .int), ("desired", .int)],
    retTy := .bool }

@[reducible] def atomicNewPLDecl : PL.FunDecl :=
  { name := "atomic_new"
    params := ["n"]
    locals := []
    retVar := "ret"
    retSz := 1
    body := .seq (.assign (.var "ret") (.op (.copy (.var "n")))) .ret }

@[reducible] def atomicIntoInnerPLDecl : PL.FunDecl :=
  { name := "atomic_into_inner"
    params := ["a"]
    locals := []
    retVar := "ret"
    retSz := 1
    body := .seq (.assign (.var "ret") (.op (.copy (.var "a")))) .ret }

@[reducible] def atomicLoadPLDecl : PL.FunDecl :=
  { name := "atomic_load"
    params := ["a"]
    locals := []
    retVar := "ret"
    retSz := 1
    body := .seq (.atomicLoad (.var "ret") (.copy (.var "a"))) .ret }

@[reducible] def atomicStorePLDecl : PL.FunDecl :=
  { name := "atomic_store"
    params := ["a", "v"]
    locals := []
    retVar := "ret"
    retSz := 1
    body :=
      .seq (.atomicStore (.copy (.var "a")) (.copy (.var "v")))
           (.seq (.assign (.var "ret") (.op (.lit .unit))) .ret) }

@[reducible] def atomicCasPLDecl : PL.FunDecl :=
  { name := "atomic_cas"
    params := ["a", "expected", "desired"]
    locals := []
    retVar := "ret"
    retSz := 1
    body := .seq (.cas (.var "ret") (.copy (.var "a")) (.copy (.var "expected")) (.copy (.var "desired"))) .ret }

def atomicNewFn : LLBCSharp.FnLean SpecE atomicNewSig.toSymbolicStub :=
  fun n => LLBCSharp.SpecE.call "atomic" "new" [.lit (.int n)] (.data (.adt "AtomicI32" .nat))

def atomicIntoInnerFn : LLBCSharp.FnLean SpecE atomicIntoInnerSig.toSymbolicStub :=
  fun aid => LLBCSharp.SpecE.call "atomic" "into_inner" [.adt "AtomicI32" (.nat aid)] (.data .int)

def atomicLoadFn : LLBCSharp.FnLean SpecE atomicLoadSig.toSymbolicStub :=
  fun aid => LLBCSharp.SpecE.call "atomic" "load" [.adt "AtomicI32" (.nat aid)] (.data .int)

def atomicStoreFn : LLBCSharp.FnLean SpecE atomicStoreSig.toSymbolicStub :=
  fun x =>
    LLBCSharp.SpecE.call "atomic" "store" [.adt "AtomicI32" (.nat x.1), .lit (.int x.2)] (.data .unit)

def atomicCasFn : LLBCSharp.FnLean SpecE atomicCasSig.toSymbolicStub :=
  fun x =>
    LLBCSharp.SpecE.call "atomic" "cas"
      [.adt "AtomicI32" (.nat x.1), .lit (.int x.2.1), .lit (.int x.2.2)] (.data .bool)

@[reducible] def atomicNewExtern : ExternFun SpecE :=
  { sig := atomicNewSig, plDecl := atomicNewPLDecl,
    fSem := LLBCSharp.wrapFnToSem atomicNewSig.toSymbolicStub atomicNewFn }

@[reducible] def atomicIntoInnerExtern : ExternFun SpecE :=
  { sig := atomicIntoInnerSig, plDecl := atomicIntoInnerPLDecl,
    fSem := LLBCSharp.wrapFnToSem atomicIntoInnerSig.toSymbolicStub atomicIntoInnerFn }

@[reducible] def atomicLoadExtern : ExternFun SpecE :=
  { sig := atomicLoadSig, plDecl := atomicLoadPLDecl,
    fSem := LLBCSharp.wrapFnToSem atomicLoadSig.toSymbolicStub atomicLoadFn }

@[reducible] def atomicStoreExtern : ExternFun SpecE :=
  { sig := atomicStoreSig, plDecl := atomicStorePLDecl,
    fSem := LLBCSharp.wrapFnToSem atomicStoreSig.toSymbolicStub atomicStoreFn }

@[reducible] def atomicCasExtern : ExternFun SpecE :=
  { sig := atomicCasSig, plDecl := atomicCasPLDecl,
    fSem := LLBCSharp.wrapFnToSem atomicCasSig.toSymbolicStub atomicCasFn }

def atomicExternFuns : List (ExternFun SpecE) :=
  [atomicNewExtern, atomicIntoInnerExtern, atomicLoadExtern, atomicStoreExtern, atomicCasExtern]

theorem atomicExternFuns_wf : ∀ ef ∈ atomicExternFuns, ef.WellFormed := by
  intro ef hef
  simp only [atomicExternFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
  rcases hef with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨⟨rfl, rfl, rfl, by decide⟩, by decide⟩

/-! ### `atomicMagicSpecs` (`ofHoareAll` for `new`/`into_inner`, `ofAtomic syncN` for `load`/`store`/`cas`) -/

def atomicLifeHoare {GF : BundledGFunctors} [AtomicMutexGpreS GF] :
    ∀ c : LLBCSharp.SpecCall, HoareMagicSpec GF SpecE c
  | ⟨"atomic", "new", [.lit (.int n)], _, .data (.adt "AtomicI32" .nat)⟩ =>
    { Idx := Unit
      Pre _ := iprop(True)
      Post _ (aid : Nat) := atomicModel aid n }
  | ⟨"atomic", "into_inner", [.adt "AtomicI32" (.nat aid)], _, .data .int⟩ =>
    { Idx := Int
      Pre n := atomicModel aid n
      Post n (r : Int) := iprop(⌜r = n⌝) }
  | _ => { Idx := Empty, Pre e := e.elim, Post e _ := e.elim }

def atomicAtomicSpec {GF : BundledGFunctors} [AtomicMutexGpreS GF] :
    ∀ c : LLBCSharp.SpecCall, AtomicMagicSpec GF SpecE c
  | ⟨"atomic", "load", [.adt "AtomicI32" (.nat aid)], _, .data .int⟩ =>
    { Idx := Int
      Pre n := atomicModel aid n
      Post n (r : Int) := iprop(⌜r = n⌝ ∗ atomicModel aid n) }
  | ⟨"atomic", "store", [.adt "AtomicI32" (.nat aid), .lit (.int v)], _, .data .unit⟩ =>
    { Idx := Int
      Pre old := atomicModel aid old
      Post _ (_ : Unit) := atomicModel aid v }
  | ⟨"atomic", "cas", [.adt "AtomicI32" (.nat aid), .lit (.int exp), .lit (.int des)], _, .data .bool⟩ =>
    { Idx := Int
      Pre cur := atomicModel aid cur
      Post cur (b : Bool) :=
        iprop(⌜b = decide (cur = exp)⌝ ∗ atomicModel aid (if cur = exp then des else cur)) }
  | _ => { Idx := Empty, Pre e := e.elim, Post e _ := e.elim }

def atomicLifeSpecs {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [AtomicMutexGpreS GF] : MagicSpecs GF SpecE :=
  MagicSpecs.ofHoareAll atomicLifeHoare

def atomicOpSpecs {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [AtomicMutexGpreS GF] : MagicSpecs GF SpecE :=
  MagicSpecs.ofAtomic (fun _ => LLBC.Iris.syncN) atomicAtomicSpec

def atomicMagicSpecs {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [AtomicMutexGpreS GF] : MagicSpecs GF SpecE where
  run c M Ψ :=
    if c.op = "new" ∨ c.op = "into_inner" then
      atomicLifeSpecs.run c M Ψ
    else
      atomicOpSpecs.run c M Ψ
  ne c M n _ _ h := by
    split
    · exact atomicLifeSpecs.ne c M n h
    · exact atomicOpSpecs.ne c M n h
  wand_fupd c M Ψ₁ Ψ₂ := by
    split
    · exact atomicLifeSpecs.wand_fupd c M Ψ₁ Ψ₂
    · exact atomicOpSpecs.wand_fupd c M Ψ₁ Ψ₂
  fupd_absorb c M Ψ := by
    split
    · exact atomicLifeSpecs.fupd_absorb c M Ψ
    · exact atomicOpSpecs.fupd_absorb c M Ψ
  mask_mono c _ _ hsub Ψ := by
    split
    · exact atomicLifeSpecs.mask_mono c hsub Ψ
    · exact atomicOpSpecs.mask_mono c hsub Ψ

/-! ### Shared Proof Helpers (`wp_callWrap_twp`, `AtomicI32` `own`/`shr`/`cinv` Helpers) -/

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

private theorem shrValCells_atomicI32_elim {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [AtomicMutexGpreS GF]
    (hadt : LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
      atomicI32Spec = atomicSemAdtEntry)
    {γt : LLBC.ThreadId} {q : Qp} {a : PL.Addr} {u : LLBC.Val} {aid : Nat}
    (hp : LLBCSharp.IrisWP.ShrPlainValTy (.adt atomicI32Spec) u (.adt "AtomicI32" (.nat aid))) :
    LLBC.Iris.shrValCells (GF := GF) γt q a u ⊢
      ∃ (cid : LLBC.CellId) (γ_sh γ_a : GName),
        ⌜u = .adtShr atomicI32Spec (.nat aid) (.prod (.nat cid) (.prod (.nat γ_sh) (.nat γ_a)))⌝ ∗
        CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid) γ_sh
          (LLBC.Iris.P_pcell a .int cid γ_sh) ∗
        CancelableInvariant.own γ_sh q ∗
        CancelableInvariant.cinv (LLBC.Iris.libSyncN .@ aid) γ_a (atomicSyncInv cid aid) ∗
        CancelableInvariant.own γ_a q := by
  obtain ⟨mv, shrAux, rfl, heq, _⟩ := hp.inv_adt
  injection heq with _ hmv
  subst hmv
  dsimp only [LLBC.Iris.shrValCells]
  rw [hadt]
  cases shrAux with
  | prod a1 b1 =>
    cases a1 with
    | nat cid =>
      cases b1 with
      | prod a2 b2 =>
        cases a2 with
        | nat γ_sh =>
          cases b2 with
          | nat γ_a =>
            dsimp only [atomicSemAdtEntry]
            iintro ⟨#Hc1, Ho1, #Hc2, Ho2⟩
            iexists cid, γ_sh, γ_a
            isplit; · ipureintro; rfl
            iframe Hc1 Ho1 Hc2 Ho2
          | _ => dsimp only [atomicSemAdtEntry]; iintro H; iexfalso; iexact H
        | _ => dsimp only [atomicSemAdtEntry]; iintro H; iexfalso; iexact H
      | _ => dsimp only [atomicSemAdtEntry]; iintro H; iexfalso; iexact H
    | _ => dsimp only [atomicSemAdtEntry]; iintro H; iexfalso; iexact H
  | _ => dsimp only [atomicSemAdtEntry]; iintro H; iexfalso; iexact H

private theorem shrValCells_atomicI32_intro {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [AtomicMutexGpreS GF]
    (hadt : LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
      atomicI32Spec = atomicSemAdtEntry)
    {γt : LLBC.ThreadId} {q : Qp} {a : PL.Addr} {aid : Nat} {cid : LLBC.CellId} {γ_sh γ_a : GName} :
    (CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid) γ_sh
        (LLBC.Iris.P_pcell a .int cid γ_sh) ∗
      CancelableInvariant.own γ_sh q ∗
      CancelableInvariant.cinv (LLBC.Iris.libSyncN .@ aid) γ_a (atomicSyncInv cid aid) ∗
      CancelableInvariant.own γ_a q) ⊢@{IProp GF}
    LLBC.Iris.shrValCells (GF := GF) γt q a
      (.adtShr atomicI32Spec (.nat aid) (.prod (.nat cid) (.prod (.nat γ_sh) (.nat γ_a)))) := by
  dsimp only [LLBC.Iris.shrValCells]
  rw [hadt]
  dsimp only [atomicSemAdtEntry]
  iintro $

private theorem atomic_cinvs_acc {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [AtomicMutexGpreS GF]
    {E : CoPset} {a : PL.Addr} {cid : LLBC.CellId} {aid : Nat} {γ_sh γ_a : GName} {q : Qp}
    (hsub : ↑LLBC.Iris.syncN ⊆ E) :
    ⊢@{IProp GF}
      CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid) γ_sh (LLBC.Iris.P_pcell a .int cid γ_sh) -∗
      CancelableInvariant.own γ_sh q -∗
      CancelableInvariant.cinv (LLBC.Iris.libSyncN .@ aid) γ_a (atomicSyncInv cid aid) -∗
      CancelableInvariant.own γ_a q ={E, E \ ↑LLBC.Iris.syncN}=∗
      ∃ cur : Int,
        (a ↦cell .lit (.int cur)) ∗ atomicAuth aid cur ∗
        (∀ (n' : Int), (a ↦cell .lit (.int n')) -∗ atomicAuth aid n'
          ={E \ ↑LLBC.Iris.syncN, E}=∗
          CancelableInvariant.own γ_sh q ∗ CancelableInvariant.own γ_a q) := by
  have hsub_a : ↑(LLBC.Iris.libSyncN .@ aid) ⊆ E :=
    CoPset.subseteq_trans (nclose_subseteq _ _) (CoPset.subseteq_trans LLBC.Iris.libSyncN_sub_syncN hsub)
  have hdisj_pa : (↑(LLBC.Iris.pcellN .@ cid) : CoPset) ## (↑(LLBC.Iris.libSyncN .@ aid) : CoPset) := by
    have hns : (↑LLBC.Iris.pcellN : CoPset) ## (↑LLBC.Iris.libSyncN : CoPset) :=
      LLBC.Iris.pcellN_disj_libSyncN
    intro x ⟨hxp, hxa⟩
    exact hns x ⟨nclose_subseteq _ _ x hxp, nclose_subseteq _ _ x hxa⟩
  have hsub_p : ↑(LLBC.Iris.pcellN .@ cid) ⊆ E \ ↑(LLBC.Iris.libSyncN .@ aid) := fun x hx =>
    LawfulSet.mem_diff.mpr
      ⟨hsub x (LLBC.Iris.pcellN_cid_sub_syncN cid x hx),
       fun hxa => hdisj_pa x ⟨hx, hxa⟩⟩
  have hsub_sync : E \ ↑LLBC.Iris.syncN ⊆ (E \ ↑(LLBC.Iris.libSyncN .@ aid)) \ ↑(LLBC.Iris.pcellN .@ cid) := by
    intro x hx
    rcases LawfulSet.mem_diff.mp hx with ⟨hxE, hxS⟩
    refine LawfulSet.mem_diff.mpr ⟨LawfulSet.mem_diff.mpr ⟨hxE, ?_⟩, ?_⟩
    · intro hxa; exact hxS (LLBC.Iris.libSyncN_sub_syncN x (nclose_subseteq _ _ x hxa))
    · intro hxp; exact hxS (LLBC.Iris.pcellN_cid_sub_syncN cid x hxp)
  iintro #Hcinv_p Hown_p #Hcinv_a Hown_a
  imod CancelableInvariant.acc hsub_a $$ Hcinv_a Hown_a with ⟨>Hbody_a, Hown_a, Hclose_a⟩
  iunfold atomicSyncInv at Hbody_a
  icases Hbody_a with ⟨%cur, Hfrag_c, Ha_auth⟩
  imod (LLBC.Iris.pcell_atomic_acc (τ := .int) hsub_p) $$ Hcinv_p Hown_p Hfrag_c
    with ⟨%hlen, Hsl, Hclose_p⟩
  icases (PL.Iris.pointsToSlice_singleton a (.own 1) (.lit (.int cur))).mp $$ Hsl with Hcell
  imod fupd_mask_subseteq hsub_sync with Hback_sync
  imodintro
  iexists cur
  iframe Hcell Ha_auth
  iintro %n' Hcell' Ha_auth'
  imod Hback_sync
  icases (PL.Iris.pointsToSlice_singleton a (.own 1) (.lit (.int n'))).mpr $$ Hcell' with Hsl'
  have hlen_n' : ([PL.Cell.lit (.int n')] : PL.PLVal).length = LLBC.Ty.int.sizeof := rfl
  imod Hclose_p $$ %([.lit (.int n')]) %hlen_n' Hsl' with ⟨Hfrag_c', Hown_p'⟩
  imod Hclose_a $$ [Hfrag_c' Ha_auth'] with -
  · inext; unfold atomicSyncInv; iexists n'; iframe Hfrag_c' Ha_auth'
  imodintro
  iframe Hown_p' Hown_a

private theorem shrArg_atomicI32_elim {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [AtomicMutexGpreS GF]
    (hadt : LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
      atomicI32Spec = atomicSemAdtEntry)
    {γt : LLBC.ThreadId} {ℓ_pl : LLBC.Loan} {F : LLBCSharp.IrisWP.PosFrac}
    {v_in : LLBC.Val} {aid : Nat} {vs_a : PL.PLVal}
    (hown_in : LLBCSharp.IrisWP.ShrPlainValTy (.adt atomicI32Spec) v_in (.adt "AtomicI32" (.nat aid))) :
    LLBC.Iris.ownVal (GF := GF) γt (.borrowShr ℓ_pl) vs_a -∗
    LLBCSharp.IrisWP.rawShrTok (GF := GF) γt ℓ_pl F.toShrFrac v_in -∗
    ∃ (a : PL.Addr) (cid : LLBC.CellId) (γ_sh γ_a : GName) (q : Qp),
      ⌜vs_a = [.ptr a] ∧
        v_in = LLBC.Val.adtShr atomicI32Spec (.nat aid) (.prod (.nat cid) (.prod (.nat γ_sh) (.nat γ_a)))⌝ ∗
      CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid) γ_sh (LLBC.Iris.P_pcell a .int cid γ_sh) ∗
      CancelableInvariant.own γ_sh q ∗
      CancelableInvariant.cinv (LLBC.Iris.libSyncN .@ aid) γ_a (atomicSyncInv cid aid) ∗
      CancelableInvariant.own γ_a q ∗
      ((CancelableInvariant.own γ_sh q -∗ CancelableInvariant.own γ_a q -∗
        LLBCSharp.IrisWP.rawShrTok (GF := GF) γt ℓ_pl F.toShrFrac
          (.adtShr atomicI32Spec (.nat aid) (.prod (.nat cid) (.prod (.nat γ_sh) (.nat γ_a)))))) := by
  unfold LLBC.Iris.ownVal LLBCSharp.IrisWP.rawShrTok
  dsimp only [LLBC.Iris.HasValConcretizes]
  iintro ⟨⟨%a, #Haddr, %hvs_a⟩, _⟩ ⟨%a_pl, Htok_frac, #Haddr_pl⟩
  icases (LLBCSharp.IrisWP.shrLoanTokFrac_extract_uniform γt ℓ_pl F v_in) $$ Htok_frac with ⟨%q, Hshr_q, Hrem⟩
  irevert Hshr_q; unfold LLBC.Iris.shrLoanTok; iintro ⟨%a', #Haddr', Hshr_cells⟩
  icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr Haddr' with %ha_eq
  subst ha_eq
  icases (shrValCells_atomicI32_elim hadt hown_in) $$ Hshr_cells with
    ⟨%cid, %γ_sh, %γ_a, %hv_eq, #Hcinv_p, Hown_p, #Hcinv_a, Hown_a⟩
  iexists a, cid, γ_sh, γ_a, q
  isplit; · ipureintro; exact ⟨hvs_a, hv_eq⟩
  iframe Hcinv_p Hown_p Hcinv_a Hown_a
  iintro Hown_p' Hown_a'
  rw [← hv_eq]
  iexists a
  isplitr []
  · iapply Hrem
    iexists a
    iframe Haddr'
    rw [hv_eq]
    iapply (shrValCells_atomicI32_intro hadt)
    iframe Hcinv_p Hown_p' Hcinv_a Hown_a'
  · iexact Haddr

private theorem concreteAbsInterpG_shr_trivial {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (MSpec : MagicSpecs GF SpecE)
    {γt : LLBC.ThreadId} (shrIns : List (LLBC.Loan × LLBCSharp.IrisWP.ShrFrac × LLBC.Val)) :
    let _ : HasMagicSpecs GF SpecE := { mspecs := MSpec }
    LLBCSharp.IrisWP.rawShrTokBag γt shrIns ⊢@{IProp GF}
      LLBCSharp.IrisWP.ConcreteAbsInterpG (Eff := SpecE) γt E [] [] [] shrIns
        (LLBCSharp.IrisWP.unitBackITree (Eff := SpecE)) true := by
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpec }
  iintro Hshr_back
  dsimp only [LLBCSharp.IrisWP.ConcreteAbsInterpG]
  isplit
  · iintro _ _; imodintro
    iexact Hshr_back
  · iintro %loanHVs %Φ_panic %Ψ %hlen_l Hwp_b _ _
    have hnil_l : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen_l
    subst hnil_l
    irevert Hwp_b
    dsimp only [LLBCSharp.IrisWP.unitBackITree, wpMWith]
    rw [wpWith_ret]
    iintro Hwp_b
    imod Hwp_b; imodintro
    iexists []
    isplit; · ipureintro; rfl
    iframe Hwp_b
    isplitr [Hshr_back]
    · unfold LLBCSharp.IrisWP.absMutBorrowOutputs; ipureintro; trivial
    · iexact Hshr_back

/-! ### `ExternFnBodySound` Theorems for All 5 `AtomicI32` Externs -/

theorem atomicNew_sound {hlc : HasLC} {st : Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [AtomicMutexGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hadt_atomic : LLBC.Iris.evalAdtSpecSem (lp.adtEnv (hlc := hlc) (GF := GF)) atomicI32Spec =
      atomicSemAdtEntry)
    (hfind : lp.fnEnv "atomic_new" = some atomicNewExtern.fSem)
    (hspec : ∀ γt c M Ψ, c.domain = "atomic" → (MSpecs γt).run c M Ψ ⊢ atomicMagicSpecs.run c M Ψ) :
    ExternFnBodySound st MSpecs lp atomicNewExtern := by
  refine externFnBodySound_of_fnLean (hlc := hlc) (st := st) (GF := GF)
    (ef := atomicNewExtern) (fLean := atomicNewFn) hfind rfl ?_
  intro instGS γt E hsub i _ hfd args hlen_ll hlen_hv hargs htm hshr
  letI := instGS
  change Int at args
  have hlen_pls : i.arg_pls.length = 1 := by
    simpa [hfd, atomicNewExtern, atomicNewSig] using i.hlen_pls
  dsimp only [atomicNewExtern, atomicNewSig, LLBC.FunSig.toSymbolicStub] at hlen_ll
  obtain ⟨vs_n, hvs_eq⟩ : ∃ vs_n, i.arg_pls = [vs_n] := by
    rcases x : i.arg_pls with _ | ⟨a, _ | _⟩ <;> simp_all
  obtain ⟨v_n, hv_eq⟩ : ∃ v_n, i.arg_llbcs = [v_n] := by
    rcases x : i.arg_llbcs with _ | ⟨a, _ | _⟩ <;> simp_all
  rw [hv_eq, hargs] at htm hshr
  dsimp only [atomicNewExtern, ExternFun.ofFnLean, atomicNewSig, LLBC.FunSig.toSymbolicStub,
    List.map, LLBCSharp.toSymbolicTy, List.zip_cons_cons, List.zip_nil_left,
    LLBCSharp.toDataTuple, LLBCSharp.toDataVal] at htm hshr hargs
  cases htm with
  | cons htm_n _ =>
    cases htm_n with
    | plain _ hplain_n =>
      cases hplain_n with
      | int =>
        have hshr_nil : i.shrArgs = [] := by
          rcases hx : i.shrArgs with _ | ⟨_, _⟩
          · rfl
          · rw [hx] at hshr; cases hshr
        rw [hvs_eq, hv_eq, hshr_nil]
        dsimp only [List.zip, List.zipWith]
        iintro _ _ ⟨⟨_, Hown_n⟩, _⟩ _ Hwp
          %calleeEnv %paramBlocks %localBlocks' %retBlock ⟨%hpb, %hlb, %hlu⟩
        rcases paramBlocks with _ | ⟨b_n, _ | _⟩ <;> try cases hpb
        have hnil_lb : localBlocks' = [] := List.eq_nil_of_length_eq_zero hlb
        subst hnil_lb
        simp only [List.append_nil, List.zipWith, List.map, List.replicate]
        iintro Hret_sz Hret_sl Hown
        have hn : calleeEnv "n" = some b_n := by
          simpa [atomicNewExtern, ExternFun.ofFnLean, atomicNewPLDecl, PL.Iris.lookupVarBlock] using hlu "n"
        have hret : calleeEnv "ret" = some retBlock := by
          simpa [atomicNewExtern, ExternFun.ofFnLean, atomicNewPLDecl, PL.Iris.lookupVarBlock] using hlu "ret"
        irevert Hown_n
        unfold LLBC.Iris.ownVal
        dsimp only [LLBC.Iris.HasValConcretizes]
        iintro ⟨%hvs_n, _⟩
        subst hvs_n
        irevert Hwp
        dsimp only [atomicNewFn]
        erw [MagicSpecs.wpWith_specE_call]
        have hwp_new : (fun res => i.Ψ_itree (LLBCSharp.wrapReturnData (E := SpecE)
            atomicNewSig.toSymbolicStub res)) =
            (fun r : Nat => i.Ψ_itree (.adt "AtomicI32" (.nat r), [])) := rfl
        erw [hwp_new]
        iintro Hwp
        have hdom : (SpecCall.mk "atomic" "new" [.lit (.int args)] none
            (.data (.adt "AtomicI32" .nat))).domain = "atomic" := rfl
        ihave Hspec := hspec γt _ E (fun r : Nat => i.Ψ_itree (.adt "AtomicI32" (.nat r), [])) hdom $$ Hwp
        irevert Hspec
        dsimp only [atomicMagicSpecs, atomicLifeSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare]
        erw [show atomicLifeHoare ⟨"atomic", "new", [.lit (.int args)], none, .data (.adt "AtomicI32" .nat)⟩ =
            { Idx := Unit, Pre := fun _ => iprop(True), Post := fun _ (aid : Nat) => atomicModel aid args } from rfl]
        simp only [true_or, ↓reduceIte]
        iintro Hspec
        irevert Hown
        simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length, PL.compileLit]
        iintro Hown
        icases Hown with ⟨Hbn_sz, Hbn_sl, _⟩
        icases (PL.Iris.pointsToSlice_singleton ⟨b_n, 0⟩ (.own 1) (.lit (.int args))).mp $$ Hbn_sl with Hbn_c
        icases (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) .bot).mp $$ Hret_sl with Hret_c
        iapply LLBC.Iris.lwp_of_wp
        iapply (wp_callWrap_twp (lbs := [b_n]) (retBlock := retBlock) (retSz := 1))
        dsimp only [atomicNewPLDecl, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
          PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
        rw [hn, hret]
        dsimp only
        iapply PL.Iris.twp_seq
        rw [← show (PL.Iris.EctxItem.storeR (.val (.val [.ptr ⟨retBlock, 0⟩]))).fillItem
            ((PL.Iris.Expr.val (.val [.ptr ⟨b_n, 0⟩])).load 1) =
            (PL.Iris.Expr.val (.val [.ptr ⟨retBlock, 0⟩])).store
              ((PL.Iris.Expr.val (.val [.ptr ⟨b_n, 0⟩])).load 1) from rfl]
        iapply (PL.Iris.twp_bind_fillItem (.storeR (.val (.val [.ptr ⟨retBlock, 0⟩]))))
        iapply PL.Iris.twp_load_cell $$ Hbn_c
        iintro Hbn_c
        dsimp only [PL.Iris.EctxItem.fillItem]
        iapply PL.Iris.twp_store_cell $$ Hret_c
        iintro Hret_c
        iapply PL.Iris.twp_val
        iapply _root_.Iris.fupd_wp
        imod Hspec with ⟨%u_idx, -, Hpost⟩
        imod (LLBC.Iris.pcell_alloc [.lit (.int args)]) with ⟨%cid, Hauth, Hfrag, Hpark⟩
        imod (atomic_alloc args) with ⟨%aid, Ha_auth, Ha_mod⟩
        imod Hpost $$ %aid Ha_mod with HΨ
        iapply (PL.Iris.wp_callWrap_ret (localBlocks := [b_n]) (retBlock := retBlock) (retSz := 1)
            (v_ret := [.lit (.int args)]) [(b_n, [.lit (.int args)])] rfl rfl)
          $$ [Hbn_sz Hbn_c] Hret_sz [Hret_c]
        · simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
          isplitl [Hbn_sz]; · iexact Hbn_sz
          isplitl [Hbn_c]; · iapply (PL.Iris.pointsToSlice_singleton ⟨b_n, 0⟩ (.own 1) (.lit (.int args))).mpr; iexact Hbn_c
          · ipureintro; trivial
        · iapply (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) (.lit (.int args))).mpr; iexact Hret_c
        iapply _root_.Iris.BI.later_intro
        imodintro
        unfold funSpecPost
        rw [hfd]
        dsimp only [atomicNewExtern, ExternFun.ofFnLean, atomicNewSig, LLBC.FunSig.toSymbolicStub,
          LLBCSharp.toSymbolicTy, LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows,
          List.any, List.map, List.length]
        simp only [Bool.or_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.zip, List.zipWith]
        iexists (.adt atomicI32Spec (.nat aid) (.nat cid) [.lit (.int args)]),
          (.adt "AtomicI32" (.nat aid)), [], []
        isplit
        · ipureintro
          exact ⟨rfl, rfl, rfl, rfl,
            .plain rfl (.adt (s := atomicI32Spec) (mv := .nat aid) (.nat aid) rfl), rfl, .nil⟩
        isplitl [Hauth Hpark Hfrag Ha_auth]
        · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
          isplit; · ipureintro; exact ⟨rfl, rfl⟩
          have hadt_gs : LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
              atomicI32Spec = atomicSemAdtEntry := hadt_atomic
          rw [hadt_gs]
          dsimp only [atomicSemAdtEntry]
          isplit; · ipureintro; rfl
          iexists args
          isplit; · ipureintro; rfl
          iframe Hauth Hfrag Ha_auth
          iexists 1; iexact Hpark
        isplitl []; · simp only [LLBCSharp.IrisWP.rawShrTokBag, List.map]; ipureintro; trivial
        isplitl [HΨ]; · imodintro; iexact HΨ
        · istop; exact _root_.Iris.BI.Affine.affine.trans BI.BigSepL.bigSepL_nil.mpr

theorem atomicIntoInner_sound {hlc : HasLC} {st : Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [AtomicMutexGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hadt_atomic : LLBC.Iris.evalAdtSpecSem (lp.adtEnv (hlc := hlc) (GF := GF)) atomicI32Spec =
      atomicSemAdtEntry)
    (hfind : lp.fnEnv "atomic_into_inner" = some atomicIntoInnerExtern.fSem)
    (hspec : ∀ γt c M Ψ, c.domain = "atomic" → (MSpecs γt).run c M Ψ ⊢ atomicMagicSpecs.run c M Ψ) :
    ExternFnBodySound st MSpecs lp atomicIntoInnerExtern := by
  refine externFnBodySound_of_fnLean (hlc := hlc) (st := st) (GF := GF)
    (ef := atomicIntoInnerExtern) (fLean := atomicIntoInnerFn) hfind rfl ?_
  intro instGS γt E hsub i _ hfd args hlen_ll hlen_hv hargs htm hshr
  letI := instGS
  change Nat at args
  dsimp only [atomicIntoInnerExtern, atomicIntoInnerSig, atomicIntoInnerFn,
    LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy, LLBCSharp.EraseTuple, List.map,
    LLBCSharp.eraseTy, LLBC.ModelTy.LeanTy] at *
  have hlen_pls : i.arg_pls.length = 1 := by
    simpa [hfd, atomicIntoInnerExtern, atomicIntoInnerSig] using i.hlen_pls
  obtain ⟨vs_a, hvs_eq⟩ : ∃ vs_a, i.arg_pls = [vs_a] := by
    rcases x : i.arg_pls with _ | ⟨a, _ | _⟩ <;> simp_all
  obtain ⟨v_a, hv_eq⟩ : ∃ v_a, i.arg_llbcs = [v_a] := by
    rcases x : i.arg_llbcs with _ | ⟨a, _ | _⟩ <;> simp_all
  rw [hv_eq, hargs] at htm hshr
  dsimp only [atomicIntoInnerExtern, ExternFun.ofFnLean, atomicIntoInnerSig, LLBC.FunSig.toSymbolicStub,
    List.map, LLBCSharp.toSymbolicTy, List.zip_cons_cons, List.zip_nil_left,
    LLBCSharp.toDataTuple, LLBCSharp.toDataVal] at htm hshr hargs
  cases htm with
  | cons htm_a _ =>
    cases htm_a with
    | plain _ hplain_a =>
      cases hplain_a with
      | @adt _ mv ownAux vs' hmv hlen =>
        have hshr_nil : i.shrArgs = [] := by
          rcases hx : i.shrArgs with _ | ⟨_, _⟩
          · rfl
          · rw [hx] at hshr; cases hshr
        rw [hvs_eq, hv_eq, hshr_nil]
        dsimp only [List.zip, List.zipWith]
        iintro _ _ ⟨⟨_, Hown_a⟩, _⟩ _ Hwp
          %calleeEnv %paramBlocks %localBlocks' %retBlock ⟨%hpb, %hlb, %hlu⟩
        rcases paramBlocks with _ | ⟨b_a, _ | _⟩ <;> try cases hpb
        have hnil_lb : localBlocks' = [] := List.eq_nil_of_length_eq_zero hlb
        subst hnil_lb
        simp only [List.append_nil, List.zipWith, List.map, List.replicate]
        iintro Hret_sz Hret_sl Hown
        have ha : calleeEnv "a" = some b_a := by
          simpa [atomicIntoInnerExtern, atomicIntoInnerPLDecl, PL.Iris.lookupVarBlock] using hlu "a"
        have hret : calleeEnv "ret" = some retBlock := by
          simpa [atomicIntoInnerExtern, atomicIntoInnerPLDecl, PL.Iris.lookupVarBlock] using hlu "ret"
        irevert Hown_a
        unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
        have hadt_gs : LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
            atomicI32Spec = atomicSemAdtEntry := hadt_atomic
        rw [hadt_gs]
        rw [show LLBC.toModelVal atomicI32Spec.model args = .nat args from rfl]
        rw [show LLBC.toModelVal atomicI32Spec.model args = .nat args from rfl] at hmv
        cases ownAux with
        | nat cid =>
          dsimp only [atomicSemAdtEntry]
          iintro ⟨⟨%hvs_a, -⟩, _, %n_phys, %hvs', Hauth, Hpark, Hfrag, Ha_auth⟩
          subst hvs'
          subst hvs_a
          irevert Hwp
          erw [MagicSpecs.wpWith_specE_call]
          have hwp_ii : (fun res => i.Ψ_itree (LLBCSharp.wrapReturnData (E := SpecE)
              atomicIntoInnerSig.toSymbolicStub res)) =
              (fun r : Int => i.Ψ_itree (.lit (.int r), [])) := rfl
          erw [hwp_ii]
          iintro Hwp
          have hdom : (SpecCall.mk "atomic" "into_inner"
              [.adt "AtomicI32" (.nat args)] none (.data .int)).domain = "atomic" := rfl
          ihave Hspec := hspec γt _ E (fun r : Int => i.Ψ_itree (.lit (.int r), [])) hdom $$ Hwp
          irevert Hspec
          dsimp only [atomicMagicSpecs, atomicLifeSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare]
          simp only [or_true, ↓reduceIte]
          erw [show atomicLifeHoare ⟨"atomic", "into_inner", [.adt "AtomicI32" (.nat args)], none, .data .int⟩ =
              { Idx := Int, Pre := fun n => atomicModel args n, Post := fun n (r : Int) => iprop(⌜r = n⌝) } from rfl]
          dsimp only
          iintro Hspec
          irevert Hown
          simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
          iintro Hown
          icases Hown with ⟨Hba_sz, Hba_sl, _⟩
          icases (PL.Iris.pointsToSlice_singleton ⟨b_a, 0⟩ (.own 1) (.lit (.int n_phys))).mp $$ Hba_sl
            with Hba_c
          icases (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) .bot).mp $$ Hret_sl with Hret_c
          iapply LLBC.Iris.lwp_of_wp
          iapply (wp_callWrap_twp (lbs := [b_a]) (retBlock := retBlock) (retSz := 1))
          dsimp only [atomicIntoInnerPLDecl, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
            PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
          rw [ha, hret]
          dsimp only
          iapply PL.Iris.twp_seq
          rw [← show (PL.Iris.EctxItem.storeR (.val (.val [.ptr ⟨retBlock, 0⟩]))).fillItem
              ((PL.Iris.Expr.val (.val [.ptr ⟨b_a, 0⟩])).load 1) =
              (PL.Iris.Expr.val (.val [.ptr ⟨retBlock, 0⟩])).store
                ((PL.Iris.Expr.val (.val [.ptr ⟨b_a, 0⟩])).load 1) from rfl]
          iapply (PL.Iris.twp_bind_fillItem (.storeR (.val (.val [.ptr ⟨retBlock, 0⟩]))))
          iapply PL.Iris.twp_load_cell $$ Hba_c
          iintro Hba_c
          dsimp only [PL.Iris.EctxItem.fillItem]
          iapply PL.Iris.twp_store_cell $$ Hret_c
          iintro Hret_c
          iapply PL.Iris.twp_val
          iapply _root_.Iris.fupd_wp
          imod Hspec with ⟨%n_log, Hmod, Hpost⟩
          icases atomic_agree $$ Ha_auth Hmod with %heq_n
          subst heq_n
          imod Hpost $$ %n_phys %rfl with HΨ
          iapply (PL.Iris.wp_callWrap_ret (localBlocks := [b_a]) (retBlock := retBlock) (retSz := 1)
              (v_ret := [.lit (.int n_phys)]) [(b_a, [.lit (.int n_phys)])] rfl rfl)
            $$ [Hba_sz Hba_c] Hret_sz [Hret_c]
          · simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
            isplitl [Hba_sz]; · iexact Hba_sz
            isplitl [Hba_c]; · iapply (PL.Iris.pointsToSlice_singleton ⟨b_a, 0⟩ (.own 1) (.lit (.int n_phys))).mpr; iexact Hba_c
            · ipureintro; trivial
          · iapply (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) (.lit (.int n_phys))).mpr; iexact Hret_c
          iapply _root_.Iris.BI.later_intro
          imodintro
          unfold funSpecPost
          rw [hfd]
          dsimp only [atomicIntoInnerExtern, atomicIntoInnerSig,
            LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy, LLBCSharp.FunDecl.hasMutSignature,
            LLBCSharp.Ty.hasMutBorrows, List.any, List.map, List.length]
          simp only [Bool.or_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.zip, List.zipWith]
          iexists (.lit (.int n_phys)), (.lit (.int n_phys)), [], []
          isplit
          · ipureintro; exact ⟨rfl, rfl, rfl, rfl, .plain rfl (.int n_phys), rfl, .nil⟩
          isplitl []
          · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
            isplit <;> ipureintro <;> first | rfl | trivial
          isplitl []; · simp only [LLBCSharp.IrisWP.rawShrTokBag, List.map]; ipureintro; trivial
          isplitl [HΨ]; · imodintro; iexact HΨ
          · istop; exact _root_.Iris.BI.Affine.affine.trans BI.BigSepL.bigSepL_nil.mpr
        | _ => dsimp only [atomicSemAdtEntry]; iintro ⟨_, _, H⟩; iexfalso; iexact H

theorem atomicLoad_sound {hlc : HasLC} {st : Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [AtomicMutexGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hadt_atomic : LLBC.Iris.evalAdtSpecSem (lp.adtEnv (hlc := hlc) (GF := GF)) atomicI32Spec =
      atomicSemAdtEntry)
    (hfind : lp.fnEnv "atomic_load" = some atomicLoadExtern.fSem)
    (hspec : ∀ γt c M Ψ, c.domain = "atomic" → (MSpecs γt).run c M Ψ ⊢ atomicMagicSpecs.run c M Ψ) :
    ExternFnBodySound st MSpecs lp atomicLoadExtern := by
  refine externFnBodySound_of_fnLean (hlc := hlc) (st := st) (GF := GF)
    (ef := atomicLoadExtern) (fLean := atomicLoadFn) hfind rfl ?_
  intro instGS γt E hsub i _ hfd args hlen_ll hlen_hv hargs htm hshr
  letI := instGS
  change Nat at args
  dsimp only [atomicLoadExtern, atomicLoadSig, atomicLoadFn, LLBC.FunSig.toSymbolicStub,
    LLBCSharp.toSymbolicTy, LLBCSharp.EraseTuple, List.map, LLBCSharp.eraseTy,
    LLBC.ModelTy.LeanTy] at *
  have hlen_pls : i.arg_pls.length = 1 := by
    simpa [hfd, atomicLoadExtern, atomicLoadSig] using i.hlen_pls
  obtain ⟨vs_a, hvs_eq⟩ : ∃ vs_a, i.arg_pls = [vs_a] := by
    rcases x : i.arg_pls with _ | ⟨a, _ | _⟩ <;> simp_all
  obtain ⟨v_a, hv_eq⟩ : ∃ v_a, i.arg_llbcs = [v_a] := by
    rcases x : i.arg_llbcs with _ | ⟨a, _ | _⟩ <;> simp_all
  rw [hv_eq, hargs] at htm hshr
  dsimp only [atomicLoadExtern, ExternFun.ofFnLean, atomicLoadSig, LLBC.FunSig.toSymbolicStub,
    List.map, LLBCSharp.toSymbolicTy, List.zip_cons_cons, List.zip_nil_left,
    LLBCSharp.toDataTuple, LLBCSharp.toDataVal] at htm hshr hargs
  cases htm with
  | cons htm_a _ =>
    cases htm_a with
    | plain hnb _ => cases hnb
    | @shr _ _ ℓ_pl _ hnb =>
      dsimp only [List.flatMap, List.append_nil, LLBCSharp.IrisWP.llbcShrLeaves] at hshr
      obtain ⟨s0, hshr_eq⟩ : ∃ s0, i.shrArgs = [s0] := by
        rcases hx : i.shrArgs with _ | ⟨s0, _ | ⟨_, _⟩⟩
        · rw [hx] at hshr; cases hshr
        · exact ⟨s0, rfl⟩
        · rw [hx] at hshr; cases hshr with | cons _ htl => cases htl
      rw [hshr_eq] at hshr
      cases hshr with
      | @cons _ _ shr_tl _ hmatch_s0 hshr_tl =>
        cases hshr_tl
        rcases s0 with ⟨ρ_s, ℓ_s, F, u_in⟩
        dsimp only at hmatch_s0
        rcases hmatch_s0 with ⟨hρ_eq, hℓ_eq, hown_in, hsz_in⟩
        subst hρ_eq; subst ℓ_s
        rw [hvs_eq, hv_eq, hshr_eq]
        dsimp only [List.zip, List.zipWith]
        iintro _ _ ⟨⟨_, Hown_a⟩, _⟩ Hshr_bag Hwp
          %calleeEnv %paramBlocks %localBlocks' %retBlock ⟨%hpb, %hlb, %hlu⟩
        rcases paramBlocks with _ | ⟨b_a, _ | _⟩ <;> try cases hpb
        have hnil_lb : localBlocks' = [] := List.eq_nil_of_length_eq_zero hlb
        subst hnil_lb
        simp only [List.append_nil, List.zipWith, List.map, List.replicate]
        iintro Hret_sz Hret_sl Hown
        have ha : calleeEnv "a" = some b_a := by
          simpa [atomicLoadExtern, atomicLoadPLDecl, PL.Iris.lookupVarBlock] using hlu "a"
        have hret : calleeEnv "ret" = some retBlock := by
          simpa [atomicLoadExtern, atomicLoadPLDecl, PL.Iris.lookupVarBlock] using hlu "ret"
        irevert Hshr_bag
        unfold LLBCSharp.IrisWP.rawShrTokBag
        iintro ⟨Hshr_in, _⟩
        icases (shrArg_atomicI32_elim hadt_atomic hown_in) $$ Hown_a Hshr_in with
          ⟨%a, %cid, %γ_sh, %γ_a, %q, ⟨%hvs_a, %hu_in_eq⟩, #Hcinv_p, Hown_p, #Hcinv_a, Hown_a, Hrepack⟩
        subst hvs_a; subst hu_in_eq
        irevert Hwp
        erw [MagicSpecs.wpWith_specE_call]
        have hwp_ld : (fun res => i.Ψ_itree (LLBCSharp.wrapReturnData (E := SpecE)
            atomicLoadSig.toSymbolicStub res)) =
            (fun r : Int => i.Ψ_itree (.lit (.int r), [])) := rfl
        erw [hwp_ld]
        iintro Hwp
        have hdom : (SpecCall.mk "atomic" "load" [.adt "AtomicI32" (.nat args)] none
            (.data .int)).domain = "atomic" := rfl
        ihave Hspec := hspec γt _ E (fun r : Int => i.Ψ_itree (.lit (.int r), [])) hdom $$ Hwp
        irevert Hspec
        dsimp only [atomicMagicSpecs, atomicOpSpecs, MagicSpecs.ofAtomic]
        erw [show atomicAtomicSpec ⟨"atomic", "load", [.adt "AtomicI32" (.nat args)], none, .data .int⟩ =
            { Idx := Int, Pre := fun n => atomicModel args n,
              Post := fun n (r : Int) => iprop(⌜r = n⌝ ∗ atomicModel args n) } from rfl]
        have hne_ops : ¬ (("load" : String) = "new" ∨ "load" = "into_inner") := by decide
        simp only [hne_ops, ↓reduceIte]
        iintro Hspec
        irevert Hown
        simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
        iintro Hown
        icases Hown with ⟨Hba_sz, Hba_sl, _⟩
        icases (PL.Iris.pointsToSlice_singleton ⟨b_a, 0⟩ (.own 1) (.ptr a)).mp $$ Hba_sl with Hba_c
        icases (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) .bot).mp $$ Hret_sl with Hret_c
        iapply LLBC.Iris.lwp_of_wp
        iapply (wp_callWrap_twp (lbs := [b_a]) (retBlock := retBlock) (retSz := 1))
        dsimp only [atomicLoadPLDecl, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
          PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
        rw [ha, hret]
        dsimp only
        iapply PL.Iris.twp_seq
        rw [← show (PL.Iris.EctxItem.storeR (.val (.val [.ptr ⟨retBlock, 0⟩]))).fillItem
            ((PL.Iris.Expr.val (.val [.ptr ⟨b_a, 0⟩])).load 1).atomicLoad =
            (PL.Iris.Expr.val (.val [.ptr ⟨retBlock, 0⟩])).store
              ((PL.Iris.Expr.val (.val [.ptr ⟨b_a, 0⟩])).load 1).atomicLoad from rfl]
        iapply (PL.Iris.twp_bind_fillItem (.storeR (.val (.val [.ptr ⟨retBlock, 0⟩]))))
        rw [← show PL.Iris.EctxItem.atomicLoadCtx.fillItem
            ((PL.Iris.Expr.val (.val [.ptr ⟨b_a, 0⟩])).load 1) =
            ((PL.Iris.Expr.val (.val [.ptr ⟨b_a, 0⟩])).load 1).atomicLoad from rfl]
        iapply (PL.Iris.twp_bind_fillItem .atomicLoadCtx)
        iapply PL.Iris.twp_load_cell $$ Hba_c
        iintro Hba_c
        dsimp only [PL.Iris.EctxItem.fillItem]
        iapply _root_.Iris.twp.fupd_twp
        imod Hspec with Hau
        imodintro
        iapply (_root_.Iris.twp.atomic (s := st) (E₁ := E) (E₂ := ∅))
        imod (atomic_cinvs_acc hsub) $$ Hcinv_p Hown_p Hcinv_a Hown_a
          with ⟨%cur_phys, Hcell, Ha_auth, Hclose_all⟩
        imod Hau with ⟨%cur_log, Hmod, Hcommit⟩
        icases atomic_agree $$ Ha_auth Hmod with %heq_cur
        subst heq_cur
        iapply _root_.Iris.fupd_intro
        iapply (PL.Iris.twp_atomic_load (s := st) (E := ∅) (addr := a) (c := .lit (.int cur_phys)))
          $$ Hcell
        iintro Hcell'
        imod Hcommit $$ %cur_phys [Hmod] with HΨ
        · isplit; · ipureintro; rfl
          · iexact Hmod
        imod Hclose_all $$ %cur_phys Hcell' Ha_auth with ⟨Hown_p', Hown_a'⟩
        imod HΨ
        iapply _root_.Iris.fupd_intro
        iapply PL.Iris.twp_store_cell $$ Hret_c
        iintro Hret_c
        iapply PL.Iris.twp_val
        iapply (PL.Iris.wp_callWrap_ret (localBlocks := [b_a]) (retBlock := retBlock) (retSz := 1)
            (v_ret := [.lit (.int cur_phys)]) [(b_a, [.ptr a])] rfl rfl)
          $$ [Hba_sz Hba_c] Hret_sz [Hret_c]
        · simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
          isplitl [Hba_sz]; · iexact Hba_sz
          isplitl [Hba_c]; · iapply (PL.Iris.pointsToSlice_singleton ⟨b_a, 0⟩ (.own 1) (.ptr a)).mpr; iexact Hba_c
          · ipureintro; trivial
        · iapply (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) (.lit (.int cur_phys))).mpr; iexact Hret_c
        iapply _root_.Iris.BI.later_intro
        ihave Hshr_back := Hrepack $$ Hown_p' Hown_a'
        let u_out : LLBC.Val :=
          .adtShr atomicI32Spec (.nat args) (.prod (.nat cid) (.prod (.nat γ_sh) (.nat γ_a)))
        unfold funSpecPost
        rw [hfd, hv_eq, hshr_eq]
        dsimp only [atomicLoadExtern, atomicLoadSig, LLBC.FunSig.toSymbolicStub,
          LLBCSharp.toSymbolicTy, LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows,
          List.any, List.map, List.length]
        simp only [Bool.or_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.zip, List.zipWith]
        iexists (.lit (.int cur_phys)), (.lit (.int cur_phys)), [], []
        isplit
        · ipureintro; exact ⟨rfl, rfl, rfl, rfl, .plain rfl (.int cur_phys), rfl, .nil⟩
        isplitl []
        · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
          isplit <;> ipureintro <;> first | rfl | trivial
        isplitl []; · simp only [LLBCSharp.IrisWP.rawShrTokBag, List.map]; ipureintro; trivial
        isplitl [HΨ]; · imodintro; iexact HΨ
        · iapply BI.BigSepL.bigSepL_singleton.mpr
          dsimp only [LLBCSharp.IrisWP.llbcLoansAt]
          rw [show List.flatMap
              (fun q : (String × LLBCSharp.Ty) × LLBC.Val => LLBCSharp.IrisWP.llbcLoansAt 0 q.1.2 q.2)
              [(("a", LLBCSharp.Ty.ref 0 (.adt atomicI32Spec)), .borrowShr ℓ_pl)] = [] from rfl,
              show LLBCSharp.IrisWP.shrTokAt (0 : LLBC.RegionVar) ([] : List _) = [] from rfl,
              show LLBCSharp.IrisWP.shrTokAt 0 [(0, ℓ_pl, F, u_out)] =
                [(ℓ_pl, F.toShrFrac, u_out)] from rfl]
          iapply (concreteAbsInterpG_shr_trivial (MSpecs γt)
            [(ℓ_pl, F.toShrFrac, u_out)])
          unfold LLBCSharp.IrisWP.rawShrTokBag
          isplitl [Hshr_back]; · iexact Hshr_back
          · unfold LLBCSharp.IrisWP.rawShrTokBag; ipureintro; trivial

theorem atomicStore_sound {hlc : HasLC} {st : Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [AtomicMutexGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hadt_atomic : LLBC.Iris.evalAdtSpecSem (lp.adtEnv (hlc := hlc) (GF := GF)) atomicI32Spec =
      atomicSemAdtEntry)
    (hfind : lp.fnEnv "atomic_store" = some atomicStoreExtern.fSem)
    (hspec : ∀ γt c M Ψ, c.domain = "atomic" → (MSpecs γt).run c M Ψ ⊢ atomicMagicSpecs.run c M Ψ) :
    ExternFnBodySound st MSpecs lp atomicStoreExtern := by
  refine externFnBodySound_of_fnLean (hlc := hlc) (st := st) (GF := GF)
    (ef := atomicStoreExtern) (fLean := atomicStoreFn) hfind rfl ?_
  intro instGS γt E hsub i _ hfd args hlen_ll hlen_hv hargs htm hshr
  letI := instGS
  change Nat × Int at args
  rcases args with ⟨aid_arg, v_arg⟩
  have hlen_pls : i.arg_pls.length = 2 := by
    simpa [hfd, atomicStoreExtern, atomicStoreSig] using i.hlen_pls
  dsimp only [atomicStoreExtern, atomicStoreSig, LLBC.FunSig.toSymbolicStub] at hlen_ll
  obtain ⟨vs_a, vs_v, hvs_eq⟩ : ∃ vs_a vs_v, i.arg_pls = [vs_a, vs_v] := by
    rcases x : i.arg_pls with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp_all
  obtain ⟨v_a, v_v, hv_eq⟩ : ∃ v_a v_v, i.arg_llbcs = [v_a, v_v] := by
    rcases x : i.arg_llbcs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp_all
  rw [hv_eq, hargs] at htm hshr
  dsimp only [atomicStoreExtern, ExternFun.ofFnLean, atomicStoreSig, LLBC.FunSig.toSymbolicStub,
    List.map, LLBCSharp.toSymbolicTy, List.zip_cons_cons, List.zip_nil_left,
    LLBCSharp.toDataTuple, LLBCSharp.toDataVal] at htm hshr hargs
  cases htm with
  | cons htm_a htm_rest =>
    cases htm_rest with
    | cons htm_v _ =>
      cases htm_a with
      | plain hnb _ => cases hnb
      | @shr _ _ ℓ_pl _ hnb =>
        cases htm_v with
        | plain _ hplain_v =>
          cases hplain_v with
          | int =>
            dsimp only [List.flatMap, List.append_nil, LLBCSharp.IrisWP.llbcShrLeaves] at hshr
            obtain ⟨s0, hshr_eq⟩ : ∃ s0, i.shrArgs = [s0] := by
              rcases hx : i.shrArgs with _ | ⟨s0, _ | ⟨_, _⟩⟩
              · rw [hx] at hshr; cases hshr
              · exact ⟨s0, rfl⟩
              · rw [hx] at hshr; cases hshr with | cons _ htl => cases htl
            rw [hshr_eq] at hshr
            cases hshr with
            | @cons _ _ shr_tl _ hmatch_s0 hshr_tl =>
              cases hshr_tl
              rcases s0 with ⟨ρ_s, ℓ_s, F, u_in⟩
              dsimp only at hmatch_s0
              rcases hmatch_s0 with ⟨hρ_eq, hℓ_eq, hown_in, hsz_in⟩
              subst hρ_eq; subst ℓ_s
              rw [hvs_eq, hv_eq, hshr_eq]
              dsimp only [List.zip, List.zipWith]
              iintro _ _ ⟨⟨_, Hown_a⟩, ⟨_, Hown_v⟩, _⟩ Hshr_bag Hwp
                %calleeEnv %paramBlocks %localBlocks' %retBlock ⟨%hpb, %hlb, %hlu⟩
              rcases paramBlocks with _ | ⟨b_a, _ | ⟨b_v, _ | _⟩⟩ <;> try cases hpb
              have hnil_lb : localBlocks' = [] := List.eq_nil_of_length_eq_zero hlb
              subst hnil_lb
              simp only [List.append_nil, List.zipWith, List.map, List.replicate]
              iintro Hret_sz Hret_sl Hown
              have ha : calleeEnv "a" = some b_a := by
                simpa [atomicStoreExtern, ExternFun.ofFnLean, atomicStorePLDecl,
                  PL.Iris.lookupVarBlock] using hlu "a"
              have hv : calleeEnv "v" = some b_v := by
                simpa [atomicStoreExtern, ExternFun.ofFnLean, atomicStorePLDecl,
                  PL.Iris.lookupVarBlock] using hlu "v"
              have hret : calleeEnv "ret" = some retBlock := by
                simpa [atomicStoreExtern, ExternFun.ofFnLean, atomicStorePLDecl,
                  PL.Iris.lookupVarBlock] using hlu "ret"
              irevert Hshr_bag
              unfold LLBCSharp.IrisWP.rawShrTokBag
              iintro ⟨Hshr_in, _⟩
              icases (shrArg_atomicI32_elim hadt_atomic hown_in) $$ Hown_a Hshr_in with
                ⟨%a, %cid, %γ_sh, %γ_a, %q, ⟨%hvs_a, %hu_in_eq⟩, #Hcinv_p, Hown_p, #Hcinv_a, Hown_a, Hrepack⟩
              subst hvs_a; subst hu_in_eq
              irevert Hown_v
              unfold LLBC.Iris.ownVal
              dsimp only [LLBC.Iris.HasValConcretizes]
              iintro ⟨%hvs_v, _⟩
              subst hvs_v
              irevert Hwp
              dsimp only [atomicStoreFn]
              erw [MagicSpecs.wpWith_specE_call]
              have hwp_st : (fun res => i.Ψ_itree (LLBCSharp.wrapReturnData (E := SpecE)
                  atomicStoreSig.toSymbolicStub res)) =
                  (fun _ : Unit => i.Ψ_itree (.lit .unit, [])) := rfl
              erw [hwp_st]
              iintro Hwp
              have hdom : (SpecCall.mk "atomic" "store"
                  [.adt "AtomicI32" (.nat aid_arg), .lit (.int v_arg)] none
                  (.data .unit)).domain = "atomic" := rfl
              ihave Hspec := hspec γt _ E (fun _ : Unit => i.Ψ_itree (.lit .unit, [])) hdom $$ Hwp
              irevert Hspec
              dsimp only [atomicMagicSpecs, atomicOpSpecs, MagicSpecs.ofAtomic]
              erw [show atomicAtomicSpec ⟨"atomic", "store",
                    [.adt "AtomicI32" (.nat aid_arg), .lit (.int v_arg)], none, .data .unit⟩ =
                  { Idx := Int, Pre := fun old => atomicModel aid_arg old,
                    Post := fun _ (_ : Unit) => atomicModel aid_arg v_arg } from rfl]
              have hne_ops : ¬ (("store" : String) = "new" ∨ "store" = "into_inner") := by decide
              simp only [hne_ops, ↓reduceIte]
              iintro Hspec
              irevert Hown
              simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length, PL.compileLit]
              iintro Hown
              icases Hown with ⟨Hba_sz, Hba_sl, Hbv_sz, Hbv_sl, _⟩
              icases (PL.Iris.pointsToSlice_singleton ⟨b_a, 0⟩ (.own 1) (.ptr a)).mp $$ Hba_sl with Hba_c
              icases (PL.Iris.pointsToSlice_singleton ⟨b_v, 0⟩ (.own 1) (.lit (.int v_arg))).mp
                $$ Hbv_sl with Hbv_c
              icases (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) .bot).mp
                $$ Hret_sl with Hret_c
              iapply LLBC.Iris.lwp_of_wp
              iapply (wp_callWrap_twp (lbs := [b_a, b_v]) (retBlock := retBlock) (retSz := 1))
              dsimp only [atomicStorePLDecl, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
                PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
              rw [ha, hv, hret]
              dsimp only
              iapply PL.Iris.twp_seq
              rw [← show (PL.Iris.EctxItem.atomicStorePtrCtx
                  ((PL.Iris.Expr.val (.val [.ptr ⟨b_v, 0⟩])).load 1)).fillItem
                  ((PL.Iris.Expr.val (.val [.ptr ⟨b_a, 0⟩])).load 1) =
                  PL.Iris.Expr.atomicStore ((PL.Iris.Expr.val (.val [.ptr ⟨b_a, 0⟩])).load 1)
                    ((PL.Iris.Expr.val (.val [.ptr ⟨b_v, 0⟩])).load 1) from rfl]
              iapply (PL.Iris.twp_bind_fillItem (.atomicStorePtrCtx _))
              iapply PL.Iris.twp_load_cell $$ Hba_c
              iintro Hba_c
              dsimp only [PL.Iris.EctxItem.fillItem]
              rw [← show (PL.Iris.EctxItem.atomicStoreValCtx [.ptr a]).fillItem
                  ((PL.Iris.Expr.val (.val [.ptr ⟨b_v, 0⟩])).load 1) =
                  PL.Iris.Expr.atomicStore (.val (.val [.ptr a]))
                    ((PL.Iris.Expr.val (.val [.ptr ⟨b_v, 0⟩])).load 1) from rfl]
              iapply (PL.Iris.twp_bind_fillItem (.atomicStoreValCtx [.ptr a]))
              iapply PL.Iris.twp_load_cell $$ Hbv_c
              iintro Hbv_c
              dsimp only [PL.Iris.EctxItem.fillItem]
              iapply _root_.Iris.twp.fupd_twp
              imod Hspec with Hau
              imodintro
              iapply (_root_.Iris.twp.atomic (s := st) (E₁ := E) (E₂ := ∅))
              imod (atomic_cinvs_acc hsub) $$ Hcinv_p Hown_p Hcinv_a Hown_a
                with ⟨%cur_phys, Hcell, Ha_auth, Hclose_all⟩
              imod Hau with ⟨%old_log, Hmod, Hcommit⟩
              icases atomic_agree $$ Ha_auth Hmod with %heq_cur
              subst heq_cur
              imod (atomic_update v_arg) $$ Ha_auth Hmod with ⟨Ha_auth', Hmod'⟩
              iapply _root_.Iris.fupd_intro
              iapply (PL.Iris.twp_atomic_store (s := st) (E := ∅) (addr := a)
                (old_c := .lit (.int cur_phys)) (c := .lit (.int v_arg))) $$ Hcell
              iintro Hcell'
              imod Hcommit $$ %() Hmod' with HΨ
              imod Hclose_all $$ %v_arg Hcell' Ha_auth' with ⟨Hown_p', Hown_a'⟩
              imod HΨ
              iapply _root_.Iris.fupd_intro
              iapply PL.Iris.twp_seq
              iapply PL.Iris.twp_store_cell $$ Hret_c
              iintro Hret_c
              iapply PL.Iris.twp_val
              iapply (PL.Iris.wp_callWrap_ret (localBlocks := [b_a, b_v]) (retBlock := retBlock)
                  (retSz := 1) (v_ret := [.lit .unit]) [(b_a, [.ptr a]), (b_v, [.lit (.int v_arg)])]
                  rfl rfl)
                $$ [Hba_sz Hba_c Hbv_sz Hbv_c] Hret_sz [Hret_c]
              · simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
                isplitl [Hba_sz]; · iexact Hba_sz
                isplitl [Hba_c]; · iapply (PL.Iris.pointsToSlice_singleton ⟨b_a, 0⟩ (.own 1) (.ptr a)).mpr; iexact Hba_c
                isplitl [Hbv_sz]; · iexact Hbv_sz
                isplitl [Hbv_c]; · iapply (PL.Iris.pointsToSlice_singleton ⟨b_v, 0⟩ (.own 1) (.lit (.int v_arg))).mpr; iexact Hbv_c
                · ipureintro; trivial
              · iapply (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) (.lit .unit)).mpr; iexact Hret_c
              iapply _root_.Iris.BI.later_intro
              ihave Hshr_back := Hrepack $$ Hown_p' Hown_a'
              let u_out : LLBC.Val :=
                .adtShr atomicI32Spec (.nat aid_arg) (.prod (.nat cid) (.prod (.nat γ_sh) (.nat γ_a)))
              unfold funSpecPost
              rw [hfd, hv_eq, hshr_eq]
              dsimp only [atomicStoreExtern, ExternFun.ofFnLean, atomicStoreSig,
                LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy, LLBCSharp.FunDecl.hasMutSignature,
                LLBCSharp.Ty.hasMutBorrows, List.any, List.map, List.length]
              simp only [Bool.or_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.zip, List.zipWith]
              iexists (.lit .unit), (.lit .unit), [], []
              isplit
              · ipureintro; exact ⟨rfl, rfl, rfl, rfl, .plain rfl .unit, rfl, .nil⟩
              isplitl []
              · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
                isplit <;> ipureintro <;> first | rfl | trivial
              isplitl []; · simp only [LLBCSharp.IrisWP.rawShrTokBag, List.map]; ipureintro; trivial
              isplitl [HΨ]; · imodintro; iexact HΨ
              · iapply BI.BigSepL.bigSepL_singleton.mpr
                dsimp only [LLBCSharp.IrisWP.llbcLoansAt]
                rw [show List.flatMap
                    (fun q : (String × LLBCSharp.Ty) × LLBC.Val => LLBCSharp.IrisWP.llbcLoansAt 0 q.1.2 q.2)
                    [(("a", LLBCSharp.Ty.ref 0 (.adt atomicI32Spec)), .borrowShr ℓ_pl),
                      (("v", LLBCSharp.Ty.int), .lit (.int v_arg))] = [] from rfl,
                    show LLBCSharp.IrisWP.shrTokAt (0 : LLBC.RegionVar) ([] : List _) = [] from rfl,
                    show LLBCSharp.IrisWP.shrTokAt 0 [(0, ℓ_pl, F, u_out)] =
                      [(ℓ_pl, F.toShrFrac, u_out)] from rfl]
                iapply (concreteAbsInterpG_shr_trivial (MSpecs γt)
            [(ℓ_pl, F.toShrFrac, u_out)])
                unfold LLBCSharp.IrisWP.rawShrTokBag
                isplitl [Hshr_back]; · iexact Hshr_back
                · unfold LLBCSharp.IrisWP.rawShrTokBag; ipureintro; trivial

theorem atomicCas_sound {hlc : HasLC} {st : Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [AtomicMutexGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hadt_atomic : LLBC.Iris.evalAdtSpecSem (lp.adtEnv (hlc := hlc) (GF := GF)) atomicI32Spec =
      atomicSemAdtEntry)
    (hfind : lp.fnEnv "atomic_cas" = some atomicCasExtern.fSem)
    (hspec : ∀ γt c M Ψ, c.domain = "atomic" → (MSpecs γt).run c M Ψ ⊢ atomicMagicSpecs.run c M Ψ) :
    ExternFnBodySound st MSpecs lp atomicCasExtern := by
  refine externFnBodySound_of_fnLean (hlc := hlc) (st := st) (GF := GF)
    (ef := atomicCasExtern) (fLean := atomicCasFn) hfind rfl ?_
  intro instGS γt E hsub i _ hfd args hlen_ll hlen_hv hargs htm hshr
  letI := instGS
  change Nat × Int × Int at args
  rcases args with ⟨aid_arg, exp_arg, des_arg⟩
  have hlen_pls : i.arg_pls.length = 3 := by
    simpa [hfd, atomicCasExtern, atomicCasSig] using i.hlen_pls
  dsimp only [atomicCasExtern, atomicCasSig, LLBC.FunSig.toSymbolicStub] at hlen_ll
  obtain ⟨vs_a, vs_e, vs_d, hvs_eq⟩ : ∃ vs_a vs_e vs_d, i.arg_pls = [vs_a, vs_e, vs_d] := by
    rcases x : i.arg_pls with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp_all
  obtain ⟨v_a, v_e, v_d, hv_eq⟩ : ∃ v_a v_e v_d, i.arg_llbcs = [v_a, v_e, v_d] := by
    rcases x : i.arg_llbcs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp_all
  rw [hv_eq, hargs] at htm hshr
  dsimp only [atomicCasExtern, ExternFun.ofFnLean, atomicCasSig, LLBC.FunSig.toSymbolicStub,
    List.map, LLBCSharp.toSymbolicTy, List.zip_cons_cons, List.zip_nil_left,
    LLBCSharp.toDataTuple, LLBCSharp.toDataVal] at htm hshr hargs
  cases htm with
  | cons htm_a htm_rest1 =>
    cases htm_rest1 with
    | cons htm_e htm_rest2 =>
      cases htm_rest2 with
      | cons htm_d _ =>
        cases htm_a with
        | plain hnb _ => cases hnb
        | @shr _ _ ℓ_pl _ hnb =>
          cases htm_e with
          | plain _ hplain_e =>
            cases hplain_e with
            | int =>
              cases htm_d with
              | plain _ hplain_d =>
                cases hplain_d with
                | int =>
                  dsimp only [List.flatMap, List.append_nil, LLBCSharp.IrisWP.llbcShrLeaves] at hshr
                  obtain ⟨s0, hshr_eq⟩ : ∃ s0, i.shrArgs = [s0] := by
                    rcases hx : i.shrArgs with _ | ⟨s0, _ | ⟨_, _⟩⟩
                    · rw [hx] at hshr; cases hshr
                    · exact ⟨s0, rfl⟩
                    · rw [hx] at hshr; cases hshr with | cons _ htl => cases htl
                  rw [hshr_eq] at hshr
                  cases hshr with
                  | @cons _ _ shr_tl _ hmatch_s0 hshr_tl =>
                    cases hshr_tl
                    rcases s0 with ⟨ρ_s, ℓ_s, F, u_in⟩
                    dsimp only at hmatch_s0
                    rcases hmatch_s0 with ⟨hρ_eq, hℓ_eq, hown_in, hsz_in⟩
                    subst hρ_eq; subst ℓ_s
                    rw [hvs_eq, hv_eq, hshr_eq]
                    dsimp only [List.zip, List.zipWith]
                    iintro _ _ ⟨⟨_, Hown_a⟩, ⟨_, Hown_e⟩, ⟨_, Hown_d⟩, _⟩ Hshr_bag Hwp
                      %calleeEnv %paramBlocks %localBlocks' %retBlock ⟨%hpb, %hlb, %hlu⟩
                    rcases paramBlocks with _ | ⟨b_a, _ | ⟨b_e, _ | ⟨b_d, _ | _⟩⟩⟩ <;> try cases hpb
                    have hnil_lb : localBlocks' = [] := List.eq_nil_of_length_eq_zero hlb
                    subst hnil_lb
                    simp only [List.append_nil, List.zipWith, List.map, List.replicate]
                    iintro Hret_sz Hret_sl Hown
                    have ha : calleeEnv "a" = some b_a := by
                      simpa [atomicCasExtern, ExternFun.ofFnLean, atomicCasPLDecl,
                        PL.Iris.lookupVarBlock] using hlu "a"
                    have he : calleeEnv "expected" = some b_e := by
                      simpa [atomicCasExtern, ExternFun.ofFnLean, atomicCasPLDecl,
                        PL.Iris.lookupVarBlock] using hlu "expected"
                    have hd : calleeEnv "desired" = some b_d := by
                      simpa [atomicCasExtern, ExternFun.ofFnLean, atomicCasPLDecl,
                        PL.Iris.lookupVarBlock] using hlu "desired"
                    have hret : calleeEnv "ret" = some retBlock := by
                      simpa [atomicCasExtern, ExternFun.ofFnLean, atomicCasPLDecl,
                        PL.Iris.lookupVarBlock] using hlu "ret"
                    irevert Hshr_bag
                    unfold LLBCSharp.IrisWP.rawShrTokBag
                    iintro ⟨Hshr_in, _⟩
                    icases (shrArg_atomicI32_elim hadt_atomic hown_in) $$ Hown_a Hshr_in with
                      ⟨%a, %cid, %γ_sh, %γ_a, %q, ⟨%hvs_a, %hu_in_eq⟩, #Hcinv_p, Hown_p, #Hcinv_a, Hown_a, Hrepack⟩
                    subst hvs_a; subst hu_in_eq
                    irevert Hown_e Hown_d
                    unfold LLBC.Iris.ownVal
                    dsimp only [LLBC.Iris.HasValConcretizes]
                    iintro ⟨%hvs_e, _⟩ ⟨%hvs_d, _⟩
                    subst hvs_e
                    subst hvs_d
                    irevert Hwp
                    dsimp only [atomicCasFn]
                    erw [MagicSpecs.wpWith_specE_call]
                    have hwp_cas : (fun res => i.Ψ_itree (LLBCSharp.wrapReturnData (E := SpecE)
                        atomicCasSig.toSymbolicStub res)) =
                        (fun r : Bool => i.Ψ_itree (.lit (.bool r), [])) := rfl
                    erw [hwp_cas]
                    iintro Hwp
                    have hdom : (SpecCall.mk "atomic" "cas"
                        [.adt "AtomicI32" (.nat aid_arg),
                          .lit (.int exp_arg), .lit (.int des_arg)] none
                        (.data .bool)).domain = "atomic" := rfl
                    ihave Hspec := hspec γt _ E (fun r : Bool => i.Ψ_itree (.lit (.bool r), [])) hdom $$ Hwp
                    irevert Hspec
                    dsimp only [atomicMagicSpecs, atomicOpSpecs, MagicSpecs.ofAtomic]
                    erw [show atomicAtomicSpec ⟨"atomic", "cas",
                          [.adt "AtomicI32" (.nat aid_arg), .lit (.int exp_arg), .lit (.int des_arg)],
                          none, .data .bool⟩ =
                        { Idx := Int, Pre := fun cur => atomicModel aid_arg cur,
                          Post := fun cur (b : Bool) =>
                            iprop(⌜b = decide (cur = exp_arg)⌝ ∗
                              atomicModel aid_arg (if cur = exp_arg then des_arg else cur)) } from rfl]
                    have hne_ops : ¬ (("cas" : String) = "new" ∨ "cas" = "into_inner") := by decide
                    simp only [hne_ops, ↓reduceIte]
                    iintro Hspec
                    irevert Hown
                    simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length, PL.compileLit]
                    iintro Hown
                    icases Hown with ⟨Hba_sz, Hba_sl, Hbe_sz, Hbe_sl, Hbd_sz, Hbd_sl, _⟩
                    icases (PL.Iris.pointsToSlice_singleton ⟨b_a, 0⟩ (.own 1) (.ptr a)).mp $$ Hba_sl with Hba_c
                    icases (PL.Iris.pointsToSlice_singleton ⟨b_e, 0⟩ (.own 1) (.lit (.int exp_arg))).mp
                      $$ Hbe_sl with Hbe_c
                    icases (PL.Iris.pointsToSlice_singleton ⟨b_d, 0⟩ (.own 1) (.lit (.int des_arg))).mp
                      $$ Hbd_sl with Hbd_c
                    icases (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) .bot).mp
                      $$ Hret_sl with Hret_c
                    iapply LLBC.Iris.lwp_of_wp
                    iapply (wp_callWrap_twp (lbs := [b_a, b_e, b_d]) (retBlock := retBlock) (retSz := 1))
                    dsimp only [atomicCasPLDecl, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
                      PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
                    rw [ha, he, hd, hret]
                    dsimp only
                    iapply PL.Iris.twp_seq
                    rw [← show (PL.Iris.EctxItem.storeR (.val (.val [.ptr ⟨retBlock, 0⟩]))).fillItem
                        (PL.Iris.Expr.cas ((PL.Iris.Expr.val (.val [.ptr ⟨b_a, 0⟩])).load 1)
                          ((PL.Iris.Expr.val (.val [.ptr ⟨b_e, 0⟩])).load 1)
                          ((PL.Iris.Expr.val (.val [.ptr ⟨b_d, 0⟩])).load 1)) =
                        (PL.Iris.Expr.val (.val [.ptr ⟨retBlock, 0⟩])).store
                          (PL.Iris.Expr.cas ((PL.Iris.Expr.val (.val [.ptr ⟨b_a, 0⟩])).load 1)
                            ((PL.Iris.Expr.val (.val [.ptr ⟨b_e, 0⟩])).load 1)
                            ((PL.Iris.Expr.val (.val [.ptr ⟨b_d, 0⟩])).load 1)) from rfl]
                    iapply (PL.Iris.twp_bind_fillItem (.storeR (.val (.val [.ptr ⟨retBlock, 0⟩]))))
                    rw [← show (PL.Iris.EctxItem.casPtrCtx
                        ((PL.Iris.Expr.val (.val [.ptr ⟨b_e, 0⟩])).load 1)
                        ((PL.Iris.Expr.val (.val [.ptr ⟨b_d, 0⟩])).load 1)).fillItem
                        ((PL.Iris.Expr.val (.val [.ptr ⟨b_a, 0⟩])).load 1) =
                        PL.Iris.Expr.cas ((PL.Iris.Expr.val (.val [.ptr ⟨b_a, 0⟩])).load 1)
                          ((PL.Iris.Expr.val (.val [.ptr ⟨b_e, 0⟩])).load 1)
                          ((PL.Iris.Expr.val (.val [.ptr ⟨b_d, 0⟩])).load 1) from rfl]
                    iapply (PL.Iris.twp_bind_fillItem (.casPtrCtx _ _))
                    iapply PL.Iris.twp_load_cell $$ Hba_c
                    iintro Hba_c
                    dsimp only [PL.Iris.EctxItem.fillItem]
                    rw [← show (PL.Iris.EctxItem.casExpCtx [.ptr a]
                        ((PL.Iris.Expr.val (.val [.ptr ⟨b_d, 0⟩])).load 1)).fillItem
                        ((PL.Iris.Expr.val (.val [.ptr ⟨b_e, 0⟩])).load 1) =
                        PL.Iris.Expr.cas (.val (.val [.ptr a]))
                          ((PL.Iris.Expr.val (.val [.ptr ⟨b_e, 0⟩])).load 1)
                          ((PL.Iris.Expr.val (.val [.ptr ⟨b_d, 0⟩])).load 1) from rfl]
                    iapply (PL.Iris.twp_bind_fillItem (.casExpCtx [.ptr a] _))
                    iapply PL.Iris.twp_load_cell $$ Hbe_c
                    iintro Hbe_c
                    dsimp only [PL.Iris.EctxItem.fillItem]
                    rw [← show (PL.Iris.EctxItem.casDesCtx [.ptr a] [.lit (.int exp_arg)]).fillItem
                        ((PL.Iris.Expr.val (.val [.ptr ⟨b_d, 0⟩])).load 1) =
                        PL.Iris.Expr.cas (.val (.val [.ptr a])) (.val (.val [.lit (.int exp_arg)]))
                          ((PL.Iris.Expr.val (.val [.ptr ⟨b_d, 0⟩])).load 1) from rfl]
                    iapply (PL.Iris.twp_bind_fillItem (.casDesCtx [.ptr a] [.lit (.int exp_arg)]))
                    iapply PL.Iris.twp_load_cell $$ Hbd_c
                    iintro Hbd_c
                    dsimp only [PL.Iris.EctxItem.fillItem]
                    iapply _root_.Iris.twp.fupd_twp
                    imod Hspec with Hau
                    imodintro
                    iapply (_root_.Iris.twp.atomic (s := st) (E₁ := E) (E₂ := ∅))
                    imod (atomic_cinvs_acc hsub) $$ Hcinv_p Hown_p Hcinv_a Hown_a
                      with ⟨%cur_phys, Hcell, Ha_auth, Hclose_all⟩
                    imod Hau with ⟨%cur_log, Hmod, Hcommit⟩
                    icases atomic_agree $$ Ha_auth Hmod with %heq_cur
                    subst heq_cur
                    by_cases hcas : cur_phys = exp_arg
                    · subst hcas
                      imod (atomic_update des_arg) $$ Ha_auth Hmod with ⟨Ha_auth', Hmod'⟩
                      iapply _root_.Iris.fupd_intro
                      iapply (PL.Iris.twp_cas_eq (s := st) (E := ∅) (addr := a)
                        (c := .lit (.int cur_phys)) (c_exp := .lit (.int cur_phys))
                        (c_des := .lit (.int des_arg)) rfl) $$ Hcell
                      iintro Hcell'
                      imod Hcommit $$ %true [Hmod'] with HΨ
                      · isplit; · ipureintro; simp
                        · simp only [↓reduceIte]; iexact Hmod'
                      imod Hclose_all $$ %des_arg Hcell' Ha_auth' with ⟨Hown_p', Hown_a'⟩
                      imod HΨ
                      iapply _root_.Iris.fupd_intro
                      iapply PL.Iris.twp_store_cell $$ Hret_c
                      iintro Hret_c
                      iapply PL.Iris.twp_val
                      iapply (PL.Iris.wp_callWrap_ret (localBlocks := [b_a, b_e, b_d])
                          (retBlock := retBlock) (retSz := 1) (v_ret := [PL.Cell.true])
                          [(b_a, [.ptr a]), (b_e, [.lit (.int cur_phys)]), (b_d, [.lit (.int des_arg)])]
                          rfl rfl)
                        $$ [Hba_sz Hba_c Hbe_sz Hbe_c Hbd_sz Hbd_c] Hret_sz [Hret_c]
                      · simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
                        isplitl [Hba_sz]; · iexact Hba_sz
                        isplitl [Hba_c]; · iapply (PL.Iris.pointsToSlice_singleton ⟨b_a, 0⟩ (.own 1) (.ptr a)).mpr; iexact Hba_c
                        isplitl [Hbe_sz]; · iexact Hbe_sz
                        isplitl [Hbe_c]; · iapply (PL.Iris.pointsToSlice_singleton ⟨b_e, 0⟩ (.own 1) (.lit (.int cur_phys))).mpr; iexact Hbe_c
                        isplitl [Hbd_sz]; · iexact Hbd_sz
                        isplitl [Hbd_c]; · iapply (PL.Iris.pointsToSlice_singleton ⟨b_d, 0⟩ (.own 1) (.lit (.int des_arg))).mpr; iexact Hbd_c
                        · ipureintro; trivial
                      · iapply (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) PL.Cell.true).mpr; iexact Hret_c
                      iapply _root_.Iris.BI.later_intro
                      ihave Hshr_back := Hrepack $$ Hown_p' Hown_a'
                      let u_out : LLBC.Val :=
                        .adtShr atomicI32Spec (.nat aid_arg) (.prod (.nat cid) (.prod (.nat γ_sh) (.nat γ_a)))
                      unfold funSpecPost
                      rw [hfd, hv_eq, hshr_eq]
                      dsimp only [atomicCasExtern, ExternFun.ofFnLean, atomicCasSig,
                        LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
                        LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows,
                        List.any, List.map, List.length]
                      simp only [Bool.or_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
                        List.zip, List.zipWith]
                      iexists (.lit (.bool true)), (.lit (.bool true)), [], []
                      isplit
                      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, .plain rfl (.bool true), rfl, .nil⟩
                      isplitl []
                      · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
                        isplit <;> ipureintro <;> first | rfl | trivial
                      isplitl []; · simp only [LLBCSharp.IrisWP.rawShrTokBag, List.map]; ipureintro; trivial
                      isplitl [HΨ]; · imodintro; iexact HΨ
                      · iapply BI.BigSepL.bigSepL_singleton.mpr
                        dsimp only [LLBCSharp.IrisWP.llbcLoansAt]
                        rw [show List.flatMap
                            (fun q : (String × LLBCSharp.Ty) × LLBC.Val => LLBCSharp.IrisWP.llbcLoansAt 0 q.1.2 q.2)
                            [(("a", LLBCSharp.Ty.ref 0 (.adt atomicI32Spec)), .borrowShr ℓ_pl),
                              (("expected", LLBCSharp.Ty.int), .lit (.int cur_phys)),
                              (("desired", LLBCSharp.Ty.int), .lit (.int des_arg))] = [] from rfl,
                            show LLBCSharp.IrisWP.shrTokAt (0 : LLBC.RegionVar) ([] : List _) = [] from rfl,
                            show LLBCSharp.IrisWP.shrTokAt 0 [(0, ℓ_pl, F, u_out)] =
                              [(ℓ_pl, F.toShrFrac, u_out)] from rfl]
                        iapply (concreteAbsInterpG_shr_trivial (MSpecs γt)
            [(ℓ_pl, F.toShrFrac, u_out)])
                        unfold LLBCSharp.IrisWP.rawShrTokBag
                        isplitl [Hshr_back]; · iexact Hshr_back
                        · unfold LLBCSharp.IrisWP.rawShrTokBag; ipureintro; trivial
                    · have hne_cell : PL.Cell.lit (.int cur_phys) ≠ PL.Cell.lit (.int exp_arg) := by
                        intro h; injection h with hl; exact hcas (by injection hl)
                      iapply _root_.Iris.fupd_intro
                      iapply (PL.Iris.twp_cas_ne (s := st) (E := ∅) (addr := a)
                        (c := .lit (.int cur_phys)) (c_exp := .lit (.int exp_arg))
                        (c_des := .lit (.int des_arg)) hne_cell) $$ Hcell
                      iintro Hcell'
                      imod Hcommit $$ %false [Hmod] with HΨ
                      · isplit; · ipureintro; simp [hcas]
                        · simp only [hcas, ↓reduceIte]; iexact Hmod
                      imod Hclose_all $$ %cur_phys Hcell' Ha_auth with ⟨Hown_p', Hown_a'⟩
                      imod HΨ
                      iapply _root_.Iris.fupd_intro
                      iapply PL.Iris.twp_store_cell $$ Hret_c
                      iintro Hret_c
                      iapply PL.Iris.twp_val
                      iapply (PL.Iris.wp_callWrap_ret (localBlocks := [b_a, b_e, b_d])
                          (retBlock := retBlock) (retSz := 1) (v_ret := [PL.Cell.false])
                          [(b_a, [.ptr a]), (b_e, [.lit (.int exp_arg)]), (b_d, [.lit (.int des_arg)])]
                          rfl rfl)
                        $$ [Hba_sz Hba_c Hbe_sz Hbe_c Hbd_sz Hbd_c] Hret_sz [Hret_c]
                      · simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
                        isplitl [Hba_sz]; · iexact Hba_sz
                        isplitl [Hba_c]; · iapply (PL.Iris.pointsToSlice_singleton ⟨b_a, 0⟩ (.own 1) (.ptr a)).mpr; iexact Hba_c
                        isplitl [Hbe_sz]; · iexact Hbe_sz
                        isplitl [Hbe_c]; · iapply (PL.Iris.pointsToSlice_singleton ⟨b_e, 0⟩ (.own 1) (.lit (.int exp_arg))).mpr; iexact Hbe_c
                        isplitl [Hbd_sz]; · iexact Hbd_sz
                        isplitl [Hbd_c]; · iapply (PL.Iris.pointsToSlice_singleton ⟨b_d, 0⟩ (.own 1) (.lit (.int des_arg))).mpr; iexact Hbd_c
                        · ipureintro; trivial
                      · iapply (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) PL.Cell.false).mpr; iexact Hret_c
                      iapply _root_.Iris.BI.later_intro
                      ihave Hshr_back := Hrepack $$ Hown_p' Hown_a'
                      let u_out : LLBC.Val :=
                        .adtShr atomicI32Spec (.nat aid_arg) (.prod (.nat cid) (.prod (.nat γ_sh) (.nat γ_a)))
                      unfold funSpecPost
                      rw [hfd, hv_eq, hshr_eq]
                      dsimp only [atomicCasExtern, ExternFun.ofFnLean, atomicCasSig,
                        LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
                        LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows,
                        List.any, List.map, List.length]
                      simp only [Bool.or_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
                        List.zip, List.zipWith]
                      iexists (.lit (.bool false)), (.lit (.bool false)), [], []
                      isplit
                      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, .plain rfl (.bool false), rfl, .nil⟩
                      isplitl []
                      · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
                        isplit <;> ipureintro <;> first | rfl | trivial
                      isplitl []; · simp only [LLBCSharp.IrisWP.rawShrTokBag, List.map]; ipureintro; trivial
                      isplitl [HΨ]; · imodintro; iexact HΨ
                      · iapply BI.BigSepL.bigSepL_singleton.mpr
                        dsimp only [LLBCSharp.IrisWP.llbcLoansAt]
                        rw [show List.flatMap
                            (fun q : (String × LLBCSharp.Ty) × LLBC.Val => LLBCSharp.IrisWP.llbcLoansAt 0 q.1.2 q.2)
                            [(("a", LLBCSharp.Ty.ref 0 (.adt atomicI32Spec)), .borrowShr ℓ_pl),
                              (("expected", LLBCSharp.Ty.int), .lit (.int exp_arg)),
                              (("desired", LLBCSharp.Ty.int), .lit (.int des_arg))] = [] from rfl,
                            show LLBCSharp.IrisWP.shrTokAt (0 : LLBC.RegionVar) ([] : List _) = [] from rfl,
                            show LLBCSharp.IrisWP.shrTokAt 0 [(0, ℓ_pl, F, u_out)] =
                              [(ℓ_pl, F.toShrFrac, u_out)] from rfl]
                        iapply (concreteAbsInterpG_shr_trivial (MSpecs γt)
            [(ℓ_pl, F.toShrFrac, u_out)])
                        unfold LLBCSharp.IrisWP.rawShrTokBag
                        isplitl [Hshr_back]; · iexact Hshr_back
                        · unfold LLBCSharp.IrisWP.rawShrTokBag; ipureintro; trivial

end AtomicI32Externs

/-! ## Section 4: Part B — Reusable Spin-Locked `Mutex<T>` (`unsafe impl Sync`) -/

section MutexExterns

/-! ### Plain-Value and `DataVal` Codec Helpers for Polymorphic `τ : LLBC.Ty` -/

private theorem toLLBCTy_toSymbolicTy :
    ∀ (τ : LLBC.Ty), LLBCSharp.IrisWP.toLLBCTy (LLBCSharp.toSymbolicTy τ) = τ
  | .bool => rfl
  | .int => rfl
  | .unit => rfl
  | .pair τ₀ τ₁ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.toLLBCTy, toLLBCTy_toSymbolicTy τ₀,
        toLLBCTy_toSymbolicTy τ₁]
  | .sum τ₀ τ₁ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.toLLBCTy, toLLBCTy_toSymbolicTy τ₀,
        toLLBCTy_toSymbolicTy τ₁]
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

private theorem sizeof_toSymbolicTy :
    ∀ (τ : LLBC.Ty), (LLBCSharp.toSymbolicTy τ).sizeof = τ.sizeof
  | .bool => rfl
  | .int => rfl
  | .unit => rfl
  | .pair τ₀ τ₁ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.sizeof, LLBC.Ty.sizeof,
        sizeof_toSymbolicTy τ₀, sizeof_toSymbolicTy τ₁]
  | .sum τ₀ τ₁ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.sizeof, LLBC.Ty.sizeof,
        sizeof_toSymbolicTy τ₀, sizeof_toSymbolicTy τ₁]
  | .ref _ _ => rfl
  | .refMut _ _ => rfl
  | .rawPtr _ => rfl
  | .unsafeCell τ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.sizeof, LLBC.Ty.sizeof,
        sizeof_toSymbolicTy τ]
  | .adt _ => rfl

private theorem hasMutBorrows_false_of_hasBorrows_false :
    ∀ {τ : LLBCSharp.Ty}, τ.hasBorrows = Bool.false → τ.hasMutBorrows = Bool.false
  | .pair τ₀ τ₁, h => by
      simp only [LLBCSharp.Ty.hasBorrows, LLBCSharp.Ty.hasMutBorrows, Bool.or_eq_false_iff] at h ⊢
      exact ⟨hasMutBorrows_false_of_hasBorrows_false h.1, hasMutBorrows_false_of_hasBorrows_false h.2⟩
  | .sum τ₀ τ₁, h => by
      simp only [LLBCSharp.Ty.hasBorrows, LLBCSharp.Ty.hasMutBorrows, Bool.or_eq_false_iff] at h ⊢
      exact ⟨hasMutBorrows_false_of_hasBorrows_false h.1, hasMutBorrows_false_of_hasBorrows_false h.2⟩
  | .unsafeCell τ, h => by
      simp only [LLBCSharp.Ty.hasBorrows, LLBCSharp.Ty.hasMutBorrows] at h ⊢
      first | rfl | exact hasMutBorrows_false_of_hasBorrows_false h
  | .ref _ _, h => by simp [LLBCSharp.Ty.hasBorrows] at h
  | .refMut _ _, h => by simp [LLBCSharp.Ty.hasBorrows] at h
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ => rfl

private theorem tyMatchesLLBC_to_ownPlainValTy :
    ∀ {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : LLBC.DataVal},
      τ.hasBorrows = Bool.false →
      LLBCSharp.IrisWP.TyMatchesLLBC τ v hv →
      LLBCSharp.IrisWP.OwnPlainValTy τ v hv
  | _, _, _, _, .plain _ h => h
  | _, _, _, hnb, .pair h₀ h₁ => by
      simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
      exact .pair (tyMatchesLLBC_to_ownPlainValTy hnb.1 h₀)
        (tyMatchesLLBC_to_ownPlainValTy hnb.2 h₁)
  | _, _, _, hnb, .mut _ _ => by simp [LLBCSharp.Ty.hasBorrows] at hnb
  | _, _, _, hnb, .shr _ => by simp [LLBCSharp.Ty.hasBorrows] at hnb

private theorem tyMatchesLLBC_to_ownPlainValTyLLBC {τ : LLBC.Ty} {v : LLBC.Val} {hv : LLBC.DataVal}
    (hnb : τ.hasBorrows = Bool.false)
    (htm : LLBCSharp.IrisWP.TyMatchesLLBC (LLBCSharp.toSymbolicTy τ) v hv) :
    LLBC.OwnPlainValTyLLBC τ v hv := by
  have hnb_sym : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false :=
    (hasBorrows_toSymbolicTy τ).trans hnb
  have hown := tyMatchesLLBC_to_ownPlainValTy hnb_sym htm
  have hll := LLBCSharp.IrisWP.OwnPlainValTy.to_llbc.mp hown
  rwa [toLLBCTy_toSymbolicTy τ] at hll

private theorem modelValHasTy_exists_raw :
    ∀ {mv : LLBC.ModelVal} {m : LLBC.ModelTy},
      LLBC.ModelValHasTy mv m →
      ∃ r : m.LeanTy, LLBC.toModelVal m r = mv
  | _, _, .unit => ⟨(), rfl⟩
  | _, _, .nat n => ⟨n, rfl⟩
  | _, _, .int n => ⟨n, rfl⟩
  | _, _, .bool b => ⟨b, rfl⟩
  | _, _, .prod h₀ h₁ =>
      let ⟨r₀, hr₀⟩ := modelValHasTy_exists_raw h₀
      let ⟨r₁, hr₁⟩ := modelValHasTy_exists_raw h₁
      ⟨(r₀, r₁), by simp [LLBC.toModelVal, hr₀, hr₁]⟩
  | _, _, .inl h₀ =>
      let ⟨r₀, hr₀⟩ := modelValHasTy_exists_raw h₀
      ⟨.inl r₀, by simp [LLBC.toModelVal, hr₀]⟩
  | _, _, .inr h₁ =>
      let ⟨r₁, hr₁⟩ := modelValHasTy_exists_raw h₁
      ⟨.inr r₁, by simp [LLBC.toModelVal, hr₁]⟩
  | _, _, .listNil => ⟨[], rfl⟩
  | _, _, .listCons hd tl =>
      let ⟨r, hr⟩ := modelValHasTy_exists_raw hd
      let ⟨rs, hrs⟩ := modelValHasTy_exists_raw tl
      ⟨r :: rs, by simpa [LLBC.toModelVal, hr] using hrs⟩

private theorem ownPlainValTyLLBC_exists_raw :
    ∀ {τ : LLBC.Ty} {v : LLBC.Val} {hv : LLBC.DataVal},
      LLBC.OwnPlainValTyLLBC τ v hv →
      ∃ r : LLBC.eraseDataTy (LLBC.eraseTyDataLLBC τ),
        LLBC.toDataValD (LLBC.eraseTyDataLLBC τ) r = hv
  | _, _, _, .bool b => ⟨b, rfl⟩
  | _, _, _, .int n => ⟨n, rfl⟩
  | _, _, _, .unit => ⟨(), rfl⟩
  | _, _, _, .rawPtr bi off _ => ⟨⟨bi, off⟩, rfl⟩
  | _, _, _, .unsafeCell (cid := cid) _ => ⟨cid, rfl⟩
  | _, _, _, .adt hmv _ =>
      let ⟨r, hr⟩ := modelValHasTy_exists_raw hmv
      ⟨r, by simp [LLBC.toDataValD, hr]⟩
  | _, _, _, .pair h₀ h₁ =>
      let ⟨r₀, hr₀⟩ := ownPlainValTyLLBC_exists_raw h₀
      let ⟨r₁, hr₁⟩ := ownPlainValTyLLBC_exists_raw h₁
      ⟨(r₀, r₁), by simp [LLBC.toDataValD, hr₀, hr₁]⟩
  | _, _, _, .left h _ =>
      let ⟨r, hr⟩ := ownPlainValTyLLBC_exists_raw h
      ⟨.inl r, by simp [LLBC.toDataValD, hr]⟩
  | _, _, _, .right h _ =>
      let ⟨r, hr⟩ := ownPlainValTyLLBC_exists_raw h
      ⟨.inr r, by simp [LLBC.toDataValD, hr]⟩

/-! ### `LLBC` Signatures, `PL` Implementations, and `SpecE` Models for `Mutex<T>` -/

@[reducible] def mutexNewSig (τ : LLBC.Ty) (name : String := "mutex_new") : LLBC.FunSig :=
  { name := name, regions := [], params := [("x", τ)], retTy := .adt (mutexSpec τ) }

@[reducible] def mutexIntoInnerSig (τ : LLBC.Ty) (name : String := "mutex_into_inner") :
    LLBC.FunSig :=
  { name := name, regions := [], params := [("m", .adt (mutexSpec τ))], retTy := τ }

@[reducible] def mutexCallbackSig (τ : LLBC.Ty) (rs_env : List LLBC.RegionVar)
    (τ_Env τ_R : LLBC.Ty) (cbName : String) : LLBC.FunSig :=
  { name := cbName
    regions := 0 :: rs_env
    params := [("val", .refMut 0 τ), ("env", τ_Env)]
    retTy := τ_R }

@[reducible] def mutexWithLockSig (τ : LLBC.Ty) (rs_env : List LLBC.RegionVar)
    (τ_Env τ_R : LLBC.Ty) (name : String) : LLBC.FunSig :=
  { name := name
    regions := 0 :: rs_env
    params := [("m", .ref 0 (.adt (mutexSpec τ))), ("env", τ_Env)]
    retTy := τ_R
    emitBack := Bool.false }

def mutexNewPLDecl (τ : LLBC.Ty) (name : String := "mutex_new") : PL.FunDecl :=
  { name := name
    params := ["x"]
    locals := []
    retVar := "ret"
    retSz := (mutexSpec τ).sizeof
    body := .seq (.assign (.var "ret") (.op (.pair (.lit (.int 0)) (.copy (.var "x") τ.sizeof)))) .ret }

def mutexIntoInnerPLDecl (τ : LLBC.Ty) (name : String := "mutex_into_inner") : PL.FunDecl :=
  { name := name
    params := ["m"]
    locals := []
    retVar := "ret"
    retSz := τ.sizeof
    body := .seq (.assign (.var "ret") (.op (.copy (.proj (.var "m") 1) τ.sizeof))) .ret }

def mutexWithLockPLDecl (τ_Env τ_R : LLBC.Ty) (cbName name : String) : PL.FunDecl :=
  { name := name
    params := ["m", "env"]
    locals := [("cas_ok", 1), ("v_ref", 1)]
    retVar := "ret"
    retSz := τ_R.sizeof
    body :=
      .seq
        (.loop
          (.seq
            (.cas (.var "cas_ok") (.copy (.var "m") 1) (.lit (.int 0)) (.lit (.int 1)))
            (.ite (.copy (.var "cas_ok") 1) (.brk 0) (.cont 0))))
        (.seq
          (.assign (.var "v_ref") (.rawPtr (.proj (.deref (.var "m")) 1)))
          (.seq
            (.call (.var "ret") cbName [.copy (.var "v_ref") 1, .copy (.var "env") τ_Env.sizeof])
            (.seq
              (.atomicStore (.copy (.var "m") 1) (.lit (.int 0)))
              .ret))) }

def mutexNewSem : LLBCSharp.FnSem SpecE
  | [hv] =>
    ITree.bind
      (SpecE.call "mutex" "new" [hv] (.data (.adt "Mutex" .nat)))
      (fun mid => .ret (.adt "Mutex" (.nat mid), []))
  | _ => ITree.panic

def mutexIntoInnerSem (τ : LLBC.Ty) : LLBCSharp.FnSem SpecE
  | [LLBC.DataVal.adt "Mutex" (.nat mid)] =>
    let τ_D := LLBC.eraseTyDataLLBC τ
    ITree.bind
      (SpecE.call "mutex" "into_inner" [.adt "Mutex" (.nat mid)] (.data τ_D))
      (fun r => .ret (LLBC.toDataValD τ_D r, []))
  | _ => ITree.panic

def mutexWithLockSem (τ τ_Env : LLBC.Ty) (cb_sem : LLBCSharp.FnSem SpecE) :
    LLBCSharp.FnSem SpecE
  | [LLBC.DataVal.adt "Mutex" (.nat mid), hv_env] =>
    let τ_D := LLBC.eraseTyDataLLBC τ
    ITree.bind
      (SpecE.call "mutex" "acquire" [.adt "Mutex" (.nat mid)] (.data τ_D))
      (fun hv_val =>
        ITree.bind (cb_sem [LLBC.toDataValD τ_D hv_val, hv_env])
          (fun (hv_ret, backs_cb) =>
            match backs_cb with
            | back_0 :: backs_env =>
              ITree.bind (back_0 []) (fun outs_0 =>
                match outs_0 with
                | [hv_val'] =>
                  ITree.bind
                    (SpecE.call "mutex" "release"
                      [.adt "Mutex" (.nat mid), hv_val'] (.data .unit))
                    (fun _ =>
                      .ret (hv_ret,
                        if (LLBCSharp.toSymbolicTy τ_Env).hasMutBorrows then
                          LLBCSharp.IrisWP.unitBackITree :: backs_env
                        else
                          []))
                | _ => ITree.panic)
            | [] => ITree.panic))
  | _ => ITree.panic

@[reducible] def mutexNewExtern (τ : LLBC.Ty) (name : String := "mutex_new") : ExternFun SpecE :=
  { sig := mutexNewSig τ name, plDecl := mutexNewPLDecl τ name, fSem := mutexNewSem }

@[reducible] def mutexIntoInnerExtern (τ : LLBC.Ty) (name : String := "mutex_into_inner") :
    ExternFun SpecE :=
  { sig := mutexIntoInnerSig τ name, plDecl := mutexIntoInnerPLDecl τ name,
    fSem := mutexIntoInnerSem τ }

@[reducible] def mutexWithLockExtern (τ : LLBC.Ty) (rs_env : List LLBC.RegionVar)
    (τ_Env τ_R : LLBC.Ty) (cbName name : String) (cb_sem : LLBCSharp.FnSem SpecE) :
    ExternFun SpecE :=
  { sig := mutexWithLockSig τ rs_env τ_Env τ_R name
    plDecl := mutexWithLockPLDecl τ_Env τ_R cbName name
    fSem := mutexWithLockSem τ τ_Env cb_sem }

theorem mutexNewExtern_wf (τ : LLBC.Ty) (name : String := "mutex_new") :
    (mutexNewExtern τ name).WellFormed :=
  ⟨⟨rfl, rfl, rfl, by
    dsimp only [mutexNewExtern, mutexNewPLDecl, List.map]
    decide⟩, List.nodup_nil⟩

theorem mutexIntoInnerExtern_wf (τ : LLBC.Ty) (name : String := "mutex_into_inner") :
    (mutexIntoInnerExtern τ name).WellFormed :=
  ⟨⟨rfl, rfl, rfl, by
    dsimp only [mutexIntoInnerExtern, mutexIntoInnerPLDecl, List.map]
    decide⟩, List.nodup_nil⟩

theorem mutexWithLockExtern_wf (τ : LLBC.Ty) {rs_env : List LLBC.RegionVar}
    (τ_Env τ_R : LLBC.Ty) (cbName name : String) (cb_sem : LLBCSharp.FnSem SpecE)
    (h0 : 0 ∉ rs_env) (hnodup : rs_env.Nodup) :
    (mutexWithLockExtern τ rs_env τ_Env τ_R cbName name cb_sem).WellFormed :=
  ⟨⟨rfl, rfl, rfl, by
    dsimp only [mutexWithLockExtern, mutexWithLockPLDecl, List.map]
    decide⟩, List.nodup_cons.mpr ⟨h0, hnodup⟩⟩

/-! ### `mutexMagicSpecs` (`ofHoareAll` for `new`/`into_inner`, `ofAtomic syncN` for `acquire`/`release`) -/

def mutexLifeHoare {GF : BundledGFunctors} [AtomicMutexGpreS GF] :
    ∀ c : LLBCSharp.SpecCall, HoareMagicSpec GF SpecE c
  | ⟨"mutex", "new", [hv], _, .data (.adt "Mutex" .nat)⟩ =>
    { Idx := Unit
      Pre _ := iprop(True)
      Post _ (mid : Nat) := mutexModel mid hv }
  | ⟨"mutex", "into_inner", [.adt "Mutex" (.nat mid)], _, .data τ_D⟩ =>
    { Idx := LLBC.DataVal
      Pre hv := mutexModel mid hv
      Post hv r := iprop(⌜LLBC.toDataValD τ_D r = hv⌝) }
  | _ => { Idx := Empty, Pre e := e.elim, Post e _ := e.elim }

def mutexAtomicSpec {GF : BundledGFunctors} [AtomicMutexGpreS GF] :
    ∀ c : LLBCSharp.SpecCall, AtomicMagicSpec GF SpecE c
  | ⟨"mutex", "acquire", [.adt "Mutex" (.nat mid)], _, .data τ_D⟩ =>
    { Idx := LLBC.DataVal
      Pre hv := mutexModel mid hv
      Post hv r := iprop(⌜LLBC.toDataValD τ_D r = hv⌝ ∗ mutexLocked mid) }
  | ⟨"mutex", "release", [.adt "Mutex" (.nat mid), hv'], _, .data .unit⟩ =>
    AtomicMagicSpec.mkSimple (mutexLocked mid) (fun _ => mutexModel mid hv')
  | _ => { Idx := Empty, Pre e := e.elim, Post e _ := e.elim }

def mutexLifeSpecs {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [AtomicMutexGpreS GF] : MagicSpecs GF SpecE :=
  MagicSpecs.ofHoareAll mutexLifeHoare

def mutexOpSpecs {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [AtomicMutexGpreS GF] : MagicSpecs GF SpecE :=
  MagicSpecs.ofAtomic (fun _ => LLBC.Iris.syncN) mutexAtomicSpec

def mutexMagicSpecs {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [AtomicMutexGpreS GF] : MagicSpecs GF SpecE where
  run c M Ψ :=
    if c.op = "new" ∨ c.op = "into_inner" then
      mutexLifeSpecs.run c M Ψ
    else
      mutexOpSpecs.run c M Ψ
  ne c M n _ _ h := by
    split
    · exact mutexLifeSpecs.ne c M n h
    · exact mutexOpSpecs.ne c M n h
  wand_fupd c M Ψ₁ Ψ₂ := by
    split
    · exact mutexLifeSpecs.wand_fupd c M Ψ₁ Ψ₂
    · exact mutexOpSpecs.wand_fupd c M Ψ₁ Ψ₂
  fupd_absorb c M Ψ := by
    split
    · exact mutexLifeSpecs.fupd_absorb c M Ψ
    · exact mutexOpSpecs.fupd_absorb c M Ψ
  mask_mono c _ _ hsub Ψ := by
    split
    · exact mutexLifeSpecs.mask_mono c hsub Ψ
    · exact mutexOpSpecs.mask_mono c hsub Ψ

/-- Combined `MagicSpecs GF SpecE` dispatching `"atomic"` → `atomicMagicSpecs` and
    `"mutex"` → `mutexMagicSpecs`. Reusable in composite programs (`UnsafeSpawnAndScope`). -/
def atomicMutexMagicSpecs {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [AtomicMutexGpreS GF] : MagicSpecs GF SpecE :=
  MagicSpecs.ofDomains fun d =>
    if d = "atomic" then atomicMagicSpecs
    else if d = "mutex" then mutexMagicSpecs
    else MagicSpecs.empty

/-! ### Shared `Mutex<T>` Ghost-State Unpacking and `cinv` Accessor -/

private theorem shrValCells_mutex_elim {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [AtomicMutexGpreS GF] {τ : LLBC.Ty}
    (hadt : LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
      (mutexSpec τ) =
      mutexSemAdtEntry τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ))
    {γt : LLBC.ThreadId} {q : Qp} {a : PL.Addr} {u : LLBC.Val} {mid : Nat}
    (hp : LLBCSharp.IrisWP.ShrPlainValTy (.adt (mutexSpec τ)) u (.adt "Mutex" (.nat mid))) :
    LLBC.Iris.shrValCells (GF := GF) γt q a u ⊢
      ∃ (cid_lk cid_v : LLBC.CellId) (γ_sh_lk γ_sh_v γ_m : GName),
        ⌜u = LLBC.Val.adtShr (mutexSpec τ) (.nat mid)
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
                    iintro ⟨⟨%hsend, %hSemSend⟩, #Hc_lk, Ho_lk, #Hc_v, Ho_v, #Hc_m, Ho_m⟩
                    iexists cid_lk, cid_v, γ_sh_lk, γ_sh_v, γ_m
                    isplit; · ipureintro; exact ⟨rfl, hsend, hSemSend⟩
                    iframe Hc_lk Ho_lk Hc_v Ho_v Hc_m Ho_m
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
    ⌜τ.isSend = Bool.true ∧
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
    CancelableInvariant.own γ_m q ⊢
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
              CancelableInvariant.own γ_sh_v q_p) ={E \ ↑LLBC.Iris.syncN, E}=∗
          CancelableInvariant.own γ_sh_lk q_lk) := by
  have hsub_m : ↑(LLBC.Iris.libSyncN .@ mid) ⊆ E :=
    CoPset.subseteq_trans (nclose_subseteq _ _) (CoPset.subseteq_trans LLBC.Iris.libSyncN_sub_syncN hsub)
  have hdisj_pm : (↑(LLBC.Iris.pcellN .@ cid_lk) : CoPset) ## (↑(LLBC.Iris.libSyncN .@ mid) : CoPset) := by
    have hns : (↑(LLBC.Iris.pcellN : CoPset) : CoPset) ## (↑(LLBC.Iris.libSyncN : CoPset) : CoPset) :=
      LLBC.Iris.pcellN_disj_libSyncN
    intro x ⟨hxp, hxm⟩
    exact hns x ⟨nclose_subseteq _ _ x hxp, nclose_subseteq _ _ x hxm⟩
  have hsub_p : ↑(LLBC.Iris.pcellN .@ cid_lk) ⊆ E \ ↑(LLBC.Iris.libSyncN .@ mid) := fun x hx =>
    LawfulSet.mem_diff.mpr
      ⟨hsub x (LLBC.Iris.pcellN_cid_sub_syncN cid_lk x hx),
       fun hxm => hdisj_pm x ⟨hx, hxm⟩⟩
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
    iexists 0
    iframe Ho_m
    isplitl [Hcell]; · iexact Hcell
    isplitl [Hperm₀ Hgh₀ Hpark₀]
    · simp only [↓reduceIte]
      iexists v₀, hv₀, γt₀; iframe Hperm₀ Hgh₀ Hpark₀; ipureintro; exact hpl₀
    · iintro %lk' Hcell' Hbody'
      imod Hback_sync
      icases (PL.Iris.pointsToSlice_singleton a (.own 1) (.lit (.int lk'))).mpr $$ Hcell' with Hsl'
      have hlen' : ([PL.Cell.lit (PL.Lit.int lk')] : PL.PLVal).length = LLBC.Ty.int.sizeof := rfl
      imod Hclose_p $$ %([.lit (.int lk')]) %hlen' Hsl' with ⟨Hfrag', Ho_lk'⟩
      imod Hclose_m $$ [Hfrag' Hbody'] with -
      · inext
        unfold mutexSyncInv
        by_cases h0 : lk' = 0
        · subst h0
          irevert Hbody'; simp only [↓reduceIte]; iintro Hbody'
          ileft; iframe Hfrag' Hbody'
        · irevert Hbody'; simp only [h0, ↓reduceIte]; iintro ⟨%q_p, %hlk1, Hpark_p, Ho_m_p, Ho_v_p⟩
          subst hlk1
          iright; iframe Hfrag'
          iexists q_p; iframe Hpark_p Ho_m_p Ho_v_p
      imodintro
      iexact Ho_lk'
  · imod (LLBC.Iris.pcell_atomic_acc (τ := .int) hsub_p) $$ Hc_lk Ho_lk Hfrag_lk
      with ⟨%hlen, Hsl, Hclose_p⟩
    icases (PL.Iris.pointsToSlice_singleton a (.own 1) (.lit (.int 1))).mp $$ Hsl with Hcell
    imod fupd_mask_subseteq hsub_sync with Hback_sync
    imodintro
    iexists 1
    iframe Ho_m
    isplitl [Hcell]; · iexact Hcell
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
      · inext
        unfold mutexSyncInv
        by_cases h0 : lk' = 0
        · subst h0
          irevert Hbody'; simp only [↓reduceIte]; iintro Hbody'
          ileft; iframe Hfrag' Hbody'
        · irevert Hbody'; simp only [h0, ↓reduceIte]; iintro ⟨%q_p, %hlk1, Hpark_p, Ho_m_p, Ho_v_p⟩
          subst hlk1
          iright; iframe Hfrag'
          iexists q_p; iframe Hpark_p Ho_m_p Ho_v_p
      imodintro
      iexact Ho_lk'

/-! ### `ExternFnBodySound` for `mutex_new` and `mutex_into_inner` -/

private theorem llbcShrLeaves_eq_nil_of_ownPlain :
    ∀ {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : LLBC.DataVal},
      LLBCSharp.IrisWP.OwnPlainValTy τ v hv →
      LLBCSharp.IrisWP.llbcShrLeaves τ v hv = []
  | _, _, _, .bool _ => rfl
  | _, _, _, .int _ => rfl
  | _, _, _, .unit => rfl
  | _, _, _, .rawPtr _ _ _ => rfl
  | _, _, _, .unsafeCell _ => rfl
  | _, _, _, .adt _ _ => rfl
  | _, _, _, .pair h₀ h₁ => by
      simp [LLBCSharp.IrisWP.llbcShrLeaves,
        llbcShrLeaves_eq_nil_of_ownPlain h₀, llbcShrLeaves_eq_nil_of_ownPlain h₁]
  | _, _, _, .left _ _ => rfl
  | _, _, _, .right _ _ => rfl

private theorem llbcShrLeaves_eq_nil_of_hasBorrows {τ : LLBCSharp.Ty} {v : LLBC.Val}
    {hv : LLBC.DataVal} (hnb : τ.hasBorrows = Bool.false)
    (htm : LLBCSharp.IrisWP.TyMatchesLLBC τ v hv) :
    LLBCSharp.IrisWP.llbcShrLeaves τ v hv = [] :=
  llbcShrLeaves_eq_nil_of_ownPlain (tyMatchesLLBC_to_ownPlainValTy hnb htm)

private theorem llbcLoansAt_eq_nil_of_hasBorrows :
    ∀ (r : LLBC.RegionVar) {τ : LLBCSharp.Ty} {v : LLBC.Val},
      τ.hasBorrows = Bool.false →
      LLBCSharp.IrisWP.llbcLoansAt r τ v = []
  | r, .pair τ₀ τ₁, .pair v₀ v₁, hnb => by
      simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
      simp [LLBCSharp.IrisWP.llbcLoansAt,
        llbcLoansAt_eq_nil_of_hasBorrows r hnb.1, llbcLoansAt_eq_nil_of_hasBorrows r hnb.2]
  | _, .ref _ _, _, hnb => by simp [LLBCSharp.Ty.hasBorrows] at hnb
  | _, .refMut _ _, _, hnb => by simp [LLBCSharp.Ty.hasBorrows] at hnb
  | r, .bool, v, _ => by cases v <;> rfl
  | r, .int, v, _ => by cases v <;> rfl
  | r, .unit, v, _ => by cases v <;> rfl
  | r, .sum _ _, v, _ => by cases v <;> rfl
  | r, .rawPtr _, v, _ => by cases v <;> rfl
  | r, .unsafeCell _, v, _ => by cases v <;> rfl
  | r, .adt _, v, _ => by cases v <;> rfl
  | r, .pair _ _, .lit _, _ => rfl
  | r, .pair _ _, .bot _, _ => rfl
  | r, .pair _ _, .left _ _, _ => rfl
  | r, .pair _ _, .right _ _, _ => rfl
  | r, .pair _ _, .loanMut _ _, _ => rfl
  | r, .pair _ _, .loanShr _ _, _ => rfl
  | r, .pair _ _, .loc _ _, _ => rfl
  | r, .pair _ _, .ptr _, _ => rfl
  | r, .pair _ _, .borrowMut _ _, _ => rfl
  | r, .pair _ _, .borrowShr _, _ => rfl
  | r, .pair _ _, .borrowRes _, _ => rfl
  | r, .pair _ _, .rawPtr _ _, _ => rfl
  | r, .pair _ _, .unsafeCell _ _ _, _ => rfl
  | r, .pair _ _, .unsafeCellShr _ _ _, _ => rfl
  | r, .pair _ _, .adt _ _ _ _, _ => rfl
  | r, .pair _ _, .adtShr _ _ _, _ => rfl

theorem mutexNew_sound {hlc : HasLC} {st : Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [AtomicMutexGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    {τ : LLBC.Ty} {name : String}
    (hsend : τ.isSend = Bool.true) (hnb : τ.hasBorrows = Bool.false)
    (hadt_mutex : LLBC.Iris.evalAdtSpecSem (lp.adtEnv (hlc := hlc) (GF := GF)) (mutexSpec τ) =
      mutexSemAdtEntry τ (LLBC.Iris.evalTySem (lp.adtEnv (hlc := hlc) (GF := GF)) τ))
    (hfind : lp.fnEnv name = some (mutexNewExtern τ name).fSem)
    (hspec : ∀ γt c M Ψ, c.domain = "mutex" → (MSpecs γt).run c M Ψ ⊢ mutexMagicSpecs.run c M Ψ) :
    ExternFnBodySound st MSpecs lp (mutexNewExtern τ name) := by
  refine externFnBodySound_of_fSem (hlc := hlc) (st := st) (GF := GF)
    (ef := mutexNewExtern τ name) hfind ?_
  intro instGS γt E hsub i _ hfd hlen_ll hlen_hv htm hshr
  letI := instGS
  dsimp only [mutexNewExtern, mutexNewSig, LLBC.FunSig.toSymbolicStub, List.length] at hlen_ll hlen_hv
  have hlen_pls : i.arg_pls.length = 1 := by
    simpa [hfd, mutexNewExtern, mutexNewSig] using i.hlen_pls
  obtain ⟨vs_x, hvs_eq⟩ : ∃ vs_x, i.arg_pls = [vs_x] := by
    rcases x : i.arg_pls with _ | ⟨a, _ | _⟩ <;> simp_all
  obtain ⟨v_x, hv_eq⟩ : ∃ v_x, i.arg_llbcs = [v_x] := by
    rcases x : i.arg_llbcs with _ | ⟨a, _ | _⟩ <;> simp_all
  obtain ⟨hv_x, hhv_eq⟩ : ∃ hv_x, i.arg_hvs = [hv_x] := by
    rcases x : i.arg_hvs with _ | ⟨a, _ | _⟩ <;> simp_all
  rw [hv_eq, hhv_eq] at htm hshr
  dsimp only [mutexNewExtern, mutexNewSig, LLBC.FunSig.toSymbolicStub,
    List.map, LLBCSharp.toSymbolicTy, List.zip_cons_cons, List.zip_nil_left] at htm hshr
  cases htm with
  | cons htm_x _ =>
    have hnb_sym : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false :=
      (hasBorrows_toSymbolicTy τ).trans hnb
    dsimp only at htm_x hshr
    have hplain_x : LLBC.OwnPlainValTyLLBC τ v_x hv_x := tyMatchesLLBC_to_ownPlainValTyLLBC hnb htm_x
    have hshr_nil : i.shrArgs = [] := by
      have hleaves := llbcShrLeaves_eq_nil_of_hasBorrows hnb_sym htm_x
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hshr
      rcases hx : i.shrArgs with _ | ⟨_, _⟩
      · rfl
      · rw [hx, hleaves] at hshr; cases hshr
    rw [hvs_eq, hv_eq, hshr_nil]
    dsimp only [List.zip, List.zipWith]
    iintro _ _ ⟨⟨_, Hown_x⟩, _⟩ _ Hwp
      %calleeEnv %paramBlocks %localBlocks' %retBlock ⟨%hpb, %hlb, %hlu⟩
    rcases paramBlocks with _ | ⟨b_x, _ | _⟩ <;> try cases hpb
    have hnil_lb : localBlocks' = [] := List.eq_nil_of_length_eq_zero hlb
    subst hnil_lb
    simp only [List.append_nil, List.zipWith, List.map]
    iintro Hret_sz Hret_sl Hown
    have hx : calleeEnv "x" = some b_x := by
      simpa [mutexNewExtern, mutexNewPLDecl, PL.Iris.lookupVarBlock] using hlu "x"
    have hret : calleeEnv "ret" = some retBlock := by
      simpa [mutexNewExtern, mutexNewPLDecl, PL.Iris.lookupVarBlock] using hlu "ret"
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
    rw [hhv_eq]
    dsimp only [mutexNewExtern, mutexNewSem]
    erw [LeanDev.ITree.Iris.wpWith_bind_eq]
    erw [MagicSpecs.wpWith_specE_call]
    iintro Hwp
    have hdom : (SpecCall.mk "mutex" "new" [hv_x] none (.data (.adt "Mutex" .nat))).domain =
        "mutex" := rfl
    ihave Hspec := hspec γt _ E
      (fun r : Nat => wpWith (MSpecs γt) E i.Φ_panic (.ret (.adt "Mutex" (.nat r), [])) i.Ψ_itree)
      hdom $$ Hwp
    irevert Hspec
    dsimp only [mutexMagicSpecs, mutexLifeSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare]
    erw [show mutexLifeHoare ⟨"mutex", "new", [hv_x], none, .data (.adt "Mutex" .nat)⟩ =
        { Idx := Unit, Pre := fun _ => iprop(True), Post := fun _ (mid : Nat) => mutexModel mid hv_x } from rfl]
    simp only [_root_.true_or, ↓reduceIte]
    iintro Hspec
    irevert Hown
    simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
    iintro Hown
    icases Hown with ⟨Hbx_sz, Hbx_sl, _⟩
    iapply LLBC.Iris.lwp_of_wp
    dsimp only [mutexNewExtern, mutexNewPLDecl]
    iapply (wp_callWrap_twp (lbs := [b_x]) (retBlock := retBlock) (retSz := (mutexSpec τ).sizeof))
    dsimp only [PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
      PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
    rw [hx, hret]
    dsimp only
    iapply PL.Iris.twp_seq
    rw [← show (PL.Iris.EctxItem.storeR (.val (.val [.ptr ⟨retBlock, 0⟩]))).fillItem
        ((PL.Iris.Expr.val (.val [.lit (.int 0)])).splat
          ((PL.Iris.Expr.val (.val [.ptr ⟨b_x, 0⟩])).load τ.sizeof)) =
        (PL.Iris.Expr.val (.val [.ptr ⟨retBlock, 0⟩])).store
          ((PL.Iris.Expr.val (.val [.lit (.int 0)])).splat
            ((PL.Iris.Expr.val (.val [.ptr ⟨b_x, 0⟩])).load τ.sizeof)) from rfl]
    iapply (PL.Iris.twp_bind_fillItem (.storeR (.val (.val [.ptr ⟨retBlock, 0⟩]))))
    rw [← show (PL.Iris.EctxItem.splatR [.lit (.int 0)]).fillItem
        ((PL.Iris.Expr.val (.val [.ptr ⟨b_x, 0⟩])).load τ.sizeof) =
        (PL.Iris.Expr.val (.val [.lit (.int 0)])).splat
          ((PL.Iris.Expr.val (.val [.ptr ⟨b_x, 0⟩])).load τ.sizeof) from rfl]
    iapply (PL.Iris.twp_bind_fillItem (.splatR [.lit (.int 0)]))
    iapply (PL.Iris.twp_load hlen_x hne_x) $$ Hbx_sl
    iintro Hbx_sl
    dsimp only [PL.Iris.EctxItem.fillItem]
    iapply PL.Iris.twp_splat
    dsimp only [PL.Iris.EctxItem.fillItem, List.singleton_append]
    iapply (PL.Iris.twp_store hne_rep hlen_ret_eq) $$ Hret_sl
    iintro Hret_sl
    iapply PL.Iris.twp_val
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
    iapply (PL.Iris.wp_callWrap_ret (localBlocks := [b_x]) (retBlock := retBlock)
        (retSz := (mutexSpec τ).sizeof) (v_ret := .lit (.int 0) :: vs_x)
        [(b_x, vs_x)] rfl hlen_ret_vs)
      $$ [Hbx_sz Hbx_sl] Hret_sz Hret_sl
    · simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
      iframe Hbx_sz Hbx_sl
    iapply _root_.Iris.BI.later_intro
    imodintro
    let v_ret_llbc : LLBC.Val :=
      .adt (mutexSpec τ) (.nat mid) (.prod (.nat cid_lk) (.nat cid_v)) (.lit (.int 0) :: vs_x)
    have hplain_ret : LLBC.OwnPlainValTyLLBC (.adt (mutexSpec τ)) v_ret_llbc (.adt "Mutex" (.nat mid)) :=
      .adt (s := mutexSpec τ) (mv := .nat mid) (.nat mid) hlen_ret_vs
    have htm_ret : LLBCSharp.IrisWP.TyMatchesLLBC
        (LLBCSharp.toSymbolicTy (.adt (mutexSpec τ))) v_ret_llbc (.adt "Mutex" (.nat mid)) :=
      .plain rfl (LLBCSharp.IrisWP.OwnPlainValTy.to_llbc.mpr hplain_ret)
    have hll_ret : v_ret_llbc.isLLBC = Bool.true := hplain_ret.to_ownPlainValLLBC.isLLBC
    have hol_ret : v_ret_llbc.hasOuterLoan = Bool.false := hplain_ret.to_ownPlainValLLBC.hasOuterLoan_false
    have hsz_ret : v_ret_llbc.sizeof = (LLBCSharp.Ty.adt (mutexSpec τ)).sizeof := hplain_ret.sizeof_eq
    have hmut_x : (LLBCSharp.toSymbolicTy τ).hasMutBorrows = Bool.false :=
      hasMutBorrows_false_of_hasBorrows_false hnb_sym
    unfold funSpecPost
    rw [hfd]
    dsimp only [mutexNewExtern, mutexNewSig, LLBC.FunSig.toSymbolicStub,
      LLBCSharp.toSymbolicTy, LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows,
      List.any, List.map, List.length]
    simp only [hmut_x, Bool.or_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      List.zip, List.zipWith]
    iexists v_ret_llbc, (.adt "Mutex" (.nat mid)), [], []
    isplit
    · ipureintro
      exact ⟨hlen_ret_vs, hll_ret, hol_ret, hsz_ret, htm_ret, rfl, .nil⟩
    isplitl [Hc_x Hown_x Hauth_lk Hpark_lk Hfrag_lk Hauth_v Hpark_v Hfrag_v Hgh_m Hpark_m]
    · iunfold LLBC.Iris.ownVal
      iunfold LLBC.Iris.HasValConcretizes
      isplit; · ipureintro; exact ⟨rfl, hlen_ret_vs⟩
      dsimp only [v_ret_llbc]
      iunfold LLBC.Iris.ownValCellsNoAddr
      have hadt_gs : LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
          (mutexSpec τ) =
          mutexSemAdtEntry τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ) :=
        hadt_mutex
      rw [hadt_gs]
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
    isplitl []; · simp only [LLBCSharp.IrisWP.rawShrTokBag, List.map]; ipureintro; trivial
    isplitl [HΨ]; · imodintro; iexact HΨ
    · istop; exact _root_.Iris.BI.Affine.affine.trans BI.BigSepL.bigSepL_nil.mpr

theorem mutexIntoInner_sound {hlc : HasLC} {st : Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [AtomicMutexGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    {τ : LLBC.Ty} {name : String}
    (hnb : τ.hasBorrows = Bool.false)
    (hadt_mutex : LLBC.Iris.evalAdtSpecSem (lp.adtEnv (hlc := hlc) (GF := GF)) (mutexSpec τ) =
      mutexSemAdtEntry τ (LLBC.Iris.evalTySem (lp.adtEnv (hlc := hlc) (GF := GF)) τ))
    (hfind : lp.fnEnv name = some (mutexIntoInnerExtern τ name).fSem)
    (hspec : ∀ γt c M Ψ, c.domain = "mutex" → (MSpecs γt).run c M Ψ ⊢ mutexMagicSpecs.run c M Ψ) :
    ExternFnBodySound st MSpecs lp (mutexIntoInnerExtern τ name) := by
  refine externFnBodySound_of_fSem (hlc := hlc) (st := st) (GF := GF)
    (ef := mutexIntoInnerExtern τ name) hfind ?_
  intro instGS γt E hsub i _ hfd hlen_ll hlen_hv htm hshr
  letI := instGS
  dsimp only [mutexIntoInnerExtern, mutexIntoInnerSig, LLBC.FunSig.toSymbolicStub, List.length]
    at hlen_ll hlen_hv
  have hlen_pls : i.arg_pls.length = 1 := by
    simpa [hfd, mutexIntoInnerExtern, mutexIntoInnerSig] using i.hlen_pls
  obtain ⟨vs_m, hvs_eq⟩ : ∃ vs_m, i.arg_pls = [vs_m] := by
    rcases x : i.arg_pls with _ | ⟨a, _ | _⟩ <;> simp_all
  obtain ⟨v_m, hv_eq⟩ : ∃ v_m, i.arg_llbcs = [v_m] := by
    rcases x : i.arg_llbcs with _ | ⟨a, _ | _⟩ <;> simp_all
  obtain ⟨hv_m, hhv_eq⟩ : ∃ hv_m, i.arg_hvs = [hv_m] := by
    rcases x : i.arg_hvs with _ | ⟨a, _ | _⟩ <;> simp_all
  rw [hv_eq, hhv_eq] at htm hshr
  dsimp only [mutexIntoInnerExtern, mutexIntoInnerSig, LLBC.FunSig.toSymbolicStub,
    List.map, LLBCSharp.toSymbolicTy, List.zip_cons_cons, List.zip_nil_left] at htm hshr
  cases htm with
  | cons htm_m _ =>
    dsimp only at htm_m hshr
    have hplain_m := tyMatchesLLBC_to_ownPlainValTyLLBC (τ := .adt (mutexSpec τ)) rfl htm_m
    cases hplain_m with
    | @adt _ mv ownAux vs' hmv hlen =>
        cases hmv with
        | nat mid =>
          have hshr_nil : i.shrArgs = [] := by
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
              LLBCSharp.IrisWP.llbcShrLeaves] at hshr
            rcases hx : i.shrArgs with _ | ⟨_, _⟩
            · rfl
            · rw [hx] at hshr; cases hshr
          rw [hvs_eq, hv_eq, hshr_nil]
          dsimp only [List.zip, List.zipWith]
          iintro _ _ ⟨⟨_, Hown_m⟩, _⟩ _ Hwp
            %calleeEnv %paramBlocks %localBlocks' %retBlock ⟨%hpb, %hlb, %hlu⟩
          rcases paramBlocks with _ | ⟨b_m, _ | _⟩ <;> try cases hpb
          have hnil_lb : localBlocks' = [] := List.eq_nil_of_length_eq_zero hlb
          subst hnil_lb
          simp only [List.append_nil, List.zipWith, List.map]
          iintro Hret_sz Hret_sl Hown
          have hm : calleeEnv "m" = some b_m := by
            simpa [mutexIntoInnerExtern, mutexIntoInnerPLDecl, PL.Iris.lookupVarBlock] using hlu "m"
          have hret : calleeEnv "ret" = some retBlock := by
            simpa [mutexIntoInnerExtern, mutexIntoInnerPLDecl, PL.Iris.lookupVarBlock] using hlu "ret"
          irevert Hown_m
          unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
          have hadt_gs : LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
              (mutexSpec τ) =
              mutexSemAdtEntry τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ) :=
            hadt_mutex
          rw [hadt_gs]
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
                rw [hhv_eq]
                dsimp only [mutexIntoInnerExtern, mutexIntoInnerSem]
                erw [LeanDev.ITree.Iris.wpWith_bind_eq]
                erw [MagicSpecs.wpWith_specE_call]
                iintro Hwp
                let τ_D := LLBC.eraseTyDataLLBC τ
                have hdom : (SpecCall.mk "mutex" "into_inner"
                    [.adt "Mutex" (.nat mid)] none (.data τ_D)).domain = "mutex" := rfl
                ihave Hspec := hspec γt _ E
                  (fun r : LLBC.eraseDataTy τ_D =>
                    wpWith (MSpecs γt) E i.Φ_panic (.ret (LLBC.toDataValD τ_D r, [])) i.Ψ_itree)
                  hdom $$ Hwp
                irevert Hspec
                dsimp only [mutexMagicSpecs, mutexLifeSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare]
                erw [show mutexLifeHoare ⟨"mutex", "into_inner", [.adt "Mutex" (.nat mid)], none, .data τ_D⟩ =
                    { Idx := LLBC.DataVal, Pre := fun hv => mutexModel mid hv,
                      Post := fun hv r => iprop(⌜LLBC.toDataValD τ_D r = hv⌝) } from rfl]
                simp only [_root_.or_true, ↓reduceIte]
                iintro Hspec
                irevert Hown
                simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
                iintro Hown
                icases Hown with ⟨Hbm_sz, Hbm_sl, _⟩
                icases (BIBase.BiEntails.of_eq
                    (PL.Iris.pointsToSlice_cons ⟨b_m, 0⟩ (.own 1) (.lit (.int 0)) vs_v)).mp $$ Hbm_sl
                  with ⟨Hcell_lk, Hsl_v⟩
                iapply LLBC.Iris.lwp_of_wp
                dsimp only [mutexIntoInnerExtern, mutexIntoInnerPLDecl]
                iapply (wp_callWrap_twp (lbs := [b_m]) (retBlock := retBlock) (retSz := τ.sizeof))
                dsimp only [PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
                  PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
                rw [hm, hret]
                dsimp only
                iapply PL.Iris.twp_seq
                rw [← show (PL.Iris.EctxItem.storeR (.val (.val [.ptr ⟨retBlock, 0⟩]))).fillItem
                    ((PL.Iris.Expr.proj (.val (.val [.ptr ⟨b_m, 0⟩])) 1).load τ.sizeof) =
                    (PL.Iris.Expr.val (.val [.ptr ⟨retBlock, 0⟩])).store
                      ((PL.Iris.Expr.proj (.val (.val [.ptr ⟨b_m, 0⟩])) 1).load τ.sizeof) from rfl]
                iapply (PL.Iris.twp_bind_fillItem (.storeR (.val (.val [.ptr ⟨retBlock, 0⟩]))))
                rw [← show (PL.Iris.EctxItem.load τ.sizeof).fillItem
                    (PL.Iris.Expr.proj (.val (.val [.ptr ⟨b_m, 0⟩])) 1) =
                    (PL.Iris.Expr.proj (.val (.val [.ptr ⟨b_m, 0⟩])) 1).load τ.sizeof from rfl]
                iapply (PL.Iris.twp_bind_fillItem (.load τ.sizeof))
                iapply PL.Iris.twp_proj
                dsimp only [PL.Iris.EctxItem.fillItem]
                iapply (PL.Iris.twp_load hlen_v hne_v) $$ Hsl_v
                iintro Hsl_v
                iapply (PL.Iris.twp_store hne_rep hlen_rep_eq) $$ Hret_sl
                iintro Hret_sl
                iapply PL.Iris.twp_val
                iapply _root_.Iris.fupd_wp
                imod Hspec with ⟨%hv_log, Hmod, Hpost⟩
                icases mutexGhost_agree $$ Hgh_m Hmod with %heq_hv
                injection heq_hv with heq_hv'
                subst heq_hv'
                obtain ⟨r_raw, hr_eq⟩ := ownPlainValTyLLBC_exists_raw hplain_v
                imod Hpost $$ %r_raw %hr_eq with Hwp_ret
                irevert Hwp_ret
                rw [LeanDev.ITree.Iris.wpWith_ret]
                iintro HΨ
                imod HΨ
                ihave Hbm_sl' : ⟨b_m, 0⟩ ↦slice{.own 1} (.lit (.int 0) :: vs_v) $$ [Hcell_lk Hsl_v]
                · rw [PL.Iris.pointsToSlice_cons]; iframe Hcell_lk Hsl_v
                iapply (PL.Iris.wp_callWrap_ret (localBlocks := [b_m]) (retBlock := retBlock)
                    (retSz := τ.sizeof) (v_ret := vs_v) [(b_m, .lit (.int 0) :: vs_v)] rfl hlen_v)
                  $$ [Hbm_sz Hbm_sl'] Hret_sz Hret_sl
                · simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
                  iframe Hbm_sz Hbm_sl'
                iapply _root_.Iris.BI.later_intro
                imodintro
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
                  llbcShrLeaves_eq_nil_of_ownPlain hplain_sym
                unfold funSpecPost
                rw [hfd]
                dsimp only [mutexIntoInnerExtern, mutexIntoInnerSig, LLBC.FunSig.toSymbolicStub,
                  LLBCSharp.toSymbolicTy, LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows,
                  List.any, List.map, List.length]
                simp only [hmut_ret, Bool.or_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
                  List.zip, List.zipWith]
                iexists v_v, hv_v, [], []
                isplit
                · ipureintro
                  exact ⟨hlen_v_sym, hll_ret, hol_ret, hsz_ret, htm_ret,
                    rfl, (hleaves_ret ▸ List.Forall₂.nil)⟩
                isplitl [Hown_T]
                · iapply (LLBC.Iris.evalTySem_own_iff_ownVal hplain_v).mp $$ Hown_T
                isplitl []; · simp only [LLBCSharp.IrisWP.rawShrTokBag, List.map]; ipureintro; trivial
                isplitl [HΨ]; · imodintro; rw [hr_eq]; iexact HΨ
                · istop; exact _root_.Iris.BI.Affine.affine.trans BI.BigSepL.bigSepL_nil.mpr
              | _ => dsimp only [mutexSemAdtEntry]; iintro ⟨_, _, H⟩; iexfalso; iexact H
            | _ => dsimp only [mutexSemAdtEntry]; iintro ⟨_, _, H⟩; iexfalso; iexact H
          | _ => dsimp only [mutexSemAdtEntry]; iintro ⟨_, _, H⟩; iexfalso; iexact H

/-! ### Spin-Loop Helper and `ExternFnBodySound` for `mutex_with_lock_<cb>` -/

private theorem wp_mutex_spin_loop {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [AtomicMutexGpreS GF]
    {τ : LLBC.Ty} (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {b_m b_cas : PL.BlockId} {a : PL.Addr} {cid_lk cid_v : LLBC.CellId}
    {mid γ_sh_lk γ_sh_v γ_m : GName} {q : Qp}
    (Φ_after : LLBC.eraseDataTy (LLBC.eraseTyDataLLBC τ) → IProp GF) :
    let loopBody : PL.Iris.Expr :=
      .seq
        (.store (.val (.val [.ptr ⟨b_cas, 0⟩]))
          (.cas (.load (.val (.val [.ptr ⟨b_m, 0⟩])) 1)
            (.val (.val [.lit (.int 0)])) (.val (.val [.lit (.int 1)]))))
        (.ite (.load (.val (.val [.ptr ⟨b_cas, 0⟩])) 1)
          (.val (.eff (.brk 0))) (.val (.eff (.cont 0))));
    ⊢@{IProp GF}
      CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_lk) γ_sh_lk
        (LLBC.Iris.P_pcell a .int cid_lk γ_sh_lk) -∗
      CancelableInvariant.cinv (LLBC.Iris.libSyncN .@ mid) γ_m
        (mutexSyncInv τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
          cid_lk cid_v mid γ_m γ_sh_v) -∗
      (⟨b_m, 0⟩ ↦cell .ptr a) -∗
      (∃ c_cas : PL.Cell, ⟨b_cas, 0⟩ ↦cell c_cas) -∗
      CancelableInvariant.own γ_sh_lk q -∗
      CancelableInvariant.own γ_sh_v q -∗
      CancelableInvariant.own γ_m q -∗
      (|={E \ ↑LLBC.Iris.syncN, ∅}=>
        ∃ hv_log : LLBC.DataVal,
          mutexModel mid hv_log ∗
          (∀ r : LLBC.eraseDataTy (LLBC.eraseTyDataLLBC τ),
            (⌜LLBC.toDataValD (LLBC.eraseTyDataLLBC τ) r = hv_log⌝ ∗ mutexLocked mid)
              ={∅, E \ ↑LLBC.Iris.syncN}=∗ |={E}=> Φ_after r)) -∗
      WP (PL.Iris.Expr.loop loopBody loopBody) @ st; E {{ w,
        ∃ (r : LLBC.eraseDataTy (LLBC.eraseTyDataLLBC τ)) (v : LLBC.Val) (hv : LLBC.DataVal)
          (γt_src : LLBC.ThreadId),
          ⌜w = .val [.lit .unit] ∧ LLBC.OwnPlainValTyLLBC τ v hv ∧
            LLBC.toDataValD (LLBC.eraseTyDataLLBC τ) r = hv⌝ ∗
          (⟨b_m, 0⟩ ↦cell .ptr a) ∗
          (⟨b_cas, 0⟩ ↦cell PL.Cell.true) ∗
          CancelableInvariant.own γ_sh_lk q ∗
          CancelableInvariant.own γ_sh_v q.half ∗
          CancelableInvariant.own γ_m q.half ∗
          mutexPark mid (1 : Qp).half q.half ∗
          unsafeCellPermSem (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
            γt_src cid_v v ∗
          Φ_after r }} := by
  intro loopBody
  iintro #Hc_lk #Hc_m Hbm_c Hbcas_c Ho_lk Ho_v Ho_m Hau
  iloeb as IH
  icases Hbcas_c with ⟨%c_cas, Hbcas_c⟩
  rw [← show (PL.Iris.EctxItem.loop loopBody).fillItem loopBody =
      PL.Iris.Expr.loop loopBody loopBody from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.loop loopBody))
  dsimp only [loopBody]
  iapply PL.Iris.wp_seq
  rw [← show (PL.Iris.EctxItem.storeR (.val (.val [.ptr ⟨b_cas, 0⟩]))).fillItem
      (PL.Iris.Expr.cas ((PL.Iris.Expr.val (.val [.ptr ⟨b_m, 0⟩])).load 1)
        (.val (.val [.lit (.int 0)])) (.val (.val [.lit (.int 1)]))) =
      (PL.Iris.Expr.val (.val [.ptr ⟨b_cas, 0⟩])).store
        (PL.Iris.Expr.cas ((PL.Iris.Expr.val (.val [.ptr ⟨b_m, 0⟩])).load 1)
          (.val (.val [.lit (.int 0)])) (.val (.val [.lit (.int 1)]))) from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.storeR (.val (.val [.ptr ⟨b_cas, 0⟩]))))
  rw [← show (PL.Iris.EctxItem.casPtrCtx (.val (.val [.lit (.int 0)])) (.val (.val [.lit (.int 1)]))).fillItem
      ((PL.Iris.Expr.val (.val [.ptr ⟨b_m, 0⟩])).load 1) =
      PL.Iris.Expr.cas ((PL.Iris.Expr.val (.val [.ptr ⟨b_m, 0⟩])).load 1)
        (.val (.val [.lit (.int 0)])) (.val (.val [.lit (.int 1)])) from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.casPtrCtx _ _))
  iapply PL.Iris.wp_load_cell $$ Hbm_c
  iintro !> Hbm_c
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply _root_.Iris.wp_atomic
  imod (mutex_cinvs_lk_acc (τ := τ) hsub) $$ Hc_lk Ho_lk Hc_m Ho_m
    with ⟨%lk_val, Ho_m, Hcell_lk, Hbody, Hclose_lk⟩
  by_cases hlk : lk_val = 0
  · subst hlk
    simp only [↓reduceIte]
    icases Hbody with ⟨%v, %hv, %γt_src, %hplain, Hperm_v, Hgh_m, %q_i, Hpark_m⟩
    imod Hau with ⟨%hv_log, Hmod, Hcommit⟩
    icases mutexGhost_agree $$ Hgh_m Hmod with %heq_hv
    injection heq_hv with heq_hv'
    subst heq_hv'
    ihave Hgh_full : mutexGhost (GF := GF) mid 1 (some hv) $$ [Hgh_m Hmod]
    · have hcomb := mutexGhost_combine (GF := GF) (mid := mid)
        (q₁ := (1 : Qp).half) (q₂ := (1 : Qp).half) (st := some hv)
      rw [Qp.half_add_half] at hcomb
      iapply hcomb; iframe Hgh_m Hmod
    imod (mutexGhost_update none) $$ Hgh_full with Hlocked
    imod (mutexPark_update (q_old := q_i) (q_new := q.half)) $$ Hpark_m
      with ⟨Hpark_inv, Hpark_keep⟩
    icases (Fractional.fractional (Φ := fun p => CancelableInvariant.own (GF := GF) γ_sh_v p)
        q.half q.half).mp $$ [Ho_v] with ⟨Ho_v_inv, Ho_v_keep⟩
    · rw [Qp.half_add_half]; iexact Ho_v
    icases (Fractional.fractional (Φ := fun p => CancelableInvariant.own (GF := GF) γ_m p)
        q.half q.half).mp $$ [Ho_m] with ⟨Ho_m_inv, Ho_m_keep⟩
    · rw [Qp.half_add_half]; iexact Ho_m
    imodintro
    iapply (PL.Iris.wp_cas_eq (s := st) (E := ∅) (addr := a)
      (c := .lit (.int 0)) (c_exp := .lit (.int 0)) (c_des := .lit (.int 1)) rfl) $$ Hcell_lk
    iintro !> Hcell_lk'
    obtain ⟨r_raw, hr_eq⟩ := ownPlainValTyLLBC_exists_raw hplain
    imod Hcommit $$ %r_raw [Hlocked] with HΦ
    · isplit; · ipureintro; exact hr_eq
      · iexact Hlocked
    imod Hclose_lk $$ %1 Hcell_lk' [Hpark_inv Ho_m_inv Ho_v_inv]
      with Ho_lk'
    · have hne1 : ¬ ((1 : Int) = 0) := by decide
      simp only [hne1, ↓reduceIte]
      iexists q.half
      isplit; · ipureintro; trivial
      iframe Hpark_inv Ho_m_inv Ho_v_inv
    imod HΦ
    imodintro
    iapply PL.Iris.wp_store_cell $$ Hbcas_c
    iintro !> Hbcas_c
    iintro !>
    rw [← show (PL.Iris.EctxItem.ite (.val (.eff (.brk 0))) (.val (.eff (.cont 0)))).fillItem
        ((PL.Iris.Expr.val (.val [.ptr ⟨b_cas, 0⟩])).load 1) =
        PL.Iris.Expr.ite ((PL.Iris.Expr.val (.val [.ptr ⟨b_cas, 0⟩])).load 1)
          (.val (.eff (.brk 0))) (.val (.eff (.cont 0))) from rfl]
    iapply (PL.Iris.wp_bind_fillItem (.ite (.val (.eff (.brk 0))) (.val (.eff (.cont 0)))))
    iapply PL.Iris.wp_load_cell $$ Hbcas_c
    iintro !> Hbcas_c
    dsimp only [PL.Iris.EctxItem.fillItem]
    iapply PL.Iris.wp_ite_true (n := 1) (by omega)
    iintro !>
    iapply PL.Iris.wp_val
    iapply PL.Iris.wp_loop_brk_zero
    iintro !>
    iexists r_raw, v, hv, γt_src
    isplit; · ipureintro; exact ⟨rfl, hplain, hr_eq⟩
    iframe Hbm_c Hbcas_c Ho_lk' Ho_v_keep Ho_m_keep Hpark_keep Hperm_v HΦ
  · have hne_cell : PL.Cell.lit (.int lk_val) ≠ PL.Cell.lit (.int 0) := by
      intro h; injection h with hl; exact hlk (by injection hl)
    iapply (_root_.Iris.fupd_mask_intro LawfulSet.empty_subset)
    iintro Hmask
    iapply (PL.Iris.wp_cas_ne (s := st) (E := ∅) (addr := a)
      (c := .lit (.int lk_val)) (c_exp := .lit (.int 0)) (c_des := .lit (.int 1)) hne_cell)
      $$ Hcell_lk
    iintro !> Hcell_lk'
    imod Hmask
    imod Hclose_lk $$ %lk_val Hcell_lk' [Hbody] with Ho_lk'
    · simp only [hlk, ↓reduceIte]
      iexact Hbody
    imodintro
    iapply PL.Iris.wp_store_cell $$ Hbcas_c
    iintro !> Hbcas_c
    iintro !>
    rw [← show (PL.Iris.EctxItem.ite (.val (.eff (.brk 0))) (.val (.eff (.cont 0)))).fillItem
        ((PL.Iris.Expr.val (.val [.ptr ⟨b_cas, 0⟩])).load 1) =
        PL.Iris.Expr.ite ((PL.Iris.Expr.val (.val [.ptr ⟨b_cas, 0⟩])).load 1)
          (.val (.eff (.brk 0))) (.val (.eff (.cont 0))) from rfl]
    iapply (PL.Iris.wp_bind_fillItem (.ite (.val (.eff (.brk 0))) (.val (.eff (.cont 0)))))
    iapply PL.Iris.wp_load_cell $$ Hbcas_c
    iintro !> Hbcas_c
    dsimp only [PL.Iris.EctxItem.fillItem]
    iapply PL.Iris.wp_ite_false
    iintro !>
    iapply PL.Iris.wp_val
    iapply PL.Iris.wp_loop_cont_zero
    iintro !>
    iapply IH $$ Hbm_c [Hbcas_c] Ho_lk' Ho_v Ho_m Hau
    · iexists PL.Cell.false; iexact Hbcas_c

private theorem tyMatchesLLBC_sizeof_eq :
    ∀ {τ : LLBCSharp.Ty} {v_llbc : LLBC.Val} {hv : LLBC.DataVal},
      LLBCSharp.IrisWP.TyMatchesLLBC τ v_llbc hv → v_llbc.sizeof = τ.sizeof
  | _, _, _, .plain _ hp =>
      (LLBCSharp.IrisWP.OwnPlainValTy.to_llbc.mp hp).sizeof_eq.trans
        (LLBCSharp.IrisWP.sizeof_toLLBCTy _)
  | _, _, _, .pair h₀ h₁ => by
      simp [LLBC.Val.sizeof, LLBCSharp.Ty.sizeof,
        tyMatchesLLBC_sizeof_eq h₀, tyMatchesLLBC_sizeof_eq h₁]
  | _, _, _, .mut _ _ => rfl
  | _, _, _, .shr _ => rfl

private theorem shrTokAt_eq_nil_of_shrTokMatch {ρ : LLBCSharp.RegionVar} :
    ∀ {xs : List (LLBCSharp.RegionVar × LLBC.Loan × LLBCSharp.IrisWP.PosFrac × LLBC.Val)}
      {ls : List (LLBCSharp.RegionVar × LLBC.Loan × LLBCSharp.Ty × LLBC.DataVal)},
      LLBCSharp.IrisWP.ShrTokMatch xs ls →
      (∀ l ∈ ls, l.1 ≠ ρ) →
      LLBCSharp.IrisWP.shrTokAt ρ xs = []
  | [], [], _, _ => rfl
  | x :: xs, l :: ls, .cons h1 hrest, hne => by
      dsimp only [LLBCSharp.IrisWP.shrTokAt, List.filter]
      have hl : l.1 ≠ ρ := hne l (.head ls)
      have hbeq : (x.1 == ρ) = false := by
        rw [h1.1]; exact beq_false_of_ne hl
      rw [hbeq]
      exact shrTokAt_eq_nil_of_shrTokMatch hrest (fun l' hl' => hne l' (.tail l hl'))

private theorem shrTokAt_cons_ne {ρ₀ ρ : LLBCSharp.RegionVar} (hne : ρ₀ ≠ ρ)
    (x : LLBC.Loan × LLBCSharp.IrisWP.PosFrac × LLBC.Val)
    (xs : List (LLBCSharp.RegionVar × LLBC.Loan × LLBCSharp.IrisWP.PosFrac × LLBC.Val)) :
    LLBCSharp.IrisWP.shrTokAt ρ ((ρ₀, x) :: xs) = LLBCSharp.IrisWP.shrTokAt ρ xs := by
  dsimp only [LLBCSharp.IrisWP.shrTokAt, List.filter]
  rw [beq_false_of_ne hne]

private theorem llbcLoansAt_refMut_ne {ρ ρ' : LLBC.RegionVar} (hne : ρ' ≠ ρ)
    {τ : LLBCSharp.Ty}
    {ℓ : LLBC.Loan} {v : LLBC.Val} :
    LLBCSharp.IrisWP.llbcLoansAt ρ (.refMut ρ' τ) (.borrowMut ℓ v) = [] := by
  dsimp only [LLBCSharp.IrisWP.llbcLoansAt]
  rw [beq_false_of_ne hne]
  simp only [Bool.false_eq_true, ↓reduceIte]

private theorem rawShrTokBag_cons {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (γt : LLBC.ThreadId) (ℓ : LLBC.Loan) (q : LLBCSharp.IrisWP.ShrFrac) (u : LLBC.Val)
    (xs : List (LLBC.Loan × LLBCSharp.IrisWP.ShrFrac × LLBC.Val)) :
    LLBCSharp.IrisWP.rawShrTokBag (GF := GF) γt ((ℓ, q, u) :: xs) =
      iprop(LLBCSharp.IrisWP.rawShrTok γt ℓ q u ∗ LLBCSharp.IrisWP.rawShrTokBag γt xs) := rfl

theorem mutexWithLock_sound {hlc : HasLC} {st : Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [AtomicMutexGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    {τ : LLBC.Ty} {rs_env : List LLBC.RegionVar} {τ_Env τ_R : LLBC.Ty}
    {cbName name : String} {cb_sem : LLBCSharp.FnSem SpecE}
    (hnb : τ.hasBorrows = Bool.false)
    (hret_nb : τ_R.hasBorrows = Bool.false)
    (h0_notin : 0 ∉ rs_env)
    (hrs_wf : rs_env = [] ∨ (LLBCSharp.toSymbolicTy τ_Env).hasMutBorrows = Bool.true)
    (henv_no0 : ∀ v hv,
      LLBCSharp.IrisWP.llbcLoansAt 0 (LLBCSharp.toSymbolicTy τ_Env) v = [] ∧
      ∀ l ∈ LLBCSharp.IrisWP.llbcShrLeaves (LLBCSharp.toSymbolicTy τ_Env) v hv, l.1 ≠ 0)
    {cb_locals : List (LLBCSharp.Var × LLBCSharp.Ty)} {cb_retVar : LLBCSharp.Var}
    {cb_body : LLBCSharp.Stmt}
    (hcb_fd : lp.toSymbolicProg.find? (·.name == cbName) =
      some { (mutexCallbackSig τ rs_env τ_Env τ_R cbName).toSymbolicStub with
        locals := cb_locals, retVar := cb_retVar, body := cb_body })
    (hcb_sem : lp.fnEnv cbName = some cb_sem)
    (hadt_mutex : LLBC.Iris.evalAdtSpecSem (lp.adtEnv (hlc := hlc) (GF := GF)) (mutexSpec τ) =
      mutexSemAdtEntry τ (LLBC.Iris.evalTySem (lp.adtEnv (hlc := hlc) (GF := GF)) τ))
    (hfind : lp.fnEnv name = some (mutexWithLockExtern τ rs_env τ_Env τ_R cbName name cb_sem).fSem)
    (hspec : ∀ γt c M Ψ, c.domain = "mutex" → (MSpecs γt).run c M Ψ ⊢ mutexMagicSpecs.run c M Ψ) :
    ExternFnBodySound st MSpecs lp (mutexWithLockExtern τ rs_env τ_Env τ_R cbName name cb_sem) := by
  refine externFnBodySound_of_fSem (hlc := hlc) (st := st) (GF := GF)
    (ef := mutexWithLockExtern τ rs_env τ_Env τ_R cbName name cb_sem) hfind ?_
  intro instGS γt E hsub i _ hfd hlen_ll hlen_hv htm hshr
  letI := instGS
  dsimp only [mutexWithLockExtern, mutexWithLockSig, LLBC.FunSig.toSymbolicStub, List.length]
    at hlen_ll hlen_hv
  have hlen_pls : i.arg_pls.length = 2 := by
    simpa [hfd, mutexWithLockExtern, mutexWithLockSig] using i.hlen_pls
  obtain ⟨vs_m, vs_env, hvs_eq⟩ : ∃ vs_m vs_env, i.arg_pls = [vs_m, vs_env] := by
    rcases x : i.arg_pls with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp_all
  obtain ⟨v_m, v_env, hv_eq⟩ : ∃ v_m v_env, i.arg_llbcs = [v_m, v_env] := by
    rcases x : i.arg_llbcs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp_all
  obtain ⟨hv_m, hv_env, hhv_eq⟩ : ∃ hv_m hv_env, i.arg_hvs = [hv_m, hv_env] := by
    rcases x : i.arg_hvs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp_all
  rw [hv_eq, hhv_eq] at htm hshr
  dsimp only [mutexWithLockExtern, mutexWithLockSig, LLBC.FunSig.toSymbolicStub,
    List.map, LLBCSharp.toSymbolicTy, List.zip_cons_cons, List.zip_nil_left] at htm hshr
  cases htm with
  | cons htm_m htm_rest =>
    cases htm_rest with
    | cons htm_env _ =>
      cases htm_m with
      | plain hnb_bad _ => cases hnb_bad
      | @shr _ _ ℓ_m _ hnb_m =>
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
          LLBCSharp.IrisWP.llbcShrLeaves] at hshr
        rcases hx : i.shrArgs with _ | ⟨s_m, shr_env⟩
        · rw [hx] at hshr; cases hshr
        · rw [hx] at hshr
          cases hshr with
          | cons hs_m hshr_env =>
          rcases s_m with ⟨ρ_s, ℓ_s, F, u_m⟩
          dsimp only at hs_m
          rcases hs_m with ⟨hρ_eq, hℓ_eq, hown_m_shr, hsz_m⟩
          subst hρ_eq; subst ℓ_s
          have hmv_m := hown_m_shr.inv_adt
          rcases hmv_m with ⟨mv_m, shrAux_m, rfl, heq_hv_m, hmv_ty_m⟩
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
            rw [rawShrTokBag_cons]
            iintro ⟨Hshr_m, Hshr_env⟩
            icases (shrArg_mutex_elim hadt_mutex hown_m_shr) $$ Hown_m Hshr_m with
              ⟨%a, %cid_lk, %cid_v, %γ_sh_lk, %γ_sh_v, %γ_m, %q,
                ⟨%hvs_m, %hu_m_eq, _, %hSemSend⟩,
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
              intro h; rw [h] at hlen_env
              simp only [List.length_nil] at hlen_env
              have hpos := τ_Env.sizeof_pos; omega
            have hne_rep_r : List.replicate τ_R.sizeof PL.Cell.bot ≠ [] := by
              intro h; have h1 := τ_R.sizeof_pos
              have h2 := congrArg List.length h; simp at h2; omega
            let τ_D := LLBC.eraseTyDataLLBC τ
            let Φ_after : LLBC.eraseDataTy τ_D → IProp GF := fun hv_val =>
              LeanDev.ITree.Iris.wpWith (MSpecs γt) E i.Φ_panic
                (ITree.bind (cb_sem [LLBC.toDataValD τ_D hv_val, hv_env])
                  (fun (hv_ret, backs_cb) =>
                    match backs_cb with
                    | back_0 :: backs_env =>
                      ITree.bind (back_0 []) (fun outs_0 =>
                        match outs_0 with
                        | [hv_val'] =>
                          ITree.bind
                            (SpecE.call "mutex" "release"
                              [.adt "Mutex" (.nat mid), hv_val'] (.data .unit))
                            (fun _ =>
                              .ret (hv_ret,
                                if (LLBCSharp.toSymbolicTy τ_Env).hasMutBorrows then
                                  LLBCSharp.IrisWP.unitBackITree :: backs_env
                                else
                                  []))
                        | _ => ITree.panic)
                    | [] => ITree.panic))
                i.Ψ_itree
            irevert Hwp
            rw [hhv_eq]
            dsimp only [mutexWithLockExtern, mutexWithLockSem]
            erw [LeanDev.ITree.Iris.wpWith_bind_eq]
            erw [MagicSpecs.wpWith_specE_call]
            iintro Hwp
            have hdom_acq : (SpecCall.mk "mutex" "acquire"
                [.adt "Mutex" (.nat mid)] none (.data τ_D)).domain = "mutex" := rfl
            ihave Hspec_acq := hspec γt _ E Φ_after hdom_acq $$ Hwp
            irevert Hspec_acq
            dsimp only [mutexMagicSpecs, mutexOpSpecs, MagicSpecs.ofAtomic]
            erw [show mutexAtomicSpec ⟨"mutex", "acquire", [.adt "Mutex" (.nat mid)], none, .data τ_D⟩ =
                { Idx := LLBC.DataVal, Pre := fun hv => mutexModel mid hv,
                  Post := fun hv r => iprop(⌜LLBC.toDataValD τ_D r = hv⌝ ∗ mutexLocked mid) } from rfl]
            have hne_acq : ¬ (("acquire" : String) = "new" ∨ "acquire" = "into_inner") := by decide
            simp only [hne_acq, ↓reduceIte]
            iintro Hspec_acq
            unfold LLBC.Iris.LWP
            iintro Hth
            iapply _root_.Iris.fupd_wp
            imod Hspec_acq with Hau_acq
            imodintro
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
            ihave Hloop := wp_mutex_spin_loop (τ := τ) (st := st) (E := E) hsub Φ_after
              $$ Hcinv_lk Hcinv_m Hbm_c [Hbcas_c] Hown_lk Hown_v Hown_m Hau_acq
            · iexists PL.Cell.bot; iexact Hbcas_c
            iapply _root_.Iris.wp_wand $$ Hloop
            iintro %w_loop ⟨%r_raw, %v_v, %hv_v, %γt_src, ⟨%hw_loop, %hplain_v, %hr_eq⟩,
              Hbm_c, Hbcas_c, Hown_lk, Hown_v_keep, Hown_m_keep, Hpark_keep, Hperm_v, Hwp_cb⟩
            subst hw_loop
            iintro !>
            iapply PL.Iris.wp_seq
            rw [← show (PL.Iris.EctxItem.storeR (.val (.val [.ptr ⟨b_vref, 0⟩]))).fillItem
                (PL.Iris.Expr.proj (PL.Iris.Expr.proj ((PL.Iris.Expr.val (.val [.ptr ⟨b_m, 0⟩])).load 1) 1) 0) =
                (PL.Iris.Expr.val (.val [.ptr ⟨b_vref, 0⟩])).store
                  (PL.Iris.Expr.proj (PL.Iris.Expr.proj ((PL.Iris.Expr.val (.val [.ptr ⟨b_m, 0⟩])).load 1) 1) 0) from rfl]
            iapply (PL.Iris.wp_bind_fillItem (.storeR (.val (.val [.ptr ⟨b_vref, 0⟩]))))
            rw [← show (PL.Iris.EctxItem.proj 0).fillItem
                (PL.Iris.Expr.proj ((PL.Iris.Expr.val (.val [.ptr ⟨b_m, 0⟩])).load 1) 1) =
                PL.Iris.Expr.proj (PL.Iris.Expr.proj ((PL.Iris.Expr.val (.val [.ptr ⟨b_m, 0⟩])).load 1) 1) 0 from rfl]
            iapply (PL.Iris.wp_bind_fillItem (.proj 0))
            rw [← show (PL.Iris.EctxItem.proj 1).fillItem
                ((PL.Iris.Expr.val (.val [.ptr ⟨b_m, 0⟩])).load 1) =
                PL.Iris.Expr.proj ((PL.Iris.Expr.val (.val [.ptr ⟨b_m, 0⟩])).load 1) 1 from rfl]
            iapply (PL.Iris.wp_bind_fillItem (.proj 1))
            iapply PL.Iris.wp_load_cell $$ Hbm_c
            iintro !> Hbm_c
            dsimp only [PL.Iris.EctxItem.fillItem]
            iapply PL.Iris.wp_proj
            iintro !>
            iapply PL.Iris.wp_proj
            iintro !>
            rw [show (a.shift 1).shift 0 = a.shift 1 from rfl]
            iapply PL.Iris.wp_store_cell $$ Hbvref_c
            iintro !> Hbvref_c
            iintro !>
            iapply PL.Iris.wp_seq
            rw [← show (PL.Iris.EctxItem.storeR (.val (.val [.ptr ⟨retBlock, 0⟩]))).fillItem
                (PL.Iris.Expr.call cbName
                  [(PL.Iris.Expr.val (.val [.ptr ⟨b_vref, 0⟩])).load 1,
                    (PL.Iris.Expr.val (.val [.ptr ⟨b_env, 0⟩])).load τ_Env.sizeof]) =
                (PL.Iris.Expr.val (.val [.ptr ⟨retBlock, 0⟩])).store
                  (PL.Iris.Expr.call cbName
                    [(PL.Iris.Expr.val (.val [.ptr ⟨b_vref, 0⟩])).load 1,
                      (PL.Iris.Expr.val (.val [.ptr ⟨b_env, 0⟩])).load τ_Env.sizeof]) from rfl]
            iapply (PL.Iris.wp_bind_fillItem (.storeR (.val (.val [.ptr ⟨retBlock, 0⟩]))))
            rw [show [(PL.Iris.Expr.val (.val [.ptr ⟨b_vref, 0⟩])).load 1,
                  (PL.Iris.Expr.val (.val [.ptr ⟨b_env, 0⟩])).load τ_Env.sizeof] =
                PL.Iris.EctxItem.valExprs [] ++
                  [(PL.Iris.Expr.val (.val [.ptr ⟨b_vref, 0⟩])).load 1,
                    (PL.Iris.Expr.val (.val [.ptr ⟨b_env, 0⟩])).load τ_Env.sizeof] from rfl]
            iapply wp_call_eval_args
            dsimp only [LLBCSharp.IrisWP.CallArgsWP]
            iapply PL.Iris.wp_load_cell $$ Hbvref_c
            iintro !> Hbvref_c
            iexists [.ptr (a.shift 1)]
            isplit; · ipureintro; rfl
            iapply (PL.Iris.wp_load hlen_env hne_env) $$ Hbenv_sl
            iintro !> Hbenv_sl
            iexists vs_env
            isplit; · ipureintro; rfl
            dsimp only [List.nil_append, List.cons_append]
            have hsub_pv : ↑(LLBC.Iris.pcellN .@ cid_v) ⊆ E :=
              CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN cid_v) hsub
            unfold unsafeCellPermSem
            icases Hperm_v with ⟨%vs_v, Hfrag_v, Hown_T_src⟩
            ihave Hown_T : (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ).own
                γt v_v vs_v $$ [Hown_T_src]
            · iapply hSemSend hv_v v_v vs_v γt_src γt hplain_v $$ Hown_T_src
            iapply _root_.Iris.fupd_wp
            imod (LLBC.Iris.pcell_checkout (q := q.half) hsub_pv) $$ Hcinv_v Hown_v_keep Hfrag_v
              with ⟨%hlen_v_chk, Hsl_v, Hfrag_none, Hpark_v_keep, Hown_v_half⟩
            imod (LLBC.Iris.loanAddrTok_alloc (a.shift 1)) with ⟨%ℓ_v, #Haddr_v⟩
            imodintro
            -- Note: `Hown_T` has `vs_v`, while `Hsl_v` has `vs_v_chk`. Wait: `pcell_checkout` needs `pcellFrag cid_v (some vs_v)`, so `vs_v_chk = vs_v`!
            -- Wait: let's check `pcell_checkout`'s return list: it quantifies nothing new; it returns `(a_v ↦slice vs_v)` directly!
            let idx_cb : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := SpecE) lp.toSymbolicProg :=
              { fnName := cbName
                fd := { (mutexCallbackSig τ rs_env τ_Env τ_R cbName).toSymbolicStub with
                  locals := cb_locals, retVar := cb_retVar, body := cb_body }
                hfd := hcb_fd
                arg_pls := [[.ptr (a.shift 1)], vs_env]
                arg_llbcs := [.borrowMut ℓ_v v_v, v_env]
                arg_hvs := [hv_v, hv_env]
                shrArgs := shr_env
                hlen_pls := rfl
                Φ_panic := i.Φ_panic
                Ψ_itree := fun (hv_ret, backs_cb) =>
                  LeanDev.ITree.Iris.wpWith (MSpecs γt) E i.Φ_panic
                    (match backs_cb with
                    | back_0 :: backs_env =>
                      ITree.bind (back_0 []) (fun outs_0 =>
                        match outs_0 with
                        | [hv_val'] =>
                          ITree.bind
                            (SpecE.call "mutex" "release"
                              [.adt "Mutex" (.nat mid), hv_val'] (.data .unit))
                            (fun _ =>
                              .ret (hv_ret,
                                if (LLBCSharp.toSymbolicTy τ_Env).hasMutBorrows then
                                  LLBCSharp.IrisWP.unitBackITree :: backs_env
                                else
                                  []))
                        | _ => ITree.panic)
                    | [] => ITree.panic)
                    i.Ψ_itree }
            ihave HProg := HAll $$ %γt %E []
            · ipureintro; exact hsub
            iunfold LLBCSharp.IrisWP.ProgFnSpecs at HProg
            iunfold LLBC.Iris.LAllFnSpecs at HProg
            iunfold LLBC.Iris.LWP at HProg
            ihave Hcb_call := HProg $$ %idx_cb [Hown_T Hsl_v Hc_env Hno_env Hshr_env Hwp_cb] Hth
            · unfold LLBCSharp.IrisWP.funSpecPre
              iexists cb_sem
              have hnb_sym : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false :=
                (hasBorrows_toSymbolicTy τ).trans hnb
              have hplain_sym_v := (@LLBCSharp.IrisWP.OwnPlainValTy.to_llbc
                (LLBCSharp.toSymbolicTy τ) v_v hv_v).mpr (by rwa [toLLBCTy_toSymbolicTy τ])
              have hleaves_v : LLBCSharp.IrisWP.llbcShrLeaves
                  (.refMut 0 (LLBCSharp.toSymbolicTy τ)) (.borrowMut ℓ_v v_v) hv_v = [] := rfl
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
                  List.flatMap_cons, List.flatMap_nil, List.append_nil, hleaves_v, List.nil_append]
                exact hshr_env
              isplit
              · ipureintro
                exact ⟨hcb_sem, rfl, rfl, htm_cb, hshr_cb⟩
              isplitl [Hown_T Hsl_v Hc_env Hno_env]
              · dsimp only [idx_cb, List.zip, List.zipWith]
                iapply BI.BigSepL.bigSepL_cons.mpr
                isplitl [Hown_T Hsl_v]
                · isplit
                  · ipureintro; simp [LLBC.Val.isLLBC, hplain_v.to_ownPlainValLLBC.isLLBC]
                  · iunfold LLBC.Iris.ownVal
                    iunfold LLBC.Iris.HasValConcretizes
                    isplitl []
                    · iexists (a.shift 1)
                      isplit
                      · iexact Haddr_v
                      · ipureintro; rfl
                    iunfold LLBC.Iris.ownValCellsNoAddr
                    iexists (a.shift 1)
                    isplit
                    · iexact Haddr_v
                    iapply (LLBC.Iris.ownValCells_iff_ownVal hplain_v.to_ownPlainValLLBC.hasOuterLoan_false).mpr
                    iexists vs_v; iframe Hsl_v
                    iapply (LLBC.Iris.evalTySem_own_iff_ownVal hplain_v).mp $$ Hown_T
                · iapply BI.BigSepL.bigSepL_cons.mpr
                  isplitl [Hc_env Hno_env]
                  · isplit; · ipureintro; exact hll_env
                    · iunfold LLBC.Iris.ownVal; iframe Hc_env Hno_env
                  · iapply BI.BigSepL.bigSepL_nil.mpr; itrivial
              isplitl [Hshr_env]
              · dsimp only [idx_cb]; iexact Hshr_env
              · iintro !>
                irevert Hwp_cb
                dsimp only [Φ_after, idx_cb]
                rw [hr_eq]
                erw [LeanDev.ITree.Iris.wpWith_bind_eq]
                iintro Hwp_cb
                iexact Hwp_cb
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
                irevert Hpost_cb
                dsimp only [LLBCSharp.IrisWP.funSpecPost]
                iintro Hbad; iexfalso; iexact Hbad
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
              rcases backHVs with _ | ⟨back_0, backs_env⟩
              · simp at hlen_b
              irevert Hfupd_tup Hconc_list
              rw [hcb_mut]
              simp only [↓reduceIte, LLBC.FunSig.toSymbolicStub, List.zip_cons_cons]
              iintro Hfupd_tup Hconc_list
              icases BI.BigSepL.bigSepL_cons.mp $$ Hconc_list with ⟨Hconc_0, Hconc_env⟩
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
                cases hsm_ret
                rfl
              subst hshrRets_nil
              have henv_0 := henv_no0 v_env hv_env
              have hcb_in_loans0 :
                  (([( "val", LLBCSharp.Ty.refMut 0 (LLBCSharp.toSymbolicTy τ)),
                      ("env", LLBCSharp.toSymbolicTy τ_Env)].zip [.borrowMut ℓ_v v_v, v_env]).flatMap
                    fun q => LLBCSharp.IrisWP.llbcLoansAt 0 q.1.2 q.2) = [(ℓ_v, LLBCSharp.toSymbolicTy τ)] := by
                simp only [List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons, List.flatMap_nil,
                  List.append_nil, LLBCSharp.IrisWP.llbcLoansAt, beq_self_eq_true, ↓reduceIte, henv_0.1]
              have hcb_shr0 : LLBCSharp.IrisWP.shrTokAt 0 shr_env = [] :=
                shrTokAt_eq_nil_of_shrTokMatch hshr_env henv_0.2
              have hshr_nil0 : LLBCSharp.IrisWP.shrTokAt (0 : LLBC.RegionVar) ([] : List _) = [] := rfl
              irevert Hconc_0_b
              dsimp only [List.map, LLBCSharp.toSymbolicTy]
              rw [hret_loans0 0, hcb_in_loans0, hshr_nil0, hcb_shr0]
              iintro Hconc_0_b
              iapply _root_.Iris.fupd_wp
              imod Hfupd_tup
              irevert Hfupd_tup
              erw [LeanDev.ITree.Iris.wpWith_bind_eq]
              iintro Hwp_back0
              imod Hconc_0_b $$ %(@List.nil LLBC.DataVal) %i.Φ_panic
                %(fun outs_0 => LeanDev.ITree.Iris.wpWith (MSpecs γt) E i.Φ_panic
                  (match outs_0 with
                  | [hv_val'] =>
                    ITree.bind
                      (SpecE.call "mutex" "release"
                        [.adt "Mutex" (.nat mid), hv_val'] (.data .unit))
                      (fun _ =>
                        .ret (hv_ret,
                          if (LLBCSharp.toSymbolicTy τ_Env).hasMutBorrows then
                            LLBCSharp.IrisWP.unitBackITree :: backs_env
                          else
                            []))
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
                isplitl []
                · iexact Haddr_v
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
              erw [LeanDev.ITree.Iris.wpWith_bind_eq]
              erw [MagicSpecs.wpWith_specE_call]
              iintro Hwp_rel
              have hdom_rel : (SpecCall.mk "mutex" "release"
                  [.adt "Mutex" (.nat mid), hv_val'] none (.data .unit)).domain = "mutex" := rfl
              ihave Hspec_rel := hspec γt _ E
                (fun _ : Unit => LeanDev.ITree.Iris.wpWith (MSpecs γt) E i.Φ_panic
                  (.ret (hv_ret,
                    if (LLBCSharp.toSymbolicTy τ_Env).hasMutBorrows then
                      LLBCSharp.IrisWP.unitBackITree :: backs_env
                    else
                      []))
                  i.Ψ_itree)
                hdom_rel $$ Hwp_rel
              irevert Hspec_rel
              dsimp only [mutexMagicSpecs, mutexOpSpecs, MagicSpecs.ofAtomic]
              erw [show mutexAtomicSpec ⟨"mutex", "release", [.adt "Mutex" (.nat mid), hv_val'], none, .data .unit⟩ =
                  AtomicMagicSpec.mkSimple (mutexLocked mid) (fun _ => mutexModel mid hv_val') from rfl]
              have hne_rel : ¬ (("release" : String) = "new" ∨ "release" = "into_inner") := by decide
              simp only [hne_rel, ↓reduceIte]
              iintro Hspec_rel
              imod Hspec_rel with Hau_rel
              imodintro
              dsimp only [PL.Iris.EctxItem.fillItem]
              have hlen_ret_eq : (List.replicate τ_R.sizeof PL.Cell.bot).length = vs_ret.length := by
                rw [List.length_replicate, hlen_ret, sizeof_toSymbolicTy τ_R]
              iapply (PL.Iris.wp_store hne_rep_r hlen_ret_eq.symm) $$ Hret_sl
              iintro !> Hret_sl
              iintro !>
              iapply PL.Iris.wp_seq
              rw [← show (PL.Iris.EctxItem.atomicStorePtrCtx (.val (.val [.lit (.int 0)]))).fillItem
                  ((PL.Iris.Expr.val (.val [.ptr ⟨b_m, 0⟩])).load 1) =
                  PL.Iris.Expr.atomicStore ((PL.Iris.Expr.val (.val [.ptr ⟨b_m, 0⟩])).load 1)
                    (.val (.val [.lit (.int 0)])) from rfl]
              iapply (PL.Iris.wp_bind_fillItem (.atomicStorePtrCtx _))
              iapply PL.Iris.wp_load_cell $$ Hbm_c
              iintro !> Hbm_c
              dsimp only [PL.Iris.EctxItem.fillItem]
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
                ihave Ho_m_full : CancelableInvariant.own (GF := GF) γ_m q $$ [Ho_m_inv Hown_m_keep]
                · conv => rhs; rw [← Qp.half_add_half q]
                  iapply (Fractional.fractional (Φ := fun p => CancelableInvariant.own (GF := GF) γ_m p)
                    q.half q.half).mpr
                  iframe Ho_m_inv Hown_m_keep
                ihave Ho_v_full : CancelableInvariant.own (GF := GF) γ_sh_v q $$ [Hown_v' Ho_v_inv]
                · conv => rhs; rw [← Qp.half_add_half q]
                  iapply (Fractional.fractional (Φ := fun p => CancelableInvariant.own (GF := GF) γ_sh_v p)
                    q.half q.half).mpr
                  iframe Hown_v' Ho_v_inv
                imod Hau_rel with ⟨%_, Hlocked_au, Hcommit_rel⟩
                irevert Hlocked_au
                dsimp only [AtomicMagicSpec.mkSimple, mutexLocked]
                iintro Hlocked_au
                imod (mutexGhost_update (some hv_val')) $$ Hlocked_au with Hmod_full
                icases mutexGhost_split $$ Hmod_full with ⟨Hmod_inv, Hmod_au⟩
                imodintro
                iapply (PL.Iris.wp_atomic_store (s := st) (E := ∅) (addr := a)
                  (old_c := .lit (.int 1)) (c := .lit (.int 0))) $$ Hcell_lk
                iintro !> Hcell_lk'
                imod Hcommit_rel $$ %() [Hmod_au] with HΦ_rel
                · iexact Hmod_au
                imod Hclose_lk $$ %0 Hcell_lk' [Hfrag_v' Hown_out_ty Hmod_inv Hpark_full]
                  with Hown_lk'
                · simp only [↓reduceIte]
                  iexists v_out, hv_val', γt
                  isplit; · ipureintro; exact hplain_out
                  isplitl [Hfrag_v' Hown_out_ty]
                  · iunfold unsafeCellPermSem; iexists vs_out; iframe Hfrag_v' Hown_out_ty
                  iframe Hmod_inv
                  iexists q.half; iexact Hpark_full
                imod HΦ_rel
                imodintro
                iintro !>
                iapply PL.Iris.wp_val
                iapply (PL.Iris.wp_callWrap_ret (localBlocks := [b_m, b_env, b_cas, b_vref])
                    (retBlock := retBlock) (retSz := τ_R.sizeof) (v_ret := vs_ret)
                    [(b_m, [.ptr a]), (b_env, vs_env), (b_cas, [PL.Cell.true]), (b_vref, [.ptr (a.shift 1)])]
                    rfl (hlen_ret.trans (sizeof_toSymbolicTy τ_R)))
                  $$ [Hbm_sz Hbm_c Hbenv_sz Hbenv_sl Hbcas_sz Hbcas_c Hbvref_sz Hbvref_c]
                    Hret_sz Hret_sl
                · simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
                  isplitl [Hbm_sz]; · iexact Hbm_sz
                  isplitl [Hbm_c]; · iapply (PL.Iris.pointsToSlice_singleton ⟨b_m, 0⟩ (.own 1) (.ptr a)).mpr; iexact Hbm_c
                  isplitl [Hbenv_sz]; · iexact Hbenv_sz
                  isplitl [Hbenv_sl]; · iexact Hbenv_sl
                  isplitl [Hbcas_sz]; · iexact Hbcas_sz
                  isplitl [Hbcas_c]; · iapply (PL.Iris.pointsToSlice_singleton ⟨b_cas, 0⟩ (.own 1) PL.Cell.true).mpr; iexact Hbcas_c
                  isplitl [Hbvref_sz]; · iexact Hbvref_sz
                  isplitl [Hbvref_c]; · iapply (PL.Iris.pointsToSlice_singleton ⟨b_vref, 0⟩ (.own 1) (.ptr (a.shift 1))).mpr; iexact Hbvref_c
                  · ipureintro; trivial
                iapply _root_.Iris.BI.later_intro
                ihave Hshr_m_back := Hrepack $$ Hown_lk' Ho_v_full Ho_m_full
                irevert HΦ_rel
                rw [LeanDev.ITree.Iris.wpWith_ret]
                iintro HΦ_rel
                let u_m_out : LLBC.Val :=
                  .adtShr (mutexSpec τ) (.nat mid)
                    (.prod (.nat cid_lk) (.prod (.nat cid_v) (.prod (.nat γ_sh_lk) (.prod (.nat γ_sh_v) (.nat γ_m)))))
                have hmut_wl : (mutexWithLockSig τ rs_env τ_Env τ_R name).toSymbolicStub.hasMutSignature =
                    (LLBCSharp.toSymbolicTy τ_Env).hasMutBorrows := by
                  dsimp only [mutexWithLockSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
                    List.map, List.any, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows]
                  rw [hasMutBorrows_false_of_hasBorrows_false hret_nb_sym]
                  simp only [Bool.false_or, Bool.or_false]
                have hloans_0_wl :
                    ([(("m", LLBCSharp.Ty.ref 0 (.adt (mutexSpec τ))), LLBC.Val.borrowShr ℓ_m),
                      (("env", LLBCSharp.toSymbolicTy τ_Env), v_env)].flatMap
                      fun q => LLBCSharp.IrisWP.llbcLoansAt 0 q.1.2 q.2) = [] := by
                  simp only [List.flatMap_cons, List.flatMap_nil,
                    List.append_nil, LLBCSharp.IrisWP.llbcLoansAt, henv_0.1]
                have hshr_0_wl : LLBCSharp.IrisWP.shrTokAt 0 ((0, ℓ_m, F, u_m_out) :: shr_env) =
                    [(ℓ_m, F.toShrFrac, u_m_out)] := by
                  dsimp only [LLBCSharp.IrisWP.shrTokAt, List.filter]
                  simp only [beq_self_eq_true, List.map_cons]
                  exact (List.cons.injEq _ _ _ _).mpr ⟨rfl, hcb_shr0⟩
                iframe Hth
                dsimp only
                rw [hfd]
                dsimp only [mutexWithLockExtern]
                rw [hmut_wl]
                dsimp only [mutexWithLockSig, LLBC.FunSig.toSymbolicStub,
                  LLBCSharp.toSymbolicTy, List.length]
                iexists v_ret_llbc, hv_ret,
                  (if (LLBCSharp.toSymbolicTy τ_Env).hasMutBorrows then
                    LLBCSharp.IrisWP.unitBackITree :: backs_env
                  else
                    []),
                  []
                have hlen_ret_sym : vs_ret.length = (LLBCSharp.toSymbolicTy τ_R).sizeof := hlen_ret
                isplit
                · ipureintro
                  refine ⟨hlen_ret_sym, hll_ret, hol_ret, hsz_ret, htm_ret, ?_, hsm_ret⟩
                  cases hmb : (LLBCSharp.toSymbolicTy τ_Env).hasMutBorrows
                  · rfl
                  · simp only [List.length_cons, ↓reduceIte] at hlen_b ⊢; omega
                isplitl [Hown_ret]; · iexact Hown_ret
                isplitl [Hraw_ret]; · dsimp only [List.map]; iexact Hraw_ret
                isplitl [HΦ_rel]
                · irevert HΦ_rel
                  cases hmb' : (LLBCSharp.toSymbolicTy τ_Env).hasMutBorrows <;>
                    simp only [↓reduceIte, Bool.false_eq_true] <;>
                    iintro HΦ_rel <;> iexact HΦ_rel
                have hshr_wl_nil : LLBCSharp.IrisWP.shrTokAt (0 : LLBC.RegionVar) ([] : List _) = [] := rfl
                rw [hv_eq, hx]
                dsimp only [List.map, LLBCSharp.toSymbolicTy]
                by_cases hmb : (LLBCSharp.toSymbolicTy τ_Env).hasMutBorrows = Bool.true
                · simp only [hmb, ↓reduceIte, List.zip_cons_cons]
                  iapply BI.BigSepL.bigSepL_cons.mpr
                  isplitl [Hshr_m_back]
                  · simp only [List.zip_nil_left, Bool.not_false]
                    rw [hret_loans0 0, hloans_0_wl, hshr_wl_nil, hshr_0_wl]
                    iapply (concreteAbsInterpG_shr_trivial (MSpecs γt) [(ℓ_m, F.toShrFrac, u_m_out)])
                    iunfold LLBCSharp.IrisWP.rawShrTokBag
                    isplitl [Hshr_m_back]; · iexact Hshr_m_back
                    · iunfold LLBCSharp.IrisWP.rawShrTokBag; ipureintro; trivial
                  · iapply (BI.BigSepL.bigSepL_mono (l := rs_env.zip backs_env) fun {k p} hget => ?_) $$ Hconc_env
                    have hp_mem : p ∈ rs_env.zip backs_env := List.mem_of_getElem? hget
                    have hp1_in : p.1 ∈ rs_env := (List.of_mem_zip hp_mem).1
                    have hp1_ne0 : p.1 ≠ 0 := fun heq => h0_notin (heq ▸ hp1_in)
                    have hcb_loans_p :
                        ([(("val", LLBCSharp.Ty.refMut 0 (LLBCSharp.toSymbolicTy τ)), LLBC.Val.borrowMut ℓ_v v_v),
                          (("env", LLBCSharp.toSymbolicTy τ_Env), v_env)].flatMap
                          fun q => LLBCSharp.IrisWP.llbcLoansAt p.1 q.1.2 q.2) =
                        LLBCSharp.IrisWP.llbcLoansAt p.1 (LLBCSharp.toSymbolicTy τ_Env) v_env := by
                      simp only [List.flatMap_cons, List.flatMap_nil,
                        List.append_nil, llbcLoansAt_refMut_ne hp1_ne0.symm, List.nil_append]
                    have hwl_loans_p :
                        ([(("m", LLBCSharp.Ty.ref 0 (.adt (mutexSpec τ))), LLBC.Val.borrowShr ℓ_m),
                          (("env", LLBCSharp.toSymbolicTy τ_Env), v_env)].flatMap
                          fun q => LLBCSharp.IrisWP.llbcLoansAt p.1 q.1.2 q.2) =
                        LLBCSharp.IrisWP.llbcLoansAt p.1 (LLBCSharp.toSymbolicTy τ_Env) v_env := by
                      simp only [List.flatMap_cons, List.flatMap_nil,
                        List.append_nil, LLBCSharp.IrisWP.llbcLoansAt, List.nil_append]
                    iintro Hc_p
                    simp only [List.zip_nil_left, Bool.not_false]
                    rw [hret_loans0 p.1, hwl_loans_p, shrTokAt_cons_ne (Ne.symm hp1_ne0)]
                    irevert Hc_p
                    rw [hcb_loans_p]
                    iintro Hc_p; iexact Hc_p
                · have hmb_false : (LLBCSharp.toSymbolicTy τ_Env).hasMutBorrows = Bool.false :=
                    Bool.eq_false_iff.mpr hmb
                  have hrs_nil : rs_env = [] := by
                    rcases hrs_wf with h | h
                    · exact h
                    · rw [hmb_false] at h; cases h
                  subst hrs_nil
                  simp only [hmb_false, Bool.false_eq_true, ↓reduceIte, List.map, List.zip_cons_cons,
                    List.zip_nil_left]
                  iapply BI.BigSepL.bigSepL_singleton.mpr
                  dsimp only [Prod.fst, Prod.snd]
                  simp only [Bool.not_false]
                  rw [hret_loans0 0, hloans_0_wl, hshr_wl_nil, hshr_0_wl]
                  iapply (concreteAbsInterpG_shr_trivial (MSpecs γt) [(ℓ_m, F.toShrFrac, u_m_out)])
                  iunfold LLBCSharp.IrisWP.rawShrTokBag
                  isplitl [Hshr_m_back]; · iexact Hshr_m_back
                  · iunfold LLBCSharp.IrisWP.rawShrTokBag; ipureintro; trivial

end MutexExterns

/-! ## Section 5: Safe `LLBC` Clients, Client Invariants, and End-to-End `PL` Adequacy -/

section ClientsAndAdequacy

/-! ### Part 1: Safe `AtomicI32` Client + `userN ⊥ syncN` Invariant + `atomic_main_adequate` -/

def A1_AM : TypedVar := Var.of "a1" (.adt atomicI32Spec)
def R1_AM : TypedVar := Var.of "r1" (.ref 0 (.adt atomicI32Spec))
def V1_AM : TypedVar := Var.of "v1" .int
def U_AM : TypedVar := Var.of "u" .unit
def OK1_AM : TypedVar := Var.of "ok1" .bool
def OK2_AM : TypedVar := Var.of "ok2" .bool
def V2_AM : TypedVar := Var.of "v2" .int
def A2_AM : TypedVar := Var.of "a2" (.adt atomicI32Spec)
def V3_AM : TypedVar := Var.of "v3" .int
def C_AM : TypedVar := Var.of "c" .bool
def RET_AM : TypedVar := Var.of "ret" .unit

def atomicMainDecl : LLBC.FunDecl :=
  { name := "atomic_main"
    regions := []
    params := []
    locals := [A1_AM.decl, R1_AM.decl, V1_AM.decl, U_AM.decl,
               OK1_AM.decl, OK2_AM.decl, V2_AM.decl, A2_AM.decl, V3_AM.decl, C_AM.decl]
    retVar := RET_AM
    retTy := .unit
    body := seq [
      call A1_AM "atomic_new" [i 10],
      R1_AM.assign_to (A1_AM.borrowed Shr),
      call V1_AM "atomic_load" [R1_AM.moved],
      C_AM.assign_to (V1_AM.copied.eq (i 10)),
      assert_ C_AM.copied,
      R1_AM.assign_to (A1_AM.borrowed Shr),
      call U_AM "atomic_store" [R1_AM.moved, i 42],
      R1_AM.assign_to (A1_AM.borrowed Shr),
      call OK1_AM "atomic_cas" [R1_AM.moved, i 42, i 99],
      assert_ OK1_AM.copied,
      R1_AM.assign_to (A1_AM.borrowed Shr),
      call OK2_AM "atomic_cas" [R1_AM.moved, i 42, i 0],
      C_AM.assign_to (not OK2_AM.copied),
      assert_ C_AM.copied,
      R1_AM.assign_to (A1_AM.borrowed Shr),
      call V2_AM "atomic_load" [R1_AM.moved],
      C_AM.assign_to (V2_AM.copied.eq (i 99)),
      assert_ C_AM.copied,
      call A2_AM "atomic_new" [i 7],
      call V3_AM "atomic_into_inner" [A2_AM.moved],
      C_AM.assign_to (V3_AM.copied.eq (i 7)),
      assert_ C_AM.copied,
      RET_AM.assign_to u,
      ret
    ] }

def atomicSymProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg [atomicMainDecl] ++ atomicExternFuns.map (fun ef => ef.sig.toSymbolicStub)

#compile_llbc (eff := SpecE)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("atomic_new", LLBCSharp.wrapFnToSem atomicNewSig.toSymbolicStub atomicNewFn),
      ("atomic_into_inner", LLBCSharp.wrapFnToSem atomicIntoInnerSig.toSymbolicStub atomicIntoInnerFn),
      ("atomic_load", LLBCSharp.wrapFnToSem atomicLoadSig.toSymbolicStub atomicLoadFn),
      ("atomic_store", LLBCSharp.wrapFnToSem atomicStoreSig.toSymbolicStub atomicStoreFn),
      ("atomic_cas", LLBCSharp.wrapFnToSem atomicCasSig.toSymbolicStub atomicCasFn) ]
    fun _ => none)
  atomicSymProg (LLBCSharp.toSymbolicFunDecl atomicMainDecl)

noncomputable def atomicLinkedProg : LinkedProg SpecE :=
  { externFuns := atomicExternFuns
    safeFuns := [atomicMainDecl]
    safeFnEnv := LLBCSharp.buildFnEnv
      [ ("atomic_main", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl atomicMainDecl) atomic_main) ]
      fun _ => none
    adtEnv := fun {_ _ _} => dynAtomicMutexAdtEnv
    adtEnv_wf := fun {_ _ _} => dynAtomicMutexAdtEnv_wf }

theorem atomic_main_borrowChecksSem :
    LLBCSharp.BorrowChecksSem atomicLinkedProg.toSymbolicProg atomicLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl atomicMainDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl atomicMainDecl) atomic_main) := by
  refine LLBCSharp.BorrowChecksITree.to_borrowChecksSem ?_
  refine LLBCSharp.BorrowChecksITree.congr_fnEnv_called (fun fn hmem => ?_)
    atomic_main_borrow_checks
  have hall : ∀ x ∈ (LLBCSharp.toSymbolicFunDecl atomicMainDecl).body.calledFuns,
      x = "atomic_new" ∨ x = "atomic_load" ∨ x = "atomic_store" ∨
      x = "atomic_cas" ∨ x = "atomic_into_inner" := by decide
  rcases hall fn hmem with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Client-owned namespace disjoint from internal library/ghost `LLBC.Iris.syncN`. -/
def userAtomicN : Namespace := nroot .@ "user"

theorem userAtomicN_disj_syncN : userAtomicN ## LLBC.Iris.syncN :=
  ndot_ne_disjoint nroot (by decide)

theorem userAtomicN_sub_diff_syncN :
    (↑userAtomicN : CoPset) ⊆ ⊤ \ ↑LLBC.Iris.syncN := fun x hx =>
  LawfulSet.mem_diff.mpr ⟨CoPset.subseteq_top _ hx, fun hs => userAtomicN_disj_syncN x ⟨hx, hs⟩⟩

private theorem wp_user_atomic_load {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [AtomicMutexGpreS GF]
    (aid gid : Nat) (cur : Int) :
    _root_.Iris.inv userAtomicN
        iprop(∃ n : Int, atomicModel aid n ∗ mutexModel gid (.lit (.int n))) -∗
      mutexGhost gid (1 : Qp).half (some (.lit (.int cur))) -∗
      LeanDev.ITree.Iris.wpWith (atomicMutexMagicSpecs (hlc := hlc) (GF := GF)) ⊤
        iprop(False)
        (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
          { domain := "atomic", op := "load", args := [.adt "AtomicI32" (.nat aid)],
            ret := .data .int })
        (fun r : Int => iprop(⌜r = cur⌝ ∗ mutexGhost gid (1 : Qp).half (some (.lit (.int cur))))) := by
  iintro #HuserInv Hgh_loc
  rw [LeanDev.ITree.Iris.wpWith_trigger_inr]
  dsimp only [atomicMutexMagicSpecs, MagicSpecs.ofDomains]
  simp only [↓reduceIte, atomicMagicSpecs, atomicOpSpecs, MagicSpecs.ofAtomic]
  have hne_ld : ¬ (("load" : String) = "new" ∨ "load" = "into_inner") := by decide
  simp only [hne_ld, ↓reduceIte]
  erw [show atomicAtomicSpec ⟨"atomic", "load", [.adt "AtomicI32" (.nat aid)], none, .data .int⟩ =
      { Idx := Int, Pre := fun n => atomicModel aid n,
        Post := fun n (r : Int) => iprop(⌜r = n⌝ ∗ atomicModel aid n) } from rfl]
  imodintro
  imod (_root_.Iris.inv_acc userAtomicN_sub_diff_syncN) $$ HuserInv with ⟨Hinv, Hclose_inv⟩
  icases Hinv with ⟨%n, >Haid, >Hmod_inv⟩
  icases mutexGhost_agree $$ Hmod_inv Hgh_loc with %heq_hv
  injection heq_hv with heq_hv'
  injection heq_hv' with heq_lit
  injection heq_lit with hn_eq
  subst n
  imod _root_.Iris.fupd_mask_subseteq LawfulSet.empty_subset with Hback_empty
  imodintro
  iexists cur
  iframe Haid
  iintro %r ⟨%hr_eq, Haid'⟩
  imod Hback_empty
  imod Hclose_inv $$ [Haid' Hmod_inv]
  · iintro !>; iexists cur; iframe Haid' Hmod_inv
  imodintro; imodintro
  isplit; · ipureintro; exact hr_eq
  · iexact Hgh_loc

private theorem wp_user_atomic_store {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [AtomicMutexGpreS GF]
    (aid gid : Nat) (cur v_new : Int) :
    _root_.Iris.inv userAtomicN
        iprop(∃ n : Int, atomicModel aid n ∗ mutexModel gid (.lit (.int n))) -∗
      mutexGhost gid (1 : Qp).half (some (.lit (.int cur))) -∗
      LeanDev.ITree.Iris.wpWith (atomicMutexMagicSpecs (hlc := hlc) (GF := GF)) ⊤
        iprop(False)
        (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
          { domain := "atomic", op := "store",
            args := [.adt "AtomicI32" (.nat aid), .lit (.int v_new)], ret := .data .unit })
        (fun _ : Unit => mutexGhost gid (1 : Qp).half (some (.lit (.int v_new)))) := by
  iintro #HuserInv Hgh_loc
  rw [LeanDev.ITree.Iris.wpWith_trigger_inr]
  dsimp only [atomicMutexMagicSpecs, MagicSpecs.ofDomains]
  simp only [↓reduceIte, atomicMagicSpecs, atomicOpSpecs, MagicSpecs.ofAtomic]
  have hne_st : ¬ (("store" : String) = "new" ∨ "store" = "into_inner") := by decide
  simp only [hne_st, ↓reduceIte]
  erw [show atomicAtomicSpec
      ⟨"atomic", "store", [.adt "AtomicI32" (.nat aid), .lit (.int v_new)], none, .data .unit⟩ =
      { Idx := Int, Pre := fun old => atomicModel aid old,
        Post := fun _ (_ : Unit) => atomicModel aid v_new } from rfl]
  imodintro
  imod (_root_.Iris.inv_acc userAtomicN_sub_diff_syncN) $$ HuserInv with ⟨Hinv, Hclose_inv⟩
  icases Hinv with ⟨%n, >Haid, >Hmod_inv⟩
  icases mutexGhost_agree $$ Hmod_inv Hgh_loc with %heq_hv
  injection heq_hv with heq_hv'
  injection heq_hv' with heq_lit
  injection heq_lit with hn_eq
  subst n
  ihave Hgh_full : mutexGhost (GF := GF) gid 1 (some (.lit (.int cur))) $$ [Hmod_inv Hgh_loc]
  · have hcomb := mutexGhost_combine (GF := GF) (mid := gid)
      (q₁ := (1 : Qp).half) (q₂ := (1 : Qp).half) (st := some (.lit (.int cur)))
    rw [Qp.half_add_half] at hcomb
    iapply hcomb; iframe Hmod_inv Hgh_loc
  imod (mutexGhost_update (some (.lit (.int v_new)))) $$ Hgh_full with Hgh_new
  icases mutexGhost_split $$ Hgh_new with ⟨Hmod_inv', Hgh_loc'⟩
  imod _root_.Iris.fupd_mask_subseteq LawfulSet.empty_subset with Hback_empty
  imodintro
  iexists cur
  iframe Haid
  iintro %_ Haid'
  imod Hback_empty
  imod Hclose_inv $$ [Haid' Hmod_inv']
  · iintro !>; iexists v_new; iframe Haid' Hmod_inv'
  imodintro; imodintro
  iexact Hgh_loc'

private theorem wp_user_atomic_cas {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [AtomicMutexGpreS GF]
    (aid gid : Nat) (cur exp des : Int) :
    _root_.Iris.inv userAtomicN
        iprop(∃ n : Int, atomicModel aid n ∗ mutexModel gid (.lit (.int n))) -∗
      mutexGhost gid (1 : Qp).half (some (.lit (.int cur))) -∗
      LeanDev.ITree.Iris.wpWith (atomicMutexMagicSpecs (hlc := hlc) (GF := GF)) ⊤
        iprop(False)
        (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
          { domain := "atomic", op := "cas",
            args := [.adt "AtomicI32" (.nat aid), .lit (.int exp), .lit (.int des)],
            ret := .data .bool })
        (fun b : Bool => iprop(⌜b = decide (cur = exp)⌝ ∗
          mutexGhost gid (1 : Qp).half (some (.lit (.int (if cur = exp then des else cur)))))) := by
  iintro #HuserInv Hgh_loc
  rw [LeanDev.ITree.Iris.wpWith_trigger_inr]
  dsimp only [atomicMutexMagicSpecs, MagicSpecs.ofDomains]
  simp only [↓reduceIte, atomicMagicSpecs, atomicOpSpecs, MagicSpecs.ofAtomic]
  have hne_cas : ¬ (("cas" : String) = "new" ∨ "cas" = "into_inner") := by decide
  simp only [hne_cas, ↓reduceIte]
  erw [show atomicAtomicSpec
      ⟨"atomic", "cas", [.adt "AtomicI32" (.nat aid), .lit (.int exp), .lit (.int des)], none, .data .bool⟩ =
      { Idx := Int, Pre := fun cur => atomicModel aid cur,
        Post := fun cur (b : Bool) =>
          iprop(⌜b = decide (cur = exp)⌝ ∗ atomicModel aid (if cur = exp then des else cur)) } from rfl]
  imodintro
  imod (_root_.Iris.inv_acc userAtomicN_sub_diff_syncN) $$ HuserInv with ⟨Hinv, Hclose_inv⟩
  icases Hinv with ⟨%n, >Haid, >Hmod_inv⟩
  icases mutexGhost_agree $$ Hmod_inv Hgh_loc with %heq_hv
  injection heq_hv with heq_hv'
  injection heq_hv' with heq_lit
  injection heq_lit with hn_eq
  subst n
  ihave Hgh_full : mutexGhost (GF := GF) gid 1 (some (.lit (.int cur))) $$ [Hmod_inv Hgh_loc]
  · have hcomb := mutexGhost_combine (GF := GF) (mid := gid)
      (q₁ := (1 : Qp).half) (q₂ := (1 : Qp).half) (st := some (.lit (.int cur)))
    rw [Qp.half_add_half] at hcomb
    iapply hcomb; iframe Hmod_inv Hgh_loc
  imod (mutexGhost_update (some (.lit (.int (if cur = exp then des else cur))))) $$ Hgh_full with Hgh_new
  icases mutexGhost_split $$ Hgh_new with ⟨Hmod_inv', Hgh_loc'⟩
  imod _root_.Iris.fupd_mask_subseteq LawfulSet.empty_subset with Hback_empty
  imodintro
  iexists cur
  iframe Haid
  iintro %b ⟨%hb_eq, Haid'⟩
  imod Hback_empty
  imod Hclose_inv $$ [Haid' Hmod_inv']
  · iintro !>; iexists (if cur = exp then des else cur); iframe Haid' Hmod_inv'
  imodintro; imodintro
  isplit; · ipureintro; exact hb_eq
  · iexact Hgh_loc'

local macro "wp_bind_sp" : tactic =>
  `(tactic|
    (try dsimp only [SpecRetShape.TypeOf, LLBCSharp.eraseDataTy];
     try simp only [pure_eq_ret, bind_eq_bind, bind_assoc, bind_ret, bind_ret_right];
     iapply LeanDev.ITree.Iris.wpWith_bind))

theorem wp_atomic_main {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [AtomicMutexGpreS GF] :
    ⊢@{IProp GF} LeanDev.ITree.Iris.wp (atomicMutexMagicSpecs (hlc := hlc) (GF := GF)) ⊤
      (atomic_main ()) (fun r => iprop(⌜r = ()⌝)) := by
  dsimp only [atomic_main, atomicNewFn, atomicLoadFn, atomicStoreFn, atomicCasFn, atomicIntoInnerFn]
  unfold LeanDev.ITree.Iris.wp
  repeat wp_step_later
  wp_bind_sp
  iapply (LeanDev.ITree.Iris.wpWith_wand (Φ₁ := fun aid1 : Nat =>
      iprop(∃ gid : Nat, _root_.Iris.inv userAtomicN
        iprop(∃ n : Int, atomicModel (GF := GF) aid1 n ∗ mutexModel gid (.lit (.int n))) ∗
        mutexGhost gid (1 : Qp).half (some (.lit (.int 10))))))
  · iintro %aid1 ⟨%gid, #HuserInv, Hgh_loc⟩
    wp_step_later
    wp_bind_sp
    iapply (LeanDev.ITree.Iris.wpWith_wand (Φ₁ := fun r : Int =>
        iprop(⌜r = 10⌝ ∗ mutexGhost gid (1 : Qp).half (some (.lit (.int 10))))))
      $$ [] [Hgh_loc]
    · iintro %v1 ⟨%hv1, Hgh_loc⟩
      subst hv1
      simp only [↓reduceIte]
      repeat wp_step_later
      wp_bind_sp
      iapply (LeanDev.ITree.Iris.wpWith_wand (Φ₁ := fun _ : Unit =>
          mutexGhost gid (1 : Qp).half (some (.lit (.int 42)))))
        $$ [] [Hgh_loc]
      · iintro %_ Hgh_loc
        repeat wp_step_later
        wp_bind_sp
        iapply (LeanDev.ITree.Iris.wpWith_wand (Φ₁ := fun b : Bool =>
            iprop(⌜b = decide ((42 : Int) = 42)⌝ ∗
              mutexGhost gid (1 : Qp).half (some (.lit (.int (if (42 : Int) = 42 then 99 else 42)))))))
          $$ [] [Hgh_loc]
        · iintro %ok1 ⟨%hok1, Hgh_loc⟩
          have hok1_t : ok1 = true := hok1.trans rfl
          subst hok1_t
          simp only [↓reduceIte]
          repeat wp_step_later
          wp_bind_sp
          iapply (LeanDev.ITree.Iris.wpWith_wand (Φ₁ := fun b : Bool =>
              iprop(⌜b = decide ((99 : Int) = 42)⌝ ∗
                mutexGhost gid (1 : Qp).half (some (.lit (.int (if (99 : Int) = 42 then 0 else 99)))))))
            $$ [] [Hgh_loc]
          · iintro %ok2 ⟨%hok2, Hgh_loc⟩
            have hok2_f : ok2 = false := hok2.trans rfl
            subst hok2_f
            simp only [Bool.not_false, ↓reduceIte]
            irevert Hgh_loc
            rw [show (if (99 : Int) = 42 then (0 : Int) else 99) = 99 from by decide]
            iintro Hgh_loc
            repeat wp_step_later
            wp_bind_sp
            iapply (LeanDev.ITree.Iris.wpWith_wand (Φ₁ := fun r : Int =>
                iprop(⌜r = 99⌝ ∗ mutexGhost gid (1 : Qp).half (some (.lit (.int 99))))))
              $$ [] [Hgh_loc]
            · iintro %v2 ⟨%hv2, _⟩
              subst hv2
              simp only [↓reduceIte]
              repeat wp_step_later
              wp_bind_sp
              iapply (LeanDev.ITree.Iris.wpWith_wand (Φ₁ := fun aid2 : Nat => atomicModel aid2 7))
              · iintro %aid2 Haid2
                wp_step_later
                wp_bind_sp
                iapply (LeanDev.ITree.Iris.wpWith_wand (Φ₁ := fun r : Int => iprop(⌜r = 7⌝))) $$ [] [Haid2]
                · iintro %v3 %hv3
                  subst hv3
                  simp only [↓reduceIte]
                  repeat wp_step_later
                  rw [wpWith_ret]
                  imodintro
                  ipureintro; trivial
                · rw [LeanDev.ITree.Iris.wpWith_trigger_inr]
                  dsimp only [atomicMutexMagicSpecs, MagicSpecs.ofDomains]
                  simp only [↓reduceIte, atomicMagicSpecs, atomicLifeSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare]
                  erw [show atomicLifeHoare ⟨"atomic", "into_inner", [.adt "AtomicI32" (.nat aid2)], none, .data .int⟩ =
                      { Idx := Int, Pre := fun n => atomicModel aid2 n, Post := fun n (r : Int) => iprop(⌜r = n⌝) } from rfl]
                  simp only [_root_.or_true, ↓reduceIte]
                  imodintro
                  iexists 7
                  iframe Haid2
                  iintro %v3 %hv3
                  imodintro
                  ipureintro; exact hv3
              · rw [LeanDev.ITree.Iris.wpWith_trigger_inr]
                dsimp only [atomicMutexMagicSpecs, MagicSpecs.ofDomains]
                simp only [↓reduceIte, atomicMagicSpecs, atomicLifeSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare]
                erw [show atomicLifeHoare ⟨"atomic", "new", [.lit (.int 7)], none, .data (.adt "AtomicI32" .nat)⟩ =
                    { Idx := Unit, Pre := fun _ => iprop(True), Post := fun _ (aid : Nat) => atomicModel aid 7 } from rfl]
                simp only [_root_.true_or, ↓reduceIte]
                imodintro
                iexists ()
                isplit; · ipureintro; trivial
                iintro %aid2 Haid2
                imodintro
                iexact Haid2
            · iapply (wp_user_atomic_load aid1 gid 99) $$ HuserInv Hgh_loc
          · iapply (wp_user_atomic_cas aid1 gid 99 42 0) $$ HuserInv Hgh_loc
        · iapply (wp_user_atomic_cas aid1 gid 42 42 99) $$ HuserInv Hgh_loc
      · iapply (wp_user_atomic_store aid1 gid 10 42) $$ HuserInv Hgh_loc
    · iapply (wp_user_atomic_load aid1 gid 10) $$ HuserInv Hgh_loc
  · rw [LeanDev.ITree.Iris.wpWith_trigger_inr]
    dsimp only [atomicMutexMagicSpecs, MagicSpecs.ofDomains]
    simp only [↓reduceIte, atomicMagicSpecs, atomicLifeSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare]
    erw [show atomicLifeHoare ⟨"atomic", "new", [.lit (.int 10)], none, .data (.adt "AtomicI32" .nat)⟩ =
        { Idx := Unit, Pre := fun _ => iprop(True), Post := fun _ (aid : Nat) => atomicModel aid 10 } from rfl]
    simp only [_root_.true_or, ↓reduceIte]
    imod (mutex_alloc (.lit (.int 10))) with ⟨%gid, Hgh_loc, Hmod_inv, -⟩
    imodintro
    iexists ()
    isplit; · ipureintro; trivial
    iintro %aid1 Hmod_aid1
    imod (_root_.Iris.inv_alloc userAtomicN ⊤
        iprop(∃ n : Int, atomicModel (GF := GF) aid1 n ∗ mutexModel gid (.lit (.int n))))
      $$ [Hmod_aid1 Hmod_inv] with #HuserInv
    · iintro !>; iexists 10; iframe Hmod_aid1 Hmod_inv
    imodintro
    iexists gid
    iframe HuserInv Hgh_loc

/-- End-to-end Iris `.NotStuck` `PL` adequacy theorem for the `AtomicI32` client,
    including opening a client invariant `userAtomicN ⊥ LLBC.Iris.syncN` inside each logical AU. -/
theorem atomic_main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "atomic_main" [])
      (initPLProgRtState atomicLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit .unit]) := by
  refine pl_adequate_unit_of_linkedProg_wp_gen
    (GF := AtomicMutexS) (lp := atomicLinkedProg) (sig := atomicMainDecl.sig)
    (by decide)
    (fun ef hef => atomicExternFuns_wf ef hef)
    (fun fd hfd => by
      simp only [atomicLinkedProg, List.mem_cons, List.not_mem_nil, _root_.or_false] at hfd
      subst hfd
      exact ⟨_, rfl, atomic_main_borrowChecksSem⟩)
    rfl rfl rfl atomic_main
    (f_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl atomicMainDecl) atomic_main)
    rfl
    (wrapFnToSem_nil_unit_eq rfl rfl rfl HEq.rfl)
    (fun [LLBC.Iris.LLBCBaseGS .hasLC AtomicMutexS] _ => ?_)
  let hAM : Nonempty (AtomicMutexGpreS AtomicMutexS) := ⟨instAtomicMutexGpreS_AtomicMutexS⟩
  letI : AtomicMutexGpreS AtomicMutexS := chosenAtomicMutexGpreS AtomicMutexS hAM
  have hadt_atomic :
      LLBC.Iris.evalAdtSpecSem (atomicLinkedProg.adtEnv (hlc := .hasLC) (GF := AtomicMutexS)) atomicI32Spec =
        atomicSemAdtEntry := by
    change LLBC.Iris.evalAdtSpecSem (dynAtomicMutexAdtEnv (hlc := .hasLC) (GF := AtomicMutexS)) atomicI32Spec =
      atomicSemAdtEntry
    rw [dynAtomicMutexAdtEnv_eq hAM]
    exact evalAdtSpecSem_atomicI32
  imodintro
  iexists (fun _ => atomicMutexMagicSpecs)
  isplit
  · ipureintro
    intro ef hef
    have hdom_a : ∀ (γt : LLBC.ThreadId) (c : SpecCall) (M : CoPset)
        (Ψ : SpecE.O c → IProp AtomicMutexS), c.domain = "atomic" →
        (atomicMutexMagicSpecs (hlc := .hasLC) (GF := AtomicMutexS)).run c M Ψ ⊢
          atomicMagicSpecs.run c M Ψ := by
      intro γt c M Ψ hc
      dsimp only [atomicMutexMagicSpecs, MagicSpecs.ofDomains]
      rw [hc]
      simp only [↓reduceIte]
      exact BI.entails_refl
    simp only [atomicLinkedProg, atomicExternFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
    rcases hef with rfl | rfl | rfl | rfl | rfl
    · exact atomicNew_sound hadt_atomic rfl hdom_a
    · exact atomicIntoInner_sound hadt_atomic rfl hdom_a
    · exact atomicLoad_sound hadt_atomic rfl hdom_a
    · exact atomicStore_sound hadt_atomic rfl hdom_a
    · exact atomicCas_sound hadt_atomic rfl hdom_a
  · iapply wp_atomic_main

/-! ### Part 2: Safe `Mutex<Int>` Client (`mutex_new` → `mutex_with_lock` × 2 → `mutex_into_inner`) + `mutex_main_adequate` -/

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

def mutexWithLockBumpSig : LLBC.FunSig :=
  mutexWithLockSig .int [] .int .int "mutex_with_lock_bump"

def mutexExternSigs : List LLBC.FunSig :=
  [mutexNewSig .int, mutexIntoInnerSig .int, mutexWithLockBumpSig]

def M_MM : TypedVar := Var.of "m" (.adt (mutexSpec .int))
def R1_MM : TypedVar := Var.of "r1" (.ref 0 (.adt (mutexSpec .int)))
def A_MM : TypedVar := Var.of "a" .int
def R2_MM : TypedVar := Var.of "r2" (.ref 0 (.adt (mutexSpec .int)))
def B_MM : TypedVar := Var.of "b" .int
def FIN_MM : TypedVar := Var.of "final_v" .int
def C_MM : TypedVar := Var.of "c" .bool
def RET_MM : TypedVar := Var.of "ret" .unit

def mutexMainDecl : LLBC.FunDecl :=
  { name := "mutex_main"
    regions := []
    params := []
    locals := [M_MM.decl, R1_MM.decl, A_MM.decl, R2_MM.decl, B_MM.decl, FIN_MM.decl, C_MM.decl]
    retVar := RET_MM
    retTy := .unit
    body := seq [
      call M_MM "mutex_new" [i 10],
      R1_MM.assign_to (M_MM.borrowed Shr),
      call A_MM "mutex_with_lock_bump" [R1_MM.moved, i 5],
      C_MM.assign_to (A_MM.copied.eq (i 15)),
      assert_ C_MM.copied,
      R2_MM.assign_to (M_MM.borrowed Shr),
      call B_MM "mutex_with_lock_bump" [R2_MM.moved, i 27],
      C_MM.assign_to (B_MM.copied.eq (i 42)),
      assert_ C_MM.copied,
      call FIN_MM "mutex_into_inner" [M_MM.moved],
      C_MM.assign_to (FIN_MM.copied.eq (i 42)),
      assert_ C_MM.copied,
      RET_MM.assign_to u,
      ret
    ] }

def mutexSymProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg [bumpLockedDecl, mutexMainDecl] ++
    mutexExternSigs.map LLBC.FunSig.toSymbolicStub

#compile_llbc (eff := SpecE)
  (fnEnv := fun _ => none)
  mutexSymProg
  (LLBCSharp.toSymbolicFunDecl bumpLockedDecl)

def mutexWithLockBumpExtern : ExternFun SpecE :=
  mutexWithLockExtern .int [] .int .int "bump_locked" "mutex_with_lock_bump"
    (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bumpLockedDecl) bump_locked)

def mutexExternFuns : List (ExternFun SpecE) :=
  [mutexNewExtern .int, mutexIntoInnerExtern .int, mutexWithLockBumpExtern]

theorem mutexExternFuns_wf : ∀ ef ∈ mutexExternFuns, ef.WellFormed := by
  intro ef hef
  simp only [mutexExternFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
  rcases hef with rfl | rfl | rfl
  · exact mutexNewExtern_wf .int
  · exact mutexIntoInnerExtern_wf .int
  · exact mutexWithLockExtern_wf .int .int .int "bump_locked" "mutex_with_lock_bump" _
      List.not_mem_nil List.nodup_nil

#compile_llbc (eff := SpecE)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("mutex_new", (mutexNewExtern .int).fSem),
      ("mutex_into_inner", (mutexIntoInnerExtern .int).fSem),
      ("mutex_with_lock_bump", mutexWithLockBumpExtern.fSem) ]
    fun _ => none)
  mutexSymProg (LLBCSharp.toSymbolicFunDecl mutexMainDecl)

noncomputable def mutexLinkedProg : LinkedProg SpecE :=
  { externFuns := mutexExternFuns
    safeFuns := [bumpLockedDecl, mutexMainDecl]
    safeFnEnv := LLBCSharp.buildFnEnv
      [ ("bump_locked", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bumpLockedDecl) bump_locked),
        ("mutex_main", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mutexMainDecl) mutex_main) ]
      fun _ => none
    adtEnv := fun {_ _ _} => dynAtomicMutexAdtEnv
    adtEnv_wf := fun {_ _ _} => dynAtomicMutexAdtEnv_wf }

theorem bump_locked_borrowChecksSem :
    LLBCSharp.BorrowChecksSem mutexLinkedProg.toSymbolicProg mutexLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl bumpLockedDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bumpLockedDecl) bump_locked) := by
  refine LLBCSharp.BorrowChecksITree.to_borrowChecksSem ?_
  refine LLBCSharp.BorrowChecksITree.congr_fnEnv_called (fun fn hmem => ?_)
    bump_locked_borrow_checks
  have hnil : (LLBCSharp.toSymbolicFunDecl bumpLockedDecl).body.calledFuns = [] := by decide
  rw [hnil] at hmem
  cases hmem

theorem mutex_main_borrowChecksSem :
    LLBCSharp.BorrowChecksSem mutexLinkedProg.toSymbolicProg mutexLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl mutexMainDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mutexMainDecl) mutex_main) := by
  refine LLBCSharp.BorrowChecksITree.to_borrowChecksSem ?_
  refine LLBCSharp.BorrowChecksITree.congr_fnEnv_called (fun fn hmem => ?_)
    mutex_main_borrow_checks
  have hall : ∀ x ∈ (LLBCSharp.toSymbolicFunDecl mutexMainDecl).body.calledFuns,
      x = "mutex_new" ∨ x = "mutex_with_lock_bump" ∨ x = "mutex_into_inner" := by decide
  rcases hall fn hmem with rfl | rfl | rfl <;> rfl

theorem wp_bump_locked {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] (MSpecs : MagicSpecs GF SpecE) (v delta : Int) :
    ⊢@{IProp GF} LeanDev.ITree.Iris.wp MSpecs ⊤ (bump_locked (v, delta))
      (fun res => iprop(⌜res.1 = v + delta⌝ ∗
        LeanDev.ITree.Iris.wp MSpecs ⊤ (res.2 ()) (fun v' => iprop(⌜v' = v + delta⌝)))) := by
  dsimp only [bump_locked]
  unfold LeanDev.ITree.Iris.wp
  repeat wp_step_later
  rw [wpWith_ret]
  imodintro
  isplitl []
  · ipureintro; rfl
  · repeat wp_step_later
    rw [wpWith_ret]
    imodintro
    ipureintro; rfl

private theorem atomicMutexMagicSpecs_run_mutex_acquire {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [AtomicMutexGpreS GF] (mid : Nat) (Φ : Int → IProp GF) :
    (atomicMutexMagicSpecs (hlc := hlc) (GF := GF)).run
      ⟨"mutex", "acquire", [.adt "Mutex" (.nat mid)], none, .data .int⟩ ⊤ Φ =
      iprop(|={⊤}=> |={⊤ \ ↑LLBC.Iris.syncN, ∅}=>
        ∃ hv : LLBC.DataVal, mutexModel mid hv ∗
          ∀ r : Int, (⌜LLBC.toDataValD .int r = hv⌝ ∗ mutexLocked mid) ={∅, ⊤ \ ↑LLBC.Iris.syncN}=∗
            |={⊤}=> Φ r) := by
  dsimp only [atomicMutexMagicSpecs, MagicSpecs.ofDomains, mutexMagicSpecs, mutexOpSpecs,
    MagicSpecs.ofAtomic]
  have hne : ¬ (("acquire" : String) = "new" ∨ "acquire" = "into_inner") := by decide
  simp only [show ¬ (("mutex" : String) = "atomic") by decide, ↓reduceIte, hne]
  rfl

private theorem atomicMutexMagicSpecs_run_mutex_release {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [AtomicMutexGpreS GF] (mid : Nat) (next : Int) (Φ : Unit → IProp GF) :
    (atomicMutexMagicSpecs (hlc := hlc) (GF := GF)).run
      ⟨"mutex", "release", [.adt "Mutex" (.nat mid), .lit (.int next)], none, .data .unit⟩ ⊤ Φ =
      iprop(|={⊤}=> |={⊤ \ ↑LLBC.Iris.syncN, ∅}=>
        ∃ _ : Unit, mutexLocked mid ∗
          ∀ _ : Unit, mutexModel mid (.lit (.int next)) ={∅, ⊤ \ ↑LLBC.Iris.syncN}=∗
            |={⊤}=> Φ ()) := by
  dsimp only [atomicMutexMagicSpecs, MagicSpecs.ofDomains, mutexMagicSpecs, mutexOpSpecs,
    MagicSpecs.ofAtomic]
  have hne : ¬ (("release" : String) = "new" ∨ "release" = "into_inner") := by decide
  simp only [show ¬ (("mutex" : String) = "atomic") by decide, ↓reduceIte, hne]
  rfl

private theorem wp_with_lock_bump_step {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [AtomicMutexGpreS GF]
    (mid : Nat) (cur delta : Int) :
    mutexModel mid (.lit (.int cur)) -∗
      LeanDev.ITree.Iris.wpWith (atomicMutexMagicSpecs (hlc := hlc) (GF := GF)) ⊤
        iprop(False)
        (mutexWithLockExtern .int [] .int .int "bump_locked" "mutex_with_lock_bump"
            (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bumpLockedDecl) bump_locked)
          |>.fSem [.adt "Mutex" (.nat mid), .lit (.int delta)])
        (fun (hv_ret, _) =>
          iprop(⌜hv_ret = .lit (.int (cur + delta))⌝ ∗ mutexModel mid (.lit (.int (cur + delta))))) := by
  iintro Hmod
  dsimp only [mutexWithLockExtern, mutexWithLockSem]
  erw [LeanDev.ITree.Iris.wpWith_bind_eq]
  rw [MagicSpecs.wpWith_specE_call]
  dsimp only [LLBC.eraseTyDataLLBC, LLBCSharp.eraseTyData, LLBCSharp.toSymbolicTy]
  rw [atomicMutexMagicSpecs_run_mutex_acquire]
  imodintro
  imod _root_.Iris.fupd_mask_subseteq LawfulSet.empty_subset with Hback_acq
  imodintro
  iexists (.lit (.int cur))
  iframe Hmod
  iintro %r_cur ⟨%hcur_eq, Hlocked⟩
  imod Hback_acq
  imodintro; imodintro
  have hr_eq : r_cur = cur := by
    injection hcur_eq with hlit
    injection hlit
  subst r_cur
  have hwrap :
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bumpLockedDecl) bump_locked)
        [LLBC.toDataValD .int cur, .lit (.int delta)] =
      ITree.bind (bump_locked (cur, delta))
        (fun res => .ret (.lit (.int res.1), [fun _ => ITree.bind (res.2 ()) (fun v' => .ret [.lit (.int v')])])) :=
    rfl
  rw [hwrap, ITree.bind_assoc]
  iapply LeanDev.ITree.Iris.wpWith_bind
  iapply (LeanDev.ITree.Iris.wpWith_wand (Φ₁ := fun res =>
      iprop(⌜res.1 = cur + delta⌝ ∗
        LeanDev.ITree.Iris.wp (atomicMutexMagicSpecs (hlc := hlc) (GF := GF)) ⊤
          (res.2 ()) (fun v' => iprop(⌜v' = cur + delta⌝)))))
    $$ [Hlocked]
  · iintro %res ⟨%hres1, Hback⟩
    rw [ITree.bind_ret]
    dsimp only [LLBCSharp.Ty.hasMutBorrows]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ITree.bind_assoc]
    iapply LeanDev.ITree.Iris.wpWith_bind
    iapply (LeanDev.ITree.Iris.wpWith_wand (Φ₁ := fun v' => iprop(⌜v' = cur + delta⌝)))
      $$ [Hlocked]
    · iintro %v' %hv'
      subst hv'
      rw [ITree.bind_ret]
      dsimp only
      erw [LeanDev.ITree.Iris.wpWith_bind_eq]
      rw [MagicSpecs.wpWith_specE_call]
      rw [atomicMutexMagicSpecs_run_mutex_release]
      imodintro
      imod _root_.Iris.fupd_mask_subseteq LawfulSet.empty_subset with Hback_rel
      imodintro
      iexists ()
      iframe Hlocked
      iintro %_ Hmod_next
      imod Hback_rel
      imodintro; imodintro
      rw [wpWith_ret]
      imodintro
      isplit; · ipureintro; rw [hres1]
      · iexact Hmod_next
    · iexact Hback
  · iapply wp_bump_locked

private theorem wp_mutex_acquire_int {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [AtomicMutexGpreS GF]
    (mid : Nat) (cur : Int) :
    mutexModel mid (.lit (.int cur)) -∗
      LeanDev.ITree.Iris.wpWith (atomicMutexMagicSpecs (hlc := hlc) (GF := GF)) ⊤
        iprop(False)
        (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
          { domain := "mutex", op := "acquire", args := [.adt "Mutex" (.nat mid)],
            ret := .data .int })
        (fun r : Int => iprop(⌜r = cur⌝ ∗ mutexLocked mid)) := by
  iintro Hmod
  rw [LeanDev.ITree.Iris.wpWith_trigger_inr]
  dsimp only [atomicMutexMagicSpecs, MagicSpecs.ofDomains, mutexMagicSpecs, mutexOpSpecs,
    MagicSpecs.ofAtomic]
  have hne_acq : ¬ (("acquire" : String) = "new" ∨ "acquire" = "into_inner") := by decide
  simp only [show ¬ (("mutex" : String) = "atomic") by decide, ↓reduceIte, hne_acq]
  erw [show mutexAtomicSpec ⟨"mutex", "acquire", [.adt "Mutex" (.nat mid)], none, .data .int⟩ =
      { Idx := LLBC.DataVal, Pre := fun hv => mutexModel mid hv,
        Post := fun hv r => iprop(⌜LLBC.toDataValD .int r = hv⌝ ∗ mutexLocked mid) } from rfl]
  imodintro
  imod _root_.Iris.fupd_mask_subseteq LawfulSet.empty_subset with Hback
  imodintro
  iexists (.lit (.int cur))
  iframe Hmod
  iintro %r ⟨%hr_eq, Hlocked⟩
  imod Hback
  imodintro; imodintro
  isplit
  · ipureintro
    injection hr_eq with hlit
    injection hlit
  · iexact Hlocked

private theorem wp_mutex_release_int {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [AtomicMutexGpreS GF]
    (mid : Nat) (next : Int) :
    mutexLocked mid -∗
      LeanDev.ITree.Iris.wpWith (atomicMutexMagicSpecs (hlc := hlc) (GF := GF)) ⊤
        iprop(False)
        (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE)
          { domain := "mutex", op := "release",
            args := [.adt "Mutex" (.nat mid), LLBC.toDataValD .int next],
            ret := .data .unit })
        (fun _ : Unit => mutexModel mid (.lit (.int next))) := by
  iintro Hlocked
  rw [LeanDev.ITree.Iris.wpWith_trigger_inr]
  dsimp only [atomicMutexMagicSpecs, MagicSpecs.ofDomains, mutexMagicSpecs, mutexOpSpecs,
    MagicSpecs.ofAtomic]
  have hne_rel : ¬ (("release" : String) = "new" ∨ "release" = "into_inner") := by decide
  simp only [show ¬ (("mutex" : String) = "atomic") by decide, ↓reduceIte, hne_rel]
  erw [show mutexAtomicSpec ⟨"mutex", "release", [.adt "Mutex" (.nat mid), LLBC.toDataValD .int next], none, .data .unit⟩ =
      { Idx := Unit, Pre := fun _ => mutexLocked mid,
        Post := fun _ (_ : Unit) => mutexModel mid (LLBC.toDataValD .int next) } from rfl]
  imodintro
  imod _root_.Iris.fupd_mask_subseteq LawfulSet.empty_subset with Hback
  imodintro
  iexists ()
  iframe Hlocked
  iintro %_ Hmod
  imod Hback
  imodintro; imodintro
  irevert Hmod
  dsimp only [LLBC.toDataValD, LLBC.toModelVal]
  iintro Hmod
  iexact Hmod

theorem wp_mutex_main {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [AtomicMutexGpreS GF] :
    ⊢@{IProp GF} LeanDev.ITree.Iris.wp (atomicMutexMagicSpecs (hlc := hlc) (GF := GF)) ⊤
      (mutex_main ()) (fun r => iprop(⌜r = ()⌝)) := by
  dsimp only [mutex_main, mutexNewExtern, mutexIntoInnerExtern, mutexNewSem, mutexIntoInnerSem,
    LLBC.eraseTyDataLLBC, LLBCSharp.eraseTyData, LLBCSharp.toSymbolicTy]
  unfold LeanDev.ITree.Iris.wp
  repeat wp_step_later
  wp_bind_sp
  iapply (LeanDev.ITree.Iris.wpWith_wand (Φ₁ := fun mid : Nat => mutexModel mid (.lit (.int 10))))
  · iintro %mid Hmod
    wp_step_later
    wp_bind_sp
    iapply (LeanDev.ITree.Iris.wpWith_wand (Φ₁ := fun r : Int => iprop(⌜r = 10⌝ ∗ mutexLocked mid)))
      $$ [] [Hmod]
    · iintro %x1 ⟨%hx1, Hlocked⟩
      subst x1
      wp_bind_sp
      iapply (LeanDev.ITree.Iris.wpWith_wand (Φ₁ := fun _ : Unit => mutexModel mid (.lit (.int (10 + 5)))))
        $$ [] [Hlocked]
      · iintro %_ Hmod
        irevert Hmod
        rw [show (10 : Int) + 5 = 15 from rfl]
        iintro Hmod
        simp only [↓reduceIte]
        repeat wp_step_later
        wp_bind_sp
        iapply (LeanDev.ITree.Iris.wpWith_wand (Φ₁ := fun r : Int => iprop(⌜r = 15⌝ ∗ mutexLocked mid)))
          $$ [] [Hmod]
        · iintro %x3 ⟨%hx3, Hlocked⟩
          subst x3
          wp_bind_sp
          iapply (LeanDev.ITree.Iris.wpWith_wand (Φ₁ := fun _ : Unit => mutexModel mid (.lit (.int (15 + 27)))))
            $$ [] [Hlocked]
          · iintro %_ Hmod
            irevert Hmod
            rw [show (15 : Int) + 27 = 42 from rfl]
            iintro Hmod
            simp only [↓reduceIte]
            repeat wp_step_later
            wp_bind_sp
            iapply (LeanDev.ITree.Iris.wpWith_wand (Φ₁ := fun fin : Int => iprop(⌜fin = 42⌝))) $$ [] [Hmod]
            · iintro %fin %hfin
              subst fin
              simp only [↓reduceIte]
              repeat wp_step_later
              rw [wpWith_ret]
              imodintro
              ipureintro; trivial
            · rw [LeanDev.ITree.Iris.wpWith_trigger_inr]
              dsimp only [atomicMutexMagicSpecs, MagicSpecs.ofDomains, mutexMagicSpecs, mutexLifeSpecs,
                MagicSpecs.ofHoareAll, MagicSpecs.ofHoare]
              simp only [show ¬ (("mutex" : String) = "atomic") by decide, ↓reduceIte]
              erw [show mutexLifeHoare ⟨"mutex", "into_inner", [.adt "Mutex" (.nat mid)], none, .data .int⟩ =
                  { Idx := LLBC.DataVal, Pre := fun hv => mutexModel mid hv,
                    Post := fun hv (r : Int) => iprop(⌜LLBC.toDataValD .int r = hv⌝) } from rfl]
              simp only [_root_.or_true, ↓reduceIte]
              imodintro
              iexists (.lit (.int 42))
              iframe Hmod
              iintro %fin %hfin
              imodintro
              ipureintro
              injection hfin with hlit
              injection hlit
          · iapply (wp_mutex_release_int mid (15 + 27)) $$ Hlocked
        · iapply (wp_mutex_acquire_int mid 15) $$ Hmod
      · iapply (wp_mutex_release_int mid (10 + 5)) $$ Hlocked
    · iapply (wp_mutex_acquire_int mid 10) $$ Hmod
  · rw [LeanDev.ITree.Iris.wpWith_trigger_inr]
    dsimp only [atomicMutexMagicSpecs, MagicSpecs.ofDomains, mutexMagicSpecs, mutexLifeSpecs,
      MagicSpecs.ofHoareAll, MagicSpecs.ofHoare]
    simp only [show ¬ (("mutex" : String) = "atomic") by decide, ↓reduceIte]
    erw [show mutexLifeHoare ⟨"mutex", "new", [.lit (.int 10)], none, .data (.adt "Mutex" .nat)⟩ =
        { Idx := Unit, Pre := fun _ => iprop(True), Post := fun _ (mid : Nat) => mutexModel mid (.lit (.int 10)) } from rfl]
    simp only [_root_.true_or, ↓reduceIte]
    imodintro
    iexists ()
    isplit; · ipureintro; trivial
    iintro %mid Hmod
    imodintro
    iexact Hmod

/-- End-to-end Iris `.NotStuck` `PL` adequacy theorem for the `Mutex<Int>` client:
    allocates a `Mutex<Int>`, mutates it twice via `mutex_with_lock_bump`, and extracts `42`. -/
theorem mutex_main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "mutex_main" [])
      (initPLProgRtState mutexLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit .unit]) := by
  refine pl_adequate_unit_of_linkedProg_wp_gen
    (GF := AtomicMutexS) (lp := mutexLinkedProg) (sig := mutexMainDecl.sig)
    (by decide)
    (fun ef hef => mutexExternFuns_wf ef hef)
    (fun fd hfd => by
      simp only [mutexLinkedProg, List.mem_cons, List.not_mem_nil, _root_.or_false] at hfd
      rcases hfd with rfl | rfl
      · exact ⟨_, rfl, bump_locked_borrowChecksSem⟩
      · exact ⟨_, rfl, mutex_main_borrowChecksSem⟩)
    rfl rfl rfl mutex_main
    (f_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mutexMainDecl) mutex_main)
    rfl
    (wrapFnToSem_nil_unit_eq rfl rfl rfl HEq.rfl)
    (fun [LLBC.Iris.LLBCBaseGS .hasLC AtomicMutexS] _ => ?_)
  let hAM : Nonempty (AtomicMutexGpreS AtomicMutexS) := ⟨instAtomicMutexGpreS_AtomicMutexS⟩
  letI : AtomicMutexGpreS AtomicMutexS := chosenAtomicMutexGpreS AtomicMutexS hAM
  have hadt_mutex :
      LLBC.Iris.evalAdtSpecSem (mutexLinkedProg.adtEnv (hlc := .hasLC) (GF := AtomicMutexS)) (mutexSpec .int) =
        mutexSemAdtEntry .int (LLBC.Iris.evalTySem (mutexLinkedProg.adtEnv (hlc := .hasLC) (GF := AtomicMutexS)) .int) := by
    change LLBC.Iris.evalAdtSpecSem (dynAtomicMutexAdtEnv (hlc := .hasLC) (GF := AtomicMutexS)) (mutexSpec .int) =
      mutexSemAdtEntry .int (LLBC.Iris.evalTySem (dynAtomicMutexAdtEnv (hlc := .hasLC) (GF := AtomicMutexS)) .int)
    rw [dynAtomicMutexAdtEnv_eq hAM]
    exact evalAdtSpecSem_mutex .int
  imodintro
  iexists (fun _ => atomicMutexMagicSpecs)
  isplit
  · ipureintro
    intro ef hef
    have hdom_m : ∀ (γt : LLBC.ThreadId) (c : SpecCall) (M : CoPset)
        (Ψ : SpecE.O c → IProp AtomicMutexS), c.domain = "mutex" →
        (atomicMutexMagicSpecs (hlc := .hasLC) (GF := AtomicMutexS)).run c M Ψ ⊢
          mutexMagicSpecs.run c M Ψ := by
      intro γt c M Ψ hc
      dsimp only [atomicMutexMagicSpecs, MagicSpecs.ofDomains]
      rw [hc]
      simp only [↓reduceIte]
      exact BI.entails_refl
    simp only [mutexLinkedProg, mutexExternFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
    rcases hef with rfl | rfl | rfl
    · exact mutexNew_sound rfl rfl hadt_mutex rfl hdom_m
    · exact mutexIntoInner_sound rfl hadt_mutex rfl hdom_m
    · refine mutexWithLock_sound rfl rfl List.not_mem_nil (Or.inl rfl)
        (fun v _ => ⟨by cases v <;> rfl, fun l hl => by cases v <;> cases hl⟩)
        rfl rfl hadt_mutex rfl hdom_m
  · iapply wp_mutex_main

end ClientsAndAdequacy

private def externSigToStr (sig : LLBC.FunSig) : String :=
  let regionsStr :=
    if sig.regions.isEmpty then ""
    else s!"<{String.intercalate ", " (sig.regions.map fun ρ => s!"'{ρ}")}>"
  let paramsStr := String.intercalate ", " (sig.params.map fun (x, τ) => s!"{x} : {τ}")
  s!"extern fn {sig.name}{regionsStr}({paramsStr}) -> {sig.retTy};"

/-- Runner printing the `AtomicI32` and `Mutex<Int>` `LLBC` programs and their linked `PL` output. -/
def example_unsafe_atomic_and_mutex : IO Unit := do
  IO.println "=== unsafe_atomic_and_mutex ==="
  let atomicExtStr := String.intercalate "\n" (atomicExternFuns.map fun ef => externSigToStr ef.sig)
  let atomicPLProg := PL.compileProg [atomicMainDecl] ++ atomicExternFuns.map (·.plDecl)
  IO.println s!"AtomicI32 LLBC:\n{atomicExtStr}\n\n{Prog.toStr [atomicMainDecl]}\n"
  IO.println s!"AtomicI32 Linked PL:\n{PL.Prog.toStr atomicPLProg}\n"
  let mutexExtStr := String.intercalate "\n" (mutexExternFuns.map fun ef => externSigToStr ef.sig)
  let mutexPLProg := PL.compileProg [bumpLockedDecl, mutexMainDecl] ++ mutexExternFuns.map (·.plDecl)
  IO.println s!"Mutex LLBC:\n{mutexExtStr}\n\n{Prog.toStr [bumpLockedDecl, mutexMainDecl]}\n"
  IO.println s!"Mutex Linked PL:\n{PL.Prog.toStr mutexPLProg}\n"

end LeanDev.LLBC.UnsafeAtomicAndMutex

