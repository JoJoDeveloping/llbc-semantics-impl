import LeanDev.Examples.Lib.UnsafeCell
import LeanDev.Examples.Lib.Arc
import LeanDev.UnsafeAutomation
import LeanDev.LinkedProg
import LeanDev.LinkedProgNested
import LeanDev.LinkedProgNestedLift
import LeanDev.Examples.Utils
import Iris.Algebra.Lib.DFracAgree
import LeanDev.Elab.CompileLLBC
-- Stage 1a `Mutex<T>` / `MutexGuard<'a, T>` verification module.

/-!
# `Mutex<T>` / `MutexGuard<'a, T>` (`Send + Sync`, `hForget` unconditional) & End-to-End `PL` Adequacy

Self-contained Stage 1a 3-state `Mutex<T>` / `MutexGuard<'a, T>` verification stack
(`Unlocked` / `Locked` / `Leaked`) with zero edits to upstream files:

- **`mutexSpec τ`**: `!Freeze`, `isSend := τ.isSend`, `isSync := τ.isSend`, `sizeof = 1 + τ.sizeof`,
  logical model `.nat` carrying `mid`.
- **`mutexGuardSpec ρ τ`**: `!Freeze`, `isSend := false`, `isSync := τ.isSync`,
  `hForget` unconditional, `regionArgs := [ρ]`, `regionBackModels := [none]`,
  `sizeof = 1` (`[.ptr a_m]`), `model = .prod .nat .nat` carrying `(mid, mgid)`.
- **3-State `CancelableInvariant` (`P_mutex3`)**: Stored in
  `CancelableInvariant.cinv ((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid)`.
  Supports:
  1. `mutex_new` / `mutex_into_inner` (from both `Unlocked` and `Leaked`),
  2. `mutex_lock` (spin-CAS loop via `PL.Stmt.loop`, returning `MutexGuard<'0, T>`),
  3. `guard_deref_mut` (`&'1 mut MutexGuard<'0, T> → &'1 mut T`),
  4. `guard_deref` (`&'1 MutexGuard<'0, T> → &'1 T` via `I_T.shr` splitting),
  5. `guard_drop` (`Locked → Unlocked` via release `atomicStore 0`), and
  6. `ToAbs` forgetting (`SemAdtEntry.hForget` + `mutex_lock` region-end: `Locked → Leaked`).
-/

namespace LeanDev.LLBC.UnsafeMutexGuard

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.IrisWP
open LeanDev.LLBC.UnsafeCellLib
open LeanDev.UnsafeAutomation
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 1: `AdtSpec`s & Ghost State (`MutexGuardGpreS`, `MutexGuardS`) -/

section AdtSpecAndGhost

/-- `LLBC.AdtSpec` for `Mutex<τ>`: `!Freeze`, `isSend := τ.isSend`, `isSync := τ.isSend`,
    `sizeof = 1 + τ.sizeof`, logical model `.nat` carrying `mid`. -/
@[reducible] def mutexSpec (τ : LLBC.Ty) : LLBC.AdtSpec :=
  .mk "Mutex" (.cons τ .nil) τ.sizeof .nat
    { isFreeze := Bool.false, isSend := τ.isSend, isSync := τ.isSend }

/-- `LLBC.AdtSpec` for `MutexGuard<'ρ, τ>`: `!Freeze`, `!Send`, `isSync := τ.isSync`,
    `hForget` unconditional, `regionArgs := [ρ]`, `regionBackModels := [none]`,
    `sizeof = 1` (`[.ptr a_m]`), `model = .prod .nat .nat` carrying `(mid, mgid)`. -/
@[reducible] def mutexGuardSpec (ρ : LLBC.RegionVar) (τ : LLBC.Ty) : LLBC.AdtSpec :=
  .mk "MutexGuard" (.cons τ .nil) 0 (.prod .nat .nat)
    { isFreeze := Bool.false, isSend := Bool.false, isSync := τ.isSync }
    [ρ] [none]

theorem mutexSpec_sizeof (τ : LLBC.Ty) : (mutexSpec τ).sizeof = 1 + τ.sizeof := by
  simp only [LLBC.AdtSpec.sizeof]
  omega

theorem mutexGuardSpec_sizeof (ρ : LLBC.RegionVar) (τ : LLBC.Ty) :
    (mutexGuardSpec ρ τ).sizeof = 1 := rfl

abbrev NatMapF (V : Type) : Type := Std.ExtTreeMap Nat V compare

/-- Singleton `GhostMap` tracking which single `mgid` holds/leaked the mutex lock. -/
abbrev MutexGuardRdF : _root_.Iris.COFE.OFunctorPre :=
  _root_.Iris.constOF (_root_.HeapView _root_.Iris.GName (_root_.Iris.Agree (_root_.Iris.DiscreteO Unit)) NatMapF)

/-- Fractional parking token tracking the `cinv.own` fraction parked by `mutex_lock`. -/
abbrev MutexParkF : _root_.Iris.COFE.OFunctorPre :=
  _root_.Iris.constOF (Option (Prod _root_.Iris.Qp (_root_.Iris.Agree (_root_.Iris.DiscreteO _root_.Iris.Qp))))

/-- Mutex 3-state logical model: 1st coord immutable `γ_rd` registry, 2nd coord `(hv, flag)` where `flag = 0` or `1`,
    3rd coord `locked : Bool` (`false` = Unlocked, `true` = Locked/Leaked) for lock-scoped user invariants. -/
abbrev Mutex3StateF : _root_.Iris.COFE.OFunctorPre :=
  _root_.Iris.constOF
    (Prod (Option (_root_.Iris.Agree (_root_.Iris.DiscreteO _root_.Iris.GName)))
      (Prod
        (Option (_root_.Iris.DFracAgree.DFracAgreeR (_root_.Iris.DiscreteO (LLBCSharp.DataVal × Int))))
        (Option (_root_.Iris.DFracAgree.DFracAgreeR (_root_.Iris.DiscreteO Bool)))))

/-- ThreadId-free immutable metadata for a `MutexGuard`:
    `(mid, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk, a_m, q_m)`. -/
abbrev MutexGuardRegVal : Type :=
  _root_.Iris.GName × _root_.Iris.GName × _root_.Iris.GName ×
    _root_.Iris.GName × _root_.Iris.GName × LLBC.CellId × PL.Addr × _root_.Iris.Qp

/-- Combined `MutexGuard` state RA at a single `mgid : GName`:
    1st coord: immutable `Agree` metadata (`MutexGuardRegVal`);
    2nd coord: mutable `DFracAgree` guard payload `DataVal`. -/
abbrev MutexGuardStateF : _root_.Iris.COFE.OFunctorPre :=
  _root_.Iris.constOF
    (Prod (Option (_root_.Iris.Agree (_root_.Iris.DiscreteO MutexGuardRegVal)))
      (Option (_root_.Iris.DFracAgree.DFracAgreeR (_root_.Iris.DiscreteO LLBCSharp.DataVal))))

/-- Persistent `Agree` pin for `(a_m, u_shr, hv_cur)` created during `MutexGuard.share`. -/
abbrev MutexGuardShrValF : _root_.Iris.COFE.OFunctorPre :=
  _root_.Iris.constOF (Option (_root_.Iris.Agree (_root_.Iris.DiscreteO (PL.Addr × LLBC.Val × LLBCSharp.DataVal))))

/-- Composable ghost state class for `Mutex<T>` + `MutexGuard<'a, T>`. -/
class MutexGuardGpreS (GF : BundledGFunctors) where
  mutexGuardRdElem     : _root_.Iris.GhostMapG GF _root_.Iris.GName Unit NatMapF
  mutexParkElem        : _root_.Iris.ElemG GF MutexParkF
  mutex3StateElem      : _root_.Iris.ElemG GF Mutex3StateF
  mutexGuardStateElem  : _root_.Iris.ElemG GF MutexGuardStateF
  mutexGuardShrValElem : _root_.Iris.ElemG GF MutexGuardShrValF

attribute [reducible, instance] MutexGuardGpreS.mutexGuardRdElem
attribute [reducible, instance] MutexGuardGpreS.mutexParkElem
attribute [reducible, instance] MutexGuardGpreS.mutex3StateElem
attribute [reducible, instance] MutexGuardGpreS.mutexGuardStateElem
attribute [reducible, instance] MutexGuardGpreS.mutexGuardShrValElem

/-- Canonical `BundledGFunctors` extending `LLBCS` (`0..12`) at indices `13..17`. -/
def MutexGuardS : BundledGFunctors :=
  extendLLBCS [⟨MutexGuardRdF⟩, ⟨MutexParkF⟩, ⟨Mutex3StateF⟩, ⟨MutexGuardStateF⟩, ⟨MutexGuardShrValF⟩]

instance instMutexGuardGpreS_MutexGuardS : MutexGuardGpreS MutexGuardS where
  mutexGuardRdElem     := ⟨⟨13, rfl⟩⟩
  mutexParkElem        := ⟨14, rfl⟩
  mutex3StateElem      := ⟨15, rfl⟩
  mutexGuardStateElem  := ⟨16, rfl⟩
  mutexGuardShrValElem := ⟨17, rfl⟩

instance instLLBCBaseGpreS_MutexGuardS : LLBC.Iris.LLBCBaseGpreS .hasLC MutexGuardS :=
  instLLBCBaseGpreS_extendLLBCS _

section GhostLemmas

variable {GF : BundledGFunctors} [M : MutexGuardGpreS GF]

/-! ### `MutexPark` Ghost Lemmas -/

def mutexPark (γ_pk : _root_.Iris.GName) (q_f q_p : _root_.Iris.Qp) : IProp GF :=
  _root_.Iris.iOwn (E := M.mutexParkElem) γ_pk
    (some (q_f, _root_.Iris.toAgree (_root_.Iris.DiscreteO.mk q_p)) : MutexParkF.ap (IProp GF))

instance instTimelessMutexPark (γ_pk : _root_.Iris.GName) (q_f q_p : _root_.Iris.Qp) :
    BI.Timeless (PROP := IProp GF) (mutexPark γ_pk q_f q_p) := by
  unfold mutexPark; infer_instance

theorem mutexPark_alloc :
    ⊢@{IProp GF} |==> ∃ γ_pk : _root_.Iris.GName, mutexPark γ_pk 1 1 := by
  let a : MutexParkF.ap (IProp GF) :=
    some ((1 : _root_.Iris.Qp), _root_.Iris.toAgree (_root_.Iris.DiscreteO.mk (1 : _root_.Iris.Qp)))
  have hv : ✓ a :=
    ⟨show (1 : _root_.Iris.Qp).val ≤ 1 from by decide, _root_.Iris.Agree.toAgree_valid⟩
  imod (_root_.Iris.iOwn_alloc (E := M.mutexParkElem) a hv) with ⟨%γ_pk, Hown⟩
  imodintro
  iexists γ_pk
  unfold mutexPark
  iexact Hown

theorem mutexPark_valid {γ_pk : _root_.Iris.GName} {q_f1 q_f2 q_p1 q_p2 : _root_.Iris.Qp} :
    ⊢@{IProp GF} mutexPark γ_pk q_f1 q_p1 -∗ mutexPark γ_pk q_f2 q_p2 -∗
      ⌜(q_f1 + q_f2).val ≤ 1 ∧ q_p1 = q_p2⌝ := by
  unfold mutexPark
  iintro H1 H2
  ihave %hv := (_root_.Iris.iOwn_cmraValid_op (E := M.mutexParkElem) (γ := γ_pk)) $$ [$H1 $H2]
  ipureintro
  exact ⟨hv.1, _root_.Iris.DiscreteO.eqv_inj
    (_root_.Iris.Agree.toAgree_inj (_root_.Iris.Agree.op_inv hv.2))⟩

theorem mutexPark_agree {γ_pk : _root_.Iris.GName} {q_f1 q_f2 q_p1 q_p2 : _root_.Iris.Qp} :
    ⊢@{IProp GF} mutexPark γ_pk q_f1 q_p1 -∗ mutexPark γ_pk q_f2 q_p2 -∗ ⌜q_p1 = q_p2⌝ := by
  iintro H1 H2
  icases mutexPark_valid $$ H1 H2 with ⟨-, $⟩

theorem mutexPark_gt_one_false {γ_pk : _root_.Iris.GName} {q_f1 q_f2 q_p1 q_p2 : _root_.Iris.Qp}
    (hgt : 1 < (q_f1 + q_f2).val) :
    ⊢@{IProp GF} mutexPark γ_pk q_f1 q_p1 -∗ mutexPark γ_pk q_f2 q_p2 -∗ False := by
  iintro H1 H2
  icases mutexPark_valid $$ H1 H2 with ⟨%hle, -⟩
  exact absurd hle (by grind)

theorem mutexPark_combine {γ_pk : _root_.Iris.GName} {q_f1 q_f2 q_p : _root_.Iris.Qp} :
    mutexPark (GF := GF) γ_pk q_f1 q_p ∗ mutexPark γ_pk q_f2 q_p ⊢
      mutexPark γ_pk (q_f1 + q_f2) q_p := by
  unfold mutexPark
  have heq :
      (some (q_f1 + q_f2, _root_.Iris.toAgree (_root_.Iris.DiscreteO.mk q_p)) : MutexParkF.ap (IProp GF)) =
      (some (q_f1, _root_.Iris.toAgree (_root_.Iris.DiscreteO.mk q_p)) : MutexParkF.ap (IProp GF)) •
      (some (q_f2, _root_.Iris.toAgree (_root_.Iris.DiscreteO.mk q_p)) : MutexParkF.ap (IProp GF)) :=
    congrArg some (Prod.ext rfl _root_.Iris.Agree.idemp.symm)
  rw [heq]
  exact _root_.Iris.iOwn_op.mpr

theorem mutexPark_park_split {γ_pk : _root_.Iris.GName} {q_old q_new : _root_.Iris.Qp} :
    ⊢@{IProp GF} mutexPark γ_pk 1 q_old ==∗
      mutexPark γ_pk (1 : _root_.Iris.Qp).half q_new ∗
      mutexPark γ_pk (1 : _root_.Iris.Qp).half q_new := by
  unfold mutexPark
  iintro H
  have hupd_inner : ((1 : _root_.Iris.Qp), _root_.Iris.toAgree (_root_.Iris.DiscreteO.mk q_old)) ~~>
      ((1 : _root_.Iris.Qp), _root_.Iris.toAgree (_root_.Iris.DiscreteO.mk q_new)) := by
    refine _root_.Iris.Update.discrete.mpr fun mz hv => ?_
    match mz with
    | none => exact ⟨show (1 : _root_.Iris.Qp).val ≤ 1 from by decide, _root_.Iris.Agree.toAgree_valid⟩
    | some z =>
      have hv1 : ((1 : _root_.Iris.Qp) + z.1).val ≤ 1 := hv.1
      exact absurd hv1 (by have := z.1.2; have : (1 : _root_.Iris.Qp).val = 1 := rfl; grind)
  have hupd :
      (some ((1 : _root_.Iris.Qp), _root_.Iris.toAgree (_root_.Iris.DiscreteO.mk q_old)) :
        MutexParkF.ap (IProp GF)) ~~>
      (some ((1 : _root_.Iris.Qp), _root_.Iris.toAgree (_root_.Iris.DiscreteO.mk q_new)) :
        MutexParkF.ap (IProp GF)) :=
    _root_.Iris.Update.option _ _ hupd_inner
  have heq :
      (some ((1 : _root_.Iris.Qp), _root_.Iris.toAgree (_root_.Iris.DiscreteO.mk q_new)) :
        MutexParkF.ap (IProp GF)) =
      (some ((1 : _root_.Iris.Qp).half, _root_.Iris.toAgree (_root_.Iris.DiscreteO.mk q_new)) :
        MutexParkF.ap (IProp GF)) •
      (some ((1 : _root_.Iris.Qp).half, _root_.Iris.toAgree (_root_.Iris.DiscreteO.mk q_new)) :
        MutexParkF.ap (IProp GF)) :=
    congrArg some (Prod.ext (_root_.Iris.Qp.half_add_half 1).symm _root_.Iris.Agree.idemp.symm)
  rw [heq] at hupd
  imod (_root_.Iris.iOwn_update (E := M.mutexParkElem) hupd) $$ H with H'
  icases (_root_.Iris.iOwn_op (E := M.mutexParkElem)).mp $$ H' with ⟨H1, H2⟩
  imodintro; iframe H1 H2

theorem mutexPark_set_one {γ_pk : _root_.Iris.GName} {q_old : _root_.Iris.Qp} :
    ⊢@{IProp GF} mutexPark γ_pk 1 q_old ==∗ mutexPark γ_pk 1 1 := by
  iintro H
  unfold mutexPark
  have hupd_inner : ((1 : _root_.Iris.Qp), _root_.Iris.toAgree (_root_.Iris.DiscreteO.mk q_old)) ~~>
      ((1 : _root_.Iris.Qp), _root_.Iris.toAgree (_root_.Iris.DiscreteO.mk (1 : _root_.Iris.Qp))) := by
    refine _root_.Iris.Update.discrete.mpr fun mz hv => ?_
    match mz with
    | none => exact ⟨show (1 : _root_.Iris.Qp).val ≤ 1 from by decide, _root_.Iris.Agree.toAgree_valid⟩
    | some z =>
      have hv1 : ((1 : _root_.Iris.Qp) + z.1).val ≤ 1 := hv.1
      exact absurd hv1 (by have := z.1.2; have : (1 : _root_.Iris.Qp).val = 1 := rfl; grind)
  iapply (_root_.Iris.iOwn_update (E := M.mutexParkElem) (_root_.Iris.Update.option _ _ hupd_inner)) $$ H

theorem mutexPark_unpark {γ_pk : _root_.Iris.GName} {q_p1 q_p2 q_idle : _root_.Iris.Qp} :
    ⊢@{IProp GF} mutexPark γ_pk (1 : _root_.Iris.Qp).half q_p1 -∗
      mutexPark γ_pk (1 : _root_.Iris.Qp).half q_p2 ==∗
      mutexPark γ_pk 1 q_idle := by
  iintro H1 H2
  icases mutexPark_agree $$ H1 H2 with %heq
  subst heq
  ihave H1_full : mutexPark (GF := GF) γ_pk 1 q_p1 $$ [H1 H2]
  · have hpk_comb := mutexPark_combine (GF := GF) (γ_pk := γ_pk)
      (q_f1 := (1 : _root_.Iris.Qp).half) (q_f2 := (1 : _root_.Iris.Qp).half) (q_p := q_p1)
    rw [_root_.Iris.Qp.half_add_half] at hpk_comb
    iapply hpk_comb; iframe H1 H2
  unfold mutexPark
  have hupd_inner : ((1 : _root_.Iris.Qp), _root_.Iris.toAgree (_root_.Iris.DiscreteO.mk q_p1)) ~~>
      ((1 : _root_.Iris.Qp), _root_.Iris.toAgree (_root_.Iris.DiscreteO.mk q_idle)) := by
    refine _root_.Iris.Update.discrete.mpr fun mz hv => ?_
    match mz with
    | none => exact ⟨show (1 : _root_.Iris.Qp).val ≤ 1 from by decide, _root_.Iris.Agree.toAgree_valid⟩
    | some z =>
      have hv1 : ((1 : _root_.Iris.Qp) + z.1).val ≤ 1 := hv.1
      exact absurd hv1 (by have := z.1.2; have : (1 : _root_.Iris.Qp).val = 1 := rfl; grind)
  have hupd :
      (some ((1 : _root_.Iris.Qp), _root_.Iris.toAgree (_root_.Iris.DiscreteO.mk q_p1)) :
        MutexParkF.ap (IProp GF)) ~~>
      (some ((1 : _root_.Iris.Qp), _root_.Iris.toAgree (_root_.Iris.DiscreteO.mk q_idle)) :
        MutexParkF.ap (IProp GF)) :=
    _root_.Iris.Update.option _ _ hupd_inner
  iapply (_root_.Iris.iOwn_update (E := M.mutexParkElem) hupd) $$ H1_full

/-! ### `Mutex3State` Ghost Lemmas (`mutex3RdReg`, `mutex3Model`, `mutex3LockFlag`) -/

def mutex3RdReg (mid γ_rd : _root_.Iris.GName) : IProp GF :=
  _root_.Iris.iOwn (E := M.mutex3StateElem) mid
    ((some (_root_.Iris.toAgree (_root_.Iris.DiscreteO.mk γ_rd)), (none, none)) : Mutex3StateF.ap (IProp GF))

def mutex3Model (mid : _root_.Iris.GName) (q : _root_.Iris.Qp) (dv : LLBCSharp.DataVal × Int) :
    IProp GF :=
  _root_.Iris.iOwn (E := M.mutex3StateElem) mid
    ((none, (some (_root_.Iris.DFracAgree.Frac.mk (A := _root_.Iris.DiscreteO (LLBCSharp.DataVal × Int)) q ⟨dv⟩), none)) :
      Mutex3StateF.ap (IProp GF))

def mutex3LockFlag (mid : _root_.Iris.GName) (q : _root_.Iris.Qp) (locked : Bool) : IProp GF :=
  _root_.Iris.iOwn (E := M.mutex3StateElem) mid
    ((none, (none, some (_root_.Iris.DFracAgree.Frac.mk (A := _root_.Iris.DiscreteO Bool) q ⟨locked⟩))) :
      Mutex3StateF.ap (IProp GF))

instance instTimelessMutex3RdReg (mid γ_rd : _root_.Iris.GName) :
    BI.Timeless (PROP := IProp GF) (mutex3RdReg mid γ_rd) := by
  unfold mutex3RdReg; infer_instance

instance instPersistentMutex3RdReg (mid γ_rd : _root_.Iris.GName) :
    BI.Persistent (PROP := IProp GF) (mutex3RdReg mid γ_rd) := by
  unfold mutex3RdReg; infer_instance

instance instTimelessMutex3Model (mid : _root_.Iris.GName) (q : _root_.Iris.Qp)
    (dv : LLBCSharp.DataVal × Int) :
    BI.Timeless (PROP := IProp GF) (mutex3Model mid q dv) := by
  unfold mutex3Model; infer_instance

instance instTimelessMutex3LockFlag (mid : _root_.Iris.GName) (q : _root_.Iris.Qp)
    (locked : Bool) :
    BI.Timeless (PROP := IProp GF) (mutex3LockFlag mid q locked) := by
  unfold mutex3LockFlag; infer_instance

instance instFractionalMutex3Model (mid : _root_.Iris.GName) (dv : LLBCSharp.DataVal × Int) :
    Fractional (PROP := IProp GF) (fun q => mutex3Model mid q dv) where
  fractional p q := by
    unfold mutex3Model
    refine .trans ?_ _root_.Iris.iOwn_op
    refine BIBase.BiEntails.of_eq (congrArg (_root_.Iris.iOwn (E := M.mutex3StateElem) mid) ?_)
    have hm := _root_.Iris.DFracAgree.Frac.mk_op
      (A := _root_.Iris.DiscreteO (LLBCSharp.DataVal × Int)) (q₁ := p) (q₂ := q)
      (a := ({ car := dv } : _root_.Iris.DiscreteO (LLBCSharp.DataVal × Int)))
    show (none, (some (_root_.Iris.DFracAgree.Frac.mk (A := _root_.Iris.DiscreteO (LLBCSharp.DataVal × Int))
        (p + q) ({ car := dv } : _root_.Iris.DiscreteO (LLBCSharp.DataVal × Int))), none)) =
      ((none : Option (_root_.Iris.Agree (_root_.Iris.DiscreteO _root_.Iris.GName))) • none,
        (some (_root_.Iris.DFracAgree.Frac.mk (A := _root_.Iris.DiscreteO (LLBCSharp.DataVal × Int))
            p ({ car := dv } : _root_.Iris.DiscreteO (LLBCSharp.DataVal × Int)) •
          _root_.Iris.DFracAgree.Frac.mk (A := _root_.Iris.DiscreteO (LLBCSharp.DataVal × Int))
            q ({ car := dv } : _root_.Iris.DiscreteO (LLBCSharp.DataVal × Int))),
         (none : Option (_root_.Iris.DFracAgree.DFracAgreeR (_root_.Iris.DiscreteO Bool))) • none))
    rw [← hm]; rfl

instance instAsFractionalMutex3Model (mid : _root_.Iris.GName) (q : _root_.Iris.Qp)
    (dv : LLBCSharp.DataVal × Int) :
    AsFractional (PROP := IProp GF) (mutex3Model mid q dv) ioΦ
      (fun p => mutex3Model mid p dv) ioq q :=
  fractional_as_fractional (Φ := fun p => mutex3Model mid p dv) q

instance instFractionalMutex3LockFlag (mid : _root_.Iris.GName) (locked : Bool) :
    Fractional (PROP := IProp GF) (fun q => mutex3LockFlag mid q locked) where
  fractional p q := by
    unfold mutex3LockFlag
    refine .trans ?_ _root_.Iris.iOwn_op
    refine BIBase.BiEntails.of_eq (congrArg (_root_.Iris.iOwn (E := M.mutex3StateElem) mid) ?_)
    have hm := _root_.Iris.DFracAgree.Frac.mk_op
      (A := _root_.Iris.DiscreteO Bool) (q₁ := p) (q₂ := q)
      (a := ({ car := locked } : _root_.Iris.DiscreteO Bool))
    show (none, (none, some (_root_.Iris.DFracAgree.Frac.mk (A := _root_.Iris.DiscreteO Bool)
        (p + q) ({ car := locked } : _root_.Iris.DiscreteO Bool)))) =
      ((none : Option (_root_.Iris.Agree (_root_.Iris.DiscreteO _root_.Iris.GName))) • none,
        ((none : Option (_root_.Iris.DFracAgree.DFracAgreeR (_root_.Iris.DiscreteO (LLBCSharp.DataVal × Int)))) • none,
         some (_root_.Iris.DFracAgree.Frac.mk (A := _root_.Iris.DiscreteO Bool)
            p ({ car := locked } : _root_.Iris.DiscreteO Bool) •
          _root_.Iris.DFracAgree.Frac.mk (A := _root_.Iris.DiscreteO Bool)
            q ({ car := locked } : _root_.Iris.DiscreteO Bool))))
    rw [← hm]; rfl

instance instAsFractionalMutex3LockFlag (mid : _root_.Iris.GName) (q : _root_.Iris.Qp)
    (locked : Bool) :
    AsFractional (PROP := IProp GF) (mutex3LockFlag mid q locked) ioΦ
      (fun p => mutex3LockFlag mid p locked) ioq q :=
  fractional_as_fractional (Φ := fun p => mutex3LockFlag mid p locked) q

theorem mutex3Model_alloc (γ_rd : _root_.Iris.GName) (dv : LLBCSharp.DataVal × Int) :
    ⊢@{IProp GF} |==> ∃ mid : _root_.Iris.GName,
      mutex3RdReg mid γ_rd ∗
      mutex3Model mid (1 : _root_.Iris.Qp).half dv ∗
      mutex3Model mid (1 : _root_.Iris.Qp).half dv ∗
      mutex3LockFlag mid (1 : _root_.Iris.Qp).half false ∗
      mutex3LockFlag mid (1 : _root_.Iris.Qp).half false := by
  let a_reg : Mutex3StateF.ap (IProp GF) :=
    (some (_root_.Iris.toAgree (_root_.Iris.DiscreteO.mk γ_rd)), (none, none))
  let a_m : _root_.Iris.DFracAgree.DFracAgreeR (_root_.Iris.DiscreteO (LLBCSharp.DataVal × Int)) :=
    _root_.Iris.DFracAgree.Frac.mk (A := _root_.Iris.DiscreteO (LLBCSharp.DataVal × Int))
      (1 : _root_.Iris.Qp).half ⟨dv⟩
  let a_1 : Mutex3StateF.ap (IProp GF) := (none, (some a_m, none))
  let a_f : _root_.Iris.DFracAgree.DFracAgreeR (_root_.Iris.DiscreteO Bool) :=
    _root_.Iris.DFracAgree.Frac.mk (A := _root_.Iris.DiscreteO Bool) (1 : _root_.Iris.Qp).half ⟨false⟩
  let a_2 : Mutex3StateF.ap (IProp GF) := (none, (none, some a_f))
  have hop_m : a_m • a_m =
      _root_.Iris.DFracAgree.Frac.mk (A := _root_.Iris.DiscreteO (LLBCSharp.DataVal × Int)) (1 : _root_.Iris.Qp) ⟨dv⟩ := by
    rw [← _root_.Iris.DFracAgree.Frac.mk_op, _root_.Iris.Qp.half_add_half]
  have hop_f : a_f • a_f =
      _root_.Iris.DFracAgree.Frac.mk (A := _root_.Iris.DiscreteO Bool) (1 : _root_.Iris.Qp) ⟨false⟩ := by
    rw [← _root_.Iris.DFracAgree.Frac.mk_op, _root_.Iris.Qp.half_add_half]
  have hv : ✓ (a_reg • ((a_1 • a_1) • (a_2 • a_2))) := by
    change ✓ (some (_root_.Iris.toAgree (_root_.Iris.DiscreteO.mk γ_rd)), (some (a_m • a_m), some (a_f • a_f)))
    rw [hop_m, hop_f]
    exact ⟨_root_.Iris.Agree.toAgree_valid,
      ⟨⟨_root_.Iris.DFrac.valid_own_one, _root_.Iris.Agree.toAgree_valid⟩,
       ⟨_root_.Iris.DFrac.valid_own_one, _root_.Iris.Agree.toAgree_valid⟩⟩⟩
  imod (_root_.Iris.iOwn_alloc (E := M.mutex3StateElem) (a_reg • ((a_1 • a_1) • (a_2 • a_2))) hv)
    with ⟨%mid, Hown⟩
  imodintro
  iexists mid
  icases (_root_.Iris.iOwn_op (E := M.mutex3StateElem)).mp $$ Hown with ⟨Hreg, Hrest⟩
  icases (_root_.Iris.iOwn_op (E := M.mutex3StateElem)).mp $$ Hrest with ⟨Hm, Hf⟩
  icases (_root_.Iris.iOwn_op (E := M.mutex3StateElem)).mp $$ Hm with ⟨Hm1, Hm2⟩
  icases (_root_.Iris.iOwn_op (E := M.mutex3StateElem)).mp $$ Hf with ⟨Hf1, Hf2⟩
  unfold mutex3RdReg mutex3Model mutex3LockFlag
  iframe Hreg Hm1 Hm2 Hf1 Hf2

theorem mutex3RdReg_agree {mid γ_rd₁ γ_rd₂ : _root_.Iris.GName} :
    ⊢@{IProp GF} mutex3RdReg mid γ_rd₁ -∗ mutex3RdReg mid γ_rd₂ -∗ ⌜γ_rd₁ = γ_rd₂⌝ := by
  unfold mutex3RdReg
  iintro H1 H2
  ihave %hv := (_root_.Iris.iOwn_cmraValid_op (E := M.mutex3StateElem) (γ := mid)) $$ [$H1 $H2]
  ipureintro
  exact _root_.Iris.DiscreteO.eqv_inj
    (_root_.Iris.Agree.toAgree_inj (_root_.Iris.Agree.op_inv hv.1))

theorem mutex3Model_valid {mid : _root_.Iris.GName} {q₁ q₂ : _root_.Iris.Qp}
    {dv₁ dv₂ : LLBCSharp.DataVal × Int} :
    ⊢@{IProp GF} mutex3Model mid q₁ dv₁ -∗ mutex3Model mid q₂ dv₂ -∗
      ⌜(q₁ + q₂).val ≤ 1 ∧ dv₁ = dv₂⌝ := by
  unfold mutex3Model
  iintro H1 H2
  ihave %hv := (_root_.Iris.iOwn_cmraValid_op (E := M.mutex3StateElem) (γ := mid)) $$ [$H1 $H2]
  ipureintro
  obtain ⟨hle, heq⟩ := (_root_.Iris.DFracAgree.Frac.op_valid).mp hv.2.1
  exact ⟨hle, congrArg _root_.Iris.DiscreteO.car heq⟩

theorem mutex3Model_agree {mid : _root_.Iris.GName} {q₁ q₂ : _root_.Iris.Qp}
    {dv₁ dv₂ : LLBCSharp.DataVal × Int} :
    ⊢@{IProp GF} mutex3Model mid q₁ dv₁ -∗ mutex3Model mid q₂ dv₂ -∗ ⌜dv₁ = dv₂⌝ := by
  iintro H1 H2
  icases mutex3Model_valid $$ H1 H2 with ⟨-, $⟩

theorem mutex3Model_gt_one_false {mid : _root_.Iris.GName} {q₁ q₂ : _root_.Iris.Qp}
    {dv₁ dv₂ : LLBCSharp.DataVal × Int} (hgt : 1 < (q₁ + q₂).val) :
    ⊢@{IProp GF} mutex3Model mid q₁ dv₁ -∗ mutex3Model mid q₂ dv₂ -∗ False := by
  iintro H1 H2
  icases mutex3Model_valid $$ H1 H2 with ⟨%hle, -⟩
  exact absurd hle (by grind)

theorem mutex3Model_update {mid : _root_.Iris.GName} {q₁ q₂ : _root_.Iris.Qp}
    (hq : q₁ + q₂ = 1) {dv₁ dv₂ : LLBCSharp.DataVal × Int} (dv' : LLBCSharp.DataVal × Int) :
    ⊢@{IProp GF} mutex3Model mid q₁ dv₁ -∗ mutex3Model mid q₂ dv₂ ==∗
      mutex3Model mid q₁ dv' ∗ mutex3Model mid q₂ dv' := by
  unfold mutex3Model
  iintro H1 H2
  have hupd_frac := _root_.Iris.DFracAgree.Frac.update₂
    (A := _root_.Iris.DiscreteO (LLBCSharp.DataVal × Int)) (a₁ := ⟨dv₁⟩) (a₂ := ⟨dv₂⟩) (a' := ⟨dv'⟩) hq
  have hupd :
      ((none, (some (_root_.Iris.DFracAgree.Frac.mk (A := _root_.Iris.DiscreteO (LLBCSharp.DataVal × Int)) q₁ ⟨dv₁⟩), none)) •
        (none, (some (_root_.Iris.DFracAgree.Frac.mk (A := _root_.Iris.DiscreteO (LLBCSharp.DataVal × Int)) q₂ ⟨dv₂⟩), none)) :
        Mutex3StateF.ap (IProp GF)) ~~>
      ((none, (some (_root_.Iris.DFracAgree.Frac.mk (A := _root_.Iris.DiscreteO (LLBCSharp.DataVal × Int)) q₁ ⟨dv'⟩), none)) •
        (none, (some (_root_.Iris.DFracAgree.Frac.mk (A := _root_.Iris.DiscreteO (LLBCSharp.DataVal × Int)) q₂ ⟨dv'⟩), none)) :
        Mutex3StateF.ap (IProp GF)) := by
    refine _root_.Iris.Update.discrete.mpr fun mz hv => ?_
    have hvd := _root_.Iris.Update.discrete.mp hupd_frac
    rcases mz with _ | ⟨z1, ⟨mz2, z3⟩⟩
    · exact ⟨trivial, ⟨hvd none hv.2.1, hv.2.2⟩⟩
    · refine ⟨hv.1, ⟨?_, hv.2.2⟩⟩
      cases mz2 with
      | none => exact hvd none (by exact hv.2.1)
      | some z2' => exact hvd (some z2') (by exact hv.2.1)
  imod (_root_.Iris.iOwn_update_op (E := M.mutex3StateElem) hupd) $$ [H1 H2] with H'
  · iframe H1 H2
  imodintro
  icases (_root_.Iris.iOwn_op (E := M.mutex3StateElem)).mp $$ H' with ⟨H1', H2'⟩
  iframe H1' H2'

theorem mutex3LockFlag_valid {mid : _root_.Iris.GName} {q₁ q₂ : _root_.Iris.Qp}
    {b₁ b₂ : Bool} :
    ⊢@{IProp GF} mutex3LockFlag mid q₁ b₁ -∗ mutex3LockFlag mid q₂ b₂ -∗
      ⌜(q₁ + q₂).val ≤ 1 ∧ b₁ = b₂⌝ := by
  unfold mutex3LockFlag
  iintro H1 H2
  ihave %hv := (_root_.Iris.iOwn_cmraValid_op (E := M.mutex3StateElem) (γ := mid)) $$ [$H1 $H2]
  ipureintro
  obtain ⟨hle, heq⟩ := (_root_.Iris.DFracAgree.Frac.op_valid).mp hv.2.2
  exact ⟨hle, congrArg _root_.Iris.DiscreteO.car heq⟩

theorem mutex3LockFlag_agree {mid : _root_.Iris.GName} {q₁ q₂ : _root_.Iris.Qp}
    {b₁ b₂ : Bool} :
    ⊢@{IProp GF} mutex3LockFlag mid q₁ b₁ -∗ mutex3LockFlag mid q₂ b₂ -∗ ⌜b₁ = b₂⌝ := by
  iintro H1 H2
  icases mutex3LockFlag_valid $$ H1 H2 with ⟨-, $⟩

theorem mutex3LockFlag_update {mid : _root_.Iris.GName} {q₁ q₂ : _root_.Iris.Qp}
    (hq : q₁ + q₂ = 1) {b₁ b₂ : Bool} (b' : Bool) :
    ⊢@{IProp GF} mutex3LockFlag mid q₁ b₁ -∗ mutex3LockFlag mid q₂ b₂ ==∗
      mutex3LockFlag mid q₁ b' ∗ mutex3LockFlag mid q₂ b' := by
  unfold mutex3LockFlag
  iintro H1 H2
  have hupd_frac := _root_.Iris.DFracAgree.Frac.update₂
    (A := _root_.Iris.DiscreteO Bool) (a₁ := ⟨b₁⟩) (a₂ := ⟨b₂⟩) (a' := ⟨b'⟩) hq
  have hupd :
      ((none, (none, some (_root_.Iris.DFracAgree.Frac.mk (A := _root_.Iris.DiscreteO Bool) q₁ ⟨b₁⟩))) •
        (none, (none, some (_root_.Iris.DFracAgree.Frac.mk (A := _root_.Iris.DiscreteO Bool) q₂ ⟨b₂⟩))) :
        Mutex3StateF.ap (IProp GF)) ~~>
      ((none, (none, some (_root_.Iris.DFracAgree.Frac.mk (A := _root_.Iris.DiscreteO Bool) q₁ ⟨b'⟩))) •
        (none, (none, some (_root_.Iris.DFracAgree.Frac.mk (A := _root_.Iris.DiscreteO Bool) q₂ ⟨b'⟩))) :
        Mutex3StateF.ap (IProp GF)) := by
    refine _root_.Iris.Update.discrete.mpr fun mz hv => ?_
    have hvd := _root_.Iris.Update.discrete.mp hupd_frac
    rcases mz with _ | ⟨z1, ⟨z2, mz3⟩⟩
    · exact ⟨trivial, ⟨trivial, hvd none hv.2.2⟩⟩
    · refine ⟨hv.1, ⟨hv.2.1, ?_⟩⟩
      cases mz3 with
      | none => exact hvd none (by exact hv.2.2)
      | some z3' => exact hvd (some z3') (by exact hv.2.2)
  imod (_root_.Iris.iOwn_update_op (E := M.mutex3StateElem) hupd) $$ [H1 H2] with H'
  · iframe H1 H2
  imodintro
  icases (_root_.Iris.iOwn_op (E := M.mutex3StateElem)).mp $$ H' with ⟨H1', H2'⟩
  iframe H1' H2'

/-! ### `MutexGuard` Registry & Model Ghost Lemmas (`mutexGuardReg`, `mutexGuardModel`) -/

def mutexGuardReg (mgid : _root_.Iris.GName) (v : MutexGuardRegVal) : IProp GF :=
  _root_.Iris.iOwn (E := M.mutexGuardStateElem) mgid
    ((some (_root_.Iris.toAgree (_root_.Iris.DiscreteO.mk v)), none) : MutexGuardStateF.ap (IProp GF))

def mutexGuardModel (mgid : _root_.Iris.GName) (q : _root_.Iris.Qp) (dv : LLBCSharp.DataVal) :
    IProp GF :=
  _root_.Iris.iOwn (E := M.mutexGuardStateElem) mgid
    ((none, some (_root_.Iris.DFracAgree.Frac.mk (A := _root_.Iris.DiscreteO LLBCSharp.DataVal) q ⟨dv⟩)) :
      MutexGuardStateF.ap (IProp GF))

instance instTimelessMutexGuardReg (mgid : _root_.Iris.GName) (v : MutexGuardRegVal) :
    BI.Timeless (PROP := IProp GF) (mutexGuardReg mgid v) := by
  unfold mutexGuardReg; infer_instance

instance instPersistentMutexGuardReg (mgid : _root_.Iris.GName) (v : MutexGuardRegVal) :
    BI.Persistent (PROP := IProp GF) (mutexGuardReg mgid v) := by
  unfold mutexGuardReg; infer_instance

instance instTimelessMutexGuardModel (mgid : _root_.Iris.GName) (q : _root_.Iris.Qp)
    (dv : LLBCSharp.DataVal) :
    BI.Timeless (PROP := IProp GF) (mutexGuardModel mgid q dv) := by
  unfold mutexGuardModel; infer_instance

instance instFractionalMutexGuardModel (mgid : _root_.Iris.GName) (dv : LLBCSharp.DataVal) :
    Fractional (PROP := IProp GF) (fun q => mutexGuardModel mgid q dv) where
  fractional p q := by
    unfold mutexGuardModel
    refine .trans ?_ _root_.Iris.iOwn_op
    refine BIBase.BiEntails.of_eq (congrArg (_root_.Iris.iOwn (E := M.mutexGuardStateElem) mgid) ?_)
    have hnone : (none : Option (_root_.Iris.Agree (_root_.Iris.DiscreteO MutexGuardRegVal))) =
        (none : Option (_root_.Iris.Agree (_root_.Iris.DiscreteO MutexGuardRegVal))) • none := rfl
    have hm := _root_.Iris.DFracAgree.Frac.mk_op
      (A := _root_.Iris.DiscreteO LLBCSharp.DataVal) (q₁ := p) (q₂ := q)
      (a := ({ car := dv } : _root_.Iris.DiscreteO LLBCSharp.DataVal))
    show (none, some (_root_.Iris.DFracAgree.Frac.mk (A := _root_.Iris.DiscreteO LLBCSharp.DataVal)
        (p + q) ({ car := dv } : _root_.Iris.DiscreteO LLBCSharp.DataVal))) =
      ((none : Option (_root_.Iris.Agree (_root_.Iris.DiscreteO MutexGuardRegVal))) • none,
        some (_root_.Iris.DFracAgree.Frac.mk (A := _root_.Iris.DiscreteO LLBCSharp.DataVal)
            p ({ car := dv } : _root_.Iris.DiscreteO LLBCSharp.DataVal) •
          _root_.Iris.DFracAgree.Frac.mk (A := _root_.Iris.DiscreteO LLBCSharp.DataVal)
            q ({ car := dv } : _root_.Iris.DiscreteO LLBCSharp.DataVal)))
    rw [← hm]; rfl

instance instAsFractionalMutexGuardModel (mgid : _root_.Iris.GName) (q : _root_.Iris.Qp)
    (dv : LLBCSharp.DataVal) :
    AsFractional (PROP := IProp GF) (mutexGuardModel mgid q dv) ioΦ
      (fun p => mutexGuardModel mgid p dv) ioq q :=
  fractional_as_fractional (Φ := fun p => mutexGuardModel mgid p dv) q

theorem mutexGuardState_alloc (v : MutexGuardRegVal) (dv : LLBCSharp.DataVal) :
    ⊢@{IProp GF} |==> ∃ mgid : _root_.Iris.GName,
      mutexGuardReg mgid v ∗
      mutexGuardModel mgid (1 : _root_.Iris.Qp).half dv ∗
      mutexGuardModel mgid (1 : _root_.Iris.Qp).half dv := by
  let a_reg : MutexGuardStateF.ap (IProp GF) :=
    (some (_root_.Iris.toAgree (_root_.Iris.DiscreteO.mk v)), none)
  let a_m : _root_.Iris.DFracAgree.DFracAgreeR (_root_.Iris.DiscreteO LLBCSharp.DataVal) :=
    _root_.Iris.DFracAgree.Frac.mk (A := _root_.Iris.DiscreteO LLBCSharp.DataVal)
      (1 : _root_.Iris.Qp).half ⟨dv⟩
  let a_1 : MutexGuardStateF.ap (IProp GF) := (none, some a_m)
  have hop_m : a_m • a_m =
      _root_.Iris.DFracAgree.Frac.mk (A := _root_.Iris.DiscreteO LLBCSharp.DataVal) (1 : _root_.Iris.Qp) ⟨dv⟩ := by
    rw [← _root_.Iris.DFracAgree.Frac.mk_op, _root_.Iris.Qp.half_add_half]
  have hv : ✓ (a_reg • (a_1 • a_1)) := by
    change ✓ (some (_root_.Iris.toAgree (_root_.Iris.DiscreteO.mk v)), some (a_m • a_m))
    rw [hop_m]
    exact ⟨_root_.Iris.Agree.toAgree_valid, ⟨_root_.Iris.DFrac.valid_own_one, _root_.Iris.Agree.toAgree_valid⟩⟩
  imod (_root_.Iris.iOwn_alloc (E := M.mutexGuardStateElem) (a_reg • (a_1 • a_1)) hv) with ⟨%mgid, Hown⟩
  imodintro
  iexists mgid
  icases (_root_.Iris.iOwn_op (E := M.mutexGuardStateElem)).mp $$ Hown with ⟨Hreg, Hm⟩
  icases (_root_.Iris.iOwn_op (E := M.mutexGuardStateElem)).mp $$ Hm with ⟨Hm1, Hm2⟩
  unfold mutexGuardReg mutexGuardModel
  iframe Hreg Hm1 Hm2

theorem mutexGuardReg_agree {mgid : _root_.Iris.GName} {v₁ v₂ : MutexGuardRegVal} :
    ⊢@{IProp GF} mutexGuardReg mgid v₁ -∗ mutexGuardReg mgid v₂ -∗ ⌜v₁ = v₂⌝ := by
  unfold mutexGuardReg
  iintro H1 H2
  ihave %hv := (_root_.Iris.iOwn_cmraValid_op (E := M.mutexGuardStateElem) (γ := mgid)) $$ [$H1 $H2]
  ipureintro
  exact _root_.Iris.DiscreteO.eqv_inj
    (_root_.Iris.Agree.toAgree_inj (_root_.Iris.Agree.op_inv hv.1))

theorem mutexGuardModel_valid {mgid : _root_.Iris.GName} {q₁ q₂ : _root_.Iris.Qp}
    {dv₁ dv₂ : LLBCSharp.DataVal} :
    ⊢@{IProp GF} mutexGuardModel mgid q₁ dv₁ -∗ mutexGuardModel mgid q₂ dv₂ -∗
      ⌜(q₁ + q₂).val ≤ 1 ∧ dv₁ = dv₂⌝ := by
  unfold mutexGuardModel
  iintro H1 H2
  ihave %hv := (_root_.Iris.iOwn_cmraValid_op (E := M.mutexGuardStateElem) (γ := mgid)) $$ [$H1 $H2]
  ipureintro
  obtain ⟨hle, heq⟩ := (_root_.Iris.DFracAgree.Frac.op_valid).mp hv.2
  exact ⟨hle, congrArg _root_.Iris.DiscreteO.car heq⟩

theorem mutexGuardModel_agree {mgid : _root_.Iris.GName} {q₁ q₂ : _root_.Iris.Qp}
    {dv₁ dv₂ : LLBCSharp.DataVal} :
    ⊢@{IProp GF} mutexGuardModel mgid q₁ dv₁ -∗ mutexGuardModel mgid q₂ dv₂ -∗ ⌜dv₁ = dv₂⌝ := by
  iintro H1 H2
  icases mutexGuardModel_valid $$ H1 H2 with ⟨-, $⟩

theorem mutexGuardModel_gt_one_false {mgid : _root_.Iris.GName} {q₁ q₂ : _root_.Iris.Qp}
    {dv₁ dv₂ : LLBCSharp.DataVal} (hgt : 1 < (q₁ + q₂).val) :
    ⊢@{IProp GF} mutexGuardModel mgid q₁ dv₁ -∗ mutexGuardModel mgid q₂ dv₂ -∗ False := by
  iintro H1 H2
  icases mutexGuardModel_valid $$ H1 H2 with ⟨%hle, -⟩
  exact absurd hle (by grind)

theorem mutexGuardModel_update {mgid : _root_.Iris.GName} {q₁ q₂ : _root_.Iris.Qp}
    (hq : q₁ + q₂ = 1) {dv₁ dv₂ : LLBCSharp.DataVal} (dv' : LLBCSharp.DataVal) :
    ⊢@{IProp GF} mutexGuardModel mgid q₁ dv₁ -∗ mutexGuardModel mgid q₂ dv₂ ==∗
      mutexGuardModel mgid q₁ dv' ∗ mutexGuardModel mgid q₂ dv' := by
  unfold mutexGuardModel
  iintro H1 H2
  have hupd_frac := _root_.Iris.DFracAgree.Frac.update₂
    (A := _root_.Iris.DiscreteO LLBCSharp.DataVal) (a₁ := ⟨dv₁⟩) (a₂ := ⟨dv₂⟩) (a' := ⟨dv'⟩) hq
  have hupd :
      ((none, some (_root_.Iris.DFracAgree.Frac.mk (A := _root_.Iris.DiscreteO LLBCSharp.DataVal) q₁ ⟨dv₁⟩)) •
        (none, some (_root_.Iris.DFracAgree.Frac.mk (A := _root_.Iris.DiscreteO LLBCSharp.DataVal) q₂ ⟨dv₂⟩)) :
        MutexGuardStateF.ap (IProp GF)) ~~>
      ((none, some (_root_.Iris.DFracAgree.Frac.mk (A := _root_.Iris.DiscreteO LLBCSharp.DataVal) q₁ ⟨dv'⟩)) •
        (none, some (_root_.Iris.DFracAgree.Frac.mk (A := _root_.Iris.DiscreteO LLBCSharp.DataVal) q₂ ⟨dv'⟩)) :
        MutexGuardStateF.ap (IProp GF)) := by
    refine _root_.Iris.Update.discrete.mpr fun mz hv => ?_
    have hvd := _root_.Iris.Update.discrete.mp hupd_frac
    rcases mz with _ | ⟨z1, _ | z2'⟩
    · exact ⟨trivial, hvd none hv.2⟩
    · refine ⟨hv.1, ?_⟩
      exact hvd none (by exact hv.2)
    · refine ⟨hv.1, ?_⟩
      exact hvd (some z2') (by exact hv.2)
  imod (_root_.Iris.iOwn_update_op (E := M.mutexGuardStateElem) hupd) $$ [H1 H2] with H'
  · iframe H1 H2
  imodintro
  icases (_root_.Iris.iOwn_op (E := M.mutexGuardStateElem)).mp $$ H' with ⟨H1', H2'⟩
  iframe H1' H2'

def mutexGuardShrVal (γ_sv : _root_.Iris.GName) (p : PL.Addr × LLBC.Val × LLBCSharp.DataVal) : IProp GF :=
  _root_.Iris.iOwn (E := M.mutexGuardShrValElem) γ_sv
    (some (_root_.Iris.toAgree (_root_.Iris.DiscreteO.mk p)) : MutexGuardShrValF.ap (IProp GF))

instance instTimelessMutexGuardShrVal (γ_sv : _root_.Iris.GName)
    (p : PL.Addr × LLBC.Val × LLBCSharp.DataVal) :
    BI.Timeless (PROP := IProp GF) (mutexGuardShrVal γ_sv p) := by
  unfold mutexGuardShrVal; infer_instance

instance instPersistentMutexGuardShrVal (γ_sv : _root_.Iris.GName)
    (p : PL.Addr × LLBC.Val × LLBCSharp.DataVal) :
    BI.Persistent (PROP := IProp GF) (mutexGuardShrVal γ_sv p) := by
  unfold mutexGuardShrVal; infer_instance

theorem mutexGuardShrVal_alloc (p : PL.Addr × LLBC.Val × LLBCSharp.DataVal) :
    ⊢@{IProp GF} |==> ∃ γ_sv : _root_.Iris.GName, mutexGuardShrVal γ_sv p := by
  let a : MutexGuardShrValF.ap (IProp GF) :=
    some (_root_.Iris.toAgree (_root_.Iris.DiscreteO.mk p))
  imod (_root_.Iris.iOwn_alloc (E := M.mutexGuardShrValElem) a _root_.Iris.Agree.toAgree_valid) with ⟨%γ_sv, H⟩
  imodintro; iexists γ_sv; unfold mutexGuardShrVal; iexact H

theorem mutexGuardShrVal_agree {γ_sv : _root_.Iris.GName}
    {p₁ p₂ : PL.Addr × LLBC.Val × LLBCSharp.DataVal} :
    ⊢@{IProp GF} mutexGuardShrVal γ_sv p₁ -∗ mutexGuardShrVal γ_sv p₂ -∗ ⌜p₁ = p₂⌝ := by
  unfold mutexGuardShrVal
  iintro H1 H2
  ihave %hv := (_root_.Iris.iOwn_cmraValid_op (E := M.mutexGuardShrValElem) (γ := γ_sv)) $$ [$H1 $H2]
  ipureintro
  exact _root_.Iris.DiscreteO.eqv_inj
    (_root_.Iris.Agree.toAgree_inj (_root_.Iris.Agree.op_inv hv))

end GhostLemmas

end AdtSpecAndGhost

/-! ## Section 2: 3-State `Mutex<T>` & `MutexGuard<'a, T>` Semantic ADT Entries -/

section SemanticAdt

private theorem libSyncN_sub_syncN_idx (k mid : Nat) :
    ↑((LLBC.Iris.libSyncN .@ k) .@ mid) ⊆ (↑LLBC.Iris.syncN : CoPset) :=
  CoPset.subseteq_trans (nclose_subseteq _ _)
    (CoPset.subseteq_trans (nclose_subseteq _ _) LLBC.Iris.libSyncN_sub_syncN)

private theorem libSyncN_0_disj_pcellN (mid : Nat) (cid : LLBC.CellId) :
    (↑((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid) : CoPset) ## (↑(LLBC.Iris.pcellN .@ cid) : CoPset) := by
  have hns : (↑LLBC.Iris.libSyncN : CoPset) ## (↑LLBC.Iris.pcellN : CoPset) :=
    fun x ⟨hl, hp⟩ => LLBC.Iris.pcellN_disj_libSyncN x ⟨hp, hl⟩
  intro x ⟨hx0, hxp⟩
  exact hns x ⟨nclose_subseteq _ _ x (nclose_subseteq _ _ x hx0), nclose_subseteq _ _ x hxp⟩

private theorem libSyncN_1_disj_0 (mgid mid : Nat) :
    (↑((LLBC.Iris.libSyncN .@ (1 : Nat)) .@ mgid) : CoPset) ##
      (↑((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid) : CoPset) := by
  have hdisj : (LLBC.Iris.libSyncN .@ (1 : Nat)) ## (LLBC.Iris.libSyncN .@ (0 : Nat)) :=
    ndot_ne_disjoint LLBC.Iris.libSyncN (by decide)
  intro x ⟨hx1, hx0⟩
  exact hdisj x ⟨nclose_subseteq _ _ x hx1, nclose_subseteq _ _ x hx0⟩

/-- Singleton guard map `{mgid ↦ ()}`. -/
def singletonGuardMap (mgid : _root_.Iris.GName) : NatMapF Unit :=
  _root_.Iris.Std.PartialMap.insert (_root_.Iris.Std.PartialMap.empty : NatMapF Unit) mgid ()

theorem singletonGuardMap_get_eq (mgid : _root_.Iris.GName) :
    _root_.Iris.Std.PartialMap.get? (M := NatMapF) (singletonGuardMap mgid) mgid = some () :=
  _root_.Iris.Std.LawfulPartialMap.get?_insert_eq (M := NatMapF) rfl

def userAmgN : Namespace := LLBC.Iris.syncN .@ "user_amg"

private theorem userAmgN_sub_syncN (mid : Nat) :
    ↑(userAmgN .@ mid) ⊆ (↑LLBC.Iris.syncN : CoPset) :=
  CoPset.subseteq_trans (nclose_subseteq _ _) (nclose_subseteq _ _)

private theorem userAmgN_disj_libSyncN (mid mid' : Nat) :
    (↑(userAmgN .@ mid) : CoPset) ## (↑((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid') : CoPset) := by
  have hdisj : userAmgN ## LLBC.Iris.libSyncN := ndot_ne_disjoint LLBC.Iris.syncN (by decide)
  intro x ⟨hxu, hxl⟩
  exact hdisj x ⟨nclose_subseteq _ _ x hxu, nclose_subseteq _ _ x (nclose_subseteq _ _ x hxl)⟩

private theorem userAmgN_disj_pcellN (mid : Nat) (cid : LLBC.CellId) :
    (↑(userAmgN .@ mid) : CoPset) ## (↑(LLBC.Iris.pcellN .@ cid) : CoPset) := by
  have hdisj : userAmgN ## LLBC.Iris.pcellN := ndot_ne_disjoint LLBC.Iris.syncN (by decide)
  intro x ⟨hxu, hxp⟩
  exact hdisj x ⟨nclose_subseteq _ _ x hxu, nclose_subseteq _ _ x hxp⟩

private theorem userAmgN_sub_diff_mutex3 {E : CoPset} (hsub : ↑LLBC.Iris.syncN ⊆ E)
    (mid : Nat) (cid : LLBC.CellId) :
    (↑(userAmgN .@ mid) : CoPset) ⊆
      (E \ ↑((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid)) \ ↑(LLBC.Iris.pcellN .@ cid) := by
  intro x hx
  refine _root_.Iris.Std.LawfulSet.mem_diff.mpr
    ⟨_root_.Iris.Std.LawfulSet.mem_diff.mpr ⟨hsub x (userAmgN_sub_syncN mid x hx), ?_⟩, ?_⟩
  · intro hxl; exact userAmgN_disj_libSyncN mid mid x ⟨hx, hxl⟩
  · intro hxp; exact userAmgN_disj_pcellN mid cid x ⟨hx, hxp⟩

/-- Three-state `Mutex<τ>` synchronization invariant stored in
    `CancelableInvariant.cinv ((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid) γ_m`:
    - `Unlocked`: `lk = 0`, owns `(a.shift 1 ↦slice vs_v) ∗ I_T.own γt_src v vs_v`,
      `mutex3Model mid (1/2) (hv, 0)`, `mutex3LockFlag mid (1/2) false`, empty `γ_rd`, `mutexPark γ_pk 1 q_idle`.
    - `Locked`: `lk = 1`, `mutex3Model mid (1/2) (hv_orig, 1)`, `mutex3LockFlag mid (1/2) true`,
      `γ_rd ↪●MAP singletonGuardMap mgid`, `mutexPark γ_pk (1/2) q_m`, withheld `cinv.own`.
    - `Leaked`: `lk = 1`, data returned (`(a.shift 1 ↦slice vs_v) ∗ I_T.own γt_src v vs_v`),
      `mutex3Model mid (1/2) (hv_cur, 1)`, `mutex3LockFlag mid (1/2) true`,
      `γ_rd ↪●MAP singletonGuardMap mgid`, `mutexGuardModel mgid (1/2) hv_cur`, `mutexPark γ_pk 1 q_idle`. -/
def P_mutex3 {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF) (a : PL.Addr)
    (mid γ_rd γ_pk γ_sh_lk γ_m : _root_.Iris.GName) (cid_lk : LLBC.CellId) : IProp GF := iprop%
  (∃ (v : LLBC.Val) (hv : LLBCSharp.DataVal) (γt_src : LLBC.ThreadId)
     (vs_v : PL.PLVal) (q_idle : _root_.Iris.Qp),
    ⌜vs_v.length = τ.sizeof ∧ LLBC.OwnPlainValTyLLBC τ v hv⌝ ∗
    LLBC.Iris.pcellFrag cid_lk (some [.lit (.int 0)]) ∗
    (a.shift 1 ↦slice vs_v) ∗
    I_T.own γt_src v vs_v ∗
    mutex3Model mid (1 : _root_.Iris.Qp).half (hv, 0) ∗
    mutex3LockFlag mid (1 : _root_.Iris.Qp).half false ∗
    (γ_rd ↪●MAP (_root_.Iris.Std.PartialMap.empty : NatMapF Unit)) ∗
    mutexPark γ_pk 1 q_idle) ∨
  (∃ (mgid : _root_.Iris.GName) (hv_orig : LLBCSharp.DataVal) (q_m : _root_.Iris.Qp),
    LLBC.Iris.pcellFrag cid_lk (some [.lit (.int 1)]) ∗
    mutex3Model mid (1 : _root_.Iris.Qp).half (hv_orig, 1) ∗
    mutex3LockFlag mid (1 : _root_.Iris.Qp).half true ∗
    (γ_rd ↪●MAP singletonGuardMap mgid) ∗
    mutexPark γ_pk (1 : _root_.Iris.Qp).half q_m.half ∗
    _root_.Iris.CancelableInvariant.own γ_sh_lk q_m.half ∗
    _root_.Iris.CancelableInvariant.own γ_m q_m.half) ∨
  (∃ (mgid : _root_.Iris.GName) (v : LLBC.Val) (hv_cur : LLBCSharp.DataVal)
     (γt_src : LLBC.ThreadId) (vs_v : PL.PLVal) (q_idle : _root_.Iris.Qp),
    ⌜vs_v.length = τ.sizeof ∧ LLBC.OwnPlainValTyLLBC τ v hv_cur⌝ ∗
    LLBC.Iris.pcellFrag cid_lk (some [.lit (.int 1)]) ∗
    (a.shift 1 ↦slice vs_v) ∗
    I_T.own γt_src v vs_v ∗
    mutex3Model mid (1 : _root_.Iris.Qp).half (hv_cur, 1) ∗
    mutex3LockFlag mid (1 : _root_.Iris.Qp).half true ∗
    (γ_rd ↪●MAP singletonGuardMap mgid) ∗
    mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur ∗
    mutexPark γ_pk 1 q_idle)

/-- Semantic owned `Mutex<τ>` invariant (`Timeless`, `ThreadId`-agnostic via `τ.isSend = true`). -/
def mutex3AdtOwn {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF)
    (_γt : LLBC.ThreadId) (mv ownAux : LLBC.ModelVal) (vs : PL.PLVal) : IProp GF := iprop%
  (∃ (mid γ_rd γ_pk : _root_.Iris.GName) (cid_lk : LLBC.CellId)
     (v : LLBC.Val) (hv : LLBCSharp.DataVal) (γt_src : LLBC.ThreadId) (vs_v : PL.PLVal),
    ⌜mv = .nat mid ∧
      ownAux = .prod (.nat cid_lk) (.prod (.nat γ_rd) (.nat γ_pk)) ∧
      vs = [.lit (.int 0)] ++ vs_v ∧ vs_v.length = τ.sizeof ∧
      LLBC.OwnPlainValTyLLBC τ v hv ∧
      τ.isSend = Bool.true ∧ LLBC.Iris.IsSemSend τ I_T ∧
      (τ.isSync = Bool.true → LLBC.Iris.IsSemSync τ I_T)⌝ ∗
    mutex3RdReg mid γ_rd ∗
    LLBC.Iris.pcellAuth cid_lk (some [.lit (.int 0)]) ∗
    (∃ q_lk, LLBC.Iris.pcellPark cid_lk 1 q_lk) ∗
    LLBC.Iris.pcellFrag cid_lk (some [.lit (.int 0)]) ∗
    I_T.own γt_src v vs_v ∗
    mutex3Model mid (1 : _root_.Iris.Qp).half (hv, 0) ∗
    mutex3LockFlag mid (1 : _root_.Iris.Qp).half false ∗
    (γ_rd ↪●MAP (_root_.Iris.Std.PartialMap.empty : NatMapF Unit)) ∗
    mutexPark γ_pk 1 1) ∨
  (∃ (mid mgid γ_rd γ_pk : _root_.Iris.GName) (cid_lk : LLBC.CellId)
     (v : LLBC.Val) (hv_cur : LLBCSharp.DataVal) (γt_src : LLBC.ThreadId) (vs_v : PL.PLVal),
    ⌜mv = .nat mid ∧
      ownAux = .prod (.nat cid_lk) (.prod (.nat γ_rd) (.nat γ_pk)) ∧
      vs = [.lit (.int 1)] ++ vs_v ∧ vs_v.length = τ.sizeof ∧
      LLBC.OwnPlainValTyLLBC τ v hv_cur ∧
      τ.isSend = Bool.true ∧ LLBC.Iris.IsSemSend τ I_T ∧
      (τ.isSync = Bool.true → LLBC.Iris.IsSemSync τ I_T)⌝ ∗
    mutex3RdReg mid γ_rd ∗
    LLBC.Iris.pcellAuth cid_lk (some [.lit (.int 1)]) ∗
    (∃ q_lk, LLBC.Iris.pcellPark cid_lk 1 q_lk) ∗
    LLBC.Iris.pcellFrag cid_lk (some [.lit (.int 1)]) ∗
    I_T.own γt_src v vs_v ∗
    mutex3Model mid (1 : _root_.Iris.Qp).half (hv_cur, 1) ∗
    mutex3LockFlag mid (1 : _root_.Iris.Qp).half true ∗
    (γ_rd ↪●MAP singletonGuardMap mgid) ∗
    mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur ∗
    mutexPark γ_pk 1 1)

/-- Semantic shared `&Mutex<τ>` invariant (`Fractional`, `ThreadId`-agnostic). -/
def mutex3AdtShr {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF)
    (_γt : LLBC.ThreadId) (q : _root_.Iris.Qp) (a : PL.Addr) (mv shrAux : LLBC.ModelVal) :
    IProp GF := iprop%
  ∃ (mid γ_rd γ_pk γ_sh_lk γ_m : _root_.Iris.GName) (cid_lk : LLBC.CellId),
    ⌜mv = .nat mid ∧
      shrAux = .prod (.nat cid_lk) (.prod (.nat γ_rd) (.prod (.nat γ_pk)
        (.prod (.nat γ_sh_lk) (.nat γ_m)))) ∧
      τ.isSend = Bool.true ∧ LLBC.Iris.IsSemSend τ I_T ∧
      (τ.isSync = Bool.true → LLBC.Iris.IsSemSync τ I_T)⌝ ∗
    mutex3RdReg mid γ_rd ∗
    _root_.Iris.CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_lk) γ_sh_lk
      (LLBC.Iris.P_pcell a .int cid_lk γ_sh_lk) ∗
    _root_.Iris.CancelableInvariant.own γ_sh_lk q ∗
    _root_.Iris.CancelableInvariant.cinv ((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid) γ_m
      (P_mutex3 τ I_T a mid γ_rd γ_pk γ_sh_lk γ_m cid_lk) ∗
    _root_.Iris.CancelableInvariant.own γ_m q

private theorem P_mutex3_timeless {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF) (a : PL.Addr)
    (mid γ_rd γ_pk γ_sh_lk γ_m : _root_.Iris.GName) (cid_lk : LLBC.CellId) :
    BI.Timeless (PROP := IProp GF) (P_mutex3 τ I_T a mid γ_rd γ_pk γ_sh_lk γ_m cid_lk) := by
  letI := I_T.timeless_own
  haveI : ∀ g (m : NatMapF Unit), BI.Timeless (PROP := IProp GF) (g ↪●MAP m) := fun g m => inferInstance
  unfold P_mutex3
  repeat first
    | (refine @BI.or_timeless _ _ _ _ ?_ ?_)
    | (refine @BI.exists_timeless _ _ _ _ ?_; intro _)
    | (refine @BI.sep_timeless _ _ _ _ ?_ ?_)
    | infer_instance

/-- Canonical `LLBC.Iris.SemAdtEntry` for `mutexSpec τ`. -/
def mutex3SemAdtEntry {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF) :
    LLBC.Iris.SemAdtEntry hlc GF (mutexSpec τ) where
  adtOwn := mutex3AdtOwn τ I_T
  adtShr := mutex3AdtShr τ I_T
  timeless_own _ _ _ _ := by
    letI := I_T.timeless_own
    haveI : ∀ g (m : NatMapF Unit), BI.Timeless (PROP := IProp GF) (g ↪●MAP m) := fun g m => inferInstance
    unfold mutex3AdtOwn
    repeat first
      | (refine @BI.or_timeless _ _ _ _ ?_ ?_)
      | (refine @BI.exists_timeless _ _ _ _ ?_; intro _)
      | (refine @BI.sep_timeless _ _ _ _ ?_ ?_)
      | infer_instance
  fractional_shr _ a mv aux := by
    refine ⟨fun p q => ⟨?_, ?_⟩⟩
    · unfold mutex3AdtShr
      iintro ⟨%mid, %γ_rd, %γ_pk, %γ_sh_lk, %γ_m, %cid_lk, %hp, #HrdReg, #Hc_lk, Ho_lk, #Hc_m, Ho_m⟩
      icases (Fractional.fractional (Φ := fun r =>
          _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_lk r) p q).mp $$ Ho_lk with ⟨Ho_lk1, Ho_lk2⟩
      icases (Fractional.fractional (Φ := fun r =>
          _root_.Iris.CancelableInvariant.own (GF := GF) γ_m r) p q).mp $$ Ho_m with ⟨Ho_m1, Ho_m2⟩
      isplitl [Ho_lk1 Ho_m1]
      · iexists mid, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk
        isplitl []; · ipureintro; exact hp
        iframe HrdReg Hc_lk Ho_lk1 Hc_m Ho_m1
      · iexists mid, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk
        isplitl []; · ipureintro; exact hp
        iframe HrdReg Hc_lk Ho_lk2 Hc_m Ho_m2
    · unfold mutex3AdtShr
      iintro ⟨⟨%mid1, %γ_rd1, %γ_pk1, %γ_sh_lk1, %γ_m1, %cid_lk1,
          ⟨%hmv1, %haux1, %hs1, %hsem1⟩, #HrdReg1, #Hc_lk1, Ho_lk1, #Hc_m1, Ho_m1⟩,
        ⟨%mid2, %γ_rd2, %γ_pk2, %γ_sh_lk2, %γ_m2, %cid_lk2,
          ⟨%hmv2, %haux2, _, _⟩, _, _, Ho_lk2, _, Ho_m2⟩⟩
      have hmv_eq : mid1 = mid2 := by
        have h : LLBC.ModelVal.nat mid1 = .nat mid2 := hmv1.symm.trans hmv2
        injection h
      have haux_eq : LLBC.ModelVal.prod (.nat cid_lk1) (.prod (.nat γ_rd1) (.prod (.nat γ_pk1)
          (.prod (.nat γ_sh_lk1) (.nat γ_m1)))) =
          .prod (.nat cid_lk2) (.prod (.nat γ_rd2) (.prod (.nat γ_pk2)
          (.prod (.nat γ_sh_lk2) (.nat γ_m2)))) := haux1.symm.trans haux2
      injection haux_eq with hcid hrest
      injection hcid with hcid
      injection hrest with hrd hrest
      injection hrd with hrd
      injection hrest with hpk hrest
      injection hpk with hpk
      injection hrest with hsh hgm
      injection hsh with hsh
      injection hgm with hgm
      subst hmv_eq hcid hrd hpk hsh hgm
      icases (Fractional.fractional (Φ := fun r =>
          _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_lk1 r) p q).mpr $$ [$Ho_lk1 $Ho_lk2] with Ho_lk
      icases (Fractional.fractional (Φ := fun r =>
          _root_.Iris.CancelableInvariant.own (GF := GF) γ_m1 r) p q).mpr $$ [$Ho_m1 $Ho_m2] with Ho_m
      iexists mid1, γ_rd1, γ_pk1, γ_sh_lk1, γ_m1, cid_lk1
      isplitl []; · ipureintro; exact ⟨hmv1, haux1, hs1, hsem1⟩
      iframe HrdReg1 Hc_lk1 Ho_lk Hc_m1 Ho_m
  share {E γt a mv ownAux vs} hlen := by
    rw [mutexSpec_sizeof] at hlen
    unfold mutex3AdtOwn
    iintro ⟨Hsl, Hown⟩
    icases Hown with (Hu | Hl)
    · icases Hu with ⟨%mid, %γ_rd, %γ_pk, %cid_lk, %v, %hv, %γt_src, %vs_v,
        ⟨%hmv, %haux, %hvs, %hlen_v, %hplain, %hsend, %hsem⟩,
        #HrdReg, Halk, Hpklk, Hflk, HI, Hmod, Hlf, Hrd, Hpk⟩
      subst hvs
      icases (PL.Iris.pointsToSlice_append a (.own 1) [.lit (.int 0)] vs_v).mp $$ Hsl with ⟨Hsl_lk, Hsl_v⟩
      imod (LLBC.Iris.pcell_share (E := E) (τ := .int)) $$ Hsl_lk [] Halk Hpklk with ⟨%γ_sh_lk, Hc_lk, Ho_lk⟩
      · ipureintro; rfl
      imod _root_.Iris.CancelableInvariant.alloc_strong (fun _ => True) PredInfinite.true E
          ((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid) with ⟨%γ_m, _, Ho_m, Halloc_m⟩
      imod Halloc_m $$ %(P_mutex3 τ I_T a mid γ_rd γ_pk γ_sh_lk γ_m cid_lk)
          [Hflk Hsl_v HI Hmod Hlf Hrd Hpk] with Hc_m
      · inext
        unfold P_mutex3
        ileft
        iexists v, hv, γt_src, vs_v, 1
        isplitl []; · ipureintro; exact ⟨hlen_v, hplain⟩
        iframe Hflk Hsl_v HI Hmod Hlf Hrd Hpk
      imodintro
      iexists (.prod (.nat cid_lk) (.prod (.nat γ_rd) (.prod (.nat γ_pk)
        (.prod (.nat γ_sh_lk) (.nat γ_m)))))
      unfold mutex3AdtShr
      iexists mid, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk
      isplitl []; · ipureintro; exact ⟨hmv, rfl, hsend, hsem⟩
      iframe HrdReg Hc_lk Ho_lk Hc_m Ho_m
    · icases Hl with ⟨%mid, %mgid, %γ_rd, %γ_pk, %cid_lk, %v, %hv_cur, %γt_src, %vs_v,
        ⟨%hmv, %haux, %hvs, %hlen_v, %hplain, %hsend, %hsem⟩,
        #HrdReg, Halk, Hpklk, Hflk, HI, Hmod, Hlf, Hrd, Hmg, Hpk⟩
      subst hvs
      icases (PL.Iris.pointsToSlice_append a (.own 1) [.lit (.int 1)] vs_v).mp $$ Hsl with ⟨Hsl_lk, Hsl_v⟩
      imod (LLBC.Iris.pcell_share (E := E) (τ := .int)) $$ Hsl_lk [] Halk Hpklk with ⟨%γ_sh_lk, Hc_lk, Ho_lk⟩
      · ipureintro; rfl
      imod _root_.Iris.CancelableInvariant.alloc_strong (fun _ => True) PredInfinite.true E
          ((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid) with ⟨%γ_m, _, Ho_m, Halloc_m⟩
      imod Halloc_m $$ %(P_mutex3 τ I_T a mid γ_rd γ_pk γ_sh_lk γ_m cid_lk)
          [Hflk Hsl_v HI Hmod Hlf Hrd Hmg Hpk] with Hc_m
      · inext
        unfold P_mutex3
        iright; iright
        iexists mgid, v, hv_cur, γt_src, vs_v, 1
        isplitl []; · ipureintro; exact ⟨hlen_v, hplain⟩
        iframe Hflk Hsl_v HI Hmod Hlf Hrd Hmg Hpk
      imodintro
      iexists (.prod (.nat cid_lk) (.prod (.nat γ_rd) (.prod (.nat γ_pk)
        (.prod (.nat γ_sh_lk) (.nat γ_m)))))
      unfold mutex3AdtShr
      iexists mid, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk
      isplitl []; · ipureintro; exact ⟨hmv, rfl, hsend, hsem⟩
      iframe HrdReg Hc_lk Ho_lk Hc_m Ho_m
  unshare {E γt a mv shrAux} hsub := by
    letI := I_T.timeless_own
    unfold mutex3AdtShr
    iintro ⟨%mid, %γ_rd, %γ_pk, %γ_sh_lk, %γ_m, %cid_lk,
      ⟨%hmv, %hshr, %hsend, %hsem⟩, #HrdReg, #Hc_lk, Ho_lk, #Hc_m, Ho_m⟩
    have hsub_m : ↑((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid) ⊆ E :=
      CoPset.subseteq_trans (libSyncN_sub_syncN_idx 0 mid) hsub
    haveI := P_mutex3_timeless (hlc := hlc) (GF := GF) τ I_T a mid γ_rd γ_pk γ_sh_lk γ_m cid_lk
    imod (_root_.Iris.CancelableInvariant.cancel E hsub_m) $$ Hc_m Ho_m with Hlat
    iunfold P_mutex3 at Hlat
    icases Hlat with (Hu | Hlk | Hleak)
    · icases Hu with >⟨%v, %hv, %γt_src, %vs_v, %q_idle,
        ⟨%hlen_v, %hplain⟩, Hflk, Hsl_v, HI, Hmod, Hlf, Hrd, Hpk⟩
      imod (LLBC.Iris.pcell_unshare hsub) $$
        Hc_lk Ho_lk with ⟨%vs_lk, %hlen_lk, Hsl_lk, Halk, Hpklk⟩
      icases LLBC.Iris.pcellAuth_frag_agree $$ Halk Hflk with %heq_lk
      obtain rfl : vs_lk = [.lit (.int 0)] := Option.some.inj heq_lk
      imod (mutexPark_set_one (γ_pk := γ_pk)) $$ Hpk with Hpk1
      imodintro
      iexists (.prod (.nat cid_lk) (.prod (.nat γ_rd) (.nat γ_pk))), ([.lit (.int 0)] ++ vs_v)
      isplitl []; · ipureintro; rw [mutexSpec_sizeof]; simp [hlen_v]; omega
      isplitl [Hsl_lk Hsl_v]
      · rw [(PL.Iris.pointsToSlice_append a (.own 1) [.lit (.int 0)] vs_v).to_eq]
        iframe Hsl_lk Hsl_v
      · unfold mutex3AdtOwn
        ileft
        iexists mid, γ_rd, γ_pk, cid_lk, v, hv, γt_src, vs_v
        isplitl []; · ipureintro; exact ⟨hmv, rfl, rfl, hlen_v, hplain, hsend, hsem⟩
        iframe HrdReg Halk Hpklk Hflk HI Hmod Hlf Hrd Hpk1
    · icases Hlk with >⟨%mgid, %hv_orig, %q_m, -, -, -, -, -, Ho_lk_w, -⟩
      iexfalso
      iapply _root_.Iris.CancelableInvariant.own_one_l $$ Ho_lk Ho_lk_w
    · icases Hleak with >⟨%mgid, %v, %hv_cur, %γt_src, %vs_v, %q_idle,
        ⟨%hlen_v, %hplain⟩, Hflk, Hsl_v, HI, Hmod, Hlf, Hrd, Hmg, Hpk⟩
      imod (LLBC.Iris.pcell_unshare hsub) $$
        Hc_lk Ho_lk with ⟨%vs_lk, %hlen_lk, Hsl_lk, Halk, Hpklk⟩
      icases LLBC.Iris.pcellAuth_frag_agree $$ Halk Hflk with %heq_lk
      obtain rfl : vs_lk = [.lit (.int 1)] := Option.some.inj heq_lk
      imod (mutexPark_set_one (γ_pk := γ_pk)) $$ Hpk with Hpk1
      imodintro
      iexists (.prod (.nat cid_lk) (.prod (.nat γ_rd) (.nat γ_pk))), ([.lit (.int 1)] ++ vs_v)
      isplitl []; · ipureintro; rw [mutexSpec_sizeof]; simp [hlen_v]; omega
      isplitl [Hsl_lk Hsl_v]
      · rw [(PL.Iris.pointsToSlice_append a (.own 1) [.lit (.int 1)] vs_v).to_eq]
        iframe Hsl_lk Hsl_v
      · unfold mutex3AdtOwn
        iright
        iexists mid, mgid, γ_rd, γ_pk, cid_lk, v, hv_cur, γt_src, vs_v
        isplitl []; · ipureintro; exact ⟨hmv, rfl, rfl, hlen_v, hplain, hsend, hsem⟩
        iframe HrdReg Halk Hpklk Hflk HI Hmod Hlf Hrd Hmg Hpk1
  hSend _ _ _ _ _ _ _ := by unfold mutex3AdtOwn; exact BI.entails_refl
  hSync _ _ _ _ _ _ _ _ := by unfold mutex3AdtShr; exact BI.entails_refl

/-! ### Part B: `MutexGuard<'ρ, τ>` (`hForget` unconditional, `isSync := τ.isSync`) -/

/-- Convenience wrapper for the active singleton guard map half-token `γ_rd ↪◯MAP[mgid]{1/2} ()`. -/
abbrev mutex3GuardToken {GF : BundledGFunctors} [MutexGuardGpreS GF]
    (γ_rd mgid : _root_.Iris.GName) : IProp GF :=
  γ_rd ↪◯MAP[mgid]{.own (1 : _root_.Iris.Qp).half} ()

/-- Semantic owned `MutexGuard<'ρ, τ>` invariant (100% `Timeless`, `!Send`, `isSync := τ.isSync`).
    Contains NO `cinv`s (those stay in `mutex_lock`'s region closure /
    `SpecE` via `mutexGuardCinvTok`). -/
def mutexGuardAdtOwn {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF)
    (γt : LLBC.ThreadId) (mv ownAux : LLBC.ModelVal) (vs : PL.PLVal) : IProp GF := iprop%
  ∃ (mid mgid γ_rd γ_pk γ_sh_lk γ_m : _root_.Iris.GName) (cid_lk : LLBC.CellId)
    (a_m : PL.Addr) (q_m : _root_.Iris.Qp)
    (v_v : LLBC.Val) (hv_orig hv_cur : LLBCSharp.DataVal) (vs_v : PL.PLVal),
    ⌜mv = .prod (.nat mid) (.nat mgid) ∧
      ownAux = .prod (.nat γ_rd) (.prod (.nat γ_pk)
        (.prod (.nat γ_sh_lk) (.prod (.nat γ_m) (.nat cid_lk)))) ∧
      vs = [.ptr a_m] ∧ vs_v.length = τ.sizeof ∧
      LLBC.OwnPlainValTyLLBC τ v_v hv_cur ∧
      τ.isSend = Bool.true ∧ LLBC.Iris.IsSemSend τ I_T ∧
      (τ.isSync = Bool.true → LLBC.Iris.IsSemSync τ I_T)⌝ ∗
    (a_m.shift 1 ↦slice vs_v) ∗
    I_T.own γt v_v vs_v ∗
    _root_.Iris.CancelableInvariant.own γ_sh_lk q_m.half ∗
    _root_.Iris.CancelableInvariant.own γ_m q_m.half ∗
    mutex3Model mid (1 : _root_.Iris.Qp).half (hv_orig, 1) ∗
    mutexGuardReg mgid (mid, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk, a_m, q_m) ∗
    mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur ∗
    mutex3GuardToken γ_rd mgid ∗
    mutexPark γ_pk (1 : _root_.Iris.Qp).half q_m.half

/-- Two-disjunct projector residual `adtProj 0` for `MutexGuard<'ρ, τ>`:
    1. `Dropped` (after explicit `guard_drop`, returning full `q_m` `cinv.own` halves for `&'0 Mutex<T>`).
    2. `Forgotten` (after `ToAbs` on `'0` via `hForget`, carrying all guard resources with `q_m.half`
       for `mutex_lock`'s region-end to transition `P_mutex3` from `Locked → Leaked`). -/
def mutexGuardAdtProj {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF)
    (idx : Nat) (γt : LLBC.ThreadId) (key : LLBC.ModelVal) (gb : LLBC.DataVal) : IProp GF :=
  if idx == 0 then iprop%
    (∃ (mid mgid γ_rd γ_pk γ_sh_lk γ_m : _root_.Iris.GName) (cid_lk : LLBC.CellId)
       (a_m : PL.Addr) (q_m : _root_.Iris.Qp),
      ⌜key = .prod (.nat mid) (.nat mgid) ∧ gb = .lit .unit⌝ ∗
      mutexGuardReg mgid (mid, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk, a_m, q_m) ∗
      _root_.Iris.CancelableInvariant.own γ_sh_lk q_m ∗
      _root_.Iris.CancelableInvariant.own γ_m q_m) ∨
    (∃ (mid mgid γ_rd γ_pk γ_sh_lk γ_m : _root_.Iris.GName) (cid_lk : LLBC.CellId)
       (a_m : PL.Addr) (q_m : _root_.Iris.Qp)
       (v_v : LLBC.Val) (hv_orig hv_cur : LLBCSharp.DataVal) (vs_v : PL.PLVal),
      ⌜key = .prod (.nat mid) (.nat mgid) ∧ gb = .lit .unit ∧
        vs_v.length = τ.sizeof ∧ LLBC.OwnPlainValTyLLBC τ v_v hv_cur ∧
        τ.isSend = Bool.true ∧ LLBC.Iris.IsSemSend τ I_T ∧
      (τ.isSync = Bool.true → LLBC.Iris.IsSemSync τ I_T)⌝ ∗
      (a_m.shift 1 ↦slice vs_v) ∗
      I_T.own γt v_v vs_v ∗
      _root_.Iris.CancelableInvariant.own γ_sh_lk q_m.half ∗
      _root_.Iris.CancelableInvariant.own γ_m q_m.half ∗
      mutex3Model mid (1 : _root_.Iris.Qp).half (hv_orig, 1) ∗
      mutexGuardReg mgid (mid, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk, a_m, q_m) ∗
      mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur ∗
      mutex3GuardToken γ_rd mgid ∗
      mutexPark γ_pk (1 : _root_.Iris.Qp).half q_m.half)
  else iprop(False)

/-- Inner guard invariant stored inside `CancelableInvariant.cinv ((libSyncN .@ 1) .@ mgid) γ_mgshr`
    when `MutexGuard<'ρ, τ>` is shared (`&'b MutexGuard<'ρ, τ>`).
    Note `I_T.shr` stays outside this `cinv` so `guard_deref` and `hSync` work cleanly. -/
def P_guard_shr {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF)
    (a_m : PL.Addr) (mid mgid γ_rd γ_pk γ_sh_lk γ_m : _root_.Iris.GName)
    (cid_lk : LLBC.CellId) (q_m : _root_.Iris.Qp) (hv_cur : LLBCSharp.DataVal) : IProp GF := iprop%
  ∃ (hv_orig : LLBCSharp.DataVal),
    ⌜τ.isSend = Bool.true ∧ LLBC.Iris.IsSemSend τ I_T⌝ ∗
    _root_.Iris.CancelableInvariant.own γ_sh_lk q_m.half ∗
    _root_.Iris.CancelableInvariant.own γ_m q_m.half ∗
    mutex3Model mid (1 : _root_.Iris.Qp).half (hv_orig, 1) ∗
    mutexGuardReg mgid (mid, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk, a_m, q_m) ∗
    mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur ∗
    mutex3GuardToken γ_rd mgid ∗
    mutexPark γ_pk (1 : _root_.Iris.Qp).half q_m.half

private theorem P_guard_shr_timeless {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF)
    (a_m : PL.Addr) (mid mgid γ_rd γ_pk γ_sh_lk γ_m : _root_.Iris.GName)
    (cid_lk : LLBC.CellId) (q_m : _root_.Iris.Qp) (hv_cur : LLBCSharp.DataVal) :
    BI.Timeless (PROP := IProp GF)
      (P_guard_shr τ I_T a_m mid mgid γ_rd γ_pk γ_sh_lk γ_m cid_lk q_m hv_cur) := by
  haveI : ∀ g k, BI.Timeless (PROP := IProp GF) (mutex3GuardToken (GF := GF) g k) := fun _ _ => inferInstance
  unfold P_guard_shr
  repeat first
    | (refine @BI.exists_timeless _ _ _ _ ?_; intro _)
    | (refine @BI.sep_timeless _ _ _ _ ?_ ?_)
    | infer_instance

/-- Semantic shared `&'b MutexGuard<'ρ, τ>` invariant:
    carries `I_T.shr γt q (a_m.shift 1) u_shr` outside `cinv` (for `guard_deref` + `hSync`)
    plus a `CancelableInvariant` over `P_guard_shr`. -/
def mutexGuardAdtShr {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF)
    (γt : LLBC.ThreadId) (q : _root_.Iris.Qp) (a : PL.Addr) (mv shrAux : LLBC.ModelVal) :
    IProp GF := iprop%
  ∃ (mid mgid γ_rd γ_pk γ_sh_lk γ_m γ_mgshr γ_sv : _root_.Iris.GName) (cid_lk : LLBC.CellId)
    (a_m : PL.Addr) (q_m : _root_.Iris.Qp) (u_shr : LLBC.Val) (hv_cur : LLBCSharp.DataVal),
    ⌜mv = .prod (.nat mid) (.nat mgid) ∧
      shrAux = .prod (.nat γ_rd) (.prod (.nat γ_pk) (.prod (.nat γ_sh_lk)
        (.prod (.nat γ_m) (.prod (.nat cid_lk) (.prod (.nat γ_mgshr) (.nat γ_sv)))))) ∧
      LLBC.ShrPlainValTyLLBC τ u_shr hv_cur ∧
      τ.isSend = Bool.true ∧ LLBC.Iris.IsSemSend τ I_T ∧
      (τ.isSync = Bool.true → LLBC.Iris.IsSemSync τ I_T)⌝ ∗
    mutexGuardReg mgid (mid, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk, a_m, q_m) ∗
    mutexGuardShrVal γ_sv (a_m, u_shr, hv_cur) ∗
    I_T.shr γt q (a_m.shift 1) u_shr ∗
    (a ↦cell{.own q} .ptr a_m) ∗
    _root_.Iris.CancelableInvariant.cinv ((LLBC.Iris.libSyncN .@ (1 : Nat)) .@ mgid) γ_mgshr
      (P_guard_shr τ I_T a_m mid mgid γ_rd γ_pk γ_sh_lk γ_m cid_lk q_m hv_cur) ∗
    _root_.Iris.CancelableInvariant.own γ_mgshr q

private theorem mutexGuard_unshare_aux {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    {E : CoPset} {γt : LLBC.ThreadId} {a : PL.Addr} {mv shrAux : LLBC.ModelVal}
    {ρ : LLBC.RegionVar} {τ : LLBC.Ty} {I_T : LLBC.Iris.SemTyInterp hlc GF}
    (hsub : ↑LLBC.Iris.syncN ⊆ E) :
    ⊢@{IProp GF} mutexGuardAdtShr τ I_T γt 1 a mv shrAux ={E}=∗
      ∃ ownAux' vs', ⌜vs'.length = (mutexGuardSpec ρ τ).sizeof ∧ mv = mv⌝ ∗
        (a ↦slice vs') ∗ mutexGuardAdtOwn τ I_T γt mv ownAux' vs' := by
  letI := I_T.timeless_own
  unfold mutexGuardAdtShr
  iintro ⟨%mid, %mgid, %γ_rd, %γ_pk, %γ_sh_lk, %γ_m, %γ_mgshr, %γ_sv, %cid_lk,
    %a_m, %q_m, %u_shr, %hv_cur, ⟨%hmv, %hshr, %hshr_plain, %hsend, %hsem, %hsync_T⟩,
    #Hreg, _, Hshr, Hcell_g, #Hcinv, Ho_mgshr⟩
  have hsub_mg : ↑((LLBC.Iris.libSyncN .@ (1 : Nat)) .@ mgid) ⊆ E :=
    CoPset.subseteq_trans (libSyncN_sub_syncN_idx 1 mgid) hsub
  haveI := P_guard_shr_timeless (hlc := hlc) (GF := GF)
    τ I_T a_m mid mgid γ_rd γ_pk γ_sh_lk γ_m cid_lk q_m hv_cur
  imod (_root_.Iris.CancelableInvariant.cancel E hsub_mg) $$ Hcinv Ho_mgshr with Hlat
  iunfold P_guard_shr at Hlat
  icases Hlat with >⟨%hv_orig, _, Ho_lk, Ho_m, Hmod, _, Hmg, Hrd, Hpk⟩
  imod (I_T.unshare hsub) $$ Hshr with ⟨%v_own, %vs', ⟨%hrel, _, _, _⟩, Hsl_v, HI⟩
  have hown_plain : LLBC.OwnPlainValTyLLBC τ v_own hv_cur :=
    (LLBC.ShareRel.ownPlainValTy_iff_shrPlainValTy hrel).mpr hshr_plain
  icases BI.persistent_entails_left (I_T.own_wf γt v_own vs') $$ HI with ⟨HI, %hwf⟩
  have hlen_τ : vs'.length = τ.sizeof := by
    rw [hwf.1]; exact LLBC.OwnPlainValTyLLBC.sizeof_eq hown_plain
  ihave Hsl : a ↦slice [.ptr a_m] $$ [Hcell_g]
  · iapply (PL.Iris.pointsToSlice_singleton a (.own 1) (.ptr a_m)).mpr $$ Hcell_g
  imodintro
  iexists (.prod (.nat γ_rd) (.prod (.nat γ_pk)
    (.prod (.nat γ_sh_lk) (.prod (.nat γ_m) (.nat cid_lk))))), [.ptr a_m]
  isplitl []; · ipureintro; exact ⟨rfl, rfl⟩
  iframe Hsl
  unfold mutexGuardAdtOwn
  iexists mid, mgid, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk, a_m, q_m, v_own, hv_orig, hv_cur, vs'
  isplitl []; · ipureintro; exact ⟨hmv, rfl, rfl, hlen_τ, hown_plain, hsend, hsem, hsync_T⟩
  iframe Hsl_v HI Ho_lk Ho_m Hmod Hreg Hmg Hrd Hpk

/-- Canonical `LLBC.Iris.SemAdtEntry` for `mutexGuardSpec ρ τ`. -/
def mutexGuardSemAdtEntry {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    (ρ : LLBC.RegionVar) (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF) :
    LLBC.Iris.SemAdtEntry hlc GF (mutexGuardSpec ρ τ) where
  adtOwn := mutexGuardAdtOwn τ I_T
  adtShr := mutexGuardAdtShr τ I_T
  timeless_own _ _ _ _ := by
    letI := I_T.timeless_own
    haveI : ∀ g k, BI.Timeless (PROP := IProp GF) (mutex3GuardToken (GF := GF) g k) :=
      fun _ _ => inferInstance
    unfold mutexGuardAdtOwn
    repeat first
      | (refine @BI.exists_timeless _ _ _ _ ?_; intro _)
      | (refine @BI.sep_timeless _ _ _ _ ?_ ?_)
      | infer_instance
  fractional_shr γt a mv shrAux := by
    refine ⟨fun p q => ⟨?_, ?_⟩⟩
    · unfold mutexGuardAdtShr
      iintro ⟨%mid, %mgid, %γ_rd, %γ_pk, %γ_sh_lk, %γ_m, %γ_mgshr, %γ_sv, %cid_lk,
        %a_m, %q_m, %u_shr, %hv_cur, %hp, #Hreg, #Hsv, Hshr, Hcell, #Hcinv, Ho⟩
      icases (I_T.fractional_shr γt (a_m.shift 1) u_shr).fractional p q |>.mp $$ Hshr with ⟨Hshr1, Hshr2⟩
      icases (PL.Iris.instFractionalPointsToCell a (.ptr a_m)).fractional p q |>.mp $$ Hcell with ⟨Hcell1, Hcell2⟩
      icases (Fractional.fractional (Φ := fun r =>
          _root_.Iris.CancelableInvariant.own (GF := GF) γ_mgshr r) p q).mp $$ Ho with ⟨Ho1, Ho2⟩
      isplitl [Hshr1 Hcell1 Ho1]
      · iexists mid, mgid, γ_rd, γ_pk, γ_sh_lk, γ_m, γ_mgshr, γ_sv, cid_lk, a_m, q_m, u_shr, hv_cur
        isplitl []; · ipureintro; exact hp
        iframe Hreg Hsv Hshr1 Hcell1 Hcinv Ho1
      · iexists mid, mgid, γ_rd, γ_pk, γ_sh_lk, γ_m, γ_mgshr, γ_sv, cid_lk, a_m, q_m, u_shr, hv_cur
        isplitl []; · ipureintro; exact hp
        iframe Hreg Hsv Hshr2 Hcell2 Hcinv Ho2
    · unfold mutexGuardAdtShr
      iintro ⟨⟨%mid1, %mgid1, %γ_rd1, %γ_pk1, %γ_sh_lk1, %γ_m1, %γ_mgshr1, %γ_sv1, %cid_lk1,
          %a_m1, %q_m1, %u_shr1, %hv_cur1, ⟨%hmv1, %haux1, %hpl1, %hs1, %hsem1, %hsync1⟩,
          #Hreg1, #Hsv1, Hshr1, Hcell1, #Hcinv1, Ho1⟩,
        ⟨%mid2, %mgid2, %γ_rd2, %γ_pk2, %γ_sh_lk2, %γ_m2, %γ_mgshr2, %γ_sv2, %cid_lk2,
          %a_m2, %q_m2, %u_shr2, %hv_cur2, ⟨%hmv2, %haux2, _⟩,
          #Hreg2, #Hsv2, Hshr2, Hcell2, _, Ho2⟩⟩
      have hmv_eq : LLBC.ModelVal.prod (.nat mid1) (.nat mgid1) = .prod (.nat mid2) (.nat mgid2) :=
        hmv1.symm.trans hmv2
      injection hmv_eq with hm1 hm2
      injection hm1 with hm1; injection hm2 with hm2
      subst hm1 hm2
      rw [haux1] at haux2
      injection haux2 with hrd hr1; injection hrd with hrd; subst hrd
      injection hr1 with hpk hr2; injection hpk with hpk; subst hpk
      injection hr2 with hsh hr3; injection hsh with hsh; subst hsh
      injection hr3 with hgm hr4; injection hgm with hgm; subst hgm
      injection hr4 with hcid hr5; injection hcid with hcid; subst hcid
      injection hr5 with hmg hsv; injection hmg with hmg; injection hsv with hsv; subst hmg hsv
      icases mutexGuardReg_agree $$ Hreg1 Hreg2 with %hreg_eq
      simp only [Prod.mk.injEq] at hreg_eq
      rcases hreg_eq with ⟨_, _, _, _, _, _, _, rfl⟩
      icases mutexGuardShrVal_agree $$ Hsv1 Hsv2 with %hsv_eq
      simp only [Prod.mk.injEq] at hsv_eq
      rcases hsv_eq with ⟨rfl, rfl, rfl⟩
      icases (I_T.fractional_shr γt (a_m1.shift 1) u_shr1).fractional p q |>.mpr $$ [$Hshr1 $Hshr2] with Hshr
      icases (PL.Iris.instFractionalPointsToCell a (.ptr a_m1)).fractional p q |>.mpr $$ [$Hcell1 $Hcell2] with Hcell
      icases (Fractional.fractional (Φ := fun r =>
          _root_.Iris.CancelableInvariant.own (GF := GF) γ_mgshr1 r) p q).mpr $$ [$Ho1 $Ho2] with Ho
      iexists mid1, mgid1, γ_rd1, γ_pk1, γ_sh_lk1, γ_m1, γ_mgshr1, γ_sv1, cid_lk1, a_m1, q_m1, u_shr1, hv_cur1
      isplitl []; · ipureintro; exact ⟨hmv1, haux1, hpl1, hs1, hsem1, hsync1⟩
      iframe Hreg1 Hsv1 Hshr Hcell Hcinv1 Ho
  share {E γt a mv ownAux vs} hlen := by
    rw [mutexGuardSpec_sizeof] at hlen
    unfold mutexGuardAdtOwn
    iintro ⟨Hsl, %mid, %mgid, %γ_rd, %γ_pk, %γ_sh_lk, %γ_m, %cid_lk, %a_m, %q_m,
      %v_v, %hv_orig, %hv_cur, %vs_v,
      ⟨%hmv, %haux, %hvs, %hlen_v, %hplain, %hsend, %hsem, %hsync_T⟩,
      Hsl_v, HI, Ho_lk, Ho_m, Hmod, #Hreg, Hmg, Hrd, Hpk⟩
    subst hvs
    icases (PL.Iris.pointsToSlice_singleton a (.own 1) (.ptr a_m)).mp $$ Hsl with Hcell
    imod I_T.share $$ [Hsl_v HI] with ⟨%u_shr, %hrel, Hshr⟩
    · iframe Hsl_v HI
    have hshr_plain : LLBC.ShrPlainValTyLLBC τ u_shr hv_cur :=
      (LLBC.ShareRel.ownPlainValTy_iff_shrPlainValTy hrel).mp hplain
    imod (mutexGuardShrVal_alloc (a_m, u_shr, hv_cur)) with ⟨%γ_sv, #Hsv⟩
    imod _root_.Iris.CancelableInvariant.alloc_strong (fun _ => True) PredInfinite.true E
        ((LLBC.Iris.libSyncN .@ (1 : Nat)) .@ mgid) with ⟨%γ_mgshr, _, Ho_mgshr, Halloc⟩
    imod Halloc $$ %(P_guard_shr τ I_T a_m mid mgid γ_rd γ_pk γ_sh_lk γ_m cid_lk q_m hv_cur)
        [Ho_lk Ho_m Hmod Hmg Hrd Hpk] with Hcinv
    · inext
      unfold P_guard_shr
      iexists hv_orig
      isplitl []; · ipureintro; exact ⟨hsend, hsem⟩
      iframe Ho_lk Ho_m Hmod Hreg Hmg Hrd Hpk
    imodintro
    iexists (.prod (.nat γ_rd) (.prod (.nat γ_pk) (.prod (.nat γ_sh_lk)
      (.prod (.nat γ_m) (.prod (.nat cid_lk) (.prod (.nat γ_mgshr) (.nat γ_sv)))))))
    unfold mutexGuardAdtShr
    iexists mid, mgid, γ_rd, γ_pk, γ_sh_lk, γ_m, γ_mgshr, γ_sv, cid_lk, a_m, q_m, u_shr, hv_cur
    isplitl []; · ipureintro; exact ⟨hmv, rfl, hshr_plain, hsend, hsem, hsync_T⟩
    iframe Hreg Hsv Hshr Hcell Hcinv Ho_mgshr
  unshare {E γt a mv shrAux} hsub := by
    iintro H
    imod (mutexGuard_unshare_aux (ρ := ρ) hsub) $$ H with ⟨%ownAux', %vs', ⟨%hlen, -⟩, Hsl, Hown⟩
    imodintro
    iexists ownAux', vs'
    isplitl []; · ipureintro; exact hlen
    iframe Hsl Hown
  hSend h := absurd h Bool.false_ne_true
  hSync hsync mv aux q a γt γt' _ := by
    unfold mutexGuardAdtShr
    iintro ⟨%mid, %mgid, %γ_rd, %γ_pk, %γ_sh_lk, %γ_m, %γ_mgshr, %γ_sv, %cid_lk,
      %a_m, %q_m, %u_shr, %hv_cur, ⟨%hmv, %hshr, %hpl, %hsend, %hsem, %hsync_T⟩,
      #Hreg, #Hsv, Hshr, Hcell, #Hcinv, Ho⟩
    iexists mid, mgid, γ_rd, γ_pk, γ_sh_lk, γ_m, γ_mgshr, γ_sv, cid_lk, a_m, q_m, u_shr, hv_cur
    isplitl []; · ipureintro; exact ⟨hmv, hshr, hpl, hsend, hsem, hsync_T⟩
    iframe Hreg Hsv Hcell Hcinv Ho
    iapply (hsync_T hsync hv_cur u_shr q (a_m.shift 1) γt γt' hpl) $$ Hshr
  projKeyOf := fun mv _ => mv
  shrProjKeyOf := fun mv _ => mv
  shareKeyed _ {E γt a mv ownAux vs} hlen := by
    rw [mutexGuardSpec_sizeof] at hlen
    unfold mutexGuardAdtOwn
    iintro ⟨Hsl, %mid, %mgid, %γ_rd, %γ_pk, %γ_sh_lk, %γ_m, %cid_lk, %a_m, %q_m,
      %v_v, %hv_orig, %hv_cur, %vs_v,
      ⟨%hmv, %haux, %hvs, %hlen_v, %hplain, %hsend, %hsem, %hsync_T⟩,
      Hsl_v, HI, Ho_lk, Ho_m, Hmod, #Hreg, Hmg, Hrd, Hpk⟩
    subst hvs
    icases (PL.Iris.pointsToSlice_singleton a (.own 1) (.ptr a_m)).mp $$ Hsl with Hcell
    imod I_T.share $$ [Hsl_v HI] with ⟨%u_shr, %hrel, Hshr⟩
    · iframe Hsl_v HI
    have hshr_plain : LLBC.ShrPlainValTyLLBC τ u_shr hv_cur :=
      (LLBC.ShareRel.ownPlainValTy_iff_shrPlainValTy hrel).mp hplain
    imod (mutexGuardShrVal_alloc (a_m, u_shr, hv_cur)) with ⟨%γ_sv, #Hsv⟩
    imod _root_.Iris.CancelableInvariant.alloc_strong (fun _ => True) PredInfinite.true E
        ((LLBC.Iris.libSyncN .@ (1 : Nat)) .@ mgid) with ⟨%γ_mgshr, _, Ho_mgshr, Halloc⟩
    imod Halloc $$ %(P_guard_shr τ I_T a_m mid mgid γ_rd γ_pk γ_sh_lk γ_m cid_lk q_m hv_cur)
        [Ho_lk Ho_m Hmod Hmg Hrd Hpk] with Hcinv
    · inext
      unfold P_guard_shr
      iexists hv_orig
      isplitl []; · ipureintro; exact ⟨hsend, hsem⟩
      iframe Ho_lk Ho_m Hmod Hreg Hmg Hrd Hpk
    imodintro
    iexists (.prod (.nat γ_rd) (.prod (.nat γ_pk) (.prod (.nat γ_sh_lk)
      (.prod (.nat γ_m) (.prod (.nat cid_lk) (.prod (.nat γ_mgshr) (.nat γ_sv)))))))
    isplitl []; · ipureintro; rfl
    unfold mutexGuardAdtShr
    iexists mid, mgid, γ_rd, γ_pk, γ_sh_lk, γ_m, γ_mgshr, γ_sv, cid_lk, a_m, q_m, u_shr, hv_cur
    isplitl []; · ipureintro; exact ⟨hmv, rfl, hshr_plain, hsend, hsem, hsync_T⟩
    iframe Hreg Hsv Hshr Hcell Hcinv Ho_mgshr
  unshareKeyed _ {E γt a mv shrAux} hsub :=
    mutexGuard_unshare_aux (ρ := ρ) hsub
  adtProj := mutexGuardAdtProj τ I_T
  hProjSend h := absurd h Bool.false_ne_true
  hProjTy idx _ gb _ := by
    unfold mutexGuardAdtProj
    cases idx with
    | zero =>
      simp only [beq_self_eq_true, ↓reduceIte]
      iintro (Hd | Hf)
      · icases Hd with ⟨%mid, %mgid, %γ_rd, %γ_pk, %γ_sh_lk, %γ_m, %cid_lk, %a_m, %q_m, ⟨-, %hgb⟩, -⟩
        ipureintro; exact hgb
      · icases Hf with ⟨%mid, %mgid, %γ_rd, %γ_pk, %γ_sh_lk, %γ_m, %cid_lk, %a_m, %q_m,
          %v_v, %hv_orig, %hv_cur, %vs_v, ⟨-, %hgb, -⟩, -⟩
        ipureintro; exact hgb
    | succ k =>
      simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte]
      iintro H
      iexfalso; iexact H
  forgetBackVal _ _ := .lit .unit
  hForget {_ _ _ _ _} _ := by
    unfold mutexGuardAdtOwn
    iintro ⟨%mid, %mgid, %γ_rd, %γ_pk, %γ_sh_lk, %γ_m, %cid_lk, %a_m, %q_m,
      %v_v, %hv_orig, %hv_cur, %vs_v,
      ⟨%hmv, %haux, %hvs, %hlen_v, %hplain, %hsend, %hsem, %hsync_T⟩,
      Hsl_v, HI, Ho_lk, Ho_m, Hmod, #Hreg, Hmg, Hrd, Hpk⟩
    imodintro
    have hrange : List.range (mutexGuardSpec ρ τ).regionArgs.length = [0] := rfl
    rw [hrange]
    iapply BI.BigSepL.bigSepL_singleton.mpr
    unfold mutexGuardAdtProj
    simp only [beq_self_eq_true, ↓reduceIte]
    iright
    iexists mid, mgid, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk, a_m, q_m, v_v, hv_orig, hv_cur, vs_v
    isplitl []; · ipureintro; exact ⟨hmv, trivial, hlen_v, hplain, hsend, hsem, hsync_T⟩
    iframe Hsl_v HI Ho_lk Ho_m Hmod Hreg Hmg Hrd Hpk
  hForgetVal idx _ := by
    cases idx with
    | zero => rfl
    | succ _ => simp [LLBC.adtForgetBackVal, LLBC.AdtSpec.regionBackModels]

/-! ### Open `SemAdtEnv` Wiring (`HasMutexGuardAdtEnv`) -/

/-- Open `SemAdtEnv` mapping `mutexSpec τ` → `mutex3SemAdtEntry` and
    `mutexGuardSpec ρ τ` → `mutexGuardSemAdtEntry`. -/
def mutexGuardAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF] : LLBC.Iris.SemAdtEnv hlc GF
  | s, args =>
    match args with
    | [(_, I_T)] =>
      match s.typeArgs, s.regionArgs with
      | .cons τ .nil, [] =>
        if hτ : s = mutexSpec τ then
          cast (congrArg (LLBC.Iris.SemAdtEntry hlc GF) hτ.symm) (mutex3SemAdtEntry τ I_T)
        else
          LLBC.Iris.SemAdtEntry.empty s
      | .cons τ .nil, [ρ] =>
        if hτ : s = mutexGuardSpec ρ τ then
          cast (congrArg (LLBC.Iris.SemAdtEntry hlc GF) hτ.symm) (mutexGuardSemAdtEntry ρ τ I_T)
        else
          LLBC.Iris.SemAdtEntry.empty s
      | _, _ => LLBC.Iris.SemAdtEntry.empty s
    | _ => LLBC.Iris.SemAdtEntry.empty s

theorem mutexGuardAdtEnv_wf {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF] :
    LLBC.Iris.WellFormedSemAdtEnv (mutexGuardAdtEnv (hlc := hlc) (GF := GF)) :=
  LLBC.Iris.WellFormedSemAdtEnv.ofEntries _

@[simp]
theorem evalAdtSpecSem_mutex3 {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF] (τ : LLBC.Ty) :
    LLBC.Iris.evalAdtSpecSem (mutexGuardAdtEnv (hlc := hlc) (GF := GF)) (mutexSpec τ) =
      mutex3SemAdtEntry τ (LLBC.Iris.evalTySem (mutexGuardAdtEnv (hlc := hlc) (GF := GF)) τ) := by
  rw [LLBC.Iris.evalAdtSpecSem_eq]
  dsimp only [mutexGuardAdtEnv, LLBC.Iris.evalTyListSem]
  have hta : (mutexSpec τ).typeArgs = .cons τ .nil := rfl
  have hra : (mutexSpec τ).regionArgs = [] := rfl
  rw [hta, hra]
  dsimp only [LLBC.Iris.evalTyListSem]
  rw [dite_eq_left_of_eq_true (eq_true rfl)]
  exact cast_eq _ _

@[simp]
theorem evalAdtSpecSem_mutexGuard {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF] (ρ : LLBC.RegionVar) (τ : LLBC.Ty) :
    LLBC.Iris.evalAdtSpecSem (mutexGuardAdtEnv (hlc := hlc) (GF := GF)) (mutexGuardSpec ρ τ) =
      mutexGuardSemAdtEntry ρ τ (LLBC.Iris.evalTySem (mutexGuardAdtEnv (hlc := hlc) (GF := GF)) τ) := by
  rw [LLBC.Iris.evalAdtSpecSem_eq]
  dsimp only [mutexGuardAdtEnv, LLBC.Iris.evalTyListSem]
  have hta : (mutexGuardSpec ρ τ).typeArgs = .cons τ .nil := rfl
  have hra : (mutexGuardSpec ρ τ).regionArgs = [ρ] := rfl
  rw [hta, hra]
  dsimp only [LLBC.Iris.evalTyListSem]
  rw [dite_eq_left_of_eq_true (eq_true rfl)]
  exact cast_eq _ _

/-- Abstract ADT environment requirement for `Mutex<T>` / `MutexGuard<'ρ, T>`. -/
def HasMutexGuardAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    (env : LLBC.Iris.SemAdtEnv hlc GF) : Prop :=
  (∀ τ : LLBC.Ty,
    LLBC.Iris.evalAdtSpecSem env (mutexSpec τ) =
      mutex3SemAdtEntry τ (LLBC.Iris.evalTySem env τ)) ∧
  (∀ (ρ : LLBC.RegionVar) (τ : LLBC.Ty),
    LLBC.Iris.evalAdtSpecSem env (mutexGuardSpec ρ τ) =
      mutexGuardSemAdtEntry ρ τ (LLBC.Iris.evalTySem env τ))

theorem mutexGuardAdtEnv_hasMutexGuardAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF] :
    HasMutexGuardAdtEnv (mutexGuardAdtEnv (hlc := hlc) (GF := GF)) :=
  ⟨evalAdtSpecSem_mutex3, evalAdtSpecSem_mutexGuard⟩

@[instance_reducible]
noncomputable def chosenMutexGuardGpreS (GF : BundledGFunctors)
    (h : Nonempty (MutexGuardGpreS GF)) : MutexGuardGpreS GF :=
  Classical.choice h

/-- Composable dynamic `SemAdtEnv` used in `LinkedProg` adequacy theorems. -/
noncomputable def dynMutexGuardAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] : LLBC.Iris.SemAdtEnv hlc GF :=
  @dite _ (Nonempty (MutexGuardGpreS GF)) (Classical.propDecidable _)
    (fun h => @mutexGuardAdtEnv hlc GF _ (chosenMutexGuardGpreS GF h))
    (fun _ => LLBC.Iris.SemAdtEnv.empty)

theorem dynMutexGuardAdtEnv_wf {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] :
    LLBC.Iris.WellFormedSemAdtEnv (dynMutexGuardAdtEnv (hlc := hlc) (GF := GF)) := by
  unfold dynMutexGuardAdtEnv
  by_cases h : Nonempty (MutexGuardGpreS GF)
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    exact @mutexGuardAdtEnv_wf hlc GF _ (chosenMutexGuardGpreS GF h)
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    exact LLBC.Iris.WellFormedSemAdtEnv.empty

theorem dynMutexGuardAdtEnv_eq {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] (h : Nonempty (MutexGuardGpreS GF)) :
    letI : MutexGuardGpreS GF := chosenMutexGuardGpreS GF h
    dynMutexGuardAdtEnv (hlc := hlc) (GF := GF) = mutexGuardAdtEnv (hlc := hlc) (GF := GF) := by
  unfold dynMutexGuardAdtEnv
  rw [dite_eq_left_of_eq_true (eq_true h)]

end SemanticAdt

/-! ## Section 3: Extern Signatures, `PL` Decls & Body WPs, `ITree` Specs, & `SpecE` -/

section SpecsAndPL

/-! ### `LLBC.FunSig` Signatures (Aligned `RegionVar := 0`) -/

def mutexNewSigOf (τ : LLBC.Ty) (name : String := "mutex_new") : LLBC.FunSig :=
  { name, regions := [], params := [("x", τ)], retTy := .adt (mutexSpec τ), emitBack := Bool.false }

def mutexIntoInnerSigOf (τ : LLBC.Ty) (name : String := "mutex_into_inner") : LLBC.FunSig :=
  { name, regions := [], params := [("m", .adt (mutexSpec τ))], retTy := τ, emitBack := Bool.false }

def mutexLockSigOf (τ : LLBC.Ty) (name : String := "mutex_lock") : LLBC.FunSig :=
  { name, regions := [0], params := [("m", .ref 0 (.adt (mutexSpec τ)))],
    retTy := .adt (mutexGuardSpec 0 τ), emitBack := Bool.false }

def guardDerefMutSigOf (τ : LLBC.Ty) (name : String := "guard_deref_mut") : LLBC.FunSig :=
  { name, regions := [1, 0],
    params := [("g", .refMut 1 (.adt (mutexGuardSpec 0 τ)))],
    retTy := .refMut 1 τ,
    emitBack := Bool.true }

def guardDerefSigOf (τ : LLBC.Ty) (name : String := "guard_deref") : LLBC.FunSig :=
  { name, regions := [1, 0],
    params := [("g", .ref 1 (.adt (mutexGuardSpec 0 τ)))],
    retTy := .ref 1 τ,
    emitBack := Bool.false }

def guardDropSigOf (τ : LLBC.Ty) (name : String := "guard_drop") : LLBC.FunSig :=
  { name, regions := [0], params := [("g", .adt (mutexGuardSpec 0 τ))],
    retTy := .unit, emitBack := Bool.false }

/-! ### `PL.FunDecl` Implementations & Body WPs -/

def mutexNewPLDeclOf (τ : LLBC.Ty) (name : String := "mutex_new") : PL.FunDecl :=
  { name, params := ["x"], locals := [], retVar := "ret", retSz := 1 + τ.sizeof,
    body := .seq (.assign (.proj (.var "ret") 0) (.op (.lit (.int 0))))
      (.seq (.assign (.proj (.var "ret") 1) (.op (.copy (.var "x") τ.sizeof))) .ret) }

def mutexIntoInnerPLDeclOf (τ : LLBC.Ty) (name : String := "mutex_into_inner") : PL.FunDecl :=
  { name, params := ["m"], locals := [], retVar := "ret", retSz := τ.sizeof,
    body := .seq (.assign (.var "ret") (.op (.copy (.proj (.var "m") 1) τ.sizeof))) .ret }

def mutexLockPLDeclOf (name : String := "mutex_lock") : PL.FunDecl :=
  { name, params := ["m"], locals := [("cas_ok", 1)], retVar := "ret", retSz := 1,
    body :=
      .seq
        (.loop
          (.seq
            (.cas (.var "cas_ok") (.copy (.var "m") 1) (.lit (.int 0)) (.lit (.int 1)))
            (.ite (.copy (.var "cas_ok") 1) (.brk 0) (.cont 0))))
        (.seq (.assign (.var "ret") (.op (.copy (.var "m") 1))) .ret) }

def guardDerefPLBody : PL.Stmt :=
  .seq (.assign (.var "m_ptr") (.op (.copy (.deref (.var "g")) 1)))
    (.seq (.assign (.var "ret") (.rawPtr (.proj (.deref (.var "m_ptr")) 1))) .ret)

def guardDerefMutPLDeclOf (name : String := "guard_deref_mut") : PL.FunDecl :=
  { name, params := ["g"], locals := [("m_ptr", 1)], retVar := "ret", retSz := 1,
    body := guardDerefPLBody }

def guardDerefPLDeclOf (name : String := "guard_deref") : PL.FunDecl :=
  { name, params := ["g"], locals := [("m_ptr", 1)], retVar := "ret", retSz := 1,
    body := guardDerefPLBody }

def guardDropPLDeclOf (name : String := "guard_drop") : PL.FunDecl :=
  { name, params := ["g"], locals := [], retVar := "ret", retSz := 1,
    body :=
      .seq (.atomicStore (.copy (.var "g") 1) (.lit (.int 0)))
        (.seq (.assign (.var "ret") (.op (.lit .unit))) .ret) }

section PLBodyWPs

open PL.Iris _root_.Iris.ProgramLogic

theorem wp_mutex3_new_pl_body {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv} {b_x retBlock : PL.BlockId}
    {sz : Nat} {vs_x : PL.PLVal} {Φ : PL.Iris.RtVal → IProp GF}
    (hsz : 0 < sz) (hlen : vs_x.length = sz)
    (hx : calleeEnv "x" = some b_x) (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz (1 + sz)) -∗
      (⟨retBlock, 0⟩ ↦slice (List.replicate (1 + sz) .bot)) -∗
      ownBlocks [(b_x, vs_x)] -∗
      (▷ Φ (.val (.lit (.int 0) :: vs_x))) -∗
      WP (Expr.callWrap [b_x] retBlock (1 + sz)
        (toRuntimeStmt calleeEnv
          (.seq (.assign (.proj (.var "ret") 0) (.op (.lit (.int 0))))
            (.seq (.assign (.proj (.var "ret") 1) (.op (.copy (.var "x") sz))) .ret)))) @ st; E {{ Φ }} := by
  have _ := hsz
  iintro Hret_sz Hret_sl Hblocks HΦ
  irevert Hblocks; rw [ownBlocks_cons, ownBlocks_nil]; iintro ⟨Hbx_sz, Hbx_sl, _⟩
  irevert Hbx_sz; rw [hlen]; iintro Hbx_sz
  pl_step
  rw [hx, hret]
  dsimp only
  pl_step
  have hsplit : List.replicate (1 + sz) PL.Cell.bot = [.bot] ++ List.replicate sz .bot := by
    rw [show 1 + sz = sz + 1 by omega, List.replicate_succ]; rfl
  irevert Hret_sl; rw [hsplit]
  rw [(pointsToSlice_append ⟨retBlock, 0⟩ (.own 1) [.bot] (List.replicate sz .bot)).to_eq]
  iintro ⟨Hret0, Hret1⟩
  irevert Hret1
  dsimp only [PL.Addr.shift, List.length_cons, List.length_nil, Nat.add_zero]
  iintro Hret1
  pl_bind; pl_bind; pl_step
  iapply (twp_store (addr := ⟨retBlock, 0⟩) (old_vs := [.bot]) (v := [.lit (.int 0)])
    (by simp) rfl) $$ Hret0
  iintro Hret0
  pl_step; pl_bind; pl_bind
  iapply (twp_load (addr := ⟨b_x, 0⟩) (sz := sz) (vs := vs_x) hlen
    (by intro h; simp [h] at hlen; omega)) $$ Hbx_sl
  iintro Hbx_sl
  dsimp only [EctxItem.fillItem]
  pl_bind; pl_step
  iapply (twp_store (addr := ⟨retBlock, 1⟩) (old_vs := List.replicate sz .bot) (v := vs_x)
    (by cases sz <;> simp_all) (by rw [List.length_replicate, hlen])) $$ Hret1
  iintro Hret1
  pl_step; pl_step
  have hret_join : (⟨retBlock, 0⟩ ↦slice [.lit (.int 0)]) ∗ (⟨retBlock, 1⟩ ↦slice vs_x) ⊢@{IProp GF}
      (⟨retBlock, 0⟩ ↦slice (.lit (.int 0) :: vs_x)) := by
    rw [show PL.Cell.lit (.int 0) :: vs_x = [.lit (.int 0)] ++ vs_x from rfl,
      (pointsToSlice_append ⟨retBlock, 0⟩ (.own 1) [.lit (.int 0)] vs_x).to_eq]
    dsimp only [PL.Addr.shift, List.length_cons, List.length_nil, Nat.add_zero]
    iintro ⟨H0, H1⟩; iframe H0 H1
  ihave Hret_all := hret_join $$ [Hret0 Hret1]
  · iframe Hret0 Hret1
  iapply (wp_callWrap_ret [(b_x, vs_x)] (localBlocks := [b_x]) rfl (by simp [hlen]; omega))
    $$ [Hbx_sz Hbx_sl] Hret_sz Hret_all
  · rw [ownBlocks_cons, ownBlocks_nil, hlen]; iframe Hbx_sz Hbx_sl
  · imodintro; iexact HΦ

theorem wp_mutex3_into_inner_pl_body {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv} {b_m retBlock : PL.BlockId}
    {sz : Nat} {flag : PL.Cell} {vs_v : PL.PLVal} {Φ : PL.Iris.RtVal → IProp GF}
    (hsz : 0 < sz) (hlen : vs_v.length = sz)
    (hm : calleeEnv "m" = some b_m) (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz sz) -∗
      (⟨retBlock, 0⟩ ↦slice (List.replicate sz .bot)) -∗
      ownBlocks [(b_m, flag :: vs_v)] -∗
      (▷ Φ (.val vs_v)) -∗
      WP (Expr.callWrap [b_m] retBlock sz
        (toRuntimeStmt calleeEnv
          (.seq (.assign (.var "ret") (.op (.copy (.proj (.var "m") 1) sz))) .ret))) @ st; E {{ Φ }} := by
  have _ := hsz
  iintro Hret_sz Hret_sl Hblocks HΦ
  irevert Hblocks; rw [ownBlocks_cons, ownBlocks_nil]; iintro ⟨Hbm_sz, Hbm_sl, _⟩
  irevert Hbm_sz; rw [show (flag :: vs_v).length = 1 + sz by simp [hlen]; omega]; iintro Hbm_sz
  irevert Hbm_sl
  rw [show flag :: vs_v = [flag] ++ vs_v from rfl,
    (pointsToSlice_append ⟨b_m, 0⟩ (.own 1) [flag] vs_v).to_eq]
  iintro ⟨Hbm0, Hbm1⟩
  irevert Hbm1
  dsimp only [PL.Addr.shift, List.length_cons, List.length_nil, Nat.add_zero]
  iintro Hbm1
  pl_step; rw [hm, hret]; dsimp only
  pl_bind; pl_bind; pl_bind; pl_step; pl_step
  iapply (wp_load (addr := ⟨b_m, 1⟩) (sz := sz) (vs := vs_v) hlen
    (by intro h; simp [h] at hlen; omega)) $$ Hbm1
  iintro !> Hbm1
  iapply (wp_store (addr := ⟨retBlock, 0⟩) (old_vs := List.replicate sz .bot) (v := vs_v)
    (by cases sz <;> simp_all) (by rw [List.length_replicate, hlen])) $$ Hret_sl
  iintro !> Hret_sl
  pl_step; pl_step
  have hbm_join : (⟨b_m, 0⟩ ↦slice [flag]) ∗ (⟨b_m, 1⟩ ↦slice vs_v) ⊢@{IProp GF}
      (⟨b_m, 0⟩ ↦slice (flag :: vs_v)) := by
    rw [show flag :: vs_v = [flag] ++ vs_v from rfl,
      (pointsToSlice_append ⟨b_m, 0⟩ (.own 1) [flag] vs_v).to_eq]
    dsimp only [PL.Addr.shift, List.length_cons, List.length_nil, Nat.add_zero]
    iintro ⟨H0, H1⟩; iframe H0 H1
  ihave Hbm_all := hbm_join $$ [Hbm0 Hbm1]
  · iframe Hbm0 Hbm1
  iapply (wp_callWrap_ret [(b_m, flag :: vs_v)] (localBlocks := [b_m]) rfl hlen)
    $$ [Hbm_sz Hbm_all] Hret_sz Hret_sl
  · rw [ownBlocks_cons, ownBlocks_nil,
      show (flag :: vs_v).length = 1 + sz by simp [hlen]; omega]
    iframe Hbm_sz Hbm_all
  · imodintro; iexact HΦ

end PLBodyWPs

/-! ### `ITree` Models (`SpecE`, domains `"mutex3"` & `"mutexguard"`) -/

mutual
  private theorem llbcTyList_hasMutBorrowsIn_false (R : List LLBC.RegionVar) :
      ∀ τs : LLBC.TyList, τs.hasBorrows = Bool.false → τs.hasMutBorrowsIn R = Bool.false
    | .nil, _ => rfl
    | .cons τ τs, h => by
      simp only [LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at h
      simp [LLBC.TyList.hasMutBorrowsIn,
        llbcTy_hasMutBorrowsIn_false R τ h.1, llbcTyList_hasMutBorrowsIn_false R τs h.2]

  private theorem llbcAdtSpec_hasMutBorrowsIn_false (R : List LLBC.RegionVar) :
      ∀ s : LLBC.AdtSpec, s.hasBorrows = Bool.false → s.hasMutBorrowsIn R = Bool.false
    | .mk name args pad model flags regArgs backModels, h => by
      simp only [LLBC.AdtSpec.hasBorrows, Bool.or_eq_false_iff] at h
      have hargs := llbcTyList_hasMutBorrowsIn_false R args h.2
      simp only [LLBC.AdtSpec.hasMutBorrowsIn, hargs, Bool.or_false, List.any_eq_false]
      intro p hp
      have hp_zip := List.of_mem_zip hp
      cases regArgs with
      | nil => simp at hp_zip
      | cons r rs =>
        have h1 : (!([] : List LLBC.RegionVar).isEmpty) = Bool.false := rfl
        have h2 : (r :: rs).isEmpty = Bool.false := rfl
        simp [h2] at h

  private theorem llbcTy_hasMutBorrowsIn_false (R : List LLBC.RegionVar) :
      ∀ τ : LLBC.Ty, τ.hasBorrows = Bool.false → τ.hasMutBorrowsIn R = Bool.false
    | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
    | .pair τ₁ τ₂, h => by
      simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at h
      simp [LLBC.Ty.hasMutBorrowsIn,
        llbcTy_hasMutBorrowsIn_false R τ₁ h.1, llbcTy_hasMutBorrowsIn_false R τ₂ h.2]
    | .sum τ₁ τ₂, h => by
      simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at h
      simp [LLBC.Ty.hasMutBorrowsIn,
        llbcTy_hasMutBorrowsIn_false R τ₁ h.1, llbcTy_hasMutBorrowsIn_false R τ₂ h.2]
    | .ref _ _, h | .refMut _ _, h => by
      simp [LLBC.Ty.hasBorrows] at h
    | .unsafeCell τ, h => by
      simp only [LLBC.Ty.hasBorrows] at h
      exact llbcTy_hasMutBorrowsIn_false R τ h
    | .adt s, h => by
      simp only [LLBC.Ty.hasBorrows] at h
      exact llbcAdtSpec_hasMutBorrowsIn_false R s h
end

private theorem llbcTy_hasMutBorrowsIn_false_of_sym {τ : LLBC.Ty}
    (hnb : (toSymbolicTy τ).hasBorrows = Bool.false) (R : List LLBC.RegionVar) :
    τ.hasMutBorrowsIn R = Bool.false :=
  llbcTy_hasMutBorrowsIn_false R τ (by rwa [← LLBCSharp.toSymbolicTy_hasBorrows])

def mutex3NewCore (τ : LLBC.Ty) (x : eraseTy (toSymbolicTy τ)) :
    ITree (BaseE ⊕ₑ SpecE) Nat :=
  SpecE.call "mutex3" "new" [toDataVal (toSymbolicTy τ) x]
    (.data (.adt "Mutex" .nat)) (some (1, .bot τ))

def mutex3NewFnOf (τ : LLBC.Ty) (name : String := "mutex_new") :
    FnLean SpecE (mutexNewSigOf τ name).toSymbolicStub :=
  fun x =>
    cast (congrArg (ITree (BaseE ⊕ₑ SpecE)) (UnsafeAutomation.eraseReturn_noRegions (E := SpecE) rfl).symm)
      (mutex3NewCore τ x)

def mutex3IntoInnerCore (τ : LLBC.Ty) (mid : Nat) :
    ITree (BaseE ⊕ₑ SpecE) (eraseTy (toSymbolicTy τ)) :=
  ITree.bind
    (SpecE.call "mutex3" "into_inner" [.adt "Mutex" (.nat mid)]
      (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
    fun z => .ret (dataToEraseTy (toSymbolicTy τ) z)

def mutex3IntoInnerFnOf (τ : LLBC.Ty) (name : String := "mutex_into_inner") :
    FnLean SpecE (mutexIntoInnerSigOf τ name).toSymbolicStub :=
  fun mid =>
    cast (congrArg (ITree (BaseE ⊕ₑ SpecE)) (UnsafeAutomation.eraseReturn_noRegions (E := SpecE) rfl).symm)
      (mutex3IntoInnerCore τ mid)

def mutex3LockCore (τ : LLBC.Ty) (mid : Nat) :
    ITree (BaseE ⊕ₑ SpecE) (Nat × Nat) :=
  ITree.bind
    (SpecE.call "mutex3" "lock_enter" [.adt "Mutex" (.nat mid)]
      (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
    fun z =>
      let hv_z := toDataVal (toSymbolicTy τ) (dataToEraseTy (toSymbolicTy τ) z)
      SpecE.call "mutexguard" "new" [.adt "Mutex" (.nat mid), hv_z]
        (.data (.adt "MutexGuard" (.prod .nat .nat))) (some (1, .bot τ))

def mutex3LockFnOf (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "mutex_lock") :
    FnLean SpecE (mutexLockSigOf τ name).toSymbolicStub :=
  fun mid =>
    cast (congrArg (ITree (BaseE ⊕ₑ SpecE))
      (by
        have hm_any := fun R => llbcTy_hasMutBorrowsIn_false_of_sym hnb R
        simp [LLBCSharp.EraseReturn, mutexLockSigOf, LLBC.FunSig.toSymbolicStub,
          LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows,
          LLBC.AdtSpec.hasMutBorrowsIn, LLBC.TyList.hasMutBorrowsIn, LLBC.AdtSpec.model,
          LLBC.ModelTy.LeanTy, mutexGuardSpec, mutexSpec, hm_any, LLBCSharp.eraseTy]))
      (mutex3LockCore τ mid)

private theorem hasBorrows_false_sym_helpers {τ : LLBCSharp.Ty} (hnb : τ.hasBorrows = Bool.false) :
    (∀ ρ, τ.collectNestedOuterRegions ρ = []) ∧
    (∀ ρ, τ.nestedMutInnerDataTysAt ρ = []) ∧
    (∀ ρ_out ρ_in, τ.nestedMutInnerDataTysForOuter ρ_out ρ_in = []) := by
  induction τ with
  | bool | int | unit | rawPtr _ =>
    simp [LLBCSharp.Ty.collectNestedOuterRegions,
      LLBCSharp.Ty.nestedMutInnerDataTysAt, LLBCSharp.Ty.nestedMutInnerDataTysForOuter]
  | ref _ _ | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at hnb
  | unsafeCell τ ih =>
    simp only [LLBCSharp.Ty.hasBorrows] at hnb
    obtain ⟨h1, _, _⟩ := ih hnb
    exact ⟨fun ρ => h1 ρ,
      fun ρ => by simp [LLBCSharp.Ty.nestedMutInnerDataTysAt],
      fun ρ_out ρ_in => by simp [LLBCSharp.Ty.nestedMutInnerDataTysForOuter]⟩
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    obtain ⟨a1, a2, a3⟩ := ih₀ hnb.1
    obtain ⟨b1, b2, b3⟩ := ih₁ hnb.2
    exact ⟨fun ρ => by simp [LLBCSharp.Ty.collectNestedOuterRegions, a1 ρ, b1 ρ],
      fun ρ => by simp [LLBCSharp.Ty.nestedMutInnerDataTysAt, a2 ρ, b2 ρ],
      fun ρ_out ρ_in => by simp [LLBCSharp.Ty.nestedMutInnerDataTysForOuter, a3 ρ_out ρ_in, b3 ρ_out ρ_in]⟩
  | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    obtain ⟨a1, _, _⟩ := ih₀ hnb.1
    obtain ⟨b1, _, _⟩ := ih₁ hnb.2
    exact ⟨fun ρ => by simp [LLBCSharp.Ty.collectNestedOuterRegions, a1 ρ, b1 ρ],
      fun ρ => by simp [LLBCSharp.Ty.nestedMutInnerDataTysAt],
      fun ρ_out ρ_in => by simp [LLBCSharp.Ty.nestedMutInnerDataTysForOuter]⟩
  | adt s =>
    simp only [LLBCSharp.Ty.hasBorrows] at hnb
    have hreg : s.regionArgs = [] := by
      cases h : s.regionArgs with
      | nil => rfl
      | cons _ _ => simp [h] at hnb
    exact ⟨fun _ => by simp [LLBCSharp.Ty.collectNestedOuterRegions],
      fun _ => by simp [LLBCSharp.Ty.nestedMutInnerDataTysAt],
      fun _ _ => by simp [LLBCSharp.Ty.nestedMutInnerDataTysForOuter]⟩

private theorem nestedMutInnerDataTysForOuter_refMut_hasBorrows_false
    (ρ_out ρ_in ρ' : RegionVar) {τ : LLBCSharp.Ty} (hnb : τ.hasBorrows = Bool.false) :
    LLBCSharp.Ty.nestedMutInnerDataTysForOuter ρ_out ρ_in (.refMut ρ' τ) = [] := by
  simp [LLBCSharp.Ty.nestedMutInnerDataTysForOuter, hnb]

def guardDerefMutCore (τ : LLBC.Ty) (mg : Nat × Nat) :
    ITree (BaseE ⊕ₑ SpecE)
      (eraseTy (toSymbolicTy τ) ×
        EraseBackClosure SpecE [eraseTyData (toSymbolicTy τ)] [.adt "MutexGuard" (.prod .nat .nat)] ×
        (EraseBackClosure SpecE [] [] × EraseBackClosure SpecE [] [])) :=
  ITree.bind
    (SpecE.call "mutexguard" "mut_enter" [.adt "MutexGuard" (.prod (.nat mg.1) (.nat mg.2))]
      (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
    fun z_cur =>
      .ret (dataToEraseTy (toSymbolicTy τ) z_cur,
        ((fun x_new =>
          let hv_new := toDataValD (eraseTyData (toSymbolicTy τ)) x_new
          ITree.bind
            (SpecE.call "mutexguard" "mut_exit"
              [.adt "MutexGuard" (.prod (.nat mg.1) (.nat mg.2)), hv_new]
              (.data .unit) none)
            fun _ => .ret mg),
         (fun _ => .ret (), fun _ => .ret ())))

private theorem giveBackDataTyLLBC?_none_of_hasBorrows_false (R : List LLBC.RegionVar)
    (τ : LLBC.Ty) (h : τ.hasBorrows = Bool.false) :
    LLBCSharp.giveBackDataTyLLBC? R τ = none := by
  let P1 : LLBC.TyList → Prop := fun τs => τs.hasBorrows = Bool.false → LLBCSharp.giveBackDataTyList? R τs = none
  let P2 : LLBC.AdtSpec → Prop := fun s => s.hasBorrows = Bool.false → LLBCSharp.combineAdtBackTys R s = none
  let P3 : LLBC.Ty → Prop := fun τ => τ.hasBorrows = Bool.false → LLBCSharp.giveBackDataTyLLBC? R τ = none
  exact @LLBC.Ty.rec P1 P2 P3
      (fun _ => rfl)
      (fun hd tl ih_hd ih_tl h => by
        simp only [LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at h
        simp [LLBCSharp.giveBackDataTyList?, ih_hd h.1, ih_tl h.2, LLBCSharp.combinePairBackTy])
      (fun name args szm1 m f rs bms ih_args h => by
        simp only [LLBC.AdtSpec.hasBorrows, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
        have hrs : rs = [] := List.isEmpty_iff.mp h.1
        subst hrs
        simp [LLBCSharp.combineAdtBackTys, ih_args h.2, LLBCSharp.combinePairBackTy])
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ _ ih₀ ih₁ h => by
        simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at h
        simp [LLBCSharp.giveBackDataTyLLBC?, ih₀ h.1, ih₁ h.2, LLBCSharp.combinePairBackTy])
      (fun _ _ ih₀ ih₁ h => by
        simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at h
        simp [LLBCSharp.giveBackDataTyLLBC?, ih₀ h.1, ih₁ h.2])
      (fun _ _ _ h => by simp [LLBC.Ty.hasBorrows] at h)
      (fun _ _ _ h => by simp [LLBC.Ty.hasBorrows] at h)
      (fun _ _ _ => rfl)
      (fun _ _ _ => rfl)
      (fun _ ih h => ih h) τ h

private theorem mutexGuardSpec_hasBorrows (ρ : LLBC.RegionVar) (τ : LLBC.Ty) :
    (mutexGuardSpec ρ τ).hasBorrows = Bool.true := rfl

private theorem mutexGuardSpec_flatMut (ρ : LLBC.RegionVar) {τ : LLBC.Ty}
    (ht_hb : τ.hasBorrows = Bool.false) :
    (mutexGuardSpec ρ τ).flatMut = Bool.true := by
  simp [LLBC.AdtSpec.flatMut, LLBC.TyList.flatMut, LLBC.TyList.hasBorrows, ht_hb]

private theorem mutexGuardSpec_containsRegion_self (ρ : LLBC.RegionVar) (τ : LLBC.Ty) :
    (mutexGuardSpec ρ τ).containsRegion ρ = Bool.true := by
  simp [LLBC.AdtSpec.containsRegion]

private theorem mutexGuardSpec_containsRegion_ne {ρ₀ ρ : LLBC.RegionVar}
    (hne : (ρ == ρ₀) = Bool.false) {τ : LLBC.Ty} (ht_cr : τ.containsRegion ρ = Bool.false) :
    (mutexGuardSpec ρ₀ τ).containsRegion ρ = Bool.false := by
  simp [LLBC.AdtSpec.containsRegion, LLBC.TyList.containsRegion, ht_cr]
  exact beq_eq_false_iff_ne.mp hne

private theorem giveBackDataTy?_mutexGuard (R : List LLBC.RegionVar) (ρ : LLBC.RegionVar)
    {τ : LLBC.Ty} (ht_hb : τ.hasBorrows = Bool.false) :
    LLBCSharp.giveBackDataTy? R (.adt (mutexGuardSpec ρ τ)) = none := by
  have hgb := giveBackDataTyLLBC?_none_of_hasBorrows_false R τ ht_hb
  simp [LLBCSharp.giveBackDataTy?, LLBCSharp.combineAdtBackTys,
    LLBCSharp.giveBackDataTyList?, hgb, LLBCSharp.combinePairBackTy]

private theorem collectNestedOuterRegions_refMut_mutexGuard (ρ : RegionVar) {τ : LLBC.Ty}
    (ht_hb : τ.hasBorrows = Bool.false) (ht_cr : ∀ r, τ.containsRegion r = Bool.false) :
    LLBCSharp.Ty.collectNestedOuterRegions ρ (.refMut 1 (.adt (mutexGuardSpec 0 τ))) =
      if ρ = 0 then [1] else [] := by
  have hadt_hb := mutexGuardSpec_hasBorrows 0 τ
  have hadt_fm := mutexGuardSpec_flatMut 0 ht_hb
  have hadt_cr0 := mutexGuardSpec_containsRegion_self 0 τ
  have hc_nil : LLBCSharp.Ty.collectNestedOuterRegions ρ (.adt (mutexGuardSpec 0 τ)) = [] := by
    simp [LLBCSharp.Ty.collectNestedOuterRegions]
  by_cases h0 : ρ = 0
  · subst h0
    simp only [LLBCSharp.Ty.collectNestedOuterRegions, LLBCSharp.Ty.hasBorrows,
      LLBCSharp.Ty.flatMut, LLBCSharp.Ty.containsRegion, hadt_hb, hadt_fm, hadt_cr0,
      ↓reduceIte, List.eraseDups, List.eraseDupsBy]
    rfl
  · have hadt_cr := mutexGuardSpec_containsRegion_ne (by simpa [beq_iff_eq] using h0) (ht_cr ρ)
    simp only [LLBCSharp.Ty.collectNestedOuterRegions, LLBCSharp.Ty.hasBorrows,
      LLBCSharp.Ty.flatMut, LLBCSharp.Ty.containsRegion, hadt_hb, hadt_fm, hadt_cr,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte, h0]

private theorem outerRegionsOfInner_guardDerefMut (τ : LLBC.Ty)
    (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (ht_hb : τ.hasBorrows = Bool.false) (ht_cr : ∀ r, τ.containsRegion r = Bool.false)
    (name : String) (ρ : RegionVar) :
    LLBCSharp.outerRegionsOfInner (guardDerefMutSigOf τ name).toSymbolicStub.params
      (guardDerefMutSigOf τ name).toSymbolicStub.retTy ρ =
      if ρ = 0 then [1] else [] := by
  obtain ⟨hc, _⟩ := hasBorrows_false_sym_helpers hnb
  have hc_ret : LLBCSharp.Ty.collectNestedOuterRegions ρ (.refMut 1 (toSymbolicTy τ)) = [] := by
    simp [LLBCSharp.Ty.collectNestedOuterRegions, hnb, hc]
  have hc_par := collectNestedOuterRegions_refMut_mutexGuard ρ ht_hb ht_cr
  simp only [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
    LLBCSharp.outerRegionsOfInner, List.map_cons, List.map_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, hc_par, hc_ret]
  split <;> rfl

private theorem isNestedInnerRegion_guardDerefMut (τ : LLBC.Ty)
    (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (ht_hb : τ.hasBorrows = Bool.false) (ht_cr : ∀ r, τ.containsRegion r = Bool.false)
    (name : String) (ρ : RegionVar) :
    LLBCSharp.isNestedInnerRegion (guardDerefMutSigOf τ name).toSymbolicStub.params
      (guardDerefMutSigOf τ name).toSymbolicStub.retTy ρ = decide (ρ = 0) := by
  simp only [LLBCSharp.isNestedInnerRegion, outerRegionsOfInner_guardDerefMut τ hnb ht_hb ht_cr]
  split <;> simp [*]

private theorem nestedInnerRegionsOf_guardDerefMut (τ : LLBC.Ty)
    (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (ht_hb : τ.hasBorrows = Bool.false) (ht_cr : ∀ r, τ.containsRegion r = Bool.false)
    (name : String) :
    LLBCSharp.nestedInnerRegionsOf [1, 0]
      ((guardDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
      (guardDerefMutSigOf τ name).toSymbolicStub.retTy = [0] := by
  obtain ⟨hc, _⟩ := hasBorrows_false_sym_helpers hnb
  have hc_ret : ∀ ρ, LLBCSharp.Ty.collectNestedOuterRegions ρ (.refMut 1 (toSymbolicTy τ)) = [] :=
    fun ρ => by simp [LLBCSharp.Ty.collectNestedOuterRegions, hnb, hc]
  have hc1 := collectNestedOuterRegions_refMut_mutexGuard 1 ht_hb ht_cr
  have hc0 := collectNestedOuterRegions_refMut_mutexGuard 0 ht_hb ht_cr
  simp only [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
    LLBCSharp.nestedInnerRegionsOf,
    LLBCSharp.isNestedInnerRegion, LLBCSharp.outerRegionsOfInner,
    List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    hc_ret, hc1, hc0, List.filter_cons, List.filter_nil]
  rfl

private theorem eraseReturnNested_guardDerefMut (τ : LLBC.Ty)
    (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (ht_hb : τ.hasBorrows = Bool.false)
    (ht_cr : ∀ ρ, τ.containsRegion ρ = Bool.false)
    (name : String) :
    LLBCSharp.EraseReturnNested SpecE (guardDerefMutSigOf τ name).toSymbolicStub =
      (eraseTy (toSymbolicTy τ) ×
        EraseBackClosure SpecE [eraseTyData (toSymbolicTy τ)] [.adt "MutexGuard" (.prod .nat .nat)] ×
        (EraseBackClosure SpecE [] [] × EraseBackClosure SpecE [] [])) := by
  obtain ⟨hc, _, _⟩ := hasBorrows_false_sym_helpers hnb
  have hgb : LLBCSharp.giveBackDataTyLLBC? [0] τ = none :=
    giveBackDataTyLLBC?_none_of_hasBorrows_false [0] τ ht_hb
  have hne : (([1] : List LLBCSharp.RegionVar).eraseDups).eraseDups ≠ [] := by decide
  simp [LLBCSharp.EraseReturnNested, LLBCSharp.EraseBackTupleNested,
    LLBCSharp.EraseBackRegionNested, guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub,
    toSymbolicTy, LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows,
    LLBCSharp.isNestedInnerRegion, LLBCSharp.outerRegionsOfInner,
    LLBCSharp.Ty.collectNestedOuterRegions, LLBCSharp.Ty.containsRegion,
    LLBCSharp.Ty.hasBorrows, LLBCSharp.Ty.flatMut,
    LLBC.AdtSpec.name, LLBC.AdtSpec.model,
    LLBC.AdtSpec.hasBorrows, LLBC.AdtSpec.flatMut, LLBC.AdtSpec.containsRegion,
    LLBC.TyList.hasBorrows, LLBC.TyList.flatMut, LLBC.TyList.containsRegion,
    hc, hnb, hgb, hne,
    LLBCSharp.FunDecl.outerChildDataTysAt, LLBCSharp.FunDecl.pipeInDataTysAt,
    LLBCSharp.FunDecl.pipeOutDataTysAt, LLBCSharp.FunDecl.mainInDataTysAt,
    LLBCSharp.FunDecl.mainOutDataTysAt, LLBCSharp.FunDecl.outerBackOutDataTysAt,
    LLBCSharp.FunDecl.backOutDataTysAt, LLBCSharp.FunDecl.remSlotTysFor,
    LLBCSharp.lookupErasedSlotTys,
    LLBCSharp.Ty.mutBorrowDataTysAt, LLBCSharp.Ty.directMutDataTysAt,
    LLBCSharp.Ty.projMutDataTysAt, LLBCSharp.nestedInnerRegionsOf,
    LLBCSharp.outerRegionsOfInnerTys, LLBCSharp.Ty.nestedMutInnerDataTysForOuter,
    LLBCSharp.Ty.nestedMutInnerDataTysAt, LLBCSharp.giveBackDataTy?,
    LLBCSharp.giveBackDataTyList?, LLBCSharp.combinePairBackTy,
    LLBCSharp.combineAdtBackTys, LLBCSharp.eraseTy, mutexGuardSpec, ht_hb, ht_cr]

def guardDerefMutFnOf (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "guard_deref_mut")
    (ht_hb : τ.hasBorrows = Bool.false := by rfl)
    (ht_cr : ∀ ρ, τ.containsRegion ρ = Bool.false := by intro _; rfl) :
    FnLeanNested SpecE (guardDerefMutSigOf τ name).toSymbolicStub :=
  fun mg =>
    cast (congrArg (ITree (BaseE ⊕ₑ SpecE))
      (eraseReturnNested_guardDerefMut τ hnb ht_hb ht_cr name).symm)
      (guardDerefMutCore τ mg)

def guardDerefCore (τ : LLBC.Ty) (mg : Nat × Nat) :
    ITree (BaseE ⊕ₑ SpecE) (eraseTy (toSymbolicTy τ)) :=
  ITree.bind
    (SpecE.call "mutexguard" "deref" [.adt "MutexGuard" (.prod (.nat mg.1) (.nat mg.2))]
      (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
    fun z_cur => .ret (dataToEraseTy (toSymbolicTy τ) z_cur)

def guardDerefFnOf (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "guard_deref") :
    FnLean SpecE (guardDerefSigOf τ name).toSymbolicStub :=
  fun mg =>
    cast (congrArg (ITree (BaseE ⊕ₑ SpecE))
      (by
        have hm_sym : (toSymbolicTy τ).hasMutBorrows = Bool.false :=
          LLBCSharp.IrisWP.hasMutBorrows_false_of_hasBorrows_false hnb
        have hm_any := fun R => llbcTy_hasMutBorrowsIn_false_of_sym hnb R
        simp [LLBCSharp.EraseReturn, guardDerefSigOf, LLBC.FunSig.toSymbolicStub,
          LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows,
          LLBC.AdtSpec.hasMutBorrowsIn, LLBC.TyList.hasMutBorrowsIn, mutexGuardSpec,
          hm_sym, hm_any, LLBCSharp.eraseTy]))
      (guardDerefCore τ mg)

def guardDropCore (τ : LLBC.Ty) (mg : Nat × Nat) : ITree (BaseE ⊕ₑ SpecE) Unit :=
  ITree.bind
    (SpecE.call "mutexguard" "drop" [.adt "MutexGuard" (.prod (.nat mg.1) (.nat mg.2))]
      (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
    fun z_cur =>
      let hv_cur := toDataVal (toSymbolicTy τ) (dataToEraseTy (toSymbolicTy τ) z_cur)
      SpecE.call "mutex3" "lock_exit"
        [.adt "Mutex" (.nat mg.1), hv_cur] (.data .unit) (some (1, .bot τ))

def guardDropFnOf (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "guard_drop") :
    FnLean SpecE (guardDropSigOf τ name).toSymbolicStub :=
  fun mg =>
    cast (congrArg (ITree (BaseE ⊕ₑ SpecE))
      (by
        have hm_any := fun R => llbcTy_hasMutBorrowsIn_false_of_sym hnb R
        simp [LLBCSharp.EraseReturn, guardDropSigOf, LLBC.FunSig.toSymbolicStub,
          LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows,
          LLBC.AdtSpec.hasMutBorrowsIn, LLBC.TyList.hasMutBorrowsIn, mutexGuardSpec, hm_any,
          LLBCSharp.eraseTy]))
      (guardDropCore τ mg)

/-! ### `ExternFun` Packagers & `WellFormed` Lemmas -/

abbrev mutex3NewExternOf (τ : LLBC.Ty) (name : String := "mutex_new") : ExternFun SpecE :=
  ExternFun.ofFnLean (mutexNewSigOf τ name) (mutexNewPLDeclOf τ name) (mutex3NewFnOf τ name)

abbrev mutex3IntoInnerExternOf (τ : LLBC.Ty) (name : String := "mutex_into_inner") :
    ExternFun SpecE :=
  ExternFun.ofFnLean (mutexIntoInnerSigOf τ name) (mutexIntoInnerPLDeclOf τ name)
    (mutex3IntoInnerFnOf τ name)

abbrev mutex3LockExternOf (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "mutex_lock") : ExternFun SpecE :=
  ExternFun.ofFnLean (mutexLockSigOf τ name) (mutexLockPLDeclOf name)
    (mutex3LockFnOf τ hnb name)

abbrev guardDerefMutExternOf (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "guard_deref_mut")
    (ht_hb : τ.hasBorrows = Bool.false := by rfl)
    (ht_cr : ∀ ρ, τ.containsRegion ρ = Bool.false := by intro _; rfl) :
    ExternFunNested SpecE :=
  ExternFunNested.ofFnLeanNested (guardDerefMutSigOf τ name) (guardDerefMutPLDeclOf name)
    (guardDerefMutFnOf τ hnb name ht_hb ht_cr)

abbrev guardDerefExternOf (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "guard_deref") : ExternFun SpecE :=
  ExternFun.ofFnLean (guardDerefSigOf τ name) (guardDerefPLDeclOf name)
    (guardDerefFnOf τ hnb name)

abbrev guardDropExternOf (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "guard_drop") : ExternFun SpecE :=
  ExternFun.ofFnLean (guardDropSigOf τ name) (guardDropPLDeclOf name)
    (guardDropFnOf τ hnb name)

theorem mutex3NewExtern_wf (τ : LLBC.Ty) (name : String) :
    (mutex3NewExternOf τ name).WellFormed :=
  ⟨⟨rfl, rfl, (mutexSpec_sizeof τ).symm, by
    dsimp only [mutex3NewExternOf, ExternFun.ofFnLean, mutexNewPLDeclOf, List.map]
    decide⟩, List.nodup_nil⟩

theorem mutex3IntoInnerExtern_wf (τ : LLBC.Ty) (name : String) :
    (mutex3IntoInnerExternOf τ name).WellFormed :=
  ⟨⟨rfl, rfl, rfl, by
    dsimp only [mutex3IntoInnerExternOf, ExternFun.ofFnLean, mutexIntoInnerPLDeclOf, List.map]
    decide⟩, List.nodup_nil⟩

theorem mutex3LockExtern_wf (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String) :
    (mutex3LockExternOf τ hnb name).WellFormed :=
  ⟨⟨rfl, rfl, rfl, by
    dsimp only [mutex3LockExternOf, ExternFun.ofFnLean, mutexLockPLDeclOf, List.map]
    decide⟩, by dsimp [mutex3LockExternOf, ExternFun.ofFnLean, mutexLockSigOf]; decide⟩

theorem guardDerefMutExtern_wf (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String)
    (ht_hb : τ.hasBorrows = Bool.false := by rfl)
    (ht_cr : ∀ ρ, τ.containsRegion ρ = Bool.false := by intro _; rfl)
    (hwf : funDeclNestedSigWF (guardDerefMutSigOf τ name).toSymbolicStub = Bool.true := by decide) :
    (guardDerefMutExternOf τ hnb name ht_hb ht_cr).WellFormed :=
  ⟨⟨rfl, rfl, rfl, by
    dsimp only [guardDerefMutExternOf, ExternFunNested.ofFnLeanNested, guardDerefMutPLDeclOf, List.map]
    decide⟩, by dsimp [guardDerefMutExternOf, ExternFunNested.ofFnLeanNested, guardDerefMutSigOf]; decide, hwf⟩

theorem guardDerefExtern_wf (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String) :
    (guardDerefExternOf τ hnb name).WellFormed :=
  ⟨⟨rfl, rfl, rfl, by
    dsimp only [guardDerefExternOf, ExternFun.ofFnLean, guardDerefPLDeclOf, List.map]
    decide⟩, by dsimp [guardDerefExternOf, ExternFun.ofFnLean, guardDerefSigOf]; decide⟩

theorem guardDropExtern_wf (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String) :
    (guardDropExternOf τ hnb name).WellFormed :=
  ⟨⟨rfl, rfl, rfl, by
    dsimp only [guardDropExternOf, ExternFun.ofFnLean, guardDropPLDeclOf, List.map]
    decide⟩, by dsimp [guardDropExternOf, ExternFun.ofFnLean, guardDropSigOf]; decide⟩

/-! ### `SpecE` `MagicSpecs` (`"mutex3"` & `"mutexguard"`) & `mutexGuardCinvTok` -/

/-- Client `ITree` capability token for an active `MutexGuard` `(mid, mgid)`, tying `mid` to
    `γ_rd`, owning the client half of `mutex3GuardToken γ_rd mgid`, and holding the `cinv`s. -/
def mutexGuardCinvTok {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF]
    (τ : LLBC.Ty) (mid mgid : _root_.Iris.GName) : IProp GF := iprop%
  ∃ (γ_rd γ_pk γ_sh_lk γ_m : _root_.Iris.GName) (cid_lk : LLBC.CellId)
    (a_m : PL.Addr) (q_m : _root_.Iris.Qp),
    mutexGuardReg mgid (mid, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk, a_m, q_m) ∗
    mutex3RdReg mid γ_rd ∗
    mutex3GuardToken γ_rd mgid ∗
    _root_.Iris.CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_lk) γ_sh_lk
      (LLBC.Iris.P_pcell a_m .int cid_lk γ_sh_lk) ∗
    _root_.Iris.CancelableInvariant.cinv ((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid) γ_m
      (P_mutex3 τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
        a_m mid γ_rd γ_pk γ_sh_lk γ_m cid_lk)

def mutex3LifeMagicSpec {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF] (_γt : LLBC.ThreadId) (c : SpecCall) :
    Option (HoareMagicSpec GF SpecE c) :=
  match c with
  | ⟨"mutex3", "new", args, extra, ret⟩ =>
    match args, extra, ret with
    | [hv_x], some (_, .bot τ), .data (.adt "Mutex" .nat) =>
      some
        { Idx := LLBCSharp.DataVal
          Pre := fun hv => iprop(⌜hv = hv_x ∧ LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝)
          Post := fun hv res => iprop(∃ mid : _root_.Iris.GName,
            ⌜res = mid⌝ ∗
            mutex3Model mid (1 : _root_.Iris.Qp).half (hv, 0) ∗
            mutex3LockFlag mid (1 : _root_.Iris.Qp).half false) }
    | _, _, _ => none
  | ⟨"mutex3", "into_inner", args, extra, ret⟩ =>
    match args, extra, ret with
    | [.adt "Mutex" (.nat mid)], some (_, .bot τ), .data dt =>
      some
        { Idx := Sum LLBCSharp.DataVal (Nat × LLBCSharp.DataVal)
          Pre := fun
            | .inl hv => iprop(⌜dt = eraseTyData (toSymbolicTy τ) ∧
                LLBCSharp.DataValHasTy hv dt⌝ ∗
                mutex3Model mid (1 : _root_.Iris.Qp).half (hv, 0) ∗
                mutex3LockFlag mid (1 : _root_.Iris.Qp).half false)
            | .inr (mgid, hv) => iprop(⌜dt = eraseTyData (toSymbolicTy τ) ∧
                LLBCSharp.DataValHasTy hv dt⌝ ∗ mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv ∗
                mutexGuardCinvTok τ mid mgid)
          Post := fun
            | .inl hv, res => iprop(⌜toDataValD dt res = hv⌝)
            | .inr (_, hv), res => iprop(⌜toDataValD dt res = hv⌝) }
    | _, _, _ => none
  | _ => none

def scopeMutexBody3 {GF : BundledGFunctors} [MutexGuardGpreS GF]
    (mid : _root_.Iris.GName) (P : LLBCSharp.DataVal → IProp GF) (L_inv : IProp GF) :
    IProp GF := iprop%
  (∃ hv : LLBCSharp.DataVal,
    mutex3LockFlag mid (1 : _root_.Iris.Qp).half false ∗
    mutex3Model mid (1 : _root_.Iris.Qp).half (hv, 0) ∗ P hv) ∨
  (mutex3LockFlag mid (1 : _root_.Iris.Qp).half true ∗ L_inv)

private theorem scopeMutexBody3_timeless {GF : BundledGFunctors} [MutexGuardGpreS GF]
    (mid : _root_.Iris.GName) (P : LLBCSharp.DataVal → IProp GF) (L_inv : IProp GF)
    (hp : ∀ hv, BI.Timeless (PROP := IProp GF) (P hv))
    (hl : BI.Timeless (PROP := IProp GF) L_inv) :
    BI.Timeless (PROP := IProp GF) (scopeMutexBody3 mid P L_inv) := by
  unfold scopeMutexBody3
  repeat first
    | (refine @BI.or_timeless _ _ _ _ ?_ ?_)
    | (refine @BI.exists_timeless _ _ _ _ ?_; intro _)
    | (refine @BI.sep_timeless _ _ _ _ ?_ ?_)
    | exact (hp _)
    | exact hl
    | infer_instance

structure Mutex3ScopeAcquireIdx (GF : BundledGFunctors) (mid : _root_.Iris.GName) where
  γ_u : _root_.Iris.GName
  q_u : _root_.Iris.Qp
  P : LLBCSharp.DataVal → IProp GF
  L_inv : IProp GF
  hp_tl : ∀ hv, BI.Timeless (PROP := IProp GF) (P hv)
  hl_tl : BI.Timeless (PROP := IProp GF) L_inv

structure Mutex3ScopeReleaseIdx (GF : BundledGFunctors) (mid : _root_.Iris.GName) where
  γ_u : _root_.Iris.GName
  q_u : _root_.Iris.Qp
  P : LLBCSharp.DataVal → IProp GF
  L_inv : IProp GF
  hp_tl : ∀ hv, BI.Timeless (PROP := IProp GF) (P hv)
  hl_tl : BI.Timeless (PROP := IProp GF) L_inv

def mutex3LockAtomicSpec {GF : BundledGFunctors} [MutexGuardGpreS GF]
    (c : SpecCall) : AtomicMagicSpec GF SpecE c :=
  match c with
  | ⟨"mutex3", "lock_enter", args, extra, ret⟩ =>
    match args, extra, ret with
    | [.adt "Mutex" (.nat mid)], some (_, .bot τ), .data dt =>
      { Idx := LLBCSharp.DataVal
        Pre := fun hv => iprop(⌜dt = eraseTyData (toSymbolicTy τ) ∧
            LLBCSharp.DataValHasTy hv dt⌝ ∗
            mutex3Model mid (1 : _root_.Iris.Qp).half (hv, 0) ∗
            mutex3LockFlag mid (1 : _root_.Iris.Qp).half false)
        Post := fun hv res => iprop(⌜toDataValD dt res = hv⌝ ∗
            mutex3LockFlag mid (1 : _root_.Iris.Qp).half true) }
    | _, _, _ => { Idx := Empty, Pre := Empty.elim, Post := fun e _ => e.elim }
  | ⟨"mutex3", "lock_exit", args, extra, ret⟩ =>
    match args, extra, ret with
    | [.adt "Mutex" (.nat mid), hv_new], some (_, .bot τ), .data .unit =>
      { Idx := Unit
        Pre := fun _ => iprop(⌜LLBCSharp.DataValHasTy hv_new (eraseTyData (toSymbolicTy τ))⌝ ∗
            mutex3LockFlag mid (1 : _root_.Iris.Qp).half true)
        Post := fun _ _ => iprop(mutex3Model mid (1 : _root_.Iris.Qp).half (hv_new, 0) ∗
            mutex3LockFlag mid (1 : _root_.Iris.Qp).half false) }
    | _, _, _ => { Idx := Empty, Pre := Empty.elim, Post := fun e _ => e.elim }
  | _ => { Idx := Empty, Pre := Empty.elim, Post := fun e _ => e.elim }

private theorem mutex3LockAtomicSpec_enter {GF : BundledGFunctors} [MutexGuardGpreS GF]
    (mid : Nat) (n : _root_.Iris.Qp) (τ : LLBC.Ty) (dt : LLBCSharp.DataTy) :
    mutex3LockAtomicSpec (GF := GF)
      ⟨"mutex3", "lock_enter", [.adt "Mutex" (.nat mid)], some (n, .bot τ), .data dt⟩ =
    { Idx := LLBCSharp.DataVal
      Pre := fun hv => iprop(⌜dt = eraseTyData (toSymbolicTy τ) ∧
          LLBCSharp.DataValHasTy hv dt⌝ ∗
          mutex3Model mid (1 : _root_.Iris.Qp).half (hv, 0) ∗
          mutex3LockFlag mid (1 : _root_.Iris.Qp).half false)
      Post := fun hv res => iprop(⌜toDataValD dt res = hv⌝ ∗
          mutex3LockFlag mid (1 : _root_.Iris.Qp).half true) } := rfl

private theorem mutex3LockAtomicSpec_exit {GF : BundledGFunctors} [MutexGuardGpreS GF]
    (mid : Nat) (hv_new : LLBCSharp.DataVal) (n : _root_.Iris.Qp) (τ : LLBC.Ty) :
    mutex3LockAtomicSpec (GF := GF)
      ⟨"mutex3", "lock_exit", [.adt "Mutex" (.nat mid), hv_new], some (n, .bot τ), .data .unit⟩ =
    { Idx := Unit
      Pre := fun _ => iprop(⌜LLBCSharp.DataValHasTy hv_new (eraseTyData (toSymbolicTy τ))⌝ ∗
          mutex3LockFlag mid (1 : _root_.Iris.Qp).half true)
      Post := fun _ _ => iprop(mutex3Model mid (1 : _root_.Iris.Qp).half (hv_new, 0) ∗
          mutex3LockFlag mid (1 : _root_.Iris.Qp).half false) } := rfl

def mutex3LockScopedSpec {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    (c : SpecCall) : Option (HoareMagicSpec GF SpecE c) :=
  match c with
  | ⟨"mutex3", "lock_enter", args, extra, ret⟩ =>
    match args, extra, ret with
    | [.adt "Mutex" (.nat mid)], some (_, .bot τ), .data dt =>
      some
        { Idx := Mutex3ScopeAcquireIdx GF mid
          Pre := fun idx => iprop(⌜dt = eraseTyData (toSymbolicTy τ)⌝ ∗
            _root_.Iris.CancelableInvariant.cinv (userAmgN .@ mid) idx.γ_u
              (scopeMutexBody3 mid idx.P idx.L_inv) ∗
            _root_.Iris.CancelableInvariant.own idx.γ_u idx.q_u ∗
            idx.L_inv)
          Post := fun idx res =>
            iprop(⌜LLBCSharp.DataValHasTy (toDataValD dt res) dt⌝ ∗
              _root_.Iris.CancelableInvariant.own idx.γ_u idx.q_u ∗
              idx.P (toDataValD dt res)) }
    | _, _, _ => none
  | ⟨"mutex3", "lock_exit", args, extra, ret⟩ =>
    match args, extra, ret with
    | [.adt "Mutex" (.nat mid), hv_new], some (_, .bot τ), .data .unit =>
      some
        { Idx := Mutex3ScopeReleaseIdx GF mid
          Pre := fun idx => iprop(⌜LLBCSharp.DataValHasTy hv_new (eraseTyData (toSymbolicTy τ))⌝ ∗
            _root_.Iris.CancelableInvariant.cinv (userAmgN .@ mid) idx.γ_u
              (scopeMutexBody3 mid idx.P idx.L_inv) ∗
            _root_.Iris.CancelableInvariant.own idx.γ_u idx.q_u ∗
            idx.P hv_new)
          Post := fun idx _ =>
            iprop(_root_.Iris.CancelableInvariant.own idx.γ_u idx.q_u ∗ idx.L_inv) }
    | _, _, _ => none
  | _ => none

private def atomicOrHoare {hlc : HasLC} {GF : BundledGFunctors} [_root_.Iris.InvGS_gen hlc GF]
    {E : Effect.{0}} (N : Namespace)
    (sA : ∀ i : E.I, AtomicMagicSpec GF E i)
    (sH_opt : ∀ i : E.I, Option (HoareMagicSpec GF E i)) :
    MagicSpecs GF E where
  run i M Ψ :=
    match sH_opt i with
    | some _ =>
      iprop(|={M}=>
        (MagicSpecs.ofAtomic (E := E) (fun _ => N) sA).run i M Ψ ∨
        (MagicSpecs.ofHoare (E := E) sH_opt).run i M Ψ)
    | none => (MagicSpecs.ofAtomic (E := E) (fun _ => N) sA).run i M Ψ
  ne i M n Ψ₁ Ψ₂ h := by
    cases sH_opt i with
    | none => exact (MagicSpecs.ofAtomic (E := E) (fun _ => N) sA).ne i M n h
    | some _ =>
      dsimp only
      exact BIFUpdate.ne.ne (or_ne.ne
        ((MagicSpecs.ofAtomic (E := E) (fun _ => N) sA).ne i M n h)
        ((MagicSpecs.ofHoare (E := E) sH_opt).ne i M n h))
  wand_fupd i M Ψ₁ Ψ₂ := by
    cases sH_opt i with
    | none => exact (MagicSpecs.ofAtomic (E := E) (fun _ => N) sA).wand_fupd i M Ψ₁ Ψ₂
    | some _ =>
      dsimp only
      iintro Hw H
      imod H
      imodintro
      icases H with (HA | HH)
      · ileft
        iapply ((MagicSpecs.ofAtomic (E := E) (fun _ => N) sA).wand_fupd i M Ψ₁ Ψ₂) $$ Hw HA
      · iright
        iapply ((MagicSpecs.ofHoare (E := E) sH_opt).wand_fupd i M Ψ₁ Ψ₂) $$ Hw HH
  fupd_absorb i M Ψ := by
    cases sH_opt i with
    | none => exact (MagicSpecs.ofAtomic (E := E) (fun _ => N) sA).fupd_absorb i M Ψ
    | some _ => dsimp only; rw [fupd_idem_eq]
  mask_mono i M₁ M₂ hsub Ψ := by
    cases sH_opt i with
    | none => exact (MagicSpecs.ofAtomic (E := E) (fun _ => N) sA).mask_mono i hsub Ψ
    | some _ =>
      dsimp only
      exact (fupd_mask_mono hsub).trans (fupd_mono (or_mono
        ((MagicSpecs.ofAtomic (E := E) (fun _ => N) sA).mask_mono i hsub Ψ)
        ((MagicSpecs.ofHoare (E := E) sH_opt).mask_mono i hsub Ψ)))

def mutex3LockSpecRun {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    (c : SpecCall) (M : CoPset) (Ψ : SpecE.O c → IProp GF) : IProp GF :=
  (atomicOrHoare (E := SpecE) LLBC.Iris.syncN (mutex3LockAtomicSpec (GF := GF))
    (mutex3LockScopedSpec (hlc := hlc) (GF := GF))).run c M Ψ

def mutex3MagicSpecs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    (γt : LLBC.ThreadId) : MagicSpecs GF SpecE where
  run c M Ψ :=
    if c.op = "lock_enter" ∨ c.op = "lock_exit" then
      (atomicOrHoare (E := SpecE) LLBC.Iris.syncN (mutex3LockAtomicSpec (GF := GF))
        (mutex3LockScopedSpec (hlc := hlc) (GF := GF))).run c M Ψ
    else
      (MagicSpecs.ofHoare (E := SpecE) (mutex3LifeMagicSpec γt)).run c M Ψ
  ne c M n _ _ h := by
    split
    · exact (atomicOrHoare (E := SpecE) LLBC.Iris.syncN (mutex3LockAtomicSpec (GF := GF))
        (mutex3LockScopedSpec (hlc := hlc) (GF := GF))).ne c M n h
    · exact (MagicSpecs.ofHoare (E := SpecE) (mutex3LifeMagicSpec γt)).ne c M n h
  wand_fupd c M Ψ₁ Ψ₂ := by
    split
    · exact (atomicOrHoare (E := SpecE) LLBC.Iris.syncN (mutex3LockAtomicSpec (GF := GF))
        (mutex3LockScopedSpec (hlc := hlc) (GF := GF))).wand_fupd c M Ψ₁ Ψ₂
    · exact (MagicSpecs.ofHoare (E := SpecE) (mutex3LifeMagicSpec γt)).wand_fupd c M Ψ₁ Ψ₂
  fupd_absorb c M Ψ := by
    split
    · exact (atomicOrHoare (E := SpecE) LLBC.Iris.syncN (mutex3LockAtomicSpec (GF := GF))
        (mutex3LockScopedSpec (hlc := hlc) (GF := GF))).fupd_absorb c M Ψ
    · exact (MagicSpecs.ofHoare (E := SpecE) (mutex3LifeMagicSpec γt)).fupd_absorb c M Ψ
  mask_mono c _ _ hsub Ψ := by
    split
    · exact (atomicOrHoare (E := SpecE) LLBC.Iris.syncN (mutex3LockAtomicSpec (GF := GF))
        (mutex3LockScopedSpec (hlc := hlc) (GF := GF))).mask_mono c hsub Ψ
    · exact (MagicSpecs.ofHoare (E := SpecE) (mutex3LifeMagicSpec γt)).mask_mono c hsub Ψ

def mutexGuardMagicSpec {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF] (_γt : LLBC.ThreadId) (c : SpecCall) :
    Option (HoareMagicSpec GF SpecE c) :=
  match c with
  | ⟨"mutexguard", "new", args, extra, ret⟩ =>
    match args, extra, ret with
    | [.adt "Mutex" (.nat mid), hv], some (_, .bot τ),
        .data (.adt "MutexGuard" (.prod .nat .nat)) =>
      some
        { Idx := Unit
          Pre := fun _ => iprop(True)
          Post := fun _ (p : Nat × Nat) =>
            iprop(⌜p.1 = mid⌝ ∗ mutexGuardModel p.2 (1 : _root_.Iris.Qp).half hv ∗
              mutexGuardCinvTok τ mid p.2) }
    | _, _, _ => none
  | ⟨"mutexguard", "mut_enter", args, extra, ret⟩ =>
    match args, extra, ret with
    | [.adt "MutexGuard" (.prod (.nat _mid) (.nat mgid))], some (_, .bot _τ), .data τ_D =>
      some
        { Idx := LLBCSharp.DataVal
          Pre := fun hv => mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv
          Post := fun hv r => iprop(⌜LLBC.toDataValD τ_D r = hv⌝) }
    | _, _, _ => none
  | ⟨"mutexguard", "mut_exit", args, extra, ret⟩ =>
    match args, extra, ret with
    | [.adt "MutexGuard" (.prod (.nat _mid) (.nat mgid)), hv_new], none, .data .unit =>
      some
        { Idx := Unit
          Pre := fun _ => iprop(True)
          Post := fun _ _ => mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_new }
    | _, _, _ => none
  | ⟨"mutexguard", "deref", args, extra, ret⟩ =>
    match args, extra, ret with
    | [.adt "MutexGuard" (.prod (.nat _mid) (.nat mgid))], some (_, .bot _τ), .data τ_D =>
      some
        { Idx := LLBCSharp.DataVal
          Pre := fun hv => mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv
          Post := fun hv r => iprop(⌜LLBC.toDataValD τ_D r = hv⌝ ∗
            mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv) }
    | _, _, _ => none
  | ⟨"mutexguard", "drop", args, extra, ret⟩ =>
    match args, extra, ret with
    | [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))], some (_, .bot τ), .data τ_D =>
      some
        { Idx := LLBCSharp.DataVal
          Pre := fun hv =>
            iprop(mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv ∗ mutexGuardCinvTok τ mid mgid)
          Post := fun hv r => iprop(⌜LLBC.toDataValD τ_D r = hv⌝) }
    | _, _, _ => none
  | _ => none

def mutexGuardAllMagicSpecs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    (γt : LLBC.ThreadId) : MagicSpecs GF SpecE :=
  MagicSpecs.ofDomains fun d =>
    if d = "mutex3" then mutex3MagicSpecs γt
    else if d = "mutexguard" then MagicSpecs.ofHoare (E := SpecE) (mutexGuardMagicSpec γt)
    else MagicSpecs.empty

def HasMutexGuardMagicSpecs {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    (MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE) : Prop :=
  (∀ γt c M Ψ, c.domain = "mutex3" →
    (MSpecs γt).run c M Ψ ⊢ (mutex3MagicSpecs γt).run c M Ψ) ∧
  (∀ γt c M Ψ, c.domain = "mutexguard" →
    (MSpecs γt).run c M Ψ ⊢ (MagicSpecs.ofHoare (E := SpecE) (mutexGuardMagicSpec γt)).run c M Ψ)

theorem hasMutexGuardMagicSpecs_self {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF] :
    HasMutexGuardMagicSpecs (mutexGuardAllMagicSpecs (hlc := hlc) (GF := GF)) := by
  constructor
  · intro γt c M Ψ hc
    dsimp only [mutexGuardAllMagicSpecs, MagicSpecs.ofDomains]
    rw [hc]; simp only [↓reduceIte]
    exact BI.entails_refl
  · intro γt c M Ψ hc
    dsimp only [mutexGuardAllMagicSpecs, MagicSpecs.ofDomains]
    rw [hc]
    have hne : (("mutexguard" : String) = "mutex3") = False := by decide
    simp only [hne, ↓reduceIte]
    exact BI.entails_refl

def MutexGuardMagicSpecsIn {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    (γt : LLBC.ThreadId) (MSpec : MagicSpecs GF SpecE) : Prop :=
  (∀ c M Ψ, c.domain = "mutex3" →
    (mutex3MagicSpecs γt).run c M Ψ ⊢ MSpec.run c M Ψ) ∧
  (∀ c M Ψ, c.domain = "mutexguard" →
    (MagicSpecs.ofHoare (E := SpecE) (mutexGuardMagicSpec γt)).run c M Ψ ⊢ MSpec.run c M Ψ)

theorem mutexGuardMagicSpecsIn_self {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    (γt : LLBC.ThreadId) :
    MutexGuardMagicSpecsIn γt (mutexGuardAllMagicSpecs (hlc := hlc) (GF := GF) γt) := by
  constructor
  · intro c M Ψ hc
    dsimp only [mutexGuardAllMagicSpecs, MagicSpecs.ofDomains]
    rw [hc]; simp only [↓reduceIte]
    exact BI.entails_refl
  · intro c M Ψ hc
    dsimp only [mutexGuardAllMagicSpecs, MagicSpecs.ofDomains]
    rw [hc]
    have hne : (("mutexguard" : String) = "mutex3") = False := by decide
    simp only [hne, ↓reduceIte]
    exact BI.entails_refl

private theorem wpWith_mutex3_unpack {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hm : HasMutexGuardMagicSpecs MSpecs)
    {E : CoPset} {Φ_panic : IProp GF} (c : SpecCall) {Ψ : SpecE.O c → IProp GF}
    (hdom : c.domain = "mutex3")
    (hnop : ¬ (c.op = "lock_enter" ∨ c.op = "lock_exit"))
    (s : HoareMagicSpec GF SpecE c)
    (hs : mutex3LifeMagicSpec (hlc := hlc) (GF := GF) γt c = some s) :
    wpWith (MSpecs γt) E Φ_panic (SpecE.call c.domain c.op c.args c.ret c.extra) Ψ ⊢
      |={E}=> ∃ x : s.Idx, s.Pre x ∗
        (∀ r : SpecE.O c, s.Post x r ={E}=∗ Ψ r) := by
  dsimp only [SpecE.call]
  rw [wpWith_trigger_inr (E := SpecE)]
  refine BI.entails_trans (hm.1 γt c E Ψ hdom) ?_
  dsimp only [mutex3MagicSpecs]
  simp only [hnop, ↓reduceIte, MagicSpecs.ofHoare, hs]
  exact BI.entails_refl

private theorem wpWith_mutex3_lock_unpack {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hm : HasMutexGuardMagicSpecs MSpecs)
    {E : CoPset} {Φ_panic : IProp GF} (c : SpecCall) {Ψ : SpecE.O c → IProp GF}
    (hdom : c.domain = "mutex3")
    (hop : c.op = "lock_enter" ∨ c.op = "lock_exit")
    (sH : HoareMagicSpec GF SpecE c)
    (hsH : mutex3LockScopedSpec (hlc := hlc) (GF := GF) c = some sH) :
    let sA := mutex3LockAtomicSpec (GF := GF) c
    wpWith (MSpecs γt) E Φ_panic (SpecE.call c.domain c.op c.args c.ret c.extra) Ψ ⊢
      |={E}=>
        (|={E \ ↑LLBC.Iris.syncN, ∅}=> ∃ x : sA.Idx, sA.Pre x ∗
          (∀ r : SpecE.O c, sA.Post x r ={∅, E \ ↑LLBC.Iris.syncN}=∗ |={E}=> Ψ r)) ∨
        (∃ x : sH.Idx, sH.Pre x ∗ (∀ r : SpecE.O c, sH.Post x r ={E}=∗ Ψ r)) := by
  dsimp only [SpecE.call]
  rw [wpWith_trigger_inr (E := SpecE)]
  refine BI.entails_trans (hm.1 γt c E Ψ hdom) ?_
  dsimp only [mutex3MagicSpecs]
  simp only [hop, ↓reduceIte, atomicOrHoare, hsH, MagicSpecs.ofAtomic, MagicSpecs.ofHoare]
  iintro H
  imod H
  icases H with (HA | HH)
  · imod HA; imodintro; ileft; iexact HA
  · imod HH; imodintro; iright; iexact HH

private theorem wpWith_mutexguard_unpack {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hm : HasMutexGuardMagicSpecs MSpecs)
    {E : CoPset} {Φ_panic : IProp GF} (c : SpecCall) {Ψ : SpecE.O c → IProp GF}
    (hdom : c.domain = "mutexguard")
    (s : HoareMagicSpec GF SpecE c)
    (hs : mutexGuardMagicSpec (hlc := hlc) (GF := GF) γt c = some s) :
    wpWith (MSpecs γt) E Φ_panic (SpecE.call c.domain c.op c.args c.ret c.extra) Ψ ⊢
      |={E}=> ∃ x : s.Idx, s.Pre x ∗
        (∀ r : SpecE.O c, s.Post x r ={E}=∗ Ψ r) := by
  dsimp only [SpecE.call]
  rw [wpWith_trigger_inr (E := SpecE)]
  refine BI.entails_trans (hm.2 γt c E Ψ hdom) ?_
  simp only [MagicSpecs.ofHoare, hs]
  exact BI.entails_refl

private theorem hasMutexGuardMagicSpecs_of_gs_eq {hlc : HasLC} {GF : BundledGFunctors}
    [invGS : _root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {inst₁ inst₂ : LLBC.Iris.LLBCGS hlc GF} (h : inst₁ = inst₂)
    {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE} :
    @HasMutexGuardMagicSpecs hlc GF inst₁ invGS _ MSpecs →
    @HasMutexGuardMagicSpecs hlc GF inst₂ invGS _ MSpecs := by
  subst h; exact id

private theorem mutexGuardCinvTok_agree {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF]
    {τ : LLBC.Ty} {mid mgid : _root_.Iris.GName}
    {γ_rd1 γ_pk1 γ_sh_lk1 γ_m1 : _root_.Iris.GName} {cid_lk1 : LLBC.CellId}
    {a_m1 : PL.Addr} {q_m1 : _root_.Iris.Qp} :
    ⊢@{IProp GF} mutexGuardCinvTok τ mid mgid -∗
      mutexGuardReg mgid (mid, γ_rd1, γ_pk1, γ_sh_lk1, γ_m1, cid_lk1, a_m1, q_m1) -∗
      mutex3RdReg mid γ_rd1 ∗
      mutex3GuardToken γ_rd1 mgid ∗
      _root_.Iris.CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_lk1) γ_sh_lk1
        (LLBC.Iris.P_pcell a_m1 .int cid_lk1 γ_sh_lk1) ∗
      _root_.Iris.CancelableInvariant.cinv ((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid) γ_m1
        (P_mutex3 τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
          a_m1 mid γ_rd1 γ_pk1 γ_sh_lk1 γ_m1 cid_lk1) := by
  iintro Htok #Hreg1
  iunfold mutexGuardCinvTok at Htok
  icases Htok with ⟨%γ_rd2, %γ_pk2, %γ_sh_lk2, %γ_m2, %cid_lk2, %a_m2, %q_m2,
    #Hreg2, #HrdReg, HrdTok, #Hc_lk2, #Hc_m2⟩
  icases mutexGuardReg_agree $$ Hreg1 Hreg2 with %heq
  simp only [Prod.mk.injEq] at heq
  rcases heq with ⟨_, hrd, hpk, hsh, hgm, hcid, ha, hq⟩
  subst hrd hpk hsh hgm hcid ha hq
  iframe HrdReg HrdTok Hc_lk2 Hc_m2

/-! ### High-Level ITree Trigger Specs (`MutexGuardMagicSpecsIn`) -/

theorem wp_mutex3_new_trigger {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (x : eraseTy (toSymbolicTy τ)) :
    let hv_x := toDataVal (toSymbolicTy τ) x;
    ⊢@{IProp GF} ⌜LLBCSharp.DataValHasTy hv_x (eraseTyData (toSymbolicTy τ))⌝ -∗
      wpWith MSpec M Φ_panic
        (SpecE.call "mutex3" "new" [hv_x] (.data (.adt "Mutex" .nat)) (some (1, .bot τ)))
        (fun mid => iprop(mutex3Model mid (1 : _root_.Iris.Qp).half (hv_x, 0) ∗
          mutex3LockFlag mid (1 : _root_.Iris.Qp).half false)) := by
  iintro %hdt
  dsimp only [SpecE.call]
  rw [wpWith_trigger_inr (E := SpecE)]
  iapply (hm.1 _ _ _ (rfl : _ = "mutex3"))
  dsimp only [mutex3MagicSpecs]
  simp only [show ¬ (("new" : String) = "lock_enter" ∨ "new" = "lock_exit") by decide,
    ↓reduceIte, MagicSpecs.ofHoare, mutex3LifeMagicSpec]
  imodintro
  iexists (toDataVal (toSymbolicTy τ) x)
  isplitl []
  · ipureintro; exact ⟨rfl, hdt⟩
  · iintro %mid ⟨%mid', %hm_eq, Hmod, Hlf⟩
    subst hm_eq
    imodintro; iframe Hmod Hlf

theorem wp_mutex3_into_inner_unlocked_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (mid : Nat) (hv : LLBCSharp.DataVal) :
    ⊢@{IProp GF} ⌜LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ -∗
      mutex3Model mid (1 : _root_.Iris.Qp).half (hv, 0) -∗
      mutex3LockFlag mid (1 : _root_.Iris.Qp).half false -∗
      wpWith MSpec M Φ_panic
        (SpecE.call "mutex3" "into_inner" [.adt "Mutex" (.nat mid)]
          (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
        (fun z => iprop(⌜toDataValD (eraseTyData (toSymbolicTy τ)) z = hv⌝)) := by
  iintro %hdt Hmod Hlf
  dsimp only [SpecE.call]
  rw [wpWith_trigger_inr (E := SpecE)]
  iapply (hm.1 _ _ _ (rfl : _ = "mutex3"))
  dsimp only [mutex3MagicSpecs]
  simp only [show ¬ (("into_inner" : String) = "lock_enter" ∨ "into_inner" = "lock_exit") by decide,
    ↓reduceIte, MagicSpecs.ofHoare, mutex3LifeMagicSpec]
  imodintro
  iexists (.inl hv)
  isplitl [Hmod Hlf]
  · isplitl []
    · ipureintro; exact ⟨trivial, hdt⟩
    · iframe Hmod Hlf
  · iintro %z %hz
    imodintro; ipureintro; exact hz

theorem wp_mutex3_into_inner_leaked_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (mid mgid : Nat) (hv : LLBCSharp.DataVal) :
    ⊢@{IProp GF} ⌜LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ -∗
      mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv -∗
      mutexGuardCinvTok τ mid mgid -∗
      wpWith MSpec M Φ_panic
        (SpecE.call "mutex3" "into_inner" [.adt "Mutex" (.nat mid)]
          (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
        (fun z => iprop(⌜toDataValD (eraseTyData (toSymbolicTy τ)) z = hv⌝)) := by
  iintro %hdt Hmg Htok
  dsimp only [SpecE.call]
  rw [wpWith_trigger_inr (E := SpecE)]
  iapply (hm.1 _ _ _ (rfl : _ = "mutex3"))
  dsimp only [mutex3MagicSpecs]
  simp only [show ¬ (("into_inner" : String) = "lock_enter" ∨ "into_inner" = "lock_exit") by decide,
    ↓reduceIte, MagicSpecs.ofHoare, mutex3LifeMagicSpec]
  imodintro
  iexists (.inr (mgid, hv))
  isplitl [Hmg Htok]
  · isplitl []
    · ipureintro; exact ⟨trivial, hdt⟩
    · iframe Hmg Htok
  · iintro %z %hz
    imodintro; ipureintro; exact hz

theorem wp_mutex3_lock_trigger {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (_hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (mid : Nat) (x : eraseTy (toSymbolicTy τ)) :
    let hv := toDataVal (toSymbolicTy τ) x;
    ⊢@{IProp GF} ⌜LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ -∗
      mutex3Model mid (1 : _root_.Iris.Qp).half (hv, 0) -∗
      mutex3LockFlag mid (1 : _root_.Iris.Qp).half false -∗
      wpWith MSpec M Φ_panic (mutex3LockCore τ mid)
        (fun p : Nat × Nat => iprop(⌜p.1 = mid⌝ ∗
          mutexGuardModel p.2 (1 : _root_.Iris.Qp).half hv ∗
          mutexGuardCinvTok τ mid p.2 ∗
          mutex3LockFlag mid (1 : _root_.Iris.Qp).half true)) := by
  intro hv
  iintro %hdt Hmod Hlf
  dsimp only [mutex3LockCore, SpecE.call]
  rw [wpWith_bind_eq, wpWith_trigger_inr (E := SpecE)]
  iapply (hm.1 _ M _ (rfl : _ = "mutex3"))
  dsimp only [mutex3MagicSpecs]
  simp only [_root_.true_or, ↓reduceIte, atomicOrHoare, MagicSpecs.ofAtomic,
    mutex3LockScopedSpec, mutex3LockAtomicSpec_enter]
  imodintro
  ileft
  imodintro
  iapply (_root_.Iris.fupd_mask_intro _root_.Iris.Std.LawfulSet.empty_subset)
  iintro Hmask
  iexists hv
  isplitl [Hmod Hlf]
  · isplitl []
    · ipureintro; exact ⟨trivial, hdt⟩
    · iframe Hmod Hlf
  · iintro %z ⟨%hz, Hlf'⟩
    imod Hmask
    have hhv_z : toDataVal (toSymbolicTy τ) (dataToEraseTy (toSymbolicTy τ) z) = hv := by
      rw [toDataVal_dataToEraseTy]; exact hz
    rw [hhv_z, wpWith_trigger_inr (E := SpecE)]
    iapply (hm.2 _ M _ (rfl : _ = "mutexguard"))
    simp only [MagicSpecs.ofHoare, mutexGuardMagicSpec]
    imodintro; iexists ()
    isplitl []
    · ipureintro; trivial
    · imodintro; imodintro
      iintro %p ⟨%hp1, Hmg, Htok⟩
      imodintro
      isplit
      · ipureintro; exact hp1
      · iframe Hmg Htok Hlf'

theorem wp_mutex3_lock_atomic_trigger {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (mid : Nat) (Q : LLBCSharp.DataVal → Nat → IProp GF) :
    ⊢@{IProp GF}
      (|={M \ ↑LLBC.Iris.syncN, ∅}=>
        ∃ hv : LLBCSharp.DataVal,
          ⌜LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ ∗
          mutex3Model mid (1 : _root_.Iris.Qp).half (hv, 0) ∗
          mutex3LockFlag mid (1 : _root_.Iris.Qp).half false ∗
          (mutex3LockFlag mid (1 : _root_.Iris.Qp).half true ={∅, M \ ↑LLBC.Iris.syncN}=∗
            ∀ mgid : Nat,
              mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv -∗
              mutexGuardCinvTok τ mid mgid -∗
              |={M}=> Q hv mgid)) -∗
      wpWith MSpec M Φ_panic (mutex3LockCore τ mid)
        (fun p : Nat × Nat => iprop(⌜p.1 = mid⌝ ∗
          ∃ hv : LLBCSharp.DataVal, Q hv p.2)) := by
  iintro Hau
  dsimp only [mutex3LockCore, SpecE.call]
  rw [wpWith_bind_eq, wpWith_trigger_inr (E := SpecE)]
  iapply (hm.1 _ M _ (rfl : _ = "mutex3"))
  dsimp only [mutex3MagicSpecs]
  simp only [_root_.true_or, ↓reduceIte, atomicOrHoare, MagicSpecs.ofAtomic,
    mutex3LockScopedSpec, mutex3LockAtomicSpec_enter]
  imodintro
  ileft
  imodintro
  imod Hau with ⟨%hv, %hdt, Hmod, Hlf, Hclose⟩
  imodintro
  iexists hv
  isplitl [Hmod Hlf]
  · isplitl []
    · ipureintro; exact ⟨trivial, hdt⟩
    · iframe Hmod Hlf
  · iintro %z ⟨%hz, Hlf'⟩
    imod Hclose $$ Hlf' with Hcont
    imodintro
    have hhv_z : toDataVal (toSymbolicTy τ) (dataToEraseTy (toSymbolicTy τ) z) = hv := by
      rw [toDataVal_dataToEraseTy]; exact hz
    rw [hhv_z, wpWith_trigger_inr (E := SpecE)]
    iapply (hm.2 _ M _ (rfl : _ = "mutexguard"))
    simp only [MagicSpecs.ofHoare, mutexGuardMagicSpec]
    imodintro; iexists ()
    isplitl []
    · ipureintro; trivial
    · imodintro
      iintro %p ⟨%hp1, Hmg, Htok⟩
      imod Hcont $$ %p.2 Hmg Htok with HQ
      imodintro
      isplit
      · ipureintro; exact hp1
      · iexists hv; iexact HQ

theorem wp_mutex3_lock_scoped_trigger {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (mid γ_u : Nat) (q_u : _root_.Iris.Qp)
    (P : LLBCSharp.DataVal → IProp GF) (L_inv : IProp GF)
    (hp : ∀ hv, BI.Timeless (PROP := IProp GF) (P hv))
    (hl : BI.Timeless (PROP := IProp GF) L_inv) :
    ⊢@{IProp GF}
      _root_.Iris.CancelableInvariant.cinv (userAmgN .@ mid) γ_u
        (scopeMutexBody3 mid P L_inv) -∗
      _root_.Iris.CancelableInvariant.own γ_u q_u -∗
      L_inv -∗
      wpWith MSpec M Φ_panic (mutex3LockCore τ mid)
        (fun p : Nat × Nat => iprop(⌜p.1 = mid⌝ ∗
          ∃ hv : LLBCSharp.DataVal,
            ⌜LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ ∗
            _root_.Iris.CancelableInvariant.own γ_u q_u ∗
            P hv ∗
            mutexGuardModel p.2 (1 : _root_.Iris.Qp).half hv ∗
            mutexGuardCinvTok τ mid p.2)) := by
  iintro #Hcu Hou HL
  dsimp only [mutex3LockCore, SpecE.call]
  rw [wpWith_bind_eq, wpWith_trigger_inr (E := SpecE)]
  iapply (hm.1 _ M _ (rfl : _ = "mutex3"))
  dsimp only [mutex3MagicSpecs]
  simp only [_root_.true_or, ↓reduceIte, atomicOrHoare, MagicSpecs.ofHoare, mutex3LockScopedSpec]
  imodintro
  iright
  imodintro
  iexists { γ_u := γ_u, q_u := q_u, P := P, L_inv := L_inv, hp_tl := hp, hl_tl := hl }
  isplitl [Hou HL]
  · isplitl []; · ipureintro; trivial
    iframe Hcu Hou HL
  · iintro %z ⟨%hdt, Hou', HP⟩
    imodintro
    have hhv_z : toDataVal (toSymbolicTy τ) (dataToEraseTy (toSymbolicTy τ) z) =
        toDataValD (eraseTyData (toSymbolicTy τ)) z :=
      toDataVal_dataToEraseTy (toSymbolicTy τ) z
    rw [hhv_z, wpWith_trigger_inr (E := SpecE)]
    iapply (hm.2 _ M _ (rfl : _ = "mutexguard"))
    simp only [MagicSpecs.ofHoare, mutexGuardMagicSpec]
    imodintro; iexists ()
    isplitl []
    · ipureintro; trivial
    · iintro %p ⟨%hp1, Hmg, Htok⟩
      imodintro
      isplit
      · ipureintro; exact hp1
      · iexists (toDataValD (eraseTyData (toSymbolicTy τ)) z)
        isplitl []; · ipureintro; exact hdt
        iframe Hou' HP Hmg Htok

theorem wp_guard_deref_mut_trigger {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (mid mgid : Nat) (x_cur : eraseTy (toSymbolicTy τ)) :
    let hv_cur := toDataVal (toSymbolicTy τ) x_cur;
    ⊢@{IProp GF}
      mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur -∗
      wpWith MSpec M Φ_panic (guardDerefMutCore τ (mid, mgid))
        (fun tup =>
          iprop(⌜toDataVal (toSymbolicTy τ) tup.1 = hv_cur⌝ ∗
            ∀ x_new : eraseDataTy (eraseTyData (toSymbolicTy τ)),
              let hv_new := toDataValD (eraseTyData (toSymbolicTy τ)) x_new;
              wpWith MSpec M Φ_panic (tup.2.1 x_new)
                (fun rm' => iprop(⌜rm' = (mid, mgid)⌝ ∗
                  mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_new)))) := by
  intro hv_cur
  iintro Hmg
  dsimp only [guardDerefMutCore, SpecE.call]
  rw [wpWith_bind_eq, wpWith_trigger_inr (E := SpecE)]
  iapply (hm.2 _ M _ (rfl : _ = "mutexguard"))
  simp only [MagicSpecs.ofHoare, mutexGuardMagicSpec]
  imodintro; iexists hv_cur
  isplitl [Hmg]
  · iexact Hmg
  · iintro %z_cur %hz
    rw [wpWith_ret]
    imodintro
    imodintro
    isplit
    · ipureintro; rw [toDataVal_dataToEraseTy]; exact hz
    · iintro %x_new
      dsimp only [SpecE.call]
      rw [wpWith_bind_eq, wpWith_trigger_inr (E := SpecE)]
      iapply (hm.2 _ M _ (rfl : _ = "mutexguard"))
      simp only [MagicSpecs.ofHoare, mutexGuardMagicSpec]
      imodintro; iexists ()
      isplitl []
      · ipureintro; trivial
      · iintro %_ Hmg'
        rw [wpWith_ret]
        imodintro
        imodintro
        isplit
        · ipureintro; rfl
        · iexact Hmg'

theorem wp_guard_deref_trigger {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (mid mgid : Nat) (x_cur : eraseTy (toSymbolicTy τ)) :
    let hv_cur := toDataVal (toSymbolicTy τ) x_cur;
    ⊢@{IProp GF}
      mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur -∗
      wpWith MSpec M Φ_panic (guardDerefCore τ (mid, mgid))
        (fun x_out => iprop(⌜toDataVal (toSymbolicTy τ) x_out = hv_cur⌝ ∗
          mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur)) := by
  intro hv_cur
  iintro Hmg
  dsimp only [guardDerefCore, SpecE.call]
  rw [wpWith_bind_eq, wpWith_trigger_inr (E := SpecE)]
  iapply (hm.2 _ M _ (rfl : _ = "mutexguard"))
  simp only [MagicSpecs.ofHoare, mutexGuardMagicSpec]
  imodintro; iexists hv_cur
  isplitl [Hmg]
  · iexact Hmg
  · iintro %z_cur ⟨%hz, Hmg'⟩
    rw [wpWith_ret]
    imodintro
    imodintro
    isplit
    · ipureintro; rw [toDataVal_dataToEraseTy]; exact hz
    · iexact Hmg'

theorem wp_guard_drop_trigger {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (mid mgid : Nat) (x_cur : eraseTy (toSymbolicTy τ)) :
    let hv_cur := toDataVal (toSymbolicTy τ) x_cur;
    ⊢@{IProp GF}
      ⌜LLBCSharp.DataValHasTy hv_cur (eraseTyData (toSymbolicTy τ))⌝ -∗
      mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur -∗
      mutexGuardCinvTok τ mid mgid -∗
      mutex3LockFlag mid (1 : _root_.Iris.Qp).half true -∗
      wpWith MSpec M Φ_panic (guardDropCore τ (mid, mgid))
        (fun _ : Unit => iprop(mutex3Model mid (1 : _root_.Iris.Qp).half (hv_cur, 0) ∗
          mutex3LockFlag mid (1 : _root_.Iris.Qp).half false)) := by
  intro hv_cur
  iintro %hdt Hmg Htok Hlf
  dsimp only [guardDropCore, SpecE.call]
  rw [wpWith_bind_eq, wpWith_trigger_inr (E := SpecE)]
  iapply (hm.2 _ M _ (rfl : _ = "mutexguard"))
  simp only [MagicSpecs.ofHoare, mutexGuardMagicSpec]
  imodintro; iexists hv_cur
  isplitl [Hmg Htok]
  · iframe Hmg Htok
  · iintro %z_cur %hz
    have hhv_z : toDataVal (toSymbolicTy τ) (dataToEraseTy (toSymbolicTy τ) z_cur) = hv_cur := by
      rw [toDataVal_dataToEraseTy]; exact hz
    rw [hhv_z, wpWith_trigger_inr (E := SpecE)]
    imodintro
    iapply (hm.1 _ M _ (rfl : _ = "mutex3"))
    dsimp only [mutex3MagicSpecs]
    simp only [_root_.or_true, ↓reduceIte, atomicOrHoare, MagicSpecs.ofAtomic,
      mutex3LockScopedSpec, mutex3LockAtomicSpec_exit]
    imodintro
    ileft
    imodintro
    iapply (_root_.Iris.fupd_mask_intro _root_.Iris.Std.LawfulSet.empty_subset)
    iintro Hmask
    iexists ()
    isplitl [Hlf]
    · isplitl []; · ipureintro; exact hdt
      iexact Hlf
    · iintro %o ⟨Hmod, Hlf'⟩
      imod Hmask
      imodintro; iframe Hmod Hlf'

theorem wp_guard_drop_atomic_trigger {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (mid mgid : Nat) (x_cur : eraseTy (toSymbolicTy τ)) (Q : IProp GF) :
    let hv_cur := toDataVal (toSymbolicTy τ) x_cur;
    ⊢@{IProp GF}
      ⌜LLBCSharp.DataValHasTy hv_cur (eraseTyData (toSymbolicTy τ))⌝ -∗
      mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur -∗
      mutexGuardCinvTok τ mid mgid -∗
      (|={M \ ↑LLBC.Iris.syncN, ∅}=>
        mutex3LockFlag mid (1 : _root_.Iris.Qp).half true ∗
        (mutex3Model mid (1 : _root_.Iris.Qp).half (hv_cur, 0) -∗
          (mutex3LockFlag mid (1 : _root_.Iris.Qp).half false ={∅, M \ ↑LLBC.Iris.syncN}=∗ |={M}=> Q))) -∗
      wpWith MSpec M Φ_panic (guardDropCore τ (mid, mgid)) (fun _ : Unit => Q) := by
  intro hv_cur
  iintro %hdt Hmg Htok Hau
  dsimp only [guardDropCore, SpecE.call]
  rw [wpWith_bind_eq, wpWith_trigger_inr (E := SpecE)]
  iapply (hm.2 _ M _ (rfl : _ = "mutexguard"))
  simp only [MagicSpecs.ofHoare, mutexGuardMagicSpec]
  imodintro; iexists hv_cur
  isplitl [Hmg Htok]
  · iframe Hmg Htok
  · iintro %z_cur %hz
    have hhv_z : toDataVal (toSymbolicTy τ) (dataToEraseTy (toSymbolicTy τ) z_cur) = hv_cur := by
      rw [toDataVal_dataToEraseTy]; exact hz
    rw [hhv_z, wpWith_trigger_inr (E := SpecE)]
    imodintro
    iapply (hm.1 _ M _ (rfl : _ = "mutex3"))
    dsimp only [mutex3MagicSpecs]
    simp only [_root_.or_true, ↓reduceIte, atomicOrHoare, MagicSpecs.ofAtomic,
      mutex3LockScopedSpec, mutex3LockAtomicSpec_exit]
    imodintro
    ileft
    imodintro
    imod Hau with ⟨Hlf, Hclose⟩
    imodintro
    iexists ()
    isplitl [Hlf]
    · isplitl []; · ipureintro; exact hdt
      iexact Hlf
    · iintro %o ⟨Hmod, Hlf'⟩
      iapply Hclose $$ Hmod Hlf'

theorem wp_guard_drop_scoped_trigger {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (mid mgid γ_u : Nat) (q_u : _root_.Iris.Qp)
    (P : LLBCSharp.DataVal → IProp GF) (L_inv : IProp GF)
    (hp : ∀ hv, BI.Timeless (PROP := IProp GF) (P hv))
    (hl : BI.Timeless (PROP := IProp GF) L_inv)
    (x_cur : eraseTy (toSymbolicTy τ)) :
    let hv_cur := toDataVal (toSymbolicTy τ) x_cur;
    ⊢@{IProp GF}
      ⌜LLBCSharp.DataValHasTy hv_cur (eraseTyData (toSymbolicTy τ))⌝ -∗
      mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur -∗
      mutexGuardCinvTok τ mid mgid -∗
      _root_.Iris.CancelableInvariant.cinv (userAmgN .@ mid) γ_u
        (scopeMutexBody3 mid P L_inv) -∗
      _root_.Iris.CancelableInvariant.own γ_u q_u -∗
      P hv_cur -∗
      wpWith MSpec M Φ_panic (guardDropCore τ (mid, mgid))
        (fun _ : Unit => iprop(_root_.Iris.CancelableInvariant.own γ_u q_u ∗ L_inv)) := by
  intro hv_cur
  iintro %hdt Hmg Htok #Hcu Hou HP
  dsimp only [guardDropCore, SpecE.call]
  rw [wpWith_bind_eq, wpWith_trigger_inr (E := SpecE)]
  iapply (hm.2 _ M _ (rfl : _ = "mutexguard"))
  simp only [MagicSpecs.ofHoare, mutexGuardMagicSpec]
  imodintro; iexists hv_cur
  isplitl [Hmg Htok]
  · iframe Hmg Htok
  · iintro %z_cur %hz
    have hhv_z : toDataVal (toSymbolicTy τ) (dataToEraseTy (toSymbolicTy τ) z_cur) = hv_cur := by
      rw [toDataVal_dataToEraseTy]; exact hz
    rw [hhv_z, wpWith_trigger_inr (E := SpecE)]
    imodintro
    iapply (hm.1 _ M _ (rfl : _ = "mutex3"))
    dsimp only [mutex3MagicSpecs]
    simp only [_root_.or_true, ↓reduceIte, atomicOrHoare, MagicSpecs.ofHoare, mutex3LockScopedSpec]
    imodintro
    iright
    imodintro
    iexists { γ_u := γ_u, q_u := q_u, P := P, L_inv := L_inv, hp_tl := hp, hl_tl := hl }
    isplitl [Hou HP]
    · isplitl []
      · ipureintro; exact hdt
      · iframe Hcu Hou HP
    · iintro %o ⟨Hou', HL⟩
      imodintro; iframe Hou' HL

end SpecsAndPL

/-! ## Section 4: `ExternFnBodySound` for All 6 `Mutex<T>` / `MutexGuard<'a, T>` Externs -/

section MutexExterns

private theorem singletonGuardMap_get_empty (k : _root_.Iris.GName) :
    _root_.Iris.Std.PartialMap.get? (M := NatMapF)
      (_root_.Iris.Std.PartialMap.empty : NatMapF Unit) k = none := by
  rw [show (_root_.Iris.Std.PartialMap.empty : NatMapF Unit) = ∅ from rfl,
    _root_.Iris.Std.LawfulPartialMap.get?_empty (M := NatMapF)]

private theorem singletonGuardMap_get_some {mgid k : _root_.Iris.GName} {v : Unit}
    (h : _root_.Iris.Std.PartialMap.get? (M := NatMapF) (singletonGuardMap mgid) k = some v) :
    k = mgid := by
  dsimp only [singletonGuardMap] at h
  by_cases hk : k = mgid
  · exact hk
  · rw [_root_.Iris.Std.LawfulPartialMap.get?_insert_ne (M := NatMapF) (Ne.symm hk)] at h
    rw [singletonGuardMap_get_empty] at h
    cases h

private theorem pcellN_cid_sub_diff_libSyncN (cid : LLBC.CellId) (tag id : Nat) {E : CoPset}
    (hsub : (↑LLBC.Iris.syncN : CoPset) ⊆ E) :
    (↑(LLBC.Iris.pcellN .@ cid) : CoPset) ⊆ E \ ↑((LLBC.Iris.libSyncN .@ tag) .@ id) := by
  intro x hx
  refine _root_.Iris.Std.LawfulSet.mem_diff.mpr ⟨hsub x (LLBC.Iris.pcellN_cid_sub_syncN cid x hx), ?_⟩
  intro hbad
  have h1 : x ∈ (↑LLBC.Iris.pcellN : CoPset) := _root_.nclose_subseteq _ _ x hx
  have h2 : x ∈ (↑LLBC.Iris.libSyncN : CoPset) :=
    _root_.nclose_subseteq _ _ x (_root_.nclose_subseteq _ _ x hbad)
  exact LLBC.Iris.pcellN_disj_libSyncN x ⟨h1, h2⟩

mutual
  def llbcTyListHasNoRegions : LLBC.TyList → Bool
    | .nil => Bool.true
    | .cons hd tl => llbcTyHasNoRegions hd && llbcTyListHasNoRegions tl

  def llbcAdtHasNoRegions : LLBC.AdtSpec → Bool
    | .mk _ args _ _ _ rs _ => rs.isEmpty && llbcTyListHasNoRegions args

  def llbcTyHasNoRegions : LLBC.Ty → Bool
    | .bool | .int | .unit => Bool.true
    | .pair τ₀ τ₁ | .sum τ₀ τ₁ => llbcTyHasNoRegions τ₀ && llbcTyHasNoRegions τ₁
    | .ref _ _ | .refMut _ _ => Bool.false
    | .rawPtr τ | .unsafeCell τ => llbcTyHasNoRegions τ
    | .adt s => llbcAdtHasNoRegions s
end

private theorem eq_of_eqUpToRegions_of_hasNoRegions :
    ∀ τ₁ : LLBC.Ty, llbcTyHasNoRegions τ₁ = Bool.true →
      ∀ τ₂ : LLBC.Ty, LLBC.Ty.EqUpToRegions τ₁ τ₂ → τ₁ = τ₂ := by
  exact @LLBC.Ty.rec
    (motive_1 := fun τs₁ => llbcTyListHasNoRegions τs₁ = Bool.true →
      ∀ τs₂ : LLBC.TyList, LLBC.TyList.EqUpToRegions τs₁ τs₂ → τs₁ = τs₂)
    (motive_2 := fun s₁ => llbcAdtHasNoRegions s₁ = Bool.true →
      ∀ s₂ : LLBC.AdtSpec, LLBC.AdtSpec.EqUpToRegions s₁ s₂ → s₁ = s₂)
    (motive_3 := fun τ₁ => llbcTyHasNoRegions τ₁ = Bool.true →
      ∀ τ₂ : LLBC.Ty, LLBC.Ty.EqUpToRegions τ₁ τ₂ → τ₁ = τ₂)
    (fun _ _ h => by cases h; rfl)
    (fun _ _ ihhd ihtl hnr _ h => by
      cases h with | cons hhd htl =>
      simp only [llbcTyListHasNoRegions, Bool.and_eq_true] at hnr
      rw [ihhd hnr.1 _ hhd, ihtl hnr.2 _ htl])
    (fun n args sz m f rs bms iha hnr _ h => by
      cases h with | @mk _ _ _ _ _ _ _ rs' _ hlen hargs =>
      simp only [llbcAdtHasNoRegions, Bool.and_eq_true, List.isEmpty_iff] at hnr
      rcases hnr with ⟨rfl, ha⟩
      have hrs₂ : rs' = [] := List.eq_nil_of_length_eq_zero hlen.symm
      subst hrs₂
      rw [iha ha _ hargs])
    (fun _ _ h => by cases h; rfl)
    (fun _ _ h => by cases h; rfl)
    (fun _ _ h => by cases h; rfl)
    (fun _ _ ih₀ ih₁ hnr _ h => by
      cases h with | pair h₀ h₁ =>
      simp only [llbcTyHasNoRegions, Bool.and_eq_true] at hnr
      rw [ih₀ hnr.1 _ h₀, ih₁ hnr.2 _ h₁])
    (fun _ _ ih₀ ih₁ hnr _ h => by
      cases h with | sum h₀ h₁ =>
      simp only [llbcTyHasNoRegions, Bool.and_eq_true] at hnr
      rw [ih₀ hnr.1 _ h₀, ih₁ hnr.2 _ h₁])
    (fun _ _ _ hnr _ _ => by simp [llbcTyHasNoRegions] at hnr)
    (fun _ _ _ hnr _ _ => by simp [llbcTyHasNoRegions] at hnr)
    (fun _ ih hnr _ h => by
      cases h with | rawPtr h₀ =>
      simp only [llbcTyHasNoRegions] at hnr
      rw [ih hnr _ h₀])
    (fun _ ih hnr _ h => by
      cases h with | unsafeCell h₀ =>
      simp only [llbcTyHasNoRegions] at hnr
      rw [ih hnr _ h₀])
    (fun _ ih hnr _ h => by
      cases h with | adt ha =>
      simp only [llbcTyHasNoRegions] at hnr
      rw [ih hnr _ ha])

private theorem mutexGuardSpec_eq_of_eqUpToRegions {ρ : LLBC.RegionVar} {τ : LLBC.Ty}
    (ht_nr : llbcTyHasNoRegions τ = Bool.true) {s_llbc : LLBC.AdtSpec}
    (heq : LLBC.AdtSpec.EqUpToRegions s_llbc (mutexGuardSpec ρ τ)) :
    ∃ ρ' : LLBC.RegionVar, s_llbc = mutexGuardSpec ρ' τ := by
  cases heq with
  | @mk nm args₁ args₂ sz m fl rs₁ rs₂ bms hlen hargs =>
    cases hargs with
    | @cons τ₀ _ τs₀ _ hτ₀ hnil =>
      cases hnil
      rcases rs₁ with _ | ⟨ρ', _ | _⟩ <;> simp at hlen
      have hτ_eq : τ₀ = τ := (eq_of_eqUpToRegions_of_hasNoRegions τ ht_nr τ₀ hτ₀.symm).symm
      subst hτ_eq
      exact ⟨ρ', rfl⟩

/-! ### `mutex_new` & `mutex_into_inner` Soundness -/

theorem mutex3New_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hadt : HasMutexGuardAdtEnv (hlc := hlc) (GF := GF) lp.adtEnv)
    (τ : LLBC.Ty) (hsend : τ.isSend = Bool.true)
    (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    {name : String} (hfind_sem : lp.fnEnv name = some (mutex3NewExternOf τ name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasMutexGuardMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (mutex3NewExternOf τ name) := by
  intro _ hm
  refine UnsafeAutomation.externFnBodySound_unary_plain' (ef := mutex3NewExternOf τ name)
    (fLean := mutex3NewFnOf τ name) hfind_sem rfl rfl hnb rfl ?_
  intro instGS γt E hsub i _ hi_fd x vs_in v_arg_llbc _ _ _ _
    hplain_in calleeEnv b_x localBlocks' retBlock hlen_lb henv
  letI := instGS
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' := hasMutexGuardMagicSpecs_of_gs_eq (hlc := hlc) (GF := GF) rfl hm
  dsimp only [mutex3NewExternOf, ExternFun.ofFnLean, mutexNewPLDeclOf] at hlen_lb
  rcases localBlocks' with _ | _ <;> simp at hlen_lb
  have h_x : calleeEnv "x" = some b_x := by rw [henv]; rfl
  have h_ret : calleeEnv "ret" = some retBlock := by rw [henv]; rfl
  have hplain_llbc : LLBC.OwnPlainValTyLLBC τ v_arg_llbc (toDataVal (toSymbolicTy τ) x) := by
    simpa [toLLBCTy_toSymbolicTy] using (OwnPlainValTy.to_llbc.mp hplain_in)
  iintro #Hprog #Hall Hown_in Hwp Hret_sz Hret_sl Hbx_sz Hbx_sl _
  iclear Hprog Hall
  have hconcr_len :
      LLBC.Iris.ownVal (GF := GF) γt v_arg_llbc vs_in ⊢
        ⌜vs_in.length = τ.sizeof⌝ ∗ LLBC.Iris.ownVal (GF := GF) γt v_arg_llbc vs_in := by
    unfold LLBC.Iris.ownVal
    iintro ⟨Hconcr, Hno⟩
    icases LLBC.Iris.HasValConcretizes.length_eq $$ Hconcr with %hlen
    have hvsz : v_arg_llbc.sizeof = τ.sizeof := by
      have h1 := hplain_in.sizeof_eq; rwa [toSymbolicTy_sizeof_eq] at h1
    isplitl []; · ipureintro; rw [hlen, hvsz]
    · iframe Hconcr Hno
  icases hconcr_len $$ Hown_in with ⟨%hlen_vs, Hown_in⟩
  ihave Hown_eval : (LLBC.Iris.evalTySem lp.adtEnv τ).own γt v_arg_llbc vs_in $$ [Hown_in]
  · iapply (LLBC.Iris.evalTySem_own_iff_ownVal (γt := γt) (vs := vs_in) hplain_llbc).mpr $$ Hown_in
  irevert Hbx_sz; rw [hlen_vs]; iintro Hbx_sz
  iapply LLBC.Iris.fupd_lwp
  imod (LLBC.Iris.pcell_alloc (GF := GF) [.lit (.int 0)]) with ⟨%cid_lk, Hauth_lk, Hfrag_lk, Hpark_lk⟩
  imod (_root_.Iris.ghost_map_alloc_empty (K := _root_.Iris.GName)
      (V := Unit) (H := NatMapF)) with ⟨%γ_rd, Hmap⟩
  imod (mutexPark_alloc (GF := GF)) with ⟨%γ_pk, Hpk⟩
  imod (mutex3Model_alloc (GF := GF) γ_rd (toDataVal (toSymbolicTy τ) x, 0)) with
    ⟨%mid, #HrdReg, Hm1, Hm2, Hlf1, Hlf2⟩
  irevert Hwp
  erw [cast_eq]
  dsimp only [mutex3NewFnOf]
  have hret_eq : Nat =
      LLBCSharp.EraseReturn (E := SpecE) (mutexNewSigOf τ name).toSymbolicStub := by
    simp [LLBCSharp.EraseReturn, mutexNewSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows,
      hasMutBorrows_eq_false_of_hasBorrows_false hnb,
      LLBCSharp.eraseTy, LLBC.AdtSpec.model, LLBC.ModelTy.LeanTy, mutexSpec]
  erw [wpWith_cast_ret _ hret_eq]
  dsimp only [mutex3NewCore]
  iintro Hwp
  imod (wpWith_mutex3_unpack hm'
      (SpecCall.mk "mutex3" "new" [toDataVal (toSymbolicTy τ) x] (some (1, .bot τ))
        (.data (.adt "Mutex" .nat)))
      rfl (by simp)
      { Idx := DataVal,
        Pre := fun hv => iprop(⌜hv = toDataVal (toSymbolicTy τ) x ∧
          DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝),
        Post := fun hv res => iprop(∃ mid' : _root_.Iris.GName,
          ⌜res = mid'⌝ ∗ mutex3Model mid' (1 : _root_.Iris.Qp).half (hv, 0) ∗
          mutex3LockFlag mid' (1 : _root_.Iris.Qp).half false) }
      (by simp [mutex3LifeMagicSpec]))
      $$ Hwp with ⟨%hv_idx, ⟨%hhv_eq, _⟩, Hpost⟩
  subst hhv_eq
  ispecialize Hpost $$ %mid [Hm2 Hlf2]
  · iexists mid; isplitl []; · ipureintro; rfl
    · iframe Hm2 Hlf2
  imod Hpost with HΨ
  imodintro
  irevert Hret_sz Hret_sl
  dsimp only [mutex3NewExternOf, ExternFun.ofFnLean, mutexNewPLDeclOf]
  iintro Hret_sz Hret_sl
  iapply LLBC.Iris.lwp_of_wp
  iapply (wp_mutex3_new_pl_body (st := st) (E := E) (sz := τ.sizeof) (vs_x := vs_in)
    (Φ := funSpecPost γt E i) τ.sizeof_pos hlen_vs h_x h_ret) $$ Hret_sz Hret_sl [Hbx_sz Hbx_sl]
  · rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, hlen_vs]; iframe Hbx_sz Hbx_sl
  iintro !>
  have hnb_mut := hasMutBorrows_eq_false_of_hasBorrows_false hnb
  let ownAux : LLBC.ModelVal := .prod (.nat cid_lk) (.prod (.nat γ_rd) (.nat γ_pk))
  let v_ret_llbc : LLBC.Val := .adt (mutexSpec τ) (.nat mid) ownAux (.lit (.int 0) :: vs_in)
  have hplain_ret : OwnPlainValTy (.adt (mutexSpec τ)) v_ret_llbc (.adt "Mutex" (.nat mid)) := by
    refine OwnPlainValTy.adt (s := mutexSpec τ) (mv := .nat mid) (ownAux := ownAux)
      (vs := .lit (.int 0) :: vs_in) (.nat mid) ?_
    simp [mutexSpec_sizeof, hlen_vs]; omega
  have htm_ret : TyMatchesLLBC i.fd.retTy v_ret_llbc (.adt "Mutex" (.nat mid)) := by
    rw [hi_fd]
    refine .plain ?_ hplain_ret
    simp only [mutex3NewExternOf, ExternFun.ofFnLean, mutexNewSigOf, LLBC.FunSig.toSymbolicStub,
      toSymbolicTy, LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows,
      mutexSpec, Bool.or_false, List.isEmpty_nil]
    rw [← LLBCSharp.toSymbolicTy_hasBorrows]; exact hnb
  have hno_mut_sig : i.fd.hasMutSignature = Bool.false := by
    have hm_any := fun R => llbcTy_hasMutBorrowsIn_false_of_sym hnb R
    simp [hi_fd, mutexNewSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
      LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows, LLBC.AdtSpec.hasMutBorrowsIn,
      LLBC.TyList.hasMutBorrowsIn, mutexSpec, hm_any, hnb_mut]
  have hlen_vs_ret : (.lit (.int 0) :: vs_in : PL.PLVal).length = i.fd.retTy.sizeof := by
    simp [hi_fd, mutexNewSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
      LLBCSharp.Ty.sizeof, mutexSpec_sizeof, hlen_vs]; omega
  have hlen_v_ret : v_ret_llbc.sizeof = i.fd.retTy.sizeof := by
    rw [hi_fd]
    simp [v_ret_llbc, LLBC.Val.sizeof, mutexNewSigOf, LLBC.FunSig.toSymbolicStub,
      toSymbolicTy, LLBCSharp.Ty.sizeof, mutexSpec_sizeof]
  iapply (UnsafeAutomation.extern_post_plain v_ret_llbc (.adt "Mutex" (.nat mid)) hno_mut_sig hlen_vs_ret
    htm_ret.isLLBC htm_ret.hasOuterLoan_false hlen_v_ret htm_ret
    (by simp [hi_fd, mutexNewSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, llbcShrLeaves]))
      $$ [Hown_eval Hauth_lk Hfrag_lk Hpark_lk Hmap Hm1 Hlf1 Hpk] [HΨ] []
  · unfold LLBC.Iris.ownVal
    isplitl []
    · unfold LLBC.Iris.HasValConcretizes
      ipureintro
      refine ⟨rfl, ?_⟩
      simp [mutexSpec_sizeof, hlen_vs]; omega
    · unfold LLBC.Iris.ownValCellsNoAddr
      erw [hadt.1 τ]
      isplitl []
      · ipureintro; simp [mutexSpec_sizeof, hlen_vs]; omega
      dsimp only [mutex3SemAdtEntry, mutex3AdtOwn]
      ileft
      iexists mid, γ_rd, γ_pk, cid_lk, v_arg_llbc, (toDataVal (toSymbolicTy τ) x), γt, vs_in
      isplitl []
      · ipureintro
        refine ⟨rfl, rfl, rfl, hlen_vs, hplain_llbc, hsend,
          LLBC.Iris.evalTySem_send hsend, fun hs => LLBC.Iris.evalTySem_sync hs⟩
      iframe HrdReg Hauth_lk
      isplitl [Hpark_lk]; · iexists 1; iexact Hpark_lk
      iframe Hfrag_lk Hown_eval Hm1 Hlf1 Hmap Hpk
  · imodintro
    have hwrap := wrapReturnData_eq_of_noRegions (E := SpecE) (mutexNewSigOf τ name).toSymbolicStub rfl mid
    dsimp only [mutexNewSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, toDataVal,
      LLBC.toModelVal, LLBC.AdtSpec.model] at hwrap
    rw [show (mutexSpec τ).name = "Mutex" from rfl] at hwrap
    irevert HΨ
    erw [hwrap]; iintro $
  · rw [hi_fd]
    dsimp only [mutex3NewExternOf, ExternFun.ofFnLean]
    have hreg_nil : (mutexNewSigOf τ name).toSymbolicStub.regions = [] := rfl
    rw [hreg_nil, List.zip_nil_left]
    iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial

theorem mutex3IntoInner_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hadt : HasMutexGuardAdtEnv (hlc := hlc) (GF := GF) lp.adtEnv)
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    {name : String} (hfind_sem : lp.fnEnv name = some (mutex3IntoInnerExternOf τ name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasMutexGuardMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (mutex3IntoInnerExternOf τ name) := by
  intro _ hm
  refine UnsafeAutomation.externFnBodySound_unary_plain' (ef := mutex3IntoInnerExternOf τ name)
    (fLean := mutex3IntoInnerFnOf τ name) hfind_sem rfl rfl
    (by simpa [toSymbolicTy, LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows,
      LLBC.TyList.hasBorrows, mutexSpec, LLBCSharp.toSymbolicTy_hasBorrows] using hnb)
    rfl ?_
  intro instGS γt E hsub i _ hi_fd x vs_in v_arg_llbc _ _ hhvs_eq _
    hplain_in calleeEnv b_m localBlocks' retBlock hlen_lb henv
  letI := instGS
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' := hasMutexGuardMagicSpecs_of_gs_eq (hlc := hlc) (GF := GF) rfl hm
  dsimp only [mutex3IntoInnerExternOf, ExternFun.ofFnLean, mutexIntoInnerPLDeclOf] at hlen_lb
  rcases localBlocks' with _ | _ <;> simp at hlen_lb
  have h_m : calleeEnv "m" = some b_m := by rw [henv]; rfl
  have h_ret : calleeEnv "ret" = some retBlock := by rw [henv]; rfl
  dsimp only [toSymbolicTy, toDataVal] at hplain_in hhvs_eq
  obtain ⟨mv_in, ownAux_in, vs_in', rfl, hhv_eq, hmv_in, hlen_in⟩ :=
    OwnPlainValTy.inv_adt hplain_in
  dsimp only [mutexSpec] at hmv_in
  let mid_x : Nat := x
  have hmid_eq : mv_in = .nat mid_x := by
    cases hmv_in with
    | nat n =>
      dsimp only [LLBC.toModelVal, LLBC.AdtSpec.model, mutexSpec] at hhv_eq
      injection hhv_eq with _ heq
      injection heq with heq'
      change x = n at heq'
      dsimp only [mid_x]
      rw [heq']
  subst hmid_eq
  iintro #Hprog #Hall Hown_in Hwp Hret_sz Hret_sl Hbm_sz Hbm_sl _
  iclear Hprog Hall
  have hadt_own :
      LLBC.Iris.ownVal (GF := GF) γt (.adt (mutexSpec τ) (.nat mid_x) ownAux_in vs_in') vs_in ⊢
        ⌜vs_in = vs_in'⌝ ∗ mutex3AdtOwn τ (LLBC.Iris.evalTySem lp.adtEnv τ) γt (.nat mid_x) ownAux_in vs_in' := by
    unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
    erw [hadt.1 τ]
    dsimp only [mutex3SemAdtEntry]
    iintro ⟨⟨%hvs, _⟩, ⟨_, Hadt⟩⟩
    isplitl []; · ipureintro; exact hvs
    · iexact Hadt
  icases hadt_own $$ Hown_in with ⟨%hvs_eq, Hadt⟩
  subst hvs_eq
  have hret_eq : eraseTy (toSymbolicTy τ) =
      LLBCSharp.EraseReturn (E := SpecE) (mutexIntoInnerSigOf τ name).toSymbolicStub := by
    simp [LLBCSharp.EraseReturn, mutexIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows,
      hasMutBorrows_eq_false_of_hasBorrows_false hnb]
  have hnb_mut := hasMutBorrows_eq_false_of_hasBorrows_false hnb
  have hno_mut_sig : i.fd.hasMutSignature = Bool.false := by
    have hm_any := fun R => llbcTy_hasMutBorrowsIn_false_of_sym hnb R
    simp [hi_fd, mutexIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
      LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows, LLBC.AdtSpec.hasMutBorrowsIn,
      LLBC.TyList.hasMutBorrowsIn, mutexSpec, hm_any, hnb_mut]
  iapply LLBC.Iris.fupd_lwp
  irevert Hwp
  erw [cast_eq]
  dsimp only [mutex3IntoInnerFnOf]
  erw [wpWith_cast_ret _ hret_eq]
  dsimp only [mutex3IntoInnerCore]
  rw [wpWith_bind_eq]
  iintro Hwp
  imod (wpWith_mutex3_unpack hm'
      (SpecCall.mk "mutex3" "into_inner" [.adt "Mutex" (.nat mid_x)] (some (1, .bot τ))
        (.data (eraseTyData (toSymbolicTy τ))))
      rfl (by simp)
      { Idx := Sum DataVal (Nat × DataVal),
        Pre := fun
          | .inl hv => iprop(⌜eraseTyData (toSymbolicTy τ) = eraseTyData (toSymbolicTy τ) ∧
              DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ ∗
              mutex3Model mid_x (1 : _root_.Iris.Qp).half (hv, 0) ∗
              mutex3LockFlag mid_x (1 : _root_.Iris.Qp).half false)
          | .inr (mgid, hv) => iprop(⌜eraseTyData (toSymbolicTy τ) = eraseTyData (toSymbolicTy τ) ∧
              DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ ∗
              mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv ∗
              mutexGuardCinvTok τ mid_x mgid),
        Post := fun
          | .inl hv, res => iprop(⌜toDataValD (eraseTyData (toSymbolicTy τ)) res = hv⌝)
          | .inr (_, hv), res => iprop(⌜toDataValD (eraseTyData (toSymbolicTy τ)) res = hv⌝) }
      (by
        simp [mutex3LifeMagicSpec]
        refine ⟨?_, ?_⟩
        · funext s; cases s <;> rfl
        · funext s _; cases s <;> rfl))
      $$ Hwp with ⟨%idx, Hpre, Hpost⟩
  irevert Hadt
  unfold mutex3AdtOwn
  iintro (Hu | Hleak)
  · icases Hu with ⟨%mid, %γ_rd, %γ_pk, %cid_lk, %v_out, %hv_out, %γt_src, %vs_v,
      ⟨%hr_eq, _, %hvs_app, %hlen_v, %hplain_out, %hsend_out, %hsem_out, _⟩,
      #HrdReg, _, _, _, Hown_out, Hm_mu, Hlf_mu, Hrd_map, _⟩
    injection hr_eq with hmid_eq; subst hmid_eq
    subst hvs_app
    have hlen_full : ([PL.Cell.lit (.int 0)] ++ vs_v).length = 1 + τ.sizeof := by
      simp [hlen_v]; omega
    irevert Hbm_sz; rw [hlen_full]; iintro Hbm_sz
    have hplain_sym : OwnPlainValTy (toSymbolicTy τ) v_out hv_out := by
      apply OwnPlainValTy.to_llbc.mpr; simpa [toLLBCTy_toSymbolicTy] using hplain_out
    obtain ⟨z_out, hz_out⟩ := exists_of_dataValHasTy hplain_sym.valHasType
    ihave %hhv_eq' : ⌜hv_out = match idx with | .inl hv => hv | .inr (_, hv) => hv⌝ $$ [Hpre Hrd_map Hm_mu]
    · cases idx with
      | inl hv_s =>
        icases Hpre with ⟨_, Hm_s, _⟩
        icases mutex3Model_agree $$ Hm_mu Hm_s with %heq_m
        injection heq_m with heq_hv _
        ipureintro; exact heq_hv
      | inr p =>
        rcases p with ⟨mgid_s, hv_s⟩
        icases Hpre with ⟨_, _, Htok⟩
        irevert Htok
        unfold mutexGuardCinvTok
        iintro ⟨%γ_rd', %γ_pk', %γ_sh_lk', %γ_m', %cid_lk', %a_m', %q_m',
          -, HrdReg', Hmg_frag', -, -⟩
        icases mutex3RdReg_agree $$ HrdReg HrdReg' with %hγ_rd
        subst hγ_rd
        icases _root_.Iris.ghost_map_lookup $$ Hrd_map Hmg_frag' with %hlook
        rw [singletonGuardMap_get_empty] at hlook
        cases hlook
    ispecialize Hpost $$ %z_out []
    · cases idx with
      | inl hv_s => dsimp only at hhv_eq'; rw [← hhv_eq']; ipureintro; exact hz_out
      | inr p => rcases p with ⟨mgid_s, hv_s⟩; dsimp only at hhv_eq'; rw [← hhv_eq']; ipureintro; exact hz_out
    imod Hpost with Hcont
    irevert Hcont; rw [wpWith_ret]; iintro Hfupd_Ψ
    imod Hfupd_Ψ with HΨ
    imodintro
    irevert Hret_sz Hret_sl
    dsimp only [mutex3IntoInnerExternOf, ExternFun.ofFnLean, mutexIntoInnerPLDeclOf]
    iintro Hret_sz Hret_sl
    iapply LLBC.Iris.lwp_of_wp
    iapply (wp_mutex3_into_inner_pl_body (st := st) (E := E) (sz := τ.sizeof)
      (flag := .lit (.int 0)) (vs_v := vs_v) (Φ := funSpecPost γt E i)
      τ.sizeof_pos hlen_v h_m h_ret) $$ Hret_sz Hret_sl [Hbm_sz Hbm_sl]
    · rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil,
        show (PL.Cell.lit (.int 0) :: vs_v).length = 1 + τ.sizeof by simp [hlen_v]; omega,
        show PL.Cell.lit (.int 0) :: vs_v = [PL.Cell.lit (.int 0)] ++ vs_v from rfl]
      iframe Hbm_sz Hbm_sl
    iintro !>
    have htm_ret : TyMatchesLLBC i.fd.retTy v_out hv_out := by
      rw [hi_fd]; exact .plain hnb hplain_sym
    have hlen_vs_ret : vs_v.length = i.fd.retTy.sizeof := by
      simpa [hi_fd, mutexIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        toSymbolicTy_sizeof_eq] using hlen_v
    have hv_sz : v_out.sizeof = i.fd.retTy.sizeof := by
      have h1 := hplain_sym.sizeof_eq
      simpa [hi_fd, mutexIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy] using h1
    iapply (UnsafeAutomation.extern_post_plain v_out hv_out hno_mut_sig hlen_vs_ret
      htm_ret.isLLBC htm_ret.hasOuterLoan_false hv_sz htm_ret
      (by rw [hi_fd]; exact LLBCSharp.IrisWP.llbcShrLeaves_eq_nil_of_hasBorrows_false hnb _ _))
        $$ [Hown_out] [HΨ] []
    · iapply (LLBC.Iris.evalTySem_own_iff_ownVal hplain_out).mp
      iapply (hsem_out hv_out v_out vs_v γt_src γt hplain_out) $$ Hown_out
    · imodintro
      have hwrap := wrapReturnData_eq_of_noRegions (E := SpecE) (mutexIntoInnerSigOf τ name).toSymbolicStub rfl
        (dataToEraseTy (toSymbolicTy τ) z_out)
      dsimp only [mutexIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy] at hwrap
      rw [toDataVal_dataToEraseTy, hz_out] at hwrap
      irevert HΨ; erw [hwrap]; iintro $
    · rw [hi_fd]
      dsimp only [mutex3IntoInnerExternOf, ExternFun.ofFnLean]
      have hreg_nil : (mutexIntoInnerSigOf τ name).toSymbolicStub.regions = [] := rfl
      rw [hreg_nil, List.zip_nil_left]
      iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
  · icases Hleak with ⟨%mid, %mgid, %γ_rd, %γ_pk, %cid_lk, %v_out, %hv_out, %γt_src, %vs_v,
      ⟨%hr_eq, _, %hvs_app, %hlen_v, %hplain_out, %hsend_out, %hsem_out, _⟩,
      #HrdReg, _, _, _, Hown_out, Hm_mu, Hlf_mu, Hrd_map, Hmg_mu, _⟩
    injection hr_eq with hmid_eq; subst hmid_eq
    subst hvs_app
    have hlen_full : ([PL.Cell.lit (.int 1)] ++ vs_v).length = 1 + τ.sizeof := by
      simp [hlen_v]; omega
    irevert Hbm_sz; rw [hlen_full]; iintro Hbm_sz
    have hplain_sym : OwnPlainValTy (toSymbolicTy τ) v_out hv_out := by
      apply OwnPlainValTy.to_llbc.mpr; simpa [toLLBCTy_toSymbolicTy] using hplain_out
    obtain ⟨z_out, hz_out⟩ := exists_of_dataValHasTy hplain_sym.valHasType
    ihave %hhv_eq' : ⌜hv_out = match idx with | .inl hv => hv | .inr (_, hv) => hv⌝ $$ [Hpre Hrd_map Hm_mu Hmg_mu]
    · cases idx with
      | inl hv_s =>
        icases Hpre with ⟨_, Hm_s, _⟩
        icases mutex3Model_agree $$ Hm_mu Hm_s with %heq_m
        exfalso; injection heq_m with _ hflag; cases hflag
      | inr p =>
        rcases p with ⟨mgid_s, hv_s⟩
        icases Hpre with ⟨_, Hmg_s, Htok⟩
        irevert Htok
        unfold mutexGuardCinvTok
        iintro ⟨%γ_rd', %γ_pk', %γ_sh_lk', %γ_m', %cid_lk', %a_m', %q_m',
          -, HrdReg', Hmg_frag', -, -⟩
        icases mutex3RdReg_agree $$ HrdReg HrdReg' with %hγ_rd
        subst hγ_rd
        icases _root_.Iris.ghost_map_lookup $$ Hrd_map Hmg_frag' with %hlook
        have hmg_eq : mgid_s = mgid := singletonGuardMap_get_some hlook
        subst hmg_eq
        icases mutexGuardModel_agree $$ Hmg_mu Hmg_s with %heq_mg
        ipureintro; exact heq_mg
    ispecialize Hpost $$ %z_out []
    · cases idx with
      | inl hv_s => dsimp only at hhv_eq'; rw [← hhv_eq']; ipureintro; exact hz_out
      | inr p => rcases p with ⟨mgid_s, hv_s⟩; dsimp only at hhv_eq'; rw [← hhv_eq']; ipureintro; exact hz_out
    imod Hpost with Hcont
    irevert Hcont; rw [wpWith_ret]; iintro Hfupd_Ψ
    imod Hfupd_Ψ with HΨ
    imodintro
    irevert Hret_sz Hret_sl
    dsimp only [mutex3IntoInnerExternOf, ExternFun.ofFnLean, mutexIntoInnerPLDeclOf]
    iintro Hret_sz Hret_sl
    iapply LLBC.Iris.lwp_of_wp
    iapply (wp_mutex3_into_inner_pl_body (st := st) (E := E) (sz := τ.sizeof)
      (flag := .lit (.int 1)) (vs_v := vs_v) (Φ := funSpecPost γt E i)
      τ.sizeof_pos hlen_v h_m h_ret) $$ Hret_sz Hret_sl [Hbm_sz Hbm_sl]
    · rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil,
        show (PL.Cell.lit (.int 1) :: vs_v).length = 1 + τ.sizeof by simp [hlen_v]; omega,
        show PL.Cell.lit (.int 1) :: vs_v = [PL.Cell.lit (.int 1)] ++ vs_v from rfl]
      iframe Hbm_sz Hbm_sl
    iintro !>
    have htm_ret : TyMatchesLLBC i.fd.retTy v_out hv_out := by
      rw [hi_fd]; exact .plain hnb hplain_sym
    have hlen_vs_ret : vs_v.length = i.fd.retTy.sizeof := by
      simpa [hi_fd, mutexIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        toSymbolicTy_sizeof_eq] using hlen_v
    have hv_sz : v_out.sizeof = i.fd.retTy.sizeof := by
      have h1 := hplain_sym.sizeof_eq
      simpa [hi_fd, mutexIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy] using h1
    iapply (UnsafeAutomation.extern_post_plain v_out hv_out hno_mut_sig hlen_vs_ret
      htm_ret.isLLBC htm_ret.hasOuterLoan_false hv_sz htm_ret
      (by rw [hi_fd]; exact LLBCSharp.IrisWP.llbcShrLeaves_eq_nil_of_hasBorrows_false hnb _ _))
        $$ [Hown_out] [HΨ] []
    · iapply (LLBC.Iris.evalTySem_own_iff_ownVal hplain_out).mp
      iapply (hsem_out hv_out v_out vs_v γt_src γt hplain_out) $$ Hown_out
    · imodintro
      have hwrap := wrapReturnData_eq_of_noRegions (E := SpecE) (mutexIntoInnerSigOf τ name).toSymbolicStub rfl
        (dataToEraseTy (toSymbolicTy τ) z_out)
      dsimp only [mutexIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy] at hwrap
      rw [toDataVal_dataToEraseTy, hz_out] at hwrap
      irevert HΨ; erw [hwrap]; iintro $
    · rw [hi_fd]
      dsimp only [mutex3IntoInnerExternOf, ExternFun.ofFnLean]
      have hreg_nil : (mutexIntoInnerSigOf τ name).toSymbolicStub.regions = [] := rfl
      rw [hreg_nil, List.zip_nil_left]
      iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial

/-! ### `mutex_lock` Spin-CAS Helper, Projector Recovery, & Soundness -/

private theorem mutex3_cinvs_lk_acc {hlc : HasLC} {E : CoPset} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    {τ : LLBC.Ty} {I_T : LLBC.Iris.SemTyInterp hlc GF}
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {a_m : PL.Addr} {cid_lk : LLBC.CellId}
    {mid γ_rd γ_pk γ_sh_lk γ_m : _root_.Iris.GName} {q_acc : _root_.Iris.Qp} :
    letI := I_T.timeless_own;
    ⊢@{IProp GF}
      _root_.Iris.CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_lk) γ_sh_lk
        (LLBC.Iris.P_pcell a_m .int cid_lk γ_sh_lk) -∗
      _root_.Iris.CancelableInvariant.own γ_sh_lk q_acc -∗
      _root_.Iris.CancelableInvariant.cinv ((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid) γ_m
        (P_mutex3 τ I_T a_m mid γ_rd γ_pk γ_sh_lk γ_m cid_lk) -∗
      _root_.Iris.CancelableInvariant.own γ_m q_acc
        ={E, (E \ ↑((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid)) \ ↑(LLBC.Iris.pcellN .@ cid_lk)}=∗
        ∃ lk_val : Int,
          _root_.Iris.CancelableInvariant.own γ_m q_acc ∗
          (a_m ↦cell .lit (.int lk_val)) ∗
          (if lk_val = 0 then
            ∃ (v : LLBC.Val) (hv : LLBCSharp.DataVal) (γt_src : LLBC.ThreadId)
              (vs_v : PL.PLVal) (q_idle : _root_.Iris.Qp),
              ⌜vs_v.length = τ.sizeof ∧ LLBC.OwnPlainValTyLLBC τ v hv⌝ ∗
              (a_m.shift 1 ↦slice vs_v) ∗
              I_T.own γt_src v vs_v ∗
              mutex3Model mid (1 : _root_.Iris.Qp).half (hv, 0) ∗
              mutex3LockFlag mid (1 : _root_.Iris.Qp).half false ∗
              (γ_rd ↪●MAP (_root_.Iris.Std.PartialMap.empty : NatMapF Unit)) ∗
              mutexPark γ_pk 1 q_idle
          else
            ⌜lk_val = 1⌝ ∗
            ((∃ (mgid : _root_.Iris.GName) (hv_orig : LLBCSharp.DataVal) (q_m : _root_.Iris.Qp),
              mutex3Model mid (1 : _root_.Iris.Qp).half (hv_orig, 1) ∗
              mutex3LockFlag mid (1 : _root_.Iris.Qp).half true ∗
              (γ_rd ↪●MAP singletonGuardMap mgid) ∗
              mutexPark γ_pk (1 : _root_.Iris.Qp).half q_m.half ∗
              _root_.Iris.CancelableInvariant.own γ_sh_lk q_m.half ∗
              _root_.Iris.CancelableInvariant.own γ_m q_m.half) ∨
            (∃ (mgid : _root_.Iris.GName) (v : LLBC.Val) (hv_cur : LLBCSharp.DataVal)
               (γt_src : LLBC.ThreadId) (vs_v : PL.PLVal) (q_idle : _root_.Iris.Qp),
              ⌜vs_v.length = τ.sizeof ∧ LLBC.OwnPlainValTyLLBC τ v hv_cur⌝ ∗
              (a_m.shift 1 ↦slice vs_v) ∗
              I_T.own γt_src v vs_v ∗
              mutex3Model mid (1 : _root_.Iris.Qp).half (hv_cur, 1) ∗
              mutex3LockFlag mid (1 : _root_.Iris.Qp).half true ∗
              (γ_rd ↪●MAP singletonGuardMap mgid) ∗
              mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur ∗
              mutexPark γ_pk 1 q_idle))) ∗
          (∀ lk' : Int, (a_m ↦cell .lit (.int lk')) -∗
            (if lk' = 0 then
              ∃ (v : LLBC.Val) (hv : LLBCSharp.DataVal) (γt_src : LLBC.ThreadId)
                (vs_v : PL.PLVal) (q_idle : _root_.Iris.Qp),
                ⌜vs_v.length = τ.sizeof ∧ LLBC.OwnPlainValTyLLBC τ v hv⌝ ∗
                (a_m.shift 1 ↦slice vs_v) ∗
                I_T.own γt_src v vs_v ∗
                mutex3Model mid (1 : _root_.Iris.Qp).half (hv, 0) ∗
                mutex3LockFlag mid (1 : _root_.Iris.Qp).half false ∗
                (γ_rd ↪●MAP (_root_.Iris.Std.PartialMap.empty : NatMapF Unit)) ∗
                mutexPark γ_pk 1 q_idle
            else
              ⌜lk' = 1⌝ ∗
              ((∃ (mgid : _root_.Iris.GName) (hv_orig : LLBCSharp.DataVal) (q_m : _root_.Iris.Qp),
                mutex3Model mid (1 : _root_.Iris.Qp).half (hv_orig, 1) ∗
                mutex3LockFlag mid (1 : _root_.Iris.Qp).half true ∗
                (γ_rd ↪●MAP singletonGuardMap mgid) ∗
                mutexPark γ_pk (1 : _root_.Iris.Qp).half q_m.half ∗
                _root_.Iris.CancelableInvariant.own γ_sh_lk q_m.half ∗
                _root_.Iris.CancelableInvariant.own γ_m q_m.half) ∨
              (∃ (mgid : _root_.Iris.GName) (v : LLBC.Val) (hv_cur : LLBCSharp.DataVal)
                 (γt_src : LLBC.ThreadId) (vs_v : PL.PLVal) (q_idle : _root_.Iris.Qp),
                ⌜vs_v.length = τ.sizeof ∧ LLBC.OwnPlainValTyLLBC τ v hv_cur⌝ ∗
                (a_m.shift 1 ↦slice vs_v) ∗
                I_T.own γt_src v vs_v ∗
                mutex3Model mid (1 : _root_.Iris.Qp).half (hv_cur, 1) ∗
                mutex3LockFlag mid (1 : _root_.Iris.Qp).half true ∗
                (γ_rd ↪●MAP singletonGuardMap mgid) ∗
                mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur ∗
                mutexPark γ_pk 1 q_idle)))
              ={(E \ ↑((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid)) \ ↑(LLBC.Iris.pcellN .@ cid_lk), E}=∗
            _root_.Iris.CancelableInvariant.own γ_sh_lk q_acc) := by
  have hsub_m : ↑((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid) ⊆ E :=
    CoPset.subseteq_trans (libSyncN_sub_syncN_idx 0 mid) hsub
  have hsub_p : ↑(LLBC.Iris.pcellN .@ cid_lk) ⊆ E \ ↑((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid) :=
    pcellN_cid_sub_diff_libSyncN cid_lk 0 mid hsub
  haveI := P_mutex3_timeless (hlc := hlc) (GF := GF) τ I_T a_m mid γ_rd γ_pk γ_sh_lk γ_m cid_lk
  iintro #Hc_lk Ho_lk #Hc_m Ho_m
  imod (_root_.Iris.CancelableInvariant.acc hsub_m) $$ Hc_m Ho_m with ⟨>Hbody_m, Ho_m, Hclose_m⟩
  iunfold P_mutex3 at Hbody_m
  icases Hbody_m with (⟨%v₀, %hv₀, %γt₀, %vs₀, %q_idle₀, %hp₀, Hfrag_lk, Hsl₀, HI₀, Hmod₀, Hlf₀, Hrd₀, Hpk₀⟩ |
      ⟨%mgid₀, %hv₀, %q_m₀, Hfrag_lk, Hmod₀, Hlf₀, Hrd₀, Hpk₀, Ho_lk₀, Ho_m₀⟩ |
      ⟨%mgid₀, %v₀, %hv₀, %γt₀, %vs₀, %q_idle₀, %hp₀, Hfrag_lk, Hsl₀, HI₀, Hmod₀, Hlf₀, Hrd₀, Hmg₀, Hpk₀⟩)
  · imod (LLBC.Iris.pcell_atomic_acc (τ := .int) hsub_p) $$ Hc_lk Ho_lk Hfrag_lk
      with ⟨%hlen, Hsl, Hclose_p⟩
    icases (PL.Iris.pointsToSlice_singleton a_m (.own 1) (.lit (.int 0))).mp $$ Hsl with Hcell
    imodintro
    iexists 0
    iframe Ho_m Hcell
    isplitl [Hsl₀ HI₀ Hmod₀ Hlf₀ Hrd₀ Hpk₀]
    · simp only [↓reduceIte]
      iexists v₀, hv₀, γt₀, vs₀, q_idle₀
      isplitl []; · ipureintro; exact hp₀
      iframe Hsl₀ HI₀ Hmod₀ Hlf₀ Hrd₀ Hpk₀
    · iintro %lk' Hcell' Hbody'
      icases (PL.Iris.pointsToSlice_singleton a_m (.own 1) (.lit (.int lk'))).mpr $$ Hcell' with Hsl'
      have hlen' : ([PL.Cell.lit (PL.Lit.int lk')] : PL.PLVal).length = LLBC.Ty.int.sizeof := rfl
      imod Hclose_p $$ %([.lit (.int lk')]) %hlen' Hsl' with ⟨Hfrag', Ho_lk'⟩
      imod Hclose_m $$ [Hfrag' Hbody'] with -
      · inext
        unfold P_mutex3
        by_cases h0 : lk' = 0
        · subst h0
          irevert Hbody'; simp only [↓reduceIte]; iintro Hbody'
          ileft
          icases Hbody' with ⟨%v₁, %hv₁, %γt₁, %vs₁, %q_idle₁, %hp₁, Hsl₁, HI₁, Hmod₁, Hlf₁, Hrd₁, Hpk₁⟩
          iexists v₁, hv₁, γt₁, vs₁, q_idle₁
          isplitl []; · ipureintro; exact hp₁
          iframe Hfrag' Hsl₁ HI₁ Hmod₁ Hlf₁ Hrd₁ Hpk₁
        · irevert Hbody'; simp only [h0, ↓reduceIte]; iintro ⟨%hlk1, (Hlk | Hleak)⟩
          · subst hlk1
            iright; ileft
            icases Hlk with ⟨%mgid₁, %hv₁, %q_m₁, Hmod₁, Hlf₁, Hrd₁, Hpk₁, Ho_lk₁, Ho_m₁⟩
            iexists mgid₁, hv₁, q_m₁
            iframe Hfrag' Hmod₁ Hlf₁ Hrd₁ Hpk₁ Ho_lk₁ Ho_m₁
          · subst hlk1
            iright; iright
            icases Hleak with ⟨%mgid₁, %v₁, %hv₁, %γt₁, %vs₁, %q_idle₁, %hp₁, Hsl₁, HI₁, Hmod₁, Hlf₁, Hrd₁, Hmg₁, Hpk₁⟩
            iexists mgid₁, v₁, hv₁, γt₁, vs₁, q_idle₁
            isplitl []; · ipureintro; exact hp₁
            iframe Hfrag' Hsl₁ HI₁ Hmod₁ Hlf₁ Hrd₁ Hmg₁ Hpk₁
      imodintro; iexact Ho_lk'
  · imod (LLBC.Iris.pcell_atomic_acc (τ := .int) hsub_p) $$ Hc_lk Ho_lk Hfrag_lk
      with ⟨%hlen, Hsl, Hclose_p⟩
    icases (PL.Iris.pointsToSlice_singleton a_m (.own 1) (.lit (.int 1))).mp $$ Hsl with Hcell
    imodintro
    iexists 1
    iframe Ho_m Hcell
    isplitl [Hmod₀ Hlf₀ Hrd₀ Hpk₀ Ho_lk₀ Ho_m₀]
    · have hne : ¬ ((1 : Int) = 0) := by decide
      simp only [hne, ↓reduceIte]
      isplitl []; · ipureintro; trivial
      ileft
      iexists mgid₀, hv₀, q_m₀
      iframe Hmod₀ Hlf₀ Hrd₀ Hpk₀ Ho_lk₀ Ho_m₀
    · iintro %lk' Hcell' Hbody'
      icases (PL.Iris.pointsToSlice_singleton a_m (.own 1) (.lit (.int lk'))).mpr $$ Hcell' with Hsl'
      have hlen' : ([PL.Cell.lit (PL.Lit.int lk')] : PL.PLVal).length = LLBC.Ty.int.sizeof := rfl
      imod Hclose_p $$ %([.lit (.int lk')]) %hlen' Hsl' with ⟨Hfrag', Ho_lk'⟩
      imod Hclose_m $$ [Hfrag' Hbody'] with -
      · inext
        unfold P_mutex3
        by_cases h0 : lk' = 0
        · subst h0
          irevert Hbody'; simp only [↓reduceIte]; iintro Hbody'
          ileft
          icases Hbody' with ⟨%v₁, %hv₁, %γt₁, %vs₁, %q_idle₁, %hp₁, Hsl₁, HI₁, Hmod₁, Hlf₁, Hrd₁, Hpk₁⟩
          iexists v₁, hv₁, γt₁, vs₁, q_idle₁
          isplitl []; · ipureintro; exact hp₁
          iframe Hfrag' Hsl₁ HI₁ Hmod₁ Hlf₁ Hrd₁ Hpk₁
        · irevert Hbody'; simp only [h0, ↓reduceIte]; iintro ⟨%hlk1, (Hlk | Hleak)⟩
          · subst hlk1
            iright; ileft
            icases Hlk with ⟨%mgid₁, %hv₁, %q_m₁, Hmod₁, Hlf₁, Hrd₁, Hpk₁, Ho_lk₁, Ho_m₁⟩
            iexists mgid₁, hv₁, q_m₁
            iframe Hfrag' Hmod₁ Hlf₁ Hrd₁ Hpk₁ Ho_lk₁ Ho_m₁
          · subst hlk1
            iright; iright
            icases Hleak with ⟨%mgid₁, %v₁, %hv₁, %γt₁, %vs₁, %q_idle₁, %hp₁, Hsl₁, HI₁, Hmod₁, Hlf₁, Hrd₁, Hmg₁, Hpk₁⟩
            iexists mgid₁, v₁, hv₁, γt₁, vs₁, q_idle₁
            isplitl []; · ipureintro; exact hp₁
            iframe Hfrag' Hsl₁ HI₁ Hmod₁ Hlf₁ Hrd₁ Hmg₁ Hpk₁
      imodintro; iexact Ho_lk'
  · imod (LLBC.Iris.pcell_atomic_acc (τ := .int) hsub_p) $$ Hc_lk Ho_lk Hfrag_lk
      with ⟨%hlen, Hsl, Hclose_p⟩
    icases (PL.Iris.pointsToSlice_singleton a_m (.own 1) (.lit (.int 1))).mp $$ Hsl with Hcell
    imodintro
    iexists 1
    iframe Ho_m Hcell
    isplitl [Hsl₀ HI₀ Hmod₀ Hlf₀ Hrd₀ Hmg₀ Hpk₀]
    · have hne : ¬ ((1 : Int) = 0) := by decide
      simp only [hne, ↓reduceIte]
      isplitl []; · ipureintro; trivial
      iright
      iexists mgid₀, v₀, hv₀, γt₀, vs₀, q_idle₀
      isplitl []; · ipureintro; exact hp₀
      iframe Hsl₀ HI₀ Hmod₀ Hlf₀ Hrd₀ Hmg₀ Hpk₀
    · iintro %lk' Hcell' Hbody'
      icases (PL.Iris.pointsToSlice_singleton a_m (.own 1) (.lit (.int lk'))).mpr $$ Hcell' with Hsl'
      have hlen' : ([PL.Cell.lit (PL.Lit.int lk')] : PL.PLVal).length = LLBC.Ty.int.sizeof := rfl
      imod Hclose_p $$ %([.lit (.int lk')]) %hlen' Hsl' with ⟨Hfrag', Ho_lk'⟩
      imod Hclose_m $$ [Hfrag' Hbody'] with -
      · inext
        unfold P_mutex3
        by_cases h0 : lk' = 0
        · subst h0
          irevert Hbody'; simp only [↓reduceIte]; iintro Hbody'
          ileft
          icases Hbody' with ⟨%v₁, %hv₁, %γt₁, %vs₁, %q_idle₁, %hp₁, Hsl₁, HI₁, Hmod₁, Hlf₁, Hrd₁, Hpk₁⟩
          iexists v₁, hv₁, γt₁, vs₁, q_idle₁
          isplitl []; · ipureintro; exact hp₁
          iframe Hfrag' Hsl₁ HI₁ Hmod₁ Hlf₁ Hrd₁ Hpk₁
        · irevert Hbody'; simp only [h0, ↓reduceIte]; iintro ⟨%hlk1, (Hlk | Hleak)⟩
          · subst hlk1
            iright; ileft
            icases Hlk with ⟨%mgid₁, %hv₁, %q_m₁, Hmod₁, Hlf₁, Hrd₁, Hpk₁, Ho_lk₁, Ho_m₁⟩
            iexists mgid₁, hv₁, q_m₁
            iframe Hfrag' Hmod₁ Hlf₁ Hrd₁ Hpk₁ Ho_lk₁ Ho_m₁
          · subst hlk1
            iright; iright
            icases Hleak with ⟨%mgid₁, %v₁, %hv₁, %γt₁, %vs₁, %q_idle₁, %hp₁, Hsl₁, HI₁, Hmod₁, Hlf₁, Hrd₁, Hmg₁, Hpk₁⟩
            iexists mgid₁, v₁, hv₁, γt₁, vs₁, q_idle₁
            isplitl []; · ipureintro; exact hp₁
            iframe Hfrag' Hsl₁ HI₁ Hmod₁ Hlf₁ Hrd₁ Hmg₁ Hpk₁
      imodintro; iexact Ho_lk'

private theorem wp_mutex3_spin_loop {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    {τ : LLBC.Ty} {I_T : LLBC.Iris.SemTyInterp hlc GF}
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {b_m b_cas : PL.BlockId} {a_m : PL.Addr} {cid_lk : LLBC.CellId}
    {mid γ_rd γ_pk γ_sh_lk γ_m : _root_.Iris.GName} {q : _root_.Iris.Qp}
    (Φ_after : eraseDataTy (eraseTyData (toSymbolicTy τ)) → IProp GF) :
    let loopBody : PL.Iris.Expr :=
      .seq
        (.store (.val (.val [.ptr ⟨b_cas, 0⟩]))
          (.cas (.load (.val (.val [.ptr ⟨b_m, 0⟩])) 1)
            (.val (.val [.lit (.int 0)])) (.val (.val [.lit (.int 1)]))))
        (.ite (.load (.val (.val [.ptr ⟨b_cas, 0⟩])) 1)
          (.val (.eff (.brk 0))) (.val (.eff (.cont 0))));
    let dt := eraseTyData (toSymbolicTy τ);
    ⊢@{IProp GF}
      _root_.Iris.CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_lk) γ_sh_lk
        (LLBC.Iris.P_pcell a_m .int cid_lk γ_sh_lk) -∗
      _root_.Iris.CancelableInvariant.cinv ((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid) γ_m
        (P_mutex3 τ I_T a_m mid γ_rd γ_pk γ_sh_lk γ_m cid_lk) -∗
      (⟨b_m, 0⟩ ↦cell .ptr a_m) -∗
      (∃ c_cas : PL.Cell, ⟨b_cas, 0⟩ ↦cell c_cas) -∗
      _root_.Iris.CancelableInvariant.own γ_sh_lk q -∗
      _root_.Iris.CancelableInvariant.own γ_m q -∗
      ((|={E \ ↑LLBC.Iris.syncN, ∅}=>
          ∃ hv_log : LLBCSharp.DataVal,
            ⌜DataValHasTy hv_log dt⌝ ∗
            mutex3Model mid (1 : _root_.Iris.Qp).half (hv_log, 0) ∗
            mutex3LockFlag mid (1 : _root_.Iris.Qp).half false ∗
            (∀ r : eraseDataTy dt,
              ⌜toDataValD dt r = hv_log⌝ -∗
              mutex3LockFlag mid (1 : _root_.Iris.Qp).half true ={∅, E \ ↑LLBC.Iris.syncN}=∗
                |={E}=> Φ_after r)) ∨
       (∃ idx : Mutex3ScopeAcquireIdx GF mid,
          _root_.Iris.CancelableInvariant.cinv (userAmgN .@ mid) idx.γ_u
            (scopeMutexBody3 mid idx.P idx.L_inv) ∗
          _root_.Iris.CancelableInvariant.own idx.γ_u idx.q_u ∗
          idx.L_inv ∗
          (∀ r : eraseDataTy dt,
            ⌜DataValHasTy (toDataValD dt r) dt⌝ -∗
            _root_.Iris.CancelableInvariant.own idx.γ_u idx.q_u -∗
            idx.P (toDataValD dt r) ={E}=∗ Φ_after r))) -∗
      WP (PL.Iris.Expr.loop loopBody loopBody) @ st; E {{ w,
        ∃ (r : eraseDataTy dt)
          (v : LLBC.Val) (hv : LLBCSharp.DataVal) (γt_src : LLBC.ThreadId)
          (vs_v : PL.PLVal) (mgid : _root_.Iris.GName),
          ⌜w = .val [.lit .unit] ∧ vs_v.length = τ.sizeof ∧
            LLBC.OwnPlainValTyLLBC τ v hv ∧
            toDataValD dt r = hv⌝ ∗
          (⟨b_m, 0⟩ ↦cell .ptr a_m) ∗
          (⟨b_cas, 0⟩ ↦cell PL.Cell.true) ∗
          (a_m.shift 1 ↦slice vs_v) ∗
          I_T.own γt_src v vs_v ∗
          _root_.Iris.CancelableInvariant.own γ_sh_lk q.half ∗
          _root_.Iris.CancelableInvariant.own γ_m q.half ∗
          mutex3Model mid (1 : _root_.Iris.Qp).half (hv, 1) ∗
          mutexGuardReg mgid (mid, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk, a_m, q) ∗
          mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv ∗
          mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv ∗
          mutex3GuardToken γ_rd mgid ∗
          mutex3GuardToken γ_rd mgid ∗
          mutexPark γ_pk (1 : _root_.Iris.Qp).half q.half ∗
          Φ_after r }} := by
  intro loopBody dt
  iintro #Hc_lk #Hc_m Hbm_c Hbcas_c Ho_lk Ho_m Hreq
  iloeb as IH
  icases Hbcas_c with ⟨%c_cas, Hbcas_c⟩
  dsimp only [loopBody]; pl_steps
  isplit_half Ho_lk with Ho_lk_acc Ho_lk_park
  isplit_half Ho_m with Ho_m_acc Ho_m_park
  iapply _root_.Iris.wp_atomic
  imod (mutex3_cinvs_lk_acc (τ := τ) (I_T := I_T) hsub) $$ Hc_lk Ho_lk_acc Hc_m Ho_m_acc
    with ⟨%lk_val, Ho_m_acc, Hcell_lk, Hbody, Hclose_lk⟩
  by_cases hlk : lk_val = 0
  · subst hlk
    simp only [↓reduceIte]
    icases Hbody with ⟨%v, %hv, %γt_src, %vs_v, %q_idle, ⟨%hlen_v, %hplain⟩,
      Hsl_v, HI_v, Hmod_inv, Hlf_inv, Hrd_map, Hpk_m⟩
    imod (mutexPark_park_split (γ_pk := γ_pk) (q_old := q_idle) (q_new := q.half)) $$ Hpk_m
      with ⟨Hpk_inv, Hpk_own⟩
    imod (mutexGuardState_alloc (mid, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk, a_m, q) hv) with
      ⟨%mgid, #Hreg, Hmg1, Hmg2⟩
    imod (_root_.Iris.ghost_map_insert (H := NatMapF) mgid ()
        (singletonGuardMap_get_empty mgid)) $$ Hrd_map with ⟨Hrd_map', Hrd_full⟩
    irevert Hrd_map'
    rw [show (Std.insert (Std.empty : NatMapF Unit) mgid () : NatMapF Unit) = singletonGuardMap mgid from rfl]
    iintro Hrd_map'
    isplit_half Hrd_full with Hrd1 Hrd2
    have hplain_sym : OwnPlainValTy (toSymbolicTy τ) v hv := by
      apply OwnPlainValTy.to_llbc.mpr; simpa [toLLBCTy_toSymbolicTy] using hplain
    obtain ⟨r_raw, hr_eq⟩ := exists_of_dataValHasTy hplain_sym.valHasType
    icases Hreq with (Hau | Hsc)
    · have hsub_sync : E \ ↑LLBC.Iris.syncN ⊆
          (E \ ↑((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid)) \ ↑(LLBC.Iris.pcellN .@ cid_lk) := by
        intro x hx
        rcases _root_.Iris.Std.LawfulSet.mem_diff.mp hx with ⟨hxE, hxS⟩
        refine _root_.Iris.Std.LawfulSet.mem_diff.mpr ⟨_root_.Iris.Std.LawfulSet.mem_diff.mpr ⟨hxE, ?_⟩, ?_⟩
        · intro hxm; exact hxS (libSyncN_sub_syncN_idx 0 mid x hxm)
        · intro hxp; exact hxS (LLBC.Iris.pcellN_cid_sub_syncN cid_lk x hxp)
      imod fupd_mask_subseteq hsub_sync with Hback_sync
      imod Hau with ⟨%hv_log, %hdt_log, Hmod_cli, Hlf_cli, Hcommit⟩
      icases mutex3Model_agree $$ Hmod_inv Hmod_cli with %heq_hv
      injection heq_hv with heq_hv'
      subst heq_hv'
      imod (mutex3Model_update (by rw [_root_.Iris.Qp.half_add_half]) (hv, 1)) $$
        Hmod_inv Hmod_cli with ⟨Hmod_inv', Hmod_own'⟩
      imod (mutex3LockFlag_update (by rw [_root_.Iris.Qp.half_add_half]) true) $$
        Hlf_inv Hlf_cli with ⟨Hlf_inv', Hlf_own'⟩
      imodintro
      iapply (PL.Iris.wp_cas_eq (s := st) (E := ∅) (addr := a_m)
        (c := .lit (.int 0)) (c_exp := .lit (.int 0)) (c_des := .lit (.int 1)) rfl) $$ Hcell_lk
      iintro !> Hcell_lk'
      imod Hcommit $$ %r_raw [] Hlf_own' with HΦ
      · ipureintro; exact hr_eq
      imod Hback_sync
      imod Hclose_lk $$ %1 Hcell_lk' [Hmod_inv' Hlf_inv' Hrd_map' Hpk_inv Ho_lk_park Ho_m_park]
        with Ho_lk_acc'
      · have hne1 : ¬ ((1 : Int) = 0) := by decide
        simp only [hne1, ↓reduceIte]
        isplitl []; · ipureintro; trivial
        ileft
        iexists mgid, hv, q
        iframe Hmod_inv' Hlf_inv' Hrd_map' Hpk_inv Ho_lk_park Ho_m_park
      imod HΦ
      imodintro
      pl_steps
      iapply PL.Iris.wp_loop_brk_zero
      iintro !>
      iexists r_raw, v, hv, γt_src, vs_v, mgid
      isplit; · ipureintro; exact ⟨rfl, hlen_v, hplain, hr_eq⟩
      iframe Hbm_c Hbcas_c Hsl_v HI_v Ho_lk_acc' Ho_m_acc Hmod_own' Hreg Hmg1 Hmg2 Hrd1 Hrd2 Hpk_own HΦ
    · icases Hsc with ⟨%idx, #Hcu, Hou, HL, Hcommit⟩
      have hsub_u := userAmgN_sub_diff_mutex3 hsub mid cid_lk
      haveI := scopeMutexBody3_timeless mid idx.P idx.L_inv idx.hp_tl idx.hl_tl
      imod (_root_.Iris.CancelableInvariant.acc hsub_u) $$ Hcu Hou with ⟨>Hbody_u, Hou', Hclose_u⟩
      iunfold scopeMutexBody3 at Hbody_u
      icases Hbody_u with (Hleft | Hright)
      · icases Hleft with ⟨%hv_log, Hlf_u, Hmod_u, HP⟩
        icases mutex3Model_agree $$ Hmod_inv Hmod_u with %heq_hv
        injection heq_hv with heq_hv'
        subst heq_hv'
        imod (mutex3Model_update (by rw [_root_.Iris.Qp.half_add_half]) (hv, 1)) $$
          Hmod_inv Hmod_u with ⟨Hmod_inv', Hmod_own'⟩
        imod (mutex3LockFlag_update (by rw [_root_.Iris.Qp.half_add_half]) true) $$
          Hlf_inv Hlf_u with ⟨Hlf_inv', Hlf_u'⟩
        imod Hclose_u $$ [Hlf_u' HL] with -
        · inext
          unfold scopeMutexBody3
          iright
          iframe Hlf_u' HL
        imod (fupd_mask_subseteq
          (E1 := (E \ ↑((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid)) \ ↑(LLBC.Iris.pcellN .@ cid_lk))
          (E2 := ∅) _root_.Iris.Std.LawfulSet.empty_subset) with Hback_mask
        imodintro
        iapply (PL.Iris.wp_cas_eq (s := st) (E := ∅) (addr := a_m)
          (c := .lit (.int 0)) (c_exp := .lit (.int 0)) (c_des := .lit (.int 1)) rfl) $$ Hcell_lk
        iintro !> Hcell_lk'
        imod Hback_mask
        imod Hclose_lk $$ %1 Hcell_lk' [Hmod_inv' Hlf_inv' Hrd_map' Hpk_inv Ho_lk_park Ho_m_park]
          with Ho_lk_acc'
        · have hne1 : ¬ ((1 : Int) = 0) := by decide
          simp only [hne1, ↓reduceIte]
          isplitl []; · ipureintro; trivial
          ileft
          iexists mgid, hv, q
          iframe Hmod_inv' Hlf_inv' Hrd_map' Hpk_inv Ho_lk_park Ho_m_park
        irevert HP; rw [← hr_eq]; iintro HP
        have hdt_r : LLBCSharp.DataValHasTy (LLBCSharp.toDataValD dt r_raw) dt := by
          rw [hr_eq]; exact hplain_sym.valHasType
        ihave HΦ : |={E}=> Φ_after r_raw $$ [Hcommit Hou' HP]
        · iapply Hcommit $$ %r_raw [] Hou' HP
          ipureintro; exact hdt_r
        imod HΦ
        imodintro
        pl_steps
        iapply PL.Iris.wp_loop_brk_zero
        iintro !>
        iexists r_raw, v, hv, γt_src, vs_v, mgid
        isplit; · ipureintro; exact ⟨rfl, hlen_v, hplain, hr_eq⟩
        irevert Hmod_own'; rw [← hr_eq]; iintro Hmod_own'
        iframe Hbm_c Hbcas_c Hsl_v HI_v Ho_lk_acc' Ho_m_acc Hmod_own' Hreg Hmg1 Hmg2 Hrd1 Hrd2 Hpk_own HΦ
      · icases Hright with ⟨Hlf_u, _⟩
        icases mutex3LockFlag_agree $$ Hlf_inv Hlf_u with %habs
        cases habs
  · have hne_cell : PL.Cell.lit (.int lk_val) ≠ PL.Cell.lit (.int 0) := by
      intro h; injection h with hl; exact hlk (by injection hl)
    imod (fupd_mask_subseteq
      (E1 := (E \ ↑((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid)) \ ↑(LLBC.Iris.pcellN .@ cid_lk))
      (E2 := ∅) _root_.Iris.Std.LawfulSet.empty_subset) with Hback_mask
    imodintro
    iapply (PL.Iris.wp_cas_ne (s := st) (E := ∅)
      (addr := a_m) (c := .lit (.int lk_val)) (c_exp := .lit (.int 0)) (c_des := .lit (.int 1)) hne_cell)
      $$ Hcell_lk
    iintro !> Hcell_lk'
    imod Hback_mask
    imod Hclose_lk $$ %lk_val Hcell_lk' [Hbody] with Ho_lk_acc'
    · simp only [hlk, ↓reduceIte]
      iexact Hbody
    icombine_half Ho_lk_acc' Ho_lk_park as Ho_lk'
    icombine_half Ho_m_acc Ho_m_park as Ho_m'
    imodintro
    pl_steps
    iapply PL.Iris.wp_loop_cont_zero
    iintro !>
    iapply IH $$ Hbm_c [Hbcas_c] Ho_lk' Ho_m' Hreq
    · iexists PL.Cell.false; iexact Hbcas_c

private theorem mutex3_lock_proj_recover {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {E : CoPset} (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {τ : LLBC.Ty} {I_T : LLBC.Iris.SemTyInterp hlc GF}
    (hadt_m : LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
      (mutexSpec τ) =
      mutex3SemAdtEntry τ I_T)
    (hadt_g : LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
      (mutexGuardSpec 0 τ) =
      mutexGuardSemAdtEntry 0 τ I_T)
    {mid mgid γ_rd γ_pk γ_sh_lk γ_m : _root_.Iris.GName} {cid_lk : LLBC.CellId}
    {a_m : PL.Addr} {q : _root_.Iris.Qp} {ℓ_m : LLBC.Loan} {F_m : LLBCSharp.IrisWP.PosFrac}
    {u_m : LLBC.Val} {ownAux_g : LLBC.ModelVal} :
    letI := I_T.timeless_own;
    ⊢@{IProp GF}
      (ℓ_m ↦addr a_m) -∗
      mutex3RdReg mid γ_rd -∗
      mutexGuardReg mgid (mid, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk, a_m, q) -∗
      _root_.Iris.CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_lk) γ_sh_lk
        (LLBC.Iris.P_pcell a_m .int cid_lk γ_sh_lk) -∗
      _root_.Iris.CancelableInvariant.cinv ((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid) γ_m
        (P_mutex3 τ I_T a_m mid γ_rd γ_pk γ_sh_lk γ_m cid_lk) -∗
      ⌜u_m = LLBC.Val.adtShr (mutexSpec τ) (.nat mid)
        (.prod (.nat cid_lk) (.prod (.nat γ_rd) (.prod (.nat γ_pk)
          (.prod (.nat γ_sh_lk) (.nat γ_m))))) ∧
        τ.isSend = Bool.true ∧ LLBC.Iris.IsSemSend τ I_T ∧
        (τ.isSync = Bool.true → LLBC.Iris.IsSemSync τ I_T)⌝ -∗
      ((ℓ_m ↦shr[γt]{q} u_m) -∗ LLBCSharp.IrisWP.shrLoanTokFrac γt ℓ_m F_m.toShrFrac u_m) -∗
      LLBCSharp.IrisWP.concreteProjShr γt 0
        [(LLBCSharp.Ty.adt (mutexGuardSpec 0 τ),
          LLBC.Val.adt (mutexGuardSpec 0 τ) (.prod (.nat mid) (.nat mgid)) ownAux_g [.ptr a_m])] ={E}=∗
      LLBCSharp.IrisWP.rawShrTokBag γt [(ℓ_m, F_m.toShrFrac, u_m)] := by
  iintro #Haddr #HrdReg #Hreg #Hc_lk #Hc_m ⟨%hum, %hsend, %hsem, %hsync⟩ Hrem Hproj
  irevert Hproj
  unfold LLBCSharp.IrisWP.concreteProjShr LLBCSharp.IrisWP.ProjResShr
  rw [LLBCSharp.IrisWP.ProjResShrCore_adt]
  rw [show LLBCSharp.IrisWP.adtShrBackIdxs [0] (mutexGuardSpec 0 τ) = [0] from rfl]
  dsimp only [LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.regionBackModels]
  simp only [List.isEmpty_cons, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  iintro ⟨⟨%_, Hadt_proj⟩, _⟩
  irevert Hadt_proj
  unfold LLBCSharp.IrisWP.adtProjListShr
  rw [show LLBCSharp.IrisWP.adtShrBackIdxs [0] (mutexGuardSpec 0 τ) = [0] from rfl]
  iintro Hadt_proj
  icases BI.BigSepL.bigSepL_singleton.mp $$ Hadt_proj with Hadt_proj
  irevert Hadt_proj
  rw [hadt_g]
  dsimp only [mutexGuardSemAdtEntry]
  unfold mutexGuardAdtProj
  simp only [beq_self_eq_true, ↓reduceIte]
  haveI : BI.Timeless (PROP := IProp GF)
      (P_mutex3 τ I_T a_m mid γ_rd γ_pk γ_sh_lk γ_m cid_lk) :=
    P_mutex3_timeless τ I_T a_m mid γ_rd γ_pk γ_sh_lk γ_m cid_lk
  iintro (Hd | Hf)
  · icases Hd with ⟨%mid', %mgid', %γ_rd', %γ_pk', %γ_sh_lk', %γ_m', %cid_lk', %a_m', %q',
      ⟨%hkey, -⟩, #Hreg', Ho_lk_full, Ho_m_full⟩
    injection hkey with hm1 hm2
    injection hm1 with hm1; injection hm2 with hm2
    subst hm1 hm2
    icases mutexGuardReg_agree $$ Hreg Hreg' with %heq_reg
    simp only [Prod.mk.injEq] at heq_reg
    rcases heq_reg with ⟨_, rfl, rfl, rfl, rfl, rfl, _, rfl⟩
    ihave Hshr_cells : LLBC.Iris.shrValCells (GF := GF) γt q a_m u_m $$ [Ho_lk_full Ho_m_full]
    · rw [hum]
      dsimp only [LLBC.Iris.shrValCells]
      rw [hadt_m]
      dsimp only [mutex3SemAdtEntry]
      unfold mutex3AdtShr
      iexists mid, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk
      isplitl []; · ipureintro; exact ⟨rfl, rfl, hsend, hsem, hsync⟩
      iframe HrdReg Hc_lk Ho_lk_full Hc_m Ho_m_full
    ihave Htok_in : LLBCSharp.IrisWP.shrLoanTokFrac γt ℓ_m F_m.toShrFrac u_m $$ [Hrem Hshr_cells]
    · iapply Hrem
      unfold LLBC.Iris.shrLoanTok
      iexists a_m; iframe Haddr Hshr_cells
    imodintro
    unfold LLBCSharp.IrisWP.rawShrTokBag LLBCSharp.IrisWP.rawShrTok
    isplitl [Htok_in]
    · iexists a_m; iframe Htok_in Haddr
    · unfold LLBCSharp.IrisWP.rawShrTokBag; ipureintro; trivial
  · icases Hf with ⟨%mid', %mgid', %γ_rd', %γ_pk', %γ_sh_lk', %γ_m', %cid_lk',
      %a_m', %q', %v_v, %hv_orig, %hv_cur, %vs_v,
      ⟨%hkey, _, %hlen_v, %hplain_v, _⟩,
      Hsl_v, HI_v, Ho_lk_h, Ho_m_h, Hmod_f, #Hreg', Hmg_f, Hrd_f, Hpk_h⟩
    injection hkey with hm1 hm2
    injection hm1 with hm1; injection hm2 with hm2
    subst hm1 hm2
    icases mutexGuardReg_agree $$ Hreg Hreg' with %heq_reg
    simp only [Prod.mk.injEq] at heq_reg
    rcases heq_reg with ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hsub_m : ↑((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid) ⊆ E :=
      CoPset.subseteq_trans (libSyncN_sub_syncN_idx 0 mid) hsub
    imod (_root_.Iris.CancelableInvariant.acc hsub_m) $$ Hc_m Ho_m_h with ⟨>Hbody, Ho_m_h', Hclose_m⟩
    iunfold P_mutex3 at Hbody
    icases Hbody with (Hu | Hlk | Hleak)
    · icases Hu with ⟨%_, %_, %_, %_, %_, -, -, -, -, -, -, -, Hpk_u⟩
      iexfalso
      iapply (mutexPark_gt_one_false (by
        have : (1 : _root_.Iris.Qp).val = 1 := rfl
        have : ((1 : _root_.Iris.Qp).half).val = 1 / 2 := _root_.Iris.Qp.val_half 1
        grind)) $$ Hpk_u Hpk_h
    · icases Hlk with ⟨%mgid_lk, %hv_orig_lk, %q_lk, Hflk, Hmod_lk, Hlf_lk, Hrd_map, Hpk_lk, Ho_lk_lk, Ho_m_lk⟩
      icases _root_.Iris.ghost_map_lookup $$ Hrd_map Hrd_f with %hlook
      have hmg_eq : mgid = mgid_lk := singletonGuardMap_get_some hlook
      subst hmg_eq
      icases mutex3Model_agree $$ Hmod_lk Hmod_f with %heq_m
      injection heq_m with heq_hv _
      subst heq_hv
      imod (mutex3Model_update (by rw [_root_.Iris.Qp.half_add_half]) (hv_cur, 1)) $$
        Hmod_lk Hmod_f with ⟨Hmod_leak, _⟩
      icases mutexPark_agree $$ Hpk_h Hpk_lk with %hq_eq
      have hq_lk_eq : q_lk = q := Subtype.ext (by
        have h1 := _root_.Iris.Qp.val_half q
        have h2 := _root_.Iris.Qp.val_half q_lk
        have hv := congrArg (fun p : _root_.Iris.Qp => p.val) hq_eq
        grind)
      irevert Ho_lk_lk Ho_m_lk
      rw [hq_lk_eq]
      iintro Ho_lk_lk Ho_m_lk
      imod (mutexPark_unpark (q_idle := 1)) $$ Hpk_h Hpk_lk with Hpk_full
      imod Hclose_m $$ [Hflk Hsl_v HI_v Hmod_leak Hlf_lk Hrd_map Hmg_f Hpk_full] with -
      · inext
        unfold P_mutex3
        iright; iright
        iexists mgid, v_v, hv_cur, γt, vs_v, 1
        isplitl []; · ipureintro; exact ⟨hlen_v, hplain_v⟩
        iframe Hflk Hsl_v HI_v Hmod_leak Hlf_lk Hrd_map Hmg_f Hpk_full
      icombine_half Ho_lk_h Ho_lk_lk as Ho_lk_full
      icombine_half Ho_m_h' Ho_m_lk as Ho_m_full
      ihave Hshr_cells : LLBC.Iris.shrValCells (GF := GF) γt q a_m u_m $$ [Ho_lk_full Ho_m_full]
      · rw [hum]
        dsimp only [LLBC.Iris.shrValCells]
        rw [hadt_m]
        dsimp only [mutex3SemAdtEntry]
        unfold mutex3AdtShr
        iexists mid, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk
        isplitl []; · ipureintro; exact ⟨rfl, rfl, hsend, hsem, hsync⟩
        iframe HrdReg Hc_lk Ho_lk_full Hc_m Ho_m_full
      ihave Htok_in : LLBCSharp.IrisWP.shrLoanTokFrac γt ℓ_m F_m.toShrFrac u_m $$ [Hrem Hshr_cells]
      · iapply Hrem
        unfold LLBC.Iris.shrLoanTok
        iexists a_m; iframe Haddr Hshr_cells
      imodintro
      unfold LLBCSharp.IrisWP.rawShrTokBag LLBCSharp.IrisWP.rawShrTok
      isplitl [Htok_in]
      · iexists a_m; iframe Htok_in Haddr
      · unfold LLBCSharp.IrisWP.rawShrTokBag; ipureintro; trivial
    · icases Hleak with ⟨%_, %_, %_, %_, %_, %_, -, -, -, -, -, -, -, -, Hpk_l⟩
      iexfalso
      iapply (mutexPark_gt_one_false (by
        have : (1 : _root_.Iris.Qp).val = 1 := rfl
        have : ((1 : _root_.Iris.Qp).half).val = 1 / 2 := _root_.Iris.Qp.val_half 1
        grind)) $$ Hpk_l Hpk_h

private theorem wp_callWrap_bind {hlc : HasLC} {s : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {lbs : List PL.BlockId} {retBlock : PL.BlockId} {retSz : Nat}
    {e : PL.Iris.Expr} {Φ : PL.Iris.RtVal → IProp GF} :
    ⊢@{IProp GF}
      WP e @ s; E {{ v, WP (PL.Iris.Expr.callWrap lbs retBlock retSz (.val v)) @ s; E {{ w, Φ w }} }} -∗
      WP (PL.Iris.Expr.callWrap lbs retBlock retSz e) @ s; E {{ w, Φ w }} := by
  iintro H
  have h : PL.Iris.Expr.callWrap lbs retBlock retSz e =
      (PL.Iris.EctxItem.callWrap lbs retBlock retSz).fillItem e := rfl
  rw [h]
  iapply (PL.Iris.wp_bind_fillItem (.callWrap lbs retBlock retSz))
  iapply (_root_.Iris.wp_wand (e := e)
    (Φ := fun v => iprop(WP (PL.Iris.Expr.callWrap lbs retBlock retSz (.val v)) @ s; E {{ w, Φ w }})))
    $$ H
  iintro %v Hv
  dsimp only [PL.Iris.EctxItem.fillItem]
  iexact Hv


theorem mutex3Lock_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hadt : HasMutexGuardAdtEnv (hlc := hlc) (GF := GF) lp.adtEnv)
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    {name : String} (hfind_sem : lp.fnEnv name = some (mutex3LockExternOf τ hnb name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasMutexGuardMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (mutex3LockExternOf τ hnb name) := by
  intro _ hm
  refine UnsafeAutomation.externFnBodySound_unary_shr' (ef := mutex3LockExternOf τ hnb name)
    (fLean := mutex3LockFnOf τ hnb name) hfind_sem rfl rfl rfl ?_
    (by simpa [toSymbolicTy, LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows,
      LLBC.TyList.hasBorrows, mutexSpec, LLBCSharp.toSymbolicTy_hasBorrows] using hnb)
  intro instGS γt E hsub i _ hi_fd x ℓ_m F_m q u_m a_m _ ha_llbcs hhvs_eq hx_shr
    hshr_plain _ calleeEnv b_m localBlocks' retBlock hlen_lb henv
  letI := instGS
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' : @HasMutexGuardMagicSpecs hlc GF instGS instBase.invGS _ MSpecs :=
    hasMutexGuardMagicSpecs_of_gs_eq (hlc := hlc) (GF := GF) rfl hm
  dsimp only [mutex3LockExternOf, ExternFun.ofFnLean, mutexLockPLDeclOf] at hlen_lb
  rcases localBlocks' with _ | ⟨b_cas, _ | _⟩
  · simp at hlen_lb
  rotate_left 1; · simp at hlen_lb
  have h_m : calleeEnv "m" = some b_m := by rw [henv]; rfl
  have h_cas : calleeEnv "cas_ok" = some b_cas := by rw [henv]; rfl
  have h_ret : calleeEnv "ret" = some retBlock := by rw [henv]; rfl
  dsimp only [toSymbolicTy, toDataVal] at hshr_plain hhvs_eq
  obtain ⟨mv_in, shrAux_in, rfl, hhv_eq, hmv_in⟩ :=
    LLBCSharp.IrisWP.ShrPlainValTy.inv_adt hshr_plain
  dsimp only [mutexSpec] at hmv_in
  let mid_x : Nat := x
  have hmid_eq : mv_in = .nat mid_x := by
    cases hmv_in with
    | nat n =>
      dsimp only [LLBC.toModelVal, LLBC.AdtSpec.model, mutexSpec] at hhv_eq
      injection hhv_eq with _ heq
      injection heq with heq'
      change x = n at heq'
      dsimp only [mid_x]; rw [heq']
  subst hmid_eq
  iintro #Hprog #Hall #Haddr Hshr_cells Hrem Hwp Hret_sz Hret_sl Hbm_sz Hbm_sl Hloc_blk
  iclear Hprog Hall
  irevert Hshr_cells
  dsimp only [LLBC.Iris.shrValCells]
  erw [hadt.1 τ]
  dsimp only [mutex3SemAdtEntry]
  unfold mutex3AdtShr
  iintro ⟨%mid, %γ_rd, %γ_pk, %γ_sh_lk, %γ_m, %cid_lk,
    ⟨%hmv, %hshr_aux, %hsend, %hsem, %hsync⟩, #HrdReg, #Hc_lk, Ho_lk, #Hc_m, Ho_m⟩
  injection hmv with hmid_eq; subst hmid_eq
  have hum : LLBC.Val.adtShr (mutexSpec τ) (.nat x) shrAux_in =
      LLBC.Val.adtShr (mutexSpec τ) (.nat x)
        (.prod (.nat cid_lk) (.prod (.nat γ_rd) (.prod (.nat γ_pk)
          (.prod (.nat γ_sh_lk) (.nat γ_m))))) := by
    rw [hshr_aux]
  iapply LLBC.Iris.fupd_lwp
  irevert Hwp
  erw [cast_eq]
  dsimp only [mutex3LockFnOf]
  have hm_any := fun R => llbcTy_hasMutBorrowsIn_false_of_sym hnb R
  have hret_eq : (Nat × Nat) =
      LLBCSharp.EraseReturn (E := SpecE) (mutexLockSigOf τ name).toSymbolicStub := by
    simp [LLBCSharp.EraseReturn, mutexLockSigOf, LLBC.FunSig.toSymbolicStub,
      LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows,
      LLBC.AdtSpec.hasMutBorrowsIn, LLBC.TyList.hasMutBorrowsIn, LLBC.AdtSpec.model,
      LLBC.ModelTy.LeanTy, mutexGuardSpec, mutexSpec, hm_any, LLBCSharp.eraseTy]
  erw [wpWith_cast_ret _ hret_eq]
  dsimp only [mutex3LockCore]
  rw [wpWith_bind_eq]
  iintro Hwp
  imod (wpWith_mutex3_lock_unpack hm'
      (SpecCall.mk "mutex3" "lock_enter" [.adt "Mutex" (.nat mid_x)] (some (1, .bot τ))
        (.data (eraseTyData (toSymbolicTy τ))))
      rfl (Or.inl rfl) _ rfl) $$ Hwp with Hlock_req
  imodintro
  iapply LLBC.Iris.lwp_of_wp
  iapply _root_.Iris.wp_fupd
  irevert Hloc_blk
  dsimp only [mutex3LockExternOf, ExternFun.ofFnLean, mutexLockPLDeclOf, List.map,
    List.zip, List.zipWith, PL.Iris.ownBlocks, List.replicate]
  iintro ⟨Hbcas_sz, Hbcas_sl, _⟩
  icases (PL.Iris.pointsToSlice_singleton ⟨b_m, 0⟩ (.own 1) (.ptr a_m)).mp $$ Hbm_sl with Hbm_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_cas, 0⟩ (.own 1) .bot).mp $$ Hbcas_sl with Hbcas_c
  icases (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) .bot).mp $$ Hret_sl with Hret_c
  iapply (wp_callWrap_bind (lbs := [b_m, b_cas]) (retBlock := retBlock) (retSz := 1))
  dsimp only [PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval, PL.Iris.toRuntimeOperand,
    PL.Iris.toRuntimePlace]
  rw [h_m, h_cas, h_ret]
  dsimp only
  iapply PL.Iris.wp_seq
  let Φ_after : eraseDataTy (eraseTyData (toSymbolicTy τ)) → IProp GF :=
    fun r =>
      LeanDev.ITree.Iris.wpWith (MSpecs γt) E i.Φ_panic
        (SpecE.call "mutexguard" "new"
          [.adt "Mutex" (.nat mid_x), toDataVal (toSymbolicTy τ) (dataToEraseTy (toSymbolicTy τ) r)]
          (.data (.adt "MutexGuard" (.prod .nat .nat))) (some (1, .bot τ)))
        (fun res => i.Ψ_itree (LLBCSharp.wrapReturnData (mutexLockSigOf τ name).toSymbolicStub
          (cast (by simp [LLBCSharp.EraseReturn, mutexLockSigOf, LLBC.FunSig.toSymbolicStub,
            LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows,
            LLBC.AdtSpec.hasMutBorrowsIn, LLBC.TyList.hasMutBorrowsIn, LLBC.AdtSpec.model,
            LLBC.ModelTy.LeanTy, mutexGuardSpec, mutexSpec, hm_any, LLBCSharp.eraseTy]) res)))
  ihave Hspin : WP (PL.Iris.Expr.loop
      (.seq (.store (.val (.val [.ptr ⟨b_cas, 0⟩]))
          (.cas (.load (.val (.val [.ptr ⟨b_m, 0⟩])) 1)
            (.val (.val [.lit (.int 0)])) (.val (.val [.lit (.int 1)]))))
        (.ite (.load (.val (.val [.ptr ⟨b_cas, 0⟩])) 1)
          (.val (.eff (.brk 0))) (.val (.eff (.cont 0)))))
      (.seq (.store (.val (.val [.ptr ⟨b_cas, 0⟩]))
          (.cas (.load (.val (.val [.ptr ⟨b_m, 0⟩])) 1)
            (.val (.val [.lit (.int 0)])) (.val (.val [.lit (.int 1)]))))
        (.ite (.load (.val (.val [.ptr ⟨b_cas, 0⟩])) 1)
          (.val (.eff (.brk 0))) (.val (.eff (.cont 0)))))) @ st; E {{ w,
      ∃ (r : eraseDataTy (eraseTyData (toSymbolicTy τ)))
        (v : LLBC.Val) (hv : LLBCSharp.DataVal) (γt_src : LLBC.ThreadId)
        (vs_v : PL.PLVal) (mgid : _root_.Iris.GName),
        ⌜w = .val [.lit .unit] ∧ vs_v.length = τ.sizeof ∧
          LLBC.OwnPlainValTyLLBC τ v hv ∧
          LLBCSharp.toDataValD (eraseTyData (toSymbolicTy τ)) r = hv⌝ ∗
        (⟨b_m, 0⟩ ↦cell .ptr a_m) ∗
        (⟨b_cas, 0⟩ ↦cell PL.Cell.true) ∗
        (a_m.shift 1 ↦slice vs_v) ∗
        (LLBC.Iris.evalTySem lp.adtEnv τ).own γt_src v vs_v ∗
        _root_.Iris.CancelableInvariant.own γ_sh_lk q.half ∗
        _root_.Iris.CancelableInvariant.own γ_m q.half ∗
        mutex3Model mid_x (1 : _root_.Iris.Qp).half (hv, 1) ∗
        mutexGuardReg mgid (mid_x, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk, a_m, q) ∗
        mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv ∗
        mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv ∗
        mutex3GuardToken γ_rd mgid ∗
        mutex3GuardToken γ_rd mgid ∗
        mutexPark γ_pk (1 : _root_.Iris.Qp).half q.half ∗
        Φ_after r }} $$ [Hbm_c Hbcas_c Ho_lk Ho_m Hlock_req]
  · iapply (wp_mutex3_spin_loop (st := st) (b_cas := b_cas)
      (τ := τ) (I_T := LLBC.Iris.evalTySem lp.adtEnv τ) hsub Φ_after)
      $$ Hc_lk Hc_m Hbm_c [Hbcas_c] Ho_lk Ho_m [Hlock_req]
    · iexists PL.Cell.bot; iexact Hbcas_c
    · icases Hlock_req with (Hau | Hsc)
      · ileft
        rw [mutex3LockAtomicSpec_enter]
        imod Hau with ⟨%hv_log, ⟨⟨%_, %hdt_log⟩, Hmod_log, Hlf_log⟩, Hclose_log⟩
        imodintro
        iexists hv_log
        isplitl []
        · ipureintro; exact hdt_log
        isplitl [Hmod_log]
        · iexact Hmod_log
        isplitl [Hlf_log]
        · iexact Hlf_log
        iintro %r %hr Hlf_done
        imod Hclose_log $$ %r [Hlf_done] with Hwp_new
        · isplitl []; · ipureintro; exact hr
          · iexact Hlf_done
        dsimp only [Φ_after]
        iexact Hwp_new
      · iright
        icases Hsc with ⟨%idx, ⟨%_, #Hcu, Hou, HL⟩, Hpost_sc⟩
        iexists idx
        isplitl []
        · iexact Hcu
        iframe Hou HL
        iintro %r %hdt_r Hou' HP
        imod Hpost_sc $$ %r [Hou' HP] with Hwp_new
        · isplitl []; · ipureintro; exact hdt_r
          · iframe Hou' HP
        dsimp only [Φ_after]
        imodintro
        iexact Hwp_new
  iapply _root_.Iris.wp_wand_r
  isplitl [Hspin]
  · iexact Hspin
  iintro %w ⟨%r, %v_v, %hv, %γt_src, %vs_v, %mgid, ⟨%hw, %hlen_v, %hplain_v, %hr_eq⟩,
      Hbm_c, Hbcas_c, Hsl_v, HI_v, Ho_lk_h, Ho_m_h, Hmod_own, #Hreg, Hmg1, Hmg2,
      Hrd1, Hrd2, Hpk_own, Hwp_new⟩
  subst hw
  iintro !>
  have hv_eq : toDataVal (toSymbolicTy τ) (dataToEraseTy (toSymbolicTy τ) r) = hv := by
    rw [toDataVal_dataToEraseTy, hr_eq]
  irevert Hwp_new; dsimp only [Φ_after]; rw [hv_eq]; iintro Hwp_new
  iapply _root_.Iris.fupd_wp
  imod (wpWith_mutexguard_unpack hm'
      (SpecCall.mk "mutexguard" "new" [.adt "Mutex" (.nat mid_x), hv] (some (1, .bot τ))
        (.data (.adt "MutexGuard" (.prod .nat .nat))))
      rfl
      { Idx := Unit,
        Pre := fun _ => iprop(True),
        Post := fun _ (p : Nat × Nat) =>
          iprop(⌜p.1 = mid_x⌝ ∗ mutexGuardModel p.2 (1 : _root_.Iris.Qp).half hv ∗
            mutexGuardCinvTok τ mid_x p.2) }
      (by simp [mutexGuardMagicSpec])) $$ Hwp_new with ⟨%_, _, Hpost_new⟩
  ispecialize Hpost_new $$ %(mid_x, mgid) [Hmg2 Hrd2]
  · isplitl []
    · ipureintro; rfl
    iframe Hmg2
    unfold mutexGuardCinvTok
    iexists γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk, a_m, q
    iframe Hreg HrdReg Hrd2 Hc_lk Hc_m
  imod Hpost_new with HΨ
  imodintro
  pl_steps
  iintro !>
  let ownAux_g : LLBC.ModelVal :=
    .prod (.nat γ_rd) (.prod (.nat γ_pk) (.prod (.nat γ_sh_lk) (.prod (.nat γ_m) (.nat cid_lk))))
  let v_ret_llbc : LLBC.Val :=
    .adt (mutexGuardSpec 0 τ) (.prod (.nat x) (.nat mgid)) ownAux_g [.ptr a_m]
  let hv_ret : DataVal := .adt "MutexGuard" (.prod (.nat x) (.nat mgid))
  have htm_ret : TyMatchesLLBC i.fd.retTy v_ret_llbc hv_ret := by
    rw [hi_fd]
    refine .adt rfl ?_ ?_ (by simp [mutexGuardSpec_sizeof])
    · exact LLBC.AdtSpec.EqUpToRegions.refl _
    · dsimp only [mutexLockSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        LLBC.toModelVal, LLBC.AdtSpec.model, mutexGuardSpec]
      exact .prod (.nat x) (.nat mgid)
  have hno_mut_sig : i.fd.hasMutSignature = Bool.false := by
    simp [hi_fd, mutexLockSigOf, LLBC.FunSig.toSymbolicStub,
      LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows,
      LLBC.AdtSpec.hasMutBorrowsIn, LLBC.TyList.hasMutBorrowsIn, mutexGuardSpec, mutexSpec, hm_any]
  have hproj_sig : i.fd.hasProjSig = Bool.true := by
    rw [hi_fd]
    simp [mutexLockSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasProjSig,
      LLBCSharp.Ty.hasProjTy, toSymbolicTy, mutexGuardSpec, LLBC.AdtSpec.regionArgs]
  have hlen_vs_ret : ([PL.Cell.ptr a_m] : PL.PLVal).length = i.fd.retTy.sizeof := by
    simp [hi_fd, mutexLockSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      LLBCSharp.Ty.sizeof, mutexGuardSpec_sizeof]
  have hlen_v_ret : v_ret_llbc.sizeof = i.fd.retTy.sizeof := by
    rw [hi_fd]
    simp [v_ret_llbc, LLBC.Val.sizeof, mutexLockSigOf, LLBC.FunSig.toSymbolicStub,
      toSymbolicTy, LLBCSharp.Ty.sizeof, mutexGuardSpec_sizeof]
  unfold LLBCSharp.IrisWP.funSpecPost
  simp only [hno_mut_sig, hproj_sig, Bool.false_eq_true, ↓reduceIte]
  iexists v_ret_llbc, hv_ret, [], []
  isplitl []
  · ipureintro
    refine ⟨hlen_vs_ret, rfl, rfl, hlen_v_ret, htm_ret, rfl, ?_⟩
    rw [hi_fd]
    dsimp only [mutexLockSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      LLBCSharp.IrisWP.llbcShrLeaves]
    simp
    exact .nil
  isplitl [Hsl_v HI_v Ho_lk_h Ho_m_h Hmod_own Hmg1 Hrd1 Hpk_own]
  · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
    isplitl []; · ipureintro; exact ⟨rfl, by simp [mutexGuardSpec_sizeof]⟩
    erw [hadt.2 0 τ]
    isplitl []; · ipureintro; simp [mutexGuardSpec_sizeof]
    unfold mutexGuardSemAdtEntry mutexGuardAdtOwn
    iexists x, mgid, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk, a_m, q, v_v, hv, hv, vs_v
    isplitl []; · ipureintro; exact ⟨rfl, rfl, rfl, hlen_v, hplain_v, hsend, hsem, hsync⟩
    iframe Hsl_v Ho_lk_h Ho_m_h Hmod_own Hreg Hmg1 Hrd1 Hpk_own
    iapply (hsem hv v_v vs_v γt_src γt hplain_v) $$ HI_v
  isplitl []
  · dsimp only [List.map, LLBCSharp.IrisWP.rawShrTokBag]; ipureintro; trivial
  isplitl [HΨ]
  · have hwrap := UnsafeAutomation.wrapReturnData_eq_of_noMut (E := SpecE)
        (mutexLockSigOf τ name).toSymbolicStub
        (by simp [mutexLockSigOf, LLBC.FunSig.toSymbolicStub,
          LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows,
          LLBC.AdtSpec.hasMutBorrowsIn, LLBC.TyList.hasMutBorrowsIn, mutexGuardSpec, mutexSpec, hm_any])
        (x, mgid)
    dsimp only [mutexLockSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, toDataVal,
      LLBC.toModelVal, LLBC.AdtSpec.model, LLBC.AdtSpec.name, mutexGuardSpec] at hwrap
    irevert HΨ; erw [hwrap]; dsimp only [LLBC.AdtSpec.name, hv_ret]; iintro HΨ; imodintro; iexact HΨ
  · rw [hi_fd]
    dsimp only [mutex3LockExternOf, ExternFun.ofFnLean]
    have hreg0 : (mutexLockSigOf τ name).toSymbolicStub.regions = [0] := rfl
    rw [hreg0, List.map_singleton, List.zip_cons_cons, List.zip_nil_left]
    iapply BI.BigSepL.bigSepL_singleton.mpr
    dsimp only [mutexLockSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      LLBC.FunSig.emitBack, Bool.not_false]
    have hτ_hb : τ.hasBorrows = Bool.false := by
      simpa [LLBCSharp.toSymbolicTy_hasBorrows] using hnb
    have hgb_τ : LLBCSharp.giveBackDataTyLLBC? [0] τ = none :=
      giveBackDataTyLLBC?_none_of_hasBorrows_false [0] τ hτ_hb
    ihave Hrec_wand :=
      mutex3_lock_proj_recover (γt := γt) hsub (hadt.1 τ) (hadt.2 0 τ)
        (ownAux_g := ownAux_g) (mid := mid_x)
        (u_m := LLBC.Val.adtShr (mutexSpec τ) (.nat mid_x) shrAux_in) (F_m := F_m) $$
        Haddr HrdReg Hreg Hc_lk Hc_m [] Hrem
    · ipureintro; exact ⟨hum, hsend, hsem, hsync⟩
    irevert Hrec_wand; dsimp only [mutexGuardSpec, mutexSpec, mid_x]; iintro Hrec_wand
    unfold LLBCSharp.IrisWP.ConcreteAbsInterpProjG
    rw [hx_shr, ha_llbcs]
    dsimp only [v_ret_llbc, List.zip, List.zipWith, List.flatMap, List.flatten, List.map]
    simp only [toSymbolicTy, LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.llbcMutProjSlotsAt,
      LLBCSharp.IrisWP.adtShrSlotsAt, LLBCSharp.IrisWP.llbcBorrowsOutListAt,
      LLBCSharp.IrisWP.llbcBorrowsOutAt, LLBCSharp.IrisWP.shrTokAt,
      List.zipWith_cons_cons, List.zipWith_nil_left,
      List.map_cons, List.map_nil, List.append, List.append_nil,
      LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows, LLBC.AdtSpec.containsRegion,
      mutexGuardSpec, mutexSpec, giveBackDataTy?, LLBCSharp.combineAdtBackTys,
      LLBCSharp.giveBackDataTyList?, hgb_τ, LLBCSharp.combinePairBackTy,
      Bool.not_false, Bool.true_or, Bool.true_and, Bool.and_true, ↓reduceIte,
      Option.isSome_none, Bool.false_eq_true, beq_self_eq_true, List.elem_cons,
      List.isEmpty_cons, List.filter, List.zip, List.foldl]
    isplit
    · iintro _ ⟨_, Hproj_in⟩
      imod Hrec_wand $$ Hproj_in with Hbag
      imodintro; isplitl [Hbag]; · iexact Hbag
      · unfold LLBCSharp.IrisWP.concreteProjShr; ipureintro; trivial
    · iintro %loanHVs %Φ_panic %Ψ %hlen_lh Hwp_u ⟨_, _, _, Hproj_in⟩
      have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen_lh)
      subst hnil
      irevert Hwp_u
      dsimp only [LLBCSharp.IrisWP.unitBackITree]
      unfold wpMWith
      rw [wpWith_ret]
      iintro Hfupd_Ψ
      imod Hfupd_Ψ with HΨ_u
      imod Hrec_wand $$ Hproj_in with Hbag
      imodintro
      iexists []
      isplitl []; · ipureintro; rfl
      iframe HΨ_u Hbag
      isplitl []; · unfold LLBCSharp.IrisWP.concreteAbsMutOutputs; simp only [List.length, List.take]; ipureintro; trivial
      isplitl []; · unfold LLBCSharp.IrisWP.concreteProjMut; simp only [List.length, List.drop]; ipureintro; trivial
      · unfold LLBCSharp.IrisWP.concreteProjShr; ipureintro; trivial

/-! ### `guard_drop`, `guard_deref_mut`, & `guard_deref` Soundness -/

private theorem singletonGuardMap_delete_eq (mgid : _root_.Iris.GName) :
    _root_.Iris.Std.PartialMap.delete (M := NatMapF) (singletonGuardMap mgid) mgid =
      (_root_.Iris.Std.PartialMap.empty : NatMapF Unit) := by
  apply (_root_.Iris.Std.LawfulPartialMap.equiv_iff_eq (M := NatMapF)).mp
  intro k
  by_cases hk : k = mgid
  · subst hk
    rw [_root_.Iris.Std.LawfulPartialMap.get?_delete_eq (M := NatMapF) rfl,
      singletonGuardMap_get_empty]
  · rw [_root_.Iris.Std.LawfulPartialMap.get?_delete_ne (M := NatMapF) (Ne.symm hk)]
    dsimp only [singletonGuardMap]
    rw [_root_.Iris.Std.LawfulPartialMap.get?_insert_ne (M := NatMapF) (Ne.symm hk)]

private theorem tyMatches_adt_guard_inv {ρ : LLBC.RegionVar} {τ : LLBC.Ty}
    (ht_nr : llbcTyHasNoRegions τ = Bool.true) {v : LLBC.Val} {x : Nat × Nat}
    (h : TyMatchesLLBC (.adt (mutexGuardSpec ρ τ)) v
      (.adt "MutexGuard" (.prod (.nat x.1) (.nat x.2)))) :
    ∃ (ρ' : LLBC.RegionVar) (ownAux : LLBC.ModelVal) (vs : PL.PLVal),
      v = .adt (mutexGuardSpec ρ' τ) (.prod (.nat x.1) (.nat x.2)) ownAux vs ∧
      vs.length = (mutexGuardSpec ρ' τ).sizeof := by
  cases h with
  | plain hnb _ => simp [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows] at hnb
  | adt _ heq _ hlen =>
    obtain ⟨ρ', rfl⟩ := mutexGuardSpec_eq_of_eqUpToRegions ht_nr heq
    exact ⟨ρ', _, _, rfl, hlen⟩

private theorem tyMatches_mutProj_guard_inv {ρ_m ρ : LLBC.RegionVar} {τ : LLBC.Ty}
    (ht_nr : llbcTyHasNoRegions τ = Bool.true) {v : LLBC.Val} {x : Nat × Nat}
    (h : TyMatchesLLBC (.refMut ρ_m (.adt (mutexGuardSpec ρ τ))) v
      (.adt "MutexGuard" (.prod (.nat x.1) (.nat x.2)))) :
    ∃ (ℓ : LLBC.Loan) (ρ' : LLBC.RegionVar) (ownAux : LLBC.ModelVal) (vs : PL.PLVal),
      v = .borrowMut ℓ (.adt (mutexGuardSpec ρ' τ) (.prod (.nat x.1) (.nat x.2)) ownAux vs) ∧
      vs.length = (mutexGuardSpec ρ' τ).sizeof := by
  cases h with
  | plain hnb _ => simp [LLBCSharp.Ty.hasBorrows] at hnb
  | «mut» hnb _ => simp [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows] at hnb
  | mutProj _ _ hsym =>
    cases hsym with
    | adt heq _ hlen _ =>
      obtain ⟨ρ', rfl⟩ := mutexGuardSpec_eq_of_eqUpToRegions ht_nr heq
      exact ⟨_, ρ', _, _, rfl, hlen⟩

private theorem symTyMatchesShr_adt_guard_inv {ρ : LLBC.RegionVar} {τ : LLBC.Ty}
    (ht_nr : llbcTyHasNoRegions τ = Bool.true) {u : LLBC.Val} {x : Nat × Nat}
    (h : LLBCSharp.IrisWP.SymTyMatchesShr (.adt (mutexGuardSpec ρ τ)) u
      (.adt "MutexGuard" (.prod (.nat x.1) (.nat x.2)))) :
    ∃ (ρ' : LLBC.RegionVar) (shrAux : LLBC.ModelVal),
      u = .adtShr (mutexGuardSpec ρ' τ) (.prod (.nat x.1) (.nat x.2)) shrAux := by
  cases h with
  | adt heq _ _ =>
    obtain ⟨ρ', rfl⟩ := mutexGuardSpec_eq_of_eqUpToRegions ht_nr heq
    exact ⟨ρ', _, rfl⟩

private theorem cast_tuple_pair {α : Type} (h : α = (Nat × Nat)) (args : α) :
    args = cast h.symm (cast h args) := by
  subst h; rfl

theorem guardDrop_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hadt : HasMutexGuardAdtEnv (hlc := hlc) (GF := GF) lp.adtEnv)
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (ht_nr : llbcTyHasNoRegions τ = Bool.true := by rfl)
    {name : String} (hfind_sem : lp.fnEnv name = some (guardDropExternOf τ hnb name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasMutexGuardMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (guardDropExternOf τ hnb name) := by
  intro _ hm
  refine externFnBodySound_of_fnLean (ef := guardDropExternOf τ hnb name)
    (fLean := guardDropFnOf τ hnb name) hfind_sem rfl ?_
  intro instGS γt E hsub i hi_fn hi_fd args hl_llbc hl_hvs hargs_eq htm hshr
  letI : LLBC.Iris.LLBCGS hlc GF := instGS
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' := hasMutexGuardMagicSpecs_of_gs_eq (hlc := hlc) (GF := GF) rfl hm
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls; rw [hi_fd] at h
    simpa [guardDropExternOf, ExternFun.ofFnLean, guardDropSigOf, LLBC.FunSig.toSymbolicStub] using h
  obtain ⟨vs_g, hvs_g⟩ := UnsafeAutomation.list_exists_1_of_len_eq hlen_pls
  obtain ⟨v_g, hv_g⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by
    simpa [guardDropExternOf, ExternFun.ofFnLean, guardDropSigOf, LLBC.FunSig.toSymbolicStub] using hl_llbc)
  have hm_any := fun R => llbcTy_hasMutBorrowsIn_false_of_sym hnb R
  have h_tys : (guardDropExternOf τ hnb name).sig.toSymbolicStub.params.map Prod.snd =
      [.adt (mutexGuardSpec 0 τ)] := by
    simp [guardDropSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, mutexGuardSpec]
  let x : Nat × Nat := cast (congrArg LLBCSharp.EraseTuple h_tys) args
  have hargs_cast : args = cast (congrArg LLBCSharp.EraseTuple h_tys).symm x :=
    cast_tuple_pair (congrArg LLBCSharp.EraseTuple h_tys) args
  have hhvs_eq : i.arg_hvs = [.adt "MutexGuard" (.prod (.nat x.1) (.nat x.2))] := by
    rw [hargs_eq, hargs_cast]
    have hx : ∀ (ts : List LLBCSharp.Ty) (hts : ts = [.adt (mutexGuardSpec 0 τ)]) (x' : Nat × Nat),
        LLBCSharp.toDataTuple ts (cast (congrArg LLBCSharp.EraseTuple hts).symm x') =
          [.adt "MutexGuard" (.prod (.nat x'.1) (.nat x'.2))] := by
      intro ts hts x'; subst hts; rfl
    exact hx _ h_tys x
  rw [hv_g, hhvs_eq] at htm hshr
  simp only [guardDropExternOf, ExternFun.ofFnLean, guardDropSigOf, LLBC.FunSig.toSymbolicStub,
    toSymbolicTy, List.map, List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons,
    List.flatMap_nil, List.append_nil] at htm hshr
  cases htm with
  | cons htm₀ _ =>
    obtain ⟨ρ', ownAux_g, vs_g', hv_g_eq, _⟩ := tyMatches_adt_guard_inv ht_nr htm₀
    subst hv_g_eq
    simp only [LLBCSharp.IrisWP.llbcShrLeaves] at hshr
    have hshr_nil : i.shrArgs = [] := LLBCSharp.IrisWP.ShrTokMatch.nil_iff.mp hshr
    letI := (LLBC.Iris.evalTySem (hlc := hlc) (GF := GF) lp.adtEnv τ).timeless_own
    iintro #Hprog #Hall Hargs _ Hwp %calleeEnv %paramBlocks %localBlocks' %retBlock
      %hframe Hret_sz Hret_sl Hblocks
    iclear Hprog Hall
    rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
    obtain ⟨b_g, rfl⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by simpa [hvs_g] using hlen_pb)
    rcases localBlocks' with _ | _ <;> simp [guardDropPLDeclOf] at hlen_lb
    have h_g : calleeEnv "g" = some b_g := by simpa [guardDropPLDeclOf] using henv "g"
    have h_ret : calleeEnv "ret" = some retBlock := by simpa [guardDropPLDeclOf] using henv "ret"
    irevert Hargs
    rw [hvs_g, hv_g]
    dsimp only [List.zip, List.zipWith]
    iintro Hargs
    icases BI.BigSepL.bigSepL_singleton.mp $$ Hargs with ⟨_, Hown_g⟩
    have hadt_g :
        LLBC.Iris.ownVal (GF := GF) γt
            (.adt (mutexGuardSpec ρ' τ) (.prod (.nat x.1) (.nat x.2)) ownAux_g vs_g') vs_g ⊢
          ⌜vs_g = vs_g'⌝ ∗
          mutexGuardAdtOwn τ (LLBC.Iris.evalTySem lp.adtEnv τ) γt
            (.prod (.nat x.1) (.nat x.2)) ownAux_g vs_g' := by
      unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
      erw [hadt.2 ρ' τ]
      dsimp only [mutexGuardSemAdtEntry]
      iintro ⟨⟨%hvs, _⟩, ⟨_, Hadt⟩⟩
      isplitl []; · ipureintro; exact hvs
      · iexact Hadt
    icases hadt_g $$ Hown_g with ⟨%hvs_eq, Hadt⟩
    subst hvs_eq
    irevert Hadt
    unfold mutexGuardAdtOwn
    iintro ⟨%mid, %mgid, %γ_rd, %γ_pk, %γ_sh_lk, %γ_m, %cid_lk, %a_m, %q_m,
      %v_v, %hv_orig, %hv_cur, %vs_v,
      ⟨%hmv, %haux, %hvs_m, %hlen_v, %hplain_v, %hsend_T, %hsem_T, %hsync_T⟩,
      Hsl_v, HI_v, Ho_lk_h, Ho_m_h, Hmod_g, #Hreg, Hmg_g, Hrd_g, Hpk_g⟩
    injection hmv with hm1 hm2
    injection hm1 with hmid_eq; injection hm2 with hmgid_eq
    subst hmid_eq hmgid_eq hvs_m haux
    irevert Hblocks
    simp only [List.cons_append, List.nil_append]
    rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
    iintro ⟨Hbg_sz, Hbg_sl, _⟩
    iapply LLBC.Iris.fupd_lwp
    irevert Hwp
    have hwp_rw : guardDropFnOf τ hnb name args =
        guardDropFnOf τ hnb name (cast (congrArg LLBCSharp.EraseTuple h_tys).symm x) := by
      rw [hargs_cast]; rfl
    rw [hwp_rw]
    erw [cast_eq]
    dsimp only [guardDropFnOf]
    have hret_eq : Unit =
        LLBCSharp.EraseReturn (E := SpecE) (guardDropSigOf τ name).toSymbolicStub := by
      simp [LLBCSharp.EraseReturn, guardDropSigOf, LLBC.FunSig.toSymbolicStub,
        LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows,
        LLBC.AdtSpec.hasMutBorrowsIn, LLBC.TyList.hasMutBorrowsIn, mutexGuardSpec, hm_any]
    erw [wpWith_cast_ret _ hret_eq]
    dsimp only [guardDropCore]
    rw [wpWith_bind_eq]
    iintro Hwp
    imod (wpWith_mutexguard_unpack hm'
        (SpecCall.mk "mutexguard" "drop" [.adt "MutexGuard" (.prod (.nat x.1) (.nat x.2))]
          (some (1, .bot τ)) (.data (eraseTyData (toSymbolicTy τ))))
        rfl
        { Idx := DataVal,
          Pre := fun hv =>
            iprop(mutexGuardModel x.2 (1 : _root_.Iris.Qp).half hv ∗ mutexGuardCinvTok τ x.1 x.2),
          Post := fun hv r => iprop(⌜toDataValD (eraseTyData (toSymbolicTy τ)) r = hv⌝) }
        (by simp [mutexGuardMagicSpec]; rfl))
        $$ Hwp with ⟨%hv_spec, ⟨Hmg_cli, Htok⟩, Hpost_drop⟩
    icases mutexGuardModel_agree $$ Hmg_g Hmg_cli with %heq_hv
    subst heq_hv
    icases mutexGuardCinvTok_agree $$ Htok Hreg with
      ⟨#HrdReg, Hrd_cli, #Hc_lk, #Hc_m⟩
    have hplain_sym : OwnPlainValTy (toSymbolicTy τ) v_v hv_cur := by
      apply OwnPlainValTy.to_llbc.mpr; simpa [toLLBCTy_toSymbolicTy] using hplain_v
    obtain ⟨z_cur, hz_cur⟩ := exists_of_dataValHasTy hplain_sym.valHasType
    ispecialize Hpost_drop $$ %z_cur []
    · ipureintro; exact hz_cur
    imod Hpost_drop with Hwp_exit
    have hv_z : toDataVal (toSymbolicTy τ) (dataToEraseTy (toSymbolicTy τ) z_cur) = hv_cur := by
      rw [toDataVal_dataToEraseTy]; exact hz_cur
    irevert Hwp_exit; rw [hv_z]; iintro Hwp_exit
    imod (wpWith_mutex3_lock_unpack hm'
        (SpecCall.mk "mutex3" "lock_exit" [.adt "Mutex" (.nat x.1), hv_cur]
          (some (1, .bot τ)) (.data .unit))
        rfl (Or.inr rfl) _ rfl) $$ Hwp_exit with Hexit_choice
    imodintro
    iapply LLBC.Iris.lwp_of_wp
    iapply _root_.Iris.wp_fupd
    dsimp only [guardDropExternOf, ExternFun.ofFnLean, guardDropPLDeclOf, List.replicate]
    icases (PL.Iris.pointsToSlice_singleton ⟨b_g, 0⟩ (.own 1) (.ptr a_m)).mp $$ Hbg_sl with Hbg_c
    icases (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) .bot).mp $$ Hret_sl with Hret_c
    iapply (wp_callWrap_bind (lbs := [b_g]) (retBlock := retBlock) (retSz := 1))
    dsimp only [PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval, PL.Iris.toRuntimeOperand,
      PL.Iris.toRuntimePlace]
    rw [h_g, h_ret]
    dsimp only
    iapply PL.Iris.wp_seq
    have hstore_eq :
        ((PL.Iris.Expr.val (PL.Iris.RtVal.val [.ptr ⟨b_g, 0⟩])).load 1).atomicStore
            (.val (.val [.lit (.int 0)])) =
          (PL.Iris.EctxItem.atomicStorePtrCtx (.val (.val [.lit (.int 0)]))).fillItem
            ((PL.Iris.Expr.val (PL.Iris.RtVal.val [.ptr ⟨b_g, 0⟩])).load 1) := rfl
    rw [hstore_eq]
    iapply (PL.Iris.wp_bind_fillItem (.atomicStorePtrCtx (.val (.val [.lit (.int 0)]))))
    iapply (PL.Iris.wp_load_cell (addr := ⟨b_g, 0⟩) (dq := .own 1) (c := .ptr a_m)) $$ Hbg_c
    iintro !> Hbg_c
    dsimp only [PL.Iris.EctxItem.fillItem]
    let Φ_exit : PL.Iris.RtVal → IProp GF := fun w => iprop(
      ⌜w = .val [.lit .unit]⌝ ∗
      _root_.Iris.CancelableInvariant.own γ_sh_lk q_m ∗
      _root_.Iris.CancelableInvariant.own γ_m q_m ∗
      i.Ψ_itree (LLBCSharp.wrapReturnData (guardDropSigOf τ name).toSymbolicStub
        (cast (by simp [LLBCSharp.EraseReturn, guardDropSigOf, LLBC.FunSig.toSymbolicStub,
          LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows,
          LLBC.AdtSpec.hasMutBorrowsIn, LLBC.TyList.hasMutBorrowsIn, mutexGuardSpec, hm_any]) ())))
    iapply (_root_.Iris.wp_wand_r (Φ := Φ_exit))
    isplitr [Hbg_sz Hbg_c Hret_sz Hret_c]
    · iapply (_root_.Iris.wp_atomic (E1 := E)
        (E2 := (E \ ↑((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ x.1)) \ ↑(LLBC.Iris.pcellN .@ cid_lk)))
      imod (mutex3_cinvs_lk_acc (τ := τ) (I_T := LLBC.Iris.evalTySem lp.adtEnv τ) hsub) $$
          Hc_lk Ho_lk_h Hc_m Ho_m_h with ⟨%lk_val, Ho_m_h, Hcell_lk, Hbody, Hclose_lk⟩
      by_cases hlk : lk_val = 0
      · subst hlk
        simp only [↓reduceIte]
        icases Hbody with ⟨%_, %_, %_, %_, %_, -, -, -, -, -, -, Hpk_u⟩
        iexfalso
        iapply (mutexPark_gt_one_false (by
          have : (1 : _root_.Iris.Qp).val = 1 := rfl
          have : ((1 : _root_.Iris.Qp).half).val = 1 / 2 := _root_.Iris.Qp.val_half 1
          grind)) $$ Hpk_u Hpk_g
      · simp only [hlk, ↓reduceIte]
        icases Hbody with ⟨%hlk1, (Hlk | Hleak)⟩
        · subst hlk1
          icases Hlk with ⟨%mgid_lk, %hv_orig_lk, %q_lk, Hmod_lk, Hlf_lk, Hrd_map, Hpk_lk, Ho_lk_lk, Ho_m_lk⟩
          icases _root_.Iris.ghost_map_lookup $$ Hrd_map Hrd_g with %hlook
          have hmg_eq : x.2 = mgid_lk := singletonGuardMap_get_some hlook
          subst hmg_eq
          icases mutex3Model_agree $$ Hmod_lk Hmod_g with %heq_m
          injection heq_m with heq_hv _
          subst heq_hv
          imod (mutex3Model_update (by rw [_root_.Iris.Qp.half_add_half]) (hv_cur, 0)) $$
            Hmod_lk Hmod_g with ⟨Hmod_u1, Hmod_u2⟩
          icases mutexPark_agree $$ Hpk_g Hpk_lk with %hq_pk
          imod (mutexPark_unpark (q_idle := 1)) $$ Hpk_g Hpk_lk with Hpk_full
          have hfrac := (_root_.Iris.ghost_map_elem_fractional (GF := GF) (H := NatMapF)
            γ_rd x.2 ()).fractional (1 : _root_.Iris.Qp).half (1 : _root_.Iris.Qp).half
          rw [_root_.Iris.Qp.half_add_half] at hfrac
          ihave Hrd_full : (γ_rd ↪◯MAP[x.2] ()) $$ [Hrd_g Hrd_cli]
          · iapply hfrac.mpr; iframe Hrd_g Hrd_cli
          imod (_root_.Iris.ghost_map_delete x.2 ()) $$ Hrd_map Hrd_full with Hrd_empty
          irevert Hrd_empty; rw [singletonGuardMap_delete_eq x.2]; iintro Hrd_empty
          icases Hexit_choice with (Hau_exit | Hsc_exit)
          · rw [mutex3LockAtomicSpec_exit]
            have hsub_sync : E \ ↑LLBC.Iris.syncN ⊆
                (E \ ↑((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ x.1)) \ ↑(LLBC.Iris.pcellN .@ cid_lk) := by
              intro z hz
              rcases _root_.Iris.Std.LawfulSet.mem_diff.mp hz with ⟨hzE, hzS⟩
              refine _root_.Iris.Std.LawfulSet.mem_diff.mpr ⟨_root_.Iris.Std.LawfulSet.mem_diff.mpr ⟨hzE, ?_⟩, ?_⟩
              · intro hzm; exact hzS (libSyncN_sub_syncN_idx 0 x.1 z hzm)
              · intro hzp; exact hzS (LLBC.Iris.pcellN_cid_sub_syncN cid_lk z hzp)
            iapply (_root_.Iris.wp_atomic
              (E1 := (E \ ↑((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ x.1)) \ ↑(LLBC.Iris.pcellN .@ cid_lk))
              (E2 := ∅))
            imodintro
            imod fupd_mask_subseteq hsub_sync with Hback_sync
            imod Hau_exit with ⟨%_, ⟨%hdt_cur, Hlf_cli⟩, Hclose_exit⟩
            imod (mutex3LockFlag_update (by rw [_root_.Iris.Qp.half_add_half]) false) $$
              Hlf_lk Hlf_cli with ⟨Hlf_u1, Hlf_u2⟩
            imodintro
            iapply (PL.Iris.wp_atomic_store (addr := a_m) (old_c := .lit (.int 1)) (c := .lit (.int 0)))
              $$ Hcell_lk
            iintro !> Hcell_lk'
            imod Hclose_exit $$ %() [Hmod_u2 Hlf_u2] with Hfupd_Ψ
            · dsimp only; iframe Hmod_u2 Hlf_u2
            imod Hback_sync
            imodintro
            imod Hclose_lk $$ %0 Hcell_lk' [Hsl_v HI_v Hmod_u1 Hlf_u1 Hrd_empty Hpk_full] with Ho_lk_h'
            · simp only [↓reduceIte]
              iexists v_v, hv_cur, γt, vs_v, 1
              isplitl []; · ipureintro; exact ⟨hlen_v, hplain_v⟩
              iframe Hsl_v HI_v Hmod_u1 Hlf_u1 Hrd_empty Hpk_full
            imod Hfupd_Ψ with HΨ
            irevert Ho_lk_lk Ho_m_lk; rw [← hq_pk]; iintro Ho_lk_lk Ho_m_lk
            icombine_half Ho_lk_h' Ho_lk_lk as Ho_lk_full
            icombine_half Ho_m_h Ho_m_lk as Ho_m_full
            imodintro
            dsimp only [Φ_exit]
            isplitl []; · ipureintro; rfl
            iframe Ho_lk_full Ho_m_full HΨ
          · icases Hsc_exit with ⟨%idx, ⟨%_, #Hcu, Hou, HP_new⟩, Hpost_sc⟩
            have hsub_u := userAmgN_sub_diff_mutex3 hsub x.1 cid_lk
            haveI := scopeMutexBody3_timeless x.1 idx.P idx.L_inv idx.hp_tl idx.hl_tl
            imod (_root_.Iris.CancelableInvariant.acc hsub_u) $$ Hcu Hou with ⟨>Hbody_u, Hou', Hclose_u⟩
            iunfold scopeMutexBody3 at Hbody_u
            icases Hbody_u with (Hleft | Hright)
            · icases Hleft with ⟨%hv_u, Hlf_u, _⟩
              icases mutex3LockFlag_agree $$ Hlf_lk Hlf_u with %habs
              cases habs
            · icases Hright with ⟨Hlf_u, HL_old⟩
              imod (mutex3LockFlag_update (by rw [_root_.Iris.Qp.half_add_half]) false) $$
                Hlf_lk Hlf_u with ⟨Hlf_u1, Hlf_u2⟩
              imod Hclose_u $$ [Hlf_u2 Hmod_u2 HP_new] with -
              · inext
                unfold scopeMutexBody3
                ileft
                iexists hv_cur
                iframe Hlf_u2 Hmod_u2 HP_new
              imodintro
              iapply (PL.Iris.wp_atomic_store (addr := a_m) (old_c := .lit (.int 1)) (c := .lit (.int 0)))
                $$ Hcell_lk
              iintro !> Hcell_lk'
              imod Hclose_lk $$ %0 Hcell_lk' [Hsl_v HI_v Hmod_u1 Hlf_u1 Hrd_empty Hpk_full] with Ho_lk_h'
              · simp only [↓reduceIte]
                iexists v_v, hv_cur, γt, vs_v, 1
                isplitl []; · ipureintro; exact ⟨hlen_v, hplain_v⟩
                iframe Hsl_v HI_v Hmod_u1 Hlf_u1 Hrd_empty Hpk_full
              imod Hpost_sc $$ %() [Hou' HL_old] with HΨ
              · iframe Hou' HL_old
              irevert Ho_lk_lk Ho_m_lk; rw [← hq_pk]; iintro Ho_lk_lk Ho_m_lk
              icombine_half Ho_lk_h' Ho_lk_lk as Ho_lk_full
              icombine_half Ho_m_h Ho_m_lk as Ho_m_full
              imodintro
              dsimp only [Φ_exit]
              isplitl []; · ipureintro; rfl
              iframe Ho_lk_full Ho_m_full HΨ
        · icases Hleak with ⟨%_, %_, %_, %_, %_, %_, -, -, -, -, -, -, -, Hpk_l⟩
          iexfalso
          iapply (mutexPark_gt_one_false (by
            have : (1 : _root_.Iris.Qp).val = 1 := rfl
            have : ((1 : _root_.Iris.Qp).half).val = 1 / 2 := _root_.Iris.Qp.val_half 1
            grind)) $$ Hpk_l Hpk_g
    · iintro %w ⟨%hw, Ho_lk_full, Ho_m_full, HΨ⟩
      subst hw
      dsimp only
      pl_steps
      iintro !>
      have hno_mut_sig : i.fd.hasMutSignature = Bool.false := by
        simp [hi_fd, guardDropSigOf, LLBC.FunSig.toSymbolicStub,
          LLBCSharp.FunDecl.hasMutSignature, toSymbolicTy, LLBCSharp.Ty.hasMutBorrows,
          LLBC.AdtSpec.hasMutBorrowsIn, LLBC.TyList.hasMutBorrowsIn, mutexGuardSpec, hm_any]
      have hproj_sig : i.fd.hasProjSig = Bool.true := by
        rw [hi_fd]
        simp [guardDropSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasProjSig,
          LLBCSharp.Ty.hasProjTy, toSymbolicTy, mutexGuardSpec, LLBC.AdtSpec.hasBorrows]
      have htm_ret : TyMatchesLLBC i.fd.retTy (.lit .unit) (.lit .unit) := by
        rw [hi_fd]; exact .plain rfl (.unit)
      unfold LLBCSharp.IrisWP.funSpecPost
      simp only [hno_mut_sig, hproj_sig, Bool.false_eq_true, ↓reduceIte]
      iexists (.lit .unit), (.lit .unit), [], []
      isplitl []
      · ipureintro
        refine ⟨by rw [hi_fd]; rfl, rfl, rfl, by rw [hi_fd]; rfl, htm_ret, rfl, ?_⟩
        rw [hi_fd]; exact .nil
      isplitl []
      · simp [LLBC.Iris.ownVal, LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
        ipureintro; trivial
      isplitl []
      · dsimp only [List.map, LLBCSharp.IrisWP.rawShrTokBag]; ipureintro; trivial
      isplitl [HΨ]
      · have hwrap := UnsafeAutomation.wrapReturnData_eq_of_noMut (E := SpecE)
            (guardDropSigOf τ name).toSymbolicStub
            (by simp [guardDropSigOf, LLBC.FunSig.toSymbolicStub,
              LLBCSharp.FunDecl.hasMutSignature, toSymbolicTy, LLBCSharp.Ty.hasMutBorrows,
              LLBC.AdtSpec.hasMutBorrowsIn, LLBC.TyList.hasMutBorrowsIn, mutexGuardSpec, hm_any])
            ()
        dsimp only [guardDropSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, toDataVal] at hwrap
        irevert HΨ; erw [hwrap]; iintro $
      · rw [hi_fd]
        dsimp only [guardDropExternOf, ExternFun.ofFnLean]
        have hreg0 : (guardDropSigOf τ name).toSymbolicStub.regions = [0] := rfl
        rw [hreg0, List.map_singleton, List.zip_cons_cons, List.zip_nil_left]
        iapply BI.BigSepL.bigSepL_singleton.mpr
        dsimp only [guardDropSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          LLBC.FunSig.emitBack, Bool.not_false]
        have heq_s_g : LLBC.AdtSpec.EqUpToRegions (mutexGuardSpec ρ' τ) (mutexGuardSpec 0 τ) :=
          .mk (by rfl) (.cons (.refl τ) .nil)
        ihave Hproj_dropped :
            LLBCSharp.IrisWP.concreteProjShr γt 0
              [(LLBCSharp.Ty.adt (mutexGuardSpec 0 τ),
                LLBC.Val.adt (mutexGuardSpec ρ' τ) (.prod (.nat x.1) (.nat x.2))
                  (.prod (.nat γ_rd) (.prod (.nat γ_pk) (.prod (.nat γ_sh_lk) (.prod (.nat γ_m) (.nat cid_lk)))))
                  [.ptr a_m])]
            $$ [Ho_lk_full Ho_m_full]
        · unfold LLBCSharp.IrisWP.concreteProjShr LLBCSharp.IrisWP.ProjResShr
          rw [LLBCSharp.IrisWP.ProjResShrCore_adt]
          rw [show LLBCSharp.IrisWP.adtShrBackIdxs [0] (mutexGuardSpec 0 τ) = [0] from rfl]
          dsimp only [LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.regionBackModels]
          simp only [List.isEmpty_cons, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          isplitl [Ho_lk_full Ho_m_full]
          · isplitl []
            · ipureintro; exact heq_s_g
            · unfold LLBCSharp.IrisWP.adtProjListShr
              rw [show LLBCSharp.IrisWP.adtShrBackIdxs [0] (mutexGuardSpec 0 τ) = [0] from rfl]
              iapply BI.BigSepL.bigSepL_singleton.mpr
              erw [hadt.2 ρ' τ]
              dsimp only [mutexGuardSemAdtEntry]
              unfold mutexGuardAdtProj
              simp only [beq_self_eq_true, ↓reduceIte]
              ileft
              iexists x.1, x.2, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk, a_m, q_m
              isplitl []; · ipureintro; simp
              iframe Hreg Ho_lk_full Ho_m_full
          · unfold LLBCSharp.IrisWP.concreteProjShr; ipureintro; trivial
        have hτ_hb : τ.hasBorrows = Bool.false := by
          simpa [LLBCSharp.toSymbolicTy_hasBorrows] using hnb
        have hgb_τ : LLBCSharp.giveBackDataTyLLBC? [0] τ = none :=
          giveBackDataTyLLBC?_none_of_hasBorrows_false [0] τ hτ_hb
        unfold LLBCSharp.IrisWP.ConcreteAbsInterpProjG
        rw [hv_g, hshr_nil]
        dsimp only [List.zip, List.zipWith, List.flatMap, List.flatten, List.map]
        simp only [toSymbolicTy, LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.llbcMutProjSlotsAt,
          LLBCSharp.IrisWP.adtShrSlotsAt, LLBCSharp.IrisWP.llbcBorrowsOutListAt,
          LLBCSharp.IrisWP.llbcBorrowsOutAt, LLBCSharp.IrisWP.shrTokAt,
          List.zipWith_cons_cons, List.zipWith_nil_left,
          List.map_nil, List.append, List.append_nil,
          LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows, LLBC.AdtSpec.containsRegion,
          mutexGuardSpec, giveBackDataTy?, LLBCSharp.combineAdtBackTys,
          LLBCSharp.giveBackDataTyList?, hgb_τ, LLBCSharp.combinePairBackTy,
          Bool.not_false, Bool.true_or, Bool.true_and, Bool.and_true, ↓reduceIte,
          Option.isSome_none, Bool.false_eq_true,
          beq_self_eq_true, List.elem_cons, List.isEmpty_cons, List.filter, List.zip, List.foldl]
        isplit
        · iintro _ _
          imodintro
          isplitl []; · unfold LLBCSharp.IrisWP.rawShrTokBag; ipureintro; trivial
          · iexact Hproj_dropped
        · iintro %loanHVs %Φ_panic %Ψ %hlen_lh Hwp_u _
          have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen_lh)
          subst hnil
          irevert Hwp_u
          dsimp only [LLBCSharp.IrisWP.unitBackITree]
          unfold wpMWith
          rw [wpWith_ret]
          iintro Hfupd_Ψ
          imod Hfupd_Ψ with HΨ_u
          imodintro
          iexists []
          isplitl []; · ipureintro; rfl
          iframe HΨ_u Hproj_dropped
          isplitl []; · unfold LLBCSharp.IrisWP.concreteAbsMutOutputs; simp only [List.length, List.take]; ipureintro; trivial
          isplitl []; · unfold LLBCSharp.IrisWP.concreteProjMut; simp only [List.length, List.drop]; ipureintro; trivial
          · unfold LLBCSharp.IrisWP.rawShrTokBag; ipureintro; trivial

private theorem eraseReturn_twoRegions {E : LeanDev.ITree.Effect} {fd : LLBCSharp.FunDecl}
    {ρ₀ ρ₁ : LLBC.RegionVar} (hm : fd.hasMutSignature = Bool.true) (hr : fd.regions = [ρ₀, ρ₁])
    {in₀ out₀ in₁ out₁ : List LLBCSharp.DataTy}
    (hin₀ : fd.retTy.mutBorrowDataTysAt ρ₀ = in₀) (hout₀ : fd.backOutDataTysAt ρ₀ = out₀)
    (hin₁ : fd.retTy.mutBorrowDataTysAt ρ₁ = in₁) (hout₁ : fd.backOutDataTysAt ρ₁ = out₁) :
    LLBCSharp.EraseReturn E fd =
      (LLBCSharp.eraseTy fd.retTy ×
        LLBCSharp.EraseBackClosure E in₀ out₀ ×
        LLBCSharp.EraseBackClosure E in₁ out₁) := by
  simp [LLBCSharp.EraseReturn, hm, hr, LLBCSharp.EraseBackTuple, hin₀, hout₀, hin₁, hout₁]

private theorem prod_heq_fst_snd_mg {A B A' B' : Type} (hA : A = A') (hB : B = B')
    {p : A × B} {q : A' × B'} (h : HEq p q) : HEq p.1 q.1 ∧ HEq p.2 q.2 := by
  subst hA hB; cases eq_of_heq h; exact ⟨HEq.rfl, HEq.rfl⟩

private theorem wrapBackTuple_pair_aux {E : LeanDev.ITree.Effect}
    (fd : LLBCSharp.FunDecl) {ρ₀ ρ₁ : LLBC.RegionVar}
    (hr : fd.regions = [ρ₀, ρ₁]) (b : LLBCSharp.EraseBackTuple E fd fd.regions)
    (b₀ : LLBCSharp.EraseBackClosure E (fd.retTy.mutBorrowDataTysAt ρ₀) (fd.backOutDataTysAt ρ₀))
    (b₁ : LLBCSharp.EraseBackClosure E (fd.retTy.mutBorrowDataTysAt ρ₁) (fd.backOutDataTysAt ρ₁))
    (hb : HEq b (b₀, b₁)) :
    LLBCSharp.wrapBackTuple fd fd.regions b =
      [LLBCSharp.wrapBackClosure _ _ b₀, LLBCSharp.wrapBackClosure _ _ b₁] := by
  revert b hb; rw [hr]; intro b hb; cases hb; rfl

private theorem wrapReturnData_mut_pair_eq {E : LeanDev.ITree.Effect} (fd : LLBCSharp.FunDecl)
    {ρ₀ ρ₁ : LLBC.RegionVar} (hm : fd.hasMutSignature = Bool.true) (hr : fd.regions = [ρ₀, ρ₁])
    {in₀ out₀ in₁ out₁ : List LLBCSharp.DataTy}
    (hin₀ : fd.retTy.mutBorrowDataTysAt ρ₀ = in₀) (hout₀ : fd.backOutDataTysAt ρ₀ = out₀)
    (hin₁ : fd.retTy.mutBorrowDataTysAt ρ₁ = in₁) (hout₁ : fd.backOutDataTysAt ρ₁ = out₁)
    (x : LLBCSharp.eraseTy fd.retTy)
    (b₀ : LLBCSharp.EraseBackClosure E in₀ out₀)
    (b₁ : LLBCSharp.EraseBackClosure E in₁ out₁) :
    LLBCSharp.wrapReturnData (E := E) fd
      (cast (eraseReturn_twoRegions (E := E) hm hr hin₀ hout₀ hin₁ hout₁).symm (x, b₀, b₁)) =
      (LLBCSharp.toDataVal fd.retTy x,
        [LLBCSharp.wrapBackClosure in₀ out₀ b₀, LLBCSharp.wrapBackClosure in₁ out₁ b₁]) := by
  subst hin₀; subst hout₀; subst hin₁; subst hout₁
  have hcond : (fd.hasMutSignature && !fd.regions.isEmpty) = Bool.true := by simp [hm, hr]
  unfold LLBCSharp.wrapReturnData
  simp only [hcond, ↓reduceDIte]
  have hpair :
      cast (show LLBCSharp.EraseReturn E fd =
          (LLBCSharp.eraseTy fd.retTy × LLBCSharp.EraseBackTuple E fd fd.regions) from
          by simp [LLBCSharp.EraseReturn, hcond])
        (cast (eraseReturn_twoRegions (E := E) hm hr rfl rfl rfl rfl).symm (x, b₀, b₁)) ≍
          (x, b₀, b₁) :=
    (cast_heq _ _).trans (cast_heq _ _)
  have hfst :
      (cast (show LLBCSharp.EraseReturn E fd =
          (LLBCSharp.eraseTy fd.retTy × LLBCSharp.EraseBackTuple E fd fd.regions) from
          by simp [LLBCSharp.EraseReturn, hcond])
        (cast (eraseReturn_twoRegions (E := E) hm hr rfl rfl rfl rfl).symm (x, b₀, b₁))).1 = x :=
    eq_of_heq (prod_heq_fst_snd_mg rfl (by rw [hr]) hpair).1
  have hsnd :
      HEq
        (cast (show LLBCSharp.EraseReturn E fd =
            (LLBCSharp.eraseTy fd.retTy × LLBCSharp.EraseBackTuple E fd fd.regions) from
            by simp [LLBCSharp.EraseReturn, hcond])
          (cast (eraseReturn_twoRegions (E := E) hm hr rfl rfl rfl rfl).symm (x, b₀, b₁))).2 (b₀, b₁) :=
    (prod_heq_fst_snd_mg rfl (by rw [hr]) hpair).2
  rw [hfst]
  congr 1
  exact wrapBackTuple_pair_aux fd hr _ b₀ b₁ hsnd

private theorem eraseBackRegionNested_twoRegions_guard (τ : LLBC.Ty)
    (_hnb : (toSymbolicTy τ).hasBorrows = Bool.false) (name : String) :
    let fd := (guardDerefMutSigOf τ name).toSymbolicStub
    LLBCSharp.EraseReturnNested SpecE fd =
      (LLBCSharp.eraseTy fd.retTy × LLBCSharp.EraseBackTupleNested SpecE fd fd.regions) := by
  intro fd
  have hcond : (fd.hasMutSignature && !fd.regions.isEmpty) = Bool.true := by
    simp [fd, guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
      toSymbolicTy, LLBCSharp.Ty.hasMutBorrows]
  simp [LLBCSharp.EraseReturnNested, hcond]

private theorem wrapReturnDataNested_guardDerefMut_eq (τ : LLBC.Ty)
    (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (ht_hb : τ.hasBorrows = Bool.false)
    (ht_cr : ∀ ρ, τ.containsRegion ρ = Bool.false)
    (name : String)
    (x : LLBCSharp.eraseTy (toSymbolicTy τ))
    (b₁ : EraseBackClosure SpecE [eraseTyData (toSymbolicTy τ)] [.adt "MutexGuard" (.prod .nat .nat)])
    (bp bm : EraseBackClosure SpecE [] []) :
    LLBCSharp.wrapReturnDataNested (guardDerefMutSigOf τ name).toSymbolicStub
      (cast (congrArg (fun T => T) (eraseReturnNested_guardDerefMut τ hnb ht_hb ht_cr name).symm)
        (x, (b₁, (bp, bm)))) =
      (LLBCSharp.toDataVal (toSymbolicTy τ) x,
        [LLBCSharp.wrapBackClosure [eraseTyData (toSymbolicTy τ)] [.adt "MutexGuard" (.prod .nat .nat)] b₁,
         LLBCSharp.wrapBackClosure [] [] bp,
         LLBCSharp.wrapBackClosure [] [] bm]) := by
  obtain ⟨hc, hn1, _⟩ := hasBorrows_false_sym_helpers hnb
  have hadt_hb := mutexGuardSpec_hasBorrows 0 τ
  have hadt_fm := mutexGuardSpec_flatMut 0 ht_hb
  have hadt_cr0 := mutexGuardSpec_containsRegion_self 0 τ
  have hgb0 := giveBackDataTy?_mutexGuard [0] 0 ht_hb
  have hmg_name : (mutexGuardSpec 0 τ).name = "MutexGuard" := rfl
  have hmg_model : (mutexGuardSpec 0 τ).model = .prod .nat .nat := rfl
  have hni := nestedInnerRegionsOf_guardDerefMut τ hnb ht_hb ht_cr name
  have hin1 : isNestedInnerRegion (guardDerefMutSigOf τ name).toSymbolicStub.params
      (guardDerefMutSigOf τ name).toSymbolicStub.retTy 1 = Bool.false := by
    simpa using isNestedInnerRegion_guardDerefMut τ hnb ht_hb ht_cr name 1
  have hin0 : isNestedInnerRegion (guardDerefMutSigOf τ name).toSymbolicStub.params
      (guardDerefMutSigOf τ name).toSymbolicStub.retTy 0 = Bool.true := by
    simpa using isNestedInnerRegion_guardDerefMut τ hnb ht_hb ht_cr name 0
  have hcond : ((guardDerefMutSigOf τ name).toSymbolicStub.hasMutSignature &&
      !(guardDerefMutSigOf τ name).toSymbolicStub.regions.isEmpty) = Bool.true := by
    simp [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
      toSymbolicTy, LLBCSharp.Ty.hasMutBorrows]
  dsimp only [LLBCSharp.wrapReturnDataNested]
  simp only [hcond, ↓reduceDIte]
  have h_in1 : (guardDerefMutSigOf τ name).toSymbolicStub.retTy.mutBorrowDataTysAt 1 =
      [eraseTyData (toSymbolicTy τ)] := by
    simp [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      LLBCSharp.Ty.mutBorrowDataTysAt, LLBCSharp.Ty.directMutDataTysAt,
      LLBCSharp.Ty.projMutDataTysAt]
  have h_out1 : (guardDerefMutSigOf τ name).toSymbolicStub.outerBackOutDataTysAt 1 =
      [.adt "MutexGuard" (.prod .nat .nat)] := by
    have ho0 : LLBCSharp.outerRegionsOfInnerTys
        ((guardDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
        (guardDerefMutSigOf τ name).toSymbolicStub.retTy 0 = [1] :=
      outerRegionsOfInner_guardDerefMut τ hnb ht_hb ht_cr name 0
    dsimp only [LLBCSharp.FunDecl.outerBackOutDataTysAt, LLBCSharp.FunDecl.backOutDataTysAt,
      LLBCSharp.FunDecl.outerChildDataTysAt]
    rw [show LLBCSharp.nestedInnerRegionsOf
        (guardDerefMutSigOf τ name).toSymbolicStub.regions
        ((guardDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
        (guardDerefMutSigOf τ name).toSymbolicStub.retTy = [0] from hni]
    simp [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      LLBCSharp.Ty.directMutDataTysAt, LLBCSharp.Ty.projMutDataTysAt,
      LLBCSharp.Ty.nestedMutInnerDataTysForOuter, hnb,
      LLBCSharp.eraseTyData, hmg_name, hmg_model]
  have h_pin0 : (guardDerefMutSigOf τ name).toSymbolicStub.pipeInDataTysAt 0 = [] := by
    simp only [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      LLBCSharp.FunDecl.pipeInDataTysAt, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil,
      LLBCSharp.Ty.nestedMutInnerDataTysAt, hgb0, hnb,
      Option.toList, ite_self, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have h_pout0 : (guardDerefMutSigOf τ name).toSymbolicStub.pipeOutDataTysAt 0 = [] := by
    have hm_ret : LLBCSharp.Ty.nestedMutInnerDataTysAt 0 (LLBCSharp.Ty.refMut 1 (toSymbolicTy τ)) = [] := by
      simp [LLBCSharp.Ty.nestedMutInnerDataTysAt, hnb]
    simp [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      LLBCSharp.FunDecl.pipeOutDataTysAt, LLBCSharp.FunDecl.remSlotTysFor,
      LLBCSharp.lookupErasedSlotTys, hm_ret]
  have h_min0 : (guardDerefMutSigOf τ name).toSymbolicStub.mainInDataTysAt 0 = [] := by
    have hm_ret : LLBCSharp.Ty.nestedMutInnerDataTysAt 0 (LLBCSharp.Ty.refMut 1 (toSymbolicTy τ)) = [] := by
      simp [LLBCSharp.Ty.nestedMutInnerDataTysAt, hnb]
    simp [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      LLBCSharp.FunDecl.mainInDataTysAt, LLBCSharp.FunDecl.remSlotTysFor,
      LLBCSharp.lookupErasedSlotTys,
      LLBCSharp.Ty.mutBorrowDataTysAt, LLBCSharp.Ty.directMutDataTysAt,
      LLBCSharp.Ty.projMutDataTysAt, hm_ret]
  have h_mout0 : (guardDerefMutSigOf τ name).toSymbolicStub.mainOutDataTysAt 0 = [] := by
    simp [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      LLBCSharp.FunDecl.mainOutDataTysAt, LLBCSharp.FunDecl.backOutDataTysAt,
      LLBCSharp.Ty.directMutDataTysAt, LLBCSharp.Ty.projMutDataTysAt,
      LLBCSharp.Ty.nestedMutInnerDataTysAt, hgb0]
  have hr : (guardDerefMutSigOf τ name).toSymbolicStub.regions = [1, 0] := rfl
  let fd := (guardDerefMutSigOf τ name).toSymbolicStub
  have hbt : LLBCSharp.EraseBackTupleNested SpecE fd fd.regions =
      (LLBCSharp.EraseBackClosure SpecE [eraseTyData (toSymbolicTy τ)] [.adt "MutexGuard" (.prod .nat .nat)] ×
       (LLBCSharp.EraseBackClosure SpecE [] [] × LLBCSharp.EraseBackClosure SpecE [] [])) := by
    dsimp only [fd]
    rw [hr]
    simp only [LLBCSharp.EraseBackTupleNested, LLBCSharp.EraseBackRegionNested,
      hin1, hin0, Bool.false_eq_true, ↓reduceIte, h_in1, h_out1, h_pin0, h_pout0, h_min0, h_mout0]
  have hpair :
      cast (show LLBCSharp.EraseReturnNested SpecE fd =
          (LLBCSharp.eraseTy fd.retTy × LLBCSharp.EraseBackTupleNested SpecE fd fd.regions) from
          by simp only [fd, LLBCSharp.EraseReturnNested, hcond, ↓reduceIte])
        (cast (eraseReturnNested_guardDerefMut τ hnb ht_hb ht_cr name).symm (x, (b₁, (bp, bm)))) ≍
          (x, (b₁, (bp, bm))) :=
    (cast_heq _ _).trans (cast_heq _ _)
  have hret_ty_eq : fd.retTy = .refMut 1 (toSymbolicTy τ) := rfl
  have hfst :
      (cast (show LLBCSharp.EraseReturnNested SpecE fd =
          (LLBCSharp.eraseTy fd.retTy × LLBCSharp.EraseBackTupleNested SpecE fd fd.regions) from
          by simp only [fd, LLBCSharp.EraseReturnNested, hcond, ↓reduceIte])
        (cast (eraseReturnNested_guardDerefMut τ hnb ht_hb ht_cr name).symm (x, (b₁, (bp, bm))))).1 = x :=
    eq_of_heq (prod_heq_fst_snd_mg rfl hbt hpair).1
  have hsnd :
      HEq
        (cast (show LLBCSharp.EraseReturnNested SpecE fd =
            (LLBCSharp.eraseTy fd.retTy × LLBCSharp.EraseBackTupleNested SpecE fd fd.regions) from
            by simp only [fd, LLBCSharp.EraseReturnNested, hcond, ↓reduceIte])
          (cast (eraseReturnNested_guardDerefMut τ hnb ht_hb ht_cr name).symm (x, (b₁, (bp, bm))))).2
        (b₁, (bp, bm)) :=
    (prod_heq_fst_snd_mg rfl hbt hpair).2
  have hwrap_back :
      LLBCSharp.wrapBackTupleNested fd fd.regions
        (cast (show LLBCSharp.EraseReturnNested SpecE fd =
            (LLBCSharp.eraseTy fd.retTy × LLBCSharp.EraseBackTupleNested SpecE fd fd.regions) from
            by simp only [fd, LLBCSharp.EraseReturnNested, hcond, ↓reduceIte])
          (cast (eraseReturnNested_guardDerefMut τ hnb ht_hb ht_cr name).symm (x, (b₁, (bp, bm))))).2 =
        [LLBCSharp.wrapBackClosure [eraseTyData (toSymbolicTy τ)] [.adt "MutexGuard" (.prod .nat .nat)] b₁,
         LLBCSharp.wrapBackClosure [] [] bp,
         LLBCSharp.wrapBackClosure [] [] bm] := by
    generalize hb_eq :
      (cast (show LLBCSharp.EraseReturnNested SpecE fd =
          (LLBCSharp.eraseTy fd.retTy × LLBCSharp.EraseBackTupleNested SpecE fd fd.regions) from
          by simp only [fd, LLBCSharp.EraseReturnNested, hcond, ↓reduceIte])
        (cast (eraseReturnNested_guardDerefMut τ hnb ht_hb ht_cr name).symm (x, (b₁, (bp, bm))))).2 = b
    rw [hb_eq] at hsnd
    clear hb_eq hfst hpair
    revert b hsnd
    rw [hr]
    intro b hsnd
    have hin1' : isNestedInnerRegion fd.params fd.retTy 1 = Bool.false := hin1
    have hin0' : isNestedInnerRegion fd.params fd.retTy 0 = Bool.true := hin0
    have h_in1' : fd.retTy.mutBorrowDataTysAt 1 = [eraseTyData (toSymbolicTy τ)] := h_in1
    have h_out1' : fd.outerBackOutDataTysAt 1 = [.adt "MutexGuard" (.prod .nat .nat)] := h_out1
    have h_pin0' : fd.pipeInDataTysAt 0 = [] := h_pin0
    have h_pout0' : fd.pipeOutDataTysAt 0 = [] := h_pout0
    have h_min0' : fd.mainInDataTysAt 0 = [] := h_min0
    have h_mout0' : fd.mainOutDataTysAt 0 = [] := h_mout0
    dsimp only [LLBCSharp.wrapBackTupleNested]
    simp only [hin1', hin0', Bool.false_eq_true, ↓reduceDIte]
    have h_b1 : LLBCSharp.EraseBackRegionNested SpecE fd 1 =
        LLBCSharp.EraseBackClosure SpecE [eraseTyData (toSymbolicTy τ)] [.adt "MutexGuard" (.prod .nat .nat)] := by
      simp only [LLBCSharp.EraseBackRegionNested, hin1', Bool.false_eq_true, ↓reduceIte, h_in1', h_out1']
    have h_b2 : LLBCSharp.EraseBackTupleNested SpecE fd [0] =
        (LLBCSharp.EraseBackClosure SpecE [] [] × LLBCSharp.EraseBackClosure SpecE [] []) := by
      simp only [LLBCSharp.EraseBackTupleNested, LLBCSharp.EraseBackRegionNested, hin0', ↓reduceIte,
        h_pin0', h_pout0', h_min0', h_mout0']
    have h12 := prod_heq_fst_snd_mg h_b1 h_b2 hsnd
    simp only [List.singleton_append]
    congr 1
    · congr 1
      exact (cast_heq _ b.1).trans h12.1
    · congr 1
      · congr 1
        exact (prod_heq_fst_snd_mg (by rw [h_pin0', h_pout0']) (by rw [h_min0', h_mout0'])
          ((cast_heq _ b.2).trans h12.2)).1
      · congr 1
        congr 1
        exact (prod_heq_fst_snd_mg (by rw [h_pin0', h_pout0']) (by rw [h_min0', h_mout0'])
          ((cast_heq _ b.2).trans h12.2)).2
  rw [hfst, hwrap_back]
  congr 1

private theorem tyMatches_guardDerefMut_arg {τ : LLBC.Ty} {v : LLBC.Val} {hv : DataVal}
    (h : TyMatchesLLBC (.refMut 1 (.adt (mutexGuardSpec 0 τ))) v hv) :
    ∃ x : Nat × Nat, hv = .adt "MutexGuard" (.prod (.nat x.1) (.nat x.2)) := by
  cases h with
  | plain hnb _ => simp [LLBCSharp.Ty.hasBorrows] at hnb
  | «mut» hnb _ => simp [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows] at hnb
  | mutProj _ _ hsym =>
    cases hsym with
    | adt h_eq hdm _ _ =>
      rw [h_eq.model_eq] at hdm
      change LLBC.ModelValHasTy _ (.prod .nat .nat) at hdm
      cases hdm with
      | prod hn1 hn2 =>
        cases hn1; cases hn2
        exact ⟨(_, _), rfl⟩

private theorem hasSelfNestedMut_false_of_hasBorrows_false {τ : LLBCSharp.Ty}
    (h : τ.hasBorrows = Bool.false) : τ.hasSelfNestedMut = Bool.false := by
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ => rfl
  | pair _ _ ih0 ih1 | sum _ _ ih0 ih1 =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.hasSelfNestedMut, ih0 h.1, ih1 h.2]
  | unsafeCell _ ih =>
    simp only [LLBCSharp.Ty.hasBorrows] at h
    exact ih h
  | ref _ _ | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at h

private theorem hasNestedMut_false_of_hasBorrows_false {τ : LLBCSharp.Ty}
    (h : τ.hasBorrows = Bool.false) : τ.hasNestedMut = Bool.false := by
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ => rfl
  | pair _ _ ih0 ih1 | sum _ _ ih0 ih1 =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.hasNestedMut, ih0 h.1, ih1 h.2]
  | unsafeCell _ ih =>
    simp only [LLBCSharp.Ty.hasBorrows] at h
    exact ih h
  | ref _ _ | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at h

private theorem noNestedMutInSum_of_hasBorrows_false {τ : LLBCSharp.Ty}
    (h : τ.hasBorrows = Bool.false) : τ.noNestedMutInSum = Bool.true := by
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ => rfl
  | pair _ _ ih0 ih1 =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.noNestedMutInSum, ih0 h.1, ih1 h.2]
  | sum _ _ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.noNestedMutInSum,
      hasNestedMut_false_of_hasBorrows_false h.1,
      hasNestedMut_false_of_hasBorrows_false h.2,
      hasMutBorrows_eq_false_of_hasBorrows_false h.1,
      hasMutBorrows_eq_false_of_hasBorrows_false h.2]
  | unsafeCell _ =>
    simp only [LLBCSharp.Ty.hasBorrows] at h
    simp [LLBCSharp.Ty.noNestedMutInSum, hasNestedMut_false_of_hasBorrows_false h]
  | ref _ _ | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at h

private theorem guardDerefMut_sigFlags (τ : LLBC.Ty)
    (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (ht_hb : τ.hasBorrows = Bool.false)
    (ht_cr : ∀ ρ, τ.containsRegion ρ = Bool.false)
    (name : String) :
    (guardDerefMutSigOf τ name).toSymbolicStub.isStage1aFlatSig = Bool.false ∧
    (guardDerefMutSigOf τ name).toSymbolicStub.isStage1bNested2Sig = Bool.true := by
  have hni := nestedInnerRegionsOf_guardDerefMut τ hnb ht_hb ht_cr name
  have hnoSum_p : ∀ τ' ∈ (guardDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd,
      τ'.noNestedMutInSum = Bool.true := by
    intro τ' hτ'
    simp only [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      List.map_cons, List.map_nil, List.mem_singleton] at hτ'
    subst hτ'
    simp [LLBCSharp.Ty.noNestedMutInSum, LLBCSharp.Ty.hasNestedMut]
  have hnoSum_r : (guardDerefMutSigOf τ name).toSymbolicStub.retTy.noNestedMutInSum = Bool.true := by
    simp [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      LLBCSharp.Ty.noNestedMutInSum, hasNestedMut_false_of_hasBorrows_false hnb,
      noNestedMutInSum_of_hasBorrows_false hnb]
  have hflat : (guardDerefMutSigOf τ name).toSymbolicStub.isStage1aFlatSig = Bool.false := by
    dsimp only [LLBCSharp.FunDecl.isStage1aFlatSig, LLBCSharp.FunDecl.nestedInnerRegionsDag]
    rw [LLBCSharp.IrisWP.nestedInnerRegionsDagOf_eq_nestedInnerRegionsOf_of_noNestedMutInSum
      _ _ _ hnoSum_p hnoSum_r]
    dsimp only [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, List.map] at hni ⊢
    rw [hni]; rfl
  have hadt_hb := mutexGuardSpec_hasBorrows 0 τ
  have hadt_fm := mutexGuardSpec_flatMut 0 ht_hb
  have hadt_cr1 := mutexGuardSpec_containsRegion_ne (by decide : ((1 : RegionVar) == 0) = Bool.false) (ht_cr 1)
  have hgb0 := giveBackDataTy?_mutexGuard [0] 0 ht_hb
  have houter0 : LLBCSharp.outerRegionsOfInnerTys
      ((guardDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
      (guardDerefMutSigOf τ name).toSymbolicStub.retTy 0 = [1] := by
    obtain ⟨hc, _⟩ := hasBorrows_false_sym_helpers hnb
    have hc_ret : LLBCSharp.Ty.collectNestedOuterRegions 0 (.refMut 1 (toSymbolicTy τ)) = [] := by
      simp [LLBCSharp.Ty.collectNestedOuterRegions, hnb, hc]
    have hc_par := collectNestedOuterRegions_refMut_mutexGuard 0 ht_hb ht_cr
    simp only [LLBCSharp.outerRegionsOfInnerTys, LLBCSharp.outerRegionsOfInner,
      guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, hc_par, hc_ret]
    rfl
  have hws2 : LLBCSharp.wellShapedNested2Sig (guardDerefMutSigOf τ name).toSymbolicStub.regions
      ((guardDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
      (guardDerefMutSigOf τ name).toSymbolicStub.retTy = Bool.true := by
    dsimp only [LLBCSharp.wellShapedNested2Sig]
    have hni' : LLBCSharp.nestedInnerRegionsOf (guardDerefMutSigOf τ name).toSymbolicStub.regions
        ((guardDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
        (guardDerefMutSigOf τ name).toSymbolicStub.retTy = [0] := by
      simpa [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy] using hni
    rw [hni']
    have hself_p : (LLBCSharp.Ty.refMut 1 (.adt (mutexGuardSpec 0 τ))).hasSelfNestedMut = Bool.false := by
      simp only [LLBCSharp.Ty.hasSelfNestedMut, LLBCSharp.Ty.hasBorrows, LLBCSharp.Ty.containsRegion,
        hadt_hb, hadt_cr1, Bool.and_false, Bool.or_self]
    have hself_r : (LLBCSharp.Ty.refMut 1 (toSymbolicTy τ)).hasSelfNestedMut = Bool.false := by
      simp only [LLBCSharp.Ty.hasSelfNestedMut, hnb, hasSelfNestedMut_false_of_hasBorrows_false hnb,
        Bool.false_and, Bool.or_self]
    have hself_tys : LLBCSharp.hasSelfNestedMutTys
        ((guardDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
        (guardDerefMutSigOf τ name).toSymbolicStub.retTy = Bool.false := by
      simp [LLBCSharp.hasSelfNestedMutTys, LLBCSharp.hasSelfNestedMut, guardDerefMutSigOf,
        LLBC.FunSig.toSymbolicStub, toSymbolicTy, hself_p, hself_r]
    have hret_inner0 : (guardDerefMutSigOf τ name).toSymbolicStub.retTy.nestedMutInnerDataTysAt 0 = [] := by
      simp [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        LLBCSharp.Ty.nestedMutInnerDataTysAt, hnb]
    have hret_for10 : (guardDerefMutSigOf τ name).toSymbolicStub.retTy.nestedMutInnerDataTysForOuter 1 0 = [] := by
      simp [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        LLBCSharp.Ty.nestedMutInnerDataTysForOuter, hnb]
    have houter_child1 : LLBCSharp.outerChildDataTysSig
        (guardDerefMutSigOf τ name).toSymbolicStub.regions
        ((guardDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
        (guardDerefMutSigOf τ name).toSymbolicStub.retTy 1 = [] := by
      dsimp only [LLBCSharp.outerChildDataTysSig]
      rw [hni']
      simp only [houter0, List.filter_cons, List.filter_nil, List.contains_cons,
        List.contains_nil, beq_self_eq_true, Bool.or_false, ↓reduceIte,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact hret_for10
    have hp_inner0 : LLBCSharp.Ty.nestedMutInnerDataTysAt 0 (.refMut 1 (.adt (mutexGuardSpec 0 τ))) = [] := by
      simp [LLBCSharp.Ty.nestedMutInnerDataTysAt, hgb0]
    have hret_match : LLBCSharp.retNestedChildMatchesErase
        (guardDerefMutSigOf τ name).toSymbolicStub.regions
        ((guardDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
        (guardDerefMutSigOf τ name).toSymbolicStub.retTy = Bool.true := by
      dsimp only [LLBCSharp.retNestedChildMatchesErase]
      rw [hni']
      simp only [houter0, List.all_cons, List.all_nil, Bool.and_true, List.filter_cons,
        List.filter_nil, Bool.and_eq_true, beq_iff_eq]
      dsimp only [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]
      simp only [List.contains_cons, List.contains_nil, beq_self_eq_true, Bool.or_false,
        List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true,
        toSymbolicTy, LLBCSharp.Ty.noNestedMutUnderRegion, LLBCSharp.Ty.nestedChildEraseOk,
        LLBCSharp.Ty.nestedRetChildPairs, hnb, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        decide_eq_true_eq]
      dsimp only [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy] at hret_for10
      simp [hret_for10]
    have hnoSum_p_all :
        ((guardDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd).all
          LLBCSharp.Ty.noNestedMutInSum = Bool.true := by
      simp only [List.all_eq_true]
      exact hnoSum_p
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨⟨⟨⟨by simp [guardDerefMutSigOf], hself_tys⟩, hnoSum_p_all⟩, hnoSum_r⟩, ?_⟩, hret_match⟩
    dsimp only [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, List.map] at houter0 houter_child1 hret_inner0 ⊢
    simp [houter0, houter_child1, hret_inner0, LLBCSharp.Ty.nestedParamInnerClean,
      LLBCSharp.Ty.nestedPairCleanAt, hp_inner0]
  have hn2 : (guardDerefMutSigOf τ name).toSymbolicStub.isStage1bNested2Sig = Bool.true := by
    refine LLBCSharp.IrisWP.isStage1bNested2Sig_of_ws2_outlives_empty _ ?_ hws2 rfl
    dsimp only [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, List.map] at hni ⊢
    rw [hni]; rfl
  exact ⟨hflat, hn2⟩

theorem guardDerefMut_externFnBodySoundNested {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    {lp : LinkedProgNested SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hadt : HasMutexGuardAdtEnv (hlc := hlc) (GF := GF) lp.adtEnv)
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (ht_nr : llbcTyHasNoRegions τ = Bool.true := by rfl)
    {name : String}
    (ht_hb : τ.hasBorrows = Bool.false := by rfl)
    (ht_cr : ∀ ρ, τ.containsRegion ρ = Bool.false := by intro _; rfl)
    (hfind_sem : lp.fnEnv name = some (guardDerefMutExternOf τ hnb name ht_hb ht_cr).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp;
    HasMutexGuardMagicSpecs MSpecs →
    ExternFnBodySoundNested st MSpecs lp (guardDerefMutExternOf τ hnb name ht_hb ht_cr) := by
  intro _ hm γt E hsub i hi_fn hi_fd
  have hadt_hb := mutexGuardSpec_hasBorrows 0 τ
  have hadt_fm := mutexGuardSpec_flatMut 0 ht_hb
  have hadt_cr0 := mutexGuardSpec_containsRegion_self 0 τ
  have hadt_cr1 := mutexGuardSpec_containsRegion_ne (by decide : ((1 : RegionVar) == 0) = Bool.false) (ht_cr 1)
  have hgb0 := giveBackDataTy?_mutexGuard [0] 0 ht_hb
  have hadt_rs : (mutexGuardSpec 0 τ).regionArgs = [0] := rfl
  letI : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' := hasMutexGuardMagicSpecs_of_gs_eq (hlc := hlc) (GF := GF) rfl hm
  iintro #Hprog #HAll Hpre %calleeEnv %paramBlocks %localBlocks' %retBlock
    %hframe Hret_sz Hret_sl Hblocks
  iclear Hprog HAll
  unfold LLBCSharp.IrisWP.funSpecPreBodyNested
  icases Hpre with ⟨%f_sem, %⟨hfn_eq, hlen_llbc, hlen_hvs, _hws2, htm, hshr⟩, Hargs, _Hshr_in, Hwp⟩
  have ⟨hflat_sig, hn2_sig⟩ := guardDerefMut_sigFlags τ hnb ht_hb ht_cr name
  have hsig_name : (guardDerefMutExternOf τ hnb name ht_hb ht_cr).sig.name = name := rfl
  rw [hi_fn, hsig_name, hfind_sem] at hfn_eq
  cases hfn_eq
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls; rw [hi_fd] at h
    simpa [guardDerefMutExternOf, ExternFunNested.ofFnLeanNested, guardDerefMutSigOf,
      LLBC.FunSig.toSymbolicStub] using h
  obtain ⟨vs_in, hvs_in⟩ := UnsafeAutomation.list_exists_1_of_len_eq hlen_pls
  obtain ⟨v_in_llbc, hv_in_llbc⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by
    simpa [hi_fd, guardDerefMutExternOf, ExternFunNested.ofFnLeanNested, guardDerefMutSigOf,
      LLBC.FunSig.toSymbolicStub] using hlen_llbc)
  obtain ⟨hv_in, hhv_in⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by
    simpa [hi_fd, guardDerefMutExternOf, ExternFunNested.ofFnLeanNested, guardDerefMutSigOf,
      LLBC.FunSig.toSymbolicStub] using hlen_hvs)
  rw [hi_fd, hv_in_llbc, hhv_in] at htm hshr
  rw [show (guardDerefMutExternOf τ hnb name ht_hb ht_cr).toSymbolicStub =
      (guardDerefMutSigOf τ name).toSymbolicStub from rfl, hflat_sig, hn2_sig] at htm hshr
  simp only [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, List.map, List.zip_cons_cons,
    List.zip_nil_left, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    Bool.false_eq_true, ↓reduceIte] at htm hshr
  have htm₀ : TyMatchesLLBC (.refMut 1 (.adt (mutexGuardSpec 0 τ))) v_in_llbc hv_in := by
    cases htm with | cons h1 _ => exact h1
  obtain ⟨x, hx_eq⟩ := tyMatches_guardDerefMut_arg htm₀
  subst hx_eq
  obtain ⟨ℓ_g, ρ', ownAux_g, vs_g', hv_in_eq, _⟩ := tyMatches_mutProj_guard_inv ht_nr htm₀
  subst hv_in_eq
  have hshr_nil : i.shrArgs = [] := by
    simp only [LLBCSharp.IrisWP.llbcShrLeavesNested,
      LLBCSharp.Ty.hasBorrows, hadt_hb, LLBCSharp.Ty.flatMut, hadt_fm,
      Bool.and_self, ↓reduceIte, LLBCSharp.IrisWP.llbcShrLeaves,
      mutexGuardSpec] at hshr
    exact LLBCSharp.IrisWP.ShrTokMatch.nil_iff.mp hshr
  let v_g_in : LLBC.Val :=
    .adt (mutexGuardSpec ρ' τ) (.prod (.nat x.1) (.nat x.2)) ownAux_g vs_g'
  letI := (LLBC.Iris.evalTySem (hlc := hlc) (GF := GF) lp.adtEnv τ).timeless_own
  rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
  obtain ⟨b_g, rfl⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by simpa [hvs_in] using hlen_pb)
  rcases localBlocks' with _ | ⟨b_mp, _ | _⟩
  · simp [guardDerefMutPLDeclOf] at hlen_lb
  rotate_left 1; · simp [guardDerefMutPLDeclOf] at hlen_lb
  have h_g : calleeEnv "g" = some b_g := by simpa [guardDerefMutPLDeclOf] using henv "g"
  have h_mp : calleeEnv "m_ptr" = some b_mp := by simpa [guardDerefMutPLDeclOf] using henv "m_ptr"
  have h_ret : calleeEnv "ret" = some retBlock := by simpa [guardDerefMutPLDeclOf] using henv "ret"
  irevert Hargs
  rw [hvs_in, hv_in_llbc]
  dsimp only [List.zip, List.zipWith]
  iintro Hargs
  icases BI.BigSepL.bigSepL_singleton.mp $$ Hargs with ⟨_, Hown0⟩
  icases (UnsafeAutomation.ownVal_borrowMut_elim γt ℓ_g v_g_in vs_in) $$ Hown0 with
    ⟨%a_g, #Haddr_g, %hvs_eq, Hcells_g⟩
  subst hvs_eq
  icases (LLBC.Iris.ownValCells_iff_ownVal (v := v_g_in) rfl).mp $$ Hcells_g with
    ⟨%vs_gc, Hsl_g, Hown_g⟩
  have hadt_g :
      LLBC.Iris.ownVal (GF := GF) γt v_g_in vs_gc ⊢
        ⌜vs_gc = vs_g'⌝ ∗
        mutexGuardAdtOwn τ (LLBC.Iris.evalTySem lp.adtEnv τ) γt
          (.prod (.nat x.1) (.nat x.2)) ownAux_g vs_g' := by
    unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
    erw [hadt.2 ρ' τ]
    dsimp only [mutexGuardSemAdtEntry]
    iintro ⟨⟨%hvs, _⟩, ⟨_, Hadt⟩⟩
    isplitl []; · ipureintro; exact hvs
    · iexact Hadt
  icases hadt_g $$ Hown_g with ⟨%hvs_gc, Hadt⟩
  subst hvs_gc
  irevert Hadt
  unfold mutexGuardAdtOwn
  iintro ⟨%mid, %mgid, %γ_rd, %γ_pk, %γ_sh_lk, %γ_m, %cid_lk, %a_m, %q_m,
    %v_v, %hv_orig, %hv_cur, %vs_v,
    ⟨%hmv, %haux, %hvs_m, %hlen_v, %hplain_v, %hsend_T, %hsem_T, %hsync_T⟩,
    Hsl_v, HI_v, Ho_lk_h, Ho_m_h, Hmod_g, #Hreg, Hmg_g, Hrd_g, Hpk_g⟩
  injection hmv with hm1 hm2
  injection hm1 with hmid_eq; injection hm2 with hmgid_eq
  subst hmid_eq hmgid_eq hvs_m haux
  irevert Hblocks
  dsimp only [guardDerefMutExternOf, ExternFunNested.ofFnLeanNested, guardDerefMutPLDeclOf,
    List.map, List.zip, List.zipWith, List.replicate]
  simp only [List.cons_append, List.nil_append]
  rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
  iintro ⟨Hbg_sz, Hbg_sl, Hbmp_sz, Hbmp_sl, _⟩
  iapply LLBC.Iris.fupd_lwp
  have hsem_unfold :
      LLBCSharp.wrapFnToSemNested (guardDerefMutSigOf τ name).toSymbolicStub
          (guardDerefMutFnOf τ hnb name ht_hb ht_cr) i.arg_hvs =
        ITree.bind (guardDerefMutFnOf τ hnb name ht_hb ht_cr x) fun res =>
          .ret (LLBCSharp.wrapReturnDataNested (guardDerefMutSigOf τ name).toSymbolicStub res) := by
    rw [hhv_in]
    dsimp only [LLBCSharp.wrapFnToSemNested]
    have h_tys : (guardDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd =
        [.refMut 1 (.adt (mutexGuardSpec 0 τ))] := by
      simp [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, mutexGuardSpec]
    have hof : LLBCSharp.ofDataTuple ((guardDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
        [.adt "MutexGuard" (.prod (.nat x.1) (.nat x.2))] =
        some (cast (congrArg LLBCSharp.EraseTuple h_tys).symm x) := by
      have hx : ∀ (ts : List LLBCSharp.Ty) (hts : ts = [.refMut 1 (.adt (mutexGuardSpec 0 τ))])
          (x' : Nat × Nat),
          LLBCSharp.ofDataTuple ts [.adt "MutexGuard" (.prod (.nat x'.1) (.nat x'.2))] =
            some (cast (congrArg LLBCSharp.EraseTuple hts).symm x') := by
        intro ts hts x'; subst hts; rfl
      exact hx _ h_tys x
    rw [hof]; erw [cast_eq]
  irevert Hwp
  unfold wpMWith
  rw [hsem_unfold]
  dsimp only [guardDerefMutFnOf]
  have hcore_eq :
      ITree.bind
          (cast (congrArg (ITree (BaseE ⊕ₑ SpecE)) (eraseReturnNested_guardDerefMut τ hnb ht_hb ht_cr name).symm)
            (guardDerefMutCore τ x))
          (fun res =>
            .ret (LLBCSharp.wrapReturnDataNested (guardDerefMutSigOf τ name).toSymbolicStub res)) =
        ITree.bind (guardDerefMutCore τ x) (fun res =>
          .ret (LLBCSharp.wrapReturnDataNested (guardDerefMutSigOf τ name).toSymbolicStub
            (cast (congrArg (fun T => T) (eraseReturnNested_guardDerefMut τ hnb ht_hb ht_cr name).symm) res))) := by
    have hgen : ∀ (A B : Type) (h : A = B) (t : ITree (BaseE ⊕ₑ SpecE) B)
        (f : A → ITree (BaseE ⊕ₑ SpecE) (FnRetData SpecE)),
        ITree.bind (cast (congrArg (ITree (BaseE ⊕ₑ SpecE)) h.symm) t) f =
          ITree.bind t (fun r => f (cast h.symm r)) := by
      intro A B h t f; subst h; rfl
    exact hgen _ _ (eraseReturnNested_guardDerefMut τ hnb ht_hb ht_cr name) _ _
  rw [hcore_eq]
  dsimp only [guardDerefMutCore]
  rw [ITree.bind_assoc, wpWith_bind_eq]
  iintro Hwp
  imod (wpWith_mutexguard_unpack hm'
      (SpecCall.mk "mutexguard" "mut_enter" [.adt "MutexGuard" (.prod (.nat x.1) (.nat x.2))]
        (some (1, .bot τ)) (.data (eraseTyData (toSymbolicTy τ))))
      rfl
      { Idx := DataVal,
        Pre := fun hv => mutexGuardModel x.2 (1 : _root_.Iris.Qp).half hv,
        Post := fun hv r => iprop(⌜toDataValD (eraseTyData (toSymbolicTy τ)) r = hv⌝) }
      (by simp [mutexGuardMagicSpec]))
      $$ Hwp with ⟨%hv_spec, Hmg_cli, Hpost_enter⟩
  icases mutexGuardModel_agree $$ Hmg_g Hmg_cli with %heq_hv
  subst heq_hv
  have hplain_sym : OwnPlainValTy (toSymbolicTy τ) v_v hv_cur := by
    apply OwnPlainValTy.to_llbc.mpr; simpa [toLLBCTy_toSymbolicTy] using hplain_v
  obtain ⟨z_cur, hz_cur⟩ := exists_of_dataValHasTy hplain_sym.valHasType
  ispecialize Hpost_enter $$ %z_cur []
  · ipureintro; exact hz_cur
  imod Hpost_enter with Hwp_ret
  irevert Hwp_ret
  rw [ITree.bind_ret, wpWith_ret]
  iintro Hfupd_Ψ
  imod Hfupd_Ψ with HΨ
  imodintro
  iapply LLBC.Iris.lwp_of_wp
  dsimp only [guardDerefMutPLDeclOf, guardDerefPLBody]
  icases (PL.Iris.pointsToSlice_singleton a_g (.own 1) (.ptr a_m)).mp $$ Hsl_g with Hag_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_g, 0⟩ (.own 1) (.ptr a_g)).mp $$ Hbg_sl with Hbg_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_mp, 0⟩ (.own 1) .bot).mp $$ Hbmp_sl with Hbmp_c
  icases (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) .bot).mp $$ Hret_sl with Hret_c
  iapply (wp_callWrap_bind (lbs := [b_g, b_mp]) (retBlock := retBlock) (retSz := 1))
  dsimp only [PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval, PL.Iris.toRuntimeOperand,
    PL.Iris.toRuntimePlace]
  rw [h_g, h_mp, h_ret]
  dsimp only
  iapply PL.Iris.wp_seq
  rw [show ((PL.Iris.Expr.val (.val [.ptr ⟨b_mp, 0⟩])).store
        (((PL.Iris.Expr.val (.val [.ptr ⟨b_g, 0⟩])).load 1).load 1)) =
      (PL.Iris.EctxItem.storeR (.val (.val [.ptr ⟨b_mp, 0⟩]))).fillItem
        (((PL.Iris.Expr.val (.val [.ptr ⟨b_g, 0⟩])).load 1).load 1) from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.storeR (.val (.val [.ptr ⟨b_mp, 0⟩]))))
  rw [show (((PL.Iris.Expr.val (.val [.ptr ⟨b_g, 0⟩])).load 1).load 1) =
      (PL.Iris.EctxItem.load 1).fillItem
        ((PL.Iris.Expr.val (.val [.ptr ⟨b_g, 0⟩])).load 1) from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.load 1))
  iapply (PL.Iris.wp_load_cell (addr := ⟨b_g, 0⟩) (dq := .own 1) (c := .ptr a_g)) $$ Hbg_c
  iintro !> Hbg_c
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (PL.Iris.wp_load_cell (addr := a_g) (dq := .own 1) (c := .ptr a_m)) $$ Hag_c
  iintro !> Hag_c
  iapply (PL.Iris.wp_store_cell (addr := ⟨b_mp, 0⟩) (old_c := .bot) (c := .ptr a_m)) $$ Hbmp_c
  iintro !> Hbmp_c
  dsimp only [PL.Iris.RtVal.unit]
  iintro !>
  imod (LLBC.Iris.loanAddrTok_alloc (a_m.shift 1)) with ⟨%ℓ_ret, #Haddr_ret⟩
  pl_steps
  have hnb_mut := hasMutBorrows_eq_false_of_hasBorrows_false hnb
  have htm_ret : TyMatchesLLBC (guardDerefMutSigOf τ name).toSymbolicStub.retTy
      (.borrowMut ℓ_ret v_v) hv_cur :=
    .«mut» hnb hplain_sym
  let b1_lean : EraseBackClosure SpecE [eraseTyData (toSymbolicTy τ)]
      [.adt "MutexGuard" (.prod .nat .nat)] :=
    fun x_new =>
      let hv_new := toDataValD (eraseTyData (toSymbolicTy τ)) x_new
      ITree.bind
        (SpecE.call "mutexguard" "mut_exit"
          [.adt "MutexGuard" (.prod (.nat x.1) (.nat x.2)), hv_new] (.data .unit) none)
        fun _ => .ret x
  let bp_lean : EraseBackClosure SpecE [] [] := fun _ => .ret ()
  let bm_lean : EraseBackClosure SpecE [] [] := fun _ => .ret ()
  let v_back1 : BackClosure SpecE :=
    LLBCSharp.wrapBackClosure [eraseTyData (toSymbolicTy τ)] [.adt "MutexGuard" (.prod .nat .nat)] b1_lean
  let v_back0_pipe : BackClosure SpecE := LLBCSharp.wrapBackClosure [] [] bp_lean
  let v_back0_main : BackClosure SpecE := LLBCSharp.wrapBackClosure [] [] bm_lean
  let resBor : LLBC.Loan → LLBC.Val → LLBCSharp.IrisWP.ShrList → IProp GF :=
    fun _ v shr => iprop(⌜v = v_g_in ∧ shr = []⌝)
  let resLoan : LLBC.Loan → LLBC.Val → LLBCSharp.IrisWP.ShrList → DataVal → IProp GF :=
    fun _ _ _ _ => iprop(False)
  let remAbs : RegionVar → List DataVal → IProp GF :=
    fun _ _ => LLBCSharp.IrisWP.ProjResShr γt [0] [] (.adt (mutexGuardSpec 0 τ)) v_g_in
  let outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF :=
    fun _ _ _ => iprop(emp)
  let remAbsShr : RegionVar → IProp GF :=
    fun _ => iprop(emp)
  let outerChildEdgeShr : RegionVar → RegionVar → IProp GF :=
    fun _ _ => iprop(emp)
  have hmut_sig : (guardDerefMutSigOf τ name).toSymbolicStub.hasMutSignature = Bool.true := by
    simp [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub,
      LLBCSharp.FunDecl.hasMutSignature, toSymbolicTy, LLBCSharp.Ty.hasMutBorrows]
  have hne_inner :
      (nestedInnerRegionsOf (guardDerefMutSigOf τ name).toSymbolicStub.regions
        ((guardDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
        (guardDerefMutSigOf τ name).toSymbolicStub.retTy).isEmpty = Bool.false := by
    have hni := nestedInnerRegionsOf_guardDerefMut τ hnb ht_hb ht_cr name
    dsimp only [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, List.map] at hni ⊢
    rw [hni]; rfl
  unfold LLBCSharp.IrisWP.funSpecPostNested
  rw [hi_fd]
  rw [show (guardDerefMutExternOf τ hnb name ht_hb ht_cr).toSymbolicStub =
    (guardDerefMutSigOf τ name).toSymbolicStub from rfl]
  simp only [hflat_sig, hn2_sig, hmut_sig, Bool.false_eq_true, ↓reduceIte]
  iexists (.borrowMut ℓ_ret v_v), hv_cur, [v_back1, v_back0_pipe, v_back0_main], [],
    resBor, resLoan, remAbs, outerChildEdge, remAbsShr, outerChildEdgeShr
  have hleaves_ret : LLBCSharp.IrisWP.llbcShrLeavesNested
      (guardDerefMutSigOf τ name).toSymbolicStub.retTy (.borrowMut ℓ_ret v_v) hv_cur = [] := by
    simp [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      LLBCSharp.IrisWP.llbcShrLeavesNested, hnb]
  isplitl []
  · ipureintro
    refine ⟨rfl, htm_ret.isLLBC, htm_ret.hasOuterLoan_false, ?_, htm_ret, ?_, ?_,
      (fun _ _ _ _ _ => .rfl), ?_, ?_⟩
    · simp [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        LLBC.Val.sizeof, LLBCSharp.Ty.sizeof]
    · have hni := nestedInnerRegionsOf_guardDerefMut τ hnb ht_hb ht_cr name
      dsimp only [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, List.map] at hni ⊢
      rw [hni]; rfl
    · rw [hleaves_ret]; exact .nil
    · intro _ v shr
      iintro ⟨%hv_eq, %hs_eq⟩
      isplitl [] <;> (ipureintro; exact ⟨hv_eq, hs_eq⟩)
    · intro _ _ _ _
      iintro Hfalse; icases Hfalse with ⟨⟩
  isplitl [Hsl_v HI_v]
  · iapply (UnsafeAutomation.ownVal_borrowMut_intro γt ℓ_ret (a_m.shift 1) v_v) $$ Haddr_ret
    iapply (LLBC.Iris.ownValCells_iff_ownVal hplain_sym.to_ownPlainVal.hasOuterLoan_false).mpr
    iexists vs_v; iframe Hsl_v
    iapply (LLBC.Iris.evalTySem_own_iff_ownVal hplain_v).mp $$ HI_v
  isplitl []
  · dsimp only [List.map, LLBCSharp.IrisWP.rawShrTokBag]; ipureintro; trivial
  isplitl [HΨ]
  · have hwrap := wrapReturnDataNested_guardDerefMut_eq τ hnb ht_hb ht_cr name
        (dataToEraseTy (toSymbolicTy τ) z_cur) b1_lean bp_lean bm_lean
    dsimp only [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, toDataVal] at hwrap
    rw [toDataVal_dataToEraseTy, hz_cur] at hwrap
    irevert HΨ; erw [hwrap]; iintro $
  · obtain ⟨hc, _, _⟩ := hasBorrows_false_sym_helpers hnb
    have hni_eq : nestedInnerRegionsOf (guardDerefMutSigOf τ name).toSymbolicStub.regions
        ((guardDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
        (guardDerefMutSigOf τ name).toSymbolicStub.retTy = [0] :=
      nestedInnerRegionsOf_guardDerefMut τ hnb ht_hb ht_cr name
    rw [hni_eq]
    have hreg10 : (guardDerefMutSigOf τ name).toSymbolicStub.regions = [1, 0] := rfl
    rw [hreg10]
    dsimp only [LLBCSharp.IrisWP.pairRegionsWithNestedBacks]
    simp only [List.contains_cons, List.contains_nil, beq_self_eq_true,
      show ((1 : Nat) == 0) = Bool.false by decide,
      Bool.false_or, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
    iapply BI.BigSepL.bigSepL_cons.mpr
    isplitr []
    · -- Region `1` (`outer_1`): consumes `ℓ_ret`, emits `ℓ_g ↦mut v_g_in` + `resBor ℓ_g v_g_in []`
      rw [hv_in_llbc, hshr_nil]
      have ho0 : LLBCSharp.outerRegionsOfInnerTys
          ((guardDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
          (guardDerefMutSigOf τ name).toSymbolicStub.retTy 0 = [1] :=
        outerRegionsOfInner_guardDerefMut τ hnb ht_hb ht_cr name 0
      have ho0_clean := ho0
      have hni_clean := hni_eq
      dsimp only [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, List.map] at ho0_clean hni_clean
      have hwait1 : ([0] : List RegionVar).filter (fun ρ_in =>
          (outerRegionsOfInnerTys ((guardDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
            (guardDerefMutSigOf τ name).toSymbolicStub.retTy ρ_in).contains 1) = [0] := by
        simp only [List.filter_cons, List.filter_nil, ho0]; decide
      have hchild1 : ((guardDerefMutSigOf τ name).toSymbolicStub.outerChildDataTysAt 1).length = 0 := by
        dsimp only [LLBCSharp.FunDecl.outerChildDataTysAt, guardDerefMutSigOf,
          LLBC.FunSig.toSymbolicStub, toSymbolicTy, List.map]
        rw [hni_clean]
        simp [ho0_clean, LLBCSharp.Ty.nestedMutInnerDataTysForOuter, hnb]
      rw [hwait1, hchild1]
      simp only [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        Bool.not_true, List.map, List.zip_cons_cons, List.zip_nil_left,
        LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.llbcMutProjSlotsAt,
        LLBCSharp.IrisWP.adtShrSlotsAt, LLBCSharp.IrisWP.llbcBorrowsOutListAtNested,
        LLBCSharp.IrisWP.llbcBorrowsOutAtNested, LLBCSharp.IrisWP.shrTokAt,
        ↓reduceIte, beq_self_eq_true,
        Bool.false_eq_true, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      unfold LLBCSharp.IrisWP.ConcreteAbsInterpOuterNestedG
      isplit
      · iintro %hfalse; exact absurd hfalse Bool.false_ne_true
      · iintro %loanHVs %nestedIns %Φ_panic %Ψ %hlen_lh Hwp_b Hloan_in _Hpmut _Hshr _Hpshr
        obtain ⟨hv_new, rfl⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by simpa using hlen_lh)
        have hnis_empty : ∀ (x_ni : LLBC.Val × LLBCSharp.IrisWP.ShrList)
            (xs_ni : List (LLBC.Val × LLBCSharp.IrisWP.ShrList)),
            (LLBCSharp.IrisWP.absMutLoanInputsNested (GF := GF) γt id
              [(ℓ_ret, toSymbolicTy τ)] [hv_new] (x_ni :: xs_ni)) ⊢ False := by
          intro x_ni xs_ni
          dsimp only [LLBCSharp.IrisWP.absMutLoanInputsNested]
          simp [LLBCSharp.IrisWP.isNestedMutSlot, hnb]
          iintro ⟨_, Hfalse⟩; iexact Hfalse
        rcases nestedIns with _ | ⟨x_ni, xs_ni⟩
        · irevert Hloan_in
          simp only [LLBCSharp.IrisWP.absMutLoanInputsNested, List.length, List.take,
            LLBCSharp.IrisWP.isNestedMutSlot, hnb, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, id]
          iintro ⟨⟨%v_new, Hmut_new, %hplain_new⟩, _⟩
          have hdt_new : DataValHasTy hv_new (eraseTyData (toSymbolicTy τ)) :=
            hplain_new.valHasType
          obtain ⟨y_new, hy_new⟩ := exists_of_dataValHasTy hdt_new
          have hb1 :
              v_back1 [hv_new] =
                ITree.bind
                  (SpecE.call "mutexguard" "mut_exit"
                    [.adt "MutexGuard" (.prod (.nat x.1) (.nat x.2)), hv_new] (.data .unit) none)
                  fun _ => .ret [.adt "MutexGuard" (.prod (.nat x.1) (.nat x.2))] := by
            dsimp only [v_back1, b1_lean]
            rw [show [hv_new] = LLBCSharp.toDataTupleD [eraseTyData (toSymbolicTy τ)] y_new from
                congrArg (· :: []) hy_new.symm,
              LLBCSharp.wrapBackClosure_toDataTupleD, ITree.bind_assoc]
            congr 1; funext _; rw [ITree.bind_ret]; rfl
          irevert Hwp_b
          unfold wpMWith
          rw [hb1, wpWith_bind_eq]
          iintro Hwp_b
          imod (wpWith_mutexguard_unpack hm'
              (SpecCall.mk "mutexguard" "mut_exit"
                [.adt "MutexGuard" (.prod (.nat x.1) (.nat x.2)), hv_new] none (.data .unit))
              rfl
              { Idx := Unit,
                Pre := fun _ => iprop(True),
                Post := fun _ _ => mutexGuardModel x.2 (1 : _root_.Iris.Qp).half hv_new }
              (by simp [mutexGuardMagicSpec])) $$ Hwp_b with ⟨%_, _, Hpost_exit⟩
          imod (mutexGuardModel_update (by rw [_root_.Iris.Qp.half_add_half]) hv_new) $$
            Hmg_g Hmg_cli with ⟨Hmg_g', Hmg_cli'⟩
          ispecialize Hpost_exit $$ %() Hmg_cli'
          imod Hpost_exit with Hwp_ret_b
          irevert Hwp_ret_b; rw [wpWith_ret]; iintro Hfupd_Ψ
          imod Hfupd_Ψ with HΨ_b
          irevert Hmut_new; unfold LLBC.Iris.mutLoanTok
          iintro ⟨%a_v, #Haddr_v, Hcells_v⟩
          icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr_ret Haddr_v with %ha_v_eq
          subst ha_v_eq
          icases (LLBC.Iris.ownValCells_iff_ownVal hplain_new.to_ownPlainVal.hasOuterLoan_false).mp $$ Hcells_v with
            ⟨%vs_v_new, Hsl_v_new, Hown_v_new⟩
          have hplain_new_llbc : LLBC.OwnPlainValTyLLBC τ v_new hv_new := by
            simpa [toLLBCTy_toSymbolicTy] using (OwnPlainValTy.to_llbc.mp hplain_new)
          ihave ⟨%hlen_v_new, Hown_v_new⟩ :
              ⌜vs_v_new.length = τ.sizeof⌝ ∗ (LLBC.Iris.evalTySem lp.adtEnv τ).own γt v_new vs_v_new $$ [Hown_v_new]
          · irevert Hown_v_new; unfold LLBC.Iris.ownVal; iintro ⟨Hc, Hno⟩
            icases LLBC.Iris.HasValConcretizes.length_eq $$ Hc with %hl
            isplitl []; · ipureintro; rw [hl, hplain_new_llbc.sizeof_eq]
            · iapply (LLBC.Iris.evalTySem_own_iff_ownVal hplain_new_llbc).mpr
              unfold LLBC.Iris.ownVal; iframe Hc Hno
          have hsym_out : LLBCSharp.IrisWP.SymTyMatchesOwn (.adt (mutexGuardSpec 0 τ)) v_g_in
              (.adt "MutexGuard" (.prod (.nat x.1) (.nat x.2))) :=
            .adt (.mk (by rfl) (.cons (.refl τ) .nil)) (by
              dsimp only [mutexGuardSpec]; exact .prod (.nat x.1) (.nat x.2)) (by
              simp [mutexGuardSpec_sizeof]) (by
              intro h; simp [LLBC.AdtSpec.hasBorrows] at h)
          imodintro
          iexists [.adt "MutexGuard" (.prod (.nat x.1) (.nat x.2))]
          isplitl []; · ipureintro; rfl
          iframe HΨ_b
          isplitl [Hsl_v_new Hown_v_new Ho_lk_h Ho_m_h Hmod_g Hmg_g' Hrd_g Hpk_g Hag_c]
          · simp only [LLBCSharp.IrisWP.concreteAbsMutOutputsNested,
              Nat.zero_add, List.take_succ_cons, List.take_zero,
              LLBCSharp.IrisWP.isNestedMutSlot, LLBCSharp.Ty.hasBorrows,
              LLBCSharp.Ty.nestedMutShapeOk, hadt_hb, hadt_fm,
              Bool.and_self, ↓reduceIte]
            isplitl [Hsl_v_new Hown_v_new Ho_lk_h Ho_m_h Hmod_g Hmg_g' Hrd_g Hpk_g Hag_c]
            · iexists v_g_in, []
              isplitl [Hsl_v_new Hown_v_new Ho_lk_h Ho_m_h Hmod_g Hmg_g' Hrd_g Hpk_g Hag_c]
              · unfold LLBC.Iris.mutLoanTok
                iexists a_g; iframe Haddr_g
                iapply (LLBC.Iris.ownValCells_iff_ownVal (v := v_g_in) rfl).mpr
                iexists [.ptr a_m]
                isplitl [Hag_c]
                · iapply (PL.Iris.pointsToSlice_singleton a_g (.own 1) (.ptr a_m)).mpr $$ Hag_c
                · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
                  isplitl []; · ipureintro; exact ⟨rfl, by simp [mutexGuardSpec_sizeof]⟩
                  erw [hadt.2 ρ' τ]
                  isplitl []; · ipureintro; simp [mutexGuardSpec_sizeof]
                  unfold mutexGuardSemAdtEntry mutexGuardAdtOwn
                  iexists x.1, x.2, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk, a_m, q_m,
                    v_new, hv_orig, hv_new, vs_v_new
                  isplitl []
                  · ipureintro
                    exact ⟨rfl, rfl, rfl, hlen_v_new, hplain_new_llbc, hsend_T, hsem_T, hsync_T⟩
                  iframe Hsl_v_new Ho_lk_h Ho_m_h Hmod_g Hreg Hmg_g' Hrd_g Hpk_g Hown_v_new
              · isplitl []; · dsimp only [LLBCSharp.IrisWP.symRawShrTokBag]; ipureintro; trivial
                isplitl []; · dsimp only [resBor]; ipureintro; exact ⟨rfl, rfl⟩
                ipureintro
                refine ⟨hsym_out, ?_⟩
                dsimp only [LLBCSharp.IrisWP.symShrLeaves, mutexGuardSpec]
                exact LLBCSharp.IrisWP.SymShrTokMatch.nil_iff.mpr rfl
            · ipureintro; trivial
          isplitl []
          · unfold LLBCSharp.IrisWP.concreteProjMut
            simp only [Nat.add_zero, Nat.zero_add,
              List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
            ipureintro; trivial
          isplitl []
          · dsimp only [LLBCSharp.IrisWP.absNestedLoanResiduals, List.length, List.take]
            simp only [LLBCSharp.IrisWP.isNestedMutSlot, hnb, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte]
            ipureintro; trivial
          isplitl []
          · iapply BI.BigSepL.bigSepL_singleton.mpr
            dsimp only [outerChildEdge]; ipureintro; trivial
          isplitl []
          · iapply BI.BigSepL.bigSepL_singleton.mpr
            dsimp only [outerChildEdgeShr]; ipureintro; trivial
          isplitl []; · unfold LLBCSharp.IrisWP.rawShrTokBag; simp only [List.filter, List.map]; ipureintro; trivial
          · unfold LLBCSharp.IrisWP.concreteProjShr; exact BI.true_intro
        · iexfalso
          irevert Hloan_in; simp only [List.length, List.take]; iintro Hloan_in
          iapply (hnis_empty x_ni xs_ni)
          iexact Hloan_in
    · -- Regions `[0]` (`pipe_0`, `main_0`)
      iapply BI.BigSepL.bigSepL_singleton.mpr
      simp only [↓reduceIte]
      rw [hv_in_llbc, hshr_nil]
      have ho0 : LLBCSharp.outerRegionsOfInnerTys
          ((guardDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
          (guardDerefMutSigOf τ name).toSymbolicStub.retTy 0 = [1] :=
        outerRegionsOfInner_guardDerefMut τ hnb ht_hb ht_cr name 0
      have ho0_clean := ho0
      have hni_clean := hni_eq
      dsimp only [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, List.map] at ho0_clean hni_clean
      have hpar0 :
          (List.map
            (fun ρ' => (ρ', ((guardDerefMutSigOf τ name).toSymbolicStub.outerChildDataTysAt ρ').length))
            (List.filter (fun ρ' => ρ' == 1 || (ρ' == 0 || false))
              (outerRegionsOfInnerTys ((guardDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
                (guardDerefMutSigOf τ name).toSymbolicStub.retTy 0))) =
            [(1, 0)] := by
        rw [ho0]
        simp [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub,
          LLBCSharp.FunDecl.outerChildDataTysAt, toSymbolicTy, hni_clean, ho0_clean,
          LLBCSharp.Ty.nestedMutInnerDataTysForOuter, hnb]
      have hrem0 : ((guardDerefMutSigOf τ name).toSymbolicStub.remSlotTysFor 0).length = 0 := by
        simp [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          LLBCSharp.FunDecl.remSlotTysFor, LLBCSharp.lookupErasedSlotTys]
      have hpend_out0 : LLBCSharp.IrisWP.llbcNestedPendingBorrowsAt 0
          (guardDerefMutSigOf τ name).toSymbolicStub.retTy (.borrowMut ℓ_ret v_v) = [] := by
        simp [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          LLBCSharp.IrisWP.llbcNestedPendingBorrowsAt,
          LLBCSharp.IrisWP.llbcNestedPendingLoansAt, hnb]
      have hret_mut0 : LLBCSharp.IrisWP.llbcNestedRetMutProjSlotsAt 0
          (guardDerefMutSigOf τ name).toSymbolicStub.retTy (.borrowMut ℓ_ret v_v) = [] := by
        simp [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          LLBCSharp.IrisWP.llbcNestedRetMutProjSlotsAt,
          LLBCSharp.IrisWP.llbcNestedParamMutSlotsAt, hnb]
      have hret_adtshr0 : LLBCSharp.IrisWP.llbcNestedAdtShrSlotsAt 0
          (guardDerefMutSigOf τ name).toSymbolicStub.retTy (.borrowMut ℓ_ret v_v) = [] := by
        simp [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          LLBCSharp.IrisWP.llbcNestedAdtShrSlotsAt, hnb]
      have hpar_nmut0 : LLBCSharp.IrisWP.llbcNestedParamMutSlotsAt 0
          (.refMut 1 (.adt (mutexGuardSpec 0 τ))) (.borrowMut ℓ_g v_g_in) = [] := by
        simp [LLBCSharp.IrisWP.llbcNestedParamMutSlotsAt, hgb0]
      have h_ploans0 : LLBCSharp.IrisWP.llbcNestedPendingLoansListAt 0
          (guardDerefMutSigOf τ name).toSymbolicStub.params [.borrowMut ℓ_g v_g_in] =
          [(ℓ_g, .adt (mutexGuardSpec 0 τ))] := by
        dsimp only [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, List.map]
        simp only [LLBCSharp.IrisWP.llbcNestedPendingLoansListAt,
          LLBCSharp.IrisWP.llbcNestedPendingLoansAt, LLBCSharp.Ty.hasBorrows,
          LLBCSharp.Ty.flatMut, LLBCSharp.Ty.containsRegion,
          hadt_hb, hadt_fm, hadt_cr0, List.append_nil]
        rfl
      have hpar_shr0 : LLBCSharp.IrisWP.llbcNestedAdtShrSlotsAt 0
          (.refMut 1 (.adt (mutexGuardSpec 0 τ))) (.borrowMut ℓ_g v_g_in) =
          [(.adt (mutexGuardSpec 0 τ), v_g_in)] := by
        simp only [LLBCSharp.IrisWP.llbcNestedAdtShrSlotsAt, LLBCSharp.IrisWP.adtShrSlotsAt,
          LLBCSharp.Ty.hasBorrows, LLBCSharp.Ty.flatMut, LLBCSharp.Ty.containsRegion,
          hadt_hb, hadt_fm, hadt_cr0,
          show ((1 : Nat) != 0) = Bool.true by decide, Bool.and_self,
          ↓reduceIte]
      have h_ploans0_v := h_ploans0
      have hpar_nmut0_v := hpar_nmut0
      have hpar_shr0_v := hpar_shr0
      have hcomb0 : LLBCSharp.combineAdtBackTys [0] (mutexGuardSpec 0 τ) = none := hgb0
      dsimp only [v_g_in] at h_ploans0_v hpar_nmut0_v hpar_shr0_v
      isplitl []
      · -- `ConcreteAbsInterpPipeG` for region `0`
        rw [hpar0, hpend_out0, hrem0, h_ploans0_v]
        dsimp only [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, LLBC.FunSig.emitBack]
        simp only [Bool.not_true]
        unfold LLBCSharp.IrisWP.ConcreteAbsInterpPipeG
        dsimp only [List.filterMap, LLBCSharp.giveBackDataTy?, List.map, List.sum_cons, List.sum_nil,
          Nat.add_zero, List.length]
        rw [hcomb0]
        dsimp only [List.filterMap, List.length]
        isplit
        · iintro %hfalse; exact absurd hfalse Bool.false_ne_true
        · iintro %pipeIns %Φ_p %Ψ %hlen_p Hwp_p Hpend_in Hchild_in _Hchild_shr
          have hpnil : pipeIns = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen_p)
          subst hpnil
          have hbp : v_back0_pipe [] = ITree.ret [] := by
            dsimp only [v_back0_pipe, bp_lean]
            rw [show ([] : List DataVal) = LLBCSharp.toDataTupleD [] () from rfl,
              LLBCSharp.wrapBackClosure_toDataTupleD, ITree.bind_ret]
          irevert Hwp_p; unfold wpMWith; rw [hbp, wpWith_ret]; iintro Hfupd_Ψ
          imod Hfupd_Ψ with HΨ_p
          dsimp only [LLBCSharp.IrisWP.concretePendingProjInputs, LLBCSharp.giveBackDataTy?,
            List.take, List.drop]
          rw [hcomb0]
          dsimp only
          icases Hpend_in with ⟨Hatom, _⟩
          irevert Hatom
          unfold LLBCSharp.IrisWP.pendingProjLoanShrAtom
          dsimp only [LLBCSharp.IrisWP.mkConcreteResCtx, resBor]
          iintro ⟨%v_new, %shr_new, ⟨%hv_eq, %hshr_eq⟩, Hproj_shr⟩
          subst hv_eq hshr_eq
          imodintro
          iexists []
          isplitl []; · ipureintro; rfl
          iframe HΨ_p
          isplitl []; · unfold LLBCSharp.IrisWP.concretePendingProjOutputs; ipureintro; trivial
          isplitl [Hproj_shr]
          · dsimp only [remAbs, List.drop]; iexact Hproj_shr
          · dsimp only [remAbsShr]; ipureintro; trivial
      · -- `ConcreteAbsInterpMainNestedG` for region `0`
        rw [hrem0, hret_mut0, hret_adtshr0]
        dsimp only [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          LLBC.FunSig.emitBack, List.map, List.zip,
          List.flatMap, List.zipWith, List.flatten]
        simp only [Bool.not_true,
          LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.llbcMutProjSlotsAt,
          LLBCSharp.IrisWP.adtShrSlotsAt, LLBCSharp.IrisWP.llbcBorrowsOutListAtNested,
          LLBCSharp.IrisWP.llbcBorrowsOutAtNested, LLBCSharp.IrisWP.shrTokAt,
          show ((1 : Nat) == 0) = Bool.false by decide, Bool.false_eq_true, ↓reduceIte,
          hpar_nmut0_v, hpar_shr0_v, List.append_nil, List.nil_append]
        unfold LLBCSharp.IrisWP.ConcreteAbsInterpMainNestedG
        dsimp only [List.length, Nat.add_zero]
        isplit
        · iintro %hfalse; exact absurd hfalse Bool.false_ne_true
        · iintro %mainIns %Φ_m %Ψ %hlen_m Hwp_m _Hmut_m _Hpmut_m Hrem _Hrem_shr _Hshr_m _Hpshr_m
          have hmnil : mainIns = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen_m)
          subst hmnil
          have hbm : v_back0_main [] = ITree.ret [] := by
            dsimp only [v_back0_main, bm_lean]
            rw [show ([] : List DataVal) = LLBCSharp.toDataTupleD [] () from rfl,
              LLBCSharp.wrapBackClosure_toDataTupleD, ITree.bind_ret]
          irevert Hwp_m; unfold wpMWith; rw [hbm, wpWith_ret]; iintro Hfupd_Ψ
          imod Hfupd_Ψ with HΨ_m
          imodintro
          iexists []
          isplitl []; · ipureintro; rfl
          iframe HΨ_m
          isplitl []; · unfold LLBCSharp.IrisWP.concreteAbsMutOutputs; simp only [List.take_zero]; ipureintro; trivial
          isplitl []; · unfold LLBCSharp.IrisWP.concreteProjMut; simp only [List.append, List.nil_append, List.drop_zero]; ipureintro; trivial
          isplitl []; · unfold LLBCSharp.IrisWP.rawShrTokBag; simp only [List.filter, List.map]; ipureintro; trivial
          · simp only [List.append]
            rw [LLBCSharp.IrisWP.concreteProjShr.eq_2]
            isplitl [Hrem]; · dsimp only [remAbs]; iexact Hrem
            · rw [LLBCSharp.IrisWP.concreteProjShr.eq_1]; ipureintro; trivial

private theorem tyMatches_shrProj_guard_inv {ρ_s ρ : LLBC.RegionVar} {τ : LLBC.Ty}
    {v : LLBC.Val} {x : Nat × Nat}
    (h : TyMatchesLLBC (.ref ρ_s (.adt (mutexGuardSpec ρ τ))) v
      (.adt "MutexGuard" (.prod (.nat x.1) (.nat x.2)))) :
    ∃ ℓ : LLBC.Loan, v = .borrowShr ℓ := by
  cases h with
  | plain hnb _ => simp [LLBCSharp.Ty.hasBorrows] at hnb
  | shr _ => exact ⟨_, rfl⟩
  | shrProj _ _ _ => exact ⟨_, rfl⟩

theorem guardDeref_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hadt : HasMutexGuardAdtEnv (hlc := hlc) (GF := GF) lp.adtEnv)
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (ht_nr : llbcTyHasNoRegions τ = Bool.true := by rfl)
    {name : String} (hfind_sem : lp.fnEnv name = some (guardDerefExternOf τ hnb name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasMutexGuardMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (guardDerefExternOf τ hnb name) := by
  intro _ hm
  refine externFnBodySound_of_fnLean (ef := guardDerefExternOf τ hnb name)
    (fLean := guardDerefFnOf τ hnb name) hfind_sem rfl ?_
  intro instGS γt E hsub i hi_fn hi_fd args hl_llbc hl_hvs hargs_eq htm hshr
  letI : LLBC.Iris.LLBCGS hlc GF := instGS
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' := hasMutexGuardMagicSpecs_of_gs_eq (hlc := hlc) (GF := GF) rfl hm
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls; rw [hi_fd] at h
    simpa [guardDerefExternOf, ExternFun.ofFnLean, guardDerefSigOf, LLBC.FunSig.toSymbolicStub] using h
  obtain ⟨vs_in, hvs_in⟩ := UnsafeAutomation.list_exists_1_of_len_eq hlen_pls
  obtain ⟨v_in_llbc, hv_in_llbc⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by
    simpa [guardDerefExternOf, ExternFun.ofFnLean, guardDerefSigOf,
      LLBC.FunSig.toSymbolicStub] using hl_llbc)
  have hm_any := fun R => llbcTy_hasMutBorrowsIn_false_of_sym hnb R
  have hm_sym := LLBCSharp.IrisWP.hasMutBorrows_false_of_hasBorrows_false hnb
  have h_tys : (guardDerefExternOf τ hnb name).sig.toSymbolicStub.params.map Prod.snd =
      [.ref 1 (.adt (mutexGuardSpec 0 τ))] := by
    simp [guardDerefSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, mutexGuardSpec]
  let x : Nat × Nat := cast (congrArg LLBCSharp.EraseTuple h_tys) args
  have hargs_cast : args = cast (congrArg LLBCSharp.EraseTuple h_tys).symm x :=
    cast_tuple_pair (congrArg LLBCSharp.EraseTuple h_tys) args
  have hhvs_eq : i.arg_hvs = [.adt "MutexGuard" (.prod (.nat x.1) (.nat x.2))] := by
    rw [hargs_eq, hargs_cast]
    have hx : ∀ (ts : List LLBCSharp.Ty) (hts : ts = [.ref 1 (.adt (mutexGuardSpec 0 τ))])
        (x' : Nat × Nat),
        LLBCSharp.toDataTuple ts (cast (congrArg LLBCSharp.EraseTuple hts).symm x') =
          [.adt "MutexGuard" (.prod (.nat x'.1) (.nat x'.2))] := by
      intro ts hts x'; subst hts; rfl
    exact hx _ h_tys x
  rw [hv_in_llbc, hhvs_eq] at htm hshr
  simp only [guardDerefExternOf, ExternFun.ofFnLean, guardDerefSigOf,
    LLBC.FunSig.toSymbolicStub, toSymbolicTy, List.map, List.zip_cons_cons, List.zip_nil_left,
    List.flatMap_cons, List.flatMap_nil, List.append_nil] at htm hshr
  cases htm with
  | cons htm₀ _ =>
    obtain ⟨ℓ_g, hv_in_eq⟩ := tyMatches_shrProj_guard_inv htm₀
    subst hv_in_eq
    simp only [LLBCSharp.IrisWP.llbcShrLeaves] at hshr
    obtain ⟨⟨ρ_s, ℓ_s, F_g, u_g⟩, hs⟩ : ∃ x, i.shrArgs = [x] := by
      cases hs : i.shrArgs with
      | nil => rw [hs] at hshr; simp at hshr
      | cons x tl =>
        rw [hs, LLBCSharp.IrisWP.ShrTokMatch_cons_cons] at hshr
        simp only [LLBCSharp.Ty.hasRef, Bool.false_eq_true, ↓reduceIte,
          LLBCSharp.IrisWP.ShrTokMatch.nil_iff] at hshr
        rw [hshr.2.2.2.2]; exact ⟨x, rfl⟩
    rw [hs, LLBCSharp.IrisWP.ShrTokMatch_cons_cons] at hshr
    rcases hshr with ⟨hρ_eq, hℓ_eq, hsym_branch, _, _⟩
    subst hρ_eq hℓ_eq
    have hbor_g : (LLBCSharp.Ty.adt (mutexGuardSpec 0 τ)).hasBorrows = Bool.true := by
      simp [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows]
    rw [hbor_g] at hsym_branch
    simp only [↓reduceIte] at hsym_branch
    obtain ⟨ρ', shrAux_g, rfl⟩ := symTyMatchesShr_adt_guard_inv ht_nr hsym_branch.1
    let v_g_shr : LLBC.Val :=
      .adtShr (mutexGuardSpec ρ' τ) (.prod (.nat x.1) (.nat x.2)) shrAux_g
    letI := (LLBC.Iris.evalTySem (hlc := hlc) (GF := GF) lp.adtEnv τ).timeless_own
    iintro #Hprog #Hall Hargs Htoks Hwp %calleeEnv %paramBlocks %localBlocks' %retBlock
      %hframe Hret_sz Hret_sl Hblocks
    iclear Hprog Hall
    rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
    obtain ⟨b_g, rfl⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by simpa [hvs_in] using hlen_pb)
    rcases localBlocks' with _ | ⟨b_mp, _ | _⟩
    · simp [guardDerefPLDeclOf] at hlen_lb
    rotate_left 1; · simp [guardDerefPLDeclOf] at hlen_lb
    have h_g : calleeEnv "g" = some b_g := by simpa [guardDerefPLDeclOf] using henv "g"
    have h_mp : calleeEnv "m_ptr" = some b_mp := by simpa [guardDerefPLDeclOf] using henv "m_ptr"
    have h_ret : calleeEnv "ret" = some retBlock := by simpa [guardDerefPLDeclOf] using henv "ret"
    irevert Hargs
    rw [hvs_in, hv_in_llbc]
    dsimp only [List.zip, List.zipWith]
    iintro Hargs
    icases BI.BigSepL.bigSepL_singleton.mp $$ Hargs with ⟨_, Hown0⟩
    icases (UnsafeAutomation.ownVal_borrowShr_elim γt ℓ_s vs_in) $$ Hown0 with
      ⟨%a_g, #Haddr_g, %hvs_eq⟩
    subst hvs_eq
    irevert Htoks
    rw [hs]
    dsimp only [List.map, LLBCSharp.IrisWP.rawShrTokBag, LLBCSharp.IrisWP.rawShrTok]
    iintro ⟨⟨%a_g', Hshr_f, #Haddr_g'⟩, _⟩
    icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr_g Haddr_g' with %ha_g_eq
    subst ha_g_eq
    icases LLBCSharp.IrisWP.shrLoanTokFrac_extract_uniform γt ℓ_s F_g v_g_shr $$ Hshr_f with
      ⟨%q_g, Hshr_tok, Hrem_g⟩
    irevert Hshr_tok
    unfold LLBC.Iris.shrLoanTok
    iintro ⟨%a_g'', #Haddr_g'', Hshr_cells⟩
    icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr_g Haddr_g'' with %ha_g_eq'
    subst ha_g_eq'
    irevert Hshr_cells
    unfold LLBC.Iris.shrValCells
    erw [hadt.2 ρ' τ]
    dsimp only [mutexGuardSemAdtEntry]
    unfold mutexGuardAdtShr
    iintro ⟨%mid, %mgid, %γ_rd, %γ_pk, %γ_sh_lk, %γ_m, %γ_mgshr, %γ_sv, %cid_lk,
      %a_m, %q_m, %u_shr, %hv_cur,
      ⟨%hmv, %hshr_aux, %hshr_plain, %hsend_T, %hsem_T, %hsync_T⟩,
      #Hreg, #Hsv, HI_shr, Ha_g_c, #Hcinv_mg, Ho_mgshr⟩
    injection hmv with hm1 hm2
    injection hm1 with hmid_eq; injection hm2 with hmgid_eq
    subst hmid_eq hmgid_eq hshr_aux
    irevert Hwp
    have hwp_rw : guardDerefFnOf τ hnb name args =
        guardDerefFnOf τ hnb name (cast (congrArg LLBCSharp.EraseTuple h_tys).symm x) := by
      rw [hargs_cast]; rfl
    rw [hwp_rw]
    erw [cast_eq]
    dsimp only [guardDerefFnOf]
    iintro Hwp
    irevert Hblocks
    dsimp only [guardDerefExternOf, ExternFun.ofFnLean, guardDerefPLDeclOf,
      List.map, List.zip, List.zipWith, List.replicate]
    simp only [List.cons_append, List.nil_append]
    rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
    iintro ⟨Hbg_sz, Hbg_sl, Hbmp_sz, Hbmp_sl, _⟩
    iapply LLBC.Iris.fupd_lwp
    irevert Hwp
    have hno_mut_sig : (guardDerefSigOf τ name).toSymbolicStub.hasMutSignature = Bool.false := by
      simp [guardDerefSigOf, LLBC.FunSig.toSymbolicStub,
        LLBCSharp.FunDecl.hasMutSignature, toSymbolicTy, LLBCSharp.Ty.hasMutBorrows,
        LLBC.AdtSpec.hasMutBorrowsIn, LLBC.TyList.hasMutBorrowsIn, mutexGuardSpec, hm_sym, hm_any]
    have hret_eq : eraseTy (toSymbolicTy τ) =
        LLBCSharp.EraseReturn (E := SpecE) (guardDerefSigOf τ name).toSymbolicStub := by
      rw [LLBCSharp.EraseReturn, hno_mut_sig]
      simp [guardDerefSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]
    erw [wpWith_cast_ret _ hret_eq]
    dsimp only [guardDerefCore]
    rw [wpWith_bind_eq]
    iintro Hwp
    imod (wpWith_mutexguard_unpack hm'
        (SpecCall.mk "mutexguard" "deref" [.adt "MutexGuard" (.prod (.nat x.1) (.nat x.2))]
          (some (1, .bot τ)) (.data (eraseTyData (toSymbolicTy τ))))
        rfl
        { Idx := DataVal,
          Pre := fun hv => mutexGuardModel x.2 (1 : _root_.Iris.Qp).half hv,
          Post := fun hv r => iprop(⌜toDataValD (eraseTyData (toSymbolicTy τ)) r = hv⌝ ∗
            mutexGuardModel x.2 (1 : _root_.Iris.Qp).half hv) }
        (by simp [mutexGuardMagicSpec]))
        $$ Hwp with ⟨%hv_spec, Hmg_cli, Hpost_deref⟩
    have hsub_mg : ↑((LLBC.Iris.libSyncN .@ (1 : Nat)) .@ x.2) ⊆ E :=
      CoPset.subseteq_trans (libSyncN_sub_syncN_idx 1 x.2) hsub
    haveI := P_guard_shr_timeless (hlc := hlc) (GF := GF) τ (LLBC.Iris.evalTySem lp.adtEnv τ)
      a_m x.1 x.2 γ_rd γ_pk γ_sh_lk γ_m cid_lk q_m hv_cur
    imod (_root_.Iris.CancelableInvariant.acc hsub_mg) $$ Hcinv_mg Ho_mgshr with
      ⟨Hbody_mg, Ho_mgshr, Hclose_mg⟩
    iunfold P_guard_shr at Hbody_mg
    icases Hbody_mg with ⟨%hv_orig, >%hp_mg, Ho_lk_inv, Ho_m_inv,
      Hmod_inv, #Hreg_inv, >Hmg_inv, Hrd_inv, Hpk_inv⟩
    icases mutexGuardModel_agree $$ Hmg_inv Hmg_cli with %heq_hv
    subst heq_hv
    imod Hclose_mg $$ [Ho_lk_inv Ho_m_inv Hmod_inv Hmg_inv Hrd_inv Hpk_inv] with _
    · inext
      unfold P_guard_shr
      iexists hv_orig
      isplitl []; · ipureintro; exact hp_mg
      iframe Ho_lk_inv Ho_m_inv Hmod_inv Hreg_inv Hmg_inv Hrd_inv Hpk_inv
    have hshr_sym : ShrPlainValTy (toSymbolicTy τ) u_shr hv_cur := by
      apply ShrPlainValTy.to_llbc.mpr; simpa [toLLBCTy_toSymbolicTy] using hshr_plain
    obtain ⟨z_cur, hz_cur⟩ := exists_of_dataValHasTy hshr_sym.valHasType
    ispecialize Hpost_deref $$ %z_cur [Hmg_cli]
    · isplitl []; · ipureintro; exact hz_cur
      · iexact Hmg_cli
    imod Hpost_deref with Hwp_ret
    irevert Hwp_ret; rw [wpWith_ret]; iintro Hfupd_Ψ
    imod Hfupd_Ψ with HΨ
    imodintro
    iapply LLBC.Iris.lwp_of_wp
    dsimp only [guardDerefExternOf, ExternFun.ofFnLean, guardDerefPLDeclOf, guardDerefPLBody]
    icases (PL.Iris.pointsToSlice_singleton ⟨b_g, 0⟩ (.own 1) (.ptr a_g)).mp $$ Hbg_sl with Hbg_c
    icases (PL.Iris.pointsToSlice_singleton ⟨b_mp, 0⟩ (.own 1) .bot).mp $$ Hbmp_sl with Hbmp_c
    icases (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) .bot).mp $$ Hret_sl with Hret_c
    iapply (wp_callWrap_bind (lbs := [b_g, b_mp]) (retBlock := retBlock) (retSz := 1))
    dsimp only [PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval, PL.Iris.toRuntimeOperand,
      PL.Iris.toRuntimePlace]
    rw [h_g, h_mp, h_ret]
    dsimp only
    iapply PL.Iris.wp_seq
    rw [show ((PL.Iris.Expr.val (.val [.ptr ⟨b_mp, 0⟩])).store
          (((PL.Iris.Expr.val (.val [.ptr ⟨b_g, 0⟩])).load 1).load 1)) =
        (PL.Iris.EctxItem.storeR (.val (.val [.ptr ⟨b_mp, 0⟩]))).fillItem
          (((PL.Iris.Expr.val (.val [.ptr ⟨b_g, 0⟩])).load 1).load 1) from rfl]
    iapply (PL.Iris.wp_bind_fillItem (.storeR (.val (.val [.ptr ⟨b_mp, 0⟩]))))
    rw [show (((PL.Iris.Expr.val (.val [.ptr ⟨b_g, 0⟩])).load 1).load 1) =
        (PL.Iris.EctxItem.load 1).fillItem
          ((PL.Iris.Expr.val (.val [.ptr ⟨b_g, 0⟩])).load 1) from rfl]
    iapply (PL.Iris.wp_bind_fillItem (.load 1))
    iapply (PL.Iris.wp_load_cell (addr := ⟨b_g, 0⟩) (dq := .own 1) (c := .ptr a_g)) $$ Hbg_c
    iintro !> Hbg_c
    dsimp only [PL.Iris.EctxItem.fillItem]
    iapply (PL.Iris.wp_load_cell (addr := a_g) (dq := .own q_g) (c := .ptr a_m)) $$ Ha_g_c
    iintro !> Ha_g_c
    iapply (PL.Iris.wp_store_cell (addr := ⟨b_mp, 0⟩) (old_c := .bot) (c := .ptr a_m)) $$ Hbmp_c
    iintro !> Hbmp_c
    dsimp only [PL.Iris.RtVal.unit]
    iintro !>
    imod (LLBC.Iris.loanAddrTok_alloc (a_m.shift 1)) with ⟨%ℓ_ret, #Haddr_ret⟩
    pl_steps
    -- Split `HI_shr` into `HI_shr_out` (`q_g.half`) and `HI_shr_keep` (`q_g.half`)
    irevert HI_shr
    rw [← _root_.Iris.Qp.half_add_half q_g]
    iintro HI_shr
    icases ((LLBC.Iris.evalTySem lp.adtEnv τ).fractional_shr γt (a_m.shift 1) u_shr).fractional
        q_g.half q_g.half |>.mp $$ HI_shr with ⟨HI_shr_keep, HI_shr_out⟩
    ihave Hshr_cells_out : LLBC.Iris.shrValCells (GF := GF) γt q_g.half (a_m.shift 1) u_shr $$
        [HI_shr_out]
    · iapply (LLBC.Iris.evalTySem_shr_iff_shrValCells hshr_plain).mp $$ HI_shr_out
    let F_ret : LLBCSharp.IrisWP.PosFrac := LLBCSharp.IrisWP.PosFrac.const q_g.half
    ihave Hshr_loan_out : LLBCSharp.IrisWP.shrLoanTokFrac (GF := GF) γt ℓ_ret
        F_ret.toShrFrac u_shr $$ [Hshr_cells_out]
    · rw [LLBCSharp.IrisWP.PosFrac.const_toShrFrac]
      iapply (LLBCSharp.IrisWP.shrLoanTokFrac_const_equiv γt ℓ_ret q_g.half u_shr).mpr
      unfold LLBC.Iris.shrLoanTok
      iexists (a_m.shift 1)
      iframe Haddr_ret Hshr_cells_out
    have htm_ret : TyMatchesLLBC (guardDerefSigOf τ name).toSymbolicStub.retTy
        (.borrowShr ℓ_ret) hv_cur :=
      .shr hnb
    have hproj_sig : (guardDerefSigOf τ name).toSymbolicStub.hasProjSig = Bool.true := by
      simp [guardDerefSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasProjSig,
        LLBCSharp.Ty.hasProjTy, LLBCSharp.Ty.hasBorrows, toSymbolicTy, mutexGuardSpec,
        LLBC.AdtSpec.hasBorrows]
    have hreg10 : (guardDerefSigOf τ name).toSymbolicStub.regions = [1, 0] := rfl
    ihave h_reclaim :
        (LLBCSharp.IrisWP.rawShrTokBag γt [(ℓ_ret, F_ret.toShrFrac, u_shr)] ={E}=∗
          LLBCSharp.IrisWP.rawShrTokBag γt [(ℓ_s, F_g.toShrFrac, v_g_shr)]) $$
        [HI_shr_keep Ha_g_c Ho_mgshr Hrem_g]
    · iintro Hbag_out
      irevert Hbag_out
      dsimp only [LLBCSharp.IrisWP.rawShrTokBag, LLBCSharp.IrisWP.rawShrTok]
      iintro ⟨⟨%a_ret', Hloan_out, _⟩, _⟩
      have Hloan_out' :
          LLBCSharp.IrisWP.shrLoanTokFrac (GF := GF) γt ℓ_ret F_ret.toShrFrac u_shr ⊢
            ∃ a_out', (ℓ_ret ↦addr a_out') ∗ LLBC.Iris.shrValCells γt q_g.half a_out' u_shr := by
        rw [LLBCSharp.IrisWP.PosFrac.const_toShrFrac]
        exact (LLBCSharp.IrisWP.shrLoanTokFrac_const_equiv γt ℓ_ret q_g.half u_shr).mp
      icases Hloan_out' $$ Hloan_out with ⟨%a_ret'', #Haddr_ret'', Hcells_ret⟩
      icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr_ret Haddr_ret'' with %ha_ret_eq
      subst ha_ret_eq
      ihave HI_shr_back : (LLBC.Iris.evalTySem lp.adtEnv τ).shr γt q_g.half (a_m.shift 1) u_shr $$
          [Hcells_ret]
      · iapply (LLBC.Iris.evalTySem_shr_iff_shrValCells hshr_plain).mpr $$ Hcells_ret
      icases ((LLBC.Iris.evalTySem lp.adtEnv τ).fractional_shr γt (a_m.shift 1) u_shr).fractional
          q_g.half q_g.half |>.mpr $$ [HI_shr_keep HI_shr_back] with HI_shr_full
      · iframe HI_shr_keep HI_shr_back
      irevert HI_shr_full
      rw [_root_.Iris.Qp.half_add_half q_g]
      iintro HI_shr_full
      ihave Htok_in : LLBCSharp.IrisWP.shrLoanTokFrac γt ℓ_s F_g.toShrFrac v_g_shr $$
          [HI_shr_full Ha_g_c Ho_mgshr Hrem_g]
      · iapply Hrem_g
        iexists a_g
        isplitl []; · iexact Haddr_g
        iexists x.1, x.2, γ_rd, γ_pk, γ_sh_lk, γ_m, γ_mgshr, γ_sv, cid_lk,
          a_m, q_m, u_shr, hv_cur
        isplitl []; · ipureintro; exact ⟨rfl, rfl, hshr_plain, hsend_T, hsem_T, hsync_T⟩
        iframe Hreg Hsv HI_shr_full Ha_g_c Hcinv_mg Ho_mgshr
      imodintro
      isplitl [Htok_in]; · iexists a_g; iframe Htok_in Haddr_g
      · ipureintro; trivial
    unfold LLBCSharp.IrisWP.funSpecPost
    rw [hi_fd]
    dsimp only [guardDerefExternOf, ExternFun.ofFnLean]
    simp only [hno_mut_sig, hproj_sig, Bool.false_eq_true, ↓reduceIte]
    iexists (.borrowShr ℓ_ret), hv_cur, [], [(1, ℓ_ret, F_ret, u_shr)]
    isplitl []
    · ipureintro
      refine ⟨by rfl, rfl, rfl, by rfl, htm_ret, rfl, ?_⟩
      simp only [guardDerefSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        LLBCSharp.IrisWP.llbcShrLeaves]
      rw [LLBCSharp.IrisWP.ShrTokMatch_cons_cons]
      simp [hnb, LLBCSharp.Ty.hasRef_eq_false_of_hasBorrows_false hnb,
        hshr_sym, hshr_sym.sizeof_eq]
    isplitl []
    · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
      isplitl []
      · iexists (a_m.shift 1); iframe Haddr_ret; ipureintro; rfl
      · ipureintro; trivial
    isplitl [Hshr_loan_out]
    · dsimp only [List.map, LLBCSharp.IrisWP.rawShrTokBag, LLBCSharp.IrisWP.rawShrTok]
      isplitl [Hshr_loan_out]; · iexists (a_m.shift 1); iframe Hshr_loan_out Haddr_ret
      · ipureintro; trivial
    isplitl [HΨ]
    · have hwrap := UnsafeAutomation.wrapReturnData_eq_of_noMut (E := SpecE) (guardDerefSigOf τ name).toSymbolicStub
          hno_mut_sig (dataToEraseTy (toSymbolicTy τ) z_cur)
      dsimp only [guardDerefSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, toDataVal] at hwrap
      rw [toDataVal_dataToEraseTy, hz_cur] at hwrap
      irevert HΨ; erw [hwrap]; iintro $
    · rw [hreg10]
      dsimp only [List.map, List.zip, List.zipWith]
      iapply BI.BigSepL.bigSepL_cons.mpr
      isplitr []
      · -- Region `1`: `shrIn = [(ℓ_ret, F_ret.toShrFrac, u_shr)]`, `shrOut = [(ℓ_s, F_g.toShrFrac, v_g_shr)]`
        rw [hv_in_llbc, hs]
        dsimp only [guardDerefSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          LLBC.FunSig.emitBack, Bool.not_false,
          List.map, List.zipWith, List.flatten]
        simp [LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.llbcMutProjSlotsAt,
          LLBCSharp.IrisWP.adtShrSlotsAt, LLBCSharp.IrisWP.llbcBorrowsOutListAt,
          LLBCSharp.IrisWP.llbcBorrowsOutAt, LLBCSharp.IrisWP.shrTokAt,
          mutexGuardSpec]
        unfold LLBCSharp.IrisWP.ConcreteAbsInterpProjG
        isplit
        · iintro _ ⟨Hbag_in, _⟩
          imod h_reclaim $$ Hbag_in with Hbag_out
          imodintro
          isplitl [Hbag_out]; · iexact Hbag_out
          · unfold LLBCSharp.IrisWP.concreteProjShr; exact BI.true_intro
        · iintro %loanHVs %Φ_panic %Ψ %hlen_lh Hwp_u ⟨_, _, Hbag_in, _⟩
          have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen_lh)
          subst hnil
          irevert Hwp_u
          dsimp only [LLBCSharp.IrisWP.unitBackITree]
          unfold wpMWith
          rw [wpWith_ret]
          iintro Hfupd_Ψ; imod Hfupd_Ψ with HΨ_u
          imod h_reclaim $$ Hbag_in with Hbag_out
          imodintro
          iexists []; isplitl []; · ipureintro; rfl
          iframe HΨ_u Hbag_out
          isplitl []; · unfold LLBCSharp.IrisWP.concreteAbsMutOutputs; simp only [List.length, List.take]; ipureintro; trivial
          isplitl []; · unfold LLBCSharp.IrisWP.concreteProjMut; simp only [List.length, List.drop]; ipureintro; trivial
          · unfold LLBCSharp.IrisWP.concreteProjShr; exact BI.true_intro
      · -- Region `0`: all slot lists `[]`
        iapply BI.BigSepL.bigSepL_singleton.mpr
        rw [hv_in_llbc, hs]
        dsimp only [guardDerefSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          LLBC.FunSig.emitBack, Bool.not_false,
          List.map, List.zipWith, List.flatten]
        simp [LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.llbcMutProjSlotsAt,
          LLBCSharp.IrisWP.adtShrSlotsAt, LLBCSharp.IrisWP.llbcBorrowsOutListAt,
          LLBCSharp.IrisWP.llbcBorrowsOutAt, LLBCSharp.IrisWP.shrTokAt,
          mutexGuardSpec]
        unfold LLBCSharp.IrisWP.ConcreteAbsInterpProjG
        isplit
        · iintro _ _; imodintro
          isplitl []; · unfold LLBCSharp.IrisWP.rawShrTokBag; ipureintro; trivial
          · unfold LLBCSharp.IrisWP.concreteProjShr; exact BI.true_intro
        · iintro %loanHVs %Φ_panic %Ψ %hlen_lh Hwp_u _
          have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen_lh)
          subst hnil
          irevert Hwp_u
          dsimp only [LLBCSharp.IrisWP.unitBackITree]
          unfold wpMWith
          rw [wpWith_ret]
          iintro Hfupd_Ψ; imod Hfupd_Ψ with HΨ_u; imodintro
          iexists []; isplitl []; · ipureintro; rfl
          iframe HΨ_u
          isplitl []; · unfold LLBCSharp.IrisWP.concreteAbsMutOutputs; simp only [List.length, List.take]; ipureintro; trivial
          isplitl []; · unfold LLBCSharp.IrisWP.concreteProjMut; simp only [List.length, List.drop]; ipureintro; trivial
          isplitl []; · unfold LLBCSharp.IrisWP.rawShrTokBag; ipureintro; trivial
          · unfold LLBCSharp.IrisWP.concreteProjShr; exact BI.true_intro

end MutexExterns

/-! ## Section 5: Flagship Clients & End-to-End `PL` `.NotStuck` Adequacy -/

section Clients1And2

def mgExternFuns : List (ExternFunNested SpecE) :=
  [ (mutex3NewExternOf .int "mutex_new").toNested,
    (mutex3IntoInnerExternOf .int "mutex_into_inner").toNested,
    (mutex3LockExternOf .int rfl "mutex_lock").toNested,
    guardDerefMutExternOf .int rfl "guard_deref_mut",
    (guardDerefExternOf .int rfl "guard_deref").toNested,
    (guardDropExternOf .int rfl "guard_drop").toNested ]

theorem mgExternFuns_wf : ∀ ef ∈ mgExternFuns, ef.WellFormed := by
  intro ef hef
  simp only [mgExternFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
  rcases hef with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ExternFun.toNested_wellFormed (mutex3NewExtern_wf .int "mutex_new") (by decide)
  · exact ExternFun.toNested_wellFormed (mutex3IntoInnerExtern_wf .int "mutex_into_inner") (by decide)
  · exact ExternFun.toNested_wellFormed (mutex3LockExtern_wf .int rfl "mutex_lock") (by decide)
  · exact guardDerefMutExtern_wf .int rfl "guard_deref_mut"
  · exact ExternFun.toNested_wellFormed (guardDerefExtern_wf .int rfl "guard_deref") (by decide)
  · exact ExternFun.toNested_wellFormed (guardDropExtern_wf .int rfl "guard_drop") (by decide)

noncomputable def mgExternFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv (mgExternFuns.map fun ef => (ef.sig.name, ef.fSem)) fun _ => none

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
      assert_ MG_C.copied,
      call MG_U1 "guard_drop" [MG_G1.moved],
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

#compile_llbc (eff := SpecE)
  (fnEnv := mgExternFnEnv)
  mgSymProg
  (LLBCSharp.toSymbolicFunDecl forgetGuardHelperDecl)

noncomputable def mgClientFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [("forget_guard", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl forgetGuardHelperDecl) forget_guard)]
    mgExternFnEnv

#compile_llbc (eff := SpecE)
  (fnEnv := mgClientFnEnv)
  mgSymProg
  (LLBCSharp.toSymbolicFunDecl mutexGuardMainDecl)

#compile_llbc (eff := SpecE)
  (fnEnv := mgClientFnEnv)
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

private theorem mgExternFnEnv_new :
    mgExternFnEnv "mutex_new" = some (mutex3NewExternOf .int "mutex_new").fSem := rfl
private theorem mgExternFnEnv_into_inner :
    mgExternFnEnv "mutex_into_inner" = some (mutex3IntoInnerExternOf .int "mutex_into_inner").fSem := rfl
private theorem mgExternFnEnv_lock :
    mgExternFnEnv "mutex_lock" = some (mutex3LockExternOf .int rfl "mutex_lock").fSem := rfl
private theorem mgExternFnEnv_deref_mut :
    mgExternFnEnv "guard_deref_mut" = some (guardDerefMutExternOf .int rfl "guard_deref_mut").fSem := rfl
private theorem mgExternFnEnv_deref :
    mgExternFnEnv "guard_deref" = some (guardDerefExternOf .int rfl "guard_deref").fSem := rfl
private theorem mgExternFnEnv_drop :
    mgExternFnEnv "guard_drop" = some (guardDropExternOf .int rfl "guard_drop").fSem := rfl
private theorem mgClientFnEnv_new :
    mgClientFnEnv "mutex_new" = some (mutex3NewExternOf .int "mutex_new").fSem := rfl
private theorem mgClientFnEnv_into_inner :
    mgClientFnEnv "mutex_into_inner" = some (mutex3IntoInnerExternOf .int "mutex_into_inner").fSem := rfl
private theorem mgClientFnEnv_lock :
    mgClientFnEnv "mutex_lock" = some (mutex3LockExternOf .int rfl "mutex_lock").fSem := rfl
private theorem mgClientFnEnv_deref_mut :
    mgClientFnEnv "guard_deref_mut" = some (guardDerefMutExternOf .int rfl "guard_deref_mut").fSem := rfl
private theorem mgClientFnEnv_deref :
    mgClientFnEnv "guard_deref" = some (guardDerefExternOf .int rfl "guard_deref").fSem := rfl
private theorem mgClientFnEnv_drop :
    mgClientFnEnv "guard_drop" = some (guardDropExternOf .int rfl "guard_drop").fSem := rfl
private theorem mgClientFnEnv_forget_guard :
    mgClientFnEnv "forget_guard" =
      some (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl forgetGuardHelperDecl) forget_guard) := rfl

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

private theorem wp_guard_mut_enter_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (mid mgid : Nat) (hv_cur : LLBCSharp.DataVal) :
    ⊢@{IProp GF}
      mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur -∗
      wpWith MSpec M Φ_panic
        (SpecE.call "mutexguard" "mut_enter" [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))]
          (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
        (fun r => iprop(⌜LLBC.toDataValD (eraseTyData (toSymbolicTy τ)) r = hv_cur⌝)) := by
  iintro Hmg
  dsimp only [SpecE.call]
  rw [wpWith_trigger_inr (E := SpecE)]
  iapply (hm.2 _ M _ (rfl : _ = "mutexguard"))
  simp only [MagicSpecs.ofHoare, mutexGuardMagicSpec]
  imodintro; iexists hv_cur
  isplitl [Hmg]; · iexact Hmg
  · iintro %r %hr; imodintro; ipureintro; exact hr

private theorem wp_guard_mut_exit_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (mid mgid : Nat) (hv_new : LLBCSharp.DataVal) :
    ⊢@{IProp GF}
      wpWith MSpec M Φ_panic
        (SpecE.call "mutexguard" "mut_exit"
          [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid)), hv_new] (.data .unit) none)
        (fun _ : Unit => mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_new) := by
  dsimp only [SpecE.call]
  rw [wpWith_trigger_inr (E := SpecE)]
  iapply (hm.2 _ M _ (rfl : _ = "mutexguard"))
  simp only [MagicSpecs.ofHoare, mutexGuardMagicSpec]
  imodintro; iexists ()
  isplitl []; · ipureintro; trivial
  · iintro %_ Hmg'; imodintro; iexact Hmg'

private theorem wp_guard_deref_call_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (mid mgid : Nat) (hv_cur : LLBCSharp.DataVal) :
    ⊢@{IProp GF}
      mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur -∗
      wpWith MSpec M Φ_panic
        (SpecE.call "mutexguard" "deref" [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))]
          (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
        (fun r => iprop(⌜LLBC.toDataValD (eraseTyData (toSymbolicTy τ)) r = hv_cur⌝ ∗
          mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur)) := by
  iintro Hmg
  dsimp only [SpecE.call]
  rw [wpWith_trigger_inr (E := SpecE)]
  iapply (hm.2 _ M _ (rfl : _ = "mutexguard"))
  simp only [MagicSpecs.ofHoare, mutexGuardMagicSpec]
  imodintro; iexists hv_cur
  isplitl [Hmg]; · iexact Hmg
  · iintro %r ⟨%hr, Hmg'⟩
    imodintro
    isplitl []
    · ipureintro; exact hr
    · iexact Hmg'

private theorem wp_guard_drop_call_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (mid mgid : Nat) (hv_cur : LLBCSharp.DataVal) :
    ⊢@{IProp GF}
      mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur -∗
      mutexGuardCinvTok τ mid mgid -∗
      wpWith MSpec M Φ_panic
        (SpecE.call "mutexguard" "drop" [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))]
          (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
        (fun r => iprop(⌜LLBC.toDataValD (eraseTyData (toSymbolicTy τ)) r = hv_cur⌝)) := by
  iintro Hmg Htok
  dsimp only [SpecE.call]
  rw [wpWith_trigger_inr (E := SpecE)]
  iapply (hm.2 _ M _ (rfl : _ = "mutexguard"))
  simp only [MagicSpecs.ofHoare, mutexGuardMagicSpec]
  imodintro; iexists hv_cur
  isplitl [Hmg Htok]; · iframe Hmg Htok
  · iintro %r %hr; imodintro; ipureintro; exact hr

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
  have hdt_int : ∀ z : Int, LLBCSharp.DataValHasTy (LLBCSharp.toDataVal (toSymbolicTy .int) z)
      (LLBCSharp.eraseTyData (toSymbolicTy .int)) := by
    intro z; simp [toSymbolicTy, LLBCSharp.toDataVal]; constructor
  have hdt_lit : ∀ z : Int, LLBCSharp.DataValHasTy (.lit (.int z))
      (LLBCSharp.eraseTyData (toSymbolicTy .int)) := by
    intro z; simp [toSymbolicTy]; constructor
  ihave #Hdt10 : ⌜LLBCSharp.DataValHasTy (LLBCSharp.toDataVal (toSymbolicTy .int) (10 : Int))
      (LLBCSharp.eraseTyData (toSymbolicTy .int))⌝ $$ []
  · ipureintro; exact hdt_int 10
  ihave #Hdt15 : ⌜LLBCSharp.DataValHasTy (LLBCSharp.toDataVal (toSymbolicTy .int) (15 : Int))
      (LLBCSharp.eraseTyData (toSymbolicTy .int))⌝ $$ []
  · ipureintro; exact hdt_int 15
  ihave #Hdt42 : ⌜LLBCSharp.DataValHasTy (LLBCSharp.toDataVal (toSymbolicTy .int) (42 : Int))
      (LLBCSharp.eraseTyData (toSymbolicTy .int))⌝ $$ []
  · ipureintro; exact hdt_int 42
  ihave #Hdt42_lit : ⌜LLBCSharp.DataValHasTy (.lit (.int 42))
      (LLBCSharp.eraseTyData (toSymbolicTy .int))⌝ $$ []
  · ipureintro; exact hdt_lit 42
  unfold LeanDev.ITree.Iris.wp
  dsimp only [mutex_guard_main]
  -- 1. `mutex_new(10)`
  itree_steps
  wp_bind
  wp_apply (wp_mutex3_new_trigger hm .int (10 : Int)) $$ Hdt10
  iintro %mid ⟨Hmod, Hlf⟩
  itree_steps
  -- 2. `mutex_lock` #1 (`lock_enter` + `mutexguard.new`)
  wp_bind
  wp_apply (wp_mutex3_lock_enter_trigger hm .int mid (LLBCSharp.toDataVal (toSymbolicTy .int) (10 : Int))) $$ Hdt10 Hmod Hlf
  iintro %z0 ⟨%hz0, Hlf1⟩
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
  -- 3. `guard_deref_mut` #1 (`10 + 5 = 15`)
  wp_bind
  wp_apply (wp_guard_mut_enter_trigger hm .int mid1 mgid1 (LLBCSharp.toDataVal (toSymbolicTy .int) (10 : Int))) $$ Hmg1
  iintro %z1 %hz1
  have hz1_val : dataToEraseTy (toSymbolicTy .int) z1 =
      (show eraseTy (toSymbolicTy .int) from (10 : Int)) := by
    dsimp only [toSymbolicTy, LLBCSharp.toDataVal, LLBCSharp.toDataValD,
      LLBCSharp.eraseTyData, dataToEraseTy] at hz1 ⊢
    injection hz1 with h1; injection h1
  itree_steps
  erw [hz1_val]
  wp_bind
  wp_apply (wp_guard_mut_exit_trigger hm mid1 mgid1
    (LLBC.toDataValD (LLBCSharp.eraseTyData (toSymbolicTy .int)) ((10 : Int) + 5)))
  iintro %_ Hmg1'
  irevert Hmg1'
  rw [show LLBC.toDataValD (LLBCSharp.eraseTyData (toSymbolicTy .int)) ((10 : Int) + 5) =
      LLBCSharp.toDataVal (toSymbolicTy .int) (15 : Int) by rfl]
  iintro Hmg1'
  itree_steps
  -- 4. `guard_deref` (`assert == 15`)
  wp_bind
  wp_apply (wp_guard_deref_call_trigger hm .int mid1 mgid1 (LLBCSharp.toDataVal (toSymbolicTy .int) (15 : Int))) $$ Hmg1'
  iintro %z1d ⟨%hz1d, Hmg1''⟩
  have hz1d_val : dataToEraseTy (toSymbolicTy .int) z1d =
      (show eraseTy (toSymbolicTy .int) from (15 : Int)) := by
    dsimp only [toSymbolicTy, LLBCSharp.toDataVal, LLBCSharp.toDataValD,
      LLBCSharp.eraseTyData, dataToEraseTy] at hz1d ⊢
    injection hz1d with h1; injection h1
  itree_steps
  erw [hz1d_val]
  itree_steps
  -- 5. `guard_drop` #1 (`mutexguard.drop` + `mutex3.lock_exit`)
  wp_bind
  wp_apply (wp_guard_drop_call_trigger hm .int mid1 mgid1 (LLBCSharp.toDataVal (toSymbolicTy .int) (15 : Int))) $$ Hmg1'' Htok1
  iintro %z1_drop %hz1_drop
  have hhv1 : LLBCSharp.toDataVal (toSymbolicTy .int) (dataToEraseTy (toSymbolicTy .int) z1_drop) =
      LLBCSharp.toDataVal (toSymbolicTy .int) (15 : Int) := by
    rw [toDataVal_dataToEraseTy]; exact hz1_drop
  itree_steps
  erw [hhv1]
  wp_bind
  wp_apply (wp_mutex3_lock_exit_trigger hm .int mid1 (LLBCSharp.toDataVal (toSymbolicTy .int) (15 : Int))) $$ Hdt15 Hlf1
  iintro %_ ⟨Hmod15, Hlf15⟩
  itree_steps
  -- 6. `mutex_lock` #2
  wp_bind
  wp_apply (wp_mutex3_lock_enter_trigger hm .int mid1 (LLBCSharp.toDataVal (toSymbolicTy .int) (15 : Int))) $$ Hdt15 Hmod15 Hlf15
  iintro %z1_lk ⟨%hz1_lk, Hlf2⟩
  have hhv1_lk : LLBCSharp.toDataVal (toSymbolicTy .int) (dataToEraseTy (toSymbolicTy .int) z1_lk) =
      LLBCSharp.toDataVal (toSymbolicTy .int) (15 : Int) := by
    rw [toDataVal_dataToEraseTy]; exact hz1_lk
  itree_steps
  erw [hhv1_lk]
  wp_bind
  wp_apply (wp_mutexguard_new_trigger hm .int mid1 (LLBCSharp.toDataVal (toSymbolicTy .int) (15 : Int)))
  iintro %p2 ⟨%hp2, Hmg2, Htok2⟩
  rcases p2 with ⟨mid2, mgid2⟩
  dsimp only at hp2; subst hp2
  itree_steps
  -- 7. `guard_deref_mut` #2 (`15 + 27 = 42`)
  wp_bind
  wp_apply (wp_guard_mut_enter_trigger hm .int mid2 mgid2 (LLBCSharp.toDataVal (toSymbolicTy .int) (15 : Int))) $$ Hmg2
  iintro %z2 %hz2
  have hz2_val : dataToEraseTy (toSymbolicTy .int) z2 =
      (show eraseTy (toSymbolicTy .int) from (15 : Int)) := by
    dsimp only [toSymbolicTy, LLBCSharp.toDataVal, LLBCSharp.toDataValD,
      LLBCSharp.eraseTyData, dataToEraseTy] at hz2 ⊢
    injection hz2 with h1; injection h1
  itree_steps
  erw [hz2_val]
  wp_bind
  wp_apply (wp_guard_mut_exit_trigger hm mid2 mgid2
    (LLBC.toDataValD (LLBCSharp.eraseTyData (toSymbolicTy .int)) ((15 : Int) + 27)))
  iintro %_ Hmg2'
  irevert Hmg2'
  rw [show LLBC.toDataValD (LLBCSharp.eraseTyData (toSymbolicTy .int)) ((15 : Int) + 27) =
      LLBCSharp.toDataVal (toSymbolicTy .int) (42 : Int) by rfl]
  iintro Hmg2'
  itree_steps
  -- 8. `guard_drop` #2
  wp_bind
  wp_apply (wp_guard_drop_call_trigger hm .int mid2 mgid2 (LLBCSharp.toDataVal (toSymbolicTy .int) (42 : Int))) $$ Hmg2' Htok2
  iintro %z2_drop %hz2_drop
  have hhv2 : LLBCSharp.toDataVal (toSymbolicTy .int) (dataToEraseTy (toSymbolicTy .int) z2_drop) =
      LLBCSharp.toDataVal (toSymbolicTy .int) (42 : Int) := by
    rw [toDataVal_dataToEraseTy]; exact hz2_drop
  itree_steps
  erw [hhv2]
  wp_bind
  wp_apply (wp_mutex3_lock_exit_trigger hm .int mid2 (LLBCSharp.toDataVal (toSymbolicTy .int) (42 : Int))) $$ Hdt42 Hlf2
  iintro %_ ⟨Hmod42, Hlf42⟩
  itree_steps
  -- 9. `mutex_into_inner` (`Unlocked`, `assert == 42`)
  irevert Hmod42
  rw [show LLBCSharp.toDataVal (toSymbolicTy .int) (42 : Int) = .lit (.int 42) from rfl]
  iintro Hmod42
  wp_bind
  wp_apply (wp_mutex3_into_inner_unlocked_trigger hm .int mid2 (.lit (.int 42))) $$ Hdt42_lit Hmod42 Hlf42
  iintro %z_fin %hz_fin
  have hz_fin_val : dataToEraseTy (toSymbolicTy .int) z_fin =
      (show eraseTy (toSymbolicTy .int) from (42 : Int)) := by
    dsimp only [toSymbolicTy, LLBCSharp.toDataValD, LLBCSharp.eraseTyData, dataToEraseTy] at hz_fin ⊢
    injection hz_fin with h1; injection h1
  itree_steps
  erw [hz_fin_val]
  itree_steps
  exact BI.true_intro

private theorem wp_forget_guard_main {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF] (γt : LLBC.ThreadId) :
    ⊢@{IProp GF} wp (mutexGuardAllMagicSpecs (hlc := hlc) (GF := GF) γt) ⊤
      (forget_guard_main ()) (fun r => iprop(⌜r = ()⌝)) := by
  let hm := mutexGuardMagicSpecsIn_self (hlc := hlc) (GF := GF) γt
  have hdt_int : ∀ z : Int, LLBCSharp.DataValHasTy (LLBCSharp.toDataVal (toSymbolicTy .int) z)
      (LLBCSharp.eraseTyData (toSymbolicTy .int)) := by
    intro z; simp [toSymbolicTy, LLBCSharp.toDataVal]; constructor
  have hdt_lit : ∀ z : Int, LLBCSharp.DataValHasTy (.lit (.int z))
      (LLBCSharp.eraseTyData (toSymbolicTy .int)) := by
    intro z; simp [toSymbolicTy]; constructor
  ihave #Hdt10 : ⌜LLBCSharp.DataValHasTy (LLBCSharp.toDataVal (toSymbolicTy .int) (10 : Int))
      (LLBCSharp.eraseTyData (toSymbolicTy .int))⌝ $$ []
  · ipureintro; exact hdt_int 10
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
      (show eraseTy (toSymbolicTy .int) from (10 : Int)) := by
    dsimp only [toSymbolicTy, LLBCSharp.toDataVal, LLBCSharp.toDataValD,
      LLBCSharp.eraseTyData, dataToEraseTy] at hz1 ⊢
    injection hz1 with h1; injection h1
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
      (show eraseTy (toSymbolicTy .int) from (42 : Int)) := by
    dsimp only [toSymbolicTy, LLBCSharp.toDataValD, LLBCSharp.eraseTyData, dataToEraseTy] at hz_fin ⊢
    injection hz_fin with h1; injection h1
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
  have hm := hasMutexGuardMagicSpecs_self (hlc := .hasLC) (GF := MutexGuardS)
  have hnd : (mgLinkedProg.allSigs.map (·.name)).Nodup := by decide
  simp only [mgLinkedProg, mgExternFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
  rcases hef with rfl | rfl | rfl | rfl | rfl | rfl
  · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
      (by simp [mgLinkedProg, mgExternFuns]) ?_
    exact mutex3New_externFnBodySound hadt .int rfl rfl rfl hm
  · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
      (by simp [mgLinkedProg, mgExternFuns]) ?_
    exact mutex3IntoInner_externFnBodySound hadt .int rfl rfl hm
  · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
      (by simp [mgLinkedProg, mgExternFuns]) ?_
    exact mutex3Lock_externFnBodySound hadt .int rfl rfl hm
  · exact guardDerefMut_externFnBodySoundNested hadt .int rfl rfl rfl (fun _ => rfl) rfl hm
  · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
      (by simp [mgLinkedProg, mgExternFuns]) ?_
    exact guardDeref_externFnBodySound hadt .int rfl rfl rfl hm
  · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
      (by simp [mgLinkedProg, mgExternFuns]) ?_
    exact guardDrop_externFnBodySound hadt .int rfl rfl rfl hm

private theorem mgLinkedProg_safeFuns_wf :
    ∀ fd ∈ mgLinkedProg.safeFuns,
      funDeclNestedSigWF fd.toSymbolicFunDecl = Bool.true := by
  intro fd hfd
  simp only [mgLinkedProg, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    _root_.or_false] at hfd
  rcases hfd with rfl | rfl | rfl <;> decide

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
  safeFnBodySoundNestedProp_of_stage1b MSpecs
    (fun ef hef => mgExternFuns_wf ef hef)
    mgLinkedProg_safeFuns_wf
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
    (by decide)
    (fun ef hef => mgExternFuns_wf ef hef)
    mgLinkedProg_borrow_checks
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
          ITree.bind (mutex_guard_main ()) (fun () => .ret (.lit .unit, [])) :=
      wrapFnToSem_nil_unit_eq rfl rfl rfl HEq.rfl
    rw [hwrap]; unfold LeanDev.ITree.Iris.wp; rw [wpWith_bind_eq]
    simp only [wpWith_ret]
    ihave Hwp := @wp_mutex_guard_main .hasLC MutexGuardS (lpNestedGS mgLinkedProg) instMG γt
    iapply (wpWith_wand (MSpecs := MSpecs γt) (M := ⊤)) $$ [] Hwp
    iintro %r %hr; subst hr; imodintro; ipureintro; trivial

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
    (by decide)
    (fun ef hef => mgExternFuns_wf ef hef)
    mgLinkedProg_borrow_checks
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
          ITree.bind (forget_guard_main ()) (fun () => .ret (.lit .unit, [])) :=
      wrapFnToSem_nil_unit_eq rfl rfl rfl HEq.rfl
    rw [hwrap]; unfold LeanDev.ITree.Iris.wp; rw [wpWith_bind_eq]
    simp only [wpWith_ret]
    ihave Hwp := @wp_forget_guard_main .hasLC MutexGuardS (lpNestedGS mgLinkedProg) instMG γt
    iapply (wpWith_wand (MSpecs := MSpecs γt) (M := ⊤)) $$ [] Hwp
    iintro %r %hr; subst hr; imodintro; ipureintro; trivial

end Clients1And2

/-! ## Section 6: Client 3 — `Arc<Mutex<Int>>` + `spawn` + `JoinUnit` (`130`) -/

section Client3ArcSpawn

open LeanDev.LLBC.ArcLib hiding NatMapF

/-! ### Ghost State (`ContribF`, `JUnitRegF`, `JUnitChanF`, `AmgS`) -/

abbrev ContribF : _root_.Iris.COFE.OFunctorPre :=
  _root_.Iris.constOF (_root_.Iris.DFracAgree.DFracAgreeR (_root_.Iris.DiscreteO Int))

abbrev JUnitRegF : _root_.Iris.COFE.OFunctorPre :=
  _root_.Iris.constOF (_root_.Iris.Agree (_root_.Iris.DiscreteO (PL.BlockId × _root_.Iris.GName)))

abbrev JUnitChanF : _root_.Iris.COFE.OFunctorPre :=
  _root_.Iris.constOF
    (Prod
      (Option (_root_.Iris.Excl (_root_.Iris.DiscreteO Unit)))
      (Option (_root_.Iris.Csum
        (_root_.Iris.Excl (_root_.Iris.DiscreteO Unit))
        (_root_.Iris.Agree (_root_.Iris.DiscreteO Bool)))))

class AmgGpreS (GF : BundledGFunctors) where
  contribElem   : _root_.Iris.ElemG GF ContribF
  junitRegElem  : _root_.Iris.ElemG GF JUnitRegF
  junitChanElem : _root_.Iris.ElemG GF JUnitChanF

attribute [reducible, instance] AmgGpreS.contribElem
attribute [reducible, instance] AmgGpreS.junitRegElem
attribute [reducible, instance] AmgGpreS.junitChanElem

def AmgS : BundledGFunctors :=
  extendLLBCS
    [⟨MutexGuardRdF⟩, ⟨MutexParkF⟩, ⟨Mutex3StateF⟩, ⟨MutexGuardStateF⟩, ⟨MutexGuardShrValF⟩,
     ⟨ArcRegF⟩, ⟨ArcCloneMapF⟩, ⟨ArcDerefMapF⟩, ⟨ArcDeadF⟩,
     ⟨JUnitRegF⟩, ⟨JUnitChanF⟩, ⟨ContribF⟩]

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

instance instAmgGpreS_AmgS : AmgGpreS AmgS where
  junitRegElem  := ⟨22, rfl⟩
  junitChanElem := ⟨23, rfl⟩
  contribElem   := ⟨24, rfl⟩

class AmgAllGpreS (GF : BundledGFunctors) where
  toMutexGuard : MutexGuardGpreS GF
  toArc        : ArcGpreS GF
  toAmg        : AmgGpreS GF

attribute [reducible, instance] AmgAllGpreS.toMutexGuard AmgAllGpreS.toArc AmgAllGpreS.toAmg

instance instAmgAllGpreS_AmgS : AmgAllGpreS AmgS where
  toMutexGuard := instMutexGuardGpreS_AmgS
  toArc        := instArcGpreS_AmgS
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

def junitReg (jid : Nat) (bi_chan : PL.BlockId) (γ_chan : _root_.Iris.GName) : IProp GF :=
  _root_.Iris.iOwn (E := A.junitRegElem) jid (_root_.Iris.toAgree (_root_.Iris.DiscreteO.mk (bi_chan, γ_chan)))

instance instTimelessJUnitReg (jid : Nat) (bi_chan : PL.BlockId) (γ_chan : _root_.Iris.GName) :
    BI.Timeless (PROP := IProp GF) (junitReg jid bi_chan γ_chan) := by
  unfold junitReg; infer_instance

instance instPersistentJUnitReg (jid : Nat) (bi_chan : PL.BlockId) (γ_chan : _root_.Iris.GName) :
    BI.Persistent (PROP := IProp GF) (junitReg jid bi_chan γ_chan) := by
  unfold junitReg; infer_instance

theorem junitReg_alloc (bi_chan : PL.BlockId) (γ_chan : _root_.Iris.GName) :
    ⊢@{IProp GF} |==> ∃ jid : Nat, junitReg jid bi_chan γ_chan :=
  _root_.Iris.iOwn_alloc (E := A.junitRegElem)
    (_root_.Iris.toAgree (_root_.Iris.DiscreteO.mk (bi_chan, γ_chan)))
    _root_.Iris.Agree.toAgree_valid

theorem junitReg_agree {jid : Nat} {bi₁ bi₂ : PL.BlockId} {γ₁ γ₂ : _root_.Iris.GName} :
    ⊢@{IProp GF} junitReg jid bi₁ γ₁ -∗ junitReg jid bi₂ γ₂ -∗ ⌜bi₁ = bi₂ ∧ γ₁ = γ₂⌝ := by
  unfold junitReg
  iintro H1 H2
  icombine H1 H2 as H
  ihave %hv := _root_.Iris.iOwn_cmraValid $$ H
  ipureintro
  have heq := _root_.Iris.DiscreteO.eqv_inj (_root_.Iris.Agree.toAgree_inj (_root_.Iris.Agree.op_inv hv))
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

def junitTok (γ_ch : _root_.Iris.GName) : IProp GF :=
  _root_.Iris.iOwn (E := A.junitChanElem) γ_ch
    (some (_root_.Iris.Excl.excl (_root_.Iris.DiscreteO.mk ())), none)

def junitPending (γ_ch : _root_.Iris.GName) : IProp GF :=
  _root_.Iris.iOwn (E := A.junitChanElem) γ_ch
    (none, some (.inl (_root_.Iris.Excl.excl (_root_.Iris.DiscreteO.mk ()))))

def junitShot (γ_ch : _root_.Iris.GName) (ok : Bool) : IProp GF :=
  _root_.Iris.iOwn (E := A.junitChanElem) γ_ch
    (none, some (.inr (_root_.Iris.toAgree (_root_.Iris.DiscreteO.mk ok))))

instance instTimelessJUnitTok (γ_ch : _root_.Iris.GName) :
    BI.Timeless (PROP := IProp GF) (junitTok γ_ch) := by
  unfold junitTok; infer_instance

instance instTimelessJUnitPending (γ_ch : _root_.Iris.GName) :
    BI.Timeless (PROP := IProp GF) (junitPending γ_ch) := by
  unfold junitPending; infer_instance

instance instTimelessJUnitShot (γ_ch : _root_.Iris.GName) (ok : Bool) :
    BI.Timeless (PROP := IProp GF) (junitShot γ_ch ok) := by
  unfold junitShot; infer_instance

instance instPersistentJUnitShot (γ_ch : _root_.Iris.GName) (ok : Bool) :
    BI.Persistent (PROP := IProp GF) (junitShot γ_ch ok) := by
  unfold junitShot; infer_instance

theorem junit_alloc :
    ⊢@{IProp GF} |==> ∃ γ_ch : _root_.Iris.GName, junitTok γ_ch ∗ junitPending γ_ch := by
  let a_tok : JUnitChanF.ap (IProp GF) :=
    (some (_root_.Iris.Excl.excl (_root_.Iris.DiscreteO.mk ())), none)
  let a_pend : JUnitChanF.ap (IProp GF) :=
    (none, some (.inl (_root_.Iris.Excl.excl (_root_.Iris.DiscreteO.mk ()))))
  have hv : ✓ (a_tok • a_pend) := ⟨trivial, trivial⟩
  imod _root_.Iris.iOwn_alloc (E := A.junitChanElem) (a_tok • a_pend) hv with ⟨%γ_ch, Hown⟩
  imodintro; iexists γ_ch
  unfold junitTok junitPending
  icases _root_.Iris.iOwn_op.mp $$ Hown with ⟨Ht, Hp⟩
  iframe Ht Hp

theorem junitTok_excl {γ_ch : _root_.Iris.GName} :
    ⊢@{IProp GF} junitTok γ_ch -∗ junitTok γ_ch -∗ False := by
  unfold junitTok
  iintro H1 H2
  icombine H1 H2 as H
  ihave %hv := _root_.Iris.iOwn_cmraValid $$ H
  iexfalso; ipureintro; exact hv.1

theorem junitPending_shot_excl {γ_ch : _root_.Iris.GName} {ok : Bool} :
    ⊢@{IProp GF} junitPending γ_ch -∗ junitShot γ_ch ok -∗ False := by
  unfold junitPending junitShot
  iintro H1 H2
  icombine H1 H2 as H
  ihave %hv := _root_.Iris.iOwn_cmraValid $$ H
  iexfalso; ipureintro; exact hv.2

theorem junitShot_agree {γ_ch : _root_.Iris.GName} {ok₁ ok₂ : Bool} :
    ⊢@{IProp GF} junitShot γ_ch ok₁ -∗ junitShot γ_ch ok₂ -∗ ⌜ok₁ = ok₂⌝ := by
  unfold junitShot
  iintro H1 H2
  icombine H1 H2 as H
  ihave %hv := _root_.Iris.iOwn_cmraValid $$ H
  ipureintro
  exact _root_.Iris.DiscreteO.eqv_inj (_root_.Iris.Agree.toAgree_inj (_root_.Iris.Agree.op_inv hv.2))

theorem junit_shoot {γ_ch : _root_.Iris.GName} (ok : Bool) :
    ⊢@{IProp GF} junitPending γ_ch ==∗ junitShot γ_ch ok := by
  unfold junitPending junitShot
  iintro Hp
  have hupd_inner :
      (some (.inl (_root_.Iris.Excl.excl (_root_.Iris.DiscreteO.mk ()))) :
        Option (_root_.Iris.Csum
          (_root_.Iris.Excl (_root_.Iris.DiscreteO Unit))
          (_root_.Iris.Agree (_root_.Iris.DiscreteO Bool)))) ~~>
      some (.inr (_root_.Iris.toAgree (_root_.Iris.DiscreteO.mk ok))) := by
    refine _root_.Iris.Update.discrete.mpr fun mz hv => ?_
    match mz with
    | none => exact _root_.Iris.Agree.toAgree_valid
    | some z =>
      cases z with
      | none => exact _root_.Iris.Agree.toAgree_valid
      | some w =>
        cases w with
        | inl _ => exact False.elim hv
        | inr _ => exact False.elim hv
        | invalid => exact False.elim hv
  have hupd :
      ((none, some (.inl (_root_.Iris.Excl.excl (_root_.Iris.DiscreteO.mk ())))) : JUnitChanF.ap (IProp GF)) ~~>
      (none, some (.inr (_root_.Iris.toAgree (_root_.Iris.DiscreteO.mk ok)))) := by
    refine _root_.Iris.Update.discrete.mpr fun mz hv => ?_
    rcases mz with _ | ⟨z1, z2⟩
    · exact ⟨trivial, (_root_.Iris.Update.discrete.mp hupd_inner) none hv.2⟩
    · cases z2 with
      | none => exact ⟨hv.1, (_root_.Iris.Update.discrete.mp hupd_inner) none hv.2⟩
      | some z2' => exact ⟨hv.1, (_root_.Iris.Update.discrete.mp hupd_inner) (some z2') hv.2⟩
  imod (_root_.Iris.iOwn_update hupd) $$ Hp with Hs
  imodintro; iexact Hs

end AmgGhostLemmas

/-! ### `JoinUnit` ADT & Combined `amgAdtEnv` -/

@[reducible] def joinUnitSpec : LLBC.AdtSpec :=
  .mk "JoinUnit" .nil 0 .nat { isFreeze := Bool.true, isSend := Bool.true, isSync := Bool.true }

section AmgAdt

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]

private theorem qp_half_add_quarter_amg : (1 : _root_.Iris.Qp).half + _root_.Iris.Qp.quarter = _root_.Iris.Qp.threeQuarters :=
  Subtype.ext (by grind)

private theorem qp_threeQuarters_add_quarter_amg : _root_.Iris.Qp.threeQuarters + _root_.Iris.Qp.quarter = 1 :=
  Subtype.ext (by grind)

private theorem half_add_half_eq_half_one_amg :
    ((1 : _root_.Iris.Qp).half).half + ((1 : _root_.Iris.Qp).half).half = (1 : _root_.Iris.Qp).half :=
  _root_.Iris.Qp.half_add_half (1 : _root_.Iris.Qp).half

private theorem half_half_eq_half_of_add_amg (p q : _root_.Iris.Qp) :
    (p + q).half = p.half + q.half := by
  apply Subtype.ext
  simp only [_root_.Iris.Qp.val_half, _root_.Iris.Qp.val_add]
  grind

def joinUnitSemAdtEntry [AmgGpreS GF] : LLBC.Iris.SemAdtEntry hlc GF joinUnitSpec where
  adtOwn _ mv aux vs :=
    match mv, aux with
    | .nat jid, .prod (.nat bi_chan) (.nat γ_chan) =>
      iprop(⌜vs = [.ptr ⟨bi_chan, 0⟩]⌝ ∗
        junitReg jid bi_chan γ_chan ∗
        (bi_chan ↦sz{.own 1} 2) ∗
        _root_.Iris.CancelableInvariant.own γ_chan (1 : _root_.Iris.Qp).half)
    | _, _ => iprop(False)
  adtShr _ q a mv aux :=
    match mv, aux with
    | .nat jid, .prod (.nat bi_chan) (.nat γ_chan) =>
      iprop((a ↦slice{.own q} [.ptr ⟨bi_chan, 0⟩]) ∗
        junitReg jid bi_chan γ_chan ∗
        (bi_chan ↦sz{.own q} 2) ∗
        _root_.Iris.CancelableInvariant.own γ_chan q.half)
    | _, _ => iprop(False)
  timeless_own _ mv aux _ := by
    cases mv with
    | nat _ =>
      cases aux with
      | prod a b => cases a <;> cases b <;> infer_instance
      | _ => infer_instance
    | _ => infer_instance
  fractional_shr _ a mv aux := by
    cases mv with
    | nat jid =>
      cases aux with
      | prod a1 b1 =>
        cases a1 with
        | nat bi_chan =>
          cases b1 with
          | nat γ_chan =>
            dsimp only
            refine ⟨fun p q => ⟨?_, ?_⟩⟩
            · iintro ⟨Hsl, #Hreg, Hsz, Ho⟩
              icases (Fractional.fractional
                (Φ := fun r => (a ↦slice{.own r} ([.ptr ⟨bi_chan, 0⟩] : PL.PLVal) : IProp GF)) p q).mp
                $$ Hsl with ⟨Hsl₁, Hsl₂⟩
              icases (PL.Iris.instFractionalBlockSize (GF := GF) bi_chan 2).fractional p q |>.mp
                $$ Hsz with ⟨Hsz₁, Hsz₂⟩
              rw [half_half_eq_half_of_add_amg p q]
              icases (Fractional.fractional
                (Φ := fun r => _root_.Iris.CancelableInvariant.own (GF := GF) γ_chan r) p.half q.half).mp
                $$ Ho with ⟨Ho₁, Ho₂⟩
              isplitl [Hsl₁ Hsz₁ Ho₁] <;> (iframe Hreg; iframe)
            · iintro ⟨⟨Hsl₁, #Hreg, Hsz₁, Ho₁⟩, ⟨Hsl₂, _, Hsz₂, Ho₂⟩⟩
              iframe Hreg
              isplitl [Hsl₁ Hsl₂]
              · iapply (Fractional.fractional
                  (Φ := fun r => (a ↦slice{.own r} ([.ptr ⟨bi_chan, 0⟩] : PL.PLVal) : IProp GF)) p q).mpr
                iframe Hsl₁ Hsl₂
              isplitl [Hsz₁ Hsz₂]
              · iapply ((PL.Iris.instFractionalBlockSize (GF := GF) bi_chan 2).fractional p q).mpr
                iframe Hsz₁ Hsz₂
              · rw [half_half_eq_half_of_add_amg p q]
                iapply (Fractional.fractional
                  (Φ := fun r => _root_.Iris.CancelableInvariant.own (GF := GF) γ_chan r) p.half q.half).mpr
                iframe Ho₁ Ho₂
          | _ => exact ⟨fun _ _ => ⟨by iintro H; iexfalso; iexact H, by iintro ⟨H, _⟩; iexact H⟩⟩
        | _ => exact ⟨fun _ _ => ⟨by iintro H; iexfalso; iexact H, by iintro ⟨H, _⟩; iexact H⟩⟩
      | _ => exact ⟨fun _ _ => ⟨by iintro H; iexfalso; iexact H, by iintro ⟨H, _⟩; iexact H⟩⟩
    | _ => exact ⟨fun _ _ => ⟨by iintro H; iexfalso; iexact H, by iintro ⟨H, _⟩; iexact H⟩⟩
  share := by
    intro E γt a mv ownAux vs _
    cases mv with
    | nat jid =>
      cases ownAux with
      | prod a1 b1 =>
        cases a1 with
        | nat bi_chan =>
          cases b1 with
          | nat γ_chan =>
            iintro ⟨Hsl, %hvs, #Hreg, Hsz, Ho⟩
            subst hvs
            imodintro
            iexists (.prod (.nat bi_chan) (.nat γ_chan))
            dsimp only
            iframe Hsl Hreg Hsz Ho
          | _ => iintro ⟨_, H⟩; iexfalso; iexact H
        | _ => iintro ⟨_, H⟩; iexfalso; iexact H
      | _ => iintro ⟨_, H⟩; iexfalso; iexact H
    | _ => iintro ⟨_, H⟩; iexfalso; iexact H
  unshare := by
    intro E γt a mv shrAux _
    cases mv with
    | nat jid =>
      cases shrAux with
      | prod a1 b1 =>
        cases a1 with
        | nat bi_chan =>
          cases b1 with
          | nat γ_chan =>
            iintro ⟨Hsl, #Hreg, Hsz, Ho⟩
            imodintro
            iexists (.prod (.nat bi_chan) (.nat γ_chan)), [.ptr ⟨bi_chan, 0⟩]
            isplit; · ipureintro; rfl
            iframe Hsl
            dsimp only
            isplit; · ipureintro; rfl
            iframe Hreg Hsz Ho
          | _ => iintro H; iexfalso; iexact H
        | _ => iintro H; iexfalso; iexact H
      | _ => iintro H; iexfalso; iexact H
    | _ => iintro H; iexfalso; iexact H
  hSend _ _ _ _ _ _ _ := BI.entails_refl
  hSync _ _ _ _ _ _ _ _ := BI.entails_refl

def HasJoinUnitAdtEnv [AmgGpreS GF] (env : LLBC.Iris.SemAdtEnv hlc GF) : Prop :=
  LLBC.Iris.evalAdtSpecSem env joinUnitSpec = joinUnitSemAdtEntry

def amgAdtEnv [MutexGuardGpreS GF] [ArcGpreS GF] [AmgGpreS GF] : LLBC.Iris.SemAdtEnv hlc GF
  | s, args =>
    match args with
    | [] =>
      if h : s = joinUnitSpec then
        h ▸ joinUnitSemAdtEntry
      else LLBC.Iris.SemAdtEntry.empty s
    | [(τ', _I_T)] =>
      match s.typeArgs, s.regionArgs with
      | .cons τ .nil, [] =>
        if hτ : s = mutexSpec τ then
          cast (congrArg (LLBC.Iris.SemAdtEntry hlc GF) hτ.symm) (mutex3SemAdtEntry τ _I_T)
        else if hτ' : s = arcSpec τ ∧ τ' = τ then
          hτ'.1 ▸ arcSemAdtEntry τ
        else LLBC.Iris.SemAdtEntry.empty s
      | .cons τ .nil, [ρ] =>
        if hτ : s = mutexGuardSpec ρ τ then
          cast (congrArg (LLBC.Iris.SemAdtEntry hlc GF) hτ.symm) (mutexGuardSemAdtEntry ρ τ _I_T)
        else LLBC.Iris.SemAdtEntry.empty s
      | _, _ => LLBC.Iris.SemAdtEntry.empty s
    | _ => LLBC.Iris.SemAdtEntry.empty s

theorem amgAdtEnv_wf [MutexGuardGpreS GF] [ArcGpreS GF] [AmgGpreS GF] :
    LLBC.Iris.WellFormedSemAdtEnv (amgAdtEnv (hlc := hlc) (GF := GF)) :=
  LLBC.Iris.WellFormedSemAdtEnv.ofEntries _

theorem amgAdtEnv_hasMutexGuardAdtEnv [MutexGuardGpreS GF] [ArcGpreS GF] [AmgGpreS GF] :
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

theorem amgAdtEnv_hasArcAdtEnv [MutexGuardGpreS GF] [ArcGpreS GF] [AmgGpreS GF] :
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

theorem amgAdtEnv_hasJoinUnitAdtEnv [MutexGuardGpreS GF] [ArcGpreS GF] [AmgGpreS GF] :
    HasJoinUnitAdtEnv (amgAdtEnv (hlc := hlc) (GF := GF)) := by
  unfold HasJoinUnitAdtEnv
  rw [LLBC.Iris.evalAdtSpecSem_eq]
  dsimp only [amgAdtEnv, LLBC.Iris.evalTyListSem]
  rw [show (joinUnitSpec).typeArgs = .nil from rfl, show LLBC.Iris.evalTyListSem amgAdtEnv .nil = [] from rfl]
  dsimp only
  exact dite_eq_left_of_eq_true (eq_true rfl)

noncomputable def dynAmgAdtEnv : LLBC.Iris.SemAdtEnv hlc GF :=
  @dite _ (Nonempty (AmgAllGpreS GF)) (Classical.propDecidable _)
    (fun h =>
      let instAll := chosenAmgAllGpreS GF h
      @amgAdtEnv hlc GF _ instAll.toMutexGuard instAll.toArc instAll.toAmg)
    (fun _ => LLBC.Iris.SemAdtEnv.empty)

theorem dynAmgAdtEnv_wf :
    LLBC.Iris.WellFormedSemAdtEnv (dynAmgAdtEnv (hlc := hlc) (GF := GF)) := by
  unfold dynAmgAdtEnv
  by_cases h : Nonempty (AmgAllGpreS GF)
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    exact @amgAdtEnv_wf hlc GF _ (chosenAmgAllGpreS GF h).toMutexGuard
      (chosenAmgAllGpreS GF h).toArc (chosenAmgAllGpreS GF h).toAmg
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    exact LLBC.Iris.WellFormedSemAdtEnv.empty

theorem dynAmgAdtEnv_eq (h : Nonempty (AmgAllGpreS GF)) :
    let instAll := chosenAmgAllGpreS GF h
    letI : MutexGuardGpreS GF := instAll.toMutexGuard
    letI : ArcGpreS GF := instAll.toArc
    letI : AmgGpreS GF := instAll.toAmg
    dynAmgAdtEnv (hlc := hlc) (GF := GF) = amgAdtEnv (hlc := hlc) (GF := GF) := by
  unfold dynAmgAdtEnv
  rw [dite_eq_left_of_eq_true (eq_true h)]

end AmgAdt

/-! ### `JoinUnit` Invariants, `MagicSpecs`, `amgMSpecs`, & `ExternFun`s -/

section ContSpecHelpersAmg

private structure ContSpec {hlc : HasLC} (GF : BundledGFunctors) [_root_.Iris.InvGS_gen hlc GF]
    (E : LeanDev.ITree.Effect.{0}) (i : E.I) where
  run : CoPset → (E.O i → IProp GF) → IProp GF
  ne : ∀ M n {Ψ₁ Ψ₂}, (∀ o, Ψ₁ o ≡{n}≡ Ψ₂ o) → run M Ψ₁ ≡{n}≡ run M Ψ₂
  wand_fupd : ∀ M Ψ₁ Ψ₂, ⊢ (∀ o, Ψ₁ o ={M}=∗ Ψ₂ o) -∗ run M Ψ₁ ={M}=∗ run M Ψ₂
  fupd_absorb : ∀ M Ψ, iprop(|={M}=> run M Ψ) ⊢ run M Ψ
  mask_mono : ∀ {M₁ M₂}, M₁ ⊆ M₂ → ∀ Ψ, run M₁ Ψ ⊢ run M₂ Ψ

private def contSpecEmpty {hlc : HasLC} {GF : BundledGFunctors} [_root_.Iris.InvGS_gen hlc GF]
    {E : LeanDev.ITree.Effect.{0}} (i : E.I) : ContSpec GF E i where
  run M _ := iprop(|={M}=> False)
  ne _ _ _ := fun _ => .rfl
  wand_fupd _ _ _ :=
    wand_intro (sep_elim_right.trans (wand_intro (sep_elim_right.trans fupd_intro)))
  fupd_absorb M _ := by rw [fupd_idem_eq]
  mask_mono hsub _ := fupd_mask_mono hsub

private def magicSpecsOfCont {hlc : HasLC} {GF : BundledGFunctors} [_root_.Iris.InvGS_gen hlc GF]
    {E : LeanDev.ITree.Effect.{0}} (tbl : ∀ i : E.I, ContSpec GF E i) :
    MagicSpecs GF E where
  run i M Ψ := (tbl i).run M Ψ
  ne i M n _ _ h := (tbl i).ne M n h
  wand_fupd i M Ψ₁ Ψ₂ := (tbl i).wand_fupd M Ψ₁ Ψ₂
  fupd_absorb i M Ψ := (tbl i).fupd_absorb M Ψ
  mask_mono i _ _ hsub Ψ := (tbl i).mask_mono hsub Ψ

private def condContSpec {hlc : HasLC} {GF : BundledGFunctors} [_root_.Iris.InvGS_gen hlc GF]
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

private def optContSpec {hlc : HasLC} {GF : BundledGFunctors} [_root_.Iris.InvGS_gen hlc GF]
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

private theorem condContSpec_run {hlc : HasLC} {GF : BundledGFunctors} [_root_.Iris.InvGS_gen hlc GF]
    {E : LeanDev.ITree.Effect.{0}} {i : E.I} (p : Prop) [Decidable p]
    (cs : ContSpec GF E i) (M : CoPset) (Ψ : E.O i → IProp GF) :
    (condContSpec p cs).run M Ψ = if p then cs.run M Ψ else iprop(|={M}=> False) := rfl

private theorem optContSpec_run {hlc : HasLC} {GF : BundledGFunctors} [_root_.Iris.InvGS_gen hlc GF]
    {E : LeanDev.ITree.Effect.{0}} {i : E.I} {α : Type _} (o : Option α)
    (cs : α → ContSpec GF E i) (M : CoPset) (Ψ : E.O i → IProp GF) :
    (optContSpec o cs).run M Ψ =
      match o with | some a => (cs a).run M Ψ | none => iprop(|={M}=> False) := rfl

end ContSpecHelpersAmg

section JoinUnitSpecs

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [AmgGpreS GF]

private theorem junit_n0_sub {cid : Nat} {E : CoPset} (hsub : ↑LLBC.Iris.syncN ⊆ E) :
    (↑((LLBC.Iris.chanN .@ cid) .@ (0 : Nat)) : CoPset) ⊆ E :=
  CoPset.subseteq_trans (nclose_subseteq _ _)
    (CoPset.subseteq_trans (nclose_subseteq _ _)
      (CoPset.subseteq_trans LLBC.Iris.chanN_sub_syncN hsub))

private theorem junit_n1_sub {cid : Nat} {E : CoPset} (hsub : ↑LLBC.Iris.syncN ⊆ E) :
    (↑((LLBC.Iris.chanN .@ cid) .@ (1 : Nat)) : CoPset) ⊆ E :=
  CoPset.subseteq_trans (nclose_subseteq _ _)
    (CoPset.subseteq_trans (nclose_subseteq _ _)
      (CoPset.subseteq_trans LLBC.Iris.chanN_sub_syncN hsub))

private theorem syncN_sub_top_amg : (↑LLBC.Iris.syncN : CoPset) ⊆ ⊤ :=
  CoPset.subseteq_top

def junitPhysInv (bi_chan : PL.BlockId) (γ_chan γ_ch : _root_.Iris.GName) : IProp GF := iprop%
  (⟨bi_chan, 0⟩ ↦cell .lit (.int 0)) ∨
  (∃ c1 : PL.Cell,
    (⟨bi_chan, 0⟩ ↦cell .lit (.int 1)) ∗
    (⟨bi_chan, 1⟩ ↦cell c1) ∗
    _root_.Iris.CancelableInvariant.own γ_chan _root_.Iris.Qp.quarter ∗
    junitTok γ_ch ∗ junitShot γ_ch true) ∨
  (∃ c1 : PL.Cell,
    (⟨bi_chan, 0⟩ ↦cell .lit (.int (-1))) ∗
    (⟨bi_chan, 1⟩ ↦cell c1) ∗
    _root_.Iris.CancelableInvariant.own γ_chan _root_.Iris.Qp.quarter ∗
    junitTok γ_ch ∗ junitShot γ_ch false)

private theorem junitPhysInv_timeless (bi_chan : PL.BlockId) (γ_chan γ_ch : _root_.Iris.GName) :
    BI.Timeless (PROP := IProp GF) (junitPhysInv (hlc := hlc) (GF := GF) bi_chan γ_chan γ_ch) := by
  unfold junitPhysInv
  repeat first
    | (refine @BI.or_timeless _ _ _ _ ?_ ?_)
    | (refine @BI.exists_timeless _ _ _ _ ?_; intro _)
    | (refine @BI.sep_timeless _ _ _ _ ?_ ?_)
    | infer_instance

def junitResInv (γ_ch γ_res : _root_.Iris.GName) (Φ_child : Bool → IProp GF) : IProp GF := iprop%
  junitTok γ_ch ∨
  (∃ ok : Bool,
    junitShot γ_ch ok ∗
    _root_.Iris.CancelableInvariant.own γ_res (1 : _root_.Iris.Qp).half ∗
    Φ_child ok)

def junitToken (jid : Nat) (Φ_child : Bool → IProp GF) : IProp GF :=
  letI : _root_.Iris.InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
  iprop% ∃ (bi_chan : PL.BlockId) (γ_chan γ_ch γ_res : _root_.Iris.GName),
    junitReg jid bi_chan γ_chan ∗
    _root_.Iris.CancelableInvariant.cinv ((LLBC.Iris.chanN .@ γ_ch) .@ (0 : Nat)) γ_chan
      (junitPhysInv bi_chan γ_chan γ_ch) ∗
    _root_.Iris.CancelableInvariant.own γ_chan _root_.Iris.Qp.quarter ∗
    _root_.Iris.CancelableInvariant.cinv ((LLBC.Iris.chanN .@ γ_ch) .@ (1 : Nat)) γ_res
      (junitResInv γ_ch γ_res Φ_child) ∗
    _root_.Iris.CancelableInvariant.own γ_res (1 : _root_.Iris.Qp).half

private def joinUnitContSpec [invGS : _root_.Iris.InvGS_gen hlc GF]
    (jid : Nat) (op : String) (args : List LLBC.DataVal) (extra : Option (_root_.Iris.Qp × LLBC.Val)) :
    ContSpec GF SpecE ⟨"join_unit", op, args, extra, .data .bool⟩ where
  run M Ψ :=
    iprop(|={M}=> ∃ (Φ_child : Bool → IProp GF),
      junitToken jid Φ_child ∗
      (∀ ok : Bool, Φ_child ok ={M}=∗ Ψ ok))
  ne M n _ _ hΨ := by
    refine BIFUpdate.ne.ne (exists_ne fun Φ_child => sep_ne.ne .rfl ?_)
    exact forall_ne fun ok => wand_ne.ne .rfl (BIFUpdate.ne.ne (hΨ ok))
  wand_fupd M _ _ := by
    iintro Hw H
    imod H
    icases H with ⟨%Φ_child, Htok, Hk⟩
    imodintro; imodintro
    iexists Φ_child; iframe Htok
    iintro %ok HΦ
    imod Hk $$ %ok HΦ with HΨ₁
    iapply Hw $$ %ok HΨ₁
  fupd_absorb M _ := by rw [fupd_idem_eq]
  mask_mono {_ _} hsub _ := by
    refine (fupd_mask_mono hsub).trans (fupd_mono (exists_mono fun Φ_child =>
      sep_mono_right ?_))
    exact forall_mono fun ok => wand_mono_right (fupd_mask_mono hsub)

private def joinUnitMagicSpecsTbl [invGS : _root_.Iris.InvGS_gen hlc GF] :
    ∀ c : SpecCall, ContSpec GF SpecE c
  | ⟨"join_unit", op, [.adt nm (.nat jid)], none, .data .bool⟩ =>
    condContSpec (op = "join" ∧ nm = "JoinUnit") <|
      joinUnitContSpec jid op [.adt nm (.nat jid)] none
  | _ => contSpecEmpty _

def joinUnitMagicSpecs [invGS : _root_.Iris.InvGS_gen hlc GF] : MagicSpecs GF SpecE :=
  magicSpecsOfCont joinUnitMagicSpecsTbl

private def spawnUnitContSpec [invGS : _root_.Iris.InvGS_gen hlc GF]
    (aname : String) (cb_sem : LLBCSharp.FnSem SpecE) (hv_env : LLBC.DataVal)
    (self : ThreadMagicSpecs GF SpecE) (dom op : String) (args : List LLBC.DataVal)
    (extra : Option (_root_.Iris.Qp × LLBC.Val)) :
    ContSpec GF SpecE ⟨dom, op, args, extra, .data (.adt aname .nat)⟩ where
  run M Ψ :=
    iprop(|={M}=> ∃ (Φ_child : Bool → IProp GF),
      (∀ γt_child : LLBC.ThreadId,
        ▷ wpWith (self γt_child) ⊤ (Φ_child false) (cb_sem [hv_env])
          (fun _ => Φ_child true)) ∗
      (∀ jid : Nat, junitToken jid Φ_child ={M}=∗ Ψ jid))
  ne M n _ _ hΨ := by
    refine BIFUpdate.ne.ne (exists_ne fun Φ_child => sep_ne.ne .rfl ?_)
    exact forall_ne fun jid => wand_ne.ne .rfl (BIFUpdate.ne.ne (hΨ jid))
  wand_fupd M _ _ := by
    iintro Hw H
    imod H; icases H with ⟨%Φ_child, Hchild, Hk⟩
    imodintro; imodintro
    iexists Φ_child; iframe Hchild
    iintro %jid Htok
    imod Hk $$ %jid Htok with HΨ₁
    iapply Hw $$ %jid HΨ₁
  fupd_absorb M _ := by rw [fupd_idem_eq]
  mask_mono {_ _} hsub _ := by
    refine (fupd_mask_mono hsub).trans (fupd_mono (exists_mono fun Φ_child =>
      sep_mono_right ?_))
    exact forall_mono fun jid => wand_mono_right (fupd_mask_mono hsub)

private def spawnUnitContTbl [invGS : _root_.Iris.InvGS_gen hlc GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (self : ThreadMagicSpecs GF SpecE) :
    ∀ c : SpecCall, ContSpec GF SpecE c
  | ⟨dom, op, args, extra, ret⟩ =>
    match extra with
    | some _ => contSpecEmpty _
    | none =>
      match ret with
      | .data retD =>
        match retD with
        | .adt aname amodel =>
          match amodel with
          | .nat =>
            condContSpec (aname = "JoinUnit" ∧ op = "joinable") <|
              match args with
              | [a0, hv_env] =>
                match a0 with
                | .adt cbName .unit =>
                  optContSpec (fnEnv cbName) fun cb_sem =>
                    spawnUnitContSpec aname cb_sem hv_env self dom op [.adt cbName .unit, hv_env] none
                | _ => contSpecEmpty _
              | _ => contSpecEmpty _
          | _ => contSpecEmpty _
        | _ => contSpecEmpty _
      | _ => contSpecEmpty _

private def spawnUnitExtraSpecs [invGS : _root_.Iris.InvGS_gen hlc GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (self : ThreadMagicSpecs GF SpecE) :
    MagicSpecs GF SpecE :=
  magicSpecsOfCont (spawnUnitContTbl fnEnv self)

private theorem spawnUnitExtraSpecs_run [invGS : _root_.Iris.InvGS_gen hlc GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (self : ThreadMagicSpecs GF SpecE) (c : SpecCall) (M : CoPset)
    (Ψ : c.ret.TypeOf → IProp GF) :
    (spawnUnitExtraSpecs fnEnv self).run c M Ψ = (spawnUnitContTbl fnEnv self c).run M Ψ := rfl

end JoinUnitSpecs

section AmgCombinedSpecs

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  [MutexGuardGpreS GF] [ArcGpreS GF] [AmgGpreS GF]

def amgBaseSpecs [invGS : _root_.Iris.InvGS_gen hlc GF] :
    LLBC.ThreadId → String → MagicSpecs GF SpecE :=
  fun γt dom =>
    if dom = "mutex3" then mutex3MagicSpecs γt
    else if dom = "mutexguard" then MagicSpecs.ofHoare (E := SpecE) (mutexGuardMagicSpec γt)
    else if dom = "arc" then arcMagicSpecs
    else if dom = "join_unit" then joinUnitMagicSpecs
    else MagicSpecs.empty

def amgExtraSpecs [invGS : _root_.Iris.InvGS_gen hlc GF] (fnEnv : LLBCSharp.FnEnv SpecE) :
    ThreadMagicSpecs GF SpecE → LLBC.ThreadId → String → MagicSpecs GF SpecE :=
  fun self _ dom =>
    if dom = "spawn_unit" then spawnUnitExtraSpecs fnEnv self
    else MagicSpecs.empty

instance instContractiveAmgExtra [invGS : _root_.Iris.InvGS_gen hlc GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) :
    _root_.Iris.OFE.Contractive (amgExtraSpecs (hlc := hlc) (GF := GF) fnEnv) where
  distLater_dist {n x y} h γt dom c M Ψ := by
    dsimp only [amgExtraSpecs]
    by_cases hsp : dom = "spawn_unit"
    · simp only [hsp, ↓reduceIte, spawnUnitExtraSpecs_run]
      rcases c with ⟨cdom, op, args, extra, ret⟩
      dsimp only [spawnUnitContTbl]
      cases extra with
      | some _ => dsimp only; exact .rfl
      | none =>
      cases ret with
      | data retD =>
        cases retD with
        | adt aname amodel =>
          cases amodel with
          | nat =>
            rw [condContSpec_run (GF := GF), condContSpec_run (GF := GF)]
            by_cases hcond : aname = "JoinUnit" ∧ op = "joinable"
            · simp only [hcond]
              rcases args with _ | ⟨a0, _ | ⟨hv_env, _ | _⟩⟩
              · dsimp only; exact .rfl
              · dsimp only; exact .rfl
              · cases a0 with
                | adt cbName mv =>
                  cases mv with
                  | unit =>
                    rw [optContSpec_run (GF := GF), optContSpec_run (GF := GF)]
                    cases fnEnv cbName with
                    | none => dsimp only; exact .rfl
                    | some cb_sem =>
                      dsimp only [spawnUnitContSpec]
                      refine BIFUpdate.ne.ne (exists_ne fun Φ_child =>
                        sep_ne.ne (forall_ne fun γt_child => ?_) .rfl)
                      exact (ThreadMagicSpecs.instContractiveLaterWpWithThread γt_child ⊤
                        (Φ_child false) (cb_sem [hv_env]) (fun _ => Φ_child true)).distLater_dist h
                  | _ => dsimp only; exact .rfl
                | _ => dsimp only; exact .rfl
              · dsimp only; exact .rfl
            · simp only [hcond, ↓reduceIte]; exact .rfl
          | _ => dsimp only; exact .rfl
        | _ => dsimp only; exact .rfl
      | _ => dsimp only; exact .rfl
    · simp only [hsp, ↓reduceIte]; exact .rfl

noncomputable def amgMSpecs [invGS : _root_.Iris.InvGS_gen hlc GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) : ThreadMagicSpecs GF SpecE :=
  MagicSpecs.ofDomainsFix amgBaseSpecs (amgExtraSpecs fnEnv)

theorem amgMSpecs_hasMutexGuardMagicSpecs [invGS : _root_.Iris.InvGS_gen hlc GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) :
    HasMutexGuardMagicSpecs (amgMSpecs (hlc := hlc) (GF := GF) fnEnv) := by
  constructor
  · intro γt c M Ψ hc
    rw [amgMSpecs, MagicSpecs.ofDomainsFix_unfold]
    dsimp only [MagicSpecs.ofDomains, MagicSpecs.or, amgBaseSpecs, amgExtraSpecs]
    rw [hc]
    simp only [↓reduceIte, show ¬ (("mutex3" : String) = "spawn_unit") by decide, MagicSpecs.empty_run]
    iintro H
    iapply (mutex3MagicSpecs γt).fupd_absorb
    imod H
    icases H with (H | H)
    · imodintro; iexact H
    · imod H; iexfalso; iexact H
  · intro γt c M Ψ hc
    rw [amgMSpecs, MagicSpecs.ofDomainsFix_unfold]
    dsimp only [MagicSpecs.ofDomains, MagicSpecs.or, amgBaseSpecs, amgExtraSpecs]
    rw [hc]
    simp only [show ¬ (("mutexguard" : String) = "mutex3") by decide, ↓reduceIte,
      show ¬ (("mutexguard" : String) = "spawn_unit") by decide, MagicSpecs.empty_run]
    iintro H
    iapply (MagicSpecs.ofHoare (E := SpecE) (mutexGuardMagicSpec γt)).fupd_absorb
    imod H
    icases H with (H | H)
    · imodintro; iexact H
    · imod H; iexfalso; iexact H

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
    simp only [show ¬ (("arc" : String) = "spawn_unit") by decide, ↓reduceIte]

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

theorem amgMSpecs_domain_joinUnit [invGS : _root_.Iris.InvGS_gen hlc GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF) (hc : c.domain = "join_unit") :
    (amgMSpecs (hlc := hlc) (GF := GF) fnEnv γt).run c M Ψ ⊢ joinUnitMagicSpecs.run c M Ψ := by
  rw [amgMSpecs, MagicSpecs.ofDomainsFix_unfold]
  dsimp only [MagicSpecs.ofDomains, MagicSpecs.or, amgBaseSpecs, amgExtraSpecs]
  rw [hc]
  simp only [show ¬ (("join_unit" : String) = "mutex3") by decide,
    show ¬ (("join_unit" : String) = "mutexguard") by decide,
    show ¬ (("join_unit" : String) = "arc") by decide,
    show ¬ (("join_unit" : String) = "spawn_unit") by decide, ↓reduceIte, MagicSpecs.empty_run]
  iintro H
  iapply joinUnitMagicSpecs.fupd_absorb
  imod H
  icases H with (H | H)
  · imodintro; iexact H
  · imod H; iexfalso; iexact H

theorem amgMSpecs_domain_spawnUnit [invGS : _root_.Iris.InvGS_gen hlc GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) (γt : LLBC.ThreadId)
    (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF) (hc : c.domain = "spawn_unit") :
    (amgMSpecs (hlc := hlc) (GF := GF) fnEnv γt).run c M Ψ ⊢
      (spawnUnitExtraSpecs fnEnv (amgMSpecs (hlc := hlc) (GF := GF) fnEnv)).run c M Ψ := by
  have hunf : (amgMSpecs (hlc := hlc) (GF := GF) fnEnv γt).run c M Ψ =
      (MagicSpecs.ofDomains fun dom => MagicSpecs.or (amgBaseSpecs γt dom)
        (amgExtraSpecs fnEnv (amgMSpecs (hlc := hlc) (GF := GF) fnEnv) γt dom)).run c M Ψ := by
    conv => rhs; unfold amgMSpecs
    conv => lhs; rw [amgMSpecs, MagicSpecs.ofDomainsFix_unfold]
  rw [hunf]
  dsimp only [MagicSpecs.ofDomains, MagicSpecs.or, amgBaseSpecs, amgExtraSpecs]
  rw [hc]
  simp only [show ¬ (("spawn_unit" : String) = "mutex3") by decide,
    show ¬ (("spawn_unit" : String) = "mutexguard") by decide,
    show ¬ (("spawn_unit" : String) = "arc") by decide,
    show ¬ (("spawn_unit" : String) = "join_unit") by decide, ↓reduceIte, MagicSpecs.empty_run]
  iintro H
  iapply (spawnUnitExtraSpecs fnEnv (amgMSpecs (hlc := hlc) (GF := GF) fnEnv)).fupd_absorb
  imod H
  icases H with (H | H)
  · imod H; iexfalso; iexact H
  · imodintro; iexact H

end AmgCombinedSpecs

/-! ### `JoinUnit` `ExternFun`s (`spawn_worker`, `join_unit`) & Soundness -/

@[reducible] def spawnJoinUnitSig (cbName : LLBC.FunName) (τ_Env : LLBC.Ty)
    (name : String := "spawn_" ++ cbName) : LLBC.FunSig :=
  { name := name, regions := [], params := [("env", τ_Env)],
    retTy := .adt joinUnitSpec, emitBack := Bool.false }

def spawnJoinUnitPLDecl (cbName : LLBC.FunName) (τ_Env : LLBC.Ty)
    (name : String := "spawn_" ++ cbName) : PL.FunDecl :=
  { name := name, params := ["env"], locals := [("ch", 1)], retVar := "ret", retSz := 1,
    body :=
      .seq (.alloc (.var "ch") 2)
        (.seq (.assign (.deref (.var "ch")) (.op (.lit (.int 0))))
          (.seq (.fork cbName [.copy (.var "env") τ_Env.sizeof] (some (.copy (.var "ch") 1)))
            (.seq (.assign (.var "ret") (.op (.copy (.var "ch") 1))) .ret))) }

def spawnJoinUnitSem (cbName : LLBC.FunName) : LLBCSharp.FnSem SpecE
  | [hv_env] =>
    ITree.bind
      (SpecE.call "spawn_unit" "joinable" [.adt cbName .unit, hv_env] (.data (.adt "JoinUnit" .nat)))
      (fun jid => .ret (.adt "JoinUnit" (.nat jid), []))
  | _ => ITree.panic

@[reducible] def spawnJoinUnitExtern (cbName : LLBC.FunName) (τ_Env : LLBC.Ty)
    (name : String := "spawn_" ++ cbName) : ExternFun SpecE :=
  { sig := spawnJoinUnitSig cbName τ_Env name
    plDecl := spawnJoinUnitPLDecl cbName τ_Env name
    fSem := spawnJoinUnitSem cbName }

theorem spawnJoinUnitExtern_wf (cbName : LLBC.FunName) (τ_Env : LLBC.Ty)
    (name : String := "spawn_" ++ cbName) :
    (spawnJoinUnitExtern cbName τ_Env name).WellFormed :=
  ⟨⟨rfl, rfl, rfl, by
    dsimp only [spawnJoinUnitExtern, spawnJoinUnitPLDecl, List.map]
    decide⟩, List.nodup_nil⟩

@[reducible] def joinUnitSig (name : String := "join_unit") : LLBC.FunSig :=
  { name := name, regions := [], params := [("h", .adt joinUnitSpec)],
    retTy := .unit, emitBack := Bool.false }

def junitPollLoopStmt (chVar tagVar condVar : PL.Var) : PL.Stmt :=
  .loop
    (.seq (.atomicLoad (.var tagVar) (.copy (.var chVar) 1))
      (.seq (.assign (.var condVar) (.binop .eq (.copy (.var tagVar) 1) (.lit (.int 0))))
        (.ite (.copy (.var condVar) 1) (.cont 0) (.brk 0))))

def joinUnitPLDecl (name : String := "join_unit") : PL.FunDecl :=
  { name := name, params := ["h"], locals := [("tag", 1), ("cond", 1), ("ok", 1)],
    retVar := "ret", retSz := 1,
    body :=
      .seq (junitPollLoopStmt "h" "tag" "cond")
        (.seq (.assign (.var "ok") (.binop .eq (.copy (.var "tag") 1) (.lit (.int 1))))
          (.ite (.copy (.var "ok") 1)
            (.seq (.assign (.var "ret") (.op (.lit .unit)))
              (.seq (.free (.copy (.var "h") 1)) .ret))
            (.seq (.free (.copy (.var "h") 1)) .panic))) }

def joinUnitSem : LLBCSharp.FnSem SpecE
  | [LLBC.DataVal.adt "JoinUnit" (.nat jid)] =>
    ITree.bind
      (SpecE.call "join_unit" "join" [.adt "JoinUnit" (.nat jid)] (.data .bool))
      (fun ok => if ok then .ret (.unit, []) else ITree.panic)
  | _ => ITree.panic

@[reducible] def joinUnitExtern (name : String := "join_unit") : ExternFun SpecE :=
  { sig := joinUnitSig name
    plDecl := joinUnitPLDecl name
    fSem := joinUnitSem }

theorem joinUnitExtern_wf (name : String := "join_unit") :
    (joinUnitExtern name).WellFormed :=
  ⟨⟨rfl, rfl, rfl, by
    dsimp only [joinUnitExtern, joinUnitPLDecl, List.map]
    decide⟩, List.nodup_nil⟩

section JoinUnitSoundness

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [AmgGpreS GF]

private theorem amg_isSync_toSymbolicTy :
    ∀ (τ : LLBC.Ty), (LLBCSharp.toSymbolicTy τ).isSync = τ.isSync
  | .bool => rfl
  | .int => rfl
  | .unit => rfl
  | .rawPtr _ => rfl
  | .unsafeCell _ => rfl
  | .adt _ => rfl
  | .pair τ₀ τ₁ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isSync, LLBC.Ty.isSync,
        amg_isSync_toSymbolicTy τ₀, amg_isSync_toSymbolicTy τ₁]
  | .sum τ₀ τ₁ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isSync, LLBC.Ty.isSync,
        amg_isSync_toSymbolicTy τ₀, amg_isSync_toSymbolicTy τ₁]
  | .ref _ τ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isSync, LLBC.Ty.isSync,
        amg_isSync_toSymbolicTy τ]
  | .refMut _ τ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isSync, LLBC.Ty.isSync,
        amg_isSync_toSymbolicTy τ]

private theorem amg_isSend_toSymbolicTy :
    ∀ (τ : LLBC.Ty), (LLBCSharp.toSymbolicTy τ).isSend = τ.isSend
  | .bool => rfl
  | .int => rfl
  | .unit => rfl
  | .rawPtr _ => rfl
  | .unsafeCell τ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isSend, LLBC.Ty.isSend,
        amg_isSend_toSymbolicTy τ]
  | .adt _ => rfl
  | .pair τ₀ τ₁ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isSend, LLBC.Ty.isSend,
        amg_isSend_toSymbolicTy τ₀, amg_isSend_toSymbolicTy τ₁]
  | .sum τ₀ τ₁ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isSend, LLBC.Ty.isSend,
        amg_isSend_toSymbolicTy τ₀, amg_isSend_toSymbolicTy τ₁]
  | .ref _ τ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isSend, LLBC.Ty.isSend,
        amg_isSync_toSymbolicTy τ]
  | .refMut _ τ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isSend, LLBC.Ty.isSend,
        amg_isSend_toSymbolicTy τ]

private theorem amg_hasBorrows_toSymbolicTy :
    ∀ (τ : LLBC.Ty), (LLBCSharp.toSymbolicTy τ).hasBorrows = τ.hasBorrows
  | .bool | .int | .unit | .rawPtr _ | .adt _ => rfl
  | .unsafeCell τ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, LLBC.Ty.hasBorrows,
        amg_hasBorrows_toSymbolicTy τ]
  | .ref _ τ | .refMut _ τ => rfl
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, LLBC.Ty.hasBorrows,
        amg_hasBorrows_toSymbolicTy τ₀, amg_hasBorrows_toSymbolicTy τ₁]

private instance instTimelessJUnitPhysInv_amg (bi_chan : PL.BlockId) (γ_chan γ_ch : _root_.Iris.GName) :
    BI.Timeless (PROP := IProp GF) (junitPhysInv (hlc := hlc) (GF := GF) bi_chan γ_chan γ_ch) :=
  junitPhysInv_timeless bi_chan γ_chan γ_ch

private theorem amg_subset_union_diff {A B : CoPset} (h : A ⊆ B) : A ∪ (B \ A) = B := by
  ext x
  simp only [_root_.Iris.Std.LawfulSet.mem_union, _root_.Iris.Std.LawfulSet.mem_diff]
  constructor
  · rintro (hxA | ⟨hxB, _⟩); exact h x hxA; exact hxB
  · intro hxB
    by_cases hxA : x ∈ A
    · exact Or.inl hxA
    · exact Or.inr ⟨hxB, hxA⟩

private theorem wp_junit_poll_loop {st : _root_.Iris.Stuckness} {E : CoPset}
    (hsub : ↑LLBC.Iris.syncN ⊆ E) {bi_chan : PL.BlockId} {γ_chan γ_ch : _root_.Iris.GName}
    (env : PL.Iris.VarEnv) (chVar tagVar condVar : PL.Var)
    {b_ch b_tag b_cond : PL.BlockId} {c_tag c_cond : PL.Cell}
    (hch : env chVar = some b_ch) (htag : env tagVar = some b_tag) (hcond : env condVar = some b_cond) :
    letI : _root_.Iris.InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
    _root_.Iris.CancelableInvariant.cinv ((LLBC.Iris.chanN .@ γ_ch) .@ (0 : Nat)) γ_chan
      (junitPhysInv bi_chan γ_chan γ_ch) -∗
    _root_.Iris.CancelableInvariant.own γ_chan _root_.Iris.Qp.threeQuarters -∗
    (⟨b_ch, 0⟩ ↦cell .ptr ⟨bi_chan, 0⟩) -∗
    (⟨b_tag, 0⟩ ↦cell c_tag) -∗
    (⟨b_cond, 0⟩ ↦cell c_cond) -∗
    WP (PL.Iris.toRuntimeStmt env (junitPollLoopStmt chVar tagVar condVar)) @ st; E {{ w,
      ∃ (tag : Int) (c1 : PL.Cell) (c_cond' : PL.Cell),
        ⌜w = PL.Iris.RtVal.val [.lit .unit] ∧ (tag = 1 ∨ tag = (-1))⌝ ∗
        (⟨b_ch, 0⟩ ↦cell .ptr ⟨bi_chan, 0⟩) ∗
        (⟨b_tag, 0⟩ ↦cell .lit (.int tag)) ∗
        (⟨b_cond, 0⟩ ↦cell c_cond') ∗
        (⟨bi_chan, 0⟩ ↦cell .lit (.int tag)) ∗
        (⟨bi_chan, 1⟩ ↦cell{.own 1} c1) ∗
        junitTok (GF := GF) γ_ch ∗
        junitShot γ_ch (if tag = 1 then true else false) }} := by
  letI : _root_.Iris.InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
  have hsub0 : (↑((LLBC.Iris.chanN .@ γ_ch) .@ (0 : Nat)) : CoPset) ⊆ E := junit_n0_sub hsub
  dsimp only [junitPollLoopStmt, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hch, htag, hcond]
  dsimp only
  iintro #Hcinv Ho_phys Hch Htag Hcond
  ihave Htag_ex : (iprop(∃ ct : PL.Cell, ⟨b_tag, 0⟩ ↦cell ct) : IProp GF) $$ [Htag]
  · iexists c_tag; iexact Htag
  ihave Hcond_ex : (iprop(∃ cc : PL.Cell, ⟨b_cond, 0⟩ ↦cell cc) : IProp GF) $$ [Hcond]
  · iexists c_cond; iexact Hcond
  iloeb as IH
  icases Htag_ex with ⟨%c_tag, Htag⟩
  icases Hcond_ex with ⟨%c_cond, Hcond⟩
  pl_steps
  iapply _root_.Iris.wp_atomic
  imod (_root_.Iris.CancelableInvariant.acc_strong E ((LLBC.Iris.chanN .@ γ_ch) .@ (0 : Nat))
      γ_chan _root_.Iris.Qp.threeQuarters (junitPhysInv bi_chan γ_chan γ_ch) hsub0) $$ Hcinv Ho_phys
    with ⟨Hphys, Ho_phys, Hclose⟩
  icases Hphys with >Hphys
  iunfold junitPhysInv at Hphys
  icases Hphys with (H0 | H1 | Hm1)
  · icases H0 with Hcell0
    imodintro
    iapply (PL.Iris.wp_atomic_load (s := st) (E := E \ ↑((LLBC.Iris.chanN .@ γ_ch) .@ (0 : Nat)))
      (addr := ⟨bi_chan, 0⟩) (c := .lit (.int 0))) $$ Hcell0
    iintro !> Hcell0'
    imod Hclose $$ %(E \ ↑((LLBC.Iris.chanN .@ γ_ch) .@ (0 : Nat))) [Hcell0'] with -
    · ileft; inext; iunfold junitPhysInv; ileft; iexact Hcell0'
    rw [amg_subset_union_diff hsub0]
    imodintro
    pl_steps
    rw [show (if True then (1 : Int) else 0) = 1 from rfl] at *
    dsimp only [PL.PLVal.int] at *
    pl_steps
    iapply PL.Iris.wp_loop_cont_zero
    iapply IH $$ Ho_phys Hch [Htag] [Hcond]
    · iexists (.lit (.int 0)); iexact Htag
    · iexists PL.Cell.true; iexact Hcond
  · icases H1 with ⟨%c1, Hcell1, Hc1, Ho_q, Htok, #Hshot⟩
    ihave Ho_full : _root_.Iris.CancelableInvariant.own γ_chan (1 : _root_.Iris.Qp) $$ [Ho_phys Ho_q]
    · have hcomb := Fractional.fractional
        (Φ := fun q => _root_.Iris.CancelableInvariant.own (GF := GF) γ_chan q)
        _root_.Iris.Qp.threeQuarters _root_.Iris.Qp.quarter
      rw [qp_threeQuarters_add_quarter_amg] at hcomb
      iapply hcomb.mpr; iframe Ho_phys Ho_q
    imodintro
    iapply (PL.Iris.wp_atomic_load (s := st) (E := E \ ↑((LLBC.Iris.chanN .@ γ_ch) .@ (0 : Nat)))
      (addr := ⟨bi_chan, 0⟩) (c := .lit (.int 1))) $$ Hcell1
    iintro !> Hcell1'
    imod Hclose $$ %(E \ ↑((LLBC.Iris.chanN .@ γ_ch) .@ (0 : Nat))) [Ho_full] with -
    · iright; iexact Ho_full
    rw [amg_subset_union_diff hsub0]
    imodintro
    pl_steps
    rw [show (if (1 : Int) = 0 then (1 : Int) else 0) = 0 from rfl] at *
    dsimp only [PL.PLVal.int] at *
    pl_steps
    iapply PL.Iris.wp_loop_brk_zero
    iintro !>
    iexists (1), c1, PL.Cell.false
    isplit; · ipureintro; exact ⟨rfl, Or.inl rfl⟩
    iframe Hch Htag Hcond Hcell1' Hc1 Htok
    simp only [↓reduceIte]
    iexact Hshot
  · icases Hm1 with ⟨%c1, Hcellm1, Hc1, Ho_q, Htok, #Hshot⟩
    ihave Ho_full : _root_.Iris.CancelableInvariant.own γ_chan (1 : _root_.Iris.Qp) $$ [Ho_phys Ho_q]
    · have hcomb := Fractional.fractional
        (Φ := fun q => _root_.Iris.CancelableInvariant.own (GF := GF) γ_chan q)
        _root_.Iris.Qp.threeQuarters _root_.Iris.Qp.quarter
      rw [qp_threeQuarters_add_quarter_amg] at hcomb
      iapply hcomb.mpr; iframe Ho_phys Ho_q
    imodintro
    iapply (PL.Iris.wp_atomic_load (s := st) (E := E \ ↑((LLBC.Iris.chanN .@ γ_ch) .@ (0 : Nat)))
      (addr := ⟨bi_chan, 0⟩) (c := .lit (.int (-1)))) $$ Hcellm1
    iintro !> Hcellm1'
    imod Hclose $$ %(E \ ↑((LLBC.Iris.chanN .@ γ_ch) .@ (0 : Nat))) [Ho_full] with -
    · iright; iexact Ho_full
    rw [amg_subset_union_diff hsub0]
    imodintro
    pl_steps
    rw [show (if (-1 : Int) = 0 then (1 : Int) else 0) = 0 from rfl] at *
    dsimp only [PL.PLVal.int] at *
    pl_steps
    iapply PL.Iris.wp_loop_brk_zero
    iintro !>
    iexists (-1), c1, PL.Cell.false
    isplit; · ipureintro; exact ⟨rfl, Or.inr rfl⟩
    iframe Hch Htag Hcond Hcellm1' Hc1 Htok
    simp only [show ¬ ((-1 : Int) = 1) by decide, ↓reduceIte]
    iexact Hshot

private theorem junit_cancel_res {E : CoPset} (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {γ_ch γ_res : _root_.Iris.GName} {Φ_child : Bool → IProp GF} {ok : Bool} :
    letI : _root_.Iris.InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
    _root_.Iris.CancelableInvariant.cinv ((LLBC.Iris.chanN .@ γ_ch) .@ (1 : Nat)) γ_res
      (junitResInv γ_ch γ_res Φ_child) -∗
    _root_.Iris.CancelableInvariant.own γ_res (1 : _root_.Iris.Qp).half -∗
    junitTok γ_ch -∗
    junitShot γ_ch ok ={E}=∗
    ▷ Φ_child ok := by
  letI : _root_.Iris.InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
  have hsub1 : (↑((LLBC.Iris.chanN .@ γ_ch) .@ (1 : Nat)) : CoPset) ⊆ E := junit_n1_sub hsub
  iintro #Hcinv Ho_res Htok #Hshot
  imod (_root_.Iris.CancelableInvariant.acc_strong E ((LLBC.Iris.chanN .@ γ_ch) .@ (1 : Nat))
      γ_res (1 : _root_.Iris.Qp).half (junitResInv γ_ch γ_res Φ_child) hsub1) $$ Hcinv Ho_res
    with ⟨Hres, Ho_res, Hclose⟩
  iunfold junitResInv at Hres
  icases Hres with (Hbad | Hdone)
  · icases Hbad with >Htok_bad
    iexfalso; iapply junitTok_excl $$ Htok Htok_bad
  · icases Hdone with ⟨%ok', >Hshot', >Ho_res', HΦ⟩
    icases junitShot_agree $$ Hshot Hshot' with %heq_ok
    subst heq_ok
    have hcomb := Fractional.fractional
      (Φ := fun q => _root_.Iris.CancelableInvariant.own (GF := GF) γ_res q)
      (1 : _root_.Iris.Qp).half (1 : _root_.Iris.Qp).half
    rw [_root_.Iris.Qp.half_add_half] at hcomb
    ihave Ho_full : _root_.Iris.CancelableInvariant.own γ_res (1 : _root_.Iris.Qp) $$ [Ho_res Ho_res']
    · iapply hcomb.mpr; iframe Ho_res Ho_res'
    imod Hclose $$ %(E \ ↑((LLBC.Iris.chanN .@ γ_ch) .@ (1 : Nat))) [Ho_full] with -
    · iright; iexact Ho_full
    rw [amg_subset_union_diff hsub1]
    imodintro; iexact HΦ

private theorem wp_junit_finish_val {st : _root_.Iris.Stuckness}
    {bi_chan : PL.BlockId} {γ_chan γ_ch γ_res : _root_.Iris.GName}
    {Φ_child : Bool → IProp GF} {c1 : PL.Cell} :
    letI : _root_.Iris.InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
    _root_.Iris.CancelableInvariant.cinv ((LLBC.Iris.chanN .@ γ_ch) .@ (0 : Nat)) γ_chan
      (junitPhysInv bi_chan γ_chan γ_ch) -∗
    _root_.Iris.CancelableInvariant.own γ_chan _root_.Iris.Qp.quarter -∗
    _root_.Iris.CancelableInvariant.cinv ((LLBC.Iris.chanN .@ γ_ch) .@ (1 : Nat)) γ_res
      (junitResInv γ_ch γ_res Φ_child) -∗
    _root_.Iris.CancelableInvariant.own γ_res (1 : _root_.Iris.Qp).half -∗
    junitPending γ_ch -∗
    (⟨bi_chan, 1⟩ ↦cell c1) -∗
    Φ_child true -∗
    WP (PL.Iris.Expr.atomicStore (.val (.val [.ptr ⟨bi_chan, 0⟩])) (.val (.val [.lit (.int 1)])))
      @ st; ⊤ {{ _w, iprop(True) }} := by
  letI : _root_.Iris.InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
  have hsub0 : (↑((LLBC.Iris.chanN .@ γ_ch) .@ (0 : Nat)) : CoPset) ⊆ ⊤ := junit_n0_sub syncN_sub_top_amg
  have hsub1 : (↑((LLBC.Iris.chanN .@ γ_ch) .@ (1 : Nat)) : CoPset) ⊆ ⊤ := junit_n1_sub syncN_sub_top_amg
  iintro #Hcinv0 Ho_chan #Hcinv1 Ho_res Hpend Hc1 HΦ
  iapply _root_.Iris.fupd_wp
  imod (_root_.Iris.CancelableInvariant.acc hsub1) $$ Hcinv1 Ho_res with ⟨Hres, Ho_res, Hclose1⟩
  iunfold junitResInv at Hres
  icases Hres with (Htok | Hbad)
  · icases Htok with >Htok
    imod (junit_shoot true) $$ Hpend with #Hshot
    imod Hclose1 $$ [Ho_res HΦ] with -
    · inext; iunfold junitResInv; iright
      iexists true; iframe Hshot Ho_res HΦ
    imodintro
    iapply _root_.Iris.wp_atomic
    imod (_root_.Iris.CancelableInvariant.acc hsub0) $$ Hcinv0 Ho_chan with ⟨Hphys, Ho_chan, Hclose0⟩
    icases Hphys with >Hphys
    iunfold junitPhysInv at Hphys
    icases Hphys with (H0 | H1 | Hm1)
    · icases H0 with Hcell0
      imodintro
      iapply (PL.Iris.wp_atomic_store (s := st)
        (E := ⊤ \ ↑((LLBC.Iris.chanN .@ γ_ch) .@ (0 : Nat)))
        (addr := ⟨bi_chan, 0⟩) (old_c := .lit (.int 0)) (c := .lit (.int 1))) $$ Hcell0
      iintro !> Hcell1
      imod Hclose0 $$ [Hcell1 Hc1 Ho_chan Htok] with -
      · inext; iunfold junitPhysInv; iright; ileft
        iexists c1; iframe Hcell1 Hc1 Ho_chan Htok Hshot
      imodintro; ipureintro; trivial
    · icases H1 with ⟨%_, _, _, _, Htok_bad, _⟩
      iexfalso; iapply junitTok_excl $$ Htok Htok_bad
    · icases Hm1 with ⟨%_, _, _, _, Htok_bad, _⟩
      iexfalso; iapply junitTok_excl $$ Htok Htok_bad
  · icases Hbad with ⟨%_, >Hshot_bad, _⟩
    iexfalso; iapply junitPending_shot_excl $$ Hpend Hshot_bad

private theorem wp_junit_finish_panic {st : _root_.Iris.Stuckness}
    {bi_chan : PL.BlockId} {γ_chan γ_ch γ_res : _root_.Iris.GName}
    {Φ_child : Bool → IProp GF} :
    letI : _root_.Iris.InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
    _root_.Iris.CancelableInvariant.cinv ((LLBC.Iris.chanN .@ γ_ch) .@ (0 : Nat)) γ_chan
      (junitPhysInv bi_chan γ_chan γ_ch) -∗
    _root_.Iris.CancelableInvariant.own γ_chan _root_.Iris.Qp.quarter -∗
    _root_.Iris.CancelableInvariant.cinv ((LLBC.Iris.chanN .@ γ_ch) .@ (1 : Nat)) γ_res
      (junitResInv γ_ch γ_res Φ_child) -∗
    _root_.Iris.CancelableInvariant.own γ_res (1 : _root_.Iris.Qp).half -∗
    junitPending γ_ch -∗
    (⟨bi_chan, 1⟩ ↦cell PL.Cell.bot) -∗
    Φ_child false -∗
    WP (PL.Iris.Expr.atomicStore (.val (.val [.ptr ⟨bi_chan, 0⟩])) (.val (.val [.lit (.int (-1))])))
      @ st; ⊤ {{ _w, iprop(True) }} := by
  letI : _root_.Iris.InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
  have hsub0 : (↑((LLBC.Iris.chanN .@ γ_ch) .@ (0 : Nat)) : CoPset) ⊆ ⊤ := junit_n0_sub syncN_sub_top_amg
  have hsub1 : (↑((LLBC.Iris.chanN .@ γ_ch) .@ (1 : Nat)) : CoPset) ⊆ ⊤ := junit_n1_sub syncN_sub_top_amg
  iintro #Hcinv0 Ho_chan #Hcinv1 Ho_res Hpend Hc1 HΦ
  iapply _root_.Iris.fupd_wp
  imod (_root_.Iris.CancelableInvariant.acc hsub1) $$ Hcinv1 Ho_res with ⟨Hres, Ho_res, Hclose1⟩
  iunfold junitResInv at Hres
  icases Hres with (Htok | Hbad)
  · icases Htok with >Htok
    imod (junit_shoot false) $$ Hpend with #Hshot
    imod Hclose1 $$ [Ho_res HΦ] with -
    · inext; iunfold junitResInv; iright
      iexists false; iframe Hshot Ho_res HΦ
    imodintro
    iapply _root_.Iris.wp_atomic
    imod (_root_.Iris.CancelableInvariant.acc hsub0) $$ Hcinv0 Ho_chan with ⟨Hphys, Ho_chan, Hclose0⟩
    icases Hphys with >Hphys
    iunfold junitPhysInv at Hphys
    icases Hphys with (H0 | H1 | Hm1)
    · icases H0 with Hcell0
      imodintro
      iapply (PL.Iris.wp_atomic_store (s := st)
        (E := ⊤ \ ↑((LLBC.Iris.chanN .@ γ_ch) .@ (0 : Nat)))
        (addr := ⟨bi_chan, 0⟩) (old_c := .lit (.int 0)) (c := .lit (.int (-1)))) $$ Hcell0
      iintro !> Hcellm1
      imod Hclose0 $$ [Hcellm1 Hc1 Ho_chan Htok] with -
      · inext; iunfold junitPhysInv; iright; iright
        iexists PL.Cell.bot; iframe Hcellm1 Hc1 Ho_chan Htok Hshot
      imodintro; ipureintro; trivial
    · icases H1 with ⟨%_, _, _, _, Htok_bad, _⟩
      iexfalso; iapply junitTok_excl $$ Htok Htok_bad
    · icases Hm1 with ⟨%_, _, _, _, Htok_bad, _⟩
      iexfalso; iapply junitTok_excl $$ Htok Htok_bad
  · icases Hbad with ⟨%_, >Hshot_bad, _⟩
    iexfalso; iapply junitPending_shot_excl $$ Hpend Hshot_bad

private theorem wp_threadRoot_junit_child {st : _root_.Iris.Stuckness}
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    {cbName : LLBC.FunName} {cb_sig : LLBC.FunSig} {cb_sem : LLBCSharp.FnSem SpecE}
    {cb_locals : List (LLBCSharp.Var × LLBCSharp.Ty)} {cb_retVar : LLBCSharp.Var}
    {cb_body : LLBCSharp.Stmt} {τ_Env : LLBC.Ty}
    (hcb_fd : lp.toSymbolicProg.findFun? cbName =
      some { cb_sig.toSymbolicStub with locals := cb_locals, retVar := cb_retVar, body := cb_body })
    (hcb_sem : lp.fnEnv cbName = some cb_sem)
    (hsig_eq : cb_sig =
      { name := cbName, regions := [], params := [("env", τ_Env)], retTy := .unit, emitBack := Bool.false })
    (henv_nb : τ_Env.hasBorrows = Bool.false)
    (henv_send : τ_Env.isSend = Bool.true)
    {γt_parent γt_child : LLBC.ThreadId}
    {v_env : LLBC.Val} {hv_env : LLBC.DataVal} {vs_env : PL.PLVal}
    (hll_env : v_env.isLLBC = Bool.true)
    (htm_env : LLBCSharp.IrisWP.TyMatchesLLBC (LLBCSharp.toSymbolicTy τ_Env) v_env hv_env)
    {bi_chan : PL.BlockId} {γ_chan γ_ch γ_res : _root_.Iris.GName}
    {Φ_child : Bool → IProp GF} :
    letI : _root_.Iris.InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
    letI : LLBC.Iris.LLBCGS hlc GF := linkedProgGS lp
    letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt_child }
    □ (∀ (γt' : LLBC.ThreadId) (E' : CoPset), ⌜↑LLBC.Iris.syncN ⊆ E'⌝ -∗
        @LLBCSharp.IrisWP.ProgFnSpecs hlc γt' st E' GF _ SpecE
          { mspecs := MSpecs γt' } lp.toSymbolicProg lp.fnEnv) -∗
    LLBC.Iris.LLBCThread γt_child -∗
    LLBC.Iris.ownVal γt_parent v_env vs_env -∗
    (⟨bi_chan, 1⟩ ↦slice [PL.Cell.bot]) -∗
    _root_.Iris.CancelableInvariant.cinv ((LLBC.Iris.chanN .@ γ_ch) .@ (0 : Nat)) γ_chan
      (junitPhysInv (hlc := hlc) (GF := GF) bi_chan γ_chan γ_ch) -∗
    _root_.Iris.CancelableInvariant.own γ_chan _root_.Iris.Qp.quarter -∗
    _root_.Iris.CancelableInvariant.cinv ((LLBC.Iris.chanN .@ γ_ch) .@ (1 : Nat)) γ_res
      (junitResInv γ_ch γ_res Φ_child) -∗
    _root_.Iris.CancelableInvariant.own γ_res (1 : _root_.Iris.Qp).half -∗
    junitPending γ_ch -∗
    ▷ wpWith (MSpecs γt_child) ⊤ (Φ_child false) (cb_sem [hv_env]) (fun _ => Φ_child true) -∗
    WP (PL.Iris.Expr.threadRoot ⟨bi_chan, 0⟩
        (PL.Iris.Expr.call cbName (PL.Iris.EctxItem.valExprs [vs_env]))) @ st; ⊤ {{ _w, iprop(True) }} := by
  letI : _root_.Iris.InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
  letI : LLBC.Iris.LLBCGS hlc GF := linkedProgGS lp
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt_child }
  iintro #HAll Hth Hown_env Hsl_pad #Hcinv0 Ho_chan #Hcinv1 Ho_res Hpend Hwp_cb
  have henv_send_sym : (LLBCSharp.toSymbolicTy τ_Env).isSend = Bool.true :=
    (amg_isSend_toSymbolicTy τ_Env).trans henv_send
  ihave Hown_env_c : LLBC.Iris.ownVal γt_child v_env vs_env $$ [Hown_env]
  · iapply LLBCSharp.IrisWP.tyMatchesLLBC_send henv_send_sym htm_env $$ Hown_env
  have hlen_pls_cb : ([vs_env] : List PL.PLVal).length = cb_sig.toSymbolicStub.params.length := by
    rw [hsig_eq]; rfl
  let idx_cb : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := SpecE) lp.toSymbolicProg :=
    { fnName := cbName
      fd := { cb_sig.toSymbolicStub with locals := cb_locals, retVar := cb_retVar, body := cb_body }
      hfd := hcb_fd
      arg_pls := [vs_env]
      arg_llbcs := [v_env]
      arg_hvs := [hv_env]
      shrArgs := []
      hlen_pls := hlen_pls_cb
      Φ_panic := Φ_child false
      Ψ_itree := fun _ => Φ_child true }
  iapply PL.Iris.wp_threadRoot_bind
  ihave HProg := HAll $$ %γt_child %⊤ []
  · ipureintro; exact syncN_sub_top_amg
  iunfold LLBCSharp.IrisWP.ProgFnSpecs at HProg
  iunfold LLBC.Iris.LAllFnSpecs at HProg
  iunfold LLBC.Iris.LWP at HProg
  ihave Hcb_call := HProg $$ %idx_cb [Hown_env_c Hwp_cb] Hth
  · unfold LLBCSharp.IrisWP.funSpecPre
    iexists cb_sem
    have htm_cb : List.Forall₂
        (fun p v_hv => LLBCSharp.IrisWP.TyMatchesLLBC p.2 v_hv.1 v_hv.2)
        idx_cb.fd.params (idx_cb.arg_llbcs.zip idx_cb.arg_hvs) := by
      dsimp only [idx_cb]; rw [hsig_eq]; exact .cons htm_env .nil
    have henv_nb_sym : (LLBCSharp.toSymbolicTy τ_Env).hasBorrows = Bool.false :=
      (amg_hasBorrows_toSymbolicTy τ_Env).trans henv_nb
    have hleaves_nil : LLBCSharp.IrisWP.llbcShrLeaves (LLBCSharp.toSymbolicTy τ_Env) v_env hv_env = [] :=
      LLBCSharp.IrisWP.llbcShrLeaves_eq_nil_of_hasBorrows_false henv_nb_sym v_env hv_env
    have hshr_cb : LLBCSharp.IrisWP.ShrTokMatch idx_cb.shrArgs
        ((idx_cb.fd.params.zip (idx_cb.arg_llbcs.zip idx_cb.arg_hvs)).flatMap
          fun q => LLBCSharp.IrisWP.llbcShrLeaves q.1.2 q.2.1 q.2.2) := by
      dsimp only [idx_cb]; rw [hsig_eq]
      simp only [LLBC.FunSig.toSymbolicStub, List.map, List.zip_cons_cons, List.zip_nil_left,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, hleaves_nil]
      exact .nil
    have hlen_ll_cb : idx_cb.arg_llbcs.length = idx_cb.fd.params.length := by
      dsimp only [idx_cb]; rw [hsig_eq]; rfl
    have hlen_hv_cb : idx_cb.arg_hvs.length = idx_cb.fd.params.length := by
      dsimp only [idx_cb]; rw [hsig_eq]; rfl
    isplit; · ipureintro; exact ⟨hcb_sem, hlen_ll_cb, hlen_hv_cb, htm_cb, hshr_cb⟩
    isplitl [Hown_env_c]
    · dsimp only [idx_cb, List.zip, List.zipWith]
      iapply BI.BigSepL.bigSepL_cons.mpr
      isplitl [Hown_env_c]
      · isplit; · ipureintro; exact hll_env
        · iexact Hown_env_c
      · iapply BI.BigSepL.bigSepL_nil.mpr; itrivial
    isplitl []
    · dsimp only [idx_cb, List.map, LLBCSharp.IrisWP.rawShrTokBag]; ipureintro; trivial
    · iintro !>
      irevert Hwp_cb
      dsimp only [idx_cb, wpMWith]
      iintro H; iexact H
  irevert Hcb_call
  dsimp only [LLBCSharp.IrisWP.funSpecFn, LLBCSharp.IrisWP.funSpecArgs, idx_cb]
  iintro Hcb_call
  iapply _root_.Iris.wp_wand $$ Hcb_call
  iintro %w_cb ⟨_, Hpost⟩
  cases w_cb with
  | eff eff =>
    cases eff with
    | panic =>
      irevert Hpost
      dsimp only [LLBCSharp.IrisWP.funSpecPost, idx_cb]
      iintro Hpanic
      iapply PL.Iris.wp_threadRoot_panic
      iintro !>
      iapply _root_.Iris.fupd_wp
      imod Hpanic
      imodintro
      icases (PL.Iris.pointsToSlice_singleton ⟨bi_chan, 1⟩ (.own 1) PL.Cell.bot).mp $$ Hsl_pad with Hc1_bot
      iapply (wp_junit_finish_panic (hlc := hlc) (GF := GF)) $$
        Hcinv0 Ho_chan Hcinv1 Ho_res Hpend Hc1_bot Hpanic
    | ret | brk _ | cont _ =>
      irevert Hpost; dsimp only [LLBCSharp.IrisWP.funSpecPost]; iintro Hbad; iexfalso; iexact Hbad
  | val vs_ret =>
    irevert Hpost
    dsimp only [LLBCSharp.IrisWP.funSpecPost, idx_cb]
    iintro ⟨%v_ret_llbc, %hv_ret, %backHVs, %shrRets,
      ⟨%hlen_ret, _, _, _, _, _, _⟩, Hown_ret, _, Hfupd_k, _⟩
    have hlen_ret' : vs_ret.length = 1 := by
      rw [hsig_eq] at hlen_ret; exact hlen_ret
    obtain ⟨c1_ret, rfl⟩ := list_exists_1_of_len_eq hlen_ret'
    iapply PL.Iris.wp_threadRoot_val
    iintro !>
    dsimp only [List.isEmpty]
    simp only [Bool.false_eq_true, ↓reduceIte]
    iapply PL.Iris.wp_seq
    rw [show ({ blockId := bi_chan } : PL.Addr).shift 1 = ⟨bi_chan, 1⟩ from rfl]
    iapply (PL.Iris.wp_store (old_vs := [PL.Cell.bot]) (v := [c1_ret]) (by simp) rfl) $$ Hsl_pad
    iintro !> Hsl_vs
    iintro !>
    icases (PL.Iris.pointsToSlice_singleton ⟨bi_chan, 1⟩ (.own 1) c1_ret).mp $$ Hsl_vs with Hc1_ret
    iapply _root_.Iris.fupd_wp
    imod Hfupd_k
    imodintro
    iapply _root_.Iris.wp_wand $$ [Hcinv0 Ho_chan Hcinv1 Ho_res Hpend Hc1_ret Hfupd_k Hown_ret]
    · iapply (wp_junit_finish_val (hlc := hlc) (GF := GF)) $$
        Hcinv0 Ho_chan Hcinv1 Ho_res Hpend Hc1_ret Hfupd_k
    · iintro %_ _; exact BI.true_intro

theorem spawnJoinUnit_sound [MutexGuardGpreS GF] [ArcGpreS GF] {st : _root_.Iris.Stuckness}
    {lp : LinkedProg SpecE} {fnEnv : LLBCSharp.FnEnv SpecE}
    {cbName : LLBC.FunName} {cb_sig : LLBC.FunSig} {cb_sem : LLBCSharp.FnSem SpecE}
    {cb_locals : List (LLBCSharp.Var × LLBCSharp.Ty)} {cb_retVar : LLBCSharp.Var}
    {cb_body : LLBCSharp.Stmt} {τ_Env : LLBC.Ty} {name : String}
    (hfn : fnEnv = lp.fnEnv)
    (hfind_sem : lp.fnEnv name = some (spawnJoinUnitExtern cbName τ_Env name).fSem)
    (hcb_fd : lp.toSymbolicProg.findFun? cbName =
      some { cb_sig.toSymbolicStub with locals := cb_locals, retVar := cb_retVar, body := cb_body })
    (hcb_sem : lp.fnEnv cbName = some cb_sem)
    (hsig_eq : cb_sig =
      { name := cbName, regions := [], params := [("env", τ_Env)], retTy := .unit, emitBack := Bool.false })
    (henv_nb : τ_Env.hasBorrows = Bool.false)
    (henv_send : τ_Env.isSend = Bool.true)
    (hadt_ju : HasJoinUnitAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF))) :
    letI : _root_.Iris.InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
    letI : LLBC.Iris.LLBCGS hlc GF := linkedProgGS lp
    ExternFnBodySound st (GF := GF) (amgMSpecs (hlc := hlc) (GF := GF) fnEnv)
      lp (spawnJoinUnitExtern cbName τ_Env name) := by
  subst fnEnv
  letI : _root_.Iris.InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
  letI : LLBC.Iris.LLBCGS hlc GF := linkedProgGS lp
  have henv_nb_sym : (LLBCSharp.toSymbolicTy τ_Env).hasBorrows = Bool.false :=
    (amg_hasBorrows_toSymbolicTy τ_Env).trans henv_nb
  have henv_mut_sym : (LLBCSharp.toSymbolicTy τ_Env).hasMutBorrows = Bool.false :=
    LLBCSharp.IrisWP.hasMutBorrows_false_of_hasBorrows_false henv_nb_sym
  refine externFnBodySound_fSem_unary_plain (hlc := hlc) (st := st) (GF := GF)
    (lp := lp) (ef := spawnJoinUnitExtern cbName τ_Env name) hfind_sem rfl henv_nb_sym rfl ?_
  intro _ γt E hsub i hi_fn hi_fd hv_env vs_env v_env hvs_eq hv_eq hhv_eq hshr_nil
    hplain_sym calleeEnv b_env localBlocks' retBlock hlb_len hcal
  letI : HasMagicSpecs GF SpecE := { mspecs := amgMSpecs lp.fnEnv γt }
  have hplain_env : LLBC.OwnPlainValTyLLBC τ_Env v_env hv_env := by
    have h := LLBCSharp.IrisWP.OwnPlainValTy.to_llbc.mp hplain_sym
    rwa [UnsafeCellLib.toLLBCTy_toSymbolicTy τ_Env] at h
  have htm_env : LLBCSharp.IrisWP.TyMatchesLLBC (LLBCSharp.toSymbolicTy τ_Env) v_env hv_env :=
    .plain henv_nb_sym hplain_sym
  dsimp only [spawnJoinUnitExtern, spawnJoinUnitPLDecl, List.length] at hlb_len
  obtain ⟨b_ch, rfl⟩ := list_exists_1_of_len_eq hlb_len
  iintro #Hprog #HAll Hown_env Hwp Hret_sz Hret_sl Hbenv_sz Hbenv_sl Hloc
  irevert Hloc
  dsimp only [spawnJoinUnitExtern, spawnJoinUnitPLDecl, List.zip, List.zipWith, List.map, List.replicate]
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
  dsimp only [spawnJoinUnitExtern, spawnJoinUnitSem]
  rw [wpWith_bind_eq, MagicSpecs.wpWith_specE_call]
  iintro Hwp
  ihave Hspec := (amgMSpecs_domain_spawnUnit lp.fnEnv γt
    (SpecCall.mk "spawn_unit" "joinable" [.adt cbName .unit, hv_env]
      none (.data (.adt "JoinUnit" .nat)))
    E _ rfl) $$ Hwp
  irevert Hspec
  dsimp only [spawnUnitExtraSpecs, magicSpecsOfCont, spawnUnitContTbl]
  rw [condContSpec_run (GF := GF)]
  simp only [_root_.and_self, ↓reduceIte]
  rw [optContSpec_run (GF := GF), hcb_sem]
  dsimp only [spawnUnitContSpec]
  iintro Hspec
  icases (PL.Iris.pointsToSlice_singleton ⟨b_ch, 0⟩ (.own 1) .bot).mp $$ Hbch_sl with Hbch_cell
  iapply LLBC.Iris.lwp_of_wp
  iapply (wp_callWrap_bind (lbs := [b_env, b_ch]) (retBlock := retBlock) (retSz := 1))
  dsimp only [List.map, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [h_env, h_ch, h_ret]
  dsimp only
  pl_steps
  iintro %bi_chan Hbi_sz Hbi_sl
  have hrep_split : List.replicate 2 PL.Cell.bot = [PL.Cell.bot, PL.Cell.bot] := rfl
  irevert Hbi_sl
  rw [hrep_split, PL.Iris.pointsToSlice_cons ⟨bi_chan, 0⟩ (.own 1) PL.Cell.bot [PL.Cell.bot]]
  iintro ⟨Hcell0, Hsl_pad⟩
  pl_steps
  iapply _root_.Iris.fupd_wp
  imod Hspec with ⟨%Φ_child, Hchild_it, Hk⟩
  imod LLBC.Iris.llbcThread_alloc_empty with ⟨%γt_child, Hth_c⟩
  imod (junit_alloc (GF := GF)) with ⟨%γ_ch, Htok, Hpend⟩
  imod (_root_.Iris.CancelableInvariant.alloc_cofinite [] E ((LLBC.Iris.chanN .@ γ_ch) .@ (1 : Nat)))
    with ⟨%γ_res, _, Ho_res_full, Halloc_res⟩
  imod Halloc_res $$ %(junitResInv γ_ch γ_res Φ_child) [Htok] with #Hcinv1
  · inext; iunfold junitResInv; ileft; iexact Htok
  have ho_res_comb := Fractional.fractional
    (Φ := fun q => _root_.Iris.CancelableInvariant.own (GF := GF) γ_res q)
    (1 : _root_.Iris.Qp).half (1 : _root_.Iris.Qp).half
  rw [_root_.Iris.Qp.half_add_half] at ho_res_comb
  icases ho_res_comb.mp $$ Ho_res_full with ⟨Ho_res_p, Ho_res_c⟩
  imod (_root_.Iris.CancelableInvariant.alloc_cofinite [] E ((LLBC.Iris.chanN .@ γ_ch) .@ (0 : Nat)))
    with ⟨%γ_chan, _, Ho_chan_full, Halloc_chan⟩
  imod Halloc_chan $$ %(junitPhysInv bi_chan γ_chan γ_ch) [Hcell0] with #Hcinv0
  · inext; iunfold junitPhysInv; ileft; iexact Hcell0
  have ho_chan_comb1 := Fractional.fractional
    (Φ := fun q => _root_.Iris.CancelableInvariant.own (GF := GF) γ_chan q)
    (1 : _root_.Iris.Qp).half (1 : _root_.Iris.Qp).half
  rw [_root_.Iris.Qp.half_add_half] at ho_chan_comb1
  icases ho_chan_comb1.mp $$ Ho_chan_full with ⟨Ho_chan_jh, Ho_chan_h2⟩
  have ho_chan_comb2 := Fractional.fractional
    (Φ := fun q => _root_.Iris.CancelableInvariant.own (GF := GF) γ_chan q)
    _root_.Iris.Qp.quarter _root_.Iris.Qp.quarter
  rw [show _root_.Iris.Qp.quarter + _root_.Iris.Qp.quarter = (1 : _root_.Iris.Qp).half from
    Subtype.ext (by grind)] at ho_chan_comb2
  icases ho_chan_comb2.mp $$ Ho_chan_h2 with ⟨Ho_chan_p, Ho_chan_c⟩
  imod (junitReg_alloc bi_chan γ_chan) with ⟨%jid, #Hreg⟩
  ihave Htok_ju : junitToken jid Φ_child $$ [Ho_chan_p Ho_res_p]
  · iunfold junitToken
    iexists bi_chan, γ_chan, γ_ch, γ_res
    iframe Hreg Hcinv0 Ho_chan_p Hcinv1 Ho_res_p
  imod Hk $$ %jid Htok_ju with Hwp_ret
  irevert Hwp_ret
  rw [wpWith_ret]
  iintro HΨ
  imod HΨ
  imodintro
  rw [show [PL.Iris.Expr.val (.val vs_env)] = PL.Iris.EctxItem.valExprs [vs_env] from rfl]
  iapply PL.Iris.wp_fork_chan
    $$ [HΨ Hbi_sz Ho_chan_jh Hbch_sz Hbch_cell Hbenv_sz Hbenv_sl Hret_sz Hret_sl]
       [Hth_c Hown_env Hsl_pad Ho_chan_c Ho_res_c Hpend Hchild_it]
  · iintro !> !>
    pl_steps
    let v_ret_llbc : LLBC.Val :=
      .adt joinUnitSpec (.nat jid) (.prod (.nat bi_chan) (.nat γ_chan)) [.ptr ⟨bi_chan, 0⟩]
    have hplain_ret : LLBC.OwnPlainValTyLLBC (.adt joinUnitSpec) v_ret_llbc
        (.adt "JoinUnit" (.nat jid)) :=
      .adt (.nat jid) (by simp [LLBC.AdtSpec.sizeof])
    have hju_nb_sym : (LLBCSharp.toSymbolicTy (.adt joinUnitSpec)).hasBorrows = Bool.false := rfl
    have hju_mut_sym : (LLBCSharp.toSymbolicTy (.adt joinUnitSpec)).hasMutBorrows = Bool.false := rfl
    have htm_ret : LLBCSharp.IrisWP.TyMatchesLLBC
        (LLBCSharp.toSymbolicTy (.adt joinUnitSpec)) v_ret_llbc (.adt "JoinUnit" (.nat jid)) :=
      .plain hju_nb_sym
        (LLBCSharp.IrisWP.OwnPlainValTy.to_llbc.mpr
          (by simpa [UnsafeCellLib.toLLBCTy_toSymbolicTy] using hplain_ret))
    iapply (@UnsafeAutomation.extern_post_plain hlc GF _ SpecE { mspecs := amgMSpecs lp.fnEnv γt }
      γt E lp.toSymbolicProg i [.ptr ⟨bi_chan, 0⟩] v_ret_llbc (.adt "JoinUnit" (.nat jid))
      (by rw [hi_fd]
          dsimp only [spawnJoinUnitExtern, spawnJoinUnitSig, LLBC.FunSig.toSymbolicStub,
            LLBCSharp.FunDecl.hasMutSignature, List.map, List.any]
          rw [henv_mut_sym, hju_mut_sym]; rfl)
      (by rw [hi_fd]; rfl) rfl rfl (by rw [hi_fd]; rfl) (by rw [hi_fd]; exact htm_ret) (by rw [hi_fd]; rfl))
      $$ [Hbi_sz Ho_chan_jh] [HΨ] []
    · iunfold LLBC.Iris.ownVal
      iunfold LLBC.Iris.HasValConcretizes
      isplit; · ipureintro; exact ⟨rfl, by simp [LLBC.AdtSpec.sizeof]⟩
      iunfold LLBC.Iris.ownValCellsNoAddr
      isplit; · ipureintro; simp [LLBC.AdtSpec.sizeof]
      rw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl]
      erw [hadt_ju]
      dsimp only [joinUnitSemAdtEntry]
      isplit; · ipureintro; rfl
      iframe Hreg Hbi_sz Ho_chan_jh
    · imodintro; iexact HΨ
    · rw [hi_fd]; simp [LLBC.FunSig.toSymbolicStub]
      ipureintro; trivial
  · iintro !>
    ihave Hchild_it_c :
        ▷ wpWith (amgMSpecs lp.fnEnv γt_child) ⊤ (Φ_child false)
          (cb_sem [hv_env]) (fun _ => Φ_child true) $$ [Hchild_it]
    · iapply Hchild_it
    iapply (wp_threadRoot_junit_child (st := st) (lp := lp) (MSpecs := amgMSpecs lp.fnEnv)
        (cbName := cbName) (cb_sig := cb_sig) (cb_sem := cb_sem) (τ_Env := τ_Env)
        hcb_fd hcb_sem hsig_eq henv_nb henv_send hplain_env.to_ownPlainValLLBC.isLLBC htm_env)
      $$ HAll Hth_c Hown_env Hsl_pad Hcinv0 Ho_chan_c Hcinv1 Ho_res_c Hpend Hchild_it_c

theorem joinUnit_sound [MutexGuardGpreS GF] [ArcGpreS GF] {st : _root_.Iris.Stuckness}
    {lp : LinkedProg SpecE} {fnEnv : LLBCSharp.FnEnv SpecE} {name : String}
    (hfind_sem : lp.fnEnv name = some (joinUnitExtern name).fSem)
    (hadt_ju : HasJoinUnitAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF))) :
    letI : _root_.Iris.InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
    letI : LLBC.Iris.LLBCGS hlc GF := linkedProgGS lp
    ExternFnBodySound st (GF := GF) (amgMSpecs (hlc := hlc) (GF := GF) fnEnv)
      lp (joinUnitExtern name) := by
  letI : _root_.Iris.InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
  letI : LLBC.Iris.LLBCGS hlc GF := linkedProgGS lp
  refine externFnBodySound_fSem_unary_plain (hlc := hlc) (st := st) (GF := GF)
    (lp := lp) (ef := joinUnitExtern name) hfind_sem rfl rfl rfl ?_
  intro _ γt E hsub i hi_fn hi_fd hv_h vs_h v_h hvs_eq hv_eq hhv_eq hshr_nil
    hplain_sym calleeEnv b_h localBlocks' retBlock hlb_len hcal
  letI : HasMagicSpecs GF SpecE := { mspecs := amgMSpecs fnEnv γt }
  have hplain_h : LLBC.OwnPlainValTyLLBC (.adt joinUnitSpec) v_h hv_h := by
    have h := LLBCSharp.IrisWP.OwnPlainValTy.to_llbc.mp hplain_sym
    rwa [UnsafeCellLib.toLLBCTy_toSymbolicTy (.adt joinUnitSpec)] at h
  cases hplain_h with
  | @adt _ _ ownAux_h vs_jh hmv _ =>
  obtain ⟨jid, rfl⟩ := ModelValHasTy.inv_nat hmv
  dsimp only [joinUnitExtern, joinUnitPLDecl, List.length] at hlb_len
  obtain ⟨b_tag, b_cond, b_ok, rfl⟩ := list_exists_3_of_len_eq hlb_len
  iintro #Hprog #HAll Hown_h Hwp Hret_sz Hret_sl Hbh_sz Hbh_sl Hloc
  irevert Hloc
  dsimp only [joinUnitExtern, joinUnitPLDecl, List.zip, List.zipWith, List.map, List.replicate]
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
  iintro ⟨Htag_sz, Htag_sl, Hcond_sz, Hcond_sl, Hok_sz, Hok_sl, _⟩
  unpack_callee_frame
  iunfold LLBC.Iris.ownVal at Hown_h
  iunfold LLBC.Iris.HasValConcretizes at Hown_h
  iunfold LLBC.Iris.ownValCellsNoAddr at Hown_h
  icases Hown_h with ⟨%hconc_ju, _, Hown_h⟩
  obtain ⟨hvs_ju_eq, _⟩ := hconc_ju
  subst hvs_ju_eq
  irevert Hown_h
  rw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl]
  erw [hadt_ju]
  iintro Hown_h
  decode_model_val ownAux_h using [joinUnitSemAdtEntry]
  rename_i bi_reg γ_chan_reg
  dsimp only [joinUnitSemAdtEntry]
  icases Hown_h with ⟨%hvs_h_eq, #Hreg_h, Hbi_sz, Ho_chan_ju⟩
  irevert Hwp
  dsimp only [joinUnitExtern, joinUnitSem]
  erw [wpWith_bind_eq, MagicSpecs.wpWith_specE_call]
  iintro Hwp
  ihave Hspec := (amgMSpecs_domain_joinUnit fnEnv γt
    (SpecCall.mk "join_unit" "join" [.adt "JoinUnit" (.nat jid)] none (.data .bool))
    E _ rfl) $$ Hwp
  irevert Hspec
  erw [show joinUnitMagicSpecs.run
      ⟨"join_unit", "join", [.adt "JoinUnit" (.nat jid)], none, .data .bool⟩ E _ =
      (condContSpec (GF := GF) (("join" : String) = "join" ∧ ("JoinUnit" : String) = "JoinUnit")
        (joinUnitContSpec jid "join" [.adt "JoinUnit" (.nat jid)] none)).run E _ from rfl]
  rw [condContSpec_run (GF := GF)]
  simp only [_root_.and_self, ↓reduceIte]
  dsimp only [joinUnitContSpec]
  iintro Hspec
  injection hvs_h_eq with h_elem
  subst h_elem
  icases (PL.Iris.pointsToSlice_singleton ⟨b_h, 0⟩ (.own 1) (.ptr ⟨bi_reg, 0⟩)).mp $$ Hbh_sl with Hbh_cell
  icases (PL.Iris.pointsToSlice_singleton ⟨b_tag, 0⟩ (.own 1) .bot).mp $$ Htag_sl with Htag_cell
  icases (PL.Iris.pointsToSlice_singleton ⟨b_cond, 0⟩ (.own 1) .bot).mp $$ Hcond_sl with Hcond_cell
  icases (PL.Iris.pointsToSlice_singleton ⟨b_ok, 0⟩ (.own 1) .bot).mp $$ Hok_sl with Hok_cell
  iapply LLBC.Iris.lwp_of_wp
  iapply (wp_callWrap_bind (lbs := [b_h, b_tag, b_cond, b_ok]) (retBlock := retBlock) (retSz := 1))
  iapply _root_.Iris.fupd_wp
  imod Hspec with ⟨%Φ_child, Htok_ju, Hk⟩
  iunfold junitToken at Htok_ju
  icases Htok_ju with ⟨%bi_chan, %γ_chan, %γ_ch, %γ_res, #Hreg_j, #Hcinv0, Ho_chan_q, #Hcinv1, Ho_res_h⟩
  icases junitReg_agree $$ Hreg_h Hreg_j with ⟨%hbi_eq, %hgc_eq⟩
  subst bi_reg; subst γ_chan_reg
  have ho_chan_3q := Fractional.fractional
    (Φ := fun q => _root_.Iris.CancelableInvariant.own (GF := GF) γ_chan q)
    (1 : _root_.Iris.Qp).half _root_.Iris.Qp.quarter
  rw [qp_half_add_quarter_amg] at ho_chan_3q
  ihave Ho_chan_3q : _root_.Iris.CancelableInvariant.own γ_chan _root_.Iris.Qp.threeQuarters $$ [Ho_chan_ju Ho_chan_q]
  · iapply ho_chan_3q.mpr; iframe Ho_chan_ju Ho_chan_q
  imodintro
  dsimp only [List.map, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [h_h, h_tag, h_ok, h_ret]
  dsimp only
  iapply PL.Iris.wp_seq
  iapply (_root_.Iris.wp_wand) $$ [Ho_chan_3q Hbh_cell Htag_cell Hcond_cell]
  · iapply (wp_junit_poll_loop hsub calleeEnv "h" "tag" "cond" h_h h_tag h_cond)
      $$ Hcinv0 Ho_chan_3q Hbh_cell Htag_cell Hcond_cell
  iintro %w ⟨%tag, %c1, %c_cond', %⟨rfl, htag_cases⟩,
    Hbh_cell, Htag_cell, Hcond_cell, Hbi_cell0, Hbi_cell1, Htok_ch, #Hshot⟩
  dsimp only
  iintro !>
  pl_steps
  rcases htag_cases with rfl | rfl
  · irevert Hshot; simp only [↓reduceIte]; iintro #Hshot
    iapply _root_.Iris.fupd_wp
    imod (junit_cancel_res hsub) $$ Hcinv1 Ho_res_h Htok_ch Hshot with HΦ
    imodintro
    pl_steps
    iapply (PL.Iris.wp_store_cell (c := .lit (.int 1)) (old_c := .bot)) $$ Hok_cell
    iintro !> Hok_cell
    dsimp only
    iintro !>
    rw [show ∀ c e₀ e₁, PL.Iris.Expr.ite c e₀ e₁ = PL.Iris.EctxItem.fillItem (.ite e₀ e₁) c from
      fun _ _ _ => rfl]
    iapply (PL.Iris.wp_bind_fillItem (.ite _ _) _)
    iapply (PL.Iris.wp_load_cell (dq := .own 1)) $$ Hok_cell
    iintro !> Hok_cell
    dsimp only [PL.Iris.EctxItem.fillItem]
    iapply (PL.Iris.wp_ite_true (n := 1) (by decide))
    iintro !>
    iapply PL.Iris.wp_seq
    icases (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) .bot).mp $$ Hret_sl with Hret_cell
    iapply (PL.Iris.wp_store_cell (c := .lit .unit) (old_c := .bot)) $$ Hret_cell
    iintro !> Hret_cell
    icases (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) (.lit .unit)).mpr $$ Hret_cell with Hret_sl'
    dsimp only
    iintro !>
    iapply PL.Iris.wp_seq
    rw [show ∀ c, PL.Iris.Expr.free c = PL.Iris.EctxItem.fillItem .free c from fun _ => rfl]
    iapply (PL.Iris.wp_bind_fillItem .free _)
    iapply (PL.Iris.wp_load_cell (dq := .own 1)) $$ Hbh_cell
    iintro !> Hbh_cell
    dsimp only [PL.Iris.EctxItem.fillItem]
    ihave Hbi_sl : (⟨bi_chan, 0⟩ ↦slice{.own 1} [.lit (.int 1), c1] : IProp GF) $$ [Hbi_cell0 Hbi_cell1]
    · rw [PL.Iris.pointsToSlice_cons]
      isplitl [Hbi_cell0]; · iexact Hbi_cell0
      · rw [show ({ blockId := bi_chan } : PL.Addr).shift 1 = ⟨bi_chan, 1⟩ from rfl]
        iapply (PL.Iris.pointsToSlice_singleton ⟨bi_chan, 1⟩ (.own 1) c1).mpr
        iexact Hbi_cell1
    iapply (PL.Iris.wp_free (bi := bi_chan) (vs := [.lit (.int 1), c1]) rfl) $$ Hbi_sz Hbi_sl
    iintro !>
    dsimp only
    iintro !>
    iapply PL.Iris.wp_val
    iapply _root_.Iris.fupd_wp
    imod Hk $$ %true HΦ with Hwp_ret
    irevert Hwp_ret
    simp only [↓reduceIte, wpWith_ret]
    iintro HΨ
    imod HΨ
    imodintro
    iapply (PL.Iris.wp_callWrap_ret [(b_h, [.ptr ⟨bi_chan, 0⟩]), (b_tag, [.lit (.int 1)]),
        (b_cond, [c_cond']), (b_ok, [.lit (.int 1)])]
      (localBlocks := [b_h, b_tag, b_cond, b_ok]) (v_ret := [.lit .unit]) rfl rfl)
      $$ [Hbh_sz Hbh_cell Htag_sz Htag_cell Hcond_sz Hcond_cell Hok_sz Hok_cell] Hret_sz Hret_sl'
    · simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
      icases (PL.Iris.pointsToSlice_singleton ⟨b_h, 0⟩ (.own 1) (.ptr ⟨bi_chan, 0⟩)).mpr $$ Hbh_cell with Hbh_sl'
      icases (PL.Iris.pointsToSlice_singleton ⟨b_tag, 0⟩ (.own 1) (.lit (.int 1))).mpr $$ Htag_cell with Htag_sl'
      icases (PL.Iris.pointsToSlice_singleton ⟨b_cond, 0⟩ (.own 1) c_cond').mpr $$ Hcond_cell with Hcond_sl'
      icases (PL.Iris.pointsToSlice_singleton ⟨b_ok, 0⟩ (.own 1) (.lit (.int 1))).mpr $$ Hok_cell with Hok_sl'
      iframe Hbh_sz Hbh_sl' Htag_sz Htag_sl' Hcond_sz Hcond_sl' Hok_sz Hok_sl'
    · iintro !>
      have htm_unit : LLBCSharp.IrisWP.TyMatchesLLBC .unit (.lit .unit) (.lit .unit) :=
        .plain rfl .unit
      iapply (@UnsafeAutomation.extern_post_plain hlc GF _ SpecE { mspecs := amgMSpecs fnEnv γt }
        γt E lp.toSymbolicProg i [.lit .unit] (.lit .unit) (.lit .unit)
        (by rw [hi_fd]; rfl) (by rw [hi_fd]; rfl) rfl rfl (by rw [hi_fd]; rfl)
        (by rw [hi_fd]; exact htm_unit) (by rw [hi_fd]; rfl))
        $$ [] [HΨ] []
      · iunfold LLBC.Iris.ownVal
        iunfold LLBC.Iris.HasValConcretizes
        isplit; · ipureintro; rfl
        iunfold LLBC.Iris.ownValCellsNoAddr
        ipureintro; trivial
      · imodintro; iexact HΨ
      · rw [hi_fd]; simp [LLBC.FunSig.toSymbolicStub]
        ipureintro; trivial
  · irevert Hshot
    simp only [show ¬ ((-1 : Int) = 1) by decide, ↓reduceIte]
    iintro #Hshot
    iapply _root_.Iris.fupd_wp
    imod (junit_cancel_res hsub) $$ Hcinv1 Ho_res_h Htok_ch Hshot with HΦ
    imodintro
    pl_steps
    iapply (PL.Iris.wp_store_cell (c := .lit (.int 0)) (old_c := .bot)) $$ Hok_cell
    iintro !> Hok_cell
    dsimp only
    iintro !>
    rw [show ∀ c e₀ e₁, PL.Iris.Expr.ite c e₀ e₁ = PL.Iris.EctxItem.fillItem (.ite e₀ e₁) c from
      fun _ _ _ => rfl]
    iapply (PL.Iris.wp_bind_fillItem (.ite _ _) _)
    iapply (PL.Iris.wp_load_cell (dq := .own 1)) $$ Hok_cell
    iintro !> Hok_cell
    dsimp only [PL.Iris.EctxItem.fillItem]
    iapply PL.Iris.wp_ite_false
    iintro !>
    iapply PL.Iris.wp_seq
    rw [show ∀ c, PL.Iris.Expr.free c = PL.Iris.EctxItem.fillItem .free c from fun _ => rfl]
    iapply (PL.Iris.wp_bind_fillItem .free _)
    iapply (PL.Iris.wp_load_cell (dq := .own 1)) $$ Hbh_cell
    iintro !> Hbh_cell
    dsimp only [PL.Iris.EctxItem.fillItem]
    ihave Hbi_sl : (⟨bi_chan, 0⟩ ↦slice{.own 1} [.lit (.int (-1)), c1] : IProp GF) $$ [Hbi_cell0 Hbi_cell1]
    · rw [PL.Iris.pointsToSlice_cons]
      isplitl [Hbi_cell0]; · iexact Hbi_cell0
      · rw [show ({ blockId := bi_chan } : PL.Addr).shift 1 = ⟨bi_chan, 1⟩ from rfl]
        iapply (PL.Iris.pointsToSlice_singleton ⟨bi_chan, 1⟩ (.own 1) c1).mpr
        iexact Hbi_cell1
    iapply (PL.Iris.wp_free (bi := bi_chan) (vs := [.lit (.int (-1)), c1]) rfl) $$ Hbi_sz Hbi_sl
    iintro !>
    dsimp only
    iintro !>
    iapply PL.Iris.wp_val
    iapply _root_.Iris.fupd_wp
    imod Hk $$ %false HΦ with Hwp_pan
    irevert Hwp_pan
    simp only [Bool.false_eq_true, ↓reduceIte, wpWith_panic]
    iintro Hpan
    imod Hpan
    imodintro
    iapply PL.Iris.wp_callWrap_panic
    iintro !>
    dsimp only [LLBCSharp.IrisWP.funSpecPost]
    imodintro
    iexact Hpan

end JoinUnitSoundness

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
def AMG_M_JH  : TypedVar := Var.of "jh" (.adt joinUnitSpec)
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
    spawnJoinUnitExtern "amg_worker" (.adt (arcSpec (.adt (mutexSpec .int)))) "spawn_worker",
    joinUnitExtern "join_unit" ]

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
    (spawnJoinUnitExtern "amg_worker" (.adt (arcSpec (.adt (mutexSpec .int)))) "spawn_worker").toNested,
    (joinUnitExtern "join_unit").toNested ]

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
      (spawnJoinUnitExtern_wf "amg_worker" (.adt (arcSpec (.adt (mutexSpec .int)))) "spawn_worker")
      (by decide)
  · exact ExternFun.toNested_wellFormed (joinUnitExtern_wf "join_unit") (by decide)

noncomputable def amgExternFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv (amgExternFuns.map fun ef => (ef.sig.name, ef.fSem)) fun _ => none

def amgSymProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg [amgWorkerDecl, arcMutexGuardSpawnMainDecl] ++
    amgExternFuns.map (·.sig.toSymbolicStub)

#compile_llbc (eff := SpecE)
  (fnEnv := amgExternFnEnv)
  amgSymProg
  (LLBCSharp.toSymbolicFunDecl amgWorkerDecl)

noncomputable def amgClientFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [("amg_worker", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl amgWorkerDecl) amg_worker)]
    amgExternFnEnv

set_option maxRecDepth 2048 in
#compile_llbc (eff := SpecE)
  (fnEnv := amgClientFnEnv)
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
          instAll.toMutexGuard instAll.toArc instAll.toAmg
          (@PL.Iris.PLGS.invGS .hasLC AmgS _) amgLinkedProg.fnEnv)
        amgLinkedProg ef := by
  intro hAll instAll _instBase ef hef
  letI : MutexGuardGpreS AmgS := instAll.toMutexGuard
  letI : ArcGpreS AmgS := instAll.toArc
  letI : AmgGpreS AmgS := instAll.toAmg
  letI : LLBC.Iris.LLBCGS .hasLC AmgS := lpNestedGS amgLinkedProg
  have hadt_mg : HasMutexGuardAdtEnv (hlc := .hasLC) (GF := AmgS) amgLinkedProg.adtEnv := by
    change HasMutexGuardAdtEnv (hlc := .hasLC) (GF := AmgS) (dynAmgAdtEnv (hlc := .hasLC) (GF := AmgS))
    rw [dynAmgAdtEnv_eq hAll]
    exact amgAdtEnv_hasMutexGuardAdtEnv
  have hadt_arc : HasArcAdtEnv (hlc := .hasLC) (GF := AmgS) amgLinkedProg.adtEnv := by
    change HasArcAdtEnv (hlc := .hasLC) (GF := AmgS) (dynAmgAdtEnv (hlc := .hasLC) (GF := AmgS))
    rw [dynAmgAdtEnv_eq hAll]
    exact amgAdtEnv_hasArcAdtEnv
  have hadt_ju : HasJoinUnitAdtEnv (hlc := .hasLC) (GF := AmgS) amgLinkedProg.adtEnv := by
    change HasJoinUnitAdtEnv (hlc := .hasLC) (GF := AmgS) (dynAmgAdtEnv (hlc := .hasLC) (GF := AmgS))
    rw [dynAmgAdtEnv_eq hAll]
    exact amgAdtEnv_hasJoinUnitAdtEnv
  have hm_mg := amgMSpecs_hasMutexGuardMagicSpecs (hlc := .hasLC) (GF := AmgS) amgLinkedProg.fnEnv
  have hm_arc := amgMSpecs_hasArcMagicSpecs (hlc := .hasLC) (GF := AmgS) amgLinkedProg.fnEnv
  have hnd : (amgLinkedProg.allSigs.map (·.name)).Nodup := by decide
  have hms_sub : ∀ (lp_s : LinkedProg SpecE)
      (hgs : lpNestedGS amgLinkedProg = linkedProgGS (hlc := .hasLC) (GF := AmgS) lp_s),
      (@amgMSpecs .hasLC AmgS (lpNestedGS amgLinkedProg)
        instAll.toMutexGuard instAll.toArc instAll.toAmg
        (@PL.Iris.PLGS.invGS .hasLC AmgS _) amgLinkedProg.fnEnv) =
      (@amgMSpecs .hasLC AmgS (linkedProgGS (hlc := .hasLC) (GF := AmgS) lp_s)
        instAll.toMutexGuard instAll.toArc instAll.toAmg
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
      (ef := spawnJoinUnitExtern "amg_worker" (.adt (arcSpec (.adt (mutexSpec .int)))) "spawn_worker")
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
    · have hspawn := spawnJoinUnit_sound (hlc := .hasLC) (st := .NotStuck) (GF := AmgS)
        (lp := amgFlatSubProg) (fnEnv := amgFlatSubProg.fnEnv)
        (cbName := "amg_worker") (cb_sig := amgWorkerDecl.sig)
        (cb_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl amgWorkerDecl) amg_worker)
        (cb_locals := amgWorkerDecl.locals.map (fun (v, τ) => (v, toSymbolicTy τ)))
        (cb_retVar := amgWorkerDecl.retVar) (cb_body := LLBCSharp.toSymbolicStmt amgWorkerDecl.body)
        (τ_Env := .adt (arcSpec (.adt (mutexSpec .int)))) (name := "spawn_worker")
        rfl
        (by rw [amgFlatSubProg_fnEnv_eq]; rfl)
        rfl
        (by rw [amgFlatSubProg_fnEnv_eq]; rfl)
        rfl rfl rfl hadt_ju
      rw [show amgFlatSubProg.fnEnv = amgLinkedProg.fnEnv from amgFlatSubProg_fnEnv_eq] at hspawn
      dsimp only [amgFlatSubProg] at hspawn
      rw [hms_sub amgFlatSubProg rfl]
      exact hspawn
  · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
      (by simp [amgLinkedProg, amgExternFuns]) ?_
    rw [hms_sub (amgLinkedProg.toFlatSubProg [joinUnitExtern "join_unit"] [] (fun _ => none)) rfl]
    exact joinUnit_sound (hlc := .hasLC) (GF := AmgS)
      (fnEnv := amgLinkedProg.fnEnv) (name := "join_unit") rfl hadt_ju

/-! ### Client 3 Single-Trigger Helpers, Concurrent WP Proofs, & `arc_mutex_guard_spawn_adequate` -/

private theorem wp_mutex3_lock_enter_scoped_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (mid γ_u : Nat) (q_u : _root_.Iris.Qp)
    (P : LLBCSharp.DataVal → IProp GF) (L_inv : IProp GF)
    (hp : ∀ hv, BI.Timeless (PROP := IProp GF) (P hv))
    (hl : BI.Timeless (PROP := IProp GF) L_inv) :
    ⊢@{IProp GF}
      _root_.Iris.CancelableInvariant.cinv (userAmgN .@ mid) γ_u
        (scopeMutexBody3 mid P L_inv) -∗
      _root_.Iris.CancelableInvariant.own γ_u q_u -∗
      L_inv -∗
      wpWith MSpec M Φ_panic
        (SpecE.call "mutex3" "lock_enter" [.adt "Mutex" (.nat mid)]
          (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
        (fun z => iprop(⌜LLBCSharp.DataValHasTy
            (LLBC.toDataValD (eraseTyData (toSymbolicTy τ)) z)
            (eraseTyData (toSymbolicTy τ))⌝ ∗
          _root_.Iris.CancelableInvariant.own γ_u q_u ∗
          P (LLBC.toDataValD (eraseTyData (toSymbolicTy τ)) z))) := by
  iintro #Hcu Hou HL
  dsimp only [SpecE.call]
  rw [wpWith_trigger_inr (E := SpecE)]
  iapply (hm.1 _ M _ (rfl : _ = "mutex3"))
  dsimp only [mutex3MagicSpecs]
  simp only [_root_.true_or, ↓reduceIte, atomicOrHoare, MagicSpecs.ofHoare, mutex3LockScopedSpec]
  imodintro
  iright
  imodintro
  iexists { γ_u := γ_u, q_u := q_u, P := P, L_inv := L_inv, hp_tl := hp, hl_tl := hl }
  isplitl [Hou HL]
  · isplitl []; · ipureintro; trivial
    iframe Hcu Hou HL
  · iintro %z ⟨%hdt, Hou', HP⟩
    imodintro
    isplitl []; · ipureintro; exact hdt
    iframe Hou' HP

private theorem wp_mutex3_lock_exit_scoped_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (mid γ_u : Nat) (q_u : _root_.Iris.Qp)
    (P : LLBCSharp.DataVal → IProp GF) (L_inv : IProp GF)
    (hp : ∀ hv, BI.Timeless (PROP := IProp GF) (P hv))
    (hl : BI.Timeless (PROP := IProp GF) L_inv) (hv_cur : LLBCSharp.DataVal) :
    ⊢@{IProp GF}
      ⌜LLBCSharp.DataValHasTy hv_cur (eraseTyData (toSymbolicTy τ))⌝ -∗
      _root_.Iris.CancelableInvariant.cinv (userAmgN .@ mid) γ_u
        (scopeMutexBody3 mid P L_inv) -∗
      _root_.Iris.CancelableInvariant.own γ_u q_u -∗
      P hv_cur -∗
      wpWith MSpec M Φ_panic
        (SpecE.call "mutex3" "lock_exit" [.adt "Mutex" (.nat mid), hv_cur]
          (.data .unit) (some (1, .bot τ)))
        (fun _ : Unit => iprop(_root_.Iris.CancelableInvariant.own γ_u q_u ∗ L_inv)) := by
  iintro %hdt #Hcu Hou HP
  dsimp only [SpecE.call]
  rw [wpWith_trigger_inr (E := SpecE)]
  iapply (hm.1 _ M _ (rfl : _ = "mutex3"))
  dsimp only [mutex3MagicSpecs]
  simp only [_root_.or_true, ↓reduceIte, atomicOrHoare, MagicSpecs.ofHoare, mutex3LockScopedSpec]
  imodintro
  iright
  imodintro
  iexists { γ_u := γ_u, q_u := q_u, P := P, L_inv := L_inv, hp_tl := hp, hl_tl := hl }
  isplitl [Hou HP]
  · isplitl []; · ipureintro; exact hdt
    iframe Hcu Hou HP
  · iintro %_ ⟨Hou', HL⟩
    imodintro; iframe Hou' HL

private theorem wp_spawn_unit_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF]
    [MutexGuardGpreS GF] [ArcGpreS GF] [AmgGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) {γt : LLBC.ThreadId}
    {M : CoPset} {Φ_panic : IProp GF}
    (cbName : LLBC.FunName) (cb_sem : LLBCSharp.FnSem SpecE) (hcb : fnEnv cbName = some cb_sem)
    (hv_env : LLBC.DataVal) (Φ_child : Bool → IProp GF) :
    ⊢@{IProp GF}
      (∀ γt_child : LLBC.ThreadId,
        ▷ wpWith (amgMSpecs fnEnv γt_child) ⊤ (Φ_child false) (cb_sem [hv_env])
          (fun _ => Φ_child true)) -∗
      wpWith (amgMSpecs fnEnv γt) M Φ_panic
        (SpecE.call "spawn_unit" "joinable" [.adt cbName .unit, hv_env]
          (.data (.adt "JoinUnit" .nat)))
        (fun jid => junitToken jid Φ_child) := by
  iintro Hchild
  dsimp only [SpecE.call]
  rw [wpWith_trigger_inr (E := SpecE), amgMSpecs]
  iapply (MagicSpecs.ofDomainsFix_extra amgBaseSpecs (amgExtraSpecs fnEnv) γt
    ⟨"spawn_unit", "joinable", [.adt cbName .unit, hv_env], none, .data (.adt "JoinUnit" .nat)⟩ M _)
  dsimp only [amgExtraSpecs]
  simp only [↓reduceIte]
  dsimp only [spawnUnitExtraSpecs, magicSpecsOfCont, spawnUnitContTbl]
  rw [condContSpec_run (GF := GF)]
  simp only [_root_.and_self, ↓reduceIte]
  rw [optContSpec_run (GF := GF), hcb]
  dsimp only [spawnUnitContSpec]
  imodintro
  iexists Φ_child
  iframe Hchild
  iintro %jid Htok
  imodintro; iexact Htok

private theorem wp_join_unit_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF]
    [MutexGuardGpreS GF] [ArcGpreS GF] [AmgGpreS GF]
    (fnEnv : LLBCSharp.FnEnv SpecE) {γt : LLBC.ThreadId}
    {M : CoPset} {Φ_panic : IProp GF}
    (jid : Nat) (Φ_child : Bool → IProp GF) :
    ⊢@{IProp GF}
      junitToken jid Φ_child -∗
      wpWith (amgMSpecs fnEnv γt) M Φ_panic
        (SpecE.call "join_unit" "join" [.adt "JoinUnit" (.nat jid)] (.data .bool))
        (fun ok => Φ_child ok) := by
  iintro Htok
  dsimp only [SpecE.call]
  rw [wpWith_trigger_inr (E := SpecE), amgMSpecs]
  iapply (MagicSpecs.ofDomainsFix_base amgBaseSpecs (amgExtraSpecs fnEnv) γt
    ⟨"join_unit", "join", [.adt "JoinUnit" (.nat jid)], none, .data .bool⟩ M _)
  dsimp only [amgBaseSpecs]
  simp only [show ¬ (("join_unit" : String) = "mutex3") by decide,
    show ¬ (("join_unit" : String) = "mutexguard") by decide,
    show ¬ (("join_unit" : String) = "arc") by decide, ↓reduceIte]
  erw [show joinUnitMagicSpecs.run
      ⟨"join_unit", "join", [.adt "JoinUnit" (.nat jid)], none, .data .bool⟩ M _ =
      (condContSpec (GF := GF) (("join" : String) = "join" ∧ ("JoinUnit" : String) = "JoinUnit")
        (joinUnitContSpec jid "join" [.adt "JoinUnit" (.nat jid)] none)).run M _ from rfl]
  rw [condContSpec_run (GF := GF)]
  simp only [_root_.and_self, ↓reduceIte]
  dsimp only [joinUnitContSpec]
  imodintro
  iexists Φ_child
  iframe Htok
  iintro %ok HΦ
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
    [MutexGuardGpreS GF] [ArcGpreS GF] [AmgGpreS GF]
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
    [MutexGuardGpreS GF] [ArcGpreS GF] [AmgGpreS GF]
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
        (fun _ => iprop(_root_.Iris.CancelableInvariant.own γ_u (1 : _root_.Iris.Qp).half ∗
          contribHalf γ_child 50)) := by
  iintro #Harc #Hcu Hou Hc0
  have h_sem :
      LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl amgWorkerDecl) amg_worker
        [LLBCSharp.toDataVal (arcCloneSigOf (.adt (mutexSpec .int))).toSymbolicStub.retTy pa2] =
      ITree.bind (amg_worker pa2) (fun _ : PUnit =>
        ITree.ret ((LLBCSharp.DataVal.unit, []) : LLBCSharp.FnRetData SpecE)) := by
    dsimp only [LLBCSharp.wrapFnToSem]
    have harg_tup : LLBCSharp.ofDataTuple
        (List.map Prod.snd (LLBCSharp.toSymbolicFunDecl amgWorkerDecl).params)
        [LLBCSharp.toDataVal (arcCloneSigOf (.adt (mutexSpec .int))).toSymbolicStub.retTy pa2] =
        some pa2 := by cases pa2; rfl
    rw [harg_tup]
    dsimp only
    refine Eq.trans (rfl : _ = ITree.bind (amg_worker pa2) (fun res : PUnit =>
      ITree.ret (LLBCSharp.wrapReturnData (E := SpecE) (LLBCSharp.toSymbolicFunDecl amgWorkerDecl) res))) ?_
    congr 1
  rw [h_sem, wpWith_bind_eq]
  iapply (wpWith_wand (MSpecs := amgMSpecs fnEnv γt) (M := ⊤) (Φ_panic := Φ_panic)
    (Φ₁ := fun _ => iprop(_root_.Iris.CancelableInvariant.own γ_u (1 : _root_.Iris.Qp).half ∗ contribHalf γ_child 50))
    (t := amg_worker pa2)) $$ [] [Hcu Hou Hc0]
  · iintro %_ ⟨Hou', Hc50⟩
    rw [wpWith_ret]
    imodintro; iframe Hou' Hc50
  · iapply (wp_amg_worker fnEnv γt Φ_panic pa2.1 pa2.2 mid γ_u γ_main γ_child) $$ [] Hcu Hou Hc0
    irevert Harc
    rw [show (LLBCSharp.DataVal.adt "Mutex" (.nat mid) : LLBCSharp.DataVal) =
      LLBCSharp.toDataVal (toSymbolicTy (.adt (mutexSpec .int))) mid from rfl]
    iintro #Harc; iexact Harc

private theorem wp_arc_mutex_guard_spawn_main {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    [MutexGuardGpreS GF] [ArcGpreS GF] [AmgGpreS GF]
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
  · ipureintro; simp [toSymbolicTy, LLBCSharp.toDataVal]; constructor
  unfold LeanDev.ITree.Iris.wp
  dsimp only [arc_mutex_guard_spawn_main]
  -- 1. `mutex_new 0`
  itree_steps
  wp_bind
  wp_apply (wp_mutex3_new_trigger hm .int (0 : Int)) $$ Hdt0
  iintro %mid ⟨Hmod, Hlf⟩
  change Nat at mid
  dsimp only
  itree_steps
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
  itree_steps
  -- 3. `arc_clone`
  wp_bind
  wp_apply (wp_arc_clone_trigger ha (.adt (mutexSpec .int)) pa1 mid_e rfl) $$ Harc1
  iintro %pa2 ⟨%hpa2_eq, #Harc2⟩
  dsimp only
  itree_steps
  -- 4. `spawn_worker`
  wp_bind
  let Φ_child : Bool → IProp GF := fun ok =>
    if ok then
      iprop(_root_.Iris.CancelableInvariant.own γ_u (1 : _root_.Iris.Qp).half ∗ contribHalf γ_child 50)
    else iprop(False)
  wp_apply (wp_spawn_unit_trigger fnEnv "amg_worker"
    (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl amgWorkerDecl) amg_worker)
    hworker_fn (LLBCSharp.toDataVal (arcCloneSigOf (.adt (mutexSpec .int))).toSymbolicStub.retTy pa2)
    Φ_child) $$ [Ho_u_child Hc_ext0]
  · iintro %γt_child !>
    dsimp only [Φ_child]
    simp only [Bool.false_eq_true, ↓reduceIte]
    iapply (wp_amg_worker_call fnEnv γt_child iprop(False)
      pa2 mid γ_u γ_main γ_child) $$ [Harc2] Hcu Ho_u_child Hc_ext0
    rw [hpa2_eq]
    irevert Harc1
    rw [show LLBCSharp.toDataVal (toSymbolicTy (.adt (mutexSpec .int))) mid_e =
      (.adt "Mutex" (.nat mid) : LLBCSharp.DataVal) from rfl]
    iintro #Harc1; iexact Harc1
  iintro %jid Htok_ju
  dsimp only
  itree_steps
  -- 5. main mutates `+80`
  wp_bind
  wp_apply (wp_arc_deref_trigger ha (.adt (mutexSpec .int))
    (eraseTyData (toSymbolicTy (.adt (mutexSpec .int)))) pa1 mid_e rfl rfl) $$ Harc1
  iintro %zm1 %hzm1
  have hzm1_nat : ArcLib.dataToEraseTy (toSymbolicTy (.adt (mutexSpec .int))) zm1 = mid := by
    rw [hzm1]; rfl
  itree_steps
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
  itree_steps
  erw [hhv_z1]
  wp_bind
  wp_apply (wp_mutexguard_new_trigger hm .int mid (.lit (.int c1)))
  iintro %pg1 ⟨%hpg1_eq, Hmg1, Htok1⟩
  rcases pg1 with ⟨mid_pg1, mgid_pg1⟩
  dsimp only at hpg1_eq
  rw [hpg1_eq]
  itree_steps
  wp_bind
  wp_apply (wp_guard_mut_enter_trigger hm .int mid mgid_pg1 (.lit (.int c1))) $$ Hmg1
  iintro %rc1 %hrc1
  have hrc1_eq : UnsafeCellLib.dataToEraseTy (toSymbolicTy .int) rc1 = c1 := by
    change LLBCSharp.fromDataValD (eraseTyData (toSymbolicTy .int))
      (LLBC.toDataValD (eraseTyData (toSymbolicTy .int)) rc1) = c1
    rw [hrc1]; rfl
  itree_steps
  erw [hrc1_eq]
  wp_bind
  wp_apply (wp_guard_mut_exit_trigger hm mid mgid_pg1 (.lit (.int (c1 + 80))))
  iintro %_ Hmg1'
  itree_steps
  wp_bind
  wp_apply (wp_guard_drop_call_trigger hm .int mid mgid_pg1 (.lit (.int (c1 + 80)))) $$ Hmg1' Htok1
  iintro %rfin1 %hrfin1
  have hhv_fin1 : LLBCSharp.toDataVal (toSymbolicTy .int)
      (UnsafeCellLib.dataToEraseTy (toSymbolicTy .int) rfin1) = .lit (.int (c1 + 80)) := by
    rw [UnsafeCellLib.toDataVal_dataToEraseTy]; exact hrfin1
  itree_steps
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
  itree_steps
  -- 6. `join_unit`
  wp_bind
  wp_apply (wp_join_unit_trigger fnEnv jid Φ_child) $$ Htok_ju
  iintro %ok_j HΦ_j
  cases ok_j with
  | false =>
    irevert HΦ_j
    dsimp only [Φ_child]
    simp only [Bool.false_eq_true, ↓reduceIte]
    iintro HΦ_j
    iexfalso; iexact HΦ_j
  | true =>
    irevert HΦ_j
    dsimp only [Φ_child]
    simp only [↓reduceIte]
    iintro HΦ_j
    icases HΦ_j with ⟨Hou_c, Hc_ext50⟩
    itree_steps
    -- 7. final lock + `guard_deref` -> `130` + `guard_drop` + `arc_drop`
    wp_bind
    wp_apply (wp_arc_deref_trigger ha (.adt (mutexSpec .int))
      (eraseTyData (toSymbolicTy (.adt (mutexSpec .int)))) pa1 mid_e rfl rfl) $$ Harc1
    iintro %zm2 %hzm2
    have hzm2_nat : ArcLib.dataToEraseTy (toSymbolicTy (.adt (mutexSpec .int))) zm2 = mid := by
      rw [hzm2]; rfl
    itree_steps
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
    itree_steps
    erw [hhv_z2]
    wp_bind
    wp_apply (wp_mutexguard_new_trigger hm .int mid (.lit (.int 130)))
    iintro %pg2 ⟨%hpg2_eq, Hmg2, Htok2⟩
    rcases pg2 with ⟨mid_pg2, mgid_pg2⟩
    dsimp only at hpg2_eq
    rw [hpg2_eq]
    itree_steps
    wp_bind
    wp_apply (wp_guard_deref_call_trigger hm .int mid mgid_pg2 (.lit (.int 130))) $$ Hmg2
    iintro %r_read ⟨%hr_read, Hmg2'⟩
    have hr_read_eq : UnsafeCellLib.dataToEraseTy (toSymbolicTy .int) r_read = (130 : Int) := by
      change LLBCSharp.fromDataValD (eraseTyData (toSymbolicTy .int))
        (LLBC.toDataValD (eraseTyData (toSymbolicTy .int)) r_read) = (130 : Int)
      rw [hr_read]; rfl
    itree_steps
    erw [hr_read_eq]
    wp_bind
    wp_apply (wp_guard_drop_call_trigger hm .int mid mgid_pg2 (.lit (.int 130))) $$ Hmg2' Htok2
    iintro %rfin2 %hrfin2
    have hhv_fin2 : LLBCSharp.toDataVal (toSymbolicTy .int)
        (UnsafeCellLib.dataToEraseTy (toSymbolicTy .int) rfin2) = .lit (.int 130) := by
      rw [UnsafeCellLib.toDataVal_dataToEraseTy]; exact hrfin2
    itree_steps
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
    itree_steps
    wp_bind
    wp_apply (wp_arc_drop_trigger ha (.adt (mutexSpec .int)) pa1 mid_e rfl) $$ Harc1

private theorem amgLinkedProg_safeFuns_wf :
    ∀ fd ∈ amgLinkedProg.safeFuns,
      funDeclNestedSigWF fd.toSymbolicFunDecl = Bool.true := by
  intro fd hfd
  simp only [amgLinkedProg, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    _root_.or_false] at hfd
  rcases hfd with rfl | rfl <;> decide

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
  safeFnBodySoundNestedProp_of_stage1b MSpecs
    (fun ef hef => amgExternFuns_wf ef hef)
    amgLinkedProg_safeFuns_wf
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
    (by decide)
    (fun ef hef => amgExternFuns_wf ef hef)
    amgLinkedProg_borrow_checks
    (sig := arcMutexGuardSpawnMainDecl.sig) (.int 130)
    rfl rfl rfl
    (f_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl arcMutexGuardSpawnMainDecl)
      arc_mutex_guard_spawn_main)
    rfl (fun {inst} γt => ?_)
  let MSpecs : LLBC.ThreadId → MagicSpecs AmgS SpecE := fun γt' =>
    @amgMSpecs .hasLC AmgS (lpNestedGS amgLinkedProg)
      instAll.toMutexGuard instAll.toArc instAll.toAmg
      (@PL.Iris.PLGS.invGS .hasLC AmgS _) amgLinkedProg.fnEnv γt'
  imodintro
  iexists MSpecs
  isplitl []
  · ipureintro
    exact ⟨amgLinkedProg_safe_sound MSpecs, fun ef hef => amgLinkedProg_externs_sound ef hef⟩
  · have hwrap :
        LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl arcMutexGuardSpawnMainDecl)
            arc_mutex_guard_spawn_main [] =
          ITree.bind (arc_mutex_guard_spawn_main ()) (fun m => .ret (.lit (.int m), [])) :=
      wrapFnToSem_nil_int_eq rfl rfl HEq.rfl
    rw [hwrap]; unfold LeanDev.ITree.Iris.wp; rw [wpWith_bind_eq]
    simp only [wpWith_ret]
    ihave Hwp := @wp_arc_mutex_guard_spawn_main .hasLC AmgS (lpNestedGS amgLinkedProg)
      instAll.toMutexGuard instAll.toArc instAll.toAmg
      amgLinkedProg.fnEnv rfl γt
    iapply (wpWith_wand (MSpecs := MSpecs γt) (M := ⊤)) $$ [] Hwp
    iintro %r %hr; subst hr; imodintro; ipureintro; rfl

end Client3ArcSpawn

def example_unsafe_mutex_guard : IO Unit :=
  IO.println "UnsafeMutexGuard: mutex_guard_main, forget_guard_main, arc_mutex_guard_spawn_main (130) verified!"

end LeanDev.LLBC.UnsafeMutexGuard
