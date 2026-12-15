import LeanDev.Examples.Lib.UnsafeCell
import LeanDev.UnsafeAutomationProj
import LeanDev.LinkedProgNested
import LeanDev.LinkedProgNestedLift
import Iris.Algebra.Lib.DFracAgree

/-!
# `Mutex<T>` & `MutexGuard<'a, T>` Ghost State, Open `SemAdtEnv`, Signatures, `PL` Decls, & `SpecE` (`Examples/Lib/MutexGuardSpecs.lean`)

Extracted reusable specification stack for 3-state `Mutex<T>` / `MutexGuard<'a, T>`:
- `AdtSpec`s (`mutexSpec`, `mutexGuardSpec`) and Ghost State (`MutexGuardGpreS`, `MutexGuardS`),
  using `GhostKit.NatMapF` and `GhostKit.ParkedFracGhost`.
- 3-State `Mutex<T>` & `MutexGuard<'a, T>` semantic ADT entries (`mutexSemAdtEntry3`,
  `mutexGuardSemAdtEntry`, `mutexGuardAdtEnv`, `HasMutexGuardAdtEnv`).
- Extern signatures, `PL.FunDecl` implementations & body WPs, `ITree` models, `ExternFun`/`ExternFunNested`
  packagers & `WellFormed`, `SpecE` `MagicSpecs`, `MutexGuardMagicSpecsIn`, and public trigger WPs.
-/

namespace LeanDev.LLBC.MutexGuardLib

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.IrisWP
open LeanDev.LLBC.UnsafeCellLib
open LeanDev.Examples.Lib.GhostKit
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

/-- Singleton `GhostMap` tracking which single `mgid` holds/leaked the mutex lock. -/
abbrev MutexGuardRdF : _root_.Iris.COFE.OFunctorPre :=
  _root_.Iris.constOF (_root_.HeapView _root_.Iris.GName (_root_.Iris.Agree (_root_.Iris.DiscreteO Unit)) NatMapF)

/-- Fractional parking token tracking the `cinv.own` fraction parked by `mutex_lock`. -/
abbrev MutexParkF : _root_.Iris.COFE.OFunctorPre := ParkedFracF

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
  @ParkedFracGhost.park GF ⟨M.mutexParkElem⟩ γ_pk q_f q_p

instance instTimelessMutexPark (γ_pk : _root_.Iris.GName) (q_f q_p : _root_.Iris.Qp) :
    BI.Timeless (PROP := IProp GF) (mutexPark γ_pk q_f q_p) :=
  @ParkedFracGhost.instTimelessPark GF ⟨M.mutexParkElem⟩ γ_pk q_f q_p

theorem mutexPark_alloc :
    ⊢@{IProp GF} |==> ∃ γ_pk : _root_.Iris.GName, mutexPark γ_pk 1 1 :=
  @ParkedFracGhost.alloc GF ⟨M.mutexParkElem⟩

theorem mutexPark_valid {γ_pk : _root_.Iris.GName} {q_f1 q_f2 q_p1 q_p2 : _root_.Iris.Qp} :
    ⊢@{IProp GF} mutexPark γ_pk q_f1 q_p1 -∗ mutexPark γ_pk q_f2 q_p2 -∗
      ⌜(q_f1 + q_f2).val ≤ 1 ∧ q_p1 = q_p2⌝ :=
  @ParkedFracGhost.valid_2 GF ⟨M.mutexParkElem⟩ γ_pk q_f1 q_f2 q_p1 q_p2

theorem mutexPark_agree {γ_pk : _root_.Iris.GName} {q_f1 q_f2 q_p1 q_p2 : _root_.Iris.Qp} :
    ⊢@{IProp GF} mutexPark γ_pk q_f1 q_p1 -∗ mutexPark γ_pk q_f2 q_p2 -∗ ⌜q_p1 = q_p2⌝ := by
  iintro H1 H2
  icases mutexPark_valid $$ H1 H2 with ⟨-, $⟩

theorem mutexPark_gt_one_false {γ_pk : _root_.Iris.GName} {q_f1 q_f2 q_p1 q_p2 : _root_.Iris.Qp}
    (hgt : 1 < (q_f1 + q_f2).val) :
    ⊢@{IProp GF} mutexPark γ_pk q_f1 q_p1 -∗ mutexPark γ_pk q_f2 q_p2 -∗ False :=
  @ParkedFracGhost.gt_one_false GF ⟨M.mutexParkElem⟩ γ_pk q_f1 q_f2 q_p1 q_p2 hgt

theorem mutexPark_combine {γ_pk : _root_.Iris.GName} {q_f1 q_f2 q_p : _root_.Iris.Qp} :
    mutexPark (GF := GF) γ_pk q_f1 q_p ∗ mutexPark γ_pk q_f2 q_p ⊢
      mutexPark γ_pk (q_f1 + q_f2) q_p :=
  @ParkedFracGhost.combine GF ⟨M.mutexParkElem⟩ γ_pk q_f1 q_f2 q_p

theorem mutexPark_park_split {γ_pk : _root_.Iris.GName} {q_old q_new : _root_.Iris.Qp} :
    ⊢@{IProp GF} mutexPark γ_pk 1 q_old ==∗
      mutexPark γ_pk (1 : _root_.Iris.Qp).half q_new ∗
      mutexPark γ_pk (1 : _root_.Iris.Qp).half q_new :=
  @ParkedFracGhost.update_split GF ⟨M.mutexParkElem⟩ γ_pk q_old q_new

theorem mutexPark_set_one {γ_pk : _root_.Iris.GName} {q_old : _root_.Iris.Qp} :
    ⊢@{IProp GF} mutexPark γ_pk 1 q_old ==∗ mutexPark γ_pk 1 1 :=
  @ParkedFracGhost.update_full GF ⟨M.mutexParkElem⟩ γ_pk q_old 1

theorem mutexPark_unpark {γ_pk : _root_.Iris.GName} {q_p1 q_p2 q_idle : _root_.Iris.Qp} :
    ⊢@{IProp GF} mutexPark γ_pk (1 : _root_.Iris.Qp).half q_p1 -∗
      mutexPark γ_pk (1 : _root_.Iris.Qp).half q_p2 ==∗
      mutexPark γ_pk 1 q_idle := by
  iintro H1 H2
  icases mutexPark_agree $$ H1 H2 with %heq
  subst heq
  have hpk_comb := mutexPark_combine (GF := GF) (γ_pk := γ_pk)
    (q_f1 := (1 : _root_.Iris.Qp).half) (q_f2 := (1 : _root_.Iris.Qp).half) (q_p := q_p1)
  rw [_root_.Iris.Qp.half_add_half] at hpk_comb
  ihave H1_full : mutexPark (GF := GF) γ_pk 1 q_p1 $$ [H1 H2]
  · iapply hpk_comb; iframe H1 H2
  irevert H1_full; unfold mutexPark; iintro H1_full
  iapply (@ParkedFracGhost.update_full GF ⟨M.mutexParkElem⟩ γ_pk q_p1 q_idle) $$ H1_full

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

theorem libSyncN_sub_syncN_idx (k mid : Nat) :
    ↑((LLBC.Iris.libSyncN .@ k) .@ mid) ⊆ (↑LLBC.Iris.syncN : CoPset) :=
  CoPset.subseteq_trans (nclose_subseteq _ _)
    (CoPset.subseteq_trans (nclose_subseteq _ _) LLBC.Iris.libSyncN_sub_syncN)

theorem libSyncN_0_disj_pcellN (mid : Nat) (cid : LLBC.CellId) :
    (↑((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid) : CoPset) ## (↑(LLBC.Iris.pcellN .@ cid) : CoPset) := by
  have hns : (↑LLBC.Iris.libSyncN : CoPset) ## (↑LLBC.Iris.pcellN : CoPset) :=
    fun x ⟨hl, hp⟩ => LLBC.Iris.pcellN_disj_libSyncN x ⟨hp, hl⟩
  intro x ⟨hx0, hxp⟩
  exact hns x ⟨nclose_subseteq _ _ x (nclose_subseteq _ _ x hx0), nclose_subseteq _ _ x hxp⟩

theorem libSyncN_1_disj_0 (mgid mid : Nat) :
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

theorem userAmgN_sub_syncN (mid : Nat) :
    ↑(userAmgN .@ mid) ⊆ (↑LLBC.Iris.syncN : CoPset) :=
  CoPset.subseteq_trans (nclose_subseteq _ _) (nclose_subseteq _ _)

theorem userAmgN_disj_libSyncN (mid mid' : Nat) :
    (↑(userAmgN .@ mid) : CoPset) ## (↑((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid') : CoPset) := by
  have hdisj : userAmgN ## LLBC.Iris.libSyncN := ndot_ne_disjoint LLBC.Iris.syncN (by decide)
  intro x ⟨hxu, hxl⟩
  exact hdisj x ⟨nclose_subseteq _ _ x hxu, nclose_subseteq _ _ x (nclose_subseteq _ _ x hxl)⟩

theorem userAmgN_disj_pcellN (mid : Nat) (cid : LLBC.CellId) :
    (↑(userAmgN .@ mid) : CoPset) ## (↑(LLBC.Iris.pcellN .@ cid) : CoPset) := by
  have hdisj : userAmgN ## LLBC.Iris.pcellN := ndot_ne_disjoint LLBC.Iris.syncN (by decide)
  intro x ⟨hxu, hxp⟩
  exact hdisj x ⟨nclose_subseteq _ _ x hxu, nclose_subseteq _ _ x hxp⟩

theorem userAmgN_sub_diff_mutex3 {E : CoPset} (hsub : ↑LLBC.Iris.syncN ⊆ E)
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

theorem P_mutex3_timeless {hlc : HasLC} {GF : BundledGFunctors}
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

theorem P_guard_shr_timeless {hlc : HasLC} {GF : BundledGFunctors}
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

theorem mutexGuard_unshare_aux {hlc : HasLC} {GF : BundledGFunctors}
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
  theorem llbcTyList_hasMutBorrowsIn_false (R : List LLBC.RegionVar) :
      ∀ τs : LLBC.TyList, τs.hasBorrows = Bool.false → τs.hasMutBorrowsIn R = Bool.false
    | .nil, _ => rfl
    | .cons τ τs, h => by
      simp only [LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at h
      simp [LLBC.TyList.hasMutBorrowsIn,
        llbcTy_hasMutBorrowsIn_false R τ h.1, llbcTyList_hasMutBorrowsIn_false R τs h.2]

  theorem llbcAdtSpec_hasMutBorrowsIn_false (R : List LLBC.RegionVar) :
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

  theorem llbcTy_hasMutBorrowsIn_false (R : List LLBC.RegionVar) :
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

theorem llbcTy_hasMutBorrowsIn_false_of_sym {τ : LLBC.Ty}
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
          LLBCSharp.FunDecl.hasNonStaticMutSignature, LLBCSharp.toSymbolicTy,
          LLBCSharp.Ty.hasNonStaticMutBorrows,
          LLBC.AdtSpec.hasMutBorrowsIn, LLBC.TyList.hasMutBorrowsIn, LLBC.AdtSpec.model,
          LLBC.ModelTy.LeanTy, mutexGuardSpec, mutexSpec, hm_any, LLBCSharp.eraseTy]))
      (mutex3LockCore τ mid)

theorem hasBorrows_false_sym_helpers {τ : LLBCSharp.Ty} (hnb : τ.hasBorrows = Bool.false) :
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

theorem nestedMutInnerDataTysForOuter_refMut_hasBorrows_false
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

theorem giveBackDataTyLLBC?_none_of_hasBorrows_false (R : List LLBC.RegionVar)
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

theorem mutexGuardSpec_hasBorrows (ρ : LLBC.RegionVar) (τ : LLBC.Ty) :
    (mutexGuardSpec ρ τ).hasBorrows = Bool.true := rfl

theorem mutexGuardSpec_flatMut (ρ : LLBC.RegionVar) {τ : LLBC.Ty}
    (ht_hb : τ.hasBorrows = Bool.false) :
    (mutexGuardSpec ρ τ).flatMut = Bool.true := by
  simp [LLBC.AdtSpec.flatMut, LLBC.TyList.flatMut, LLBC.TyList.hasBorrows, ht_hb]

theorem mutexGuardSpec_containsRegion_self (ρ : LLBC.RegionVar) (τ : LLBC.Ty) :
    (mutexGuardSpec ρ τ).containsRegion ρ = Bool.true := by
  simp [LLBC.AdtSpec.containsRegion]

theorem mutexGuardSpec_containsRegion_ne {ρ₀ ρ : LLBC.RegionVar}
    (hne : (ρ == ρ₀) = Bool.false) {τ : LLBC.Ty} (ht_cr : τ.containsRegion ρ = Bool.false) :
    (mutexGuardSpec ρ₀ τ).containsRegion ρ = Bool.false := by
  simp [LLBC.AdtSpec.containsRegion, LLBC.TyList.containsRegion, ht_cr]
  exact beq_eq_false_iff_ne.mp hne

theorem giveBackDataTy?_mutexGuard (R : List LLBC.RegionVar) (ρ : LLBC.RegionVar)
    {τ : LLBC.Ty} (ht_hb : τ.hasBorrows = Bool.false) :
    LLBCSharp.giveBackDataTy? R (.adt (mutexGuardSpec ρ τ)) = none := by
  have hgb := giveBackDataTyLLBC?_none_of_hasBorrows_false R τ ht_hb
  simp [LLBCSharp.giveBackDataTy?, LLBCSharp.combineAdtBackTys,
    LLBCSharp.giveBackDataTyList?, hgb, LLBCSharp.combinePairBackTy]

theorem collectNestedOuterRegions_refMut_mutexGuard (ρ : RegionVar) {τ : LLBC.Ty}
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

theorem outerRegionsOfInner_guardDerefMut (τ : LLBC.Ty)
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

theorem isNestedInnerRegion_guardDerefMut (τ : LLBC.Ty)
    (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (ht_hb : τ.hasBorrows = Bool.false) (ht_cr : ∀ r, τ.containsRegion r = Bool.false)
    (name : String) (ρ : RegionVar) :
    LLBCSharp.isNestedInnerRegion (guardDerefMutSigOf τ name).toSymbolicStub.params
      (guardDerefMutSigOf τ name).toSymbolicStub.retTy ρ = decide (ρ = 0) := by
  simp only [LLBCSharp.isNestedInnerRegion, outerRegionsOfInner_guardDerefMut τ hnb ht_hb ht_cr]
  split <;> simp [*]

theorem nestedInnerRegionsOf_guardDerefMut (τ : LLBC.Ty)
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

theorem eraseReturnNested_guardDerefMut (τ : LLBC.Ty)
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
    toSymbolicTy, LLBCSharp.FunDecl.hasNonStaticMutSignature, LLBCSharp.Ty.hasNonStaticMutBorrows,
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
        have hm_sym : (toSymbolicTy τ).hasNonStaticMutBorrows = Bool.false :=
          hasNonStaticMutBorrows_false_of_hasMutBorrows_false
            (LLBCSharp.IrisWP.hasMutBorrows_false_of_hasBorrows_false hnb)
        have hm_any := fun R => llbcTy_hasMutBorrowsIn_false_of_sym hnb R
        simp [LLBCSharp.EraseReturn, guardDerefSigOf, LLBC.FunSig.toSymbolicStub,
          LLBCSharp.FunDecl.hasNonStaticMutSignature, LLBCSharp.toSymbolicTy,
          LLBCSharp.Ty.hasNonStaticMutBorrows,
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
          LLBCSharp.FunDecl.hasNonStaticMutSignature, LLBCSharp.toSymbolicTy,
          LLBCSharp.Ty.hasNonStaticMutBorrows,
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

theorem stubOfSig_guardDerefMutSigOf (τ : LLBC.Ty)
    (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "guard_deref_mut")
    (ht_hb : τ.hasBorrows = Bool.false := by rfl) :
    ExternFunNested.stubOfSig (guardDerefMutSigOf τ name) =
      (guardDerefMutSigOf τ name).toSymbolicStub := by
  dsimp only [ExternFunNested.stubOfSig]
  have hrem_nil : LLBCSharp.inferRemSlotTysFunSig (guardDerefMutSigOf τ name) = [] := by
    dsimp only [LLBCSharp.inferRemSlotTysFunSig, LLBCSharp.inferRemSlotTysSig,
      guardDerefMutSigOf, List.map, Function.comp_def, toSymbolicTy]
    refine List.filterMap_eq_nil_iff.mpr fun ρ _ => ?_
    have hgb_nil := fun ρ => giveBackDataTyLLBC?_none_of_hasBorrows_false [ρ] τ ht_hb
    simp [LLBCSharp.Ty.nestedMutInnerDataTysAtDag, LLBCSharp.giveBackDataTyDag?,
      LLBCSharp.giveBackDataTy?, LLBCSharp.giveBackDataTyList?, LLBCSharp.combineAdtBackTys,
      LLBCSharp.combinePairBackTy, LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows,
      LLBC.TyList.hasBorrows, mutexGuardSpec, hnb, ht_hb, hgb_nil,
      LLBCSharp.subtractSlotDataTys, LLBCSharp.eraseAllExact?]
  have hedge_nil : LLBCSharp.inferRemEdgeSlotTysFunSig (guardDerefMutSigOf τ name) = [] := rfl
  rw [hrem_nil, hedge_nil]
  rfl

abbrev guardDerefMutExternOf (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "guard_deref_mut")
    (ht_hb : τ.hasBorrows = Bool.false := by rfl)
    (ht_cr : ∀ ρ, τ.containsRegion ρ = Bool.false := by intro _; rfl) :
    ExternFunNested SpecE :=
  ExternFunNested.ofFnLeanNested (guardDerefMutSigOf τ name) (guardDerefMutPLDeclOf name)
    (guardDerefMutFnOf τ hnb name ht_hb ht_cr)
    (stubOfSig_guardDerefMutSigOf τ hnb name ht_hb)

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

theorem guardDerefMutExternOf_toSymbolicStub (τ : LLBC.Ty)
    (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "guard_deref_mut")
    (ht_hb : τ.hasBorrows = Bool.false := by rfl)
    (ht_cr : ∀ ρ, τ.containsRegion ρ = Bool.false := by intro _; rfl) :
    (guardDerefMutExternOf τ hnb name ht_hb ht_cr).toSymbolicStub =
      (guardDerefMutSigOf τ name).toSymbolicStub :=
  stubOfSig_guardDerefMutSigOf τ hnb name ht_hb

theorem guardDerefMutExtern_wf (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String)
    (ht_hb : τ.hasBorrows = Bool.false := by rfl)
    (ht_cr : ∀ ρ, τ.containsRegion ρ = Bool.false := by intro _; rfl)
    (hwf : funDeclNestedSigWF (guardDerefMutSigOf τ name).toSymbolicStub = Bool.true := by decide) :
    (guardDerefMutExternOf τ hnb name ht_hb ht_cr).WellFormed :=
  ⟨⟨rfl, rfl, rfl, by
    dsimp only [guardDerefMutExternOf, ExternFunNested.ofFnLeanNested, guardDerefMutPLDeclOf, List.map]
    decide⟩, by dsimp [guardDerefMutExternOf, ExternFunNested.ofFnLeanNested, guardDerefMutSigOf]; decide,
    by rw [guardDerefMutExternOf_toSymbolicStub τ hnb name ht_hb ht_cr]; exact hwf⟩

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

theorem scopeMutexBody3_timeless {GF : BundledGFunctors} [MutexGuardGpreS GF]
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

theorem mutex3LockAtomicSpec_enter {GF : BundledGFunctors} [MutexGuardGpreS GF]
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

theorem mutex3LockAtomicSpec_exit {GF : BundledGFunctors} [MutexGuardGpreS GF]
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

def atomicOrHoare {hlc : HasLC} {GF : BundledGFunctors} [_root_.Iris.InvGS_gen hlc GF]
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

theorem wpWith_mutex3_unpack {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hm : HasMutexGuardMagicSpecs MSpecs)
    {E : CoPset} {Φ_fail : FailPost GF} (c : SpecCall) {Ψ : SpecE.O c → IProp GF}
    (hdom : c.domain = "mutex3")
    (hnop : ¬ (c.op = "lock_enter" ∨ c.op = "lock_exit"))
    (s : HoareMagicSpec GF SpecE c)
    (hs : mutex3LifeMagicSpec (hlc := hlc) (GF := GF) γt c = some s) :
    wpWithFail (MSpecs γt) E Φ_fail (SpecE.call c.domain c.op c.args c.ret c.extra) Ψ ⊢
      |={E}=> ∃ x : s.Idx, s.Pre x ∗
        (∀ r : SpecE.O c, s.Post x r ={E}=∗ Ψ r) := by
  dsimp only [SpecE.call]
  rw [wpWithFail_trigger_inr (E := SpecE)]
  refine BI.entails_trans (hm.1 γt c E Ψ hdom) ?_
  dsimp only [mutex3MagicSpecs]
  simp only [hnop, ↓reduceIte, MagicSpecs.ofHoare, hs]
  exact BI.entails_refl

theorem wpWith_mutex3_lock_unpack {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hm : HasMutexGuardMagicSpecs MSpecs)
    {E : CoPset} {Φ_fail : FailPost GF} (c : SpecCall) {Ψ : SpecE.O c → IProp GF}
    (hdom : c.domain = "mutex3")
    (hop : c.op = "lock_enter" ∨ c.op = "lock_exit")
    (sH : HoareMagicSpec GF SpecE c)
    (hsH : mutex3LockScopedSpec (hlc := hlc) (GF := GF) c = some sH) :
    let sA := mutex3LockAtomicSpec (GF := GF) c
    wpWithFail (MSpecs γt) E Φ_fail (SpecE.call c.domain c.op c.args c.ret c.extra) Ψ ⊢
      |={E}=>
        (|={E \ ↑LLBC.Iris.syncN, ∅}=> ∃ x : sA.Idx, sA.Pre x ∗
          (∀ r : SpecE.O c, sA.Post x r ={∅, E \ ↑LLBC.Iris.syncN}=∗ |={E}=> Ψ r)) ∨
        (∃ x : sH.Idx, sH.Pre x ∗ (∀ r : SpecE.O c, sH.Post x r ={E}=∗ Ψ r)) := by
  dsimp only [SpecE.call]
  rw [wpWithFail_trigger_inr (E := SpecE)]
  refine BI.entails_trans (hm.1 γt c E Ψ hdom) ?_
  dsimp only [mutex3MagicSpecs]
  simp only [hop, ↓reduceIte, atomicOrHoare, hsH, MagicSpecs.ofAtomic, MagicSpecs.ofHoare]
  iintro H
  imod H
  icases H with (HA | HH)
  · imod HA; imodintro; ileft; iexact HA
  · imod HH; imodintro; iright; iexact HH

theorem wpWith_mutexguard_unpack {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hm : HasMutexGuardMagicSpecs MSpecs)
    {E : CoPset} {Φ_fail : FailPost GF} (c : SpecCall) {Ψ : SpecE.O c → IProp GF}
    (hdom : c.domain = "mutexguard")
    (s : HoareMagicSpec GF SpecE c)
    (hs : mutexGuardMagicSpec (hlc := hlc) (GF := GF) γt c = some s) :
    wpWithFail (MSpecs γt) E Φ_fail (SpecE.call c.domain c.op c.args c.ret c.extra) Ψ ⊢
      |={E}=> ∃ x : s.Idx, s.Pre x ∗
        (∀ r : SpecE.O c, s.Post x r ={E}=∗ Ψ r) := by
  dsimp only [SpecE.call]
  rw [wpWithFail_trigger_inr (E := SpecE)]
  refine BI.entails_trans (hm.2 γt c E Ψ hdom) ?_
  simp only [MagicSpecs.ofHoare, hs]
  exact BI.entails_refl

theorem hasMutexGuardMagicSpecs_of_gs_eq {hlc : HasLC} {GF : BundledGFunctors}
    [invGS : _root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {inst₁ inst₂ : LLBC.Iris.LLBCGS hlc GF} (h : inst₁ = inst₂)
    {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE} :
    @HasMutexGuardMagicSpecs hlc GF inst₁ invGS _ MSpecs →
    @HasMutexGuardMagicSpecs hlc GF inst₂ invGS _ MSpecs := by
  subst h; exact id

theorem mutexGuardCinvTok_agree {hlc : HasLC} {GF : BundledGFunctors}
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

theorem wpWithAbort_mutex3_new_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_unwind Φ_abort : IProp GF}
    (τ : LLBC.Ty) (x : eraseTy (toSymbolicTy τ)) :
    let hv_x := toDataVal (toSymbolicTy τ) x;
    ⊢@{IProp GF} ⌜LLBCSharp.DataValHasTy hv_x (eraseTyData (toSymbolicTy τ))⌝ -∗
      wpWithAbort MSpec M Φ_unwind Φ_abort
        (SpecE.call "mutex3" "new" [hv_x] (.data (.adt "Mutex" .nat)) (some (1, .bot τ)))
        (fun mid => iprop(mutex3Model mid (1 : _root_.Iris.Qp).half (hv_x, 0) ∗
          mutex3LockFlag mid (1 : _root_.Iris.Qp).half false)) := by
  iintro %hdt
  dsimp only [SpecE.call]
  rw [wpWithAbort_trigger_inr (E := SpecE)]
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

theorem wpWithFail_mutex3_new_trigger {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF] {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_fail : FailPost GF}
    (τ : LLBC.Ty) (x : eraseTy (toSymbolicTy τ)) :
    let hv_x := toDataVal (toSymbolicTy τ) x;
    ⊢@{IProp GF} ⌜LLBCSharp.DataValHasTy hv_x (eraseTyData (toSymbolicTy τ))⌝ -∗
      wpWithFail MSpec M Φ_fail (SpecE.call "mutex3" "new" [hv_x] (.data (.adt "Mutex" .nat)) (some (1, .bot τ)))
        (fun mid => iprop(mutex3Model mid (1 : _root_.Iris.Qp).half (hv_x, 0) ∗ mutex3LockFlag mid (1 : _root_.Iris.Qp).half false)) :=
  wpWithAbort_mutex3_new_trigger hm τ x

theorem wp_mutex3_new_trigger {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF] {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (x : eraseTy (toSymbolicTy τ)) :
    let hv_x := toDataVal (toSymbolicTy τ) x;
    ⊢@{IProp GF} ⌜LLBCSharp.DataValHasTy hv_x (eraseTyData (toSymbolicTy τ))⌝ -∗
      wpWith MSpec M Φ_panic (SpecE.call "mutex3" "new" [hv_x] (.data (.adt "Mutex" .nat)) (some (1, .bot τ)))
        (fun mid => iprop(mutex3Model mid (1 : _root_.Iris.Qp).half (hv_x, 0) ∗ mutex3LockFlag mid (1 : _root_.Iris.Qp).half false)) :=
  wpWithAbort_mutex3_new_trigger hm τ x

theorem wpWithAbort_mutex3_into_inner_unlocked_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_unwind Φ_abort : IProp GF}
    (τ : LLBC.Ty) (mid : Nat) (hv : LLBCSharp.DataVal) :
    ⊢@{IProp GF} ⌜LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ -∗
      mutex3Model mid (1 : _root_.Iris.Qp).half (hv, 0) -∗
      mutex3LockFlag mid (1 : _root_.Iris.Qp).half false -∗
      wpWithAbort MSpec M Φ_unwind Φ_abort
        (SpecE.call "mutex3" "into_inner" [.adt "Mutex" (.nat mid)]
          (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
        (fun z => iprop(⌜toDataValD (eraseTyData (toSymbolicTy τ)) z = hv⌝)) := by
  iintro %hdt Hmod Hlf
  dsimp only [SpecE.call]
  rw [wpWithAbort_trigger_inr (E := SpecE)]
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

theorem wpWithFail_mutex3_into_inner_unlocked_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF] {γt : LLBC.ThreadId}
    {MSpec : MagicSpecs GF SpecE} (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_fail : FailPost GF}
    (τ : LLBC.Ty) (mid : Nat) (hv : LLBCSharp.DataVal) :
    ⊢@{IProp GF} ⌜LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ -∗
      mutex3Model mid (1 : _root_.Iris.Qp).half (hv, 0) -∗ mutex3LockFlag mid (1 : _root_.Iris.Qp).half false -∗
      wpWithFail MSpec M Φ_fail
        (SpecE.call "mutex3" "into_inner" [.adt "Mutex" (.nat mid)] (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
        (fun z => iprop(⌜toDataValD (eraseTyData (toSymbolicTy τ)) z = hv⌝)) :=
  wpWithAbort_mutex3_into_inner_unlocked_trigger hm τ mid hv

theorem wp_mutex3_into_inner_unlocked_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF] {γt : LLBC.ThreadId}
    {MSpec : MagicSpecs GF SpecE} (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (mid : Nat) (hv : LLBCSharp.DataVal) :
    ⊢@{IProp GF} ⌜LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ -∗
      mutex3Model mid (1 : _root_.Iris.Qp).half (hv, 0) -∗ mutex3LockFlag mid (1 : _root_.Iris.Qp).half false -∗
      wpWith MSpec M Φ_panic
        (SpecE.call "mutex3" "into_inner" [.adt "Mutex" (.nat mid)] (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
        (fun z => iprop(⌜toDataValD (eraseTyData (toSymbolicTy τ)) z = hv⌝)) :=
  wpWithAbort_mutex3_into_inner_unlocked_trigger hm τ mid hv

theorem wpWithAbort_mutex3_into_inner_leaked_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_unwind Φ_abort : IProp GF}
    (τ : LLBC.Ty) (mid mgid : Nat) (hv : LLBCSharp.DataVal) :
    ⊢@{IProp GF} ⌜LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ -∗
      mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv -∗
      mutexGuardCinvTok τ mid mgid -∗
      wpWithAbort MSpec M Φ_unwind Φ_abort
        (SpecE.call "mutex3" "into_inner" [.adt "Mutex" (.nat mid)]
          (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
        (fun z => iprop(⌜toDataValD (eraseTyData (toSymbolicTy τ)) z = hv⌝)) := by
  iintro %hdt Hmg Htok
  dsimp only [SpecE.call]
  rw [wpWithAbort_trigger_inr (E := SpecE)]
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

theorem wpWithFail_mutex3_into_inner_leaked_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF] {γt : LLBC.ThreadId}
    {MSpec : MagicSpecs GF SpecE} (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_fail : FailPost GF}
    (τ : LLBC.Ty) (mid mgid : Nat) (hv : LLBCSharp.DataVal) :
    ⊢@{IProp GF} ⌜LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ -∗
      mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv -∗ mutexGuardCinvTok τ mid mgid -∗
      wpWithFail MSpec M Φ_fail
        (SpecE.call "mutex3" "into_inner" [.adt "Mutex" (.nat mid)] (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
        (fun z => iprop(⌜toDataValD (eraseTyData (toSymbolicTy τ)) z = hv⌝)) :=
  wpWithAbort_mutex3_into_inner_leaked_trigger hm τ mid mgid hv

theorem wp_mutex3_into_inner_leaked_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF] {γt : LLBC.ThreadId}
    {MSpec : MagicSpecs GF SpecE} (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (mid mgid : Nat) (hv : LLBCSharp.DataVal) :
    ⊢@{IProp GF} ⌜LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ -∗
      mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv -∗ mutexGuardCinvTok τ mid mgid -∗
      wpWith MSpec M Φ_panic
        (SpecE.call "mutex3" "into_inner" [.adt "Mutex" (.nat mid)] (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
        (fun z => iprop(⌜toDataValD (eraseTyData (toSymbolicTy τ)) z = hv⌝)) :=
  wpWithAbort_mutex3_into_inner_leaked_trigger hm τ mid mgid hv

theorem wpWithAbort_mutex3_lock_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_unwind Φ_abort : IProp GF}
    (τ : LLBC.Ty) (_hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (mid : Nat) (x : eraseTy (toSymbolicTy τ)) :
    let hv := toDataVal (toSymbolicTy τ) x;
    ⊢@{IProp GF} ⌜LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ -∗
      mutex3Model mid (1 : _root_.Iris.Qp).half (hv, 0) -∗
      mutex3LockFlag mid (1 : _root_.Iris.Qp).half false -∗
      wpWithAbort MSpec M Φ_unwind Φ_abort (mutex3LockCore τ mid)
        (fun p : Nat × Nat => iprop(⌜p.1 = mid⌝ ∗
          mutexGuardModel p.2 (1 : _root_.Iris.Qp).half hv ∗
          mutexGuardCinvTok τ mid p.2 ∗
          mutex3LockFlag mid (1 : _root_.Iris.Qp).half true)) := by
  intro hv
  iintro %hdt Hmod Hlf
  dsimp only [mutex3LockCore, SpecE.call]
  rw [wpWithAbort_bind_eq, wpWithAbort_trigger_inr (E := SpecE)]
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
    rw [hhv_z, wpWithAbort_trigger_inr (E := SpecE)]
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

theorem wpWithFail_mutex3_lock_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF] {γt : LLBC.ThreadId}
    {MSpec : MagicSpecs GF SpecE} (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_fail : FailPost GF}
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false) (mid : Nat) (x : eraseTy (toSymbolicTy τ)) :
    let hv := toDataVal (toSymbolicTy τ) x;
    ⊢@{IProp GF} ⌜LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ -∗
      mutex3Model mid (1 : _root_.Iris.Qp).half (hv, 0) -∗ mutex3LockFlag mid (1 : _root_.Iris.Qp).half false -∗
      wpWithFail MSpec M Φ_fail (mutex3LockCore τ mid)
        (fun p : Nat × Nat => iprop(⌜p.1 = mid⌝ ∗ mutexGuardModel p.2 (1 : _root_.Iris.Qp).half hv ∗
          mutexGuardCinvTok τ mid p.2 ∗ mutex3LockFlag mid (1 : _root_.Iris.Qp).half true)) :=
  wpWithAbort_mutex3_lock_trigger hm τ hnb mid x

theorem wp_mutex3_lock_trigger {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF] {γt : LLBC.ThreadId}
    {MSpec : MagicSpecs GF SpecE} (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false) (mid : Nat) (x : eraseTy (toSymbolicTy τ)) :
    let hv := toDataVal (toSymbolicTy τ) x;
    ⊢@{IProp GF} ⌜LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ -∗
      mutex3Model mid (1 : _root_.Iris.Qp).half (hv, 0) -∗ mutex3LockFlag mid (1 : _root_.Iris.Qp).half false -∗
      wpWith MSpec M Φ_panic (mutex3LockCore τ mid)
        (fun p : Nat × Nat => iprop(⌜p.1 = mid⌝ ∗ mutexGuardModel p.2 (1 : _root_.Iris.Qp).half hv ∗
          mutexGuardCinvTok τ mid p.2 ∗ mutex3LockFlag mid (1 : _root_.Iris.Qp).half true)) :=
  wpWithAbort_mutex3_lock_trigger hm τ hnb mid x

theorem wpWithAbort_mutex3_lock_atomic_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_unwind Φ_abort : IProp GF}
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
      wpWithAbort MSpec M Φ_unwind Φ_abort (mutex3LockCore τ mid)
        (fun p : Nat × Nat => iprop(⌜p.1 = mid⌝ ∗
          ∃ hv : LLBCSharp.DataVal, Q hv p.2)) := by
  iintro Hau
  dsimp only [mutex3LockCore, SpecE.call]
  rw [wpWithAbort_bind_eq, wpWithAbort_trigger_inr (E := SpecE)]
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
    rw [hhv_z, wpWithAbort_trigger_inr (E := SpecE)]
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

theorem wpWithFail_mutex3_lock_atomic_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF] {γt : LLBC.ThreadId}
    {MSpec : MagicSpecs GF SpecE} (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_fail : FailPost GF}
    (τ : LLBC.Ty) (mid : Nat) (Q : LLBCSharp.DataVal → Nat → IProp GF) :
    ⊢@{IProp GF} (|={M \ ↑LLBC.Iris.syncN, ∅}=> ∃ hv : LLBCSharp.DataVal,
        ⌜LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ ∗
        mutex3Model mid (1 : _root_.Iris.Qp).half (hv, 0) ∗ mutex3LockFlag mid (1 : _root_.Iris.Qp).half false ∗
        (mutex3LockFlag mid (1 : _root_.Iris.Qp).half true ={∅, M \ ↑LLBC.Iris.syncN}=∗
          ∀ mgid : Nat, mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv -∗ mutexGuardCinvTok τ mid mgid -∗ |={M}=> Q hv mgid)) -∗
      wpWithFail MSpec M Φ_fail (mutex3LockCore τ mid) (fun p : Nat × Nat => iprop(⌜p.1 = mid⌝ ∗ ∃ hv : LLBCSharp.DataVal, Q hv p.2)) :=
  wpWithAbort_mutex3_lock_atomic_trigger hm τ mid Q

theorem wp_mutex3_lock_atomic_trigger {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF] {γt : LLBC.ThreadId}
    {MSpec : MagicSpecs GF SpecE} (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (mid : Nat) (Q : LLBCSharp.DataVal → Nat → IProp GF) :
    ⊢@{IProp GF} (|={M \ ↑LLBC.Iris.syncN, ∅}=> ∃ hv : LLBCSharp.DataVal,
        ⌜LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ ∗
        mutex3Model mid (1 : _root_.Iris.Qp).half (hv, 0) ∗ mutex3LockFlag mid (1 : _root_.Iris.Qp).half false ∗
        (mutex3LockFlag mid (1 : _root_.Iris.Qp).half true ={∅, M \ ↑LLBC.Iris.syncN}=∗
          ∀ mgid : Nat, mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv -∗ mutexGuardCinvTok τ mid mgid -∗ |={M}=> Q hv mgid)) -∗
      wpWith MSpec M Φ_panic (mutex3LockCore τ mid) (fun p : Nat × Nat => iprop(⌜p.1 = mid⌝ ∗ ∃ hv : LLBCSharp.DataVal, Q hv p.2)) :=
  wpWithAbort_mutex3_lock_atomic_trigger hm τ mid Q

theorem wpWithAbort_mutex3_lock_scoped_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_unwind Φ_abort : IProp GF}
    (τ : LLBC.Ty) (mid γ_u : Nat) (q_u : _root_.Iris.Qp)
    (P : LLBCSharp.DataVal → IProp GF) (L_inv : IProp GF)
    (hp : ∀ hv, BI.Timeless (PROP := IProp GF) (P hv))
    (hl : BI.Timeless (PROP := IProp GF) L_inv) :
    ⊢@{IProp GF}
      _root_.Iris.CancelableInvariant.cinv (userAmgN .@ mid) γ_u
        (scopeMutexBody3 mid P L_inv) -∗
      _root_.Iris.CancelableInvariant.own γ_u q_u -∗
      L_inv -∗
      wpWithAbort MSpec M Φ_unwind Φ_abort (mutex3LockCore τ mid)
        (fun p : Nat × Nat => iprop(⌜p.1 = mid⌝ ∗
          ∃ hv : LLBCSharp.DataVal,
            ⌜LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ ∗
            _root_.Iris.CancelableInvariant.own γ_u q_u ∗
            P hv ∗
            mutexGuardModel p.2 (1 : _root_.Iris.Qp).half hv ∗
            mutexGuardCinvTok τ mid p.2)) := by
  iintro #Hcu Hou HL
  dsimp only [mutex3LockCore, SpecE.call]
  rw [wpWithAbort_bind_eq, wpWithAbort_trigger_inr (E := SpecE)]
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
    rw [hhv_z, wpWithAbort_trigger_inr (E := SpecE)]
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

theorem wpWithFail_mutex3_lock_scoped_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF] {γt : LLBC.ThreadId}
    {MSpec : MagicSpecs GF SpecE} (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_fail : FailPost GF}
    (τ : LLBC.Ty) (mid γ_u : Nat) (q_u : _root_.Iris.Qp) (P : LLBCSharp.DataVal → IProp GF) (L_inv : IProp GF)
    (hp : ∀ hv, BI.Timeless (PROP := IProp GF) (P hv)) (hl : BI.Timeless (PROP := IProp GF) L_inv) :
    ⊢@{IProp GF} _root_.Iris.CancelableInvariant.cinv (userAmgN .@ mid) γ_u (scopeMutexBody3 mid P L_inv) -∗
      _root_.Iris.CancelableInvariant.own γ_u q_u -∗ L_inv -∗
      wpWithFail MSpec M Φ_fail (mutex3LockCore τ mid)
        (fun p : Nat × Nat => iprop(⌜p.1 = mid⌝ ∗ ∃ hv : LLBCSharp.DataVal,
          ⌜LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ ∗ _root_.Iris.CancelableInvariant.own γ_u q_u ∗
          P hv ∗ mutexGuardModel p.2 (1 : _root_.Iris.Qp).half hv ∗ mutexGuardCinvTok τ mid p.2)) :=
  wpWithAbort_mutex3_lock_scoped_trigger hm τ mid γ_u q_u P L_inv hp hl

theorem wp_mutex3_lock_scoped_trigger {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF] {γt : LLBC.ThreadId}
    {MSpec : MagicSpecs GF SpecE} (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (mid γ_u : Nat) (q_u : _root_.Iris.Qp) (P : LLBCSharp.DataVal → IProp GF) (L_inv : IProp GF)
    (hp : ∀ hv, BI.Timeless (PROP := IProp GF) (P hv)) (hl : BI.Timeless (PROP := IProp GF) L_inv) :
    ⊢@{IProp GF} _root_.Iris.CancelableInvariant.cinv (userAmgN .@ mid) γ_u (scopeMutexBody3 mid P L_inv) -∗
      _root_.Iris.CancelableInvariant.own γ_u q_u -∗ L_inv -∗
      wpWith MSpec M Φ_panic (mutex3LockCore τ mid)
        (fun p : Nat × Nat => iprop(⌜p.1 = mid⌝ ∗ ∃ hv : LLBCSharp.DataVal,
          ⌜LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ ∗ _root_.Iris.CancelableInvariant.own γ_u q_u ∗
          P hv ∗ mutexGuardModel p.2 (1 : _root_.Iris.Qp).half hv ∗ mutexGuardCinvTok τ mid p.2)) :=
  wpWithAbort_mutex3_lock_scoped_trigger hm τ mid γ_u q_u P L_inv hp hl

theorem wpWithAbort_guard_deref_mut_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_unwind Φ_abort : IProp GF}
    (τ : LLBC.Ty) (mid mgid : Nat) (x_cur : eraseTy (toSymbolicTy τ)) :
    let hv_cur := toDataVal (toSymbolicTy τ) x_cur;
    ⊢@{IProp GF}
      mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur -∗
      wpWithAbort MSpec M Φ_unwind Φ_abort (guardDerefMutCore τ (mid, mgid))
        (fun tup =>
          iprop(⌜toDataVal (toSymbolicTy τ) tup.1 = hv_cur⌝ ∗
            ∀ x_new : eraseDataTy (eraseTyData (toSymbolicTy τ)),
              let hv_new := toDataValD (eraseTyData (toSymbolicTy τ)) x_new;
              wpWithAbort MSpec M Φ_unwind Φ_abort (tup.2.1 x_new)
                (fun rm' => iprop(⌜rm' = (mid, mgid)⌝ ∗
                  mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_new)))) := by
  intro hv_cur
  iintro Hmg
  dsimp only [guardDerefMutCore, SpecE.call]
  rw [wpWithAbort_bind_eq, wpWithAbort_trigger_inr (E := SpecE)]
  iapply (hm.2 _ M _ (rfl : _ = "mutexguard"))
  simp only [MagicSpecs.ofHoare, mutexGuardMagicSpec]
  imodintro; iexists hv_cur
  isplitl [Hmg]
  · iexact Hmg
  · iintro %z_cur %hz
    rw [wpWithAbort_ret]
    imodintro
    imodintro
    isplit
    · ipureintro; rw [toDataVal_dataToEraseTy]; exact hz
    · iintro %x_new
      dsimp only [SpecE.call]
      rw [wpWithAbort_bind_eq, wpWithAbort_trigger_inr (E := SpecE)]
      iapply (hm.2 _ M _ (rfl : _ = "mutexguard"))
      simp only [MagicSpecs.ofHoare, mutexGuardMagicSpec]
      imodintro; iexists ()
      isplitl []
      · ipureintro; trivial
      · iintro %_ Hmg'
        rw [wpWithAbort_ret]
        imodintro
        imodintro
        isplit
        · ipureintro; rfl
        · iexact Hmg'

theorem wpWithFail_guard_deref_mut_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF] {γt : LLBC.ThreadId}
    {MSpec : MagicSpecs GF SpecE} (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_fail : FailPost GF}
    (τ : LLBC.Ty) (mid mgid : Nat) (x_cur : eraseTy (toSymbolicTy τ)) :
    let hv_cur := toDataVal (toSymbolicTy τ) x_cur;
    ⊢@{IProp GF} mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur -∗
      wpWithFail MSpec M Φ_fail (guardDerefMutCore τ (mid, mgid))
        (fun tup => iprop(⌜toDataVal (toSymbolicTy τ) tup.1 = hv_cur⌝ ∗
          ∀ x_new : eraseDataTy (eraseTyData (toSymbolicTy τ)),
            wpWithFail MSpec M Φ_fail (tup.2.1 x_new)
              (fun rm' => iprop(⌜rm' = (mid, mgid)⌝ ∗ mutexGuardModel mgid (1 : _root_.Iris.Qp).half (toDataValD (eraseTyData (toSymbolicTy τ)) x_new))))) :=
  wpWithAbort_guard_deref_mut_trigger hm τ mid mgid x_cur

theorem wp_guard_deref_mut_trigger {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF] {γt : LLBC.ThreadId}
    {MSpec : MagicSpecs GF SpecE} (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (mid mgid : Nat) (x_cur : eraseTy (toSymbolicTy τ)) :
    let hv_cur := toDataVal (toSymbolicTy τ) x_cur;
    ⊢@{IProp GF} mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur -∗
      wpWith MSpec M Φ_panic (guardDerefMutCore τ (mid, mgid))
        (fun tup => iprop(⌜toDataVal (toSymbolicTy τ) tup.1 = hv_cur⌝ ∗
          ∀ x_new : eraseDataTy (eraseTyData (toSymbolicTy τ)),
            wpWith MSpec M Φ_panic (tup.2.1 x_new)
              (fun rm' => iprop(⌜rm' = (mid, mgid)⌝ ∗ mutexGuardModel mgid (1 : _root_.Iris.Qp).half (toDataValD (eraseTyData (toSymbolicTy τ)) x_new))))) :=
  wpWithAbort_guard_deref_mut_trigger hm τ mid mgid x_cur

theorem wpWithAbort_guard_deref_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_unwind Φ_abort : IProp GF}
    (τ : LLBC.Ty) (mid mgid : Nat) (x_cur : eraseTy (toSymbolicTy τ)) :
    let hv_cur := toDataVal (toSymbolicTy τ) x_cur;
    ⊢@{IProp GF}
      mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur -∗
      wpWithAbort MSpec M Φ_unwind Φ_abort (guardDerefCore τ (mid, mgid))
        (fun x_out => iprop(⌜toDataVal (toSymbolicTy τ) x_out = hv_cur⌝ ∗
          mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur)) := by
  intro hv_cur
  iintro Hmg
  dsimp only [guardDerefCore, SpecE.call]
  rw [wpWithAbort_bind_eq, wpWithAbort_trigger_inr (E := SpecE)]
  iapply (hm.2 _ M _ (rfl : _ = "mutexguard"))
  simp only [MagicSpecs.ofHoare, mutexGuardMagicSpec]
  imodintro; iexists hv_cur
  isplitl [Hmg]
  · iexact Hmg
  · iintro %z_cur ⟨%hz, Hmg'⟩
    rw [wpWithAbort_ret]
    imodintro
    imodintro
    isplit
    · ipureintro; rw [toDataVal_dataToEraseTy]; exact hz
    · iexact Hmg'

theorem wpWithFail_guard_deref_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF] {γt : LLBC.ThreadId}
    {MSpec : MagicSpecs GF SpecE} (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_fail : FailPost GF}
    (τ : LLBC.Ty) (mid mgid : Nat) (x_cur : eraseTy (toSymbolicTy τ)) :
    let hv_cur := toDataVal (toSymbolicTy τ) x_cur;
    ⊢@{IProp GF} mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur -∗
      wpWithFail MSpec M Φ_fail (guardDerefCore τ (mid, mgid))
        (fun x_out => iprop(⌜toDataVal (toSymbolicTy τ) x_out = hv_cur⌝ ∗ mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur)) :=
  wpWithAbort_guard_deref_trigger hm τ mid mgid x_cur

theorem wp_guard_deref_trigger {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF] {γt : LLBC.ThreadId}
    {MSpec : MagicSpecs GF SpecE} (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (mid mgid : Nat) (x_cur : eraseTy (toSymbolicTy τ)) :
    let hv_cur := toDataVal (toSymbolicTy τ) x_cur;
    ⊢@{IProp GF} mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur -∗
      wpWith MSpec M Φ_panic (guardDerefCore τ (mid, mgid))
        (fun x_out => iprop(⌜toDataVal (toSymbolicTy τ) x_out = hv_cur⌝ ∗ mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur)) :=
  wpWithAbort_guard_deref_trigger hm τ mid mgid x_cur

theorem wpWithAbort_guard_drop_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_unwind Φ_abort : IProp GF}
    (τ : LLBC.Ty) (mid mgid : Nat) (x_cur : eraseTy (toSymbolicTy τ)) :
    let hv_cur := toDataVal (toSymbolicTy τ) x_cur;
    ⊢@{IProp GF}
      ⌜LLBCSharp.DataValHasTy hv_cur (eraseTyData (toSymbolicTy τ))⌝ -∗
      mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur -∗
      mutexGuardCinvTok τ mid mgid -∗
      mutex3LockFlag mid (1 : _root_.Iris.Qp).half true -∗
      wpWithAbort MSpec M Φ_unwind Φ_abort (guardDropCore τ (mid, mgid))
        (fun _ : Unit => iprop(mutex3Model mid (1 : _root_.Iris.Qp).half (hv_cur, 0) ∗
          mutex3LockFlag mid (1 : _root_.Iris.Qp).half false)) := by
  intro hv_cur
  iintro %hdt Hmg Htok Hlf
  dsimp only [guardDropCore, SpecE.call]
  rw [wpWithAbort_bind_eq, wpWithAbort_trigger_inr (E := SpecE)]
  iapply (hm.2 _ M _ (rfl : _ = "mutexguard"))
  simp only [MagicSpecs.ofHoare, mutexGuardMagicSpec]
  imodintro; iexists hv_cur
  isplitl [Hmg Htok]
  · iframe Hmg Htok
  · iintro %z_cur %hz
    have hhv_z : toDataVal (toSymbolicTy τ) (dataToEraseTy (toSymbolicTy τ) z_cur) = hv_cur := by
      rw [toDataVal_dataToEraseTy]; exact hz
    rw [hhv_z, wpWithAbort_trigger_inr (E := SpecE)]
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

theorem wpWithFail_guard_drop_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF] {γt : LLBC.ThreadId}
    {MSpec : MagicSpecs GF SpecE} (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_fail : FailPost GF}
    (τ : LLBC.Ty) (mid mgid : Nat) (x_cur : eraseTy (toSymbolicTy τ)) :
    let hv_cur := toDataVal (toSymbolicTy τ) x_cur;
    ⊢@{IProp GF} ⌜LLBCSharp.DataValHasTy hv_cur (eraseTyData (toSymbolicTy τ))⌝ -∗
      mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur -∗ mutexGuardCinvTok τ mid mgid -∗
      mutex3LockFlag mid (1 : _root_.Iris.Qp).half true -∗
      wpWithFail MSpec M Φ_fail (guardDropCore τ (mid, mgid))
        (fun _ : Unit => iprop(mutex3Model mid (1 : _root_.Iris.Qp).half (hv_cur, 0) ∗ mutex3LockFlag mid (1 : _root_.Iris.Qp).half false)) :=
  wpWithAbort_guard_drop_trigger hm τ mid mgid x_cur

theorem wp_guard_drop_trigger {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF] {γt : LLBC.ThreadId}
    {MSpec : MagicSpecs GF SpecE} (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (mid mgid : Nat) (x_cur : eraseTy (toSymbolicTy τ)) :
    let hv_cur := toDataVal (toSymbolicTy τ) x_cur;
    ⊢@{IProp GF} ⌜LLBCSharp.DataValHasTy hv_cur (eraseTyData (toSymbolicTy τ))⌝ -∗
      mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur -∗ mutexGuardCinvTok τ mid mgid -∗
      mutex3LockFlag mid (1 : _root_.Iris.Qp).half true -∗
      wpWith MSpec M Φ_panic (guardDropCore τ (mid, mgid))
        (fun _ : Unit => iprop(mutex3Model mid (1 : _root_.Iris.Qp).half (hv_cur, 0) ∗ mutex3LockFlag mid (1 : _root_.Iris.Qp).half false)) :=
  wpWithAbort_guard_drop_trigger hm τ mid mgid x_cur

theorem wpWithAbort_guard_drop_atomic_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_unwind Φ_abort : IProp GF}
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
      wpWithAbort MSpec M Φ_unwind Φ_abort (guardDropCore τ (mid, mgid)) (fun _ : Unit => Q) := by
  intro hv_cur
  iintro %hdt Hmg Htok Hau
  dsimp only [guardDropCore, SpecE.call]
  rw [wpWithAbort_bind_eq, wpWithAbort_trigger_inr (E := SpecE)]
  iapply (hm.2 _ M _ (rfl : _ = "mutexguard"))
  simp only [MagicSpecs.ofHoare, mutexGuardMagicSpec]
  imodintro; iexists hv_cur
  isplitl [Hmg Htok]
  · iframe Hmg Htok
  · iintro %z_cur %hz
    have hhv_z : toDataVal (toSymbolicTy τ) (dataToEraseTy (toSymbolicTy τ) z_cur) = hv_cur := by
      rw [toDataVal_dataToEraseTy]; exact hz
    rw [hhv_z, wpWithAbort_trigger_inr (E := SpecE)]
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

theorem wpWithFail_guard_drop_atomic_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF] {γt : LLBC.ThreadId}
    {MSpec : MagicSpecs GF SpecE} (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_fail : FailPost GF}
    (τ : LLBC.Ty) (mid mgid : Nat) (x_cur : eraseTy (toSymbolicTy τ)) (Q : IProp GF) :
    let hv_cur := toDataVal (toSymbolicTy τ) x_cur;
    ⊢@{IProp GF} ⌜LLBCSharp.DataValHasTy hv_cur (eraseTyData (toSymbolicTy τ))⌝ -∗
      mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur -∗ mutexGuardCinvTok τ mid mgid -∗
      (|={M \ ↑LLBC.Iris.syncN, ∅}=> mutex3LockFlag mid (1 : _root_.Iris.Qp).half true ∗
        (mutex3Model mid (1 : _root_.Iris.Qp).half (hv_cur, 0) -∗
          (mutex3LockFlag mid (1 : _root_.Iris.Qp).half false ={∅, M \ ↑LLBC.Iris.syncN}=∗ |={M}=> Q))) -∗
      wpWithFail MSpec M Φ_fail (guardDropCore τ (mid, mgid)) (fun _ : Unit => Q) :=
  wpWithAbort_guard_drop_atomic_trigger hm τ mid mgid x_cur Q

theorem wp_guard_drop_atomic_trigger {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF] {γt : LLBC.ThreadId}
    {MSpec : MagicSpecs GF SpecE} (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (mid mgid : Nat) (x_cur : eraseTy (toSymbolicTy τ)) (Q : IProp GF) :
    let hv_cur := toDataVal (toSymbolicTy τ) x_cur;
    ⊢@{IProp GF} ⌜LLBCSharp.DataValHasTy hv_cur (eraseTyData (toSymbolicTy τ))⌝ -∗
      mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur -∗ mutexGuardCinvTok τ mid mgid -∗
      (|={M \ ↑LLBC.Iris.syncN, ∅}=> mutex3LockFlag mid (1 : _root_.Iris.Qp).half true ∗
        (mutex3Model mid (1 : _root_.Iris.Qp).half (hv_cur, 0) -∗
          (mutex3LockFlag mid (1 : _root_.Iris.Qp).half false ={∅, M \ ↑LLBC.Iris.syncN}=∗ |={M}=> Q))) -∗
      wpWith MSpec M Φ_panic (guardDropCore τ (mid, mgid)) (fun _ : Unit => Q) :=
  wpWithAbort_guard_drop_atomic_trigger hm τ mid mgid x_cur Q

theorem wpWithAbort_guard_drop_scoped_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_unwind Φ_abort : IProp GF}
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
      wpWithAbort MSpec M Φ_unwind Φ_abort (guardDropCore τ (mid, mgid))
        (fun _ : Unit => iprop(_root_.Iris.CancelableInvariant.own γ_u q_u ∗ L_inv)) := by
  intro hv_cur
  iintro %hdt Hmg Htok #Hcu Hou HP
  dsimp only [guardDropCore, SpecE.call]
  rw [wpWithAbort_bind_eq, wpWithAbort_trigger_inr (E := SpecE)]
  iapply (hm.2 _ M _ (rfl : _ = "mutexguard"))
  simp only [MagicSpecs.ofHoare, mutexGuardMagicSpec]
  imodintro; iexists hv_cur
  isplitl [Hmg Htok]
  · iframe Hmg Htok
  · iintro %z_cur %hz
    have hhv_z : toDataVal (toSymbolicTy τ) (dataToEraseTy (toSymbolicTy τ) z_cur) = hv_cur := by
      rw [toDataVal_dataToEraseTy]; exact hz
    rw [hhv_z, wpWithAbort_trigger_inr (E := SpecE)]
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

theorem wpWithFail_guard_drop_scoped_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF] {γt : LLBC.ThreadId}
    {MSpec : MagicSpecs GF SpecE} (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_fail : FailPost GF}
    (τ : LLBC.Ty) (mid mgid γ_u : Nat) (q_u : _root_.Iris.Qp) (P : LLBCSharp.DataVal → IProp GF) (L_inv : IProp GF)
    (hp : ∀ hv, BI.Timeless (PROP := IProp GF) (P hv)) (hl : BI.Timeless (PROP := IProp GF) L_inv)
    (x_cur : eraseTy (toSymbolicTy τ)) :
    let hv_cur := toDataVal (toSymbolicTy τ) x_cur;
    ⊢@{IProp GF} ⌜LLBCSharp.DataValHasTy hv_cur (eraseTyData (toSymbolicTy τ))⌝ -∗
      mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur -∗ mutexGuardCinvTok τ mid mgid -∗
      _root_.Iris.CancelableInvariant.cinv (userAmgN .@ mid) γ_u (scopeMutexBody3 mid P L_inv) -∗
      _root_.Iris.CancelableInvariant.own γ_u q_u -∗ P hv_cur -∗
      wpWithFail MSpec M Φ_fail (guardDropCore τ (mid, mgid))
        (fun _ : Unit => iprop(_root_.Iris.CancelableInvariant.own γ_u q_u ∗ L_inv)) :=
  wpWithAbort_guard_drop_scoped_trigger hm τ mid mgid γ_u q_u P L_inv hp hl x_cur

theorem wp_guard_drop_scoped_trigger {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF] {γt : LLBC.ThreadId}
    {MSpec : MagicSpecs GF SpecE} (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (mid mgid γ_u : Nat) (q_u : _root_.Iris.Qp) (P : LLBCSharp.DataVal → IProp GF) (L_inv : IProp GF)
    (hp : ∀ hv, BI.Timeless (PROP := IProp GF) (P hv)) (hl : BI.Timeless (PROP := IProp GF) L_inv)
    (x_cur : eraseTy (toSymbolicTy τ)) :
    let hv_cur := toDataVal (toSymbolicTy τ) x_cur;
    ⊢@{IProp GF} ⌜LLBCSharp.DataValHasTy hv_cur (eraseTyData (toSymbolicTy τ))⌝ -∗
      mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur -∗ mutexGuardCinvTok τ mid mgid -∗
      _root_.Iris.CancelableInvariant.cinv (userAmgN .@ mid) γ_u (scopeMutexBody3 mid P L_inv) -∗
      _root_.Iris.CancelableInvariant.own γ_u q_u -∗ P hv_cur -∗
      wpWith MSpec M Φ_panic (guardDropCore τ (mid, mgid))
        (fun _ : Unit => iprop(_root_.Iris.CancelableInvariant.own γ_u q_u ∗ L_inv)) :=
  wpWithAbort_guard_drop_scoped_trigger hm τ mid mgid γ_u q_u P L_inv hp hl x_cur


theorem wpWithAbort_guard_mut_enter_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_unwind Φ_abort : IProp GF}
    (τ : LLBC.Ty) (mid mgid : Nat) (hv_cur : LLBCSharp.DataVal) :
    ⊢@{IProp GF}
      mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur -∗
      wpWithAbort MSpec M Φ_unwind Φ_abort
        (SpecE.call "mutexguard" "mut_enter" [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))]
          (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
        (fun r => iprop(⌜LLBC.toDataValD (eraseTyData (toSymbolicTy τ)) r = hv_cur⌝)) := by
  iintro Hmg
  dsimp only [SpecE.call]
  rw [wpWithAbort_trigger_inr (E := SpecE)]
  iapply (hm.2 _ M _ (rfl : _ = "mutexguard"))
  simp only [MagicSpecs.ofHoare, mutexGuardMagicSpec]
  imodintro; iexists hv_cur
  isplitl [Hmg]; · iexact Hmg
  · iintro %r %hr; imodintro; ipureintro; exact hr

theorem wpWithFail_guard_mut_enter_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF] {γt : LLBC.ThreadId}
    {MSpec : MagicSpecs GF SpecE} (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_fail : FailPost GF}
    (τ : LLBC.Ty) (mid mgid : Nat) (hv_cur : LLBCSharp.DataVal) :
    ⊢@{IProp GF} mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur -∗
      wpWithFail MSpec M Φ_fail
        (SpecE.call "mutexguard" "mut_enter" [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))]
          (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
        (fun r => iprop(⌜LLBC.toDataValD (eraseTyData (toSymbolicTy τ)) r = hv_cur⌝)) :=
  wpWithAbort_guard_mut_enter_trigger hm τ mid mgid hv_cur

theorem wp_guard_mut_enter_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF] {γt : LLBC.ThreadId}
    {MSpec : MagicSpecs GF SpecE} (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (mid mgid : Nat) (hv_cur : LLBCSharp.DataVal) :
    ⊢@{IProp GF} mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur -∗
      wpWith MSpec M Φ_panic
        (SpecE.call "mutexguard" "mut_enter" [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))]
          (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
        (fun r => iprop(⌜LLBC.toDataValD (eraseTyData (toSymbolicTy τ)) r = hv_cur⌝)) :=
  wpWithAbort_guard_mut_enter_trigger hm τ mid mgid hv_cur

theorem wpWithAbort_guard_mut_exit_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_unwind Φ_abort : IProp GF}
    (mid mgid : Nat) (hv_new : LLBCSharp.DataVal) :
    ⊢@{IProp GF}
      wpWithAbort MSpec M Φ_unwind Φ_abort
        (SpecE.call "mutexguard" "mut_exit"
          [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid)), hv_new] (.data .unit) none)
        (fun _ : Unit => mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_new) := by
  dsimp only [SpecE.call]
  rw [wpWithAbort_trigger_inr (E := SpecE)]
  iapply (hm.2 _ M _ (rfl : _ = "mutexguard"))
  simp only [MagicSpecs.ofHoare, mutexGuardMagicSpec]
  imodintro; iexists ()
  isplitl []; · ipureintro; trivial
  · iintro %_ Hmg'; imodintro; iexact Hmg'

theorem wpWithFail_guard_mut_exit_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF] {γt : LLBC.ThreadId}
    {MSpec : MagicSpecs GF SpecE} (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_fail : FailPost GF}
    (mid mgid : Nat) (hv_new : LLBCSharp.DataVal) :
    ⊢@{IProp GF} wpWithFail MSpec M Φ_fail
        (SpecE.call "mutexguard" "mut_exit" [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid)), hv_new] (.data .unit) none)
        (fun _ : Unit => mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_new) :=
  wpWithAbort_guard_mut_exit_trigger hm mid mgid hv_new

theorem wp_guard_mut_exit_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF] {γt : LLBC.ThreadId}
    {MSpec : MagicSpecs GF SpecE} (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (mid mgid : Nat) (hv_new : LLBCSharp.DataVal) :
    ⊢@{IProp GF} wpWith MSpec M Φ_panic
        (SpecE.call "mutexguard" "mut_exit" [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid)), hv_new] (.data .unit) none)
        (fun _ : Unit => mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_new) :=
  wpWithAbort_guard_mut_exit_trigger hm mid mgid hv_new

theorem wpWithAbort_guard_deref_call_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF] {γt : LLBC.ThreadId}
    {MSpec : MagicSpecs GF SpecE} (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_unwind Φ_abort : IProp GF}
    (τ : LLBC.Ty) (mid mgid : Nat) (hv_cur : LLBCSharp.DataVal) :
    ⊢@{IProp GF} mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur -∗
      wpWithAbort MSpec M Φ_unwind Φ_abort
        (SpecE.call "mutexguard" "deref" [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))]
          (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
        (fun r => iprop(⌜LLBC.toDataValD (eraseTyData (toSymbolicTy τ)) r = hv_cur⌝ ∗
          mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur)) := by
  iintro Hmg
  dsimp only [SpecE.call]
  rw [wpWithAbort_trigger_inr (E := SpecE)]
  iapply (hm.2 _ M _ (rfl : _ = "mutexguard"))
  simp only [MagicSpecs.ofHoare, mutexGuardMagicSpec]
  imodintro; iexists hv_cur
  isplitl [Hmg]; · iexact Hmg
  · iintro %r ⟨%hr, Hmg'⟩
    imodintro
    isplitl []
    · ipureintro; exact hr
    · iexact Hmg'

theorem wpWithFail_guard_deref_call_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF] {γt : LLBC.ThreadId}
    {MSpec : MagicSpecs GF SpecE} (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_fail : FailPost GF}
    (τ : LLBC.Ty) (mid mgid : Nat) (hv_cur : LLBCSharp.DataVal) :
    ⊢@{IProp GF} mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur -∗
      wpWithFail MSpec M Φ_fail
        (SpecE.call "mutexguard" "deref" [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))]
          (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
        (fun r => iprop(⌜LLBC.toDataValD (eraseTyData (toSymbolicTy τ)) r = hv_cur⌝ ∗
          mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur)) :=
  wpWithAbort_guard_deref_call_trigger hm τ mid mgid hv_cur

theorem wp_guard_deref_call_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF] {γt : LLBC.ThreadId}
    {MSpec : MagicSpecs GF SpecE} (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (mid mgid : Nat) (hv_cur : LLBCSharp.DataVal) :
    ⊢@{IProp GF} mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur -∗
      wpWith MSpec M Φ_panic
        (SpecE.call "mutexguard" "deref" [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))]
          (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
        (fun r => iprop(⌜LLBC.toDataValD (eraseTyData (toSymbolicTy τ)) r = hv_cur⌝ ∗
          mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur)) :=
  wpWithAbort_guard_deref_call_trigger hm τ mid mgid hv_cur

theorem wpWithAbort_guard_drop_call_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF] {γt : LLBC.ThreadId}
    {MSpec : MagicSpecs GF SpecE} (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_unwind Φ_abort : IProp GF}
    (τ : LLBC.Ty) (mid mgid : Nat) (hv_cur : LLBCSharp.DataVal) :
    ⊢@{IProp GF} mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur -∗ mutexGuardCinvTok τ mid mgid -∗
      wpWithAbort MSpec M Φ_unwind Φ_abort
        (SpecE.call "mutexguard" "drop" [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))]
          (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
        (fun r => iprop(⌜LLBC.toDataValD (eraseTyData (toSymbolicTy τ)) r = hv_cur⌝)) := by
  iintro Hmg Htok
  dsimp only [SpecE.call]
  rw [wpWithAbort_trigger_inr (E := SpecE)]
  iapply (hm.2 _ M _ (rfl : _ = "mutexguard"))
  simp only [MagicSpecs.ofHoare, mutexGuardMagicSpec]
  imodintro; iexists hv_cur
  isplitl [Hmg Htok]; · iframe Hmg Htok
  · iintro %r %hr; imodintro; ipureintro; exact hr

theorem wpWithFail_guard_drop_call_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF] {γt : LLBC.ThreadId}
    {MSpec : MagicSpecs GF SpecE} (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_fail : FailPost GF}
    (τ : LLBC.Ty) (mid mgid : Nat) (hv_cur : LLBCSharp.DataVal) :
    ⊢@{IProp GF} mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur -∗ mutexGuardCinvTok τ mid mgid -∗
      wpWithFail MSpec M Φ_fail
        (SpecE.call "mutexguard" "drop" [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))]
          (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
        (fun r => iprop(⌜LLBC.toDataValD (eraseTyData (toSymbolicTy τ)) r = hv_cur⌝)) :=
  wpWithAbort_guard_drop_call_trigger hm τ mid mgid hv_cur

theorem wp_guard_drop_call_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF] {γt : LLBC.ThreadId}
    {MSpec : MagicSpecs GF SpecE} (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (mid mgid : Nat) (hv_cur : LLBCSharp.DataVal) :
    ⊢@{IProp GF} mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur -∗ mutexGuardCinvTok τ mid mgid -∗
      wpWith MSpec M Φ_panic
        (SpecE.call "mutexguard" "drop" [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))]
          (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
        (fun r => iprop(⌜LLBC.toDataValD (eraseTyData (toSymbolicTy τ)) r = hv_cur⌝)) :=
  wpWithAbort_guard_drop_call_trigger hm τ mid mgid hv_cur


theorem wpWithAbort_mutex3_lock_enter_scoped_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_unwind Φ_abort : IProp GF}
    (τ : LLBC.Ty) (mid γ_u : Nat) (q_u : _root_.Iris.Qp)
    (P : LLBCSharp.DataVal → IProp GF) (L_inv : IProp GF)
    (hp : ∀ hv, BI.Timeless (PROP := IProp GF) (P hv))
    (hl : BI.Timeless (PROP := IProp GF) L_inv) :
    ⊢@{IProp GF}
      _root_.Iris.CancelableInvariant.cinv (userAmgN .@ mid) γ_u
        (scopeMutexBody3 mid P L_inv) -∗
      _root_.Iris.CancelableInvariant.own γ_u q_u -∗
      L_inv -∗
      wpWithAbort MSpec M Φ_unwind Φ_abort
        (SpecE.call "mutex3" "lock_enter" [.adt "Mutex" (.nat mid)]
          (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
        (fun z => iprop(⌜LLBCSharp.DataValHasTy
            (LLBC.toDataValD (eraseTyData (toSymbolicTy τ)) z)
            (eraseTyData (toSymbolicTy τ))⌝ ∗
          _root_.Iris.CancelableInvariant.own γ_u q_u ∗
          P (LLBC.toDataValD (eraseTyData (toSymbolicTy τ)) z))) := by
  iintro #Hcu Hou HL
  dsimp only [SpecE.call]
  rw [wpWithAbort_trigger_inr (E := SpecE)]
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

theorem wpWithFail_mutex3_lock_enter_scoped_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF] {γt : LLBC.ThreadId}
    {MSpec : MagicSpecs GF SpecE} (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_fail : FailPost GF}
    (τ : LLBC.Ty) (mid γ_u : Nat) (q_u : _root_.Iris.Qp) (P : LLBCSharp.DataVal → IProp GF) (L_inv : IProp GF)
    (hp : ∀ hv, BI.Timeless (PROP := IProp GF) (P hv)) (hl : BI.Timeless (PROP := IProp GF) L_inv) :
    ⊢@{IProp GF} _root_.Iris.CancelableInvariant.cinv (userAmgN .@ mid) γ_u (scopeMutexBody3 mid P L_inv) -∗
      _root_.Iris.CancelableInvariant.own γ_u q_u -∗ L_inv -∗
      wpWithFail MSpec M Φ_fail
        (SpecE.call "mutex3" "lock_enter" [.adt "Mutex" (.nat mid)] (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
        (fun z => iprop(⌜LLBCSharp.DataValHasTy (LLBC.toDataValD (eraseTyData (toSymbolicTy τ)) z) (eraseTyData (toSymbolicTy τ))⌝ ∗
          _root_.Iris.CancelableInvariant.own γ_u q_u ∗ P (LLBC.toDataValD (eraseTyData (toSymbolicTy τ)) z))) :=
  wpWithAbort_mutex3_lock_enter_scoped_trigger hm τ mid γ_u q_u P L_inv hp hl

theorem wp_mutex3_lock_enter_scoped_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF] {γt : LLBC.ThreadId}
    {MSpec : MagicSpecs GF SpecE} (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (mid γ_u : Nat) (q_u : _root_.Iris.Qp) (P : LLBCSharp.DataVal → IProp GF) (L_inv : IProp GF)
    (hp : ∀ hv, BI.Timeless (PROP := IProp GF) (P hv)) (hl : BI.Timeless (PROP := IProp GF) L_inv) :
    ⊢@{IProp GF} _root_.Iris.CancelableInvariant.cinv (userAmgN .@ mid) γ_u (scopeMutexBody3 mid P L_inv) -∗
      _root_.Iris.CancelableInvariant.own γ_u q_u -∗ L_inv -∗
      wpWith MSpec M Φ_panic
        (SpecE.call "mutex3" "lock_enter" [.adt "Mutex" (.nat mid)] (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
        (fun z => iprop(⌜LLBCSharp.DataValHasTy (LLBC.toDataValD (eraseTyData (toSymbolicTy τ)) z) (eraseTyData (toSymbolicTy τ))⌝ ∗
          _root_.Iris.CancelableInvariant.own γ_u q_u ∗ P (LLBC.toDataValD (eraseTyData (toSymbolicTy τ)) z))) :=
  wpWithAbort_mutex3_lock_enter_scoped_trigger hm τ mid γ_u q_u P L_inv hp hl

theorem wpWithAbort_mutex3_lock_exit_scoped_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF] {γt : LLBC.ThreadId}
    {MSpec : MagicSpecs GF SpecE} (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_unwind Φ_abort : IProp GF}
    (τ : LLBC.Ty) (mid γ_u : Nat) (q_u : _root_.Iris.Qp) (P : LLBCSharp.DataVal → IProp GF) (L_inv : IProp GF)
    (hp : ∀ hv, BI.Timeless (PROP := IProp GF) (P hv)) (hl : BI.Timeless (PROP := IProp GF) L_inv) (hv_cur : LLBCSharp.DataVal) :
    ⊢@{IProp GF} ⌜LLBCSharp.DataValHasTy hv_cur (eraseTyData (toSymbolicTy τ))⌝ -∗
      _root_.Iris.CancelableInvariant.cinv (userAmgN .@ mid) γ_u (scopeMutexBody3 mid P L_inv) -∗
      _root_.Iris.CancelableInvariant.own γ_u q_u -∗ P hv_cur -∗
      wpWithAbort MSpec M Φ_unwind Φ_abort
        (SpecE.call "mutex3" "lock_exit" [.adt "Mutex" (.nat mid), hv_cur] (.data .unit) (some (1, .bot τ)))
        (fun _ : Unit => iprop(_root_.Iris.CancelableInvariant.own γ_u q_u ∗ L_inv)) := by
  iintro %hdt #Hcu Hou HP
  dsimp only [SpecE.call]
  rw [wpWithAbort_trigger_inr (E := SpecE)]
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

theorem wpWithFail_mutex3_lock_exit_scoped_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF] {γt : LLBC.ThreadId}
    {MSpec : MagicSpecs GF SpecE} (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_fail : FailPost GF}
    (τ : LLBC.Ty) (mid γ_u : Nat) (q_u : _root_.Iris.Qp) (P : LLBCSharp.DataVal → IProp GF) (L_inv : IProp GF)
    (hp : ∀ hv, BI.Timeless (PROP := IProp GF) (P hv)) (hl : BI.Timeless (PROP := IProp GF) L_inv) (hv_cur : LLBCSharp.DataVal) :
    ⊢@{IProp GF} ⌜LLBCSharp.DataValHasTy hv_cur (eraseTyData (toSymbolicTy τ))⌝ -∗
      _root_.Iris.CancelableInvariant.cinv (userAmgN .@ mid) γ_u (scopeMutexBody3 mid P L_inv) -∗
      _root_.Iris.CancelableInvariant.own γ_u q_u -∗ P hv_cur -∗
      wpWithFail MSpec M Φ_fail
        (SpecE.call "mutex3" "lock_exit" [.adt "Mutex" (.nat mid), hv_cur] (.data .unit) (some (1, .bot τ)))
        (fun _ : Unit => iprop(_root_.Iris.CancelableInvariant.own γ_u q_u ∗ L_inv)) :=
  wpWithAbort_mutex3_lock_exit_scoped_trigger hm τ mid γ_u q_u P L_inv hp hl hv_cur

theorem wp_mutex3_lock_exit_scoped_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF] {γt : LLBC.ThreadId}
    {MSpec : MagicSpecs GF SpecE} (hm : MutexGuardMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (mid γ_u : Nat) (q_u : _root_.Iris.Qp) (P : LLBCSharp.DataVal → IProp GF) (L_inv : IProp GF)
    (hp : ∀ hv, BI.Timeless (PROP := IProp GF) (P hv)) (hl : BI.Timeless (PROP := IProp GF) L_inv) (hv_cur : LLBCSharp.DataVal) :
    ⊢@{IProp GF} ⌜LLBCSharp.DataValHasTy hv_cur (eraseTyData (toSymbolicTy τ))⌝ -∗
      _root_.Iris.CancelableInvariant.cinv (userAmgN .@ mid) γ_u (scopeMutexBody3 mid P L_inv) -∗
      _root_.Iris.CancelableInvariant.own γ_u q_u -∗ P hv_cur -∗
      wpWith MSpec M Φ_panic
        (SpecE.call "mutex3" "lock_exit" [.adt "Mutex" (.nat mid), hv_cur] (.data .unit) (some (1, .bot τ)))
        (fun _ : Unit => iprop(_root_.Iris.CancelableInvariant.own γ_u q_u ∗ L_inv)) :=
  wpWithAbort_mutex3_lock_exit_scoped_trigger hm τ mid γ_u q_u P L_inv hp hl hv_cur


end SpecsAndPL

end LeanDev.LLBC.MutexGuardLib
