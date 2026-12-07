import LeanDev.Examples.Lib.UnsafeCell
import LeanDev.UnsafeAutomation
import LeanDev.LinkedProgNestedLift
import Iris.Algebra.Lib.DFracAgree

/-!
# `RefMut<'a, T>` (`hForget` unconditional) Open `SemAdtEnv`, `SpecE`, & End-to-End `PL` Adequacy

This module defines a self-contained Stage 1a 3-state `RefCell<T>` / `RefMut<'a, T>` verification
stack (`Unborrowed` / `MutBorrowed` / `LeakedMut`) with zero edits to `UnsafeRefCellAndRc.lean`:

- **`refCellSpec τ`**: `!Freeze`, `isSend := τ.isSend`, `!Sync`, `sizeof = 1 + τ.sizeof`,
  logical model `.nat` carrying `rcid`.
- **`refMutSpec ρ τ`**: `!Freeze`, `!Send`, `!Sync`, `hForget` unconditional,
  `regionArgs := [ρ]`, `regionBackModels := [none]`, `sizeof = 1` (`[.ptr a_rc]`),
  `model = .prod .nat .nat` carrying `(rcid, rmid)`.
- **3-State `CancelableInvariant` (`P_refcell3`)**: Stored in
  `CancelableInvariant.cinv ((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ rcid)` (so `SemAdtEntry.hForget`
  and `unshareKeyed` run under `↑syncN ⊆ E` with zero `naPool` dependency!).
  Supports both explicit `refmut_drop` (`MutBorrowed → Unborrowed`) and `ToAbs` forgetting
  (`SemAdtEntry.hForget`: `MutBorrowed → LeakedMut`), plus `refcell_into_inner` from both
  `Unborrowed` and `LeakedMut`.
- **Zero-callback client proofs**:
  1. `main_refmut` (`refmut_client_adequate`): explicit `refmut_drop` + two `refmut_deref_mut`
     mutations + `refcell_into_inner` (`assert!(fin == 42)`).
  2. `forget_refmut_main` (`forget_refmut_adequate`): `refmut_deref_mut` mutation (`+32 → 42`)
     + forgetting `rm` without `refmut_drop` + `refcell_into_inner(rc)` (`assert!(fin == 42)`).
-/

namespace LeanDev.LLBC.UnsafeRefMut

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.IrisWP
open LeanDev.LLBC.UnsafeCellLib
open LeanDev.UnsafeAutomation
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 1: `AdtSpec`s & Ghost State (`RefMutGpreS`, `RefMutS`) -/

section AdtSpecAndGhost

/-- `LLBC.AdtSpec` for `RefCell<τ>`: `!Freeze`, `isSend := τ.isSend`, `!Sync`,
    `sizeof = 1 + τ.sizeof`, logical model `.nat` carrying `rcid`. -/
@[reducible] def refCellSpec (τ : LLBC.Ty) : LLBC.AdtSpec :=
  .mk "RefCell" (.cons τ .nil) τ.sizeof .nat
    { isFreeze := Bool.false, isSend := τ.isSend, isSync := Bool.false }

theorem refCellSpec_sizeof (τ : LLBC.Ty) : (refCellSpec τ).sizeof = 1 + τ.sizeof := by
  simp only [LLBC.AdtSpec.sizeof]
  omega

/-- `LLBC.AdtSpec` for `RefMut<'ρ, τ>`: `!Freeze`, `!Send`, `!Sync`, `hForget` unconditional,
    `sizeof = 1` (`[.ptr a_rc]`), logical model `.prod .nat .nat` carrying `(rcid, rmid)`. -/
@[reducible] def refMutSpec (ρ : LLBC.RegionVar) (τ : LLBC.Ty) : LLBC.AdtSpec :=
  .mk "RefMut" (.cons τ .nil) 0 (.prod .nat .nat)
    { isFreeze  := Bool.false
      isSend    := Bool.false
      isSync    := Bool.false }
    [ρ] [none]

theorem refMutSpec_sizeof (ρ : LLBC.RegionVar) (τ : LLBC.Ty) : (refMutSpec ρ τ).sizeof = 1 := by
  simp only [LLBC.AdtSpec.sizeof]

abbrev NatMapF (V : Type) : Type := Std.ExtTreeMap Nat V compare

abbrev RefCellReaderF : _root_.Iris.COFE.OFunctorPre :=
  _root_.Iris.constOF
    (_root_.HeapView _root_.Iris.GName (_root_.Iris.Agree (_root_.Iris.DiscreteO (_root_.Iris.Qp × LLBC.Val))) NatMapF)

abbrev RefCellParkF : _root_.Iris.COFE.OFunctorPre :=
  _root_.Iris.constOF (Option (Prod _root_.Iris.Qp (_root_.Iris.Agree (_root_.Iris.DiscreteO _root_.Iris.Qp))))

abbrev RefMutRegVal : Type :=
  Nat × PL.Addr × LLBC.CellId × LLBC.CellId ×
    _root_.Iris.GName × _root_.Iris.GName × _root_.Iris.GName × _root_.Iris.GName × _root_.Iris.GName ×
    LLBC.ThreadId × _root_.Iris.Qp

/-- Combined `RefCell` state RA at a single `rcid : GName`:
    1st slot: persistent agreement `rcid ↦ γ_rd` (`GhostMap` for active/leaked `rmid`);
    2nd slot: fractional `DFracAgree` `(hv, flag)`. -/
abbrev RefCell3StateF : _root_.Iris.COFE.OFunctorPre :=
  _root_.Iris.constOF
    (Prod (Option (_root_.Iris.Agree (_root_.Iris.DiscreteO _root_.Iris.GName)))
          (Option (_root_.Iris.DFracAgree.DFracAgreeR (_root_.Iris.DiscreteO (LLBCSharp.DataVal × Int)))))

/-- Combined `RefMut` guard state RA at a single `rmid : GName`:
    1st slot: persistent agreement `rmid ↦ (rcid, a_rc, cid_f, cid_v, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_rc, γt_orig, q_rc)`;
    2nd slot: fractional `DFracAgree` on current logical value `hv_cur`. -/
abbrev RefMutStateF : _root_.Iris.COFE.OFunctorPre :=
  _root_.Iris.constOF
    (Prod (Option (_root_.Iris.Agree (_root_.Iris.DiscreteO RefMutRegVal)))
          (Option (_root_.Iris.DFracAgree.DFracAgreeR (_root_.Iris.DiscreteO LLBCSharp.DataVal))))

class RefMutGpreS (GF : BundledGFunctors) where
  refCellReaderElem : _root_.Iris.GhostMapG GF _root_.Iris.GName (_root_.Iris.Qp × LLBC.Val) NatMapF
  refCellParkElem   : _root_.Iris.ElemG GF RefCellParkF
  refCell3StateElem : _root_.Iris.ElemG GF RefCell3StateF
  refMutStateElem   : _root_.Iris.ElemG GF RefMutStateF

attribute [reducible, instance] RefMutGpreS.refCellReaderElem
attribute [reducible, instance] RefMutGpreS.refCellParkElem
attribute [reducible, instance] RefMutGpreS.refCell3StateElem
attribute [reducible, instance] RefMutGpreS.refMutStateElem

/-- Canonical `BundledGFunctors` extending `LLBCS` (`0..12`) at indices `13..16`. -/
def RefMutS : BundledGFunctors :=
  extendLLBCS [⟨RefCellReaderF⟩, ⟨RefCellParkF⟩, ⟨RefCell3StateF⟩, ⟨RefMutStateF⟩]

instance instRefMutGpreS_RefMutS : RefMutGpreS RefMutS where
  refCellReaderElem := ⟨⟨13, rfl⟩⟩
  refCellParkElem   := ⟨14, rfl⟩
  refCell3StateElem := ⟨15, rfl⟩
  refMutStateElem   := ⟨16, rfl⟩

instance instLLBCBaseGpreS_RefMutS : LLBC.Iris.LLBCBaseGpreS .hasLC RefMutS :=
  instLLBCBaseGpreS_extendLLBCS _

section GhostLemmas

variable {GF : BundledGFunctors} [R : RefMutGpreS GF]

/-! ### `RefCellPark` Ghost Lemmas -/

def refCellPark (γ_pk : _root_.Iris.GName) (q_f q_p : _root_.Iris.Qp) : IProp GF :=
  _root_.Iris.iOwn (E := R.refCellParkElem) γ_pk
    (some (q_f, _root_.Iris.toAgree (_root_.Iris.DiscreteO.mk q_p)) : RefCellParkF.ap (IProp GF))

instance instTimelessRefCellPark (γ_pk : _root_.Iris.GName) (q_f q_p : _root_.Iris.Qp) :
    BI.Timeless (PROP := IProp GF) (refCellPark γ_pk q_f q_p) := by
  unfold refCellPark; infer_instance

theorem refCellPark_alloc :
    ⊢@{IProp GF} |==> ∃ γ_pk : _root_.Iris.GName, refCellPark γ_pk 1 1 := by
  let a : RefCellParkF.ap (IProp GF) :=
    some ((1 : _root_.Iris.Qp), _root_.Iris.toAgree (_root_.Iris.DiscreteO.mk (1 : _root_.Iris.Qp)))
  have hv : ✓ a :=
    ⟨show (1 : _root_.Iris.Qp).val ≤ 1 from by decide, _root_.Iris.Agree.toAgree_valid⟩
  imod (_root_.Iris.iOwn_alloc (E := R.refCellParkElem) a hv) with ⟨%γ_pk, Hown⟩
  imodintro
  iexists γ_pk
  unfold refCellPark
  iexact Hown

theorem refCellPark_valid {γ_pk : _root_.Iris.GName} {q_f1 q_f2 q_p1 q_p2 : _root_.Iris.Qp} :
    ⊢@{IProp GF} refCellPark γ_pk q_f1 q_p1 -∗ refCellPark γ_pk q_f2 q_p2 -∗
      ⌜(q_f1 + q_f2).val ≤ 1 ∧ q_p1 = q_p2⌝ := by
  unfold refCellPark
  iintro H1 H2
  ihave %hv := (_root_.Iris.iOwn_cmraValid_op (E := R.refCellParkElem) (γ := γ_pk)) $$ [$H1 $H2]
  ipureintro
  exact ⟨hv.1, _root_.Iris.DiscreteO.eqv_inj
    (_root_.Iris.Agree.toAgree_inj (_root_.Iris.Agree.op_inv hv.2))⟩

theorem refCellPark_agree {γ_pk : _root_.Iris.GName} {q_f1 q_f2 q_p1 q_p2 : _root_.Iris.Qp} :
    ⊢@{IProp GF} refCellPark γ_pk q_f1 q_p1 -∗ refCellPark γ_pk q_f2 q_p2 -∗
      ⌜(q_f1 + q_f2).val ≤ 1 ∧ q_p1 = q_p2⌝ ∗
        refCellPark γ_pk q_f1 q_p1 ∗ refCellPark γ_pk q_f2 q_p2 := by
  unfold refCellPark
  iintro H1 H2
  icombine H1 H2 as H12
  ihave %hv := (_root_.Iris.iOwn_cmraValid (E := R.refCellParkElem) (γ := γ_pk)) $$ H12
  have hle : (q_f1 + q_f2).val ≤ 1 := hv.1
  have hqp : q_p1 = q_p2 :=
    _root_.Iris.DiscreteO.eqv_inj (_root_.Iris.Agree.toAgree_inj (_root_.Iris.Agree.op_inv hv.2))
  subst hqp
  have hop :
      _root_.Iris.iOwn (E := R.refCellParkElem) γ_pk
        ((some (q_f1, _root_.Iris.toAgree (_root_.Iris.DiscreteO.mk q_p1)) : RefCellParkF.ap (IProp GF)) •
         some (q_f2, _root_.Iris.toAgree (_root_.Iris.DiscreteO.mk q_p1))) ⊢@{IProp GF}
      _root_.Iris.iOwn (E := R.refCellParkElem) γ_pk
        (some (q_f1, _root_.Iris.toAgree (_root_.Iris.DiscreteO.mk q_p1))) ∗
      _root_.Iris.iOwn (E := R.refCellParkElem) γ_pk
        (some (q_f2, _root_.Iris.toAgree (_root_.Iris.DiscreteO.mk q_p1))) :=
    _root_.Iris.iOwn_op.mp
  have hsome_op :
      (some ((q_f1, _root_.Iris.toAgree (_root_.Iris.DiscreteO.mk q_p1)) •
             (q_f2, _root_.Iris.toAgree (_root_.Iris.DiscreteO.mk q_p1))) : RefCellParkF.ap (IProp GF)) =
      some (q_f1, _root_.Iris.toAgree (_root_.Iris.DiscreteO.mk q_p1)) •
      some (q_f2, _root_.Iris.toAgree (_root_.Iris.DiscreteO.mk q_p1)) := rfl
  irevert H12; rw [hsome_op]; iintro H12
  icases hop $$ H12 with ⟨H1, H2⟩
  isplitl []; · ipureintro; exact ⟨hle, rfl⟩
  · iframe H1 H2

theorem refCellPark_one_l {γ_pk : _root_.Iris.GName} {q_f q_p1 q_p2 : _root_.Iris.Qp} :
    ⊢@{IProp GF} refCellPark γ_pk 1 q_p1 -∗ refCellPark γ_pk q_f q_p2 -∗ False := by
  iintro H1 H2
  icases refCellPark_valid $$ H1 H2 with ⟨%hle, -⟩
  exact absurd hle (by have := q_f.2; have : (1 : _root_.Iris.Qp).val = 1 := rfl; grind)

theorem refCellPark_combine {γ_pk : _root_.Iris.GName} {q_f1 q_f2 q_p : _root_.Iris.Qp} :
    refCellPark (GF := GF) γ_pk q_f1 q_p ∗ refCellPark γ_pk q_f2 q_p ⊢
      refCellPark γ_pk (q_f1 + q_f2) q_p := by
  unfold refCellPark
  have heq :
      (some (q_f1 + q_f2, _root_.Iris.toAgree (_root_.Iris.DiscreteO.mk q_p)) : RefCellParkF.ap (IProp GF)) =
      (some (q_f1, _root_.Iris.toAgree (_root_.Iris.DiscreteO.mk q_p)) : RefCellParkF.ap (IProp GF)) •
      (some (q_f2, _root_.Iris.toAgree (_root_.Iris.DiscreteO.mk q_p)) : RefCellParkF.ap (IProp GF)) :=
    congrArg some (Prod.ext rfl _root_.Iris.Agree.idemp.symm)
  rw [heq]
  exact _root_.Iris.iOwn_op.mpr

theorem refCellPark_update {γ_pk : _root_.Iris.GName} {q_old q_new : _root_.Iris.Qp} :
    ⊢@{IProp GF} refCellPark γ_pk 1 q_old ==∗
      refCellPark γ_pk (1 : _root_.Iris.Qp).half q_new ∗
      refCellPark γ_pk (1 : _root_.Iris.Qp).half q_new := by
  unfold refCellPark
  iintro Hpark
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
        RefCellParkF.ap (IProp GF)) ~~>
      (some ((1 : _root_.Iris.Qp), _root_.Iris.toAgree (_root_.Iris.DiscreteO.mk q_new)) :
        RefCellParkF.ap (IProp GF)) :=
    _root_.Iris.Update.option _ _ hupd_inner
  have heq :
      (some ((1 : _root_.Iris.Qp), _root_.Iris.toAgree (_root_.Iris.DiscreteO.mk q_new)) :
        RefCellParkF.ap (IProp GF)) =
      (some ((1 : _root_.Iris.Qp).half, _root_.Iris.toAgree (_root_.Iris.DiscreteO.mk q_new)) :
        RefCellParkF.ap (IProp GF)) •
      (some ((1 : _root_.Iris.Qp).half, _root_.Iris.toAgree (_root_.Iris.DiscreteO.mk q_new)) :
        RefCellParkF.ap (IProp GF)) :=
    congrArg some (Prod.ext (_root_.Iris.Qp.half_add_half 1).symm _root_.Iris.Agree.idemp.symm)
  rw [heq] at hupd
  imod (_root_.Iris.iOwn_update (E := R.refCellParkElem) hupd) $$ Hpark with Hpark'
  imodintro
  icases (_root_.Iris.iOwn_op (E := R.refCellParkElem)).mp $$ Hpark' with ⟨H1, H2⟩
  iframe H1 H2

/-! ### `RefCell3State` Ghost Lemmas (`refCellRdReg`, `refCell3Model`) -/

def refCellRdReg (rcid γ_rd : _root_.Iris.GName) : IProp GF :=
  _root_.Iris.iOwn (E := R.refCell3StateElem) rcid
    ((some (_root_.Iris.toAgree (_root_.Iris.DiscreteO.mk γ_rd)), none) : RefCell3StateF.ap (IProp GF))

def refCell3Model (rcid : _root_.Iris.GName) (q : _root_.Iris.Qp) (dv : LLBCSharp.DataVal × Int) :
    IProp GF :=
  _root_.Iris.iOwn (E := R.refCell3StateElem) rcid
    ((none, some (_root_.Iris.DFracAgree.Frac.mk (A := _root_.Iris.DiscreteO (LLBCSharp.DataVal × Int)) q ⟨dv⟩)) :
      RefCell3StateF.ap (IProp GF))

instance instTimelessRefCellRdReg (rcid γ_rd : _root_.Iris.GName) :
    BI.Timeless (PROP := IProp GF) (refCellRdReg rcid γ_rd) := by
  unfold refCellRdReg; infer_instance

instance instPersistentRefCellRdReg (rcid γ_rd : _root_.Iris.GName) :
    BI.Persistent (PROP := IProp GF) (refCellRdReg rcid γ_rd) := by
  unfold refCellRdReg; infer_instance

instance instTimelessRefCell3Model (rcid : _root_.Iris.GName) (q : _root_.Iris.Qp)
    (dv : LLBCSharp.DataVal × Int) :
    BI.Timeless (PROP := IProp GF) (refCell3Model rcid q dv) := by
  unfold refCell3Model; infer_instance

instance instFractionalRefCell3Model (rcid : _root_.Iris.GName) (dv : LLBCSharp.DataVal × Int) :
    Fractional (PROP := IProp GF) (fun q => refCell3Model rcid q dv) where
  fractional p q := by
    unfold refCell3Model
    have heq :
        ((none, some (_root_.Iris.DFracAgree.Frac.mk
            (A := _root_.Iris.DiscreteO (LLBCSharp.DataVal × Int)) (p + q) ⟨dv⟩)) :
          RefCell3StateF.ap (IProp GF)) =
        ((none, some (_root_.Iris.DFracAgree.Frac.mk
            (A := _root_.Iris.DiscreteO (LLBCSharp.DataVal × Int)) p ⟨dv⟩)) :
          RefCell3StateF.ap (IProp GF)) •
        ((none, some (_root_.Iris.DFracAgree.Frac.mk
            (A := _root_.Iris.DiscreteO (LLBCSharp.DataVal × Int)) q ⟨dv⟩)) :
          RefCell3StateF.ap (IProp GF)) := by
      refine Prod.ext rfl (congrArg some ?_)
      exact _root_.Iris.DFracAgree.Frac.mk_op
    rw [heq]
    exact _root_.Iris.iOwn_op

instance instAsFractionalRefCell3Model (rcid : _root_.Iris.GName) (q : _root_.Iris.Qp)
    (dv : LLBCSharp.DataVal × Int) :
    AsFractional (PROP := IProp GF) (refCell3Model rcid q dv) ioΦ
      (fun p => refCell3Model rcid p dv) ioq q :=
  fractional_as_fractional (Φ := fun p => refCell3Model rcid p dv) q

theorem refCell3State_alloc (γ_rd : _root_.Iris.GName) (dv : LLBCSharp.DataVal × Int) :
    ⊢@{IProp GF} |==> ∃ rcid : _root_.Iris.GName,
      refCellRdReg rcid γ_rd ∗
      refCell3Model rcid (1 : _root_.Iris.Qp).half dv ∗
      refCell3Model rcid (1 : _root_.Iris.Qp).half dv := by
  let a_rd : RefCell3StateF.ap (IProp GF) :=
    (some (_root_.Iris.toAgree (_root_.Iris.DiscreteO.mk γ_rd)), none)
  let a_m : _root_.Iris.DFracAgree.DFracAgreeR (_root_.Iris.DiscreteO (LLBCSharp.DataVal × Int)) :=
    _root_.Iris.DFracAgree.Frac.mk (1 : _root_.Iris.Qp).half ⟨dv⟩
  let a_1 : RefCell3StateF.ap (IProp GF) := (none, some a_m)
  have hv : ✓ (a_rd • (a_1 • a_1)) := by
    refine ⟨_root_.Iris.Agree.toAgree_valid, ?_⟩
    show ✓ (a_m • a_m)
    rw [← _root_.Iris.DFracAgree.Frac.mk_op, _root_.Iris.Qp.half_add_half]
    exact ⟨_root_.Iris.DFrac.valid_own_one, _root_.Iris.Agree.toAgree_valid⟩
  imod (_root_.Iris.iOwn_alloc (E := R.refCell3StateElem) (a_rd • (a_1 • a_1)) hv) with
    ⟨%rcid, Hown⟩
  imodintro
  iexists rcid
  icases (_root_.Iris.iOwn_op (E := R.refCell3StateElem)).mp $$ Hown with ⟨Hrd, Hms⟩
  icases (_root_.Iris.iOwn_op (E := R.refCell3StateElem)).mp $$ Hms with ⟨H1, H2⟩
  unfold refCellRdReg refCell3Model
  iframe Hrd H1 H2

theorem refCellRdReg_agree {rcid γ₁ γ₂ : _root_.Iris.GName} :
    ⊢@{IProp GF} refCellRdReg rcid γ₁ -∗ refCellRdReg rcid γ₂ -∗ ⌜γ₁ = γ₂⌝ := by
  unfold refCellRdReg
  iintro H1 H2
  ihave %hv := (_root_.Iris.iOwn_cmraValid_op (E := R.refCell3StateElem) (γ := rcid)) $$ [$H1 $H2]
  ipureintro
  exact _root_.Iris.DiscreteO.eqv_inj (_root_.Iris.Agree.toAgree_inj (_root_.Iris.Agree.op_inv hv.1))

theorem refCell3Model_valid {rcid : _root_.Iris.GName} {q₁ q₂ : _root_.Iris.Qp}
    {dv₁ dv₂ : LLBCSharp.DataVal × Int} :
    ⊢@{IProp GF} refCell3Model rcid q₁ dv₁ -∗ refCell3Model rcid q₂ dv₂ -∗
      ⌜(q₁ + q₂).val ≤ 1 ∧ dv₁ = dv₂⌝ := by
  unfold refCell3Model
  iintro H1 H2
  ihave %hv := (_root_.Iris.iOwn_cmraValid_op (E := R.refCell3StateElem) (γ := rcid)) $$ [$H1 $H2]
  ipureintro
  obtain ⟨hle, heq⟩ := (_root_.Iris.DFracAgree.Frac.op_valid).mp hv.2
  exact ⟨hle, congrArg _root_.Iris.DiscreteO.car heq⟩

theorem refCell3Model_agree {rcid : _root_.Iris.GName} {q₁ q₂ : _root_.Iris.Qp}
    {dv₁ dv₂ : LLBCSharp.DataVal × Int} :
    ⊢@{IProp GF} refCell3Model rcid q₁ dv₁ -∗ refCell3Model rcid q₂ dv₂ -∗ ⌜dv₁ = dv₂⌝ := by
  iintro H1 H2
  icases refCell3Model_valid $$ H1 H2 with ⟨-, $⟩

theorem refCell3Model_update {rcid : _root_.Iris.GName} {q₁ q₂ : _root_.Iris.Qp}
    (hq : q₁ + q₂ = 1) {dv₁ dv₂ : LLBCSharp.DataVal × Int} (dv' : LLBCSharp.DataVal × Int) :
    ⊢@{IProp GF} refCell3Model rcid q₁ dv₁ -∗ refCell3Model rcid q₂ dv₂ ==∗
      refCell3Model rcid q₁ dv' ∗ refCell3Model rcid q₂ dv' := by
  unfold refCell3Model
  iintro H1 H2
  have hupd_frac := _root_.Iris.DFracAgree.Frac.update₂
    (A := _root_.Iris.DiscreteO (LLBCSharp.DataVal × Int)) (a₁ := ⟨dv₁⟩) (a₂ := ⟨dv₂⟩) (a' := ⟨dv'⟩) hq
  have hupd :
      (((none, some (_root_.Iris.DFracAgree.Frac.mk
          (A := _root_.Iris.DiscreteO (LLBCSharp.DataVal × Int)) q₁ ⟨dv₁⟩)) : RefCell3StateF.ap (IProp GF)) •
       (none, some (_root_.Iris.DFracAgree.Frac.mk
          (A := _root_.Iris.DiscreteO (LLBCSharp.DataVal × Int)) q₂ ⟨dv₂⟩))) ~~>
      (((none, some (_root_.Iris.DFracAgree.Frac.mk
          (A := _root_.Iris.DiscreteO (LLBCSharp.DataVal × Int)) q₁ ⟨dv'⟩)) : RefCell3StateF.ap (IProp GF)) •
       (none, some (_root_.Iris.DFracAgree.Frac.mk
          (A := _root_.Iris.DiscreteO (LLBCSharp.DataVal × Int)) q₂ ⟨dv'⟩))) :=
    _root_.Iris.Update.prod _ _root_.Iris.Update.id (_root_.Iris.Update.option _ _ hupd_frac)
  imod (_root_.Iris.iOwn_update_op (E := R.refCell3StateElem) hupd) $$ [H1 H2] with H'
  · iframe H1 H2
  imodintro
  icases (_root_.Iris.iOwn_op (E := R.refCell3StateElem)).mp $$ H' with ⟨H1', H2'⟩
  iframe H1' H2'

/-! ### `RefMutState` Ghost Lemmas (`refMutReg`, `refMutModel`) -/

def refMutReg (rmid : _root_.Iris.GName) (v : RefMutRegVal) : IProp GF :=
  _root_.Iris.iOwn (E := R.refMutStateElem) rmid
    ((some (_root_.Iris.toAgree (_root_.Iris.DiscreteO.mk v)), none) : RefMutStateF.ap (IProp GF))

def refMutModel (rmid : _root_.Iris.GName) (q : _root_.Iris.Qp) (dv : LLBCSharp.DataVal) :
    IProp GF :=
  _root_.Iris.iOwn (E := R.refMutStateElem) rmid
    ((none, some (_root_.Iris.DFracAgree.Frac.mk (A := _root_.Iris.DiscreteO LLBCSharp.DataVal) q ⟨dv⟩)) :
      RefMutStateF.ap (IProp GF))

instance instTimelessRefMutReg (rmid : _root_.Iris.GName) (v : RefMutRegVal) :
    BI.Timeless (PROP := IProp GF) (refMutReg rmid v) := by
  unfold refMutReg; infer_instance

instance instPersistentRefMutReg (rmid : _root_.Iris.GName) (v : RefMutRegVal) :
    BI.Persistent (PROP := IProp GF) (refMutReg rmid v) := by
  unfold refMutReg; infer_instance

instance instTimelessRefMutModel (rmid : _root_.Iris.GName) (q : _root_.Iris.Qp)
    (dv : LLBCSharp.DataVal) :
    BI.Timeless (PROP := IProp GF) (refMutModel rmid q dv) := by
  unfold refMutModel; infer_instance

instance instFractionalRefMutModel (rmid : _root_.Iris.GName) (dv : LLBCSharp.DataVal) :
    Fractional (PROP := IProp GF) (fun q => refMutModel rmid q dv) where
  fractional p q := by
    unfold refMutModel
    have heq :
        ((none, some (_root_.Iris.DFracAgree.Frac.mk
            (A := _root_.Iris.DiscreteO LLBCSharp.DataVal) (p + q) ⟨dv⟩)) :
          RefMutStateF.ap (IProp GF)) =
        ((none, some (_root_.Iris.DFracAgree.Frac.mk
            (A := _root_.Iris.DiscreteO LLBCSharp.DataVal) p ⟨dv⟩)) :
          RefMutStateF.ap (IProp GF)) •
        ((none, some (_root_.Iris.DFracAgree.Frac.mk
            (A := _root_.Iris.DiscreteO LLBCSharp.DataVal) q ⟨dv⟩)) :
          RefMutStateF.ap (IProp GF)) := by
      refine Prod.ext rfl (congrArg some ?_)
      exact _root_.Iris.DFracAgree.Frac.mk_op
    rw [heq]
    exact _root_.Iris.iOwn_op

instance instAsFractionalRefMutModel (rmid : _root_.Iris.GName) (q : _root_.Iris.Qp)
    (dv : LLBCSharp.DataVal) :
    AsFractional (PROP := IProp GF) (refMutModel rmid q dv) ioΦ
      (fun p => refMutModel rmid p dv) ioq q :=
  fractional_as_fractional (Φ := fun p => refMutModel rmid p dv) q

theorem refMutState_alloc (v : RefMutRegVal) (dv : LLBCSharp.DataVal) :
    ⊢@{IProp GF} |==> ∃ rmid : _root_.Iris.GName,
      refMutReg rmid v ∗
      refMutModel rmid (1 : _root_.Iris.Qp).half dv ∗
      refMutModel rmid (1 : _root_.Iris.Qp).half dv := by
  let a_reg : RefMutStateF.ap (IProp GF) :=
    (some (_root_.Iris.toAgree (_root_.Iris.DiscreteO.mk v)), none)
  let a_m : _root_.Iris.DFracAgree.DFracAgreeR (_root_.Iris.DiscreteO LLBCSharp.DataVal) :=
    _root_.Iris.DFracAgree.Frac.mk (1 : _root_.Iris.Qp).half ⟨dv⟩
  let a_1 : RefMutStateF.ap (IProp GF) := (none, some a_m)
  have hv : ✓ (a_reg • (a_1 • a_1)) := by
    refine ⟨_root_.Iris.Agree.toAgree_valid, ?_⟩
    show ✓ (a_m • a_m)
    rw [← _root_.Iris.DFracAgree.Frac.mk_op, _root_.Iris.Qp.half_add_half]
    exact ⟨_root_.Iris.DFrac.valid_own_one, _root_.Iris.Agree.toAgree_valid⟩
  imod (_root_.Iris.iOwn_alloc (E := R.refMutStateElem) (a_reg • (a_1 • a_1)) hv) with
    ⟨%rmid, Hown⟩
  imodintro
  iexists rmid
  icases (_root_.Iris.iOwn_op (E := R.refMutStateElem)).mp $$ Hown with ⟨Hreg, Hms⟩
  icases (_root_.Iris.iOwn_op (E := R.refMutStateElem)).mp $$ Hms with ⟨H1, H2⟩
  unfold refMutReg refMutModel
  iframe Hreg H1 H2

theorem refMutReg_agree {rmid : _root_.Iris.GName} {v₁ v₂ : RefMutRegVal} :
    ⊢@{IProp GF} refMutReg rmid v₁ -∗ refMutReg rmid v₂ -∗ ⌜v₁ = v₂⌝ := by
  unfold refMutReg
  iintro H1 H2
  ihave %hv := (_root_.Iris.iOwn_cmraValid_op (E := R.refMutStateElem) (γ := rmid)) $$ [$H1 $H2]
  ipureintro
  exact _root_.Iris.DiscreteO.eqv_inj (_root_.Iris.Agree.toAgree_inj (_root_.Iris.Agree.op_inv hv.1))

theorem refMutModel_valid {rmid : _root_.Iris.GName} {q₁ q₂ : _root_.Iris.Qp}
    {dv₁ dv₂ : LLBCSharp.DataVal} :
    ⊢@{IProp GF} refMutModel rmid q₁ dv₁ -∗ refMutModel rmid q₂ dv₂ -∗
      ⌜(q₁ + q₂).val ≤ 1 ∧ dv₁ = dv₂⌝ := by
  unfold refMutModel
  iintro H1 H2
  ihave %hv := (_root_.Iris.iOwn_cmraValid_op (E := R.refMutStateElem) (γ := rmid)) $$ [$H1 $H2]
  ipureintro
  obtain ⟨hle, heq⟩ := (_root_.Iris.DFracAgree.Frac.op_valid).mp hv.2
  exact ⟨hle, congrArg _root_.Iris.DiscreteO.car heq⟩

theorem refMutModel_agree {rmid : _root_.Iris.GName} {q₁ q₂ : _root_.Iris.Qp}
    {dv₁ dv₂ : LLBCSharp.DataVal} :
    ⊢@{IProp GF} refMutModel rmid q₁ dv₁ -∗ refMutModel rmid q₂ dv₂ -∗ ⌜dv₁ = dv₂⌝ := by
  iintro H1 H2
  icases refMutModel_valid $$ H1 H2 with ⟨-, $⟩

theorem refMutModel_update {rmid : _root_.Iris.GName} {q₁ q₂ : _root_.Iris.Qp}
    (hq : q₁ + q₂ = 1) {dv₁ dv₂ : LLBCSharp.DataVal} (dv' : LLBCSharp.DataVal) :
    ⊢@{IProp GF} refMutModel rmid q₁ dv₁ -∗ refMutModel rmid q₂ dv₂ ==∗
      refMutModel rmid q₁ dv' ∗ refMutModel rmid q₂ dv' := by
  unfold refMutModel
  iintro H1 H2
  have hupd_frac := _root_.Iris.DFracAgree.Frac.update₂
    (A := _root_.Iris.DiscreteO LLBCSharp.DataVal) (a₁ := ⟨dv₁⟩) (a₂ := ⟨dv₂⟩) (a' := ⟨dv'⟩) hq
  have hupd :
      (((none, some (_root_.Iris.DFracAgree.Frac.mk
          (A := _root_.Iris.DiscreteO LLBCSharp.DataVal) q₁ ⟨dv₁⟩)) : RefMutStateF.ap (IProp GF)) •
       (none, some (_root_.Iris.DFracAgree.Frac.mk
          (A := _root_.Iris.DiscreteO LLBCSharp.DataVal) q₂ ⟨dv₂⟩))) ~~>
      (((none, some (_root_.Iris.DFracAgree.Frac.mk
          (A := _root_.Iris.DiscreteO LLBCSharp.DataVal) q₁ ⟨dv'⟩)) : RefMutStateF.ap (IProp GF)) •
       (none, some (_root_.Iris.DFracAgree.Frac.mk
          (A := _root_.Iris.DiscreteO LLBCSharp.DataVal) q₂ ⟨dv'⟩))) :=
    _root_.Iris.Update.prod _ _root_.Iris.Update.id (_root_.Iris.Update.option _ _ hupd_frac)
  imod (_root_.Iris.iOwn_update_op (E := R.refMutStateElem) hupd) $$ [H1 H2] with H'
  · iframe H1 H2
  imodintro
  icases (_root_.Iris.iOwn_op (E := R.refMutStateElem)).mp $$ H' with ⟨H1', H2'⟩
  iframe H1' H2'

end GhostLemmas

end AdtSpecAndGhost


/-! ## Section 2: 3-State `RefCell<T>` & `RefMut<'a, T>` Semantic ADT Entries -/

section OpenAdtEntries

/-- Base-GS `UnsafeCell` inner permission: `pcellFrag pcid (some vs_p) ∗ I_T.own γt v vs_p`. -/
def cellInnerPerm {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    (I_T : LLBC.Iris.SemTyInterp hlc GF) (γt : LLBC.ThreadId)
    (pcid : LLBC.CellId) (v : LLBC.Val) : IProp GF := iprop%
  ∃ vs_p, LLBC.Iris.pcellFrag pcid (some vs_p) ∗ I_T.own γt v vs_p

/-- Singleton `NatMapF` storing active/leaked guard `rmid ↦ (1, .lit (.int 0))`. -/
def singletonRdMap (rmid : _root_.Iris.GName) : NatMapF (_root_.Iris.Qp × LLBC.Val) :=
  _root_.Iris.Std.PartialMap.insert
    (_root_.Iris.Std.PartialMap.empty : NatMapF (_root_.Iris.Qp × LLBC.Val))
    rmid ((1 : _root_.Iris.Qp), LLBC.Val.lit (.int 0))

theorem singletonRdMap_get?_eq_some {rmid k : _root_.Iris.GName} {v : _root_.Iris.Qp × LLBC.Val}
    (h : _root_.Iris.Std.PartialMap.get? (M := NatMapF) (singletonRdMap rmid) k = some v) :
    k = rmid ∧ v = (1, .lit (.int 0)) := by
  dsimp only [singletonRdMap] at h
  by_cases hk : k = rmid
  · subst hk
    rw [_root_.Iris.Std.LawfulPartialMap.get?_insert_eq (M := NatMapF) rfl] at h
    injection h with hv
    exact ⟨rfl, hv.symm⟩
  · rw [_root_.Iris.Std.LawfulPartialMap.get?_insert_ne (M := NatMapF) (Ne.symm hk)] at h
    rw [show (_root_.Iris.Std.PartialMap.empty : NatMapF (_root_.Iris.Qp × LLBC.Val)) = ∅ from rfl,
      _root_.Iris.Std.LawfulPartialMap.get?_empty (M := NatMapF)] at h
    cases h

theorem libSyncN_tag_sub_syncN (tag : Nat) (id : Nat) :
    (↑((LLBC.Iris.libSyncN .@ tag) .@ id) : CoPset) ⊆ (↑LLBC.Iris.syncN : CoPset) :=
  CoPset.subseteq_trans (_root_.nclose_subseteq _ _)
    (CoPset.subseteq_trans (_root_.nclose_subseteq _ _) LLBC.Iris.libSyncN_sub_syncN)

theorem pcellN_cid_sub_diff_libSyncN (cid : LLBC.CellId) (tag id : Nat) {E : CoPset}
    (hsub : (↑LLBC.Iris.syncN : CoPset) ⊆ E) :
    (↑(LLBC.Iris.pcellN .@ cid) : CoPset) ⊆ E \ ↑((LLBC.Iris.libSyncN .@ tag) .@ id) := by
  intro x hx
  refine _root_.Iris.Std.LawfulSet.mem_diff.mpr ⟨hsub x (LLBC.Iris.pcellN_cid_sub_syncN cid x hx), ?_⟩
  intro hbad
  have h1 : x ∈ (↑LLBC.Iris.pcellN : CoPset) := _root_.nclose_subseteq _ _ x hx
  have h2 : x ∈ (↑LLBC.Iris.libSyncN : CoPset) :=
    _root_.nclose_subseteq _ _ x (_root_.nclose_subseteq _ _ x hbad)
  exact LLBC.Iris.pcellN_disj_libSyncN x ⟨h1, h2⟩

theorem libSyncN_tag_disj (t₁ t₂ : Nat) (id₁ id₂ : Nat) (hne : t₁ ≠ t₂) :
    (↑((LLBC.Iris.libSyncN .@ t₁) .@ id₁) : CoPset) ##
      (↑((LLBC.Iris.libSyncN .@ t₂) .@ id₂) : CoPset) := by
  have hns : (↑(LLBC.Iris.libSyncN .@ t₁) : CoPset) ## (↑(LLBC.Iris.libSyncN .@ t₂) : CoPset) :=
    _root_.ndot_ne_disjoint LLBC.Iris.libSyncN hne
  intro x ⟨hx1, hx2⟩
  exact hns x ⟨_root_.nclose_subseteq _ _ x hx1, _root_.nclose_subseteq _ _ x hx2⟩

/-- 3-state `CancelableInvariant` body for `&RefCell<T>` (`libSyncN .@ 0 .@ rcid`):
    1. **Unborrowed** (`flag = 0`): holds `cellInnerPerm`, `refCell3Model (1/2) (hv, 0)`,
       `γ_rd ↪●MAP ∅`, full `refCellPark γ_pk 1 q_idle`.
    2. **MutBorrowed** (`flag = -1`): holds `refCell3Model (1/2) (hv_orig, -1)`,
       `γ_rd ↪●MAP singletonRdMap rmid`, half `refCellPark γ_pk 1.half q_m`,
       and parked `cinv.own γ_sh_f q_m ∗ cinv.own γ_rc q_m`.
    3. **LeakedMut** (`flag = -1`, after `SemAdtEntry.hForget`): holds `cellInnerPerm`,
       `refCell3Model (1/2) (hv_cur, -1)`, `γ_rd ↪●MAP singletonRdMap rmid`,
       `refMutModel rmid (1/2) hv_cur`, full `refCellPark γ_pk 1 q_idle`,
       and **zero** withheld `cinv.own` fractions. -/
def P_refcell3 {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [RefMutGpreS GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF) (γt : LLBC.ThreadId)
    (rcid γ_rd γ_pk γ_sh_f γ_rc : _root_.Iris.GName) (cid_f cid_v : LLBC.CellId) :
    IProp GF := iprop%
  (∃ (v : LLBC.Val) (hv : LLBCSharp.DataVal) (q_idle : _root_.Iris.Qp),
      ⌜LLBC.OwnPlainValTyLLBC τ v hv⌝ ∗
      LLBC.Iris.pcellFrag cid_f (some [.lit (.int 0)]) ∗
      cellInnerPerm I_T γt cid_v v ∗
      refCell3Model rcid (1 : _root_.Iris.Qp).half (hv, 0) ∗
      (γ_rd ↪●MAP (_root_.Iris.Std.PartialMap.empty : NatMapF (_root_.Iris.Qp × LLBC.Val))) ∗
      refCellPark γ_pk 1 q_idle) ∨
  (∃ (hv_orig : LLBCSharp.DataVal) (rmid : _root_.Iris.GName) (q_m : _root_.Iris.Qp),
      LLBC.Iris.pcellFrag cid_f (some [.lit (.int (-1))]) ∗
      refCell3Model rcid (1 : _root_.Iris.Qp).half (hv_orig, -1) ∗
      (γ_rd ↪●MAP singletonRdMap rmid) ∗
      refCellPark γ_pk (1 : _root_.Iris.Qp).half q_m ∗
      _root_.Iris.CancelableInvariant.own γ_sh_f q_m ∗
      _root_.Iris.CancelableInvariant.own γ_rc q_m) ∨
  (∃ (v : LLBC.Val) (hv_cur : LLBCSharp.DataVal) (rmid : _root_.Iris.GName) (q_idle : _root_.Iris.Qp),
      ⌜LLBC.OwnPlainValTyLLBC τ v hv_cur⌝ ∗
      LLBC.Iris.pcellFrag cid_f (some [.lit (.int (-1))]) ∗
      cellInnerPerm I_T γt cid_v v ∗
      refCell3Model rcid (1 : _root_.Iris.Qp).half (hv_cur, -1) ∗
      (γ_rd ↪●MAP singletonRdMap rmid) ∗
      refMutModel rmid (1 : _root_.Iris.Qp).half hv_cur ∗
      refCellPark γ_pk 1 q_idle)

/-- `RefCell` active-guard map ghost token for `refCell3AdtOwn`: `∅` when unborrowed (`none`),
    `{[rmid] := (1, 0)} ∗ refMutModel rmid (1/2) hv` when leaked (`some rmid`). -/
def refCell3RdToken {GF : BundledGFunctors} [RefMutGpreS GF]
    (γ_rd : _root_.Iris.GName) (hv : LLBCSharp.DataVal) : Option _root_.Iris.GName → IProp GF
  | none => (γ_rd ↪●MAP (_root_.Iris.Std.PartialMap.empty : NatMapF (_root_.Iris.Qp × LLBC.Val)))
  | some rmid =>
    iprop((γ_rd ↪●MAP singletonRdMap rmid) ∗ refMutModel rmid (1 : _root_.Iris.Qp).half hv)

instance instTimelessRefCell3RdToken {GF : BundledGFunctors} [RefMutGpreS GF]
    (γ_rd : _root_.Iris.GName) (hv : LLBCSharp.DataVal) (optRmid : Option _root_.Iris.GName) :
    BI.Timeless (PROP := IProp GF) (refCell3RdToken γ_rd hv optRmid) := by
  cases optRmid <;> unfold refCell3RdToken <;> infer_instance

/-- Semantic owned `RefCell<T>` invariant (handles both `Unborrowed` `flag = 0` and
    `LeakedMut` `flag = -1`, unconditionally `Timeless` for all `T`). -/
def refCell3AdtOwn {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [RefMutGpreS GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF)
    (γt : LLBC.ThreadId) (mv ownAux : LLBC.ModelVal) (vs : PL.PLVal) : IProp GF := iprop%
  ∃ (rcid γ_rd γ_pk : _root_.Iris.GName) (cid_f cid_v : LLBC.CellId)
    (v : LLBC.Val) (hv : LLBCSharp.DataVal) (flag : Int) (optRmid : Option _root_.Iris.GName)
    (vs_f vs_v : PL.PLVal),
    ⌜mv = .nat rcid ∧
      ownAux = .prod (.nat cid_f) (.prod (.nat cid_v) (.prod (.nat γ_rd) (.nat γ_pk))) ∧
      vs = vs_f ++ vs_v ∧ vs_f = [.lit (.int flag)] ∧ vs_v.length = τ.sizeof ∧
      LLBC.OwnPlainValTyLLBC τ v hv ∧ (τ.isSend = Bool.true → LLBC.Iris.IsSemSend τ I_T) ∧
      (match optRmid with | none => flag = 0 | some _ => flag = -1)⌝ ∗
    refCellRdReg rcid γ_rd ∗
    LLBC.Iris.pcellAuth cid_f (some vs_f) ∗
    (∃ q_if, LLBC.Iris.pcellPark cid_f 1 q_if) ∗
    LLBC.Iris.pcellFrag cid_f (some vs_f) ∗
    LLBC.Iris.pcellAuth cid_v (some vs_v) ∗
    (∃ q_iv, LLBC.Iris.pcellPark cid_v 1 q_iv) ∗
    cellInnerPerm I_T γt cid_v v ∗
    refCell3Model rcid (1 : _root_.Iris.Qp).half (hv, flag) ∗
    refCell3RdToken γ_rd hv optRmid ∗
    (∃ q_pk, refCellPark γ_pk 1 q_pk)

/-- Semantic shared `&RefCell<T>` invariant: delegates `a` and `a.shift 1` to `P_pcell`,
    and couples `(cid_f, cid_v)` inside `CancelableInvariant.cinv (libSyncN .@ 0 .@ rcid)`. -/
def refCell3AdtShr {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [RefMutGpreS GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF)
    (γt : LLBC.ThreadId) (q : _root_.Iris.Qp) (a : PL.Addr) (mv shrAux : LLBC.ModelVal) :
    IProp GF := iprop%
  ∃ (rcid γ_rd γ_pk γ_sh_f γ_sh_v γ_rc : _root_.Iris.GName) (cid_f cid_v : LLBC.CellId),
    ⌜mv = .nat rcid ∧
      shrAux = .prod (.nat cid_f) (.prod (.nat cid_v)
        (.prod (.nat γ_rd) (.prod (.nat γ_pk)
          (.prod (.nat γ_sh_f) (.prod (.nat γ_sh_v) (.nat γ_rc)))))) ∧
      (τ.isSend = Bool.true → LLBC.Iris.IsSemSend τ I_T)⌝ ∗
    refCellRdReg rcid γ_rd ∗
    _root_.Iris.CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_f) γ_sh_f
      (LLBC.Iris.P_pcell a .int cid_f γ_sh_f) ∗
    _root_.Iris.CancelableInvariant.own γ_sh_f q ∗
    _root_.Iris.CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_v) γ_sh_v
      (LLBC.Iris.P_pcell (a.shift 1) τ cid_v γ_sh_v) ∗
    _root_.Iris.CancelableInvariant.own γ_sh_v q ∗
    _root_.Iris.CancelableInvariant.cinv ((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ rcid) γ_rc
      (P_refcell3 τ I_T γt rcid γ_rd γ_pk γ_sh_f γ_rc cid_f cid_v) ∗
    _root_.Iris.CancelableInvariant.own γ_rc q

/-- Reusable 3-state `SemAdtEntry` for `RefCell<T>`. -/
def refCell3SemAdtEntry {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [RefMutGpreS GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF) :
    LLBC.Iris.SemAdtEntry hlc GF (refCellSpec τ) where
  adtOwn := refCell3AdtOwn τ I_T
  adtShr := refCell3AdtShr τ I_T
  timeless_own _ _ _ _ := by
    letI := I_T.timeless_own
    haveI : ∀ γt c v, BI.Timeless (PROP := IProp GF) (cellInnerPerm I_T γt c v) := fun γt c v => by
      unfold cellInnerPerm; infer_instance
    unfold refCell3AdtOwn
    repeat (refine @BI.exists_timeless _ _ _ _ ?_; intro _)
    repeat (refine @BI.sep_timeless _ _ _ _ ?_ ?_)
    all_goals infer_instance
  fractional_shr γt a mv shrAux := by
    refine ⟨fun p q => ⟨?_, ?_⟩⟩
    · unfold refCell3AdtShr
      iintro ⟨%rcid, %γ_rd, %γ_pk, %γ_sh_f, %γ_sh_v, %γ_rc, %cid_f, %cid_v,
        %hpure, #Hrd, #Hcf, Hof, #Hcv, Hov, #Hrc, Horc⟩
      icases (Fractional.fractional (Φ := fun r =>
          _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_f r) p q).mp $$ Hof with ⟨Hof1, Hof2⟩
      icases (Fractional.fractional (Φ := fun r =>
          _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_v r) p q).mp $$ Hov with ⟨Hov1, Hov2⟩
      icases (Fractional.fractional (Φ := fun r =>
          _root_.Iris.CancelableInvariant.own (GF := GF) γ_rc r) p q).mp $$ Horc with ⟨Horc1, Horc2⟩
      isplitl [Hof1 Hov1 Horc1]
      · iexists rcid, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_rc, cid_f, cid_v
        isplitl []; · ipureintro; exact hpure
        iframe Hrd Hcf Hof1 Hcv Hov1 Hrc Horc1
      · iexists rcid, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_rc, cid_f, cid_v
        isplitl []; · ipureintro; exact hpure
        iframe Hrd Hcf Hof2 Hcv Hov2 Hrc Horc2
    · unfold refCell3AdtShr
      iintro ⟨⟨%rcid1, %γ_rd1, %γ_pk1, %γ_sh_f1, %γ_sh_v1, %γ_rc1, %cid_f1, %cid_v1,
                ⟨%hmv1, %hshr1, %hsend1⟩, #Hrd1, #Hcf1, Hof1, #Hcv1, Hov1, #Hrc1, Horc1⟩,
              ⟨%rcid2, %γ_rd2, %γ_pk2, %γ_sh_f2, %γ_sh_v2, %γ_rc2, %cid_f2, %cid_v2,
                ⟨%hmv2, %hshr2, _⟩, _, _, Hof2, _, Hov2, _, Horc2⟩⟩
      rw [hmv1] at hmv2; injection hmv2 with hrcid; subst hrcid
      rw [hshr1] at hshr2
      injection hshr2 with hcf hrest; injection hcf with hcf; subst hcf
      injection hrest with hcv hrest; injection hcv with hcv; subst hcv
      injection hrest with hrd hrest; injection hrd with hrd; subst hrd
      injection hrest with hpk hrest; injection hpk with hpk; subst hpk
      injection hrest with hshf hrest; injection hshf with hshf; subst hshf
      injection hrest with hshv hrc; injection hshv with hshv; injection hrc with hrc
      subst hshv hrc
      icases (Fractional.fractional (Φ := fun r =>
          _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_f1 r) p q).mpr $$ [$Hof1 $Hof2] with Hof
      icases (Fractional.fractional (Φ := fun r =>
          _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_v1 r) p q).mpr $$ [$Hov1 $Hov2] with Hov
      icases (Fractional.fractional (Φ := fun r =>
          _root_.Iris.CancelableInvariant.own (GF := GF) γ_rc1 r) p q).mpr $$ [$Horc1 $Horc2] with Horc
      iexists rcid1, γ_rd1, γ_pk1, γ_sh_f1, γ_sh_v1, γ_rc1, cid_f1, cid_v1
      isplitl []; · ipureintro; exact ⟨hmv1, hshr1, hsend1⟩
      iframe Hrd1 Hcf1 Hof Hcv1 Hov Hrc1 Horc
  share {E γt a mv ownAux vs} hlen := by
    rw [refCellSpec_sizeof] at hlen
    unfold refCell3AdtOwn
    iintro ⟨Hsl, %rcid, %γ_rd, %γ_pk, %cid_f, %cid_v, %v, %hv, %flag, %optRmid, %vs_f, %vs_v,
      ⟨%hmv, %haux, %hvs_app, %hvsf, %hlen_v, %hplain, %hsend, %hflag⟩,
      #HrdReg, Haf, Hpkf, Hff, Hav, Hpkv, Hperm, Hmauth, Hrd, ⟨%q_pk, Hpk⟩⟩
    subst hvs_app hvsf
    icases (PL.Iris.pointsToSlice_append a (.own 1) [.lit (.int flag)] vs_v).mp $$ Hsl with ⟨Hslf, Hslv⟩
    imod (LLBC.Iris.pcell_share (E := E) (τ := .int)) $$ Hslf [] Haf Hpkf with
      ⟨%γ_sh_f, #Hcf, Hof⟩
    · ipureintro; rfl
    imod (LLBC.Iris.pcell_share (E := E) (τ := τ)) $$ Hslv [] Hav Hpkv with
      ⟨%γ_sh_v, #Hcv, Hov⟩
    · ipureintro; exact hlen_v
    imod _root_.Iris.CancelableInvariant.alloc_strong (fun _ => True) PredInfinite.true E
        ((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ rcid) with ⟨%γ_rc, _, Horc, Halloc_rc⟩
    cases optRmid with
    | none =>
      dsimp only at hflag
      subst hflag
      irevert Hrd; dsimp only [refCell3RdToken]; iintro Hrd
      imod Halloc_rc $$ %(P_refcell3 τ I_T γt rcid γ_rd γ_pk γ_sh_f γ_rc cid_f cid_v)
          [Hff Hperm Hmauth Hrd Hpk] with #Hrc
      · inext
        unfold P_refcell3
        ileft
        iexists v, hv, q_pk
        isplitl []; · ipureintro; exact hplain
        iframe Hff Hperm Hmauth Hrd Hpk
      imodintro
      iexists (.prod (.nat cid_f) (.prod (.nat cid_v)
        (.prod (.nat γ_rd) (.prod (.nat γ_pk)
          (.prod (.nat γ_sh_f) (.prod (.nat γ_sh_v) (.nat γ_rc)))))))
      unfold refCell3AdtShr
      iexists rcid, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_rc, cid_f, cid_v
      isplitl []; · ipureintro; exact ⟨hmv, rfl, hsend⟩
      iframe HrdReg Hcf Hof Hcv Hov Hrc Horc
    | some rmid =>
      dsimp only at hflag
      subst hflag
      irevert Hrd; dsimp only [refCell3RdToken]; iintro Hrd
      icases Hrd with ⟨Hrd_map, Hm_rm⟩
      imod Halloc_rc $$ %(P_refcell3 τ I_T γt rcid γ_rd γ_pk γ_sh_f γ_rc cid_f cid_v)
          [Hff Hperm Hmauth Hrd_map Hm_rm Hpk] with #Hrc
      · inext
        unfold P_refcell3
        iright; iright
        iexists v, hv, rmid, q_pk
        isplitl []; · ipureintro; exact hplain
        iframe Hff Hperm Hmauth Hrd_map Hm_rm Hpk
      imodintro
      iexists (.prod (.nat cid_f) (.prod (.nat cid_v)
        (.prod (.nat γ_rd) (.prod (.nat γ_pk)
          (.prod (.nat γ_sh_f) (.prod (.nat γ_sh_v) (.nat γ_rc)))))))
      unfold refCell3AdtShr
      iexists rcid, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_rc, cid_f, cid_v
      isplitl []; · ipureintro; exact ⟨hmv, rfl, hsend⟩
      iframe HrdReg Hcf Hof Hcv Hov Hrc Horc
  unshare {E γt a mv shrAux} hsub := by
    letI := I_T.timeless_own
    unfold refCell3AdtShr
    iintro ⟨%rcid, %γ_rd, %γ_pk, %γ_sh_f, %γ_sh_v, %γ_rc, %cid_f, %cid_v,
      ⟨%hmv, %hshr, %hsend⟩, #HrdReg, #Hcf, Hof, #Hcv, Hov, #Hrc, Horc⟩
    have hsub_rc : ↑((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ rcid) ⊆ E :=
      CoPset.subseteq_trans (libSyncN_tag_sub_syncN 0 rcid) hsub
    imod (_root_.Iris.CancelableInvariant.cancel E hsub_rc) $$ Hrc Horc with Hlat
    irevert Hlat
    unfold P_refcell3
    iintro Hlat
    icases Hlat with (Hidle | Hmut | Hleaked)
    · haveI : BI.Timeless (PROP := IProp GF)
          (iprop(∃ (v : LLBC.Val) (hv : LLBCSharp.DataVal) (q_idle : _root_.Iris.Qp),
            ⌜LLBC.OwnPlainValTyLLBC τ v hv⌝ ∗
            LLBC.Iris.pcellFrag cid_f (some [.lit (.int 0)]) ∗
            cellInnerPerm I_T γt cid_v v ∗
            refCell3Model rcid (1 : _root_.Iris.Qp).half (hv, 0) ∗
            (γ_rd ↪●MAP (_root_.Iris.Std.PartialMap.empty : NatMapF (_root_.Iris.Qp × LLBC.Val))) ∗
            refCellPark γ_pk 1 q_idle)) := by
        unfold cellInnerPerm; infer_instance
      imod Hidle with ⟨%v, %hv, %q_idle, %hplain, Hff, Hperm, Hmauth, Hrd, Hpk⟩
      imod (LLBC.Iris.pcell_unshare hsub) $$ Hcf Hof with ⟨%vs_f, %hlen_f, Hslf, Haf, Hpkf⟩
      imod (LLBC.Iris.pcell_unshare hsub) $$ Hcv Hov with ⟨%vs_v, %hlen_v, Hslv, Hav, Hpkv⟩
      icases LLBC.Iris.pcellAuth_frag_agree $$ Haf Hff with %heq_f
      injection heq_f with hvsf_eq
      subst hvsf_eq
      imodintro
      iexists (.prod (.nat cid_f) (.prod (.nat cid_v) (.prod (.nat γ_rd) (.nat γ_pk)))),
        ([.lit (.int 0)] ++ vs_v)
      isplitl []
      · ipureintro; rw [refCellSpec_sizeof, List.length_append, hlen_v]; rfl
      isplitl [Hslf Hslv]
      · rw [(PL.Iris.pointsToSlice_append a (.own 1) [.lit (.int 0)] vs_v).to_eq]
        iframe Hslf Hslv
      unfold refCell3AdtOwn refCell3RdToken
      iexists rcid, γ_rd, γ_pk, cid_f, cid_v, v, hv, 0, none, [.lit (.int 0)], vs_v
      isplitl []
      · ipureintro; exact ⟨hmv, rfl, rfl, rfl, hlen_v, hplain, hsend, rfl⟩
      iframe HrdReg Haf Hpkf Hff Hav Hpkv Hperm Hmauth Hrd
      iexists q_idle; iexact Hpk
    · haveI : BI.Timeless (PROP := IProp GF)
          (iprop(∃ (hv_orig : LLBCSharp.DataVal) (rmid : _root_.Iris.GName) (q_m : _root_.Iris.Qp),
            LLBC.Iris.pcellFrag cid_f (some [.lit (.int (-1))]) ∗
            refCell3Model rcid (1 : _root_.Iris.Qp).half (hv_orig, -1) ∗
            (γ_rd ↪●MAP singletonRdMap rmid) ∗
            refCellPark γ_pk (1 : _root_.Iris.Qp).half q_m ∗
            _root_.Iris.CancelableInvariant.own γ_sh_f q_m ∗
            _root_.Iris.CancelableInvariant.own γ_rc q_m)) := by
        infer_instance
      imod Hmut with ⟨%hv_orig, %rmid, %q_m, -, -, -, -, Hof_bad, -⟩
      iexfalso
      iapply _root_.Iris.CancelableInvariant.own_one_l $$ Hof Hof_bad
    · haveI : BI.Timeless (PROP := IProp GF)
          (iprop(∃ (v : LLBC.Val) (hv_cur : LLBCSharp.DataVal) (rmid : _root_.Iris.GName) (q_idle : _root_.Iris.Qp),
            ⌜LLBC.OwnPlainValTyLLBC τ v hv_cur⌝ ∗
            LLBC.Iris.pcellFrag cid_f (some [.lit (.int (-1))]) ∗
            cellInnerPerm I_T γt cid_v v ∗
            refCell3Model rcid (1 : _root_.Iris.Qp).half (hv_cur, -1) ∗
            (γ_rd ↪●MAP singletonRdMap rmid) ∗
            refMutModel rmid (1 : _root_.Iris.Qp).half hv_cur ∗
            refCellPark γ_pk 1 q_idle)) := by
        unfold cellInnerPerm; infer_instance
      imod Hleaked with ⟨%v, %hv_cur, %rmid, %q_idle, %hplain, Hff, Hperm, Hmauth, Hrd_map, Hm_rm, Hpk⟩
      imod (LLBC.Iris.pcell_unshare hsub) $$ Hcf Hof with ⟨%vs_f, %hlen_f, Hslf, Haf, Hpkf⟩
      imod (LLBC.Iris.pcell_unshare hsub) $$ Hcv Hov with ⟨%vs_v, %hlen_v, Hslv, Hav, Hpkv⟩
      icases LLBC.Iris.pcellAuth_frag_agree $$ Haf Hff with %heq_f
      injection heq_f with hvsf_eq
      subst hvsf_eq
      imodintro
      iexists (.prod (.nat cid_f) (.prod (.nat cid_v) (.prod (.nat γ_rd) (.nat γ_pk)))),
        ([.lit (.int (-1))] ++ vs_v)
      isplitl []
      · ipureintro; rw [refCellSpec_sizeof, List.length_append, hlen_v]; rfl
      isplitl [Hslf Hslv]
      · rw [(PL.Iris.pointsToSlice_append a (.own 1) [.lit (.int (-1))] vs_v).to_eq]
        iframe Hslf Hslv
      unfold refCell3AdtOwn
      iexists rcid, γ_rd, γ_pk, cid_f, cid_v, v, hv_cur, (-1), some rmid, [.lit (.int (-1))], vs_v
      isplitl []; · ipureintro; exact ⟨hmv, rfl, rfl, rfl, hlen_v, hplain, hsend, rfl⟩
      dsimp only [refCell3RdToken]
      iframe HrdReg Haf Hpkf Hff Hav Hpkv Hperm Hmauth Hrd_map Hm_rm
      iexists q_idle; iexact Hpk
  hSend hsend_s mv aux vs γt γt' _ := by
    dsimp only [refCellSpec] at hsend_s
    unfold refCell3AdtOwn
    iintro ⟨%rcid, %γ_rd, %γ_pk, %cid_f, %cid_v, %v, %hv, %flag, %optRmid, %vs_f, %vs_v,
      ⟨%hmv, %haux, %hvs_app, %hvsf, %hlen_v, %hplain, %hsend_I, %hflag⟩,
      #HrdReg, Haf, Hpkf, Hff, Hav, Hpkv, Hperm, Hmauth, Hrd, Hpk⟩
    irevert Hperm
    unfold cellInnerPerm
    iintro ⟨%vs_p, Hfrag, Hown_T⟩
    have Hsend_T := hsend_I hsend_s hv v vs_p γt γt' hplain
    iexists rcid, γ_rd, γ_pk, cid_f, cid_v, v, hv, flag, optRmid, vs_f, vs_v
    isplitl []; · ipureintro; exact ⟨hmv, haux, hvs_app, hvsf, hlen_v, hplain, hsend_I, hflag⟩
    iframe HrdReg Haf Hpkf Hff Hav Hpkv Hmauth Hrd Hpk
    iexists vs_p
    iframe Hfrag
    iapply Hsend_T $$ Hown_T
  hSync hsync_s := by
    dsimp only [refCellSpec] at hsync_s
    cases hsync_s

/-- Semantic owned `RefMut<'ρ, τ>` invariant (100% `Timeless`, `!Send`, `!Sync`). Holds `(a_rc.shift 1) ↦slice vs_v ∗ I_T.own γt_orig v_v vs_v`
    plus checkout witnesses and `refCell3Model rcid (1/2) (hv_orig, -1)` +
    `refMutModel rmid (1/2) hv_cur` + `rmid ↪[γ_rd] (1/2, .lit (.int 0))`. -/
def refMutAdtOwn {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [RefMutGpreS GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF)
    (γt : LLBC.ThreadId) (mv ownAux : LLBC.ModelVal) (vs : PL.PLVal) : IProp GF := iprop%
  ∃ (rcid rmid : _root_.Iris.GName) (a_rc : PL.Addr) (cid_f cid_v : LLBC.CellId)
    (γ_rd γ_pk γ_sh_f γ_sh_v γ_rc : _root_.Iris.GName) (γt_orig : LLBC.ThreadId) (q_rc : _root_.Iris.Qp)
    (v_v : LLBC.Val) (hv_orig hv_cur : LLBCSharp.DataVal) (vs_v : PL.PLVal),
    ⌜mv = .prod (.nat rcid) (.nat rmid) ∧ ownAux = .unit ∧ vs = [.ptr a_rc] ∧
      γt = γt_orig ∧ LLBC.OwnPlainValTyLLBC τ v_v hv_cur ∧ vs_v.length = τ.sizeof⌝ ∗
    refMutReg rmid (rcid, a_rc, cid_f, cid_v, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_rc, γt_orig, q_rc) ∗
    refCellRdReg rcid γ_rd ∗
    ((a_rc.shift 1) ↦slice{.own 1} vs_v) ∗
    I_T.own γt_orig v_v vs_v ∗
    refCell3Model rcid (1 : _root_.Iris.Qp).half (hv_orig, -1) ∗
    refMutModel rmid (1 : _root_.Iris.Qp).half hv_cur ∗
    (γ_rd ↪◯MAP[rmid]{.own (1 : _root_.Iris.Qp).half} ((1 : _root_.Iris.Qp), LLBC.Val.lit (.int 0))) ∗
    LLBC.Iris.pcellFrag cid_v none ∗
    refCellPark γ_pk (1 : _root_.Iris.Qp).half q_rc.half ∗
    LLBC.Iris.pcellPark cid_v (1 : _root_.Iris.Qp).half q_rc.half ∗
    _root_.Iris.CancelableInvariant.own γ_sh_f q_rc.half ∗
    _root_.Iris.CancelableInvariant.own γ_sh_v q_rc.half ∗
    _root_.Iris.CancelableInvariant.own γ_rc q_rc.half

/-- Two-disjunct projector residual `adtProj 0` for `RefMut<'ρ, τ>`:
    - `Left` (`Dropped`, emitted by explicit `refmut_drop`): full `q_rc` fractions of `γ_sh_f`, `γ_sh_v`, `γ_rc`.
    - `Right` (`Forgotten`, emitted by `SemAdtEntry.hForget`): raw `Timeless` tokens from `refMutAdtOwn`
      to be checked back into `Hcv` + `Hrc` (`MutBorrowed → LeakedMut`) at `'ρ` collapse. -/
def refMutAdtProj {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [RefMutGpreS GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF)
    (idx : Nat) (γt : LLBC.ThreadId) (key : LLBC.ModelVal) (gb : LLBCSharp.DataVal) :
    IProp GF :=
  match idx, key with
  | 0, .prod (.nat rcid) (.nat rmid) =>
    iprop(⌜gb = .lit .unit⌝ ∗
      ((∃ (a_rc : PL.Addr) (cid_f cid_v : LLBC.CellId)
          (γ_rd γ_pk γ_sh_f γ_sh_v γ_rc : _root_.Iris.GName) (γt_orig : LLBC.ThreadId) (q_rc : _root_.Iris.Qp),
          ⌜γt = γt_orig⌝ ∗
          refMutReg rmid (rcid, a_rc, cid_f, cid_v, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_rc, γt_orig, q_rc) ∗
          _root_.Iris.CancelableInvariant.own γ_sh_f q_rc ∗
          _root_.Iris.CancelableInvariant.own γ_sh_v q_rc ∗
          _root_.Iris.CancelableInvariant.own γ_rc q_rc) ∨
       (∃ (a_rc : PL.Addr) (cid_f cid_v : LLBC.CellId)
          (γ_rd γ_pk γ_sh_f γ_sh_v γ_rc : _root_.Iris.GName) (γt_orig : LLBC.ThreadId) (q_rc : _root_.Iris.Qp)
          (v_v : LLBC.Val) (hv_orig hv_cur : LLBCSharp.DataVal) (vs_v : PL.PLVal),
          ⌜γt = γt_orig ∧ LLBC.OwnPlainValTyLLBC τ v_v hv_cur ∧ vs_v.length = τ.sizeof⌝ ∗
          refMutReg rmid (rcid, a_rc, cid_f, cid_v, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_rc, γt_orig, q_rc) ∗
          refCellRdReg rcid γ_rd ∗
          ((a_rc.shift 1) ↦slice{.own 1} vs_v) ∗
          I_T.own γt_orig v_v vs_v ∗
          refCell3Model rcid (1 : _root_.Iris.Qp).half (hv_orig, -1) ∗
          refMutModel rmid (1 : _root_.Iris.Qp).half hv_cur ∗
          (γ_rd ↪◯MAP[rmid]{.own (1 : _root_.Iris.Qp).half} ((1 : _root_.Iris.Qp), LLBC.Val.lit (.int 0))) ∗
          LLBC.Iris.pcellFrag cid_v none ∗
          refCellPark γ_pk (1 : _root_.Iris.Qp).half q_rc.half ∗
          LLBC.Iris.pcellPark cid_v (1 : _root_.Iris.Qp).half q_rc.half ∗
          _root_.Iris.CancelableInvariant.own γ_sh_f q_rc.half ∗
          _root_.Iris.CancelableInvariant.own γ_sh_v q_rc.half ∗
          _root_.Iris.CancelableInvariant.own γ_rc q_rc.half)))
  | _, _ => iprop(False)

@[simp]
theorem refMutAdtProj_zero {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [RefMutGpreS GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF)
    (γt : LLBC.ThreadId) (rcid rmid : _root_.Iris.GName) (gb : LLBCSharp.DataVal) :
    refMutAdtProj (GF := GF) τ I_T 0 γt (.prod (.nat rcid) (.nat rmid)) gb =
      iprop(⌜gb = .lit .unit⌝ ∗
        ((∃ (a_rc : PL.Addr) (cid_f cid_v : LLBC.CellId)
            (γ_rd γ_pk γ_sh_f γ_sh_v γ_rc : _root_.Iris.GName) (γt_orig : LLBC.ThreadId) (q_rc : _root_.Iris.Qp),
            ⌜γt = γt_orig⌝ ∗
            refMutReg rmid (rcid, a_rc, cid_f, cid_v, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_rc, γt_orig, q_rc) ∗
            _root_.Iris.CancelableInvariant.own γ_sh_f q_rc ∗
            _root_.Iris.CancelableInvariant.own γ_sh_v q_rc ∗
            _root_.Iris.CancelableInvariant.own γ_rc q_rc) ∨
         (∃ (a_rc : PL.Addr) (cid_f cid_v : LLBC.CellId)
            (γ_rd γ_pk γ_sh_f γ_sh_v γ_rc : _root_.Iris.GName) (γt_orig : LLBC.ThreadId) (q_rc : _root_.Iris.Qp)
            (v_v : LLBC.Val) (hv_orig hv_cur : LLBCSharp.DataVal) (vs_v : PL.PLVal),
            ⌜γt = γt_orig ∧ LLBC.OwnPlainValTyLLBC τ v_v hv_cur ∧ vs_v.length = τ.sizeof⌝ ∗
            refMutReg rmid (rcid, a_rc, cid_f, cid_v, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_rc, γt_orig, q_rc) ∗
            refCellRdReg rcid γ_rd ∗
            ((a_rc.shift 1) ↦slice{.own 1} vs_v) ∗
            I_T.own γt_orig v_v vs_v ∗
            refCell3Model rcid (1 : _root_.Iris.Qp).half (hv_orig, -1) ∗
            refMutModel rmid (1 : _root_.Iris.Qp).half hv_cur ∗
            (γ_rd ↪◯MAP[rmid]{.own (1 : _root_.Iris.Qp).half} ((1 : _root_.Iris.Qp), LLBC.Val.lit (.int 0))) ∗
            LLBC.Iris.pcellFrag cid_v none ∗
            refCellPark γ_pk (1 : _root_.Iris.Qp).half q_rc.half ∗
            LLBC.Iris.pcellPark cid_v (1 : _root_.Iris.Qp).half q_rc.half ∗
            _root_.Iris.CancelableInvariant.own γ_sh_f q_rc.half ∗
            _root_.Iris.CancelableInvariant.own γ_sh_v q_rc.half ∗
            _root_.Iris.CancelableInvariant.own γ_rc q_rc.half))) := rfl

/-- Semantic shared `&'b RefMut<'ρ, τ>` invariant: wraps `(a ↦slice [.ptr a_rc]) ∗ refMutAdtOwn ...`
    inside `CancelableInvariant.cinv ((LLBC.Iris.libSyncN .@ (1 : Nat)) .@ rmid)`. -/
def refMutAdtShr {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [RefMutGpreS GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF)
    (γt : LLBC.ThreadId) (q : _root_.Iris.Qp) (a : PL.Addr) (mv shrAux : LLBC.ModelVal) :
    IProp GF := iprop%
  ∃ (rcid rmid : _root_.Iris.GName) (a_rc : PL.Addr) (γt_orig : LLBC.ThreadId) (γ_rmshr : _root_.Iris.GName),
    ⌜mv = .prod (.nat rcid) (.nat rmid) ∧
      shrAux = .prod (.nat a_rc.blockId) (.prod (.nat a_rc.offset) (.nat γ_rmshr)) ∧
      γt = γt_orig⌝ ∗
    _root_.Iris.CancelableInvariant.cinv ((LLBC.Iris.libSyncN .@ (1 : Nat)) .@ rmid) γ_rmshr
      (iprop((a ↦slice{.own 1} [.ptr a_rc]) ∗ refMutAdtOwn τ I_T γt_orig mv .unit [.ptr a_rc])) ∗
    _root_.Iris.CancelableInvariant.own γ_rmshr q

private theorem refMutAdtOwn_timeless {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [RefMutGpreS GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF)
    (γt : LLBC.ThreadId) (mv ownAux : LLBC.ModelVal) (vs : PL.PLVal) :
    BI.Timeless (PROP := IProp GF) (refMutAdtOwn τ I_T γt mv ownAux vs) := by
  letI := I_T.timeless_own
  unfold refMutAdtOwn
  repeat (refine @BI.exists_timeless _ _ _ _ ?_; intro _)
  repeat (refine @BI.sep_timeless _ _ _ _ ?_ ?_)
  all_goals infer_instance

/-- Reusable Stage 1a `SemAdtEntry` for `RefMut<'ρ, τ>`. -/
def refMutSemAdtEntry {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [RefMutGpreS GF]
    (ρ : LLBC.RegionVar) (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF) :
    LLBC.Iris.SemAdtEntry hlc GF (refMutSpec ρ τ) where
  adtOwn := refMutAdtOwn τ I_T
  adtShr := refMutAdtShr τ I_T
  timeless_own := refMutAdtOwn_timeless τ I_T
  fractional_shr γt a mv shrAux := by
    refine ⟨fun p q => ⟨?_, ?_⟩⟩
    · unfold refMutAdtShr
      iintro ⟨%rcid, %rmid, %a_rc, %γt_orig, %γ_rmshr, %hpure, #Hcinv, Hown⟩
      icases (Fractional.fractional (Φ := fun r =>
          _root_.Iris.CancelableInvariant.own (GF := GF) γ_rmshr r) p q).mp $$ Hown with ⟨Ho1, Ho2⟩
      isplitl [Ho1]
      · iexists rcid, rmid, a_rc, γt_orig, γ_rmshr
        isplitl []; · ipureintro; exact hpure
        iframe Hcinv Ho1
      · iexists rcid, rmid, a_rc, γt_orig, γ_rmshr
        isplitl []; · ipureintro; exact hpure
        iframe Hcinv Ho2
    · unfold refMutAdtShr
      iintro ⟨⟨%rcid1, %rmid1, %a_rc1, %γt_orig1, %γ_rmshr1, ⟨%hmv1, %hshr1, %hγt1⟩, #Hcinv1, Ho1⟩,
              ⟨%rcid2, %rmid2, %a_rc2, %γt_orig2, %γ_rmshr2, ⟨%hmv2, %hshr2, %hγt2⟩, _, Ho2⟩⟩
      rw [hmv1] at hmv2
      injection hmv2 with hrcid hrmid; injection hrcid with hrcid; injection hrmid with hrmid
      subst hrcid hrmid
      rw [hshr1] at hshr2
      injection hshr2 with hbi hrest; injection hbi with hbi
      injection hrest with hoff hγrm; injection hoff with hoff; injection hγrm with hγrm
      subst hγrm
      have hγt_eq : γt_orig2 = γt_orig1 := hγt2.symm.trans hγt1
      subst hγt_eq
      have ha_eq : a_rc2 = a_rc1 := by
        cases a_rc1; cases a_rc2; simp only at hbi hoff; subst hbi hoff; rfl
      subst ha_eq
      icases (Fractional.fractional (Φ := fun r =>
          _root_.Iris.CancelableInvariant.own (GF := GF) γ_rmshr1 r) p q).mpr $$ [$Ho1 $Ho2] with Ho
      iexists rcid1, rmid1, a_rc2, γt_orig2, γ_rmshr1
      isplitl []; · ipureintro; exact ⟨hmv1, hshr1, hγt1⟩
      iframe Hcinv1 Ho
  share {E γt a mv ownAux vs} _ := by
    unfold refMutAdtOwn
    iintro ⟨Hsl, %rcid, %rmid, %a_rc, %cid_f, %cid_v, %γ_rd, %γ_pk, %γ_sh_f, %γ_sh_v, %γ_rc,
      %γt_orig, %q_rc, %v_v, %hv_orig, %hv_cur, %vs_v,
      ⟨%hmv, %haux, %hvs, %hγt, %hplain, %hlen_v⟩, Hrest⟩
    subst hvs hγt
    imod _root_.Iris.CancelableInvariant.alloc_strong (fun _ => True) PredInfinite.true E
        ((LLBC.Iris.libSyncN .@ (1 : Nat)) .@ rmid) with ⟨%γ_rmshr, _, Ho_rmshr, Halloc⟩
    imod Halloc $$ %(iprop((a ↦slice{.own 1} [.ptr a_rc]) ∗ refMutAdtOwn τ I_T γt mv .unit [.ptr a_rc]))
        [Hsl Hrest] with #Hcinv
    · inext
      iframe Hsl
      unfold refMutAdtOwn
      iexists rcid, rmid, a_rc, cid_f, cid_v, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_rc, γt, q_rc,
        v_v, hv_orig, hv_cur, vs_v
      isplitl []; · ipureintro; exact ⟨hmv, rfl, rfl, rfl, hplain, hlen_v⟩
      iexact Hrest
    imodintro
    iexists (.prod (.nat a_rc.blockId) (.prod (.nat a_rc.offset) (.nat γ_rmshr)))
    unfold refMutAdtShr
    iexists rcid, rmid, a_rc, γt, γ_rmshr
    isplitl []; · ipureintro; exact ⟨hmv, rfl, rfl⟩
    iframe Hcinv Ho_rmshr
  unshare {E γt a mv shrAux} hsub := by
    letI := refMutAdtOwn_timeless (hlc := hlc) (GF := GF) τ I_T
    unfold refMutAdtShr
    iintro ⟨%rcid, %rmid, %a_rc, %γt_orig, %γ_rmshr, ⟨%hmv, %hshr, %hγt⟩, #Hcinv, Ho⟩
    subst hγt
    have hsub_rm : ↑((LLBC.Iris.libSyncN .@ (1 : Nat)) .@ rmid) ⊆ E :=
      CoPset.subseteq_trans (libSyncN_tag_sub_syncN 1 rmid) hsub
    imod (_root_.Iris.CancelableInvariant.cancel E hsub_rm) $$ Hcinv Ho with >⟨Hsl, Hown⟩
    imodintro
    iexists .unit, [.ptr a_rc]
    isplitl []; · ipureintro; rfl
    iframe Hsl Hown
  hSend hsend_s := by
    dsimp only [refMutSpec] at hsend_s
    cases hsend_s
  hSync hsync_s := by
    dsimp only [refMutSpec] at hsync_s
    cases hsync_s
  projKeyOf := fun mv _ => mv
  shrProjKeyOf := fun mv _ => mv
  shareKeyed _ {E γt a mv ownAux vs} _ := by
    unfold refMutAdtOwn
    iintro ⟨Hsl, %rcid, %rmid, %a_rc, %cid_f, %cid_v, %γ_rd, %γ_pk, %γ_sh_f, %γ_sh_v, %γ_rc,
      %γt_orig, %q_rc, %v_v, %hv_orig, %hv_cur, %vs_v,
      ⟨%hmv, %haux, %hvs, %hγt, %hplain, %hlen_v⟩, Hrest⟩
    subst hvs hγt
    imod _root_.Iris.CancelableInvariant.alloc_strong (fun _ => True) PredInfinite.true E
        ((LLBC.Iris.libSyncN .@ (1 : Nat)) .@ rmid) with ⟨%γ_rmshr, _, Ho_rmshr, Halloc⟩
    imod Halloc $$ %(iprop((a ↦slice{.own 1} [.ptr a_rc]) ∗ refMutAdtOwn τ I_T γt mv .unit [.ptr a_rc]))
        [Hsl Hrest] with #Hcinv
    · inext
      iframe Hsl
      unfold refMutAdtOwn
      iexists rcid, rmid, a_rc, cid_f, cid_v, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_rc, γt, q_rc,
        v_v, hv_orig, hv_cur, vs_v
      isplitl []; · ipureintro; exact ⟨hmv, rfl, rfl, rfl, hplain, hlen_v⟩
      iexact Hrest
    imodintro
    iexists (.prod (.nat a_rc.blockId) (.prod (.nat a_rc.offset) (.nat γ_rmshr)))
    isplitl []; · ipureintro; rfl
    unfold refMutAdtShr
    iexists rcid, rmid, a_rc, γt, γ_rmshr
    isplitl []; · ipureintro; exact ⟨hmv, rfl, rfl⟩
    iframe Hcinv Ho_rmshr
  unshareKeyed _ {E γt a mv shrAux} hsub := by
    letI := refMutAdtOwn_timeless (hlc := hlc) (GF := GF) τ I_T
    unfold refMutAdtShr
    iintro ⟨%rcid, %rmid, %a_rc, %γt_orig, %γ_rmshr, ⟨%hmv, %hshr, %hγt⟩, #Hcinv, Ho⟩
    subst hγt
    have hsub_rm : ↑((LLBC.Iris.libSyncN .@ (1 : Nat)) .@ rmid) ⊆ E :=
      CoPset.subseteq_trans (libSyncN_tag_sub_syncN 1 rmid) hsub
    imod (_root_.Iris.CancelableInvariant.cancel E hsub_rm) $$ Hcinv Ho with >⟨Hsl, Hown⟩
    imodintro
    iexists .unit, [.ptr a_rc]
    isplitl []; · ipureintro; exact ⟨rfl, rfl⟩
    iframe Hsl Hown
  adtProj := refMutAdtProj τ I_T
  hProjSend hsend_s := by
    dsimp only [refMutSpec] at hsend_s
    cases hsend_s
  hProjTy idx key gb γt := by
    cases idx with
    | zero =>
      cases key with
      | prod k1 k2 =>
        cases k1 with
        | nat rcid =>
          cases k2 with
          | nat rmid =>
            rw [refMutAdtProj_zero]; simp only [refMutSpec]
            iintro ⟨%hgb, -⟩
            ipureintro; exact hgb
          | _ => unfold refMutAdtProj; simp only; iintro H; iexfalso; iexact H
        | _ => unfold refMutAdtProj; simp only; iintro H; iexfalso; iexact H
      | _ => unfold refMutAdtProj; simp only; iintro H; iexfalso; iexact H
    | succ idx' =>
      unfold refMutAdtProj; simp only
      iintro H; iexfalso; iexact H
  forgetBackVal _ _ := .lit .unit
  hForget {E γt mv ownAux vs} _ := by
    unfold refMutAdtOwn
    iintro ⟨%rcid, %rmid, %a_rc, %cid_f, %cid_v, %γ_rd, %γ_pk, %γ_sh_f, %γ_sh_v, %γ_rc,
      %γt_orig, %q_rc, %v_v, %hv_orig, %hv_cur, %vs_v,
      ⟨%hmv, %haux, %hvs, %hγt, %hplain, %hlen_v⟩,
      #Hreg, #HrdReg, Hsl_v, HI_v, Hm_rc, Hm_rm, Hrm_frag,
      Hfv_none, Hpk_half, Hpkv_half, Hof_half, Hov_half, Horc_half⟩
    subst hmv hγt
    imodintro
    rw [show (refMutSpec ρ τ).regionArgs.length = 1 from rfl, List.range_one]
    iapply BI.BigSepL.bigSepL_singleton.mpr
    rw [refMutAdtProj_zero]
    isplitl []; · ipureintro; rfl
    iright
    iexists a_rc, cid_f, cid_v, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_rc, γt, q_rc,
      v_v, hv_orig, hv_cur, vs_v
    isplitl []; · ipureintro; exact ⟨rfl, hplain, hlen_v⟩
    iframe Hreg HrdReg Hsl_v HI_v Hm_rc Hm_rm Hrm_frag
      Hfv_none Hpk_half Hpkv_half Hof_half Hov_half Horc_half
  hForgetVal idx _ := by
    cases idx with
    | zero => rfl
    | succ _ => rfl

/-- Helper converting `refMutAdtProj 0` (either `Dropped` from explicit `refmut_drop` or
    `Forgotten` from `SemAdtEntry.hForget`) into full `(q_rc, q_rc, q_rc)` fractions of
    `γ_sh_f`, `γ_sh_v`, and `γ_rc`, checking `cid_v` back in and transitioning `P_refcell3`
    from `MutBorrowed` to `LeakedMut` in the `Forgotten` case. -/
theorem refMutAdtProj_recover_owns {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [RefMutGpreS GF]
    {τ : LLBC.Ty} {I_T : LLBC.Iris.SemTyInterp hlc GF}
    {E : CoPset} (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {γt : LLBC.ThreadId} {rcid rmid : _root_.Iris.GName} {a_rc : PL.Addr}
    {cid_f cid_v : LLBC.CellId} {γ_rd γ_pk γ_sh_f γ_sh_v γ_rc : _root_.Iris.GName}
    {q_rc : _root_.Iris.Qp} :
    ⊢@{IProp GF}
      refMutReg rmid (rcid, a_rc, cid_f, cid_v, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_rc, γt, q_rc) -∗
      _root_.Iris.CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_v) γ_sh_v
        (LLBC.Iris.P_pcell (a_rc.shift 1) τ cid_v γ_sh_v) -∗
      _root_.Iris.CancelableInvariant.cinv ((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ rcid) γ_rc
        (P_refcell3 τ I_T γt rcid γ_rd γ_pk γ_sh_f γ_rc cid_f cid_v) -∗
      refMutAdtProj τ I_T 0 γt (.prod (.nat rcid) (.nat rmid)) (.lit .unit) ={E}=∗
      _root_.Iris.CancelableInvariant.own γ_sh_f q_rc ∗
      _root_.Iris.CancelableInvariant.own γ_sh_v q_rc ∗
      _root_.Iris.CancelableInvariant.own γ_rc q_rc := by
  letI := I_T.timeless_own
  iintro #Hreg_exp #Hcv #Hrc Hproj
  irevert Hproj
  rw [refMutAdtProj_zero]
  iintro ⟨_, Hdisj⟩
  icases Hdisj with (⟨%a_rc', %cid_f', %cid_v', %γ_rd', %γ_pk', %γ_sh_f', %γ_sh_v', %γ_rc',
      %γt', %q_rc', %hγt, #Hreg', Hof, Hov, Horc⟩ |
    ⟨%a_rc', %cid_f', %cid_v', %γ_rd', %γ_pk', %γ_sh_f', %γ_sh_v', %γ_rc',
      %γt', %q_rc', %v_v, %hv_orig, %hv_cur, %vs_v, ⟨%hγt, %hplain, %hlen_v⟩,
      #Hreg', #HrdReg', Hsl_v, HI_v, Hm_rc, Hm_rm, Hrm_frag,
      Hfv_none, Hpk_half, Hpkv_half, Hof_half, Hov_half, Horc_half⟩)
  · icases refMutReg_agree $$ Hreg_exp Hreg' with %heq
    rcases heq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    imodintro
    iframe Hof Hov Horc
  · icases refMutReg_agree $$ Hreg_exp Hreg' with %heq
    rcases heq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    imod (LLBC.Iris.pcell_checkin
        (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN cid_v) hsub))
        $$ Hcv [] Hsl_v Hfv_none Hpkv_half Hov_half with ⟨Hfv_some, Hov_full⟩
    · ipureintro; exact hlen_v
    have hsub_rc : ↑((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ rcid) ⊆ E :=
      CoPset.subseteq_trans (libSyncN_tag_sub_syncN 0 rcid) hsub
    imod (_root_.Iris.CancelableInvariant.acc hsub_rc) $$ Hrc Horc_half with
      ⟨Hbody, Horc_half, Hclose⟩
    irevert Hbody
    unfold P_refcell3
    iintro Hbody
    icases Hbody with (Hidle | Hmut | Hleaked)
    · haveI : BI.Timeless (PROP := IProp GF)
          (iprop(∃ (v : LLBC.Val) (hv : LLBCSharp.DataVal) (q_idle : _root_.Iris.Qp),
            ⌜LLBC.OwnPlainValTyLLBC τ v hv⌝ ∗
            LLBC.Iris.pcellFrag cid_f (some [.lit (.int 0)]) ∗
            cellInnerPerm I_T γt cid_v v ∗
            refCell3Model rcid (1 : _root_.Iris.Qp).half (hv, 0) ∗
            (γ_rd ↪●MAP (_root_.Iris.Std.PartialMap.empty : NatMapF (_root_.Iris.Qp × LLBC.Val))) ∗
            refCellPark γ_pk 1 q_idle)) := by
        unfold cellInnerPerm; infer_instance
      imod Hidle with ⟨%_, %_, %_, -, -, -, -, -, Hpk_1⟩
      iexfalso
      iapply refCellPark_one_l $$ Hpk_1 Hpk_half
    · haveI : BI.Timeless (PROP := IProp GF)
          (iprop(∃ (hv_orig' : LLBCSharp.DataVal) (rmid_m : _root_.Iris.GName) (q_m : _root_.Iris.Qp),
            LLBC.Iris.pcellFrag cid_f (some [.lit (.int (-1))]) ∗
            refCell3Model rcid (1 : _root_.Iris.Qp).half (hv_orig', -1) ∗
            (γ_rd ↪●MAP singletonRdMap rmid_m) ∗
            refCellPark γ_pk (1 : _root_.Iris.Qp).half q_m ∗
            _root_.Iris.CancelableInvariant.own γ_sh_f q_m ∗
            _root_.Iris.CancelableInvariant.own γ_rc q_m)) := by
        infer_instance
      imod Hmut with ⟨%hv_orig', %rmid_m, %q_m, Hff, Hm_rc_m, Hrd_map, Hpk_m, Hof_m, Horc_m⟩
      icases _root_.Iris.ghost_map_lookup $$ Hrd_map Hrm_frag with %hlook
      obtain ⟨hrm_eq, _⟩ := singletonRdMap_get?_eq_some hlook
      subst hrm_eq
      icases refCellPark_agree $$ Hpk_m Hpk_half with ⟨⟨_, %hqm_eq⟩, Hpk_m, Hpk_half⟩
      subst hqm_eq
      ihave Hpk_full : refCellPark (GF := GF) γ_pk 1 q_rc.half $$ [Hpk_m Hpk_half]
      · have hc := refCellPark_combine (GF := GF) (γ_pk := γ_pk)
          (q_f1 := (1 : _root_.Iris.Qp).half) (q_f2 := (1 : _root_.Iris.Qp).half) (q_p := q_rc.half)
        rw [_root_.Iris.Qp.half_add_half] at hc
        iapply hc; iframe Hpk_m Hpk_half
      imod (refCell3Model_update (_root_.Iris.Qp.half_add_half 1) (hv_cur, (-1 : Int)))
          $$ Hm_rc Hm_rc_m with ⟨_, Hm_rc_new⟩
      ihave Hof_full : _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_f q_rc $$ [Hof_half Hof_m]
      · conv => rhs; rw [← _root_.Iris.Qp.half_add_half q_rc]
        iapply (Fractional.fractional (Φ := fun r =>
          _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_f r) q_rc.half q_rc.half).mpr
        iframe Hof_half Hof_m
      ihave Horc_full : _root_.Iris.CancelableInvariant.own (GF := GF) γ_rc q_rc $$ [Horc_half Horc_m]
      · conv => rhs; rw [← _root_.Iris.Qp.half_add_half q_rc]
        iapply (Fractional.fractional (Φ := fun r =>
          _root_.Iris.CancelableInvariant.own (GF := GF) γ_rc r) q_rc.half q_rc.half).mpr
        iframe Horc_half Horc_m
      imod Hclose $$ [Hff Hfv_some HI_v Hm_rc_new Hrd_map Hm_rm Hpk_full] with -
      · inext
        iright; iright
        iexists v_v, hv_cur, rmid, q_rc.half
        isplitl []; · ipureintro; exact hplain
        iframe Hff
        isplitl [Hfv_some HI_v]
        · unfold cellInnerPerm; iexists vs_v; iframe Hfv_some HI_v
        iframe Hm_rc_new Hrd_map Hm_rm Hpk_full
      imodintro
      iframe Hof_full Hov_full Horc_full
    · haveI : BI.Timeless (PROP := IProp GF)
          (iprop(∃ (v : LLBC.Val) (hv_cur' : LLBCSharp.DataVal) (rmid_l : _root_.Iris.GName) (q_idle : _root_.Iris.Qp),
            ⌜LLBC.OwnPlainValTyLLBC τ v hv_cur'⌝ ∗
            LLBC.Iris.pcellFrag cid_f (some [.lit (.int (-1))]) ∗
            cellInnerPerm I_T γt cid_v v ∗
            refCell3Model rcid (1 : _root_.Iris.Qp).half (hv_cur', -1) ∗
            (γ_rd ↪●MAP singletonRdMap rmid_l) ∗
            refMutModel rmid_l (1 : _root_.Iris.Qp).half hv_cur' ∗
            refCellPark γ_pk 1 q_idle)) := by
        unfold cellInnerPerm; infer_instance
      imod Hleaked with ⟨%_, %_, %_, %_, -, -, -, -, -, -, Hpk_1⟩
      iexfalso
      iapply refCellPark_one_l $$ Hpk_1 Hpk_half

/-! ### Open `SemAdtEnv` (`refMutAdtEnv`) -/

def refMutAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [RefMutGpreS GF] :
    LLBC.Iris.SemAdtEnv hlc GF := fun s args =>
  match s.typeArgs, args with
  | .cons τ .nil, [(τ', I_T)] =>
    if h : s = refCellSpec τ ∧ τ' = τ then
      h.1 ▸ refCell3SemAdtEntry τ I_T
    else if h' : s = refMutSpec (s.regionArgs.headD 0) τ ∧ τ' = τ then
      h'.1 ▸ refMutSemAdtEntry (s.regionArgs.headD 0) τ I_T
    else LLBC.Iris.SemAdtEntry.empty s
  | _, _ => LLBC.Iris.SemAdtEntry.empty s

def HasRefMutAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [RefMutGpreS GF]
    (adtEnv : LLBC.Iris.SemAdtEnv hlc GF) : Prop :=
  (∀ (τ : LLBC.Ty),
    LLBC.Iris.evalAdtSpecSem adtEnv (refCellSpec τ) =
      refCell3SemAdtEntry τ (LLBC.Iris.evalTySem adtEnv τ)) ∧
  (∀ (ρ : LLBC.RegionVar) (τ : LLBC.Ty),
    LLBC.Iris.evalAdtSpecSem adtEnv (refMutSpec ρ τ) =
      refMutSemAdtEntry ρ τ (LLBC.Iris.evalTySem adtEnv τ))

theorem refCellSpec_ne_refMutSpec (τ : LLBC.Ty) (ρ : LLBC.RegionVar) :
    refCellSpec τ ≠ refMutSpec ρ τ := by
  intro h
  have hname : (refCellSpec τ).name = (refMutSpec ρ τ).name := congrArg LLBC.AdtSpec.name h
  change "RefCell" = "RefMut" at hname
  exact absurd hname (by decide)

theorem refMutAdtEnv_hasRefMutAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [RefMutGpreS GF] :
    HasRefMutAdtEnv (refMutAdtEnv (hlc := hlc) (GF := GF)) := by
  refine ⟨fun τ => ?_, fun ρ τ => ?_⟩
  · dsimp only [LLBC.Iris.evalAdtSpecSem, LLBC.Iris.evalTyListSem, LLBC.AdtSpec.typeArgs,
      refCellSpec, refMutAdtEnv]
    exact (dite_eq_left_of_eq_true (eq_true (And.intro rfl rfl : _ ∧ τ = τ))).trans rfl
  · dsimp only [LLBC.Iris.evalAdtSpecSem, LLBC.Iris.evalTyListSem, LLBC.AdtSpec.typeArgs,
      LLBC.AdtSpec.regionArgs, List.headD, List.head?, refMutSpec, refMutAdtEnv]
    have hne : ¬ (refMutSpec ρ τ = refCellSpec τ ∧ τ = τ) := fun h =>
      (refCellSpec_ne_refMutSpec τ ρ).symm h.1
    rw [dite_eq_right_of_eq_false (eq_false hne)]
    exact (dite_eq_left_of_eq_true (eq_true (And.intro rfl rfl : _ ∧ τ = τ))).trans rfl

theorem refMutAdtEnv_wf {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [RefMutGpreS GF] :
    LLBC.Iris.WellFormedSemAdtEnv (refMutAdtEnv (hlc := hlc) (GF := GF)) :=
  LLBC.Iris.WellFormedSemAdtEnv.ofEntries refMutAdtEnv

noncomputable def refMutAdtEnvOrEmpty {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] : LLBC.Iris.SemAdtEnv hlc GF :=
  open Classical in
  if h : Nonempty (RefMutGpreS GF) then
    letI : RefMutGpreS GF := Classical.choice h
    refMutAdtEnv
  else LLBC.Iris.SemAdtEnv.empty

theorem refMutAdtEnvOrEmpty_wf {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] :
    LLBC.Iris.WellFormedSemAdtEnv (refMutAdtEnvOrEmpty (hlc := hlc) (GF := GF)) := by
  open Classical in
  unfold refMutAdtEnvOrEmpty
  split
  · next h =>
    letI := Classical.choice h
    exact refMutAdtEnv_wf
  · exact LLBC.Iris.WellFormedSemAdtEnv.empty

theorem refMutAdtEnvOrEmpty_hasRefMutAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] (h : Nonempty (RefMutGpreS GF)) :
    letI : RefMutGpreS GF := Classical.choice h
    HasRefMutAdtEnv (refMutAdtEnvOrEmpty (hlc := hlc) (GF := GF)) := by
  open Classical in
  dsimp only [refMutAdtEnvOrEmpty]
  simp only [h, ↓reduceDIte]
  exact @refMutAdtEnv_hasRefMutAdtEnv hlc GF _ (Classical.choice h)

end OpenAdtEntries


/-! ## Section 3: Signatures, `PL` Implementations, `ITree` Models, & `SpecE` -/

section SpecsAndModels

/-! ### `LLBC.FunSig` Specifications -/

def refcellNewSigOf (τ : LLBC.Ty) (name : String := "refcell_new") : LLBC.FunSig :=
  { name, regions := [], params := [("x", τ)], retTy := .adt (refCellSpec τ) }

def refcellIntoInnerSigOf (τ : LLBC.Ty) (name : String := "refcell_into_inner") : LLBC.FunSig :=
  { name, regions := [], params := [("r", .adt (refCellSpec τ))], retTy := τ }

def refcellBorrowMutSigOf (τ : LLBC.Ty) (name : String := "refcell_borrow_mut") : LLBC.FunSig :=
  { name, regions := [0], params := [("r", .ref 0 (.adt (refCellSpec τ)))],
    retTy := .adt (refMutSpec 0 τ), emitBack := Bool.false }

def refmutDerefMutSigOf (τ : LLBC.Ty) (name : String := "refmut_deref_mut") : LLBC.FunSig :=
  { name, regions := [1, 0],
    params := [("rm", .refMut 1 (.adt (refMutSpec 0 τ)))],
    retTy := .refMut 1 τ,
    emitBack := Bool.true }

def refmutDropSigOf (τ : LLBC.Ty) (name : String := "refmut_drop") : LLBC.FunSig :=
  { name, regions := [0], params := [("rm", .adt (refMutSpec 0 τ))],
    retTy := .unit, emitBack := Bool.false }

/-! ### `PL.FunDecl` Implementations & Body WPs -/

def refcellNewPLDeclOf (τ : LLBC.Ty) (name : String := "refcell_new") : PL.FunDecl :=
  { name, params := ["x"], locals := [], retVar := "ret", retSz := 1 + τ.sizeof,
    body := .seq (.assign (.proj (.var "ret") 0) (.op (.lit (.int 0))))
      (.seq (.assign (.proj (.var "ret") 1) (.op (.copy (.var "x") τ.sizeof))) .ret) }

def refcellIntoInnerPLDeclOf (τ : LLBC.Ty) (name : String := "refcell_into_inner") : PL.FunDecl :=
  { name, params := ["r"], locals := [], retVar := "ret", retSz := τ.sizeof,
    body := .seq (.assign (.var "ret") (.op (.copy (.proj (.var "r") 1) τ.sizeof))) .ret }

def refcellBorrowMutPLDeclOf (name : String := "refcell_borrow_mut") : PL.FunDecl :=
  { name, params := ["r"], locals := [("ok", 1)], retVar := "ret", retSz := 1,
    body :=
      .seq (.cas (.var "ok") (.copy (.var "r") 1) (.lit (.int 0)) (.lit (.int (-1))))
        (.ite (.copy (.var "ok") 1)
          (.seq (.assign (.var "ret") (.op (.copy (.var "r") 1))) .ret)
          .panic) }

def refmutDerefMutPLDeclOf (name : String := "refmut_deref_mut") : PL.FunDecl :=
  { name, params := ["rm"], locals := [("rc_ptr", 1)], retVar := "ret", retSz := 1,
    body :=
      .seq (.assign (.var "rc_ptr") (.op (.copy (.deref (.var "rm")) 1)))
        (.seq (.assign (.var "ret") (.rawPtr (.proj (.deref (.var "rc_ptr")) 1))) .ret) }

def refmutDropPLDeclOf (name : String := "refmut_drop") : PL.FunDecl :=
  { name, params := ["rm"], locals := [], retVar := "ret", retSz := 1,
    body :=
      .seq (.atomicStore (.copy (.var "rm") 1) (.lit (.int 0)))
        (.seq (.assign (.var "ret") (.op (.lit .unit))) .ret) }

section PLBodyWPs

open PL.Iris _root_.Iris.ProgramLogic

theorem wp_refcell_new_pl_body {hlc : HasLC} {st : Stuckness} {E : CoPset}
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
  have hrep1 : (List.replicate (1 + sz) PL.Cell.bot).length = 1 + sz := List.length_replicate
  have hsplit : List.replicate (1 + sz) PL.Cell.bot = [.bot] ++ List.replicate sz .bot := by
    rw [show 1 + sz = sz + 1 by omega, List.replicate_succ]; rfl
  irevert Hret_sl; rw [hsplit]
  rw [(pointsToSlice_append ⟨retBlock, 0⟩ (.own 1) [.bot] (List.replicate sz .bot)).to_eq]
  iintro ⟨Hret0, Hret1⟩
  irevert Hret1
  dsimp only [PL.Addr.shift, List.length_cons, List.length_nil, Nat.add_zero]
  iintro Hret1
  pl_bind
  pl_bind
  pl_step
  iapply (twp_store (addr := ⟨retBlock, 0⟩) (old_vs := [.bot]) (v := [.lit (.int 0)])
    (by simp) rfl) $$ Hret0
  iintro Hret0
  pl_step
  pl_bind
  pl_bind
  iapply (twp_load (addr := ⟨b_x, 0⟩) (sz := sz) (vs := vs_x) hlen
    (by intro h; simp [h] at hlen; omega)) $$ Hbx_sl
  iintro Hbx_sl
  dsimp only [EctxItem.fillItem]
  pl_bind
  pl_step
  iapply (twp_store (addr := ⟨retBlock, 1⟩) (old_vs := List.replicate sz .bot) (v := vs_x)
    (by cases sz <;> simp_all) (by rw [List.length_replicate, hlen])) $$ Hret1
  iintro Hret1
  pl_step
  pl_step
  have hret_join : (⟨retBlock, 0⟩ ↦slice [.lit (.int 0)]) ∗ (⟨retBlock, 1⟩ ↦slice vs_x) ⊢@{IProp GF}
      (⟨retBlock, 0⟩ ↦slice (PL.Cell.lit (PL.Lit.int 0) :: vs_x)) := by
    rw [show PL.Cell.lit (PL.Lit.int 0) :: vs_x = [.lit (.int 0)] ++ vs_x from rfl,
      (pointsToSlice_append ⟨retBlock, 0⟩ (.own 1) [.lit (.int 0)] vs_x).to_eq]
    dsimp only [PL.Addr.shift, List.length_cons, List.length_nil, Nat.add_zero]
    iintro ⟨H0, H1⟩; iframe H0 H1
  ihave Hret_all := hret_join $$ [Hret0 Hret1]
  · iframe Hret0 Hret1
  have hlen_ret : (PL.Cell.lit (PL.Lit.int 0) :: vs_x).length = 1 + sz := by simp [hlen]; omega
  iapply (wp_callWrap_ret [(b_x, vs_x)] (localBlocks := [b_x]) rfl hlen_ret)
    $$ [Hbx_sz Hbx_sl] Hret_sz Hret_all
  · rw [ownBlocks_cons, ownBlocks_nil, hlen]; iframe Hbx_sz Hbx_sl
  · iexact HΦ

theorem wp_refcell_into_inner_pl_body {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv} {b_r retBlock : PL.BlockId}
    {sz : Nat} {flag : PL.Cell} {vs_v : PL.PLVal} {Φ : PL.Iris.RtVal → IProp GF}
    (hsz : 0 < sz) (hlen : vs_v.length = sz)
    (hr : calleeEnv "r" = some b_r) (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz sz) -∗
      (⟨retBlock, 0⟩ ↦slice (List.replicate sz .bot)) -∗
      ownBlocks [(b_r, flag :: vs_v)] -∗
      (▷ Φ (.val vs_v)) -∗
      WP (Expr.callWrap [b_r] retBlock sz
        (toRuntimeStmt calleeEnv
          (.seq (.assign (.var "ret") (.op (.copy (.proj (.var "r") 1) sz))) .ret))) @ st; E {{ Φ }} := by
  have _ := hsz
  iintro Hret_sz Hret_sl Hblocks HΦ
  irevert Hblocks; rw [ownBlocks_cons, ownBlocks_nil]; iintro ⟨Hbr_sz, Hbr_sl, _⟩
  irevert Hbr_sz; rw [show (flag :: vs_v).length = 1 + sz by simp [hlen]; omega]; iintro Hbr_sz
  irevert Hbr_sl
  rw [show flag :: vs_v = [flag] ++ vs_v from rfl,
    (pointsToSlice_append ⟨b_r, 0⟩ (.own 1) [flag] vs_v).to_eq]
  iintro ⟨Hbr0, Hbr1⟩
  irevert Hbr1
  dsimp only [PL.Addr.shift, List.length_cons, List.length_nil, Nat.add_zero]
  iintro Hbr1
  pl_step
  rw [hr, hret]
  dsimp only
  pl_bind
  pl_bind
  pl_bind
  pl_step
  pl_step
  iapply (wp_load (addr := ⟨b_r, 1⟩) (sz := sz) (vs := vs_v) hlen
    (by intro h; simp [h] at hlen; omega)) $$ Hbr1
  iintro !> Hbr1
  iapply (wp_store (addr := ⟨retBlock, 0⟩) (old_vs := List.replicate sz .bot) (v := vs_v)
    (by cases sz <;> simp_all) (by rw [List.length_replicate, hlen])) $$ Hret_sl
  iintro !> Hret_sl
  pl_step
  pl_step
  have hbr_join : (⟨b_r, 0⟩ ↦slice [flag]) ∗ (⟨b_r, 1⟩ ↦slice vs_v) ⊢@{IProp GF}
      (⟨b_r, 0⟩ ↦slice (flag :: vs_v)) := by
    rw [show flag :: vs_v = [flag] ++ vs_v from rfl,
      (pointsToSlice_append ⟨b_r, 0⟩ (.own 1) [flag] vs_v).to_eq]
    dsimp only [PL.Addr.shift, List.length_cons, List.length_nil, Nat.add_zero]
    iintro ⟨H0, H1⟩; iframe H0 H1
  ihave Hbr_all := hbr_join $$ [Hbr0 Hbr1]
  · iframe Hbr0 Hbr1
  iapply (wp_callWrap_ret [(b_r, flag :: vs_v)] (localBlocks := [b_r]) rfl hlen)
    $$ [Hbr_sz Hbr_all] Hret_sz Hret_sl
  · rw [ownBlocks_cons, ownBlocks_nil,
      show (flag :: vs_v).length = 1 + sz by simp [hlen]; omega]
    iframe Hbr_sz Hbr_all
  · imodintro; iexact HΦ

theorem wp_refcell_borrow_mut_pl_body {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv} {b_r b_ok retBlock : PL.BlockId}
    {a_rc : PL.Addr} {P_cas : IProp GF} {Φ : PL.Iris.RtVal → IProp GF}
    (hr : calleeEnv "r" = some b_r) (hok : calleeEnv "ok" = some b_ok)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗
      (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      ownBlocks [(b_r, [.ptr a_rc]), (b_ok, [.bot])] -∗
      WP (Expr.cas (.val (.val [.ptr a_rc])) (.val (.val [.lit (.int 0)]))
        (.val (.val [.lit (.int (-1))]))) @ st; E
        [{ fun rv => iprop(⌜rv = .val [.true]⌝ ∗ P_cas) }] -∗
      (▷ (P_cas -∗ Φ (.val [.ptr a_rc]))) -∗
      WP (Expr.callWrap [b_r, b_ok] retBlock 1
        (toRuntimeStmt calleeEnv
          (.seq (.cas (.var "ok") (.copy (.var "r") 1) (.lit (.int 0)) (.lit (.int (-1))))
            (.ite (.copy (.var "ok") 1)
              (.seq (.assign (.var "ret") (.op (.copy (.var "r") 1))) .ret)
              .panic)))) @ st; E {{ Φ }} := by
  iintro Hret_sz Hret_sl Hblocks Hcas HΦ
  irevert Hblocks
  rw [ownBlocks_cons, ownBlocks_cons, ownBlocks_nil]
  iintro ⟨Hbr_sz, Hbr_sl, Hbok_sz, Hbok_sl, _⟩
  pl_step
  rw [hr, hok, hret]
  dsimp only
  pl_bind
  pl_step
  pl_bind
  pl_bind
  iapply (wp_load (addr := ⟨b_r, 0⟩) (sz := 1) (vs := [.ptr a_rc]) rfl
    (by intro h; cases h)) $$ Hbr_sl
  iintro !> Hbr_sl
  dsimp only [EctxItem.fillItem]
  iapply (twp.wp_step (P := iprop(P_cas -∗ Φ (.val [.ptr a_rc]))) rfl) $$ HΦ
  · iapply _root_.Iris.twp.wand $$ Hcas
    iintro %rv ⟨%hrv, HP⟩
    subst hrv
    iintro HΦ'
    imodintro
    iapply (wp_store (addr := ⟨b_ok, 0⟩) (old_vs := [.bot]) (v := [.true])
      (by simp) rfl) $$ Hbok_sl
    iintro !> Hbok_sl
    dsimp only
    iintro !>
    pl_step
    pl_step
    pl_step
    pl_bind
    pl_step
    iapply (wp_load (addr := ⟨b_r, 0⟩) (sz := 1) (vs := [.ptr a_rc]) rfl
      (by intro h; cases h)) $$ Hbr_sl
    iintro !> Hbr_sl
    dsimp only [EctxItem.fillItem]
    pl_step
    pl_step
    pl_step
    iapply (wp_callWrap_ret [(b_r, [.ptr a_rc]), (b_ok, [.true])] (localBlocks := [b_r, b_ok])
        (v_ret := [.ptr a_rc]) rfl rfl)
      $$ [Hbr_sz Hbr_sl Hbok_sz Hbok_sl] Hret_sz Hret_sl
    · rw [ownBlocks_cons, ownBlocks_cons, ownBlocks_nil]
      iframe Hbr_sz Hbr_sl Hbok_sz Hbok_sl
    · imodintro; iapply HΦ' $$ HP

theorem wp_refmut_deref_mut_pl_body {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv} {b_rm b_rc_ptr retBlock : PL.BlockId}
    {a_rm a_rc : PL.Addr} {Φ : PL.Iris.RtVal → IProp GF}
    (hrm : calleeEnv "rm" = some b_rm) (hrcp : calleeEnv "rc_ptr" = some b_rc_ptr)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗
      (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      ownBlocks [(b_rm, [.ptr a_rm]), (b_rc_ptr, [.bot])] -∗
      (a_rm ↦slice [.ptr a_rc]) -∗
      (▷ ((a_rm ↦slice [.ptr a_rc]) -∗ Φ (.val [.ptr (a_rc.shift 1)]))) -∗
      WP (Expr.callWrap [b_rm, b_rc_ptr] retBlock 1
        (toRuntimeStmt calleeEnv
          (.seq (.assign (.var "rc_ptr") (.op (.copy (.deref (.var "rm")) 1)))
            (.seq (.assign (.var "ret") (.rawPtr (.proj (.deref (.var "rc_ptr")) 1))) .ret)))) @
        st; E {{ Φ }} := by
  iintro Hret_sz Hret_sl Hblocks Harm_sl HΦ
  irevert Hblocks
  rw [ownBlocks_cons, ownBlocks_cons, ownBlocks_nil]
  iintro ⟨Hbrm_sz, Hbrm_sl, Hbrcp_sz, Hbrcp_sl, _⟩
  pl_step
  rw [hrm, hrcp, hret]
  dsimp only
  pl_bind
  pl_step
  pl_bind
  pl_bind
  iapply (wp_load (addr := ⟨b_rm, 0⟩) (sz := 1) (vs := [.ptr a_rm]) rfl
    (by intro h; cases h)) $$ Hbrm_sl
  iintro !> Hbrm_sl
  dsimp only [EctxItem.fillItem]
  iapply (wp_load (addr := a_rm) (sz := 1) (vs := [.ptr a_rc]) rfl
    (by intro h; cases h)) $$ Harm_sl
  iintro !> Harm_sl
  pl_step
  pl_step
  pl_step
  pl_bind
  pl_step
  pl_bind
  iapply (wp_load (addr := ⟨b_rc_ptr, 0⟩) (sz := 1) (vs := [.ptr a_rc]) rfl
    (by intro h; cases h)) $$ Hbrcp_sl
  iintro !> Hbrcp_sl
  dsimp only [EctxItem.fillItem]
  pl_step
  pl_step
  iapply (wp_store (addr := ⟨retBlock, 0⟩) (old_vs := [.bot]) (v := [.ptr (a_rc.shift 1)])
    (by simp) rfl) $$ Hret_sl
  iintro !> Hret_sl
  dsimp only
  iintro !>
  pl_step
  iapply (wp_callWrap_ret [(b_rm, [.ptr a_rm]), (b_rc_ptr, [.ptr a_rc])]
      (localBlocks := [b_rm, b_rc_ptr]) (v_ret := [.ptr (a_rc.shift 1)]) rfl rfl)
    $$ [Hbrm_sz Hbrm_sl Hbrcp_sz Hbrcp_sl] Hret_sz Hret_sl
  · rw [ownBlocks_cons, ownBlocks_cons, ownBlocks_nil]
    iframe Hbrm_sz Hbrm_sl Hbrcp_sz Hbrcp_sl
  · imodintro; iapply HΦ $$ Harm_sl

theorem wp_refmut_drop_pl_body {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv} {b_rm retBlock : PL.BlockId}
    {a_rc : PL.Addr} {P_store : IProp GF} {Φ : PL.Iris.RtVal → IProp GF}
    (hrm : calleeEnv "rm" = some b_rm) (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗
      (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      ownBlocks [(b_rm, [.ptr a_rc])] -∗
      WP (Expr.atomicStore (.val (.val [.ptr a_rc])) (.val (.val [.lit (.int 0)]))) @ st; E
        [{ fun rv => iprop(⌜rv = .unit⌝ ∗ P_store) }] -∗
      (▷ (P_store -∗ Φ (.val [.lit .unit]))) -∗
      WP (Expr.callWrap [b_rm] retBlock 1
        (toRuntimeStmt calleeEnv
          (.seq (.atomicStore (.copy (.var "rm") 1) (.lit (.int 0)))
            (.seq (.assign (.var "ret") (.op (.lit .unit))) .ret)))) @ st; E {{ Φ }} := by
  iintro Hret_sz Hret_sl Hblocks Hstore HΦ
  irevert Hblocks
  rw [ownBlocks_cons, ownBlocks_nil]
  iintro ⟨Hbrm_sz, Hbrm_sl, _⟩
  pl_step
  rw [hrm, hret]
  dsimp only
  pl_bind
  pl_step
  pl_bind
  iapply (wp_load (addr := ⟨b_rm, 0⟩) (sz := 1) (vs := [.ptr a_rc]) rfl
    (by intro h; cases h)) $$ Hbrm_sl
  iintro !> Hbrm_sl
  dsimp only [EctxItem.fillItem]
  iapply (twp.wp_step (P := iprop(P_store -∗ Φ (.val [.lit .unit]))) rfl) $$ HΦ
  · iapply _root_.Iris.twp.wand $$ Hstore
    iintro %rv ⟨%hrv, HP⟩
    subst hrv
    iintro HΦ'
    imodintro
    dsimp only
    iintro !>
    pl_step
    pl_step
    pl_step
    pl_step
    iapply (wp_callWrap_ret [(b_rm, [.ptr a_rc])] (localBlocks := [b_rm])
        (v_ret := [.lit .unit]) rfl rfl)
      $$ [Hbrm_sz Hbrm_sl] Hret_sz Hret_sl
    · rw [ownBlocks_cons, ownBlocks_nil]
      iframe Hbrm_sz Hbrm_sl
    · imodintro; iapply HΦ' $$ HP

end PLBodyWPs

/-! ### ITree Models (`SpecE`, domains `"refcell3"` & `"refmut"`) -/

def refcell3NewCore (τ : LLBC.Ty) (x : eraseTy (toSymbolicTy τ)) :
    ITree (BaseE ⊕ₑ SpecE) Nat :=
  SpecE.call "refcell3" "new" [toDataVal (toSymbolicTy τ) x]
    (.data (.adt "RefCell" .nat)) (some (1, .bot τ))

def refcell3NewFnOf (τ : LLBC.Ty) (name : String := "refcell_new") :
    FnLean SpecE (refcellNewSigOf τ name).toSymbolicStub :=
  fun x =>
    cast (congrArg (ITree (BaseE ⊕ₑ SpecE)) (UnsafeAutomation.eraseReturn_noRegions (E := SpecE) rfl).symm)
      (refcell3NewCore τ x)

def refcell3IntoInnerCore (τ : LLBC.Ty) (rcid : Nat) :
    ITree (BaseE ⊕ₑ SpecE) (eraseTy (toSymbolicTy τ)) :=
  ITree.bind
    (SpecE.call "refcell3" "into_inner" [.adt "RefCell" (.nat rcid)]
      (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
    fun z => .ret (dataToEraseTy (toSymbolicTy τ) z)

def refcell3IntoInnerFnOf (τ : LLBC.Ty) (name : String := "refcell_into_inner") :
    FnLean SpecE (refcellIntoInnerSigOf τ name).toSymbolicStub :=
  fun rcid =>
    cast (congrArg (ITree (BaseE ⊕ₑ SpecE)) (UnsafeAutomation.eraseReturn_noRegions (E := SpecE) rfl).symm)
      (refcell3IntoInnerCore τ rcid)

def refcell3BorrowMutCore (τ : LLBC.Ty) (rcid : Nat) :
    ITree (BaseE ⊕ₑ SpecE) (Nat × Nat) :=
  ITree.bind
    (SpecE.call "refcell3" "mut_enter" [.adt "RefCell" (.nat rcid)]
      (.optData (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
    fun opt_z =>
      match opt_z with
      | none => ITree.panic
      | some z =>
        let hv_z := toDataVal (toSymbolicTy τ) (dataToEraseTy (toSymbolicTy τ) z)
        SpecE.call "refmut" "new" [.adt "RefCell" (.nat rcid), hv_z]
          (.data (.adt "RefMut" (.prod .nat .nat))) (some (1, .bot τ))

private theorem llbcTy_hasMutBorrowsIn_false_both (R : List LLBC.RegionVar) :
    (∀ τs : LLBC.TyList, τs.hasBorrows = Bool.false → τs.hasMutBorrowsIn R = Bool.false) ∧
    (∀ s : LLBC.AdtSpec, s.hasBorrows = Bool.false → s.hasMutBorrowsIn R = Bool.false) ∧
    (∀ τ : LLBC.Ty, τ.hasBorrows = Bool.false → τ.hasMutBorrowsIn R = Bool.false) := by
  let P1 : LLBC.TyList → Prop := fun τs => τs.hasBorrows = Bool.false → τs.hasMutBorrowsIn R = Bool.false
  let P2 : LLBC.AdtSpec → Prop := fun s => s.hasBorrows = Bool.false → s.hasMutBorrowsIn R = Bool.false
  let P3 : LLBC.Ty → Prop := fun t => t.hasBorrows = Bool.false → t.hasMutBorrowsIn R = Bool.false
  have c_nil : P1 .nil := fun _ => rfl
  have c_cons : ∀ (hd : LLBC.Ty) (tl : LLBC.TyList), P3 hd → P1 tl → P1 (.cons hd tl) :=
    fun _ _ ih_hd ih_tl hnb => by
      simp only [LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at hnb
      simp only [LLBC.TyList.hasMutBorrowsIn, Bool.or_eq_false_iff]
      exact ⟨ih_hd hnb.1, ih_tl hnb.2⟩
  have c_adtMk : ∀ (n : LLBC.AdtName) (args : LLBC.TyList) (sz : Nat) (m : LLBC.ModelTy)
      (f : LLBC.AdtFlags) (rs : List LLBC.RegionVar) (bms : List (Option LLBC.ModelTy)),
      P1 args → P2 (.mk n args sz m f rs bms) :=
    fun n args sz m f rs bms ih_args hnb => by
      change (LLBC.AdtSpec.mk n args sz m f rs bms).hasBorrows = Bool.false at hnb
      rw [LLBC.AdtSpec.hasBorrows_eq, Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff] at hnb
      dsimp only [LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs] at hnb
      rcases hnb with ⟨rfl, hargs⟩
      simp only [LLBC.AdtSpec.hasMutBorrowsIn, List.zip_nil_left, List.any_nil, Bool.false_or]
      exact ih_args hargs
  have c_bool : P3 .bool := fun _ => rfl
  have c_int : P3 .int := fun _ => rfl
  have c_unit : P3 .unit := fun _ => rfl
  have c_ref : ∀ ρ τ, P3 τ → P3 (.ref ρ τ) := fun _ _ _ hnb => by simp [LLBC.Ty.hasBorrows] at hnb
  have c_refMut : ∀ ρ τ, P3 τ → P3 (.refMut ρ τ) := fun _ _ _ hnb => by simp [LLBC.Ty.hasBorrows] at hnb
  have c_pair : ∀ τ₀ τ₁, P3 τ₀ → P3 τ₁ → P3 (.pair τ₀ τ₁) :=
    fun _ _ ih₀ ih₁ hnb => by
      simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
      simp only [LLBC.Ty.hasMutBorrowsIn, Bool.or_eq_false_iff]
      exact ⟨ih₀ hnb.1, ih₁ hnb.2⟩
  have c_sum : ∀ τ₀ τ₁, P3 τ₀ → P3 τ₁ → P3 (.sum τ₀ τ₁) :=
    fun _ _ ih₀ ih₁ hnb => by
      simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
      simp only [LLBC.Ty.hasMutBorrowsIn, Bool.or_eq_false_iff]
      exact ⟨ih₀ hnb.1, ih₁ hnb.2⟩
  have c_rawPtr : ∀ τ, P3 τ → P3 (.rawPtr τ) := fun _ _ _ => rfl
  have c_unsafeCell : ∀ τ, P3 τ → P3 (.unsafeCell τ) := fun _ ih hnb => ih hnb
  have c_adt : ∀ s, P2 s → P3 (.adt s) := fun _ ih hnb => ih hnb
  exact ⟨@LLBC.TyList.rec P1 P2 P3 c_nil c_cons c_adtMk c_bool c_int c_unit c_pair c_sum c_ref c_refMut c_rawPtr c_unsafeCell c_adt,
    @LLBC.AdtSpec.rec P1 P2 P3 c_nil c_cons c_adtMk c_bool c_int c_unit c_pair c_sum c_ref c_refMut c_rawPtr c_unsafeCell c_adt,
    @LLBC.Ty.rec P1 P2 P3 c_nil c_cons c_adtMk c_bool c_int c_unit c_pair c_sum c_ref c_refMut c_rawPtr c_unsafeCell c_adt⟩

private theorem llbcTy_hasMutBorrowsIn_false_of_sym {τ : LLBC.Ty}
    (hnb : (toSymbolicTy τ).hasBorrows = Bool.false) (R : List LLBC.RegionVar) :
    τ.hasMutBorrowsIn R = Bool.false :=
  (llbcTy_hasMutBorrowsIn_false_both R).2.2 τ (by rwa [← LLBCSharp.toSymbolicTy_hasBorrows])

def refcell3BorrowMutFnOf (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "refcell_borrow_mut") :
    FnLean SpecE (refcellBorrowMutSigOf τ name).toSymbolicStub :=
  fun rcid =>
    cast (congrArg (ITree (BaseE ⊕ₑ SpecE))
      (by
        have hm_any := fun R => llbcTy_hasMutBorrowsIn_false_of_sym hnb R
        simp [LLBCSharp.EraseReturn, refcellBorrowMutSigOf, LLBC.FunSig.toSymbolicStub,
          LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows,
          LLBC.AdtSpec.hasMutBorrowsIn, LLBC.TyList.hasMutBorrowsIn, LLBC.AdtSpec.model,
          LLBC.ModelTy.LeanTy, refMutSpec, refCellSpec, hm_any, LLBCSharp.eraseTy]))
      (refcell3BorrowMutCore τ rcid)

def refmutDerefMutCore (τ : LLBC.Ty) (rm : Nat × Nat) :
    ITree (BaseE ⊕ₑ SpecE)
      (eraseTy (toSymbolicTy τ) ×
        EraseBackClosure SpecE [eraseTyData (toSymbolicTy τ)] [.adt "RefMut" (.prod .nat .nat)] ×
        EraseBackClosure SpecE [] [] ×
        EraseBackClosure SpecE [] []) :=
  ITree.bind
    (SpecE.call "refmut" "mut_enter" [.adt "RefMut" (.prod (.nat rm.1) (.nat rm.2))]
      (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
    fun z_cur =>
      .ret (dataToEraseTy (toSymbolicTy τ) z_cur,
        (fun x_new =>
          let hv_new := toDataValD (eraseTyData (toSymbolicTy τ)) x_new
          ITree.bind
            (SpecE.call "refmut" "mut_exit"
              [.adt "RefMut" (.prod (.nat rm.1) (.nat rm.2)), hv_new]
              (.data .unit) none)
            fun _ => .ret rm),
        (fun _ => .ret ()),
        (fun _ => .ret ()))

private theorem giveBackDataTyList?_none_of_noBorrows (R : List LLBC.RegionVar) :
    (∀ τs : LLBC.TyList, τs.hasBorrows = Bool.false →
      LLBCSharp.giveBackDataTyList? R τs = none) ∧
    (∀ s : LLBC.AdtSpec, s.hasBorrows = Bool.false →
      LLBCSharp.combineAdtBackTys R s = none) ∧
    (∀ τ : LLBC.Ty, τ.hasBorrows = Bool.false →
      LLBCSharp.giveBackDataTyLLBC? R τ = none) := by
  let P1 : LLBC.TyList → Prop :=
    fun τs => τs.hasBorrows = Bool.false → LLBCSharp.giveBackDataTyList? R τs = none
  let P2 : LLBC.AdtSpec → Prop :=
    fun s => s.hasBorrows = Bool.false → LLBCSharp.combineAdtBackTys R s = none
  let P3 : LLBC.Ty → Prop :=
    fun τ => τ.hasBorrows = Bool.false → LLBCSharp.giveBackDataTyLLBC? R τ = none
  have c_nil : P1 .nil := fun _ => rfl
  have c_cons : ∀ τ τs, P3 τ → P1 τs → P1 (.cons τ τs) := fun _ _ ih_hd ih_tl h => by
    simp only [LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.giveBackDataTyList?, ih_hd h.1, ih_tl h.2, LLBCSharp.combinePairBackTy]
  have c_adtMk : ∀ n args sz m f rs bms, P1 args → P2 (.mk n args sz m f rs bms) :=
    fun _ args _ _ _ rs bms ih_args hnb => by
      change (LLBC.AdtSpec.mk _ args _ _ _ rs bms).hasBorrows = Bool.false at hnb
      rw [LLBC.AdtSpec.hasBorrows_eq, Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff] at hnb
      dsimp only [LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs] at hnb
      rcases hnb with ⟨rfl, hargs⟩
      simp [LLBCSharp.combineAdtBackTys, ih_args hargs, LLBCSharp.combinePairBackTy]
  have c_bool : P3 .bool := fun _ => rfl
  have c_int : P3 .int := fun _ => rfl
  have c_unit : P3 .unit := fun _ => rfl
  have c_ref : ∀ ρ τ, P3 τ → P3 (.ref ρ τ) := fun _ _ _ hnb => by simp [LLBC.Ty.hasBorrows] at hnb
  have c_refMut : ∀ ρ τ, P3 τ → P3 (.refMut ρ τ) := fun _ _ _ hnb => by simp [LLBC.Ty.hasBorrows] at hnb
  have c_pair : ∀ τ₀ τ₁, P3 τ₀ → P3 τ₁ → P3 (.pair τ₀ τ₁) := fun _ _ ih₀ ih₁ hnb => by
    simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    simp [LLBCSharp.giveBackDataTyLLBC?, ih₀ hnb.1, ih₁ hnb.2, LLBCSharp.combinePairBackTy]
  have c_sum : ∀ τ₀ τ₁, P3 τ₀ → P3 τ₁ → P3 (.sum τ₀ τ₁) := fun _ _ ih₀ ih₁ hnb => by
    simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    simp [LLBCSharp.giveBackDataTyLLBC?, ih₀ hnb.1, ih₁ hnb.2]
  have c_rawPtr : ∀ τ, P3 τ → P3 (.rawPtr τ) := fun _ _ _ => rfl
  have c_unsafeCell : ∀ τ, P3 τ → P3 (.unsafeCell τ) := fun _ _ _ => rfl
  have c_adt : ∀ s, P2 s → P3 (.adt s) := fun _ ih hnb => ih hnb
  exact ⟨@LLBC.TyList.rec P1 P2 P3 c_nil c_cons c_adtMk c_bool c_int c_unit c_pair c_sum c_ref c_refMut c_rawPtr c_unsafeCell c_adt,
    @LLBC.AdtSpec.rec P1 P2 P3 c_nil c_cons c_adtMk c_bool c_int c_unit c_pair c_sum c_ref c_refMut c_rawPtr c_unsafeCell c_adt,
    @LLBC.Ty.rec P1 P2 P3 c_nil c_cons c_adtMk c_bool c_int c_unit c_pair c_sum c_ref c_refMut c_rawPtr c_unsafeCell c_adt⟩

private theorem llbcTy_containsRegion_false_both (r : LLBC.RegionVar) :
    (∀ τs : LLBC.TyList, τs.hasBorrows = Bool.false → τs.containsRegion r = Bool.false) ∧
    (∀ s : LLBC.AdtSpec, s.hasBorrows = Bool.false → s.containsRegion r = Bool.false) ∧
    (∀ τ : LLBC.Ty, τ.hasBorrows = Bool.false → τ.containsRegion r = Bool.false) := by
  let P1 : LLBC.TyList → Prop := fun τs => τs.hasBorrows = Bool.false → τs.containsRegion r = Bool.false
  let P2 : LLBC.AdtSpec → Prop := fun s => s.hasBorrows = Bool.false → s.containsRegion r = Bool.false
  let P3 : LLBC.Ty → Prop := fun t => t.hasBorrows = Bool.false → t.containsRegion r = Bool.false
  have c_nil : P1 .nil := fun _ => rfl
  have c_cons : ∀ (hd : LLBC.Ty) (tl : LLBC.TyList), P3 hd → P1 tl → P1 (.cons hd tl) :=
    fun _ _ ih_hd ih_tl hnb => by
      simp only [LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at hnb
      simp only [LLBC.TyList.containsRegion, Bool.or_eq_false_iff]
      exact ⟨ih_hd hnb.1, ih_tl hnb.2⟩
  have c_adtMk : ∀ (n : LLBC.AdtName) (args : LLBC.TyList) (sz : Nat) (m : LLBC.ModelTy)
      (f : LLBC.AdtFlags) (rs : List LLBC.RegionVar) (bms : List (Option LLBC.ModelTy)),
      P1 args → P2 (.mk n args sz m f rs bms) :=
    fun n args sz m f rs bms ih_args hnb => by
      change (LLBC.AdtSpec.mk n args sz m f rs bms).hasBorrows = Bool.false at hnb
      rw [LLBC.AdtSpec.hasBorrows_eq, Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff] at hnb
      dsimp only [LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs] at hnb
      rcases hnb with ⟨rfl, hargs⟩
      simp only [LLBC.AdtSpec.containsRegion_eq, LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs,
        List.contains_nil, Bool.false_or]
      exact ih_args hargs
  have c_bool : P3 .bool := fun _ => rfl
  have c_int : P3 .int := fun _ => rfl
  have c_unit : P3 .unit := fun _ => rfl
  have c_ref : ∀ ρ τ, P3 τ → P3 (.ref ρ τ) := fun _ _ _ hnb => by simp [LLBC.Ty.hasBorrows] at hnb
  have c_refMut : ∀ ρ τ, P3 τ → P3 (.refMut ρ τ) := fun _ _ _ hnb => by simp [LLBC.Ty.hasBorrows] at hnb
  have c_pair : ∀ τ₀ τ₁, P3 τ₀ → P3 τ₁ → P3 (.pair τ₀ τ₁) :=
    fun _ _ ih₀ ih₁ hnb => by
      simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
      simp only [LLBC.Ty.containsRegion, Bool.or_eq_false_iff]
      exact ⟨ih₀ hnb.1, ih₁ hnb.2⟩
  have c_sum : ∀ τ₀ τ₁, P3 τ₀ → P3 τ₁ → P3 (.sum τ₀ τ₁) :=
    fun _ _ ih₀ ih₁ hnb => by
      simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
      simp only [LLBC.Ty.containsRegion, Bool.or_eq_false_iff]
      exact ⟨ih₀ hnb.1, ih₁ hnb.2⟩
  have c_rawPtr : ∀ τ, P3 τ → P3 (.rawPtr τ) := fun _ _ _ => rfl
  have c_unsafeCell : ∀ τ, P3 τ → P3 (.unsafeCell τ) := fun _ ih hnb => ih hnb
  have c_adt : ∀ s, P2 s → P3 (.adt s) := fun _ ih hnb => ih hnb
  exact ⟨@LLBC.TyList.rec P1 P2 P3 c_nil c_cons c_adtMk c_bool c_int c_unit c_pair c_sum c_ref c_refMut c_rawPtr c_unsafeCell c_adt,
    @LLBC.AdtSpec.rec P1 P2 P3 c_nil c_cons c_adtMk c_bool c_int c_unit c_pair c_sum c_ref c_refMut c_rawPtr c_unsafeCell c_adt,
    @LLBC.Ty.rec P1 P2 P3 c_nil c_cons c_adtMk c_bool c_int c_unit c_pair c_sum c_ref c_refMut c_rawPtr c_unsafeCell c_adt⟩

private theorem llbcTy_allRegions_nil_both :
    (∀ τs : LLBC.TyList, τs.hasBorrows = Bool.false → τs.allRegions = []) ∧
    (∀ s : LLBC.AdtSpec, s.hasBorrows = Bool.false → s.allRegions = []) ∧
    (∀ τ : LLBC.Ty, τ.hasBorrows = Bool.false → τ.allRegions = []) := by
  let P1 : LLBC.TyList → Prop := fun τs => τs.hasBorrows = Bool.false → τs.allRegions = []
  let P2 : LLBC.AdtSpec → Prop := fun s => s.hasBorrows = Bool.false → s.allRegions = []
  let P3 : LLBC.Ty → Prop := fun t => t.hasBorrows = Bool.false → t.allRegions = []
  have c_nil : P1 .nil := fun _ => rfl
  have c_cons : ∀ (hd : LLBC.Ty) (tl : LLBC.TyList), P3 hd → P1 tl → P1 (.cons hd tl) :=
    fun _ _ ih_hd ih_tl hnb => by
      simp only [LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at hnb
      simp only [LLBC.TyList.allRegions, ih_hd hnb.1, ih_tl hnb.2, List.append_nil]
  have c_adtMk : ∀ (n : LLBC.AdtName) (args : LLBC.TyList) (sz : Nat) (m : LLBC.ModelTy)
      (f : LLBC.AdtFlags) (rs : List LLBC.RegionVar) (bms : List (Option LLBC.ModelTy)),
      P1 args → P2 (.mk n args sz m f rs bms) :=
    fun n args sz m f rs bms ih_args hnb => by
      change (LLBC.AdtSpec.mk n args sz m f rs bms).hasBorrows = Bool.false at hnb
      rw [LLBC.AdtSpec.hasBorrows_eq, Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff] at hnb
      dsimp only [LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs] at hnb
      rcases hnb with ⟨rfl, hargs⟩
      simp only [LLBC.AdtSpec.allRegions, List.nil_append]
      exact ih_args hargs
  have c_bool : P3 .bool := fun _ => rfl
  have c_int : P3 .int := fun _ => rfl
  have c_unit : P3 .unit := fun _ => rfl
  have c_ref : ∀ ρ τ, P3 τ → P3 (.ref ρ τ) := fun _ _ _ hnb => by simp [LLBC.Ty.hasBorrows] at hnb
  have c_refMut : ∀ ρ τ, P3 τ → P3 (.refMut ρ τ) := fun _ _ _ hnb => by simp [LLBC.Ty.hasBorrows] at hnb
  have c_pair : ∀ τ₀ τ₁, P3 τ₀ → P3 τ₁ → P3 (.pair τ₀ τ₁) :=
    fun _ _ ih₀ ih₁ hnb => by
      simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
      simp only [LLBC.Ty.allRegions, ih₀ hnb.1, ih₁ hnb.2, List.append_nil]
  have c_sum : ∀ τ₀ τ₁, P3 τ₀ → P3 τ₁ → P3 (.sum τ₀ τ₁) :=
    fun _ _ ih₀ ih₁ hnb => by
      simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
      simp only [LLBC.Ty.allRegions, ih₀ hnb.1, ih₁ hnb.2, List.append_nil]
  have c_rawPtr : ∀ τ, P3 τ → P3 (.rawPtr τ) := fun _ _ _ => rfl
  have c_unsafeCell : ∀ τ, P3 τ → P3 (.unsafeCell τ) := fun _ ih hnb => ih hnb
  have c_adt : ∀ s, P2 s → P3 (.adt s) := fun _ ih hnb => ih hnb
  exact ⟨@LLBC.TyList.rec P1 P2 P3 c_nil c_cons c_adtMk c_bool c_int c_unit c_pair c_sum c_ref c_refMut c_rawPtr c_unsafeCell c_adt,
    @LLBC.AdtSpec.rec P1 P2 P3 c_nil c_cons c_adtMk c_bool c_int c_unit c_pair c_sum c_ref c_refMut c_rawPtr c_unsafeCell c_adt,
    @LLBC.Ty.rec P1 P2 P3 c_nil c_cons c_adtMk c_bool c_int c_unit c_pair c_sum c_ref c_refMut c_rawPtr c_unsafeCell c_adt⟩

private theorem symTy_hasNestedMut_false :
    ∀ (τ : LLBCSharp.Ty), τ.hasBorrows = Bool.false → τ.hasNestedMut = Bool.false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ => rfl
  | .ref _ _, hnb | .refMut _ _, hnb => by simp [LLBCSharp.Ty.hasBorrows] at hnb
  | .unsafeCell τ, hnb => symTy_hasNestedMut_false τ hnb
  | .pair τ₀ τ₁, hnb | .sum τ₀ τ₁, hnb => by
      simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
      simp [LLBCSharp.Ty.hasNestedMut, symTy_hasNestedMut_false τ₀ hnb.1,
        symTy_hasNestedMut_false τ₁ hnb.2]

private theorem symTy_noBorrows_props :
    ∀ (τ : LLBCSharp.Ty), τ.hasBorrows = Bool.false →
      τ.allRegions = [] ∧
      τ.hasTopRef = Bool.false ∧
      τ.noRefInRef = Bool.true ∧
      τ.hasSelfNestedMut = Bool.false ∧
      τ.noNestedMutInSum = Bool.true ∧
      τ.hasMutBorrows = Bool.false ∧
      (∀ r, τ.containsRegion r = Bool.false ∧
        τ.collectNestedOuterRegions r = [] ∧
        τ.nestedParamInnerClean r = Bool.true ∧
        τ.mayEmitDirectMutProj r = Bool.false ∧
        τ.nestedMutInnerDataTysAt r = [] ∧
        τ.nestedMutInnerDataTysForOuter r r = [] ∧
        τ.noNestedMutUnderRegion r = Bool.true ∧
        τ.nestedChildEraseOk r = Bool.true ∧
        τ.nestedRetChildPairs r = [])
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => by
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | .ref _ _, hnb | .refMut _ _, hnb => by simp [LLBCSharp.Ty.hasBorrows] at hnb
  | .unsafeCell τ, hnb => by
      have ih := symTy_noBorrows_props τ hnb
      refine ⟨ih.1, rfl, ih.2.2.1, ih.2.2.2.1, by simp [LLBCSharp.Ty.noNestedMutInSum, symTy_hasNestedMut_false τ hnb],
        ih.2.2.2.2.2.1, fun r => ⟨(ih.2.2.2.2.2.2 r).1, (ih.2.2.2.2.2.2 r).2.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | .adt s, hnb => by
      have hs : s.hasBorrows = Bool.false := hnb
      have hall := llbcTy_allRegions_nil_both.2.1 s hs
      have hmut : s.hasMutBorrowsIn s.allRegions = Bool.false :=
        (llbcTy_hasMutBorrowsIn_false_both s.allRegions).2.1 s hs
      have hcr : ∀ r, s.containsRegion r = Bool.false := fun r =>
        (llbcTy_containsRegion_false_both r).2.1 s hs
      refine ⟨hall, rfl, rfl, rfl, rfl, hmut, fun r => ⟨hcr r, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩⟩
      dsimp only [LLBCSharp.Ty.mayEmitDirectMutProj]; rw [hs]
  | .pair τ₀ τ₁, hnb => by
      simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
      have ih₀ := symTy_noBorrows_props τ₀ hnb.1
      have ih₁ := symTy_noBorrows_props τ₁ hnb.2
      refine ⟨by simp [LLBCSharp.Ty.allRegions, ih₀.1, ih₁.1],
        by simp [LLBCSharp.Ty.hasTopRef, ih₀.2.1, ih₁.2.1],
        by simp [LLBCSharp.Ty.noRefInRef, ih₀.2.2.1, ih₁.2.2.1],
        by simp [LLBCSharp.Ty.hasSelfNestedMut, ih₀.2.2.2.1, ih₁.2.2.2.1],
        by simp [LLBCSharp.Ty.noNestedMutInSum, ih₀.2.2.2.2.1, ih₁.2.2.2.2.1],
        by simp [LLBCSharp.Ty.hasMutBorrows, ih₀.2.2.2.2.2.1, ih₁.2.2.2.2.2.1],
        fun r => ⟨by simp [LLBCSharp.Ty.containsRegion, (ih₀.2.2.2.2.2.2 r).1, (ih₁.2.2.2.2.2.2 r).1],
          by simp [LLBCSharp.Ty.collectNestedOuterRegions, (ih₀.2.2.2.2.2.2 r).2.1, (ih₁.2.2.2.2.2.2 r).2.1],
          by simp [LLBCSharp.Ty.nestedParamInnerClean, (ih₀.2.2.2.2.2.2 r).2.2.1, (ih₁.2.2.2.2.2.2 r).2.2.1],
          by simp [LLBCSharp.Ty.mayEmitDirectMutProj, (ih₀.2.2.2.2.2.2 r).2.2.2.1, (ih₁.2.2.2.2.2.2 r).2.2.2.1],
          by simp [LLBCSharp.Ty.nestedMutInnerDataTysAt, (ih₀.2.2.2.2.2.2 r).2.2.2.2.1, (ih₁.2.2.2.2.2.2 r).2.2.2.2.1],
          by simp [LLBCSharp.Ty.nestedMutInnerDataTysForOuter, (ih₀.2.2.2.2.2.2 r).2.2.2.2.2.1, (ih₁.2.2.2.2.2.2 r).2.2.2.2.2.1],
          by simp [LLBCSharp.Ty.noNestedMutUnderRegion, (ih₀.2.2.2.2.2.2 r).2.2.2.2.2.2.1, (ih₁.2.2.2.2.2.2 r).2.2.2.2.2.2.1],
          by simp [LLBCSharp.Ty.nestedChildEraseOk, (ih₀.2.2.2.2.2.2 r).2.2.2.2.2.2.2.1, (ih₁.2.2.2.2.2.2 r).2.2.2.2.2.2.2.1],
          by simp [LLBCSharp.Ty.nestedRetChildPairs, (ih₀.2.2.2.2.2.2 r).2.2.2.2.2.2.2.2, (ih₁.2.2.2.2.2.2 r).2.2.2.2.2.2.2.2]⟩⟩
  | .sum τ₀ τ₁, hnb => by
      simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
      have ih₀ := symTy_noBorrows_props τ₀ hnb.1
      have ih₁ := symTy_noBorrows_props τ₁ hnb.2
      refine ⟨by simp [LLBCSharp.Ty.allRegions, ih₀.1, ih₁.1],
        by simp [LLBCSharp.Ty.hasTopRef, ih₀.2.1, ih₁.2.1],
        by simp [LLBCSharp.Ty.noRefInRef, ih₀.2.2.1, ih₁.2.2.1],
        by simp [LLBCSharp.Ty.hasSelfNestedMut, ih₀.2.2.2.1, ih₁.2.2.2.1],
        by simp [LLBCSharp.Ty.noNestedMutInSum, ih₀.2.2.2.2.2.1, ih₁.2.2.2.2.2.1,
            symTy_hasNestedMut_false τ₀ hnb.1, symTy_hasNestedMut_false τ₁ hnb.2],
        by simp [LLBCSharp.Ty.hasMutBorrows, ih₀.2.2.2.2.2.1, ih₁.2.2.2.2.2.1],
        fun r => ⟨by simp [LLBCSharp.Ty.containsRegion, (ih₀.2.2.2.2.2.2 r).1, (ih₁.2.2.2.2.2.2 r).1],
          by simp [LLBCSharp.Ty.collectNestedOuterRegions, (ih₀.2.2.2.2.2.2 r).2.1, (ih₁.2.2.2.2.2.2 r).2.1],
          rfl,
          by simp only [LLBCSharp.Ty.mayEmitDirectMutProj]
             have hgb : ∀ (σ : LLBCSharp.Ty), σ.hasBorrows = Bool.false → giveBackDataTy? [r] σ = none := by
               intro σ hσ
               induction σ with
               | adt s => exact (giveBackDataTyList?_none_of_noBorrows [r]).2.1 s hσ
               | pair _ _ ih₀ ih₁ =>
                 simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hσ
                 simp [giveBackDataTy?, ih₀ hσ.1, ih₁ hσ.2, combinePairBackTy]
               | sum _ _ ih₀ ih₁ =>
                 simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hσ
                 simp [giveBackDataTy?, ih₀ hσ.1, ih₁ hσ.2]
               | unsafeCell _ _ | bool | int | unit | rawPtr _ => rfl
               | ref _ _ | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at hσ
             simp [giveBackDataTy?, hgb τ₀ hnb.1, hgb τ₁ hnb.2],
          rfl, rfl, rfl, rfl, rfl⟩⟩

def refmutDerefMutFnOf (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "refmut_deref_mut") :
    FnLeanNested SpecE (refmutDerefMutSigOf τ name).toSymbolicStub :=
  fun rm =>
    cast (congrArg (ITree (BaseE ⊕ₑ SpecE))
      (by
        have hnb_llbc : τ.hasBorrows = Bool.false := by
          rwa [← LLBCSharp.toSymbolicTy_hasBorrows]
        have hgb0 := (giveBackDataTyList?_none_of_noBorrows [0]).2.2 τ hnb_llbc
        have hcr0 : τ.containsRegion 0 = Bool.false :=
          (llbcTy_containsRegion_false_both 0).2.2 τ hnb_llbc
        have hcr1 : τ.containsRegion 1 = Bool.false :=
          (llbcTy_containsRegion_false_both 1).2.2 τ hnb_llbc
        have hp := symTy_noBorrows_props (toSymbolicTy τ) hnb
        have hcol0 := (hp.2.2.2.2.2.2 0).2.1
        have hcol1 := (hp.2.2.2.2.2.2 1).2.1
        have h_ed1 : ([1] : List LLBC.RegionVar).eraseDups = [1] := rfl
        have h_ed_nil : ([] : List LLBC.RegionVar).eraseDups = [] := rfl
        simp [LLBCSharp.EraseReturnNested, LLBCSharp.EraseBackTupleNested,
          LLBCSharp.EraseBackRegionNested, refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub,
          LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows,
          LLBCSharp.isNestedInnerRegion, LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows,
          LLBC.TyList.hasBorrows, LLBC.AdtSpec.flatMut, LLBCSharp.Ty.flatMut, LLBC.TyList.flatMut,
          LLBCSharp.Ty.containsRegion, LLBC.AdtSpec.containsRegion, LLBC.TyList.containsRegion,
          LLBC.AdtSpec.name, LLBC.AdtSpec.model, LLBCSharp.Ty.mutBorrowDataTysAt,
          LLBCSharp.FunDecl.outerBackOutDataTysAt, LLBCSharp.FunDecl.backOutDataTysAt,
          LLBCSharp.FunDecl.outerChildDataTysAt, LLBCSharp.FunDecl.pipeInDataTysAt,
          LLBCSharp.FunDecl.pipeOutDataTysAt, LLBCSharp.FunDecl.mainInDataTysAt,
          LLBCSharp.FunDecl.mainOutDataTysAt, LLBCSharp.FunDecl.remSlotTysFor,
          LLBCSharp.lookupErasedSlotTys,
          LLBCSharp.Ty.directMutDataTysAt, LLBCSharp.Ty.projMutDataTysAt,
          LLBCSharp.Ty.nestedMutInnerDataTysAt, LLBCSharp.Ty.nestedMutInnerDataTysForOuter,
          LLBCSharp.nestedInnerRegionsOf, LLBCSharp.outerRegionsOfInnerTys,
          LLBCSharp.outerRegionsOfInner, LLBCSharp.Ty.collectNestedOuterRegions,
          LLBCSharp.giveBackDataTy?, LLBCSharp.combineAdtBackTys, LLBCSharp.giveBackDataTyList?,
          LLBCSharp.combinePairBackTy, LLBCSharp.eraseTy, refMutSpec,
          hnb, hnb_llbc, hgb0, hcr0, hcr1, hcol0, hcol1, h_ed1, h_ed_nil]))
      (refmutDerefMutCore τ rm)

def refmutDropCore (τ : LLBC.Ty) (rm : Nat × Nat) : ITree (BaseE ⊕ₑ SpecE) Unit :=
  ITree.bind
    (SpecE.call "refmut" "drop" [.adt "RefMut" (.prod (.nat rm.1) (.nat rm.2))]
      (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
    fun z_cur =>
      let hv_cur := toDataVal (toSymbolicTy τ) (dataToEraseTy (toSymbolicTy τ) z_cur)
      SpecE.call "refcell3" "mut_exit"
        [.adt "RefCell" (.nat rm.1), hv_cur] (.data .unit) (some (1, .bot τ))

def refmutDropFnOf (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "refmut_drop") :
    FnLean SpecE (refmutDropSigOf τ name).toSymbolicStub :=
  fun rm =>
    cast (congrArg (ITree (BaseE ⊕ₑ SpecE))
      (by
        have hm_any := fun R => llbcTy_hasMutBorrowsIn_false_of_sym hnb R
        simp [LLBCSharp.EraseReturn, refmutDropSigOf, LLBC.FunSig.toSymbolicStub,
          LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows,
          LLBC.AdtSpec.hasMutBorrowsIn, LLBC.TyList.hasMutBorrowsIn, refMutSpec, hm_any,
          LLBCSharp.eraseTy]))
      (refmutDropCore τ rm)

/-! ### `ExternFun` Packagers & `WellFormed` Lemmas -/

abbrev refcell3NewExternOf (τ : LLBC.Ty) (name : String := "refcell_new") : ExternFun SpecE :=
  ExternFun.ofFnLean (refcellNewSigOf τ name) (refcellNewPLDeclOf τ name) (refcell3NewFnOf τ name)

abbrev refcell3IntoInnerExternOf (τ : LLBC.Ty) (name : String := "refcell_into_inner") :
    ExternFun SpecE :=
  ExternFun.ofFnLean (refcellIntoInnerSigOf τ name) (refcellIntoInnerPLDeclOf τ name)
    (refcell3IntoInnerFnOf τ name)

abbrev refcell3BorrowMutExternOf (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "refcell_borrow_mut") : ExternFun SpecE :=
  ExternFun.ofFnLean (refcellBorrowMutSigOf τ name) (refcellBorrowMutPLDeclOf name)
    (refcell3BorrowMutFnOf τ hnb name)

abbrev refmutDerefMutExternOf (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "refmut_deref_mut") : ExternFunNested SpecE :=
  ExternFunNested.ofFnLeanNested (refmutDerefMutSigOf τ name) (refmutDerefMutPLDeclOf name)
    (refmutDerefMutFnOf τ hnb name)

abbrev refmutDropExternOf (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "refmut_drop") : ExternFun SpecE :=
  ExternFun.ofFnLean (refmutDropSigOf τ name) (refmutDropPLDeclOf name) (refmutDropFnOf τ hnb name)

theorem refcell3New_wellFormed (τ : LLBC.Ty) (name : String := "refcell_new") :
    (refcell3NewExternOf τ name).WellFormed := by
  refine ⟨⟨rfl, rfl, ?_, ?_⟩, ?_⟩
  · simp [refcell3NewExternOf, ExternFun.ofFnLean, refcellNewPLDeclOf, refcellNewSigOf,
      LLBC.Ty.sizeof, refCellSpec_sizeof]
  · dsimp only [refcell3NewExternOf, ExternFun.ofFnLean, refcellNewPLDeclOf]; decide
  · dsimp only [refcell3NewExternOf, ExternFun.ofFnLean, refcellNewSigOf]; decide

theorem refcell3IntoInner_wellFormed (τ : LLBC.Ty) (name : String := "refcell_into_inner") :
    (refcell3IntoInnerExternOf τ name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩
  · dsimp only [refcell3IntoInnerExternOf, ExternFun.ofFnLean, refcellIntoInnerPLDeclOf]; decide
  · dsimp only [refcell3IntoInnerExternOf, ExternFun.ofFnLean, refcellIntoInnerSigOf]; decide

theorem refcell3BorrowMut_wellFormed (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "refcell_borrow_mut") :
    (refcell3BorrowMutExternOf τ hnb name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩
  · dsimp only [refcell3BorrowMutExternOf, ExternFun.ofFnLean, refcellBorrowMutPLDeclOf]; decide
  · dsimp only [refcell3BorrowMutExternOf, ExternFun.ofFnLean, refcellBorrowMutSigOf]; decide

theorem refmutDerefMut_wellFormed (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "refmut_deref_mut") :
    (refmutDerefMutExternOf τ hnb name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_, ?_⟩
  · dsimp only [refmutDerefMutExternOf, ExternFunNested.ofFnLeanNested, refmutDerefMutPLDeclOf]
    decide
  · dsimp only [refmutDerefMutExternOf, ExternFunNested.ofFnLeanNested, refmutDerefMutSigOf]
    decide
  · have hnb_llbc : τ.hasBorrows = Bool.false := by
      rwa [← LLBCSharp.toSymbolicTy_hasBorrows]
    have hp := symTy_noBorrows_props (toSymbolicTy τ) hnb
    have hp0 := hp.2.2.2.2.2.2 0
    have hp1 := hp.2.2.2.2.2.2 1
    have hall_llbc := llbcTy_allRegions_nil_both.2.2 τ hnb_llbc
    have hcr0_llbc := (llbcTy_containsRegion_false_both 0).2.2 τ hnb_llbc
    have hcr1_llbc := (llbcTy_containsRegion_false_both 1).2.2 τ hnb_llbc
    have h_ed1 : ([1] : List LLBC.RegionVar).eraseDups = [1] := rfl
    have h_ed_nil : ([] : List LLBC.RegionVar).eraseDups = [] := rfl
    have h_nm_tau : (toSymbolicTy τ).hasNestedMut = Bool.false :=
      symTy_hasNestedMut_false (toSymbolicTy τ) hnb
    have h_hsn1 : (LLBCSharp.Ty.refMut 1 (.adt (refMutSpec 0 τ))).hasSelfNestedMut = Bool.false := by
      simp only [LLBCSharp.Ty.hasSelfNestedMut, LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows,
        LLBCSharp.Ty.containsRegion, LLBC.AdtSpec.containsRegion, LLBC.TyList.containsRegion,
        hcr1_llbc]
      simp
    have h_hsn2 : (LLBCSharp.Ty.refMut 1 (toSymbolicTy τ)).hasSelfNestedMut = Bool.false := by
      change (((toSymbolicTy τ).hasBorrows && (toSymbolicTy τ).containsRegion 1) ||
        (toSymbolicTy τ).hasSelfNestedMut) = Bool.false
      rw [hnb, hp.2.2.2.1]
      rfl
    simp [funDeclNestedSigWF, ExternFunNested.toSymbolicStub, refmutDerefMutSigOf,
      LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      LLBCSharp.Ty.allRegions, LLBC.AdtSpec.allRegions, LLBC.TyList.allRegions, refMutSpec,
      LLBCSharp.wellShapedNested2Sig, LLBCSharp.nestedInnerRegionsOf,
      LLBCSharp.isNestedInnerRegion, LLBCSharp.outerRegionsOfInner,
      LLBCSharp.outerRegionsOfInnerTys, LLBCSharp.Ty.collectNestedOuterRegions,
      LLBCSharp.hasSelfNestedMut, LLBCSharp.hasSelfNestedMutTys,
      LLBCSharp.Ty.noNestedMutInSum, LLBCSharp.Ty.noRefInRef,
      LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows,
      LLBCSharp.Ty.flatMut, LLBC.AdtSpec.flatMut, LLBC.TyList.flatMut,
      LLBCSharp.Ty.containsRegion, LLBC.AdtSpec.containsRegion, LLBC.TyList.containsRegion,
      LLBCSharp.retNestedChildMatchesErase, LLBCSharp.Ty.nestedParamInnerClean,
      LLBCSharp.Ty.nestedPairCleanAt,
      LLBCSharp.Ty.nestedMutInnerDataTysAt, LLBCSharp.Ty.nestedMutInnerDataTysForOuter,
      LLBCSharp.outerChildDataTysSig, LLBCSharp.Ty.mayEmitDirectMutProj,
      LLBCSharp.Ty.noNestedMutUnderRegion, LLBCSharp.Ty.nestedChildEraseOk,
      LLBCSharp.Ty.nestedRetChildPairs, LLBCSharp.Ty.hasNestedMut,
      hnb, hnb_llbc, hall_llbc, hcr0_llbc, hcr1_llbc,
      hp.1, hp.2.2.2.2.1, hp0.2.1, hp1.2.1, h_ed1, h_ed_nil, h_nm_tau, h_hsn1, h_hsn2]

theorem refmutDrop_wellFormed (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "refmut_drop") :
    (refmutDropExternOf τ hnb name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩
  · dsimp only [refmutDropExternOf, ExternFun.ofFnLean, refmutDropPLDeclOf]; decide
  · dsimp only [refmutDropExternOf, ExternFun.ofFnLean, refmutDropSigOf]; decide

/-! ### `HoareMagicSpec` for Domains `"refcell3"` & `"refmut"` -/

/-- Persistent `cinv` + active-guard map fragment token held by the client `ITree` for an
    active `RefMut<'0, τ>` guard `(rcid, rmid)` (no `Timeless` restriction on `HoareMagicSpec`). -/
def refMutGuardCinvTok {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [RefMutGpreS GF]
    (τ : LLBC.Ty) (γt : LLBC.ThreadId) (rcid rmid : _root_.Iris.GName) : IProp GF := iprop%
  ∃ (a_rc : PL.Addr) (cid_f cid_v : LLBC.CellId)
    (γ_rd γ_pk γ_sh_f γ_sh_v γ_rc : _root_.Iris.GName) (q_rc : _root_.Iris.Qp),
    refMutReg rmid (rcid, a_rc, cid_f, cid_v, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_rc, γt, q_rc) ∗
    refCellRdReg rcid γ_rd ∗
    (γ_rd ↪◯MAP[rmid]{.own (1 : _root_.Iris.Qp).half} ((1 : _root_.Iris.Qp), LLBC.Val.lit (.int 0))) ∗
    _root_.Iris.CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_f) γ_sh_f
      (LLBC.Iris.P_pcell a_rc .int cid_f γ_sh_f) ∗
    _root_.Iris.CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_v) γ_sh_v
      (LLBC.Iris.P_pcell (a_rc.shift 1) τ cid_v γ_sh_v) ∗
    _root_.Iris.CancelableInvariant.cinv ((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ rcid) γ_rc
      (P_refcell3 τ (LLBC.Iris.evalTySem LLBC.Iris.LLBCGS.adtEnv τ) γt rcid γ_rd γ_pk γ_sh_f γ_rc cid_f cid_v)

def refCell3MagicSpec {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [RefMutGpreS GF] (_γt : LLBC.ThreadId) (c : SpecCall) :
    Option (HoareMagicSpec GF SpecE c) :=
  if c.domain = "refcell3" then
    if c.op = "new" then
      match c with
      | ⟨_, _, [hv_x], some (_, .bot τ), .data (.adt n .nat)⟩ =>
        if n = "RefCell" then
          some
            { Idx := LLBCSharp.DataVal
              Pre := fun hv => iprop(⌜hv = hv_x ∧ LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝)
              Post := fun hv res => iprop(∃ rcid : _root_.Iris.GName,
                ⌜res = rcid⌝ ∗ refCell3Model rcid (1 : _root_.Iris.Qp).half (hv, 0)) }
        else none
      | _ => none
    else if c.op = "into_inner" then
      match c with
      | ⟨_, _, [.adt n (.nat rcid)], some (_, .bot τ), .data dt⟩ =>
        if n = "RefCell" then
          some
            { Idx := Sum LLBCSharp.DataVal (Nat × LLBCSharp.DataVal)
              Pre := fun
                | .inl hv => iprop(⌜dt = eraseTyData (toSymbolicTy τ) ∧
                    LLBCSharp.DataValHasTy hv dt⌝ ∗ refCell3Model rcid (1 : _root_.Iris.Qp).half (hv, 0))
                | .inr (rmid, hv) => iprop(⌜dt = eraseTyData (toSymbolicTy τ) ∧
                    LLBCSharp.DataValHasTy hv dt⌝ ∗ refMutModel rmid (1 : _root_.Iris.Qp).half hv ∗
                    refMutGuardCinvTok τ _γt rcid rmid)
              Post := fun
                | .inl hv, res => iprop(⌜toDataValD dt res = hv⌝)
                | .inr (_, hv), res => iprop(⌜toDataValD dt res = hv⌝) }
        else none
      | _ => none
    else if c.op = "mut_enter" then
      match c with
      | ⟨_, _, [.adt n (.nat rcid)], some (_, .bot τ), .optData dt⟩ =>
        if n = "RefCell" then
          some
            { Idx := LLBCSharp.DataVal
              Pre := fun hv => iprop(⌜dt = eraseTyData (toSymbolicTy τ) ∧
                  LLBCSharp.DataValHasTy hv dt⌝ ∗ refCell3Model rcid (1 : _root_.Iris.Qp).half (hv, 0))
              Post := fun hv res =>
                match res with
                | none => iprop(False)
                | some z => iprop(⌜toDataValD dt z = hv⌝) }
        else none
      | _ => none
    else if c.op = "mut_exit" then
      match c with
      | ⟨_, _, [.adt n (.nat rcid), hv_new], some (_, .bot τ), .data .unit⟩ =>
        if n = "RefCell" then
          some
            { Idx := Unit
              Pre := fun _ => iprop(⌜LLBCSharp.DataValHasTy hv_new (eraseTyData (toSymbolicTy τ))⌝)
              Post := fun _ _ => iprop(refCell3Model rcid (1 : _root_.Iris.Qp).half (hv_new, 0)) }
        else none
      | _ => none
    else none
  else none

def refMutMagicSpec {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [RefMutGpreS GF] (γt : LLBC.ThreadId) (c : SpecCall) :
    Option (HoareMagicSpec GF SpecE c) :=
  if c.domain = "refmut" then
    if c.op = "new" then
      match c with
      | ⟨_, _, [.adt n_rc (.nat rcid), hv], some (_, .bot τ),
          .data (.adt n_rm (.prod .nat .nat))⟩ =>
        if n_rc = "RefCell" ∧ n_rm = "RefMut" then
          some
            { Idx := Unit
              Pre := fun _ => iprop(True)
              Post := fun _ (p : Nat × Nat) =>
                iprop(⌜p.1 = rcid⌝ ∗ refMutModel p.2 (1 : _root_.Iris.Qp).half hv ∗
                  refMutGuardCinvTok τ γt rcid p.2) }
        else none
      | _ => none
    else if c.op = "mut_enter" then
      match c with
      | ⟨_, _, [.adt n_rm (.prod (.nat _rcid) (.nat rmid))], some (_, .bot _τ), .data τ_D⟩ =>
        if n_rm = "RefMut" then
          some
            { Idx := LLBCSharp.DataVal
              Pre := fun hv => refMutModel rmid (1 : _root_.Iris.Qp).half hv
              Post := fun hv r => iprop(⌜LLBC.toDataValD τ_D r = hv⌝) }
        else none
      | _ => none
    else if c.op = "mut_exit" then
      match c with
      | ⟨_, _, [.adt n_rm (.prod (.nat _rcid) (.nat rmid)), hv_new], none, .data .unit⟩ =>
        if n_rm = "RefMut" then
          some
            { Idx := Unit
              Pre := fun _ => iprop(True)
              Post := fun _ _ => refMutModel rmid (1 : _root_.Iris.Qp).half hv_new }
        else none
      | _ => none
    else if c.op = "drop" then
      match c with
      | ⟨_, _, [.adt n_rm (.prod (.nat rcid) (.nat rmid))], some (_, .bot τ), .data τ_D⟩ =>
        if n_rm = "RefMut" then
          some
            { Idx := LLBCSharp.DataVal
              Pre := fun hv =>
                iprop(refMutModel rmid (1 : _root_.Iris.Qp).half hv ∗ refMutGuardCinvTok τ γt rcid rmid)
              Post := fun hv r => iprop(⌜LLBC.toDataValD τ_D r = hv⌝) }
        else none
      | _ => none
    else none
  else none

def refMutAllMagicSpecs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF]
    (γt : LLBC.ThreadId) : MagicSpecs GF SpecE :=
  MagicSpecs.ofDomains fun d =>
    if d = "refcell3" then MagicSpecs.ofHoare (refCell3MagicSpec γt)
    else if d = "refmut" then MagicSpecs.ofHoare (refMutMagicSpec γt)
    else MagicSpecs.empty

def HasRefMutMagicSpecs {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF]
    (MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE) : Prop :=
  ∀ (γt : LLBC.ThreadId) (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF),
    (c.domain = "refcell3" ∨ c.domain = "refmut") →
    (MSpecs γt).run c M Ψ ⊢ |={M}=> (refMutAllMagicSpecs γt).run c M Ψ

theorem hasRefMutMagicSpecs_self {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF] :
    HasRefMutMagicSpecs (refMutAllMagicSpecs (hlc := hlc) (GF := GF)) := by
  intro _ _ _ _ _; exact fupd_intro

def RefMutMagicSpecsIn {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF]
    (_γt : LLBC.ThreadId) (MSpec : MagicSpecs GF SpecE) : Prop :=
  ∀ (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF),
    (c.domain = "refcell3" ∨ c.domain = "refmut") →
    (refMutAllMagicSpecs _γt).run c M Ψ ⊢ MSpec.run c M Ψ

theorem refMutMagicSpecsIn_self {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF]
    (γt : LLBC.ThreadId) :
    RefMutMagicSpecsIn γt (refMutAllMagicSpecs (hlc := hlc) (GF := GF) γt) := by
  intro _ _ _ _; exact .rfl

theorem wpWith_refcell3_unpack {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF] {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    {γt : LLBC.ThreadId}
    (hm : HasRefMutMagicSpecs MSpecs)
    {M : CoPset} {Φ_panic : IProp GF}
    (op : String) (args : List DataVal) (ret : SpecRetShape) (extra : Option (Qp × LLBC.Val))
    (Φ : ret.TypeOf → IProp GF)
    (spec : HoareMagicSpec GF SpecE ⟨"refcell3", op, args, extra, ret⟩)
    (hspec : refCell3MagicSpec (hlc := hlc) (GF := GF) γt ⟨"refcell3", op, args, extra, ret⟩ = some spec) :
    wpWith (MSpecs γt) M Φ_panic (SpecE.call "refcell3" op args ret extra) Φ ⊢
      |={M}=> ∃ i : spec.Idx, spec.Pre i ∗
        (∀ x : ret.TypeOf, spec.Post i x -∗ |={M}=> Φ x) := by
  simp only [MagicSpecs.wpWith_specE_call]
  iintro Hrun
  imod (hm γt ⟨"refcell3", op, args, extra, ret⟩ M Φ (.inl rfl)) $$ Hrun with Hspec
  irevert Hspec
  simp [refMutAllMagicSpecs, MagicSpecs.ofDomains, MagicSpecs.ofHoare, hspec]
  iintro H
  iexact H

theorem wpWith_refmut_unpack {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF] {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    {γt : LLBC.ThreadId}
    (hm : HasRefMutMagicSpecs MSpecs)
    {M : CoPset} {Φ_panic : IProp GF}
    (op : String) (args : List DataVal) (ret : SpecRetShape) (extra : Option (Qp × LLBC.Val))
    (Φ : ret.TypeOf → IProp GF)
    (spec : HoareMagicSpec GF SpecE ⟨"refmut", op, args, extra, ret⟩)
    (hspec : refMutMagicSpec (hlc := hlc) (GF := GF) γt ⟨"refmut", op, args, extra, ret⟩ = some spec) :
    wpWith (MSpecs γt) M Φ_panic (SpecE.call "refmut" op args ret extra) Φ ⊢
      |={M}=> ∃ i : spec.Idx, spec.Pre i ∗
        (∀ x : ret.TypeOf, spec.Post i x -∗ |={M}=> Φ x) := by
  simp only [MagicSpecs.wpWith_specE_call]
  iintro Hrun
  imod (hm γt ⟨"refmut", op, args, extra, ret⟩ M Φ (.inr rfl)) $$ Hrun with Hspec
  irevert Hspec
  simp [refMutAllMagicSpecs, MagicSpecs.ofDomains, MagicSpecs.ofHoare, hspec]
  iintro H
  iexact H

private theorem hasRefMutMagicSpecs_of_gs_eq {hlc : HasLC} {GF : BundledGFunctors}
    {inst₁ inst₂ : LLBC.Iris.LLBCGS hlc GF} (h : inst₁ = inst₂)
    [invGS : _root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF]
    {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE} :
    @HasRefMutMagicSpecs hlc GF inst₁ invGS _ MSpecs →
    @HasRefMutMagicSpecs hlc GF inst₂ invGS _ MSpecs := by
  subst h; exact id

end SpecsAndModels

/-! ## Section 3b: `ExternFnBodySound` Proofs & High-Level ITree Trigger Specs -/

section BodySoundness

open LLBCSharp.IrisWP
open UnsafeAutomation
open _root_.Iris.ProgramLogic

private theorem eqUpToRegions_refMutSpec_eq_raw {s_llbc : LLBC.AdtSpec} {ρ : LLBC.RegionVar} {τ : LLBC.Ty}
    (h : LLBC.AdtSpec.EqUpToRegions s_llbc (refMutSpec ρ τ)) :
    ∃ (ρ_arg : LLBC.RegionVar) (τ' : LLBC.Ty),
      s_llbc = refMutSpec ρ_arg τ' ∧ LLBC.Ty.EqUpToRegions τ' τ := by
  rcases s_llbc with ⟨n, args, sz, mod, fl, rs, bms⟩
  cases h with
  | mk hlen hargs =>
    cases hargs with
    | cons hhd htl =>
      cases htl
      rcases rs with _ | ⟨ρ_arg, _ | _⟩ <;> simp at hlen
      exact ⟨ρ_arg, _, rfl, hhd⟩

private theorem singletonRdMap_delete (rmid : _root_.Iris.GName) :
    _root_.Iris.Std.PartialMap.delete (M := NatMapF) (singletonRdMap rmid) rmid =
      (_root_.Iris.Std.PartialMap.empty : NatMapF (_root_.Iris.Qp × LLBC.Val)) := by
  apply _root_.Iris.Std.LawfulPartialMap.equiv_iff_eq.mp
  intro k
  by_cases hk : k = rmid
  · subst hk
    rw [_root_.Iris.Std.LawfulPartialMap.get?_delete_eq (M := NatMapF) rfl,
      show (_root_.Iris.Std.PartialMap.empty : NatMapF (_root_.Iris.Qp × LLBC.Val)) = ∅ from rfl,
      _root_.Iris.Std.LawfulPartialMap.get?_empty (M := NatMapF)]
  · rw [_root_.Iris.Std.LawfulPartialMap.get?_delete_ne (M := NatMapF) (Ne.symm hk)]
    dsimp only [singletonRdMap]
    rw [_root_.Iris.Std.LawfulPartialMap.get?_insert_ne (M := NatMapF) (Ne.symm hk)]

private theorem singletonRdMap_get?_eq_none (rmid : _root_.Iris.GName) :
    _root_.Iris.Std.PartialMap.get? (M := NatMapF)
      (_root_.Iris.Std.PartialMap.empty : NatMapF (_root_.Iris.Qp × LLBC.Val)) rmid = none := by
  rw [show (_root_.Iris.Std.PartialMap.empty : NatMapF (_root_.Iris.Qp × LLBC.Val)) = ∅ from rfl,
    _root_.Iris.Std.LawfulPartialMap.get?_empty (M := NatMapF)]

private theorem refMutReg_agree_unpack {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [RefMutGpreS GF]
    {rmid : _root_.Iris.GName} {v₁ v₂ : RefMutRegVal} :
    ⊢@{IProp GF} refMutReg rmid v₁ -∗ refMutReg rmid v₂ -∗ ⌜v₁ = v₂⌝ :=
  refMutReg_agree

private theorem unpack_refMutGuardCinvTok {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [RefMutGpreS GF]
    {τ : LLBC.Ty} {γt : LLBC.ThreadId} {rcid rmid : _root_.Iris.GName} :
    refMutGuardCinvTok (GF := GF) τ γt rcid rmid ⊢
      ∃ (a_rc : PL.Addr) (cid_f cid_v : LLBC.CellId)
        (γ_rd γ_pk γ_sh_f γ_sh_v γ_rc : _root_.Iris.GName) (q_rc : _root_.Iris.Qp),
        refMutReg rmid (rcid, a_rc, cid_f, cid_v, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_rc, γt, q_rc) ∗
        refCellRdReg rcid γ_rd ∗
        (γ_rd ↪◯MAP[rmid]{.own (1 : _root_.Iris.Qp).half} ((1 : _root_.Iris.Qp), LLBC.Val.lit (.int 0))) ∗
        _root_.Iris.CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_f) γ_sh_f
          (LLBC.Iris.P_pcell a_rc .int cid_f γ_sh_f) ∗
        _root_.Iris.CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_v) γ_sh_v
          (LLBC.Iris.P_pcell (a_rc.shift 1) τ cid_v γ_sh_v) ∗
        _root_.Iris.CancelableInvariant.cinv ((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ rcid) γ_rc
          (P_refcell3 τ (LLBC.Iris.evalTySem LLBC.Iris.LLBCGS.adtEnv τ) γt rcid γ_rd γ_pk γ_sh_f γ_rc cid_f cid_v) := by
  unfold refMutGuardCinvTok
  iintro ⟨%a_rc, %cid_f, %cid_v, %γ_rd, %γ_pk, %γ_sh_f, %γ_sh_v, %γ_rc, %q_rc, H⟩
  iexists a_rc, cid_f, cid_v, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_rc, q_rc
  iexact H

private theorem half_add_half_eq_one : (1 : _root_.Iris.Qp).half + (1 : _root_.Iris.Qp).half = 1 :=
  _root_.Iris.Qp.half_add_half 1

/-! ### High-Level ITree Trigger Specs (`RefMutMagicSpecsIn`) -/

section TriggerSpecs

theorem wp_refcell3_new_core {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : RefMutMagicSpecsIn γt MSpec)
    (τ : LLBC.Ty) (x : eraseTy (toSymbolicTy τ))
    (E : CoPset) (Φ_panic : IProp GF) (Ψ : Nat → IProp GF) :
    ⊢@{IProp GF}
      ((∀ rcid : Nat, refCell3Model rcid (1 : _root_.Iris.Qp).half
          (toDataVal (toSymbolicTy τ) x, 0) -∗ |={E}=> Ψ rcid) -∗
        wpWith MSpec E Φ_panic (refcell3NewCore τ x) Ψ) := by
  iintro Hcont
  unfold refcell3NewCore
  rw [MagicSpecs.wpWith_specE_call (extra := some (1, .bot τ))]
  iapply (hm _ _ _ (.inl rfl))
  simp only [refMutAllMagicSpecs, MagicSpecs.ofDomains_run, ite_eq_left, MagicSpecs.ofHoare,
    refCell3MagicSpec]
  imodintro
  iexists (toDataVal (toSymbolicTy τ) x)
  isplitl []
  · ipureintro; exact ⟨rfl, toDataVal_hasTy _ _⟩
  · iintro %rcid ⟨%rcid', %hrc_eq, Hmod⟩
    subst hrc_eq
    iapply Hcont $$ Hmod

theorem wp_refcell3_into_inner_idle_core {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : RefMutMagicSpecsIn γt MSpec)
    (τ : LLBC.Ty) (rcid : Nat) (hv : LLBCSharp.DataVal)
    (hty : LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ)))
    (E : CoPset) (Φ_panic : IProp GF) (Ψ : eraseTy (toSymbolicTy τ) → IProp GF) :
    ⊢@{IProp GF}
      (refCell3Model rcid (1 : _root_.Iris.Qp).half (hv, 0) -∗
      (∀ y : eraseTy (toSymbolicTy τ),
        ⌜toDataVal (toSymbolicTy τ) y = hv⌝ -∗ |={E}=> Ψ y) -∗
      wpWith MSpec E Φ_panic (refcell3IntoInnerCore τ rcid) Ψ) := by
  iintro Hmod Hcont
  unfold refcell3IntoInnerCore
  rw [wpWith_bind_eq, MagicSpecs.wpWith_specE_call (extra := some (1, .bot τ))]
  iapply (hm _ _ _ (.inl rfl))
  simp [refMutAllMagicSpecs, MagicSpecs.ofDomains_run, MagicSpecs.ofHoare, refCell3MagicSpec]
  imodintro
  iexists (.inl hv)
  isplitl [Hmod]
  · dsimp only
    isplitl []
    · ipureintro; exact hty
    · iexact Hmod
  · iintro %z %hz_eq
    imodintro
    iapply Hcont
    ipureintro
    rw [toDataVal_dataToEraseTy, hz_eq]

theorem wp_refcell3_into_inner_leaked_core {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : RefMutMagicSpecsIn γt MSpec)
    (τ : LLBC.Ty) (rcid rmid : Nat) (hv : LLBCSharp.DataVal)
    (hty : LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ)))
    (E : CoPset) (Φ_panic : IProp GF) (Ψ : eraseTy (toSymbolicTy τ) → IProp GF) :
    ⊢@{IProp GF}
      (refMutModel rmid (1 : _root_.Iris.Qp).half hv -∗
      refMutGuardCinvTok τ γt rcid rmid -∗
      (∀ y : eraseTy (toSymbolicTy τ),
        ⌜toDataVal (toSymbolicTy τ) y = hv⌝ -∗ |={E}=> Ψ y) -∗
      wpWith MSpec E Φ_panic (refcell3IntoInnerCore τ rcid) Ψ) := by
  iintro Hmod Htok Hcont
  unfold refcell3IntoInnerCore
  rw [wpWith_bind_eq, MagicSpecs.wpWith_specE_call (extra := some (1, .bot τ))]
  iapply (hm _ _ _ (.inl rfl))
  simp [refMutAllMagicSpecs, MagicSpecs.ofDomains_run, MagicSpecs.ofHoare, refCell3MagicSpec]
  imodintro
  iexists (.inr (rmid, hv))
  isplitl [Hmod Htok]
  · dsimp only
    isplitl []
    · ipureintro; exact hty
    · iframe Hmod Htok
  · iintro %z %hz_eq
    imodintro
    iapply Hcont
    ipureintro
    rw [toDataVal_dataToEraseTy, hz_eq]

theorem wp_refcell3_borrow_mut_core {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : RefMutMagicSpecsIn γt MSpec)
    (τ : LLBC.Ty) (rcid : Nat) (hv : LLBCSharp.DataVal)
    (hty : LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ)))
    (E : CoPset) (Φ_panic : IProp GF) (Ψ : (Nat × Nat) → IProp GF) :
    ⊢@{IProp GF}
      (refCell3Model rcid (1 : _root_.Iris.Qp).half (hv, 0) -∗
      (∀ p : Nat × Nat,
        ⌜p.1 = rcid⌝ -∗
        refMutModel p.2 (1 : _root_.Iris.Qp).half hv -∗
        refMutGuardCinvTok τ γt rcid p.2 -∗ |={E}=> Ψ p) -∗
      wpWith MSpec E Φ_panic (refcell3BorrowMutCore τ rcid) Ψ) := by
  iintro Hmod Hcont
  unfold refcell3BorrowMutCore
  rw [wpWith_bind_eq, MagicSpecs.wpWith_specE_call (extra := some (1, .bot τ))]
  iapply (hm _ _ _ (.inl rfl))
  simp [refMutAllMagicSpecs, MagicSpecs.ofDomains_run, MagicSpecs.ofHoare, refCell3MagicSpec]
  imodintro
  iexists hv
  isplitl [Hmod]
  · isplitl []
    · ipureintro; exact hty
    · iexact Hmod
  · iintro %opt_z Hopt
    cases opt_z with
    | none => iexfalso; iexact Hopt
    | some z =>
      irevert Hopt
      iintro %hz_eq
      dsimp only
      rw [hz_eq, MagicSpecs.wpWith_specE_call (extra := some (1, .bot τ))]
      iapply (hm _ _ _ (.inr rfl))
      simp [refMutAllMagicSpecs, MagicSpecs.ofDomains_run, MagicSpecs.ofHoare, refMutMagicSpec]
      imodintro
      iexists ()
      isplitl []; · ipureintro; trivial
      · iintro %p ⟨%hp1, Hrm_mod, Htok⟩
        ispecialize Hcont $$ %p
        iapply Hcont $$ [] Hrm_mod Htok
        ipureintro; exact hp1

theorem wp_refmut_deref_mut_core {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : RefMutMagicSpecsIn γt MSpec)
    (τ : LLBC.Ty) (rcid rmid : Nat) (hv : LLBCSharp.DataVal)
    (E : CoPset) (Φ_panic : IProp GF)
    (Ψ : (eraseTy (toSymbolicTy τ) ×
      EraseBackClosure SpecE [eraseTyData (toSymbolicTy τ)] [.adt "RefMut" (.prod .nat .nat)] ×
      EraseBackClosure SpecE [] [] ×
      EraseBackClosure SpecE [] []) → IProp GF) :
    ⊢@{IProp GF}
      (refMutModel rmid (1 : _root_.Iris.Qp).half hv -∗
      (∀ y : eraseTy (toSymbolicTy τ),
        ⌜toDataVal (toSymbolicTy τ) y = hv⌝ -∗
        (∀ (x_new : eraseDataTy (eraseTyData (toSymbolicTy τ)))
            (Ψ_b : (Nat × Nat) → IProp GF),
          (refMutModel rmid (1 : _root_.Iris.Qp).half
            (toDataValD (eraseTyData (toSymbolicTy τ)) x_new) -∗ |={E}=> Ψ_b (rcid, rmid)) -∗
          wpWith MSpec E Φ_panic
            (ITree.bind (SpecE.call "refmut" "mut_exit"
                [.adt "RefMut" (.prod (.nat rcid) (.nat rmid)),
                 toDataValD (eraseTyData (toSymbolicTy τ)) x_new]
                (.data .unit) none) fun _ => .ret (rcid, rmid)) Ψ_b) -∗
        |={E}=> Ψ (y,
          (fun x_new =>
            ITree.bind (SpecE.call "refmut" "mut_exit"
                [.adt "RefMut" (.prod (.nat rcid) (.nat rmid)),
                 toDataValD (eraseTyData (toSymbolicTy τ)) x_new]
                (.data .unit) none) fun _ => .ret (rcid, rmid)),
          fun _ => .ret (), fun _ => .ret ())) -∗
      wpWith MSpec E Φ_panic (refmutDerefMutCore τ (rcid, rmid)) Ψ) := by
  iintro Hmod Hcont
  unfold refmutDerefMutCore
  rw [wpWith_bind_eq, MagicSpecs.wpWith_specE_call (extra := some (1, .bot τ))]
  iapply (hm _ _ _ (.inr rfl))
  simp [refMutAllMagicSpecs, MagicSpecs.ofDomains_run, MagicSpecs.ofHoare, refMutMagicSpec]
  imodintro
  iexists hv
  isplitl [Hmod]; · iexact Hmod
  iintro %z_cur %hz_eq
  imodintro
  iapply Hcont
  · ipureintro; rw [toDataVal_dataToEraseTy, hz_eq]
  · iintro %x_new %Ψ_b HΨb
    rw [wpWith_bind_eq, MagicSpecs.wpWith_specE_call (extra := none)]
    iapply (hm _ _ _ (.inr rfl))
    simp [refMutAllMagicSpecs, MagicSpecs.ofDomains_run, MagicSpecs.ofHoare, refMutMagicSpec]
    imodintro
    iexists ()
    isplitl []; · ipureintro; trivial
    · iintro %_ Hmod_new
      imodintro
      iapply HΨb $$ Hmod_new

theorem wp_refmut_drop_core {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : RefMutMagicSpecsIn γt MSpec)
    (τ : LLBC.Ty) (rcid rmid : Nat) (hv : LLBCSharp.DataVal)
    (hty : LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ)))
    (E : CoPset) (Φ_panic : IProp GF) (Ψ : Unit → IProp GF) :
    ⊢@{IProp GF}
      (refMutModel rmid (1 : _root_.Iris.Qp).half hv -∗
      refMutGuardCinvTok τ γt rcid rmid -∗
      (refCell3Model rcid (1 : _root_.Iris.Qp).half (hv, 0) -∗ |={E}=> Ψ ()) -∗
      wpWith MSpec E Φ_panic (refmutDropCore τ (rcid, rmid)) Ψ) := by
  iintro Hmod Htok Hcont
  unfold refmutDropCore
  rw [wpWith_bind_eq, MagicSpecs.wpWith_specE_call (extra := some (1, .bot τ))]
  iapply (hm _ _ _ (.inr rfl))
  simp [refMutAllMagicSpecs, MagicSpecs.ofDomains_run, MagicSpecs.ofHoare, refMutMagicSpec]
  imodintro
  iexists hv
  isplitl [Hmod Htok]; · iframe Hmod Htok
  iintro %z_cur %hz_eq
  rw [hz_eq, MagicSpecs.wpWith_specE_call (extra := some (1, .bot τ))]
  iapply (hm _ _ _ (.inl rfl))
  simp [refMutAllMagicSpecs, MagicSpecs.ofDomains_run, MagicSpecs.ofHoare, refCell3MagicSpec]
  imodintro
  iexists ()
  isplitl []; · ipureintro; exact hty
  · iintro %u Hrc_mod
    cases u
    iapply Hcont $$ Hrc_mod

end TriggerSpecs

/-! ### `refcell_new` & `refcell_into_inner` Soundness -/

theorem refcell3New_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF] [RefMutGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hadt : HasRefMutAdtEnv (hlc := hlc) (GF := GF) lp.adtEnv)
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    {name : String} (hfind_sem : lp.fnEnv name = some (refcell3NewExternOf τ name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasRefMutMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (refcell3NewExternOf τ name) := by
  intro _ hm
  refine externFnBodySound_unary_plain' (ef := refcell3NewExternOf τ name)
    (fLean := refcell3NewFnOf τ name) hfind_sem rfl rfl hnb rfl ?_
  intro instGS γt E hsub i _ hi_fd x vs_in v_arg_llbc _ _ _ _
    hplain_in calleeEnv b_x localBlocks' retBlock hlen_lb henv
  letI := instGS
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' := hasRefMutMagicSpecs_of_gs_eq (hlc := hlc) (GF := GF) rfl hm
  unpack_callee_frame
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
  imod (LLBC.Iris.pcell_alloc (GF := GF) [.lit (.int 0)]) with ⟨%cid_f, Hauth_f, Hfrag_f, Hpark_f⟩
  imod (LLBC.Iris.pcell_alloc (GF := GF) vs_in) with ⟨%cid_v, Hauth_v, Hfrag_v, Hpark_v⟩
  imod (_root_.Iris.ghost_map_alloc_empty (K := _root_.Iris.GName)
      (V := _root_.Iris.Qp × LLBC.Val) (H := NatMapF)) with ⟨%γ_rd, Hmap⟩
  imod (refCellPark_alloc (GF := GF)) with ⟨%γ_pk, Hpk⟩
  imod (refCell3State_alloc (GF := GF) γ_rd (toDataVal (toSymbolicTy τ) x, 0)) with
    ⟨%rcid, #HrdReg, Hm1, Hm2⟩
  irevert Hwp
  erw [cast_eq]
  dsimp only [refcell3NewFnOf]
  have hret_eq : Nat =
      LLBCSharp.EraseReturn (E := SpecE) (refcellNewSigOf τ name).toSymbolicStub := by
    simp [LLBCSharp.EraseReturn, refcellNewSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows,
      hasMutBorrows_eq_false_of_hasBorrows_false hnb,
      LLBCSharp.eraseTy, LLBC.AdtSpec.model, LLBC.ModelTy.LeanTy, refCellSpec]
  erw [wpWith_cast_ret _ hret_eq]
  dsimp only [refcell3NewCore]
  iintro Hwp
  imod (wpWith_refcell3_unpack hm'
      "new" [toDataVal (toSymbolicTy τ) x] (.data (.adt "RefCell" .nat)) (some (1, .bot τ)) _
      { Idx := DataVal,
        Pre := fun hv => iprop(⌜hv = toDataVal (toSymbolicTy τ) x ∧
          DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝),
        Post := fun hv res => iprop(∃ rcid' : _root_.Iris.GName,
          ⌜res = rcid'⌝ ∗ refCell3Model rcid' (1 : _root_.Iris.Qp).half (hv, 0)) }
      (by simp [refCell3MagicSpec]))
      $$ Hwp with ⟨%hv_idx, ⟨%hhv_eq, _⟩, Hpost⟩
  subst hhv_eq
  ispecialize Hpost $$ %rcid [Hm2]
  · iexists rcid; isplitl []; · ipureintro; rfl
    · iexact Hm2
  imod Hpost with HΨ
  imodintro
  iapply LLBC.Iris.lwp_of_wp
  iapply (wp_refcell_new_pl_body (st := st) (E := E) (sz := τ.sizeof) (vs_x := vs_in)
    (Φ := funSpecPost γt E i) τ.sizeof_pos hlen_vs h_x h_ret) $$ Hret_sz Hret_sl [Hbx_sz Hbx_sl]
  · rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, hlen_vs]; iframe Hbx_sz Hbx_sl
  iintro !>
  have hnb_mut := hasMutBorrows_eq_false_of_hasBorrows_false hnb
  have hsz_sym := toSymbolicTy_sizeof_eq τ
  let ownAux : LLBC.ModelVal := .prod (.nat cid_f) (.prod (.nat cid_v) (.prod (.nat γ_rd) (.nat γ_pk)))
  let v_ret_llbc : LLBC.Val := .adt (refCellSpec τ) (.nat rcid) ownAux (.lit (.int 0) :: vs_in)
  have hplain_ret : OwnPlainValTy (.adt (refCellSpec τ)) v_ret_llbc (.adt "RefCell" (.nat rcid)) := by
    refine OwnPlainValTy.adt (s := refCellSpec τ) (mv := .nat rcid) (ownAux := ownAux)
      (vs := .lit (.int 0) :: vs_in) (.nat rcid) ?_
    simp [refCellSpec_sizeof, hlen_vs]; omega
  have htm_ret : TyMatchesLLBC i.fd.retTy v_ret_llbc (.adt "RefCell" (.nat rcid)) := by
    rw [hi_fd]
    refine .plain ?_ hplain_ret
    simp only [refcellNewSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, LLBCSharp.Ty.hasBorrows,
      LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows, refCellSpec, Bool.or_false,
      List.isEmpty_nil]
    rw [← LLBCSharp.toSymbolicTy_hasBorrows]; exact hnb
  have hno_mut_sig : i.fd.hasMutSignature = Bool.false := by
    have hm_any := fun R => llbcTy_hasMutBorrowsIn_false_of_sym hnb R
    simp [hi_fd, refcellNewSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
      LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows, LLBC.AdtSpec.hasMutBorrowsIn,
      LLBC.TyList.hasMutBorrowsIn, refCellSpec, hm_any, hnb_mut]
  have hlen_vs_ret : (.lit (.int 0) :: vs_in : PL.PLVal).length = i.fd.retTy.sizeof := by
    simp [hi_fd, refcellNewSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
      LLBCSharp.Ty.sizeof, refCellSpec_sizeof, hlen_vs]; omega
  have hlen_v_ret : v_ret_llbc.sizeof = i.fd.retTy.sizeof := by
    rw [hi_fd]
    simp [v_ret_llbc, LLBC.Val.sizeof, refcellNewSigOf, LLBC.FunSig.toSymbolicStub,
      toSymbolicTy, LLBCSharp.Ty.sizeof, refCellSpec_sizeof]
  iapply (extern_post_plain v_ret_llbc (.adt "RefCell" (.nat rcid)) hno_mut_sig hlen_vs_ret
    htm_ret.isLLBC htm_ret.hasOuterLoan_false hlen_v_ret htm_ret
    (by simp [hi_fd, refcellNewSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, llbcShrLeaves]))
      $$ [Hown_eval Hauth_f Hfrag_f Hpark_f Hauth_v Hfrag_v Hpark_v Hmap Hm1 Hpk] [HΨ] []
  · unfold LLBC.Iris.ownVal
    isplitl []
    · unfold LLBC.Iris.HasValConcretizes
      ipureintro
      refine ⟨rfl, ?_⟩
      simp [refCellSpec_sizeof, hlen_vs]; omega
    · unfold LLBC.Iris.ownValCellsNoAddr
      erw [hadt.1 τ]
      isplitl []
      · ipureintro; simp [refCellSpec_sizeof, hlen_vs]; omega
      dsimp only [refCell3SemAdtEntry, refCell3AdtOwn]
      iexists rcid, γ_rd, γ_pk, cid_f, cid_v, v_arg_llbc, (toDataVal (toSymbolicTy τ) x),
        0, none, [.lit (.int 0)], vs_in
      isplitl []
      · ipureintro
        refine ⟨rfl, rfl, rfl, rfl, hlen_vs, hplain_llbc, ?_, rfl⟩
        intro hsend
        exact LLBC.Iris.evalTySem_send hsend
      iframe HrdReg Hauth_f
      isplitl [Hpark_f]; · iexists 1; iexact Hpark_f
      iframe Hfrag_f Hauth_v
      isplitl [Hpark_v]; · iexists 1; iexact Hpark_v
      isplitl [Hfrag_v Hown_eval]
      · unfold cellInnerPerm; iexists vs_in
        iframe Hfrag_v
        iexact Hown_eval
      iframe Hm1
      isplitl [Hmap]
      · unfold refCell3RdToken; iexact Hmap
      iexists 1; iexact Hpk
  · imodintro
    have hwrap := wrapReturnData_eq_of_noRegions (E := SpecE) (refcellNewSigOf τ name).toSymbolicStub rfl rcid
    dsimp only [refcellNewSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, toDataVal,
      LLBC.toModelVal, LLBC.AdtSpec.model, LLBC.AdtSpec.name, refCellSpec] at hwrap
    irevert HΨ; erw [hwrap]; iintro $
  · rw [hi_fd]
    have hreg_nil : (refcellNewSigOf τ name).toSymbolicStub.regions = [] := rfl
    rw [hreg_nil, List.map_nil, List.zip_nil_left]
    iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial

theorem refcell3IntoInner_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF] [RefMutGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hadt : HasRefMutAdtEnv (hlc := hlc) (GF := GF) lp.adtEnv)
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    {name : String} (hfind_sem : lp.fnEnv name = some (refcell3IntoInnerExternOf τ name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasRefMutMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (refcell3IntoInnerExternOf τ name) := by
  intro _ hm
  refine externFnBodySound_unary_plain' (ef := refcell3IntoInnerExternOf τ name)
    (fLean := refcell3IntoInnerFnOf τ name) hfind_sem rfl rfl
    (by simpa [toSymbolicTy, LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows,
      LLBC.TyList.hasBorrows, refCellSpec, LLBCSharp.toSymbolicTy_hasBorrows] using hnb)
    rfl ?_
  intro instGS γt E hsub i _ hi_fd x vs_in v_arg_llbc _ _ hhvs_eq _
    hplain_in calleeEnv b_r localBlocks' retBlock hlen_lb henv
  letI := instGS
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' := hasRefMutMagicSpecs_of_gs_eq (hlc := hlc) (GF := GF) rfl hm
  unpack_callee_frame
  dsimp only [toSymbolicTy, toDataVal] at hplain_in hhvs_eq
  obtain ⟨mv_in, ownAux_in, vs_in', rfl, hhv_eq, hmv_in, hlen_in⟩ :=
    OwnPlainValTy.inv_adt hplain_in
  dsimp only [refCellSpec] at hmv_in
  let rcid_x : Nat := x
  have hrcid_eq : mv_in = .nat rcid_x := by
    cases hmv_in with
    | nat n =>
      dsimp only [LLBC.toModelVal, LLBC.AdtSpec.model, refCellSpec] at hhv_eq
      injection hhv_eq with _ heq
      injection heq with heq'
      change x = n at heq'
      dsimp only [rcid_x]
      rw [heq']
  subst hrcid_eq
  iintro #Hprog #Hall Hown_in Hwp Hret_sz Hret_sl Hbr_sz Hbr_sl _
  iclear Hprog Hall
  have hadt_own :
      LLBC.Iris.ownVal (GF := GF) γt (.adt (refCellSpec τ) (.nat rcid_x) ownAux_in vs_in') vs_in ⊢
        ⌜vs_in = vs_in'⌝ ∗ refCell3AdtOwn τ (LLBC.Iris.evalTySem lp.adtEnv τ) γt (.nat rcid_x) ownAux_in vs_in' := by
    unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
    erw [hadt.1 τ]
    dsimp only [refCell3SemAdtEntry]
    iintro ⟨⟨%hvs, _⟩, ⟨_, Hadt⟩⟩
    isplitl []; · ipureintro; exact hvs
    · iexact Hadt
  icases hadt_own $$ Hown_in with ⟨%hvs_eq, Hadt⟩
  subst hvs_eq
  irevert Hadt
  unfold refCell3AdtOwn
  iintro ⟨%rcid, %γ_rd, %γ_pk, %cid_f, %cid_v, %v_out, %hv_out, %flag, %optRmid, %vs_f, %vs_v,
    ⟨%hr_eq, _, %hvs_app, %hvs_f, %hlen_v, %hplain_out, _, %hopt_flag⟩,
    #HrdReg, _, _, _, Hauth_v, _, Hinner, Hm_rc, Hrd_tok, _⟩
  injection hr_eq with hrcid_eq
  subst hrcid_eq
  subst hvs_f hvs_app
  irevert Hinner
  unfold cellInnerPerm
  iintro ⟨%vs_p, Hfrag_v, Hown_out⟩
  icases LLBC.Iris.pcellAuth_frag_agree $$ Hauth_v Hfrag_v with %heq_vp
  injection heq_vp with heq_vp'; subst heq_vp'
  have hlen_full : ([PL.Cell.lit (.int flag)] ++ vs_v).length = 1 + τ.sizeof := by
    simp [hlen_v]; omega
  irevert Hbr_sz; rw [hlen_full]; iintro Hbr_sz
  iapply LLBC.Iris.fupd_lwp
  irevert Hwp
  erw [cast_eq]
  dsimp only [refcell3IntoInnerFnOf]
  have hret_eq : eraseTy (toSymbolicTy τ) =
      LLBCSharp.EraseReturn (E := SpecE) (refcellIntoInnerSigOf τ name).toSymbolicStub := by
    simp [LLBCSharp.EraseReturn, refcellIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows,
      hasMutBorrows_eq_false_of_hasBorrows_false hnb]
  erw [wpWith_cast_ret _ hret_eq]
  dsimp only [refcell3IntoInnerCore]
  rw [wpWith_bind_eq]
  iintro Hwp
  imod (wpWith_refcell3_unpack hm'
      "into_inner" [.adt "RefCell" (.nat x)] (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)) _
      { Idx := Sum DataVal (Nat × DataVal),
        Pre := fun
          | .inl hv => iprop(⌜eraseTyData (toSymbolicTy τ) = eraseTyData (toSymbolicTy τ) ∧
              DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ ∗
              refCell3Model x (1 : _root_.Iris.Qp).half (hv, 0))
          | .inr (rmid, hv) => iprop(⌜eraseTyData (toSymbolicTy τ) = eraseTyData (toSymbolicTy τ) ∧
              DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ ∗
              refMutModel rmid (1 : _root_.Iris.Qp).half hv ∗
              refMutGuardCinvTok τ γt x rmid),
        Post := fun
          | .inl hv, res => iprop(⌜toDataValD (eraseTyData (toSymbolicTy τ)) res = hv⌝)
          | .inr (_, hv), res => iprop(⌜toDataValD (eraseTyData (toSymbolicTy τ)) res = hv⌝) }
      (by
        simp [refCell3MagicSpec]
        exact ⟨funext fun s => by cases s <;> rfl,
          funext fun s => funext fun _ => by cases s <;> rfl⟩))
      $$ Hwp with ⟨%idx, Hpre, Hpost⟩
  have hplain_sym : OwnPlainValTy (toSymbolicTy τ) v_out hv_out := by
    apply OwnPlainValTy.to_llbc.mpr; simpa [toLLBCTy_toSymbolicTy] using hplain_out
  obtain ⟨z_out, hz_out⟩ := exists_of_dataValHasTy hplain_sym.valHasType
  ihave %hhv_eq' : ⌜hv_out = match idx with | .inl hv => hv | .inr (_, hv) => hv⌝ $$ [Hpre Hrd_tok Hm_rc]
  · cases idx with
    | inl hv_s =>
      icases Hpre with ⟨_, Hm_s⟩
      icases refCell3Model_agree $$ Hm_rc Hm_s with %heq_m
      injection heq_m with heq_hv _
      ipureintro; exact heq_hv
    | inr p =>
      rcases p with ⟨rmid_s, hv_s⟩
      icases Hpre with ⟨_, Hm_s, Htok⟩
      irevert Htok
      unfold refMutGuardCinvTok
      iintro ⟨%_, %_, %_, %γ_rd', %_, %_, %_, %_, %_, _, HrdReg', Hrm_frag', -, -, -⟩
      icases refCellRdReg_agree $$ HrdReg HrdReg' with %hγ_rd
      subst hγ_rd
      cases optRmid with
      | none =>
        irevert Hrd_tok; unfold refCell3RdToken; iintro Hmap_e
        icases _root_.Iris.ghost_map_lookup $$ Hmap_e Hrm_frag' with %hlook
        rw [singletonRdMap_get?_eq_none] at hlook
        cases hlook
      | some rmid_l =>
        irevert Hrd_tok; unfold refCell3RdToken; iintro ⟨Hmap_s, Hm_l⟩
        icases _root_.Iris.ghost_map_lookup $$ Hmap_s Hrm_frag' with %hlook
        obtain ⟨hrm_eq, _⟩ := singletonRdMap_get?_eq_some hlook
        subst hrm_eq
        icases refMutModel_agree $$ Hm_l Hm_s with %heq_rm
        ipureintro; exact heq_rm
  ispecialize Hpost $$ %z_out []
  · cases idx with
    | inl hv_s => dsimp only at hhv_eq'; rw [← hhv_eq']; ipureintro; exact hz_out
    | inr p => rcases p with ⟨rmid_s, hv_s⟩; dsimp only at hhv_eq'; rw [← hhv_eq']; ipureintro; exact hz_out
  imod Hpost with Hcont
  irevert Hcont; rw [wpWith_ret]; iintro Hfupd_Ψ
  imod Hfupd_Ψ with HΨ
  imodintro
  iapply LLBC.Iris.lwp_of_wp
  iapply (wp_refcell_into_inner_pl_body (st := st) (E := E) (sz := τ.sizeof)
    (flag := .lit (.int flag)) (vs_v := vs_v) (Φ := funSpecPost γt E i)
    τ.sizeof_pos hlen_v h_r h_ret) $$ Hret_sz Hret_sl [Hbr_sz Hbr_sl]
  · rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil,
      show (PL.Cell.lit (.int flag) :: vs_v).length = 1 + τ.sizeof by simp [hlen_v]; omega,
      show PL.Cell.lit (.int flag) :: vs_v = [PL.Cell.lit (.int flag)] ++ vs_v from rfl]
    iframe Hbr_sz Hbr_sl
  iintro !>
  have hnb_mut := hasMutBorrows_eq_false_of_hasBorrows_false hnb
  have hsz_sym := toSymbolicTy_sizeof_eq τ
  have htm_ret : TyMatchesLLBC i.fd.retTy v_out hv_out := by
    rw [hi_fd]; exact .plain hnb hplain_sym
  have hno_mut_sig : i.fd.hasMutSignature = Bool.false := by
    have hm_any := fun R => llbcTy_hasMutBorrowsIn_false_of_sym hnb R
    simp [hi_fd, refcellIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
      LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows, LLBC.AdtSpec.hasMutBorrowsIn,
      LLBC.TyList.hasMutBorrowsIn, refCellSpec, hm_any, hnb_mut]
  have hlen_vs_ret : vs_v.length = i.fd.retTy.sizeof := by
    simpa [hi_fd, refcellIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      toSymbolicTy_sizeof_eq] using hlen_v
  have hv_sz : v_out.sizeof = i.fd.retTy.sizeof := by
    have h1 := hplain_sym.sizeof_eq
    simpa [hi_fd, refcellIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy] using h1
  iapply (extern_post_plain v_out hv_out hno_mut_sig hlen_vs_ret
    htm_ret.isLLBC htm_ret.hasOuterLoan_false hv_sz htm_ret
    (by rw [hi_fd]; exact LLBCSharp.IrisWP.llbcShrLeaves_eq_nil_of_hasBorrows_false hnb _ _))
      $$ [Hown_out] [HΨ] []
  · iapply (LLBC.Iris.evalTySem_own_iff_ownVal hplain_out).mp $$ Hown_out
  · imodintro
    have hwrap := wrapReturnData_eq_of_noRegions (E := SpecE) (refcellIntoInnerSigOf τ name).toSymbolicStub rfl
      (dataToEraseTy (toSymbolicTy τ) z_out)
    dsimp only [refcellIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy] at hwrap
    rw [toDataVal_dataToEraseTy, hz_out] at hwrap
    irevert HΨ; erw [hwrap]; iintro $
  · rw [hi_fd]
    have hreg_nil : (refcellIntoInnerSigOf τ name).toSymbolicStub.regions = [] := rfl
    rw [hreg_nil, List.map_nil, List.zip_nil_left]
    iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial

/-! ### `EqUpToRegions` Rigid-Type Helper -/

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

/-! ### `refcell_borrow_mut` Soundness -/

private theorem refcell3_cas_step {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [RefMutGpreS GF]
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF)
    (γt : LLBC.ThreadId) (rcid γ_rd γ_pk γ_sh_f γ_sh_v γ_rc : _root_.Iris.GName)
    (a_rc : PL.Addr) (cid_f cid_v : LLBC.CellId) (q : _root_.Iris.Qp)
    (hv_orig : LLBCSharp.DataVal) :
    ⊢@{IProp GF}
      _root_.Iris.CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_f) γ_sh_f
        (LLBC.Iris.P_pcell a_rc .int cid_f γ_sh_f) -∗
      _root_.Iris.CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_v) γ_sh_v
        (LLBC.Iris.P_pcell (a_rc.shift 1) τ cid_v γ_sh_v) -∗
      _root_.Iris.CancelableInvariant.cinv ((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ rcid) γ_rc
        (P_refcell3 τ I_T γt rcid γ_rd γ_pk γ_sh_f γ_rc cid_f cid_v) -∗
      _root_.Iris.CancelableInvariant.own γ_sh_f q -∗
      _root_.Iris.CancelableInvariant.own γ_sh_v q -∗
      _root_.Iris.CancelableInvariant.own γ_rc q -∗
      refCell3Model rcid (1 : _root_.Iris.Qp).half (hv_orig, 0) -∗
      WP (PL.Iris.Expr.cas (.val (.val [.ptr a_rc]))
          (.val (.val [.lit (.int 0)])) (.val (.val [.lit (.int (-1))]))) @ st; E
        [{ fun rv => iprop(⌜rv = .val [.true]⌝ ∗
            ∃ (rmid : _root_.Iris.GName) (v_v : LLBC.Val) (vs_v : PL.PLVal),
              ⌜LLBC.OwnPlainValTyLLBC τ v_v hv_orig ∧ vs_v.length = τ.sizeof⌝ ∗
              refMutReg rmid (rcid, a_rc, cid_f, cid_v, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_rc, γt, q) ∗
              ((a_rc.shift 1) ↦slice{.own 1} vs_v) ∗
              I_T.own γt v_v vs_v ∗
              refCell3Model rcid (1 : _root_.Iris.Qp).half (hv_orig, -1) ∗
              refMutModel rmid (1 : _root_.Iris.Qp).half hv_orig ∗
              refMutModel rmid (1 : _root_.Iris.Qp).half hv_orig ∗
              (γ_rd ↪◯MAP[rmid]{.own (1 : _root_.Iris.Qp).half} ((1 : _root_.Iris.Qp), LLBC.Val.lit (.int 0))) ∗
              (γ_rd ↪◯MAP[rmid]{.own (1 : _root_.Iris.Qp).half} ((1 : _root_.Iris.Qp), LLBC.Val.lit (.int 0))) ∗
              LLBC.Iris.pcellFrag cid_v none ∗
              refCellPark γ_pk (1 : _root_.Iris.Qp).half q.half ∗
              LLBC.Iris.pcellPark cid_v (1 : _root_.Iris.Qp).half q.half ∗
              _root_.Iris.CancelableInvariant.own γ_sh_f q.half ∗
              _root_.Iris.CancelableInvariant.own γ_sh_v q.half ∗
              _root_.Iris.CancelableInvariant.own γ_rc q.half) }] := by
  letI := I_T.timeless_own
  haveI : ∀ γt c v, BI.Timeless (PROP := IProp GF) (cellInnerPerm I_T γt c v) := fun γt c v => by
    unfold cellInnerPerm; infer_instance
  iintro #Hcf #Hcv #Hrc Hof Hov Horc Hm_in
  iapply (_root_.Iris.twp.atomic (s := st) (E₁ := E)
      (E₂ := (E \ ↑((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ rcid)) \ ↑(LLBC.Iris.pcellN .@ cid_f)))
  icases (_root_.Iris.Fractional.fractional
      (Φ := fun p => _root_.Iris.CancelableInvariant.own (GF := GF) γ_rc p) q.half q.half).mp
    $$ [Horc] with ⟨Horc_acc, Horc_keep⟩
  · rw [_root_.Iris.Qp.half_add_half]; iexact Horc
  have hsub_rc := CoPset.subseteq_trans (libSyncN_tag_sub_syncN 0 rcid) hsub
  imod _root_.Iris.CancelableInvariant.acc hsub_rc $$ Hrc Horc_acc with ⟨HP_rc, Horc_acc, Hclose_rc⟩
  iunfold P_refcell3 at HP_rc
  icases HP_rc with (HP_unb | HP_mut | HP_leak)
  · icases HP_unb with >⟨%v_v, %hv_x, %q_idle, %hplain_v, Hff, HI_v, Hm_rc, Hrd_map, Hpk⟩
    icases refCell3Model_agree $$ Hm_in Hm_rc with %heq_m
    injection heq_m with hhv_eq _
    subst hhv_eq
    icases (_root_.Iris.Fractional.fractional
        (Φ := fun p => _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_f p) q.half q.half).mp
      $$ [Hof] with ⟨Hof_acc, Hof_keep⟩
    · rw [_root_.Iris.Qp.half_add_half]; iexact Hof
    have hsub_f := pcellN_cid_sub_diff_libSyncN cid_f 0 rcid hsub
    imod _root_.Iris.CancelableInvariant.acc hsub_f $$ Hcf Hof_acc with ⟨HP_f, Hof_acc, Hclose_f⟩
    iunfold LLBC.Iris.P_pcell at HP_f
    icases HP_f with (>⟨%vs_f, %q_f, %hlen_f, Ha_f, Haf, Hpk_f⟩ |
        >⟨%q_f, Haf_none, -, -⟩)
    · icases LLBC.Iris.pcellAuth_frag_agree $$ Haf Hff with %heq_f
      injection heq_f with heq_f'
      subst heq_f'
      irevert Ha_f
      rw [(PL.Iris.pointsToSlice_singleton a_rc (.own 1) (PL.Cell.lit (PL.Lit.int 0))).to_eq]
      iintro Ha_f
      imod (LLBC.Iris.pcellAuth_frag_update [PL.Cell.lit (PL.Lit.int (-1))]) $$ Haf Hff with ⟨Haf', Hff'⟩
      imod (refMutState_alloc (rcid, a_rc, cid_f, cid_v, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_rc, γt, q) hv_orig)
        with ⟨%rmid, #Hreg, Hrm1, Hrm2⟩
      imod (_root_.Iris.ghost_map_insert (H := NatMapF) rmid ((1 : _root_.Iris.Qp), LLBC.Val.lit (.int 0))
          (_root_.Iris.Std.LawfulPartialMap.get?_empty (M := NatMapF) (k := rmid)))
        $$ Hrd_map with ⟨Hrd_map', Hrm_frag_full⟩
      icases (_root_.Iris.ghost_map_elem_fractional (H := NatMapF) γ_rd rmid
          ((1 : _root_.Iris.Qp), LLBC.Val.lit (.int 0))).fractional
          (1 : _root_.Iris.Qp).half (1 : _root_.Iris.Qp).half |>.mp
        $$ [Hrm_frag_full] with ⟨Hrm_frag1, Hrm_frag2⟩
      · rw [_root_.Iris.Qp.half_add_half]; iexact Hrm_frag_full
      imod (refCell3Model_update (_root_.Iris.Qp.half_add_half 1) (hv_orig, -1))
        $$ Hm_in Hm_rc with ⟨Hm_in', Hm_rc'⟩
      imod (refCellPark_update (q_new := q.half)) $$ Hpk with ⟨Hpk1, Hpk2⟩
      imodintro
      iapply (PL.Iris.twp_cas_eq rfl) $$ Ha_f
      iintro Ha_f'
      irevert Ha_f'
      rw [← (PL.Iris.pointsToSlice_singleton a_rc (.own 1) (PL.Cell.lit (PL.Lit.int (-1)))).to_eq]
      iintro Ha_f'
      imod Hclose_f $$ [Ha_f' Haf' Hpk_f] with -
      · unfold LLBC.Iris.P_pcell
        ileft
        iexists [PL.Cell.lit (PL.Lit.int (-1))], q_f
        isplitl []; · ipureintro; rfl
        iframe Ha_f' Haf' Hpk_f
      have hmap_eq : _root_.Iris.Std.PartialMap.insert (M := NatMapF) ∅ rmid
          ((1 : _root_.Iris.Qp), LLBC.Val.lit (.int 0)) = singletonRdMap rmid := rfl
      irevert Hrd_map'; rw [hmap_eq]; iintro Hrd_map'
      imod Hclose_rc $$ [Hff' Hm_rc' Hrd_map' Hpk1 Hof_keep Horc_keep] with -
      · unfold P_refcell3
        iright; ileft
        iexists hv_orig, rmid, q.half
        iframe Hff' Hm_rc' Hrd_map' Hpk1 Hof_keep Horc_keep
      irevert HI_v; unfold cellInnerPerm; iintro ⟨%vs_v, Hfv_some, HI_v⟩
      imod (LLBC.Iris.pcell_checkout (E := E)
          (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN cid_v) hsub))
        $$ Hcv Hov Hfv_some with ⟨%hlen_v, Hsl_v, Hfv_none, Hpkv_half, Hov_half⟩
      imodintro
      isplitl []; · ipureintro; rfl
      iexists rmid, v_v, vs_v
      isplitl []; · ipureintro; exact ⟨hplain_v, hlen_v⟩
      iframe Hreg Hsl_v HI_v Hm_in' Hrm1 Hrm2 Hrm_frag1 Hrm_frag2 Hfv_none Hpk2 Hpkv_half Hof_acc Hov_half Horc_acc
    · icases LLBC.Iris.pcellAuth_frag_agree $$ Haf_none Hff with %habs
      cases habs
  · icases HP_mut with >⟨%hv_bad, %_, %_, -, Hm_bad, _⟩
    icases refCell3Model_agree $$ Hm_in Hm_bad with %heq_bad
    exfalso; injection heq_bad with _ hflag_bad; cases hflag_bad
  · icases HP_leak with >⟨%_, %hv_bad, %_, %_, -, -, -, Hm_bad, _⟩
    icases refCell3Model_agree $$ Hm_in Hm_bad with %heq_bad
    exfalso; injection heq_bad with _ hflag_bad; cases hflag_bad


theorem refcell3BorrowMut_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF] [RefMutGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hadt : HasRefMutAdtEnv (hlc := hlc) (GF := GF) lp.adtEnv)
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    {name : String} (hfind_sem : lp.fnEnv name = some (refcell3BorrowMutExternOf τ hnb name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasRefMutMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (refcell3BorrowMutExternOf τ hnb name) := by
  intro _ hm
  refine UnsafeAutomation.externFnBodySound_unary_shr' (ef := refcell3BorrowMutExternOf τ hnb name)
    (fLean := refcell3BorrowMutFnOf τ hnb name) (p_name := "r") (ρ := 0)
    (τ_in := .adt (refCellSpec τ)) (pl_p := "r") hfind_sem rfl rfl rfl ?_
    (by simpa [toSymbolicTy, LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows,
      LLBC.TyList.hasBorrows, refCellSpec, LLBCSharp.toSymbolicTy_hasBorrows] using hnb)
  intro instGS γt E hsub i _ hi_fd x ℓ_pl F_in q v_in a_rc _ _ _ _ hshr_plain _
    calleeEnv b_r localBlocks' retBlock hlen_lb henv
  letI := instGS
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' := hasRefMutMagicSpecs_of_gs_eq (hlc := hlc) (GF := GF) rfl hm
  have hlen_lb' : localBlocks'.length = 1 := hlen_lb
  obtain ⟨b_ok, rfl⟩ : ∃ b_ok, localBlocks' = [b_ok] := by
    rcases localBlocks' with _ | ⟨b_ok, _ | _⟩ <;> simp at hlen_lb' ⊢
  have hr : calleeEnv "r" = some b_r := by rw [henv]; rfl
  have hok : calleeEnv "ok" = some b_ok := by rw [henv]; rfl
  have hret : calleeEnv "ret" = some retBlock := by rw [henv]; rfl
  dsimp only [toSymbolicTy, toDataVal] at hshr_plain
  obtain ⟨mv_in, shrAux_in, rfl, hhv_eq, hmv_in⟩ :=
    LLBCSharp.IrisWP.ShrPlainValTy.inv_adt hshr_plain
  dsimp only [refCellSpec] at hmv_in
  let rcid_x : Nat := x
  have hrcid_eq : mv_in = .nat rcid_x := by
    cases hmv_in with
    | nat n =>
      dsimp only [LLBC.toModelVal, LLBC.AdtSpec.model, refCellSpec] at hhv_eq
      injection hhv_eq with _ heq
      injection heq with heq'
      change x = n at heq'
      dsimp only [rcid_x]; rw [heq']
  subst hrcid_eq
  iintro #Hprog #Hall #Haddr Hshr_cells Hrest Hwp Hret_sz Hret_sl Hbr_sz Hbr_sl Hloc_blk
  iclear Hprog Hall
  irevert Hshr_cells
  dsimp only [LLBC.Iris.shrValCells]
  erw [hadt.1 τ]
  dsimp only [refCell3SemAdtEntry]
  unfold refCell3AdtShr
  iintro ⟨%rcid, %γ_rd, %γ_pk, %γ_sh_f, %γ_sh_v, %γ_rc, %cid_f, %cid_v,
    ⟨%hr_eq, %hshr_aux, %hsend_I⟩, #HrdReg, #Hcf, Hof, #Hcv, Hov, #Hrc, Horc⟩
  injection hr_eq with hrcid_eq
  subst hrcid_eq
  iapply LLBC.Iris.fupd_lwp
  irevert Hwp
  erw [cast_eq]
  dsimp only [refcell3BorrowMutFnOf]
  have hret_eq : (Nat × Nat) =
      LLBCSharp.EraseReturn (E := SpecE) (refcellBorrowMutSigOf τ name).toSymbolicStub := by
    have hm_any := fun R => llbcTy_hasMutBorrowsIn_false_of_sym hnb R
    simp [LLBCSharp.EraseReturn, refcellBorrowMutSigOf, LLBC.FunSig.toSymbolicStub,
      LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows,
      LLBC.AdtSpec.hasMutBorrowsIn, LLBC.TyList.hasMutBorrowsIn, LLBC.AdtSpec.model,
      LLBC.ModelTy.LeanTy, refMutSpec, refCellSpec, hm_any, LLBCSharp.eraseTy]
  erw [wpWith_cast_ret _ hret_eq]
  dsimp only [refcell3BorrowMutCore]
  rw [wpWith_bind_eq]
  iintro Hwp
  imod (wpWith_refcell3_unpack hm'
      "mut_enter" [.adt "RefCell" (.nat x)] (.optData (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)) _
      { Idx := DataVal,
        Pre := fun hv => iprop(⌜eraseTyData (toSymbolicTy τ) = eraseTyData (toSymbolicTy τ) ∧
            DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ ∗
            refCell3Model x (1 : _root_.Iris.Qp).half (hv, 0)),
        Post := fun hv res =>
          match res with
          | none => iprop(False)
          | some z => iprop(⌜toDataValD (eraseTyData (toSymbolicTy τ)) z = hv⌝) }
      (by
        simp [refCell3MagicSpec]
        exact funext fun _ => funext fun r => by cases r <;> rfl))
      $$ Hwp with ⟨%hv_orig, ⟨%_, Hm_in⟩, Hpost_me⟩
  imodintro
  iapply LLBC.Iris.lwp_of_wp
  iapply _root_.Iris.wp_fupd
  irevert Hret_sz Hret_sl Hloc_blk
  dsimp only [refcell3BorrowMutExternOf, ExternFun.ofFnLean, refcellBorrowMutPLDeclOf,
    List.replicate, List.map, List.zip, List.zipWith]
  iintro Hret_sz Hret_sl Hloc_blk
  irevert Hloc_blk
  rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
  iintro ⟨Hbok_sz, Hbok_sl, _⟩
  iapply (wp_refcell_borrow_mut_pl_body (st := st) (E := E) (a_rc := a_rc)
      (P_cas := iprop(∃ (rmid : _root_.Iris.GName) (v_v : LLBC.Val) (vs_v : PL.PLVal),
        ⌜LLBC.OwnPlainValTyLLBC τ v_v hv_orig ∧ vs_v.length = τ.sizeof⌝ ∗
        refMutReg rmid (rcid_x, a_rc, cid_f, cid_v, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_rc, γt, q) ∗
        ((a_rc.shift 1) ↦slice{.own 1} vs_v) ∗
        (LLBC.Iris.evalTySem lp.adtEnv τ).own γt v_v vs_v ∗
        refCell3Model rcid_x (1 : _root_.Iris.Qp).half (hv_orig, -1) ∗
        refMutModel rmid (1 : _root_.Iris.Qp).half hv_orig ∗
        refMutModel rmid (1 : _root_.Iris.Qp).half hv_orig ∗
        (γ_rd ↪◯MAP[rmid]{.own (1 : _root_.Iris.Qp).half} ((1 : _root_.Iris.Qp), LLBC.Val.lit (.int 0))) ∗
        (γ_rd ↪◯MAP[rmid]{.own (1 : _root_.Iris.Qp).half} ((1 : _root_.Iris.Qp), LLBC.Val.lit (.int 0))) ∗
        LLBC.Iris.pcellFrag cid_v none ∗
        refCellPark γ_pk (1 : _root_.Iris.Qp).half q.half ∗
        LLBC.Iris.pcellPark cid_v (1 : _root_.Iris.Qp).half q.half ∗
        _root_.Iris.CancelableInvariant.own γ_sh_f q.half ∗
        _root_.Iris.CancelableInvariant.own γ_sh_v q.half ∗
        _root_.Iris.CancelableInvariant.own γ_rc q.half))
      (Φ := fun rv => iprop(|={E}=> funSpecPost γt E i rv)) hr hok hret)
    $$ Hret_sz Hret_sl [Hbr_sz Hbr_sl Hbok_sz Hbok_sl]
    [Hof Hov Horc Hm_in]
  · rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
    iframe Hbr_sz Hbr_sl Hbok_sz Hbok_sl
  · iapply (refcell3_cas_step hsub τ (LLBC.Iris.evalTySem lp.adtEnv τ) γt rcid_x γ_rd γ_pk
      γ_sh_f γ_sh_v γ_rc a_rc cid_f cid_v q hv_orig) $$ Hcf Hcv Hrc Hof Hov Horc Hm_in
  · iintro !> ⟨%rmid, %v_v, %vs_v, ⟨%hplain_v, %hlen_v⟩, #Hreg, Hsl_v, HI_v, Hm_in',
      Hrm1, Hrm2, Hrm_frag1, Hrm_frag2, Hfv_none, Hpk2, Hpkv_half, Hof_acc, Hov_half, Horc_acc⟩
    have hplain_sym : OwnPlainValTy (toSymbolicTy τ) v_v hv_orig := by
      apply OwnPlainValTy.to_llbc.mpr; simpa [toLLBCTy_toSymbolicTy] using hplain_v
    obtain ⟨z_out, hz_out⟩ := exists_of_dataValHasTy hplain_sym.valHasType
    ispecialize Hpost_me $$ %(some z_out) []
    · ipureintro; exact hz_out
    imod Hpost_me with Hwp_new
    dsimp only
    have hv_eq : toDataVal (toSymbolicTy τ) (dataToEraseTy (toSymbolicTy τ) z_out) = hv_orig := by
      rw [toDataVal_dataToEraseTy, hz_out]
    irevert Hwp_new; rw [hv_eq]; iintro Hwp_new
    imod (wpWith_refmut_unpack hm'
        "new" [.adt "RefCell" (.nat rcid_x), hv_orig] (.data (.adt "RefMut" (.prod .nat .nat)))
        (some (1, .bot τ)) _
        { Idx := Unit,
          Pre := fun _ => iprop(True),
          Post := fun _ (p : Nat × Nat) =>
            iprop(⌜p.1 = rcid_x⌝ ∗ refMutModel p.2 (1 : _root_.Iris.Qp).half hv_orig ∗
              refMutGuardCinvTok τ γt rcid_x p.2) }
        (by simp [refMutMagicSpec]; rfl))
        $$ Hwp_new with ⟨%_, _, Hpost_new⟩
    ispecialize Hpost_new $$ %(rcid_x, rmid) [Hrm2 Hrm_frag2]
    · isplitl []; · ipureintro; rfl
      iframe Hrm2
      unfold refMutGuardCinvTok
      iexists a_rc, cid_f, cid_v, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_rc, q
      iframe Hreg HrdReg Hrm_frag2 Hcf Hcv Hrc
    imod Hpost_new with HΨ
    imodintro
    have hnb_mut := hasMutBorrows_eq_false_of_hasBorrows_false hnb
    have hm_any := fun R => llbcTy_hasMutBorrowsIn_false_of_sym hnb R
    let v_ret_llbc : LLBC.Val :=
      .adt (refMutSpec 0 τ) (.prod (.nat rcid_x) (.nat rmid)) .unit [.ptr a_rc]
    let hv_ret : DataVal := .adt "RefMut" (.prod (.nat rcid_x) (.nat rmid))
    have hplain_ret : OwnPlainValTy (toSymbolicTy (.adt (refMutSpec 0 τ))) v_ret_llbc hv_ret := by
      dsimp only [toSymbolicTy]
      refine OwnPlainValTy.adt (s := refMutSpec 0 τ) (mv := .prod (.nat rcid_x) (.nat rmid))
        (ownAux := .unit) (vs := [.ptr a_rc]) (.prod (.nat rcid_x) (.nat rmid)) ?_
      simp [refMutSpec_sizeof]
    have htm_ret : TyMatchesLLBC i.fd.retTy v_ret_llbc hv_ret := by
      rw [hi_fd]
      dsimp only [refcellBorrowMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]
      exact .adt (by simp [LLBC.AdtSpec.hasBorrows])
        (LLBC.AdtSpec.EqUpToRegions.refl _)
        (by dsimp only [LLBC.toModelVal, LLBC.AdtSpec.model, refMutSpec]
            exact .prod (.nat rcid_x) (.nat rmid))
        (by simp [refMutSpec_sizeof])
    have hno_mut_sig : i.fd.hasMutSignature = Bool.false := by
      simp [hi_fd, refcellBorrowMutSigOf, LLBC.FunSig.toSymbolicStub,
        LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows,
        LLBC.AdtSpec.hasMutBorrowsIn, LLBC.TyList.hasMutBorrowsIn, refMutSpec, refCellSpec, hm_any]
    have hproj_sig : i.fd.hasProjSig = Bool.true := by
      rw [hi_fd]
      simp [refcellBorrowMutSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasProjSig,
        LLBCSharp.Ty.hasProjTy, toSymbolicTy, refMutSpec]
      left; left; intro h; cases h
    have hlen_vs_ret : ([PL.Cell.ptr a_rc] : PL.PLVal).length = i.fd.retTy.sizeof := by
      simp [hi_fd, refcellBorrowMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        LLBCSharp.Ty.sizeof, refMutSpec_sizeof]
    have hlen_v_ret : v_ret_llbc.sizeof = i.fd.retTy.sizeof := by
      rw [hi_fd]
      simp [v_ret_llbc, LLBC.Val.sizeof, refcellBorrowMutSigOf, LLBC.FunSig.toSymbolicStub,
        toSymbolicTy, LLBCSharp.Ty.sizeof, refMutSpec_sizeof]
    unfold LLBCSharp.IrisWP.funSpecPost
    simp only [hno_mut_sig, hproj_sig, Bool.false_eq_true, ↓reduceIte]
    iexists v_ret_llbc, hv_ret, [], []
    isplitl []
    · ipureintro
      refine ⟨hlen_vs_ret, rfl, rfl, hlen_v_ret, htm_ret, rfl, ?_⟩
      rw [hi_fd]
      dsimp only [refcellBorrowMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        LLBCSharp.IrisWP.llbcShrLeaves]
      simp
      exact .nil
    isplitl [Hsl_v HI_v Hm_in' Hrm1 Hrm_frag1 Hfv_none Hpk2 Hpkv_half Hof_acc Hov_half Horc_acc]
    · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
      isplitl []; · ipureintro; exact ⟨rfl, by simp [refMutSpec_sizeof]⟩
      erw [hadt.2 0 τ]
      isplitl []; · ipureintro; simp [refMutSpec_sizeof]
      unfold refMutSemAdtEntry refMutAdtOwn
      iexists rcid_x, rmid, a_rc, cid_f, cid_v, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_rc, γt, q,
        v_v, hv_orig, hv_orig, vs_v
      isplitl []; · ipureintro; exact ⟨rfl, rfl, rfl, rfl, hplain_v, hlen_v⟩
      iframe Hreg HrdReg Hsl_v HI_v Hm_in' Hrm1 Hrm_frag1 Hfv_none Hpk2 Hpkv_half Hof_acc Hov_half Horc_acc
    isplitl []
    · dsimp only [List.map, LLBCSharp.IrisWP.rawShrTokBag]; ipureintro; trivial
    isplitl [HΨ]
    · have hwrap : LLBCSharp.wrapReturnData (refcellBorrowMutSigOf τ name).toSymbolicStub
          (cast hret_eq (rcid_x, rmid)) = (hv_ret, []) := by
        have hno_mut_stub : (refcellBorrowMutSigOf τ name).toSymbolicStub.hasMutSignature = Bool.false := by
          simpa [hi_fd] using hno_mut_sig
        have hcast_eq : cast hret_eq (rcid_x, rmid) =
            cast (show LLBCSharp.EraseReturn SpecE (refcellBorrowMutSigOf τ name).toSymbolicStub =
              LLBCSharp.eraseTy (refcellBorrowMutSigOf τ name).toSymbolicStub.retTy from by
                simp only [LLBCSharp.EraseReturn, hno_mut_stub, Bool.false_and,
                  Bool.false_eq_true, ↓reduceIte]).symm
              ((rcid_x, rmid) : LLBCSharp.eraseTy (refcellBorrowMutSigOf τ name).toSymbolicStub.retTy) :=
          eq_of_heq ((cast_heq _ _).trans (cast_heq _ _).symm)
        exact (congrArg (LLBCSharp.wrapReturnData (refcellBorrowMutSigOf τ name).toSymbolicStub) hcast_eq).trans
          ((wrapReturnData_eq_of_noMut (E := SpecE) _ hno_mut_stub _).trans rfl)
      irevert HΨ; erw [hwrap]; iintro $
    · rw [hi_fd]
      have hreg0 : (refcell3BorrowMutExternOf τ hnb name).sig.toSymbolicStub.regions = [0] := rfl
      rw [hreg0, List.map_singleton, List.zip_cons_cons, List.zip_nil_left]
      iapply BI.BigSepL.bigSepL_singleton.mpr
      have harg_llbc : i.arg_llbcs = [Val.borrowShr ℓ_pl] := by assumption
      have hshr_args : i.shrArgs =
          [(0, ℓ_pl, F_in, Val.adtShr (refCellSpec τ) (ModelVal.nat rcid_x) shrAux_in)] := by
        assumption
      have hgb_τ : LLBCSharp.giveBackDataTyLLBC? [0] τ = none :=
        (giveBackDataTyList?_none_of_noBorrows [0]).2.2 τ
          (by rwa [← LLBCSharp.toSymbolicTy_hasBorrows])
      have hmut_nil : LLBCSharp.IrisWP.llbcMutProjSlotsAt 0
          (LLBCSharp.Ty.adt (refMutSpec 0 τ)) v_ret_llbc = [] := by
        simp [LLBCSharp.IrisWP.llbcMutProjSlotsAt, LLBCSharp.giveBackDataTy?,
          LLBCSharp.combineAdtBackTys, LLBCSharp.giveBackDataTyList?, hgb_τ,
          LLBCSharp.combinePairBackTy, refMutSpec]
      have hshr_one : LLBCSharp.IrisWP.adtShrSlotsAt 0
          (LLBCSharp.Ty.adt (refMutSpec 0 τ)) v_ret_llbc =
          [(LLBCSharp.Ty.adt (refMutSpec 0 τ), v_ret_llbc)] := by
        simp [LLBCSharp.IrisWP.adtShrSlotsAt, refMutSpec, LLBC.AdtSpec.hasBorrows,
          LLBC.AdtSpec.containsRegion]
      rw [harg_llbc, hshr_args]
      dsimp only [refcell3BorrowMutExternOf, ExternFun.ofFnLean,
        refcellBorrowMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        LLBC.FunSig.emitBack,
        LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.llbcBorrowsOutListAt,
        LLBCSharp.IrisWP.llbcBorrowsOutAt, LLBCSharp.IrisWP.shrTokAt,
        List.flatMap, List.zip, List.zipWith, List.map, List.filter, List.append]
      rw [hmut_nil, hshr_one]
      dsimp only [LLBCSharp.IrisWP.llbcMutProjSlotsAt, LLBCSharp.IrisWP.adtShrSlotsAt,
        List.flatten, List.append, List.nil_append, List.append_nil,
        List.filter, Bool.not_false]
      simp only [beq_self_eq_true, List.map_cons, List.map_nil]
      have hrecover :
          (iprop(refMutReg rmid (rcid_x, a_rc, cid_f, cid_v, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_rc, γt, q) ∗
            CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_v) γ_sh_v
              (LLBC.Iris.P_pcell (a_rc.shift 1) τ cid_v γ_sh_v) ∗
            CancelableInvariant.cinv ((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ rcid_x) γ_rc
              (P_refcell3 τ (LLBC.Iris.evalTySem lp.adtEnv τ) γt rcid_x γ_rd γ_pk γ_sh_f γ_rc cid_f cid_v) ∗
            refCellRdReg rcid_x γ_rd ∗
            CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_f) γ_sh_f
              (LLBC.Iris.P_pcell a_rc .int cid_f γ_sh_f) ∗
            (ℓ_pl ↦addr a_rc) ∗
            ((ℓ_pl ↦shr[γt]{q} Val.adtShr (refCellSpec τ) (.nat rcid_x) shrAux_in) -∗
              LLBCSharp.IrisWP.shrLoanTokFrac γt ℓ_pl F_in.toShrFrac
                (Val.adtShr (refCellSpec τ) (.nat rcid_x) shrAux_in)) ∗
            LLBCSharp.IrisWP.concreteProjShr γt 0 [(LLBCSharp.Ty.adt (refMutSpec 0 τ), v_ret_llbc)]) :
              IProp GF) ⊢
            |={E}=> LLBCSharp.IrisWP.rawShrTokBag γt
              [(ℓ_pl, F_in.toShrFrac, Val.adtShr (refCellSpec τ) (.nat rcid_x) shrAux_in)] := by
        iintro ⟨#Hreg', #Hcv', #Hrc', #HrdReg', #Hcf', #Haddr', Hrest', Hconc⟩
        irevert Hconc
        unfold LLBCSharp.IrisWP.concreteProjShr
        unfold LLBCSharp.IrisWP.ProjResShr
        rw [LLBCSharp.IrisWP.ProjResShrCore_adt]
        have hadt_idxs : LLBCSharp.IrisWP.adtShrBackIdxs [0] (refMutSpec 0 τ) = [0] := by
          dsimp only [LLBCSharp.IrisWP.adtShrBackIdxs, refMutSpec]; rfl
        rw [hadt_idxs]
        dsimp only [List.isEmpty, v_ret_llbc]
        simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        iintro ⟨⟨%_, Hadt_proj⟩, _⟩
        irevert Hadt_proj
        unfold LLBCSharp.IrisWP.adtProjListShr
        rw [hadt_idxs]
        iintro Hadt_proj
        ihave Hproj :
            (LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (GF := GF)) (refMutSpec 0 τ)).adtProj 0 γt
              ((LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (GF := GF)) (refMutSpec 0 τ)).projKeyOf
                ((ModelVal.nat rcid_x).prod (ModelVal.nat rmid)) ModelVal.unit)
              (DataVal.lit .unit) $$ [Hadt_proj]
        · iapply (BI.BigSepL.bigSepL_singleton (Φ := fun _ idx =>
            (LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (GF := GF)) (refMutSpec 0 τ)).adtProj idx γt
              ((LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (GF := GF)) (refMutSpec 0 τ)).projKeyOf
                ((ModelVal.nat rcid_x).prod (ModelVal.nat rmid)) ModelVal.unit)
              (DataVal.lit .unit))).mp
          iexact Hadt_proj
        irevert Hproj
        erw [hadt.2 0 τ]
        dsimp only [refMutSemAdtEntry]
        iintro Hproj
        imod (refMutAdtProj_recover_owns hsub) $$ Hreg' Hcv' Hrc' Hproj with ⟨Hof_f, Hov_f, Horc_f⟩
        ihave Hshr_full :
            LLBC.Iris.shrValCells γt q a_rc (Val.adtShr (refCellSpec τ) (.nat rcid_x) shrAux_in) $$
              [Hof_f Hov_f Horc_f]
        · dsimp only [LLBC.Iris.shrValCells]
          erw [hadt.1 τ]
          unfold refCell3SemAdtEntry refCell3AdtShr
          iexists rcid_x, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_rc, cid_f, cid_v
          isplitl []; · ipureintro; exact ⟨rfl, hshr_aux, hsend_I⟩
          iframe HrdReg' Hcf' Hof_f Hcv' Hov_f Hrc' Horc_f
        ihave Hshr_tok :
            (ℓ_pl ↦shr[γt]{q} Val.adtShr (refCellSpec τ) (.nat rcid_x) shrAux_in) $$ [Hshr_full]
        · unfold LLBC.Iris.shrLoanTok
          iexists a_rc; iframe Haddr' Hshr_full
        ihave Htok_in :
            LLBCSharp.IrisWP.shrLoanTokFrac γt ℓ_pl F_in.toShrFrac
              (Val.adtShr (refCellSpec τ) (.nat rcid_x) shrAux_in) $$ [Hrest' Hshr_tok]
        · iapply Hrest'; iexact Hshr_tok
        imodintro
        unfold LLBCSharp.IrisWP.rawShrTokBag LLBCSharp.IrisWP.rawShrTok
        isplitr []
        · iexists a_rc; iframe Htok_in Haddr'
        · unfold LLBCSharp.IrisWP.rawShrTokBag; ipureintro; trivial
      unfold LLBCSharp.IrisWP.ConcreteAbsInterpProjG
      isplit
      · iintro _ ⟨_, Hproj_in⟩
        imod hrecover $$ [Hreg Hcv Hrc HrdReg Hcf Haddr Hrest Hproj_in] with Hbag
        · iframe Hreg Hcv Hrc HrdReg Hcf Haddr Hrest Hproj_in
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
        imod hrecover $$ [Hreg Hcv Hrc HrdReg Hcf Haddr Hrest Hproj_in] with Hbag
        · iframe Hreg Hcv Hrc HrdReg Hcf Haddr Hrest Hproj_in
        imodintro
        iexists []
        isplitl []; · ipureintro; rfl
        iframe HΨ_u Hbag
        isplitl []; · unfold LLBCSharp.IrisWP.concreteAbsMutOutputs
                      dsimp only [List.length, List.take]; ipureintro; trivial
        isplitl []; · unfold LLBCSharp.IrisWP.concreteProjMut
                      dsimp only [List.length, List.drop]; ipureintro; trivial
        · unfold LLBCSharp.IrisWP.concreteProjShr; ipureintro; trivial

private theorem refMutSpec_eq_of_eqUpToRegions {s_llbc : LLBC.AdtSpec}
    {ρ : LLBC.RegionVar} {τ : LLBC.Ty} (ht_nr : llbcTyHasNoRegions τ = Bool.true)
    (h : LLBC.AdtSpec.EqUpToRegions s_llbc (refMutSpec ρ τ)) :
    ∃ (ρ_arg : LLBC.RegionVar), s_llbc = refMutSpec ρ_arg τ := by
  obtain ⟨ρ_arg, τ', rfl, hτ⟩ := eqUpToRegions_refMutSpec_eq_raw h
  have heq := eq_of_eqUpToRegions_of_hasNoRegions τ ht_nr τ' hτ.symm
  subst heq
  exact ⟨ρ_arg, rfl⟩

private theorem tyMatches_adt_refMut_inv {ρ : LLBC.RegionVar} {τ : LLBC.Ty}
    (ht_nr : llbcTyHasNoRegions τ = Bool.true) {v : LLBC.Val} {x : Nat × Nat}
    (h : TyMatchesLLBC (.adt (refMutSpec ρ τ)) v
      (.adt "RefMut" (.prod (.nat x.1) (.nat x.2)))) :
    ∃ (ρ' : LLBC.RegionVar) (ownAux : LLBC.ModelVal) (vs : PL.PLVal),
      v = .adt (refMutSpec ρ' τ) (.prod (.nat x.1) (.nat x.2)) ownAux vs ∧
      vs.length = (refMutSpec ρ' τ).sizeof := by
  cases h with
  | plain hnb _ => simp [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows] at hnb
  | adt _ heq _ hlen =>
    obtain ⟨ρ', rfl⟩ := refMutSpec_eq_of_eqUpToRegions ht_nr heq
    exact ⟨ρ', _, _, rfl, hlen⟩

private theorem tyMatches_mutProj_refMut_inv {ρ_m ρ : LLBC.RegionVar} {τ : LLBC.Ty}
    (ht_nr : llbcTyHasNoRegions τ = Bool.true) {v : LLBC.Val} {x : Nat × Nat}
    (h : TyMatchesLLBC (.refMut ρ_m (.adt (refMutSpec ρ τ))) v
      (.adt "RefMut" (.prod (.nat x.1) (.nat x.2)))) :
    ∃ (ℓ : LLBC.Loan) (ρ' : LLBC.RegionVar) (ownAux : LLBC.ModelVal) (vs : PL.PLVal),
      v = .borrowMut ℓ (.adt (refMutSpec ρ' τ) (.prod (.nat x.1) (.nat x.2)) ownAux vs) ∧
      vs.length = (refMutSpec ρ' τ).sizeof := by
  cases h with
  | plain hnb _ => simp [LLBCSharp.Ty.hasBorrows] at hnb
  | «mut» hnb _ => simp [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows] at hnb
  | mutProj _ _ hsym =>
    cases hsym with
    | adt heq _ hlen _ =>
      obtain ⟨ρ', rfl⟩ := refMutSpec_eq_of_eqUpToRegions ht_nr heq
      exact ⟨_, ρ', _, _, rfl, hlen⟩

private theorem cast_tuple_pair {α : Type} (h : α = (Nat × Nat)) (args : α) :
    args = cast h.symm (cast h args) := by
  subst h; rfl

private theorem eraseReturnNested_refmutDerefMut {E : LeanDev.ITree.Effect} {fd : LLBCSharp.FunDecl}
    {ρ₀ ρ₁ : LLBC.RegionVar} (hm : fd.hasMutSignature = Bool.true) (hr : fd.regions = [ρ₀, ρ₁])
    (hi₀ : LLBCSharp.isNestedInnerRegion fd.params fd.retTy ρ₀ = Bool.false)
    (hi₁ : LLBCSharp.isNestedInnerRegion fd.params fd.retTy ρ₁ = Bool.true)
    {in₀ out₀ pin₁ pout₁ min₁ mout₁ : List LLBCSharp.DataTy}
    (hin₀ : fd.retTy.mutBorrowDataTysAt ρ₀ = in₀) (hout₀ : fd.outerBackOutDataTysAt ρ₀ = out₀)
    (hpin₁ : fd.pipeInDataTysAt ρ₁ = pin₁) (hpout₁ : fd.pipeOutDataTysAt ρ₁ = pout₁)
    (hmin₁ : fd.mainInDataTysAt ρ₁ = min₁) (hmout₁ : fd.mainOutDataTysAt ρ₁ = mout₁) :
    LLBCSharp.EraseReturnNested E fd =
      (LLBCSharp.eraseTy fd.retTy ×
        LLBCSharp.EraseBackClosure E in₀ out₀ ×
        LLBCSharp.EraseBackClosure E pin₁ pout₁ ×
        LLBCSharp.EraseBackClosure E min₁ mout₁) := by
  simp [LLBCSharp.EraseReturnNested, hm, hr, LLBCSharp.EraseBackTupleNested,
    LLBCSharp.EraseBackRegionNested, hi₀, hi₁, hin₀, hout₀, hpin₁, hpout₁, hmin₁, hmout₁]

private theorem wrapReturnDataNested_refmutDerefMut {E : LeanDev.ITree.Effect} (fd : LLBCSharp.FunDecl)
    {ρ₀ ρ₁ : LLBC.RegionVar} (hm : fd.hasMutSignature = Bool.true) (hr : fd.regions = [ρ₀, ρ₁])
    (hi₀ : LLBCSharp.isNestedInnerRegion fd.params fd.retTy ρ₀ = Bool.false)
    (hi₁ : LLBCSharp.isNestedInnerRegion fd.params fd.retTy ρ₁ = Bool.true)
    {in₀ out₀ pin₁ pout₁ min₁ mout₁ : List LLBCSharp.DataTy}
    (hin₀ : fd.retTy.mutBorrowDataTysAt ρ₀ = in₀) (hout₀ : fd.outerBackOutDataTysAt ρ₀ = out₀)
    (hpin₁ : fd.pipeInDataTysAt ρ₁ = pin₁) (hpout₁ : fd.pipeOutDataTysAt ρ₁ = pout₁)
    (hmin₁ : fd.mainInDataTysAt ρ₁ = min₁) (hmout₁ : fd.mainOutDataTysAt ρ₁ = mout₁)
    (x : LLBCSharp.eraseTy fd.retTy)
    (b₀ : LLBCSharp.EraseBackClosure E in₀ out₀)
    (bp₁ : LLBCSharp.EraseBackClosure E pin₁ pout₁)
    (bm₁ : LLBCSharp.EraseBackClosure E min₁ mout₁) :
    LLBCSharp.wrapReturnDataNested (E := E) fd
      (cast (eraseReturnNested_refmutDerefMut (E := E) hm hr hi₀ hi₁
        hin₀ hout₀ hpin₁ hpout₁ hmin₁ hmout₁).symm (x, b₀, bp₁, bm₁)) =
      (LLBCSharp.toDataVal fd.retTy x,
        [LLBCSharp.wrapBackClosure in₀ out₀ b₀,
         LLBCSharp.wrapBackClosure pin₁ pout₁ bp₁,
         LLBCSharp.wrapBackClosure min₁ mout₁ bm₁]) := by
  subst hin₀; subst hout₀; subst hpin₁; subst hpout₁; subst hmin₁; subst hmout₁
  have hcond : (fd.hasMutSignature && !fd.regions.isEmpty) = Bool.true := by
    simp [hm, hr]
  suffices hgen :
      ∀ (p : (LLBCSharp.eraseTy fd.retTy ×
          LLBCSharp.EraseBackClosure E (fd.retTy.mutBorrowDataTysAt ρ₀) (fd.outerBackOutDataTysAt ρ₀) ×
          LLBCSharp.EraseBackClosure E (fd.pipeInDataTysAt ρ₁) (fd.pipeOutDataTysAt ρ₁) ×
          LLBCSharp.EraseBackClosure E (fd.mainInDataTysAt ρ₁) (fd.mainOutDataTysAt ρ₁)) =
          LLBCSharp.EraseReturnNested E fd),
        LLBCSharp.wrapReturnDataNested (E := E) fd (cast p (x, b₀, bp₁, bm₁)) =
          (LLBCSharp.toDataVal fd.retTy x,
            [LLBCSharp.wrapBackClosure (fd.retTy.mutBorrowDataTysAt ρ₀) (fd.outerBackOutDataTysAt ρ₀) b₀,
             LLBCSharp.wrapBackClosure (fd.pipeInDataTysAt ρ₁) (fd.pipeOutDataTysAt ρ₁) bp₁,
             LLBCSharp.wrapBackClosure (fd.mainInDataTysAt ρ₁) (fd.mainOutDataTysAt ρ₁) bm₁]) from
    hgen _
  intro p
  unfold LLBCSharp.wrapReturnDataNested
  simp only [hcond, ↓reduceDIte]
  have hgen_reg : ∀ (regs : List LLBC.RegionVar) (_hregs : regs = [ρ₀, ρ₁])
      (q : LLBCSharp.EraseReturnNested E fd =
        (LLBCSharp.eraseTy fd.retTy × LLBCSharp.EraseBackTupleNested E fd regs)),
      (LLBCSharp.toDataVal fd.retTy (cast q (cast p (x, b₀, bp₁, bm₁))).1,
        LLBCSharp.wrapBackTupleNested fd regs (cast q (cast p (x, b₀, bp₁, bm₁))).2) =
      (LLBCSharp.toDataVal fd.retTy x,
        [LLBCSharp.wrapBackClosure (fd.retTy.mutBorrowDataTysAt ρ₀) (fd.outerBackOutDataTysAt ρ₀) b₀,
         LLBCSharp.wrapBackClosure (fd.pipeInDataTysAt ρ₁) (fd.pipeOutDataTysAt ρ₁) bp₁,
         LLBCSharp.wrapBackClosure (fd.mainInDataTysAt ρ₁) (fd.mainOutDataTysAt ρ₁) bm₁]) := by
    rintro _ rfl q
    have cast_pair_eq : ∀ {A B B' : Type} (hB : B = B')
        (hP : (A × B) = (A × B')) (a : A) (b : B),
        cast hP (a, b) = (a, cast hB b) := by
      rintro _ _ _ rfl hP a b; rfl
    have cast_pair2_eq : ∀ {B0 B1 B0' B1' : Type} (h0 : B0 = B0') (h1 : B1 = B1')
        (hP : (B0 × B1) = (B0' × B1')) (b0 : B0) (b1 : B1),
        cast hP (b0, b1) = (cast h0 b0, cast h1 b1) := by
      rintro _ _ _ _ rfl rfl hP _ _; rfl
    have hT0 : LLBCSharp.EraseBackRegionNested E fd ρ₀ =
        LLBCSharp.EraseBackClosure E (fd.retTy.mutBorrowDataTysAt ρ₀) (fd.outerBackOutDataTysAt ρ₀) := by
      simp [LLBCSharp.EraseBackRegionNested, hi₀]
    have hT1 : LLBCSharp.EraseBackRegionNested E fd ρ₁ =
        (LLBCSharp.EraseBackClosure E (fd.pipeInDataTysAt ρ₁) (fd.pipeOutDataTysAt ρ₁) ×
         LLBCSharp.EraseBackClosure E (fd.mainInDataTysAt ρ₁) (fd.mainOutDataTysAt ρ₁)) := by
      simp [LLBCSharp.EraseBackRegionNested, hi₁]
    have hbt : LLBCSharp.EraseBackTupleNested E fd [ρ₀, ρ₁] =
        (LLBCSharp.EraseBackClosure E (fd.retTy.mutBorrowDataTysAt ρ₀) (fd.outerBackOutDataTysAt ρ₀) ×
         LLBCSharp.EraseBackClosure E (fd.pipeInDataTysAt ρ₁) (fd.pipeOutDataTysAt ρ₁) ×
         LLBCSharp.EraseBackClosure E (fd.mainInDataTysAt ρ₁) (fd.mainOutDataTysAt ρ₁)) := by
      change (LLBCSharp.EraseBackRegionNested E fd ρ₀ × LLBCSharp.EraseBackRegionNested E fd ρ₁) = _
      rw [hT0, hT1]
    have hcq : cast q (cast p (x, b₀, bp₁, bm₁)) = cast (p.trans q) (x, (b₀, (bp₁, bm₁))) :=
      eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq (p.trans q) _).symm))
    rw [hcq, cast_pair_eq hbt.symm (p.trans q) x (b₀, (bp₁, bm₁)),
      cast_pair2_eq hT0.symm hT1.symm hbt.symm b₀ (bp₁, bm₁)]
    simp only [LLBCSharp.wrapBackTupleNested, hi₀, hi₁, Bool.false_eq_true, ↓reduceDIte]
    have hc0 : cast hT0 (cast hT0.symm b₀) = b₀ :=
      eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))
    have hc1 : cast hT1 (cast hT1.symm (bp₁, bm₁)) = (bp₁, bm₁) :=
      eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))
    rw [hc0, hc1]
    rfl
  exact hgen_reg fd.regions hr _

theorem refmutDerefMut_externFnBodySoundNested {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF] [RefMutGpreS GF]
    {lp : LinkedProgNested SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hadt : HasRefMutAdtEnv (hlc := hlc) (GF := GF) lp.adtEnv)
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (ht_nr : llbcTyHasNoRegions τ = Bool.true := by rfl)
    {name : String} (hfind_sem : lp.fnEnv name = some (refmutDerefMutExternOf τ hnb name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp
    HasRefMutMagicSpecs MSpecs →
    ExternFnBodySoundNested st MSpecs lp (refmutDerefMutExternOf τ hnb name) := by
  intro _ hm γt E hsub i hi_fn hi_fd
  letI : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' := hasRefMutMagicSpecs_of_gs_eq (hlc := hlc) (GF := GF) rfl hm
  iintro #Hprog #Hall Hpre %calleeEnv %paramBlocks %localBlocks' %retBlock
    %hframe Hret_sz Hret_sl Hblocks
  iclear Hprog Hall
  unfold LLBCSharp.IrisWP.funSpecPreBodyNested
  icases Hpre with ⟨%f_sem, %hmeta, Hargs, _Hshr_in, Hwp⟩
  rcases hmeta with ⟨hfn_eq, hlen_llbc, hlen_hvs, _hws2, htm, hshr⟩
  rw [hi_fn] at hfn_eq
  dsimp only [refmutDerefMutExternOf, ExternFunNested.ofFnLeanNested, refmutDerefMutSigOf] at hfn_eq
  rw [hfind_sem] at hfn_eq
  cases hfn_eq
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls; rw [hi_fd] at h
    simpa [refmutDerefMutExternOf, ExternFunNested.ofFnLeanNested, refmutDerefMutSigOf,
      LLBC.FunSig.toSymbolicStub] using h
  obtain ⟨vs_in, hvs_in⟩ := UnsafeAutomation.list_exists_1_of_len_eq hlen_pls
  obtain ⟨v_in_llbc, hv_in_llbc⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by
    rw [hi_fd] at hlen_llbc
    simpa [refmutDerefMutExternOf, ExternFunNested.ofFnLeanNested, refmutDerefMutSigOf,
      LLBC.FunSig.toSymbolicStub] using hlen_llbc)
  obtain ⟨hv_in, hhv_in⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by
    rw [hi_fd] at hlen_hvs
    simpa [refmutDerefMutExternOf, ExternFunNested.ofFnLeanNested, refmutDerefMutSigOf,
      LLBC.FunSig.toSymbolicStub] using hlen_hvs)
  have hm_any := fun R => llbcTy_hasMutBorrowsIn_false_of_sym hnb R
  have hnb_llbc : τ.hasBorrows = Bool.false := by rwa [← LLBCSharp.toSymbolicTy_hasBorrows]
  have hcr0_llbc : τ.containsRegion 0 = Bool.false :=
    (llbcTy_containsRegion_false_both 0).2.2 τ hnb_llbc
  have hcr1_llbc : τ.containsRegion 1 = Bool.false :=
    (llbcTy_containsRegion_false_both 1).2.2 τ hnb_llbc
  have hgb0 := (giveBackDataTyList?_none_of_noBorrows [0]).2.2 τ hnb_llbc
  have hgb1 := (giveBackDataTyList?_none_of_noBorrows [1]).2.2 τ hnb_llbc
  have hp := symTy_noBorrows_props (toSymbolicTy τ) hnb
  have hp0 := hp.2.2.2.2.2.2 0
  have hp1 := hp.2.2.2.2.2.2 1
  replace hi_fd : i.fd = (refmutDerefMutSigOf τ name).toSymbolicStub := hi_fd
  have h_ed1 : ([1] : List LLBC.RegionVar).eraseDups = [1] := rfl
  have hinner_eq :
      LLBCSharp.nestedInnerRegionsOf (refmutDerefMutSigOf τ name).toSymbolicStub.regions
        ((refmutDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
        (refmutDerefMutSigOf τ name).toSymbolicStub.retTy = [0] := by
    simp [LLBCSharp.nestedInnerRegionsOf, refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub,
      LLBCSharp.isNestedInnerRegion, LLBCSharp.outerRegionsOfInner,
      LLBCSharp.Ty.collectNestedOuterRegions, toSymbolicTy, LLBCSharp.Ty.hasBorrows,
      LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows, LLBCSharp.Ty.flatMut,
      LLBC.AdtSpec.flatMut, LLBC.TyList.flatMut, LLBCSharp.Ty.containsRegion,
      LLBC.AdtSpec.containsRegion, LLBC.TyList.containsRegion, refMutSpec,
      hnb, hnb_llbc, hp0.2.1, hp1.2.1, h_ed1]
  have hne_inner :
      (LLBCSharp.nestedInnerRegionsOf (refmutDerefMutSigOf τ name).toSymbolicStub.regions
        ((refmutDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
        (refmutDerefMutSigOf τ name).toSymbolicStub.retTy).isEmpty = Bool.false := by
    rw [hinner_eq]; rfl
  have hws2_sig : LLBCSharp.wellShapedNested2Sig (refmutDerefMutSigOf τ name).toSymbolicStub.regions
      ((refmutDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
      (refmutDerefMutSigOf τ name).toSymbolicStub.retTy = Bool.true := by
    have hwf_sig := (refmutDerefMut_wellFormed τ hnb name).2.2
    dsimp only [ExternFunNested.toSymbolicStub, refmutDerefMutExternOf,
      ExternFunNested.ofFnLeanNested] at hwf_sig
    simp only [funDeclNestedSigWF, Bool.and_eq_true] at hwf_sig
    exact hwf_sig.1.1.1.2
  have hn2_sig : (refmutDerefMutSigOf τ name).toSymbolicStub.isStage1bNested2Sig = Bool.true :=
    LLBCSharp.IrisWP.isStage1bNested2Sig_of_ws2_outlives_empty _ hne_inner hws2_sig rfl
  have hflat_sig : (refmutDerefMutSigOf τ name).toSymbolicStub.isStage1aFlatSig = Bool.false :=
    LLBCSharp.FunDecl.isStage1aFlatSig_false_of_isStage1bNested2Sig hn2_sig
  dsimp only [refmutDerefMutExternOf, ExternFunNested.ofFnLeanNested] at htm hshr ⊢
  rw [hi_fd, hflat_sig, hn2_sig, hv_in_llbc, hhv_in] at htm hshr
  simp only [Bool.false_eq_true, ↓reduceIte] at htm hshr
  simp only [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
    List.map, List.zip_cons_cons, List.zip_nil_left] at htm hshr
  cases htm with
  | cons htm₀ _ =>
    have hx_inv : ∃ (x1 x2 : Nat), hv_in = .adt "RefMut" (.prod (.nat x1) (.nat x2)) := by
      cases htm₀ with
      | plain hnb' _ => simp [LLBCSharp.Ty.hasBorrows] at hnb'
      | «mut» hnb' _ => simp [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows] at hnb'
      | mutProj _ _ hsym =>
        cases hsym with
        | adt heq hmv _ _ =>
          obtain ⟨ρ_x, rfl⟩ := refMutSpec_eq_of_eqUpToRegions ht_nr heq
          dsimp only [LLBC.AdtSpec.model, refMutSpec] at hmv
          cases hmv with
          | prod hm1 hm2 =>
            cases hm1 with
            | nat x1 =>
              cases hm2 with
              | nat x2 => exact ⟨x1, x2, rfl⟩
    obtain ⟨x1, x2, rfl⟩ := hx_inv
    let x : Nat × Nat := (x1, x2)
    have h_tys : (refmutDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd =
        [.refMut 1 (.adt (refMutSpec 0 τ))] := by
      simp [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, refMutSpec]
    have h_of : LLBCSharp.ofDataTuple ((refmutDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
        [.adt "RefMut" (.prod (.nat x1) (.nat x2))] =
        some (cast (congrArg LLBCSharp.EraseTuple h_tys).symm x) := by
      have hgen : ∀ (ts : List LLBCSharp.Ty) (hts : ts = [.refMut 1 (.adt (refMutSpec 0 τ))]),
          LLBCSharp.ofDataTuple ts [.adt "RefMut" (.prod (.nat x1) (.nat x2))] =
            some (cast (congrArg LLBCSharp.EraseTuple hts).symm x) := by
        intro ts hts; subst hts; rfl
      exact hgen _ h_tys
    dsimp only at htm₀
    obtain ⟨ℓ_rm, ρ', ownAux_rm, vs_rm', hv_in_eq, _⟩ :=
      tyMatches_mutProj_refMut_inv ht_nr (x := x) htm₀
    subst hv_in_eq
    let v_rm_in : LLBC.Val :=
      .adt (refMutSpec ρ' τ) (.prod (.nat x.1) (.nat x.2)) ownAux_rm vs_rm'
    letI := (LLBC.Iris.evalTySem (GF := GF) lp.adtEnv τ).timeless_own
    rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
    obtain ⟨b_rm, rfl⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by simpa [hvs_in] using hlen_pb)
    obtain ⟨b_rc_ptr, rfl⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by
      simpa [refmutDerefMutPLDeclOf] using hlen_lb)
    have h_rm : calleeEnv "rm" = some b_rm := by simpa [refmutDerefMutPLDeclOf] using henv "rm"
    have h_rcp : calleeEnv "rc_ptr" = some b_rc_ptr := by simpa [refmutDerefMutPLDeclOf] using henv "rc_ptr"
    have h_ret : calleeEnv "ret" = some retBlock := by simpa [refmutDerefMutPLDeclOf] using henv "ret"
    irevert Hargs
    rw [hvs_in, hv_in_llbc]
    dsimp only [List.zip, List.zipWith]
    iintro Hargs
    ihave ⟨_, Hown0⟩ : ⌜(Val.borrowMut ℓ_rm v_rm_in).isLLBC = Bool.true⌝ ∗
        LLBC.Iris.ownVal (GF := GF) γt (.borrowMut ℓ_rm v_rm_in) vs_in $$ [Hargs]
    · iapply (BI.BigSepL.bigSepL_singleton (Φ := fun (_ : Nat) (p : PL.PLVal × LLBC.Val) =>
        iprop(⌜p.2.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal (GF := GF) γt p.2 p.1))
        (x := (vs_in, .borrowMut ℓ_rm v_rm_in))).mp
      dsimp only [v_rm_in]
      iexact Hargs
    icases (UnsafeAutomation.ownVal_borrowMut_elim γt ℓ_rm v_rm_in vs_in) $$ Hown0 with
      ⟨%a_rm, #Haddr_rm, %hvs_eq, Hcells_rm⟩
    subst hvs_eq
    icases (LLBC.Iris.ownValCells_iff_ownVal (v := v_rm_in) rfl).mp $$ Hcells_rm with
      ⟨%vs_rmc, Hsl_rm, Hown_rm⟩
    have hadt_rm :
        LLBC.Iris.ownVal (GF := GF) γt v_rm_in vs_rmc ⊢
          ⌜vs_rmc = vs_rm'⌝ ∗
          refMutAdtOwn τ (LLBC.Iris.evalTySem lp.adtEnv τ) γt
            (.prod (.nat x.1) (.nat x.2)) ownAux_rm vs_rm' := by
      unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
      erw [hadt.2 ρ' τ]
      dsimp only [refMutSemAdtEntry]
      iintro ⟨⟨%hvs, _⟩, ⟨_, Hadt⟩⟩
      isplitl []; · ipureintro; exact hvs
      · iexact Hadt
    icases hadt_rm $$ Hown_rm with ⟨%hvs_rmc, Hadt⟩
    subst hvs_rmc
    irevert Hadt
    unfold refMutAdtOwn
    iintro ⟨%rcid, %rmid, %a_rc, %cid_f, %cid_v, %γ_rd, %γ_pk, %γ_sh_f, %γ_sh_v, %γ_rc,
      %γt_orig, %q_rc, %v_v, %hv_orig, %hv_cur, %vs_v,
      ⟨%hmv, %haux, %hvs_rm, %hγ, %hplain_v, %hlen_v⟩,
      #Hreg, #HrdReg, Hsl_v, HI_v, Hm_rc, Hrm_mod, Hrd_frag, Hfv_none, Hpk_rc, Hpk_v,
      Ho_f, Ho_v, Ho_rc⟩
    injection hmv with hm1 hm2
    injection hm1 with hrcid_eq; injection hm2 with hrmid_eq
    subst hrcid_eq hrmid_eq haux hvs_rm hγ
    irevert Hblocks
    dsimp only [refmutDerefMutPLDeclOf, List.cons_append, List.nil_append,
      List.append, List.map, List.zip, List.zipWith, List.replicate]
    rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
    iintro ⟨Hbrm_sz, Hbrm_sl, Hbrcp_sz, Hbrcp_sl, _⟩
    iapply LLBC.Iris.fupd_lwp
    irevert Hwp
    rw [hhv_in]
    dsimp only [LLBCSharp.wrapFnToSemNested]
    rw [h_of]
    dsimp only
    have hwp_rw : refmutDerefMutFnOf τ hnb name (cast (congrArg LLBCSharp.EraseTuple h_tys).symm x) =
        refmutDerefMutFnOf τ hnb name (cast (by simp [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub,
          toSymbolicTy, refMutSpec, LLBC.AdtSpec.model, LLBCSharp.EraseTuple,
          LLBCSharp.eraseTy]) x) := by
      rfl
    rw [hwp_rw]
    erw [cast_eq]
    dsimp only [refmutDerefMutFnOf]
    have hmut_sig : (refmutDerefMutSigOf τ name).toSymbolicStub.hasMutSignature = Bool.true := by
      simp [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub,
        LLBCSharp.FunDecl.hasMutSignature, toSymbolicTy, LLBCSharp.Ty.hasMutBorrows]
    have hreg10 : (refmutDerefMutSigOf τ name).toSymbolicStub.regions = [1, 0] := rfl
    have hi_1 : LLBCSharp.isNestedInnerRegion (refmutDerefMutSigOf τ name).toSymbolicStub.params
        (refmutDerefMutSigOf τ name).toSymbolicStub.retTy 1 = Bool.false := by
      simp [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.isNestedInnerRegion,
        LLBCSharp.outerRegionsOfInner, LLBCSharp.Ty.collectNestedOuterRegions,
        toSymbolicTy, hp1.2.1]
    have hi_0 : LLBCSharp.isNestedInnerRegion (refmutDerefMutSigOf τ name).toSymbolicStub.params
        (refmutDerefMutSigOf τ name).toSymbolicStub.retTy 0 = Bool.true := by
      simp [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.isNestedInnerRegion,
        LLBCSharp.outerRegionsOfInner, LLBCSharp.Ty.collectNestedOuterRegions,
        toSymbolicTy, LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows,
        LLBCSharp.Ty.flatMut, LLBC.AdtSpec.flatMut, LLBC.TyList.flatMut, hnb, hnb_llbc,
        LLBCSharp.Ty.containsRegion, LLBC.AdtSpec.containsRegion, LLBC.TyList.containsRegion,
        refMutSpec, hp0.2.1, h_ed1]
    have hin1 : (refmutDerefMutSigOf τ name).toSymbolicStub.retTy.mutBorrowDataTysAt 1 =
        [eraseTyData (toSymbolicTy τ)] := by
      simp [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        LLBCSharp.Ty.mutBorrowDataTysAt, LLBCSharp.Ty.directMutDataTysAt,
        LLBCSharp.Ty.projMutDataTysAt]
    have hout1 : (refmutDerefMutSigOf τ name).toSymbolicStub.outerBackOutDataTysAt 1 =
        [.adt "RefMut" (.prod .nat .nat)] := by
      simp [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        LLBCSharp.FunDecl.outerBackOutDataTysAt, LLBCSharp.FunDecl.backOutDataTysAt,
        LLBCSharp.FunDecl.outerChildDataTysAt, LLBCSharp.Ty.directMutDataTysAt,
        LLBCSharp.Ty.projMutDataTysAt, LLBCSharp.Ty.nestedMutInnerDataTysForOuter,
        LLBCSharp.nestedInnerRegionsOf, LLBCSharp.outerRegionsOfInnerTys,
        LLBC.AdtSpec.name, LLBC.AdtSpec.model, refMutSpec, hnb]
    have hpin0 : (refmutDerefMutSigOf τ name).toSymbolicStub.pipeInDataTysAt 0 = [] := by
      simp [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        LLBCSharp.FunDecl.pipeInDataTysAt, LLBCSharp.Ty.nestedMutInnerDataTysAt,
        LLBCSharp.giveBackDataTy?, LLBCSharp.combineAdtBackTys, LLBCSharp.giveBackDataTyList?,
        LLBCSharp.combinePairBackTy, refMutSpec, hnb, hgb0]
    have hpout0 : (refmutDerefMutSigOf τ name).toSymbolicStub.pipeOutDataTysAt 0 = [] := by
      simp [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        LLBCSharp.FunDecl.pipeOutDataTysAt, LLBCSharp.Ty.nestedMutInnerDataTysAt,
        LLBCSharp.FunDecl.remSlotTysFor, LLBCSharp.lookupErasedSlotTys, hnb]
    have hmin0 : (refmutDerefMutSigOf τ name).toSymbolicStub.mainInDataTysAt 0 = [] := by
      simp [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        LLBCSharp.FunDecl.mainInDataTysAt, LLBCSharp.Ty.mutBorrowDataTysAt,
        LLBCSharp.Ty.directMutDataTysAt, LLBCSharp.Ty.projMutDataTysAt,
        LLBCSharp.Ty.nestedMutInnerDataTysAt, LLBCSharp.FunDecl.remSlotTysFor,
        LLBCSharp.lookupErasedSlotTys, hnb]
    have hmout0 : (refmutDerefMutSigOf τ name).toSymbolicStub.mainOutDataTysAt 0 = [] := by
      simp [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        LLBCSharp.FunDecl.mainOutDataTysAt, LLBCSharp.FunDecl.backOutDataTysAt,
        LLBCSharp.Ty.directMutDataTysAt, LLBCSharp.Ty.projMutDataTysAt,
        LLBCSharp.Ty.nestedMutInnerDataTysAt, LLBCSharp.giveBackDataTy?,
        LLBCSharp.combineAdtBackTys, LLBCSharp.giveBackDataTyList?,
        LLBCSharp.combinePairBackTy, refMutSpec, hgb0]
    have hret_eq :
        (eraseTy (toSymbolicTy τ) ×
          EraseBackClosure SpecE [eraseTyData (toSymbolicTy τ)] [.adt "RefMut" (.prod .nat .nat)] ×
          EraseBackClosure SpecE [] [] ×
          EraseBackClosure SpecE [] []) =
        LLBCSharp.EraseReturnNested (E := SpecE) (refmutDerefMutSigOf τ name).toSymbolicStub :=
      (eraseReturnNested_refmutDerefMut (E := SpecE) hmut_sig hreg10 hi_1 hi_0
        hin1 hout1 hpin0 hpout0 hmin0 hmout0).symm
    unfold wpMWith
    rw [wpWith_bind_eq]
    erw [wpWith_cast_ret _ hret_eq]
    dsimp only [refmutDerefMutCore]
    rw [wpWith_bind_eq]
    iintro Hwp
    imod (wpWith_refmut_unpack hm'
        "mut_enter" [.adt "RefMut" (.prod (.nat x.1) (.nat x.2))]
        (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)) _
        { Idx := LLBCSharp.DataVal,
          Pre := fun hv => refMutModel x.2 (1 : _root_.Iris.Qp).half hv,
          Post := fun hv r => iprop(⌜LLBC.toDataValD (eraseTyData (toSymbolicTy τ)) r = hv⌝) }
        (by simp [refMutMagicSpec]))
        $$ Hwp with ⟨%hv_spec, Hrm_cli, Hpost_enter⟩
    icases refMutModel_agree $$ Hrm_mod Hrm_cli with %heq_hv
    subst heq_hv
    have hplain_sym : OwnPlainValTy (toSymbolicTy τ) v_v hv_cur := by
      apply OwnPlainValTy.to_llbc.mpr; simpa [toLLBCTy_toSymbolicTy] using hplain_v
    obtain ⟨z_cur, hz_cur⟩ := exists_of_dataValHasTy hplain_sym.valHasType
    ispecialize Hpost_enter $$ %z_cur []
    · ipureintro; exact hz_cur
    imod Hpost_enter with Hwp_ret
    irevert Hwp_ret; rw [wpWith_ret]; iintro Hfupd_Ψ
    imod Hfupd_Ψ with Hwp_ret2
    irevert Hwp_ret2; rw [wpWith_ret]; iintro HΨ
    imodintro
    iapply LLBC.Iris.lwp_of_wp
    iapply _root_.Iris.wp_fupd
    dsimp only [refmutDerefMutPLDeclOf]
    iapply (wp_refmut_deref_mut_pl_body h_rm h_rcp h_ret) $$ Hret_sz Hret_sl
      [Hbrm_sz Hbrm_sl Hbrcp_sz Hbrcp_sl] Hsl_rm
    · rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
      iframe Hbrm_sz Hbrm_sl Hbrcp_sz Hbrcp_sl
    iintro !> Hsl_rm_back
    imod (LLBC.Iris.loanAddrTok_alloc (a_rc.shift 1)) with ⟨%ℓ_ret, #Haddr_ret⟩
    have htm_ret : TyMatchesLLBC (refmutDerefMutSigOf τ name).toSymbolicStub.retTy
        (.borrowMut ℓ_ret v_v) hv_cur := by
      dsimp only [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]
      exact .mut (by simpa [LLBCSharp.toSymbolicTy_hasBorrows] using hnb) hplain_sym
    let b₁_lean : LLBCSharp.EraseBackClosure SpecE [eraseTyData (toSymbolicTy τ)]
        [.adt "RefMut" (.prod .nat .nat)] :=
      fun x_new =>
        let hv_new := LLBC.toDataValD (eraseTyData (toSymbolicTy τ)) x_new
        ITree.bind
          (SpecE.call "refmut" "mut_exit"
            [.adt "RefMut" (.prod (.nat x.1) (.nat x.2)), hv_new] (.data .unit) none)
          fun _ => .ret x
    let b₀_pipe_lean : LLBCSharp.EraseBackClosure SpecE [] [] := fun _ => .ret ()
    let b₀_main_lean : LLBCSharp.EraseBackClosure SpecE [] [] := fun _ => .ret ()
    let v_back1 : BackClosure SpecE :=
      LLBCSharp.wrapBackClosure [eraseTyData (toSymbolicTy τ)] [.adt "RefMut" (.prod .nat .nat)] b₁_lean
    let v_back0_pipe : BackClosure SpecE := LLBCSharp.wrapBackClosure [] [] b₀_pipe_lean
    let v_back0_main : BackClosure SpecE := LLBCSharp.wrapBackClosure [] [] b₀_main_lean
    let resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF :=
      fun ℓ v shr => iprop(⌜ℓ = ℓ_rm ∧ v = v_rm_in ∧ shr = []⌝)
    let resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF :=
      fun _ _ _ _ => iprop(emp)
    let remAbs : LLBC.RegionVar → List DataVal → IProp GF :=
      fun _ _ => refMutAdtProj τ (LLBC.Iris.evalTySem lp.adtEnv τ) 0 γt
        (.prod (.nat x.1) (.nat x.2)) (.lit .unit)
    let outerChildEdge : LLBC.RegionVar → LLBC.RegionVar → List DataVal → IProp GF :=
      fun _ _ _ => iprop(emp)
    let remAbsShr : LLBC.RegionVar → IProp GF := fun _ => iprop(emp)
    let outerChildEdgeShr : LLBC.RegionVar → LLBC.RegionVar → IProp GF := fun _ _ => iprop(emp)
    have h_ed_nil : ([] : List LLBC.RegionVar).eraseDups = [] := rfl
    have hshr_nil : i.shrArgs = [] := by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        LLBCSharp.IrisWP.llbcShrLeavesNested, LLBCSharp.IrisWP.llbcShrLeaves,
        LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows,
        LLBCSharp.Ty.flatMut, LLBC.AdtSpec.flatMut, hnb_llbc] at hshr
      simp only [ite_self] at hshr
      exact LLBCSharp.IrisWP.ShrTokMatch.nil_iff.mp hshr
    unfold LLBCSharp.IrisWP.funSpecPostNested
    rw [hi_fd, hflat_sig, hn2_sig]
    dsimp only
    rw [hmut_sig]
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexists (.borrowMut ℓ_ret v_v), hv_cur, [v_back1, v_back0_pipe, v_back0_main], [],
      resBor, resLoan, remAbs, outerChildEdge, remAbsShr, outerChildEdgeShr
    isplitl []
    · ipureintro
      refine ⟨by simp [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        LLBCSharp.Ty.sizeof], htm_ret.isLLBC, rfl, ?_, htm_ret, ?_, ?_,
        (fun _ _ _ _ _ => .rfl), ?_, ?_⟩
      · simp [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          LLBC.Val.sizeof, LLBCSharp.Ty.sizeof]
      · have hlen_in := congrArg List.length hinner_eq
        dsimp only [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub,
          List.map_map, Function.comp_def] at hlen_in ⊢
        rw [hlen_in]
        rfl
      · simp [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          LLBCSharp.IrisWP.llbcShrLeavesNested, hnb]
      · intro ℓ v shr
        iintro ⟨%h1, %h2, %h3⟩
        isplitl [] <;> (ipureintro; exact ⟨h1, h2, h3⟩)
      · intro ℓ v shr hv
        iintro _
        isplitl [] <;> (ipureintro; trivial)
    isplitl [Hsl_v HI_v]
    · iapply (UnsafeAutomation.ownVal_borrowMut_intro γt ℓ_ret (a_rc.shift 1) v_v) $$ Haddr_ret
      iapply (LLBC.Iris.ownValCells_iff_ownVal hplain_sym.to_ownPlainVal.hasOuterLoan_false).mpr
      iexists vs_v; iframe Hsl_v
      iapply (LLBC.Iris.evalTySem_own_iff_ownVal hplain_v).mp $$ HI_v
    isplitl []
    · dsimp only [List.map, LLBCSharp.IrisWP.rawShrTokBag]; ipureintro; trivial
    isplitl [HΨ]
    · have hwrap := wrapReturnDataNested_refmutDerefMut (E := SpecE)
          (refmutDerefMutSigOf τ name).toSymbolicStub
          hmut_sig hreg10 hi_1 hi_0 hin1 hout1 hpin0 hpout0 hmin0 hmout0
          (dataToEraseTy (toSymbolicTy τ) z_cur) b₁_lean b₀_pipe_lean b₀_main_lean
      dsimp only [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, toDataVal] at hwrap
      rw [toDataVal_dataToEraseTy, hz_cur] at hwrap
      irevert HΨ; erw [hwrap]; iintro $
    · imodintro
      have hpair_eq :
          LLBCSharp.IrisWP.pairRegionsWithNestedBacks
            (refmutDerefMutSigOf τ name).toSymbolicStub.regions
            (LLBCSharp.nestedInnerRegionsOf (refmutDerefMutSigOf τ name).toSymbolicStub.regions
              ((refmutDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
              (refmutDerefMutSigOf τ name).toSymbolicStub.retTy)
            [v_back1, v_back0_pipe, v_back0_main] =
          [(1, Bool.false, [v_back1]), (0, Bool.true, [v_back0_pipe, v_back0_main])] := by
        rw [hinner_eq, hreg10]; rfl
      have hchild_len_1 :
          (refmutDerefMutSigOf τ name).toSymbolicStub.outerChildDataTysAt 1 = [] := by
        simp [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          LLBCSharp.FunDecl.outerChildDataTysAt, LLBCSharp.Ty.nestedMutInnerDataTysForOuter, hnb]
      erw [hpair_eq]
      iapply BI.BigSepL.bigSepL_cons.mpr
      isplitr []
      · -- Outer region `1` (`v_back1`)
        have hwait_1 :
            (LLBCSharp.nestedInnerRegionsOf (refmutDerefMutSigOf τ name).toSymbolicStub.regions
              ((refmutDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
              (refmutDerefMutSigOf τ name).toSymbolicStub.retTy).filter
              (fun ρ_in =>
                (LLBCSharp.outerRegionsOfInnerTys
                  ((refmutDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
                  (refmutDerefMutSigOf τ name).toSymbolicStub.retTy ρ_in).contains 1) = [0] := by
          rw [hinner_eq]
          simp [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
            LLBCSharp.outerRegionsOfInnerTys, LLBCSharp.outerRegionsOfInner,
            LLBCSharp.Ty.collectNestedOuterRegions, LLBCSharp.Ty.hasBorrows,
            LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows, LLBCSharp.Ty.flatMut,
            LLBC.AdtSpec.flatMut, LLBCSharp.Ty.containsRegion, LLBC.AdtSpec.containsRegion,
            LLBC.TyList.containsRegion, refMutSpec, hnb_llbc, hp0.2.1]
        have hbout_1 : LLBCSharp.IrisWP.llbcBorrowsOutListAtNested 1
            [("rm", LLBCSharp.Ty.refMut 1 (LLBCSharp.Ty.adt (refMutSpec 0 τ)))]
            [.borrowMut ℓ_rm v_rm_in] =
            [(ℓ_rm, LLBCSharp.Ty.adt (refMutSpec 0 τ))] := by
          simp [LLBCSharp.IrisWP.llbcBorrowsOutListAtNested, LLBCSharp.IrisWP.llbcBorrowsOutAtNested]
        rw [hwait_1, hchild_len_1, hv_in_llbc, hshr_nil]
        dsimp only [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          LLBC.FunSig.emitBack, Bool.not_true,
          LLBCSharp.IrisWP.shrTokAt, List.map]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hbout_1]
        dsimp only [LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.llbcMutProjSlotsAt,
          LLBCSharp.IrisWP.adtShrSlotsAt, List.flatMap, List.zip, List.zipWith, List.map,
          List.flatten, List.append, List.nil_append, List.append_nil, List.filter, List.length]
        simp only [beq_self_eq_true, ↓reduceIte]
        unfold LLBCSharp.IrisWP.ConcreteAbsInterpOuterNestedG
        isplit
        · iintro %hfalse; cases hfalse
        · iintro %loanHVs %nestedIns %Φ_panic %Ψ %hlen_lh Hwp_b Hmut_in _ _ _
          obtain ⟨hv_new, rfl⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by simpa using hlen_lh)
          have hnot_nest : LLBCSharp.IrisWP.isNestedMutSlot (toSymbolicTy τ) = Bool.false := by
            simp [LLBCSharp.IrisWP.isNestedMutSlot, hnb]
          rcases nestedIns with _ | ⟨⟨_, _⟩, _⟩
          · irevert Hmut_in
            unfold LLBCSharp.IrisWP.absMutLoanInputsNested
            dsimp only [List.length, List.take, id]
            rw [hnot_nest]
            simp only [Bool.false_eq_true, ↓reduceIte]
            iintro ⟨⟨%v_new, Hmut_new, %hplain_new⟩, _⟩
            have hdt_new : DataValHasTy hv_new (eraseTyData (toSymbolicTy τ)) :=
              hplain_new.valHasType
            obtain ⟨y_new, hy_new⟩ := exists_of_dataValHasTy hdt_new
            have hb1 :
                v_back1 [hv_new] =
                  ITree.bind
                    (SpecE.call "refmut" "mut_exit"
                      [.adt "RefMut" (.prod (.nat x.1) (.nat x.2)), hv_new] (.data .unit) none)
                    fun _ => .ret [.adt "RefMut" (.prod (.nat x.1) (.nat x.2))] := by
              dsimp only [v_back1, b₁_lean]
              rw [show [hv_new] = LLBCSharp.toDataTupleD [eraseTyData (toSymbolicTy τ)] y_new from
                  by dsimp only [LLBCSharp.toDataTupleD]; rw [hy_new],
                LLBCSharp.wrapBackClosure_toDataTupleD]
              rw [ITree.bind_assoc]
              congr 1; funext _; rw [ITree.bind_ret]; rfl
            irevert Hwp_b
            unfold wpMWith
            rw [hb1, wpWith_bind_eq]
            iintro Hwp_b
            imod (wpWith_refmut_unpack hm'
                "mut_exit" [.adt "RefMut" (.prod (.nat x.1) (.nat x.2)), hv_new]
                (.data .unit) none _
                { Idx := Unit,
                  Pre := fun _ => iprop(True),
                  Post := fun _ _ => refMutModel x.2 (1 : _root_.Iris.Qp).half hv_new }
                (by simp [refMutMagicSpec])) $$ Hwp_b with ⟨%_, _, Hpost_exit⟩
            imod (refMutModel_update (by rw [_root_.Iris.Qp.half_add_half]) hv_new) $$
              Hrm_mod Hrm_cli with ⟨Hrm_mod', Hrm_cli'⟩
            ispecialize Hpost_exit $$ %() Hrm_cli'
            imod Hpost_exit with Hwp_ret_b
            irevert Hwp_ret_b; rw [wpWith_ret]; iintro Hfupd_Ψ
            imod Hfupd_Ψ with HΨ_b
            iunfold LLBC.Iris.mutLoanTok at Hmut_new
            icases Hmut_new with ⟨%a_v, #Haddr_v, Hcells_v⟩
            icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr_ret Haddr_v with %ha_v_eq
            subst ha_v_eq
            icases (LLBC.Iris.ownValCells_iff_ownVal hplain_new.to_ownPlainVal.hasOuterLoan_false).mp $$ Hcells_v with
              ⟨%vs_v_new, Hsl_v_new, Hown_v_new⟩
            have hplain_new_llbc : LLBC.OwnPlainValTyLLBC τ v_new hv_new := by
              simpa [toLLBCTy_toSymbolicTy] using (OwnPlainValTy.to_llbc.mp hplain_new)
            ihave ⟨%hlen_v_new, Hown_v_new⟩ :
                ⌜vs_v_new.length = τ.sizeof⌝ ∗ LLBC.Iris.ownVal (GF := GF) γt v_new vs_v_new $$ [Hown_v_new]
            · iunfold LLBC.Iris.ownVal at Hown_v_new
              icases Hown_v_new with ⟨Hc, Hno⟩
              icases LLBC.Iris.HasValConcretizes.length_eq $$ Hc with %hl
              isplitl []; · ipureintro; rw [hl, hplain_new_llbc.sizeof_eq]
              · unfold LLBC.Iris.ownVal; iframe Hc Hno
            ihave HI_new : (LLBC.Iris.evalTySem (GF := GF) lp.adtEnv τ).own γt v_new vs_v_new $$ [Hown_v_new]
            · iapply (LLBC.Iris.evalTySem_own_iff_ownVal hplain_new_llbc).mpr
              iexact Hown_v_new
            have hsym_out : LLBCSharp.IrisWP.SymTyMatchesOwn (.adt (refMutSpec 0 τ)) v_rm_in
                (.adt "RefMut" (.prod (.nat x.1) (.nat x.2))) :=
              .adt (.mk (by rfl) (.cons (.refl τ) .nil)) (by
                dsimp only [refMutSpec]; exact .prod (.nat x.1) (.nat x.2)) (by
                simp [refMutSpec_sizeof]) (by
                intro h; simp [LLBC.AdtSpec.hasBorrows] at h)
            imodintro
            iexists [.adt "RefMut" (.prod (.nat x.1) (.nat x.2))]
            isplitl []; · ipureintro; rfl
            iframe HΨ_b
            isplitl [Hsl_v_new HI_new Hm_rc Hrm_mod' Hrd_frag Hfv_none Hpk_rc Hpk_v Ho_f Ho_v Ho_rc Hsl_rm_back]
            · unfold LLBCSharp.IrisWP.concreteAbsMutOutputsNested
              dsimp only [List.length, List.take]
              simp only [LLBCSharp.IrisWP.isNestedMutSlot, LLBCSharp.Ty.hasBorrows,
                LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows, LLBCSharp.Ty.nestedMutShapeOk,
                LLBC.AdtSpec.flatMut, LLBC.TyList.flatMut, refMutSpec, List.isEmpty, hnb_llbc,
                Bool.not_false, Bool.true_or, Bool.false_or,
                Bool.and_true, ↓reduceIte]
              isplitr []
              · iexists v_rm_in, []
                isplitl [Hsl_v_new HI_new Hm_rc Hrm_mod' Hrd_frag Hfv_none Hpk_rc Hpk_v Ho_f Ho_v Ho_rc Hsl_rm_back]
                · unfold LLBC.Iris.mutLoanTok
                  iexists a_rm
                  iframe Haddr_rm
                  iapply (LLBC.Iris.ownValCells_iff_ownVal (v := v_rm_in) rfl).mpr
                  iexists [.ptr a_rc]
                  iframe Hsl_rm_back
                  unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
                  isplitl []; · ipureintro; exact ⟨rfl, by simp [refMutSpec_sizeof]⟩
                  erw [hadt.2 ρ' τ]
                  isplitl []; · ipureintro; simp [refMutSpec_sizeof]
                  unfold refMutSemAdtEntry refMutAdtOwn
                  iexists x.1, x.2, a_rc, cid_f, cid_v, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_rc,
                    γt, q_rc, v_new, hv_orig, hv_new, vs_v_new
                  isplitl []
                  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, hplain_new_llbc, hlen_v_new⟩
                  iframe Hreg HrdReg Hsl_v_new Hm_rc Hrm_mod' Hrd_frag Hfv_none Hpk_rc Hpk_v Ho_f Ho_v Ho_rc
                  iexact HI_new
                · isplitl []; · dsimp only [LLBCSharp.IrisWP.symRawShrTokBag]; ipureintro; trivial
                  isplitl []; · dsimp only [resBor]; ipureintro; exact ⟨rfl, rfl, rfl⟩
                  ipureintro
                  refine ⟨hsym_out, ?_⟩
                  dsimp only [LLBCSharp.IrisWP.symShrLeaves, refMutSpec]
                  exact LLBCSharp.IrisWP.SymShrTokMatch.nil_iff.mpr rfl
              · unfold LLBCSharp.IrisWP.concreteAbsMutOutputsNested; ipureintro; trivial
            isplitl []; · unfold LLBCSharp.IrisWP.concreteProjMut
                          simp only [List.take, List.drop]; ipureintro; trivial
            isplitl []
            · unfold LLBCSharp.IrisWP.absNestedLoanResiduals
              dsimp only [List.length, List.take]
              rw [hnot_nest]; simp only [Bool.false_eq_true, ↓reduceIte]
              unfold LLBCSharp.IrisWP.absNestedLoanResiduals; ipureintro; trivial
            isplitl []
            · iapply BI.BigSepL.bigSepL_singleton.mpr
              dsimp only [outerChildEdge]; ipureintro; trivial
            isplitl []
            · iapply BI.BigSepL.bigSepL_singleton.mpr
              dsimp only [outerChildEdgeShr]; ipureintro; trivial
            isplitl []; · unfold LLBCSharp.IrisWP.rawShrTokBag; ipureintro; trivial
            · unfold LLBCSharp.IrisWP.concreteProjShr; exact BI.true_intro
          · irevert Hmut_in
            unfold LLBCSharp.IrisWP.absMutLoanInputsNested
            dsimp only [List.length, List.take]
            rw [hnot_nest]; simp only [Bool.false_eq_true, ↓reduceIte]
            iintro ⟨_, Hbad⟩
            iexfalso
            iunfold LLBCSharp.IrisWP.absMutLoanInputsNested at Hbad
            iexact Hbad
      · -- Inner region `0` (`pipe_0` and `main_0`)
        iapply BI.BigSepL.bigSepL_singleton.mpr
        dsimp only
        simp only [↓reduceIte]
        have hrem_len_0 : ((refmutDerefMutSigOf τ name).toSymbolicStub.remSlotTysFor 0).length = 0 := rfl
        isplitl []
        · -- `pipe_0` (`v_back0_pipe`)
          have hpend_in_0 : LLBCSharp.IrisWP.llbcNestedPendingLoansListAt 0
              [("rm", LLBCSharp.Ty.refMut 1 (LLBCSharp.Ty.adt (refMutSpec 0 τ)))]
              [.borrowMut ℓ_rm v_rm_in] = [(ℓ_rm, .adt (refMutSpec 0 τ))] := by
            simp [LLBCSharp.IrisWP.llbcNestedPendingLoansListAt, LLBCSharp.IrisWP.llbcNestedPendingLoansAt,
              LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows,
              LLBCSharp.Ty.flatMut, LLBC.AdtSpec.flatMut, LLBCSharp.Ty.containsRegion,
              LLBC.AdtSpec.containsRegion, LLBC.TyList.containsRegion, refMutSpec,
              hnb_llbc, hcr0_llbc]
          have hparents_filt :
              (LLBCSharp.outerRegionsOfInnerTys
                  ((refmutDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
                  (refmutDerefMutSigOf τ name).toSymbolicStub.retTy 0).filter
                  (fun ρ' => (refmutDerefMutSigOf τ name).toSymbolicStub.regions.contains ρ') = [1] := by
            simp [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
              LLBCSharp.outerRegionsOfInnerTys, LLBCSharp.outerRegionsOfInner,
              LLBCSharp.Ty.collectNestedOuterRegions, LLBCSharp.Ty.hasBorrows,
              LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows, LLBCSharp.Ty.flatMut,
              LLBC.AdtSpec.flatMut, LLBCSharp.Ty.containsRegion, LLBC.AdtSpec.containsRegion,
              LLBC.TyList.containsRegion, refMutSpec, hnb, hnb_llbc, hcr0_llbc, hp0.2.1, h_ed1]
          have hparents_0 :
              ((LLBCSharp.outerRegionsOfInnerTys
                  ((refmutDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
                  (refmutDerefMutSigOf τ name).toSymbolicStub.retTy 0).filter
                  (fun ρ' => (refmutDerefMutSigOf τ name).toSymbolicStub.regions.contains ρ')).map
                (fun ρ' => (ρ', ((refmutDerefMutSigOf τ name).toSymbolicStub.outerChildDataTysAt ρ').length)) =
                [(1, 0)] := by
            rw [hparents_filt, List.map_singleton, hchild_len_1]
            rfl
          have hpend_out_0 : LLBCSharp.IrisWP.llbcNestedPendingBorrowsAt 0
              (refmutDerefMutSigOf τ name).toSymbolicStub.retTy (.borrowMut ℓ_ret v_v) = [] := by
            simp [LLBCSharp.IrisWP.llbcNestedPendingBorrowsAt, LLBCSharp.IrisWP.llbcNestedPendingLoansAt,
              refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, hnb]
          rw [hparents_0, hpend_out_0, hrem_len_0, hv_in_llbc]
          dsimp only [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
            LLBC.FunSig.emitBack, Bool.not_true, List.map]
          rw [hpend_in_0]
          unfold LLBCSharp.IrisWP.ConcreteAbsInterpPipeG
          isplit
          · iintro %hfalse; cases hfalse
          · iintro %pipeIns %Φ_panic %Ψ %hlen_p Hwp_p Hpin Hchild _Hchild_shr
            have hlen_p0 : pipeIns.length = 0 := by
              simpa [LLBCSharp.giveBackDataTy?, LLBCSharp.combineAdtBackTys,
                LLBCSharp.giveBackDataTyList?, LLBCSharp.combinePairBackTy,
                refMutSpec, hnb_llbc, hgb0] using hlen_p
            have hnil_p : pipeIns = [] := List.eq_nil_of_length_eq_zero hlen_p0
            subst hnil_p
            have hb_pipe : v_back0_pipe [] = ITree.ret [] := by
              dsimp only [v_back0_pipe, b₀_pipe_lean]
              rw [show ([] : List DataVal) = LLBCSharp.toDataTupleD [] () from rfl,
                LLBCSharp.wrapBackClosure_toDataTupleD]
              exact ITree.bind_ret () _
            irevert Hwp_p
            unfold wpMWith
            rw [hb_pipe, wpWith_ret]
            iintro Hfupd_Ψ
            imod Hfupd_Ψ with HΨ_p
            irevert Hpin
            simp only [LLBCSharp.IrisWP.concretePendingProjInputs,
              LLBCSharp.giveBackDataTy?, LLBCSharp.combineAdtBackTys,
              LLBCSharp.giveBackDataTyList?, LLBCSharp.combinePairBackTy,
              refMutSpec, hgb0, List.foldl, List.zip, List.zipWith,
              LLBCSharp.IrisWP.pendingProjLoanShrAtom,
              LLBCSharp.IrisWP.mkConcreteResCtx, resBor]
            iintro ⟨⟨%v_new, %shr_new, ⟨%_, %hv_new_eq, %hshr_new_eq⟩, Hproj_res⟩, _⟩
            subst hv_new_eq hshr_new_eq
            irevert Hproj_res
            dsimp only [LLBCSharp.IrisWP.ProjResShr]
            rw [LLBCSharp.IrisWP.ProjResShrCore_adt]
            dsimp only [LLBCSharp.IrisWP.adtProjListShr]
            erw [show LLBCSharp.IrisWP.adtShrBackIdxs [0] (refMutSpec 0 τ) = [0] from rfl]
            simp only [List.isEmpty, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
            iintro ⟨%_, Hadt_proj⟩
            ihave Hproj_atom :
                (LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (GF := GF)) (refMutSpec ρ' τ)).adtProj 0 γt
                  ((LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (GF := GF)) (refMutSpec ρ' τ)).projKeyOf
                    (.prod (.nat x.1) (.nat x.2)) .unit)
                  (.lit .unit) $$ [Hadt_proj]
            · iapply (BI.BigSepL.bigSepL_singleton (Φ := fun _ idx =>
                (LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (GF := GF)) (refMutSpec ρ' τ)).adtProj idx γt
                  ((LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (GF := GF)) (refMutSpec ρ' τ)).projKeyOf
                    (.prod (.nat x.1) (.nat x.2)) .unit)
                  (.lit .unit))).mp
              iexact Hadt_proj
            irevert Hproj_atom
            erw [hadt.2 ρ' τ]
            dsimp only [refMutSemAdtEntry]
            iintro Hproj_atom
            imodintro
            iexists []
            isplitl []; · ipureintro; rfl
            iframe HΨ_p
            isplitl []
            · simp only [LLBCSharp.IrisWP.concretePendingProjOutputs, List.drop_nil,
                List.take_nil]
              ipureintro; trivial
            · isplitl [Hproj_atom]
              · dsimp only [remAbs]; iexact Hproj_atom
              · dsimp only [remAbsShr]; ipureintro; trivial
        · -- `main_0` (`v_back0_main`)
          have hmut_0 : LLBCSharp.IrisWP.llbcMutProjSlotsAt 0
              (LLBCSharp.Ty.refMut 1 (LLBCSharp.Ty.adt (refMutSpec 0 τ)))
              (.borrowMut ℓ_rm v_rm_in) = [] := by
            simp [LLBCSharp.IrisWP.llbcMutProjSlotsAt]
          have hnest_mut_0 : LLBCSharp.IrisWP.llbcNestedParamMutSlotsAt 0
              (LLBCSharp.Ty.refMut 1 (LLBCSharp.Ty.adt (refMutSpec 0 τ)))
              (.borrowMut ℓ_rm v_rm_in) = [] := by
            simp [LLBCSharp.IrisWP.llbcNestedParamMutSlotsAt,
              LLBCSharp.giveBackDataTy?, LLBCSharp.combineAdtBackTys,
              LLBCSharp.giveBackDataTyList?, LLBCSharp.combinePairBackTy,
              refMutSpec, hgb0]
          have hret_nest_mut_0 : LLBCSharp.IrisWP.llbcNestedRetMutProjSlotsAt 0
              (refmutDerefMutSigOf τ name).toSymbolicStub.retTy (.borrowMut ℓ_ret v_v) = [] := by
            simp [LLBCSharp.IrisWP.llbcNestedRetMutProjSlotsAt, LLBCSharp.IrisWP.llbcNestedParamMutSlotsAt,
              refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, hnb]
          have hret_nest_shr_0 : LLBCSharp.IrisWP.llbcNestedAdtShrSlotsAt 0
              (refmutDerefMutSigOf τ name).toSymbolicStub.retTy (.borrowMut ℓ_ret v_v) = [] := by
            simp [LLBCSharp.IrisWP.llbcNestedAdtShrSlotsAt, refmutDerefMutSigOf,
              LLBC.FunSig.toSymbolicStub, toSymbolicTy, hnb]
          have hparam_shr_0 : LLBCSharp.IrisWP.llbcNestedAdtShrSlotsAt 0
                (LLBCSharp.Ty.refMut 1 (LLBCSharp.Ty.adt (refMutSpec 0 τ)))
                (.borrowMut ℓ_rm v_rm_in) =
              [(.adt (refMutSpec 0 τ), v_rm_in)] := by
            simp [LLBCSharp.IrisWP.llbcNestedAdtShrSlotsAt, LLBCSharp.IrisWP.adtShrSlotsAt,
              v_rm_in, LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows,
              LLBCSharp.Ty.flatMut, LLBC.AdtSpec.flatMut, LLBCSharp.Ty.containsRegion,
              LLBC.AdtSpec.containsRegion, LLBC.TyList.containsRegion, refMutSpec,
              hnb_llbc, hcr0_llbc]
          rw [hrem_len_0, hv_in_llbc, hshr_nil]
          dsimp only [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
            LLBC.FunSig.emitBack, Bool.not_true,
            List.map] at hret_nest_mut_0 hret_nest_shr_0 ⊢
          rw [hret_nest_mut_0, hret_nest_shr_0]
          simp only [LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.llbcMutProjSlotsAt,
            LLBCSharp.IrisWP.adtShrSlotsAt, LLBCSharp.IrisWP.llbcBorrowsOutListAtNested,
            LLBCSharp.IrisWP.llbcBorrowsOutAtNested, LLBCSharp.IrisWP.shrTokAt,
            List.flatMap_cons, List.flatMap_nil, List.zip_cons_cons, List.zip_nil_left,
            List.map_nil, List.append_nil, List.nil_append, List.filter]
          rw [hnest_mut_0, hparam_shr_0]
          simp only [show (1 == 0) = Bool.false from rfl, Bool.false_eq_true, ↓reduceIte]
          unfold LLBCSharp.IrisWP.ConcreteAbsInterpMainNestedG
          isplit
          · iintro %hfalse; cases hfalse
          · iintro %mainIns %Φ_panic %Ψ %hlen_m Hwp_m _ _ Hrem _Hrem_shr _ _
            have hnil_m : mainIns = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen_m)
            subst hnil_m
            have hb_main : v_back0_main [] = ITree.ret [] := by
              dsimp only [v_back0_main, b₀_main_lean]
              rw [show ([] : List DataVal) = LLBCSharp.toDataTupleD [] () from rfl,
                LLBCSharp.wrapBackClosure_toDataTupleD]
              exact ITree.bind_ret () _
            irevert Hwp_m
            unfold wpMWith
            rw [hb_main, wpWith_ret]
            iintro Hfupd_Ψ
            imod Hfupd_Ψ with HΨ_m
            imodintro
            iexists []
            isplitl []; · ipureintro; rfl
            iframe HΨ_m
            isplitl []; · unfold LLBCSharp.IrisWP.concreteAbsMutOutputs
                          dsimp only [List.length, List.take]; ipureintro; trivial
            isplitl []; · unfold LLBCSharp.IrisWP.concreteProjMut
                          dsimp only [List.length, List.drop]; ipureintro; trivial
            isplitl []; · unfold LLBCSharp.IrisWP.rawShrTokBag; ipureintro; trivial
            · dsimp only [LLBCSharp.IrisWP.concreteProjShr]
              isplitr []
              · dsimp only [LLBCSharp.IrisWP.ProjResShr]
                rw [LLBCSharp.IrisWP.ProjResShrCore_adt]
                dsimp only [LLBCSharp.IrisWP.adtProjListShr]
                erw [show LLBCSharp.IrisWP.adtShrBackIdxs [0] (refMutSpec 0 τ) = [0] from rfl]
                simp only [List.isEmpty, refMutSpec, Bool.not_true, Bool.false_or,
                  Bool.false_eq_true, ↓reduceIte]
                isplitl []
                · ipureintro
                  exact .mk (by rfl) (.cons (.refl τ) .nil)
                · iapply (BI.BigSepL.bigSepL_singleton (Φ := fun _ idx =>
                    (LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (GF := GF)) (refMutSpec ρ' τ)).adtProj idx γt
                      ((LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (GF := GF)) (refMutSpec ρ' τ)).projKeyOf
                        (.prod (.nat x.1) (.nat x.2)) .unit)
                      (.lit .unit))).mpr
                  erw [hadt.2 ρ' τ]
                  dsimp only [refMutSemAdtEntry]
                  iexact Hrem
              · ipureintro; trivial

private theorem refcell3_flag_clear_step {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [RefMutGpreS GF]
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF)
    (γt : LLBC.ThreadId) (rcid rmid γ_rd γ_pk γ_sh_f γ_sh_v γ_rc : _root_.Iris.GName)
    (a_rc : PL.Addr) (cid_f cid_v : LLBC.CellId) (q : _root_.Iris.Qp)
    (hv_orig hv_cur : LLBCSharp.DataVal) (v_v : LLBC.Val) (vs_v : PL.PLVal)
    (hplain_v : LLBC.OwnPlainValTyLLBC τ v_v hv_cur) (hlen_v : vs_v.length = τ.sizeof) :
    ⊢@{IProp GF}
      _root_.Iris.CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_f) γ_sh_f
        (LLBC.Iris.P_pcell a_rc .int cid_f γ_sh_f) -∗
      _root_.Iris.CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_v) γ_sh_v
        (LLBC.Iris.P_pcell (a_rc.shift 1) τ cid_v γ_sh_v) -∗
      _root_.Iris.CancelableInvariant.cinv ((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ rcid) γ_rc
        (P_refcell3 τ I_T γt rcid γ_rd γ_pk γ_sh_f γ_rc cid_f cid_v) -∗
      _root_.Iris.CancelableInvariant.own γ_sh_f q.half -∗
      _root_.Iris.CancelableInvariant.own γ_sh_v q.half -∗
      _root_.Iris.CancelableInvariant.own γ_rc q.half -∗
      refCell3Model rcid (1 : _root_.Iris.Qp).half (hv_orig, -1) -∗
      refCellPark γ_pk (1 : _root_.Iris.Qp).half q.half -∗
      (γ_rd ↪◯MAP[rmid]{.own (1 : _root_.Iris.Qp).half} ((1 : _root_.Iris.Qp), LLBC.Val.lit (.int 0))) -∗
      (γ_rd ↪◯MAP[rmid]{.own (1 : _root_.Iris.Qp).half} ((1 : _root_.Iris.Qp), LLBC.Val.lit (.int 0))) -∗
      ((a_rc.shift 1) ↦slice{.own 1} vs_v) -∗
      I_T.own γt v_v vs_v -∗
      LLBC.Iris.pcellFrag cid_v none -∗
      LLBC.Iris.pcellPark cid_v (1 : _root_.Iris.Qp).half q.half -∗
      WP (PL.Iris.Expr.atomicStore (.val (.val [.ptr a_rc])) (.val (.val [.lit (.int 0)]))) @ st; E
        [{ fun rv => iprop(⌜rv = .unit⌝ ∗
            refCell3Model rcid (1 : _root_.Iris.Qp).half (hv_cur, 0) ∗
            _root_.Iris.CancelableInvariant.own γ_sh_f q ∗
            _root_.Iris.CancelableInvariant.own γ_sh_v q ∗
            _root_.Iris.CancelableInvariant.own γ_rc q) }] := by
  letI := I_T.timeless_own
  haveI : ∀ γt c v, BI.Timeless (PROP := IProp GF) (cellInnerPerm I_T γt c v) := fun γt c v => by
    unfold cellInnerPerm; infer_instance
  iintro #Hcf #Hcv #Hrc Hof Hov Horc Hm_in Hpk_in Hrd_frag1 Hrd_frag2 Hsl_v HI_v Hfv_none Hpk_v
  ihave Hrd_frag :
      (γ_rd ↪◯MAP[rmid]{.own 1} ((1 : _root_.Iris.Qp), LLBC.Val.lit (.int 0))) $$ [Hrd_frag1 Hrd_frag2]
  · have hfrac_eq :
        (γ_rd ↪◯MAP[rmid]{.own 1} ((1 : _root_.Iris.Qp), LLBC.Val.lit (.int 0)) : IProp GF) =
        (γ_rd ↪◯MAP[rmid]{.own ((1 : _root_.Iris.Qp).half + (1 : _root_.Iris.Qp).half)}
          ((1 : _root_.Iris.Qp), LLBC.Val.lit (.int 0))) := by
      rw [_root_.Iris.Qp.half_add_half]
    rw [hfrac_eq]
    iapply (_root_.Iris.ghost_map_elem_fractional (H := NatMapF) γ_rd rmid
        ((1 : _root_.Iris.Qp), LLBC.Val.lit (.int 0))).fractional
        (1 : _root_.Iris.Qp).half (1 : _root_.Iris.Qp).half |>.mpr
    isplitl [Hrd_frag1]
    · iexact Hrd_frag1
    · iexact Hrd_frag2
  iapply (_root_.Iris.twp.atomic (s := st) (E₁ := E)
      (E₂ := (E \ ↑((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ rcid)) \ ↑(LLBC.Iris.pcellN .@ cid_f)))
  have hsub_rc := CoPset.subseteq_trans (libSyncN_tag_sub_syncN 0 rcid) hsub
  imod _root_.Iris.CancelableInvariant.acc hsub_rc $$ Hrc Horc with ⟨HP_rc, Horc_acc, Hclose_rc⟩
  iunfold P_refcell3 at HP_rc
  icases HP_rc with (HP_unb | HP_mut | HP_leak)
  · icases HP_unb with >⟨%_, %_, %_, -, -, -, Hm_bad, -⟩
    icases refCell3Model_agree $$ Hm_in Hm_bad with %heq_bad
    exfalso; injection heq_bad with _ hflag_bad; cases hflag_bad
  · icases HP_mut with >⟨%hv_m, %rmid_m, %q_m, Hff, Hm_rc, Hrd_map, Hpk_m, Hof_m, Horc_m⟩
    icases refCell3Model_agree $$ Hm_in Hm_rc with %heq_m
    injection heq_m with hhv_eq _
    subst hhv_eq
    icases (_root_.Iris.ghost_map_lookup (H := NatMapF)) $$ Hrd_map Hrd_frag with %hlk
    have hrm_eq : rmid_m = rmid := Classical.byContradiction fun hne => by
      have hnone : _root_.Iris.Std.PartialMap.get? (M := NatMapF) (singletonRdMap rmid_m) rmid = none := by
        dsimp only [singletonRdMap]
        rw [_root_.Iris.Std.LawfulPartialMap.get?_insert_ne (M := NatMapF) hne,
          show (_root_.Iris.Std.PartialMap.empty : NatMapF (_root_.Iris.Qp × LLBC.Val)) = ∅ from rfl]
        exact _root_.Iris.Std.LawfulPartialMap.get?_empty (M := NatMapF) rmid
      rw [hnone] at hlk
      cases hlk
    subst hrm_eq
    icases refCellPark_agree $$ Hpk_m Hpk_in with ⟨⟨_, %hq_eq⟩, Hpk_m, Hpk_in⟩
    subst hq_eq
    ihave Hpk_1 : refCellPark γ_pk 1 q.half $$ [Hpk_m Hpk_in]
    · have hpk_eq :
          refCellPark (GF := GF) γ_pk 1 q.half =
          refCellPark γ_pk ((1 : _root_.Iris.Qp).half + (1 : _root_.Iris.Qp).half) q.half := by
        rw [_root_.Iris.Qp.half_add_half]
      rw [hpk_eq]
      iapply refCellPark_combine
      iframe Hpk_m Hpk_in
    have hsub_f := pcellN_cid_sub_diff_libSyncN cid_f 0 rcid hsub
    imod _root_.Iris.CancelableInvariant.acc hsub_f $$ Hcf Hof with ⟨HP_f, Hof_acc, Hclose_f⟩
    iunfold LLBC.Iris.P_pcell at HP_f
    icases HP_f with (>⟨%vs_f, %q_f, %hlen_f, Ha_f, Haf, Hpk_f⟩ | >⟨%q_f, Haf_none, -, -⟩)
    · icases LLBC.Iris.pcellAuth_frag_agree $$ Haf Hff with %heq_f
      injection heq_f with heq_f'
      subst heq_f'
      irevert Ha_f
      rw [(PL.Iris.pointsToSlice_singleton a_rc (.own 1) (PL.Cell.lit (PL.Lit.int (-1)))).to_eq]
      iintro Ha_f
      imod (LLBC.Iris.pcellAuth_frag_update [PL.Cell.lit (PL.Lit.int 0)]) $$ Haf Hff with ⟨Haf', Hff'⟩
      imod (refCell3Model_update (_root_.Iris.Qp.half_add_half 1) (hv_cur, 0)) $$ Hm_in Hm_rc with ⟨Hm_in', Hm_rc'⟩
      imod (_root_.Iris.ghost_map_delete (H := NatMapF)) $$ Hrd_map Hrd_frag with Hrd_map'
      irevert Hrd_map'; rw [singletonRdMap_delete]; iintro Hrd_map'
      imodintro
      iapply (PL.Iris.twp_atomic_store (addr := a_rc) (old_c := .lit (.int (-1))) (c := .lit (.int 0))) $$ Ha_f
      iintro Ha_f'
      irevert Ha_f'
      rw [← (PL.Iris.pointsToSlice_singleton a_rc (.own 1) (PL.Cell.lit (PL.Lit.int 0))).to_eq]
      iintro Ha_f'
      imod Hclose_f $$ [Ha_f' Haf' Hpk_f] with -
      · unfold LLBC.Iris.P_pcell
        ileft
        iexists [PL.Cell.lit (PL.Lit.int 0)], q_f
        isplitl []; · ipureintro; rfl
        iframe Ha_f' Haf' Hpk_f
      imod (LLBC.Iris.pcell_checkin (pcellN_cid_sub_diff_libSyncN cid_v 0 rcid hsub))
        $$ Hcv [] Hsl_v Hfv_none Hpk_v Hov with ⟨Hfv_some, Hov_full⟩
      · ipureintro; exact hlen_v
      imod Hclose_rc $$ [Hff' Hfv_some HI_v Hm_rc' Hrd_map' Hpk_1] with -
      · unfold P_refcell3
        ileft
        iexists v_v, hv_cur, q.half
        isplitl []; · ipureintro; exact hplain_v
        iframe Hff' Hm_rc' Hrd_map' Hpk_1
        unfold cellInnerPerm
        iexists vs_v; iframe Hfv_some HI_v
      ihave Hof_full : _root_.Iris.CancelableInvariant.own γ_sh_f q $$ [Hof_acc Hof_m]
      · have hqf :
            _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_f q =
            _root_.Iris.CancelableInvariant.own γ_sh_f (q.half + q.half) := by
          rw [_root_.Iris.Qp.half_add_half]
        rw [hqf]
        iapply (_root_.Iris.Fractional.fractional
          (Φ := fun p => _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_f p) q.half q.half).mpr
        iframe Hof_acc Hof_m
      ihave Horc_full : _root_.Iris.CancelableInvariant.own γ_rc q $$ [Horc_acc Horc_m]
      · have hqrc :
            _root_.Iris.CancelableInvariant.own (GF := GF) γ_rc q =
            _root_.Iris.CancelableInvariant.own γ_rc (q.half + q.half) := by
          rw [_root_.Iris.Qp.half_add_half]
        rw [hqrc]
        iapply (_root_.Iris.Fractional.fractional
          (Φ := fun p => _root_.Iris.CancelableInvariant.own (GF := GF) γ_rc p) q.half q.half).mpr
        iframe Horc_acc Horc_m
      imodintro
      isplitl []; · ipureintro; rfl
      iframe Hm_in' Hof_full Hov_full Horc_full
    · icases LLBC.Iris.pcellAuth_frag_agree $$ Haf_none Hff with %habs
      cases habs
  · icases HP_leak with >⟨%_, %_, %_, %_, -, -, -, -, -, -, Hpk_leak⟩
    icases refCellPark_one_l $$ Hpk_leak Hpk_in with %habs
    cases habs

theorem refmutDrop_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF] [RefMutGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hadt : HasRefMutAdtEnv (hlc := hlc) (GF := GF) lp.adtEnv)
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (ht_nr : llbcTyHasNoRegions τ = Bool.true := by rfl)
    {name : String} (hfind_sem : lp.fnEnv name = some (refmutDropExternOf τ hnb name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasRefMutMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (refmutDropExternOf τ hnb name) := by
  intro _ hm
  refine externFnBodySound_of_fnLean (ef := refmutDropExternOf τ hnb name)
    (fLean := refmutDropFnOf τ hnb name) hfind_sem rfl ?_
  intro instGS γt E hsub i hi_fn hi_fd args hl_llbc hl_hvs hargs_eq htm hshr
  letI : LLBC.Iris.LLBCGS hlc GF := instGS
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' := hasRefMutMagicSpecs_of_gs_eq (hlc := hlc) (GF := GF) rfl hm
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls; rw [hi_fd] at h
    simpa [refmutDropExternOf, ExternFun.ofFnLean, refmutDropSigOf, LLBC.FunSig.toSymbolicStub] using h
  obtain ⟨vs_in, hvs_in⟩ := UnsafeAutomation.list_exists_1_of_len_eq hlen_pls
  obtain ⟨v_rm, hv_rm⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by
    simpa [refmutDropExternOf, ExternFun.ofFnLean, refmutDropSigOf,
      LLBC.FunSig.toSymbolicStub] using hl_llbc)
  have hm_any := fun R => llbcTy_hasMutBorrowsIn_false_of_sym hnb R
  have h_tys : (refmutDropExternOf τ hnb name).sig.toSymbolicStub.params.map Prod.snd =
      [.adt (refMutSpec 0 τ)] := by
    simp [refmutDropSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, refMutSpec]
  let x : Nat × Nat := cast (congrArg LLBCSharp.EraseTuple h_tys) args
  have hargs_cast : args = cast (congrArg LLBCSharp.EraseTuple h_tys).symm x :=
    cast_tuple_pair (congrArg LLBCSharp.EraseTuple h_tys) args
  have hhvs_eq : i.arg_hvs = [.adt "RefMut" (.prod (.nat x.1) (.nat x.2))] := by
    rw [hargs_eq, hargs_cast]
    have hx : ∀ (ts : List LLBCSharp.Ty) (hts : ts = [.adt (refMutSpec 0 τ)]) (x' : Nat × Nat),
        LLBCSharp.toDataTuple ts (cast (congrArg LLBCSharp.EraseTuple hts).symm x') =
          [.adt "RefMut" (.prod (.nat x'.1) (.nat x'.2))] := by
      intro ts hts x'; subst hts; rfl
    exact hx _ h_tys x
  rw [hv_rm, hhvs_eq] at htm hshr
  simp only [refmutDropExternOf, ExternFun.ofFnLean, refmutDropSigOf, LLBC.FunSig.toSymbolicStub,
    toSymbolicTy, List.map, List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons,
    List.flatMap_nil, List.append_nil] at htm hshr
  cases htm with
  | cons htm₀ _ =>
    obtain ⟨ρ', ownAux_rm, vs_rm', hv_rm_eq, _⟩ := tyMatches_adt_refMut_inv ht_nr htm₀
    subst hv_rm_eq
    simp only [LLBCSharp.IrisWP.llbcShrLeaves] at hshr
    have hshr_nil : i.shrArgs = [] := LLBCSharp.IrisWP.ShrTokMatch.nil_iff.mp hshr
    let v_rm_in : LLBC.Val :=
      .adt (refMutSpec ρ' τ) (.prod (.nat x.1) (.nat x.2)) ownAux_rm vs_rm'
    letI := (LLBC.Iris.evalTySem (GF := GF) lp.adtEnv τ).timeless_own
    dsimp only [refmutDropExternOf, ExternFun.ofFnLean] at args ⊢
    iintro #Hprog #Hall Hargs _ Hwp %calleeEnv %paramBlocks %localBlocks' %retBlock
      %hframe Hret_sz Hret_sl Hblocks
    iclear Hprog Hall
    rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
    obtain ⟨b_rm, rfl⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by simpa [hvs_in] using hlen_pb)
    rcases localBlocks' with _ | _ <;> simp [refmutDropPLDeclOf] at hlen_lb
    have h_rm : calleeEnv "rm" = some b_rm := by simpa [refmutDropPLDeclOf] using henv "rm"
    have h_ret : calleeEnv "ret" = some retBlock := by simpa [refmutDropPLDeclOf] using henv "ret"
    irevert Hargs
    rw [hvs_in, hv_rm]
    dsimp only [List.zip, List.zipWith]
    iintro Hargs
    ihave ⟨_, Hown_rm⟩ : ⌜v_rm_in.isLLBC = Bool.true⌝ ∗
        LLBC.Iris.ownVal (GF := GF) γt v_rm_in vs_in $$ [Hargs]
    · iapply (BI.BigSepL.bigSepL_singleton (Φ := fun (_ : Nat) (p : PL.PLVal × LLBC.Val) =>
        iprop(⌜p.2.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal (GF := GF) γt p.2 p.1))
        (x := (vs_in, v_rm_in))).mp
      dsimp only [v_rm_in]
      iexact Hargs
    have hadt_rm :
        LLBC.Iris.ownVal (GF := GF) γt v_rm_in vs_in ⊢
          ⌜vs_in = vs_rm'⌝ ∗
          refMutAdtOwn τ (LLBC.Iris.evalTySem lp.adtEnv τ) γt
            (.prod (.nat x.1) (.nat x.2)) ownAux_rm vs_rm' := by
      unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
      erw [hadt.2 ρ' τ]
      dsimp only [refMutSemAdtEntry]
      iintro ⟨⟨%hvs, _⟩, ⟨_, Hadt⟩⟩
      isplitl []; · ipureintro; exact hvs
      · iexact Hadt
    icases hadt_rm $$ Hown_rm with ⟨%hvs_eq, Hadt⟩
    subst hvs_eq
    irevert Hadt
    unfold refMutAdtOwn
    iintro ⟨%rcid, %rmid, %a_rc, %cid_f, %cid_v, %γ_rd, %γ_pk, %γ_sh_f, %γ_sh_v, %γ_rc,
      %γt_orig, %q_rc, %v_v, %hv_orig, %hv_cur, %vs_v,
      ⟨%hmv, %haux, %hvs_rm, %hγ, %hplain_v, %hlen_v⟩,
      #Hreg, #HrdReg, Hsl_v, HI_v, Hm_rc, Hrm_mod, Hrd_frag, Hfv_none, Hpk_rc, Hpk_v,
      Ho_f, Ho_v, Ho_rc⟩
    injection hmv with hm1 hm2
    injection hm1 with hrcid_eq; injection hm2 with hrmid_eq
    subst hrcid_eq hrmid_eq haux hvs_rm hγ
    irevert Hblocks
    dsimp only [refmutDropPLDeclOf, List.map, List.zip, List.zipWith]
    rw [List.append_nil, PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
    iintro ⟨Hbrm_sz, Hbrm_sl, _⟩
    iapply LLBC.Iris.fupd_lwp
    irevert Hwp
    have h_tys_sig : (refmutDropSigOf τ name).toSymbolicStub.params.map Prod.snd =
        [.adt (refMutSpec 0 τ)] := h_tys
    have hargs_cast_sig : args = cast (congrArg LLBCSharp.EraseTuple h_tys_sig).symm x := hargs_cast
    have hwp_rw : refmutDropFnOf τ hnb name args =
        refmutDropFnOf τ hnb name (cast (by simp [refmutDropSigOf, LLBC.FunSig.toSymbolicStub,
          toSymbolicTy, refMutSpec, LLBC.AdtSpec.model, LLBCSharp.EraseTuple,
          LLBCSharp.eraseTy]) x) := by
      rw [hargs_cast_sig]; rfl
    rw [hwp_rw]
    erw [cast_eq]
    dsimp only [refmutDropFnOf]
    have hret_eq : Unit = LLBCSharp.EraseReturn (E := SpecE) (refmutDropSigOf τ name).toSymbolicStub := by
      simp [LLBCSharp.EraseReturn, refmutDropSigOf, LLBC.FunSig.toSymbolicStub,
        LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows,
        LLBC.AdtSpec.hasMutBorrowsIn, LLBC.TyList.hasMutBorrowsIn, refMutSpec, hm_any,
        LLBCSharp.eraseTy]
    erw [wpWith_cast_ret _ hret_eq]
    dsimp only [refmutDropCore]
    rw [wpWith_bind_eq]
    iintro Hwp
    imod (wpWith_refmut_unpack hm'
        "drop" [.adt "RefMut" (.prod (.nat x.1) (.nat x.2))]
        (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)) _
        { Idx := LLBCSharp.DataVal,
          Pre := fun hv => iprop(refMutModel x.2 (1 : _root_.Iris.Qp).half hv ∗
            refMutGuardCinvTok τ γt x.1 x.2),
          Post := fun hv r => iprop(⌜LLBC.toDataValD (eraseTyData (toSymbolicTy τ)) r = hv⌝) }
        (by simp [refMutMagicSpec]; funext _; rfl))
        $$ Hwp with ⟨%hv_spec, ⟨Hrm_cli, Htok⟩, Hpost_drop⟩
    icases refMutModel_agree $$ Hrm_mod Hrm_cli with %heq_hv
    subst heq_hv
    icases unpack_refMutGuardCinvTok $$ Htok with
      ⟨%a_rc', %cid_f', %cid_v', %γ_rd', %γ_pk', %γ_sh_f', %γ_sh_v', %γ_rc', %q_rc',
        #Hreg', #HrdReg', Hrd_frag2, #Hcf, #Hcv, #Hrc⟩
    icases refMutReg_agree_unpack $$ Hreg Hreg' with %heq_reg
    simp only [Prod.mk.injEq] at heq_reg
    rcases heq_reg with ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl⟩
    have hplain_sym : OwnPlainValTy (toSymbolicTy τ) v_v hv_cur := by
      apply OwnPlainValTy.to_llbc.mpr; simpa [toLLBCTy_toSymbolicTy] using hplain_v
    obtain ⟨z_cur, hz_cur⟩ := exists_of_dataValHasTy hplain_sym.valHasType
    ispecialize Hpost_drop $$ %z_cur []
    · ipureintro; exact hz_cur
    imod Hpost_drop with Hwp_exit
    irevert Hwp_exit
    rw [toDataVal_dataToEraseTy, hz_cur]
    iintro Hwp_exit
    imod (wpWith_refcell3_unpack hm'
        "mut_exit" [.adt "RefCell" (.nat x.1), hv_cur]
        (.data .unit) (some (1, .bot τ)) _
        { Idx := Unit,
          Pre := fun _ => iprop(⌜LLBCSharp.DataValHasTy hv_cur (eraseTyData (toSymbolicTy τ))⌝),
          Post := fun _ _ => iprop(refCell3Model x.1 (1 : _root_.Iris.Qp).half (hv_cur, 0)) }
        (by simp [refCell3MagicSpec]))
        $$ Hwp_exit with ⟨%_, _, Hpost_exit⟩
    imodintro
    iapply LLBC.Iris.lwp_of_wp
    iapply _root_.Iris.wp_fupd
    dsimp only [refmutDropExternOf, ExternFun.ofFnLean, refmutDropPLDeclOf]
    irevert Hret_sl; dsimp only [List.replicate]; iintro Hret_sl
    rw [List.append_nil]
    iapply (wp_refmut_drop_pl_body h_rm h_ret) $$ Hret_sz Hret_sl [Hbrm_sz Hbrm_sl]
      [Hcf Hcv Hrc Ho_f Ho_v Ho_rc Hm_rc Hpk_rc Hrd_frag Hrd_frag2 Hsl_v HI_v Hfv_none Hpk_v]
    · rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
      iframe Hbrm_sz Hbrm_sl
    · iapply (refcell3_flag_clear_step hsub τ (LLBC.Iris.evalTySem lp.adtEnv τ) γt
        x.1 x.2 γ_rd γ_pk γ_sh_f γ_sh_v γ_rc a_rc cid_f cid_v q_rc
        hv_orig hv_cur v_v vs_v hplain_v hlen_v)
        $$ Hcf Hcv Hrc Ho_f Ho_v Ho_rc Hm_rc Hpk_rc Hrd_frag Hrd_frag2 Hsl_v HI_v Hfv_none Hpk_v
    iintro !> ⟨Hm_out, Hof_full, Hov_full, Horc_full⟩
    ispecialize Hpost_exit $$ %() Hm_out
    imod Hpost_exit with HΨ
    dsimp only [refmutDropExternOf, ExternFun.ofFnLean] at hi_fd
    have hno_mut_sig : i.fd.hasMutSignature = Bool.false := by
      simp [hi_fd, refmutDropSigOf, LLBC.FunSig.toSymbolicStub,
        LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows,
        LLBC.AdtSpec.hasMutBorrowsIn, LLBC.TyList.hasMutBorrowsIn, refMutSpec, hm_any]
    have hproj_sig : i.fd.hasProjSig = Bool.true := by
      rw [hi_fd]
      simp [refmutDropSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasProjSig,
        LLBCSharp.Ty.hasProjTy, toSymbolicTy, refMutSpec]
      left; intro h; cases h
    have htm_ret : TyMatchesLLBC i.fd.retTy (.lit .unit) (.lit .unit) := by
      rw [hi_fd]; exact .plain (by rfl) .unit
    have hgb_τ0 : LLBCSharp.giveBackDataTyLLBC? [0] τ = none :=
      (giveBackDataTyList?_none_of_noBorrows [0]).2.2 τ
        (by rwa [← LLBCSharp.toSymbolicTy_hasBorrows])
    unfold LLBCSharp.IrisWP.funSpecPost
    simp only [hno_mut_sig, hproj_sig, Bool.false_eq_true, ↓reduceIte]
    iexists (.lit .unit), (.lit .unit), [], []
    isplitl []
    · ipureintro
      refine ⟨by simp [hi_fd, refmutDropSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          LLBCSharp.Ty.sizeof],
        rfl, rfl, by simp [hi_fd, refmutDropSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          LLBCSharp.Ty.sizeof, LLBC.Val.sizeof],
        htm_ret, rfl, ?_⟩
      simp [hi_fd, refmutDropSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        LLBCSharp.IrisWP.llbcShrLeaves]
    isplitl []; · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr; ipureintro; trivial
    isplitl []; · dsimp only [List.map, LLBCSharp.IrisWP.rawShrTokBag]; ipureintro; trivial
    isplitl [HΨ]
    · have hno_mut_stub : (refmutDropSigOf τ name).toSymbolicStub.hasMutSignature = Bool.false := by
        simpa [hi_fd] using hno_mut_sig
      have hcast_eq : cast (by rw [← hret_eq]) () =
          cast (show LLBCSharp.EraseReturn SpecE (refmutDropSigOf τ name).toSymbolicStub =
            LLBCSharp.eraseTy (refmutDropSigOf τ name).toSymbolicStub.retTy from by
              simp only [LLBCSharp.EraseReturn, hno_mut_stub, Bool.false_and,
                Bool.false_eq_true, ↓reduceIte]).symm
            (() : LLBCSharp.eraseTy (refmutDropSigOf τ name).toSymbolicStub.retTy) :=
        eq_of_heq ((cast_heq _ _).trans (cast_heq _ _).symm)
      have hwrap : LLBCSharp.wrapReturnData (refmutDropSigOf τ name).toSymbolicStub
          (cast (by rw [← hret_eq]) ()) = (.lit .unit, []) :=
        (congrArg (LLBCSharp.wrapReturnData (refmutDropSigOf τ name).toSymbolicStub) hcast_eq).trans
          ((wrapReturnData_eq_of_noMut (E := SpecE) _ hno_mut_stub _).trans rfl)
      irevert HΨ; erw [hwrap]; iintro $
    · imodintro
      rw [hi_fd]
      have hreg0 : (refmutDropSigOf τ name).toSymbolicStub.regions = [0] := rfl
      have hmut_in_0 : LLBCSharp.IrisWP.llbcMutProjSlotsAt 0
          (LLBCSharp.Ty.adt (refMutSpec 0 τ)) v_rm_in = [] := by
        simp [LLBCSharp.IrisWP.llbcMutProjSlotsAt, LLBCSharp.giveBackDataTy?,
          LLBCSharp.combineAdtBackTys, LLBCSharp.giveBackDataTyList?, hgb_τ0,
          LLBCSharp.combinePairBackTy, refMutSpec]
      have hshr_in_0 : LLBCSharp.IrisWP.adtShrSlotsAt 0
          (LLBCSharp.Ty.adt (refMutSpec 0 τ)) v_rm_in =
          [(LLBCSharp.Ty.adt (refMutSpec 0 τ), v_rm_in)] := by
        simp [LLBCSharp.IrisWP.adtShrSlotsAt, refMutSpec, LLBC.AdtSpec.hasBorrows,
          LLBC.AdtSpec.containsRegion]
      rw [hreg0, hv_rm, hshr_nil]
      dsimp only [refmutDropSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        LLBC.FunSig.emitBack,
        LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.llbcBorrowsOutListAt,
        LLBCSharp.IrisWP.llbcBorrowsOutAt, LLBCSharp.IrisWP.shrTokAt,
        List.flatMap, List.zip, List.zipWith, List.map, List.filter]
      iapply BI.BigSepL.bigSepL_singleton.mpr
      dsimp only
      rw [hmut_in_0, hshr_in_0]
      dsimp only [LLBCSharp.IrisWP.llbcMutProjSlotsAt, LLBCSharp.IrisWP.adtShrSlotsAt,
        List.flatten, List.append, List.nil_append, List.append_nil, List.map, Bool.not_false]
      have hadt_idxs : LLBCSharp.IrisWP.adtShrBackIdxs [0] (refMutSpec 0 τ) = [0] := by
        dsimp only [LLBCSharp.IrisWP.adtShrBackIdxs, refMutSpec]; rfl
      have hproj_emit :
          (iprop(refMutReg x.2 (x.1, a_rc, cid_f, cid_v, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_rc, γt, q_rc) ∗
            _root_.Iris.CancelableInvariant.own γ_sh_f q_rc ∗
            _root_.Iris.CancelableInvariant.own γ_sh_v q_rc ∗
            _root_.Iris.CancelableInvariant.own γ_rc q_rc) : IProp GF) ⊢
            LLBCSharp.IrisWP.concreteProjShr γt 0 [(LLBCSharp.Ty.adt (refMutSpec 0 τ), v_rm_in)] := by
        iintro ⟨#Hreg0, Hof0, Hov0, Horc0⟩
        unfold LLBCSharp.IrisWP.concreteProjShr
        unfold LLBCSharp.IrisWP.ProjResShr
        rw [LLBCSharp.IrisWP.ProjResShrCore_adt]
        rw [hadt_idxs]
        dsimp only [List.isEmpty, v_rm_in]
        simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        isplitl [Hof0 Hov0 Horc0]
        · isplitl []; · ipureintro; exact ⟨rfl, .cons (LLBC.Ty.EqUpToRegions.refl _) .nil⟩
          unfold LLBCSharp.IrisWP.adtProjListShr
          rw [hadt_idxs]
          iapply (BI.BigSepL.bigSepL_singleton (Φ := fun _ idx =>
            (LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (GF := GF)) (refMutSpec ρ' τ)).adtProj idx γt
              ((LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (GF := GF)) (refMutSpec ρ' τ)).projKeyOf
                ((ModelVal.nat x.1).prod (ModelVal.nat x.2)) .unit)
              (.lit .unit))).mpr
          erw [hadt.2 ρ' τ]
          dsimp only [refMutSemAdtEntry]
          rw [refMutAdtProj_zero]
          isplitl []; · ipureintro; rfl
          ileft
          iexists a_rc, cid_f, cid_v, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_rc, γt, q_rc
          isplitl []; · ipureintro; rfl
          iframe Hreg0 Hof0 Hov0 Horc0
        · unfold LLBCSharp.IrisWP.concreteProjShr; ipureintro; trivial
      unfold LLBCSharp.IrisWP.ConcreteAbsInterpProjG
      isplit
      · iintro _ ⟨Hbag, _⟩
        imodintro
        isplitl [Hbag]; · iexact Hbag
        · iapply hproj_emit; iframe Hreg Hof_full Hov_full Horc_full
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
        iframe HΨ_u
        isplitl []; · unfold LLBCSharp.IrisWP.concreteAbsMutOutputs
                      dsimp only [List.length, List.take]; ipureintro; trivial
        isplitl []; · unfold LLBCSharp.IrisWP.concreteProjMut
                      dsimp only [List.length, List.drop]; ipureintro; trivial
        isplitl []; · unfold LLBCSharp.IrisWP.rawShrTokBag; ipureintro; trivial
        · iapply hproj_emit; iframe Hreg Hof_full Hov_full Horc_full

end BodySoundness

/-! ## Section 4: Flagship Clients & End-to-End `PL` `.NotStuck` Adequacy -/

section Clients1And2

def refMutExternFuns : List (ExternFunNested SpecE) :=
  [ (refcell3NewExternOf .int).toNested,
    (refcell3IntoInnerExternOf .int).toNested,
    (refcell3BorrowMutExternOf .int rfl).toNested,
    refmutDerefMutExternOf .int rfl,
    (refmutDropExternOf .int rfl).toNested ]

theorem refMutExternFuns_wf : ∀ ef ∈ refMutExternFuns, ef.WellFormed := by
  intro ef hef
  simp only [refMutExternFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
  rcases hef with rfl | rfl | rfl | rfl | rfl
  · exact ExternFun.toNested_wellFormed (refcell3New_wellFormed .int) (by decide)
  · exact ExternFun.toNested_wellFormed (refcell3IntoInner_wellFormed .int) (by decide)
  · exact ExternFun.toNested_wellFormed (refcell3BorrowMut_wellFormed .int rfl) (by decide)
  · exact refmutDerefMut_wellFormed .int rfl
  · exact ExternFun.toNested_wellFormed (refmutDrop_wellFormed .int rfl) (by decide)

noncomputable def refMutExternFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv (refMutExternFuns.map fun ef => (ef.sig.name, ef.fSem)) fun _ => none

/-! ### Client 1: `main_refmut` (`refcell_borrow_mut`, `refmut_deref_mut` × 2, `refmut_drop`, `refcell_into_inner`) -/

def RM_RC  : TypedVar := Var.of "rc" (.adt (refCellSpec .int))
def RM_R1  : TypedVar := Var.of "r1" (.ref 0 (.adt (refCellSpec .int)))
def RM_G1  : TypedVar := Var.of "g1" (.adt (refMutSpec 0 .int))
def RM_GM1 : TypedVar := Var.of "gm1" (.refMut 1 (.adt (refMutSpec 0 .int)))
def RM_P1  : TypedVar := Var.of "p1" (.refMut 1 .int)
def RM_U1  : TypedVar := Var.of "u1" .unit
def RM_R2  : TypedVar := Var.of "r2" (.ref 0 (.adt (refCellSpec .int)))
def RM_G2  : TypedVar := Var.of "g2" (.adt (refMutSpec 0 .int))
def RM_GM2 : TypedVar := Var.of "gm2" (.refMut 1 (.adt (refMutSpec 0 .int)))
def RM_P2  : TypedVar := Var.of "p2" (.refMut 1 .int)
def RM_U2  : TypedVar := Var.of "u2" .unit
def RM_FIN : TypedVar := Var.of "fin" .int
def RM_C   : TypedVar := Var.of "c" .bool
def RM_RET : TypedVar := Var.of "ret" .unit

def mainRefmutDecl : LLBC.FunDecl :=
  { name := "main_refmut"
    regions := []
    params := []
    locals := [RM_RC.decl, RM_R1.decl, RM_G1.decl, RM_GM1.decl, RM_P1.decl, RM_U1.decl,
      RM_R2.decl, RM_G2.decl, RM_GM2.decl, RM_P2.decl, RM_U2.decl, RM_FIN.decl, RM_C.decl]
    retVar := RM_RET
    retTy := .unit
    body := seq [
      call RM_RC "refcell_new" [i 10],
      RM_R1.assign_to (RM_RC.borrowed Shr),
      call RM_G1 "refcell_borrow_mut" [RM_R1.moved],
      RM_GM1.assign_to (RM_G1.borrowed Mut),
      call RM_P1 "refmut_deref_mut" [RM_GM1.moved],
      (RM_P1.toPlace.deref).assign_to (RM_P1.toPlace.deref.copied.add (i 5)),
      call RM_U1 "refmut_drop" [RM_G1.moved],
      RM_R2.assign_to (RM_RC.borrowed Shr),
      call RM_G2 "refcell_borrow_mut" [RM_R2.moved],
      RM_GM2.assign_to (RM_G2.borrowed Mut),
      call RM_P2 "refmut_deref_mut" [RM_GM2.moved],
      (RM_P2.toPlace.deref).assign_to (RM_P2.toPlace.deref.copied.add (i 27)),
      call RM_U2 "refmut_drop" [RM_G2.moved],
      call RM_FIN "refcell_into_inner" [RM_RC.moved],
      RM_C.assign_to (RM_FIN.copied.eq (i 42)),
      assert_ RM_C.copied,
      RM_RET.assign_to u,
      ret
    ] }

/-! ### Safe `core::mem::forget` Helper (`forget_refmut`) & Client 2 (`forget_refmut_main`) -/

def forgetRefmutHelperDecl : LLBC.FunDecl :=
  { name := "forget_refmut"
    regions := [0]
    params := [("g", .adt (refMutSpec 0 .int))]
    locals := []
    retVar := RM_RET
    retTy := .unit
    body := seq [RM_RET.assign_to u, ret] }

def forgetRefmutDecl : LLBC.FunDecl :=
  { name := "forget_refmut_main"
    regions := []
    params := []
    locals := [RM_RC.decl, RM_R1.decl, RM_G1.decl, RM_GM1.decl, RM_P1.decl, RM_U1.decl, RM_FIN.decl, RM_C.decl]
    retVar := RM_RET
    retTy := .unit
    body := seq [
      call RM_RC "refcell_new" [i 10],
      RM_R1.assign_to (RM_RC.borrowed Shr),
      call RM_G1 "refcell_borrow_mut" [RM_R1.moved],
      RM_GM1.assign_to (RM_G1.borrowed Mut),
      call RM_P1 "refmut_deref_mut" [RM_GM1.moved],
      (RM_P1.toPlace.deref).assign_to (RM_P1.toPlace.deref.copied.add (i 32)),
      call RM_U1 "forget_refmut" [RM_G1.moved],
      call RM_FIN "refcell_into_inner" [RM_RC.moved],
      RM_C.assign_to (RM_FIN.copied.eq (i 42)),
      assert_ RM_C.copied,
      RM_RET.assign_to u,
      ret
    ] }

def refMutSymProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg [forgetRefmutHelperDecl, mainRefmutDecl, forgetRefmutDecl] ++
    refMutExternFuns.map (·.sig.toSymbolicStub)

#compile_llbc (eff := SpecE)
  (fnEnv := refMutExternFnEnv)
  refMutSymProg
  (LLBCSharp.toSymbolicFunDecl forgetRefmutHelperDecl)

noncomputable def refMutMainFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [ ("forget_refmut",
        LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl forgetRefmutHelperDecl) forget_refmut) ]
    refMutExternFnEnv

#compile_llbc (eff := SpecE)
  (fnEnv := refMutMainFnEnv)
  refMutSymProg
  (LLBCSharp.toSymbolicFunDecl mainRefmutDecl)

#compile_llbc (eff := SpecE)
  (fnEnv := refMutMainFnEnv)
  refMutSymProg
  (LLBCSharp.toSymbolicFunDecl forgetRefmutDecl)

noncomputable def refMutLinkedProg : LinkedProgNested SpecE :=
  { externFuns := refMutExternFuns
    safeFuns := [forgetRefmutHelperDecl, mainRefmutDecl, forgetRefmutDecl].map LLBCSharp.SafeFunDecl.ofDecl
    safeFnEnv := LLBCSharp.buildFnEnv
      [ ("forget_refmut",
          LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl forgetRefmutHelperDecl) forget_refmut),
        ("main_refmut",
          LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainRefmutDecl) main_refmut),
        ("forget_refmut_main",
          LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl forgetRefmutDecl) forget_refmut_main) ]
      fun _ => none
    adtEnv := fun {_ _ _} => refMutAdtEnvOrEmpty
    adtEnv_wf := fun {_ _ _} => refMutAdtEnvOrEmpty_wf }

theorem forget_refmut_borrowChecksSem :
    LLBCSharp.BorrowChecksSem refMutLinkedProg.toSymbolicProg refMutLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl forgetRefmutHelperDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl forgetRefmutHelperDecl) forget_refmut) := by
  prove_borrow_checks forget_refmut_borrow_checks

theorem main_refmut_borrowChecksSem :
    LLBCSharp.BorrowChecksSem refMutLinkedProg.toSymbolicProg refMutLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl mainRefmutDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainRefmutDecl) main_refmut) := by
  prove_borrow_checks main_refmut_borrow_checks

theorem forget_refmut_main_borrowChecksSem :
    LLBCSharp.BorrowChecksSem refMutLinkedProg.toSymbolicProg refMutLinkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl forgetRefmutDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl forgetRefmutDecl) forget_refmut_main) := by
  prove_borrow_checks forget_refmut_main_borrow_checks

private theorem wp_refcell3_mut_enter_step {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : RefMutMagicSpecsIn γt MSpec)
    (τ : LLBC.Ty) (rcid : Nat) (hv : LLBCSharp.DataVal)
    (hty : LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ)))
    (E : CoPset) (Φ_panic : IProp GF)
    (Ψ : Option (LLBCSharp.eraseDataTy (eraseTyData (toSymbolicTy τ))) → IProp GF) :
    ⊢@{IProp GF}
      (refCell3Model rcid (1 : _root_.Iris.Qp).half (hv, 0) -∗
      (∀ z : Option (LLBCSharp.eraseDataTy (eraseTyData (toSymbolicTy τ))),
        ⌜∃ r, z = some r ∧ LLBC.toDataValD (eraseTyData (toSymbolicTy τ)) r = hv⌝ -∗
        |={E}=> Ψ z) -∗
      wpWith MSpec E Φ_panic
        (SpecE.call "refcell3" "mut_enter" [.adt "RefCell" (.nat rcid)]
          (.optData (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ))) Ψ) := by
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
    (Ψ : LLBCSharp.eraseDataTy (eraseTyData (toSymbolicTy τ)) → IProp GF) :
    ⊢@{IProp GF}
      (refMutModel rmid (1 : _root_.Iris.Qp).half hv -∗
      (∀ z : LLBCSharp.eraseDataTy (eraseTyData (toSymbolicTy τ)),
        ⌜LLBC.toDataValD (eraseTyData (toSymbolicTy τ)) z = hv⌝ -∗ |={E}=> Ψ z) -∗
      wpWith MSpec E Φ_panic
        (SpecE.call "refmut" "mut_enter"
          [.adt "RefMut" (.prod (.nat rcid) (.nat rmid))]
          (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ))) Ψ) := by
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
    (Ψ : LLBCSharp.eraseDataTy (eraseTyData (toSymbolicTy τ)) → IProp GF) :
    ⊢@{IProp GF}
      (refMutModel rmid (1 : _root_.Iris.Qp).half hv -∗
      refMutGuardCinvTok τ γt rcid rmid -∗
      (∀ z : LLBCSharp.eraseDataTy (eraseTyData (toSymbolicTy τ)),
        ⌜LLBC.toDataValD (eraseTyData (toSymbolicTy τ)) z = hv⌝ -∗ |={E}=> Ψ z) -∗
      wpWith MSpec E Φ_panic
        (SpecE.call "refmut" "drop" [.adt "RefMut" (.prod (.nat rcid) (.nat rmid))]
          (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ))) Ψ) := by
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
    (hty : LLBCSharp.DataValHasTy hv_new (eraseTyData (toSymbolicTy τ)))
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
    (hty : LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ)))
    (E : CoPset) (Φ_panic : IProp GF)
    (Ψ : LLBCSharp.eraseDataTy (eraseTyData (toSymbolicTy τ)) → IProp GF) :
    ⊢@{IProp GF}
      (refCell3Model rcid (1 : _root_.Iris.Qp).half (hv, 0) -∗
      (∀ y : LLBCSharp.eraseDataTy (eraseTyData (toSymbolicTy τ)),
        ⌜LLBC.toDataValD (eraseTyData (toSymbolicTy τ)) y = hv⌝ -∗ |={E}=> Ψ y) -∗
      wpWith MSpec E Φ_panic
        (SpecE.call "refcell3" "into_inner" [.adt "RefCell" (.nat rcid)]
          (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ))) Ψ) := by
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
    (hty : LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ)))
    (E : CoPset) (Φ_panic : IProp GF)
    (Ψ : LLBCSharp.eraseDataTy (eraseTyData (toSymbolicTy τ)) → IProp GF) :
    ⊢@{IProp GF}
      (refMutModel rmid (1 : _root_.Iris.Qp).half hv -∗
      refMutGuardCinvTok τ γt rcid rmid -∗
      (∀ y : LLBCSharp.eraseDataTy (eraseTyData (toSymbolicTy τ)),
        ⌜LLBC.toDataValD (eraseTyData (toSymbolicTy τ)) y = hv⌝ -∗ |={E}=> Ψ y) -∗
      wpWith MSpec E Φ_panic
        (SpecE.call "refcell3" "into_inner" [.adt "RefCell" (.nat rcid)]
          (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ))) Ψ) := by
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

private theorem wp_main_refmut {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF]
    (γt : LLBC.ThreadId) :
    ⊢@{IProp GF} ITree.Iris.wp (refMutAllMagicSpecs (hlc := hlc) (GF := GF) γt) ⊤
      (main_refmut ()) (fun r => iprop(⌜r = ()⌝)) := by
  let hm := refMutMagicSpecsIn_self (hlc := hlc) (GF := GF) γt
  unfold ITree.Iris.wp
  dsimp only [main_refmut]
  -- 1. `refcell_new(10)`
  itree_steps
  wp_bind
  wp_apply (wp_refcell3_new_core hm .int (10 : Int))
  iintro %rcid Hmod10
  itree_steps
  -- 2. `refcell_borrow_mut` #1 (`mut_enter` + `refmut.new`)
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
  -- 3. `refmut_deref_mut` #1 (`10 + 5 = 15`)
  wp_bind
  wp_apply (wp_refmut_mut_enter_step hm .int rcid1 rmid1 _) $$ Hrm1
  iintro %v1 %hv1
  dsimp only [toSymbolicTy, toDataVal, LLBCSharp.toDataValD, LLBCSharp.eraseTyData] at hv1
  injection hv1 with hv1'; injection hv1' with hv1''; subst hv1''
  wp_bind
  wp_apply (wp_refmut_mut_exit_step hm rcid1 rmid1 _)
  iintro Hrm1'
  itree_steps
  -- 4. `refmut_drop` #1
  wp_bind
  wp_apply (wp_refmut_drop_step hm .int rcid1 rmid1 _) $$ Hrm1' Htok1
  iintro %d1 %hd1
  dsimp only [toSymbolicTy, toDataVal, LLBCSharp.toDataValD, LLBCSharp.eraseTyData] at hd1
  injection hd1 with hd1'; injection hd1' with hd1''; subst hd1''
  wp_bind
  wp_apply (wp_refcell3_mut_exit_step hm .int rcid1 (toDataVal (toSymbolicTy .int) (15 : Int))
    (toDataVal_hasTy _ _))
  iintro Hmod15
  itree_steps
  -- 5. `refcell_borrow_mut` #2
  wp_bind
  wp_apply (wp_refcell3_mut_enter_step hm .int rcid1 (toDataVal (toSymbolicTy .int) (15 : Int))
    (toDataVal_hasTy _ _)) $$ Hmod15
  iintro %opt2 ⟨%z2, %hopt2, %hz2⟩
  subst hopt2
  dsimp only [Option.rec]
  dsimp only [toSymbolicTy, toDataVal, LLBCSharp.toDataValD, LLBCSharp.eraseTyData] at hz2
  injection hz2 with hz2'; injection hz2' with hz2''; subst hz2''
  wp_bind
  wp_apply (wp_refmut_new_step hm .int rcid1 _)
  iintro %p2 %hp2 Hrm2 Htok2
  rcases p2 with ⟨rcid2, rmid2⟩
  dsimp only at hp2; subst hp2
  itree_steps
  -- 6. `refmut_deref_mut` #2 (`15 + 27 = 42`)
  wp_bind
  wp_apply (wp_refmut_mut_enter_step hm .int rcid2 rmid2 _) $$ Hrm2
  iintro %v2 %hv2
  dsimp only [toSymbolicTy, toDataVal, LLBCSharp.toDataValD, LLBCSharp.eraseTyData] at hv2
  injection hv2 with hv2'; injection hv2' with hv2''; subst hv2''
  wp_bind
  wp_apply (wp_refmut_mut_exit_step hm rcid2 rmid2 _)
  iintro Hrm2'
  itree_steps
  -- 7. `refmut_drop` #2
  wp_bind
  wp_apply (wp_refmut_drop_step hm .int rcid2 rmid2 _) $$ Hrm2' Htok2
  iintro %d2 %hd2
  dsimp only [toSymbolicTy, toDataVal, LLBCSharp.toDataValD, LLBCSharp.eraseTyData] at hd2
  injection hd2 with hd2'; injection hd2' with hd2''; subst hd2''
  wp_bind
  wp_apply (wp_refcell3_mut_exit_step hm .int rcid2 (toDataVal (toSymbolicTy .int) (42 : Int))
    (toDataVal_hasTy _ _))
  iintro Hmod42
  itree_steps
  -- 8. `refcell_into_inner` (`Unborrowed`, `assert == 42`)
  wp_bind
  wp_apply (wp_refcell3_into_inner_idle_step hm .int rcid2
    (toDataVal (toSymbolicTy .int) (42 : Int)) (toDataVal_hasTy _ _)) $$ Hmod42
  iintro %z_fin %hz_fin
  dsimp only [toSymbolicTy, toDataVal, LLBCSharp.toDataValD, LLBCSharp.eraseTyData] at hz_fin
  injection hz_fin with hz_lit; injection hz_lit with hz_val
  subst hz_val
  itree_steps
  itrivial

private theorem wp_forget_refmut_main {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF]
    (γt : LLBC.ThreadId) :
    ⊢@{IProp GF} ITree.Iris.wp (refMutAllMagicSpecs (hlc := hlc) (GF := GF) γt) ⊤
      (forget_refmut_main ()) (fun r => iprop(⌜r = ()⌝)) := by
  let hm := refMutMagicSpecsIn_self (hlc := hlc) (GF := GF) γt
  unfold ITree.Iris.wp
  dsimp only [forget_refmut_main]
  -- 1. `refcell_new(10)`
  itree_steps
  wp_bind
  wp_apply (wp_refcell3_new_core hm .int (10 : Int))
  iintro %rcid Hmod10
  itree_steps
  -- 2. `refcell_borrow_mut`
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
  -- 3. `refmut_deref_mut` (`10 + 32 = 42`), then `forget_refmut` (`ToAbs` without `refmut_drop`)!
  wp_bind
  wp_apply (wp_refmut_mut_enter_step hm .int rcid1 rmid1 _) $$ Hrm1
  iintro %v1 %hv1
  dsimp only [toSymbolicTy, toDataVal, LLBCSharp.toDataValD, LLBCSharp.eraseTyData] at hv1
  injection hv1 with hv1'; injection hv1' with hv1''; subst hv1''
  wp_bind
  wp_apply (wp_refmut_mut_exit_step hm rcid1 rmid1 _)
  iintro Hrm1'
  itree_steps
  -- 4. `refcell_into_inner` on `LeakedMut` `RefCell` (`assert == 42`)
  wp_bind
  wp_apply (wp_refcell3_into_inner_leaked_step hm .int rcid1 rmid1 _
    (by dsimp only [toSymbolicTy, dataToEraseTy, LLBCSharp.toDataValD, LLBCSharp.eraseTyData]
        exact toDataVal_hasTy .int _)) $$ Hrm1' Htok1
  iintro %z_fin %hz_fin
  dsimp only [toSymbolicTy, toDataVal, LLBCSharp.toDataValD, LLBCSharp.eraseTyData,
    dataToEraseTy] at hz_fin
  injection hz_fin with hz_lit; injection hz_lit with hz_val
  subst hz_val
  dsimp only [toSymbolicTy, dataToEraseTy]
  itree_steps
  itrivial
  try itrivial

private theorem refMutLinkedProg_externs_sound :
    let hRM : Nonempty (RefMutGpreS RefMutS) := ⟨instRefMutGpreS_RefMutS⟩
    let instRM : RefMutGpreS RefMutS := Classical.choice hRM
    ∀ [_instBase : LLBC.Iris.LLBCBaseGS .hasLC RefMutS] (ef : ExternFunNested SpecE),
      ef ∈ refMutLinkedProg.externFuns →
      let _ : LLBC.Iris.LLBCGS .hasLC RefMutS := lpNestedGS refMutLinkedProg
      ExternFnBodySoundNested .NotStuck (GF := RefMutS)
        (fun γt => @refMutAllMagicSpecs .hasLC RefMutS
          (lpNestedGS refMutLinkedProg) (@PL.Iris.PLGS.invGS .hasLC RefMutS _) instRM γt)
        refMutLinkedProg ef := by
  intro hRM instRM instBase ef hef
  letI : RefMutGpreS RefMutS := instRM
  letI : LLBC.Iris.LLBCGS .hasLC RefMutS := lpNestedGS refMutLinkedProg
  have hadt : HasRefMutAdtEnv (hlc := .hasLC) (GF := RefMutS) refMutLinkedProg.adtEnv :=
    refMutAdtEnvOrEmpty_hasRefMutAdtEnv hRM
  have hm := hasRefMutMagicSpecs_self (hlc := .hasLC) (GF := RefMutS)
  have hnodup : (refMutLinkedProg.allSigs.map (·.name)).Nodup := by decide
  extern_mem_cases
  · refine externFnBodySound_toNested_leaf_of_mem (ef := refcell3NewExternOf .int)
      (by decide) hnodup (by simp [refMutLinkedProg, refMutExternFuns]) ?_
    exact refcell3New_externFnBodySound hadt .int rfl (by rfl) hm
  · refine externFnBodySound_toNested_leaf_of_mem (ef := refcell3IntoInnerExternOf .int)
      (by decide) hnodup (by simp [refMutLinkedProg, refMutExternFuns]) ?_
    exact refcell3IntoInner_externFnBodySound hadt .int rfl (by rfl) hm
  · refine externFnBodySound_toNested_leaf_of_mem (ef := refcell3BorrowMutExternOf .int rfl)
      (by decide) hnodup (by simp [refMutLinkedProg, refMutExternFuns]) ?_
    exact refcell3BorrowMut_externFnBodySound hadt .int rfl (by rfl) hm
  · exact refmutDerefMut_externFnBodySoundNested hadt .int rfl rfl rfl hm
  · refine externFnBodySound_toNested_leaf_of_mem (ef := refmutDropExternOf .int rfl)
      (by decide) hnodup (by simp [refMutLinkedProg, refMutExternFuns]) ?_
    exact refmutDrop_externFnBodySound hadt .int rfl rfl (by rfl) hm

private theorem refMutLinkedProg_borrowChecks :
    ∀ fd ∈ refMutLinkedProg.safeFuns, ∃ f_sem, refMutLinkedProg.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested refMutLinkedProg.toSymbolicProg refMutLinkedProg.fnEnv
        fd.toSymbolicFunDecl f_sem := by
  intro fd hfd
  simp only [refMutLinkedProg, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hfd
  rcases hfd with rfl | rfl | rfl
  · exact ⟨_, rfl, .inl forget_refmut_borrowChecksSem⟩
  · exact ⟨_, rfl, .inl main_refmut_borrowChecksSem⟩
  · exact ⟨_, rfl, .inl forget_refmut_main_borrowChecksSem⟩

private theorem refMutLinkedProg_safeSound {hlc : HasLC}
    [LLBC.Iris.LLBCBaseGS hlc RefMutS] (instRM : RefMutGpreS RefMutS) :
    SafeFnBodySoundNestedProp .NotStuck RefMutS refMutLinkedProg
      (fun γt => @refMutAllMagicSpecs hlc RefMutS
        (lpNestedGS refMutLinkedProg) (@PL.Iris.PLGS.invGS hlc RefMutS _) instRM γt) := by
  refine safeFnBodySoundNestedProp_of_stage1b _
    (fun ef hef => refMutExternFuns_wf ef hef)
    (by decide)
    refMutLinkedProg_borrowChecks

/-- End-to-end Iris `.NotStuck` `PL` adequacy theorem for Client 1 (`main_refmut`). -/
theorem refmut_client_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_refmut" [])
      (initPLProgRtState refMutLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit .unit]) := by
  let hRM : Nonempty (RefMutGpreS RefMutS) := ⟨instRefMutGpreS_RefMutS⟩
  let instRM : RefMutGpreS RefMutS := Classical.choice hRM
  refine pl_adequate_lit_of_linkedProgNested_wp_gen
    (GF := RefMutS) (lp := refMutLinkedProg) (sig := mainRefmutDecl.sig)
    (by decide)
    (fun ef hef => refMutExternFuns_wf ef hef)
    refMutLinkedProg_borrowChecks
    .unit (by rfl) (by rfl) (by rfl)
    (f_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainRefmutDecl) main_refmut)
    (by rfl)
    (fun [inst : LLBC.Iris.LLBCBaseGS .hasLC RefMutS] γt => by
      imodintro
      iexists (fun γt => @refMutAllMagicSpecs .hasLC RefMutS
        (lpNestedGS refMutLinkedProg) (@PL.Iris.PLGS.invGS .hasLC RefMutS _) instRM γt)
      isplitl []
      · ipureintro
        exact ⟨refMutLinkedProg_safeSound instRM, fun ef hef => refMutLinkedProg_externs_sound ef hef⟩
      · dsimp only [LeanDev.ITree.Iris.wp]
        have hsem_eq : LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainRefmutDecl) main_refmut [] =
            LeanDev.ITree.ITree.bind (main_refmut ()) (fun () => .ret (.lit .unit, [])) :=
          wrapFnToSem_nil_unit_eq rfl rfl rfl HEq.rfl
        rw [hsem_eq]
        rw [LeanDev.ITree.Iris.wpWith_bind_eq]
        simp only [LeanDev.ITree.Iris.wpWith_ret]
        ihave Hwp_f : LeanDev.ITree.Iris.wp
            (@refMutAllMagicSpecs .hasLC RefMutS
              (lpNestedGS refMutLinkedProg) (@PL.Iris.PLGS.invGS .hasLC RefMutS _) instRM γt)
            ⊤ (main_refmut ()) (fun r => iprop(⌜r = ()⌝)) $$ []
        · iapply (@wp_main_refmut .hasLC RefMutS
            (lpNestedGS refMutLinkedProg) (@PL.Iris.PLGS.invGS .hasLC RefMutS _) instRM γt)
        iapply (LeanDev.ITree.Iris.wpWith_wand (MSpecs := @refMutAllMagicSpecs .hasLC RefMutS
          (lpNestedGS refMutLinkedProg) (@PL.Iris.PLGS.invGS .hasLC RefMutS _) instRM γt) (M := ⊤)) $$ [] Hwp_f
        iintro %x %hx; subst hx; imodintro; ipureintro; trivial)

/-- End-to-end Iris `.NotStuck` `PL` adequacy theorem for Client 2 (`forget_refmut_main`). -/
theorem forget_refmut_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "forget_refmut_main" [])
      (initPLProgRtState refMutLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit .unit]) := by
  let hRM : Nonempty (RefMutGpreS RefMutS) := ⟨instRefMutGpreS_RefMutS⟩
  let instRM : RefMutGpreS RefMutS := Classical.choice hRM
  refine pl_adequate_lit_of_linkedProgNested_wp_gen
    (GF := RefMutS) (lp := refMutLinkedProg) (sig := forgetRefmutDecl.sig)
    (by decide)
    (fun ef hef => refMutExternFuns_wf ef hef)
    refMutLinkedProg_borrowChecks
    .unit (by rfl) (by rfl) (by rfl)
    (f_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl forgetRefmutDecl) forget_refmut_main)
    (by rfl)
    (fun [inst : LLBC.Iris.LLBCBaseGS .hasLC RefMutS] γt => by
      imodintro
      iexists (fun γt => @refMutAllMagicSpecs .hasLC RefMutS
        (lpNestedGS refMutLinkedProg) (@PL.Iris.PLGS.invGS .hasLC RefMutS _) instRM γt)
      isplitl []
      · ipureintro
        exact ⟨refMutLinkedProg_safeSound instRM, fun ef hef => refMutLinkedProg_externs_sound ef hef⟩
      · dsimp only [LeanDev.ITree.Iris.wp]
        have hsem_eq : LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl forgetRefmutDecl) forget_refmut_main [] =
            LeanDev.ITree.ITree.bind (forget_refmut_main ()) (fun () => .ret (.lit .unit, [])) :=
          wrapFnToSem_nil_unit_eq rfl rfl rfl HEq.rfl
        rw [hsem_eq]
        rw [LeanDev.ITree.Iris.wpWith_bind_eq]
        simp only [LeanDev.ITree.Iris.wpWith_ret]
        ihave Hwp_f : LeanDev.ITree.Iris.wp
            (@refMutAllMagicSpecs .hasLC RefMutS
              (lpNestedGS refMutLinkedProg) (@PL.Iris.PLGS.invGS .hasLC RefMutS _) instRM γt)
            ⊤ (forget_refmut_main ()) (fun r => iprop(⌜r = ()⌝)) $$ []
        · iapply (@wp_forget_refmut_main .hasLC RefMutS
            (lpNestedGS refMutLinkedProg) (@PL.Iris.PLGS.invGS .hasLC RefMutS _) instRM γt)
        iapply (LeanDev.ITree.Iris.wpWith_wand (MSpecs := @refMutAllMagicSpecs .hasLC RefMutS
          (lpNestedGS refMutLinkedProg) (@PL.Iris.PLGS.invGS .hasLC RefMutS _) instRM γt) (M := ⊤)) $$ [] Hwp_f
        iintro %x %hx; subst hx; imodintro; ipureintro; trivial)

private def externSigToStr (sig : LLBC.FunSig) : String :=
  let regionsStr :=
    if sig.regions.isEmpty then ""
    else s!"<{String.intercalate ", " (sig.regions.map fun ρ => s!"'{ρ}")}>"
  let paramsStr := String.intercalate ", " (sig.params.map fun (x, τ) => s!"{x} : {τ}")
  s!"extern fn {sig.name}{regionsStr}({paramsStr}) -> {sig.retTy};"

/-- Runner printing the safe `LLBC` `RefMut` clients and their linked `PL` program. -/
def example_unsafe_refmut : IO Unit := do
  IO.println "=== unsafe_refmut ==="
  let extStr := String.intercalate "\n" (refMutExternFuns.map fun ef => externSigToStr ef.sig)
  let safeFuns := [forgetRefmutHelperDecl, mainRefmutDecl, forgetRefmutDecl]
  let plProg := PL.compileProg safeFuns ++ refMutExternFuns.map (·.plDecl)
  IO.println s!"RefMut LLBC:\n{extStr}\n\n{Prog.toStr safeFuns}\n"
  IO.println s!"RefMut Linked PL:\n{PL.Prog.toStr plProg}\n"

end Clients1And2

end LeanDev.LLBC.UnsafeRefMut
