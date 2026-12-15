import LeanDev.Examples.Lib.UnsafeCell
import LeanDev.UnsafeAutomationProj
import LeanDev.LinkedProgNested
import LeanDev.LinkedProgNestedLift
import Iris.Algebra.Lib.DFracAgree

/-!
# Reusable 3-State `RefCell<T>` & `RefMut<'a, T>` (`hForget` Unconditional) Specs & Ghost State (`RefMutSpecs`)

Stage 1a 3-state `RefCell<T>` / `RefMut<'a, T>` verification specs & ghost infrastructure
(`Unborrowed` / `MutBorrowed` / `LeakedMut`):

1. **Section 1 (`AdtSpec`s & Ghost State):**
   - `refCellSpec τ`: `!Freeze`, `isSend := τ.isSend`, `!Sync`, `sizeof = 1 + τ.sizeof`, `.nat` carrying `rcid`.
   - `refMutSpec ρ τ`: `!Freeze`, `!Send`, `!Sync`, `hForget` unconditional, `regionArgs := [ρ]`,
     `regionBackModels := [none]`, `sizeof = 1`, `.prod .nat .nat` carrying `(rcid, rmid)`.
   - `RefMutGpreS GF` & `RefMutS` (using `GhostKit.NatMapF`, `GhostKit.ParkedFracF`, `RefCellReaderF`,
     `RefCell3StateF`, `RefMutStateF`), plus `refCellPark*` (via `GhostKit.ParkedFracGhost`),
     `refCellRdReg`/`refCell3Model`, and `refMutReg`/`refMutModel` ghost lemmas.
2. **Section 2 (Open `SemAdtEnv`):**
   - 3-state `CancelableInvariant` `P_refcell3` (`libSyncN .@ 0 .@ rcid`), `refCell3AdtOwn`, `refCell3AdtShr`,
     `refCell3SemAdtEntry`, `refMutAdtOwn`, `refMutAdtProj`, `refMutAdtShr`, `refMutSemAdtEntry`,
     `refMutAdtProj_recover_owns`, `refMutAdtEnv`, `refMutAdtEnvOrEmpty`.
3. **Section 3 (Signatures, `PL` Implementations, `ITree` Models, `SpecE`, & Trigger WPs):**
   - `FunSig`s, `PL.FunDecl`s, `PLBodyWPs`, `ITree` models, `ExternFun`/`ExternFunNested` packagers
     & `WellFormed` proofs, `HoareMagicSpec` for domains `"refcell3"` & `"refmut"`, `RefMutMagicSpecsIn`,
     and trigger WPs (`wp_refcell3_*`, `wp_refmut_*`).
-/

namespace LeanDev.LLBC.RefMutLib

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.IrisWP
open LeanDev.LLBC.UnsafeCellLib
open LeanDev.Examples.Lib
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

abbrev RefCellReaderF : _root_.Iris.COFE.OFunctorPre :=
  _root_.Iris.constOF
    (_root_.HeapView _root_.Iris.GName (_root_.Iris.Agree (_root_.Iris.DiscreteO (_root_.Iris.Qp × LLBC.Val))) GhostKit.NatMapF)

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
  refCellReaderElem : _root_.Iris.GhostMapG GF _root_.Iris.GName (_root_.Iris.Qp × LLBC.Val) GhostKit.NatMapF
  refCellParkElem   : _root_.Iris.ElemG GF GhostKit.ParkedFracF
  refCell3StateElem : _root_.Iris.ElemG GF RefCell3StateF
  refMutStateElem   : _root_.Iris.ElemG GF RefMutStateF

attribute [reducible, instance] RefMutGpreS.refCellReaderElem
attribute [reducible, instance] RefMutGpreS.refCellParkElem
attribute [reducible, instance] RefMutGpreS.refCell3StateElem
attribute [reducible, instance] RefMutGpreS.refMutStateElem

instance instParkedFracG_of_RefMutGpreS {GF : BundledGFunctors} [R : RefMutGpreS GF] :
    GhostKit.ParkedFracG GF where
  elem := R.refCellParkElem

/-- Canonical `BundledGFunctors` extending `LLBCS` (`0..12`) at indices `13..16`. -/
def RefMutS : BundledGFunctors :=
  extendLLBCS [⟨RefCellReaderF⟩, ⟨GhostKit.ParkedFracF⟩, ⟨RefCell3StateF⟩, ⟨RefMutStateF⟩]

instance instRefMutGpreS_RefMutS : RefMutGpreS RefMutS where
  refCellReaderElem := ⟨⟨13, rfl⟩⟩
  refCellParkElem   := ⟨14, rfl⟩
  refCell3StateElem := ⟨15, rfl⟩
  refMutStateElem   := ⟨16, rfl⟩

instance instLLBCBaseGpreS_RefMutS : LLBC.Iris.LLBCBaseGpreS .hasLC RefMutS :=
  instLLBCBaseGpreS_extendLLBCS _

section GhostLemmas

variable {GF : BundledGFunctors} [R : RefMutGpreS GF]

/-! ### `RefCellPark` Ghost Lemmas (via `GhostKit.ParkedFracGhost`) -/

def refCellPark (γ_pk : _root_.Iris.GName) (q_f q_p : _root_.Iris.Qp) : IProp GF :=
  GhostKit.ParkedFracGhost.park γ_pk q_f q_p

instance instTimelessRefCellPark (γ_pk : _root_.Iris.GName) (q_f q_p : _root_.Iris.Qp) :
    BI.Timeless (PROP := IProp GF) (refCellPark γ_pk q_f q_p) :=
  GhostKit.ParkedFracGhost.instTimelessPark γ_pk q_f q_p

theorem refCellPark_alloc :
    ⊢@{IProp GF} |==> ∃ γ_pk : _root_.Iris.GName, refCellPark γ_pk 1 1 :=
  GhostKit.ParkedFracGhost.alloc

theorem refCellPark_valid {γ_pk : _root_.Iris.GName} {q_f1 q_f2 q_p1 q_p2 : _root_.Iris.Qp} :
    ⊢@{IProp GF} refCellPark γ_pk q_f1 q_p1 -∗ refCellPark γ_pk q_f2 q_p2 -∗
      ⌜(q_f1 + q_f2).val ≤ 1 ∧ q_p1 = q_p2⌝ :=
  GhostKit.ParkedFracGhost.valid_2

theorem refCellPark_agree {γ_pk : _root_.Iris.GName} {q_f1 q_f2 q_p1 q_p2 : _root_.Iris.Qp} :
    ⊢@{IProp GF} refCellPark γ_pk q_f1 q_p1 -∗ refCellPark γ_pk q_f2 q_p2 -∗
      ⌜(q_f1 + q_f2).val ≤ 1 ∧ q_p1 = q_p2⌝ ∗
        refCellPark γ_pk q_f1 q_p1 ∗ refCellPark γ_pk q_f2 q_p2 :=
  GhostKit.ParkedFracGhost.agree

theorem refCellPark_one_l {γ_pk : _root_.Iris.GName} {q_f q_p1 q_p2 : _root_.Iris.Qp} :
    ⊢@{IProp GF} refCellPark γ_pk 1 q_p1 -∗ refCellPark γ_pk q_f q_p2 -∗ False :=
  GhostKit.ParkedFracGhost.one_l_false

theorem refCellPark_combine {γ_pk : _root_.Iris.GName} {q_f1 q_f2 q_p : _root_.Iris.Qp} :
    refCellPark (GF := GF) γ_pk q_f1 q_p ∗ refCellPark γ_pk q_f2 q_p ⊢
      refCellPark γ_pk (q_f1 + q_f2) q_p :=
  GhostKit.ParkedFracGhost.combine

theorem refCellPark_update {γ_pk : _root_.Iris.GName} {q_old q_new : _root_.Iris.Qp} :
    ⊢@{IProp GF} refCellPark γ_pk 1 q_old ==∗
      refCellPark γ_pk (1 : _root_.Iris.Qp).half q_new ∗
      refCellPark γ_pk (1 : _root_.Iris.Qp).half q_new :=
  GhostKit.ParkedFracGhost.update_split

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

/-- Singleton `GhostKit.NatMapF` storing active/leaked guard `rmid ↦ (1, .lit (.int 0))`. -/
def singletonRdMap (rmid : _root_.Iris.GName) : GhostKit.NatMapF (_root_.Iris.Qp × LLBC.Val) :=
  GhostKit.singletonMap rmid ((1 : _root_.Iris.Qp), LLBC.Val.lit (.int 0))

theorem singletonRdMap_get?_eq_some {rmid k : _root_.Iris.GName} {v : _root_.Iris.Qp × LLBC.Val}
    (h : _root_.Iris.Std.PartialMap.get? (M := GhostKit.NatMapF) (singletonRdMap rmid) k = some v) :
    k = rmid ∧ v = (1, .lit (.int 0)) := by
  dsimp only [singletonRdMap] at h
  by_cases hk : k = rmid
  · subst hk
    rw [GhostKit.singletonMap_get?_eq_some (H := GhostKit.NatMapF)] at h
    injection h with hv
    exact ⟨rfl, hv.symm⟩
  · rw [GhostKit.singletonMap_get?_eq_none (H := GhostKit.NatMapF) _ (Ne.symm hk)] at h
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
      (γ_rd ↪●MAP (_root_.Iris.Std.PartialMap.empty : GhostKit.NatMapF (_root_.Iris.Qp × LLBC.Val))) ∗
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
  | none => (γ_rd ↪●MAP (_root_.Iris.Std.PartialMap.empty : GhostKit.NatMapF (_root_.Iris.Qp × LLBC.Val)))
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
            (γ_rd ↪●MAP (_root_.Iris.Std.PartialMap.empty : GhostKit.NatMapF (_root_.Iris.Qp × LLBC.Val))) ∗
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

theorem refMutAdtOwn_timeless {hlc : HasLC} {GF : BundledGFunctors}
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
            (γ_rd ↪●MAP (_root_.Iris.Std.PartialMap.empty : GhostKit.NatMapF (_root_.Iris.Qp × LLBC.Val))) ∗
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

theorem wp_refcell_borrow_mut_pl_body_either {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv} {b_r b_ok retBlock : PL.BlockId}
    {a_rc : PL.Addr} {P_ok P_fail : IProp GF} {Φ : PL.Iris.RtVal → IProp GF}
    (hr : calleeEnv "r" = some b_r) (hok : calleeEnv "ok" = some b_ok)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗
      (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      ownBlocks [(b_r, [.ptr a_rc]), (b_ok, [.bot])] -∗
      WP (Expr.cas (.val (.val [.ptr a_rc])) (.val (.val [.lit (.int 0)]))
        (.val (.val [.lit (.int (-1))]))) @ st; E
        [{ fun rv => iprop((⌜rv = .val [.true]⌝ ∗ P_ok) ∨ (⌜rv = .val [.false]⌝ ∗ P_fail)) }] -∗
      (▷ ((P_ok -∗ Φ (.val [.ptr a_rc])) ∧ (P_fail -∗ Φ (.eff .panic)))) -∗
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
  iapply (twp.wp_step (P := iprop((P_ok -∗ Φ (.val [.ptr a_rc])) ∧ (P_fail -∗ Φ (.eff .panic)))) rfl) $$ HΦ
  · iapply _root_.Iris.twp.wand $$ Hcas
    iintro %rv Hdisj
    icases Hdisj with (⟨%hrv, HP⟩ | ⟨%hrv, HP⟩)
    · subst hrv
      iintro HΦ'
      ihave HΦ_ok : (P_ok -∗ Φ (.val [.ptr a_rc])) $$ [HΦ']
      · iapply _root_.Iris.BI.and_elim_l; iexact HΦ'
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
      · imodintro; iapply HΦ_ok $$ HP
    · subst hrv
      iintro HΦ'
      ihave HΦ_fail : (P_fail -∗ Φ (.eff .panic)) $$ [HΦ']
      · iapply _root_.Iris.BI.and_elim_r; iexact HΦ'
      imodintro
      iapply (wp_store (addr := ⟨b_ok, 0⟩) (old_vs := [.bot]) (v := [.false])
        (by simp) rfl) $$ Hbok_sl
      iintro !> Hbok_sl
      dsimp only
      iintro !>
      pl_step
      pl_step
      pl_step
      iapply wp_val
      iapply wp_callWrap_panic
      iintro !>
      iapply HΦ_fail $$ HP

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
      | none => ITree.unwind
      | some z =>
        let hv_z := toDataVal (toSymbolicTy τ) (dataToEraseTy (toSymbolicTy τ) z)
        SpecE.call "refmut" "new" [.adt "RefCell" (.nat rcid), hv_z]
          (.data (.adt "RefMut" (.prod .nat .nat))) (some (1, .bot τ))

theorem llbcTy_hasMutBorrowsIn_false_both (R : List LLBC.RegionVar) :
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

theorem llbcTy_hasMutBorrowsIn_false_of_sym {τ : LLBC.Ty}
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
          LLBCSharp.FunDecl.hasNonStaticMutSignature, LLBCSharp.toSymbolicTy,
          LLBCSharp.Ty.hasNonStaticMutBorrows,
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

theorem giveBackDataTyList?_none_of_noBorrows (R : List LLBC.RegionVar) :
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

theorem llbcTy_containsRegion_false_both (r : LLBC.RegionVar) :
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

theorem llbcTy_allRegions_nil_both :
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

theorem symTy_hasNestedMut_false :
    ∀ (τ : LLBCSharp.Ty), τ.hasBorrows = Bool.false → τ.hasNestedMut = Bool.false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ => rfl
  | .ref _ _, hnb | .refMut _ _, hnb => by simp [LLBCSharp.Ty.hasBorrows] at hnb
  | .unsafeCell τ, hnb => symTy_hasNestedMut_false τ hnb
  | .pair τ₀ τ₁, hnb | .sum τ₀ τ₁, hnb => by
      simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
      simp [LLBCSharp.Ty.hasNestedMut, symTy_hasNestedMut_false τ₀ hnb.1,
        symTy_hasNestedMut_false τ₁ hnb.2]

theorem symTy_noBorrows_props :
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
          LLBCSharp.FunDecl.hasNonStaticMutSignature, LLBCSharp.toSymbolicTy,
          LLBCSharp.Ty.hasNonStaticMutBorrows,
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
          LLBCSharp.FunDecl.hasNonStaticMutSignature, LLBCSharp.toSymbolicTy,
          LLBCSharp.Ty.hasNonStaticMutBorrows,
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

theorem stubOfSig_refmutDerefMutSigOf (τ : LLBC.Ty)
    (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "refmut_deref_mut") :
    ExternFunNested.stubOfSig (refmutDerefMutSigOf τ name) =
      (refmutDerefMutSigOf τ name).toSymbolicStub := by
  dsimp only [ExternFunNested.stubOfSig]
  have hnb_llbc : τ.hasBorrows = Bool.false := by
    rwa [← LLBCSharp.toSymbolicTy_hasBorrows]
  have hrem_nil : LLBCSharp.inferRemSlotTysFunSig (refmutDerefMutSigOf τ name) = [] := by
    dsimp only [LLBCSharp.inferRemSlotTysFunSig, LLBCSharp.inferRemSlotTysSig,
      refmutDerefMutSigOf, List.map, Function.comp_def, toSymbolicTy]
    refine List.filterMap_eq_nil_iff.mpr fun ρ _ => ?_
    have hgb_nil := fun ρ => (giveBackDataTyList?_none_of_noBorrows [ρ]).2.2 τ hnb_llbc
    simp [LLBCSharp.Ty.nestedMutInnerDataTysAtDag, LLBCSharp.giveBackDataTyDag?,
      LLBCSharp.giveBackDataTy?, LLBCSharp.giveBackDataTyList?, LLBCSharp.combineAdtBackTys,
      LLBCSharp.combinePairBackTy, LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows,
      LLBC.TyList.hasBorrows, refMutSpec, hnb, hnb_llbc, hgb_nil,
      LLBCSharp.subtractSlotDataTys, LLBCSharp.eraseAllExact?]
  have hedge_nil : LLBCSharp.inferRemEdgeSlotTysFunSig (refmutDerefMutSigOf τ name) = [] := rfl
  rw [hrem_nil, hedge_nil]
  rfl

abbrev refmutDerefMutExternOf (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "refmut_deref_mut") : ExternFunNested SpecE :=
  ExternFunNested.ofFnLeanNested (refmutDerefMutSigOf τ name) (refmutDerefMutPLDeclOf name)
    (refmutDerefMutFnOf τ hnb name)
    (stubOfSig_refmutDerefMutSigOf τ hnb name)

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

theorem refmutDerefMutExternOf_toSymbolicStub (τ : LLBC.Ty)
    (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (name : String := "refmut_deref_mut") :
    (refmutDerefMutExternOf τ hnb name).toSymbolicStub =
      (refmutDerefMutSigOf τ name).toSymbolicStub :=
  stubOfSig_refmutDerefMutSigOf τ hnb name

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
    have hsso_tau : (toSymbolicTy τ).staticShapeOk = Bool.true :=
      LLBCSharp.Ty.staticShapeOk_of_hasBorrows_false hnb
    have hcs_tau : (toSymbolicTy τ).containsRegion LLBCSharp.staticRegion = Bool.false :=
      (hp.2.2.2.2.2.2 LLBCSharp.staticRegion).1
    have hcs_llbc : τ.containsRegion LLBCSharp.staticRegion = Bool.false :=
      (llbcTy_containsRegion_false_both LLBCSharp.staticRegion).2.2 τ hnb_llbc
    simp [funDeclNestedSigWF, LLBCSharp.FunDecl.regionsStaticWF,
      LLBCSharp.Ty.staticShapeOk, LLBCSharp.Ty.nonStaticRegions, LLBCSharp.Stmt.staticShapeOk,
      ExternFunNested.toSymbolicStub, refmutDerefMutSigOf,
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
      hnb, hnb_llbc, hall_llbc, hcr0_llbc, hcr1_llbc, hsso_tau, hcs_tau, hcs_llbc,
      hp.1, hp.2.2.2.2.1, hp0.2.1, hp1.2.1, h_ed1, h_ed_nil, h_nm_tau, h_hsn1, h_hsn2]
    exact ⟨⟨by decide, by decide⟩, .inl (by decide)⟩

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

/-- Index type for `refcell3` `"mut_enter"`:
    - `.idle hv`: `flag = 0` (`Unborrowed`), succeeds with `some z` (`toDataValD dt z = hv`).
    - `.activeModel hv flag`: `flag ≠ 0` via `refCell3Model` (`flag = -1`), fails with `none`
      and returns `refCell3Model` untouched.
    - `.activeGuard rmid`: `flag ≠ 0` via active or leaked `refMutGuardCinvTok` (`MutBorrowed`
      or `LeakedMut`), fails with `none` and returns `refMutGuardCinvTok` untouched. -/
inductive RefCell3MutEnterIdx where
  | idle (hv : LLBCSharp.DataVal)
  | activeModel (hv : LLBCSharp.DataVal) (flag : Int)
  | activeGuard (rmid : Nat)

instance : Coe LLBCSharp.DataVal RefCell3MutEnterIdx where
  coe := .idle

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
            { Idx := RefCell3MutEnterIdx
              Pre := fun
                | .idle hv => iprop(⌜dt = eraseTyData (toSymbolicTy τ) ∧
                    LLBCSharp.DataValHasTy hv dt⌝ ∗ refCell3Model rcid (1 : _root_.Iris.Qp).half (hv, 0))
                | .activeModel hv flag => iprop(⌜flag ≠ 0⌝ ∗
                    refCell3Model rcid (1 : _root_.Iris.Qp).half (hv, flag))
                | .activeGuard rmid => refMutGuardCinvTok τ _γt rcid rmid
              Post := fun
                | .idle hv, res =>
                  match res with
                  | none => iprop(False)
                  | some z => iprop(⌜toDataValD dt z = hv⌝)
                | .activeModel hv flag, res =>
                  match res with
                  | none => refCell3Model rcid (1 : _root_.Iris.Qp).half (hv, flag)
                  | some _ => iprop(False)
                | .activeGuard rmid, res =>
                  match res with
                  | none => refMutGuardCinvTok τ _γt rcid rmid
                  | some _ => iprop(False) }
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

theorem hasRefMutMagicSpecs_of_gs_eq {hlc : HasLC} {GF : BundledGFunctors}
    {inst₁ inst₂ : LLBC.Iris.LLBCGS hlc GF} (h : inst₁ = inst₂)
    [invGS : _root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF]
    {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE} :
    @HasRefMutMagicSpecs hlc GF inst₁ invGS _ MSpecs →
    @HasRefMutMagicSpecs hlc GF inst₂ invGS _ MSpecs := by
  subst h; exact id

end SpecsAndModels

/-! ## Section 3b: Shared Pure/Ghost Unpacking Helpers & High-Level ITree Trigger Specs -/

section BodySoundnessHelpers

open LLBCSharp.IrisWP
open UnsafeAutomation
open _root_.Iris.ProgramLogic

theorem eqUpToRegions_refMutSpec_eq_raw {s_llbc : LLBC.AdtSpec} {ρ : LLBC.RegionVar} {τ : LLBC.Ty}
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

theorem singletonRdMap_delete (rmid : _root_.Iris.GName) :
    _root_.Iris.Std.PartialMap.delete (M := GhostKit.NatMapF) (singletonRdMap rmid) rmid =
      (_root_.Iris.Std.PartialMap.empty : GhostKit.NatMapF (_root_.Iris.Qp × LLBC.Val)) :=
  GhostKit.singletonMap_delete_eq_empty (H := GhostKit.NatMapF) rmid _

theorem singletonRdMap_get?_eq_none (rmid : _root_.Iris.GName) :
    _root_.Iris.Std.PartialMap.get? (M := GhostKit.NatMapF)
      (_root_.Iris.Std.PartialMap.empty : GhostKit.NatMapF (_root_.Iris.Qp × LLBC.Val)) rmid = none :=
  GhostKit.emptyMap_get? (H := GhostKit.NatMapF) rmid

theorem refMutReg_agree_unpack {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [RefMutGpreS GF]
    {rmid : _root_.Iris.GName} {v₁ v₂ : RefMutRegVal} :
    ⊢@{IProp GF} refMutReg rmid v₁ -∗ refMutReg rmid v₂ -∗ ⌜v₁ = v₂⌝ :=
  refMutReg_agree

theorem unpack_refMutGuardCinvTok {hlc : HasLC} {GF : BundledGFunctors}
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

theorem half_add_half_eq_one : (1 : _root_.Iris.Qp).half + (1 : _root_.Iris.Qp).half = 1 :=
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
      rw [hz_eq, UnsafeAutomation.wpWithAbort_specE_call (extra := some (1, .bot τ))]
      iapply (hm _ _ _ (.inr rfl))
      simp [refMutAllMagicSpecs, MagicSpecs.ofDomains_run, MagicSpecs.ofHoare, refMutMagicSpec]
      imodintro
      iexists ()
      isplitl []; · ipureintro; trivial
      · iintro %p ⟨%hp1, Hrm_mod, Htok⟩
        ispecialize Hcont $$ %p
        iapply Hcont $$ [] Hrm_mod Htok
        ipureintro; exact hp1

theorem wp_refcell3_mut_enter_panic_step {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : RefMutMagicSpecsIn γt MSpec)
    (τ : LLBC.Ty) (rcid rmid : Nat)
    (E : CoPset) (Φ_unwind Φ_abort : IProp GF)
    (Ψ : Option (eraseDataTy (eraseTyData (toSymbolicTy τ))) → IProp GF) :
    ⊢@{IProp GF}
      (refMutGuardCinvTok τ γt rcid rmid -∗
      (refMutGuardCinvTok τ γt rcid rmid -∗ |={E}=> Ψ none) -∗
      wpWithAbort MSpec E Φ_unwind Φ_abort
        (SpecE.call "refcell3" "mut_enter" [.adt "RefCell" (.nat rcid)]
          (.optData (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ))) Ψ) := by
  iintro Htok Hcont
  rw [UnsafeAutomation.wpWithAbort_specE_call (extra := some (1, .bot τ))]
  iapply (hm _ _ _ (.inl rfl))
  simp [refMutAllMagicSpecs, MagicSpecs.ofDomains_run, MagicSpecs.ofHoare, refCell3MagicSpec]
  imodintro
  iexists (.activeGuard rmid)
  isplitl [Htok]; · iexact Htok
  iintro %opt_z Hopt
  cases opt_z with
  | none => iapply Hcont $$ Hopt
  | some _ => iexfalso; iexact Hopt

theorem wp_refcell3_mut_enter_panic_model_step {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : RefMutMagicSpecsIn γt MSpec)
    (τ : LLBC.Ty) (rcid : Nat) (hv : LLBCSharp.DataVal) (flag : Int) (hflag : flag ≠ 0)
    (E : CoPset) (Φ_unwind Φ_abort : IProp GF)
    (Ψ : Option (eraseDataTy (eraseTyData (toSymbolicTy τ))) → IProp GF) :
    ⊢@{IProp GF}
      (refCell3Model rcid (1 : _root_.Iris.Qp).half (hv, flag) -∗
      (refCell3Model rcid (1 : _root_.Iris.Qp).half (hv, flag) -∗ |={E}=> Ψ none) -∗
      wpWithAbort MSpec E Φ_unwind Φ_abort
        (SpecE.call "refcell3" "mut_enter" [.adt "RefCell" (.nat rcid)]
          (.optData (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ))) Ψ) := by
  iintro Hmod Hcont
  rw [UnsafeAutomation.wpWithAbort_specE_call (extra := some (1, .bot τ))]
  iapply (hm _ _ _ (.inl rfl))
  simp [refMutAllMagicSpecs, MagicSpecs.ofDomains_run, MagicSpecs.ofHoare, refCell3MagicSpec]
  imodintro
  iexists (.activeModel hv flag)
  isplitl [Hmod]
  · isplitl []; · ipureintro; exact hflag
    · iexact Hmod
  iintro %opt_z Hopt
  cases opt_z with
  | none => iapply Hcont $$ Hopt
  | some _ => iexfalso; iexact Hopt

/-- High-level panic WP for 3-state `refcell3BorrowMutCore` when an active or leaked
    `RefMut` guard (`refMutGuardCinvTok`, i.e. `flag = -1`) is present:
    steps to `ITree.unwind` (`Φ_unwind`) while preserving `refMutGuardCinvTok`! -/
theorem wp_refcell3_borrow_mut_panic {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : RefMutMagicSpecsIn γt MSpec)
    (τ : LLBC.Ty) (rcid rmid : Nat)
    (E : CoPset) (Φ_unwind Φ_abort : IProp GF) (Ψ : (Nat × Nat) → IProp GF) :
    ⊢@{IProp GF}
      (refMutGuardCinvTok τ γt rcid rmid -∗
      (refMutGuardCinvTok τ γt rcid rmid -∗ |={E}=> Φ_unwind) -∗
      wpWithAbort MSpec E Φ_unwind Φ_abort (refcell3BorrowMutCore τ rcid) Ψ) := by
  iintro Htok Hcont
  unfold refcell3BorrowMutCore
  rw [wpWithAbort_bind_eq]
  iapply (wp_refcell3_mut_enter_panic_step hm τ rcid rmid E Φ_unwind Φ_abort) $$ Htok
  iintro Htok
  dsimp only
  rw [wpWithAbort_unwind]
  imodintro
  iapply Hcont $$ Htok

/-- High-level panic WP for 3-state `refcell3BorrowMutCore` when `refCell3Model` has `flag ≠ 0`:
    steps to `ITree.unwind` (`Φ_unwind`) while preserving `refCell3Model`! -/
theorem wp_refcell3_borrow_mut_panic_model {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : RefMutMagicSpecsIn γt MSpec)
    (τ : LLBC.Ty) (rcid : Nat) (hv : LLBCSharp.DataVal) (flag : Int) (hflag : flag ≠ 0)
    (E : CoPset) (Φ_unwind Φ_abort : IProp GF) (Ψ : (Nat × Nat) → IProp GF) :
    ⊢@{IProp GF}
      (refCell3Model rcid (1 : _root_.Iris.Qp).half (hv, flag) -∗
      (refCell3Model rcid (1 : _root_.Iris.Qp).half (hv, flag) -∗ |={E}=> Φ_unwind) -∗
      wpWithAbort MSpec E Φ_unwind Φ_abort (refcell3BorrowMutCore τ rcid) Ψ) := by
  iintro Hmod Hcont
  unfold refcell3BorrowMutCore
  rw [wpWithAbort_bind_eq]
  iapply (wp_refcell3_mut_enter_panic_model_step hm τ rcid hv flag hflag E Φ_unwind Φ_abort) $$ Hmod
  iintro Hmod
  dsimp only
  rw [wpWithAbort_unwind]
  imodintro
  iapply Hcont $$ Hmod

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
  rw [hz_eq, UnsafeAutomation.wpWithAbort_specE_call (extra := some (1, .bot τ))]
  iapply (hm _ _ _ (.inl rfl))
  simp [refMutAllMagicSpecs, MagicSpecs.ofDomains_run, MagicSpecs.ofHoare, refCell3MagicSpec]
  imodintro
  iexists ()
  isplitl []; · ipureintro; exact hty
  · iintro %u Hrc_mod
    cases u
    iapply Hcont $$ Hrc_mod

/-- `fSem`-level panic WP for Tier-1 `refcell3BorrowMutExternOf` when an active or leaked
    `RefMut` guard (`refMutGuardCinvTok`, i.e. `flag = -1`) is present:
    `wrapFnToSem` catches `ITree.unwind` and returns `.inr []` (`FnOutcome SpecE`) while
    preserving `refMutGuardCinvTok`! -/
theorem wp_refcell3_borrow_mut_fSem_panic {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : RefMutMagicSpecsIn γt MSpec)
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (rcid rmid : Nat) (name : String := "refcell_borrow_mut")
    (E : CoPset) (Φ_unwind Φ_abort : IProp GF)
    (Ψ : LLBCSharp.FnOutcome SpecE → IProp GF) :
    ⊢@{IProp GF}
      (refMutGuardCinvTok τ γt rcid rmid -∗
      (refMutGuardCinvTok τ γt rcid rmid -∗ |={E}=> Ψ (.inr [])) -∗
      wpWithAbort MSpec E Φ_unwind Φ_abort
        ((refcell3BorrowMutExternOf τ hnb name).fSem [.adt "RefCell" (.nat rcid)]) Ψ) := by
  iintro Htok Hcont
  have hno_ns :
      (refcellBorrowMutSigOf τ name).toSymbolicStub.hasNonStaticMutSignature = Bool.false := by
    have hm_any := fun R => llbcTy_hasMutBorrowsIn_false_of_sym hnb R
    simp [refcellBorrowMutSigOf, LLBC.FunSig.toSymbolicStub,
      LLBCSharp.FunDecl.hasNonStaticMutSignature, LLBCSharp.toSymbolicTy,
      LLBCSharp.Ty.hasNonStaticMutBorrows, LLBC.AdtSpec.hasMutBorrowsIn,
      LLBC.TyList.hasMutBorrowsIn, refMutSpec, refCellSpec, hm_any]
  have h_ret :
      (Nat × Nat) =
        LLBCSharp.EraseReturn SpecE (refcellBorrowMutSigOf τ name).toSymbolicStub := by
    rw [LLBCSharp.EraseReturn, hno_ns]; rfl
  let args : LLBCSharp.EraseTuple
    ((refcellBorrowMutSigOf τ name).toSymbolicStub.params.map Prod.snd) := rcid
  have hsem := (congrArg (LLBCSharp.wrapFnToSem (refcellBorrowMutSigOf τ name).toSymbolicStub
      (refcell3BorrowMutFnOf τ hnb name))
    (show ([.adt "RefCell" (.nat rcid)] : List LLBCSharp.DataVal) =
      LLBCSharp.toDataTuple ((refcellBorrowMutSigOf τ name).toSymbolicStub.params.map Prod.snd) args from rfl)).trans
    (LLBCSharp.wrapFnToSem_toDataTuple (refcellBorrowMutSigOf τ name).toSymbolicStub
      (refcell3BorrowMutFnOf τ hnb name) args)
  simp only [hno_ns, Bool.false_eq_true, ↓reduceIte] at hsem
  dsimp only [refcell3BorrowMutExternOf, ExternFun.ofFnLean]
  rw [hsem, wpWithAbort_bind_eq, wpWithAbort_catchUnwind_eq]
  dsimp only [args, refcell3BorrowMutFnOf]
  erw [UnsafeAutomation.wpWithAbort_cast_ret _ h_ret]
  iapply (wp_refcell3_borrow_mut_panic hm τ rcid rmid E _ Φ_abort) $$ Htok
  iintro Htok
  rw [wpWithAbort_ret]
  iapply Hcont $$ Htok

/-- `fSem`-level panic WP for Tier-1 `refcell3BorrowMutExternOf` when `refCell3Model` has `flag ≠ 0`:
    `wrapFnToSem` catches `ITree.unwind` and returns `.inr []` while preserving `refCell3Model`! -/
theorem wp_refcell3_borrow_mut_fSem_panic_model {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : RefMutMagicSpecsIn γt MSpec)
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (rcid : Nat) (hv : LLBCSharp.DataVal) (flag : Int) (hflag : flag ≠ 0)
    (name : String := "refcell_borrow_mut")
    (E : CoPset) (Φ_unwind Φ_abort : IProp GF)
    (Ψ : LLBCSharp.FnOutcome SpecE → IProp GF) :
    ⊢@{IProp GF}
      (refCell3Model rcid (1 : _root_.Iris.Qp).half (hv, flag) -∗
      (refCell3Model rcid (1 : _root_.Iris.Qp).half (hv, flag) -∗ |={E}=> Ψ (.inr [])) -∗
      wpWithAbort MSpec E Φ_unwind Φ_abort
        ((refcell3BorrowMutExternOf τ hnb name).fSem [.adt "RefCell" (.nat rcid)]) Ψ) := by
  iintro Hmod Hcont
  have hno_ns :
      (refcellBorrowMutSigOf τ name).toSymbolicStub.hasNonStaticMutSignature = Bool.false := by
    have hm_any := fun R => llbcTy_hasMutBorrowsIn_false_of_sym hnb R
    simp [refcellBorrowMutSigOf, LLBC.FunSig.toSymbolicStub,
      LLBCSharp.FunDecl.hasNonStaticMutSignature, LLBCSharp.toSymbolicTy,
      LLBCSharp.Ty.hasNonStaticMutBorrows, LLBC.AdtSpec.hasMutBorrowsIn,
      LLBC.TyList.hasMutBorrowsIn, refMutSpec, refCellSpec, hm_any]
  have h_ret :
      (Nat × Nat) =
        LLBCSharp.EraseReturn SpecE (refcellBorrowMutSigOf τ name).toSymbolicStub := by
    rw [LLBCSharp.EraseReturn, hno_ns]; rfl
  let args : LLBCSharp.EraseTuple
    ((refcellBorrowMutSigOf τ name).toSymbolicStub.params.map Prod.snd) := rcid
  have hsem := (congrArg (LLBCSharp.wrapFnToSem (refcellBorrowMutSigOf τ name).toSymbolicStub
      (refcell3BorrowMutFnOf τ hnb name))
    (show ([.adt "RefCell" (.nat rcid)] : List LLBCSharp.DataVal) =
      LLBCSharp.toDataTuple ((refcellBorrowMutSigOf τ name).toSymbolicStub.params.map Prod.snd) args from rfl)).trans
    (LLBCSharp.wrapFnToSem_toDataTuple (refcellBorrowMutSigOf τ name).toSymbolicStub
      (refcell3BorrowMutFnOf τ hnb name) args)
  simp only [hno_ns, Bool.false_eq_true, ↓reduceIte] at hsem
  dsimp only [refcell3BorrowMutExternOf, ExternFun.ofFnLean]
  rw [hsem, wpWithAbort_bind_eq, wpWithAbort_catchUnwind_eq]
  dsimp only [args, refcell3BorrowMutFnOf]
  erw [UnsafeAutomation.wpWithAbort_cast_ret _ h_ret]
  iapply (wp_refcell3_borrow_mut_panic_model hm τ rcid hv flag hflag E _ Φ_abort) $$ Hmod
  iintro Hmod
  rw [wpWithAbort_ret]
  iapply Hcont $$ Hmod

end TriggerSpecs

end BodySoundnessHelpers

end LeanDev.LLBC.RefMutLib
