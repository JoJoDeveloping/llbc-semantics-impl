import LeanDev.Examples.UnsafeCellAndCell
import Iris.Algebra.Lib.DFracAgree

/-!
# `RefCell<T>`, `Rc<T>`, and Composed `Cell<Rc<Int>>` + `Rc<Cell<Int>>` (`SemAdtEnv` + `SpecE`)

This module builds on `LeanDev.Examples.Lib.UnsafeCell` (`SpecE`, `"pcell"`) and
`LeanDev.Examples.UnsafeCellAndCell.PartB` (`CellGpreS`, `cellSpec`, `cellSemAdtEntry`, `cellMagicSpecs`)
and delivers:

- **Ghost State (`RefCellRcGpreS`, `RefCellRcS`)**: Composes `CellS` (`LLBCS` + `CellModelF`)
  with `RefCell` (`DFracAgree` model, `GhostMap` active-reader guards, `Qp` exclusive park)
  and `Rc` (`Agree` registry, `GhostMap` clone/deref maps, `DFrac` liveness).

- **Part A (`RefCell<T>`)**: Open `SemAdtEnv` (`refCellSpec`, `refCellAdtOwn`, `refCellAdtShr`,
  `refCellSemAdtEntry`, `refCellAdtEnv`), `SpecE` (`domain := "refcell"`), parametric
  `ExternFnBodySound` proofs for `refcell_new`, `refcell_into_inner`, and monomorphized
  non-escaping combinators (`emitBack := false`) `refcell_with_borrow` (supporting nested
  re-entrant `with_borrow` inside `with_borrow`) and `refcell_with_borrow_mut`, plus an
  end-to-end `PL` adequacy proof for a safe `LLBC` `RefCell<Int>` client testing mutation and
  nested reads (`== 84`).

- **Part B (`Rc<T>` + Composed `Cell<Rc<Int>>` & `Rc<Cell<Int>>`)**: Open `SemAdtEnv` (`rcSpec`,
  100% `Timeless` `rcAdtOwn` / `rcAdtShr` with 0-step `share`/`unshare`), `SpecE` (`domain := "rc"`),
  parametric `ExternFnBodySound` proofs for `rc_new`, `rc_clone`, `rc_deref` (`emitBack := false`),
  and `rc_drop` (reclaiming the heap block with `wp_begin_load` / `wp_end_load` + `I_T.unshare` +
  `twp_free`), unified `composedAdtEnv` (`Cell + RefCell + Rc`) + `MagicSpecs.ofDomains`,
  and end-to-end `PL` adequacy proofs for `Rc<Cell<Int>>` (`== 42`) and `Cell<Rc<Int>>` (`== 106`).
-/

namespace LeanDev.LLBC.UnsafeRefCellAndRc

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.IrisWP
open LeanDev.LLBC.UnsafeCellLib
open LeanDev.LLBC.UnsafeCellAndCell.PartB
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 1: Composable Ghost State (`RefCellRcGpreS`, `RefCellRcS`) -/

section GhostState

abbrev NatMapF (V : Type) : Type := Std.ExtTreeMap Nat V compare

abbrev RefCellModelF : _root_.Iris.COFE.OFunctorPre :=
  _root_.Iris.constOF (_root_.Iris.DFracAgree.DFracAgreeR (_root_.Iris.DiscreteO (LLBCSharp.DataVal × Int)))

abbrev RefCellReaderF : _root_.Iris.COFE.OFunctorPre :=
  _root_.Iris.constOF
    (_root_.HeapView _root_.Iris.GName (_root_.Iris.Agree (_root_.Iris.DiscreteO (_root_.Iris.Qp × LLBC.Val))) NatMapF)

abbrev RefCellParkF : _root_.Iris.COFE.OFunctorPre :=
  _root_.Iris.constOF (Option (Prod _root_.Iris.Qp (_root_.Iris.Agree (_root_.Iris.DiscreteO _root_.Iris.Qp))))

abbrev RcRegF : _root_.Iris.COFE.OFunctorPre :=
  _root_.Iris.constOF
    (_root_.Iris.Agree
      (_root_.Iris.DiscreteO
        (LLBC.ThreadId × PL.BlockId × _root_.Iris.GName × _root_.Iris.GName × _root_.Iris.GName × LLBCSharp.DataVal)))

abbrev RcCloneMapF : _root_.Iris.COFE.OFunctorPre :=
  _root_.Iris.constOF (_root_.HeapView Nat (_root_.Iris.Agree (_root_.Iris.DiscreteO Unit)) NatMapF)

abbrev RcDerefMapF : _root_.Iris.COFE.OFunctorPre :=
  _root_.Iris.constOF
    (_root_.HeapView Nat (_root_.Iris.Agree (_root_.Iris.DiscreteO (_root_.Iris.Qp × Nat × _root_.Iris.Qp))) NatMapF)

abbrev RcDeadF : _root_.Iris.COFE.OFunctorPre :=
  _root_.Iris.constOF (_root_.Iris.DFracAgree.DFracAgreeR (_root_.Iris.DiscreteO Bool))

class RefCellRcGpreS (GF : BundledGFunctors) where
  refCellModelElem : _root_.Iris.ElemG GF RefCellModelF
  refCellReaderElem : _root_.Iris.GhostMapG GF _root_.Iris.GName (_root_.Iris.Qp × LLBC.Val) NatMapF
  refCellParkElem : _root_.Iris.ElemG GF RefCellParkF
  rcRegElem : _root_.Iris.ElemG GF RcRegF
  rcCloneElem : _root_.Iris.GhostMapG GF Nat Unit NatMapF
  rcDerefElem : _root_.Iris.GhostMapG GF Nat (_root_.Iris.Qp × Nat × _root_.Iris.Qp) NatMapF
  rcDeadElem : _root_.Iris.ElemG GF RcDeadF

attribute [reducible, instance] RefCellRcGpreS.refCellModelElem
attribute [reducible, instance] RefCellRcGpreS.refCellReaderElem
attribute [reducible, instance] RefCellRcGpreS.refCellParkElem
attribute [reducible, instance] RefCellRcGpreS.rcRegElem
attribute [reducible, instance] RefCellRcGpreS.rcCloneElem
attribute [reducible, instance] RefCellRcGpreS.rcDerefElem
attribute [reducible, instance] RefCellRcGpreS.rcDeadElem

/-- Canonical `BundledGFunctors` extending `CellS` (`0..13`) at indices `14..20`. -/
def RefCellRcS : BundledGFunctors
  | 14 => ⟨RefCellModelF⟩
  | 15 => ⟨RefCellReaderF⟩
  | 16 => ⟨RefCellParkF⟩
  | 17 => ⟨RcRegF⟩
  | 18 => ⟨RcCloneMapF⟩
  | 19 => ⟨RcDerefMapF⟩
  | 20 => ⟨RcDeadF⟩
  | k => CellS k

instance instRefCellRcGpreS_RefCellRcS : RefCellRcGpreS RefCellRcS where
  refCellModelElem := ⟨14, rfl⟩
  refCellReaderElem := ⟨⟨15, rfl⟩⟩
  refCellParkElem := ⟨16, rfl⟩
  rcRegElem := ⟨17, rfl⟩
  rcCloneElem := ⟨⟨18, rfl⟩⟩
  rcDerefElem := ⟨⟨19, rfl⟩⟩
  rcDeadElem := ⟨20, rfl⟩

instance instCellGpreS_RefCellRcS : CellGpreS RefCellRcS where
  cellElem := ⟨13, rfl⟩

instance instLLBCBaseGpreS_RefCellRcS : LLBC.Iris.LLBCBaseGpreS .hasLC RefCellRcS where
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

section GhostLemmas

variable {GF : BundledGFunctors} [R : RefCellRcGpreS GF]

/-! ### `RefCell` Ghost Lemmas (`refCellModel`, `refCellPark`, `refCellReader`) -/

def refCellModel (rcid : _root_.Iris.GName) (q : _root_.Iris.Qp) (dv : LLBCSharp.DataVal × Int) :
    IProp GF :=
  _root_.Iris.iOwn (E := R.refCellModelElem) rcid
    (_root_.Iris.DFracAgree.Frac.mk (A := _root_.Iris.DiscreteO (LLBCSharp.DataVal × Int)) q ⟨dv⟩ :
      RefCellModelF.ap (IProp GF))

instance instTimelessRefCellModel (rcid : _root_.Iris.GName) (q : _root_.Iris.Qp)
    (dv : LLBCSharp.DataVal × Int) :
    BI.Timeless (PROP := IProp GF) (refCellModel rcid q dv) := by
  unfold refCellModel; infer_instance

instance instFractionalRefCellModel (rcid : _root_.Iris.GName) (dv : LLBCSharp.DataVal × Int) :
    Fractional (PROP := IProp GF) (fun q => refCellModel rcid q dv) where
  fractional p q := by
    unfold refCellModel
    refine .trans ?_ _root_.Iris.iOwn_op
    exact BIBase.BiEntails.of_eq (congrArg (_root_.Iris.iOwn (E := R.refCellModelElem) rcid)
      (_root_.Iris.DFracAgree.Frac.mk_op (A := _root_.Iris.DiscreteO (LLBCSharp.DataVal × Int))))

instance instAsFractionalRefCellModel (rcid : _root_.Iris.GName) (q : _root_.Iris.Qp)
    (dv : LLBCSharp.DataVal × Int) :
    AsFractional (PROP := IProp GF) (refCellModel rcid q dv) ioΦ
      (fun p => refCellModel rcid p dv) ioq q :=
  fractional_as_fractional (Φ := fun p => refCellModel rcid p dv) q

theorem refCellModel_alloc (dv : LLBCSharp.DataVal × Int) :
    ⊢@{IProp GF} |==> ∃ rcid : _root_.Iris.GName,
      refCellModel rcid (1 : _root_.Iris.Qp).half dv ∗
      refCellModel rcid (1 : _root_.Iris.Qp).half dv := by
  let a1 : RefCellModelF.ap (IProp GF) :=
    _root_.Iris.DFracAgree.Frac.mk (A := _root_.Iris.DiscreteO (LLBCSharp.DataVal × Int)) (1 : _root_.Iris.Qp).half ⟨dv⟩
  have hv : ✓ (a1 • a1) := by
    rw [← _root_.Iris.DFracAgree.Frac.mk_op, _root_.Iris.Qp.half_add_half]
    exact ⟨_root_.Iris.DFrac.valid_own_one, _root_.Iris.Agree.toAgree_valid⟩
  imod (_root_.Iris.iOwn_alloc (E := R.refCellModelElem) (a1 • a1) hv) with ⟨%rcid, Hown⟩
  imodintro
  iexists rcid
  icases (_root_.Iris.iOwn_op (E := R.refCellModelElem)).mp $$ Hown with ⟨H1, H2⟩
  unfold refCellModel
  iframe H1 H2

theorem refCellModel_valid {rcid : _root_.Iris.GName} {q₁ q₂ : _root_.Iris.Qp}
    {dv₁ dv₂ : LLBCSharp.DataVal × Int} :
    ⊢@{IProp GF} refCellModel rcid q₁ dv₁ -∗ refCellModel rcid q₂ dv₂ -∗
      ⌜(q₁ + q₂).val ≤ 1 ∧ dv₁ = dv₂⌝ := by
  unfold refCellModel
  iintro H1 H2
  ihave %hv := (_root_.Iris.iOwn_cmraValid_op (E := R.refCellModelElem) (γ := rcid)) $$ [$H1 $H2]
  ipureintro
  obtain ⟨hle, heq⟩ := (_root_.Iris.DFracAgree.Frac.op_valid).mp hv
  exact ⟨hle, congrArg _root_.Iris.DiscreteO.car heq⟩

theorem refCellModel_agree {rcid : _root_.Iris.GName} {q₁ q₂ : _root_.Iris.Qp}
    {dv₁ dv₂ : LLBCSharp.DataVal × Int} :
    ⊢@{IProp GF} refCellModel rcid q₁ dv₁ -∗ refCellModel rcid q₂ dv₂ -∗ ⌜dv₁ = dv₂⌝ := by
  iintro H1 H2
  icases refCellModel_valid $$ H1 H2 with ⟨-, $⟩

theorem refCellModel_gt_one_false {rcid : _root_.Iris.GName} {q₁ q₂ : _root_.Iris.Qp}
    {dv₁ dv₂ : LLBCSharp.DataVal × Int} (hgt : 1 < (q₁ + q₂).val) :
    ⊢@{IProp GF} refCellModel rcid q₁ dv₁ -∗ refCellModel rcid q₂ dv₂ -∗ False := by
  iintro H1 H2
  icases refCellModel_valid $$ H1 H2 with ⟨%hle, -⟩
  exact absurd hle (by grind)

theorem refCellModel_combine {rcid : _root_.Iris.GName} {q₁ q₂ : _root_.Iris.Qp}
    {dv₁ dv₂ : LLBCSharp.DataVal × Int} :
    ⊢@{IProp GF} refCellModel rcid q₁ dv₁ -∗ refCellModel rcid q₂ dv₂ -∗
      ⌜dv₁ = dv₂⌝ ∗ refCellModel rcid (q₁ + q₂) dv₁ := by
  iintro H1 H2
  icases refCellModel_agree $$ H1 H2 with %heq
  subst heq
  isplitl []; · ipureintro; rfl
  iapply (Fractional.fractional (Φ := fun q => refCellModel (GF := GF) rcid q dv₁) q₁ q₂).mpr
  iframe H1 H2

theorem refCellModel_update {rcid : _root_.Iris.GName} {q₁ q₂ : _root_.Iris.Qp}
    (hq : q₁ + q₂ = 1) {dv₁ dv₂ : LLBCSharp.DataVal × Int} (dv' : LLBCSharp.DataVal × Int) :
    ⊢@{IProp GF} refCellModel rcid q₁ dv₁ -∗ refCellModel rcid q₂ dv₂ ==∗
      refCellModel rcid q₁ dv' ∗ refCellModel rcid q₂ dv' := by
  unfold refCellModel
  iintro H1 H2
  have hupd := _root_.Iris.DFracAgree.Frac.update₂
    (A := _root_.Iris.DiscreteO (LLBCSharp.DataVal × Int)) (a₁ := ⟨dv₁⟩) (a₂ := ⟨dv₂⟩) (a' := ⟨dv'⟩) hq
  imod (_root_.Iris.iOwn_update_op (E := R.refCellModelElem) hupd) $$ [H1 H2] with H'
  · iframe H1 H2
  imodintro
  icases (_root_.Iris.iOwn_op (E := R.refCellModelElem)).mp $$ H' with ⟨H1', H2'⟩
  iframe H1' H2'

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

/-! ### `Rc` Ghost Lemmas (`rcReg`, `rcCloneTok`, `rcDerefTok`, `rcAlive`, `rcDead`) -/

def rcReg (rcid : _root_.Iris.GName)
    (info : LLBC.ThreadId × PL.BlockId × _root_.Iris.GName × _root_.Iris.GName × _root_.Iris.GName × LLBCSharp.DataVal) :
    IProp GF :=
  _root_.Iris.iOwn (E := R.rcRegElem) rcid (_root_.Iris.toAgree (_root_.Iris.DiscreteO.mk info))

instance instTimelessRcReg (rcid : _root_.Iris.GName)
    (info : LLBC.ThreadId × PL.BlockId × _root_.Iris.GName × _root_.Iris.GName × _root_.Iris.GName × LLBCSharp.DataVal) :
    BI.Timeless (PROP := IProp GF) (rcReg rcid info) := by
  unfold rcReg; infer_instance

instance instPersistentRcReg (rcid : _root_.Iris.GName)
    (info : LLBC.ThreadId × PL.BlockId × _root_.Iris.GName × _root_.Iris.GName × _root_.Iris.GName × LLBCSharp.DataVal) :
    BI.Persistent (PROP := IProp GF) (rcReg rcid info) := by
  unfold rcReg; infer_instance

theorem rcReg_alloc
    (info : LLBC.ThreadId × PL.BlockId × _root_.Iris.GName × _root_.Iris.GName × _root_.Iris.GName × LLBCSharp.DataVal) :
    ⊢@{IProp GF} |==> ∃ rcid : _root_.Iris.GName, rcReg rcid info :=
  _root_.Iris.iOwn_alloc (E := R.rcRegElem)
    (_root_.Iris.toAgree (_root_.Iris.DiscreteO.mk info))
    _root_.Iris.Agree.toAgree_valid

theorem rcReg_agree {rcid : _root_.Iris.GName}
    {i₁ i₂ : LLBC.ThreadId × PL.BlockId × _root_.Iris.GName × _root_.Iris.GName × _root_.Iris.GName × LLBCSharp.DataVal} :
    ⊢@{IProp GF} rcReg rcid i₁ -∗ rcReg rcid i₂ -∗ ⌜i₁ = i₂⌝ := by
  unfold rcReg
  iintro H1 H2
  ihave %hv := (_root_.Iris.iOwn_cmraValid_op (E := R.rcRegElem) (γ := rcid)) $$ [$H1 $H2]
  ipureintro
  exact _root_.Iris.DiscreteO.eqv_inj (_root_.Iris.Agree.toAgree_inj (_root_.Iris.Agree.op_inv hv))

def rcCloneTok (γ_cl : _root_.Iris.GName) (cid : Nat) (q : _root_.Iris.Qp) : IProp GF :=
  γ_cl ↪◯MAP[cid]{.own q} ()

instance instTimelessRcCloneTok (γ_cl : _root_.Iris.GName) (cid : Nat) (q : _root_.Iris.Qp) :
    BI.Timeless (PROP := IProp GF) (rcCloneTok γ_cl cid q) := by
  unfold rcCloneTok; infer_instance

instance instFractionalRcCloneTok (γ_cl : _root_.Iris.GName) (cid : Nat) :
    Fractional (PROP := IProp GF) (fun q => rcCloneTok γ_cl cid q) :=
  _root_.Iris.ghost_map_elem_fractional γ_cl cid ()

instance instAsFractionalRcCloneTok (γ_cl : _root_.Iris.GName) (cid : Nat) (q : _root_.Iris.Qp) :
    AsFractional (PROP := IProp GF) (rcCloneTok γ_cl cid q) ioΦ
      (fun p => rcCloneTok γ_cl cid p) ioq q :=
  fractional_as_fractional (Φ := fun p => rcCloneTok γ_cl cid p) q

def rcDerefTok (γ_dr : _root_.Iris.GName) (did : Nat)
    (info : _root_.Iris.Qp × Nat × _root_.Iris.Qp) : IProp GF :=
  γ_dr ↪◯MAP[did] info

instance instTimelessRcDerefTok (γ_dr : _root_.Iris.GName) (did : Nat)
    (info : _root_.Iris.Qp × Nat × _root_.Iris.Qp) :
    BI.Timeless (PROP := IProp GF) (rcDerefTok γ_dr did info) := by
  unfold rcDerefTok; infer_instance

def rcAlive (γ_dead : _root_.Iris.GName) (q : _root_.Iris.Qp) : IProp GF :=
  _root_.Iris.iOwn (E := R.rcDeadElem) γ_dead
    (_root_.Iris.DFracAgree.mk (A := _root_.Iris.DiscreteO Bool) (.own q) ⟨true⟩ :
      RcDeadF.ap (IProp GF))

def rcDead (γ_dead : _root_.Iris.GName) : IProp GF :=
  _root_.Iris.iOwn (E := R.rcDeadElem) γ_dead
    (_root_.Iris.DFracAgree.mk (A := _root_.Iris.DiscreteO Bool) .discard ⟨false⟩ :
      RcDeadF.ap (IProp GF))

instance instTimelessRcAlive (γ_dead : _root_.Iris.GName) (q : _root_.Iris.Qp) :
    BI.Timeless (PROP := IProp GF) (rcAlive γ_dead q) := by
  unfold rcAlive; infer_instance

instance instTimelessRcDead (γ_dead : _root_.Iris.GName) :
    BI.Timeless (PROP := IProp GF) (rcDead γ_dead) := by
  unfold rcDead; infer_instance

instance instPersistentRcDead (γ_dead : _root_.Iris.GName) :
    BI.Persistent (PROP := IProp GF) (rcDead γ_dead) := by
  unfold rcDead; infer_instance

theorem rcAlive_alloc :
    ⊢@{IProp GF} |==> ∃ γ_dead : _root_.Iris.GName,
      rcAlive γ_dead (1 : _root_.Iris.Qp).half ∗ rcAlive γ_dead (1 : _root_.Iris.Qp).half := by
  have hv : ✓ ((_root_.Iris.DFracAgree.mk (A := _root_.Iris.DiscreteO Bool)
        (.own (1 : _root_.Iris.Qp).half) ⟨true⟩ : RcDeadF.ap (IProp GF)) •
      (_root_.Iris.DFracAgree.mk (A := _root_.Iris.DiscreteO Bool)
        (.own (1 : _root_.Iris.Qp).half) ⟨true⟩ : RcDeadF.ap (IProp GF))) := by
    rw [← _root_.Iris.DFracAgree.mk_op]
    exact ⟨by change ((1 : _root_.Iris.Qp).half + (1 : _root_.Iris.Qp).half).val ≤ 1
              rw [_root_.Iris.Qp.half_add_half]; decide,
           _root_.Iris.Agree.toAgree_valid⟩
  imod (_root_.Iris.iOwn_alloc (E := R.rcDeadElem)
      ((_root_.Iris.DFracAgree.mk (A := _root_.Iris.DiscreteO Bool)
        (.own (1 : _root_.Iris.Qp).half) ⟨true⟩ : RcDeadF.ap (IProp GF)) •
      (_root_.Iris.DFracAgree.mk (A := _root_.Iris.DiscreteO Bool)
        (.own (1 : _root_.Iris.Qp).half) ⟨true⟩ : RcDeadF.ap (IProp GF))) hv) with ⟨%γ_dead, Hown⟩
  icases (_root_.Iris.iOwn_op (E := R.rcDeadElem)).mp $$ Hown with ⟨H1, H2⟩
  imodintro
  iexists γ_dead
  unfold rcAlive
  iframe H1 H2

theorem rcAlive_dead_false {γ_dead : _root_.Iris.GName} {q : _root_.Iris.Qp} :
    ⊢@{IProp GF} rcAlive γ_dead q -∗ rcDead γ_dead -∗ False := by
  unfold rcAlive rcDead
  iintro Ha Hd
  ihave %hv := (_root_.Iris.iOwn_cmraValid_op (E := R.rcDeadElem) (γ := γ_dead)) $$ [$Ha $Hd]
  ipureintro
  obtain ⟨_, heq⟩ := (_root_.Iris.DFracAgree.op_valid).mp hv
  exact absurd (congrArg _root_.Iris.DiscreteO.car heq) (by decide)

theorem rcAlive_persist {γ_dead : _root_.Iris.GName} :
    ⊢@{IProp GF} rcAlive γ_dead (1 : _root_.Iris.Qp).half -∗
      rcAlive γ_dead (1 : _root_.Iris.Qp).half ==∗ rcDead γ_dead := by
  unfold rcAlive rcDead
  iintro H1 H2
  have heq :
      (_root_.Iris.DFracAgree.mk (A := _root_.Iris.DiscreteO Bool) (.own (1 : _root_.Iris.Qp).half) ⟨true⟩ :
        RcDeadF.ap (IProp GF)) •
      (_root_.Iris.DFracAgree.mk (A := _root_.Iris.DiscreteO Bool) (.own (1 : _root_.Iris.Qp).half) ⟨true⟩ :
        RcDeadF.ap (IProp GF)) =
      _root_.Iris.DFracAgree.mk (A := _root_.Iris.DiscreteO Bool) (.own (1 : _root_.Iris.Qp)) ⟨true⟩ := by
    rw [← _root_.Iris.DFracAgree.mk_op]
    change _root_.Iris.DFracAgree.mk (A := _root_.Iris.DiscreteO Bool)
      (.own ((1 : _root_.Iris.Qp).half + (1 : _root_.Iris.Qp).half)) ⟨true⟩ = _
    rw [_root_.Iris.Qp.half_add_half]
  have hupd1 :
      (_root_.Iris.DFracAgree.mk (A := _root_.Iris.DiscreteO Bool) (.own (1 : _root_.Iris.Qp)) ⟨true⟩ :
        RcDeadF.ap (IProp GF)) ~~>
      _root_.Iris.DFracAgree.mk (A := _root_.Iris.DiscreteO Bool) (.own (1 : _root_.Iris.Qp)) ⟨false⟩ :=
    @_root_.Iris.Update.exclusive _ _ _ _ _root_.Iris.DFracAgree.mk_exclusive
      (_root_.Iris.DFracAgree.mk_valid.mpr _root_.Iris.DFrac.valid_own_one)
  have hupd2 :
      (_root_.Iris.DFracAgree.mk (A := _root_.Iris.DiscreteO Bool) (.own (1 : _root_.Iris.Qp)) ⟨false⟩ :
        RcDeadF.ap (IProp GF)) ~~>
      _root_.Iris.DFracAgree.mk (A := _root_.Iris.DiscreteO Bool) .discard ⟨false⟩ :=
    _root_.Iris.DFracAgree.persist
  have hupd :
      ((_root_.Iris.DFracAgree.mk (A := _root_.Iris.DiscreteO Bool) (.own (1 : _root_.Iris.Qp).half) ⟨true⟩ :
        RcDeadF.ap (IProp GF)) •
      (_root_.Iris.DFracAgree.mk (A := _root_.Iris.DiscreteO Bool) (.own (1 : _root_.Iris.Qp).half) ⟨true⟩ :
        RcDeadF.ap (IProp GF))) ~~>
      _root_.Iris.DFracAgree.mk (A := _root_.Iris.DiscreteO Bool) .discard ⟨false⟩ := by
    rw [heq]; exact _root_.Iris.Update.trans hupd1 hupd2
  iapply (_root_.Iris.iOwn_update_op (E := R.rcDeadElem) hupd)
  iframe H1 H2

end GhostLemmas

end GhostState

/-! ## Section 2: Part A — `RefCell<T>` Open `SemAdtEnv` -/

section RefCellOpenAdt

/-- `LLBC.AdtSpec` for `RefCell<τ>`: `!Freeze`, `isSend := τ.isSend`, `!Sync`,
    `sizeof = 1 + τ.sizeof`, logical model `.nat` carrying `rcid`. -/
def refCellSpec (τ : LLBC.Ty) : LLBC.AdtSpec :=
  .mk "RefCell" (.cons τ .nil) τ.sizeof .nat
    { isFreeze := false, isSend := τ.isSend, isSync := false }

theorem refCellSpec_sizeof (τ : LLBC.Ty) : (refCellSpec τ).sizeof = 1 + τ.sizeof := by
  simp only [LLBC.AdtSpec.sizeof, refCellSpec]
  omega

/-- Pure list-sum helper for active `RefCell` shared guards (`qSumGuards qs = some s` when `qs ≠ []`). -/
def qSumGuards : List (_root_.Iris.GName × _root_.Iris.Qp) → Option _root_.Iris.Qp
  | [] => none
  | [(_, qg)] => some qg
  | (_, qg) :: rest => (qSumGuards rest).map fun sg => qg + sg

theorem qSumGuards_cons_ne {x : _root_.Iris.GName × _root_.Iris.Qp}
    {rest : List (_root_.Iris.GName × _root_.Iris.Qp)} {sg : _root_.Iris.Qp}
    (h : qSumGuards rest = some sg) :
    qSumGuards (x :: rest) = some (x.2 + sg) := by
  cases rest with
  | nil => simp [qSumGuards] at h
  | cons y ys => simp [qSumGuards, h]

private theorem qSumGuards_some_of_ne_nil :
    ∀ (xs : List (_root_.Iris.GName × _root_.Iris.Qp)),
      xs ≠ [] → ∃ sg, qSumGuards xs = some sg
  | [], h => absurd rfl h
  | [(_, qg)], _ => ⟨qg, rfl⟩
  | (_, qg) :: y :: ys, _ => by
    obtain ⟨s1, hs⟩ := qSumGuards_some_of_ne_nil (y :: ys) (by nofun)
    exact ⟨qg + s1, by simp [qSumGuards, hs]⟩

private theorem filter_not_mem_fst :
    ∀ (xs : List (_root_.Iris.GName × _root_.Iris.Qp)) (gid : _root_.Iris.GName),
      gid ∉ xs.map Prod.fst → xs.filter (fun p => p.1 != gid) = xs
  | [], _, _ => rfl
  | x :: xs, gid, hnot => by
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    have hne : x.1 ≠ gid := Ne.symm hnot.1
    simp [bne_iff_ne, hne, filter_not_mem_fst xs gid hnot.2]

private theorem nodup_map_fst_filter :
    ∀ (xs : List (_root_.Iris.GName × _root_.Iris.Qp)) (k : _root_.Iris.GName),
      (xs.map Prod.fst).Nodup → (List.map Prod.fst (xs.filter (fun p => p.1 != k))).Nodup
  | [], _, _ => by simp
  | x :: xs, k, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.filter_cons]
    split
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => hnd.1 ?_, nodup_map_fst_filter xs k hnd.2⟩
      obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hm
      rw [← hpeq]
      exact List.mem_map_of_mem (List.mem_filter.mp hp).1
    · exact nodup_map_fst_filter xs k hnd.2

theorem qSumGuards_erase {xs : List (_root_.Iris.GName × _root_.Iris.Qp)}
    {gid : _root_.Iris.GName} {qg sg : _root_.Iris.Qp}
    (hnd : (xs.map Prod.fst).Nodup)
    (hmem : (gid, qg) ∈ xs)
    (hsum : qSumGuards xs = some sg) :
    let xs' := xs.filter (fun p => p.1 != gid)
    (xs' = [] ∧ sg = qg) ∨
    (∃ sg', xs' ≠ [] ∧ qSumGuards xs' = some sg' ∧ sg = qg + sg') := by
  induction xs generalizing sg with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases hd with ⟨g0, qg0⟩
    rcases List.mem_cons.mp hmem with ⟨rfl, rfl⟩ | htl
    · have hflt : ((gid, qg) :: tl).filter (fun p => p.1 != gid) = tl := by
        simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact filter_not_mem_fst tl gid hnd.1
      rw [hflt]
      cases tl with
      | nil =>
        simp [qSumGuards] at hsum
        left; exact ⟨rfl, Subtype.ext hsum.symm⟩
      | cons z zs =>
        obtain ⟨s1, hs⟩ := qSumGuards_some_of_ne_nil (z :: zs) (by nofun)
        rw [qSumGuards_cons_ne hs] at hsum
        injection hsum with hsg
        right; exact ⟨s1, by nofun, hs, hsg.symm⟩
    · have hne : g0 ≠ gid := fun h => by
        subst h
        exact hnd.1 (List.mem_map.mpr ⟨_, htl, rfl⟩)
      have hflt_hd : ((g0, qg0) :: tl).filter (fun p => p.1 != gid) =
          (g0, qg0) :: tl.filter (fun p => p.1 != gid) := by
        simp [bne_iff_ne, hne]
      have htl_ne : tl ≠ [] := by intro h; subst h; cases htl
      obtain ⟨s1, hs⟩ := qSumGuards_some_of_ne_nil tl htl_ne
      have hcons : qSumGuards ((g0, qg0) :: tl) = some (qg0 + s1) :=
        qSumGuards_cons_ne hs
      rw [hcons] at hsum
      injection hsum with hsg
      rcases ih hnd.2 htl hs with ⟨h_nil, h1⟩ | ⟨sg', hne', hs', h1⟩
      · rw [hflt_hd, h_nil]
        right; exact ⟨qg0, by nofun, rfl,
          Subtype.ext (by rw [← hsg, ← h1]; simp [_root_.Iris.Qp.val_add]; grind)⟩
      · rw [hflt_hd]
        right; exact ⟨qg0 + sg', by nofun, qSumGuards_cons_ne hs',
          Subtype.ext (by rw [← hsg, h1]; simp [_root_.Iris.Qp.val_add]; grind)⟩

theorem qSumGuards_list_nonempty {xs : List (_root_.Iris.GName × _root_.Iris.Qp)}
    {sg : _root_.Iris.Qp} (h : qSumGuards xs = some sg) : xs ≠ [] := by
  intro hnil; subst hnil; cases h

/-- Map corresponding to a list of active guard entries `(gid, qg)`, pinning `u_shr`. -/
def guardsToMap (u_shr : LLBC.Val) :
    List (_root_.Iris.GName × _root_.Iris.Qp) → NatMapF (_root_.Iris.Qp × LLBC.Val)
  | [] => _root_.Iris.Std.PartialMap.empty
  | (g, qg) :: rest => _root_.Iris.Std.PartialMap.insert (guardsToMap u_shr rest) g (qg, u_shr)

theorem guardsToMap_get?_iff
    (u_shr : LLBC.Val) (xs : List (_root_.Iris.GName × _root_.Iris.Qp))
    (hnd : (xs.map Prod.fst).Nodup) (g : _root_.Iris.GName) (p : _root_.Iris.Qp × LLBC.Val) :
    _root_.Iris.Std.PartialMap.get? (M := NatMapF) (guardsToMap u_shr xs) g = some p ↔
      (g, p.1) ∈ xs ∧ p.2 = u_shr := by
  induction xs with
  | nil =>
    simp only [guardsToMap]
    change _root_.Iris.Std.PartialMap.get? (M := NatMapF) ∅ g = some p ↔ (g, p.1) ∈ [] ∧ p.2 = u_shr
    rw [_root_.Iris.Std.LawfulPartialMap.get?_empty (M := NatMapF)]
    simp
  | cons hd tl ih =>
    rcases hd with ⟨g0, qg0⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [guardsToMap]
    by_cases heq : g0 = g
    · subst heq
      rw [_root_.Iris.Std.LawfulPartialMap.get?_insert_eq (M := NatMapF) rfl]
      constructor
      · intro h; injection h with hp; rw [← hp]; exact ⟨List.Mem.head _, rfl⟩
      · intro ⟨hmem, hu⟩
        rcases List.mem_cons.mp hmem with hhd | htl
        · cases hhd; rcases p with ⟨q, u⟩; subst hu; rfl
        · exact absurd (List.mem_map.mpr ⟨_, htl, rfl⟩) hnd.1
    · rw [_root_.Iris.Std.LawfulPartialMap.get?_insert_ne (M := NatMapF) heq, ih hnd.2]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨List.Mem.tail _ h1, h2⟩
      · intro ⟨hmem, h2⟩; rcases List.mem_cons.mp hmem with hhd | htl
        · cases hhd; exact absurd rfl heq
        · exact ⟨htl, h2⟩

theorem guardsToMap_delete_eq
    (u_shr : LLBC.Val) (xs : List (_root_.Iris.GName × _root_.Iris.Qp))
    (hnd : (xs.map Prod.fst).Nodup) (gid : _root_.Iris.GName) :
    _root_.Iris.Std.PartialMap.delete (M := NatMapF) (guardsToMap u_shr xs) gid =
      guardsToMap u_shr (xs.filter (fun p => p.1 != gid)) := by
  apply (_root_.Iris.Std.LawfulPartialMap.equiv_iff_eq (M := NatMapF)).mp
  intro k
  by_cases hk : k = gid
  · subst hk
    rw [_root_.Iris.Std.LawfulPartialMap.get?_delete_eq (M := NatMapF) rfl]
    symm
    cases h : _root_.Iris.Std.PartialMap.get? (M := NatMapF)
        (guardsToMap u_shr (xs.filter (fun p => p.1 != k))) k with
    | none => rfl
    | some p =>
      exfalso
      have hnd_flt := nodup_map_fst_filter xs k hnd
      have hm := (guardsToMap_get?_iff u_shr _ hnd_flt k p).mp h
      have hflt := (List.mem_filter.mp hm.1).2
      simp at hflt
  · rw [_root_.Iris.Std.LawfulPartialMap.get?_delete_ne (M := NatMapF) (Ne.symm hk)]
    have hnd_flt := nodup_map_fst_filter xs gid hnd
    cases h1 : _root_.Iris.Std.PartialMap.get? (M := NatMapF) (guardsToMap u_shr xs) k <;>
    cases h2 : _root_.Iris.Std.PartialMap.get? (M := NatMapF)
        (guardsToMap u_shr (xs.filter (fun p => p.1 != gid))) k
    · rfl
    · exfalso
      have hm := (guardsToMap_get?_iff u_shr _ hnd_flt k _).mp h2
      have hm1 := ((guardsToMap_get?_iff u_shr xs hnd k _).mpr ⟨(List.mem_filter.mp hm.1).1, hm.2⟩)
      rw [h1] at hm1; cases hm1
    · exfalso
      have hm := (guardsToMap_get?_iff u_shr xs hnd k _).mp h1
      have hm2 := ((guardsToMap_get?_iff u_shr _ hnd_flt k _).mpr
        ⟨List.mem_filter.mpr ⟨hm.1, by simp [bne_iff_ne, hk]⟩, hm.2⟩)
      rw [h2] at hm2; cases hm2
    · have hm1 := (guardsToMap_get?_iff u_shr xs hnd k _).mp h1
      have hm2 := (guardsToMap_get?_iff u_shr _ hnd_flt k _).mp h2
      have hm1' := (guardsToMap_get?_iff u_shr xs hnd k _).mpr ⟨(List.mem_filter.mp hm2.1).1, hm2.2⟩
      rw [h1] at hm1'; exact hm1'

def freshNatKey (xs : List Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: rest => max (x + 1) (freshNatKey rest)

private theorem lt_freshNatKey : ∀ (xs : List Nat) (y : Nat), y ∈ xs → y < freshNatKey xs
  | [], _, hy => by cases hy
  | z :: zs, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hzs
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (lt_freshNatKey zs y hzs) (Nat.le_max_right _ _)

theorem freshNatKey_not_mem (xs : List Nat) : freshNatKey xs ∉ xs :=
  fun hm => Nat.lt_irrefl _ (lt_freshNatKey xs _ hm)

private theorem unsyncN_rcid_sub_syncN (rcid : _root_.Iris.GName) :
    (↑(LLBC.Iris.unsyncN .@ rcid) : CoPset) ⊆ (↑LLBC.Iris.syncN : CoPset) :=
  CoPset.subseteq_trans (_root_.nclose_subseteq _ _) LLBC.Iris.unsyncN_sub_syncN

/-- Body of `NaCInv` coupling `(cid_f, cid_v)` for `&RefCell<T>`.
    - Idle (`flag = 0`): holds `UnsafeCellPermSem I_T γt cid_v v`, `refCellModel rcid (1/2) hv`,
      `γ_rd ↪●MAP ∅`, `refCellPark γ_pk 1 q_idle`.
    - Mutably borrowed (`flag = -1`): holds `pcellFrag cid_v none` (physical slice checked out of `P_pcell`),
      `refCellModel rcid (1/2) hv`, `γ_rd ↪●MAP ∅`.
    - Immutably borrowed (`flag > 0`): holds `I_T.shr γt q_rem (a.shift 1) u_shr`,
      `γ_rd ↪●MAP (guardsToMap guards)`, `refCellModel rcid (1/2) hv`,
      `_root_.Iris.CancelableInvariant.own γ_sh_f q_fp`, `refCellPark γ_pk 1.half q_fp`,
      and `pcellFrag cid_v none ∗ pcellPark cid_v 1.half q_fp.half ∗ CancelableInvariant.own γ_sh_v q_fp.half`,
      where `q_rem + sg = 1` and `guards.length = flag`. -/
def P_refcell {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [RefCellRcGpreS GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF) (γt : LLBC.ThreadId)
    (a : PL.Addr) (rcid γ_rd γ_pk γ_sh_f γ_sh_v : _root_.Iris.GName) (cid_f cid_v : LLBC.CellId) :
    IProp GF := iprop%
  (∃ (v : LLBC.Val) (hv : LLBCSharp.DataVal) (q_idle : _root_.Iris.Qp),
      ⌜LLBC.OwnPlainValTyLLBC τ v hv⌝ ∗
      LLBC.Iris.pcellFrag cid_f (some [.lit (.int 0)]) ∗
      cellInnerPerm I_T γt cid_v v ∗
      refCellModel rcid (1 : _root_.Iris.Qp).half (hv, 0) ∗
      (γ_rd ↪●MAP (_root_.Iris.Std.PartialMap.empty : NatMapF (_root_.Iris.Qp × LLBC.Val))) ∗
      refCellPark γ_pk 1 q_idle) ∨
  (∃ (hv : LLBCSharp.DataVal),
      LLBC.Iris.pcellFrag cid_f (some [.lit (.int (-1))]) ∗
      LLBC.Iris.pcellFrag cid_v none ∗
      refCellModel rcid (1 : _root_.Iris.Qp).half (hv, -1) ∗
      (γ_rd ↪●MAP (_root_.Iris.Std.PartialMap.empty : NatMapF (_root_.Iris.Qp × LLBC.Val)))) ∨
  (∃ (guards : List (_root_.Iris.GName × _root_.Iris.Qp))
     (sg q_rem q_fp : _root_.Iris.Qp) (u_shr : LLBC.Val) (hv : LLBCSharp.DataVal),
      ⌜(guards.map Prod.fst).Nodup ∧ guards ≠ [] ∧
        qSumGuards guards = some sg ∧ q_rem + sg = 1 ∧
        LLBC.ShrPlainValTyLLBC τ u_shr hv⌝ ∗
      LLBC.Iris.pcellFrag cid_f (some [.lit (.int guards.length)]) ∗
      I_T.shr γt q_rem (a.shift 1) u_shr ∗
      (γ_rd ↪●MAP guardsToMap u_shr guards) ∗
      refCellModel rcid (1 : _root_.Iris.Qp).half (hv, guards.length) ∗
      _root_.Iris.CancelableInvariant.own γ_sh_f q_fp ∗
      refCellPark γ_pk (1 : _root_.Iris.Qp).half q_fp ∗
      LLBC.Iris.pcellFrag cid_v none ∗
      LLBC.Iris.pcellPark cid_v (1 : _root_.Iris.Qp).half q_fp.half ∗
      _root_.Iris.CancelableInvariant.own γ_sh_v q_fp.half)

/-- Semantic owned `RefCell<T>` invariant (unconditionally `[Timeless]` for all `T`). -/
def refCellAdtOwn {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [RefCellRcGpreS GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF)
    (γt : LLBC.ThreadId) (mv ownAux : LLBC.ModelVal) (vs : PL.PLVal) : IProp GF := iprop%
  ∃ (rcid γ_rd γ_pk : _root_.Iris.GName) (cid_f cid_v : LLBC.CellId)
    (v : LLBC.Val) (hv : LLBCSharp.DataVal) (vs_f vs_v : PL.PLVal),
    ⌜mv = .nat rcid ∧
      ownAux = .prod (.nat cid_f) (.prod (.nat cid_v) (.prod (.nat γ_rd) (.nat γ_pk))) ∧
      vs = vs_f ++ vs_v ∧ vs_f = [.lit (.int 0)] ∧ vs_v.length = τ.sizeof ∧
      LLBC.OwnPlainValTyLLBC τ v hv ∧ (τ.isSend = Bool.true → LLBC.Iris.IsSemSend τ I_T)⌝ ∗
    LLBC.Iris.pcellAuth cid_f (some vs_f) ∗
    (∃ q_if, LLBC.Iris.pcellPark cid_f 1 q_if) ∗
    LLBC.Iris.pcellFrag cid_f (some vs_f) ∗
    LLBC.Iris.pcellAuth cid_v (some vs_v) ∗
    (∃ q_iv, LLBC.Iris.pcellPark cid_v 1 q_iv) ∗
    cellInnerPerm I_T γt cid_v v ∗
    refCellModel rcid (1 : _root_.Iris.Qp).half (hv, 0) ∗
    (γ_rd ↪●MAP (_root_.Iris.Std.PartialMap.empty : NatMapF (_root_.Iris.Qp × LLBC.Val))) ∗
    refCellPark γ_pk 1 1

/-- Semantic shared `&RefCell<T>` invariant: delegates `a` and `a.shift 1` to `P_pcell`,
    and couples `(cid_f, cid_v)` inside `NaCInv` (`unsyncN .@ rcid` on `γt.naPool`). -/
def refCellAdtShr {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [RefCellRcGpreS GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF)
    (γt : LLBC.ThreadId) (q : _root_.Iris.Qp) (a : PL.Addr) (mv shrAux : LLBC.ModelVal) :
    IProp GF := iprop%
  ∃ (rcid γ_rd γ_pk γ_sh_f γ_sh_v γ_na : _root_.Iris.GName) (cid_f cid_v : LLBC.CellId),
    ⌜mv = .nat rcid ∧
      shrAux = .prod (.nat cid_f) (.prod (.nat cid_v)
        (.prod (.nat γ_rd) (.prod (.nat γ_pk)
          (.prod (.nat γ_sh_f) (.prod (.nat γ_sh_v) (.nat γ_na)))))) ∧
      (τ.isSend = Bool.true → LLBC.Iris.IsSemSend τ I_T)⌝ ∗
    _root_.Iris.CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_f) γ_sh_f
      (LLBC.Iris.P_pcell a .int cid_f γ_sh_f) ∗
    _root_.Iris.CancelableInvariant.own γ_sh_f q ∗
    _root_.Iris.CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_v) γ_sh_v
      (LLBC.Iris.P_pcell (a.shift 1) τ cid_v γ_sh_v) ∗
    _root_.Iris.CancelableInvariant.own γ_sh_v q ∗
    LLBC.Iris.NaCInv.na_cinv γt.naPool (LLBC.Iris.unsyncN .@ rcid) γ_na
      (P_refcell τ I_T γt a rcid γ_rd γ_pk γ_sh_f γ_sh_v cid_f cid_v) ∗
    LLBC.Iris.NaCInv.own γ_na q

/-- Reusable `SemAdtEntry` for `RefCell<T>`. -/
def refCellSemAdtEntry {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [RefCellRcGpreS GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF) :
    LLBC.Iris.SemAdtEntry hlc GF (refCellSpec τ) where
  adtOwn := refCellAdtOwn τ I_T
  adtShr := refCellAdtShr τ I_T
  timeless_own _ _ _ _ := by
    letI := I_T.timeless_own
    haveI : ∀ g (m : NatMapF (_root_.Iris.Qp × LLBC.Val)),
        BI.Timeless (PROP := IProp GF) (g ↪●MAP m) := fun g m => inferInstance
    haveI : ∀ γt c v, BI.Timeless (PROP := IProp GF) (cellInnerPerm I_T γt c v) := fun γt c v => by
      unfold cellInnerPerm; infer_instance
    unfold refCellAdtOwn
    repeat (refine @BI.exists_timeless _ _ _ _ ?_; intro _)
    repeat (refine @BI.sep_timeless _ _ _ _ ?_ ?_)
    all_goals infer_instance
  fractional_shr γt a mv shrAux := by
    refine ⟨fun p q => ⟨?_, ?_⟩⟩
    · unfold refCellAdtShr
      iintro ⟨%rcid, %γ_rd, %γ_pk, %γ_sh_f, %γ_sh_v, %γ_na, %cid_f, %cid_v,
        %hpure, #Hcf, Hof, #Hcv, Hov, #Hna, Hona⟩
      icases (Fractional.fractional (Φ := fun r =>
          _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_f r) p q).mp $$ Hof with ⟨Hof1, Hof2⟩
      icases (Fractional.fractional (Φ := fun r =>
          _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_v r) p q).mp $$ Hov with ⟨Hov1, Hov2⟩
      icases (Fractional.fractional (Φ := fun r =>
          LLBC.Iris.NaCInv.own (GF := GF) γ_na r) p q).mp $$ Hona with ⟨Hona1, Hona2⟩
      isplitl [Hof1 Hov1 Hona1]
      · iexists rcid, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_na, cid_f, cid_v
        isplitl []; · ipureintro; exact hpure
        iframe Hcf Hof1 Hcv Hov1 Hna Hona1
      · iexists rcid, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_na, cid_f, cid_v
        isplitl []; · ipureintro; exact hpure
        iframe Hcf Hof2 Hcv Hov2 Hna Hona2
    · unfold refCellAdtShr
      iintro ⟨⟨%rcid1, %γ_rd1, %γ_pk1, %γ_sh_f1, %γ_sh_v1, %γ_na1, %cid_f1, %cid_v1,
                ⟨%hmv1, %hshr1, %hsend1⟩, #Hcf1, Hof1, #Hcv1, Hov1, #Hna1, Hona1⟩,
              ⟨%rcid2, %γ_rd2, %γ_pk2, %γ_sh_f2, %γ_sh_v2, %γ_na2, %cid_f2, %cid_v2,
                ⟨%hmv2, %hshr2, _⟩, _, Hof2, _, Hov2, _, Hona2⟩⟩
      rw [hmv1] at hmv2; injection hmv2 with hrcid; subst hrcid
      rw [hshr1] at hshr2
      injection hshr2 with hcf hrest; injection hcf with hcf; subst hcf
      injection hrest with hcv hrest; injection hcv with hcv; subst hcv
      injection hrest with hrd hrest; injection hrd with hrd; subst hrd
      injection hrest with hpk hrest; injection hpk with hpk; subst hpk
      injection hrest with hshf hrest; injection hshf with hshf; subst hshf
      injection hrest with hshv hna; injection hshv with hshv; injection hna with hna
      subst hshv hna
      icases (Fractional.fractional (Φ := fun r =>
          _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_f1 r) p q).mpr $$ [$Hof1 $Hof2] with Hof
      icases (Fractional.fractional (Φ := fun r =>
          _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_v1 r) p q).mpr $$ [$Hov1 $Hov2] with Hov
      icases (Fractional.fractional (Φ := fun r =>
          LLBC.Iris.NaCInv.own (GF := GF) γ_na1 r) p q).mpr $$ [$Hona1 $Hona2] with Hona
      iexists rcid1, γ_rd1, γ_pk1, γ_sh_f1, γ_sh_v1, γ_na1, cid_f1, cid_v1
      isplitl []; · ipureintro; exact ⟨hmv1, hshr1, hsend1⟩
      iframe Hcf1 Hof Hcv1 Hov Hna1 Hona
  share {E γt a mv ownAux vs} hlen := by
    rw [refCellSpec_sizeof] at hlen
    unfold refCellAdtOwn
    iintro ⟨Hsl, %rcid, %γ_rd, %γ_pk, %cid_f, %cid_v, %v, %hv, %vs_f, %vs_v,
      ⟨%hmv, %haux, %hvs_app, %hvsf, %hlen_v, %hplain, %hsend⟩,
      Haf, Hpkf, Hff, Hav, Hpkv, Hperm, Hmauth, Hrd, Hpk⟩
    subst hvs_app hvsf
    icases (PL.Iris.pointsToSlice_append a (.own 1) [.lit (.int 0)] vs_v).mp $$ Hsl with ⟨Hslf, Hslv⟩
    imod (LLBC.Iris.pcell_share (E := E) (τ := .int)) $$ Hslf [] Haf Hpkf with
      ⟨%γ_sh_f, Hcf, Hof⟩
    · ipureintro; rfl
    imod (LLBC.Iris.pcell_share (E := E) (τ := τ)) $$ Hslv [] Hav Hpkv with
      ⟨%γ_sh_v, Hcv, Hov⟩
    · ipureintro; exact hlen_v
    imod (LLBC.Iris.NaCInv.alloc (p := γt.naPool) (E := E) (N := LLBC.Iris.unsyncN .@ rcid)
        (P := P_refcell τ I_T γt a rcid γ_rd γ_pk γ_sh_f γ_sh_v cid_f cid_v))
        $$ [Hff Hperm Hmauth Hrd Hpk] with ⟨%γ_na, Hna, Hona⟩
    · inext
      unfold P_refcell
      ileft
      iexists v, hv, (1 : _root_.Iris.Qp)
      isplitl []; · ipureintro; exact hplain
      iframe Hff Hperm Hmauth Hrd Hpk
    imodintro
    iexists (.prod (.nat cid_f) (.prod (.nat cid_v)
      (.prod (.nat γ_rd) (.prod (.nat γ_pk)
        (.prod (.nat γ_sh_f) (.prod (.nat γ_sh_v) (.nat γ_na)))))))
    unfold refCellAdtShr
    iexists rcid, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_na, cid_f, cid_v
    isplitl []; · ipureintro; exact ⟨hmv, rfl, hsend⟩
    iframe Hcf Hof Hcv Hov Hna Hona
  unshare {E γt a mv shrAux} hsub := by
    letI := I_T.timeless_own
    unfold refCellAdtShr
    iintro ⟨%rcid, %γ_rd, %γ_pk, %γ_sh_f, %γ_sh_v, %γ_na, %cid_f, %cid_v,
      ⟨%hmv, %hshr, %hsend⟩, #Hcf, Hof, #Hcv, Hov, #Hna, Hona⟩
    imod (LLBC.Iris.NaCInv.cancel (CoPset.subseteq_trans (unsyncN_rcid_sub_syncN rcid) hsub)) $$
      Hna Hona with Hlat
    irevert Hlat
    unfold P_refcell
    iintro Hlat
    icases Hlat with (Hidle | Hmut | Hread)
    · haveI : BI.Timeless (PROP := IProp GF)
          (iprop(∃ (v : LLBC.Val) (hv : LLBCSharp.DataVal) (q_idle : _root_.Iris.Qp),
            ⌜LLBC.OwnPlainValTyLLBC τ v hv⌝ ∗
            LLBC.Iris.pcellFrag cid_f (some [.lit (.int 0)]) ∗
            cellInnerPerm I_T γt cid_v v ∗
            refCellModel rcid (1 : _root_.Iris.Qp).half (hv, 0) ∗
            (γ_rd ↪●MAP (_root_.Iris.Std.PartialMap.empty : NatMapF (_root_.Iris.Qp × LLBC.Val))) ∗
            refCellPark γ_pk 1 q_idle)) := by
        unfold cellInnerPerm; infer_instance
      imod Hidle with ⟨%v, %hv, %q_idle, %hplain, Hff, Hperm, Hmauth, Hrd, Hpk⟩
      imod (LLBC.Iris.pcell_unshare hsub) $$ Hcf Hof with ⟨%vs_f, %hlen_f, Hslf, Haf, Hpkf⟩
      imod (LLBC.Iris.pcell_unshare hsub) $$ Hcv Hov with ⟨%vs_v, %hlen_v, Hslv, Hav, Hpkv⟩
      icases LLBC.Iris.pcellAuth_frag_agree $$ Haf Hff with %heq_f
      injection heq_f with hvsf_eq
      subst hvsf_eq
      imod (refCellPark_update (q_new := 1)) $$ Hpk with ⟨Hpk1, Hpk2⟩
      ihave Hpk_full : refCellPark (GF := GF) γ_pk 1 1 $$ [Hpk1 Hpk2]
      · have hc := refCellPark_combine (GF := GF) (γ_pk := γ_pk)
          (q_f1 := (1 : _root_.Iris.Qp).half) (q_f2 := (1 : _root_.Iris.Qp).half) (q_p := 1)
        rw [_root_.Iris.Qp.half_add_half] at hc
        iapply hc; iframe Hpk1 Hpk2
      imodintro
      iexists (.prod (.nat cid_f) (.prod (.nat cid_v) (.prod (.nat γ_rd) (.nat γ_pk)))),
        ([.lit (.int 0)] ++ vs_v)
      isplitl []
      · ipureintro; rw [refCellSpec_sizeof, List.length_append, hlen_v]; rfl
      isplitl [Hslf Hslv]
      · rw [(PL.Iris.pointsToSlice_append a (.own 1) [.lit (.int 0)] vs_v).to_eq]
        iframe Hslf Hslv
      unfold refCellAdtOwn
      iexists rcid, γ_rd, γ_pk, cid_f, cid_v, v, hv, [.lit (.int 0)], vs_v
      isplitl []
      · ipureintro; exact ⟨hmv, rfl, rfl, rfl, hlen_v, hplain, hsend⟩
      iframe Haf Hpkf Hff Hav Hpkv Hperm Hmauth Hrd Hpk_full
    · haveI : BI.Timeless (PROP := IProp GF)
          (iprop(∃ (hv : LLBCSharp.DataVal),
            LLBC.Iris.pcellFrag cid_f (some [.lit (.int (-1))]) ∗
            LLBC.Iris.pcellFrag cid_v none ∗
            refCellModel rcid (1 : _root_.Iris.Qp).half (hv, -1) ∗
            (γ_rd ↪●MAP (_root_.Iris.Std.PartialMap.empty : NatMapF (_root_.Iris.Qp × LLBC.Val))))) := by
        infer_instance
      imod Hmut with ⟨%hv, _, Hfv_none, _, _⟩
      imod (LLBC.Iris.pcell_unshare hsub) $$ Hcv Hov with ⟨%vs_v, _, _, Hav, _⟩
      iexfalso
      icases LLBC.Iris.pcellAuth_frag_agree $$ Hav Hfv_none with %hbad
      cases hbad
    · letI : Inhabited _root_.Iris.Qp := ⟨1⟩
      letI : Inhabited LLBC.Val := ⟨.lit (.int 0)⟩
      letI : Inhabited LLBCSharp.DataVal := ⟨.unit⟩
      icases Hread with ⟨%guards, Hread⟩
      icases Hread with ⟨%sg, Hread⟩
      icases Hread with ⟨%q_rem, Hread⟩
      icases Hread with ⟨%q_fp, Hread⟩
      icases Hread with ⟨%u_shr, Hread⟩
      icases Hread with ⟨%hv, _, _, _, _, _, >Hof_bad, _, _, _, _⟩
      iexfalso
      iapply _root_.Iris.CancelableInvariant.own_one_l $$ Hof Hof_bad
  hSend hsend_s mv aux vs γt γt' _ := by
    dsimp only [refCellSpec] at hsend_s
    unfold refCellAdtOwn
    iintro ⟨%rcid, %γ_rd, %γ_pk, %cid_f, %cid_v, %v, %hv, %vs_f, %vs_v,
      ⟨%hmv, %haux, %hvs_app, %hvsf, %hlen_v, %hplain, %hsend_I⟩,
      Haf, Hpkf, Hff, Hav, Hpkv, Hperm, Hmauth, Hrd, Hpk⟩
    irevert Hperm
    unfold cellInnerPerm
    iintro ⟨%vs_p, Hfrag, Hown_T⟩
    have Hsend_T := hsend_I hsend_s hv v vs_p γt γt' hplain
    iexists rcid, γ_rd, γ_pk, cid_f, cid_v, v, hv, vs_f, vs_v
    isplitl []; · ipureintro; exact ⟨hmv, haux, hvs_app, hvsf, hlen_v, hplain, hsend_I⟩
    iframe Haf Hpkf Hff Hav Hpkv Hmauth Hrd Hpk
    iexists vs_p
    iframe Hfrag
    iapply Hsend_T $$ Hown_T
  hSync hsync_s := by
    dsimp only [refCellSpec] at hsync_s
    cases hsync_s

/-- Standalone open `SemAdtEnv` handling `RefCell<T>`. -/
def refCellAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [RefCellRcGpreS GF] :
    LLBC.Iris.SemAdtEnv hlc GF := fun s args =>
  match s.typeArgs, args with
  | .cons τ .nil, [(τ', I_T)] =>
    if h : s = refCellSpec τ ∧ τ' = τ then
      h.1 ▸ refCellSemAdtEntry τ I_T
    else LLBC.Iris.SemAdtEntry.empty s
  | _, _ => LLBC.Iris.SemAdtEntry.empty s

def HasRefCellAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [RefCellRcGpreS GF]
    (adtEnv : LLBC.Iris.SemAdtEnv hlc GF) : Prop :=
  ∀ (τ : LLBC.Ty),
    LLBC.Iris.evalAdtSpecSem adtEnv (refCellSpec τ) =
      refCellSemAdtEntry τ (LLBC.Iris.evalTySem adtEnv τ)

theorem refCellAdtEnv_hasRefCellAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [RefCellRcGpreS GF] :
    HasRefCellAdtEnv (refCellAdtEnv (hlc := hlc) (GF := GF)) := by
  intro τ
  dsimp only [LLBC.Iris.evalAdtSpecSem, LLBC.Iris.evalTyListSem, LLBC.AdtSpec.typeArgs,
    refCellSpec, refCellAdtEnv]
  exact (dite_eq_left_of_eq_true (eq_true (And.intro rfl rfl : _ ∧ τ = τ))).trans rfl

theorem refCellAdtEnv_wf {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [RefCellRcGpreS GF] :
    LLBC.Iris.WellFormedSemAdtEnv (refCellAdtEnv (hlc := hlc) (GF := GF)) :=
  LLBC.Iris.WellFormedSemAdtEnv.ofEntries refCellAdtEnv

/-- Adapter lifting `refCellAdtEnv` to `∀ {hlc} {GF} [LLBCBaseGS hlc GF], SemAdtEnv hlc GF`. -/
noncomputable def refCellAdtEnvOrEmpty {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] : LLBC.Iris.SemAdtEnv hlc GF :=
  open Classical in
  if h : Nonempty (RefCellRcGpreS GF) then
    letI : RefCellRcGpreS GF := Classical.choice h
    refCellAdtEnv
  else LLBC.Iris.SemAdtEnv.empty

theorem refCellAdtEnvOrEmpty_wf {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] :
    LLBC.Iris.WellFormedSemAdtEnv (refCellAdtEnvOrEmpty (hlc := hlc) (GF := GF)) := by
  open Classical in
  unfold refCellAdtEnvOrEmpty
  split
  · next h =>
    letI := Classical.choice h
    exact refCellAdtEnv_wf
  · exact LLBC.Iris.WellFormedSemAdtEnv.empty

theorem refCellAdtEnvOrEmpty_hasRefCellAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] (h : Nonempty (RefCellRcGpreS GF)) :
    letI : RefCellRcGpreS GF := Classical.choice h
    HasRefCellAdtEnv (refCellAdtEnvOrEmpty (hlc := hlc) (GF := GF)) := by
  intro τ
  open Classical in
  unfold refCellAdtEnvOrEmpty
  simp only [h, ↓reduceDIte]
  exact @refCellAdtEnv_hasRefCellAdtEnv hlc GF _ (Classical.choice h) τ

end RefCellOpenAdt

/-! ## Section 3: Part A — `RefCell<T>` Specs, `PL` Implementations, & `ExternFnBodySound` -/

section RefCellSignaturesAndSpecs

/-- Predicate checking whether region `r` occurs in a `LLBCSharp.Ty` (for `0 ∉ τ_env`). -/
def symTyHasRegion (r : LLBCSharp.RegionVar) : LLBCSharp.Ty → Bool
  | .bool | .int | .unit | .rawPtr _ | .unsafeCell _ | .adt _ => false
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => symTyHasRegion r τ₀ || symTyHasRegion r τ₁
  | .ref ρ τ | .refMut ρ τ => (ρ == r) || symTyHasRegion r τ

private theorem llbcShrLeaves_plain_nil {σ : LLBCSharp.Ty} (hnb : σ.hasBorrows = Bool.false)
    {v : LLBC.Val} {hv : LLBCSharp.DataVal} (hp : OwnPlainValTy σ v hv) :
    llbcShrLeaves σ v hv = [] := by
  induction hp with
  | bool | int | unit | rawPtr | unsafeCell | adt => simp [llbcShrLeaves]
  | pair _ _ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    simp [llbcShrLeaves, ih₀ hnb.1, ih₁ hnb.2]
  | left | right => simp [llbcShrLeaves]

private theorem llbcShrLeaves_not_region_of_symTyHasRegion_false {r : LLBCSharp.RegionVar}
    {σ : LLBCSharp.Ty} (hr : symTyHasRegion r σ = Bool.false)
    {v : LLBC.Val} {hv : LLBCSharp.DataVal} (htm : TyMatchesLLBC σ v hv) :
    ∀ l ∈ llbcShrLeaves σ v hv, l.1 ≠ r := by
  induction htm with
  | plain hnb hp =>
    intro l hl
    rw [llbcShrLeaves_plain_nil hnb hp] at hl
    cases hl
  | pair _ _ ih₀ ih₁ =>
    simp only [symTyHasRegion, Bool.or_eq_false_iff] at hr
    intro l hl
    simp only [llbcShrLeaves, List.mem_append] at hl
    rcases hl with hl₀ | hl₁
    · exact ih₀ hr.1 l hl₀
    · exact ih₁ hr.2 l hl₁
  | «mut» _ _ => intro l hl; simp only [llbcShrLeaves] at hl; cases hl
  | @shr ρ τ ℓ hv _ =>
    simp only [symTyHasRegion, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hr
    intro l hl
    simp only [llbcShrLeaves, List.mem_singleton] at hl
    rcases hl with rfl; exact hr.1

private theorem shrTokMatch_not_region_of_symTyHasRegion_false {r : LLBCSharp.RegionVar}
    {σ : LLBCSharp.Ty} (hr : symTyHasRegion r σ = Bool.false)
    {v : LLBC.Val} {hv : LLBCSharp.DataVal} (htm : TyMatchesLLBC σ v hv)
    {xs : List (LLBCSharp.RegionVar × LLBC.Loan × LLBCSharp.IrisWP.PosFrac × LLBC.Val)}
    (hm : ShrTokMatch xs (llbcShrLeaves σ v hv)) :
    ∀ x ∈ xs, x.1 ≠ r := by
  have hleaves := llbcShrLeaves_not_region_of_symTyHasRegion_false hr htm
  have aux : ∀ (l : List (LLBCSharp.RegionVar × LLBC.Loan × LLBCSharp.Ty × LLBCSharp.DataVal))
      (xs' : List (LLBCSharp.RegionVar × LLBC.Loan × LLBCSharp.IrisWP.PosFrac × LLBC.Val)),
      ShrTokMatch xs' l → (∀ y ∈ l, y.1 ≠ r) →
      ∀ x ∈ xs', x.1 ≠ r := by
    intro l xs' hm' hl x hx'
    dsimp only [ShrTokMatch] at hm'
    induction hm' generalizing x with
    | nil => cases hx'
    | @cons a b xs'' l'' hab _ ih =>
      rcases List.mem_cons.mp hx' with rfl | hx''
      · rw [hab.1]; exact hl b (List.Mem.head _)
      · exact ih (fun y hy => hl y (List.Mem.tail _ hy)) x hx''
  exact aux (llbcShrLeaves σ v hv) xs hm hleaves

/-! #### `LLBC.FunSig` Specifications -/

def refcellNewSigOf (τ : LLBC.Ty) (name : String := "refcell_new") : LLBC.FunSig :=
  { name, regions := [], params := [("x", τ)], retTy := .adt (refCellSpec τ) }

def refcellIntoInnerSigOf (τ : LLBC.Ty) (name : String := "refcell_into_inner") : LLBC.FunSig :=
  { name, regions := [], params := [("r", .adt (refCellSpec τ))], retTy := τ }

def refcellBorrowCbSigOf (τ τ_env τ_ret : LLBC.Ty) (rs_env : List LLBC.RegionVar)
    (cbName : String) : LLBC.FunSig :=
  { name := cbName, regions := 0 :: rs_env, params := [("x", .ref 0 τ), ("env", τ_env)],
    retTy := τ_ret, emitBack := Bool.false }

def refcellWithBorrowSigOf (τ τ_env τ_ret : LLBC.Ty) (rs_env : List LLBC.RegionVar)
    (name : String) : LLBC.FunSig :=
  { name, regions := 0 :: rs_env, params := [("r", .ref 0 (.adt (refCellSpec τ))), ("env", τ_env)],
    retTy := τ_ret, emitBack := Bool.false }

def refcellMutCbSigOf (τ τ_env τ_ret : LLBC.Ty) (rs_env : List LLBC.RegionVar)
    (cbName : String) : LLBC.FunSig :=
  { name := cbName, regions := 0 :: rs_env, params := [("x", .refMut 0 τ), ("env", τ_env)],
    retTy := τ_ret, emitBack := Bool.false }

def refcellWithBorrowMutSigOf (τ τ_env τ_ret : LLBC.Ty) (rs_env : List LLBC.RegionVar)
    (name : String) : LLBC.FunSig :=
  { name, regions := 0 :: rs_env, params := [("r", .ref 0 (.adt (refCellSpec τ))), ("env", τ_env)],
    retTy := τ_ret, emitBack := Bool.false }

/-! #### `PL.FunDecl` Implementations -/

def refcellNewPLDeclOf (τ : LLBC.Ty) (name : String := "refcell_new") : PL.FunDecl :=
  { name, params := ["x"], locals := [], retVar := "ret", retSz := 1 + τ.sizeof,
    body := .seq (.assign (.proj (.var "ret") 0) (.op (.lit (.int 0))))
      (.seq (.assign (.proj (.var "ret") 1) (.op (.copy (.var "x") τ.sizeof))) .ret) }

def refcellIntoInnerPLDeclOf (τ : LLBC.Ty) (name : String := "refcell_into_inner") : PL.FunDecl :=
  { name, params := ["r"], locals := [], retVar := "ret", retSz := τ.sizeof,
    body := .seq (.assign (.var "ret") (.op (.copy (.proj (.var "r") 1) τ.sizeof))) .ret }

def refcellWithBorrowPLDeclOf (τ_env τ_ret : LLBC.Ty) (name cbName : String) : PL.FunDecl :=
  { name,
    params := ["r", "env"],
    locals := [("flag", 1), ("cond", 1), ("ptr_v", 1), ("nflag", 1)],
    retVar := "ret",
    retSz := τ_ret.sizeof,
    body := .seq (.assign (.var "flag") (.op (.copy (.proj (.deref (.var "r")) 0) 1)))
      (.seq (.assign (.var "cond") (.binop .le (.copy (.var "flag") 1) (.lit (.int (-1)))))
        (.ite (.copy (.var "cond") 1)
          .panic
          (.seq (.assign (.var "nflag") (.binop .add (.copy (.var "flag") 1) (.lit (.int 1))))
            (.seq (.assign (.proj (.deref (.var "r")) 0) (.op (.copy (.var "nflag") 1)))
              (.seq (.assign (.var "ptr_v") (.rawPtr (.proj (.deref (.var "r")) 1)))
                (.seq (.call (.var "ret") cbName [.copy (.var "ptr_v") 1, .copy (.var "env") τ_env.sizeof])
                  (.seq (.assign (.var "flag") (.op (.copy (.proj (.deref (.var "r")) 0) 1)))
                    (.seq (.assign (.var "nflag") (.binop .sub (.copy (.var "flag") 1) (.lit (.int 1))))
                      (.seq (.assign (.proj (.deref (.var "r")) 0) (.op (.copy (.var "nflag") 1)))
                        .ret))))))))) }

def refcellWithBorrowMutPLDeclOf (τ_env τ_ret : LLBC.Ty) (name cbName : String) : PL.FunDecl :=
  { name,
    params := ["r", "env"],
    locals := [("flag", 1), ("cond", 1), ("ptr_v", 1)],
    retVar := "ret",
    retSz := τ_ret.sizeof,
    body := .seq (.assign (.var "flag") (.op (.copy (.proj (.deref (.var "r")) 0) 1)))
      (.seq (.assign (.var "cond") (.binop .eq (.copy (.var "flag") 1) (.lit (.int 0))))
        (.ite (.copy (.var "cond") 1)
          (.seq (.assign (.proj (.deref (.var "r")) 0) (.op (.lit (.int (-1)))))
            (.seq (.assign (.var "ptr_v") (.rawPtr (.proj (.deref (.var "r")) 1)))
              (.seq (.call (.var "ret") cbName [.copy (.var "ptr_v") 1, .copy (.var "env") τ_env.sizeof])
                (.seq (.assign (.proj (.deref (.var "r")) 0) (.op (.lit (.int 0))))
                  .ret))))
          .panic)) }

/-! #### ITree Models (`SpecE`, `domain := "refcell"`) -/

def refcellNewCore (τ : LLBC.Ty) (x : eraseTy (toSymbolicTy τ)) :
    ITree (BaseE ⊕ₑ SpecE) Nat :=
  SpecE.call "refcell" "new" [toDataVal (toSymbolicTy τ) x]
    (.data (.adt "RefCell" .nat)) (some (1, .bot τ))

def refcellNewFnOf (τ : LLBC.Ty) (name : String := "refcell_new") :
    FnLean SpecE (refcellNewSigOf τ name).toSymbolicStub :=
  fun x =>
    cast (congrArg (ITree (BaseE ⊕ₑ SpecE)) (eraseReturn_noRegions (E := SpecE) rfl).symm)
      (refcellNewCore τ x)

def refcellIntoInnerCore (τ : LLBC.Ty) (rcid : Nat) :
    ITree (BaseE ⊕ₑ SpecE) (eraseTy (toSymbolicTy τ)) :=
  ITree.bind
    (SpecE.call "refcell" "into_inner" [.adt "RefCell" (.nat rcid)]
      (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
    fun z => .ret (dataToEraseTy (toSymbolicTy τ) z)

def refcellIntoInnerFnOf (τ : LLBC.Ty) (name : String := "refcell_into_inner") :
    FnLean SpecE (refcellIntoInnerSigOf τ name).toSymbolicStub :=
  fun rcid =>
    cast (congrArg (ITree (BaseE ⊕ₑ SpecE)) (eraseReturn_noRegions (E := SpecE) rfl).symm)
      (refcellIntoInnerCore τ rcid)

private theorem refcellWithBorrowSig_noMut (τ τ_env τ_ret : LLBC.Ty) (rs_env : List LLBC.RegionVar)
    (name : String)
    (hnb_env : (toSymbolicTy τ_env).hasMutBorrows = Bool.false)
    (hnb_ret : (toSymbolicTy τ_ret).hasMutBorrows = Bool.false) :
    (refcellWithBorrowSigOf τ τ_env τ_ret rs_env name).toSymbolicStub.hasMutSignature = Bool.false := by
  simp [refcellWithBorrowSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
    LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows, hnb_env, hnb_ret]

private theorem refcellWithBorrowMutSig_noMut (τ τ_env τ_ret : LLBC.Ty) (rs_env : List LLBC.RegionVar)
    (name : String)
    (hnb_env : (toSymbolicTy τ_env).hasMutBorrows = Bool.false)
    (hnb_ret : (toSymbolicTy τ_ret).hasMutBorrows = Bool.false) :
    (refcellWithBorrowMutSigOf τ τ_env τ_ret rs_env name).toSymbolicStub.hasMutSignature = Bool.false := by
  simp [refcellWithBorrowMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
    LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows, hnb_env, hnb_ret]

def refcellWithBorrowCore (τ τ_env τ_ret : LLBC.Ty)
    (cbSem : LLBCSharp.FnSem SpecE) (rcid : Nat) (env : eraseTy (toSymbolicTy τ_env)) :
    ITree (BaseE ⊕ₑ SpecE) (eraseTy (toSymbolicTy τ_ret)) :=
  ITree.bind
    (SpecE.call "refcell" "borrow_enter" [.adt "RefCell" (.nat rcid)]
      (.optData (.pair .int (eraseTyData (toSymbolicTy τ)))) (some (1, .bot τ)))
    fun opt_z =>
      match opt_z with
      | none => ITree.panic
      | some (depth_i, z) =>
        ITree.bind (cbSem [toDataValD (eraseTyData (toSymbolicTy τ)) z,
            toDataVal (toSymbolicTy τ_env) env])
          fun (hv_ret, _) =>
            match LLBCSharp.ofDataVal (toSymbolicTy τ_ret) hv_ret with
            | none => ITree.ub
            | some r_ret =>
              ITree.bind
                (SpecE.call "refcell" "borrow_exit" [.adt "RefCell" (.nat rcid), .int depth_i]
                  (.data .unit) (some (1, .bot τ)))
                fun _ => .ret r_ret

def refcellWithBorrowFnOf (τ τ_env τ_ret : LLBC.Ty) (rs_env : List LLBC.RegionVar)
    (hnb_env : (toSymbolicTy τ_env).hasMutBorrows = Bool.false)
    (hnb_ret : (toSymbolicTy τ_ret).hasMutBorrows = Bool.false)
    (cbSem : LLBCSharp.FnSem SpecE) (name : String) :
    FnLean SpecE (refcellWithBorrowSigOf τ τ_env τ_ret rs_env name).toSymbolicStub :=
  fun args =>
    cast (congrArg (ITree (BaseE ⊕ₑ SpecE))
        (by rw [LLBCSharp.EraseReturn, refcellWithBorrowSig_noMut τ τ_env τ_ret rs_env name hnb_env hnb_ret]
            simp [refcellWithBorrowSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]))
      (refcellWithBorrowCore τ τ_env τ_ret cbSem args.1 args.2)

def refcellWithBorrowMutCore (τ τ_env τ_ret : LLBC.Ty)
    (cbSem : LLBCSharp.FnSem SpecE) (rcid : Nat) (env : eraseTy (toSymbolicTy τ_env)) :
    ITree (BaseE ⊕ₑ SpecE) (eraseTy (toSymbolicTy τ_ret)) :=
  ITree.bind
    (SpecE.call "refcell" "mut_enter" [.adt "RefCell" (.nat rcid)]
      (.optData (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)))
    fun opt_z =>
      match opt_z with
      | none => ITree.panic
      | some z =>
        ITree.bind (cbSem [toDataValD (eraseTyData (toSymbolicTy τ)) z,
            toDataVal (toSymbolicTy τ_env) env])
          fun (hv_ret, backClosures) =>
            match backClosures with
            | back0 :: _ =>
              ITree.bind (back0 []) fun loan_dvs =>
                match loan_dvs, LLBCSharp.ofDataVal (toSymbolicTy τ_ret) hv_ret with
                | [hv_new], some r_ret =>
                  ITree.bind
                    (SpecE.call "refcell" "mut_exit"
                      [.adt "RefCell" (.nat rcid), hv_new] (.data .unit) (some (1, .bot τ)))
                    fun _ => .ret r_ret
                | _, _ => ITree.ub
            | [] => ITree.ub

def refcellWithBorrowMutFnOf (τ τ_env τ_ret : LLBC.Ty) (rs_env : List LLBC.RegionVar)
    (hnb_env : (toSymbolicTy τ_env).hasMutBorrows = Bool.false)
    (hnb_ret : (toSymbolicTy τ_ret).hasMutBorrows = Bool.false)
    (cbSem : LLBCSharp.FnSem SpecE) (name : String) :
    FnLean SpecE (refcellWithBorrowMutSigOf τ τ_env τ_ret rs_env name).toSymbolicStub :=
  fun args =>
    cast (congrArg (ITree (BaseE ⊕ₑ SpecE))
        (by rw [LLBCSharp.EraseReturn, refcellWithBorrowMutSig_noMut τ τ_env τ_ret rs_env name hnb_env hnb_ret]
            simp [refcellWithBorrowMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]))
      (refcellWithBorrowMutCore τ τ_env τ_ret cbSem args.1 args.2)

/-! #### `ExternFun` Packagers -/

abbrev refcellNewExternOf (τ : LLBC.Ty) (name : String := "refcell_new") : ExternFun SpecE :=
  ExternFun.ofFnLean (refcellNewSigOf τ name) (refcellNewPLDeclOf τ name) (refcellNewFnOf τ name)

abbrev refcellIntoInnerExternOf (τ : LLBC.Ty) (name : String := "refcell_into_inner") :
    ExternFun SpecE :=
  ExternFun.ofFnLean (refcellIntoInnerSigOf τ name) (refcellIntoInnerPLDeclOf τ name)
    (refcellIntoInnerFnOf τ name)

abbrev refcellWithBorrowExternOf (τ τ_env τ_ret : LLBC.Ty) (rs_env : List LLBC.RegionVar)
    (hnb_env : (toSymbolicTy τ_env).hasMutBorrows = Bool.false)
    (hnb_ret : (toSymbolicTy τ_ret).hasMutBorrows = Bool.false)
    (cbSem : LLBCSharp.FnSem SpecE) (name cbName : String) : ExternFun SpecE :=
  ExternFun.ofFnLean
    (refcellWithBorrowSigOf τ τ_env τ_ret rs_env name)
    (refcellWithBorrowPLDeclOf τ_env τ_ret name cbName)
    (refcellWithBorrowFnOf τ τ_env τ_ret rs_env hnb_env hnb_ret cbSem name)

abbrev refcellWithBorrowMutExternOf (τ τ_env τ_ret : LLBC.Ty) (rs_env : List LLBC.RegionVar)
    (hnb_env : (toSymbolicTy τ_env).hasMutBorrows = Bool.false)
    (hnb_ret : (toSymbolicTy τ_ret).hasMutBorrows = Bool.false)
    (cbSem : LLBCSharp.FnSem SpecE) (name cbName : String) : ExternFun SpecE :=
  ExternFun.ofFnLean
    (refcellWithBorrowMutSigOf τ τ_env τ_ret rs_env name)
    (refcellWithBorrowMutPLDeclOf τ_env τ_ret name cbName)
    (refcellWithBorrowMutFnOf τ τ_env τ_ret rs_env hnb_env hnb_ret cbSem name)

/-! #### `HoareMagicSpec` for `domain := "refcell"` -/

def refcellMagicSpec {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [RefCellRcGpreS GF] (_γt : LLBC.ThreadId) (c : SpecCall) :
    Option (HoareMagicSpec GF SpecE c) :=
  match c with
  | ⟨"refcell", "new", [hv_x], some (_, .bot τ), .data (.adt "RefCell" .nat)⟩ =>
    some
      { Idx := LLBCSharp.DataVal
        Pre := fun hv => iprop(⌜hv = hv_x ∧ LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝)
        Post := fun hv res => iprop(∃ rcid : _root_.Iris.GName,
          ⌜res = rcid⌝ ∗ refCellModel rcid (1 : _root_.Iris.Qp).half (hv, 0)) }
  | ⟨"refcell", "into_inner", [.adt "RefCell" (.nat rcid)], some (_, .bot τ), .data dt⟩ =>
    some
      { Idx := LLBCSharp.DataVal
        Pre := fun hv => iprop(⌜dt = eraseTyData (toSymbolicTy τ) ∧
            LLBCSharp.DataValHasTy hv dt⌝ ∗ refCellModel rcid (1 : _root_.Iris.Qp).half (hv, 0))
        Post := fun hv res => iprop(⌜toDataValD dt res = hv⌝) }
  | ⟨"refcell", "borrow_enter", [.adt "RefCell" (.nat rcid)], some (_, .bot τ), .optData (.pair .int dt)⟩ =>
    some
      { Idx := Nat × LLBCSharp.DataVal
        Pre := fun ⟨depth, hv⟩ => iprop(⌜dt = eraseTyData (toSymbolicTy τ) ∧
            LLBCSharp.DataValHasTy hv dt⌝ ∗ refCellModel rcid (1 : _root_.Iris.Qp).half (hv, depth))
        Post := fun ⟨depth, hv⟩ res =>
          match res with
          | none => iprop(False)
          | some p => iprop(⌜p.1 = (depth : Int) ∧ toDataValD dt p.2 = hv⌝ ∗
              refCellModel rcid (1 : _root_.Iris.Qp).half (hv, depth + 1)) }
  | ⟨"refcell", "borrow_exit", [.adt "RefCell" (.nat rcid), .int depth_i], some (_, .bot _τ), .data .unit⟩ =>
    some
      { Idx := Nat × LLBCSharp.DataVal
        Pre := fun ⟨depth_after, hv⟩ => iprop(⌜(depth_after : Int) = depth_i⌝ ∗
          refCellModel rcid (1 : _root_.Iris.Qp).half (hv, depth_after + 1))
        Post := fun ⟨depth_after, hv⟩ _ =>
          refCellModel rcid (1 : _root_.Iris.Qp).half (hv, depth_after) }
  | ⟨"refcell", "mut_enter", [.adt "RefCell" (.nat rcid)], some (_, .bot τ), .optData dt⟩ =>
    some
      { Idx := LLBCSharp.DataVal
        Pre := fun hv => iprop(⌜dt = eraseTyData (toSymbolicTy τ) ∧
            LLBCSharp.DataValHasTy hv dt⌝ ∗ refCellModel rcid (1 : _root_.Iris.Qp).half (hv, 0))
        Post := fun hv res =>
          match res with
          | none => iprop(False)
          | some z => iprop(⌜toDataValD dt z = hv⌝) }
  | ⟨"refcell", "mut_exit", [.adt "RefCell" (.nat rcid), hv_new], some (_, .bot τ), .data .unit⟩ =>
    some
      { Idx := Unit
        Pre := fun _ => iprop(⌜LLBCSharp.DataValHasTy hv_new (eraseTyData (toSymbolicTy τ))⌝)
        Post := fun _ _ => iprop(refCellModel rcid (1 : _root_.Iris.Qp).half (hv_new, 0)) }
  | _ => none

def refcellMagicSpecs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefCellRcGpreS GF]
    (γt : LLBC.ThreadId) : MagicSpecs GF SpecE :=
  MagicSpecs.ofHoare (refcellMagicSpec γt)

def HasRefcellMagicSpecs {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [RefCellRcGpreS GF]
    (MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE) : Prop :=
  ∀ (γt : LLBC.ThreadId) (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF),
    c.domain = "refcell" →
    (MSpecs γt).run c M Ψ ⊢ |={M}=> (refcellMagicSpecs γt).run c M Ψ

theorem hasRefcellMagicSpecs_self {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefCellRcGpreS GF] :
    HasRefcellMagicSpecs (refcellMagicSpecs (hlc := hlc) (GF := GF)) := by
  intro _ _ _ _ _; exact fupd_intro

theorem hasRefcellMagicSpecs_ofDomains {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefCellRcGpreS GF]
    (specs : LLBC.ThreadId → String → MagicSpecs GF SpecE)
    (hrefcell : ∀ γt, specs γt "refcell" = refcellMagicSpecs γt) :
    HasRefcellMagicSpecs (fun γt => MagicSpecs.ofDomains (specs γt)) := by
  intro γt c M Ψ hdom
  rw [MagicSpecs.ofDomains_run, hdom, hrefcell γt]
  exact fupd_intro

def RefcellMagicSpecsIn {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [RefCellRcGpreS GF]
    (_γt : LLBC.ThreadId) (MSpec : MagicSpecs GF SpecE) : Prop :=
  ∀ (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF),
    c.domain = "refcell" →
    (refcellMagicSpecs _γt).run c M Ψ ⊢ MSpec.run c M Ψ

theorem refcellMagicSpecsIn_self {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefCellRcGpreS GF]
    (γt : LLBC.ThreadId) :
    RefcellMagicSpecsIn γt (refcellMagicSpecs (hlc := hlc) (GF := GF) γt) := by
  intro _ _ _ _; exact .rfl

theorem refcellMagicSpecsIn_ofDomains {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefCellRcGpreS GF]
    (γt : LLBC.ThreadId) (specs : String → MagicSpecs GF SpecE)
    (hrefcell : specs "refcell" = refcellMagicSpecs γt) :
    RefcellMagicSpecsIn γt (MagicSpecs.ofDomains specs) := by
  intro c M Ψ hdom
  rw [MagicSpecs.ofDomains_run, hdom, hrefcell]

theorem wpWith_refcell_new {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [RefCellRcGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hin : RefcellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (x : eraseTy (toSymbolicTy τ)) (Φ : Nat → IProp GF)
    (hval : LLBCSharp.DataValHasTy (toDataVal (toSymbolicTy τ) x) (eraseTyData (toSymbolicTy τ))) :
    (∀ (rcid : _root_.Iris.GName),
      refCellModel rcid (1 : _root_.Iris.Qp).half (toDataVal (toSymbolicTy τ) x, 0) ={M}=∗ Φ rcid) -∗
    wpWith MSpec M Φ_panic (refcellNewCore τ x) Φ := by
  iintro Hk
  dsimp only [refcellNewCore, SpecE.call]
  rw [wpWith_trigger_inr (E := SpecE)]
  iapply (hin _ M _ rfl)
  simp only [refcellMagicSpecs, MagicSpecs.ofHoare, refcellMagicSpec]
  imodintro
  iexists (toDataVal (toSymbolicTy τ) x)
  isplitl []
  · ipureintro; exact ⟨rfl, hval⟩
  · iintro %res ⟨%rcid, %hres, Hmod⟩
    subst hres
    iapply Hk $$ Hmod

theorem wpWith_refcell_into_inner {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [RefCellRcGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hin : RefcellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (rcid : Nat) (hv : LLBCSharp.DataVal)
    (hval : LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ)))
    (Φ : eraseTy (toSymbolicTy τ) → IProp GF) :
    refCellModel rcid (1 : _root_.Iris.Qp).half (hv, 0) -∗
    (∀ (x : eraseTy (toSymbolicTy τ)),
      ⌜toDataValD (eraseTyData (toSymbolicTy τ)) (eraseTyToData (toSymbolicTy τ) x) = hv⌝ ={M}=∗ Φ x) -∗
    wpWith MSpec M Φ_panic (refcellIntoInnerCore τ rcid) Φ := by
  iintro Hmod Hk
  dsimp only [refcellIntoInnerCore, SpecE.call]
  rw [wpWith_bind_eq, wpWith_trigger_inr (E := SpecE)]
  iapply (hin _ M _ rfl)
  simp only [refcellMagicSpecs, MagicSpecs.ofHoare, refcellMagicSpec]
  imodintro
  iexists hv
  isplitl [Hmod]
  · isplitl []; · ipureintro; exact ⟨trivial, hval⟩
    · iexact Hmod
  · iintro %z %hz
    rw [wpWith_ret]
    iapply Hk $$ %(dataToEraseTy (toSymbolicTy τ) z) []
    ipureintro
    rw [toDataValD_eraseTyToData, toDataVal_dataToEraseTy]
    exact hz

theorem wpWith_refcell_with_borrow {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [RefCellRcGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hin : RefcellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ τ_env τ_ret : LLBC.Ty) (cbSem : LLBCSharp.FnSem SpecE)
    (rcid : Nat) (depth : Nat) (hv : LLBCSharp.DataVal)
    (hval : LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ)))
    (env : eraseTy (toSymbolicTy τ_env))
    (Φ : eraseTy (toSymbolicTy τ_ret) → IProp GF) :
    refCellModel rcid (1 : _root_.Iris.Qp).half (hv, (depth : Int)) -∗
    (∀ (x : eraseTy (toSymbolicTy τ)),
      ⌜toDataValD (eraseTyData (toSymbolicTy τ)) (eraseTyToData (toSymbolicTy τ) x) = hv⌝ -∗
      refCellModel rcid (1 : _root_.Iris.Qp).half (hv, (depth + 1 : Int)) -∗
      wpWith MSpec M Φ_panic (cbSem [toDataVal (toSymbolicTy τ) x, toDataVal (toSymbolicTy τ_env) env])
        (fun (hv_ret, _) => iprop(∃ (r_ret : eraseTy (toSymbolicTy τ_ret)),
          ⌜LLBCSharp.ofDataVal (toSymbolicTy τ_ret) hv_ret = some r_ret⌝ ∗
          refCellModel rcid (1 : _root_.Iris.Qp).half (hv, (depth + 1 : Int)) ∗
          (refCellModel rcid (1 : _root_.Iris.Qp).half (hv, (depth : Int)) ={M}=∗ Φ r_ret)))) -∗
    wpWith MSpec M Φ_panic (refcellWithBorrowCore τ τ_env τ_ret cbSem rcid env) Φ := by
  iintro Hmod Hk
  dsimp only [refcellWithBorrowCore, SpecE.call]
  rw [wpWith_bind_eq, wpWith_trigger_inr (E := SpecE)]
  iapply (hin _ M _ rfl)
  simp only [refcellMagicSpecs, MagicSpecs.ofHoare, refcellMagicSpec]
  imodintro
  iexists (depth, hv)
  isplitl [Hmod]
  · isplitl []; · ipureintro; exact ⟨trivial, hval⟩
    · iexact Hmod
  · iintro %opt_z Hpost
    cases opt_z with
    | none =>
      iexfalso; iexact Hpost
    | some p =>
      rcases p with ⟨depth_i, z⟩
      dsimp only
      icases Hpost with ⟨⟨%hdep, %hz⟩, Hmod'⟩
      have harg_eq : toDataValD (eraseTyData (toSymbolicTy τ)) z =
          toDataVal (toSymbolicTy τ) (dataToEraseTy (toSymbolicTy τ) z) := by
        rw [toDataVal_dataToEraseTy]
      rw [harg_eq, wpWith_bind_eq]
      iapply (wpWith_wand (Φ₁ := fun (hv_ret, _) => iprop(∃ (r_ret : eraseTy (toSymbolicTy τ_ret)),
          ⌜LLBCSharp.ofDataVal (toSymbolicTy τ_ret) hv_ret = some r_ret⌝ ∗
          refCellModel rcid (1 : _root_.Iris.Qp).half (hv, (depth + 1 : Int)) ∗
          (refCellModel rcid (1 : _root_.Iris.Qp).half (hv, (depth : Int)) ={M}=∗ Φ r_ret))))
      · iintro %res_cb
        rcases res_cb with ⟨hv_ret, _backs⟩
        dsimp only
        iintro ⟨%r_ret, %hof, Hmod_back, HΦ⟩
        rw [hof, wpWith_bind_eq, wpWith_trigger_inr (E := SpecE)]
        iapply (hin _ M _ rfl)
        simp only [refcellMagicSpecs, MagicSpecs.ofHoare, refcellMagicSpec]
        imodintro
        iexists (depth, hv)
        isplitl [Hmod_back]
        · isplitl []; · ipureintro; exact hdep.symm
          · iexact Hmod_back
        iintro %_ Hmod_final
        rw [wpWith_ret]
        iapply HΦ $$ Hmod_final
      · iapply Hk $$ %(dataToEraseTy (toSymbolicTy τ) z) [] Hmod'
        ipureintro
        rw [toDataValD_eraseTyToData, toDataVal_dataToEraseTy]
        exact hz

theorem wpWith_refcell_with_borrow_mut {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [RefCellRcGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hin : RefcellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ τ_env τ_ret : LLBC.Ty) (cbSem : LLBCSharp.FnSem SpecE)
    (rcid : Nat) (hv : LLBCSharp.DataVal)
    (hval : LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ)))
    (env : eraseTy (toSymbolicTy τ_env))
    (Φ : eraseTy (toSymbolicTy τ_ret) → IProp GF) :
    refCellModel rcid (1 : _root_.Iris.Qp).half (hv, 0) -∗
    (∀ (x : eraseTy (toSymbolicTy τ)),
      ⌜toDataValD (eraseTyData (toSymbolicTy τ)) (eraseTyToData (toSymbolicTy τ) x) = hv⌝ -∗
      wpWith MSpec M Φ_panic (cbSem [toDataVal (toSymbolicTy τ) x, toDataVal (toSymbolicTy τ_env) env])
        (fun (hv_ret, backClosures) => iprop(∃ (r_ret : eraseTy (toSymbolicTy τ_ret))
          (back0 : LLBCSharp.BackClosure SpecE) (backs : List (LLBCSharp.BackClosure SpecE)),
          ⌜backClosures = back0 :: backs ∧ LLBCSharp.ofDataVal (toSymbolicTy τ_ret) hv_ret = some r_ret⌝ ∗
          wpWith MSpec M Φ_panic (back0 []) (fun loan_dvs => iprop(∃ hv_new : LLBCSharp.DataVal,
            ⌜loan_dvs = [hv_new] ∧ LLBCSharp.DataValHasTy hv_new (eraseTyData (toSymbolicTy τ))⌝ ∗
            (refCellModel rcid (1 : _root_.Iris.Qp).half (hv_new, 0) ={M}=∗ Φ r_ret)))))) -∗
    wpWith MSpec M Φ_panic (refcellWithBorrowMutCore τ τ_env τ_ret cbSem rcid env) Φ := by
  iintro Hmod Hk
  dsimp only [refcellWithBorrowMutCore, SpecE.call]
  rw [wpWith_bind_eq, wpWith_trigger_inr (E := SpecE)]
  iapply (hin _ M _ rfl)
  simp only [refcellMagicSpecs, MagicSpecs.ofHoare, refcellMagicSpec]
  imodintro
  iexists hv
  isplitl [Hmod]
  · isplitl []; · ipureintro; exact ⟨trivial, hval⟩
    · iexact Hmod
  · iintro %opt_z Hpost
    cases opt_z with
    | none =>
      iexfalso; iexact Hpost
    | some z =>
      dsimp only
      icases Hpost with %hz
      have harg_eq : toDataValD (eraseTyData (toSymbolicTy τ)) z =
          toDataVal (toSymbolicTy τ) (dataToEraseTy (toSymbolicTy τ) z) := by
        rw [toDataVal_dataToEraseTy]
      rw [harg_eq, wpWith_bind_eq]
      iapply (wpWith_wand (Φ₁ := fun (hv_ret, backClosures) => iprop(∃ (r_ret : eraseTy (toSymbolicTy τ_ret))
          (back0 : LLBCSharp.BackClosure SpecE) (backs : List (LLBCSharp.BackClosure SpecE)),
          ⌜backClosures = back0 :: backs ∧ LLBCSharp.ofDataVal (toSymbolicTy τ_ret) hv_ret = some r_ret⌝ ∗
          wpWith MSpec M Φ_panic (back0 []) (fun loan_dvs => iprop(∃ hv_new : LLBCSharp.DataVal,
            ⌜loan_dvs = [hv_new] ∧ LLBCSharp.DataValHasTy hv_new (eraseTyData (toSymbolicTy τ))⌝ ∗
            (refCellModel rcid (1 : _root_.Iris.Qp).half (hv_new, 0) ={M}=∗ Φ r_ret))))))
      · iintro %res_cb
        rcases res_cb with ⟨hv_ret, backClosures⟩
        dsimp only
        iintro ⟨%r_ret, %back0, %backs, ⟨%hb_eq, %hof⟩, Hback⟩
        subst hb_eq
        rw [wpWith_bind_eq]
        iapply (wpWith_wand (Φ₁ := fun loan_dvs => iprop(∃ hv_new : LLBCSharp.DataVal,
            ⌜loan_dvs = [hv_new] ∧ LLBCSharp.DataValHasTy hv_new (eraseTyData (toSymbolicTy τ))⌝ ∗
            (refCellModel rcid (1 : _root_.Iris.Qp).half (hv_new, 0) ={M}=∗ Φ r_ret))))
        · iintro %loan_dvs
          iintro ⟨%hv_new, ⟨%hl_eq, %hval_new⟩, HΦ⟩
          subst hl_eq
          rw [hof, wpWith_bind_eq, wpWith_trigger_inr (E := SpecE)]
          iapply (hin _ M _ rfl)
          simp only [refcellMagicSpecs, MagicSpecs.ofHoare, refcellMagicSpec]
          imodintro
          iexists ()
          isplitl []; · ipureintro; exact hval_new
          · iintro %_ Hmod_new
            rw [wpWith_ret]
            iapply HΦ $$ Hmod_new
        · iexact Hback
      · iapply Hk $$ %(dataToEraseTy (toSymbolicTy τ) z) []
        ipureintro
        rw [toDataValD_eraseTyToData, toDataVal_dataToEraseTy]
        exact hz

end RefCellSignaturesAndSpecs

/-! ## Section 4: Part A — `WellFormed` and Parametric `ExternFnBodySound` for `RefCell<T>` -/

section RefCellSoundness

theorem refcellNew_wellFormed (τ : LLBC.Ty) (name : String := "refcell_new") :
    (refcellNewExternOf τ name).WellFormed := by
  refine ⟨⟨rfl, rfl, ?_, ?_⟩, ?_⟩
  · simp [refcellNewExternOf, ExternFun.ofFnLean, refcellNewPLDeclOf, refcellNewSigOf,
      LLBC.Ty.sizeof, refCellSpec_sizeof]
  · dsimp only [refcellNewExternOf, ExternFun.ofFnLean, refcellNewPLDeclOf]; decide
  · dsimp only [refcellNewExternOf, ExternFun.ofFnLean, refcellNewSigOf]; decide

theorem refcellIntoInner_wellFormed (τ : LLBC.Ty) (name : String := "refcell_into_inner") :
    (refcellIntoInnerExternOf τ name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩
  · dsimp only [refcellIntoInnerExternOf, ExternFun.ofFnLean, refcellIntoInnerPLDeclOf]; decide
  · dsimp only [refcellIntoInnerExternOf, ExternFun.ofFnLean, refcellIntoInnerSigOf]; decide

theorem refcellWithBorrow_wellFormed (τ τ_env τ_ret : LLBC.Ty) (rs_env : List LLBC.RegionVar)
    (hnb_env : (toSymbolicTy τ_env).hasMutBorrows = Bool.false)
    (hnb_ret : (toSymbolicTy τ_ret).hasMutBorrows = Bool.false)
    (cbSem : LLBCSharp.FnSem SpecE) (name cbName : String)
    (hrs : (0 :: rs_env).Nodup) :
    (refcellWithBorrowExternOf τ τ_env τ_ret rs_env hnb_env hnb_ret cbSem name cbName).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩
  · dsimp only [refcellWithBorrowExternOf, ExternFun.ofFnLean, refcellWithBorrowPLDeclOf]; decide
  · exact hrs

theorem refcellWithBorrowMut_wellFormed (τ τ_env τ_ret : LLBC.Ty) (rs_env : List LLBC.RegionVar)
    (hnb_env : (toSymbolicTy τ_env).hasMutBorrows = Bool.false)
    (hnb_ret : (toSymbolicTy τ_ret).hasMutBorrows = Bool.false)
    (cbSem : LLBCSharp.FnSem SpecE) (name cbName : String)
    (hrs : (0 :: rs_env).Nodup) :
    (refcellWithBorrowMutExternOf τ τ_env τ_ret rs_env hnb_env hnb_ret cbSem name cbName).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩
  · dsimp only [refcellWithBorrowMutExternOf, ExternFun.ofFnLean, refcellWithBorrowMutPLDeclOf]; decide
  · exact hrs

private theorem hasRefcellMagicSpecs_of_gs_eq {hlc : HasLC} {GF : BundledGFunctors}
    {inst1 inst2 : LLBC.Iris.LLBCGS hlc GF} [_root_.Iris.InvGS_gen hlc GF] [RefCellRcGpreS GF]
    {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (h1 : inst1 = inst2)
    (hm : @HasRefcellMagicSpecs hlc GF inst1 _ _ MSpecs) :
    @HasRefcellMagicSpecs hlc GF inst2 _ _ MSpecs := by
  subst h1; exact hm

private theorem wpWith_refcell_cast {hlc : HasLC} {GF : BundledGFunctors} [_root_.Iris.InvGS_gen hlc GF]
    {E : Effect.{0}} {MSpecs : MagicSpecs GF E} {M : CoPset} {Φ_panic : IProp GF}
    {A B : Type} (h : A = B) (hTree : ITree (BaseE ⊕ₑ E) A = ITree (BaseE ⊕ₑ E) B)
    (t : ITree (BaseE ⊕ₑ E) A) (Φ : B → IProp GF) :
    wpWith MSpecs M Φ_panic (cast hTree t) Φ =
      wpWith MSpecs M Φ_panic t (fun a => Φ (cast h a)) := by
  subst h; rfl

private theorem wpWith_refcell_unpack {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefCellRcGpreS GF]
    {γt : LLBC.ThreadId} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hm : HasRefcellMagicSpecs MSpecs)
    (c : SpecCall) (hdom : c.domain = "refcell")
    {E : CoPset} {Φ_panic : IProp GF} (Ψ : c.ret.TypeOf → IProp GF)
    (s : HoareMagicSpec GF SpecE c)
    (hs : refcellMagicSpec (hlc := hlc) (GF := GF) γt c = some s) :
    wpWith (MSpecs γt) E Φ_panic (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE) c) Ψ ⊢
      |={E}=> ∃ idx : s.Idx, s.Pre idx ∗
        (∀ res : c.ret.TypeOf, s.Post idx res ={E}=∗ Ψ res) := by
  rw [wpWith_trigger_inr (E := SpecE)]
  iintro Hwp
  imod (hm γt c E Ψ hdom) $$ Hwp with Hrc
  have hrun : (refcellMagicSpecs (hlc := hlc) (GF := GF) γt).run c E Ψ =
      iprop(|={E}=> ∃ idx : s.Idx, s.Pre idx ∗ (∀ res : c.ret.TypeOf, s.Post idx res ={E}=∗ Ψ res)) := by
    dsimp only [refcellMagicSpecs, MagicSpecs.ofHoare]
    rw [hs]
  irevert Hrc; rw [hrun]; iintro Hres; iexact Hres

private theorem tyMatchesLLBC_of_hasBorrows_false_rc {σ : LLBCSharp.Ty}
    (hnb : σ.hasBorrows = Bool.false) {v : LLBC.Val} {dv : DataVal}
    (h : TyMatchesLLBC σ v dv) : OwnPlainValTy σ v dv := by
  cases h with
  | plain _ hp => exact hp
  | pair h₀ h₁ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    exact .pair (tyMatchesLLBC_of_hasBorrows_false_rc hnb.1 h₀)
      (tyMatchesLLBC_of_hasBorrows_false_rc hnb.2 h₁)
  | «mut» _ _ => simp [LLBCSharp.Ty.hasBorrows] at hnb
  | shr _ => simp [LLBCSharp.Ty.hasBorrows] at hnb

private theorem wrapReturnData_eq_of_noMut (fd : LLBCSharp.FunDecl)
    (hnomut : fd.hasMutSignature = Bool.false)
    {A : Type} (hret : A = LLBCSharp.EraseReturn SpecE fd) (x : A)
    {y : eraseTy fd.retTy}
    (hy : cast (by rw [LLBCSharp.EraseReturn, hnomut] at hret; exact hret) x = y) :
    LLBCSharp.wrapReturnData fd (cast hret x) = (toDataVal fd.retTy y, []) := by
  subst hy
  dsimp only [LLBCSharp.wrapReturnData]
  split
  · next h => simp [hnomut] at h
  · simp [cast_cast]

/-! #### 1. `refcell_new` Soundness -/

open PL.Iris in
private theorem wp_refcell_new_pl_body {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PLGS hlc GF]
    {calleeEnv : VarEnv} {b_x retBlock : PL.BlockId}
    {sz : Nat} {vs_x : PL.PLVal} {Φ : RtVal → IProp GF}
    (hsz_pos : 1 ≤ sz) (hlen : vs_x.length = sz)
    (hx : calleeEnv "x" = some b_x) (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz (1 + sz)) -∗
      (⟨retBlock, 0⟩ ↦slice (List.replicate (1 + sz) .bot)) -∗
      ownBlocks [(b_x, vs_x)] -∗
      ▷ Φ (.val ([.lit (.int 0)] ++ vs_x)) -∗
      WP (Expr.callWrap [b_x] retBlock (1 + sz)
          (toRuntimeStmt calleeEnv
            (.seq (.assign (.proj (.var "ret") 0) (.op (.lit (.int 0))))
              (.seq (.assign (.proj (.var "ret") 1) (.op (.copy (.var "x") sz))) .ret))))
        @ st ; E {{ Φ }} := by
  have hne_x : vs_x ≠ [] := by intro h; subst h; simp at hlen; omega
  have hne_bot_v : List.replicate sz PL.Cell.bot ≠ [] := by
    intro h; have : (List.replicate sz PL.Cell.bot).length = 0 := by rw [h]; rfl
    simp at this; omega
  have hlen_bot_v : vs_x.length = (List.replicate sz PL.Cell.bot).length := by simp [hlen]
  have hrep_eq : List.replicate (1 + sz) PL.Cell.bot = [.bot] ++ List.replicate sz .bot := by
    rw [Nat.add_comm]; simp [List.replicate_succ]
  unfold ownBlocks
  iintro Hret_sz Hret_sl ⟨Hbx_sz, Hbx_sl, _⟩ HΦ
  rw [hrep_eq]
  icases (pointsToSlice_append ⟨retBlock, 0⟩ (.own 1) [.bot] (List.replicate sz .bot)).mp
    $$ Hret_sl with ⟨Hret0, Hret1⟩
  dsimp only [toRuntimeStmt, toRuntimeRval, toRuntimeOperand, toRuntimePlace]
  rw [hx, hret]
  dsimp only
  have hbind₁ :
      Expr.callWrap [b_x] retBlock (1 + sz)
        (.seq (.store (.proj (.val (.val [.ptr ⟨retBlock, 0⟩])) 0) (.val (.val [.lit (.int 0)])))
          (.seq (.store (.proj (.val (.val [.ptr ⟨retBlock, 0⟩])) 1)
            (.load (.val (.val [.ptr ⟨b_x, 0⟩])) sz)) (.val (.eff .ret)))) =
      (EctxItem.callWrap [b_x] retBlock (1 + sz)).fillItem
        (.seq (.store (.proj (.val (.val [.ptr ⟨retBlock, 0⟩])) 0) (.val (.val [.lit (.int 0)])))
          (.seq (.store (.proj (.val (.val [.ptr ⟨retBlock, 0⟩])) 1)
            (.load (.val (.val [.ptr ⟨b_x, 0⟩])) sz)) (.val (.eff .ret)))) := rfl
  rw [hbind₁]
  iapply (wp_bind_fillItem (.callWrap [b_x] retBlock (1 + sz)))
  iapply _root_.Iris.twp.to_wp
  iapply twp_seq
  have hbind₂ :
      Expr.store (.proj (.val (.val [.ptr ⟨retBlock, 0⟩])) 0) (.val (.val [.lit (.int 0)])) =
      (EctxItem.storeL [.lit (.int 0)]).fillItem
        (.proj (.val (.val [.ptr ⟨retBlock, 0⟩])) 0) := rfl
  rw [hbind₂]
  iapply (twp_bind_fillItem (.storeL [.lit (.int 0)]))
  iapply twp_proj
  dsimp only [EctxItem.fillItem]
  have hsh0 : (⟨retBlock, 0⟩ : PL.Addr).shift 0 = ⟨retBlock, 0⟩ := rfl
  rw [hsh0]
  iapply (twp_store (by nofun) (by rfl)) $$ Hret0
  iintro Hret0'
  dsimp only
  iapply twp_seq
  have hbind₃ :
      Expr.store (.proj (.val (.val [.ptr ⟨retBlock, 0⟩])) 1)
        (.load (.val (.val [.ptr ⟨b_x, 0⟩])) sz) =
      (EctxItem.storeR (.proj (.val (.val [.ptr ⟨retBlock, 0⟩])) 1)).fillItem
        (.load (.val (.val [.ptr ⟨b_x, 0⟩])) sz) := rfl
  rw [hbind₃]
  iapply (twp_bind_fillItem (.storeR (.proj (.val (.val [.ptr ⟨retBlock, 0⟩])) 1)))
  iapply (twp_load hlen hne_x) $$ Hbx_sl
  iintro Hbx_sl'
  dsimp only [EctxItem.fillItem]
  have hbind₄ :
      Expr.store (.proj (.val (.val [.ptr ⟨retBlock, 0⟩])) 1) (.val (.val vs_x)) =
      (EctxItem.storeL vs_x).fillItem (.proj (.val (.val [.ptr ⟨retBlock, 0⟩])) 1) := rfl
  rw [hbind₄]
  iapply (twp_bind_fillItem (.storeL vs_x))
  iapply twp_proj
  dsimp only [EctxItem.fillItem]
  iapply (twp_store hne_bot_v hlen_bot_v) $$ Hret1
  iintro Hret1'
  iapply twp_val
  ihave Hret_sl' : (⟨retBlock, 0⟩ ↦slice ([.lit (.int 0)] ++ vs_x)) $$ [Hret0' Hret1']
  · rw [(pointsToSlice_append ⟨retBlock, 0⟩ (.own 1) [.lit (.int 0)] vs_x).to_eq]
    iframe Hret0' Hret1'
  have hlen_ret : ([PL.Cell.lit (.int 0)] ++ vs_x).length = 1 + sz := by simp [hlen]; omega
  iapply (wp_callWrap_ret [(b_x, vs_x)] (localBlocks := [b_x]) (retSz := 1 + sz)
    (v_ret := [.lit (.int 0)] ++ vs_x) rfl hlen_ret) $$ [Hbx_sz Hbx_sl'] Hret_sz Hret_sl' HΦ
  dsimp only [ownBlocks]
  iframe Hbx_sz Hbx_sl'

theorem refcellNew_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [RefCellRcGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    {name : String} (hfind_sem : lp.fnEnv name = some (refcellNewExternOf τ name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasRefCellAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)) →
    HasRefcellMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (refcellNewExternOf τ name) := by
  intro instGS hrc_adt hm
  letI := instGS
  refine externFnBodySound_of_fnLean (ef := refcellNewExternOf τ name)
    (fLean := refcellNewFnOf τ name) hfind_sem rfl ?_
  intro instGS' γt E _ i hi_fn hi_fd args hl_llbc hl_hvs hargs_eq htm hshr
  letI := instGS'
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  have hm' : @HasRefcellMagicSpecs hlc GF instGS' (PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)) _ MSpecs :=
    hasRefcellMagicSpecs_of_gs_eq (rfl : instGS = instGS') hm
  dsimp only [refcellNewExternOf, ExternFun.ofFnLean,
    refcellNewSigOf, LLBC.FunSig.toSymbolicStub, EraseTuple, List.map, toSymbolicTy] at args hl_llbc hargs_eq htm hshr
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls; simpa [hi_fd, refcellNewSigOf] using h
  obtain ⟨vs_in, hvs_in⟩ : ∃ vs_in, i.arg_pls = [vs_in] := by
    rcases hx : i.arg_pls with _ | ⟨v, _ | _⟩
    · rw [hx] at hlen_pls; cases hlen_pls
    · exact ⟨v, rfl⟩
    · rw [hx] at hlen_pls; cases hlen_pls
  have hlen_llbc : i.arg_llbcs.length = 1 := by simpa [refcellNewSigOf] using hl_llbc
  obtain ⟨v_arg_llbc, hv_arg_llbc⟩ : ∃ v, i.arg_llbcs = [v] := by
    rcases hx : i.arg_llbcs with _ | ⟨v, _ | _⟩
    · rw [hx] at hlen_llbc; cases hlen_llbc
    · exact ⟨v, rfl⟩
    · rw [hx] at hlen_llbc; cases hlen_llbc
  rw [hv_arg_llbc, hargs_eq] at htm hshr
  dsimp only [toDataTuple, toDataVal, List.map, List.zip_cons_cons,
    List.zip_nil_left, List.flatMap_cons, List.flatMap_nil, List.append_nil] at htm hshr
  cases htm with
  | cons htm₀ _ =>
    dsimp only at htm₀ hshr
    have hplain_in := tyMatchesLLBC_of_hasBorrows_false_rc hnb htm₀
    have hplain_llbc : LLBC.OwnPlainValTyLLBC τ v_arg_llbc (toDataVal (toSymbolicTy τ) args) := by
      simpa [toLLBCTy_toSymbolicTy] using (OwnPlainValTy.to_llbc.mp hplain_in)
    have hshr_nil : i.shrArgs = [] := by
      rcases hx : i.shrArgs with _ | ⟨_, _⟩
      · rfl
      · rw [hx] at hshr
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
          llbcShrLeaves_plain_nil hnb hplain_in] at hshr
        cases hshr
    rw [hvs_in, hv_arg_llbc, hshr_nil]
    dsimp only [refcellNewExternOf, refcellNewPLDeclOf, ExternFun.ofFnLean]
    iintro #Hprog #Hall Hargs Htoks Hwp %calleeEnv %paramBlocks %localBlocks' %retBlock
      %hframe Hret_sz Hret_sl Hblocks
    rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
    obtain ⟨b_x, rfl⟩ : ∃ b_x, paramBlocks = [b_x] := by
      rcases hx : paramBlocks with _ | ⟨b, _ | _⟩
      · rw [hx] at hlen_pb; cases hlen_pb
      · exact ⟨b, rfl⟩
      · rw [hx] at hlen_pb; cases hlen_pb
    have hlb_nil : localBlocks' = [] := List.eq_nil_of_length_eq_zero hlen_lb
    subst hlb_nil
    have hx_env : calleeEnv "x" = some b_x := by simpa [PL.lookupVarBlock] using henv "x"
    have hret_env : calleeEnv "ret" = some retBlock := by simpa [PL.lookupVarBlock] using henv "ret"
    have hzip_args : [vs_in].zip [v_arg_llbc] = [(vs_in, v_arg_llbc)] := rfl
    irevert Hargs; rw [hzip_args]; iintro Hargs
    icases BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨_, Hown_x⟩, _⟩
    have hconcr_len :
        LLBC.Iris.ownVal (GF := GF) γt v_arg_llbc vs_in ⊢
          ⌜vs_in.length = τ.sizeof⌝ ∗ LLBC.Iris.ownVal (GF := GF) γt v_arg_llbc vs_in := by
      iintro H
      unfold LLBC.Iris.ownVal
      icases H with ⟨Hconcr, Hno⟩
      icases LLBC.Iris.HasValConcretizes.length_eq $$ Hconcr with %hlen
      have hvsz : v_arg_llbc.sizeof = τ.sizeof := by
        have hlen_p := hplain_in.sizeof_eq
        rwa [toSymbolicTy_sizeof_eq] at hlen_p
      isplitl []
      · ipureintro; rw [hlen, hvsz]
      · iframe Hconcr Hno
    icases hconcr_len $$ Hown_x with ⟨%hlen_vs, Hown_x⟩
    have hblocks_eq : ([b_x].zip [vs_in] ++
        [].zip (List.map (fun p : PL.Var × Nat => List.replicate p.snd PL.Cell.bot) [])) =
        [(b_x, vs_in)] := rfl
    irevert Hblocks; rw [hblocks_eq, List.append_nil]; iintro Hblocks
    iapply LLBC.Iris.fupd_lwp
    imod (LLBC.Iris.pcell_alloc (GF := GF) ([.lit (.int 0)])) with ⟨%cid_f, Haf, Hff, Hpkf⟩
    imod (LLBC.Iris.pcell_alloc (GF := GF) vs_in) with ⟨%cid_v, Hav, Hfv, Hpkv⟩
    let hv_x : DataVal := toDataVal (toSymbolicTy τ) (args : eraseTy (toSymbolicTy τ))
    imod (refCellModel_alloc (hv_x, 0)) with ⟨%rcid, Hmauth, Hmfrag⟩
    imod (_root_.Iris.ghost_map_alloc_empty (GF := GF) (K := _root_.Iris.GName) (V := _root_.Iris.Qp × LLBC.Val) (H := NatMapF))
      with ⟨%γ_rd, Hrd⟩
    imod (refCellPark_alloc (GF := GF)) with ⟨%γ_pk, Hpk⟩
    irevert Hwp
    dsimp only [refcellNewFnOf]
    have h_ret : Nat = LLBCSharp.EraseReturn (E := SpecE) (refcellNewSigOf τ name).toSymbolicStub := by
      simp [LLBCSharp.EraseReturn, refcellNewSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        refCellSpec, eraseTy, LLBC.AdtSpec.model, LLBC.ModelTy.LeanTy]
    erw [wpWith_refcell_cast h_ret]
    dsimp only [refcellNewCore, SpecE.call]
    iintro Hwp
    imod (wpWith_refcell_unpack hm'
        { domain := "refcell", op := "new", args := [hv_x],
          extra := some (1, .bot τ), ret := .data (.adt "RefCell" .nat) } rfl _
        { Idx := DataVal,
          Pre := fun hv => iprop(⌜hv = hv_x ∧ DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝),
          Post := fun hv res => iprop(∃ rcid : _root_.Iris.GName, ⌜res = rcid⌝ ∗ refCellModel rcid (1 : _root_.Iris.Qp).half (hv, 0)) }
        rfl) $$ Hwp with
      ⟨%hv_spec, ⟨%hhv_eq, _⟩, Hpost⟩
    subst hhv_eq
    ispecialize Hpost $$ %rcid [Hmfrag]
    · iexists rcid; isplitl []; · ipureintro; rfl
      · iexact Hmfrag
    imod Hpost with HΨ
    imodintro
    have hown_T :
        LLBC.Iris.ownVal (GF := GF) γt v_arg_llbc vs_in ⊢
          (LLBC.Iris.evalTySem lp.adtEnv τ).own γt v_arg_llbc vs_in :=
      (LLBC.Iris.evalTySem_own_iff_ownVal hplain_llbc).mpr
    icases hown_T $$ Hown_x with HI_x
    iapply LLBC.Iris.lwp_of_wp
    iapply (wp_refcell_new_pl_body (st := st) (E := E) (sz := τ.sizeof) (vs_x := vs_in)
      τ.sizeof_pos hlen_vs hx_env hret_env) $$ Hret_sz Hret_sl Hblocks
    iintro !>
    unfold funSpecPost
    rw [hi_fd, hv_arg_llbc, hshr_nil]
    simp only [refcellNewExternOf, ExternFun.ofFnLean,
      refcellNewSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
      toSymbolicTy, LLBCSharp.Ty.hasMutBorrows, List.any, List.map, Bool.or_false,
      hasMutBorrows_eq_false_of_hasBorrows_false hnb, Bool.false_eq_true, ↓reduceIte]
    have hlen_sym : ([PL.Cell.lit (.int 0)] ++ vs_in).length = (refCellSpec τ).sizeof := by
      rw [refCellSpec_sizeof, List.length_append, hlen_vs]; rfl
    let aux_rc : LLBC.ModelVal :=
      .prod (.nat cid_f) (.prod (.nat cid_v) (.prod (.nat γ_rd) (.nat γ_pk)))
    have hplain_ret : OwnPlainValTy (.adt (refCellSpec τ))
        (.adt (refCellSpec τ) (.nat rcid) aux_rc ([.lit (.int 0)] ++ vs_in))
        (.adt "RefCell" (.nat rcid)) := by
      exact OwnPlainValTy.adt (s := refCellSpec τ) (mv := .nat rcid) (ownAux := aux_rc)
        (vs := [.lit (.int 0)] ++ vs_in) (by constructor) hlen_sym
    have hsz_sym : (LLBC.Val.adt (refCellSpec τ) (.nat rcid) aux_rc ([.lit (.int 0)] ++ vs_in)).sizeof =
        (toSymbolicTy (.adt (refCellSpec τ))).sizeof := by
      simp [LLBC.Val.sizeof, LLBCSharp.Ty.sizeof, toSymbolicTy, refCellSpec_sizeof]
    iexists (.adt (refCellSpec τ) (.nat rcid) aux_rc ([.lit (.int 0)] ++ vs_in)),
      (.adt "RefCell" (.nat rcid)), [], []
    isplitl []
    · ipureintro
      dsimp only [llbcShrLeaves]
      refine ⟨hlen_sym, rfl, rfl, hsz_sym, .plain rfl hplain_ret, rfl, .nil⟩
    isplitl [Haf Hpkf Hff Hav Hpkv Hfv HI_x Hmauth Hrd Hpk]
    · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
      isplitl []; · ipureintro; exact ⟨rfl, hlen_sym⟩
      · isplitl []; · ipureintro; exact hlen_sym
        rw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl, hrc_adt τ]
        dsimp only [refCellSemAdtEntry]
        unfold refCellAdtOwn cellInnerPerm
        iexists rcid, γ_rd, γ_pk, cid_f, cid_v, v_arg_llbc, hv_x, [.lit (.int 0)], vs_in
        isplitl []
        · ipureintro
          refine ⟨rfl, rfl, rfl, rfl, hlen_vs, hplain_llbc, fun hsend => ?_⟩
          exact @LLBC.Iris.evalTySem_send hlc GF instGS' τ hsend
        iframe Haf Hpkf Hff Hav Hpkv Hmauth Hrd Hpk
        iexists vs_in; iframe Hfv HI_x
    isplitl []; · dsimp only [List.map, rawShrTokBag]; ipureintro; trivial
    isplitl [HΨ]
    · imodintro
      dsimp only [refcellNewSigOf, LLBC.FunSig.toSymbolicStub, List.map] at h_ret
      have hwrap := wrapReturnData_eq_of_noMut
        { name := name, params := [("x", toSymbolicTy τ)], locals := [],
          retVar := "_extern_ret", retTy := toSymbolicTy (.adt (refCellSpec τ)),
          body := LLBCSharp.Stmt.panic }
        (by simp [LLBCSharp.FunDecl.hasMutSignature, toSymbolicTy,
          LLBCSharp.Ty.hasMutBorrows, hasMutBorrows_eq_false_of_hasBorrows_false hnb])
        h_ret rcid (y := rcid) rfl
      have hdt_rc : toDataVal (toSymbolicTy (.adt (refCellSpec τ))) rcid = .adt "RefCell" (.nat rcid) := rfl
      rw [hdt_rc] at hwrap
      irevert HΨ
      erw [hwrap]
      iintro $
    rw [List.zip_nil_left]
    iapply BigSepL.bigSepL_nil.mpr; ipureintro; trivial

/-! #### 2. `refcell_into_inner` Soundness -/

open PL.Iris in
private theorem wp_refcell_into_inner_pl_body {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PLGS hlc GF]
    {calleeEnv : VarEnv} {b_r retBlock : PL.BlockId}
    {sz : Nat} {vs_v : PL.PLVal} {Φ : RtVal → IProp GF}
    (hsz_pos : 1 ≤ sz) (hlen : vs_v.length = sz)
    (hr : calleeEnv "r" = some b_r) (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz sz) -∗
      (⟨retBlock, 0⟩ ↦slice (List.replicate sz .bot)) -∗
      ownBlocks [(b_r, [.lit (.int 0)] ++ vs_v)] -∗
      ▷ Φ (.val vs_v) -∗
      WP (Expr.callWrap [b_r] retBlock sz
          (toRuntimeStmt calleeEnv
            (.seq (.assign (.var "ret") (.op (.copy (.proj (.var "r") 1) sz))) .ret)))
        @ st ; E {{ Φ }} := by
  have hne_v : vs_v ≠ [] := by intro h; subst h; simp at hlen; omega
  have hne_bot : List.replicate sz PL.Cell.bot ≠ [] := by
    intro h; have : (List.replicate sz PL.Cell.bot).length = 0 := by rw [h]; rfl
    simp at this; omega
  have hlen_bot : vs_v.length = (List.replicate sz PL.Cell.bot).length := by simp [hlen]
  unfold ownBlocks
  iintro Hret_sz Hret_sl ⟨Hbr_sz, Hbr_sl, _⟩ HΦ
  icases (pointsToSlice_append ⟨b_r, 0⟩ (.own 1) [.lit (.int 0)] vs_v).mp
    $$ Hbr_sl with ⟨Hbr0, Hbr1⟩
  dsimp only [toRuntimeStmt, toRuntimeRval, toRuntimeOperand, toRuntimePlace]
  rw [hr, hret]
  have hbind₁ :
      Expr.callWrap [b_r] retBlock sz
        (.seq (.store (.val (.val [.ptr ⟨retBlock, 0⟩]))
          (.load (.proj (.val (.val [.ptr ⟨b_r, 0⟩])) 1) sz)) (.val (.eff .ret))) =
      (EctxItem.callWrap [b_r] retBlock sz).fillItem
        (.seq (.store (.val (.val [.ptr ⟨retBlock, 0⟩]))
          (.load (.proj (.val (.val [.ptr ⟨b_r, 0⟩])) 1) sz)) (.val (.eff .ret))) := rfl
  rw [hbind₁]
  iapply (wp_bind_fillItem (.callWrap [b_r] retBlock sz))
  iapply _root_.Iris.twp.to_wp
  iapply twp_seq
  have hbind₂ :
      Expr.store (.val (.val [.ptr ⟨retBlock, 0⟩]))
        (.load (.proj (.val (.val [.ptr ⟨b_r, 0⟩])) 1) sz) =
      (EctxItem.storeR (.val (.val [.ptr ⟨retBlock, 0⟩]))).fillItem
        (.load (.proj (.val (.val [.ptr ⟨b_r, 0⟩])) 1) sz) := rfl
  rw [hbind₂]
  iapply (twp_bind_fillItem (.storeR (.val (.val [.ptr ⟨retBlock, 0⟩]))))
  have hbind₃ :
      Expr.load (.proj (.val (.val [.ptr ⟨b_r, 0⟩])) 1) sz =
      (EctxItem.load sz).fillItem (.proj (.val (.val [.ptr ⟨b_r, 0⟩])) 1) := rfl
  rw [hbind₃]
  iapply (twp_bind_fillItem (.load sz))
  iapply twp_proj
  dsimp only [EctxItem.fillItem]
  iapply (twp_load hlen hne_v) $$ Hbr1
  iintro Hbr1'
  iapply (twp_store hne_bot hlen_bot) $$ Hret_sl
  iintro Hret_sl'
  iapply twp_val
  ihave Hbr_sl' : (⟨b_r, 0⟩ ↦slice ([.lit (.int 0)] ++ vs_v)) $$ [Hbr0 Hbr1']
  · rw [(pointsToSlice_append ⟨b_r, 0⟩ (.own 1) [.lit (.int 0)] vs_v).to_eq]
    iframe Hbr0 Hbr1'
  iapply (wp_callWrap_ret [(b_r, [.lit (.int 0)] ++ vs_v)] (localBlocks := [b_r]) (retSz := sz)
    (v_ret := vs_v) rfl hlen) $$ [Hbr_sz Hbr_sl'] Hret_sz Hret_sl' HΦ
  dsimp only [ownBlocks]
  isplitl [Hbr_sz]; · iexact Hbr_sz
  isplitl [Hbr_sl']; · iexact Hbr_sl'
  ipureintro; trivial

theorem refcellIntoInner_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [RefCellRcGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    {name : String} (hfind_sem : lp.fnEnv name = some (refcellIntoInnerExternOf τ name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasRefCellAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)) →
    HasRefcellMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (refcellIntoInnerExternOf τ name) := by
  intro instGS hrc_adt hm
  letI := instGS
  refine externFnBodySound_of_fnLean (ef := refcellIntoInnerExternOf τ name)
    (fLean := refcellIntoInnerFnOf τ name) hfind_sem rfl ?_
  intro instGS' γt E _ i hi_fn hi_fd args hl_llbc hl_hvs hargs_eq htm hshr
  letI := instGS'
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  have hm' : @HasRefcellMagicSpecs hlc GF instGS' (PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)) _ MSpecs :=
    hasRefcellMagicSpecs_of_gs_eq (rfl : instGS = instGS') hm
  dsimp only [refcellIntoInnerExternOf, ExternFun.ofFnLean,
    refcellIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, EraseTuple, List.map, toSymbolicTy] at args hl_llbc hargs_eq htm hshr
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls; simpa [hi_fd, refcellIntoInnerSigOf] using h
  obtain ⟨vs_in, hvs_in⟩ : ∃ vs_in, i.arg_pls = [vs_in] := by
    rcases hx : i.arg_pls with _ | ⟨v, _ | _⟩
    · rw [hx] at hlen_pls; cases hlen_pls
    · exact ⟨v, rfl⟩
    · rw [hx] at hlen_pls; cases hlen_pls
  have hlen_llbc : i.arg_llbcs.length = 1 := by simpa [refcellIntoInnerSigOf] using hl_llbc
  obtain ⟨v_arg_llbc, hv_arg_llbc⟩ : ∃ v, i.arg_llbcs = [v] := by
    rcases hx : i.arg_llbcs with _ | ⟨v, _ | _⟩
    · rw [hx] at hlen_llbc; cases hlen_llbc
    · exact ⟨v, rfl⟩
    · rw [hx] at hlen_llbc; cases hlen_llbc
  rw [hv_arg_llbc, hargs_eq] at htm hshr
  dsimp only [toDataTuple, toDataVal, List.map, List.zip_cons_cons,
    List.zip_nil_left, List.flatMap_cons, List.flatMap_nil, List.append_nil] at htm hshr
  cases htm with
  | cons htm₀ _ =>
    have hplain_in := tyMatchesLLBC_of_hasBorrows_false_rc rfl htm₀
    cases hplain_in with
    | @adt s_r mv_r aux_r vs_r hmv_r hlen_r =>
      have hshr_nil : i.shrArgs = [] := by
        rcases hx : i.shrArgs with _ | ⟨_, _⟩
        · rfl
        · rw [hx] at hshr; cases hshr
      let rcid : Nat := args
      rw [hvs_in, hv_arg_llbc, hshr_nil]
      dsimp only [refcellIntoInnerExternOf, refcellIntoInnerPLDeclOf, ExternFun.ofFnLean]
      iintro #Hprog #Hall Hargs Htoks Hwp %calleeEnv %paramBlocks %localBlocks' %retBlock
        %hframe Hret_sz Hret_sl Hblocks
      rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
      obtain ⟨b_r, rfl⟩ : ∃ b_r, paramBlocks = [b_r] := by
        rcases hx : paramBlocks with _ | ⟨b, _ | _⟩
        · rw [hx] at hlen_pb; cases hlen_pb
        · exact ⟨b, rfl⟩
        · rw [hx] at hlen_pb; cases hlen_pb
      have hlb_nil : localBlocks' = [] := List.eq_nil_of_length_eq_zero hlen_lb
      subst hlb_nil
      have hr_env : calleeEnv "r" = some b_r := by simpa [PL.lookupVarBlock] using henv "r"
      have hret_env : calleeEnv "ret" = some retBlock := by simpa [PL.lookupVarBlock] using henv "ret"
      have hm_eq : LLBC.toModelVal (refCellSpec τ).model args = .nat rcid := rfl
      have hzip_args : [vs_in].zip [LLBC.Val.adt (refCellSpec τ) (LLBC.toModelVal (refCellSpec τ).model args) aux_r vs_r] =
          [(vs_in, LLBC.Val.adt (refCellSpec τ) (.nat rcid) aux_r vs_r)] := by
        rw [hm_eq]; rfl
      irevert Hargs; rw [hzip_args]; iintro Hargs
      icases BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨_, Hown_r⟩, _⟩
      have hunpack_r :
          LLBC.Iris.ownVal (GF := GF) γt (.adt (refCellSpec τ) (.nat rcid) aux_r vs_r) vs_in ⊢
            ⌜vs_in = vs_r ∧ vs_r.length = 1 + τ.sizeof⌝ ∗
              refCellAdtOwn τ (LLBC.Iris.evalTySem lp.adtEnv τ) γt (.nat rcid) aux_r vs_r := by
        unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
        iintro ⟨⟨%h1, %h2⟩, ⟨_, Hadt⟩⟩
        isplitl []; · ipureintro; refine ⟨h1, by rw [← refCellSpec_sizeof τ]; exact h2⟩
        irevert Hadt
        rw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl, hrc_adt τ]
        dsimp only [refCellSemAdtEntry]
        iintro Hadt; iexact Hadt
      icases hunpack_r $$ Hown_r with ⟨⟨%hvs_eq, %hlen_vs⟩, Hadt⟩
      subst hvs_eq
      irevert Hadt
      unfold refCellAdtOwn cellInnerPerm
      iintro ⟨%rcid', %γ_rd, %γ_pk, %cid_f, %cid_v, %v_old, %hv_old, %vs_f, %vs_v,
        ⟨%hmv_eq, %haux_eq, %hvs_app, %hvsf_eq, %hlen_v, %hplain_old, _⟩,
        Haf, Hpkf, Hff, Hav, Hpkv, ⟨%vs_p, Hfv, HI_old⟩, Hmauth, Hrd, Hpk⟩
      injection hmv_eq with hrcid_eq
      subst hrcid_eq
      subst hvs_app hvsf_eq
      icases LLBC.Iris.pcellAuth_frag_agree $$ Hav Hfv with %heq_opt
      injection heq_opt with hvs_p_eq
      subst hvs_p_eq
      have Hown_old : (LLBC.Iris.evalTySem lp.adtEnv τ).own γt v_old vs_v ⊢
          LLBC.Iris.ownVal (GF := GF) γt v_old vs_v :=
        (LLBC.Iris.evalTySem_own_iff_ownVal hplain_old).mp
      icases Hown_old $$ HI_old with Hown_out
      have hblocks_eq : ([b_r].zip [[.lit (.int 0)] ++ vs_v] ++
          [].zip (List.map (fun p : PL.Var × Nat => List.replicate p.snd PL.Cell.bot) [])) =
          [(b_r, [.lit (.int 0)] ++ vs_v)] := rfl
      irevert Hblocks; rw [hblocks_eq, List.append_nil]; iintro Hblocks
      iapply LLBC.Iris.fupd_lwp
      irevert Hwp
      dsimp only [refcellIntoInnerFnOf]
      have h_ret : eraseTy (toSymbolicTy τ) = LLBCSharp.EraseReturn (E := SpecE) (refcellIntoInnerSigOf τ name).toSymbolicStub := by
        simp [LLBCSharp.EraseReturn, refcellIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]
      erw [wpWith_refcell_cast h_ret]
      dsimp only [refcellIntoInnerCore, SpecE.call]
      rw [wpWith_bind_eq]
      iintro Hwp
      imod (wpWith_refcell_unpack hm'
          { domain := "refcell", op := "into_inner", args := [.adt "RefCell" (.nat rcid)],
            extra := some (1, .bot τ), ret := .data (eraseTyData (toSymbolicTy τ)) } rfl _
          { Idx := DataVal,
            Pre := fun hv => iprop(⌜eraseTyData (toSymbolicTy τ) = eraseTyData (toSymbolicTy τ) ∧
                DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ ∗ refCellModel rcid (1 : _root_.Iris.Qp).half (hv, 0)),
            Post := fun hv res => iprop(⌜toDataValD (eraseTyData (toSymbolicTy τ)) res = hv⌝) } rfl) $$ Hwp with
        ⟨%hv_spec, ⟨⟨_, %hval_spec⟩, Hmfrag⟩, Hpost⟩
      icases refCellModel_agree $$ Hmauth Hmfrag with %hhv_eq
      injection hhv_eq with hhv_eq' _
      subst hhv_eq'
      have hplain_sym : OwnPlainValTy (toSymbolicTy τ) v_old hv_old := by
        apply OwnPlainValTy.to_llbc.mpr
        simpa [toLLBCTy_toSymbolicTy] using hplain_old
      obtain ⟨z_out, hz_out⟩ := exists_of_dataValHasTy hplain_sym.valHasType
      ispecialize Hpost $$ %z_out [//]
      imod Hpost with Hcont
      irevert Hcont
      rw [wpWith_ret]
      iintro Hfupd_Ψ
      imod Hfupd_Ψ with HΨ
      imodintro
      iapply LLBC.Iris.lwp_of_wp
      iapply (wp_refcell_into_inner_pl_body (st := st) (E := E) (sz := τ.sizeof) (vs_v := vs_v)
        τ.sizeof_pos hlen_v hr_env hret_env) $$ Hret_sz Hret_sl Hblocks
      iintro !>
      unfold funSpecPost
      rw [hi_fd, hv_arg_llbc, hshr_nil]
      simp only [refcellIntoInnerExternOf, ExternFun.ofFnLean,
        refcellIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
        toSymbolicTy, LLBCSharp.Ty.hasMutBorrows, List.any, List.map, Bool.or_false,
        hasMutBorrows_eq_false_of_hasBorrows_false hnb, Bool.false_eq_true, ↓reduceIte]
      have hlen_sym : vs_v.length = (toSymbolicTy τ).sizeof := by
        rw [toSymbolicTy_sizeof_eq]; exact hlen_v
      iexists v_old, hv_old, [], []
      isplitl []
      · ipureintro
        rw [llbcShrLeaves_plain_nil hnb hplain_sym]
        refine ⟨hlen_sym, hplain_sym.to_ownPlainVal.isLLBC,
          hplain_sym.to_ownPlainVal.hasOuterLoan_false, hplain_sym.sizeof_eq,
          .plain hnb hplain_sym, rfl, .nil⟩
      isplitl [Hown_out]
      · iexact Hown_out
      isplitl []; · dsimp only [List.map, rawShrTokBag]; ipureintro; trivial
      isplitl [HΨ]
      · imodintro
        dsimp only [refcellIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, List.map, toSymbolicTy] at h_ret
        have hwrap := wrapReturnData_eq_of_noMut
          { name := name, params := [("r", LLBCSharp.Ty.adt (refCellSpec τ))], locals := [],
            retVar := "_extern_ret", retTy := toSymbolicTy τ, body := LLBCSharp.Stmt.panic }
          (by simp [LLBCSharp.FunDecl.hasMutSignature,
            LLBCSharp.Ty.hasMutBorrows, hasMutBorrows_eq_false_of_hasBorrows_false hnb])
          h_ret (dataToEraseTy (toSymbolicTy τ) z_out)
          (y := dataToEraseTy (toSymbolicTy τ) z_out) rfl
        rw [toDataVal_dataToEraseTy, hz_out] at hwrap
        irevert HΨ
        erw [hwrap]
        iintro $
      rw [List.zip_nil_left]
      iapply BigSepL.bigSepL_nil.mpr; ipureintro; trivial

/-! #### Helpers for Scoped Borrow Combinator Soundness -/

open PL.Iris _root_.Iris.ProgramLogic in
private theorem wp_callWrap_panic {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PLGS hlc GF]
    {localBlocks : List PL.BlockId} {retBlock : PL.BlockId} {retSz : Nat} {Φ : RtVal → IProp GF} :
    ▷ Φ (.eff .panic) ⊢
      WP (Expr.callWrap localBlocks retBlock retSz (.val (.eff .panic))) @ st; E {{ Φ }} := by
  iintro HΦ
  iapply wp_lift_step rfl
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  have Hred : BaseStep.Reducible
      (Expr.callWrap localBlocks retBlock retSz (.val (.eff .panic)), σ₁) :=
    ⟨[], .val (.eff .panic), σ₁, [], .callWrapPanicS⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplit
  · ipureintro
    cases st with
    | NotStuck => exact EctxLanguage.primStep_reducible_of_baseStep_reducible Hred
    | MaybeStuck => trivial
  iintro !> %e₂ %σ₂ %efs %hprim _
  have hstep := EctxLanguage.baseStep_of_primStep_of_baseStep_reducible Hred hprim
  obtain ⟨rfl, rfl, rfl, rfl⟩ := (HeadStep.callWrapPanicS).deterministic hstep
  imod Hclose with -
  imodintro
  simp only [List.length_nil, Nat.add_zero, Algebra.BigOpL.bigOpL_nil]
  iframe Hσ
  iapply sep_emp.mpr
  iapply wp_val $$ HΦ

private theorem shrValCellsN_const_iff {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    {τ : LLBCSharp.Ty} {u : LLBC.Val} {hv : DataVal} {q : _root_.Iris.Qp} {a : PL.Addr}
    {γt : LLBC.ThreadId}
    (hp : ShrPlainValTy τ u hv) :
    LLBC.Iris.shrValCells (GF := GF) γt q a u ⊣⊢
      shrValCellsN γt (PosFrac.const q).toShrFrac.val a u := by
  have h_here : ((PosFrac.const q).toShrFrac.val).here = Qnn.ofQp q := rfl
  have h_step : ∀ δ, ((PosFrac.const q).toShrFrac.val).step δ = (PosFrac.const q).toShrFrac.val := by
    intro δ; ext p; rfl
  induction hp generalizing a with
  | bool _ | int _ | unit =>
    dsimp only [LLBC.Iris.shrValCells, shrValCellsN, pointsToCellQnn]
    rw [h_here]; simp [Qnn.ofQp, q.2]
  | rawPtr _ _ _ =>
    dsimp only [LLBC.Iris.shrValCells, shrValCellsN, pointsToCellQnn]
    rw [h_here]; simp [Qnn.ofQp, q.2]
  | unsafeCell _ _ _ =>
    dsimp only [LLBC.Iris.shrValCells, shrValCellsN]
    rw [h_here]; simp [Qnn.ofQp, q.2]
  | adt _ =>
    dsimp only [LLBC.Iris.shrValCells, shrValCellsN]
    rw [h_here]; simp [Qnn.ofQp, q.2]
  | pair hp₀ hp₁ ih₀ ih₁ =>
    dsimp only [LLBC.Iris.shrValCells, shrValCellsN]
    rw [h_step .fst, h_step .snd]
    exact _root_.Iris.BI.sep_congr (ih₀ (a := a)) (ih₁ (a := a.shift _))
  | left hp₀ _ ih =>
    dsimp only [LLBC.Iris.shrValCells, shrValCellsN, pointsToCellQnn, pointsToSizedSliceQnn]
    rw [h_here, h_step .left]
    simp only [Qnn.ofQp_val, q.2, ↓reduceDIte]
    exact _root_.Iris.BI.sep_congr .rfl (_root_.Iris.BI.sep_congr (ih (a := a.shift 1)) .rfl)
  | right hp₁ _ ih =>
    dsimp only [LLBC.Iris.shrValCells, shrValCellsN, pointsToCellQnn, pointsToSizedSliceQnn]
    rw [h_here, h_step .right]
    simp only [Qnn.ofQp_val, q.2, ↓reduceDIte]
    exact _root_.Iris.BI.sep_congr .rfl (_root_.Iris.BI.sep_congr (ih (a := a.shift 1)) .rfl)

private theorem shrTokAt_cons_ne {ρ : LLBC.RegionVar}
    {x : LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val}
    {xs : List (LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val)} (hne : x.1 ≠ ρ) :
    shrTokAt ρ (x :: xs) = shrTokAt ρ xs := by
  simp [shrTokAt, hne]

private theorem shrTokAt_cons_eq {ρ : LLBC.RegionVar}
    {x : LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val}
    {xs : List (LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val)} (heq : x.1 = ρ) :
    shrTokAt ρ (x :: xs) = (x.2.1, x.2.2.1.toShrFrac, x.2.2.2) :: shrTokAt ρ xs := by
  simp [shrTokAt, heq]

private theorem shrTokAt_eq_nil_of_forall {ρ : LLBC.RegionVar}
    {xs : List (LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (h : ∀ x ∈ xs, x.1 ≠ ρ) : shrTokAt ρ xs = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [shrTokAt_cons_ne (h x (.head _))]
    exact ih (fun y hy => h y (.tail _ hy))

private theorem refcell_unitBack_absInterp {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [LeanDev.ITree.Iris.HasMagicSpecs GF SpecE]
    (γt : LLBC.ThreadId) (E : CoPset) (ℓ_r : LLBC.Loan) (a_r : PL.Addr) (F_r : PosFrac)
    (u_r : LLBC.Val) :
    ⊢@{IProp GF}
      (ℓ_r ↦addr a_r) -∗
      shrLoanTokFrac (GF := GF) γt ℓ_r F_r.toShrFrac u_r -∗
      ConcreteAbsInterpG (Eff := SpecE) γt E [] [] [] [(ℓ_r, F_r.toShrFrac, u_r)]
        unitBackITree Bool.true := by
  iintro #Haddr Hshr_back
  dsimp only [ConcreteAbsInterpG]
  isplit
  · iintro _ _; imodintro; dsimp only [rawShrTokBag, rawShrTok]
    isplitl [Hshr_back]
    · iexists a_r; iframe Hshr_back Haddr
    · ipureintro; trivial
  · iintro %loanHVs %Φ_panic %Ψ %hlen_l Hwp_b _ _
    have hnil_l : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen_l
    subst hnil_l
    irevert Hwp_b
    dsimp only [unitBackITree, wpMWith]
    rw [wpWith_ret]
    iintro Hwp_b
    imod Hwp_b; imodintro
    iexists []
    isplitl []; · ipureintro; rfl
    iframe Hwp_b
    dsimp only [absMutBorrowOutputs, rawShrTokBag, rawShrTok]
    isplitl []; · ipureintro; trivial
    isplitl [Hshr_back]
    · iexists a_r; iframe Hshr_back Haddr
    · ipureintro; trivial

private theorem refcell_cb_tail_absInterp {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [LeanDev.ITree.Iris.HasMagicSpecs GF SpecE]
    (γt : LLBC.ThreadId) (E : CoPset)
    (rs_env : List LLBC.RegionVar) (hrs_no0 : 0 ∉ rs_env)
    (τ_cb₀ τ_caller₀ τ_env τ_ret : LLBCSharp.Ty)
    (v_cb₀ v_caller₀ v_env v_ret : LLBC.Val)
    (shr_cb₀ shr_caller₀ : LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val)
    (hcb₀_r : shr_cb₀.1 = 0) (hcaller₀_r : shr_caller₀.1 = 0)
    (hloans_cb₀ : ∀ r ∈ rs_env, llbcLoansAt r τ_cb₀ v_cb₀ = [])
    (hloans_caller₀ : ∀ r ∈ rs_env, llbcLoansAt r τ_caller₀ v_caller₀ = [])
    (shrRets : List (LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (shr_env : List (LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (backs : List (BackClosure SpecE)) (pureShr : Bool) :
    ([∗list] p ∈ rs_env.zip backs,
      ConcreteAbsInterpG γt E
        (llbcLoansAt p.1 τ_ret v_ret)
        (llbcLoansAt p.1 τ_cb₀ v_cb₀ ++ (llbcLoansAt p.1 τ_env v_env ++ []))
        (shrTokAt p.1 shrRets)
        (shrTokAt p.1 (shr_cb₀ :: shr_env))
        p.2 pureShr) ⊢@{IProp GF}
      ([∗list] p ∈ rs_env.zip backs,
        ConcreteAbsInterpG γt E
          (llbcLoansAt p.1 τ_ret v_ret)
          (llbcLoansAt p.1 τ_caller₀ v_caller₀ ++ (llbcLoansAt p.1 τ_env v_env ++ []))
          (shrTokAt p.1 shrRets)
          (shrTokAt p.1 (shr_caller₀ :: shr_env))
          p.2 pureShr) := by
  induction rs_env generalizing backs with
  | nil => simp
  | cons r rs ih =>
    cases backs with
    | nil => simp
    | cons b bs =>
      have hr0 : r ≠ 0 := fun h => hrs_no0 (h ▸ .head _)
      have hrs' : 0 ∉ rs := fun h => hrs_no0 (.tail _ h)
      dsimp only [List.zip_cons_cons, BigSepL.bigSepL_cons]
      iintro ⟨Hhd, Htl⟩
      isplitl [Hhd]
      · rw [hloans_cb₀ r (.head _), hloans_caller₀ r (.head _),
          shrTokAt_cons_ne (hcb₀_r ▸ hr0.symm), shrTokAt_cons_ne (hcaller₀_r ▸ hr0.symm)]
        iexact Hhd
      · iapply ih hrs' (fun r' hr' => hloans_cb₀ r' (.tail _ hr'))
          (fun r' hr' => hloans_caller₀ r' (.tail _ hr')) $$ Htl

private theorem llbcLoansAt_eq_nil_of_hasMutBorrows_false {ρ : LLBC.RegionVar}
    {σ : LLBCSharp.Ty} (hnb : σ.hasMutBorrows = Bool.false) (v : LLBC.Val) :
    llbcLoansAt ρ σ v = [] := by
  induction σ generalizing v with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasMutBorrows, Bool.or_eq_false_iff] at hnb
    cases v <;> simp [llbcLoansAt, ih₀ hnb.1, ih₁ hnb.2]
  | refMut _ _ => simp [LLBCSharp.Ty.hasMutBorrows] at hnb
  | _ => cases v <;> simp [llbcLoansAt]

private theorem refcell_cb_tail_unitBack_absInterp {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [LeanDev.ITree.Iris.HasMagicSpecs GF SpecE]
    (γt : LLBC.ThreadId) (E : CoPset)
    (rs_env : List LLBC.RegionVar) (hrs_no0 : 0 ∉ rs_env)
    (τ_cb₀ τ_caller₀ τ_env τ_ret : LLBCSharp.Ty)
    (hnb_env : τ_env.hasMutBorrows = Bool.false)
    (hnb_ret : τ_ret.hasMutBorrows = Bool.false)
    (v_cb₀ v_caller₀ v_env v_ret : LLBC.Val)
    (shr_cb₀ shr_caller₀ : LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val)
    (hcb₀_r : shr_cb₀.1 = 0) (hcaller₀_r : shr_caller₀.1 = 0)
    (hloans_cb₀ : ∀ r ∈ rs_env, llbcLoansAt r τ_cb₀ v_cb₀ = [])
    (hloans_caller₀ : ∀ r ∈ rs_env, llbcLoansAt r τ_caller₀ v_caller₀ = [])
    (shrRets : List (LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (shr_env : List (LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (backs : List (BackClosure SpecE)) (hlen_b : backs.length = rs_env.length) :
    ([∗list] p ∈ rs_env.zip backs,
      ConcreteAbsInterpG γt E
        (llbcLoansAt p.1 τ_ret v_ret)
        (llbcLoansAt p.1 τ_cb₀ v_cb₀ ++ (llbcLoansAt p.1 τ_env v_env ++ []))
        (shrTokAt p.1 shrRets)
        (shrTokAt p.1 (shr_cb₀ :: shr_env))
        p.2 Bool.true) ⊢@{IProp GF}
      ([∗list] p ∈ rs_env.zip (rs_env.map fun _ => unitBackITree (Eff := SpecE)),
        ConcreteAbsInterpG γt E
          (llbcLoansAt p.1 τ_ret v_ret)
          (llbcLoansAt p.1 τ_caller₀ v_caller₀ ++ (llbcLoansAt p.1 τ_env v_env ++ []))
          (shrTokAt p.1 shrRets)
          (shrTokAt p.1 (shr_caller₀ :: shr_env))
          p.2 Bool.true) := by
  induction rs_env generalizing backs with
  | nil => simp
  | cons r rs ih =>
    cases backs with
    | nil => cases hlen_b
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen_b
      have hr0 : r ≠ 0 := fun h => hrs_no0 (h ▸ .head _)
      have hrs' : 0 ∉ rs := fun h => hrs_no0 (.tail _ h)
      rw [List.map_cons, List.zip_cons_cons, List.zip_cons_cons,
        (BigSepL.bigSepL_cons).to_eq, (BigSepL.bigSepL_cons).to_eq]
      dsimp only [Prod.fst, Prod.snd]
      iintro ⟨Hhd, Htl⟩
      isplitl [Hhd]
      · irevert Hhd
        rw [llbcLoansAt_eq_nil_of_hasMutBorrows_false hnb_ret,
          llbcLoansAt_eq_nil_of_hasMutBorrows_false hnb_env,
          hloans_cb₀ r (.head _), hloans_caller₀ r (.head _),
          shrTokAt_cons_ne (hcb₀_r ▸ hr0.symm), shrTokAt_cons_ne (hcaller₀_r ▸ hr0.symm)]
        dsimp only [ConcreteAbsInterpG]
        iintro Hhd
        isplit
        · iapply _root_.Iris.BI.and_elim_l; iexact Hhd
        · iintro %loanHVs %Φ_panic %Ψ %hlen_l Hwp_b _ Hshr_in
          ihave Hshr_vs :
              (⌜true = true⌝ -∗
                rawShrTokBag γt (shrTokAt r shrRets) ={E}=∗ rawShrTokBag γt (shrTokAt r shr_env)) $$ [Hhd]
          · iapply _root_.Iris.BI.and_elim_l; iexact Hhd
          have hnil_l : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen_l
          subst hnil_l
          irevert Hwp_b
          dsimp only [unitBackITree, wpMWith]
          rw [wpWith_ret]
          iintro Hwp_b
          imod Hwp_b
          imod Hshr_vs $$ [//] Hshr_in with Hshr_out
          imodintro
          iexists []
          isplitl []; · ipureintro; rfl
          iframe Hwp_b Hshr_out
          try rw [List.nil_append, List.nil_append]
          try unfold absMutBorrowOutputs
          ipureintro; trivial
      · iapply ih hrs' (fun r' hr' => hloans_cb₀ r' (.tail _ hr'))
          (fun r' hr' => hloans_caller₀ r' (.tail _ hr')) bs hlen_b $$ Htl

open PL.Iris in
private theorem wp_refcell_with_borrow_inc_from_cond {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PLGS hlc GF]
    {a_r : PL.Addr} {b_r b_flag b_cond b_nflag : PL.BlockId}
    {c_cond c_nflag : PL.Cell} {n : Int} (hn : 0 ≤ n)
    {e_rest : Expr} {Φ : RtVal → IProp GF} :
    ⊢@{IProp GF}
      (⟨b_r, 0⟩ ↦cell .ptr a_r) -∗
      (a_r ↦cell .lit (.int n)) -∗
      (⟨b_flag, 0⟩ ↦cell .lit (.int n)) -∗
      (⟨b_cond, 0⟩ ↦cell c_cond) -∗
      (⟨b_nflag, 0⟩ ↦cell c_nflag) -∗
      ▷ ((⟨b_r, 0⟩ ↦cell .ptr a_r) -∗
         (a_r ↦slice [.lit (.int (n + 1))]) -∗
         (⟨b_flag, 0⟩ ↦cell .lit (.int n)) -∗
         (⟨b_cond, 0⟩ ↦cell .lit (.int 0)) -∗
         (⟨b_nflag, 0⟩ ↦cell .lit (.int (n + 1))) -∗
         WP e_rest @ st; E {{ Φ }}) -∗
      WP (Expr.seq (.store (.val (.val [.ptr ⟨b_cond, 0⟩]))
              (.binop .le (.load (.val (.val [.ptr ⟨b_flag, 0⟩])) 1) (.val (.val (.int (-1))))))
            (.ite (.load (.val (.val [.ptr ⟨b_cond, 0⟩])) 1)
              (.val (.eff .panic))
              (.seq (.store (.val (.val [.ptr ⟨b_nflag, 0⟩]))
                  (.binop .add (.load (.val (.val [.ptr ⟨b_flag, 0⟩])) 1) (.val (.val (.int 1)))))
                (.seq (.store (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0)
                    (.load (.val (.val [.ptr ⟨b_nflag, 0⟩])) 1))
                  e_rest)))) @ st; E {{ Φ }} := by
  iintro Hbr Har_c' Hbf' Hbc Hbn Hcont
  have hsh0 : a_r.shift 0 = a_r := by cases a_r; rfl
  have hle_false : ¬ (n ≤ -1) := by omega
  iapply wp_seq
  iapply _root_.Iris.twp.to_wp
  have hb3 :
      Expr.store (.val (.val [.ptr ⟨b_cond, 0⟩]))
        (.binop .le (.load (.val (.val [.ptr ⟨b_flag, 0⟩])) 1) (.val (.val (.int (-1))))) =
      (EctxItem.storeR (.val (.val [.ptr ⟨b_cond, 0⟩]))).fillItem
        (.binop .le (.load (.val (.val [.ptr ⟨b_flag, 0⟩])) 1) (.val (.val (.int (-1))))) := rfl
  rw [hb3]
  iapply (twp_bind_fillItem (.storeR (.val (.val [.ptr ⟨b_cond, 0⟩]))))
  have hb4 :
      Expr.binop .le (.load (.val (.val [.ptr ⟨b_flag, 0⟩])) 1) (.val (.val (.int (-1)))) =
      (EctxItem.binopL .le (.val (.val (.int (-1))))).fillItem
        (.load (.val (.val [.ptr ⟨b_flag, 0⟩])) 1) := rfl
  rw [hb4]
  iapply (twp_bind_fillItem (.binopL .le (.val (.val (.int (-1))))))
  iapply twp_load_cell $$ Hbf'
  iintro Hbf''
  dsimp only [EctxItem.fillItem]
  iapply twp_binop
  dsimp only [evalBinOp]
  simp only [hle_false, ↓reduceIte]
  iapply twp_store_cell $$ Hbc
  iintro Hbc'
  iintro !>
  have hb5 :
      Expr.ite (.load (.val (.val [.ptr ⟨b_cond, 0⟩])) 1)
        (.val (.eff .panic))
        (.seq (.store (.val (.val [.ptr ⟨b_nflag, 0⟩]))
            (.binop .add (.load (.val (.val [.ptr ⟨b_flag, 0⟩])) 1) (.val (.val (.int 1)))))
          (.seq (.store (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0)
              (.load (.val (.val [.ptr ⟨b_nflag, 0⟩])) 1))
            e_rest)) =
      (EctxItem.ite (.val (.eff .panic))
        (.seq (.store (.val (.val [.ptr ⟨b_nflag, 0⟩]))
            (.binop .add (.load (.val (.val [.ptr ⟨b_flag, 0⟩])) 1) (.val (.val (.int 1)))))
          (.seq (.store (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0)
              (.load (.val (.val [.ptr ⟨b_nflag, 0⟩])) 1))
            e_rest))).fillItem (.load (.val (.val [.ptr ⟨b_cond, 0⟩])) 1) := rfl
  rw [hb5]
  iapply (wp_bind_fillItem (.ite _ _))
  iapply wp_load_cell $$ Hbc'
  iintro !> Hbc''
  dsimp only [EctxItem.fillItem]
  iapply wp_ite_false
  iintro !>
  iapply wp_seq
  iapply _root_.Iris.twp.to_wp
  have hb6 :
      Expr.store (.val (.val [.ptr ⟨b_nflag, 0⟩]))
        (.binop .add (.load (.val (.val [.ptr ⟨b_flag, 0⟩])) 1) (.val (.val (.int 1)))) =
      (EctxItem.storeR (.val (.val [.ptr ⟨b_nflag, 0⟩]))).fillItem
        (.binop .add (.load (.val (.val [.ptr ⟨b_flag, 0⟩])) 1) (.val (.val (.int 1)))) := rfl
  rw [hb6]
  iapply (twp_bind_fillItem (.storeR (.val (.val [.ptr ⟨b_nflag, 0⟩]))))
  have hb7 :
      Expr.binop .add (.load (.val (.val [.ptr ⟨b_flag, 0⟩])) 1) (.val (.val (.int 1))) =
      (EctxItem.binopL .add (.val (.val (.int 1)))).fillItem
        (.load (.val (.val [.ptr ⟨b_flag, 0⟩])) 1) := rfl
  rw [hb7]
  iapply (twp_bind_fillItem (.binopL .add (.val (.val (.int 1)))))
  iapply twp_load_cell $$ Hbf''
  iintro Hbf'''
  dsimp only [EctxItem.fillItem]
  iapply twp_binop
  dsimp only [evalBinOp]
  iapply twp_store_cell $$ Hbn
  iintro Hbn'
  iintro !>
  iapply wp_seq
  iapply _root_.Iris.twp.to_wp
  have hb8 :
      Expr.store (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0)
        (.load (.val (.val [.ptr ⟨b_nflag, 0⟩])) 1) =
      (EctxItem.storeR (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0)).fillItem
        (.load (.val (.val [.ptr ⟨b_nflag, 0⟩])) 1) := rfl
  rw [hb8]
  iapply (twp_bind_fillItem (.storeR (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0)))
  iapply twp_load_cell $$ Hbn'
  iintro Hbn''
  dsimp only [EctxItem.fillItem]
  have hb9 :
      Expr.store (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0) (.val (.val [.lit (.int (n + 1))])) =
      (EctxItem.storeL [.lit (.int (n + 1))]).fillItem
        (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0) := rfl
  rw [hb9]
  iapply (twp_bind_fillItem (.storeL [.lit (.int (n + 1))]))
  have hb10 :
      Expr.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0 =
      (EctxItem.proj 0).fillItem (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) := rfl
  rw [hb10]
  iapply (twp_bind_fillItem (.proj 0))
  iapply twp_load_cell $$ Hbr
  iintro Hbr'
  dsimp only [EctxItem.fillItem]
  iapply twp_proj
  rw [hsh0]
  iapply twp_store_cell $$ Har_c'
  iintro Har_c''
  ihave Har' : (a_r ↦slice [.lit (.int (n + 1))]) $$ [Har_c'']
  · iapply (pointsToSlice_singleton a_r (.own 1) (.lit (.int (n + 1)))).mpr; iexact Har_c''
  iapply Hcont $$ Hbr' Har' Hbf''' Hbc'' Hbn''

open PL.Iris in
private theorem wp_refcell_step_load_flag_from_proj {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PLGS hlc GF]
    {a_r : PL.Addr} {b_flag : PL.BlockId} {c_flag : PL.Cell} {n : Int}
    {e_cond_to_end : Expr} {Φ : RtVal → IProp GF} :
    ⊢@{IProp GF}
      (a_r ↦slice [.lit (.int n)]) -∗
      (⟨b_flag, 0⟩ ↦cell c_flag) -∗
      ▷ ((a_r ↦cell .lit (.int n)) -∗
         (⟨b_flag, 0⟩ ↦cell .lit (.int n)) -∗
         WP e_cond_to_end @ st; E {{ Φ }}) -∗
      WP ((EctxItem.proj 0).fillItem (.val (.val [.ptr a_r]))) @ st; E
        {{ w, WP ((EctxItem.load 1).fillItem (.val w)) @ st; E
            {{ w', WP ((EctxItem.storeR (.val (.val [.ptr ⟨b_flag, 0⟩]))).fillItem (.val w')) @ st; E
                {{ w'', match w'' with
                  | .val _ => ▷ WP e_cond_to_end @ st; E {{ Φ }}
                  | .eff eff => ▷ Φ (.eff eff) }} }} }} := by
  iintro Har Hbf Hcont
  have hsh0 : a_r.shift 0 = a_r := by cases a_r; rfl
  icases (pointsToSlice_singleton a_r (.own 1) (.lit (.int n))).mp $$ Har with Har_c
  dsimp only [EctxItem.fillItem]
  iapply wp_proj
  iintro !>
  rw [hsh0]
  iapply wp_load_cell $$ Har_c
  iintro !> Har_c'
  iapply wp_store_cell $$ Hbf
  iintro !> Hbf'
  iintro !>
  iapply Hcont $$ Har_c' Hbf'

open PL.Iris in
private theorem wp_refcell_with_borrow_dec_from_sub {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PLGS hlc GF]
    {a_r : PL.Addr} {b_r b_flag b_nflag : PL.BlockId}
    {c_nflag : PL.Cell} (n : Int) {Φ : RtVal → IProp GF} :
    ⊢@{IProp GF}
      (⟨b_r, 0⟩ ↦cell .ptr a_r) -∗
      (a_r ↦cell .lit (.int n)) -∗
      (⟨b_flag, 0⟩ ↦cell .lit (.int n)) -∗
      (⟨b_nflag, 0⟩ ↦cell c_nflag) -∗
      ((⟨b_r, 0⟩ ↦cell .ptr a_r) -∗
       (a_r ↦slice [.lit (.int (n - 1))]) -∗
       (⟨b_flag, 0⟩ ↦cell .lit (.int n)) -∗
       (⟨b_nflag, 0⟩ ↦cell .lit (.int (n - 1))) -∗
       Φ (.eff .ret)) -∗
      WP (Expr.seq (.store (.val (.val [.ptr ⟨b_nflag, 0⟩]))
              (.binop .sub (.load (.val (.val [.ptr ⟨b_flag, 0⟩])) 1) (.val (.val (.int 1)))))
            (.seq (.store (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0)
                (.load (.val (.val [.ptr ⟨b_nflag, 0⟩])) 1))
              (.val (.eff .ret)))) @ st; E {{ Φ }} := by
  iintro Hbr Har_c' Hbf' Hbn Hcont
  have hsh0 : a_r.shift 0 = a_r := by cases a_r; rfl
  iapply wp_seq
  iapply _root_.Iris.twp.to_wp
  have hb3 :
      Expr.store (.val (.val [.ptr ⟨b_nflag, 0⟩]))
        (.binop .sub (.load (.val (.val [.ptr ⟨b_flag, 0⟩])) 1) (.val (.val (.int 1)))) =
      (EctxItem.storeR (.val (.val [.ptr ⟨b_nflag, 0⟩]))).fillItem
        (.binop .sub (.load (.val (.val [.ptr ⟨b_flag, 0⟩])) 1) (.val (.val (.int 1)))) := rfl
  rw [hb3]
  iapply (twp_bind_fillItem (.storeR (.val (.val [.ptr ⟨b_nflag, 0⟩]))))
  have hb4 :
      Expr.binop .sub (.load (.val (.val [.ptr ⟨b_flag, 0⟩])) 1) (.val (.val (.int 1))) =
      (EctxItem.binopL .sub (.val (.val (.int 1)))).fillItem
        (.load (.val (.val [.ptr ⟨b_flag, 0⟩])) 1) := rfl
  rw [hb4]
  iapply (twp_bind_fillItem (.binopL .sub (.val (.val (.int 1)))))
  iapply twp_load_cell $$ Hbf'
  iintro Hbf''
  dsimp only [EctxItem.fillItem]
  iapply twp_binop
  dsimp only [evalBinOp]
  iapply twp_store_cell $$ Hbn
  iintro Hbn'
  iintro !>
  iapply wp_seq
  iapply _root_.Iris.twp.to_wp
  have hb5 :
      Expr.store (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0)
        (.load (.val (.val [.ptr ⟨b_nflag, 0⟩])) 1) =
      (EctxItem.storeR (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0)).fillItem
        (.load (.val (.val [.ptr ⟨b_nflag, 0⟩])) 1) := rfl
  rw [hb5]
  iapply (twp_bind_fillItem (.storeR (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0)))
  iapply twp_load_cell $$ Hbn'
  iintro Hbn''
  dsimp only [EctxItem.fillItem]
  have hb6 :
      Expr.store (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0) (.val (.val [.lit (.int (n - 1))])) =
      (EctxItem.storeL [.lit (.int (n - 1))]).fillItem
        (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0) := rfl
  rw [hb6]
  iapply (twp_bind_fillItem (.storeL [.lit (.int (n - 1))]))
  have hb7 :
      Expr.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0 =
      (EctxItem.proj 0).fillItem (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) := rfl
  rw [hb7]
  iapply (twp_bind_fillItem (.proj 0))
  iapply twp_load_cell $$ Hbr
  iintro Hbr'
  dsimp only [EctxItem.fillItem]
  iapply twp_proj
  rw [hsh0]
  iapply twp_store_cell $$ Har_c'
  iintro Har_c''
  ihave Har' : (a_r ↦slice [.lit (.int (n - 1))]) $$ [Har_c'']
  · iapply (pointsToSlice_singleton a_r (.own 1) (.lit (.int (n - 1)))).mpr; iexact Har_c''
  iintro !>
  iapply wp_val
  iapply Hcont $$ Hbr' Har' Hbf'' Hbn''

open PL.Iris in
private theorem wp_refcell_with_borrow_mut_enter_from_cond {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PLGS hlc GF]
    {a_r : PL.Addr} {b_r b_flag b_cond : PL.BlockId}
    {c_cond : PL.Cell} {e_true e_panic : Expr} {Φ : RtVal → IProp GF} :
    ⊢@{IProp GF}
      (⟨b_r, 0⟩ ↦cell .ptr a_r) -∗
      (a_r ↦cell .lit (.int 0)) -∗
      (⟨b_flag, 0⟩ ↦cell .lit (.int 0)) -∗
      (⟨b_cond, 0⟩ ↦cell c_cond) -∗
      ▷ ((⟨b_r, 0⟩ ↦cell .ptr a_r) -∗
         (a_r ↦slice [.lit (.int (-1))]) -∗
         (⟨b_flag, 0⟩ ↦cell .lit (.int 0)) -∗
         (⟨b_cond, 0⟩ ↦cell .lit (.int 1)) -∗
         WP e_true @ st; E {{ Φ }}) -∗
      WP (Expr.seq
          (.store (.val (.val [.ptr ⟨b_cond, 0⟩]))
            (.binop .eq (.load (.val (.val [.ptr ⟨b_flag, 0⟩])) 1) (.val (.val (.int 0)))))
          (.ite (.load (.val (.val [.ptr ⟨b_cond, 0⟩])) 1)
            (.seq (.store (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0)
                (.val (.val [.lit (.int (-1))])))
              e_true)
            e_panic)) @ st; E {{ Φ }} := by
  iintro Hbr Har_c' Hbf' Hbc Hcont
  have hsh0 : a_r.shift 0 = a_r := by cases a_r; rfl
  iapply wp_seq
  iapply _root_.Iris.twp.to_wp
  have hb3 :
      Expr.store (.val (.val [.ptr ⟨b_cond, 0⟩]))
        (.binop .eq (.load (.val (.val [.ptr ⟨b_flag, 0⟩])) 1) (.val (.val (.int 0)))) =
      (EctxItem.storeR (.val (.val [.ptr ⟨b_cond, 0⟩]))).fillItem
        (.binop .eq (.load (.val (.val [.ptr ⟨b_flag, 0⟩])) 1) (.val (.val (.int 0)))) := rfl
  rw [hb3]
  iapply (twp_bind_fillItem (.storeR (.val (.val [.ptr ⟨b_cond, 0⟩]))))
  have hb4 :
      Expr.binop .eq (.load (.val (.val [.ptr ⟨b_flag, 0⟩])) 1) (.val (.val (.int 0))) =
      (EctxItem.binopL .eq (.val (.val (.int 0)))).fillItem
        (.load (.val (.val [.ptr ⟨b_flag, 0⟩])) 1) := rfl
  rw [hb4]
  iapply (twp_bind_fillItem (.binopL .eq (.val (.val (.int 0)))))
  iapply twp_load_cell $$ Hbf'
  iintro Hbf''
  dsimp only [EctxItem.fillItem]
  iapply twp_binop
  dsimp only [evalBinOp]
  simp only [↓reduceIte]
  iapply twp_store_cell $$ Hbc
  iintro Hbc'
  iintro !>
  have hb5 :
      Expr.ite (.load (.val (.val [.ptr ⟨b_cond, 0⟩])) 1)
        (.seq (.store (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0)
            (.val (.val [.lit (.int (-1))])))
          e_true)
        e_panic =
      (EctxItem.ite
        (.seq (.store (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0)
            (.val (.val [.lit (.int (-1))])))
          e_true)
        e_panic).fillItem (.load (.val (.val [.ptr ⟨b_cond, 0⟩])) 1) := rfl
  rw [hb5]
  iapply (wp_bind_fillItem (.ite _ _))
  iapply wp_load_cell $$ Hbc'
  iintro !> Hbc''
  dsimp only [EctxItem.fillItem]
  iapply (wp_ite_true (n := 1) (by omega))
  iintro !>
  iapply wp_seq
  iapply _root_.Iris.twp.to_wp
  have hb6 :
      Expr.store (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0) (.val (.val [.lit (.int (-1))])) =
      (EctxItem.storeL [.lit (.int (-1))]).fillItem
        (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0) := rfl
  rw [hb6]
  iapply (twp_bind_fillItem (.storeL [.lit (.int (-1))]))
  have hb7 :
      Expr.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0 =
      (EctxItem.proj 0).fillItem (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) := rfl
  rw [hb7]
  iapply (twp_bind_fillItem (.proj 0))
  iapply twp_load_cell $$ Hbr
  iintro Hbr'
  dsimp only [EctxItem.fillItem]
  iapply twp_proj
  rw [hsh0]
  iapply twp_store_cell $$ Har_c'
  iintro Har_c''
  ihave Har' : (a_r ↦slice [.lit (.int (-1))]) $$ [Har_c'']
  · iapply (pointsToSlice_singleton a_r (.own 1) (.lit (.int (-1)))).mpr; iexact Har_c''
  iapply Hcont $$ Hbr' Har' Hbf'' Hbc''

open PL.Iris in
private theorem wp_refcell_with_borrow_mut_enter_after_br {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PLGS hlc GF]
    {a_r : PL.Addr} {b_r b_flag b_cond : PL.BlockId}
    {c_flag c_cond : PL.Cell} {e_true e_panic : Expr} {Φ : RtVal → IProp GF} :
    ⊢@{IProp GF}
      (⟨b_r, 0⟩ ↦cell .ptr a_r) -∗
      (a_r ↦slice [.lit (.int 0)]) -∗
      (⟨b_flag, 0⟩ ↦cell c_flag) -∗
      (⟨b_cond, 0⟩ ↦cell c_cond) -∗
      ▷ ((⟨b_r, 0⟩ ↦cell .ptr a_r) -∗
         (a_r ↦slice [.lit (.int (-1))]) -∗
         (⟨b_flag, 0⟩ ↦cell .lit (.int 0)) -∗
         (⟨b_cond, 0⟩ ↦cell .lit (.int 1)) -∗
         WP e_true @ st; E {{ Φ }}) -∗
      WP (Expr.seq
          (.store (.val (.val [.ptr ⟨b_flag, 0⟩]))
            (.load (.proj (.val (.val [.ptr a_r])) 0) 1))
          (.seq (.store (.val (.val [.ptr ⟨b_cond, 0⟩]))
              (.binop .eq (.load (.val (.val [.ptr ⟨b_flag, 0⟩])) 1) (.val (.val (.int 0)))))
            (.ite (.load (.val (.val [.ptr ⟨b_cond, 0⟩])) 1)
              (.seq (.store (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0)
                  (.val (.val [.lit (.int (-1))])))
                e_true)
              e_panic))) @ st; E {{ Φ }} := by
  iintro Hbr Har Hbf Hbc Hcont
  have hsh0 : a_r.shift 0 = a_r := by cases a_r; rfl
  iapply wp_seq
  iapply _root_.Iris.twp.to_wp
  have hb1 :
      Expr.store (.val (.val [.ptr ⟨b_flag, 0⟩])) (.load (.proj (.val (.val [.ptr a_r])) 0) 1) =
      (EctxItem.storeR (.val (.val [.ptr ⟨b_flag, 0⟩]))).fillItem
        (.load (.proj (.val (.val [.ptr a_r])) 0) 1) := rfl
  rw [hb1]
  iapply (twp_bind_fillItem (.storeR (.val (.val [.ptr ⟨b_flag, 0⟩]))))
  have hb2 :
      Expr.load (.proj (.val (.val [.ptr a_r])) 0) 1 =
      (EctxItem.load 1).fillItem (.proj (.val (.val [.ptr a_r])) 0) := rfl
  rw [hb2]
  iapply (twp_bind_fillItem (.load 1))
  iapply twp_proj
  dsimp only [EctxItem.fillItem]
  rw [hsh0]
  icases (pointsToSlice_singleton a_r (.own 1) (.lit (.int 0))).mp $$ Har with Har_c
  iapply twp_load_cell $$ Har_c
  iintro Har_c'
  iapply twp_store_cell $$ Hbf
  iintro Hbf'
  iintro !>
  iapply (wp_refcell_with_borrow_mut_enter_from_cond (st := st) (E := E)) $$ Hbr Har_c' Hbf' Hbc Hcont

private theorem tyMatchesLLBC_sizeof_eq {σ : LLBCSharp.Ty} {v : LLBC.Val} {dv : DataVal}
    (h : TyMatchesLLBC σ v dv) : v.sizeof = σ.sizeof := by
  induction h with
  | plain _ hp => exact hp.sizeof_eq
  | pair _ _ ih₀ ih₁ => simp [LLBC.Val.sizeof, LLBCSharp.Ty.sizeof, ih₀, ih₁]
  | «mut» _ _ => rfl
  | shr _ => rfl

private theorem pcell_checkout_exact {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    {E : CoPset} {a : PL.Addr} {τ : LLBC.Ty} {cid : LLBC.CellId}
    {γ_sh : _root_.Iris.GName} {q : _root_.Iris.Qp} {vs : PL.PLVal}
    (hsub : ↑(LLBC.Iris.pcellN .@ cid) ⊆ E) :
    ⊢@{IProp GF}
      _root_.Iris.CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid) γ_sh
        (LLBC.Iris.P_pcell a τ cid γ_sh) -∗
      _root_.Iris.CancelableInvariant.own γ_sh q -∗
      LLBC.Iris.pcellFrag cid (some vs) ={E}=∗
      (a ↦slice vs) ∗
      LLBC.Iris.pcellFrag cid none ∗
      LLBC.Iris.pcellPark cid (1 : _root_.Iris.Qp).half q.half ∗
      _root_.Iris.CancelableInvariant.own γ_sh q.half := by
  iintro #Hcinv Hown Hfrag
  imod (LLBC.Iris.pcell_checkout hsub) $$ Hcinv Hown Hfrag with
    ⟨%vs', Hsl, Hnone, Hpk, Hown'⟩
  -- Note `pcell_checkout` already gives `a ↦slice vs` when `vs` matches: wait, let's check!
  -- Wait: `pcell_checkout` in `GhostState.lean` quantifies `∃ vs', ⌜vs' = vs⌝` or `vs'`?
  -- Actually `UnsafeCellAndCell.lean` line 1932 got `⟨%_, Hsl_a, Hfrag_none, Hpark_half, Hown_half⟩` directly with `Hsl_a : a ↦slice vs`!
  iframe Hsl Hnone Hpk Hown'

/-! #### 3. `refcell_with_borrow` Soundness -/

private theorem shrTokMatch_split_append
    {xs : List (LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {l₁ l₂ : List (LLBC.RegionVar × LLBC.Loan × LLBCSharp.Ty × LLBCSharp.DataVal)}
    (h : ShrTokMatch xs (l₁ ++ l₂)) :
    ∃ xs₁ xs₂, xs = xs₁ ++ xs₂ ∧ ShrTokMatch xs₁ l₁ ∧ ShrTokMatch xs₂ l₂ := by
  induction l₁ generalizing xs with
  | nil => exact ⟨[], xs, rfl, .nil, h⟩
  | cons a l₁ ih =>
    cases h with
    | cons hx htail =>
      obtain ⟨xs₁, xs₂, rfl, h₁, h₂⟩ := ih htail
      exact ⟨_ :: xs₁, xs₂, rfl, .cons hx h₁, h₂⟩

private theorem shrPlainValTy_valHasType {τ : LLBCSharp.Ty} {u : LLBC.Val} {dv : DataVal}
    (h : ShrPlainValTy τ u dv) : LLBCSharp.DataValHasTy dv (eraseTyData τ) := by
  induction h with
  | bool _ => exact .litBool _
  | int _ => exact .litInt _
  | unit => exact .litUnit
  | rawPtr _ _ _ => exact .rawPtr _ _
  | unsafeCell _ _ _ => exact .cellId _
  | @adt s mv _ hmv => exact .adt rfl hmv
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left _ _ ih => exact .inl ih
  | right _ _ ih => exact .inr ih

private theorem dataValHasTy_of_tyMatchesLLBC {σ : LLBCSharp.Ty} {v : LLBC.Val} {dv : DataVal}
    {xs : List (LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (htm : TyMatchesLLBC σ v dv) (hshr : ShrTokMatch xs (llbcShrLeaves σ v dv)) :
    LLBCSharp.DataValHasTy dv (eraseTyData σ) := by
  induction htm generalizing xs with
  | plain _ hp => exact hp.valHasType
  | pair _ _ ih₀ ih₁ =>
    dsimp only [llbcShrLeaves] at hshr
    obtain ⟨xs₀, xs₁, _, h₀, h₁⟩ := shrTokMatch_split_append hshr
    exact .pair (ih₀ h₀) (ih₁ h₁)
  | «mut» _ hp => exact hp.valHasType
  | shr _ =>
    rw [LLBCSharp.eraseTyData_ref]
    dsimp only [llbcShrLeaves] at hshr
    cases hshr with
    | cons hx _ =>
      dsimp only at hx
      exact shrPlainValTy_valHasType hx.2.2.1

private theorem ofDataVal_exists_of_tyMatchesLLBC {σ : LLBCSharp.Ty} {v : LLBC.Val} {dv : DataVal}
    {xs : List (LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (htm : TyMatchesLLBC σ v dv) (hshr : ShrTokMatch xs (llbcShrLeaves σ v dv)) :
    ∃ r : eraseTy σ, LLBCSharp.ofDataVal σ dv = some r := by
  obtain ⟨z, hz⟩ := exists_of_dataValHasTy (dataValHasTy_of_tyMatchesLLBC htm hshr)
  refine ⟨dataToEraseTy σ z, ?_⟩
  rw [LLBCSharp.ofDataVal_eq_some_iff, toDataVal_dataToEraseTy]
  exact hz

private theorem length_filter_erase_of_nodup {α : Type _} (xs : List (_root_.Iris.GName × α))
    (hnd : (xs.map Prod.fst).Nodup) {g : _root_.Iris.GName} {a : α} (hm : (g, a) ∈ xs) :
    (xs.filter (fun p => p.1 != g)).length + 1 = xs.length := by
  induction xs with
  | nil => cases hm
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases hd with ⟨g0, a0⟩
    rcases List.mem_cons.mp hm with ⟨rfl, rfl⟩ | htl
    · have hflt : ((g, a) :: tl).filter (fun p => p.1 != g) = tl := by
        simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        have hnot : g ∉ tl.map Prod.fst := hnd.1
        clear ih hm hnd
        induction tl with
        | nil => rfl
        | cons y ys ihy =>
          simp only [List.map_cons, List.mem_cons, not_or] at hnot
          simp [bne_iff_ne, Ne.symm hnot.1, ihy hnot.2]
      rw [hflt]; rfl
    · have hne : g0 ≠ g := fun h => by
        subst h; exact hnd.1 (List.mem_map.mpr ⟨_, htl, rfl⟩)
      have hflt_eq : ((g0, a0) :: tl).filter (fun p => p.1 != g) =
          (g0, a0) :: tl.filter (fun p => p.1 != g) := by
        simp [bne_iff_ne, hne]
      rw [hflt_eq, List.length_cons, List.length_cons]
      have := ih hnd.2 htl
      omega

private theorem refcell_cb_tail_pack_concrete {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [LeanDev.ITree.Iris.HasMagicSpecs GF SpecE]
    (γt : LLBC.ThreadId) (E : CoPset) (rs_env : List LLBC.RegionVar)
    (τ_cb₀ τ_env τ_ret : LLBCSharp.Ty) (v_cb₀ v_env v_ret : LLBC.Val)
    (shr_cb₀ : LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val)
    (shrRets shr_env : List (LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val)) :
    ([∗list] y ∈ rs_env.zip (rs_env.map fun _ => unitBackITree (Eff := SpecE)),
      iprop((True -∗
          rawShrTokBag γt (shrTokAt y.1 shrRets) ={E}=∗
            rawShrTokBag γt (shrTokAt y.1 (shr_cb₀ :: shr_env))) ∧
        ∀ loanHVs Φ_panic Ψ,
          ⌜loanHVs.length = (llbcLoansAt y.1 τ_ret v_ret).length⌝ -∗
            wpMWith E Φ_panic (y.2 loanHVs) Ψ -∗
              absMutLoanInputs γt id (llbcLoansAt y.1 τ_ret v_ret) loanHVs -∗
                rawShrTokBag γt (shrTokAt y.1 shrRets) ={E}=∗
                  ∃ retHVs,
                    ⌜retHVs.length =
                          (llbcLoansAt y.1 τ_cb₀ v_cb₀ ++ llbcLoansAt y.1 τ_env v_env).length⌝ ∗
                      Ψ retHVs ∗
                        absMutBorrowOutputs γt id
                          (llbcLoansAt y.1 τ_cb₀ v_cb₀ ++ llbcLoansAt y.1 τ_env v_env) retHVs ∗
                          rawShrTokBag γt (shrTokAt y.1 (shr_cb₀ :: shr_env)))) ⊢@{IProp GF}
      ([∗list] p ∈ rs_env.zip (rs_env.map fun _ => unitBackITree (Eff := SpecE)),
        ConcreteAbsInterpG γt E
          (llbcLoansAt p.1 τ_ret v_ret)
          (llbcLoansAt p.1 τ_cb₀ v_cb₀ ++ (llbcLoansAt p.1 τ_env v_env ++ []))
          (shrTokAt p.1 shrRets) (shrTokAt p.1 (shr_cb₀ :: shr_env)) p.2 Bool.true) := by
  induction rs_env with
  | nil => simp
  | cons r rs ih =>
    rw [List.map_cons, List.zip_cons_cons,
      (BigSepL.bigSepL_cons).to_eq, (BigSepL.bigSepL_cons).to_eq]
    dsimp only [Prod.fst, Prod.snd]
    iintro ⟨Hhd, Htl⟩
    isplitl [Hhd]
    · dsimp only [ConcreteAbsInterpG, List.append_nil]
      isplit
      · iintro _; iapply (_root_.Iris.BI.and_elim_l) $$ Hhd; ipureintro; trivial
      · rw [List.append_nil]; iapply (_root_.Iris.BI.and_elim_r) $$ Hhd
    · iapply ih $$ Htl

private theorem refcell_with_borrow_pack_post {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [RefCellRcGpreS GF]
    [instMS : LeanDev.ITree.Iris.HasMagicSpecs GF SpecE]
    {lp : LinkedProg SpecE}
    {γt : LLBC.ThreadId} {E : CoPset}
    (τ τ_env τ_ret : LLBC.Ty) (rs_env : List LLBC.RegionVar)
    (hnb_env : (toSymbolicTy τ_env).hasMutBorrows = Bool.false)
    (hnb_ret : (toSymbolicTy τ_ret).hasMutBorrows = Bool.false)
    (_hno0_env : symTyHasRegion 0 (toSymbolicTy τ_env) = Bool.false)
    (_hno0_ret : symTyHasRegion 0 (toSymbolicTy τ_ret) = Bool.false)
    (hrs_nd : (0 :: rs_env).Nodup)
    (name : String)
    {i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := SpecE) lp.toSymbolicProg}
    (hi_fd : i.fd = (refcellWithBorrowSigOf τ τ_env τ_ret rs_env name).toSymbolicStub)
    (h_ret : eraseTy (toSymbolicTy τ_ret) = LLBCSharp.EraseReturn (E := SpecE)
      (refcellWithBorrowSigOf τ τ_env τ_ret rs_env name).toSymbolicStub)
    {v_env : LLBC.Val} {ℓ_r : LLBC.Loan} {F_r : PosFrac} {u_r : LLBC.Val}
    {shr_env : List (LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hshr_eq : i.shrArgs = (0, ℓ_r, F_r, u_r) :: shr_env)
    (harg_llbc_eq : i.arg_llbcs = [.borrowShr ℓ_r, v_env])
    (hno0_shr_env : ∀ x ∈ shr_env, x.1 ≠ 0)
    (ℓ_v : LLBC.Loan) (F_cb : PosFrac) (u_shr : LLBC.Val)
    (vs_ret : PL.PLVal) (v_ret_llbc : LLBC.Val) (hv_ret : LLBCSharp.DataVal)
    (shrRets_cb : List (LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (hlen_ret' : vs_ret.length = τ_ret.sizeof)
    (his_ret : v_ret_llbc.isLLBC = Bool.true)
    (hloan_ret : v_ret_llbc.hasOuterLoan = Bool.false)
    (hsz_ret : v_ret_llbc.sizeof = (toSymbolicTy τ_ret).sizeof)
    (htm_ret : TyMatchesLLBC (toSymbolicTy τ_ret) v_ret_llbc hv_ret)
    (hshr_ret : ShrTokMatch shrRets_cb (llbcShrLeaves (toSymbolicTy τ_ret) v_ret_llbc hv_ret))
    (hno0_shr_ret : ∀ x ∈ shrRets_cb, x.1 ≠ 0)
    (r_ret : eraseTy (toSymbolicTy τ_ret))
    (hof_ret : LLBCSharp.ofDataVal (toSymbolicTy τ_ret) hv_ret = some r_ret) :
    ⊢@{IProp GF}
      rawShrTok γt ℓ_r F_r.toShrFrac u_r -∗
      LLBC.Iris.ownVal γt v_ret_llbc vs_ret -∗
      rawShrTokBag γt (shrRets_cb.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) -∗
      i.Ψ_itree
        (wrapReturnData (refcellWithBorrowSigOf τ τ_env τ_ret rs_env name).toSymbolicStub
          (cast h_ret r_ret)) -∗
      ([∗list] y ∈ rs_env.zip (rs_env.map fun _ => unitBackITree (Eff := SpecE)),
        iprop((True -∗
            rawShrTokBag γt (shrTokAt y.1 shrRets_cb) ={E}=∗
              rawShrTokBag γt (shrTokAt y.1 ((0, ℓ_v, F_cb, u_shr) :: shr_env))) ∧
          ∀ loanHVs Φ_panic Ψ,
            ⌜loanHVs.length = (llbcLoansAt y.1 (toSymbolicTy τ_ret) v_ret_llbc).length⌝ -∗
              wpMWith E Φ_panic (y.2 loanHVs) Ψ -∗
                absMutLoanInputs γt id (llbcLoansAt y.1 (toSymbolicTy τ_ret) v_ret_llbc) loanHVs -∗
                  rawShrTokBag γt (shrTokAt y.1 shrRets_cb) ={E}=∗
                    ∃ retHVs,
                      ⌜retHVs.length =
                            (llbcLoansAt y.1 (.ref 0 (toSymbolicTy τ)) (.borrowShr ℓ_v) ++
                              llbcLoansAt y.1 (toSymbolicTy τ_env) v_env).length⌝ ∗
                        Ψ retHVs ∗
                          absMutBorrowOutputs γt id
                            (llbcLoansAt y.1 (.ref 0 (toSymbolicTy τ)) (.borrowShr ℓ_v) ++
                              llbcLoansAt y.1 (toSymbolicTy τ_env) v_env) retHVs ∗
                            rawShrTokBag γt (shrTokAt y.1 ((0, ℓ_v, F_cb, u_shr) :: shr_env)))) -∗
      funSpecPost γt E i (.val vs_ret) := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  have hrs_no0 : 0 ∉ rs_env := (List.nodup_cons.mp hrs_nd).1
  iintro Hraw_r Hown_ret Htoks_ret HΨ_fin Habs_tail
  unfold funSpecPost
  rw [hi_fd, harg_llbc_eq, hshr_eq,
    refcellWithBorrowSig_noMut τ τ_env τ_ret rs_env name hnb_env hnb_ret]
  dsimp only [LLBC.FunSig.toSymbolicStub, toSymbolicTy, List.map]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hlen_ret_ty : vs_ret.length = (toSymbolicTy τ_ret).sizeof := by
    rw [toSymbolicTy_sizeof_eq]; exact hlen_ret'
  iexists v_ret_llbc, hv_ret, [], shrRets_cb
  isplitl []
  · ipureintro; exact ⟨hlen_ret_ty, his_ret, hloan_ret, hsz_ret, htm_ret, rfl, hshr_ret⟩
  isplitl [Hown_ret]; · iexact Hown_ret
  isplitl [Htoks_ret]; · iexact Htoks_ret
  isplitl [HΨ_fin]
  · imodintro
    have hdv_eq : toDataVal (toSymbolicTy τ_ret) r_ret = hv_ret :=
      LLBCSharp.ofDataVal_eq_some_iff.mp hof_ret
    have hwrap := wrapReturnData_eq_of_noMut
      (refcellWithBorrowSigOf τ τ_env τ_ret rs_env name).toSymbolicStub
      (refcellWithBorrowSig_noMut τ τ_env τ_ret rs_env name hnb_env hnb_ret)
      h_ret r_ret rfl
    have hwrap2 : wrapReturnData (refcellWithBorrowSigOf τ τ_env τ_ret rs_env name).toSymbolicStub
        (cast h_ret r_ret) = (hv_ret, []) := by
      refine hwrap.trans (congrArg (fun x => (x, [])) ?_)
      change toDataVal (toSymbolicTy τ_ret) (cast _ r_ret) = hv_ret
      erw [cast_eq, hdv_eq]
    irevert HΨ_fin
    erw [hwrap2]
    iintro $
  · simp only [refcellWithBorrowSigOf, List.map_cons, List.map_nil,
      List.zip_cons_cons, List.zip_nil_left, toSymbolicTy, Bool.not_false]
    iapply (BigSepL.bigSepL_cons (Φ := fun _ (p : LLBC.RegionVar × BackClosure SpecE) =>
      ConcreteAbsInterpG γt E (llbcLoansAt p.1 (toSymbolicTy τ_ret) v_ret_llbc)
        (List.flatMap (fun q => llbcLoansAt p.1 q.fst.snd q.snd)
          [(("r", LLBCSharp.Ty.ref 0 (.adt (refCellSpec τ))), .borrowShr ℓ_r),
           (("env", toSymbolicTy τ_env), v_env)])
        (shrTokAt p.1 shrRets_cb) (shrTokAt p.1 ((0, ℓ_r, F_r, u_r) :: shr_env)) p.2 Bool.true)).mpr
    dsimp only [Prod.fst, Prod.snd]
    isplitl [Hraw_r]
    · have hloans_r0 : llbcLoansAt 0 (toSymbolicTy τ_ret) v_ret_llbc = [] :=
        llbcLoansAt_eq_nil_of_hasMutBorrows_false hnb_ret v_ret_llbc
      have hloans_c0 : llbcLoansAt 0 (.ref 0 (.adt (refCellSpec τ))) (.borrowShr ℓ_r) = [] := rfl
      have hloans_e0 : llbcLoansAt 0 (toSymbolicTy τ_env) v_env = [] :=
        llbcLoansAt_eq_nil_of_hasMutBorrows_false hnb_env v_env
      have hshr_in0 : shrTokAt 0 shrRets_cb = [] := shrTokAt_eq_nil_of_forall hno0_shr_ret
      have hshr_out0 : shrTokAt 0 ((0, ℓ_r, F_r, u_r) :: shr_env) = [(ℓ_r, F_r.toShrFrac, u_r)] := by
        rw [shrTokAt_cons_eq (x := (0, ℓ_r, F_r, u_r)) rfl, shrTokAt_eq_nil_of_forall hno0_shr_env]
      rw [hloans_r0, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil,
        hloans_c0, hloans_e0, List.append_nil, List.append_nil, hshr_in0, hshr_out0]
      dsimp only [ConcreteAbsInterpG]
      isplit
      · iintro _ _; imodintro; dsimp only [rawShrTokBag]
        isplitl [Hraw_r]; · iexact Hraw_r
        · ipureintro; trivial
      · iintro %loanHVs %Φ_p %Ψ %hlen_l Hwp_b _ _
        have hnil_l : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen_l
        subst hnil_l
        irevert Hwp_b; dsimp only [unitBackITree, wpMWith]; rw [wpWith_ret]
        iintro Hwp_b; imod Hwp_b; imodintro
        iexists []; isplitl []; · ipureintro; rfl
        iframe Hwp_b
        dsimp only [absMutBorrowOutputs, rawShrTokBag]
        isplitl []; · ipureintro; trivial
        isplitl [Hraw_r]; · iexact Hraw_r
        · ipureintro; trivial
    · simp only [List.flatMap_cons, List.flatMap_nil]
      ihave Habs_tail' :
          ([∗list] p ∈ rs_env.zip (rs_env.map fun _ => unitBackITree (Eff := SpecE)),
            ConcreteAbsInterpG γt E
              (llbcLoansAt p.1 (toSymbolicTy τ_ret) v_ret_llbc)
              (llbcLoansAt p.1 (.ref 0 (toSymbolicTy τ)) (.borrowShr ℓ_v) ++
                (llbcLoansAt p.1 (toSymbolicTy τ_env) v_env ++ []))
              (shrTokAt p.1 shrRets_cb)
              (shrTokAt p.1 ((0, ℓ_v, F_cb, u_shr) :: shr_env))
              p.2 Bool.true) $$ [Habs_tail]
      · iapply (refcell_cb_tail_pack_concrete γt E rs_env
          (.ref 0 (toSymbolicTy τ)) (toSymbolicTy τ_env) (toSymbolicTy τ_ret)
          (.borrowShr ℓ_v) v_env v_ret_llbc (0, ℓ_v, F_cb, u_shr) shrRets_cb shr_env) $$ Habs_tail
      iapply (refcell_cb_tail_absInterp γt E rs_env hrs_no0
        (.ref 0 (toSymbolicTy τ)) (.ref 0 (.adt (refCellSpec τ)))
        (toSymbolicTy τ_env) (toSymbolicTy τ_ret)
        (.borrowShr ℓ_v) (.borrowShr ℓ_r) v_env v_ret_llbc
        (0, ℓ_v, F_cb, u_shr) (0, ℓ_r, F_r, u_r) rfl rfl
        (fun _ _ => rfl) (fun _ _ => rfl) shrRets_cb shr_env
        (rs_env.map fun _ => unitBackITree) Bool.true) $$ Habs_tail'

open PL.Iris in
private theorem wp_refcell_with_borrow_cb_and_exit {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [RefCellRcGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hrc_adt : HasRefCellAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    (hm' : HasRefcellMagicSpecs (hlc := hlc) (GF := GF) MSpecs)
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {γt : LLBC.ThreadId}
    (τ τ_env τ_ret : LLBC.Ty) (rs_env : List LLBC.RegionVar)
    (hnb_τ : (toSymbolicTy τ).hasBorrows = Bool.false)
    (hnb_env : (toSymbolicTy τ_env).hasMutBorrows = Bool.false)
    (hnb_ret : (toSymbolicTy τ_ret).hasMutBorrows = Bool.false)
    (hno0_env : symTyHasRegion 0 (toSymbolicTy τ_env) = Bool.false)
    (hno0_ret : symTyHasRegion 0 (toSymbolicTy τ_ret) = Bool.false)
    (hrs_nd : (0 :: rs_env).Nodup)
    {cbSem : LLBCSharp.FnSem SpecE} {name cbName : String}
    {cbDecl : LLBCSharp.FunDecl}
    (hfind_cb_decl : lp.toSymbolicProg.findFun? cbName = some cbDecl)
    (hcb_regions : cbDecl.regions = (refcellBorrowCbSigOf τ τ_env τ_ret rs_env cbName).regions)
    (hcb_params : cbDecl.params = (refcellBorrowCbSigOf τ τ_env τ_ret rs_env cbName).toSymbolicStub.params)
    (hcb_retTy : cbDecl.retTy = toSymbolicTy τ_ret)
    (hcb_emitBack : cbDecl.emitBack = Bool.false)
    (hfind_cb_sem : lp.fnEnv cbName = some cbSem)
    {i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := SpecE) lp.toSymbolicProg}
    (hi_fd : i.fd = (refcellWithBorrowSigOf τ τ_env τ_ret rs_env name).toSymbolicStub)
    {env : eraseTy (toSymbolicTy τ_env)}
    {v_env : LLBC.Val} {vs_env : PL.PLVal}
    {ℓ_r : LLBC.Loan} {F_r : PosFrac} {u_r : LLBC.Val}
    {shr_env : List (LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hshr_eq : i.shrArgs = (0, ℓ_r, F_r, u_r) :: shr_env)
    (harg_llbc_eq : i.arg_llbcs = [.borrowShr ℓ_r, v_env])
    (htm₁ : TyMatchesLLBC (toSymbolicTy τ_env) v_env (toDataVal (toSymbolicTy τ_env) env))
    (hshr_env : ShrTokMatch shr_env
      (llbcShrLeaves (toSymbolicTy τ_env) v_env (toDataVal (toSymbolicTy τ_env) env)))
    (his_env : v_env.isLLBC = Bool.true)
    (hlen_env : vs_env.length = τ_env.sizeof)
    (rcid : Nat) (aux_r : LLBC.ModelVal) (depth : Nat)
    (γ_rd γ_pk γ_sh_f γ_sh_v γ_na : _root_.Iris.GName) (cid_f cid_v : LLBC.CellId)
    (hu_r_eq : u_r = .adtShr (refCellSpec τ) (.nat rcid) aux_r)
    (haux_r_eq : aux_r = .prod (.nat cid_f) (.prod (.nat cid_v)
      (.prod (.nat γ_rd) (.prod (.nat γ_pk)
        (.prod (.nat γ_sh_f) (.prod (.nat γ_sh_v) (.nat γ_na)))))))
    (a_r : PL.Addr) (b_r b_env b_flag b_cond b_ptrv b_nflag retBlock : PL.BlockId)
    (c_flag c_cond c_ptrv c_nflag : PL.Cell)
    {calleeEnv : VarEnv}
    (_hr_env : calleeEnv "r" = some b_r) (_henv_env : calleeEnv "env" = some b_env)
    (_hflag_env : calleeEnv "flag" = some b_flag) (_hcond_env : calleeEnv "cond" = some b_cond)
    (_hptrv_env : calleeEnv "ptr_v" = some b_ptrv) (_hnflag_env : calleeEnv "nflag" = some b_nflag)
    (_hret_env : calleeEnv "ret" = some retBlock)
    (u_shr : LLBC.Val) (hv : LLBCSharp.DataVal)
    (hplain_shr : LLBC.ShrPlainValTyLLBC τ u_shr hv)
    (z_enter : eraseDataTy (eraseTyData (toSymbolicTy τ)))
    (hz_enter : toDataValD (eraseTyData (toSymbolicTy τ)) z_enter = hv)
    (g_new : _root_.Iris.GName) (q_cb q_r : _root_.Iris.Qp)
    (hq_zero : depth = 0 → q_cb = (1 : _root_.Iris.Qp).half)
    [instMS : LeanDev.ITree.Iris.HasMagicSpecs GF SpecE]
    (hms_eq : instMS.mspecs = MSpecs γt) :
    ⊢@{IProp GF}
      □ LLBCSharp.IrisWP.ProgFnSpecs γt st E lp.toSymbolicProg lp.fnEnv -∗
      (ℓ_r ↦addr a_r) -∗
      (LLBC.Iris.shrLoanTok γt ℓ_r q_r u_r -∗ rawShrTok γt ℓ_r F_r.toShrFrac u_r) -∗
      _root_.Iris.CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_f) γ_sh_f
        (LLBC.Iris.P_pcell a_r .int cid_f γ_sh_f) -∗
      _root_.Iris.CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_v) γ_sh_v
        (LLBC.Iris.P_pcell (a_r.shift 1) τ cid_v γ_sh_v) -∗
      LLBC.Iris.NaCInv.na_cinv γt.naPool (LLBC.Iris.unsyncN .@ rcid) γ_na
        (P_refcell τ (LLBC.Iris.evalTySem LLBC.Iris.LLBCGS.adtEnv τ)
          γt a_r rcid γ_rd γ_pk γ_sh_f γ_sh_v cid_f cid_v) -∗
      LLBC.Iris.NaCInv.own γ_na q_r -∗
      (if depth = 0 then
          refCellPark γ_pk (1 : _root_.Iris.Qp).half q_r.half ∗
          _root_.Iris.CancelableInvariant.own γ_sh_f q_r.half ∗
          _root_.Iris.CancelableInvariant.own γ_sh_v q_r.half
        else
          _root_.Iris.CancelableInvariant.own γ_sh_f q_r ∗
          _root_.Iris.CancelableInvariant.own γ_sh_v q_r) -∗
      (γ_rd ↪◯MAP[g_new] (q_cb, u_shr)) -∗
      (LLBC.Iris.evalTySem LLBC.Iris.LLBCGS.adtEnv τ).shr γt q_cb (a_r.shift 1) u_shr -∗
      LLBC.Iris.ownVal γt v_env vs_env -∗
      rawShrTokBag γt (shr_env.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) -∗
      LLBC.Iris.LLBCThread γt -∗
      (retBlock ↦sz τ_ret.sizeof) -∗
      (⟨retBlock, 0⟩ ↦slice List.replicate τ_ret.sizeof .bot) -∗
      (b_r ↦sz 1) -∗ (⟨b_r, 0⟩ ↦cell .ptr a_r) -∗
      (b_env ↦sz τ_env.sizeof) -∗ (⟨b_env, 0⟩ ↦slice vs_env) -∗
      (b_flag ↦sz 1) -∗ (⟨b_flag, 0⟩ ↦cell c_flag) -∗
      (b_cond ↦sz 1) -∗ (⟨b_cond, 0⟩ ↦cell c_cond) -∗
      (b_ptrv ↦sz 1) -∗ (⟨b_ptrv, 0⟩ ↦cell c_ptrv) -∗
      (b_nflag ↦sz 1) -∗ (⟨b_nflag, 0⟩ ↦cell c_nflag) -∗
      wpWith (MSpecs γt) E i.Φ_panic
        (ITree.bind
          (cbSem [toDataVal (toSymbolicTy τ) (dataToEraseTy (toSymbolicTy τ) z_enter),
              toDataVal (toSymbolicTy τ_env) env])
          fun (hv_ret, _) =>
            match LLBCSharp.ofDataVal (toSymbolicTy τ_ret) hv_ret with
            | none => ITree.ub
            | some r_ret =>
              ITree.bind
                (SpecE.call "refcell" "borrow_exit" [.adt "RefCell" (.nat rcid), .int (depth : Int)]
                  (.data .unit) (some (1, .bot τ)))
                fun _ => .ret r_ret)
        (fun r_ret => i.Ψ_itree
          (wrapReturnData (refcellWithBorrowSigOf τ τ_env τ_ret rs_env name).toSymbolicStub
            (cast (by
              rw [LLBCSharp.EraseReturn,
                refcellWithBorrowSig_noMut τ τ_env τ_ret rs_env name hnb_env hnb_ret]
              simp [refcellWithBorrowSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]) r_ret))) -∗
      WP (Expr.seq
          (.store (.val (.val [.ptr ⟨b_ptrv, 0⟩]))
            (.proj (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 1) 0))
          (.seq (.store (.val (.val [.ptr ⟨retBlock, 0⟩]))
              (.call cbName [.load (.val (.val [.ptr ⟨b_ptrv, 0⟩])) 1,
                .load (.val (.val [.ptr ⟨b_env, 0⟩])) τ_env.sizeof]))
            (.seq (.store (.val (.val [.ptr ⟨b_flag, 0⟩]))
                (.load (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0) 1))
              (.seq (.store (.val (.val [.ptr ⟨b_nflag, 0⟩]))
                  (.binop .sub (.load (.val (.val [.ptr ⟨b_flag, 0⟩])) 1) (.val (.val [.lit (.int 1)]))))
                (.seq (.store (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0)
                    (.load (.val (.val [.ptr ⟨b_nflag, 0⟩])) 1))
                  (.val (.eff .ret))))))) @ st; E
        {{ w, WP ((EctxItem.callWrap [b_r, b_env, b_flag, b_cond, b_ptrv, b_nflag]
              retBlock τ_ret.sizeof).fillItem (.val w)) @ st; E
            {{ w', LLBC.Iris.LLBCThread γt ∗ funSpecPost γt E i w' }} }} := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  have hno0_shr_env : ∀ x ∈ shr_env, x.1 ≠ 0 :=
    shrTokMatch_not_region_of_symTyHasRegion_false hno0_env htm₁ hshr_env
  have hrs_no0 : 0 ∉ rs_env := (List.nodup_cons.mp hrs_nd).1
  have hshr_sym : ShrPlainValTy (toSymbolicTy τ) u_shr hv := by
    apply ShrPlainValTy.to_llbc.mpr
    simpa [toLLBCTy_toSymbolicTy] using hplain_shr
  have hτ_borrows : (toSymbolicTy τ).hasBorrows = Bool.false := hnb_τ
  have hshr_sz : u_shr.sizeof = (toSymbolicTy τ).sizeof := hshr_sym.sizeof_eq
  have hshr_sym_z : ShrPlainValTy (toSymbolicTy τ) u_shr
      (toDataValD (eraseTyData (toSymbolicTy τ)) z_enter) := by
    rw [hz_enter]; exact hshr_sym
  have hne_env : vs_env ≠ [] := by
    have := τ_env.sizeof_pos
    intro h; subst h; simp at hlen_env; omega
  have h_ret : eraseTy (toSymbolicTy τ_ret) =
      LLBCSharp.EraseReturn (E := SpecE)
        (refcellWithBorrowSigOf τ τ_env τ_ret rs_env name).toSymbolicStub := by
    rw [LLBCSharp.EraseReturn, refcellWithBorrowSig_noMut τ τ_env τ_ret rs_env name hnb_env hnb_ret]
    simp [refcellWithBorrowSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]
  iintro #Hall #Haddr_r Hrest_r #Hcf #Hcv #Hna Hona Hexit_tok Hreader HI_shr_cb
    Hown_env Htoks_env Hth Hret_sz Hret_sl Hbr_sz Hbr_c Henv_sz Henv_sl
    Hbf_sz Hbf Hbc_sz Hbc Hbp_sz Hbp Hbn_sz Hbn Hwp_cb
  imod (LLBC.Iris.loanAddrTok_alloc (a_r.shift 1)) with ⟨%ℓ_v, #Haddr_v⟩
  icases (LLBC.Iris.evalTySem_shr_iff_shrValCells hplain_shr).mp $$ HI_shr_cb with Hshr_cells_cb
  icases (shrValCellsN_const_iff hshr_sym).mp $$ Hshr_cells_cb with Hshr_N_cb
  iapply wp_seq
  iapply _root_.Iris.twp.to_wp
  have hb_ptrv1 :
      Expr.store (.val (.val [.ptr ⟨b_ptrv, 0⟩]))
        (.proj (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 1) 0) =
      (EctxItem.storeR (.val (.val [.ptr ⟨b_ptrv, 0⟩]))).fillItem
        (.proj (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 1) 0) := rfl
  rw [hb_ptrv1]
  iapply (twp_bind_fillItem (.storeR (.val (.val [.ptr ⟨b_ptrv, 0⟩]))))
  have hb_ptrv1b :
      Expr.proj (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 1) 0 =
      (EctxItem.proj 0).fillItem (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 1) := rfl
  rw [hb_ptrv1b]
  iapply (twp_bind_fillItem (.proj 0))
  have hb_ptrv2 :
      Expr.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 1 =
      (EctxItem.proj 1).fillItem (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) := rfl
  rw [hb_ptrv2]
  iapply (twp_bind_fillItem (.proj 1))
  iapply twp_load_cell $$ Hbr_c
  iintro Hbr_c'
  dsimp only [EctxItem.fillItem]
  iapply twp_proj
  iapply twp_proj
  rw [show (a_r.shift 1).shift 0 = a_r.shift 1 by cases a_r; rfl]
  iapply twp_store_cell $$ Hbp
  iintro Hbp'
  iintro !>
  iapply wp_seq
  have hb_call_store :
      Expr.store (.val (.val [.ptr ⟨retBlock, 0⟩]))
        (.call cbName [.load (.val (.val [.ptr ⟨b_ptrv, 0⟩])) 1,
            .load (.val (.val [.ptr ⟨b_env, 0⟩])) τ_env.sizeof]) =
      (EctxItem.storeR (.val (.val [.ptr ⟨retBlock, 0⟩]))).fillItem
        (.call cbName [.load (.val (.val [.ptr ⟨b_ptrv, 0⟩])) 1,
            .load (.val (.val [.ptr ⟨b_env, 0⟩])) τ_env.sizeof]) := rfl
  rw [hb_call_store]
  iapply (wp_bind_fillItem (.storeR (.val (.val [.ptr ⟨retBlock, 0⟩]))))
  have hb_arg0 :
      Expr.call cbName [.load (.val (.val [.ptr ⟨b_ptrv, 0⟩])) 1,
          .load (.val (.val [.ptr ⟨b_env, 0⟩])) τ_env.sizeof] =
      (EctxItem.callArg cbName [] [.load (.val (.val [.ptr ⟨b_env, 0⟩])) τ_env.sizeof]).fillItem
        (.load (.val (.val [.ptr ⟨b_ptrv, 0⟩])) 1) := rfl
  rw [hb_arg0]
  iapply (wp_bind_fillItem (.callArg cbName [] _))
  iapply wp_load_cell $$ Hbp'
  iintro !> Hbp''
  dsimp only [EctxItem.fillItem, EctxItem.valExprs, List.map, List.nil_append]
  have hb_arg1 :
      Expr.call cbName [.val (.val [.ptr (a_r.shift 1)]),
          .load (.val (.val [.ptr ⟨b_env, 0⟩])) τ_env.sizeof] =
      (EctxItem.callArg cbName [[.ptr (a_r.shift 1)]] []).fillItem
        (.load (.val (.val [.ptr ⟨b_env, 0⟩])) τ_env.sizeof) := rfl
  rw [hb_arg1]
  iapply (wp_bind_fillItem (.callArg cbName [[.ptr (a_r.shift 1)]] []))
  iapply (wp_load hlen_env hne_env) $$ Henv_sl
  iintro !> Henv_sl'
  dsimp only [EctxItem.fillItem, EctxItem.valExprs, List.map, List.cons_append, List.nil_append]
  let F_cb := PosFrac.const q_cb
  let i_cb : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := SpecE) lp.toSymbolicProg :=
    { fnName := cbName
      fd := cbDecl
      hfd := hfind_cb_decl
      arg_pls := [[.ptr (a_r.shift 1)], vs_env]
      arg_llbcs := [.borrowShr ℓ_v, v_env]
      arg_hvs := [toDataValD (eraseTyData (toSymbolicTy τ)) z_enter,
        toDataVal (toSymbolicTy τ_env) env]
      shrArgs := (0, ℓ_v, F_cb, u_shr) :: shr_env
      hlen_pls := by rw [hcb_params]; rfl
      Φ_panic := i.Φ_panic
      Ψ_itree := fun (hv_ret, _) =>
        wpWith (MSpecs γt) E i.Φ_panic
          (match LLBCSharp.ofDataVal (toSymbolicTy τ_ret) hv_ret with
          | none => ITree.ub
          | some r_ret =>
            ITree.bind
              (SpecE.call "refcell" "borrow_exit" [.adt "RefCell" (.nat rcid), .int (depth : Int)]
                (.data .unit) (some (1, .bot τ)))
              fun _ => .ret r_ret)
          (fun r_ret => i.Ψ_itree
            (wrapReturnData (refcellWithBorrowSigOf τ τ_env τ_ret rs_env name).toSymbolicStub
              (cast h_ret r_ret))) }
  rw [show [Expr.val (RtVal.val [.ptr (a_r.shift 1)]), Expr.val (RtVal.val vs_env)] =
      EctxItem.valExprs [[.ptr (a_r.shift 1)], vs_env] from rfl]
  ihave Hcb_lwp : LLBC.Iris.LWP γt (Expr.call cbName (EctxItem.valExprs [[.ptr (a_r.shift 1)], vs_env]))
      st E (funSpecPost γt E i_cb) $$ [Hown_env Htoks_env Hshr_N_cb Hwp_cb]
  · ihave Hall' :
        (∀ i' : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := SpecE) lp.toSymbolicProg,
          funSpecPre γt E lp.fnEnv i' -∗
            LLBC.Iris.LWP γt (Expr.call i'.fnName (EctxItem.valExprs i'.arg_pls)) st E (funSpecPost γt E i')) $$ []
    · unfold LLBCSharp.IrisWP.ProgFnSpecs LLBC.Iris.LAllFnSpecs
        LLBCSharp.IrisWP.funSpecFn LLBCSharp.IrisWP.funSpecArgs
      iexact Hall
    iapply Hall' $$ %i_cb
    unfold funSpecPre
    dsimp only [i_cb]
    iexists cbSem
    isplitl []
    · ipureintro
      refine ⟨hfind_cb_sem, by rw [hcb_params]; rfl, by rw [hcb_params]; rfl, ?_, ?_⟩
      · rw [hcb_params]
        dsimp only [refcellBorrowCbSigOf, LLBC.FunSig.toSymbolicStub, List.map, toSymbolicTy]
        refine List.Forall₂.cons (.shr hτ_borrows) (List.Forall₂.cons htm₁ .nil)
      · rw [hcb_params]
        simp only [refcellBorrowCbSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          List.map, List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, llbcShrLeaves]
        exact List.Forall₂.cons ⟨rfl, rfl, hshr_sym_z, hshr_sz⟩ hshr_env
    isplitl [Hown_env]
    · rw [List.zip_cons_cons, List.zip_cons_cons, List.zip_nil_left,
        (BigSepL.bigSepL_cons).to_eq, (BigSepL.bigSepL_cons).to_eq,
        (BigSepL.bigSepL_nil).to_eq, (_root_.Iris.BI.sep_emp).to_eq]
      dsimp only [Prod.fst, Prod.snd]
      isplitl []
      · isplitl []
        · ipureintro; rfl
        · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
          isplitl []
          · iexists (a_r.shift 1)
            isplitl []
            · iexact Haddr_v
            · ipureintro; rfl
          · ipureintro; trivial
      · isplitl []
        · ipureintro; exact his_env
        · iexact Hown_env
    isplitl [Hshr_N_cb Htoks_env]
    · dsimp only [List.map, rawShrTokBag, rawShrTok]
      isplitl [Hshr_N_cb]
      · iexists (a_r.shift 1)
        isplitl [Hshr_N_cb]
        · unfold shrLoanTokFrac
          iexists (a_r.shift 1); iframe Haddr_v Hshr_N_cb
        · iexact Haddr_v
      · iexact Htoks_env
    · iintro !>
      dsimp only [wpMWith, i_cb]
      rw [hms_eq, ← wpWith_bind_eq, toDataVal_dataToEraseTy]
      iexact Hwp_cb
  ihave Hcb_wp : WP (Expr.call cbName (EctxItem.valExprs [[.ptr (a_r.shift 1)], vs_env]))
      @ st; E {{ w, LLBC.Iris.LLBCThread γt ∗ funSpecPost γt E i_cb w }} $$ [Hcb_lwp Hth]
  · irevert Hcb_lwp; unfold LLBC.Iris.LWP; iintro Hcb_lwp; iapply Hcb_lwp $$ Hth
  iapply (wp_wand
    (Φ := fun w => iprop(LLBC.Iris.LLBCThread γt ∗ funSpecPost γt E i_cb w))) $$ Hcb_wp
  iintro %w ⟨Hth', Hw⟩
  cases w with
  | eff eff =>
    cases eff with
    | panic =>
      dsimp only [funSpecPost]
      rw [show (Expr.val (RtVal.val [PL.Cell.ptr ⟨retBlock, 0⟩])).store (Expr.val (RtVal.eff .panic)) =
          (EctxItem.storeR (Expr.val (RtVal.val [PL.Cell.ptr ⟨retBlock, 0⟩]))).fillItem
            (Expr.val (RtVal.eff .panic)) from rfl]
      iapply (wp_bubble_eff (Ki := .storeR (.val (.val [.ptr ⟨retBlock, 0⟩]))) rfl)
      iintro !>
      iapply wp_callWrap_panic
      iintro !>
      dsimp only
      isplitl [Hth']
      · iexact Hth'
      · iexact Hw
    | _ =>
      irevert Hw; dsimp only [funSpecPost]; iintro Hw
      iexfalso; iexact Hw
  | val vs_ret =>
      have hmut_cb : cbDecl.hasMutSignature = Bool.false := by
        have hτ_nb : (toSymbolicTy τ).hasMutBorrows = Bool.false :=
          hasMutBorrows_eq_false_of_hasBorrows_false hτ_borrows
        unfold LLBCSharp.FunDecl.hasMutSignature
        rw [hcb_emitBack, hcb_params, hcb_retTy]
        simp [refcellBorrowCbSigOf, LLBC.FunSig.toSymbolicStub,
          toSymbolicTy, LLBCSharp.Ty.hasMutBorrows, hτ_nb, hnb_env, hnb_ret]
      irevert Hw
      dsimp only [funSpecPost, i_cb]
      rw [hcb_emitBack, Bool.not_false, hmut_cb, hcb_params, hcb_retTy, hcb_regions]
      dsimp only [refcellBorrowCbSigOf, LLBC.FunSig.toSymbolicStub, List.map, toSymbolicTy]
      simp only [Bool.false_eq_true, ↓reduceIte, List.zip_cons_cons]
      iintro ⟨%v_ret_llbc, %hv_ret, %backHVs_cb, %shrRets_cb,
        ⟨%hlen_ret, %his_ret, %hloan_ret, %hsz_ret, %htm_ret, %hlen_backs_cb, %hshr_ret⟩,
        Hown_ret, Htoks_ret, HΨ_cb, Habs_cb⟩
      have hne_ret : vs_ret ≠ [] := by
        have := τ_ret.sizeof_pos
        intro h; subst h; simp only [toSymbolicTy_sizeof_eq, List.length_nil] at hlen_ret
        omega
      have hne_bot_ret : List.replicate τ_ret.sizeof PL.Cell.bot ≠ [] := by
        have := τ_ret.sizeof_pos
        intro h; have h0 := congrArg List.length h; simp at h0; omega
      have hlen_bot_ret : vs_ret.length = (List.replicate τ_ret.sizeof PL.Cell.bot).length := by
        simpa [toSymbolicTy_sizeof_eq] using hlen_ret
      have hlen_ret' : vs_ret.length = τ_ret.sizeof := by
        simpa [toSymbolicTy_sizeof_eq] using hlen_ret
      have hno0_shr_ret : ∀ x ∈ shrRets_cb, x.1 ≠ 0 :=
        shrTokMatch_not_region_of_symTyHasRegion_false hno0_ret htm_ret hshr_ret
      obtain ⟨r_ret, hof_ret⟩ := ofDataVal_exists_of_tyMatchesLLBC htm_ret hshr_ret
      -- Extract `ConcreteAbsInterpG` at region `0` to reclaim `rawShrTok` for `ℓ_v`
      icases BigSepL.bigSepL_cons.mp $$ Habs_cb with ⟨Habs0, Habs_tail⟩
      have hloans0 : llbcLoansAt 0 (toSymbolicTy τ_ret) v_ret_llbc = [] :=
        llbcLoansAt_eq_nil_of_hasMutBorrows_false hnb_ret v_ret_llbc
      have hloans_arg0 : llbcLoansAt 0 (.ref 0 (toSymbolicTy τ)) (.borrowShr ℓ_v) = [] := rfl
      have hloans_env0 : llbcLoansAt 0 (toSymbolicTy τ_env) v_env = [] :=
        llbcLoansAt_eq_nil_of_hasMutBorrows_false hnb_env v_env
      have hshrIn0 : shrTokAt 0 shrRets_cb = [] := shrTokAt_eq_nil_of_forall hno0_shr_ret
      have hshrOut0 : shrTokAt 0 ((0, ℓ_v, F_cb, u_shr) :: shr_env) =
          [(ℓ_v, F_cb.toShrFrac, u_shr)] := by
        rw [shrTokAt_cons_eq (x := (0, ℓ_v, F_cb, u_shr)) rfl, shrTokAt_eq_nil_of_forall hno0_shr_env]
      irevert Habs0
      simp only [hloans0, List.zip_nil_left, List.flatMap_cons,
        List.flatMap_nil, hloans_arg0, hloans_env0, List.append_nil, hshrIn0, hshrOut0]
      dsimp only [ConcreteAbsInterpG]
      iintro H_abs0
      ihave Hshr_rel0 :
          (⌜true = true⌝ -∗
            rawShrTokBag γt [] ={E}=∗ rawShrTokBag γt [(ℓ_v, F_cb.toShrFrac, u_shr)]) $$ [H_abs0]
      · iapply _root_.Iris.BI.and_elim_l; iexact H_abs0
      -- Run `store` of `vs_ret` into `retBlock` (`wp_store`)
      iapply (wp_store hne_bot_ret hlen_bot_ret) $$ Hret_sl
      iintro !> Hret_sl'
      dsimp only
      iintro !>
      -- Step into `rest_exit`: unpack `HΨ_cb` and recover `I_T.shr` for `ℓ_v` + `borrow_exit`
      iapply _root_.Iris.fupd_wp
      imod HΨ_cb with Hwp_exit
      irevert Hwp_exit
      rw [hof_ret]
      dsimp only [SpecE.call]
      rw [wpWith_bind_eq]
      iintro Hwp_exit
      imod (wpWith_refcell_unpack hm'
          { domain := "refcell", op := "borrow_exit",
            args := [.adt "RefCell" (.nat rcid), .int (depth : Int)],
            extra := some (1, .bot τ), ret := .data .unit } rfl _
          { Idx := Nat × LLBCSharp.DataVal
            Pre := fun ⟨depth_after, hv⟩ => iprop(⌜(depth_after : Int) = (depth : Int)⌝ ∗
              refCellModel rcid (1 : _root_.Iris.Qp).half (hv, depth_after + 1))
            Post := fun ⟨depth_after, hv⟩ _ =>
              refCellModel rcid (1 : _root_.Iris.Qp).half (hv, depth_after) }
          rfl) $$ Hwp_exit with ⟨%idx_exit, ⟨%hdep_eq, Hm_exit_arg⟩, Hpost_exit⟩
      rcases idx_exit with ⟨depth_after, hv_exit⟩
      have hda : depth_after = depth := by omega
      subst depth_after
      ihave Hshr_v_back :
          (|={E}=> rawShrTokBag γt [(ℓ_v, F_cb.toShrFrac, u_shr)]) $$ [Hshr_rel0]
      · iapply Hshr_rel0 $$ [//]
        simp only [rawShrTokBag]; ipureintro; trivial
      imod Hshr_v_back with Hshr_v_back
      irevert Hshr_v_back
      simp only [rawShrTokBag, rawShrTok, shrLoanTokFrac]
      iintro ⟨⟨%a_v', ⟨%a_v'', #Haddr_v', Hshr_N_cb'⟩, _⟩, _⟩
      icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr_v Haddr_v' with %ha_v_eq
      subst ha_v_eq
      icases (shrValCellsN_const_iff hshr_sym).mpr $$ Hshr_N_cb' with Hshr_cells_cb'
      icases (LLBC.Iris.evalTySem_shr_iff_shrValCells hplain_shr).mpr $$ Hshr_cells_cb' with HI_shr_cb'
      -- Open `NaCInv` BEFORE `wp_load_cell Hbr_c'` in `flag := (*r)[0]` to strip `▷ P_refcell`!
      ihave Hona' : LLBC.Iris.NaCInv.own (GF := GF) γ_na (q_r.half + q_r.half) $$ [Hona]
      · rw [_root_.Iris.Qp.half_add_half]; iexact Hona
      icases (Fractional.fractional (Φ := fun q => LLBC.Iris.NaCInv.own (GF := GF) γ_na q)
          q_r.half q_r.half).mp $$ Hona' with ⟨Hona1, Hona2⟩
      irevert Hth'
      unfold LLBC.Iris.LLBCThread
      iintro ⟨%Ω', %hΩ'_wf, Hloc', Hcells', HnaPool'⟩
      imod (LLBC.Iris.NaCInv.acc (CoPset.subseteq_trans (unsyncN_rcid_sub_syncN rcid) hsub)
          (CoPset.subseteq_top)) $$ Hna Hona1 HnaPool' with ⟨Hlat, HnaPool_open, Hclose_na⟩
      imodintro
      iapply wp_seq
      have hb_ex0 :
          Expr.store (.val (.val [.ptr ⟨b_flag, 0⟩]))
            (.load (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0) 1) =
          (EctxItem.storeR (.val (.val [.ptr ⟨b_flag, 0⟩]))).fillItem
            (.load (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0) 1) := rfl
      rw [hb_ex0]
      iapply (wp_bind_fillItem (.storeR (.val (.val [.ptr ⟨b_flag, 0⟩]))))
      have hb_ex1 :
          Expr.load (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0) 1 =
          (EctxItem.load 1).fillItem (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0) := rfl
      rw [hb_ex1]
      iapply (wp_bind_fillItem (.load 1))
      have hb_ex2 :
          Expr.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0 =
          (EctxItem.proj 0).fillItem (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) := rfl
      rw [hb_ex2]
      iapply (wp_bind_fillItem (.proj 0))
      iapply wp_load_cell $$ Hbr_c'
      iintro !> Hbr_c''
      iapply _root_.Iris.fupd_wp
      irevert Hlat
      unfold P_refcell
      iintro Hlat
      icases Hlat with (Hidle | Hmut | Hread)
      · icases Hidle with ⟨%v_i, %hv_i, %q_i, -, -, -, Hmauth_i, -⟩
        icases refCellModel_agree $$ Hm_exit_arg Hmauth_i with %hbad
        injection hbad with _ hbad_z
        exact absurd hbad_z (by omega)
      · icases Hmut with ⟨%hv_m, -, -, Hmauth_m, -⟩
        icases refCellModel_agree $$ Hm_exit_arg Hmauth_m with %hbad
        injection hbad with _ hbad_z
        exact absurd hbad_z (by omega)
      · letI : Inhabited _root_.Iris.Qp := ⟨1⟩
        letI : Inhabited LLBC.Val := ⟨.lit (.int 0)⟩
        letI : Inhabited LLBCSharp.DataVal := ⟨.unit⟩
        icases Hread with ⟨%guards, Hread⟩
        icases Hread with ⟨%sg, Hread⟩
        icases Hread with ⟨%q_rem, Hread⟩
        icases Hread with ⟨%q_fp, Hread⟩
        icases Hread with ⟨%u_shr_inv, Hread⟩
        icases Hread with ⟨%hv_inv, ⟨%hnd, %hne_g, %hsum, %hq_tot, %hplain_inv⟩,
          Hff_inv, HI_shr_inv, Hrd_inv, Hmauth_inv, Hof_inv, Hpk_inv, Hfv_none, Hpkv_half, Hov_half⟩
        icases refCellModel_agree $$ Hm_exit_arg Hmauth_inv with %heq_ex
        injection heq_ex with hhv_ex hdep_ex
        subst hhv_ex
        have hlen_g : guards.length = depth + 1 := by omega
        icases _root_.Iris.ghost_map_lookup $$ Hrd_inv Hreader with %hlook_g
        have hmem_pair := (guardsToMap_get?_iff u_shr_inv guards hnd g_new (q_cb, u_shr)).mp hlook_g
        have hmem_g : (g_new, q_cb) ∈ guards := hmem_pair.1
        have hu_eq : u_shr = u_shr_inv := hmem_pair.2
        subst hu_eq
        imod (_root_.Iris.ghost_map_delete (K := Nat) (V := _root_.Iris.Qp × LLBC.Val) g_new) $$
          Hrd_inv Hreader with Hrd_del
        irevert Hrd_del
        rw [guardsToMap_delete_eq u_shr guards hnd g_new]
        iintro Hrd_del
        cases depth with
        | zero =>
          have hq_cb_half : q_cb = (1 : _root_.Iris.Qp).half := hq_zero rfl
          subst hq_cb_half
          simp only [↓reduceIte]
          icases Hexit_tok with ⟨Hpk_g, Hof_g, Hov_g⟩
          icases refCellPark_agree $$ Hpk_inv Hpk_g with ⟨⟨_, %hq_fp_eq⟩, Hpk_inv, Hpk_g⟩
          subst hq_fp_eq
          have hsg_cases := qSumGuards_erase hnd hmem_g hsum
          have hnil_flt : guards.filter (fun p => p.1 != g_new) = [] ∧ sg = (1 : _root_.Iris.Qp).half := by
            rcases hsg_cases with h | ⟨sg', hne', -, -⟩
            · exact h
            · exfalso
              have hlen_flt := length_filter_erase_of_nodup guards hnd hmem_g
              have : (guards.filter (fun p => p.1 != g_new)).length = 0 := by omega
              exact hne' (List.length_eq_zero_iff.mp this)
          rcases hnil_flt with ⟨hflt_nil, hsg_val⟩
          subst hsg_val
          irevert Hrd_del
          rw [hflt_nil]
          iintro Hrd_del
          have hq_rem_half : q_rem = (1 : _root_.Iris.Qp).half := by
            apply Subtype.ext
            have hv1 : q_rem.val + ((1 : _root_.Iris.Qp).half).val = 1 :=
              congrArg (fun x : _root_.Iris.Qp => x.val) hq_tot
            have hv2 : ((1 : _root_.Iris.Qp).half).val + ((1 : _root_.Iris.Qp).half).val = 1 :=
              congrArg (fun x : _root_.Iris.Qp => x.val) (_root_.Iris.Qp.half_add_half 1)
            grind
          subst hq_rem_half
          ihave HI_shr_1 : (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ).shr γt 1
              (a_r.shift 1) u_shr $$ [HI_shr_inv HI_shr_cb']
          · have hfr :
                ((LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ).shr γt
                    (1 : _root_.Iris.Qp).half (a_r.shift 1) u_shr ∗
                  (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ).shr γt
                    (1 : _root_.Iris.Qp).half (a_r.shift 1) u_shr) ⊢
                (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ).shr γt 1 (a_r.shift 1) u_shr := by
              have hc := ((LLBC.Iris.evalTySem (hlc := hlc) (GF := GF)
                (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ).fractional_shr γt (a_r.shift 1) u_shr).fractional
                (1 : _root_.Iris.Qp).half (1 : _root_.Iris.Qp).half |>.mpr
              rw [_root_.Iris.Qp.half_add_half] at hc
              exact hc
            iapply hfr
            iframe HI_shr_inv HI_shr_cb'
          imod ((LLBC.Iris.evalTySem LLBC.Iris.LLBCGS.adtEnv τ).unshare hsub) $$ HI_shr_1 with
            ⟨%v_own, %vs_new, ⟨%hrel_new, %his_new, %hloan_new, %hnoShr_new⟩, Hsl_v_new, HI_new⟩
          have hplain_new : LLBC.OwnPlainValTyLLBC τ v_own hv_exit :=
            (LLBC.ShareRel.ownPlainValTy_iff_shrPlainValTy hrel_new).mpr hplain_inv
          icases (_root_.Iris.BI.persistent_entails_left
              ((LLBC.Iris.evalTySem LLBC.Iris.LLBCGS.adtEnv τ).own_wf γt v_own vs_new)) $$ HI_new with
            ⟨HI_new, ⟨%hlen_vs_new, _⟩⟩
          have hlen_vs_new' : vs_new.length = τ.sizeof :=
            hlen_vs_new.trans hplain_new.sizeof_eq
          imod (LLBC.Iris.pcell_checkin
              (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN cid_v) hsub)
              (vs' := vs_new)) $$ Hcv [] Hsl_v_new Hfv_none Hpkv_half Hov_half with
            ⟨Hfv_new, Hov_1⟩
          · ipureintro; exact hlen_vs_new'
          ihave Hpk_full : refCellPark (GF := GF) γ_pk 1 q_r.half $$ [Hpk_inv Hpk_g]
          · have hc := refCellPark_combine (GF := GF) (γ_pk := γ_pk)
              (q_f1 := (1 : _root_.Iris.Qp).half) (q_f2 := (1 : _root_.Iris.Qp).half) (q_p := q_r.half)
            rw [_root_.Iris.Qp.half_add_half] at hc
            iapply hc; iframe Hpk_inv Hpk_g
          ihave Hov_full : _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_v q_r $$ [Hov_1 Hov_g]
          · have hc := (Fractional.fractional (Φ := fun q => _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_v q)
                q_r.half q_r.half).mpr
            rw [_root_.Iris.Qp.half_add_half] at hc
            iapply hc; iframe Hov_1 Hov_g
          imod (LLBC.Iris.pcell_checkout
              (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN cid_f) hsub)) $$
              Hcf Hof_inv Hff_inv with ⟨%_, Hsl_f, Hff_none, Hpkf_half, Hof_half⟩
          have hlen_g1 : (guards.length : Int) = 1 := by omega
          irevert Hsl_f; rw [hlen_g1]; iintro Hsl_f
          imodintro
          icases (pointsToSlice_singleton a_r (.own 1) (.lit (.int 1))).mp $$ Hsl_f with Har_c
          dsimp only [EctxItem.fillItem]
          iapply wp_proj
          iintro !>
          rw [show a_r.shift 0 = a_r by cases a_r; rfl]
          iapply wp_load_cell $$ Har_c
          iintro !> Har_c'
          iapply wp_store_cell $$ Hbf
          iintro !> Hbf'
          iintro !>
          iapply (wp_refcell_with_borrow_dec_from_sub 1) $$ Hbr_c'' Har_c' Hbf' Hbn
          iintro Hbr_c''' Hsl_f' Hbf'' Hbn'
          ihave Hbr_sl''' : (⟨b_r, 0⟩ ↦slice [.ptr a_r]) $$ [Hbr_c''']
          · iapply (pointsToSlice_singleton ⟨b_r, 0⟩ (.own 1) (.ptr a_r)).mpr; iexact Hbr_c'''
          ihave Hbf_sl'' : (⟨b_flag, 0⟩ ↦slice [.lit (.int 1)]) $$ [Hbf'']
          · iapply (pointsToSlice_singleton ⟨b_flag, 0⟩ (.own 1) (.lit (.int 1))).mpr; iexact Hbf''
          ihave Hbc_sl : (⟨b_cond, 0⟩ ↦slice [c_cond]) $$ [Hbc]
          · iapply (pointsToSlice_singleton ⟨b_cond, 0⟩ (.own 1) c_cond).mpr; iexact Hbc
          ihave Hbp_sl'' : (⟨b_ptrv, 0⟩ ↦slice [.ptr (a_r.shift 1)]) $$ [Hbp'']
          · iapply (pointsToSlice_singleton ⟨b_ptrv, 0⟩ (.own 1) (.ptr (a_r.shift 1))).mpr; iexact Hbp''
          irevert Hbn'; rw [show (1 : Int) - 1 = 0 by decide]; iintro Hbn'
          ihave Hbn_sl' : (⟨b_nflag, 0⟩ ↦slice [.lit (.int 0)]) $$ [Hbn']
          · iapply (pointsToSlice_singleton ⟨b_nflag, 0⟩ (.own 1) (.lit (.int 0))).mpr; iexact Hbn'
          irevert Henv_sz; rw [← hlen_env]; iintro Henv_sz
          iapply _root_.Iris.wp_fupd
          iapply (wp_callWrap_ret
            [(b_r, [.ptr a_r]), (b_env, vs_env), (b_flag, [.lit (.int 1)]),
              (b_cond, [c_cond]), (b_ptrv, [.ptr (a_r.shift 1)]), (b_nflag, [.lit (.int 0)])]
            (localBlocks := [b_r, b_env, b_flag, b_cond, b_ptrv, b_nflag])
            (retSz := τ_ret.sizeof) (v_ret := vs_ret) rfl hlen_ret') $$
            [Hbr_sz Hbr_sl''' Henv_sz Henv_sl' Hbf_sz Hbf_sl'' Hbc_sz Hbc_sl Hbp_sz Hbp_sl'' Hbn_sz Hbn_sl']
            Hret_sz Hret_sl'
          · dsimp only [ownBlocks]
            iframe Hbr_sz Hbr_sl''' Henv_sz Henv_sl' Hbf_sz Hbf_sl'' Hbc_sz Hbc_sl Hbp_sz Hbp_sl'' Hbn_sz Hbn_sl'
          iintro !>
          imod (LLBC.Iris.pcell_checkin
              (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN cid_f) hsub)
              (vs' := [.lit (.int 0)])) $$ Hcf [] Hsl_f' Hff_none Hpkf_half Hof_half with
            ⟨Hff_new, Hof1'⟩
          · ipureintro; rfl
          ihave Hof_full' : _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_f q_r $$ [Hof1' Hof_g]
          · have hc := (Fractional.fractional (Φ := fun q => _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_f q)
                q_r.half q_r.half).mpr
            rw [_root_.Iris.Qp.half_add_half] at hc
            iapply hc; iframe Hof1' Hof_g
          imod (refCellModel_update (_root_.Iris.Qp.half_add_half 1) (hv_exit, 0)) $$
              Hm_exit_arg Hmauth_inv with ⟨Hm_ret, Hmauth_new⟩
          ispecialize Hpost_exit $$ %() [Hm_ret]
          · iexact Hm_ret
          imod Hpost_exit with Hwp_ret
          irevert Hwp_ret
          rw [wpWith_ret]
          iintro HΨ_fin
          imod Hclose_na $$ [Hff_new Hfv_new HI_new Hmauth_new Hrd_del Hpk_full HnaPool_open] with
            ⟨Hona1', HnaPool_fin⟩
          · iframe HnaPool_open
            inext
            ileft
            iexists v_own, hv_exit, q_r.half
            isplitl []; · ipureintro; exact hplain_new
            isplitl [Hff_new]; · iexact Hff_new
            isplitl [Hfv_new HI_new]
            · unfold cellInnerPerm; iexists vs_new; iframe Hfv_new HI_new
            isplitl [Hmauth_new]; · iexact Hmauth_new
            isplitl [Hrd_del]; · dsimp only [guardsToMap]; iexact Hrd_del
            · iexact Hpk_full
          ihave Hona_full : LLBC.Iris.NaCInv.own (GF := GF) γ_na q_r $$ [Hona1' Hona2]
          · have hc := (Fractional.fractional (Φ := fun q => LLBC.Iris.NaCInv.own (GF := GF) γ_na q)
                q_r.half q_r.half).mpr
            rw [_root_.Iris.Qp.half_add_half] at hc
            iapply hc; iframe Hona1' Hona2
          ihave Hshr_r_back : LLBC.Iris.shrLoanTok (GF := GF) γt ℓ_r q_r u_r $$
              [Hof_full' Hov_full Hona_full]
          · unfold LLBC.Iris.shrLoanTok
            iexists a_r; iframe Haddr_r
            rw [hu_r_eq]
            dsimp only [LLBC.Iris.shrValCells]
            rw [hrc_adt τ]
            dsimp only [refCellSemAdtEntry]
            unfold refCellAdtShr P_refcell
            iexists rcid, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_na, cid_f, cid_v
            isplitl []
            · ipureintro; refine ⟨rfl, haux_r_eq, fun h => ?_⟩
              exact @LLBC.Iris.evalTySem_send hlc GF _ τ h
            iframe Hcf Hof_full' Hcv Hov_full Hna Hona_full
          ihave Hraw_r : rawShrTok (GF := GF) γt ℓ_r F_r.toShrFrac u_r $$ [Hrest_r Hshr_r_back]
          · unfold rawShrTok shrLoanTokFrac; iapply Hrest_r $$ Hshr_r_back
          imod HΨ_fin with HΨ_fin
          ihave HΨ_fin' : i.Ψ_itree
              (wrapReturnData (refcellWithBorrowSigOf τ τ_env τ_ret rs_env name).toSymbolicStub
                (cast h_ret r_ret)) $$ [HΨ_fin]
          · dsimp only [LLBC.FunSig.toSymbolicStub]; iexact HΨ_fin
          imodintro
          isplitl [Hloc' Hcells' HnaPool_fin]
          · iexists Ω'; isplitl []; · ipureintro; exact hΩ'_wf
            · iframe Hloc' Hcells' HnaPool_fin
          have hpack := refcell_with_borrow_pack_post (γt := γt) (E := E) τ τ_env τ_ret rs_env hnb_env hnb_ret
              hno0_env hno0_ret hrs_nd name hi_fd h_ret hshr_eq harg_llbc_eq
              hno0_shr_env ℓ_v F_cb u_shr vs_ret v_ret_llbc hv_ret shrRets_cb
              hlen_ret' his_ret hloan_ret hsz_ret htm_ret hshr_ret hno0_shr_ret r_ret hof_ret
          dsimp only [funSpecPost, ConcreteAbsInterpG] at hpack
          dsimp only
          iapply hpack $$ Hraw_r Hown_ret Htoks_ret HΨ_fin' Habs_tail
        | succ d =>
          have hne_d1 : (d + 1 = 0) = False := by simp
          irevert Hexit_tok
          simp only [hne_d1, ↓reduceIte]
          iintro ⟨Hof_g, Hov_g⟩
          have hsg_cases := qSumGuards_erase hnd hmem_g hsum
          obtain ⟨sg', hne', hsum', hsg_eq⟩ :
              ∃ sg', guards.filter (fun p => p.1 != g_new) ≠ [] ∧
                qSumGuards (guards.filter (fun p => p.1 != g_new)) = some sg' ∧ sg = q_cb + sg' := by
            rcases hsg_cases with ⟨h_nil, -⟩ | hres
            · exfalso
              have hlen_flt := length_filter_erase_of_nodup guards hnd hmem_g
              rw [h_nil, List.length_nil] at hlen_flt; omega
            · exact hres
          have hq_tot' : (q_rem + q_cb) + sg' = 1 := by
            apply Subtype.ext
            have h1 := congrArg (fun x : _root_.Iris.Qp => x.val) hq_tot
            have h2 := congrArg (fun x : _root_.Iris.Qp => x.val) hsg_eq
            change q_rem.val + sg.val = 1 at h1
            change sg.val = q_cb.val + sg'.val at h2
            change (q_rem.val + q_cb.val) + sg'.val = 1
            grind
          have hlen_flt_eq : ((guards.filter (fun p => p.1 != g_new)).length : Int) = (d + 1 : Int) := by
            have hlen_flt := length_filter_erase_of_nodup guards hnd hmem_g
            omega
          ihave HI_shr' : (LLBC.Iris.evalTySem LLBC.Iris.LLBCGS.adtEnv τ).shr γt (q_rem + q_cb)
              (a_r.shift 1) u_shr $$ [HI_shr_inv HI_shr_cb']
          · iapply ((LLBC.Iris.evalTySem LLBC.Iris.LLBCGS.adtEnv τ).fractional_shr γt
              (a_r.shift 1) u_shr).fractional q_rem q_cb |>.mpr
            iframe HI_shr_inv HI_shr_cb'
          ihave Hof_g' : _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_f (q_r.half + q_r.half) $$ [Hof_g]
          · rw [_root_.Iris.Qp.half_add_half]; iexact Hof_g
          icases (Fractional.fractional (Φ := fun q => _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_f q)
              q_r.half q_r.half).mp $$ Hof_g' with ⟨Hof1, Hof2⟩
          imod (LLBC.Iris.pcell_checkout
              (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN cid_f) hsub)) $$
              Hcf Hof1 Hff_inv with ⟨%_, Hsl_f, Hff_none, Hpkf_half, Hof_half⟩
          have hlen_gd2 : (guards.length : Int) = ((d : Int) + 2) := by omega
          irevert Hsl_f; rw [hlen_gd2]; iintro Hsl_f
          imodintro
          icases (pointsToSlice_singleton a_r (.own 1) (.lit (.int ((d : Int) + 2)))).mp $$ Hsl_f with Har_c
          dsimp only [EctxItem.fillItem]
          iapply wp_proj
          iintro !>
          rw [show a_r.shift 0 = a_r by cases a_r; rfl]
          iapply wp_load_cell $$ Har_c
          iintro !> Har_c'
          iapply wp_store_cell $$ Hbf
          iintro !> Hbf'
          iintro !>
          iapply (wp_refcell_with_borrow_dec_from_sub ((d : Int) + 2)) $$ Hbr_c'' Har_c' Hbf' Hbn
          iintro Hbr_c''' Hsl_f' Hbf'' Hbn'
          ihave Hbr_sl''' : (⟨b_r, 0⟩ ↦slice [.ptr a_r]) $$ [Hbr_c''']
          · iapply (pointsToSlice_singleton ⟨b_r, 0⟩ (.own 1) (.ptr a_r)).mpr; iexact Hbr_c'''
          ihave Hbf_sl'' : (⟨b_flag, 0⟩ ↦slice [.lit (.int ((d : Int) + 2))]) $$ [Hbf'']
          · iapply (pointsToSlice_singleton ⟨b_flag, 0⟩ (.own 1) (.lit (.int ((d : Int) + 2)))).mpr; iexact Hbf''
          ihave Hbc_sl : (⟨b_cond, 0⟩ ↦slice [c_cond]) $$ [Hbc]
          · iapply (pointsToSlice_singleton ⟨b_cond, 0⟩ (.own 1) c_cond).mpr; iexact Hbc
          ihave Hbp_sl'' : (⟨b_ptrv, 0⟩ ↦slice [.ptr (a_r.shift 1)]) $$ [Hbp'']
          · iapply (pointsToSlice_singleton ⟨b_ptrv, 0⟩ (.own 1) (.ptr (a_r.shift 1))).mpr; iexact Hbp''
          ihave Hbn_sl' : (⟨b_nflag, 0⟩ ↦slice [.lit (.int (((d : Int) + 2) - 1))]) $$ [Hbn']
          · iapply (pointsToSlice_singleton ⟨b_nflag, 0⟩ (.own 1) (.lit (.int (((d : Int) + 2) - 1)))).mpr; iexact Hbn'
          irevert Henv_sz; rw [← hlen_env]; iintro Henv_sz
          iapply _root_.Iris.wp_fupd
          iapply (wp_callWrap_ret
            [(b_r, [.ptr a_r]), (b_env, vs_env), (b_flag, [.lit (.int ((d : Int) + 2))]),
              (b_cond, [c_cond]), (b_ptrv, [.ptr (a_r.shift 1)]), (b_nflag, [.lit (.int (((d : Int) + 2) - 1))])]
            (localBlocks := [b_r, b_env, b_flag, b_cond, b_ptrv, b_nflag])
            (retSz := τ_ret.sizeof) (v_ret := vs_ret) rfl hlen_ret') $$
            [Hbr_sz Hbr_sl''' Henv_sz Henv_sl' Hbf_sz Hbf_sl'' Hbc_sz Hbc_sl Hbp_sz Hbp_sl'' Hbn_sz Hbn_sl']
            Hret_sz Hret_sl'
          · dsimp only [ownBlocks]
            iframe Hbr_sz Hbr_sl''' Henv_sz Henv_sl' Hbf_sz Hbf_sl'' Hbc_sz Hbc_sl Hbp_sz Hbp_sl'' Hbn_sz Hbn_sl'
          iintro !>
          have hsub_eq : ((d : Int) + 2) - 1 = ((guards.filter (fun p => p.1 != g_new)).length : Int) := by
            omega
          irevert Hsl_f'; rw [hsub_eq]; iintro Hsl_f'
          imod (LLBC.Iris.pcell_checkin
              (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN cid_f) hsub)
              (vs' := [.lit (.int (guards.filter (fun p => p.1 != g_new)).length)])) $$
              Hcf [] Hsl_f' Hff_none Hpkf_half Hof_half with ⟨Hff_new, Hof1'⟩
          · ipureintro; rfl
          ihave Hof_full' : _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_f q_r $$ [Hof1' Hof2]
          · have hc := (Fractional.fractional (Φ := fun q => _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_f q)
                q_r.half q_r.half).mpr
            rw [_root_.Iris.Qp.half_add_half] at hc
            iapply hc; iframe Hof1' Hof2
          imod (refCellModel_update (_root_.Iris.Qp.half_add_half 1) (hv_exit, ((d + 1 : Nat) : Int))) $$
              Hm_exit_arg Hmauth_inv with ⟨Hm_ret, Hmauth_new⟩
          ispecialize Hpost_exit $$ %() [Hm_ret]
          · iexact Hm_ret
          imod Hpost_exit with Hwp_ret
          irevert Hwp_ret
          rw [wpWith_ret]
          iintro HΨ_fin
          have hflt_m : ((d + 1 : Nat) : Int) = ((guards.filter (fun p => p.1 != g_new)).length : Int) := by
            omega
          irevert Hmauth_new; rw [hflt_m]; iintro Hmauth_new
          imod Hclose_na $$ [Hff_new HI_shr' Hrd_del Hmauth_new Hof_inv Hpk_inv
              Hfv_none Hpkv_half Hov_half HnaPool_open] with ⟨Hona1', HnaPool_fin⟩
          · iframe HnaPool_open
            inext
            iright; iright
            iexists (guards.filter (fun p => p.1 != g_new)), sg', (q_rem + q_cb), q_fp, u_shr, hv_exit
            isplitl []
            · ipureintro; exact ⟨nodup_map_fst_filter guards g_new hnd, hne', hsum', hq_tot', hplain_inv⟩
            iframe Hff_new HI_shr' Hrd_del Hmauth_new Hof_inv Hpk_inv Hfv_none Hpkv_half Hov_half
          ihave Hona_full : LLBC.Iris.NaCInv.own (GF := GF) γ_na q_r $$ [Hona1' Hona2]
          · have hc := (Fractional.fractional (Φ := fun q => LLBC.Iris.NaCInv.own (GF := GF) γ_na q)
                q_r.half q_r.half).mpr
            rw [_root_.Iris.Qp.half_add_half] at hc
            iapply hc; iframe Hona1' Hona2
          ihave Hshr_r_back : LLBC.Iris.shrLoanTok (GF := GF) γt ℓ_r q_r u_r $$
              [Hof_full' Hov_g Hona_full]
          · unfold LLBC.Iris.shrLoanTok
            iexists a_r; iframe Haddr_r
            rw [hu_r_eq]
            dsimp only [LLBC.Iris.shrValCells]
            rw [hrc_adt τ]
            dsimp only [refCellSemAdtEntry]
            unfold refCellAdtShr P_refcell
            iexists rcid, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_na, cid_f, cid_v
            isplitl []
            · ipureintro; refine ⟨rfl, haux_r_eq, fun h => ?_⟩
              exact @LLBC.Iris.evalTySem_send hlc GF _ τ h
            iframe Hcf Hof_full' Hcv Hov_g Hna Hona_full
          ihave Hraw_r : rawShrTok (GF := GF) γt ℓ_r F_r.toShrFrac u_r $$ [Hrest_r Hshr_r_back]
          · unfold rawShrTok shrLoanTokFrac; iapply Hrest_r $$ Hshr_r_back
          imod HΨ_fin with HΨ_fin
          ihave HΨ_fin' : i.Ψ_itree
              (wrapReturnData (refcellWithBorrowSigOf τ τ_env τ_ret rs_env name).toSymbolicStub
                (cast h_ret r_ret)) $$ [HΨ_fin]
          · dsimp only [LLBC.FunSig.toSymbolicStub]; iexact HΨ_fin
          imodintro
          isplitl [Hloc' Hcells' HnaPool_fin]
          · iexists Ω'; isplitl []; · ipureintro; exact hΩ'_wf
            · iframe Hloc' Hcells' HnaPool_fin
          have hpack := refcell_with_borrow_pack_post (γt := γt) (E := E) τ τ_env τ_ret rs_env hnb_env hnb_ret
              hno0_env hno0_ret hrs_nd name hi_fd h_ret hshr_eq harg_llbc_eq
              hno0_shr_env ℓ_v F_cb u_shr vs_ret v_ret_llbc hv_ret shrRets_cb
              hlen_ret' his_ret hloan_ret hsz_ret htm_ret hshr_ret hno0_shr_ret r_ret hof_ret
          dsimp only [funSpecPost, ConcreteAbsInterpG] at hpack
          dsimp only
          iapply hpack $$ Hraw_r Hown_ret Htoks_ret HΨ_fin' Habs_tail

theorem refcellWithBorrow_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [RefCellRcGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (τ τ_env τ_ret : LLBC.Ty) (rs_env : List LLBC.RegionVar)
    (hnb_τ : (toSymbolicTy τ).hasBorrows = Bool.false)
    (hnb_env : (toSymbolicTy τ_env).hasMutBorrows = Bool.false)
    (hnb_ret : (toSymbolicTy τ_ret).hasMutBorrows = Bool.false)
    (hno0_env : symTyHasRegion 0 (toSymbolicTy τ_env) = Bool.false)
    (hno0_ret : symTyHasRegion 0 (toSymbolicTy τ_ret) = Bool.false)
    (hrs_nd : (0 :: rs_env).Nodup)
    {cbSem : LLBCSharp.FnSem SpecE} {name cbName : String}
    (hfind_sem : lp.fnEnv name =
      some (refcellWithBorrowExternOf τ τ_env τ_ret rs_env hnb_env hnb_ret cbSem name cbName).fSem)
    {cbDecl : LLBCSharp.FunDecl}
    (hfind_cb_decl : lp.toSymbolicProg.findFun? cbName = some cbDecl)
    (hcb_regions : cbDecl.regions = (refcellBorrowCbSigOf τ τ_env τ_ret rs_env cbName).regions)
    (hcb_params : cbDecl.params = (refcellBorrowCbSigOf τ τ_env τ_ret rs_env cbName).toSymbolicStub.params)
    (hcb_retTy : cbDecl.retTy = toSymbolicTy τ_ret)
    (hcb_emitBack : cbDecl.emitBack = Bool.false)
    (hfind_cb_sem : lp.fnEnv cbName = some cbSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasRefCellAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)) →
    HasRefcellMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp
      (refcellWithBorrowExternOf τ τ_env τ_ret rs_env hnb_env hnb_ret cbSem name cbName) := by
  intro instGS hrc_adt hm
  letI := instGS
  refine externFnBodySound_of_fnLean
    (ef := refcellWithBorrowExternOf τ τ_env τ_ret rs_env hnb_env hnb_ret cbSem name cbName)
    (fLean := refcellWithBorrowFnOf τ τ_env τ_ret rs_env hnb_env hnb_ret cbSem name)
    hfind_sem rfl ?_
  intro instGS' γt E hsub i hi_fn hi_fd args hl_llbc hl_hvs hargs_eq htm hshr
  letI := instGS'
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  have hm' : @HasRefcellMagicSpecs hlc GF instGS' (PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)) _ MSpecs :=
    hasRefcellMagicSpecs_of_gs_eq (rfl : instGS = instGS') hm
  dsimp only [refcellWithBorrowExternOf, ExternFun.ofFnLean,
    refcellWithBorrowSigOf, LLBC.FunSig.toSymbolicStub, EraseTuple, List.map]
    at args hl_llbc hargs_eq htm hshr
  have hlen_pls : i.arg_pls.length = 2 := by
    have h := i.hlen_pls; simpa [hi_fd, refcellWithBorrowSigOf] using h
  obtain ⟨vs_r, vs_env, hvs_eq⟩ : ∃ vs_r vs_env, i.arg_pls = [vs_r, vs_env] := by
    rcases hx : i.arg_pls with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
    · rw [hx] at hlen_pls; cases hlen_pls
    · rw [hx] at hlen_pls; cases hlen_pls
    · exact ⟨v0, v1, rfl⟩
    · rw [hx] at hlen_pls; cases hlen_pls
  have hlen_llbc : i.arg_llbcs.length = 2 := by simpa [refcellWithBorrowSigOf] using hl_llbc
  obtain ⟨v_r, v_env, hv_arg_eq⟩ : ∃ v_r v_env, i.arg_llbcs = [v_r, v_env] := by
    rcases hx : i.arg_llbcs with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
    · rw [hx] at hlen_llbc; cases hlen_llbc
    · rw [hx] at hlen_llbc; cases hlen_llbc
    · exact ⟨v0, v1, rfl⟩
    · rw [hx] at hlen_llbc; cases hlen_llbc
  rw [hv_arg_eq, hargs_eq] at htm hshr
  dsimp only [toDataTuple, toDataVal, List.map, List.zip_cons_cons,
    List.zip_nil_left] at htm hshr
  cases htm with
  | cons htm₀ htm₁_cons =>
    cases htm₁_cons with
    | cons htm₁ _ =>
      cases htm₀ with
      | plain hnb_ref _ => cases hnb_ref
      | @shr _ _ ℓ_r _ _ =>
        dsimp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
          toSymbolicTy, llbcShrLeaves] at hshr
        obtain ⟨shr_r, shr_env, hshr_eq⟩ : ∃ x xs, i.shrArgs = x :: xs := by
          rcases hx : i.shrArgs with _ | ⟨x, xs⟩
          · rw [hx] at hshr; cases hshr
          · exact ⟨x, xs, rfl⟩
        rw [hshr_eq] at hshr
        cases hshr with
        | cons hhead hshr_env =>
          rcases shr_r with ⟨ρ_s, ℓ_s, F_r, u_r⟩
          dsimp only at hhead
          rcases hhead with ⟨rfl, hℓ_eq, hplain_r, _⟩
          subst ℓ_s
          cases hplain_r with
          | @adt s_r mv_r aux_r hmv_r =>
            let rcid : Nat := args.1
            let env : eraseTy (toSymbolicTy τ_env) := args.2
            rw [show toModelVal (refCellSpec τ).model args.1 = .nat rcid from rfl] at hshr_eq
            have hrc_adt' : HasRefCellAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) := by
              rw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl]; exact hrc_adt
            have hshr_env' :
                ShrTokMatch shr_env
                  (llbcShrLeaves (toSymbolicTy τ_env) v_env (toDataVal (toSymbolicTy τ_env) env)) := by
              simpa [ShrTokMatch] using hshr_env
            rw [hvs_eq, hv_arg_eq, hshr_eq]
            dsimp only [refcellWithBorrowExternOf, refcellWithBorrowPLDeclOf, ExternFun.ofFnLean]
            iintro #Hprog #Hall Hargs Htoks Hwp %calleeEnv %paramBlocks %localBlocks' %retBlock
              %hframe Hret_sz Hret_sl Hblocks
            rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
            obtain ⟨b_r, b_env, rfl⟩ : ∃ b_r b_env, paramBlocks = [b_r, b_env] := by
              rcases hx : paramBlocks with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩
              · rw [hx] at hlen_pb; cases hlen_pb
              · rw [hx] at hlen_pb; cases hlen_pb
              · exact ⟨b0, b1, rfl⟩
              · rw [hx] at hlen_pb; cases hlen_pb
            obtain ⟨b_flag, b_cond, b_ptrv, b_nflag, rfl⟩ :
                ∃ b0 b1 b2 b3, localBlocks' = [b0, b1, b2, b3] := by
              rcases hx : localBlocks' with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩
              · rw [hx] at hlen_lb; cases hlen_lb
              · rw [hx] at hlen_lb; cases hlen_lb
              · rw [hx] at hlen_lb; cases hlen_lb
              · rw [hx] at hlen_lb; cases hlen_lb
              · exact ⟨b0, b1, b2, b3, rfl⟩
              · rw [hx] at hlen_lb; cases hlen_lb
            have hr_env : calleeEnv "r" = some b_r := by simpa [PL.lookupVarBlock] using henv "r"
            have henv_env : calleeEnv "env" = some b_env := by simpa [PL.lookupVarBlock] using henv "env"
            have hflag_env : calleeEnv "flag" = some b_flag := by simpa [PL.lookupVarBlock] using henv "flag"
            have hcond_env : calleeEnv "cond" = some b_cond := by simpa [PL.lookupVarBlock] using henv "cond"
            have hptrv_env : calleeEnv "ptr_v" = some b_ptrv := by simpa [PL.lookupVarBlock] using henv "ptr_v"
            have hnflag_env : calleeEnv "nflag" = some b_nflag := by simpa [PL.lookupVarBlock] using henv "nflag"
            have hret_env : calleeEnv "ret" = some retBlock := by simpa [PL.lookupVarBlock] using henv "ret"
            have hzip_args : [vs_r, vs_env].zip [LLBC.Val.borrowShr ℓ_r, v_env] =
                [(vs_r, LLBC.Val.borrowShr ℓ_r), (vs_env, v_env)] := rfl
            irevert Hargs; rw [hzip_args]; iintro Hargs
            icases BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨_, Hown_r⟩, Hargs_tl⟩
            icases BigSepL.bigSepL_cons.mp $$ Hargs_tl with ⟨⟨%his_env, Hown_env⟩, _⟩
            irevert Hown_r
            unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
            iintro ⟨⟨%a_r, #Haddr_r, %hvsr_eq⟩, _⟩
            subst hvsr_eq
            irevert Hown_env
            dsimp only [Prod.fst, Prod.snd]
            rw [← LLBC.Iris.HasValConcretizes.eq_def, ← LLBC.Iris.ownValCellsNoAddr.eq_def,
              show iprop(LLBC.Iris.HasValConcretizes (GF := GF) v_env vs_env ∗
                  LLBC.Iris.ownValCellsNoAddr (GF := GF) γt v_env) =
                LLBC.Iris.ownVal (GF := GF) γt v_env vs_env from rfl]
            iintro Hown_env
            have hc_len_env :
                LLBC.Iris.ownVal (GF := GF) γt v_env vs_env ⊢
                  ⌜vs_env.length = τ_env.sizeof⌝ ∗ LLBC.Iris.ownVal (GF := GF) γt v_env vs_env := by
              iintro H
              unfold LLBC.Iris.ownVal
              icases H with ⟨Hconcr, Hno⟩
              icases LLBC.Iris.HasValConcretizes.length_eq $$ Hconcr with %hlen_concr
              have hvsz : v_env.sizeof = τ_env.sizeof := by
                have h1 := tyMatchesLLBC_sizeof_eq htm₁
                rwa [toSymbolicTy_sizeof_eq] at h1
              isplitl []; · ipureintro; exact hlen_concr.trans hvsz
              · iframe Hconcr Hno
            icases hc_len_env $$ Hown_env with ⟨%hlen_env, Hown_env⟩
            irevert Htoks
            dsimp only [List.map, rawShrTokBag]
            iintro ⟨Htok_r, Htoks_env⟩
            irevert Htok_r
            dsimp only [rawShrTok]
            iintro ⟨%a_r', Hshr_f_r, _⟩
            icases shrLoanTokFrac_extract_uniform γt ℓ_r F_r
                (.adtShr (refCellSpec τ) (.nat rcid) aux_r) $$ Hshr_f_r with ⟨%q_r, Hshr_q_r, Hrest_r⟩
            irevert Hshr_q_r
            unfold LLBC.Iris.shrLoanTok
            iintro ⟨%a_r'', #Haddr_r', Hshr_cells_r⟩
            icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr_r Haddr_r' with %ha_r_eq
            subst ha_r_eq
            irevert Hshr_cells_r
            dsimp only [LLBC.Iris.shrValCells]
            rw [hrc_adt' τ]
            dsimp only [refCellSemAdtEntry]
            unfold refCellAdtShr
            iintro ⟨%rcid', %γ_rd, %γ_pk, %γ_sh_f, %γ_sh_v, %γ_na, %cid_f, %cid_v,
              ⟨%hmv_eq, %haux_eq, _⟩, #Hcf, Hof, #Hcv, Hov, #Hna, Hona⟩
            injection hmv_eq with hrcid_eq
            subst hrcid_eq
            irevert Hblocks
            simp only [List.zip_cons_cons, List.zip_nil_left,
              List.cons_append, List.nil_append, List.replicate, PL.Iris.ownBlocks]
            iintro ⟨Hbr_sz, Hbr_sl, Henv_sz, Henv_sl,
              Hbf_sz, Hbf_sl, Hbc_sz, Hbc_sl, Hbp_sz, Hbp_sl, Hbn_sz, Hbn_sl, _⟩
            icases (PL.Iris.pointsToSlice_singleton ⟨b_r, 0⟩ (.own 1) (.ptr a_r)).mp $$ Hbr_sl with Hbr_c
            icases (PL.Iris.pointsToSlice_singleton ⟨b_flag, 0⟩ (.own 1) .bot).mp $$ Hbf_sl with Hbf
            icases (PL.Iris.pointsToSlice_singleton ⟨b_cond, 0⟩ (.own 1) .bot).mp $$ Hbc_sl with Hbc
            icases (PL.Iris.pointsToSlice_singleton ⟨b_ptrv, 0⟩ (.own 1) .bot).mp $$ Hbp_sl with Hbp
            icases (PL.Iris.pointsToSlice_singleton ⟨b_nflag, 0⟩ (.own 1) .bot).mp $$ Hbn_sl with Hbn
            have h_ret : eraseTy (toSymbolicTy τ_ret) =
                LLBCSharp.EraseReturn (E := SpecE)
                  (refcellWithBorrowSigOf τ τ_env τ_ret rs_env name).toSymbolicStub := by
              rw [LLBCSharp.EraseReturn,
                refcellWithBorrowSig_noMut τ τ_env τ_ret rs_env name hnb_env hnb_ret]
              simp [refcellWithBorrowSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]
            irevert Hwp
            dsimp only [refcellWithBorrowFnOf]
            erw [wpWith_refcell_cast h_ret]
            dsimp only [refcellWithBorrowCore, SpecE.call]
            rw [wpWith_bind_eq]
            iintro Hwp
            unfold LLBC.Iris.LWP
            iintro Hth
            irevert Hth
            unfold LLBC.Iris.LLBCThread
            iintro ⟨%Ω, %hΩ_wf, Hloc, Hcells, HnaPool⟩
            ihave Hona' : LLBC.Iris.NaCInv.own (GF := GF) γ_na (q_r.half + q_r.half) $$ [Hona]
            · rw [_root_.Iris.Qp.half_add_half]; iexact Hona
            icases (Fractional.fractional (Φ := fun q => LLBC.Iris.NaCInv.own (GF := GF) γ_na q)
                q_r.half q_r.half).mp $$ Hona' with ⟨Hona1, Hona2⟩
            ihave Hof' : _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_f (q_r.half + q_r.half) $$ [Hof]
            · rw [_root_.Iris.Qp.half_add_half]; iexact Hof
            icases (Fractional.fractional (Φ := fun q => _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_f q)
                q_r.half q_r.half).mp $$ Hof' with ⟨Hof1, Hof2⟩
            ihave Hov' : _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_v (q_r.half + q_r.half) $$ [Hov]
            · rw [_root_.Iris.Qp.half_add_half]; iexact Hov
            icases (Fractional.fractional (Φ := fun q => _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_v q)
                q_r.half q_r.half).mp $$ Hov' with ⟨Hov1, Hov2⟩
            iapply _root_.Iris.fupd_wp
            imod (LLBC.Iris.NaCInv.acc (CoPset.subseteq_trans (unsyncN_rcid_sub_syncN rcid) hsub)
                (CoPset.subseteq_top)) $$ Hna Hona1 HnaPool with ⟨Hlat, HnaPool_open, Hclose_na⟩
            letI : LeanDev.ITree.Iris.HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
            irevert Henv_sz; rw [hlen_env]; iintro Henv_sz
            ihave #Hall' : iprop(□ LLBCSharp.IrisWP.ProgFnSpecs γt st E lp.toSymbolicProg lp.fnEnv) $$ []
            · imodintro; iapply Hall $$ []; ipureintro; exact hsub
            imodintro
            have hb_cw :
                PL.Iris.Expr.callWrap [b_r, b_env, b_flag, b_cond, b_ptrv, b_nflag] retBlock τ_ret.sizeof
                  (PL.Iris.toRuntimeStmt calleeEnv
                    ((PL.Stmt.assign (.var "flag") (.op (.copy (.proj (.deref (.var "r")) 0)))).seq
                      ((PL.Stmt.assign (.var "cond")
                          (.binop .le (.copy (.var "flag")) (.lit (.int (-1))))).seq
                        (.ite (.copy (.var "cond")) .panic
                          ((PL.Stmt.assign (.var "nflag")
                              (.binop .add (.copy (.var "flag")) (.lit (.int 1)))).seq
                            ((PL.Stmt.assign (.proj (.deref (.var "r")) 0) (.op (.copy (.var "nflag")))).seq
                              ((PL.Stmt.assign (.var "ptr_v") (.rawPtr (.proj (.deref (.var "r")) 1))).seq
                                ((PL.Stmt.call (.var "ret") cbName
                                    [.copy (.var "ptr_v"), .copy (.var "env") τ_env.sizeof]).seq
                                  ((PL.Stmt.assign (.var "flag")
                                      (.op (.copy (.proj (.deref (.var "r")) 0)))).seq
                                    ((PL.Stmt.assign (.var "nflag")
                                        (.binop .sub (.copy (.var "flag")) (.lit (.int 1)))).seq
                                      ((PL.Stmt.assign (.proj (.deref (.var "r")) 0)
                                          (.op (.copy (.var "nflag")))).seq
                                        .ret))))))))))) =
                (PL.Iris.EctxItem.callWrap [b_r, b_env, b_flag, b_cond, b_ptrv, b_nflag] retBlock
                  τ_ret.sizeof).fillItem
                  (PL.Iris.toRuntimeStmt calleeEnv
                    ((PL.Stmt.assign (.var "flag") (.op (.copy (.proj (.deref (.var "r")) 0)))).seq
                      ((PL.Stmt.assign (.var "cond")
                          (.binop .le (.copy (.var "flag")) (.lit (.int (-1))))).seq
                        (.ite (.copy (.var "cond")) .panic
                          ((PL.Stmt.assign (.var "nflag")
                              (.binop .add (.copy (.var "flag")) (.lit (.int 1)))).seq
                            ((PL.Stmt.assign (.proj (.deref (.var "r")) 0) (.op (.copy (.var "nflag")))).seq
                              ((PL.Stmt.assign (.var "ptr_v") (.rawPtr (.proj (.deref (.var "r")) 1))).seq
                                ((PL.Stmt.call (.var "ret") cbName
                                    [.copy (.var "ptr_v"), .copy (.var "env") τ_env.sizeof]).seq
                                  ((PL.Stmt.assign (.var "flag")
                                      (.op (.copy (.proj (.deref (.var "r")) 0)))).seq
                                    ((PL.Stmt.assign (.var "nflag")
                                        (.binop .sub (.copy (.var "flag")) (.lit (.int 1)))).seq
                                      ((PL.Stmt.assign (.proj (.deref (.var "r")) 0)
                                          (.op (.copy (.var "nflag")))).seq
                                        .ret))))))))))) := rfl
            rw [hb_cw]
            iapply (PL.Iris.wp_bind_fillItem
              (.callWrap [b_r, b_env, b_flag, b_cond, b_ptrv, b_nflag] retBlock τ_ret.sizeof))
            dsimp only [PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
              PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace, List.map]
            rw [hr_env, hptrv_env, henv_env, hret_env, hflag_env, hcond_env, hnflag_env]
            dsimp only
            iapply PL.Iris.wp_seq
            have hb_top0 :
                PL.Iris.Expr.store (.val (.val [.ptr ⟨b_flag, 0⟩]))
                  (.load (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0) 1) =
                (PL.Iris.EctxItem.storeR (.val (.val [.ptr ⟨b_flag, 0⟩]))).fillItem
                  (.load (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0) 1) := rfl
            rw [hb_top0]
            iapply (PL.Iris.wp_bind_fillItem (.storeR (.val (.val [.ptr ⟨b_flag, 0⟩]))))
            have hb_top1 :
                PL.Iris.Expr.load (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0) 1 =
                (PL.Iris.EctxItem.load 1).fillItem
                  (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0) := rfl
            rw [hb_top1]
            iapply (PL.Iris.wp_bind_fillItem (.load 1))
            have hb_top2 :
                PL.Iris.Expr.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0 =
                (PL.Iris.EctxItem.proj 0).fillItem
                  (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) := rfl
            rw [hb_top2]
            iapply (PL.Iris.wp_bind_fillItem (.proj 0))
            iapply PL.Iris.wp_load_cell $$ Hbr_c
            iintro !> Hbr_c'
            iapply _root_.Iris.fupd_wp
            have hspec_enter :
                refcellMagicSpec (hlc := hlc) (GF := GF) γt
                  { domain := "refcell", op := "borrow_enter", args := [.adt "RefCell" (.nat rcid)],
                    extra := some (1, .bot τ),
                    ret := .optData (.pair .int (eraseTyData (toSymbolicTy τ))) } =
                some
                  { Idx := Nat × LLBCSharp.DataVal
                    Pre := fun ⟨depth, hv⟩ => iprop(⌜eraseTyData (toSymbolicTy τ) = eraseTyData (toSymbolicTy τ) ∧
                        LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ ∗
                      refCellModel rcid (1 : _root_.Iris.Qp).half (hv, depth))
                    Post := fun ⟨depth, hv⟩ res =>
                      match res with
                      | none => iprop(False)
                      | some p => iprop(⌜p.1 = (depth : Int) ∧ toDataValD (eraseTyData (toSymbolicTy τ)) p.2 = hv⌝ ∗
                          refCellModel rcid (1 : _root_.Iris.Qp).half (hv, (depth : Int) + 1)) } := by
              simp only [refcellMagicSpec]
              congr 1; congr 1
              funext x res
              rcases x with ⟨d, hv⟩
              cases res <;> dsimp only <;> rfl
            imod (wpWith_refcell_unpack hm'
                { domain := "refcell", op := "borrow_enter", args := [.adt "RefCell" (.nat rcid)],
                  extra := some (1, .bot τ),
                  ret := .optData (.pair .int (eraseTyData (toSymbolicTy τ))) } rfl _
                _ hspec_enter) $$
              Hwp with ⟨%idx_enter, ⟨⟨_, %hval_spec⟩, Hmfrag⟩, Hpost_enter⟩
            rcases idx_enter with ⟨depth, hv_spec⟩
            irevert Hlat
            unfold P_refcell
            iintro Hlat
            icases Hlat with (Hidle | Hmut | Hread)
            · -- Case 1 (`flag = 0 -> 1`)
              icases Hidle with ⟨%v_old, %hv_old, %q_idle, %hplain_old, Hff, Hperm, Hmauth, Hrd, Hpk⟩
              icases refCellModel_agree $$ Hmfrag Hmauth with %heq_m
              injection heq_m with hhv_eq hdep_eq
              subst hhv_eq
              have hdepth0 : depth = 0 := by omega
              subst hdepth0
              irevert Hperm
              unfold cellInnerPerm
              iintro ⟨%vs_v, Hfv, HI_old⟩
              imod (LLBC.Iris.pcell_checkout
                  (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN cid_v) hsub)) $$
                  Hcv Hov1 Hfv with ⟨%_, Hsl_v, Hfv_none, Hpkv_half, Hov_half⟩
              imod (LLBC.Iris.evalTySem LLBC.Iris.LLBCGS.adtEnv τ).share $$ [Hsl_v HI_old] with
                ⟨%u_shr, %hrel_shr, HI_shr_1⟩
              · iframe Hsl_v HI_old
              have hplain_shr : LLBC.ShrPlainValTyLLBC τ u_shr hv_spec :=
                (LLBC.ShareRel.ownPlainValTy_iff_shrPlainValTy hrel_shr).mp hplain_old
              ihave HI_shr_1' : (LLBC.Iris.evalTySem LLBC.Iris.LLBCGS.adtEnv τ).shr γt
                  ((1 : _root_.Iris.Qp).half + (1 : _root_.Iris.Qp).half) (a_r.shift 1) u_shr $$ [HI_shr_1]
              · rw [_root_.Iris.Qp.half_add_half]; iexact HI_shr_1
              icases ((LLBC.Iris.evalTySem LLBC.Iris.LLBCGS.adtEnv τ).fractional_shr γt
                  (a_r.shift 1) u_shr).fractional
                  (1 : _root_.Iris.Qp).half (1 : _root_.Iris.Qp).half |>.mp $$
                  HI_shr_1' with ⟨HI_shr_inv, HI_shr_cb⟩
              imod (refCellPark_update (q_new := q_r.half)) $$ Hpk with ⟨Hpk_inv, Hpk_cb⟩
              have hnone_rd : _root_.Iris.Std.PartialMap.get? (M := NatMapF)
                  (∅ : NatMapF (_root_.Iris.Qp × LLBC.Val)) (0 : _root_.Iris.GName) = none :=
                _root_.Iris.Std.LawfulPartialMap.get?_empty (M := NatMapF) (0 : _root_.Iris.GName)
              imod (_root_.Iris.ghost_map_insert (K := _root_.Iris.GName) (V := _root_.Iris.Qp × LLBC.Val)
                  0 ((1 : _root_.Iris.Qp).half, u_shr) hnone_rd) $$ Hrd with ⟨Hrd', Hreader⟩
              have hmap0 : _root_.Iris.Std.PartialMap.insert (M := NatMapF)
                  (∅ : NatMapF (_root_.Iris.Qp × LLBC.Val)) 0 ((1 : _root_.Iris.Qp).half, u_shr) =
                  guardsToMap u_shr [(0, (1 : _root_.Iris.Qp).half)] := rfl
              irevert Hrd'; rw [hmap0]; iintro Hrd'
              imod (LLBC.Iris.pcell_checkout
                  (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN cid_f) hsub)) $$
                  Hcf Hof1 Hff with ⟨%_, Hsl_f, Hff_none, Hpkf_half, Hof_half⟩
              have hplain_sym : OwnPlainValTy (toSymbolicTy τ) v_old hv_spec := by
                apply OwnPlainValTy.to_llbc.mpr; simpa [toLLBCTy_toSymbolicTy] using hplain_old
              obtain ⟨z_enter, hz_enter⟩ := exists_of_dataValHasTy hplain_sym.valHasType
              imod (refCellModel_update (_root_.Iris.Qp.half_add_half 1) (hv_spec, ((0 : Nat) : Int) + 1)) $$
                  Hmfrag Hmauth with ⟨Hm_cb, Hmauth'⟩
              ispecialize Hpost_enter $$ %(some ((0 : Int), z_enter)) [Hm_cb]
              · isplitl []; · ipureintro; exact ⟨rfl, hz_enter⟩
                · iexact Hm_cb
              imod Hpost_enter with Hwp_after_enter
              irevert Hwp_after_enter
              dsimp only
              rw [← toDataVal_dataToEraseTy]
              iintro Hwp_cb
              imodintro
              letI : LeanDev.ITree.Iris.HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
              open PL.Iris in
              icases (pointsToSlice_singleton a_r (.own 1) (.lit (.int 0))).mp $$ Hsl_f with Har_c
              dsimp only [EctxItem.fillItem]
              iapply wp_proj
              iintro !>
              rw [show a_r.shift 0 = a_r by cases a_r; rfl]
              iapply wp_load_cell $$ Har_c
              iintro !> Har_c'
              iapply wp_store_cell $$ Hbf
              iintro !> Hbf'
              iintro !>
              iapply (wp_refcell_with_borrow_inc_from_cond (hn := by omega)) $$
                Hbr_c' Har_c' Hbf' Hbc Hbn
              iintro !> Hbr_c'' Hsl_f' Hbf'' Hbc' Hbn'
              iapply _root_.Iris.fupd_wp
              irevert Hsl_f'
              rw [show ((0 : Int) + 1) = 1 by decide]
              iintro Hsl_f'
              imod (LLBC.Iris.pcell_checkin
                  (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN cid_f) hsub)
                  (vs' := [.lit (.int 1)])) $$ Hcf [] Hsl_f' Hff_none Hpkf_half Hof_half with
                ⟨Hff', Hof1'⟩
              · ipureintro; rfl
              irevert Hmauth'
              rw [show ((0 : Nat) : Int) + 1 = ([(0, (1 : _root_.Iris.Qp).half)].length : Int) by decide]
              iintro Hmauth'
              imod Hclose_na $$ [Hff' HI_shr_inv Hrd' Hmauth' Hof1' Hpk_inv Hfv_none
                  Hpkv_half Hov_half HnaPool_open] with ⟨Hona1', HnaPool'⟩
              · iframe HnaPool_open
                inext
                iright; iright
                iexists [(0, (1 : _root_.Iris.Qp).half)], (1 : _root_.Iris.Qp).half,
                  (1 : _root_.Iris.Qp).half, q_r.half, u_shr, hv_spec
                isplitl []
                · ipureintro
                  refine ⟨by decide, by nofun, rfl, _root_.Iris.Qp.half_add_half 1, hplain_shr⟩
                iframe Hff' HI_shr_inv Hrd' Hmauth' Hof1' Hpk_inv Hfv_none Hpkv_half Hov_half
              ihave Hona_full : LLBC.Iris.NaCInv.own (GF := GF) γ_na q_r $$ [Hona1' Hona2]
              · have hc := (Fractional.fractional (Φ := fun q => LLBC.Iris.NaCInv.own (GF := GF) γ_na q)
                    q_r.half q_r.half).mpr
                rw [_root_.Iris.Qp.half_add_half] at hc
                iapply hc; iframe Hona1' Hona2
              imodintro
              have hcw := wp_refcell_with_borrow_cb_and_exit (st := st) hrc_adt' hm' hsub τ τ_env τ_ret rs_env
                  hnb_τ hnb_env hnb_ret hno0_env hno0_ret hrs_nd hfind_cb_decl hcb_regions hcb_params hcb_retTy hcb_emitBack hfind_cb_sem hi_fd
                  hshr_eq hv_arg_eq htm₁ hshr_env' his_env hlen_env rcid aux_r 0
                  γ_rd γ_pk γ_sh_f γ_sh_v γ_na cid_f cid_v rfl haux_eq a_r
                  b_r b_env b_flag b_cond b_ptrv b_nflag retBlock
                  (.lit (.int 0)) (.lit (.int 0)) .bot (.lit (.int 1))
                  hr_env henv_env hflag_env hcond_env hptrv_env hnflag_env hret_env
                  u_shr hv_spec hplain_shr z_enter hz_enter 0 (1 : _root_.Iris.Qp).half q_r (fun _ => rfl) rfl
              dsimp only [PL.Iris.EctxItem.fillItem, LLBC.Iris.LLBCThread] at hcw
              iapply hcw $$
                Hall' Haddr_r [Hrest_r] Hcf Hcv [] Hona_full [Hpk_cb Hof2 Hov2]
                Hreader HI_shr_cb Hown_env Htoks_env [Hloc Hcells HnaPool']
                Hret_sz Hret_sl Hbr_sz Hbr_c'' Henv_sz Henv_sl Hbf_sz Hbf'' Hbc_sz Hbc' Hbp_sz Hbp Hbn_sz Hbn'
                [Hwp_cb]
              · iintro Hshr_tok
                unfold rawShrTok
                iexists a_r
                isplitl [Hshr_tok Hrest_r]
                · iapply Hrest_r
                  irevert Hshr_tok
                  unfold LLBC.Iris.shrLoanTok
                  dsimp only [LLBC.Iris.shrValCells]
                  rw [hrc_adt' τ]
                  dsimp only [refCellSemAdtEntry]
                  unfold refCellAdtShr P_refcell cellInnerPerm
                  iintro $
                · iexact Haddr_r
              · unfold P_refcell cellInnerPerm; iexact Hna
              · simp only [↓reduceIte]; iframe Hpk_cb Hof2 Hov2
              · iexists Ω; isplitl []; · ipureintro; exact hΩ_wf
                · iframe Hloc Hcells HnaPool'
              · dsimp only [SpecE.call]; iexact Hwp_cb
            · -- Case 2 (`flag = -1`): refuted via `refCellModel_agree`!
              icases Hmut with ⟨%hv_m, -, -, Hmauth_m, -⟩
              icases refCellModel_agree $$ Hmfrag Hmauth_m with %hbad
              injection hbad with _ hbad_z
              exact absurd hbad_z (by omega)
            · -- Case 3 (`flag > 0 -> flag + 1`): split `I_T.shr` directly without `I_T.share`!
              letI : Inhabited _root_.Iris.Qp := ⟨1⟩
              letI : Inhabited LLBC.Val := ⟨.lit (.int 0)⟩
              letI : Inhabited LLBCSharp.DataVal := ⟨.unit⟩
              icases Hread with ⟨%guards, Hread⟩
              icases Hread with ⟨%sg, Hread⟩
              icases Hread with ⟨%q_rem, Hread⟩
              icases Hread with ⟨%q_fp, Hread⟩
              icases Hread with ⟨%u_shr, Hread⟩
              icases Hread with ⟨%hv_inv, ⟨%hnd, %hne_g, %hsum, %hq_tot, %hplain_inv⟩,
                Hff, HI_shr_inv, Hrd, Hmauth, Hof_inv, Hpk_inv, Hfv_none, Hpkv_half, Hov_half⟩
              icases refCellModel_agree $$ Hmfrag Hmauth with %heq_m
              injection heq_m with hhv_eq hdep_eq
              subst hhv_eq
              have hlen_g_pos : 1 ≤ guards.length := by
                cases guards with
                | nil => exact absurd rfl hne_g
                | cons _ _ => simp
              obtain ⟨d', hd'_eq⟩ : ∃ d', guards.length = d' + 1 := ⟨guards.length - 1, by omega⟩
              have hdepth_eq : depth = d' + 1 := by omega
              subst hdepth_eq
              ihave HI_shr_inv' : (LLBC.Iris.evalTySem LLBC.Iris.LLBCGS.adtEnv τ).shr γt
                  (q_rem.half + q_rem.half) (a_r.shift 1) u_shr $$ [HI_shr_inv]
              · rw [_root_.Iris.Qp.half_add_half]; iexact HI_shr_inv
              icases ((LLBC.Iris.evalTySem LLBC.Iris.LLBCGS.adtEnv τ).fractional_shr γt
                  (a_r.shift 1) u_shr).fractional
                  q_rem.half q_rem.half |>.mp $$
                  HI_shr_inv' with ⟨HI_shr_keep, HI_shr_cb⟩
              let g_new := freshNatKey (guards.map Prod.fst)
              have hg_not_mem : g_new ∉ guards.map Prod.fst := freshNatKey_not_mem _
              have hnone_rd : _root_.Iris.Std.PartialMap.get? (M := NatMapF)
                  (guardsToMap u_shr guards) g_new = none := by
                cases h : _root_.Iris.Std.PartialMap.get? (M := NatMapF)
                    (guardsToMap u_shr guards) g_new with
                | none => rfl
                | some p =>
                  exfalso
                  have hm := (guardsToMap_get?_iff u_shr guards hnd g_new p).mp h
                  exact hg_not_mem (List.mem_map.mpr ⟨_, hm.1, rfl⟩)
              imod (_root_.Iris.ghost_map_insert (K := _root_.Iris.GName) (V := _root_.Iris.Qp × LLBC.Val)
                  g_new (q_rem.half, u_shr) hnone_rd) $$ Hrd with ⟨Hrd', Hreader⟩
              have hmap_ins : _root_.Iris.Std.PartialMap.insert (M := NatMapF)
                  (guardsToMap u_shr guards) g_new (q_rem.half, u_shr) =
                  guardsToMap u_shr ((g_new, q_rem.half) :: guards) := rfl
              irevert Hrd'; rw [hmap_ins]; iintro Hrd'
              imod (LLBC.Iris.pcell_checkout
                  (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN cid_f) hsub)) $$
                  Hcf Hof1 Hff with ⟨%_, Hsl_f, Hff_none, Hpkf_half, Hof_half⟩
              have hplain_own_sym : ShrPlainValTy (toSymbolicTy τ) u_shr hv_spec := by
                apply ShrPlainValTy.to_llbc.mpr
                simpa [toLLBCTy_toSymbolicTy] using hplain_inv
              obtain ⟨z_enter, hz_enter⟩ := exists_of_dataValHasTy (shrPlainValTy_valHasType hplain_own_sym)
              imod (refCellModel_update (_root_.Iris.Qp.half_add_half 1) (hv_spec, ((d' + 1 : Nat) + 1 : Int))) $$
                  Hmfrag Hmauth with ⟨Hm_cb, Hmauth'⟩
              ispecialize Hpost_enter $$ %(some (((d' + 1 : Nat) : Int), z_enter)) [Hm_cb]
              · isplitl []; · ipureintro; exact ⟨rfl, hz_enter⟩
                · iexact Hm_cb
              imod Hpost_enter with Hwp_after_enter
              irevert Hwp_after_enter
              dsimp only
              rw [← toDataVal_dataToEraseTy]
              iintro Hwp_cb
              imodintro
              letI : LeanDev.ITree.Iris.HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
              open PL.Iris in
              icases (pointsToSlice_singleton a_r (.own 1) (.lit (.int (guards.length : Int)))).mp $$ Hsl_f with Har_c
              dsimp only [EctxItem.fillItem]
              iapply wp_proj
              iintro !>
              rw [show a_r.shift 0 = a_r by cases a_r; rfl]
              iapply wp_load_cell $$ Har_c
              iintro !> Har_c'
              iapply wp_store_cell $$ Hbf
              iintro !> Hbf'
              iintro !>
              iapply (wp_refcell_with_borrow_inc_from_cond (n := (guards.length : Int)) (hn := by omega)) $$
                Hbr_c' Har_c' Hbf' Hbc Hbn
              iintro !> Hbr_c'' Hsl_f' Hbf'' Hbc' Hbn'
              iapply _root_.Iris.fupd_wp
              have hinc_len : (guards.length : Int) + 1 = (((g_new, q_rem.half) :: guards).length : Int) := by
                simp
              irevert Hsl_f'; rw [hinc_len]; iintro Hsl_f'
              imod (LLBC.Iris.pcell_checkin
                  (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN cid_f) hsub)
                  (vs' := [.lit (.int ((g_new, q_rem.half) :: guards).length)])) $$
                  Hcf [] Hsl_f' Hff_none Hpkf_half Hof_half with ⟨Hff', Hof1'⟩
              · ipureintro; rfl
              ihave Hof_full : _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_f q_r $$ [Hof1' Hof2]
              · have hc := (Fractional.fractional (Φ := fun q => _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_f q)
                    q_r.half q_r.half).mpr
                rw [_root_.Iris.Qp.half_add_half] at hc
                iapply hc; iframe Hof1' Hof2
              ihave Hov_full : _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_v q_r $$ [Hov1 Hov2]
              · have hc := (Fractional.fractional (Φ := fun q => _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_v q)
                    q_r.half q_r.half).mpr
                rw [_root_.Iris.Qp.half_add_half] at hc
                iapply hc; iframe Hov1 Hov2
              have hq_tot_new : q_rem.half + (q_rem.half + sg) = 1 := by
                apply Subtype.ext
                have h1 := congrArg (fun x : _root_.Iris.Qp => x.val) hq_tot
                have h2 := congrArg (fun x : _root_.Iris.Qp => x.val) (_root_.Iris.Qp.half_add_half q_rem)
                change q_rem.val + sg.val = 1 at h1
                change q_rem.half.val + q_rem.half.val = q_rem.val at h2
                change q_rem.half.val + (q_rem.half.val + sg.val) = 1
                grind
              have hm_len : ((d' + 1 : Nat) : Int) + 1 = (((g_new, q_rem.half) :: guards).length : Int) := by
                simp; omega
              irevert Hmauth'; rw [hm_len]; iintro Hmauth'
              imod Hclose_na $$ [Hff' HI_shr_keep Hrd' Hmauth' Hof_inv Hpk_inv
                  Hfv_none Hpkv_half Hov_half HnaPool_open] with ⟨Hona1', HnaPool'⟩
              · iframe HnaPool_open
                inext
                iright; iright
                iexists ((g_new, q_rem.half) :: guards), (q_rem.half + sg),
                  q_rem.half, q_fp, u_shr, hv_spec
                isplitl []
                · ipureintro
                  refine ⟨List.nodup_cons.mpr ⟨hg_not_mem, hnd⟩, by nofun,
                    qSumGuards_cons_ne hsum, hq_tot_new, hplain_inv⟩
                iframe Hff' HI_shr_keep Hrd' Hmauth' Hof_inv Hpk_inv Hfv_none Hpkv_half Hov_half
              ihave Hona_full : LLBC.Iris.NaCInv.own (GF := GF) γ_na q_r $$ [Hona1' Hona2]
              · have hc := (Fractional.fractional (Φ := fun q => LLBC.Iris.NaCInv.own (GF := GF) γ_na q)
                    q_r.half q_r.half).mpr
                rw [_root_.Iris.Qp.half_add_half] at hc
                iapply hc; iframe Hona1' Hona2
              imodintro
              irevert Hbn'; rw [← hinc_len]; iintro Hbn'
              have hcw := wp_refcell_with_borrow_cb_and_exit (st := st) hrc_adt' hm' hsub τ τ_env τ_ret rs_env
                  hnb_τ hnb_env hnb_ret hno0_env hno0_ret hrs_nd hfind_cb_decl hcb_regions hcb_params hcb_retTy hcb_emitBack hfind_cb_sem hi_fd
                  hshr_eq hv_arg_eq htm₁ hshr_env' his_env hlen_env rcid aux_r (d' + 1)
                  γ_rd γ_pk γ_sh_f γ_sh_v γ_na cid_f cid_v rfl haux_eq a_r
                  b_r b_env b_flag b_cond b_ptrv b_nflag retBlock
                  (.lit (.int guards.length)) (.lit (.int 0)) .bot (.lit (.int (guards.length + 1)))
                  hr_env henv_env hflag_env hcond_env hptrv_env hnflag_env hret_env
                  u_shr hv_spec hplain_inv z_enter hz_enter g_new q_rem.half q_r
                  (fun h => by cases h) rfl
              dsimp only [PL.Iris.EctxItem.fillItem, LLBC.Iris.LLBCThread] at hcw
              iapply hcw $$
                Hall' Haddr_r [Hrest_r] Hcf Hcv [] Hona_full [Hof_full Hov_full]
                Hreader HI_shr_cb Hown_env Htoks_env [Hloc Hcells HnaPool']
                Hret_sz Hret_sl Hbr_sz Hbr_c'' Henv_sz Henv_sl Hbf_sz Hbf'' Hbc_sz Hbc' Hbp_sz Hbp Hbn_sz Hbn'
                [Hwp_cb]
              · iintro Hshr_tok
                unfold rawShrTok
                iexists a_r
                isplitl [Hshr_tok Hrest_r]
                · iapply Hrest_r
                  irevert Hshr_tok
                  unfold LLBC.Iris.shrLoanTok
                  dsimp only [LLBC.Iris.shrValCells]
                  rw [hrc_adt' τ]
                  dsimp only [refCellSemAdtEntry]
                  unfold refCellAdtShr P_refcell
                  iintro $
                · iexact Haddr_r
              · unfold P_refcell; iexact Hna
              · have hne_d1 : (d' + 1 = 0) = False := by simp
                simp only [hne_d1, ↓reduceIte]
                iframe Hof_full Hov_full
              · iexists Ω; isplitl []; · ipureintro; exact hΩ_wf
                · iframe Hloc Hcells HnaPool'
              · dsimp only [SpecE.call]; iexact Hwp_cb
          | _ => cases hmv_r

/-! #### 4. `refcell_with_borrow_mut` Soundness -/

private theorem refcell_mut_cb_tail_unitBack_absInterp {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [LeanDev.ITree.Iris.HasMagicSpecs GF SpecE]
    (γt : LLBC.ThreadId) (E : CoPset) (rs_env : List LLBC.RegionVar) (hrs_no0 : 0 ∉ rs_env)
    (τ_cb₀ τ_caller₀ τ_env τ_ret : LLBCSharp.Ty)
    (hnb_env : τ_env.hasMutBorrows = Bool.false) (hnb_ret : τ_ret.hasMutBorrows = Bool.false)
    (v_cb₀ v_caller₀ v_env v_ret : LLBC.Val)
    (shr_caller₀ : LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val)
    (hcaller₀_r : shr_caller₀.1 = 0)
    (hloans_cb₀ : ∀ r ∈ rs_env, llbcLoansAt r τ_cb₀ v_cb₀ = [])
    (hloans_caller₀ : ∀ r ∈ rs_env, llbcLoansAt r τ_caller₀ v_caller₀ = [])
    (shrRets : List (LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (shr_env : List (LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (backs : List (BackClosure SpecE)) (hlen_b : backs.length = rs_env.length) :
    ([∗list] p ∈ rs_env.zip backs,
      ConcreteAbsInterpG γt E
        (llbcLoansAt p.1 τ_ret v_ret)
        (llbcLoansAt p.1 τ_cb₀ v_cb₀ ++ llbcLoansAt p.1 τ_env v_env)
        (shrTokAt p.1 shrRets)
        (shrTokAt p.1 shr_env)
        p.2 Bool.true) ⊢@{IProp GF}
      ([∗list] p ∈ rs_env.zip (rs_env.map fun _ => unitBackITree (Eff := SpecE)),
        ConcreteAbsInterpG γt E
          (llbcLoansAt p.1 τ_ret v_ret)
          (llbcLoansAt p.1 τ_caller₀ v_caller₀ ++ (llbcLoansAt p.1 τ_env v_env ++ []))
          (shrTokAt p.1 shrRets)
          (shrTokAt p.1 (shr_caller₀ :: shr_env))
          p.2 Bool.true) := by
  induction rs_env generalizing backs with
  | nil => simp
  | cons r rs ih =>
    cases backs with
    | nil => cases hlen_b
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen_b
      have hr0 : r ≠ 0 := fun h => hrs_no0 (h ▸ .head _)
      have hrs' : 0 ∉ rs := fun h => hrs_no0 (.tail _ h)
      rw [List.map_cons, List.zip_cons_cons, List.zip_cons_cons,
        (BigSepL.bigSepL_cons).to_eq, (BigSepL.bigSepL_cons).to_eq]
      iintro ⟨Hhd, Htl⟩
      isplitl [Hhd]
      · dsimp only [Prod.fst, Prod.snd]
        irevert Hhd
        rw [llbcLoansAt_eq_nil_of_hasMutBorrows_false hnb_ret,
          llbcLoansAt_eq_nil_of_hasMutBorrows_false hnb_env,
          hloans_cb₀ r (.head _), hloans_caller₀ r (.head _),
          shrTokAt_cons_ne (hcaller₀_r ▸ hr0.symm)]
        dsimp only [ConcreteAbsInterpG]
        iintro Hhd
        isplit
        · iapply _root_.Iris.BI.and_elim_l; iexact Hhd
        · iintro %loanHVs %Φ_panic %Ψ %hlen_l Hwp_b _ Hshr_in
          ihave Hshr_vs :
              (⌜true = true⌝ -∗
                rawShrTokBag γt (shrTokAt r shrRets) ={E}=∗ rawShrTokBag γt (shrTokAt r shr_env)) $$ [Hhd]
          · iapply _root_.Iris.BI.and_elim_l; iexact Hhd
          have hnil_l : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen_l
          subst hnil_l
          irevert Hwp_b
          dsimp only [unitBackITree, wpMWith]
          rw [wpWith_ret]
          iintro Hwp_b
          imod Hwp_b with HΨ
          ihave Hfupd_shr := Hshr_vs $$ [] Hshr_in
          · ipureintro; trivial
          imod Hfupd_shr with Hshr_out
          imodintro
          iexists []
          isplitl []; · ipureintro; rfl
          isplitl [HΨ]; · iexact HΨ
          isplitl []; · simp only [List.append_nil, absMutBorrowOutputs]; ipureintro; trivial
          · iexact Hshr_out
      · iapply ih hrs' (fun r' hr' => hloans_cb₀ r' (.tail _ hr'))
          (fun r' hr' => hloans_caller₀ r' (.tail _ hr')) bs hlen_b $$ Htl

private theorem refcell_with_borrow_mut_pack_post {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [RefCellRcGpreS GF]
    [instMS : LeanDev.ITree.Iris.HasMagicSpecs GF SpecE]
    {lp : LinkedProg SpecE}
    {γt : LLBC.ThreadId} {E : CoPset}
    (τ τ_env τ_ret : LLBC.Ty) (rs_env : List LLBC.RegionVar)
    (hnb_env : (toSymbolicTy τ_env).hasMutBorrows = Bool.false)
    (hnb_ret : (toSymbolicTy τ_ret).hasMutBorrows = Bool.false)
    (_hno0_env : symTyHasRegion 0 (toSymbolicTy τ_env) = Bool.false)
    (_hno0_ret : symTyHasRegion 0 (toSymbolicTy τ_ret) = Bool.false)
    (hrs_nd : (0 :: rs_env).Nodup)
    (name : String)
    {i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := SpecE) lp.toSymbolicProg}
    (hi_fd : i.fd = (refcellWithBorrowMutSigOf τ τ_env τ_ret rs_env name).toSymbolicStub)
    (h_ret : eraseTy (toSymbolicTy τ_ret) = LLBCSharp.EraseReturn (E := SpecE)
      (refcellWithBorrowMutSigOf τ τ_env τ_ret rs_env name).toSymbolicStub)
    {v_env : LLBC.Val} {ℓ_r : LLBC.Loan} {F_r : PosFrac} {u_r : LLBC.Val}
    {shr_env : List (LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hshr_eq : i.shrArgs = (0, ℓ_r, F_r, u_r) :: shr_env)
    (harg_llbc_eq : i.arg_llbcs = [.borrowShr ℓ_r, v_env])
    (hno0_shr_env : ∀ x ∈ shr_env, x.1 ≠ 0)
    (ℓ_v : LLBC.Loan) (v_old : LLBC.Val)
    (vs_ret : PL.PLVal) (v_ret_llbc : LLBC.Val) (hv_ret : LLBCSharp.DataVal)
    (shrRets_cb : List (LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (backHVs_tail : List (BackClosure SpecE)) (hlen_tail : backHVs_tail.length = rs_env.length)
    (hlen_ret' : vs_ret.length = τ_ret.sizeof)
    (his_ret : v_ret_llbc.isLLBC = Bool.true)
    (hloan_ret : v_ret_llbc.hasOuterLoan = Bool.false)
    (hsz_ret : v_ret_llbc.sizeof = (toSymbolicTy τ_ret).sizeof)
    (htm_ret : TyMatchesLLBC (toSymbolicTy τ_ret) v_ret_llbc hv_ret)
    (hshr_ret : ShrTokMatch shrRets_cb (llbcShrLeaves (toSymbolicTy τ_ret) v_ret_llbc hv_ret))
    (hno0_shr_ret : ∀ x ∈ shrRets_cb, x.1 ≠ 0)
    (r_ret : eraseTy (toSymbolicTy τ_ret))
    (hof_ret : LLBCSharp.ofDataVal (toSymbolicTy τ_ret) hv_ret = some r_ret) :
    ⊢@{IProp GF}
      rawShrTok γt ℓ_r F_r.toShrFrac u_r -∗
      LLBC.Iris.ownVal γt v_ret_llbc vs_ret -∗
      rawShrTokBag γt (shrRets_cb.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) -∗
      i.Ψ_itree
        (wrapReturnData (refcellWithBorrowMutSigOf τ τ_env τ_ret rs_env name).toSymbolicStub
          (cast h_ret r_ret)) -∗
      ([∗list] p ∈ rs_env.zip backHVs_tail,
        ConcreteAbsInterpG γt E
          (llbcLoansAt p.1 (toSymbolicTy τ_ret) v_ret_llbc)
          (llbcLoansAt p.1 (.refMut 0 (toSymbolicTy τ)) (.borrowMut ℓ_v v_old) ++
            llbcLoansAt p.1 (toSymbolicTy τ_env) v_env)
          (shrTokAt p.1 shrRets_cb) (shrTokAt p.1 shr_env) p.2 Bool.true) -∗
      funSpecPost γt E i (.val vs_ret) := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  have hrs_no0 : 0 ∉ rs_env := (List.nodup_cons.mp hrs_nd).1
  have hloans_caller_rs : ∀ r ∈ rs_env,
      llbcLoansAt r (.ref 0 (.adt (refCellSpec τ))) (.borrowShr ℓ_r) = [] := fun _ _ => rfl
  have hloans_mut0_rs : ∀ r ∈ rs_env,
      llbcLoansAt r (.refMut 0 (toSymbolicTy τ)) (.borrowMut ℓ_v v_old) = [] := fun r hr => by
    have hr0 : r ≠ 0 := fun h => hrs_no0 (h ▸ hr)
    simp [llbcLoansAt, beq_false_of_ne hr0.symm]
  have hback_tail := refcell_mut_cb_tail_unitBack_absInterp (hlc := hlc) (GF := GF) γt E rs_env hrs_no0
    (.refMut 0 (toSymbolicTy τ)) (.ref 0 (.adt (refCellSpec τ)))
    (toSymbolicTy τ_env) (toSymbolicTy τ_ret) hnb_env hnb_ret
    (.borrowMut ℓ_v v_old) (.borrowShr ℓ_r) v_env v_ret_llbc
    (0, ℓ_r, F_r, u_r) rfl hloans_mut0_rs hloans_caller_rs shrRets_cb shr_env backHVs_tail hlen_tail
  iintro Hraw_r Hown_ret Htoks_ret HΨ_fin Habs_tail
  unfold funSpecPost
  rw [hi_fd, harg_llbc_eq, hshr_eq,
    refcellWithBorrowMutSig_noMut τ τ_env τ_ret rs_env name hnb_env hnb_ret]
  dsimp only [LLBC.FunSig.toSymbolicStub, toSymbolicTy, List.map]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hlen_ret_ty : vs_ret.length = (toSymbolicTy τ_ret).sizeof := by
    rw [toSymbolicTy_sizeof_eq]; exact hlen_ret'
  iexists v_ret_llbc, hv_ret, [], shrRets_cb
  isplitl []
  · ipureintro; exact ⟨hlen_ret_ty, his_ret, hloan_ret, hsz_ret, htm_ret, rfl, hshr_ret⟩
  isplitl [Hown_ret]; · iexact Hown_ret
  isplitl [Htoks_ret]; · iexact Htoks_ret
  isplitl [HΨ_fin]
  · imodintro
    have hdv_eq : toDataVal (toSymbolicTy τ_ret) r_ret = hv_ret :=
      LLBCSharp.ofDataVal_eq_some_iff.mp hof_ret
    have hwrap := wrapReturnData_eq_of_noMut
      (refcellWithBorrowMutSigOf τ τ_env τ_ret rs_env name).toSymbolicStub
      (refcellWithBorrowMutSig_noMut τ τ_env τ_ret rs_env name hnb_env hnb_ret)
      h_ret r_ret rfl
    have hwrap2 : wrapReturnData (refcellWithBorrowMutSigOf τ τ_env τ_ret rs_env name).toSymbolicStub
        (cast h_ret r_ret) = (hv_ret, []) := by
      refine hwrap.trans (congrArg (fun x => (x, [])) ?_)
      change toDataVal (toSymbolicTy τ_ret) (cast _ r_ret) = hv_ret
      erw [cast_eq, hdv_eq]
    irevert HΨ_fin
    erw [hwrap2]
    iintro $
  · simp only [refcellWithBorrowMutSigOf, List.map_cons, List.map_nil,
      List.zip_cons_cons, List.zip_nil_left, toSymbolicTy, Bool.not_false]
    iapply (BigSepL.bigSepL_cons (Φ := fun _ (p : LLBC.RegionVar × BackClosure SpecE) =>
      ConcreteAbsInterpG γt E (llbcLoansAt p.1 (toSymbolicTy τ_ret) v_ret_llbc)
        (List.flatMap (fun q => llbcLoansAt p.1 q.fst.snd q.snd)
          [(("r", LLBCSharp.Ty.ref 0 (.adt (refCellSpec τ))), .borrowShr ℓ_r),
           (("env", toSymbolicTy τ_env), v_env)])
        (shrTokAt p.1 shrRets_cb) (shrTokAt p.1 ((0, ℓ_r, F_r, u_r) :: shr_env)) p.2 Bool.true)).mpr
    dsimp only [Prod.fst, Prod.snd]
    isplitl [Hraw_r]
    · have hloans_r0 : llbcLoansAt 0 (toSymbolicTy τ_ret) v_ret_llbc = [] :=
        llbcLoansAt_eq_nil_of_hasMutBorrows_false hnb_ret v_ret_llbc
      have hloans_c0 : llbcLoansAt 0 (.ref 0 (.adt (refCellSpec τ))) (.borrowShr ℓ_r) = [] := rfl
      have hloans_e0 : llbcLoansAt 0 (toSymbolicTy τ_env) v_env = [] :=
        llbcLoansAt_eq_nil_of_hasMutBorrows_false hnb_env v_env
      have hshr_in0 : shrTokAt 0 shrRets_cb = [] := shrTokAt_eq_nil_of_forall hno0_shr_ret
      have hshr_out0 : shrTokAt 0 ((0, ℓ_r, F_r, u_r) :: shr_env) = [(ℓ_r, F_r.toShrFrac, u_r)] := by
        rw [shrTokAt_cons_eq (x := (0, ℓ_r, F_r, u_r)) rfl, shrTokAt_eq_nil_of_forall hno0_shr_env]
      rw [hloans_r0, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil,
        hloans_c0, hloans_e0, List.append_nil, List.append_nil, hshr_in0, hshr_out0]
      dsimp only [ConcreteAbsInterpG]
      isplit
      · iintro _ _; imodintro; dsimp only [rawShrTokBag]
        isplitl [Hraw_r]; · iexact Hraw_r
        · ipureintro; trivial
      · iintro %loanHVs %Φ_p %Ψ %hlen_l Hwp_b _ _
        have hnil_l : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen_l
        subst hnil_l
        irevert Hwp_b; dsimp only [unitBackITree, wpMWith]; rw [wpWith_ret]
        iintro Hwp_b; imod Hwp_b; imodintro
        iexists []; isplitl []; · ipureintro; rfl
        iframe Hwp_b
        dsimp only [absMutBorrowOutputs, rawShrTokBag]
        isplitl []; · ipureintro; trivial
        isplitl [Hraw_r]; · iexact Hraw_r
        · ipureintro; trivial
    · simp only [List.flatMap_cons, List.flatMap_nil]
      iapply hback_tail $$ Habs_tail

open PL.Iris in
private theorem wp_refcell_with_borrow_mut_cb_and_exit {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [RefCellRcGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hrc_adt : HasRefCellAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    (hm' : HasRefcellMagicSpecs (hlc := hlc) (GF := GF) MSpecs)
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {γt : LLBC.ThreadId}
    (τ τ_env τ_ret : LLBC.Ty) (rs_env : List LLBC.RegionVar)
    (hnb_τ : (toSymbolicTy τ).hasBorrows = Bool.false)
    (hnb_env : (toSymbolicTy τ_env).hasMutBorrows = Bool.false)
    (hnb_ret : (toSymbolicTy τ_ret).hasMutBorrows = Bool.false)
    (hno0_env : symTyHasRegion 0 (toSymbolicTy τ_env) = Bool.false)
    (hno0_ret : symTyHasRegion 0 (toSymbolicTy τ_ret) = Bool.false)
    (hrs_nd : (0 :: rs_env).Nodup)
    {cbSem : LLBCSharp.FnSem SpecE} {name cbName : String}
    {cbDecl : LLBCSharp.FunDecl}
    (hfind_cb_decl : lp.toSymbolicProg.findFun? cbName = some cbDecl)
    (hcb_regions : cbDecl.regions = (refcellMutCbSigOf τ τ_env τ_ret rs_env cbName).regions)
    (hcb_params : cbDecl.params = (refcellMutCbSigOf τ τ_env τ_ret rs_env cbName).toSymbolicStub.params)
    (hcb_retTy : cbDecl.retTy = toSymbolicTy τ_ret)
    (hcb_emitBack : cbDecl.emitBack = Bool.false)
    (hfind_cb_sem : lp.fnEnv cbName = some cbSem)
    {i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := SpecE) lp.toSymbolicProg}
    (hi_fd : i.fd = (refcellWithBorrowMutSigOf τ τ_env τ_ret rs_env name).toSymbolicStub)
    {env : eraseTy (toSymbolicTy τ_env)}
    {v_env : LLBC.Val} {vs_env : PL.PLVal}
    {ℓ_r : LLBC.Loan} {F_r : PosFrac} {u_r : LLBC.Val}
    {shr_env : List (LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hshr_eq : i.shrArgs = (0, ℓ_r, F_r, u_r) :: shr_env)
    (harg_llbc_eq : i.arg_llbcs = [.borrowShr ℓ_r, v_env])
    (htm₁ : TyMatchesLLBC (toSymbolicTy τ_env) v_env (toDataVal (toSymbolicTy τ_env) env))
    (hshr_env : ShrTokMatch shr_env
      (llbcShrLeaves (toSymbolicTy τ_env) v_env (toDataVal (toSymbolicTy τ_env) env)))
    (his_env : v_env.isLLBC = Bool.true)
    (hlen_env : vs_env.length = τ_env.sizeof)
    (rcid : Nat) (aux_r : LLBC.ModelVal)
    (γ_rd γ_pk γ_sh_f γ_sh_v γ_na : _root_.Iris.GName) (cid_f cid_v : LLBC.CellId)
    (hu_r_eq : u_r = .adtShr (refCellSpec τ) (.nat rcid) aux_r)
    (haux_r_eq : aux_r = .prod (.nat cid_f) (.prod (.nat cid_v)
      (.prod (.nat γ_rd) (.prod (.nat γ_pk)
        (.prod (.nat γ_sh_f) (.prod (.nat γ_sh_v) (.nat γ_na)))))))
    (a_r : PL.Addr)
    (b_r b_env b_flag b_cond b_ptrv retBlock : PL.BlockId)
    (c_flag c_cond c_ptrv : PL.Cell)
    {calleeEnv : VarEnv}
    (_hr_env : calleeEnv "r" = some b_r) (_henv_env : calleeEnv "env" = some b_env)
    (_hflag_env : calleeEnv "flag" = some b_flag) (_hcond_env : calleeEnv "cond" = some b_cond)
    (_hptrv_env : calleeEnv "ptr_v" = some b_ptrv) (_hret_env : calleeEnv "ret" = some retBlock)
    (v_old : LLBC.Val) (vs_old : PL.PLVal) (hv_spec : LLBCSharp.DataVal)
    (hplain_old : LLBC.OwnPlainValTyLLBC τ v_old hv_spec)
    (_hlen_old : vs_old.length = τ.sizeof)
    (z_enter : eraseDataTy (eraseTyData (toSymbolicTy τ)))
    (hz_enter : toDataValD (eraseTyData (toSymbolicTy τ)) z_enter = hv_spec)
    (q_idle q_r : _root_.Iris.Qp)
    [instMS : LeanDev.ITree.Iris.HasMagicSpecs GF SpecE]
    (hms_eq : instMS.mspecs = MSpecs γt) :
    ⊢@{IProp GF}
      □ LLBCSharp.IrisWP.ProgFnSpecs γt st E lp.toSymbolicProg lp.fnEnv -∗
      (ℓ_r ↦addr a_r) -∗
      (LLBC.Iris.shrLoanTok γt ℓ_r q_r u_r -∗ rawShrTok γt ℓ_r F_r.toShrFrac u_r) -∗
      _root_.Iris.CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_f) γ_sh_f
        (LLBC.Iris.P_pcell a_r .int cid_f γ_sh_f) -∗
      _root_.Iris.CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_v) γ_sh_v
        (LLBC.Iris.P_pcell (a_r.shift 1) τ cid_v γ_sh_v) -∗
      LLBC.Iris.NaCInv.na_cinv γt.naPool (LLBC.Iris.unsyncN .@ rcid) γ_na
        (P_refcell τ (LLBC.Iris.evalTySem LLBC.Iris.LLBCGS.adtEnv τ) γt a_r rcid γ_rd γ_pk γ_sh_f γ_sh_v cid_f cid_v) -∗
      LLBC.Iris.NaCInv.own γ_na q_r -∗
      _root_.Iris.CancelableInvariant.own γ_sh_f q_r -∗
      LLBC.Iris.pcellPark cid_v (1 : _root_.Iris.Qp).half q_r.half.half -∗
      _root_.Iris.CancelableInvariant.own γ_sh_v q_r.half.half -∗
      _root_.Iris.CancelableInvariant.own γ_sh_v q_r.half -∗
      refCellModel rcid (1 : _root_.Iris.Qp).half (hv_spec, (-1 : Int)) -∗
      refCellPark γ_pk 1 q_idle -∗
      (a_r.shift 1 ↦slice vs_old) -∗
      (LLBC.Iris.evalTySem LLBC.Iris.LLBCGS.adtEnv τ).own γt v_old vs_old -∗
      LLBC.Iris.ownVal γt v_env vs_env -∗
      rawShrTokBag γt (shr_env.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) -∗
      LLBC.Iris.LLBCThread γt -∗
      (retBlock ↦sz τ_ret.sizeof) -∗
      (⟨retBlock, 0⟩ ↦slice List.replicate τ_ret.sizeof .bot) -∗
      (b_r ↦sz 1) -∗ (⟨b_r, 0⟩ ↦cell .ptr a_r) -∗
      (b_env ↦sz τ_env.sizeof) -∗ (⟨b_env, 0⟩ ↦slice vs_env) -∗
      (b_flag ↦sz 1) -∗ (⟨b_flag, 0⟩ ↦cell c_flag) -∗
      (b_cond ↦sz 1) -∗ (⟨b_cond, 0⟩ ↦cell c_cond) -∗
      (b_ptrv ↦sz 1) -∗ (⟨b_ptrv, 0⟩ ↦cell c_ptrv) -∗
      wpWith (MSpecs γt) E i.Φ_panic
        (ITree.bind
          (cbSem [toDataValD (eraseTyData (toSymbolicTy τ)) z_enter,
              toDataVal (toSymbolicTy τ_env) env])
          fun (hv_ret, backClosures) =>
            match backClosures with
            | back0 :: _ =>
              ITree.bind (back0 []) fun loan_dvs =>
                match loan_dvs, LLBCSharp.ofDataVal (toSymbolicTy τ_ret) hv_ret with
                | [hv_new], some r_ret =>
                  ITree.bind
                    (SpecE.call "refcell" "mut_exit"
                      [.adt "RefCell" (.nat rcid), hv_new] (.data .unit) (some (1, .bot τ)))
                    fun _ => .ret r_ret
                | _, _ => ITree.ub
            | [] => ITree.ub)
        (fun r_ret => i.Ψ_itree
          (wrapReturnData (refcellWithBorrowMutSigOf τ τ_env τ_ret rs_env name).toSymbolicStub
            (cast (by
              rw [LLBCSharp.EraseReturn,
                refcellWithBorrowMutSig_noMut τ τ_env τ_ret rs_env name hnb_env hnb_ret]
              simp [refcellWithBorrowMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]) r_ret))) -∗
      WP (Expr.seq
          (.store (.val (.val [.ptr ⟨b_ptrv, 0⟩]))
            (.proj (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 1) 0))
          (.seq (.store (.val (.val [.ptr ⟨retBlock, 0⟩]))
              (.call cbName [.load (.val (.val [.ptr ⟨b_ptrv, 0⟩])) 1,
                .load (.val (.val [.ptr ⟨b_env, 0⟩])) τ_env.sizeof]))
            (.seq (.store (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0)
                (.val (.val [.lit (.int 0)])))
              (.val (.eff .ret))))) @ st; E
        {{ w, WP ((EctxItem.callWrap [b_r, b_env, b_flag, b_cond, b_ptrv]
              retBlock τ_ret.sizeof).fillItem (.val w)) @ st; E
            {{ w', LLBC.Iris.LLBCThread γt ∗ funSpecPost γt E i w' }} }} := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  have hno0_shr_env : ∀ x ∈ shr_env, x.1 ≠ 0 :=
    shrTokMatch_not_region_of_symTyHasRegion_false hno0_env htm₁ hshr_env
  have hplain_old_sym : OwnPlainValTy (toSymbolicTy τ) v_old hv_spec := by
    apply OwnPlainValTy.to_llbc.mpr
    simpa [toLLBCTy_toSymbolicTy] using hplain_old
  have hne_env : vs_env ≠ [] := by
    have := τ_env.sizeof_pos
    intro h; subst h; simp at hlen_env; omega
  have h_ret : eraseTy (toSymbolicTy τ_ret) =
      LLBCSharp.EraseReturn (E := SpecE)
        (refcellWithBorrowMutSigOf τ τ_env τ_ret rs_env name).toSymbolicStub := by
    rw [LLBCSharp.EraseReturn, refcellWithBorrowMutSig_noMut τ τ_env τ_ret rs_env name hnb_env hnb_ret]
    simp [refcellWithBorrowMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]
  iintro #Hall #Haddr_r Hrest_r #Hcf #Hcv #Hna Hona Hof Hpkv_half Hov_half Hov2
    Hm_mut_half Hpk_idle Hsl_v HI_old Hown_env Htoks_env Hth
    Hret_sz Hret_sl Hbr_sz Hbr_c Henv_sz Henv_sl Hbf_sz Hbf Hbc_sz Hbc Hbp_sz Hbp Hwp_cb
  imod (LLBC.Iris.loanAddrTok_alloc (a_r.shift 1)) with ⟨%ℓ_v, #Haddr_v⟩
  icases (LLBC.Iris.evalTySem_own_iff_ownVal hplain_old).mp $$ HI_old with Hown_old
  ihave Hown_cells_old : LLBC.Iris.ownValCells (GF := GF) γt (a_r.shift 1) v_old $$ [Hsl_v Hown_old]
  · iapply (LLBC.Iris.ownValCells_iff_ownVal hplain_old_sym.to_ownPlainVal.hasOuterLoan_false).mpr
    iexists vs_old; iframe Hsl_v Hown_old
  iapply wp_seq
  iapply _root_.Iris.twp.to_wp
  have hb_ptrv1 :
      Expr.store (.val (.val [.ptr ⟨b_ptrv, 0⟩]))
        (.proj (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 1) 0) =
      (EctxItem.storeR (.val (.val [.ptr ⟨b_ptrv, 0⟩]))).fillItem
        (.proj (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 1) 0) := rfl
  rw [hb_ptrv1]
  iapply (twp_bind_fillItem (.storeR (.val (.val [.ptr ⟨b_ptrv, 0⟩]))))
  have hb_ptrv1b :
      Expr.proj (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 1) 0 =
      (EctxItem.proj 0).fillItem (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 1) := rfl
  rw [hb_ptrv1b]
  iapply (twp_bind_fillItem (.proj 0))
  have hb_ptrv2 :
      Expr.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 1 =
      (EctxItem.proj 1).fillItem (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) := rfl
  rw [hb_ptrv2]
  iapply (twp_bind_fillItem (.proj 1))
  iapply twp_load_cell $$ Hbr_c
  iintro Hbr_c'
  dsimp only [EctxItem.fillItem]
  iapply twp_proj
  iapply twp_proj
  rw [show (a_r.shift 1).shift 0 = a_r.shift 1 by cases a_r; rfl]
  iapply twp_store_cell $$ Hbp
  iintro Hbp'
  iintro !>
  iapply wp_seq
  have hb_call_store :
      Expr.store (.val (.val [.ptr ⟨retBlock, 0⟩]))
        (.call cbName [.load (.val (.val [.ptr ⟨b_ptrv, 0⟩])) 1,
            .load (.val (.val [.ptr ⟨b_env, 0⟩])) τ_env.sizeof]) =
      (EctxItem.storeR (.val (.val [.ptr ⟨retBlock, 0⟩]))).fillItem
        (.call cbName [.load (.val (.val [.ptr ⟨b_ptrv, 0⟩])) 1,
            .load (.val (.val [.ptr ⟨b_env, 0⟩])) τ_env.sizeof]) := rfl
  rw [hb_call_store]
  iapply (wp_bind_fillItem (.storeR (.val (.val [.ptr ⟨retBlock, 0⟩]))))
  have hb_arg0 :
      Expr.call cbName [.load (.val (.val [.ptr ⟨b_ptrv, 0⟩])) 1,
          .load (.val (.val [.ptr ⟨b_env, 0⟩])) τ_env.sizeof] =
      (EctxItem.callArg cbName [] [.load (.val (.val [.ptr ⟨b_env, 0⟩])) τ_env.sizeof]).fillItem
        (.load (.val (.val [.ptr ⟨b_ptrv, 0⟩])) 1) := rfl
  rw [hb_arg0]
  iapply (wp_bind_fillItem (.callArg cbName [] _))
  iapply wp_load_cell $$ Hbp'
  iintro !> Hbp''
  dsimp only [EctxItem.fillItem, EctxItem.valExprs, List.map, List.nil_append]
  have hb_arg1 :
      Expr.call cbName [.val (.val [.ptr (a_r.shift 1)]),
          .load (.val (.val [.ptr ⟨b_env, 0⟩])) τ_env.sizeof] =
      (EctxItem.callArg cbName [[.ptr (a_r.shift 1)]] []).fillItem
        (.load (.val (.val [.ptr ⟨b_env, 0⟩])) τ_env.sizeof) := rfl
  rw [hb_arg1]
  iapply (wp_bind_fillItem (.callArg cbName [[.ptr (a_r.shift 1)]] []))
  iapply (wp_load hlen_env hne_env) $$ Henv_sl
  iintro !> Henv_sl'
  dsimp only [EctxItem.fillItem, EctxItem.valExprs, List.map, List.cons_append, List.nil_append]
  let i_cb : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := SpecE) lp.toSymbolicProg :=
    { fnName := cbName
      fd := cbDecl
      hfd := hfind_cb_decl
      arg_pls := [[.ptr (a_r.shift 1)], vs_env]
      arg_llbcs := [.borrowMut ℓ_v v_old, v_env]
      arg_hvs := [hv_spec, toDataVal (toSymbolicTy τ_env) env]
      shrArgs := shr_env
      hlen_pls := by rw [hcb_params]; rfl
      Φ_panic := i.Φ_panic
      Ψ_itree := fun (hv_ret, backClosures) =>
        wpWith (MSpecs γt) E i.Φ_panic
          (match backClosures with
          | back0 :: _ =>
            ITree.bind (back0 []) fun loan_dvs =>
              match loan_dvs, LLBCSharp.ofDataVal (toSymbolicTy τ_ret) hv_ret with
              | [hv_new], some r_ret =>
                ITree.bind
                  (SpecE.call "refcell" "mut_exit"
                    [.adt "RefCell" (.nat rcid), hv_new] (.data .unit) (some (1, .bot τ)))
                  fun _ => .ret r_ret
              | _, _ => ITree.ub
          | [] => ITree.ub)
          (fun r_ret => i.Ψ_itree
            (wrapReturnData (refcellWithBorrowMutSigOf τ τ_env τ_ret rs_env name).toSymbolicStub
              (cast h_ret r_ret))) }
  rw [show [Expr.val (RtVal.val [.ptr (a_r.shift 1)]), Expr.val (RtVal.val vs_env)] =
      EctxItem.valExprs [[.ptr (a_r.shift 1)], vs_env] from rfl]
  ihave Hcb_lwp : LLBC.Iris.LWP γt (Expr.call cbName (EctxItem.valExprs [[.ptr (a_r.shift 1)], vs_env]))
      st E (funSpecPost γt E i_cb) $$ [Hown_cells_old Hown_env Htoks_env Hwp_cb]
  · ihave Hall' :
        (∀ i' : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := SpecE) lp.toSymbolicProg,
          funSpecPre γt E lp.fnEnv i' -∗
            LLBC.Iris.LWP γt (Expr.call i'.fnName (EctxItem.valExprs i'.arg_pls)) st E (funSpecPost γt E i')) $$ []
    · unfold LLBCSharp.IrisWP.ProgFnSpecs LLBC.Iris.LAllFnSpecs
        LLBCSharp.IrisWP.funSpecFn LLBCSharp.IrisWP.funSpecArgs
      iexact Hall
    iapply Hall' $$ %i_cb
    unfold funSpecPre
    dsimp only [i_cb]
    iexists cbSem
    isplitl []
    · ipureintro
      refine ⟨hfind_cb_sem, by rw [hcb_params]; rfl, by rw [hcb_params]; rfl, ?_, ?_⟩
      · rw [hcb_params]
        dsimp only [refcellMutCbSigOf, LLBC.FunSig.toSymbolicStub, List.map, toSymbolicTy]
        exact List.Forall₂.cons (.mut hnb_τ hplain_old_sym) (List.Forall₂.cons htm₁ .nil)
      · rw [hcb_params]
        simp only [refcellMutCbSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          List.map, List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, llbcShrLeaves]
        exact hshr_env
    isplitl [Hown_cells_old Hown_env]
    · rw [List.zip_cons_cons, List.zip_cons_cons, List.zip_nil_left,
        (BigSepL.bigSepL_cons).to_eq, (BigSepL.bigSepL_cons).to_eq,
        (BigSepL.bigSepL_nil).to_eq, (_root_.Iris.BI.sep_emp).to_eq]
      dsimp only [Prod.fst, Prod.snd]
      isplitl [Hown_cells_old]
      · isplitl []
        · ipureintro; exact hplain_old_sym.to_ownPlainVal.isLLBC
        · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
          isplitl []
          · iexists (a_r.shift 1); iframe Haddr_v; ipureintro; rfl
          · iexists (a_r.shift 1)
            isplitl []; · iexact Haddr_v
            · iexact Hown_cells_old
      · isplitl []
        · ipureintro; exact his_env
        · iexact Hown_env
    isplitl [Htoks_env]; · iexact Htoks_env
    · iintro !>
      dsimp only [wpMWith, i_cb]
      rw [hms_eq, hz_enter, ← wpWith_bind_eq]
      iexact Hwp_cb
  ihave Hcb_wp : WP (Expr.call cbName (EctxItem.valExprs [[.ptr (a_r.shift 1)], vs_env]))
      @ st; E {{ w, LLBC.Iris.LLBCThread γt ∗ funSpecPost γt E i_cb w }} $$ [Hcb_lwp Hth]
  · irevert Hcb_lwp; unfold LLBC.Iris.LWP; iintro Hcb_lwp; iapply Hcb_lwp $$ Hth
  iapply (wp_wand
    (Φ := fun w => iprop(LLBC.Iris.LLBCThread γt ∗ funSpecPost γt E i_cb w))) $$ Hcb_wp
  iintro %w ⟨Hth', Hw⟩
  cases w with
  | eff eff =>
    cases eff with
    | panic =>
      dsimp only [funSpecPost]
      rw [show (Expr.val (RtVal.val [PL.Cell.ptr ⟨retBlock, 0⟩])).store (Expr.val (RtVal.eff .panic)) =
          (EctxItem.storeR (Expr.val (RtVal.val [PL.Cell.ptr ⟨retBlock, 0⟩]))).fillItem
            (Expr.val (RtVal.eff .panic)) from rfl]
      iapply (wp_bubble_eff (Ki := .storeR (.val (.val [.ptr ⟨retBlock, 0⟩]))) rfl)
      iintro !>
      iapply wp_callWrap_panic
      iintro !>
      dsimp only
      isplitl [Hth']; · iexact Hth'
      · iexact Hw
    | _ =>
      irevert Hw; dsimp only [funSpecPost]; iintro Hw
      iexfalso; iexact Hw
  | val vs_ret =>
    have hmut_cb : cbDecl.hasMutSignature = Bool.true := by
      unfold LLBCSharp.FunDecl.hasMutSignature
      rw [hcb_emitBack, hcb_params, hcb_retTy]
      simp [refcellMutCbSigOf, LLBC.FunSig.toSymbolicStub,
        toSymbolicTy, LLBCSharp.Ty.hasMutBorrows]
    irevert Hw
    dsimp only [funSpecPost, i_cb]
    rw [hcb_emitBack, Bool.not_false, hmut_cb, hcb_params, hcb_retTy, hcb_regions]
    rw [show (refcellMutCbSigOf τ τ_env τ_ret rs_env cbName).toSymbolicStub.params =
        [("x", .refMut 0 (toSymbolicTy τ)), ("env", toSymbolicTy τ_env)] from rfl,
      show (refcellMutCbSigOf τ τ_env τ_ret rs_env cbName).regions = 0 :: rs_env from rfl]
    simp only [↓reduceIte, List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons, List.flatMap_nil]
    iintro ⟨%v_ret_llbc, %hv_ret, %backHVs_cb, %shrRets_cb,
      ⟨%hlen_ret, %his_ret, %hloan_ret, %hsz_ret, %htm_ret, %hlen_backs_cb, %hshr_ret⟩,
      Hown_ret, Htoks_ret, HΨ_cb, Habs_cb⟩
    rcases backHVs_cb with _ | ⟨back0, backHVs_tail⟩
    · cases hlen_backs_cb
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen_backs_cb
    have hne_bot_ret : List.replicate τ_ret.sizeof PL.Cell.bot ≠ [] := by
      have := τ_ret.sizeof_pos
      intro h; have h0 := congrArg List.length h; simp at h0; omega
    have hlen_bot_ret : vs_ret.length = (List.replicate τ_ret.sizeof PL.Cell.bot).length := by
      simpa [toSymbolicTy_sizeof_eq] using hlen_ret
    have hlen_ret' : vs_ret.length = τ_ret.sizeof := by
      simpa [toSymbolicTy_sizeof_eq] using hlen_ret
    have hno0_shr_ret : ∀ x ∈ shrRets_cb, x.1 ≠ 0 :=
      shrTokMatch_not_region_of_symTyHasRegion_false hno0_ret htm_ret hshr_ret
    obtain ⟨r_ret, hof_ret⟩ := ofDataVal_exists_of_tyMatchesLLBC htm_ret hshr_ret
    irevert Habs_cb
    rw [List.zip_cons_cons, (BigSepL.bigSepL_cons).to_eq]
    iintro ⟨Habs0, Habs_tail⟩
    have hloans0 : llbcLoansAt 0 (toSymbolicTy τ_ret) v_ret_llbc = [] :=
      llbcLoansAt_eq_nil_of_hasMutBorrows_false hnb_ret v_ret_llbc
    have hloans_arg0 : llbcLoansAt 0 (.refMut 0 (toSymbolicTy τ)) (.borrowMut ℓ_v v_old) =
        [(ℓ_v, toSymbolicTy τ)] := rfl
    have hloans_env0 : llbcLoansAt 0 (toSymbolicTy τ_env) v_env = [] :=
      llbcLoansAt_eq_nil_of_hasMutBorrows_false hnb_env v_env
    have hshrIn0 : shrTokAt 0 shrRets_cb = [] := shrTokAt_eq_nil_of_forall hno0_shr_ret
    have hshrOut0 : shrTokAt 0 shr_env = [] := shrTokAt_eq_nil_of_forall hno0_shr_env
    irevert Habs0
    simp only [hloans0, hloans_arg0, hloans_env0, List.append_nil, hshrIn0, hshrOut0]
    dsimp only [ConcreteAbsInterpG]
    iintro H_abs0
    ihave H_back0_elim :
        (∀ loanHVs Φ_panic Ψ,
          ⌜loanHVs.length = ([] : List (LLBC.Loan × LLBCSharp.Ty)).length⌝ -∗
            wpMWith E Φ_panic (back0 loanHVs) Ψ -∗
              absMutLoanInputs γt id [] loanHVs -∗
                rawShrTokBag γt [] ={E}=∗
                  ∃ retHVs, ⌜retHVs.length = [(ℓ_v, toSymbolicTy τ)].length⌝ ∗
                    Ψ retHVs ∗ absMutBorrowOutputs γt id [(ℓ_v, toSymbolicTy τ)] retHVs ∗
                    rawShrTokBag γt []) $$ [H_abs0]
    · iapply _root_.Iris.BI.and_elim_r; iexact H_abs0
    iapply (wp_store hne_bot_ret hlen_bot_ret) $$ Hret_sl
    iintro !> Hret_sl'
    dsimp only
    iintro !>
    iapply _root_.Iris.fupd_wp
    imod HΨ_cb with Hwp_after_cb
    irevert Hwp_after_cb
    dsimp only [wpMWith]
    rw [wpWith_bind_eq]
    iintro Hwp_after_cb
    irevert H_back0_elim
    rw [hms_eq]
    iintro H_back0_elim
    ispecialize H_back0_elim $$ %([] : List LLBCSharp.DataVal) %i.Φ_panic %_
      [] Hwp_after_cb [] []
    · ipureintro; rfl
    · simp only [absMutLoanInputs]; ipureintro; trivial
    · simp only [rawShrTokBag]; ipureintro; trivial
    imod H_back0_elim with ⟨%loan_dvs, %hlen_loan_dvs, Hwp_exit, Habs_mut_out, _⟩
    obtain ⟨hv_new, rfl⟩ : ∃ hv_new, loan_dvs = [hv_new] := by
      rcases loan_dvs with _ | ⟨x, _ | _⟩
      · cases hlen_loan_dvs
      · exact ⟨x, rfl⟩
      · cases hlen_loan_dvs
    irevert Hwp_exit
    rw [hof_ret]
    dsimp only [SpecE.call]
    rw [wpWith_bind_eq]
    iintro Hwp_exit
    dsimp only [absMutBorrowOutputs]
    icases Habs_mut_out with ⟨⟨%v_new_llbc, Hmut_tok_new, %hplain_new_sym⟩, _⟩
    have hplain_new_llbc : LLBC.OwnPlainValTyLLBC τ v_new_llbc hv_new := by
      rw [← toLLBCTy_toSymbolicTy τ]; exact OwnPlainValTy.to_llbc.mp hplain_new_sym
    irevert Hmut_tok_new; dsimp only [id]; iintro Hmut_tok_new
    icases (LLBC.Iris.mutLoanTok_iff_ownVal hplain_new_sym.to_ownPlainVal.hasOuterLoan_false).mp $$ Hmut_tok_new with
      ⟨%a_v', %vs_new, #Haddr_v', Hsl_v_new, Hown_new⟩
    icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr_v Haddr_v' with %ha_v_eq
    subst ha_v_eq
    icases (LLBC.Iris.evalTySem_own_iff_ownVal hplain_new_llbc).mpr $$ Hown_new with HI_new
    icases (_root_.Iris.BI.persistent_entails_left
        ((LLBC.Iris.evalTySem LLBC.Iris.LLBCGS.adtEnv τ).own_wf γt v_new_llbc vs_new)) $$ HI_new with
      ⟨HI_new, ⟨%hlen_vs_new, _⟩⟩
    have hlen_vs_new' : vs_new.length = τ.sizeof :=
      hlen_vs_new.trans hplain_new_llbc.sizeof_eq
    have hspec_exit :
        refcellMagicSpec (hlc := hlc) (GF := GF) γt
          { domain := "refcell", op := "mut_exit",
            args := [.adt "RefCell" (.nat rcid), hv_new],
            extra := some (1, .bot τ), ret := .data .unit } =
        some
          { Idx := Unit
            Pre := fun _ => iprop(⌜LLBCSharp.DataValHasTy hv_new (eraseTyData (toSymbolicTy τ))⌝)
            Post := fun _ _ => iprop(refCellModel rcid (1 : _root_.Iris.Qp).half (hv_new, 0)) } := by
      simp only [refcellMagicSpec]
    imod (wpWith_refcell_unpack hm'
        { domain := "refcell", op := "mut_exit",
          args := [.adt "RefCell" (.nat rcid), hv_new],
          extra := some (1, .bot τ), ret := .data .unit } rfl _ _ hspec_exit) $$ Hwp_exit with
      ⟨%_, _, Hpost_exit⟩
    irevert Hth'
    unfold LLBC.Iris.LLBCThread
    iintro ⟨%Ω', %hΩ'_wf, Hloc', Hcells', HnaPool_exit⟩
    ihave Hona' : LLBC.Iris.NaCInv.own (GF := GF) γ_na (q_r.half + q_r.half) $$ [Hona]
    · rw [_root_.Iris.Qp.half_add_half]; iexact Hona
    icases (Fractional.fractional (Φ := fun q => LLBC.Iris.NaCInv.own (GF := GF) γ_na q)
        q_r.half q_r.half).mp $$ Hona' with ⟨Hona1, Hona2⟩
    ihave Hof' : _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_f (q_r.half + q_r.half) $$ [Hof]
    · rw [_root_.Iris.Qp.half_add_half]; iexact Hof
    icases (Fractional.fractional (Φ := fun q => _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_f q)
        q_r.half q_r.half).mp $$ Hof' with ⟨Hof1, Hof2⟩
    imod (LLBC.Iris.NaCInv.acc (CoPset.subseteq_trans (unsyncN_rcid_sub_syncN rcid) hsub)
        (CoPset.subseteq_top)) $$ Hna Hona1 HnaPool_exit with ⟨Hlat_exit, HnaPool_open_exit, Hclose_na_exit⟩
    -- Note: we use `timeless` or run `store`? Wait: `Hlat_exit` has a `▷`!
    -- Running `wp_load_cell` on `Hbr_c'` strips that `▷` first before we inspect `Hlat_exit`!
    imodintro
    iapply wp_seq
    have hb_st0 :
        Expr.store (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0) (.val (.val [.lit (.int 0)])) =
        (EctxItem.storeL [.lit (.int 0)]).fillItem
          (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0) := rfl
    rw [hb_st0]
    iapply (wp_bind_fillItem (.storeL [.lit (.int 0)]))
    have hb_st1 :
        Expr.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0 =
        (EctxItem.proj 0).fillItem (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) := rfl
    rw [hb_st1]
    iapply (wp_bind_fillItem (.proj 0))
    iapply wp_load_cell $$ Hbr_c'
    iintro !> Hbr_c''
    iapply _root_.Iris.fupd_wp
    irevert Hlat_exit
    unfold P_refcell
    iintro Hlat_exit
    icases Hlat_exit with (Hidle | Hmut | Hread)
    · icases Hidle with ⟨%_, %_, %_, -, -, -, Hmauth_bad, -⟩
      icases refCellModel_agree $$ Hm_mut_half Hmauth_bad with %hbad
      injection hbad with _ hbad_z
      exact absurd hbad_z (by omega)
    · icases Hmut with ⟨%hv_m, Hff_m, Hfv_none_m, Hmauth_m, Hrd_empty_m⟩
      imod (refCellModel_update (_root_.Iris.Qp.half_add_half 1) (hv_new, (0 : Int))) $$
          Hmauth_m Hm_mut_half with ⟨Hmauth_new, Hm_exit⟩
      imod Hpost_exit $$ %() Hm_exit with HΨ_fin
      irevert HΨ_fin
      rw [wpWith_ret]
      iintro HΨ_fin
      imod (LLBC.Iris.pcell_checkout
          (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN cid_f) hsub)) $$
          Hcf Hof1 Hff_m with ⟨%_, Hsl_f_exit, Hff_none_exit, Hpkf_half_exit, Hof_half_exit⟩
      icases (pointsToSlice_singleton a_r (.own 1) (.lit (.int (-1)))).mp $$ Hsl_f_exit with Har_c_exit
      imodintro
      dsimp only [EctxItem.fillItem]
      iapply wp_proj
      iintro !>
      rw [show a_r.shift 0 = a_r by cases a_r; rfl]
      iapply wp_store_cell $$ Har_c_exit
      iintro !> Har_c_zero
      iintro !>
      iapply wp_val
      ihave Hbr_sl'' : (⟨b_r, 0⟩ ↦slice [.ptr a_r]) $$ [Hbr_c'']
      · iapply (pointsToSlice_singleton ⟨b_r, 0⟩ (.own 1) (.ptr a_r)).mpr; iexact Hbr_c''
      ihave Hbf_sl : (⟨b_flag, 0⟩ ↦slice [c_flag]) $$ [Hbf]
      · iapply (pointsToSlice_singleton ⟨b_flag, 0⟩ (.own 1) c_flag).mpr; iexact Hbf
      ihave Hbc_sl : (⟨b_cond, 0⟩ ↦slice [c_cond]) $$ [Hbc]
      · iapply (pointsToSlice_singleton ⟨b_cond, 0⟩ (.own 1) c_cond).mpr; iexact Hbc
      ihave Hbp_sl'' : (⟨b_ptrv, 0⟩ ↦slice [.ptr (a_r.shift 1)]) $$ [Hbp'']
      · iapply (pointsToSlice_singleton ⟨b_ptrv, 0⟩ (.own 1) (.ptr (a_r.shift 1))).mpr; iexact Hbp''
      irevert Henv_sz; rw [← hlen_env]; iintro Henv_sz
      iapply _root_.Iris.wp_fupd
      iapply (wp_callWrap_ret
        [(b_r, [.ptr a_r]), (b_env, vs_env), (b_flag, [c_flag]),
          (b_cond, [c_cond]), (b_ptrv, [.ptr (a_r.shift 1)])]
        (localBlocks := [b_r, b_env, b_flag, b_cond, b_ptrv])
        (retSz := τ_ret.sizeof) (v_ret := vs_ret) rfl hlen_ret') $$
        [Hbr_sz Hbr_sl'' Henv_sz Henv_sl' Hbf_sz Hbf_sl Hbc_sz Hbc_sl Hbp_sz Hbp_sl'']
        Hret_sz Hret_sl'
      · dsimp only [ownBlocks]
        iframe Hbr_sz Hbr_sl'' Henv_sz Henv_sl' Hbf_sz Hbf_sl Hbc_sz Hbc_sl Hbp_sz Hbp_sl''
      · iintro !>
        ihave Hsl_f_zero : (a_r ↦slice [.lit (.int 0)]) $$ [Har_c_zero]
        · iapply (pointsToSlice_singleton a_r (.own 1) (.lit (.int 0))).mpr; iexact Har_c_zero
        imod (LLBC.Iris.pcell_checkin
            (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN cid_f) hsub)
            (vs' := [.lit (.int 0)])) $$ Hcf [] Hsl_f_zero Hff_none_exit Hpkf_half_exit Hof_half_exit with
          ⟨Hff_zero, Hof1'⟩
        · ipureintro; rfl
        imod (LLBC.Iris.pcell_checkin
            (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN cid_v) hsub)
            (vs' := vs_new)) $$ Hcv [] Hsl_v_new Hfv_none_m Hpkv_half Hov_half with
          ⟨Hfv_new, Hov1'⟩
        · ipureintro; exact hlen_vs_new'
        ihave Hof_full' : _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_f q_r $$ [Hof1' Hof2]
        · have hc := (Fractional.fractional (Φ := fun q => _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_f q)
              q_r.half q_r.half).mpr
          rw [_root_.Iris.Qp.half_add_half] at hc
          iapply hc; iframe Hof1' Hof2
        ihave Hov_full' : _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_v q_r $$ [Hov1' Hov2]
        · have hc := (Fractional.fractional (Φ := fun q => _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_v q)
              q_r.half q_r.half).mpr
          rw [_root_.Iris.Qp.half_add_half] at hc
          iapply hc; iframe Hov1' Hov2
        imod Hclose_na_exit $$ [Hff_zero Hfv_new HI_new Hmauth_new Hrd_empty_m Hpk_idle HnaPool_open_exit] with
          ⟨Hona1', HnaPool_fin⟩
        · iframe HnaPool_open_exit
          inext
          ileft
          iexists v_new_llbc, hv_new, q_idle
          isplitl []; · ipureintro; exact hplain_new_llbc
          isplitl [Hff_zero]; · iexact Hff_zero
          isplitl [Hfv_new HI_new]; · unfold cellInnerPerm; iexists vs_new; iframe Hfv_new HI_new
          iframe Hmauth_new Hrd_empty_m Hpk_idle
        ihave Hona_full' : LLBC.Iris.NaCInv.own (GF := GF) γ_na q_r $$ [Hona1' Hona2]
        · have hc := (Fractional.fractional (Φ := fun q => LLBC.Iris.NaCInv.own (GF := GF) γ_na q)
              q_r.half q_r.half).mpr
          rw [_root_.Iris.Qp.half_add_half] at hc
          iapply hc; iframe Hona1' Hona2
        ihave Hshr_r_back : LLBC.Iris.shrLoanTok (GF := GF) γt ℓ_r q_r u_r $$
            [Hof_full' Hov_full' Hona_full']
        · unfold LLBC.Iris.shrLoanTok
          iexists a_r; iframe Haddr_r
          rw [hu_r_eq]
          dsimp only [LLBC.Iris.shrValCells]
          rw [hrc_adt τ]
          dsimp only [refCellSemAdtEntry]
          unfold refCellAdtShr P_refcell
          iexists rcid, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_na, cid_f, cid_v
          isplitl []
          · ipureintro; refine ⟨rfl, haux_r_eq, fun h => ?_⟩
            exact @LLBC.Iris.evalTySem_send hlc GF _ τ h
          iframe Hcf Hof_full' Hcv Hov_full' Hna Hona_full'
        ihave Hraw_r : rawShrTok (GF := GF) γt ℓ_r F_r.toShrFrac u_r $$ [Hrest_r Hshr_r_back]
        · unfold rawShrTok shrLoanTokFrac; iapply Hrest_r $$ Hshr_r_back
        imod HΨ_fin with HΨ_fin
        ihave HΨ_fin' : i.Ψ_itree
            (wrapReturnData (refcellWithBorrowMutSigOf τ τ_env τ_ret rs_env name).toSymbolicStub
              (cast h_ret r_ret)) $$ [HΨ_fin]
        · dsimp only [LLBC.FunSig.toSymbolicStub]; iexact HΨ_fin
        imodintro
        isplitl [Hloc' Hcells' HnaPool_fin]
        · iexists Ω'; isplitl []; · ipureintro; exact hΩ'_wf
          · iframe Hloc' Hcells' HnaPool_fin
        have hpack := refcell_with_borrow_mut_pack_post (γt := γt) (E := E) τ τ_env τ_ret rs_env hnb_env hnb_ret
            hno0_env hno0_ret hrs_nd name hi_fd h_ret hshr_eq harg_llbc_eq
            hno0_shr_env ℓ_v v_old vs_ret v_ret_llbc hv_ret shrRets_cb backHVs_tail hlen_backs_cb
            hlen_ret' his_ret hloan_ret hsz_ret htm_ret hshr_ret hno0_shr_ret r_ret hof_ret
        dsimp only [funSpecPost, ConcreteAbsInterpG, wpMWith] at hpack
        rw [hms_eq] at hpack
        dsimp only
        iapply hpack $$ Hraw_r Hown_ret Htoks_ret HΨ_fin' Habs_tail
    · icases Hread with ⟨%guards, %_, %_, %_, %_, %_, ⟨-, %hne_g, -⟩, -, -, -, Hmauth_bad, -⟩
      icases refCellModel_agree $$ Hm_mut_half Hmauth_bad with %hbad
      injection hbad with _ hbad_z
      have : 1 ≤ guards.length := by
        cases guards with
        | nil => exact absurd rfl hne_g
        | cons _ _ => simp
      exact absurd hbad_z (by omega)

theorem refcellWithBorrowMut_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [RefCellRcGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (τ τ_env τ_ret : LLBC.Ty) (rs_env : List LLBC.RegionVar)
    (hnb_τ : (toSymbolicTy τ).hasBorrows = Bool.false)
    (hnb_env : (toSymbolicTy τ_env).hasMutBorrows = Bool.false)
    (hnb_ret : (toSymbolicTy τ_ret).hasMutBorrows = Bool.false)
    (hno0_env : symTyHasRegion 0 (toSymbolicTy τ_env) = Bool.false)
    (hno0_ret : symTyHasRegion 0 (toSymbolicTy τ_ret) = Bool.false)
    (hrs_nd : (0 :: rs_env).Nodup)
    {cbSem : LLBCSharp.FnSem SpecE} {name cbName : String}
    (hfind_sem : lp.fnEnv name =
      some (refcellWithBorrowMutExternOf τ τ_env τ_ret rs_env hnb_env hnb_ret cbSem name cbName).fSem)
    {cbDecl : LLBCSharp.FunDecl}
    (hfind_cb_decl : lp.toSymbolicProg.findFun? cbName = some cbDecl)
    (hcb_regions : cbDecl.regions = (refcellMutCbSigOf τ τ_env τ_ret rs_env cbName).regions)
    (hcb_params : cbDecl.params = (refcellMutCbSigOf τ τ_env τ_ret rs_env cbName).toSymbolicStub.params)
    (hcb_retTy : cbDecl.retTy = toSymbolicTy τ_ret)
    (hcb_emitBack : cbDecl.emitBack = Bool.false)
    (hfind_cb_sem : lp.fnEnv cbName = some cbSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasRefCellAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)) →
    HasRefcellMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp
      (refcellWithBorrowMutExternOf τ τ_env τ_ret rs_env hnb_env hnb_ret cbSem name cbName) := by
  intro instGS hrc_adt hm
  letI := instGS
  refine externFnBodySound_of_fnLean
    (ef := refcellWithBorrowMutExternOf τ τ_env τ_ret rs_env hnb_env hnb_ret cbSem name cbName)
    (fLean := refcellWithBorrowMutFnOf τ τ_env τ_ret rs_env hnb_env hnb_ret cbSem name)
    hfind_sem rfl ?_
  intro instGS' γt E hsub i hi_fn hi_fd args hl_llbc hl_hvs hargs_eq htm hshr
  letI := instGS'
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  have hm' : @HasRefcellMagicSpecs hlc GF instGS' (PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)) _ MSpecs :=
    hasRefcellMagicSpecs_of_gs_eq (rfl : instGS = instGS') hm
  dsimp only [refcellWithBorrowMutExternOf, ExternFun.ofFnLean,
    refcellWithBorrowMutSigOf, LLBC.FunSig.toSymbolicStub, EraseTuple, List.map]
    at args hl_llbc hargs_eq htm hshr
  have hlen_pls : i.arg_pls.length = 2 := by
    have h := i.hlen_pls; simpa [hi_fd, refcellWithBorrowMutSigOf] using h
  obtain ⟨vs_r, vs_env, hvs_eq⟩ : ∃ vs_r vs_env, i.arg_pls = [vs_r, vs_env] := by
    rcases hx : i.arg_pls with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
    · rw [hx] at hlen_pls; cases hlen_pls
    · rw [hx] at hlen_pls; cases hlen_pls
    · exact ⟨v0, v1, rfl⟩
    · rw [hx] at hlen_pls; cases hlen_pls
  have hlen_llbc : i.arg_llbcs.length = 2 := by simpa [refcellWithBorrowMutSigOf] using hl_llbc
  obtain ⟨v_r, v_env, hv_arg_eq⟩ : ∃ v_r v_env, i.arg_llbcs = [v_r, v_env] := by
    rcases hx : i.arg_llbcs with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
    · rw [hx] at hlen_llbc; cases hlen_llbc
    · rw [hx] at hlen_llbc; cases hlen_llbc
    · exact ⟨v0, v1, rfl⟩
    · rw [hx] at hlen_llbc; cases hlen_llbc
  rw [hv_arg_eq, hargs_eq] at htm hshr
  dsimp only [toDataTuple, toDataVal, List.map, List.zip_cons_cons,
    List.zip_nil_left] at htm hshr
  cases htm with
  | cons htm₀ htm₁ =>
    cases htm₁ with
    | cons htm₁ _ =>
      obtain ⟨ℓ_r, rfl, _⟩ := htm₀.inv_shr
      rcases args with ⟨rcid_arg, env⟩
      change Nat at rcid_arg
      dsimp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        toSymbolicTy, llbcShrLeaves] at hshr
      obtain ⟨x₀, shr_env, hshr_eq⟩ : ∃ x₀ shr_env, i.shrArgs = x₀ :: shr_env := by
        rcases hx : i.shrArgs with _ | ⟨x, xs⟩
        · rw [hx] at hshr; cases hshr
        · exact ⟨x, xs, rfl⟩
      rw [hshr_eq] at hshr
      cases hshr with
      | cons hx₀_rel hshr_env =>
        rcases x₀ with ⟨ρ_r, ℓ_r', F_r, u_r⟩
        dsimp only at hx₀_rel
        rcases hx₀_rel with ⟨rfl, hℓ_eq, hplain_r, _⟩
        subst ℓ_r'
        cases hplain_r with
        | @adt s_r mv_r aux_r hmv_r =>
            let rcid : Nat := rcid_arg
            rw [show LLBC.toModelVal (refCellSpec τ).model rcid_arg = .nat rcid from rfl] at hshr_eq
            have hrc_adt' : HasRefCellAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) := by
              rw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl]; exact hrc_adt
            have hshr_env' :
                ShrTokMatch shr_env
                  (llbcShrLeaves (toSymbolicTy τ_env) v_env (toDataVal (toSymbolicTy τ_env) env)) := by
              simpa [ShrTokMatch] using hshr_env
            rw [hvs_eq, hv_arg_eq, hshr_eq]
            dsimp only [refcellWithBorrowMutExternOf, refcellWithBorrowMutPLDeclOf, ExternFun.ofFnLean]
            iintro #Hprog #Hall Hargs Htoks Hwp %calleeEnv %paramBlocks %localBlocks' %retBlock
              %hframe Hret_sz Hret_sl Hblocks
            rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
            obtain ⟨b_r, b_env, rfl⟩ : ∃ b_r b_env, paramBlocks = [b_r, b_env] := by
              rcases hx : paramBlocks with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩
              · rw [hx] at hlen_pb; cases hlen_pb
              · rw [hx] at hlen_pb; cases hlen_pb
              · exact ⟨b0, b1, rfl⟩
              · rw [hx] at hlen_pb; cases hlen_pb
            obtain ⟨b_flag, b_cond, b_ptrv, hlb_eq⟩ :
                ∃ b_flag b_cond b_ptrv, localBlocks' = [b_flag, b_cond, b_ptrv] := by
              rcases hx : localBlocks' with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩⟩
              · rw [hx] at hlen_lb; cases hlen_lb
              · rw [hx] at hlen_lb; cases hlen_lb
              · rw [hx] at hlen_lb; cases hlen_lb
              · exact ⟨b0, b1, b2, rfl⟩
              · rw [hx] at hlen_lb; cases hlen_lb
            subst hlb_eq
            have hr_env : calleeEnv "r" = some b_r := by simpa [PL.lookupVarBlock] using henv "r"
            have henv_env : calleeEnv "env" = some b_env := by simpa [PL.lookupVarBlock] using henv "env"
            have hflag_env : calleeEnv "flag" = some b_flag := by simpa [PL.lookupVarBlock] using henv "flag"
            have hcond_env : calleeEnv "cond" = some b_cond := by simpa [PL.lookupVarBlock] using henv "cond"
            have hptrv_env : calleeEnv "ptr_v" = some b_ptrv := by simpa [PL.lookupVarBlock] using henv "ptr_v"
            have hret_env : calleeEnv "ret" = some retBlock := by simpa [PL.lookupVarBlock] using henv "ret"
            have hzip_args : [vs_r, vs_env].zip [LLBC.Val.borrowShr ℓ_r, v_env] =
                [(vs_r, LLBC.Val.borrowShr ℓ_r), (vs_env, v_env)] := rfl
            irevert Hargs; rw [hzip_args]; iintro Hargs
            icases BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨_, Hown_r⟩, Hargs_tl⟩
            icases BigSepL.bigSepL_cons.mp $$ Hargs_tl with ⟨⟨%his_env, Hown_env⟩, _⟩
            irevert Hown_r
            unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
            iintro ⟨⟨%a_r, #Haddr_r, %hvs_r_eq⟩, _⟩
            subst hvs_r_eq
            irevert Hown_env
            dsimp only [Prod.fst, Prod.snd]
            rw [← LLBC.Iris.HasValConcretizes.eq_def, ← LLBC.Iris.ownValCellsNoAddr.eq_def,
              show iprop(LLBC.Iris.HasValConcretizes (GF := GF) v_env vs_env ∗
                  LLBC.Iris.ownValCellsNoAddr (GF := GF) γt v_env) =
                LLBC.Iris.ownVal (GF := GF) γt v_env vs_env from rfl]
            iintro Hown_env
            have hc_len_env :
                LLBC.Iris.ownVal (GF := GF) γt v_env vs_env ⊢
                  ⌜vs_env.length = τ_env.sizeof⌝ ∗ LLBC.Iris.ownVal (GF := GF) γt v_env vs_env := by
              iintro H
              unfold LLBC.Iris.ownVal
              icases H with ⟨Hconcr, Hno⟩
              icases LLBC.Iris.HasValConcretizes.length_eq $$ Hconcr with %hlen_concr
              have hvsz : v_env.sizeof = τ_env.sizeof := by
                have h1 := tyMatchesLLBC_sizeof_eq htm₁
                rwa [toSymbolicTy_sizeof_eq] at h1
              isplitl []; · ipureintro; exact hlen_concr.trans hvsz
              · iframe Hconcr Hno
            icases hc_len_env $$ Hown_env with ⟨%hlen_env, Hown_env⟩
            irevert Htoks
            dsimp only [rawShrTokBag, rawShrTok, List.map]
            iintro ⟨⟨%a_f, Hshr_r', _⟩, Htoks_env⟩
            icases shrLoanTokFrac_extract_uniform γt ℓ_r F_r
                (.adtShr (refCellSpec τ) (.nat rcid) aux_r) $$ Hshr_r' with
              ⟨%q_r, Hshr_r, Hrest_r⟩
            irevert Hshr_r
            unfold LLBC.Iris.shrLoanTok
            iintro ⟨%a_r', #Haddr_r', Hshr_cells⟩
            icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr_r Haddr_r' with %ha_eq
            subst ha_eq
            irevert Hshr_cells
            unfold LLBC.Iris.shrValCells
            rw [hrc_adt' τ]
            dsimp only [refCellSemAdtEntry]
            unfold refCellAdtShr
            iintro ⟨%rcid', %γ_rd, %γ_pk, %γ_sh_f, %γ_sh_v, %γ_na, %cid_f, %cid_v,
              ⟨%hmv_eq, %haux_eq, _⟩, #Hcf, Hof, #Hcv, Hov, #Hna, Hona⟩
            injection hmv_eq with hrcid_eq
            subst hrcid_eq
            irevert Hblocks
            simp only [List.zip_cons_cons, List.zip_nil_left,
              List.cons_append, List.nil_append, List.replicate, PL.Iris.ownBlocks]
            iintro ⟨Hbr_sz, Hbr_sl, Henv_sz, Henv_sl,
              Hbf_sz, Hbf_sl, Hbc_sz, Hbc_sl, Hbp_sz, Hbp_sl, _⟩
            icases (PL.Iris.pointsToSlice_singleton ⟨b_r, 0⟩ (.own 1) (.ptr a_r)).mp $$ Hbr_sl with Hbr_c
            icases (PL.Iris.pointsToSlice_singleton ⟨b_flag, 0⟩ (.own 1) .bot).mp $$ Hbf_sl with Hbf
            icases (PL.Iris.pointsToSlice_singleton ⟨b_cond, 0⟩ (.own 1) .bot).mp $$ Hbc_sl with Hbc
            icases (PL.Iris.pointsToSlice_singleton ⟨b_ptrv, 0⟩ (.own 1) .bot).mp $$ Hbp_sl with Hbp
            have h_ret : eraseTy (toSymbolicTy τ_ret) =
                LLBCSharp.EraseReturn (E := SpecE)
                  (refcellWithBorrowMutSigOf τ τ_env τ_ret rs_env name).toSymbolicStub := by
              rw [LLBCSharp.EraseReturn,
                refcellWithBorrowMutSig_noMut τ τ_env τ_ret rs_env name hnb_env hnb_ret]
              simp [refcellWithBorrowMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]
            irevert Hwp
            dsimp only [refcellWithBorrowMutFnOf]
            erw [wpWith_refcell_cast h_ret]
            dsimp only [refcellWithBorrowMutCore, SpecE.call]
            rw [wpWith_bind_eq]
            iintro Hwp
            unfold LLBC.Iris.LWP
            iintro Hth
            irevert Hth
            unfold LLBC.Iris.LLBCThread
            iintro ⟨%Ω, %hΩ_wf, Hloc, Hcells, HnaPool⟩
            ihave Hona' : LLBC.Iris.NaCInv.own (GF := GF) γ_na (q_r.half + q_r.half) $$ [Hona]
            · rw [_root_.Iris.Qp.half_add_half]; iexact Hona
            icases (Fractional.fractional (Φ := fun q => LLBC.Iris.NaCInv.own (GF := GF) γ_na q)
                q_r.half q_r.half).mp $$ Hona' with ⟨Hona1, Hona2⟩
            ihave Hof' : _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_f (q_r.half + q_r.half) $$ [Hof]
            · rw [_root_.Iris.Qp.half_add_half]; iexact Hof
            icases (Fractional.fractional (Φ := fun q => _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_f q)
                q_r.half q_r.half).mp $$ Hof' with ⟨Hof1, Hof2⟩
            ihave Hov' : _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_v (q_r.half + q_r.half) $$ [Hov]
            · rw [_root_.Iris.Qp.half_add_half]; iexact Hov
            icases (Fractional.fractional (Φ := fun q => _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_v q)
                q_r.half q_r.half).mp $$ Hov' with ⟨Hov1, Hov2⟩
            iapply _root_.Iris.fupd_wp
            imod (LLBC.Iris.NaCInv.acc (CoPset.subseteq_trans (unsyncN_rcid_sub_syncN rcid) hsub)
                (CoPset.subseteq_top)) $$ Hna Hona1 HnaPool with ⟨Hlat, HnaPool_open, Hclose_na⟩
            letI : LeanDev.ITree.Iris.HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
            irevert Henv_sz; rw [hlen_env]; iintro Henv_sz
            ihave #Hall' : iprop(□ LLBCSharp.IrisWP.ProgFnSpecs γt st E lp.toSymbolicProg lp.fnEnv) $$ []
            · imodintro; iapply Hall $$ []; ipureintro; exact hsub
            imodintro
            have hb_cw :
                PL.Iris.Expr.callWrap [b_r, b_env, b_flag, b_cond, b_ptrv] retBlock τ_ret.sizeof
                  (PL.Iris.toRuntimeStmt calleeEnv
                    ((PL.Stmt.assign (.var "flag") (.op (.copy (.proj (.deref (.var "r")) 0)))).seq
                      ((PL.Stmt.assign (.var "cond")
                          (.binop .eq (.copy (.var "flag")) (.lit (.int 0)))).seq
                        (.ite (.copy (.var "cond"))
                          ((PL.Stmt.assign (.proj (.deref (.var "r")) 0) (.op (.lit (.int (-1))))).seq
                            ((PL.Stmt.assign (.var "ptr_v") (.rawPtr (.proj (.deref (.var "r")) 1))).seq
                              ((PL.Stmt.call (.var "ret") cbName
                                  [.copy (.var "ptr_v"), .copy (.var "env") τ_env.sizeof]).seq
                                ((PL.Stmt.assign (.proj (.deref (.var "r")) 0) (.op (.lit (.int 0)))).seq
                                  .ret))))
                          .panic)))) =
                (PL.Iris.EctxItem.callWrap [b_r, b_env, b_flag, b_cond, b_ptrv] retBlock
                  τ_ret.sizeof).fillItem
                  (PL.Iris.toRuntimeStmt calleeEnv
                    ((PL.Stmt.assign (.var "flag") (.op (.copy (.proj (.deref (.var "r")) 0)))).seq
                      ((PL.Stmt.assign (.var "cond")
                          (.binop .eq (.copy (.var "flag")) (.lit (.int 0)))).seq
                        (.ite (.copy (.var "cond"))
                          ((PL.Stmt.assign (.proj (.deref (.var "r")) 0) (.op (.lit (.int (-1))))).seq
                            ((PL.Stmt.assign (.var "ptr_v") (.rawPtr (.proj (.deref (.var "r")) 1))).seq
                              ((PL.Stmt.call (.var "ret") cbName
                                  [.copy (.var "ptr_v"), .copy (.var "env") τ_env.sizeof]).seq
                                ((PL.Stmt.assign (.proj (.deref (.var "r")) 0) (.op (.lit (.int 0)))).seq
                                  .ret))))
                          .panic)))) := rfl
            rw [hb_cw]
            iapply (PL.Iris.wp_bind_fillItem
              (.callWrap [b_r, b_env, b_flag, b_cond, b_ptrv] retBlock τ_ret.sizeof))
            dsimp only [PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
              PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace, List.map]
            rw [hr_env, hptrv_env, henv_env, hret_env, hflag_env, hcond_env]
            dsimp only
            have hb_top0 :
                PL.Iris.Expr.seq
                  (PL.Iris.Expr.store (.val (.val [.ptr ⟨b_flag, 0⟩]))
                    (.load (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0) 1))
                  (PL.Iris.Expr.seq
                    (.store (.val (.val [.ptr ⟨b_cond, 0⟩]))
                      (.binop .eq (.load (.val (.val [.ptr ⟨b_flag, 0⟩])) 1) (.val (.val (.int 0)))))
                    (.ite (.load (.val (.val [.ptr ⟨b_cond, 0⟩])) 1)
                      (.seq (.store (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0)
                          (.val (.val [.lit (.int (-1))])))
                        (.seq (.store (.val (.val [.ptr ⟨b_ptrv, 0⟩]))
                            (.proj (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 1) 0))
                          (.seq (.store (.val (.val [.ptr ⟨retBlock, 0⟩]))
                              (.call cbName [.load (.val (.val [.ptr ⟨b_ptrv, 0⟩])) 1,
                                .load (.val (.val [.ptr ⟨b_env, 0⟩])) τ_env.sizeof]))
                            (.seq (.store (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0)
                                (.val (.val [.lit (.int 0)])))
                              (.val (.eff .ret))))))
                      (.val (.eff .panic)))) =
                (PL.Iris.EctxItem.seq
                  (PL.Iris.Expr.seq
                    (.store (.val (.val [.ptr ⟨b_cond, 0⟩]))
                      (.binop .eq (.load (.val (.val [.ptr ⟨b_flag, 0⟩])) 1) (.val (.val (.int 0)))))
                    (.ite (.load (.val (.val [.ptr ⟨b_cond, 0⟩])) 1)
                      (.seq (.store (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0)
                          (.val (.val [.lit (.int (-1))])))
                        (.seq (.store (.val (.val [.ptr ⟨b_ptrv, 0⟩]))
                            (.proj (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 1) 0))
                          (.seq (.store (.val (.val [.ptr ⟨retBlock, 0⟩]))
                              (.call cbName [.load (.val (.val [.ptr ⟨b_ptrv, 0⟩])) 1,
                                .load (.val (.val [.ptr ⟨b_env, 0⟩])) τ_env.sizeof]))
                            (.seq (.store (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0)
                                (.val (.val [.lit (.int 0)])))
                              (.val (.eff .ret))))))
                      (.val (.eff .panic))))).fillItem
                  (PL.Iris.Expr.store (.val (.val [.ptr ⟨b_flag, 0⟩]))
                    (.load (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0) 1)) := rfl
            rw [hb_top0]
            iapply (PL.Iris.wp_bind_fillItem (.seq _))
            have hb_top1 :
                PL.Iris.Expr.store (.val (.val [.ptr ⟨b_flag, 0⟩]))
                  (.load (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0) 1) =
                (PL.Iris.EctxItem.storeR (.val (.val [.ptr ⟨b_flag, 0⟩]))).fillItem
                  (.load (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0) 1) := rfl
            rw [hb_top1]
            iapply (PL.Iris.wp_bind_fillItem (.storeR _))
            have hb_top2 :
                PL.Iris.Expr.load (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0) 1 =
                (PL.Iris.EctxItem.load 1).fillItem
                  (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0) := rfl
            rw [hb_top2]
            iapply (PL.Iris.wp_bind_fillItem (.load 1))
            have hb_top3 :
                PL.Iris.Expr.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0 =
                (PL.Iris.EctxItem.proj 0).fillItem
                  (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) := rfl
            rw [hb_top3]
            iapply (PL.Iris.wp_bind_fillItem (.proj 0))
            iapply PL.Iris.wp_load_cell $$ Hbr_c
            iintro !> Hbr_c'
            dsimp only [PL.Iris.EctxItem.fillItem]
            iapply _root_.Iris.fupd_wp
            have hspec_enter :
                refcellMagicSpec (hlc := hlc) (GF := GF) γt
                  { domain := "refcell", op := "mut_enter", args := [.adt "RefCell" (.nat rcid)],
                    extra := some (1, .bot τ),
                    ret := .optData (eraseTyData (toSymbolicTy τ)) } =
                some
                  { Idx := LLBCSharp.DataVal
                    Pre := fun hv => iprop(⌜eraseTyData (toSymbolicTy τ) = eraseTyData (toSymbolicTy τ) ∧
                        LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ ∗
                      refCellModel rcid (1 : _root_.Iris.Qp).half (hv, 0))
                    Post := fun hv res =>
                      match res with
                      | none => iprop(False)
                      | some z => iprop(⌜toDataValD (eraseTyData (toSymbolicTy τ)) z = hv⌝) } := by
              simp only [refcellMagicSpec]
              congr 1; congr 1
              funext hv res
              cases res <;> dsimp only <;> rfl
            imod (wpWith_refcell_unpack hm'
                { domain := "refcell", op := "mut_enter", args := [.adt "RefCell" (.nat rcid)],
                  extra := some (1, .bot τ),
                  ret := .optData (eraseTyData (toSymbolicTy τ)) } rfl _ _ hspec_enter) $$ Hwp with
              ⟨%hv_spec, ⟨⟨_, %hval_spec⟩, Hmfrag⟩, Hpost_enter⟩
            irevert Hlat
            unfold P_refcell
            iintro Hlat
            icases Hlat with (Hidle | Hmut | Hread)
            · icases Hidle with ⟨%v_old, %hv_old, %q_idle, %hplain_old, Hff, Hperm, Hmauth, Hrd_empty, Hpk_idle⟩
              icases refCellModel_agree $$ Hmfrag Hmauth with %heq_m
              injection heq_m with hhv_eq _
              subst hhv_eq
              irevert Hperm
              unfold cellInnerPerm
              iintro ⟨%vs_old, Hfv, HI_old⟩
              icases (_root_.Iris.BI.persistent_entails_left
                  ((LLBC.Iris.evalTySem LLBC.Iris.LLBCGS.adtEnv τ).own_wf γt v_old vs_old)) $$ HI_old with
                ⟨HI_old, ⟨%hlen_old, _⟩⟩
              have hlen_old' : vs_old.length = τ.sizeof := hlen_old.trans hplain_old.sizeof_eq
              imod (LLBC.Iris.pcell_checkout
                  (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN cid_f) hsub)) $$
                  Hcf Hof1 Hff with ⟨%_, Hsl_f, Hff_none, Hpkf_half, Hof_half⟩
              imod (LLBC.Iris.pcell_checkout
                  (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN cid_v) hsub)) $$
                  Hcv Hov1 Hfv with ⟨%_, Hsl_v, Hfv_none, Hpkv_half, Hov_half⟩
              imod (refCellModel_update (_root_.Iris.Qp.half_add_half 1) (hv_spec, (-1 : Int))) $$
                  Hmfrag Hmauth with ⟨Hm_mut_keep, Hm_mut_inv⟩
              have hplain_own_sym : OwnPlainValTy (toSymbolicTy τ) v_old hv_spec := by
                apply OwnPlainValTy.to_llbc.mpr
                simpa [toLLBCTy_toSymbolicTy] using hplain_old
              obtain ⟨z_enter, hz_enter⟩ := exists_of_dataValHasTy hplain_own_sym.valHasType
              ispecialize Hpost_enter $$ %(some z_enter) []
              · ipureintro; exact hz_enter
              imod Hpost_enter with Hwp_after_enter
              irevert Hwp_after_enter
              dsimp only
              iintro Hwp_cb
              imodintro
              icases (PL.Iris.pointsToSlice_singleton a_r (.own 1) (.lit (.int 0))).mp $$ Hsl_f with Har_c
              iapply PL.Iris.wp_proj
              iintro !>
              rw [show a_r.shift 0 = a_r by cases a_r; rfl]
              iapply PL.Iris.wp_load_cell $$ Har_c
              iintro !> Har_c'
              iapply PL.Iris.wp_store_cell $$ Hbf
              iintro !> Hbf'
              iapply PL.Iris.wp_seq_val
              iintro !>
              iapply (wp_refcell_with_borrow_mut_enter_from_cond (st := st) (E := E)) $$
                Hbr_c' Har_c' Hbf' Hbc
              iintro !> Hbr_c'' Hsl_f' Hbf'' Hbc'
              iapply _root_.Iris.fupd_wp
              imod (LLBC.Iris.pcell_checkin
                  (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN cid_f) hsub)
                  (vs' := [.lit (.int (-1))])) $$ Hcf [] Hsl_f' Hff_none Hpkf_half Hof_half with
                ⟨Hff', Hof1'⟩
              · ipureintro; rfl
              ihave Hof_full : _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_f q_r $$ [Hof1' Hof2]
              · have hc := (Fractional.fractional (Φ := fun q => _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_f q)
                    q_r.half q_r.half).mpr
                rw [_root_.Iris.Qp.half_add_half] at hc
                iapply hc; iframe Hof1' Hof2
              imod Hclose_na $$ [Hff' Hfv_none Hm_mut_inv Hrd_empty HnaPool_open] with ⟨Hona1', HnaPool'⟩
              · iframe HnaPool_open
                inext
                iright; ileft
                iexists hv_spec
                iframe Hff' Hfv_none Hm_mut_inv Hrd_empty
              ihave Hona_full : LLBC.Iris.NaCInv.own (GF := GF) γ_na q_r $$ [Hona1' Hona2]
              · have hc := (Fractional.fractional (Φ := fun q => LLBC.Iris.NaCInv.own (GF := GF) γ_na q)
                    q_r.half q_r.half).mpr
                rw [_root_.Iris.Qp.half_add_half] at hc
                iapply hc; iframe Hona1' Hona2
              imodintro
              have hcw := wp_refcell_with_borrow_mut_cb_and_exit (st := st) hrc_adt' hm' hsub τ τ_env τ_ret rs_env
                  hnb_τ hnb_env hnb_ret hno0_env hno0_ret hrs_nd hfind_cb_decl hcb_regions hcb_params hcb_retTy hcb_emitBack hfind_cb_sem hi_fd
                  hshr_eq hv_arg_eq htm₁ hshr_env' his_env hlen_env rcid aux_r
                  γ_rd γ_pk γ_sh_f γ_sh_v γ_na cid_f cid_v rfl haux_eq a_r
                  b_r b_env b_flag b_cond b_ptrv retBlock
                  (.lit (.int 0)) (.lit (.int 1)) .bot
                  hr_env henv_env hflag_env hcond_env hptrv_env hret_env
                  v_old vs_old hv_spec hplain_old hlen_old' z_enter hz_enter q_idle q_r rfl
              dsimp only [PL.Iris.EctxItem.fillItem, LLBC.Iris.LLBCThread] at hcw
              iapply hcw $$
                Hall' Haddr_r [Hrest_r] Hcf Hcv [] Hona_full Hof_full Hpkv_half Hov_half Hov2
                Hm_mut_keep Hpk_idle Hsl_v HI_old Hown_env Htoks_env [Hloc Hcells HnaPool']
                Hret_sz Hret_sl Hbr_sz Hbr_c'' Henv_sz Henv_sl Hbf_sz Hbf'' Hbc_sz Hbc' Hbp_sz Hbp [Hwp_cb]
              · iintro Hshr_tok
                unfold rawShrTok
                iexists a_r
                isplitl [Hshr_tok Hrest_r]
                · iapply Hrest_r
                  irevert Hshr_tok
                  unfold LLBC.Iris.shrLoanTok
                  dsimp only [LLBC.Iris.shrValCells]
                  rw [hrc_adt' τ]
                  dsimp only [refCellSemAdtEntry]
                  unfold refCellAdtShr P_refcell cellInnerPerm
                  iintro $
                · iexact Haddr_r
              · unfold P_refcell cellInnerPerm; iexact Hna
              · iexists Ω; isplitl []; · ipureintro; exact hΩ_wf
                · iframe Hloc Hcells HnaPool'
              · dsimp only [SpecE.call]; iexact Hwp_cb
            · icases Hmut with ⟨%hv_m, -, -, Hmauth_m, -⟩
              icases refCellModel_agree $$ Hmfrag Hmauth_m with %hbad
              injection hbad with _ hbad_z
              exact absurd hbad_z (by omega)
            · icases Hread with ⟨%guards, %_, %_, %_, %_, %_, ⟨-, %hne_g, -⟩, -, -, -, Hmauth_m, -⟩
              icases refCellModel_agree $$ Hmfrag Hmauth_m with %hbad
              injection hbad with _ hbad_z
              have : 1 ≤ guards.length := by
                cases guards with
                | nil => exact absurd rfl hne_g
                | cons _ _ => simp
              exact absurd hbad_z (by omega)
        | _ => cases hmv_r

end RefCellSoundness

/-!
## Part A Example: Safe `LLBC` `RefCell<Int>` Client & End-to-End `PL` Adequacy
-/

section RefCellExample

open LeanDev.LLBC.Ergonomics

abbrev refcellIntTy : LLBC.Ty := .adt (refCellSpec .int)

/-! ### Safe `LLBC` Client & Non-Escaping Callbacks -/

def cbMutX : TypedVar := Var.of "x" (.refMut 0 .int)
def cbMutEnv : TypedVar := Var.of "env" .unit
def cbMutOld : TypedVar := Var.of "old" .int
def cbMutRet : TypedVar := Var.of "ret" .int

/-- `fn cb_mut<'0>(x : &'0 mut Int, _env : ()) -> Int` (`emitBack := false`):
    reads `*x`, overwrites `*x := 42`, and returns the previous value. -/
def cbMutDecl : LLBC.FunDecl :=
  { name := "cb_mut"
    regions := [0]
    params := [cbMutX.decl, cbMutEnv.decl]
    locals := [cbMutOld.decl]
    retVar := cbMutRet
    retTy := .int
    body := seq [
      cbMutOld.assign_to cbMutX.deref.copied,
      cbMutX.deref.assign_to (i 42),
      cbMutRet.assign_to cbMutOld.copied,
      ret
    ] }

def cbInnerX : TypedVar := Var.of "x" (.ref 0 .int)
def cbInnerEnv : TypedVar := Var.of "env" .int
def cbInnerV : TypedVar := Var.of "v" .int
def cbInnerRet : TypedVar := Var.of "ret" .int

/-- `fn cb_inner<'0>(x : &'0 Int, env : Int) -> Int` (`emitBack := false`):
    reads `*x` and returns `env + *x`. -/
def cbInnerDecl : LLBC.FunDecl :=
  { name := "cb_inner"
    regions := [0]
    params := [cbInnerX.decl, cbInnerEnv.decl]
    locals := [cbInnerV.decl]
    retVar := cbInnerRet
    retTy := .int
    body := seq [
      cbInnerV.assign_to cbInnerX.deref.copied,
      cbInnerRet.assign_to (cbInnerEnv.copied.add cbInnerV.copied),
      ret
    ] }

def cbOuterX : TypedVar := Var.of "x" (.ref 0 .int)
def cbOuterEnv : TypedVar := Var.of "env" (.ref 1 refcellIntTy)
def cbOuterA : TypedVar := Var.of "a" .int
def cbOuterRet : TypedVar := Var.of "ret" .int

/-- `fn cb_outer<'0, '1>(x : &'0 Int, env : &'1 RefCell<Int>) -> Int` (`emitBack := false`):
    reads `a := *x`, then invokes nested `refcell_with_borrow_inner(move env, copy a)`
    while the outer immutable borrow is still active. -/
def cbOuterDecl : LLBC.FunDecl :=
  { name := "cb_outer"
    regions := [0, 1]
    params := [cbOuterX.decl, cbOuterEnv.decl]
    locals := [cbOuterA.decl]
    retVar := cbOuterRet
    retTy := .int
    body := seq [
      cbOuterA.assign_to cbOuterX.deref.copied,
      call cbOuterRet "refcell_with_borrow_inner" [cbOuterEnv.moved, cbOuterA.copied],
      ret
    ] }

def mainRC : TypedVar := Var.of "rc" refcellIntTy
def mainRMut : TypedVar := Var.of "r_mut" (.ref 0 refcellIntTy)
def mainOld : TypedVar := Var.of "old" .int
def mainROuter : TypedVar := Var.of "r_outer" (.ref 1 refcellIntTy)
def mainREnv : TypedVar := Var.of "r_env" (.ref 2 refcellIntTy)
def mainNested : TypedVar := Var.of "nested" .int
def mainRSeq : TypedVar := Var.of "r_seq" (.ref 3 refcellIntTy)
def mainSeqRes : TypedVar := Var.of "seq_res" .int
def mainFin : TypedVar := Var.of "fin" .int
def mainT1 : TypedVar := Var.of "t1" .int
def mainT2 : TypedVar := Var.of "t2" .int
def mainRet : TypedVar := Var.of "ret" .int

/-- `fn main_refcell() -> Int`: exercises `refcell_new(10)`, `refcell_with_borrow_mut` (`10 -> 42`),
    nested re-entrant `refcell_with_borrow_nested(&rc, &rc)` (`42 + 42 = 84`),
    sequential `refcell_with_borrow_inner(&rc, 0)` (`0 + 42 = 42`), and `refcell_into_inner` (`42`),
    summing to `10 + 84 + 42 + 42 = 178`. -/
def mainRefcellDecl : LLBC.FunDecl :=
  { name := "main_refcell"
    regions := [0, 1, 2, 3]
    params := []
    locals :=
      [mainRC.decl, mainRMut.decl, mainOld.decl, mainROuter.decl, mainREnv.decl,
       mainNested.decl, mainRSeq.decl, mainSeqRes.decl, mainFin.decl, mainT1.decl, mainT2.decl]
    retVar := mainRet
    retTy := .int
    body := seq [
      call mainRC "refcell_new" [i 10],
      mainRMut.assign_to (mainRC.borrowed Shr),
      call mainOld "refcell_with_borrow_mut" [mainRMut.moved, u],
      mainROuter.assign_to (mainRC.borrowed Shr),
      mainREnv.assign_to (mainRC.borrowed Shr),
      call mainNested "refcell_with_borrow_nested" [mainROuter.moved, mainREnv.moved],
      mainRSeq.assign_to (mainRC.borrowed Shr),
      call mainSeqRes "refcell_with_borrow_inner" [mainRSeq.moved, i 0],
      call mainFin "refcell_into_inner" [mainRC.moved],
      mainT1.assign_to (mainOld.copied.add mainNested.copied),
      mainT2.assign_to (mainT1.copied.add mainSeqRes.copied),
      mainRet.assign_to (mainT2.copied.add mainFin.copied),
      ret
    ] }

def safeFuns : LLBC.Prog := [cbMutDecl, cbInnerDecl, cbOuterDecl, mainRefcellDecl]

def externSigs : List LLBC.FunSig :=
  [refcellNewSigOf .int "refcell_new",
   refcellIntoInnerSigOf .int "refcell_into_inner",
   refcellWithBorrowMutSigOf .int .unit .int [] "refcell_with_borrow_mut",
   refcellWithBorrowSigOf .int .int .int [] "refcell_with_borrow_inner",
   refcellWithBorrowSigOf .int (.ref 1 refcellIntTy) .int [1] "refcell_with_borrow_nested"]

def symProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg safeFuns ++ externSigs.map LLBC.FunSig.toSymbolicStub

def emptyFnEnv : LLBCSharp.FnEnv SpecE := LLBCSharp.buildFnEnv [] (fun _ => none)

#compile_llbc (eff := SpecE) (fnEnv := emptyFnEnv)
  symProg (LLBCSharp.toSymbolicFunDecl cbMutDecl)

#compile_llbc (eff := SpecE) (fnEnv := emptyFnEnv)
  symProg (LLBCSharp.toSymbolicFunDecl cbInnerDecl)

abbrev cbMutSem : LLBCSharp.FnSem SpecE :=
  LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl cbMutDecl) cb_mut

abbrev cbInnerSem : LLBCSharp.FnSem SpecE :=
  LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl cbInnerDecl) cb_inner

abbrev refcellNewExt : ExternFun SpecE :=
  refcellNewExternOf .int "refcell_new"

abbrev refcellIntoInnerExt : ExternFun SpecE :=
  refcellIntoInnerExternOf .int "refcell_into_inner"

abbrev refcellWithBorrowMutExt : ExternFun SpecE :=
  refcellWithBorrowMutExternOf .int .unit .int [] rfl rfl
    cbMutSem "refcell_with_borrow_mut" "cb_mut"

abbrev refcellWithBorrowInnerExt : ExternFun SpecE :=
  refcellWithBorrowExternOf .int .int .int [] rfl rfl
    cbInnerSem "refcell_with_borrow_inner" "cb_inner"

def cbOuterFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv [("refcell_with_borrow_inner", refcellWithBorrowInnerExt.fSem)]
    (fun _ => none)

#compile_llbc (eff := SpecE) (fnEnv := cbOuterFnEnv)
  symProg (LLBCSharp.toSymbolicFunDecl cbOuterDecl)

abbrev cbOuterSem : LLBCSharp.FnSem SpecE :=
  LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl cbOuterDecl) cb_outer

abbrev refcellWithBorrowNestedExt : ExternFun SpecE :=
  refcellWithBorrowExternOf .int (.ref 1 refcellIntTy) .int [1] rfl rfl
    cbOuterSem "refcell_with_borrow_nested" "cb_outer"

def externFuns : List (ExternFun SpecE) :=
  [refcellNewExt, refcellIntoInnerExt, refcellWithBorrowMutExt,
   refcellWithBorrowInnerExt, refcellWithBorrowNestedExt]

def externFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [("refcell_new", refcellNewExt.fSem),
     ("refcell_into_inner", refcellIntoInnerExt.fSem),
     ("refcell_with_borrow_mut", refcellWithBorrowMutExt.fSem),
     ("refcell_with_borrow_inner", refcellWithBorrowInnerExt.fSem),
     ("refcell_with_borrow_nested", refcellWithBorrowNestedExt.fSem)]
    (fun _ => none)

#compile_llbc (eff := SpecE) (fnEnv := externFnEnv)
  symProg (LLBCSharp.toSymbolicFunDecl mainRefcellDecl)

noncomputable def linkedProg : LinkedProg SpecE where
  externFuns := externFuns
  safeFuns := safeFuns
  safeFnEnv := LLBCSharp.buildFnEnv
    [("cb_mut", cbMutSem),
     ("cb_inner", cbInnerSem),
     ("cb_outer", cbOuterSem),
     ("main_refcell", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainRefcellDecl) main_refcell)]
    (fun _ => none)
  adtEnv := refCellAdtEnvOrEmpty
  adtEnv_wf := refCellAdtEnvOrEmpty_wf

theorem linkedProg_toSymbolicProg_eq : linkedProg.toSymbolicProg = symProg := rfl

/-! ### Borrow-Checking & Extern Well-Formedness / Soundness for `linkedProg` -/

theorem cbMut_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl cbMutDecl) cbMutSem := by
  rw [linkedProg_toSymbolicProg_eq]
  refine LLBCSharp.BorrowChecksITree.to_borrowChecksSem ?_
  refine LLBCSharp.BorrowChecksITree.congr_fnEnv_called (fun fn hmem => ?_) cb_mut_borrow_checks
  have hnil : (LLBCSharp.toSymbolicFunDecl cbMutDecl).body.calledFuns = [] := by decide
  rw [hnil] at hmem; cases hmem

theorem cbInner_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl cbInnerDecl) cbInnerSem := by
  rw [linkedProg_toSymbolicProg_eq]
  refine LLBCSharp.BorrowChecksITree.to_borrowChecksSem ?_
  refine LLBCSharp.BorrowChecksITree.congr_fnEnv_called (fun fn hmem => ?_) cb_inner_borrow_checks
  have hnil : (LLBCSharp.toSymbolicFunDecl cbInnerDecl).body.calledFuns = [] := by decide
  rw [hnil] at hmem; cases hmem

theorem cbOuter_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl cbOuterDecl) cbOuterSem := by
  rw [linkedProg_toSymbolicProg_eq]
  refine LLBCSharp.BorrowChecksITree.to_borrowChecksSem ?_
  refine LLBCSharp.BorrowChecksITree.congr_fnEnv_called (fun fn hmem => ?_) cb_outer_borrow_checks
  have hall : ∀ x ∈ (LLBCSharp.toSymbolicFunDecl cbOuterDecl).body.calledFuns,
      x = "refcell_with_borrow_inner" := by decide
  rcases hall fn hmem with rfl; rfl

theorem mainRefcell_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl mainRefcellDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainRefcellDecl) main_refcell) := by
  rw [linkedProg_toSymbolicProg_eq]
  refine LLBCSharp.BorrowChecksITree.to_borrowChecksSem ?_
  refine LLBCSharp.BorrowChecksITree.congr_fnEnv_called (fun fn hmem => ?_)
    main_refcell_borrow_checks
  have hall : ∀ x ∈ (LLBCSharp.toSymbolicFunDecl mainRefcellDecl).body.calledFuns,
      x = "refcell_new" ∨ x = "refcell_with_borrow_mut" ∨
      x = "refcell_with_borrow_nested" ∨ x = "refcell_with_borrow_inner" ∨
      x = "refcell_into_inner" := by decide
  rcases hall fn hmem with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem safe_borrowChecksSem :
    ∀ fd ∈ linkedProg.safeFuns, ∃ f_sem, linkedProg.fnEnv fd.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
        (LLBCSharp.toSymbolicFunDecl fd) f_sem := by
  intro fd hfd
  simp only [linkedProg, safeFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hfd
  rcases hfd with rfl | rfl | rfl | rfl
  · exact ⟨cbMutSem, rfl, cbMut_borrowChecksSem⟩
  · exact ⟨cbInnerSem, rfl, cbInner_borrowChecksSem⟩
  · exact ⟨cbOuterSem, rfl, cbOuter_borrowChecksSem⟩
  · exact ⟨_, rfl, mainRefcell_borrowChecksSem⟩

theorem linkedProg_extern_wf : ∀ ef ∈ linkedProg.externFuns, ef.WellFormed := by
  intro ef hef
  simp only [linkedProg, externFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
  rcases hef with rfl | rfl | rfl | rfl | rfl
  · exact refcellNew_wellFormed .int "refcell_new"
  · exact refcellIntoInner_wellFormed .int "refcell_into_inner"
  · exact refcellWithBorrowMut_wellFormed .int .unit .int [] rfl rfl
      cbMutSem "refcell_with_borrow_mut" "cb_mut" (by decide)
  · exact refcellWithBorrow_wellFormed .int .int .int [] rfl rfl
      cbInnerSem "refcell_with_borrow_inner" "cb_inner" (by decide)
  · exact refcellWithBorrow_wellFormed .int (.ref 1 refcellIntTy) .int [1] rfl rfl
      cbOuterSem "refcell_with_borrow_nested" "cb_outer" (by decide)

theorem linkedProg_extern_sound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [RefCellRcGpreS GF]
    (hrc : @HasRefCellAdtEnv hlc GF _ _ (linkedProg.adtEnv (hlc := hlc) (GF := GF)))
    {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hm : @HasRefcellMagicSpecs hlc GF (LLBC.Iris.LLBCGS.ofBase linkedProg.adtEnv linkedProg.adtEnv_wf)
      (PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)) _ MSpecs) :
    ∀ ef ∈ linkedProg.externFuns, ExternFnBodySound st MSpecs linkedProg ef := by
  let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase linkedProg.adtEnv linkedProg.adtEnv_wf
  intro ef hef
  simp only [linkedProg, externFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
  rcases hef with rfl | rfl | rfl | rfl | rfl
  · exact refcellNew_externFnBodySound .int rfl rfl hrc hm
  · exact refcellIntoInner_externFnBodySound .int rfl rfl hrc hm
  · exact refcellWithBorrowMut_externFnBodySound .int .unit .int []
      rfl rfl rfl rfl rfl (by decide) rfl rfl rfl rfl rfl rfl rfl hrc hm
  · exact refcellWithBorrow_externFnBodySound .int .int .int []
      rfl rfl rfl rfl rfl (by decide) rfl rfl rfl rfl rfl rfl rfl hrc hm
  · exact refcellWithBorrow_externFnBodySound .int (.ref 1 refcellIntTy) .int [1]
      rfl rfl rfl rfl rfl (by decide) rfl rfl rfl rfl rfl rfl rfl hrc hm

/-! ### `ITree` WP Proofs & Closed `PL` Adequacy -/

private theorem wpWith_later_elim {hlc : HasLC} {GF : BundledGFunctors} [_root_.Iris.InvGS_gen hlc GF]
    {E : Effect} {MSpec : MagicSpecs GF E} {M : CoPset} {Φ_panic : IProp GF}
    {R : Type _} {t : ITree (BaseE ⊕ₑ E) R} {Φ : R → IProp GF} :
    wpWith MSpec M Φ_panic t Φ ⊢ wpWith MSpec M Φ_panic (.later t) Φ := by
  rw [wpWith_later]
  iintro Ht
  imodintro
  iapply _root_.Iris.BI.later_intro
  iexact Ht

private theorem litInt_inj {a b : Int}
    (h : LLBCSharp.DataVal.lit (.int a) = .lit (.int b)) : a = b := by
  injection h with hlit; injection hlit

local macro "wp_bind_rc" : tactic =>
  `(tactic|
    (try dsimp only [SpecRetShape.TypeOf, LLBCSharp.eraseDataTy];
     try simp only [pure_eq_ret, bind_eq_bind, bind_assoc, bind_ret, bind_ret_right,
       SumE_O_inl, SumE_O_inr];
     iapply LeanDev.ITree.Iris.wpWith_bind))

theorem wp_main_refcell {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [RefCellRcGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hin : RefcellMagicSpecsIn γt MSpec) :
    ⊢@{IProp GF}
      LeanDev.ITree.Iris.wp MSpec ⊤
        (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainRefcellDecl) main_refcell [])
        (fun r => iprop(⌜r.1 = .lit (.int 178)⌝)) := by
  unfold LeanDev.ITree.Iris.wp
  have hwrap :
      LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainRefcellDecl) main_refcell [] =
        ITree.bind (main_refcell ()) (fun res => .ret (.lit (.int res), [])) :=
    rfl
  rw [hwrap]
  dsimp only [main_refcell, toSymbolicTy, eraseTy, eraseTyData, eraseDataTy,
    SpecRetShape.TypeOf, dataToEraseTy, toDataVal, toDataValD]
  wp_bind_rc
  repeat iapply wpWith_later_elim
  wp_bind_rc
  -- Step 1: `rc := refcell_new(10)`
  erw [wpWith_trigger_inr (E := SpecE)]
  iapply (hin _ ⊤ _ rfl)
  simp only [refcellMagicSpecs, MagicSpecs.ofHoare, refcellMagicSpec]
  imodintro
  iexists (.lit (.int 10))
  isplitl []
  · ipureintro; exact ⟨rfl, .litInt 10⟩
  · iintro %rcid ⟨%rcid', %hrcid', Hmod⟩
    subst hrcid'
    imodintro
    -- Step 2: `old := refcell_with_borrow_mut(&rc, ())` -> `mut_enter` + `mut_exit`
    repeat iapply wpWith_later_elim
    wp_bind_rc
    erw [wpWith_trigger_inr (E := SpecE)]
    iapply (hin _ ⊤ _ rfl)
    simp only [refcellMagicSpecs, MagicSpecs.ofHoare, refcellMagicSpec]
    imodintro
    iexists (.lit (.int 10))
    isplitl [Hmod]
    · isplitl []; · ipureintro; exact ⟨rfl, .litInt 10⟩
      · iexact Hmod
    · iintro %opt_mut Hpost_mut
      cases opt_mut with
      | none => iexfalso; iexact Hpost_mut
      | some old_v =>
        icases Hpost_mut with %hold
        have hold' : LLBCSharp.DataVal.lit (.int old_v) = .lit (.int 10) := hold
        have hold_eq : old_v = 10 := litInt_inj hold'
        subst hold_eq
        imodintro
        dsimp only
        repeat iapply wpWith_later_elim
        wp_bind_rc
        erw [wpWith_trigger_inr (E := SpecE)]
        iapply (hin _ ⊤ _ rfl)
        simp only [refcellMagicSpecs, MagicSpecs.ofHoare, refcellMagicSpec]
        imodintro
        iexists ()
        isplitl []
        · ipureintro; exact .litInt 42
        · iintro %_ Hmod42
          imodintro
          -- Step 3: `nested := refcell_with_borrow_nested(&rc, &rc)` -> outer `borrow_enter`
          repeat iapply wpWith_later_elim
          wp_bind_rc
          erw [wpWith_trigger_inr (E := SpecE)]
          iapply (hin _ ⊤ _ rfl)
          simp only [refcellMagicSpecs, MagicSpecs.ofHoare, refcellMagicSpec]
          imodintro
          iexists (0, .lit (.int 42))
          isplitl [Hmod42]
          · isplitl []; · ipureintro; exact ⟨rfl, .litInt 42⟩
            · iexact Hmod42
          · iintro %opt_outer Hpost_outer
            cases opt_outer with
            | none => iexfalso; iexact Hpost_outer
            | some p_outer =>
              icases Hpost_outer with ⟨⟨%hd_outer, %hv_outer⟩, Hmod_d1⟩
              have hv_outer' : LLBCSharp.DataVal.lit (.int p_outer.2) = .lit (.int 42) := hv_outer
              have hv_outer_eq : p_outer.2 = 42 := litInt_inj hv_outer'
              imodintro
              -- Step 3b: nested inner `borrow_enter`
              dsimp only
              repeat iapply wpWith_later_elim
              wp_bind_rc
              erw [wpWith_trigger_inr (E := SpecE)]
              iapply (hin _ ⊤ _ rfl)
              simp only [refcellMagicSpecs, MagicSpecs.ofHoare, refcellMagicSpec]
              imodintro
              iexists (1, .lit (.int 42))
              isplitl [Hmod_d1]
              · isplitl []; · ipureintro; exact ⟨rfl, .litInt 42⟩
                · irevert Hmod_d1
                  rw [show ((0 : Nat) : Int) + 1 = ((1 : Nat) : Int) from rfl]
                  iintro Hmod_d1
                  iexact Hmod_d1
              · iintro %opt_inner Hpost_inner
                cases opt_inner with
                | none => iexfalso; iexact Hpost_inner
                | some p_inner =>
                  icases Hpost_inner with ⟨⟨%hd_inner, %hv_inner⟩, Hmod_d2⟩
                  have hv_inner' : LLBCSharp.DataVal.lit (.int p_inner.2) = .lit (.int 42) := hv_inner
                  have hv_inner_eq : p_inner.2 = 42 := litInt_inj hv_inner'
                  imodintro
                  -- Step 3c: inner `borrow_exit`
                  dsimp only
                  repeat iapply wpWith_later_elim
                  wp_bind_rc
                  erw [wpWith_trigger_inr (E := SpecE)]
                  iapply (hin _ ⊤ _ rfl)
                  simp only [refcellMagicSpecs, MagicSpecs.ofHoare, refcellMagicSpec]
                  imodintro
                  iexists (1, .lit (.int 42))
                  isplitl [Hmod_d2]
                  · isplitl []; · ipureintro; exact hd_inner.symm
                    · iexact Hmod_d2
                  · iintro %_ Hmod_d1'
                    imodintro
                    -- Step 3d: outer `borrow_exit`
                    repeat iapply wpWith_later_elim
                    wp_bind_rc
                    erw [wpWith_trigger_inr (E := SpecE)]
                    iapply (hin _ ⊤ _ rfl)
                    simp only [refcellMagicSpecs, MagicSpecs.ofHoare, refcellMagicSpec]
                    imodintro
                    iexists (0, .lit (.int 42))
                    isplitl [Hmod_d1']
                    · isplitl []; · ipureintro; exact hd_outer.symm
                      · irevert Hmod_d1'
                        rw [show ((1 : Nat) : Int) = ((0 : Nat) : Int) + 1 from rfl]
                        iintro Hmod_d1'
                        iexact Hmod_d1'
                    · iintro %_ Hmod42'
                      imodintro
                      -- Step 4: sequential `refcell_with_borrow_inner(&rc, 0)` -> `borrow_enter`
                      repeat iapply wpWith_later_elim
                      wp_bind_rc
                      erw [wpWith_trigger_inr (E := SpecE)]
                      iapply (hin _ ⊤ _ rfl)
                      simp only [refcellMagicSpecs, MagicSpecs.ofHoare, refcellMagicSpec]
                      imodintro
                      iexists (0, .lit (.int 42))
                      isplitl [Hmod42']
                      · isplitl []; · ipureintro; exact ⟨rfl, .litInt 42⟩
                        · iexact Hmod42'
                      · iintro %opt_seq Hpost_seq
                        cases opt_seq with
                        | none => iexfalso; iexact Hpost_seq
                        | some p_seq =>
                          icases Hpost_seq with ⟨⟨%hd_seq, %hv_seq⟩, Hmod_seq1⟩
                          have hv_seq' : LLBCSharp.DataVal.lit (.int p_seq.2) = .lit (.int 42) := hv_seq
                          have hv_seq_eq : p_seq.2 = 42 := litInt_inj hv_seq'
                          imodintro
                          -- Step 4b: sequential `borrow_exit`
                          dsimp only
                          repeat iapply wpWith_later_elim
                          wp_bind_rc
                          erw [wpWith_trigger_inr (E := SpecE)]
                          iapply (hin _ ⊤ _ rfl)
                          simp only [refcellMagicSpecs, MagicSpecs.ofHoare, refcellMagicSpec]
                          imodintro
                          iexists (0, .lit (.int 42))
                          isplitl [Hmod_seq1]
                          · isplitl []; · ipureintro; exact hd_seq.symm
                            · iexact Hmod_seq1
                          · iintro %_ Hmod42''
                            imodintro
                            -- Step 5: `fin := refcell_into_inner(move rc)`
                            repeat iapply wpWith_later_elim
                            wp_bind_rc
                            erw [wpWith_trigger_inr (E := SpecE)]
                            iapply (hin _ ⊤ _ rfl)
                            simp only [refcellMagicSpecs, MagicSpecs.ofHoare, refcellMagicSpec]
                            imodintro
                            iexists (.lit (.int 42))
                            isplitl [Hmod42'']
                            · isplitl []; · ipureintro; exact ⟨rfl, .litInt 42⟩
                              · iexact Hmod42''
                            · iintro %fin_v %hfin_v
                              have hfin' : LLBCSharp.DataVal.lit (.int fin_v) = .lit (.int 42) := hfin_v
                              have hfin_eq : fin_v = 42 := litInt_inj hfin'
                              imodintro
                              rw [wpWith_ret]
                              imodintro
                              rw [wpWith_ret]
                              imodintro
                              ipureintro
                              have hsum :
                                  (10 : Int) + (p_outer.2 + p_inner.2) + (0 + p_seq.2) + fin_v = 178 := by
                                rw [hv_outer_eq, hv_inner_eq, hv_seq_eq, hfin_eq]
                                decide
                              exact congrArg (fun k => LLBCSharp.DataVal.lit (.int k)) hsum

/-! ### Closed End-to-End `PL` Adequacy -/

/-- Closed end-to-end Iris `.NotStuck` `PL` adequacy for `main_refcell`:
    runs `refcell_new(10)`, `refcell_with_borrow_mut` (`10 -> 42`), nested re-entrant
    `refcell_with_borrow_nested(&rc, &rc)`, sequential `refcell_with_borrow_inner(&rc, 0)`,
    and `refcell_into_inner`, terminating with `Int` value `178`. -/
theorem refcell_client_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_refcell" [])
      (initPLProgRtState linkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 178)]) := by
  refine pl_adequate_lit_of_linkedProg_wp_gen (GF := RefCellRcS) (lp := linkedProg)
    (by decide) linkedProg_extern_wf safe_borrowChecksSem (.int 178)
    (sig := mainRefcellDecl.sig) rfl rfl rfl
    (f_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainRefcellDecl) main_refcell)
    rfl ?_
  intro instBase γt
  letI : LLBC.Iris.LLBCGS .hasLC RefCellRcS :=
    LLBC.Iris.LLBCGS.ofBase linkedProg.adtEnv linkedProg.adtEnv_wf
  let hRC : Nonempty (RefCellRcGpreS RefCellRcS) := ⟨instRefCellRcGpreS_RefCellRcS⟩
  letI : RefCellRcGpreS RefCellRcS := Classical.choice hRC
  have hrc_adt : HasRefCellAdtEnv (linkedProg.adtEnv (hlc := .hasLC) (GF := RefCellRcS)) :=
    refCellAdtEnvOrEmpty_hasRefCellAdtEnv hRC
  imodintro
  iexists (fun γt => refcellMagicSpecs (hlc := .hasLC) (GF := RefCellRcS) γt)
  isplit
  · ipureintro
    exact linkedProg_extern_sound hrc_adt hasRefcellMagicSpecs_self
  · iapply (wp_main_refcell (refcellMagicSpecsIn_self γt))

private def externSigToStr (sig : LLBC.FunSig) : String :=
  let regionsStr :=
    if sig.regions.isEmpty then ""
    else s!"<{String.intercalate ", " (sig.regions.map fun ρ => s!"'{ρ}")}>"
  let paramsStr := String.intercalate ", " (sig.params.map fun (x, τ) => s!"{x} : {τ}")
  s!"extern fn {sig.name}{regionsStr}({paramsStr}) -> {sig.retTy};"

/-- Runner printing the safe `LLBC` `RefCell<Int>` example and its compiled `PL` program. -/
def example_unsafe_refcell_and_rc : IO Unit := do
  IO.println "=== unsafe_refcell ==="
  let extStr := String.intercalate "\n" (externSigs.map externSigToStr)
  let plProg := PL.compileProg safeFuns ++ externFuns.map (·.plDecl)
  IO.println s!"RefCell LLBC:\n{extStr}\n\n{Prog.toStr safeFuns}\n"
  IO.println s!"RefCell Linked PL:\n{PL.Prog.toStr plProg}\n"

end RefCellExample

end LeanDev.LLBC.UnsafeRefCellAndRc
