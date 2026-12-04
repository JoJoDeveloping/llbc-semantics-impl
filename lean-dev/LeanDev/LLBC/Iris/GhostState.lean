/-
  Ghost State, VerusBelt `UnsafeCell` (`PCellF`), Open `SemAdtEnv`, RustBelt `Send`/`Sync`,
  Hole Focusing, and Thread-Local `LLBCThread γt` for `LLBC.Iris` (`LeanDev/LLBC/Iris/GhostState.lean`).
-/
import LeanDev.LLBC.Iris.Syntax
import LeanDev.LLBC.DataVal
import LeanDev.LLBC.Iris.NaCInv
import LeanDev.PL.Iris.GhostState
import Iris.Instances.Lib.Invariants
import Iris.Instances.Lib.CInvariants
import Iris.Instances.Lib.NaInvariants
import Iris.Algebra.Lib.ExclAuth
import Iris.Algebra.Frac
import Iris.BI.Lib.Fractional

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE _root_.Iris.ORA
open _root_.Iris.ProofMode _root_.Iris.ProgramLogic

namespace LeanDev.LLBC.Iris

/-! ## Section 1: Synchronization Namespaces -/

/-- Root namespace for internal synchronization invariants (`pcellN`, `unsyncN`, `libSyncN`, `chanN`). -/
def syncN : Namespace := nroot .@ "sync"

/-- Sub-namespace for `UnsafeCell` 2-state swap invariants `P_pcell`. -/
def pcellN : Namespace := syncN .@ "pcell"

/-- Sub-namespace for `!Sync` thread-pinned `NaCInv` / `NonAtomicInvariant` invariants. -/
def unsyncN : Namespace := syncN .@ "unsync"

/-- Sub-namespace for `Sync` cross-thread library invariants (`AtomicI32`, `Mutex`, `Rc` sync spine). -/
def libSyncN : Namespace := syncN .@ "lib"

/-- Sub-namespace for thread-join / scoped-thread channel invariants (`JoinHandle`, `scope`). -/
def chanN : Namespace := syncN .@ "chan"

theorem pcellN_sub_syncN : (↑pcellN : CoPset) ⊆ (↑syncN : CoPset) := nclose_subseteq _ _
theorem unsyncN_sub_syncN : (↑unsyncN : CoPset) ⊆ (↑syncN : CoPset) := nclose_subseteq _ _
theorem libSyncN_sub_syncN : (↑libSyncN : CoPset) ⊆ (↑syncN : CoPset) := nclose_subseteq _ _
theorem chanN_sub_syncN : (↑chanN : CoPset) ⊆ (↑syncN : CoPset) := nclose_subseteq _ _

theorem pcellN_cid_sub_pcellN (cid : CellId) : (↑(pcellN .@ cid) : CoPset) ⊆ (↑pcellN : CoPset) :=
  nclose_subseteq _ _

theorem pcellN_cid_sub_syncN (cid : CellId) : (↑(pcellN .@ cid) : CoPset) ⊆ (↑syncN : CoPset) :=
  CoPset.subseteq_trans (pcellN_cid_sub_pcellN cid) pcellN_sub_syncN

theorem pcellN_disj_unsyncN : pcellN ## unsyncN := ndot_ne_disjoint syncN (by decide)
theorem pcellN_disj_libSyncN : pcellN ## libSyncN := ndot_ne_disjoint syncN (by decide)
theorem pcellN_disj_chanN : pcellN ## chanN := ndot_ne_disjoint syncN (by decide)
theorem unsyncN_disj_libSyncN : unsyncN ## libSyncN := ndot_ne_disjoint syncN (by decide)
theorem unsyncN_disj_chanN : unsyncN ## chanN := ndot_ne_disjoint syncN (by decide)
theorem libSyncN_disj_chanN : libSyncN ## chanN := ndot_ne_disjoint syncN (by decide)

theorem unsyncN_disj_pcellN : unsyncN ## pcellN := LawfulSet.disjoint_comm.mp pcellN_disj_unsyncN
theorem libSyncN_disj_pcellN : libSyncN ## pcellN := LawfulSet.disjoint_comm.mp pcellN_disj_libSyncN
theorem chanN_disj_pcellN : chanN ## pcellN := LawfulSet.disjoint_comm.mp pcellN_disj_chanN
theorem libSyncN_disj_unsyncN : libSyncN ## unsyncN := LawfulSet.disjoint_comm.mp unsyncN_disj_libSyncN
theorem chanN_disj_unsyncN : chanN ## unsyncN := LawfulSet.disjoint_comm.mp unsyncN_disj_chanN
theorem chanN_disj_libSyncN : chanN ## libSyncN := LawfulSet.disjoint_comm.mp libSyncN_disj_chanN

/-! ## Section 2: Ghost State Functors, `LLBCBaseGpreS`, `LLBCBaseGS`, and Canonical `LLBCS` -/

/-- Persistent loan-address agreement functor (`ℓ ↦addr a`). -/
abbrev LoanAddrF : OFunctorPre :=
  constOF (Agree (DiscreteO PL.Addr))

/-- VerusBelt `UnsafeCell` ghost functor:
    `ExclAuthUR (Option PL.PLVal)` paired with `Option (Qp × Agree Qp)` for checkout parking. -/
abbrev PCellF : OFunctorPre :=
  ProdOF
    (ExclAuth.ExclAuthURF (constOF (Option (DiscreteO PL.PLVal))))
    (constOF (Option (Prod Qp (Agree (DiscreteO Qp)))))

/-- Base pre-initialization ghost functors for `LLBC.Iris`, extending `PL.Iris.PLGpreS`. -/
class LLBCBaseGpreS (hlc : outParam HasLC) (GF : BundledGFunctors)
    extends PL.Iris.PLGpreS hlc GF where
  loc_pre : GhostMapG GF RtLoc LLBC.Val RtStateF
  loanAddrElem : ElemG GF LoanAddrF
  pcellElem : ElemG GF PCellF
  naCInvG : NaCInv.NaCInvG GF
  cinvG : CInvG GF

attribute [reducible, instance] LLBCBaseGpreS.loc_pre
attribute [reducible, instance] LLBCBaseGpreS.loanAddrElem
attribute [reducible, instance] LLBCBaseGpreS.pcellElem
attribute [reducible, instance] LLBCBaseGpreS.naCInvG
attribute [reducible, instance] LLBCBaseGpreS.cinvG

/-- Base initialized ghost state for `LLBC.Iris` (before adding `adtEnv : SemAdtEnv`). -/
class LLBCBaseGS (hlc : outParam HasLC) (GF : BundledGFunctors)
    extends LLBCBaseGpreS hlc GF, PL.Iris.PLGS hlc GF

/-- Canonical `BundledGFunctors` bundle for `LLBC.Iris` (extending `PLS` at indices 7..12). -/
def LLBCS : BundledGFunctors
  | 0 => ⟨InvMapF⟩
  | 1 => ⟨constOF CoPsetDisjL⟩
  | 2 => ⟨constOF (DisjointLeibnizSet PosSet)⟩
  | 3 => ⟨Auth.AuthURF (constOF Credit)⟩
  | 4 => ⟨constOF (HeapView PL.FunName (Agree (DiscreteO PL.FunDecl)) PL.Iris.FnEnvF)⟩
  | 5 => ⟨constOF (HeapView PL.BlockId (Agree (DiscreteO Nat)) PL.MemF)⟩
  | 6 => ⟨constOF PL.Iris.NaHeapView⟩
  | 7 => ⟨constOF (HeapView RtLoc (Agree (DiscreteO LLBC.Val)) RtStateF)⟩
  | 8 => ⟨LoanAddrF⟩
  | 9 => ⟨PCellF⟩
  | 10 => ⟨NaInvF⟩
  | 11 => ⟨NaCInv.NaCInvF⟩
  | 12 => ⟨CInvF⟩
  | _ => ⟨constOF Unit⟩

instance instLLBCBaseGpreS_LLBCS : LLBCBaseGpreS HasLC.hasLC LLBCS where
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

/-! ## Section 3: Persistent Loan Addresses (`ℓ ↦addr a`) -/

section LoanAddr

variable {hlc : HasLC} {GF : BundledGFunctors} [B : LLBCBaseGpreS hlc GF]

/-- **Persistent loan address token** `ℓ ↦addr a`:
    witnesses that loan `ℓ : LLBC.Loan` is permanently located at physical address `a : PL.Addr`. -/
def loanAddrTok (ℓ : LLBC.Loan) (a : PL.Addr) : IProp GF :=
  iOwn (E := B.loanAddrElem) ℓ (toAgree (DiscreteO.mk a))

notation:50 ℓ:50 " ↦addr " a:50 => loanAddrTok ℓ a

instance instTimelessLoanAddrTok (ℓ : LLBC.Loan) (a : PL.Addr) :
    BI.Timeless (PROP := IProp GF) (ℓ ↦addr a) := by
  unfold loanAddrTok; infer_instance

instance instPersistentLoanAddrTok (ℓ : LLBC.Loan) (a : PL.Addr) :
    BI.Persistent (PROP := IProp GF) (ℓ ↦addr a) := by
  unfold loanAddrTok; infer_instance

theorem loanAddrTok_alloc (a : PL.Addr) :
    ⊢@{IProp GF} |==> ∃ ℓ : LLBC.Loan, ℓ ↦addr a :=
  iOwn_alloc (E := B.loanAddrElem) (toAgree (DiscreteO.mk a)) Agree.toAgree_valid

theorem loanAddrTok_alloc_cofinite (L : List LLBC.Loan) (a : PL.Addr) :
    ⊢@{IProp GF} |==> ∃ ℓ : LLBC.Loan, ⌜ℓ ∉ L⌝ ∗ (ℓ ↦addr a) :=
  iOwn_alloc_cofinite (E := B.loanAddrElem) (toAgree (DiscreteO.mk a)) L Agree.toAgree_valid

theorem loanAddrTok_agree {ℓ : LLBC.Loan} {a₁ a₂ : PL.Addr} :
    (ℓ ↦addr a₁) ∗ (ℓ ↦addr a₂) ⊢@{IProp GF} ⌜a₁ = a₂⌝ := by
  unfold loanAddrTok
  iintro ⟨H1, H2⟩
  icombine H1 H2 as H
  ihave %hv := iOwn_cmraValid $$ H
  ipureintro
  exact DiscreteO.eqv_inj (toAgree_op_valid_iff_eq.mp hv)

theorem loanAddrTok_agree_wand {ℓ : LLBC.Loan} {a₁ a₂ : PL.Addr} :
    ⊢@{IProp GF} (ℓ ↦addr a₁) -∗ (ℓ ↦addr a₂) -∗ ⌜a₁ = a₂⌝ := by
  iintro H1 H2; iapply loanAddrTok_agree; iframe H1 H2

end LoanAddr

/-! ## Section 4: VerusBelt `UnsafeCell<T>` (`PCellF`, `pcellAuth`, `pcellFrag`, `pcellPark`, `P_pcell`) -/

section PCellTokens

variable {hlc : HasLC} {GF : BundledGFunctors} [B : LLBCBaseGpreS hlc GF]

private def optValEncode (st : Option PL.PLVal) : Option (DiscreteO PL.PLVal) :=
  st.map DiscreteO.mk

private theorem optValEncode_inj {st₁ st₂ : Option PL.PLVal}
    (h : optValEncode st₁ = optValEncode st₂) : st₁ = st₂ := by
  cases st₁ <;> cases st₂ <;> simp [optValEncode] at h ⊢
  exact h

/-- Authoritative `PCell` state token (held inside `ownValCells` or `P_pcell`). -/
def pcellAuth (cid : CellId) (st : Option PL.PLVal) : IProp GF :=
  iOwn (E := B.pcellElem) cid (ExclAuth.auth (optValEncode st), none)

/-- Fragment `PCell` state token (held inside `UnsafeCellPerm` or checked-out state). -/
def pcellFrag (cid : CellId) (st : Option PL.PLVal) : IProp GF :=
  iOwn (E := B.pcellElem) cid (ExclAuth.frag (optValEncode st), none)

/-- Parking agreement token for `P_pcell` checkout/checkin. -/
def pcellPark (cid : CellId) (q_f q_p : Qp) : IProp GF :=
  iOwn (E := B.pcellElem) cid (UORA.unit, some (q_f, toAgree (DiscreteO.mk q_p)))

instance instTimelessPCellAuth (cid : CellId) (st : Option PL.PLVal) :
    BI.Timeless (PROP := IProp GF) (pcellAuth cid st) := by
  unfold pcellAuth; infer_instance

instance instTimelessPCellFrag (cid : CellId) (st : Option PL.PLVal) :
    BI.Timeless (PROP := IProp GF) (pcellFrag cid st) := by
  unfold pcellFrag; infer_instance

instance instTimelessPCellPark (cid : CellId) (q_f q_p : Qp) :
    BI.Timeless (PROP := IProp GF) (pcellPark cid q_f q_p) := by
  unfold pcellPark; infer_instance

theorem pcellAuth_frag_agree {cid : CellId} {st₁ st₂ : Option PL.PLVal} :
    ⊢@{IProp GF} pcellAuth cid st₁ -∗ pcellFrag cid st₂ -∗ ⌜st₁ = st₂⌝ := by
  unfold pcellAuth pcellFrag
  iintro Ha Hf
  icombine Ha Hf as H
  ihave %hv := iOwn_cmraValid $$ H
  ipureintro
  have h1 : ✓ ((ExclAuth.auth (optValEncode st₁) : ExclAuth.ExclAuthR) •
      ExclAuth.frag (optValEncode st₂)) := hv.1
  exact optValEncode_inj (ExclAuth.agree h1)

theorem pcellAuth_excl {cid : CellId} {st₁ st₂ : Option PL.PLVal} :
    ⊢@{IProp GF} pcellAuth cid st₁ -∗ pcellAuth cid st₂ -∗ False := by
  unfold pcellAuth
  iintro H1 H2
  icombine H1 H2 as H
  ihave %hv := iOwn_cmraValid $$ H
  iexfalso
  ipureintro
  exact (ExclAuth.auth_op_valid (A := Option (DiscreteO PL.PLVal))).mp hv.1

theorem pcellFrag_excl {cid : CellId} {st₁ st₂ : Option PL.PLVal} :
    ⊢@{IProp GF} pcellFrag cid st₁ -∗ pcellFrag cid st₂ -∗ False := by
  unfold pcellFrag
  iintro H1 H2
  icombine H1 H2 as H
  ihave %hv := iOwn_cmraValid $$ H
  iexfalso
  ipureintro
  exact (ExclAuth.frag_op_valid (A := Option (DiscreteO PL.PLVal))).mp hv.1

theorem pcellAuth_frag_update {cid : CellId} {st₁ st₂ : Option PL.PLVal} (st' : Option PL.PLVal) :
    ⊢@{IProp GF} pcellAuth cid st₁ -∗ pcellFrag cid st₂ ==∗
      pcellAuth cid st' ∗ pcellFrag cid st' := by
  unfold pcellAuth pcellFrag
  iintro Ha Hf
  have hupd_auth :
      ((ExclAuth.auth (optValEncode st₁) : ExclAuth.ExclAuthUR (A := Option (DiscreteO PL.PLVal))) •
        ExclAuth.frag (optValEncode st₂)) ~~>
      ((ExclAuth.auth (optValEncode st') : ExclAuth.ExclAuthUR (A := Option (DiscreteO PL.PLVal))) •
        ExclAuth.frag (optValEncode st')) :=
    ExclAuth.update
  have hupd :
      (((ExclAuth.auth (optValEncode st₁) : ExclAuth.ExclAuthUR (A := Option (DiscreteO PL.PLVal))),
          (none : Option (Prod Qp (Agree (DiscreteO Qp))))) •
       (ExclAuth.frag (optValEncode st₂), none) : PCellF.ap (IProp GF)) ~~>
      ((ExclAuth.auth (optValEncode st'), none) •
       (ExclAuth.frag (optValEncode st'), none) : PCellF.ap (IProp GF)) :=
    Update.prod _ hupd_auth .id
  imod iOwn_update_op hupd $$ [Ha Hf] with H'
  · iframe Ha Hf
  imodintro
  icases iOwn_op.mp $$ H' with ⟨Ha', Hf'⟩
  iframe Ha' Hf'

theorem pcellPark_valid {cid : CellId} {q_f1 q_f2 q_p1 q_p2 : Qp} :
    ⊢@{IProp GF} pcellPark cid q_f1 q_p1 -∗ pcellPark cid q_f2 q_p2 -∗
      ⌜(q_f1 + q_f2).val ≤ 1 ∧ q_p1 = q_p2⌝ := by
  unfold pcellPark
  iintro H1 H2
  icombine H1 H2 as H
  ihave %hv := iOwn_cmraValid $$ H
  ipureintro
  have hv2 := hv.2
  exact ⟨hv2.1, DiscreteO.eqv_inj (toAgree_op_valid_iff_eq.mp hv2.2)⟩

theorem pcellPark_agree {cid : CellId} {q_f1 q_f2 q_p1 q_p2 : Qp} :
    ⊢@{IProp GF} pcellPark cid q_f1 q_p1 -∗ pcellPark cid q_f2 q_p2 -∗ ⌜q_p1 = q_p2⌝ := by
  iintro H1 H2
  icases pcellPark_valid $$ H1 H2 with ⟨-, $⟩

theorem pcellPark_one_l {cid : CellId} {q_f q_p1 q_p2 : Qp} :
    ⊢@{IProp GF} pcellPark cid 1 q_p1 -∗ pcellPark cid q_f q_p2 -∗ False := by
  iintro H1 H2
  icases pcellPark_valid $$ H1 H2 with ⟨%hle, -⟩
  exact absurd hle (by have := q_f.2; have : (1 : Qp).val = 1 := rfl; grind)

theorem pcellPark_combine {cid : CellId} {q_f1 q_f2 q_p : Qp} :
    pcellPark (GF := GF) cid q_f1 q_p ∗ pcellPark cid q_f2 q_p ⊢
      pcellPark cid (q_f1 + q_f2) q_p := by
  unfold pcellPark
  have hunit : (UORA.unit : ExclAuth.ExclAuthUR (A := Option (DiscreteO PL.PLVal))) =
      (UORA.unit : ExclAuth.ExclAuthUR (A := Option (DiscreteO PL.PLVal))) • UORA.unit :=
    UORA.unit_left_id.symm
  have heq :
      ((UORA.unit, some (q_f1 + q_f2, toAgree (DiscreteO.mk q_p))) : PCellF.ap (IProp GF)) =
      ((UORA.unit, some (q_f1, toAgree (DiscreteO.mk q_p))) : PCellF.ap (IProp GF)) •
      ((UORA.unit, some (q_f2, toAgree (DiscreteO.mk q_p))) : PCellF.ap (IProp GF)) :=
    Prod.ext hunit (congrArg some (Prod.ext rfl Agree.idemp.symm))
  rw [heq]
  exact iOwn_op.mpr

instance instFractionalPCellPark (cid : CellId) (q_p : Qp) :
    Fractional (PROP := IProp GF) (fun q_f => pcellPark cid q_f q_p) where
  fractional p q := by
    refine ⟨?_, pcellPark_combine⟩
    unfold pcellPark
    have hunit : (UORA.unit : ExclAuth.ExclAuthUR (A := Option (DiscreteO PL.PLVal))) =
        (UORA.unit : ExclAuth.ExclAuthUR (A := Option (DiscreteO PL.PLVal))) • UORA.unit :=
      UORA.unit_left_id.symm
    have heq :
        ((UORA.unit, some (p + q, toAgree (DiscreteO.mk q_p))) : PCellF.ap (IProp GF)) =
        ((UORA.unit, some (p, toAgree (DiscreteO.mk q_p))) : PCellF.ap (IProp GF)) •
        ((UORA.unit, some (q, toAgree (DiscreteO.mk q_p))) : PCellF.ap (IProp GF)) :=
      Prod.ext hunit (congrArg some (Prod.ext rfl Agree.idemp.symm))
    rw [heq]
    exact iOwn_op.mp

instance instAsFractionalPCellPark (cid : CellId) (q_f q_p : Qp) :
    AsFractional (PROP := IProp GF) (pcellPark cid q_f q_p) ioΦ
      (fun q => pcellPark cid q q_p) ioq q_f :=
  fractional_as_fractional (Φ := fun q => pcellPark cid q q_p) q_f

theorem pcellPark_update {cid : CellId} {q_old q_new : Qp} :
    ⊢@{IProp GF} pcellPark cid 1 q_old ==∗
      pcellPark cid (1 : Qp).half q_new ∗ pcellPark cid (1 : Qp).half q_new := by
  unfold pcellPark
  iintro Hpark
  have hupd_inner : ((1 : Qp), toAgree (DiscreteO.mk q_old)) ~~>
      ((1 : Qp), toAgree (DiscreteO.mk q_new)) := by
    refine Update.discrete.mpr fun mz hv => ?_
    match mz with
    | none => exact ⟨Qp.valid_one, Agree.toAgree_valid⟩
    | some z =>
      have hv1 : ✓ ((1 : Qp) • z.1) := hv.1
      exact absurd hv1.validN (Exclusive.exclusive0_l z.1)
  have hupd :
      ((UORA.unit, some ((1 : Qp), toAgree (DiscreteO.mk q_old))) : PCellF.ap (IProp GF)) ~~>
      ((UORA.unit, some ((1 : Qp), toAgree (DiscreteO.mk q_new))) : PCellF.ap (IProp GF)) :=
    Update.prod _ .id (.option _ _ hupd_inner)
  imod iOwn_update hupd $$ Hpark with Hpark'
  have hunit : (UORA.unit : ExclAuth.ExclAuthUR (A := Option (DiscreteO PL.PLVal))) =
      (UORA.unit : ExclAuth.ExclAuthUR (A := Option (DiscreteO PL.PLVal))) • UORA.unit :=
    UORA.unit_left_id.symm
  have heq :
      ((UORA.unit, some ((1 : Qp), toAgree (DiscreteO.mk q_new))) : PCellF.ap (IProp GF)) =
      ((UORA.unit, some ((1 : Qp).half, toAgree (DiscreteO.mk q_new))) : PCellF.ap (IProp GF)) •
      ((UORA.unit, some ((1 : Qp).half, toAgree (DiscreteO.mk q_new))) : PCellF.ap (IProp GF)) :=
    Prod.ext hunit (congrArg some (Prod.ext (Qp.half_add_half 1).symm Agree.idemp.symm))
  rw [heq]
  imodintro
  icases iOwn_op.mp $$ Hpark' with ⟨H1, H2⟩
  iframe

/-- Allocate a fresh `CellId` with `pcellAuth cid (some vs) ∗ pcellFrag cid (some vs) ∗ pcellPark cid 1 1`. -/
theorem pcell_alloc (vs : PL.PLVal) :
    ⊢@{IProp GF} |==> ∃ cid : CellId,
      pcellAuth cid (some vs) ∗ pcellFrag cid (some vs) ∗ pcellPark cid 1 1 := by
  let a_auth : PCellF.ap (IProp GF) := (ExclAuth.auth (optValEncode (some vs)), none)
  let a_frag : PCellF.ap (IProp GF) := (ExclAuth.frag (optValEncode (some vs)), none)
  let a_park : PCellF.ap (IProp GF) := (UORA.unit, some ((1 : Qp), toAgree (DiscreteO.mk (1 : Qp))))
  have hv_auth : ✓ ((a_auth.1 • a_frag.1) • a_park.1) := by
    have hunit_eq :
        ((a_auth.1 • a_frag.1) • a_park.1) =
        ((ExclAuth.auth (optValEncode (some vs)) : ExclAuth.ExclAuthUR (A := Option (DiscreteO PL.PLVal))) •
          ExclAuth.frag (optValEncode (some vs))) := by
      change ((ExclAuth.auth (optValEncode (some vs)) : ExclAuth.ExclAuthUR (A := Option (DiscreteO PL.PLVal))) •
          ExclAuth.frag (optValEncode (some vs))) • UORA.unit = _
      rw [ORA.comm]
      exact UORA.unit_left_id
    rw [hunit_eq]
    exact ExclAuth.valid
  have hv : ✓ ((a_auth • a_frag) • a_park) :=
    ⟨hv_auth, ⟨Qp.valid_one, Agree.toAgree_valid⟩⟩
  imod iOwn_alloc (E := B.pcellElem) ((a_auth • a_frag) • a_park) hv with ⟨%cid, Hown⟩
  imodintro
  iexists cid
  unfold pcellAuth pcellFrag pcellPark
  icases iOwn_op.mp $$ Hown with ⟨Haf, Hpark⟩
  icases iOwn_op.mp $$ Haf with ⟨Ha, Hf⟩
  iframe Ha Hf Hpark

end PCellTokens

section PCellInvariant

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBCBaseGS hlc GF]

local instance instInvGS_pcell [inst : PL.Iris.PLGS hlc GF] : InvGS_gen hlc GF := inst.invGS

/-- 2-state VerusBelt physical swap invariant for `&'a UnsafeCell<T>` at physical address `a`:
    - Left (idle): holds `(a ↦slice vs) ∗ pcellAuth cid (some vs) ∗ pcellPark cid 1 q_idle`
    - Right (checked out): holds `pcellAuth cid none ∗ cinv.own γ_sh q_p ∗ pcellPark cid 1.half q_p`. -/
def P_pcell (a : PL.Addr) (τ : Ty) (cid : CellId) (γ_sh : GName) : IProp GF :=
  iprop((∃ (vs : PL.PLVal) (q_idle : Qp),
      ⌜vs.length = τ.sizeof⌝ ∗ (a ↦slice{.own 1} vs) ∗ pcellAuth cid (some vs) ∗ pcellPark cid 1 q_idle) ∨
    (∃ (q_p : Qp),
      pcellAuth cid none ∗ CancelableInvariant.own γ_sh q_p ∗ pcellPark cid (1 : Qp).half q_p))

instance instTimelessP_pcell (a : PL.Addr) (τ : Ty) (cid : CellId) (γ_sh : GName) :
    BI.Timeless (PROP := IProp GF) (P_pcell a τ cid γ_sh) := by
  unfold P_pcell
  infer_instance

/-- Share an owned `UnsafeCell` into a cancelable invariant `cinv (pcellN .@ cid) γ_sh (P_pcell ...)`
    at ANY mask `E` using `CancelableInvariant.alloc_strong`. -/
theorem pcell_share {E : CoPset} {a : PL.Addr} {τ : Ty} {cid : CellId} {vs : PL.PLVal} :
    ⊢@{IProp GF} (a ↦slice{.own 1} vs) -∗ ⌜vs.length = τ.sizeof⌝ -∗
      pcellAuth cid (some vs) -∗ (∃ q_idle, pcellPark cid 1 q_idle) ={E}=∗
      ∃ γ_sh, CancelableInvariant.cinv (pcellN .@ cid) γ_sh (P_pcell a τ cid γ_sh) ∗
        CancelableInvariant.own γ_sh 1 := by
  iintro Hsl %hlen Hauth ⟨%q_idle, Hpark⟩
  imod CancelableInvariant.alloc_strong (fun _ => True) PredInfinite.true E (pcellN .@ cid)
    with ⟨%γ_sh, _, Hown, Halloc⟩
  imod Halloc $$ %(P_pcell a τ cid γ_sh) [Hsl Hauth Hpark] with Hcinv
  · inext
    unfold P_pcell
    ileft
    iexists vs, q_idle
    iframe Hsl Hauth Hpark
    ipureintro; exact hlen
  imodintro
  iexists γ_sh
  iframe Hcinv Hown

/-- Unshare `&UnsafeCell` in 0 steps at `↑(pcellN .@ cid) ⊆ E` via `CancelableInvariant.acc_strong`
    at `p = 1`, refuting the Right disjunct via `own_one_l` and stripping `▷` via `[Timeless]`. -/
theorem pcell_unshare_at {E : CoPset} {a : PL.Addr} {τ : Ty} {cid : CellId} {γ_sh : GName}
    (hsub : ↑(pcellN .@ cid) ⊆ E) :
    ⊢@{IProp GF} CancelableInvariant.cinv (pcellN .@ cid) γ_sh (P_pcell a τ cid γ_sh) -∗
      CancelableInvariant.own γ_sh 1 ={E}=∗
      ∃ vs : PL.PLVal, ⌜vs.length = τ.sizeof⌝ ∗ (a ↦slice{.own 1} vs) ∗
        pcellAuth cid (some vs) ∗ (∃ q_idle, pcellPark cid 1 q_idle) := by
  iintro #Hcinv Hown1
  imod CancelableInvariant.acc_strong E (pcellN .@ cid) γ_sh 1 (P_pcell a τ cid γ_sh) hsub
    $$ Hcinv Hown1 with ⟨HP, Hown1, Hclose⟩
  iunfold P_pcell at HP
  icases HP with (>⟨%vs, %q_idle, %hlen, Hsl, Hauth, Hpark⟩ | >⟨%q_p, -, Hown_p, -⟩)
  · imod Hclose $$ %(E \ ↑(pcellN .@ cid)) [Hown1] with -
    · iright; iexact Hown1
    rw [LawfulSet.subset_union_diff hsub]
    imodintro
    iexists vs
    iframe Hsl Hauth
    isplit; · ipureintro; exact hlen
    iexists q_idle; iexact Hpark
  · iexfalso
    iapply CancelableInvariant.own_one_l $$ Hown1 Hown_p

/-- Unshare `&UnsafeCell` in 0 steps under `↑syncN ⊆ E`. -/
theorem pcell_unshare {E : CoPset} {a : PL.Addr} {τ : Ty} {cid : CellId} {γ_sh : GName}
    (hsub : ↑syncN ⊆ E) :
    ⊢@{IProp GF} CancelableInvariant.cinv (pcellN .@ cid) γ_sh (P_pcell a τ cid γ_sh) -∗
      CancelableInvariant.own γ_sh 1 ={E}=∗
      ∃ vs : PL.PLVal, ⌜vs.length = τ.sizeof⌝ ∗ (a ↦slice{.own 1} vs) ∗
        pcellAuth cid (some vs) ∗ (∃ q_idle, pcellPark cid 1 q_idle) :=
  pcell_unshare_at (CoPset.subseteq_trans (pcellN_cid_sub_syncN cid) hsub)

/-- 0-step physical checkout from `P_pcell`: consumes `CancelableInvariant.own γ_sh q` and
    `pcellFrag cid (some vs)`, closes `cinv` in the Right state immediately, and hands out
    `(a ↦slice vs)` along with the checkout witnesses (`pcellFrag cid none`,
    `pcellPark cid 1.half q.half`, `CancelableInvariant.own γ_sh q.half`). -/
theorem pcell_checkout {E : CoPset} {a : PL.Addr} {τ : Ty} {cid : CellId} {γ_sh : GName}
    {q : Qp} {vs : PL.PLVal} (hsub : ↑(pcellN .@ cid) ⊆ E) :
    ⊢@{IProp GF} CancelableInvariant.cinv (pcellN .@ cid) γ_sh (P_pcell a τ cid γ_sh) -∗
      CancelableInvariant.own γ_sh q -∗
      pcellFrag cid (some vs) ={E}=∗
      ⌜vs.length = τ.sizeof⌝ ∗ (a ↦slice{.own 1} vs) ∗
        pcellFrag cid none ∗ pcellPark cid (1 : Qp).half q.half ∗ CancelableInvariant.own γ_sh q.half := by
  iintro #Hcinv Hown Hfrag
  icases (Fractional.fractional (Φ := fun p => CancelableInvariant.own (GF := GF) γ_sh p) q.half q.half).mp
    $$ [Hown] with ⟨Hown_inv, Hown_keep⟩
  · rw [Qp.half_add_half]; iexact Hown
  imod CancelableInvariant.acc hsub $$ Hcinv Hown_inv with ⟨HP, Hown_inv, Hclose⟩
  iunfold P_pcell at HP
  icases HP with (>⟨%vs₀, %q_idle, %hlen, Hsl, Hauth, Hpark⟩ | >⟨%q_p, Hauth_none, -, -⟩)
  · icases pcellAuth_frag_agree $$ Hauth Hfrag with %heq
    injection heq with heq_vs
    subst heq_vs
    imod pcellAuth_frag_update none $$ Hauth Hfrag with ⟨Hauth', Hfrag'⟩
    imod pcellPark_update (q_new := q.half) $$ Hpark with ⟨Hpark_inv, Hpark_keep⟩
    imod Hclose $$ [Hauth' Hown_inv Hpark_inv] with -
    · inext
      unfold P_pcell
      iright
      iexists q.half
      iframe Hauth' Hown_inv Hpark_inv
    imodintro
    iframe Hsl Hfrag' Hpark_keep Hown_keep
    ipureintro; exact hlen
  · iexfalso
    icases pcellAuth_frag_agree $$ Hauth_none Hfrag with %hbad
    cases hbad

/-- 0-step physical checkin back into `P_pcell`: restores `pcellFrag cid (some vs')` and
    `CancelableInvariant.own γ_sh q`. -/
theorem pcell_checkin {E : CoPset} {a : PL.Addr} {τ : Ty} {cid : CellId} {γ_sh : GName}
    {q : Qp} {vs' : PL.PLVal} (hsub : ↑(pcellN .@ cid) ⊆ E) :
    ⊢@{IProp GF} CancelableInvariant.cinv (pcellN .@ cid) γ_sh (P_pcell a τ cid γ_sh) -∗
      ⌜vs'.length = τ.sizeof⌝ -∗
      (a ↦slice{.own 1} vs') -∗
      pcellFrag cid none -∗
      pcellPark cid (1 : Qp).half q.half -∗
      CancelableInvariant.own γ_sh q.half ={E}=∗
      pcellFrag cid (some vs') ∗ CancelableInvariant.own γ_sh q := by
  iintro #Hcinv %hlen Hsl Hfrag Hpark_keep Hown_keep
  imod CancelableInvariant.acc hsub $$ Hcinv Hown_keep with ⟨HP, Hown_keep, Hclose⟩
  iunfold P_pcell at HP
  icases HP with (>⟨%vs₀, %q_idle, -, -, -, Hpark_bad⟩ | >⟨%q_p, Hauth_none, Hown_inv, Hpark_inv⟩)
  · iexfalso
    iapply pcellPark_one_l $$ Hpark_bad Hpark_keep
  · icases pcellPark_agree $$ Hpark_inv Hpark_keep with %hq_eq
    subst hq_eq
    ihave Hpark_full : pcellPark (GF := GF) cid 1 q.half $$ [Hpark_inv Hpark_keep]
    · have hcomb := pcellPark_combine (GF := GF) (cid := cid)
        (q_f1 := (1 : Qp).half) (q_f2 := (1 : Qp).half) (q_p := q.half)
      rw [Qp.half_add_half] at hcomb
      iapply hcomb; iframe
    imod pcellAuth_frag_update (some vs') $$ Hauth_none Hfrag with ⟨Hauth', Hfrag'⟩
    imod Hclose $$ [Hsl Hauth' Hpark_full] with -
    · inext
      unfold P_pcell
      ileft
      iexists vs', q.half
      iframe Hsl Hauth' Hpark_full
      ipureintro; exact hlen
    imodintro
    iframe Hfrag'
    have hcombine :
        CancelableInvariant.own (GF := GF) γ_sh q.half ∗
          CancelableInvariant.own (GF := GF) γ_sh q.half ⊢
        CancelableInvariant.own (GF := GF) γ_sh q := by
      conv => rhs; rw [← Qp.half_add_half q]
      exact (Fractional.fractional (Φ := fun p => CancelableInvariant.own (GF := GF) γ_sh p) q.half q.half).mpr
    iapply hcombine
    iframe Hown_inv Hown_keep

/-- 1-step atomic accessor on `P_pcell`: opens `cinv` around a single atomic PL operation on `a ↦slice vs`. -/
theorem pcell_atomic_acc {E : CoPset} {a : PL.Addr} {τ : Ty} {cid : CellId} {γ_sh : GName}
    {q : Qp} {vs : PL.PLVal} (hsub : ↑(pcellN .@ cid) ⊆ E) :
    ⊢@{IProp GF} CancelableInvariant.cinv (pcellN .@ cid) γ_sh (P_pcell a τ cid γ_sh) -∗
      CancelableInvariant.own γ_sh q -∗
      pcellFrag cid (some vs) ={E, E \ ↑(pcellN .@ cid)}=∗
      ⌜vs.length = τ.sizeof⌝ ∗ (a ↦slice{.own 1} vs) ∗
      (∀ vs' : PL.PLVal, ⌜vs'.length = τ.sizeof⌝ -∗ (a ↦slice{.own 1} vs')
        ={E \ ↑(pcellN .@ cid), E}=∗
        pcellFrag cid (some vs') ∗ CancelableInvariant.own γ_sh q) := by
  iintro #Hcinv Hown Hfrag
  imod CancelableInvariant.acc hsub $$ Hcinv Hown with ⟨HP, Hown, Hclose⟩
  iunfold P_pcell at HP
  icases HP with (>⟨%vs₀, %q_idle, %hlen, Hsl, Hauth, Hpark⟩ | >⟨%q_p, Hauth_none, -, -⟩)
  · icases pcellAuth_frag_agree $$ Hauth Hfrag with %heq
    injection heq with heq_vs
    subst heq_vs
    imodintro
    iframe Hsl
    isplit; · ipureintro; exact hlen
    iintro %vs' %hlen' Hsl'
    imod pcellAuth_frag_update (some vs') $$ Hauth Hfrag with ⟨Hauth', Hfrag'⟩
    imod Hclose $$ [Hsl' Hauth' Hpark] with -
    · inext
      unfold P_pcell
      ileft
      iexists vs', q_idle
      iframe Hsl' Hauth' Hpark
      ipureintro; exact hlen'
    imodintro
    iframe Hfrag' Hown
  · iexfalso
    icases pcellAuth_frag_agree $$ Hauth_none Hfrag with %hbad
    cases hbad

end PCellInvariant

/-! ## Section 5: Address-Free `HasValConcretizes` -/

section HasValConcretizes

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBCBaseGpreS hlc GF]

/-- Address-free and `SemAdtEnv`-free flat cell-list concretization predicate `HasValConcretizes v vs`
    (using persistent `ℓ ↦addr a` tokens for borrow pointers and direct cell slices for `.unsafeCell` / `.adt`). -/
def HasValConcretizes : LLBC.Val → PL.PLVal → IProp GF
  | .lit l, vs => iprop(⌜vs = [.lit (PL.compileLit l)]⌝)
  | .bot τ, vs => iprop(⌜vs.length = τ.sizeof⌝)
  | .pair v₀ v₁, vs =>
    iprop(∃ vs₀ vs₁, ⌜vs = vs₀ ++ vs₁⌝ ∗ HasValConcretizes v₀ vs₀ ∗ HasValConcretizes v₁ vs₁)
  | .left v τ₁, vs =>
    iprop(∃ vs₀ pad, ⌜vs = .false :: (vs₀ ++ pad) ∧ pad.length = τ₁.sizeof - v.sizeof⌝ ∗
      HasValConcretizes v vs₀)
  | .right v τ₀, vs =>
    iprop(∃ vs₀ pad, ⌜vs = .true :: (vs₀ ++ pad) ∧ pad.length = τ₀.sizeof - v.sizeof⌝ ∗
      HasValConcretizes v vs₀)
  | .borrowMut ℓ _, vs => iprop(∃ a : PL.Addr, (ℓ ↦addr a) ∗ ⌜vs = [.ptr a]⌝)
  | .borrowShr ℓ, vs => iprop(∃ a : PL.Addr, (ℓ ↦addr a) ∗ ⌜vs = [.ptr a]⌝)
  | .borrowRes ℓ, vs => iprop(∃ a : PL.Addr, (ℓ ↦addr a) ∗ ⌜vs = [.ptr a]⌝)
  | .rawPtr bi off, vs => iprop(⌜vs = [.ptr ⟨bi, off⟩]⌝)
  | .unsafeCell τ _ vs', vs => iprop(⌜vs = vs' ∧ vs'.length = τ.sizeof⌝)
  | .adt s _ _ vs', vs => iprop(⌜vs = vs' ∧ vs'.length = s.sizeof⌝)
  | .loanMut _ _, _ | .loanShr _ _, _ | .loc _ _, _ | .ptr _, _
  | .unsafeCellShr _ _ _, _ | .adtShr _ _ _, _ => iprop(False)

instance instTimelessHasValConcretizes :
    (v : LLBC.Val) → (vs : PL.PLVal) → BI.Timeless (PROP := IProp GF) (HasValConcretizes v vs)
  | .lit _, _ | .bot _, _ | .borrowMut _ _, _ | .borrowShr _, _ | .borrowRes _, _
  | .rawPtr _ _, _ | .unsafeCell _ _ _, _ | .adt _ _ _ _, _
  | .loanMut _ _, _ | .loanShr _ _, _ | .loc _ _, _ | .ptr _, _
  | .unsafeCellShr _ _ _, _ | .adtShr _ _ _, _ => by
    unfold HasValConcretizes; infer_instance
  | .pair v₀ v₁, _ => by
    dsimp only [HasValConcretizes]
    haveI := fun vs₀ => instTimelessHasValConcretizes v₀ vs₀
    haveI := fun vs₁ => instTimelessHasValConcretizes v₁ vs₁
    infer_instance
  | .left v _, _ => by
    dsimp only [HasValConcretizes]
    haveI := fun vs₀ => instTimelessHasValConcretizes v vs₀
    infer_instance
  | .right v _, _ => by
    dsimp only [HasValConcretizes]
    haveI := fun vs₀ => instTimelessHasValConcretizes v vs₀
    infer_instance

instance instPersistentHasValConcretizes :
    (v : LLBC.Val) → (vs : PL.PLVal) → BI.Persistent (PROP := IProp GF) (HasValConcretizes v vs)
  | .lit _, _ | .bot _, _ | .borrowMut _ _, _ | .borrowShr _, _ | .borrowRes _, _
  | .rawPtr _ _, _ | .unsafeCell _ _ _, _ | .adt _ _ _ _, _
  | .loanMut _ _, _ | .loanShr _ _, _ | .loc _ _, _ | .ptr _, _
  | .unsafeCellShr _ _ _, _ | .adtShr _ _ _, _ => by
    unfold HasValConcretizes; infer_instance
  | .pair v₀ v₁, _ => by
    dsimp only [HasValConcretizes]
    haveI := fun vs₀ => instPersistentHasValConcretizes v₀ vs₀
    haveI := fun vs₁ => instPersistentHasValConcretizes v₁ vs₁
    infer_instance
  | .left v _, _ => by
    dsimp only [HasValConcretizes]
    haveI := fun vs₀ => instPersistentHasValConcretizes v vs₀
    infer_instance
  | .right v _, _ => by
    dsimp only [HasValConcretizes]
    haveI := fun vs₀ => instPersistentHasValConcretizes v vs₀
    infer_instance

theorem HasValConcretizes.length_eq {v : LLBC.Val} {vs : PL.PLVal} :
    HasValConcretizes (GF := GF) v vs ⊢ ⌜vs.length = v.sizeof⌝ := by
  induction v generalizing vs with
  | lit _ | rawPtr _ _ =>
    dsimp only [HasValConcretizes]; iintro %h; subst h; ipureintro; rfl
  | bot _ =>
    dsimp only [HasValConcretizes]; iintro %h; ipureintro; exact h
  | unsafeCell τ _ vs' =>
    dsimp only [HasValConcretizes]; iintro ⟨%rfl, %hlen⟩; ipureintro; exact hlen
  | adt s _ _ vs' =>
    dsimp only [HasValConcretizes]; iintro ⟨%rfl, %hlen⟩; ipureintro; exact hlen
  | pair v₀ v₁ ih₀ ih₁ =>
    dsimp only [HasValConcretizes]
    iintro ⟨%vs₀, %vs₁, %rfl, H₀, H₁⟩
    icases ih₀ $$ H₀ with %hlen₀
    icases ih₁ $$ H₁ with %hlen₁
    ipureintro; simp [Val.sizeof, hlen₀, hlen₁]
  | left v τ₁ ih =>
    dsimp only [HasValConcretizes]
    iintro ⟨%vs₀, %pad, ⟨%rfl, %hpad⟩, H₀⟩
    icases ih $$ H₀ with %hlen₀
    ipureintro
    simp only [List.length_cons, List.length_append, hlen₀, hpad, Val.sizeof]
    omega
  | right v τ₀ ih =>
    dsimp only [HasValConcretizes]
    iintro ⟨%vs₀, %pad, ⟨%rfl, %hpad⟩, H₀⟩
    icases ih $$ H₀ with %hlen₀
    ipureintro
    simp only [List.length_cons, List.length_append, hlen₀, hpad, Val.sizeof]
    omega
  | borrowMut _ _ | borrowShr _ | borrowRes _ =>
    dsimp only [HasValConcretizes]
    iintro ⟨%a, _, %rfl⟩
    ipureintro; rfl
  | loanMut _ _ | loanShr _ _ | loc _ _ | ptr _ | unsafeCellShr _ _ _ | adtShr _ _ _ =>
    dsimp only [HasValConcretizes]
    iintro Hfalse; iexfalso; iexact Hfalse

theorem HasValConcretizes.ne_nil {v : LLBC.Val} {vs : PL.PLVal} :
    HasValConcretizes (GF := GF) v vs ⊢ ⌜vs ≠ []⌝ := by
  iintro H
  icases HasValConcretizes.length_eq $$ H with %hlen
  ipureintro
  intro hnil
  rw [hnil, List.length_nil] at hlen
  have hpos := v.sizeof_pos
  omega

theorem hasValConcretizes_of_plain {v : LLBC.Val} {vs : PL.PLVal}
    (h : PlainValConcretizes v vs) :
    ⊢@{IProp GF} HasValConcretizes v vs := by
  induction v generalizing vs with
  | lit _ | rawPtr _ _ =>
    dsimp only [PlainValConcretizes] at h
    dsimp only [HasValConcretizes]
    ipureintro; exact h
  | bot _ =>
    dsimp only [PlainValConcretizes] at h
    dsimp only [HasValConcretizes]
    ipureintro; exact h
  | unsafeCell _ _ _ | adt _ _ _ _ =>
    dsimp only [PlainValConcretizes] at h
    dsimp only [HasValConcretizes]
    ipureintro; exact h
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases h with ⟨vs₀, vs₁, rfl, h₀, h₁⟩
    dsimp only [HasValConcretizes]
    iexists vs₀, vs₁
    isplit; · ipureintro; rfl
    isplit; · iapply ih₀ h₀
    · iapply ih₁ h₁
  | left v τ₁ ih =>
    rcases h with ⟨vs₀, pad, rfl, h₀, hpad⟩
    dsimp only [HasValConcretizes]
    iexists vs₀, pad
    isplit; · ipureintro; exact ⟨rfl, hpad⟩
    · iapply ih h₀
  | right v τ₀ ih =>
    rcases h with ⟨vs₀, pad, rfl, h₀, hpad⟩
    dsimp only [HasValConcretizes]
    iexists vs₀, pad
    isplit; · ipureintro; exact ⟨rfl, hpad⟩
    · iapply ih h₀
  | borrowMut _ _ | borrowShr _ | borrowRes _
  | loanMut _ _ | loanShr _ _ | loc _ _ | ptr _
  | unsafeCellShr _ _ _ | adtShr _ _ _ => exact False.elim h

theorem hasValConcretizes_iff_plain_of_ownPlainVal {v : LLBC.Val} {hv : DataVal} {vs : PL.PLVal}
    (h : OwnPlainValLLBC v hv) :
    HasValConcretizes (GF := GF) v vs ⊣⊢ ⌜PlainValConcretizes v vs⌝ := by
  refine ⟨?_, ?_⟩
  · induction h generalizing vs with
    | lit l | rawPtr _ _ | unsafeCell _ _ _ | adt _ _ _ _ =>
      dsimp only [HasValConcretizes, PlainValConcretizes]; iintro $
    | pair _ _ ih₀ ih₁ =>
      dsimp only [HasValConcretizes, PlainValConcretizes]
      iintro ⟨%vs₀, %vs₁, %rfl, H₀, H₁⟩
      icases ih₀ $$ H₀ with %h₀
      icases ih₁ $$ H₁ with %h₁
      ipureintro; exact ⟨vs₀, vs₁, rfl, h₀, h₁⟩
    | left _ ih =>
      dsimp only [HasValConcretizes, PlainValConcretizes]
      iintro ⟨%vs₀, %pad, ⟨%rfl, %hpad⟩, H₀⟩
      icases ih $$ H₀ with %h₀
      ipureintro; exact ⟨vs₀, pad, rfl, h₀, hpad⟩
    | right _ ih =>
      dsimp only [HasValConcretizes, PlainValConcretizes]
      iintro ⟨%vs₀, %pad, ⟨%rfl, %hpad⟩, H₀⟩
      icases ih $$ H₀ with %h₀
      ipureintro; exact ⟨vs₀, pad, rfl, h₀, hpad⟩
  · iintro %hp
    iapply hasValConcretizes_of_plain hp

theorem hasValConcretizes_iff_plain {τ : Ty} {v : LLBC.Val} {hv : DataVal} {vs : PL.PLVal}
    (h : OwnPlainValTyLLBC τ v hv) :
    HasValConcretizes (GF := GF) v vs ⊣⊢ ⌜PlainValConcretizes v vs⌝ :=
  hasValConcretizes_iff_plain_of_ownPlainVal h.to_ownPlainValLLBC

end HasValConcretizes

/-! ## Section 6: Open `SemTyInterp`, `SemAdtEntry`, `SemAdtEnv`, `evalTySem`, & `LLBCGS` -/

section OpenSemAdt

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBCBaseGS hlc GF]

local instance instInvGS_openSemAdt [inst : PL.Iris.PLGS hlc GF] : InvGS_gen hlc GF := inst.invGS

/-- Semantic type interpretation under `[LLBCBaseGS hlc GF]`, parameterized by `ThreadId`
    with address-free `own` and address-indexed `shr`. -/
structure SemTyInterp (hlc : HasLC) (GF : BundledGFunctors) [LLBCBaseGS hlc GF] where
  own : ThreadId → LLBC.Val → PL.PLVal → IProp GF
  shr : ThreadId → Qp → PL.Addr → LLBC.Val → IProp GF
  timeless_own : ∀ γt v vs, BI.Timeless (own γt v vs)
  fractional_shr : ∀ γt a u, Fractional (fun q => shr γt q a u)
  own_wf : ∀ γt v vs,
    own γt v vs ⊢
      ⌜vs.length = v.sizeof ∧ v.isLLBC = Bool.true ∧
        v.hasOuterLoan = Bool.false ∧ v.hasNoLoanShr = Bool.true⌝
  share : ∀ {E : CoPset} {γt : ThreadId} {a : PL.Addr} {v : LLBC.Val} {vs : PL.PLVal},
    ⊢ (a ↦slice vs) ∗ own γt v vs ={E}=∗
      ∃ u_shr, ⌜ShareRel v u_shr⌝ ∗ shr γt 1 a u_shr
  unshare : ∀ {E : CoPset} {γt : ThreadId} {a : PL.Addr} {u_shr : LLBC.Val},
    ↑syncN ⊆ E →
    ⊢ shr γt 1 a u_shr ={E}=∗
      ∃ v_own vs',
        ⌜ShareRel v_own u_shr ∧ v_own.isLLBC = Bool.true ∧
          v_own.hasOuterLoan = Bool.false ∧ v_own.hasNoLoanShr = Bool.true⌝ ∗
        (a ↦slice vs') ∗ own γt v_own vs'

private theorem SemTyInterp.own_wf_keep (I : SemTyInterp hlc GF) (γt : ThreadId)
    (v : LLBC.Val) (vs : PL.PLVal) :
    I.own γt v vs ⊢ I.own γt v vs ∗
      ⌜vs.length = v.sizeof ∧ v.isLLBC = Bool.true ∧
        v.hasOuterLoan = Bool.false ∧ v.hasNoLoanShr = Bool.true⌝ :=
  BI.persistent_entails_left (I.own_wf γt v vs)

/-- RustBelt semantic `Send` predicate on a `SemTyInterp`: `own` is `ThreadId`-independent
    on plain owned values of type `τ`. -/
def IsSemSend (τ : Ty) (I : SemTyInterp hlc GF) : Prop :=
  ∀ hv v vs γt γt', OwnPlainValTyLLBC τ v hv → (I.own γt v vs ⊢ I.own γt' v vs)

/-- RustBelt semantic `Sync` predicate on a `SemTyInterp`: `shr` is `ThreadId`-independent
    on plain shared values of type `τ`. -/
def IsSemSync (τ : Ty) (I : SemTyInterp hlc GF) : Prop :=
  ∀ hv u q a γt γt', ShrPlainValTyLLBC τ u hv → (I.shr γt q a u ⊢ I.shr γt' q a u)

/-- Semantic interpretation of an open nominal ADT `s : AdtSpec`:
    address-free `adtOwn` (`Timeless`!) and address-indexed `adtShr` (`Fractional`),
    plain-`fupd` `share`/`unshare`, and `Send`/`Sync` obligations. -/
structure SemAdtEntry (hlc : HasLC) (GF : BundledGFunctors) [LLBCBaseGS hlc GF] (s : AdtSpec) where
  adtOwn : ThreadId → ModelVal → ModelVal → PL.PLVal → IProp GF
  adtShr : ThreadId → Qp → PL.Addr → ModelVal → ModelVal → IProp GF
  timeless_own : ∀ γt mv aux vs, BI.Timeless (adtOwn γt mv aux vs)
  fractional_shr : ∀ γt a mv aux, Fractional (fun q => adtShr γt q a mv aux)
  share : ∀ {E : CoPset} {γt : ThreadId} {a : PL.Addr} {mv ownAux : ModelVal} {vs : PL.PLVal},
    vs.length = s.sizeof →
    ⊢ (a ↦slice vs) ∗ adtOwn γt mv ownAux vs ={E}=∗
      ∃ shrAux, adtShr γt 1 a mv shrAux
  unshare : ∀ {E : CoPset} {γt : ThreadId} {a : PL.Addr} {mv shrAux : ModelVal},
    ↑syncN ⊆ E →
    ⊢ adtShr γt 1 a mv shrAux ={E}=∗
      ∃ ownAux' vs', ⌜vs'.length = s.sizeof⌝ ∗ (a ↦slice vs') ∗ adtOwn γt mv ownAux' vs'
  hSend : s.flags.isSend = Bool.true →
    ∀ mv aux vs γt γt', ModelValHasTy mv s.model →
      (adtOwn γt mv aux vs ⊢ adtOwn γt' mv aux vs)
  hSync : s.flags.isSync = Bool.true →
    ∀ mv aux q a γt γt', ModelValHasTy mv s.model →
      (adtShr γt q a mv aux ⊢ adtShr γt' q a mv aux)
  projKeyOf : ModelVal → ModelVal → ModelVal := fun _ _ => .unit
  shrProjKeyOf : ModelVal → ModelVal → ModelVal := fun _ _ => .unit
  shareKeyed : s.regionArgs ≠ [] →
    ∀ {E : CoPset} {γt : ThreadId} {a : PL.Addr} {mv ownAux : ModelVal} {vs : PL.PLVal},
      vs.length = s.sizeof →
      ⊢ (a ↦slice vs) ∗ adtOwn γt mv ownAux vs ={E}=∗
        ∃ shrAux, ⌜shrProjKeyOf mv shrAux = projKeyOf mv ownAux⌝ ∗ adtShr γt 1 a mv shrAux
    := by intro h; exact absurd rfl h
  unshareKeyed : s.regionArgs ≠ [] →
    ∀ {E : CoPset} {γt : ThreadId} {a : PL.Addr} {mv shrAux : ModelVal},
      ↑syncN ⊆ E →
      ⊢ adtShr γt 1 a mv shrAux ={E}=∗
        ∃ ownAux' vs', ⌜vs'.length = s.sizeof ∧ projKeyOf mv ownAux' = shrProjKeyOf mv shrAux⌝ ∗
          (a ↦slice vs') ∗ adtOwn γt mv ownAux' vs'
    := by intro h; exact absurd rfl h
  adtProj : (idx : Nat) → ThreadId → (key : ModelVal) → DataVal → IProp GF :=
    fun _ _ _ _ => iprop(False)
  hProjSend : s.flags.isSend = Bool.true →
    ∀ idx key gb γt γt', adtProj idx γt key gb ⊢ adtProj idx γt' key gb
    := by intros; exact BI.entails_refl
  hProjTy : ∀ idx key gb γt,
    adtProj idx γt key gb ⊢
      ⌜match s.regionBackModels[idx]? with
       | some (some bm) => DataValHasTy gb (modelTyToBackDataTy s.name bm)
       | _ => gb = .lit .unit⌝
    := by intros; iintro H; iexfalso; iexact H
  forgetBackVal : (idx : Nat) → ModelVal → DataVal := fun idx mv => adtForgetBackVal s idx mv
  hForget :
    ∀ {E : CoPset} {γt : ThreadId} {mv ownAux : ModelVal} {vs : PL.PLVal}, ↑syncN ⊆ E →
      ⊢ adtOwn γt mv ownAux vs ={E}=∗
        [∗list] idx ∈ List.range s.regionArgs.length,
          adtProj idx γt (projKeyOf mv ownAux) (forgetBackVal idx mv)
    := by intros; iintro _; imodintro; istop; exact BI.BigSepL.bigSepL_nil_intro
  hForgetVal :
    ∀ idx mv, forgetBackVal idx mv = adtForgetBackVal s idx mv
    := by intros; rfl

/-- Derived keyed `share` lemma dispatching on `s.regionArgs.isEmpty`. -/
theorem SemAdtEntry.share_keyed {s : AdtSpec} (entry : SemAdtEntry hlc GF s)
    {E : CoPset} {γt : ThreadId} {a : PL.Addr} {mv ownAux : ModelVal} {vs : PL.PLVal}
    (hlen : vs.length = s.sizeof) :
    ⊢ (a ↦slice vs) ∗ entry.adtOwn γt mv ownAux vs ={E}=∗
      ∃ shrAux,
        ⌜s.regionArgs ≠ [] → entry.shrProjKeyOf mv shrAux = entry.projKeyOf mv ownAux⌝ ∗
        entry.adtShr γt 1 a mv shrAux := by
  cases hrs : s.regionArgs with
  | cons _ _ =>
    have hne : s.regionArgs ≠ [] := by simp [hrs]
    iintro H
    imod entry.shareKeyed hne hlen $$ H with ⟨%shrAux, %hkey, Hshr⟩
    imodintro
    iexists shrAux
    isplit; · ipureintro; intro _; exact hkey
    iexact Hshr
  | nil =>
    iintro H
    imod entry.share hlen $$ H with ⟨%shrAux, Hshr⟩
    imodintro
    iexists shrAux
    isplit; · ipureintro; intro h; exact absurd rfl h
    iexact Hshr

/-- Derived keyed `unshare` lemma dispatching on `s.regionArgs.isEmpty`. -/
theorem SemAdtEntry.unshare_keyed {s : AdtSpec} (entry : SemAdtEntry hlc GF s)
    {E : CoPset} {γt : ThreadId} {a : PL.Addr} {mv shrAux : ModelVal}
    (hsub : ↑syncN ⊆ E) :
    ⊢ entry.adtShr γt 1 a mv shrAux ={E}=∗
      ∃ ownAux' vs',
        ⌜vs'.length = s.sizeof ∧
          (s.regionArgs ≠ [] → entry.projKeyOf mv ownAux' = entry.shrProjKeyOf mv shrAux)⌝ ∗
        (a ↦slice vs') ∗ entry.adtOwn γt mv ownAux' vs' := by
  cases hrs : s.regionArgs with
  | cons _ _ =>
    have hne : s.regionArgs ≠ [] := by simp [hrs]
    iintro Hshr
    imod entry.unshareKeyed hne hsub $$ Hshr with ⟨%ownAux', %vs', %hp, Hsl, Hown⟩
    imodintro
    iexists ownAux', vs'
    isplit; · ipureintro; exact ⟨hp.1, fun _ => hp.2⟩
    iframe Hsl Hown
  | nil =>
    iintro Hshr
    imod entry.unshare hsub $$ Hshr with ⟨%ownAux', %vs', %hlen, Hsl, Hown⟩
    imodintro
    iexists ownAux', vs'
    isplit; · ipureintro; exact ⟨hlen, fun h => absurd rfl h⟩
    iframe Hsl Hown

/-- Empty `SemAdtEntry` (uninhabited: `adtOwn := False`, `adtShr := False`). -/
def SemAdtEntry.empty (s : AdtSpec) : SemAdtEntry hlc GF s where
  adtOwn _ _ _ _ := iprop(False)
  adtShr _ _ _ _ _ := iprop(False)
  timeless_own _ _ _ _ := inferInstance
  fractional_shr _ _ _ _ :=
    ⟨fun _ _ => ⟨by iintro H; iexfalso; iexact H, by iintro ⟨H, _⟩; iexact H⟩⟩
  share _ := by iintro ⟨_, H⟩; iexfalso; iexact H
  unshare _ := by iintro H; iexfalso; iexact H
  hSend _ _ _ _ _ _ _ := by iintro H; iexact H
  hSync _ _ _ _ _ _ _ _ := by iintro H; iexact H
  shareKeyed := by intros; iintro ⟨_, H⟩; iexfalso; iexact H
  unshareKeyed := by intros; iintro H; iexfalso; iexact H
  hProjSend _ _ _ _ _ _ := BI.entails_refl
  forgetBackVal := fun idx mv => adtForgetBackVal s idx mv
  hForget := by intros; iintro H; iexfalso; iexact H
  hForgetVal := fun _ _ => rfl

/-- Open semantic ADT environment mapping `(s : AdtSpec)` and interpreted type arguments
    to a `SemAdtEntry hlc GF s`. -/
abbrev SemAdtEnv (hlc : HasLC) (GF : BundledGFunctors) [LLBCBaseGS hlc GF] : Type _ :=
  (s : AdtSpec) → List (Ty × SemTyInterp hlc GF) → SemAdtEntry hlc GF s

/-- Empty open ADT environment (no ADTs inhabited). -/
def SemAdtEnv.empty : SemAdtEnv hlc GF :=
  fun s _ => SemAdtEntry.empty s

/-- Well-formedness of a `SemAdtEnv`: `Send`, `Sync`, and `adtProj` `Send` soundness given well-typed `args`. -/
structure WellFormedSemAdtEnv (adtEnv : SemAdtEnv hlc GF) : Prop where
  send_sound : ∀ (s : AdtSpec) (args : List (Ty × SemTyInterp hlc GF)),
    (∀ p ∈ args, (p.1.isSend = Bool.true → IsSemSend p.1 p.2) ∧
                 (p.1.isSync = Bool.true → IsSemSync p.1 p.2)) →
    s.flags.isSend = Bool.true →
    ∀ mv aux vs γt γt', ModelValHasTy mv s.model →
      ((adtEnv s args).adtOwn γt mv aux vs ⊢ (adtEnv s args).adtOwn γt' mv aux vs)
  sync_sound : ∀ (s : AdtSpec) (args : List (Ty × SemTyInterp hlc GF)),
    (∀ p ∈ args, (p.1.isSend = Bool.true → IsSemSend p.1 p.2) ∧
                 (p.1.isSync = Bool.true → IsSemSync p.1 p.2)) →
    s.flags.isSync = Bool.true →
    ∀ mv aux q a γt γt', ModelValHasTy mv s.model →
      ((adtEnv s args).adtShr γt q a mv aux ⊢ (adtEnv s args).adtShr γt' q a mv aux)
  projSend_sound : ∀ (s : AdtSpec) (args : List (Ty × SemTyInterp hlc GF)),
    (∀ p ∈ args, (p.1.isSend = Bool.true → IsSemSend p.1 p.2) ∧
                 (p.1.isSync = Bool.true → IsSemSync p.1 p.2)) →
    s.flags.isSend = Bool.true →
    ∀ idx key gb γt γt',
      ((adtEnv s args).adtProj idx γt key gb ⊢ (adtEnv s args).adtProj idx γt' key gb)

/-- Any `SemAdtEnv` whose entries unconditionally satisfy `hSend`/`hSync`/`hProjSend` is automatically well-formed. -/
theorem WellFormedSemAdtEnv.ofEntries (adtEnv : SemAdtEnv hlc GF) :
    WellFormedSemAdtEnv adtEnv where
  send_sound s args _ := (adtEnv s args).hSend
  sync_sound s args _ := (adtEnv s args).hSync
  projSend_sound s args _ := (adtEnv s args).hProjSend

theorem WellFormedSemAdtEnv.empty :
    WellFormedSemAdtEnv (SemAdtEnv.empty (hlc := hlc) (GF := GF)) :=
  WellFormedSemAdtEnv.ofEntries SemAdtEnv.empty

end OpenSemAdt

section EvalTySem

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBCBaseGS hlc GF]

local instance instInvGS_evalTySem [inst : PL.Iris.PLGS hlc GF] : InvGS_gen hlc GF := inst.invGS

/-- Helper to split a homogeneous `a ↦slice (vs₁ ++ vs₂)` and preserve `Fractional` on `shr` pads. -/
theorem pointsToSlice_agree_of_length_eq {a : PL.Addr} {dq₁ dq₂ : DFrac} {vs₁ vs₂ : PL.PLVal}
    (hlen : vs₁.length = vs₂.length) :
    (a ↦slice{dq₁} vs₁) ∗ (a ↦slice{dq₂} vs₂) ⊢@{IProp GF} ⌜vs₁ = vs₂⌝ := by
  induction vs₁ generalizing a vs₂ with
  | nil =>
    cases vs₂ with
    | nil => iintro _; ipureintro; rfl
    | cons _ _ => simp at hlen
  | cons c₁ cs₁ ih =>
    cases vs₂ with
    | nil => simp at hlen
    | cons c₂ cs₂ =>
      simp only [PL.Iris.pointsToSlice_cons]
      iintro ⟨⟨Hc₁, Hcs₁⟩, ⟨Hc₂, Hcs₂⟩⟩
      icases PL.Iris.pointsToCell_agree $$ [Hc₁ Hc₂] with %hc
      · iframe Hc₁ Hc₂
      icases ih (Nat.succ.inj hlen) (a := a.shift 1) $$ [Hcs₁ Hcs₂] with %hcs
      · iframe Hcs₁ Hcs₂
      ipureintro; rw [hc, hcs]

instance instFractionalPointsToSlice (a : PL.Addr) (vs : PL.PLVal) :
    Fractional (PROP := IProp GF) (fun q => a ↦slice{.own q} vs) := by
  induction vs generalizing a with
  | nil =>
    simp only [PL.Iris.pointsToSlice_nil]
    infer_instance
  | cons c vs ih =>
    simp only [PL.Iris.pointsToSlice_cons]
    haveI := ih (a.shift 1)
    infer_instance

theorem fractional_sized_slice (a : PL.Addr) (k : Nat) :
    Fractional (PROP := IProp GF)
      (fun q => iprop(∃ vs : PL.PLVal, ⌜vs.length = k⌝ ∗ (a ↦slice{.own q} vs))) where
  fractional p q := by
    refine ⟨?_, ?_⟩
    · iintro ⟨%vs, %hlen, Hsl⟩
      icases (Fractional.fractional (Φ := fun q => a ↦slice{.own q} vs) p q).mp $$ Hsl with ⟨H₁, H₂⟩
      isplitl [H₁] <;> (iexists vs; iframe; ipureintro; exact hlen)
    · iintro ⟨⟨%vs₁, %hlen₁, H₁⟩, ⟨%vs₂, %hlen₂, H₂⟩⟩
      icases pointsToSlice_agree_of_length_eq (hlen₁.trans hlen₂.symm) $$ [H₁ H₂] with %heq
      · iframe H₁ H₂
      subst heq
      iexists vs₁
      isplit; · ipureintro; exact hlen₁
      iapply (Fractional.fractional (Φ := fun q => a ↦slice{.own q} vs₁) p q).mpr
      iframe H₁ H₂

private def semTyBool : SemTyInterp hlc GF where
  own _ v vs := iprop(∃ b : Bool, ⌜v = .lit (.bool b) ∧ vs = [.lit (PL.compileLit (.bool b))]⌝)
  shr _ q a u := iprop(∃ b : Bool, ⌜u = .lit (.bool b)⌝ ∗ (a ↦cell{.own q} .lit (PL.compileLit (.bool b))))
  timeless_own _ _ _ := inferInstance
  fractional_shr _ a u := by
    refine ⟨fun p q => ⟨?_, ?_⟩⟩
    · iintro ⟨%b, %heq, Hc⟩
      subst heq
      icases (Fractional.fractional (PROP := IProp GF) (Φ := fun q => a ↦cell{.own q} .lit (PL.compileLit (.bool b))) p q).mp $$ Hc
        with ⟨H₁, H₂⟩
      isplitl [H₁] <;> (iexists b; iframe; ipureintro; rfl)
    · iintro ⟨⟨%b₁, %heq₁, H₁⟩, ⟨%b₂, %heq₂, H₂⟩⟩
      subst heq₁
      injection heq₂ with hl; injection hl with hb; subst hb
      iexists b₁
      isplit; · ipureintro; rfl
      iapply (Fractional.fractional (PROP := IProp GF) (Φ := fun q => a ↦cell{.own q} .lit (PL.compileLit (.bool b₁))) p q).mpr
      iframe H₁ H₂
  own_wf _ _ _ := by
    iintro ⟨%b, %heq₁, %heq₂⟩
    subst heq₁ heq₂
    ipureintro
    exact ⟨rfl, rfl, rfl, rfl⟩
  share := by
    intro E γt a v vs
    iintro ⟨Hsl, %b, %heq₁, %heq₂⟩
    subst heq₁ heq₂
    rw [(PL.Iris.pointsToSlice_singleton _ (.own 1) _).to_eq]
    imodintro
    iexists (.lit (.bool b))
    isplit; · ipureintro; exact .lit (.bool b)
    iexists b
    iframe Hsl
    ipureintro; rfl
  unshare _ := by
    iintro ⟨%b, %rfl, Hc⟩
    imodintro
    iexists (.lit (.bool b)), [.lit (PL.compileLit (.bool b))]
    isplit; · ipureintro; exact ⟨.lit (.bool b), rfl, rfl, rfl⟩
    isplitl [Hc]
    · rw [(PL.Iris.pointsToSlice_singleton _ (.own 1) _).to_eq]; iexact Hc
    · iexists b; ipureintro; exact ⟨rfl, rfl⟩

private def semTyInt : SemTyInterp hlc GF where
  own _ v vs := iprop(∃ n : Int, ⌜v = .lit (.int n) ∧ vs = [.lit (PL.compileLit (.int n))]⌝)
  shr _ q a u := iprop(∃ n : Int, ⌜u = .lit (.int n)⌝ ∗ (a ↦cell{.own q} .lit (PL.compileLit (.int n))))
  timeless_own _ _ _ := inferInstance
  fractional_shr _ a u := by
    refine ⟨fun p q => ⟨?_, ?_⟩⟩
    · iintro ⟨%n, %heq, Hc⟩
      subst heq
      icases (Fractional.fractional (PROP := IProp GF) (Φ := fun q => a ↦cell{.own q} .lit (PL.compileLit (.int n))) p q).mp $$ Hc
        with ⟨H₁, H₂⟩
      isplitl [H₁] <;> (iexists n; iframe; ipureintro; rfl)
    · iintro ⟨⟨%n₁, %heq₁, H₁⟩, ⟨%n₂, %heq₂, H₂⟩⟩
      subst heq₁
      injection heq₂ with hl; injection hl with hn; subst hn
      iexists n₁
      isplit; · ipureintro; rfl
      iapply (Fractional.fractional (PROP := IProp GF) (Φ := fun q => a ↦cell{.own q} .lit (PL.compileLit (.int n₁))) p q).mpr
      iframe H₁ H₂
  own_wf _ _ _ := by
    iintro ⟨%n, %heq₁, %heq₂⟩
    subst heq₁ heq₂
    ipureintro
    exact ⟨rfl, rfl, rfl, rfl⟩
  share := by
    intro E γt a v vs
    iintro ⟨Hsl, %n, %heq₁, %heq₂⟩
    subst heq₁ heq₂
    rw [(PL.Iris.pointsToSlice_singleton _ (.own 1) _).to_eq]
    imodintro
    iexists (.lit (.int n))
    isplit; · ipureintro; exact .lit (.int n)
    iexists n
    iframe Hsl
    ipureintro; rfl
  unshare _ := by
    iintro ⟨%n, %heq, Hc⟩
    subst heq
    imodintro
    iexists (.lit (.int n)), [.lit (PL.compileLit (.int n))]
    isplit; · ipureintro; exact ⟨.lit (.int n), rfl, rfl, rfl⟩
    isplitl [Hc]
    · rw [(PL.Iris.pointsToSlice_singleton _ (.own 1) _).to_eq]; iexact Hc
    · iexists n; ipureintro; exact ⟨rfl, rfl⟩

private def semTyUnit : SemTyInterp hlc GF where
  own _ v vs := iprop(⌜v = .lit .unit ∧ vs = [.lit (PL.compileLit .unit)]⌝)
  shr _ q a u := iprop(⌜u = .lit .unit⌝ ∗ (a ↦cell{.own q} .lit (PL.compileLit .unit)))
  timeless_own _ _ _ := inferInstance
  fractional_shr _ a u := by
    refine ⟨fun p q => ⟨?_, ?_⟩⟩
    · iintro ⟨%heq, Hc⟩
      subst heq
      icases (Fractional.fractional (PROP := IProp GF) (Φ := fun q => a ↦cell{.own q} .lit (PL.compileLit .unit)) p q).mp $$ Hc
        with ⟨H₁, H₂⟩
      isplitl [H₁] <;> (iframe; ipureintro; rfl)
    · iintro ⟨⟨%heq, H₁⟩, ⟨_, H₂⟩⟩
      subst heq
      isplit; · ipureintro; rfl
      iapply (Fractional.fractional (PROP := IProp GF) (Φ := fun q => a ↦cell{.own q} .lit (PL.compileLit .unit)) p q).mpr
      iframe H₁ H₂
  own_wf _ _ _ := by
    iintro ⟨%heq₁, %heq₂⟩
    subst heq₁ heq₂
    ipureintro
    exact ⟨rfl, rfl, rfl, rfl⟩
  share := by
    intro E γt a v vs
    iintro ⟨Hsl, %heq₁, %heq₂⟩
    subst heq₁ heq₂
    rw [(PL.Iris.pointsToSlice_singleton _ (.own 1) _).to_eq]
    imodintro
    iexists (.lit .unit)
    isplit; · ipureintro; exact .lit .unit
    iframe Hsl
    ipureintro; rfl
  unshare _ := by
    iintro ⟨%heq, Hc⟩
    subst heq
    imodintro
    iexists (.lit .unit), [.lit (PL.compileLit .unit)]
    isplit; · ipureintro; exact ⟨.lit .unit, rfl, rfl, rfl⟩
    isplitl [Hc]
    · rw [(PL.Iris.pointsToSlice_singleton _ (.own 1) _).to_eq]; iexact Hc
    · ipureintro; exact ⟨rfl, rfl⟩

private def semTyRawPtr : SemTyInterp hlc GF where
  own _ v vs := iprop(∃ bi off : Nat, ⌜v = .rawPtr bi off ∧ vs = [.ptr ⟨bi, off⟩]⌝)
  shr _ q a u := iprop(∃ bi off : Nat, ⌜u = .rawPtr bi off⌝ ∗ (a ↦cell{.own q} .ptr ⟨bi, off⟩))
  timeless_own _ _ _ := inferInstance
  fractional_shr _ a u := by
    refine ⟨fun p q => ⟨?_, ?_⟩⟩
    · iintro ⟨%bi, %off, %heq, Hc⟩
      subst heq
      icases (Fractional.fractional (PROP := IProp GF) (Φ := fun q => a ↦cell{.own q} .ptr ⟨bi, off⟩) p q).mp $$ Hc
        with ⟨H₁, H₂⟩
      isplitl [H₁] <;> (iexists bi, off; iframe; ipureintro; rfl)
    · iintro ⟨⟨%bi₁, %off₁, %heq₁, H₁⟩, ⟨%bi₂, %off₂, %heq₂, H₂⟩⟩
      subst heq₁
      injection heq₂ with hbi hoff; subst hbi hoff
      iexists bi₁, off₁
      isplit; · ipureintro; rfl
      iapply (Fractional.fractional (PROP := IProp GF) (Φ := fun q => a ↦cell{.own q} .ptr ⟨bi₁, off₁⟩) p q).mpr
      iframe H₁ H₂
  own_wf _ _ _ := by
    iintro ⟨%bi, %off, %heq₁, %heq₂⟩
    subst heq₁ heq₂
    ipureintro
    exact ⟨rfl, rfl, rfl, rfl⟩
  share := by
    intro E γt a v vs
    iintro ⟨Hsl, %bi, %off, %heq₁, %heq₂⟩
    subst heq₁ heq₂
    rw [(PL.Iris.pointsToSlice_singleton _ (.own 1) _).to_eq]
    imodintro
    iexists (.rawPtr bi off)
    isplit; · ipureintro; exact .rawPtr bi off
    iexists bi, off
    iframe Hsl
    ipureintro; rfl
  unshare _ := by
    iintro ⟨%bi, %off, %heq, Hc⟩
    subst heq
    imodintro
    iexists (.rawPtr bi off), [.ptr ⟨bi, off⟩]
    isplit; · ipureintro; exact ⟨.rawPtr bi off, rfl, rfl, rfl⟩
    isplitl [Hc]
    · rw [(PL.Iris.pointsToSlice_singleton _ (.own 1) _).to_eq]; iexact Hc
    · iexists bi, off; ipureintro; exact ⟨rfl, rfl⟩

private def semTyEmpty : SemTyInterp hlc GF where
  own _ _ _ := iprop(False)
  shr _ _ _ _ := iprop(False)
  timeless_own _ _ _ := inferInstance
  fractional_shr _ _ _ :=
    ⟨fun _ _ => ⟨by iintro H; iexfalso; iexact H, by iintro ⟨H, _⟩; iexact H⟩⟩
  own_wf _ _ _ := by iintro H; iexfalso; iexact H
  share := by intro _ _ _ _ _; iintro ⟨_, H⟩; iexfalso; iexact H
  unshare _ := by iintro H; iexfalso; iexact H

private def semTyPair (I₀ I₁ : SemTyInterp hlc GF) : SemTyInterp hlc GF where
  own γt v vs :=
    iprop(∃ v₀ v₁ vs₀ vs₁, ⌜v = .pair v₀ v₁ ∧ vs = vs₀ ++ vs₁⌝ ∗ I₀.own γt v₀ vs₀ ∗ I₁.own γt v₁ vs₁)
  shr γt q a u :=
    iprop(∃ (u₀ u₁ : LLBC.Val), ⌜u = .pair u₀ u₁⌝ ∗ I₀.shr γt q a u₀ ∗ I₁.shr γt q (a.shift u₀.sizeof) u₁)
  timeless_own γt v vs := by
    haveI := I₀.timeless_own γt
    haveI := I₁.timeless_own γt
    infer_instance
  fractional_shr γt a u := by
    haveI := fun (u₀ : LLBC.Val) => I₀.fractional_shr γt a u₀
    haveI := fun (u₀ u₁ : LLBC.Val) => I₁.fractional_shr γt (a.shift u₀.sizeof) u₁
    refine ⟨fun p q => ⟨?_, ?_⟩⟩
    · iintro ⟨%u₀, %u₁, %heq, H₀, H₁⟩
      subst heq
      icases (I₀.fractional_shr γt a u₀).fractional p q |>.mp $$ H₀ with ⟨H₀₁, H₀₂⟩
      icases (I₁.fractional_shr γt (a.shift u₀.sizeof) u₁).fractional p q |>.mp $$ H₁ with ⟨H₁₁, H₁₂⟩
      isplitl [H₀₁ H₁₁]
      · iexists u₀, u₁; iframe H₀₁ H₁₁; ipureintro; rfl
      · iexists u₀, u₁; iframe H₀₂ H₁₂; ipureintro; rfl
    · iintro ⟨⟨%u₀, %u₁, %heq₁, H₀₁, H₁₁⟩, ⟨%u₀', %u₁', %heq₂, H₀₂, H₁₂⟩⟩
      subst heq₁
      injection heq₂ with h0 h1; subst h0 h1
      iexists u₀, u₁
      isplit; · ipureintro; rfl
      isplitl [H₀₁ H₀₂]
      · iapply (I₀.fractional_shr γt a u₀).fractional p q |>.mpr; iframe H₀₁ H₀₂
      · iapply (I₁.fractional_shr γt (a.shift u₀.sizeof) u₁).fractional p q |>.mpr; iframe H₁₁ H₁₂
  own_wf γt v vs := by
    iintro ⟨%v₀, %v₁, %vs₀, %vs₁, ⟨%heq₁, %heq₂⟩, H₀, H₁⟩
    subst heq₁ heq₂
    icases I₀.own_wf γt v₀ vs₀ $$ H₀ with ⟨%hlen₀, %hllbc₀, %hloan₀, %hnoShr₀⟩
    icases I₁.own_wf γt v₁ vs₁ $$ H₁ with ⟨%hlen₁, %hllbc₁, %hloan₁, %hnoShr₁⟩
    ipureintro
    refine ⟨by simp [Val.sizeof, hlen₀, hlen₁], by simp [Val.isLLBC, hllbc₀, hllbc₁],
      by simp [Val.hasOuterLoan, hloan₀, hloan₁], by simp [Val.hasNoLoanShr, hnoShr₀, hnoShr₁]⟩
  share := by
    intro E γt a v vs
    iintro ⟨Hsl, %v₀, %v₁, %vs₀, %vs₁, ⟨%heq₁, %heq₂⟩, H₀, H₁⟩
    subst heq₁ heq₂
    icases I₀.own_wf_keep _ v₀ vs₀ $$ H₀ with ⟨H₀, %hlen₀, -⟩
    icases (PL.Iris.pointsToSlice_append _ (.own 1) vs₀ vs₁).mp $$ Hsl with ⟨Hsl₀, Hsl₁⟩
    rw [hlen₀]
    imod I₀.share $$ [Hsl₀ H₀] with ⟨%u₀, %hrel₀, Hs₀⟩
    · iframe Hsl₀ H₀
    imod I₁.share $$ [Hsl₁ H₁] with ⟨%u₁, %hrel₁, Hs₁⟩
    · iframe Hsl₁ H₁
    imodintro
    iexists (.pair u₀ u₁)
    isplit; · ipureintro; exact .pair hrel₀ hrel₁
    iexists u₀, u₁
    rw [hrel₀.sizeof_eq]
    iframe Hs₀ Hs₁
    ipureintro; rfl
  unshare hsub := by
    iintro ⟨%u₀, %u₁, %heq, Hs₀, Hs₁⟩
    subst heq
    imod I₀.unshare hsub $$ Hs₀ with ⟨%v₀, %vs₀, %hwf₀, Hsl₀, Ho₀⟩
    imod I₁.unshare hsub $$ Hs₁ with ⟨%v₁, %vs₁, %hwf₁, Hsl₁, Ho₁⟩
    icases I₀.own_wf_keep _ v₀ vs₀ $$ Ho₀ with ⟨Ho₀, %hlen₀, -⟩
    imodintro
    iexists (.pair v₀ v₁), (vs₀ ++ vs₁)
    isplit
    · ipureintro
      refine ⟨.pair hwf₀.1 hwf₁.1, by simp [Val.isLLBC, hwf₀.2.1, hwf₁.2.1],
        by simp [Val.hasOuterLoan, hwf₀.2.2.1, hwf₁.2.2.1],
        by simp [Val.hasNoLoanShr, hwf₀.2.2.2, hwf₁.2.2.2]⟩
    isplitl [Hsl₀ Hsl₁]
    · rw [(PL.Iris.pointsToSlice_append _ (.own 1) vs₀ vs₁).to_eq, hlen₀, hwf₀.1.sizeof_eq]
      iframe Hsl₀ Hsl₁
    · iexists v₀, v₁, vs₀, vs₁
      iframe Ho₀ Ho₁
      ipureintro; exact ⟨rfl, rfl⟩

private def semTySum (τ₀ τ₁ : Ty) (I₀ I₁ : SemTyInterp hlc GF) : SemTyInterp hlc GF where
  own γt v vs :=
    iprop((∃ v₀ τ₁_llbc vs₀ pad,
        ⌜v = .left v₀ τ₁_llbc ∧ τ₁_llbc.sizeof = τ₁.sizeof ∧
          vs = .false :: (vs₀ ++ pad) ∧ pad.length = τ₁.sizeof - v₀.sizeof⌝ ∗
        I₀.own γt v₀ vs₀) ∨
      (∃ v₁ τ₀_llbc vs₁ pad,
        ⌜v = .right v₁ τ₀_llbc ∧ τ₀_llbc.sizeof = τ₀.sizeof ∧
          vs = .true :: (vs₁ ++ pad) ∧ pad.length = τ₀.sizeof - v₁.sizeof⌝ ∗
        I₁.own γt v₁ vs₁))
  shr γt q a u :=
    iprop((∃ u₀ τ₁_llbc,
        ⌜u = .left u₀ τ₁_llbc ∧ τ₁_llbc.sizeof = τ₁.sizeof⌝ ∗
        (a ↦cell{.own q} .false) ∗ I₀.shr γt q (a.shift 1) u₀ ∗
        (∃ pad, ⌜pad.length = τ₁.sizeof - u₀.sizeof⌝ ∗ (a.shift (1 + u₀.sizeof) ↦slice{.own q} pad))) ∨
      (∃ u₁ τ₀_llbc,
        ⌜u = .right u₁ τ₀_llbc ∧ τ₀_llbc.sizeof = τ₀.sizeof⌝ ∗
        (a ↦cell{.own q} .true) ∗ I₁.shr γt q (a.shift 1) u₁ ∗
        (∃ pad, ⌜pad.length = τ₀.sizeof - u₁.sizeof⌝ ∗ (a.shift (1 + u₁.sizeof) ↦slice{.own q} pad))))
  timeless_own γt v vs := by
    haveI := I₀.timeless_own γt
    haveI := I₁.timeless_own γt
    infer_instance
  fractional_shr γt a u := by
    haveI := fun u₀ => I₀.fractional_shr γt (a.shift 1) u₀
    haveI := fun u₁ => I₁.fractional_shr γt (a.shift 1) u₁
    haveI := fun (k : Nat) (n : Nat) => fractional_sized_slice (GF := GF) (a.shift k) n
    refine ⟨fun p q => ⟨?_, ?_⟩⟩
    · iintro (⟨%u₀, %τ₁_l, ⟨%heq, %hsz⟩, Htag, Hs₀, Hpad⟩ |
              ⟨%u₁, %τ₀_l, ⟨%heq, %hsz⟩, Htag, Hs₁, Hpad⟩)
      · subst heq
        icases (Fractional.fractional (PROP := IProp GF) (Φ := fun q => a ↦cell{.own q} .false) p q).mp $$ Htag with ⟨Ht₁, Ht₂⟩
        icases (I₀.fractional_shr γt (a.shift 1) u₀).fractional p q |>.mp $$ Hs₀ with ⟨Hs₀₁, Hs₀₂⟩
        icases (fractional_sized_slice (GF := GF) (a.shift (1 + u₀.sizeof)) (τ₁.sizeof - u₀.sizeof)).fractional p q |>.mp
          $$ Hpad with ⟨Hp₁, Hp₂⟩
        isplitl [Ht₁ Hs₀₁ Hp₁]
        · ileft; iexists u₀, τ₁_l; iframe Ht₁ Hs₀₁ Hp₁; ipureintro; exact ⟨rfl, hsz⟩
        · ileft; iexists u₀, τ₁_l; iframe Ht₂ Hs₀₂ Hp₂; ipureintro; exact ⟨rfl, hsz⟩
      · subst heq
        icases (Fractional.fractional (PROP := IProp GF) (Φ := fun q => a ↦cell{.own q} .true) p q).mp $$ Htag with ⟨Ht₁, Ht₂⟩
        icases (I₁.fractional_shr γt (a.shift 1) u₁).fractional p q |>.mp $$ Hs₁ with ⟨Hs₁₁, Hs₁₂⟩
        icases (fractional_sized_slice (GF := GF) (a.shift (1 + u₁.sizeof)) (τ₀.sizeof - u₁.sizeof)).fractional p q |>.mp
          $$ Hpad with ⟨Hp₁, Hp₂⟩
        isplitl [Ht₁ Hs₁₁ Hp₁]
        · iright; iexists u₁, τ₀_l; iframe Ht₁ Hs₁₁ Hp₁; ipureintro; exact ⟨rfl, hsz⟩
        · iright; iexists u₁, τ₀_l; iframe Ht₂ Hs₁₂ Hp₂; ipureintro; exact ⟨rfl, hsz⟩
    · iintro ⟨(⟨%u₀, %τ₁_l, ⟨%heq₁, %hsz⟩, Ht₁, Hs₀₁, Hp₁⟩ |
               ⟨%u₁, %τ₀_l, ⟨%heq₁, %hsz⟩, Ht₁, Hs₁₁, Hp₁⟩),
              (⟨%u₀', %τ₁_l', ⟨%heq₂, -⟩, Ht₂, Hs₀₂, Hp₂⟩ |
               ⟨%u₁', %τ₀_l', ⟨%heq₂, -⟩, Ht₂, Hs₁₂, Hp₂⟩)⟩
      · subst heq₁; injection heq₂ with h0 h1; subst h0 h1
        ileft; iexists u₀, τ₁_l
        isplit; · ipureintro; exact ⟨rfl, hsz⟩
        isplitl [Ht₁ Ht₂]
        · iapply (Fractional.fractional (PROP := IProp GF) (Φ := fun q => a ↦cell{.own q} .false) p q).mpr; iframe Ht₁ Ht₂
        isplitl [Hs₀₁ Hs₀₂]
        · iapply (I₀.fractional_shr γt (a.shift 1) u₀).fractional p q |>.mpr; iframe Hs₀₁ Hs₀₂
        · iapply (fractional_sized_slice (GF := GF) (a.shift (1 + u₀.sizeof)) (τ₁.sizeof - u₀.sizeof)).fractional p q |>.mpr
          iframe Hp₁ Hp₂
      · subst heq₁; cases heq₂
      · subst heq₁; cases heq₂
      · subst heq₁; injection heq₂ with h0 h1; subst h0 h1
        iright; iexists u₁, τ₀_l
        isplit; · ipureintro; exact ⟨rfl, hsz⟩
        isplitl [Ht₁ Ht₂]
        · iapply (Fractional.fractional (PROP := IProp GF) (Φ := fun q => a ↦cell{.own q} .true) p q).mpr; iframe Ht₁ Ht₂
        isplitl [Hs₁₁ Hs₁₂]
        · iapply (I₁.fractional_shr γt (a.shift 1) u₁).fractional p q |>.mpr; iframe Hs₁₁ Hs₁₂
        · iapply (fractional_sized_slice (GF := GF) (a.shift (1 + u₁.sizeof)) (τ₀.sizeof - u₁.sizeof)).fractional p q |>.mpr
          iframe Hp₁ Hp₂
  own_wf γt v vs := by
    iintro (⟨%v₀, %τ₁_l, %vs₀, %pad, ⟨%heq₁, %hsz, %heq₂, %hpad⟩, H₀⟩ |
            ⟨%v₁, %τ₀_l, %vs₁, %pad, ⟨%heq₁, %hsz, %heq₂, %hpad⟩, H₁⟩)
    · subst heq₁ heq₂
      icases I₀.own_wf γt v₀ vs₀ $$ H₀ with ⟨%hlen₀, %hllbc₀, %hloan₀, %hnoShr₀⟩
      ipureintro
      refine ⟨?_, by simp [Val.isLLBC, hllbc₀], by simp [Val.hasOuterLoan, hloan₀],
        by simp [Val.hasNoLoanShr, hnoShr₀]⟩
      simp only [List.length_cons, List.length_append, hlen₀, hpad, Val.sizeof, hsz]; omega
    · subst heq₁ heq₂
      icases I₁.own_wf γt v₁ vs₁ $$ H₁ with ⟨%hlen₁, %hllbc₁, %hloan₁, %hnoShr₁⟩
      ipureintro
      refine ⟨?_, by simp [Val.isLLBC, hllbc₁], by simp [Val.hasOuterLoan, hloan₁],
        by simp [Val.hasNoLoanShr, hnoShr₁]⟩
      simp only [List.length_cons, List.length_append, hlen₁, hpad, Val.sizeof, hsz]; omega
  share := by
    intro E γt a v vs
    iintro ⟨Hsl, (⟨%v₀, %τ₁_l, %vs₀, %pad, ⟨%heq₁, %hsz, %heq₂, %hpad⟩, H₀⟩ |
                 ⟨%v₁, %τ₀_l, %vs₁, %pad, ⟨%heq₁, %hsz, %heq₂, %hpad⟩, H₁⟩)⟩
    · subst heq₁ heq₂
      icases I₀.own_wf_keep _ v₀ vs₀ $$ H₀ with ⟨H₀, %hlen₀, -⟩
      icases (BIBase.BiEntails.of_eq (PL.Iris.pointsToSlice_cons _ (.own 1) .false (vs₀ ++ pad))).mp $$ Hsl
        with ⟨Htag, Hrest⟩
      icases (PL.Iris.pointsToSlice_append (a.shift 1) (.own 1) vs₀ pad).mp $$ Hrest with ⟨Hsl₀, Hpad⟩
      imod I₀.share $$ [Hsl₀ H₀] with ⟨%u₀, %hrel₀, Hs₀⟩
      · iframe Hsl₀ H₀
      imodintro
      iexists (.left u₀ τ₁_l)
      isplit; · ipureintro; exact .left hrel₀
      ileft
      iexists u₀, τ₁_l
      rw [hrel₀.sizeof_eq]
      iframe Htag Hs₀
      isplit; · ipureintro; exact ⟨rfl, hsz⟩
      iexists pad
      isplit; · ipureintro; exact hpad
      · rw [← hlen₀, ← PL.Addr.shift_shift]; iexact Hpad
    · subst heq₁ heq₂
      icases I₁.own_wf_keep _ v₁ vs₁ $$ H₁ with ⟨H₁, %hlen₁, -⟩
      icases (BIBase.BiEntails.of_eq (PL.Iris.pointsToSlice_cons _ (.own 1) .true (vs₁ ++ pad))).mp $$ Hsl
        with ⟨Htag, Hrest⟩
      icases (PL.Iris.pointsToSlice_append (a.shift 1) (.own 1) vs₁ pad).mp $$ Hrest with ⟨Hsl₁, Hpad⟩
      imod I₁.share $$ [Hsl₁ H₁] with ⟨%u₁, %hrel₁, Hs₁⟩
      · iframe Hsl₁ H₁
      imodintro
      iexists (.right u₁ τ₀_l)
      isplit; · ipureintro; exact .right hrel₁
      iright
      iexists u₁, τ₀_l
      rw [hrel₁.sizeof_eq]
      iframe Htag Hs₁
      isplit; · ipureintro; exact ⟨rfl, hsz⟩
      iexists pad
      isplit; · ipureintro; exact hpad
      · rw [← hlen₁, ← PL.Addr.shift_shift]; iexact Hpad
  unshare hsub := by
    iintro (⟨%u₀, %τ₁_l, ⟨%heq, %hsz⟩, Htag, Hs₀, %pad, %hpad, Hpad⟩ |
            ⟨%u₁, %τ₀_l, ⟨%heq, %hsz⟩, Htag, Hs₁, %pad, %hpad, Hpad⟩)
    · subst heq
      imod I₀.unshare hsub $$ Hs₀ with ⟨%v₀, %vs₀, %hwf₀, Hsl₀, Ho₀⟩
      icases I₀.own_wf_keep _ v₀ vs₀ $$ Ho₀ with ⟨Ho₀, %hlen₀, -⟩
      imodintro
      iexists (.left v₀ τ₁_l), (.false :: (vs₀ ++ pad))
      isplit
      · ipureintro
        refine ⟨.left hwf₀.1, by simp [Val.isLLBC, hwf₀.2.1],
          by simp [Val.hasOuterLoan, hwf₀.2.2.1], by simp [Val.hasNoLoanShr, hwf₀.2.2.2]⟩
      isplitl [Htag Hsl₀ Hpad]
      · rw [PL.Iris.pointsToSlice_cons, (PL.Iris.pointsToSlice_append _ (.own 1) vs₀ pad).to_eq,
          hlen₀, hwf₀.1.sizeof_eq, PL.Addr.shift_shift]
        iframe Htag Hsl₀ Hpad
      · ileft
        iexists v₀, τ₁_l, vs₀, pad
        iframe Ho₀
        ipureintro; exact ⟨rfl, hsz, rfl, by rw [← hwf₀.1.sizeof_eq]; exact hpad⟩
    · subst heq
      imod I₁.unshare hsub $$ Hs₁ with ⟨%v₁, %vs₁, %hwf₁, Hsl₁, Ho₁⟩
      icases I₁.own_wf_keep _ v₁ vs₁ $$ Ho₁ with ⟨Ho₁, %hlen₁, -⟩
      imodintro
      iexists (.right v₁ τ₀_l), (.true :: (vs₁ ++ pad))
      isplit
      · ipureintro
        refine ⟨.right hwf₁.1, by simp [Val.isLLBC, hwf₁.2.1],
          by simp [Val.hasOuterLoan, hwf₁.2.2.1], by simp [Val.hasNoLoanShr, hwf₁.2.2.2]⟩
      isplitl [Htag Hsl₁ Hpad]
      · rw [PL.Iris.pointsToSlice_cons, (PL.Iris.pointsToSlice_append _ (.own 1) vs₁ pad).to_eq,
          hlen₁, hwf₁.1.sizeof_eq, PL.Addr.shift_shift]
        iframe Htag Hsl₁ Hpad
      · iright
        iexists v₁, τ₀_l, vs₁, pad
        iframe Ho₁
        ipureintro; exact ⟨rfl, hsz, rfl, by rw [← hwf₁.1.sizeof_eq]; exact hpad⟩

private def semTyUnsafeCell (τ : Ty) : SemTyInterp hlc GF where
  own _ v vs :=
    iprop(∃ (cid : CellId), ⌜v = .unsafeCell τ cid vs ∧ vs.length = τ.sizeof⌝ ∗
      pcellAuth cid (some vs) ∗ (∃ q_idle, pcellPark cid 1 q_idle))
  shr _ q a u :=
    iprop(∃ (cid : CellId) (γ_sh : GName), ⌜u = .unsafeCellShr τ cid γ_sh⌝ ∗
      CancelableInvariant.cinv (pcellN .@ cid) γ_sh (P_pcell a τ cid γ_sh) ∗
      CancelableInvariant.own γ_sh q)
  timeless_own _ _ _ := inferInstance
  fractional_shr _ a u := by
    refine ⟨fun p q => ⟨?_, ?_⟩⟩
    · iintro ⟨%cid, %γ_sh, %heq, #Hcinv, Hown⟩
      subst heq
      icases (Fractional.fractional (Φ := fun q => CancelableInvariant.own (GF := GF) γ_sh q) p q).mp
        $$ Hown with ⟨H₁, H₂⟩
      isplitl [H₁] <;> (iexists cid, γ_sh; iframe Hcinv; iframe; ipureintro; rfl)
    · iintro ⟨⟨%cid₁, %γ₁, %heq₁, #Hcinv₁, H₁⟩, ⟨%cid₂, %γ₂, %heq₂, _, H₂⟩⟩
      subst heq₁
      injection heq₂ with _ hcid hγ; subst hcid hγ
      iexists cid₁, γ₁
      iframe Hcinv₁
      isplit; · ipureintro; rfl
      iapply (Fractional.fractional (Φ := fun q => CancelableInvariant.own (GF := GF) γ₁ q) p q).mpr
      iframe H₁ H₂
  own_wf _ _ _ := by
    iintro ⟨%cid, ⟨%heq, %hlen⟩, -⟩
    subst heq
    ipureintro
    exact ⟨hlen, rfl, rfl, rfl⟩
  share := by
    intro E γt a v vs
    iintro ⟨Hsl, %cid, ⟨%heq, %hlen⟩, Hauth, Hpark⟩
    subst heq
    imod pcell_share $$ Hsl [] Hauth Hpark with ⟨%γ_sh, #Hcinv, Hown⟩
    · ipureintro; exact hlen
    imodintro
    iexists (.unsafeCellShr τ cid γ_sh)
    isplit; · ipureintro; exact .unsafeCell hlen
    iexists cid, γ_sh
    iframe Hcinv Hown
    ipureintro; rfl
  unshare hsub := by
    iintro ⟨%cid, %γ_sh, %heq, #Hcinv, Hown1⟩
    subst heq
    imod pcell_unshare hsub $$ Hcinv Hown1 with ⟨%vs', %hlen', Hsl, Hauth, Hpark⟩
    imodintro
    iexists (.unsafeCell τ cid vs'), vs'
    isplit; · ipureintro; exact ⟨.unsafeCell hlen', rfl, rfl, rfl⟩
    iframe Hsl
    iexists cid
    iframe Hauth Hpark
    ipureintro; exact ⟨rfl, hlen'⟩

private def semTyAdt (s : AdtSpec) (entry : SemAdtEntry hlc GF s) : SemTyInterp hlc GF where
  own γt v vs :=
    iprop(∃ (mv ownAux : ModelVal),
      ⌜v = .adt s mv ownAux vs ∧ ModelValHasTy mv s.model ∧ vs.length = s.sizeof⌝ ∗
      entry.adtOwn γt mv ownAux vs)
  shr γt q a u :=
    iprop(∃ (mv shrAux : ModelVal),
      ⌜u = .adtShr s mv shrAux ∧ ModelValHasTy mv s.model⌝ ∗
      entry.adtShr γt q a mv shrAux)
  timeless_own γt v vs := by
    haveI := fun mv aux => entry.timeless_own γt mv aux vs
    infer_instance
  fractional_shr γt a u := by
    haveI := fun mv aux => entry.fractional_shr γt a mv aux
    refine ⟨fun p q => ⟨?_, ?_⟩⟩
    · iintro ⟨%mv, %aux, ⟨%heq, %hmv⟩, Hs⟩
      subst heq
      icases (entry.fractional_shr γt a mv aux).fractional p q |>.mp $$ Hs with ⟨H₁, H₂⟩
      isplitl [H₁] <;> (iexists mv, aux; iframe; ipureintro; exact ⟨rfl, hmv⟩)
    · iintro ⟨⟨%mv₁, %aux₁, ⟨%heq₁, %hmv₁⟩, H₁⟩, ⟨%mv₂, %aux₂, ⟨%heq₂, -⟩, H₂⟩⟩
      subst heq₁
      injection heq₂ with _ hmv_eq haux_eq; subst hmv_eq haux_eq
      iexists mv₁, aux₁
      isplit; · ipureintro; exact ⟨rfl, hmv₁⟩
      iapply (entry.fractional_shr γt a mv₁ aux₁).fractional p q |>.mpr
      iframe H₁ H₂
  own_wf _ _ _ := by
    iintro ⟨%mv, %aux, ⟨%heq, _, %hlen⟩, -⟩
    subst heq
    ipureintro
    exact ⟨hlen, rfl, rfl, rfl⟩
  share := by
    intro E γt a v vs
    iintro ⟨Hsl, %mv, %ownAux, ⟨%heq, %hmv, %hlen⟩, Hown⟩
    subst heq
    imod entry.share hlen $$ [Hsl Hown] with ⟨%shrAux, Hshr⟩
    · iframe Hsl Hown
    imodintro
    iexists (.adtShr s mv shrAux)
    isplit; · ipureintro; exact .adt hlen
    iexists mv, shrAux
    iframe Hshr
    ipureintro; exact ⟨rfl, hmv⟩
  unshare hsub := by
    iintro ⟨%mv, %shrAux, ⟨%heq, %hmv⟩, Hshr⟩
    subst heq
    imod entry.unshare hsub $$ Hshr with ⟨%ownAux', %vs', %hlen', Hsl, Hown⟩
    imodintro
    iexists (.adt s mv ownAux' vs'), vs'
    isplit; · ipureintro; exact ⟨.adt hlen', rfl, rfl, rfl⟩
    iframe Hsl
    iexists mv, ownAux'
    iframe Hown
    ipureintro; exact ⟨rfl, hmv, hlen'⟩

mutual
/-- Evaluate a `TyList` to `List (Ty × SemTyInterp hlc GF)` under `adtEnv`. -/
def evalTyListSem (adtEnv : SemAdtEnv hlc GF) : TyList → List (Ty × SemTyInterp hlc GF)
  | .nil => []
  | .cons τ τs => (τ, evalTySem adtEnv τ) :: evalTyListSem adtEnv τs

/-- Evaluate an `AdtSpec` to its `SemAdtEntry` under `adtEnv`. -/
def evalAdtSpecSem (adtEnv : SemAdtEnv hlc GF) : (s : AdtSpec) → SemAdtEntry hlc GF s
  | .mk name args szm1 model flags rs bms =>
    adtEnv (.mk name args szm1 model flags rs bms) (evalTyListSem adtEnv args)

/-- Evaluate an `LLBC.Ty` to a `SemTyInterp` under `adtEnv` by mutual structural recursion. -/
def evalTySem (adtEnv : SemAdtEnv hlc GF) : Ty → SemTyInterp hlc GF
  | .bool => semTyBool
  | .int => semTyInt
  | .unit => semTyUnit
  | .pair τ₀ τ₁ => semTyPair (evalTySem adtEnv τ₀) (evalTySem adtEnv τ₁)
  | .sum τ₀ τ₁ => semTySum τ₀ τ₁ (evalTySem adtEnv τ₀) (evalTySem adtEnv τ₁)
  | .ref _ _ | .refMut _ _ => semTyEmpty
  | .rawPtr _ => semTyRawPtr
  | .unsafeCell τ => semTyUnsafeCell τ
  | .adt s => semTyAdt s (evalAdtSpecSem adtEnv s)
end

@[simp]
theorem evalAdtSpecSem_eq (adtEnv : SemAdtEnv hlc GF) (s : AdtSpec) :
    evalAdtSpecSem adtEnv s = adtEnv s (evalTyListSem adtEnv s.typeArgs) := by
  cases s; rfl

theorem evalTyListSem_map_fst (adtEnv : SemAdtEnv hlc GF) (τs : TyList) :
    (evalTyListSem adtEnv τs).map Prod.fst = τs.toList := by
  match τs with
  | .nil => rfl
  | .cons τ τs => simp [evalTyListSem, TyList.toList, evalTyListSem_map_fst adtEnv τs]

end EvalTySem

/-- Full initialized ghost state for `LLBC.Iris`, extending `LLBCBaseGS` with
    the open semantic ADT environment `adtEnv` and its well-formedness proof `adtEnv_wf`. -/
class LLBCGS (hlc : outParam HasLC) (GF : BundledGFunctors)
    extends LLBCBaseGS hlc GF where
  adtEnv : SemAdtEnv hlc GF
  adtEnv_wf : WellFormedSemAdtEnv adtEnv

set_option warn.classDefReducibility false in
/-- Build an `LLBCGS` from a base `LLBCBaseGS` and an open `adtEnv` with `adtEnv_wf`. -/
def LLBCGS.ofBase {hlc : HasLC} {GF : BundledGFunctors} [base : LLBCBaseGS hlc GF]
    (adtEnv : SemAdtEnv hlc GF) (adtEnv_wf : WellFormedSemAdtEnv adtEnv) :
    LLBCGS hlc GF where
  toLLBCBaseGS := base
  adtEnv := adtEnv
  adtEnv_wf := adtEnv_wf

/-! ## Section 7: Value Cell Ownership, `UnsafeCellPerm`, `Share`/`Unshare`, & `Send`/`Sync` -/

section Ownership

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBCGS hlc GF]

local instance instInvGS_ownership [inst : PL.Iris.PLGS hlc GF] : InvGS_gen hlc GF := inst.invGS

/-- Separating-conjunction physical cell ownership of an `LLBC.Val` at `a : PL.Addr`
    (completely `addrof`-free, parameterized by `γt : ThreadId`). -/
def ownValCells (γt : ThreadId) (a : PL.Addr) : LLBC.Val → IProp GF
  | .lit l => iprop(a ↦cell .lit (PL.compileLit l))
  | .bot τ => iprop(∃ vs, ⌜vs.length = τ.sizeof⌝ ∗ (a ↦slice vs))
  | .pair v₀ v₁ => iprop(ownValCells γt a v₀ ∗ ownValCells γt (a.shift v₀.sizeof) v₁)
  | .left v τ₁ =>
    iprop((a ↦cell .false) ∗ ownValCells γt (a.shift 1) v ∗
      (∃ pad, ⌜pad.length = τ₁.sizeof - v.sizeof⌝ ∗ (a.shift (1 + v.sizeof) ↦slice pad)))
  | .right v τ₀ =>
    iprop((a ↦cell .true) ∗ ownValCells γt (a.shift 1) v ∗
      (∃ pad, ⌜pad.length = τ₀.sizeof - v.sizeof⌝ ∗ (a.shift (1 + v.sizeof) ↦slice pad)))
  | .loanMut ℓ _ => iprop(ℓ ↦addr a)
  | .loanShr ℓ _ => iprop(ℓ ↦addr a)
  | .borrowMut ℓ v => iprop(∃ a', (ℓ ↦addr a') ∗ (a ↦cell .ptr a') ∗ ownValCells γt a' v)
  | .borrowShr ℓ => iprop(∃ a', (ℓ ↦addr a') ∗ (a ↦cell .ptr a'))
  | .borrowRes ℓ => iprop(∃ a', (ℓ ↦addr a') ∗ (a ↦cell .ptr a'))
  | .rawPtr bi off => iprop(a ↦cell .ptr ⟨bi, off⟩)
  | .unsafeCell τ cid vs =>
    iprop(⌜vs.length = τ.sizeof⌝ ∗ (a ↦slice vs) ∗ pcellAuth cid (some vs) ∗ (∃ q_idle, pcellPark cid 1 q_idle))
  | .adt s mv aux vs =>
    iprop(⌜vs.length = s.sizeof⌝ ∗ (a ↦slice vs) ∗
      (evalAdtSpecSem (LLBCGS.adtEnv (hlc := hlc) (GF := GF)) s).adtOwn γt mv aux vs)
  | .loc _ _ | .ptr _ | .unsafeCellShr _ _ _ | .adtShr _ _ _ => iprop(False)

/-- Address-free ghost/heap ownership of an `LLBC.Val` without direct stack address (`a = none`). -/
def ownValCellsNoAddr (γt : ThreadId) : LLBC.Val → IProp GF
  | .lit _ | .bot _ | .borrowShr _ | .borrowRes _ | .rawPtr _ _ => iprop(True)
  | .unsafeCell τ cid vs =>
    iprop(⌜vs.length = τ.sizeof⌝ ∗ pcellAuth cid (some vs) ∗ (∃ q_idle, pcellPark cid 1 q_idle))
  | .adt s mv aux vs =>
    iprop(⌜vs.length = s.sizeof⌝ ∗
      (evalAdtSpecSem (LLBCGS.adtEnv (hlc := hlc) (GF := GF)) s).adtOwn γt mv aux vs)
  | .pair v₀ v₁ => iprop(ownValCellsNoAddr γt v₀ ∗ ownValCellsNoAddr γt v₁)
  | .left v _ | .right v _ => ownValCellsNoAddr γt v
  | .borrowMut ℓ v => iprop(∃ a', (ℓ ↦addr a') ∗ ownValCells γt a' v)
  | .loanMut _ _ | .loanShr _ _ | .loc _ _ | .ptr _
  | .unsafeCellShr _ _ _ | .adtShr _ _ _ => iprop(False)

/-- Optional-address physical cell ownership (`some a` uses `ownValCells`, `none` uses `ownValCellsNoAddr`). -/
def ownValCellsOpt (γt : ThreadId) : Option PL.Addr → LLBC.Val → IProp GF
  | some a, v => ownValCells γt a v
  | none, v => ownValCellsNoAddr γt v

@[simp] theorem ownValCellsOpt_some (γt : ThreadId) (a : PL.Addr) (v : LLBC.Val) :
    ownValCellsOpt (GF := GF) γt (some a) v = ownValCells γt a v := rfl

@[simp] theorem ownValCellsOpt_none (γt : ThreadId) (v : LLBC.Val) :
    ownValCellsOpt (GF := GF) γt none v = ownValCellsNoAddr γt v := rfl

/-- RustBelt address-free value ownership predicate `ownVal γt v vs`. -/
def ownVal (γt : ThreadId) (v : LLBC.Val) (vs : PL.PLVal) : IProp GF :=
  iprop(HasValConcretizes v vs ∗ ownValCellsNoAddr γt v)

instance instTimelessOwnValCells (γt : ThreadId) :
    (v : LLBC.Val) → (a : PL.Addr) → BI.Timeless (PROP := IProp GF) (ownValCells γt a v)
  | .lit _, _ | .bot _, _ | .loanMut _ _, _ | .loanShr _ _, _
  | .borrowShr _, _ | .borrowRes _, _ | .rawPtr _ _, _
  | .unsafeCell _ _ _, _ | .loc _ _, _ | .ptr _, _
  | .unsafeCellShr _ _ _, _ | .adtShr _ _ _, _ => by
    unfold ownValCells; infer_instance
  | .adt s mv aux vs, _ => by
    dsimp only [ownValCells]
    haveI := (evalAdtSpecSem (LLBCGS.adtEnv (hlc := hlc) (GF := GF)) s).timeless_own γt mv aux vs
    infer_instance
  | .pair v₀ v₁, a => by
    dsimp only [ownValCells]
    haveI := instTimelessOwnValCells γt v₀ a
    haveI := instTimelessOwnValCells γt v₁ (a.shift v₀.sizeof)
    infer_instance
  | .left v _, a => by
    dsimp only [ownValCells]
    haveI := instTimelessOwnValCells γt v (a.shift 1)
    infer_instance
  | .right v _, a => by
    dsimp only [ownValCells]
    haveI := instTimelessOwnValCells γt v (a.shift 1)
    infer_instance
  | .borrowMut _ v, _ => by
    dsimp only [ownValCells]
    haveI : ∀ a' : PL.Addr, BI.Timeless (PROP := IProp GF) (ownValCells γt a' v) :=
      fun a' => instTimelessOwnValCells γt v a'
    infer_instance

instance instTimelessOwnValCellsNoAddr (γt : ThreadId) :
    (v : LLBC.Val) → BI.Timeless (PROP := IProp GF) (ownValCellsNoAddr γt v)
  | .lit _ | .bot _ | .borrowShr _ | .borrowRes _ | .rawPtr _ _
  | .unsafeCell _ _ _ | .loanMut _ _ | .loanShr _ _ | .loc _ _ | .ptr _
  | .unsafeCellShr _ _ _ | .adtShr _ _ _ => by
    unfold ownValCellsNoAddr; infer_instance
  | .adt s mv aux vs => by
    dsimp only [ownValCellsNoAddr]
    haveI := (evalAdtSpecSem (LLBCGS.adtEnv (hlc := hlc) (GF := GF)) s).timeless_own γt mv aux vs
    infer_instance
  | .pair v₀ v₁ => by
    dsimp only [ownValCellsNoAddr]
    haveI := instTimelessOwnValCellsNoAddr γt v₀
    haveI := instTimelessOwnValCellsNoAddr γt v₁
    infer_instance
  | .left v _ | .right v _ => instTimelessOwnValCellsNoAddr γt v
  | .borrowMut _ v => by
    dsimp only [ownValCellsNoAddr]
    haveI : ∀ a' : PL.Addr, BI.Timeless (PROP := IProp GF) (ownValCells γt a' v) :=
      fun a' => instTimelessOwnValCells γt v a'
    infer_instance

instance instTimelessOwnValCellsOpt (γt : ThreadId) (a? : Option PL.Addr) (v : LLBC.Val) :
    BI.Timeless (PROP := IProp GF) (ownValCellsOpt γt a? v) := by
  cases a? <;> dsimp only [ownValCellsOpt] <;> infer_instance

instance instTimelessOwnVal (γt : ThreadId) (v : LLBC.Val) (vs : PL.PLVal) :
    BI.Timeless (PROP := IProp GF) (ownVal γt v vs) := by
  unfold ownVal; infer_instance

/-- Split `ownValCells γt a v` (when `v.hasOuterLoan = false`) into flat physical cells
    `HasValConcretizes v vs ∗ (a ↦slice vs)` and address-free `ownValCellsNoAddr γt v`. -/
theorem valCells_split_concretizes {γt : ThreadId} {a : PL.Addr} {v : LLBC.Val}
    (hloan : v.hasOuterLoan = Bool.false) :
    ownValCells γt a v ⊢@{IProp GF}
      (∃ vs, HasValConcretizes v vs ∗ (a ↦slice vs)) ∗ ownValCellsNoAddr γt v := by
  induction v generalizing a with
  | lit l =>
    dsimp only [ownValCells, ownValCellsNoAddr, HasValConcretizes]
    iintro Hc
    isplitl [Hc]
    · iexists [.lit (PL.compileLit l)]
      rw [(PL.Iris.pointsToSlice_singleton a (.own 1) (.lit (PL.compileLit l))).to_eq]
      iframe Hc; ipureintro; rfl
    · itrivial
  | bot τ =>
    dsimp only [ownValCells, ownValCellsNoAddr, HasValConcretizes]
    iintro ⟨%vs, %hlen, Hsl⟩
    isplitl [Hsl]
    · iexists vs; iframe Hsl; ipureintro; exact hlen
    · itrivial
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.hasOuterLoan, Bool.or_eq_false_iff] at hloan
    dsimp only [ownValCells, ownValCellsNoAddr, HasValConcretizes]
    iintro ⟨H₀, H₁⟩
    icases ih₀ hloan.1 $$ H₀ with ⟨⟨%vs₀, #Hc₀, Hsl₀⟩, Hno₀⟩
    icases ih₁ hloan.2 $$ H₁ with ⟨⟨%vs₁, #Hc₁, Hsl₁⟩, Hno₁⟩
    icases HasValConcretizes.length_eq $$ Hc₀ with %hlen₀
    iframe Hno₀ Hno₁
    iexists (vs₀ ++ vs₁)
    rw [(PL.Iris.pointsToSlice_append a (.own 1) vs₀ vs₁).to_eq, hlen₀]
    iframe Hsl₀ Hsl₁
    iexists vs₀, vs₁
    iframe Hc₀ Hc₁
    ipureintro; rfl
  | left v τ₁ ih =>
    simp only [Val.hasOuterLoan] at hloan
    dsimp only [ownValCells, ownValCellsNoAddr, HasValConcretizes]
    iintro ⟨Htag, Hv, %pad, %hpad, Hpad⟩
    icases ih hloan $$ Hv with ⟨⟨%vs₀, #Hc₀, Hsl₀⟩, Hno⟩
    icases HasValConcretizes.length_eq $$ Hc₀ with %hlen₀
    iframe Hno
    iexists (.false :: (vs₀ ++ pad))
    rw [PL.Iris.pointsToSlice_cons, (PL.Iris.pointsToSlice_append (a.shift 1) (.own 1) vs₀ pad).to_eq,
      hlen₀, PL.Addr.shift_shift]
    iframe Htag Hsl₀ Hpad
    iexists vs₀, pad
    iframe Hc₀
    ipureintro; exact ⟨rfl, hpad⟩
  | right v τ₀ ih =>
    simp only [Val.hasOuterLoan] at hloan
    dsimp only [ownValCells, ownValCellsNoAddr, HasValConcretizes]
    iintro ⟨Htag, Hv, %pad, %hpad, Hpad⟩
    icases ih hloan $$ Hv with ⟨⟨%vs₀, #Hc₀, Hsl₀⟩, Hno⟩
    icases HasValConcretizes.length_eq $$ Hc₀ with %hlen₀
    iframe Hno
    iexists (.true :: (vs₀ ++ pad))
    rw [PL.Iris.pointsToSlice_cons, (PL.Iris.pointsToSlice_append (a.shift 1) (.own 1) vs₀ pad).to_eq,
      hlen₀, PL.Addr.shift_shift]
    iframe Htag Hsl₀ Hpad
    iexists vs₀, pad
    iframe Hc₀
    ipureintro; exact ⟨rfl, hpad⟩
  | borrowMut ℓ v =>
    dsimp only [ownValCells, ownValCellsNoAddr, HasValConcretizes]
    iintro ⟨%a', #Htok, Hptr, Hv⟩
    isplitl [Hptr]
    · iexists [.ptr a']
      rw [(PL.Iris.pointsToSlice_singleton a (.own 1) (.ptr a')).to_eq]
      iframe Hptr
      iexists a'; iframe Htok; ipureintro; rfl
    · iexists a'; iframe Htok Hv
  | borrowShr ℓ | borrowRes ℓ =>
    dsimp only [ownValCells, ownValCellsNoAddr, HasValConcretizes]
    iintro ⟨%a', #Htok, Hptr⟩
    isplitl [Hptr]
    · iexists [.ptr a']
      rw [(PL.Iris.pointsToSlice_singleton a (.own 1) (.ptr a')).to_eq]
      iframe Hptr
      iexists a'; iframe Htok; ipureintro; rfl
    · itrivial
  | rawPtr bi off =>
    dsimp only [ownValCells, ownValCellsNoAddr, HasValConcretizes]
    iintro Hptr
    isplitl [Hptr]
    · iexists [.ptr ⟨bi, off⟩]
      rw [(PL.Iris.pointsToSlice_singleton a (.own 1) (.ptr ⟨bi, off⟩)).to_eq]
      iframe Hptr; ipureintro; rfl
    · itrivial
  | unsafeCell τ cid vs =>
    dsimp only [ownValCells, ownValCellsNoAddr, HasValConcretizes]
    iintro ⟨%hlen, Hsl, Hauth, Hpark⟩
    isplitl [Hsl]
    · iexists vs; iframe Hsl; ipureintro; exact ⟨rfl, hlen⟩
    · iframe Hauth Hpark; ipureintro; exact hlen
  | adt s mv aux vs =>
    dsimp only [ownValCells, ownValCellsNoAddr, HasValConcretizes]
    iintro ⟨%hlen, Hsl, Hadt⟩
    isplitl [Hsl]
    · iexists vs; iframe Hsl; ipureintro; exact ⟨rfl, hlen⟩
    · iframe Hadt; ipureintro; exact hlen
  | loanMut _ _ | loanShr _ _ => simp [Val.hasOuterLoan] at hloan
  | loc _ _ | ptr _ | unsafeCellShr _ _ _ | adtShr _ _ _ =>
    dsimp only [ownValCells]; iintro Hfalse; iexfalso; iexact Hfalse

/-- Rejoin flat physical cells `(a ↦slice vs)` and `HasValConcretizes v vs ∗ ownValCellsNoAddr γt v`
    back into `ownValCells γt a v`. -/
theorem valCells_join_concretizes {γt : ThreadId} {a : PL.Addr} {v : LLBC.Val} {vs : PL.PLVal} :
    HasValConcretizes v vs ∗ (a ↦slice vs) ∗ ownValCellsNoAddr γt v ⊢@{IProp GF}
      ownValCells γt a v := by
  induction v generalizing a vs with
  | lit l =>
    dsimp only [HasValConcretizes, ownValCells, ownValCellsNoAddr]
    iintro ⟨%heq, Hsl, -⟩
    subst heq
    iapply (PL.Iris.pointsToSlice_singleton a (.own 1) (.lit (PL.compileLit l))).mp
    iexact Hsl
  | rawPtr bi off =>
    dsimp only [HasValConcretizes, ownValCells, ownValCellsNoAddr]
    iintro ⟨%heq, Hsl, -⟩
    subst heq
    iapply (PL.Iris.pointsToSlice_singleton a (.own 1) (.ptr ⟨bi, off⟩)).mp
    iexact Hsl
  | bot τ =>
    dsimp only [HasValConcretizes, ownValCells, ownValCellsNoAddr]
    iintro ⟨%hlen, Hsl, -⟩
    iexists vs; iframe Hsl; ipureintro; exact hlen
  | pair v₀ v₁ ih₀ ih₁ =>
    dsimp only [HasValConcretizes, ownValCells, ownValCellsNoAddr]
    iintro ⟨⟨%vs₀, %vs₁, %heq, #Hc₀, #Hc₁⟩, Hsl, ⟨Hno₀, Hno₁⟩⟩
    subst heq
    icases HasValConcretizes.length_eq $$ Hc₀ with %hlen₀
    icases (PL.Iris.pointsToSlice_append a (.own 1) vs₀ vs₁).mp $$ Hsl with ⟨Hsl₀, Hsl₁⟩
    rw [hlen₀]
    isplitl [Hsl₀ Hno₀]
    · iapply ih₀; iframe Hc₀ Hsl₀ Hno₀
    · iapply ih₁; iframe Hc₁ Hsl₁ Hno₁
  | left v τ₁ ih =>
    dsimp only [HasValConcretizes, ownValCells, ownValCellsNoAddr]
    iintro ⟨⟨%vs₀, %pad, ⟨%heq, %hpad⟩, #Hc₀⟩, Hsl, Hno⟩
    subst heq
    icases HasValConcretizes.length_eq $$ Hc₀ with %hlen₀
    icases (BIBase.BiEntails.of_eq (PL.Iris.pointsToSlice_cons a (.own 1) .false (vs₀ ++ pad))).mp $$ Hsl
      with ⟨Htag, Hrest⟩
    icases (PL.Iris.pointsToSlice_append (a.shift 1) (.own 1) vs₀ pad).mp $$ Hrest with ⟨Hsl₀, Hpad⟩
    iframe Htag
    isplitl [Hsl₀ Hno]
    · iapply ih; iframe Hc₀ Hsl₀ Hno
    · iexists pad
      isplit; · ipureintro; exact hpad
      · rw [← hlen₀, ← PL.Addr.shift_shift]; iexact Hpad
  | right v τ₀ ih =>
    dsimp only [HasValConcretizes, ownValCells, ownValCellsNoAddr]
    iintro ⟨⟨%vs₀, %pad, ⟨%heq, %hpad⟩, #Hc₀⟩, Hsl, Hno⟩
    subst heq
    icases HasValConcretizes.length_eq $$ Hc₀ with %hlen₀
    icases (BIBase.BiEntails.of_eq (PL.Iris.pointsToSlice_cons a (.own 1) .true (vs₀ ++ pad))).mp $$ Hsl
      with ⟨Htag, Hrest⟩
    icases (PL.Iris.pointsToSlice_append (a.shift 1) (.own 1) vs₀ pad).mp $$ Hrest with ⟨Hsl₀, Hpad⟩
    iframe Htag
    isplitl [Hsl₀ Hno]
    · iapply ih; iframe Hc₀ Hsl₀ Hno
    · iexists pad
      isplit; · ipureintro; exact hpad
      · rw [← hlen₀, ← PL.Addr.shift_shift]; iexact Hpad
  | borrowMut ℓ v =>
    dsimp only [HasValConcretizes, ownValCells, ownValCellsNoAddr]
    iintro ⟨⟨%a₁, #Htok₁, %heq⟩, Hsl, ⟨%a₂, #Htok₂, Hv⟩⟩
    subst heq
    icases loanAddrTok_agree_wand $$ Htok₁ Htok₂ with %heq'
    subst heq'
    icases (PL.Iris.pointsToSlice_singleton a (.own 1) (.ptr a₁)).mp $$ Hsl with Hptr
    iexists a₁; iframe Htok₁ Hptr Hv
  | borrowShr ℓ | borrowRes ℓ =>
    dsimp only [HasValConcretizes, ownValCells, ownValCellsNoAddr]
    iintro ⟨⟨%a₁, #Htok₁, %heq⟩, Hsl, -⟩
    subst heq
    icases (PL.Iris.pointsToSlice_singleton a (.own 1) (.ptr a₁)).mp $$ Hsl with Hptr
    iexists a₁; iframe Htok₁ Hptr
  | unsafeCell τ cid vs' =>
    dsimp only [HasValConcretizes, ownValCells, ownValCellsNoAddr]
    iintro ⟨⟨%heq, %hlen⟩, Hsl, ⟨-, Hauth, Hpark⟩⟩
    subst heq
    iframe Hsl Hauth Hpark; ipureintro; exact hlen
  | adt s mv aux vs' =>
    dsimp only [HasValConcretizes, ownValCells, ownValCellsNoAddr]
    iintro ⟨⟨%heq, %hlen⟩, Hsl, ⟨-, Hadt⟩⟩
    subst heq
    iframe Hsl Hadt; ipureintro; exact hlen
  | loanMut _ _ | loanShr _ _ | loc _ _ | ptr _ | unsafeCellShr _ _ _ | adtShr _ _ _ =>
    dsimp only [HasValConcretizes]
    iintro ⟨Hfalse, -⟩; iexfalso; iexact Hfalse

/-- Characterization of outer-loan-free `ownValCells γt a v` in terms of `ownVal γt v vs`. -/
theorem ownValCells_iff_ownVal {γt : ThreadId} {a : PL.Addr} {v : LLBC.Val}
    (hloan : v.hasOuterLoan = Bool.false) :
    ownValCells γt a v ⊣⊢@{IProp GF} ∃ vs, (a ↦slice vs) ∗ ownVal γt v vs := by
  unfold ownVal
  refine ⟨?_, ?_⟩
  · iintro Hv
    icases valCells_split_concretizes hloan $$ Hv with ⟨⟨%vs, Hc, Hsl⟩, Hno⟩
    iexists vs; iframe Hsl Hc Hno
  · iintro ⟨%vs, Hsl, Hc, Hno⟩
    iapply valCells_join_concretizes
    iframe Hc Hsl Hno

/-- **Detached mutable loan token** `ℓ ↦mut[γt] v`:
    owns the physical cells of `v` at the permanent address of `ℓ` on thread `γt`. -/
def mutLoanTok (γt : ThreadId) (ℓ : LLBC.Loan) (v : LLBC.Val) : IProp GF :=
  iprop(∃ a : PL.Addr, (ℓ ↦addr a) ∗ ownValCells γt a v)

notation:50 ℓ:50 " ↦mut[" γt "] " v:50 => mutLoanTok γt ℓ v

instance instTimelessMutLoanTok (γt : ThreadId) (ℓ : LLBC.Loan) (v : LLBC.Val) :
    BI.Timeless (PROP := IProp GF) (ℓ ↦mut[γt] v) := by
  unfold mutLoanTok; infer_instance

theorem mutLoanTok_addr_equiv {γt : ThreadId} {ℓ : LLBC.Loan} {a : PL.Addr} {v : LLBC.Val} :
    (ℓ ↦addr a) ∗ (ℓ ↦mut[γt] v) ⊣⊢@{IProp GF} (ℓ ↦addr a) ∗ ownValCells γt a v := by
  unfold mutLoanTok
  refine ⟨?_, ?_⟩
  · iintro ⟨#Htok, %a', #Htok', Hv⟩
    icases loanAddrTok_agree_wand $$ Htok Htok' with %heq
    subst heq
    iframe Htok Hv
  · iintro ⟨#Htok, Hv⟩
    isplit; · iexact Htok
    iexists a; iframe Htok Hv

theorem mutLoanTok_iff_ownVal {γt : ThreadId} {ℓ : LLBC.Loan} {v : LLBC.Val}
    (hloan : v.hasOuterLoan = Bool.false) :
    (ℓ ↦mut[γt] v) ⊣⊢@{IProp GF} ∃ a vs, (ℓ ↦addr a) ∗ (a ↦slice vs) ∗ ownVal γt v vs := by
  unfold mutLoanTok
  refine ⟨?_, ?_⟩
  · iintro ⟨%a, #Htok, Hv⟩
    icases (ownValCells_iff_ownVal hloan).mp $$ Hv with ⟨%vs, Hsl, Hown⟩
    iexists a, vs; iframe Htok Hsl Hown
  · iintro ⟨%a, %vs, #Htok, Hsl, Hown⟩
    iexists a; iframe Htok
    iapply (ownValCells_iff_ownVal hloan).mpr
    iexists vs; iframe Hsl Hown

/-- Fractional read-only physical cell ownership of an `LLBC.Val` at `a : PL.Addr`
    (independent of `addrof`; `False` on owned-only `.unsafeCell`/`.adt`). -/
def shrValCells (γt : ThreadId) (q : Qp) (a : PL.Addr) : LLBC.Val → IProp GF
  | .lit l => iprop(a ↦cell{.own q} .lit (PL.compileLit l))
  | .bot τ => iprop(∃ vs, ⌜vs.length = τ.sizeof⌝ ∗ (a ↦slice{.own q} vs))
  | .pair v₀ v₁ => iprop(shrValCells γt q a v₀ ∗ shrValCells γt q (a.shift v₀.sizeof) v₁)
  | .left v τ₁ =>
    iprop((a ↦cell{.own q} .false) ∗ shrValCells γt q (a.shift 1) v ∗
      (∃ pad, ⌜pad.length = τ₁.sizeof - v.sizeof⌝ ∗ (a.shift (1 + v.sizeof) ↦slice{.own q} pad)))
  | .right v τ₀ =>
    iprop((a ↦cell{.own q} .true) ∗ shrValCells γt q (a.shift 1) v ∗
      (∃ pad, ⌜pad.length = τ₀.sizeof - v.sizeof⌝ ∗ (a.shift (1 + v.sizeof) ↦slice{.own q} pad)))
  | .loanMut ℓ _ => iprop(ℓ ↦addr a)
  | .loanShr ℓ _ => iprop(ℓ ↦addr a)
  | .borrowMut ℓ v => iprop(∃ a', (ℓ ↦addr a') ∗ (a ↦cell{.own q} .ptr a') ∗ shrValCells γt q a' v)
  | .borrowShr ℓ => iprop(∃ a', (ℓ ↦addr a') ∗ (a ↦cell{.own q} .ptr a'))
  | .borrowRes ℓ => iprop(∃ a', (ℓ ↦addr a') ∗ (a ↦cell{.own q} .ptr a'))
  | .rawPtr bi off => iprop(a ↦cell{.own q} .ptr ⟨bi, off⟩)
  | .unsafeCellShr τ cid γ_sh =>
    letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
    iprop(CancelableInvariant.cinv (pcellN .@ cid) γ_sh (P_pcell a τ cid γ_sh) ∗
      CancelableInvariant.own γ_sh q)
  | .adtShr s mv aux =>
    (evalAdtSpecSem (LLBCGS.adtEnv (hlc := hlc) (GF := GF)) s).adtShr γt q a mv aux
  | .unsafeCell _ _ _ | .adt _ _ _ _ | .loc _ _ | .ptr _ => iprop(False)

/-- **Detached fractional shared loan token** `ℓ ↦shr[γt]{q} u`:
    owns fraction `q : Qp` of the shared physical/logical resources of `u` at `ℓ`. -/
def shrLoanTok (γt : ThreadId) (ℓ : LLBC.Loan) (q : Qp) (u : LLBC.Val) : IProp GF :=
  iprop(∃ a, (ℓ ↦addr a) ∗ shrValCells γt q a u)

notation:50 ℓ:50 " ↦shr[" γt "]{" q "} " u:50 => shrLoanTok γt ℓ q u
notation:50 ℓ:50 " ↦shr[" γt "] " u:50 => shrLoanTok γt ℓ (1 : Qp) u

instance instFractionalShrValCells (γt : ThreadId) :
    (u : LLBC.Val) → (a : PL.Addr) → Fractional (PROP := IProp GF) (fun q => shrValCells γt q a u)
  | .lit l, a =>
    inferInstanceAs (Fractional (fun q => a ↦cell{.own q} .lit (PL.compileLit l)))
  | .rawPtr bi off, a =>
    inferInstanceAs (Fractional (fun q => a ↦cell{.own q} .ptr ⟨bi, off⟩))
  | .bot τ, a =>
    fractional_sized_slice a τ.sizeof
  | .pair v₀ v₁, a => by
    dsimp only [shrValCells]
    haveI := instFractionalShrValCells γt v₀ a
    haveI := instFractionalShrValCells γt v₁ (a.shift v₀.sizeof)
    infer_instance
  | .left v τ₁, a => by
    dsimp only [shrValCells]
    haveI := instFractionalShrValCells γt v (a.shift 1)
    haveI := fractional_sized_slice (GF := GF) (a.shift (1 + v.sizeof)) (τ₁.sizeof - v.sizeof)
    infer_instance
  | .right v τ₀, a => by
    dsimp only [shrValCells]
    haveI := instFractionalShrValCells γt v (a.shift 1)
    haveI := fractional_sized_slice (GF := GF) (a.shift (1 + v.sizeof)) (τ₀.sizeof - v.sizeof)
    infer_instance
  | .loanMut ℓ _, a | .loanShr ℓ _, a => by
    dsimp only [shrValCells]; infer_instance
  | .unsafeCell _ _ _, _ | .adt _ _ _ _, _ | .loc _ _, _ | .ptr _, _ =>
    ⟨fun _ _ => ⟨by dsimp [shrValCells]; iintro H; iexfalso; iexact H,
                 by dsimp [shrValCells]; iintro ⟨H, _⟩; iexact H⟩⟩
  | .unsafeCellShr τ cid γ_sh, a => by
    letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
    dsimp only [shrValCells]
    infer_instance
  | .adtShr s mv aux, a =>
    (evalAdtSpecSem (LLBCGS.adtEnv (hlc := hlc) (GF := GF)) s).fractional_shr γt a mv aux
  | .borrowShr ℓ, a | .borrowRes ℓ, a =>
    ⟨fun p q => ⟨by
      dsimp only [shrValCells]
      iintro ⟨%a', #Htok, Hc⟩
      icases (Fractional.fractional (PROP := IProp GF) (Φ := fun q => a ↦cell{.own q} .ptr a') p q).mp $$ Hc
        with ⟨H₁, H₂⟩
      isplitl [H₁] <;> (iexists a'; iframe Htok; iframe),
     by
      dsimp only [shrValCells]
      iintro ⟨⟨%a₁, #Htok₁, H₁⟩, ⟨%a₂, #Htok₂, H₂⟩⟩
      icases loanAddrTok_agree_wand $$ Htok₁ Htok₂ with %heq
      subst heq
      iexists a₁; iframe Htok₁
      iapply (Fractional.fractional (PROP := IProp GF) (Φ := fun q => a ↦cell{.own q} .ptr a₁) p q).mpr
      iframe H₁ H₂⟩⟩
  | .borrowMut ℓ v, a =>
    haveI := fun a' => instFractionalShrValCells γt v a'
    ⟨fun p q => ⟨by
      dsimp only [shrValCells]
      iintro ⟨%a', #Htok, Hc, Hv⟩
      icases (Fractional.fractional (PROP := IProp GF) (Φ := fun q => a ↦cell{.own q} .ptr a') p q).mp $$ Hc
        with ⟨Hc₁, Hc₂⟩
      icases (Fractional.fractional (PROP := IProp GF) (Φ := fun q => shrValCells γt q a' v) p q).mp $$ Hv
        with ⟨Hv₁, Hv₂⟩
      isplitl [Hc₁ Hv₁] <;> (iexists a'; iframe Htok; iframe),
     by
      dsimp only [shrValCells]
      iintro ⟨⟨%a₁, #Htok₁, Hc₁, Hv₁⟩, ⟨%a₂, #Htok₂, Hc₂, Hv₂⟩⟩
      icases loanAddrTok_agree_wand $$ Htok₁ Htok₂ with %heq
      subst heq
      iexists a₁; iframe Htok₁
      isplitl [Hc₁ Hc₂]
      · iapply (Fractional.fractional (PROP := IProp GF) (Φ := fun q => a ↦cell{.own q} .ptr a₁) p q).mpr
        iframe Hc₁ Hc₂
      · iapply (Fractional.fractional (PROP := IProp GF) (Φ := fun q => shrValCells γt q a₁ v) p q).mpr
        iframe Hv₁ Hv₂⟩⟩

instance instAsFractionalShrValCells (γt : ThreadId) (a : PL.Addr) (u : LLBC.Val) (q : Qp) :
    AsFractional (PROP := IProp GF) (shrValCells γt q a u) ioΦ (fun q => shrValCells γt q a u) ioq q :=
  fractional_as_fractional (Φ := fun q => shrValCells γt q a u) q

instance (priority := high) instFrameShrValCells (p : Bool) (γt : ThreadId) (a : PL.Addr) (u : LLBC.Val)
    (q₁ q₂ r : Qp) [FrameFractionalQp q₁ q₂ r] :
    Frame (PROP := IProp GF) p (shrValCells γt q₁ a u) (shrValCells γt q₂ a u) (shrValCells γt r a u) :=
  frame_fractional (fun q => shrValCells γt q a u) q₁ q₂ r

instance instFractionalShrLoanTok (γt : ThreadId) (ℓ : LLBC.Loan) (u : LLBC.Val) :
    Fractional (PROP := IProp GF) (fun q => ℓ ↦shr[γt]{q} u) where
  fractional p q := ⟨by
    unfold shrLoanTok
    iintro ⟨%a, #Htok, Hv⟩
    icases (Fractional.fractional (PROP := IProp GF) (Φ := fun q => shrValCells γt q a u) p q).mp $$ Hv
      with ⟨H₁, H₂⟩
    isplitl [H₁] <;> (iexists a; iframe Htok; iframe),
   by
    unfold shrLoanTok
    iintro ⟨⟨%a₁, #Htok₁, H₁⟩, ⟨%a₂, #Htok₂, H₂⟩⟩
    icases loanAddrTok_agree_wand $$ Htok₁ Htok₂ with %heq
    subst heq
    iexists a₁; iframe Htok₁
    iapply (Fractional.fractional (PROP := IProp GF) (Φ := fun q => shrValCells γt q a₁ u) p q).mpr
    iframe H₁ H₂⟩

instance instAsFractionalShrLoanTok (γt : ThreadId) (ℓ : LLBC.Loan) (u : LLBC.Val) (q : Qp) :
    AsFractional (PROP := IProp GF) (ℓ ↦shr[γt]{q} u) ioΦ (fun q => ℓ ↦shr[γt]{q} u) ioq q :=
  fractional_as_fractional (Φ := fun q => ℓ ↦shr[γt]{q} u) q

instance (priority := high) instFrameShrLoanTok (p : Bool) (γt : ThreadId) (ℓ : LLBC.Loan) (u : LLBC.Val)
    (q₁ q₂ r : Qp) [FrameFractionalQp q₁ q₂ r] :
    Frame (PROP := IProp GF) p (ℓ ↦shr[γt]{q₁} u) (ℓ ↦shr[γt]{q₂} u) (ℓ ↦shr[γt]{r} u) :=
  frame_fractional (fun q => ℓ ↦shr[γt]{q} u) q₁ q₂ r

theorem shrLoanTok_addr_equiv {γt : ThreadId} {ℓ : LLBC.Loan} {q : Qp} {a : PL.Addr} {u : LLBC.Val} :
    (ℓ ↦addr a) ∗ (ℓ ↦shr[γt]{q} u) ⊣⊢@{IProp GF} (ℓ ↦addr a) ∗ shrValCells γt q a u := by
  unfold shrLoanTok
  refine ⟨?_, ?_⟩
  · iintro ⟨#Htok, %a', #Htok', Hv⟩
    icases loanAddrTok_agree_wand $$ Htok Htok' with %heq
    subst heq
    iframe Htok Hv
  · iintro ⟨#Htok, Hv⟩
    isplit; · iexact Htok
    iexists a; iframe Htok Hv

/-! ### Bridges Between `evalTySem` and `ownVal` / `shrValCells` -/

theorem evalTySem_own_iff_ownVal {τ : Ty} {v : LLBC.Val} {hv : DataVal}
    {γt : ThreadId} {vs : PL.PLVal} (h : OwnPlainValTyLLBC τ v hv) :
    (evalTySem (LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ).own γt v vs ⊣⊢@{IProp GF}
      ownVal γt v vs := by
  induction h generalizing vs with
  | bool b =>
    dsimp only [evalTySem, semTyBool, ownVal, HasValConcretizes, ownValCellsNoAddr]
    refine ⟨?_, ?_⟩
    · iintro ⟨%b', %heq, %rfl⟩
      injection heq with hl; injection hl with hb; subst hb
      isplit; · ipureintro; rfl
      · itrivial
    · iintro ⟨%rfl, -⟩; iexists b; ipureintro; exact ⟨rfl, rfl⟩
  | int n =>
    dsimp only [evalTySem, semTyInt, ownVal, HasValConcretizes, ownValCellsNoAddr]
    refine ⟨?_, ?_⟩
    · iintro ⟨%n', %heq, %rfl⟩
      injection heq with hl; injection hl with hn; subst hn
      isplit; · ipureintro; rfl
      · itrivial
    · iintro ⟨%heq, -⟩; subst heq; iexists n; ipureintro; exact ⟨rfl, rfl⟩
  | unit =>
    dsimp only [evalTySem, semTyUnit, ownVal, HasValConcretizes, ownValCellsNoAddr]
    refine ⟨?_, ?_⟩
    · iintro ⟨-, %heq⟩; subst heq; isplit; · ipureintro; rfl
      · itrivial
    · iintro ⟨%heq, -⟩; subst heq; ipureintro; exact ⟨rfl, rfl⟩
  | rawPtr bi off _ =>
    dsimp only [evalTySem, semTyRawPtr, ownVal, HasValConcretizes, ownValCellsNoAddr]
    refine ⟨?_, ?_⟩
    · iintro ⟨%bi', %off', %heq, %rfl⟩
      injection heq with hbi hoff; subst hbi hoff
      isplit; · ipureintro; rfl
      · itrivial
    · iintro ⟨%heq, -⟩; subst heq; iexists bi, off; ipureintro; exact ⟨rfl, rfl⟩
  | @unsafeCell τ cid vs' hlen =>
    dsimp only [evalTySem, semTyUnsafeCell, ownVal, HasValConcretizes, ownValCellsNoAddr]
    refine ⟨?_, ?_⟩
    · iintro ⟨%cid', ⟨%heq, %hlen'⟩, Hauth, Hpark⟩
      injection heq with _ hcid hvs; subst hcid hvs
      isplit; · ipureintro; exact ⟨rfl, hlen⟩
      iframe Hauth Hpark; ipureintro; exact hlen
    · iintro ⟨⟨%heq, _⟩, ⟨_, Hauth, Hpark⟩⟩
      subst heq
      iexists cid; iframe Hauth Hpark; ipureintro; exact ⟨rfl, hlen⟩
  | @adt s mv ownAux vs' hmv hlen =>
    dsimp only [evalTySem, semTyAdt, ownVal, HasValConcretizes, ownValCellsNoAddr]
    refine ⟨?_, ?_⟩
    · iintro ⟨%mv', %aux', ⟨%heq, _, _⟩, Hadt⟩
      injection heq with _ hmv_eq haux_eq hvs_eq; subst hmv_eq haux_eq hvs_eq
      isplit; · ipureintro; exact ⟨rfl, hlen⟩
      iframe Hadt; ipureintro; exact hlen
    · iintro ⟨⟨%heq, _⟩, ⟨_, Hadt⟩⟩
      subst heq
      iexists mv, ownAux; iframe Hadt; ipureintro; exact ⟨rfl, hmv, hlen⟩
  | @pair τ₀ τ₁ v₀ v₁ hv₀ hv₁ h₀ h₁ ih₀ ih₁ =>
    dsimp only [evalTySem, semTyPair, ownVal, HasValConcretizes, ownValCellsNoAddr] at ih₀ ih₁ ⊢
    refine ⟨?_, ?_⟩
    · iintro ⟨%v₀', %v₁', %vs₀, %vs₁, ⟨%heq, %rfl⟩, H₀, H₁⟩
      injection heq with hv0 hv1; subst hv0 hv1
      icases (ih₀).mp $$ H₀ with ⟨Hc₀, Hno₀⟩
      icases (ih₁).mp $$ H₁ with ⟨Hc₁, Hno₁⟩
      isplitl [Hc₀ Hc₁]
      · iexists vs₀, vs₁; iframe Hc₀ Hc₁; ipureintro; rfl
      · iframe Hno₀ Hno₁
    · iintro ⟨⟨%vs₀, %vs₁, %rfl, Hc₀, Hc₁⟩, ⟨Hno₀, Hno₁⟩⟩
      iexists v₀, v₁, vs₀, vs₁
      isplit; · ipureintro; exact ⟨rfl, rfl⟩
      isplitl [Hc₀ Hno₀]
      · iapply (ih₀).mpr; iframe Hc₀ Hno₀
      · iapply (ih₁).mpr; iframe Hc₁ Hno₁
  | @left τ₀ τ₁ v₀ τ₁_l hv₀ h₀ hsz ih =>
    dsimp only [evalTySem, semTySum, ownVal, HasValConcretizes, ownValCellsNoAddr] at ih ⊢
    refine ⟨?_, ?_⟩
    · iintro (⟨%v₀', %τ₁', %vs₀, %pad, ⟨%heq, _, %rfl, %hpad⟩, H₀⟩ |
              ⟨%v₁', %τ₀', %vs₁, %pad, ⟨%heq, -⟩, _⟩)
      · injection heq with hv0 hτ1; subst hv0 hτ1
        icases (ih).mp $$ H₀ with ⟨Hc₀, Hno⟩
        iframe Hno
        iexists vs₀, pad; iframe Hc₀; ipureintro; exact ⟨rfl, by rw [← hsz] at hpad; exact hpad⟩
      · cases heq
    · iintro ⟨⟨%vs₀, %pad, ⟨%rfl, %hpad⟩, Hc₀⟩, Hno⟩
      ileft
      iexists v₀, τ₁_l, vs₀, pad
      isplit; · ipureintro; exact ⟨rfl, hsz, rfl, by rw [hsz] at hpad; exact hpad⟩
      iapply (ih).mpr; iframe Hc₀ Hno
  | @right τ₀ τ₁ v₁ τ₀_l hv₁ h₁ hsz ih =>
    dsimp only [evalTySem, semTySum, ownVal, HasValConcretizes, ownValCellsNoAddr] at ih ⊢
    refine ⟨?_, ?_⟩
    · iintro (⟨%v₀', %τ₁', %vs₀, %pad, ⟨%heq, -⟩, _⟩ |
              ⟨%v₁', %τ₀', %vs₁, %pad, ⟨%heq, _, %rfl, %hpad⟩, H₁⟩)
      · cases heq
      · injection heq with hv1 hτ0; subst hv1 hτ0
        icases (ih).mp $$ H₁ with ⟨Hc₁, Hno⟩
        iframe Hno
        iexists vs₁, pad; iframe Hc₁; ipureintro; exact ⟨rfl, by rw [← hsz] at hpad; exact hpad⟩
    · iintro ⟨⟨%vs₁, %pad, ⟨%rfl, %hpad⟩, Hc₁⟩, Hno⟩
      iright
      iexists v₁, τ₀_l, vs₁, pad
      isplit; · ipureintro; exact ⟨rfl, hsz, rfl, by rw [hsz] at hpad; exact hpad⟩
      iapply (ih).mpr; iframe Hc₁ Hno

theorem evalTySem_shr_iff_shrValCells {τ : Ty} {u : LLBC.Val} {hv : DataVal}
    {γt : ThreadId} {q : Qp} {a : PL.Addr} (h : ShrPlainValTyLLBC τ u hv) :
    (evalTySem (LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ).shr γt q a u ⊣⊢@{IProp GF}
      shrValCells γt q a u := by
  induction h generalizing a with
  | bool b =>
    dsimp only [evalTySem, semTyBool, shrValCells]
    refine ⟨?_, ?_⟩
    · iintro ⟨%b', %heq, Hc⟩
      injection heq with hl; injection hl with hb; subst hb; iexact Hc
    · iintro Hc; iexists b; iframe Hc; ipureintro; rfl
  | int n =>
    dsimp only [evalTySem, semTyInt, shrValCells]
    refine ⟨?_, ?_⟩
    · iintro ⟨%n', %heq, Hc⟩
      injection heq with hl; injection hl with hn; subst hn; iexact Hc
    · iintro Hc; iexists n; iframe Hc; ipureintro; rfl
  | unit =>
    dsimp only [evalTySem, semTyUnit, shrValCells]
    refine ⟨?_, ?_⟩
    · iintro ⟨_, Hc⟩; iexact Hc
    · iintro Hc; iframe Hc; ipureintro; rfl
  | rawPtr bi off _ =>
    dsimp only [evalTySem, semTyRawPtr, shrValCells]
    refine ⟨?_, ?_⟩
    · iintro ⟨%bi', %off', %heq, Hc⟩
      injection heq with hbi hoff; subst hbi hoff; iexact Hc
    · iintro Hc; iexists bi, off; iframe Hc; ipureintro; rfl
  | unsafeCell τ cid γ_sh =>
    dsimp only [evalTySem, semTyUnsafeCell, shrValCells]
    refine ⟨?_, ?_⟩
    · iintro ⟨%cid', %γ', %heq, Hc, Ho⟩
      injection heq with _ hcid hγ; subst hcid hγ; iframe Hc Ho
    · iintro ⟨Hc, Ho⟩; iexists cid, γ_sh; iframe Hc Ho; ipureintro; rfl
  | @adt s mv shrAux hmv =>
    dsimp only [evalTySem, semTyAdt, shrValCells]
    refine ⟨?_, ?_⟩
    · iintro ⟨%mv', %aux', ⟨%heq, _⟩, Hadt⟩
      injection heq with _ hmv_eq haux_eq; subst hmv_eq haux_eq; iexact Hadt
    · iintro Hadt; iexists mv, shrAux; iframe Hadt; ipureintro; exact ⟨rfl, hmv⟩
  | @pair τ₀ τ₁ u₀ u₁ hv₀ hv₁ h₀ h₁ ih₀ ih₁ =>
    dsimp only [evalTySem, semTyPair, shrValCells]
    refine ⟨?_, ?_⟩
    · iintro ⟨%u₀', %u₁', %heq, H₀, H₁⟩
      injection heq with hu0 hu1; subst hu0 hu1
      isplitl [H₀]
      · iapply (ih₀).mp $$ H₀
      · iapply (ih₁).mp $$ H₁
    · iintro ⟨H₀, H₁⟩
      iexists u₀, u₁
      isplit; · ipureintro; rfl
      isplitl [H₀]
      · iapply (ih₀).mpr $$ H₀
      · iapply (ih₁).mpr $$ H₁
  | @left τ₀ τ₁ u₀ τ₁_l hv₀ h₀ hsz ih =>
    dsimp only [evalTySem, semTySum, shrValCells]
    refine ⟨?_, ?_⟩
    · iintro (⟨%u₀', %τ₁', ⟨%heq, _⟩, Htag, Hs₀, %pad, %hpad, Hpad⟩ |
              ⟨%u₁', %τ₀', ⟨%heq, _⟩, -⟩)
      · injection heq with hu0 hτ1; subst hu0 hτ1
        iframe Htag
        isplitl [Hs₀]; · iapply (ih).mp $$ Hs₀
        iexists pad; iframe Hpad; ipureintro; rw [← hsz] at hpad; exact hpad
      · cases heq
    · iintro ⟨Htag, Hs₀, %pad, %hpad, Hpad⟩
      ileft
      iexists u₀, τ₁_l
      isplit; · ipureintro; exact ⟨rfl, hsz⟩
      iframe Htag
      isplitl [Hs₀]; · iapply (ih).mpr $$ Hs₀
      iexists pad; iframe Hpad; ipureintro; rw [hsz] at hpad; exact hpad
  | @right τ₀ τ₁ u₁ τ₀_l hv₁ h₁ hsz ih =>
    dsimp only [evalTySem, semTySum, shrValCells]
    refine ⟨?_, ?_⟩
    · iintro (⟨%u₀', %τ₁', ⟨%heq, _⟩, -⟩ |
              ⟨%u₁', %τ₀', ⟨%heq, _⟩, Htag, Hs₁, %pad, %hpad, Hpad⟩)
      · cases heq
      · injection heq with hu1 hτ0; subst hu1 hτ0
        iframe Htag
        isplitl [Hs₁]; · iapply (ih).mp $$ Hs₁
        iexists pad; iframe Hpad; ipureintro; rw [← hsz] at hpad; exact hpad
    · iintro ⟨Htag, Hs₁, %pad, %hpad, Hpad⟩
      iright
      iexists u₁, τ₀_l
      isplit; · ipureintro; exact ⟨rfl, hsz⟩
      iframe Htag
      isplitl [Hs₁]; · iapply (ih).mpr $$ Hs₁
      iexists pad; iframe Hpad; ipureintro; rw [hsz] at hpad; exact hpad

/-! ### VerusBelt Address-Free Cell Permission (`UnsafeCellPermSem`, `UnsafeCellPerm`) -/

/-- Parameterized VerusBelt `UnsafeCell<T>` cell permission over any `I_T : SemTyInterp hlc GF`. -/
def UnsafeCellPermSem (I_T : SemTyInterp hlc GF) (γt : ThreadId) (cid : CellId) (v : LLBC.Val) :
    IProp GF :=
  iprop(∃ vs : PL.PLVal, pcellFrag cid (some vs) ∗ I_T.own γt v vs)

instance instTimelessUnsafeCellPermSem (I_T : SemTyInterp hlc GF)
    (γt : ThreadId) (cid : CellId) (v : LLBC.Val) :
    BI.Timeless (PROP := IProp GF) (UnsafeCellPermSem I_T γt cid v) := by
  unfold UnsafeCellPermSem
  haveI := fun vs => I_T.timeless_own γt v vs
  infer_instance

/-- Concrete VerusBelt `UnsafeCell<T>` cell permission `UnsafeCellPerm γt cid v`. -/
def UnsafeCellPerm (γt : ThreadId) (cid : CellId) (v : LLBC.Val) : IProp GF :=
  iprop(∃ vs : PL.PLVal, pcellFrag cid (some vs) ∗ ownVal γt v vs)

instance instTimelessUnsafeCellPerm (γt : ThreadId) (cid : CellId) (v : LLBC.Val) :
    BI.Timeless (PROP := IProp GF) (UnsafeCellPerm γt cid v) := by
  unfold UnsafeCellPerm; infer_instance

theorem UnsafeCellPermSem_iff_UnsafeCellPerm {τ : Ty} {cid : CellId} {v : LLBC.Val} {hv : DataVal}
    {γt : ThreadId} (h : OwnPlainValTyLLBC τ v hv) :
    UnsafeCellPermSem (evalTySem (LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ) γt cid v ⊣⊢@{IProp GF}
      UnsafeCellPerm γt cid v := by
  unfold UnsafeCellPermSem UnsafeCellPerm
  refine ⟨?_, ?_⟩
  · iintro ⟨%vs, Hfrag, Hown⟩
    iexists vs; iframe Hfrag
    iapply (evalTySem_own_iff_ownVal h).mp $$ Hown
  · iintro ⟨%vs, Hfrag, Hown⟩
    iexists vs; iframe Hfrag
    iapply (evalTySem_own_iff_ownVal h).mpr $$ Hown

theorem UnsafeCellPermSem_send {τ : Ty} {I_T : SemTyInterp hlc GF} {cid : CellId}
    {v : LLBC.Val} {hv : DataVal} {γt γt' : ThreadId}
    (hsend : IsSemSend τ I_T) (hplain : OwnPlainValTyLLBC τ v hv) :
    UnsafeCellPermSem I_T γt cid v ⊢@{IProp GF} UnsafeCellPermSem I_T γt' cid v := by
  unfold UnsafeCellPermSem
  iintro ⟨%vs, Hfrag, Hown⟩
  iexists vs; iframe Hfrag
  iapply hsend hv v vs γt γt' hplain $$ Hown

/-! ### Plain-`fupd` Sharing & Unsharing (`shareValCells`, `unshareValCells`) -/

private theorem shareRel_preserves_props {v_own u_shr : LLBC.Val} (h : ShareRel v_own u_shr) :
    u_shr.isLLBC = v_own.isLLBC ∧
    u_shr.hasOuterLoan = v_own.hasOuterLoan ∧
    u_shr.hasNoLoanShr = v_own.hasNoLoanShr := by
  induction h with
  | lit _ | bot _ | rawPtr _ _ | borrowShr _ | borrowRes _ | loanMut _ _ | loanShr _ _ =>
    exact ⟨rfl, rfl, rfl⟩
  | borrowMut _ ih =>
    simp [Val.isLLBC, Val.hasOuterLoan, Val.hasNoLoanShr, ih]
  | pair _ _ ih₀ ih₁ =>
    simp [Val.isLLBC, Val.hasOuterLoan, Val.hasNoLoanShr, ih₀, ih₁]
  | left _ ih | right _ ih =>
    simp [Val.isLLBC, Val.hasOuterLoan, Val.hasNoLoanShr, ih]
  | unsafeCell _ | adt _ =>
    exact ⟨rfl, rfl, rfl⟩

/-- General plain-`fupd` sharing: converts `ownValCells γt a v` to `shrValCells γt 1 a u_shr`
    at ANY mask `E` whenever `v.isLLBC = Bool.true`. -/
theorem shareValCells_gen {E : CoPset} {γt : ThreadId} {a : PL.Addr} {v : LLBC.Val}
    (hisLLBC : v.isLLBC = Bool.true) :
    ⊢@{IProp GF} ownValCells γt a v ={E}=∗
      ∃ u_shr, ⌜ShareRel v u_shr⌝ ∗ shrValCells γt 1 a u_shr := by
  induction v generalizing a with
  | lit l =>
    dsimp only [ownValCells]
    iintro H; imodintro; iexists (.lit l); dsimp only [shrValCells]; iframe H; ipureintro; exact .lit l
  | bot τ =>
    dsimp only [ownValCells]
    iintro H; imodintro; iexists (.bot τ); dsimp only [shrValCells]; iframe H; ipureintro; exact .bot τ
  | rawPtr bi off =>
    dsimp only [ownValCells]
    iintro H; imodintro; iexists (.rawPtr bi off); dsimp only [shrValCells]; iframe H; ipureintro; exact .rawPtr bi off
  | borrowShr ℓ =>
    dsimp only [ownValCells]
    iintro H; imodintro; iexists (.borrowShr ℓ); dsimp only [shrValCells]; iframe H; ipureintro; exact .borrowShr ℓ
  | borrowRes ℓ =>
    dsimp only [ownValCells]
    iintro H; imodintro; iexists (.borrowRes ℓ); dsimp only [shrValCells]; iframe H; ipureintro; exact .borrowRes ℓ
  | loanMut ℓ τ =>
    dsimp only [ownValCells]
    iintro H; imodintro; iexists (.loanMut ℓ τ); dsimp only [shrValCells]; iframe H; ipureintro; exact .loanMut ℓ τ
  | loanShr ℓ v₀ =>
    dsimp only [ownValCells]
    iintro H; imodintro; iexists (.loanShr ℓ v₀); dsimp only [shrValCells]; iframe H; ipureintro; exact .loanShr ℓ v₀
  | borrowMut ℓ v ih =>
    simp only [Val.isLLBC] at hisLLBC
    dsimp only [ownValCells]
    iintro ⟨%a', #Htok, Hptr, Hv⟩
    imod ih hisLLBC $$ Hv with ⟨%u, %hrel, Hs⟩
    imodintro
    iexists (.borrowMut ℓ u)
    isplit; · ipureintro; exact .borrowMut hrel
    dsimp only [shrValCells]
    iexists a'; iframe Htok Hptr Hs
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isLLBC, Bool.and_eq_true] at hisLLBC
    dsimp only [ownValCells]
    iintro ⟨Hv₀, Hv₁⟩
    imod ih₀ hisLLBC.1 $$ Hv₀ with ⟨%u₀, %hrel₀, Hs₀⟩
    imod ih₁ hisLLBC.2 $$ Hv₁ with ⟨%u₁, %hrel₁, Hs₁⟩
    imodintro
    iexists (.pair u₀ u₁)
    isplit; · ipureintro; exact .pair hrel₀ hrel₁
    dsimp only [shrValCells]
    rw [hrel₀.sizeof_eq]
    iframe Hs₀ Hs₁
  | left v τ₁ ih =>
    simp only [Val.isLLBC] at hisLLBC
    dsimp only [ownValCells]
    iintro ⟨Htag, Hv, %pad, %hpad, Hpad⟩
    imod ih hisLLBC $$ Hv with ⟨%u, %hrel, Hs⟩
    imodintro
    iexists (.left u τ₁)
    isplit; · ipureintro; exact .left hrel
    dsimp only [shrValCells]
    rw [hrel.sizeof_eq]
    iframe Htag Hs
    iexists pad; iframe Hpad; ipureintro; exact hpad
  | right v τ₀ ih =>
    simp only [Val.isLLBC] at hisLLBC
    dsimp only [ownValCells]
    iintro ⟨Htag, Hv, %pad, %hpad, Hpad⟩
    imod ih hisLLBC $$ Hv with ⟨%u, %hrel, Hs⟩
    imodintro
    iexists (.right u τ₀)
    isplit; · ipureintro; exact .right hrel
    dsimp only [shrValCells]
    rw [hrel.sizeof_eq]
    iframe Htag Hs
    iexists pad; iframe Hpad; ipureintro; exact hpad
  | unsafeCell τ cid vs =>
    dsimp only [ownValCells]
    iintro ⟨%hlen, Hsl, Hauth, Hpark⟩
    imod pcell_share $$ Hsl [] Hauth Hpark with ⟨%γ_sh, #Hcinv, Hown1⟩
    · ipureintro; exact hlen
    imodintro
    iexists (.unsafeCellShr τ cid γ_sh)
    isplit; · ipureintro; exact .unsafeCell hlen
    dsimp only [shrValCells]
    iframe Hcinv Hown1
  | adt s mv aux vs =>
    dsimp only [ownValCells]
    iintro ⟨%hlen, Hsl, Hadt⟩
    imod (evalAdtSpecSem (LLBCGS.adtEnv (hlc := hlc) (GF := GF)) s).share hlen $$ [Hsl Hadt]
      with ⟨%shrAux, Hshr⟩
    · iframe Hsl Hadt
    imodintro
    iexists (.adtShr s mv shrAux)
    isplit; · ipureintro; exact .adt hlen
    dsimp only [shrValCells]
    iexact Hshr
  | loc _ _ | ptr _ | unsafeCellShr _ _ _ | adtShr _ _ _ =>
    dsimp only [ownValCells]; iintro Hfalse; iexfalso; iexact Hfalse

/-- Plain-`fupd` sharing at ANY mask `E` for `v.isLLBC = true`, `v.hasOuterLoan = false`,
    `v.hasNoLoanShr = true`. -/
theorem shareValCells {E : CoPset} {γt : ThreadId} {a : PL.Addr} {v : LLBC.Val}
    (hisLLBC : v.isLLBC = Bool.true)
    (_hloan : v.hasOuterLoan = Bool.false := by rfl)
    (_hnoShr : v.hasNoLoanShr = Bool.true := by rfl) :
    ⊢@{IProp GF} ownValCells γt a v ={E}=∗
      ∃ u_shr, ⌜ShareRel v u_shr⌝ ∗ shrValCells γt 1 a u_shr :=
  shareValCells_gen hisLLBC

/-- General plain-`fupd` unsharing under `↑syncN ⊆ E` (without extra hypotheses on `u_shr`). -/
theorem unshareValCells_gen {E : CoPset} {γt : ThreadId} {a : PL.Addr} {u_shr : LLBC.Val}
    (hsub : ↑syncN ⊆ E) :
    ⊢@{IProp GF} shrValCells γt 1 a u_shr ={E}=∗
      ∃ v_own,
        ⌜ShareRel v_own u_shr ∧ v_own.isLLBC = u_shr.isLLBC ∧
          v_own.hasOuterLoan = u_shr.hasOuterLoan ∧ v_own.hasNoLoanShr = u_shr.hasNoLoanShr⌝ ∗
        ownValCells γt a v_own := by
  induction u_shr generalizing a with
  | lit l =>
    dsimp only [shrValCells]
    iintro H; imodintro; iexists (.lit l); dsimp only [ownValCells]; iframe H
    ipureintro; exact ⟨.lit l, rfl, rfl, rfl⟩
  | bot τ =>
    dsimp only [shrValCells]
    iintro H; imodintro; iexists (.bot τ); dsimp only [ownValCells]; iframe H
    ipureintro; exact ⟨.bot τ, rfl, rfl, rfl⟩
  | rawPtr bi off =>
    dsimp only [shrValCells]
    iintro H; imodintro; iexists (.rawPtr bi off); dsimp only [ownValCells]; iframe H
    ipureintro; exact ⟨.rawPtr bi off, rfl, rfl, rfl⟩
  | borrowShr ℓ =>
    dsimp only [shrValCells]
    iintro H; imodintro; iexists (.borrowShr ℓ); dsimp only [ownValCells]; iframe H
    ipureintro; exact ⟨.borrowShr ℓ, rfl, rfl, rfl⟩
  | borrowRes ℓ =>
    dsimp only [shrValCells]
    iintro H; imodintro; iexists (.borrowRes ℓ); dsimp only [ownValCells]; iframe H
    ipureintro; exact ⟨.borrowRes ℓ, rfl, rfl, rfl⟩
  | loanMut ℓ τ =>
    dsimp only [shrValCells]
    iintro H; imodintro; iexists (.loanMut ℓ τ); dsimp only [ownValCells]; iframe H
    ipureintro; exact ⟨.loanMut ℓ τ, rfl, rfl, rfl⟩
  | loanShr ℓ v₀ =>
    dsimp only [shrValCells]
    iintro H; imodintro; iexists (.loanShr ℓ v₀); dsimp only [ownValCells]; iframe H
    ipureintro; exact ⟨.loanShr ℓ v₀, rfl, rfl, rfl⟩
  | borrowMut ℓ u ih =>
    dsimp only [shrValCells]
    iintro ⟨%a', #Htok, Hptr, Hs⟩
    imod ih $$ Hs with ⟨%v_own, %hprops, Hv⟩
    imodintro
    iexists (.borrowMut ℓ v_own)
    isplit
    · ipureintro
      refine ⟨.borrowMut hprops.1, by simp [Val.isLLBC, hprops.2.1],
        rfl, by simp [Val.hasNoLoanShr, hprops.2.2.2]⟩
    dsimp only [ownValCells]
    iexists a'; iframe Htok Hptr Hv
  | pair u₀ u₁ ih₀ ih₁ =>
    dsimp only [shrValCells]
    iintro ⟨Hs₀, Hs₁⟩
    imod ih₀ $$ Hs₀ with ⟨%v₀, %hp₀, Hv₀⟩
    imod ih₁ $$ Hs₁ with ⟨%v₁, %hp₁, Hv₁⟩
    imodintro
    iexists (.pair v₀ v₁)
    isplit
    · ipureintro
      refine ⟨.pair hp₀.1 hp₁.1,
        by simp [Val.isLLBC, hp₀.2.1, hp₁.2.1],
        by simp [Val.hasOuterLoan, hp₀.2.2.1, hp₁.2.2.1],
        by simp [Val.hasNoLoanShr, hp₀.2.2.2, hp₁.2.2.2]⟩
    dsimp only [ownValCells]
    rw [hp₀.1.sizeof_eq]
    iframe Hv₀ Hv₁
  | left u τ₁ ih =>
    dsimp only [shrValCells]
    iintro ⟨Htag, Hs, %pad, %hpad, Hpad⟩
    imod ih $$ Hs with ⟨%v_own, %hp, Hv⟩
    imodintro
    iexists (.left v_own τ₁)
    isplit
    · ipureintro
      refine ⟨.left hp.1, by simp [Val.isLLBC, hp.2.1],
        by simp [Val.hasOuterLoan, hp.2.2.1],
        by simp [Val.hasNoLoanShr, hp.2.2.2]⟩
    dsimp only [ownValCells]
    rw [hp.1.sizeof_eq]
    iframe Htag Hv
    iexists pad; iframe Hpad; ipureintro; rw [← hp.1.sizeof_eq]; exact hpad
  | right u τ₀ ih =>
    dsimp only [shrValCells]
    iintro ⟨Htag, Hs, %pad, %hpad, Hpad⟩
    imod ih $$ Hs with ⟨%v_own, %hp, Hv⟩
    imodintro
    iexists (.right v_own τ₀)
    isplit
    · ipureintro
      refine ⟨.right hp.1, by simp [Val.isLLBC, hp.2.1],
        by simp [Val.hasOuterLoan, hp.2.2.1],
        by simp [Val.hasNoLoanShr, hp.2.2.2]⟩
    dsimp only [ownValCells]
    rw [hp.1.sizeof_eq]
    iframe Htag Hv
    iexists pad; iframe Hpad; ipureintro; rw [← hp.1.sizeof_eq]; exact hpad
  | unsafeCellShr τ cid γ_sh =>
    dsimp only [shrValCells]
    iintro ⟨#Hcinv, Hown1⟩
    imod pcell_unshare hsub $$ Hcinv Hown1 with ⟨%vs', %hlen', Hsl, Hauth, Hpark⟩
    imodintro
    iexists (.unsafeCell τ cid vs')
    isplit; · ipureintro; exact ⟨.unsafeCell hlen', rfl, rfl, rfl⟩
    dsimp only [ownValCells]
    iframe Hsl Hauth Hpark; ipureintro; exact hlen'
  | adtShr s mv shrAux =>
    dsimp only [shrValCells]
    iintro Hshr
    imod (evalAdtSpecSem (LLBCGS.adtEnv (hlc := hlc) (GF := GF)) s).unshare hsub $$ Hshr
      with ⟨%ownAux', %vs', %hlen', Hsl, Hadt⟩
    imodintro
    iexists (.adt s mv ownAux' vs')
    isplit; · ipureintro; exact ⟨.adt hlen', rfl, rfl, rfl⟩
    dsimp only [ownValCells]
    iframe Hsl Hadt; ipureintro; exact hlen'
  | unsafeCell _ _ _ | adt _ _ _ _ | loc _ _ | ptr _ =>
    dsimp only [shrValCells]; iintro Hfalse; iexfalso; iexact Hfalse

/-- Plain-`fupd` unsharing under `↑syncN ⊆ E` for well-formed shared values (`isLLBC`,
    `hasOuterLoan = false`, `hasNoLoanShr = true`). -/
theorem unshareValCells {E : CoPset} {γt : ThreadId} {a : PL.Addr} {u_shr : LLBC.Val}
    (hsub : ↑syncN ⊆ E)
    (hisLLBC : u_shr.isLLBC = Bool.true := by rfl)
    (hloan : u_shr.hasOuterLoan = Bool.false := by rfl)
    (hnoShr : u_shr.hasNoLoanShr = Bool.true := by rfl) :
    ⊢@{IProp GF} shrValCells γt 1 a u_shr ={E}=∗
      ∃ v_own,
        ⌜ShareRel v_own u_shr ∧ v_own.isLLBC = Bool.true ∧
          v_own.hasOuterLoan = Bool.false ∧ v_own.hasNoLoanShr = Bool.true⌝ ∗
        ownValCells γt a v_own := by
  iintro Hshr
  imod unshareValCells_gen hsub $$ Hshr with ⟨%v_own, %hp, Hv⟩
  imodintro
  iexists v_own
  iframe Hv
  ipureintro
  exact ⟨hp.1, hp.2.1.trans hisLLBC, hp.2.2.1.trans hloan, hp.2.2.2.trans hnoShr⟩

/-! ### RustBelt `Send` & `Sync` Soundness Theorems -/

theorem ownVal_send {τ : Ty} {v : LLBC.Val} {hv : DataVal} {vs : PL.PLVal}
    {γt γt' : ThreadId}
    (hsend : τ.isSend = Bool.true) (hplain : OwnPlainValTyLLBC τ v hv) :
    ownVal (GF := GF) γt v vs ⊢ ownVal γt' v vs := by
  unfold ownVal
  have hno_wand : ownValCellsNoAddr (GF := GF) γt v ⊢ ownValCellsNoAddr γt' v := by
    induction hplain with
    | bool _ | int _ | unit | rawPtr _ _ _ | unsafeCell _ =>
      dsimp only [ownValCellsNoAddr]; iintro $
    | @adt s mv ownAux vs' hmv hlen =>
      simp only [Ty.isSend] at hsend
      dsimp only [ownValCellsNoAddr]
      iintro ⟨%_, Hadt⟩
      isplit; · ipureintro; exact hlen
      iapply (evalAdtSpecSem (LLBCGS.adtEnv (hlc := hlc) (GF := GF)) s).hSend
        hsend mv ownAux vs' γt γt' hmv $$ Hadt
    | pair _ _ ih₀ ih₁ =>
      simp only [Ty.isSend, Bool.and_eq_true] at hsend
      dsimp only [ownValCellsNoAddr]
      iintro ⟨H₀, H₁⟩
      isplitl [H₀]; · iapply ih₀ hsend.1 $$ H₀
      · iapply ih₁ hsend.2 $$ H₁
    | left _ _ ih =>
      simp only [Ty.isSend, Bool.and_eq_true] at hsend
      dsimp only [ownValCellsNoAddr]
      iintro Hno
      iapply ih hsend.1 $$ Hno
    | right _ _ ih =>
      simp only [Ty.isSend, Bool.and_eq_true] at hsend
      dsimp only [ownValCellsNoAddr]
      iintro Hno
      iapply ih hsend.2 $$ Hno
  iintro ⟨Hc, Hno⟩
  iframe Hc
  iapply hno_wand $$ Hno

theorem ownValCells_send {τ : Ty} {v : LLBC.Val} {hv : DataVal} {a : PL.Addr}
    {γt γt' : ThreadId}
    (hsend : τ.isSend = Bool.true) (hplain : OwnPlainValTyLLBC τ v hv) :
    ownValCells (GF := GF) γt a v ⊢ ownValCells γt' a v := by
  have hloan := hplain.to_ownPlainValLLBC.hasOuterLoan_false
  iintro Hv
  icases (ownValCells_iff_ownVal hloan).mp $$ Hv with ⟨%vs, Hsl, Hown⟩
  iapply (ownValCells_iff_ownVal hloan).mpr
  iexists vs; iframe Hsl
  iapply ownVal_send hsend hplain $$ Hown

theorem UnsafeCellPerm_send {τ : Ty} {cid : CellId} {v : LLBC.Val} {hv : DataVal}
    {γt γt' : ThreadId}
    (hsend : τ.isSend = Bool.true) (hplain : OwnPlainValTyLLBC τ v hv) :
    UnsafeCellPerm (GF := GF) γt cid v ⊢ UnsafeCellPerm γt' cid v := by
  unfold UnsafeCellPerm
  iintro ⟨%vs, Hfrag, Hown⟩
  iexists vs; iframe Hfrag
  iapply ownVal_send hsend hplain $$ Hown

theorem mutLoanTok_send {τ : Ty} {ℓ : LLBC.Loan} {v : LLBC.Val} {hv : DataVal}
    {γt γt' : ThreadId}
    (hsend : τ.isSend = Bool.true) (hplain : OwnPlainValTyLLBC τ v hv) :
    (ℓ ↦mut[γt] v) ⊢@{IProp GF} (ℓ ↦mut[γt'] v) := by
  unfold mutLoanTok
  iintro ⟨%a, #Htok, Hv⟩
  iexists a; iframe Htok
  iapply ownValCells_send hsend hplain $$ Hv

theorem shrValCells_sync {τ : Ty} {u : LLBC.Val} {hv : DataVal} {q : Qp} {a : PL.Addr}
    {γt γt' : ThreadId}
    (hsync : τ.isSync = Bool.true) (hplain : ShrPlainValTyLLBC τ u hv) :
    shrValCells (GF := GF) γt q a u ⊢ shrValCells γt' q a u := by
  induction hplain generalizing a with
  | bool _ | int _ | unit | rawPtr _ _ _ | unsafeCell _ _ _ =>
    dsimp only [shrValCells]; iintro $
  | @adt s mv shrAux hmv =>
    simp only [Ty.isSync] at hsync
    dsimp only [shrValCells]
    iapply (evalAdtSpecSem (LLBCGS.adtEnv (hlc := hlc) (GF := GF)) s).hSync
      hsync mv shrAux q a γt γt' hmv
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.isSync, Bool.and_eq_true] at hsync
    dsimp only [shrValCells]
    iintro ⟨H₀, H₁⟩
    isplitl [H₀]; · iapply ih₀ hsync.1 $$ H₀
    · iapply ih₁ hsync.2 $$ H₁
  | left _ _ ih =>
    simp only [Ty.isSync, Bool.and_eq_true] at hsync
    dsimp only [shrValCells]
    iintro ⟨Htag, Hs, Hpad⟩
    iframe Htag Hpad
    iapply ih hsync.1 $$ Hs
  | right _ _ ih =>
    simp only [Ty.isSync, Bool.and_eq_true] at hsync
    dsimp only [shrValCells]
    iintro ⟨Htag, Hs, Hpad⟩
    iframe Htag Hpad
    iapply ih hsync.2 $$ Hs

theorem shrLoanTok_sync {τ : Ty} {ℓ : LLBC.Loan} {q : Qp} {u : LLBC.Val} {hv : DataVal}
    {γt γt' : ThreadId}
    (hsync : τ.isSync = Bool.true) (hplain : ShrPlainValTyLLBC τ u hv) :
    (ℓ ↦shr[γt]{q} u) ⊢@{IProp GF} (ℓ ↦shr[γt']{q} u) := by
  unfold shrLoanTok
  iintro ⟨%a, #Htok, Hs⟩
  iexists a; iframe Htok
  iapply shrValCells_sync hsync hplain $$ Hs

theorem evalTySem_send {τ : Ty} (hsend : τ.isSend = Bool.true) :
    IsSemSend τ (evalTySem (LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ) := by
  intro hv v vs γt γt' hplain
  iintro Hown
  iapply (evalTySem_own_iff_ownVal hplain).mpr
  iapply ownVal_send hsend hplain
  iapply (evalTySem_own_iff_ownVal hplain).mp $$ Hown

theorem evalTySem_sync {τ : Ty} (hsync : τ.isSync = Bool.true) :
    IsSemSync τ (evalTySem (LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ) := by
  intro hv u q a γt γt' hplain
  iintro Hshr
  iapply (evalTySem_shr_iff_shrValCells hplain).mpr
  iapply shrValCells_sync hsync hplain
  iapply (evalTySem_shr_iff_shrValCells hplain).mp $$ Hshr

end Ownership

/-! ## Section 8: Hole Focusing (`HasHoleAddr`, `HasShrHoleAddr`) and Copy Accessor -/

section HoleFocusing

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBCGS hlc GF]

/-- Persistent witness that `vh : ValHole` inside `v_loc` at `loc` resolves to physical address `a`. -/
def HasHoleAddr (loc : RtLoc) (v_loc : LLBC.Val) : ValHole → PL.Addr → IProp GF
  | .here, a => iprop(⌜loc.toAddr? = some a⌝)
  | .step vh .fst, a => HasHoleAddr loc v_loc vh a
  | .step vh .snd, a =>
    match v_loc.lookup vh with
    | some (.pair v₀ _) => iprop(∃ a₀, HasHoleAddr loc v_loc vh a₀ ∗ ⌜a = a₀.shift v₀.sizeof⌝)
    | _ => iprop(False)
  | .step vh .left, a =>
    iprop(∃ a₀, HasHoleAddr loc v_loc vh a₀ ∗ ⌜a = a₀.shift 1⌝)
  | .step vh .right, a =>
    iprop(∃ a₀, HasHoleAddr loc v_loc vh a₀ ∗ ⌜a = a₀.shift 1⌝)
  | .step vh .borrowMut, a =>
    match v_loc.lookup vh with
    | some (.borrowMut ℓ _) => iprop(ℓ ↦addr a)
    | _ => iprop(False)
  | .step vh .loanShr, a => HasHoleAddr loc v_loc vh a
  | .step vh .loc, a => HasHoleAddr loc v_loc vh a

/-- Optional-address generalization of `HasHoleAddr` for `ownValCellsOpt`. -/
def HasHoleAddrOpt (loc : RtLoc) (v_loc : LLBC.Val) : ValHole → Option PL.Addr → IProp GF
  | .here, a? => iprop(⌜loc.toAddr? = a?⌝)
  | .step vh .fst, a? => HasHoleAddrOpt loc v_loc vh a?
  | .step vh .snd, a? =>
    match v_loc.lookup vh with
    | some (.pair v₀ _) =>
      iprop(∃ a₀?, HasHoleAddrOpt loc v_loc vh a₀? ∗ ⌜a? = a₀?.map (·.shift v₀.sizeof)⌝)
    | _ => iprop(False)
  | .step vh .left, a? =>
    iprop(∃ a₀?, HasHoleAddrOpt loc v_loc vh a₀? ∗ ⌜a? = a₀?.map (·.shift 1)⌝)
  | .step vh .right, a? =>
    iprop(∃ a₀?, HasHoleAddrOpt loc v_loc vh a₀? ∗ ⌜a? = a₀?.map (·.shift 1)⌝)
  | .step vh .borrowMut, a? =>
    match v_loc.lookup vh with
    | some (.borrowMut ℓ _) => iprop(∃ a, (ℓ ↦addr a) ∗ ⌜a? = some a⌝)
    | _ => iprop(False)
  | .step vh .loanShr, a? => HasHoleAddrOpt loc v_loc vh a?
  | .step vh .loc, a? => HasHoleAddrOpt loc v_loc vh a?

instance instTimelessHasHoleAddr (loc : RtLoc) (v_loc : LLBC.Val) :
    (vh : ValHole) → (a : PL.Addr) → BI.Timeless (PROP := IProp GF) (HasHoleAddr loc v_loc vh a)
  | .here, _ => by unfold HasHoleAddr; infer_instance
  | .step vh .fst, a | .step vh .loanShr, a | .step vh .loc, a =>
    instTimelessHasHoleAddr loc v_loc vh a
  | .step vh .snd, _ => by
    dsimp only [HasHoleAddr]
    haveI := fun a₀ => instTimelessHasHoleAddr loc v_loc vh a₀
    split <;> infer_instance
  | .step vh .left, _ | .step vh .right, _ => by
    dsimp only [HasHoleAddr]
    haveI := fun a₀ => instTimelessHasHoleAddr loc v_loc vh a₀
    infer_instance
  | .step vh .borrowMut, _ => by
    dsimp only [HasHoleAddr]; split <;> infer_instance

instance instPersistentHasHoleAddr (loc : RtLoc) (v_loc : LLBC.Val) :
    (vh : ValHole) → (a : PL.Addr) → BI.Persistent (PROP := IProp GF) (HasHoleAddr loc v_loc vh a)
  | .here, _ => by unfold HasHoleAddr; infer_instance
  | .step vh .fst, a | .step vh .loanShr, a | .step vh .loc, a =>
    instPersistentHasHoleAddr loc v_loc vh a
  | .step vh .snd, _ => by
    dsimp only [HasHoleAddr]
    haveI := fun a₀ => instPersistentHasHoleAddr loc v_loc vh a₀
    split <;> infer_instance
  | .step vh .left, _ | .step vh .right, _ => by
    dsimp only [HasHoleAddr]
    haveI := fun a₀ => instPersistentHasHoleAddr loc v_loc vh a₀
    infer_instance
  | .step vh .borrowMut, _ => by
    dsimp only [HasHoleAddr]; split <;> infer_instance

instance instTimelessHasHoleAddrOpt (loc : RtLoc) (v_loc : LLBC.Val) :
    (vh : ValHole) → (a? : Option PL.Addr) → BI.Timeless (PROP := IProp GF) (HasHoleAddrOpt loc v_loc vh a?)
  | .here, _ => by unfold HasHoleAddrOpt; infer_instance
  | .step vh .fst, a? | .step vh .loanShr, a? | .step vh .loc, a? =>
    instTimelessHasHoleAddrOpt loc v_loc vh a?
  | .step vh .snd, _ => by
    dsimp only [HasHoleAddrOpt]
    haveI := fun a₀? => instTimelessHasHoleAddrOpt loc v_loc vh a₀?
    split <;> infer_instance
  | .step vh .left, _ | .step vh .right, _ => by
    dsimp only [HasHoleAddrOpt]
    haveI := fun a₀? => instTimelessHasHoleAddrOpt loc v_loc vh a₀?
    infer_instance
  | .step vh .borrowMut, _ => by
    dsimp only [HasHoleAddrOpt]; split <;> infer_instance

instance instPersistentHasHoleAddrOpt (loc : RtLoc) (v_loc : LLBC.Val) :
    (vh : ValHole) → (a? : Option PL.Addr) → BI.Persistent (PROP := IProp GF) (HasHoleAddrOpt loc v_loc vh a?)
  | .here, _ => by unfold HasHoleAddrOpt; infer_instance
  | .step vh .fst, a? | .step vh .loanShr, a? | .step vh .loc, a? =>
    instPersistentHasHoleAddrOpt loc v_loc vh a?
  | .step vh .snd, _ => by
    dsimp only [HasHoleAddrOpt]
    haveI := fun a₀? => instPersistentHasHoleAddrOpt loc v_loc vh a₀?
    split <;> infer_instance
  | .step vh .left, _ | .step vh .right, _ => by
    dsimp only [HasHoleAddrOpt]
    haveI := fun a₀? => instPersistentHasHoleAddrOpt loc v_loc vh a₀?
    infer_instance
  | .step vh .borrowMut, _ => by
    dsimp only [HasHoleAddrOpt]; split <;> infer_instance

theorem hasHoleAddrOpt_some_iff {loc : RtLoc} {v_loc : LLBC.Val} {vh : ValHole} {a : PL.Addr} :
    HasHoleAddrOpt (GF := GF) loc v_loc vh (some a) ⊣⊢ HasHoleAddr loc v_loc vh a := by
  induction vh generalizing a with
  | here => exact .rfl
  | step vh δ ih =>
    cases δ with
    | fst | loanShr | loc => exact ih
    | snd =>
      dsimp only [HasHoleAddrOpt, HasHoleAddr]
      cases v_loc.lookup vh with
      | none => exact .rfl
      | some u =>
        cases u with
        | pair v₀ v₁ =>
          refine ⟨?_, ?_⟩
          · iintro ⟨%a₀?, H₀, %ha⟩
            cases a₀? with
            | none => simp at ha
            | some a₀ =>
              simp only [Option.map_some, Option.some.injEq] at ha
              iexists a₀; isplit; · iapply (ih).mp $$ H₀
              ipureintro; exact ha
          · iintro ⟨%a₀, H₀, %ha⟩
            iexists (some a₀); isplit; · iapply (ih).mpr $$ H₀
            ipureintro; simp [ha]
        | _ => exact .rfl
    | left | right =>
      dsimp only [HasHoleAddrOpt, HasHoleAddr]
      refine ⟨?_, ?_⟩
      · iintro ⟨%a₀?, H₀, %ha⟩
        cases a₀? with
        | none => simp at ha
        | some a₀ =>
          simp only [Option.map_some, Option.some.injEq] at ha
          iexists a₀; isplit; · iapply (ih).mp $$ H₀
          ipureintro; exact ha
      · iintro ⟨%a₀, H₀, %ha⟩
        iexists (some a₀); isplit; · iapply (ih).mpr $$ H₀
        ipureintro; simp [ha]
    | borrowMut =>
      dsimp only [HasHoleAddrOpt, HasHoleAddr]
      cases v_loc.lookup vh with
      | none => exact .rfl
      | some u =>
        cases u with
        | borrowMut ℓ v =>
          refine ⟨?_, ?_⟩
          · iintro ⟨%a', Htok, %heq⟩; injection heq with ha; subst ha; iexact Htok
          · iintro Htok; iexists a; iframe Htok; ipureintro; rfl
        | _ => exact .rfl

theorem hasHoleAddrOpt_agree {loc : RtLoc} {v_loc : LLBC.Val} {vh : ValHole} {a₁? a₂? : Option PL.Addr} :
    ⊢@{IProp GF} HasHoleAddrOpt loc v_loc vh a₁? -∗ HasHoleAddrOpt loc v_loc vh a₂? -∗ ⌜a₁? = a₂?⌝ := by
  induction vh generalizing a₁? a₂? with
  | here =>
    dsimp only [HasHoleAddrOpt]
    iintro %h₁ %h₂; ipureintro; exact h₁.symm.trans h₂
  | step vh δ ih =>
    cases δ with
    | fst | loanShr | loc => exact ih
    | snd =>
      dsimp only [HasHoleAddrOpt]
      cases v_loc.lookup vh with
      | none => iintro H _; iexfalso; iexact H
      | some u =>
        cases u with
        | pair v₀ v₁ =>
          iintro ⟨%b₁, Hb₁, %ha₁⟩ ⟨%b₂, Hb₂, %ha₂⟩
          icases ih $$ Hb₁ Hb₂ with %hb
          ipureintro; rw [ha₁, ha₂, hb]
        | _ => iintro H _; iexfalso; iexact H
    | left | right =>
      dsimp only [HasHoleAddrOpt]
      iintro ⟨%b₁, Hb₁, %ha₁⟩ ⟨%b₂, Hb₂, %ha₂⟩
      icases ih $$ Hb₁ Hb₂ with %hb
      ipureintro; rw [ha₁, ha₂, hb]
    | borrowMut =>
      dsimp only [HasHoleAddrOpt]
      cases v_loc.lookup vh with
      | none => iintro H _; iexfalso; iexact H
      | some u =>
        cases u with
        | borrowMut ℓ v =>
          iintro ⟨%a₁, #H₁, %h₁⟩ ⟨%a₂, #H₂, %h₂⟩
          icases loanAddrTok_agree_wand $$ H₁ H₂ with %heq
          ipureintro; rw [h₁, h₂, heq]
        | _ => iintro H _; iexfalso; iexact H

theorem hasHoleAddr_agree {loc : RtLoc} {v_loc : LLBC.Val} {vh : ValHole} {a₁ a₂ : PL.Addr} :
    ⊢@{IProp GF} HasHoleAddr loc v_loc vh a₁ -∗ HasHoleAddr loc v_loc vh a₂ -∗ ⌜a₁ = a₂⌝ := by
  iintro H₁ H₂
  ihave H₁' := (hasHoleAddrOpt_some_iff (GF := GF)).mpr $$ H₁
  ihave H₂' := (hasHoleAddrOpt_some_iff (GF := GF)).mpr $$ H₂
  icases hasHoleAddrOpt_agree $$ H₁' H₂' with %heq
  ipureintro; exact Option.some.inj heq

theorem HasHoleAddr.block_here {bi : PL.BlockId} {v_loc : Val} :
    ⊢@{IProp GF} HasHoleAddr (.block bi) v_loc .here ⟨bi, 0⟩ := by
  dsimp only [HasHoleAddr, RtLoc.toAddr?]; ipureintro; rfl

theorem HasHoleAddr.step_fst {loc : RtLoc} {v_loc : Val} {vh : ValHole} {a : PL.Addr} :
    ⊢@{IProp GF} HasHoleAddr loc v_loc vh a -∗ HasHoleAddr loc v_loc (.step vh .fst) a := by
  dsimp only [HasHoleAddr]; iintro $

theorem HasHoleAddr.step_snd {loc : RtLoc} {v_loc v₀ v₁ : Val} {vh : ValHole} {a : PL.Addr}
    (hlook : v_loc.lookup vh = some (.pair v₀ v₁)) :
    ⊢@{IProp GF} HasHoleAddr loc v_loc vh a -∗
      HasHoleAddr loc v_loc (.step vh .snd) (a.shift v₀.sizeof) := by
  dsimp only [HasHoleAddr]; rw [hlook]
  iintro Hha; iexists a; iframe Hha; ipureintro; rfl

theorem HasHoleAddr.step_left {loc : RtLoc} {v_loc : Val} {vh : ValHole} {a : PL.Addr} :
    ⊢@{IProp GF} HasHoleAddr loc v_loc vh a -∗
      HasHoleAddr loc v_loc (.step vh .left) (a.shift 1) := by
  dsimp only [HasHoleAddr]; iintro Hha; iexists a; iframe Hha; ipureintro; rfl

theorem HasHoleAddr.step_right {loc : RtLoc} {v_loc : Val} {vh : ValHole} {a : PL.Addr} :
    ⊢@{IProp GF} HasHoleAddr loc v_loc vh a -∗
      HasHoleAddr loc v_loc (.step vh .right) (a.shift 1) := by
  dsimp only [HasHoleAddr]; iintro Hha; iexists a; iframe Hha; ipureintro; rfl

theorem HasHoleAddr.step_borrowMut {loc : RtLoc} {v_loc v : Val} {vh : ValHole} {ℓ : Loan} {a : PL.Addr}
    (hlook : v_loc.lookup vh = some (.borrowMut ℓ v)) :
    ⊢@{IProp GF} (ℓ ↦addr a) -∗ HasHoleAddr loc v_loc (.step vh .borrowMut) a := by
  dsimp only [HasHoleAddr]; rw [hlook]; iintro $

theorem HasHoleAddr.step_loanShr {loc : RtLoc} {v_loc : Val} {vh : ValHole} {a : PL.Addr} :
    ⊢@{IProp GF} HasHoleAddr loc v_loc vh a -∗ HasHoleAddr loc v_loc (.step vh .loanShr) a := by
  dsimp only [HasHoleAddr]; iintro $

theorem HasHoleAddrOpt.here {loc : RtLoc} {v_loc : Val} :
    ⊢@{IProp GF} HasHoleAddrOpt loc v_loc .here loc.toAddr? := by
  dsimp only [HasHoleAddrOpt]; ipureintro; rfl

theorem HasHoleAddrOpt.step_fst {loc : RtLoc} {v_loc : Val} {vh : ValHole} {a? : Option PL.Addr} :
    ⊢@{IProp GF} HasHoleAddrOpt loc v_loc vh a? -∗ HasHoleAddrOpt loc v_loc (.step vh .fst) a? := by
  dsimp only [HasHoleAddrOpt]; iintro $

theorem HasHoleAddrOpt.step_snd {loc : RtLoc} {v_loc v₀ v₁ : Val} {vh : ValHole} {a? : Option PL.Addr}
    (hlook : v_loc.lookup vh = some (.pair v₀ v₁)) :
    ⊢@{IProp GF} HasHoleAddrOpt loc v_loc vh a? -∗
      HasHoleAddrOpt loc v_loc (.step vh .snd) (a?.map (·.shift v₀.sizeof)) := by
  dsimp only [HasHoleAddrOpt]; rw [hlook]
  iintro Hha; iexists a?; iframe Hha; ipureintro; rfl

theorem HasHoleAddrOpt.step_left {loc : RtLoc} {v_loc : Val} {vh : ValHole} {a? : Option PL.Addr} :
    ⊢@{IProp GF} HasHoleAddrOpt loc v_loc vh a? -∗
      HasHoleAddrOpt loc v_loc (.step vh .left) (a?.map (·.shift 1)) := by
  dsimp only [HasHoleAddrOpt]; iintro Hha; iexists a?; iframe Hha; ipureintro; rfl

theorem HasHoleAddrOpt.step_right {loc : RtLoc} {v_loc : Val} {vh : ValHole} {a? : Option PL.Addr} :
    ⊢@{IProp GF} HasHoleAddrOpt loc v_loc vh a? -∗
      HasHoleAddrOpt loc v_loc (.step vh .right) (a?.map (·.shift 1)) := by
  dsimp only [HasHoleAddrOpt]; iintro Hha; iexists a?; iframe Hha; ipureintro; rfl

theorem HasHoleAddrOpt.step_borrowMut {loc : RtLoc} {v_loc v : Val} {vh : ValHole} {ℓ : Loan} {a : PL.Addr}
    (hlook : v_loc.lookup vh = some (.borrowMut ℓ v)) :
    ⊢@{IProp GF} (ℓ ↦addr a) -∗ HasHoleAddrOpt loc v_loc (.step vh .borrowMut) (some a) := by
  dsimp only [HasHoleAddrOpt]; rw [hlook]
  iintro Htok; iexists a; iframe Htok; ipureintro; rfl

/-- **Hole focusing on `ownValCellsOpt` (`ownValCellsOpt_lookup_acc`)**:
    focuses on any `vh : ValHole` outside shared loans (`vh.insideSharedValue = false`)
    with `v_root.lookup vh = some u`, yielding `∃ a?, HasHoleAddrOpt loc v_root vh a? ∗
    ownValCellsOpt γt a? u` and a closing wand for any size-preserving replacement `w`. -/
theorem ownValCellsOpt_lookup_acc {γt : ThreadId} {loc : RtLoc} {v_root u : LLBC.Val} (vh : ValHole)
    (hlook : v_root.lookup vh = some u)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ownValCellsOpt γt loc.toAddr? v_root ⊢@{IProp GF}
      ∃ a?, HasHoleAddrOpt loc v_root vh a? ∗
        ownValCellsOpt γt a? u ∗
        (∀ w v_root',
          ⌜w.sizeof = u.sizeof ∧ v_root.update vh w = some v_root'⌝ -∗
          ownValCellsOpt γt a? w -∗
          ownValCellsOpt γt loc.toAddr? v_root') := by
  induction vh generalizing u with
  | here =>
    simp only [Val.lookup, Option.some.injEq] at hlook
    subst hlook
    iintro Hroot
    iexists loc.toAddr?
    iframe Hroot
    isplit; · iapply HasHoleAddrOpt.here
    iintro %w %v_root' ⟨%_, %hupd⟩ Hw
    simp only [Val.update, Option.some.injEq] at hupd
    subst hupd
    iexact Hw
  | step vh δ ih =>
    cases δ with
    | fst =>
      simp only [ValHole.insideSharedValue, ValStep.isShared, Bool.false_or] at hnotShr
      simp only [Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook
      have h_ih := ih hmatch hnotShr
      iintro Hroot
      icases h_ih $$ Hroot with ⟨%a?, #Hha, Hpair, Hclose⟩
      cases a? with
      | none =>
        ieval (dsimp only [ownValCellsOpt, ownValCellsNoAddr]) at Hpair
        icases Hpair with ⟨Hu, Hv₁⟩
        iexists none
        dsimp only [ownValCellsOpt]
        iframe Hu
        isplit; · iapply HasHoleAddrOpt.step_fst $$ Hha
        iintro %w %v_root' ⟨%hsz, %hupd⟩ Hw
        simp only [Val.update, hmatch] at hupd
        iapply Hclose $$ %(.pair w v₁) %v_root' []
        · ipureintro; exact ⟨by simp [Val.sizeof, hsz], hupd⟩
        · dsimp only [ownValCellsOpt, ownValCellsNoAddr]; iframe Hw Hv₁
      | some a =>
        ieval (dsimp only [ownValCellsOpt, ownValCells]) at Hpair
        icases Hpair with ⟨Hu, Hv₁⟩
        iexists (some a)
        dsimp only [ownValCellsOpt]
        iframe Hu
        isplit; · iapply HasHoleAddrOpt.step_fst $$ Hha
        iintro %w %v_root' ⟨%hsz, %hupd⟩ Hw
        simp only [Val.update, hmatch] at hupd
        iapply Hclose $$ %(.pair w v₁) %v_root' []
        · ipureintro; exact ⟨by simp [Val.sizeof, hsz], hupd⟩
        · dsimp only [ownValCellsOpt, ownValCells]; rw [hsz]; iframe Hw Hv₁
    | snd =>
      simp only [ValHole.insideSharedValue, ValStep.isShared, Bool.false_or] at hnotShr
      simp only [Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook
      have h_ih := ih hmatch hnotShr
      iintro Hroot
      icases h_ih $$ Hroot with ⟨%a?, #Hha, Hpair, Hclose⟩
      cases a? with
      | none =>
        ieval (dsimp only [ownValCellsOpt, ownValCellsNoAddr]) at Hpair
        icases Hpair with ⟨Hv₀, Hu⟩
        iexists none
        dsimp only [ownValCellsOpt]
        iframe Hu
        isplit
        · have hstep : ⊢@{IProp GF} HasHoleAddrOpt loc v_root vh none -∗
              HasHoleAddrOpt loc v_root (.step vh .snd) none :=
            HasHoleAddrOpt.step_snd hmatch
          iapply hstep $$ Hha
        iintro %w %v_root' ⟨%hsz, %hupd⟩ Hw
        simp only [Val.update, hmatch] at hupd
        iapply Hclose $$ %(.pair v₀ w) %v_root' []
        · ipureintro; exact ⟨by simp [Val.sizeof, hsz], hupd⟩
        · dsimp only [ownValCellsOpt, ownValCellsNoAddr]; iframe Hv₀ Hw
      | some a =>
        ieval (dsimp only [ownValCellsOpt, ownValCells]) at Hpair
        icases Hpair with ⟨Hv₀, Hu⟩
        iexists (some (a.shift v₀.sizeof))
        dsimp only [ownValCellsOpt]
        iframe Hu
        isplit
        · have hstep : ⊢@{IProp GF} HasHoleAddrOpt loc v_root vh (some a) -∗
              HasHoleAddrOpt loc v_root (.step vh .snd) (some (a.shift v₀.sizeof)) :=
            HasHoleAddrOpt.step_snd hmatch
          iapply hstep $$ Hha
        iintro %w %v_root' ⟨%hsz, %hupd⟩ Hw
        simp only [Val.update, hmatch] at hupd
        iapply Hclose $$ %(.pair v₀ w) %v_root' []
        · ipureintro; exact ⟨by simp [Val.sizeof, hsz], hupd⟩
        · dsimp only [ownValCellsOpt, ownValCells]; iframe Hv₀ Hw
    | left =>
      simp only [ValHole.insideSharedValue, ValStep.isShared, Bool.false_or] at hnotShr
      simp only [Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i v₀ τ₁ hmatch; cases hlook
      have h_ih := ih hmatch hnotShr
      iintro Hroot
      icases h_ih $$ Hroot with ⟨%a?, #Hha, Hsum, Hclose⟩
      cases a? with
      | none =>
        ieval (dsimp only [ownValCellsOpt, ownValCellsNoAddr]) at Hsum
        iexists none
        dsimp only [ownValCellsOpt]
        iframe Hsum
        isplit
        · have hstep : ⊢@{IProp GF} HasHoleAddrOpt loc v_root vh none -∗
              HasHoleAddrOpt loc v_root (.step vh .left) none :=
            HasHoleAddrOpt.step_left
          iapply hstep $$ Hha
        iintro %w %v_root' ⟨%hsz, %hupd⟩ Hw
        simp only [Val.update, hmatch] at hupd
        iapply Hclose $$ %(.left w τ₁) %v_root' []
        · ipureintro; exact ⟨by simp [Val.sizeof, hsz], hupd⟩
        · dsimp only [ownValCellsOpt, ownValCellsNoAddr]; iexact Hw
      | some a =>
        ieval (dsimp only [ownValCellsOpt, ownValCells]) at Hsum
        icases Hsum with ⟨Htag, Hu, Hpad⟩
        iexists (some (a.shift 1))
        dsimp only [ownValCellsOpt]
        iframe Hu
        isplit
        · have hstep : ⊢@{IProp GF} HasHoleAddrOpt loc v_root vh (some a) -∗
              HasHoleAddrOpt loc v_root (.step vh .left) (some (a.shift 1)) :=
            HasHoleAddrOpt.step_left
          iapply hstep $$ Hha
        iintro %w %v_root' ⟨%hsz, %hupd⟩ Hw
        simp only [Val.update, hmatch] at hupd
        iapply Hclose $$ %(.left w τ₁) %v_root' []
        · ipureintro; exact ⟨by simp [Val.sizeof, hsz], hupd⟩
        · dsimp only [ownValCellsOpt, ownValCells]; rw [hsz]; iframe Htag Hw Hpad
    | right =>
      simp only [ValHole.insideSharedValue, ValStep.isShared, Bool.false_or] at hnotShr
      simp only [Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i v₀ τ₀ hmatch; cases hlook
      have h_ih := ih hmatch hnotShr
      iintro Hroot
      icases h_ih $$ Hroot with ⟨%a?, #Hha, Hsum, Hclose⟩
      cases a? with
      | none =>
        ieval (dsimp only [ownValCellsOpt, ownValCellsNoAddr]) at Hsum
        iexists none
        dsimp only [ownValCellsOpt]
        iframe Hsum
        isplit
        · have hstep : ⊢@{IProp GF} HasHoleAddrOpt loc v_root vh none -∗
              HasHoleAddrOpt loc v_root (.step vh .right) none :=
            HasHoleAddrOpt.step_right
          iapply hstep $$ Hha
        iintro %w %v_root' ⟨%hsz, %hupd⟩ Hw
        simp only [Val.update, hmatch] at hupd
        iapply Hclose $$ %(.right w τ₀) %v_root' []
        · ipureintro; exact ⟨by simp [Val.sizeof, hsz], hupd⟩
        · dsimp only [ownValCellsOpt, ownValCellsNoAddr]; iexact Hw
      | some a =>
        ieval (dsimp only [ownValCellsOpt, ownValCells]) at Hsum
        icases Hsum with ⟨Htag, Hu, Hpad⟩
        iexists (some (a.shift 1))
        dsimp only [ownValCellsOpt]
        iframe Hu
        isplit
        · have hstep : ⊢@{IProp GF} HasHoleAddrOpt loc v_root vh (some a) -∗
              HasHoleAddrOpt loc v_root (.step vh .right) (some (a.shift 1)) :=
            HasHoleAddrOpt.step_right
          iapply hstep $$ Hha
        iintro %w %v_root' ⟨%hsz, %hupd⟩ Hw
        simp only [Val.update, hmatch] at hupd
        iapply Hclose $$ %(.right w τ₀) %v_root' []
        · ipureintro; exact ⟨by simp [Val.sizeof, hsz], hupd⟩
        · dsimp only [ownValCellsOpt, ownValCells]; rw [hsz]; iframe Htag Hw Hpad
    | borrowMut =>
      simp only [ValHole.insideSharedValue, ValStep.isShared, Bool.false_or] at hnotShr
      simp only [Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook
      have h_ih := ih hmatch hnotShr
      iintro Hroot
      icases h_ih $$ Hroot with ⟨%a?, #Hha, Hbor, Hclose⟩
      cases a? with
      | none =>
        ieval (dsimp only [ownValCellsOpt, ownValCellsNoAddr]) at Hbor
        icases Hbor with ⟨%a', #Htok, Hu⟩
        iexists (some a')
        dsimp only [ownValCellsOpt]
        iframe Hu
        isplit; · iapply (HasHoleAddrOpt.step_borrowMut hmatch) $$ Htok
        iintro %w %v_root' ⟨%_, %hupd⟩ Hw
        simp only [Val.update, hmatch] at hupd
        iapply Hclose $$ %(.borrowMut ℓ w) %v_root' []
        · ipureintro; exact ⟨rfl, hupd⟩
        · dsimp only [ownValCellsOpt, ownValCellsNoAddr]; iexists a'; iframe Htok Hw
      | some a =>
        ieval (dsimp only [ownValCellsOpt, ownValCells]) at Hbor
        icases Hbor with ⟨%a', #Htok, Hptr, Hu⟩
        iexists (some a')
        dsimp only [ownValCellsOpt]
        iframe Hu
        isplit; · iapply (HasHoleAddrOpt.step_borrowMut hmatch) $$ Htok
        iintro %w %v_root' ⟨%_, %hupd⟩ Hw
        simp only [Val.update, hmatch] at hupd
        iapply Hclose $$ %(.borrowMut ℓ w) %v_root' []
        · ipureintro; exact ⟨rfl, hupd⟩
        · dsimp only [ownValCellsOpt, ownValCells]; iexists a'; iframe Htok Hptr Hw
    | loanShr =>
      simp [ValHole.insideSharedValue, ValStep.isShared] at hnotShr
    | loc =>
      simp only [ValHole.insideSharedValue, ValStep.isShared, Bool.false_or] at hnotShr
      simp only [Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook
      have h_ih := ih hmatch hnotShr
      iintro Hroot
      icases h_ih $$ Hroot with ⟨%a?, _, Hloc, _⟩
      cases a? <;> (ieval (dsimp only [ownValCellsOpt, ownValCells, ownValCellsNoAddr]) at Hloc; iexfalso; iexact Hloc)

theorem ownValCellsOpt_lookup_addr_acc {γt : ThreadId} {loc : RtLoc} {v_root u : LLBC.Val}
    {a : PL.Addr} (vh : ValHole) (hlook : v_root.lookup vh = some u)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} HasHoleAddr loc v_root vh a -∗
      ownValCellsOpt γt loc.toAddr? v_root -∗
      ownValCells γt a u ∗
      (∀ w v_root',
        ⌜w.sizeof = u.sizeof ∧ v_root.update vh w = some v_root'⌝ -∗
        ownValCells γt a w -∗
        ownValCellsOpt γt loc.toAddr? v_root') := by
  iintro #Hha Hroot
  icases ownValCellsOpt_lookup_acc vh hlook hnotShr $$ Hroot with ⟨%a?, #Hha', Hu, Hclose⟩
  ihave Hha_opt := (hasHoleAddrOpt_some_iff (GF := GF)).mpr $$ Hha
  icases hasHoleAddrOpt_agree $$ Hha_opt Hha' with %heq
  subst heq
  dsimp only [ownValCellsOpt]
  iframe Hu Hclose

theorem ownValCellsOpt_lookup_self_acc {γt : ThreadId} {loc : RtLoc} {v_root u : LLBC.Val}
    {a : PL.Addr} (vh : ValHole) (hlook : v_root.lookup vh = some u)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} HasHoleAddr loc v_root vh a -∗
      ownValCellsOpt γt loc.toAddr? v_root -∗
      ownValCells γt a u ∗
      (ownValCells γt a u -∗ ownValCellsOpt γt loc.toAddr? v_root) := by
  iintro #Hha Hroot
  icases ownValCellsOpt_lookup_addr_acc vh hlook hnotShr $$ Hha Hroot with ⟨Hu, Hclose⟩
  iframe Hu
  iintro Hu
  iapply Hclose $$ %u %v_root [] Hu
  ipureintro; exact ⟨rfl, Val.update_self_of_lookup hlook⟩

/-! ### Hole Focusing on `shrValCells` (`HasShrHoleAddr`, `shrValCells_lookup_self_acc_at`) -/

/-- Persistent witness that `vh : ValHole` inside `v_root` at `a_root` resolves to physical address `a`. -/
def HasShrHoleAddr (a_root : PL.Addr) (v_root : LLBC.Val) : ValHole → PL.Addr → IProp GF
  | .here, a => iprop(⌜a = a_root⌝)
  | .step vh .fst, a => HasShrHoleAddr a_root v_root vh a
  | .step vh .snd, a =>
    match v_root.lookup vh with
    | some (.pair v₀ _) => iprop(∃ a₀, HasShrHoleAddr a_root v_root vh a₀ ∗ ⌜a = a₀.shift v₀.sizeof⌝)
    | _ => iprop(False)
  | .step vh .left, a =>
    iprop(∃ a₀, HasShrHoleAddr a_root v_root vh a₀ ∗ ⌜a = a₀.shift 1⌝)
  | .step vh .right, a =>
    iprop(∃ a₀, HasShrHoleAddr a_root v_root vh a₀ ∗ ⌜a = a₀.shift 1⌝)
  | .step vh .borrowMut, a =>
    match v_root.lookup vh with
    | some (.borrowMut ℓ _) => iprop(ℓ ↦addr a)
    | _ => iprop(False)
  | .step vh .loanShr, a => HasShrHoleAddr a_root v_root vh a
  | .step vh .loc, a => HasShrHoleAddr a_root v_root vh a

instance instTimelessHasShrHoleAddr (a_root : PL.Addr) (v_root : LLBC.Val) :
    (vh : ValHole) → (a : PL.Addr) → BI.Timeless (PROP := IProp GF) (HasShrHoleAddr a_root v_root vh a)
  | .here, _ => by unfold HasShrHoleAddr; infer_instance
  | .step vh .fst, a | .step vh .loanShr, a | .step vh .loc, a =>
    instTimelessHasShrHoleAddr a_root v_root vh a
  | .step vh .snd, _ => by
    dsimp only [HasShrHoleAddr]
    haveI := fun a₀ => instTimelessHasShrHoleAddr a_root v_root vh a₀
    split <;> infer_instance
  | .step vh .left, _ | .step vh .right, _ => by
    dsimp only [HasShrHoleAddr]
    haveI := fun a₀ => instTimelessHasShrHoleAddr a_root v_root vh a₀
    infer_instance
  | .step vh .borrowMut, _ => by
    dsimp only [HasShrHoleAddr]; split <;> infer_instance

instance instPersistentHasShrHoleAddr (a_root : PL.Addr) (v_root : LLBC.Val) :
    (vh : ValHole) → (a : PL.Addr) → BI.Persistent (PROP := IProp GF) (HasShrHoleAddr a_root v_root vh a)
  | .here, _ => by unfold HasShrHoleAddr; infer_instance
  | .step vh .fst, a | .step vh .loanShr, a | .step vh .loc, a =>
    instPersistentHasShrHoleAddr a_root v_root vh a
  | .step vh .snd, _ => by
    dsimp only [HasShrHoleAddr]
    haveI := fun a₀ => instPersistentHasShrHoleAddr a_root v_root vh a₀
    split <;> infer_instance
  | .step vh .left, _ | .step vh .right, _ => by
    dsimp only [HasShrHoleAddr]
    haveI := fun a₀ => instPersistentHasShrHoleAddr a_root v_root vh a₀
    infer_instance
  | .step vh .borrowMut, _ => by
    dsimp only [HasShrHoleAddr]; split <;> infer_instance

theorem hasShrHoleAddr_agree {a_root : PL.Addr} {v_root : LLBC.Val} {vh : ValHole} {a₁ a₂ : PL.Addr} :
    ⊢@{IProp GF} HasShrHoleAddr a_root v_root vh a₁ -∗ HasShrHoleAddr a_root v_root vh a₂ -∗ ⌜a₁ = a₂⌝ := by
  induction vh generalizing a₁ a₂ with
  | here =>
    dsimp only [HasShrHoleAddr]
    iintro %h₁ %h₂; ipureintro; exact h₁.trans h₂.symm
  | step vh δ ih =>
    cases δ with
    | fst | loanShr | loc => exact ih
    | snd =>
      dsimp only [HasShrHoleAddr]
      cases v_root.lookup vh with
      | none => iintro H _; iexfalso; iexact H
      | some u =>
        cases u with
        | pair v₀ v₁ =>
          iintro ⟨%b₁, Hb₁, %ha₁⟩ ⟨%b₂, Hb₂, %ha₂⟩
          icases ih $$ Hb₁ Hb₂ with %hb
          ipureintro; rw [ha₁, ha₂, hb]
        | _ => iintro H _; iexfalso; iexact H
    | left | right =>
      dsimp only [HasShrHoleAddr]
      iintro ⟨%b₁, Hb₁, %ha₁⟩ ⟨%b₂, Hb₂, %ha₂⟩
      icases ih $$ Hb₁ Hb₂ with %hb
      ipureintro; rw [ha₁, ha₂, hb]
    | borrowMut =>
      dsimp only [HasShrHoleAddr]
      cases v_root.lookup vh with
      | none => iintro H _; iexfalso; iexact H
      | some u =>
        cases u with
        | borrowMut ℓ v => exact loanAddrTok_agree_wand
        | _ => iintro H _; iexfalso; iexact H

theorem HasShrHoleAddr.here {a_root : PL.Addr} {v_root : LLBC.Val} :
    ⊢@{IProp GF} HasShrHoleAddr a_root v_root .here a_root := by
  dsimp only [HasShrHoleAddr]; ipureintro; rfl

theorem HasShrHoleAddr.step_fst {a_root a : PL.Addr} {v_root : LLBC.Val} {vh : ValHole} :
    ⊢@{IProp GF} HasShrHoleAddr a_root v_root vh a -∗ HasShrHoleAddr a_root v_root (.step vh .fst) a := by
  dsimp only [HasShrHoleAddr]; iintro $

theorem HasShrHoleAddr.step_snd {a_root a : PL.Addr} {v_root v₀ v₁ : LLBC.Val} {vh : ValHole}
    (hlook : v_root.lookup vh = some (.pair v₀ v₁)) :
    ⊢@{IProp GF} HasShrHoleAddr a_root v_root vh a -∗
      HasShrHoleAddr a_root v_root (.step vh .snd) (a.shift v₀.sizeof) := by
  dsimp only [HasShrHoleAddr]; rw [hlook]
  iintro Hha; iexists a; iframe Hha; ipureintro; rfl

theorem HasShrHoleAddr.step_left {a_root a : PL.Addr} {v_root : LLBC.Val} {vh : ValHole} :
    ⊢@{IProp GF} HasShrHoleAddr a_root v_root vh a -∗
      HasShrHoleAddr a_root v_root (.step vh .left) (a.shift 1) := by
  dsimp only [HasShrHoleAddr]; iintro Hha; iexists a; iframe Hha; ipureintro; rfl

theorem HasShrHoleAddr.step_right {a_root a : PL.Addr} {v_root : LLBC.Val} {vh : ValHole} :
    ⊢@{IProp GF} HasShrHoleAddr a_root v_root vh a -∗
      HasShrHoleAddr a_root v_root (.step vh .right) (a.shift 1) := by
  dsimp only [HasShrHoleAddr]; iintro Hha; iexists a; iframe Hha; ipureintro; rfl

theorem HasShrHoleAddr.step_borrowMut {a_root a : PL.Addr} {v_root v : LLBC.Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v_root.lookup vh = some (.borrowMut ℓ v)) :
    ⊢@{IProp GF} (ℓ ↦addr a) -∗ HasShrHoleAddr a_root v_root (.step vh .borrowMut) a := by
  dsimp only [HasShrHoleAddr]; rw [hlook]; iintro $

/-- Hole focusing on `shrValCells`. -/
theorem shrValCells_lookup_acc {γt : ThreadId} {q : Qp} {a_root : PL.Addr} {v_root u : LLBC.Val} (vh : ValHole)
    (hlook : v_root.lookup vh = some u)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    shrValCells γt q a_root v_root ⊢@{IProp GF}
      ∃ a, HasShrHoleAddr a_root v_root vh a ∗
        shrValCells γt q a u ∗
        (∀ w v_root', ⌜w.sizeof = u.sizeof ∧ v_root.update vh w = some v_root'⌝ -∗
          shrValCells γt q a w -∗ shrValCells γt q a_root v_root') := by
  induction vh generalizing u with
  | here =>
    simp only [Val.lookup, Option.some.injEq] at hlook
    subst hlook
    iintro Hroot
    iexists a_root
    iframe Hroot
    isplit; · iapply HasShrHoleAddr.here
    iintro %w %v_root' ⟨%_, %hupd⟩ Hw
    simp only [Val.update, Option.some.injEq] at hupd
    subst hupd
    iexact Hw
  | step vh δ ih =>
    cases δ with
    | fst =>
      simp only [ValHole.insideSharedValue, ValStep.isShared, Bool.false_or] at hnotShr
      simp only [Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook
      have h_ih := ih hmatch hnotShr
      dsimp only [shrValCells] at h_ih
      iintro Hroot
      icases h_ih $$ Hroot with ⟨%a₀, #Hha₀, ⟨Hu, Hv₁⟩, Hclose⟩
      iexists a₀
      iframe Hu
      isplit; · iapply HasShrHoleAddr.step_fst $$ Hha₀
      iintro %w %v_root' ⟨%hsz, %hupd⟩ Hw
      simp only [Val.update, hmatch] at hupd
      iapply Hclose $$ %(.pair w v₁) %v_root' []
      · ipureintro; exact ⟨by simp [Val.sizeof, hsz], hupd⟩
      · dsimp only [shrValCells]; rw [hsz]; iframe Hw Hv₁
    | snd =>
      simp only [ValHole.insideSharedValue, ValStep.isShared, Bool.false_or] at hnotShr
      simp only [Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook
      have h_ih := ih hmatch hnotShr
      dsimp only [shrValCells] at h_ih
      iintro Hroot
      icases h_ih $$ Hroot with ⟨%a₀, #Hha₀, ⟨Hv₀, Hu⟩, Hclose⟩
      iexists (a₀.shift v₀.sizeof)
      iframe Hu
      isplit; · iapply (HasShrHoleAddr.step_snd hmatch) $$ Hha₀
      iintro %w %v_root' ⟨%hsz, %hupd⟩ Hw
      simp only [Val.update, hmatch] at hupd
      iapply Hclose $$ %(.pair v₀ w) %v_root' []
      · ipureintro; exact ⟨by simp [Val.sizeof, hsz], hupd⟩
      · dsimp only [shrValCells]; iframe Hv₀ Hw
    | left =>
      simp only [ValHole.insideSharedValue, ValStep.isShared, Bool.false_or] at hnotShr
      simp only [Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i v₀ τ₁ hmatch; cases hlook
      have h_ih := ih hmatch hnotShr
      dsimp only [shrValCells] at h_ih
      iintro Hroot
      icases h_ih $$ Hroot with ⟨%a₀, #Hha₀, ⟨Htag, Hu, Hpad⟩, Hclose⟩
      iexists (a₀.shift 1)
      iframe Hu
      isplit; · iapply HasShrHoleAddr.step_left $$ Hha₀
      iintro %w %v_root' ⟨%hsz, %hupd⟩ Hw
      simp only [Val.update, hmatch] at hupd
      iapply Hclose $$ %(.left w τ₁) %v_root' []
      · ipureintro; exact ⟨by simp [Val.sizeof, hsz], hupd⟩
      · dsimp only [shrValCells]; rw [hsz]; iframe Htag Hw Hpad
    | right =>
      simp only [ValHole.insideSharedValue, ValStep.isShared, Bool.false_or] at hnotShr
      simp only [Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i v₀ τ₀ hmatch; cases hlook
      have h_ih := ih hmatch hnotShr
      dsimp only [shrValCells] at h_ih
      iintro Hroot
      icases h_ih $$ Hroot with ⟨%a₀, #Hha₀, ⟨Htag, Hu, Hpad⟩, Hclose⟩
      iexists (a₀.shift 1)
      iframe Hu
      isplit; · iapply HasShrHoleAddr.step_right $$ Hha₀
      iintro %w %v_root' ⟨%hsz, %hupd⟩ Hw
      simp only [Val.update, hmatch] at hupd
      iapply Hclose $$ %(.right w τ₀) %v_root' []
      · ipureintro; exact ⟨by simp [Val.sizeof, hsz], hupd⟩
      · dsimp only [shrValCells]; rw [hsz]; iframe Htag Hw Hpad
    | borrowMut =>
      simp only [ValHole.insideSharedValue, ValStep.isShared, Bool.false_or] at hnotShr
      simp only [Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook
      have h_ih := ih hmatch hnotShr
      dsimp only [shrValCells] at h_ih
      iintro Hroot
      icases h_ih $$ Hroot with ⟨%a₀, #_, ⟨%a', #Htok, Hptr, Hu⟩, Hclose⟩
      iexists a'
      iframe Hu
      isplit; · iapply (HasShrHoleAddr.step_borrowMut hmatch) $$ Htok
      iintro %w %v_root' ⟨%_, %hupd⟩ Hw
      simp only [Val.update, hmatch] at hupd
      iapply Hclose $$ %(.borrowMut ℓ w) %v_root' []
      · ipureintro; exact ⟨rfl, hupd⟩
      · dsimp only [shrValCells]; iexists a'; iframe Htok Hptr Hw
    | loanShr =>
      simp [ValHole.insideSharedValue, ValStep.isShared] at hnotShr
    | loc =>
      simp only [ValHole.insideSharedValue, ValStep.isShared, Bool.false_or] at hnotShr
      simp only [Val.lookup] at hlook; split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook
      have h_ih := ih hmatch hnotShr
      dsimp only [shrValCells] at h_ih
      iintro Hroot
      icases h_ih $$ Hroot with ⟨%_, #_, Hfalse, _⟩
      iexfalso; iexact Hfalse

/-- Read-only hole focusing on `shrValCells`. -/
theorem shrValCells_lookup_self_acc {γt : ThreadId} {q : Qp} {a_root : PL.Addr} {v_root u : LLBC.Val}
    (vh : ValHole) (hlook : v_root.lookup vh = some u)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    shrValCells γt q a_root v_root ⊢@{IProp GF}
      ∃ a, HasShrHoleAddr a_root v_root vh a ∗
        shrValCells γt q a u ∗
        (shrValCells γt q a u -∗ shrValCells γt q a_root v_root) := by
  iintro Hroot
  icases shrValCells_lookup_acc vh hlook hnotShr $$ Hroot with ⟨%a, #Hha, Hu, Hclose⟩
  iexists a
  iframe Hha Hu
  iintro Hu
  iapply Hclose $$ %u %v_root [] Hu
  ipureintro; exact ⟨rfl, Val.update_self_of_lookup hlook⟩

/-- Read-only hole focusing on `shrValCells` at a known `HasShrHoleAddr a_root v_root vh a`. -/
theorem shrValCells_lookup_self_acc_at {γt : ThreadId} {q : Qp} {a_root a : PL.Addr}
    {v_root u : LLBC.Val} (vh : ValHole) (hlook : v_root.lookup vh = some u)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} HasShrHoleAddr a_root v_root vh a -∗
      shrValCells γt q a_root v_root -∗
      shrValCells γt q a u ∗ (shrValCells γt q a u -∗ shrValCells γt q a_root v_root) := by
  iintro #Hha Hroot
  icases shrValCells_lookup_self_acc vh hlook hnotShr $$ Hroot with ⟨%a', #Hha', Hu, Hclose⟩
  icases hasShrHoleAddr_agree $$ Hha Hha' with %heq
  subst heq
  iframe Hu Hclose

/-- Copy accessor on `ownValCells γt a v`: yields flat physical cells `(a ↦slice vs)` along with
    `HasValConcretizes v' vs`, a closing wand back to `ownValCells γt a v`, and `ownValCellsNoAddr γt v'`. -/
theorem ownValCells_copy_acc {γt : ThreadId} {a : PL.Addr} {v v' : LLBC.Val}
    (hcopy : CopyVal v v')
    (hnoShr : v.hasNoLoanShr = Bool.true := by rfl) :
    ownValCells γt a v ⊢@{IProp GF}
      (∃ vs, ⌜vs.length = v.sizeof⌝ ∗ HasValConcretizes v' vs ∗
        (a ↦slice vs) ∗ ((a ↦slice vs) -∗ ownValCells γt a v)) ∗
      ownValCellsNoAddr γt v' := by
  induction hcopy generalizing a with
  | scalar l =>
    dsimp only [ownValCells, ownValCellsNoAddr, HasValConcretizes]
    iintro Hc
    isplitl [Hc]
    · iexists [.lit (PL.compileLit l)]
      rw [(PL.Iris.pointsToSlice_singleton a (.own 1) (.lit (PL.compileLit l))).to_eq]
      iframe Hc
      isplit; · ipureintro; rfl
      isplit; · ipureintro; rfl
      · iintro Hc; iexact Hc
    · itrivial
  | rawPtr bi off =>
    dsimp only [ownValCells, ownValCellsNoAddr, HasValConcretizes]
    iintro Hc
    isplitl [Hc]
    · iexists [.ptr ⟨bi, off⟩]
      rw [(PL.Iris.pointsToSlice_singleton a (.own 1) (.ptr ⟨bi, off⟩)).to_eq]
      iframe Hc
      isplit; · ipureintro; rfl
      isplit; · ipureintro; rfl
      · iintro Hc; iexact Hc
    · itrivial
  | sharedBorrow ℓ =>
    dsimp only [ownValCells, ownValCellsNoAddr, HasValConcretizes]
    iintro ⟨%a', #Htok, Hptr⟩
    isplitl [Hptr]
    · iexists [.ptr a']
      rw [(PL.Iris.pointsToSlice_singleton a (.own 1) (.ptr a')).to_eq]
      iframe Hptr
      isplit; · ipureintro; rfl
      isplit
      · iexists a'; iframe Htok; ipureintro; rfl
      · iintro Hptr; iexists a'; iframe Htok Hptr
    · itrivial
  | ptr _ | loc _ _ =>
    dsimp only [ownValCells]; iintro Hfalse; iexfalso; iexact Hfalse
  | sharedLoan _ =>
    simp [Val.hasNoLoanShr] at hnoShr
  | @sumLeft v₀ v₀' τ₁ hcopy₀ ih =>
    simp only [Val.hasNoLoanShr] at hnoShr
    dsimp only [ownValCells, ownValCellsNoAddr, HasValConcretizes]
    iintro ⟨Htag, Hv, %pad, %hpad, Hpad⟩
    icases ih hnoShr (a := a.shift 1) $$ Hv with ⟨⟨%vs₀, %hlen₀, #Hc₀, Hsl₀, Hclose⟩, Hno⟩
    have hsz₀ : v₀'.sizeof = v₀.sizeof := hcopy₀.sizeof_eq
    isplitr [Hno]
    · iexists (.false :: (vs₀ ++ pad))
      rw [PL.Iris.pointsToSlice_cons, (PL.Iris.pointsToSlice_append (a.shift 1) (.own 1) vs₀ pad).to_eq,
        hlen₀, PL.Addr.shift_shift]
      iframe Htag Hsl₀ Hpad
      isplit
      · ipureintro
        simp only [List.length_cons, List.length_append, hlen₀, hpad, Val.sizeof]
        omega
      isplit
      · iexists vs₀, pad; iframe Hc₀; ipureintro; exact ⟨rfl, by rw [hsz₀, hpad]⟩
      · iintro ⟨Htag, Hsl₀, Hpad⟩
        iframe Htag
        isplitl [Hclose Hsl₀]; · iapply Hclose $$ Hsl₀
        · iexists pad; iframe Hpad; ipureintro; exact hpad
    · iexact Hno
  | @sumRight v₀ v₀' τ₀ hcopy₀ ih =>
    simp only [Val.hasNoLoanShr] at hnoShr
    dsimp only [ownValCells, ownValCellsNoAddr, HasValConcretizes]
    iintro ⟨Htag, Hv, %pad, %hpad, Hpad⟩
    icases ih hnoShr (a := a.shift 1) $$ Hv with ⟨⟨%vs₀, %hlen₀, #Hc₀, Hsl₀, Hclose⟩, Hno⟩
    have hsz₀ : v₀'.sizeof = v₀.sizeof := hcopy₀.sizeof_eq
    isplitr [Hno]
    · iexists (.true :: (vs₀ ++ pad))
      rw [PL.Iris.pointsToSlice_cons, (PL.Iris.pointsToSlice_append (a.shift 1) (.own 1) vs₀ pad).to_eq,
        hlen₀, PL.Addr.shift_shift]
      iframe Htag Hsl₀ Hpad
      isplit
      · ipureintro
        simp only [List.length_cons, List.length_append, hlen₀, hpad, Val.sizeof]
        omega
      isplit
      · iexists vs₀, pad; iframe Hc₀; ipureintro; exact ⟨rfl, by rw [hsz₀, hpad]⟩
      · iintro ⟨Htag, Hsl₀, Hpad⟩
        iframe Htag
        isplitl [Hclose Hsl₀]; · iapply Hclose $$ Hsl₀
        · iexists pad; iframe Hpad; ipureintro; exact hpad
    · iexact Hno
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.hasNoLoanShr, Bool.and_eq_true] at hnoShr
    dsimp only [ownValCells, ownValCellsNoAddr, HasValConcretizes, Val.sizeof]
    iintro ⟨Hv₀, Hv₁⟩
    icases ih₀ hnoShr.1 $$ Hv₀ with ⟨⟨%vs₀, %hlen₀, #Hc₀, Hsl₀, Hclose₀⟩, Hno₀⟩
    icases ih₁ hnoShr.2 $$ Hv₁ with ⟨⟨%vs₁, %hlen₁, #Hc₁, Hsl₁, Hclose₁⟩, Hno₁⟩
    isplitr [Hno₀ Hno₁]
    · iexists (vs₀ ++ vs₁)
      rw [(PL.Iris.pointsToSlice_append a (.own 1) vs₀ vs₁).to_eq, hlen₀]
      iframe Hsl₀ Hsl₁
      isplit; · ipureintro; simp [hlen₀, hlen₁]
      isplit
      · iexists vs₀, vs₁; iframe Hc₀ Hc₁; ipureintro; rfl
      · iintro ⟨Hsl₀, Hsl₁⟩
        isplitl [Hclose₀ Hsl₀]; · iapply Hclose₀ $$ Hsl₀
        · iapply Hclose₁ $$ Hsl₁
    · iframe Hno₀ Hno₁

/-! ### Reorganization Transitions on `ownValCellsOpt` -/

theorem ownValCellsOpt_borrowMut_to_bot {γt : ThreadId}
    {a? : Option PL.Addr} {ℓ : Loan} {v : LLBC.Val} {τ : Ty} (hτ : τ.sizeof = 1) :
    ownValCellsOpt γt a? (.borrowMut ℓ v) ⊢@{IProp GF}
      ownValCellsOpt γt a? (.bot τ) ∗ (ℓ ↦mut[γt] v) := by
  unfold mutLoanTok
  cases a? with
  | none =>
    dsimp only [ownValCellsOpt, ownValCellsNoAddr]
    iintro ⟨%a', #Htok, Hv⟩
    isplit; · itrivial
    · iexists a'; iframe Htok Hv
  | some a =>
    dsimp only [ownValCellsOpt, ownValCells]
    iintro ⟨%a', #Htok, Hptr, Hv⟩
    isplitl [Hptr]
    · iexists [.ptr a']
      rw [(PL.Iris.pointsToSlice_singleton a (.own 1) (.ptr a')).to_eq]
      iframe Hptr; ipureintro; exact hτ.symm
    · iexists a'; iframe Htok Hv

theorem ownValCellsOpt_loanMut_to_val {γt : ThreadId}
    {a? : Option PL.Addr} {ℓ : Loan} {τ : Ty} {v : LLBC.Val} :
    ownValCellsOpt γt a? (.loanMut ℓ τ) ∗ (ℓ ↦mut[γt] v) ⊢@{IProp GF}
      ownValCellsOpt γt a? v := by
  unfold mutLoanTok
  cases a? with
  | none =>
    dsimp only [ownValCellsOpt, ownValCellsNoAddr]
    iintro ⟨Hfalse, _⟩; iexfalso; iexact Hfalse
  | some a =>
    dsimp only [ownValCellsOpt, ownValCells]
    iintro ⟨#Htok₁, %a', #Htok₂, Hv⟩
    icases loanAddrTok_agree_wand $$ Htok₁ Htok₂ with %heq
    subst heq; iexact Hv

theorem ownValCellsOpt_borrowShrRes_to_bot {γt : ThreadId}
    {a? : Option PL.Addr} {ℓ : Loan} {v : LLBC.Val} {τ : Ty}
    (hv : v = .borrowShr ℓ ∨ v = .borrowRes ℓ) (hτ : τ.sizeof = 1) :
    ownValCellsOpt γt a? v ⊢@{IProp GF}
      ownValCellsOpt γt a? (.bot τ) := by
  rcases hv with rfl | rfl <;> cases a? with
  | none =>
    dsimp only [ownValCellsOpt, ownValCellsNoAddr]; iintro _; itrivial
  | some a =>
    dsimp only [ownValCellsOpt, ownValCells]
    iintro ⟨%a', _, Hptr⟩
    iexists [.ptr a']
    rw [(PL.Iris.pointsToSlice_singleton a (.own 1) (.ptr a')).to_eq]
    iframe Hptr; ipureintro; exact hτ.symm

theorem ownValCellsOpt_loanShr_to_val {γt : ThreadId}
    {a? : Option PL.Addr} {ℓ : Loan} {v₀ v : LLBC.Val} :
    ownValCellsOpt γt a? (.loanShr ℓ v₀) ∗ (ℓ ↦mut[γt] v) ⊢@{IProp GF}
      ownValCellsOpt γt a? v := by
  unfold mutLoanTok
  cases a? with
  | none =>
    dsimp only [ownValCellsOpt, ownValCellsNoAddr]
    iintro ⟨Hfalse, _⟩; iexfalso; iexact Hfalse
  | some a =>
    dsimp only [ownValCellsOpt, ownValCells]
    iintro ⟨#Htok₁, %a', #Htok₂, Hv⟩
    icases loanAddrTok_agree_wand $$ Htok₁ Htok₂ with %heq
    subst heq; iexact Hv

theorem ownValCellsOpt_loanShr_to_loanMut {γt : ThreadId}
    {a? : Option PL.Addr} {ℓ : Loan} {v : LLBC.Val} {τ : Ty} :
    ownValCellsOpt γt a? (.loanShr ℓ v) ⊢@{IProp GF}
      ownValCellsOpt γt a? (.loanMut ℓ τ) := by
  cases a? <;> dsimp only [ownValCellsOpt, ownValCells, ownValCellsNoAddr] <;> iintro $

theorem ownValCellsOpt_borrowRes_to_borrowMut {γt : ThreadId}
    {a? : Option PL.Addr} {ℓ : Loan} {v : LLBC.Val} :
    ownValCellsOpt γt a? (.borrowRes ℓ) ∗ (ℓ ↦mut[γt] v) ⊢@{IProp GF}
      ownValCellsOpt γt a? (.borrowMut ℓ v) := by
  unfold mutLoanTok
  cases a? with
  | none =>
    dsimp only [ownValCellsOpt, ownValCellsNoAddr]
    iintro ⟨_, Hmut⟩; iexact Hmut
  | some a =>
    dsimp only [ownValCellsOpt, ownValCells]
    iintro ⟨⟨%a₁, #Htok₁, Hptr⟩, %a₂, #Htok₂, Hv⟩
    icases loanAddrTok_agree_wand $$ Htok₁ Htok₂ with %heq
    subst heq
    iexists a₁; iframe Htok₁ Hptr Hv

theorem ownValCellsOpt_update_loanShr_not_shr {γt : ThreadId} {loc : RtLoc}
    {v_root v_root' v v' : LLBC.Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v_root.lookup vh = some (.loanShr ℓ v))
    (hupd : v_root.update vh (.loanShr ℓ v') = some v_root')
    (hsize : v'.sizeof = v.sizeof)
    (hnotShr : vh.insideSharedValue = Bool.false) :
    ownValCellsOpt γt loc.toAddr? v_root ⊢@{IProp GF} ownValCellsOpt γt loc.toAddr? v_root' := by
  iintro Hroot
  icases ownValCellsOpt_lookup_acc vh hlook hnotShr $$ Hroot with ⟨%a?, _, Hloan, Hclose⟩
  have heq : ownValCellsOpt (GF := GF) γt a? (.loanShr ℓ v) =
      ownValCellsOpt γt a? (.loanShr ℓ v') := by
    cases a? <;> rfl
  ihave Hloan' := (BIBase.BiEntails.of_eq heq) $$ Hloan
  iapply Hclose $$ %(.loanShr ℓ v') %v_root' [] Hloan'
  ipureintro; exact ⟨hsize, hupd⟩

theorem ownValCellsOpt_update_insideSharedValue {γt : ThreadId} {loc : RtLoc}
    {v_root v_root' u w : LLBC.Val} {vh : ValHole}
    (hlook : v_root.lookup vh = some u)
    (hupd : v_root.update vh w = some v_root')
    (hsize : w.sizeof = u.sizeof)
    (hinShr : vh.insideSharedValue = Bool.true) :
    ownValCellsOpt γt loc.toAddr? v_root ⊢@{IProp GF} ownValCellsOpt γt loc.toAddr? v_root' := by
  induction vh generalizing u w v_root' with
  | here => simp [ValHole.insideSharedValue] at hinShr
  | step vh₁ δ ih =>
    cases h₁ : vh₁.insideSharedValue with
    | true =>
      cases δ <;> simp only [Val.lookup] at hlook <;> simp only [Val.update] at hupd <;>
        split at hlook <;> try contradiction
      all_goals
        rename_i hmatch
        cases hlook; rw [hmatch] at hupd
        exact ih hmatch hupd (by simp [Val.sizeof, hsize]) h₁
    | false =>
      simp only [ValHole.insideSharedValue, h₁, Bool.or_false] at hinShr
      cases δ <;> simp [ValStep.isShared] at hinShr
      simp only [Val.lookup] at hlook; simp only [Val.update] at hupd
      split at hlook <;> try contradiction
      rename_i ℓ₀ u₀ hmatch
      cases hlook; rw [hmatch] at hupd
      exact ownValCellsOpt_update_loanShr_not_shr hmatch hupd hsize h₁

theorem ownValCellsOpt_update_loanShr {γt : ThreadId} {loc : RtLoc}
    {v_root v_root' v v' : LLBC.Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v_root.lookup vh = some (.loanShr ℓ v))
    (hupd : v_root.update vh (.loanShr ℓ v') = some v_root')
    (hsize : v'.sizeof = v.sizeof) :
    ownValCellsOpt γt loc.toAddr? v_root ⊢@{IProp GF} ownValCellsOpt γt loc.toAddr? v_root' := by
  cases h : vh.insideSharedValue with
  | false => exact ownValCellsOpt_update_loanShr_not_shr hlook hupd hsize h
  | true => exact ownValCellsOpt_update_insideSharedValue hlook hupd hsize h

end HoleFocusing

/-! ## Section 9: Per-Thread Resources, `ownStateCells`, `LLBCThread`, `LUpd`, & Checkout/Checkin -/

section PerThread

variable {hlc : HasLC} {GF : BundledGFunctors} [B : LLBCGS hlc GF]

local instance instInvGS_perThread : InvGS_gen hlc GF := B.invGS
local instance instGhostMapG_perThread : GhostMapG GF RtLoc LLBC.Val RtStateF := B.loc_pre
local instance instNaInvG_perThread : NaInvG GF := B.naCInvG.toNaInvG

/-- **Per-thread high-level location points-to** `loc ↦llbc[γt]{dq} v`. -/
def pointsToLoc (γt : ThreadId) (loc : RtLoc) (dq : DFrac) (v : LLBC.Val) : IProp GF :=
  γt.locName ↪◯MAP[loc]{dq} v

notation:50 loc:50 " ↦llbc[" γt "]{" dq "} " v:50 => pointsToLoc γt loc dq v
notation:50 loc:50 " ↦llbc[" γt "] " v:50 => pointsToLoc γt loc (DFrac.own 1) v

/-- **Per-thread variable block points-to** `bi ↦var[γt]{dq} v`. -/
def pointsToVar (γt : ThreadId) (bi : PL.BlockId) (dq : DFrac) (v : LLBC.Val) : IProp GF :=
  pointsToLoc γt (.block bi) dq v

notation:50 bi:50 " ↦var[" γt "]{" dq "} " v:50 => pointsToVar γt bi dq v
notation:50 bi:50 " ↦var[" γt "] " v:50 => pointsToVar γt bi (DFrac.own 1) v

/-- **Per-thread anonymous variable points-to** `u ↦anon[γt]{dq} v`. -/
def pointsToAnon (γt : ThreadId) (u : LLBC.Unnamed) (dq : DFrac) (v : LLBC.Val) : IProp GF :=
  pointsToLoc γt (.anon u) dq v

notation:50 u:50 " ↦anon[" γt "]{" dq "} " v:50 => pointsToAnon γt u dq v
notation:50 u:50 " ↦anon[" γt "] " v:50 => pointsToAnon γt u (DFrac.own 1) v

/-- **Persistent `LLBC` function points-to** `f ↦llbc_fn fd`. -/
def pointsToLLBCFn (f : LLBC.FunName) (fd : LLBC.FunDecl) : IProp GF :=
  PL.Iris.pointsToFn f (PL.compileFunDecl fd)

notation:50 f:50 " ↦llbc_fn " fd:50 => pointsToLLBCFn f fd

instance instTimelessPointsToLoc (γt : ThreadId) (loc : RtLoc) (dq : DFrac) (v : LLBC.Val) :
    BI.Timeless (PROP := IProp GF) (loc ↦llbc[γt]{dq} v) := by
  unfold pointsToLoc; infer_instance

instance instPersistentPointsToLocDiscard (γt : ThreadId) (loc : RtLoc) (v : LLBC.Val) :
    BI.Persistent (PROP := IProp GF) (loc ↦llbc[γt]{.discard} v) := by
  unfold pointsToLoc; infer_instance

instance instFractionalPointsToLoc (γt : ThreadId) (loc : RtLoc) (v : LLBC.Val) :
    Fractional (PROP := IProp GF) (fun q => loc ↦llbc[γt]{.own q} v) :=
  inferInstanceAs (Fractional (fun q => γt.locName ↪◯MAP[loc]{.own q} v))

instance instAsFractionalPointsToLoc (γt : ThreadId) (loc : RtLoc) (v : LLBC.Val) (q : Qp) :
    AsFractional (PROP := IProp GF) (loc ↦llbc[γt]{.own q} v) ioΦ
      (fun q => loc ↦llbc[γt]{.own q} v) ioq q :=
  inferInstanceAs
    (AsFractional (γt.locName ↪◯MAP[loc]{.own q} v) ioΦ
      (fun q => γt.locName ↪◯MAP[loc]{.own q} v) ioq q)

instance (priority := high) instFramePointsToLoc (p : Bool) (γt : ThreadId) (loc : RtLoc)
    (v : LLBC.Val) (q₁ q₂ r : Qp) [FrameFractionalQp q₁ q₂ r] :
    Frame (PROP := IProp GF) p (loc ↦llbc[γt]{.own q₁} v) (loc ↦llbc[γt]{.own q₂} v)
      (loc ↦llbc[γt]{.own r} v) :=
  frame_fractional (fun q => loc ↦llbc[γt]{.own q} v) q₁ q₂ r

theorem pointsToLoc_ne {γt : ThreadId} {loc₁ loc₂ : RtLoc} {dq : DFrac} {v₁ v₂ : LLBC.Val} :
    ⊢@{IProp GF} (loc₁ ↦llbc[γt] v₁) -∗ (loc₂ ↦llbc[γt]{dq} v₂) -∗ ⌜loc₁ ≠ loc₂⌝ := by
  unfold pointsToLoc; iapply ghost_map_elem_ne

theorem pointsToLoc_lookup {γt : ThreadId} {Ω : RtStateLLBC} {loc : RtLoc} {dq : DFrac}
    {v : LLBC.Val} :
    ⊢@{IProp GF} (γt.locName ↪●MAP Ω) -∗ (loc ↦llbc[γt]{dq} v) -∗ ⌜Ω loc = some v⌝ := by
  unfold pointsToLoc RtStateLLBC.get?
  iapply ghost_map_lookup

instance instTimelessPointsToVar (γt : ThreadId) (bi : PL.BlockId) (dq : DFrac) (v : LLBC.Val) :
    BI.Timeless (PROP := IProp GF) (bi ↦var[γt]{dq} v) := by
  unfold pointsToVar; infer_instance

instance instPersistentPointsToVarDiscard (γt : ThreadId) (bi : PL.BlockId) (v : LLBC.Val) :
    BI.Persistent (PROP := IProp GF) (bi ↦var[γt]{.discard} v) := by
  unfold pointsToVar; infer_instance

instance instFractionalPointsToVar (γt : ThreadId) (bi : PL.BlockId) (v : LLBC.Val) :
    Fractional (PROP := IProp GF) (fun q => bi ↦var[γt]{.own q} v) :=
  inferInstanceAs (Fractional (fun q => (RtLoc.block bi) ↦llbc[γt]{.own q} v))

instance instAsFractionalPointsToVar (γt : ThreadId) (bi : PL.BlockId) (v : LLBC.Val) (q : Qp) :
    AsFractional (PROP := IProp GF) (bi ↦var[γt]{.own q} v) ioΦ
      (fun q => bi ↦var[γt]{.own q} v) ioq q :=
  inferInstanceAs
    (AsFractional ((RtLoc.block bi) ↦llbc[γt]{.own q} v) ioΦ
      (fun q => (RtLoc.block bi) ↦llbc[γt]{.own q} v) ioq q)

instance (priority := high) instFramePointsToVar (p : Bool) (γt : ThreadId) (bi : PL.BlockId)
    (v : LLBC.Val) (q₁ q₂ r : Qp) [FrameFractionalQp q₁ q₂ r] :
    Frame (PROP := IProp GF) p (bi ↦var[γt]{.own q₁} v) (bi ↦var[γt]{.own q₂} v)
      (bi ↦var[γt]{.own r} v) :=
  frame_fractional (fun q => bi ↦var[γt]{.own q} v) q₁ q₂ r

instance instTimelessPointsToAnon (γt : ThreadId) (u : LLBC.Unnamed) (dq : DFrac) (v : LLBC.Val) :
    BI.Timeless (PROP := IProp GF) (u ↦anon[γt]{dq} v) := by
  unfold pointsToAnon; infer_instance

instance instPersistentPointsToAnonDiscard (γt : ThreadId) (u : LLBC.Unnamed) (v : LLBC.Val) :
    BI.Persistent (PROP := IProp GF) (u ↦anon[γt]{.discard} v) := by
  unfold pointsToAnon; infer_instance

instance instFractionalPointsToAnon (γt : ThreadId) (u : LLBC.Unnamed) (v : LLBC.Val) :
    Fractional (PROP := IProp GF) (fun q => u ↦anon[γt]{.own q} v) :=
  inferInstanceAs (Fractional (fun q => (RtLoc.anon u) ↦llbc[γt]{.own q} v))

instance instAsFractionalPointsToAnon (γt : ThreadId) (u : LLBC.Unnamed) (v : LLBC.Val) (q : Qp) :
    AsFractional (PROP := IProp GF) (u ↦anon[γt]{.own q} v) ioΦ
      (fun q => u ↦anon[γt]{.own q} v) ioq q :=
  inferInstanceAs
    (AsFractional ((RtLoc.anon u) ↦llbc[γt]{.own q} v) ioΦ
      (fun q => (RtLoc.anon u) ↦llbc[γt]{.own q} v) ioq q)

instance (priority := high) instFramePointsToAnon (p : Bool) (γt : ThreadId) (u : LLBC.Unnamed)
    (v : LLBC.Val) (q₁ q₂ r : Qp) [FrameFractionalQp q₁ q₂ r] :
    Frame (PROP := IProp GF) p (u ↦anon[γt]{.own q₁} v) (u ↦anon[γt]{.own q₂} v)
      (u ↦anon[γt]{.own r} v) :=
  frame_fractional (fun q => u ↦anon[γt]{.own q} v) q₁ q₂ r

instance instTimelessPointsToLLBCFn (f : LLBC.FunName) (fd : LLBC.FunDecl) :
    BI.Timeless (PROP := IProp GF) (f ↦llbc_fn fd) := by
  unfold pointsToLLBCFn; infer_instance

instance instPersistentPointsToLLBCFn (f : LLBC.FunName) (fd : LLBC.FunDecl) :
    BI.Persistent (PROP := IProp GF) (f ↦llbc_fn fd) := by
  unfold pointsToLLBCFn; infer_instance

/-- **Persistent `LLBC` program function-table ownership** `ownLLBCProg prog`. -/
def ownLLBCProg (prog : LLBC.Prog) : IProp GF :=
  [∗map] f ↦ fd ∈ PL.Iris.Prog.toFnEnv (PL.compileProg prog), (f ↦fn fd)

instance instTimelessOwnLLBCProg (prog : LLBC.Prog) :
    BI.Timeless (PROP := IProp GF) (ownLLBCProg prog) := by
  unfold ownLLBCProg; infer_instance

instance instPersistentOwnLLBCProg (prog : LLBC.Prog) :
    BI.Persistent (PROP := IProp GF) (ownLLBCProg prog) := by
  unfold ownLLBCProg; infer_instance

theorem ownLLBCProg_lookup {prog : LLBC.Prog} {f : FunName} {fd : LLBC.FunDecl}
    (hfind : prog.findFun? f = some fd) :
    ownLLBCProg prog ⊢@{IProp GF} (f ↦llbc_fn fd) := by
  have hget :
      Iris.Std.PartialMap.get? (M := PL.Iris.FnEnvF)
        (PL.Iris.Prog.toFnEnv (PL.compileProg prog)) f =
      some (PL.compileFunDecl fd) := by
    rw [PL.Iris.Prog.get?_toFnEnv, PL.compileProg_findFun?, hfind]
    rfl
  unfold ownLLBCProg pointsToLLBCFn
  exact BigSepM.bigSepM_lookup (M := PL.Iris.FnEnvF) hget

instance instTimelessOwnBlocks :
    (bvs : List (PL.BlockId × PL.PLVal)) → BI.Timeless (PROP := IProp GF) (PL.Iris.ownBlocks bvs)
  | [] => by unfold PL.Iris.ownBlocks; infer_instance
  | (bi, vs) :: rest => by
    simp only [PL.Iris.ownBlocks_cons]
    haveI := instTimelessOwnBlocks rest
    infer_instance

/-- Block-size ownership for `loc : RtLoc` (`bi ↦sz sz` for `.block bi`, `True` for `.anon u`). -/
def locSizeTok (loc : RtLoc) (sz : Nat) : IProp GF :=
  match loc with
  | .block bi => iprop(bi ↦sz sz)
  | .anon _ => iprop(True)

instance instTimelessLocSizeTok (loc : RtLoc) (sz : Nat) :
    BI.Timeless (PROP := IProp GF) (locSizeTok loc sz) := by
  cases loc <;> unfold locSizeTok <;> infer_instance

/-- Per-location spatial resource owned inside `LLBCThread γt`. -/
def locCells (γt : ThreadId) (loc : RtLoc) (v : LLBC.Val) : IProp GF :=
  iprop(locSizeTok loc v.sizeof ∗ ownValCellsOpt γt loc.toAddr? v)

instance instTimelessLocCells (γt : ThreadId) (loc : RtLoc) (v : LLBC.Val) :
    BI.Timeless (PROP := IProp GF) (locCells γt loc v) := by
  unfold locCells; infer_instance

/-- Separating conjunction of `locCells γt loc v` over all `(loc, v) ∈ Ω`. -/
def ownStateCells (γt : ThreadId) (Ω : RtStateLLBC) : IProp GF :=
  [∗map] loc ↦ v ∈ Ω, locCells γt loc v

instance instTimelessOwnStateCells (γt : ThreadId) (Ω : RtStateLLBC) :
    BI.Timeless (PROP := IProp GF) (ownStateCells γt Ω) := by
  unfold ownStateCells; infer_instance

@[simp]
theorem ownStateCells_empty (γt : ThreadId) :
    (ownStateCells γt RtStateLLBC.empty : IProp GF) ⊣⊢ emp := by
  unfold ownStateCells RtStateLLBC.empty
  exact BigSepM.bigSepM_empty (PROP := IProp GF) (M := RtStateF)

theorem ownStateCells_insert {γt : ThreadId} {Ω : RtStateLLBC}
    {loc : RtLoc} {v : LLBC.Val} (hnone : Ω loc = none) :
    ownStateCells γt (Ω.set loc v) ⊣⊢@{IProp GF}
      locCells γt loc v ∗ ownStateCells γt Ω :=
  BigSepM.bigSepM_insert (M := RtStateF) hnone

theorem ownStateCells_delete {γt : ThreadId} {Ω : RtStateLLBC}
    {loc : RtLoc} {v : LLBC.Val} (hsome : Ω loc = some v) :
    ownStateCells γt Ω ⊣⊢@{IProp GF}
      locCells γt loc v ∗ ownStateCells γt (Ω.erase loc) :=
  BigSepM.bigSepM_delete (M := RtStateF) hsome

theorem ownStateCells_lookup_acc {γt : ThreadId} {Ω : RtStateLLBC}
    {loc : RtLoc} {v : LLBC.Val} (hsome : Ω loc = some v) :
    ownStateCells γt Ω ⊢@{IProp GF}
      locCells γt loc v ∗ (locCells γt loc v -∗ ownStateCells γt Ω) :=
  (BigSepM.bigSepM_lookup_acc (M := RtStateF) hsome).1

theorem ownStateCells_insert_acc {γt : ThreadId} {Ω : RtStateLLBC}
    {loc : RtLoc} {v : LLBC.Val} (hsome : Ω loc = some v) :
    ownStateCells γt Ω ⊢@{IProp GF}
      locCells γt loc v ∗ (∀ v', locCells γt loc v' -∗ ownStateCells γt (Ω.set loc v')) :=
  BigSepM.bigSepM_insert_acc (M := RtStateF) hsome

theorem ownStateCells_insert_acc₂ {γt : ThreadId} {Ω : RtStateLLBC}
    {loc₁ loc₂ : RtLoc} {v₁ v₂ : LLBC.Val}
    (hne : loc₁ ≠ loc₂) (h₁ : Ω loc₁ = some v₁) (h₂ : Ω loc₂ = some v₂) :
    ownStateCells γt Ω ⊢@{IProp GF}
      locCells γt loc₁ v₁ ∗ locCells γt loc₂ v₂ ∗
      (∀ v₁' v₂', locCells γt loc₁ v₁' -∗ locCells γt loc₂ v₂' -∗
        ownStateCells γt ((Ω.set loc₁ v₁').set loc₂ v₂')) := by
  iintro HΩ
  icases (ownStateCells_delete h₂).mp $$ HΩ with ⟨H₂, Hdel₂⟩
  have h₁_del : (Ω.erase loc₂) loc₁ = some v₁ := by
    rw [RtStateLLBC.erase_ne Ω hne, h₁]
  icases ownStateCells_insert_acc h₁_del $$ Hdel₂ with ⟨H₁, Hclose₁⟩
  iframe H₁ H₂
  iintro %v₁' %v₂' H₁' H₂'
  have hmap_eq : (Ω.erase loc₂).set loc₁ v₁' = (Ω.set loc₁ v₁').erase loc₂ := by
    ext loc
    simp only [RtStateLLBC.set_apply, RtStateLLBC.erase_apply]
    by_cases hA : loc = loc₁ <;> by_cases hB : loc = loc₂ <;> simp_all
  have h_ins_del :
      locCells γt loc₂ v₂' ∗ ownStateCells γt ((Ω.erase loc₂).set loc₁ v₁') ⊢@{IProp GF}
        ownStateCells γt ((Ω.set loc₁ v₁').set loc₂ v₂') := by
    rw [hmap_eq]
    exact (BigSepM.bigSepM_insert_delete (M := RtStateF)
      (Φ := locCells (GF := GF) γt) (m := Ω.set loc₁ v₁') (i := loc₂) (x := v₂')).mpr
  iapply h_ins_del
  iframe H₂'
  iapply Hclose₁ $$ %v₁' H₁'

theorem ownStateCells_valCellsOpt_lookup_acc {γt : ThreadId} {Ω : RtStateLLBC}
    {loc : RtLoc} {v_loc : Val} (hget : Ω loc = some v_loc) :
    ⊢@{IProp GF} ownStateCells γt Ω -∗
      locSizeTok loc v_loc.sizeof ∗
      ownValCellsOpt γt loc.toAddr? v_loc ∗
      (locSizeTok loc v_loc.sizeof -∗ ownValCellsOpt γt loc.toAddr? v_loc -∗ ownStateCells γt Ω) := by
  have h := ownStateCells_lookup_acc (GF := GF) (γt := γt) hget
  unfold locCells at h
  iintro Hcells
  icases h $$ Hcells with ⟨⟨Hsz, Hv⟩, Hclose⟩
  iframe Hsz Hv
  iintro Hsz Hv
  iapply Hclose
  iframe Hsz Hv

/-- Thread-local authority resource `LLBCThread γt`:
    owns the per-thread `RtStateLLBC` ghost map, all location cells `ownStateCells γt Ω`,
    and the full non-atomic invariant pool `NonAtomicInvariant.own γt.naPool ⊤`. -/
def LLBCThread (γt : ThreadId) : IProp GF :=
  iprop(∃ (Ω : RtStateLLBC),
    ⌜∀ loc v, Ω loc = some v → v.isLLBC = Bool.true⌝ ∗
    (γt.locName ↪●MAP Ω) ∗
    ownStateCells γt Ω ∗
    NonAtomicInvariant.own γt.naPool ⊤)

instance instTimelessLLBCThread (γt : ThreadId) :
    BI.Timeless (PROP := IProp GF) (LLBCThread γt) := by
  unfold LLBCThread; infer_instance

/-- Thread-local fancy update modality `LUpd γt E P` threading `LLBCThread γt` linearly. -/
def LUpd (γt : ThreadId) (E : CoPset) (P : IProp GF) : IProp GF :=
  iprop(LLBCThread γt -∗ |={E}=> (LLBCThread γt ∗ P))

theorem LUpd_intro {γt : ThreadId} {E : CoPset} {P : IProp GF} :
    P ⊢@{IProp GF} LUpd γt E P := by
  unfold LUpd
  iintro HP Hth
  imodintro
  iframe Hth HP

theorem LUpd_mono {γt : ThreadId} {E : CoPset} {P Q : IProp GF} :
    ⊢@{IProp GF} (P -∗ Q) -∗ LUpd γt E P -∗ LUpd γt E Q := by
  unfold LUpd
  iintro HPQ Hlup Hth
  imod Hlup $$ Hth with ⟨Hth, HP⟩
  imodintro
  iframe Hth
  iapply HPQ $$ HP

theorem LUpd_bind {γt : ThreadId} {E : CoPset} {P Q : IProp GF} :
    ⊢@{IProp GF} LUpd γt E P -∗ (P -∗ LUpd γt E Q) -∗ LUpd γt E Q := by
  unfold LUpd
  iintro Hp Hpq Hth
  imod Hp $$ Hth with ⟨Hth, HP⟩
  ihave Hq := Hpq $$ HP
  iapply Hq $$ Hth

theorem fupd_LUpd {γt : ThreadId} {E : CoPset} {P : IProp GF} :
    (|={E}=> P) ⊢@{IProp GF} LUpd γt E P := by
  unfold LUpd
  iintro HP Hth
  imod HP with HP
  imodintro
  iframe Hth HP

theorem LUpd_frame_l {γt : ThreadId} {E : CoPset} {R P : IProp GF} :
    R ∗ LUpd γt E P ⊢@{IProp GF} LUpd γt E iprop(R ∗ P) := by
  unfold LUpd
  iintro ⟨HR, Hlup⟩ Hth
  imod Hlup $$ Hth with ⟨Hth, HP⟩
  imodintro
  iframe Hth HR HP

theorem LUpd_frame_r {γt : ThreadId} {E : CoPset} {P R : IProp GF} :
    LUpd γt E P ∗ R ⊢@{IProp GF} LUpd γt E iprop(P ∗ R) := by
  unfold LUpd
  iintro ⟨Hlup, HR⟩ Hth
  imod Hlup $$ Hth with ⟨Hth, HP⟩
  imodintro
  iframe Hth HP HR

/-! ### Thread Allocation, Check-Out/Check-In, and Unpack/Pack Rules -/

/-- Allocate a fresh thread handle `γt : ThreadId` with an empty `LLBCThread γt`. -/
theorem llbcThread_alloc_empty :
    ⊢@{IProp GF} |==> ∃ γt : ThreadId, LLBCThread γt := by
  imod ghost_map_alloc_empty (K := RtLoc) (V := LLBC.Val) (H := RtStateF) with ⟨%γloc, Hloc⟩
  imod NonAtomicInvariant.alloc with ⟨%p, Hna⟩
  imodintro
  iexists ⟨γloc, p⟩
  unfold LLBCThread
  iexists RtStateLLBC.empty
  rw [(ownStateCells_empty ⟨γloc, p⟩).to_eq]
  dsimp only [RtStateLLBC.empty]
  iframe Hloc Hna
  ipureintro
  intro _ _ h
  simp at h

/-- Helper: construct a dummy `Ty` with `sizeof = sz` whenever `1 ≤ sz`. -/
def dummyTyOfSize (sz : Nat) : Ty :=
  .mkAdt "" [] sz .unit { isFreeze := Bool.true, isSend := Bool.true, isSync := Bool.true }

@[simp]
theorem sizeof_dummyTyOfSize {sz : Nat} (hpos : 1 ≤ sz) :
    (dummyTyOfSize sz).sizeof = sz := by
  simp only [dummyTyOfSize, Ty.mkAdt, Ty.sizeof, AdtSpec.sizeof]
  omega

/-- Check out a place `(loc, vh)` from `LLBCThread γt` with explicit loan type `τ` (`τ.sizeof = u.sizeof`),
    replacing `u` at `(loc, vh)` with `.loanMut ℓ τ` and returning `(ℓ ↦addr a) ∗ ownValCells γt a u`. -/
theorem llbcThread_checkout_place_ty {γt : ThreadId} {loc : RtLoc} {v_loc u : LLBC.Val}
    {vh : ValHole} {a : PL.Addr} {τ : Ty}
    (hlook : v_loc.lookup vh = some u)
    (hsz : τ.sizeof = u.sizeof := by rfl)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBCThread γt -∗ HasHoleAddr loc v_loc vh a -∗ (loc ↦llbc[γt] v_loc) ==∗
      LLBCThread γt ∗
      ∃ (ℓ : LLBC.Loan) (v_loc' : LLBC.Val),
        ⌜v_loc.update vh (.loanMut ℓ τ) = some v_loc'⌝ ∗
        (loc ↦llbc[γt] v_loc') ∗
        (ℓ ↦addr a) ∗
        ownValCells γt a u := by
  unfold LLBCThread pointsToLoc
  iintro ⟨%Ω, %hwf, Hloc, Hcells, Hna⟩ #Hha Hpt
  icases ghost_map_lookup $$ Hloc Hpt with %hget
  imod loanAddrTok_alloc a with ⟨%ℓ, #Htok⟩
  obtain ⟨v_loc', hupd, _⟩ := Val.update_lookup_self v_loc vh hlook (.loanMut ℓ τ)
  have hsz_loc' : v_loc'.sizeof = v_loc.sizeof := by
    refine Val.update_sizeof_eq hlook hupd ?_
    simp [Val.sizeof, hsz]
  have hisLLBC_loc : v_loc.isLLBC = Bool.true := hwf loc v_loc hget
  have hisLLBC_loc' : v_loc'.isLLBC = Bool.true := Val.update_isLLBC hisLLBC_loc rfl hupd
  imod ghost_map_update v_loc' $$ Hloc Hpt with ⟨Hloc', Hpt'⟩
  have hacc := ownStateCells_insert_acc (GF := GF) (γt := γt) hget
  unfold locCells at hacc
  icases hacc $$ Hcells with ⟨⟨Hsz_tok, Hv_root⟩, Hclose_s⟩
  icases ownValCellsOpt_lookup_addr_acc vh hlook hnotShr $$ Hha Hv_root with ⟨Hu, Hclose_v⟩
  imodintro
  isplitr [Hpt' Hu]
  · iexists (Ω.set loc v_loc')
    iframe Hna
    isplit
    · ipureintro
      intro loc' v' hloc'
      simp only [RtStateLLBC.set_apply] at hloc'
      by_cases h : loc' = loc
      · subst h; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hloc'
        subst hloc'; exact hisLLBC_loc'
      · simp only [beq_false_of_ne h] at hloc'
        exact hwf loc' v' hloc'
    isplitl [Hloc']
    · dsimp only [RtStateLLBC.set]; iexact Hloc'
    · iapply Hclose_s $$ %v_loc'
      rw [hsz_loc']
      iframe Hsz_tok
      iapply Hclose_v $$ %(.loanMut ℓ τ) %v_loc' []
      · ipureintro; exact ⟨hsz, hupd⟩
      · dsimp only [ownValCells]; iexact Htok
  · iexists ℓ, v_loc'
    iframe Hpt' Htok Hu
    ipureintro; exact hupd

/-- Check out a place `(loc, vh)` from `LLBCThread γt`, replacing `u` at `(loc, vh)` with
    a fresh `.loanMut ℓ τ` (`τ.sizeof = u.sizeof`) and returning `(ℓ ↦addr a) ∗ ownValCells γt a u`. -/
theorem llbcThread_checkout_place {γt : ThreadId} {loc : RtLoc} {v_loc u : LLBC.Val}
    {vh : ValHole} {a : PL.Addr}
    (hlook : v_loc.lookup vh = some u)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBCThread γt -∗ HasHoleAddr loc v_loc vh a -∗ (loc ↦llbc[γt] v_loc) ==∗
      LLBCThread γt ∗
      ∃ (ℓ : LLBC.Loan) (τ : Ty) (v_loc' : LLBC.Val),
        ⌜τ.sizeof = u.sizeof ∧ v_loc.update vh (.loanMut ℓ τ) = some v_loc'⌝ ∗
        (loc ↦llbc[γt] v_loc') ∗
        (ℓ ↦addr a) ∗
        ownValCells γt a u := by
  have hsz : (dummyTyOfSize u.sizeof).sizeof = u.sizeof := sizeof_dummyTyOfSize u.sizeof_pos
  iintro Hth #Hha Hpt
  imod llbcThread_checkout_place_ty hlook hsz hnotShr $$ Hth Hha Hpt
    with ⟨Hth', %ℓ, %v_loc', %hupd, Hpt', #Htok, Hu⟩
  imodintro
  iframe Hth'
  iexists ℓ, (dummyTyOfSize u.sizeof), v_loc'
  iframe Hpt' Htok Hu
  ipureintro; exact ⟨hsz, hupd⟩

/-- Check in `ownValCells γt a w` back into a `.loanMut ℓ τ` hole `(loc, vh)` inside `LLBCThread γt`. -/
theorem llbcThread_checkin_place {γt : ThreadId} {loc : RtLoc} {v_loc w : LLBC.Val}
    {vh : ValHole} {ℓ : LLBC.Loan} {τ : Ty} {a : PL.Addr}
    (hlook : v_loc.lookup vh = some (.loanMut ℓ τ))
    (hsz : w.sizeof = τ.sizeof := by rfl)
    (hisLLBC : w.isLLBC = Bool.true := by rfl)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBCThread γt -∗ (loc ↦llbc[γt] v_loc) -∗ (ℓ ↦addr a) -∗ ownValCells γt a w ==∗
      LLBCThread γt ∗
      ∃ v_loc' : LLBC.Val,
        ⌜v_loc.update vh w = some v_loc'⌝ ∗ (loc ↦llbc[γt] v_loc') := by
  unfold LLBCThread pointsToLoc
  iintro ⟨%Ω, %hwf, Hloc, Hcells, Hna⟩ Hpt #Htok Hw
  icases ghost_map_lookup $$ Hloc Hpt with %hget
  obtain ⟨v_loc', hupd, _⟩ := Val.update_lookup_self v_loc vh hlook w
  have hsz_loc' : v_loc'.sizeof = v_loc.sizeof := by
    refine Val.update_sizeof_eq hlook hupd ?_
    simp [Val.sizeof, hsz]
  have hisLLBC_loc : v_loc.isLLBC = Bool.true := hwf loc v_loc hget
  have hisLLBC_loc' : v_loc'.isLLBC = Bool.true := Val.update_isLLBC hisLLBC_loc hisLLBC hupd
  imod ghost_map_update v_loc' $$ Hloc Hpt with ⟨Hloc', Hpt'⟩
  have hacc := ownStateCells_insert_acc (GF := GF) (γt := γt) hget
  unfold locCells at hacc
  icases hacc $$ Hcells with ⟨⟨Hsz_tok, Hv_root⟩, Hclose_s⟩
  icases ownValCellsOpt_lookup_acc vh hlook hnotShr $$ Hv_root with ⟨%a?, _, Hloan, Hclose_v⟩
  cases a? with
  | none =>
    ieval (dsimp only [ownValCellsOpt, ownValCellsNoAddr]) at Hloan
    iexfalso; iexact Hloan
  | some a' =>
    ieval (dsimp only [ownValCellsOpt, ownValCells]) at Hloan
    icases loanAddrTok_agree_wand $$ Htok Hloan with %heq
    subst heq
    imodintro
    isplitr [Hpt']
    · iexists (Ω.set loc v_loc')
      iframe Hna
      isplit
      · ipureintro
        intro loc' v' hloc'
        simp only [RtStateLLBC.set_apply] at hloc'
        by_cases h : loc' = loc
        · subst h; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hloc'
          subst hloc'; exact hisLLBC_loc'
        · simp only [beq_false_of_ne h] at hloc'
          exact hwf loc' v' hloc'
      isplitl [Hloc']
      · dsimp only [RtStateLLBC.set]; iexact Hloc'
      · iapply Hclose_s $$ %v_loc'
        rw [hsz_loc']
        iframe Hsz_tok
        iapply Hclose_v $$ %w %v_loc' []
        · ipureintro; exact ⟨by simp [Val.sizeof, hsz], hupd⟩
        · dsimp only [ownValCellsOpt]; iexact Hw
    · iexists v_loc'; iframe Hpt'; ipureintro; exact hupd

/-- Check in a detached mutable loan token `ℓ ↦mut[γt] w` back into `(loc, vh)`. -/
theorem llbcThread_checkin_place_mut {γt : ThreadId} {loc : RtLoc} {v_loc w : LLBC.Val}
    {vh : ValHole} {ℓ : LLBC.Loan} {τ : Ty}
    (hlook : v_loc.lookup vh = some (.loanMut ℓ τ))
    (hsz : w.sizeof = τ.sizeof := by rfl)
    (hisLLBC : w.isLLBC = Bool.true := by rfl)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBCThread γt -∗ (loc ↦llbc[γt] v_loc) -∗ (ℓ ↦mut[γt] w) ==∗
      LLBCThread γt ∗
      ∃ v_loc' : LLBC.Val,
        ⌜v_loc.update vh w = some v_loc'⌝ ∗ (loc ↦llbc[γt] v_loc') := by
  unfold mutLoanTok
  iintro Hth Hpt ⟨%a, #Htok, Hw⟩
  iapply llbcThread_checkin_place hlook hsz hisLLBC hnotShr $$ Hth Hpt Htok Hw

/-- Unpack and delete an anonymous binding `u ↦anon[γt] v` from `LLBCThread γt`,
    yielding `ownValCellsNoAddr γt v` and `⌜v.isLLBC = Bool.true⌝`. -/
theorem llbcThread_unpack_anon {γt : ThreadId} {u : LLBC.Unnamed} {v : LLBC.Val} :
    ⊢@{IProp GF} LLBCThread γt -∗ (u ↦anon[γt] v) ==∗
      LLBCThread γt ∗ ⌜v.isLLBC = Bool.true⌝ ∗ ownValCellsNoAddr γt v := by
  unfold LLBCThread pointsToAnon pointsToLoc
  iintro ⟨%Ω, %hwf, Hloc, Hcells, Hna⟩ Hpt
  icases ghost_map_lookup $$ Hloc Hpt with %hget
  have hisLLBC : v.isLLBC = Bool.true := hwf (.anon u) v hget
  imod ghost_map_delete (.anon u) $$ Hloc Hpt with Hloc'
  icases (ownStateCells_delete hget).mp $$ Hcells with ⟨Hloc_cells, Hcells'⟩
  ieval (unfold locCells locSizeTok; dsimp only [RtLoc.toAddr?, ownValCellsOpt]) at Hloc_cells
  icases Hloc_cells with ⟨-, Hno⟩
  imodintro
  isplitr [Hno]
  · iexists (Ω.erase (.anon u))
    iframe Hna
    isplit
    · ipureintro
      intro loc' v' hloc'
      simp only [RtStateLLBC.erase_apply] at hloc'
      split at hloc'
      · contradiction
      · exact hwf loc' v' hloc'
    isplitl [Hloc']
    · dsimp only [RtStateLLBC.erase]; iexact Hloc'
    · iexact Hcells'
  · iframe Hno; ipureintro; exact hisLLBC

private def listMaxAnon : List (RtLoc × LLBC.Val) → LLBC.Unnamed
  | [] => 0
  | (.anon u, _) :: rest => max (u + 1) (listMaxAnon rest)
  | (.block _, _) :: rest => listMaxAnon rest

private theorem anon_lt_listMaxAnon {xs : List (RtLoc × LLBC.Val)} {u : LLBC.Unnamed} {v : LLBC.Val}
    (hmem : (RtLoc.anon u, v) ∈ xs) : u < listMaxAnon xs := by
  induction xs with
  | nil => nomatch hmem
  | cons hd tl ih =>
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self u) (Nat.le_max_left _ _)
    · rcases hd with ⟨loc, w⟩
      cases loc with
      | anon _ => exact Nat.lt_of_lt_of_le (ih htl) (Nat.le_max_right _ _)
      | block _ => exact ih htl

private def listMaxUnnamed : List LLBC.Unnamed → LLBC.Unnamed
  | [] => 0
  | u :: rest => max (u + 1) (listMaxUnnamed rest)

private theorem lt_listMaxUnnamed {L : List LLBC.Unnamed} {u : LLBC.Unnamed} (hmem : u ∈ L) :
    u < listMaxUnnamed L := by
  induction L with
  | nil => nomatch hmem
  | cons hd tl ih =>
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self u) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih htl) (Nat.le_max_right _ _)

/-- Pack `ownValCellsNoAddr γt v` into a fresh anonymous binding `u ↦anon[γt] v` not in `L`. -/
theorem llbcThread_pack_anon_cofinite (L : List LLBC.Unnamed) {γt : ThreadId} {v : LLBC.Val}
    (hisLLBC : v.isLLBC = Bool.true := by rfl) :
    ⊢@{IProp GF} LLBCThread γt -∗ ownValCellsNoAddr γt v ==∗
      LLBCThread γt ∗ ∃ u : LLBC.Unnamed, ⌜u ∉ L⌝ ∗ (u ↦anon[γt] v) := by
  unfold LLBCThread pointsToAnon pointsToLoc
  iintro ⟨%Ω, %hwf, Hloc, Hcells, Hna⟩ Hno
  let u : LLBC.Unnamed := max (listMaxAnon (Iris.Std.FiniteMap.toList (M := RtStateF) Ω)) (listMaxUnnamed L)
  have hu_not_L : u ∉ L := by
    intro hmem
    have hlt : u < listMaxUnnamed L := lt_listMaxUnnamed hmem
    have hle : listMaxUnnamed L ≤ u := Nat.le_max_right _ _
    exact Nat.lt_irrefl u (Nat.lt_of_lt_of_le hlt hle)
  have hnone : Ω (.anon u) = none := by
    cases h : Ω (.anon u) with
    | none => rfl
    | some v' =>
      have hmem := (Iris.Std.LawfulFiniteMap.toList_get (M := RtStateF) (m := Ω) (k := .anon u) (v := v')).mpr h
      have hlt : u < listMaxAnon (Iris.Std.FiniteMap.toList (M := RtStateF) Ω) := anon_lt_listMaxAnon hmem
      have hle : listMaxAnon (Iris.Std.FiniteMap.toList (M := RtStateF) Ω) ≤ u := Nat.le_max_left _ _
      exact False.elim (Nat.lt_irrefl u (Nat.lt_of_lt_of_le hlt hle))
  imod ghost_map_insert (.anon u) v hnone $$ Hloc with ⟨Hloc', Hpt⟩
  imodintro
  isplitr [Hpt]
  · iexists (Ω.set (.anon u) v)
    iframe Hna
    isplit
    · ipureintro
      intro loc' v' hloc'
      simp only [RtStateLLBC.set_apply] at hloc'
      by_cases h : loc' = .anon u
      · subst h; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hloc'
        subst hloc'; exact hisLLBC
      · simp only [beq_false_of_ne h] at hloc'
        exact hwf loc' v' hloc'
    isplitl [Hloc']
    · dsimp only [RtStateLLBC.set]; iexact Hloc'
    · iapply (ownStateCells_insert hnone).mpr
      isplitl [Hno]
      · unfold locCells locSizeTok
        dsimp only [RtLoc.toAddr?, ownValCellsOpt]
        isplit; · ipureintro; trivial
        · iexact Hno
      · iexact Hcells
  · iexists u; iframe Hpt; ipureintro; exact hu_not_L

/-- Pack `ownValCellsNoAddr γt v` into a fresh anonymous binding `u ↦anon[γt] v` inside `LLBCThread γt`. -/
theorem llbcThread_pack_anon {γt : ThreadId} {v : LLBC.Val}
    (hisLLBC : v.isLLBC = Bool.true := by rfl) :
    ⊢@{IProp GF} LLBCThread γt -∗ ownValCellsNoAddr γt v ==∗
      LLBCThread γt ∗ ∃ u : LLBC.Unnamed, (u ↦anon[γt] v) := by
  iintro Hth Hno
  imod llbcThread_pack_anon_cofinite [] hisLLBC $$ Hth Hno with ⟨Hth', %u, -, Hpt⟩
  imodintro
  iframe Hth'
  iexists u; iexact Hpt

/-- Unpack and delete a variable block `bi ↦var[γt] v` from `LLBCThread γt`,
    yielding `(bi ↦sz v.sizeof) ∗ ownValCells γt ⟨bi, 0⟩ v` and `⌜v.isLLBC = Bool.true⌝`. -/
theorem llbcThread_unpack_var {γt : ThreadId} {bi : PL.BlockId} {v : LLBC.Val} :
    ⊢@{IProp GF} LLBCThread γt -∗ (bi ↦var[γt] v) ==∗
      LLBCThread γt ∗ ⌜v.isLLBC = Bool.true⌝ ∗
        (bi ↦sz v.sizeof) ∗ ownValCells γt ⟨bi, 0⟩ v := by
  unfold LLBCThread pointsToVar pointsToLoc
  iintro ⟨%Ω, %hwf, Hloc, Hcells, Hna⟩ Hpt
  icases ghost_map_lookup $$ Hloc Hpt with %hget
  have hisLLBC : v.isLLBC = Bool.true := hwf (.block bi) v hget
  imod ghost_map_delete (.block bi) $$ Hloc Hpt with Hloc'
  icases (ownStateCells_delete hget).mp $$ Hcells with ⟨Hloc_cells, Hcells'⟩
  ieval (unfold locCells locSizeTok; dsimp only [RtLoc.toAddr?, ownValCellsOpt]) at Hloc_cells
  icases Hloc_cells with ⟨Hsz, Hv⟩
  imodintro
  isplitr [Hsz Hv]
  · iexists (Ω.erase (.block bi))
    iframe Hna
    isplit
    · ipureintro
      intro loc' v' hloc'
      simp only [RtStateLLBC.erase_apply] at hloc'
      split at hloc'
      · contradiction
      · exact hwf loc' v' hloc'
    isplitl [Hloc']
    · dsimp only [RtStateLLBC.erase]; iexact Hloc'
    · iexact Hcells'
  · iframe Hsz Hv; ipureintro; exact hisLLBC

/-- Pack `(bi ↦sz v.sizeof) ∗ ownValCells γt ⟨bi, 0⟩ v` into `bi ↦var[γt] v` inside `LLBCThread γt`. -/
theorem llbcThread_pack_var {γt : ThreadId} {bi : PL.BlockId} {v : LLBC.Val}
    (hisLLBC : v.isLLBC = Bool.true := by rfl) :
    ⊢@{IProp GF} LLBCThread γt -∗ (bi ↦sz v.sizeof) -∗ ownValCells γt ⟨bi, 0⟩ v ==∗
      LLBCThread γt ∗ (bi ↦var[γt] v) := by
  unfold LLBCThread pointsToVar pointsToLoc
  iintro ⟨%Ω, %hwf, Hloc, Hcells, Hna⟩ Hsz Hv
  cases hget : Ω (.block bi) with
  | some v' =>
    icases ownStateCells_lookup_acc hget $$ Hcells with ⟨Hloc_cells, -⟩
    ieval (unfold locCells locSizeTok) at Hloc_cells
    icases Hloc_cells with ⟨Hsz', -⟩
    icases PL.Iris.blockSize_ne $$ Hsz Hsz' with %hne
    exact False.elim (hne rfl)
  | none =>
    imod ghost_map_insert (.block bi) v hget $$ Hloc with ⟨Hloc', Hpt⟩
    imodintro
    isplitr [Hpt]
    · iexists (Ω.set (.block bi) v)
      iframe Hna
      isplit
      · ipureintro
        intro loc' v' hloc'
        simp only [RtStateLLBC.set_apply] at hloc'
        by_cases h : loc' = .block bi
        · subst h; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hloc'
          subst hloc'; exact hisLLBC
        · simp only [beq_false_of_ne h] at hloc'
          exact hwf loc' v' hloc'
      isplitl [Hloc']
      · dsimp only [RtStateLLBC.set]; iexact Hloc'
      · iapply (ownStateCells_insert hget).mpr
        isplitl [Hsz Hv]
        · unfold locCells locSizeTok; dsimp only [RtLoc.toAddr?, ownValCellsOpt]; iframe Hsz Hv
        · iexact Hcells
    · iexact Hpt

end PerThread

end LeanDev.LLBC.Iris
