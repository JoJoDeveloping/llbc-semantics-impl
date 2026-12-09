import LeanDev.Examples.Lib.MutexGuard
import LeanDev.Examples.Lib.MutexGuardSpecs
import LeanDev.LinkedProgNested

/-!
# Borrow-Generalized `Mutex<T>` & `MutexGuard<'a, T>` Library (`Examples/Lib/MutexGuardBorrow`)

Extends `MutexGuardSpecs` / `MutexGuardSound` from `τ.hasBorrows = false` to borrow-bearing
payload types `τ` (specifically `τ = .refMut b .int`, `b ≠ 0`, `b ≠ 1`, as well as arbitrary
non-ADT borrow-bearing `τ` satisfying `SymTyMatchesOwn (toSymbolicTy τ) v hv`), with ZERO edits
to `LLBC/*` TCB or `Basic/*`:

1. **Section 1:** Borrow-general `ownValNoAdt`, `P_mutex3_borrow`, `mutex3BorrowSemAdtEntry`,
   `mutexGuardBorrowSemAdtEntry` (carrying `ownValNoAdt` inside `CancelableInvariant` for
   `share`/`unshare` without `I_T.share`), `mutexBorrowAdtEnv` + `mutexBorrowAdtEnv_wf`
   (delegating plain `τ` to `mutex3SemAdtEntry`/`mutexGuardSemAdtEntry`), and `HasMutexBorrowAdtEnv`.
2. **Section 2:** Borrow-general `SpecE` magic specs (`MutexBorrowMagicSpecsIn`,
   `HasMutexBorrowMagicSpecs`) and core `LWP` Hoare triples (`mutex_new_borrow_wp`,
   `mutex_lock_borrow_wp`, `guard_deref_mut_borrow_wp`, `guard_drop_borrow_wp`).
3. **Section 3:** `ExternFnBodySoundNested` wrappers for `τ = .refMut b .int` (`b ≠ 0`, `b ≠ 1`)
   covering `mutex_new`, `mutex_lock`, `guard_drop` unconditionally, and `guard_deref_mut` cleanly
   parameterized by `(LLBCSharp.Ty.adt (mutexGuardSpec 0 (.refMut b .int))).flatMut = Bool.true`.
-/

namespace LeanDev.LLBC.MutexGuardLib

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.IrisWP
open LeanDev.Examples.Lib.GhostKit
open LeanDev.UnsafeAutomation
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 1: Borrow-General `SemAdtEntry`, `mutexBorrowAdtEnv`, & `WellFormedSemAdtEnv` -/

section BorrowSemanticAdt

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

/-- Decidable check that an `LLBC.Val` contains no nested `.adt` / `.adtShr` / `.ptr` /
    `.unsafeCellShr` / `.loc` nodes, so its `ownVal` resource is completely independent of
    `adtEnv` and `ThreadId`. -/
def valHasNoAdt : LLBC.Val → Bool
  | .lit _ | .bot _ | .borrowShr _ | .borrowRes _ | .rawPtr _ _
  | .unsafeCell _ _ _ | .loanMut _ _ | .loanShr _ _ => Bool.true
  | .pair v₀ v₁ => valHasNoAdt v₀ && valHasNoAdt v₁
  | .left v _ | .right v _ | .borrowMut _ v => valHasNoAdt v
  | .adt _ _ _ _ | .adtShr _ _ _ | .unsafeCellShr _ _ _ | .loc _ _ | .ptr _ => Bool.false

/-- Empty `LLBCGS` built solely from `[LLBCBaseGS hlc GF]` using `SemAdtEnv.empty`. -/
@[reducible] def baseEmptyLLBCGS (hlc : HasLC) (GF : BundledGFunctors)
    [LLBC.Iris.LLBCBaseGS hlc GF] : LLBC.Iris.LLBCGS hlc GF :=
  LLBC.Iris.LLBCGS.ofBase LLBC.Iris.SemAdtEnv.empty LLBC.Iris.WellFormedSemAdtEnv.empty

/-- Address-free ownership of a borrow-bearing `LLBC.Val` without nested ADTs under
    `[LLBC.Iris.LLBCBaseGS hlc GF]` alone (`ThreadId`-independent). -/
@[reducible] def ownValNoAdt {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] (v : LLBC.Val) (vs : PL.PLVal) : IProp GF :=
  @LLBC.Iris.ownVal hlc GF (baseEmptyLLBCGS hlc GF) default v vs

/-- Physical cell ownership of a borrow-bearing `LLBC.Val` without nested ADTs at `a : PL.Addr`
    under `[LLBC.Iris.LLBCBaseGS hlc GF]` alone. -/
@[reducible] def ownValCellsNoAdt {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] (a : PL.Addr) (v : LLBC.Val) : IProp GF :=
  @LLBC.Iris.ownValCells hlc GF (baseEmptyLLBCGS hlc GF) default a v

theorem ownValNoAdt_timeless {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] (v : LLBC.Val) (vs : PL.PLVal) :
    BI.Timeless (PROP := IProp GF) (ownValNoAdt v vs) :=
  @LLBC.Iris.instTimelessOwnVal hlc GF (baseEmptyLLBCGS hlc GF) default v vs

theorem ownValCellsNoAdt_eq_ownValCells {hlc : HasLC} {GF : BundledGFunctors}
    [inst : LLBC.Iris.LLBCGS hlc GF] {v : LLBC.Val} (hno : valHasNoAdt v = Bool.true)
    (γt : LLBC.ThreadId) (a : PL.Addr) :
    ownValCellsNoAdt (hlc := hlc) (GF := GF) a v =
      @LLBC.Iris.ownValCells hlc GF inst γt a v := by
  induction v generalizing a with
  | lit _ | bot _ | loanMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _
  | rawPtr _ _ | unsafeCell _ _ _ => rfl
  | adt _ _ _ _ | adtShr _ _ _ | unsafeCellShr _ _ _ | loc _ _ | ptr _ =>
    simp [valHasNoAdt] at hno
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [valHasNoAdt, Bool.and_eq_true] at hno
    dsimp only [ownValCellsNoAdt, LLBC.Iris.ownValCells]
    dsimp only [ownValCellsNoAdt] at ih₀ ih₁
    rw [ih₀ hno.1 a, ih₁ hno.2 (a.shift v₀.sizeof)]
  | left v τ₁ ih =>
    dsimp only [valHasNoAdt] at hno
    dsimp only [ownValCellsNoAdt, LLBC.Iris.ownValCells]
    dsimp only [ownValCellsNoAdt] at ih
    rw [ih hno (a.shift 1)]; rfl
  | right v τ₀ ih =>
    dsimp only [valHasNoAdt] at hno
    dsimp only [ownValCellsNoAdt, LLBC.Iris.ownValCells]
    dsimp only [ownValCellsNoAdt] at ih
    rw [ih hno (a.shift 1)]; rfl
  | borrowMut ℓ v ih =>
    dsimp only [valHasNoAdt] at hno
    dsimp only [ownValCellsNoAdt, LLBC.Iris.ownValCells]
    dsimp only [ownValCellsNoAdt] at ih
    congr 1; funext a'
    rw [ih hno a']; rfl

theorem ownValCellsNoAddr_eq_of_valHasNoAdt {hlc : HasLC} {GF : BundledGFunctors}
    [inst : LLBC.Iris.LLBCGS hlc GF] {v : LLBC.Val} (hno : valHasNoAdt v = Bool.true)
    (γt : LLBC.ThreadId) :
    @LLBC.Iris.ownValCellsNoAddr hlc GF (baseEmptyLLBCGS hlc GF) default v =
      @LLBC.Iris.ownValCellsNoAddr hlc GF inst γt v := by
  induction v with
  | lit _ | bot _ | borrowShr _ | borrowRes _ | rawPtr _ _ | unsafeCell _ _ _ => rfl
  | loanMut _ _ | loanShr _ _ | adt _ _ _ _ | adtShr _ _ _ | unsafeCellShr _ _ _
  | loc _ _ | ptr _ =>
    first | rfl | simp [valHasNoAdt] at hno
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [valHasNoAdt, Bool.and_eq_true] at hno
    dsimp only [LLBC.Iris.ownValCellsNoAddr]
    rw [ih₀ hno.1, ih₁ hno.2]
  | left v _ ih | right v _ ih =>
    dsimp only [valHasNoAdt] at hno
    dsimp only [LLBC.Iris.ownValCellsNoAddr]
    exact ih hno
  | borrowMut ℓ v =>
    dsimp only [valHasNoAdt] at hno
    dsimp only [LLBC.Iris.ownValCellsNoAddr]
    congr 1; funext a'
    rw [show @LLBC.Iris.ownValCells hlc GF (baseEmptyLLBCGS hlc GF) default a' v =
        @LLBC.Iris.ownValCells hlc GF inst γt a' v from
      ownValCellsNoAdt_eq_ownValCells (inst := inst) hno γt a']; rfl

theorem ownValNoAdt_eq_ownVal {hlc : HasLC} {GF : BundledGFunctors}
    [inst : LLBC.Iris.LLBCGS hlc GF] {v : LLBC.Val} (hno : valHasNoAdt v = Bool.true)
    (γt : LLBC.ThreadId) (vs : PL.PLVal) :
    ownValNoAdt (hlc := hlc) (GF := GF) v vs = @LLBC.Iris.ownVal hlc GF inst γt v vs := by
  dsimp only [ownValNoAdt, LLBC.Iris.ownVal]
  rw [ownValCellsNoAddr_eq_of_valHasNoAdt (inst := inst) hno γt]; rfl

/-- Boolean check that an `LLBC.Ty` contains no nested `.adt` types. -/
def llbcTyListHasNoAdt : LLBC.TyList → Bool
  | .nil => Bool.true
  | .cons hd tl =>
    (match hd with
     | .bool | .int | .unit | .rawPtr _ => Bool.true
     | _ => Bool.false) && llbcTyListHasNoAdt tl

def llbcTyHasNoAdt : LLBC.Ty → Bool
  | .bool | .int | .unit | .rawPtr _ => Bool.true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => llbcTyHasNoAdt τ₀ && llbcTyHasNoAdt τ₁
  | .ref _ τ | .refMut _ τ | .unsafeCell τ => llbcTyHasNoAdt τ
  | .adt _ => Bool.false

theorem symTyMatchesOwn_refMut_int_inv {ρ : LLBC.RegionVar} {v : LLBC.Val} {hv : DataVal}
    (h : LLBCSharp.IrisWP.SymTyMatchesOwn (toSymbolicTy (.refMut ρ .int)) v hv) :
    ∃ (ℓ : LLBC.Loan) (n : Int),
      v = .borrowMut ℓ (.lit (.int n)) ∧ hv = .lit (.int n) := by
  cases h with
  | refMut _ _ _ _ _ hplain _ =>
    cases hplain rfl with
    | int n => exact ⟨_, n, rfl, rfl⟩

theorem symTyMatchesOwn_refMut_plain_inv {ρ : LLBC.RegionVar} {τ_in : LLBC.Ty}
    (hnb : τ_in.hasBorrows = Bool.false) {v : LLBC.Val} {hv : DataVal}
    (h : LLBCSharp.IrisWP.SymTyMatchesOwn (toSymbolicTy (.refMut ρ τ_in)) v hv) :
    ∃ (ℓ : LLBC.Loan) (v_in : LLBC.Val),
      v = .borrowMut ℓ v_in ∧
      OwnPlainValTy (toSymbolicTy τ_in) v_in hv := by
  have hnb_sym : (toSymbolicTy τ_in).hasBorrows = Bool.false :=
    (LLBCSharp.toSymbolicTy_hasBorrows τ_in).trans hnb
  cases h with
  | refMut _ _ _ _ _ hplain _ => exact ⟨_, _, rfl, hplain hnb_sym⟩

theorem ownPlainValTy_valHasNoAdt :
    ∀ {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal},
      (toLLBCTy τ).hasBorrows = Bool.false →
      llbcTyHasNoAdt (toLLBCTy τ) = Bool.true →
      OwnPlainValTy τ v hv →
      valHasNoAdt v = Bool.true
  | _, _, _, _, hna, .bool _ | _, _, _, _, hna, .int _
  | _, _, _, _, hna, .unit | _, _, _, _, hna, .rawPtr _ _ _ => rfl
  | .unsafeCell τ_in, _, _, _, _, .unsafeCell _ => by
    simp [valHasNoAdt]
  | .adt _, _, _, _, hna, .adt _ _ => by
    simp [toLLBCTy, llbcTyHasNoAdt] at hna
  | .pair τ₀ τ₁, _, _, hhb, hna, .pair h₀ h₁ => by
    simp only [toLLBCTy, LLBC.Ty.hasBorrows, Bool.or_eq_false_iff,
      llbcTyHasNoAdt, Bool.and_eq_true] at hhb hna
    simp [valHasNoAdt, ownPlainValTy_valHasNoAdt hhb.1 hna.1 h₀,
      ownPlainValTy_valHasNoAdt hhb.2 hna.2 h₁]
  | .sum τ₀ τ₁, _, _, hhb, hna, .left h₀ _ => by
    simp only [toLLBCTy, LLBC.Ty.hasBorrows, Bool.or_eq_false_iff,
      llbcTyHasNoAdt, Bool.and_eq_true] at hhb hna
    dsimp only [valHasNoAdt]
    exact ownPlainValTy_valHasNoAdt hhb.1 hna.1 h₀
  | .sum τ₀ τ₁, _, _, hhb, hna, .right h₁ _ => by
    simp only [toLLBCTy, LLBC.Ty.hasBorrows, Bool.or_eq_false_iff,
      llbcTyHasNoAdt, Bool.and_eq_true] at hhb hna
    dsimp only [valHasNoAdt]
    exact ownPlainValTy_valHasNoAdt hhb.2 hna.2 h₁

theorem symTyMatchesOwn_valHasNoAdt :
    ∀ {τ : LLBC.Ty} {v : LLBC.Val} {hv : DataVal},
      llbcTyHasNoAdt τ = Bool.true →
      LLBCSharp.IrisWP.SymTyMatchesOwn (toSymbolicTy τ) v hv →
      valHasNoAdt v = Bool.true
  | .bool, _, _, _, .bool _ | .int, _, _, _, .int _
  | .unit, _, _, _, .unit | .rawPtr _, _, _, _, .rawPtr _ _ _ => rfl
  | .unsafeCell _, _, _, _, .unsafeCell _ _ _ => rfl
  | .adt _, _, _, hna, _ => by simp [llbcTyHasNoAdt] at hna
  | .ref _ _, _, _, _, .ref _ => rfl
  | .refMut _ τ_in, _, _, hna, .refMut _ _ _ _ _ hplain hbor => by
    dsimp only [llbcTyHasNoAdt] at hna
    dsimp only [valHasNoAdt]
    cases hhb : (toSymbolicTy τ_in).hasBorrows with
    | false =>
      have hnb_in : (toLLBCTy (toSymbolicTy τ_in)).hasBorrows = Bool.false := by
        simpa [UnsafeAutomation.toLLBCTy_toSymbolicTy, LLBCSharp.toSymbolicTy_hasBorrows] using hhb
      have hna_in : llbcTyHasNoAdt (toLLBCTy (toSymbolicTy τ_in)) = Bool.true := by
        simpa [UnsafeAutomation.toLLBCTy_toSymbolicTy] using hna
      exact ownPlainValTy_valHasNoAdt hnb_in hna_in (hplain hhb)
    | true =>
      exact symTyMatchesOwn_valHasNoAdt hna (hbor hhb)
  | .pair τ₀ τ₁, _, _, hna, .pair h₀ h₁ => by
    simp only [llbcTyHasNoAdt, Bool.and_eq_true] at hna
    simp [valHasNoAdt, symTyMatchesOwn_valHasNoAdt hna.1 h₀,
      symTyMatchesOwn_valHasNoAdt hna.2 h₁]
  | .sum τ₀ τ₁, _, _, hna, .left h₀ _ => by
    simp only [llbcTyHasNoAdt, Bool.and_eq_true] at hna
    dsimp only [valHasNoAdt]
    exact symTyMatchesOwn_valHasNoAdt hna.1 h₀
  | .sum τ₀ τ₁, _, _, hna, .right h₁ _ => by
    simp only [llbcTyHasNoAdt, Bool.and_eq_true] at hna
    dsimp only [valHasNoAdt]
    exact symTyMatchesOwn_valHasNoAdt hna.2 h₁

theorem symTyMatchesOwn_isLLBC_and_sizeof {τ : LLBC.Ty} {v : LLBC.Val} {hv : DataVal}
    (h : LLBCSharp.IrisWP.SymTyMatchesOwn (toSymbolicTy τ) v hv) :
    v.isLLBC = Bool.true ∧ v.hasOuterLoan = Bool.false ∧
      v.hasNoLoanShr = Bool.true ∧ v.sizeof = τ.sizeof ∧
      DataValHasTy hv (eraseTyData (toSymbolicTy τ)) :=
  ⟨h.isLLBC, h.hasOuterLoan_false, h.hasNoLoanShr,
   h.sizeof_eq.trans (LLBCSharp.toSymbolicTy_sizeof τ), h.valHasType⟩

/-- Borrow-general `AdtSpec` for `Mutex<τ>` (`mutexSpec τ`, matching `substGAdtSpec`). -/
abbrev mutexBorrowSpecOf (τ : LLBC.Ty) : LLBC.AdtSpec := mutexSpec τ

/-- Borrow-general `AdtSpec` for `MutexGuard<'ρ, τ>` (`mutexGuardSpec ρ τ`, matching `substGAdtSpec`). -/
abbrev mutexGuardBorrowSpecOf (ρ : LLBC.RegionVar) (τ : LLBC.Ty) : LLBC.AdtSpec :=
  mutexGuardSpec ρ τ

/-! ### Part A: Borrow-General `Mutex<τ>` (`mutex3BorrowSemAdtEntry`) -/

/-- Three-state `Mutex<τ>` synchronization invariant supporting borrow-bearing `τ`
    (`SymTyMatchesOwn` + `ownValNoAdt`):
    - `Unlocked`: `lk = 0`, owns `(a.shift 1 ↦slice vs_v) ∗ ownValNoAdt v vs_v`, ...
    - `Locked`: `lk = 1`, withheld `cinv.own` halves, ...
    - `Leaked`: `lk = 1`, data returned (`(a.shift 1 ↦slice vs_v) ∗ ownValNoAdt v vs_v`), ... -/
def P_mutex3_borrow {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    (τ : LLBC.Ty) (a : PL.Addr)
    (mid γ_rd γ_pk γ_sh_lk γ_m : _root_.Iris.GName) (cid_lk : LLBC.CellId) : IProp GF := iprop%
  (∃ (v : LLBC.Val) (hv : LLBCSharp.DataVal) (vs_v : PL.PLVal) (q_idle : _root_.Iris.Qp),
    ⌜vs_v.length = τ.sizeof ∧
      LLBCSharp.IrisWP.SymTyMatchesOwn (toSymbolicTy τ) v hv ∧
      valHasNoAdt v = Bool.true⌝ ∗
    LLBC.Iris.pcellFrag cid_lk (some [.lit (.int 0)]) ∗
    (a.shift 1 ↦slice vs_v) ∗
    ownValNoAdt v vs_v ∗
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
     (vs_v : PL.PLVal) (q_idle : _root_.Iris.Qp),
    ⌜vs_v.length = τ.sizeof ∧
      LLBCSharp.IrisWP.SymTyMatchesOwn (toSymbolicTy τ) v hv_cur ∧
      valHasNoAdt v = Bool.true⌝ ∗
    LLBC.Iris.pcellFrag cid_lk (some [.lit (.int 1)]) ∗
    (a.shift 1 ↦slice vs_v) ∗
    ownValNoAdt v vs_v ∗
    mutex3Model mid (1 : _root_.Iris.Qp).half (hv_cur, 1) ∗
    mutex3LockFlag mid (1 : _root_.Iris.Qp).half true ∗
    (γ_rd ↪●MAP singletonGuardMap mgid) ∗
    mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur ∗
    mutexPark γ_pk 1 q_idle)

theorem P_mutex3_borrow_timeless {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    (τ : LLBC.Ty) (a : PL.Addr)
    (mid γ_rd γ_pk γ_sh_lk γ_m : _root_.Iris.GName) (cid_lk : LLBC.CellId) :
    BI.Timeless (PROP := IProp GF) (P_mutex3_borrow τ a mid γ_rd γ_pk γ_sh_lk γ_m cid_lk) := by
  haveI : ∀ v vs, BI.Timeless (PROP := IProp GF) (ownValNoAdt v vs) := ownValNoAdt_timeless
  haveI : ∀ g (m : NatMapF Unit), BI.Timeless (PROP := IProp GF) (g ↪●MAP m) := fun g m => inferInstance
  unfold P_mutex3_borrow
  repeat first
    | (refine @BI.or_timeless _ _ _ _ ?_ ?_)
    | (refine @BI.exists_timeless _ _ _ _ ?_; intro _)
    | (refine @BI.sep_timeless _ _ _ _ ?_ ?_)
    | infer_instance

/-- Borrow-general semantic owned `Mutex<τ>` invariant (`Timeless`, `ThreadId`-agnostic). -/
def mutex3BorrowAdtOwn {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    (τ : LLBC.Ty) (_γt : LLBC.ThreadId) (mv ownAux : LLBC.ModelVal) (vs : PL.PLVal) : IProp GF := iprop%
  (∃ (mid γ_rd γ_pk : _root_.Iris.GName) (cid_lk : LLBC.CellId)
     (v : LLBC.Val) (hv : LLBCSharp.DataVal) (vs_v : PL.PLVal),
    ⌜mv = .nat mid ∧
      ownAux = .prod (.nat cid_lk) (.prod (.nat γ_rd) (.nat γ_pk)) ∧
      vs = [.lit (.int 0)] ++ vs_v ∧ vs_v.length = τ.sizeof ∧
      LLBCSharp.IrisWP.SymTyMatchesOwn (toSymbolicTy τ) v hv ∧
      valHasNoAdt v = Bool.true⌝ ∗
    mutex3RdReg mid γ_rd ∗
    LLBC.Iris.pcellAuth cid_lk (some [.lit (.int 0)]) ∗
    (∃ q_lk, LLBC.Iris.pcellPark cid_lk 1 q_lk) ∗
    LLBC.Iris.pcellFrag cid_lk (some [.lit (.int 0)]) ∗
    ownValNoAdt v vs_v ∗
    mutex3Model mid (1 : _root_.Iris.Qp).half (hv, 0) ∗
    mutex3LockFlag mid (1 : _root_.Iris.Qp).half false ∗
    (γ_rd ↪●MAP (_root_.Iris.Std.PartialMap.empty : NatMapF Unit)) ∗
    mutexPark γ_pk 1 1) ∨
  (∃ (mid mgid γ_rd γ_pk : _root_.Iris.GName) (cid_lk : LLBC.CellId)
     (v : LLBC.Val) (hv_cur : LLBCSharp.DataVal) (vs_v : PL.PLVal),
    ⌜mv = .nat mid ∧
      ownAux = .prod (.nat cid_lk) (.prod (.nat γ_rd) (.nat γ_pk)) ∧
      vs = [.lit (.int 1)] ++ vs_v ∧ vs_v.length = τ.sizeof ∧
      LLBCSharp.IrisWP.SymTyMatchesOwn (toSymbolicTy τ) v hv_cur ∧
      valHasNoAdt v = Bool.true⌝ ∗
    mutex3RdReg mid γ_rd ∗
    LLBC.Iris.pcellAuth cid_lk (some [.lit (.int 1)]) ∗
    (∃ q_lk, LLBC.Iris.pcellPark cid_lk 1 q_lk) ∗
    LLBC.Iris.pcellFrag cid_lk (some [.lit (.int 1)]) ∗
    ownValNoAdt v vs_v ∗
    mutex3Model mid (1 : _root_.Iris.Qp).half (hv_cur, 1) ∗
    mutex3LockFlag mid (1 : _root_.Iris.Qp).half true ∗
    (γ_rd ↪●MAP singletonGuardMap mgid) ∗
    mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur ∗
    mutexPark γ_pk 1 1)

/-- Borrow-general semantic shared `&Mutex<τ>` invariant (`Fractional`, `ThreadId`-agnostic). -/
def mutex3BorrowAdtShr {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    (τ : LLBC.Ty) (_γt : LLBC.ThreadId) (q : _root_.Iris.Qp) (a : PL.Addr) (mv shrAux : LLBC.ModelVal) :
    IProp GF := iprop%
  ∃ (mid γ_rd γ_pk γ_sh_lk γ_m : _root_.Iris.GName) (cid_lk : LLBC.CellId),
    ⌜mv = .nat mid ∧
      shrAux = .prod (.nat cid_lk) (.prod (.nat γ_rd) (.prod (.nat γ_pk)
        (.prod (.nat γ_sh_lk) (.nat γ_m))))⌝ ∗
    mutex3RdReg mid γ_rd ∗
    _root_.Iris.CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_lk) γ_sh_lk
      (LLBC.Iris.P_pcell a .int cid_lk γ_sh_lk) ∗
    _root_.Iris.CancelableInvariant.own γ_sh_lk q ∗
    _root_.Iris.CancelableInvariant.cinv ((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid) γ_m
      (P_mutex3_borrow τ a mid γ_rd γ_pk γ_sh_lk γ_m cid_lk) ∗
    _root_.Iris.CancelableInvariant.own γ_m q

/-- Borrow-general `LLBC.Iris.SemAdtEntry` for `mutexSpec τ`. -/
def mutex3BorrowSemAdtEntry {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    (τ : LLBC.Ty) : LLBC.Iris.SemAdtEntry hlc GF (mutexSpec τ) where
  adtOwn := mutex3BorrowAdtOwn τ
  adtShr := mutex3BorrowAdtShr τ
  timeless_own _ _ _ _ := by
    haveI : ∀ v vs, BI.Timeless (PROP := IProp GF) (ownValNoAdt v vs) := ownValNoAdt_timeless
    haveI : ∀ g (m : NatMapF Unit), BI.Timeless (PROP := IProp GF) (g ↪●MAP m) := fun g m => inferInstance
    unfold mutex3BorrowAdtOwn
    repeat first
      | (refine @BI.or_timeless _ _ _ _ ?_ ?_)
      | (refine @BI.exists_timeless _ _ _ _ ?_; intro _)
      | (refine @BI.sep_timeless _ _ _ _ ?_ ?_)
      | infer_instance
  fractional_shr _ a mv aux := by
    refine ⟨fun p q => ⟨?_, ?_⟩⟩
    · unfold mutex3BorrowAdtShr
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
    · unfold mutex3BorrowAdtShr
      iintro ⟨⟨%mid1, %γ_rd1, %γ_pk1, %γ_sh_lk1, %γ_m1, %cid_lk1,
          ⟨%hmv1, %haux1⟩, #HrdReg1, #Hc_lk1, Ho_lk1, #Hc_m1, Ho_m1⟩,
        ⟨%mid2, %γ_rd2, %γ_pk2, %γ_sh_lk2, %γ_m2, %cid_lk2,
          ⟨%hmv2, %haux2⟩, _, _, Ho_lk2, _, Ho_m2⟩⟩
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
      isplitl []; · ipureintro; exact ⟨hmv1, haux1⟩
      iframe HrdReg1 Hc_lk1 Ho_lk Hc_m1 Ho_m
  share {E _γt a mv ownAux vs} _ := by
    haveI := P_mutex3_borrow_timeless (hlc := hlc) (GF := GF) τ a
    unfold mutex3BorrowAdtOwn
    iintro ⟨Hsl, (Hu | Hl)⟩
    · icases Hu with ⟨%mid, %γ_rd, %γ_pk, %cid_lk, %v, %hv, %vs_v,
        ⟨%hmv, %haux, %hvs, %hlen_v, %hsym, %hna⟩,
        #HrdReg, Halk, Hpklk, Hflk, Hown, Hmod, Hlf, Hrd, Hpk⟩
      subst hvs
      icases (PL.Iris.pointsToSlice_append a (.own 1) [.lit (.int 0)] vs_v).mp $$ Hsl with ⟨Hsl_lk, Hsl_v⟩
      imod (LLBC.Iris.pcell_share (E := E) (τ := .int)) $$ Hsl_lk [] Halk Hpklk with ⟨%γ_sh_lk, Hc_lk, Ho_lk⟩
      · ipureintro; rfl
      imod _root_.Iris.CancelableInvariant.alloc_strong (fun _ => True) PredInfinite.true E
          ((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid) with ⟨%γ_m, _, Ho_m, Halloc_m⟩
      imod Halloc_m $$ %(P_mutex3_borrow τ a mid γ_rd γ_pk γ_sh_lk γ_m cid_lk)
          [Hflk Hsl_v Hown Hmod Hlf Hrd Hpk] with Hc_m
      · inext
        unfold P_mutex3_borrow
        ileft
        iexists v, hv, vs_v, 1
        isplitl []; · ipureintro; exact ⟨hlen_v, hsym, hna⟩
        iframe Hflk Hsl_v Hown Hmod Hlf Hrd Hpk
      imodintro
      iexists (.prod (.nat cid_lk) (.prod (.nat γ_rd) (.prod (.nat γ_pk)
        (.prod (.nat γ_sh_lk) (.nat γ_m)))))
      unfold mutex3BorrowAdtShr
      iexists mid, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk
      isplitl []; · ipureintro; exact ⟨hmv, rfl⟩
      iframe HrdReg Hc_lk Ho_lk Hc_m Ho_m
    · icases Hl with ⟨%mid, %mgid, %γ_rd, %γ_pk, %cid_lk, %v, %hv_cur, %vs_v,
        ⟨%hmv, %haux, %hvs, %hlen_v, %hsym, %hna⟩,
        #HrdReg, Halk, Hpklk, Hflk, Hown, Hmod, Hlf, Hrd, Hmg, Hpk⟩
      subst hvs
      icases (PL.Iris.pointsToSlice_append a (.own 1) [.lit (.int 1)] vs_v).mp $$ Hsl with ⟨Hsl_lk, Hsl_v⟩
      imod (LLBC.Iris.pcell_share (E := E) (τ := .int)) $$ Hsl_lk [] Halk Hpklk with ⟨%γ_sh_lk, Hc_lk, Ho_lk⟩
      · ipureintro; rfl
      imod _root_.Iris.CancelableInvariant.alloc_strong (fun _ => True) PredInfinite.true E
          ((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid) with ⟨%γ_m, _, Ho_m, Halloc_m⟩
      imod Halloc_m $$ %(P_mutex3_borrow τ a mid γ_rd γ_pk γ_sh_lk γ_m cid_lk)
          [Hflk Hsl_v Hown Hmod Hlf Hrd Hmg Hpk] with Hc_m
      · inext
        unfold P_mutex3_borrow
        iright; iright
        iexists mgid, v, hv_cur, vs_v, 1
        isplitl []; · ipureintro; exact ⟨hlen_v, hsym, hna⟩
        iframe Hflk Hsl_v Hown Hmod Hlf Hrd Hmg Hpk
      imodintro
      iexists (.prod (.nat cid_lk) (.prod (.nat γ_rd) (.prod (.nat γ_pk)
        (.prod (.nat γ_sh_lk) (.nat γ_m)))))
      unfold mutex3BorrowAdtShr
      iexists mid, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk
      isplitl []; · ipureintro; exact ⟨hmv, rfl⟩
      iframe HrdReg Hc_lk Ho_lk Hc_m Ho_m
  unshare {E _γt a mv shrAux} hsub := by
    unfold mutex3BorrowAdtShr
    iintro ⟨%mid, %γ_rd, %γ_pk, %γ_sh_lk, %γ_m, %cid_lk,
      ⟨%hmv, %hshr⟩, #HrdReg, #Hc_lk, Ho_lk, #Hc_m, Ho_m⟩
    have hsub_m : ↑((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid) ⊆ E :=
      CoPset.subseteq_trans (libSyncN_sub_syncN_idx 0 mid) hsub
    haveI := P_mutex3_borrow_timeless (hlc := hlc) (GF := GF) τ a mid γ_rd γ_pk γ_sh_lk γ_m cid_lk
    imod (_root_.Iris.CancelableInvariant.cancel E hsub_m) $$ Hc_m Ho_m with Hlat
    iunfold P_mutex3_borrow at Hlat
    icases Hlat with (Hu | Hlk | Hleak)
    · icases Hu with >⟨%v, %hv, %vs_v, %q_idle,
        ⟨%hlen_v, %hsym, %hna⟩, Hflk, Hsl_v, Hown, Hmod, Hlf, Hrd, Hpk⟩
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
      · unfold mutex3BorrowAdtOwn
        ileft
        iexists mid, γ_rd, γ_pk, cid_lk, v, hv, vs_v
        isplitl []; · ipureintro; exact ⟨hmv, rfl, rfl, hlen_v, hsym, hna⟩
        iframe HrdReg Halk Hpklk Hflk Hown Hmod Hlf Hrd Hpk1
    · icases Hlk with >⟨%mgid, %hv_orig, %q_m, -, -, -, -, -, Ho_lk_w, -⟩
      iexfalso
      iapply _root_.Iris.CancelableInvariant.own_one_l $$ Ho_lk Ho_lk_w
    · icases Hleak with >⟨%mgid, %v, %hv_cur, %vs_v, %q_idle,
        ⟨%hlen_v, %hsym, %hna⟩, Hflk, Hsl_v, Hown, Hmod, Hlf, Hrd, Hmg, Hpk⟩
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
      · unfold mutex3BorrowAdtOwn
        iright
        iexists mid, mgid, γ_rd, γ_pk, cid_lk, v, hv_cur, vs_v
        isplitl []; · ipureintro; exact ⟨hmv, rfl, rfl, hlen_v, hsym, hna⟩
        iframe HrdReg Halk Hpklk Hflk Hown Hmod Hlf Hrd Hmg Hpk1
  hSend _ _ _ _ _ _ _ := by unfold mutex3BorrowAdtOwn; exact BI.entails_refl
  hSync _ _ _ _ _ _ _ _ := by unfold mutex3BorrowAdtShr; exact BI.entails_refl

/-! ### Part B: Borrow-General `MutexGuard<'ρ, τ>` (`mutexGuardBorrowSemAdtEntry`) -/

/-- Borrow-general semantic owned `MutexGuard<'ρ, τ>` invariant (`Timeless`, `!Send`). -/
def mutexGuardBorrowAdtOwn {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    (τ : LLBC.Ty) (_γt : LLBC.ThreadId) (mv ownAux : LLBC.ModelVal) (vs : PL.PLVal) : IProp GF := iprop%
  ∃ (mid mgid γ_rd γ_pk γ_sh_lk γ_m : _root_.Iris.GName) (cid_lk : LLBC.CellId)
    (a_m : PL.Addr) (q_m : _root_.Iris.Qp)
    (v_v : LLBC.Val) (hv_orig hv_cur : LLBCSharp.DataVal) (vs_v : PL.PLVal),
    ⌜mv = .prod (.nat mid) (.nat mgid) ∧
      ownAux = .prod (.nat γ_rd) (.prod (.nat γ_pk)
        (.prod (.nat γ_sh_lk) (.prod (.nat γ_m) (.nat cid_lk)))) ∧
      vs = [.ptr a_m] ∧ vs_v.length = τ.sizeof ∧
      LLBCSharp.IrisWP.SymTyMatchesOwn (toSymbolicTy τ) v_v hv_cur ∧
      valHasNoAdt v_v = Bool.true⌝ ∗
    (a_m.shift 1 ↦slice vs_v) ∗
    ownValNoAdt v_v vs_v ∗
    _root_.Iris.CancelableInvariant.own γ_sh_lk q_m.half ∗
    _root_.Iris.CancelableInvariant.own γ_m q_m.half ∗
    mutex3Model mid (1 : _root_.Iris.Qp).half (hv_orig, 1) ∗
    mutexGuardReg mgid (mid, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk, a_m, q_m) ∗
    mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur ∗
    mutex3GuardToken γ_rd mgid ∗
    mutexPark γ_pk (1 : _root_.Iris.Qp).half q_m.half

/-- Borrow-general two-disjunct projector residual `adtProj 0` for `MutexGuard<'ρ, τ>`. -/
def mutexGuardBorrowAdtProj {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    (τ : LLBC.Ty) (idx : Nat) (_γt : LLBC.ThreadId) (key : LLBC.ModelVal) (gb : LLBC.DataVal) :
    IProp GF :=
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
        vs_v.length = τ.sizeof ∧
        LLBCSharp.IrisWP.SymTyMatchesOwn (toSymbolicTy τ) v_v hv_cur ∧
        valHasNoAdt v_v = Bool.true⌝ ∗
      (a_m.shift 1 ↦slice vs_v) ∗
      ownValNoAdt v_v vs_v ∗
      _root_.Iris.CancelableInvariant.own γ_sh_lk q_m.half ∗
      _root_.Iris.CancelableInvariant.own γ_m q_m.half ∗
      mutex3Model mid (1 : _root_.Iris.Qp).half (hv_orig, 1) ∗
      mutexGuardReg mgid (mid, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk, a_m, q_m) ∗
      mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur ∗
      mutex3GuardToken γ_rd mgid ∗
      mutexPark γ_pk (1 : _root_.Iris.Qp).half q_m.half)
  else iprop(False)

/-- Inner guard invariant stored inside `CancelableInvariant.cinv ((libSyncN .@ 1) .@ mgid) γ_mgshr`
    for borrow-bearing `τ`: directly stores `(a_m.shift 1 ↦slice vs_v) ∗ ownValNoAdt v_v vs_v`
    alongside the guard's synchronization resources. -/
def P_guard_shr_borrow {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    (τ : LLBC.Ty) (a_m : PL.Addr) (mid mgid γ_rd γ_pk γ_sh_lk γ_m : _root_.Iris.GName)
    (cid_lk : LLBC.CellId) (q_m : _root_.Iris.Qp) (hv_cur : LLBCSharp.DataVal) : IProp GF := iprop%
  ∃ (v_v : LLBC.Val) (hv_orig : LLBCSharp.DataVal) (vs_v : PL.PLVal),
    ⌜vs_v.length = τ.sizeof ∧
      LLBCSharp.IrisWP.SymTyMatchesOwn (toSymbolicTy τ) v_v hv_cur ∧
      valHasNoAdt v_v = Bool.true⌝ ∗
    (a_m.shift 1 ↦slice vs_v) ∗
    ownValNoAdt v_v vs_v ∗
    _root_.Iris.CancelableInvariant.own γ_sh_lk q_m.half ∗
    _root_.Iris.CancelableInvariant.own γ_m q_m.half ∗
    mutex3Model mid (1 : _root_.Iris.Qp).half (hv_orig, 1) ∗
    mutexGuardReg mgid (mid, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk, a_m, q_m) ∗
    mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur ∗
    mutex3GuardToken γ_rd mgid ∗
    mutexPark γ_pk (1 : _root_.Iris.Qp).half q_m.half

theorem P_guard_shr_borrow_timeless {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    (τ : LLBC.Ty) (a_m : PL.Addr) (mid mgid γ_rd γ_pk γ_sh_lk γ_m : _root_.Iris.GName)
    (cid_lk : LLBC.CellId) (q_m : _root_.Iris.Qp) (hv_cur : LLBCSharp.DataVal) :
    BI.Timeless (PROP := IProp GF)
      (P_guard_shr_borrow τ a_m mid mgid γ_rd γ_pk γ_sh_lk γ_m cid_lk q_m hv_cur) := by
  haveI : ∀ v vs, BI.Timeless (PROP := IProp GF) (ownValNoAdt v vs) := ownValNoAdt_timeless
  haveI : ∀ g k, BI.Timeless (PROP := IProp GF) (mutex3GuardToken (GF := GF) g k) := fun _ _ => inferInstance
  unfold P_guard_shr_borrow
  repeat first
    | (refine @BI.exists_timeless _ _ _ _ ?_; intro _)
    | (refine @BI.sep_timeless _ _ _ _ ?_ ?_)
    | infer_instance

/-- Borrow-general semantic shared `&'b MutexGuard<'ρ, τ>` invariant (`Fractional`, `ThreadId`-agnostic). -/
def mutexGuardBorrowAdtShr {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    (τ : LLBC.Ty) (_γt : LLBC.ThreadId) (q : _root_.Iris.Qp) (a : PL.Addr) (mv shrAux : LLBC.ModelVal) :
    IProp GF := iprop%
  ∃ (mid mgid γ_rd γ_pk γ_sh_lk γ_m γ_mgshr γ_sv : _root_.Iris.GName) (cid_lk : LLBC.CellId)
    (a_m : PL.Addr) (q_m : _root_.Iris.Qp) (hv_cur : LLBCSharp.DataVal),
    ⌜mv = .prod (.nat mid) (.nat mgid) ∧
      shrAux = .prod (.nat γ_rd) (.prod (.nat γ_pk) (.prod (.nat γ_sh_lk)
        (.prod (.nat γ_m) (.prod (.nat cid_lk) (.prod (.nat γ_mgshr) (.nat γ_sv))))))⌝ ∗
    mutexGuardReg mgid (mid, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk, a_m, q_m) ∗
    mutexGuardShrVal γ_sv (a_m, .lit .unit, hv_cur) ∗
    (a ↦cell{.own q} .ptr a_m) ∗
    _root_.Iris.CancelableInvariant.cinv ((LLBC.Iris.libSyncN .@ (1 : Nat)) .@ mgid) γ_mgshr
      (P_guard_shr_borrow τ a_m mid mgid γ_rd γ_pk γ_sh_lk γ_m cid_lk q_m hv_cur) ∗
    _root_.Iris.CancelableInvariant.own γ_mgshr q

theorem mutexGuardBorrow_unshare_aux {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    {E : CoPset} {γt : LLBC.ThreadId} {a : PL.Addr} {mv shrAux : LLBC.ModelVal}
    {ρ : LLBC.RegionVar} {τ : LLBC.Ty}
    (hsub : ↑LLBC.Iris.syncN ⊆ E) :
    ⊢@{IProp GF} mutexGuardBorrowAdtShr τ γt 1 a mv shrAux ={E}=∗
      ∃ ownAux' vs', ⌜vs'.length = (mutexGuardSpec ρ τ).sizeof ∧ mv = mv⌝ ∗
        (a ↦slice vs') ∗ mutexGuardBorrowAdtOwn τ γt mv ownAux' vs' := by
  unfold mutexGuardBorrowAdtShr
  iintro ⟨%mid, %mgid, %γ_rd, %γ_pk, %γ_sh_lk, %γ_m, %γ_mgshr, %γ_sv, %cid_lk,
    %a_m, %q_m, %hv_cur, ⟨%hmv, %hshr⟩, #Hreg, _, Hcell_g, #Hcinv, Ho_mgshr⟩
  have hsub_mg : ↑((LLBC.Iris.libSyncN .@ (1 : Nat)) .@ mgid) ⊆ E :=
    CoPset.subseteq_trans (libSyncN_sub_syncN_idx 1 mgid) hsub
  haveI := P_guard_shr_borrow_timeless (hlc := hlc) (GF := GF)
    τ a_m mid mgid γ_rd γ_pk γ_sh_lk γ_m cid_lk q_m hv_cur
  imod (_root_.Iris.CancelableInvariant.cancel E hsub_mg) $$ Hcinv Ho_mgshr with Hlat
  iunfold P_guard_shr_borrow at Hlat
  icases Hlat with >⟨%v_v, %hv_orig, %vs_v, ⟨%hlen_v, %hsym, %hna⟩,
    Hsl_v, Hown_v, Ho_lk, Ho_m, Hmod, _, Hmg, Hrd, Hpk⟩
  ihave Hsl : a ↦slice [.ptr a_m] $$ [Hcell_g]
  · iapply (PL.Iris.pointsToSlice_singleton a (.own 1) (.ptr a_m)).mpr $$ Hcell_g
  imodintro
  iexists (.prod (.nat γ_rd) (.prod (.nat γ_pk)
    (.prod (.nat γ_sh_lk) (.prod (.nat γ_m) (.nat cid_lk))))), [.ptr a_m]
  isplitl []; · ipureintro; exact ⟨rfl, rfl⟩
  iframe Hsl
  unfold mutexGuardBorrowAdtOwn
  iexists mid, mgid, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk, a_m, q_m, v_v, hv_orig, hv_cur, vs_v
  isplitl []; · ipureintro; exact ⟨hmv, rfl, rfl, hlen_v, hsym, hna⟩
  iframe Hsl_v Hown_v Ho_lk Ho_m Hmod Hreg Hmg Hrd Hpk

/-- Borrow-general `LLBC.Iris.SemAdtEntry` for `mutexGuardSpec ρ τ`. -/
def mutexGuardBorrowSemAdtEntry {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    (ρ : LLBC.RegionVar) (τ : LLBC.Ty) : LLBC.Iris.SemAdtEntry hlc GF (mutexGuardSpec ρ τ) where
  adtOwn := mutexGuardBorrowAdtOwn τ
  adtShr := mutexGuardBorrowAdtShr τ
  timeless_own _ _ _ _ := by
    haveI : ∀ v vs, BI.Timeless (PROP := IProp GF) (ownValNoAdt v vs) := ownValNoAdt_timeless
    haveI : ∀ g k, BI.Timeless (PROP := IProp GF) (mutex3GuardToken (GF := GF) g k) :=
      fun _ _ => inferInstance
    unfold mutexGuardBorrowAdtOwn
    repeat first
      | (refine @BI.exists_timeless _ _ _ _ ?_; intro _)
      | (refine @BI.sep_timeless _ _ _ _ ?_ ?_)
      | infer_instance
  fractional_shr _ a mv shrAux := by
    refine ⟨fun p q => ⟨?_, ?_⟩⟩
    · unfold mutexGuardBorrowAdtShr
      iintro ⟨%mid, %mgid, %γ_rd, %γ_pk, %γ_sh_lk, %γ_m, %γ_mgshr, %γ_sv, %cid_lk,
        %a_m, %q_m, %hv_cur, %hp, #Hreg, #Hsv, Hcell, #Hcinv, Ho⟩
      icases (PL.Iris.instFractionalPointsToCell a (.ptr a_m)).fractional p q |>.mp $$ Hcell with ⟨Hcell1, Hcell2⟩
      icases (Fractional.fractional (Φ := fun r =>
          _root_.Iris.CancelableInvariant.own (GF := GF) γ_mgshr r) p q).mp $$ Ho with ⟨Ho1, Ho2⟩
      isplitl [Hcell1 Ho1]
      · iexists mid, mgid, γ_rd, γ_pk, γ_sh_lk, γ_m, γ_mgshr, γ_sv, cid_lk, a_m, q_m, hv_cur
        isplitl []; · ipureintro; exact hp
        iframe Hreg Hsv Hcell1 Hcinv Ho1
      · iexists mid, mgid, γ_rd, γ_pk, γ_sh_lk, γ_m, γ_mgshr, γ_sv, cid_lk, a_m, q_m, hv_cur
        isplitl []; · ipureintro; exact hp
        iframe Hreg Hsv Hcell2 Hcinv Ho2
    · unfold mutexGuardBorrowAdtShr
      iintro ⟨⟨%mid1, %mgid1, %γ_rd1, %γ_pk1, %γ_sh_lk1, %γ_m1, %γ_mgshr1, %γ_sv1, %cid_lk1,
          %a_m1, %q_m1, %hv_cur1, ⟨%hmv1, %haux1⟩, #Hreg1, #Hsv1, Hcell1, #Hcinv1, Ho1⟩,
        ⟨%mid2, %mgid2, %γ_rd2, %γ_pk2, %γ_sh_lk2, %γ_m2, %γ_mgshr2, %γ_sv2, %cid_lk2,
          %a_m2, %q_m2, %hv_cur2, ⟨%hmv2, %haux2⟩, #Hreg2, #Hsv2, Hcell2, _, Ho2⟩⟩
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
      rcases hsv_eq with ⟨rfl, _, rfl⟩
      icases (PL.Iris.instFractionalPointsToCell a (.ptr a_m1)).fractional p q |>.mpr $$ [$Hcell1 $Hcell2] with Hcell
      icases (Fractional.fractional (Φ := fun r =>
          _root_.Iris.CancelableInvariant.own (GF := GF) γ_mgshr1 r) p q).mpr $$ [$Ho1 $Ho2] with Ho
      iexists mid1, mgid1, γ_rd1, γ_pk1, γ_sh_lk1, γ_m1, γ_mgshr1, γ_sv1, cid_lk1, a_m1, q_m1, hv_cur1
      isplitl []; · ipureintro; exact ⟨hmv1, haux1⟩
      iframe Hreg1 Hsv1 Hcell Hcinv1 Ho
  share {E _γt a mv ownAux vs} hlen := by
    rw [mutexGuardSpec_sizeof] at hlen
    unfold mutexGuardBorrowAdtOwn
    iintro ⟨Hsl, %mid, %mgid, %γ_rd, %γ_pk, %γ_sh_lk, %γ_m, %cid_lk, %a_m, %q_m,
      %v_v, %hv_orig, %hv_cur, %vs_v,
      ⟨%hmv, %haux, %hvs, %hlen_v, %hsym, %hna⟩,
      Hsl_v, Hown_v, Ho_lk, Ho_m, Hmod, #Hreg, Hmg, Hrd, Hpk⟩
    subst hvs
    icases (PL.Iris.pointsToSlice_singleton a (.own 1) (.ptr a_m)).mp $$ Hsl with Hcell
    imod (mutexGuardShrVal_alloc (a_m, .lit .unit, hv_cur)) with ⟨%γ_sv, #Hsv⟩
    imod _root_.Iris.CancelableInvariant.alloc_strong (fun _ => True) PredInfinite.true E
        ((LLBC.Iris.libSyncN .@ (1 : Nat)) .@ mgid) with ⟨%γ_mgshr, _, Ho_mgshr, Halloc⟩
    imod Halloc $$ %(P_guard_shr_borrow τ a_m mid mgid γ_rd γ_pk γ_sh_lk γ_m cid_lk q_m hv_cur)
        [Hsl_v Hown_v Ho_lk Ho_m Hmod Hmg Hrd Hpk] with Hcinv
    · inext
      unfold P_guard_shr_borrow
      iexists v_v, hv_orig, vs_v
      isplitl []; · ipureintro; exact ⟨hlen_v, hsym, hna⟩
      iframe Hsl_v Hown_v Ho_lk Ho_m Hmod Hreg Hmg Hrd Hpk
    imodintro
    iexists (.prod (.nat γ_rd) (.prod (.nat γ_pk) (.prod (.nat γ_sh_lk)
      (.prod (.nat γ_m) (.prod (.nat cid_lk) (.prod (.nat γ_mgshr) (.nat γ_sv)))))))
    unfold mutexGuardBorrowAdtShr
    iexists mid, mgid, γ_rd, γ_pk, γ_sh_lk, γ_m, γ_mgshr, γ_sv, cid_lk, a_m, q_m, hv_cur
    isplitl []; · ipureintro; exact ⟨hmv, rfl⟩
    iframe Hreg Hsv Hcell Hcinv Ho_mgshr
  unshare {E γt a mv shrAux} hsub := by
    iintro H
    imod (mutexGuardBorrow_unshare_aux (ρ := ρ) hsub) $$ H with ⟨%ownAux', %vs', ⟨%hlen, -⟩, Hsl, Hown⟩
    imodintro
    iexists ownAux', vs'
    isplitl []; · ipureintro; exact hlen
    iframe Hsl Hown
  hSend h := absurd h Bool.false_ne_true
  hSync _ _ _ _ _ _ _ _ := by unfold mutexGuardBorrowAdtShr; exact BI.entails_refl
  projKeyOf := fun mv _ => mv
  shrProjKeyOf := fun mv _ => mv
  shareKeyed _ {E _γt a mv ownAux vs} hlen := by
    rw [mutexGuardSpec_sizeof] at hlen
    unfold mutexGuardBorrowAdtOwn
    iintro ⟨Hsl, %mid, %mgid, %γ_rd, %γ_pk, %γ_sh_lk, %γ_m, %cid_lk, %a_m, %q_m,
      %v_v, %hv_orig, %hv_cur, %vs_v,
      ⟨%hmv, %haux, %hvs, %hlen_v, %hsym, %hna⟩,
      Hsl_v, Hown_v, Ho_lk, Ho_m, Hmod, #Hreg, Hmg, Hrd, Hpk⟩
    subst hvs
    icases (PL.Iris.pointsToSlice_singleton a (.own 1) (.ptr a_m)).mp $$ Hsl with Hcell
    imod (mutexGuardShrVal_alloc (a_m, .lit .unit, hv_cur)) with ⟨%γ_sv, #Hsv⟩
    imod _root_.Iris.CancelableInvariant.alloc_strong (fun _ => True) PredInfinite.true E
        ((LLBC.Iris.libSyncN .@ (1 : Nat)) .@ mgid) with ⟨%γ_mgshr, _, Ho_mgshr, Halloc⟩
    imod Halloc $$ %(P_guard_shr_borrow τ a_m mid mgid γ_rd γ_pk γ_sh_lk γ_m cid_lk q_m hv_cur)
        [Hsl_v Hown_v Ho_lk Ho_m Hmod Hmg Hrd Hpk] with Hcinv
    · inext
      unfold P_guard_shr_borrow
      iexists v_v, hv_orig, vs_v
      isplitl []; · ipureintro; exact ⟨hlen_v, hsym, hna⟩
      iframe Hsl_v Hown_v Ho_lk Ho_m Hmod Hreg Hmg Hrd Hpk
    imodintro
    iexists (.prod (.nat γ_rd) (.prod (.nat γ_pk) (.prod (.nat γ_sh_lk)
      (.prod (.nat γ_m) (.prod (.nat cid_lk) (.prod (.nat γ_mgshr) (.nat γ_sv)))))))
    isplitl []; · ipureintro; rfl
    unfold mutexGuardBorrowAdtShr
    iexists mid, mgid, γ_rd, γ_pk, γ_sh_lk, γ_m, γ_mgshr, γ_sv, cid_lk, a_m, q_m, hv_cur
    isplitl []; · ipureintro; exact ⟨hmv, rfl⟩
    iframe Hreg Hsv Hcell Hcinv Ho_mgshr
  unshareKeyed _ {E γt a mv shrAux} hsub :=
    mutexGuardBorrow_unshare_aux (ρ := ρ) hsub
  adtProj := mutexGuardBorrowAdtProj τ
  hProjSend h := absurd h Bool.false_ne_true
  hProjTy idx _ gb _ := by
    unfold mutexGuardBorrowAdtProj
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
    unfold mutexGuardBorrowAdtOwn
    iintro ⟨%mid, %mgid, %γ_rd, %γ_pk, %γ_sh_lk, %γ_m, %cid_lk, %a_m, %q_m,
      %v_v, %hv_orig, %hv_cur, %vs_v,
      ⟨%hmv, %haux, %hvs, %hlen_v, %hsym, %hna⟩,
      Hsl_v, Hown_v, Ho_lk, Ho_m, Hmod, #Hreg, Hmg, Hrd, Hpk⟩
    imodintro
    have hrange : List.range (mutexGuardSpec ρ τ).regionArgs.length = [0] := rfl
    rw [hrange]
    iapply BI.BigSepL.bigSepL_singleton.mpr
    unfold mutexGuardBorrowAdtProj
    simp only [beq_self_eq_true, ↓reduceIte]
    iright
    iexists mid, mgid, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk, a_m, q_m, v_v, hv_orig, hv_cur, vs_v
    isplitl []; · ipureintro; exact ⟨hmv, trivial, hlen_v, hsym, hna⟩
    iframe Hsl_v Hown_v Ho_lk Ho_m Hmod Hreg Hmg Hrd Hpk
  hForgetVal idx _ := by
    cases idx with
    | zero => rfl
    | succ _ => simp [LLBC.adtForgetBackVal, LLBC.AdtSpec.regionBackModels]

/-! ### Open `SemAdtEnv` Wiring (`mutexBorrowAdtEnv` & `HasMutexBorrowAdtEnv`) -/

/-- Open `SemAdtEnv` supporting both borrow-free `τ` (delegating to `mutex3SemAdtEntry`/
    `mutexGuardSemAdtEntry`) and borrow-bearing `τ` (`mutex3BorrowSemAdtEntry`/
    `mutexGuardBorrowSemAdtEntry`). -/
def mutexBorrowAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF] : LLBC.Iris.SemAdtEnv hlc GF
  | s, args =>
    match args with
    | [(_, I_T)] =>
      match s.typeArgs, s.regionArgs with
      | .cons τ .nil, [] =>
        if hτ : s = mutexSpec τ then
          if τ.hasBorrows then
            cast (congrArg (LLBC.Iris.SemAdtEntry hlc GF) hτ.symm)
              (mutex3BorrowSemAdtEntry τ)
          else
            cast (congrArg (LLBC.Iris.SemAdtEntry hlc GF) hτ.symm)
              (mutex3SemAdtEntry τ I_T)
        else LLBC.Iris.SemAdtEntry.empty s
      | .cons τ .nil, [ρ] =>
        if hτ : s = mutexGuardSpec ρ τ then
          if τ.hasBorrows then
            cast (congrArg (LLBC.Iris.SemAdtEntry hlc GF) hτ.symm)
              (mutexGuardBorrowSemAdtEntry ρ τ)
          else
            cast (congrArg (LLBC.Iris.SemAdtEntry hlc GF) hτ.symm)
              (mutexGuardSemAdtEntry ρ τ I_T)
        else LLBC.Iris.SemAdtEntry.empty s
      | _, _ => LLBC.Iris.SemAdtEntry.empty s
    | _ => LLBC.Iris.SemAdtEntry.empty s

theorem mutexBorrowAdtEnv_wf {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF] :
    LLBC.Iris.WellFormedSemAdtEnv (mutexBorrowAdtEnv (hlc := hlc) (GF := GF)) :=
  LLBC.Iris.WellFormedSemAdtEnv.ofEntries _

@[simp]
theorem evalAdtSpecSem_mutex3_borrow {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    {τ : LLBC.Ty} (hbor : τ.hasBorrows = Bool.true) :
    LLBC.Iris.evalAdtSpecSem (mutexBorrowAdtEnv (hlc := hlc) (GF := GF)) (mutexSpec τ) =
      mutex3BorrowSemAdtEntry τ := by
  rw [LLBC.Iris.evalAdtSpecSem_eq]
  dsimp only [mutexBorrowAdtEnv, LLBC.Iris.evalTyListSem]
  have hta : (mutexSpec τ).typeArgs = .cons τ .nil := rfl
  have hra : (mutexSpec τ).regionArgs = [] := rfl
  rw [hta, hra]
  dsimp only [LLBC.Iris.evalTyListSem]
  rw [dite_eq_left_of_eq_true (eq_true rfl)]
  simp only [hbor, ↓reduceIte]
  exact cast_eq _ _

@[simp]
theorem evalAdtSpecSem_mutexGuard_borrow {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    (ρ : LLBC.RegionVar) {τ : LLBC.Ty} (hbor : τ.hasBorrows = Bool.true) :
    LLBC.Iris.evalAdtSpecSem (mutexBorrowAdtEnv (hlc := hlc) (GF := GF)) (mutexGuardSpec ρ τ) =
      mutexGuardBorrowSemAdtEntry ρ τ := by
  rw [LLBC.Iris.evalAdtSpecSem_eq]
  dsimp only [mutexBorrowAdtEnv, LLBC.Iris.evalTyListSem]
  have hta : (mutexGuardSpec ρ τ).typeArgs = .cons τ .nil := rfl
  have hra : (mutexGuardSpec ρ τ).regionArgs = [ρ] := rfl
  rw [hta, hra]
  dsimp only [LLBC.Iris.evalTyListSem]
  rw [dite_eq_left_of_eq_true (eq_true rfl)]
  simp only [hbor, ↓reduceIte]
  exact cast_eq _ _

@[simp]
theorem evalAdtSpecSem_mutex3_plain {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    {τ : LLBC.Ty} (hnb : τ.hasBorrows = Bool.false) :
    LLBC.Iris.evalAdtSpecSem (mutexBorrowAdtEnv (hlc := hlc) (GF := GF)) (mutexSpec τ) =
      mutex3SemAdtEntry τ (LLBC.Iris.evalTySem (mutexBorrowAdtEnv (hlc := hlc) (GF := GF)) τ) := by
  rw [LLBC.Iris.evalAdtSpecSem_eq]
  dsimp only [mutexBorrowAdtEnv, LLBC.Iris.evalTyListSem]
  have hta : (mutexSpec τ).typeArgs = .cons τ .nil := rfl
  have hra : (mutexSpec τ).regionArgs = [] := rfl
  rw [hta, hra]
  dsimp only [LLBC.Iris.evalTyListSem]
  rw [dite_eq_left_of_eq_true (eq_true rfl)]
  simp only [hnb, Bool.false_eq_true, ↓reduceIte]
  exact cast_eq _ _

@[simp]
theorem evalAdtSpecSem_mutexGuard_plain {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    (ρ : LLBC.RegionVar) {τ : LLBC.Ty} (hnb : τ.hasBorrows = Bool.false) :
    LLBC.Iris.evalAdtSpecSem (mutexBorrowAdtEnv (hlc := hlc) (GF := GF)) (mutexGuardSpec ρ τ) =
      mutexGuardSemAdtEntry ρ τ (LLBC.Iris.evalTySem (mutexBorrowAdtEnv (hlc := hlc) (GF := GF)) τ) := by
  rw [LLBC.Iris.evalAdtSpecSem_eq]
  dsimp only [mutexBorrowAdtEnv, LLBC.Iris.evalTyListSem]
  have hta : (mutexGuardSpec ρ τ).typeArgs = .cons τ .nil := rfl
  have hra : (mutexGuardSpec ρ τ).regionArgs = [ρ] := rfl
  rw [hta, hra]
  dsimp only [LLBC.Iris.evalTyListSem]
  rw [dite_eq_left_of_eq_true (eq_true rfl)]
  simp only [hnb, Bool.false_eq_true, ↓reduceIte]
  exact cast_eq _ _

/-- Abstract borrow-general ADT environment requirement for `Mutex<T>` / `MutexGuard<'ρ, T>`. -/
def HasMutexBorrowAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    (env : LLBC.Iris.SemAdtEnv hlc GF) : Prop :=
  (∀ τ : LLBC.Ty, τ.hasBorrows = Bool.true →
    LLBC.Iris.evalAdtSpecSem env (mutexSpec τ) = mutex3BorrowSemAdtEntry τ) ∧
  (∀ (ρ : LLBC.RegionVar) (τ : LLBC.Ty), τ.hasBorrows = Bool.true →
    LLBC.Iris.evalAdtSpecSem env (mutexGuardSpec ρ τ) = mutexGuardBorrowSemAdtEntry ρ τ) ∧
  (∀ τ : LLBC.Ty, τ.hasBorrows = Bool.false →
    LLBC.Iris.evalAdtSpecSem env (mutexSpec τ) = mutex3SemAdtEntry τ (LLBC.Iris.evalTySem env τ)) ∧
  (∀ (ρ : LLBC.RegionVar) (τ : LLBC.Ty), τ.hasBorrows = Bool.false →
    LLBC.Iris.evalAdtSpecSem env (mutexGuardSpec ρ τ) =
      mutexGuardSemAdtEntry ρ τ (LLBC.Iris.evalTySem env τ))

theorem mutexBorrowAdtEnv_hasMutexBorrowAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF] :
    HasMutexBorrowAdtEnv (mutexBorrowAdtEnv (hlc := hlc) (GF := GF)) :=
  ⟨fun _ h => evalAdtSpecSem_mutex3_borrow h,
   fun ρ _ h => evalAdtSpecSem_mutexGuard_borrow ρ h,
   fun _ h => evalAdtSpecSem_mutex3_plain h,
   fun ρ _ h => evalAdtSpecSem_mutexGuard_plain ρ h⟩

/-- Composable dynamic `SemAdtEnv` for borrow-bearing `Mutex<T>` / `MutexGuard<'ρ, T>`. -/
noncomputable def dynMutexBorrowAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] : LLBC.Iris.SemAdtEnv hlc GF :=
  @dite _ (Nonempty (MutexGuardGpreS GF)) (Classical.propDecidable _)
    (fun h => @mutexBorrowAdtEnv hlc GF _ (chosenMutexGuardGpreS GF h))
    (fun _ => LLBC.Iris.SemAdtEnv.empty)

theorem dynMutexBorrowAdtEnv_wf {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] :
    LLBC.Iris.WellFormedSemAdtEnv (dynMutexBorrowAdtEnv (hlc := hlc) (GF := GF)) := by
  unfold dynMutexBorrowAdtEnv
  by_cases h : Nonempty (MutexGuardGpreS GF)
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    exact @mutexBorrowAdtEnv_wf hlc GF _ (chosenMutexGuardGpreS GF h)
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    exact LLBC.Iris.WellFormedSemAdtEnv.empty

theorem dynMutexBorrowAdtEnv_eq {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] (h : Nonempty (MutexGuardGpreS GF)) :
    letI : MutexGuardGpreS GF := chosenMutexGuardGpreS GF h
    dynMutexBorrowAdtEnv (hlc := hlc) (GF := GF) = mutexBorrowAdtEnv (hlc := hlc) (GF := GF) := by
  unfold dynMutexBorrowAdtEnv
  rw [dite_eq_left_of_eq_true (eq_true h)]

end BorrowSemanticAdt

/-! ## Section 2: Borrow-General `SpecE` Magic Specs, Triggers, & Core `LWP` Hoare Triples -/

section BorrowMagicSpecs

theorem symTyMatchesOwn_refMut_region_iff (ρ₁ ρ₂ : LLBCSharp.RegionVar)
    (τ_in : LLBCSharp.Ty) (v : LLBC.Val) (hv : LLBCSharp.DataVal) :
    LLBCSharp.IrisWP.SymTyMatchesOwn (.refMut ρ₁ τ_in) v hv ↔
      LLBCSharp.IrisWP.SymTyMatchesOwn (.refMut ρ₂ τ_in) v hv := by
  constructor <;> intro h <;> cases h with
  | refMut his houter hnoshr hsz ht hplain hbor =>
    exact .refMut his houter hnoshr hsz ht hplain hbor

theorem P_mutex3_borrow_refMut_region_eq {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    (ρ₁ ρ₂ : LLBC.RegionVar) (τ_in : LLBC.Ty)
    (a : PL.Addr) (mid γ_rd γ_pk γ_sh_lk γ_m : _root_.Iris.GName) (cid_lk : LLBC.CellId) :
    P_mutex3_borrow (hlc := hlc) (GF := GF) (.refMut ρ₁ τ_in) a mid γ_rd γ_pk γ_sh_lk γ_m cid_lk =
      P_mutex3_borrow (hlc := hlc) (GF := GF) (.refMut ρ₂ τ_in) a mid γ_rd γ_pk γ_sh_lk γ_m cid_lk := by
  simp only [P_mutex3_borrow, LLBC.Ty.sizeof, LLBCSharp.toSymbolicTy,
    symTyMatchesOwn_refMut_region_iff ρ₁ ρ₂]

/-- Uniform mutex invariant predicate dispatching on `τ.hasBorrows`. -/
def P_mutex3_dispatch {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF]
    (τ : LLBC.Ty) (a : PL.Addr)
    (mid γ_rd γ_pk γ_sh_lk γ_m : _root_.Iris.GName) (cid_lk : LLBC.CellId) : IProp GF :=
  if τ.hasBorrows then
    P_mutex3_borrow τ a mid γ_rd γ_pk γ_sh_lk γ_m cid_lk
  else
    P_mutex3 τ (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ)
      a mid γ_rd γ_pk γ_sh_lk γ_m cid_lk

theorem P_mutex3_dispatch_timeless {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF]
    (τ : LLBC.Ty) (a : PL.Addr)
    (mid γ_rd γ_pk γ_sh_lk γ_m : _root_.Iris.GName) (cid_lk : LLBC.CellId) :
    BI.Timeless (PROP := IProp GF)
      (P_mutex3_dispatch (hlc := hlc) (GF := GF) τ a mid γ_rd γ_pk γ_sh_lk γ_m cid_lk) := by
  dsimp only [P_mutex3_dispatch]
  split
  · exact P_mutex3_borrow_timeless τ a mid γ_rd γ_pk γ_sh_lk γ_m cid_lk
  · exact P_mutex3_timeless τ _ a mid γ_rd γ_pk γ_sh_lk γ_m cid_lk

/-- Shared invariant token binding `(τ, mid, mgid)` to its `Mutex3` / `MutexGuard` state,
    supporting both plain and borrow-bearing `τ`. -/
def mutexGuardCinvTokBorrow {hlc : HasLC} {GF : BundledGFunctors}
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
      (P_mutex3_dispatch (hlc := hlc) (GF := GF) τ a_m mid γ_rd γ_pk γ_sh_lk γ_m cid_lk)

theorem mutexGuardCinvTokBorrow_agree {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF]
    {τ : LLBC.Ty} {mid mgid : _root_.Iris.GName}
    {γ_rd1 γ_pk1 γ_sh_lk1 γ_m1 : _root_.Iris.GName} {cid_lk1 : LLBC.CellId}
    {a_m1 : PL.Addr} {q_m1 : _root_.Iris.Qp} :
    ⊢@{IProp GF} mutexGuardCinvTokBorrow τ mid mgid -∗
      mutexGuardReg mgid (mid, γ_rd1, γ_pk1, γ_sh_lk1, γ_m1, cid_lk1, a_m1, q_m1) -∗
      mutex3RdReg mid γ_rd1 ∗
      mutex3GuardToken γ_rd1 mgid ∗
      _root_.Iris.CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_lk1) γ_sh_lk1
        (LLBC.Iris.P_pcell a_m1 .int cid_lk1 γ_sh_lk1) ∗
      _root_.Iris.CancelableInvariant.cinv ((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid) γ_m1
        (P_mutex3_dispatch (hlc := hlc) (GF := GF) τ a_m1 mid γ_rd1 γ_pk1 γ_sh_lk1 γ_m1 cid_lk1) := by
  iintro Htok #Hreg1
  iunfold mutexGuardCinvTokBorrow at Htok
  icases Htok with ⟨%γ_rd2, %γ_pk2, %γ_sh_lk2, %γ_m2, %cid_lk2, %a_m2, %q_m2,
    #Hreg2, #HrdReg, HrdTok, #Hc_lk2, #Hc_m2⟩
  icases mutexGuardReg_agree $$ Hreg1 Hreg2 with %heq
  simp only [Prod.mk.injEq] at heq
  rcases heq with ⟨_, hrd, hpk, hsh, hgm, hcid, ha, hq⟩
  subst hrd hpk hsh hgm hcid ha hq
  iframe HrdReg HrdTok Hc_lk2 Hc_m2

theorem mutexGuardCinvTokBorrow_refMut_region_eq {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF]
    (ρ₁ ρ₂ : LLBC.RegionVar) (τ_in : LLBC.Ty) (mid mgid : _root_.Iris.GName) :
    mutexGuardCinvTokBorrow (hlc := hlc) (GF := GF) (.refMut ρ₁ τ_in) mid mgid =
      mutexGuardCinvTokBorrow (hlc := hlc) (GF := GF) (.refMut ρ₂ τ_in) mid mgid := by
  have hdisp : ∀ a mid' γ_rd γ_pk γ_sh_lk γ_m cid_lk,
      P_mutex3_dispatch (hlc := hlc) (GF := GF) (.refMut ρ₁ τ_in) a mid' γ_rd γ_pk γ_sh_lk γ_m cid_lk =
        P_mutex3_dispatch (hlc := hlc) (GF := GF) (.refMut ρ₂ τ_in) a mid' γ_rd γ_pk γ_sh_lk γ_m cid_lk := by
    intro a mid' γ_rd γ_pk γ_sh_lk γ_m cid_lk
    simp only [P_mutex3_dispatch, LLBC.Ty.hasBorrows, ↓reduceIte]
    exact P_mutex3_borrow_refMut_region_eq ρ₁ ρ₂ τ_in a mid' γ_rd γ_pk γ_sh_lk γ_m cid_lk
  simp only [mutexGuardCinvTokBorrow, hdisp]

def mutex3BorrowLifeMagicSpec {hlc : HasLC} {GF : BundledGFunctors}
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
                mutexGuardCinvTokBorrow τ mid mgid)
          Post := fun
            | .inl hv, res => iprop(⌜toDataValD dt res = hv⌝)
            | .inr (_, hv), res => iprop(⌜toDataValD dt res = hv⌝) }
    | _, _, _ => none
  | _ => none

def mutex3BorrowMagicSpecs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    (γt : LLBC.ThreadId) : MagicSpecs GF SpecE where
  run c M Ψ :=
    if c.op = "lock_enter" ∨ c.op = "lock_exit" then
      (atomicOrHoare (E := SpecE) LLBC.Iris.syncN (mutex3LockAtomicSpec (GF := GF))
        (mutex3LockScopedSpec (hlc := hlc) (GF := GF))).run c M Ψ
    else
      (MagicSpecs.ofHoare (E := SpecE) (mutex3BorrowLifeMagicSpec γt)).run c M Ψ
  ne c M n _ _ h := by
    split
    · exact (atomicOrHoare (E := SpecE) LLBC.Iris.syncN (mutex3LockAtomicSpec (GF := GF))
        (mutex3LockScopedSpec (hlc := hlc) (GF := GF))).ne c M n h
    · exact (MagicSpecs.ofHoare (E := SpecE) (mutex3BorrowLifeMagicSpec γt)).ne c M n h
  wand_fupd c M Ψ₁ Ψ₂ := by
    split
    · exact (atomicOrHoare (E := SpecE) LLBC.Iris.syncN (mutex3LockAtomicSpec (GF := GF))
        (mutex3LockScopedSpec (hlc := hlc) (GF := GF))).wand_fupd c M Ψ₁ Ψ₂
    · exact (MagicSpecs.ofHoare (E := SpecE) (mutex3BorrowLifeMagicSpec γt)).wand_fupd c M Ψ₁ Ψ₂
  fupd_absorb c M Ψ := by
    split
    · exact (atomicOrHoare (E := SpecE) LLBC.Iris.syncN (mutex3LockAtomicSpec (GF := GF))
        (mutex3LockScopedSpec (hlc := hlc) (GF := GF))).fupd_absorb c M Ψ
    · exact (MagicSpecs.ofHoare (E := SpecE) (mutex3BorrowLifeMagicSpec γt)).fupd_absorb c M Ψ
  mask_mono c _ _ hsub Ψ := by
    split
    · exact (atomicOrHoare (E := SpecE) LLBC.Iris.syncN (mutex3LockAtomicSpec (GF := GF))
        (mutex3LockScopedSpec (hlc := hlc) (GF := GF))).mask_mono c hsub Ψ
    · exact (MagicSpecs.ofHoare (E := SpecE) (mutex3BorrowLifeMagicSpec γt)).mask_mono c hsub Ψ

def mutexGuardBorrowMagicSpec {hlc : HasLC} {GF : BundledGFunctors}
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
              mutexGuardCinvTokBorrow τ mid p.2) }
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
            iprop(mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv ∗
              mutexGuardCinvTokBorrow τ mid mgid)
          Post := fun hv r => iprop(⌜LLBC.toDataValD τ_D r = hv⌝) }
    | _, _, _ => none
  | _ => none

def mutexGuardBorrowAllMagicSpecs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    (γt : LLBC.ThreadId) : MagicSpecs GF SpecE :=
  MagicSpecs.ofDomains fun d =>
    if d = "mutex3" then mutex3BorrowMagicSpecs γt
    else if d = "mutexguard" then MagicSpecs.ofHoare (E := SpecE) (mutexGuardBorrowMagicSpec γt)
    else MagicSpecs.empty

def HasMutexBorrowMagicSpecs {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    (MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE) : Prop :=
  (∀ γt c M Ψ, c.domain = "mutex3" →
    (MSpecs γt).run c M Ψ ⊢ (mutex3BorrowMagicSpecs γt).run c M Ψ) ∧
  (∀ γt c M Ψ, c.domain = "mutexguard" →
    (MSpecs γt).run c M Ψ ⊢ (MagicSpecs.ofHoare (E := SpecE) (mutexGuardBorrowMagicSpec γt)).run c M Ψ)

theorem hasMutexBorrowMagicSpecs_self {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF] :
    HasMutexBorrowMagicSpecs (mutexGuardBorrowAllMagicSpecs (hlc := hlc) (GF := GF)) := by
  constructor
  · intro γt c M Ψ hc
    dsimp only [mutexGuardBorrowAllMagicSpecs, MagicSpecs.ofDomains]
    rw [hc]; simp only [↓reduceIte]
    exact BI.entails_refl
  · intro γt c M Ψ hc
    dsimp only [mutexGuardBorrowAllMagicSpecs, MagicSpecs.ofDomains]
    rw [hc]
    have hne : (("mutexguard" : String) = "mutex3") = False := by decide
    simp only [hne, ↓reduceIte]
    exact BI.entails_refl

def MutexBorrowMagicSpecsIn {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    (γt : LLBC.ThreadId) (MSpec : MagicSpecs GF SpecE) : Prop :=
  (∀ c M Ψ, c.domain = "mutex3" →
    (mutex3BorrowMagicSpecs γt).run c M Ψ ⊢ MSpec.run c M Ψ) ∧
  (∀ c M Ψ, c.domain = "mutexguard" →
    (MagicSpecs.ofHoare (E := SpecE) (mutexGuardBorrowMagicSpec γt)).run c M Ψ ⊢ MSpec.run c M Ψ)

theorem mutexBorrowMagicSpecsIn_self {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    (γt : LLBC.ThreadId) :
    MutexBorrowMagicSpecsIn γt (mutexGuardBorrowAllMagicSpecs (hlc := hlc) (GF := GF) γt) := by
  constructor
  · intro c M Ψ hc
    dsimp only [mutexGuardBorrowAllMagicSpecs, MagicSpecs.ofDomains]
    rw [hc]; simp only [↓reduceIte]
    exact BI.entails_refl
  · intro c M Ψ hc
    dsimp only [mutexGuardBorrowAllMagicSpecs, MagicSpecs.ofDomains]
    rw [hc]
    have hne : (("mutexguard" : String) = "mutex3") = False := by decide
    simp only [hne, ↓reduceIte]
    exact BI.entails_refl

theorem wpWith_mutex3Borrow_unpack {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hm : HasMutexBorrowMagicSpecs MSpecs)
    {E : CoPset} {Φ_panic : IProp GF} (c : SpecCall) {Ψ : SpecE.O c → IProp GF}
    (hdom : c.domain = "mutex3")
    (hnop : ¬ (c.op = "lock_enter" ∨ c.op = "lock_exit"))
    (s : HoareMagicSpec GF SpecE c)
    (hs : mutex3BorrowLifeMagicSpec (hlc := hlc) (GF := GF) γt c = some s) :
    wpWith (MSpecs γt) E Φ_panic (SpecE.call c.domain c.op c.args c.ret c.extra) Ψ ⊢
      |={E}=> ∃ x : s.Idx, s.Pre x ∗
        (∀ r : SpecE.O c, s.Post x r ={E}=∗ Ψ r) := by
  dsimp only [SpecE.call]
  rw [wpWith_trigger_inr (E := SpecE)]
  refine BI.entails_trans (hm.1 γt c E Ψ hdom) ?_
  dsimp only [mutex3BorrowMagicSpecs]
  simp only [hnop, ↓reduceIte, MagicSpecs.ofHoare, hs]
  exact BI.entails_refl

theorem wpWith_mutex3Borrow_lock_unpack {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hm : HasMutexBorrowMagicSpecs MSpecs)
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
  dsimp only [mutex3BorrowMagicSpecs]
  simp only [hop, ↓reduceIte, atomicOrHoare, hsH, MagicSpecs.ofAtomic, MagicSpecs.ofHoare]
  iintro H
  imod H
  icases H with (HA | HH)
  · imod HA; imodintro; ileft; iexact HA
  · imod HH; imodintro; iright; iexact HH

theorem wpWith_mutexguardBorrow_unpack {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hm : HasMutexBorrowMagicSpecs MSpecs)
    {E : CoPset} {Φ_panic : IProp GF} (c : SpecCall) {Ψ : SpecE.O c → IProp GF}
    (hdom : c.domain = "mutexguard")
    (s : HoareMagicSpec GF SpecE c)
    (hs : mutexGuardBorrowMagicSpec (hlc := hlc) (GF := GF) γt c = some s) :
    wpWith (MSpecs γt) E Φ_panic (SpecE.call c.domain c.op c.args c.ret c.extra) Ψ ⊢
      |={E}=> ∃ x : s.Idx, s.Pre x ∗
        (∀ r : SpecE.O c, s.Post x r ={E}=∗ Ψ r) := by
  dsimp only [SpecE.call]
  rw [wpWith_trigger_inr (E := SpecE)]
  refine BI.entails_trans (hm.2 γt c E Ψ hdom) ?_
  simp only [MagicSpecs.ofHoare, hs]
  exact BI.entails_refl

theorem hasMutexBorrowMagicSpecs_of_gs_eq {hlc : HasLC} {GF : BundledGFunctors}
    [invGS : _root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {inst₁ inst₂ : LLBC.Iris.LLBCGS hlc GF} (h : inst₁ = inst₂)
    {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE} :
    @HasMutexBorrowMagicSpecs hlc GF inst₁ invGS _ MSpecs →
    @HasMutexBorrowMagicSpecs hlc GF inst₂ invGS _ MSpecs := by
  subst h; exact id

/-! ### High-Level ITree Trigger Specs (`MutexBorrowMagicSpecsIn`) -/

theorem wp_mutex3_new_borrow_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hm : MutexBorrowMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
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
  dsimp only [mutex3BorrowMagicSpecs]
  simp only [show ¬ (("new" : String) = "lock_enter" ∨ "new" = "lock_exit") by decide,
    ↓reduceIte, MagicSpecs.ofHoare, mutex3BorrowLifeMagicSpec]
  imodintro
  iexists (toDataVal (toSymbolicTy τ) x)
  isplitl []
  · ipureintro; exact ⟨rfl, hdt⟩
  · iintro %mid ⟨%mid', %hm_eq, Hmod, Hlf⟩
    subst hm_eq
    imodintro; iframe Hmod Hlf

theorem wp_mutex3_lock_borrow_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hm : MutexBorrowMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (mid : Nat) (x : eraseTy (toSymbolicTy τ)) :
    let hv := toDataVal (toSymbolicTy τ) x;
    ⊢@{IProp GF} ⌜LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ -∗
      mutex3Model mid (1 : _root_.Iris.Qp).half (hv, 0) -∗
      mutex3LockFlag mid (1 : _root_.Iris.Qp).half false -∗
      wpWith MSpec M Φ_panic (mutex3LockCore τ mid)
        (fun p : Nat × Nat => iprop(⌜p.1 = mid⌝ ∗
          mutexGuardModel p.2 (1 : _root_.Iris.Qp).half hv ∗
          mutexGuardCinvTokBorrow τ mid p.2 ∗
          mutex3LockFlag mid (1 : _root_.Iris.Qp).half true)) := by
  intro hv
  iintro %hdt Hmod Hlf
  dsimp only [mutex3LockCore, SpecE.call]
  rw [wpWith_bind_eq, wpWith_trigger_inr (E := SpecE)]
  iapply (hm.1 _ M _ (rfl : _ = "mutex3"))
  dsimp only [mutex3BorrowMagicSpecs]
  simp only [_root_.true_or, ↓reduceIte, atomicOrHoare, MagicSpecs.ofAtomic,
    mutex3LockScopedSpec, mutex3LockAtomicSpec_enter]
  imodintro
  ileft
  imodintro
  iapply (_root_.Iris.fupd_mask_intro _root_.Iris.Std.LawfulSet.empty_subset)
  iintro Hmask
  iexists hv
  isplitl [Hmod Hlf]
  · isplitl []; · ipureintro; exact ⟨trivial, hdt⟩
    · iframe Hmod Hlf
  · iintro %z ⟨%hz, Hlf'⟩
    imod Hmask
    have hhv_z : toDataVal (toSymbolicTy τ) (UnsafeCellLib.dataToEraseTy (toSymbolicTy τ) z) = hv := by
      rw [UnsafeCellLib.toDataVal_dataToEraseTy]; exact hz
    rw [hhv_z, wpWith_trigger_inr (E := SpecE)]
    iapply (hm.2 _ M _ (rfl : _ = "mutexguard"))
    simp only [MagicSpecs.ofHoare, mutexGuardBorrowMagicSpec]
    imodintro; iexists ()
    isplitl []
    · ipureintro; trivial
    · imodintro; imodintro
      iintro %p ⟨%hp1, Hmg, Htok⟩
      imodintro
      isplit
      · ipureintro; exact hp1
      · iframe Hmg Htok Hlf'

theorem wp_guard_deref_mut_borrow_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hm : MutexBorrowMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (mid mgid : Nat) (x_cur : eraseTy (toSymbolicTy τ)) :
    let hv_cur := toDataVal (toSymbolicTy τ) x_cur;
    ⊢@{IProp GF} mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur -∗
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
  simp only [MagicSpecs.ofHoare, mutexGuardBorrowMagicSpec]
  imodintro; iexists hv_cur
  isplitl [Hmg]; · iexact Hmg
  · iintro %z_cur %hz
    rw [wpWith_ret]
    imodintro; imodintro
    isplit
    · ipureintro; rw [UnsafeCellLib.toDataVal_dataToEraseTy]; exact hz
    · iintro %x_new
      dsimp only [SpecE.call]
      rw [wpWith_bind_eq, wpWith_trigger_inr (E := SpecE)]
      iapply (hm.2 _ M _ (rfl : _ = "mutexguard"))
      simp only [MagicSpecs.ofHoare, mutexGuardBorrowMagicSpec]
      imodintro; iexists ()
      isplitl []; · ipureintro; trivial
      · iintro %_ Hmg'
        rw [wpWith_ret]
        imodintro; imodintro
        isplit
        · ipureintro; rfl
        · iexact Hmg'

theorem wp_guard_drop_borrow_trigger {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hm : MutexBorrowMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (τ : LLBC.Ty) (mid mgid : Nat) (hv_cur : LLBCSharp.DataVal) :
    ⊢@{IProp GF}
      ⌜LLBCSharp.DataValHasTy hv_cur (eraseTyData (toSymbolicTy τ))⌝ -∗
      mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur -∗
      mutexGuardCinvTokBorrow τ mid mgid -∗
      mutex3LockFlag mid (1 : _root_.Iris.Qp).half true -∗
      wpWith MSpec M Φ_panic (guardDropCore τ (mid, mgid))
        (fun _ => iprop(mutex3Model mid (1 : _root_.Iris.Qp).half (hv_cur, 0) ∗
          mutex3LockFlag mid (1 : _root_.Iris.Qp).half false)) := by
  iintro %hdt Hmg Htok Hlf
  dsimp only [guardDropCore, SpecE.call]
  rw [wpWith_bind_eq, wpWith_trigger_inr (E := SpecE)]
  iapply (hm.2 _ M _ (rfl : _ = "mutexguard"))
  simp only [MagicSpecs.ofHoare, mutexGuardBorrowMagicSpec]
  imodintro; iexists hv_cur
  isplitl [Hmg Htok]; · iframe Hmg Htok
  · iintro %r %hr
    rw [wpWith_trigger_inr (E := SpecE)]
    imodintro
    iapply (hm.1 _ M _ (rfl : _ = "mutex3"))
    dsimp only [mutex3BorrowMagicSpecs]
    simp only [_root_.or_true, ↓reduceIte, atomicOrHoare, MagicSpecs.ofAtomic,
      mutex3LockScopedSpec, mutex3LockAtomicSpec_exit]
    imodintro; ileft; imodintro
    iapply (_root_.Iris.fupd_mask_intro _root_.Iris.Std.LawfulSet.empty_subset)
    iintro Hmask
    iexists ()
    isplitl [Hlf]
    · isplitl []
      · ipureintro
        rw [UnsafeCellLib.toDataVal_dataToEraseTy]
        rwa [hr]
      · iexact Hlf
    · iintro %_ Hout
      irevert Hout
      rw [UnsafeCellLib.toDataVal_dataToEraseTy, hr]
      iintro ⟨Hmod, Hlf'⟩
      imod Hmask; imodintro; iframe Hmod Hlf'

end BorrowMagicSpecs

/-! ### Core Borrow-General `LWP` Hoare Triples -/

section BorrowCoreLWP

private theorem singletonGuardMap_get_empty_local (k : _root_.Iris.GName) :
    _root_.Iris.Std.PartialMap.get? (M := NatMapF) (Std.empty : NatMapF Unit) k = none :=
  _root_.Iris.Std.LawfulPartialMap.get?_empty (M := NatMapF) k

private theorem singletonGuardMap_get_some_local {mgid k : _root_.Iris.GName} {v : Unit}
    (h : _root_.Iris.Std.PartialMap.get? (M := NatMapF) (singletonGuardMap mgid) k = some v) :
    k = mgid := by
  dsimp only [singletonGuardMap] at h
  by_cases hk : k = mgid
  · exact hk
  · rw [_root_.Iris.Std.LawfulPartialMap.get?_insert_ne (M := NatMapF) (Ne.symm hk)] at h
    rw [singletonGuardMap_get_empty_local] at h
    cases h

private theorem singletonGuardMap_delete_eq_local (mgid : _root_.Iris.GName) :
    _root_.Iris.Std.PartialMap.delete (M := NatMapF) (singletonGuardMap mgid) mgid =
      (_root_.Iris.Std.PartialMap.empty : NatMapF Unit) := by
  apply (_root_.Iris.Std.LawfulPartialMap.equiv_iff_eq (M := NatMapF)).mp
  intro k
  by_cases hk : k = mgid
  · subst hk
    rw [_root_.Iris.Std.LawfulPartialMap.get?_delete_eq (M := NatMapF) rfl,
      singletonGuardMap_get_empty_local]
  · dsimp only [singletonGuardMap]
    rw [_root_.Iris.Std.LawfulPartialMap.get?_delete_ne (M := NatMapF) (Ne.symm hk)]
    rw [_root_.Iris.Std.LawfulPartialMap.get?_insert_ne (M := NatMapF) (Ne.symm hk)]

private theorem wp_callWrap_bind_local {hlc : HasLC} {s : Stuckness} {E : CoPset}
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

private def P_mutex3_borrow_lk {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    (τ : LLBC.Ty) (a : PL.Addr) (mid γ_rd γ_pk γ_sh_lk γ_m : _root_.Iris.GName)
    (_cid_lk : LLBC.CellId) (lk_val : Int) : IProp GF :=
  if lk_val = 0 then iprop%
    (∃ (v : LLBC.Val) (hv : LLBCSharp.DataVal) (vs_v : PL.PLVal) (q_idle : _root_.Iris.Qp),
      ⌜vs_v.length = τ.sizeof ∧
        LLBCSharp.IrisWP.SymTyMatchesOwn (toSymbolicTy τ) v hv ∧
        valHasNoAdt v = Bool.true⌝ ∗
      (a.shift 1 ↦slice vs_v) ∗
      ownValNoAdt v vs_v ∗
      mutex3Model mid (1 : _root_.Iris.Qp).half (hv, 0) ∗
      mutex3LockFlag mid (1 : _root_.Iris.Qp).half false ∗
      (γ_rd ↪●MAP (_root_.Iris.Std.PartialMap.empty : NatMapF Unit)) ∗
      mutexPark γ_pk 1 q_idle)
  else iprop%
    (⌜lk_val = 1⌝ ∗
      ((∃ (mgid : _root_.Iris.GName) (hv_orig : LLBCSharp.DataVal) (q_m : _root_.Iris.Qp),
          mutex3Model mid (1 : _root_.Iris.Qp).half (hv_orig, 1) ∗
          mutex3LockFlag mid (1 : _root_.Iris.Qp).half true ∗
          (γ_rd ↪●MAP singletonGuardMap mgid) ∗
          mutexPark γ_pk (1 : _root_.Iris.Qp).half q_m.half ∗
          _root_.Iris.CancelableInvariant.own γ_sh_lk q_m.half ∗
          _root_.Iris.CancelableInvariant.own γ_m q_m.half) ∨
       (∃ (mgid : _root_.Iris.GName) (v : LLBC.Val) (hv_cur : LLBCSharp.DataVal)
          (vs_v : PL.PLVal) (q_idle : _root_.Iris.Qp),
          ⌜vs_v.length = τ.sizeof ∧
            LLBCSharp.IrisWP.SymTyMatchesOwn (toSymbolicTy τ) v hv_cur ∧
            valHasNoAdt v = Bool.true⌝ ∗
          (a.shift 1 ↦slice vs_v) ∗
          ownValNoAdt v vs_v ∗
          mutex3Model mid (1 : _root_.Iris.Qp).half (hv_cur, 1) ∗
          mutex3LockFlag mid (1 : _root_.Iris.Qp).half true ∗
          (γ_rd ↪●MAP singletonGuardMap mgid) ∗
          mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur ∗
          mutexPark γ_pk 1 q_idle)))

private theorem P_mutex3_borrow_lk_close {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    (τ : LLBC.Ty) (a : PL.Addr) (mid γ_rd γ_pk γ_sh_lk γ_m : _root_.Iris.GName)
    (cid_lk : LLBC.CellId) (lk' : Int) :
    ⊢@{IProp GF}
      LLBC.Iris.pcellFrag cid_lk (some [.lit (.int lk')]) -∗
      P_mutex3_borrow_lk τ a mid γ_rd γ_pk γ_sh_lk γ_m cid_lk lk' -∗
      P_mutex3_borrow τ a mid γ_rd γ_pk γ_sh_lk γ_m cid_lk := by
  iintro Hfrag Hbody
  unfold P_mutex3_borrow
  by_cases h0 : lk' = 0
  · subst h0
    irevert Hbody; dsimp only [P_mutex3_borrow_lk]; simp only [↓reduceIte]; iintro Hbody
    ileft
    icases Hbody with ⟨%v, %hv, %vs_v, %q_idle, %hp, Hsl, Hown, Hmod, Hlf, Hrd, Hpk⟩
    iexists v, hv, vs_v, q_idle
    isplitl []; · ipureintro; exact hp
    iframe Hfrag Hsl Hown Hmod Hlf Hrd Hpk
  · irevert Hbody; dsimp only [P_mutex3_borrow_lk]; simp only [h0, ↓reduceIte]
    iintro ⟨%hlk1, (Hlk | Hleak)⟩
    · subst hlk1
      iright; ileft
      icases Hlk with ⟨%mgid, %hv, %q_m, Hmod, Hlf, Hrd, Hpk, Ho_lk, Ho_m⟩
      iexists mgid, hv, q_m
      iframe Hfrag Hmod Hlf Hrd Hpk Ho_lk Ho_m
    · subst hlk1
      iright; iright
      icases Hleak with ⟨%mgid, %v, %hv, %vs_v, %q_idle, %hp, Hsl, Hown, Hmod, Hlf, Hrd, Hmg, Hpk⟩
      iexists mgid, v, hv, vs_v, q_idle
      isplitl []; · ipureintro; exact hp
      iframe Hfrag Hsl Hown Hmod Hlf Hrd Hmg Hpk

private theorem mutex3_borrow_cinvs_lk_acc {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    {τ : LLBC.Ty} {E : CoPset} (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {a_m : PL.Addr} {cid_lk : LLBC.CellId}
    {mid γ_rd γ_pk γ_sh_lk γ_m : _root_.Iris.GName} {q_lk q_m : _root_.Iris.Qp} :
    ⊢@{IProp GF}
      _root_.Iris.CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_lk) γ_sh_lk
        (LLBC.Iris.P_pcell a_m .int cid_lk γ_sh_lk) -∗
      _root_.Iris.CancelableInvariant.own γ_sh_lk q_lk -∗
      _root_.Iris.CancelableInvariant.cinv ((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid) γ_m
        (P_mutex3_borrow τ a_m mid γ_rd γ_pk γ_sh_lk γ_m cid_lk) -∗
      _root_.Iris.CancelableInvariant.own γ_m q_m ={E,
        (E \ ↑((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid)) \ ↑(LLBC.Iris.pcellN .@ cid_lk)}=∗
      ∃ lk_val : Int,
        _root_.Iris.CancelableInvariant.own γ_m q_m ∗
        (a_m ↦cell .lit (.int lk_val)) ∗
        P_mutex3_borrow_lk τ a_m mid γ_rd γ_pk γ_sh_lk γ_m cid_lk lk_val ∗
        (∀ lk' : Int,
          (a_m ↦cell .lit (.int lk')) -∗
          P_mutex3_borrow_lk τ a_m mid γ_rd γ_pk γ_sh_lk γ_m cid_lk lk'
          ={(E \ ↑((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid)) \ ↑(LLBC.Iris.pcellN .@ cid_lk), E}=∗
            _root_.Iris.CancelableInvariant.own γ_sh_lk q_lk) := by
  iintro #Hc_lk Ho_lk #Hc_m Ho_m
  have hsub_m : ↑((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid) ⊆ E :=
    CoPset.subseteq_trans (libSyncN_sub_syncN_idx 0 mid) hsub
  have hsub_p : ↑(LLBC.Iris.pcellN .@ cid_lk) ⊆ E \ ↑((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid) :=
    pcellN_cid_sub_diff_libSyncN cid_lk 0 mid hsub
  haveI := P_mutex3_borrow_timeless (hlc := hlc) (GF := GF) τ a_m mid γ_rd γ_pk γ_sh_lk γ_m cid_lk
  imod (_root_.Iris.CancelableInvariant.acc hsub_m) $$ Hc_m Ho_m with ⟨>Hbody_m, Ho_m, Hclose_m⟩
  iunfold P_mutex3_borrow at Hbody_m
  icases Hbody_m with (⟨%v₀, %hv₀, %vs₀, %q_idle₀, %hp₀, Hfrag_lk, Hsl₀, Hown₀, Hmod₀, Hlf₀, Hrd₀, Hpk₀⟩ |
      ⟨%mgid₀, %hv₀, %q_m₀, Hfrag_lk, Hmod₀, Hlf₀, Hrd₀, Hpk₀, Ho_lk₀, Ho_m₀⟩ |
      ⟨%mgid₀, %v₀, %hv₀, %vs₀, %q_idle₀, %hp₀, Hfrag_lk, Hsl₀, Hown₀, Hmod₀, Hlf₀, Hrd₀, Hmg₀, Hpk₀⟩)
  · imod (LLBC.Iris.pcell_atomic_acc (τ := .int) hsub_p) $$ Hc_lk Ho_lk Hfrag_lk
      with ⟨%hlen, Hsl, Hclose_p⟩
    icases (PL.Iris.pointsToSlice_singleton a_m (.own 1) (.lit (.int 0))).mp $$ Hsl with Hcell
    imodintro
    iexists 0
    iframe Ho_m Hcell
    isplitl [Hsl₀ Hown₀ Hmod₀ Hlf₀ Hrd₀ Hpk₀]
    · dsimp only [P_mutex3_borrow_lk]; simp only [↓reduceIte]
      iexists v₀, hv₀, vs₀, q_idle₀
      isplitl []; · ipureintro; exact hp₀
      iframe Hsl₀ Hown₀ Hmod₀ Hlf₀ Hrd₀ Hpk₀
    · iintro %lk' Hcell' Hbody'
      icases (PL.Iris.pointsToSlice_singleton a_m (.own 1) (.lit (.int lk'))).mpr $$ Hcell' with Hsl'
      have hlen' : ([PL.Cell.lit (PL.Lit.int lk')] : PL.PLVal).length = LLBC.Ty.int.sizeof := rfl
      imod Hclose_p $$ %([.lit (.int lk')]) %hlen' Hsl' with ⟨Hfrag', Ho_lk'⟩
      imod Hclose_m $$ [Hfrag' Hbody'] with -
      · inext; iapply (P_mutex3_borrow_lk_close τ a_m mid γ_rd γ_pk γ_sh_lk γ_m cid_lk lk') $$ Hfrag' Hbody'
      imodintro; iexact Ho_lk'
  · imod (LLBC.Iris.pcell_atomic_acc (τ := .int) hsub_p) $$ Hc_lk Ho_lk Hfrag_lk
      with ⟨%hlen, Hsl, Hclose_p⟩
    icases (PL.Iris.pointsToSlice_singleton a_m (.own 1) (.lit (.int 1))).mp $$ Hsl with Hcell
    imodintro
    iexists 1
    iframe Ho_m Hcell
    isplitl [Hmod₀ Hlf₀ Hrd₀ Hpk₀ Ho_lk₀ Ho_m₀]
    · dsimp only [P_mutex3_borrow_lk]
      simp only [show ¬ ((1 : Int) = 0) by decide, ↓reduceIte]
      isplitl []; · ipureintro; trivial
      ileft; iexists mgid₀, hv₀, q_m₀
      iframe Hmod₀ Hlf₀ Hrd₀ Hpk₀ Ho_lk₀ Ho_m₀
    · iintro %lk' Hcell' Hbody'
      icases (PL.Iris.pointsToSlice_singleton a_m (.own 1) (.lit (.int lk'))).mpr $$ Hcell' with Hsl'
      have hlen' : ([PL.Cell.lit (PL.Lit.int lk')] : PL.PLVal).length = LLBC.Ty.int.sizeof := rfl
      imod Hclose_p $$ %([.lit (.int lk')]) %hlen' Hsl' with ⟨Hfrag', Ho_lk'⟩
      imod Hclose_m $$ [Hfrag' Hbody'] with -
      · inext; iapply (P_mutex3_borrow_lk_close τ a_m mid γ_rd γ_pk γ_sh_lk γ_m cid_lk lk') $$ Hfrag' Hbody'
      imodintro; iexact Ho_lk'
  · imod (LLBC.Iris.pcell_atomic_acc (τ := .int) hsub_p) $$ Hc_lk Ho_lk Hfrag_lk
      with ⟨%hlen, Hsl, Hclose_p⟩
    icases (PL.Iris.pointsToSlice_singleton a_m (.own 1) (.lit (.int 1))).mp $$ Hsl with Hcell
    imodintro
    iexists 1
    iframe Ho_m Hcell
    isplitl [Hsl₀ Hown₀ Hmod₀ Hlf₀ Hrd₀ Hmg₀ Hpk₀]
    · dsimp only [P_mutex3_borrow_lk]
      simp only [show ¬ ((1 : Int) = 0) by decide, ↓reduceIte]
      isplitl []; · ipureintro; trivial
      iright; iexists mgid₀, v₀, hv₀, vs₀, q_idle₀
      isplitl []; · ipureintro; exact hp₀
      iframe Hsl₀ Hown₀ Hmod₀ Hlf₀ Hrd₀ Hmg₀ Hpk₀
    · iintro %lk' Hcell' Hbody'
      icases (PL.Iris.pointsToSlice_singleton a_m (.own 1) (.lit (.int lk'))).mpr $$ Hcell' with Hsl'
      have hlen' : ([PL.Cell.lit (PL.Lit.int lk')] : PL.PLVal).length = LLBC.Ty.int.sizeof := rfl
      imod Hclose_p $$ %([.lit (.int lk')]) %hlen' Hsl' with ⟨Hfrag', Ho_lk'⟩
      imod Hclose_m $$ [Hfrag' Hbody'] with -
      · inext; iapply (P_mutex3_borrow_lk_close τ a_m mid γ_rd γ_pk γ_sh_lk γ_m cid_lk lk') $$ Hfrag' Hbody'
      imodintro; iexact Ho_lk'

private theorem wp_mutex3_borrow_spin_loop {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    {τ : LLBC.Ty} (hsub : ↑LLBC.Iris.syncN ⊆ E)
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
        (P_mutex3_borrow τ a_m mid γ_rd γ_pk γ_sh_lk γ_m cid_lk) -∗
      (⟨b_m, 0⟩ ↦cell .ptr a_m) -∗
      (∃ c_cas : PL.Cell, ⟨b_cas, 0⟩ ↦cell c_cas) -∗
      _root_.Iris.CancelableInvariant.own γ_sh_lk q -∗
      _root_.Iris.CancelableInvariant.own γ_m q -∗
      ((|={E \ ↑LLBC.Iris.syncN, ∅}=>
          ∃ hv_log : LLBCSharp.DataVal,
            ⌜LLBCSharp.DataValHasTy hv_log dt⌝ ∗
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
            ⌜LLBCSharp.DataValHasTy (toDataValD dt r) dt⌝ -∗
            _root_.Iris.CancelableInvariant.own idx.γ_u idx.q_u -∗
            idx.P (toDataValD dt r) ={E}=∗ Φ_after r))) -∗
      WP (PL.Iris.Expr.loop loopBody loopBody) @ st; E {{ w,
        ∃ (r : eraseDataTy dt) (v : LLBC.Val) (hv : LLBCSharp.DataVal)
          (vs_v : PL.PLVal) (mgid : _root_.Iris.GName),
          ⌜w = .val [.lit .unit] ∧ vs_v.length = τ.sizeof ∧
            LLBCSharp.IrisWP.SymTyMatchesOwn (toSymbolicTy τ) v hv ∧
            valHasNoAdt v = Bool.true ∧ toDataValD dt r = hv⌝ ∗
          (⟨b_m, 0⟩ ↦cell .ptr a_m) ∗
          (⟨b_cas, 0⟩ ↦cell PL.Cell.true) ∗
          (a_m.shift 1 ↦slice vs_v) ∗
          ownValNoAdt v vs_v ∗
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
  imod (mutex3_borrow_cinvs_lk_acc (τ := τ) hsub) $$ Hc_lk Ho_lk_acc Hc_m Ho_m_acc
    with ⟨%lk_val, Ho_m_acc, Hcell_lk, Hbody, Hclose_lk⟩
  by_cases hlk : lk_val = 0
  · subst hlk
    dsimp only [P_mutex3_borrow_lk]; simp only [↓reduceIte]
    icases Hbody with ⟨%v, %hv, %vs_v, %q_idle, ⟨%hlen_v, %hsym, %hna⟩,
      Hsl_v, Hown_v, Hmod_inv, Hlf_inv, Hrd_map, Hpk_m⟩
    imod (mutexPark_park_split (γ_pk := γ_pk) (q_old := q_idle) (q_new := q.half)) $$ Hpk_m
      with ⟨Hpk_inv, Hpk_own⟩
    imod (mutexGuardState_alloc (mid, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk, a_m, q) hv) with
      ⟨%mgid, #Hreg, Hmg1, Hmg2⟩
    imod (_root_.Iris.ghost_map_insert (H := NatMapF) mgid ()
        (singletonGuardMap_get_empty_local mgid)) $$ Hrd_map with ⟨Hrd_map', Hrd_full⟩
    irevert Hrd_map'
    rw [show (Std.insert (Std.empty : NatMapF Unit) mgid () : NatMapF Unit) = singletonGuardMap mgid from rfl]
    iintro Hrd_map'
    isplit_half Hrd_full with Hrd1 Hrd2
    obtain ⟨r_raw, hr_eq⟩ := exists_of_dataValHasTy hsym.valHasType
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
        Hmod_inv Hmod_cli with ⟨Hmod_inv', Hmod_own⟩
      imod (mutex3LockFlag_update (by rw [_root_.Iris.Qp.half_add_half]) true) $$
        Hlf_inv Hlf_cli with ⟨Hlf_inv', Hlf_done⟩
      imod Hcommit $$ %r_raw %hr_eq Hlf_done with Hmask_back
      imod Hback_sync
      imodintro
      iapply (PL.Iris.wp_cas_eq (addr := a_m) (c := .lit (.int 0))
        (c_exp := .lit (.int 0)) (c_des := .lit (.int 1)) rfl) $$ Hcell_lk
      iintro !> Hcell_lk'
      imod Hclose_lk $$ %1 Hcell_lk' [Hmod_inv' Hlf_inv' Hrd_map' Hpk_inv Ho_lk_park Ho_m_park]
        with Ho_lk_acc'
      · simp only [show ¬ ((1 : Int) = 0) by decide, ↓reduceIte]
        isplitl []; · ipureintro; trivial
        ileft
        iexists mgid, hv, q
        iframe Hmod_inv' Hlf_inv' Hrd_map' Hpk_inv Ho_lk_park Ho_m_park
      imod Hmask_back with HΦ
      imodintro
      pl_steps
      iapply PL.Iris.wp_loop_brk_zero
      iintro !>
      iexists r_raw, v, hv, vs_v, mgid
      isplitl []
      · ipureintro; exact ⟨rfl, hlen_v, hsym, hna, hr_eq⟩
      iframe Hbm_c Hbcas_c Hsl_v Hown_v Ho_lk_acc' Ho_m_acc Hmod_own Hreg Hmg1 Hmg2 Hrd1 Hrd2 Hpk_own HΦ
    · icases Hsc with ⟨%idx, #Hc_u, Ho_u, HL_old, Hpost_sc⟩
      have hsub_u := userAmgN_sub_diff_mutex3 hsub mid cid_lk
      haveI := scopeMutexBody3_timeless mid idx.P idx.L_inv idx.hp_tl idx.hl_tl
      imod (_root_.Iris.CancelableInvariant.acc hsub_u) $$ Hc_u Ho_u with ⟨>Hbody_u, Ho_u', Hclose_u⟩
      iunfold scopeMutexBody3 at Hbody_u
      icases Hbody_u with (Hleft | Hright)
      · icases Hleft with ⟨%hv_u, Hlf_cli, Hmod_cli, HP_u⟩
        icases mutex3Model_agree $$ Hmod_inv Hmod_cli with %heq_hv
        injection heq_hv with heq_hv'
        subst heq_hv'
        imod (mutex3Model_update (by rw [_root_.Iris.Qp.half_add_half]) (hv, 1)) $$
          Hmod_inv Hmod_cli with ⟨Hmod_inv', Hmod_own⟩
        imod (mutex3LockFlag_update (by rw [_root_.Iris.Qp.half_add_half]) true) $$
          Hlf_inv Hlf_cli with ⟨Hlf_inv', Hlf_done⟩
        imod Hclose_u $$ [Hlf_done HL_old] with -
        · inext; unfold scopeMutexBody3; iright; iframe Hlf_done HL_old
        imodintro
        iapply (PL.Iris.wp_cas_eq (addr := a_m) (c := .lit (.int 0))
          (c_exp := .lit (.int 0)) (c_des := .lit (.int 1)) rfl) $$ Hcell_lk
        iintro !> Hcell_lk'
        imod Hclose_lk $$ %1 Hcell_lk' [Hmod_inv' Hlf_inv' Hrd_map' Hpk_inv Ho_lk_park Ho_m_park]
          with Ho_lk_acc'
        · simp only [show ¬ ((1 : Int) = 0) by decide, ↓reduceIte]
          isplitl []; · ipureintro; trivial
          ileft; iexists mgid, hv, q
          iframe Hmod_inv' Hlf_inv' Hrd_map' Hpk_inv Ho_lk_park Ho_m_park
        imod Hpost_sc $$ %r_raw [] Ho_u' [HP_u] with HΦ
        · ipureintro; rw [hr_eq]; exact hsym.valHasType
        · rw [hr_eq]; iexact HP_u
        imodintro
        pl_steps
        iapply PL.Iris.wp_loop_brk_zero
        iintro !>
        iexists r_raw, v, hv, vs_v, mgid
        isplitl []
        · ipureintro; exact ⟨rfl, hlen_v, hsym, hna, hr_eq⟩
        iframe Hbm_c Hbcas_c Hsl_v Hown_v Ho_lk_acc' Ho_m_acc Hmod_own Hreg Hmg1 Hmg2 Hrd1 Hrd2 Hpk_own HΦ
      · icases Hright with ⟨Hlf_u, _⟩
        icases mutex3LockFlag_agree $$ Hlf_inv Hlf_u with %habs
        cases habs
  · imodintro
    iapply (PL.Iris.wp_cas_ne (addr := a_m) (c := .lit (.int lk_val))
      (c_exp := .lit (.int 0)) (c_des := .lit (.int 1))
      (by intro h; injection h with h; injection h with h; exact hlk h))
      $$ Hcell_lk
    iintro !> Hcell_lk'
    imod Hclose_lk $$ %lk_val Hcell_lk' [Hbody] with Ho_lk_acc'
    · iexact Hbody
    icombine_half Ho_lk_acc' Ho_lk_park as Ho_lk'
    icombine_half Ho_m_acc Ho_m_park as Ho_m'
    imodintro
    pl_steps
    iapply PL.Iris.wp_loop_cont_zero
    iintro !>
    iapply IH $$ Hbm_c [Hbcas_c] Ho_lk' Ho_m' Hreq
    · iexists PL.Cell.false; iexact Hbcas_c

theorem mutex_new_borrow_wp {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [instGS : LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hm : HasMutexBorrowMagicSpecs MSpecs) {Φ_panic : IProp GF} {Φ : PL.Iris.RtVal → IProp GF}
    (τ : LLBC.Ty)
    (hadt_m : LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
      (mutexSpec τ) = mutex3BorrowSemAdtEntry τ)
    (v_arg_llbc : LLBC.Val) (hv_x : LLBCSharp.DataVal) (vs_in : PL.PLVal)
    (hsym : LLBCSharp.IrisWP.SymTyMatchesOwn (toSymbolicTy τ) v_arg_llbc hv_x)
    (hna : valHasNoAdt v_arg_llbc = Bool.true)
    (hlen_vs : vs_in.length = τ.sizeof)
    {calleeEnv : PL.Iris.VarEnv} {b_x retBlock : PL.BlockId}
    (h_x : calleeEnv "x" = some b_x) (h_ret : calleeEnv "ret" = some retBlock)
    (name : String := "mutex_new") :
    ⊢@{IProp GF}
      (retBlock ↦sz (1 + τ.sizeof)) -∗
      (⟨retBlock, 0⟩ ↦slice List.replicate (1 + τ.sizeof) .bot) -∗
      (b_x ↦sz τ.sizeof) -∗
      (⟨b_x, 0⟩ ↦slice vs_in) -∗
      ownValNoAdt v_arg_llbc vs_in -∗
      LeanDev.ITree.Iris.wpWith (MSpecs γt) E Φ_panic
        (SpecE.call "mutex3" "new" [hv_x] (.data (.adt "Mutex" .nat)) (some (1, .bot τ)))
        (fun mid => iprop(
          ∀ (vs_ret : PL.PLVal) (v_ret_llbc : LLBC.Val),
            ⌜vs_ret = .lit (.int 0) :: vs_in ∧
              vs_ret.length = (mutexSpec τ).sizeof ∧
              v_ret_llbc.sizeof = (mutexSpec τ).sizeof ∧
              LLBCSharp.IrisWP.SymTyMatchesOwn (.adt (mutexSpec τ)) v_ret_llbc
                (.adt "Mutex" (.nat mid))⌝ -∗
            LLBC.Iris.ownVal γt v_ret_llbc vs_ret -∗
            |={E}=> Φ (.val vs_ret))) -∗
      LLBC.Iris.LWP γt
        (PL.Iris.Expr.callWrap [b_x] retBlock (1 + τ.sizeof)
          (PL.Iris.toRuntimeStmt calleeEnv (mutexNewPLDeclOf τ name).body))
        st E Φ := by
  iintro Hret_sz Hret_sl Hbx_sz Hbx_sl Hown_in Hwp
  iapply LLBC.Iris.fupd_lwp
  imod (LLBC.Iris.pcell_alloc (GF := GF) [.lit (.int 0)]) with ⟨%cid_lk, Hauth_lk, Hfrag_lk, Hpark_lk⟩
  imod (_root_.Iris.ghost_map_alloc_empty (K := _root_.Iris.GName)
      (V := Unit) (H := NatMapF)) with ⟨%γ_rd, Hmap⟩
  imod (mutexPark_alloc (GF := GF)) with ⟨%γ_pk, Hpk⟩
  imod (mutex3Model_alloc (GF := GF) γ_rd (hv_x, 0)) with ⟨%mid, #HrdReg, Hm1, Hm2, Hlf1, Hlf2⟩
  let s_new : HoareMagicSpec GF SpecE
      (SpecCall.mk "mutex3" "new" [hv_x] (some (1, .bot τ)) (.data (.adt "Mutex" .nat))) :=
    { Idx := DataVal,
      Pre := fun hv => iprop(⌜hv = hv_x ∧ LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝),
      Post := fun hv res => iprop(∃ mid' : _root_.Iris.GName,
        ⌜res = mid'⌝ ∗ mutex3Model mid' (1 : _root_.Iris.Qp).half (hv, 0) ∗
        mutex3LockFlag mid' (1 : _root_.Iris.Qp).half false) }
  imod (wpWith_mutex3Borrow_unpack hm
      (SpecCall.mk "mutex3" "new" [hv_x] (some (1, .bot τ)) (.data (.adt "Mutex" .nat)))
      rfl (by simp) s_new (by simp [s_new, mutex3BorrowLifeMagicSpec]))
      $$ Hwp with ⟨%hv_idx, ⟨%hhv_eq, _⟩, Hpost⟩
  dsimp only [s_new] at hv_idx hhv_eq
  have hhv_eq' : hv_idx = hv_x := hhv_eq
  dsimp only [s_new]
  subst hv_idx
  ispecialize Hpost $$ %mid [Hm2 Hlf2]
  · iexists mid; isplitl []; · ipureintro; rfl
    · iframe Hm2 Hlf2
  imod Hpost with Hcont
  imodintro
  iapply LLBC.Iris.lwp_of_wp
  iapply _root_.Iris.wp_fupd
  let ownAux : LLBC.ModelVal := .prod (.nat cid_lk) (.prod (.nat γ_rd) (.nat γ_pk))
  let vs_ret : PL.PLVal := .lit (.int 0) :: vs_in
  let v_ret_llbc : LLBC.Val := .adt (mutexSpec τ) (.nat mid) ownAux vs_ret
  have hlen_vs_ret : vs_ret.length = (mutexSpec τ).sizeof := by
    simp [vs_ret, mutexSpec_sizeof, hlen_vs]; omega
  have hsz_v_ret : v_ret_llbc.sizeof = (mutexSpec τ).sizeof := by
    simp [v_ret_llbc, LLBC.Val.sizeof, mutexSpec_sizeof]
  have hsym_ret : LLBCSharp.IrisWP.SymTyMatchesOwn (.adt (mutexSpec τ)) v_ret_llbc
      (.adt "Mutex" (.nat mid)) :=
    .adt (LLBC.AdtSpec.EqUpToRegions.refl _) (by dsimp only [mutexSpec]; exact .nat mid)
      hlen_vs_ret (fun _ => rfl)
  ihave Hown_ret : LLBC.Iris.ownVal (GF := GF) γt v_ret_llbc vs_ret
      $$ [Hown_in Hauth_lk Hfrag_lk Hpark_lk Hmap Hm1 Hlf1 Hpk]
  · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
    isplitl []; · ipureintro; exact ⟨rfl, hlen_vs_ret⟩
    erw [hadt_m]
    isplitl []; · ipureintro; exact hlen_vs_ret
    dsimp only [mutex3BorrowSemAdtEntry, mutex3BorrowAdtOwn]
    ileft
    iexists mid, γ_rd, γ_pk, cid_lk, v_arg_llbc, hv_x, vs_in
    isplitl []
    · ipureintro
      refine ⟨rfl, rfl, rfl, hlen_vs, hsym, hna⟩
    iframe HrdReg Hauth_lk Hfrag_lk Hown_in Hm1 Hlf1 Hmap Hpk
    iexists 1; iexact Hpark_lk
  dsimp only [mutexNewPLDeclOf]
  iapply (wp_mutex3_new_pl_body (st := st) (E := E) (sz := τ.sizeof) (vs_x := vs_in)
    (Φ := fun w => iprop(|={E}=> Φ w))
    τ.sizeof_pos hlen_vs h_x h_ret) $$ Hret_sz Hret_sl [Hbx_sz Hbx_sl]
  · rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, hlen_vs]; iframe Hbx_sz Hbx_sl
  · iintro !>
    rw [hhv_eq']
    iapply Hcont $$ %vs_ret %v_ret_llbc [] Hown_ret
    ipureintro; exact ⟨rfl, hlen_vs_ret, hsz_v_ret, hsym_ret⟩

private theorem mutex3_borrow_lock_proj_recover {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {E : CoPset} (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {τ : LLBC.Ty}
    (hadt_m : LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
      (mutexSpec τ) = mutex3BorrowSemAdtEntry τ)
    (hadt_g : LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
      (mutexGuardSpec 0 τ) = mutexGuardBorrowSemAdtEntry 0 τ)
    {mid mgid γ_rd γ_pk γ_sh_lk γ_m : _root_.Iris.GName} {cid_lk : LLBC.CellId}
    {a_m : PL.Addr} {q : _root_.Iris.Qp} {u_m : LLBC.Val} {ownAux_g : LLBC.ModelVal}
    {shrAux_m : LLBC.ModelVal} :
    ⊢@{IProp GF}
      mutex3RdReg mid γ_rd -∗
      mutexGuardReg mgid (mid, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk, a_m, q) -∗
      _root_.Iris.CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_lk) γ_sh_lk
        (LLBC.Iris.P_pcell a_m .int cid_lk γ_sh_lk) -∗
      _root_.Iris.CancelableInvariant.cinv ((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid) γ_m
        (P_mutex3_borrow τ a_m mid γ_rd γ_pk γ_sh_lk γ_m cid_lk) -∗
      ⌜u_m = LLBC.Val.adtShr (mutexSpec τ) (.nat mid) shrAux_m ∧
        shrAux_m = .prod (.nat cid_lk) (.prod (.nat γ_rd) (.prod (.nat γ_pk)
          (.prod (.nat γ_sh_lk) (.nat γ_m))))⌝ -∗
      LLBCSharp.IrisWP.concreteProjShr γt 0
        [(LLBCSharp.Ty.adt (mutexGuardSpec 0 τ),
          LLBC.Val.adt (mutexGuardSpec 0 τ) (.prod (.nat mid) (.nat mgid)) ownAux_g [.ptr a_m])] ={E}=∗
      LLBC.Iris.shrValCells γt q a_m u_m := by
  iintro #HrdReg #Hreg #Hc_lk #Hc_m ⟨%hum, %hshr⟩ Hproj
  irevert Hproj
  unfold LLBCSharp.IrisWP.concreteProjShr LLBCSharp.IrisWP.ProjResShr
  rw [LLBCSharp.IrisWP.ProjResShrCore_adt,
    show LLBCSharp.IrisWP.adtShrBackIdxs [0] (mutexGuardSpec 0 τ) = [0] from rfl]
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
  dsimp only [mutexGuardBorrowSemAdtEntry]
  unfold mutexGuardBorrowAdtProj
  simp only [beq_self_eq_true, ↓reduceIte]
  haveI := P_mutex3_borrow_timeless (hlc := hlc) (GF := GF) τ a_m mid γ_rd γ_pk γ_sh_lk γ_m cid_lk
  iintro (Hd | Hf)
  · icases Hd with ⟨%mid', %mgid', %γ_rd', %γ_pk', %γ_sh_lk', %γ_m', %cid_lk', %a_m', %q',
      ⟨%hkey, -⟩, #Hreg', Ho_lk_full, Ho_m_full⟩
    injection hkey with hm1 hm2
    injection hm1 with hm1; injection hm2 with hm2
    subst hm1 hm2
    icases mutexGuardReg_agree $$ Hreg Hreg' with %heq_reg
    simp only [Prod.mk.injEq] at heq_reg
    rcases heq_reg with ⟨_, rfl, rfl, rfl, rfl, rfl, _, rfl⟩
    rw [hum]
    dsimp only [LLBC.Iris.shrValCells]
    rw [hadt_m]
    dsimp only [mutex3BorrowSemAdtEntry]
    unfold mutex3BorrowAdtShr
    imodintro
    iexists mid, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk
    isplitl []; · ipureintro; exact ⟨rfl, hshr⟩
    iframe HrdReg Hc_lk Ho_lk_full Hc_m Ho_m_full
  · icases Hf with ⟨%mid', %mgid', %γ_rd', %γ_pk', %γ_sh_lk', %γ_m', %cid_lk',
      %a_m', %q', %v_v, %hv_orig, %hv_cur, %vs_v,
      ⟨%hkey, _, %hlen_v, %hsym_v, %hna_v⟩,
      Hsl_v, Hown_v, Ho_lk_h, Ho_m_h, Hmod_f, #Hreg', Hmg_f, Hrd_f, Hpk_h⟩
    injection hkey with hm1 hm2
    injection hm1 with hm1; injection hm2 with hm2
    subst hm1 hm2
    icases mutexGuardReg_agree $$ Hreg Hreg' with %heq_reg
    simp only [Prod.mk.injEq] at heq_reg
    rcases heq_reg with ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hsub_m : ↑((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid) ⊆ E :=
      CoPset.subseteq_trans (libSyncN_sub_syncN_idx 0 mid) hsub
    imod (_root_.Iris.CancelableInvariant.acc hsub_m) $$ Hc_m Ho_m_h with ⟨>Hbody, Ho_m_h', Hclose_m⟩
    iunfold P_mutex3_borrow at Hbody
    icases Hbody with (Hu | Hlk | Hleak)
    · icases Hu with ⟨%_, %_, %_, %_, -, -, -, -, -, -, -, Hpk_u⟩
      iexfalso
      iapply (mutexPark_gt_one_false (by
        have : (1 : _root_.Iris.Qp).val = 1 := rfl
        have : ((1 : _root_.Iris.Qp).half).val = 1 / 2 := _root_.Iris.Qp.val_half 1
        grind)) $$ Hpk_u Hpk_h
    · icases Hlk with ⟨%mgid_lk, %hv_orig_lk, %q_lk, Hflk, Hmod_lk, Hlf_lk, Hrd_map, Hpk_lk, Ho_lk_lk, Ho_m_lk⟩
      icases _root_.Iris.ghost_map_lookup $$ Hrd_map Hrd_f with %hlook
      have hmg_eq : mgid = mgid_lk := singletonGuardMap_get_some_local hlook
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
      imod Hclose_m $$ [Hflk Hsl_v Hown_v Hmod_leak Hlf_lk Hrd_map Hmg_f Hpk_full] with -
      · inext
        unfold P_mutex3_borrow
        iright; iright
        iexists mgid, v_v, hv_cur, vs_v, 1
        isplitl []; · ipureintro; exact ⟨hlen_v, hsym_v, hna_v⟩
        iframe Hflk Hsl_v Hown_v Hmod_leak Hlf_lk Hrd_map Hmg_f Hpk_full
      icombine_half Ho_lk_h Ho_lk_lk as Ho_lk_full
      icombine_half Ho_m_h' Ho_m_lk as Ho_m_full
      rw [hum]
      dsimp only [LLBC.Iris.shrValCells]
      rw [hadt_m]
      dsimp only [mutex3BorrowSemAdtEntry]
      unfold mutex3BorrowAdtShr
      imodintro
      iexists mid, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk
      isplitl []; · ipureintro; exact ⟨rfl, hshr⟩
      iframe HrdReg Hc_lk Ho_lk_full Hc_m Ho_m_full
    · icases Hleak with ⟨%_, %_, %_, %_, %_, -, -, -, -, -, -, -, -, Hpk_l⟩
      iexfalso
      iapply (mutexPark_gt_one_false (by
        have : (1 : _root_.Iris.Qp).val = 1 := rfl
        have : ((1 : _root_.Iris.Qp).half).val = 1 / 2 := _root_.Iris.Qp.val_half 1
        grind)) $$ Hpk_l Hpk_h

theorem mutex_lock_borrow_wp {hlc : HasLC} {st : Stuckness} {E : CoPset}
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {GF : BundledGFunctors} [instGS : LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hm : HasMutexBorrowMagicSpecs MSpecs) {Φ_panic : IProp GF} {Φ : PL.Iris.RtVal → IProp GF}
    (τ_in τ_sig : LLBC.Ty) (hbor_sig : τ_sig.hasBorrows = Bool.true)
    (hdt_eq : eraseTyData (toSymbolicTy τ_in) = eraseTyData (toSymbolicTy τ_sig))
    (hinv_eq : ∀ a m γ_rd γ_pk γ_sh_lk γ_m cid_lk,
      P_mutex3_borrow (hlc := hlc) (GF := GF) τ_in a m γ_rd γ_pk γ_sh_lk γ_m cid_lk =
        P_mutex3_borrow (hlc := hlc) (GF := GF) τ_sig a m γ_rd γ_pk γ_sh_lk γ_m cid_lk)
    (hadt_m : LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
      (mutexSpec τ_in) = mutex3BorrowSemAdtEntry τ_in)
    (hadt_g : LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
      (mutexGuardSpec 0 τ_in) = mutexGuardBorrowSemAdtEntry 0 τ_in)
    {mid : Nat} {a_m : PL.Addr} {q : _root_.Iris.Qp} {shrAux_m : LLBC.ModelVal}
    {calleeEnv : PL.Iris.VarEnv} {b_m b_cas retBlock : PL.BlockId}
    (h_m : calleeEnv "m" = some b_m) (h_cas : calleeEnv "cas_ok" = some b_cas)
    (h_ret : calleeEnv "ret" = some retBlock) (name : String := "mutex_lock") :
    ⊢@{IProp GF}
      mutex3BorrowAdtShr τ_in γt q a_m (.nat mid) shrAux_m -∗
      (retBlock ↦sz 1) -∗
      (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      (b_m ↦sz 1) -∗
      (⟨b_m, 0⟩ ↦slice [.ptr a_m]) -∗
      (b_cas ↦sz 1) -∗
      (⟨b_cas, 0⟩ ↦slice [.bot]) -∗
      LeanDev.ITree.Iris.wpWith (MSpecs γt) E Φ_panic
        (mutex3LockCore τ_sig mid)
        (fun p => iprop(
          ∀ (mgid : Nat) (ownAux_g : LLBC.ModelVal),
            ⌜p = (mid, mgid)⌝ -∗
            LLBC.Iris.ownVal γt
              (.adt (mutexGuardSpec 0 τ_in) (.prod (.nat mid) (.nat mgid)) ownAux_g [.ptr a_m])
              [.ptr a_m] -∗
            (∀ u_m : LLBC.Val,
              ⌜u_m = LLBC.Val.adtShr (mutexSpec τ_in) (.nat mid) shrAux_m⌝ -∗
              LLBCSharp.IrisWP.concreteProjShr γt 0
                [(LLBCSharp.Ty.adt (mutexGuardSpec 0 τ_in),
                  LLBC.Val.adt (mutexGuardSpec 0 τ_in) (.prod (.nat mid) (.nat mgid)) ownAux_g [.ptr a_m])] ={E}=∗
              LLBC.Iris.shrValCells γt q a_m u_m) -∗
            |={E}=> Φ (.val [.ptr a_m]))) -∗
      LLBC.Iris.LWP γt
        (PL.Iris.Expr.callWrap [b_m, b_cas] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv (mutexLockPLDeclOf name).body))
        st E Φ := by
  iintro Hshr Hret_sz Hret_sl Hbm_sz Hbm_sl Hbcas_sz Hbcas_sl Hwp
  unfold mutex3BorrowAdtShr
  icases Hshr with ⟨%mid', %γ_rd, %γ_pk, %γ_sh_lk, %γ_m, %cid_lk,
    ⟨%hmv, %hshr⟩, #HrdReg, #Hc_lk, Ho_lk, #Hc_m, Ho_m⟩
  injection hmv with hmid_eq; subst hmid_eq
  iapply LLBC.Iris.fupd_lwp
  irevert Hwp
  dsimp only [mutex3LockCore]
  rw [wpWith_bind_eq]
  iintro Hwp
  imod (wpWith_mutex3Borrow_lock_unpack hm
      (SpecCall.mk "mutex3" "lock_enter" [.adt "Mutex" (.nat mid)] (some (1, .bot τ_sig))
        (.data (eraseTyData (toSymbolicTy τ_sig))))
      rfl (Or.inl rfl) _ rfl) $$ Hwp with Hlock_req
  imodintro
  iapply LLBC.Iris.lwp_of_wp
  iapply _root_.Iris.wp_fupd
  icases (PL.Iris.pointsToSlice_singleton ⟨b_m, 0⟩ (.own 1) (.ptr a_m)).mp $$ Hbm_sl with Hbm_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_cas, 0⟩ (.own 1) .bot).mp $$ Hbcas_sl with Hbcas_c
  icases (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) .bot).mp $$ Hret_sl with Hret_c
  iapply (wp_callWrap_bind_local (lbs := [b_m, b_cas]) (retBlock := retBlock) (retSz := 1))
  dsimp only [mutexLockPLDeclOf, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [h_m, h_cas, h_ret]
  dsimp only
  iapply PL.Iris.wp_seq
  let cast_r : eraseDataTy (eraseTyData (toSymbolicTy τ_in)) →
      eraseDataTy (eraseTyData (toSymbolicTy τ_sig)) :=
    cast (congrArg eraseDataTy hdt_eq)
  let cast_r_inv : eraseDataTy (eraseTyData (toSymbolicTy τ_sig)) →
      eraseDataTy (eraseTyData (toSymbolicTy τ_in)) :=
    cast (congrArg eraseDataTy hdt_eq.symm)
  let Φ_after : eraseDataTy (eraseTyData (toSymbolicTy τ_in)) → IProp GF :=
    fun r => iprop(
      LeanDev.ITree.Iris.wpWith (MSpecs γt) E Φ_panic
        (SpecE.call "mutexguard" "new"
          [.adt "Mutex" (.nat mid),
            toDataVal (toSymbolicTy τ_sig) (UnsafeCellLib.dataToEraseTy (toSymbolicTy τ_sig) (cast_r r))]
          (.data (.adt "MutexGuard" (.prod .nat .nat))) (some (1, .bot τ_sig)))
        (fun p => iprop(
          ∀ (mgid : Nat) (ownAux_g : LLBC.ModelVal),
            ⌜p = (mid, mgid)⌝ -∗
            LLBC.Iris.ownVal γt
              (.adt (mutexGuardSpec 0 τ_in) (.prod (.nat mid) (.nat mgid)) ownAux_g [.ptr a_m])
              [.ptr a_m] -∗
            (∀ u_m : LLBC.Val,
              ⌜u_m = LLBC.Val.adtShr (mutexSpec τ_in) (.nat mid) shrAux_m⌝ -∗
              LLBCSharp.IrisWP.concreteProjShr γt 0
                [(LLBCSharp.Ty.adt (mutexGuardSpec 0 τ_in),
                  LLBC.Val.adt (mutexGuardSpec 0 τ_in) (.prod (.nat mid) (.nat mgid)) ownAux_g [.ptr a_m])] ={E}=∗
              LLBC.Iris.shrValCells γt q a_m u_m) -∗
            |={E}=> Φ (.val [.ptr a_m]))))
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
      ∃ (r : eraseDataTy (eraseTyData (toSymbolicTy τ_in)))
        (v : LLBC.Val) (hv : LLBCSharp.DataVal)
        (vs_v : PL.PLVal) (mgid : _root_.Iris.GName),
        ⌜w = .val [.lit .unit] ∧ vs_v.length = τ_in.sizeof ∧
          LLBCSharp.IrisWP.SymTyMatchesOwn (toSymbolicTy τ_in) v hv ∧
          valHasNoAdt v = Bool.true ∧
          LLBC.toDataValD (eraseTyData (toSymbolicTy τ_in)) r = hv⌝ ∗
        (⟨b_m, 0⟩ ↦cell .ptr a_m) ∗
        (⟨b_cas, 0⟩ ↦cell PL.Cell.true) ∗
        (a_m.shift 1 ↦slice vs_v) ∗
        ownValNoAdt v vs_v ∗
        _root_.Iris.CancelableInvariant.own γ_sh_lk q.half ∗
        _root_.Iris.CancelableInvariant.own γ_m q.half ∗
        mutex3Model mid (1 : _root_.Iris.Qp).half (hv, 1) ∗
        mutexGuardReg mgid (mid, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk, a_m, q) ∗
        mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv ∗
        mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv ∗
        mutex3GuardToken γ_rd mgid ∗
        mutex3GuardToken γ_rd mgid ∗
        mutexPark γ_pk (1 : _root_.Iris.Qp).half q.half ∗
        Φ_after r }} $$ [Hbm_c Hbcas_c Ho_lk Ho_m Hlock_req]
  · have hcast_inv : ∀ r_in, cast_r (cast_r_inv r_in) = r_in := by
      intro r_in
      have h : ∀ (d₁ d₂ : LLBC.DataTy) (heq : d₁ = d₂) (x : eraseDataTy d₂),
          cast (congrArg eraseDataTy heq) (cast (congrArg eraseDataTy heq.symm) x) = x := by
        intro _ _ h x; subst h; rfl
      exact h _ _ hdt_eq r_in
    have htoData_eq : ∀ r_sig,
        LLBC.toDataValD (eraseTyData (toSymbolicTy τ_in)) (cast_r_inv r_sig) =
          LLBC.toDataValD (eraseTyData (toSymbolicTy τ_sig)) r_sig := by
      intro r_sig
      have h : ∀ (d₁ d₂ : LLBC.DataTy) (heq : d₁ = d₂) (x : eraseDataTy d₂),
          LLBC.toDataValD d₁ (cast (congrArg eraseDataTy heq.symm) x) = LLBC.toDataValD d₂ x := by
        intro _ _ h x; subst h; rfl
      exact h _ _ hdt_eq r_sig
    iapply (wp_mutex3_borrow_spin_loop (st := st) (b_cas := b_cas) (τ := τ_in) hsub Φ_after)
      $$ Hc_lk Hc_m Hbm_c [Hbcas_c] Ho_lk Ho_m [Hlock_req]
    · iexists PL.Cell.bot; iexact Hbcas_c
    · icases Hlock_req with (Hau | Hsc)
      · ileft
        rw [mutex3LockAtomicSpec_enter]
        imod Hau with ⟨%hv_log, ⟨⟨%_, %hdt_log⟩, Hmod_log, Hlf_log⟩, Hclose_log⟩
        imodintro; iexists hv_log
        isplitl []; · ipureintro; rwa [hdt_eq]
        iframe Hmod_log Hlf_log
        iintro %r %hr Hlf_done
        have hclose' :
            (LLBC.toDataValD (eraseTyData (toSymbolicTy τ_sig)) (cast_r r) = hv_log) := by
          have h : ∀ (d₁ d₂ : LLBC.DataTy) (heq : d₁ = d₂) (x : eraseDataTy d₁),
              LLBC.toDataValD d₂ (cast (congrArg eraseDataTy heq) x) = LLBC.toDataValD d₁ x := by
            intro _ _ h x; subst h; rfl
          rw [h _ _ hdt_eq r]; exact hr
        imod Hclose_log $$ %(cast_r r) [Hlf_done] with Hwp_new
        · isplitl []; · ipureintro; exact hclose'
          · iexact Hlf_done
        dsimp only [Φ_after]; iexact Hwp_new
      · iright
        icases Hsc with ⟨%idx, ⟨%_, #Hcu, Hou, HL⟩, Hpost_sc⟩
        iexists idx
        isplitl []; · iexact Hcu
        iframe Hou HL
        iintro %r %hdt_r Hou' HP
        have hval_eq : LLBC.toDataValD (eraseTyData (toSymbolicTy τ_sig)) (cast_r r) =
            LLBC.toDataValD (eraseTyData (toSymbolicTy τ_in)) r := by
          have h : ∀ (d₁ d₂ : LLBC.DataTy) (heq : d₁ = d₂) (x : eraseDataTy d₁),
              LLBC.toDataValD d₂ (cast (congrArg eraseDataTy heq) x) = LLBC.toDataValD d₁ x := by
            intro _ _ h x; subst h; rfl
          exact h _ _ hdt_eq r
        have hdt_sig' : LLBCSharp.DataValHasTy
            (LLBC.toDataValD (eraseTyData (toSymbolicTy τ_sig)) (cast_r r))
            (eraseTyData (toSymbolicTy τ_sig)) := by
          rw [hval_eq, ← hdt_eq]
          exact hdt_r
        imod Hpost_sc $$ %(cast_r r) [Hou' HP] with Hwp_new
        · isplitl []; · ipureintro; exact hdt_sig'
          · rw [hval_eq]; iframe Hou' HP
        dsimp only [Φ_after]; imodintro; iexact Hwp_new
  iapply _root_.Iris.wp_wand_r
  isplitl [Hspin]; · iexact Hspin
  iintro %w ⟨%r, %v_v, %hv, %vs_v, %mgid, ⟨%hw, %hlen_v, %hsym_v, %hna_v, %hr_eq⟩,
      Hbm_c, Hbcas_c, Hsl_v, Hown_v, Ho_lk_h, Ho_m_h, Hmod_own, #Hreg, Hmg1, Hmg2,
      Hrd1, Hrd2, Hpk_own, Hwp_new⟩
  subst hw
  iintro !>
  have hv_eq : toDataVal (toSymbolicTy τ_sig) (UnsafeCellLib.dataToEraseTy (toSymbolicTy τ_sig) (cast_r r)) = hv := by
    rw [UnsafeCellLib.toDataVal_dataToEraseTy]
    have h : ∀ (d₁ d₂ : LLBC.DataTy) (heq : d₁ = d₂) (x : eraseDataTy d₁),
        LLBC.toDataValD d₂ (cast (congrArg eraseDataTy heq) x) = LLBC.toDataValD d₁ x := by
      intro _ _ h x; subst h; rfl
    rw [h _ _ hdt_eq r, hr_eq]
  irevert Hwp_new; dsimp only [Φ_after]; rw [hv_eq]; iintro Hwp_new
  iapply _root_.Iris.fupd_wp
  imod (wpWith_mutexguardBorrow_unpack hm
      (SpecCall.mk "mutexguard" "new" [.adt "Mutex" (.nat mid), hv] (some (1, .bot τ_sig))
        (.data (.adt "MutexGuard" (.prod .nat .nat))))
      rfl
      { Idx := Unit,
        Pre := fun _ => iprop(True),
        Post := fun _ (p : Nat × Nat) =>
          iprop(⌜p.1 = mid⌝ ∗ mutexGuardModel p.2 (1 : _root_.Iris.Qp).half hv ∗
            mutexGuardCinvTokBorrow τ_sig mid p.2) }
      (by simp [mutexGuardBorrowMagicSpec])) $$ Hwp_new with ⟨%_, _, Hpost_new⟩
  ispecialize Hpost_new $$ %(mid, mgid) [Hmg2 Hrd2]
  · isplitl []; · ipureintro; rfl
    iframe Hmg2
    unfold mutexGuardCinvTokBorrow
    iexists γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk, a_m, q
    iframe Hreg HrdReg Hrd2 Hc_lk
    have hdisp : P_mutex3_dispatch (hlc := hlc) (GF := GF) τ_sig a_m mid γ_rd γ_pk γ_sh_lk γ_m cid_lk =
        P_mutex3_borrow τ_in a_m mid γ_rd γ_pk γ_sh_lk γ_m cid_lk := by
      simp [P_mutex3_dispatch, hbor_sig, hinv_eq]
    rw [hdisp]; iexact Hc_m
  imod Hpost_new with Hcont
  imodintro
  pl_steps
  let ownAux_g : LLBC.ModelVal :=
    .prod (.nat γ_rd) (.prod (.nat γ_pk) (.prod (.nat γ_sh_lk) (.prod (.nat γ_m) (.nat cid_lk))))
  let v_ret_llbc : LLBC.Val :=
    .adt (mutexGuardSpec 0 τ_in) (.prod (.nat mid) (.nat mgid)) ownAux_g [.ptr a_m]
  ihave Hown_ret : LLBC.Iris.ownVal (GF := GF) γt v_ret_llbc [.ptr a_m]
      $$ [Hsl_v Hown_v Ho_lk_h Ho_m_h Hmod_own Hmg1 Hrd1 Hpk_own]
  · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
    isplitl []; · ipureintro; exact ⟨rfl, rfl⟩
    erw [hadt_g]
    isplitl []; · ipureintro; rfl
    dsimp only [mutexGuardBorrowSemAdtEntry, mutexGuardBorrowAdtOwn]
    iexists mid, mgid, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk, a_m, q, v_v, hv, hv, vs_v
    isplitl []; · ipureintro; exact ⟨rfl, rfl, rfl, hlen_v, hsym_v, hna_v⟩
    iframe Hsl_v Hown_v Ho_lk_h Ho_m_h Hmod_own Hreg Hmg1 Hrd1 Hpk_own
  iapply Hcont $$ %mgid %ownAux_g [] Hown_ret
  · ipureintro; rfl
  · iintro %u_m %hu_eq Hproj
    subst hu_eq
    iapply (mutex3_borrow_lock_proj_recover (τ := τ_in) (ownAux_g := ownAux_g) (shrAux_m := shrAux_m)
        hsub hadt_m hadt_g)
      $$ HrdReg Hreg Hc_lk Hc_m [] Hproj
    · ipureintro; exact ⟨rfl, hshr⟩

theorem guard_deref_mut_borrow_wp {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [instGS : LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hm : HasMutexBorrowMagicSpecs MSpecs) {Φ_panic : IProp GF} {Φ : PL.Iris.RtVal → IProp GF}
    (τ_in τ_sig : LLBC.Ty)
    (hdt_eq : eraseTyData (toSymbolicTy τ_in) = eraseTyData (toSymbolicTy τ_sig))
    {mid mgid : Nat} {ownAux_g : LLBC.ModelVal} {a_m a_g : PL.Addr}
    {calleeEnv : PL.Iris.VarEnv} {b_g b_mp retBlock : PL.BlockId}
    (h_g : calleeEnv "g" = some b_g) (h_mp : calleeEnv "m_ptr" = some b_mp)
    (h_ret : calleeEnv "ret" = some retBlock) (name : String := "guard_deref_mut") :
    ⊢@{IProp GF}
      mutexGuardBorrowAdtOwn τ_in γt (.prod (.nat mid) (.nat mgid)) ownAux_g [.ptr a_m] -∗
      (a_g ↦cell .ptr a_m) -∗
      (retBlock ↦sz 1) -∗
      (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      (b_g ↦sz 1) -∗
      (⟨b_g, 0⟩ ↦slice [.ptr a_g]) -∗
      (b_mp ↦sz 1) -∗
      (⟨b_mp, 0⟩ ↦slice [.bot]) -∗
      LeanDev.ITree.Iris.wpWith (MSpecs γt) E Φ_panic
        (SpecE.call "mutexguard" "mut_enter"
          [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))]
          (.data (eraseTyData (toSymbolicTy τ_sig))) (some (1, .bot τ_sig)))
        (fun z_cur => iprop(
          ∀ (v_v : LLBC.Val) (hv_cur : LLBCSharp.DataVal) (vs_v : PL.PLVal),
            ⌜vs_v.length = τ_in.sizeof ∧
              LLBCSharp.IrisWP.SymTyMatchesOwn (toSymbolicTy τ_in) v_v hv_cur ∧
              valHasNoAdt v_v = Bool.true ∧
              LLBC.toDataValD (eraseTyData (toSymbolicTy τ_sig)) z_cur = hv_cur⌝ -∗
            (a_g ↦cell .ptr a_m) -∗
            (a_m.shift 1 ↦slice vs_v) -∗
            ownValNoAdt v_v vs_v -∗
            (∀ (v_new : LLBC.Val) (hv_new : LLBCSharp.DataVal) (vs_new : PL.PLVal)
                (Φ_exit : IProp GF) (Ψ_exit : Unit → IProp GF),
              ⌜vs_new.length = τ_in.sizeof ∧
                LLBCSharp.IrisWP.SymTyMatchesOwn (toSymbolicTy τ_in) v_new hv_new ∧
                valHasNoAdt v_new = Bool.true⌝ -∗
              (a_m.shift 1 ↦slice vs_new) -∗
              ownValNoAdt v_new vs_new -∗
              LeanDev.ITree.Iris.wpWith (MSpecs γt) E Φ_exit
                (SpecE.call "mutexguard" "mut_exit"
                  [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid)), hv_new]
                  (.data .unit) none)
                Ψ_exit ={E}=∗
                Ψ_exit () ∗
                mutexGuardBorrowAdtOwn τ_in γt (.prod (.nat mid) (.nat mgid)) ownAux_g [.ptr a_m]) -∗
            |={E}=> Φ (.val [.ptr (a_m.shift 1)]))) -∗
      LLBC.Iris.LWP γt
        (PL.Iris.Expr.callWrap [b_g, b_mp] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv (guardDerefMutPLDeclOf name).body))
        st E Φ := by
  iintro Hown Hag_c Hret_sz Hret_sl Hbg_sz Hbg_sl Hbmp_sz Hbmp_sl Hwp
  unfold mutexGuardBorrowAdtOwn
  icases Hown with ⟨%mid', %mgid', %γ_rd, %γ_pk, %γ_sh_lk, %γ_m, %cid_lk, %a_m', %q_m,
    %v_v, %hv_orig, %hv_cur, %vs_v,
    ⟨%hmv, %haux, %hvs_m, %hlen_v, %hsym_v, %hna_v⟩,
    Hsl_v, Hown_v, Ho_lk_h, Ho_m_h, Hmod_g, #Hreg, Hmg_g, Hrd_g, Hpk_g⟩
  injection hmv with hm1 hm2
  injection hm1 with hmid_eq; injection hm2 with hmgid_eq
  injection hvs_m with hvs_m_eq
  injection hvs_m_eq with ha_m_eq
  subst hmid_eq hmgid_eq ha_m_eq haux
  iapply LLBC.Iris.fupd_lwp
  let s_enter : HoareMagicSpec GF SpecE
      (SpecCall.mk "mutexguard" "mut_enter"
        [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))]
        (some (1, .bot τ_sig)) (.data (eraseTyData (toSymbolicTy τ_sig)))) :=
    { Idx := LLBCSharp.DataVal,
      Pre := fun hv => mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv,
      Post := fun hv r => iprop(⌜LLBC.toDataValD (eraseTyData (toSymbolicTy τ_sig)) r = hv⌝) }
  imod (wpWith_mutexguardBorrow_unpack hm
      (SpecCall.mk "mutexguard" "mut_enter"
        [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))]
        (some (1, .bot τ_sig)) (.data (eraseTyData (toSymbolicTy τ_sig))))
      rfl s_enter (by simp [s_enter, mutexGuardBorrowMagicSpec]))
      $$ Hwp with ⟨%hv_spec, Hmg_cli, Hpost_enter⟩
  dsimp only [s_enter] at hv_spec
  dsimp only [s_enter]
  icases mutexGuardModel_agree $$ Hmg_g Hmg_cli with %heq_hv
  subst heq_hv
  have hdt_sig : LLBCSharp.DataValHasTy hv_cur (eraseTyData (toSymbolicTy τ_sig)) := by
    rw [← hdt_eq]; exact hsym_v.valHasType
  obtain ⟨z_cur, hz_cur⟩ := exists_of_dataValHasTy hdt_sig
  ispecialize Hpost_enter $$ %z_cur []
  · ipureintro; exact hz_cur
  imod Hpost_enter with Hcont
  imodintro
  iapply LLBC.Iris.lwp_of_wp
  iapply _root_.Iris.wp_fupd
  dsimp only [guardDerefMutPLDeclOf, guardDerefPLBody, List.replicate]
  icases (PL.Iris.pointsToSlice_singleton ⟨b_g, 0⟩ (.own 1) (.ptr a_g)).mp $$ Hbg_sl with Hbg_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_mp, 0⟩ (.own 1) .bot).mp $$ Hbmp_sl with Hbmp_c
  icases (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) .bot).mp $$ Hret_sl with Hret_c
  iapply (wp_callWrap_bind_local (lbs := [b_g, b_mp]) (retBlock := retBlock) (retSz := 1))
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
  pl_steps
  iapply Hcont $$ %v_v %hv_cur %vs_v [] Hag_c Hsl_v Hown_v
  · ipureintro; exact ⟨hlen_v, hsym_v, hna_v, hz_cur⟩
  · iintro %v_new %hv_new %vs_new %Φ_exit %Ψ_exit ⟨%hlen_new, %hsym_new, %hna_new⟩ Hsl_new Hown_new Hwp_exit
    let s_exit : HoareMagicSpec GF SpecE
        (SpecCall.mk "mutexguard" "mut_exit"
          [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid)), hv_new] none (.data .unit)) :=
      { Idx := Unit,
        Pre := fun _ => iprop(True),
        Post := fun _ _ => mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_new }
    imod (wpWith_mutexguardBorrow_unpack hm
        (SpecCall.mk "mutexguard" "mut_exit"
          [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid)), hv_new] none (.data .unit))
        rfl s_exit (by simp [s_exit, mutexGuardBorrowMagicSpec]))
        $$ Hwp_exit with ⟨%_, _, Hpost_exit⟩
    dsimp only [s_exit]
    imod (mutexGuardModel_update (by rw [_root_.Iris.Qp.half_add_half]) hv_new) $$
      Hmg_g Hmg_cli with ⟨Hmg_g', Hmg_cli'⟩
    ispecialize Hpost_exit $$ %() Hmg_cli'
    imod Hpost_exit with HΨ_exit
    imodintro
    isplitl [HΨ_exit]; · iexact HΨ_exit
    iexists mid, mgid, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk, a_m, q_m, v_new, hv_orig, hv_new, vs_new
    isplitl []; · ipureintro; exact ⟨rfl, rfl, rfl, hlen_new, hsym_new, hna_new⟩
    iframe Hsl_new Hown_new Ho_lk_h Ho_m_h Hmod_g Hreg Hmg_g' Hrd_g Hpk_g

theorem guard_drop_borrow_wp {hlc : HasLC} {st : Stuckness} {E : CoPset}
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {GF : BundledGFunctors} [instGS : LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hm : HasMutexBorrowMagicSpecs MSpecs) {Φ_panic : IProp GF} {Φ : PL.Iris.RtVal → IProp GF}
    (τ_in τ_sig : LLBC.Ty) (hbor_sig : τ_sig.hasBorrows = Bool.true)
    (hdt_eq : eraseTyData (toSymbolicTy τ_in) = eraseTyData (toSymbolicTy τ_sig))
    (hinv_eq : ∀ a m γ_rd γ_pk γ_sh_lk γ_m cid_lk,
      P_mutex3_borrow (hlc := hlc) (GF := GF) τ_in a m γ_rd γ_pk γ_sh_lk γ_m cid_lk =
        P_mutex3_borrow (hlc := hlc) (GF := GF) τ_sig a m γ_rd γ_pk γ_sh_lk γ_m cid_lk)
    {mid mgid : Nat} {ownAux_g : LLBC.ModelVal} {a_m : PL.Addr}
    {calleeEnv : PL.Iris.VarEnv} {b_g retBlock : PL.BlockId}
    (h_g : calleeEnv "g" = some b_g) (h_ret : calleeEnv "ret" = some retBlock)
    (name : String := "guard_drop") :
    ⊢@{IProp GF}
      mutexGuardBorrowAdtOwn τ_in γt (.prod (.nat mid) (.nat mgid)) ownAux_g [.ptr a_m] -∗
      (retBlock ↦sz 1) -∗
      (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      (b_g ↦sz 1) -∗
      (⟨b_g, 0⟩ ↦slice [.ptr a_m]) -∗
      LeanDev.ITree.Iris.wpWith (MSpecs γt) E Φ_panic
        (guardDropCore τ_sig (mid, mgid))
        (fun _ => iprop(
          ∀ (γ_rd γ_pk γ_sh_lk γ_m : _root_.Iris.GName) (cid_lk : LLBC.CellId) (q_m : _root_.Iris.Qp),
            mutexGuardReg mgid (mid, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk, a_m, q_m) -∗
            _root_.Iris.CancelableInvariant.own γ_sh_lk q_m -∗
            _root_.Iris.CancelableInvariant.own γ_m q_m -∗
            |={E}=> Φ (.val [.lit .unit]))) -∗
      LLBC.Iris.LWP γt
        (PL.Iris.Expr.callWrap [b_g] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv (guardDropPLDeclOf name).body))
        st E Φ := by
  iintro Hown Hret_sz Hret_sl Hbg_sz Hbg_sl Hwp
  unfold mutexGuardBorrowAdtOwn
  icases Hown with ⟨%mid', %mgid', %γ_rd, %γ_pk, %γ_sh_lk, %γ_m, %cid_lk, %a_m', %q_m,
    %v_v, %hv_orig, %hv_cur, %vs_v,
    ⟨%hmv, %haux, %hvs_m, %hlen_v, %hsym_v, %hna_v⟩,
    Hsl_v, Hown_v, Ho_lk_h, Ho_m_h, Hmod_g, #Hreg, Hmg_g, Hrd_g, Hpk_g⟩
  injection hmv with hm1 hm2
  injection hm1 with hmid_eq; injection hm2 with hmgid_eq
  injection hvs_m with hvs_m_eq
  injection hvs_m_eq with ha_m_eq
  subst hmid_eq hmgid_eq ha_m_eq haux
  iapply LLBC.Iris.fupd_lwp
  irevert Hwp
  dsimp only [guardDropCore]
  rw [wpWith_bind_eq]
  iintro Hwp
  let s_drop : HoareMagicSpec GF SpecE
      (SpecCall.mk "mutexguard" "drop"
        [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))]
        (some (1, .bot τ_sig)) (.data (eraseTyData (toSymbolicTy τ_sig)))) :=
    { Idx := LLBCSharp.DataVal,
      Pre := fun hv =>
        iprop(mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv ∗
          mutexGuardCinvTokBorrow τ_sig mid mgid),
      Post := fun hv r => iprop(⌜LLBC.toDataValD (eraseTyData (toSymbolicTy τ_sig)) r = hv⌝) }
  imod (wpWith_mutexguardBorrow_unpack hm
      (SpecCall.mk "mutexguard" "drop"
        [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))]
        (some (1, .bot τ_sig)) (.data (eraseTyData (toSymbolicTy τ_sig))))
      rfl s_drop (by simp [s_drop, mutexGuardBorrowMagicSpec]))
      $$ Hwp with ⟨%hv_spec, ⟨Hmg_cli, Htok⟩, Hpost_drop⟩
  dsimp only [s_drop] at hv_spec
  dsimp only [s_drop]
  icases mutexGuardModel_agree $$ Hmg_g Hmg_cli with %heq_hv
  subst heq_hv
  icases mutexGuardCinvTokBorrow_agree $$ Htok Hreg with ⟨#HrdReg, Hrd_cli, #Hc_lk, #Hc_m⟩
  have hdisp : P_mutex3_dispatch (hlc := hlc) (GF := GF) τ_sig a_m mid γ_rd γ_pk γ_sh_lk γ_m cid_lk =
      P_mutex3_borrow τ_in a_m mid γ_rd γ_pk γ_sh_lk γ_m cid_lk := by
    simp [P_mutex3_dispatch, hbor_sig, hinv_eq]
  irevert Hc_m; rw [hdisp]; iintro #Hc_m
  have hdt_sig : LLBCSharp.DataValHasTy hv_cur (eraseTyData (toSymbolicTy τ_sig)) := by
    rw [← hdt_eq]; exact hsym_v.valHasType
  obtain ⟨z_cur, hz_cur⟩ := exists_of_dataValHasTy hdt_sig
  ispecialize Hpost_drop $$ %z_cur []
  · ipureintro; exact hz_cur
  imod Hpost_drop with Hwp_exit
  have hv_z : toDataVal (toSymbolicTy τ_sig) (UnsafeCellLib.dataToEraseTy (toSymbolicTy τ_sig) z_cur) = hv_cur := by
    rw [UnsafeCellLib.toDataVal_dataToEraseTy]; exact hz_cur
  irevert Hwp_exit; rw [hv_z]; iintro Hwp_exit
  imod (wpWith_mutex3Borrow_lock_unpack hm
      (SpecCall.mk "mutex3" "lock_exit" [.adt "Mutex" (.nat mid), hv_cur]
        (some (1, .bot τ_sig)) (.data .unit))
      rfl (Or.inr rfl) _ rfl) $$ Hwp_exit with Hexit_choice
  imodintro
  iapply LLBC.Iris.lwp_of_wp
  iapply _root_.Iris.wp_fupd
  dsimp only [guardDropPLDeclOf, List.replicate]
  icases (PL.Iris.pointsToSlice_singleton ⟨b_g, 0⟩ (.own 1) (.ptr a_m)).mp $$ Hbg_sl with Hbg_c
  icases (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) .bot).mp $$ Hret_sl with Hret_c
  iapply (wp_callWrap_bind_local (lbs := [b_g]) (retBlock := retBlock) (retSz := 1))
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
    (∀ (γ_rd γ_pk γ_sh_lk γ_m : _root_.Iris.GName) (cid_lk : LLBC.CellId) (q_m : _root_.Iris.Qp),
      mutexGuardReg mgid (mid, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk, a_m, q_m) -∗
      _root_.Iris.CancelableInvariant.own γ_sh_lk q_m -∗
      _root_.Iris.CancelableInvariant.own γ_m q_m -∗
      |={E}=> Φ (.val [.lit .unit])))
  iapply (_root_.Iris.wp_wand_r (Φ := Φ_exit))
  isplitr [Hbg_sz Hbg_c Hret_sz Hret_c]
  · iapply (_root_.Iris.wp_atomic (E1 := E)
      (E2 := (E \ ↑((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid)) \ ↑(LLBC.Iris.pcellN .@ cid_lk)))
    imod (mutex3_borrow_cinvs_lk_acc (τ := τ_in) hsub) $$
        Hc_lk Ho_lk_h Hc_m Ho_m_h with ⟨%lk_val, Ho_m_h, Hcell_lk, Hbody, Hclose_lk⟩
    by_cases hlk : lk_val = 0
    · subst hlk
      dsimp only [P_mutex3_borrow_lk]; simp only [↓reduceIte]
      icases Hbody with ⟨%_, %_, %_, %_, -, -, -, -, -, -, Hpk_u⟩
      iexfalso
      iapply (mutexPark_gt_one_false (by
        have : (1 : _root_.Iris.Qp).val = 1 := rfl
        have : ((1 : _root_.Iris.Qp).half).val = 1 / 2 := _root_.Iris.Qp.val_half 1
        grind)) $$ Hpk_u Hpk_g
    · dsimp only [P_mutex3_borrow_lk]; simp only [hlk, ↓reduceIte]
      icases Hbody with ⟨%hlk1, (Hlk | Hleak)⟩
      · subst hlk1
        icases Hlk with ⟨%mgid_lk, %hv_orig_lk, %q_lk, Hmod_lk, Hlf_lk, Hrd_map, Hpk_lk, Ho_lk_lk, Ho_m_lk⟩
        icases _root_.Iris.ghost_map_lookup $$ Hrd_map Hrd_g with %hlook
        have hmg_eq : mgid = mgid_lk := singletonGuardMap_get_some_local hlook
        subst hmg_eq
        icases mutex3Model_agree $$ Hmod_lk Hmod_g with %heq_m
        injection heq_m with heq_hv _
        subst heq_hv
        imod (mutex3Model_update (by rw [_root_.Iris.Qp.half_add_half]) (hv_cur, 0)) $$
          Hmod_lk Hmod_g with ⟨Hmod_u1, Hmod_u2⟩
        icases mutexPark_agree $$ Hpk_g Hpk_lk with %hq_pk
        imod (mutexPark_unpark (q_idle := 1)) $$ Hpk_g Hpk_lk with Hpk_full
        have hfrac := (_root_.Iris.ghost_map_elem_fractional (GF := GF) (H := NatMapF)
          γ_rd mgid ()).fractional (1 : _root_.Iris.Qp).half (1 : _root_.Iris.Qp).half
        rw [_root_.Iris.Qp.half_add_half] at hfrac
        ihave Hrd_full : (γ_rd ↪◯MAP[mgid] ()) $$ [Hrd_g Hrd_cli]
        · iapply hfrac.mpr; iframe Hrd_g Hrd_cli
        imod (_root_.Iris.ghost_map_delete mgid ()) $$ Hrd_map Hrd_full with Hrd_empty
        irevert Hrd_empty; rw [singletonGuardMap_delete_eq_local mgid]; iintro Hrd_empty
        icases Hexit_choice with (Hau_exit | Hsc_exit)
        · rw [mutex3LockAtomicSpec_exit]
          have hsub_sync : E \ ↑LLBC.Iris.syncN ⊆
              (E \ ↑((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid)) \ ↑(LLBC.Iris.pcellN .@ cid_lk) := by
            intro z hz
            rcases _root_.Iris.Std.LawfulSet.mem_diff.mp hz with ⟨hzE, hzS⟩
            refine _root_.Iris.Std.LawfulSet.mem_diff.mpr ⟨_root_.Iris.Std.LawfulSet.mem_diff.mpr ⟨hzE, ?_⟩, ?_⟩
            · intro hzm; exact hzS (libSyncN_sub_syncN_idx 0 mid z hzm)
            · intro hzp; exact hzS (LLBC.Iris.pcellN_cid_sub_syncN cid_lk z hzp)
          iapply (_root_.Iris.wp_atomic
            (E1 := (E \ ↑((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid)) \ ↑(LLBC.Iris.pcellN .@ cid_lk))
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
          imod Hclose_lk $$ %0 Hcell_lk' [Hsl_v Hown_v Hmod_u1 Hlf_u1 Hrd_empty Hpk_full] with Ho_lk_h'
          · simp only [↓reduceIte]
            iexists v_v, hv_cur, vs_v, 1
            isplitl []; · ipureintro; exact ⟨hlen_v, hsym_v, hna_v⟩
            iframe Hsl_v Hown_v Hmod_u1 Hlf_u1 Hrd_empty Hpk_full
          imod Hfupd_Ψ with HΨ
          irevert Ho_lk_lk Ho_m_lk; rw [← hq_pk]; iintro Ho_lk_lk Ho_m_lk
          icombine_half Ho_lk_h' Ho_lk_lk as Ho_lk_full
          icombine_half Ho_m_h Ho_m_lk as Ho_m_full
          imodintro
          dsimp only [Φ_exit]
          isplitl []; · ipureintro; rfl
          iframe Ho_lk_full Ho_m_full HΨ
        · icases Hsc_exit with ⟨%idx, ⟨%_, #Hcu, Hou, HP_new⟩, Hpost_sc⟩
          have hsub_u := userAmgN_sub_diff_mutex3 hsub mid cid_lk
          haveI := scopeMutexBody3_timeless mid idx.P idx.L_inv idx.hp_tl idx.hl_tl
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
            · inext; unfold scopeMutexBody3; ileft; iexists hv_cur; iframe Hlf_u2 Hmod_u2 HP_new
            imodintro
            iapply (PL.Iris.wp_atomic_store (addr := a_m) (old_c := .lit (.int 1)) (c := .lit (.int 0)))
              $$ Hcell_lk
            iintro !> Hcell_lk'
            imod Hclose_lk $$ %0 Hcell_lk' [Hsl_v Hown_v Hmod_u1 Hlf_u1 Hrd_empty Hpk_full] with Ho_lk_h'
            · simp only [↓reduceIte]
              iexists v_v, hv_cur, vs_v, 1
              isplitl []; · ipureintro; exact ⟨hlen_v, hsym_v, hna_v⟩
              iframe Hsl_v Hown_v Hmod_u1 Hlf_u1 Hrd_empty Hpk_full
            imod Hpost_sc $$ %() [Hou' HL_old] with HΨ
            · iframe Hou' HL_old
            irevert Ho_lk_lk Ho_m_lk; rw [← hq_pk]; iintro Ho_lk_lk Ho_m_lk
            icombine_half Ho_lk_h' Ho_lk_lk as Ho_lk_full
            icombine_half Ho_m_h Ho_m_lk as Ho_m_full
            imodintro
            dsimp only [Φ_exit]
            isplitl []; · ipureintro; rfl
            iframe Ho_lk_full Ho_m_full HΨ
      · icases Hleak with ⟨%_, %_, %_, %_, %_, -, -, -, -, -, -, -, Hpk_l⟩
        iexfalso
        iapply (mutexPark_gt_one_false (by
          have : (1 : _root_.Iris.Qp).val = 1 := rfl
          have : ((1 : _root_.Iris.Qp).half).val = 1 / 2 := _root_.Iris.Qp.val_half 1
          grind)) $$ Hpk_l Hpk_g
  · iintro %w ⟨%hw, Ho_lk_full, Ho_m_full, HΨ⟩
    subst hw
    dsimp only
    pl_steps
    iapply HΨ $$ %γ_rd %γ_pk %γ_sh_lk %γ_m %cid_lk %q_m Hreg Ho_lk_full Ho_m_full

end BorrowCoreLWP

/-! ## Section 3: `ExternFnBodySoundNested` Wrappers for `τ = &'b mut Int` -/

section BorrowExternSoundNested

private theorem mutexSpec_refMut_int_eq_of_eqUpToRegions {b : LLBC.RegionVar}
    {s_llbc : LLBC.AdtSpec} (heq : LLBC.AdtSpec.EqUpToRegions s_llbc (mutexSpec (.refMut b .int))) :
    ∃ b' : LLBC.RegionVar, s_llbc = mutexSpec (.refMut b' .int) := by
  cases heq with
  | @mk nm args₁ args₂ sz m fl rs₁ rs₂ bms hlen hargs =>
    cases hargs with
    | @cons τ₀ _ τs₀ _ hτ₀ hnil =>
      cases hnil
      rcases rs₁ with _ | _ <;> simp at hlen
      cases hτ₀ with
      | @refMut b' _ τ_in' _ h_in =>
        cases h_in
        exact ⟨b', rfl⟩

private theorem mutexGuardSpec_refMut_int_eq_of_eqUpToRegions {ρ b : LLBC.RegionVar}
    {s_llbc : LLBC.AdtSpec}
    (heq : LLBC.AdtSpec.EqUpToRegions s_llbc (mutexGuardSpec ρ (.refMut b .int))) :
    ∃ ρ' b' : LLBC.RegionVar, s_llbc = mutexGuardSpec ρ' (.refMut b' .int) := by
  cases heq with
  | @mk nm args₁ args₂ sz m fl rs₁ rs₂ bms hlen hargs =>
    cases hargs with
    | @cons τ₀ _ τs₀ _ hτ₀ hnil =>
      cases hnil
      rcases rs₁ with _ | ⟨ρ', _ | _⟩ <;> simp at hlen
      cases hτ₀ with
      | @refMut b' _ τ_in' _ h_in =>
        cases h_in
        exact ⟨ρ', b', rfl⟩

private theorem tyMatches_adt_guard_refMut_int_inv {ρ b : LLBC.RegionVar}
    {v : LLBC.Val} {x : Nat × Nat}
    (h : LLBCSharp.IrisWP.TyMatchesLLBC (.adt (mutexGuardSpec ρ (.refMut b .int))) v
      (.adt "MutexGuard" (.prod (.nat x.1) (.nat x.2)))) :
    ∃ (ρ' b' : LLBC.RegionVar) (ownAux : LLBC.ModelVal) (vs : PL.PLVal),
      v = .adt (mutexGuardSpec ρ' (.refMut b' .int)) (.prod (.nat x.1) (.nat x.2)) ownAux vs ∧
      vs.length = (mutexGuardSpec ρ' (.refMut b' .int)).sizeof := by
  cases h with
  | plain hnb _ => simp [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows] at hnb
  | adt _ heq _ hlen =>
    obtain ⟨ρ', b', rfl⟩ := mutexGuardSpec_refMut_int_eq_of_eqUpToRegions heq
    exact ⟨ρ', b', _, _, rfl, hlen⟩

private theorem tyMatches_mutProj_guard_refMut_int_inv {ρ_m ρ b : LLBC.RegionVar}
    {v : LLBC.Val} {x : Nat × Nat}
    (h : LLBCSharp.IrisWP.TyMatchesLLBC (.refMut ρ_m (.adt (mutexGuardSpec ρ (.refMut b .int)))) v
      (.adt "MutexGuard" (.prod (.nat x.1) (.nat x.2)))) :
    ∃ (ℓ : LLBC.Loan) (ρ' b' : LLBC.RegionVar) (ownAux : LLBC.ModelVal) (vs : PL.PLVal),
      v = .borrowMut ℓ (.adt (mutexGuardSpec ρ' (.refMut b' .int)) (.prod (.nat x.1) (.nat x.2)) ownAux vs) ∧
      vs.length = (mutexGuardSpec ρ' (.refMut b' .int)).sizeof := by
  cases h with
  | plain hnb _ => simp [LLBCSharp.Ty.hasBorrows] at hnb
  | «mut» hnb _ => simp [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows] at hnb
  | mutProj _ _ hsym =>
    cases hsym with
    | adt heq _ hlen _ =>
      obtain ⟨ρ', b', rfl⟩ := mutexGuardSpec_refMut_int_eq_of_eqUpToRegions heq
      exact ⟨_, ρ', b', _, _, rfl, hlen⟩

private theorem cast_tuple_pair_borrow {α β : Type} (h : α = β) (args : α) :
    args = cast h.symm (cast h args) := by
  subst h; rfl

/-- `ITree` semantic model for `mutex_new` at `τ = .refMut b .int`. -/
def mutexBorrowNewSem (b : LLBC.RegionVar) : LLBCSharp.FnSem SpecE
  | [hv_x] =>
    ITree.bind
      (SpecE.call "mutex3" "new" [hv_x] (.data (.adt "Mutex" .nat)) (some (1, .bot (.refMut b .int))))
      fun mid => .ret (.adt "Mutex" (.nat mid), [])
  | _ => ITree.panic

/-- Stage 1b/2b packager for `mutex_new<&'b mut Int>`. -/
@[reducible] def mutexBorrowNewExternOf (b : LLBC.RegionVar) (name : String := "mutex_new") :
    ExternFunNested SpecE :=
  { sig := mutexNewSigOf (.refMut b .int) name
    plDecl := mutexNewPLDeclOf (.refMut b .int) name
    fSem := mutexBorrowNewSem b }

/-- `ITree` semantic model for `mutex_lock` at `τ = .refMut b .int`. -/
def mutexBorrowLockSem (b : LLBC.RegionVar) : LLBCSharp.FnSem SpecE
  | [.adt "Mutex" (.nat mid)] =>
    ITree.bind (mutex3LockCore (.refMut b .int) mid) fun p =>
      .ret (.adt "MutexGuard" (.prod (.nat p.1) (.nat p.2)),
        [(fun _ => ITree.ret [] : LLBCSharp.BackClosure SpecE)])
  | _ => ITree.panic

/-- Stage 1b/2b packager for `mutex_lock<'0, &'b mut Int>`. -/
@[reducible] def mutexBorrowLockExternOf (b : LLBC.RegionVar) (name : String := "mutex_lock") :
    ExternFunNested SpecE :=
  { sig := mutexLockSigOf (.refMut b .int) name
    plDecl := mutexLockPLDeclOf name
    fSem := mutexBorrowLockSem b }

/-- `ITree` semantic model for `guard_drop` at `τ = .refMut b .int`. -/
def guardBorrowDropSem (b : LLBC.RegionVar) : LLBCSharp.FnSem SpecE
  | [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))] =>
    ITree.bind (guardDropCore (.refMut b .int) (mid, mgid)) fun _ =>
      .ret (.lit .unit, [(fun _ => ITree.ret [] : LLBCSharp.BackClosure SpecE)])
  | _ => ITree.panic

/-- Stage 1b/2b packager for `guard_drop<'0, &'b mut Int>`. -/
@[reducible] def guardBorrowDropExternOf (b : LLBC.RegionVar) (name : String := "guard_drop") :
    ExternFunNested SpecE :=
  { sig := guardDropSigOf (.refMut b .int) name
    plDecl := guardDropPLDeclOf name
    fSem := guardBorrowDropSem b }

/-- `ITree` semantic model for `guard_deref_mut` at `τ = .refMut b .int`. -/
def guardBorrowDerefMutSem (b : LLBC.RegionVar) : LLBCSharp.FnSem SpecE
  | [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))] =>
    ITree.bind
      (SpecE.call "mutexguard" "mut_enter"
        [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))]
        (.data .int) (some (1, .bot (.refMut b .int))))
      fun n_cur =>
        let b1 : LLBCSharp.BackClosure SpecE := fun
          | [hv_new] =>
            ITree.bind
              (SpecE.call "mutexguard" "mut_exit"
                [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid)), hv_new]
                (.data .unit) none)
              fun _ => .ret [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))]
          | _ => ITree.panic
        let bp : LLBCSharp.BackClosure SpecE := fun _ => ITree.ret []
        let bm : LLBCSharp.BackClosure SpecE := fun _ => ITree.ret []
        .ret (.lit (.int n_cur), [b1, bp, bm])
  | _ => ITree.panic

/-- Stage 1b/2b packager for `guard_deref_mut<'1, '0, &'b mut Int>`. -/
@[reducible] def guardBorrowDerefMutExternOf (b : LLBC.RegionVar)
    (name : String := "guard_deref_mut") : ExternFunNested SpecE :=
  { sig := guardDerefMutSigOf (.refMut b .int) name
    plDecl := guardDerefMutPLDeclOf name
    fSem := guardBorrowDerefMutSem b }

theorem mutexBorrowNew_matchesLLBCSig (b : LLBC.RegionVar) (name : String := "mutex_new") :
    (mutexBorrowNewExternOf b name).plDecl.MatchesLLBCSig (mutexBorrowNewExternOf b name).sig :=
  ⟨rfl, rfl, rfl, by simp [mutexNewPLDeclOf]⟩

theorem mutexBorrowLock_matchesLLBCSig (b : LLBC.RegionVar) (name : String := "mutex_lock") :
    (mutexBorrowLockExternOf b name).plDecl.MatchesLLBCSig (mutexBorrowLockExternOf b name).sig :=
  ⟨rfl, rfl, rfl, by simp [mutexLockPLDeclOf]⟩

theorem guardBorrowDrop_matchesLLBCSig (b : LLBC.RegionVar) (name : String := "guard_drop") :
    (guardBorrowDropExternOf b name).plDecl.MatchesLLBCSig (guardBorrowDropExternOf b name).sig :=
  ⟨rfl, rfl, rfl, by simp [guardDropPLDeclOf]⟩

theorem guardBorrowDerefMut_matchesLLBCSig (b : LLBC.RegionVar) (name : String := "guard_deref_mut") :
    (guardBorrowDerefMutExternOf b name).plDecl.MatchesLLBCSig (guardBorrowDerefMutExternOf b name).sig :=
  ⟨rfl, rfl, rfl, by simp [guardDerefMutPLDeclOf]⟩

/-- `ExternFnBodySoundNested` for `mutex_new(&'b mut Int)` over `HasMutexBorrowAdtEnv`
    (unconditional). -/
theorem mutexBorrowNew_externFnBodySoundNested {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    {lp : LinkedProgNested SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hadt : HasMutexBorrowAdtEnv (hlc := hlc) (GF := GF) lp.adtEnv)
    (b : LLBC.RegionVar) {name : String}
    (hfind_sem : lp.fnEnv name = some (mutexBorrowNewExternOf b name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp;
    HasMutexBorrowMagicSpecs MSpecs →
    ExternFnBodySoundNested st MSpecs lp (mutexBorrowNewExternOf b name) := by
  intro _ hm γt E _hsub i hi_fn hi_fd
  letI instGS : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' := hasMutexBorrowMagicSpecs_of_gs_eq (hlc := hlc) (GF := GF) rfl hm
  iintro #Hprog #HAll Hpre %calleeEnv %paramBlocks %localBlocks' %retBlock
    %hframe Hret_sz Hret_sl Hblocks
  iclear Hprog HAll
  unfold LLBCSharp.IrisWP.funSpecPreBodyNested
  icases Hpre with ⟨%f_sem, %⟨hfn_eq, hlen_llbc, hlen_hvs, _hws, htm, hshr⟩, Hargs, _Hshr_in, Hwp⟩
  have hsig_name : (mutexBorrowNewExternOf b name).sig.name = name := rfl
  rw [hi_fn, hsig_name, hfind_sem] at hfn_eq
  cases hfn_eq
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls; rw [hi_fd] at h
    simpa [mutexBorrowNewExternOf, mutexNewSigOf, LLBC.FunSig.toSymbolicStub] using h
  obtain ⟨vs_in, hvs_in⟩ := UnsafeAutomation.list_exists_1_of_len_eq hlen_pls
  obtain ⟨v_in_llbc, hv_in_llbc⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by
    simpa [hi_fd, mutexBorrowNewExternOf, mutexNewSigOf, LLBC.FunSig.toSymbolicStub] using hlen_llbc)
  obtain ⟨hv_in, hhv_in⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by
    simpa [hi_fd, mutexBorrowNewExternOf, mutexNewSigOf, LLBC.FunSig.toSymbolicStub] using hlen_hvs)
  have hflat_sig : (mutexNewSigOf (.refMut b .int) name).toSymbolicStub.isStage1aFlatSig = Bool.true := by
    simp [LLBCSharp.FunDecl.isStage1aFlatSig, mutexNewSigOf, LLBC.FunSig.toSymbolicStub,
      LLBCSharp.nestedInnerRegionsDagOf]
  rw [hi_fd, hv_in_llbc, hhv_in] at htm hshr
  rw [show (mutexBorrowNewExternOf b name).toSymbolicStub =
      (mutexNewSigOf (.refMut b .int) name).toSymbolicStub from rfl, hflat_sig] at htm hshr
  simp only [↓reduceIte, mutexNewSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
    List.map, List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons, List.flatMap_nil,
    List.append_nil] at htm hshr
  cases htm with
  | cons htm₀ _ =>
    have ⟨ℓ_x, v_x_inner, hv_in_eq, hplain_in⟩ :
        ∃ (ℓ_x : LLBC.Loan) (v_x_inner : LLBC.Val),
          v_in_llbc = .borrowMut ℓ_x v_x_inner ∧ LLBCSharp.IrisWP.OwnPlainValTy .int v_x_inner hv_in := by
      cases htm₀ with
      | plain hnb _ => simp [LLBCSharp.Ty.hasBorrows] at hnb
      | «mut» _ hpl => exact ⟨_, _, rfl, hpl⟩
      | mutProj hnb _ _ => simp [LLBCSharp.Ty.hasBorrows] at hnb
    subst hv_in_eq
    obtain ⟨n_x, rfl, rfl⟩ := LLBCSharp.IrisWP.OwnPlainValTy.inv_int hplain_in
    rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
    obtain ⟨b_x, rfl⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by simpa [hvs_in] using hlen_pb)
    rcases localBlocks' with _ | _ <;> simp [mutexNewPLDeclOf] at hlen_lb
    have h_x : calleeEnv "x" = some b_x := by simpa [mutexNewPLDeclOf] using henv "x"
    have h_ret : calleeEnv "ret" = some retBlock := by simpa [mutexNewPLDeclOf] using henv "ret"
    irevert Hargs Hblocks
    rw [hvs_in, hv_in_llbc]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right,
      List.cons_append, List.nil_append, PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
    iintro Hargs ⟨Hbx_sz, Hbx_sl, _⟩
    icases BI.BigSepL.bigSepL_singleton.mp $$ Hargs with ⟨_, Hown_x⟩
    have hsz_x : (.borrowMut ℓ_x (.lit (.int n_x)) : LLBC.Val).hasOuterLoan = Bool.false := rfl
    have hna_x : valHasNoAdt (.borrowMut ℓ_x (.lit (.int n_x))) = Bool.true := rfl
    icases (UnsafeAutomation.ownVal_borrowMut_elim γt ℓ_x (.lit (.int n_x)) vs_in) $$ Hown_x with
      ⟨%a_x, #Haddr_x, %hvs_eq, Hcells_x⟩
    subst hvs_eq
    have hlen_x : ([PL.Cell.ptr a_x] : PL.PLVal).length = (LLBC.Ty.refMut b .int).sizeof := rfl
    have hsym_x : LLBCSharp.IrisWP.SymTyMatchesOwn (.refMut b .int)
        (.borrowMut ℓ_x (.lit (.int n_x))) (.lit (.int n_x)) :=
      .refMut rfl rfl rfl rfl (by dsimp only [LLBCSharp.eraseTyData]; exact .litInt n_x)
        (fun _ => hplain_in) (fun h => by simp [LLBCSharp.Ty.hasBorrows] at h)
    ihave Hown_noadt : ownValNoAdt (.borrowMut ℓ_x (.lit (.int n_x))) [.ptr a_x] $$ [Hcells_x]
    · rw [ownValNoAdt_eq_ownVal (inst := instGS) hna_x γt [.ptr a_x]]
      iapply (UnsafeAutomation.ownVal_borrowMut_intro γt ℓ_x a_x (.lit (.int n_x))) $$ Haddr_x Hcells_x
    have hsem_unfold :
        mutexBorrowNewSem b i.arg_hvs =
          ITree.bind
            (SpecE.call "mutex3" "new" [.lit (.int n_x)] (.data (.adt "Mutex" .nat))
              (some (1, .bot (.refMut b .int))))
            fun mid => .ret (.adt "Mutex" (.nat mid), []) := by
      rw [hhv_in]; rfl
    irevert Hwp
    unfold wpMWith
    rw [hsem_unfold, wpWith_bind_eq,
      show (mutexNewPLDeclOf (.refMut b .int) name).retSz = 1 + (LLBC.Ty.refMut b .int).sizeof from rfl]
    iintro Hwp
    iapply (mutex_new_borrow_wp hm' (.refMut b .int) (hadt.1 (.refMut b .int) rfl)
        (.borrowMut ℓ_x (.lit (.int n_x))) (.lit (.int n_x)) [.ptr a_x] hsym_x hna_x hlen_x
        h_x h_ret name (Φ := LLBCSharp.IrisWP.funSpecPostNested γt E i))
      $$ Hret_sz Hret_sl [Hbx_sz] Hbx_sl Hown_noadt [Hwp]
    · dsimp only [mutexNewPLDeclOf, LLBC.Ty.sizeof]; iexact Hbx_sz
    · iapply (LeanDev.ITree.Iris.wpWith_wand (GF := GF)
        (MSpecs := LeanDev.ITree.Iris.HasMagicSpecs.mspecs) (M := E)) $$ [] Hwp
      iintro %mid
      rw [wpWith_ret]
      iintro HΨ_mid
      iintro %vs_ret %v_ret_llbc ⟨%hvs_ret_eq, %hlen_vs_ret, %hsz_v_ret, %hsym_ret⟩ Hown_ret
      imod HΨ_mid with HΨ
      imodintro
      unfold LLBCSharp.IrisWP.funSpecPostNested
      rw [hi_fd]
      rw [show (mutexBorrowNewExternOf b name).toSymbolicStub =
          (mutexNewSigOf (.refMut b .int) name).toSymbolicStub from rfl, hflat_sig]
      simp only [↓reduceIte]
      have hmut_sig : (mutexNewSigOf (.refMut b .int) name).toSymbolicStub.hasMutSignature = Bool.true := by
        simp [mutexNewSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
          toSymbolicTy, LLBCSharp.Ty.hasMutBorrows]
      match v_ret_llbc, hsym_ret with
      | .adt s_llbc_ret _ ownAux_ret vs_ret', .adt heq_ret hmv_ret hlen_ret _ =>
        have htm_ret : LLBCSharp.IrisWP.TyMatchesLLBC
            (mutexNewSigOf (.refMut b .int) name).toSymbolicStub.retTy
            (.adt s_llbc_ret (.nat mid) ownAux_ret vs_ret')
            (.adt "Mutex" (.nat mid)) :=
          .adt rfl heq_ret hmv_ret hlen_ret
        have hlen_ret_ty : vs_ret.length = (mutexNewSigOf (.refMut b .int) name).toSymbolicStub.retTy.sizeof := by
          simpa [mutexNewSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
            LLBCSharp.Ty.sizeof] using hlen_vs_ret
        have hsz_ret_ty : LLBC.Val.sizeof (.adt s_llbc_ret (.nat mid) ownAux_ret vs_ret') =
            (mutexNewSigOf (.refMut b .int) name).toSymbolicStub.retTy.sizeof := by
          simpa [mutexNewSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
            LLBCSharp.Ty.sizeof] using hsz_v_ret
        iexists (.adt s_llbc_ret (.nat mid) ownAux_ret vs_ret'), (.adt "Mutex" (.nat mid)), [], []
        isplitl []
        · ipureintro
          refine ⟨hlen_ret_ty, rfl, rfl, hsz_ret_ty, htm_ret, ?_, ?_⟩
          · change 0 = if (mutexNewSigOf (.refMut b .int) name).toSymbolicStub.hasMutSignature then 0 else 0
            rw [hmut_sig]; rfl
          · simp only [mutexNewSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
              LLBCSharp.IrisWP.llbcShrLeaves]
            exact .nil
        isplitl [Hown_ret]; · iexact Hown_ret
        isplitl []; · dsimp only [List.map, LLBCSharp.IrisWP.rawShrTokBag]; ipureintro; trivial
        isplitl [HΨ]
        · simp only [hmut_sig, ↓reduceIte]
          imodintro; iexact HΨ
        · simp [mutexNewSigOf, LLBC.FunSig.toSymbolicStub]
          ipureintro; trivial

/-- `ExternFnBodySoundNested` for `mutex_lock<'0>(&'0 Mutex<&'b mut Int>)` over
    `HasMutexBorrowAdtEnv` (`b ≠ 0`, unconditional). -/
theorem mutexBorrowLock_externFnBodySoundNested {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    {lp : LinkedProgNested SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hadt : HasMutexBorrowAdtEnv (hlc := hlc) (GF := GF) lp.adtEnv)
    (b : LLBC.RegionVar) (hb0 : b ≠ 0) {name : String}
    (hfind_sem : lp.fnEnv name = some (mutexBorrowLockExternOf b name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp;
    HasMutexBorrowMagicSpecs MSpecs →
    ExternFnBodySoundNested st MSpecs lp (mutexBorrowLockExternOf b name) := by
  intro _ hm γt E hsub i hi_fn hi_fd
  letI instGS : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' := hasMutexBorrowMagicSpecs_of_gs_eq (hlc := hlc) (GF := GF) rfl hm
  iintro #Hprog #HAll Hpre %calleeEnv %paramBlocks %localBlocks' %retBlock
    %hframe Hret_sz Hret_sl Hblocks
  iclear Hprog HAll
  unfold LLBCSharp.IrisWP.funSpecPreBodyNested
  icases Hpre with ⟨%f_sem, %⟨hfn_eq, hlen_llbc, hlen_hvs, _hws, htm, hshr⟩, Hargs, Hshr_in, Hwp⟩
  have hsig_name : (mutexBorrowLockExternOf b name).sig.name = name := rfl
  rw [hi_fn, hsig_name, hfind_sem] at hfn_eq
  cases hfn_eq
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls; rw [hi_fd] at h
    simpa [mutexBorrowLockExternOf, mutexLockSigOf, LLBC.FunSig.toSymbolicStub] using h
  obtain ⟨vs_m, hvs_m⟩ := UnsafeAutomation.list_exists_1_of_len_eq hlen_pls
  obtain ⟨v_m_llbc, hv_m_llbc⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by
    simpa [hi_fd, mutexBorrowLockExternOf, mutexLockSigOf, LLBC.FunSig.toSymbolicStub] using hlen_llbc)
  obtain ⟨hv_m, hhv_m⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by
    simpa [hi_fd, mutexBorrowLockExternOf, mutexLockSigOf, LLBC.FunSig.toSymbolicStub] using hlen_hvs)
  have hflat_sig : (mutexLockSigOf (.refMut b .int) name).toSymbolicStub.isStage1aFlatSig = Bool.true := by
    simp [LLBCSharp.FunDecl.isStage1aFlatSig, mutexLockSigOf, LLBC.FunSig.toSymbolicStub,
      LLBCSharp.nestedInnerRegionsDagOf, LLBCSharp.isNestedInnerRegionDag,
      LLBCSharp.outerRegionsOfInnerDag, toSymbolicTy, LLBCSharp.Ty.collectNestedOuterRegionsDag]
  rw [hi_fd, hv_m_llbc, hhv_m] at htm hshr
  rw [show (mutexBorrowLockExternOf b name).toSymbolicStub =
      (mutexLockSigOf (.refMut b .int) name).toSymbolicStub from rfl, hflat_sig] at htm hshr
  simp only [↓reduceIte, mutexLockSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
    List.map, List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons, List.flatMap_nil,
    List.append_nil] at htm hshr
  cases htm with
  | cons htm₀ _ =>
    have ⟨ℓ_m, hv_m_eq⟩ : ∃ ℓ_m : LLBC.Loan, v_m_llbc = .borrowShr ℓ_m := by
      cases htm₀ with
      | plain hnb _ => simp [LLBCSharp.Ty.hasBorrows] at hnb
      | shr hnb =>
        dsimp only [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows, mutexSpec,
          LLBC.TyList.hasBorrows, LLBC.Ty.hasBorrows] at hnb
        cases hnb
      | shrProj _ _ _ => exact ⟨_, rfl⟩
    subst hv_m_eq
    rw [show LLBCSharp.IrisWP.llbcShrLeaves (.ref 0 (.adt (mutexSpec (.refMut b .int))))
        (.borrowShr ℓ_m) hv_m =
          [(0, ℓ_m, LLBCSharp.Ty.adt (mutexSpec (.refMut b .int)), hv_m)] from rfl] at hshr
    rcases hxs : i.shrArgs with _ | ⟨⟨r_x, ℓ_pl, F_m, u_m⟩, rest_shr⟩
    · rw [hxs] at hshr; simp at hshr
    · rw [hxs, LLBCSharp.IrisWP.ShrTokMatch_cons_cons] at hshr
      rcases hshr with ⟨rfl, rfl, hsym_u, _, hrest_shr⟩
      have hrest_nil : rest_shr = [] := by
        cases rest_shr with
        | nil => rfl
        | cons x xs =>
          simp [LLBCSharp.Ty.hasRef] at hrest_shr
      subst hrest_nil
      have hsym_u' : LLBCSharp.IrisWP.SymTyMatchesShr
          (.adt (mutexSpec (.refMut b .int))) u_m hv_m := by
        simpa [LLBCSharp.Ty.hasBorrows, mutexSpec, LLBC.AdtSpec.hasBorrows] using hsym_u.1
      have ⟨b', mid, shrAux_m, hu_m_eq, hhv_m_eq⟩ :
          ∃ (b' : LLBC.RegionVar) (mid : Nat) (shrAux_m : LLBC.ModelVal),
            u_m = .adtShr (mutexSpec (.refMut b' .int)) (.nat mid) shrAux_m ∧
            hv_m = .adt "Mutex" (.nat mid) := by
        cases hsym_u' with
        | adt heq hmv _ =>
          obtain ⟨b', rfl⟩ := mutexSpec_refMut_int_eq_of_eqUpToRegions heq
          rw [heq.model_eq] at hmv
          change LLBC.ModelValHasTy _ .nat at hmv
          cases hmv with
          | nat mid => exact ⟨b', mid, _, rfl, rfl⟩
      subst hu_m_eq
      rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
      obtain ⟨b_m, rfl⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by simpa [hvs_m] using hlen_pb)
      rcases localBlocks' with _ | ⟨b_cas, _ | _⟩ <;> simp [mutexLockPLDeclOf] at hlen_lb
      have h_m : calleeEnv "m" = some b_m := by simpa [mutexLockPLDeclOf] using henv "m"
      have h_cas : calleeEnv "cas_ok" = some b_cas := by simpa [mutexLockPLDeclOf] using henv "cas_ok"
      have h_ret : calleeEnv "ret" = some retBlock := by simpa [mutexLockPLDeclOf] using henv "ret"
      irevert Hargs Hshr_in Hblocks
      rw [hvs_m, hv_m_llbc,
        show (mutexBorrowLockExternOf b name).plDecl.locals = [("cas_ok", 1)] from rfl,
        show (mutexBorrowLockExternOf b name).plDecl.retSz = 1 from rfl]
      simp only [List.zip_cons_cons, List.zip_nil_left, List.map, List.replicate,
        List.cons_append, List.nil_append, PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil,
        LLBCSharp.IrisWP.rawShrTokBag, LLBCSharp.IrisWP.rawShrTok]
      iintro Hargs ⟨⟨%a_m', Htok_frac, #Haddr_m'⟩, _⟩ ⟨Hbm_sz, Hbm_sl, Hbcas_sz, Hbcas_sl, _⟩
      icases BI.BigSepL.bigSepL_singleton.mp $$ Hargs with ⟨_, Hown_m⟩
      icases (UnsafeAutomation.ownVal_borrowShr_elim γt ℓ_pl vs_m) $$ Hown_m with ⟨%a_m, #Haddr_m, %hvs_m_eq⟩
      subst hvs_m_eq
      icases LLBCSharp.IrisWP.shrLoanTokFrac_extract_uniform γt ℓ_pl F_m
          (.adtShr (mutexSpec (.refMut b' .int)) (.nat mid) shrAux_m) $$ Htok_frac with
        ⟨%q, Hshr_tok_u, Hwand_tok⟩
      irevert Hshr_tok_u
      unfold LLBC.Iris.shrLoanTok
      iintro ⟨%a_m'', #Haddr_m'', Hshr_cells⟩
      icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr_m Haddr_m'' with %ha_m_eq
      subst ha_m_eq
      irevert Hshr_cells
      dsimp only [LLBC.Iris.shrValCells]
      erw [hadt.1 (.refMut b' .int) rfl]
      dsimp only [mutex3BorrowSemAdtEntry]
      iintro Hshr_m
      have hsem_unfold :
          mutexBorrowLockSem b i.arg_hvs =
            ITree.bind (mutex3LockCore (.refMut b .int) mid) fun p =>
              .ret (.adt "MutexGuard" (.prod (.nat p.1) (.nat p.2)),
                [(fun _ => ITree.ret [] : LLBCSharp.BackClosure SpecE)]) := by
        rw [hhv_m, hhv_m_eq]; rfl
      irevert Hwp
      unfold wpMWith
      rw [hsem_unfold, wpWith_bind_eq]
      iintro Hwp
      iapply (mutex_lock_borrow_wp hsub hm' (.refMut b' .int) (.refMut b .int) rfl rfl
          (P_mutex3_borrow_refMut_region_eq b' b .int)
          (hadt.1 (.refMut b' .int) rfl) (hadt.2.1 0 (.refMut b' .int) rfl)
          h_m h_cas h_ret name (Φ := LLBCSharp.IrisWP.funSpecPostNested γt E i))
        $$ Hshr_m Hret_sz Hret_sl [Hbm_sz] Hbm_sl [Hbcas_sz] Hbcas_sl [Hwp Hwand_tok]
      · iexact Hbm_sz
      · iexact Hbcas_sz
      · iapply (LeanDev.ITree.Iris.wpWith_wand (GF := GF)
          (MSpecs := LeanDev.ITree.Iris.HasMagicSpecs.mspecs) (M := E)) $$ [Hwand_tok] Hwp
        iintro %p
        rw [wpWith_ret]
        iintro HΨ_p
        iintro %mgid %ownAux_g %hp Hown_ret Hproj_fn
        subst hp
        imod HΨ_p with HΨ
        imodintro
        let v_ret_llbc : LLBC.Val :=
          .adt (mutexGuardSpec 0 (.refMut b' .int)) (.prod (.nat mid) (.nat mgid)) ownAux_g [.ptr a_m]
        let hv_ret : LLBCSharp.DataVal := .adt "MutexGuard" (.prod (.nat mid) (.nat mgid))
        unfold LLBCSharp.IrisWP.funSpecPostNested
        rw [hi_fd]
        rw [show (mutexBorrowLockExternOf b name).toSymbolicStub =
            (mutexLockSigOf (.refMut b .int) name).toSymbolicStub from rfl, hflat_sig]
        simp only [↓reduceIte]
        have hmut_sig : (mutexLockSigOf (.refMut b .int) name).toSymbolicStub.hasMutSignature = Bool.true := by
          simp [mutexLockSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
            toSymbolicTy, LLBCSharp.Ty.hasMutBorrows, LLBC.AdtSpec.hasMutBorrowsIn,
            LLBC.TyList.hasMutBorrowsIn, LLBC.Ty.hasMutBorrowsIn,
            LLBC.AdtSpec.allRegions, LLBC.TyList.allRegions, LLBC.Ty.allRegions,
            mutexGuardSpec, mutexSpec]
        have hproj_sig : (mutexLockSigOf (.refMut b .int) name).toSymbolicStub.hasProjSig = Bool.true := by
          simp [mutexLockSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasProjSig,
            LLBCSharp.Ty.hasProjTy, toSymbolicTy, mutexGuardSpec, mutexSpec, LLBC.AdtSpec.hasBorrows,
            LLBC.TyList.hasBorrows, LLBC.Ty.hasBorrows]
        have heq_g : LLBC.AdtSpec.EqUpToRegions (mutexGuardSpec 0 (.refMut b' .int))
            (mutexGuardSpec 0 (.refMut b .int)) :=
          .mk rfl (.cons (.refMut b' b .int) .nil)
        have htm_ret : LLBCSharp.IrisWP.TyMatchesLLBC
            (mutexLockSigOf (.refMut b .int) name).toSymbolicStub.retTy v_ret_llbc hv_ret :=
          .adt rfl heq_g (by
            dsimp only [mutexLockSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
              LLBC.toModelVal, LLBC.AdtSpec.model, mutexGuardSpec]
            exact .prod (.nat mid) (.nat mgid)) rfl
        have hlen_ret_ty :
            ([PL.Cell.ptr a_m] : PL.PLVal).length =
              (mutexLockSigOf (.refMut b .int) name).toSymbolicStub.retTy.sizeof := rfl
        have hsz_ret_ty :
            v_ret_llbc.sizeof =
              (mutexLockSigOf (.refMut b .int) name).toSymbolicStub.retTy.sizeof := rfl
        have hshr_ret_match :
            LLBCSharp.IrisWP.ShrTokMatch []
              (LLBCSharp.IrisWP.llbcShrLeaves
                (mutexLockSigOf (.refMut b .int) name).toSymbolicStub.retTy v_ret_llbc hv_ret) := by
          simp only [mutexLockSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
            LLBCSharp.IrisWP.llbcShrLeaves]
          exact .nil
        iexists v_ret_llbc, hv_ret,
          [(fun _ => ITree.ret [] : LLBCSharp.BackClosure SpecE)], []
        isplitl []
        · ipureintro
          refine ⟨hlen_ret_ty, rfl, rfl, hsz_ret_ty, htm_ret, ?_, hshr_ret_match⟩
          change 1 = if (mutexLockSigOf (.refMut b .int) name).toSymbolicStub.hasMutSignature then 1 else 0
          rw [hmut_sig]; rfl
        isplitl [Hown_ret]; · iexact Hown_ret
        isplitl []; · dsimp only [List.map, LLBCSharp.IrisWP.rawShrTokBag]; ipureintro; trivial
        isplitl [HΨ]
        · simp only [hmut_sig, ↓reduceIte]; imodintro; iexact HΨ
        · simp only [hmut_sig, ↓reduceIte, hproj_sig]
          dsimp only [mutexLockSigOf, LLBC.FunSig.toSymbolicStub, LLBC.FunSig.emitBack]
          rw [List.zip_cons_cons, List.zip_nil_left]
          iapply BI.BigSepL.bigSepL_singleton.mpr
          have hgb_bl : LLBCSharp.giveBackDataTyLLBC? [0] (.refMut b .int) = none := by
            simp [LLBCSharp.giveBackDataTyLLBC?]; exact hb0
          have hgb_mg :
              LLBCSharp.giveBackDataTy? [0]
                (LLBCSharp.Ty.adt (mutexGuardSpec 0 (.refMut b .int))) = none := by
            simp [LLBCSharp.giveBackDataTy?, LLBCSharp.combineAdtBackTys,
              LLBCSharp.giveBackDataTyList?, hgb_bl, LLBCSharp.combinePairBackTy]
          unfold LLBCSharp.IrisWP.ConcreteAbsInterpProjG
          rw [hxs, hv_m_llbc]
          dsimp only [v_ret_llbc, List.zip, List.zipWith, List.flatMap, List.flatten, List.map]
          simp only [toSymbolicTy, LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.llbcMutProjSlotsAt,
            LLBCSharp.IrisWP.adtShrSlotsAt, LLBCSharp.IrisWP.llbcBorrowsOutAt,
            LLBCSharp.IrisWP.llbcBorrowsOutListAt, LLBCSharp.IrisWP.shrTokAt,
            hgb_mg, LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows, LLBC.Ty.hasBorrows,
            LLBC.AdtSpec.containsRegion, mutexGuardSpec, mutexSpec,
            Option.isSome_none, Bool.false_eq_true, Bool.and_false,
            Bool.true_and, Bool.or_true, Bool.true_or, beq_self_eq_true,
            List.isEmpty_cons, ↓reduceIte,
            List.elem_cons, List.filter, List.map_cons, List.map_nil,
            List.append, List.append_nil, Bool.not_false]
          have hadt_idxs : ∀ t : LLBC.Ty,
              LLBCSharp.IrisWP.adtShrBackIdxs [0] (mutexGuardSpec 0 t) = [0] := fun _ => rfl
          have hconvert :
              LLBCSharp.IrisWP.concreteProjShr (GF := GF) γt 0
                  [(LLBCSharp.Ty.adt (mutexGuardSpec 0 (.refMut b .int)),
                    LLBC.Val.adt (mutexGuardSpec 0 (.refMut b' .int))
                      ((LLBC.ModelVal.nat mid).prod (LLBC.ModelVal.nat mgid)) ownAux_g [.ptr a_m])] ⊢
                LLBCSharp.IrisWP.concreteProjShr (GF := GF) γt 0
                  [(LLBCSharp.Ty.adt (mutexGuardSpec 0 (.refMut b' .int)),
                    LLBC.Val.adt (mutexGuardSpec 0 (.refMut b' .int))
                      ((LLBC.ModelVal.nat mid).prod (LLBC.ModelVal.nat mgid)) ownAux_g [.ptr a_m])] := by
            unfold LLBCSharp.IrisWP.concreteProjShr
            simp only [LLBCSharp.IrisWP.ProjResShr_adt, hadt_idxs,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
              LLBCSharp.IrisWP.adtProjListShr]
            iintro ⟨⟨_, Hadt_proj⟩, Htr⟩
            isplitl [Hadt_proj]
            · isplitl []; · ipureintro; exact LLBC.AdtSpec.EqUpToRegions.refl _
              · iexact Hadt_proj
            · iexact Htr
          isplit
          · iintro _ ⟨_, Hproj_in⟩
            ihave Hproj_in' : LLBCSharp.IrisWP.concreteProjShr (GF := GF) γt 0
                [(LLBCSharp.Ty.adt (mutexGuardSpec 0 (.refMut b' .int)), v_ret_llbc)] $$ [Hproj_in]
            · iapply hconvert; iexact Hproj_in
            imod Hproj_fn $$ %_ %rfl Hproj_in' with Hshr_cells_ret
            imodintro
            isplitl [Hwand_tok Hshr_cells_ret]
            · unfold LLBCSharp.IrisWP.rawShrTokBag LLBCSharp.IrisWP.rawShrTok
              isplitl [Hwand_tok Hshr_cells_ret]
              · iexists a_m'
                isplitl [Hwand_tok Hshr_cells_ret]
                · iapply Hwand_tok
                  iexists a_m
                  isplitl []; · iexact Haddr_m
                  irevert Hshr_cells_ret
                  dsimp only [LLBC.Iris.shrValCells]
                  erw [hadt.1 (.refMut b' .int) rfl]
                  dsimp only [mutex3BorrowSemAdtEntry]
                  iintro Hshr_cells_ret; iexact Hshr_cells_ret
                · iexact Haddr_m'
              · dsimp only [LLBCSharp.IrisWP.rawShrTokBag]; ipureintro; trivial
            · unfold LLBCSharp.IrisWP.concreteProjShr; ipureintro; trivial
          · iintro %loanHVs %Φ_panic %Ψ %hlen_lh Hwp_u ⟨_, _, _, Hproj_in⟩
            have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen_lh)
            subst hnil
            irevert Hwp_u
            unfold wpMWith
            rw [wpWith_ret]
            iintro Hfupd_Ψ
            imod Hfupd_Ψ with HΨ_u
            ihave Hproj_in' : LLBCSharp.IrisWP.concreteProjShr (GF := GF) γt 0
                [(LLBCSharp.Ty.adt (mutexGuardSpec 0 (.refMut b' .int)), v_ret_llbc)] $$ [Hproj_in]
            · iapply hconvert; iexact Hproj_in
            imod Hproj_fn $$ %_ %rfl Hproj_in' with Hshr_cells_ret
            imodintro
            iexists []
            isplitl []; · ipureintro; rfl
            iframe HΨ_u
            isplitl []; · unfold LLBCSharp.IrisWP.concreteAbsMutOutputs; simp only [List.length, List.take]; ipureintro; trivial
            isplitl []; · unfold LLBCSharp.IrisWP.concreteProjMut; simp only [List.length, List.drop]; ipureintro; trivial
            isplitl [Hwand_tok Hshr_cells_ret]
            · unfold LLBCSharp.IrisWP.rawShrTokBag LLBCSharp.IrisWP.rawShrTok
              isplitl [Hwand_tok Hshr_cells_ret]
              · iexists a_m'
                isplitl [Hwand_tok Hshr_cells_ret]
                · iapply Hwand_tok
                  iexists a_m
                  isplitl []; · iexact Haddr_m
                  irevert Hshr_cells_ret
                  dsimp only [LLBC.Iris.shrValCells]
                  erw [hadt.1 (.refMut b' .int) rfl]
                  dsimp only [mutex3BorrowSemAdtEntry]
                  iintro Hshr_cells_ret; iexact Hshr_cells_ret
                · iexact Haddr_m'
              · dsimp only [LLBCSharp.IrisWP.rawShrTokBag]; ipureintro; trivial
            · unfold LLBCSharp.IrisWP.concreteProjShr; ipureintro; trivial

/-- `ExternFnBodySoundNested` for `guard_drop<'0>(MutexGuard<'0, &'b mut Int>)` over
    `HasMutexBorrowAdtEnv` (`b ≠ 0`, unconditional). -/
theorem guardBorrowDrop_externFnBodySoundNested {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    {lp : LinkedProgNested SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hadt : HasMutexBorrowAdtEnv (hlc := hlc) (GF := GF) lp.adtEnv)
    (b : LLBC.RegionVar) (hb0 : b ≠ 0) {name : String}
    (hfind_sem : lp.fnEnv name = some (guardBorrowDropExternOf b name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp;
    HasMutexBorrowMagicSpecs MSpecs →
    ExternFnBodySoundNested st MSpecs lp (guardBorrowDropExternOf b name) := by
  intro _ hm γt E hsub i hi_fn hi_fd
  letI instGS : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' := hasMutexBorrowMagicSpecs_of_gs_eq (hlc := hlc) (GF := GF) rfl hm
  iintro #Hprog #HAll Hpre %calleeEnv %paramBlocks %localBlocks' %retBlock
    %hframe Hret_sz Hret_sl Hblocks
  iclear Hprog HAll
  unfold LLBCSharp.IrisWP.funSpecPreBodyNested
  icases Hpre with ⟨%f_sem, %⟨hfn_eq, hlen_llbc, hlen_hvs, _hws, htm, hshr⟩, Hargs, Hshr_in, Hwp⟩
  have hsig_name : (guardBorrowDropExternOf b name).sig.name = name := rfl
  rw [hi_fn, hsig_name, hfind_sem] at hfn_eq
  cases hfn_eq
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls; rw [hi_fd] at h
    simpa [guardBorrowDropExternOf, guardDropSigOf, LLBC.FunSig.toSymbolicStub] using h
  obtain ⟨vs_g, hvs_g⟩ := UnsafeAutomation.list_exists_1_of_len_eq hlen_pls
  obtain ⟨v_g_llbc, hv_g_llbc⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by
    simpa [hi_fd, guardBorrowDropExternOf, guardDropSigOf, LLBC.FunSig.toSymbolicStub] using hlen_llbc)
  obtain ⟨hv_g, hhv_g⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by
    simpa [hi_fd, guardBorrowDropExternOf, guardDropSigOf, LLBC.FunSig.toSymbolicStub] using hlen_hvs)
  have hflat_sig : (guardDropSigOf (.refMut b .int) name).toSymbolicStub.isStage1aFlatSig = Bool.true := by
    simp [LLBCSharp.FunDecl.isStage1aFlatSig, guardDropSigOf, LLBC.FunSig.toSymbolicStub,
      LLBCSharp.nestedInnerRegionsDagOf, LLBCSharp.isNestedInnerRegionDag,
      LLBCSharp.outerRegionsOfInnerDag, toSymbolicTy, LLBCSharp.Ty.collectNestedOuterRegionsDag]
  rw [hi_fd, hv_g_llbc, hhv_g] at htm hshr
  rw [show (guardBorrowDropExternOf b name).toSymbolicStub =
      (guardDropSigOf (.refMut b .int) name).toSymbolicStub from rfl, hflat_sig] at htm hshr
  simp only [↓reduceIte, guardDropSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
    List.map, List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons, List.flatMap_nil,
    List.append_nil] at htm hshr
  cases htm with
  | cons htm₀ _ =>
    have ⟨mid, mgid, hhv_g_eq⟩ :
        ∃ mid mgid : Nat, hv_g = .adt "MutexGuard" (.prod (.nat mid) (.nat mgid)) := by
      cases htm₀ with
      | plain hnb _ =>
        dsimp only [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows, mutexGuardSpec] at hnb
        cases hnb
      | adt _ heq hmv _ =>
        rw [heq.model_eq] at hmv
        change LLBC.ModelValHasTy _ (.prod .nat .nat) at hmv
        cases hmv with
        | prod hm1 hm2 =>
          cases hm1 with
          | nat mid =>
            cases hm2 with
            | nat mgid => exact ⟨mid, mgid, rfl⟩
    subst hhv_g_eq
    obtain ⟨ρ', b', ownAux_g, vs_g', hv_g_eq, hlen_g⟩ :=
      tyMatches_adt_guard_refMut_int_inv (x := (mid, mgid)) (by simpa using htm₀)
    subst hv_g_eq
    have hshr_nil : i.shrArgs = [] := by
      cases hxs : i.shrArgs with
      | nil => rfl
      | cons _ _ =>
        rw [hxs, show LLBCSharp.IrisWP.llbcShrLeaves (.adt (mutexGuardSpec 0 (.refMut b .int)))
            (.adt (mutexGuardSpec ρ' (.refMut b' .int)) (.prod (.nat mid) (.nat mgid)) ownAux_g vs_g')
            (.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))) = [] from rfl,
          LLBCSharp.IrisWP.ShrTokMatch_cons_nil] at hshr
        cases hshr
    rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
    obtain ⟨b_g, rfl⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by simpa [hvs_g] using hlen_pb)
    rcases localBlocks' with _ | _ <;> simp [guardDropPLDeclOf] at hlen_lb
    have h_g : calleeEnv "g" = some b_g := by simpa [guardDropPLDeclOf] using henv "g"
    have h_ret : calleeEnv "ret" = some retBlock := by simpa [guardDropPLDeclOf] using henv "ret"
    irevert Hargs Hshr_in Hblocks
    rw [hvs_g, hv_g_llbc, hshr_nil,
      show (guardBorrowDropExternOf b name).plDecl.retSz = 1 from rfl]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right,
      List.cons_append, List.nil_append, List.map,
      PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, LLBCSharp.IrisWP.rawShrTokBag]
    iintro Hargs _ ⟨Hbg_sz, Hbg_sl, _⟩
    irevert Hret_sl
    rw [show List.replicate 1 PL.Cell.bot = [PL.Cell.bot] from rfl]
    iintro Hret_sl
    icases BI.BigSepL.bigSepL_singleton.mp $$ Hargs with ⟨_, Hown_g⟩
    irevert Hown_g
    dsimp only
    unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
    erw [hadt.2.1 ρ' (.refMut b' .int) rfl]
    dsimp only [mutexGuardBorrowSemAdtEntry, mutexGuardBorrowAdtOwn]
    iintro ⟨⟨%hvs_gg', %_⟩, ⟨%_, %mid_k, %mgid_k, %γ_rd_k, %γ_pk_k, %γ_sh_lk_k, %γ_m_k, %cid_lk_k,
      %a_m, %q_m, %v_v, %hv_orig, %hv_cur, %vs_v,
      ⟨%hmv_eq, %haux_eq, %hvs_eq, %hlen_vk, %hsym_vk, %hna_vk⟩,
      Hsl_v, Hown_v, Ho_lk_h, Ho_m_h, Hmod_g, #Hreg_g, Hmg_g, Hrd_g, Hpk_g⟩⟩
    subst hvs_eq hvs_gg'
    injection hmv_eq with hm1_eq hm2_eq
    injection hm1_eq with hmid_eq; injection hm2_eq with hmgid_eq
    subst hmid_eq hmgid_eq
    ihave Hown_guard :
        mutexGuardBorrowAdtOwn (.refMut b' .int) γt (.prod (.nat mid) (.nat mgid))
          ownAux_g [.ptr a_m]
          $$ [Hsl_v Hown_v Ho_lk_h Ho_m_h Hmod_g Hmg_g Hrd_g Hpk_g]
    · unfold mutexGuardBorrowAdtOwn
      iexists mid, mgid, γ_rd_k, γ_pk_k, γ_sh_lk_k, γ_m_k, cid_lk_k, a_m, q_m,
        v_v, hv_orig, hv_cur, vs_v
      isplitl []; · ipureintro; exact ⟨rfl, haux_eq, rfl, hlen_vk, hsym_vk, hna_vk⟩
      iframe Hsl_v Hown_v Ho_lk_h Ho_m_h Hmod_g Hreg_g Hmg_g Hrd_g Hpk_g
    have hsem_unfold :
        guardBorrowDropSem b i.arg_hvs =
          ITree.bind (guardDropCore (.refMut b .int) (mid, mgid)) fun _ =>
            .ret (.lit .unit, [(fun _ => ITree.ret [] : LLBCSharp.BackClosure SpecE)]) := by
      rw [hhv_g]; rfl
    irevert Hwp
    unfold wpMWith
    rw [hsem_unfold, wpWith_bind_eq]
    iintro Hwp
    iapply (guard_drop_borrow_wp hsub hm' (.refMut b' .int) (.refMut b .int) rfl rfl
        (P_mutex3_borrow_refMut_region_eq b' b .int) h_g h_ret name
        (Φ := LLBCSharp.IrisWP.funSpecPostNested γt E i))
      $$ Hown_guard Hret_sz Hret_sl [Hbg_sz] Hbg_sl [Hwp]
    · iexact Hbg_sz
    · iapply (LeanDev.ITree.Iris.wpWith_wand (GF := GF)
        (MSpecs := LeanDev.ITree.Iris.HasMagicSpecs.mspecs) (M := E)) $$ [] Hwp
      iintro %_u
      rw [wpWith_ret]
      iintro HΨ_u %γ_rd %γ_pk %γ_sh_lk %γ_m %cid_lk %q_m_ret #Hreg_ret Ho_lk_full Ho_m_full
      imod HΨ_u with HΨ
      imodintro
      unfold LLBCSharp.IrisWP.funSpecPostNested
      rw [hi_fd]
      rw [show (guardBorrowDropExternOf b name).toSymbolicStub =
          (guardDropSigOf (.refMut b .int) name).toSymbolicStub from rfl, hflat_sig]
      simp only [↓reduceIte]
      have hmut_sig : (guardDropSigOf (.refMut b .int) name).toSymbolicStub.hasMutSignature = Bool.true := by
        simp [guardDropSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
          toSymbolicTy, LLBCSharp.Ty.hasMutBorrows, LLBC.AdtSpec.hasMutBorrowsIn,
          LLBC.TyList.hasMutBorrowsIn, LLBC.Ty.hasMutBorrowsIn,
          LLBC.AdtSpec.allRegions, LLBC.TyList.allRegions, LLBC.Ty.allRegions,
          mutexGuardSpec]
      have hproj_sig : (guardDropSigOf (.refMut b .int) name).toSymbolicStub.hasProjSig = Bool.true := by
        simp [guardDropSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasProjSig,
          LLBCSharp.Ty.hasProjTy, toSymbolicTy, mutexGuardSpec, LLBC.AdtSpec.hasBorrows,
          LLBC.TyList.hasBorrows, LLBC.Ty.hasBorrows]
      have htm_ret : LLBCSharp.IrisWP.TyMatchesLLBC
          (guardDropSigOf (.refMut b .int) name).toSymbolicStub.retTy (.lit .unit) (.lit .unit) :=
        .plain rfl .unit
      have hshr_ret_match :
          LLBCSharp.IrisWP.ShrTokMatch []
            (LLBCSharp.IrisWP.llbcShrLeaves
              (guardDropSigOf (.refMut b .int) name).toSymbolicStub.retTy (.lit .unit) (.lit .unit)) := by
        simp only [guardDropSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          LLBCSharp.IrisWP.llbcShrLeaves]
        exact .nil
      iexists (.lit .unit), (.lit .unit),
        [(fun _ => ITree.ret [] : LLBCSharp.BackClosure SpecE)], []
      isplitl []
      · ipureintro
        refine ⟨rfl, rfl, rfl, rfl, htm_ret, ?_, hshr_ret_match⟩
        change 1 = if (guardDropSigOf (.refMut b .int) name).toSymbolicStub.hasMutSignature then 1 else 0
        rw [hmut_sig]; rfl
      isplitl []
      · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
        isplitl []; · ipureintro; rfl
        · ipureintro; trivial
      isplitl []; · dsimp only [List.map, LLBCSharp.IrisWP.rawShrTokBag]; ipureintro; trivial
      isplitl [HΨ]
      · simp only [hmut_sig, ↓reduceIte]; imodintro; iexact HΨ
      · simp only [hmut_sig, ↓reduceIte, hproj_sig]
        dsimp only [guardDropSigOf, LLBC.FunSig.toSymbolicStub, LLBC.FunSig.emitBack]
        rw [List.zip_cons_cons, List.zip_nil_left]
        iapply BI.BigSepL.bigSepL_singleton.mpr
        have hgb_bl : LLBCSharp.giveBackDataTyLLBC? [0] (.refMut b .int) = none := by
          simp [LLBCSharp.giveBackDataTyLLBC?]; exact hb0
        have hgb_mg :
            LLBCSharp.giveBackDataTy? [0]
              (LLBCSharp.Ty.adt (mutexGuardSpec 0 (.refMut b .int))) = none := by
          simp [LLBCSharp.giveBackDataTy?, LLBCSharp.combineAdtBackTys,
            LLBCSharp.giveBackDataTyList?, hgb_bl, LLBCSharp.combinePairBackTy]
        let v_g_in : LLBC.Val :=
          .adt (mutexGuardSpec ρ' (.refMut b' .int)) (.prod (.nat mid) (.nat mgid))
            ownAux_g [.ptr a_m]
        have hadt_idxs : ∀ t : LLBC.Ty,
            LLBCSharp.IrisWP.adtShrBackIdxs [0] (mutexGuardSpec 0 t) = [0] := fun _ => rfl
        have hproj_out :
            mutexGuardReg mgid (mid, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk, a_m, q_m_ret) -∗
            _root_.Iris.CancelableInvariant.own γ_sh_lk q_m_ret -∗
            _root_.Iris.CancelableInvariant.own γ_m q_m_ret -∗
            LLBCSharp.IrisWP.concreteProjShr (GF := GF) γt 0
              [(LLBCSharp.Ty.adt (mutexGuardSpec 0 (.refMut b .int)), v_g_in)] := by
          iintro #Hrg Ho1 Ho2
          unfold LLBCSharp.IrisWP.concreteProjShr
          simp only [LLBCSharp.IrisWP.ProjResShr_adt, hadt_idxs,
            List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
            LLBCSharp.IrisWP.adtProjListShr]
          isplitr []
          · isplitl []
            · ipureintro
              exact .mk rfl (.cons (.refMut b' b .int) .nil)
            · erw [hadt.2.1 ρ' (.refMut b' .int) rfl]
              dsimp only [mutexGuardBorrowSemAdtEntry, mutexGuardBorrowAdtProj]
              iapply BI.BigSepL.bigSepL_singleton.mpr
              simp only [beq_self_eq_true, ↓reduceIte]
              ileft
              iexists mid, mgid, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk, a_m, q_m_ret
              isplitl []; · ipureintro; exact ⟨rfl, trivial⟩
              iframe Hrg Ho1 Ho2
          · unfold LLBCSharp.IrisWP.concreteProjShr; ipureintro; trivial
        unfold LLBCSharp.IrisWP.ConcreteAbsInterpProjG
        rw [hshr_nil, hv_g_llbc]
        dsimp only [v_g_in, List.zip, List.zipWith, List.flatMap, List.flatten, List.map]
        simp only [toSymbolicTy, LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.llbcMutProjSlotsAt,
          LLBCSharp.IrisWP.adtShrSlotsAt, LLBCSharp.IrisWP.llbcBorrowsOutAt,
          LLBCSharp.IrisWP.llbcBorrowsOutListAt, LLBCSharp.IrisWP.shrTokAt,
          hgb_mg, LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows, LLBC.Ty.hasBorrows,
          LLBC.AdtSpec.containsRegion, mutexGuardSpec,
          Option.isSome_none, Bool.false_eq_true, Bool.and_false,
          Bool.true_and, Bool.or_true, Bool.true_or, beq_self_eq_true,
          ↓reduceIte, List.elem_cons, List.filter, List.map_nil,
          List.append, List.append_nil, Bool.not_false]
        isplit
        · iintro _ ⟨Hshr_emp, _⟩
          imodintro
          isplitl [Hshr_emp]
          · iexact Hshr_emp
          · iapply hproj_out $$ Hreg_ret Ho_lk_full Ho_m_full
        · iintro %loanHVs %Φ_panic %Ψ %hlen_lh Hwp_u ⟨_, _, Hshr_emp, _⟩
          have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen_lh)
          subst hnil
          irevert Hwp_u
          unfold wpMWith
          rw [wpWith_ret]
          iintro Hfupd_Ψ
          imod Hfupd_Ψ with HΨ_u
          imodintro
          iexists []
          isplitl []; · ipureintro; rfl
          iframe HΨ_u Hshr_emp
          isplitl []; · unfold LLBCSharp.IrisWP.concreteAbsMutOutputs; simp only [List.length, List.take]; ipureintro; trivial
          isplitl []; · unfold LLBCSharp.IrisWP.concreteProjMut; simp only [List.length, List.drop]; ipureintro; trivial
          · iapply hproj_out $$ Hreg_ret Ho_lk_full Ho_m_full

private theorem symTyMatchesOwn_refMut_int_region_eq (r₁ r₂ : LLBC.RegionVar)
    {v : LLBC.Val} {hv : LLBCSharp.DataVal}
    (h : LLBCSharp.IrisWP.SymTyMatchesOwn (.refMut r₁ .int) v hv) :
    LLBCSharp.IrisWP.SymTyMatchesOwn (.refMut r₂ .int) v hv := by
  obtain ⟨ℓ, n, rfl, rfl⟩ := symTyMatchesOwn_refMut_int_inv h
  exact .refMut rfl rfl rfl rfl (by dsimp only [LLBCSharp.eraseTyData]; exact .litInt n)
    (fun _ => .int n) (fun hbor => by simp [LLBCSharp.Ty.hasBorrows] at hbor)

private theorem guardBorrowDerefMut_sigFlags (b : LLBC.RegionVar) (hb0 : b ≠ 0) (hb1 : b ≠ 1)
    (ht_mg_flat : (LLBCSharp.Ty.adt (mutexGuardSpec 0 (.refMut b .int))).flatMut = Bool.true)
    (name : String) :
    let fd := (guardDerefMutSigOf (.refMut b .int) name).toSymbolicStub
    fd.isStage1aFlatSig = Bool.false ∧
    fd.isStage1bNested2Sig = Bool.true ∧
    LLBCSharp.nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = [0] ∧
    LLBCSharp.outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy 0 = [1] ∧
    LLBCSharp.outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy 1 = [] := by
  intro fd
  have ht_mg_ok : (LLBCSharp.Ty.adt (mutexGuardSpec 0 (.refMut b .int))).nestedMutShapeOk = Bool.true :=
    LLBCSharp.Ty.flatMut_imp_nestedMutShapeOk ht_mg_flat
  have hmg_hb : (LLBCSharp.Ty.adt (mutexGuardSpec 0 (.refMut b .int))).hasBorrows = Bool.true := by
    simp [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows]
  have hmg_cr0 : (LLBCSharp.Ty.adt (mutexGuardSpec 0 (.refMut b .int))).containsRegion 0 = Bool.true := by
    simp [LLBCSharp.Ty.containsRegion, LLBC.AdtSpec.containsRegion]
  have hmg_cr1 : (LLBCSharp.Ty.adt (mutexGuardSpec 0 (.refMut b .int))).containsRegion 1 = Bool.false := by
    simp [LLBCSharp.Ty.containsRegion, LLBC.AdtSpec.containsRegion, LLBC.TyList.containsRegion,
      LLBC.Ty.containsRegion]
    exact hb1.symm
  have hret_cr0 : (LLBCSharp.Ty.refMut b .int).containsRegion 0 = Bool.false := by
    simp [LLBCSharp.Ty.containsRegion]; exact hb0.symm
  have hret_cr1 : (LLBCSharp.Ty.refMut b .int).containsRegion 1 = Bool.false := by
    simp [LLBCSharp.Ty.containsRegion]; exact hb1.symm
  have ho0 : LLBCSharp.outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy 0 = [1] := by
    simp [fd, guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      LLBCSharp.outerRegionsOfInnerTys, LLBCSharp.outerRegionsOfInner,
      LLBCSharp.Ty.collectNestedOuterRegions, LLBCSharp.Ty.hasBorrows,
      LLBC.AdtSpec.hasBorrows, mutexGuardSpec, ht_mg_flat, hmg_cr0, hret_cr0]
    decide
  have ho1 : LLBCSharp.outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy 1 = [] := by
    simp [fd, guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      LLBCSharp.outerRegionsOfInnerTys, LLBCSharp.outerRegionsOfInner,
      LLBCSharp.Ty.collectNestedOuterRegions, LLBCSharp.Ty.hasBorrows]
  have hni : LLBCSharp.nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = [0] := by
    unfold LLBCSharp.nestedInnerRegionsOf LLBCSharp.isNestedInnerRegion
    rw [show fd.regions = [1, 0] from rfl]
    change List.filter (fun ρ =>
      !(LLBCSharp.outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy ρ).isEmpty) [1, 0] = [0]
    simp [ho0, ho1]
  have hnid0 : LLBCSharp.isNestedInnerRegionDag fd.params fd.retTy 0 = Bool.true := by
    simp [LLBCSharp.isNestedInnerRegionDag, LLBCSharp.outerRegionsOfInnerDag,
      fd, guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      LLBCSharp.Ty.collectNestedOuterRegionsDag, ht_mg_ok, hmg_cr0, hret_cr0,
      LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows, mutexGuardSpec]
    decide
  have hnid1 : LLBCSharp.isNestedInnerRegionDag fd.params fd.retTy 1 = Bool.false := by
    simp [LLBCSharp.isNestedInnerRegionDag, LLBCSharp.outerRegionsOfInnerDag,
      fd, guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      LLBCSharp.Ty.collectNestedOuterRegionsDag, LLBCSharp.Ty.hasBorrows]
  have hnid : LLBCSharp.nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy = [0] := by
    unfold LLBCSharp.nestedInnerRegionsDagOf
    rw [show fd.regions = [1, 0] from rfl]
    change List.filter (fun ρ => LLBCSharp.isNestedInnerRegionDag fd.params fd.retTy ρ) [1, 0] = [0]
    simp [hnid0, hnid1]
  have hgb_bl : LLBCSharp.giveBackDataTyLLBC? [0] (.refMut b .int) = none := by
    simp [LLBCSharp.giveBackDataTyLLBC?]; exact hb0
  have hgb_mg : LLBCSharp.giveBackDataTy? [0]
      (LLBCSharp.Ty.adt (mutexGuardSpec 0 (.refMut b .int))) = none := by
    simp [LLBCSharp.giveBackDataTy?, LLBCSharp.combineAdtBackTys,
      LLBCSharp.giveBackDataTyList?, hgb_bl, LLBCSharp.combinePairBackTy]
  have hgb_ret : LLBCSharp.giveBackDataTy? [0] (.refMut b .int) = none := by
    simp [LLBCSharp.giveBackDataTy?]; exact hb0
  have hflat_sig : fd.isStage1aFlatSig = Bool.false := by
    simp [LLBCSharp.FunDecl.isStage1aFlatSig, hnid]
  have hws : LLBCSharp.wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true := by
    simp only [LLBCSharp.wellShapedNested2Sig, hni, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    have hfd_regs : fd.regions = [1, 0] := rfl
    have hfd_params : fd.params.map Prod.snd = [.refMut 1 (.adt (mutexGuardSpec 0 (.refMut b .int)))] := rfl
    have hfd_ret : fd.retTy = .refMut 1 (.refMut b .int) := rfl
    have hnodup : fd.regions.Nodup := by rw [hfd_regs]; decide
    have hself : LLBCSharp.hasSelfNestedMutTys (fd.params.map Prod.snd) fd.retTy = Bool.false := by
      simp [hfd_params, hfd_ret, LLBCSharp.hasSelfNestedMutTys, LLBCSharp.hasSelfNestedMut,
        LLBCSharp.Ty.hasSelfNestedMut, LLBCSharp.Ty.hasBorrows, hmg_cr1, hret_cr1]
    have hnsum_p : (fd.params.map Prod.snd).all LLBCSharp.Ty.noNestedMutInSum = Bool.true := by
      simp [hfd_params, LLBCSharp.Ty.noNestedMutInSum, LLBCSharp.Ty.hasNestedMut]
    have hnsum_r : fd.retTy.noNestedMutInSum = Bool.true := by
      simp [hfd_ret, LLBCSharp.Ty.noNestedMutInSum, LLBCSharp.Ty.hasNestedMut, LLBCSharp.Ty.hasBorrows]
    have ho0' : LLBCSharp.outerRegionsOfInnerTys [LLBCSharp.Ty.refMut 1 (LLBCSharp.Ty.adt (mutexGuardSpec 0 (LLBC.Ty.refMut b .int)))]
        (LLBCSharp.Ty.refMut 1 (LLBCSharp.Ty.refMut b LLBCSharp.Ty.int)) 0 = [1] := by
      simpa [hfd_params, hfd_ret] using ho0
    have hni' : LLBCSharp.nestedInnerRegionsOf [1, 0]
        [LLBCSharp.Ty.refMut 1 (LLBCSharp.Ty.adt (mutexGuardSpec 0 (LLBC.Ty.refMut b .int)))]
        (LLBCSharp.Ty.refMut 1 (LLBCSharp.Ty.refMut b LLBCSharp.Ty.int)) = [0] := by
      simpa [hfd_regs, hfd_params, hfd_ret] using hni
    have hloop :
        ([0] : List LLBC.RegionVar).all (fun ρ =>
          (LLBCSharp.outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy ρ).all
            (fun ρ' => fd.regions.contains ρ' && ![0].contains ρ') &&
          (((LLBCSharp.outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy ρ).filter
            (fun ρ' => fd.regions.contains ρ')).flatMap
            (LLBCSharp.outerChildDataTysSig fd.regions (fd.params.map Prod.snd) fd.retTy) ==
            fd.retTy.nestedMutInnerDataTysAt ρ) &&
          (fd.params.map Prod.snd).all (LLBCSharp.Ty.nestedParamInnerClean ρ) &&
          (((fd.params.map Prod.snd).flatMap (LLBCSharp.Ty.nestedMutInnerDataTysAt ρ)).isEmpty ||
            (fd.params.map Prod.snd).all (fun τ => !τ.mayEmitDirectMutProj ρ)) &&
          ((fd.retTy.nestedMutInnerDataTysAt ρ).isEmpty || !fd.retTy.mayEmitDirectMutProj ρ) &&
          decide ((LLBCSharp.outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy ρ).length ≤ 1)) =
          Bool.true := by
      simp [hfd_regs, hfd_params, hfd_ret, ho0', hni', LLBCSharp.outerChildDataTysSig,
        LLBCSharp.Ty.nestedMutInnerDataTysForOuter, LLBCSharp.Ty.nestedMutInnerDataTysAt,
        LLBCSharp.Ty.nestedParamInnerClean, LLBCSharp.Ty.nestedPairCleanAt,
        LLBCSharp.Ty.hasBorrows, ht_mg_flat, hgb_mg, hret_cr0]
    have hrn : LLBCSharp.retNestedChildMatchesErase fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true := by
      simp [LLBCSharp.retNestedChildMatchesErase, hfd_regs, hfd_params, hfd_ret,
        ho0', hni', LLBCSharp.Ty.nestedMutInnerDataTysForOuter, LLBCSharp.Ty.noNestedMutUnderRegion,
        LLBCSharp.Ty.nestedChildEraseOk, LLBCSharp.Ty.nestedRetChildPairs,
        LLBCSharp.Ty.hasBorrows, hret_cr0, ht_mg_ok]
    refine ⟨⟨⟨⟨⟨hnodup, hself⟩, hnsum_p⟩, hnsum_r⟩, ?_⟩, hrn⟩
    simpa [show LLBCSharp.outerRegionsOfInner (List.map (fun τ => ("", τ)) (fd.params.map Prod.snd)) fd.retTy =
      LLBCSharp.outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy from rfl, hni] using hloop
  have hn2_sig : fd.isStage1bNested2Sig = Bool.true := by
    simp [LLBCSharp.FunDecl.isStage1bNested2Sig, hni, hnid, hws,
      show fd.outlives = [] from rfl]
  exact ⟨hflat_sig, hn2_sig, hni, ho0, ho1⟩

/-- `ExternFnBodySoundNested` for `guard_deref_mut<'1, '0>(g : &'1 mut MutexGuard<'0, &'b mut Int>)`
    over `HasMutexBorrowAdtEnv` (`b ≠ 0`, `b ≠ 1`), parameterized by `ht_mg_flat` until
    `Basic/Syntax.lean` relaxes `.adt` `flatMut`. -/
theorem guardBorrowDerefMut_externFnBodySoundNested {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    {lp : LinkedProgNested SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hadt : HasMutexBorrowAdtEnv (hlc := hlc) (GF := GF) lp.adtEnv)
    (b : LLBC.RegionVar) (hb0 : b ≠ 0) (hb1 : b ≠ 1)
    (ht_mg_flat : (LLBCSharp.Ty.adt (mutexGuardSpec 0 (.refMut b .int))).flatMut = Bool.true)
    {name : String}
    (hfind_sem : lp.fnEnv name = some (guardBorrowDerefMutExternOf b name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp;
    HasMutexBorrowMagicSpecs MSpecs →
    ExternFnBodySoundNested st MSpecs lp (guardBorrowDerefMutExternOf b name) := by
  intro _ hm γt E hsub i hi_fn hi_fd
  letI instGS : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' := hasMutexBorrowMagicSpecs_of_gs_eq (hlc := hlc) (GF := GF) rfl hm
  iintro #Hprog #HAll Hpre %calleeEnv %paramBlocks %localBlocks' %retBlock
    %hframe Hret_sz Hret_sl Hblocks
  iclear Hprog HAll
  unfold LLBCSharp.IrisWP.funSpecPreBodyNested
  icases Hpre with ⟨%f_sem, %⟨hfn_eq, hlen_llbc, hlen_hvs, _hws, htm, hshr⟩, Hargs, Hshr_in, Hwp⟩
  have hsig_name : (guardBorrowDerefMutExternOf b name).sig.name = name := rfl
  rw [hi_fn, hsig_name, hfind_sem] at hfn_eq
  cases hfn_eq
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls; rw [hi_fd] at h
    simpa [guardBorrowDerefMutExternOf, guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub] using h
  obtain ⟨vs_g, hvs_g⟩ := UnsafeAutomation.list_exists_1_of_len_eq hlen_pls
  obtain ⟨v_g_llbc, hv_g_llbc⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by
    simpa [hi_fd, guardBorrowDerefMutExternOf, guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub] using hlen_llbc)
  obtain ⟨hv_g, hhv_g⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by
    simpa [hi_fd, guardBorrowDerefMutExternOf, guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub] using hlen_hvs)
  have ⟨hflat_sig, hn2_sig, hni, ho0, ho1⟩ :=
    guardBorrowDerefMut_sigFlags b hb0 hb1 ht_mg_flat name
  have hfd_stub : (guardBorrowDerefMutExternOf b name).toSymbolicStub =
      (guardDerefMutSigOf (.refMut b .int) name).toSymbolicStub := rfl
  rw [hi_fd, hfd_stub, hflat_sig, hn2_sig] at htm hshr
  simp only [Bool.false_eq_true, ↓reduceIte, hv_g_llbc, hhv_g,
    guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
    List.map, List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons, List.flatMap_nil,
    List.append_nil] at htm hshr
  cases htm with
  | cons htm₀ _ =>
    have ⟨mid, mgid, hhv_g_eq⟩ :
        ∃ mid mgid : Nat, hv_g = .adt "MutexGuard" (.prod (.nat mid) (.nat mgid)) := by
      cases htm₀ with
      | plain hnb _ => simp [LLBCSharp.Ty.hasBorrows] at hnb
      | «mut» hnb _ =>
        dsimp only [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows, mutexGuardSpec] at hnb
        cases hnb
      | mutProj _ _ hsym =>
        cases hsym with
        | adt heq hmv _ _ =>
          rw [heq.model_eq] at hmv
          change LLBC.ModelValHasTy _ (.prod .nat .nat) at hmv
          cases hmv with
          | prod hm1 hm2 =>
            cases hm1 with
            | nat mid =>
              cases hm2 with
              | nat mgid => exact ⟨mid, mgid, rfl⟩
    subst hhv_g_eq
    obtain ⟨ℓ_g, ρ', b', ownAux_g, vs_g', hv_g_eq, hlen_g⟩ :=
      tyMatches_mutProj_guard_refMut_int_inv (x := (mid, mgid)) (by simpa using htm₀)
    subst hv_g_eq
    have hshr_nil : i.shrArgs = [] := by
      cases hxs : i.shrArgs with
      | nil => rfl
      | cons _ _ =>
        rw [hxs, show LLBCSharp.IrisWP.llbcShrLeavesNested
            (.refMut 1 (.adt (mutexGuardSpec 0 (.refMut b .int))))
            (.borrowMut ℓ_g (.adt (mutexGuardSpec ρ' (.refMut b' .int))
              (.prod (.nat mid) (.nat mgid)) ownAux_g vs_g'))
            (.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))) = [] from by
              dsimp only [LLBCSharp.IrisWP.llbcShrLeavesNested]
              cases ((LLBCSharp.Ty.adt (mutexGuardSpec 0 (.refMut b .int))).hasBorrows &&
                (LLBCSharp.Ty.adt (mutexGuardSpec 0 (.refMut b .int))).flatMut) <;> rfl,
          LLBCSharp.IrisWP.ShrTokMatch_cons_nil] at hshr
        cases hshr
    rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
    obtain ⟨b_g, rfl⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by simpa [hvs_g] using hlen_pb)
    rcases localBlocks' with _ | ⟨b_mp, _ | _⟩ <;> simp [guardDerefMutPLDeclOf] at hlen_lb
    have h_g : calleeEnv "g" = some b_g := by simpa [guardDerefMutPLDeclOf] using henv "g"
    have h_mp : calleeEnv "m_ptr" = some b_mp := by simpa [guardDerefMutPLDeclOf] using henv "m_ptr"
    have h_ret : calleeEnv "ret" = some retBlock := by simpa [guardDerefMutPLDeclOf] using henv "ret"
    irevert Hargs Hshr_in Hblocks
    rw [hvs_g, hv_g_llbc, hshr_nil,
      show (guardBorrowDerefMutExternOf b name).plDecl.locals = [("m_ptr", 1)] from rfl]
    simp only [List.zip_cons_cons, List.zip_nil_right,
      List.cons_append, List.nil_append, List.map, List.replicate,
      PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, LLBCSharp.IrisWP.rawShrTokBag]
    iintro Hargs _ ⟨Hbg_sz, Hbg_sl, Hbmp_sz, Hbmp_sl, _⟩
    irevert Hret_sl Hret_sz
    rw [show (guardBorrowDerefMutExternOf b name).plDecl.retSz = 1 from rfl]
    simp only [List.replicate]
    iintro Hret_sl Hret_sz
    icases BI.BigSepL.bigSepL_singleton.mp $$ Hargs with ⟨_, Hown_g⟩
    irevert Hown_g; dsimp only; iintro Hown_g
    icases (UnsafeAutomation.ownVal_borrowMut_elim γt ℓ_g
        (.adt (mutexGuardSpec ρ' (.refMut b' .int)) (.prod (.nat mid) (.nat mgid)) ownAux_g vs_g') vs_g)
      $$ Hown_g with ⟨%a_g, #Haddr_g, %hvs_g_eq, Hcells_g⟩
    subst hvs_g_eq
    icases (UnsafeAutomation.ownValCells_extract_slice γt a_g
        (.adt (mutexGuardSpec ρ' (.refMut b' .int)) (.prod (.nat mid) (.nat mgid)) ownAux_g vs_g') rfl)
      $$ Hcells_g with ⟨%vs_ag, %hlen_ag, Hag_sl, Hown_ag⟩
    irevert Hown_ag
    unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
    erw [hadt.2.1 ρ' (.refMut b' .int) rfl]
    dsimp only [mutexGuardBorrowSemAdtEntry, mutexGuardBorrowAdtOwn]
    iintro ⟨⟨%hvs_ag_eq, %_⟩, ⟨%_, %mid_k, %mgid_k, %γ_rd_k, %γ_pk_k, %γ_sh_lk_k, %γ_m_k, %cid_lk_k,
      %a_m, %q_m, %v_v0, %hv_orig0, %hv_cur0, %vs_v0,
      ⟨%hmv_eq, %haux_eq, %hvs_eq, %hlen_vk, %hsym_vk, %hna_vk⟩,
      Hsl_v0, Hown_v0, Ho_lk_h0, Ho_m_h0, Hmod_g0, #Hreg_g0, Hmg_g0, Hrd_g0, Hpk_g0⟩⟩
    subst hvs_ag_eq hvs_eq
    injection hmv_eq with hm1_eq hm2_eq
    injection hm1_eq with hmid_eq; injection hm2_eq with hmgid_eq
    subst hmid_eq hmgid_eq
    icases (PL.Iris.pointsToSlice_singleton a_g (.own 1) (.ptr a_m)).mp $$ Hag_sl with Hag_c
    ihave Hown_guard :
        mutexGuardBorrowAdtOwn (.refMut b' .int) γt (.prod (.nat mid) (.nat mgid))
          ownAux_g [.ptr a_m]
          $$ [Hsl_v0 Hown_v0 Ho_lk_h0 Ho_m_h0 Hmod_g0 Hmg_g0 Hrd_g0 Hpk_g0]
    · unfold mutexGuardBorrowAdtOwn
      iexists mid, mgid, γ_rd_k, γ_pk_k, γ_sh_lk_k, γ_m_k, cid_lk_k, a_m, q_m,
        v_v0, hv_orig0, hv_cur0, vs_v0
      isplitl []; · ipureintro; exact ⟨rfl, haux_eq, rfl, hlen_vk, hsym_vk, hna_vk⟩
      iframe Hsl_v0 Hown_v0 Ho_lk_h0 Ho_m_h0 Hmod_g0 Hreg_g0 Hmg_g0 Hrd_g0 Hpk_g0
    have hsem_unfold :
        guardBorrowDerefMutSem b i.arg_hvs =
          ITree.bind
            (SpecE.call "mutexguard" "mut_enter"
              [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))]
              (.data .int) (some (1, .bot (.refMut b .int))))
            fun n_cur =>
              let b1 : LLBCSharp.BackClosure SpecE := fun
                | [hv_new] =>
                  ITree.bind
                    (SpecE.call "mutexguard" "mut_exit"
                      [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid)), hv_new]
                      (.data .unit) none)
                    fun _ => .ret [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))]
                | _ => ITree.panic
              let bp : LLBCSharp.BackClosure SpecE := fun _ => ITree.ret []
              let bm : LLBCSharp.BackClosure SpecE := fun _ => ITree.ret []
              .ret (.lit (.int n_cur), [b1, bp, bm]) := by
      rw [hhv_g]; rfl
    irevert Hwp
    unfold wpMWith
    rw [hsem_unfold, wpWith_bind_eq]
    iintro Hwp
    iapply (guard_deref_mut_borrow_wp hm' (.refMut b' .int) (.refMut b .int) rfl
        h_g h_mp h_ret name (Φ := LLBCSharp.IrisWP.funSpecPostNested γt E i))
      $$ Hown_guard Hag_c Hret_sz Hret_sl Hbg_sz Hbg_sl Hbmp_sz Hbmp_sl [Hwp]
    · dsimp only [toSymbolicTy, LLBCSharp.eraseTyData]
      iapply (LeanDev.ITree.Iris.wpWith_wand (GF := GF)
        (MSpecs := LeanDev.ITree.Iris.HasMagicSpecs.mspecs) (M := E)) $$ [] Hwp
      iintro %n_cur
      rw [wpWith_ret]
      iintro HΨ_cur %v_v %hv_cur %vs_v ⟨%hlen_v, %hsym_v, %hna_v, %hn_cur_eq⟩
        Hag_c Hsl_v Hown_v Hclose_g
      obtain ⟨ℓ_v, n_v, hv_v_eq, hhv_cur_eq⟩ := symTyMatchesOwn_refMut_int_inv hsym_v
      subst hv_v_eq hhv_cur_eq
      have hno_v : LLBC.Val.hasOuterLoan (.borrowMut ℓ_v (.lit (.int n_v))) = Bool.false := rfl
      have hsym_v' : LLBCSharp.IrisWP.SymTyMatchesOwn (.refMut b .int)
          (.borrowMut ℓ_v (.lit (.int n_v))) (.lit (.int n_v)) :=
        symTyMatchesOwn_refMut_int_region_eq b' b hsym_v
      ihave Hown_v_cells :
          LLBC.Iris.ownVal γt (.borrowMut ℓ_v (.lit (.int n_v))) vs_v $$ [Hown_v]
      · rw [ownValNoAdt_eq_ownVal (inst := instGS) hna_v γt vs_v]
        iexact Hown_v
      ihave Hcells_v :
          LLBC.Iris.ownValCells γt (a_m.shift 1) (.borrowMut ℓ_v (.lit (.int n_v)))
            $$ [Hsl_v Hown_v_cells]
      · iapply (LLBC.Iris.ownValCells_iff_ownVal hno_v).mpr
        iexists vs_v; iframe Hsl_v Hown_v_cells
      imod (LLBC.Iris.loanAddrTok_alloc (a_m.shift 1)) with ⟨%ℓ_ret, #Haddr_ret⟩
      imod HΨ_cur with HΨ
      imodintro
      let v_ret_llbc : LLBC.Val := .borrowMut ℓ_ret (.borrowMut ℓ_v (.lit (.int n_v)))
      ihave Hown_ret :
          LLBC.Iris.ownVal γt v_ret_llbc [.ptr (a_m.shift 1)] $$ [Hcells_v]
      · iapply (UnsafeAutomation.ownVal_borrowMut_intro γt ℓ_ret (a_m.shift 1)
            (.borrowMut ℓ_v (.lit (.int n_v)))) $$ Haddr_ret Hcells_v
      let b1 : LLBCSharp.BackClosure SpecE := fun
        | [hv_new] =>
          ITree.bind
            (SpecE.call "mutexguard" "mut_exit"
              [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid)), hv_new]
              (.data .unit) none)
            fun _ => .ret [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))]
        | _ => ITree.panic
      let bp : LLBCSharp.BackClosure SpecE := fun _ => ITree.ret []
      let bm : LLBCSharp.BackClosure SpecE := fun _ => ITree.ret []
      let resBor : LLBC.Loan → LLBC.Val → LLBCSharp.IrisWP.ShrList → IProp GF :=
        fun _ v shr => iprop(⌜shr = [] ∧ ∃ ρ'' ownAux'' vs'',
          v = .adt (mutexGuardSpec ρ'' (.refMut b' .int))
            (.prod (.nat mid) (.nat mgid)) ownAux'' vs''⌝)
      let resLoan : LLBC.Loan → LLBC.Val → LLBCSharp.IrisWP.ShrList → LLBCSharp.DataVal → IProp GF :=
        fun _ _ _ _ => iprop(emp)
      let remAbs : LLBC.RegionVar → List LLBCSharp.DataVal → IProp GF :=
        fun r _ => if r == 0 then
          mutexGuardBorrowAdtProj (GF := GF) (.refMut b' .int) 0 γt
            (.prod (.nat mid) (.nat mgid)) (.lit .unit)
        else iprop(emp)
      let outerChildEdge : LLBC.RegionVar → LLBC.RegionVar → List LLBCSharp.DataVal → IProp GF :=
        fun _ _ _ => iprop(emp)
      let remAbsShr : LLBC.RegionVar → IProp GF := fun _ => iprop(emp)
      let outerChildEdgeShr : LLBC.RegionVar → LLBC.RegionVar → IProp GF := fun _ _ => iprop(emp)
      unfold LLBCSharp.IrisWP.funSpecPostNested
      rw [hi_fd, hfd_stub, hflat_sig, hn2_sig]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hmut_sig : (guardDerefMutSigOf (.refMut b .int) name).toSymbolicStub.hasMutSignature = Bool.true := by
        simp [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
          toSymbolicTy, LLBCSharp.Ty.hasMutBorrows]
      have htm_ret : LLBCSharp.IrisWP.TyMatchesLLBC
          (guardDerefMutSigOf (.refMut b .int) name).toSymbolicStub.retTy
          v_ret_llbc (.lit (.int n_v)) :=
        .mutProj rfl rfl hsym_v'
      have hshr_ret_match :
          LLBCSharp.IrisWP.ShrTokMatch []
            (LLBCSharp.IrisWP.llbcShrLeavesNested
              (guardDerefMutSigOf (.refMut b .int) name).toSymbolicStub.retTy
              v_ret_llbc (.lit (.int n_v))) := by
        dsimp only [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          LLBCSharp.IrisWP.llbcShrLeavesNested]
        exact .nil
      iexists v_ret_llbc, (.lit (.int n_v)), [b1, bp, bm], [],
        resBor, resLoan, remAbs, outerChildEdge, remAbsShr, outerChildEdgeShr
      isplitl []
      · ipureintro
        refine ⟨rfl, rfl, rfl, rfl, htm_ret, ?_, hshr_ret_match, ?_, ?_, ?_⟩
        · have hni_r : LLBCSharp.nestedInnerRegionsOf [1, 0]
              ((guardDerefMutSigOf (.refMut b .int) name).toSymbolicStub.params.map Prod.snd)
              (guardDerefMutSigOf (.refMut b .int) name).toSymbolicStub.retTy = [0] := hni
          change 3 = if (guardDerefMutSigOf (.refMut b .int) name).toSymbolicStub.hasMutSignature
            then [1, 0].length +
              (LLBCSharp.nestedInnerRegionsOf [1, 0]
                ((guardDerefMutSigOf (.refMut b .int) name).toSymbolicStub.params.map Prod.snd)
                (guardDerefMutSigOf (.refMut b .int) name).toSymbolicStub.retTy).length
            else 0
          rw [hmut_sig, hni_r]; rfl
        · intro _ _ _ _ _; exact .rfl
        · intro _ _ _
          iintro #Hrb
          isplitl []
          · iexact Hrb
          · iexact Hrb
        · intro _ _ _ _
          iintro _
          isplitl []
          · ipureintro; trivial
          · ipureintro; trivial
      isplitl [Hown_ret]; · iexact Hown_ret
      isplitl []; · dsimp only [List.map, LLBCSharp.IrisWP.rawShrTokBag]; ipureintro; trivial
      isplitl [HΨ]
      · simp only [hmut_sig, ↓reduceIte]
        dsimp only [LLBC.toDataValD] at hn_cur_eq
        rw [← hn_cur_eq]
        imodintro; iexact HΨ
      · simp only [hmut_sig, ↓reduceIte]
        dsimp only [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, LLBC.FunSig.emitBack] at hni ho0 ho1 ⊢
        rw [hni]
        have hpair : LLBCSharp.IrisWP.pairRegionsWithNestedBacks [1, 0] [0] [b1, bp, bm] =
            [(1, false, [b1]), (0, true, [bp, bm])] := rfl
        rw [hpair]
        simp only [List.zip]
        have hne10 : ((1 : LLBC.RegionVar) != 0) = Bool.true := rfl
        have heq10 : ((1 : LLBC.RegionVar) == 0) = Bool.false := rfl
        have hcr0_b : LLBCSharp.Ty.containsRegion 0 (.refMut b .int) = Bool.false := by
          simp [LLBCSharp.Ty.containsRegion]; exact hb0.symm
        have hb_hb : (LLBCSharp.Ty.refMut b LLBCSharp.Ty.int).hasBorrows = Bool.true := rfl
        have hb_fm : (LLBCSharp.Ty.refMut b LLBCSharp.Ty.int).flatMut = Bool.true := rfl
        dsimp only [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, List.map, Prod.snd] at hni ho0 ho1
        -- Let's unfold the `[∗list]` over the 2 entries `r = 1` (outer) and `r = 0` (pipe + main)
        iapply BI.BigSepL.bigSepL_cons.mpr
        isplitl [Hag_c Hclose_g]
        · -- Entry 1 (`r = 1`, outer): `ConcreteAbsInterpOuterNestedG ... b1 false`
          have hgb_bl : LLBCSharp.giveBackDataTyLLBC? [1] (.refMut b .int) = none := by
            simp [LLBCSharp.giveBackDataTyLLBC?]; exact hb1
          have hgb_b : LLBCSharp.giveBackDataTy? [1] (.refMut b .int) = none := by
            simp [LLBCSharp.giveBackDataTy?]; exact hb1
          have hgb_mg : LLBCSharp.giveBackDataTy? [1]
              (LLBCSharp.Ty.adt (mutexGuardSpec 0 (.refMut b .int))) = none := by
            simp [LLBCSharp.giveBackDataTy?, LLBCSharp.combineAdtBackTys,
              LLBCSharp.giveBackDataTyList?, hgb_bl, LLBCSharp.combinePairBackTy]
          have ht_mg_nested : (LLBCSharp.Ty.adt (mutexGuardSpec 0 (.refMut b .int))).nestedMutShapeOk = Bool.true :=
            ht_mg_flat
          unfold LLBCSharp.IrisWP.ConcreteAbsInterpOuterNestedG
          rw [hshr_nil, hv_g_llbc]
          dsimp only [List.zip, List.map]
          simp only [toSymbolicTy, ho0, hni, hne10, hcr0_b, hb_hb, hb_fm,
            LLBCSharp.IrisWP.llbcMutProjSlotsAt,
            LLBCSharp.IrisWP.adtShrSlotsAt, LLBCSharp.IrisWP.shrTokAt,
            LLBCSharp.IrisWP.llbcBorrowsOutListAtNested,
            LLBCSharp.IrisWP.llbcBorrowsOutAtNested,
            LLBCSharp.FunDecl.outerChildDataTysAt,
            LLBCSharp.Ty.nestedMutInnerDataTysForOuter,
            mutexGuardSpec, Bool.false_eq_true, Bool.and_false,
            Bool.true_and, Bool.not_true, beq_self_eq_true, ↓reduceIte,
            List.zipWith, List.elem_cons, List.filter, List.flatMap_cons, List.flatMap_nil,
            List.length, List.map_cons, List.map_nil, List.append_nil]
          isplit
          · iintro %hbot; exfalso; cases hbot
          · iintro %loanHVs %nestedIns %Φ_panic %Ψ %hlen_lh
              Hwp_u Hmut_in _ _ _
            rcases loanHVs with _ | ⟨hv_new, _ | _⟩ <;>
              simp [v_ret_llbc, LLBCSharp.IrisWP.llbcLoansAt] at hlen_lh
            irevert Hmut_in
            simp only [v_ret_llbc, LLBCSharp.IrisWP.llbcLoansAt, List.take,
              List.length, beq_self_eq_true, ↓reduceIte,
              LLBCSharp.IrisWP.absMutLoanInputsNested, LLBCSharp.IrisWP.isNestedMutSlot,
              LLBCSharp.Ty.hasBorrows, LLBCSharp.Ty.nestedMutShapeOk,
              Bool.and_true]
            rcases nestedIns with _ | ⟨⟨v_new, shr_new⟩, _ | _⟩
            · iintro %hbot; iexfalso; ipureintro; exact hbot
            case cons.cons =>
              iintro ⟨_, Hbot⟩
              irevert Hbot
              unfold LLBCSharp.IrisWP.absMutLoanInputsNested
              iintro %hbot; iexfalso; ipureintro; exact hbot
            iintro Hpt_new
            icases Hpt_new with ⟨⟨Hpt_new, Hbag_new, %hm_new, %hsym_shr_new⟩, _⟩
            obtain ⟨ℓ_new, n_new, hv_new_eq, hhv_new_eq⟩ := symTyMatchesOwn_refMut_int_inv hm_new
            subst hv_new_eq hhv_new_eq
            have hshr_new_nil : shr_new = [] := by
              cases shr_new with
              | nil => rfl
              | cons _ _ =>
                simp [LLBCSharp.IrisWP.symShrLeaves, LLBCSharp.Ty.hasRef] at hsym_shr_new
            subst hshr_new_nil
            have hno_new : LLBC.Val.hasOuterLoan (.borrowMut ℓ_new (.lit (.int n_new))) = Bool.false := rfl
            have hna_new : valHasNoAdt (.borrowMut ℓ_new (.lit (.int n_new))) = Bool.true := rfl
            have hsym_new_in : LLBCSharp.IrisWP.SymTyMatchesOwn (toSymbolicTy (.refMut b' .int))
                (.borrowMut ℓ_new (.lit (.int n_new))) (.lit (.int n_new)) :=
              symTyMatchesOwn_refMut_int_region_eq b b' hm_new
            irevert Hpt_new
            unfold LLBC.Iris.mutLoanTok
            dsimp only [id]
            iintro ⟨%a_ret', #Haddr_ret', Hcells_new⟩
            icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr_ret Haddr_ret' with %ha_ret_eq
            subst ha_ret_eq
            icases (UnsafeAutomation.ownValCells_extract_slice γt (a_m.shift 1)
                (.borrowMut ℓ_new (.lit (.int n_new))) hno_new)
              $$ Hcells_new with ⟨%vs_new, %hlen_vs_new, Hsl_new, Hown_new⟩
            ihave Hown_new_noadt : ownValNoAdt (.borrowMut ℓ_new (.lit (.int n_new))) vs_new $$ [Hown_new]
            · rw [ownValNoAdt_eq_ownVal (inst := instGS) hna_new γt vs_new]
              iexact Hown_new
            have hb1_unfold :
                b1 [.lit (.int n_new)] =
                  ITree.bind
                    (SpecE.call "mutexguard" "mut_exit"
                      [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid)), .lit (.int n_new)]
                      (.data .unit) none)
                    fun _ => .ret [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))] := rfl
            irevert Hwp_u
            unfold wpMWith
            dsimp only [List.take, List.drop]
            rw [hb1_unfold, wpWith_bind_eq]
            iintro Hwp_u
            have hlen_sym_na :
                List.length vs_new = (LLBC.Ty.refMut b' LLBC.Ty.int).sizeof ∧
                LLBCSharp.IrisWP.SymTyMatchesOwn (LLBCSharp.Ty.refMut b' LLBCSharp.Ty.int)
                  (.borrowMut ℓ_new (.lit (.int n_new))) (.lit (.int n_new)) ∧
                valHasNoAdt (.borrowMut ℓ_new (.lit (.int n_new))) = Bool.true := by
              refine ⟨?_, hsym_new_in, hna_new⟩
              simpa [LLBC.Ty.sizeof, LLBC.Val.sizeof] using hlen_vs_new
            imod Hclose_g $$ %(.borrowMut ℓ_new (.lit (.int n_new))) %(.lit (.int n_new)) %vs_new
                %Φ_panic %(fun _ => iprop(|={E}=> Ψ [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))]))
                %hlen_sym_na Hsl_new Hown_new_noadt [Hwp_u] with ⟨HΨ_out, Hown_guard_out⟩
            · iapply (LeanDev.ITree.Iris.wpWith_wand (GF := GF)
                (MSpecs := LeanDev.ITree.Iris.HasMagicSpecs.mspecs) (M := E)) $$ [] Hwp_u
              iintro %_u HΨ_ret
              irevert HΨ_ret
              rw [wpWith_ret]
              iintro HΨ_ret
              iexact HΨ_ret
            imod HΨ_out with HΨ_fin
            let v_g_out : LLBC.Val :=
              .adt (mutexGuardSpec ρ' (.refMut b' .int)) (.prod (.nat mid) (.nat mgid))
                ownAux_g [.ptr a_m]
            ihave Hown_v_g_out : LLBC.Iris.ownVal γt v_g_out [.ptr a_m] $$ [Hown_guard_out]
            · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
              isplitl []; · ipureintro; exact ⟨rfl, rfl⟩
              erw [hadt.2.1 ρ' (.refMut b' .int) rfl]
              dsimp only [mutexGuardBorrowSemAdtEntry]
              isplitl []; · ipureintro; rfl
              iexact Hown_guard_out
            ihave Hag_sl_out : (a_g ↦slice [PL.Cell.ptr a_m]) $$ [Hag_c]
            · iapply (PL.Iris.pointsToSlice_singleton a_g (.own 1) (.ptr a_m)).mpr
              iexact Hag_c
            ihave Hcells_g_out : LLBC.Iris.ownValCells γt a_g v_g_out $$ [Hag_sl_out Hown_v_g_out]
            · iapply (LLBC.Iris.ownValCells_iff_ownVal rfl).mpr
              iexists [.ptr a_m]; iframe Hag_sl_out Hown_v_g_out
            imodintro
            iexists [.adt "MutexGuard" (.prod (.nat mid) (.nat mgid))]
            isplitl []; · ipureintro; rfl
            iframe HΨ_fin
            isplitl [Hcells_g_out]
            · unfold LLBCSharp.IrisWP.concreteAbsMutOutputsNested LLBCSharp.IrisWP.isNestedMutSlot
              simp only [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows,
                LLBC.TyList.hasBorrows, LLBC.Ty.hasBorrows, ht_mg_nested,
                List.isEmpty_cons, Bool.not_false, Bool.true_or, Bool.true_and,
                ↓reduceIte, List.take]
              isplitl [Hcells_g_out]
              · iexists v_g_out, []
                isplitl [Hcells_g_out]
                · unfold LLBC.Iris.mutLoanTok; iexists a_g; iframe Haddr_g Hcells_g_out
                isplitl []; · unfold LLBCSharp.IrisWP.symRawShrTokBag; ipureintro; trivial
                isplitl []
                · ipureintro; exact ⟨rfl, ρ', ownAux_g, [.ptr a_m], rfl⟩
                · ipureintro
                  refine ⟨.adt (.mk rfl (.cons (.refMut b' b .int) .nil)) ?_ rfl (fun h => by
                    dsimp only [LLBC.AdtSpec.hasBorrows, mutexGuardSpec, LLBC.TyList.hasBorrows,
                      LLBC.Ty.hasBorrows] at h; cases h), ?_⟩
                  · dsimp only [LLBC.AdtSpec.model, mutexGuardSpec]
                    exact .prod (.nat mid) (.nat mgid)
                  · simp [LLBCSharp.IrisWP.symShrLeaves]
              · unfold LLBCSharp.IrisWP.concreteAbsMutOutputsNested; ipureintro; trivial
            isplitl []
            · unfold LLBCSharp.IrisWP.concreteProjMut
              simp only [List.take, List.drop]
              ipureintro; trivial
            isplitl []
            · unfold LLBCSharp.IrisWP.absNestedLoanResiduals LLBCSharp.IrisWP.mkConcreteResCtx
                LLBCSharp.IrisWP.isNestedMutSlot
              dsimp only [resLoan]
              simp only [LLBCSharp.Ty.hasBorrows, LLBCSharp.Ty.nestedMutShapeOk,
                Bool.and_true, ↓reduceIte, LLBCSharp.IrisWP.absNestedLoanResiduals]
              isplitl [] <;> (ipureintro; trivial)
            isplitl []; · iapply BI.BigSepL.bigSepL_singleton.mpr; ipureintro; trivial
            isplitl []; · iapply BI.BigSepL.bigSepL_singleton.mpr; ipureintro; trivial
            isplitl []; · unfold LLBCSharp.IrisWP.rawShrTokBag; ipureintro; trivial
            · exact BI.pure_intro trivial
        · -- Entry 0 (`r = 0`, pipe + main)
          iapply BI.BigSepL.bigSepL_singleton.mpr
          have hgb_bl0 : LLBCSharp.giveBackDataTyLLBC? [0] (.refMut b .int) = none := by
            simp [LLBCSharp.giveBackDataTyLLBC?]; exact hb0
          have hgb_mg0 : LLBCSharp.giveBackDataTy? [0]
              (LLBCSharp.Ty.adt (mutexGuardSpec 0 (.refMut b .int))) = none := by
            simp [LLBCSharp.giveBackDataTy?, LLBCSharp.combineAdtBackTys,
              LLBCSharp.giveBackDataTyList?, hgb_bl0, LLBCSharp.combinePairBackTy]
          have hgb_b0 : LLBCSharp.giveBackDataTy? [0] (.refMut b .int) = none := by
            simp [LLBCSharp.giveBackDataTy?]; exact hb0
          have hmg_hb : (LLBCSharp.Ty.adt (mutexGuardSpec 0 (.refMut b .int))).hasBorrows = Bool.true := by
            simp [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows,
              LLBC.Ty.hasBorrows]
          have hmg_cr0 : (LLBCSharp.Ty.adt (mutexGuardSpec 0 (.refMut b .int))).containsRegion 0 = Bool.true := by
            simp [LLBCSharp.Ty.containsRegion, LLBC.AdtSpec.containsRegion]
          simp only [↓reduceIte]
          isplitl []
          · -- `ConcreteAbsInterpPipeG ... bp false`
            unfold LLBCSharp.IrisWP.ConcreteAbsInterpPipeG
            rw [hv_g_llbc]
            dsimp only [v_ret_llbc, List.zip, List.zipWith, List.flatMap, List.flatten, List.map]
            simp only [toSymbolicTy, ho0, hni, hne10, hmg_hb, hmg_cr0, hcr0_b, hb_hb, hb_fm,
              LLBCSharp.IrisWP.llbcNestedPendingLoansListAt,
              LLBCSharp.IrisWP.llbcNestedPendingLoansAt,
              LLBCSharp.IrisWP.llbcNestedPendingBorrowsAt,
              LLBCSharp.FunDecl.remSlotTysFor, LLBCSharp.lookupErasedSlotTys,
              LLBCSharp.FunDecl.outerChildDataTysAt,
              LLBCSharp.Ty.nestedMutInnerDataTysForOuter,
              hgb_mg0, ht_mg_flat,
              Bool.false_eq_true, Bool.and_false, Bool.true_and,
              beq_self_eq_true, ↓reduceIte,
              List.elem_cons, List.filter, List.filterMap, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil, Nat.add_zero, List.length, List.append_nil,
              Bool.not_true]
            isplit
            · iintro %hbot; exfalso; cases hbot
            · iintro %pipeIns %Φ_panic %Ψ %hlen_pi Hwp_p Hpend_in _ _
              have hnil : pipeIns = [] := List.eq_nil_of_length_eq_zero (by simpa [hcr0_b] using hlen_pi)
              subst hnil
              irevert Hwp_p Hpend_in
              unfold wpMWith LLBCSharp.IrisWP.concretePendingProjInputs
                LLBCSharp.IrisWP.pendingProjLoanShrAtom LLBCSharp.IrisWP.mkConcreteResCtx
              rw [hgb_mg0, wpWith_ret]
              dsimp only [resBor]
              iintro Hfupd_p ⟨⟨%v_p, %shr_p, ⟨%hshr_p, %ρ_p, %ownAux_p, %vs_p, %hv_p_eq⟩, Hproj_p⟩, _⟩
              subst hv_p_eq hshr_p
              imod Hfupd_p with HΨ_p
              imodintro
              iexists []
              isplitl []; · ipureintro; rfl
              iframe HΨ_p
              isplitl []
              · unfold LLBCSharp.IrisWP.concretePendingProjOutputs
                dsimp only [List.drop, List.take]
                ipureintro; trivial
              isplitl [Hproj_p]
              · dsimp only [List.drop, remAbs]
                simp only [beq_self_eq_true, ↓reduceIte]
                irevert Hproj_p
                have hadt_idxs : ∀ t : LLBC.Ty,
                    LLBCSharp.IrisWP.adtShrBackIdxs [0] (mutexGuardSpec 0 t) = [0] := fun _ => rfl
                simp only [LLBCSharp.IrisWP.ProjResShr_adt, hadt_idxs,
                  List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
                  LLBCSharp.IrisWP.adtProjListShr]
                erw [hadt.2.1 ρ_p (.refMut b' .int) rfl]
                dsimp only [mutexGuardBorrowSemAdtEntry]
                iintro ⟨_, Hproj_p⟩
                irevert Hproj_p
                simp only [BI.BigSepL.bigSepL_singleton.to_eq]
                iintro Hproj_p
                iexact Hproj_p
              · ipureintro; trivial
          · -- `ConcreteAbsInterpMainNestedG ... bm false`
            unfold LLBCSharp.IrisWP.ConcreteAbsInterpMainNestedG
            rw [hshr_nil, hv_g_llbc]
            dsimp only [v_ret_llbc, List.zip, List.map]
            simp only [toSymbolicTy, hne10, heq10, hmg_hb, hmg_cr0, hcr0_b, hb_hb, hb_fm,
              LLBCSharp.IrisWP.llbcLoansAt,
              LLBCSharp.IrisWP.llbcMutProjSlotsAt,
              LLBCSharp.IrisWP.adtShrSlotsAt, LLBCSharp.IrisWP.llbcNestedRetMutProjSlotsAt,
              LLBCSharp.IrisWP.llbcNestedAdtShrSlotsAt, LLBCSharp.IrisWP.llbcBorrowsOutListAtNested,
              LLBCSharp.IrisWP.llbcBorrowsOutAtNested, LLBCSharp.IrisWP.llbcNestedParamMutSlotsAt,
              LLBCSharp.IrisWP.shrTokAt, LLBCSharp.FunDecl.remSlotTysFor,
              LLBCSharp.lookupErasedSlotTys,
              hgb_mg0, ht_mg_flat,
              Option.isSome_none, Bool.false_eq_true, Bool.and_false, Bool.true_and,
              ↓reduceIte,
              List.zipWith, List.filter, List.flatMap_cons, List.flatMap_nil, List.map_nil,
              List.length, List.append_nil, Bool.not_true]
            isplit
            · iintro %hbot; exfalso; cases hbot
            · iintro %mainIns %Φ_panic %Ψ %hlen_mi Hwp_m _ _ Hrem_abs _ _ _
              have hnil : mainIns = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen_mi)
              subst hnil
              irevert Hwp_m Hrem_abs
              unfold wpMWith
              rw [wpWith_ret]
              dsimp only [remAbs]
              simp only [beq_self_eq_true, ↓reduceIte]
              iintro Hfupd_m Hproj_m
              imod Hfupd_m with HΨ_m
              imodintro
              iexists []
              isplitl []; · ipureintro; rfl
              iframe HΨ_m
              isplitl []; · unfold LLBCSharp.IrisWP.concreteAbsMutOutputs; dsimp only [List.take]; ipureintro; trivial
              isplitl []; · unfold LLBCSharp.IrisWP.concreteProjMut; dsimp only [List.drop]; ipureintro; trivial
              isplitl []; · unfold LLBCSharp.IrisWP.rawShrTokBag; ipureintro; trivial
              · have hadt_idxs : ∀ t : LLBC.Ty,
                    LLBCSharp.IrisWP.adtShrBackIdxs [0] (mutexGuardSpec 0 t) = [0] := fun _ => rfl
                have hcond_mg : ((mutexGuardSpec 0 (.refMut b .int)).hasBorrows &&
                    LLBC.AdtSpec.containsRegion 0 (mutexGuardSpec 0 (.refMut b .int))) = Bool.true := by
                  simp [LLBC.AdtSpec.hasBorrows, LLBC.AdtSpec.containsRegion,
                    LLBC.TyList.hasBorrows, LLBC.Ty.hasBorrows]
                have hproj_step :
                    mutexGuardBorrowAdtProj (GF := GF) (.refMut b' .int) 0 γt
                      (.prod (.nat mid) (.nat mgid)) (.lit .unit) ⊢
                    LLBCSharp.IrisWP.concreteProjShr γt 0
                      ([] ++
                        if ((mutexGuardSpec 0 (.refMut b .int)).hasBorrows &&
                            LLBC.AdtSpec.containsRegion 0 (mutexGuardSpec 0 (.refMut b .int))) = Bool.true
                        then [(LLBCSharp.Ty.adt (mutexGuardSpec 0 (.refMut b .int)),
                          .adt (mutexGuardSpec ρ' (.refMut b' .int))
                            ((ModelVal.nat mid).prod (ModelVal.nat mgid)) ownAux_g [PL.Cell.ptr a_m])]
                        else []) := by
                  iintro Hpm
                  irevert Hpm
                  unfold LLBCSharp.IrisWP.concreteProjShr
                  simp only [List.nil_append, hcond_mg, ↓reduceIte, LLBCSharp.IrisWP.ProjResShr_adt,
                    hadt_idxs, List.isEmpty_cons, Bool.false_eq_true,
                    LLBCSharp.IrisWP.adtProjListShr]
                  iintro Hpm
                  isplitr []
                  · isplitl []
                    · ipureintro; exact .mk rfl (.cons (.refMut b' b .int) .nil)
                    · erw [hadt.2.1 ρ' (.refMut b' .int) rfl]
                      dsimp only [mutexGuardBorrowSemAdtEntry]
                      iapply BI.BigSepL.bigSepL_singleton.mpr
                      iexact Hpm
                  · unfold LLBCSharp.IrisWP.concreteProjShr
                    ipureintro; trivial
                iapply hproj_step
                iexact Hproj_m

end BorrowExternSoundNested

end LeanDev.LLBC.MutexGuardLib
