import LeanDev.Examples.Lib.AtomicMutex
import LeanDev.UnsafeAutomationProj

/-!
# Lock-Invariant `"mutex"` MagicSpecs & Domain-Parametric Soundness (`Examples/Lib/MutexScope.lean`)

Extracts the reusable user-level lock-invariant `"mutex"` specifications (`userScopeN`,
`scopeMutexBody`, `MutexLockAcquireIdx`, `MutexLockReleaseIdx`, `MutexIntoInnerIdx`,
`mutexScopeHoare`, `mutexScopeMagicSpecs`) and proves the polymorphic soundness theorems
`mutexNewScope_sound`, `mutexIntoInnerScope_sound`, and `mutexWithLockScope_sound` against an
arbitrary `MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE` satisfying `hdom_mutex` on domain `"mutex"`,
requiring only `[LLBC.Iris.LLBCBaseGS hlc GF] [AtomicMutexGpreS GF]`.
-/

namespace LeanDev.LLBC.MutexLib

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp (SpecE SpecCall SpecRetShape)
open LeanDev.LLBCSharp.IrisWP
open LeanDev.UnsafeAutomation
open _root_.Iris _root_.Iris.Std _root_.Iris.Std.LawfulSet _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode _root_.Iris.ProgramLogic

/-! ## Section 1: User-Level Lock-Invariant `"mutex"` Specifications -/

/-- User-level lock-invariant namespace inside `syncN`, disjoint from `libSyncN`, `pcellN`, `chanN`. -/
def userScopeN : Namespace := LLBC.Iris.syncN .@ "user_scope"

theorem userScopeN_sub_syncN : (↑userScopeN : CoPset) ⊆ (↑LLBC.Iris.syncN : CoPset) :=
  nclose_subseteq _ _

theorem userScopeN_mid_sub_syncN (mid : Nat) :
    (↑(userScopeN .@ mid) : CoPset) ⊆ (↑LLBC.Iris.syncN : CoPset) :=
  CoPset.subseteq_trans (nclose_subseteq _ _) userScopeN_sub_syncN

theorem userScopeN_disj_libSyncN : userScopeN ## LLBC.Iris.libSyncN :=
  ndot_ne_disjoint LLBC.Iris.syncN (by decide)

theorem userScopeN_disj_pcellN : userScopeN ## LLBC.Iris.pcellN :=
  ndot_ne_disjoint LLBC.Iris.syncN (by decide)

theorem libSyncN_mid_sub_syncN (mid : Nat) :
    (↑(LLBC.Iris.libSyncN .@ mid) : CoPset) ⊆ (↑LLBC.Iris.syncN : CoPset) :=
  CoPset.subseteq_trans (nclose_subseteq _ _) LLBC.Iris.libSyncN_sub_syncN

theorem pcellN_sub_diff_libSyncN (cid : LLBC.CellId) (mid : Nat) {E : CoPset}
    (hsub : ↑LLBC.Iris.syncN ⊆ E) :
    (↑(LLBC.Iris.pcellN .@ cid) : CoPset) ⊆ E \ ↑(LLBC.Iris.libSyncN .@ mid) := by
  intro x hx
  have hp : x ∈ E := hsub x (LLBC.Iris.pcellN_cid_sub_syncN cid x hx)
  have hnp : x ∉ (↑(LLBC.Iris.libSyncN .@ mid) : CoPset) := by
    intro hbad
    exact LLBC.Iris.pcellN_disj_libSyncN x
      ⟨(nclose_subseteq LLBC.Iris.pcellN _ :
          (↑(LLBC.Iris.pcellN .@ cid) : CoPset) ⊆ ↑LLBC.Iris.pcellN) x hx,
       (nclose_subseteq LLBC.Iris.libSyncN _ :
          (↑(LLBC.Iris.libSyncN .@ mid) : CoPset) ⊆ ↑LLBC.Iris.libSyncN) x hbad⟩
  exact mem_diff.mpr ⟨hp, hnp⟩

local instance instTimelessMutexGhost_scope {GF : BundledGFunctors} [AtomicMutexGpreS GF]
    (mid : Nat) (q : Qp) (st : Option LLBC.DataVal) :
    BI.Timeless (PROP := IProp GF) (mutexGhost mid q st) := by
  unfold mutexGhost; infer_instance

local instance instTimelessMutexModel_scope {GF : BundledGFunctors} [AtomicMutexGpreS GF]
    (mid : Nat) (hv : LLBC.DataVal) :
    BI.Timeless (PROP := IProp GF) (mutexModel mid hv) := by
  unfold mutexModel; infer_instance

/-- Cancelable user invariant body for concurrent `&Mutex<T>`:
    either unlocked with `(mutexModel mid hv ∗ P hv)` or locked with
    `(mutexGhost mid 1.half none ∗ L_inv)`. -/
def scopeMutexBody {GF : BundledGFunctors} [AtomicMutexGpreS GF]
    (mid : Nat) (P : LLBC.DataVal → IProp GF) (L_inv : IProp GF) : IProp GF :=
  iprop((∃ hv, mutexModel mid hv ∗ P hv) ∨ (mutexGhost mid (1 : Qp).half none ∗ L_inv))

/-- Index for `"mutex"."acquire"` in `mutexScopeHoare`: opens `cinv (userScopeN .@ mid)` inside `PL`
    using the caller's timeless invariant `(P, L_inv)` and view-shift `∀ hv, P hv ==∗ L_inv ∗ R hv`. -/
structure MutexLockAcquireIdx (GF : BundledGFunctors) where
  γ_u : GName
  q_u : Qp
  P : LLBC.DataVal → IProp GF
  L_inv : IProp GF
  R : LLBC.DataVal → IProp GF
  ht_P : ∀ hv, BI.Timeless (P hv)
  ht_L : BI.Timeless L_inv

/-- Index for `"mutex"."release"` in `mutexScopeHoare`: closes `cinv (userScopeN .@ mid)` inside `PL`
    using the caller's `Q_rel -∗ L_inv ==∗ P hv' ∗ S_out`. -/
structure MutexLockReleaseIdx (GF : BundledGFunctors) where
  γ_u : GName
  q_u : Qp
  P : LLBC.DataVal → IProp GF
  L_inv : IProp GF
  Q_rel : IProp GF
  S_out : IProp GF
  ht_P : ∀ hv, BI.Timeless (P hv)
  ht_L : BI.Timeless L_inv

/-- Index for `"mutex"."into_inner"` using a cancelable user lock-invariant `cinv`:
    cancels `cinv` inside `mutexIntoInnerScope_sound`, refuting the locked disjunct via
    the owned `mutexGhost mid 1 (some hv_m)` and returning `idx.P hv_m`. -/
structure MutexIntoInnerIdx (GF : BundledGFunctors) where
  γ_u : GName
  P : LLBC.DataVal → IProp GF
  L_inv : IProp GF

/-- Lock-invariant Hoare specifications for `"mutex"` (`new`, `into_inner`, `acquire`, `release`). -/
def mutexScopeHoare {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [CInvG GF]
    [AtomicMutexGpreS GF] :
    ∀ c : LLBCSharp.SpecCall, HoareMagicSpec GF SpecE c
  | ⟨"mutex", "new", [hv], _, .data (.adt "Mutex" .nat)⟩ =>
    { Idx := Unit
      Pre _ := iprop(True)
      Post _ (mid : Nat) := mutexModel mid hv }
  | ⟨"mutex", "into_inner", [.adt "Mutex" (.nat mid)], _, .data τ_D⟩ =>
    { Idx := LLBC.DataVal ⊕ MutexIntoInnerIdx GF
      Pre := Sum.elim
        (fun hv => mutexModel mid hv)
        (fun idx => iprop(
          □ CancelableInvariant.cinv (userScopeN .@ mid) idx.γ_u
              (scopeMutexBody mid idx.P idx.L_inv) ∗
          CancelableInvariant.own idx.γ_u 1))
      Post := fun x r => Sum.elim
        (fun hv => iprop(⌜LLBC.toDataValD τ_D r = hv⌝))
        (fun idx => idx.P (LLBC.toDataValD τ_D r)) x }
  | ⟨"mutex", "acquire", [.adt "Mutex" (.nat mid)], _, .data τ_D⟩ =>
    { Idx := MutexLockAcquireIdx GF
      Pre idx := iprop(
        □ CancelableInvariant.cinv (userScopeN .@ mid) idx.γ_u (scopeMutexBody mid idx.P idx.L_inv) ∗
        CancelableInvariant.own idx.γ_u idx.q_u ∗
        (∀ hv, idx.P hv ==∗ idx.L_inv ∗ idx.R hv))
      Post idx r := iprop(
        CancelableInvariant.own idx.γ_u idx.q_u ∗
        ∃ hv, ⌜LLBC.toDataValD τ_D r = hv⌝ ∗ idx.R hv) }
  | ⟨"mutex", "release", [.adt "Mutex" (.nat mid), hv'], _, .data .unit⟩ =>
    { Idx := MutexLockReleaseIdx GF
      Pre idx := iprop(
        □ CancelableInvariant.cinv (userScopeN .@ mid) idx.γ_u (scopeMutexBody mid idx.P idx.L_inv) ∗
        CancelableInvariant.own idx.γ_u idx.q_u ∗
        idx.Q_rel ∗
        (idx.Q_rel -∗ idx.L_inv ==∗ idx.P hv' ∗ idx.S_out))
      Post idx _ := iprop(
        CancelableInvariant.own idx.γ_u idx.q_u ∗ idx.S_out) }
  | _ => { Idx := Empty, Pre e := e.elim, Post e _ := e.elim }

/-- Lock-invariant `"mutex"` `MagicSpecs GF SpecE` for concurrent `&Mutex<T>`. -/
def mutexScopeMagicSpecs {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [CInvG GF]
    [AtomicMutexGpreS GF] : MagicSpecs GF SpecE :=
  MagicSpecs.ofHoareAll mutexScopeHoare

/-! ## Section 2: Ghost-State & CallWrap Helpers -/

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

theorem mutexPark_op_half {GF : BundledGFunctors} [AM : AtomicMutexGpreS GF]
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

theorem mutexPark_update_split {hlc : HasLC} {GF : BundledGFunctors}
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

theorem mutexPark_join_agree {GF : BundledGFunctors} [AM : AtomicMutexGpreS GF]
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

theorem mutexGhost_op_half {GF : BundledGFunctors} [AM : AtomicMutexGpreS GF]
    {mid : Nat} {st : Option LLBC.DataVal} :
    mutexGhost (GF := GF) mid 1 st ⊣⊢
      mutexGhost (GF := GF) mid (1 : Qp).half st ∗ mutexGhost (GF := GF) mid (1 : Qp).half st :=
  ⟨@mutexGhost_split GF AM mid st, by
    have hc := @mutexGhost_combine GF AM mid (1 : Qp).half (1 : Qp).half st
    rw [Qp.half_add_half 1] at hc
    exact hc⟩

theorem mutexGhost_agree_update {hlc : HasLC} {GF : BundledGFunctors}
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

theorem scopeMutexBody_timeless {GF : BundledGFunctors} [AM : AtomicMutexGpreS GF]
    (mid : Nat) (P : LLBC.DataVal → IProp GF) (L_inv : IProp GF)
    (ht_P : ∀ hv, BI.Timeless (P hv)) (ht_L : BI.Timeless L_inv) :
    BI.Timeless (scopeMutexBody (GF := GF) mid P L_inv) := by
  unfold scopeMutexBody
  infer_instance

/-! ## Section 3: Domain-Parametric Polymorphic Soundness (`mutexNewScope_sound`, `mutexIntoInnerScope_sound`, `mutexWithLockScope_sound`) -/

theorem mutexNewScope_sound {hlc : HasLC} {st : Iris.Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [AtomicMutexGpreS GF]
    (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF SpecE)
    (hdom_mutex : ∀ (γt : LLBC.ThreadId) (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF),
      c.domain = "mutex" → (MSpecs γt).run c M Ψ ⊢ mutexScopeMagicSpecs.run c M Ψ)
    {lp : LinkedProg SpecE} {τ : LLBC.Ty} {name : String}
    (hsend : τ.isSend = Bool.true) (hnb : τ.hasBorrows = Bool.false)
    (hadt_mutex : LLBC.Iris.evalAdtSpecSem (lp.adtEnv (hlc := hlc) (GF := GF)) (mutexSpec τ) =
      mutexSemAdtEntry τ (LLBC.Iris.evalTySem (lp.adtEnv (hlc := hlc) (GF := GF)) τ))
    (hfind : lp.fnEnv name = some (mutexNewExtern τ name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS lp;
    ExternFnBodySound st (GF := GF) MSpecs lp (mutexNewExtern τ name) := by
  letI : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS lp
  refine externFnBodySound_fSem_unary_plain (hlc := hlc) (st := st) (GF := GF)
    (MSpecs := MSpecs) (ef := mutexNewExtern τ name) hfind
    (hnb := (hasBorrows_toSymbolicTy τ).trans hnb) (hbody := ?_)
  intro _ γt E hsub i hi_fn hfd hv_x vs_x v_x
    hi_pls hi_ll hhv_eq hi_shr htm_x calleeEnv b_x localBlocks' retBlock hlb hlu
  letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
  letI : LeanDev.ITree.Iris.HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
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
  erw [LeanDev.ITree.Iris.wpWithFail_bind_eq, wpWithFail_specE_call]
  iintro Hwp
  ihave Hspec := (hdom_mutex γt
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
  rw [LeanDev.ITree.Iris.wpWithFail_ret]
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
    mutexSpec_hasMutBorrows τ hnb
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
    [LLBC.Iris.LLBCBaseGS hlc GF] [AtomicMutexGpreS GF]
    (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF SpecE)
    (hdom_mutex : ∀ (γt : LLBC.ThreadId) (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF),
      c.domain = "mutex" → (MSpecs γt).run c M Ψ ⊢ mutexScopeMagicSpecs.run c M Ψ)
    {lp : LinkedProg SpecE} {τ : LLBC.Ty} {name : String}
    (hnb : τ.hasBorrows = Bool.false)
    (hadt_mutex : LLBC.Iris.evalAdtSpecSem (lp.adtEnv (hlc := hlc) (GF := GF)) (mutexSpec τ) =
      mutexSemAdtEntry τ (LLBC.Iris.evalTySem (lp.adtEnv (hlc := hlc) (GF := GF)) τ))
    (hfind : lp.fnEnv name = some (mutexIntoInnerExtern τ name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS lp;
    ExternFnBodySound st (GF := GF) MSpecs lp (mutexIntoInnerExtern τ name) := by
  letI : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS lp
  refine externFnBodySound_fSem_unary_plain (hlc := hlc) (st := st) (GF := GF)
    (MSpecs := MSpecs) (ef := mutexIntoInnerExtern τ name) hfind
    (hnb := by simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, mutexSpec,
      LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows, hnb])
    (hbody := ?_)
  intro _ γt E hsub i hi_fn hfd hv_m vs_m v_m
    hi_pls hi_ll hhv_eq hi_shr htm_m calleeEnv b_m localBlocks' retBlock hlb hlu
  letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
  letI : LeanDev.ITree.Iris.HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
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
            erw [LeanDev.ITree.Iris.wpWithFail_bind_eq, wpWithFail_specE_call]
            iintro Hwp
            let τ_D := LLBC.eraseTyDataLLBC τ
            ihave Hspec := (hdom_mutex γt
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
              irevert Hwp_ret; rw [LeanDev.ITree.Iris.wpWithFail_ret]; iintro HΨ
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
                mutexSpec_hasMutBorrows τ hnb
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
                mutexSpec_hasMutBorrows τ hnb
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
                  · irevert Hwp_ret; rw [LeanDev.ITree.Iris.wpWithFail_ret]; rw [hr_eq]; iintro $
                · icases Hlocked with ⟨Hgh_bad, _⟩
                  icases mutexGhost_agree $$ Hgh_m Hgh_bad with %hbad
                  cases hbad
              · rw [hfd]; simp [LLBC.FunSig.toSymbolicStub]; itrivial
          | _ => dsimp only [mutexSemAdtEntry]; iintro ⟨_, _, H⟩; iexfalso; iexact H
        | _ => dsimp only [mutexSemAdtEntry]; iintro ⟨_, _, H⟩; iexfalso; iexact H
      | _ => dsimp only [mutexSemAdtEntry]; iintro ⟨_, _, H⟩; iexfalso; iexact H

theorem wp_mutex_spin_loop_scope {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [AtomicMutexGpreS GF]
    (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF SpecE)
    {lp : LinkedProg SpecE} {γt : LLBC.ThreadId}
    {τ : LLBC.Ty} {i : LLBCSharp.IrisWP.FunSpecIdx lp.toSymbolicProg}
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {b_m b_cas : PL.BlockId} {a : PL.Addr} {cid_lk cid_v : LLBC.CellId}
    {mid γ_sh_lk γ_sh_v γ_m : GName} {q : Qp} (idx_acq : MutexLockAcquireIdx GF)
    (K_it : LLBC.DataVal → ITree (BaseE ⊕ₑ SpecE) (LLBCSharp.FnOutcome SpecE)) :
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
        LeanDev.ITree.Iris.wpWithFail (MSpecs γt) E i.Φ_fail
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
          LeanDev.ITree.Iris.wpWithFail (MSpecs γt) E i.Φ_fail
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
    pl_step; pl_step
    iapply PL.Iris.wp_loop_cont_zero
    inext
    iapply IH $$ Hbm_c [Hbcas_c] Ho_lk' Ho_v_inv' Ho_m_inv' Ho_m_mine' Ho_u_acq Hfupd_acq Hcont_acq
    iexists PL.Cell.false; iexact Hbcas_c

theorem mutexWithLockScope_sound {hlc : HasLC} {st : Iris.Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [AtomicMutexGpreS GF]
    (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF SpecE)
    (hdom_mutex : ∀ (γt : LLBC.ThreadId) (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF),
      c.domain = "mutex" → (MSpecs γt).run c M Ψ ⊢ mutexScopeMagicSpecs.run c M Ψ)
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
    ExternFnBodySound st (GF := GF) MSpecs lp
      (mutexWithLockExtern τ [] τ_Env τ_R cbName name cb_sem) := by
  letI : LLBC.Iris.LLBCGS hlc GF := lpLLBCGS lp
  refine externFnBodySound_of_fSem (hlc := hlc) (st := st) (GF := GF)
    (MSpecs := MSpecs)
    (ef := mutexWithLockExtern τ [] τ_Env τ_R cbName name cb_sem) hfind ?_
  intro instGS γt E hsub i _ hfd hlen_ll hlen_hv htm hshr
  letI : InvGS_gen hlc GF := LLBC.Iris.LLBCBaseGS.invGS
  letI : LeanDev.ITree.Iris.HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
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
            dsimp only [LLBCSharp.Ty.hasBorrows]
            rw [mutexSpec_hasBorrows_eq, hnb]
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
            erw [LeanDev.ITree.Iris.wpWithFail_bind_eq, wpWithFail_specE_call]
            iintro Hwp
            ihave Hspec_acq := (hdom_mutex γt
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
            let K_out : LLBCSharp.FnOutcome SpecE →
                ITree (BaseE ⊕ₑ SpecE) (LLBCSharp.FnOutcome SpecE) :=
              fun out =>
                match out with
                | .inl (hv_ret, backs_cb) =>
                  match backs_cb with
                  | back_0 :: _ =>
                    ITree.bind (back_0 []) (fun outs_0 =>
                      match outs_0 with
                      | [hv_val'] =>
                        ITree.bind
                          (SpecE.call "mutex" "release"
                            [.adt "Mutex" (.nat mid), hv_val'] (.data .unit))
                          (fun _ => .ret (.inl (hv_ret, [])))
                      | _ => ITree.ub)
                  | [] => ITree.ub
                | .inr _ => ITree.abort
            let K_cb : LLBC.DataVal →
                ITree (BaseE ⊕ₑ SpecE) (LLBCSharp.FnOutcome SpecE) :=
              fun hv_arg =>
                ITree.bind (cb_sem [hv_arg, hv_env]) K_out
            have henv_mut_sym : (LLBCSharp.toSymbolicTy τ_Env).hasNonStaticMutBorrows = Bool.false :=
              hasNonStaticMutBorrows_false_of_hasMutBorrows_false
                (hasMutBorrows_false_of_hasBorrows_false ((hasBorrows_toSymbolicTy τ_Env).trans henv_nb))
            irevert Hcont_acq
            simp only [henv_mut_sym, Bool.false_eq_true, ↓reduceIte]
            iintro Hcont_acq
            ihave Hloop := wp_mutex_spin_loop_scope MSpecs (lp := lp) (γt := γt) (τ := τ)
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
            have henv_mut_sym : (LLBCSharp.toSymbolicTy τ_Env).hasNonStaticMutBorrows = Bool.false :=
              hasNonStaticMutBorrows_false_of_hasMutBorrows_false
                (hasMutBorrows_false_of_hasBorrows_false henv_nb_sym)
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
                Φ_fail := i.Φ_fail
                Ψ_itree := fun out =>
                  LeanDev.ITree.Iris.wpWithFail (MSpecs γt) E i.Φ_fail (K_out out) i.Ψ_itree }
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
                dsimp only [idx_cb, K_cb]
                try simp only [henv_mut_sym, Bool.false_eq_true, ↓reduceIte]
                erw [LeanDev.ITree.Iris.wpWithFail_bind_eq]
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
                dsimp only [LLBCSharp.IrisWP.funSpecPost, idx_cb, K_out]
                iintro ⟨%panicBacks, -, Hpanic, -⟩
                iapply _root_.Iris.fupd_wp
                imod Hpanic
                irevert Hpanic
                rw [LeanDev.ITree.Iris.wpWithFail_abort]
                iintro Habort
                imod Habort
                imodintro
                rw [← show (PL.Iris.EctxItem.storeR (.val (.val [.ptr ⟨retBlock, 0⟩]))).fillItem
                    (.val (.eff .panic)) =
                    (PL.Iris.Expr.val (.val [.ptr ⟨retBlock, 0⟩])).store (.val (.eff .panic)) from rfl]
                iapply (PL.Iris.wp_bubble_eff (Ki := .storeR _) rfl)
                iintro !>
                pl_steps
                iframe Hth
                dsimp only [LLBCSharp.IrisWP.funSpecPost]
                imodintro; iexact Habort
              | abort =>
                irevert Hpost_cb
                dsimp only [LLBCSharp.IrisWP.funSpecPost, idx_cb]
                iintro Habort
                iapply _root_.Iris.fupd_wp
                imod Habort
                imodintro
                rw [← show (PL.Iris.EctxItem.storeR (.val (.val [.ptr ⟨retBlock, 0⟩]))).fillItem
                    (.val (.eff .abort)) =
                    (PL.Iris.Expr.val (.val [.ptr ⟨retBlock, 0⟩])).store (.val (.eff .abort)) from rfl]
                iapply (PL.Iris.wp_bubble_eff (Ki := .storeR _) rfl)
                iintro !>
                pl_steps
                iframe Hth
                dsimp only [LLBCSharp.IrisWP.funSpecPost]
                imodintro; iexact Habort
              | ret | brk _ | cont _ =>
                irevert Hpost_cb; dsimp only [LLBCSharp.IrisWP.funSpecPost]; iintro Hbad; iexfalso; iexact Hbad
            | val vs_ret =>
              irevert Hpost_cb
              dsimp only [LLBCSharp.IrisWP.funSpecPost]
              iintro ⟨%v_ret_llbc, %hv_ret, %backHVs, %shrRets,
                ⟨%hlen_ret, %hll_ret, %hol_ret, %hsz_ret, %htm_ret, %hlen_b, %hsm_ret⟩,
                Hown_ret, Hraw_ret, Hfupd_tup, Hconc_list⟩
              have hcb_mut : idx_cb.fd.hasNonStaticMutSignature = Bool.true := by
                simp [idx_cb, LLBC.FunSig.toSymbolicStub,
                  LLBCSharp.FunDecl.hasNonStaticMutSignature,
                  LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasNonStaticMutBorrows]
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
              dsimp only [idx_cb, K_out]
              erw [LeanDev.ITree.Iris.wpWithFail_bind_eq]
              iintro Hwp_back0
              imod Hconc_0_b $$ %(@List.nil LLBC.DataVal) %i.Φ_fail
                %(fun outs_0 => LeanDev.ITree.Iris.wpWithFail (MSpecs γt) E i.Φ_fail
                  (match outs_0 with
                  | [hv_val'] =>
                    ITree.bind
                      (SpecE.call "mutex" "release"
                        [.adt "Mutex" (.nat mid), hv_val'] (.data .unit))
                      (fun _ => .ret (.inl (hv_ret, [])))
                  | _ => ITree.ub)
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
              erw [LeanDev.ITree.Iris.wpWithFail_bind_eq, wpWithFail_specE_call]
              iintro Hwp_rel
              ihave Hspec_rel := (hdom_mutex γt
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
                  rw [LeanDev.ITree.Iris.wpWithFail_ret]
                  iintro HΦ_rel
                  let u_m_out : LLBC.Val :=
                    .adtShr (mutexSpec τ) (.nat mid)
                      (.prod (.nat cid_lk) (.prod (.nat cid_v) (.prod (.nat γ_sh_lk) (.prod (.nat γ_sh_v) (.nat γ_m)))))
                  have hm_mut : (mutexSpec τ).hasMutBorrowsIn (mutexSpec τ).allRegions = Bool.false :=
                    mutexSpec_hasMutBorrows τ hnb
                  have hm_bor : (mutexSpec τ).hasBorrows = Bool.false := by
                    rw [mutexSpec_hasBorrows_eq, hnb]
                  have hmut_wl : (mutexWithLockSig τ [] τ_Env τ_R name).toSymbolicStub.hasNonStaticMutSignature =
                      Bool.false :=
                    hasNonStaticMutSignature_false_of_hasMutSignature_false (by
                      dsimp only [mutexWithLockSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
                        List.map, List.any, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows]
                      rw [hm_mut, hasMutBorrows_false_of_hasBorrows_false hret_nb_sym,
                          hasMutBorrows_false_of_hasBorrows_false henv_nb_sym]
                      rfl)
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
          | _ => dsimp only [mutexSemAdtEntry]; iintro ⟨_, _, H⟩; iexfalso; iexact H

/-! ## Section 4: High-Level Client `wpWithFail` / `wp` Helpers for `"mutex"` Scope Specs -/

section ClientWPHelpers

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [CInvG GF] [AtomicMutexGpreS GF]

theorem wpWithFail_mutexNew_scope
    (MSpecs : MagicSpecs GF SpecE)
    (hdom : ∀ (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF),
      c.domain = "mutex" → mutexScopeMagicSpecs.run c M Ψ ⊢ MSpecs.run c M Ψ)
    (M : CoPset) (Φ_fail : FailPost GF) (τ : LLBC.Ty) (name : String) (hv : LLBC.DataVal) :
    ⊢@{IProp GF}
      wpWithFail MSpecs M Φ_fail ((mutexNewExtern τ name).fSem [hv])
        (fun res => iprop(∃ mid : Nat,
          ⌜res = .inl (.adt "Mutex" (.nat mid), [])⌝ ∗ mutexModel mid hv)) := by
  dsimp only [mutexNewExtern, mutexNewSem]
  erw [LeanDev.ITree.Iris.wpWithFail_bind_eq, wpWithFail_specE_call]
  iapply (hdom ⟨"mutex", "new", [hv], none, .data (.adt "Mutex" .nat)⟩ M _ rfl)
  dsimp only [mutexScopeMagicSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare]
  erw [show mutexScopeHoare ⟨"mutex", "new", [hv], none, .data (.adt "Mutex" .nat)⟩ =
      { Idx := Unit, Pre := fun _ => iprop(True), Post := fun _ (mid : Nat) => mutexModel mid hv }
    from rfl]
  dsimp only
  imodintro
  iexists ()
  isplitl []; · itrivial
  iintro %mid Hmod
  imodintro
  rw [LeanDev.ITree.Iris.wpWithFail_ret]
  imodintro
  iexists mid
  isplitl []; · ipureintro; rfl
  iexact Hmod

theorem wp_mutexNew_scope
    (MSpecs : MagicSpecs GF SpecE)
    (hdom : ∀ (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF),
      c.domain = "mutex" → mutexScopeMagicSpecs.run c M Ψ ⊢ MSpecs.run c M Ψ)
    (M : CoPset) (τ : LLBC.Ty) (name : String) (hv : LLBC.DataVal) :
    ⊢@{IProp GF}
      wp MSpecs M ((mutexNewExtern τ name).fSem [hv])
        (fun res => iprop(∃ mid : Nat,
          ⌜res = .inl (.adt "Mutex" (.nat mid), [])⌝ ∗ mutexModel mid hv)) :=
  wpWithFail_mutexNew_scope MSpecs hdom M ⟨iprop(False), iprop(False)⟩ τ name hv

theorem wpWithFail_mutexIntoInner_model_scope
    (MSpecs : MagicSpecs GF SpecE)
    (hdom : ∀ (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF),
      c.domain = "mutex" → mutexScopeMagicSpecs.run c M Ψ ⊢ MSpecs.run c M Ψ)
    (M : CoPset) (Φ_fail : FailPost GF) (τ : LLBC.Ty) (name : String)
    (mid : Nat) (hv : LLBC.DataVal) :
    mutexModel mid hv -∗
      wpWithFail MSpecs M Φ_fail ((mutexIntoInnerExtern τ name).fSem [.adt "Mutex" (.nat mid)])
        (fun res => iprop(⌜res = .inl (hv, [])⌝)) := by
  iintro Hmod
  let τ_D := LLBC.eraseTyDataLLBC τ
  dsimp only [mutexIntoInnerExtern, mutexIntoInnerSem]
  erw [LeanDev.ITree.Iris.wpWithFail_bind_eq, wpWithFail_specE_call]
  iapply (hdom ⟨"mutex", "into_inner", [.adt "Mutex" (.nat mid)], none, .data τ_D⟩ M _ rfl)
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
  imodintro
  iexists (Sum.inl hv)
  dsimp only [Sum.elim]
  isplitl [Hmod]; · iexact Hmod
  iintro %r %hr
  imodintro
  rw [LeanDev.ITree.Iris.wpWithFail_ret]
  imodintro
  ipureintro
  exact congrArg (fun x => Sum.inl (x, [])) hr

theorem wp_mutexIntoInner_model_scope
    (MSpecs : MagicSpecs GF SpecE)
    (hdom : ∀ (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF),
      c.domain = "mutex" → mutexScopeMagicSpecs.run c M Ψ ⊢ MSpecs.run c M Ψ)
    (M : CoPset) (τ : LLBC.Ty) (name : String) (mid : Nat) (hv : LLBC.DataVal) :
    mutexModel mid hv -∗
      wp MSpecs M ((mutexIntoInnerExtern τ name).fSem [.adt "Mutex" (.nat mid)])
        (fun res => iprop(⌜res = .inl (hv, [])⌝)) :=
  wpWithFail_mutexIntoInner_model_scope MSpecs hdom M ⟨iprop(False), iprop(False)⟩ τ name mid hv

theorem wpWithFail_mutexIntoInner_cinv_scope
    (MSpecs : MagicSpecs GF SpecE)
    (hdom : ∀ (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF),
      c.domain = "mutex" → mutexScopeMagicSpecs.run c M Ψ ⊢ MSpecs.run c M Ψ)
    (M : CoPset) (Φ_fail : FailPost GF) (τ : LLBC.Ty) (name : String)
    (mid : Nat) (γ_u : GName) (P : LLBC.DataVal → IProp GF) (L_inv : IProp GF) :
    □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u (scopeMutexBody mid P L_inv) -∗
      CancelableInvariant.own γ_u 1 -∗
      wpWithFail MSpecs M Φ_fail ((mutexIntoInnerExtern τ name).fSem [.adt "Mutex" (.nat mid)])
        (fun res => iprop(∃ r : LLBC.eraseDataTy (LLBC.eraseTyDataLLBC τ),
          ⌜res = .inl (LLBC.toDataValD (LLBC.eraseTyDataLLBC τ) r, [])⌝ ∗
          P (LLBC.toDataValD (LLBC.eraseTyDataLLBC τ) r))) := by
  iintro #Hcinv Ho_u
  let τ_D := LLBC.eraseTyDataLLBC τ
  dsimp only [mutexIntoInnerExtern, mutexIntoInnerSem]
  erw [LeanDev.ITree.Iris.wpWithFail_bind_eq, wpWithFail_specE_call]
  iapply (hdom ⟨"mutex", "into_inner", [.adt "Mutex" (.nat mid)], none, .data τ_D⟩ M _ rfl)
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
  imodintro
  iexists (Sum.inr ⟨γ_u, P, L_inv⟩)
  dsimp only [Sum.elim]
  isplitl [Ho_u]
  · isplitl []; · iexact Hcinv
    iexact Ho_u
  · iintro %r HP
    imodintro
    rw [LeanDev.ITree.Iris.wpWithFail_ret]
    imodintro
    iexists r
    isplitl []; · ipureintro; rfl
    iexact HP

theorem wp_mutexIntoInner_cinv_scope
    (MSpecs : MagicSpecs GF SpecE)
    (hdom : ∀ (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF),
      c.domain = "mutex" → mutexScopeMagicSpecs.run c M Ψ ⊢ MSpecs.run c M Ψ)
    (M : CoPset) (τ : LLBC.Ty) (name : String)
    (mid : Nat) (γ_u : GName) (P : LLBC.DataVal → IProp GF) (L_inv : IProp GF) :
    □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u (scopeMutexBody mid P L_inv) -∗
      CancelableInvariant.own γ_u 1 -∗
      wp MSpecs M ((mutexIntoInnerExtern τ name).fSem [.adt "Mutex" (.nat mid)])
        (fun res => iprop(∃ r : LLBC.eraseDataTy (LLBC.eraseTyDataLLBC τ),
          ⌜res = .inl (LLBC.toDataValD (LLBC.eraseTyDataLLBC τ) r, [])⌝ ∗
          P (LLBC.toDataValD (LLBC.eraseTyDataLLBC τ) r))) :=
  wpWithFail_mutexIntoInner_cinv_scope MSpecs hdom M ⟨iprop(False), iprop(False)⟩
    τ name mid γ_u P L_inv

theorem wpWithFail_mutexAcquire_scope
    (MSpecs : MagicSpecs GF SpecE)
    (hdom : ∀ (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF),
      c.domain = "mutex" → mutexScopeMagicSpecs.run c M Ψ ⊢ MSpecs.run c M Ψ)
    (M : CoPset) (Φ_fail : FailPost GF)
    (mid : Nat) (γ_u : GName) (q_u : Qp)
    (P : LLBC.DataVal → IProp GF) (L_inv : IProp GF) (R : LLBC.DataVal → IProp GF)
    (ht_P : ∀ hv, BI.Timeless (P hv)) (ht_L : BI.Timeless L_inv)
    (τ_D : LLBC.DataTy) :
    □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u (scopeMutexBody mid P L_inv) -∗
      CancelableInvariant.own γ_u q_u -∗
      (∀ hv, P hv ==∗ L_inv ∗ R hv) -∗
      wpWithFail MSpecs M Φ_fail
        (SpecE.call "mutex" "acquire" [.adt "Mutex" (.nat mid)] (.data τ_D))
        (fun r => iprop(CancelableInvariant.own γ_u q_u ∗
          ∃ hv, ⌜LLBC.toDataValD τ_D r = hv⌝ ∗ R hv)) := by
  iintro #Hcinv Ho_u Hvs
  erw [wpWithFail_specE_call]
  iapply (hdom ⟨"mutex", "acquire", [.adt "Mutex" (.nat mid)], none, .data τ_D⟩ M _ rfl)
  dsimp only [mutexScopeMagicSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare]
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

theorem wp_mutexAcquire_scope
    (MSpecs : MagicSpecs GF SpecE)
    (hdom : ∀ (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF),
      c.domain = "mutex" → mutexScopeMagicSpecs.run c M Ψ ⊢ MSpecs.run c M Ψ)
    (M : CoPset)
    (mid : Nat) (γ_u : GName) (q_u : Qp)
    (P : LLBC.DataVal → IProp GF) (L_inv : IProp GF) (R : LLBC.DataVal → IProp GF)
    (ht_P : ∀ hv, BI.Timeless (P hv)) (ht_L : BI.Timeless L_inv)
    (τ_D : LLBC.DataTy) :
    □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u (scopeMutexBody mid P L_inv) -∗
      CancelableInvariant.own γ_u q_u -∗
      (∀ hv, P hv ==∗ L_inv ∗ R hv) -∗
      wp MSpecs M
        (SpecE.call "mutex" "acquire" [.adt "Mutex" (.nat mid)] (.data τ_D))
        (fun r => iprop(CancelableInvariant.own γ_u q_u ∗
          ∃ hv, ⌜LLBC.toDataValD τ_D r = hv⌝ ∗ R hv)) :=
  wpWithFail_mutexAcquire_scope MSpecs hdom M ⟨iprop(False), iprop(False)⟩
    mid γ_u q_u P L_inv R ht_P ht_L τ_D

theorem wpWithFail_mutexRelease_scope
    (MSpecs : MagicSpecs GF SpecE)
    (hdom : ∀ (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF),
      c.domain = "mutex" → mutexScopeMagicSpecs.run c M Ψ ⊢ MSpecs.run c M Ψ)
    (M : CoPset) (Φ_fail : FailPost GF)
    (mid : Nat) (γ_u : GName) (q_u : Qp)
    (P : LLBC.DataVal → IProp GF) (L_inv Q_rel S_out : IProp GF)
    (ht_P : ∀ hv, BI.Timeless (P hv)) (ht_L : BI.Timeless L_inv)
    (hv' : LLBC.DataVal) :
    □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u (scopeMutexBody mid P L_inv) -∗
      CancelableInvariant.own γ_u q_u -∗
      Q_rel -∗
      (Q_rel -∗ L_inv ==∗ P hv' ∗ S_out) -∗
      wpWithFail MSpecs M Φ_fail
        (SpecE.call "mutex" "release" [.adt "Mutex" (.nat mid), hv'] (.data .unit))
        (fun _ : Unit => iprop(CancelableInvariant.own γ_u q_u ∗ S_out)) := by
  iintro #Hcinv Ho_u HQ Hvs
  erw [wpWithFail_specE_call]
  iapply (hdom ⟨"mutex", "release", [.adt "Mutex" (.nat mid), hv'], none, .data .unit⟩ M _ rfl)
  dsimp only [mutexScopeMagicSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare]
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

theorem wp_mutexRelease_scope
    (MSpecs : MagicSpecs GF SpecE)
    (hdom : ∀ (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF),
      c.domain = "mutex" → mutexScopeMagicSpecs.run c M Ψ ⊢ MSpecs.run c M Ψ)
    (M : CoPset)
    (mid : Nat) (γ_u : GName) (q_u : Qp)
    (P : LLBC.DataVal → IProp GF) (L_inv Q_rel S_out : IProp GF)
    (ht_P : ∀ hv, BI.Timeless (P hv)) (ht_L : BI.Timeless L_inv)
    (hv' : LLBC.DataVal) :
    □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u (scopeMutexBody mid P L_inv) -∗
      CancelableInvariant.own γ_u q_u -∗
      Q_rel -∗
      (Q_rel -∗ L_inv ==∗ P hv' ∗ S_out) -∗
      wp MSpecs M
        (SpecE.call "mutex" "release" [.adt "Mutex" (.nat mid), hv'] (.data .unit))
        (fun _ : Unit => iprop(CancelableInvariant.own γ_u q_u ∗ S_out)) :=
  wpWithFail_mutexRelease_scope MSpecs hdom M ⟨iprop(False), iprop(False)⟩
    mid γ_u q_u P L_inv Q_rel S_out ht_P ht_L hv'

/-- High-level `wpWithFail` rule for `mutexWithLockExtern` over `mutexScopeMagicSpecs`,
    supporting both normal callback return (acquire → callback → backward closure → release)
    and callback unwind (`.inr _`), which `(onUnwind := .abort)` turns into `ITree.abort`
    (`|={M}=> Φ_fail.onAbort`). -/
theorem wpWithFail_mutexWithLock_scope
    (MSpecs : MagicSpecs GF SpecE)
    (hdom : ∀ (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF),
      c.domain = "mutex" → mutexScopeMagicSpecs.run c M Ψ ⊢ MSpecs.run c M Ψ)
    (M : CoPset) (Φ_fail : FailPost GF)
    (τ : LLBC.Ty) (rs_env : List LLBC.RegionVar) (τ_Env τ_R : LLBC.Ty)
    (cbName name : String) (cb_sem : LLBCSharp.FnSem SpecE)
    (mid : Nat) (hv_env : LLBC.DataVal) (γ_u : GName) (q_u : Qp)
    (P : LLBC.DataVal → IProp GF) (L_inv : IProp GF) (R : LLBC.DataVal → IProp GF)
    (Φ_out : LLBC.DataVal → List (LLBCSharp.BackClosure SpecE) → IProp GF)
    (ht_P : ∀ hv, BI.Timeless (P hv)) (ht_L : BI.Timeless L_inv) :
    let τ_D := LLBC.eraseTyDataLLBC τ;
    □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u (scopeMutexBody mid P L_inv) -∗
      CancelableInvariant.own γ_u q_u -∗
      (∀ hv, P hv ==∗ L_inv ∗ R hv) -∗
      (∀ (r_old : LLBC.eraseDataTy τ_D) (hv_acq : LLBC.DataVal),
        ⌜LLBC.toDataValD τ_D r_old = hv_acq⌝ -∗
        R hv_acq -∗
        wpWithFail MSpecs M Φ_fail
          (cb_sem [LLBC.toDataValD τ_D r_old, hv_env])
          (fun out =>
            match out with
            | .inl (hv_ret, back_0 :: backs_env) =>
              wpWithFail MSpecs M Φ_fail (back_0 []) (fun outs => iprop(
                ∃ hv_val' Q_rel,
                  ⌜outs = [hv_val']⌝ ∗
                  Q_rel ∗
                  (Q_rel -∗ L_inv ==∗ P hv_val' ∗ Φ_out hv_ret backs_env)))
            | .inl (_, []) => iprop(False)
            | .inr _ => iprop(|={M}=> Φ_fail.onAbort))) -∗
      wpWithFail MSpecs M Φ_fail
        ((mutexWithLockExtern τ rs_env τ_Env τ_R cbName name cb_sem).fSem
          [.adt "Mutex" (.nat mid), hv_env])
        (fun res => iprop(∃ hv_ret backs_env,
          ⌜res = .inl (hv_ret,
            if (LLBCSharp.toSymbolicTy τ_Env).hasNonStaticMutBorrows then
              LLBCSharp.IrisWP.unitBackITree :: backs_env
            else
              [])⌝ ∗
          CancelableInvariant.own γ_u q_u ∗
          Φ_out hv_ret backs_env)) := by
  intro τ_D
  iintro #Hcinv Ho_u Hacq Hcb
  dsimp only [mutexWithLockExtern, mutexWithLockSem, Bind.bind, Pure.pure]
  erw [LeanDev.ITree.Iris.wpWithFail_bind_eq]
  ihave Hacq_wp := wpWithFail_mutexAcquire_scope MSpecs hdom M Φ_fail
    mid γ_u q_u P L_inv R ht_P ht_L τ_D $$ Hcinv Ho_u Hacq
  iapply LeanDev.ITree.Iris.wpWithFail_wand $$ [Hcb] Hacq_wp
  iintro %r_old ⟨Ho_u, %hv_acq, %hr_eq, HR⟩
  erw [LeanDev.ITree.Iris.wpWithFail_bind_eq]
  ihave Hcb_wp := Hcb $$ %r_old %hv_acq %hr_eq HR
  iapply LeanDev.ITree.Iris.wpWithFail_wand $$ [Ho_u] Hcb_wp
  iintro %out Hout
  rcases out with ⟨hv_ret, _ | ⟨back_0, backs_env⟩⟩ | panicBacks
  · irevert Hout; dsimp only; iintro Hout
    iexfalso; iexact Hout
  · irevert Hout; dsimp only; iintro Hout
    erw [LeanDev.ITree.Iris.wpWithFail_bind_eq]
    iapply LeanDev.ITree.Iris.wpWithFail_wand $$ [Ho_u] Hout
    iintro %outs ⟨%hv_val', %Q_rel, %houts, HQ, Hvs_rel⟩
    subst houts
    dsimp only
    erw [LeanDev.ITree.Iris.wpWithFail_bind_eq]
    ihave Hrel_wp := wpWithFail_mutexRelease_scope MSpecs hdom M Φ_fail mid γ_u q_u
      P L_inv Q_rel (Φ_out hv_ret backs_env) ht_P ht_L hv_val' $$
      Hcinv Ho_u HQ Hvs_rel
    iapply LeanDev.ITree.Iris.wpWithFail_wand $$ [] Hrel_wp
    iintro %_ ⟨Ho_u, HΦ⟩
    rw [LeanDev.ITree.Iris.wpWithFail_ret]
    imodintro
    iexists hv_ret, backs_env
    isplitl []; · ipureintro; rfl
    iframe Ho_u HΦ
  · irevert Hout; dsimp only; iintro Hout
    rw [LeanDev.ITree.Iris.wpWithFail_abort]
    iexact Hout

/-- Specialized `wp` rule for `mutexWithLockExtern` with a borrow-free `τ_Env`
    (`τ_Env.hasBorrows = Bool.false`) and non-panicking callback `cb_sem`. -/
theorem wp_mutexWithLock_scope
    (MSpecs : MagicSpecs GF SpecE)
    (hdom : ∀ (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF),
      c.domain = "mutex" → mutexScopeMagicSpecs.run c M Ψ ⊢ MSpecs.run c M Ψ)
    (M : CoPset)
    (τ : LLBC.Ty) (rs_env : List LLBC.RegionVar) (τ_Env τ_R : LLBC.Ty)
    (henv_nb : τ_Env.hasBorrows = Bool.false)
    (cbName name : String) (cb_sem : LLBCSharp.FnSem SpecE)
    (mid : Nat) (hv_env : LLBC.DataVal) (γ_u : GName) (q_u : Qp)
    (P : LLBC.DataVal → IProp GF) (L_inv : IProp GF) (R : LLBC.DataVal → IProp GF)
    (Φ_out : LLBC.DataVal → IProp GF)
    (ht_P : ∀ hv, BI.Timeless (P hv)) (ht_L : BI.Timeless L_inv) :
    let τ_D := LLBC.eraseTyDataLLBC τ;
    □ CancelableInvariant.cinv (userScopeN .@ mid) γ_u (scopeMutexBody mid P L_inv) -∗
      CancelableInvariant.own γ_u q_u -∗
      (∀ hv, P hv ==∗ L_inv ∗ R hv) -∗
      (∀ (r_old : LLBC.eraseDataTy τ_D) (hv_acq : LLBC.DataVal),
        ⌜LLBC.toDataValD τ_D r_old = hv_acq⌝ -∗
        R hv_acq -∗
        wp MSpecs M
          (cb_sem [LLBC.toDataValD τ_D r_old, hv_env])
          (fun out => iprop(∃ hv_ret back_0,
            ⌜out = .inl (hv_ret, [back_0])⌝ ∗
            wp MSpecs M (back_0 []) (fun outs => iprop(
              ∃ hv_val' Q_rel,
                ⌜outs = [hv_val']⌝ ∗
                Q_rel ∗
                (Q_rel -∗ L_inv ==∗ P hv_val' ∗ Φ_out hv_ret)))))) -∗
      wp MSpecs M
        ((mutexWithLockExtern τ rs_env τ_Env τ_R cbName name cb_sem).fSem
          [.adt "Mutex" (.nat mid), hv_env])
        (fun res => iprop(∃ hv_ret,
          ⌜res = .inl (hv_ret, [])⌝ ∗
          CancelableInvariant.own γ_u q_u ∗
          Φ_out hv_ret)) := by
  intro τ_D
  iintro #Hcinv Ho_u Hacq Hcb
  have henv_mut : (LLBCSharp.toSymbolicTy τ_Env).hasNonStaticMutBorrows = Bool.false :=
    hasNonStaticMutBorrows_false_of_hasMutBorrows_false
      (hasMutBorrows_false_of_hasBorrows_false ((hasBorrows_toSymbolicTy τ_Env).trans henv_nb))
  ihave Hrun := wpWithFail_mutexWithLock_scope MSpecs hdom M ⟨iprop(False), iprop(False)⟩
    τ rs_env τ_Env τ_R cbName name cb_sem mid hv_env γ_u q_u
    P L_inv R (fun hv_ret _ => Φ_out hv_ret) ht_P ht_L $$
    Hcinv Ho_u Hacq [Hcb]
  · iintro %r_old %hv_acq %hr_eq HR
    ihave Hcb_r := Hcb $$ %r_old %hv_acq %hr_eq HR
    irevert Hcb_r
    dsimp only [LeanDev.ITree.Iris.wp, LeanDev.ITree.Iris.wpWithFail]
    iintro Hcb_r
    iapply LeanDev.ITree.Iris.wpWithAbort_wand $$ [] Hcb_r
    iintro %out ⟨%hv_ret, %back_0, %hout, Hback⟩
    subst hout
    irevert Hback
    dsimp only [LeanDev.ITree.Iris.wp, LeanDev.ITree.Iris.wpWithFail]
    iintro Hback
    iexact Hback
  irevert Hrun
  dsimp only [LeanDev.ITree.Iris.wp, LeanDev.ITree.Iris.wpWithFail]
  iintro Hrun
  iapply LeanDev.ITree.Iris.wpWithAbort_wand $$ [] Hrun
  iintro %res ⟨%hv_ret, %backs_env, %hres, Ho_u, HΦ⟩
  simp only [henv_mut, Bool.false_eq_true, ↓reduceIte] at hres
  iexists hv_ret
  isplitl []; · ipureintro; exact hres
  iframe Ho_u HΦ

end ClientWPHelpers

section TwoStateClientWPHelpers

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [AtomicMutexGpreS GF]

theorem wpWithFail_mutexNew
    (MSpecs : MagicSpecs GF SpecE)
    (hdom : ∀ (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF),
      c.domain = "mutex" → mutexMagicSpecs.run c M Ψ ⊢ MSpecs.run c M Ψ)
    (M : CoPset) (Φ_fail : FailPost GF) (τ : LLBC.Ty) (name : String) (hv : LLBC.DataVal) :
    ⊢@{IProp GF}
      wpWithFail MSpecs M Φ_fail ((mutexNewExtern τ name).fSem [hv])
        (fun res => iprop(∃ mid : Nat,
          ⌜res = .inl (.adt "Mutex" (.nat mid), [])⌝ ∗ mutexModel mid hv)) := by
  dsimp only [mutexNewExtern, mutexNewSem]
  erw [LeanDev.ITree.Iris.wpWithFail_bind_eq, wpWithFail_specE_call]
  iapply (hdom ⟨"mutex", "new", [hv], none, .data (.adt "Mutex" .nat)⟩ M _ rfl)
  dsimp only [mutexMagicSpecs, mutexLifeSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare]
  simp only [true_or, ↓reduceIte]
  erw [show mutexLifeHoare ⟨"mutex", "new", [hv], none, .data (.adt "Mutex" .nat)⟩ =
      { Idx := Unit, Pre := fun _ => iprop(True), Post := fun _ (mid : Nat) => mutexModel mid hv }
    from rfl]
  dsimp only
  imodintro
  iexists ()
  isplitl []; · itrivial
  iintro %mid Hmod
  imodintro
  rw [LeanDev.ITree.Iris.wpWithFail_ret]
  imodintro
  iexists mid
  isplitl []; · ipureintro; rfl
  iexact Hmod

theorem wp_mutexNew
    (MSpecs : MagicSpecs GF SpecE)
    (hdom : ∀ (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF),
      c.domain = "mutex" → mutexMagicSpecs.run c M Ψ ⊢ MSpecs.run c M Ψ)
    (M : CoPset) (τ : LLBC.Ty) (name : String) (hv : LLBC.DataVal) :
    ⊢@{IProp GF}
      wp MSpecs M ((mutexNewExtern τ name).fSem [hv])
        (fun res => iprop(∃ mid : Nat,
          ⌜res = .inl (.adt "Mutex" (.nat mid), [])⌝ ∗ mutexModel mid hv)) :=
  wpWithFail_mutexNew MSpecs hdom M ⟨iprop(False), iprop(False)⟩ τ name hv

theorem wpWithFail_mutexIntoInner
    (MSpecs : MagicSpecs GF SpecE)
    (hdom : ∀ (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF),
      c.domain = "mutex" → mutexMagicSpecs.run c M Ψ ⊢ MSpecs.run c M Ψ)
    (M : CoPset) (Φ_fail : FailPost GF) (τ : LLBC.Ty) (name : String)
    (mid : Nat) (hv : LLBC.DataVal) :
    mutexModel mid hv -∗
      wpWithFail MSpecs M Φ_fail ((mutexIntoInnerExtern τ name).fSem [.adt "Mutex" (.nat mid)])
        (fun res => iprop(⌜res = .inl (hv, [])⌝)) := by
  iintro Hmod
  let τ_D := LLBC.eraseTyDataLLBC τ
  dsimp only [mutexIntoInnerExtern, mutexIntoInnerSem]
  erw [LeanDev.ITree.Iris.wpWithFail_bind_eq, wpWithFail_specE_call]
  iapply (hdom ⟨"mutex", "into_inner", [.adt "Mutex" (.nat mid)], none, .data τ_D⟩ M _ rfl)
  dsimp only [mutexMagicSpecs, mutexLifeSpecs, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare]
  simp only [_root_.or_true, ↓reduceIte]
  erw [show mutexLifeHoare ⟨"mutex", "into_inner", [.adt "Mutex" (.nat mid)], none, .data τ_D⟩ =
      { Idx := LLBC.DataVal
        Pre := fun hv => mutexModel mid hv
        Post := fun hv r => iprop(⌜LLBC.toDataValD τ_D r = hv⌝) } from rfl]
  dsimp only
  imodintro
  iexists hv
  isplitl [Hmod]; · iexact Hmod
  iintro %r %hr
  imodintro
  rw [LeanDev.ITree.Iris.wpWithFail_ret]
  imodintro
  ipureintro
  exact congrArg (fun x => Sum.inl (x, [])) hr

theorem wp_mutexIntoInner
    (MSpecs : MagicSpecs GF SpecE)
    (hdom : ∀ (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF),
      c.domain = "mutex" → mutexMagicSpecs.run c M Ψ ⊢ MSpecs.run c M Ψ)
    (M : CoPset) (τ : LLBC.Ty) (name : String) (mid : Nat) (hv : LLBC.DataVal) :
    mutexModel mid hv -∗
      wp MSpecs M ((mutexIntoInnerExtern τ name).fSem [.adt "Mutex" (.nat mid)])
        (fun res => iprop(⌜res = .inl (hv, [])⌝)) :=
  wpWithFail_mutexIntoInner MSpecs hdom M ⟨iprop(False), iprop(False)⟩ τ name mid hv

theorem wpWithFail_mutexAcquire
    (MSpecs : MagicSpecs GF SpecE)
    (hdom : ∀ (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF),
      c.domain = "mutex" → mutexMagicSpecs.run c M Ψ ⊢ MSpecs.run c M Ψ)
    (M : CoPset) (Φ_fail : FailPost GF)
    (mid : Nat) (hv : LLBC.DataVal) (τ_D : LLBC.DataTy) :
    mutexModel mid hv -∗
      wpWithFail MSpecs M Φ_fail
        (SpecE.call "mutex" "acquire" [.adt "Mutex" (.nat mid)] (.data τ_D))
        (fun r => iprop(⌜LLBC.toDataValD τ_D r = hv⌝ ∗ mutexLocked mid)) := by
  iintro Hmod
  erw [wpWithFail_specE_call]
  iapply (hdom ⟨"mutex", "acquire", [.adt "Mutex" (.nat mid)], none, .data τ_D⟩ M _ rfl)
  dsimp only [mutexMagicSpecs, mutexOpSpecs, MagicSpecs.ofAtomic]
  have hne : ¬ (("acquire" : String) = "new" ∨ "acquire" = "into_inner") := by decide
  simp only [hne, ↓reduceIte]
  erw [show mutexAtomicSpec ⟨"mutex", "acquire", [.adt "Mutex" (.nat mid)], none, .data τ_D⟩ =
      { Idx := LLBC.DataVal
        Pre := fun hv => mutexModel mid hv
        Post := fun hv r => iprop(⌜LLBC.toDataValD τ_D r = hv⌝ ∗ mutexLocked mid) } from rfl]
  dsimp only
  imodintro
  imod _root_.Iris.fupd_mask_subseteq LawfulSet.empty_subset with Hclose
  imodintro
  iexists hv
  isplitl [Hmod]; · iexact Hmod
  iintro %r Hpost
  imod Hclose
  imodintro
  imodintro
  iexact Hpost

theorem wp_mutexAcquire
    (MSpecs : MagicSpecs GF SpecE)
    (hdom : ∀ (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF),
      c.domain = "mutex" → mutexMagicSpecs.run c M Ψ ⊢ MSpecs.run c M Ψ)
    (M : CoPset) (mid : Nat) (hv : LLBC.DataVal) (τ_D : LLBC.DataTy) :
    mutexModel mid hv -∗
      wp MSpecs M
        (SpecE.call "mutex" "acquire" [.adt "Mutex" (.nat mid)] (.data τ_D))
        (fun r => iprop(⌜LLBC.toDataValD τ_D r = hv⌝ ∗ mutexLocked mid)) :=
  wpWithFail_mutexAcquire MSpecs hdom M ⟨iprop(False), iprop(False)⟩ mid hv τ_D

theorem wpWithFail_mutexRelease
    (MSpecs : MagicSpecs GF SpecE)
    (hdom : ∀ (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF),
      c.domain = "mutex" → mutexMagicSpecs.run c M Ψ ⊢ MSpecs.run c M Ψ)
    (M : CoPset) (Φ_fail : FailPost GF)
    (mid : Nat) (hv' : LLBC.DataVal) :
    mutexLocked mid -∗
      wpWithFail MSpecs M Φ_fail
        (SpecE.call "mutex" "release" [.adt "Mutex" (.nat mid), hv'] (.data .unit))
        (fun _ : Unit => mutexModel mid hv') := by
  iintro Hlk
  erw [wpWithFail_specE_call]
  iapply (hdom ⟨"mutex", "release", [.adt "Mutex" (.nat mid), hv'], none, .data .unit⟩ M _ rfl)
  dsimp only [mutexMagicSpecs, mutexOpSpecs, MagicSpecs.ofAtomic]
  have hne : ¬ (("release" : String) = "new" ∨ "release" = "into_inner") := by decide
  simp only [hne, ↓reduceIte]
  erw [show mutexAtomicSpec ⟨"mutex", "release", [.adt "Mutex" (.nat mid), hv'], none, .data .unit⟩ =
      AtomicMagicSpec.mkSimple (mutexLocked mid) (fun _ => mutexModel mid hv') from rfl]
  dsimp only [AtomicMagicSpec.mkSimple]
  imodintro
  imod _root_.Iris.fupd_mask_subseteq LawfulSet.empty_subset with Hclose
  imodintro
  iexists ()
  isplitl [Hlk]; · iexact Hlk
  iintro %_ Hpost
  imod Hclose
  imodintro
  imodintro
  iexact Hpost

theorem wp_mutexRelease
    (MSpecs : MagicSpecs GF SpecE)
    (hdom : ∀ (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF),
      c.domain = "mutex" → mutexMagicSpecs.run c M Ψ ⊢ MSpecs.run c M Ψ)
    (M : CoPset) (mid : Nat) (hv' : LLBC.DataVal) :
    mutexLocked mid -∗
      wp MSpecs M
        (SpecE.call "mutex" "release" [.adt "Mutex" (.nat mid), hv'] (.data .unit))
        (fun _ : Unit => mutexModel mid hv') :=
  wpWithFail_mutexRelease MSpecs hdom M ⟨iprop(False), iprop(False)⟩ mid hv'

/-- High-level `wpWithFail` rule for 2-state `mutexWithLockExtern` over `mutexMagicSpecs`,
    supporting both normal callback return and callback unwind (`.inr _`), which
    `(onUnwind := .abort)` turns into `ITree.abort` (`|={M}=> Φ_fail.onAbort`). -/
theorem wpWithFail_mutexWithLock
    (MSpecs : MagicSpecs GF SpecE)
    (hdom : ∀ (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF),
      c.domain = "mutex" → mutexMagicSpecs.run c M Ψ ⊢ MSpecs.run c M Ψ)
    (M : CoPset) (Φ_fail : FailPost GF)
    (τ : LLBC.Ty) (rs_env : List LLBC.RegionVar) (τ_Env τ_R : LLBC.Ty)
    (cbName name : String) (cb_sem : LLBCSharp.FnSem SpecE)
    (mid : Nat) (hv_cur hv_env : LLBC.DataVal)
    (Φ_out : LLBC.DataVal → LLBC.DataVal → List (LLBCSharp.BackClosure SpecE) → IProp GF) :
    let τ_D := LLBC.eraseTyDataLLBC τ;
    mutexModel mid hv_cur -∗
      (∀ (r_old : LLBC.eraseDataTy τ_D),
        ⌜LLBC.toDataValD τ_D r_old = hv_cur⌝ -∗
        wpWithFail MSpecs M Φ_fail
          (cb_sem [LLBC.toDataValD τ_D r_old, hv_env])
          (fun out =>
            match out with
            | .inl (hv_ret, back_0 :: backs_env) =>
              wpWithFail MSpecs M Φ_fail (back_0 []) (fun outs => iprop(
                ∃ hv_val', ⌜outs = [hv_val']⌝ ∗ Φ_out hv_ret hv_val' backs_env))
            | .inl (_, []) => iprop(False)
            | .inr _ => iprop(|={M}=> Φ_fail.onAbort))) -∗
      wpWithFail MSpecs M Φ_fail
        ((mutexWithLockExtern τ rs_env τ_Env τ_R cbName name cb_sem).fSem
          [.adt "Mutex" (.nat mid), hv_env])
        (fun res => iprop(∃ hv_ret hv_val' backs_env,
          ⌜res = .inl (hv_ret,
            if (LLBCSharp.toSymbolicTy τ_Env).hasNonStaticMutBorrows then
              LLBCSharp.IrisWP.unitBackITree :: backs_env
            else
              [])⌝ ∗
          mutexModel mid hv_val' ∗
          Φ_out hv_ret hv_val' backs_env)) := by
  intro τ_D
  iintro Hmod Hcb
  dsimp only [mutexWithLockExtern, mutexWithLockSem, Bind.bind, Pure.pure]
  erw [LeanDev.ITree.Iris.wpWithFail_bind_eq]
  ihave Hacq := wpWithFail_mutexAcquire MSpecs hdom M Φ_fail mid hv_cur τ_D $$ Hmod
  iapply LeanDev.ITree.Iris.wpWithFail_wand $$ [Hcb] Hacq
  iintro %r_old ⟨%hr_eq, Hlk⟩
  erw [LeanDev.ITree.Iris.wpWithFail_bind_eq]
  ihave Hcb_wp := Hcb $$ %r_old %hr_eq
  iapply LeanDev.ITree.Iris.wpWithFail_wand $$ [Hlk] Hcb_wp
  iintro %out Hout
  rcases out with ⟨hv_ret, _ | ⟨back_0, backs_env⟩⟩ | panicBacks
  · irevert Hout; dsimp only; iintro Hout
    iexfalso; iexact Hout
  · irevert Hout; dsimp only; iintro Hout
    erw [LeanDev.ITree.Iris.wpWithFail_bind_eq]
    iapply LeanDev.ITree.Iris.wpWithFail_wand $$ [Hlk] Hout
    iintro %outs ⟨%hv_val', %houts, HΦ⟩
    subst houts
    dsimp only
    erw [LeanDev.ITree.Iris.wpWithFail_bind_eq]
    ihave Hrel := wpWithFail_mutexRelease MSpecs hdom M Φ_fail mid hv_val' $$ Hlk
    iapply LeanDev.ITree.Iris.wpWithFail_wand $$ [HΦ] Hrel
    iintro %_ Hmod'
    rw [LeanDev.ITree.Iris.wpWithFail_ret]
    imodintro
    iexists hv_ret, hv_val', backs_env
    isplitl []; · ipureintro; rfl
    iframe Hmod' HΦ
  · irevert Hout; dsimp only; iintro Hout
    rw [LeanDev.ITree.Iris.wpWithFail_abort]
    iexact Hout

theorem wp_mutexWithLock
    (MSpecs : MagicSpecs GF SpecE)
    (hdom : ∀ (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF),
      c.domain = "mutex" → mutexMagicSpecs.run c M Ψ ⊢ MSpecs.run c M Ψ)
    (M : CoPset)
    (τ : LLBC.Ty) (rs_env : List LLBC.RegionVar) (τ_Env τ_R : LLBC.Ty)
    (henv_nb : τ_Env.hasBorrows = Bool.false)
    (cbName name : String) (cb_sem : LLBCSharp.FnSem SpecE)
    (mid : Nat) (hv_cur hv_env : LLBC.DataVal)
    (Φ_out : LLBC.DataVal → LLBC.DataVal → IProp GF) :
    let τ_D := LLBC.eraseTyDataLLBC τ;
    mutexModel mid hv_cur -∗
      (∀ (r_old : LLBC.eraseDataTy τ_D),
        ⌜LLBC.toDataValD τ_D r_old = hv_cur⌝ -∗
        wp MSpecs M
          (cb_sem [LLBC.toDataValD τ_D r_old, hv_env])
          (fun out => iprop(∃ hv_ret back_0,
            ⌜out = .inl (hv_ret, [back_0])⌝ ∗
            wp MSpecs M (back_0 []) (fun outs => iprop(
              ∃ hv_val', ⌜outs = [hv_val']⌝ ∗ Φ_out hv_ret hv_val'))))) -∗
      wp MSpecs M
        ((mutexWithLockExtern τ rs_env τ_Env τ_R cbName name cb_sem).fSem
          [.adt "Mutex" (.nat mid), hv_env])
        (fun res => iprop(∃ hv_ret hv_val',
          ⌜res = .inl (hv_ret, [])⌝ ∗
          mutexModel mid hv_val' ∗
          Φ_out hv_ret hv_val')) := by
  intro τ_D
  iintro Hmod Hcb
  have henv_mut : (LLBCSharp.toSymbolicTy τ_Env).hasNonStaticMutBorrows = Bool.false :=
    hasNonStaticMutBorrows_false_of_hasMutBorrows_false
      (hasMutBorrows_false_of_hasBorrows_false ((hasBorrows_toSymbolicTy τ_Env).trans henv_nb))
  ihave Hrun := wpWithFail_mutexWithLock MSpecs hdom M ⟨iprop(False), iprop(False)⟩
    τ rs_env τ_Env τ_R cbName name cb_sem mid hv_cur hv_env
    (fun hv_ret hv_val' _ => Φ_out hv_ret hv_val') $$ Hmod [Hcb]
  · iintro %r_old %hr_eq
    ihave Hcb_r := Hcb $$ %r_old %hr_eq
    irevert Hcb_r
    dsimp only [LeanDev.ITree.Iris.wp, LeanDev.ITree.Iris.wpWithFail]
    iintro Hcb_r
    iapply LeanDev.ITree.Iris.wpWithAbort_wand $$ [] Hcb_r
    iintro %out ⟨%hv_ret, %back_0, %hout, Hback⟩
    subst hout
    irevert Hback
    dsimp only [LeanDev.ITree.Iris.wp, LeanDev.ITree.Iris.wpWithFail]
    iintro Hback
    iexact Hback
  irevert Hrun
  dsimp only [LeanDev.ITree.Iris.wp, LeanDev.ITree.Iris.wpWithFail]
  iintro Hrun
  iapply LeanDev.ITree.Iris.wpWithAbort_wand $$ [] Hrun
  iintro %res ⟨%hv_ret, %hv_val', %backs_env, %hres, Hmod', HΦ⟩
  simp only [henv_mut, Bool.false_eq_true, ↓reduceIte] at hres
  iexists hv_ret, hv_val'
  isplitl []; · ipureintro; exact hres
  iframe Hmod' HΦ

end TwoStateClientWPHelpers

end LeanDev.LLBC.MutexLib
