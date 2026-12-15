/-
  Thread-Local Weakest Precondition (`LTWP γt` and `LWP γt`) Proof Rules and Adequacy
  for `LLBC.Iris` (`LeanDev/LLBC/Iris/WeakestPre.lean`).

  Proves compositional `LTWP` / `LWP` (and `LLBCThread`-free `TWP` / `WP`) rules for `LLBC`
  places, operands, rvalues, and statements compiled to `PL.Iris.Expr`, and establishes
  end-to-end adequacy (`llbc_adequacy`, `llbc_adequacy_steps`, `llbc_twp_adequacy`).

  Architecture:
  - `LLBCThread γt` is owned linearly (NOT inside an `inv`). Step rules check out cells from
    `LLBCThread γt` via `ownValCellsOpt_lookup_acc` / `llbcThread_checkout_place` /
    `llbcThread_unpack_*`, frame the closing wand across 2-step non-atomic `PL` loads/stores,
    and pack `LLBCThread γt` back in the postcondition — zero `inv llbcN` openings and zero
    `Language.Atomic` requirements on `load`/`store`.
  - Function call boundaries unpack/pack detached `ownVal γt v vs` via `llbcThread_unpack_anon`
    and `llbcThread_pack_anon`, and `LAllFnSpecs` / `lwp_prog_specs_quant` quantify cleanly over
    `γt : ThreadId` and `E : CoPset` with `↑syncN ⊆ E`.
-/
import LeanDev.LLBC.Iris.Reorg
import LeanDev.PL.Iris.WeakestPre

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode _root_.Iris.ProgramLogic
open _root_.Iris.ProgramLogic.Language.Notation
open _root_.Iris.ProgramLogic.EctxLanguage.Notation

namespace LeanDev.LLBC.Iris

/-! ## Section 1: `Language.Atomic` (Output & `callWrap`), `LTWP`, `LWP`, and Structural Rules -/

section AtomicInstances

open PL.Iris

theorem subredexes_are_values_output (v : RtVal) :
    EctxLanguage.SubredexesAreValues (Expr.output (.val v)) := by
  refine EctxItemLanguage.subredexes_are_values fun Ki e' heq => ?_
  cases Ki <;> simp [EctxItemLanguage.fillItem, EctxItem.fillItem] at heq
  subst heq; rfl

theorem baseAtomic_output (v : RtVal) :
    EctxLanguage.BaseAtomic .StronglyAtomic (Expr.output (.val v)) := by
  intro σ obs e' σ' eₜ hstep
  cases hstep <;> rfl

instance instAtomicOutput (a : Language.Atomicity) (v : RtVal) :
    Language.Atomic a (Expr.output (.val v)) :=
  Language.stronglyAtomic_atomic
    (EctxLanguage.Atomic.ofBaseAtomic .StronglyAtomic (baseAtomic_output v)
      (subredexes_are_values_output v))

theorem subredexes_are_values_callWrap (lbs : List PL.BlockId) (rb : PL.BlockId) (rsz : Nat) (v : RtVal) :
    EctxLanguage.SubredexesAreValues (Expr.callWrap lbs rb rsz (.val v)) := by
  refine EctxItemLanguage.subredexes_are_values fun Ki e' heq => ?_
  cases Ki <;> simp [EctxItemLanguage.fillItem, EctxItem.fillItem] at heq
  rcases heq with ⟨_, _, _, rfl⟩; rfl

theorem baseAtomic_callWrap (lbs : List PL.BlockId) (rb : PL.BlockId) (rsz : Nat) (v : RtVal) :
    EctxLanguage.BaseAtomic .StronglyAtomic (Expr.callWrap lbs rb rsz (.val v)) := by
  intro σ obs e' σ' eₜ hstep
  cases hstep <;> rfl

instance instAtomicCallWrap (a : Language.Atomicity) (lbs : List PL.BlockId) (rb : PL.BlockId) (rsz : Nat) (v : RtVal) :
    Language.Atomic a (Expr.callWrap lbs rb rsz (.val v)) :=
  Language.stronglyAtomic_atomic
    (EctxLanguage.Atomic.ofBaseAtomic .StronglyAtomic (baseAtomic_callWrap lbs rb rsz v)
      (subredexes_are_values_callWrap lbs rb rsz v))

end AtomicInstances

section LWPDefs

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBCGS hlc GF]

local instance instInvGS_wp : InvGS_gen hlc GF := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)

/-- Thread-local Total Weakest Precondition `LTWP γt e s E Φ`:
    threads `LLBCThread γt` linearly across `WP e @ s; E [{ ... }]`. -/
def LTWP (γt : ThreadId) (e : PL.Iris.Expr) (s : Stuckness) (E : CoPset)
    (Φ : PL.Iris.RtVal → IProp GF) : IProp GF :=
  iprop(LLBCThread γt -∗ WP e @ s; E [{ v, LLBCThread γt ∗ Φ v }])

/-- Thread-local Partial Weakest Precondition `LWP γt e s E Φ`:
    threads `LLBCThread γt` linearly across `WP e @ s; E {{ ... }}`. -/
def LWP (γt : ThreadId) (e : PL.Iris.Expr) (s : Stuckness) (E : CoPset)
    (Φ : PL.Iris.RtVal → IProp GF) : IProp GF :=
  iprop(LLBCThread γt -∗ WP e @ s; E {{ v, LLBCThread γt ∗ Φ v }})

instance ltwp_ne {γt : ThreadId} {e : PL.Iris.Expr} {s : Stuckness} {E : CoPset} :
    OFE.NonExpansive (LTWP (GF := GF) γt e s E) where
  ne {n Φ₁ Φ₂} HΦ := by
    unfold LTWP
    refine wand_ne.ne .rfl <| twp.ne.ne fun v => sep_ne.ne .rfl (HΦ v)

instance lwp_ne {γt : ThreadId} {e : PL.Iris.Expr} {s : Stuckness} {E : CoPset} :
    OFE.NonExpansive (LWP (GF := GF) γt e s E) where
  ne {n Φ₁ Φ₂} HΦ := by
    unfold LWP
    refine wand_ne.ne .rfl <| wp_ne.ne fun v => sep_ne.ne .rfl (HΦ v)

/-! ### `LTWP` Structural Rules -/

theorem ltwp_value' {γt : ThreadId} {v : PL.Iris.RtVal} {s : Stuckness} {E : CoPset}
    {Φ : PL.Iris.RtVal → IProp GF} :
    Φ v ⊢ LTWP γt (.val v) s E Φ := by
  unfold LTWP
  iintro HΦ Hth
  rw [← show (ToVal.ofVal v : PL.Iris.Expr) = .val v from rfl]
  iapply twp.value'
  iframe Hth HΦ

theorem ltwp_value {γt : ThreadId} {e : PL.Iris.Expr} {v : PL.Iris.RtVal} {s : Stuckness}
    {E : CoPset} {Φ : PL.Iris.RtVal → IProp GF} (h : e = .val v) :
    Φ v ⊢ LTWP γt e s E Φ :=
  h ▸ ltwp_value'

theorem fupd_ltwp {γt : ThreadId} {e : PL.Iris.Expr} {s : Stuckness} {E : CoPset}
    {Φ : PL.Iris.RtVal → IProp GF} :
    (|={E}=> LTWP γt e s E Φ) ⊢ LTWP γt e s E Φ := by
  unfold LTWP
  iintro H Hth
  iapply twp.fupd_twp
  imod H
  iapply H $$ Hth

theorem ltwp_value_fupd {γt : ThreadId} {e : PL.Iris.Expr} {v : PL.Iris.RtVal} {s : Stuckness}
    {E : CoPset} {Φ : PL.Iris.RtVal → IProp GF} (h : e = .val v) :
    (|={E}=> Φ v) ⊢ LTWP γt e s E Φ := by
  subst h
  iintro HΦ
  iapply fupd_ltwp
  imod HΦ
  imodintro
  iapply ltwp_value' $$ HΦ

theorem ltwp_fupd {γt : ThreadId} {e : PL.Iris.Expr} {s : Stuckness} {E : CoPset}
    {Φ : PL.Iris.RtVal → IProp GF} :
    LTWP γt e s E (fun v => iprop(|={E}=> Φ v)) ⊢ LTWP γt e s E Φ := by
  unfold LTWP
  iintro H Hth
  iapply twp.twp_fupd
  iapply twp.wand $$ (H $$ Hth)
  iintro %v ⟨Hth, >HΦ⟩
  imodintro
  iframe Hth HΦ

theorem ltwp_fupd_intro {γt : ThreadId} {e : PL.Iris.Expr} {s : Stuckness} {E : CoPset}
    {Φ : PL.Iris.RtVal → IProp GF} :
    LTWP γt e s E Φ ⊢ LTWP γt e s E (fun v => iprop(|={E}=> Φ v)) := by
  unfold LTWP
  iintro H Hth
  iapply twp.wand $$ (H $$ Hth)
  iintro %v ⟨Hth, HΦ⟩
  iframe Hth
  imodintro
  iexact HΦ

theorem ltwp_strong_mono {γt : ThreadId} {s₁ s₂ : Stuckness} {E₁ E₂ : CoPset}
    {e : PL.Iris.Expr} {Φ Ψ : PL.Iris.RtVal → IProp GF}
    (hs : s₁ ≤ s₂) (hE : E₁ ⊆ E₂) :
    LTWP γt e s₁ E₁ Φ -∗ (∀ v, Φ v ={E₂}=∗ Ψ v) -∗ LTWP γt e s₂ E₂ Ψ := by
  unfold LTWP
  iintro H HΦ Hth
  iapply (twp.strong_mono hs hE) $$ (H $$ Hth)
  iintro %v ⟨Hth, Hv⟩
  imod HΦ $$ Hv with HΨ
  imodintro
  iframe Hth HΨ

theorem ltwp_mono {γt : ThreadId} {s : Stuckness} {E : CoPset}
    {e : PL.Iris.Expr} {Φ Ψ : PL.Iris.RtVal → IProp GF}
    (H : ∀ v, Φ v ⊢ Ψ v) :
    LTWP γt e s E Φ ⊢ LTWP γt e s E Ψ := by
  iintro Hwp
  iapply (ltwp_strong_mono (Std.IsPreorder.le_refl s) LawfulSet.subset_refl) $$ Hwp
  iintro %v Hv
  imodintro
  iapply H $$ Hv

theorem ltwp_wand {γt : ThreadId} {s : Stuckness} {E : CoPset}
    {e : PL.Iris.Expr} {Φ Ψ : PL.Iris.RtVal → IProp GF} :
    LTWP γt e s E Φ ⊢ (∀ v, Φ v -∗ Ψ v) -∗ LTWP γt e s E Ψ := by
  iintro Hwp Hwand
  iapply (ltwp_strong_mono (Std.IsPreorder.le_refl s) LawfulSet.subset_refl) $$ Hwp
  iintro %v Hv
  imodintro
  iapply Hwand $$ Hv

theorem ltwp_wand_l {γt : ThreadId} {s : Stuckness} {E : CoPset}
    {e : PL.Iris.Expr} {Φ Ψ : PL.Iris.RtVal → IProp GF} :
    (∀ v, Φ v -∗ Ψ v) ∗ LTWP γt e s E Φ ⊢ LTWP γt e s E Ψ := by
  iintro ⟨Hwand, Hwp⟩
  iapply ltwp_wand $$ Hwp Hwand

theorem ltwp_wand_r {γt : ThreadId} {s : Stuckness} {E : CoPset}
    {e : PL.Iris.Expr} {Φ Ψ : PL.Iris.RtVal → IProp GF} :
    LTWP γt e s E Φ ∗ (∀ v, Φ v -∗ Ψ v) ⊢ LTWP γt e s E Ψ := by
  iintro ⟨Hwp, Hwand⟩
  iapply ltwp_wand $$ Hwp Hwand

theorem ltwp_mask_mono {γt : ThreadId} {s : Stuckness} {E₁ E₂ : CoPset}
    {e : PL.Iris.Expr} {Φ : PL.Iris.RtVal → IProp GF} (hE : E₁ ⊆ E₂) :
    LTWP γt e s E₁ Φ ⊢ LTWP γt e s E₂ Φ := by
  iintro Hwp
  iapply (ltwp_strong_mono (Std.IsPreorder.le_refl s) hE) $$ Hwp
  iintro %v Hv
  imodintro
  iexact Hv

theorem ltwp_stuck_mono {γt : ThreadId} {s₁ s₂ : Stuckness} {E : CoPset}
    {e : PL.Iris.Expr} {Φ : PL.Iris.RtVal → IProp GF} (hs : s₁ ≤ s₂) :
    LTWP γt e s₁ E Φ ⊢ LTWP γt e s₂ E Φ := by
  iintro Hwp
  iapply (ltwp_strong_mono hs LawfulSet.subset_refl) $$ Hwp
  iintro %v Hv
  imodintro
  iexact Hv

theorem ltwp_bind (K : PL.Iris.Expr → PL.Iris.Expr) [ctx : Language.Context K]
    {γt : ThreadId} {s : Stuckness} {E : CoPset} {e : PL.Iris.Expr}
    {Φ : PL.Iris.RtVal → IProp GF} :
    LTWP γt e s E (fun v => LTWP γt (K (.val v)) s E Φ) ⊢ LTWP γt (K e) s E Φ := by
  unfold LTWP
  iintro H Hth
  iapply (twp.bind K)
  iapply twp.wand $$ (H $$ Hth)
  iintro %v ⟨Hth, Hk⟩
  rw [show (ToVal.ofVal v : PL.Iris.Expr) = .val v from rfl]
  iapply Hk $$ Hth

theorem ltwp_bind_fillItem (Ki : PL.Iris.EctxItem)
    {γt : ThreadId} {s : Stuckness} {E : CoPset} {e : PL.Iris.Expr}
    {Φ : PL.Iris.RtVal → IProp GF} :
    LTWP γt e s E (fun v => LTWP γt (Ki.fillItem (.val v)) s E Φ) ⊢
      LTWP γt (Ki.fillItem e) s E Φ :=
  ltwp_bind (PL.Iris.EctxItem.fillItem Ki)

theorem ltwp_frame_l {γt : ThreadId} {s : Stuckness} {E : CoPset} {e : PL.Iris.Expr}
    {Φ : PL.Iris.RtVal → IProp GF} {R : IProp GF} :
    R ∗ LTWP γt e s E Φ ⊢ LTWP γt e s E (fun v => iprop(R ∗ Φ v)) := by
  iintro ⟨HR, Hwp⟩
  iapply ltwp_wand $$ Hwp
  iintro %v HΦ
  iframe HR HΦ

theorem ltwp_frame_r {γt : ThreadId} {s : Stuckness} {E : CoPset} {e : PL.Iris.Expr}
    {Φ : PL.Iris.RtVal → IProp GF} {R : IProp GF} :
    LTWP γt e s E Φ ∗ R ⊢ LTWP γt e s E (fun v => iprop(Φ v ∗ R)) := by
  iintro ⟨Hwp, HR⟩
  iapply ltwp_wand $$ Hwp
  iintro %v HΦ
  iframe HΦ HR

theorem ltwp_frame_wand {γt : ThreadId} {s : Stuckness} {E : CoPset} {e : PL.Iris.Expr}
    {Φ : PL.Iris.RtVal → IProp GF} {R : IProp GF} :
    R ⊢ LTWP γt e s E (fun v => iprop(R -∗ Φ v)) -∗ LTWP γt e s E Φ := by
  iintro HR Hwp
  iapply ltwp_wand $$ Hwp
  iintro %v HΦ
  iapply HΦ $$ HR

theorem ltwp_frame_thread {γt : ThreadId} {s : Stuckness} {E : CoPset} {e : PL.Iris.Expr}
    {Φ : PL.Iris.RtVal → IProp GF} :
    LLBCThread γt ∗ LTWP γt e s E Φ ⊢
      WP e @ s; E [{ v, LLBCThread γt ∗ Φ v }] := by
  unfold LTWP
  iintro ⟨Hth, H⟩
  iapply H $$ Hth

theorem LUpd_ltwp {γt : ThreadId} {s : Stuckness} {E : CoPset} {e : PL.Iris.Expr}
    {Φ : PL.Iris.RtVal → IProp GF} :
    LUpd γt E (LTWP γt e s E Φ) ⊢ LTWP γt e s E Φ := by
  unfold LUpd LTWP
  iintro Hlup Hth
  iapply twp.fupd_twp
  imod Hlup $$ Hth with ⟨Hth, H⟩
  imodintro
  iapply H $$ Hth

theorem ltwp_LUpd {γt : ThreadId} {s : Stuckness} {E : CoPset} {e : PL.Iris.Expr}
    {Φ : PL.Iris.RtVal → IProp GF} :
    LTWP γt e s E (fun v => LUpd γt E (Φ v)) ⊢ LTWP γt e s E Φ := by
  unfold LUpd LTWP
  iintro H Hth
  iapply twp.twp_fupd
  iapply twp.wand $$ (H $$ Hth)
  iintro %v ⟨Hth, Hlup⟩
  iapply Hlup $$ Hth

theorem ltwp_to_lwp {γt : ThreadId} {s : Stuckness} {E : CoPset} {e : PL.Iris.Expr}
    {Φ : PL.Iris.RtVal → IProp GF} :
    LTWP γt e s E Φ ⊢ LWP γt e s E Φ := by
  unfold LTWP LWP
  iintro H Hth
  iapply twp.to_wp $$ (H $$ Hth)

theorem ltwp_of_twp {γt : ThreadId} {s : Stuckness} {E : CoPset} {e : PL.Iris.Expr}
    {Φ : PL.Iris.RtVal → IProp GF} :
    WP e @ s; E [{ Φ }] ⊢ LTWP γt e s E Φ := by
  unfold LTWP
  iintro H Hth
  iapply twp.frame_l
  iframe Hth H

theorem ltwp_to_lwp_step {γt : ThreadId} {s : Stuckness} {E : CoPset} {e : PL.Iris.Expr}
    (P : IProp GF) {Φ : PL.Iris.RtVal → IProp GF} (toVal_e : toVal e = none) :
    ▷ P -∗
    LTWP γt e s E (fun v => iprop(P ={E}=∗ Φ v)) -∗
    LWP γt e s E Φ := by
  unfold LTWP LWP
  iintro HP H Hth
  iapply (twp.wp_step P toVal_e) $$ HP
  iapply twp.wand $$ (H $$ Hth)
  iintro %v ⟨Hth, HΦ⟩ HP
  imod HΦ $$ HP with HΦ
  imodintro
  iframe Hth HΦ

/-! ### `LWP` Structural Rules -/

theorem lwp_value' {γt : ThreadId} {v : PL.Iris.RtVal} {s : Stuckness} {E : CoPset}
    {Φ : PL.Iris.RtVal → IProp GF} :
    Φ v ⊢ LWP γt (.val v) s E Φ := by
  unfold LWP
  iintro HΦ Hth
  rw [← show (ToVal.ofVal v : PL.Iris.Expr) = .val v from rfl]
  iapply wp_value'
  iframe Hth HΦ

theorem lwp_value {γt : ThreadId} {e : PL.Iris.Expr} {v : PL.Iris.RtVal} {s : Stuckness}
    {E : CoPset} {Φ : PL.Iris.RtVal → IProp GF} (h : e = .val v) :
    Φ v ⊢ LWP γt e s E Φ :=
  h ▸ lwp_value'

theorem fupd_lwp {γt : ThreadId} {e : PL.Iris.Expr} {s : Stuckness} {E : CoPset}
    {Φ : PL.Iris.RtVal → IProp GF} :
    (|={E}=> LWP γt e s E Φ) ⊢ LWP γt e s E Φ := by
  unfold LWP
  iintro H Hth
  iapply fupd_wp
  imod H
  iapply H $$ Hth

theorem lwp_value_fupd {γt : ThreadId} {e : PL.Iris.Expr} {v : PL.Iris.RtVal} {s : Stuckness}
    {E : CoPset} {Φ : PL.Iris.RtVal → IProp GF} (h : e = .val v) :
    (|={E}=> Φ v) ⊢ LWP γt e s E Φ := by
  subst h
  iintro HΦ
  iapply fupd_lwp
  imod HΦ
  imodintro
  iapply lwp_value' $$ HΦ

theorem lwp_fupd {γt : ThreadId} {e : PL.Iris.Expr} {s : Stuckness} {E : CoPset}
    {Φ : PL.Iris.RtVal → IProp GF} :
    LWP γt e s E (fun v => iprop(|={E}=> Φ v)) ⊢ LWP γt e s E Φ := by
  unfold LWP
  iintro H Hth
  iapply wp_fupd
  iapply wp_wand $$ (H $$ Hth)
  iintro %v ⟨Hth, >HΦ⟩
  imodintro
  iframe Hth HΦ

theorem lwp_fupd_intro {γt : ThreadId} {e : PL.Iris.Expr} {s : Stuckness} {E : CoPset}
    {Φ : PL.Iris.RtVal → IProp GF} :
    LWP γt e s E Φ ⊢ LWP γt e s E (fun v => iprop(|={E}=> Φ v)) := by
  unfold LWP
  iintro H Hth
  iapply wp_wand $$ (H $$ Hth)
  iintro %v ⟨Hth, HΦ⟩
  iframe Hth
  imodintro
  iexact HΦ

theorem lwp_strong_mono {γt : ThreadId} {s₁ s₂ : Stuckness} {E₁ E₂ : CoPset}
    {e : PL.Iris.Expr} {Φ Ψ : PL.Iris.RtVal → IProp GF}
    (hs : s₁ ≤ s₂) (hE : E₁ ⊆ E₂) :
    LWP γt e s₁ E₁ Φ -∗ (∀ v, Φ v ={E₂}=∗ Ψ v) -∗ LWP γt e s₂ E₂ Ψ := by
  unfold LWP
  iintro H HΦ Hth
  iapply (wp_strong_mono hs hE) $$ (H $$ Hth)
  iintro %v ⟨Hth, Hv⟩
  imod HΦ $$ Hv with HΨ
  imodintro
  iframe Hth HΨ

theorem lwp_mono {γt : ThreadId} {s : Stuckness} {E : CoPset}
    {e : PL.Iris.Expr} {Φ Ψ : PL.Iris.RtVal → IProp GF}
    (H : ∀ v, Φ v ⊢ Ψ v) :
    LWP γt e s E Φ ⊢ LWP γt e s E Ψ := by
  iintro Hwp
  iapply (lwp_strong_mono (Std.IsPreorder.le_refl s) LawfulSet.subset_refl) $$ Hwp
  iintro %v Hv
  imodintro
  iapply H $$ Hv

theorem lwp_wand {γt : ThreadId} {s : Stuckness} {E : CoPset}
    {e : PL.Iris.Expr} {Φ Ψ : PL.Iris.RtVal → IProp GF} :
    LWP γt e s E Φ ⊢ (∀ v, Φ v -∗ Ψ v) -∗ LWP γt e s E Ψ := by
  iintro Hwp Hwand
  iapply (lwp_strong_mono (Std.IsPreorder.le_refl s) LawfulSet.subset_refl) $$ Hwp
  iintro %v Hv
  imodintro
  iapply Hwand $$ Hv

theorem lwp_wand_l {γt : ThreadId} {s : Stuckness} {E : CoPset}
    {e : PL.Iris.Expr} {Φ Ψ : PL.Iris.RtVal → IProp GF} :
    (∀ v, Φ v -∗ Ψ v) ∗ LWP γt e s E Φ ⊢ LWP γt e s E Ψ := by
  iintro ⟨Hwand, Hwp⟩
  iapply lwp_wand $$ Hwp Hwand

theorem lwp_wand_r {γt : ThreadId} {s : Stuckness} {E : CoPset}
    {e : PL.Iris.Expr} {Φ Ψ : PL.Iris.RtVal → IProp GF} :
    LWP γt e s E Φ ∗ (∀ v, Φ v -∗ Ψ v) ⊢ LWP γt e s E Ψ := by
  iintro ⟨Hwp, Hwand⟩
  iapply lwp_wand $$ Hwp Hwand

theorem lwp_mask_mono {γt : ThreadId} {s : Stuckness} {E₁ E₂ : CoPset}
    {e : PL.Iris.Expr} {Φ : PL.Iris.RtVal → IProp GF} (hE : E₁ ⊆ E₂) :
    LWP γt e s E₁ Φ ⊢ LWP γt e s E₂ Φ := by
  iintro Hwp
  iapply (lwp_strong_mono (Std.IsPreorder.le_refl s) hE) $$ Hwp
  iintro %v Hv
  imodintro
  iexact Hv

theorem lwp_stuck_mono {γt : ThreadId} {s₁ s₂ : Stuckness} {E : CoPset}
    {e : PL.Iris.Expr} {Φ : PL.Iris.RtVal → IProp GF} (hs : s₁ ≤ s₂) :
    LWP γt e s₁ E Φ ⊢ LWP γt e s₂ E Φ := by
  iintro Hwp
  iapply (lwp_strong_mono hs LawfulSet.subset_refl) $$ Hwp
  iintro %v Hv
  imodintro
  iexact Hv

theorem lwp_bind (K : PL.Iris.Expr → PL.Iris.Expr) [ctx : Language.Context K]
    {γt : ThreadId} {s : Stuckness} {E : CoPset} {e : PL.Iris.Expr}
    {Φ : PL.Iris.RtVal → IProp GF} :
    LWP γt e s E (fun v => LWP γt (K (.val v)) s E Φ) ⊢ LWP γt (K e) s E Φ := by
  unfold LWP
  iintro H Hth
  iapply (wp_bind K)
  iapply wp_wand $$ (H $$ Hth)
  iintro %v ⟨Hth, Hk⟩
  rw [show (ToVal.ofVal v : PL.Iris.Expr) = .val v from rfl]
  iapply Hk $$ Hth

theorem lwp_bind_fillItem (Ki : PL.Iris.EctxItem)
    {γt : ThreadId} {s : Stuckness} {E : CoPset} {e : PL.Iris.Expr}
    {Φ : PL.Iris.RtVal → IProp GF} :
    LWP γt e s E (fun v => LWP γt (Ki.fillItem (.val v)) s E Φ) ⊢
      LWP γt (Ki.fillItem e) s E Φ :=
  lwp_bind (PL.Iris.EctxItem.fillItem Ki)

theorem lwp_frame_l {γt : ThreadId} {s : Stuckness} {E : CoPset} {e : PL.Iris.Expr}
    {Φ : PL.Iris.RtVal → IProp GF} {R : IProp GF} :
    R ∗ LWP γt e s E Φ ⊢ LWP γt e s E (fun v => iprop(R ∗ Φ v)) := by
  iintro ⟨HR, Hwp⟩
  iapply lwp_wand $$ Hwp
  iintro %v HΦ
  iframe HR HΦ

theorem lwp_frame_r {γt : ThreadId} {s : Stuckness} {E : CoPset} {e : PL.Iris.Expr}
    {Φ : PL.Iris.RtVal → IProp GF} {R : IProp GF} :
    LWP γt e s E Φ ∗ R ⊢ LWP γt e s E (fun v => iprop(Φ v ∗ R)) := by
  iintro ⟨Hwp, HR⟩
  iapply lwp_wand $$ Hwp
  iintro %v HΦ
  iframe HΦ HR

theorem lwp_frame_wand {γt : ThreadId} {s : Stuckness} {E : CoPset} {e : PL.Iris.Expr}
    {Φ : PL.Iris.RtVal → IProp GF} {R : IProp GF} :
    R ⊢ LWP γt e s E (fun v => iprop(R -∗ Φ v)) -∗ LWP γt e s E Φ := by
  iintro HR Hwp
  iapply lwp_wand $$ Hwp
  iintro %v HΦ
  iapply HΦ $$ HR

theorem lwp_frame_thread {γt : ThreadId} {s : Stuckness} {E : CoPset} {e : PL.Iris.Expr}
    {Φ : PL.Iris.RtVal → IProp GF} :
    LLBCThread γt ∗ LWP γt e s E Φ ⊢
      WP e @ s; E {{ v, LLBCThread γt ∗ Φ v }} := by
  unfold LWP
  iintro ⟨Hth, H⟩
  iapply H $$ Hth

theorem LUpd_lwp {γt : ThreadId} {s : Stuckness} {E : CoPset} {e : PL.Iris.Expr}
    {Φ : PL.Iris.RtVal → IProp GF} :
    LUpd γt E (LWP γt e s E Φ) ⊢ LWP γt e s E Φ := by
  unfold LUpd LWP
  iintro Hlup Hth
  iapply fupd_wp
  imod Hlup $$ Hth with ⟨Hth, H⟩
  imodintro
  iapply H $$ Hth

theorem lwp_LUpd {γt : ThreadId} {s : Stuckness} {E : CoPset} {e : PL.Iris.Expr}
    {Φ : PL.Iris.RtVal → IProp GF} :
    LWP γt e s E (fun v => LUpd γt E (Φ v)) ⊢ LWP γt e s E Φ := by
  unfold LUpd LWP
  iintro H Hth
  iapply wp_fupd
  iapply wp_wand $$ (H $$ Hth)
  iintro %v ⟨Hth, Hlup⟩
  iapply Hlup $$ Hth

theorem lwp_of_wp {γt : ThreadId} {s : Stuckness} {E : CoPset} {e : PL.Iris.Expr}
    {Φ : PL.Iris.RtVal → IProp GF} :
    WP e @ s; E {{ Φ }} ⊢ LWP γt e s E Φ := by
  unfold LWP
  iintro H Hth
  iapply wp_frame_l
  iframe Hth H

abbrev lwp_step_twp := @ltwp_to_lwp_step

/-! ### ProofMode Instances for `LTWP` & `LWP` -/

instance frameLtwp {p : Bool} {γt : ThreadId} {s : Stuckness} {E : CoPset}
    {e : PL.Iris.Expr} {R : IProp GF} {Φ Ψ : PL.Iris.RtVal → IProp GF}
    [H : ∀ v, FrameInstantiateExistDisabled p R (Φ v) (Ψ v)] :
    Frame p R (LTWP γt e s E Φ) (LTWP γt e s E Ψ) where
  frame := ltwp_frame_l.trans (ltwp_mono fun v => (H v).frame_instantiatiate_exist_disabled.frame)

instance frameLwp {p : Bool} {γt : ThreadId} {s : Stuckness} {E : CoPset}
    {e : PL.Iris.Expr} {R : IProp GF} {Φ Ψ : PL.Iris.RtVal → IProp GF}
    [H : ∀ v, FrameInstantiateExistDisabled p R (Φ v) (Ψ v)] :
    Frame p R (LWP γt e s E Φ) (LWP γt e s E Ψ) where
  frame := lwp_frame_l.trans (lwp_mono fun v => (H v).frame_instantiatiate_exist_disabled.frame)

instance (priority := default + 10) elimModalFupdLtwp (p : Bool) {γt : ThreadId}
    {s : Stuckness} {E : CoPset} {e : PL.Iris.Expr} {P : IProp GF}
    {Φ : PL.Iris.RtVal → IProp GF} :
    ElimModal True p io false iprop(|={E}=> P) P (LTWP γt e s E Φ) (LTWP γt e s E Φ) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans (fupd_wand_right.trans fupd_ltwp)

instance elimModalBupdLtwp (p : Bool) {γt : ThreadId} {s : Stuckness} {E : CoPset}
    {e : PL.Iris.Expr} {P : IProp GF} {Φ : PL.Iris.RtVal → IProp GF} :
    ElimModal True p io false iprop(|==> P) P (LTWP γt e s E Φ) (LTWP γt e s E Φ) where
  elim_modal := fun ⟨⟩ =>
    (BI.sep_mono_left (BI.intuitionisticallyIf_mono (BIUpdateFUpdate.fupd_of_bupd (E := E)))).trans
      ((elimModalFupdLtwp _).elim_modal ⟨⟩ (io := io))

instance elimModalLUpdLtwp (p : Bool) {γt : ThreadId} {s : Stuckness} {E : CoPset}
    {e : PL.Iris.Expr} {P : IProp GF} {Φ : PL.Iris.RtVal → IProp GF} :
    ElimModal True p io false (LUpd γt E P) P (LTWP γt e s E Φ) (LTWP γt e s E Φ) where
  elim_modal _ := by
    iintro ⟨H, G⟩
    icases intuitionisticallyIf_elim $$ H with H
    iapply LUpd_ltwp
    iapply (LUpd_mono (γt := γt) (E := E)) $$ G H

instance (priority := default + 10) elimModalFupdLwp (p : Bool) {γt : ThreadId}
    {s : Stuckness} {E : CoPset} {e : PL.Iris.Expr} {P : IProp GF}
    {Φ : PL.Iris.RtVal → IProp GF} :
    ElimModal True p io false iprop(|={E}=> P) P (LWP γt e s E Φ) (LWP γt e s E Φ) where
  elim_modal _ := (sep_mono_left intuitionisticallyIf_elim).trans (fupd_wand_right.trans fupd_lwp)

instance elimModalBupdLwp (p : Bool) {γt : ThreadId} {s : Stuckness} {E : CoPset}
    {e : PL.Iris.Expr} {P : IProp GF} {Φ : PL.Iris.RtVal → IProp GF} :
    ElimModal True p io false iprop(|==> P) P (LWP γt e s E Φ) (LWP γt e s E Φ) where
  elim_modal := fun ⟨⟩ =>
    (BI.sep_mono_left (BI.intuitionisticallyIf_mono (BIUpdateFUpdate.fupd_of_bupd (E := E)))).trans
      ((elimModalFupdLwp _).elim_modal ⟨⟩ (io := io))

instance elimModalLUpdLwp (p : Bool) {γt : ThreadId} {s : Stuckness} {E : CoPset}
    {e : PL.Iris.Expr} {P : IProp GF} {Φ : PL.Iris.RtVal → IProp GF} :
    ElimModal True p io false (LUpd γt E P) P (LWP γt e s E Φ) (LWP γt e s E Φ) where
  elim_modal _ := by
    iintro ⟨H, G⟩
    icases intuitionisticallyIf_elim $$ H with H
    iapply LUpd_lwp
    iapply (LUpd_mono (γt := γt) (E := E)) $$ G H

instance addModalFupdLtwp {γt : ThreadId} {s : Stuckness} {E : CoPset}
    {e : PL.Iris.Expr} {P : IProp GF} {Φ : PL.Iris.RtVal → IProp GF} :
    AddModal iprop(|={E}=> P) P (LTWP γt e s E Φ) where
  add_modal := fupd_wand_right.trans fupd_ltwp

instance addModalFupdLwp {γt : ThreadId} {s : Stuckness} {E : CoPset}
    {e : PL.Iris.Expr} {P : IProp GF} {Φ : PL.Iris.RtVal → IProp GF} :
    AddModal iprop(|={E}=> P) P (LWP γt e s E Φ) where
  add_modal := fupd_wand_right.trans fupd_lwp

instance elimModalLUpdLUpd (p : Bool) {γt : ThreadId} {E : CoPset} {P Q : IProp GF} :
    ElimModal True p io false (LUpd γt E P) P (LUpd γt E Q) (LUpd γt E Q) where
  elim_modal _ := by
    iintro ⟨H, G⟩
    icases intuitionisticallyIf_elim $$ H with H
    iapply (LUpd_bind (γt := γt) (E := E)) $$ H G

end LWPDefs

/-! ## Section 2: `ownValCells` Unfolding & Place Proof Rules (`toRuntimePlace`) -/

section PlaceRules

variable {hlc : HasLC} {GF : BundledGFunctors} [B : LLBCGS hlc GF]
variable {s : Stuckness} {E : CoPset} {Φ : PL.Iris.RtVal → IProp GF}

local instance instInvGS_place : InvGS_gen hlc GF := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
local instance instGhostMapG_place : GhostMapG GF RtLoc LLBC.Val RtStateF := B.loc_pre

@[simp] theorem ownValCells_lit (γt : ThreadId) (a : PL.Addr) (l : Lit) :
    ownValCells (GF := GF) γt a (.lit l) = (a ↦cell .lit (PL.compileLit l)) := rfl

@[simp] theorem ownValCells_bot (γt : ThreadId) (a : PL.Addr) (τ : Ty) :
    ownValCells (GF := GF) γt a (.bot τ) =
      iprop(∃ vs : PL.PLVal, ⌜vs.length = τ.sizeof⌝ ∗ (a ↦slice vs)) := rfl

@[simp] theorem ownValCells_pair (γt : ThreadId) (a : PL.Addr) (v₀ v₁ : Val) :
    ownValCells (GF := GF) γt a (.pair v₀ v₁) =
      iprop(ownValCells γt a v₀ ∗ ownValCells γt (a.shift v₀.sizeof) v₁) := rfl

@[simp] theorem ownValCells_left (γt : ThreadId) (a : PL.Addr) (v : Val) (τ₁ : Ty) :
    ownValCells (GF := GF) γt a (.left v τ₁) =
      iprop((a ↦cell .false) ∗ ownValCells γt (a.shift 1) v ∗
        (∃ pad : PL.PLVal, ⌜pad.length = τ₁.sizeof - v.sizeof⌝ ∗ (a.shift (1 + v.sizeof) ↦slice pad))) := rfl

@[simp] theorem ownValCells_right (γt : ThreadId) (a : PL.Addr) (v : Val) (τ₀ : Ty) :
    ownValCells (GF := GF) γt a (.right v τ₀) =
      iprop((a ↦cell .true) ∗ ownValCells γt (a.shift 1) v ∗
        (∃ pad : PL.PLVal, ⌜pad.length = τ₀.sizeof - v.sizeof⌝ ∗ (a.shift (1 + v.sizeof) ↦slice pad))) := rfl

@[simp] theorem ownValCells_loanMut (γt : ThreadId) (a : PL.Addr) (ℓ : Loan) (τ : Ty) :
    ownValCells (GF := GF) γt a (.loanMut ℓ τ) = (ℓ ↦addr a) := rfl

@[simp] theorem ownValCells_loanShr (γt : ThreadId) (a : PL.Addr) (ℓ : Loan) (v : Val) :
    ownValCells (GF := GF) γt a (.loanShr ℓ v) = (ℓ ↦addr a) := rfl

@[simp] theorem ownValCells_borrowMut (γt : ThreadId) (a : PL.Addr) (ℓ : Loan) (v : Val) :
    ownValCells (GF := GF) γt a (.borrowMut ℓ v) =
      iprop(∃ a', (ℓ ↦addr a') ∗ (a ↦cell .ptr a') ∗ ownValCells γt a' v) := rfl

@[simp] theorem ownValCells_borrowShr (γt : ThreadId) (a : PL.Addr) (ℓ : Loan) :
    ownValCells (GF := GF) γt a (.borrowShr ℓ) =
      iprop(∃ a', (ℓ ↦addr a') ∗ (a ↦cell .ptr a')) := rfl

@[simp] theorem ownValCells_borrowRes (γt : ThreadId) (a : PL.Addr) (ℓ : Loan) :
    ownValCells (GF := GF) γt a (.borrowRes ℓ) =
      iprop(∃ a', (ℓ ↦addr a') ∗ (a ↦cell .ptr a')) := rfl

@[simp] theorem ownValCells_rawPtr (γt : ThreadId) (a : PL.Addr) (bi off : Nat) :
    ownValCells (GF := GF) γt a (.rawPtr bi off) = (a ↦cell .ptr ⟨bi, off⟩) := rfl

@[simp] theorem ownValCells_unsafeCell (γt : ThreadId) (a : PL.Addr) (τ : Ty) (cid : CellId)
    (vs : PL.PLVal) :
    ownValCells (GF := GF) γt a (.unsafeCell τ cid vs) =
      iprop(⌜vs.length = τ.sizeof⌝ ∗ (a ↦slice vs) ∗ pcellAuth cid (some vs) ∗
        (∃ q_idle, pcellPark cid 1 q_idle)) := rfl

@[simp] theorem ownValCells_adt (γt : ThreadId) (a : PL.Addr) (s : AdtSpec) (mv aux : ModelVal)
    (vs : PL.PLVal) :
    ownValCells (GF := GF) γt a (.adt s mv aux vs) =
      iprop(⌜vs.length = s.sizeof⌝ ∗ (a ↦slice vs) ∗
        (evalAdtSpecSem (LLBCGS.adtEnv (hlc := hlc) (GF := GF)) s).adtOwn γt mv aux vs) := rfl

@[simp] theorem ownValCells_loc (γt : ThreadId) (a : PL.Addr) (ℓ : Loan) (v : Val) :
    ownValCells (GF := GF) γt a (.loc ℓ v) = iprop(False) := rfl

@[simp] theorem ownValCells_ptr (γt : ThreadId) (a : PL.Addr) (ℓ : Loan) :
    ownValCells (GF := GF) γt a (.ptr ℓ) = iprop(False) := rfl

@[simp] theorem ownValCells_unsafeCellShr (γt : ThreadId) (a : PL.Addr) (τ : Ty)
    (cid : CellId) (γ_sh : GName) :
    ownValCells (GF := GF) γt a (.unsafeCellShr τ cid γ_sh) = iprop(False) := rfl

@[simp] theorem ownValCells_adtShr (γt : ThreadId) (a : PL.Addr) (s : AdtSpec) (mv aux : ModelVal) :
    ownValCells (GF := GF) γt a (.adtShr s mv aux) = iprop(False) := rfl

/-- Local variable place evaluation (`TWP`): when `env x = some bi`,
    `toRuntimePlace env (.var x τ)` evaluates to `.val [.ptr ⟨bi, 0⟩]`. -/
theorem twp_place_var {env : PL.Iris.VarEnv} {x : Var} {τ : Ty} {bi : PL.BlockId}
    (henv : env x = some bi) :
    Φ (.val [.ptr ⟨bi, 0⟩]) ⊢
      WP (toRuntimePlace env (.var x τ)) @ s; E [{ Φ }] := by
  simp only [toRuntimePlace_var, henv]
  exact PL.Iris.twp_val

/-- Local variable place evaluation (`LTWP`). -/
theorem ltwp_place_var {γt : ThreadId} {env : PL.Iris.VarEnv} {x : Var} {τ : Ty} {bi : PL.BlockId}
    (henv : env x = some bi) :
    Φ (.val [.ptr ⟨bi, 0⟩]) ⊢
      LTWP γt (toRuntimePlace env (.var x τ)) s E Φ :=
  (twp_place_var henv).trans ltwp_of_twp

/-- Place field projection (`TWP`): `.proj p f` shifts the address `a` that `p` evaluates to
    by `PL.compileFieldOffset p.ty f`. -/
theorem twp_place_proj {env : PL.Iris.VarEnv} {p : Place} {f : Field} :
    WP (toRuntimePlace env p) @ s; E [{ w,
      ∃ a : PL.Addr, ⌜w = .val [.ptr a]⌝ ∗
        Φ (.val [.ptr (a.shift (PL.compileFieldOffset p.ty f))]) }] ⊢
      WP (toRuntimePlace env (.proj p f)) @ s; E [{ Φ }] := by
  simp only [toRuntimePlace_proj]
  change _ ⊢ WP ((PL.Iris.EctxItem.proj (PL.compileFieldOffset p.ty f)).fillItem (toRuntimePlace env p)) @ s; E [{ Φ }]
  iintro Hp
  iapply (PL.Iris.twp_bind_fillItem (.proj (PL.compileFieldOffset p.ty f)))
  iapply twp.wand $$ Hp
  iintro %w ⟨%a, %hw, HΦ⟩
  subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.twp_proj $$ HΦ

/-- Place field projection (`LTWP`). -/
theorem ltwp_place_proj {γt : ThreadId} {env : PL.Iris.VarEnv} {p : Place} {f : Field} :
    LTWP γt (toRuntimePlace env p) s E (fun w =>
      iprop(∃ a : PL.Addr, ⌜w = .val [.ptr a]⌝ ∗
        Φ (.val [.ptr (a.shift (PL.compileFieldOffset p.ty f))]))) ⊢
      LTWP γt (toRuntimePlace env (.proj p f)) s E Φ := by
  unfold LTWP
  iintro Hp Hth
  iapply twp_place_proj
  iapply twp.wand $$ (Hp $$ Hth)
  iintro %w ⟨Hth, %a, %hw, HΦ⟩
  iexists a
  isplit; · ipureintro; exact hw
  iframe Hth HΦ

/-- Mutable-borrow dereference load step (`LTWP`, 2-step `PL` load, arbitrary mask `E`). -/
theorem ltwp_deref_mut_load {γt : ThreadId} {loc : RtLoc} {dq : DFrac} {v_loc v : Val}
    {vh : ValHole} {ℓ : Loan} {a : PL.Addr}
    (hlook : v_loc.lookup vh = some (.borrowMut ℓ v))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    HasHoleAddr loc v_loc vh a -∗
    (loc ↦llbc[γt]{dq} v_loc) -∗
    (∀ a',
      (loc ↦llbc[γt]{dq} v_loc) -∗
      (ℓ ↦addr a') -∗
      HasHoleAddr loc v_loc (.step vh .borrowMut) a' -∗
      Φ (.val [.ptr a'])) -∗
    LTWP γt (PL.Iris.Expr.load (.val (.val [.ptr a])) 1) s E Φ := by
  unfold LTWP LLBCThread pointsToLoc
  iintro #Hha Hloc_pt HΦ ⟨%Ω, %hwf, Hloc, Hcells, Hna⟩
  icases ghost_map_lookup $$ Hloc Hloc_pt with %hget
  icases ownStateCells_valCellsOpt_lookup_acc hget $$ Hcells with ⟨Hsz, Hv, Hclose_s⟩
  icases ownValCellsOpt_lookup_self_acc vh hlook hnotShr $$ Hha Hv with ⟨Hu, Hclose_v⟩
  ieval (dsimp only [ownValCells]) at Hu
  icases Hu with ⟨%a', #Htok, Hptr, Hv_inner⟩
  iapply PL.Iris.twp_load_cell $$ Hptr
  iintro Hptr
  ihave #Hha' := HasHoleAddr.step_borrowMut hlook $$ Htok
  isplitr [Hloc_pt HΦ]
  · iexists Ω
    iframe Hloc Hna
    isplit; · ipureintro; exact hwf
    · iapply Hclose_s $$ Hsz
      iapply Hclose_v
      dsimp only [ownValCells]
      iexists a'; iframe Htok Hptr Hv_inner
  · iapply HΦ $$ Hloc_pt Htok Hha'

/-- Place dereference of a mutable borrow `.borrowMut ℓ v` (`LTWP`, arbitrary mask `E`). -/
theorem ltwp_place_deref_mut {γt : ThreadId} {env : PL.Iris.VarEnv} {p : Place} :
    LTWP γt (toRuntimePlace env p) s E (fun w =>
      iprop(∃ (a : PL.Addr) (loc : RtLoc) (dq : DFrac) (v_loc v : Val) (vh : ValHole) (ℓ : Loan),
        ⌜w = .val [.ptr a] ∧ v_loc.lookup vh = some (.borrowMut ℓ v) ∧
          vh.insideSharedValue = Bool.false⌝ ∗
        HasHoleAddr loc v_loc vh a ∗
        (loc ↦llbc[γt]{dq} v_loc) ∗
        (∀ a',
          (loc ↦llbc[γt]{dq} v_loc) -∗
          (ℓ ↦addr a') -∗
          HasHoleAddr loc v_loc (.step vh .borrowMut) a' -∗
          Φ (.val [.ptr a'])))) ⊢
    LTWP γt (toRuntimePlace env (.deref p)) s E Φ := by
  simp only [toRuntimePlace_deref]
  rw [← show (PL.Iris.EctxItem.load 1).fillItem (toRuntimePlace env p) = .load (toRuntimePlace env p) 1 from rfl]
  iintro Hp
  iapply (ltwp_bind_fillItem (.load 1))
  iapply ltwp_wand $$ Hp
  iintro %w ⟨%a, %loc, %dq, %v_loc, %v, %vh, %ℓ, %hpure, #Hha, Hloc_pt, HΦ⟩
  obtain ⟨rfl, hlook, hnotShr⟩ := hpure
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (ltwp_deref_mut_load hlook hnotShr) $$ Hha Hloc_pt HΦ

/-- Shared-borrow dereference load step (`LTWP`, 2-step `PL` load, arbitrary mask `E`). -/
theorem ltwp_deref_shr_load {γt : ThreadId} {loc : RtLoc} {dq : DFrac} {v_loc : Val}
    {vh : ValHole} {ℓ : Loan} {a : PL.Addr}
    (hlook : v_loc.lookup vh = some (.borrowShr ℓ))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    HasHoleAddr loc v_loc vh a -∗
    (loc ↦llbc[γt]{dq} v_loc) -∗
    (∀ a',
      (loc ↦llbc[γt]{dq} v_loc) -∗
      (ℓ ↦addr a') -∗
      Φ (.val [.ptr a'])) -∗
    LTWP γt (PL.Iris.Expr.load (.val (.val [.ptr a])) 1) s E Φ := by
  unfold LTWP LLBCThread pointsToLoc
  iintro #Hha Hloc_pt HΦ ⟨%Ω, %hwf, Hloc, Hcells, Hna⟩
  icases ghost_map_lookup $$ Hloc Hloc_pt with %hget
  icases ownStateCells_valCellsOpt_lookup_acc hget $$ Hcells with ⟨Hsz, Hv, Hclose_s⟩
  icases ownValCellsOpt_lookup_self_acc vh hlook hnotShr $$ Hha Hv with ⟨Hu, Hclose_v⟩
  ieval (dsimp only [ownValCells]) at Hu
  icases Hu with ⟨%a', #Htok, Hptr⟩
  iapply PL.Iris.twp_load_cell $$ Hptr
  iintro Hptr
  isplitr [Hloc_pt HΦ]
  · iexists Ω
    iframe Hloc Hna
    isplit; · ipureintro; exact hwf
    · iapply Hclose_s $$ Hsz
      iapply Hclose_v
      dsimp only [ownValCells]
      iexists a'; iframe Htok Hptr
  · iapply HΦ $$ Hloc_pt Htok

/-- Place dereference of a shared borrow `.borrowShr ℓ` (`LTWP`, arbitrary mask `E`). -/
theorem ltwp_place_deref_shr {γt : ThreadId} {env : PL.Iris.VarEnv} {p : Place} :
    LTWP γt (toRuntimePlace env p) s E (fun w =>
      iprop(∃ (a : PL.Addr) (loc : RtLoc) (dq : DFrac) (v_loc : Val) (vh : ValHole) (ℓ : Loan),
        ⌜w = .val [.ptr a] ∧ v_loc.lookup vh = some (.borrowShr ℓ) ∧
          vh.insideSharedValue = Bool.false⌝ ∗
        HasHoleAddr loc v_loc vh a ∗
        (loc ↦llbc[γt]{dq} v_loc) ∗
        (∀ a',
          (loc ↦llbc[γt]{dq} v_loc) -∗
          (ℓ ↦addr a') -∗
          Φ (.val [.ptr a'])))) ⊢
    LTWP γt (toRuntimePlace env (.deref p)) s E Φ := by
  simp only [toRuntimePlace_deref]
  rw [← show (PL.Iris.EctxItem.load 1).fillItem (toRuntimePlace env p) = .load (toRuntimePlace env p) 1 from rfl]
  iintro Hp
  iapply (ltwp_bind_fillItem (.load 1))
  iapply ltwp_wand $$ Hp
  iintro %w ⟨%a, %loc, %dq, %v_loc, %vh, %ℓ, %hpure, #Hha, Hloc_pt, HΦ⟩
  obtain ⟨rfl, hlook, hnotShr⟩ := hpure
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (ltwp_deref_shr_load hlook hnotShr) $$ Hha Hloc_pt HΦ

/-- Mutable-borrow dereference load step inside a detached shared loan `ℓ_root ↦shr[γt]{q} v_root` (`TWP`). -/
theorem twp_shr_deref_mut_load {γt : ThreadId} {q : Qp} {ℓ_root ℓ : Loan} {a_root a : PL.Addr}
    {v_root v : Val} {vh : ValHole}
    (hlook : v_root.lookup vh = some (.borrowMut ℓ v))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    (ℓ_root ↦addr a_root) -∗
    HasShrHoleAddr a_root v_root vh a -∗
    (ℓ_root ↦shr[γt]{q} v_root) -∗
    (∀ a',
      (ℓ_root ↦shr[γt]{q} v_root) -∗
      (ℓ ↦addr a') -∗
      HasShrHoleAddr a_root v_root (.step vh .borrowMut) a' -∗
      Φ (.val [.ptr a'])) -∗
    WP (PL.Iris.Expr.load (.val (.val [.ptr a])) 1) @ s; E [{ Φ }] := by
  iintro #Hroot #Hha Hshr HΦ
  icases (shrLoanTok_addr_equiv (a := a_root)).mp $$ [Hshr] with ⟨_, Hcells⟩
  · iframe Hroot Hshr
  have hacc := shrValCells_lookup_self_acc_at (GF := GF) (γt := γt) (q := q) (a_root := a_root) (a := a) vh hlook hnotShr
  dsimp only [shrValCells] at hacc
  icases hacc $$ Hha Hcells with ⟨⟨%a', #Htok, Hptr, Hv⟩, Hclose⟩
  iapply PL.Iris.twp_load_cell $$ Hptr
  iintro Hptr
  ihave #Hha' := HasShrHoleAddr.step_borrowMut hlook $$ Htok
  ihave Hcells' := Hclose $$ [Hptr Hv]
  · iexists a'; iframe Htok Hptr Hv
  iapply HΦ $$ [Hcells'] Htok Hha'
  unfold shrLoanTok; iexists a_root; iframe Hroot Hcells'

/-- Mutable-borrow dereference load step inside `ℓ_root ↦shr[γt]{q} v_root` (`LTWP`). -/
theorem ltwp_shr_deref_mut_load {γt : ThreadId} {q : Qp} {ℓ_root ℓ : Loan} {a_root a : PL.Addr}
    {v_root v : Val} {vh : ValHole}
    (hlook : v_root.lookup vh = some (.borrowMut ℓ v))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    (ℓ_root ↦addr a_root) -∗
    HasShrHoleAddr a_root v_root vh a -∗
    (ℓ_root ↦shr[γt]{q} v_root) -∗
    (∀ a',
      (ℓ_root ↦shr[γt]{q} v_root) -∗
      (ℓ ↦addr a') -∗
      HasShrHoleAddr a_root v_root (.step vh .borrowMut) a' -∗
      Φ (.val [.ptr a'])) -∗
    LTWP γt (PL.Iris.Expr.load (.val (.val [.ptr a])) 1) s E Φ := by
  unfold LTWP
  iintro #Hroot #Hha Hshr HΦ Hth
  iapply (twp_shr_deref_mut_load hlook hnotShr) $$ Hroot Hha Hshr
  iintro %a' Hshr' #Htok #Hha'
  iframe Hth
  iapply HΦ $$ Hshr' Htok Hha'

/-- Place dereference of `.borrowMut ℓ v` inside `ℓ_root ↦shr[γt]{q} v_root` (`TWP`). -/
theorem twp_shr_place_deref_mut {γt : ThreadId} {env : PL.Iris.VarEnv} {p : Place} :
    WP (toRuntimePlace env p) @ s; E [{ w,
      ∃ (a a_root : PL.Addr) (q : Qp) (ℓ_root ℓ : Loan) (v_root v : Val) (vh : ValHole),
        ⌜w = .val [.ptr a] ∧ v_root.lookup vh = some (.borrowMut ℓ v) ∧
          vh.insideSharedValue = Bool.false⌝ ∗
        (ℓ_root ↦addr a_root) ∗
        HasShrHoleAddr a_root v_root vh a ∗
        (ℓ_root ↦shr[γt]{q} v_root) ∗
        (∀ a',
          (ℓ_root ↦shr[γt]{q} v_root) -∗
          (ℓ ↦addr a') -∗
          HasShrHoleAddr a_root v_root (.step vh .borrowMut) a' -∗
          Φ (.val [.ptr a'])) }] ⊢
    WP (toRuntimePlace env (.deref p)) @ s; E [{ Φ }] := by
  simp only [toRuntimePlace_deref]
  rw [← show (PL.Iris.EctxItem.load 1).fillItem (toRuntimePlace env p) = .load (toRuntimePlace env p) 1 from rfl]
  iintro Hp
  iapply (PL.Iris.twp_bind_fillItem (.load 1))
  iapply twp.wand $$ Hp
  iintro %w ⟨%a, %a_root, %q, %ℓ_root, %ℓ, %v_root, %v, %vh, %hpure, #Hroot, #Hha, Hshr, HΦ⟩
  obtain ⟨rfl, hlook, hnotShr⟩ := hpure
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (twp_shr_deref_mut_load hlook hnotShr) $$ Hroot Hha Hshr HΦ

/-- Place dereference of `.borrowMut ℓ v` inside `ℓ_root ↦shr[γt]{q} v_root` (`LTWP`). -/
theorem ltwp_shr_place_deref_mut {γt : ThreadId} {env : PL.Iris.VarEnv} {p : Place} :
    LTWP γt (toRuntimePlace env p) s E (fun w =>
      iprop(∃ (a a_root : PL.Addr) (q : Qp) (ℓ_root ℓ : Loan) (v_root v : Val) (vh : ValHole),
        ⌜w = .val [.ptr a] ∧ v_root.lookup vh = some (.borrowMut ℓ v) ∧
          vh.insideSharedValue = Bool.false⌝ ∗
        (ℓ_root ↦addr a_root) ∗
        HasShrHoleAddr a_root v_root vh a ∗
        (ℓ_root ↦shr[γt]{q} v_root) ∗
        (∀ a',
          (ℓ_root ↦shr[γt]{q} v_root) -∗
          (ℓ ↦addr a') -∗
          HasShrHoleAddr a_root v_root (.step vh .borrowMut) a' -∗
          Φ (.val [.ptr a'])))) ⊢
    LTWP γt (toRuntimePlace env (.deref p)) s E Φ := by
  simp only [toRuntimePlace_deref]
  rw [← show (PL.Iris.EctxItem.load 1).fillItem (toRuntimePlace env p) = .load (toRuntimePlace env p) 1 from rfl]
  iintro Hp
  iapply (ltwp_bind_fillItem (.load 1))
  iapply ltwp_wand $$ Hp
  iintro %w ⟨%a, %a_root, %q, %ℓ_root, %ℓ, %v_root, %v, %vh, %hpure, #Hroot, #Hha, Hshr, HΦ⟩
  obtain ⟨rfl, hlook, hnotShr⟩ := hpure
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (ltwp_shr_deref_mut_load hlook hnotShr) $$ Hroot Hha Hshr HΦ

/-- Shared-borrow dereference load step inside a detached shared loan `ℓ_root ↦shr[γt]{q} v_root` (`TWP`). -/
theorem twp_shr_deref_shr_load {γt : ThreadId} {q : Qp} {ℓ_root ℓ : Loan} {a_root a : PL.Addr}
    {v_root : Val} {vh : ValHole}
    (hlook : v_root.lookup vh = some (.borrowShr ℓ))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    (ℓ_root ↦addr a_root) -∗
    HasShrHoleAddr a_root v_root vh a -∗
    (ℓ_root ↦shr[γt]{q} v_root) -∗
    (∀ a',
      (ℓ_root ↦shr[γt]{q} v_root) -∗
      (ℓ ↦addr a') -∗
      Φ (.val [.ptr a'])) -∗
    WP (PL.Iris.Expr.load (.val (.val [.ptr a])) 1) @ s; E [{ Φ }] := by
  iintro #Hroot #Hha Hshr HΦ
  icases (shrLoanTok_addr_equiv (a := a_root)).mp $$ [Hshr] with ⟨_, Hcells⟩
  · iframe Hroot Hshr
  have hacc := shrValCells_lookup_self_acc_at (GF := GF) (γt := γt) (q := q) (a_root := a_root) (a := a) vh hlook hnotShr
  dsimp only [shrValCells] at hacc
  icases hacc $$ Hha Hcells with ⟨⟨%a', #Htok, Hptr⟩, Hclose⟩
  iapply PL.Iris.twp_load_cell $$ Hptr
  iintro Hptr
  ihave Hcells' := Hclose $$ [Hptr]
  · iexists a'; iframe Htok Hptr
  iapply HΦ $$ [Hcells'] Htok
  unfold shrLoanTok; iexists a_root; iframe Hroot Hcells'

/-- Shared-borrow dereference load step inside `ℓ_root ↦shr[γt]{q} v_root` (`LTWP`). -/
theorem ltwp_shr_deref_shr_load {γt : ThreadId} {q : Qp} {ℓ_root ℓ : Loan} {a_root a : PL.Addr}
    {v_root : Val} {vh : ValHole}
    (hlook : v_root.lookup vh = some (.borrowShr ℓ))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    (ℓ_root ↦addr a_root) -∗
    HasShrHoleAddr a_root v_root vh a -∗
    (ℓ_root ↦shr[γt]{q} v_root) -∗
    (∀ a',
      (ℓ_root ↦shr[γt]{q} v_root) -∗
      (ℓ ↦addr a') -∗
      Φ (.val [.ptr a'])) -∗
    LTWP γt (PL.Iris.Expr.load (.val (.val [.ptr a])) 1) s E Φ := by
  unfold LTWP
  iintro #Hroot #Hha Hshr HΦ Hth
  iapply (twp_shr_deref_shr_load hlook hnotShr) $$ Hroot Hha Hshr
  iintro %a' Hshr' #Htok
  iframe Hth
  iapply HΦ $$ Hshr' Htok

/-- Place dereference of `.borrowShr ℓ` inside `ℓ_root ↦shr[γt]{q} v_root` (`TWP`). -/
theorem twp_shr_place_deref_shr {γt : ThreadId} {env : PL.Iris.VarEnv} {p : Place} :
    WP (toRuntimePlace env p) @ s; E [{ w,
      ∃ (a a_root : PL.Addr) (q : Qp) (ℓ_root ℓ : Loan) (v_root : Val) (vh : ValHole),
        ⌜w = .val [.ptr a] ∧ v_root.lookup vh = some (.borrowShr ℓ) ∧
          vh.insideSharedValue = Bool.false⌝ ∗
        (ℓ_root ↦addr a_root) ∗
        HasShrHoleAddr a_root v_root vh a ∗
        (ℓ_root ↦shr[γt]{q} v_root) ∗
        (∀ a',
          (ℓ_root ↦shr[γt]{q} v_root) -∗
          (ℓ ↦addr a') -∗
          Φ (.val [.ptr a'])) }] ⊢
    WP (toRuntimePlace env (.deref p)) @ s; E [{ Φ }] := by
  simp only [toRuntimePlace_deref]
  rw [← show (PL.Iris.EctxItem.load 1).fillItem (toRuntimePlace env p) = .load (toRuntimePlace env p) 1 from rfl]
  iintro Hp
  iapply (PL.Iris.twp_bind_fillItem (.load 1))
  iapply twp.wand $$ Hp
  iintro %w ⟨%a, %a_root, %q, %ℓ_root, %ℓ, %v_root, %vh, %hpure, #Hroot, #Hha, Hshr, HΦ⟩
  obtain ⟨rfl, hlook, hnotShr⟩ := hpure
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (twp_shr_deref_shr_load hlook hnotShr) $$ Hroot Hha Hshr HΦ

/-- Place dereference of `.borrowShr ℓ` inside `ℓ_root ↦shr[γt]{q} v_root` (`LTWP`). -/
theorem ltwp_shr_place_deref_shr {γt : ThreadId} {env : PL.Iris.VarEnv} {p : Place} :
    LTWP γt (toRuntimePlace env p) s E (fun w =>
      iprop(∃ (a a_root : PL.Addr) (q : Qp) (ℓ_root ℓ : Loan) (v_root : Val) (vh : ValHole),
        ⌜w = .val [.ptr a] ∧ v_root.lookup vh = some (.borrowShr ℓ) ∧
          vh.insideSharedValue = Bool.false⌝ ∗
        (ℓ_root ↦addr a_root) ∗
        HasShrHoleAddr a_root v_root vh a ∗
        (ℓ_root ↦shr[γt]{q} v_root) ∗
        (∀ a',
          (ℓ_root ↦shr[γt]{q} v_root) -∗
          (ℓ ↦addr a') -∗
          Φ (.val [.ptr a'])))) ⊢
    LTWP γt (toRuntimePlace env (.deref p)) s E Φ := by
  simp only [toRuntimePlace_deref]
  rw [← show (PL.Iris.EctxItem.load 1).fillItem (toRuntimePlace env p) = .load (toRuntimePlace env p) 1 from rfl]
  iintro Hp
  iapply (ltwp_bind_fillItem (.load 1))
  iapply ltwp_wand $$ Hp
  iintro %w ⟨%a, %a_root, %q, %ℓ_root, %ℓ, %v_root, %vh, %hpure, #Hroot, #Hha, Hshr, HΦ⟩
  obtain ⟨rfl, hlook, hnotShr⟩ := hpure
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (ltwp_shr_deref_shr_load hlook hnotShr) $$ Hroot Hha Hshr HΦ

end PlaceRules

/-! ## Section 3: `HasValConcretizes` / `ownVal` Helpers & Operand Rules (`toRuntimeOperand`) -/

section OperandRules

variable {hlc : HasLC} {GF : BundledGFunctors} [B : LLBCGS hlc GF]
variable {s : Stuckness} {E : CoPset} {Φ : PL.Iris.RtVal → IProp GF}

local instance instInvGS_op : InvGS_gen hlc GF := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
local instance instGhostMapG_op : GhostMapG GF RtLoc LLBC.Val RtStateF := B.loc_pre

/-- Any location owned inside `LLBCThread γt` holds an LLBC-well-formed value (`v.isLLBC = true`). -/
theorem llbcThread_lookup_isLLBC {γt : ThreadId} {loc : RtLoc} {dq : DFrac} {v : Val} :
    ⊢@{IProp GF} LLBCThread γt -∗ (loc ↦llbc[γt]{dq} v) -∗
      ⌜v.isLLBC = Bool.true⌝ ∗ LLBCThread γt ∗ (loc ↦llbc[γt]{dq} v) := by
  unfold LLBCThread pointsToLoc
  iintro ⟨%Ω, %hwf, Hloc, Hcells, Hna⟩ Hpt
  icases ghost_map_lookup $$ Hloc Hpt with %hget
  isplit; · ipureintro; exact hwf loc v hget
  iframe Hpt
  iexists Ω; iframe Hloc Hcells Hna; ipureintro; exact hwf

/-- Generalized form of `ownValCellsNoAddr_of_hasValConcretizes` over `CopyVal v v'`. -/
theorem ownValCellsNoAddr_of_hasValConcretizes_gen {γt : ThreadId} {v v' : Val} {vs : PL.PLVal}
    (hcopy : CopyVal v v') :
    HasValConcretizes v' vs ⊢@{IProp GF} ownValCellsNoAddr γt v' := by
  induction hcopy generalizing vs with
  | scalar _ | sharedBorrow _ | rawPtr _ _ =>
    dsimp only [ownValCellsNoAddr]; iintro _; itrivial
  | ptr _ =>
    dsimp only [HasValConcretizes, ownValCellsNoAddr]; iintro $
  | sharedLoan _ ih | loc _ ih =>
    exact ih
  | sumLeft _ ih | sumRight _ ih =>
    dsimp only [HasValConcretizes, ownValCellsNoAddr]
    iintro ⟨%vs₀, %pad, _, H₀⟩
    iapply ih $$ H₀
  | pair _ _ ih₀ ih₁ =>
    dsimp only [HasValConcretizes, ownValCellsNoAddr]
    iintro ⟨%vs₀, %vs₁, _, H₀, H₁⟩
    isplitl [H₀]
    · iapply ih₀ $$ H₀
    · iapply ih₁ $$ H₁

/-- Recover `ownValCellsNoAddr` from `HasValConcretizes v vs` for any self-copyable pure `LLBC` value. -/
theorem ownValCellsNoAddr_of_hasValConcretizes {γt : ThreadId} {v : Val} {vs : PL.PLVal}
    (_hv : v.isLLBC = Bool.true) (hcopy : CopyVal v v) :
    HasValConcretizes v vs ⊢@{IProp GF} ownValCellsNoAddr γt v :=
  ownValCellsNoAddr_of_hasValConcretizes_gen hcopy

/-- Recover `ownVal γt v vs` from `HasValConcretizes v vs` for any self-copyable value `v`. -/
theorem ownVal_of_hasValConcretizes {γt : ThreadId} {v : Val} {vs : PL.PLVal}
    (hcopy : CopyVal v v) :
    HasValConcretizes v vs ⊢@{IProp GF} ownVal γt v vs := by
  unfold ownVal
  iintro #Hvc
  iframe Hvc
  iapply ownValCellsNoAddr_of_hasValConcretizes_gen hcopy $$ Hvc

/-- Recover `ownValCellsNoAddr γt v'` from `emp` for any `CopyVal v v'` from a pure `LLBC` value. -/
theorem ownValCellsNoAddr_of_copyVal {γt : ThreadId} {v v' : Val}
    (hv : v.isLLBC = Bool.true) (hcopy : CopyVal v v') :
    ⊢@{IProp GF} ownValCellsNoAddr γt v' := by
  induction hcopy with
  | scalar _ | sharedBorrow _ | rawPtr _ _ =>
    dsimp only [ownValCellsNoAddr]; itrivial
  | ptr _ | loc _ _ => simp [Val.isLLBC] at hv
  | sharedLoan _ ih | sumLeft _ ih | sumRight _ ih => exact ih hv
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.isLLBC, Bool.and_eq_true] at hv
    dsimp only [ownValCellsNoAddr]
    isplitl
    · exact ih₀ hv.1
    · exact ih₁ hv.2

/-- Literals have trivial `ownValCellsNoAddr` ownership. -/
theorem ownValCellsNoAddr_of_lit {γt : ThreadId} {l : Lit} :
    ⊢@{IProp GF} ownValCellsNoAddr γt (.lit l) := by
  dsimp only [ownValCellsNoAddr]; itrivial

/-- Literal operand evaluation (`TWP`): `.lit l` evaluates to `.val [.lit (PL.compileLit l)]`. -/
theorem twp_operand_lit {env : PL.Iris.VarEnv} {l : Lit} :
    (HasValConcretizes (.lit l) [.lit (PL.compileLit l)] -∗
      Φ (.val [.lit (PL.compileLit l)])) ⊢
      WP (toRuntimeOperand env (.lit l)) @ s; E [{ Φ }] := by
  simp only [toRuntimeOperand_lit]
  iintro HΦ
  iapply PL.Iris.twp_val
  iapply HΦ
  dsimp only [HasValConcretizes]; ipureintro; rfl

/-- Literal operand evaluation (`LTWP`). -/
theorem ltwp_operand_lit {γt : ThreadId} {env : PL.Iris.VarEnv} {l : Lit} :
    (HasValConcretizes (.lit l) [.lit (PL.compileLit l)] -∗
      Φ (.val [.lit (PL.compileLit l)])) ⊢
      LTWP γt (toRuntimeOperand env (.lit l)) s E Φ :=
  twp_operand_lit.trans ltwp_of_twp

/-- Copy-operand load step (`LTWP`) on `loc ↦llbc[γt]{dq} v_loc` (when `u` contains no `.loanShr`),
    using 2-step `PL.Iris.twp_load` with `LLBCThread γt` linearly checked out/in across the load. -/
theorem ltwp_operand_copy_load {γt : ThreadId} {loc : RtLoc} {dq : DFrac} {v_loc u v_copy : Val}
    {vh : ValHole} {a : PL.Addr} {sz : Nat}
    (hlook : v_loc.lookup vh = some u)
    (hcopy : CopyVal u v_copy)
    (hsz : u.sizeof = sz)
    (hnoShr : u.hasNoLoanShr = Bool.true := by rfl)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    HasHoleAddr loc v_loc vh a -∗
    (loc ↦llbc[γt]{dq} v_loc) -∗
    (∀ vs,
      ⌜vs.length = sz⌝ -∗
      (loc ↦llbc[γt]{dq} v_loc) -∗
      HasValConcretizes v_copy vs -∗
      Φ (.val vs)) -∗
    LTWP γt (PL.Iris.Expr.load (.val (.val [.ptr a])) sz) s E Φ := by
  unfold LTWP LLBCThread pointsToLoc
  iintro #Hha Hloc_pt HΦ ⟨%Ω, %hwf, Hloc, Hcells, Hna⟩
  icases ghost_map_lookup $$ Hloc Hloc_pt with %hget
  icases ownStateCells_valCellsOpt_lookup_acc hget $$ Hcells with ⟨Hsz, Hv, Hclose_s⟩
  icases ownValCellsOpt_lookup_self_acc vh hlook hnotShr $$ Hha Hv with ⟨Hu, Hclose_v⟩
  icases ownValCells_copy_acc hcopy hnoShr $$ Hu with ⟨⟨%vs, %hlen, #Hvc, Hsl, Hclose_u⟩, _⟩
  have hlen_sz : vs.length = sz := hlen.trans hsz
  iapply (PL.Iris.twp_load hlen_sz (by
    intro hnil; rw [hnil, List.length_nil] at hlen; have := u.sizeof_pos; omega)) $$ Hsl
  iintro Hsl
  isplitr [Hloc_pt HΦ]
  · iexists Ω
    iframe Hloc Hna
    isplit; · ipureintro; exact hwf
    · iapply Hclose_s $$ Hsz
      iapply Hclose_v
      iapply Hclose_u $$ Hsl
  · iapply HΦ $$ [//] Hloc_pt Hvc

/-- Copy operand evaluation (`LTWP`, arbitrary mask `E`): `.copy p` loads the slice at `p`
    without modifying `loc ↦llbc[γt]{dq} v_loc`. -/
theorem ltwp_operand_copy {γt : ThreadId} {env : PL.Iris.VarEnv} {p : Place} :
    LTWP γt (toRuntimePlace env p) s E (fun w =>
      iprop(∃ (a : PL.Addr) (loc : RtLoc) (dq : DFrac) (v_loc u v_copy : Val) (vh : ValHole),
        ⌜w = .val [.ptr a] ∧ v_loc.lookup vh = some u ∧ CopyVal u v_copy ∧
          u.sizeof = p.ty.sizeof ∧ u.hasNoLoanShr = Bool.true ∧
          vh.insideSharedValue = Bool.false⌝ ∗
        HasHoleAddr loc v_loc vh a ∗
        (loc ↦llbc[γt]{dq} v_loc) ∗
        (∀ vs,
          ⌜vs.length = p.ty.sizeof⌝ -∗
          (loc ↦llbc[γt]{dq} v_loc) -∗
          HasValConcretizes v_copy vs -∗
          Φ (.val vs)))) ⊢
    LTWP γt (toRuntimeOperand env (.copy p)) s E Φ := by
  simp only [toRuntimeOperand_copy]
  rw [← show (PL.Iris.EctxItem.load p.ty.sizeof).fillItem (toRuntimePlace env p) =
    .load (toRuntimePlace env p) p.ty.sizeof from rfl]
  iintro Hp
  iapply (ltwp_bind_fillItem (.load p.ty.sizeof))
  iapply ltwp_wand $$ Hp
  iintro %w ⟨%a, %loc, %dq, %v_loc, %u, %v_copy, %vh, %hpure, #Hha, Hloc_pt, HΦ⟩
  obtain ⟨rfl, hlook, hcopy, hsz, hnoShr, hnotShr⟩ := hpure
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (ltwp_operand_copy_load hlook hcopy hsz hnoShr hnotShr) $$ Hha Hloc_pt HΦ

theorem _root_.LeanDev.LLBC.CopyVal.to_stripShrLoans {v v' : Val} (h : CopyVal v v') :
    CopyVal v.stripShrLoans v' := by
  induction h with
  | scalar l => exact .scalar l
  | sharedBorrow ℓ => exact .sharedBorrow ℓ
  | ptr ℓ => exact .ptr ℓ
  | rawPtr bi off => exact .rawPtr bi off
  | sharedLoan _ ih => exact ih
  | loc _ ih => exact .loc ih
  | sumLeft _ ih => exact .sumLeft ih
  | sumRight _ ih => exact .sumRight ih
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁

/-- Fractional slice accessor on `shrValCells γt q a v` for any copyable `.loanShr`-free value `v`. -/
theorem shrValCells_copy_acc {γt : ThreadId} {q : Qp} {a : PL.Addr} {v v' : Val}
    (hcopy : CopyVal v v')
    (hnoShr : v.hasNoLoanShr = Bool.true := by rfl) :
    shrValCells γt q a v ⊢@{IProp GF}
      ∃ vs, ⌜vs.length = v.sizeof⌝ ∗
        HasValConcretizes v' vs ∗
        (a ↦slice{.own q} vs) ∗
        ((a ↦slice{.own q} vs) -∗ shrValCells γt q a v) := by
  induction hcopy generalizing a with
  | scalar l =>
    dsimp only [shrValCells, HasValConcretizes]
    iintro Hc
    iexists [.lit (PL.compileLit l)]
    rw [(PL.Iris.pointsToSlice_singleton a (.own q) (.lit (PL.compileLit l))).to_eq]
    iframe Hc
    isplit; · ipureintro; rfl
    isplit; · ipureintro; rfl
    iintro Hc; iexact Hc
  | rawPtr bi off =>
    dsimp only [shrValCells, HasValConcretizes]
    iintro Hc
    iexists [.ptr ⟨bi, off⟩]
    rw [(PL.Iris.pointsToSlice_singleton a (.own q) (.ptr ⟨bi, off⟩)).to_eq]
    iframe Hc
    isplit; · ipureintro; rfl
    isplit; · ipureintro; rfl
    iintro Hc; iexact Hc
  | sharedBorrow ℓ =>
    dsimp only [shrValCells, HasValConcretizes]
    iintro ⟨%a', #Htok, Hptr⟩
    iexists [.ptr a']
    rw [(PL.Iris.pointsToSlice_singleton a (.own q) (.ptr a')).to_eq]
    iframe Hptr
    isplit; · ipureintro; rfl
    isplit; · iexists a'; iframe Htok; ipureintro; rfl
    iintro Hptr; iexists a'; iframe Htok Hptr
  | ptr ℓ | loc _ _ =>
    dsimp only [shrValCells]
    iintro Hfalse; iexfalso; iexact Hfalse
  | sharedLoan _ _ =>
    simp [Val.hasNoLoanShr] at hnoShr
  | @sumLeft v₀ v₀' τ₁ hcopy₀ ih =>
    simp only [Val.hasNoLoanShr] at hnoShr
    dsimp only [shrValCells, HasValConcretizes]
    iintro ⟨Htag, Hv, %pad, %hpad, Hpad⟩
    icases ih hnoShr (a := a.shift 1) $$ Hv with ⟨%vs₀, %hlen₀, #Hvc₀, Hsl₀, Hclose⟩
    have hsz₀ : v₀'.sizeof = v₀.sizeof := hcopy₀.sizeof_eq
    iexists (.false :: (vs₀ ++ pad))
    rw [PL.Iris.pointsToSlice_cons, (PL.Iris.pointsToSlice_append (a.shift 1) (.own q) vs₀ pad).to_eq,
        hlen₀, PL.Addr.shift_shift]
    iframe Htag Hsl₀ Hpad
    isplit; · ipureintro; simp only [List.length_cons, List.length_append, hlen₀, hpad, Val.sizeof]; omega
    isplit; · iexists vs₀, pad; iframe Hvc₀; ipureintro; exact ⟨rfl, by rw [hsz₀, hpad]⟩
    iintro ⟨Htag, Hsl₀, Hpad⟩
    iframe Htag
    isplitl [Hclose Hsl₀]
    · iapply Hclose $$ Hsl₀
    · iexists pad; iframe Hpad; ipureintro; exact hpad
  | @sumRight v₀ v₀' τ₀ hcopy₀ ih =>
    simp only [Val.hasNoLoanShr] at hnoShr
    dsimp only [shrValCells, HasValConcretizes]
    iintro ⟨Htag, Hv, %pad, %hpad, Hpad⟩
    icases ih hnoShr (a := a.shift 1) $$ Hv with ⟨%vs₀, %hlen₀, #Hvc₀, Hsl₀, Hclose⟩
    have hsz₀ : v₀'.sizeof = v₀.sizeof := hcopy₀.sizeof_eq
    iexists (.true :: (vs₀ ++ pad))
    rw [PL.Iris.pointsToSlice_cons, (PL.Iris.pointsToSlice_append (a.shift 1) (.own q) vs₀ pad).to_eq,
        hlen₀, PL.Addr.shift_shift]
    iframe Htag Hsl₀ Hpad
    isplit; · ipureintro; simp only [List.length_cons, List.length_append, hlen₀, hpad, Val.sizeof]; omega
    isplit; · iexists vs₀, pad; iframe Hvc₀; ipureintro; exact ⟨rfl, by rw [hsz₀, hpad]⟩
    iintro ⟨Htag, Hsl₀, Hpad⟩
    iframe Htag
    isplitl [Hclose Hsl₀]
    · iapply Hclose $$ Hsl₀
    · iexists pad; iframe Hpad; ipureintro; exact hpad
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.hasNoLoanShr, Bool.and_eq_true] at hnoShr
    dsimp only [shrValCells, Val.sizeof, HasValConcretizes]
    iintro ⟨Hv₀, Hv₁⟩
    icases ih₀ hnoShr.1 $$ Hv₀ with ⟨%vs₀, %hlen₀, #Hvc₀, Hsl₀, Hclose₀⟩
    icases ih₁ hnoShr.2 $$ Hv₁ with ⟨%vs₁, %hlen₁, #Hvc₁, Hsl₁, Hclose₁⟩
    iexists (vs₀ ++ vs₁)
    rw [(PL.Iris.pointsToSlice_append a (.own q) vs₀ vs₁).to_eq, hlen₀]
    iframe Hsl₀ Hsl₁
    isplit; · ipureintro; simp [hlen₀, hlen₁]
    isplit; · iexists vs₀, vs₁; iframe Hvc₀ Hvc₁; ipureintro; rfl
    iintro ⟨Hsl₀, Hsl₁⟩
    isplitl [Hclose₀ Hsl₀]
    · iapply Hclose₀ $$ Hsl₀
    · iapply Hclose₁ $$ Hsl₁

/-- Fractional copy-load step directly on `shrValCells γt q a_root v_root` (`TWP`). -/
theorem twp_shrValCells_copy_load {γt : ThreadId} {q : Qp} {a_root a : PL.Addr}
    {v_root u v_copy : Val} {vh : ValHole} {sz : Nat}
    (hlook : v_root.lookup vh = some u)
    (hcopy : CopyVal u v_copy)
    (hsz : u.sizeof = sz)
    (hnoShr : u.hasNoLoanShr = Bool.true := by rfl)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    HasShrHoleAddr a_root v_root vh a -∗
    shrValCells γt q a_root v_root -∗
    (∀ vs,
      ⌜vs.length = sz⌝ -∗
      shrValCells γt q a_root v_root -∗
      HasValConcretizes v_copy vs -∗
      Φ (.val vs)) -∗
    WP (PL.Iris.Expr.load (.val (.val [.ptr a])) sz) @ s; E [{ Φ }] := by
  iintro #Hha Hcells HΦ
  icases shrValCells_lookup_self_acc_at vh hlook hnotShr $$ Hha Hcells with ⟨Hu, Hclose_v⟩
  icases shrValCells_copy_acc hcopy hnoShr $$ Hu with ⟨%vs, %hlen, #Hvc, Hsl, Hclose_u⟩
  have hlen_sz : vs.length = sz := hlen.trans hsz
  have hne : vs ≠ [] := by
    intro hnil; rw [hnil, List.length_nil] at hlen; have := u.sizeof_pos; omega
  iapply (PL.Iris.twp_load hlen_sz hne) $$ Hsl
  iintro Hsl
  iapply HΦ $$ [//] [Hclose_v Hclose_u Hsl] Hvc
  iapply Hclose_v; iapply Hclose_u $$ Hsl

/-- Fractional copy-load step on a detached shared loan `ℓ ↦shr[γt]{q} v_root` (`TWP`, arbitrary mask `E`). -/
theorem twp_shr_copy_load {γt : ThreadId} {q : Qp} {ℓ : Loan} {a_root a : PL.Addr}
    {v_root u v_copy : Val} {vh : ValHole} {sz : Nat}
    (hlook : v_root.lookup vh = some u)
    (hcopy : CopyVal u v_copy)
    (hsz : u.sizeof = sz)
    (hnoShr : u.hasNoLoanShr = Bool.true := by rfl)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    (ℓ ↦addr a_root) -∗
    HasShrHoleAddr a_root v_root vh a -∗
    (ℓ ↦shr[γt]{q} v_root) -∗
    (∀ vs,
      ⌜vs.length = sz⌝ -∗
      (ℓ ↦shr[γt]{q} v_root) -∗
      HasValConcretizes v_copy vs -∗
      Φ (.val vs)) -∗
    WP (PL.Iris.Expr.load (.val (.val [.ptr a])) sz) @ s; E [{ Φ }] := by
  iintro #Htok #Hha Hshr HΦ
  icases (shrLoanTok_addr_equiv (a := a_root)).mp $$ [Hshr] with ⟨_, Hcells⟩
  · iframe Htok Hshr
  iapply (twp_shrValCells_copy_load hlook hcopy hsz hnoShr hnotShr) $$ Hha Hcells
  iintro %vs %hlen Hcells #Hvc
  iapply HΦ $$ [//] [Hcells] Hvc
  unfold shrLoanTok; iexists a_root; iframe Htok Hcells

/-- Fractional copy-load step on a detached shared loan `ℓ ↦shr[γt]{q} v_root` (`LTWP`). -/
theorem ltwp_shr_copy_load {γt : ThreadId} {q : Qp} {ℓ : Loan} {a_root a : PL.Addr}
    {v_root u v_copy : Val} {vh : ValHole} {sz : Nat}
    (hlook : v_root.lookup vh = some u)
    (hcopy : CopyVal u v_copy)
    (hsz : u.sizeof = sz)
    (hnoShr : u.hasNoLoanShr = Bool.true := by rfl)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    (ℓ ↦addr a_root) -∗
    HasShrHoleAddr a_root v_root vh a -∗
    (ℓ ↦shr[γt]{q} v_root) -∗
    (∀ vs,
      ⌜vs.length = sz⌝ -∗
      (ℓ ↦shr[γt]{q} v_root) -∗
      HasValConcretizes v_copy vs -∗
      Φ (.val vs)) -∗
    LTWP γt (PL.Iris.Expr.load (.val (.val [.ptr a])) sz) s E Φ := by
  unfold LTWP
  iintro #Htok #Hha Hshr HΦ Hth
  iapply (twp_shr_copy_load hlook hcopy hsz hnoShr hnotShr) $$ Htok Hha Hshr
  iintro %vs %hlen Hshr' #Hvc
  iframe Hth
  iapply HΦ $$ [//] Hshr' Hvc

/-- Copy operand evaluation (`TWP`) through a detached fractional shared loan `ℓ ↦shr[γt]{q} v_root`. -/
theorem twp_shr_operand_copy {γt : ThreadId} {env : PL.Iris.VarEnv} {p : Place} :
    WP (toRuntimePlace env p) @ s; E [{ w,
      ∃ (a a_root : PL.Addr) (q : Qp) (ℓ : Loan) (v_root u v_copy : Val) (vh : ValHole),
        ⌜w = .val [.ptr a] ∧ v_root.lookup vh = some u ∧ CopyVal u v_copy ∧
          u.sizeof = p.ty.sizeof ∧ u.hasNoLoanShr = Bool.true ∧
          vh.insideSharedValue = Bool.false⌝ ∗
        (ℓ ↦addr a_root) ∗
        HasShrHoleAddr a_root v_root vh a ∗
        (ℓ ↦shr[γt]{q} v_root) ∗
        (∀ vs,
          ⌜vs.length = p.ty.sizeof⌝ -∗
          (ℓ ↦shr[γt]{q} v_root) -∗
          HasValConcretizes v_copy vs -∗
          Φ (.val vs)) }] ⊢
    WP (toRuntimeOperand env (.copy p)) @ s; E [{ Φ }] := by
  simp only [toRuntimeOperand_copy]
  rw [← show (PL.Iris.EctxItem.load p.ty.sizeof).fillItem (toRuntimePlace env p) =
    .load (toRuntimePlace env p) p.ty.sizeof from rfl]
  iintro Hp
  iapply (PL.Iris.twp_bind_fillItem (.load p.ty.sizeof))
  iapply twp.wand $$ Hp
  iintro %w ⟨%a, %a_root, %q, %ℓ, %v_root, %u, %v_copy, %vh, %hpure, #Htok, #Hha, Hshr, HΦ⟩
  obtain ⟨rfl, hlook, hcopy, hsz, hnoShr, hnotShr⟩ := hpure
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (twp_shr_copy_load hlook hcopy hsz hnoShr hnotShr) $$ Htok Hha Hshr HΦ

/-- Copy operand evaluation (`LTWP`) through a detached fractional shared loan `ℓ ↦shr[γt]{q} v_root`. -/
theorem ltwp_shr_operand_copy {γt : ThreadId} {env : PL.Iris.VarEnv} {p : Place} :
    LTWP γt (toRuntimePlace env p) s E (fun w =>
      iprop(∃ (a a_root : PL.Addr) (q : Qp) (ℓ : Loan) (v_root u v_copy : Val) (vh : ValHole),
        ⌜w = .val [.ptr a] ∧ v_root.lookup vh = some u ∧ CopyVal u v_copy ∧
          u.sizeof = p.ty.sizeof ∧ u.hasNoLoanShr = Bool.true ∧
          vh.insideSharedValue = Bool.false⌝ ∗
        (ℓ ↦addr a_root) ∗
        HasShrHoleAddr a_root v_root vh a ∗
        (ℓ ↦shr[γt]{q} v_root) ∗
        (∀ vs,
          ⌜vs.length = p.ty.sizeof⌝ -∗
          (ℓ ↦shr[γt]{q} v_root) -∗
          HasValConcretizes v_copy vs -∗
          Φ (.val vs)))) ⊢
    LTWP γt (toRuntimeOperand env (.copy p)) s E Φ := by
  simp only [toRuntimeOperand_copy]
  rw [← show (PL.Iris.EctxItem.load p.ty.sizeof).fillItem (toRuntimePlace env p) =
    .load (toRuntimePlace env p) p.ty.sizeof from rfl]
  iintro Hp
  iapply (ltwp_bind_fillItem (.load p.ty.sizeof))
  iapply ltwp_wand $$ Hp
  iintro %w ⟨%a, %a_root, %q, %ℓ, %v_root, %u, %v_copy, %vh, %hpure, #Htok, #Hha, Hshr, HΦ⟩
  obtain ⟨rfl, hlook, hcopy, hsz, hnoShr, hnotShr⟩ := hpure
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (ltwp_shr_copy_load hlook hcopy hsz hnoShr hnotShr) $$ Htok Hha Hshr HΦ

private def listMaxAnon : List (RtLoc × Val) → Unnamed
  | [] => 0
  | (.anon u, _) :: xs => max (u + 1) (listMaxAnon xs)
  | (.block _, _) :: xs => listMaxAnon xs

private theorem anon_lt_listMaxAnon {xs : List (RtLoc × Val)} {u : Unnamed} {v : Val}
    (hmem : (RtLoc.anon u, v) ∈ xs) :
    u < listMaxAnon xs := by
  induction xs with
  | nil => nomatch hmem
  | cons hd tl ih =>
    rcases hd with ⟨loc, w⟩
    rcases List.mem_cons.mp hmem with heq | htl
    · injection heq with hloc _
      cases hloc
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self u) (Nat.le_max_left _ _)
    · cases loc with
      | anon u' => exact Nat.lt_of_lt_of_le (ih htl) (Nat.le_max_right _ _)
      | block _ => exact ih htl

/-- Deterministic fresh anonymous location identifier for `Ω : RtStateLLBC`. -/
def _root_.LeanDev.LLBC.Iris.RtStateLLBC.freshAnon (Ω : RtStateLLBC) : Unnamed :=
  listMaxAnon (Iris.Std.FiniteMap.toList (M := RtStateF) Ω)

theorem _root_.LeanDev.LLBC.Iris.RtStateLLBC.get?_freshAnon (Ω : RtStateLLBC) :
    Ω (.anon Ω.freshAnon) = none := by
  cases h : Ω (.anon Ω.freshAnon) with
  | none => rfl
  | some v =>
    have hmem := (Iris.Std.LawfulFiniteMap.toList_get (M := RtStateF) (m := Ω)
      (k := .anon Ω.freshAnon) (v := v)).mpr h
    exact False.elim (Nat.lt_irrefl _ (anon_lt_listMaxAnon hmem))

/-- Move-operand load step (`LTWP`, 2-step `PL` load, arbitrary mask `E`):
    replaces `u` at `vh` with `.bot τ` and moves `u` to a fresh anonymous location `u_anon ↦anon[γt] u`. -/
theorem ltwp_operand_move_load {γt : ThreadId} {loc : RtLoc} {v_loc v_loc' u : Val}
    {vh : ValHole} {a : PL.Addr} {τ : Ty}
    (hlook : v_loc.lookup vh = some u)
    (hloan : u.hasOuterLoan = Bool.false)
    (hupd : v_loc.update vh (.bot τ) = some v_loc')
    (hsz : u.sizeof = τ.sizeof)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    HasHoleAddr loc v_loc vh a -∗
    (loc ↦llbc[γt] v_loc) -∗
    (∀ vs u_anon,
      ⌜vs.length = τ.sizeof⌝ -∗
      (loc ↦llbc[γt] v_loc') -∗
      (u_anon ↦anon[γt] u) -∗
      HasValConcretizes u vs -∗
      Φ (.val vs)) -∗
    LTWP γt (PL.Iris.Expr.load (.val (.val [.ptr a])) τ.sizeof) s E Φ := by
  unfold LTWP LLBCThread pointsToLoc pointsToAnon
  iintro #Hha Hloc_pt HΦ ⟨%Ω, %hwf, Hloc, Hcells, Hna⟩
  icases ghost_map_lookup $$ Hloc Hloc_pt with %hget
  have hisLLBC_loc : v_loc.isLLBC = Bool.true := hwf loc v_loc hget
  have hisLLBC_u : u.isLLBC = Bool.true := Val.lookup_isLLBC hisLLBC_loc hlook
  have hisLLBC_loc' : v_loc'.isLLBC = Bool.true := Val.update_isLLBC hisLLBC_loc rfl hupd
  have hsz_loc' : v_loc'.sizeof = v_loc.sizeof :=
    Val.update_sizeof_eq hlook hupd (by simp [Val.sizeof, hsz])
  have hcells_acc := ownStateCells_insert_acc (GF := GF) (γt := γt) hget
  unfold locCells at hcells_acc
  icases hcells_acc $$ Hcells with ⟨⟨Hsz_tok, Hv⟩, Hclose_s⟩
  icases ownValCellsOpt_lookup_addr_acc vh hlook hnotShr $$ Hha Hv with ⟨Hu, Hclose_v⟩
  icases valCells_split_concretizes hloan $$ Hu with ⟨⟨%vs, #Hvc, Hsl⟩, Hno⟩
  icases HasValConcretizes.length_eq $$ Hvc with %hlen_u
  icases HasValConcretizes.ne_nil $$ Hvc with %hne
  have hlen_sz : vs.length = τ.sizeof := hlen_u.trans hsz
  iapply twp.twp_fupd
  iapply (PL.Iris.twp_load hlen_sz hne) $$ Hsl
  iintro Hsl
  let u_anon := Ω.freshAnon
  have hfresh : Ω (.anon u_anon) = none := Ω.get?_freshAnon
  have hne_loc : (RtLoc.anon u_anon) ≠ loc := by
    rintro heq; have hget' : Ω (.anon u_anon) = some v_loc := heq ▸ hget
    rw [hfresh] at hget'; cases hget'
  have hfresh' : (Ω.set loc v_loc') (.anon u_anon) = none := by
    rw [RtStateLLBC.set_ne _ _ hne_loc, hfresh]
  imod (ghost_map_update v_loc') $$ Hloc Hloc_pt with ⟨Hloc₁, Hloc_pt'⟩
  imod (ghost_map_insert (.anon u_anon) u hfresh') $$ Hloc₁ with ⟨Hloc₂, Hanon_pt⟩
  imodintro
  isplitr [Hloc_pt' Hanon_pt HΦ]
  · iexists ((Ω.set loc v_loc').set (.anon u_anon) u)
    iframe Hna
    isplit; · ipureintro; exact RtStateWF.update_loc₂ hwf hisLLBC_loc' hisLLBC_u
    isplitl [Hloc₂]
    · dsimp only [RtStateLLBC.set]; iexact Hloc₂
    · iapply (ownStateCells_insert hfresh').mpr
      isplitl [Hno]
      · unfold locCells locSizeTok RtLoc.toAddr? ownValCellsOpt
        isplit; · ipureintro; trivial
        · iexact Hno
      · iapply Hclose_s $$ %v_loc'
        rw [hsz_loc']
        iframe Hsz_tok
        iapply Hclose_v $$ %(.bot τ) %v_loc' []
        · ipureintro; exact ⟨by simp [Val.sizeof, hsz], hupd⟩
        · dsimp only [ownValCells]; iexists vs; iframe Hsl; ipureintro; exact hlen_sz
  · have hanon_ent : (γt.locName ↪◯MAP[RtLoc.anon u_anon] u) ⊢@{IProp GF}
        (RtLoc.anon u_anon ↦llbc[γt] u) := .refl _
    icases hanon_ent $$ Hanon_pt with Hanon_pt'
    iapply HΦ $$ %vs %u_anon [//] Hloc_pt' Hanon_pt' Hvc

/-- Move operand evaluation (`LTWP`, arbitrary mask `E`): `.move p` replaces `u` at `p` with
    `.bot p.ty` and moves `u` into a fresh anonymous location `u_anon ↦anon[γt] u`. -/
theorem ltwp_operand_move {γt : ThreadId} {env : PL.Iris.VarEnv} {p : Place} :
    LTWP γt (toRuntimePlace env p) s E (fun w =>
      iprop(∃ (a : PL.Addr) (loc : RtLoc) (v_loc v_loc' u : Val) (vh : ValHole),
        ⌜w = .val [.ptr a] ∧ v_loc.lookup vh = some u ∧ u.hasOuterLoan = Bool.false ∧
          v_loc.update vh (.bot p.ty) = some v_loc' ∧ u.sizeof = p.ty.sizeof ∧
          vh.insideSharedValue = Bool.false⌝ ∗
        HasHoleAddr loc v_loc vh a ∗
        (loc ↦llbc[γt] v_loc) ∗
        (∀ vs u_anon,
          ⌜vs.length = p.ty.sizeof⌝ -∗
          (loc ↦llbc[γt] v_loc') -∗
          (u_anon ↦anon[γt] u) -∗
          HasValConcretizes u vs -∗
          Φ (.val vs)))) ⊢
    LTWP γt (toRuntimeOperand env (.move p)) s E Φ := by
  simp only [toRuntimeOperand_move]
  rw [← show (PL.Iris.EctxItem.load p.ty.sizeof).fillItem (toRuntimePlace env p) =
    .load (toRuntimePlace env p) p.ty.sizeof from rfl]
  iintro Hp
  iapply (ltwp_bind_fillItem (.load p.ty.sizeof))
  iapply ltwp_wand $$ Hp
  iintro %w ⟨%a, %loc, %v_loc, %v_loc', %u, %vh, %hpure, #Hha, Hloc_pt, HΦ⟩
  obtain ⟨rfl, hlook, hloan, hupd, hsz, hnotShr⟩ := hpure
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (ltwp_operand_move_load hlook hloan hupd hsz hnotShr) $$ Hha Hloc_pt HΦ

/-- Left sum constructor operand (`TWP`): `.left op τ₁` evaluates `op` to some `vs₀`
    (concretizing some `v` of the right size) and pads with `.bot`. -/
theorem twp_operand_left {env : PL.Iris.VarEnv} {op : Operand} {τ₁ : Ty} :
    WP (toRuntimeOperand env op) @ s; E [{ w,
      ∃ (v : Val) (vs₀ : PL.PLVal),
        ⌜w = .val vs₀ ∧ v.sizeof = (PL.compileOperand op).sizeof⌝ ∗
        HasValConcretizes v vs₀ ∗
        (HasValConcretizes (.left v τ₁) (.false :: (vs₀ ++ (PL.compileOperand op).sumPad τ₁.sizeof)) -∗
          Φ (.val (.false :: (vs₀ ++ (PL.compileOperand op).sumPad τ₁.sizeof)))) }] ⊢
      WP (toRuntimeOperand env (.left op τ₁)) @ s; E [{ Φ }] := by
  simp only [toRuntimeOperand_left]
  let pad := (PL.compileOperand op).sumPad τ₁.sizeof
  rw [← show (PL.Iris.EctxItem.splatR [.false]).fillItem
        (.splat (toRuntimeOperand env op) (.val (.val pad))) =
      .splat (.val (.val [.false])) (.splat (toRuntimeOperand env op) (.val (.val pad))) from rfl]
  iintro Hop
  iapply (PL.Iris.twp_bind_fillItem (.splatR [.false]))
  rw [← show (PL.Iris.EctxItem.splatL (.val (.val pad))).fillItem (toRuntimeOperand env op) =
      .splat (toRuntimeOperand env op) (.val (.val pad)) from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.splatL (.val (.val pad))))
  iapply twp.wand $$ Hop
  iintro %w ⟨%v, %vs₀, %hpure, #Hvc, HΦ⟩
  obtain ⟨rfl, hsz⟩ := hpure
  have hpad : pad.length = τ₁.sizeof - v.sizeof := by
    simp only [pad, PL.Operand.sumPad, List.length_replicate, ← hsz]
    omega
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.twp_splat
  iapply PL.Iris.twp_splat
  dsimp only [List.cons_append, List.nil_append]
  iapply HΦ
  dsimp only [HasValConcretizes]
  iexists vs₀, pad
  iframe Hvc
  ipureintro; exact ⟨rfl, hpad⟩

/-- Left sum constructor operand (`LTWP`). -/
theorem ltwp_operand_left {γt : ThreadId} {env : PL.Iris.VarEnv} {op : Operand} {τ₁ : Ty} :
    LTWP γt (toRuntimeOperand env op) s E (fun w =>
      iprop(∃ (v : Val) (vs₀ : PL.PLVal),
        ⌜w = .val vs₀ ∧ v.sizeof = (PL.compileOperand op).sizeof⌝ ∗
        HasValConcretizes v vs₀ ∗
        (HasValConcretizes (.left v τ₁) (.false :: (vs₀ ++ (PL.compileOperand op).sumPad τ₁.sizeof)) -∗
          Φ (.val (.false :: (vs₀ ++ (PL.compileOperand op).sumPad τ₁.sizeof)))))) ⊢
      LTWP γt (toRuntimeOperand env (.left op τ₁)) s E Φ := by
  unfold LTWP
  iintro Hop Hth
  iapply twp_operand_left
  iapply twp.wand $$ (Hop $$ Hth)
  iintro %w ⟨Hth, %v, %vs₀, %hp, #Hvc, HΦ⟩
  iexists v, vs₀
  isplit; · ipureintro; exact hp
  iframe Hvc
  iintro Hvc_left
  iframe Hth
  iapply HΦ $$ Hvc_left

/-- Right sum constructor operand (`TWP`): `.right op τ₀` evaluates `op` to some `vs₀`
    (concretizing some `v` of the right size) and pads with `.bot`. -/
theorem twp_operand_right {env : PL.Iris.VarEnv} {op : Operand} {τ₀ : Ty} :
    WP (toRuntimeOperand env op) @ s; E [{ w,
      ∃ (v : Val) (vs₀ : PL.PLVal),
        ⌜w = .val vs₀ ∧ v.sizeof = (PL.compileOperand op).sizeof⌝ ∗
        HasValConcretizes v vs₀ ∗
        (HasValConcretizes (.right v τ₀) (.true :: (vs₀ ++ (PL.compileOperand op).sumPad τ₀.sizeof)) -∗
          Φ (.val (.true :: (vs₀ ++ (PL.compileOperand op).sumPad τ₀.sizeof)))) }] ⊢
      WP (toRuntimeOperand env (.right op τ₀)) @ s; E [{ Φ }] := by
  simp only [toRuntimeOperand_right]
  let pad := (PL.compileOperand op).sumPad τ₀.sizeof
  rw [← show (PL.Iris.EctxItem.splatR [.true]).fillItem
        (.splat (toRuntimeOperand env op) (.val (.val pad))) =
      .splat (.val (.val [.true])) (.splat (toRuntimeOperand env op) (.val (.val pad))) from rfl]
  iintro Hop
  iapply (PL.Iris.twp_bind_fillItem (.splatR [.true]))
  rw [← show (PL.Iris.EctxItem.splatL (.val (.val pad))).fillItem (toRuntimeOperand env op) =
      .splat (toRuntimeOperand env op) (.val (.val pad)) from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.splatL (.val (.val pad))))
  iapply twp.wand $$ Hop
  iintro %w ⟨%v, %vs₀, %hpure, #Hvc, HΦ⟩
  obtain ⟨rfl, hsz⟩ := hpure
  have hpad : pad.length = τ₀.sizeof - v.sizeof := by
    simp only [pad, PL.Operand.sumPad, List.length_replicate, ← hsz]
    omega
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.twp_splat
  iapply PL.Iris.twp_splat
  dsimp only [List.cons_append, List.nil_append]
  iapply HΦ
  dsimp only [HasValConcretizes]
  iexists vs₀, pad
  iframe Hvc
  ipureintro; exact ⟨rfl, hpad⟩

/-- Right sum constructor operand (`LTWP`). -/
theorem ltwp_operand_right {γt : ThreadId} {env : PL.Iris.VarEnv} {op : Operand} {τ₀ : Ty} :
    LTWP γt (toRuntimeOperand env op) s E (fun w =>
      iprop(∃ (v : Val) (vs₀ : PL.PLVal),
        ⌜w = .val vs₀ ∧ v.sizeof = (PL.compileOperand op).sizeof⌝ ∗
        HasValConcretizes v vs₀ ∗
        (HasValConcretizes (.right v τ₀) (.true :: (vs₀ ++ (PL.compileOperand op).sumPad τ₀.sizeof)) -∗
          Φ (.val (.true :: (vs₀ ++ (PL.compileOperand op).sumPad τ₀.sizeof)))))) ⊢
      LTWP γt (toRuntimeOperand env (.right op τ₀)) s E Φ := by
  unfold LTWP
  iintro Hop Hth
  iapply twp_operand_right
  iapply twp.wand $$ (Hop $$ Hth)
  iintro %w ⟨Hth, %v, %vs₀, %hp, #Hvc, HΦ⟩
  iexists v, vs₀
  isplit; · ipureintro; exact hp
  iframe Hvc
  iintro Hvc_right
  iframe Hth
  iapply HΦ $$ Hvc_right

/-- Pair constructor operand (`TWP`): `.pair op₀ op₁` evaluates `op₀` and `op₁` left-to-right and concatenates. -/
theorem twp_operand_pair {env : PL.Iris.VarEnv} {op₀ op₁ : Operand} :
    WP (toRuntimeOperand env op₀) @ s; E [{ w₀,
      ∃ (v₀ : Val) (vs₀ : PL.PLVal), ⌜w₀ = .val vs₀⌝ ∗
        HasValConcretizes v₀ vs₀ ∗
        WP (toRuntimeOperand env op₁) @ s; E [{ w₁,
          ∃ (v₁ : Val) (vs₁ : PL.PLVal), ⌜w₁ = .val vs₁⌝ ∗
            HasValConcretizes v₁ vs₁ ∗
            (HasValConcretizes (.pair v₀ v₁) (vs₀ ++ vs₁) -∗
              Φ (.val (vs₀ ++ vs₁))) }] }] ⊢
      WP (toRuntimeOperand env (.pair op₀ op₁)) @ s; E [{ Φ }] := by
  simp only [toRuntimeOperand_pair]
  rw [← show (PL.Iris.EctxItem.splatL (toRuntimeOperand env op₁)).fillItem (toRuntimeOperand env op₀) =
      .splat (toRuntimeOperand env op₀) (toRuntimeOperand env op₁) from rfl]
  iintro Hop₀
  iapply (PL.Iris.twp_bind_fillItem (.splatL (toRuntimeOperand env op₁)))
  iapply twp.wand $$ Hop₀
  iintro %w₀ ⟨%v₀, %vs₀, %hw₀, #Hvc₀, Hop₁⟩
  subst hw₀
  dsimp only [PL.Iris.EctxItem.fillItem]
  rw [← show (PL.Iris.EctxItem.splatR vs₀).fillItem (toRuntimeOperand env op₁) =
      .splat (.val (.val vs₀)) (toRuntimeOperand env op₁) from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.splatR vs₀))
  iapply twp.wand $$ Hop₁
  iintro %w₁ ⟨%v₁, %vs₁, %hw₁, #Hvc₁, HΦ⟩
  subst hw₁
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.twp_splat
  iapply HΦ
  dsimp only [HasValConcretizes]
  iexists vs₀, vs₁
  iframe Hvc₀ Hvc₁
  ipureintro; rfl

/-- Pair constructor operand (`LTWP`). -/
theorem ltwp_operand_pair {γt : ThreadId} {env : PL.Iris.VarEnv} {op₀ op₁ : Operand} :
    LTWP γt (toRuntimeOperand env op₀) s E (fun w₀ =>
      iprop(∃ (v₀ : Val) (vs₀ : PL.PLVal), ⌜w₀ = .val vs₀⌝ ∗
        HasValConcretizes v₀ vs₀ ∗
        LTWP γt (toRuntimeOperand env op₁) s E (fun w₁ =>
          iprop(∃ (v₁ : Val) (vs₁ : PL.PLVal), ⌜w₁ = .val vs₁⌝ ∗
            HasValConcretizes v₁ vs₁ ∗
            (HasValConcretizes (.pair v₀ v₁) (vs₀ ++ vs₁) -∗
              Φ (.val (vs₀ ++ vs₁))))))) ⊢
      LTWP γt (toRuntimeOperand env (.pair op₀ op₁)) s E Φ := by
  unfold LTWP
  iintro Hop₀ Hth
  iapply twp_operand_pair
  iapply twp.wand $$ (Hop₀ $$ Hth)
  iintro %w₀ ⟨Hth, %v₀, %vs₀, %hw₀, #Hvc₀, Hop₁⟩
  iexists v₀, vs₀
  isplit; · ipureintro; exact hw₀
  iframe Hvc₀
  iapply twp.wand $$ (Hop₁ $$ Hth)
  iintro %w₁ ⟨Hth, %v₁, %vs₁, %hw₁, #Hvc₁, HΦ⟩
  iexists v₁, vs₁
  isplit; · ipureintro; exact hw₁
  iframe Hvc₁
  iintro Hvc_pair
  iframe Hth
  iapply HΦ $$ Hvc_pair

end OperandRules

/-! ## Section 4: Rvalue Proof Rules (`toRuntimeRval`) & Thread-Local Borrow Creation -/

section RvalRules

variable {hlc : HasLC} {GF : BundledGFunctors} [B : LLBCGS hlc GF]
variable {s : Stuckness} {E : CoPset} {Φ : PL.Iris.RtVal → IProp GF}

local instance instInvGS_rval : InvGS_gen hlc GF := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
local instance instGhostMapG_rval : GhostMapG GF RtLoc LLBC.Val RtStateF := B.loc_pre

/-- Operand coercion rvalue (`TWP`): `toRuntimeRval env (.op o) = toRuntimeOperand env o`. -/
theorem twp_rval_op {env : PL.Iris.VarEnv} {o : Operand} :
    WP (toRuntimeOperand env o) @ s; E [{ Φ }] ⊢
      WP (toRuntimeRval env (.op o)) @ s; E [{ Φ }] := by
  simp only [toRuntimeRval_op]; iintro $

/-- Operand coercion rvalue (`LTWP`). -/
theorem ltwp_rval_op {γt : ThreadId} {env : PL.Iris.VarEnv} {o : Operand} :
    LTWP γt (toRuntimeOperand env o) s E Φ ⊢
      LTWP γt (toRuntimeRval env (.op o)) s E Φ := by
  simp only [toRuntimeRval_op]; iintro $

/-- Unary operator rvalue (`TWP`). -/
theorem twp_rval_unop {env : PL.Iris.VarEnv} {uop : UnOp} {o : Operand} :
    WP (toRuntimeOperand env o) @ s; E [{ w,
      ∃ n : Int, ⌜w = .val (.int n)⌝ ∗
        Φ (.val (PL.Iris.evalUnOp (PL.compileUnOp uop) n)) }] ⊢
      WP (toRuntimeRval env (.unop uop o)) @ s; E [{ Φ }] := by
  simp only [toRuntimeRval_unop]
  rw [← show (PL.Iris.EctxItem.unop (PL.compileUnOp uop)).fillItem (toRuntimeOperand env o) =
      .unop (PL.compileUnOp uop) (toRuntimeOperand env o) from rfl]
  iintro Ho
  iapply (PL.Iris.twp_bind_fillItem (.unop (PL.compileUnOp uop)))
  iapply twp.wand $$ Ho
  iintro %w ⟨%n, %hw, HΦ⟩
  subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.twp_unop $$ HΦ

/-- Unary operator rvalue (`LTWP`). -/
theorem ltwp_rval_unop {γt : ThreadId} {env : PL.Iris.VarEnv} {uop : UnOp} {o : Operand} :
    LTWP γt (toRuntimeOperand env o) s E (fun w =>
      iprop(∃ n : Int, ⌜w = .val (.int n)⌝ ∗
        Φ (.val (PL.Iris.evalUnOp (PL.compileUnOp uop) n)))) ⊢
      LTWP γt (toRuntimeRval env (.unop uop o)) s E Φ := by
  unfold LTWP
  iintro Ho Hth
  iapply twp_rval_unop
  iapply twp.wand $$ (Ho $$ Hth)
  iintro %w ⟨Hth, %n, %hw, HΦ⟩
  iexists n
  isplit; · ipureintro; exact hw
  iframe Hth HΦ

/-- Binary operator rvalue (`TWP`). -/
theorem twp_rval_binop {env : PL.Iris.VarEnv} {bop : BinOp} {o₀ o₁ : Operand} :
    WP (toRuntimeOperand env o₀) @ s; E [{ w₀,
      ∃ n₀ : Int, ⌜w₀ = .val (.int n₀)⌝ ∗
        WP (toRuntimeOperand env o₁) @ s; E [{ w₁,
          ∃ n₁ : Int, ⌜w₁ = .val (.int n₁)⌝ ∗
            Φ (.val (PL.Iris.evalBinOp (PL.compileBinOp bop) n₀ n₁)) }] }] ⊢
      WP (toRuntimeRval env (.binop bop o₀ o₁)) @ s; E [{ Φ }] := by
  simp only [toRuntimeRval_binop]
  rw [← show (PL.Iris.EctxItem.binopL (PL.compileBinOp bop) (toRuntimeOperand env o₁)).fillItem
        (toRuntimeOperand env o₀) =
      .binop (PL.compileBinOp bop) (toRuntimeOperand env o₀) (toRuntimeOperand env o₁) from rfl]
  iintro Ho₀
  iapply (PL.Iris.twp_bind_fillItem (.binopL (PL.compileBinOp bop) (toRuntimeOperand env o₁)))
  iapply twp.wand $$ Ho₀
  iintro %w₀ ⟨%n₀, %hw₀, Ho₁⟩
  subst hw₀
  dsimp only [PL.Iris.EctxItem.fillItem]
  rw [← show (PL.Iris.EctxItem.binopR (PL.compileBinOp bop) (.int n₀)).fillItem
        (toRuntimeOperand env o₁) =
      .binop (PL.compileBinOp bop) (.val (.val (.int n₀))) (toRuntimeOperand env o₁) from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.binopR (PL.compileBinOp bop) (.int n₀)))
  iapply twp.wand $$ Ho₁
  iintro %w₁ ⟨%n₁, %hw₁, HΦ⟩
  subst hw₁
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.twp_binop $$ HΦ

/-- Binary operator rvalue (`LTWP`). -/
theorem ltwp_rval_binop {γt : ThreadId} {env : PL.Iris.VarEnv} {bop : BinOp} {o₀ o₁ : Operand} :
    LTWP γt (toRuntimeOperand env o₀) s E (fun w₀ =>
      iprop(∃ n₀ : Int, ⌜w₀ = .val (.int n₀)⌝ ∗
        LTWP γt (toRuntimeOperand env o₁) s E (fun w₁ =>
          iprop(∃ n₁ : Int, ⌜w₁ = .val (.int n₁)⌝ ∗
            Φ (.val (PL.Iris.evalBinOp (PL.compileBinOp bop) n₀ n₁)))))) ⊢
      LTWP γt (toRuntimeRval env (.binop bop o₀ o₁)) s E Φ := by
  unfold LTWP
  iintro Ho₀ Hth
  iapply twp_rval_binop
  iapply twp.wand $$ (Ho₀ $$ Hth)
  iintro %w₀ ⟨Hth, %n₀, %hw₀, Ho₁⟩
  iexists n₀
  isplit; · ipureintro; exact hw₀
  iapply twp.wand $$ (Ho₁ $$ Hth)
  iintro %w₁ ⟨Hth, %n₁, %hw₁, HΦ⟩
  iexists n₁
  isplit; · ipureintro; exact hw₁
  iframe Hth HΦ

/-- Helper for `.proj (toRuntimePlace env p) 0` in `TWP`. -/
theorem twp_place_proj_zero {env : PL.Iris.VarEnv} {p : Place} :
    WP (toRuntimePlace env p) @ s; E [{ w,
      ∃ a : PL.Addr, ⌜w = .val [.ptr a]⌝ ∗ |={E}=> Φ (.val [.ptr a]) }] ⊢
      WP (PL.Iris.Expr.proj (toRuntimePlace env p) 0) @ s; E [{ Φ }] := by
  rw [← show (PL.Iris.EctxItem.proj 0).fillItem (toRuntimePlace env p) =
      .proj (toRuntimePlace env p) 0 from rfl]
  iintro Hp
  iapply (PL.Iris.twp_bind_fillItem (.proj 0))
  iapply twp.wand $$ Hp
  iintro %w ⟨%a, %hw, HΦ⟩
  subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply twp.twp_fupd
  iapply PL.Iris.twp_proj
  rw [PL.Addr.shift_zero a]
  iexact HΦ

/-- Helper for `.proj (toRuntimePlace env p) 0` in `LTWP` (running `LUpd γt E` after `p`). -/
theorem ltwp_place_proj_zero {γt : ThreadId} {env : PL.Iris.VarEnv} {p : Place} :
    LTWP γt (toRuntimePlace env p) s E (fun w =>
      iprop(∃ a : PL.Addr, ⌜w = .val [.ptr a]⌝ ∗ LUpd γt E (Φ (.val [.ptr a])))) ⊢
      LTWP γt (PL.Iris.Expr.proj (toRuntimePlace env p) 0) s E Φ := by
  unfold LTWP LUpd
  iintro Hp Hth
  iapply twp_place_proj_zero
  iapply twp.wand $$ (Hp $$ Hth)
  iintro %w ⟨Hth, %a, %hw, Hlup⟩
  iexists a
  isplit; · ipureintro; exact hw
  iapply Hlup $$ Hth

/-! ### Thread-Local Borrow Creation Updates & Rvalue Rules -/

/-- Basic update (`==∗`) on `LLBCThread γt` to create a fresh mutable borrow `.borrowMut ℓ u`
    at `u_anon ↦anon[γt] (.borrowMut ℓ u)` and `.loanMut ℓ τ` at `(loc, vh)`. -/
theorem llbcThread_mutBorrow_bupd {γt : ThreadId}
    {loc : RtLoc} {v_loc u : Val} {vh : ValHole} {τ : Ty} {a : PL.Addr}
    (hlook : v_loc.lookup vh = some u)
    (hsz : u.sizeof = τ.sizeof)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBCThread γt -∗ HasHoleAddr loc v_loc vh a -∗ (loc ↦llbc[γt] v_loc) ==∗
      LLBCThread γt ∗
      ∃ ℓ u_anon v_loc',
        ⌜v_loc.update vh (.loanMut ℓ τ) = some v_loc'⌝ ∗
        (loc ↦llbc[γt] v_loc') ∗
        (u_anon ↦anon[γt] (.borrowMut ℓ u)) ∗
        (ℓ ↦addr a) ∗
        HasValConcretizes (.borrowMut ℓ u) [.ptr a] := by
  iintro Hth #Hha Hloc_pt
  icases llbcThread_lookup_isLLBC $$ Hth Hloc_pt with ⟨%hisLLBC_loc, Hth, Hloc_pt⟩
  have hisLLBC_u : u.isLLBC = Bool.true := Val.lookup_isLLBC hisLLBC_loc hlook
  imod llbcThread_checkout_place_ty hlook hsz.symm hnotShr $$ Hth Hha Hloc_pt with
    ⟨Hth₁, %ℓ, %v_loc', %hupd, Hloc_pt', #Htok, Hu⟩
  have hisLLBC_bor : (Val.borrowMut ℓ u).isLLBC = Bool.true := hisLLBC_u
  imod llbcThread_pack_anon hisLLBC_bor $$ Hth₁ [Hu] with ⟨Hth₂, %u_anon, Hanon_pt⟩
  · dsimp only [ownValCellsNoAddr]; iexists a; iframe Htok Hu
  imodintro
  iframe Hth₂
  iexists ℓ, u_anon, v_loc'
  iframe Hloc_pt' Hanon_pt Htok
  isplit; · ipureintro; exact hupd
  dsimp only [HasValConcretizes]
  iexists a; iframe Htok; ipureintro; rfl

/-- Thread-local update (`LUpd γt E`, arbitrary `E`) to create a fresh mutable borrow. -/
theorem llbcThread_mutBorrow {γt : ThreadId} {E : CoPset}
    {loc : RtLoc} {v_loc u : Val} {vh : ValHole} {τ : Ty} {a : PL.Addr}
    (hlook : v_loc.lookup vh = some u)
    (hsz : u.sizeof = τ.sizeof)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} HasHoleAddr loc v_loc vh a -∗ (loc ↦llbc[γt] v_loc) -∗
      LUpd γt E iprop(∃ ℓ u_anon v_loc',
        ⌜v_loc.update vh (.loanMut ℓ τ) = some v_loc'⌝ ∗
        (loc ↦llbc[γt] v_loc') ∗
        (u_anon ↦anon[γt] (.borrowMut ℓ u)) ∗
        (ℓ ↦addr a) ∗
        HasValConcretizes (.borrowMut ℓ u) [.ptr a]) :=
  LUpd_bupd₂ (llbcThread_mutBorrow_bupd hlook hsz hnotShr)

/-- Mutable borrow rvalue (`LTWP`, arbitrary mask `E`). -/
theorem ltwp_rval_mutBorrow {γt : ThreadId} {env : PL.Iris.VarEnv} {p : Place} :
    LTWP γt (toRuntimePlace env p) s E (fun w =>
      iprop(∃ (a : PL.Addr) (loc : RtLoc) (v_loc u : Val) (vh : ValHole),
        ⌜w = .val [.ptr a] ∧ v_loc.lookup vh = some u ∧ u.sizeof = p.ty.sizeof ∧
          vh.insideSharedValue = Bool.false⌝ ∗
        HasHoleAddr loc v_loc vh a ∗
        (loc ↦llbc[γt] v_loc) ∗
        (∀ ℓ u_anon v_loc',
          ⌜v_loc.update vh (.loanMut ℓ p.ty) = some v_loc'⌝ -∗
          (loc ↦llbc[γt] v_loc') -∗
          (u_anon ↦anon[γt] (.borrowMut ℓ u)) -∗
          (ℓ ↦addr a) -∗
          HasValConcretizes (.borrowMut ℓ u) [.ptr a] -∗
          Φ (.val [.ptr a])))) ⊢
    LTWP γt (toRuntimeRval env (.mutBorrow p)) s E Φ := by
  simp only [toRuntimeRval_mutBorrow]
  iintro Hp
  iapply ltwp_place_proj_zero
  iapply ltwp_wand $$ Hp
  iintro %w ⟨%a, %loc, %v_loc, %u, %vh, %hpure, #Hha, Hloc_pt, HΦ⟩
  obtain ⟨hw, hlook, hsz, hnotShr⟩ := hpure
  iexists a
  isplit; · ipureintro; exact hw
  imod (llbcThread_mutBorrow hlook hsz hnotShr) $$ Hha Hloc_pt with
    ⟨%ℓ, %u_anon, %v_loc', %hupd, Hloc_pt', Hanon_pt, #Htok, #Hvc⟩
  iapply LUpd_intro
  iapply HΦ $$ [//] Hloc_pt' Hanon_pt Htok Hvc

/-- Helper for choosing between `.borrowShr ℓ` (`isRes = false`) and `.borrowRes ℓ` (`isRes = true`). -/
def borrowShrResVal : Bool → Loan → Val
  | false, ℓ => .borrowShr ℓ
  | true,  ℓ => .borrowRes ℓ

theorem ownValCellsNoAddr_borrowShrRes {γt : ThreadId} (isRes : Bool) (ℓ : Loan) :
    ⊢@{IProp GF} ownValCellsNoAddr γt (borrowShrResVal isRes ℓ) := by
  cases isRes <;> dsimp only [borrowShrResVal, ownValCellsNoAddr] <;> ipureintro <;> trivial

theorem hasValConcretizes_borrowShrRes (isRes : Bool) (ℓ : Loan) (a : PL.Addr) :
    ⊢@{IProp GF} (ℓ ↦addr a) -∗ HasValConcretizes (borrowShrResVal isRes ℓ) [.ptr a] := by
  cases isRes <;>
    (dsimp only [borrowShrResVal, HasValConcretizes];
     iintro Htok; iexists a; iframe Htok; ipureintro; rfl)

/-- Basic update (`==∗`) on `LLBCThread γt` allocating a fresh anonymous shared/reserved borrow
    `u_anon ↦anon[γt] (borrowShrResVal isRes ℓ)` from `ℓ ↦addr a` (0 physical cell transfers). -/
theorem llbcThread_alloc_borrowShrRes_bupd {γt : ThreadId} (isRes : Bool) {ℓ : Loan} {a : PL.Addr} :
    ⊢@{IProp GF} LLBCThread γt -∗ (ℓ ↦addr a) ==∗
      LLBCThread γt ∗
      ∃ u_anon,
        (u_anon ↦anon[γt] (borrowShrResVal isRes ℓ)) ∗
        HasValConcretizes (borrowShrResVal isRes ℓ) [.ptr a] := by
  have hisLLBC_bor : (borrowShrResVal isRes ℓ).isLLBC = Bool.true := by cases isRes <;> rfl
  iintro Hth #Htok
  imod llbcThread_pack_anon hisLLBC_bor $$ Hth [ ] with ⟨Hth', %u_anon, Hanon_pt⟩
  · iapply ownValCellsNoAddr_borrowShrRes
  imodintro
  iframe Hth'
  iexists u_anon
  iframe Hanon_pt
  iapply (hasValConcretizes_borrowShrRes isRes ℓ a) $$ Htok

/-- Thread-local update (`LUpd γt E`, arbitrary `E`) allocating `u_anon ↦anon[γt] (borrowShrResVal isRes ℓ)`. -/
theorem llbcThread_alloc_borrowShrRes {γt : ThreadId} {E : CoPset} (isRes : Bool)
    {ℓ : Loan} {a : PL.Addr} :
    ⊢@{IProp GF} (ℓ ↦addr a) -∗
      LUpd γt E iprop(∃ u_anon,
        (u_anon ↦anon[γt] (borrowShrResVal isRes ℓ)) ∗
        HasValConcretizes (borrowShrResVal isRes ℓ) [.ptr a]) :=
  LUpd_bupd (llbcThread_alloc_borrowShrRes_bupd isRes)

/-- Thread-local update (`LUpd γt E`, arbitrary `E`) to create a fresh shared or reserved borrow,
    detaching shared ownership `ℓ ↦shr[γt] u_shr` with `ShareRel u u_shr`. -/
theorem llbcThread_sharedReservedBorrow {γt : ThreadId} {E : CoPset} (isRes : Bool)
    {loc : RtLoc} {v_loc u : Val} {vh : ValHole} {a : PL.Addr}
    (hlook : v_loc.lookup vh = some u)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} HasHoleAddr loc v_loc vh a -∗ (loc ↦llbc[γt] v_loc) -∗
      LUpd γt E iprop(∃ ℓ u_anon u_shr v_loc',
        ⌜ShareRel u u_shr ∧ v_loc.update vh (.loanShr ℓ u) = some v_loc'⌝ ∗
        (loc ↦llbc[γt] v_loc') ∗
        (ℓ ↦shr[γt] u_shr) ∗
        (u_anon ↦anon[γt] (borrowShrResVal isRes ℓ)) ∗
        (ℓ ↦addr a) ∗
        HasValConcretizes (borrowShrResVal isRes ℓ) [.ptr a]) := by
  iintro #Hha Hloc_pt
  imod reorg_create_shr_loan hlook hnotShr $$ Hha Hloc_pt with
    ⟨%ℓ, %u_shr, %v_loc', ⟨%hrel, %hupd⟩, Hloc_pt', #Htok, Hshr⟩
  imod llbcThread_alloc_borrowShrRes isRes $$ Htok with ⟨%u_anon, Hanon_pt, #Hvc⟩
  iapply LUpd_intro
  iexists ℓ, u_anon, u_shr, v_loc'
  iframe Hloc_pt' Hshr Hanon_pt Htok Hvc
  ipureintro; exact ⟨hrel, hupd⟩

/-- Basic update (`==∗`) on `LLBCThread γt` to create a fresh shared or reserved borrow on an
    unshared (`Freeze`) value `ShareRel u u`, yielding `ℓ ↦shr[γt] u` directly. -/
theorem llbcThread_sharedReservedBorrow_freeze_bupd {γt : ThreadId} (isRes : Bool)
    {loc : RtLoc} {v_loc u : Val} {vh : ValHole} {a : PL.Addr}
    (hrel : ShareRel u u)
    (hlook : v_loc.lookup vh = some u)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBCThread γt -∗ HasHoleAddr loc v_loc vh a -∗ (loc ↦llbc[γt] v_loc) ==∗
      LLBCThread γt ∗
      ∃ ℓ u_anon v_loc',
        ⌜v_loc.update vh (.loanShr ℓ u) = some v_loc'⌝ ∗
        (loc ↦llbc[γt] v_loc') ∗
        (ℓ ↦shr[γt] u) ∗
        (u_anon ↦anon[γt] (borrowShrResVal isRes ℓ)) ∗
        (ℓ ↦addr a) ∗
        HasValConcretizes (borrowShrResVal isRes ℓ) [.ptr a] := by
  iintro Hth #Hha Hloc_pt
  imod (reorg_create_shr_loan_freeze_bupd hrel hlook hnotShr) $$ Hth Hha Hloc_pt with
    ⟨Hth₁, %ℓ, %v_loc', %hupd, Hloc_pt', #Htok, Hshr⟩
  imod (llbcThread_alloc_borrowShrRes_bupd isRes) $$ Hth₁ Htok with
    ⟨Hth₂, %u_anon, Hanon_pt, #Hvc⟩
  imodintro
  iframe Hth₂
  iexists ℓ, u_anon, v_loc'
  iframe Hloc_pt' Hshr Hanon_pt Htok Hvc
  ipureintro; exact hupd

/-- Thread-local update (`LUpd γt E`, arbitrary `E`) to create a fresh shared/reserved borrow
    on a `Freeze` value `ShareRel u u`. -/
theorem llbcThread_sharedReservedBorrow_freeze {γt : ThreadId} {E : CoPset} (isRes : Bool)
    {loc : RtLoc} {v_loc u : Val} {vh : ValHole} {a : PL.Addr}
    (hrel : ShareRel u u)
    (hlook : v_loc.lookup vh = some u)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} HasHoleAddr loc v_loc vh a -∗ (loc ↦llbc[γt] v_loc) -∗
      LUpd γt E iprop(∃ ℓ u_anon v_loc',
        ⌜v_loc.update vh (.loanShr ℓ u) = some v_loc'⌝ ∗
        (loc ↦llbc[γt] v_loc') ∗
        (ℓ ↦shr[γt] u) ∗
        (u_anon ↦anon[γt] (borrowShrResVal isRes ℓ)) ∗
        (ℓ ↦addr a) ∗
        HasValConcretizes (borrowShrResVal isRes ℓ) [.ptr a]) :=
  LUpd_bupd₂ (llbcThread_sharedReservedBorrow_freeze_bupd isRes hrel hlook hnotShr)

/-- Basic update (`==∗`) on `LLBCThread γt` reusing an existing shared loan `.loanShr ℓ u₀`
    at `(loc, vh)` (0 cell transfers, works for any `dq : DFrac`). -/
theorem llbcThread_sharedReservedBorrow_reuse_bupd {γt : ThreadId} (isRes : Bool)
    {loc : RtLoc} {dq : DFrac} {v_loc u₀ : Val} {vh : ValHole} {ℓ : Loan} {a : PL.Addr}
    (hlook : v_loc.lookup vh = some (.loanShr ℓ u₀))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} LLBCThread γt -∗ HasHoleAddr loc v_loc vh a -∗ (loc ↦llbc[γt]{dq} v_loc) ==∗
      LLBCThread γt ∗
      ∃ u_anon,
        (loc ↦llbc[γt]{dq} v_loc) ∗
        (u_anon ↦anon[γt] (borrowShrResVal isRes ℓ)) ∗
        (ℓ ↦addr a) ∗
        HasValConcretizes (borrowShrResVal isRes ℓ) [.ptr a] := by
  iintro Hth #Hha Hloc_pt
  imod (reorg_loanShr_addr_bupd hlook hnotShr) $$ Hth Hha Hloc_pt with ⟨Hth₁, Hloc_pt', #Htok⟩
  imod (llbcThread_alloc_borrowShrRes_bupd isRes) $$ Hth₁ Htok with
    ⟨Hth₂, %u_anon, Hanon_pt, #Hvc⟩
  imodintro
  iframe Hth₂
  iexists u_anon
  iframe Hloc_pt' Hanon_pt Htok Hvc

/-- Thread-local update (`LUpd γt E`, arbitrary `E`) reusing an existing `.loanShr ℓ u₀`. -/
theorem llbcThread_sharedReservedBorrow_reuse {γt : ThreadId} {E : CoPset} (isRes : Bool)
    {loc : RtLoc} {dq : DFrac} {v_loc u₀ : Val} {vh : ValHole} {ℓ : Loan} {a : PL.Addr}
    (hlook : v_loc.lookup vh = some (.loanShr ℓ u₀))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} HasHoleAddr loc v_loc vh a -∗ (loc ↦llbc[γt]{dq} v_loc) -∗
      LUpd γt E iprop(∃ u_anon,
        (loc ↦llbc[γt]{dq} v_loc) ∗
        (u_anon ↦anon[γt] (borrowShrResVal isRes ℓ)) ∗
        (ℓ ↦addr a) ∗
        HasValConcretizes (borrowShrResVal isRes ℓ) [.ptr a]) :=
  LUpd_bupd₂ (llbcThread_sharedReservedBorrow_reuse_bupd isRes hlook hnotShr)

/-- Shared borrow rvalue (`LTWP`, fresh loan case, arbitrary mask `E`). -/
theorem ltwp_rval_sharedBorrow {γt : ThreadId} {env : PL.Iris.VarEnv} {p : Place} :
    LTWP γt (toRuntimePlace env p) s E (fun w =>
      iprop(∃ (a : PL.Addr) (loc : RtLoc) (v_loc u : Val) (vh : ValHole),
        ⌜w = .val [.ptr a] ∧ v_loc.lookup vh = some u ∧
          vh.insideSharedValue = Bool.false⌝ ∗
        HasHoleAddr loc v_loc vh a ∗
        (loc ↦llbc[γt] v_loc) ∗
        (∀ ℓ u_anon u_shr v_loc',
          ⌜ShareRel u u_shr ∧ v_loc.update vh (.loanShr ℓ u) = some v_loc'⌝ -∗
          (loc ↦llbc[γt] v_loc') -∗
          (ℓ ↦shr[γt] u_shr) -∗
          (u_anon ↦anon[γt] (.borrowShr ℓ)) -∗
          (ℓ ↦addr a) -∗
          HasValConcretizes (.borrowShr ℓ) [.ptr a] -∗
          Φ (.val [.ptr a])))) ⊢
    LTWP γt (toRuntimeRval env (.sharedBorrow p)) s E Φ := by
  simp only [toRuntimeRval_sharedBorrow]
  iintro Hp
  iapply ltwp_place_proj_zero
  iapply ltwp_wand $$ Hp
  iintro %w ⟨%a, %loc, %v_loc, %u, %vh, %hpure, #Hha, Hloc_pt, HΦ⟩
  obtain ⟨hw, hlook, hnotShr⟩ := hpure
  have hlem := llbcThread_sharedReservedBorrow (GF := GF) (γt := γt) (E := E) false
    (loc := loc) (a := a) hlook hnotShr
  dsimp only [borrowShrResVal] at hlem
  iexists a
  isplit; · ipureintro; exact hw
  imod hlem $$ Hha Hloc_pt with
    ⟨%ℓ, %u_anon, %u_shr, %v_loc', ⟨%hrel, %hupd⟩, Hloc_pt', Hshr_pt, Hanon_pt, #Htok, #Hvc⟩
  iapply LUpd_intro
  iapply HΦ $$ %ℓ %u_anon %u_shr %v_loc' [//] Hloc_pt' Hshr_pt Hanon_pt Htok Hvc

/-- Reserved borrow rvalue (`LTWP`, fresh loan case, arbitrary mask `E`). -/
theorem ltwp_rval_reservedBorrow {γt : ThreadId} {env : PL.Iris.VarEnv} {p : Place} :
    LTWP γt (toRuntimePlace env p) s E (fun w =>
      iprop(∃ (a : PL.Addr) (loc : RtLoc) (v_loc u : Val) (vh : ValHole),
        ⌜w = .val [.ptr a] ∧ v_loc.lookup vh = some u ∧
          vh.insideSharedValue = Bool.false⌝ ∗
        HasHoleAddr loc v_loc vh a ∗
        (loc ↦llbc[γt] v_loc) ∗
        (∀ ℓ u_anon u_shr v_loc',
          ⌜ShareRel u u_shr ∧ v_loc.update vh (.loanShr ℓ u) = some v_loc'⌝ -∗
          (loc ↦llbc[γt] v_loc') -∗
          (ℓ ↦shr[γt] u_shr) -∗
          (u_anon ↦anon[γt] (.borrowRes ℓ)) -∗
          (ℓ ↦addr a) -∗
          HasValConcretizes (.borrowRes ℓ) [.ptr a] -∗
          Φ (.val [.ptr a])))) ⊢
    LTWP γt (toRuntimeRval env (.reservedBorrow p)) s E Φ := by
  simp only [toRuntimeRval_reservedBorrow]
  iintro Hp
  iapply ltwp_place_proj_zero
  iapply ltwp_wand $$ Hp
  iintro %w ⟨%a, %loc, %v_loc, %u, %vh, %hpure, #Hha, Hloc_pt, HΦ⟩
  obtain ⟨hw, hlook, hnotShr⟩ := hpure
  have hlem := llbcThread_sharedReservedBorrow (GF := GF) (γt := γt) (E := E) true
    (loc := loc) (a := a) hlook hnotShr
  dsimp only [borrowShrResVal] at hlem
  iexists a
  isplit; · ipureintro; exact hw
  imod hlem $$ Hha Hloc_pt with
    ⟨%ℓ, %u_anon, %u_shr, %v_loc', ⟨%hrel, %hupd⟩, Hloc_pt', Hshr_pt, Hanon_pt, #Htok, #Hvc⟩
  iapply LUpd_intro
  iapply HΦ $$ %ℓ %u_anon %u_shr %v_loc' [//] Hloc_pt' Hshr_pt Hanon_pt Htok Hvc

/-- Shared borrow rvalue (`LTWP`, `Freeze` specialization with `ShareRel u u`, arbitrary mask `E`). -/
theorem ltwp_rval_sharedBorrow_freeze {γt : ThreadId} {env : PL.Iris.VarEnv} {p : Place} :
    LTWP γt (toRuntimePlace env p) s E (fun w =>
      iprop(∃ (a : PL.Addr) (loc : RtLoc) (v_loc u : Val) (vh : ValHole),
        ⌜w = .val [.ptr a] ∧ ShareRel u u ∧ v_loc.lookup vh = some u ∧
          vh.insideSharedValue = Bool.false⌝ ∗
        HasHoleAddr loc v_loc vh a ∗
        (loc ↦llbc[γt] v_loc) ∗
        (∀ ℓ u_anon v_loc',
          ⌜v_loc.update vh (.loanShr ℓ u) = some v_loc'⌝ -∗
          (loc ↦llbc[γt] v_loc') -∗
          (ℓ ↦shr[γt] u) -∗
          (u_anon ↦anon[γt] (.borrowShr ℓ)) -∗
          (ℓ ↦addr a) -∗
          HasValConcretizes (.borrowShr ℓ) [.ptr a] -∗
          Φ (.val [.ptr a])))) ⊢
    LTWP γt (toRuntimeRval env (.sharedBorrow p)) s E Φ := by
  simp only [toRuntimeRval_sharedBorrow]
  iintro Hp
  iapply ltwp_place_proj_zero
  iapply ltwp_wand $$ Hp
  iintro %w ⟨%a, %loc, %v_loc, %u, %vh, %hpure, #Hha, Hloc_pt, HΦ⟩
  obtain ⟨hw, hrel, hlook, hnotShr⟩ := hpure
  have hlem := llbcThread_sharedReservedBorrow_freeze (GF := GF) (γt := γt) (E := E) false
    (loc := loc) (a := a) hrel hlook hnotShr
  dsimp only [borrowShrResVal] at hlem
  iexists a
  isplit; · ipureintro; exact hw
  imod hlem $$ Hha Hloc_pt with
    ⟨%ℓ, %u_anon, %v_loc', %hupd, Hloc_pt', Hshr_pt, Hanon_pt, #Htok, #Hvc⟩
  iapply LUpd_intro
  iapply HΦ $$ %ℓ %u_anon %v_loc' [//] Hloc_pt' Hshr_pt Hanon_pt Htok Hvc

/-- Reserved borrow rvalue (`LTWP`, `Freeze` specialization with `ShareRel u u`, arbitrary mask `E`). -/
theorem ltwp_rval_reservedBorrow_freeze {γt : ThreadId} {env : PL.Iris.VarEnv} {p : Place} :
    LTWP γt (toRuntimePlace env p) s E (fun w =>
      iprop(∃ (a : PL.Addr) (loc : RtLoc) (v_loc u : Val) (vh : ValHole),
        ⌜w = .val [.ptr a] ∧ ShareRel u u ∧ v_loc.lookup vh = some u ∧
          vh.insideSharedValue = Bool.false⌝ ∗
        HasHoleAddr loc v_loc vh a ∗
        (loc ↦llbc[γt] v_loc) ∗
        (∀ ℓ u_anon v_loc',
          ⌜v_loc.update vh (.loanShr ℓ u) = some v_loc'⌝ -∗
          (loc ↦llbc[γt] v_loc') -∗
          (ℓ ↦shr[γt] u) -∗
          (u_anon ↦anon[γt] (.borrowRes ℓ)) -∗
          (ℓ ↦addr a) -∗
          HasValConcretizes (.borrowRes ℓ) [.ptr a] -∗
          Φ (.val [.ptr a])))) ⊢
    LTWP γt (toRuntimeRval env (.reservedBorrow p)) s E Φ := by
  simp only [toRuntimeRval_reservedBorrow]
  iintro Hp
  iapply ltwp_place_proj_zero
  iapply ltwp_wand $$ Hp
  iintro %w ⟨%a, %loc, %v_loc, %u, %vh, %hpure, #Hha, Hloc_pt, HΦ⟩
  obtain ⟨hw, hrel, hlook, hnotShr⟩ := hpure
  have hlem := llbcThread_sharedReservedBorrow_freeze (GF := GF) (γt := γt) (E := E) true
    (loc := loc) (a := a) hrel hlook hnotShr
  dsimp only [borrowShrResVal] at hlem
  iexists a
  isplit; · ipureintro; exact hw
  imod hlem $$ Hha Hloc_pt with
    ⟨%ℓ, %u_anon, %v_loc', %hupd, Hloc_pt', Hshr_pt, Hanon_pt, #Htok, #Hvc⟩
  iapply LUpd_intro
  iapply HΦ $$ %ℓ %u_anon %v_loc' [//] Hloc_pt' Hshr_pt Hanon_pt Htok Hvc

/-- Shared borrow rvalue reusing an existing `.loanShr ℓ u₀` (`LTWP`, 0 cell transfers, arbitrary `E`). -/
theorem ltwp_rval_sharedBorrow_reuse {γt : ThreadId} {env : PL.Iris.VarEnv} {p : Place} :
    LTWP γt (toRuntimePlace env p) s E (fun w =>
      iprop(∃ (a : PL.Addr) (loc : RtLoc) (dq : DFrac) (v_loc u₀ : Val) (vh : ValHole) (ℓ : Loan),
        ⌜w = .val [.ptr a] ∧ v_loc.lookup vh = some (.loanShr ℓ u₀) ∧
          vh.insideSharedValue = Bool.false⌝ ∗
        HasHoleAddr loc v_loc vh a ∗
        (loc ↦llbc[γt]{dq} v_loc) ∗
        (∀ u_anon,
          (loc ↦llbc[γt]{dq} v_loc) -∗
          (u_anon ↦anon[γt] (.borrowShr ℓ)) -∗
          (ℓ ↦addr a) -∗
          HasValConcretizes (.borrowShr ℓ) [.ptr a] -∗
          Φ (.val [.ptr a])))) ⊢
    LTWP γt (toRuntimeRval env (.sharedBorrow p)) s E Φ := by
  simp only [toRuntimeRval_sharedBorrow]
  iintro Hp
  iapply ltwp_place_proj_zero
  iapply ltwp_wand $$ Hp
  iintro %w ⟨%a, %loc, %dq, %v_loc, %u₀, %vh, %ℓ, %hpure, #Hha, Hloc_pt, HΦ⟩
  obtain ⟨hw, hlook, hnotShr⟩ := hpure
  have hlem := llbcThread_sharedReservedBorrow_reuse (GF := GF) (γt := γt) (E := E) false
    (loc := loc) (dq := dq) (a := a) hlook hnotShr
  dsimp only [borrowShrResVal] at hlem
  iexists a
  isplit; · ipureintro; exact hw
  imod hlem $$ Hha Hloc_pt with ⟨%u_anon, Hloc_pt, Hanon_pt, #Htok, #Hvc⟩
  iapply LUpd_intro
  iapply HΦ $$ %u_anon Hloc_pt Hanon_pt Htok Hvc

/-- Reserved borrow rvalue reusing an existing `.loanShr ℓ u₀` (`LTWP`, 0 cell transfers, arbitrary `E`). -/
theorem ltwp_rval_reservedBorrow_reuse {γt : ThreadId} {env : PL.Iris.VarEnv} {p : Place} :
    LTWP γt (toRuntimePlace env p) s E (fun w =>
      iprop(∃ (a : PL.Addr) (loc : RtLoc) (dq : DFrac) (v_loc u₀ : Val) (vh : ValHole) (ℓ : Loan),
        ⌜w = .val [.ptr a] ∧ v_loc.lookup vh = some (.loanShr ℓ u₀) ∧
          vh.insideSharedValue = Bool.false⌝ ∗
        HasHoleAddr loc v_loc vh a ∗
        (loc ↦llbc[γt]{dq} v_loc) ∗
        (∀ u_anon,
          (loc ↦llbc[γt]{dq} v_loc) -∗
          (u_anon ↦anon[γt] (.borrowRes ℓ)) -∗
          (ℓ ↦addr a) -∗
          HasValConcretizes (.borrowRes ℓ) [.ptr a] -∗
          Φ (.val [.ptr a])))) ⊢
    LTWP γt (toRuntimeRval env (.reservedBorrow p)) s E Φ := by
  simp only [toRuntimeRval_reservedBorrow]
  iintro Hp
  iapply ltwp_place_proj_zero
  iapply ltwp_wand $$ Hp
  iintro %w ⟨%a, %loc, %dq, %v_loc, %u₀, %vh, %ℓ, %hpure, #Hha, Hloc_pt, HΦ⟩
  obtain ⟨hw, hlook, hnotShr⟩ := hpure
  have hlem := llbcThread_sharedReservedBorrow_reuse (GF := GF) (γt := γt) (E := E) true
    (loc := loc) (dq := dq) (a := a) hlook hnotShr
  dsimp only [borrowShrResVal] at hlem
  iexists a
  isplit; · ipureintro; exact hw
  imod hlem $$ Hha Hloc_pt with ⟨%u_anon, Hloc_pt, Hanon_pt, #Htok, #Hvc⟩
  iapply LUpd_intro
  iapply HΦ $$ %u_anon Hloc_pt Hanon_pt Htok Hvc

/-- Modular shared reborrow rvalue directly from `ℓ ↦addr a` (`LTWP`, no `loc ↦llbc` needed). -/
theorem ltwp_rval_sharedBorrow_addr {γt : ThreadId} {env : PL.Iris.VarEnv} {p : Place} :
    LTWP γt (toRuntimePlace env p) s E (fun w =>
      iprop(∃ (a : PL.Addr) (ℓ : Loan),
        ⌜w = .val [.ptr a]⌝ ∗
        (ℓ ↦addr a) ∗
        (∀ u_anon,
          (u_anon ↦anon[γt] (.borrowShr ℓ)) -∗
          HasValConcretizes (.borrowShr ℓ) [.ptr a] -∗
          Φ (.val [.ptr a])))) ⊢
    LTWP γt (toRuntimeRval env (.sharedBorrow p)) s E Φ := by
  simp only [toRuntimeRval_sharedBorrow]
  iintro Hp
  iapply ltwp_place_proj_zero
  iapply ltwp_wand $$ Hp
  iintro %w ⟨%a, %ℓ, %hw, #Htok, HΦ⟩
  have hlem := llbcThread_alloc_borrowShrRes (GF := GF) (γt := γt) (E := E) false (ℓ := ℓ) (a := a)
  dsimp only [borrowShrResVal] at hlem
  iexists a
  isplit; · ipureintro; exact hw
  imod hlem $$ Htok with ⟨%u_anon, Hanon_pt, #Hvc⟩
  iapply LUpd_intro
  iapply HΦ $$ %u_anon Hanon_pt Hvc

/-- Modular reserved reborrow rvalue directly from `ℓ ↦addr a` (`LTWP`, no `loc ↦llbc` needed). -/
theorem ltwp_rval_reservedBorrow_addr {γt : ThreadId} {env : PL.Iris.VarEnv} {p : Place} :
    LTWP γt (toRuntimePlace env p) s E (fun w =>
      iprop(∃ (a : PL.Addr) (ℓ : Loan),
        ⌜w = .val [.ptr a]⌝ ∗
        (ℓ ↦addr a) ∗
        (∀ u_anon,
          (u_anon ↦anon[γt] (.borrowRes ℓ)) -∗
          HasValConcretizes (.borrowRes ℓ) [.ptr a] -∗
          Φ (.val [.ptr a])))) ⊢
    LTWP γt (toRuntimeRval env (.reservedBorrow p)) s E Φ := by
  simp only [toRuntimeRval_reservedBorrow]
  iintro Hp
  iapply ltwp_place_proj_zero
  iapply ltwp_wand $$ Hp
  iintro %w ⟨%a, %ℓ, %hw, #Htok, HΦ⟩
  have hlem := llbcThread_alloc_borrowShrRes (GF := GF) (γt := γt) (E := E) true (ℓ := ℓ) (a := a)
  dsimp only [borrowShrResVal] at hlem
  iexists a
  isplit; · ipureintro; exact hw
  imod hlem $$ Htok with ⟨%u_anon, Hanon_pt, #Hvc⟩
  iapply LUpd_intro
  iapply HΦ $$ %u_anon Hanon_pt Hvc

end RvalRules

/-! ## Section 5: Statement Proof Rules (`toRuntimeStmt`), Call-Frame Helpers, & `LAllFnSpecs` -/

section StmtRules

variable {hlc : HasLC} {GF : BundledGFunctors} [B : LLBCGS hlc GF]
variable {s : Stuckness} {E : CoPset} {Φ : PL.Iris.RtVal → IProp GF}

local instance instInvGS_stmt : InvGS_gen hlc GF := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
local instance instGhostMapG_stmt : GhostMapG GF RtLoc LLBC.Val RtStateF := B.loc_pre

/-- `Stmt.skip` (`TWP`): evaluates immediately to `.unit`. -/
theorem twp_skip {env : PL.Iris.VarEnv} :
    Φ .unit ⊢ WP (toRuntimeStmt env .skip) @ s; E [{ Φ }] := by
  simp only [toRuntimeStmt_skip]; exact PL.Iris.twp_val

/-- `Stmt.skip` (`LTWP`). -/
theorem ltwp_skip {γt : ThreadId} {env : PL.Iris.VarEnv} :
    Φ .unit ⊢ LTWP γt (toRuntimeStmt env .skip) s E Φ :=
  twp_skip.trans ltwp_of_twp

/-- `Stmt.ret` (`TWP`): evaluates immediately to `.eff .ret`. -/
theorem twp_ret {env : PL.Iris.VarEnv} :
    Φ (.eff .ret) ⊢ WP (toRuntimeStmt env .ret) @ s; E [{ Φ }] := by
  simp only [toRuntimeStmt_ret]; exact PL.Iris.twp_val

/-- `Stmt.ret` (`LTWP`). -/
theorem ltwp_ret {γt : ThreadId} {env : PL.Iris.VarEnv} :
    Φ (.eff .ret) ⊢ LTWP γt (toRuntimeStmt env .ret) s E Φ :=
  twp_ret.trans ltwp_of_twp

/-- `Stmt.ret` (`WP`): evaluates immediately to `.eff .ret`. -/
theorem wp_ret {env : PL.Iris.VarEnv} :
    Φ (.eff .ret) ⊢ WP (toRuntimeStmt env .ret) @ s; E {{ Φ }} := by
  simp only [toRuntimeStmt_ret]; exact PL.Iris.wp_val

/-- `Stmt.ret` (`LWP`). -/
theorem lwp_ret {γt : ThreadId} {env : PL.Iris.VarEnv} :
    Φ (.eff .ret) ⊢ LWP γt (toRuntimeStmt env .ret) s E Φ :=
  wp_ret.trans lwp_of_wp

/-- `Stmt.panic` (`TWP`): evaluates immediately to `.eff .panic`. -/
theorem twp_panic {env : PL.Iris.VarEnv} :
    Φ (.eff .panic) ⊢ WP (toRuntimeStmt env .panic) @ s; E [{ Φ }] := by
  simp only [toRuntimeStmt_panic]; exact PL.Iris.twp_val

/-- `Stmt.panic` (`LTWP`). -/
theorem ltwp_panic {γt : ThreadId} {env : PL.Iris.VarEnv} :
    Φ (.eff .panic) ⊢ LTWP γt (toRuntimeStmt env .panic) s E Φ :=
  twp_panic.trans ltwp_of_twp

/-- `Stmt.panic` (`WP`): evaluates immediately to `.eff .panic`. -/
theorem wp_panic {env : PL.Iris.VarEnv} :
    Φ (.eff .panic) ⊢ WP (toRuntimeStmt env .panic) @ s; E {{ Φ }} := by
  simp only [toRuntimeStmt_panic]; exact PL.Iris.wp_val

/-- `Stmt.panic` (`LWP`). -/
theorem lwp_panic {γt : ThreadId} {env : PL.Iris.VarEnv} :
    Φ (.eff .panic) ⊢ LWP γt (toRuntimeStmt env .panic) s E Φ :=
  wp_panic.trans lwp_of_wp

/-- `Stmt.abort` (`TWP`): evaluates immediately to `.eff .abort`. -/
theorem twp_abort {env : PL.Iris.VarEnv} :
    Φ (.eff .abort) ⊢ WP (toRuntimeStmt env .abort) @ s; E [{ Φ }] := by
  simp only [toRuntimeStmt_abort]; exact PL.Iris.twp_val

/-- `Stmt.abort` (`LTWP`). -/
theorem ltwp_abort {γt : ThreadId} {env : PL.Iris.VarEnv} :
    Φ (.eff .abort) ⊢ LTWP γt (toRuntimeStmt env .abort) s E Φ :=
  twp_abort.trans ltwp_of_twp

/-- `Stmt.abort` (`WP`): evaluates immediately to `.eff .abort`. -/
theorem wp_abort {env : PL.Iris.VarEnv} :
    Φ (.eff .abort) ⊢ WP (toRuntimeStmt env .abort) @ s; E {{ Φ }} := by
  simp only [toRuntimeStmt_abort]; exact PL.Iris.wp_val

/-- `Stmt.abort` (`LWP`). -/
theorem lwp_abort {γt : ThreadId} {env : PL.Iris.VarEnv} :
    Φ (.eff .abort) ⊢ LWP γt (toRuntimeStmt env .abort) s E Φ :=
  wp_abort.trans lwp_of_wp

/-- `Stmt.brk i` (`TWP`): evaluates immediately to `.eff (.brk i)`. -/
theorem twp_brk {env : PL.Iris.VarEnv} {i : Nat} :
    Φ (.eff (.brk i)) ⊢ WP (toRuntimeStmt env (.brk i)) @ s; E [{ Φ }] := by
  simp only [toRuntimeStmt_brk]; exact PL.Iris.twp_val

/-- `Stmt.brk i` (`LTWP`). -/
theorem ltwp_brk {γt : ThreadId} {env : PL.Iris.VarEnv} {i : Nat} :
    Φ (.eff (.brk i)) ⊢ LTWP γt (toRuntimeStmt env (.brk i)) s E Φ :=
  twp_brk.trans ltwp_of_twp

/-- `Stmt.brk i` (`WP`): evaluates immediately to `.eff (.brk i)`. -/
theorem wp_brk {env : PL.Iris.VarEnv} {i : Nat} :
    Φ (.eff (.brk i)) ⊢ WP (toRuntimeStmt env (.brk i)) @ s; E {{ Φ }} := by
  simp only [toRuntimeStmt_brk]; exact PL.Iris.wp_val

/-- `Stmt.brk i` (`LWP`). -/
theorem lwp_brk {γt : ThreadId} {env : PL.Iris.VarEnv} {i : Nat} :
    Φ (.eff (.brk i)) ⊢ LWP γt (toRuntimeStmt env (.brk i)) s E Φ :=
  wp_brk.trans lwp_of_wp

/-- `Stmt.cont i` (`TWP`): evaluates immediately to `.eff (.cont i)`. -/
theorem twp_cont {env : PL.Iris.VarEnv} {i : Nat} :
    Φ (.eff (.cont i)) ⊢ WP (toRuntimeStmt env (.cont i)) @ s; E [{ Φ }] := by
  simp only [toRuntimeStmt_cont]; exact PL.Iris.twp_val

/-- `Stmt.cont i` (`LTWP`). -/
theorem ltwp_cont {γt : ThreadId} {env : PL.Iris.VarEnv} {i : Nat} :
    Φ (.eff (.cont i)) ⊢ LTWP γt (toRuntimeStmt env (.cont i)) s E Φ :=
  twp_cont.trans ltwp_of_twp

/-- `Stmt.cont i` (`WP`): evaluates immediately to `.eff (.cont i)`. -/
theorem wp_cont {env : PL.Iris.VarEnv} {i : Nat} :
    Φ (.eff (.cont i)) ⊢ WP (toRuntimeStmt env (.cont i)) @ s; E {{ Φ }} := by
  simp only [toRuntimeStmt_cont]; exact PL.Iris.wp_val

/-- `Stmt.cont i` (`LWP`). -/
theorem lwp_cont {γt : ThreadId} {env : PL.Iris.VarEnv} {i : Nat} :
    Φ (.eff (.cont i)) ⊢ LWP γt (toRuntimeStmt env (.cont i)) s E Φ :=
  wp_cont.trans lwp_of_wp

/-- `Stmt.seq s₀ s₁` (`TWP`): sequential composition with upward effect bubbling. -/
theorem twp_seq {env : PL.Iris.VarEnv} {s₀ s₁ : Stmt} :
    WP (toRuntimeStmt env s₀) @ s; E [{ w,
      match w with
      | .val _ => WP (toRuntimeStmt env s₁) @ s; E [{ Φ }]
      | .eff eff => Φ (.eff eff) }] ⊢
      WP (toRuntimeStmt env (.seq s₀ s₁)) @ s; E [{ Φ }] := by
  simp only [toRuntimeStmt_seq]; exact PL.Iris.twp_seq

/-- `Stmt.seq s₀ s₁` (`LTWP`). -/
theorem ltwp_seq {γt : ThreadId} {env : PL.Iris.VarEnv} {s₀ s₁ : Stmt} :
    LTWP γt (toRuntimeStmt env s₀) s E (fun w =>
      match w with
      | .val _ => LTWP γt (toRuntimeStmt env s₁) s E Φ
      | .eff eff => Φ (.eff eff)) ⊢
      LTWP γt (toRuntimeStmt env (.seq s₀ s₁)) s E Φ := by
  unfold LTWP
  iintro Hs₀ Hth
  iapply twp_seq
  iapply twp.wand $$ (Hs₀ $$ Hth)
  iintro %w ⟨Hth, Hw⟩
  cases w with
  | val _ => iapply Hw $$ Hth
  | eff _ => dsimp only; iframe Hth Hw

/-- `Stmt.seq s₀ s₁` (`WP`): sequential composition with upward effect bubbling. -/
theorem wp_seq {env : PL.Iris.VarEnv} {s₀ s₁ : Stmt} :
    WP (toRuntimeStmt env s₀) @ s; E {{ w,
      match w with
      | .val _ => ▷ WP (toRuntimeStmt env s₁) @ s; E {{ Φ }}
      | .eff eff => ▷ Φ (.eff eff) }} ⊢
      WP (toRuntimeStmt env (.seq s₀ s₁)) @ s; E {{ Φ }} := by
  simp only [toRuntimeStmt_seq]; exact PL.Iris.wp_seq

/-- `Stmt.seq s₀ s₁` (`LWP`). -/
theorem lwp_seq {γt : ThreadId} {env : PL.Iris.VarEnv} {s₀ s₁ : Stmt} :
    LWP γt (toRuntimeStmt env s₀) s E (fun w =>
      match w with
      | .val _ => iprop(▷ LWP γt (toRuntimeStmt env s₁) s E Φ)
      | .eff eff => iprop(▷ Φ (.eff eff))) ⊢
      LWP γt (toRuntimeStmt env (.seq s₀ s₁)) s E Φ := by
  unfold LWP
  iintro Hs₀ Hth
  iapply wp_seq
  iapply wp_wand $$ (Hs₀ $$ Hth)
  iintro %w ⟨Hth, Hw⟩
  cases w with
  | val _ => iintro !>; iapply Hw $$ Hth
  | eff _ => iintro !>; iframe Hth Hw

/-- Upward effect bubbling (`LTWP`) through any bubbling context item `Ki`. -/
theorem ltwp_bubble_eff {γt : ThreadId} {Ki : PL.Iris.EctxItem} {eff : PL.Iris.Effect}
    (hKi : Ki.isBubbleCtx = Bool.true) :
    Φ (.eff eff) ⊢ LTWP γt (Ki.fillItem (.val (.eff eff))) s E Φ :=
  (PL.Iris.twp_bubble_eff hKi).trans ltwp_of_twp

/-- Upward effect bubbling (`LWP`) through any bubbling context item `Ki`. -/
theorem lwp_bubble_eff {γt : ThreadId} {Ki : PL.Iris.EctxItem} {eff : PL.Iris.Effect}
    (hKi : Ki.isBubbleCtx = Bool.true) :
    ▷ Φ (.eff eff) ⊢ LWP γt (Ki.fillItem (.val (.eff eff))) s E Φ := by
  unfold LWP
  iintro HΦ Hth
  iapply (PL.Iris.wp_bubble_eff hKi)
  iintro !>
  iframe Hth HΦ

/-- Upward effect bubbling (`LWP`) stepping to `LWP γt (.val (.eff eff)) s E Φ`. -/
theorem lwp_bubble_eff_lwp {γt : ThreadId} {Ki : PL.Iris.EctxItem} {eff : PL.Iris.Effect}
    (hKi : Ki.isBubbleCtx = Bool.true) :
    ▷ LWP γt (.val (.eff eff)) s E Φ ⊢ LWP γt (Ki.fillItem (.val (.eff eff))) s E Φ := by
  unfold LWP
  iintro Hwp Hth
  iapply (PL.Iris.wp_pure_step (φ := Ki.isBubbleCtx = Bool.true) hKi)
  iintro !>
  iapply Hwp $$ Hth

/-- Compositional bind rule for `PL.Iris.Expr.onUnwind e_call e_unwind` (`LTWP`). -/
theorem ltwp_onUnwind_bind {γt : ThreadId} {e_call e_unwind : PL.Iris.Expr} :
    LTWP γt e_call s E (fun w =>
      match w with
      | .val v      => Φ (.val v)
      | .eff .panic => LTWP γt e_unwind s E Φ
      | .eff eff    => Φ (.eff eff)) ⊢
      LTWP γt (.onUnwind e_call e_unwind) s E Φ := by
  unfold LTWP
  iintro Hcall Hth
  iapply PL.Iris.twp_onUnwind_bind
  iapply twp.wand $$ (Hcall $$ Hth)
  iintro %w ⟨Hth, Hw⟩
  cases w with
  | val v => dsimp only; iframe Hth Hw
  | eff eff =>
    by_cases hne : eff = .panic
    · subst hne; iapply Hw $$ Hth
    · cases eff <;> try exact False.elim (hne rfl)
      all_goals (dsimp only; iframe Hth Hw)

/-- Compositional bind rule for `PL.Iris.Expr.onUnwind e_call e_unwind` (`LWP`). -/
theorem lwp_onUnwind_bind {γt : ThreadId} {e_call e_unwind : PL.Iris.Expr} :
    LWP γt e_call s E (fun w =>
      match w with
      | .val v      => iprop(▷ Φ (.val v))
      | .eff .panic => iprop(▷ LWP γt e_unwind s E Φ)
      | .eff eff    => iprop(▷ Φ (.eff eff))) ⊢
      LWP γt (.onUnwind e_call e_unwind) s E Φ := by
  unfold LWP
  iintro Hcall Hth
  iapply PL.Iris.wp_onUnwind_bind
  iapply wp_wand $$ (Hcall $$ Hth)
  iintro %w ⟨Hth, Hw⟩
  cases w with
  | val v => iintro !>; iframe Hth Hw
  | eff eff =>
    by_cases hne : eff = .panic
    · subst hne; iintro !>; iapply Hw $$ Hth
    · cases eff <;> try exact False.elim (hne rfl)
      all_goals (iintro !>; iframe Hth Hw)

/-- `Stmt.ite cond s₀ s₁` (`TWP`). -/
theorem twp_ite {env : PL.Iris.VarEnv} {cond : Operand} {s₀ s₁ : Stmt} :
    WP (toRuntimeOperand env cond) @ s; E [{ w,
      ∃ n : Int, ⌜w = .val (.int n)⌝ ∗
        if n ≠ 0 then WP (toRuntimeStmt env s₀) @ s; E [{ Φ }]
        else WP (toRuntimeStmt env s₁) @ s; E [{ Φ }] }] ⊢
      WP (toRuntimeStmt env (.ite cond s₀ s₁)) @ s; E [{ Φ }] := by
  simp only [toRuntimeStmt_ite]
  rw [← show (PL.Iris.EctxItem.ite (toRuntimeStmt env s₀) (toRuntimeStmt env s₁)).fillItem
        (toRuntimeOperand env cond) =
      .ite (toRuntimeOperand env cond) (toRuntimeStmt env s₀) (toRuntimeStmt env s₁) from rfl]
  iintro Hc
  iapply (PL.Iris.twp_bind_fillItem (.ite (toRuntimeStmt env s₀) (toRuntimeStmt env s₁)))
  iapply twp.wand $$ Hc
  iintro %w ⟨%n, %hw, Hbr⟩
  subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  by_cases hn : n = 0
  · subst hn
    have hbr_ent : iprop(if (0 : Int) ≠ 0 then WP (toRuntimeStmt env s₀) @ s; E [{ Φ }]
        else WP (toRuntimeStmt env s₁) @ s; E [{ Φ }]) ⊢
        WP (toRuntimeStmt env s₁) @ s; E [{ Φ }] := by simp
    icases hbr_ent $$ Hbr with Hbr'
    iapply PL.Iris.twp_ite_false $$ Hbr'
  · have hbr_ent : iprop(if n ≠ 0 then WP (toRuntimeStmt env s₀) @ s; E [{ Φ }]
        else WP (toRuntimeStmt env s₁) @ s; E [{ Φ }]) ⊢
        WP (toRuntimeStmt env s₀) @ s; E [{ Φ }] := by simp [hn]
    icases hbr_ent $$ Hbr with Hbr'
    iapply (PL.Iris.twp_ite_true hn) $$ Hbr'

/-- `Stmt.ite cond s₀ s₁` (`LTWP`). -/
theorem ltwp_ite {γt : ThreadId} {env : PL.Iris.VarEnv} {cond : Operand} {s₀ s₁ : Stmt} :
    LTWP γt (toRuntimeOperand env cond) s E (fun w =>
      iprop(∃ n : Int, ⌜w = .val (.int n)⌝ ∗
        if n ≠ 0 then LTWP γt (toRuntimeStmt env s₀) s E Φ
        else LTWP γt (toRuntimeStmt env s₁) s E Φ)) ⊢
      LTWP γt (toRuntimeStmt env (.ite cond s₀ s₁)) s E Φ := by
  unfold LTWP
  iintro Hc Hth
  iapply twp_ite
  iapply twp.wand $$ (Hc $$ Hth)
  iintro %w ⟨Hth, %n, %hw, Hbr⟩
  iexists n
  isplit; · ipureintro; exact hw
  by_cases hn : n = 0
  · subst hn
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    iapply Hbr $$ Hth
  · simp only [ne_eq, hn, not_false_eq_true, ↓reduceIte]
    iapply Hbr $$ Hth

/-- `Stmt.ite cond s₀ s₁` (`WP`). -/
theorem wp_ite {env : PL.Iris.VarEnv} {cond : Operand} {s₀ s₁ : Stmt} :
    WP (toRuntimeOperand env cond) @ s; E {{ w,
      ∃ n : Int, ⌜w = .val (.int n)⌝ ∗
        if n ≠ 0 then ▷ WP (toRuntimeStmt env s₀) @ s; E {{ Φ }}
        else ▷ WP (toRuntimeStmt env s₁) @ s; E {{ Φ }} }} ⊢
      WP (toRuntimeStmt env (.ite cond s₀ s₁)) @ s; E {{ Φ }} := by
  simp only [toRuntimeStmt_ite]
  rw [← show (PL.Iris.EctxItem.ite (toRuntimeStmt env s₀) (toRuntimeStmt env s₁)).fillItem
        (toRuntimeOperand env cond) =
      .ite (toRuntimeOperand env cond) (toRuntimeStmt env s₀) (toRuntimeStmt env s₁) from rfl]
  iintro Hc
  iapply (PL.Iris.wp_bind_fillItem (.ite (toRuntimeStmt env s₀) (toRuntimeStmt env s₁)))
  iapply wp_wand $$ Hc
  iintro %w ⟨%n, %hw, Hbr⟩
  subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  by_cases hn : n = 0
  · subst hn
    have hbr_ent : iprop(if (0 : Int) ≠ 0 then ▷ WP (toRuntimeStmt env s₀) @ s; E {{ Φ }}
        else ▷ WP (toRuntimeStmt env s₁) @ s; E {{ Φ }}) ⊢
        ▷ WP (toRuntimeStmt env s₁) @ s; E {{ Φ }} := by simp
    icases hbr_ent $$ Hbr with Hbr'
    iapply PL.Iris.wp_ite_false $$ Hbr'
  · have hbr_ent : iprop(if n ≠ 0 then ▷ WP (toRuntimeStmt env s₀) @ s; E {{ Φ }}
        else ▷ WP (toRuntimeStmt env s₁) @ s; E {{ Φ }}) ⊢
        ▷ WP (toRuntimeStmt env s₀) @ s; E {{ Φ }} := by simp [hn]
    icases hbr_ent $$ Hbr with Hbr'
    iapply (PL.Iris.wp_ite_true hn) $$ Hbr'

/-- `Stmt.ite cond s₀ s₁` (`LWP`). -/
theorem lwp_ite {γt : ThreadId} {env : PL.Iris.VarEnv} {cond : Operand} {s₀ s₁ : Stmt} :
    LWP γt (toRuntimeOperand env cond) s E (fun w =>
      iprop(∃ n : Int, ⌜w = .val (.int n)⌝ ∗
        if n ≠ 0 then ▷ LWP γt (toRuntimeStmt env s₀) s E Φ
        else ▷ LWP γt (toRuntimeStmt env s₁) s E Φ)) ⊢
      LWP γt (toRuntimeStmt env (.ite cond s₀ s₁)) s E Φ := by
  unfold LWP
  iintro Hc Hth
  iapply wp_ite
  iapply wp_wand $$ (Hc $$ Hth)
  iintro %w ⟨Hth, %n, %hw, Hbr⟩
  iexists n
  isplit; · ipureintro; exact hw
  by_cases hn : n = 0
  · subst hn
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    iintro !>; iapply Hbr $$ Hth
  · simp only [ne_eq, hn, not_false_eq_true, ↓reduceIte]
    iintro !>; iapply Hbr $$ Hth

/-- Sum-left tag load step (`LTWP`, 2-step `PL` load, arbitrary mask `E`). -/
theorem ltwp_sum_tag_left {γt : ThreadId} {loc : RtLoc} {dq : DFrac} {v_loc v : Val}
    {vh : ValHole} {τ₁ : Ty} {a : PL.Addr}
    (hlook : v_loc.lookup vh = some (.left v τ₁))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    HasHoleAddr loc v_loc vh a -∗
    (loc ↦llbc[γt]{dq} v_loc) -∗
    ((loc ↦llbc[γt]{dq} v_loc) -∗ Φ (.val [.false])) -∗
    LTWP γt (PL.Iris.Expr.load (.val (.val [.ptr a])) 1) s E Φ := by
  unfold LTWP LLBCThread pointsToLoc
  iintro #Hha Hloc_pt HΦ ⟨%Ω, %hwf, Hloc, Hcells, Hna⟩
  icases ghost_map_lookup $$ Hloc Hloc_pt with %hget
  icases ownStateCells_valCellsOpt_lookup_acc hget $$ Hcells with ⟨Hsz, Hv, Hclose_s⟩
  icases ownValCellsOpt_lookup_self_acc vh hlook hnotShr $$ Hha Hv with ⟨Hu, Hclose_v⟩
  ieval (dsimp only [ownValCells]) at Hu
  icases Hu with ⟨Htag, Hv_rest⟩
  iapply PL.Iris.twp_load_cell $$ Htag
  iintro Htag
  isplitr [Hloc_pt HΦ]
  · iexists Ω
    iframe Hloc Hna
    isplit; · ipureintro; exact hwf
    · iapply Hclose_s $$ Hsz
      iapply Hclose_v
      dsimp only [ownValCells]
      iframe Htag Hv_rest
  · iapply HΦ $$ Hloc_pt

/-- Sum-right tag load step (`LTWP`, 2-step `PL` load, arbitrary mask `E`). -/
theorem ltwp_sum_tag_right {γt : ThreadId} {loc : RtLoc} {dq : DFrac} {v_loc v : Val}
    {vh : ValHole} {τ₀ : Ty} {a : PL.Addr}
    (hlook : v_loc.lookup vh = some (.right v τ₀))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    HasHoleAddr loc v_loc vh a -∗
    (loc ↦llbc[γt]{dq} v_loc) -∗
    ((loc ↦llbc[γt]{dq} v_loc) -∗ Φ (.val [.true])) -∗
    LTWP γt (PL.Iris.Expr.load (.val (.val [.ptr a])) 1) s E Φ := by
  unfold LTWP LLBCThread pointsToLoc
  iintro #Hha Hloc_pt HΦ ⟨%Ω, %hwf, Hloc, Hcells, Hna⟩
  icases ghost_map_lookup $$ Hloc Hloc_pt with %hget
  icases ownStateCells_valCellsOpt_lookup_acc hget $$ Hcells with ⟨Hsz, Hv, Hclose_s⟩
  icases ownValCellsOpt_lookup_self_acc vh hlook hnotShr $$ Hha Hv with ⟨Hu, Hclose_v⟩
  ieval (dsimp only [ownValCells]) at Hu
  icases Hu with ⟨Htag, Hv_rest⟩
  iapply PL.Iris.twp_load_cell $$ Htag
  iintro Htag
  isplitr [Hloc_pt HΦ]
  · iexists Ω
    iframe Hloc Hna
    isplit; · ipureintro; exact hwf
    · iapply Hclose_s $$ Hsz
      iapply Hclose_v
      dsimp only [ownValCells]
      iframe Htag Hv_rest
  · iapply HΦ $$ Hloc_pt

/-- `Stmt.matchSum p s₀ s₁` (`LTWP`, arbitrary mask `E`). -/
theorem ltwp_matchSum {γt : ThreadId} {env : PL.Iris.VarEnv} {p : Place} {s₀ s₁ : Stmt} :
    LTWP γt (toRuntimePlace env p) s E (fun w =>
      iprop(∃ (a : PL.Addr) (loc : RtLoc) (dq : DFrac) (v_loc : Val) (vh : ValHole),
        ⌜w = .val [.ptr a] ∧ vh.insideSharedValue = Bool.false⌝ ∗
        HasHoleAddr loc v_loc vh a ∗
        (loc ↦llbc[γt]{dq} v_loc) ∗
        (match v_loc.lookup vh with
         | some (.left _ _) => (loc ↦llbc[γt]{dq} v_loc) -∗ LTWP γt (toRuntimeStmt env s₀) s E Φ
         | some (.right _ _) => (loc ↦llbc[γt]{dq} v_loc) -∗ LTWP γt (toRuntimeStmt env s₁) s E Φ
         | _ => False))) ⊢
    LTWP γt (toRuntimeStmt env (.matchSum p s₀ s₁)) s E Φ := by
  simp only [toRuntimeStmt_matchSum]
  rw [← show (PL.Iris.EctxItem.ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀)).fillItem
        (.load (toRuntimePlace env p) 1) =
      .ite (.load (toRuntimePlace env p) 1) (toRuntimeStmt env s₁) (toRuntimeStmt env s₀) from rfl]
  iintro Hp
  iapply (ltwp_bind_fillItem (.ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀)))
  rw [← show (PL.Iris.EctxItem.load 1).fillItem (toRuntimePlace env p) =
      .load (toRuntimePlace env p) 1 from rfl]
  iapply (ltwp_bind_fillItem (.load 1))
  iapply ltwp_wand $$ Hp
  iintro %w ⟨%a, %loc, %dq, %v_loc, %vh, %hpure, #Hha, Hloc_pt, Hbr⟩
  obtain ⟨rfl, hnotShr⟩ := hpure
  dsimp only [PL.Iris.EctxItem.fillItem]
  split
  · rename_i hlook
    iapply (ltwp_sum_tag_left hlook hnotShr) $$ Hha Hloc_pt
    iintro Hloc_pt
    unfold LTWP
    iintro Hth
    iapply PL.Iris.twp_ite_false
    iapply Hbr $$ Hloc_pt Hth
  · rename_i hlook
    iapply (ltwp_sum_tag_right hlook hnotShr) $$ Hha Hloc_pt
    iintro Hloc_pt
    unfold LTWP
    iintro Hth
    iapply (PL.Iris.twp_ite_true (by decide))
    iapply Hbr $$ Hloc_pt Hth
  · iexfalso; iexact Hbr

/-- Sum-left tag load step inside `ℓ ↦shr[γt]{q} v_root` (`TWP`, arbitrary mask `E`). -/
theorem twp_shr_sum_tag_left {γt : ThreadId} {q : Qp} {ℓ : Loan} {a_root a : PL.Addr}
    {v_root v : Val} {vh : ValHole} {τ₁ : Ty}
    (hlook : v_root.lookup vh = some (.left v τ₁))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    (ℓ ↦addr a_root) -∗
    HasShrHoleAddr a_root v_root vh a -∗
    (ℓ ↦shr[γt]{q} v_root) -∗
    ((ℓ ↦shr[γt]{q} v_root) -∗ Φ (.val [.false])) -∗
    WP (PL.Iris.Expr.load (.val (.val [.ptr a])) 1) @ s; E [{ Φ }] := by
  iintro #Htok #Hha Hshr HΦ
  icases (shrLoanTok_addr_equiv (a := a_root)).mp $$ [Hshr] with ⟨_, Hcells⟩
  · iframe Htok Hshr
  have hacc := shrValCells_lookup_self_acc_at (GF := GF) (γt := γt) (q := q) (a_root := a_root) (a := a) vh hlook hnotShr
  dsimp only [shrValCells] at hacc
  icases hacc $$ Hha Hcells with ⟨⟨Htag, Hv_rest⟩, Hclose⟩
  iapply PL.Iris.twp_load_cell $$ Htag
  iintro Htag
  ihave Hcells' := Hclose $$ [Htag Hv_rest]
  · iframe Htag Hv_rest
  iapply HΦ
  unfold shrLoanTok; iexists a_root; iframe Htok Hcells'

/-- Sum-left tag load step inside `ℓ ↦shr[γt]{q} v_root` (`LTWP`). -/
theorem ltwp_shr_sum_tag_left {γt : ThreadId} {q : Qp} {ℓ : Loan} {a_root a : PL.Addr}
    {v_root v : Val} {vh : ValHole} {τ₁ : Ty}
    (hlook : v_root.lookup vh = some (.left v τ₁))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    (ℓ ↦addr a_root) -∗
    HasShrHoleAddr a_root v_root vh a -∗
    (ℓ ↦shr[γt]{q} v_root) -∗
    ((ℓ ↦shr[γt]{q} v_root) -∗ Φ (.val [.false])) -∗
    LTWP γt (PL.Iris.Expr.load (.val (.val [.ptr a])) 1) s E Φ := by
  unfold LTWP
  iintro #Htok #Hha Hshr HΦ Hth
  iapply (twp_shr_sum_tag_left hlook hnotShr) $$ Htok Hha Hshr
  iintro Hshr'
  iframe Hth
  iapply HΦ $$ Hshr'

/-- Sum-right tag load step inside `ℓ ↦shr[γt]{q} v_root` (`TWP`, arbitrary mask `E`). -/
theorem twp_shr_sum_tag_right {γt : ThreadId} {q : Qp} {ℓ : Loan} {a_root a : PL.Addr}
    {v_root v : Val} {vh : ValHole} {τ₀ : Ty}
    (hlook : v_root.lookup vh = some (.right v τ₀))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    (ℓ ↦addr a_root) -∗
    HasShrHoleAddr a_root v_root vh a -∗
    (ℓ ↦shr[γt]{q} v_root) -∗
    ((ℓ ↦shr[γt]{q} v_root) -∗ Φ (.val [.true])) -∗
    WP (PL.Iris.Expr.load (.val (.val [.ptr a])) 1) @ s; E [{ Φ }] := by
  iintro #Htok #Hha Hshr HΦ
  icases (shrLoanTok_addr_equiv (a := a_root)).mp $$ [Hshr] with ⟨_, Hcells⟩
  · iframe Htok Hshr
  have hacc := shrValCells_lookup_self_acc_at (GF := GF) (γt := γt) (q := q) (a_root := a_root) (a := a) vh hlook hnotShr
  dsimp only [shrValCells] at hacc
  icases hacc $$ Hha Hcells with ⟨⟨Htag, Hv_rest⟩, Hclose⟩
  iapply PL.Iris.twp_load_cell $$ Htag
  iintro Htag
  ihave Hcells' := Hclose $$ [Htag Hv_rest]
  · iframe Htag Hv_rest
  iapply HΦ
  unfold shrLoanTok; iexists a_root; iframe Htok Hcells'

/-- Sum-right tag load step inside `ℓ ↦shr[γt]{q} v_root` (`LTWP`). -/
theorem ltwp_shr_sum_tag_right {γt : ThreadId} {q : Qp} {ℓ : Loan} {a_root a : PL.Addr}
    {v_root v : Val} {vh : ValHole} {τ₀ : Ty}
    (hlook : v_root.lookup vh = some (.right v τ₀))
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    (ℓ ↦addr a_root) -∗
    HasShrHoleAddr a_root v_root vh a -∗
    (ℓ ↦shr[γt]{q} v_root) -∗
    ((ℓ ↦shr[γt]{q} v_root) -∗ Φ (.val [.true])) -∗
    LTWP γt (PL.Iris.Expr.load (.val (.val [.ptr a])) 1) s E Φ := by
  unfold LTWP
  iintro #Htok #Hha Hshr HΦ Hth
  iapply (twp_shr_sum_tag_right hlook hnotShr) $$ Htok Hha Hshr
  iintro Hshr'
  iframe Hth
  iapply HΦ $$ Hshr'

/-- `Stmt.matchSum p s₀ s₁` through `ℓ ↦shr[γt]{q} v_root` (`TWP`). -/
theorem twp_shr_matchSum {γt : ThreadId} {env : PL.Iris.VarEnv} {p : Place} {s₀ s₁ : Stmt} :
    WP (toRuntimePlace env p) @ s; E [{ w,
      ∃ (a a_root : PL.Addr) (q : Qp) (ℓ : Loan) (v_root : Val) (vh : ValHole),
        ⌜w = .val [.ptr a] ∧ vh.insideSharedValue = Bool.false⌝ ∗
        (ℓ ↦addr a_root) ∗
        HasShrHoleAddr a_root v_root vh a ∗
        (ℓ ↦shr[γt]{q} v_root) ∗
        (match v_root.lookup vh with
         | some (.left _ _) => (ℓ ↦shr[γt]{q} v_root) -∗ WP (toRuntimeStmt env s₀) @ s; E [{ Φ }]
         | some (.right _ _) => (ℓ ↦shr[γt]{q} v_root) -∗ WP (toRuntimeStmt env s₁) @ s; E [{ Φ }]
         | _ => False) }] ⊢
    WP (toRuntimeStmt env (.matchSum p s₀ s₁)) @ s; E [{ Φ }] := by
  simp only [toRuntimeStmt_matchSum]
  rw [← show (PL.Iris.EctxItem.ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀)).fillItem
        (.load (toRuntimePlace env p) 1) =
      .ite (.load (toRuntimePlace env p) 1) (toRuntimeStmt env s₁) (toRuntimeStmt env s₀) from rfl]
  iintro Hp
  iapply (PL.Iris.twp_bind_fillItem (.ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀)))
  rw [← show (PL.Iris.EctxItem.load 1).fillItem (toRuntimePlace env p) =
      .load (toRuntimePlace env p) 1 from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.load 1))
  iapply twp.wand $$ Hp
  iintro %w ⟨%a, %a_root, %q, %ℓ, %v_root, %vh, %hpure, #Htok, #Hha, Hshr, Hbr⟩
  obtain ⟨rfl, hnotShr⟩ := hpure
  dsimp only [PL.Iris.EctxItem.fillItem]
  split
  · rename_i hlook
    iapply (twp_shr_sum_tag_left hlook hnotShr) $$ Htok Hha Hshr
    iintro Hshr
    iapply PL.Iris.twp_ite_false
    iapply Hbr $$ Hshr
  · rename_i hlook
    iapply (twp_shr_sum_tag_right hlook hnotShr) $$ Htok Hha Hshr
    iintro Hshr
    iapply (PL.Iris.twp_ite_true (by decide))
    iapply Hbr $$ Hshr
  · iexfalso; iexact Hbr

/-- `Stmt.matchSum p s₀ s₁` through `ℓ ↦shr[γt]{q} v_root` (`LTWP`). -/
theorem ltwp_shr_matchSum {γt : ThreadId} {env : PL.Iris.VarEnv} {p : Place} {s₀ s₁ : Stmt} :
    LTWP γt (toRuntimePlace env p) s E (fun w =>
      iprop(∃ (a a_root : PL.Addr) (q : Qp) (ℓ : Loan) (v_root : Val) (vh : ValHole),
        ⌜w = .val [.ptr a] ∧ vh.insideSharedValue = Bool.false⌝ ∗
        (ℓ ↦addr a_root) ∗
        HasShrHoleAddr a_root v_root vh a ∗
        (ℓ ↦shr[γt]{q} v_root) ∗
        (match v_root.lookup vh with
         | some (.left _ _) => (ℓ ↦shr[γt]{q} v_root) -∗ LTWP γt (toRuntimeStmt env s₀) s E Φ
         | some (.right _ _) => (ℓ ↦shr[γt]{q} v_root) -∗ LTWP γt (toRuntimeStmt env s₁) s E Φ
         | _ => False))) ⊢
    LTWP γt (toRuntimeStmt env (.matchSum p s₀ s₁)) s E Φ := by
  simp only [toRuntimeStmt_matchSum]
  rw [← show (PL.Iris.EctxItem.ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀)).fillItem
        (.load (toRuntimePlace env p) 1) =
      .ite (.load (toRuntimePlace env p) 1) (toRuntimeStmt env s₁) (toRuntimeStmt env s₀) from rfl]
  iintro Hp
  iapply (ltwp_bind_fillItem (.ite (toRuntimeStmt env s₁) (toRuntimeStmt env s₀)))
  rw [← show (PL.Iris.EctxItem.load 1).fillItem (toRuntimePlace env p) =
      .load (toRuntimePlace env p) 1 from rfl]
  iapply (ltwp_bind_fillItem (.load 1))
  iapply ltwp_wand $$ Hp
  iintro %w ⟨%a, %a_root, %q, %ℓ, %v_root, %vh, %hpure, #Htok, #Hha, Hshr, Hbr⟩
  obtain ⟨rfl, hnotShr⟩ := hpure
  dsimp only [PL.Iris.EctxItem.fillItem]
  split
  · rename_i hlook
    iapply (ltwp_shr_sum_tag_left hlook hnotShr) $$ Htok Hha Hshr
    iintro Hshr
    unfold LTWP; iintro Hth
    iapply PL.Iris.twp_ite_false
    iapply Hbr $$ Hshr Hth
  · rename_i hlook
    iapply (ltwp_shr_sum_tag_right hlook hnotShr) $$ Htok Hha Hshr
    iintro Hshr
    unfold LTWP; iintro Hth
    iapply (PL.Iris.twp_ite_true (by decide))
    iapply Hbr $$ Hshr Hth
  · iexfalso; iexact Hbr

/-- Output pointer step (`LTWP`, arbitrary mask `E`): given `(a.blockId) ↦var[γt]{dq} v_blk`
    with `a.offset ≤ v_blk.sizeof`, `.output (.val (.val [.ptr a]))` steps to `.unit`. -/
theorem ltwp_output_ptr {γt : ThreadId} {a : PL.Addr} {dq : DFrac} {v_blk : Val}
    (hbound : a.offset ≤ v_blk.sizeof) :
    (a.blockId ↦var[γt]{dq} v_blk) -∗
    ((a.blockId ↦var[γt]{dq} v_blk) -∗ Φ .unit) -∗
    LTWP γt (PL.Iris.Expr.output (.val (.val [.ptr a]))) s E Φ := by
  unfold LTWP LLBCThread pointsToVar pointsToLoc
  iintro Hblk_pt HΦ ⟨%Ω, %hwf, Hloc, Hcells, Hna⟩
  icases ghost_map_lookup $$ Hloc Hblk_pt with %hget
  icases ownStateCells_valCellsOpt_lookup_acc hget $$ Hcells with ⟨Hsz, Hv, Hclose_s⟩
  ieval (dsimp only [locSizeTok]) at Hsz
  iapply (PL.Iris.twp_output hbound) $$ Hsz
  iintro Hsz
  isplitr [Hblk_pt HΦ]
  · iexists Ω
    iframe Hloc Hna
    isplit; · ipureintro; exact hwf
    · have hsz_ent : (a.blockId ↦sz v_blk.sizeof) ⊢@{IProp GF} locSizeTok (RtLoc.block a.blockId) v_blk.sizeof :=
        .refl _
      icases hsz_ent $$ Hsz with Hsz'
      iapply Hclose_s $$ Hsz' Hv
  · iapply HΦ $$ Hblk_pt

/-- `Stmt.output p` (`LTWP`, arbitrary mask `E`): evaluates `p` to `.val [.ptr a]` and steps to `.unit`. -/
theorem ltwp_output {γt : ThreadId} {env : PL.Iris.VarEnv} {p : Place} :
    LTWP γt (toRuntimePlace env p) s E (fun w =>
      iprop(∃ (a : PL.Addr) (dq : DFrac) (v_blk : Val),
        ⌜w = .val [.ptr a] ∧ a.offset ≤ v_blk.sizeof⌝ ∗
        (a.blockId ↦var[γt]{dq} v_blk) ∗
        ((a.blockId ↦var[γt]{dq} v_blk) -∗ Φ .unit))) ⊢
    LTWP γt (toRuntimeStmt env (.output p)) s E Φ := by
  simp only [toRuntimeStmt_output]
  rw [← show PL.Iris.EctxItem.output.fillItem (toRuntimePlace env p) =
      .output (toRuntimePlace env p) from rfl]
  iintro Hp
  iapply (ltwp_bind_fillItem .output)
  iapply ltwp_wand $$ Hp
  iintro %w ⟨%a, %dq, %v_blk, %hpure, Hblk_pt, HΦ⟩
  obtain ⟨rfl, hbound⟩ := hpure
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (ltwp_output_ptr hbound) $$ Hblk_pt HΦ

/-- `Stmt.loop body` unfolding rule (`TWP`). -/
theorem twp_loop {env : PL.Iris.VarEnv} {body : Stmt} :
    WP (toRuntimeStmt env body) @ s; E [{ w,
      match w with
      | .val v => WP (PL.Iris.Expr.loop (.val (.val v)) (toRuntimeStmt env body)) @ s; E [{ Φ }]
      | .eff (.brk 0) => Φ .unit
      | .eff (.brk (i + 1)) => Φ (.eff (.brk i))
      | .eff (.cont 0) => WP (toRuntimeStmt env (.loop body)) @ s; E [{ Φ }]
      | .eff (.cont (i + 1)) => Φ (.eff (.cont i))
      | .eff .panic => Φ (.eff .panic)
      | .eff .abort => Φ (.eff .abort)
      | .eff .ret => Φ (.eff .ret) }] ⊢
      WP (toRuntimeStmt env (.loop body)) @ s; E [{ Φ }] := by
  simp only [toRuntimeStmt_loop]
  rw [← show (PL.Iris.EctxItem.loop (toRuntimeStmt env body)).fillItem (toRuntimeStmt env body) =
      .loop (toRuntimeStmt env body) (toRuntimeStmt env body) from rfl]
  iintro Hbody
  iapply (PL.Iris.twp_bind_fillItem (.loop (toRuntimeStmt env body)))
  iapply twp.wand $$ Hbody
  iintro %w Hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  cases w with
  | val v => iexact Hw
  | eff eff =>
    cases eff with
    | brk i =>
      cases i with
      | zero => iapply PL.Iris.twp_loop_brk_zero $$ Hw
      | succ i => iapply PL.Iris.twp_loop_brk_succ $$ Hw
    | cont i =>
      cases i with
      | zero => iapply PL.Iris.twp_loop_cont_zero $$ Hw
      | succ i => iapply PL.Iris.twp_loop_cont_succ $$ Hw
    | panic => iapply PL.Iris.twp_loop_panic $$ Hw
    | abort => iapply PL.Iris.twp_loop_abort $$ Hw
    | ret => iapply PL.Iris.twp_loop_ret $$ Hw

/-- `Stmt.loop body` unfolding rule (`LTWP`). -/
theorem ltwp_loop {γt : ThreadId} {env : PL.Iris.VarEnv} {body : Stmt} :
    LTWP γt (toRuntimeStmt env body) s E (fun w =>
      match w with
      | .val v => LTWP γt (PL.Iris.Expr.loop (.val (.val v)) (toRuntimeStmt env body)) s E Φ
      | .eff (.brk 0) => Φ .unit
      | .eff (.brk (i + 1)) => Φ (.eff (.brk i))
      | .eff (.cont 0) => LTWP γt (toRuntimeStmt env (.loop body)) s E Φ
      | .eff (.cont (i + 1)) => Φ (.eff (.cont i))
      | .eff .panic => Φ (.eff .panic)
      | .eff .abort => Φ (.eff .abort)
      | .eff .ret => Φ (.eff .ret)) ⊢
      LTWP γt (toRuntimeStmt env (.loop body)) s E Φ := by
  unfold LTWP
  iintro Hbody Hth
  iapply twp_loop
  iapply twp.wand $$ (Hbody $$ Hth)
  iintro %w ⟨Hth, Hw⟩
  cases w with
  | val v => iapply Hw $$ Hth
  | eff eff =>
    cases eff with
    | brk i => cases i <;> (dsimp only; iframe Hth Hw)
    | cont i =>
      cases i with
      | zero => iapply Hw $$ Hth
      | succ i => dsimp only; iframe Hth Hw
    | panic => dsimp only; iframe Hth Hw
    | abort => dsimp only; iframe Hth Hw
    | ret => dsimp only; iframe Hth Hw

/-- `Stmt.loop body` unfolding rule (`WP`). -/
theorem wp_loop {env : PL.Iris.VarEnv} {body : Stmt} :
    WP (toRuntimeStmt env body) @ s; E {{ w,
      match w with
      | .val v => WP (PL.Iris.Expr.loop (.val (.val v)) (toRuntimeStmt env body)) @ s; E {{ Φ }}
      | .eff (.brk 0) => ▷ Φ .unit
      | .eff (.brk (i + 1)) => ▷ Φ (.eff (.brk i))
      | .eff (.cont 0) => ▷ WP (toRuntimeStmt env (.loop body)) @ s; E {{ Φ }}
      | .eff (.cont (i + 1)) => ▷ Φ (.eff (.cont i))
      | .eff .panic => ▷ Φ (.eff .panic)
      | .eff .abort => ▷ Φ (.eff .abort)
      | .eff .ret => ▷ Φ (.eff .ret) }} ⊢
      WP (toRuntimeStmt env (.loop body)) @ s; E {{ Φ }} := by
  simp only [toRuntimeStmt_loop]
  rw [← show (PL.Iris.EctxItem.loop (toRuntimeStmt env body)).fillItem (toRuntimeStmt env body) =
      .loop (toRuntimeStmt env body) (toRuntimeStmt env body) from rfl]
  iintro Hbody
  iapply (PL.Iris.wp_bind_fillItem (.loop (toRuntimeStmt env body)))
  iapply wp_wand $$ Hbody
  iintro %w Hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  cases w with
  | val v => iexact Hw
  | eff eff =>
    cases eff with
    | brk i =>
      cases i with
      | zero => iapply PL.Iris.wp_loop_brk_zero $$ Hw
      | succ i => iapply PL.Iris.wp_loop_brk_succ $$ Hw
    | cont i =>
      cases i with
      | zero => iapply PL.Iris.wp_loop_cont_zero $$ Hw
      | succ i => iapply PL.Iris.wp_loop_cont_succ $$ Hw
    | panic => iapply PL.Iris.wp_loop_panic $$ Hw
    | abort => iapply PL.Iris.wp_loop_abort $$ Hw
    | ret => iapply PL.Iris.wp_loop_ret $$ Hw

/-- `Stmt.loop body` unfolding rule (`LWP`). -/
theorem lwp_loop {γt : ThreadId} {env : PL.Iris.VarEnv} {body : Stmt} :
    LWP γt (toRuntimeStmt env body) s E (fun w =>
      match w with
      | .val v => LWP γt (PL.Iris.Expr.loop (.val (.val v)) (toRuntimeStmt env body)) s E Φ
      | .eff (.brk 0) => iprop(▷ Φ .unit)
      | .eff (.brk (i + 1)) => iprop(▷ Φ (.eff (.brk i)))
      | .eff (.cont 0) => iprop(▷ LWP γt (toRuntimeStmt env (.loop body)) s E Φ)
      | .eff (.cont (i + 1)) => iprop(▷ Φ (.eff (.cont i)))
      | .eff .panic => iprop(▷ Φ (.eff .panic))
      | .eff .abort => iprop(▷ Φ (.eff .abort))
      | .eff .ret => iprop(▷ Φ (.eff .ret))) ⊢
      LWP γt (toRuntimeStmt env (.loop body)) s E Φ := by
  unfold LWP
  iintro Hbody Hth
  iapply wp_loop
  iapply wp_wand $$ (Hbody $$ Hth)
  iintro %w ⟨Hth, Hw⟩
  cases w with
  | val v => iapply Hw $$ Hth
  | eff eff =>
    cases eff with
    | brk i =>
      cases i with
      | zero => iintro !>; iframe Hth Hw
      | succ i => iintro !>; iframe Hth Hw
    | cont i =>
      cases i with
      | zero => iintro !>; iapply Hw $$ Hth
      | succ i => iintro !>; iframe Hth Hw
    | panic => iintro !>; iframe Hth Hw
    | abort => iintro !>; iframe Hth Hw
    | ret => iintro !>; iframe Hth Hw

/-- Assign store step (`LTWP`, 2-step `PL` store, arbitrary mask `E`) when `v_new` is held in
    an anonymous location `u_src ↦anon[γt] v_new`:
    writes `vs` at `a`, updates `loc ↦llbc[γt] v_loc` to `loc ↦llbc[γt] v_loc'`, and moves the
    overwritten value `v_old` into `u_src ↦anon[γt] v_old`. -/
theorem ltwp_assign_from_anon_store {γt : ThreadId} {loc : RtLoc} {u_src : Unnamed}
    {v_loc v_loc' v_old v_new : Val} {vh : ValHole} {a : PL.Addr} {vs : PL.PLVal}
    (hlook : v_loc.lookup vh = some v_old)
    (hloan_old : v_old.hasOuterLoan = Bool.false)
    (hupd : v_loc.update vh v_new = some v_loc')
    (hsz : v_new.sizeof = v_old.sizeof)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    HasHoleAddr loc v_loc vh a -∗
    HasValConcretizes v_new vs -∗
    (loc ↦llbc[γt] v_loc) -∗
    (u_src ↦anon[γt] v_new) -∗
    ((loc ↦llbc[γt] v_loc') -∗ (u_src ↦anon[γt] v_old) -∗ Φ .unit) -∗
    LTWP γt (PL.Iris.Expr.store (.val (.val [.ptr a])) (.val (.val vs))) s E Φ := by
  unfold LTWP LLBCThread pointsToAnon pointsToLoc
  iintro #Hha #Hvc Hloc_pt Hanon_pt HΦ ⟨%Ω, %hwf, Hloc, Hcells, Hna⟩
  icases ghost_map_elem_ne $$ Hloc_pt Hanon_pt with %hne
  icases ghost_map_lookup $$ Hloc Hloc_pt with %hget_loc
  icases ghost_map_lookup $$ Hloc Hanon_pt with %hget_anon
  have hisLLBC_loc : v_loc.isLLBC = Bool.true := hwf loc v_loc hget_loc
  have hisLLBC_new : v_new.isLLBC = Bool.true := hwf (.anon u_src) v_new hget_anon
  have hisLLBC_old : v_old.isLLBC = Bool.true := Val.lookup_isLLBC hisLLBC_loc hlook
  have hisLLBC_loc' : v_loc'.isLLBC = Bool.true := Val.update_isLLBC hisLLBC_loc hisLLBC_new hupd
  have hsz_loc' : v_loc'.sizeof = v_loc.sizeof := Val.update_sizeof_eq hlook hupd hsz
  have hacc₂ := ownStateCells_insert_acc₂ (GF := GF) (γt := γt) hne.symm hget_anon hget_loc
  unfold locCells at hacc₂
  have h_anon_opt : ownValCellsOpt (GF := GF) γt (RtLoc.anon u_src).toAddr? v_new =
      ownValCellsNoAddr γt v_new := rfl
  rw [h_anon_opt] at hacc₂
  icases hacc₂ $$ Hcells with ⟨⟨_, Hno_new⟩, ⟨Hsz_loc, Hv_loc⟩, Hclose₂⟩
  icases ownValCellsOpt_lookup_addr_acc vh hlook hnotShr $$ Hha Hv_loc with ⟨Hv_old, Hclose_v⟩
  icases valCells_split_concretizes hloan_old $$ Hv_old with ⟨⟨%old_vs, #Hvc_old, Hsl⟩, Hno_old⟩
  icases HasValConcretizes.length_eq $$ Hvc with %hlen_new
  icases HasValConcretizes.length_eq $$ Hvc_old with %hlen_old
  icases HasValConcretizes.ne_nil $$ Hvc_old with %hne_old
  have hlen_eq : vs.length = old_vs.length := by rw [hlen_new, hlen_old, hsz]
  iapply twp.twp_fupd
  iapply (PL.Iris.twp_store hne_old hlen_eq) $$ Hsl
  iintro Hsl'
  imod (ghost_map_update v_old) $$ Hloc Hanon_pt with ⟨Hloc₁, Hanon_pt'⟩
  imod (ghost_map_update v_loc') $$ Hloc₁ Hloc_pt with ⟨Hloc₂, Hloc_pt'⟩
  imodintro
  isplitr [Hloc_pt' Hanon_pt' HΦ]
  · iexists ((Ω.set (.anon u_src) v_old).set loc v_loc')
    iframe Hna
    isplit; · ipureintro; exact RtStateWF.update_loc₂ hwf hisLLBC_old hisLLBC_loc'
    isplitl [Hloc₂]
    · dsimp only [RtStateLLBC.set]; iexact Hloc₂
    · iapply Hclose₂ $$ %v_old %v_loc' [Hno_old]
      · dsimp only [locSizeTok, RtLoc.toAddr?, ownValCellsOpt]
        iframe Hno_old
      · rw [hsz_loc']
        iframe Hsz_loc
        iapply Hclose_v $$ %v_new %v_loc' []
        · ipureintro; exact ⟨hsz, hupd⟩
        · iapply valCells_join_concretizes
          iframe Hvc Hsl' Hno_new
  · iapply HΦ $$ Hloc_pt' Hanon_pt'

/-- `Stmt.assign p rv` (`LTWP`, arbitrary mask `E`) when `rv` produces `v_new` in `u_src ↦anon[γt] v_new`. -/
theorem ltwp_assign_from_anon {γt : ThreadId} {env : PL.Iris.VarEnv} {p : Place} {rv : Rval} :
    LTWP γt (toRuntimeRval env rv) s E (fun w_rv =>
      iprop(∃ (vs : PL.PLVal) (u_src : Unnamed) (v_new : Val),
        ⌜w_rv = .val vs⌝ ∗
        HasValConcretizes v_new vs ∗
        (u_src ↦anon[γt] v_new) ∗
        LTWP γt (toRuntimePlace env p) s E (fun w_p =>
          iprop(∃ (a : PL.Addr) (loc : RtLoc) (v_loc v_loc' v_old : Val) (vh : ValHole),
            ⌜w_p = .val [.ptr a] ∧ v_loc.lookup vh = some v_old ∧
              v_old.hasOuterLoan = Bool.false ∧ v_loc.update vh v_new = some v_loc' ∧
              v_new.sizeof = v_old.sizeof ∧ vh.insideSharedValue = Bool.false⌝ ∗
            HasHoleAddr loc v_loc vh a ∗
            (loc ↦llbc[γt] v_loc) ∗
            ((loc ↦llbc[γt] v_loc') -∗ (u_src ↦anon[γt] v_old) -∗ Φ .unit))))) ⊢
    LTWP γt (toRuntimeStmt env (.assign p rv)) s E Φ := by
  simp only [toRuntimeStmt_assign]
  rw [← show (PL.Iris.EctxItem.storeR (toRuntimePlace env p)).fillItem (toRuntimeRval env rv) =
      .store (toRuntimePlace env p) (toRuntimeRval env rv) from rfl]
  iintro Hrv
  iapply (ltwp_bind_fillItem (.storeR (toRuntimePlace env p)))
  iapply ltwp_wand $$ Hrv
  iintro %w_rv ⟨%vs, %u_src, %v_new, %hw_rv, #Hvc, Hanon_pt, Hp⟩
  subst hw_rv
  dsimp only [PL.Iris.EctxItem.fillItem]
  rw [← show (PL.Iris.EctxItem.storeL vs).fillItem (toRuntimePlace env p) =
      .store (toRuntimePlace env p) (.val (.val vs)) from rfl]
  iapply (ltwp_bind_fillItem (.storeL vs))
  iapply ltwp_wand $$ [Hp] [Hanon_pt]
  · iexact Hp
  · iintro %w_p ⟨%a, %loc, %v_loc, %v_loc', %v_old, %vh, %hpure, #Hha, Hloc_pt, HΦ⟩
    obtain ⟨rfl, hlook, hloan_old, hupd, hsz, hnotShr⟩ := hpure
    dsimp only [PL.Iris.EctxItem.fillItem]
    iapply (ltwp_assign_from_anon_store hlook hloan_old hupd hsz hnotShr) $$
      Hha Hvc Hloc_pt Hanon_pt HΦ

/-- Assign store step (`LTWP`, 2-step `PL` store, arbitrary mask `E`) directly from detached
    `ownVal γt v_new vs`: writes `vs` at `a`, updates `loc ↦llbc[γt] v_loc` to `loc ↦llbc[γt] v_loc'`,
    and returns the overwritten value `v_old` as `u_old ↦anon[γt] v_old` (or `ownVal` via unpack). -/
theorem ltwp_assign_from_ownVal_store {γt : ThreadId} {loc : RtLoc}
    {v_loc v_loc' v_old v_new : Val} {vh : ValHole} {a : PL.Addr} {vs : PL.PLVal}
    (hlook : v_loc.lookup vh = some v_old)
    (hloan_old : v_old.hasOuterLoan = Bool.false)
    (hupd : v_loc.update vh v_new = some v_loc')
    (hsz : v_new.sizeof = v_old.sizeof)
    (hisLLBC_new : v_new.isLLBC = Bool.true)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    HasHoleAddr loc v_loc vh a -∗
    ownVal γt v_new vs -∗
    (loc ↦llbc[γt] v_loc) -∗
    (∀ u_old, (loc ↦llbc[γt] v_loc') -∗ (u_old ↦anon[γt] v_old) -∗ Φ .unit) -∗
    LTWP γt (PL.Iris.Expr.store (.val (.val [.ptr a])) (.val (.val vs))) s E Φ := by
  unfold ownVal LTWP LLBCThread pointsToAnon pointsToLoc
  iintro #Hha ⟨#Hvc, Hno_new⟩ Hloc_pt HΦ ⟨%Ω, %hwf, Hloc, Hcells, Hna⟩
  icases ghost_map_lookup $$ Hloc Hloc_pt with %hget_loc
  have hisLLBC_loc : v_loc.isLLBC = Bool.true := hwf loc v_loc hget_loc
  have hisLLBC_old : v_old.isLLBC = Bool.true := Val.lookup_isLLBC hisLLBC_loc hlook
  have hisLLBC_loc' : v_loc'.isLLBC = Bool.true := Val.update_isLLBC hisLLBC_loc hisLLBC_new hupd
  have hsz_loc' : v_loc'.sizeof = v_loc.sizeof := Val.update_sizeof_eq hlook hupd hsz
  have hacc := ownStateCells_insert_acc (GF := GF) (γt := γt) hget_loc
  unfold locCells at hacc
  icases hacc $$ Hcells with ⟨⟨Hsz_loc, Hv_loc⟩, Hclose_s⟩
  icases ownValCellsOpt_lookup_addr_acc vh hlook hnotShr $$ Hha Hv_loc with ⟨Hv_old, Hclose_v⟩
  icases valCells_split_concretizes hloan_old $$ Hv_old with ⟨⟨%old_vs, #Hvc_old, Hsl⟩, Hno_old⟩
  icases HasValConcretizes.length_eq $$ Hvc with %hlen_new
  icases HasValConcretizes.length_eq $$ Hvc_old with %hlen_old
  icases HasValConcretizes.ne_nil $$ Hvc_old with %hne_old
  have hlen_eq : vs.length = old_vs.length := by rw [hlen_new, hlen_old, hsz]
  iapply twp.twp_fupd
  iapply (PL.Iris.twp_store hne_old hlen_eq) $$ Hsl
  iintro Hsl'
  let u_old := Ω.freshAnon
  have hfresh : Ω (.anon u_old) = none := Ω.get?_freshAnon
  have hne_loc : (RtLoc.anon u_old) ≠ loc := by
    rintro heq; have hget' : Ω (.anon u_old) = some v_loc := heq ▸ hget_loc
    rw [hfresh] at hget'; cases hget'
  have hfresh' : (Ω.set loc v_loc') (.anon u_old) = none := by
    rw [RtStateLLBC.set_ne _ _ hne_loc, hfresh]
  imod (ghost_map_update v_loc') $$ Hloc Hloc_pt with ⟨Hloc₁, Hloc_pt'⟩
  imod (ghost_map_insert (.anon u_old) v_old hfresh') $$ Hloc₁ with ⟨Hloc₂, Hanon_pt⟩
  imodintro
  isplitr [Hloc_pt' Hanon_pt HΦ]
  · iexists ((Ω.set loc v_loc').set (.anon u_old) v_old)
    iframe Hna
    isplit; · ipureintro; exact RtStateWF.update_loc₂ hwf hisLLBC_loc' hisLLBC_old
    isplitl [Hloc₂]
    · dsimp only [RtStateLLBC.set]; iexact Hloc₂
    · iapply (ownStateCells_insert hfresh').mpr
      isplitl [Hno_old]
      · unfold locCells locSizeTok RtLoc.toAddr? ownValCellsOpt
        isplit; · ipureintro; trivial
        · iexact Hno_old
      · iapply Hclose_s $$ %v_loc'
        rw [hsz_loc']
        iframe Hsz_loc
        iapply Hclose_v $$ %v_new %v_loc' []
        · ipureintro; exact ⟨hsz, hupd⟩
        · iapply valCells_join_concretizes
          iframe Hvc Hsl' Hno_new
  · iapply HΦ $$ %u_old Hloc_pt' Hanon_pt

/-- Assign store step (`LTWP`, 2-step `PL` store, arbitrary mask `E`) for any copyable value `v_new`. -/
theorem ltwp_assign_store {γt : ThreadId} {loc : RtLoc}
    {v_loc v_loc' v_old v_new : Val} {vh : ValHole} {a : PL.Addr} {vs : PL.PLVal}
    (hlook : v_loc.lookup vh = some v_old)
    (hloan_old : v_old.hasOuterLoan = Bool.false)
    (hupd : v_loc.update vh v_new = some v_loc')
    (hsz : v_new.sizeof = v_old.sizeof)
    (hisLLBC_new : v_new.isLLBC = Bool.true)
    (hcopy_new : CopyVal v_new v_new)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    HasHoleAddr loc v_loc vh a -∗
    HasValConcretizes v_new vs -∗
    (loc ↦llbc[γt] v_loc) -∗
    (∀ u_anon, (loc ↦llbc[γt] v_loc') -∗ (u_anon ↦anon[γt] v_old) -∗ Φ .unit) -∗
    LTWP γt (PL.Iris.Expr.store (.val (.val [.ptr a])) (.val (.val vs))) s E Φ := by
  iintro #Hha #Hvc Hloc_pt HΦ
  ihave Hown : ownVal γt v_new vs $$ [Hvc]
  · unfold ownVal; iframe Hvc
    iapply (ownValCellsNoAddr_of_hasValConcretizes hisLLBC_new hcopy_new) $$ Hvc
  iapply (ltwp_assign_from_ownVal_store hlook hloan_old hupd hsz hisLLBC_new hnotShr) $$ Hha Hown Hloc_pt HΦ

/-- `Stmt.assign p rv` (`LTWP`, arbitrary mask `E`) for any copyable value `v_new`. -/
theorem ltwp_assign {γt : ThreadId} {env : PL.Iris.VarEnv} {p : Place} {rv : Rval} :
    LTWP γt (toRuntimeRval env rv) s E (fun w_rv =>
      iprop(∃ (vs : PL.PLVal) (v_new : Val),
        ⌜w_rv = .val vs ∧ v_new.isLLBC = Bool.true ∧ CopyVal v_new v_new⌝ ∗
        HasValConcretizes v_new vs ∗
        LTWP γt (toRuntimePlace env p) s E (fun w_p =>
          iprop(∃ (a : PL.Addr) (loc : RtLoc) (v_loc v_loc' v_old : Val) (vh : ValHole),
            ⌜w_p = .val [.ptr a] ∧ v_loc.lookup vh = some v_old ∧
              v_old.hasOuterLoan = Bool.false ∧ v_loc.update vh v_new = some v_loc' ∧
              v_new.sizeof = v_old.sizeof ∧ vh.insideSharedValue = Bool.false⌝ ∗
            HasHoleAddr loc v_loc vh a ∗
            (loc ↦llbc[γt] v_loc) ∗
            (∀ u_anon, (loc ↦llbc[γt] v_loc') -∗ (u_anon ↦anon[γt] v_old) -∗ Φ .unit))))) ⊢
    LTWP γt (toRuntimeStmt env (.assign p rv)) s E Φ := by
  simp only [toRuntimeStmt_assign]
  rw [← show (PL.Iris.EctxItem.storeR (toRuntimePlace env p)).fillItem (toRuntimeRval env rv) =
      .store (toRuntimePlace env p) (toRuntimeRval env rv) from rfl]
  iintro Hrv
  iapply (ltwp_bind_fillItem (.storeR (toRuntimePlace env p)))
  iapply ltwp_wand $$ Hrv
  iintro %w_rv ⟨%vs, %v_new, %hpure_rv, #Hvc, Hp⟩
  obtain ⟨rfl, hisLLBC_new, hcopy_new⟩ := hpure_rv
  dsimp only [PL.Iris.EctxItem.fillItem]
  rw [← show (PL.Iris.EctxItem.storeL vs).fillItem (toRuntimePlace env p) =
      .store (toRuntimePlace env p) (.val (.val vs)) from rfl]
  iapply (ltwp_bind_fillItem (.storeL vs))
  iapply ltwp_wand $$ Hp
  iintro %w_p ⟨%a, %loc, %v_loc, %v_loc', %v_old, %vh, %hpure, #Hha, Hloc_pt, HΦ⟩
  obtain ⟨rfl, hlook, hloan_old, hupd, hsz, hnotShr⟩ := hpure
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (ltwp_assign_store hlook hloan_old hupd hsz hisLLBC_new hcopy_new hnotShr) $$
    Hha Hvc Hloc_pt HΦ

/-! ### Call-Frame Block Registration & Unregistration on `LLBCThread γt` -/

/-- Type of a runtime `LLBC.Val` (preserving `sizeof`). -/
def _root_.LeanDev.LLBC.Val.ty : Val → Ty
  | .lit (.bool _) => .bool
  | .lit (.int _) => .int
  | .lit .unit => .unit
  | .bot τ | .loanMut _ τ => τ
  | .pair v₀ v₁ => .pair v₀.ty v₁.ty
  | .left v τ₁ => .sum v.ty τ₁
  | .right v τ₀ => .sum τ₀ v.ty
  | .borrowMut ℓ v => .refMut ℓ v.ty
  | .borrowShr ℓ | .borrowRes ℓ | .ptr ℓ => .ref ℓ .int
  | .rawPtr _ _ => .rawPtr .int
  | .unsafeCell τ _ _ | .unsafeCellShr τ _ _ => .unsafeCell τ
  | .adt s _ _ _ | .adtShr s _ _ => .adt s
  | .loanShr _ v | .loc _ v => v.ty

@[simp]
theorem _root_.LeanDev.LLBC.Val.ty_sizeof (v : Val) : v.ty.sizeof = v.sizeof := by
  induction v with
  | lit l => cases l <;> rfl
  | bot _ | loanMut _ _ | borrowMut _ _ | borrowShr _ | borrowRes _ | ptr _ | rawPtr _ _
  | unsafeCell _ _ _ | unsafeCellShr _ _ _ | adt _ _ _ _ | adtShr _ _ _ => rfl
  | pair _ _ ih₀ ih₁ => simp [Val.ty, Ty.sizeof, Val.sizeof, ih₀, ih₁]
  | left _ _ ih | right _ _ ih | loanShr _ _ ih | loc _ _ ih =>
    simp [Val.ty, Ty.sizeof, Val.sizeof, ih]

/-- If `Ω (.block bi) = some v_ex`, then `ownStateCells γt Ω` already owns `bi ↦sz v_ex.sizeof`,
    contradicting any external full block-size token `bi ↦sz sz`. -/
theorem ownStateCells_blockSize_false {γt : ThreadId} {Ω : RtStateLLBC}
    {bi : PL.BlockId} {v_ex : Val} {sz : Nat} (hget : Ω (.block bi) = some v_ex) :
    ⊢@{IProp GF} ownStateCells γt Ω -∗ (bi ↦sz sz) -∗ False := by
  have hacc := ownStateCells_lookup_acc (GF := GF) (γt := γt) hget
  unfold locCells locSizeTok at hacc
  iintro Hcells Hsz
  icases hacc $$ Hcells with ⟨⟨Hsz_ex, _⟩, _⟩
  icases PL.Iris.blockSize_ne $$ Hsz Hsz_ex with %hne
  exact False.elim (hne rfl)

/-- Owning `bi ↦sz sz` alongside `ownStateCells γt Ω` entails `Ω (.block bi) = none`. -/
theorem ownStateCells_block_none {γt : ThreadId} {Ω : RtStateLLBC}
    {bi : PL.BlockId} {sz : Nat} :
    ⊢@{IProp GF} ownStateCells γt Ω -∗ (bi ↦sz sz) -∗
      ⌜Ω (.block bi) = none⌝ ∗ ownStateCells γt Ω ∗ (bi ↦sz sz) := by
  iintro Hcells Hsz
  cases hget : Ω (.block bi) with
  | none =>
    iframe Hcells Hsz
    ipureintro; rfl
  | some v_ex =>
    icases ownStateCells_blockSize_false hget $$ Hcells Hsz with %hfalse
    exact False.elim hfalse

/-- Register a freshly allocated `.bot`-initialized block `bi` into `LLBCThread γt` as `bi ↦var[γt] (.bot τ)`
    (0-step `==∗`). -/
theorem llbcThread_register_block_bot_bupd {γt : ThreadId} {bi : PL.BlockId} {τ : Ty} :
    ⊢@{IProp GF} LLBCThread γt -∗
      (bi ↦sz τ.sizeof) -∗
      (⟨bi, 0⟩ ↦slice (List.replicate τ.sizeof .bot)) ==∗
      LLBCThread γt ∗ (bi ↦var[γt] (.bot τ)) := by
  iintro Hth Hsz Hsl
  have hsz_ent : (bi ↦sz τ.sizeof) ⊢@{IProp GF} (bi ↦sz (Val.bot τ).sizeof) := .refl _
  icases hsz_ent $$ Hsz with Hsz'
  iapply (llbcThread_pack_var (bi := bi) (v := .bot τ) rfl) $$ Hth Hsz'
  dsimp only [ownValCells]
  iexists (List.replicate τ.sizeof .bot)
  iframe Hsl
  ipureintro; exact List.length_replicate

/-- Register a freshly allocated `.bot`-initialized block `bi` into `LLBCThread γt` as `bi ↦var[γt] (.bot τ)`
    (`LUpd γt E`, arbitrary `E`). -/
theorem llbcThread_register_block_bot {γt : ThreadId} {E : CoPset} {bi : PL.BlockId} {τ : Ty} :
    ⊢@{IProp GF} (bi ↦sz τ.sizeof) -∗
      (⟨bi, 0⟩ ↦slice (List.replicate τ.sizeof .bot)) -∗
      LUpd γt E (bi ↦var[γt] (.bot τ)) :=
  LUpd_bupd₂ llbcThread_register_block_bot_bupd

/-- Register a freshly allocated parameter block `bi` into `LLBCThread γt` from detached
    `ownVal γt v vs` (0-step `==∗`). -/
theorem llbcThread_register_block_from_ownVal_bupd {γt : ThreadId} {bi : PL.BlockId}
    {v : Val} {vs : PL.PLVal} (hisLLBC : v.isLLBC = Bool.true) :
    ⊢@{IProp GF} LLBCThread γt -∗
      ownVal γt v vs -∗
      (bi ↦sz vs.length) -∗
      (⟨bi, 0⟩ ↦slice vs) ==∗
      LLBCThread γt ∗ (bi ↦var[γt] v) := by
  unfold ownVal
  iintro Hth ⟨#Hvc, Hno⟩ Hsz Hsl
  icases HasValConcretizes.length_eq $$ Hvc with %hlen
  rw [hlen]
  iapply (llbcThread_pack_var hisLLBC) $$ Hth Hsz
  iapply valCells_join_concretizes
  iframe Hvc Hsl Hno

/-- Register a freshly allocated parameter block `bi` into `LLBCThread γt` from detached
    `ownVal γt v vs` (`LUpd γt E`, arbitrary `E`). -/
theorem llbcThread_register_block_from_ownVal {γt : ThreadId} {E : CoPset} {bi : PL.BlockId}
    {v : Val} {vs : PL.PLVal} (hisLLBC : v.isLLBC = Bool.true) :
    ⊢@{IProp GF} ownVal γt v vs -∗
      (bi ↦sz vs.length) -∗
      (⟨bi, 0⟩ ↦slice vs) -∗
      LUpd γt E (bi ↦var[γt] v) :=
  LUpd_bupd₃ (llbcThread_register_block_from_ownVal_bupd hisLLBC)

/-- Unpack `u ↦anon[γt] v` paired with `HasValConcretizes v vs` into detached `ownVal γt v vs`
    (0-step `==∗`). -/
theorem llbcThread_unpack_anon_ownVal_bupd {γt : ThreadId} {u : Unnamed} {v : Val} {vs : PL.PLVal} :
    ⊢@{IProp GF} LLBCThread γt -∗ HasValConcretizes v vs -∗ (u ↦anon[γt] v) ==∗
      LLBCThread γt ∗ ⌜v.isLLBC = Bool.true⌝ ∗ ownVal γt v vs := by
  iintro Hth #Hvc Hanon
  imod llbcThread_unpack_anon $$ Hth Hanon with ⟨Hth', %hisLLBC, Hno⟩
  imodintro
  iframe Hth'
  isplit; · ipureintro; exact hisLLBC
  unfold ownVal
  iframe Hvc Hno

/-- Thread-local update (`LUpd γt E`) unpacking `u ↦anon[γt] v` + `HasValConcretizes v vs` into `ownVal γt v vs`. -/
theorem llbcThread_unpack_anon_ownVal {γt : ThreadId} {E : CoPset}
    {u : Unnamed} {v : Val} {vs : PL.PLVal} :
    ⊢@{IProp GF} HasValConcretizes v vs -∗ (u ↦anon[γt] v) -∗
      LUpd γt E iprop(⌜v.isLLBC = Bool.true⌝ ∗ ownVal γt v vs) :=
  LUpd_bupd₂ llbcThread_unpack_anon_ownVal_bupd

/-- Pack detached `ownVal γt v vs` into `HasValConcretizes v vs ∗ (u ↦anon[γt] v)` (0-step `==∗`). -/
theorem llbcThread_pack_anon_ownVal_bupd {γt : ThreadId} {v : Val} {vs : PL.PLVal}
    (hisLLBC : v.isLLBC = Bool.true) :
    ⊢@{IProp GF} LLBCThread γt -∗ ownVal γt v vs ==∗
      LLBCThread γt ∗ ∃ u : Unnamed, HasValConcretizes v vs ∗ (u ↦anon[γt] v) := by
  unfold ownVal
  iintro Hth ⟨#Hvc, Hno⟩
  imod llbcThread_pack_anon hisLLBC $$ Hth Hno with ⟨Hth', %u, Hanon⟩
  imodintro
  iframe Hth'
  iexists u; iframe Hvc Hanon

/-- Thread-local update (`LUpd γt E`) packing detached `ownVal γt v vs` into `u ↦anon[γt] v`. -/
theorem llbcThread_pack_anon_ownVal {γt : ThreadId} {E : CoPset} {v : Val} {vs : PL.PLVal}
    (hisLLBC : v.isLLBC = Bool.true) :
    ⊢@{IProp GF} ownVal γt v vs -∗
      LUpd γt E iprop(∃ u : Unnamed, HasValConcretizes v vs ∗ (u ↦anon[γt] v)) :=
  LUpd_bupd (llbcThread_pack_anon_ownVal_bupd hisLLBC)

/-- Register a freshly allocated parameter block `bi` into `LLBCThread γt` by moving `v` from
    `u_src ↦anon[γt] v` into `bi ↦var[γt] v` and leaving `u_src ↦anon[γt] (.bot v.ty)` (0-step `==∗`). -/
theorem llbcThread_register_block_from_anon_bupd {γt : ThreadId} {bi : PL.BlockId} {u_src : Unnamed}
    {v : Val} {vs : PL.PLVal} :
    ⊢@{IProp GF} LLBCThread γt -∗
      HasValConcretizes v vs -∗
      (bi ↦sz vs.length) -∗
      (⟨bi, 0⟩ ↦slice vs) -∗
      (u_src ↦anon[γt] v) ==∗
      LLBCThread γt ∗ (bi ↦var[γt] v) ∗ (u_src ↦anon[γt] (.bot v.ty)) := by
  unfold LLBCThread pointsToAnon pointsToVar pointsToLoc
  iintro ⟨%Ω, %hwf, Hloc, Hcells, Hna⟩ #Hvc Hsz Hsl Hanon
  icases ghost_map_lookup $$ Hloc Hanon with %hget_anon
  have hisLLBC_v : v.isLLBC = Bool.true := hwf (.anon u_src) v hget_anon
  icases ownStateCells_block_none $$ Hcells Hsz with ⟨%hnone, Hcells, Hsz⟩
  icases HasValConcretizes.length_eq $$ Hvc with %hlen
  have hnone' : (Ω.set (.anon u_src) (.bot v.ty)) (.block bi) = none := by
    rw [RtStateLLBC.set_ne _ _ (by nofun), hnone]
  have hacc := ownStateCells_insert_acc (GF := GF) (γt := γt) hget_anon
  unfold locCells locSizeTok RtLoc.toAddr? ownValCellsOpt at hacc
  icases hacc $$ Hcells with ⟨⟨_, Hno_v⟩, Hclose_anon⟩
  imod (ghost_map_update (.bot v.ty)) $$ Hloc Hanon with ⟨Hloc₁, Hanon'⟩
  imod (ghost_map_insert (.block bi) v hnone') $$ Hloc₁ with ⟨Hloc₂, Hvar⟩
  imodintro
  iframe Hvar Hanon'
  iexists ((Ω.set (.anon u_src) (.bot v.ty)).set (.block bi) v)
  iframe Hna
  isplit; · ipureintro; exact RtStateWF.update_loc₂ hwf rfl hisLLBC_v
  isplitl [Hloc₂]
  · dsimp only [RtStateLLBC.set]; iexact Hloc₂
  · iapply (ownStateCells_insert hnone').mpr
    isplitl [Hsz Hsl Hno_v]
    · unfold locCells locSizeTok RtLoc.toAddr? ownValCellsOpt
      rw [← hlen]
      iframe Hsz
      iapply valCells_join_concretizes
      iframe Hvc Hsl Hno_v
    · iapply Hclose_anon $$ %(.bot v.ty)
      dsimp only [ownValCellsNoAddr]
      ipureintro; exact ⟨trivial, trivial⟩

/-- Thread-local update (`LUpd γt E`, arbitrary `E`) moving `v` from `u_src ↦anon[γt] v` into `bi ↦var[γt] v`. -/
theorem llbcThread_register_block_from_anon {γt : ThreadId} {E : CoPset}
    {bi : PL.BlockId} {u_src : Unnamed} {v : Val} {vs : PL.PLVal} :
    ⊢@{IProp GF} HasValConcretizes v vs -∗
      (bi ↦sz vs.length) -∗
      (⟨bi, 0⟩ ↦slice vs) -∗
      (u_src ↦anon[γt] v) -∗
      LUpd γt E iprop((bi ↦var[γt] v) ∗ (u_src ↦anon[γt] (.bot v.ty))) := by
  iintro #Hvc Hsz Hsl Hanon
  unfold LUpd
  iintro Hth
  imod llbcThread_register_block_from_anon_bupd $$ Hth Hvc Hsz Hsl Hanon with ⟨Hth', Hvar, Hanon'⟩
  imodintro
  iframe Hth' Hvar Hanon'

/-- Unregister a call-frame block `bi ↦var[γt] v` (`v.hasOuterLoan = Bool.false`) from `LLBCThread γt`,
    returning `(bi ↦sz v.sizeof) ∗ (⟨bi, 0⟩ ↦slice vs)` and detached `ownVal γt v vs` (0-step `==∗`). -/
theorem llbcThread_unregister_block_to_ownVal_bupd {γt : ThreadId} {bi : PL.BlockId} {v : Val}
    (hloan : v.hasOuterLoan = Bool.false) :
    ⊢@{IProp GF} LLBCThread γt -∗ (bi ↦var[γt] v) ==∗
      LLBCThread γt ∗
      ∃ vs,
        ⌜vs.length = v.sizeof⌝ ∗
        (bi ↦sz v.sizeof) ∗
        (⟨bi, 0⟩ ↦slice vs) ∗
        ownVal γt v vs := by
  iintro Hth Hvar
  imod llbcThread_unpack_var $$ Hth Hvar with ⟨Hth', _, Hsz, Hv⟩
  icases (ownValCells_iff_ownVal hloan).mp $$ Hv with ⟨%vs, Hsl, Hown⟩
  unfold ownVal
  icases Hown with ⟨#Hvc, Hno⟩
  icases HasValConcretizes.length_eq $$ Hvc with %hlen
  imodintro
  iframe Hth'
  iexists vs
  iframe Hsz Hsl Hvc Hno
  ipureintro; exact hlen

/-- Thread-local update (`LUpd γt E`, arbitrary `E`) unregistering `bi ↦var[γt] v` to detached `ownVal γt v vs`. -/
theorem llbcThread_unregister_block_to_ownVal {γt : ThreadId} {E : CoPset}
    {bi : PL.BlockId} {v : Val} (hloan : v.hasOuterLoan = Bool.false) :
    ⊢@{IProp GF} (bi ↦var[γt] v) -∗
      LUpd γt E iprop(∃ vs,
        ⌜vs.length = v.sizeof⌝ ∗
        (bi ↦sz v.sizeof) ∗
        (⟨bi, 0⟩ ↦slice vs) ∗
        ownVal γt v vs) :=
  LUpd_bupd (llbcThread_unregister_block_to_ownVal_bupd hloan)

/-- Unregister a call-frame block `bi ↦var[γt] v` (`v.hasOuterLoan = Bool.false`) from `LLBCThread γt`,
    packing `v` into a fresh anonymous binding `u_drop ↦anon[γt] v` and returning
    `(bi ↦sz v.sizeof) ∗ (⟨bi, 0⟩ ↦slice vs) ∗ HasValConcretizes v vs` (0-step `==∗`). -/
theorem llbcThread_unregister_block_bupd {γt : ThreadId} {bi : PL.BlockId} {v : Val}
    (hloan : v.hasOuterLoan = Bool.false) :
    ⊢@{IProp GF} LLBCThread γt -∗ (bi ↦var[γt] v) ==∗
      LLBCThread γt ∗
      ∃ vs u_drop,
        ⌜vs.length = v.sizeof⌝ ∗
        HasValConcretizes v vs ∗
        (bi ↦sz v.sizeof) ∗
        (⟨bi, 0⟩ ↦slice vs) ∗
        (u_drop ↦anon[γt] v) := by
  iintro Hth Hvar
  have hvar_ent : (bi ↦var[γt] v) ⊢@{IProp GF} (RtLoc.block bi ↦llbc[γt] v) := .refl _
  icases hvar_ent $$ Hvar with Hvar'
  icases llbcThread_lookup_isLLBC $$ Hth Hvar' with ⟨%hisLLBC, Hth, Hvar''⟩
  have hvar_ent' : (RtLoc.block bi ↦llbc[γt] v) ⊢@{IProp GF} (bi ↦var[γt] v) := .refl _
  icases hvar_ent' $$ Hvar'' with Hvar'''
  imod llbcThread_unregister_block_to_ownVal_bupd hloan $$ Hth Hvar''' with ⟨Hth₁, %vs, %hlen, Hsz, Hsl, Hown⟩
  imod llbcThread_pack_anon_ownVal_bupd hisLLBC $$ Hth₁ Hown with ⟨Hth₂, %u_drop, #Hvc, Hanon⟩
  imodintro
  iframe Hth₂
  iexists vs, u_drop
  iframe Hvc Hsz Hsl Hanon
  ipureintro; exact hlen

/-- Thread-local update (`LUpd γt E`, arbitrary `E`) unregistering `bi ↦var[γt] v` into `u_drop ↦anon[γt] v`. -/
theorem llbcThread_unregister_block {γt : ThreadId} {E : CoPset}
    {bi : PL.BlockId} {v : Val} (hloan : v.hasOuterLoan = Bool.false) :
    ⊢@{IProp GF} (bi ↦var[γt] v) -∗
      LUpd γt E iprop(∃ vs u_drop,
        ⌜vs.length = v.sizeof⌝ ∗
        HasValConcretizes v vs ∗
        (bi ↦sz v.sizeof) ∗
        (⟨bi, 0⟩ ↦slice vs) ∗
        (u_drop ↦anon[γt] v)) :=
  LUpd_bupd (llbcThread_unregister_block_bupd hloan)

/-! ### Call-Frame Environment Characterization, `call_invoke`, and `callWrap` Rules -/

/-- Alias for `PL.Iris.lookupVarBlock` in the `LeanDev.PL` namespace. -/
abbrev _root_.LeanDev.PL.lookupVarBlock := PL.Iris.lookupVarBlock

/-- `PL.Iris.allocParams` extends `vmap` with `params.zip paramBlocks` in `PL.lookupVarBlock`. -/
theorem allocParams_lookupVarBlock {vmap vmap' : PL.Iris.VarMap} {heap heap' : PL.Iris.RtMem}
    {params : List Var} {argVals : List PL.PLVal} {paramBlocks : List PL.BlockId}
    (bs : List (Var × PL.BlockId))
    (hmap : ∀ x, Iris.Std.PartialMap.get? (M := PL.Iris.VarMapF) vmap x = PL.lookupVarBlock bs x)
    (halloc : PL.Iris.allocParams vmap heap params argVals = some (vmap', heap', paramBlocks)) :
    paramBlocks.length = argVals.length ∧
    (∀ x, Iris.Std.PartialMap.get? (M := PL.Iris.VarMapF) vmap' x =
      PL.lookupVarBlock (bs ++ params.zip paramBlocks) x) := by
  induction params generalizing vmap heap bs argVals paramBlocks with
  | nil =>
    cases argVals with
    | nil =>
      simp only [PL.Iris.allocParams, Option.some.injEq, Prod.mk.injEq] at halloc
      rcases halloc with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, by simpa using hmap⟩
    | cons _ _ => simp [PL.Iris.allocParams] at halloc
  | cons x xs ih =>
    cases argVals with
    | nil => simp [PL.Iris.allocParams] at halloc
    | cons v vs =>
      simp only [PL.Iris.allocParams] at halloc
      cases hget : Iris.Std.PartialMap.get? (M := PL.Iris.VarMapF) vmap x with
      | some _ => rw [hget] at halloc; simp at halloc
      | none =>
        rw [hget] at halloc
        simp only [] at halloc
        cases halloc' : PL.Iris.allocParams
            (Iris.Std.PartialMap.insert (M := PL.Iris.VarMapF) vmap x
              (PL.Iris.RtMem.allocBlock heap v).1)
            (PL.Iris.RtMem.allocBlock heap v).2 xs vs with
        | none => rw [halloc'] at halloc; simp at halloc
        | some res =>
          rcases res with ⟨vmap₂, heap₂, bis⟩
          rw [halloc'] at halloc
          simp only [Option.some.injEq, Prod.mk.injEq] at halloc
          rcases halloc with ⟨rfl, rfl, rfl⟩
          have hx_none : PL.Iris.lookupVarBlock bs x = none := (hmap x).symm.trans hget
          let bi := (PL.Iris.RtMem.allocBlock heap v).1
          have hmap₁ : ∀ y, Iris.Std.PartialMap.get? (M := PL.Iris.VarMapF)
              (Iris.Std.PartialMap.insert (M := PL.Iris.VarMapF) vmap x bi) y =
              PL.lookupVarBlock (bs ++ [(x, bi)]) y := by
            intro y
            dsimp only [PL.lookupVarBlock]
            rw [PL.Iris.get?_varMap_insert, PL.Iris.lookupVarBlock_append_singleton hx_none, hmap y]
          obtain ⟨hlen', hmap₂⟩ := ih (bs ++ [(x, bi)]) hmap₁ halloc'
          refine ⟨by simp [hlen'], fun y => ?_⟩
          simpa [List.append_assoc] using hmap₂ y

/-- `PL.Iris.allocLocals` extends `vmap` with `(vars.map Prod.fst).zip localBlocks` in `PL.lookupVarBlock`. -/
theorem allocLocals_lookupVarBlock {vmap vmap' : PL.Iris.VarMap} {heap heap' : PL.Iris.RtMem}
    {vars : List (Var × Nat)} {localBlocks : List PL.BlockId}
    (bs : List (Var × PL.BlockId))
    (hmap : ∀ x, Iris.Std.PartialMap.get? (M := PL.Iris.VarMapF) vmap x = PL.lookupVarBlock bs x)
    (halloc : PL.Iris.allocLocals vmap heap vars = some (vmap', heap', localBlocks)) :
    localBlocks.length = vars.length ∧
    (∀ x, Iris.Std.PartialMap.get? (M := PL.Iris.VarMapF) vmap' x =
      PL.lookupVarBlock (bs ++ (vars.map Prod.fst).zip localBlocks) x) := by
  induction vars generalizing vmap heap bs localBlocks with
  | nil =>
    simp only [PL.Iris.allocLocals, Option.some.injEq, Prod.mk.injEq] at halloc
    rcases halloc with ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, by simpa using hmap⟩
  | cons hd rest ih =>
    rcases hd with ⟨x, sz⟩
    simp only [PL.Iris.allocLocals] at halloc
    cases hget : Iris.Std.PartialMap.get? (M := PL.Iris.VarMapF) vmap x with
    | some _ => rw [hget] at halloc; simp at halloc
    | none =>
      rw [hget] at halloc
      simp only [] at halloc
      cases halloc' : PL.Iris.allocLocals
          (Iris.Std.PartialMap.insert (M := PL.Iris.VarMapF) vmap x
            (PL.Iris.RtMem.allocBlock heap (List.replicate sz .bot)).1)
          (PL.Iris.RtMem.allocBlock heap (List.replicate sz .bot)).2 rest with
      | none => rw [halloc'] at halloc; simp at halloc
      | some res =>
        rcases res with ⟨vmap₂, heap₂, bis⟩
        rw [halloc'] at halloc
        simp only [Option.some.injEq, Prod.mk.injEq] at halloc
        rcases halloc with ⟨rfl, rfl, rfl⟩
        have hx_none : PL.Iris.lookupVarBlock bs x = none := (hmap x).symm.trans hget
        let bi := (PL.Iris.RtMem.allocBlock heap (List.replicate sz .bot)).1
        have hmap₁ : ∀ y, Iris.Std.PartialMap.get? (M := PL.Iris.VarMapF)
            (Iris.Std.PartialMap.insert (M := PL.Iris.VarMapF) vmap x bi) y =
            PL.lookupVarBlock (bs ++ [(x, bi)]) y := by
          intro y
          dsimp only [PL.lookupVarBlock]
          rw [PL.Iris.get?_varMap_insert, PL.Iris.lookupVarBlock_append_singleton hx_none, hmap y]
        obtain ⟨hlen', hmap₂⟩ := ih (bs ++ [(x, bi)]) hmap₁ halloc'
        refine ⟨by simp [hlen'], fun y => ?_⟩
        simpa [List.append_assoc] using hmap₂ y

/-- Complete characterization of `calleeEnv`, `paramBlocks`, and `localBlocks'` in `PL.Iris.initCallFrame`. -/
theorem initCallFrame_spec {heap heap' : PL.Iris.RtMem} {fd : PL.FunDecl} {argVals : List PL.PLVal}
    {calleeEnv : PL.Iris.VarEnv} {localBlocks : List PL.BlockId} {retBlock : PL.BlockId}
    (hinit : PL.Iris.initCallFrame heap fd argVals =
      some (calleeEnv, heap', localBlocks, retBlock)) :
    ∃ paramBlocks localBlocks',
      localBlocks = paramBlocks ++ localBlocks' ∧
      (paramBlocks.length = argVals.length ∧ localBlocks'.length = fd.locals.length) ∧
      (∀ x, calleeEnv x =
        PL.lookupVarBlock
          (fd.params.zip paramBlocks ++
            (fd.retVar, retBlock) :: (fd.locals.map Prod.fst).zip localBlocks') x) := by
  simp only [PL.Iris.initCallFrame] at hinit
  cases hparams : PL.Iris.allocParams (Iris.Std.PartialMap.empty (M := PL.Iris.VarMapF))
      heap fd.params argVals with
  | none => rw [hparams] at hinit; simp at hinit
  | some res₁ =>
    rcases res₁ with ⟨vmap₁, heap₁, paramBlocks⟩
    rw [hparams] at hinit
    dsimp only [bind, Option.bind] at hinit
    cases hlocals : PL.Iris.allocLocals vmap₁ heap₁ ((fd.retVar, fd.retSz) :: fd.locals) with
    | none => rw [hlocals] at hinit; simp at hinit
    | some res₂ =>
      rcases res₂ with ⟨vmap₂, heap₂, retAndLocals⟩
      rw [hlocals] at hinit
      dsimp only [bind, Option.bind] at hinit
      cases retAndLocals with
      | nil => simp at hinit
      | cons rb localBlocks' =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hinit
        rcases hinit with ⟨rfl, rfl, rfl, rfl⟩
        have hmap₀ : ∀ x, Iris.Std.PartialMap.get? (M := PL.Iris.VarMapF)
            (Iris.Std.PartialMap.empty (M := PL.Iris.VarMapF)) x = PL.lookupVarBlock [] x :=
          fun x => Iris.Std.LawfulPartialMap.get?_empty (M := PL.Iris.VarMapF) x
        obtain ⟨hlen_p, hmap₁⟩ := allocParams_lookupVarBlock [] hmap₀ hparams
        simp only [List.nil_append] at hmap₁
        obtain ⟨hlen_rl, hmap₂⟩ := allocLocals_lookupVarBlock (fd.params.zip paramBlocks) hmap₁ hlocals
        exact ⟨paramBlocks, localBlocks', rfl, ⟨hlen_p, Nat.succ.inj hlen_rl⟩, hmap₂⟩

theorem initCallFrame_calleeEnv {heap heap' : PL.Iris.RtMem} {fd : PL.FunDecl} {argVals : List PL.PLVal}
    {calleeEnv : PL.Iris.VarEnv} {paramBlocks localBlocks' : List PL.BlockId} {retBlock : PL.BlockId}
    (hinit : PL.Iris.initCallFrame heap fd argVals =
      some (calleeEnv, heap', paramBlocks ++ localBlocks', retBlock))
    (hlen_p : paramBlocks.length = argVals.length) :
    ∀ x, calleeEnv x =
      PL.lookupVarBlock
        (fd.params.zip paramBlocks ++
          (fd.retVar, retBlock) :: (fd.locals.map Prod.fst).zip localBlocks') x := by
  obtain ⟨pbs, lbs, h_app, ⟨hlen_pbs, _⟩, henv⟩ := initCallFrame_spec hinit
  obtain ⟨rfl, rfl⟩ := List.append_inj h_app.symm (hlen_pbs.trans hlen_p.symm)
  exact henv

/-- Function call invocation (`TWP`): given `fnName ↦llbc_fn fd`, allocates the call frame,
    steps `.call fnName (valExprs argVals)` to `.callWrap`, and provides the `calleeEnv`
    characterization via `PL.lookupVarBlock`. -/
theorem twp_call_invoke {fnName : FunName} {fd : FunDecl} {argVals : List PL.PLVal}
    (hlen : (PL.compileFunDecl fd).params.length = argVals.length)
    (hnodup : ((PL.compileFunDecl fd).params ++
      (PL.compileFunDecl fd).retVar :: (PL.compileFunDecl fd).locals.map Prod.fst).Nodup) :
    (fnName ↦llbc_fn fd) -∗
    (∀ (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
      ⌜paramBlocks.length = argVals.length ∧
        localBlocks'.length = (PL.compileFunDecl fd).locals.length ∧
        (∀ x, calleeEnv x =
          PL.lookupVarBlock
            ((PL.compileFunDecl fd).params.zip paramBlocks ++
              ((PL.compileFunDecl fd).retVar, retBlock) ::
                ((PL.compileFunDecl fd).locals.map Prod.fst).zip localBlocks') x)⌝ -∗
      (retBlock ↦sz fd.retTy.sizeof) -∗
      (⟨retBlock, 0⟩ ↦slice (List.replicate fd.retTy.sizeof .bot)) -∗
      PL.Iris.ownBlocks (paramBlocks.zip argVals ++
        localBlocks'.zip ((PL.compileFunDecl fd).locals.map (fun p => List.replicate p.2 .bot))) -∗
      WP (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock fd.retTy.sizeof
          (toRuntimeStmt calleeEnv fd.body)) @ s; E [{ Φ }]) -∗
    WP (PL.Iris.Expr.call fnName (PL.Iris.EctxItem.valExprs argVals)) @ s; E [{ Φ }] := by
  unfold pointsToLLBCFn toRuntimeStmt
  iintro Hfn Hcont
  iapply twp.lift_base_step rfl
  iintro %σ₁ %ns %obs %nt Hσ
  icases PL.Iris.plStateInterp_fn_lookup $$ Hσ Hfn with %hfd
  obtain ⟨calleeEnv, heap', localBlocks, retBlock, hinit⟩ :=
    PL.Iris.initCallFrame_isSome_of_nodup σ₁.heap (PL.compileFunDecl fd) argVals hlen hnodup
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplit
  · ipureintro
    exact ⟨.callWrap localBlocks retBlock (PL.compileFunDecl fd).retSz
      (PL.Iris.toRuntimeStmt calleeEnv (PL.compileFunDecl fd).body),
      { σ₁ with heap := heap' }, [], .callS rfl hfd hinit⟩
  iintro %κ %e₂ %σ₂ %efs %hstep
  obtain ⟨rfl, rfl, rfl, rfl⟩ := (PL.Iris.HeadStep.callS rfl hfd hinit).deterministic hstep
  imod Hclose with -
  imod PL.Iris.plStateInterp_initCallFrame hinit $$ Hσ
    with ⟨%paramBlocks, %localBlocks', %hinfo, Hσ', Hret_sz, Hret_sl, Hbvs⟩
  rcases hinfo with ⟨rfl, hlen_p, hlen_l⟩
  have henv := initCallFrame_calleeEnv hinit hlen_p
  imodintro
  isplit; · itrivial
  simp only [List.length_nil, Nat.add_zero, Algebra.BigOpL.bigOpL_nil]
  iframe Hσ'
  iapply sep_emp.mpr
  dsimp only [PL.compileFunDecl]
  iapply Hcont $$ %calleeEnv %paramBlocks %localBlocks' %retBlock
    %(⟨hlen_p, hlen_l, henv⟩) Hret_sz Hret_sl Hbvs

abbrev twp_call_invoke_env := @twp_call_invoke

/-- Function call invocation (`LTWP`). -/
theorem ltwp_call_invoke {γt : ThreadId} {fnName : FunName} {fd : FunDecl} {argVals : List PL.PLVal}
    (hlen : (PL.compileFunDecl fd).params.length = argVals.length)
    (hnodup : ((PL.compileFunDecl fd).params ++
      (PL.compileFunDecl fd).retVar :: (PL.compileFunDecl fd).locals.map Prod.fst).Nodup) :
    (fnName ↦llbc_fn fd) -∗
    (∀ (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
      ⌜paramBlocks.length = argVals.length ∧
        localBlocks'.length = (PL.compileFunDecl fd).locals.length ∧
        (∀ x, calleeEnv x =
          PL.lookupVarBlock
            ((PL.compileFunDecl fd).params.zip paramBlocks ++
              ((PL.compileFunDecl fd).retVar, retBlock) ::
                ((PL.compileFunDecl fd).locals.map Prod.fst).zip localBlocks') x)⌝ -∗
      (retBlock ↦sz fd.retTy.sizeof) -∗
      (⟨retBlock, 0⟩ ↦slice (List.replicate fd.retTy.sizeof .bot)) -∗
      PL.Iris.ownBlocks (paramBlocks.zip argVals ++
        localBlocks'.zip ((PL.compileFunDecl fd).locals.map (fun p => List.replicate p.2 .bot))) -∗
      LTWP γt (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock fd.retTy.sizeof
          (toRuntimeStmt calleeEnv fd.body)) s E Φ) -∗
    LTWP γt (PL.Iris.Expr.call fnName (PL.Iris.EctxItem.valExprs argVals)) s E Φ := by
  unfold LTWP
  iintro Hfn Hcont Hth
  iapply (twp_call_invoke hlen hnodup) $$ Hfn
  iintro %calleeEnv %paramBlocks %localBlocks' %retBlock %hframe Hret_sz Hret_sl Hbvs
  iapply Hcont $$ %calleeEnv %paramBlocks %localBlocks' %retBlock %hframe Hret_sz Hret_sl Hbvs Hth

/-- Function call invocation (`WP`). -/
theorem wp_call_invoke {fnName : FunName} {fd : FunDecl} {argVals : List PL.PLVal}
    (hlen : (PL.compileFunDecl fd).params.length = argVals.length)
    (hnodup : ((PL.compileFunDecl fd).params ++
      (PL.compileFunDecl fd).retVar :: (PL.compileFunDecl fd).locals.map Prod.fst).Nodup) :
    (fnName ↦llbc_fn fd) -∗
    ▷ (∀ (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
      ⌜paramBlocks.length = argVals.length ∧
        localBlocks'.length = (PL.compileFunDecl fd).locals.length ∧
        (∀ x, calleeEnv x =
          PL.lookupVarBlock
            ((PL.compileFunDecl fd).params.zip paramBlocks ++
              ((PL.compileFunDecl fd).retVar, retBlock) ::
                ((PL.compileFunDecl fd).locals.map Prod.fst).zip localBlocks') x)⌝ -∗
      (retBlock ↦sz fd.retTy.sizeof) -∗
      (⟨retBlock, 0⟩ ↦slice (List.replicate fd.retTy.sizeof .bot)) -∗
      PL.Iris.ownBlocks (paramBlocks.zip argVals ++
        localBlocks'.zip ((PL.compileFunDecl fd).locals.map (fun p => List.replicate p.2 .bot))) -∗
      WP (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock fd.retTy.sizeof
          (toRuntimeStmt calleeEnv fd.body)) @ s; E {{ Φ }}) -∗
    WP (PL.Iris.Expr.call fnName (PL.Iris.EctxItem.valExprs argVals)) @ s; E {{ Φ }} := by
  unfold pointsToLLBCFn toRuntimeStmt
  iintro Hfn Hcont
  iapply wp_lift_step rfl
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  icases PL.Iris.plStateInterp_fn_lookup $$ Hσ Hfn with %hfd
  obtain ⟨calleeEnv, heap', localBlocks, retBlock, hinit⟩ :=
    PL.Iris.initCallFrame_isSome_of_nodup σ₁.heap (PL.compileFunDecl fd) argVals hlen hnodup
  have Hred : BaseStep.Reducible (PL.Iris.Expr.call fnName (PL.Iris.EctxItem.valExprs argVals), σ₁) :=
    ⟨[], .callWrap localBlocks retBlock (PL.compileFunDecl fd).retSz
      (PL.Iris.toRuntimeStmt calleeEnv (PL.compileFunDecl fd).body),
      { σ₁ with heap := heap' }, [], .callS rfl hfd hinit⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplit
  · ipureintro
    cases s with
    | NotStuck => exact EctxLanguage.primStep_reducible_of_baseStep_reducible Hred
    | MaybeStuck => trivial
  iintro !> %e₂ %σ₂ %efs %hprim _
  have hstep := EctxLanguage.baseStep_of_primStep_of_baseStep_reducible Hred hprim
  obtain ⟨rfl, rfl, rfl, rfl⟩ := (PL.Iris.HeadStep.callS rfl hfd hinit).deterministic hstep
  imod Hclose with -
  imod PL.Iris.plStateInterp_initCallFrame hinit $$ Hσ
    with ⟨%paramBlocks, %localBlocks', %hinfo, Hσ', Hret_sz, Hret_sl, Hbvs⟩
  rcases hinfo with ⟨rfl, hlen_p, hlen_l⟩
  have henv := initCallFrame_calleeEnv hinit hlen_p
  imodintro
  simp only [List.length_nil, Nat.add_zero, Algebra.BigOpL.bigOpL_nil]
  iframe Hσ'
  iapply sep_emp.mpr
  dsimp only [PL.compileFunDecl]
  iapply Hcont $$ %calleeEnv %paramBlocks %localBlocks' %retBlock
    %(⟨hlen_p, hlen_l, henv⟩) Hret_sz Hret_sl Hbvs

/-- Function call invocation (`LWP`). -/
theorem lwp_call_invoke {γt : ThreadId} {fnName : FunName} {fd : FunDecl} {argVals : List PL.PLVal}
    (hlen : (PL.compileFunDecl fd).params.length = argVals.length)
    (hnodup : ((PL.compileFunDecl fd).params ++
      (PL.compileFunDecl fd).retVar :: (PL.compileFunDecl fd).locals.map Prod.fst).Nodup) :
    (fnName ↦llbc_fn fd) -∗
    ▷ (∀ (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
      ⌜paramBlocks.length = argVals.length ∧
        localBlocks'.length = (PL.compileFunDecl fd).locals.length ∧
        (∀ x, calleeEnv x =
          PL.lookupVarBlock
            ((PL.compileFunDecl fd).params.zip paramBlocks ++
              ((PL.compileFunDecl fd).retVar, retBlock) ::
                ((PL.compileFunDecl fd).locals.map Prod.fst).zip localBlocks') x)⌝ -∗
      (retBlock ↦sz fd.retTy.sizeof) -∗
      (⟨retBlock, 0⟩ ↦slice (List.replicate fd.retTy.sizeof .bot)) -∗
      PL.Iris.ownBlocks (paramBlocks.zip argVals ++
        localBlocks'.zip ((PL.compileFunDecl fd).locals.map (fun p => List.replicate p.2 .bot))) -∗
      LWP γt (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock fd.retTy.sizeof
          (toRuntimeStmt calleeEnv fd.body)) s E Φ) -∗
    LWP γt (PL.Iris.Expr.call fnName (PL.Iris.EctxItem.valExprs argVals)) s E Φ := by
  unfold LWP
  iintro Hfn Hcont Hth
  iapply (wp_call_invoke hlen hnodup) $$ Hfn
  iintro !> %calleeEnv %paramBlocks %localBlocks' %retBlock %hframe Hret_sz Hret_sl Hbvs
  iapply Hcont $$ %calleeEnv %paramBlocks %localBlocks' %retBlock %hframe Hret_sz Hret_sl Hbvs Hth

/-- `Stmt.call dest fnName args` (`LTWP`, arbitrary mask `E`) when the call produces `v_ret`
    in `u_src ↦anon[γt] v_ret`. -/
theorem ltwp_call {γt : ThreadId} {env : PL.Iris.VarEnv} {dest : Place} {fnName : FunName}
    {args : List Operand} :
    LTWP γt (PL.Iris.Expr.call fnName (args.map (toRuntimeOperand env))) s E (fun w_call =>
      iprop(∃ (vs : PL.PLVal) (u_src : Unnamed) (v_ret : Val),
        ⌜w_call = .val vs⌝ ∗
        HasValConcretizes v_ret vs ∗
        (u_src ↦anon[γt] v_ret) ∗
        LTWP γt (toRuntimePlace env dest) s E (fun w_p =>
          iprop(∃ (a : PL.Addr) (loc : RtLoc) (v_loc v_loc' v_old : Val) (vh : ValHole),
            ⌜w_p = .val [.ptr a] ∧ v_loc.lookup vh = some v_old ∧
              v_old.hasOuterLoan = Bool.false ∧ v_loc.update vh v_ret = some v_loc' ∧
              v_ret.sizeof = v_old.sizeof ∧ vh.insideSharedValue = Bool.false⌝ ∗
            HasHoleAddr loc v_loc vh a ∗
            (loc ↦llbc[γt] v_loc) ∗
            ((loc ↦llbc[γt] v_loc') -∗ (u_src ↦anon[γt] v_old) -∗ Φ .unit))))) ⊢
    LTWP γt (toRuntimeStmt env (.call dest fnName args)) s E Φ := by
  simp only [toRuntimeStmt_call]
  rw [← show (PL.Iris.EctxItem.storeR (toRuntimePlace env dest)).fillItem
        (.call fnName (args.map (toRuntimeOperand env))) =
      .store (toRuntimePlace env dest) (.call fnName (args.map (toRuntimeOperand env))) from rfl]
  iintro Hcall
  iapply (ltwp_bind_fillItem (.storeR (toRuntimePlace env dest)))
  iapply ltwp_wand $$ Hcall
  iintro %w_call ⟨%vs, %u_src, %v_ret, %hw_call, #Hvc, Hanon_pt, Hp⟩
  subst hw_call
  dsimp only [PL.Iris.EctxItem.fillItem]
  rw [← show (PL.Iris.EctxItem.storeL vs).fillItem (toRuntimePlace env dest) =
      .store (toRuntimePlace env dest) (.val (.val vs)) from rfl]
  iapply (ltwp_bind_fillItem (.storeL vs))
  iapply ltwp_wand $$ [Hp] [Hanon_pt]
  · iexact Hp
  · iintro %w_p ⟨%a, %loc, %v_loc, %v_loc', %v_old, %vh, %hpure, #Hha, Hloc_pt, HΦ⟩
    obtain ⟨rfl, hlook, hloan_old, hupd, hsz, hnotShr⟩ := hpure
    dsimp only [PL.Iris.EctxItem.fillItem]
    iapply (ltwp_assign_from_anon_store hlook hloan_old hupd hsz hnotShr) $$
      Hha Hvc Hloc_pt Hanon_pt HΦ

/-- `Stmt.call dest fnName args` (`LTWP`, arbitrary mask `E`) when the call produces detached
    `ownVal γt v_ret vs`. -/
theorem ltwp_call_ownVal {γt : ThreadId} {env : PL.Iris.VarEnv} {dest : Place} {fnName : FunName}
    {args : List Operand} :
    LTWP γt (PL.Iris.Expr.call fnName (args.map (toRuntimeOperand env))) s E (fun w_call =>
      iprop(∃ (vs : PL.PLVal) (v_ret : Val),
        ⌜w_call = .val vs ∧ v_ret.isLLBC = Bool.true⌝ ∗
        ownVal γt v_ret vs ∗
        LTWP γt (toRuntimePlace env dest) s E (fun w_p =>
          iprop(∃ (a : PL.Addr) (loc : RtLoc) (v_loc v_loc' v_old : Val) (vh : ValHole),
            ⌜w_p = .val [.ptr a] ∧ v_loc.lookup vh = some v_old ∧
              v_old.hasOuterLoan = Bool.false ∧ v_loc.update vh v_ret = some v_loc' ∧
              v_ret.sizeof = v_old.sizeof ∧ vh.insideSharedValue = Bool.false⌝ ∗
            HasHoleAddr loc v_loc vh a ∗
            (loc ↦llbc[γt] v_loc) ∗
            (∀ u_old, (loc ↦llbc[γt] v_loc') -∗ (u_old ↦anon[γt] v_old) -∗ Φ .unit))))) ⊢
    LTWP γt (toRuntimeStmt env (.call dest fnName args)) s E Φ := by
  simp only [toRuntimeStmt_call]
  rw [← show (PL.Iris.EctxItem.storeR (toRuntimePlace env dest)).fillItem
        (.call fnName (args.map (toRuntimeOperand env))) =
      .store (toRuntimePlace env dest) (.call fnName (args.map (toRuntimeOperand env))) from rfl]
  iintro Hcall
  iapply (ltwp_bind_fillItem (.storeR (toRuntimePlace env dest)))
  iapply ltwp_wand $$ Hcall
  iintro %w_call ⟨%vs, %v_ret, %hw_call, Hown, Hp⟩
  rcases hw_call with ⟨rfl, hisLLBC_ret⟩
  dsimp only [PL.Iris.EctxItem.fillItem]
  rw [← show (PL.Iris.EctxItem.storeL vs).fillItem (toRuntimePlace env dest) =
      .store (toRuntimePlace env dest) (.val (.val vs)) from rfl]
  iapply (ltwp_bind_fillItem (.storeL vs))
  iapply ltwp_wand $$ [Hp] [Hown]
  · iexact Hp
  · iintro %w_p ⟨%a, %loc, %v_loc, %v_loc', %v_old, %vh, %hpure, #Hha, Hloc_pt, HΦ⟩
    obtain ⟨rfl, hlook, hloan_old, hupd, hsz, hnotShr⟩ := hpure
    dsimp only [PL.Iris.EctxItem.fillItem]
    iapply (ltwp_assign_from_ownVal_store hlook hloan_old hupd hsz hisLLBC_ret hnotShr) $$
      Hha Hown Hloc_pt HΦ

/-- `Stmt.call dest fnName args` (`LWP`, arbitrary mask `E`) when the call produces detached
    `ownVal γt v_ret vs`. -/
theorem lwp_call_ownVal {γt : ThreadId} {env : PL.Iris.VarEnv} {dest : Place} {fnName : FunName}
    {args : List Operand} :
    LWP γt (PL.Iris.Expr.call fnName (args.map (toRuntimeOperand env))) s E (fun w_call =>
      iprop(∃ (vs : PL.PLVal) (v_ret : Val),
        ⌜w_call = .val vs ∧ v_ret.isLLBC = Bool.true⌝ ∗
        ownVal γt v_ret vs ∗
        LTWP γt (toRuntimePlace env dest) s E (fun w_p =>
          iprop(∃ (a : PL.Addr) (loc : RtLoc) (v_loc v_loc' v_old : Val) (vh : ValHole),
            ⌜w_p = .val [.ptr a] ∧ v_loc.lookup vh = some v_old ∧
              v_old.hasOuterLoan = Bool.false ∧ v_loc.update vh v_ret = some v_loc' ∧
              v_ret.sizeof = v_old.sizeof ∧ vh.insideSharedValue = Bool.false⌝ ∗
            HasHoleAddr loc v_loc vh a ∗
            (loc ↦llbc[γt] v_loc) ∗
            (∀ u_old, (loc ↦llbc[γt] v_loc') -∗ (u_old ↦anon[γt] v_old) -∗ Φ .unit))))) ⊢
    LWP γt (toRuntimeStmt env (.call dest fnName args)) s E Φ := by
  simp only [toRuntimeStmt_call]
  rw [← show (PL.Iris.EctxItem.storeR (toRuntimePlace env dest)).fillItem
        (.call fnName (args.map (toRuntimeOperand env))) =
      .store (toRuntimePlace env dest) (.call fnName (args.map (toRuntimeOperand env))) from rfl]
  iintro Hcall
  iapply (lwp_bind_fillItem (.storeR (toRuntimePlace env dest)))
  iapply lwp_wand $$ Hcall
  iintro %w_call ⟨%vs, %v_ret, %hw_call, Hown, Hp⟩
  rcases hw_call with ⟨rfl, hisLLBC_ret⟩
  dsimp only [PL.Iris.EctxItem.fillItem]
  rw [← show (PL.Iris.EctxItem.storeL vs).fillItem (toRuntimePlace env dest) =
      .store (toRuntimePlace env dest) (.val (.val vs)) from rfl]
  iapply (lwp_bind_fillItem (.storeL vs))
  iapply lwp_wand $$ [Hp] [Hown]
  · iapply ltwp_to_lwp; iexact Hp
  · iintro %w_p ⟨%a, %loc, %v_loc, %v_loc', %v_old, %vh, %hpure, #Hha, Hloc_pt, HΦ⟩
    obtain ⟨rfl, hlook, hloan_old, hupd, hsz, hnotShr⟩ := hpure
    dsimp only [PL.Iris.EctxItem.fillItem]
    iapply ltwp_to_lwp
    iapply (ltwp_assign_from_ownVal_store hlook hloan_old hupd hsz hisLLBC_ret hnotShr) $$
      Hha Hown Hloc_pt HΦ

private theorem ltwp_store_call_ownVal {γt : ThreadId} {env : PL.Iris.VarEnv} {dest : Place}
    {fnName : FunName} {args : List Operand} {Ψ : PL.Iris.RtVal → IProp GF} :
    LTWP γt (PL.Iris.Expr.call fnName (args.map (toRuntimeOperand env))) s E (fun w_call =>
      match w_call with
      | .val vs =>
        iprop(∃ (v_ret : Val),
          ⌜v_ret.isLLBC = Bool.true⌝ ∗
          ownVal γt v_ret vs ∗
          LTWP γt (toRuntimePlace env dest) s E (fun w_p =>
            iprop(∃ (a : PL.Addr) (loc : RtLoc) (v_loc v_loc' v_old : Val) (vh : ValHole),
              ⌜w_p = .val [.ptr a] ∧ v_loc.lookup vh = some v_old ∧
                v_old.hasOuterLoan = Bool.false ∧ v_loc.update vh v_ret = some v_loc' ∧
                v_ret.sizeof = v_old.sizeof ∧ vh.insideSharedValue = Bool.false⌝ ∗
              HasHoleAddr loc v_loc vh a ∗
              (loc ↦llbc[γt] v_loc) ∗
              (∀ u_old, (loc ↦llbc[γt] v_loc') -∗ (u_old ↦anon[γt] v_old) -∗ Ψ .unit))))
      | .eff eff => LTWP γt (.val (.eff eff)) s E Ψ) ⊢
    LTWP γt (.store (toRuntimePlace env dest) (.call fnName (args.map (toRuntimeOperand env)))) s E Ψ := by
  rw [← show (PL.Iris.EctxItem.storeR (toRuntimePlace env dest)).fillItem
        (.call fnName (args.map (toRuntimeOperand env))) =
      .store (toRuntimePlace env dest) (.call fnName (args.map (toRuntimeOperand env))) from rfl]
  iintro Hcall
  iapply (ltwp_bind_fillItem (.storeR (toRuntimePlace env dest)))
  iapply ltwp_wand $$ Hcall
  iintro %w_call Hw
  cases w_call with
  | val vs =>
    icases Hw with ⟨%v_ret, %hisLLBC_ret, Hown, Hp⟩
    dsimp only [PL.Iris.EctxItem.fillItem]
    rw [← show (PL.Iris.EctxItem.storeL vs).fillItem (toRuntimePlace env dest) =
        .store (toRuntimePlace env dest) (.val (.val vs)) from rfl]
    iapply (ltwp_bind_fillItem (.storeL vs))
    iapply ltwp_wand $$ [Hp] [Hown]
    · iexact Hp
    · iintro %w_p ⟨%a, %loc, %v_loc, %v_loc', %v_old, %vh, %hpure, #Hha, Hloc_pt, HΨ⟩
      obtain ⟨rfl, hlook, hloan_old, hupd, hsz, hnotShr⟩ := hpure
      dsimp only [PL.Iris.EctxItem.fillItem]
      iapply (ltwp_assign_from_ownVal_store hlook hloan_old hupd hsz hisLLBC_ret hnotShr) $$
        Hha Hown Hloc_pt HΨ
  | eff eff =>
    unfold LTWP
    iintro Hth
    iapply (PL.Iris.twp_pure_step (φ := (PL.Iris.EctxItem.storeR (toRuntimePlace env dest)).isBubbleCtx = Bool.true) rfl)
    iapply Hw $$ Hth

private theorem lwp_store_call_ownVal {γt : ThreadId} {env : PL.Iris.VarEnv} {dest : Place}
    {fnName : FunName} {args : List Operand} {Ψ : PL.Iris.RtVal → IProp GF} :
    LWP γt (PL.Iris.Expr.call fnName (args.map (toRuntimeOperand env))) s E (fun w_call =>
      match w_call with
      | .val vs =>
        iprop(∃ (v_ret : Val),
          ⌜v_ret.isLLBC = Bool.true⌝ ∗
          ownVal γt v_ret vs ∗
          LTWP γt (toRuntimePlace env dest) s E (fun w_p =>
            iprop(∃ (a : PL.Addr) (loc : RtLoc) (v_loc v_loc' v_old : Val) (vh : ValHole),
              ⌜w_p = .val [.ptr a] ∧ v_loc.lookup vh = some v_old ∧
                v_old.hasOuterLoan = Bool.false ∧ v_loc.update vh v_ret = some v_loc' ∧
                v_ret.sizeof = v_old.sizeof ∧ vh.insideSharedValue = Bool.false⌝ ∗
              HasHoleAddr loc v_loc vh a ∗
              (loc ↦llbc[γt] v_loc) ∗
              (∀ u_old, (loc ↦llbc[γt] v_loc') -∗ (u_old ↦anon[γt] v_old) -∗ Ψ .unit))))
      | .eff eff => iprop(▷ LWP γt (.val (.eff eff)) s E Ψ)) ⊢
    LWP γt (.store (toRuntimePlace env dest) (.call fnName (args.map (toRuntimeOperand env)))) s E Ψ := by
  rw [← show (PL.Iris.EctxItem.storeR (toRuntimePlace env dest)).fillItem
        (.call fnName (args.map (toRuntimeOperand env))) =
      .store (toRuntimePlace env dest) (.call fnName (args.map (toRuntimeOperand env))) from rfl]
  iintro Hcall
  iapply (lwp_bind_fillItem (.storeR (toRuntimePlace env dest)))
  iapply lwp_wand $$ Hcall
  iintro %w_call Hw
  cases w_call with
  | val vs =>
    icases Hw with ⟨%v_ret, %hisLLBC_ret, Hown, Hp⟩
    dsimp only [PL.Iris.EctxItem.fillItem]
    rw [← show (PL.Iris.EctxItem.storeL vs).fillItem (toRuntimePlace env dest) =
        .store (toRuntimePlace env dest) (.val (.val vs)) from rfl]
    iapply (lwp_bind_fillItem (.storeL vs))
    iapply lwp_wand $$ [Hp] [Hown]
    · iapply ltwp_to_lwp; iexact Hp
    · iintro %w_p ⟨%a, %loc, %v_loc, %v_loc', %v_old, %vh, %hpure, #Hha, Hloc_pt, HΨ⟩
      obtain ⟨rfl, hlook, hloan_old, hupd, hsz, hnotShr⟩ := hpure
      dsimp only [PL.Iris.EctxItem.fillItem]
      iapply ltwp_to_lwp
      iapply (ltwp_assign_from_ownVal_store hlook hloan_old hupd hsz hisLLBC_ret hnotShr) $$
        Hha Hown Hloc_pt HΨ
  | eff eff =>
    iapply (lwp_bubble_eff_lwp (Ki := .storeR (toRuntimePlace env dest)) rfl) $$ Hw

/-- `Stmt.call dest fnName args onUnwind` (`LTWP`, arbitrary mask `E`) supporting normal return
    (`w_call = .val vs`), unwinding panic (`w_call = .eff .panic`, skipping `dest` via `storeR`
    `bubbleEff` and stepping to `toRuntimeStmt env onUnwind`), and non-unwinding abort
    (`w_call = .eff .abort`, skipping `dest` and `onUnwind`). -/
theorem ltwp_call_ownVal_onUnwind {γt : ThreadId} {env : PL.Iris.VarEnv} {dest : Place}
    {fnName : FunName} {args : List Operand} {onUnwind : Stmt} :
    LTWP γt (PL.Iris.Expr.call fnName (args.map (toRuntimeOperand env))) s E (fun w_call =>
      match w_call with
      | .val vs =>
        iprop(∃ (v_ret : Val),
          ⌜v_ret.isLLBC = Bool.true⌝ ∗
          ownVal γt v_ret vs ∗
          LTWP γt (toRuntimePlace env dest) s E (fun w_p =>
            iprop(∃ (a : PL.Addr) (loc : RtLoc) (v_loc v_loc' v_old : Val) (vh : ValHole),
              ⌜w_p = .val [.ptr a] ∧ v_loc.lookup vh = some v_old ∧
                v_old.hasOuterLoan = Bool.false ∧ v_loc.update vh v_ret = some v_loc' ∧
                v_ret.sizeof = v_old.sizeof ∧ vh.insideSharedValue = Bool.false⌝ ∗
              HasHoleAddr loc v_loc vh a ∗
              (loc ↦llbc[γt] v_loc) ∗
              (∀ u_old, (loc ↦llbc[γt] v_loc') -∗ (u_old ↦anon[γt] v_old) -∗ Φ .unit))))
      | .eff .panic =>
        LTWP γt (toRuntimeStmt env onUnwind) s E Φ
      | .eff .abort =>
        Φ (.eff .abort)
      | _ =>
        iprop(False)) ⊢
    LTWP γt (toRuntimeStmt env (.call dest fnName args onUnwind)) s E Φ := by
  by_cases hpanic : onUnwind = .panic
  · subst hpanic
    simp only [toRuntimeStmt_call, toRuntimeStmt_panic]
    iintro Hcall
    iapply ltwp_store_call_ownVal
    iapply ltwp_wand $$ Hcall
    iintro %w_call Hw
    cases w_call with
    | val vs => iexact Hw
    | eff eff =>
      cases eff with
      | panic =>
        iexact Hw
      | abort =>
        iapply ltwp_value' $$ Hw
      | ret | brk _ | cont _ =>
        iexfalso; iexact Hw
  · have hon : toRuntimeStmt env (.call dest fnName args onUnwind) =
        PL.Iris.Expr.onUnwind (.store (toRuntimePlace env dest) (.call fnName (args.map (toRuntimeOperand env))))
          (toRuntimeStmt env onUnwind) := by
      rw [toRuntimeStmt_call_onUnwind]
      cases onUnwind <;> first | exact False.elim (hpanic rfl) | rfl
    rw [hon]
    iintro Hcall
    iapply ltwp_onUnwind_bind
    iapply ltwp_store_call_ownVal
    iapply ltwp_wand $$ Hcall
    iintro %w_call Hw
    cases w_call with
    | val vs =>
      icases Hw with ⟨%v_ret, %hisLLBC_ret, Hown, Hp⟩
      iexists v_ret
      isplit; · ipureintro; exact hisLLBC_ret
      iframe Hown
      iapply ltwp_wand $$ Hp
      iintro %w_p ⟨%a, %loc, %v_loc, %v_loc', %v_old, %vh, %hpure, #Hha, Hloc_pt, HΦ⟩
      iexists a, loc, v_loc, v_loc', v_old, vh
      isplit; · ipureintro; exact hpure
      iframe Hha Hloc_pt
      iintro %u_old Hloc_pt' Hanon_pt
      iapply HΦ $$ %u_old Hloc_pt' Hanon_pt
    | eff eff =>
      cases eff with
      | panic =>
        dsimp only
        iapply ltwp_value'
        dsimp only
        iexact Hw
      | abort =>
        dsimp only
        iapply ltwp_value'
        dsimp only
        iexact Hw
      | ret | brk _ | cont _ =>
        iexfalso; iexact Hw

/-- `Stmt.call dest fnName args onUnwind` (`LWP`, arbitrary mask `E`) supporting normal return
    (`w_call = .val vs`, storing into `dest` and proving `Φ .unit`), unwinding panic
    (`w_call = .eff .panic`, skipping `dest` via `storeR` `bubbleEff` and stepping to
    `LWP γt (toRuntimeStmt env onUnwind) s E Φ`), and non-unwinding abort
    (`w_call = .eff .abort`, skipping `dest` and `onUnwind` and proving `Φ (.eff .abort)`). -/
theorem lwp_call_ownVal_onUnwind {γt : ThreadId} {env : PL.Iris.VarEnv} {dest : Place}
    {fnName : FunName} {args : List Operand} {onUnwind : Stmt} :
    LWP γt (PL.Iris.Expr.call fnName (args.map (toRuntimeOperand env))) s E (fun w_call =>
      match w_call with
      | .val vs =>
        iprop(∃ (v_ret : Val),
          ⌜v_ret.isLLBC = Bool.true⌝ ∗
          ownVal γt v_ret vs ∗
          LTWP γt (toRuntimePlace env dest) s E (fun w_p =>
            iprop(∃ (a : PL.Addr) (loc : RtLoc) (v_loc v_loc' v_old : Val) (vh : ValHole),
              ⌜w_p = .val [.ptr a] ∧ v_loc.lookup vh = some v_old ∧
                v_old.hasOuterLoan = Bool.false ∧ v_loc.update vh v_ret = some v_loc' ∧
                v_ret.sizeof = v_old.sizeof ∧ vh.insideSharedValue = Bool.false⌝ ∗
              HasHoleAddr loc v_loc vh a ∗
              (loc ↦llbc[γt] v_loc) ∗
              (∀ u_old, (loc ↦llbc[γt] v_loc') -∗ (u_old ↦anon[γt] v_old) -∗ Φ .unit))))
      | .eff .panic =>
        iprop(▷ LWP γt (toRuntimeStmt env onUnwind) s E Φ)
      | .eff .abort =>
        iprop(▷ Φ (.eff .abort))
      | _ =>
        iprop(False)) ⊢
    LWP γt (toRuntimeStmt env (.call dest fnName args onUnwind)) s E Φ := by
  by_cases hpanic : onUnwind = .panic
  · subst hpanic
    simp only [toRuntimeStmt_call, toRuntimeStmt_panic]
    iintro Hcall
    iapply lwp_store_call_ownVal
    iapply lwp_wand $$ Hcall
    iintro %w_call Hw
    cases w_call with
    | val vs => iexact Hw
    | eff eff =>
      cases eff with
      | panic =>
        iexact Hw
      | abort =>
        iintro !>
        iapply lwp_value' $$ Hw
      | ret | brk _ | cont _ =>
        iexfalso; iexact Hw
  · have hon : toRuntimeStmt env (.call dest fnName args onUnwind) =
        PL.Iris.Expr.onUnwind (.store (toRuntimePlace env dest) (.call fnName (args.map (toRuntimeOperand env))))
          (toRuntimeStmt env onUnwind) := by
      rw [toRuntimeStmt_call_onUnwind]
      cases onUnwind <;> first | exact False.elim (hpanic rfl) | rfl
    rw [hon]
    iintro Hcall
    iapply lwp_onUnwind_bind
    iapply lwp_store_call_ownVal
    iapply lwp_wand $$ Hcall
    iintro %w_call Hw
    cases w_call with
    | val vs =>
      icases Hw with ⟨%v_ret, %hisLLBC_ret, Hown, Hp⟩
      iexists v_ret
      isplit; · ipureintro; exact hisLLBC_ret
      iframe Hown
      iapply ltwp_wand $$ Hp
      iintro %w_p ⟨%a, %loc, %v_loc, %v_loc', %v_old, %vh, %hpure, #Hha, Hloc_pt, HΦ⟩
      iexists a, loc, v_loc, v_loc', v_old, vh
      isplit; · ipureintro; exact hpure
      iframe Hha Hloc_pt
      iintro %u_old Hloc_pt' Hanon_pt !>
      iapply HΦ $$ %u_old Hloc_pt' Hanon_pt
    | eff eff =>
      cases eff with
      | panic =>
        dsimp only
        iintro !>
        iapply lwp_value'
        dsimp only
        iintro !>
        iexact Hw
      | abort =>
        dsimp only
        iintro !>
        iapply lwp_value'
        dsimp only
        iintro !>
        iexact Hw
      | ret | brk _ | cont _ =>
        iexfalso; iexact Hw

/-- `callWrap` bubbles `panic` (`TWP`). -/
theorem twp_callWrap_panic {localBlocks : List PL.BlockId} {retBlock : PL.BlockId} {retSz : Nat} :
    Φ (.eff .panic) ⊢
      WP (PL.Iris.Expr.callWrap localBlocks retBlock retSz (.val (.eff .panic))) @ s; E [{ Φ }] :=
  PL.Iris.twp_callWrap_panic

/-- `callWrap` bubbles `panic` (`LTWP`). -/
theorem ltwp_callWrap_panic {γt : ThreadId} {localBlocks : List PL.BlockId}
    {retBlock : PL.BlockId} {retSz : Nat} :
    Φ (.eff .panic) ⊢
      LTWP γt (PL.Iris.Expr.callWrap localBlocks retBlock retSz (.val (.eff .panic))) s E Φ :=
  twp_callWrap_panic.trans ltwp_of_twp

/-- `callWrap` bubbles `panic` (`WP`). -/
theorem wp_callWrap_panic {localBlocks : List PL.BlockId} {retBlock : PL.BlockId} {retSz : Nat} :
    ▷ Φ (.eff .panic) ⊢
      WP (PL.Iris.Expr.callWrap localBlocks retBlock retSz (.val (.eff .panic))) @ s; E {{ Φ }} :=
  PL.Iris.wp_callWrap_panic

/-- `callWrap` bubbles `panic` (`LWP`). -/
theorem lwp_callWrap_panic {γt : ThreadId} {localBlocks : List PL.BlockId}
    {retBlock : PL.BlockId} {retSz : Nat} :
    ▷ Φ (.eff .panic) ⊢
      LWP γt (PL.Iris.Expr.callWrap localBlocks retBlock retSz (.val (.eff .panic))) s E Φ := by
  unfold LWP
  iintro HΦ Hth
  iapply wp_callWrap_panic
  iintro !>
  iframe Hth HΦ

/-- `callWrap` bubbles `abort` (`TWP`). -/
theorem twp_callWrap_abort {localBlocks : List PL.BlockId} {retBlock : PL.BlockId} {retSz : Nat} :
    Φ (.eff .abort) ⊢
      WP (PL.Iris.Expr.callWrap localBlocks retBlock retSz (.val (.eff .abort))) @ s; E [{ Φ }] :=
  PL.Iris.twp_callWrap_abort

/-- `callWrap` bubbles `abort` (`LTWP`). -/
theorem ltwp_callWrap_abort {γt : ThreadId} {localBlocks : List PL.BlockId}
    {retBlock : PL.BlockId} {retSz : Nat} :
    Φ (.eff .abort) ⊢
      LTWP γt (PL.Iris.Expr.callWrap localBlocks retBlock retSz (.val (.eff .abort))) s E Φ :=
  twp_callWrap_abort.trans ltwp_of_twp

/-- `callWrap` bubbles `abort` (`WP`). -/
theorem wp_callWrap_abort {localBlocks : List PL.BlockId} {retBlock : PL.BlockId} {retSz : Nat} :
    ▷ Φ (.eff .abort) ⊢
      WP (PL.Iris.Expr.callWrap localBlocks retBlock retSz (.val (.eff .abort))) @ s; E {{ Φ }} :=
  PL.Iris.wp_callWrap_abort

/-- `callWrap` bubbles `abort` (`LWP`). -/
theorem lwp_callWrap_abort {γt : ThreadId} {localBlocks : List PL.BlockId}
    {retBlock : PL.BlockId} {retSz : Nat} :
    ▷ Φ (.eff .abort) ⊢
      LWP γt (PL.Iris.Expr.callWrap localBlocks retBlock retSz (.val (.eff .abort))) s E Φ := by
  unfold LWP
  iintro HΦ Hth
  iapply wp_callWrap_abort
  iintro !>
  iframe Hth HΦ

/-- High-level `LLBC` `callWrap` return rule (`LTWP`, arbitrary mask `E`):
    unregisters `retBlock ↦var[γt] v_ret` (`v_ret.hasOuterLoan = Bool.false`, `v_ret.sizeof = retSz`)
    from `LLBCThread γt`, deallocates all frame blocks via `PL.Iris.twp_callWrap_ret`, and returns
    `.val vs_ret` providing detached `ownVal γt v_ret vs_ret`. -/
theorem ltwp_callWrap_llbc_ret {γt : ThreadId} (bvs : List (PL.BlockId × PL.PLVal))
    {localBlocks : List PL.BlockId} {retBlock : PL.BlockId} {retSz : Nat} {v_ret : Val}
    (hlocals : bvs.map Prod.fst = localBlocks)
    (hloan : v_ret.hasOuterLoan = Bool.false)
    (hsz : v_ret.sizeof = retSz) :
    PL.Iris.ownBlocks bvs -∗
    (retBlock ↦var[γt] v_ret) -∗
    (∀ vs_ret,
      ⌜vs_ret.length = retSz⌝ -∗
      ownVal γt v_ret vs_ret -∗
      Φ (.val vs_ret)) -∗
    LTWP γt (PL.Iris.Expr.callWrap localBlocks retBlock retSz (.val (.eff .ret))) s E Φ := by
  iintro Hbvs Hret HΦ
  imod (llbcThread_unregister_block_to_ownVal hloan) $$ Hret with ⟨%vs_ret, %hlen_vs, Hret_sz, Hret_sl, Hown⟩
  have hlen_ret : vs_ret.length = retSz := hlen_vs.trans hsz
  rw [hsz]
  iapply ltwp_of_twp
  iapply (PL.Iris.twp_callWrap_ret bvs hlocals hlen_ret) $$ Hbvs Hret_sz Hret_sl
  iapply HΦ $$ [//] Hown

/-- High-level `LLBC` `callWrap` return rule (`LWP`, arbitrary mask `E`):
    unregisters `retBlock ↦var[γt] v_ret` from `LLBCThread γt`, deallocates all frame blocks via
    `PL.Iris.wp_callWrap_ret`, and returns `.val vs_ret` providing detached `ownVal γt v_ret vs_ret`. -/
theorem lwp_callWrap_llbc_ret {γt : ThreadId} (bvs : List (PL.BlockId × PL.PLVal))
    {localBlocks : List PL.BlockId} {retBlock : PL.BlockId} {retSz : Nat} {v_ret : Val}
    (hlocals : bvs.map Prod.fst = localBlocks)
    (hloan : v_ret.hasOuterLoan = Bool.false)
    (hsz : v_ret.sizeof = retSz) :
    PL.Iris.ownBlocks bvs -∗
    (retBlock ↦var[γt] v_ret) -∗
    ▷ (∀ vs_ret,
      ⌜vs_ret.length = retSz⌝ -∗
      ownVal γt v_ret vs_ret -∗
      Φ (.val vs_ret)) -∗
    LWP γt (PL.Iris.Expr.callWrap localBlocks retBlock retSz (.val (.eff .ret))) s E Φ := by
  iintro Hbvs Hret HΦ
  imod (llbcThread_unregister_block_to_ownVal hloan) $$ Hret with ⟨%vs_ret, %hlen_vs, Hret_sz, Hret_sl, Hown⟩
  have hlen_ret : vs_ret.length = retSz := hlen_vs.trans hsz
  rw [hsz]
  unfold LWP
  iintro Hth
  iapply (PL.Iris.wp_callWrap_ret bvs hlocals hlen_ret) $$ Hbvs Hret_sz Hret_sl
  iintro !>
  iframe Hth
  iapply HΦ $$ [//] Hown

/-- High-level `LLBC` `callWrap` return rule (`LTWP`) packing into `u_ret ↦anon[γt] v_ret`. -/
theorem ltwp_callWrap_llbc_ret_anon {γt : ThreadId} (bvs : List (PL.BlockId × PL.PLVal))
    {localBlocks : List PL.BlockId} {retBlock : PL.BlockId} {retSz : Nat} {v_ret : Val}
    (hlocals : bvs.map Prod.fst = localBlocks)
    (hloan : v_ret.hasOuterLoan = Bool.false)
    (hsz : v_ret.sizeof = retSz) :
    PL.Iris.ownBlocks bvs -∗
    (retBlock ↦var[γt] v_ret) -∗
    (∀ vs_ret u_ret,
      ⌜vs_ret.length = retSz⌝ -∗
      HasValConcretizes v_ret vs_ret -∗
      (u_ret ↦anon[γt] v_ret) -∗
      Φ (.val vs_ret)) -∗
    LTWP γt (PL.Iris.Expr.callWrap localBlocks retBlock retSz (.val (.eff .ret))) s E Φ := by
  iintro Hbvs Hret HΦ
  imod (llbcThread_unregister_block hloan) $$ Hret with ⟨%vs_ret, %u_ret, %hlen_vs, #Hvc, Hret_sz, Hret_sl, Hanon⟩
  have hlen_ret : vs_ret.length = retSz := hlen_vs.trans hsz
  rw [hsz]
  iapply ltwp_of_twp
  iapply (PL.Iris.twp_callWrap_ret bvs hlocals hlen_ret) $$ Hbvs Hret_sz Hret_sl
  iapply HΦ $$ [//] Hvc Hanon

/-- High-level `LLBC` `callWrap` return rule (`LWP`) packing into `u_ret ↦anon[γt] v_ret`. -/
theorem lwp_callWrap_llbc_ret_anon {γt : ThreadId} (bvs : List (PL.BlockId × PL.PLVal))
    {localBlocks : List PL.BlockId} {retBlock : PL.BlockId} {retSz : Nat} {v_ret : Val}
    (hlocals : bvs.map Prod.fst = localBlocks)
    (hloan : v_ret.hasOuterLoan = Bool.false)
    (hsz : v_ret.sizeof = retSz) :
    PL.Iris.ownBlocks bvs -∗
    (retBlock ↦var[γt] v_ret) -∗
    ▷ (∀ vs_ret u_ret,
      ⌜vs_ret.length = retSz⌝ -∗
      HasValConcretizes v_ret vs_ret -∗
      (u_ret ↦anon[γt] v_ret) -∗
      Φ (.val vs_ret)) -∗
    LWP γt (PL.Iris.Expr.callWrap localBlocks retBlock retSz (.val (.eff .ret))) s E Φ := by
  iintro Hbvs Hret HΦ
  imod (llbcThread_unregister_block hloan) $$ Hret with ⟨%vs_ret, %u_ret, %hlen_vs, #Hvc, Hret_sz, Hret_sl, Hanon⟩
  have hlen_ret : vs_ret.length = retSz := hlen_vs.trans hsz
  rw [hsz]
  unfold LWP
  iintro Hth
  iapply (PL.Iris.wp_callWrap_ret bvs hlocals hlen_ret) $$ Hbvs Hret_sz Hret_sl
  iintro !>
  iframe Hth
  iapply HΦ $$ [//] Hvc Hanon

/-! ### Mutual Function Verification (`AllFnSpecs`, `LAllFnSpecs`, `wp_prog_specs`, `lwp_prog_specs`) -/

/-- Family of `WP` function call specifications indexed by `i : ι`. -/
def AllFnSpecs (s : Stuckness) (E : CoPset) {ι : Type}
    (fnOf : ι → FunName) (argsOf : ι → List PL.PLVal)
    (Pre : ι → IProp GF) (Post : ι → PL.Iris.RtVal → IProp GF) : IProp GF :=
  iprop(∀ i : ι, Pre i -∗
    WP (PL.Iris.Expr.call (fnOf i) (PL.Iris.EctxItem.valExprs (argsOf i))) @ s; E {{ Post i }})

/-- Thread-local family of `LWP γt` function call specifications indexed by `i : ι`. -/
def LAllFnSpecs (γt : ThreadId) (s : Stuckness) (E : CoPset) {ι : Type}
    (fnOf : ι → FunName) (argsOf : ι → List PL.PLVal)
    (Pre : ι → IProp GF) (Post : ι → PL.Iris.RtVal → IProp GF) : IProp GF :=
  iprop(∀ i : ι, Pre i -∗
    LWP γt (PL.Iris.Expr.call (fnOf i) (PL.Iris.EctxItem.valExprs (argsOf i))) s E (Post i))

/-- **Mutual Function Verification (`wp_prog_specs`)**:
    verifies an arbitrary family of (possibly mutually recursive) function specifications `i : ι`
    in `prog : LLBC.Prog` simultaneously via Löb induction. -/
theorem wp_prog_specs {prog : LLBC.Prog} {s : Stuckness} {E : CoPset} {ι : Type}
    {fnOf : ι → FunName} {argsOf : ι → List PL.PLVal}
    {Pre : ι → IProp GF} {Post : ι → PL.Iris.RtVal → IProp GF}
    (Hspecs : ∀ i : ι, ∃ fd : FunDecl,
      prog.findFun? (fnOf i) = some fd ∧
      (PL.compileFunDecl fd).params.length = (argsOf i).length ∧
      ((PL.compileFunDecl fd).params ++
        (PL.compileFunDecl fd).retVar :: (PL.compileFunDecl fd).locals.map Prod.fst).Nodup ∧
      (⊢@{IProp GF}
        ownLLBCProg prog -∗
        □ AllFnSpecs s E fnOf argsOf Pre Post -∗
        Pre i -∗
        ∀ (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
          ⌜paramBlocks.length = (argsOf i).length ∧
            localBlocks'.length = (PL.compileFunDecl fd).locals.length ∧
            (∀ x, calleeEnv x =
              PL.lookupVarBlock
                ((PL.compileFunDecl fd).params.zip paramBlocks ++
                  ((PL.compileFunDecl fd).retVar, retBlock) ::
                    ((PL.compileFunDecl fd).locals.map Prod.fst).zip localBlocks') x)⌝ -∗
          (retBlock ↦sz fd.retTy.sizeof) -∗
          (⟨retBlock, 0⟩ ↦slice (List.replicate fd.retTy.sizeof .bot)) -∗
          PL.Iris.ownBlocks (paramBlocks.zip (argsOf i) ++
            localBlocks'.zip ((PL.compileFunDecl fd).locals.map (fun p => List.replicate p.2 .bot))) -∗
          WP (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock fd.retTy.sizeof
              (toRuntimeStmt calleeEnv fd.body)) @ s; E {{ Post i }})) :
    ⊢@{IProp GF} ownLLBCProg prog -∗ □ AllFnSpecs s E fnOf argsOf Pre Post := by
  iintro #Hprog
  iloeb as IH
  iintro !>
  unfold AllFnSpecs
  iintro %i Hpre
  obtain ⟨fd, hfind, hlen, hnodup, hbody⟩ := Hspecs i
  unfold AllFnSpecs at hbody
  ihave #Hfn := ownLLBCProg_lookup hfind $$ Hprog
  iapply (wp_call_invoke hlen hnodup) $$ Hfn
  iintro !> %calleeEnv %paramBlocks %localBlocks' %retBlock %hframe Hret_sz Hret_sl Hbvs
  iapply hbody $$ Hprog IH Hpre %calleeEnv %paramBlocks %localBlocks' %retBlock
    [//] Hret_sz Hret_sl Hbvs

/-- **Thread-Local Mutual Function Verification (`lwp_prog_specs`)**:
    verifies an arbitrary family of function specifications in `LWP γt` simultaneously via Löb induction. -/
theorem lwp_prog_specs {γt : ThreadId} {prog : LLBC.Prog} {s : Stuckness} {E : CoPset} {ι : Type}
    {fnOf : ι → FunName} {argsOf : ι → List PL.PLVal}
    {Pre : ι → IProp GF} {Post : ι → PL.Iris.RtVal → IProp GF}
    (Hspecs : ∀ i : ι, ∃ fd : FunDecl,
      prog.findFun? (fnOf i) = some fd ∧
      (PL.compileFunDecl fd).params.length = (argsOf i).length ∧
      ((PL.compileFunDecl fd).params ++
        (PL.compileFunDecl fd).retVar :: (PL.compileFunDecl fd).locals.map Prod.fst).Nodup ∧
      (⊢@{IProp GF}
        ownLLBCProg prog -∗
        □ LAllFnSpecs γt s E fnOf argsOf Pre Post -∗
        Pre i -∗
        ∀ (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
          ⌜paramBlocks.length = (argsOf i).length ∧
            localBlocks'.length = (PL.compileFunDecl fd).locals.length ∧
            (∀ x, calleeEnv x =
              PL.lookupVarBlock
                ((PL.compileFunDecl fd).params.zip paramBlocks ++
                  ((PL.compileFunDecl fd).retVar, retBlock) ::
                    ((PL.compileFunDecl fd).locals.map Prod.fst).zip localBlocks') x)⌝ -∗
          (retBlock ↦sz fd.retTy.sizeof) -∗
          (⟨retBlock, 0⟩ ↦slice (List.replicate fd.retTy.sizeof .bot)) -∗
          PL.Iris.ownBlocks (paramBlocks.zip (argsOf i) ++
            localBlocks'.zip ((PL.compileFunDecl fd).locals.map (fun p => List.replicate p.2 .bot))) -∗
          LWP γt (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock fd.retTy.sizeof
              (toRuntimeStmt calleeEnv fd.body)) s E (Post i))) :
    ⊢@{IProp GF} ownLLBCProg prog -∗ □ LAllFnSpecs γt s E fnOf argsOf Pre Post := by
  iintro #Hprog
  iloeb as IH
  iintro !>
  unfold LAllFnSpecs
  iintro %i Hpre
  obtain ⟨fd, hfind, hlen, hnodup, hbody⟩ := Hspecs i
  unfold LAllFnSpecs at hbody
  ihave #Hfn := ownLLBCProg_lookup hfind $$ Hprog
  iapply (lwp_call_invoke hlen hnodup) $$ Hfn
  iintro !> %calleeEnv %paramBlocks %localBlocks' %retBlock %hframe Hret_sz Hret_sl Hbvs
  iapply hbody $$ Hprog IH Hpre %calleeEnv %paramBlocks %localBlocks' %retBlock
    [//] Hret_sz Hret_sl Hbvs

/-- **Thread- & Mask-Quantified Mutual Function Verification (`lwp_prog_specs_quant`)**:
    proves `□ (∀ γt E, ⌜↑syncN ⊆ E⌝ -∗ LAllFnSpecs γt s E ...)` via Löb induction. -/
theorem lwp_prog_specs_quant {prog : LLBC.Prog} {s : Stuckness} {ι : ThreadId → CoPset → Type}
    {fnOf : ∀ γt E, ι γt E → FunName} {argsOf : ∀ γt E, ι γt E → List PL.PLVal}
    {Pre : ∀ γt E, ι γt E → IProp GF} {Post : ∀ γt E, ι γt E → PL.Iris.RtVal → IProp GF}
    (Hspecs : ∀ (γt : ThreadId) (E : CoPset), ↑syncN ⊆ E → ∀ (i : ι γt E), ∃ fd : FunDecl,
      prog.findFun? (fnOf γt E i) = some fd ∧
      (PL.compileFunDecl fd).params.length = (argsOf γt E i).length ∧
      ((PL.compileFunDecl fd).params ++
        (PL.compileFunDecl fd).retVar :: (PL.compileFunDecl fd).locals.map Prod.fst).Nodup ∧
      (⊢@{IProp GF}
        ownLLBCProg prog -∗
        □ (∀ γt' E', ⌜↑syncN ⊆ E'⌝ -∗
            LAllFnSpecs γt' s E' (fnOf γt' E') (argsOf γt' E') (Pre γt' E') (Post γt' E')) -∗
        Pre γt E i -∗
        ∀ (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
          ⌜paramBlocks.length = (argsOf γt E i).length ∧
            localBlocks'.length = (PL.compileFunDecl fd).locals.length ∧
            (∀ x, calleeEnv x =
              PL.lookupVarBlock
                ((PL.compileFunDecl fd).params.zip paramBlocks ++
                  ((PL.compileFunDecl fd).retVar, retBlock) ::
                    ((PL.compileFunDecl fd).locals.map Prod.fst).zip localBlocks') x)⌝ -∗
          (retBlock ↦sz fd.retTy.sizeof) -∗
          (⟨retBlock, 0⟩ ↦slice (List.replicate fd.retTy.sizeof .bot)) -∗
          PL.Iris.ownBlocks (paramBlocks.zip (argsOf γt E i) ++
            localBlocks'.zip ((PL.compileFunDecl fd).locals.map (fun p => List.replicate p.2 .bot))) -∗
          LWP γt (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock fd.retTy.sizeof
              (toRuntimeStmt calleeEnv fd.body)) s E (Post γt E i))) :
    ⊢@{IProp GF} ownLLBCProg prog -∗
      □ (∀ (γt : ThreadId) (E : CoPset), ⌜↑syncN ⊆ E⌝ -∗
          LAllFnSpecs γt s E (fnOf γt E) (argsOf γt E) (Pre γt E) (Post γt E)) := by
  iintro #Hprog
  iloeb as IH
  iintro !> %γt %E %hsub
  unfold LAllFnSpecs
  iintro %i Hpre
  obtain ⟨fd, hfind, hlen, hnodup, hbody⟩ := Hspecs γt E hsub i
  unfold LAllFnSpecs at hbody
  ihave #Hfn := ownLLBCProg_lookup hfind $$ Hprog
  iapply (lwp_call_invoke hlen hnodup) $$ Hfn
  iintro !> %calleeEnv %paramBlocks %localBlocks' %retBlock %hframe Hret_sz Hret_sl Hbvs
  iapply hbody $$ Hprog IH Hpre %calleeEnv %paramBlocks %localBlocks' %retBlock
    [//] Hret_sz Hret_sl Hbvs

end StmtRules

/-! ## Section 6: Adequacy (`llbc_adequacy`, `llbc_adequacy_steps`, `llbc_twp_adequacy`) -/

private theorem lwp_adequacy_from_fns {hlc : HasLC} {GF : BundledGFunctors} [LLBCGS hlc GF]
    {γt : ThreadId} {fns : PL.Iris.FnEnv} {e : PL.Iris.Expr} {s : Stuckness} {E : CoPset}
    {Φ : PL.Iris.RtVal → IProp GF}
    (Hwp : ⊢@{IProp GF} ([∗map] f ↦ fd ∈ fns, (f ↦fn fd)) -∗ LWP γt e s E Φ) :
    ([∗map] f ↦ fd ∈ fns, (f ↦fn fd)) ∗ LLBCThread γt ⊢
      WP e @ s; E {{ v, LLBCThread γt ∗ Φ v }} := by
  unfold LWP at Hwp
  iintro ⟨Hfns, Hth⟩
  iapply Hwp $$ Hfns Hth

private theorem ltwp_adequacy_from_fns {hlc : HasLC} {GF : BundledGFunctors} [LLBCGS hlc GF]
    {γt : ThreadId} {fns : PL.Iris.FnEnv} {e : PL.Iris.Expr} {s : Stuckness} {E : CoPset}
    {Φ : PL.Iris.RtVal → IProp GF}
    (Hwp : ⊢@{IProp GF} ([∗map] f ↦ fd ∈ fns, (f ↦fn fd)) -∗ LTWP γt e s E Φ) :
    ([∗map] f ↦ fd ∈ fns, (f ↦fn fd)) ∗ LLBCThread γt ⊢
      WP e @ s; E [{ v, LLBCThread γt ∗ Φ v }] := by
  unfold LTWP at Hwp
  iintro ⟨Hfns, Hth⟩
  iapply Hwp $$ Hfns Hth

section Adequacy

open Iris Iris.BI Iris.ProgramLogic

/-- **Iris Adequacy for `LLBC.Iris`** starting from an empty heap `(fns, ∅ : PL.Iris.RtMem)`
    with an open semantic ADT environment `adtEnv`:
    allocates `PLStateInterp` + initial empty `LLBCThread γt` (via `llbcThread_alloc_empty`). -/
theorem llbc_adequacy_empty_adt {GF : BundledGFunctors} [LLBCBaseGpreS .hasLC GF]
    (adtEnv : ∀ [LLBCBaseGS .hasLC GF], SemAdtEnv .hasLC GF)
    (adtEnv_wf : ∀ [base : LLBCBaseGS .hasLC GF],
      WellFormedSemAdtEnv (@adtEnv base))
    (fns : PL.Iris.FnEnv) (e : PL.Iris.Expr) (φ : PL.Iris.RtVal → Prop)
    (Hwp : ∀ [LLBCGS .hasLC GF] (γt : ThreadId),
      ⊢@{IProp GF} ([∗map] f ↦ fd ∈ fns, (f ↦fn fd)) -∗
        LWP γt e .NotStuck ⊤ (fun v => iprop(⌜φ v⌝))) :
    adequate .NotStuck e { fns := fns, heap := (∅ : PL.Iris.RtMem) } (fun v _ => φ v) := by
  refine wp_adequacy (GF := GF) .NotStuck e { fns := fns, heap := (∅ : PL.Iris.RtMem) } φ ?_
  intro inst κs
  imod PL.Iris.plGhost_init_empty_names (GF := GF) fns with ⟨%γfn, %γsz, %γcell, Hσ, Hfns⟩
  let instBase : LLBCBaseGS .hasLC GF :=
    { toLLBCBaseGpreS := inferInstance
      invGS := inst
      fnName := γfn
      sizeName := γsz
      cellName := γcell }
  letI instLLBC : LLBCGS .hasLC GF :=
    LLBCGS.ofBase (@adtEnv instBase) (@adtEnv_wf instBase)
  imod llbcThread_alloc_empty (hlc := .hasLC) (GF := GF) with ⟨%γt, Hth⟩
  ihave Hσ' : PL.Iris.PLStateInterp { fns := fns, heap := (∅ : PL.Iris.RtMem) } $$ [Hσ]
  · iexact Hσ
  ihave Hpair : ([∗map] f ↦ fd ∈ fns, (f ↦fn fd)) ∗ LLBCThread γt $$ [Hfns Hth]
  · ihave Hfns' : ([∗map] f ↦ fd ∈ fns, (f ↦fn fd)) $$ [Hfns]
    · iexact Hfns
    iframe Hfns' Hth
  ihave Hwp' : WP e @ Stuckness.NotStuck; ⊤ {{ v, LLBCThread γt ∗ ⌜φ v⌝ }} $$ [Hpair]
  · refine BIBase.Entails.trans (Q := iprop(([∗map] f ↦ fd ∈ fns, (f ↦fn fd)) ∗ LLBCThread γt))
      ?_ (lwp_adequacy_from_fns (@Hwp instLLBC γt))
    change Iris.ProofMode.Entails' _ _
    iexact Hpair
  imodintro
  iexists (fun σ _ => PL.Iris.PLStateInterp σ), (fun _ => iprop(True))
  simp only []
  iframe Hσ'
  iapply wp_wand $$ Hwp'
  iintro %v ⟨_, %hφ⟩
  ipureintro; exact hφ

/-- **Iris Adequacy for `LLBC.Iris`** starting from `(fns, ∅ : PL.Iris.RtMem)` with `SemAdtEnv.empty`. -/
theorem llbc_adequacy_empty {GF : BundledGFunctors} [LLBCBaseGpreS .hasLC GF]
    (fns : PL.Iris.FnEnv) (e : PL.Iris.Expr) (φ : PL.Iris.RtVal → Prop)
    (Hwp : ∀ [LLBCGS .hasLC GF] (γt : ThreadId),
      ⊢@{IProp GF} ([∗map] f ↦ fd ∈ fns, (f ↦fn fd)) -∗
        LWP γt e .NotStuck ⊤ (fun v => iprop(⌜φ v⌝))) :
    adequate .NotStuck e { fns := fns, heap := (∅ : PL.Iris.RtMem) } (fun v _ => φ v) :=
  llbc_adequacy_empty_adt (fun [_] => SemAdtEnv.empty) (fun [_] => WellFormedSemAdtEnv.empty)
    fns e φ Hwp

/-- Concrete `LLBCS` instantiation of `llbc_adequacy_empty_adt` with open `adtEnv`. -/
theorem llbc_adequacy_adt
    (adtEnv : ∀ [LLBCBaseGS .hasLC LLBCS], SemAdtEnv .hasLC LLBCS)
    (adtEnv_wf : ∀ [base : LLBCBaseGS .hasLC LLBCS],
      WellFormedSemAdtEnv (@adtEnv base))
    (fns : PL.Iris.FnEnv) (e : PL.Iris.Expr) (φ : PL.Iris.RtVal → Prop)
    (Hwp : ∀ [LLBCGS .hasLC LLBCS] (γt : ThreadId),
      ⊢@{IProp LLBCS} ([∗map] f ↦ fd ∈ fns, (f ↦fn fd)) -∗
        LWP γt e .NotStuck ⊤ (fun v => iprop(⌜φ v⌝))) :
    adequate .NotStuck e { fns := fns, heap := (∅ : PL.Iris.RtMem) } (fun v _ => φ v) :=
  llbc_adequacy_empty_adt (GF := LLBCS) adtEnv adtEnv_wf fns e φ Hwp

/-- Concrete `LLBCS` instantiation of `llbc_adequacy_empty` with `SemAdtEnv.empty`. -/
theorem llbc_adequacy (fns : PL.Iris.FnEnv) (e : PL.Iris.Expr) (φ : PL.Iris.RtVal → Prop)
    (Hwp : ∀ [LLBCGS .hasLC LLBCS] (γt : ThreadId),
      ⊢@{IProp LLBCS} ([∗map] f ↦ fd ∈ fns, (f ↦fn fd)) -∗
        LWP γt e .NotStuck ⊤ (fun v => iprop(⌜φ v⌝))) :
    adequate .NotStuck e { fns := fns, heap := (∅ : PL.Iris.RtMem) } (fun v _ => φ v) :=
  llbc_adequacy_empty (GF := LLBCS) fns e φ Hwp

/-! ### `LLBC.Prog` Adequacy (`llbc_adequacy_prog`, `llbc_adequacy_steps`, `llbc_twp_adequacy`) -/

/-- General custom-`GF` partial adequacy for an `LLBC.Prog` with open `adtEnv`. -/
theorem llbc_adequacy_prog_gen {GF : BundledGFunctors} [LLBCBaseGpreS .hasLC GF]
    (adtEnv : ∀ [LLBCBaseGS .hasLC GF], SemAdtEnv .hasLC GF)
    (adtEnv_wf : ∀ [base : LLBCBaseGS .hasLC GF],
      WellFormedSemAdtEnv (@adtEnv base))
    (prog : LLBC.Prog) (e : PL.Iris.Expr) (φ : PL.Iris.RtVal → Prop)
    (Hwp : ∀ [LLBCGS .hasLC GF] (γt : ThreadId),
      ⊢@{IProp GF} ownLLBCProg prog -∗ LWP γt e .NotStuck ⊤ (fun v => iprop(⌜φ v⌝))) :
    adequate .NotStuck e
      { fns := PL.Iris.Prog.toFnEnv (PL.compileProg prog), heap := (∅ : PL.Iris.RtMem) }
      (fun v _ => φ v) :=
  llbc_adequacy_empty_adt (GF := GF) adtEnv adtEnv_wf
    (PL.Iris.Prog.toFnEnv (PL.compileProg prog)) e φ Hwp

/-- **Partial Adequacy for an `LLBC.Prog`** (`LWP`) with open `adtEnv` on `LLBCS`. -/
theorem llbc_adequacy_prog_adt
    (adtEnv : ∀ [LLBCBaseGS .hasLC LLBCS], SemAdtEnv .hasLC LLBCS)
    (adtEnv_wf : ∀ [base : LLBCBaseGS .hasLC LLBCS],
      WellFormedSemAdtEnv (@adtEnv base))
    (prog : LLBC.Prog) (e : PL.Iris.Expr) (φ : PL.Iris.RtVal → Prop)
    (Hwp : ∀ [LLBCGS .hasLC LLBCS] (γt : ThreadId),
      ⊢@{IProp LLBCS} ownLLBCProg prog -∗ LWP γt e .NotStuck ⊤ (fun v => iprop(⌜φ v⌝))) :
    adequate .NotStuck e
      { fns := PL.Iris.Prog.toFnEnv (PL.compileProg prog), heap := (∅ : PL.Iris.RtMem) }
      (fun v _ => φ v) :=
  llbc_adequacy_prog_gen (GF := LLBCS) adtEnv adtEnv_wf prog e φ Hwp

/-- **Partial Adequacy for an `LLBC.Prog`** (`LWP`) with `SemAdtEnv.empty` on `LLBCS`. -/
theorem llbc_adequacy_prog (prog : LLBC.Prog) (e : PL.Iris.Expr) (φ : PL.Iris.RtVal → Prop)
    (Hwp : ∀ [LLBCGS .hasLC LLBCS] (γt : ThreadId),
      ⊢@{IProp LLBCS} ownLLBCProg prog -∗ LWP γt e .NotStuck ⊤ (fun v => iprop(⌜φ v⌝))) :
    adequate .NotStuck e
      { fns := PL.Iris.Prog.toFnEnv (PL.compileProg prog), heap := (∅ : PL.Iris.RtMem) }
      (fun v _ => φ v) :=
  llbc_adequacy_prog_adt (fun [_] => SemAdtEnv.empty) (fun [_] => WellFormedSemAdtEnv.empty) prog e φ Hwp

/-- **Multi-Step Strong Adequacy (`llbc_adequacy_steps_adt`)**:
    for any `n`-step execution `([e], { fns := fns, heap := ∅ }) -<κs>->ₜₚ^[n] (t₂, σ₂)`,
    concludes every thread in `t₂` is not stuck and any value result satisfies `φ`. -/
theorem llbc_adequacy_steps_adt {GF : BundledGFunctors} [LLBCBaseGpreS .hasLC GF]
    (adtEnv : ∀ [LLBCBaseGS .hasLC GF], SemAdtEnv .hasLC GF)
    (adtEnv_wf : ∀ [base : LLBCBaseGS .hasLC GF],
      WellFormedSemAdtEnv (@adtEnv base))
    (fns : PL.Iris.FnEnv) (e : PL.Iris.Expr) (s : Stuckness)
    (n : Nat) (κs : List Unit) (t₂ : List PL.Iris.Expr) (σ₂ : PL.Iris.RtState)
    (φ : PL.Iris.RtVal → Prop)
    (Hwp : ∀ [LLBCGS .hasLC GF] (γt : ThreadId),
      ⊢@{IProp GF} ([∗map] f ↦ fd ∈ fns, (f ↦fn fd)) -∗
        LWP γt e s ⊤ (fun v => iprop(⌜φ v⌝)))
    (Hsteps : ([e], { fns := fns, heap := (∅ : PL.Iris.RtMem) }) -<κs>->ₜₚ^[n] (t₂, σ₂)) :
    (∀ e₂, s = .NotStuck → e₂ ∈ t₂ → PrimStep.NotStuck (e₂, σ₂)) ∧
    (∀ (v₂ : PL.Iris.RtVal) (t₂' : List PL.Iris.Expr),
      t₂ = [PL.Iris.Expr.val v₂] ++ t₂' → φ v₂) := by
  refine wp_strong_adequacy (GF := GF) s [e] { fns := fns, heap := (∅ : PL.Iris.RtMem) }
    n κs t₂ σ₂ _ (fun _ => 0) ?_ Hsteps
  iintro %inst
  imod PL.Iris.plGhost_init_empty_names (GF := GF) fns with ⟨%γfn, %γsz, %γcell, Hσ, Hfns⟩
  let instBase : LLBCBaseGS .hasLC GF :=
    { toLLBCBaseGpreS := inferInstance
      invGS := inst
      fnName := γfn
      sizeName := γsz
      cellName := γcell }
  letI instLLBC : LLBCGS .hasLC GF :=
    LLBCGS.ofBase (@adtEnv instBase) (@adtEnv_wf instBase)
  imod llbcThread_alloc_empty (hlc := .hasLC) (GF := GF) with ⟨%γt, Hth⟩
  ihave Hσ' : PL.Iris.PLStateInterp { fns := fns, heap := (∅ : PL.Iris.RtMem) } $$ [Hσ]
  · iexact Hσ
  ihave Hpair : ([∗map] f ↦ fd ∈ fns, (f ↦fn fd)) ∗ LLBCThread γt $$ [Hfns Hth]
  · ihave Hfns' : ([∗map] f ↦ fd ∈ fns, (f ↦fn fd)) $$ [Hfns]
    · iexact Hfns
    iframe Hfns' Hth
  ihave Hwp' : WP e @ s; ⊤ {{ v, LLBCThread γt ∗ ⌜φ v⌝ }} $$ [Hpair]
  · refine BIBase.Entails.trans (Q := iprop(([∗map] f ↦ fd ∈ fns, (f ↦fn fd)) ∗ LLBCThread γt))
      ?_ (lwp_adequacy_from_fns (@Hwp instLLBC γt))
    change Iris.ProofMode.Entails' _ _
    iexact Hpair
  iexists (fun σ _ _ _ => PL.Iris.PLStateInterp σ), [fun v => iprop(LLBCThread γt ∗ ⌜φ v⌝)],
    (fun _ => iprop(True)), (fun _ _ _ _ => fupd_intro)
  imodintro
  dsimp only
  iframe Hσ'
  isplitl [Hwp']
  · iapply BigSepL2.bigSepL2_singleton
    iexact Hwp'
  · iintro %es' %t2' %Heq %Hlen %Hns _ Hes' _
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro _
    cases es' with
    | nil => simp at Hlen
    | cons e' es_rest =>
      cases es_rest with
      | nil =>
        cases hval : toVal e' with
        | none =>
          ipureintro
          refine ⟨Hns, ?_⟩
          intro v₂ t₂' ht₂
          simp only [List.cons_append, List.nil_append] at Heq
          rw [Heq] at ht₂
          simp only [List.singleton_append, List.cons.injEq] at ht₂
          rcases ht₂ with ⟨rfl, _⟩
          change toVal (PL.Iris.Expr.val v₂) = none at hval
          cases hval
        | some v' =>
          let ψ : PL.Iris.RtVal → IProp GF := fun v => iprop(LLBCThread γt ∗ ⌜φ v⌝)
          have h_elim : ([∗list] e;Φ ∈ [e'];([ψ]),
              (toVal e).elim iprop(True) Φ) ⊢@{IProp GF} iprop(LLBCThread γt ∗ ⌜φ v'⌝) := by
            iintro H
            icases BigSepL2.bigSepL2_singleton.mp $$ H with H'
            have hval_eq : (toVal e').elim iprop(True) ψ =
                iprop(LLBCThread γt ∗ ⌜φ v'⌝) := by rw [hval]; rfl
            rw [← hval_eq]
            iexact H'
          icases h_elim $$ Hes' with ⟨_, %hv'⟩
          ipureintro
          refine ⟨Hns, ?_⟩
          intro v₂ t₂' ht₂
          simp only [List.cons_append, List.nil_append] at Heq
          rw [Heq] at ht₂
          simp only [List.singleton_append, List.cons.injEq] at ht₂
          rcases ht₂ with ⟨rfl, _⟩
          have hval' : toVal (PL.Iris.Expr.val v₂) = some v₂ := rfl
          rw [hval] at hval'
          cases hval'
          exact hv'
      | cons _ _ => simp at Hlen

/-- Concrete `LLBCS` multi-step strong adequacy with `SemAdtEnv.empty`. -/
theorem llbc_adequacy_steps
    (fns : PL.Iris.FnEnv) (e : PL.Iris.Expr) (s : Stuckness)
    (n : Nat) (κs : List Unit) (t₂ : List PL.Iris.Expr) (σ₂ : PL.Iris.RtState)
    (φ : PL.Iris.RtVal → Prop)
    (Hwp : ∀ [LLBCGS .hasLC LLBCS] (γt : ThreadId),
      ⊢@{IProp LLBCS} ([∗map] f ↦ fd ∈ fns, (f ↦fn fd)) -∗
        LWP γt e s ⊤ (fun v => iprop(⌜φ v⌝)))
    (Hsteps : ([e], { fns := fns, heap := (∅ : PL.Iris.RtMem) }) -<κs>->ₜₚ^[n] (t₂, σ₂)) :
    (∀ e₂, s = .NotStuck → e₂ ∈ t₂ → PrimStep.NotStuck (e₂, σ₂)) ∧
    (∀ (v₂ : PL.Iris.RtVal) (t₂' : List PL.Iris.Expr),
      t₂ = [PL.Iris.Expr.val v₂] ++ t₂' → φ v₂) :=
  llbc_adequacy_steps_adt (GF := LLBCS)
    (fun [_] => SemAdtEnv.empty) (fun [_] => WellFormedSemAdtEnv.empty)
    fns e s n κs t₂ σ₂ φ Hwp Hsteps

/-- Multi-step strong adequacy for `LLBC.Prog` with open `adtEnv` on `LLBCS`. -/
theorem llbc_adequacy_prog_steps_adt
    (adtEnv : ∀ [LLBCBaseGS .hasLC LLBCS], SemAdtEnv .hasLC LLBCS)
    (adtEnv_wf : ∀ [base : LLBCBaseGS .hasLC LLBCS],
      WellFormedSemAdtEnv (@adtEnv base))
    (prog : LLBC.Prog) (e : PL.Iris.Expr) (s : Stuckness)
    (n : Nat) (κs : List Unit) (t₂ : List PL.Iris.Expr) (σ₂ : PL.Iris.RtState)
    (φ : PL.Iris.RtVal → Prop)
    (Hwp : ∀ [LLBCGS .hasLC LLBCS] (γt : ThreadId),
      ⊢@{IProp LLBCS} ownLLBCProg prog -∗
        LWP γt e s ⊤ (fun v => iprop(⌜φ v⌝)))
    (Hsteps : ([e], { fns := PL.Iris.Prog.toFnEnv (PL.compileProg prog), heap := (∅ : PL.Iris.RtMem) })
      -<κs>->ₜₚ^[n] (t₂, σ₂)) :
    (∀ e₂, s = .NotStuck → e₂ ∈ t₂ → PrimStep.NotStuck (e₂, σ₂)) ∧
    (∀ (v₂ : PL.Iris.RtVal) (t₂' : List PL.Iris.Expr),
      t₂ = [PL.Iris.Expr.val v₂] ++ t₂' → φ v₂) :=
  llbc_adequacy_steps_adt (GF := LLBCS) adtEnv adtEnv_wf
    (PL.Iris.Prog.toFnEnv (PL.compileProg prog)) e s n κs t₂ σ₂ φ Hwp Hsteps

/-- Multi-step strong adequacy for `LLBC.Prog` with `SemAdtEnv.empty` on `LLBCS`. -/
theorem llbc_adequacy_prog_steps
    (prog : LLBC.Prog) (e : PL.Iris.Expr) (s : Stuckness)
    (n : Nat) (κs : List Unit) (t₂ : List PL.Iris.Expr) (σ₂ : PL.Iris.RtState)
    (φ : PL.Iris.RtVal → Prop)
    (Hwp : ∀ [LLBCGS .hasLC LLBCS] (γt : ThreadId),
      ⊢@{IProp LLBCS} ownLLBCProg prog -∗
        LWP γt e s ⊤ (fun v => iprop(⌜φ v⌝)))
    (Hsteps : ([e], { fns := PL.Iris.Prog.toFnEnv (PL.compileProg prog), heap := (∅ : PL.Iris.RtMem) })
      -<κs>->ₜₚ^[n] (t₂, σ₂)) :
    (∀ e₂, s = .NotStuck → e₂ ∈ t₂ → PrimStep.NotStuck (e₂, σ₂)) ∧
    (∀ (v₂ : PL.Iris.RtVal) (t₂' : List PL.Iris.Expr),
      t₂ = [PL.Iris.Expr.val v₂] ++ t₂' → φ v₂) :=
  llbc_adequacy_prog_steps_adt
    (fun [_] => SemAdtEnv.empty) (fun [_] => WellFormedSemAdtEnv.empty)
    prog e s n κs t₂ σ₂ φ Hwp Hsteps

/-- General total-adequacy (`LTWP` → strong normalization) with open `adtEnv`. -/
theorem llbc_twp_adequacy_empty_adt {hlc : HasLC} {GF : BundledGFunctors}
    [LLBCBaseGpreS hlc GF]
    (adtEnv : ∀ [LLBCBaseGS hlc GF], SemAdtEnv hlc GF)
    (adtEnv_wf : ∀ [base : LLBCBaseGS hlc GF],
      WellFormedSemAdtEnv (@adtEnv base))
    (fns : PL.Iris.FnEnv) (e : PL.Iris.Expr) (s : Stuckness)
    (Hwp : ∀ [LLBCGS hlc GF] (γt : ThreadId),
      ⊢@{IProp GF} ([∗map] f ↦ fd ∈ fns, (f ↦fn fd)) -∗
        LTWP γt e s ⊤ (fun _ => iprop(True))) :
    Relation.StronglyNormalizing Language.ErasedStep
      ([e], { fns := fns, heap := (∅ : PL.Iris.RtMem) }) := by
  refine twp_total (hlc := hlc) (GF := GF) s e
    { fns := fns, heap := (∅ : PL.Iris.RtMem) } (fun _ => iprop(True)) 0 0 ?_
  iintro %inst
  imod PL.Iris.plGhost_init_empty_names (hlc := hlc) (GF := GF) fns with ⟨%γfn, %γsz, %γcell, Hσ, Hfns⟩
  let instBase : LLBCBaseGS hlc GF :=
    { toLLBCBaseGpreS := inferInstance
      invGS := inst
      fnName := γfn
      sizeName := γsz
      cellName := γcell }
  letI instLLBC : LLBCGS hlc GF :=
    LLBCGS.ofBase (@adtEnv instBase) (@adtEnv_wf instBase)
  imod llbcThread_alloc_empty (hlc := hlc) (GF := GF) with ⟨%γt, Hth⟩
  ihave Hσ' : PL.Iris.PLStateInterp { fns := fns, heap := (∅ : PL.Iris.RtMem) } $$ [Hσ]
  · iexact Hσ
  ihave Hpair : ([∗map] f ↦ fd ∈ fns, (f ↦fn fd)) ∗ LLBCThread γt $$ [Hfns Hth]
  · ihave Hfns' : ([∗map] f ↦ fd ∈ fns, (f ↦fn fd)) $$ [Hfns]
    · iexact Hfns
    iframe Hfns' Hth
  ihave Hwp' : WP e @ s; ⊤ [{ v, LLBCThread γt ∗ iprop(True) }] $$ [Hpair]
  · refine BIBase.Entails.trans (Q := iprop(([∗map] f ↦ fd ∈ fns, (f ↦fn fd)) ∗ LLBCThread γt))
      ?_ (ltwp_adequacy_from_fns (@Hwp instLLBC γt))
    change Iris.ProofMode.Entails' _ _
    iexact Hpair
  imodintro
  iexists (fun σ _ _ _ => PL.Iris.PLStateInterp σ), (fun _ => 0),
    (fun _ => iprop(True)), (fun _ _ _ _ => fupd_intro)
  dsimp only
  iframe Hσ'
  iintro _
  iapply twp.wand $$ Hwp'
  iintro %v _
  ipureintro; trivial

/-- Total adequacy (`LTWP` → strong normalization) with `SemAdtEnv.empty`. -/
theorem llbc_twp_adequacy_empty {hlc : HasLC} {GF : BundledGFunctors}
    [LLBCBaseGpreS hlc GF]
    (fns : PL.Iris.FnEnv) (e : PL.Iris.Expr) (s : Stuckness)
    (Hwp : ∀ [LLBCGS hlc GF] (γt : ThreadId),
      ⊢@{IProp GF} ([∗map] f ↦ fd ∈ fns, (f ↦fn fd)) -∗
        LTWP γt e s ⊤ (fun _ => iprop(True))) :
    Relation.StronglyNormalizing Language.ErasedStep
      ([e], { fns := fns, heap := (∅ : PL.Iris.RtMem) }) :=
  llbc_twp_adequacy_empty_adt (hlc := hlc) (GF := GF)
    (fun [_] => SemAdtEnv.empty) (fun [_] => WellFormedSemAdtEnv.empty)
    fns e s Hwp

/-- Concrete `LLBCS` total adequacy with open `adtEnv`. -/
theorem llbc_twp_adequacy_adt
    (adtEnv : ∀ [LLBCBaseGS .hasLC LLBCS], SemAdtEnv .hasLC LLBCS)
    (adtEnv_wf : ∀ [base : LLBCBaseGS .hasLC LLBCS],
      WellFormedSemAdtEnv (@adtEnv base))
    (fns : PL.Iris.FnEnv) (e : PL.Iris.Expr) (s : Stuckness)
    (Hwp : ∀ [LLBCGS .hasLC LLBCS] (γt : ThreadId),
      ⊢@{IProp LLBCS} ([∗map] f ↦ fd ∈ fns, (f ↦fn fd)) -∗
        LTWP γt e s ⊤ (fun _ => iprop(True))) :
    Relation.StronglyNormalizing Language.ErasedStep
      ([e], { fns := fns, heap := (∅ : PL.Iris.RtMem) }) :=
  llbc_twp_adequacy_empty_adt (hlc := .hasLC) (GF := LLBCS) adtEnv adtEnv_wf fns e s Hwp

/-- Concrete `LLBCS` total adequacy with `SemAdtEnv.empty`. -/
theorem llbc_twp_adequacy
    (fns : PL.Iris.FnEnv) (e : PL.Iris.Expr) (s : Stuckness)
    (Hwp : ∀ [LLBCGS .hasLC LLBCS] (γt : ThreadId),
      ⊢@{IProp LLBCS} ([∗map] f ↦ fd ∈ fns, (f ↦fn fd)) -∗
        LTWP γt e s ⊤ (fun _ => iprop(True))) :
    Relation.StronglyNormalizing Language.ErasedStep
      ([e], { fns := fns, heap := (∅ : PL.Iris.RtMem) }) :=
  llbc_twp_adequacy_empty (hlc := .hasLC) (GF := LLBCS) fns e s Hwp

/-- Total adequacy for `LLBC.Prog` with open `adtEnv` on `LLBCS`. -/
theorem llbc_twp_adequacy_prog_adt
    (adtEnv : ∀ [LLBCBaseGS .hasLC LLBCS], SemAdtEnv .hasLC LLBCS)
    (adtEnv_wf : ∀ [base : LLBCBaseGS .hasLC LLBCS],
      WellFormedSemAdtEnv (@adtEnv base))
    (prog : LLBC.Prog) (e : PL.Iris.Expr) (s : Stuckness)
    (Hwp : ∀ [LLBCGS .hasLC LLBCS] (γt : ThreadId),
      ⊢@{IProp LLBCS} ownLLBCProg prog -∗
        LTWP γt e s ⊤ (fun _ => iprop(True))) :
    Relation.StronglyNormalizing Language.ErasedStep
      ([e], { fns := PL.Iris.Prog.toFnEnv (PL.compileProg prog), heap := (∅ : PL.Iris.RtMem) }) :=
  llbc_twp_adequacy_adt adtEnv adtEnv_wf
    (PL.Iris.Prog.toFnEnv (PL.compileProg prog)) e s Hwp

/-- Total adequacy for `LLBC.Prog` with `SemAdtEnv.empty` on `LLBCS`. -/
theorem llbc_twp_adequacy_prog
    (prog : LLBC.Prog) (e : PL.Iris.Expr) (s : Stuckness)
    (Hwp : ∀ [LLBCGS .hasLC LLBCS] (γt : ThreadId),
      ⊢@{IProp LLBCS} ownLLBCProg prog -∗
        LTWP γt e s ⊤ (fun _ => iprop(True))) :
    Relation.StronglyNormalizing Language.ErasedStep
      ([e], { fns := PL.Iris.Prog.toFnEnv (PL.compileProg prog), heap := (∅ : PL.Iris.RtMem) }) :=
  llbc_twp_adequacy_prog_adt
    (fun [_] => SemAdtEnv.empty) (fun [_] => WellFormedSemAdtEnv.empty)
    prog e s Hwp

end Adequacy

/-! ## Section 7: Raw PL Program Points-To, Call Invocation, and Combined Adequacy -/

section PLProgSpecs

open Iris Iris.BI Iris.ProgramLogic

/-- Ownership of all function entries of a `PL.Prog` in the ghost function environment. -/
def ownPLProg {hlc : HasLC} {GF : BundledGFunctors} [LLBCGS hlc GF]
    (plProg : PL.Prog) : IProp GF :=
  iprop([∗list] fd ∈ plProg, (fd.name ↦fn fd))

instance instTimelessOwnPLProg {hlc : HasLC} {GF : BundledGFunctors} [LLBCGS hlc GF]
    (plProg : PL.Prog) : Timeless (ownPLProg (GF := GF) plProg) := by
  unfold ownPLProg; infer_instance

instance instPersistentOwnPLProg {hlc : HasLC} {GF : BundledGFunctors} [LLBCGS hlc GF]
    (plProg : PL.Prog) : Persistent (ownPLProg (GF := GF) plProg) := by
  unfold ownPLProg; infer_instance

@[simp]
theorem ownPLProg_nil {hlc : HasLC} {GF : BundledGFunctors} [LLBCGS hlc GF] :
    ownPLProg (GF := GF) [] = iprop(emp) := by
  simp [ownPLProg]

@[simp]
theorem ownPLProg_cons {hlc : HasLC} {GF : BundledGFunctors} [LLBCGS hlc GF]
    (fd : PL.FunDecl) (rest : PL.Prog) :
    ownPLProg (GF := GF) (fd :: rest) = iprop((fd.name ↦fn fd) ∗ ownPLProg rest) := by
  simp [ownPLProg]

theorem ownPLProg_lookup {hlc : HasLC} {GF : BundledGFunctors} [LLBCGS hlc GF]
    (plProg : PL.Prog) {fd : PL.FunDecl} (hmem : fd ∈ plProg) :
    ownPLProg (GF := GF) plProg ⊢ fd.name ↦fn fd := by
  induction plProg with
  | nil => cases hmem
  | cons f rest ih =>
    rw [ownPLProg_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · iintro ⟨Hf, _⟩; iexact Hf
    · iintro ⟨_, Hrest⟩; iapply (ih hmem'); iexact Hrest

theorem ownPLProg_of_toFnEnv {hlc : HasLC} {GF : BundledGFunctors} [LLBCGS hlc GF]
    (plProg : PL.Prog) (huniq : (plProg.map PL.FunDecl.name).Nodup) :
    ([∗map] f ↦ fd ∈ PL.Iris.Prog.toFnEnv plProg, (f ↦fn fd)) ⊢ ownPLProg (GF := GF) plProg := by
  induction plProg with
  | nil =>
    rw [ownPLProg_nil]
    iintro _; itrivial
  | cons fd rest ih =>
    rw [ownPLProg_cons]
    have hnodup := List.nodup_cons.mp huniq
    have hnone : Iris.Std.PartialMap.get? (M := PL.Iris.FnEnvF) (PL.Iris.Prog.toFnEnv rest) fd.name = none := by
      rw [PL.Iris.Prog.get?_toFnEnv]
      unfold PL.Prog.findFun?
      cases hf : rest.find? (fun d => d.name == fd.name) with
      | none => rfl
      | some fd' =>
        have hmem := List.find?_some hf
        simp only [beq_iff_eq] at hmem
        have hmem_rest : fd' ∈ rest := List.mem_of_find?_eq_some hf
        exact False.elim (hnodup.1 (hmem ▸ List.mem_map_of_mem hmem_rest))
    iintro Hmap
    dsimp only [PL.Iris.Prog.toFnEnv]
    icases (BigSepM.bigSepM_insert (M := PL.Iris.FnEnvF) hnone).mp $$ Hmap with ⟨Hfd, Hrest⟩
    iframe Hfd
    iapply (ih hnodup.2) $$ Hrest

/-- **Raw PL function call invocation (total WP)**: allocates parameter/local/return blocks,
    binds `calleeEnv`, and steps `Expr.call fnName (valExprs argVals)` to `Expr.callWrap ...`. -/
theorem twp_pl_call_invoke {hlc : HasLC} {GF : BundledGFunctors} [LLBCGS hlc GF]
    {fnName : PL.FunName} {plFd : PL.FunDecl} {argVals : List PL.PLVal}
    {s : Stuckness} {E : CoPset} {Φ : PL.Iris.RtVal → IProp GF}
    (hlen : plFd.params.length = argVals.length)
    (hnodup : (plFd.params ++ plFd.retVar :: plFd.locals.map Prod.fst).Nodup) :
    fnName ↦fn plFd -∗
    (∀ (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
        ⌜paramBlocks.length = argVals.length ∧ localBlocks'.length = plFd.locals.length⌝ -∗
        (retBlock ↦sz plFd.retSz) -∗
        (⟨retBlock, 0⟩ ↦slice (List.replicate plFd.retSz .bot)) -∗
        PL.Iris.ownBlocks (paramBlocks.zip argVals ++
          localBlocks'.zip (plFd.locals.map (fun p => List.replicate p.2 .bot))) -∗
        WP (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock plFd.retSz
            (PL.Iris.toRuntimeStmt calleeEnv plFd.body)) @ s; E [{ Φ }]) -∗
    WP (PL.Iris.Expr.call fnName (PL.Iris.EctxItem.valExprs argVals)) @ s; E [{ Φ }] :=
  PL.Iris.twp_call hlen hnodup

/-- **Raw PL function call invocation (partial WP)**. -/
theorem wp_pl_call_invoke {hlc : HasLC} {GF : BundledGFunctors} [LLBCGS hlc GF]
    {fnName : PL.FunName} {plFd : PL.FunDecl} {argVals : List PL.PLVal}
    {s : Stuckness} {E : CoPset} {Φ : PL.Iris.RtVal → IProp GF}
    (hlen : plFd.params.length = argVals.length)
    (hnodup : (plFd.params ++ plFd.retVar :: plFd.locals.map Prod.fst).Nodup) :
    fnName ↦fn plFd -∗
    ▷ (∀ (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
        ⌜paramBlocks.length = argVals.length ∧ localBlocks'.length = plFd.locals.length⌝ -∗
        (retBlock ↦sz plFd.retSz) -∗
        (⟨retBlock, 0⟩ ↦slice (List.replicate plFd.retSz .bot)) -∗
        PL.Iris.ownBlocks (paramBlocks.zip argVals ++
          localBlocks'.zip (plFd.locals.map (fun p => List.replicate p.2 .bot))) -∗
        WP (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock plFd.retSz
            (PL.Iris.toRuntimeStmt calleeEnv plFd.body)) @ s; E {{ Φ }}) -∗
    WP (PL.Iris.Expr.call fnName (PL.Iris.EctxItem.valExprs argVals)) @ s; E {{ Φ }} := by
  iintro #Hfn Hbody
  iapply PL.Iris.wp_call hlen hnodup $$ Hfn
  iintro !> %calleeEnv %paramBlocks %localBlocks' %retBlock %hframe Hret_sz Hret_sl Hbvs
  iapply Hbody $$ %calleeEnv %paramBlocks %localBlocks' %retBlock [//] Hret_sz Hret_sl Hbvs

/-- **`LTWP` variant of `twp_pl_call_invoke`**. -/
theorem ltwp_pl_call_invoke {hlc : HasLC} {GF : BundledGFunctors} [LLBCGS hlc GF]
    {γt : ThreadId} {fnName : PL.FunName} {plFd : PL.FunDecl} {argVals : List PL.PLVal}
    {s : Stuckness} {E : CoPset} {Φ : PL.Iris.RtVal → IProp GF}
    (hlen : plFd.params.length = argVals.length)
    (hnodup : (plFd.params ++ plFd.retVar :: plFd.locals.map Prod.fst).Nodup) :
    fnName ↦fn plFd -∗
    (∀ (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
        ⌜paramBlocks.length = argVals.length ∧ localBlocks'.length = plFd.locals.length⌝ -∗
        (retBlock ↦sz plFd.retSz) -∗
        (⟨retBlock, 0⟩ ↦slice (List.replicate plFd.retSz .bot)) -∗
        PL.Iris.ownBlocks (paramBlocks.zip argVals ++
          localBlocks'.zip (plFd.locals.map (fun p => List.replicate p.2 .bot))) -∗
        LTWP γt (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock plFd.retSz
            (PL.Iris.toRuntimeStmt calleeEnv plFd.body)) s E Φ) -∗
    LTWP γt (PL.Iris.Expr.call fnName (PL.Iris.EctxItem.valExprs argVals)) s E Φ := by
  unfold LTWP
  iintro #Hfn Hbody Hth
  iapply (twp_pl_call_invoke hlen hnodup) $$ Hfn
  iintro %calleeEnv %paramBlocks %localBlocks' %retBlock %hframe Hret_sz Hret_sl Hbvs
  iapply Hbody $$ %calleeEnv %paramBlocks %localBlocks' %retBlock [//] Hret_sz Hret_sl Hbvs Hth

/-- **`LWP` variant of `wp_pl_call_invoke`**. -/
theorem lwp_pl_call_invoke {hlc : HasLC} {GF : BundledGFunctors} [LLBCGS hlc GF]
    {γt : ThreadId} {fnName : PL.FunName} {plFd : PL.FunDecl} {argVals : List PL.PLVal}
    {s : Stuckness} {E : CoPset} {Φ : PL.Iris.RtVal → IProp GF}
    (hlen : plFd.params.length = argVals.length)
    (hnodup : (plFd.params ++ plFd.retVar :: plFd.locals.map Prod.fst).Nodup) :
    fnName ↦fn plFd -∗
    ▷ (∀ (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
        ⌜paramBlocks.length = argVals.length ∧ localBlocks'.length = plFd.locals.length⌝ -∗
        (retBlock ↦sz plFd.retSz) -∗
        (⟨retBlock, 0⟩ ↦slice (List.replicate plFd.retSz .bot)) -∗
        PL.Iris.ownBlocks (paramBlocks.zip argVals ++
          localBlocks'.zip (plFd.locals.map (fun p => List.replicate p.2 .bot))) -∗
        LWP γt (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock plFd.retSz
            (PL.Iris.toRuntimeStmt calleeEnv plFd.body)) s E Φ) -∗
    LWP γt (PL.Iris.Expr.call fnName (PL.Iris.EctxItem.valExprs argVals)) s E Φ := by
  unfold LWP
  iintro #Hfn Hbody Hth
  iapply (wp_pl_call_invoke hlen hnodup) $$ Hfn
  iintro !> %calleeEnv %paramBlocks %localBlocks' %retBlock %hframe Hret_sz Hret_sl Hbvs
  iapply Hbody $$ %calleeEnv %paramBlocks %localBlocks' %retBlock [//] Hret_sz Hret_sl Hbvs Hth

/-- **Combined Mutual-Recursion Löb Induction for Mixed LLBC + Raw-PL Programs (`wp_pl_prog_specs`)**:
    for an LLBC program `llbcProg` and an external raw-PL program `plProg`, verifies an arbitrary
    mutually recursive family `i : ι` where each `i` is either a compiled LLBC function in `llbcProg`
    or a raw-PL function in `plProg`. -/
theorem wp_pl_prog_specs {hlc : HasLC} {GF : BundledGFunctors} [LLBCGS hlc GF]
    {llbcProg : LLBC.Prog} {plProg : PL.Prog} {s : Stuckness} {E : CoPset} {ι : Type}
    {fnOf : ι → FunName} {argsOf : ι → List PL.PLVal}
    {Pre : ι → IProp GF} {Post : ι → PL.Iris.RtVal → IProp GF}
    (Hspecs : ∀ i : ι,
      (∃ fd : FunDecl,
        llbcProg.findFun? (fnOf i) = some fd ∧
        (PL.compileFunDecl fd).params.length = (argsOf i).length ∧
        ((PL.compileFunDecl fd).params ++
          (PL.compileFunDecl fd).retVar :: (PL.compileFunDecl fd).locals.map Prod.fst).Nodup ∧
        (⊢@{IProp GF}
          ownLLBCProg llbcProg -∗
          ownPLProg plProg -∗
          □ AllFnSpecs s E fnOf argsOf Pre Post -∗
          Pre i -∗
          ∀ (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
            ⌜paramBlocks.length = (argsOf i).length ∧
              localBlocks'.length = (PL.compileFunDecl fd).locals.length ∧
              (∀ x, calleeEnv x =
                PL.lookupVarBlock
                  ((PL.compileFunDecl fd).params.zip paramBlocks ++
                    ((PL.compileFunDecl fd).retVar, retBlock) ::
                      ((PL.compileFunDecl fd).locals.map Prod.fst).zip localBlocks') x)⌝ -∗
            (retBlock ↦sz fd.retTy.sizeof) -∗
            (⟨retBlock, 0⟩ ↦slice (List.replicate fd.retTy.sizeof .bot)) -∗
            PL.Iris.ownBlocks (paramBlocks.zip (argsOf i) ++
              localBlocks'.zip ((PL.compileFunDecl fd).locals.map (fun p => List.replicate p.2 .bot))) -∗
            WP (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock fd.retTy.sizeof
                (toRuntimeStmt calleeEnv fd.body)) @ s; E {{ Post i }})) ∨
      (∃ plFd : PL.FunDecl,
        plFd ∈ plProg ∧
        plFd.name = fnOf i ∧
        plFd.params.length = (argsOf i).length ∧
        (plFd.params ++ plFd.retVar :: plFd.locals.map Prod.fst).Nodup ∧
        (⊢@{IProp GF}
          ownLLBCProg llbcProg -∗
          ownPLProg plProg -∗
          □ AllFnSpecs s E fnOf argsOf Pre Post -∗
          Pre i -∗
          ∀ (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
            ⌜paramBlocks.length = (argsOf i).length ∧ localBlocks'.length = plFd.locals.length⌝ -∗
            (retBlock ↦sz plFd.retSz) -∗
            (⟨retBlock, 0⟩ ↦slice (List.replicate plFd.retSz .bot)) -∗
            PL.Iris.ownBlocks (paramBlocks.zip (argsOf i) ++
              localBlocks'.zip (plFd.locals.map (fun p => List.replicate p.2 .bot))) -∗
            WP (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock plFd.retSz
                (PL.Iris.toRuntimeStmt calleeEnv plFd.body)) @ s; E {{ Post i }}))) :
    ⊢@{IProp GF} ownLLBCProg llbcProg -∗ ownPLProg plProg -∗ □ AllFnSpecs s E fnOf argsOf Pre Post := by
  iintro #Hllbc #Hpl
  iloeb as IH
  iintro !>
  unfold AllFnSpecs
  iintro %i Hpre
  rcases Hspecs i with ⟨fd, hfind, hlen, hnodup, hbody⟩ | ⟨plFd, hmem, hname, hlen, hnodup, hbody⟩
  · unfold AllFnSpecs at hbody
    ihave #Hfn := ownLLBCProg_lookup hfind $$ Hllbc
    iapply (wp_call_invoke hlen hnodup) $$ Hfn
    iintro !> %calleeEnv %paramBlocks %localBlocks' %retBlock %hframe Hret_sz Hret_sl Hbvs
    iapply hbody $$ Hllbc Hpl IH Hpre %calleeEnv %paramBlocks %localBlocks' %retBlock
      [//] Hret_sz Hret_sl Hbvs
  · unfold AllFnSpecs at hbody
    ihave #Hfn := ownPLProg_lookup plProg hmem $$ Hpl
    have hfn_rw : (plFd.name ↦fn plFd) ⊢@{IProp GF} ((fnOf i) ↦fn plFd) := by rw [hname]
    ihave #Hfn' := hfn_rw $$ Hfn
    iapply (wp_pl_call_invoke hlen hnodup) $$ Hfn'
    iintro !> %calleeEnv %paramBlocks %localBlocks' %retBlock %hframe Hret_sz Hret_sl Hbvs
    iapply hbody $$ Hllbc Hpl IH Hpre %calleeEnv %paramBlocks %localBlocks' %retBlock
      [//] Hret_sz Hret_sl Hbvs

/-- **Thread-Local Combined Mutual-Recursion Löb Induction (`lwp_pl_prog_specs`)**. -/
theorem lwp_pl_prog_specs {hlc : HasLC} {GF : BundledGFunctors} [LLBCGS hlc GF]
    {γt : ThreadId} {llbcProg : LLBC.Prog} {plProg : PL.Prog} {s : Stuckness} {E : CoPset} {ι : Type}
    {fnOf : ι → FunName} {argsOf : ι → List PL.PLVal}
    {Pre : ι → IProp GF} {Post : ι → PL.Iris.RtVal → IProp GF}
    (Hspecs : ∀ i : ι,
      (∃ fd : FunDecl,
        llbcProg.findFun? (fnOf i) = some fd ∧
        (PL.compileFunDecl fd).params.length = (argsOf i).length ∧
        ((PL.compileFunDecl fd).params ++
          (PL.compileFunDecl fd).retVar :: (PL.compileFunDecl fd).locals.map Prod.fst).Nodup ∧
        (⊢@{IProp GF}
          ownLLBCProg llbcProg -∗
          ownPLProg plProg -∗
          □ LAllFnSpecs γt s E fnOf argsOf Pre Post -∗
          Pre i -∗
          ∀ (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
            ⌜paramBlocks.length = (argsOf i).length ∧
              localBlocks'.length = (PL.compileFunDecl fd).locals.length ∧
              (∀ x, calleeEnv x =
                PL.lookupVarBlock
                  ((PL.compileFunDecl fd).params.zip paramBlocks ++
                    ((PL.compileFunDecl fd).retVar, retBlock) ::
                      ((PL.compileFunDecl fd).locals.map Prod.fst).zip localBlocks') x)⌝ -∗
            (retBlock ↦sz fd.retTy.sizeof) -∗
            (⟨retBlock, 0⟩ ↦slice (List.replicate fd.retTy.sizeof .bot)) -∗
            PL.Iris.ownBlocks (paramBlocks.zip (argsOf i) ++
              localBlocks'.zip ((PL.compileFunDecl fd).locals.map (fun p => List.replicate p.2 .bot))) -∗
            LWP γt (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock fd.retTy.sizeof
                (toRuntimeStmt calleeEnv fd.body)) s E (Post i))) ∨
      (∃ plFd : PL.FunDecl,
        plFd ∈ plProg ∧
        plFd.name = fnOf i ∧
        plFd.params.length = (argsOf i).length ∧
        (plFd.params ++ plFd.retVar :: plFd.locals.map Prod.fst).Nodup ∧
        (⊢@{IProp GF}
          ownLLBCProg llbcProg -∗
          ownPLProg plProg -∗
          □ LAllFnSpecs γt s E fnOf argsOf Pre Post -∗
          Pre i -∗
          ∀ (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
            ⌜paramBlocks.length = (argsOf i).length ∧ localBlocks'.length = plFd.locals.length⌝ -∗
            (retBlock ↦sz plFd.retSz) -∗
            (⟨retBlock, 0⟩ ↦slice (List.replicate plFd.retSz .bot)) -∗
            PL.Iris.ownBlocks (paramBlocks.zip (argsOf i) ++
              localBlocks'.zip (plFd.locals.map (fun p => List.replicate p.2 .bot))) -∗
            LWP γt (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock plFd.retSz
                (PL.Iris.toRuntimeStmt calleeEnv plFd.body)) s E (Post i)))) :
    ⊢@{IProp GF} ownLLBCProg llbcProg -∗ ownPLProg plProg -∗ □ LAllFnSpecs γt s E fnOf argsOf Pre Post := by
  iintro #Hllbc #Hpl
  iloeb as IH
  iintro !>
  unfold LAllFnSpecs
  iintro %i Hpre
  rcases Hspecs i with ⟨fd, hfind, hlen, hnodup, hbody⟩ | ⟨plFd, hmem, hname, hlen, hnodup, hbody⟩
  · unfold LAllFnSpecs at hbody
    ihave #Hfn := ownLLBCProg_lookup hfind $$ Hllbc
    iapply (lwp_call_invoke hlen hnodup) $$ Hfn
    iintro !> %calleeEnv %paramBlocks %localBlocks' %retBlock %hframe Hret_sz Hret_sl Hbvs
    iapply hbody $$ Hllbc Hpl IH Hpre %calleeEnv %paramBlocks %localBlocks' %retBlock
      [//] Hret_sz Hret_sl Hbvs
  · unfold LAllFnSpecs at hbody
    ihave #Hfn := ownPLProg_lookup plProg hmem $$ Hpl
    have hfn_rw : (plFd.name ↦fn plFd) ⊢@{IProp GF} ((fnOf i) ↦fn plFd) := by rw [hname]
    ihave #Hfn' := hfn_rw $$ Hfn
    iapply (lwp_pl_call_invoke hlen hnodup) $$ Hfn'
    iintro !> %calleeEnv %paramBlocks %localBlocks' %retBlock %hframe Hret_sz Hret_sl Hbvs
    iapply hbody $$ Hllbc Hpl IH Hpre %calleeEnv %paramBlocks %localBlocks' %retBlock
      [//] Hret_sz Hret_sl Hbvs

/-- **Thread- & Mask-Quantified Combined Mutual-Recursion Löb Induction (`lwp_pl_prog_specs_quant`)**. -/
theorem lwp_pl_prog_specs_quant {hlc : HasLC} {GF : BundledGFunctors} [LLBCGS hlc GF]
    {llbcProg : LLBC.Prog} {plProg : PL.Prog} {s : Stuckness} {ι : ThreadId → CoPset → Type}
    {fnOf : ∀ γt E, ι γt E → FunName} {argsOf : ∀ γt E, ι γt E → List PL.PLVal}
    {Pre : ∀ γt E, ι γt E → IProp GF} {Post : ∀ γt E, ι γt E → PL.Iris.RtVal → IProp GF}
    (Hspecs : ∀ (γt : ThreadId) (E : CoPset), ↑syncN ⊆ E → ∀ (i : ι γt E),
      (∃ fd : FunDecl,
        llbcProg.findFun? (fnOf γt E i) = some fd ∧
        (PL.compileFunDecl fd).params.length = (argsOf γt E i).length ∧
        ((PL.compileFunDecl fd).params ++
          (PL.compileFunDecl fd).retVar :: (PL.compileFunDecl fd).locals.map Prod.fst).Nodup ∧
        (⊢@{IProp GF}
          ownLLBCProg llbcProg -∗
          ownPLProg plProg -∗
          □ (∀ γt' E', ⌜↑syncN ⊆ E'⌝ -∗
              LAllFnSpecs γt' s E' (fnOf γt' E') (argsOf γt' E') (Pre γt' E') (Post γt' E')) -∗
          Pre γt E i -∗
          ∀ (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
            ⌜paramBlocks.length = (argsOf γt E i).length ∧
              localBlocks'.length = (PL.compileFunDecl fd).locals.length ∧
              (∀ x, calleeEnv x =
                PL.lookupVarBlock
                  ((PL.compileFunDecl fd).params.zip paramBlocks ++
                    ((PL.compileFunDecl fd).retVar, retBlock) ::
                      ((PL.compileFunDecl fd).locals.map Prod.fst).zip localBlocks') x)⌝ -∗
            (retBlock ↦sz fd.retTy.sizeof) -∗
            (⟨retBlock, 0⟩ ↦slice (List.replicate fd.retTy.sizeof .bot)) -∗
            PL.Iris.ownBlocks (paramBlocks.zip (argsOf γt E i) ++
              localBlocks'.zip ((PL.compileFunDecl fd).locals.map (fun p => List.replicate p.2 .bot))) -∗
            LWP γt (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock fd.retTy.sizeof
                (toRuntimeStmt calleeEnv fd.body)) s E (Post γt E i))) ∨
      (∃ plFd : PL.FunDecl,
        plFd ∈ plProg ∧
        plFd.name = fnOf γt E i ∧
        plFd.params.length = (argsOf γt E i).length ∧
        (plFd.params ++ plFd.retVar :: plFd.locals.map Prod.fst).Nodup ∧
        (⊢@{IProp GF}
          ownLLBCProg llbcProg -∗
          ownPLProg plProg -∗
          □ (∀ γt' E', ⌜↑syncN ⊆ E'⌝ -∗
              LAllFnSpecs γt' s E' (fnOf γt' E') (argsOf γt' E') (Pre γt' E') (Post γt' E')) -∗
          Pre γt E i -∗
          ∀ (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
            ⌜paramBlocks.length = (argsOf γt E i).length ∧ localBlocks'.length = plFd.locals.length⌝ -∗
            (retBlock ↦sz plFd.retSz) -∗
            (⟨retBlock, 0⟩ ↦slice (List.replicate plFd.retSz .bot)) -∗
            PL.Iris.ownBlocks (paramBlocks.zip (argsOf γt E i) ++
              localBlocks'.zip (plFd.locals.map (fun p => List.replicate p.2 .bot))) -∗
            LWP γt (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock plFd.retSz
                (PL.Iris.toRuntimeStmt calleeEnv plFd.body)) s E (Post γt E i)))) :
    ⊢@{IProp GF} ownLLBCProg llbcProg -∗ ownPLProg plProg -∗
      □ (∀ γt E, ⌜↑syncN ⊆ E⌝ -∗ LAllFnSpecs γt s E (fnOf γt E) (argsOf γt E) (Pre γt E) (Post γt E)) := by
  iintro #Hllbc #Hpl
  iloeb as IH
  iintro !> %γt %E %hmask
  unfold LAllFnSpecs
  iintro %i Hpre
  rcases Hspecs γt E hmask i with ⟨fd, hfind, hlen, hnodup, hbody⟩ | ⟨plFd, hmem, hname, hlen, hnodup, hbody⟩
  · unfold LAllFnSpecs at hbody
    ihave #Hfn := ownLLBCProg_lookup hfind $$ Hllbc
    iapply (lwp_call_invoke hlen hnodup) $$ Hfn
    iintro !> %calleeEnv %paramBlocks %localBlocks' %retBlock %hframe Hret_sz Hret_sl Hbvs
    iapply hbody $$ Hllbc Hpl IH Hpre %calleeEnv %paramBlocks %localBlocks' %retBlock
      [//] Hret_sz Hret_sl Hbvs
  · unfold LAllFnSpecs at hbody
    ihave #Hfn := ownPLProg_lookup plProg hmem $$ Hpl
    have hfn_rw : (plFd.name ↦fn plFd) ⊢@{IProp GF} ((fnOf γt E i) ↦fn plFd) := by rw [hname]
    ihave #Hfn' := hfn_rw $$ Hfn
    iapply (lwp_pl_call_invoke hlen hnodup) $$ Hfn'
    iintro !> %calleeEnv %paramBlocks %localBlocks' %retBlock %hframe Hret_sz Hret_sl Hbvs
    iapply hbody $$ Hllbc Hpl IH Hpre %calleeEnv %paramBlocks %localBlocks' %retBlock
      [//] Hret_sz Hret_sl Hbvs

end PLProgSpecs

section PLProgAdequacy

open Iris Iris.BI Iris.ProgramLogic

/-- **Partial Adequacy for `PL.Prog`** with open `adtEnv` on `LLBCS`. -/
theorem llbc_pl_adequacy_prog_adt
    (adtEnv : ∀ [LLBCBaseGS .hasLC LLBCS], SemAdtEnv .hasLC LLBCS)
    (adtEnv_wf : ∀ [base : LLBCBaseGS .hasLC LLBCS],
      WellFormedSemAdtEnv (@adtEnv base))
    (plProg : PL.Prog) (e : PL.Iris.Expr) (φ : PL.Iris.RtVal → Prop)
    (huniq : (plProg.map PL.FunDecl.name).Nodup)
    (Hwp : ∀ [LLBCGS .hasLC LLBCS] (γt : ThreadId),
      ⊢@{IProp LLBCS} ownPLProg plProg -∗ LWP γt e .NotStuck ⊤ (fun v => iprop(⌜φ v⌝))) :
    adequate .NotStuck e
      { fns := PL.Iris.Prog.toFnEnv plProg, heap := (∅ : PL.Iris.RtMem) }
      (fun v _ => φ v) := by
  refine llbc_adequacy_adt adtEnv adtEnv_wf (PL.Iris.Prog.toFnEnv plProg) e φ ?_
  intro inst γt
  iintro Hfns
  iapply (Hwp γt)
  iapply (ownPLProg_of_toFnEnv plProg huniq) $$ Hfns

/-- **Partial Adequacy for `PL.Prog`** with `SemAdtEnv.empty` on `LLBCS`. -/
theorem llbc_pl_adequacy_prog
    (plProg : PL.Prog) (e : PL.Iris.Expr) (φ : PL.Iris.RtVal → Prop)
    (huniq : (plProg.map PL.FunDecl.name).Nodup)
    (Hwp : ∀ [LLBCGS .hasLC LLBCS] (γt : ThreadId),
      ⊢@{IProp LLBCS} ownPLProg plProg -∗ LWP γt e .NotStuck ⊤ (fun v => iprop(⌜φ v⌝))) :
    adequate .NotStuck e
      { fns := PL.Iris.Prog.toFnEnv plProg, heap := (∅ : PL.Iris.RtMem) }
      (fun v _ => φ v) :=
  llbc_pl_adequacy_prog_adt
    (fun [_] => SemAdtEnv.empty) (fun [_] => WellFormedSemAdtEnv.empty)
    plProg e φ huniq Hwp

end PLProgAdequacy

end LeanDev.LLBC.Iris
