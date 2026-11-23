/-
  Instantiation of Iris Program Logic (`StateInterp`, `IrisGS_gen`),
  Total Weakest Precondition (`TWP`) and Partial Weakest Precondition (`WP`)
  Proof Rules for all Runtime Constructs and Effect Outcomes, and Adequacy for `PL.Iris`.
-/
import LeanDev.PL.Iris.GhostState
import LeanDev.PL.Iris.Equivalence
import Iris.ProgramLogic.WeakestPre
import Iris.ProgramLogic.TotalWeakestPre
import Iris.ProgramLogic.Lifting
import Iris.ProgramLogic.TotalLifting
import Iris.ProgramLogic.TotalEctxLifting
import Iris.ProgramLogic.Adequacy
import Iris.ProgramLogic.TotalAdequacy

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode _root_.Iris.ProgramLogic
open _root_.Iris.ProgramLogic.Language.Notation
open _root_.Iris.ProgramLogic.EctxLanguage.Notation

namespace LeanDev.PL.Iris

/-! ## Section 1: `StateInterp` and `IrisGS_gen` Instantiation for `PL.Iris` -/

instance : Inhabited RtState :=
  ⟨{ fns := (∅ : FnEnv), heap := (∅ : Mem) }⟩

section IrisInstance

variable {hlc : HasLC} {GF : BundledGFunctors} [PLGS hlc GF]

/-- `StateInterp` instance for `PL.Iris`, interpreting `σ : RtState` via `PLStateInterp σ`. -/
instance instStateInterpPL : StateInterp RtState Unit GF where
  stateInterp σ _ _ _ := PLStateInterp σ

@[simp]
theorem stateInterp_eq (σ : RtState) (ns : Nat) (obs : List Unit) (nt : Nat) :
    stateInterp (GF := GF) σ ns obs nt = PLStateInterp σ := rfl

/-- `IrisGS_gen` instance for `PL.Iris`. -/
instance instIrisGS_PL : IrisGS_gen hlc Expr GF where
  invGS := PLGS.invGS
  numLatersPerStep _ := 0
  forkPost _ := iprop(True)
  stateInterp_mono _ _ _ _ := by
    let := @PLGS.invGS hlc GF _
    iintro $

/-- Each `EctxItem.fillItem Ki` is a `Language.Context` (derived from `EctxLanguage.instContextFill [Ki]`). -/
instance instContextFillItem (Ki : EctxItem) : Language.Context (EctxItem.fillItem Ki) :=
  inferInstanceAs (Language.Context (EctxItemLanguage.fill [Ki]))

end IrisInstance

/-! ## Section 2: Structural & Pure Reduction `TWP` and `WP` Rules -/

section PureRules

variable {hlc : HasLC} {GF : BundledGFunctors} [PLGS hlc GF]
variable {s : Stuckness} {E : CoPset} {Φ : RtVal → IProp GF}

/-- Total WP value rule for `Expr.val v`. -/
theorem twp_val {v : RtVal} :
    Φ v ⊢ WP (Expr.val v) @ s; E [{ Φ }] :=
  twp.value rfl

/-- Partial WP value rule for `Expr.val v`. -/
theorem wp_val {v : RtVal} :
    Φ v ⊢ WP (Expr.val v) @ s; E {{ Φ }} :=
  wp_value ⟨rfl⟩

/-- Total WP bind rule for a single evaluation context item `Ki : EctxItem`. -/
theorem twp_bind_fillItem (Ki : EctxItem) (e : Expr) :
    WP e @ s; E [{ v, WP (Ki.fillItem (.val v)) @ s; E [{ Φ }] }] ⊢
      WP (Ki.fillItem e) @ s; E [{ Φ }] :=
  twp.bind (EctxItem.fillItem Ki)

/-- Partial WP bind rule for a single evaluation context item `Ki : EctxItem`. -/
theorem wp_bind_fillItem (Ki : EctxItem) (e : Expr) :
    WP e @ s; E {{ v, WP (Ki.fillItem (.val v)) @ s; E {{ Φ }} }} ⊢
      WP (Ki.fillItem e) @ s; E {{ Φ }} :=
  wp_bind (EctxItem.fillItem Ki)

/-- Generic helper to derive a 1-step `TWP` rule from a `PureExec φ 1 e₁ e₂` instance. -/
theorem twp_pure_step {φ : Prop} {e₁ e₂ : Expr}
    [hExec : Language.PureExec (State := RtState) (Obs := Unit) φ 1 e₁ e₂]
    (hφ : φ) :
    WP e₂ @ s; E [{ Φ }] ⊢ WP e₁ @ s; E [{ Φ }] :=
  twp.pure_step hExec hφ

/-- Generic helper to derive a 1-step `WP` rule from a `PureExec φ 1 e₁ e₂` instance. -/
theorem wp_pure_step {φ : Prop} {e₁ e₂ : Expr}
    [Language.PureExec (State := RtState) (Obs := Unit) φ 1 e₁ e₂]
    (hφ : φ) :
    ▷ WP e₂ @ s; E {{ Φ }} ⊢ WP e₁ @ s; E {{ Φ }} := by
  iintro Hwp
  iapply wp_pure_step_later (n := 1) hφ
  iintro !> _
  iexact Hwp

/-- Place offset projection (`TWP`): `[.ptr addr] + off` steps to `[.ptr (addr.shift off)]`. -/
theorem twp_proj {addr : Addr} {off : Offset} :
    Φ (.val [.ptr (addr.shift off)]) ⊢
      WP (Expr.proj (.val (.val [.ptr addr])) off) @ s; E [{ Φ }] :=
  twp_val.trans (twp_pure_step trivial)

/-- Place offset projection (`WP`): `[.ptr addr] + off` steps to `[.ptr (addr.shift off)]`. -/
theorem wp_proj {addr : Addr} {off : Offset} :
    ▷ Φ (.val [.ptr (addr.shift off)]) ⊢
      WP (Expr.proj (.val (.val [.ptr addr])) off) @ s; E {{ Φ }} :=
  (later_mono wp_val).trans (wp_pure_step trivial)

/-- Splat constructor (`TWP`): `splat v₀ v₁` steps to `v₀ ++ v₁`. -/
theorem twp_splat {v₀ v₁ : PLVal} :
    Φ (.val (v₀ ++ v₁)) ⊢
      WP (Expr.splat (.val (.val v₀)) (.val (.val v₁))) @ s; E [{ Φ }] :=
  twp_val.trans (twp_pure_step trivial)

/-- Splat constructor (`WP`): `splat v₀ v₁` steps to `v₀ ++ v₁`. -/
theorem wp_splat {v₀ v₁ : PLVal} :
    ▷ Φ (.val (v₀ ++ v₁)) ⊢
      WP (Expr.splat (.val (.val v₀)) (.val (.val v₁))) @ s; E {{ Φ }} :=
  (later_mono wp_val).trans (wp_pure_step trivial)

/-- Unary operator (`TWP`): `uop n` steps to `evalUnOp uop n`. -/
theorem twp_unop {op : UnOp} {n : Int} :
    Φ (.val (evalUnOp op n)) ⊢
      WP (Expr.unop op (.val (.val (.int n)))) @ s; E [{ Φ }] :=
  twp_val.trans (twp_pure_step trivial)

/-- Unary operator (`WP`): `uop n` steps to `evalUnOp uop n`. -/
theorem wp_unop {op : UnOp} {n : Int} :
    ▷ Φ (.val (evalUnOp op n)) ⊢
      WP (Expr.unop op (.val (.val (.int n)))) @ s; E {{ Φ }} :=
  (later_mono wp_val).trans (wp_pure_step trivial)

/-- Binary operator (`TWP`): `n₀ bop n₁` steps to `evalBinOp bop n₀ n₁`. -/
theorem twp_binop {op : BinOp} {n₀ n₁ : Int} :
    Φ (.val (evalBinOp op n₀ n₁)) ⊢
      WP (Expr.binop op (.val (.val (.int n₀))) (.val (.val (.int n₁)))) @ s; E [{ Φ }] :=
  twp_val.trans (twp_pure_step trivial)

/-- Binary operator (`WP`): `n₀ bop n₁` steps to `evalBinOp bop n₀ n₁`. -/
theorem wp_binop {op : BinOp} {n₀ n₁ : Int} :
    ▷ Φ (.val (evalBinOp op n₀ n₁)) ⊢
      WP (Expr.binop op (.val (.val (.int n₀))) (.val (.val (.int n₁)))) @ s; E {{ Φ }} :=
  (later_mono wp_val).trans (wp_pure_step trivial)

/-- Pointer-integer addition (`TWP`): `[.ptr addr] + n` steps to `[.ptr (addr.shift n.toNat)]` when `0 ≤ n`. -/
theorem twp_ptr_add {addr : Addr} {n : Int} (hnonneg : 0 ≤ n) :
    Φ (.val [.ptr (addr.shift n.toNat)]) ⊢
      WP (Expr.binop .add (.val (.val [.ptr addr])) (.val (.val (.int n)))) @ s; E [{ Φ }] :=
  twp_val.trans (twp_pure_step hnonneg)

/-- Pointer-integer addition (`WP`): `[.ptr addr] + n` steps to `[.ptr (addr.shift n.toNat)]` when `0 ≤ n`. -/
theorem wp_ptr_add {addr : Addr} {n : Int} (hnonneg : 0 ≤ n) :
    ▷ Φ (.val [.ptr (addr.shift n.toNat)]) ⊢
      WP (Expr.binop .add (.val (.val [.ptr addr])) (.val (.val (.int n)))) @ s; E {{ Φ }} :=
  (later_mono wp_val).trans (wp_pure_step hnonneg)

/-- Sequential composition on a normal value `.val v` (`TWP`): steps to `e₁`. -/
theorem twp_seq_val {v : PLVal} {e₁ : Expr} :
    WP e₁ @ s; E [{ Φ }] ⊢
      WP (Expr.seq (.val (.val v)) e₁) @ s; E [{ Φ }] :=
  twp_pure_step trivial

/-- Sequential composition on a normal value `.val v` (`WP`): steps to `e₁`. -/
theorem wp_seq_val {v : PLVal} {e₁ : Expr} :
    ▷ WP e₁ @ s; E {{ Φ }} ⊢
      WP (Expr.seq (.val (.val v)) e₁) @ s; E {{ Φ }} :=
  wp_pure_step trivial

/-- Conditional branch true (`TWP`): `if n then e₀ else e₁` steps to `e₀` when `n ≠ 0`. -/
theorem twp_ite_true {n : Int} {e₀ e₁ : Expr} (hne : n ≠ 0) :
    WP e₀ @ s; E [{ Φ }] ⊢
      WP (Expr.ite (.val (.val (.int n))) e₀ e₁) @ s; E [{ Φ }] :=
  twp_pure_step hne

/-- Conditional branch true (`WP`): `if n then e₀ else e₁` steps to `e₀` when `n ≠ 0`. -/
theorem wp_ite_true {n : Int} {e₀ e₁ : Expr} (hne : n ≠ 0) :
    ▷ WP e₀ @ s; E {{ Φ }} ⊢
      WP (Expr.ite (.val (.val (.int n))) e₀ e₁) @ s; E {{ Φ }} :=
  wp_pure_step hne

/-- Conditional branch false (`TWP`): `if 0 then e₀ else e₁` steps to `e₁`. -/
theorem twp_ite_false {e₀ e₁ : Expr} :
    WP e₁ @ s; E [{ Φ }] ⊢
      WP (Expr.ite (.val (.val (.int 0))) e₀ e₁) @ s; E [{ Φ }] :=
  twp_pure_step trivial

/-- Conditional branch false (`WP`): `if 0 then e₀ else e₁` steps to `e₁`. -/
theorem wp_ite_false {e₀ e₁ : Expr} :
    ▷ WP e₁ @ s; E {{ Φ }} ⊢
      WP (Expr.ite (.val (.val (.int 0))) e₀ e₁) @ s; E {{ Φ }} :=
  wp_pure_step trivial

/-! ## Section 3: Effect Bubbling and Loop Catching `TWP` and `WP` Rules -/

/-- Upward effect bubbling (`TWP`): any effect `.eff eff` inside a bubbling context item `Ki`
    (`Ki.isBubbleCtx = true`) bubbles up to `.val (.eff eff)` in one step. -/
theorem twp_bubble_eff {Ki : EctxItem} {eff : Effect} (hKi : Ki.isBubbleCtx = true) :
    Φ (.eff eff) ⊢
      WP (Ki.fillItem (.val (.eff eff))) @ s; E [{ Φ }] :=
  twp_val.trans (twp_pure_step hKi)

/-- Upward effect bubbling (`WP`): any effect `.eff eff` inside a bubbling context item `Ki`
    (`Ki.isBubbleCtx = true`) bubbles up to `.val (.eff eff)` in one step. -/
theorem wp_bubble_eff {Ki : EctxItem} {eff : Effect} (hKi : Ki.isBubbleCtx = true) :
    ▷ Φ (.eff eff) ⊢
      WP (Ki.fillItem (.val (.eff eff))) @ s; E {{ Φ }} :=
  (later_mono wp_val).trans (wp_pure_step hKi)

/-- Compositional sequential rule (`TWP`) accounting for both normal values and upward effect bubbling. -/
theorem twp_seq {e₀ e₁ : Expr} :
    WP e₀ @ s; E [{ w,
      match w with
      | .val _ => WP e₁ @ s; E [{ Φ }]
      | .eff eff => Φ (.eff eff) }] ⊢
      WP (Expr.seq e₀ e₁) @ s; E [{ Φ }] := by
  change _ ⊢ WP ((EctxItem.seq e₁).fillItem e₀) @ s; E [{ Φ }]
  iintro He₀
  iapply (twp_bind_fillItem (.seq e₁) e₀)
  iapply twp.wand $$ He₀
  iintro %w Hw
  cases w with
  | val v =>
    dsimp only [EctxItem.fillItem]
    iapply twp_seq_val $$ Hw
  | eff eff =>
    iapply (twp_bubble_eff (Ki := .seq e₁) rfl) $$ Hw

/-- Compositional sequential rule (`WP`) accounting for both normal values and upward effect bubbling:
    if `e₀` produces `.val v`, execution continues with `e₁`;
    if `e₀` produces `.eff eff`, the effect bubbles past `e₁` directly to `Φ (.eff eff)`. -/
theorem wp_seq {e₀ e₁ : Expr} :
    WP e₀ @ s; E {{ w,
      match w with
      | .val _ => ▷ WP e₁ @ s; E {{ Φ }}
      | .eff eff => ▷ Φ (.eff eff) }} ⊢
      WP (Expr.seq e₀ e₁) @ s; E {{ Φ }} := by
  change _ ⊢ WP ((EctxItem.seq e₁).fillItem e₀) @ s; E {{ Φ }}
  iintro He₀
  iapply (wp_bind_fillItem (.seq e₁) e₀)
  iapply wp_wand $$ He₀
  iintro %w Hw
  cases w with
  | val v =>
    dsimp only [EctxItem.fillItem]
    iapply wp_seq_val $$ Hw
  | eff eff =>
    iapply (wp_bubble_eff (Ki := .seq e₁) rfl) $$ Hw

/-- Loop catches `break 0` and terminates with `.unit` (`TWP`). -/
theorem twp_loop_brk_zero {body : Expr} :
    Φ .unit ⊢
      WP (Expr.loop (.val (.eff (.brk 0))) body) @ s; E [{ Φ }] :=
  twp_val.trans (twp_pure_step trivial)

/-- Loop catches `break 0` and terminates with `.unit` (`WP`). -/
theorem wp_loop_brk_zero {body : Expr} :
    ▷ Φ .unit ⊢
      WP (Expr.loop (.val (.eff (.brk 0))) body) @ s; E {{ Φ }} :=
  (later_mono wp_val).trans (wp_pure_step trivial)

/-- Loop decrements `break (i + 1)` to `break i` (`TWP`). -/
theorem twp_loop_brk_succ {i : Nat} {body : Expr} :
    Φ (.eff (.brk i)) ⊢
      WP (Expr.loop (.val (.eff (.brk (i + 1)))) body) @ s; E [{ Φ }] :=
  twp_val.trans (twp_pure_step trivial)

/-- Loop decrements `break (i + 1)` to `break i` (`WP`). -/
theorem wp_loop_brk_succ {i : Nat} {body : Expr} :
    ▷ Φ (.eff (.brk i)) ⊢
      WP (Expr.loop (.val (.eff (.brk (i + 1)))) body) @ s; E {{ Φ }} :=
  (later_mono wp_val).trans (wp_pure_step trivial)

/-- Loop catches `continue 0` and restarts the loop body (`TWP`). -/
theorem twp_loop_cont_zero {body : Expr} :
    WP (Expr.loop body body) @ s; E [{ Φ }] ⊢
      WP (Expr.loop (.val (.eff (.cont 0))) body) @ s; E [{ Φ }] :=
  twp_pure_step trivial

/-- Loop catches `continue 0` and restarts the loop body (`WP`). -/
theorem wp_loop_cont_zero {body : Expr} :
    ▷ WP (Expr.loop body body) @ s; E {{ Φ }} ⊢
      WP (Expr.loop (.val (.eff (.cont 0))) body) @ s; E {{ Φ }} :=
  wp_pure_step trivial

/-- Loop decrements `continue (i + 1)` to `continue i` (`TWP`). -/
theorem twp_loop_cont_succ {i : Nat} {body : Expr} :
    Φ (.eff (.cont i)) ⊢
      WP (Expr.loop (.val (.eff (.cont (i + 1)))) body) @ s; E [{ Φ }] :=
  twp_val.trans (twp_pure_step trivial)

/-- Loop decrements `continue (i + 1)` to `continue i` (`WP`). -/
theorem wp_loop_cont_succ {i : Nat} {body : Expr} :
    ▷ Φ (.eff (.cont i)) ⊢
      WP (Expr.loop (.val (.eff (.cont (i + 1)))) body) @ s; E {{ Φ }} :=
  (later_mono wp_val).trans (wp_pure_step trivial)

/-- Loop bubbles `panic` (`TWP`). -/
theorem twp_loop_panic {body : Expr} :
    Φ (.eff .panic) ⊢
      WP (Expr.loop (.val (.eff .panic)) body) @ s; E [{ Φ }] :=
  twp_val.trans (twp_pure_step trivial)

/-- Loop bubbles `panic` (`WP`). -/
theorem wp_loop_panic {body : Expr} :
    ▷ Φ (.eff .panic) ⊢
      WP (Expr.loop (.val (.eff .panic)) body) @ s; E {{ Φ }} :=
  (later_mono wp_val).trans (wp_pure_step trivial)

/-- Loop bubbles `return` (`TWP`). -/
theorem twp_loop_ret {body : Expr} :
    Φ (.eff .ret) ⊢
      WP (Expr.loop (.val (.eff .ret)) body) @ s; E [{ Φ }] :=
  twp_val.trans (twp_pure_step trivial)

/-- Loop bubbles `return` (`WP`). -/
theorem wp_loop_ret {body : Expr} :
    ▷ Φ (.eff .ret) ⊢
      WP (Expr.loop (.val (.eff .ret)) body) @ s; E {{ Φ }} :=
  (later_mono wp_val).trans (wp_pure_step trivial)

/-- `callWrap` bubbles `panic` (`TWP`). -/
theorem twp_callWrap_panic {localBlocks : List BlockId} {retBlock : BlockId} {retSz : Nat} :
    Φ (.eff .panic) ⊢
      WP (Expr.callWrap localBlocks retBlock retSz (.val (.eff .panic))) @ s; E [{ Φ }] :=
  twp_val.trans (twp_pure_step trivial)

/-- `callWrap` bubbles `panic` (`WP`). -/
theorem wp_callWrap_panic {localBlocks : List BlockId} {retBlock : BlockId} {retSz : Nat} :
    ▷ Φ (.eff .panic) ⊢
      WP (Expr.callWrap localBlocks retBlock retSz (.val (.eff .panic))) @ s; E {{ Φ }} :=
  (later_mono wp_val).trans (wp_pure_step trivial)

end PureRules

/-! ## Section 4: Heap Operations (`load`, `store`, `output`) via `TWP` and `twp.wp_step` -/

section HeapRules

variable {hlc : HasLC} {GF : BundledGFunctors} [PLGS hlc GF]
variable {s : Stuckness} {E : CoPset} {Φ : RtVal → IProp GF}

/-- Memory slice load for `vs ≠ []` (`TWP`):
    `load [.ptr addr] sz` reads `addr ↦slice{dq} vs` (with `vs.length = sz`) and returns `.val vs`. -/
theorem twp_load {addr : Addr} {sz : Nat} {dq : DFrac} {vs : PLVal}
    (hlen : vs.length = sz) (hne : vs ≠ []) :
    (addr ↦slice{dq} vs) -∗
    ((addr ↦slice{dq} vs) -∗ Φ (.val vs)) -∗
    WP (Expr.load (.val (.val [.ptr addr])) sz) @ s; E [{ Φ }] := by
  subst hlen
  iintro Hsl HΦ
  iapply twp.lift_atomic_base_step_no_fork rfl
  iintro %σ₁ %ns %obs %nt Hσ
  icases plStateInterp_slice_lookup hne $$ Hσ Hsl with %hread
  imodintro
  isplit
  · ipureintro
    exact ⟨.val (.val vs), σ₁, [], .loadS hread⟩
  iintro %κ %e₂ %σ₂ %efs %hstep !>
  obtain ⟨rfl, rfl, rfl, rfl⟩ := (HeadStep.loadS hread).deterministic hstep
  isplit; · itrivial
  isplit; · itrivial
  iframe Hσ
  iexists (.val vs)
  isplit; · ipureintro; rfl
  iapply HΦ $$ Hsl

/-- Memory slice load for `vs ≠ []` (`WP`, derived from `twp_load` via `twp.wp_step`). -/
theorem wp_load {addr : Addr} {sz : Nat} {dq : DFrac} {vs : PLVal}
    (hlen : vs.length = sz) (hne : vs ≠ []) :
    (addr ↦slice{dq} vs) -∗
    ▷ ((addr ↦slice{dq} vs) -∗ Φ (.val vs)) -∗
    WP (Expr.load (.val (.val [.ptr addr])) sz) @ s; E {{ Φ }} := by
  iintro Hsl HΦ
  iapply (twp.wp_step iprop((addr ↦slice{dq} vs) -∗ Φ (.val vs)) rfl) $$ HΦ
  iapply (twp_load hlen hne) $$ Hsl
  iintro Hsl HΦ !>
  iapply HΦ $$ Hsl

/-- Single-cell load (`TWP`, `sz = 1`). -/
theorem twp_load_cell {addr : Addr} {dq : DFrac} {c : Cell} :
    (addr ↦cell{dq} c) -∗
    ((addr ↦cell{dq} c) -∗ Φ (.val [c])) -∗
    WP (Expr.load (.val (.val [.ptr addr])) 1) @ s; E [{ Φ }] := by
  rw [← (pointsToSlice_singleton addr dq c).to_eq]
  exact twp_load rfl (by nofun)

/-- Single-cell load (`WP`, `sz = 1`). -/
theorem wp_load_cell {addr : Addr} {dq : DFrac} {c : Cell} :
    (addr ↦cell{dq} c) -∗
    ▷ ((addr ↦cell{dq} c) -∗ Φ (.val [c])) -∗
    WP (Expr.load (.val (.val [.ptr addr])) 1) @ s; E {{ Φ }} := by
  rw [← (pointsToSlice_singleton addr dq c).to_eq]
  exact wp_load rfl (by nofun)

/-- Memory slice load for any `sz` (including `sz = 0`) using a block-size token (`TWP`). -/
theorem twp_load_with_size {addr : Addr} {sz bsz : Nat} {dq_sz dq : DFrac} {vs : PLVal}
    (hlen : vs.length = sz)
    (hbound : addr.offset + sz ≤ bsz) :
    (addr.blockId ↦sz{dq_sz} bsz) -∗
    (addr ↦slice{dq} vs) -∗
    ((addr.blockId ↦sz{dq_sz} bsz) -∗ (addr ↦slice{dq} vs) -∗ Φ (.val vs)) -∗
    WP (Expr.load (.val (.val [.ptr addr])) sz) @ s; E [{ Φ }] := by
  subst hlen
  iintro Hsz Hsl HΦ
  iapply twp.lift_atomic_base_step_no_fork rfl
  iintro %σ₁ %ns %obs %nt Hσ
  icases plStateInterp_slice_lookup_with_size hbound $$ Hσ Hsz Hsl with %hread
  imodintro
  isplit
  · ipureintro
    exact ⟨.val (.val vs), σ₁, [], .loadS hread⟩
  iintro %κ %e₂ %σ₂ %efs %hstep !>
  obtain ⟨rfl, rfl, rfl, rfl⟩ := (HeadStep.loadS hread).deterministic hstep
  isplit; · itrivial
  isplit; · itrivial
  iframe Hσ
  iexists (.val vs)
  isplit; · ipureintro; rfl
  iapply HΦ $$ Hsz Hsl

/-- Memory slice load for any `sz` (including `sz = 0`) using a block-size token (`WP`). -/
theorem wp_load_with_size {addr : Addr} {sz bsz : Nat} {dq_sz dq : DFrac} {vs : PLVal}
    (hlen : vs.length = sz)
    (hbound : addr.offset + sz ≤ bsz) :
    (addr.blockId ↦sz{dq_sz} bsz) -∗
    (addr ↦slice{dq} vs) -∗
    ▷ ((addr.blockId ↦sz{dq_sz} bsz) -∗ (addr ↦slice{dq} vs) -∗ Φ (.val vs)) -∗
    WP (Expr.load (.val (.val [.ptr addr])) sz) @ s; E {{ Φ }} := by
  iintro Hsz Hsl HΦ
  iapply (twp.wp_step iprop((addr.blockId ↦sz{dq_sz} bsz) -∗ (addr ↦slice{dq} vs) -∗ Φ (.val vs)) rfl) $$ HΦ
  iapply (twp_load_with_size hlen hbound) $$ Hsz Hsl
  iintro Hsz Hsl HΦ !>
  iapply HΦ $$ Hsz Hsl

/-- Memory slice store (`TWP`):
    given `addr ↦slice old_vs` with `old_vs ≠ []` and `v.length = old_vs.length`,
    `.store (.val (.val [.ptr addr])) (.val (.val v))` updates the slice to `addr ↦slice v`
    and returns `.unit`. -/
theorem twp_store {addr : Addr} {old_vs v : PLVal}
    (hne : old_vs ≠ []) (hlen : v.length = old_vs.length) :
    (addr ↦slice old_vs) -∗
    ((addr ↦slice v) -∗ Φ .unit) -∗
    WP (Expr.store (.val (.val [.ptr addr])) (.val (.val v))) @ s; E [{ Φ }] := by
  iintro Hsl HΦ
  iapply twp.lift_atomic_base_step_no_fork rfl
  iintro %σ₁ %ns %obs %nt Hσ
  imod plStateInterp_slice_update hne hlen $$ Hσ Hsl with ⟨%σ₂, %hwrite, Hσ₂, Hsl'⟩
  imodintro
  isplit
  · ipureintro
    exact ⟨.val .unit, σ₂, [], .storeS hwrite⟩
  iintro %κ %e₂ %σ₂' %efs %hstep !>
  obtain ⟨rfl, rfl, rfl, rfl⟩ := (HeadStep.storeS hwrite).deterministic hstep
  isplit; · itrivial
  isplit; · itrivial
  iframe Hσ₂
  iexists .unit
  isplit; · ipureintro; rfl
  iapply HΦ $$ Hsl'

/-- Memory slice store (`WP`, derived from `twp_store` via `twp.wp_step`). -/
theorem wp_store {addr : Addr} {old_vs v : PLVal}
    (hne : old_vs ≠ []) (hlen : v.length = old_vs.length) :
    (addr ↦slice old_vs) -∗
    ▷ ((addr ↦slice v) -∗ Φ .unit) -∗
    WP (Expr.store (.val (.val [.ptr addr])) (.val (.val v))) @ s; E {{ Φ }} := by
  iintro Hsl HΦ
  iapply (twp.wp_step iprop((addr ↦slice v) -∗ Φ .unit) rfl) $$ HΦ
  iapply (twp_store hne hlen) $$ Hsl
  iintro Hsl' HΦ !>
  iapply HΦ $$ Hsl'

/-- Single-cell store (`TWP`). -/
theorem twp_store_cell {addr : Addr} {old_c c : Cell} :
    (addr ↦cell old_c) -∗
    ((addr ↦cell c) -∗ Φ .unit) -∗
    WP (Expr.store (.val (.val [.ptr addr])) (.val (.val [c]))) @ s; E [{ Φ }] := by
  rw [← (pointsToSlice_singleton addr (.own 1) old_c).to_eq,
      ← (pointsToSlice_singleton addr (.own 1) c).to_eq]
  exact twp_store (by nofun) rfl

/-- Single-cell store (`WP`, derived from `twp_store_cell` via `twp.wp_step`). -/
theorem wp_store_cell {addr : Addr} {old_c c : Cell} :
    (addr ↦cell old_c) -∗
    ▷ ((addr ↦cell c) -∗ Φ .unit) -∗
    WP (Expr.store (.val (.val [.ptr addr])) (.val (.val [c]))) @ s; E {{ Φ }} := by
  rw [← (pointsToSlice_singleton addr (.own 1) old_c).to_eq,
      ← (pointsToSlice_singleton addr (.own 1) c).to_eq]
  exact wp_store (by nofun) rfl

/-- Heap block allocation (`TWP`):
    allocates a fresh `sz`-cell `.bot`-initialized block `bi` and returns `.val [.ptr ⟨bi, 0⟩]`. -/
theorem twp_alloc {sz : Nat} :
    (∀ (bi : BlockId),
        (bi ↦sz sz) -∗ (⟨bi, 0⟩ ↦slice List.replicate sz .bot) -∗ Φ (.val [.ptr ⟨bi, 0⟩])) -∗
    WP (Expr.alloc sz) @ s; E [{ Φ }] := by
  iintro HΦ
  iapply twp.lift_atomic_base_step_no_fork rfl
  iintro %σ₁ %ns %obs %nt Hσ
  rcases halloc : Mem.allocBlock σ₁.heap (List.replicate sz .bot) with ⟨bi, heap'⟩
  have hstep_alloc := plStateInterp_allocBlock (hlc := hlc) (GF := GF) halloc
  rw [List.length_replicate] at hstep_alloc
  imod hstep_alloc $$ Hσ with ⟨Hσ', Hbi_sz, Hbi_sl⟩
  imodintro
  isplit
  · ipureintro
    exact ⟨.val (.val [.ptr ⟨bi, 0⟩]), { σ₁ with heap := heap' }, [], .allocS halloc⟩
  iintro %κ %e₂ %σ₂ %efs %hstep !>
  obtain ⟨rfl, rfl, rfl, rfl⟩ := (HeadStep.allocS halloc).deterministic hstep
  isplit; · itrivial
  isplit; · itrivial
  iframe Hσ'
  iexists (.val [.ptr ⟨bi, 0⟩])
  isplit; · ipureintro; rfl
  iapply HΦ $$ %bi Hbi_sz Hbi_sl

/-- Heap block allocation (`WP`, derived from `twp_alloc` via `twp.wp_step`). -/
theorem wp_alloc {sz : Nat} :
    ▷ (∀ (bi : BlockId),
        (bi ↦sz sz) -∗ (⟨bi, 0⟩ ↦slice List.replicate sz .bot) -∗ Φ (.val [.ptr ⟨bi, 0⟩])) -∗
    WP (Expr.alloc sz) @ s; E {{ Φ }} := by
  iintro HΦ
  iapply (twp.wp_step iprop(∀ (bi : BlockId),
      (bi ↦sz sz) -∗ (⟨bi, 0⟩ ↦slice List.replicate sz .bot) -∗ Φ (.val [.ptr ⟨bi, 0⟩])) rfl) $$ HΦ
  iapply twp_alloc
  iintro %bi Hbi_sz Hbi_sl HΦ !>
  iapply HΦ $$ %bi Hbi_sz Hbi_sl

/-- Dynamic heap block allocation (`TWP`):
    given `0 ≤ n`, allocates a fresh `n.toNat`-cell `.bot`-initialized block `bi` and returns `.val [.ptr ⟨bi, 0⟩]`. -/
theorem twp_allocDyn {n : Int} (hnonneg : 0 ≤ n) :
    (∀ (bi : BlockId),
        (bi ↦sz n.toNat) -∗ (⟨bi, 0⟩ ↦slice List.replicate n.toNat .bot) -∗ Φ (.val [.ptr ⟨bi, 0⟩])) -∗
    WP (Expr.allocDyn (.val (.val (.int n)))) @ s; E [{ Φ }] := by
  iintro HΦ
  iapply twp.lift_atomic_base_step_no_fork rfl
  iintro %σ₁ %ns %obs %nt Hσ
  rcases halloc : Mem.allocBlock σ₁.heap (List.replicate n.toNat .bot) with ⟨bi, heap'⟩
  have hstep_alloc := plStateInterp_allocBlock (hlc := hlc) (GF := GF) halloc
  rw [List.length_replicate] at hstep_alloc
  imod hstep_alloc $$ Hσ with ⟨Hσ', Hbi_sz, Hbi_sl⟩
  imodintro
  isplit
  · ipureintro
    exact ⟨.val (.val [.ptr ⟨bi, 0⟩]), { σ₁ with heap := heap' }, [], .allocDynS hnonneg halloc⟩
  iintro %κ %e₂ %σ₂ %efs %hstep !>
  obtain ⟨rfl, rfl, rfl, rfl⟩ := (HeadStep.allocDynS hnonneg halloc).deterministic hstep
  isplit; · itrivial
  isplit; · itrivial
  iframe Hσ'
  iexists (.val [.ptr ⟨bi, 0⟩])
  isplit; · ipureintro; rfl
  iapply HΦ $$ %bi Hbi_sz Hbi_sl

/-- Dynamic heap block allocation (`WP`, derived from `twp_allocDyn` via `twp.wp_step`). -/
theorem wp_allocDyn {n : Int} (hnonneg : 0 ≤ n) :
    ▷ (∀ (bi : BlockId),
        (bi ↦sz n.toNat) -∗ (⟨bi, 0⟩ ↦slice List.replicate n.toNat .bot) -∗ Φ (.val [.ptr ⟨bi, 0⟩])) -∗
    WP (Expr.allocDyn (.val (.val (.int n)))) @ s; E {{ Φ }} := by
  iintro HΦ
  iapply (twp.wp_step iprop(∀ (bi : BlockId),
      (bi ↦sz n.toNat) -∗ (⟨bi, 0⟩ ↦slice List.replicate n.toNat .bot) -∗ Φ (.val [.ptr ⟨bi, 0⟩])) rfl) $$ HΦ
  iapply (twp_allocDyn hnonneg)
  iintro %bi Hbi_sz Hbi_sl HΦ !>
  iapply HΦ $$ %bi Hbi_sz Hbi_sl

/-- Heap block deallocation (`TWP`):
    given full ownership of `bi ↦sz sz` and `⟨bi, 0⟩ ↦slice vs` (with `vs.length = sz`),
    `Expr.free (.val (.val [.ptr ⟨bi, 0⟩]))` deallocates block `bi` and returns `.unit`. -/
theorem twp_free {bi : BlockId} {sz : Nat} {vs : PLVal}
    (hlen : vs.length = sz) :
    (bi ↦sz sz) -∗
    (⟨bi, 0⟩ ↦slice vs) -∗
    Φ .unit -∗
    WP (Expr.free (.val (.val [.ptr ⟨bi, 0⟩]))) @ s; E [{ Φ }] := by
  iintro Hsz Hsl HΦ
  iapply twp.lift_atomic_base_step_no_fork rfl
  iintro %σ₁ %ns %obs %nt Hσ
  imod plStateInterp_deallocBlock hlen $$ Hσ Hsz Hsl with ⟨⟨%hget, %hdealloc⟩, Hσ'⟩
  imodintro
  isplit
  · ipureintro
    exact ⟨.val .unit, { σ₁ with heap := Mem.erase σ₁.heap bi }, [], .freeS hdealloc⟩
  iintro %κ %e₂ %σ₂ %efs %hstep !>
  obtain ⟨rfl, rfl, rfl, rfl⟩ := (HeadStep.freeS hdealloc).deterministic hstep
  isplit; · itrivial
  isplit; · itrivial
  iframe Hσ'
  iexists .unit
  isplit; · ipureintro; rfl
  iexact HΦ

/-- Heap block deallocation (`WP`, derived from `twp_free` via `twp.wp_step`). -/
theorem wp_free {bi : BlockId} {sz : Nat} {vs : PLVal}
    (hlen : vs.length = sz) :
    (bi ↦sz sz) -∗
    (⟨bi, 0⟩ ↦slice vs) -∗
    ▷ Φ .unit -∗
    WP (Expr.free (.val (.val [.ptr ⟨bi, 0⟩]))) @ s; E {{ Φ }} := by
  iintro Hsz Hsl HΦ
  iapply (twp.wp_step iprop(Φ .unit) rfl) $$ HΦ
  iapply (twp_free hlen) $$ Hsz Hsl
  iintro HΦ !>
  iexact HΦ

/-- Output statement (`TWP`):
    given a block-size token `addr.blockId ↦sz{dq} bsz` with `addr.offset ≤ bsz`,
    `.output (.val (.val [.ptr addr]))` steps to `.unit`. -/
theorem twp_output {addr : Addr} {dq : DFrac} {bsz : Nat}
    (hbound : addr.offset ≤ bsz) :
    (addr.blockId ↦sz{dq} bsz) -∗
    ((addr.blockId ↦sz{dq} bsz) -∗ Φ .unit) -∗
    WP (Expr.output (.val (.val [.ptr addr]))) @ s; E [{ Φ }] := by
  iintro Hsz HΦ
  iapply twp.lift_atomic_base_step_no_fork rfl
  iintro %σ₁ %ns %obs %nt Hσ
  icases (plStateInterp_slice_lookup_with_size (vs := []) (dq := .own 1) (by simpa using hbound))
    $$ Hσ Hsz [] with %hread
  · simp [pointsToSlice]; itrivial
  imodintro
  isplit
  · ipureintro
    exact ⟨.val .unit, σ₁, [], .outputS hread⟩
  iintro %κ %e₂ %σ₂ %efs %hstep !>
  obtain ⟨rfl, rfl, rfl, rfl⟩ := (HeadStep.outputS hread).deterministic hstep
  isplit; · itrivial
  isplit; · itrivial
  iframe Hσ
  iexists .unit
  isplit; · ipureintro; rfl
  iapply HΦ $$ Hsz

/-- Output statement (`WP`, derived from `twp_output` via `twp.wp_step`). -/
theorem wp_output {addr : Addr} {dq : DFrac} {bsz : Nat}
    (hbound : addr.offset ≤ bsz) :
    (addr.blockId ↦sz{dq} bsz) -∗
    ▷ ((addr.blockId ↦sz{dq} bsz) -∗ Φ .unit) -∗
    WP (Expr.output (.val (.val [.ptr addr]))) @ s; E {{ Φ }} := by
  iintro Hsz HΦ
  iapply (twp.wp_step iprop((addr.blockId ↦sz{dq} bsz) -∗ Φ .unit) rfl) $$ HΦ
  iapply (twp_output hbound) $$ Hsz
  iintro Hsz HΦ !>
  iapply HΦ $$ Hsz

end HeapRules

/-! ## Section 5: Function Call and `callWrap` `TWP` and `WP` Rules -/

section CallRules

variable {hlc : HasLC} {GF : BundledGFunctors} [PLGS hlc GF]
variable {s : Stuckness} {E : CoPset} {Φ : RtVal → IProp GF}

/-- `callWrap` return rule (`TWP`):
    when the wrapped body evaluates to `.eff .ret`, given `ownBlocks bvs`
    (with `bvs.map Prod.fst = localBlocks`) and full ownership of the return block
    `retBlock ↦sz retSz` and `⟨retBlock, 0⟩ ↦slice v_ret` (with `v_ret.length = retSz`),
    `callWrap` deallocates all frame blocks and returns `.val v_ret`. -/
theorem twp_callWrap_ret (bvs : List (BlockId × PLVal))
    {localBlocks : List BlockId} {retBlock : BlockId} {retSz : Nat} {v_ret : PLVal}
    (hlocals : bvs.map Prod.fst = localBlocks)
    (hlen : v_ret.length = retSz) :
    ownBlocks bvs -∗
    (retBlock ↦sz retSz) -∗
    (⟨retBlock, 0⟩ ↦slice v_ret) -∗
    Φ (.val v_ret) -∗
    WP (Expr.callWrap localBlocks retBlock retSz (.val (.eff .ret))) @ s; E [{ Φ }] := by
  subst hlocals
  iintro Hbvs Hret_sz Hret_sl HΦ
  iapply twp.lift_atomic_base_step_no_fork rfl
  iintro %σ₁ %ns %obs %nt Hσ
  imod plStateInterp_popCallFrame bvs hlen $$ Hσ Hbvs Hret_sz Hret_sl with ⟨%heap', %hpop, Hσ'⟩
  imodintro
  isplit
  · ipureintro
    exact ⟨.val (.val v_ret), { σ₁ with heap := heap' }, [], .callWrapRetS hpop⟩
  iintro %κ %e₂ %σ₂ %efs %hstep !>
  obtain ⟨rfl, rfl, rfl, rfl⟩ := (HeadStep.callWrapRetS hpop).deterministic hstep
  isplit; · itrivial
  isplit; · itrivial
  iframe Hσ'
  iexists (.val v_ret)
  isplit; · ipureintro; rfl
  iexact HΦ

/-- `callWrap` return rule (`WP`, derived from `twp_callWrap_ret` via `twp.wp_step`). -/
theorem wp_callWrap_ret (bvs : List (BlockId × PLVal))
    {localBlocks : List BlockId} {retBlock : BlockId} {retSz : Nat} {v_ret : PLVal}
    (hlocals : bvs.map Prod.fst = localBlocks)
    (hlen : v_ret.length = retSz) :
    ownBlocks bvs -∗
    (retBlock ↦sz retSz) -∗
    (⟨retBlock, 0⟩ ↦slice v_ret) -∗
    ▷ Φ (.val v_ret) -∗
    WP (Expr.callWrap localBlocks retBlock retSz (.val (.eff .ret))) @ s; E {{ Φ }} := by
  iintro Hbvs Hret_sz Hret_sl HΦ
  iapply (twp.wp_step iprop(Φ (.val v_ret)) rfl) $$ HΦ
  iapply (twp_callWrap_ret bvs hlocals hlen) $$ Hbvs Hret_sz Hret_sl
  iintro HΦ !>
  iexact HΦ

/-- Function call `TWP` rule (using `twp.lift_base_step` from `Iris.ProgramLogic.TotalEctxLifting`):
    given persistent `fnName ↦fn fd` where `fd.params.length = argVals.length` and
    `(fd.params ++ fd.retVar :: fd.locals.map Prod.fst).Nodup`,
    `.call fnName (EctxItem.valExprs argVals)` allocates the call frame and steps to
    `.callWrap localBlocks retBlock fd.retSz (toRuntimeStmt calleeEnv fd.body)`. -/
theorem twp_call {fnName : FunName} {fd : FunDecl} {argVals : List PLVal}
    (hlen : fd.params.length = argVals.length)
    (hnodup : (fd.params ++ fd.retVar :: fd.locals.map Prod.fst).Nodup) :
    (fnName ↦fn fd) -∗
    (∀ (calleeEnv : VarEnv) (paramBlocks localBlocks' : List BlockId) (retBlock : BlockId),
        ⌜paramBlocks.length = argVals.length ∧ localBlocks'.length = fd.locals.length⌝ -∗
        (retBlock ↦sz fd.retSz) -∗
        (⟨retBlock, 0⟩ ↦slice (List.replicate fd.retSz .bot)) -∗
        ownBlocks (paramBlocks.zip argVals ++
          localBlocks'.zip (fd.locals.map (fun p => List.replicate p.2 .bot))) -∗
        WP (Expr.callWrap (paramBlocks ++ localBlocks') retBlock fd.retSz
            (toRuntimeStmt calleeEnv fd.body)) @ s; E [{ Φ }]) -∗
    WP (Expr.call fnName (EctxItem.valExprs argVals)) @ s; E [{ Φ }] := by
  iintro Hfn Hcont
  iapply twp.lift_base_step rfl
  iintro %σ₁ %ns %obs %nt Hσ
  icases plStateInterp_fn_lookup $$ Hσ Hfn with %hfd
  obtain ⟨calleeEnv, heap', localBlocks, retBlock, hinit⟩ :=
    initCallFrame_isSome_of_nodup σ₁.heap fd argVals hlen hnodup
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplit
  · ipureintro
    exact ⟨.callWrap localBlocks retBlock fd.retSz (toRuntimeStmt calleeEnv fd.body),
      { σ₁ with heap := heap' }, [], .callS rfl hfd hinit⟩
  iintro %κ %e₂ %σ₂ %efs %hstep
  obtain ⟨rfl, rfl, rfl, rfl⟩ := (HeadStep.callS rfl hfd hinit).deterministic hstep
  imod Hclose with -
  imod plStateInterp_initCallFrame hinit $$ Hσ
    with ⟨%paramBlocks, %localBlocks', %hinfo, Hσ', Hret_sz, Hret_sl, Hbvs⟩
  rcases hinfo with ⟨rfl, hlen_p, hlen_l⟩
  imodintro
  isplit; · itrivial
  simp only [List.length_nil, Nat.add_zero, Algebra.BigOpL.bigOpL_nil]
  iframe Hσ'
  iapply sep_emp.mpr
  iapply Hcont $$ %calleeEnv %paramBlocks %localBlocks' %retBlock [//] Hret_sz Hret_sl Hbvs

/-- Function call `WP` rule:
    given persistent `fnName ↦fn fd` where `fd.params.length = argVals.length` and
    `(fd.params ++ fd.retVar :: fd.locals.map Prod.fst).Nodup`,
    `.call fnName (EctxItem.valExprs argVals)` allocates the call frame and steps to
    `.callWrap localBlocks retBlock fd.retSz (toRuntimeStmt calleeEnv fd.body)`,
    providing the return block tokens and `ownBlocks` for all parameter and local blocks. -/
theorem wp_call {fnName : FunName} {fd : FunDecl} {argVals : List PLVal}
    (hlen : fd.params.length = argVals.length)
    (hnodup : (fd.params ++ fd.retVar :: fd.locals.map Prod.fst).Nodup) :
    (fnName ↦fn fd) -∗
    ▷ (∀ (calleeEnv : VarEnv) (paramBlocks localBlocks' : List BlockId) (retBlock : BlockId),
        ⌜paramBlocks.length = argVals.length ∧ localBlocks'.length = fd.locals.length⌝ -∗
        (retBlock ↦sz fd.retSz) -∗
        (⟨retBlock, 0⟩ ↦slice (List.replicate fd.retSz .bot)) -∗
        ownBlocks (paramBlocks.zip argVals ++
          localBlocks'.zip (fd.locals.map (fun p => List.replicate p.2 .bot))) -∗
        WP (Expr.callWrap (paramBlocks ++ localBlocks') retBlock fd.retSz
            (toRuntimeStmt calleeEnv fd.body)) @ s; E {{ Φ }}) -∗
    WP (Expr.call fnName (EctxItem.valExprs argVals)) @ s; E {{ Φ }} := by
  iintro Hfn Hcont
  iapply wp_lift_step rfl
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  icases plStateInterp_fn_lookup $$ Hσ Hfn with %hfd
  obtain ⟨calleeEnv, heap', localBlocks, retBlock, hinit⟩ :=
    initCallFrame_isSome_of_nodup σ₁.heap fd argVals hlen hnodup
  have Hred : BaseStep.Reducible (Expr.call fnName (EctxItem.valExprs argVals), σ₁) :=
    ⟨[], .callWrap localBlocks retBlock fd.retSz (toRuntimeStmt calleeEnv fd.body),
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
  obtain ⟨rfl, rfl, rfl, rfl⟩ := (HeadStep.callS rfl hfd hinit).deterministic hstep
  imod Hclose with -
  imod plStateInterp_initCallFrame hinit $$ Hσ
    with ⟨%paramBlocks, %localBlocks', %hinfo, Hσ', Hret_sz, Hret_sl, Hbvs⟩
  rcases hinfo with ⟨rfl, hlen_p, hlen_l⟩
  imodintro
  simp only [List.length_nil, Nat.add_zero, Algebra.BigOpL.bigOpL_nil]
  iframe Hσ'
  iapply sep_emp.mpr
  iapply Hcont $$ %calleeEnv %paramBlocks %localBlocks' %retBlock [//] Hret_sz Hret_sl Hbvs

end CallRules

/-! ## Section 6: Adequacy & Connection to Big-Step `PL.StepEvalStmt` -/

section Adequacy

end Adequacy

end LeanDev.PL.Iris
