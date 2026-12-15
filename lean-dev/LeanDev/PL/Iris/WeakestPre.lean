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
  ⟨{ fns := (∅ : FnEnv), heap := (∅ : RtMem) }⟩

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

/-- `onUnwind` on a normal value `.val v` (`TWP`): discards `e_unwind` and returns `.val v`. -/
theorem twp_onUnwind_val {v : PLVal} {e_unwind : Expr} :
    Φ (.val v) ⊢
      WP (Expr.onUnwind (.val (.val v)) e_unwind) @ s; E [{ Φ }] :=
  twp_val.trans (twp_pure_step trivial)

/-- `onUnwind` on a normal value `.val v` (`WP`): discards `e_unwind` and returns `.val v`. -/
theorem wp_onUnwind_val {v : PLVal} {e_unwind : Expr} :
    ▷ Φ (.val v) ⊢
      WP (Expr.onUnwind (.val (.val v)) e_unwind) @ s; E {{ Φ }} :=
  (later_mono wp_val).trans (wp_pure_step trivial)

/-- `onUnwind` on unwinding `.eff .panic` (`TWP`): steps to `e_unwind`. -/
theorem twp_onUnwind_panic {e_unwind : Expr} :
    WP e_unwind @ s; E [{ Φ }] ⊢
      WP (Expr.onUnwind (.val (.eff .panic)) e_unwind) @ s; E [{ Φ }] :=
  twp_pure_step trivial

/-- `onUnwind` on unwinding `.eff .panic` (`WP`): steps to `e_unwind`. -/
theorem wp_onUnwind_panic {e_unwind : Expr} :
    ▷ WP e_unwind @ s; E {{ Φ }} ⊢
      WP (Expr.onUnwind (.val (.eff .panic)) e_unwind) @ s; E {{ Φ }} :=
  wp_pure_step trivial

/-- `onUnwind` on any non-panic effect `eff ≠ .panic` (`TWP`): bubbles `.eff eff`. -/
theorem twp_onUnwind_bubble {eff : Effect} {e_unwind : Expr} (hne : eff ≠ .panic) :
    Φ (.eff eff) ⊢
      WP (Expr.onUnwind (.val (.eff eff)) e_unwind) @ s; E [{ Φ }] :=
  twp_val.trans (twp_pure_step hne)

/-- `onUnwind` on any non-panic effect `eff ≠ .panic` (`WP`): bubbles `.eff eff`. -/
theorem wp_onUnwind_bubble {eff : Effect} {e_unwind : Expr} (hne : eff ≠ .panic) :
    ▷ Φ (.eff eff) ⊢
      WP (Expr.onUnwind (.val (.eff eff)) e_unwind) @ s; E {{ Φ }} :=
  (later_mono wp_val).trans (wp_pure_step hne)

/-- Compositional bind rule for `Expr.onUnwind e_call e_unwind` (`TWP`). -/
theorem twp_onUnwind_bind {e_call e_unwind : Expr} :
    WP e_call @ s; E [{ w,
      match w with
      | .val v      => Φ (.val v)
      | .eff .panic => WP e_unwind @ s; E [{ Φ }]
      | .eff eff    => Φ (.eff eff) }] ⊢
      WP (Expr.onUnwind e_call e_unwind) @ s; E [{ Φ }] := by
  change _ ⊢ WP ((EctxItem.onUnwind e_unwind).fillItem e_call) @ s; E [{ Φ }]
  iintro Hcall
  iapply (twp_bind_fillItem (.onUnwind e_unwind) e_call)
  iapply twp.wand $$ Hcall
  iintro %w Hw
  dsimp only [EctxItem.fillItem]
  cases w with
  | val v =>
    iapply twp_onUnwind_val $$ Hw
  | eff eff =>
    by_cases hne : eff = .panic
    · subst hne
      iapply twp_onUnwind_panic $$ Hw
    · cases eff <;> try exact False.elim (hne rfl)
      all_goals iapply (twp_onUnwind_bubble (by nofun)) $$ Hw

/-- Compositional bind rule for `Expr.onUnwind e_call e_unwind` (`WP`). -/
theorem wp_onUnwind_bind {e_call e_unwind : Expr} :
    WP e_call @ s; E {{ w,
      match w with
      | .val v      => ▷ Φ (.val v)
      | .eff .panic => ▷ WP e_unwind @ s; E {{ Φ }}
      | .eff eff    => ▷ Φ (.eff eff) }} ⊢
      WP (Expr.onUnwind e_call e_unwind) @ s; E {{ Φ }} := by
  change _ ⊢ WP ((EctxItem.onUnwind e_unwind).fillItem e_call) @ s; E {{ Φ }}
  iintro Hcall
  iapply (wp_bind_fillItem (.onUnwind e_unwind) e_call)
  iapply wp_wand $$ Hcall
  iintro %w Hw
  dsimp only [EctxItem.fillItem]
  cases w with
  | val v =>
    iapply wp_onUnwind_val $$ Hw
  | eff eff =>
    by_cases hne : eff = .panic
    · subst hne
      iapply wp_onUnwind_panic $$ Hw
    · cases eff <;> try exact False.elim (hne rfl)
      all_goals iapply (wp_onUnwind_bubble (by nofun)) $$ Hw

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

/-- Loop bubbles `abort` (`TWP`). -/
theorem twp_loop_abort {body : Expr} :
    Φ (.eff .abort) ⊢
      WP (Expr.loop (.val (.eff .abort)) body) @ s; E [{ Φ }] :=
  twp_val.trans (twp_pure_step trivial)

/-- Loop bubbles `abort` (`WP`). -/
theorem wp_loop_abort {body : Expr} :
    ▷ Φ (.eff .abort) ⊢
      WP (Expr.loop (.val (.eff .abort)) body) @ s; E {{ Φ }} :=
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

/-- `callWrap` bubbles `abort` (`TWP`). -/
theorem twp_callWrap_abort {localBlocks : List BlockId} {retBlock : BlockId} {retSz : Nat} :
    Φ (.eff .abort) ⊢
      WP (Expr.callWrap localBlocks retBlock retSz (.val (.eff .abort))) @ s; E [{ Φ }] :=
  twp_val.trans (twp_pure_step trivial)

/-- `callWrap` bubbles `abort` (`WP`). -/
theorem wp_callWrap_abort {localBlocks : List BlockId} {retBlock : BlockId} {retSz : Nat} :
    ▷ Φ (.eff .abort) ⊢
      WP (Expr.callWrap localBlocks retBlock retSz (.val (.eff .abort))) @ s; E {{ Φ }} :=
  (later_mono wp_val).trans (wp_pure_step trivial)

end PureRules

/-! ## Section 4: Heap Operations (`load`, `store`, `output`) via `TWP` and `twp.wp_step` -/

section HeapRules

variable {hlc : HasLC} {GF : BundledGFunctors} [PLGS hlc GF]
variable {s : Stuckness} {E : CoPset} {Φ : RtVal → IProp GF}

private theorem twp_begin_det {e₁ e₂ : Expr} (htoVal : toVal e₁ = none)
    {R R' : IProp GF}
    (htrans : ∀ σ₁ : RtState, ⊢@{IProp GF} PLStateInterp σ₁ -∗ R ==∗
      ∃ σ₂, ⌜(e₁, σ₁) -<[]>->ᵇ (e₂, σ₂, []) ∧
        ∀ κ' e₂' σ₂' efs', (e₁, σ₁) -<κ'>->ᵇ (e₂', σ₂', efs') →
          [] = κ' ∧ e₂ = e₂' ∧ σ₂ = σ₂' ∧ [] = efs'⌝ ∗ PLStateInterp σ₂ ∗ R') :
    R -∗ (R' -∗ WP e₂ @ s; E [{ Φ }]) -∗ WP e₁ @ s; E [{ Φ }] := by
  iintro HR Hcont
  iapply twp.lift_base_step htoVal
  iintro %σ₁ %ns %obs %nt Hσ
  imod htrans σ₁ $$ Hσ HR with ⟨%σ₂, %⟨hstep₁, hdet⟩, Hσ₂, HR'⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplit
  · ipureintro; exact ⟨e₂, σ₂, [], hstep₁⟩
  iintro %κ %e₂' %σ₂' %efs %hstep'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hdet κ e₂' σ₂' efs hstep'
  imod Hclose with -
  imodintro
  isplit; · itrivial
  simp only [List.length_nil, Nat.add_zero, Algebra.BigOpL.bigOpL_nil]
  iframe Hσ₂
  isplit
  · iapply Hcont $$ HR'
  · itrivial

private theorem wp_begin_det {e₁ e₂ : Expr} (htoVal : toVal e₁ = none)
    {R R' : IProp GF}
    (htrans : ∀ σ₁ : RtState, ⊢@{IProp GF} PLStateInterp σ₁ -∗ R ==∗
      ∃ σ₂, ⌜(e₁, σ₁) -<[]>->ᵇ (e₂, σ₂, []) ∧
        ∀ κ' e₂' σ₂' efs', (e₁, σ₁) -<κ'>->ᵇ (e₂', σ₂', efs') →
          [] = κ' ∧ e₂ = e₂' ∧ σ₂ = σ₂' ∧ [] = efs'⌝ ∗ PLStateInterp σ₂ ∗ R') :
    R -∗ ▷ (R' -∗ WP e₂ @ s; E {{ Φ }}) -∗ WP e₁ @ s; E {{ Φ }} := by
  iintro HR Hcont
  iapply wp_lift_step htoVal
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  imod htrans σ₁ $$ Hσ HR with ⟨%σ₂, %⟨hstep₁, hdet⟩, Hσ₂, HR'⟩
  have Hred : BaseStep.Reducible (e₁, σ₁) := ⟨[], e₂, σ₂, [], hstep₁⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplit
  · ipureintro
    cases s with
    | NotStuck => exact EctxLanguage.primStep_reducible_of_baseStep_reducible Hred
    | MaybeStuck => trivial
  iintro !> %e₂' %σ₂' %efs %hprim _
  have hstep' := EctxLanguage.baseStep_of_primStep_of_baseStep_reducible Hred hprim
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hdet obs e₂' σ₂' efs hstep'
  imod Hclose with -
  imodintro
  simp only [List.length_nil, Nat.add_zero, Algebra.BigOpL.bigOpL_nil]
  iframe Hσ₂
  isplit
  · iapply Hcont $$ HR'
  · itrivial

private theorem twp_end_det {e₁ : Expr} {v : RtVal} (htoVal : toVal e₁ = none)
    {R R' : IProp GF}
    (htrans : ∀ σ₁ : RtState, ⊢@{IProp GF} PLStateInterp σ₁ -∗ R ==∗
      ∃ σ₂, ⌜(e₁, σ₁) -<[]>->ᵇ (.val v, σ₂, []) ∧
        ∀ κ' e₂' σ₂' efs', (e₁, σ₁) -<κ'>->ᵇ (e₂', σ₂', efs') →
          [] = κ' ∧ .val v = e₂' ∧ σ₂ = σ₂' ∧ [] = efs'⌝ ∗ PLStateInterp σ₂ ∗ R') :
    R -∗ (R' -∗ Φ v) -∗ WP e₁ @ s; E [{ Φ }] := by
  iintro HR HΦ
  iapply twp.lift_atomic_base_step_no_fork htoVal
  iintro %σ₁ %ns %obs %nt Hσ
  imod htrans σ₁ $$ Hσ HR with ⟨%σ₂, %⟨hstep₁, hdet⟩, Hσ₂, HR'⟩
  imodintro
  isplit
  · ipureintro; exact ⟨.val v, σ₂, [], hstep₁⟩
  iintro %κ %e₂' %σ₂' %efs %hstep' !>
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hdet κ e₂' σ₂' efs hstep'
  isplit; · itrivial
  isplit; · itrivial
  iframe Hσ₂
  iexists v
  isplit; · ipureintro; rfl
  iapply HΦ $$ HR'

private theorem twp_output_aux {addr : Addr} {P : IProp GF}
    (hlookup : ∀ σ₁ : RtState, ⊢@{IProp GF} PLStateInterp σ₁ -∗ P -∗
      ⌜∃ mcs : List MemCell, RtMem.get? σ₁.heap addr.blockId = some mcs ∧ addr.offset ≤ mcs.length⌝) :
    P -∗ (P -∗ Φ .unit) -∗ WP (Expr.output (.val (.val [.ptr addr]))) @ s; E [{ Φ }] := by
  iintro HP HΦ
  iapply twp.lift_atomic_base_step_no_fork rfl
  iintro %σ₁ %ns %obs %nt Hσ
  icases hlookup σ₁ $$ Hσ HP with ⟨%mcs, %hblk, %hbound⟩
  imodintro
  isplit
  · ipureintro
    exact ⟨.val .unit, σ₁, [], .outputS hblk hbound⟩
  iintro %κ %e₂ %σ₂ %efs %hstep !>
  obtain ⟨rfl, rfl, rfl, rfl⟩ := (HeadStep.outputS hblk hbound).deterministic hstep
  isplit; · itrivial
  isplit; · itrivial
  iframe Hσ
  iexists .unit
  isplit; · ipureintro; rfl
  iapply HΦ $$ HP

/-! ### 1-Step Non-Atomic Load Rules -/

/-- Begin homogeneous non-atomic slice load for `vs ≠ []` (`TWP`). -/
theorem twp_begin_load {addr : Addr} {sz : Nat} {dq : DFrac} {vs : PLVal}
    (hlen : vs.length = sz) (hne : vs ≠ []) :
    (addr ↦slice{dq} vs) -∗
    (readActiveSlice addr dq vs -∗ WP (Expr.endLoad addr sz) @ s; E [{ Φ }]) -∗
    WP (Expr.load (.val (.val [.ptr addr])) sz) @ s; E [{ Φ }] := by
  subst hlen
  refine twp_begin_det rfl fun σ₁ => ?_
  iintro Hσ Hsl
  imod plStateInterp_beginReadSlice hne $$ Hσ Hsl with ⟨%σ₂, %hr, Hσ₂, Hra⟩
  obtain ⟨heap', hbegin, rfl⟩ := Option.map_eq_some_iff.mp hr
  imodintro
  iexists { σ₁ with heap := heap' }
  iframe Hσ₂ Hra
  ipureintro
  exact ⟨.beginLoadS hbegin, fun _ _ _ _ h => (HeadStep.beginLoadS hbegin).deterministic h⟩

/-- Begin homogeneous non-atomic slice load for `vs ≠ []` (`WP`). -/
theorem wp_begin_load {addr : Addr} {sz : Nat} {dq : DFrac} {vs : PLVal}
    (hlen : vs.length = sz) (hne : vs ≠ []) :
    (addr ↦slice{dq} vs) -∗
    ▷ (readActiveSlice addr dq vs -∗ WP (Expr.endLoad addr sz) @ s; E {{ Φ }}) -∗
    WP (Expr.load (.val (.val [.ptr addr])) sz) @ s; E {{ Φ }} := by
  subst hlen
  refine wp_begin_det rfl fun σ₁ => ?_
  iintro Hσ Hsl
  imod plStateInterp_beginReadSlice hne $$ Hσ Hsl with ⟨%σ₂, %hr, Hσ₂, Hra⟩
  obtain ⟨heap', hbegin, rfl⟩ := Option.map_eq_some_iff.mp hr
  imodintro
  iexists { σ₁ with heap := heap' }
  iframe Hσ₂ Hra
  ipureintro
  exact ⟨.beginLoadS hbegin, fun _ _ _ _ h => (HeadStep.beginLoadS hbegin).deterministic h⟩

/-- End homogeneous non-atomic slice load for `vs ≠ []` (`TWP`). -/
theorem twp_end_load {addr : Addr} {sz : Nat} {dq : DFrac} {vs : PLVal}
    (hlen : vs.length = sz) (hne : vs ≠ []) :
    readActiveSlice addr dq vs -∗
    ((addr ↦slice{dq} vs) -∗ Φ (.val vs)) -∗
    WP (Expr.endLoad addr sz) @ s; E [{ Φ }] := by
  subst hlen
  refine twp_end_det rfl fun σ₁ => ?_
  iintro Hσ Hra
  imod plStateInterp_endReadSlice hne $$ Hσ Hra with ⟨%σ₂, %hr, Hσ₂, Hsl⟩
  obtain ⟨⟨vs', heap'⟩, hend, hpair⟩ := Option.map_eq_some_iff.mp hr
  injection hpair with hvs hσ; subst hvs; subst hσ
  imodintro
  iexists { σ₁ with heap := heap' }
  iframe Hσ₂ Hsl
  ipureintro
  exact ⟨.endLoadS hend, fun _ _ _ _ h => (HeadStep.endLoadS hend).deterministic h⟩

/-- End homogeneous non-atomic slice load for `vs ≠ []` (`WP`, via `twp.wp_step`). -/
theorem wp_end_load {addr : Addr} {sz : Nat} {dq : DFrac} {vs : PLVal}
    (hlen : vs.length = sz) (hne : vs ≠ []) :
    readActiveSlice addr dq vs -∗
    ▷ ((addr ↦slice{dq} vs) -∗ Φ (.val vs)) -∗
    WP (Expr.endLoad addr sz) @ s; E {{ Φ }} := by
  iintro Hra HΦ
  iapply (twp.wp_step iprop((addr ↦slice{dq} vs) -∗ Φ (.val vs)) rfl) $$ HΦ
  iapply (twp_end_load hlen hne) $$ Hra
  iintro Hsl HΦ !>
  iapply HΦ $$ Hsl

/-- Begin homogeneous non-atomic slice load for any `sz` (including `sz = 0`) using a block-size token (`TWP`). -/
theorem twp_begin_load_with_size {addr : Addr} {sz bsz : Nat} {dq_sz dq : DFrac} {vs : PLVal}
    (hlen : vs.length = sz) (hbound : addr.offset + sz ≤ bsz) :
    (addr.blockId ↦sz{dq_sz} bsz) -∗
    (addr ↦slice{dq} vs) -∗
    ((addr.blockId ↦sz{dq_sz} bsz) ∗ readActiveSlice addr dq vs -∗
      WP (Expr.endLoad addr sz) @ s; E [{ Φ }]) -∗
    WP (Expr.load (.val (.val [.ptr addr])) sz) @ s; E [{ Φ }] := by
  subst hlen
  iintro Hsz Hsl Hcont
  iapply (twp_begin_det rfl (R := iprop((addr.blockId ↦sz{dq_sz} bsz) ∗ (addr ↦slice{dq} vs)))
      (R' := iprop((addr.blockId ↦sz{dq_sz} bsz) ∗ readActiveSlice addr dq vs)) fun σ₁ => ?_) $$
    [$Hsz $Hsl] Hcont
  iintro Hσ ⟨Hsz, Hsl⟩
  imod plStateInterp_beginReadSlice_with_size hbound $$ Hσ Hsz Hsl with ⟨%σ₂, %hr, Hσ₂, Hsz, Hra⟩
  obtain ⟨heap', hbegin, rfl⟩ := Option.map_eq_some_iff.mp hr
  imodintro
  iexists { σ₁ with heap := heap' }
  iframe Hσ₂ Hsz Hra
  ipureintro
  exact ⟨.beginLoadS hbegin, fun _ _ _ _ h => (HeadStep.beginLoadS hbegin).deterministic h⟩

/-- Begin homogeneous non-atomic slice load for any `sz` using a block-size token (`WP`). -/
theorem wp_begin_load_with_size {addr : Addr} {sz bsz : Nat} {dq_sz dq : DFrac} {vs : PLVal}
    (hlen : vs.length = sz) (hbound : addr.offset + sz ≤ bsz) :
    (addr.blockId ↦sz{dq_sz} bsz) -∗
    (addr ↦slice{dq} vs) -∗
    ▷ ((addr.blockId ↦sz{dq_sz} bsz) ∗ readActiveSlice addr dq vs -∗
      WP (Expr.endLoad addr sz) @ s; E {{ Φ }}) -∗
    WP (Expr.load (.val (.val [.ptr addr])) sz) @ s; E {{ Φ }} := by
  subst hlen
  iintro Hsz Hsl Hcont
  iapply (wp_begin_det rfl (R := iprop((addr.blockId ↦sz{dq_sz} bsz) ∗ (addr ↦slice{dq} vs)))
      (R' := iprop((addr.blockId ↦sz{dq_sz} bsz) ∗ readActiveSlice addr dq vs)) fun σ₁ => ?_) $$
    [$Hsz $Hsl] Hcont
  iintro Hσ ⟨Hsz, Hsl⟩
  imod plStateInterp_beginReadSlice_with_size hbound $$ Hσ Hsz Hsl with ⟨%σ₂, %hr, Hσ₂, Hsz, Hra⟩
  obtain ⟨heap', hbegin, rfl⟩ := Option.map_eq_some_iff.mp hr
  imodintro
  iexists { σ₁ with heap := heap' }
  iframe Hσ₂ Hsz Hra
  ipureintro
  exact ⟨.beginLoadS hbegin, fun _ _ _ _ h => (HeadStep.beginLoadS hbegin).deterministic h⟩

/-- End homogeneous non-atomic slice load for any `sz` using a block-size token (`TWP`). -/
theorem twp_end_load_with_size {addr : Addr} {sz bsz : Nat} {dq_sz dq : DFrac} {vs : PLVal}
    (hlen : vs.length = sz) (hbound : addr.offset + sz ≤ bsz) :
    (addr.blockId ↦sz{dq_sz} bsz) -∗
    readActiveSlice addr dq vs -∗
    ((addr.blockId ↦sz{dq_sz} bsz) -∗ (addr ↦slice{dq} vs) -∗ Φ (.val vs)) -∗
    WP (Expr.endLoad addr sz) @ s; E [{ Φ }] := by
  subst hlen
  iintro Hsz Hra HΦ
  have htrans : ∀ σ₁ : RtState, ⊢@{IProp GF} PLStateInterp σ₁ -∗
      ((addr.blockId ↦sz{dq_sz} bsz) ∗ readActiveSlice addr dq vs) ==∗
      ∃ σ₂, ⌜(Expr.endLoad addr vs.length, σ₁) -<[]>->ᵇ (.val (.val vs), σ₂, []) ∧
        ∀ κ' e₂' σ₂' efs', (Expr.endLoad addr vs.length, σ₁) -<κ'>->ᵇ (e₂', σ₂', efs') →
          [] = κ' ∧ .val (.val vs) = e₂' ∧ σ₂ = σ₂' ∧ [] = efs'⌝ ∗
        PLStateInterp σ₂ ∗ ((addr.blockId ↦sz{dq_sz} bsz) ∗ (addr ↦slice{dq} vs)) := by
    intro σ₁
    iintro Hσ ⟨Hsz, Hra⟩
    imod plStateInterp_endReadSlice_with_size hbound $$ Hσ Hsz Hra with ⟨%σ₂, %hr, Hσ₂, Hsz, Hsl⟩
    obtain ⟨⟨vs', heap'⟩, hend, hpair⟩ := Option.map_eq_some_iff.mp hr
    injection hpair with hvs hσ; subst hvs; subst hσ
    imodintro
    iexists { σ₁ with heap := heap' }
    iframe Hσ₂ Hsz Hsl
    ipureintro
    exact ⟨.endLoadS hend, fun _ _ _ _ h => (HeadStep.endLoadS hend).deterministic h⟩
  iapply (twp_end_det rfl htrans) $$ [$Hsz $Hra]
  iintro ⟨Hsz, Hsl⟩
  iapply HΦ $$ Hsz Hsl

/-- End homogeneous non-atomic slice load for any `sz` using a block-size token (`WP`). -/
theorem wp_end_load_with_size {addr : Addr} {sz bsz : Nat} {dq_sz dq : DFrac} {vs : PLVal}
    (hlen : vs.length = sz) (hbound : addr.offset + sz ≤ bsz) :
    (addr.blockId ↦sz{dq_sz} bsz) -∗
    readActiveSlice addr dq vs -∗
    ▷ ((addr.blockId ↦sz{dq_sz} bsz) -∗ (addr ↦slice{dq} vs) -∗ Φ (.val vs)) -∗
    WP (Expr.endLoad addr sz) @ s; E {{ Φ }} := by
  iintro Hsz Hra HΦ
  iapply (twp.wp_step iprop((addr.blockId ↦sz{dq_sz} bsz) -∗ (addr ↦slice{dq} vs) -∗ Φ (.val vs)) rfl) $$ HΦ
  iapply (twp_end_load_with_size hlen hbound) $$ Hsz Hra
  iintro Hsz Hsl HΦ !>
  iapply HΦ $$ Hsz Hsl

/-- Begin heterogeneous non-atomic slice load for `dcs ≠ []` (`TWP`). -/
theorem twp_begin_load_het {addr : Addr} {sz : Nat} {dcs : List (DFrac × Cell)}
    (hlen : dcs.length = sz) (hne : dcs ≠ []) :
    pointsToSliceHet addr dcs -∗
    (readActiveSliceHet addr dcs -∗ WP (Expr.endLoad addr sz) @ s; E [{ Φ }]) -∗
    WP (Expr.load (.val (.val [.ptr addr])) sz) @ s; E [{ Φ }] := by
  subst hlen
  refine twp_begin_det rfl fun σ₁ => ?_
  iintro Hσ Hhet
  imod plStateInterp_beginReadSliceHet hne $$ Hσ Hhet with ⟨%σ₂, %hr, Hσ₂, Hra⟩
  obtain ⟨heap', hbegin, rfl⟩ := Option.map_eq_some_iff.mp hr
  imodintro
  iexists { σ₁ with heap := heap' }
  iframe Hσ₂ Hra
  ipureintro
  exact ⟨.beginLoadS hbegin, fun _ _ _ _ h => (HeadStep.beginLoadS hbegin).deterministic h⟩

/-- Begin heterogeneous non-atomic slice load for `dcs ≠ []` (`WP`). -/
theorem wp_begin_load_het {addr : Addr} {sz : Nat} {dcs : List (DFrac × Cell)}
    (hlen : dcs.length = sz) (hne : dcs ≠ []) :
    pointsToSliceHet addr dcs -∗
    ▷ (readActiveSliceHet addr dcs -∗ WP (Expr.endLoad addr sz) @ s; E {{ Φ }}) -∗
    WP (Expr.load (.val (.val [.ptr addr])) sz) @ s; E {{ Φ }} := by
  subst hlen
  refine wp_begin_det rfl fun σ₁ => ?_
  iintro Hσ Hhet
  imod plStateInterp_beginReadSliceHet hne $$ Hσ Hhet with ⟨%σ₂, %hr, Hσ₂, Hra⟩
  obtain ⟨heap', hbegin, rfl⟩ := Option.map_eq_some_iff.mp hr
  imodintro
  iexists { σ₁ with heap := heap' }
  iframe Hσ₂ Hra
  ipureintro
  exact ⟨.beginLoadS hbegin, fun _ _ _ _ h => (HeadStep.beginLoadS hbegin).deterministic h⟩

/-- End heterogeneous non-atomic slice load for `dcs ≠ []` (`TWP`). -/
theorem twp_end_load_het {addr : Addr} {sz : Nat} {dcs : List (DFrac × Cell)}
    (hlen : dcs.length = sz) (hne : dcs ≠ []) :
    readActiveSliceHet addr dcs -∗
    (pointsToSliceHet addr dcs -∗ Φ (.val (dcs.map Prod.snd))) -∗
    WP (Expr.endLoad addr sz) @ s; E [{ Φ }] := by
  subst hlen
  refine twp_end_det rfl fun σ₁ => ?_
  iintro Hσ Hra
  imod plStateInterp_endReadSliceHet hne $$ Hσ Hra with ⟨%σ₂, %hr, Hσ₂, Hhet⟩
  obtain ⟨⟨vs', heap'⟩, hend, hpair⟩ := Option.map_eq_some_iff.mp hr
  injection hpair with hvs hσ; subst hvs; subst hσ
  imodintro
  iexists { σ₁ with heap := heap' }
  iframe Hσ₂ Hhet
  ipureintro
  exact ⟨.endLoadS hend, fun _ _ _ _ h => (HeadStep.endLoadS hend).deterministic h⟩

/-- End heterogeneous non-atomic slice load for `dcs ≠ []` (`WP`). -/
theorem wp_end_load_het {addr : Addr} {sz : Nat} {dcs : List (DFrac × Cell)}
    (hlen : dcs.length = sz) (hne : dcs ≠ []) :
    readActiveSliceHet addr dcs -∗
    ▷ (pointsToSliceHet addr dcs -∗ Φ (.val (dcs.map Prod.snd))) -∗
    WP (Expr.endLoad addr sz) @ s; E {{ Φ }} := by
  iintro Hra HΦ
  iapply (twp.wp_step iprop(pointsToSliceHet addr dcs -∗ Φ (.val (dcs.map Prod.snd))) rfl) $$ HΦ
  iapply (twp_end_load_het hlen hne) $$ Hra
  iintro Hhet HΦ !>
  iapply HΦ $$ Hhet

/-! ### 1-Step Non-Atomic Store Rules -/

/-- Begin exclusive non-atomic slice store for `old_vs ≠ []` (`TWP`). -/
theorem twp_begin_store {addr : Addr} {old_vs v : PLVal}
    (hne : old_vs ≠ []) (hlen : v.length = old_vs.length) :
    (addr ↦slice old_vs) -∗
    (writeActiveSlice addr old_vs.length -∗ WP (Expr.endStore addr v) @ s; E [{ Φ }]) -∗
    WP (Expr.store (.val (.val [.ptr addr])) (.val (.val v))) @ s; E [{ Φ }] := by
  have hne_v : v ≠ [] := by intro h; apply hne; rw [← List.length_eq_zero_iff, ← hlen, h, List.length_nil]
  refine twp_begin_det rfl fun σ₁ => ?_
  iintro Hσ Hsl
  imod plStateInterp_beginWriteSlice hne $$ Hσ Hsl with ⟨%σ₂, %hw, Hσ₂, Hwa⟩
  obtain ⟨heap', hbegin, rfl⟩ := Option.map_eq_some_iff.mp hw
  rw [← hlen] at hbegin
  imodintro
  iexists { σ₁ with heap := heap' }
  iframe Hσ₂ Hwa
  ipureintro
  exact ⟨.beginStoreS hne_v hbegin, fun _ _ _ _ h => (HeadStep.beginStoreS hne_v hbegin).deterministic h⟩

/-- Begin exclusive non-atomic slice store for `old_vs ≠ []` (`WP`). -/
theorem wp_begin_store {addr : Addr} {old_vs v : PLVal}
    (hne : old_vs ≠ []) (hlen : v.length = old_vs.length) :
    (addr ↦slice old_vs) -∗
    ▷ (writeActiveSlice addr old_vs.length -∗ WP (Expr.endStore addr v) @ s; E {{ Φ }}) -∗
    WP (Expr.store (.val (.val [.ptr addr])) (.val (.val v))) @ s; E {{ Φ }} := by
  have hne_v : v ≠ [] := by intro h; apply hne; rw [← List.length_eq_zero_iff, ← hlen, h, List.length_nil]
  refine wp_begin_det rfl fun σ₁ => ?_
  iintro Hσ Hsl
  imod plStateInterp_beginWriteSlice hne $$ Hσ Hsl with ⟨%σ₂, %hw, Hσ₂, Hwa⟩
  obtain ⟨heap', hbegin, rfl⟩ := Option.map_eq_some_iff.mp hw
  rw [← hlen] at hbegin
  imodintro
  iexists { σ₁ with heap := heap' }
  iframe Hσ₂ Hwa
  ipureintro
  exact ⟨.beginStoreS hne_v hbegin, fun _ _ _ _ h => (HeadStep.beginStoreS hne_v hbegin).deterministic h⟩

/-- End exclusive non-atomic slice store for `v ≠ []` (`TWP`). -/
theorem twp_end_store {addr : Addr} {v : PLVal} (hne : v ≠ []) :
    writeActiveSlice addr v.length -∗
    ((addr ↦slice v) -∗ Φ .unit) -∗
    WP (Expr.endStore addr v) @ s; E [{ Φ }] := by
  refine twp_end_det rfl fun σ₁ => ?_
  iintro Hσ Hwa
  imod plStateInterp_endWriteSlice hne $$ Hσ Hwa with ⟨%σ₂, %hw, Hσ₂, Hsl⟩
  obtain ⟨heap', hend, rfl⟩ := Option.map_eq_some_iff.mp hw
  imodintro
  iexists { σ₁ with heap := heap' }
  iframe Hσ₂ Hsl
  ipureintro
  exact ⟨.endStoreS hend, fun _ _ _ _ h => (HeadStep.endStoreS hend).deterministic h⟩

/-- End exclusive non-atomic slice store for `v ≠ []` (`WP`, via `twp.wp_step`). -/
theorem wp_end_store {addr : Addr} {v : PLVal} (hne : v ≠ []) :
    writeActiveSlice addr v.length -∗
    ▷ ((addr ↦slice v) -∗ Φ .unit) -∗
    WP (Expr.endStore addr v) @ s; E {{ Φ }} := by
  iintro Hwa HΦ
  iapply (twp.wp_step iprop((addr ↦slice v) -∗ Φ .unit) rfl) $$ HΦ
  iapply (twp_end_store hne) $$ Hwa
  iintro Hsl HΦ !>
  iapply HΦ $$ Hsl

/-! ### Composed Load & Store Rules (Preserving Existing Signatures) -/

/-- Memory slice load for `vs ≠ []` (`TWP`, composed from `twp_begin_load` and `twp_end_load`). -/
theorem twp_load {addr : Addr} {sz : Nat} {dq : DFrac} {vs : PLVal}
    (hlen : vs.length = sz) (hne : vs ≠ []) :
    (addr ↦slice{dq} vs) -∗
    ((addr ↦slice{dq} vs) -∗ Φ (.val vs)) -∗
    WP (Expr.load (.val (.val [.ptr addr])) sz) @ s; E [{ Φ }] := by
  iintro Hsl HΦ
  iapply (twp_begin_load hlen hne) $$ Hsl
  iintro Hra
  iapply (twp_end_load hlen hne) $$ Hra HΦ

/-- Memory slice load for `vs ≠ []` (`WP`, derived from `twp_load` via `twp.wp_step`, single `▷`). -/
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
  iintro Hsz Hsl HΦ
  iapply (twp_begin_load_with_size hlen hbound) $$ Hsz Hsl
  iintro ⟨Hsz, Hra⟩
  iapply (twp_end_load_with_size hlen hbound) $$ Hsz Hra HΦ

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

/-- Heterogeneous memory slice load for `dcs ≠ []` (`TWP`). -/
theorem twp_load_het {addr : Addr} {sz : Nat} {dcs : List (DFrac × Cell)}
    (hlen : dcs.length = sz) (hne : dcs ≠ []) :
    pointsToSliceHet addr dcs -∗
    (pointsToSliceHet addr dcs -∗ Φ (.val (dcs.map Prod.snd))) -∗
    WP (Expr.load (.val (.val [.ptr addr])) sz) @ s; E [{ Φ }] := by
  iintro Hhet HΦ
  iapply (twp_begin_load_het hlen hne) $$ Hhet
  iintro Hra
  iapply (twp_end_load_het hlen hne) $$ Hra HΦ

/-- Heterogeneous memory slice load for `dcs ≠ []` (`WP`, via `twp.wp_step`). -/
theorem wp_load_het {addr : Addr} {sz : Nat} {dcs : List (DFrac × Cell)}
    (hlen : dcs.length = sz) (hne : dcs ≠ []) :
    pointsToSliceHet addr dcs -∗
    ▷ (pointsToSliceHet addr dcs -∗ Φ (.val (dcs.map Prod.snd))) -∗
    WP (Expr.load (.val (.val [.ptr addr])) sz) @ s; E {{ Φ }} := by
  iintro Hhet HΦ
  iapply (twp.wp_step iprop(pointsToSliceHet addr dcs -∗ Φ (.val (dcs.map Prod.snd))) rfl) $$ HΦ
  iapply (twp_load_het hlen hne) $$ Hhet
  iintro Hhet HΦ !>
  iapply HΦ $$ Hhet

/-- Memory slice store (`TWP`, composed from `twp_begin_store` and `twp_end_store`). -/
theorem twp_store {addr : Addr} {old_vs v : PLVal}
    (hne : old_vs ≠ []) (hlen : v.length = old_vs.length) :
    (addr ↦slice old_vs) -∗
    ((addr ↦slice v) -∗ Φ .unit) -∗
    WP (Expr.store (.val (.val [.ptr addr])) (.val (.val v))) @ s; E [{ Φ }] := by
  have hne_v : v ≠ [] := by intro h; apply hne; rw [← List.length_eq_zero_iff, ← hlen, h, List.length_nil]
  iintro Hsl HΦ
  iapply (twp_begin_store hne hlen) $$ Hsl
  iintro Hwa
  rw [← hlen]
  iapply (twp_end_store hne_v) $$ Hwa HΦ

/-- Memory slice store (`WP`, derived from `twp_store` via `twp.wp_step`, single `▷`). -/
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

/-! ### 1-Step Atomic Cell Rules (`atomicLoad`, `atomicStore`, `cas`) -/

private theorem list_set_of_getElem? {α : Type _} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : xs.set i x = xs := by
  induction xs generalizing i with
  | nil => simp at h
  | cons hd tl ih =>
    cases i with
    | zero => simp at h; subst h; rfl
    | succ i => simp at h; simp [ih h]

private theorem beginWriteSliceList_singleton_inv {mcs mcs' : List MemCell} {off : Nat} {mc : MemCell}
    (hoff : mcs[off]? = some mc)
    (hb : RtMem.beginWriteSliceList mcs off 1 = some mcs') :
    mc.state = .idle ∧ mcs' = mcs.set off { mc with state := .writing } := by
  induction off generalizing mcs mcs' with
  | zero =>
    cases mcs with
    | nil => simp at hoff
    | cons mc₀ rest =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hoff
      subst hoff
      simp only [RtMem.beginWriteSliceList, RtMem.beginWritePrefix, bind, Option.bind,
        MemCell.beginWrite?] at hb
      cases hst : mc₀.state <;> simp [hst] at hb
      rcases hb with rfl
      exact ⟨rfl, rfl⟩
  | succ off ih =>
    cases mcs with
    | nil => simp at hoff
    | cons mc₀ rest =>
      simp only [List.getElem?_cons_succ] at hoff
      simp only [RtMem.beginWriteSliceList, Option.map_eq_some_iff] at hb
      rcases hb with ⟨rest', hrest', rfl⟩
      obtain ⟨hidle, rfl⟩ := ih hoff hrest'
      exact ⟨hidle, rfl⟩

private theorem plStateInterp_atomic_cell_step {σ₁ : RtState} {addr : Addr} (c c' : Cell) :
    ⊢@{IProp GF} PLStateInterp σ₁ -∗ (addr ↦cell c) ==∗
      ∃ (mcs : List MemCell) (mc : MemCell),
        ⌜RtMem.get? σ₁.heap addr.blockId = some mcs ∧
          mcs[addr.offset]? = some mc ∧
          mc.val = c ∧
          mc.state = .idle⌝ ∗
        PLStateInterp { σ₁ with
          heap := RtMem.set σ₁.heap addr.blockId (mcs.set addr.offset { val := c', state := .idle }) } ∗
        (addr ↦cell c') := by
  iintro Hσ Hc
  have h_lookup : iprop(PLStateInterp σ₁ ∗ (addr ↦cell c)) ⊢@{IProp GF}
      ■ ⌜∃ (mcs : List MemCell) (mc : MemCell),
        RtMem.get? σ₁.heap addr.blockId = some mcs ∧
        mcs[addr.offset]? = some mc ∧
        mc.val = c ∧ mc.state ≠ .writing⌝ := by
    refine .trans ?_ Plain.plain
    iintro ⟨Hσ, Hc⟩
    iapply plStateInterp_cell_lookup $$ Hσ Hc
  icases (plainly_entails_right h_lookup) $$ [$Hσ $Hc] with ⟨⟨Hσ, Hc⟩, Hpure⟩
  icases plainly_elim $$ Hpure with ⟨%mcs, %mc, %hblk, %hoff, %hmc_val, %_⟩
  imod plStateInterp_beginWriteCell $$ Hσ Hc with ⟨%σ_mid, %hbegin, Hσ_mid, Hwa⟩
  imod plStateInterp_endWriteCell c' $$ Hσ_mid Hwa with ⟨%σ₂, %hend, Hσ₂, Hc'⟩
  have hinfo : mc.state = .idle ∧
      σ₂ = { σ₁ with heap := RtMem.set σ₁.heap addr.blockId (mcs.set addr.offset { val := c', state := .idle }) } := by
    simp only [RtState.beginWriteSlice, RtMem.beginWriteSlice, hblk, Option.map_eq_some_iff] at hbegin
    rcases hbegin with ⟨heap_mid, ⟨mcs_mid, hmcs_mid, rfl⟩, hσ_mid⟩
    obtain ⟨hidle, rfl⟩ := beginWriteSliceList_singleton_inv hoff hmcs_mid
    have hlt : addr.offset < mcs.length := (List.getElem?_eq_some_iff.mp hoff).1
    have hget_mid : RtMem.get? σ_mid.heap addr.blockId =
        some (mcs.set addr.offset { mc with state := .writing }) := by
      rw [← hσ_mid]; simp [RtMem.get?_set]
    have hoff_mid : (mcs.set addr.offset { mc with state := .writing })[addr.offset]? =
        some { mc with state := .writing } := by
      simp [List.getElem?_set_self hlt]
    have hend_step : RtMem.endWriteSliceList (mcs.set addr.offset { mc with state := .writing }) addr.offset [c'] =
        some (mcs.set addr.offset { val := c', state := .idle }) := by
      rw [RtMem.endWriteSliceList_singleton_of_getElem? hoff_mid rfl, List.set_set]
    simp only [RtState.endWriteSlice, RtMem.endWriteSlice, hget_mid, hend_step,
      Option.map_some, Option.some.injEq] at hend
    refine ⟨hidle, ?_⟩
    rw [← hend, ← hσ_mid]
    congr 1
    ext bi
    simp only [RtMem.get?_set]
    by_cases hbi : bi = addr.blockId <;> simp [hbi]
  rcases hinfo with ⟨hidle, rfl⟩
  imodintro
  iexists mcs, mc
  iframe Hσ₂ Hc'
  ipureintro
  exact ⟨hblk, hoff, hmc_val, hidle⟩

/-- 1-step atomic single-cell load (`TWP`, arbitrary mask `E`). -/
theorem twp_atomic_load {addr : Addr} {c : Cell} :
    (addr ↦cell c) -∗
    ((addr ↦cell c) -∗ Φ (.val [c])) -∗
    WP (Expr.atomicLoad (.val (.val [.ptr addr]))) @ s; E [{ Φ }] := by
  refine twp_end_det rfl fun σ₁ => ?_
  iintro Hσ Hc
  imod (plStateInterp_atomic_cell_step (σ₁ := σ₁) (addr := addr) c c) $$ Hσ Hc
    with ⟨%mcs, %mc, %⟨hblk, hoff, hmc_val, hidle⟩, Hσ₂, Hc'⟩
  have hmc_eq : { val := c, state := AccessState.idle } = mc := by
    cases mc; simp_all
  have hheap_eq : RtMem.set σ₁.heap addr.blockId (mcs.set addr.offset { val := c, state := .idle }) = σ₁.heap := by
    rw [hmc_eq, list_set_of_getElem? hoff, RtMem.set_eq_self hblk]
  have hσ_rw :
      PLStateInterp (GF := GF) { σ₁ with
        heap := RtMem.set σ₁.heap addr.blockId (mcs.set addr.offset { val := c, state := .idle }) } ⊢
      PLStateInterp σ₁ := by
    rw [hheap_eq]
  icases hσ_rw $$ Hσ₂ with Hσ₁
  imodintro
  iexists σ₁
  iframe Hσ₁ Hc'
  ipureintro
  have hstep : HeadStep (Expr.atomicLoad (.val (.val [.ptr addr]))) σ₁ [] (.val (.val [c])) σ₁ [] := by
    simpa [hmc_val] using HeadStep.atomicLoadS hblk hoff hidle
  exact ⟨hstep, fun _ _ _ _ h => hstep.deterministic h⟩

/-- 1-step atomic single-cell load (`WP`, arbitrary mask `E`). -/
theorem wp_atomic_load {addr : Addr} {c : Cell} :
    (addr ↦cell c) -∗
    ▷ ((addr ↦cell c) -∗ Φ (.val [c])) -∗
    WP (Expr.atomicLoad (.val (.val [.ptr addr]))) @ s; E {{ Φ }} := by
  iintro Hc HΦ
  iapply (twp.wp_step iprop((addr ↦cell c) -∗ Φ (.val [c])) rfl) $$ HΦ
  iapply twp_atomic_load $$ Hc
  iintro Hc HΦ !>
  iapply HΦ $$ Hc

/-- 1-step atomic single-cell store (`TWP`, arbitrary mask `E`). -/
theorem twp_atomic_store {addr : Addr} {old_c c : Cell} :
    (addr ↦cell old_c) -∗
    ((addr ↦cell c) -∗ Φ .unit) -∗
    WP (Expr.atomicStore (.val (.val [.ptr addr])) (.val (.val [c]))) @ s; E [{ Φ }] := by
  refine twp_end_det rfl fun σ₁ => ?_
  iintro Hσ Hc
  imod (plStateInterp_atomic_cell_step (σ₁ := σ₁) (addr := addr) old_c c) $$ Hσ Hc
    with ⟨%mcs, %mc, %⟨hblk, hoff, _, hidle⟩, Hσ₂, Hc'⟩
  imodintro
  iexists { σ₁ with heap := RtMem.set σ₁.heap addr.blockId (mcs.set addr.offset { val := c, state := .idle }) }
  iframe Hσ₂ Hc'
  ipureintro
  exact ⟨.atomicStoreS hblk hoff hidle, fun _ _ _ _ h => (HeadStep.atomicStoreS hblk hoff hidle).deterministic h⟩

/-- 1-step atomic single-cell store (`WP`, arbitrary mask `E`). -/
theorem wp_atomic_store {addr : Addr} {old_c c : Cell} :
    (addr ↦cell old_c) -∗
    ▷ ((addr ↦cell c) -∗ Φ .unit) -∗
    WP (Expr.atomicStore (.val (.val [.ptr addr])) (.val (.val [c]))) @ s; E {{ Φ }} := by
  iintro Hc HΦ
  iapply (twp.wp_step iprop((addr ↦cell c) -∗ Φ .unit) rfl) $$ HΦ
  iapply twp_atomic_store $$ Hc
  iintro Hc HΦ !>
  iapply HΦ $$ Hc

/-- 1-step atomic single-cell compare-and-swap (`TWP`, arbitrary mask `E`). -/
theorem twp_cas {addr : Addr} {c c_exp c_des : Cell} :
    (addr ↦cell c) -∗
    ((addr ↦cell (if c = c_exp then c_des else c)) -∗
      Φ (.val [if c = c_exp then Cell.true else Cell.false])) -∗
    WP (Expr.cas (.val (.val [.ptr addr])) (.val (.val [c_exp])) (.val (.val [c_des]))) @ s; E [{ Φ }] := by
  by_cases heq : c = c_exp
  · simp only [heq, ↓reduceIte]
    refine twp_end_det rfl fun σ₁ => ?_
    iintro Hσ Hc
    imod (plStateInterp_atomic_cell_step (σ₁ := σ₁) (addr := addr) c_exp c_des) $$ Hσ Hc
      with ⟨%mcs, %mc, %⟨hblk, hoff, hmc_val, hidle⟩, Hσ₂, Hc'⟩
    imodintro
    let σ₂ := { σ₁ with heap := RtMem.set σ₁.heap addr.blockId (mcs.set addr.offset { val := c_des, state := .idle }) }
    iexists σ₂
    iframe Hσ₂ Hc'
    ipureintro
    have hstep : HeadStep (Expr.cas (.val (.val [.ptr addr])) (.val (.val [c_exp])) (.val (.val [c_des])))
        σ₁ [] (.val (.val [Cell.true])) σ₂ [] := by
      simpa [hmc_val, σ₂] using HeadStep.casS (c_exp := c_exp) (c_des := c_des) hblk hoff hidle
    exact ⟨hstep, fun _ _ _ _ h => hstep.deterministic h⟩
  · simp only [heq, ↓reduceIte]
    refine twp_end_det rfl fun σ₁ => ?_
    iintro Hσ Hc
    imod (plStateInterp_atomic_cell_step (σ₁ := σ₁) (addr := addr) c c) $$ Hσ Hc
      with ⟨%mcs, %mc, %⟨hblk, hoff, hmc_val, hidle⟩, Hσ₂, Hc'⟩
    have hmc_ne : mc.val ≠ c_exp := fun h => heq (hmc_val.symm.trans h)
    have hmc_eq : { val := c, state := AccessState.idle } = mc := by cases mc; simp_all
    have hheap_eq : RtMem.set σ₁.heap addr.blockId (mcs.set addr.offset { val := c, state := .idle }) = σ₁.heap := by
      rw [hmc_eq, list_set_of_getElem? hoff, RtMem.set_eq_self hblk]
    have hσ_rw :
        PLStateInterp (GF := GF) { σ₁ with
          heap := RtMem.set σ₁.heap addr.blockId (mcs.set addr.offset { val := c, state := .idle }) } ⊢
        PLStateInterp σ₁ := by
      rw [hheap_eq]
    icases hσ_rw $$ Hσ₂ with Hσ₁
    imodintro
    iexists σ₁
    iframe Hσ₁ Hc'
    ipureintro
    have hstep : HeadStep (Expr.cas (.val (.val [.ptr addr])) (.val (.val [c_exp])) (.val (.val [c_des])))
        σ₁ [] (.val (.val [Cell.false])) σ₁ [] := by
      simpa [hmc_ne] using HeadStep.casS (c_exp := c_exp) (c_des := c_des) hblk hoff hidle
    exact ⟨hstep, fun _ _ _ _ h => hstep.deterministic h⟩

/-- 1-step atomic single-cell compare-and-swap (`WP`, arbitrary mask `E`). -/
theorem wp_cas {addr : Addr} {c c_exp c_des : Cell} :
    (addr ↦cell c) -∗
    ▷ ((addr ↦cell (if c = c_exp then c_des else c)) -∗
      Φ (.val [if c = c_exp then Cell.true else Cell.false])) -∗
    WP (Expr.cas (.val (.val [.ptr addr])) (.val (.val [c_exp])) (.val (.val [c_des]))) @ s; E {{ Φ }} := by
  iintro Hc HΦ
  iapply (twp.wp_step iprop((addr ↦cell (if c = c_exp then c_des else c)) -∗
      Φ (.val [if c = c_exp then Cell.true else Cell.false])) rfl) $$ HΦ
  iapply twp_cas $$ Hc
  iintro Hc HΦ !>
  iapply HΦ $$ Hc

/-- 1-step atomic single-cell CAS success specialization (`c = c_exp`, `TWP`). -/
theorem twp_cas_eq {addr : Addr} {c c_exp c_des : Cell} (heq : c = c_exp) :
    (addr ↦cell c) -∗
    ((addr ↦cell c_des) -∗ Φ (.val [Cell.true])) -∗
    WP (Expr.cas (.val (.val [.ptr addr])) (.val (.val [c_exp])) (.val (.val [c_des]))) @ s; E [{ Φ }] := by
  simpa [heq] using (twp_cas (s := s) (E := E) (Φ := Φ) (addr := addr) (c := c) (c_exp := c_exp) (c_des := c_des))

/-- 1-step atomic single-cell CAS failure specialization (`c ≠ c_exp`, `TWP`). -/
theorem twp_cas_ne {addr : Addr} {c c_exp c_des : Cell} (hne : c ≠ c_exp) :
    (addr ↦cell c) -∗
    ((addr ↦cell c) -∗ Φ (.val [Cell.false])) -∗
    WP (Expr.cas (.val (.val [.ptr addr])) (.val (.val [c_exp])) (.val (.val [c_des]))) @ s; E [{ Φ }] := by
  simpa [hne] using (twp_cas (s := s) (E := E) (Φ := Φ) (addr := addr) (c := c) (c_exp := c_exp) (c_des := c_des))

/-- 1-step atomic single-cell CAS success specialization (`c = c_exp`, `WP`). -/
theorem wp_cas_eq {addr : Addr} {c c_exp c_des : Cell} (heq : c = c_exp) :
    (addr ↦cell c) -∗
    ▷ ((addr ↦cell c_des) -∗ Φ (.val [Cell.true])) -∗
    WP (Expr.cas (.val (.val [.ptr addr])) (.val (.val [c_exp])) (.val (.val [c_des]))) @ s; E {{ Φ }} := by
  simpa [heq] using (wp_cas (s := s) (E := E) (Φ := Φ) (addr := addr) (c := c) (c_exp := c_exp) (c_des := c_des))

/-- 1-step atomic single-cell CAS failure specialization (`c ≠ c_exp`, `WP`). -/
theorem wp_cas_ne {addr : Addr} {c c_exp c_des : Cell} (hne : c ≠ c_exp) :
    (addr ↦cell c) -∗
    ▷ ((addr ↦cell c) -∗ Φ (.val [Cell.false])) -∗
    WP (Expr.cas (.val (.val [.ptr addr])) (.val (.val [c_exp])) (.val (.val [c_des]))) @ s; E {{ Φ }} := by
  simpa [hne] using (wp_cas (s := s) (E := E) (Φ := Φ) (addr := addr) (c := c) (c_exp := c_exp) (c_des := c_des))

/-! ### Allocation, Deallocation, and Output Rules -/

/-- Heap block allocation (`TWP`):
    allocates a fresh `sz`-cell `.bot`-initialized block `bi` and returns `.val [.ptr ⟨bi, 0⟩]`. -/
theorem twp_alloc {sz : Nat} :
    (∀ (bi : BlockId),
        (bi ↦sz sz) -∗ (⟨bi, 0⟩ ↦slice List.replicate sz .bot) -∗ Φ (.val [.ptr ⟨bi, 0⟩])) -∗
    WP (Expr.alloc sz) @ s; E [{ Φ }] := by
  iintro HΦ
  iapply twp.lift_atomic_base_step_no_fork rfl
  iintro %σ₁ %ns %obs %nt Hσ
  rcases halloc : RtMem.allocBlock σ₁.heap (List.replicate sz .bot) with ⟨bi, heap'⟩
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
  rcases halloc : RtMem.allocBlock σ₁.heap (List.replicate n.toNat .bot) with ⟨bi, heap'⟩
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
    exact ⟨.val .unit, { σ₁ with heap := RtMem.erase σ₁.heap bi }, [], .freeS hdealloc⟩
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

/-- Output statement (`TWP`) using a block-size token `addr.blockId ↦sz{dq} bsz` with `addr.offset ≤ bsz`. -/
theorem twp_output {addr : Addr} {dq : DFrac} {bsz : Nat}
    (hbound : addr.offset ≤ bsz) :
    (addr.blockId ↦sz{dq} bsz) -∗
    ((addr.blockId ↦sz{dq} bsz) -∗ Φ .unit) -∗
    WP (Expr.output (.val (.val [.ptr addr]))) @ s; E [{ Φ }] := by
  refine twp_output_aux fun σ₁ => ?_
  iintro Hσ Hsz
  icases plStateInterp_blockSize_lookup $$ Hσ Hsz with ⟨%mcs, %hblk, %hlen⟩
  ipureintro
  exact ⟨mcs, hblk, hlen ▸ hbound⟩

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

/-- Output statement (`TWP`) using a single cell points-to `addr ↦cell{dq} c` (no `↦sz` token needed). -/
theorem twp_output_of_cell {addr : Addr} {dq : DFrac} {c : Cell} :
    (addr ↦cell{dq} c) -∗
    ((addr ↦cell{dq} c) -∗ Φ .unit) -∗
    WP (Expr.output (.val (.val [.ptr addr]))) @ s; E [{ Φ }] := by
  refine twp_output_aux fun σ₁ => ?_
  iintro Hσ Hc
  icases plStateInterp_cell_lookup $$ Hσ Hc with ⟨%mcs, %mc, %hblk, %hoff, _⟩
  ipureintro
  exact ⟨mcs, hblk, Nat.le_of_lt (List.getElem?_eq_some_iff.mp hoff).1⟩

/-- Output statement (`WP`, derived from `twp_output_of_cell` via `twp.wp_step`). -/
theorem wp_output_of_cell {addr : Addr} {dq : DFrac} {c : Cell} :
    (addr ↦cell{dq} c) -∗
    ▷ ((addr ↦cell{dq} c) -∗ Φ .unit) -∗
    WP (Expr.output (.val (.val [.ptr addr]))) @ s; E {{ Φ }} := by
  iintro Hc HΦ
  iapply (twp.wp_step iprop((addr ↦cell{dq} c) -∗ Φ .unit) rfl) $$ HΦ
  iapply twp_output_of_cell $$ Hc
  iintro Hc HΦ !>
  iapply HΦ $$ Hc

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

/-! ## Section 6: Concurrency (`forkDetached`, `forkChan`, `threadRoot`) `TWP` and `WP` Rules -/

section ForkRules

variable {hlc : HasLC} {GF : BundledGFunctors} [PLGS hlc GF]
variable {s : Stuckness} {E : CoPset} {Φ : RtVal → IProp GF}

/-- Detached thread fork (`WP`, arbitrary mask `E`):
    given `▷ Φ .unit` and `▷ WP (Expr.call fnName (EctxItem.valExprs argVals)) @ s; ⊤ {{ _w, iprop(True) }}`,
    `forkDetached` steps in one step to `.val .unit` while spawning the child thread. -/
theorem wp_fork_detached {fnName : FunName} {argVals : List PLVal} :
    ▷ Φ .unit -∗
    ▷ WP (Expr.call fnName (EctxItem.valExprs argVals)) @ s; ⊤ {{ _w, iprop(True) }} -∗
    WP (Expr.forkDetached fnName (EctxItem.valExprs argVals)) @ s; E {{ Φ }} := by
  iintro HΦ Hchild
  iapply wp_lift_step rfl
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  have Hred : BaseStep.Reducible (Expr.forkDetached fnName (EctxItem.valExprs argVals), σ₁) :=
    ⟨[], .val .unit, σ₁, [Expr.call fnName (EctxItem.valExprs argVals)], .forkDetachedS rfl⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplit
  · ipureintro
    cases s with
    | NotStuck => exact EctxLanguage.primStep_reducible_of_baseStep_reducible Hred
    | MaybeStuck => trivial
  iintro !> %e₂ %σ₂ %efs %hprim _
  have hstep := EctxLanguage.baseStep_of_primStep_of_baseStep_reducible Hred hprim
  obtain ⟨rfl, rfl, rfl, rfl⟩ := (HeadStep.forkDetachedS rfl).deterministic hstep
  imod Hclose with -
  imodintro
  simp only [List.length_singleton, BigSepL.bigSepL_singleton.to_eq]
  iframe Hσ
  isplitl [HΦ]
  · iapply wp_val $$ HΦ
  · iexact Hchild

/-- Channel-backed thread fork (`WP`, arbitrary mask `E`):
    given `▷ Φ .unit` and `▷ WP (Expr.threadRoot a_chan (Expr.call fnName (EctxItem.valExprs argVals))) @ s; ⊤ {{ _w, iprop(True) }}`,
    `forkChan` steps in one step to `.val .unit` while spawning the `threadRoot`-wrapped child thread. -/
theorem wp_fork_chan {a_chan : Addr} {fnName : FunName} {argVals : List PLVal} :
    ▷ Φ .unit -∗
    ▷ WP (Expr.threadRoot a_chan (Expr.call fnName (EctxItem.valExprs argVals))) @ s; ⊤ {{ _w, iprop(True) }} -∗
    WP (Expr.forkChan (.val (.val [.ptr a_chan])) fnName (EctxItem.valExprs argVals)) @ s; E {{ Φ }} := by
  iintro HΦ Hchild
  iapply wp_lift_step rfl
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  have Hred : BaseStep.Reducible
      (Expr.forkChan (.val (.val [.ptr a_chan])) fnName (EctxItem.valExprs argVals), σ₁) :=
    ⟨[], .val .unit, σ₁, [Expr.threadRoot a_chan (Expr.call fnName (EctxItem.valExprs argVals))],
      .forkChanS rfl⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplit
  · ipureintro
    cases s with
    | NotStuck => exact EctxLanguage.primStep_reducible_of_baseStep_reducible Hred
    | MaybeStuck => trivial
  iintro !> %e₂ %σ₂ %efs %hprim _
  have hstep := EctxLanguage.baseStep_of_primStep_of_baseStep_reducible Hred hprim
  obtain ⟨rfl, rfl, rfl, rfl⟩ := (HeadStep.forkChanS rfl).deterministic hstep
  imod Hclose with -
  imodintro
  simp only [List.length_singleton, BigSepL.bigSepL_singleton.to_eq]
  iframe Hσ
  isplitl [HΦ]
  · iapply wp_val $$ HΦ
  · iexact Hchild

/-- Left-to-right argument-evaluation WP combinator for `Expr.forkDetached`. -/
def ForkDetachedArgsWP (fnName : FunName) (Φ : RtVal → IProp GF) :
    List PLVal → List Expr → IProp GF
  | before, [] =>
      iprop(WP (Expr.forkDetached fnName (EctxItem.valExprs before)) @ s; E {{ Φ }})
  | before, e :: after =>
      iprop(WP e @ s; E {{ w,
        match w with
        | .val v => ForkDetachedArgsWP fnName Φ (before ++ [v]) after
        | .eff eff => ▷ Φ (.eff eff) }})

/-- Evaluate `args` left-to-right for `Expr.forkDetached`, bubbling any effectful argument. -/
theorem wp_fork_detached_eval (fnName : FunName) :
    ∀ (after : List Expr) (before : List PLVal),
      ForkDetachedArgsWP (s := s) (E := E) fnName Φ before after ⊢
        WP (Expr.forkDetached fnName (EctxItem.valExprs before ++ after)) @ s; E {{ Φ }} := by
  intro after
  induction after with
  | nil =>
    intro before
    simp only [ForkDetachedArgsWP, List.append_nil]
    exact .rfl
  | cons e after ih =>
    intro before
    dsimp only [ForkDetachedArgsWP]
    iintro H
    rw [← show (EctxItem.forkDetachedCtx fnName before after).fillItem e =
        Expr.forkDetached fnName (EctxItem.valExprs before ++ e :: after) from rfl]
    iapply (wp_bind_fillItem (.forkDetachedCtx fnName before after))
    iapply wp_wand $$ H
    iintro %w Hw
    cases w with
    | val v =>
      dsimp only [EctxItem.fillItem]
      have heq : EctxItem.valExprs before ++ Expr.val (.val v) :: after =
          EctxItem.valExprs (before ++ [v]) ++ after := by
        simp [EctxItem.valExprs_append, EctxItem.valExprs_cons, EctxItem.valExprs_nil]
      rw [heq]
      iapply ih
      iexact Hw
    | eff eff =>
      iapply (wp_bubble_eff (Ki := .forkDetachedCtx fnName before after) rfl) $$ Hw

/-- Left-to-right argument-evaluation WP combinator for `Expr.forkChan`. -/
def ForkChanArgsWP (a_chan : Addr) (fnName : FunName) (Φ : RtVal → IProp GF) :
    List PLVal → List Expr → IProp GF
  | before, [] =>
      iprop(WP (Expr.forkChan (.val (.val [.ptr a_chan])) fnName (EctxItem.valExprs before)) @ s; E {{ Φ }})
  | before, e :: after =>
      iprop(WP e @ s; E {{ w,
        match w with
        | .val v => ForkChanArgsWP a_chan fnName Φ (before ++ [v]) after
        | .eff eff => ▷ Φ (.eff eff) }})

/-- Evaluate `args` left-to-right for `Expr.forkChan`, bubbling any effectful argument. -/
theorem wp_fork_chan_eval (a_chan : Addr) (fnName : FunName) :
    ∀ (after : List Expr) (before : List PLVal),
      ForkChanArgsWP (s := s) (E := E) a_chan fnName Φ before after ⊢
        WP (Expr.forkChan (.val (.val [.ptr a_chan])) fnName (EctxItem.valExprs before ++ after)) @ s; E {{ Φ }} := by
  intro after
  induction after with
  | nil =>
    intro before
    simp only [ForkChanArgsWP, List.append_nil]
    exact .rfl
  | cons e after ih =>
    intro before
    dsimp only [ForkChanArgsWP]
    iintro H
    rw [← show (EctxItem.forkChanArgCtx [.ptr a_chan] fnName before after).fillItem e =
        Expr.forkChan (.val (.val [.ptr a_chan])) fnName (EctxItem.valExprs before ++ e :: after) from rfl]
    iapply (wp_bind_fillItem (.forkChanArgCtx [.ptr a_chan] fnName before after))
    iapply wp_wand $$ H
    iintro %w Hw
    cases w with
    | val v =>
      dsimp only [EctxItem.fillItem]
      have heq : EctxItem.valExprs before ++ Expr.val (.val v) :: after =
          EctxItem.valExprs (before ++ [v]) ++ after := by
        simp [EctxItem.valExprs_append, EctxItem.valExprs_cons, EctxItem.valExprs_nil]
      rw [heq]
      iapply ih
      iexact Hw
    | eff eff =>
      iapply (wp_bubble_eff (Ki := .forkChanArgCtx [.ptr a_chan] fnName before after) rfl) $$ Hw

/-- Evaluate `e_chan` and then `args` left-to-right for `Expr.forkChan`. -/
theorem wp_fork_chan_bind {e_chan : Expr} {fnName : FunName} {args : List Expr} :
    WP e_chan @ s; E {{ w,
      match w with
      | .val [.ptr a_chan] =>
          ForkChanArgsWP (s := s) (E := E) a_chan fnName Φ [] args
      | .val _ => iprop(False)
      | .eff eff => ▷ Φ (.eff eff) }} ⊢
      WP (Expr.forkChan e_chan fnName args) @ s; E {{ Φ }} := by
  iintro Hchan
  rw [← show (EctxItem.forkChanChanCtx fnName args).fillItem e_chan =
      Expr.forkChan e_chan fnName args from rfl]
  iapply (wp_bind_fillItem (.forkChanChanCtx fnName args))
  iapply wp_wand $$ Hchan
  iintro %w Hw
  cases w with
  | val v =>
    cases v with
    | nil => iexfalso; iexact Hw
    | cons c rest =>
      cases c with
      | lit _ | bot => iexfalso; iexact Hw
      | ptr a_chan =>
        cases rest with
        | nil =>
          dsimp only [EctxItem.fillItem]
          have h_eval : ForkChanArgsWP (s := s) (E := E) a_chan fnName Φ [] args ⊢
              WP (Expr.forkChan (.val (.val [.ptr a_chan])) fnName args) @ s; E {{ Φ }} :=
            wp_fork_chan_eval a_chan fnName args []
          iapply h_eval
          iexact Hw
        | cons _ _ => iexfalso; iexact Hw
  | eff eff =>
    iapply (wp_bubble_eff (Ki := .forkChanChanCtx fnName args) rfl) $$ Hw

/-- Bind rule for `Expr.threadRoot a_chan e` (`TWP`). -/
theorem twp_threadRoot_bind {a_chan : Addr} {e : Expr} :
    WP e @ s; E [{ w, WP (Expr.threadRoot a_chan (.val w)) @ s; E [{ Φ }] }] ⊢
      WP (Expr.threadRoot a_chan e) @ s; E [{ Φ }] :=
  twp_bind_fillItem (.threadRootCtx a_chan) e

/-- Bind rule for `Expr.threadRoot a_chan e` (`WP`). -/
theorem wp_threadRoot_bind {a_chan : Addr} {e : Expr} :
    WP e @ s; E {{ w, WP (Expr.threadRoot a_chan (.val w)) @ s; E {{ Φ }} }} ⊢
      WP (Expr.threadRoot a_chan e) @ s; E {{ Φ }} :=
  wp_bind_fillItem (.threadRootCtx a_chan) e

/-- `threadRoot` on a normal return value `.val vs_ret` (`TWP`). -/
theorem twp_threadRoot_val {a_chan : Addr} {vs_ret : PLVal} :
    WP (if vs_ret.isEmpty then
          Expr.atomicStore (.val (.val [.ptr a_chan])) (.val (.val [.lit (.int 1)]))
        else
          Expr.seq
            (Expr.store (.val (.val [.ptr (a_chan.shift 1)])) (.val (.val vs_ret)))
            (Expr.atomicStore (.val (.val [.ptr a_chan])) (.val (.val [.lit (.int 1)]))))
      @ s; E [{ Φ }] ⊢
      WP (Expr.threadRoot a_chan (.val (.val vs_ret))) @ s; E [{ Φ }] :=
  twp_pure_step trivial

/-- `threadRoot` on a normal return value `.val vs_ret` (`WP`). -/
theorem wp_threadRoot_val {a_chan : Addr} {vs_ret : PLVal} :
    ▷ WP (if vs_ret.isEmpty then
          Expr.atomicStore (.val (.val [.ptr a_chan])) (.val (.val [.lit (.int 1)]))
        else
          Expr.seq
            (Expr.store (.val (.val [.ptr (a_chan.shift 1)])) (.val (.val vs_ret)))
            (Expr.atomicStore (.val (.val [.ptr a_chan])) (.val (.val [.lit (.int 1)]))))
      @ s; E {{ Φ }} ⊢
      WP (Expr.threadRoot a_chan (.val (.val vs_ret))) @ s; E {{ Φ }} :=
  wp_pure_step trivial

/-- `threadRoot` on `.eff .panic` (`TWP`). -/
theorem twp_threadRoot_panic {a_chan : Addr} :
    WP (Expr.atomicStore (.val (.val [.ptr a_chan])) (.val (.val [.lit (.int (-1))])))
      @ s; E [{ Φ }] ⊢
      WP (Expr.threadRoot a_chan (.val (.eff .panic))) @ s; E [{ Φ }] :=
  twp_pure_step trivial

/-- `threadRoot` on `.eff .panic` (`WP`). -/
theorem wp_threadRoot_panic {a_chan : Addr} :
    ▷ WP (Expr.atomicStore (.val (.val [.ptr a_chan])) (.val (.val [.lit (.int (-1))])))
      @ s; E {{ Φ }} ⊢
      WP (Expr.threadRoot a_chan (.val (.eff .panic))) @ s; E {{ Φ }} :=
  wp_pure_step trivial

/-- `threadRoot` on `.eff .abort` (`TWP`): bubbles `.eff .abort` without writing to `a_chan`. -/
theorem twp_threadRoot_abort {a_chan : Addr} :
    Φ (.eff .abort) ⊢
      WP (Expr.threadRoot a_chan (.val (.eff .abort))) @ s; E [{ Φ }] :=
  twp_val.trans (twp_pure_step trivial)

/-- `threadRoot` on `.eff .abort` (`WP`): bubbles `.eff .abort` without writing to `a_chan`. -/
theorem wp_threadRoot_abort {a_chan : Addr} :
    ▷ Φ (.eff .abort) ⊢
      WP (Expr.threadRoot a_chan (.val (.eff .abort))) @ s; E {{ Φ }} :=
  (later_mono wp_val).trans (wp_pure_step trivial)

end ForkRules

/-! ## Section 7: Adequacy & Connection to Big-Step `PL.StepEvalStmt` -/

section Adequacy

end Adequacy

end LeanDev.PL.Iris
