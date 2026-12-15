/-
  Standalone Milestone Tests for `LeanDev.ITree` and `LeanDev.ITree.Iris`
  (`LeanDev/ITree/Tests.lean`).
-/
import LeanDev.ITree

namespace LeanDev.ITree.Tests

open LeanDev.ITree
open LeanDev.ITree.Iris
open _root_.Iris _root_.Iris.Std _root_.Iris.BI _root_.Iris.ProofMode

section MilestoneTests

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]

/-! ## 1. Pure `do`-block computation verified with `wpPure` -/

private def pureProg : ITree (BaseE ⊕ₑ EmptyE) Int := do
  let x ← pure (20 : Int)
  let y ← pure (x + 1)
  let z ← if y > 10 then pure (y * 2) else pure 0
  return z

theorem pureProg_wpPure :
    ⊢@{IProp GF} wpPure ⊤ pureProg (fun r => iprop(⌜r = 42⌝)) := by
  dsimp only [pureProg]
  wp_pures
  simp only [show (20 + 1 : Int) > 10 by decide, ↓reduceIte]
  wp_pures

example :
    ⊢@{IProp GF} ITREE_WP (do let x ← pure (20 : Int); let y ← pure (x + 1); return (y + y))
      {{ r, ⌜r = 42⌝ }} := by
  wp_pures

example (P : IProp GF) :
    iprop((|={⊤}=> P) ⊢ ITREE_WP pureProg {{ r, P ∗ ⌜r = 42⌝ }}) := by
  iintro HP
  dsimp only [pureProg]
  wp_pures
  simp only [show (20 + 1 : Int) > 10 by decide, ↓reduceIte]
  wp_pures
  imod HP
  imodintro
  iframe HP
  ipureintro
  rfl

/-! ## 2. Infinite loop `ITree.spin` verified via `iloeb` -/

theorem spin_wpPure :
    ⊢@{IProp GF} wpPure ⊤ (ITree.spin : ITree (BaseE ⊕ₑ EmptyE) Unit) (fun _ => iprop(False)) := by
  istart
  iloeb as IH
  rw (occs := [2]) [ITree.spin_unfold]
  wp_step_later
  iexact IH

/-! ## 3. Terminating sum loop using `ITree.loop` verified via `wp_loop_invariant` -/

private def sumBody (p : Nat × Int) : ITree (BaseE ⊕ₑ EmptyE) ((Nat × Int) ⊕ Int) :=
  if p.1 = 0 then
    pure (.inr p.2)
  else
    pure (.inl (p.1 - 1, p.2 + Int.ofNat p.1))

private def sumLoop (n : Nat) : ITree (BaseE ⊕ₑ EmptyE) Int :=
  ITree.loop sumBody (n, 0)

private theorem sumStep_zero {acc : Int} {n : Nat}
    (hp : 2 * acc + Int.ofNat 0 * (Int.ofNat 0 + 1) = Int.ofNat n * (Int.ofNat n + 1)) :
    2 * acc = Int.ofNat n * (Int.ofNat n + 1) := by
  simpa using hp

private theorem sumStep_succ {acc : Int} {k n : Nat} (hk : 1 ≤ k)
    (hp : 2 * acc + Int.ofNat k * (Int.ofNat k + 1) = Int.ofNat n * (Int.ofNat n + 1)) :
    2 * (acc + Int.ofNat k) + Int.ofNat (k - 1) * (Int.ofNat (k - 1) + 1) =
      Int.ofNat n * (Int.ofNat n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  simp only [Nat.add_sub_cancel_left]
  have hof : Int.ofNat (1 + m) = 1 + Int.ofNat m := rfl
  rw [hof] at hp ⊢
  simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one] at hp ⊢
  omega

theorem sumLoop_wpPure (n : Nat) :
    ⊢@{IProp GF} wpPure ⊤ (sumLoop n)
      (fun res => iprop(⌜2 * res = Int.ofNat n * (Int.ofNat n + 1)⌝)) := by
  dsimp only [sumLoop]
  let I : (Nat × Int) → IProp GF := fun p =>
    iprop(⌜2 * p.2 + Int.ofNat p.1 * (Int.ofNat p.1 + 1) =
          Int.ofNat n * (Int.ofNat n + 1)⌝)
  iapply (wp_loop_invariant (MSpecs := MagicSpecs.empty) (M := ⊤) I sumBody (n, 0))
  · iintro !> %p %Hp
    dsimp only [sumBody]
    by_cases h0 : p.1 = 0
    · simp only [h0, ↓reduceIte]
      wp_pures
      imodintro
      ipureintro
      rw [h0] at Hp
      exact sumStep_zero Hp
    · simp only [h0, ↓reduceIte]
      wp_pures
      imodintro
      inext
      ipureintro
      exact sumStep_succ (Nat.pos_of_ne_zero h0) Hp
  · dsimp only [I]
    ipureintro
    simp

/-! ## 4. `ITree.ub` inside `do`-block collapses to `|={⊤}=> False` -/

theorem ub_do_wpPure (Φ : Int → IProp GF) :
    wpPure ⊤ (do let _ ← (ITree.ub : ITree (BaseE ⊕ₑ EmptyE) Int); return 1) Φ =
      iprop(|={⊤}=> False) := by
  wp_pures

/-! ## 5. Custom Effect `CounterE` with `MagicSpecs.ofHoareAll` -/

private inductive CounterE.I : Type where
  | get
  | set (v : Int)

private abbrev CounterE : Effect.{0} where
  I := CounterE.I
  O
    | .get => Int
    | .set _ => Unit

private def counterTbl (ownCounter : Int → IProp GF) :
    ∀ i : CounterE.I, HoareMagicSpec GF CounterE i
  | .get =>
    { Idx := Int
      Pre := fun n => ownCounter n
      Post := fun n res => iprop(ownCounter n ∗ ⌜res = n⌝) }
  | .set v =>
    { Idx := Int
      Pre := fun nOld => ownCounter nOld
      Post := fun _ _ => ownCounter v }

private def counterSpecs (ownCounter : Int → IProp GF) : MagicSpecs GF CounterE :=
  MagicSpecs.ofHoareAll (counterTbl ownCounter)

private def bumpCounter : ITree (BaseE ⊕ₑ CounterE) Int := do
  let x : Int ← ITree.trigger (E₁ := CounterE) CounterE.I.get
  ITree.trigger (E₁ := CounterE) (CounterE.I.set (x + 1))
  return x

theorem bumpCounter_wp (ownCounter : Int → IProp GF) (n : Int) :
    ownCounter n ⊢
      ITREE_WP[counterSpecs ownCounter] bumpCounter
        {{ res, ownCounter (n + 1) ∗ ⌜res = n⌝ }} := by
  iintro Hc
  dsimp only [bumpCounter, counterSpecs]
  wp_bind
  iapply (wp_wand (Φ₁ := fun res => iprop(ownCounter n ∗ ⌜res = n⌝))) $$ [] [Hc]
  · iintro %x ⟨Hc, %hx⟩
    cases hx
    wp_bind
    iapply (wp_wand (Φ₁ := fun _ => ownCounter (n + 1))) $$ [] [Hc]
    · iintro %_ Hc
      wp_pures
      imodintro
      iframe Hc
    · iapply (wp_hoareAll_trigger (counterTbl ownCounter) (CounterE.I.set (n + 1)) n)
      dsimp only [counterTbl]
      isplitl [Hc]
      · iexact Hc
      · iintro %_ Hpost; imodintro; iexact Hpost
  · iapply (wp_hoareAll_trigger (counterTbl ownCounter) CounterE.I.get n)
    dsimp only [counterTbl]
    isplitl [Hc]
    · iexact Hc
    · iintro %r Hpost; imodintro; iexact Hpost

/-! ## 6. `wpM`, `wp_mask_mono`, and `ITree.mrec` (`CallE`) Checks -/

example [HasMagicSpecs GF CounterE] (M : CoPset) (P R : IProp GF) :
    iprop((|={M}=> P) ∗ (|==> R) ⊢
      wpM M (ITree.ret (42 : Int) : ITree (BaseE ⊕ₑ CounterE) Int)
        (fun r => iprop(P ∗ R ∗ ⌜r = 42⌝))) := by
  iintro ⟨HP, HR⟩
  imod HP
  imod HR
  wp_pures
  imodintro
  iframe HP HR

example (M : CoPset) :
    ⊢@{IProp GF} wpPure M pureProg (fun r => iprop(⌜r = 42⌝)) := by
  have h0 : ⊢@{IProp GF} wpPure ∅ pureProg (fun r => iprop(⌜r = 42⌝)) := by
    dsimp only [pureProg]
    wp_pures
    simp only [show (20 + 1 : Int) > 10 by decide, ↓reduceIte]
    wp_pures
  exact h0.trans (wp_mask_mono LawfulSet.empty_subset)

private def sumRecBody : Unit → (Nat × Int) →
    ITree (CallE Unit (fun _ => Nat × Int) (fun _ => Int) ⊕ₑ (BaseE ⊕ₑ EmptyE)) Int
  | (), p =>
    if p.1 = 0 then
      pure p.2
    else
      ITree.call () (p.1 - 1, p.2 + Int.ofNat p.1)

theorem sumRec_wpPure (n : Nat) :
    ⊢@{IProp GF} wpPure ⊤ (ITree.mrec sumRecBody (ITree.call () (n, 0)))
      (fun res => iprop(⌜2 * res = Int.ofNat n * (Int.ofNat n + 1)⌝)) := by
  istart
  have hgen :
      ⊢@{IProp GF} ∀ (p : Nat × Int),
        ⌜2 * p.2 + Int.ofNat p.1 * (Int.ofNat p.1 + 1) =
          Int.ofNat n * (Int.ofNat n + 1)⌝ -∗
        wpPure ⊤ (ITree.mrec sumRecBody (ITree.call () p))
          (fun res => iprop(⌜2 * res = Int.ofNat n * (Int.ofNat n + 1)⌝)) := by
    iintro %p %Hp
    iloeb as IH generalizing %p %Hp
    wp_mrec
    imodintro
    inext
    dsimp only [sumRecBody]
    by_cases h0 : p.1 = 0
    · simp only [h0, ↓reduceIte]
      wp_pures
      imodintro
      ipureintro
      rw [h0] at Hp
      exact sumStep_zero Hp
    · simp only [h0, ↓reduceIte]
      wp_pures
      iapply IH $$ %(p.1 - 1, p.2 + Int.ofNat p.1)
      ipureintro
      exact sumStep_succ (Nat.pos_of_ne_zero h0) Hp
  iapply hgen $$ %(n, 0)
  ipureintro; simp

/-! ## 7. `BaseE` 3-Tag Failure Effects (`unwind`, `abort`, `ub`), `FailPost`, & `catchUnwind` -/

example : UbE -< (BaseE ⊕ₑ CounterE) := inferInstance
example : AbortE -< (BaseE ⊕ₑ CounterE) := inferInstance
example : UnwindE -< (BaseE ⊕ₑ CounterE) := inferInstance

theorem translate_and_mrec_failure_simp
    (D : Unit → Nat → ITree (CallE Unit (fun _ => Nat) (fun _ => Int) ⊕ₑ (BaseE ⊕ₑ CounterE)) Int) :
    ITree.mrec D ITree.unwind = (ITree.unwind : ITree (BaseE ⊕ₑ CounterE) Int) ∧
    ITree.mrec D ITree.abort = (ITree.abort : ITree (BaseE ⊕ₑ CounterE) Int) ∧
    ITree.mrec D ITree.ub = (ITree.ub : ITree (BaseE ⊕ₑ CounterE) Int) ∧
    ITree.translate (inferInstance : (BaseE ⊕ₑ EmptyE) -< (BaseE ⊕ₑ CounterE))
      (ITree.unwind : ITree (BaseE ⊕ₑ EmptyE) Int) = ITree.unwind ∧
    ITree.translate (inferInstance : (BaseE ⊕ₑ EmptyE) -< (BaseE ⊕ₑ CounterE))
      (ITree.abort : ITree (BaseE ⊕ₑ EmptyE) Int) = ITree.abort ∧
    ITree.translate (inferInstance : (BaseE ⊕ₑ EmptyE) -< (BaseE ⊕ₑ CounterE))
      (ITree.ub : ITree (BaseE ⊕ₑ EmptyE) Int) = ITree.ub := by
  simp

/-- `ITree.unwind` inside a `do`-block is caught by `ITree.catchUnwind` as `.inr ()`. -/
theorem unwind_caught_by_catchUnwind :
    ⊢@{IProp GF} wpPure ⊤
      (do
        let res ← (do
          let _ ← (ITree.unwind : ITree (BaseE ⊕ₑ EmptyE) Int)
          return (99 : Int)).catchUnwind
        match res with
        | .inl v => return v
        | .inr () => return 42)
      (fun r => iprop(⌜r = 42⌝)) := by
  wp_pures

/-- `ITree.abort` bypasses `ITree.catchUnwind`: under strict `wpPure` (`Φ_abort = False`) it
    collapses to `|={⊤}=> False`, while under `FailPost.allowAbort` (`Φ_abort = True`) it holds. -/
theorem abort_bypasses_catchUnwind_strict (Φ : (Int ⊕ Unit) → IProp GF) :
    wpPure ⊤
      (do
        let _ ← (ITree.abort : ITree (BaseE ⊕ₑ EmptyE) Int)
        return (1 : Int)).catchUnwind Φ =
      iprop(|={⊤}=> False) := by
  wp_pures

theorem abort_bypasses_catchUnwind_allowed :
    ⊢@{IProp GF} wpPureWithFail ⊤ (FailPost.allowAbort iprop(False))
      (do
        let _ ← (ITree.abort : ITree (BaseE ⊕ₑ EmptyE) Int)
        return (1 : Int)).catchUnwind
      (fun _ => iprop(False)) := by
  wp_pures

/-- `ITree.ub` bypasses `ITree.catchUnwind` and collapses to `|={⊤}=> False` even under
    `FailPost.allowAll`. -/
theorem ub_bypasses_catchUnwind_even_allowAll (Φ : (Int ⊕ Unit) → IProp GF) :
    wpPureWithFail ⊤ FailPost.allowAll
      (do
        let _ ← (ITree.ub : ITree (BaseE ⊕ₑ EmptyE) Int)
        return (1 : Int)).catchUnwind Φ =
      iprop(|={⊤}=> False) := by
  wp_pures

/-- Stateful `CounterE` program that mutates state and conditionally unwinds. -/
private def bumpThenMaybeUnwind (shouldUnwind : Bool) : ITree (BaseE ⊕ₑ CounterE) Int := do
  let x : Int ← ITree.trigger (E₁ := CounterE) CounterE.I.get
  ITree.trigger (E₁ := CounterE) (CounterE.I.set (x + 10))
  if shouldUnwind then
    ITree.unwind
  else
    return (x + 10)

/-- End-to-end verification using `wpWithAbort_catchUnwind_eq` (`wp_catchUnwind_eq`):
    `catchUnwind` catches the unwind after `CounterE.I.set (x + 10)`, preserving the mutated
    counter `n + 10` across the unwind boundary! -/
theorem bumpThenMaybeUnwind_catchUnwind_wp
    (ownCounter : Int → IProp GF) (n : Int) (shouldUnwind : Bool) :
    ownCounter n ⊢
      wp (counterSpecs ownCounter) ⊤ (bumpThenMaybeUnwind shouldUnwind).catchUnwind
        (fun
          | .inl r => iprop(ownCounter (n + 10) ∗ ⌜shouldUnwind = false ∧ r = n + 10⌝)
          | .inr () => iprop(ownCounter (n + 10) ∗ ⌜shouldUnwind = true⌝)) := by
  iintro Hc
  rw [wp_catchUnwind_eq]
  dsimp only [bumpThenMaybeUnwind, counterSpecs]
  wp_bind
  iapply (wpWith_wand (Φ₁ := fun x => iprop(ownCounter n ∗ ⌜x = n⌝))) $$ [] [Hc]
  · iintro %x ⟨Hc, %hx⟩
    subst x
    wp_bind
    iapply (wpWith_wand (Φ₁ := fun _ => ownCounter (n + 10))) $$ [] [Hc]
    · iintro %_ Hc
      cases shouldUnwind with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        wp_pures
        imodintro
        iframe Hc
        ipureintro
        trivial
      | true =>
        simp only [↓reduceIte]
        wp_pures
        imodintro
        iframe Hc
    · iapply (wpWith_hoareAll_trigger (counterTbl ownCounter) (CounterE.I.set (n + 10)) n)
      dsimp only [counterTbl]
      isplitl [Hc]
      · iexact Hc
      · iintro %_ Hpost; imodintro; iexact Hpost
  · iapply (wpWith_hoareAll_trigger (counterTbl ownCounter) CounterE.I.get n)
    dsimp only [counterTbl]
    isplitl [Hc]
    · iexact Hc
    · iintro %r Hpost; imodintro; iexact Hpost

/-- ProofMode modal elimination, framing, and `wpMWithFail_catchUnwind_eq` check on `wpMWithFail`. -/
example [HasMagicSpecs GF CounterE] (M : CoPset) (Φ_fail : FailPost GF) (P Q : IProp GF) :
    iprop((|={M}=> P) ∗ Q ⊢
      wpMWithFail M Φ_fail
        (ITree.unwind : ITree (BaseE ⊕ₑ CounterE) Int).catchUnwind
        (fun
          | .inl _ => iprop(False)
          | .inr () => iprop(P ∗ Q))) := by
  iintro ⟨HP, HQ⟩
  imod HP
  rw [wpMWithFail_catchUnwind_eq]
  wp_pures
  imodintro
  iframe HP HQ

end MilestoneTests

example : InvGpreS InvGF := inferInstance

end LeanDev.ITree.Tests
