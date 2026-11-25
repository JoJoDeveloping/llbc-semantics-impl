/-
  Instantiation of `Iris.ProgramLogic.EctxItemLanguage` for `PL.Iris`,
  and Definitions of `Step`, `Steps`, and `SmallStepDiverges`.
-/
import LeanDev.PL.Iris.Semantics
import Iris.ProgramLogic.EctxiLanguage

namespace LeanDev.PL.Iris

open Iris.ProgramLogic
open Iris.ProgramLogic.Language.Notation
open Iris.ProgramLogic.EctxLanguage.Notation

/-! ## `EctxItemLanguage` Axioms and Instantiation -/

namespace EctxItem

/-- Helper lemma: in `valExprs before ++ e :: after`, if `e` is not of the form `.val (.val _)`,
    the decomposition `(before, e, after)` is unique. -/
theorem valExprs_append_cons_eq_of_not_normalVal
    {before₁ before₂ : List PLVal} {e₁ e₂ : Expr} {after₁ after₂ : List Expr}
    (h₁ : ∀ v : PLVal, e₁ ≠ .val (.val v))
    (h₂ : ∀ v : PLVal, e₂ ≠ .val (.val v))
    (heq : valExprs before₁ ++ e₁ :: after₁ = valExprs before₂ ++ e₂ :: after₂) :
    before₁ = before₂ ∧ e₁ = e₂ ∧ after₁ = after₂ := by
  induction before₁ generalizing before₂ with
  | nil =>
    cases before₂ with
    | nil =>
      simp only [valExprs_nil, List.nil_append, List.cons.injEq] at heq
      exact ⟨rfl, heq.1, heq.2⟩
    | cons v₂ before₂ =>
      simp only [valExprs_nil, valExprs_cons, List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact False.elim (h₁ v₂ heq.1)
  | cons v₁ before₁ ih =>
    cases before₂ with
    | nil =>
      simp only [valExprs_nil, valExprs_cons, List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact False.elim (h₂ v₁ heq.1.symm)
    | cons v₂ before₂ =>
      simp only [valExprs_cons, List.cons_append, List.cons.injEq, Expr.val.injEq, RtVal.val.injEq] at heq
      obtain ⟨hb, he, ha⟩ := ih heq.2
      rw [heq.1, hb]
      exact ⟨rfl, he, ha⟩

/-- `valExprs vs` never equals `valExprs before ++ e :: after` when `e` is not a normal value `.val (.val _)`. -/
theorem valExprs_ne_append_not_normalVal
    {vs before : List PLVal} {e : Expr} {after : List Expr}
    (he : ∀ v : PLVal, e ≠ .val (.val v)) :
    valExprs vs ≠ valExprs before ++ e :: after := by
  induction before generalizing vs with
  | nil =>
    cases vs with
    | nil => simp [valExprs]
    | cons v vs =>
      simp only [valExprs_nil, valExprs_cons, List.nil_append, ne_eq, List.cons.injEq, not_and]
      intro h; exact False.elim (he v h.symm)
  | cons v₀ before ih =>
    cases vs with
    | nil => simp [valExprs]
    | cons v vs =>
      simp only [valExprs_cons, List.cons_append, ne_eq, List.cons.injEq, not_and]
      intro _ hrest; exact ih hrest

/-- Plugging an effectful value `.val (.eff eff)` into `fillItem` is jointly injective in `(Ki, eff)`. -/
theorem fillItem_eff_inj {Ki₁ Ki₂ : EctxItem} {eff₁ eff₂ : Effect}
    (h : Ki₁.fillItem (.val (.eff eff₁)) = Ki₂.fillItem (.val (.eff eff₂))) :
    Ki₁ = Ki₂ ∧ eff₁ = eff₂ := by
  cases Ki₁ <;> cases Ki₂ <;> simp [fillItem] at h
  all_goals try (rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩)
  all_goals try (rcases h with ⟨rfl, ⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl⟩)
  all_goals try (rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl⟩)
  all_goals try (rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩)
  all_goals try (rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩)
  all_goals try (subst h; exact ⟨rfl, rfl⟩)
  case callArg.callArg fnName₁ before₁ after₁ fnName₂ before₂ after₂ =>
    rcases h with ⟨rfl, hlist⟩
    obtain ⟨hb, heff, ha⟩ := valExprs_append_cons_eq_of_not_normalVal
      (fun _ h => by injection h with h'; injection h')
      (fun _ h => by injection h with h'; injection h')
      hlist
    subst hb; subst ha
    injection heff with heff'
    injection heff' with h_eff
    subst h_eff
    exact ⟨rfl, rfl⟩
  case forkDetachedCtx.forkDetachedCtx fnName₁ before₁ after₁ fnName₂ before₂ after₂ =>
    rcases h with ⟨rfl, hlist⟩
    obtain ⟨hb, heff, ha⟩ := valExprs_append_cons_eq_of_not_normalVal
      (fun _ h => by injection h with h'; injection h')
      (fun _ h => by injection h with h'; injection h')
      hlist
    subst hb; subst ha
    injection heff with heff'
    injection heff' with h_eff
    subst h_eff
    exact ⟨rfl, rfl⟩
  case forkChanArgCtx.forkChanArgCtx v_chan₁ fnName₁ before₁ after₁ v_chan₂ fnName₂ before₂ after₂ =>
    rcases h with ⟨rfl, rfl, hlist⟩
    obtain ⟨hb, heff, ha⟩ := valExprs_append_cons_eq_of_not_normalVal
      (fun _ h => by injection h with h'; injection h')
      (fun _ h => by injection h with h'; injection h')
      hlist
    subst hb; subst ha
    injection heff with heff'
    injection heff' with h_eff
    subst h_eff
    exact ⟨rfl, rfl⟩

/-- A non-value plugged into any `Ki₁` can never equal an effectful value plugged into `Ki₂`. -/
theorem fillItem_no_val_ne_fillItem_eff {Ki₁ Ki₂ : EctxItem} {e : Expr} {eff : Effect}
    (he : toVal e = (none : Option RtVal)) :
    Ki₁.fillItem e ≠ Ki₂.fillItem (.val (.eff eff)) := by
  intro h
  have hnot_val : ∀ v : RtVal, e ≠ .val v := by
    rintro v rfl; simp at he
  cases Ki₁ <;> cases Ki₂ <;> simp [fillItem] at h
  all_goals try exact hnot_val _ h
  all_goals try exact hnot_val _ h.1
  all_goals try exact hnot_val _ h.2
  all_goals try exact hnot_val _ h.2.1
  all_goals try exact hnot_val _ h.2.2
  all_goals try exact hnot_val _ h.2.2.2
  case callArg.callArg fnName₁ before₁ after₁ fnName₂ before₂ after₂ =>
    obtain ⟨_, heq, _⟩ := valExprs_append_cons_eq_of_not_normalVal
      (fun v => hnot_val (.val v))
      (fun _ h => by injection h with h'; injection h')
      h.2
    exact hnot_val _ heq
  case forkDetachedCtx.forkDetachedCtx fnName₁ before₁ after₁ fnName₂ before₂ after₂ =>
    obtain ⟨_, heq, _⟩ := valExprs_append_cons_eq_of_not_normalVal
      (fun v => hnot_val (.val v))
      (fun _ h => by injection h with h'; injection h')
      h.2
    exact hnot_val _ heq
  case forkChanArgCtx.forkChanArgCtx v_chan₁ fnName₁ before₁ after₁ v_chan₂ fnName₂ before₂ after₂ =>
    obtain ⟨_, heq, _⟩ := valExprs_append_cons_eq_of_not_normalVal
      (fun v => hnot_val (.val v))
      (fun _ h => by injection h with h'; injection h')
      h.2.2
    exact hnot_val _ heq

/-- `fillItem Ki` is injective for every `Ki : EctxItem`. -/
theorem fillItem_inj {Ki : EctxItem} : Function.Injective (fillItem Ki) := by
  intro e₁ e₂ h
  cases Ki <;> simp [fillItem] at h
  all_goals exact h

/-- `fillItem Ki e` is never a value. -/
@[simp]
theorem toVal_fillItem (Ki : EctxItem) (e : Expr) :
    (toVal (Ki.fillItem e) : Option RtVal) = none := by
  cases Ki <;> rfl

theorem fillItem_val (e : Expr) (Ki : EctxItem) :
    (toVal (Ki.fillItem e)).isSome → (toVal e).isSome := by
  simp [toVal_fillItem]

/-- If `toVal e₁ = none` and `toVal e₂ = none`, `Ki₁.fillItem e₁ = Ki₂.fillItem e₂` implies `Ki₁ = Ki₂`. -/
theorem fillItem_no_val_inj {e₁ e₂ : Expr} (Ki₁ Ki₂ : EctxItem)
    (he₁ : toVal e₁ = (none : Option RtVal))
    (he₂ : toVal e₂ = (none : Option RtVal))
    (h : Ki₁.fillItem e₁ = Ki₂.fillItem e₂) :
    Ki₁ = Ki₂ := by
  have hnot₁ : ∀ v : RtVal, e₁ ≠ .val v := by rintro v rfl; simp at he₁
  have hnot₂ : ∀ v : RtVal, e₂ ≠ .val v := by rintro v rfl; simp at he₂
  cases Ki₁ <;> cases Ki₂ <;> simp [fillItem] at h
  all_goals try rfl
  all_goals try (subst h; rfl)
  all_goals try (rcases h with ⟨rfl, rfl, rfl, _⟩; rfl)
  all_goals try (rcases h with ⟨rfl, rfl, rfl⟩; rfl)
  all_goals try (rcases h with ⟨rfl, rfl⟩; rfl)
  all_goals try exact False.elim (hnot₁ _ h.1)
  all_goals try exact False.elim (hnot₂ _ h.1.symm)
  all_goals try exact False.elim (hnot₁ _ h.2.1)
  all_goals try exact False.elim (hnot₂ _ h.2.1.symm)
  all_goals try exact False.elim (hnot₁ _ h.2)
  all_goals try exact False.elim (hnot₂ _ h.2.symm)
  case callArg.callArg fnName₁ before₁ after₁ fnName₂ before₂ after₂ =>
    rcases h with ⟨rfl, hlist⟩
    obtain ⟨rfl, _, rfl⟩ := valExprs_append_cons_eq_of_not_normalVal
      (fun v => hnot₁ (.val v))
      (fun v => hnot₂ (.val v))
      hlist
    rfl
  case forkDetachedCtx.forkDetachedCtx fnName₁ before₁ after₁ fnName₂ before₂ after₂ =>
    rcases h with ⟨rfl, hlist⟩
    obtain ⟨rfl, _, rfl⟩ := valExprs_append_cons_eq_of_not_normalVal
      (fun v => hnot₁ (.val v))
      (fun v => hnot₂ (.val v))
      hlist
    rfl
  case forkChanArgCtx.forkChanArgCtx v_chan₁ fnName₁ before₁ after₁ v_chan₂ fnName₂ before₂ after₂ =>
    rcases h with ⟨rfl, rfl, hlist⟩
    obtain ⟨rfl, _, rfl⟩ := valExprs_append_cons_eq_of_not_normalVal
      (fun v => hnot₁ (.val v))
      (fun v => hnot₂ (.val v))
      hlist
    rfl

end EctxItem

namespace HeadStep

/-- Values cannot take a `HeadStep`. -/
theorem val_stuck {e : Expr} {σ : RtState} {obs : List Unit} {e' : Expr} {σ' : RtState} {efs : List Expr}
    (h : HeadStep e σ obs e' σ' efs) :
    toVal e = (none : Option RtVal) := by
  cases h with
  | bubbleEff _ he =>
    subst he
    exact EctxItem.toVal_fillItem _ _
  | _ => rfl

/-- If `Ki.fillItem e` takes a `HeadStep`, then `e` must already be a value (`(toVal e).isSome`). -/
theorem base_ctx_step_val {Ki : EctxItem} {e : Expr} {σ : RtState} {obs : List Unit}
    {e' : Expr} {σ' : RtState} {efs : List Expr}
    (h : HeadStep (Ki.fillItem e) σ obs e' σ' efs) :
    (toVal e).isSome = true := by
  cases hval : toVal e with
  | some _ => rfl
  | none =>
    exfalso
    have hnot_val : ∀ v : RtVal, e ≠ .val v := by rintro v rfl; simp at hval
    generalize htarget : Ki.fillItem e = target at h
    cases h with
    | bubbleEff _ he =>
      exact EctxItem.fillItem_no_val_ne_fillItem_eff hval (htarget.trans he)
    | callS hargs _ _ =>
      cases Ki <;> simp [EctxItem.fillItem] at htarget
      exact EctxItem.valExprs_ne_append_not_normalVal
        (fun v => hnot_val (.val v)) (hargs.symm.trans htarget.2.symm)
    | forkDetachedS hargs =>
      cases Ki <;> simp [EctxItem.fillItem] at htarget
      exact EctxItem.valExprs_ne_append_not_normalVal
        (fun v => hnot_val (.val v)) (hargs.symm.trans htarget.2.symm)
    | forkChanS hargs =>
      cases Ki <;> simp [EctxItem.fillItem] at htarget
      · exact hnot_val _ htarget.1
      · exact EctxItem.valExprs_ne_append_not_normalVal
          (fun v => hnot_val (.val v)) (hargs.symm.trans htarget.2.2.symm)
    | _ =>
      cases Ki <;> simp [EctxItem.fillItem] at htarget
      all_goals try exact hnot_val _ htarget
      all_goals try exact hnot_val _ htarget.1
      all_goals try exact hnot_val _ htarget.2
      all_goals try exact hnot_val _ htarget.2.1
      all_goals try exact hnot_val _ htarget.2.2
      all_goals try exact hnot_val _ htarget.2.2.2

end HeadStep

instance instPLEctxItemLanguage : EctxItemLanguage Expr EctxItem RtState Unit RtVal where
  fillItem := EctxItem.fillItem
  fillItem_inj := @EctxItem.fillItem_inj
  fillItem_val := EctxItem.fillItem_val
  fillItem_no_val_inj := EctxItem.fillItem_no_val_inj
  val_stuck := HeadStep.val_stuck
  base_ctx_step_val := HeadStep.base_ctx_step_val

/-! ## Single-Thread Reduction (`Step`), Multi-Step Reduction (`Steps`), and Divergence -/

end LeanDev.PL.Iris
