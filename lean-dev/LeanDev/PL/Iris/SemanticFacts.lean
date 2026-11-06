/-
  Metatheoretic and Semantic Facts for `PL.Iris`:
  1. Determinacy of `HeadStep`, `PrimStep`, `Step`, and `Steps`.
  2. `PureExec` and `Atomic` instances for Iris Program Logic.
  3. Context-item reduction, multi-step inversion (`Steps`), and divergence (`SmallStepDiverges`) facts.
  4. Call-frame (`allocParams`, `allocLocals`, `initCallFrame`) totality and length facts.
-/
import LeanDev.PL.Iris.Language

namespace LeanDev.PL.Iris

open Iris.ProgramLogic
open Iris.ProgramLogic.Language.Notation
open Iris.ProgramLogic.EctxLanguage.Notation

/-! ## Section 1: Determinacy of `HeadStep`, `PrimStep`, `Step`, and `Steps` -/

namespace HeadStep

/-- Every `HeadStep` preserves the immutable function environment `σ.fns`. -/
theorem fns_eq {e e' : Expr} {σ σ' : RtState} {obs : List Unit} {efs : List Expr}
    (h : HeadStep e σ obs e' σ' efs) : σ'.fns = σ.fns := by
  cases h with
  | storeS hwrite =>
    simp only [RtState.writeSlice, Option.map_eq_some_iff] at hwrite
    obtain ⟨_, _, rfl⟩ := hwrite; rfl
  | _ => rfl

/-- Every `HeadStep` produces empty observations `obs = []` and no forked threads `efs = []`. -/
theorem obs_efs_nil {e e' : Expr} {σ σ' : RtState} {obs : List Unit} {efs : List Expr}
    (h : HeadStep e σ obs e' σ' efs) : obs = [] ∧ efs = [] := by
  cases h <;> exact ⟨rfl, rfl⟩

/-- Any `HeadStep` on `Ki.fillItem (.val (.eff eff))` for a bubbling context `Ki` must be `bubbleEff`. -/
theorem step_of_bubbleCtx {Ki : EctxItem} {eff : Effect} {e e' : Expr} {σ σ' : RtState}
    {obs : List Unit} {efs : List Expr}
    (hKi : Ki.isBubbleCtx = true)
    (he : e = Ki.fillItem (.val (.eff eff)))
    (hstep : HeadStep e σ obs e' σ' efs) :
    obs = [] ∧ e' = .val (.eff eff) ∧ σ' = σ ∧ efs = [] := by
  cases hstep with
  | bubbleEff _ he₂ =>
    obtain ⟨rfl, rfl⟩ := EctxItem.fillItem_eff_inj (he.symm.trans he₂)
    exact ⟨rfl, rfl, rfl, rfl⟩
  | callS hargs _ _ =>
    cases Ki <;> simp [EctxItem.fillItem] at he
    exact False.elim (EctxItem.valExprs_ne_append_not_normalVal
      (fun _ h => by injection h with h'; injection h') (hargs.symm.trans he.2))
  | _ =>
    cases Ki <;> simp [EctxItem.fillItem, EctxItem.isBubbleCtx] at hKi he

/-- `HeadStep` is deterministic. -/
theorem deterministic {e e₁ e₂ : Expr} {σ σ₁ σ₂ : RtState}
    {obs₁ obs₂ : List Unit} {efs₁ efs₂ : List Expr}
    (h₁ : HeadStep e σ obs₁ e₁ σ₁ efs₁)
    (h₂ : HeadStep e σ obs₂ e₂ σ₂ efs₂) :
    obs₁ = obs₂ ∧ e₁ = e₂ ∧ σ₁ = σ₂ ∧ efs₁ = efs₂ := by
  have symm_conj : ∀ {a₁ a₂ : List Unit} {b₁ b₂ : Expr} {c₁ c₂ : RtState} {d₁ d₂ : List Expr},
      (a₂ = a₁ ∧ b₂ = b₁ ∧ c₂ = c₁ ∧ d₂ = d₁) →
      (a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂) :=
    fun ⟨ha, hb, hc, hd⟩ => ⟨ha.symm, hb.symm, hc.symm, hd.symm⟩
  cases h₁ with
  | bubbleEff hKi₁ he₁ =>
    exact symm_conj (step_of_bubbleCtx hKi₁ he₁ h₂)
  | projS =>
    cases h₂ with
    | projS => exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ .projS
  | derefS hread₁ =>
    cases h₂ with
    | derefS hread₂ =>
      cases Option.some.inj (hread₁.symm.trans hread₂)
      exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ (.derefS hread₁)
  | loadS hread₁ =>
    cases h₂ with
    | loadS hread₂ =>
      cases Option.some.inj (hread₁.symm.trans hread₂)
      exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ (.loadS hread₁)
  | leftS =>
    cases h₂ with
    | leftS => exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ .leftS
  | rightS =>
    cases h₂ with
    | rightS => exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ .rightS
  | pairS =>
    cases h₂ with
    | pairS => exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ .pairS
  | unopS =>
    cases h₂ with
    | unopS => exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ .unopS
  | binopS =>
    cases h₂ with
    | binopS => exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ .binopS
  | storeS hwrite₁ =>
    cases h₂ with
    | storeS hwrite₂ =>
      cases Option.some.inj (hwrite₁.symm.trans hwrite₂)
      exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ (.storeS hwrite₁)
  | outputS hread₁ =>
    cases h₂ with
    | outputS _ => exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ (.outputS hread₁)
  | seqS =>
    cases h₂ with
    | seqS => exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ .seqS
  | iteTrueS htrue₁ =>
    cases h₂ with
    | iteTrueS _ => exact ⟨rfl, rfl, rfl, rfl⟩
    | iteFalseS => exact False.elim (htrue₁ rfl)
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ (.iteTrueS htrue₁)
  | iteFalseS =>
    cases h₂ with
    | iteTrueS htrue₂ => exact False.elim (htrue₂ rfl)
    | iteFalseS => exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ .iteFalseS
  | loopBrkZeroS =>
    cases h₂ with
    | loopBrkZeroS => exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ .loopBrkZeroS
  | loopBrkSuccS =>
    cases h₂ with
    | loopBrkSuccS => exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ .loopBrkSuccS
  | loopContZeroS =>
    cases h₂ with
    | loopContZeroS => exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ .loopContZeroS
  | loopContSuccS =>
    cases h₂ with
    | loopContSuccS => exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ .loopContSuccS
  | loopPanicS =>
    cases h₂ with
    | loopPanicS => exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ .loopPanicS
  | loopRetS =>
    cases h₂ with
    | loopRetS => exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ .loopRetS
  | callS hargs₁ hfd₁ hinit₁ =>
    cases h₂ with
    | callS hargs₂ hfd₂ hinit₂ =>
      cases EctxItem.valExprs_inj (hargs₁.symm.trans hargs₂)
      cases Option.some.inj (hfd₁.symm.trans hfd₂)
      cases Option.some.inj (hinit₁.symm.trans hinit₂)
      exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ =>
      exact step_of_bubbleCtx hKi₂ he₂ (.callS hargs₁ hfd₁ hinit₁)
  | callWrapRetS hpop₁ =>
    cases h₂ with
    | callWrapRetS hpop₂ =>
      cases Option.some.inj (hpop₁.symm.trans hpop₂)
      exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ (.callWrapRetS hpop₁)
  | callWrapPanicS =>
    cases h₂ with
    | callWrapPanicS => exact ⟨rfl, rfl, rfl, rfl⟩
    | bubbleEff hKi₂ he₂ => exact step_of_bubbleCtx hKi₂ he₂ .callWrapPanicS

end HeadStep

/-- Every `PrimStep` in `PL.Iris` produces empty observations `obs = []` and no forked threads `efs = []`,
    and preserves the function environment `σ.fns`. -/
theorem primStep_obs_efs_fns {e e' : Expr} {σ σ' : RtState} {obs : List Unit} {efs : List Expr}
    (h : (e, σ) -<obs>-> (e', σ', efs)) :
    obs = [] ∧ efs = [] ∧ σ'.fns = σ.fns := by
  rcases h with ⟨bstep⟩
  obtain ⟨rfl, rfl⟩ := bstep.obs_efs_nil
  exact ⟨rfl, rfl, bstep.fns_eq⟩

/-- **Determinacy of `PrimStep`** directly on the small-step semantics:
    if `(e, σ)` steps to `(e₁, σ₁, efs₁)` with `obs₁` and to `(e₂, σ₂, efs₂)` with `obs₂`,
    then `obs₁ = obs₂`, `e₁ = e₂`, `σ₁ = σ₂`, and `efs₁ = efs₂`. -/
theorem primStep_deterministic {e e₁ e₂ : Expr} {σ σ₁ σ₂ : RtState}
    {obs₁ obs₂ : List Unit} {efs₁ efs₂ : List Expr}
    (h₁ : (e, σ) -<obs₁>-> (e₁, σ₁, efs₁))
    (h₂ : (e, σ) -<obs₂>-> (e₂, σ₂, efs₂)) :
    obs₁ = obs₂ ∧ e₁ = e₂ ∧ σ₁ = σ₂ ∧ efs₁ = efs₂ := by
  generalize h_e : e = e₀ at h₁
  rcases h₁ with ⟨bstep₁⟩
  rename_i r₁ r₁' K₁
  rcases h₂ with ⟨bstep₂⟩
  rename_i r₂ r₂' K₂
  have hred₁ : BaseStep.Reducible (r₁, σ) := ⟨obs₁, r₁', σ₁, efs₁, bstep₁⟩
  have hred₂ : BaseStep.Reducible (r₂, σ) := ⟨obs₂, r₂', σ₂, efs₂, bstep₂⟩
  obtain ⟨hK, hr⟩ := EctxLanguage.base_redex_unique (σ := σ) (σ' := σ) h_e.symm hred₁ hred₂
  have hK_eq : K₁ = K₂ := by simpa [EvContextOps.comp, EvContextOps.empty] using hK
  subst hK_eq; subst hr
  obtain ⟨rfl, rfl, rfl, rfl⟩ := bstep₁.deterministic bstep₂
  exact ⟨rfl, rfl, rfl, rfl⟩

namespace Step

/-- Every `HeadStep` is a `Step`. -/
theorem of_headStep {e e' : Expr} {σ σ' : RtState}
    (h : HeadStep e σ [] e' σ' []) : Step e σ e' σ' :=
  EctxLanguage.primStep_of_baseStep h

/-- `Step` is preserved under `EctxItem.fillItem Ki`. -/
theorem fillItem (Ki : EctxItem) {e e' : Expr} {σ σ' : RtState}
    (h : Step e σ e' σ') : Step (Ki.fillItem e) σ (Ki.fillItem e') σ' :=
  EctxLanguage.fill_primStep [Ki] h

/-- `Step` is preserved under evaluation context `fill K`. -/
theorem fill (K : List EctxItem) {e e' : Expr} {σ σ' : RtState}
    (h : Step e σ e' σ') : Step (EctxItemLanguage.fill K e) σ (EctxItemLanguage.fill K e') σ' :=
  EctxLanguage.fill_primStep K h

/-- Values cannot take a `Step`. -/
theorem val_stuck {v : RtVal} {σ : RtState} {e' : Expr} {σ' : RtState}
    (h : Step (.val v) σ e' σ') : False := by
  have hnone := Language.val_stuck h
  simp at hnone

/-- `Step` is deterministic. -/
theorem deterministic {e e₁ e₂ : Expr} {σ σ₁ σ₂ : RtState}
    (h₁ : Step e σ e₁ σ₁) (h₂ : Step e σ e₂ σ₂) :
    e₁ = e₂ ∧ σ₁ = σ₂ := by
  obtain ⟨_, rfl, rfl, _⟩ := primStep_deterministic h₁ h₂
  exact ⟨rfl, rfl⟩

/-- `Step` preserves `σ.fns`. -/
theorem fns_eq {e e' : Expr} {σ σ' : RtState} (h : Step e σ e' σ') : σ'.fns = σ.fns :=
  (primStep_obs_efs_fns h).2.2

end Step

namespace Steps

theorem one {e e' : Expr} {σ σ' : RtState} (h : Step e σ e' σ') :
    Steps 1 e σ e' σ' :=
  .step h (.refl e' σ')

theorem trans {m n : Nat} {e₁ e₂ e₃ : Expr} {σ₁ σ₂ σ₃ : RtState}
    (h₁ : Steps m e₁ σ₁ e₂ σ₂) (h₂ : Steps n e₂ σ₂ e₃ σ₃) :
    Steps (m + n) e₁ σ₁ e₃ σ₃ := by
  induction h₁ with
  | refl => simpa using h₂
  | step hs _ ih =>
    rw [Nat.succ_add]
    exact .step hs (ih h₂)

theorem fillItem (Ki : EctxItem) {n : Nat} {e e' : Expr} {σ σ' : RtState}
    (h : Steps n e σ e' σ') : Steps n (Ki.fillItem e) σ (Ki.fillItem e') σ' := by
  induction h with
  | refl => exact .refl _ _
  | step hs _ ih => exact .step (hs.fillItem Ki) ih

theorem fill (K : List EctxItem) {n : Nat} {e e' : Expr} {σ σ' : RtState}
    (h : Steps n e σ e' σ') : Steps n (EctxItemLanguage.fill K e) σ (EctxItemLanguage.fill K e') σ' := by
  induction h with
  | refl => exact .refl _ _
  | step hs _ ih => exact .step (hs.fill K) ih

theorem fns_eq {n : Nat} {e e' : Expr} {σ σ' : RtState}
    (h : Steps n e σ e' σ') : σ'.fns = σ.fns := by
  induction h with
  | refl => rfl
  | step hs _ ih => exact ih.trans hs.fns_eq

/-- A value can only reduce in `0` steps to itself. -/
theorem val_inv {n : Nat} {v : RtVal} {σ : RtState} {e' : Expr} {σ' : RtState}
    (h : Steps n (.val v) σ e' σ') :
    n = 0 ∧ e' = .val v ∧ σ' = σ := by
  cases h with
  | refl => exact ⟨rfl, rfl, rfl⟩
  | step hs _ => exact False.elim (Step.val_stuck hs)

/-- **Determinacy of `Steps` at equal step counts**:
    if `Steps n e σ e₁ σ₁` and `Steps n e σ e₂ σ₂`, then `e₁ = e₂ ∧ σ₁ = σ₂`. -/
theorem deterministic {n : Nat} {e e₁ e₂ : Expr} {σ σ₁ σ₂ : RtState}
    (h₁ : Steps n e σ e₁ σ₁) (h₂ : Steps n e σ e₂ σ₂) :
    e₁ = e₂ ∧ σ₁ = σ₂ := by
  induction h₁ generalizing e₂ σ₂ with
  | refl => cases h₂; exact ⟨rfl, rfl⟩
  | step hs₁ _ ih =>
    cases h₂ with
    | step hs₂ hrest₂ =>
      obtain ⟨rfl, rfl⟩ := hs₁.deterministic hs₂
      exact ih hrest₂

/-- **Determinacy of `Steps` to values**:
    if `Steps m e σ (.val v₁) σ₁` and `Steps n e σ (.val v₂) σ₂`,
    then `m = n`, `v₁ = v₂`, and `σ₁ = σ₂`. -/
theorem deterministic_val {m n : Nat} {e : Expr} {σ σ₁ σ₂ : RtState} {v₁ v₂ : RtVal}
    (h₁ : Steps m e σ (.val v₁) σ₁) (h₂ : Steps n e σ (.val v₂) σ₂) :
    m = n ∧ v₁ = v₂ ∧ σ₁ = σ₂ := by
  induction m generalizing n e σ with
  | zero =>
    cases h₁
    obtain ⟨rfl, hval, rfl⟩ := val_inv h₂
    injection hval with hval'
    exact ⟨rfl, hval'.symm, rfl⟩
  | succ m ih =>
    cases h₁ with
    | step hs₁ hrest₁ =>
      cases n with
      | zero =>
        cases h₂
        exact False.elim (Step.val_stuck hs₁)
      | succ n =>
        cases h₂ with
        | step hs₂ hrest₂ =>
          obtain ⟨rfl, rfl⟩ := hs₁.deterministic hs₂
          obtain ⟨rfl, rfl, rfl⟩ := ih hrest₁ hrest₂
          exact ⟨rfl, rfl, rfl⟩

/-- If `Steps m e σ (.val v) σ'`, then no trace from `(e, σ)` can have length `n > m`. -/
theorem no_steps_gt_of_val {m n : Nat} {e e'' : Expr} {σ σ' σ'' : RtState} {v : RtVal}
    (hval : Steps m e σ (.val v) σ') (hsteps : Steps n e σ e'' σ'') :
    n ≤ m := by
  induction m generalizing n e σ with
  | zero =>
    cases hval
    obtain ⟨rfl, _, _⟩ := val_inv hsteps
    exact Nat.le_refl 0
  | succ m ih =>
    cases hval with
    | step hs₁ hrest₁ =>
      cases n with
      | zero => exact Nat.zero_le _
      | succ n =>
        cases hsteps with
        | step hs₂ hrest₂ =>
          obtain ⟨rfl, rfl⟩ := hs₁.deterministic hs₂
          exact Nat.succ_le_succ (ih hrest₁ hrest₂)

/-- Embedding of single-thread `Steps k e σ e' σ'` into multi-step thread-pool reductions
    `([e], σ) -·->ₜₚ* ([e'], σ')`. -/
theorem to_tp_steps {k : Nat} {e e' : Expr} {σ σ' : RtState}
    (hsteps : Steps k e σ e' σ') :
    ([e], σ) -·->ₜₚ* ([e'], σ') := by
  induction hsteps with
  | refl => exact .refl
  | step hs _ ih =>
    exact .head ⟨[], Language.Step.atomic hs [] []⟩ ih

end Steps

/-! ## Section 2: `PureExec` and `Atomic` Instances for Iris Program Logic -/

/-- Helper to construct `PureExec φ 1 e₁ e₂` from a pure `HeadStep`. -/
theorem pureExec_of_pureBaseStep {φ : Prop} {e₁ e₂ : Expr}
    (hstep : φ → ∀ σ : RtState, HeadStep e₁ σ [] e₂ σ []) :
    Language.PureExec (State := RtState) (Obs := Unit) φ 1 e₁ e₂ where
  pureExec hφ := by
    refine .tail e₁ (.rfl e₁) ?_
    refine EctxLanguage.purePrimStep_of_pureBaseStep ⟨fun σ => ⟨e₂, σ, [], hstep hφ σ⟩, ?_⟩
    intro σ₁ σ₂ obs e₂' efs h'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := (hstep hφ σ₁).deterministic h'
    exact ⟨rfl, rfl, rfl, rfl⟩

instance pureExec_proj (addr : Addr) (off : Offset) :
    Language.PureExec (State := RtState) (Obs := Unit) True 1
      (Expr.proj (.val (.val [.ptr addr])) off) (Expr.val (.val [.ptr (addr.shift off)])) :=
  pureExec_of_pureBaseStep fun _ _ => .projS

instance pureExec_left (v : PLVal) (sz₁ : Nat) :
    Language.PureExec (State := RtState) (Obs := Unit) True 1
      (Expr.left (.val (.val v)) sz₁) (Expr.val (.val (.false :: (v ++ sumPad v sz₁)))) :=
  pureExec_of_pureBaseStep fun _ _ => .leftS

instance pureExec_right (v : PLVal) (sz₀ : Nat) :
    Language.PureExec (State := RtState) (Obs := Unit) True 1
      (Expr.right (.val (.val v)) sz₀) (Expr.val (.val (.true :: (v ++ sumPad v sz₀)))) :=
  pureExec_of_pureBaseStep fun _ _ => .rightS

instance pureExec_pair (v₀ v₁ : PLVal) :
    Language.PureExec (State := RtState) (Obs := Unit) True 1
      (Expr.pair (.val (.val v₀)) (.val (.val v₁))) (Expr.val (.val (v₀ ++ v₁))) :=
  pureExec_of_pureBaseStep fun _ _ => .pairS

instance pureExec_unop (op : UnOp) (n : Int) :
    Language.PureExec (State := RtState) (Obs := Unit) True 1
      (Expr.unop op (.val (.val (.int n)))) (Expr.val (.val (evalUnOp op n))) :=
  pureExec_of_pureBaseStep fun _ _ => .unopS

instance pureExec_binop (op : BinOp) (n₀ n₁ : Int) :
    Language.PureExec (State := RtState) (Obs := Unit) True 1
      (Expr.binop op (.val (.val (.int n₀))) (.val (.val (.int n₁))))
      (Expr.val (.val (evalBinOp op n₀ n₁))) :=
  pureExec_of_pureBaseStep fun _ _ => .binopS

instance pureExec_seq (v : PLVal) (e₁ : Expr) :
    Language.PureExec (State := RtState) (Obs := Unit) True 1
      (Expr.seq (.val (.val v)) e₁) e₁ :=
  pureExec_of_pureBaseStep fun _ _ => .seqS

instance pureExec_ite_true (n : Int) (e₀ e₁ : Expr) :
    Language.PureExec (State := RtState) (Obs := Unit) (n ≠ 0) 1
      (Expr.ite (.val (.val (.int n))) e₀ e₁) e₀ :=
  pureExec_of_pureBaseStep fun hne _ => .iteTrueS hne

instance (priority := high) pureExec_ite_false (e₀ e₁ : Expr) :
    Language.PureExec (State := RtState) (Obs := Unit) True 1
      (Expr.ite (.val (.val (.int 0))) e₀ e₁) e₁ :=
  pureExec_of_pureBaseStep fun _ _ => .iteFalseS

instance pureExec_loop_brk_zero (body : Expr) :
    Language.PureExec (State := RtState) (Obs := Unit) True 1
      (Expr.loop (.val (.eff (.brk 0))) body) (Expr.val .unit) :=
  pureExec_of_pureBaseStep fun _ _ => .loopBrkZeroS

instance pureExec_loop_brk_succ (i : Nat) (body : Expr) :
    Language.PureExec (State := RtState) (Obs := Unit) True 1
      (Expr.loop (.val (.eff (.brk (i + 1)))) body) (Expr.val (.eff (.brk i))) :=
  pureExec_of_pureBaseStep fun _ _ => .loopBrkSuccS

instance pureExec_loop_cont_zero (body : Expr) :
    Language.PureExec (State := RtState) (Obs := Unit) True 1
      (Expr.loop (.val (.eff (.cont 0))) body) (Expr.loop body body) :=
  pureExec_of_pureBaseStep fun _ _ => .loopContZeroS

instance pureExec_loop_cont_succ (i : Nat) (body : Expr) :
    Language.PureExec (State := RtState) (Obs := Unit) True 1
      (Expr.loop (.val (.eff (.cont (i + 1)))) body) (Expr.val (.eff (.cont i))) :=
  pureExec_of_pureBaseStep fun _ _ => .loopContSuccS

instance pureExec_loop_panic (body : Expr) :
    Language.PureExec (State := RtState) (Obs := Unit) True 1
      (Expr.loop (.val (.eff .panic)) body) (Expr.val (.eff .panic)) :=
  pureExec_of_pureBaseStep fun _ _ => .loopPanicS

instance pureExec_loop_ret (body : Expr) :
    Language.PureExec (State := RtState) (Obs := Unit) True 1
      (Expr.loop (.val (.eff .ret)) body) (Expr.val (.eff .ret)) :=
  pureExec_of_pureBaseStep fun _ _ => .loopRetS

instance pureExec_callWrap_panic (localBlocks : List BlockId) (retBlock : BlockId) (retSz : Nat) :
    Language.PureExec (State := RtState) (Obs := Unit) True 1
      (Expr.callWrap localBlocks retBlock retSz (.val (.eff .panic)))
      (Expr.val (.eff .panic)) :=
  pureExec_of_pureBaseStep fun _ _ => .callWrapPanicS

instance pureExec_bubbleEff (Ki : EctxItem) (eff : Effect) :
    Language.PureExec (State := RtState) (Obs := Unit) (Ki.isBubbleCtx = true) 1
      (Ki.fillItem (.val (.eff eff))) (Expr.val (.eff eff)) :=
  pureExec_of_pureBaseStep fun hKi _ => .bubbleEff hKi rfl

/-- Atomic instances for heap-accessing head redexes (`deref`, `load`, `store`, `output`, `callWrapRet`). -/
instance atomic_deref (v : RtVal) (a : Language.Atomicity) :
    Language.Atomic (State := RtState) (Obs := Unit) (Val := RtVal) a (Expr.deref (.val v)) := by
  apply EctxLanguage.Atomic.ofBaseAtomic
  · intro σ obs e' σ' efs hstep
    have hval : ∃ w : RtVal, e' = .val w := by
      cases hstep with
      | derefS _ => exact ⟨_, rfl⟩
      | bubbleEff _ _ => exact ⟨_, rfl⟩
    rcases hval with ⟨w, rfl⟩
    cases a
    · intro obs e'' σ'' efs'' hp; have := Language.val_stuck hp; simp at this
    · rfl
  · apply EctxItemLanguage.subredexes_are_values
    intro Ki e' heq
    cases Ki <;> simp [fillItem, EctxItem.fillItem] at heq
    subst heq; rfl

instance atomic_load (v : RtVal) (sz : Nat) (a : Language.Atomicity) :
    Language.Atomic (State := RtState) (Obs := Unit) (Val := RtVal) a (Expr.load (.val v) sz) := by
  apply EctxLanguage.Atomic.ofBaseAtomic
  · intro σ obs e' σ' efs hstep
    have hval : ∃ w : RtVal, e' = .val w := by
      cases hstep with
      | loadS _ => exact ⟨_, rfl⟩
      | bubbleEff _ _ => exact ⟨_, rfl⟩
    rcases hval with ⟨w, rfl⟩
    cases a
    · intro obs e'' σ'' efs'' hp; have := Language.val_stuck hp; simp at this
    · rfl
  · apply EctxItemLanguage.subredexes_are_values
    intro Ki e' heq
    cases Ki <;> simp [fillItem, EctxItem.fillItem] at heq
    rcases heq with ⟨rfl, _⟩; rfl

instance atomic_store (v₁ v₂ : RtVal) (a : Language.Atomicity) :
    Language.Atomic (State := RtState) (Obs := Unit) (Val := RtVal) a (Expr.store (.val v₁) (.val v₂)) := by
  apply EctxLanguage.Atomic.ofBaseAtomic
  · intro σ obs e' σ' efs hstep
    have hval : ∃ w : RtVal, e' = .val w := by
      cases hstep with
      | storeS _ => exact ⟨_, rfl⟩
      | bubbleEff _ _ => exact ⟨_, rfl⟩
    rcases hval with ⟨w, rfl⟩
    cases a
    · intro obs e'' σ'' efs'' hp; have := Language.val_stuck hp; simp at this
    · rfl
  · apply EctxItemLanguage.subredexes_are_values
    intro Ki e' heq
    cases Ki <;> simp [fillItem, EctxItem.fillItem] at heq
    · rcases heq with ⟨_, rfl⟩; rfl
    · rcases heq with ⟨rfl, _⟩; rfl

instance atomic_output (v : RtVal) (a : Language.Atomicity) :
    Language.Atomic (State := RtState) (Obs := Unit) (Val := RtVal) a (Expr.output (.val v)) := by
  apply EctxLanguage.Atomic.ofBaseAtomic
  · intro σ obs e' σ' efs hstep
    have hval : ∃ w : RtVal, e' = .val w := by
      cases hstep with
      | outputS _ => exact ⟨_, rfl⟩
      | bubbleEff _ _ => exact ⟨_, rfl⟩
    rcases hval with ⟨w, rfl⟩
    cases a
    · intro obs e'' σ'' efs'' hp; have := Language.val_stuck hp; simp at this
    · rfl
  · apply EctxItemLanguage.subredexes_are_values
    intro Ki e' heq
    cases Ki <;> simp [fillItem, EctxItem.fillItem] at heq
    subst heq; rfl

instance atomic_callWrap_val (localBlocks : List BlockId) (retBlock : BlockId) (retSz : Nat)
    (v : RtVal) (a : Language.Atomicity) :
    Language.Atomic (State := RtState) (Obs := Unit) (Val := RtVal) a
      (Expr.callWrap localBlocks retBlock retSz (.val v)) := by
  apply EctxLanguage.Atomic.ofBaseAtomic
  · intro σ obs e' σ' efs hstep
    have hval : ∃ w : RtVal, e' = .val w := by
      cases hstep with
      | callWrapRetS _ => exact ⟨_, rfl⟩
      | callWrapPanicS => exact ⟨_, rfl⟩
      | bubbleEff _ _ => exact ⟨_, rfl⟩
    rcases hval with ⟨w, rfl⟩
    cases a
    · intro obs e'' σ'' efs'' hp; have := Language.val_stuck hp; simp at this
    · rfl
  · apply EctxItemLanguage.subredexes_are_values
    intro Ki e' heq
    cases Ki <;> simp [fillItem, EctxItem.fillItem] at heq
    rcases heq with ⟨_, _, _, rfl⟩; rfl

/-! ## Section 3: Context-Item Multi-Step Inversion and Divergence Facts -/

namespace Step

/-- `Expr.stuck` cannot take a `HeadStep`. -/
theorem stuck_headStep_false {σ : RtState} {obs : List Unit} {e' : Expr} {σ' : RtState} {efs : List Expr}
    (h : HeadStep .stuck σ obs e' σ' efs) : False := by
  generalize h_e : Expr.stuck = e₀ at h
  cases h with
  | @bubbleEff Ki _ _ _ hKi he =>
    clear hKi
    cases Ki <;> cases h_e.trans he
  | _ => cases h_e

/-- `Expr.stuck` has no sub-redexes. -/
theorem subredexes_are_values_stuck : EctxLanguage.SubredexesAreValues Expr.stuck :=
  EctxItemLanguage.subredexes_are_values (fun Ki _ h => by cases Ki <;> cases h)

/-- `Expr.stuck` cannot take a `Step`. -/
theorem stuck_false {σ : RtState} {e' : Expr} {σ' : RtState}
    (h : Step .stuck σ e' σ') : False :=
  stuck_headStep_false (EctxLanguage.baseStep_of_primStep h subredexes_are_values_stuck)

/-- If `toVal e = none`, any `Step` from `Ki.fillItem e` must step inside `e`. -/
theorem fillItem_inv (Ki : EctxItem) {e e_mid : Expr} {σ σ_mid : RtState}
    (he : (toVal e : Option RtVal) = none)
    (hs : Step (EctxItem.fillItem Ki e) σ e_mid σ_mid) :
    ∃ e', e_mid = EctxItem.fillItem Ki e' ∧ Step e σ e' σ_mid :=
  (EctxLanguage.instContextFill [Ki]).primStep_fill_inv he hs

/-- If all immediate subexpressions of `e` are values, any `Step` from `e` is a `HeadStep`. -/
theorem headStep_of_step {e e' : Expr} {σ σ' : RtState}
    (hsub : ∀ Ki e_sub, e = EctxItem.fillItem Ki e_sub → (toVal e_sub : Option RtVal).isSome)
    (hs : Step e σ e' σ') :
    HeadStep e σ [] e' σ' [] :=
  EctxLanguage.baseStep_of_primStep hs (EctxItemLanguage.subredexes_are_values hsub)

end Step

namespace Steps

/-- `Expr.stuck` can only reduce in `0` steps to itself. -/
theorem stuck_inv {k : Nat} {σ : RtState} {e' : Expr} {σ' : RtState}
    (h : Steps k .stuck σ e' σ') :
    k = 0 ∧ e' = .stuck ∧ σ' = σ := by
  cases h with
  | refl => exact ⟨rfl, rfl, rfl⟩
  | step hs _ => exact False.elim (Step.stuck_false hs)

/-- Take the first `m` steps of an `n`-step reduction when `m ≤ n`. -/
theorem of_le {m n : Nat} {e e_end : Expr} {σ σ_end : RtState}
    (h : Steps n e σ e_end σ_end) (hle : m ≤ n) :
    ∃ e' σ', Steps m e σ e' σ' := by
  induction h generalizing m with
  | refl e σ =>
    have : m = 0 := by omega
    subst this
    exact ⟨e, σ, .refl e σ⟩
  | @step k _ _ _ _ _ _ hs _ ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · exact ⟨_, _, .refl _ _⟩
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨e', σ', hsteps'⟩ := ih (Nat.le_of_succ_le_succ hle)
      exact ⟨e', σ', .step hs hsteps'⟩

/-- Drop a deterministic `k₀`-step prefix from a `(k₀ + m)`-step reduction. -/
theorem drop_prefix {k₀ m : Nat} {e₁ e₂ e₃ : Expr} {σ₁ σ₂ σ₃ : RtState}
    (h₀ : Steps k₀ e₁ σ₁ e₂ σ₂)
    (h : Steps (k₀ + m) e₁ σ₁ e₃ σ₃) :
    Steps m e₂ σ₂ e₃ σ₃ := by
  induction h₀ with
  | refl => simpa using h
  | @step n _ _ _ _ _ _ hs₀ _ ih =>
    rw [Nat.succ_add] at h
    cases h with
    | step hs hrest =>
      obtain ⟨rfl, rfl⟩ := hs₀.deterministic hs
      exact ih hrest

/-- Decomposition of a multi-step reduction from `Ki.fillItem e`:
    either the reduction remains inside `Ki.fillItem` throughout all `k` steps,
    or `e` reaches a value `.val v₀` in `k₀ ≤ k` steps and `Ki.fillItem (.val v₀)`
    continues for the remaining `k_rem` steps. -/
theorem fillItem_decomp (Ki : EctxItem) {k : Nat} {e e_end : Expr} {σ σ_end : RtState}
    (h : Steps k (Ki.fillItem e) σ e_end σ_end) :
    (∃ e', e_end = Ki.fillItem e' ∧ Steps k e σ e' σ_end) ∨
    (∃ k₀ k_rem : Nat, ∃ v₀ : RtVal, ∃ σ₁ : RtState,
      k = k₀ + k_rem ∧
      Steps k₀ e σ (.val v₀) σ₁ ∧
      Steps k_rem (Ki.fillItem (.val v₀)) σ₁ e_end σ_end) := by
  induction k generalizing e σ with
  | zero =>
    cases h
    exact Or.inl ⟨e, rfl, .refl _ _⟩
  | succ m ih =>
    cases h with
    | step hs hrest =>
      cases hval : (toVal e : Option RtVal) with
      | some v₀ =>
        have he : e = .val v₀ := by cases e <;> simp at hval; exact congrArg Expr.val hval
        subst he
        exact Or.inr ⟨0, m + 1, v₀, _, by omega, .refl (.val v₀) _, .step hs hrest⟩
      | none =>
        obtain ⟨e', rfl, hs'⟩ := Step.fillItem_inv Ki hval hs
        rcases ih hrest with ⟨e'', rfl, hsteps'⟩ | ⟨k₀, k_rem, v₀, σ₁, hk, hval', hrem⟩
        · exact Or.inl ⟨e'', rfl, .step hs' hsteps'⟩
        · exact Or.inr ⟨k₀ + 1, k_rem, v₀, σ₁, by omega, .step hs' hval', hrem⟩

/-- If `Ki.fillItem e` reduces in `k` steps to a value `.val v`, then `e` first reduces
    in `k₀` steps to some value `.val v₀` and `Ki.fillItem (.val v₀)` reduces in `k_rem` steps to `.val v`. -/
theorem fillItem_reaches_val (Ki : EctxItem) {k : Nat} {e : Expr} {σ σ' : RtState} {v : RtVal}
    (h : Steps k (Ki.fillItem e) σ (.val v) σ') :
    ∃ k₀ k_rem : Nat, ∃ v₀ : RtVal, ∃ σ₁ : RtState,
      k = k₀ + k_rem ∧
      Steps k₀ e σ (.val v₀) σ₁ ∧
      Steps k_rem (Ki.fillItem (.val v₀)) σ₁ (.val v) σ' := by
  rcases fillItem_decomp Ki h with ⟨e', heq, _⟩ | hval
  · have hnone := EctxItem.toVal_fillItem Ki e'
    rw [← heq] at hnone
    simp at hnone
  · exact hval

/-- Multi-step reduction is invariant with respect to `SmallStepDiverges`. -/
theorem smallStepDiverges_iff {k₀ : Nat} {e₁ e₂ : Expr} {σ₁ σ₂ : RtState}
    (h₀ : Steps k₀ e₁ σ₁ e₂ σ₂) :
    SmallStepDiverges e₁ σ₁ ↔ SmallStepDiverges e₂ σ₂ := by
  constructor
  · intro hdiv m
    obtain ⟨e₃, σ₃, h⟩ := hdiv (k₀ + m)
    exact ⟨e₃, σ₃, drop_prefix h₀ h⟩
  · intro hdiv k
    obtain ⟨e₃, σ₃, h⟩ := hdiv k
    exact of_le (h₀.trans h) (by omega)

end Steps

namespace Step

theorem smallStepDiverges_iff {e₁ e₂ : Expr} {σ₁ σ₂ : RtState}
    (h : Step e₁ σ₁ e₂ σ₂) :
    SmallStepDiverges e₁ σ₁ ↔ SmallStepDiverges e₂ σ₂ :=
  Steps.smallStepDiverges_iff (Steps.one h)

end Step

namespace SmallStepDiverges

/-- A value never diverges. -/
theorem not_of_val {v : RtVal} {σ : RtState} :
    ¬ SmallStepDiverges (.val v) σ := by
  intro hdiv
  obtain ⟨e', σ', h₁⟩ := hdiv 1
  obtain ⟨h0, _, _⟩ := Steps.val_inv h₁
  contradiction

/-- `Expr.stuck` never diverges. -/
theorem not_stuck {σ : RtState} :
    ¬ SmallStepDiverges .stuck σ := by
  intro hdiv
  obtain ⟨e', σ', h₁⟩ := hdiv 1
  obtain ⟨h0, _, _⟩ := Steps.stuck_inv h₁
  contradiction

/-- Any configuration that reduces to a value cannot diverge. -/
theorem not_of_steps_val {k : Nat} {e : Expr} {σ σ' : RtState} {v : RtVal}
    (h : Steps k e σ (.val v) σ') :
    ¬ SmallStepDiverges e σ := by
  rw [Steps.smallStepDiverges_iff h]
  exact not_of_val

/-- If `SmallStepDiverges e σ` holds and `Step e σ e' σ'`, then `SmallStepDiverges e' σ'`. -/
theorem of_step {e e' : Expr} {σ σ' : RtState}
    (hdiv : SmallStepDiverges e σ) (hs : Step e σ e' σ') :
    SmallStepDiverges e' σ' :=
  (Step.smallStepDiverges_iff hs).mp hdiv

/-- Every diverging configuration can take at least one `Step`. -/
theorem exists_step {e : Expr} {σ : RtState}
    (hdiv : SmallStepDiverges e σ) :
    ∃ e' σ', Step e σ e' σ' ∧ SmallStepDiverges e' σ' := by
  obtain ⟨e₂, σ₂, h₁⟩ := hdiv 1
  cases h₁ with
  | step hs _ => exact ⟨_, _, hs, of_step hdiv hs⟩

/-- `SmallStepDiverges` lifts through any evaluation context item `Ki`. -/
theorem fillItem (Ki : EctxItem) {e : Expr} {σ : RtState}
    (hdiv : SmallStepDiverges e σ) :
    SmallStepDiverges (Ki.fillItem e) σ := by
  intro k
  obtain ⟨e', σ', h⟩ := hdiv k
  exact ⟨Ki.fillItem e', σ', h.fillItem Ki⟩

/-- Inversion of `SmallStepDiverges (Ki.fillItem e) σ`:
    either `e` diverges on its own, or `e` reduces to some value `.val v₀` in `k₀` steps
    and `Ki.fillItem (.val v₀)` diverges from the resulting state `σ₁`. -/
theorem fillItem_inv (Ki : EctxItem) {e : Expr} {σ : RtState}
    (hdiv : SmallStepDiverges (Ki.fillItem e) σ) :
    SmallStepDiverges e σ ∨
    (∃ k₀ : Nat, ∃ v₀ : RtVal, ∃ σ₁ : RtState,
      Steps k₀ e σ (.val v₀) σ₁ ∧ SmallStepDiverges (Ki.fillItem (.val v₀)) σ₁) := by
  by_cases hval : ∃ k₀ : Nat, ∃ v₀ : RtVal, ∃ σ₁ : RtState, Steps k₀ e σ (.val v₀) σ₁
  · obtain ⟨k₀, v₀, σ₁, hsteps₀⟩ := hval
    refine Or.inr ⟨k₀, v₀, σ₁, hsteps₀, ?_⟩
    have hfill₀ : Steps k₀ (Ki.fillItem e) σ (Ki.fillItem (.val v₀)) σ₁ := hsteps₀.fillItem Ki
    exact (Steps.smallStepDiverges_iff hfill₀).mp hdiv
  · refine Or.inl (fun k => ?_)
    obtain ⟨e_end, σ_end, hk⟩ := hdiv k
    rcases Steps.fillItem_decomp Ki hk with ⟨e', _, hsteps⟩ | ⟨k₀, _, v₀, σ₁, _, hsteps₀, _⟩
    · exact ⟨e', σ_end, hsteps⟩
    · exact False.elim (hval ⟨k₀, v₀, σ₁, hsteps₀⟩)

end SmallStepDiverges

/-- For single-hole value contexts (`proj`, `deref`, `load`, `left`, `right`, `pairR`, `unop`,
    `binopR`, `storeL`, `output`), plugging a normal value `.val (.val u)` can never equal
    plugging an effect `.val (.eff eff)` into any context item `Ki`. -/
theorem EctxItem.fillItem_normalVal_ne_fillItem_eff {Ki₀ Ki : EctxItem} {u : PLVal} {eff : Effect}
    (hKi₀ : match Ki₀ with
      | .pairL _ | .binopL _ _ | .storeR _ | .callArg _ _ _ => False
      | _ => True) :
    EctxItem.fillItem Ki₀ (.val (.val u)) ≠ EctxItem.fillItem Ki (.val (.eff eff)) := by
  intro h
  cases Ki₀ <;> simp at hKi₀ <;> cases Ki <;> simp [EctxItem.fillItem] at h

/-- Single-hole `SubredexesAreValues` helper for expressions `Ki.fillItem (.val v₀)`
    where no other context item `Ki'` can expose a non-value subexpression. -/
theorem Step.single_hole_val_inv {Ki : EctxItem} {v₀ : RtVal} {σ σ' : RtState} {e' : Expr}
    (hKi : match Ki with
      | .pairL _ | .binopL _ _ | .storeR _ | .callArg _ _ _ => False
      | _ => True)
    (hs : Step (EctxItem.fillItem Ki (.val v₀)) σ e' σ') :
    HeadStep (EctxItem.fillItem Ki (.val v₀)) σ [] e' σ' [] := by
  refine Step.headStep_of_step (fun Ki' e_sub heq => ?_) hs
  cases hval : (toVal e_sub : Option RtVal) with
  | some _ => rfl
  | none =>
    exfalso
    have hnot : ∀ v : RtVal, e_sub ≠ .val v := by rintro v rfl; simp at hval
    cases Ki <;> simp at hKi <;> cases Ki' <;> simp [EctxItem.fillItem] at heq
    all_goals try exact hnot _ heq.symm
    all_goals try exact hnot _ heq.1.symm
    all_goals try exact hnot _ heq.2.symm
    all_goals try exact hnot _ heq.2.1.symm
    all_goals try exact hnot _ heq.2.2.symm
    all_goals try exact hnot _ heq.2.2.2.symm

/-- For single-hole non-control-flow context items (`proj`, `deref`, `load`, `left`, `right`,
    `pairR`, `unop`, `binopR`, `storeL`, `output`, `callWrap`), a step from `Ki.fillItem (.val v₀)`
    always produces a value `.val v'`. -/
theorem Step.single_hole_to_val {Ki : EctxItem} {v₀ : RtVal} {σ σ' : RtState} {e' : Expr}
    (hKi : match Ki with
      | .proj _ | .deref | .load _ | .left _ | .right _
      | .pairR _ | .unop _ | .binopR _ _ | .storeL _ | .output | .callWrap _ _ _ => True
      | _ => False)
    (hs : Step (EctxItem.fillItem Ki (.val v₀)) σ e' σ') :
    ∃ v' : RtVal, e' = .val v' := by
  have hhead : HeadStep (EctxItem.fillItem Ki (.val v₀)) σ [] e' σ' [] :=
    Step.single_hole_val_inv (by cases Ki <;> simp_all) hs
  generalize h_e : EctxItem.fillItem Ki (.val v₀) = e₀ at hhead
  cases hhead with
  | projS | derefS _ | loadS _ | leftS | rightS | pairS | unopS | binopS
  | storeS _ | outputS _ | loopBrkZeroS | loopBrkSuccS | loopContSuccS
  | loopPanicS | loopRetS | callWrapRetS _ | callWrapPanicS | bubbleEff _ _ =>
    exact ⟨_, rfl⟩
  | seqS | iteTrueS _ | iteFalseS | loopContZeroS | callS _ _ _ =>
    cases Ki <;> simp at hKi <;> cases h_e

/-- Consequently, `Ki.fillItem (.val v₀)` can never diverge for any `Ki` in `single_hole_to_val`. -/
theorem SmallStepDiverges.not_single_hole_val {Ki : EctxItem} {v₀ : RtVal} {σ : RtState}
    (hKi : match Ki with
      | .proj _ | .deref | .load _ | .left _ | .right _
      | .pairR _ | .unop _ | .binopR _ _ | .storeL _ | .output | .callWrap _ _ _ => True
      | _ => False) :
    ¬ SmallStepDiverges (EctxItem.fillItem Ki (.val v₀)) σ := by
  intro hdiv
  obtain ⟨e', σ', hs, hdiv'⟩ := hdiv.exists_step
  obtain ⟨v', rfl⟩ := Step.single_hole_to_val hKi hs
  exact SmallStepDiverges.not_of_val hdiv'

/-! ## Section 4: Call-Frame Totality and Length Facts (`allocParams`, `allocLocals`, `initCallFrame`) -/

theorem get?_varMap_insert (vmap : VarMap) (x y : Var) (bi : BlockId) :
    Iris.Std.PartialMap.get? (M := VarMapF)
      (Iris.Std.PartialMap.insert (M := VarMapF) vmap x bi) y =
      if y == x then some bi else Iris.Std.PartialMap.get? (M := VarMapF) vmap y := by
  rw [Iris.Std.LawfulPartialMap.get?_insert (M := VarMapF)]
  by_cases h : x = y
  · subst h; simp
  · have hne : (y == x) = false := beq_false_of_ne ( Ne.symm h )
    simp [h, hne]

theorem allocParams_length {vmap vmap' : VarMap} {heap heap' : Mem}
    {params : List Var} {argVals : List PLVal} {paramBlocks : List BlockId}
    (halloc : allocParams vmap heap params argVals = some (vmap', heap', paramBlocks)) :
    paramBlocks.length = argVals.length := by
  induction params generalizing vmap vmap' heap heap' argVals paramBlocks with
  | nil =>
    cases argVals <;> simp [allocParams] at halloc
    rcases halloc with ⟨_, _, rfl⟩; rfl
  | cons x xs ih =>
    cases argVals with
    | nil => simp [allocParams] at halloc
    | cons v vs =>
      simp only [allocParams] at halloc
      cases hget : Iris.Std.PartialMap.get? (M := VarMapF) vmap x with
      | some _ => rw [hget] at halloc; simp at halloc
      | none =>
        rw [hget] at halloc; simp only [] at halloc
        cases halloc' : allocParams
            (Iris.Std.PartialMap.insert (M := VarMapF) vmap x (Mem.allocBlock heap v).1)
            (Mem.allocBlock heap v).2 xs vs with
        | none => rw [halloc'] at halloc; simp at halloc
        | some res =>
          rcases res with ⟨_, _, bis⟩
          rw [halloc'] at halloc
          simp only [Option.some.injEq, Prod.mk.injEq] at halloc
          rcases halloc with ⟨rfl, rfl, rfl⟩
          simp [ih halloc']

theorem allocLocals_length {vmap vmap' : VarMap} {heap heap' : Mem}
    {vars : List (Var × Nat)} {localBlocks : List BlockId}
    (halloc : allocLocals vmap heap vars = some (vmap', heap', localBlocks)) :
    localBlocks.length = vars.length := by
  induction vars generalizing vmap vmap' heap heap' localBlocks with
  | nil =>
    simp only [allocLocals, Option.some.injEq, Prod.mk.injEq] at halloc
    rcases halloc with ⟨_, _, rfl⟩; rfl
  | cons hd rest ih =>
    rcases hd with ⟨x, sz⟩
    simp only [allocLocals] at halloc
    cases hget : Iris.Std.PartialMap.get? (M := VarMapF) vmap x with
    | some _ => rw [hget] at halloc; simp at halloc
    | none =>
      rw [hget] at halloc; simp only [] at halloc
      cases halloc' : allocLocals
          (Iris.Std.PartialMap.insert (M := VarMapF) vmap x
            (Mem.allocBlock heap (List.replicate sz .bot)).1)
          (Mem.allocBlock heap (List.replicate sz .bot)).2 rest with
      | none => rw [halloc'] at halloc; simp at halloc
      | some res =>
        rcases res with ⟨_, _, bis⟩
        rw [halloc'] at halloc
        simp only [Option.some.injEq, Prod.mk.injEq] at halloc
        rcases halloc with ⟨rfl, rfl, rfl⟩
        simp [ih halloc']

/-- `allocParams` is total whenever `params.length = argVals.length`
    and `(bs ++ params).Nodup` for the domain `bs` of `vmap`. -/
theorem allocParams_isSome_of_nodup (vmap : VarMap) (heap : Mem)
    (bs : List Var) (params : List Var) (argVals : List PLVal)
    (hdom : ∀ x, Iris.Std.PartialMap.get? (M := VarMapF) vmap x = none ↔ x ∉ bs)
    (hlen : params.length = argVals.length)
    (hnodup : (bs ++ params).Nodup) :
    ∃ vmap' heap' paramBlocks,
      allocParams vmap heap params argVals = some (vmap', heap', paramBlocks) ∧
      paramBlocks.length = params.length ∧
      (∀ x, Iris.Std.PartialMap.get? (M := VarMapF) vmap' x = none ↔ x ∉ bs ++ params) := by
  induction params generalizing vmap heap bs argVals with
  | nil =>
    cases argVals with
    | nil =>
      refine ⟨vmap, heap, [], rfl, rfl, ?_⟩
      simpa using hdom
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases argVals with
    | nil => simp at hlen
    | cons v vs =>
      have hnodup' : (bs ++ [x] ++ xs).Nodup := by simpa [List.append_assoc] using hnodup
      have hx_not_bs : x ∉ bs := by
        intro hx
        have hsub : (bs ++ x :: xs).Nodup := hnodup
        rw [List.nodup_append] at hsub
        exact hsub.2.2 x hx x (List.mem_cons_self ..) rfl
      have hget : Iris.Std.PartialMap.get? (M := VarMapF) vmap x = none :=
        (hdom x).mpr hx_not_bs
      let bi := (Mem.allocBlock heap v).1
      let heap₁ := (Mem.allocBlock heap v).2
      let vmap₁ := Iris.Std.PartialMap.insert (M := VarMapF) vmap x bi
      have hdom₁ : ∀ y, Iris.Std.PartialMap.get? (M := VarMapF) vmap₁ y = none ↔ y ∉ bs ++ [x] := by
        intro y
        rw [get?_varMap_insert, List.mem_append, List.mem_singleton, not_or]
        by_cases hyx : y = x
        · subst hyx; simp
        · simp [hyx, beq_false_of_ne hyx, hdom y]
      obtain ⟨vmap₂, heap₂, bis, halloc', hlen', hdom₂⟩ :=
        ih vmap₁ heap₁ (bs ++ [x]) vs hdom₁ (Nat.succ.inj hlen) hnodup'
      refine ⟨vmap₂, heap₂, bi :: bis, ?_, by simp [hlen'], by simpa [List.append_assoc] using hdom₂⟩
      simp only [allocParams, hget]
      change allocParams vmap₁ heap₁ xs vs = some (vmap₂, heap₂, bis) at halloc'
      rw [halloc']

/-- `allocLocals` is total whenever `(bs ++ vars.map Prod.fst).Nodup`
    for the domain `bs` of `vmap`. -/
theorem allocLocals_isSome_of_nodup (vmap : VarMap) (heap : Mem)
    (bs : List Var) (vars : List (Var × Nat))
    (hdom : ∀ x, Iris.Std.PartialMap.get? (M := VarMapF) vmap x = none ↔ x ∉ bs)
    (hnodup : (bs ++ vars.map Prod.fst).Nodup) :
    ∃ vmap' heap' localBlocks,
      allocLocals vmap heap vars = some (vmap', heap', localBlocks) ∧
      localBlocks.length = vars.length ∧
      (∀ x, Iris.Std.PartialMap.get? (M := VarMapF) vmap' x = none ↔ x ∉ bs ++ vars.map Prod.fst) := by
  induction vars generalizing vmap heap bs with
  | nil =>
    refine ⟨vmap, heap, [], rfl, rfl, ?_⟩
    simpa using hdom
  | cons hd rest ih =>
    rcases hd with ⟨x, sz⟩
    simp only [List.map_cons] at hnodup ⊢
    have hnodup' : (bs ++ [x] ++ rest.map Prod.fst).Nodup := by
      simpa [List.append_assoc] using hnodup
    have hx_not_bs : x ∉ bs := by
      intro hx
      have hsub := hnodup
      rw [List.nodup_append] at hsub
      exact hsub.2.2 x hx x (List.mem_cons_self ..) rfl
    have hget : Iris.Std.PartialMap.get? (M := VarMapF) vmap x = none :=
      (hdom x).mpr hx_not_bs
    let bi := (Mem.allocBlock heap (List.replicate sz .bot)).1
    let heap₁ := (Mem.allocBlock heap (List.replicate sz .bot)).2
    let vmap₁ := Iris.Std.PartialMap.insert (M := VarMapF) vmap x bi
    have hdom₁ : ∀ y, Iris.Std.PartialMap.get? (M := VarMapF) vmap₁ y = none ↔ y ∉ bs ++ [x] := by
      intro y
      rw [get?_varMap_insert, List.mem_append, List.mem_singleton, not_or]
      by_cases hyx : y = x
      · subst hyx; simp
      · simp [hyx, beq_false_of_ne hyx, hdom y]
    obtain ⟨vmap₂, heap₂, bis, halloc', hlen', hdom₂⟩ :=
      ih vmap₁ heap₁ (bs ++ [x]) hdom₁ hnodup'
    refine ⟨vmap₂, heap₂, bi :: bis, ?_, by simp [hlen'], by simpa [List.append_assoc] using hdom₂⟩
    simp only [allocLocals, hget]
    change allocLocals vmap₁ heap₁ rest = some (vmap₂, heap₂, bis) at halloc'
    rw [halloc']

/-- `initCallFrame` is total whenever `fd.params.length = argVals.length`
    and `(fd.params ++ fd.retVar :: fd.locals.map Prod.fst).Nodup`. -/
theorem initCallFrame_isSome_of_nodup (heap : Mem) (fd : FunDecl) (argVals : List PLVal)
    (hlen : fd.params.length = argVals.length)
    (hnodup : (fd.params ++ fd.retVar :: fd.locals.map Prod.fst).Nodup) :
    ∃ calleeEnv heap' localBlocks retBlock,
      initCallFrame heap fd argVals = some (calleeEnv, heap', localBlocks, retBlock) := by
  have hdom₀ : ∀ x, Iris.Std.PartialMap.get? (M := VarMapF) (∅ : VarMap) x = none ↔ x ∉ ([] : List Var) := by
    intro x
    rw [Iris.Std.LawfulPartialMap.get?_empty (M := VarMapF)]
    simp
  have hnodup_params : ([] ++ fd.params).Nodup := by
    simpa using (List.nodup_append.mp hnodup).1
  obtain ⟨vmap₁, heap₁, paramBlocks, hparams, _, hdom₁⟩ :=
    allocParams_isSome_of_nodup (∅ : VarMap) heap [] fd.params argVals hdom₀ hlen hnodup_params
  simp only [List.nil_append] at hdom₁
  obtain ⟨vmap₂, heap₂, retAndLocals, hlocals, hlen_rl, _⟩ :=
    allocLocals_isSome_of_nodup vmap₁ heap₁ fd.params ((fd.retVar, fd.retSz) :: fd.locals)
      hdom₁ (by simpa using hnodup)
  cases retAndLocals with
  | nil => simp at hlen_rl
  | cons retBlock localBlocks' =>
    refine ⟨fun x => Iris.Std.PartialMap.get? (M := VarMapF) vmap₂ x,
      heap₂, paramBlocks ++ localBlocks', retBlock, ?_⟩
    simp only [initCallFrame]
    change (do
      let (vmap₁, heap₁, paramBlocks) ← allocParams (∅ : VarMap) heap fd.params argVals
      let (vmap₂, heap₂, retAndLocalBlocks) ← allocLocals vmap₁ heap₁ ((fd.retVar, fd.retSz) :: fd.locals)
      match retAndLocalBlocks with
      | retBlock :: localBlocks =>
        let calleeEnv : VarEnv := fun x => Iris.Std.PartialMap.get? (M := VarMapF) vmap₂ x
        some (calleeEnv, heap₂, paramBlocks ++ localBlocks, retBlock)
      | [] => none) = _
    simp [hparams, hlocals]

end LeanDev.PL.Iris
