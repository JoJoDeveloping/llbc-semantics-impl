/-
  Equivalence between the fuel-indexed big-step semantics of `PL` (`LeanDev/PL/Semantics.lean`)
  and the small-step operational semantics of `PL.Iris` (`LeanDev/PL/Iris/Semantics.lean`).
-/
import LeanDev.PL.Metatheory
import LeanDev.PL.Iris.SemanticFacts

namespace LeanDev.PL.Iris

open Iris.ProgramLogic
open Iris.ProgramLogic.Language.Notation
open Iris.ProgramLogic.EctxLanguage.Notation

/-! ## Section 1: Equivalence for `Place`, `Operand`, and `Rval` -/

/-- Inversion of a step from `.proj (.val (.val u₀)) off`. -/
theorem Step.proj_normalVal_inv {u₀ : PLVal} {off : Nat} {σ : RtState} {e' : Expr} {σ' : RtState}
    (hs : Step (.proj (.val (.val u₀)) off) σ e' σ') :
    ∃ addr : Addr, u₀ = [.ptr addr] ∧ e' = .val (.val [.ptr (addr.shift off)]) ∧ σ' = σ := by
  have hhead := Step.single_hole_val_inv (Ki := .proj off) trivial hs
  generalize h_e : (EctxItem.proj off).fillItem (.val (.val u₀)) = e₀ at hhead
  cases hhead with
  | @projS addr _ _ =>
    simp only [EctxItem.fillItem, Expr.proj.injEq, Expr.val.injEq, RtVal.val.injEq] at h_e
    rcases h_e with ⟨rfl, rfl⟩
    exact ⟨addr, rfl, rfl, rfl⟩
  | @bubbleEff Ki _ _ _ _ he =>
    exact False.elim (EctxItem.fillItem_normalVal_ne_fillItem_eff (Ki₀ := .proj off) trivial (h_e.trans he))
  | _ => cases h_e

/-- Inversion of a step from `.load (.val (.val u₀)) sz`. -/
theorem Step.load_normalVal_inv {u₀ : PLVal} {sz : Nat} {σ : RtState} {e' : Expr} {σ' : RtState}
    (hs : Step (.load (.val (.val u₀)) sz) σ e' σ') :
    ∃ addr : Addr, ∃ v : PLVal,
      u₀ = [.ptr addr] ∧ σ.readSlice addr sz = some v ∧ e' = .val (.val v) ∧ σ' = σ := by
  have hhead := Step.single_hole_val_inv (Ki := .load sz) trivial hs
  generalize h_e : (EctxItem.load sz).fillItem (.val (.val u₀)) = e₀ at hhead
  cases hhead with
  | @loadS addr _ v _ hsl =>
    simp only [EctxItem.fillItem, Expr.load.injEq, Expr.val.injEq, RtVal.val.injEq] at h_e
    rcases h_e with ⟨rfl, rfl⟩
    exact ⟨addr, v, rfl, hsl, rfl, rfl⟩
  | @bubbleEff Ki _ _ _ _ he =>
    exact False.elim (EctxItem.fillItem_normalVal_ne_fillItem_eff (Ki₀ := .load sz) trivial (h_e.trans he))
  | _ => cases h_e

/-- Forward simulation for `ResolveAddr`:
    if `ResolveAddr Ω p addr`, then `toRuntimePlace Ω.getEnv? p` reduces to `.val (.val [.ptr addr])`. -/
theorem resolveAddr_to_steps {Ω : PL.State} {p : Place} {addr : Addr} {σ : RtState}
    (hheap : σ.heap = Ω.mem)
    (hres : ResolveAddr Ω p addr) :
    ∃ k, Steps k (toRuntimePlace Ω.getEnv? p) σ (.val (.val [.ptr addr])) σ := by
  induction hres with
  | base henv =>
    exact ⟨0, by simp [toRuntimePlace, henv]; exact .refl _ _⟩
  | @proj p₀ off addr₀ _ ih =>
    obtain ⟨k₀, hk₀⟩ := ih
    have hfill : Steps k₀ (.proj (toRuntimePlace Ω.getEnv? p₀) off) σ
        (.proj (.val (.val [.ptr addr₀])) off) σ :=
      hk₀.fillItem (.proj off)
    have hhead : Step (.proj (.val (.val [.ptr addr₀])) off) σ (.val (.val [.ptr (addr₀.shift off)])) σ :=
      Step.of_headStep .projS
    exact ⟨k₀ + 1, hfill.trans (Steps.one hhead)⟩
  | @deref p₀ addr₀ addr' _ hread ih =>
    obtain ⟨k₀, hk₀⟩ := ih
    have hfill : Steps k₀ (.load (toRuntimePlace Ω.getEnv? p₀) 1) σ
        (.load (.val (.val [.ptr addr₀])) 1) σ :=
      hk₀.fillItem (.load 1)
    have hread_σ : σ.readSlice addr₀ 1 = some [.ptr addr'] := by
      simpa [RtState.readSlice, hheap] using hread
    have hhead : Step (.load (.val (.val [.ptr addr₀])) 1) σ (.val (.val [.ptr addr'])) σ :=
      Step.of_headStep (.loadS hread_σ)
    exact ⟨k₀ + 1, hfill.trans (Steps.one hhead)⟩

/-- Backward simulation for `toRuntimePlace`:
    any reduction of `toRuntimePlace Ω.getEnv? p` to a value `.val v` leaves `σ` unchanged,
    produces a normal value `v = .val u`, and whenever `u = [.ptr addr]`, `ResolveAddr Ω p addr` holds. -/
theorem steps_toRuntimePlace_inv {k : Nat} {Ω : PL.State} {p : Place} {σ σ' : RtState} {v : RtVal}
    (hheap : σ.heap = Ω.mem)
    (hsteps : Steps k (toRuntimePlace Ω.getEnv? p) σ (.val v) σ') :
    σ' = σ ∧ ∃ u : PLVal, v = .val u ∧ (∀ addr : Addr, u = [.ptr addr] → ResolveAddr Ω p addr) := by
  induction p generalizing k v σ' with
  | var x =>
    simp only [toRuntimePlace] at hsteps
    cases henv : Ω.getEnv? x with
    | none =>
      rw [henv] at hsteps
      obtain ⟨_, heq, _⟩ := Steps.stuck_inv hsteps
      cases heq
    | some bi =>
      rw [henv] at hsteps
      obtain ⟨_, hval, hσ⟩ := Steps.val_inv hsteps
      injection hval with hval'
      refine ⟨hσ, [.ptr ⟨bi, 0⟩], hval', fun addr h => ?_⟩
      simp only [List.cons.injEq, Cell.ptr.injEq, and_true] at h
      subst h
      exact .base henv
  | proj p₀ off ih =>
    change Steps k ((EctxItem.proj off).fillItem (toRuntimePlace Ω.getEnv? p₀)) σ (.val v) σ' at hsteps
    obtain ⟨k₀, k_rem, v₀, σ₁, _, hk₀, hk_rem⟩ := Steps.fillItem_reaches_val (.proj off) hsteps
    obtain ⟨hσ₁, u₀, rfl, hres₀_fn⟩ := ih hk₀
    rw [hσ₁] at hk_rem
    cases hk_rem with
    | step hs hrest =>
      obtain ⟨addr₀, rfl, rfl, rfl⟩ := Step.proj_normalVal_inv hs
      obtain ⟨_, hval, hσ'⟩ := Steps.val_inv hrest
      injection hval with hval'
      refine ⟨hσ', [.ptr (addr₀.shift off)], hval', fun addr h => ?_⟩
      simp only [List.cons.injEq, Cell.ptr.injEq, and_true] at h
      subst h
      exact .proj (hres₀_fn addr₀ rfl)
  | deref p₀ ih =>
    change Steps k ((EctxItem.load 1).fillItem (toRuntimePlace Ω.getEnv? p₀)) σ (.val v) σ' at hsteps
    obtain ⟨k₀, k_rem, v₀, σ₁, _, hk₀, hk_rem⟩ := Steps.fillItem_reaches_val (.load 1) hsteps
    obtain ⟨hσ₁, u₀, rfl, hres₀_fn⟩ := ih hk₀
    rw [hσ₁] at hk_rem
    cases hk_rem with
    | step hs hrest =>
      obtain ⟨addr₀, u, rfl, hsl, rfl, rfl⟩ := Step.load_normalVal_inv hs
      obtain ⟨_, hval, hσ'⟩ := Steps.val_inv hrest
      injection hval with hval'
      refine ⟨hσ', u, hval', fun addr h => ?_⟩
      subst h
      have hread_Ω : Ω.readSlice addr₀ 1 = some [.ptr addr] := by
        simpa [RtState.readSlice, hheap] using hsl
      exact .deref (hres₀_fn addr₀ rfl) hread_Ω

/-- `toRuntimePlace env p` never diverges. -/
theorem not_smallStepDiverges_toRuntimePlace (env : VarEnv) (p : Place) (σ : RtState) :
    ¬ SmallStepDiverges (toRuntimePlace env p) σ := by
  induction p generalizing σ with
  | var x =>
    simp only [toRuntimePlace]
    cases env x with
    | none => exact SmallStepDiverges.not_stuck
    | some _ => exact SmallStepDiverges.not_of_val
  | proj p₀ off ih =>
    intro hdiv
    rcases SmallStepDiverges.fillItem_inv (.proj off) hdiv with hdiv₀ | ⟨_, _, _, _, hdiv_rem⟩
    · exact ih σ hdiv₀
    · exact SmallStepDiverges.not_single_hole_val (Ki := .proj off) trivial hdiv_rem
  | deref p₀ ih =>
    intro hdiv
    rcases SmallStepDiverges.fillItem_inv (.load 1) hdiv with hdiv₀ | ⟨_, _, _, _, hdiv_rem⟩
    · exact ih σ hdiv₀
    · exact SmallStepDiverges.not_single_hole_val (Ki := .load 1) trivial hdiv_rem

/-- Forward simulation for `ReadPlace`:
    if `ReadPlace Ω p sz v`, then `.load (toRuntimePlace Ω.getEnv? p) sz` reduces to `.val (.val v)`. -/
theorem readPlace_to_steps {Ω : PL.State} {p : Place} {sz : Nat} {v : PLVal} {σ : RtState}
    (hheap : σ.heap = Ω.mem)
    (hread : ReadPlace Ω p sz v) :
    ∃ k, Steps k (.load (toRuntimePlace Ω.getEnv? p) sz) σ (.val (.val v)) σ := by
  cases hread with
  | @mk addr hres hsl =>
    obtain ⟨k₀, hk₀⟩ := resolveAddr_to_steps hheap hres
    have hfill : Steps k₀ (.load (toRuntimePlace Ω.getEnv? p) sz) σ
        (.load (.val (.val [.ptr addr])) sz) σ :=
      hk₀.fillItem (.load sz)
    have hsl_σ : σ.readSlice addr sz = some v := by
      simpa [RtState.readSlice, hheap] using hsl
    have hhead : Step (.load (.val (.val [.ptr addr])) sz) σ (.val (.val v)) σ :=
      Step.of_headStep (.loadS hsl_σ)
    exact ⟨k₀ + 1, hfill.trans (Steps.one hhead)⟩

/-- Backward simulation for `ReadPlace`:
    if `.load (toRuntimePlace Ω.getEnv? p) sz` reduces to `.val v`, then `σ' = σ` and `ReadPlace Ω p sz u`. -/
theorem steps_load_to_readPlace {k : Nat} {Ω : PL.State} {p : Place} {sz : Nat} {σ σ' : RtState} {v : RtVal}
    (hheap : σ.heap = Ω.mem)
    (hsteps : Steps k (.load (toRuntimePlace Ω.getEnv? p) sz) σ (.val v) σ') :
    σ' = σ ∧ ∃ u : PLVal, v = .val u ∧ ReadPlace Ω p sz u := by
  change Steps k ((EctxItem.load sz).fillItem (toRuntimePlace Ω.getEnv? p)) σ (.val v) σ' at hsteps
  obtain ⟨k₀, k_rem, v₀, σ₁, _, hk₀, hk_rem⟩ := Steps.fillItem_reaches_val (.load sz) hsteps
  obtain ⟨hσ₁, u₀, rfl, hres_fn⟩ := steps_toRuntimePlace_inv hheap hk₀
  rw [hσ₁] at hk_rem
  cases hk_rem with
  | step hs hrest =>
    obtain ⟨addr, u, rfl, hsl, rfl, rfl⟩ := Step.load_normalVal_inv hs
    obtain ⟨_, hval, hσ'⟩ := Steps.val_inv hrest
    injection hval with hval'
    have hsl_Ω : Ω.readSlice addr sz = some u := by
      simpa [RtState.readSlice, hheap] using hsl
    exact ⟨hσ', u, hval', ⟨hres_fn addr rfl, hsl_Ω⟩⟩

/-- Any value produced by `EvalOp Ω op v Ω'` has length equal to `op.sizeof`. -/
theorem _root_.LeanDev.PL.EvalOp.length_eq {Ω Ω' : PL.State} {op : Operand} {v : PLVal}
    (h : EvalOp Ω op v Ω') : v.length = op.sizeof := by
  induction h with
  | copy hread => exact hread.length_eq
  | const _ => rfl
  | sumLeft _ ih | sumRight _ ih => simp [Operand.sizeof, sumPad, ih]; omega
  | pair _ _ ih₀ ih₁ => simp [Operand.sizeof, ih₀, ih₁]

/-- `op.sumPad otherSz` matches `sumPad v otherSz` whenever `EvalOp Ω op v Ω'`. -/
theorem _root_.LeanDev.PL.EvalOp.sumPad_eq {Ω Ω' : PL.State} {op : Operand} {v : PLVal}
    (h : EvalOp Ω op v Ω') (otherSz : Nat) :
    op.sumPad otherSz = sumPad v otherSz := by
  simp [Operand.sumPad, sumPad, h.length_eq]

/-- Forward step composition for `.splat e₀ e₁`. -/
theorem Steps.splat {k₀ k₁ : Nat} {e₀ e₁ : Expr} {v₀ v₁ : PLVal} {σ : RtState}
    (h₀ : Steps k₀ e₀ σ (.val (.val v₀)) σ)
    (h₁ : Steps k₁ e₁ σ (.val (.val v₁)) σ) :
    Steps (k₀ + k₁ + 1) (.splat e₀ e₁) σ (.val (.val (v₀ ++ v₁))) σ :=
  ((h₀.fillItem (.splatL e₁)).trans (h₁.fillItem (.splatR v₀))).trans
    (Steps.one (Step.of_headStep .splatS))

/-- Backward step inversion for `.splat e₀ e₁`. -/
theorem Steps.splat_inv {k : Nat} {e₀ e₁ : Expr} {σ σ' : RtState} {v : RtVal}
    {P₀ P₁ : PLVal → Prop}
    (hsteps : Steps k (.splat e₀ e₁) σ (.val v) σ')
    (ih₀ : ∀ {k₀ v₀ σ₁}, Steps k₀ e₀ σ (.val v₀) σ₁ → σ₁ = σ ∧ ∃ u₀, v₀ = .val u₀ ∧ P₀ u₀)
    (ih₁ : ∀ {k₁ v₁ σ₂}, Steps k₁ e₁ σ (.val v₁) σ₂ → σ₂ = σ ∧ ∃ u₁, v₁ = .val u₁ ∧ P₁ u₁) :
    σ' = σ ∧ ∃ u, v = .val u ∧ ∃ u₀ u₁, u = u₀ ++ u₁ ∧ P₀ u₀ ∧ P₁ u₁ := by
  change Steps k ((EctxItem.splatL e₁).fillItem e₀) σ (.val v) σ' at hsteps
  obtain ⟨k₀, k_rem₀, v₀, σ₁, _, hk₀, hk_rem₀⟩ := Steps.fillItem_reaches_val (.splatL e₁) hsteps
  obtain ⟨hσ₁, u₀, rfl, hp₀⟩ := ih₀ hk₀
  rw [hσ₁] at hk_rem₀
  change Steps k_rem₀ ((EctxItem.splatR u₀).fillItem e₁) σ (.val v) σ' at hk_rem₀
  obtain ⟨k₁, k_rem₁, v₁, σ₂, _, hk₁, hk_rem₁⟩ := Steps.fillItem_reaches_val (.splatR u₀) hk_rem₀
  obtain ⟨hσ₂, u₁, rfl, hp₁⟩ := ih₁ hk₁
  rw [hσ₂] at hk_rem₁
  have hstep : Steps 1 (.splat (.val (.val u₀)) (.val (.val u₁))) σ (.val (.val (u₀ ++ u₁))) σ :=
    Steps.one (Step.of_headStep .splatS)
  obtain ⟨_, hval, hσ'⟩ := Steps.deterministic_val hk_rem₁ hstep
  exact ⟨hσ', u₀ ++ u₁, hval, u₀, u₁, rfl, hp₀, hp₁⟩

/-- Backward step inversion for a constant normal value `.val (.val u_const)`. -/
theorem Steps.val_const_inv {k : Nat} {u_const : PLVal} {σ σ' : RtState} {v : RtVal}
    (hsteps : Steps k (.val (.val u_const)) σ (.val v) σ') :
    σ' = σ ∧ ∃ u, v = .val u ∧ u = u_const := by
  obtain ⟨_, hval, hσ'⟩ := Steps.val_inv hsteps
  injection hval with hval'
  exact ⟨hσ', u_const, hval', rfl⟩

/-- Forward simulation for `EvalOp`:
    if `EvalOp Ω op v Ω'`, then `toRuntimeOperand Ω.getEnv? op` reduces to `.val (.val v)` leaving `σ` unchanged. -/
theorem evalOp_to_steps {Ω Ω' : PL.State} {op : Operand} {v : PLVal} {σ : RtState}
    (hheap : σ.heap = Ω.mem)
    (heval : EvalOp Ω op v Ω') :
    ∃ k, Steps k (toRuntimeOperand Ω.getEnv? op) σ (.val (.val v)) σ := by
  induction heval with
  | copy hread =>
    exact readPlace_to_steps hheap hread
  | const l =>
    exact ⟨0, .refl _ _⟩
  | @sumLeft Ω₀ _ op₀ sz₁ v₀ heval₀ ih =>
    obtain ⟨k₀, hk₀⟩ := ih hheap
    have hpad : Steps 0 (.val (.val (op₀.sumPad sz₁))) σ (.val (.val (sumPad v₀ sz₁))) σ := by
      rw [heval₀.sumPad_eq sz₁]; exact .refl _ _
    exact ⟨_, (Steps.refl (.val (.val [.false])) σ).splat (hk₀.splat hpad)⟩
  | @sumRight Ω₀ _ op₀ sz₀ v₀ heval₀ ih =>
    obtain ⟨k₀, hk₀⟩ := ih hheap
    have hpad : Steps 0 (.val (.val (op₀.sumPad sz₀))) σ (.val (.val (sumPad v₀ sz₀))) σ := by
      rw [heval₀.sumPad_eq sz₀]; exact .refl _ _
    exact ⟨_, (Steps.refl (.val (.val [.true])) σ).splat (hk₀.splat hpad)⟩
  | @pair Ω₀ Ω₁ Ω₂ op₀ op₁ v₀ v₁ heval₀ _ ih₀ ih₁ =>
    have hΩ₁ : Ω₁ = Ω₀ := heval₀.state_eq
    rw [hΩ₁] at ih₁
    obtain ⟨k₀, hk₀⟩ := ih₀ hheap
    obtain ⟨k₁, hk₁⟩ := ih₁ hheap
    exact ⟨_, hk₀.splat hk₁⟩

/-- Backward simulation for `EvalOp`:
    if `toRuntimeOperand Ω.getEnv? op` reduces to `.val v`, then `σ' = σ` and `EvalOp Ω op u Ω`. -/
theorem steps_to_evalOp {k : Nat} {Ω : PL.State} {op : Operand} {σ σ' : RtState} {v : RtVal}
    (hheap : σ.heap = Ω.mem)
    (hsteps : Steps k (toRuntimeOperand Ω.getEnv? op) σ (.val v) σ') :
    σ' = σ ∧ ∃ u : PLVal, v = .val u ∧ EvalOp Ω op u Ω := by
  induction op generalizing k v σ' with
  | copy p sz =>
    obtain ⟨hσ', u, rfl, hread⟩ := steps_load_to_readPlace hheap hsteps
    exact ⟨hσ', u, rfl, .copy hread⟩
  | lit l =>
    obtain ⟨_, hval, hσ'⟩ := Steps.val_inv hsteps
    injection hval with hval'
    exact ⟨hσ', [.lit l], hval', .const l⟩
  | left op₀ sz₁ ih =>
    obtain ⟨hσ', _, rfl, _, _, rfl, rfl, u₀, _, rfl, heval₀, rfl⟩ :=
      Steps.splat_inv hsteps Steps.val_const_inv
        (fun hk => Steps.splat_inv hk ih Steps.val_const_inv)
    rw [heval₀.sumPad_eq sz₁]
    exact ⟨hσ', _, rfl, .sumLeft heval₀⟩
  | right op₀ sz₀ ih =>
    obtain ⟨hσ', _, rfl, _, _, rfl, rfl, u₀, _, rfl, heval₀, rfl⟩ :=
      Steps.splat_inv hsteps Steps.val_const_inv
        (fun hk => Steps.splat_inv hk ih Steps.val_const_inv)
    rw [heval₀.sumPad_eq sz₀]
    exact ⟨hσ', _, rfl, .sumRight heval₀⟩
  | pair op₀ op₁ ih₀ ih₁ =>
    obtain ⟨hσ', _, rfl, u₀, u₁, rfl, heval₀, heval₁⟩ := Steps.splat_inv hsteps ih₀ ih₁
    exact ⟨hσ', u₀ ++ u₁, rfl, .pair heval₀ heval₁⟩

/-- Non-divergence of `.splat e₀ e₁` when neither `e₀` nor `e₁` diverges. -/
theorem SmallStepDiverges.not_splat {e₀ e₁ : Expr}
    (ih₀ : ∀ σ, ¬ SmallStepDiverges e₀ σ)
    (ih₁ : ∀ σ, ¬ SmallStepDiverges e₁ σ)
    (σ : RtState) :
    ¬ SmallStepDiverges (.splat e₀ e₁) σ := by
  intro hdiv
  rcases SmallStepDiverges.fillItem_inv (.splatL e₁) hdiv with hdiv₀ | ⟨_, v₀, σ₁, _, hdiv_rem⟩
  · exact ih₀ σ hdiv₀
  · cases v₀ with
    | eff eff =>
      have hstep : Step (.splat (.val (.eff eff)) e₁) σ₁ (.val (.eff eff)) σ₁ :=
        Step.of_headStep (HeadStep.bubbleEff (Ki := .splatL e₁) rfl rfl)
      exact SmallStepDiverges.not_of_val (hdiv_rem.of_step hstep)
    | val u₀ =>
      rcases SmallStepDiverges.fillItem_inv (.splatR u₀) hdiv_rem with hdiv₁ | ⟨_, _, _, _, hdiv_rem₂⟩
      · exact ih₁ σ₁ hdiv₁
      · exact SmallStepDiverges.not_single_hole_val (Ki := .splatR u₀) trivial hdiv_rem₂

/-- `toRuntimeOperand env op` never diverges. -/
theorem not_smallStepDiverges_toRuntimeOperand (env : VarEnv) (op : Operand) (σ : RtState) :
    ¬ SmallStepDiverges (toRuntimeOperand env op) σ := by
  induction op generalizing σ with
  | copy p sz =>
    intro hdiv
    rcases SmallStepDiverges.fillItem_inv (.load sz) hdiv with hdiv₀ | ⟨_, _, _, _, hdiv_rem⟩
    · exact not_smallStepDiverges_toRuntimePlace env p σ hdiv₀
    · exact SmallStepDiverges.not_single_hole_val (Ki := .load sz) trivial hdiv_rem
  | lit _ => exact SmallStepDiverges.not_of_val
  | left op₀ sz₁ ih =>
    exact SmallStepDiverges.not_splat (fun _ => SmallStepDiverges.not_of_val)
      (SmallStepDiverges.not_splat ih (fun _ => SmallStepDiverges.not_of_val)) σ
  | right op₀ sz₀ ih =>
    exact SmallStepDiverges.not_splat (fun _ => SmallStepDiverges.not_of_val)
      (SmallStepDiverges.not_splat ih (fun _ => SmallStepDiverges.not_of_val)) σ
  | pair op₀ op₁ ih₀ ih₁ =>
    exact SmallStepDiverges.not_splat ih₀ ih₁ σ

/-- Forward simulation for `EvalRval`:
    if `EvalRval Ω rv v Ω'`, then `toRuntimeRval Ω.getEnv? rv` reduces to `.val (.val v)` leaving `σ` unchanged. -/
theorem evalRval_to_steps {Ω Ω' : PL.State} {rv : Rval} {v : PLVal} {σ : RtState}
    (hheap : σ.heap = Ω.mem)
    (heval : EvalRval Ω rv v Ω') :
    ∃ k, Steps k (toRuntimeRval Ω.getEnv? rv) σ (.val (.val v)) σ := by
  cases heval with
  | op hop => exact evalOp_to_steps hheap hop
  | @pointer p addr hres =>
    obtain ⟨k₀, hk₀⟩ := resolveAddr_to_steps hheap hres
    have hstep : Step (.proj (.val (.val [.ptr addr])) 0) σ (.val (.val [.ptr addr])) σ := by
      have hs := Step.of_headStep (HeadStep.projS (addr := addr) (off := 0) (σ := σ))
      simpa [Addr.shift] using hs
    exact ⟨k₀ + 1, (hk₀.fillItem (.proj 0)).trans (Steps.one hstep)⟩
  | unOpNeg hop =>
    obtain ⟨k₀, hk₀⟩ := evalOp_to_steps hheap hop
    exact ⟨k₀ + 1, (hk₀.fillItem (.unop .neg)).trans (Steps.one (Step.of_headStep .unopS))⟩
  | unOpNot hop =>
    obtain ⟨k₀, hk₀⟩ := evalOp_to_steps hheap hop
    exact ⟨k₀ + 1, (hk₀.fillItem (.unop .not)).trans (Steps.one (Step.of_headStep .unopS))⟩
  | binOpAdd hop₀ hop₁ =>
    have hΩ₁ := hop₀.state_eq; rw [hΩ₁] at hop₁
    obtain ⟨k₀, hk₀⟩ := evalOp_to_steps hheap hop₀
    obtain ⟨k₁, hk₁⟩ := evalOp_to_steps hheap hop₁
    exact ⟨k₀ + k₁ + 1,
      ((hk₀.fillItem (.binopL .add _)).trans (hk₁.fillItem (.binopR .add _))).trans
        (Steps.one (Step.of_headStep .binopS))⟩
  | binOpSub hop₀ hop₁ =>
    have hΩ₁ := hop₀.state_eq; rw [hΩ₁] at hop₁
    obtain ⟨k₀, hk₀⟩ := evalOp_to_steps hheap hop₀
    obtain ⟨k₁, hk₁⟩ := evalOp_to_steps hheap hop₁
    exact ⟨k₀ + k₁ + 1,
      ((hk₀.fillItem (.binopL .sub _)).trans (hk₁.fillItem (.binopR .sub _))).trans
        (Steps.one (Step.of_headStep .binopS))⟩
  | binOpMul hop₀ hop₁ =>
    have hΩ₁ := hop₀.state_eq; rw [hΩ₁] at hop₁
    obtain ⟨k₀, hk₀⟩ := evalOp_to_steps hheap hop₀
    obtain ⟨k₁, hk₁⟩ := evalOp_to_steps hheap hop₁
    exact ⟨k₀ + k₁ + 1,
      ((hk₀.fillItem (.binopL .mul _)).trans (hk₁.fillItem (.binopR .mul _))).trans
        (Steps.one (Step.of_headStep .binopS))⟩
  | binOpLe hop₀ hop₁ =>
    have hΩ₁ := hop₀.state_eq; rw [hΩ₁] at hop₁
    obtain ⟨k₀, hk₀⟩ := evalOp_to_steps hheap hop₀
    obtain ⟨k₁, hk₁⟩ := evalOp_to_steps hheap hop₁
    exact ⟨k₀ + k₁ + 1,
      ((hk₀.fillItem (.binopL .le _)).trans (hk₁.fillItem (.binopR .le _))).trans
        (Steps.one (Step.of_headStep .binopS))⟩
  | binOpEq hop₀ hop₁ =>
    have hΩ₁ := hop₀.state_eq; rw [hΩ₁] at hop₁
    obtain ⟨k₀, hk₀⟩ := evalOp_to_steps hheap hop₀
    obtain ⟨k₁, hk₁⟩ := evalOp_to_steps hheap hop₁
    exact ⟨k₀ + k₁ + 1,
      ((hk₀.fillItem (.binopL .eq _)).trans (hk₁.fillItem (.binopR .eq _))).trans
        (Steps.one (Step.of_headStep .binopS))⟩

/-- Backward simulation for `EvalRval`:
    if `toRuntimeRval Ω.getEnv? rv` reduces to `.val v`, then `σ' = σ` and `EvalRval Ω rv u Ω`. -/
theorem steps_to_evalRval {k : Nat} {Ω : PL.State} {rv : Rval} {σ σ' : RtState} {v : RtVal}
    (hheap : σ.heap = Ω.mem)
    (hsteps : Steps k (toRuntimeRval Ω.getEnv? rv) σ (.val v) σ') :
    σ' = σ ∧ ∃ u : PLVal, v = .val u ∧ EvalRval Ω rv u Ω := by
  cases rv with
  | op o =>
    obtain ⟨hσ', u, rfl, hop⟩ := steps_to_evalOp hheap hsteps
    exact ⟨hσ', u, rfl, .op hop⟩
  | rawPtr p =>
    change Steps k ((EctxItem.proj 0).fillItem (toRuntimePlace Ω.getEnv? p)) σ (.val v) σ' at hsteps
    obtain ⟨k₀, k_rem, v₀, σ₁, _, hk₀, hk_rem⟩ := Steps.fillItem_reaches_val (.proj 0) hsteps
    obtain ⟨hσ₁, u₀, rfl, hres_fn⟩ := steps_toRuntimePlace_inv hheap hk₀
    rw [hσ₁] at hk_rem
    cases hk_rem with
    | step hs hrest =>
      obtain ⟨addr, rfl, rfl, rfl⟩ := Step.proj_normalVal_inv hs
      obtain ⟨_, hval, hσ'⟩ := Steps.val_inv hrest
      injection hval with hval'
      have hshift : addr.shift 0 = addr := by cases addr; simp [Addr.shift]
      rw [hshift] at hval'
      exact ⟨hσ', [.ptr addr], hval', .pointer (hres_fn addr rfl)⟩
  | unop uop o =>
    change Steps k ((EctxItem.unop uop).fillItem (toRuntimeOperand Ω.getEnv? o)) σ (.val v) σ' at hsteps
    obtain ⟨k₀, k_rem, v₀, σ₁, _, hk₀, hk_rem⟩ := Steps.fillItem_reaches_val (.unop uop) hsteps
    obtain ⟨hσ₁, u₀, rfl, hop⟩ := steps_to_evalOp hheap hk₀
    rw [hσ₁] at hk_rem
    cases hk_rem with
    | step hs hrest =>
      have hhead := Step.single_hole_val_inv (Ki := .unop uop) trivial hs
      generalize h_e : (EctxItem.unop uop).fillItem (.val (.val u₀)) = e₀ at hhead
      cases hhead with
      | @unopS _ n =>
        simp only [EctxItem.fillItem, Expr.unop.injEq, Expr.val.injEq, RtVal.val.injEq] at h_e
        rcases h_e with ⟨rfl, rfl⟩
        obtain ⟨_, hval, hσ'⟩ := Steps.val_inv hrest
        injection hval with hval'
        cases uop with
        | neg => exact ⟨hσ', _, hval', .unOpNeg hop⟩
        | not => exact ⟨hσ', _, hval', .unOpNot hop⟩
      | @bubbleEff Ki _ _ _ _ he =>
        exact False.elim (EctxItem.fillItem_normalVal_ne_fillItem_eff (Ki₀ := .unop uop) trivial (h_e.trans he))
      | _ => cases h_e
  | binop bop o₀ o₁ =>
    change Steps k ((EctxItem.binopL bop (toRuntimeOperand Ω.getEnv? o₁)).fillItem (toRuntimeOperand Ω.getEnv? o₀)) σ (.val v) σ' at hsteps
    obtain ⟨k₀, k_rem₀, v₀, σ₁, _, hk₀, hk_rem₀⟩ := Steps.fillItem_reaches_val (.binopL bop _) hsteps
    obtain ⟨hσ₁, u₀, rfl, hop₀⟩ := steps_to_evalOp hheap hk₀
    rw [hσ₁] at hk_rem₀
    change Steps k_rem₀ ((EctxItem.binopR bop u₀).fillItem (toRuntimeOperand Ω.getEnv? o₁)) σ (.val v) σ' at hk_rem₀
    obtain ⟨k₁, k_rem₁, v₁, σ₂, _, hk₁, hk_rem₁⟩ := Steps.fillItem_reaches_val (.binopR bop u₀) hk_rem₀
    obtain ⟨hσ₂, u₁, rfl, hop₁⟩ := steps_to_evalOp hheap hk₁
    rw [hσ₂] at hk_rem₁
    cases hk_rem₁ with
    | step hs hrest =>
      have hhead := Step.single_hole_val_inv (Ki := .binopR bop u₀) trivial hs
      generalize h_e : (EctxItem.binopR bop u₀).fillItem (.val (.val u₁)) = e₀ at hhead
      cases hhead with
      | @binopS _ n₀ n₁ =>
        simp only [EctxItem.fillItem, Expr.binop.injEq, Expr.val.injEq, RtVal.val.injEq] at h_e
        rcases h_e with ⟨rfl, rfl, rfl⟩
        obtain ⟨_, hval, hσ'⟩ := Steps.val_inv hrest
        injection hval with hval'
        cases bop with
        | add => exact ⟨hσ', _, hval', .binOpAdd hop₀ hop₁⟩
        | sub => exact ⟨hσ', _, hval', .binOpSub hop₀ hop₁⟩
        | mul => exact ⟨hσ', _, hval', .binOpMul hop₀ hop₁⟩
        | le  => exact ⟨hσ', _, hval', .binOpLe hop₀ hop₁⟩
        | eq  => exact ⟨hσ', _, hval', .binOpEq hop₀ hop₁⟩
      | @bubbleEff Ki _ _ _ _ he =>
        exact False.elim (EctxItem.fillItem_normalVal_ne_fillItem_eff (Ki₀ := .binopR bop u₀) trivial (h_e.trans he))
      | _ => cases h_e

/-- `toRuntimeRval env rv` never diverges. -/
theorem not_smallStepDiverges_toRuntimeRval (env : VarEnv) (rv : Rval) (σ : RtState) :
    ¬ SmallStepDiverges (toRuntimeRval env rv) σ := by
  cases rv with
  | op o => exact not_smallStepDiverges_toRuntimeOperand env o σ
  | rawPtr p =>
    intro hdiv
    rcases SmallStepDiverges.fillItem_inv (.proj 0) hdiv with hdiv₀ | ⟨_, _, _, _, hdiv_rem⟩
    · exact not_smallStepDiverges_toRuntimePlace env p σ hdiv₀
    · exact SmallStepDiverges.not_single_hole_val (Ki := .proj 0) trivial hdiv_rem
  | unop uop o =>
    intro hdiv
    rcases SmallStepDiverges.fillItem_inv (.unop uop) hdiv with hdiv₀ | ⟨_, _, _, _, hdiv_rem⟩
    · exact not_smallStepDiverges_toRuntimeOperand env o σ hdiv₀
    · exact SmallStepDiverges.not_single_hole_val (Ki := .unop uop) trivial hdiv_rem
  | binop bop o₀ o₁ =>
    intro hdiv
    rcases SmallStepDiverges.fillItem_inv (.binopL bop (toRuntimeOperand env o₁)) hdiv with hdiv₀ | ⟨_, v₀, σ₁, _, hdiv_rem⟩
    · exact not_smallStepDiverges_toRuntimeOperand env o₀ σ hdiv₀
    · cases v₀ with
      | eff eff =>
        have hstep : Step (.binop bop (.val (.eff eff)) (toRuntimeOperand env o₁)) σ₁ (.val (.eff eff)) σ₁ :=
          Step.of_headStep (HeadStep.bubbleEff (Ki := .binopL bop (toRuntimeOperand env o₁)) rfl rfl)
        exact SmallStepDiverges.not_of_val (hdiv_rem.of_step hstep)
      | val u₀ =>
        rcases SmallStepDiverges.fillItem_inv (.binopR bop u₀) hdiv_rem with hdiv₁ | ⟨_, _, _, _, hdiv_rem₂⟩
        · exact not_smallStepDiverges_toRuntimeOperand env o₁ σ₁ hdiv₁
        · exact SmallStepDiverges.not_single_hole_val (Ki := .binopR bop u₀) trivial hdiv_rem₂

/-! ## Section 3: Call Frame Equivalence (`PassArgs` / `InitVars` / `DropVars` / `PopReturn` ↔ `initCallFrame` / `popCallFrame`) -/

/-- A `PL.State` has no negative stack frames (`sv.frame < 0`) bound in `Ω.env`.
    Holds for `State.empty`, `FunDecl.initState`, and every active state during `StepEvalStmt`. -/
def State.NoNegFrames (Ω : PL.State) : Prop :=
  ∀ sv : ScopedVar, sv.frame < 0 → Ω.getScopedEnv? sv = none

theorem State.NoNegFrames.empty : State.NoNegFrames PL.State.empty := by
  intro sv _; simp

theorem State.NoNegFrames.of_env_eq {Ω₁ Ω₂ : PL.State}
    (h : State.NoNegFrames Ω₁) (henv : Ω₂.env = Ω₁.env) :
    State.NoNegFrames Ω₂ := by
  intro sv hsv
  change Iris.Std.PartialMap.get? (M := EnvF) Ω₂.env sv = none
  rw [henv]
  exact h sv hsv

theorem State.NoNegFrames.setMem {Ω : PL.State} (h : State.NoNegFrames Ω) (bi : BlockId) (v : PLVal) :
    State.NoNegFrames (Ω.setMem bi v) :=
  h.of_env_eq rfl

theorem State.ext {Ω₁ Ω₂ : PL.State} (henv : Ω₁.env = Ω₂.env) (hmem : Ω₁.mem = Ω₂.mem) : Ω₁ = Ω₂ := by
  cases Ω₁; cases Ω₂; dsimp at henv hmem; subst henv; subst hmem; rfl

theorem State.env_eq_of_writeSlice {Ω Ω' : PL.State} {addr : Addr} {v : PLVal}
    (hw : Ω.writeSlice addr v = some Ω') :
    Ω'.env = Ω.env := by
  simp only [PL.State.writeSlice] at hw
  cases hmem : Ω.getMem? addr.blockId with
  | none => rw [hmem] at hw; cases hw
  | some cells =>
    rw [hmem] at hw
    simp only [] at hw
    cases hset : PLVal.setSlice cells addr.offset v with
    | none => rw [hset] at hw; cases hw
    | some cells' =>
      rw [hset] at hw
      injection hw with hw'
      subst hw'
      rfl

theorem State.NoNegFrames.of_writeSlice {Ω Ω' : PL.State} {addr : Addr} {v : PLVal}
    (h : State.NoNegFrames Ω) (hw : Ω.writeSlice addr v = some Ω') :
    State.NoNegFrames Ω' :=
  h.of_env_eq (State.env_eq_of_writeSlice hw)

/-- Association-list lookup for `(Var × BlockId)` bindings. -/
def lookupVarBlock : List (Var × BlockId) → Var → Option BlockId
  | [], _ => none
  | (y, bi) :: rest, x => if x == y then some bi else lookupVarBlock rest x

@[simp]
theorem lookupVarBlock_nil (x : Var) : lookupVarBlock [] x = none := rfl

@[simp]
theorem lookupVarBlock_cons (y : Var) (bi : BlockId) (rest : List (Var × BlockId)) (x : Var) :
    lookupVarBlock ((y, bi) :: rest) x = if x == y then some bi else lookupVarBlock rest x := rfl

theorem lookupVarBlock_eq_none_iff {bs : List (Var × BlockId)} {x : Var} :
    lookupVarBlock bs x = none ↔ x ∉ bs.map Prod.fst := by
  induction bs with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨y, bi⟩
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy, beq_false_of_ne hxy, ih]

theorem lookupVarBlock_append_singleton {bs : List (Var × BlockId)} {x : Var} {bi : BlockId}
    (hnone : lookupVarBlock bs x = none) (y : Var) :
    lookupVarBlock (bs ++ [(x, bi)]) y = if y == x then some bi else lookupVarBlock bs y := by
  induction bs with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨z, b⟩
    simp only [lookupVarBlock_cons] at hnone ⊢
    by_cases hxz : x = z
    · subst hxz; simp at hnone
    · simp only [beq_false_of_ne hxz, Bool.false_eq_true, ↓reduceIte] at hnone
      by_cases hyz : y = z
      · subst hyz
        have hyx : (y == x) = false := beq_false_of_ne (Ne.symm hxz)
        simp [hyx]
      · simp [beq_false_of_ne hyz, ih hnone]

theorem lookupVarBlock_swap_middle {bs₁ bs₂ : List (Var × BlockId)} {r : Var} {rb : BlockId}
    (hnodup : ((bs₁ ++ (r, rb) :: bs₂).map Prod.fst).Nodup) (y : Var) :
    lookupVarBlock (bs₁ ++ (r, rb) :: bs₂) y = lookupVarBlock ((bs₁ ++ bs₂) ++ [(r, rb)]) y := by
  induction bs₁ with
  | nil =>
    simp only [List.nil_append, List.map_cons, List.nodup_cons] at hnodup ⊢
    have hr_none : lookupVarBlock bs₂ r = none := lookupVarBlock_eq_none_iff.mpr hnodup.1
    exact (lookupVarBlock_append_singleton hr_none y).symm
  | cons hd tl ih =>
    rcases hd with ⟨z, b⟩
    simp only [List.cons_append, List.map_cons, List.nodup_cons] at hnodup ⊢
    by_cases hyz : y = z
    · subst hyz; simp
    · simp [beq_false_of_ne hyz, ih hnodup.2]

theorem nodup_swap_middle {bs₁ bs₂ : List (Var × BlockId)} {r : Var} {rb : BlockId}
    (hnodup : ((bs₁ ++ (r, rb) :: bs₂).map Prod.fst).Nodup) :
    (((bs₁ ++ bs₂) ++ [(r, rb)]).map Prod.fst).Nodup := by
  induction bs₁ with
  | nil =>
    simp only [List.nil_append, List.map_cons, List.nodup_cons, List.map_append, List.nodup_append,
      List.map_nil, List.nodup_nil, List.mem_singleton, forall_eq] at hnodup ⊢
    exact ⟨hnodup.2, by simp, fun a ha h => hnodup.1 (h ▸ ha)⟩
  | cons hd tl ih =>
    simp only [List.cons_append, List.map_cons, List.nodup_cons] at hnodup ⊢
    refine ⟨?_, ih hnodup.2⟩
    have h1 := hnodup.1
    simp only [List.map_append, List.mem_append, List.map_cons, List.mem_cons,
      List.map_nil, List.mem_nil_iff, or_false] at h1 ⊢
    intro h
    rcases h with (h₁ | h₂) | rfl
    · exact h1 (Or.inl h₁)
    · exact h1 (Or.inr (Or.inr h₂))
    · exact h1 (Or.inr (Or.inl rfl))

theorem evalArgs_deterministic {Ω : PL.State} {args : List Operand} {vs₁ vs₂ : List PLVal}
    (h₁ : List.Forall₂ (fun op v => EvalOp Ω op v Ω) args vs₁)
    (h₂ : List.Forall₂ (fun op v => EvalOp Ω op v Ω) args vs₂) :
    vs₁ = vs₂ := by
  induction h₁ generalizing vs₂ with
  | nil => cases h₂; rfl
  | cons hop₁ _ ih =>
    cases h₂ with
    | cons hop₂ hrest₂ =>
      obtain ⟨rfl, _⟩ := hop₁.deterministic hop₂
      rw [ih hrest₂]

/-- Forward simulation for `EvalOp` across a list of call argument operands. -/
theorem evalArgs_to_steps {Ω : PL.State} {args : List Operand} {argVals : List PLVal}
    {fnName : FunName} {σ : RtState} (before : List PLVal)
    (hheap : σ.heap = Ω.mem)
    (hargs : List.Forall₂ (fun op v => EvalOp Ω op v Ω) args argVals) :
    ∃ k, Steps k (.call fnName (EctxItem.valExprs before ++ args.map (toRuntimeOperand Ω.getEnv?))) σ
        (.call fnName (EctxItem.valExprs (before ++ argVals))) σ := by
  induction hargs generalizing before with
  | nil =>
    simp only [List.map_nil, List.append_nil]
    exact ⟨0, .refl _ _⟩
  | @cons op v args' argVals' hop _ ih =>
    obtain ⟨k₀, hk₀⟩ := evalOp_to_steps hheap hop
    have hfill₀ : Steps k₀
        ((EctxItem.callArg fnName before (args'.map (toRuntimeOperand Ω.getEnv?))).fillItem (toRuntimeOperand Ω.getEnv? op)) σ
        ((EctxItem.callArg fnName before (args'.map (toRuntimeOperand Ω.getEnv?))).fillItem (.val (.val v))) σ :=
      hk₀.fillItem (.callArg fnName before (args'.map (toRuntimeOperand Ω.getEnv?)))
    have heq_mid :
        (EctxItem.callArg fnName before (args'.map (toRuntimeOperand Ω.getEnv?))).fillItem (.val (.val v)) =
        .call fnName (EctxItem.valExprs (before ++ [v]) ++ args'.map (toRuntimeOperand Ω.getEnv?)) := by
      simp [EctxItem.fillItem, EctxItem.valExprs_append]
    rw [heq_mid] at hfill₀
    obtain ⟨k₁, hk₁⟩ := ih (before ++ [v])
    simp only [List.append_assoc, List.singleton_append] at hk₁
    exact ⟨k₀ + k₁, hfill₀.trans hk₁⟩

/-- Backward extraction of evaluated call arguments from a reduction of `.call` to a value. -/
theorem steps_call_reaches_valExprs {k : Nat} {Ω : PL.State} {fnName : FunName}
    {args : List Operand} {σ σ' : RtState} {v : RtVal} (before : List PLVal)
    (hheap : σ.heap = Ω.mem)
    (hsteps : Steps k (.call fnName (EctxItem.valExprs before ++ args.map (toRuntimeOperand Ω.getEnv?))) σ (.val v) σ') :
    ∃ argVals : List PLVal, ∃ k_args k_rem : Nat,
      k = k_args + k_rem ∧
      List.Forall₂ (fun op u => EvalOp Ω op u Ω) args argVals ∧
      Steps k_rem (.call fnName (EctxItem.valExprs (before ++ argVals))) σ (.val v) σ' := by
  induction args generalizing before k with
  | nil =>
    simp only [List.map_nil, List.append_nil] at hsteps
    exact ⟨[], 0, k, by omega, .nil, by simpa using hsteps⟩
  | cons op args' ih =>
    change Steps k ((EctxItem.callArg fnName before (args'.map (toRuntimeOperand Ω.getEnv?))).fillItem
      (toRuntimeOperand Ω.getEnv? op)) σ (.val v) σ' at hsteps
    obtain ⟨k₀, k_rem₀, v₀, σ₁, hk₀_eq, hk₀, hk_rem₀⟩ :=
      Steps.fillItem_reaches_val (.callArg fnName before (args'.map (toRuntimeOperand Ω.getEnv?))) hsteps
    obtain ⟨hσ₁, u₀, rfl, hop₀⟩ := steps_to_evalOp hheap hk₀
    rw [hσ₁] at hk_rem₀
    have heq_mid :
        (EctxItem.callArg fnName before (args'.map (toRuntimeOperand Ω.getEnv?))).fillItem (.val (.val u₀)) =
        .call fnName (EctxItem.valExprs (before ++ [u₀]) ++ args'.map (toRuntimeOperand Ω.getEnv?)) := by
      simp [EctxItem.fillItem, EctxItem.valExprs_append]
    rw [heq_mid] at hk_rem₀
    obtain ⟨argVals', k_args', k_rem, hk_rem_eq, hforall', hsteps_rem⟩ := ih (before ++ [u₀]) hk_rem₀
    simp only [List.append_assoc, List.singleton_append] at hsteps_rem
    exact ⟨u₀ :: argVals', k₀ + k_args', k_rem, by omega, .cons hop₀ hforall', hsteps_rem⟩

/-- If `.call fnName (valExprs before ++ args.map (toRuntimeOperand Ω.getEnv?))` diverges,
    then all argument operands evaluate to values `argVals` and `.call fnName (valExprs (before ++ argVals))` diverges. -/
theorem smallStepDiverges_call_inv {Ω : PL.State} {fnName : FunName}
    {args : List Operand} {σ : RtState} (before : List PLVal)
    (hheap : σ.heap = Ω.mem)
    (hdiv : SmallStepDiverges (.call fnName (EctxItem.valExprs before ++ args.map (toRuntimeOperand Ω.getEnv?))) σ) :
    ∃ argVals : List PLVal,
      List.Forall₂ (fun op u => EvalOp Ω op u Ω) args argVals ∧
      SmallStepDiverges (.call fnName (EctxItem.valExprs (before ++ argVals))) σ := by
  induction args generalizing before with
  | nil =>
    simp only [List.map_nil, List.append_nil] at hdiv
    exact ⟨[], .nil, by simpa using hdiv⟩
  | cons op args' ih =>
    change SmallStepDiverges ((EctxItem.callArg fnName before (args'.map (toRuntimeOperand Ω.getEnv?))).fillItem
      (toRuntimeOperand Ω.getEnv? op)) σ at hdiv
    rcases SmallStepDiverges.fillItem_inv (.callArg fnName before (args'.map (toRuntimeOperand Ω.getEnv?))) hdiv
      with hdiv₀ | ⟨k₀, v₀, σ₁, hk₀, hdiv_rem⟩
    · exact False.elim (not_smallStepDiverges_toRuntimeOperand Ω.getEnv? op σ hdiv₀)
    · obtain ⟨hσ₁, u₀, rfl, hop₀⟩ := steps_to_evalOp hheap hk₀
      rw [hσ₁] at hdiv_rem
      have heq_mid :
          (EctxItem.callArg fnName before (args'.map (toRuntimeOperand Ω.getEnv?))).fillItem (.val (.val u₀)) =
          .call fnName (EctxItem.valExprs (before ++ [u₀]) ++ args'.map (toRuntimeOperand Ω.getEnv?)) := by
        simp [EctxItem.fillItem, EctxItem.valExprs_append]
      rw [heq_mid] at hdiv_rem
      obtain ⟨argVals', hforall', hdiv'⟩ := ih (before ++ [u₀]) hdiv_rem
      simp only [List.append_assoc, List.singleton_append] at hdiv'
      exact ⟨u₀ :: argVals', .cons hop₀ hforall', hdiv'⟩

/-- Equivalence between `PassArgsAux Ω_eval Ω params args Ω₁` and `allocParams`. -/
theorem passArgsAux_to_allocParams {Ω_eval Ω Ω₁ : PL.State} {params : List Var} {args : List Operand}
    (vmap : VarMap) (bs : List (Var × BlockId))
    (hmap : ∀ x, Iris.Std.PartialMap.get? (M := VarMapF) vmap x = lookupVarBlock bs x)
    (hcallee : ∀ x, Ω.getCalleeEnv? x = lookupVarBlock bs x)
    (hnodup : (bs.map Prod.fst).Nodup)
    (hpass : PassArgsAux Ω_eval Ω params args Ω₁) :
    ∃ argVals vmap₁ paramBlocks,
      List.Forall₂ (fun op v => EvalOp Ω_eval op v Ω_eval) args argVals ∧
      allocParams vmap Ω.mem params argVals = some (vmap₁, Ω₁.mem, paramBlocks) ∧
      params.length = paramBlocks.length ∧
      ((bs ++ params.zip paramBlocks).map Prod.fst).Nodup ∧
      (∀ x, Iris.Std.PartialMap.get? (M := VarMapF) vmap₁ x = lookupVarBlock (bs ++ params.zip paramBlocks) x) ∧
      (∀ x, Ω₁.getCalleeEnv? x = lookupVarBlock (bs ++ params.zip paramBlocks) x) ∧
      (∀ sv : ScopedVar, sv.frame ≠ -1 → Ω₁.getScopedEnv? sv = Ω.getScopedEnv? sv) := by
  induction hpass generalizing vmap bs with
  | nil Ω =>
    refine ⟨[], vmap, [], .nil, rfl, rfl, by simpa using hnodup,
      by simpa using hmap, by simpa using hcallee, fun _ _ => rfl⟩
  | @cons Ω₀ Ω_op Ω₂ x xs op ops v hop hfresh hrest ih =>
    have hop' : EvalOp Ω_eval op v Ω_eval := hop.state_eq ▸ hop
    have hx_none_bs : lookupVarBlock bs x = none := (hcallee x).symm.trans hfresh
    have hx_none_vmap : Iris.Std.PartialMap.get? (M := VarMapF) vmap x = none :=
      (hmap x).trans hx_none_bs
    have hx_not_mem : x ∉ bs.map Prod.fst := lookupVarBlock_eq_none_iff.mp hx_none_bs
    let bi := Ω₀.freshBlock
    let vmap' := Iris.Std.PartialMap.insert (M := VarMapF) vmap x bi
    let bs' := bs ++ [(x, bi)]
    have hmap' : ∀ y, Iris.Std.PartialMap.get? (M := VarMapF) vmap' y = lookupVarBlock bs' y := by
      intro y
      rw [get?_varMap_insert, lookupVarBlock_append_singleton hx_none_bs, hmap y]
    have hcallee' : ∀ y, (Ω₀.allocCalleeVar x v).getCalleeEnv? y = lookupVarBlock bs' y := by
      intro y
      rw [PL.State.getCalleeEnv?_allocCalleeVar, lookupVarBlock_append_singleton hx_none_bs, hcallee y]
    have hnodup' : (bs'.map Prod.fst).Nodup := by
      rw [List.map_append, List.nodup_append]
      refine ⟨hnodup, by simp, fun a ha b hb hab => ?_⟩
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      subst hb; subst hab; exact hx_not_mem ha
    obtain ⟨argVals', vmap₁, paramBlocks', hforall', halloc', hlen', hnodup₁, hmap₁, hcallee₁, hother₁⟩ :=
      ih vmap' bs' hmap' hcallee' hnodup'
    have halloc_eq : (Mem.allocBlock Ω₀.mem v).2 = (Ω₀.allocCalleeVar x v).mem := rfl
    have hbi_eq : (Mem.allocBlock Ω₀.mem v).1 = bi := rfl
    have hbs_eq : bs' ++ xs.zip paramBlocks' = bs ++ (x :: xs).zip (bi :: paramBlocks') := by
      simp [bs', List.append_assoc]
    rw [hbs_eq] at hnodup₁ hmap₁ hcallee₁
    refine ⟨v :: argVals', vmap₁, bi :: paramBlocks', .cons hop' hforall', ?_,
       Nat.succ_inj.mpr hlen', hnodup₁, hmap₁, hcallee₁, fun sv hsv => ?_⟩
    · simp only [allocParams, hx_none_vmap, hbi_eq, halloc_eq]
      change allocParams (Iris.Std.PartialMap.insert (M := VarMapF) vmap x bi)
        (Ω₀.allocCalleeVar x v).mem xs argVals' = _ at halloc'
      rw [halloc']
    · rw [hother₁ sv hsv, PL.State.allocCalleeVar, PL.State.getScopedEnv?_allocScopedVar]
      have hne : sv ≠ ⟨-1, x⟩ := fun h => hsv (by rw [h])
      simp [beq_false_of_ne hne]

/-- Converse: `allocParams` + `List.Forall₂ EvalOp` implies `PassArgsAux`. -/
theorem allocParams_to_passArgsAux {Ω_eval Ω : PL.State} {params : List Var} {args : List Operand}
    {argVals : List PLVal} {vmap vmap₁ : VarMap} {heap₁ : Mem} {paramBlocks : List BlockId}
    (bs : List (Var × BlockId))
    (hmap : ∀ x, Iris.Std.PartialMap.get? (M := VarMapF) vmap x = lookupVarBlock bs x)
    (hcallee : ∀ x, Ω.getCalleeEnv? x = lookupVarBlock bs x)
    (hforall : List.Forall₂ (fun op v => EvalOp Ω_eval op v Ω_eval) args argVals)
    (halloc : allocParams vmap Ω.mem params argVals = some (vmap₁, heap₁, paramBlocks)) :
    ∃ Ω₁ : PL.State,
      PassArgsAux Ω_eval Ω params args Ω₁ ∧
      Ω₁.mem = heap₁ := by
  induction hforall generalizing Ω vmap bs params paramBlocks with
  | nil =>
    cases params with
    | nil =>
      simp only [allocParams, Option.some.injEq, Prod.mk.injEq] at halloc
      exact ⟨Ω, .nil Ω, halloc.2.1⟩
    | cons _ _ => simp [allocParams] at halloc
  | @cons op v args' argVals' hop _ ih =>
    cases params with
    | nil => simp [allocParams] at halloc
    | cons x xs =>
      simp only [allocParams] at halloc
      cases hget : Iris.Std.PartialMap.get? (M := VarMapF) vmap x with
      | some _ => rw [hget] at halloc; simp at halloc
      | none =>
        rw [hget] at halloc
        simp only [] at halloc
        cases halloc' : allocParams (Iris.Std.PartialMap.insert (M := VarMapF) vmap x (Mem.allocBlock Ω.mem v).1)
            (Mem.allocBlock Ω.mem v).2 xs argVals' with
        | none => rw [halloc'] at halloc; simp at halloc
        | some res =>
          rcases res with ⟨vmap₂, heap₂, bis⟩
          rw [halloc'] at halloc
          simp only [Option.some.injEq, Prod.mk.injEq] at halloc
          rcases halloc with ⟨rfl, rfl, rfl⟩
          have hx_none_bs : lookupVarBlock bs x = none := (hmap x).symm.trans hget
          have hfresh : Ω.getCalleeEnv? x = none := (hcallee x).trans hx_none_bs
          let bi := Ω.freshBlock
          let bs' := bs ++ [(x, bi)]
          have hmap' : ∀ y, Iris.Std.PartialMap.get? (M := VarMapF)
              (Iris.Std.PartialMap.insert (M := VarMapF) vmap x bi) y = lookupVarBlock bs' y := by
            intro y
            rw [get?_varMap_insert, lookupVarBlock_append_singleton hx_none_bs, hmap y]
          have hcallee' : ∀ y, (Ω.allocCalleeVar x v).getCalleeEnv? y = lookupVarBlock bs' y := by
            intro y
            rw [PL.State.getCalleeEnv?_allocCalleeVar, lookupVarBlock_append_singleton hx_none_bs, hcallee y]
          obtain ⟨Ω₁, hpass', hmem₁⟩ := ih bs' hmap' hcallee' halloc'
          exact ⟨Ω₁, .cons hop hfresh hpass', hmem₁⟩

/-- Equivalence between `InitVars Ω vars Ω₂` and `allocLocals`. -/
theorem initVars_to_allocLocals {Ω Ω₂ : PL.State} {vars : List (Var × Nat)}
    (vmap : VarMap) (bs : List (Var × BlockId))
    (hmap : ∀ x, Iris.Std.PartialMap.get? (M := VarMapF) vmap x = lookupVarBlock bs x)
    (henv : ∀ x, Ω.getEnv? x = lookupVarBlock bs x)
    (hnodup : (bs.map Prod.fst).Nodup)
    (hinit : InitVars Ω vars Ω₂) :
    ∃ vmap₂ localBlocks,
      allocLocals vmap Ω.mem vars = some (vmap₂, Ω₂.mem, localBlocks) ∧
      vars.length = localBlocks.length ∧
      ((bs ++ (vars.map Prod.fst).zip localBlocks).map Prod.fst).Nodup ∧
      (∀ x, Iris.Std.PartialMap.get? (M := VarMapF) vmap₂ x =
        lookupVarBlock (bs ++ (vars.map Prod.fst).zip localBlocks) x) ∧
      (∀ x, Ω₂.getEnv? x = lookupVarBlock (bs ++ (vars.map Prod.fst).zip localBlocks) x) ∧
      (∀ sv : ScopedVar, sv.frame ≠ 0 → Ω₂.getScopedEnv? sv = Ω.getScopedEnv? sv) := by
  induction hinit generalizing vmap bs with
  | nil Ω =>
    refine ⟨vmap, [], rfl, rfl, by simpa using hnodup,
      by simpa using hmap, by simpa using henv, fun _ _ => rfl⟩
  | @cons Ω₀ Ω₂ x sz xs hfresh hrest ih =>
    have hx_none_bs : lookupVarBlock bs x = none := (henv x).symm.trans hfresh
    have hx_none_vmap : Iris.Std.PartialMap.get? (M := VarMapF) vmap x = none :=
      (hmap x).trans hx_none_bs
    have hx_not_mem : x ∉ bs.map Prod.fst := lookupVarBlock_eq_none_iff.mp hx_none_bs
    let bi := Ω₀.freshBlock
    let vmap' := Iris.Std.PartialMap.insert (M := VarMapF) vmap x bi
    let bs' := bs ++ [(x, bi)]
    have hmap' : ∀ y, Iris.Std.PartialMap.get? (M := VarMapF) vmap' y = lookupVarBlock bs' y := by
      intro y
      rw [get?_varMap_insert, lookupVarBlock_append_singleton hx_none_bs, hmap y]
    have henv' : ∀ y, (Ω₀.allocVar x (List.replicate sz .bot)).getEnv? y = lookupVarBlock bs' y := by
      intro y
      rw [PL.State.getEnv?_allocVar, lookupVarBlock_append_singleton hx_none_bs, henv y]
    have hnodup' : (bs'.map Prod.fst).Nodup := by
      rw [List.map_append, List.nodup_append]
      refine ⟨hnodup, by simp, fun a ha b hb hab => ?_⟩
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      subst hb; subst hab; exact hx_not_mem ha
    obtain ⟨vmap₂, localBlocks', halloc', hlen', hnodup₂, hmap₂, henv₂, hother₂⟩ :=
      ih vmap' bs' hmap' henv' hnodup'
    have halloc_eq : (Mem.allocBlock Ω₀.mem (List.replicate sz .bot)).2 =
        (Ω₀.allocVar x (List.replicate sz .bot)).mem := rfl
    have hbi_eq : (Mem.allocBlock Ω₀.mem (List.replicate sz .bot)).1 = bi := rfl
    have hbs_eq : bs' ++ (xs.map Prod.fst).zip localBlocks' =
        bs ++ (((x, sz) :: xs).map Prod.fst).zip (bi :: localBlocks') := by
      simp [bs', List.append_assoc]
    rw [hbs_eq] at hnodup₂ hmap₂ henv₂
    refine ⟨vmap₂, bi :: localBlocks', ?_, Nat.succ_inj.mpr hlen', hnodup₂, hmap₂, henv₂, fun sv hsv => ?_⟩
    · simp only [allocLocals, hx_none_vmap, hbi_eq, halloc_eq]
      change allocLocals (Iris.Std.PartialMap.insert (M := VarMapF) vmap x bi)
        (Ω₀.allocVar x (List.replicate sz .bot)).mem xs = _ at halloc'
      rw [halloc']
    · rw [hother₂ sv hsv, PL.State.allocVar, PL.State.getScopedEnv?_allocScopedVar]
      have hne : sv ≠ ⟨0, x⟩ := fun h => hsv (by rw [h])
      simp [beq_false_of_ne hne]

/-- Converse: `allocLocals` implies `InitVars`. -/
theorem allocLocals_to_initVars {Ω : PL.State} {vars : List (Var × Nat)}
    {vmap vmap₂ : VarMap} {heap₂ : Mem} {localBlocks : List BlockId}
    (bs : List (Var × BlockId))
    (hmap : ∀ x, Iris.Std.PartialMap.get? (M := VarMapF) vmap x = lookupVarBlock bs x)
    (henv : ∀ x, Ω.getEnv? x = lookupVarBlock bs x)
    (halloc : allocLocals vmap Ω.mem vars = some (vmap₂, heap₂, localBlocks)) :
    ∃ Ω₂ : PL.State,
      InitVars Ω vars Ω₂ ∧
      Ω₂.mem = heap₂ := by
  induction vars generalizing Ω vmap bs localBlocks with
  | nil =>
    simp only [allocLocals, Option.some.injEq, Prod.mk.injEq] at halloc
    exact ⟨Ω, .nil Ω, halloc.2.1⟩
  | cons hd xs ih =>
    rcases hd with ⟨x, sz⟩
    simp only [allocLocals] at halloc
    cases hget : Iris.Std.PartialMap.get? (M := VarMapF) vmap x with
    | some _ => rw [hget] at halloc; simp at halloc
    | none =>
      rw [hget] at halloc
      simp only [] at halloc
      cases halloc' : allocLocals
          (Iris.Std.PartialMap.insert (M := VarMapF) vmap x (Mem.allocBlock Ω.mem (List.replicate sz .bot)).1)
          (Mem.allocBlock Ω.mem (List.replicate sz .bot)).2 xs with
      | none => rw [halloc'] at halloc; simp at halloc
      | some res =>
        rcases res with ⟨vmap₃, heap₃, bis⟩
        rw [halloc'] at halloc
        simp only [Option.some.injEq, Prod.mk.injEq] at halloc
        rcases halloc with ⟨rfl, rfl, rfl⟩
        have hx_none_bs : lookupVarBlock bs x = none := (hmap x).symm.trans hget
        have hfresh : Ω.getEnv? x = none := (henv x).trans hx_none_bs
        let bi := Ω.freshBlock
        let bs' := bs ++ [(x, bi)]
        have hmap' : ∀ y, Iris.Std.PartialMap.get? (M := VarMapF)
            (Iris.Std.PartialMap.insert (M := VarMapF) vmap x bi) y = lookupVarBlock bs' y := by
          intro y
          rw [get?_varMap_insert, lookupVarBlock_append_singleton hx_none_bs, hmap y]
        have henv' : ∀ y, (Ω.allocVar x (List.replicate sz .bot)).getEnv? y = lookupVarBlock bs' y := by
          intro y
          rw [PL.State.getEnv?_allocVar, lookupVarBlock_append_singleton hx_none_bs, henv y]
        obtain ⟨Ω₂, hinit', hmem₂⟩ := ih bs' hmap' henv' halloc'
        exact ⟨Ω₂, .cons hfresh hinit', hmem₂⟩

/-- Complete forward call-frame initialization equivalence:
    `PassArgs Ω₀ fd.params args Ω₁` + `InitVars Ω₁.pushFrame ((fd.retVar, fd.retSz) :: fd.locals) Ω₂`
    yields `initCallFrame Ω₀.mem fd argVals = some (Ω₂.getEnv?, Ω₂.mem, localBlocks, retBlock)`
    along with frame invariants on `Ω₂`. -/
theorem passArgs_initVars_to_initCallFrame {Ω₀ Ω₁ Ω₂ : PL.State} {fd : FunDecl} {args : List Operand}
    (hneg : State.NoNegFrames Ω₀)
    (hargs : PassArgs Ω₀ fd.params args Ω₁)
    (hinit : InitVars Ω₁.pushFrame ((fd.retVar, fd.retSz) :: fd.locals) Ω₂) :
    ∃ argVals localBlocks retBlock,
      List.Forall₂ (fun op v => EvalOp Ω₀ op v Ω₀) args argVals ∧
      initCallFrame Ω₀.mem fd argVals = some (Ω₂.getEnv?, Ω₂.mem, localBlocks, retBlock) ∧
      State.NoNegFrames Ω₂ ∧
      (((fd.params ++ fd.locals.map Prod.fst).zip localBlocks ++ [(fd.retVar, retBlock)]).map Prod.fst).Nodup ∧
      (fd.params ++ fd.locals.map Prod.fst).length = localBlocks.length ∧
      (∀ x, Ω₂.getEnv? x =
        lookupVarBlock ((fd.params ++ fd.locals.map Prod.fst).zip localBlocks ++ [(fd.retVar, retBlock)]) x) ∧
      (∀ sv : ScopedVar, sv.frame > 0 → Ω₂.getScopedEnv? sv = Ω₀.getScopedEnv? ⟨sv.frame - 1, sv.name⟩) := by
  let emptyMap : VarMap := Iris.Std.PartialMap.empty (M := VarMapF)
  have hmap₀ : ∀ x, Iris.Std.PartialMap.get? (M := VarMapF) emptyMap x = lookupVarBlock [] x :=
    fun x => Iris.Std.LawfulPartialMap.get?_empty (M := VarMapF) x
  have hcallee₀ : ∀ x, Ω₀.getCalleeEnv? x = lookupVarBlock [] x :=
    fun x => hneg ⟨-1, x⟩ (by dsimp; omega)
  obtain ⟨argVals, vmap₁, paramBlocks, hforall, hallocP, hlenP, hnodupP, hmap₁, hcallee₁, hother₁⟩ :=
    passArgsAux_to_allocParams emptyMap [] hmap₀ hcallee₀ List.nodup_nil hargs
  simp only [List.nil_append] at hnodupP hmap₁ hcallee₁
  have henv_push : ∀ x, Ω₁.pushFrame.getEnv? x = lookupVarBlock (fd.params.zip paramBlocks) x := by
    intro x; rw [PL.State.getEnv?_pushFrame]; exact hcallee₁ x
  obtain ⟨vmap₂, retAndLocalBlocks, hallocL, hlenL, hnodup₂, hmap₂, henv₂, hother₂⟩ :=
    initVars_to_allocLocals vmap₁ (fd.params.zip paramBlocks) hmap₁ henv_push hnodupP hinit
  cases retAndLocalBlocks with
  | nil => simp at hlenL
  | cons retBlock localBlocks' =>
    simp only [List.length_cons, Nat.succ.injEq] at hlenL
    have hzip_cons :
        (((fd.retVar, fd.retSz) :: fd.locals).map Prod.fst).zip (retBlock :: localBlocks') =
        (fd.retVar, retBlock) :: (fd.locals.map Prod.fst).zip localBlocks' := rfl
    rw [hzip_cons] at hnodup₂ hmap₂ henv₂
    have hcalleeEnv_eq : (fun x => Iris.Std.PartialMap.get? (M := VarMapF) vmap₂ x) = Ω₂.getEnv? := by
      funext x; exact (hmap₂ x).trans (henv₂ x).symm
    have hzip_append :
        (fd.params.zip paramBlocks ++ (fd.locals.map Prod.fst).zip localBlocks') =
        (fd.params ++ fd.locals.map Prod.fst).zip (paramBlocks ++ localBlocks') :=
      (List.zip_append hlenP).symm
    have hnodup_swapped :
        (((fd.params ++ fd.locals.map Prod.fst).zip (paramBlocks ++ localBlocks') ++ [(fd.retVar, retBlock)]).map Prod.fst).Nodup := by
      rw [← hzip_append]
      exact nodup_swap_middle hnodup₂
    have henv₂_swapped : ∀ x, Ω₂.getEnv? x =
        lookupVarBlock ((fd.params ++ fd.locals.map Prod.fst).zip (paramBlocks ++ localBlocks') ++ [(fd.retVar, retBlock)]) x := by
      intro x
      rw [← hzip_append, ← lookupVarBlock_swap_middle hnodup₂ x]
      exact henv₂ x
    have hneg₂ : State.NoNegFrames Ω₂ := by
      intro sv hsv
      rw [hother₂ sv (by omega), PL.State.shiftFrame_apply]
      change Ω₁.getScopedEnv? ⟨sv.frame - 1, sv.name⟩ = none
      rw [hother₁ ⟨sv.frame - 1, sv.name⟩ (by dsimp; omega)]
      exact hneg ⟨sv.frame - 1, sv.name⟩ (by dsimp; omega)
    have hgt₂ : ∀ sv : ScopedVar, sv.frame > 0 → Ω₂.getScopedEnv? sv = Ω₀.getScopedEnv? ⟨sv.frame - 1, sv.name⟩ := by
      intro sv hsv
      rw [hother₂ sv (by omega), PL.State.shiftFrame_apply]
      change Ω₁.getScopedEnv? ⟨sv.frame - 1, sv.name⟩ = Ω₀.getScopedEnv? ⟨sv.frame - 1, sv.name⟩
      exact hother₁ ⟨sv.frame - 1, sv.name⟩ (by dsimp; omega)
    refine ⟨argVals, paramBlocks ++ localBlocks', retBlock, hforall, ?_, hneg₂,
      hnodup_swapped, ?_, henv₂_swapped, hgt₂⟩
    · change allocParams (Iris.Std.PartialMap.empty (M := VarMapF)) Ω₀.mem fd.params argVals = _ at hallocP
      change allocLocals vmap₁ Ω₁.mem ((fd.retVar, fd.retSz) :: fd.locals) = _ at hallocL
      simp only [initCallFrame, Bind.bind, Option.bind, hallocP, hallocL, hcalleeEnv_eq]
    · simp [List.length_append, hlenP, ← hlenL]

/-- Converse: `initCallFrame` + `List.Forall₂ EvalOp` implies `PassArgs` + `InitVars`. -/
theorem initCallFrame_to_passArgs_initVars {Ω₀ : PL.State} {fd : FunDecl} {args : List Operand}
    {argVals : List PLVal} {calleeEnv : VarEnv} {heap₂ : Mem} {localBlocks : List BlockId} {retBlock : BlockId}
    (hneg : State.NoNegFrames Ω₀)
    (hforall : List.Forall₂ (fun op v => EvalOp Ω₀ op v Ω₀) args argVals)
    (hinitFrame : initCallFrame Ω₀.mem fd argVals = some (calleeEnv, heap₂, localBlocks, retBlock)) :
    ∃ Ω₁ Ω₂ : PL.State,
      PassArgs Ω₀ fd.params args Ω₁ ∧
      InitVars Ω₁.pushFrame ((fd.retVar, fd.retSz) :: fd.locals) Ω₂ ∧
      calleeEnv = Ω₂.getEnv? ∧
      Ω₂.mem = heap₂ := by
  simp only [initCallFrame, Bind.bind, Option.bind] at hinitFrame
  let emptyMap : VarMap := Iris.Std.PartialMap.empty (M := VarMapF)
  cases hallocP : allocParams emptyMap Ω₀.mem fd.params argVals with
  | none => rw [hallocP] at hinitFrame; simp at hinitFrame
  | some resP =>
    rcases resP with ⟨vmap₁, heap₁, paramBlocks⟩
    rw [hallocP] at hinitFrame
    simp only [] at hinitFrame
    cases hallocL : allocLocals vmap₁ heap₁ ((fd.retVar, fd.retSz) :: fd.locals) with
    | none => rw [hallocL] at hinitFrame; simp at hinitFrame
    | some resL =>
      rcases resL with ⟨vmap₂, heap₂', retAndLocalBlocks⟩
      rw [hallocL] at hinitFrame
      simp only [] at hinitFrame
      cases retAndLocalBlocks with
      | nil => simp at hinitFrame
      | cons rb lbs =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hinitFrame
        rcases hinitFrame with ⟨rfl, rfl, rfl, rfl⟩
        have hmap₀ : ∀ x, Iris.Std.PartialMap.get? (M := VarMapF) emptyMap x = lookupVarBlock [] x :=
          fun x => Iris.Std.LawfulPartialMap.get?_empty (M := VarMapF) x
        have hcallee₀ : ∀ x, Ω₀.getCalleeEnv? x = lookupVarBlock [] x :=
          fun x => hneg ⟨-1, x⟩ (by dsimp; omega)
        obtain ⟨Ω₁, hpass, hmem₁⟩ := allocParams_to_passArgsAux [] hmap₀ hcallee₀ hforall hallocP
        obtain ⟨argVals', vmap₁', paramBlocks', hforall', hallocP', _, hnodupP, hmap₁, hcallee₁, _⟩ :=
          passArgsAux_to_allocParams emptyMap [] hmap₀ hcallee₀ List.nodup_nil hpass
        have hargVals_eq : argVals' = argVals := evalArgs_deterministic hforall' hforall
        subst hargVals_eq
        rw [hallocP] at hallocP'
        simp only [Option.some.injEq, Prod.mk.injEq] at hallocP'
        rcases hallocP' with ⟨rfl, _, rfl⟩
        have henv_push : ∀ x, Ω₁.pushFrame.getEnv? x = lookupVarBlock ([] ++ fd.params.zip paramBlocks) x := by
          intro x; rw [PL.State.getEnv?_pushFrame]; exact hcallee₁ x
        rw [← hmem₁] at hallocL
        obtain ⟨Ω₂, hinit, hmem₂⟩ :=
          allocLocals_to_initVars ([] ++ fd.params.zip paramBlocks) hmap₁ henv_push hallocL
        obtain ⟨_, _, hallocL', _, _, hmap₂, henv₂, _⟩ :=
          initVars_to_allocLocals vmap₁ ([] ++ fd.params.zip paramBlocks) hmap₁ henv_push hnodupP hinit
        change allocLocals vmap₁ Ω₁.mem ((fd.retVar, fd.retSz) :: fd.locals) = _ at hallocL'
        rw [hallocL] at hallocL'
        simp only [Option.some.injEq, Prod.mk.injEq] at hallocL'
        rcases hallocL' with ⟨rfl, _, rfl⟩
        have hcalleeEnv_eq : (fun x => Iris.Std.PartialMap.get? (M := VarMapF) vmap₂ x) = Ω₂.getEnv? := by
          funext x; exact (hmap₂ x).trans (henv₂ x).symm
        exact ⟨Ω₁, Ω₂, hpass, hinit, hcalleeEnv_eq, hmem₂⟩

/-- Equivalence between `DropVars` and `Mem.deallocBlocks`. -/
theorem dropVars_to_deallocBlocks {Ω₃ Ω₄ : PL.State} {xs : List Var} {lbs : List BlockId}
    (tail : List (Var × BlockId))
    (hlen : xs.length = lbs.length)
    (hnodup : ((xs.zip lbs ++ tail).map Prod.fst).Nodup)
    (henv : ∀ y, Ω₃.getEnv? y = lookupVarBlock (xs.zip lbs ++ tail) y)
    (hdrop : DropVars Ω₃ xs Ω₄) :
    Mem.deallocBlocks Ω₃.mem lbs = some Ω₄.mem ∧
    (∀ y, Ω₄.getEnv? y = lookupVarBlock tail y) ∧
    (∀ sv : ScopedVar, sv.frame ≠ 0 → Ω₄.getScopedEnv? sv = Ω₃.getScopedEnv? sv) := by
  induction hdrop generalizing lbs with
  | nil Ω =>
    cases lbs with
    | nil => exact ⟨rfl, by simpa using henv, fun _ _ => rfl⟩
    | cons _ _ => simp at hlen
  | @cons Ω₀ Ω₁ x xs' bi v_p henv_x hmem_bi hrest ih =>
    cases lbs with
    | nil => simp at hlen
    | cons bi' lbs' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, List.cons_append, List.map_cons, List.nodup_cons] at hnodup henv
      have hbi_eq : bi = bi' := by
        have hx := henv x
        simp only [lookupVarBlock_cons, beq_self_eq_true, ↓reduceIte] at hx
        exact Option.some.inj (henv_x.symm.trans hx)
      subst hbi_eq
      have hx_none_rest : lookupVarBlock (xs'.zip lbs' ++ tail) x = none :=
        lookupVarBlock_eq_none_iff.mpr hnodup.1
      have henv' : ∀ y, (Ω₀.deallocVar x bi).getEnv? y = lookupVarBlock (xs'.zip lbs' ++ tail) y := by
        intro y
        rw [PL.State.getEnv?_deallocVar]
        by_cases hyx : y = x
        · subst hyx; simp [hx_none_rest]
        · simp [beq_false_of_ne hyx, henv y]
      obtain ⟨hdealloc', henv₁, hother₁⟩ := ih hlen hnodup.2 henv'
      have hmem_get : Mem.get? Ω₀.mem bi = some v_p := hmem_bi
      refine ⟨?_, henv₁, fun sv hsv => ?_⟩
      · simp [Mem.deallocBlocks, Mem.deallocBlock, hmem_get, Bind.bind, Option.bind]
        exact hdealloc'
      · rw [hother₁ sv hsv]
        change (Ω₀.eraseScopedEnv ⟨0, x⟩).getScopedEnv? sv = Ω₀.getScopedEnv? sv
        rw [PL.State.getScopedEnv?_eraseScopedEnv]
        have hne : sv ≠ ⟨0, x⟩ := fun h => hsv (by rw [h])
        simp [beq_false_of_ne hne]

/-- Converse: `Mem.deallocBlocks` implies `DropVars`. -/
theorem deallocBlocks_to_dropVars {Ω₃ : PL.State} {xs : List Var} {lbs : List BlockId} {heap₁ : Mem}
    (tail : List (Var × BlockId))
    (hlen : xs.length = lbs.length)
    (hnodup : ((xs.zip lbs ++ tail).map Prod.fst).Nodup)
    (henv : ∀ y, Ω₃.getEnv? y = lookupVarBlock (xs.zip lbs ++ tail) y)
    (hdealloc : Mem.deallocBlocks Ω₃.mem lbs = some heap₁) :
    ∃ Ω₄ : PL.State,
      DropVars Ω₃ xs Ω₄ ∧
      Ω₄.mem = heap₁ ∧
      (∀ y, Ω₄.getEnv? y = lookupVarBlock tail y) ∧
      (∀ sv : ScopedVar, sv.frame ≠ 0 → Ω₄.getScopedEnv? sv = Ω₃.getScopedEnv? sv) := by
  induction xs generalizing Ω₃ lbs with
  | nil =>
    cases lbs with
    | nil =>
      simp only [Mem.deallocBlocks, Option.some.injEq] at hdealloc
      exact ⟨Ω₃, .nil Ω₃, hdealloc, by simpa using henv, fun _ _ => rfl⟩
    | cons _ _ => simp at hlen
  | cons x xs' ih =>
    cases lbs with
    | nil => simp at hlen
    | cons bi lbs' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, List.cons_append, List.map_cons, List.nodup_cons] at hnodup henv
      simp only [Mem.deallocBlocks, Mem.deallocBlock, Bind.bind, Option.bind] at hdealloc
      cases hmem : Mem.get? Ω₃.mem bi with
      | none => rw [hmem] at hdealloc; simp at hdealloc
      | some v_p =>
        rw [hmem] at hdealloc
        simp only [] at hdealloc
        have henv_x : Ω₃.getEnv? x = some bi := by
          have hx := henv x
          simpa using hx
        have hx_none_rest : lookupVarBlock (xs'.zip lbs' ++ tail) x = none :=
          lookupVarBlock_eq_none_iff.mpr hnodup.1
        have henv' : ∀ y, (Ω₃.deallocVar x bi).getEnv? y = lookupVarBlock (xs'.zip lbs' ++ tail) y := by
          intro y
          rw [PL.State.getEnv?_deallocVar]
          by_cases hyx : y = x
          · subst hyx; simp [hx_none_rest]
          · simp [beq_false_of_ne hyx, henv y]
        obtain ⟨Ω₄, hdrop', hmem₄, henv₄, hother₄⟩ :=
          ih (Ω₃ := Ω₃.deallocVar x bi) hlen hnodup.2 henv' hdealloc
        refine ⟨Ω₄, .cons henv_x hmem hdrop', hmem₄, henv₄, fun sv hsv => ?_⟩
        rw [hother₄ sv hsv]
        change (Ω₃.eraseScopedEnv ⟨0, x⟩).getScopedEnv? sv = Ω₃.getScopedEnv? sv
        rw [PL.State.getScopedEnv?_eraseScopedEnv]
        have hne : sv ≠ ⟨0, x⟩ := fun h => hsv (by rw [h])
        simp [beq_false_of_ne hne]

theorem popFrame_dealloc_retVar_state {Ω₀ Ω₂ Ω₃ Ω₄ : PL.State} {fd : FunDecl} {retBlock : BlockId}
    (hneg₀ : State.NoNegFrames Ω₀)
    (hneg₂ : State.NoNegFrames Ω₂)
    (hgt₂ : ∀ sv : ScopedVar, sv.frame > 0 → Ω₂.getScopedEnv? sv = Ω₀.getScopedEnv? ⟨sv.frame - 1, sv.name⟩)
    (henv₃ : Ω₃.env = Ω₂.env)
    (henv₄ : ∀ y, Ω₄.getEnv? y = lookupVarBlock [(fd.retVar, retBlock)] y)
    (hother₄ : ∀ sv : ScopedVar, sv.frame ≠ 0 → Ω₄.getScopedEnv? sv = Ω₃.getScopedEnv? sv) :
    (Ω₄.deallocVar fd.retVar retBlock).popFrame =
      { env := Ω₀.env, mem := (Ω₄.deallocVar fd.retVar retBlock).mem } := by
  refine State.ext ?_ rfl
  apply (Iris.Std.LawfulPartialMap.equiv_iff_eq (M := EnvF)).mp
  intro sv
  change ((Ω₄.deallocVar fd.retVar retBlock).popFrame).getScopedEnv? sv = Ω₀.getScopedEnv? sv
  rw [PL.State.shiftFrame_apply]
  change (Ω₄.deallocVar fd.retVar retBlock).getScopedEnv? ⟨sv.frame + 1, sv.name⟩ = Ω₀.getScopedEnv? sv
  by_cases hlt : sv.frame + 1 < 0
  · change ((Ω₄.eraseScopedEnv ⟨0, fd.retVar⟩).getScopedEnv? ⟨sv.frame + 1, sv.name⟩) = _
    rw [PL.State.getScopedEnv?_eraseScopedEnv]
    have hne : (⟨sv.frame + 1, sv.name⟩ : ScopedVar) ≠ ⟨0, fd.retVar⟩ := fun h => by
      injection h with h'; omega
    simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    rw [hother₄ ⟨sv.frame + 1, sv.name⟩ (by dsimp; omega)]
    have h₃_eq_₂ : Ω₃.getScopedEnv? ⟨sv.frame + 1, sv.name⟩ = Ω₂.getScopedEnv? ⟨sv.frame + 1, sv.name⟩ := by
      change Iris.Std.PartialMap.get? (M := EnvF) Ω₃.env _ = _; rw [henv₃]; rfl
    rw [h₃_eq_₂, hneg₂ ⟨sv.frame + 1, sv.name⟩ hlt, hneg₀ sv (by omega)]
  · by_cases heq : sv.frame + 1 = 0
    · have hframe0 : (⟨sv.frame + 1, sv.name⟩ : ScopedVar) = ⟨0, sv.name⟩ := by
        cases sv; dsimp at heq ⊢; congr
      rw [hframe0]
      change (Ω₄.deallocVar fd.retVar retBlock).getEnv? sv.name = Ω₀.getScopedEnv? sv
      rw [PL.State.getEnv?_deallocVar, hneg₀ sv (by omega)]
      by_cases hname : sv.name = fd.retVar
      · simp [hname]
      · simp [beq_false_of_ne hname, henv₄ sv.name]
    · have hgt : sv.frame + 1 > 0 := by omega
      change ((Ω₄.eraseScopedEnv ⟨0, fd.retVar⟩).getScopedEnv? ⟨sv.frame + 1, sv.name⟩) = _
      rw [PL.State.getScopedEnv?_eraseScopedEnv]
      have hne : (⟨sv.frame + 1, sv.name⟩ : ScopedVar) ≠ ⟨0, fd.retVar⟩ := fun h => by
        injection h with h'; omega
      simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      rw [hother₄ ⟨sv.frame + 1, sv.name⟩ (by dsimp; omega)]
      have h₃_eq_₂ : Ω₃.getScopedEnv? ⟨sv.frame + 1, sv.name⟩ = Ω₂.getScopedEnv? ⟨sv.frame + 1, sv.name⟩ := by
        change Iris.Std.PartialMap.get? (M := EnvF) Ω₃.env _ = _; rw [henv₃]; rfl
      rw [h₃_eq_₂, hgt₂ ⟨sv.frame + 1, sv.name⟩ hgt]
      have h_sv : (⟨sv.frame + 1 - 1, sv.name⟩ : ScopedVar) = sv := by
        cases sv; dsimp; congr; omega
      rw [h_sv]

/-- Complete forward call-frame cleanup equivalence:
    `DropVars` + `PopReturn` implies `popCallFrame` + `ResolveAddr` + `writeSlice`
    and restores `Ω₅.env = Ω₀.env`. -/
theorem dropVars_popReturn_to_popCallFrame {Ω₀ Ω₂ Ω₃ Ω₄ Ω₅ : PL.State}
    {fd : FunDecl} {localBlocks : List BlockId} {retBlock : BlockId} {dest : Place}
    (hneg₀ : State.NoNegFrames Ω₀)
    (hneg₂ : State.NoNegFrames Ω₂)
    (hnodup : (((fd.params ++ fd.locals.map Prod.fst).zip localBlocks ++ [(fd.retVar, retBlock)]).map Prod.fst).Nodup)
    (hlen : (fd.params ++ fd.locals.map Prod.fst).length = localBlocks.length)
    (henv₂ : ∀ x, Ω₂.getEnv? x =
      lookupVarBlock ((fd.params ++ fd.locals.map Prod.fst).zip localBlocks ++ [(fd.retVar, retBlock)]) x)
    (hgt₂ : ∀ sv : ScopedVar, sv.frame > 0 → Ω₂.getScopedEnv? sv = Ω₀.getScopedEnv? ⟨sv.frame - 1, sv.name⟩)
    (henv₃ : Ω₃.env = Ω₂.env)
    (hdrop : DropVars Ω₃ (fd.params ++ fd.locals.map Prod.fst) Ω₄)
    (hpop : PopReturn Ω₄ fd.retVar fd.retSz dest Ω₅) :
    ∃ v_ret heap_pop addr,
      popCallFrame Ω₃.mem localBlocks retBlock fd.retSz = some (v_ret, heap_pop) ∧
      ResolveAddr { env := Ω₀.env, mem := heap_pop } dest addr ∧
      Mem.writeSlice heap_pop addr v_ret = some Ω₅.mem ∧
      Ω₅.env = Ω₀.env := by
  have henv₃_lookup : ∀ y, Ω₃.getEnv? y =
      lookupVarBlock ((fd.params ++ fd.locals.map Prod.fst).zip localBlocks ++ [(fd.retVar, retBlock)]) y := by
    intro y; change Iris.Std.PartialMap.get? (M := EnvF) Ω₃.env ⟨0, y⟩ = _; rw [henv₃]; exact henv₂ y
  obtain ⟨hdealloc, henv₄, hother₄⟩ :=
    dropVars_to_deallocBlocks [(fd.retVar, retBlock)] hlen hnodup henv₃_lookup hdrop
  rcases hpop with ⟨hcopy, henv_ret, hres, hwrite⟩
  rename_i Ω₄' bi_ret addr v_ret
  have hΩ₄' : Ω₄' = Ω₄ := hcopy.state_eq
  subst Ω₄'
  have hret_eq : Ω₄.getEnv? fd.retVar = some retBlock := by
    simpa using henv₄ fd.retVar
  have hbi_ret : bi_ret = retBlock := Option.some.inj (henv_ret.symm.trans hret_eq)
  subst bi_ret
  cases hcopy with
  | copy hread_ret =>
    rcases hread_ret with ⟨hres_ret, hsl_ret⟩
    have haddr_ret : ResolveAddr Ω₄ (.var fd.retVar) ⟨retBlock, 0⟩ := .base hret_eq
    cases hres_ret.deterministic haddr_ret
    have hsl_mem : Mem.readSlice Ω₄.mem ⟨retBlock, 0⟩ fd.retSz = some v_ret := hsl_ret
    have hdealloc_ret : Mem.deallocBlock Ω₄.mem retBlock = some (Ω₄.deallocVar fd.retVar retBlock).mem := by
      simp only [Mem.readSlice] at hsl_mem
      cases hget_ret : Mem.get? Ω₄.mem retBlock with
      | none => rw [hget_ret] at hsl_mem; cases hsl_mem
      | some cells => simp [Mem.deallocBlock, hget_ret]; rfl
    have hpop_eq : popCallFrame Ω₃.mem localBlocks retBlock fd.retSz =
        some (v_ret, (Ω₄.deallocVar fd.retVar retBlock).mem) := by
      simp [popCallFrame, Bind.bind, Option.bind, hdealloc, hsl_mem, hdealloc_ret]
    have hpopFrame_state :=
      popFrame_dealloc_retVar_state hneg₀ hneg₂ hgt₂ henv₃ henv₄ hother₄
    rw [hpopFrame_state] at hres hwrite
    have hwrite_mem : Mem.writeSlice (Ω₄.deallocVar fd.retVar retBlock).mem addr v_ret = some Ω₅.mem := by
      have hw := Mem.writeSlice_eq_state_writeSlice
        { env := Ω₀.env, mem := (Ω₄.deallocVar fd.retVar retBlock).mem } addr v_ret
      dsimp at hw
      rw [hw, hwrite]
      rfl
    have henv₅ : Ω₅.env = Ω₀.env := by
      have h := State.env_eq_of_writeSlice hwrite
      exact h
    exact ⟨v_ret, (Ω₄.deallocVar fd.retVar retBlock).mem, addr, hpop_eq, hres, hwrite_mem, henv₅⟩

/-- Converse: `popCallFrame` + `ResolveAddr` + `Mem.writeSlice` implies `DropVars` + `PopReturn`. -/
theorem popCallFrame_to_dropVars_popReturn {Ω₀ Ω₂ Ω₃ : PL.State}
    {fd : FunDecl} {localBlocks : List BlockId} {retBlock : BlockId} {dest : Place}
    {v_ret : PLVal} {heap_pop heap₅ : Mem} {addr : Addr}
    (hneg₀ : State.NoNegFrames Ω₀)
    (hneg₂ : State.NoNegFrames Ω₂)
    (hnodup : (((fd.params ++ fd.locals.map Prod.fst).zip localBlocks ++ [(fd.retVar, retBlock)]).map Prod.fst).Nodup)
    (hlen : (fd.params ++ fd.locals.map Prod.fst).length = localBlocks.length)
    (henv₂ : ∀ x, Ω₂.getEnv? x =
      lookupVarBlock ((fd.params ++ fd.locals.map Prod.fst).zip localBlocks ++ [(fd.retVar, retBlock)]) x)
    (hgt₂ : ∀ sv : ScopedVar, sv.frame > 0 → Ω₂.getScopedEnv? sv = Ω₀.getScopedEnv? ⟨sv.frame - 1, sv.name⟩)
    (henv₃ : Ω₃.env = Ω₂.env)
    (hpop : popCallFrame Ω₃.mem localBlocks retBlock fd.retSz = some (v_ret, heap_pop))
    (hres : ResolveAddr { env := Ω₀.env, mem := heap_pop } dest addr)
    (hwrite : Mem.writeSlice heap_pop addr v_ret = some heap₅) :
    ∃ Ω₄ Ω₅ : PL.State,
      DropVars Ω₃ (fd.params ++ fd.locals.map Prod.fst) Ω₄ ∧
      PopReturn Ω₄ fd.retVar fd.retSz dest Ω₅ ∧
      Ω₅.env = Ω₀.env ∧
      Ω₅.mem = heap₅ := by
  simp only [popCallFrame, Bind.bind, Option.bind] at hpop
  cases hdealloc : Mem.deallocBlocks Ω₃.mem localBlocks with
  | none => rw [hdealloc] at hpop; simp at hpop
  | some heap₁ =>
    rw [hdealloc] at hpop
    simp only [] at hpop
    cases hsl : Mem.readSlice heap₁ ⟨retBlock, 0⟩ fd.retSz with
    | none => rw [hsl] at hpop; simp at hpop
    | some v_ret' =>
      rw [hsl] at hpop
      simp only [] at hpop
      cases hdealloc_ret : Mem.deallocBlock heap₁ retBlock with
      | none => rw [hdealloc_ret] at hpop; simp at hpop
      | some heap₂ =>
        rw [hdealloc_ret] at hpop
        simp only [Option.some.injEq, Prod.mk.injEq] at hpop
        rcases hpop with ⟨hv_ret, hheap_pop⟩
        subst hv_ret
        subst hheap_pop
        have henv₃_lookup : ∀ y, Ω₃.getEnv? y =
            lookupVarBlock ((fd.params ++ fd.locals.map Prod.fst).zip localBlocks ++ [(fd.retVar, retBlock)]) y := by
          intro y; change Iris.Std.PartialMap.get? (M := EnvF) Ω₃.env ⟨0, y⟩ = _; rw [henv₃]; exact henv₂ y
        obtain ⟨Ω₄, hdrop, hmem₄, henv₄, hother₄⟩ :=
          deallocBlocks_to_dropVars [(fd.retVar, retBlock)] hlen hnodup henv₃_lookup hdealloc
        subst hmem₄
        have henv_ret : Ω₄.getEnv? fd.retVar = some retBlock := by
          simpa using henv₄ fd.retVar
        have hcopy : EvalOp Ω₄ (.copy (.var fd.retVar) fd.retSz) v_ret' Ω₄ :=
          .copy ⟨.base henv_ret, hsl⟩
        have hheap_pop_eq : heap₂ = (Ω₄.deallocVar fd.retVar retBlock).mem := by
          simp only [Mem.deallocBlock] at hdealloc_ret
          cases hget : Mem.get? Ω₄.mem retBlock with
          | none => rw [hget] at hdealloc_ret; cases hdealloc_ret
          | some _ =>
            rw [hget] at hdealloc_ret
            injection hdealloc_ret with h'
            exact h'.symm
        subst hheap_pop_eq
        have hpopFrame_state :=
          popFrame_dealloc_retVar_state hneg₀ hneg₂ hgt₂ henv₃ henv₄ hother₄
        rw [← hpopFrame_state] at hres
        have hw := Mem.writeSlice_eq_state_writeSlice (Ω₄.deallocVar fd.retVar retBlock).popFrame addr v_ret'
        change Mem.writeSlice (Ω₄.deallocVar fd.retVar retBlock).mem addr v_ret' = _ at hw
        rw [hw] at hwrite
        obtain ⟨Ω₅, hwrite_state, hmem₅⟩ := Option.map_eq_some_iff.mp hwrite
        have hpopFrame_env : ((Ω₄.deallocVar fd.retVar retBlock).popFrame).env = Ω₀.env := by
          rw [hpopFrame_state]
        have henv₅ : Ω₅.env = Ω₀.env :=
          (State.env_eq_of_writeSlice hwrite_state).trans hpopFrame_env
        exact ⟨Ω₄, Ω₅, hdrop, ⟨hcopy, henv_ret, hres, hwrite_state⟩, henv₅, hmem₅⟩

/-- Any non-panic outcome `r ≠ .panic` of `StepEvalStmt` preserves `Ω'.env = Ω.env`
    (assuming `State.NoNegFrames Ω`). -/
theorem StepEvalStmt.env_eq_of_ne_panic {prog : Prog} {n : Nat} {Ω : PL.State} {s : Stmt} {res : StepResult}
    (h : StepEvalStmt prog n Ω s res)
    (hneg : State.NoNegFrames Ω) :
    ∀ {r : Outcome} {Ω' : PL.State}, res = .done r Ω' → r ≠ .panic → Ω'.env = Ω.env := by
  induction h with
  | zero => intro _ _ h; cases h
  | skip _ _ | ret _ _ | brk _ _ _ | cont _ _ _ | output _ =>
    intro _ _ h _; injection h with _ hΩ; exact hΩ.symm ▸ rfl
  | panic _ _ =>
    intro _ _ h hr; injection h with hr' _; exact False.elim (hr hr'.symm)
  | assign hrv _ hwrite =>
    intro _ _ h _
    injection h with _ hΩ
    subst hΩ
    exact (State.env_eq_of_writeSlice hwrite).trans (congrArg PL.State.env hrv.state_eq)
  | seqUnit _ _ ih₀ ih₁ =>
    intro r Ω₂ h hr
    have henv₁ := ih₀ hneg rfl (by decide)
    exact (ih₁ (hneg.of_env_eq henv₁) h hr).trans henv₁
  | seqPropagate _ _ ih₀ =>
    intro r Ω' h hr
    exact ih₀ hneg h hr
  | seqDiv _ => intro _ _ h; cases h
  | ifTrue hcond _ _ ih =>
    intro r Ω'' h hr
    have hΩ' := hcond.state_eq
    subst hΩ'
    exact ih hneg h hr
  | ifFalse hcond _ ih =>
    intro r Ω'' h hr
    have hΩ' := hcond.state_eq
    subst hΩ'
    exact ih hneg h hr
  | loopBreakInner _ ih =>
    intro _ _ h _
    injection h with _ hΩ
    subst hΩ
    exact ih hneg rfl (by decide)
  | loopBreakOuter _ ih =>
    intro _ _ h _
    injection h with _ hΩ
    subst hΩ
    exact ih hneg rfl (by nofun)
  | loopContinueInner _ _ ih₁ ih₂ =>
    intro r Ω'' h hr
    have henv₁ := ih₁ hneg rfl (by decide)
    exact (ih₂ (hneg.of_env_eq henv₁) h hr).trans henv₁
  | loopContinueOuter _ ih =>
    intro _ _ h _
    injection h with _ hΩ
    subst hΩ
    exact ih hneg rfl (by nofun)
  | loopPanic _ _ =>
    intro _ _ h hr; injection h with hr' _; exact False.elim (hr hr'.symm)
  | loopReturn _ ih =>
    intro _ _ h _
    injection h with _ hΩ
    subst hΩ
    exact ih hneg rfl (by decide)
  | loopDiv _ => intro _ _ h; cases h
  | callRet _ hargs hinit _ hdrop hpop ih =>
    intro _ _ h _
    injection h with _ hΩ
    subst hΩ
    obtain ⟨_, _, _, _, _, hneg₂, hnodup, hlen, henv₂, hgt₂⟩ :=
      passArgs_initVars_to_initCallFrame hneg hargs hinit
    have henv₃ := ih hneg₂ rfl (by decide)
    obtain ⟨_, _, _, _, _, _, henv₅⟩ :=
      dropVars_popReturn_to_popCallFrame hneg hneg₂ hnodup hlen henv₂ hgt₂ henv₃ hdrop hpop
    exact henv₅
  | callPanic _ _ _ _ _ =>
    intro _ _ h hr; injection h with hr' _; exact False.elim (hr hr'.symm)
  | callDiv _ _ _ _ => intro _ _ h; cases h

/-! ## Section 4: Statement and Program Equivalence -/

theorem State.getEnv?_eq_of_env_eq {Ω₁ Ω₂ : PL.State} (h : Ω₁.env = Ω₂.env) :
    Ω₁.getEnv? = Ω₂.getEnv? := by
  funext x
  change Iris.Std.PartialMap.get? (M := EnvF) Ω₁.env ⟨0, x⟩ =
    Iris.Std.PartialMap.get? (M := EnvF) Ω₂.env ⟨0, x⟩
  rw [h]

theorem RtState.writeSlice_ofProgState {prog : Prog} {Ω Ω' : PL.State} {addr : Addr} {v : PLVal}
    (hw : Ω.writeSlice addr v = some Ω') :
    (RtState.ofProgState prog Ω).writeSlice addr v = some (RtState.ofProgState prog Ω') := by
  simp [RtState.writeSlice, RtState.ofProgState, Mem.writeSlice_eq_state_writeSlice, hw]

theorem RtState.of_writeSlice_ofProgState {prog : Prog} {Ω : PL.State} {addr : Addr} {v : PLVal} {σ' : RtState}
    (hw : (RtState.ofProgState prog Ω).writeSlice addr v = some σ') :
    ∃ Ω' : PL.State, Ω.writeSlice addr v = some Ω' ∧ σ' = RtState.ofProgState prog Ω' := by
  simp only [RtState.writeSlice, RtState.ofProgState, Mem.writeSlice_eq_state_writeSlice, Option.map_map] at hw
  obtain ⟨Ω', hwrite, rfl⟩ := Option.map_eq_some_iff.mp hw
  exact ⟨Ω', hwrite, rfl⟩

/-- Every element of `EctxItem.valExprs vs` is a normal value `.val (.val u)`. -/
theorem EctxItem.mem_valExprs {vs : List PLVal} {e : Expr}
    (h : e ∈ EctxItem.valExprs vs) :
    ∃ u : PLVal, e = .val (.val u) := by
  simp only [EctxItem.valExprs, List.mem_map] at h
  rcases h with ⟨u, _, rfl⟩
  exact ⟨u, rfl⟩

/-- Inversion of a single step from `.call fnName (EctxItem.valExprs argVals)`:
    since all arguments are already evaluated values, the step must be `HeadStep.callS`. -/
theorem Step.call_valExprs_inv {fnName : FunName} {argVals : List PLVal} {σ e' σ'}
    (hstep : Step (.call fnName (EctxItem.valExprs argVals)) σ e' σ') :
    ∃ fd calleeEnv heap' localBlocks retBlock,
      σ.findFun? fnName = some fd ∧
      initCallFrame σ.heap fd argVals = some (calleeEnv, heap', localBlocks, retBlock) ∧
      e' = .callWrap localBlocks retBlock fd.retSz (toRuntimeStmt calleeEnv fd.body) ∧
      σ' = { σ with heap := heap' } := by
  have hhead : HeadStep (.call fnName (EctxItem.valExprs argVals)) σ [] e' σ' [] := by
    refine Step.headStep_of_step (fun Ki e_sub heq => ?_) hstep
    cases Ki <;> simp [EctxItem.fillItem] at heq
    case callArg fnName' before after =>
      have hmem : e_sub ∈ EctxItem.valExprs argVals := by rw [heq.2]; simp
      obtain ⟨u, rfl⟩ := EctxItem.mem_valExprs hmem
      rfl
  generalize h_e : Expr.call fnName (EctxItem.valExprs argVals) = e₀ at hhead
  cases hhead with
  | callS hargs hfd hinit =>
    injection h_e with hfn hlist
    subst hfn
    cases EctxItem.valExprs_inj (hlist.trans hargs)
    exact ⟨_, _, _, _, _, hfd, hinit, rfl, rfl⟩
  | @bubbleEff Ki eff _ _ hKi he =>
    exfalso
    clear hKi
    have heq := h_e.trans he
    cases Ki <;> simp [EctxItem.fillItem] at heq
    case callArg fnName' before after =>
      have hmem : Expr.val (.eff eff) ∈ EctxItem.valExprs argVals := by rw [heq.2]; simp
      obtain ⟨u, hu⟩ := EctxItem.mem_valExprs hmem
      injection hu with hu'; injection hu'
  | _ => cases h_e

/-- Any non-unit `Outcome` translates to an effectful `RtVal`. -/
theorem RtVal.ofOutcome_ne_unit {r : Outcome} (hr : r ≠ .unit) :
    ∃ eff : Effect, RtVal.ofOutcome r = .eff eff := by
  cases r with
  | unit => exact False.elim (hr rfl)
  | ret => exact ⟨.ret, rfl⟩
  | panic => exact ⟨.panic, rfl⟩
  | brk i => exact ⟨.brk i, rfl⟩
  | cont i => exact ⟨.cont i, rfl⟩

/-- If `StepEvalStmt prog n₀ Ω s (.done r Ω')` holds at some fuel `n₀`, then at any fuel `m`,
    `StepEvalStmt prog m Ω s` either finishes with `(.done r Ω')` or runs out of fuel (`.div`). -/
theorem StepEvalStmt.done_or_div_of_done {prog : Prog} {n₀ : Nat} {Ω : PL.State} {s : Stmt} {res : StepResult}
    (h : StepEvalStmt prog n₀ Ω s res) :
    ∀ {r : Outcome} {Ω' : PL.State} (m : Nat), res = .done r Ω' →
      StepEvalStmt prog m Ω s (.done r Ω') ∨ StepEvalStmt prog m Ω s .div := by
  induction h with
  | zero => intro _ _ _ h; cases h
  | skip _ Ω =>
    intro _ _ m h; injection h with hr hΩ; subst hr; subst hΩ
    cases m with
    | zero => exact Or.inr (.zero Ω .skip)
    | succ m => exact Or.inl (.skip m Ω)
  | ret _ Ω =>
    intro _ _ m h; injection h with hr hΩ; subst hr; subst hΩ
    cases m with
    | zero => exact Or.inr (.zero Ω .ret)
    | succ m => exact Or.inl (.ret m Ω)
  | panic _ Ω =>
    intro _ _ m h; injection h with hr hΩ; subst hr; subst hΩ
    cases m with
    | zero => exact Or.inr (.zero Ω .panic)
    | succ m => exact Or.inl (.panic m Ω)
  | brk _ Ω i =>
    intro _ _ m h; injection h with hr hΩ; subst hr; subst hΩ
    cases m with
    | zero => exact Or.inr (.zero Ω (.brk i))
    | succ m => exact Or.inl (.brk m Ω i)
  | cont _ Ω i =>
    intro _ _ m h; injection h with hr hΩ; subst hr; subst hΩ
    cases m with
    | zero => exact Or.inr (.zero Ω (.cont i))
    | succ m => exact Or.inl (.cont m Ω i)
  | output hread =>
    intro _ _ m h; injection h with hr hΩ; subst hr; subst hΩ
    cases m with
    | zero => exact Or.inr (.zero _ _)
    | succ m => exact Or.inl (.output hread)
  | assign hrv hres hwrite =>
    intro _ _ m h; injection h with hr hΩ; subst hr; subst hΩ
    cases m with
    | zero => exact Or.inr (.zero _ _)
    | succ m => exact Or.inl (.assign hrv hres hwrite)
  | seqUnit _ _ ih₀ ih₁ =>
    intro r Ω₂ m h
    cases m with
    | zero => exact Or.inr (.zero _ _)
    | succ m =>
      rcases ih₀ (m + 1) rfl with h₀ | h₀
      · rcases ih₁ (m + 1) h with h₁ | h₁
        · exact Or.inl (.seqUnit h₀ h₁)
        · exact Or.inr (.seqUnit h₀ h₁)
      · exact Or.inr (.seqDiv h₀)
  | seqPropagate hr _ ih₀ =>
    intro r' Ω' m h; injection h with hr' hΩ'; subst hr'; subst hΩ'
    cases m with
    | zero => exact Or.inr (.zero _ _)
    | succ m =>
      rcases ih₀ (m + 1) rfl with h₀ | h₀
      · exact Or.inl (.seqPropagate hr h₀)
      · exact Or.inr (.seqDiv h₀)
  | seqDiv _ => intro _ _ _ h; cases h
  | ifTrue hcond htrue _ ih =>
    intro r Ω'' m h
    cases m with
    | zero => exact Or.inr (.zero _ _)
    | succ m =>
      rcases ih (m + 1) h with h₀ | h₀
      · exact Or.inl (.ifTrue hcond htrue h₀)
      · exact Or.inr (.ifTrue hcond htrue h₀)
  | ifFalse hcond _ ih =>
    intro r Ω'' m h
    cases m with
    | zero => exact Or.inr (.zero _ _)
    | succ m =>
      rcases ih (m + 1) h with h₀ | h₀
      · exact Or.inl (.ifFalse hcond h₀)
      · exact Or.inr (.ifFalse hcond h₀)
  | loopBreakInner _ ih =>
    intro _ _ m h; injection h with hr hΩ; subst hr; subst hΩ
    cases m with
    | zero => exact Or.inr (.zero _ _)
    | succ m =>
      rcases ih (m + 1) rfl with h₀ | h₀
      · exact Or.inl (.loopBreakInner h₀)
      · exact Or.inr (.loopDiv h₀)
  | loopBreakOuter _ ih =>
    intro _ _ m h; injection h with hr hΩ; subst hr; subst hΩ
    cases m with
    | zero => exact Or.inr (.zero _ _)
    | succ m =>
      rcases ih (m + 1) rfl with h₀ | h₀
      · exact Or.inl (.loopBreakOuter h₀)
      · exact Or.inr (.loopDiv h₀)
  | loopContinueInner _ _ ih₁ ih₂ =>
    intro r Ω'' m h
    cases m with
    | zero => exact Or.inr (.zero _ _)
    | succ m =>
      rcases ih₁ (m + 1) rfl with h₁ | h₁
      · rcases ih₂ m h with h₂ | h₂
        · exact Or.inl (.loopContinueInner h₁ h₂)
        · exact Or.inr (.loopContinueInner h₁ h₂)
      · exact Or.inr (.loopDiv h₁)
  | loopContinueOuter _ ih =>
    intro _ _ m h; injection h with hr hΩ; subst hr; subst hΩ
    cases m with
    | zero => exact Or.inr (.zero _ _)
    | succ m =>
      rcases ih (m + 1) rfl with h₀ | h₀
      · exact Or.inl (.loopContinueOuter h₀)
      · exact Or.inr (.loopDiv h₀)
  | loopPanic _ ih =>
    intro _ _ m h; injection h with hr hΩ; subst hr; subst hΩ
    cases m with
    | zero => exact Or.inr (.zero _ _)
    | succ m =>
      rcases ih (m + 1) rfl with h₀ | h₀
      · exact Or.inl (.loopPanic h₀)
      · exact Or.inr (.loopDiv h₀)
  | loopReturn _ ih =>
    intro _ _ m h; injection h with hr hΩ; subst hr; subst hΩ
    cases m with
    | zero => exact Or.inr (.zero _ _)
    | succ m =>
      rcases ih (m + 1) rfl with h₀ | h₀
      · exact Or.inl (.loopReturn h₀)
      · exact Or.inr (.loopDiv h₀)
  | loopDiv _ => intro _ _ _ h; cases h
  | callRet hfd hargs hinit _ hdrop hpop ih =>
    intro _ _ m h; injection h with hr hΩ; subst hr; subst hΩ
    cases m with
    | zero => exact Or.inr (.zero _ _)
    | succ m =>
      rcases ih m rfl with hbody | hbody
      · exact Or.inl (.callRet hfd hargs hinit hbody hdrop hpop)
      · exact Or.inr (.callDiv hfd hargs hinit hbody)
  | callPanic hfd hargs hinit _ ih =>
    intro _ _ m h; injection h with hr hΩ; subst hr; subst hΩ
    cases m with
    | zero => exact Or.inr (.zero _ _)
    | succ m =>
      rcases ih m rfl with hbody | hbody
      · exact Or.inl (.callPanic hfd hargs hinit hbody)
      · exact Or.inr (.callDiv hfd hargs hinit hbody)
  | callDiv _ _ _ _ => intro _ _ _ h; cases h

/-- Forward terminating simulation:
    if `StepEvalStmt prog n Ω s (.done r Ω')` holds (with `State.NoNegFrames Ω`),
    then `toRuntimeStmt Ω.getEnv? s` reduces in `k` small steps from `RtState.ofProgState prog Ω`
    to `.val (RtVal.ofOutcome r)` and `RtState.ofProgState prog Ω'`. -/
theorem stepEvalStmt_done_to_steps {prog : Prog} {n : Nat} {Ω : PL.State} {s : Stmt} {res : StepResult}
    (heval : StepEvalStmt prog n Ω s res) (hneg : State.NoNegFrames Ω) :
    ∀ {r : Outcome} {Ω' : PL.State}, res = .done r Ω' →
      ∃ k : Nat, Steps k (toRuntimeStmt Ω.getEnv? s) (RtState.ofProgState prog Ω)
        (.val (RtVal.ofOutcome r)) (RtState.ofProgState prog Ω') := by
  induction heval with
  | zero => intro _ _ h; cases h
  | skip _ _ | ret _ _ | panic _ _ | brk _ _ _ | cont _ _ _ =>
    intro _ _ h; injection h with hr hΩ; subst hr; subst hΩ
    exact ⟨0, .refl _ _⟩
  | @output _ Ω₀ p sz v hread =>
    intro _ _ h; injection h with hr hΩ; subst hr; subst hΩ
    rcases hread with ⟨hres, hsl⟩
    obtain ⟨k₁, hk₁⟩ := resolveAddr_to_steps (σ := RtState.ofProgState prog Ω₀) rfl hres
    have hfill := hk₁.fillItem .output
    have hstep : Step (.output (.val (.val [.ptr _]))) (RtState.ofProgState prog Ω₀)
        (.val .unit) (RtState.ofProgState prog Ω₀) :=
      Step.of_headStep (.outputS hsl)
    exact ⟨k₁ + 1, hfill.trans (Steps.one hstep)⟩
  | @assign _ Ω₀ Ω₁ Ω₂ p rv addr v hrv hres hwrite =>
    intro _ _ h; injection h with hr hΩ; subst hr; subst hΩ
    have hΩ₁ : Ω₁ = Ω₀ := hrv.state_eq
    subst Ω₁
    obtain ⟨k₁, hk₁⟩ := evalRval_to_steps (σ := RtState.ofProgState prog Ω₀) rfl hrv
    have hfill₁ : Steps k₁ (.store (toRuntimePlace Ω₀.getEnv? p) (toRuntimeRval Ω₀.getEnv? rv))
        (RtState.ofProgState prog Ω₀)
        (.store (toRuntimePlace Ω₀.getEnv? p) (.val (.val v)))
        (RtState.ofProgState prog Ω₀) :=
      hk₁.fillItem (.storeR (toRuntimePlace Ω₀.getEnv? p))
    obtain ⟨k₂, hk₂⟩ := resolveAddr_to_steps (σ := RtState.ofProgState prog Ω₀) rfl hres
    have hfill₂ : Steps k₂ (.store (toRuntimePlace Ω₀.getEnv? p) (.val (.val v)))
        (RtState.ofProgState prog Ω₀)
        (.store (.val (.val [.ptr addr])) (.val (.val v)))
        (RtState.ofProgState prog Ω₀) :=
      hk₂.fillItem (.storeL v)
    have hstep : Step (.store (.val (.val [.ptr addr])) (.val (.val v)))
        (RtState.ofProgState prog Ω₀) (.val .unit) (RtState.ofProgState prog Ω₂) :=
      Step.of_headStep (.storeS (RtState.writeSlice_ofProgState hwrite))
    exact ⟨k₁ + k₂ + 1, (hfill₁.trans hfill₂).trans (Steps.one hstep)⟩
  | @seqUnit _ Ω₀ Ω₁ s₀ s₁ _ heval₀ _ ih₀ ih₁ =>
    intro r Ω₂ h
    obtain ⟨k₀, hk₀⟩ := ih₀ hneg rfl
    have hfill₀ : Steps k₀ (.seq (toRuntimeStmt Ω₀.getEnv? s₀) (toRuntimeStmt Ω₀.getEnv? s₁))
        (RtState.ofProgState prog Ω₀)
        (.seq (.val .unit) (toRuntimeStmt Ω₀.getEnv? s₁))
        (RtState.ofProgState prog Ω₁) :=
      hk₀.fillItem (.seq (toRuntimeStmt Ω₀.getEnv? s₁))
    have hstep : Step (.seq (.val .unit) (toRuntimeStmt Ω₀.getEnv? s₁))
        (RtState.ofProgState prog Ω₁)
        (toRuntimeStmt Ω₀.getEnv? s₁)
        (RtState.ofProgState prog Ω₁) :=
      Step.of_headStep .seqS
    have henv₁ := StepEvalStmt.env_eq_of_ne_panic heval₀ hneg rfl (by decide)
    obtain ⟨k₁, hk₁⟩ := ih₁ (hneg.of_env_eq henv₁) h
    rw [State.getEnv?_eq_of_env_eq henv₁] at hk₁
    exact ⟨k₀ + 1 + k₁, (hfill₀.trans (Steps.one hstep)).trans hk₁⟩
  | @seqPropagate _ Ω₀ Ω₁ s₀ s₁ r₀ hr _ ih₀ =>
    intro r Ω' h; injection h with hr' hΩ'; subst hr'; subst hΩ'
    obtain ⟨k₀, hk₀⟩ := ih₀ hneg rfl
    have hfill₀ : Steps k₀ (.seq (toRuntimeStmt Ω₀.getEnv? s₀) (toRuntimeStmt Ω₀.getEnv? s₁))
        (RtState.ofProgState prog Ω₀)
        (.seq (.val (RtVal.ofOutcome r₀)) (toRuntimeStmt Ω₀.getEnv? s₁))
        (RtState.ofProgState prog Ω₁) :=
      hk₀.fillItem (.seq (toRuntimeStmt Ω₀.getEnv? s₁))
    obtain ⟨eff, heff⟩ := RtVal.ofOutcome_ne_unit hr
    rw [heff] at hfill₀ ⊢
    have hstep : Step (.seq (.val (.eff eff)) (toRuntimeStmt Ω₀.getEnv? s₁))
        (RtState.ofProgState prog Ω₁) (.val (.eff eff)) (RtState.ofProgState prog Ω₁) :=
      Step.of_headStep (.bubbleEff (Ki := .seq (toRuntimeStmt Ω₀.getEnv? s₁)) rfl rfl)
    exact ⟨k₀ + 1, hfill₀.trans (Steps.one hstep)⟩
  | seqDiv _ => intro _ _ h; cases h
  | @ifTrue _ Ω₀ Ω₁ op v s₀ s₁ _ hcond htrue _ ih =>
    intro r Ω₂ h
    have hΩ₁ : Ω₁ = Ω₀ := hcond.state_eq
    subst Ω₁
    obtain ⟨k₀, hk₀⟩ := evalOp_to_steps (σ := RtState.ofProgState prog Ω₀) rfl hcond
    have hfill₀ : Steps k₀ (.ite (toRuntimeOperand Ω₀.getEnv? op) (toRuntimeStmt Ω₀.getEnv? s₀) (toRuntimeStmt Ω₀.getEnv? s₁))
        (RtState.ofProgState prog Ω₀)
        (.ite (.val (.val (.int v))) (toRuntimeStmt Ω₀.getEnv? s₀) (toRuntimeStmt Ω₀.getEnv? s₁))
        (RtState.ofProgState prog Ω₀) :=
      hk₀.fillItem (.ite (toRuntimeStmt Ω₀.getEnv? s₀) (toRuntimeStmt Ω₀.getEnv? s₁))
    have hstep : Step (.ite (.val (.val (.int v))) (toRuntimeStmt Ω₀.getEnv? s₀) (toRuntimeStmt Ω₀.getEnv? s₁))
        (RtState.ofProgState prog Ω₀) (toRuntimeStmt Ω₀.getEnv? s₀) (RtState.ofProgState prog Ω₀) :=
      Step.of_headStep (.iteTrueS htrue)
    obtain ⟨k₁, hk₁⟩ := ih hneg h
    exact ⟨k₀ + 1 + k₁, (hfill₀.trans (Steps.one hstep)).trans hk₁⟩
  | @ifFalse _ Ω₀ Ω₁ op s₀ s₁ _ hcond _ ih =>
    intro r Ω₂ h
    have hΩ₁ : Ω₁ = Ω₀ := hcond.state_eq
    subst Ω₁
    obtain ⟨k₀, hk₀⟩ := evalOp_to_steps (σ := RtState.ofProgState prog Ω₀) rfl hcond
    have hfill₀ : Steps k₀ (.ite (toRuntimeOperand Ω₀.getEnv? op) (toRuntimeStmt Ω₀.getEnv? s₀) (toRuntimeStmt Ω₀.getEnv? s₁))
        (RtState.ofProgState prog Ω₀)
        (.ite (.val (.val (.int 0))) (toRuntimeStmt Ω₀.getEnv? s₀) (toRuntimeStmt Ω₀.getEnv? s₁))
        (RtState.ofProgState prog Ω₀) :=
      hk₀.fillItem (.ite (toRuntimeStmt Ω₀.getEnv? s₀) (toRuntimeStmt Ω₀.getEnv? s₁))
    have hstep : Step (.ite (.val (.val (.int 0))) (toRuntimeStmt Ω₀.getEnv? s₀) (toRuntimeStmt Ω₀.getEnv? s₁))
        (RtState.ofProgState prog Ω₀) (toRuntimeStmt Ω₀.getEnv? s₁) (RtState.ofProgState prog Ω₀) :=
      Step.of_headStep .iteFalseS
    obtain ⟨k₁, hk₁⟩ := ih hneg h
    exact ⟨k₀ + 1 + k₁, (hfill₀.trans (Steps.one hstep)).trans hk₁⟩
  | @loopBreakInner _ Ω₀ _ body _ ih =>
    intro _ _ h; injection h with hr hΩ; subst hr; subst hΩ
    obtain ⟨k₀, hk₀⟩ := ih hneg rfl
    have hfill₀ := hk₀.fillItem (.loop (toRuntimeStmt Ω₀.getEnv? body))
    exact ⟨k₀ + 1, hfill₀.trans (Steps.one (Step.of_headStep .loopBrkZeroS))⟩
  | @loopBreakOuter _ Ω₀ _ body _ _ ih =>
    intro _ _ h; injection h with hr hΩ; subst hr; subst hΩ
    obtain ⟨k₀, hk₀⟩ := ih hneg rfl
    have hfill₀ := hk₀.fillItem (.loop (toRuntimeStmt Ω₀.getEnv? body))
    exact ⟨k₀ + 1, hfill₀.trans (Steps.one (Step.of_headStep .loopBrkSuccS))⟩
  | @loopContinueInner _ Ω₀ Ω₁ body _ heval₁ _ ih₁ ih₂ =>
    intro r Ω₂ h
    obtain ⟨k₁, hk₁⟩ := ih₁ hneg rfl
    have hfill₁ := hk₁.fillItem (.loop (toRuntimeStmt Ω₀.getEnv? body))
    have hstep : Step (.loop (.val (.eff (.cont 0))) (toRuntimeStmt Ω₀.getEnv? body))
        (RtState.ofProgState prog Ω₁)
        (toRuntimeStmt Ω₀.getEnv? (.loop body))
        (RtState.ofProgState prog Ω₁) :=
      Step.of_headStep .loopContZeroS
    have henv₁ := StepEvalStmt.env_eq_of_ne_panic heval₁ hneg rfl (by decide)
    obtain ⟨k₂, hk₂⟩ := ih₂ (hneg.of_env_eq henv₁) h
    rw [State.getEnv?_eq_of_env_eq henv₁] at hk₂
    exact ⟨k₁ + 1 + k₂, (hfill₁.trans (Steps.one hstep)).trans hk₂⟩
  | @loopContinueOuter _ Ω₀ _ body _ _ ih =>
    intro _ _ h; injection h with hr hΩ; subst hr; subst hΩ
    obtain ⟨k₀, hk₀⟩ := ih hneg rfl
    have hfill₀ := hk₀.fillItem (.loop (toRuntimeStmt Ω₀.getEnv? body))
    exact ⟨k₀ + 1, hfill₀.trans (Steps.one (Step.of_headStep .loopContSuccS))⟩
  | @loopPanic _ Ω₀ _ body _ ih =>
    intro _ _ h; injection h with hr hΩ; subst hr; subst hΩ
    obtain ⟨k₀, hk₀⟩ := ih hneg rfl
    have hfill₀ := hk₀.fillItem (.loop (toRuntimeStmt Ω₀.getEnv? body))
    exact ⟨k₀ + 1, hfill₀.trans (Steps.one (Step.of_headStep .loopPanicS))⟩
  | @loopReturn _ Ω₀ _ body _ ih =>
    intro _ _ h; injection h with hr hΩ; subst hr; subst hΩ
    obtain ⟨k₀, hk₀⟩ := ih hneg rfl
    have hfill₀ := hk₀.fillItem (.loop (toRuntimeStmt Ω₀.getEnv? body))
    exact ⟨k₀ + 1, hfill₀.trans (Steps.one (Step.of_headStep .loopRetS))⟩
  | loopDiv _ => intro _ _ h; cases h
  | @callRet _ Ω₀ Ω₁ Ω₂ Ω₃ Ω₄ Ω₅ dest fnName args fd hfd hargs hinit hbody hdrop hpop ih =>
    intro _ Ω' h; injection h with hr hΩ; subst hr; subst Ω'
    obtain ⟨argVals, localBlocks, retBlock, hforall, hinitFrame, hneg₂, hnodup, hlen, henv₂, hgt₂⟩ :=
      passArgs_initVars_to_initCallFrame hneg hargs hinit
    obtain ⟨k_args, hk_args⟩ :=
      evalArgs_to_steps (fnName := fnName) (σ := RtState.ofProgState prog Ω₀) [] rfl hforall
    simp only [EctxItem.valExprs_nil, List.nil_append] at hk_args
    have hstep_call : Step (.call fnName (EctxItem.valExprs argVals))
        (RtState.ofProgState prog Ω₀)
        (.callWrap localBlocks retBlock fd.retSz (toRuntimeStmt Ω₂.getEnv? fd.body))
        (RtState.ofProgState prog Ω₂) :=
      Step.of_headStep (.callS rfl (by simpa using hfd) hinitFrame)
    obtain ⟨k_body, hk_body⟩ := ih hneg₂ rfl
    have hfill_body := hk_body.fillItem (.callWrap localBlocks retBlock fd.retSz)
    have henv₃ := StepEvalStmt.env_eq_of_ne_panic hbody hneg₂ rfl (by decide)
    obtain ⟨v_ret, heap_pop, addr, hpopFrame, hres, hwrite_mem, _⟩ :=
      dropVars_popReturn_to_popCallFrame hneg hneg₂ hnodup hlen henv₂ hgt₂ henv₃ hdrop hpop
    let Ω_pop : PL.State := { env := Ω₀.env, mem := heap_pop }
    have hstep_ret : Step (.callWrap localBlocks retBlock fd.retSz (.val (.eff .ret)))
        (RtState.ofProgState prog Ω₃)
        (.val (.val v_ret))
        (RtState.ofProgState prog Ω_pop) :=
      Step.of_headStep (.callWrapRetS hpopFrame)
    have hk_call_all : Steps (k_args + 1 + k_body + 1)
        (.call fnName (args.map (toRuntimeOperand Ω₀.getEnv?)))
        (RtState.ofProgState prog Ω₀)
        (.val (.val v_ret))
        (RtState.ofProgState prog Ω_pop) :=
      ((hk_args.trans (Steps.one hstep_call)).trans hfill_body).trans (Steps.one hstep_ret)
    have hfill_storeR : Steps (k_args + 1 + k_body + 1)
        (.store (toRuntimePlace Ω₀.getEnv? dest) (.call fnName (args.map (toRuntimeOperand Ω₀.getEnv?))))
        (RtState.ofProgState prog Ω₀)
        (.store (toRuntimePlace Ω₀.getEnv? dest) (.val (.val v_ret)))
        (RtState.ofProgState prog Ω_pop) :=
      hk_call_all.fillItem (.storeR (toRuntimePlace Ω₀.getEnv? dest))
    obtain ⟨k_dest, hk_dest⟩ :=
      resolveAddr_to_steps (Ω := Ω_pop) (σ := RtState.ofProgState prog Ω_pop) rfl hres
    have hfill_storeL : Steps k_dest
        (.store (toRuntimePlace Ω₀.getEnv? dest) (.val (.val v_ret)))
        (RtState.ofProgState prog Ω_pop)
        (.store (.val (.val [.ptr addr])) (.val (.val v_ret)))
        (RtState.ofProgState prog Ω_pop) :=
      hk_dest.fillItem (.storeL v_ret)
    have hwrite_rt : (RtState.ofProgState prog Ω_pop).writeSlice addr v_ret =
        some (RtState.ofProgState prog Ω₅) := by
      simp [RtState.writeSlice, RtState.ofProgState, Ω_pop, hwrite_mem]
    have hstep_store : Step (.store (.val (.val [.ptr addr])) (.val (.val v_ret)))
        (RtState.ofProgState prog Ω_pop) (.val .unit) (RtState.ofProgState prog Ω₅) :=
      Step.of_headStep (.storeS hwrite_rt)
    exact ⟨(k_args + 1 + k_body + 1) + k_dest + 1,
      (hfill_storeR.trans hfill_storeL).trans (Steps.one hstep_store)⟩
  | @callPanic _ Ω₀ Ω₁ Ω₂ Ω₃ dest fnName args fd hfd hargs hinit _ ih =>
    intro _ Ω' h; injection h with hr hΩ; subst hr; subst Ω'
    obtain ⟨argVals, localBlocks, retBlock, hforall, hinitFrame, hneg₂, _, _, _, _⟩ :=
      passArgs_initVars_to_initCallFrame hneg hargs hinit
    obtain ⟨k_args, hk_args⟩ :=
      evalArgs_to_steps (fnName := fnName) (σ := RtState.ofProgState prog Ω₀) [] rfl hforall
    simp only [EctxItem.valExprs_nil, List.nil_append] at hk_args
    have hstep_call : Step (.call fnName (EctxItem.valExprs argVals))
        (RtState.ofProgState prog Ω₀)
        (.callWrap localBlocks retBlock fd.retSz (toRuntimeStmt Ω₂.getEnv? fd.body))
        (RtState.ofProgState prog Ω₂) :=
      Step.of_headStep (.callS rfl (by simpa using hfd) hinitFrame)
    obtain ⟨k_body, hk_body⟩ := ih hneg₂ rfl
    have hfill_body := hk_body.fillItem (.callWrap localBlocks retBlock fd.retSz)
    have hstep_panic : Step (.callWrap localBlocks retBlock fd.retSz (.val (.eff .panic)))
        (RtState.ofProgState prog Ω₃)
        (.val (.eff .panic))
        (RtState.ofProgState prog Ω₃) :=
      Step.of_headStep .callWrapPanicS
    have hk_call_all : Steps (k_args + 1 + k_body + 1)
        (.call fnName (args.map (toRuntimeOperand Ω₀.getEnv?)))
        (RtState.ofProgState prog Ω₀)
        (.val (.eff .panic))
        (RtState.ofProgState prog Ω₃) :=
      ((hk_args.trans (Steps.one hstep_call)).trans hfill_body).trans (Steps.one hstep_panic)
    have hfill_storeR : Steps (k_args + 1 + k_body + 1)
        (.store (toRuntimePlace Ω₀.getEnv? dest) (.call fnName (args.map (toRuntimeOperand Ω₀.getEnv?))))
        (RtState.ofProgState prog Ω₀)
        (.store (toRuntimePlace Ω₀.getEnv? dest) (.val (.eff .panic)))
        (RtState.ofProgState prog Ω₃) :=
      hk_call_all.fillItem (.storeR (toRuntimePlace Ω₀.getEnv? dest))
    have hstep_bubble : Step (.store (toRuntimePlace Ω₀.getEnv? dest) (.val (.eff .panic)))
        (RtState.ofProgState prog Ω₃)
        (.val (.eff .panic))
        (RtState.ofProgState prog Ω₃) :=
      Step.of_headStep (.bubbleEff (Ki := .storeR (toRuntimePlace Ω₀.getEnv? dest)) rfl rfl)
    exact ⟨(k_args + 1 + k_body + 1) + 1, hfill_storeR.trans (Steps.one hstep_bubble)⟩
  | callDiv _ _ _ _ => intro _ _ h; cases h

/-- Forward diverging simulation:
    if `StepEvalStmt prog n Ω s .div` holds (with `State.NoNegFrames Ω`),
    then `toRuntimeStmt Ω.getEnv? s` can take at least `n` small steps from `RtState.ofProgState prog Ω`. -/
theorem stepEvalStmt_div_to_steps {prog : Prog} {n : Nat} {Ω : PL.State} {s : Stmt} {res : StepResult}
    (heval : StepEvalStmt prog n Ω s res) (hneg : State.NoNegFrames Ω) :
    res = .div →
      ∃ e' σ', Steps n (toRuntimeStmt Ω.getEnv? s) (RtState.ofProgState prog Ω) e' σ' := by
  induction heval with
  | zero Ω s =>
    intro _
    exact ⟨_, _, .refl _ _⟩
  | skip _ _ | ret _ _ | panic _ _ | brk _ _ _ | cont _ _ _ | output _ | assign _ _ _
  | seqPropagate _ _ | loopBreakInner _ | loopBreakOuter _ | loopContinueOuter _
  | loopPanic _ | loopReturn _ | callRet _ _ _ _ _ _ | callPanic _ _ _ _ =>
    intro h; cases h
  | @seqUnit n' Ω₀ Ω₁ s₀ s₁ _ heval₀ _ _ ih₁ =>
    intro hdiv
    obtain ⟨k₀, hk₀⟩ := stepEvalStmt_done_to_steps heval₀ hneg rfl
    have hfill₀ : Steps k₀ (.seq (toRuntimeStmt Ω₀.getEnv? s₀) (toRuntimeStmt Ω₀.getEnv? s₁))
        (RtState.ofProgState prog Ω₀)
        (.seq (.val .unit) (toRuntimeStmt Ω₀.getEnv? s₁))
        (RtState.ofProgState prog Ω₁) :=
      hk₀.fillItem (.seq (toRuntimeStmt Ω₀.getEnv? s₁))
    have hstep : Step (.seq (.val .unit) (toRuntimeStmt Ω₀.getEnv? s₁))
        (RtState.ofProgState prog Ω₁)
        (toRuntimeStmt Ω₀.getEnv? s₁)
        (RtState.ofProgState prog Ω₁) :=
      Step.of_headStep .seqS
    have henv₁ := StepEvalStmt.env_eq_of_ne_panic heval₀ hneg rfl (by decide)
    obtain ⟨e', σ', hk₁⟩ := ih₁ (hneg.of_env_eq henv₁) hdiv
    rw [State.getEnv?_eq_of_env_eq henv₁] at hk₁
    exact ((hfill₀.trans (Steps.one hstep)).trans hk₁).of_le (by omega)
  | @seqDiv _ Ω₀ s₀ s₁ _ ih₀ =>
    intro _
    obtain ⟨e', σ', hk₀⟩ := ih₀ hneg rfl
    exact ⟨_, _, hk₀.fillItem (.seq (toRuntimeStmt Ω₀.getEnv? s₁))⟩
  | @ifTrue n' Ω₀ Ω₁ op v s₀ s₁ _ hcond htrue _ ih =>
    intro hdiv
    have hΩ₁ : Ω₁ = Ω₀ := hcond.state_eq
    subst Ω₁
    obtain ⟨k₀, hk₀⟩ := evalOp_to_steps (σ := RtState.ofProgState prog Ω₀) rfl hcond
    have hfill₀ := hk₀.fillItem (.ite (toRuntimeStmt Ω₀.getEnv? s₀) (toRuntimeStmt Ω₀.getEnv? s₁))
    have hstep : Step (.ite (.val (.val (.int v))) (toRuntimeStmt Ω₀.getEnv? s₀) (toRuntimeStmt Ω₀.getEnv? s₁))
        (RtState.ofProgState prog Ω₀) (toRuntimeStmt Ω₀.getEnv? s₀) (RtState.ofProgState prog Ω₀) :=
      Step.of_headStep (.iteTrueS htrue)
    obtain ⟨e', σ', hk₁⟩ := ih hneg hdiv
    exact ((hfill₀.trans (Steps.one hstep)).trans hk₁).of_le (by omega)
  | @ifFalse n' Ω₀ Ω₁ op s₀ s₁ _ hcond _ ih =>
    intro hdiv
    have hΩ₁ : Ω₁ = Ω₀ := hcond.state_eq
    subst Ω₁
    obtain ⟨k₀, hk₀⟩ := evalOp_to_steps (σ := RtState.ofProgState prog Ω₀) rfl hcond
    have hfill₀ := hk₀.fillItem (.ite (toRuntimeStmt Ω₀.getEnv? s₀) (toRuntimeStmt Ω₀.getEnv? s₁))
    have hstep : Step (.ite (.val (.val (.int 0))) (toRuntimeStmt Ω₀.getEnv? s₀) (toRuntimeStmt Ω₀.getEnv? s₁))
        (RtState.ofProgState prog Ω₀) (toRuntimeStmt Ω₀.getEnv? s₁) (RtState.ofProgState prog Ω₀) :=
      Step.of_headStep .iteFalseS
    obtain ⟨e', σ', hk₁⟩ := ih hneg hdiv
    exact ((hfill₀.trans (Steps.one hstep)).trans hk₁).of_le (by omega)
  | @loopContinueInner n' Ω₀ Ω₁ body _ heval₁ _ _ ih₂ =>
    intro hdiv
    obtain ⟨k₁, hk₁⟩ := stepEvalStmt_done_to_steps heval₁ hneg rfl
    have hfill₁ := hk₁.fillItem (.loop (toRuntimeStmt Ω₀.getEnv? body))
    have hstep : Step (.loop (.val (.eff (.cont 0))) (toRuntimeStmt Ω₀.getEnv? body))
        (RtState.ofProgState prog Ω₁)
        (toRuntimeStmt Ω₀.getEnv? (.loop body))
        (RtState.ofProgState prog Ω₁) :=
      Step.of_headStep .loopContZeroS
    have henv₁ := StepEvalStmt.env_eq_of_ne_panic heval₁ hneg rfl (by decide)
    obtain ⟨e', σ', hk₂⟩ := ih₂ (hneg.of_env_eq henv₁) hdiv
    rw [State.getEnv?_eq_of_env_eq henv₁] at hk₂
    exact ((hfill₁.trans (Steps.one hstep)).trans hk₂).of_le (by omega)
  | @loopDiv _ Ω₀ body _ ih =>
    intro _
    obtain ⟨e', σ', hk₀⟩ := ih hneg rfl
    exact ⟨_, _, hk₀.fillItem (.loop (toRuntimeStmt Ω₀.getEnv? body))⟩
  | @callDiv n' Ω₀ Ω₁ Ω₂ dest fnName args fd hfd hargs hinit _ ih =>
    intro _
    obtain ⟨argVals, localBlocks, retBlock, hforall, hinitFrame, hneg₂, _, _, _, _⟩ :=
      passArgs_initVars_to_initCallFrame hneg hargs hinit
    obtain ⟨k_args, hk_args⟩ :=
      evalArgs_to_steps (fnName := fnName) (σ := RtState.ofProgState prog Ω₀) [] rfl hforall
    simp only [EctxItem.valExprs_nil, List.nil_append] at hk_args
    have hstep_call : Step (.call fnName (EctxItem.valExprs argVals))
        (RtState.ofProgState prog Ω₀)
        (.callWrap localBlocks retBlock fd.retSz (toRuntimeStmt Ω₂.getEnv? fd.body))
        (RtState.ofProgState prog Ω₂) :=
      Step.of_headStep (.callS rfl (by simpa using hfd) hinitFrame)
    obtain ⟨e_body, σ_body, hk_body⟩ := ih hneg₂ rfl
    have hfill_body := hk_body.fillItem (.callWrap localBlocks retBlock fd.retSz)
    have hk_call_all := (hk_args.trans (Steps.one hstep_call)).trans hfill_body
    have hfill_storeR := hk_call_all.fillItem (.storeR (toRuntimePlace Ω₀.getEnv? dest))
    exact hfill_storeR.of_le (by omega)

/-- Forward divergence equivalence: `Diverges prog Ω s` implies `SmallStepDiverges`. -/
theorem diverges_to_smallStepDiverges {prog : Prog} {Ω : PL.State} {s : Stmt}
    (hneg : State.NoNegFrames Ω) (hdiv : Diverges prog Ω s) :
    SmallStepDiverges (toRuntimeStmt Ω.getEnv? s) (RtState.ofProgState prog Ω) :=
  fun n => stepEvalStmt_div_to_steps (hdiv n) hneg rfl

/-- Inversion of a step from `.output (.val (.val u₀))`. -/
theorem Step.output_normalVal_inv {u₀ : PLVal} {σ : RtState} {e' : Expr} {σ' : RtState}
    (hs : Step (.output (.val (.val u₀))) σ e' σ') :
    ∃ addr sz v, u₀ = [.ptr addr] ∧ σ.readSlice addr sz = some v ∧ e' = .val .unit ∧ σ' = σ := by
  have hhead := Step.single_hole_val_inv (Ki := .output) trivial hs
  generalize h_e : EctxItem.output.fillItem (.val (.val u₀)) = e₀ at hhead
  cases hhead with
  | @outputS addr sz v _ hsl =>
    simp only [EctxItem.fillItem, Expr.output.injEq, Expr.val.injEq, RtVal.val.injEq] at h_e
    subst h_e
    exact ⟨addr, sz, v, rfl, hsl, rfl, rfl⟩
  | @bubbleEff Ki _ _ _ _ he =>
    exact False.elim (EctxItem.fillItem_normalVal_ne_fillItem_eff (Ki₀ := .output) trivial (h_e.trans he))
  | _ => cases h_e

/-- Inversion of a step from `.store (.val (.val u₀)) (.val (.val v))`. -/
theorem Step.store_normalVal_inv {u₀ v : PLVal} {σ : RtState} {e' : Expr} {σ' : RtState}
    (hs : Step (.store (.val (.val u₀)) (.val (.val v))) σ e' σ') :
    ∃ addr : Addr, u₀ = [.ptr addr] ∧ σ.writeSlice addr v = some σ' ∧ e' = .val .unit := by
  have hhead := Step.single_hole_val_inv (Ki := .storeL v) trivial hs
  generalize h_e : (EctxItem.storeL v).fillItem (.val (.val u₀)) = e₀ at hhead
  cases hhead with
  | @storeS addr _ _ _ hwrite =>
    simp only [EctxItem.fillItem, Expr.store.injEq, Expr.val.injEq, RtVal.val.injEq] at h_e
    rcases h_e with ⟨rfl, rfl⟩
    exact ⟨addr, rfl, hwrite, rfl⟩
  | @bubbleEff Ki _ _ _ _ he =>
    exact False.elim (EctxItem.fillItem_normalVal_ne_fillItem_eff (Ki₀ := .storeL v) trivial (h_e.trans he))
  | _ => cases h_e

/-- Inversion of a step from `.ite (.val (.val u)) e₀ e₁`. -/
theorem Step.ite_normalVal_inv {u : PLVal} {e₀ e₁ : Expr} {σ : RtState} {e' : Expr} {σ' : RtState}
    (hs : Step (.ite (.val (.val u)) e₀ e₁) σ e' σ') :
    σ' = σ ∧ ((∃ c : Int, c ≠ 0 ∧ u = .int c ∧ e' = e₀) ∨ (u = .int 0 ∧ e' = e₁)) := by
  have hhead := Step.single_hole_val_inv (Ki := .ite e₀ e₁) trivial hs
  generalize h_e : (EctxItem.ite e₀ e₁).fillItem (.val (.val u)) = e_full at hhead
  cases hhead with
  | @iteTrueS c _ _ _ hc =>
    simp only [EctxItem.fillItem, Expr.ite.injEq, Expr.val.injEq, RtVal.val.injEq] at h_e
    rcases h_e with ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, Or.inl ⟨c, hc, rfl, rfl⟩⟩
  | iteFalseS =>
    simp only [EctxItem.fillItem, Expr.ite.injEq, Expr.val.injEq, RtVal.val.injEq] at h_e
    rcases h_e with ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
  | @bubbleEff Ki _ _ _ _ he =>
    exact False.elim (EctxItem.fillItem_normalVal_ne_fillItem_eff (Ki₀ := .ite e₀ e₁) trivial (h_e.trans he))
  | _ => cases h_e

/-- Inversion of a step from `.loop (.val (RtVal.ofOutcome r₀)) body`. -/
theorem Step.loop_outcome_inv {r₀ : Outcome} {body : Expr} {σ : RtState} {e' : Expr} {σ' : RtState}
    (hs : Step (.loop (.val (RtVal.ofOutcome r₀)) body) σ e' σ') :
    σ' = σ ∧
    ((r₀ = .brk 0 ∧ e' = .val .unit) ∨
     (∃ i, r₀ = .brk (i + 1) ∧ e' = .val (.eff (.brk i))) ∨
     (r₀ = .cont 0 ∧ e' = .loop body body) ∨
     (∃ i, r₀ = .cont (i + 1) ∧ e' = .val (.eff (.cont i))) ∨
     (r₀ = .panic ∧ e' = .val (.eff .panic)) ∨
     (r₀ = .ret ∧ e' = .val (.eff .ret))) := by
  have hhead := Step.single_hole_val_inv (Ki := .loop body) trivial hs
  generalize h_e : (EctxItem.loop body).fillItem (.val (RtVal.ofOutcome r₀)) = e_full at hhead
  cases hhead with
  | loopBrkZeroS =>
    simp only [EctxItem.fillItem, Expr.loop.injEq, Expr.val.injEq] at h_e
    rcases h_e with ⟨h_out, rfl⟩
    have hr₀ : r₀ = .brk 0 := RtVal.ofOutcome_inj (by simpa using h_out)
    exact ⟨rfl, Or.inl ⟨hr₀, rfl⟩⟩
  | @loopBrkSuccS i _ _ =>
    simp only [EctxItem.fillItem, Expr.loop.injEq, Expr.val.injEq] at h_e
    rcases h_e with ⟨h_out, rfl⟩
    have hr₀ : r₀ = .brk (i + 1) := RtVal.ofOutcome_inj (by simpa using h_out)
    exact ⟨rfl, Or.inr (Or.inl ⟨i, hr₀, rfl⟩)⟩
  | loopContZeroS =>
    simp only [EctxItem.fillItem, Expr.loop.injEq, Expr.val.injEq] at h_e
    rcases h_e with ⟨h_out, rfl⟩
    have hr₀ : r₀ = .cont 0 := RtVal.ofOutcome_inj (by simpa using h_out)
    exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨hr₀, rfl⟩))⟩
  | @loopContSuccS i _ _ =>
    simp only [EctxItem.fillItem, Expr.loop.injEq, Expr.val.injEq] at h_e
    rcases h_e with ⟨h_out, rfl⟩
    have hr₀ : r₀ = .cont (i + 1) := RtVal.ofOutcome_inj (by simpa using h_out)
    exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hr₀, rfl⟩)))⟩
  | loopPanicS =>
    simp only [EctxItem.fillItem, Expr.loop.injEq, Expr.val.injEq] at h_e
    rcases h_e with ⟨h_out, rfl⟩
    have hr₀ : r₀ = .panic := RtVal.ofOutcome_inj (by simpa using h_out)
    exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hr₀, rfl⟩))))⟩
  | loopRetS =>
    simp only [EctxItem.fillItem, Expr.loop.injEq, Expr.val.injEq] at h_e
    rcases h_e with ⟨h_out, rfl⟩
    have hr₀ : r₀ = .ret := RtVal.ofOutcome_inj (by simpa using h_out)
    exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hr₀, rfl⟩))))⟩
  | @bubbleEff Ki eff _ _ hKi he =>
    exfalso
    cases r₀ with
    | unit =>
      exact EctxItem.fillItem_normalVal_ne_fillItem_eff (Ki₀ := .loop body) trivial (h_e.trans he)
    | ret | panic | brk _ | cont _ =>
      obtain ⟨rfl, _⟩ := EctxItem.fillItem_eff_inj (h_e.trans he)
      cases hKi
  | _ => cases h_e

/-- Inversion of a step from `.callWrap lbs rb rsz (.val (RtVal.ofOutcome r₀))`. -/
theorem Step.callWrap_outcome_inv {lbs : List BlockId} {rb : BlockId} {rsz : Nat}
    {r₀ : Outcome} {σ : RtState} {e' : Expr} {σ' : RtState}
    (hs : Step (.callWrap lbs rb rsz (.val (RtVal.ofOutcome r₀))) σ e' σ') :
    (∃ v_ret heap', r₀ = .ret ∧ popCallFrame σ.heap lbs rb rsz = some (v_ret, heap') ∧
      e' = .val (.val v_ret) ∧ σ' = { σ with heap := heap' }) ∨
    (r₀ = .panic ∧ e' = .val (.eff .panic) ∧ σ' = σ) := by
  have hhead := Step.single_hole_val_inv (Ki := .callWrap lbs rb rsz) trivial hs
  generalize h_e : (EctxItem.callWrap lbs rb rsz).fillItem (.val (RtVal.ofOutcome r₀)) = e_full at hhead
  cases hhead with
  | @callWrapRetS _ _ _ v_ret heap' _ hpop =>
    simp only [EctxItem.fillItem, Expr.callWrap.injEq, Expr.val.injEq] at h_e
    rcases h_e with ⟨rfl, rfl, rfl, h_out⟩
    have hr₀ : r₀ = .ret := RtVal.ofOutcome_inj (by simpa using h_out)
    exact Or.inl ⟨v_ret, heap', hr₀, hpop, rfl, rfl⟩
  | callWrapPanicS =>
    simp only [EctxItem.fillItem, Expr.callWrap.injEq, Expr.val.injEq] at h_e
    rcases h_e with ⟨rfl, rfl, rfl, h_out⟩
    have hr₀ : r₀ = .panic := RtVal.ofOutcome_inj (by simpa using h_out)
    exact Or.inr ⟨hr₀, rfl, rfl⟩
  | @bubbleEff Ki eff _ _ hKi he =>
    exfalso
    cases r₀ with
    | unit =>
      exact EctxItem.fillItem_normalVal_ne_fillItem_eff (Ki₀ := .callWrap lbs rb rsz) trivial (h_e.trans he)
    | ret | panic | brk _ | cont _ =>
      obtain ⟨rfl, _⟩ := EctxItem.fillItem_eff_inj (h_e.trans he)
      cases hKi
  | _ => cases h_e

/-- Backward terminating simulation:
    if `toRuntimeStmt Ω.getEnv? s` reduces in `k` small steps from `RtState.ofProgState prog Ω`
    (with `State.NoNegFrames Ω`) to `.val v` and `σ'`, then there exist fuel `n`, outcome `r`,
    and state `Ω'` such that `v = RtVal.ofOutcome r`, `σ' = RtState.ofProgState prog Ω'`,
    and `StepEvalStmt prog n Ω s (.done r Ω')`. -/
theorem steps_to_stepEvalStmt_done {prog : Prog} {k : Nat} {Ω : PL.State} {s : Stmt}
    {v : RtVal} {σ' : RtState}
    (hneg : State.NoNegFrames Ω)
    (hsteps : Steps k (toRuntimeStmt Ω.getEnv? s) (RtState.ofProgState prog Ω) (.val v) σ') :
    ∃ n : Nat, ∃ r : Outcome, ∃ Ω' : PL.State,
      v = RtVal.ofOutcome r ∧
      σ' = RtState.ofProgState prog Ω' ∧
      StepEvalStmt prog n Ω s (.done r Ω') := by
  induction k using Nat.strongRecOn generalizing Ω s v σ' with
  | ind k ih =>
    cases s with
    | skip =>
      obtain ⟨_, hval, hσ'⟩ := Steps.val_inv hsteps
      injection hval with hv
      exact ⟨1, .unit, Ω, hv, hσ', .skip 0 Ω⟩
    | ret =>
      obtain ⟨_, hval, hσ'⟩ := Steps.val_inv hsteps
      injection hval with hv
      exact ⟨1, .ret, Ω, hv, hσ', .ret 0 Ω⟩
    | panic =>
      obtain ⟨_, hval, hσ'⟩ := Steps.val_inv hsteps
      injection hval with hv
      exact ⟨1, .panic, Ω, hv, hσ', .panic 0 Ω⟩
    | brk i =>
      obtain ⟨_, hval, hσ'⟩ := Steps.val_inv hsteps
      injection hval with hv
      exact ⟨1, .brk i, Ω, hv, hσ', .brk 0 Ω i⟩
    | cont i =>
      obtain ⟨_, hval, hσ'⟩ := Steps.val_inv hsteps
      injection hval with hv
      exact ⟨1, .cont i, Ω, hv, hσ', .cont 0 Ω i⟩
    | output p =>
      change Steps k (EctxItem.output.fillItem (toRuntimePlace Ω.getEnv? p)) _ _ _ at hsteps
      obtain ⟨k₀, k_rem, v₀, σ₁, _, hk₀, hk_rem⟩ := Steps.fillItem_reaches_val .output hsteps
      obtain ⟨hσ₁, u₀, rfl, hres_fn⟩ := steps_toRuntimePlace_inv rfl hk₀
      rw [hσ₁] at hk_rem
      cases hk_rem with
      | step hs hrest =>
        obtain ⟨addr, sz, u, rfl, hsl, rfl, rfl⟩ := Step.output_normalVal_inv hs
        obtain ⟨_, hval, hσ'⟩ := Steps.val_inv hrest
        injection hval with hv
        exact ⟨1, .unit, Ω, hv, hσ', .output ⟨hres_fn addr rfl, hsl⟩⟩
    | assign p rv =>
      change Steps k ((EctxItem.storeR (toRuntimePlace Ω.getEnv? p)).fillItem (toRuntimeRval Ω.getEnv? rv)) _ _ _ at hsteps
      obtain ⟨k₁, k_rem₁, v₁, σ₁, _, hk₁, hk_rem₁⟩ := Steps.fillItem_reaches_val (.storeR _) hsteps
      obtain ⟨hσ₁, u, rfl, hrv⟩ := steps_to_evalRval rfl hk₁
      rw [hσ₁] at hk_rem₁
      change Steps k_rem₁ ((EctxItem.storeL u).fillItem (toRuntimePlace Ω.getEnv? p)) _ _ _ at hk_rem₁
      obtain ⟨k₂, k_rem₂, v₂, σ₂, _, hk₂, hk_rem₂⟩ := Steps.fillItem_reaches_val (.storeL u) hk_rem₁
      obtain ⟨hσ₂, u₀, rfl, hres_fn⟩ := steps_toRuntimePlace_inv rfl hk₂
      rw [hσ₂] at hk_rem₂
      cases hk_rem₂ with
      | step hs hrest =>
        obtain ⟨addr, rfl, hw_rt, rfl⟩ := Step.store_normalVal_inv hs
        obtain ⟨Ω', hwrite, rfl⟩ := RtState.of_writeSlice_ofProgState hw_rt
        obtain ⟨_, hval, hσ'⟩ := Steps.val_inv hrest
        injection hval with hv
        exact ⟨1, .unit, Ω', hv, hσ', .assign hrv (hres_fn addr rfl) hwrite⟩
    | seq s₀ s₁ =>
      change Steps k ((EctxItem.seq (toRuntimeStmt Ω.getEnv? s₁)).fillItem (toRuntimeStmt Ω.getEnv? s₀)) _ _ _ at hsteps
      obtain ⟨k₀, k_rem, v₀, σ₁, hk_eq, hk₀, hk_rem⟩ := Steps.fillItem_reaches_val (.seq _) hsteps
      cases hk_rem with
      | @step k_rem' _ _ _ _ _ _ hs hrest =>
        obtain ⟨n₀, r₀, Ω₁, rfl, rfl, heval₀⟩ := ih k₀ (by omega) hneg hk₀
        by_cases hr₀ : r₀ = .unit
        · subst hr₀
          have hs_seq : Step (.seq (.val .unit) (toRuntimeStmt Ω.getEnv? s₁))
              (RtState.ofProgState prog Ω₁) (toRuntimeStmt Ω.getEnv? s₁) (RtState.ofProgState prog Ω₁) :=
            Step.of_headStep .seqS
          obtain ⟨rfl, rfl⟩ := hs.deterministic hs_seq
          have henv₁ := StepEvalStmt.env_eq_of_ne_panic heval₀ hneg rfl (by decide)
          rw [← State.getEnv?_eq_of_env_eq henv₁] at hrest
          obtain ⟨n₁, r, Ω₂, rfl, rfl, heval₁⟩ := ih k_rem' (by omega) (hneg.of_env_eq henv₁) hrest
          exact ⟨n₀ + n₁ + 1, r, Ω₂, rfl, rfl,
            .seqUnit (heval₀.mono_done (by omega)) (heval₁.mono_done (by omega))⟩
        · obtain ⟨eff, heff⟩ := RtVal.ofOutcome_ne_unit hr₀
          rw [heff] at hs
          have hs_bub : Step (.seq (.val (.eff eff)) (toRuntimeStmt Ω.getEnv? s₁))
              (RtState.ofProgState prog Ω₁) (.val (.eff eff)) (RtState.ofProgState prog Ω₁) :=
            Step.of_headStep (.bubbleEff (Ki := .seq _) rfl rfl)
          obtain ⟨rfl, rfl⟩ := hs.deterministic hs_bub
          obtain ⟨_, hval, hσ'⟩ := Steps.val_inv hrest
          injection hval with hv
          exact ⟨n₀ + 1, r₀, Ω₁, hv.trans heff.symm, hσ',
            .seqPropagate hr₀ (heval₀.mono_done (by omega))⟩
    | ite cond s₀ s₁ =>
      change Steps k ((EctxItem.ite (toRuntimeStmt Ω.getEnv? s₀) (toRuntimeStmt Ω.getEnv? s₁)).fillItem
        (toRuntimeOperand Ω.getEnv? cond)) _ _ _ at hsteps
      obtain ⟨k₀, k_rem, v₀, σ₁, hk_eq, hk₀, hk_rem⟩ := Steps.fillItem_reaches_val (.ite _ _) hsteps
      obtain ⟨hσ₁, u₀, rfl, hcond⟩ := steps_to_evalOp rfl hk₀
      rw [hσ₁] at hk_rem
      cases hk_rem with
      | @step k_rem' _ _ _ _ _ _ hs hrest =>
        obtain ⟨rfl, ⟨c, hc, rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := Step.ite_normalVal_inv hs
        · obtain ⟨n₁, r, Ω', rfl, rfl, heval₁⟩ := ih k_rem' (by omega) hneg hrest
          exact ⟨n₁ + 1, r, Ω', rfl, rfl, .ifTrue hcond hc (heval₁.mono_done (by omega))⟩
        · obtain ⟨n₁, r, Ω', rfl, rfl, heval₁⟩ := ih k_rem' (by omega) hneg hrest
          exact ⟨n₁ + 1, r, Ω', rfl, rfl, .ifFalse hcond (heval₁.mono_done (by omega))⟩
    | loop body =>
      change Steps k ((EctxItem.loop (toRuntimeStmt Ω.getEnv? body)).fillItem
        (toRuntimeStmt Ω.getEnv? body)) _ _ _ at hsteps
      obtain ⟨k₀, k_rem, v₀, σ₁, hk_eq, hk₀, hk_rem⟩ := Steps.fillItem_reaches_val (.loop _) hsteps
      cases hk_rem with
      | @step k_rem' _ _ _ _ _ _ hs hrest =>
        obtain ⟨n₀, r₀, Ω₁, rfl, rfl, heval₀⟩ := ih k₀ (by omega) hneg hk₀
        obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ :=
          Step.loop_outcome_inv hs
        · obtain ⟨_, hval, hσ'⟩ := Steps.val_inv hrest
          injection hval with hv
          exact ⟨n₀ + 1, .unit, Ω₁, hv, hσ', .loopBreakInner (heval₀.mono_done (by omega))⟩
        · obtain ⟨_, hval, hσ'⟩ := Steps.val_inv hrest
          injection hval with hv
          exact ⟨n₀ + 1, .brk i, Ω₁, hv, hσ', .loopBreakOuter (heval₀.mono_done (by omega))⟩
        · have henv₁ := StepEvalStmt.env_eq_of_ne_panic heval₀ hneg rfl (by decide)
          change Steps k_rem' (toRuntimeStmt Ω.getEnv? (.loop body)) _ _ _ at hrest
          rw [← State.getEnv?_eq_of_env_eq henv₁] at hrest
          obtain ⟨n₁, r, Ω₂, rfl, rfl, heval₁⟩ := ih k_rem' (by omega) (hneg.of_env_eq henv₁) hrest
          exact ⟨n₀ + n₁ + 1, r, Ω₂, rfl, rfl,
            .loopContinueInner (heval₀.mono_done (by omega)) (heval₁.mono_done (by omega))⟩
        · obtain ⟨_, hval, hσ'⟩ := Steps.val_inv hrest
          injection hval with hv
          exact ⟨n₀ + 1, .cont i, Ω₁, hv, hσ', .loopContinueOuter (heval₀.mono_done (by omega))⟩
        · obtain ⟨_, hval, hσ'⟩ := Steps.val_inv hrest
          injection hval with hv
          exact ⟨n₀ + 1, .panic, Ω₁, hv, hσ', .loopPanic (heval₀.mono_done (by omega))⟩
        · obtain ⟨_, hval, hσ'⟩ := Steps.val_inv hrest
          injection hval with hv
          exact ⟨n₀ + 1, .ret, Ω₁, hv, hσ', .loopReturn (heval₀.mono_done (by omega))⟩
    | call dest fnName args =>
      change Steps k ((EctxItem.storeR (toRuntimePlace Ω.getEnv? dest)).fillItem
        (.call fnName (args.map (toRuntimeOperand Ω.getEnv?)))) _ _ _ at hsteps
      obtain ⟨k_call, k_store, v_call, σ_call, hk_eq, hk_call, hk_store⟩ :=
        Steps.fillItem_reaches_val (.storeR _) hsteps
      obtain ⟨argVals, k_args, k_rem, hk_call_eq, hforall, hk_rem⟩ :=
        steps_call_reaches_valExprs [] rfl hk_call
      simp only [List.nil_append] at hk_rem
      cases hk_rem with
      | @step k_wrap _ _ _ _ _ _ hs_call hk_wrap =>
        obtain ⟨fd, calleeEnv, heap₂, localBlocks, retBlock, hfd, hinitFrame, rfl, hσ₂⟩ :=
          Step.call_valExprs_inv hs_call
        simp only [RtState.findFun?_ofProgState] at hfd
        obtain ⟨Ω₁, Ω₂, hpass, hinit, rfl, hmem₂⟩ :=
          initCallFrame_to_passArgs_initVars hneg hforall hinitFrame
        obtain ⟨argVals', _, _, hforall', hinitFrame', hneg₂, hnodup, hlen, henv₂, hgt₂⟩ :=
          passArgs_initVars_to_initCallFrame hneg hpass hinit
        cases evalArgs_deterministic hforall' hforall
        change initCallFrame Ω.mem fd argVals = _ at hinitFrame
        rw [hinitFrame] at hinitFrame'
        simp only [Option.some.injEq, Prod.mk.injEq] at hinitFrame'
        rcases hinitFrame' with ⟨_, _, rfl, rfl⟩
        have hσ₂_eq : { (RtState.ofProgState prog Ω) with heap := heap₂ } = RtState.ofProgState prog Ω₂ := by
          simp [RtState.ofProgState, hmem₂]
        rw [hσ₂, hσ₂_eq] at hk_wrap
        change Steps k_wrap ((EctxItem.callWrap localBlocks retBlock fd.retSz).fillItem
          (toRuntimeStmt Ω₂.getEnv? fd.body)) _ _ _ at hk_wrap
        obtain ⟨k_body, k_after, v_body, σ₃, hk_wrap_eq, hk_body, hk_after⟩ :=
          Steps.fillItem_reaches_val (.callWrap _ _ _) hk_wrap
        cases hk_after with
        | @step k_after' _ _ _ _ _ _ hs_wrap hk_after' =>
          have hk_store_pos : k_store ≥ 1 := by
            cases hk_store with
            | step _ _ => omega
          obtain ⟨n_body, r_body, Ω₃, rfl, rfl, hbody⟩ := ih k_body (by omega) hneg₂ hk_body
          rcases Step.callWrap_outcome_inv hs_wrap with ⟨v_ret, heap_pop, rfl, hpopFrame, rfl, hσ_pop⟩ | ⟨rfl, rfl, rfl⟩
          · obtain ⟨_, hval_call, hσ_call⟩ := Steps.val_inv hk_after'
            injection hval_call with hv_call; subst hv_call; subst hσ_call
            let Ω_pop : PL.State := { env := Ω.env, mem := heap_pop }
            have hσ_pop_eq : { (RtState.ofProgState prog Ω₃) with heap := heap_pop } =
                RtState.ofProgState prog Ω_pop := rfl
            rw [hσ_pop, hσ_pop_eq] at hk_store
            change Steps k_store ((EctxItem.storeL v_ret).fillItem
              (toRuntimePlace Ω_pop.getEnv? dest)) _ _ _ at hk_store
            obtain ⟨k_dest, k_write, v_dest, σ_dest, _, hk_dest, hk_write⟩ :=
              Steps.fillItem_reaches_val (.storeL v_ret) hk_store
            obtain ⟨hσ_dest, u_dest, rfl, hres_fn⟩ := steps_toRuntimePlace_inv (Ω := Ω_pop) rfl hk_dest
            rw [hσ_dest] at hk_write
            cases hk_write with
            | step hs_write hk_end =>
              obtain ⟨addr, rfl, hw_rt, rfl⟩ := Step.store_normalVal_inv hs_write
              obtain ⟨_, hval_end, hσ_end⟩ := Steps.val_inv hk_end
              injection hval_end with hv_end; subst hv_end; subst hσ_end
              obtain ⟨Ω_w, hw_state, rfl⟩ := RtState.of_writeSlice_ofProgState hw_rt
              have hw_mem : Mem.writeSlice heap_pop addr v_ret = some Ω_w.mem := by
                have h := Mem.writeSlice_eq_state_writeSlice Ω_pop addr v_ret
                change Mem.writeSlice heap_pop addr v_ret = _ at h
                rw [h, hw_state]; rfl
              have henv₃ := StepEvalStmt.env_eq_of_ne_panic hbody hneg₂ rfl (by decide)
              obtain ⟨Ω₄, Ω₅, hdrop, hpop, henv₅, hmem₅⟩ :=
                popCallFrame_to_dropVars_popReturn hneg hneg₂ hnodup hlen henv₂ hgt₂ henv₃ hpopFrame (hres_fn addr rfl) hw_mem
              have hσ'_eq : RtState.ofProgState prog Ω_w = RtState.ofProgState prog Ω₅ := by
                simp [RtState.ofProgState, hmem₅]
              exact ⟨n_body + 1, .unit, Ω₅, rfl, hσ'_eq,
                .callRet hfd hpass hinit (hbody.mono_done (by omega)) hdrop hpop⟩
          · obtain ⟨_, hval_call, hσ_call⟩ := Steps.val_inv hk_after'
            injection hval_call with hv_call; subst hv_call; subst hσ_call
            cases hk_store with
            | step hs_store hk_end =>
              have hs_bub : Step (.store (toRuntimePlace Ω.getEnv? dest) (.val (.eff .panic)))
                  (RtState.ofProgState prog Ω₃) (.val (.eff .panic)) (RtState.ofProgState prog Ω₃) :=
                Step.of_headStep (.bubbleEff (Ki := .storeR _) rfl rfl)
              obtain ⟨rfl, rfl⟩ := hs_store.deterministic hs_bub
              obtain ⟨_, hval_end, hσ_end⟩ := Steps.val_inv hk_end
              injection hval_end with hv_end
              exact ⟨n_body + 1, .panic, Ω₃, hv_end, hσ_end,
                .callPanic hfd hpass hinit (hbody.mono_done (by omega))⟩

/-- Helper for call divergence: if `.call fnName (before.map (.val ∘ .val) ++ after.map (toRuntimeOperand Ω.getEnv?))`
    diverges in `RtState.ofProgState prog Ω`, then all remaining arguments in `after` evaluate to
    normal values `argVals` and `.call fnName ((before ++ argVals).map (.val ∘ .val))` diverges. -/
theorem smallStepDiverges_call_args_inv {prog : Prog} {Ω : PL.State}
    {fnName : FunName} (before : List PLVal) {after : List Operand}
    (hdiv : SmallStepDiverges (.call fnName
      (before.map (fun v => Expr.val (.val v)) ++ after.map (toRuntimeOperand Ω.getEnv?)))
      (RtState.ofProgState prog Ω)) :
    ∃ argVals : List PLVal,
      List.Forall₂ (fun op v => EvalOp Ω op v Ω) after argVals ∧
      SmallStepDiverges (.call fnName
        ((before ++ argVals).map (fun v => Expr.val (.val v))))
        (RtState.ofProgState prog Ω) := by
  induction after generalizing before with
  | nil =>
    simp only [List.map_nil, List.append_nil] at hdiv ⊢
    exact ⟨[], .nil, by simpa using hdiv⟩
  | cons op rest ih =>
    simp only [List.map_cons] at hdiv
    change SmallStepDiverges
      ((EctxItem.callArg fnName before (rest.map (toRuntimeOperand Ω.getEnv?))).fillItem
        (toRuntimeOperand Ω.getEnv? op))
      (RtState.ofProgState prog Ω) at hdiv
    rcases SmallStepDiverges.fillItem_inv (.callArg fnName before _) hdiv with hdiv_op | ⟨k₀, v₀, σ₁, hk₀, hdiv_rest⟩
    · exact False.elim (not_smallStepDiverges_toRuntimeOperand Ω.getEnv? op _ hdiv_op)
    · obtain ⟨hσ₁, u₀, rfl, heval₀⟩ := steps_to_evalOp rfl hk₀
      rw [hσ₁] at hdiv_rest
      have h_eq : (EctxItem.callArg fnName before (rest.map (toRuntimeOperand Ω.getEnv?))).fillItem (.val (.val u₀)) =
          .call fnName ((before ++ [u₀]).map (fun v => Expr.val (.val v)) ++ rest.map (toRuntimeOperand Ω.getEnv?)) := by
        simp [EctxItem.fillItem, EctxItem.valExprs, List.map_append, List.append_assoc]
      rw [h_eq] at hdiv_rest
      obtain ⟨restVals, hforall, hdiv_final⟩ := ih (before ++ [u₀]) hdiv_rest
      rw [List.append_assoc, List.singleton_append] at hdiv_final
      exact ⟨u₀ :: restVals, .cons heval₀ hforall, hdiv_final⟩

/-- Backward diverging simulation:
    if `toRuntimeStmt Ω.getEnv? s` diverges in the small-step semantics from
    `RtState.ofProgState prog Ω` (with `State.NoNegFrames Ω`), then `StepEvalStmt prog n Ω s .div`
    holds for every fuel `n`. -/
theorem smallStepDiverges_to_stepEvalStmt_div {prog : Prog} (n : Nat) {Ω : PL.State} {s : Stmt}
    (hneg : State.NoNegFrames Ω)
    (hdiv : SmallStepDiverges (toRuntimeStmt Ω.getEnv? s) (RtState.ofProgState prog Ω)) :
    StepEvalStmt prog n Ω s .div := by
  induction n generalizing Ω s with
  | zero => exact .zero Ω s
  | succ n ih_n =>
    induction s generalizing Ω with
    | skip | ret | panic | brk _ | cont _ =>
      exact False.elim (SmallStepDiverges.not_of_val hdiv)
    | output p =>
      change SmallStepDiverges (EctxItem.output.fillItem (toRuntimePlace Ω.getEnv? p)) _ at hdiv
      rcases SmallStepDiverges.fillItem_inv .output hdiv with hdiv_p | ⟨k₀, v₀, σ₁, _, hdiv_out⟩
      · exact False.elim (not_smallStepDiverges_toRuntimePlace Ω.getEnv? p _ hdiv_p)
      · exact False.elim (SmallStepDiverges.not_single_hole_val (Ki := .output) trivial hdiv_out)
    | assign p rv =>
      change SmallStepDiverges ((EctxItem.storeR (toRuntimePlace Ω.getEnv? p)).fillItem
        (toRuntimeRval Ω.getEnv? rv)) _ at hdiv
      rcases SmallStepDiverges.fillItem_inv (.storeR _) hdiv with hdiv_rv | ⟨k₁, v₁, σ₁, hk₁, hdiv_store⟩
      · exact False.elim (not_smallStepDiverges_toRuntimeRval Ω.getEnv? rv _ hdiv_rv)
      · obtain ⟨hσ₁, u, rfl, _⟩ := steps_to_evalRval rfl hk₁
        rw [hσ₁] at hdiv_store
        change SmallStepDiverges ((EctxItem.storeL u).fillItem (toRuntimePlace Ω.getEnv? p)) _ at hdiv_store
        rcases SmallStepDiverges.fillItem_inv (.storeL u) hdiv_store with hdiv_p | ⟨k₂, v₂, σ₂, _, hdiv_w⟩
        · exact False.elim (not_smallStepDiverges_toRuntimePlace Ω.getEnv? p _ hdiv_p)
        · exact False.elim (SmallStepDiverges.not_single_hole_val (Ki := .storeL u) trivial hdiv_w)
    | seq s₀ s₁ ih_s₀ ih_s₁ =>
      change SmallStepDiverges ((EctxItem.seq (toRuntimeStmt Ω.getEnv? s₁)).fillItem
        (toRuntimeStmt Ω.getEnv? s₀)) _ at hdiv
      rcases SmallStepDiverges.fillItem_inv (.seq _) hdiv with hdiv_s₀ | ⟨k₀, v₀, σ₁, hk₀, hdiv_seq⟩
      · exact .seqDiv (ih_s₀ hneg hdiv_s₀)
      · obtain ⟨n₀, r₀, Ω₁, rfl, rfl, heval₀⟩ := steps_to_stepEvalStmt_done hneg hk₀
        by_cases hr₀ : r₀ = .unit
        · subst hr₀
          have hs_seq : Step (.seq (.val .unit) (toRuntimeStmt Ω.getEnv? s₁))
              (RtState.ofProgState prog Ω₁) (toRuntimeStmt Ω.getEnv? s₁) (RtState.ofProgState prog Ω₁) :=
            Step.of_headStep .seqS
          have hdiv_s₁ := SmallStepDiverges.of_step hdiv_seq hs_seq
          have henv₁ := StepEvalStmt.env_eq_of_ne_panic heval₀ hneg rfl (by decide)
          rw [← State.getEnv?_eq_of_env_eq henv₁] at hdiv_s₁
          rcases StepEvalStmt.done_or_div_of_done heval₀ (n + 1) rfl with heval₀_n1 | hdiv₀_n1
          · exact .seqUnit heval₀_n1 (ih_s₁ (hneg.of_env_eq henv₁) hdiv_s₁)
          · exact .seqDiv hdiv₀_n1
        · obtain ⟨eff, heff⟩ := RtVal.ofOutcome_ne_unit hr₀
          rw [heff] at hdiv_seq
          have hs_bub : Step (.seq (.val (.eff eff)) (toRuntimeStmt Ω.getEnv? s₁))
              (RtState.ofProgState prog Ω₁) (.val (.eff eff)) (RtState.ofProgState prog Ω₁) :=
            Step.of_headStep (.bubbleEff (Ki := .seq _) rfl rfl)
          exact False.elim (SmallStepDiverges.not_of_val (SmallStepDiverges.of_step hdiv_seq hs_bub))
    | ite cond s₀ s₁ ih_s₀ ih_s₁ =>
      change SmallStepDiverges
        ((EctxItem.ite (toRuntimeStmt Ω.getEnv? s₀) (toRuntimeStmt Ω.getEnv? s₁)).fillItem
          (toRuntimeOperand Ω.getEnv? cond)) _ at hdiv
      rcases SmallStepDiverges.fillItem_inv (.ite _ _) hdiv with hdiv_cond | ⟨k₀, v₀, σ₁, hk₀, hdiv_ite⟩
      · exact False.elim (not_smallStepDiverges_toRuntimeOperand Ω.getEnv? cond _ hdiv_cond)
      · obtain ⟨hσ₁, u₀, rfl, hcond⟩ := steps_to_evalOp rfl hk₀
        rw [hσ₁] at hdiv_ite
        obtain ⟨e₁, σ₂, hs, hdiv_branch⟩ := SmallStepDiverges.exists_step hdiv_ite
        obtain ⟨rfl, ⟨c, hc, rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := Step.ite_normalVal_inv hs
        · exact .ifTrue hcond hc (ih_s₀ hneg hdiv_branch)
        · exact .ifFalse hcond (ih_s₁ hneg hdiv_branch)
    | loop body ih_body =>
      change SmallStepDiverges
        ((EctxItem.loop (toRuntimeStmt Ω.getEnv? body)).fillItem
          (toRuntimeStmt Ω.getEnv? body)) _ at hdiv
      rcases SmallStepDiverges.fillItem_inv (.loop _) hdiv with hdiv_body | ⟨k₀, v₀, σ₁, hk₀, hdiv_loop⟩
      · exact .loopDiv (ih_body hneg hdiv_body)
      · obtain ⟨n₀, r₀, Ω₁, rfl, rfl, heval₀⟩ := steps_to_stepEvalStmt_done hneg hk₀
        obtain ⟨e₁, σ₂, hs, hdiv_next⟩ := SmallStepDiverges.exists_step hdiv_loop
        obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ :=
          Step.loop_outcome_inv hs
        · exact False.elim (SmallStepDiverges.not_of_val hdiv_next)
        · exact False.elim (SmallStepDiverges.not_of_val hdiv_next)
        · have henv₁ := StepEvalStmt.env_eq_of_ne_panic heval₀ hneg rfl (by decide)
          change SmallStepDiverges (toRuntimeStmt Ω.getEnv? (.loop body)) _ at hdiv_next
          rw [← State.getEnv?_eq_of_env_eq henv₁] at hdiv_next
          rcases StepEvalStmt.done_or_div_of_done heval₀ (n + 1) rfl with heval₀_n1 | hdiv₀_n1
          · exact .loopContinueInner heval₀_n1 (ih_n (hneg.of_env_eq henv₁) hdiv_next)
          · exact .loopDiv hdiv₀_n1
        · exact False.elim (SmallStepDiverges.not_of_val hdiv_next)
        · exact False.elim (SmallStepDiverges.not_of_val hdiv_next)
        · exact False.elim (SmallStepDiverges.not_of_val hdiv_next)
    | call dest fnName args =>
      change SmallStepDiverges
        ((EctxItem.storeR (toRuntimePlace Ω.getEnv? dest)).fillItem
          (.call fnName (args.map (toRuntimeOperand Ω.getEnv?)))) _ at hdiv
      rcases SmallStepDiverges.fillItem_inv (.storeR _) hdiv with hdiv_call | ⟨k_call, v_call, σ_call, hk_call, hdiv_store⟩
      · change SmallStepDiverges
          (.call fnName (([] : List PLVal).map (fun v => Expr.val (.val v)) ++ args.map (toRuntimeOperand Ω.getEnv?)))
          (RtState.ofProgState prog Ω) at hdiv_call
        obtain ⟨argVals, hforall, hdiv_valCall⟩ := smallStepDiverges_call_args_inv [] hdiv_call
        simp only [List.nil_append] at hdiv_valCall
        obtain ⟨e₁, σ₂, hs_call, hdiv_wrap⟩ := SmallStepDiverges.exists_step hdiv_valCall
        obtain ⟨fd, calleeEnv, heap₂, localBlocks, retBlock, hfd, hinitFrame, rfl, hσ₂⟩ :=
          Step.call_valExprs_inv hs_call
        simp only [RtState.findFun?_ofProgState] at hfd
        obtain ⟨Ω₁, Ω₂, hpass, hinit, rfl, hmem₂⟩ :=
          initCallFrame_to_passArgs_initVars hneg hforall hinitFrame
        obtain ⟨_, _, _, _, _, hneg₂, _, _, _, _⟩ :=
          passArgs_initVars_to_initCallFrame hneg hpass hinit
        have hσ₂_eq : { (RtState.ofProgState prog Ω) with heap := heap₂ } = RtState.ofProgState prog Ω₂ := by
          simp [RtState.ofProgState, hmem₂]
        rw [hσ₂, hσ₂_eq] at hdiv_wrap
        change SmallStepDiverges
          ((EctxItem.callWrap localBlocks retBlock fd.retSz).fillItem (toRuntimeStmt Ω₂.getEnv? fd.body))
          (RtState.ofProgState prog Ω₂) at hdiv_wrap
        rcases SmallStepDiverges.fillItem_inv (.callWrap _ _ _) hdiv_wrap with hdiv_body | ⟨k_body, v_body, σ₃, _, hdiv_after⟩
        · exact .callDiv hfd hpass hinit (ih_n hneg₂ hdiv_body)
        · exact False.elim (SmallStepDiverges.not_single_hole_val (Ki := .callWrap _ _ _) trivial hdiv_after)
      · obtain ⟨argVals, k_args, k_rem, _, hforall, hk_rem⟩ :=
          steps_call_reaches_valExprs [] rfl hk_call
        simp only [List.nil_append] at hk_rem
        cases hk_rem with
        | step hs_call hk_wrap =>
          obtain ⟨fd, calleeEnv, heap₂, localBlocks, retBlock, _, hinitFrame, rfl, hσ₂⟩ :=
            Step.call_valExprs_inv hs_call
          obtain ⟨Ω₁, Ω₂, hpass, hinit, rfl, hmem₂⟩ :=
            initCallFrame_to_passArgs_initVars hneg hforall hinitFrame
          obtain ⟨_, _, _, _, _, hneg₂, _, _, _, _⟩ :=
            passArgs_initVars_to_initCallFrame hneg hpass hinit
          have hσ₂_eq : { (RtState.ofProgState prog Ω) with heap := heap₂ } = RtState.ofProgState prog Ω₂ := by
            simp [RtState.ofProgState, hmem₂]
          rw [hσ₂, hσ₂_eq] at hk_wrap
          change Steps _ ((EctxItem.callWrap localBlocks retBlock fd.retSz).fillItem
            (toRuntimeStmt Ω₂.getEnv? fd.body)) _ _ _ at hk_wrap
          obtain ⟨k_body, k_after, v_body, σ₃, _, hk_body, hk_after⟩ :=
            Steps.fillItem_reaches_val (.callWrap _ _ _) hk_wrap
          obtain ⟨_, r_body, Ω₃, rfl, rfl, _⟩ := steps_to_stepEvalStmt_done hneg₂ hk_body
          cases hk_after with
          | step hs_wrap hk_after' =>
            rcases Step.callWrap_outcome_inv hs_wrap with ⟨v_ret, heap_pop, rfl, _, rfl, hσ_pop⟩ | ⟨rfl, rfl, rfl⟩
            · obtain ⟨_, hval_call, hσ_call⟩ := Steps.val_inv hk_after'
              injection hval_call with hv_call; subst hv_call; subst hσ_call
              let Ω_pop : PL.State := { env := Ω.env, mem := heap_pop }
              have hσ_pop_eq : { (RtState.ofProgState prog Ω₃) with heap := heap_pop } =
                  RtState.ofProgState prog Ω_pop := rfl
              rw [hσ_pop, hσ_pop_eq] at hdiv_store
              change SmallStepDiverges
                ((EctxItem.storeL v_ret).fillItem (toRuntimePlace Ω_pop.getEnv? dest))
                (RtState.ofProgState prog Ω_pop) at hdiv_store
              rcases SmallStepDiverges.fillItem_inv (.storeL v_ret) hdiv_store with hdiv_dest | ⟨_, _, _, _, hdiv_w⟩
              · exact False.elim (not_smallStepDiverges_toRuntimePlace Ω_pop.getEnv? dest _ hdiv_dest)
              · exact False.elim (SmallStepDiverges.not_single_hole_val (Ki := .storeL v_ret) trivial hdiv_w)
            · obtain ⟨_, hval_call, hσ_call⟩ := Steps.val_inv hk_after'
              injection hval_call with hv_call; subst hv_call; subst hσ_call
              have hs_bub : Step (.store (toRuntimePlace Ω.getEnv? dest) (.val (.eff .panic)))
                  (RtState.ofProgState prog Ω₃) (.val (.eff .panic)) (RtState.ofProgState prog Ω₃) :=
                Step.of_headStep (.bubbleEff (Ki := .storeR _) rfl rfl)
              exact False.elim (SmallStepDiverges.not_of_val (SmallStepDiverges.of_step hdiv_store hs_bub))

/-- Backward divergence simulation: small-step divergence implies `PL` big-step divergence. -/
theorem smallStepDiverges_to_diverges {prog : Prog} {Ω : PL.State} {s : Stmt}
    (hneg : State.NoNegFrames Ω)
    (hdiv : SmallStepDiverges (toRuntimeStmt Ω.getEnv? s) (RtState.ofProgState prog Ω)) :
    Diverges prog Ω s :=
  fun n => smallStepDiverges_to_stepEvalStmt_div n hneg hdiv

/-! ## Top-Level Equivalence Theorems -/

/-- **Equivalence for terminating executions**:
    From any well-formed state `Ω` (`State.NoNegFrames Ω`), `s` terminates in `PL` with
    outcome `r` and resulting runtime state `σ'` for some fuel `n` and `PL` state `Ω'`
    if and only if `toRuntimeStmt Ω.getEnv? s` reduces in some number of small steps `k`
    to `.val (RtVal.ofOutcome r)` and `σ'`. -/
theorem stepEvalStmt_done_iff_steps {prog : Prog} {Ω : PL.State} {s : Stmt}
    {r : Outcome} {σ' : RtState}
    (hneg : State.NoNegFrames Ω) :
    (∃ n Ω', σ' = RtState.ofProgState prog Ω' ∧ StepEvalStmt prog n Ω s (.done r Ω')) ↔
      ∃ k, Steps k (toRuntimeStmt Ω.getEnv? s) (RtState.ofProgState prog Ω)
        (.val (RtVal.ofOutcome r)) σ' := by
  constructor
  · rintro ⟨n, Ω', rfl, heval⟩
    exact stepEvalStmt_done_to_steps heval hneg rfl
  · rintro ⟨k, hsteps⟩
    obtain ⟨n, r', Ω', hr, hσ', heval⟩ := steps_to_stepEvalStmt_done hneg hsteps
    have hr_eq := RtVal.ofOutcome_inj hr.symm
    subst hr_eq
    exact ⟨n, Ω', hσ', heval⟩

/-- **Equivalence for non-panicking terminating executions**:
    When `r ≠ .panic` and `Ω'.env = Ω.env`, `StepEvalStmt prog n Ω s (.done r Ω')` holds for
    some fuel `n` if and only if `toRuntimeStmt Ω.getEnv? s` reduces in `k` small steps to
    `.val (RtVal.ofOutcome r)` and `RtState.ofProgState prog Ω'`. -/
theorem stepEvalStmt_done_iff_steps_of_ne_panic {prog : Prog} {Ω Ω' : PL.State} {s : Stmt}
    {r : Outcome}
    (hneg : State.NoNegFrames Ω) (hr : r ≠ .panic) (henv : Ω'.env = Ω.env) :
    (∃ n, StepEvalStmt prog n Ω s (.done r Ω')) ↔
      ∃ k, Steps k (toRuntimeStmt Ω.getEnv? s) (RtState.ofProgState prog Ω)
        (.val (RtVal.ofOutcome r)) (RtState.ofProgState prog Ω') := by
  constructor
  · rintro ⟨n, heval⟩
    exact stepEvalStmt_done_to_steps heval hneg rfl
  · rintro ⟨k, hsteps⟩
    obtain ⟨n, r', Ω'', hr', hσ', heval⟩ := steps_to_stepEvalStmt_done hneg hsteps
    have hr_eq := RtVal.ofOutcome_inj hr'.symm
    subst hr_eq
    have henv'' := StepEvalStmt.env_eq_of_ne_panic heval hneg rfl hr
    have hmem'' : Ω'.mem = Ω''.mem := by
      injection hσ' with _ hheap
    have hΩ_eq : Ω'' = Ω' := by
      cases Ω'; cases Ω''; simp only [PL.State.mk.injEq] at henv henv'' hmem'' ⊢
      exact ⟨henv''.trans henv.symm, hmem''.symm⟩
    subst hΩ_eq
    exact ⟨n, heval⟩

/-- **Equivalence for diverging executions**:
    From any well-formed state `Ω` (`State.NoNegFrames Ω`), `s` diverges in the fuel-indexed
    `PL` semantics (`Diverges prog Ω s`, i.e., `∀ n, StepEvalStmt prog n Ω s .div`)
    if and only if `toRuntimeStmt Ω.getEnv? s` diverges in the small-step semantics
    (`SmallStepDiverges (toRuntimeStmt Ω.getEnv? s) (RtState.ofProgState prog Ω)`). -/
theorem diverges_iff_smallStepDiverges {prog : Prog} {Ω : PL.State} {s : Stmt}
    (hneg : State.NoNegFrames Ω) :
    Diverges prog Ω s ↔
      SmallStepDiverges (toRuntimeStmt Ω.getEnv? s) (RtState.ofProgState prog Ω) :=
  ⟨diverges_to_smallStepDiverges hneg, smallStepDiverges_to_diverges hneg⟩

end LeanDev.PL.Iris
