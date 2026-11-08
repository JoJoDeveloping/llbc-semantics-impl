import LeanDev.Translation.State

namespace LeanDev.LLBCSharp

/-- Map from frame 0 scoped variables to themselves at top level. -/
def φ_top : LeanDev.LLBC.ScopedVar → Option Var
  | ⟨0, x⟩ => some x
  | ⟨_, _⟩ => none

theorem φ_top_of_frame_ne_zero (sv : LeanDev.LLBC.ScopedVar) (h : sv.frame ≠ 0) : φ_top sv = none := by
  cases sv with
  | mk f x =>
    cases f with
    | ofNat n =>
      cases n with
      | zero => contradiction
      | succ n => rfl
    | negSucc n => rfl

theorem φ_top_eq_some {sv : LeanDev.LLBC.ScopedVar} {y : Var} (h : φ_top sv = some y) :
    sv = ⟨0, y⟩ := by
  cases sv with
  | mk f x =>
    cases f with
    | ofNat n =>
      cases n with
      | zero =>
        simp only [φ_top] at h
        cases h; rfl
      | succ n => simp only [φ_top] at h; cases h
    | negSucc n => simp only [φ_top] at h; cases h

/-- Stack relation between a call-stack `LLBC` state `Ω` and a shifted-flat `LLBC#` state `S`.
    - `k` is the variable shift of the active frame (frame 0).
    - `φ : LeanDev.LLBC.ScopedVar → Option Var` maps scoped variables in `Ω` to their variable names in `S`. -/
structure StackRel (k : Nat) (φ : LeanDev.LLBC.ScopedVar → Option Var) (Ω : LeanDev.LLBC.State) (S : LeanDev.LLBCSharp.State) : Prop where
  abs_empty : S.abs = []
  is_llbc : Ω.isLLBC
  active_frame : ∀ x, Ω (.scoped ⟨0, x⟩) ≠ none → φ ⟨0, x⟩ = some (shiftVar k x)
  active_map : ∀ x y, φ ⟨0, x⟩ = some y → y = shiftVar k x
  caller_fresh : ∀ sv x, sv.frame > 0 → φ sv ≠ some (shiftVar k x)
  callee_none : ∀ sv, sv.frame < 0 → φ sv = none → Ω (.scoped sv) = none
  stage_none : ∀ sv, sv.frame < -1 → φ sv = none
  caller_none : ∀ sv, sv.frame ≥ 0 → φ sv = none → Ω (.scoped sv) = none
  injective : ∀ sv₁ sv₂ y, φ sv₁ = some y → φ sv₂ = some y → sv₁ = sv₂
  unnamed_rel : ∀ u, Option.Rel ValEraseRel (Ω (.unnamed u)) (S (.unnamed u))
  var_rel : ∀ sv y, φ sv = some y → Option.Rel ValEraseRel (Ω (.scoped sv)) (S (.var y))
  var_none : ∀ y, (∀ sv, φ sv ≠ some y) → S (.var y) = none

theorem StackRel.top (Ω : LeanDev.LLBC.State) (hΩ : Ω.isLLBC) (hsingle : Ω.isSingleFrame) :
    StackRel 0 φ_top Ω (toSymbolicState Ω) := by
  refine ⟨rfl, hΩ, fun x _ => by simp [φ_top, shiftVar_zero],
          fun x y h => by have := φ_top_eq_some h; cases this; simp [shiftVar_zero],
          fun sv x hgt h => by have := φ_top_of_frame_ne_zero sv (by omega); rw [this] at h; contradiction,
          fun sv hlt hnone => ?_, fun sv hlt => ?_, fun sv hge hnone => ?_,
          fun sv₁ sv₂ y h₁ h₂ => ?_, fun u => ?_, fun sv y h => ?_, fun y hy => ?_⟩
  · exact hsingle sv.frame sv.name (by omega)
  · exact φ_top_of_frame_ne_zero sv (by omega)
  · rcases sv with ⟨f, x⟩
    cases f with
    | ofNat n =>
      cases n with
      | zero => change φ_top ⟨0, x⟩ = none at hnone; cases hnone
      | succ n => exact hsingle (Int.ofNat (n + 1)) x (by intro h; cases h)
    | negSucc n => exfalso; have hge' : (⟨Int.negSucc n, x⟩ : LeanDev.LLBC.ScopedVar).frame ≥ 0 := hge; change (Int.negSucc n : Int) ≥ 0 at hge'; contradiction
  · rw [φ_top_eq_some h₁, φ_top_eq_some h₂]
  · simp only [toSymbolicState_apply, ofSymbolicIdent]
    cases hget : Ω (.unnamed u) with
    | none => exact .none
    | some v => exact .some (ValEraseRel.toSymbolicVal (hΩ _ _ hget))
  · have := φ_top_eq_some h; subst this
    simp only [toSymbolicState_apply, ofSymbolicIdent, LeanDev.LLBC.Ident.var]
    cases hget : Ω (.scoped ⟨0, y⟩) with
    | none => exact .none
    | some v => exact .some (ValEraseRel.toSymbolicVal (hΩ _ _ hget))
  · exfalso
    exact hy ⟨0, y⟩ rfl

theorem StackRel.isSingleFrame {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel 0 φ_top Ω S) :
    Ω.isSingleFrame := by
  intro f x hf
  cases f with
  | ofNat n =>
    cases n with
    | zero => contradiction
    | succ n =>
      have hnone : φ_top ⟨Int.ofNat (n + 1), x⟩ = none := rfl
      exact hrel.caller_none ⟨Int.ofNat (n + 1), x⟩ (by change (n + 1 : Int) ≥ 0; omega) hnone
  | negSucc n =>
    have hlt : (Int.negSucc n : Int) < 0 := by simp
    have hnone : φ_top ⟨Int.negSucc n, x⟩ = none := rfl
    exact hrel.callee_none ⟨Int.negSucc n, x⟩ hlt hnone

theorem optRel_inv_some {α β} {R : α → β → Prop} {oa : Option α} {b : β}
    (h : Option.Rel R oa (some b)) : ∃ a, oa = some a ∧ R a b := by
  cases oa with
  | none => cases h
  | some a => cases h with | some hr => exact ⟨a, rfl, hr⟩

theorem optRel_inv_some_left {α β} {R : α → β → Prop} {a : α} {ob : Option β}
    (h : Option.Rel R (some a) ob) : ∃ b, ob = some b ∧ R a b := by
  cases ob with
  | none => cases h
  | some b => cases h with | some hr => exact ⟨b, rfl, hr⟩

theorem optRel_inv_none_left {α β} {R : α → β → Prop} {ob : Option β}
    (h : Option.Rel R none ob) : ob = none := by
  cases ob with
  | none => rfl
  | some _ => cases h

theorem optRel_inv_none_right {α β} {R : α → β → Prop} {oa : Option α}
    (h : Option.Rel R oa none) : oa = none := by
  cases oa with
  | none => rfl
  | some _ => cases h

theorem StackRel.isConcrete {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var}
    {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k φ Ω S) :
    S.isConcrete := by
  refine ⟨hrel.abs_empty, fun id v h => ?_⟩
  cases id with
  | var y =>
    by_cases hex : ∃ sv, φ sv = some y
    · obtain ⟨sv, hphi⟩ := hex
      have hr := hrel.var_rel sv y hphi
      rw [h] at hr
      obtain ⟨_, _, hv⟩ := optRel_inv_some hr
      exact hv.isConcrete
    · rw [hrel.var_none y (fun sv hs => hex ⟨sv, hs⟩)] at h
      cases h
  | unnamed u =>
    have hr := hrel.unnamed_rel u
    rw [h] at hr
    obtain ⟨_, _, hv⟩ := optRel_inv_some hr
    exact hv.isConcrete

/-- Push-frame variable map: callee variables (frame 0) map to `shiftVar k' x`,
    caller variables (frame n + 1) map to `φ ⟨n, x⟩`. -/
def pushFrameMap (k' : Nat) (φ : LeanDev.LLBC.ScopedVar → Option Var) : LeanDev.LLBC.ScopedVar → Option Var
  | ⟨Int.ofNat 0, x⟩ => some (shiftVar k' x)
  | ⟨Int.ofNat (n + 1), x⟩ => φ ⟨Int.ofNat n, x⟩
  | ⟨Int.negSucc _, _⟩ => none

theorem pushFrameMap_callee_none (k' : Nat) (φ : LeanDev.LLBC.ScopedVar → Option Var) :
    ∀ sv, sv.frame < 0 → pushFrameMap k' φ sv = none := by
  rintro ⟨f, z⟩ hf
  cases f with
  | ofNat n => contradiction
  | negSucc n => rfl

/-- Bundled stack relation between a call-stack `LLBC` state `Ω` and a bundled `LLBC#` `EnvState` `S`. -/
abbrev StackRelEnv (k : Nat) (φ : LeanDev.LLBC.ScopedVar → Option Var)
    (Ω : LeanDev.LLBC.State) (S : EnvState) : Prop :=
  StackRel k φ Ω S.Ω

theorem StackRelEnv.top (Ω : LeanDev.LLBC.State) (hΩ : Ω.isLLBC) (hsingle : Ω.isSingleFrame)
    (ρ : HLLCEnv := []) :
    StackRelEnv 0 φ_top Ω (toSymbolicEnvState Ω ρ) :=
  StackRel.top Ω hΩ hsingle

/-- Simulation result between bundled symbolic step evaluation (`StepResultEnv`) and LLBC step evaluation. -/
inductive SimResult (k : Nat) (φ : LeanDev.LLBC.ScopedVar → Option Var) : StepResultEnv → LeanDev.LLBC.StepResult → Prop where
  | div : SimResult k φ .div .div
  | panic {S' : EnvState} {Ω' : LeanDev.LLBC.State} (hΩ' : Ω'.isLLBC) :
      SimResult k φ (.done .panic S') (.done .panic Ω')
  | done {r_s : Outcome} {S' : EnvState} {Ω' : LeanDev.LLBC.State}
      (hr : r_s ≠ .panic) (hrel : StackRel k φ Ω' S'.Ω) :
      SimResult k φ (.done r_s S') (.done (ofSymbolicOutcome r_s) Ω')

theorem SimResult.to_llbc {res_s : StepResultEnv} {res : LeanDev.LLBC.StepResult}
    (hsim : SimResult 0 φ_top res_s res) :
    (∀ r Ω', res = .done r Ω' → Ω'.isLLBC) ∧
    (∀ r Ω', r ≠ .panic → res = .done r Ω' → Ω'.isSingleFrame) ∧
    (res_s = .div ↔ res = .div) ∧
    (∀ S', res_s = .done .panic S' → ∃ Ω', res = .done .panic Ω') ∧
    (∀ r_s S', r_s ≠ .panic → res_s = .done r_s S' →
      ∃ Ω', res = .done (ofSymbolicOutcome r_s) Ω' ∧ StackRel 0 φ_top Ω' S'.Ω) := by
  cases hsim with
  | div =>
    refine ⟨by rintro _ _ ⟨⟩, by rintro _ _ _ ⟨⟩, ⟨fun _ => rfl, fun _ => rfl⟩,
      by rintro _ ⟨⟩, by rintro _ _ _ ⟨⟩⟩
  | panic hΩ' =>
    refine ⟨by rintro _ _ ⟨rfl, rfl⟩; exact hΩ',
      by rintro _ _ hr ⟨rfl, _⟩; contradiction,
      ⟨by rintro ⟨⟩, by rintro ⟨⟩⟩,
      by rintro _ _; exact ⟨_, rfl⟩,
      by rintro _ _ hr ⟨⟩; contradiction⟩
  | done hr hrel =>
    refine ⟨by rintro _ _ ⟨rfl, rfl⟩; exact hrel.is_llbc,
      by rintro _ _ _ ⟨rfl, rfl⟩; exact hrel.isSingleFrame,
      ⟨by rintro ⟨⟩, by rintro ⟨⟩⟩,
      by rintro _ ⟨⟩; contradiction,
      by rintro _ _ _ ⟨rfl, rfl⟩; exact ⟨_, rfl, hrel⟩⟩

/-- Hole relation between LLBC holes and LLBCSharp holes under variable mapping `φ`. -/
inductive HoleRel (φ : LeanDev.LLBC.ScopedVar → Option Var) : LeanDev.LLBC.Hole → Hole → Prop where
  | id_scoped {sv y} (h : φ sv = some y) : HoleRel φ (.id (.scoped sv)) (.id (.var y))
  | id_unnamed (u : Nat) : HoleRel φ (.id (.unnamed u)) (.id (.unnamed u))
  | step {h_l h_s δ} (h : HoleRel φ h_l h_s) : HoleRel φ (.step h_l (ofSymbolicValStep δ)) (.step h_s δ)

theorem HoleRel.insideAbs_false {φ : LeanDev.LLBC.ScopedVar → Option Var} {h_l : LeanDev.LLBC.Hole} {h_s : Hole}
    (h : HoleRel φ h_l h_s) : h_s.insideAbs = false := by
  induction h with
  | id_scoped => rfl
  | id_unnamed => rfl
  | step _ ih => exact ih

theorem HoleRel.insideBorrowedValue {φ : LeanDev.LLBC.ScopedVar → Option Var} {h_l : LeanDev.LLBC.Hole} {h_s : Hole}
    (h : HoleRel φ h_l h_s) : h_l.insideBorrowedValue = h_s.insideBorrowedValue := by
  induction h with
  | id_scoped => rfl
  | id_unnamed => rfl
  | @step h_l h_s δ h ih =>
    cases δ <;> simp [LeanDev.LLBC.Hole.insideBorrowedValue, Hole.insideBorrowedValue, ofSymbolicValStep, ih,
      LeanDev.LLBC.ValStep.isBorrowed, ValStep.isBorrowed]

theorem HoleRel.insideSharedValue {φ : LeanDev.LLBC.ScopedVar → Option Var} {h_l : LeanDev.LLBC.Hole} {h_s : Hole}
    (h : HoleRel φ h_l h_s) : h_l.insideSharedValue = h_s.insideSharedValue := by
  induction h with
  | id_scoped => rfl
  | id_unnamed => rfl
  | @step h_l h_s δ h ih =>
    cases δ <;> simp [LeanDev.LLBC.Hole.insideSharedValue, Hole.insideSharedValue, ofSymbolicValStep, ih,
      LeanDev.LLBC.ValStep.isShared, ValStep.isShared]

theorem HoleRel.lookup {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var} {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k φ Ω S) {h_l : LeanDev.LLBC.Hole} {h_s : Hole} (h : HoleRel φ h_l h_s) :
    Option.Rel ValEraseRel (Ω.lookup h_l) (S.lookup h_s) := by
  induction h with
  | id_scoped hphi => exact hrel.var_rel _ _ hphi
  | id_unnamed u => exact hrel.unnamed_rel u
  | @step h_l h_s δ h ih =>
    cases δ <;> simp only [State.lookup, LeanDev.LLBC.State.lookup, ofSymbolicValStep]
    all_goals
      generalize Ω.lookup h_l = ol, S.lookup h_s = os at ih
      cases ih with
      | none => exact .none
      | some hv => cases hv <;> first | exact .none | (apply Option.Rel.some; assumption)

theorem HoleRel.lookup_inv {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var} {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k φ Ω S) {h_l : LeanDev.LLBC.Hole} {h_s : Hole} (h : HoleRel φ h_l h_s)
    {w : Val} (hlook : S.lookup h_s = some w) :
    ∃ v, Ω.lookup h_l = some v ∧ ValEraseRel v w := by
  have hlook_rel := HoleRel.lookup hrel h
  rw [hlook] at hlook_rel
  exact optRel_inv_some hlook_rel

theorem StackRel.set_scoped {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var} {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k φ Ω S) {sv : LeanDev.LLBC.ScopedVar} {y : Var} (hphi : φ sv = some y)
    {w_l : LeanDev.LLBC.Val} {w_s : Val} (hw : ValEraseRel w_l w_s) :
    StackRel k φ (Ω.set (.scoped sv) w_l) (S.set (.var y) w_s) := by
  refine ⟨by simp [hrel.abs_empty],
    set_isLLBC_aux hrel.is_llbc (.scoped sv) hw.isLLBC,
    fun x hx => ?_,
    hrel.active_map,
    hrel.caller_fresh,
    fun sv' hlt hnone => ?_,
    hrel.stage_none,
    fun sv' hge hnone => ?_,
    hrel.injective,
    fun u => ?_,
    fun sv' y' hphi' => ?_,
    fun y' hnone => ?_⟩
  · by_cases heq : sv = ⟨0, x⟩
    · subst heq
      have hy := hrel.active_map x y hphi
      subst hy; exact hphi
    · have hne : (LeanDev.LLBC.Ident.scoped sv : LeanDev.LLBC.Ident) ≠ .scoped ⟨0, x⟩ := by
        intro h; cases h; exact heq rfl
      have hne_b : ((LeanDev.LLBC.Ident.scoped ⟨0, x⟩ == LeanDev.LLBC.Ident.scoped sv) = false) := by
        simp [hne.symm]
      have hx' : Ω (.scoped ⟨0, x⟩) ≠ none := by
        rw [LeanDev.LLBC.State.set_apply, hne_b] at hx
        exact hx
      exact hrel.active_frame x hx'
  · by_cases heq : sv' = sv
    · subst heq; rw [hphi] at hnone; cases hnone
    · have hne : (LeanDev.LLBC.Ident.scoped sv' : LeanDev.LLBC.Ident) ≠ .scoped sv := by
        intro h; cases h; exact heq rfl
      have hne_b : ((LeanDev.LLBC.Ident.scoped sv' == LeanDev.LLBC.Ident.scoped sv) = false) := by
        simp [hne]
      rw [LeanDev.LLBC.State.set_apply, hne_b]
      exact hrel.callee_none sv' hlt hnone
  · by_cases heq : sv' = sv
    · subst heq; rw [hphi] at hnone; cases hnone
    · have hne : (LeanDev.LLBC.Ident.scoped sv' : LeanDev.LLBC.Ident) ≠ .scoped sv := by
        intro h; cases h; exact heq rfl
      have hne_b : ((LeanDev.LLBC.Ident.scoped sv' == LeanDev.LLBC.Ident.scoped sv) = false) := by
        simp [hne]
      rw [LeanDev.LLBC.State.set_apply, hne_b]
      exact hrel.caller_none sv' hge hnone
  · simp [LeanDev.LLBC.State.set_apply, State.set_apply]
    exact hrel.unnamed_rel u
  · by_cases heq : sv' = sv
    · subst heq
      rw [hphi] at hphi'
      cases hphi'
      simp [LeanDev.LLBC.State.set_apply, State.set_apply]
      exact hw
    · have hne_sv : (LeanDev.LLBC.Ident.scoped sv' : LeanDev.LLBC.Ident) ≠ .scoped sv := by
        intro h; cases h; exact heq rfl
      have hne_y : (Ident.var y' : Ident) ≠ .var y := by
        intro h; cases h
        have := hrel.injective sv' sv y hphi' hphi
        exact heq this
      simp [LeanDev.LLBC.State.set_apply, State.set_apply, hne_sv, hne_y]
      exact hrel.var_rel sv' y' hphi'
  · have hne_y : (Ident.var y' : Ident) ≠ .var y := by
      intro h; cases h; exact hnone sv hphi
    simp [State.set_apply, hne_y, hrel.var_none y' hnone]

theorem StackRel.set_unnamed {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var} {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k φ Ω S) (u : Nat) {w_l : LeanDev.LLBC.Val} {w_s : Val} (hw : ValEraseRel w_l w_s) :
    StackRel k φ (Ω.set (.unnamed u) w_l) (S.set (.unnamed u) w_s) := by
  refine ⟨by simp [hrel.abs_empty],
    set_isLLBC_aux hrel.is_llbc (.unnamed u) hw.isLLBC,
    fun x hx => hrel.active_frame x (by
      have hne_b : ((LeanDev.LLBC.Ident.scoped ⟨0, x⟩ == LeanDev.LLBC.Ident.unnamed u) = false) := rfl
      rw [LeanDev.LLBC.State.set_apply, hne_b] at hx
      exact hx),
    hrel.active_map,
    hrel.caller_fresh,
    fun sv hlt hnone => by simp [LeanDev.LLBC.State.set_apply, hrel.callee_none sv hlt hnone],
    hrel.stage_none,
    fun sv hge hnone => by simp [LeanDev.LLBC.State.set_apply, hrel.caller_none sv hge hnone],
    hrel.injective,
    fun u' => ?_,
    fun sv y hphi => by simp [LeanDev.LLBC.State.set_apply, State.set_apply]; exact hrel.var_rel sv y hphi,
    fun y hnone => by simp [State.set_apply, hrel.var_none y hnone]⟩
  · by_cases heq : u' = u
    · subst heq; simp [LeanDev.LLBC.State.set_apply, State.set_apply]; exact hw
    · have hne_l : (LeanDev.LLBC.Ident.unnamed u' : LeanDev.LLBC.Ident) ≠ .unnamed u := by intro h; cases h; exact heq rfl
      have hne_s : (Ident.unnamed u' : Ident) ≠ .unnamed u := by intro h; cases h; exact heq rfl
      simp [LeanDev.LLBC.State.set_apply, State.set_apply, hne_l, hne_s]
      exact hrel.unnamed_rel u'

theorem StackRel.erase_active_var {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var} {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k φ Ω S) (x : Var) (hphi : φ ⟨0, x⟩ = some (shiftVar k x) := by rfl) :
    StackRel k φ (Ω.erase (.var x)) (S.erase (.var (shiftVar k x))) := by
  refine ⟨by simp [hrel.abs_empty],
    erase_isLLBC_aux hrel.is_llbc (.scoped ⟨0, x⟩),
    fun x' hx' => hrel.active_frame x' (by
      rw [LeanDev.LLBC.State.erase_apply] at hx'
      split at hx'
      · contradiction
      · exact hx'),
    hrel.active_map,
    hrel.caller_fresh,
    fun sv' hlt hnone => ?_,
    hrel.stage_none,
    fun sv' hge hnone => ?_,
    hrel.injective,
    fun u => ?_,
    fun sv' y' hphi' => ?_,
    fun y' hnone => ?_⟩
  · have hne : (LeanDev.LLBC.Ident.scoped sv' : LeanDev.LLBC.Ident) ≠ .scoped ⟨0, x⟩ := by
      rintro ⟨⟩; have : (0 : Int) < 0 := hlt; contradiction
    have hne_b : ((LeanDev.LLBC.Ident.scoped sv' == LeanDev.LLBC.Ident.scoped ⟨0, x⟩) = false) := by
      simp [hne]
    rw [LeanDev.LLBC.State.erase_apply, hne_b]
    exact hrel.callee_none sv' hlt hnone
  · by_cases heq : sv' = ⟨0, x⟩
    · subst heq; rw [hphi] at hnone; cases hnone
    · have hne : (LeanDev.LLBC.Ident.scoped sv' : LeanDev.LLBC.Ident) ≠ .scoped ⟨0, x⟩ := by
        intro h; cases h; exact heq rfl
      have hne_b : ((LeanDev.LLBC.Ident.scoped sv' == LeanDev.LLBC.Ident.scoped ⟨0, x⟩) = false) := by
        simp [hne]
      rw [LeanDev.LLBC.State.erase_apply, hne_b]
      exact hrel.caller_none sv' hge hnone
  · have hne_l : ((LeanDev.LLBC.Ident.unnamed u == LeanDev.LLBC.Ident.scoped ⟨0, x⟩) = false) := by simp
    have hne_s : ((Ident.unnamed u == Ident.var (shiftVar k x)) = false) := by simp
    rw [LeanDev.LLBC.State.erase_apply, hne_l, State.erase_apply, hne_s]
    simpa using hrel.unnamed_rel u
  · by_cases heq : sv' = ⟨0, x⟩
    · have heq_y : y' = shiftVar k x := by rw [heq, hphi] at hphi'; cases hphi'; rfl
      have heq_l : ((LeanDev.LLBC.Ident.scoped sv' == LeanDev.LLBC.Ident.scoped ⟨0, x⟩) = true) := by simp [heq]
      have heq_s : ((Ident.var y' == Ident.var (shiftVar k x)) = true) := by simp [heq_y]
      rw [LeanDev.LLBC.State.erase_apply, heq_l, State.erase_apply, heq_s]
      simp only [↓reduceIte]
      exact .none
    · have hne_sv : (LeanDev.LLBC.Ident.scoped sv' : LeanDev.LLBC.Ident) ≠ .scoped ⟨0, x⟩ := by
        intro h; cases h; exact heq rfl
      have hne_y : (Ident.var y' : Ident) ≠ .var (shiftVar k x) := by
        intro h; cases h
        have := hrel.injective sv' ⟨0, x⟩ (shiftVar k x) hphi' hphi
        exact heq this
      have hne_l : ((LeanDev.LLBC.Ident.scoped sv' == LeanDev.LLBC.Ident.scoped ⟨0, x⟩) = false) := by simp [hne_sv]
      have hne_s : ((Ident.var y' == Ident.var (shiftVar k x)) = false) := by simp [hne_y]
      rw [LeanDev.LLBC.State.erase_apply, hne_l, State.erase_apply, hne_s]
      simpa using hrel.var_rel sv' y' hphi'
  · by_cases heq : y' = shiftVar k x
    · have heq_s : ((Ident.var y' == Ident.var (shiftVar k x)) = true) := by simp [heq]
      rw [State.erase_apply, heq_s]
      simp only [↓reduceIte]
    · have hne_s : ((Ident.var y' == Ident.var (shiftVar k x)) = false) := by
        apply beq_false_of_ne; intro h; cases h; exact heq rfl
      rw [State.erase_apply, hne_s]
      exact hrel.var_none y' hnone

theorem StackRel.popFrame {k k' : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var}
    (hactive_map : ∀ x y, φ ⟨0, x⟩ = some y → y = shiftVar k x)
    (hcaller_fresh : ∀ sv x, sv.frame > 0 → φ sv ≠ some (shiftVar k x))
    (hcaller_callee : ∀ sv, sv.frame < 0 → φ sv = none)
    (hcaller_inj : ∀ sv₁ sv₂ y, φ sv₁ = some y → φ sv₂ = some y → sv₁ = sv₂)
    {Ω : LeanDev.LLBC.State} {S : State}
    (hcallee_erased : ∀ x, Ω (.scoped ⟨0, x⟩) = none)
    (hrel : StackRel k' (pushFrameMap k' φ) Ω S) :
    StackRel k φ Ω.popFrame S := by
  have hpop_scoped : ∀ f x, Ω.popFrame (.scoped ⟨f, x⟩) = Ω (.scoped ⟨f + 1, x⟩) := by
    intro f x; change (Ω.shiftFrame (-1)) (.scoped ⟨f, x⟩) = _; rw [LeanDev.LLBC.State.shiftFrame_apply]; rfl
  have hpop_unnamed : ∀ u, Ω.popFrame (.unnamed u) = Ω (.unnamed u) := by
    intro u; change (Ω.shiftFrame (-1)) (.unnamed u) = _; rw [LeanDev.LLBC.State.shiftFrame_apply]; rfl
  refine ⟨hrel.abs_empty,
    hrel.is_llbc.shiftFrame (-1),
    fun x hne => by
      have h1 : Ω (.scoped ⟨1, x⟩) ≠ none := by
        change (Ω.shiftFrame (-1)) (.scoped ⟨0, x⟩) ≠ none at hne
        rw [LeanDev.LLBC.State.shiftFrame_apply] at hne
        exact hne
      have hphi_ne : pushFrameMap k' φ ⟨1, x⟩ ≠ none := by
        intro hnone
        have hge : (⟨1, x⟩ : LeanDev.LLBC.ScopedVar).frame ≥ 0 := by change (1 : Int) ≥ 0; omega
        exact h1 (hrel.caller_none ⟨1, x⟩ hge hnone)
      have : pushFrameMap k' φ ⟨1, x⟩ = φ ⟨0, x⟩ := rfl
      rw [this] at hphi_ne
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hphi_ne
      have := hactive_map x y hy
      subst this; exact hy,
    hactive_map,
    hcaller_fresh,
    fun sv hlt hnone => by
      rcases sv with ⟨f, x⟩
      rw [hpop_scoped]
      by_cases hf : f + 1 = 0
      · rw [hf]; exact hcallee_erased x
      · have hlt' : f + 1 < 0 := by change f < 0 at hlt; omega
        have hnone' : pushFrameMap k' φ ⟨f + 1, x⟩ = none := by
          cases f with
          | ofNat n => exfalso; change (n : Int) + 1 < 0 at hlt'; contradiction
          | negSucc n =>
            cases n with
            | zero => exfalso; omega
            | succ n => rfl
        exact hrel.callee_none ⟨f + 1, x⟩ hlt' hnone',
    fun sv hlt => hcaller_callee sv (by omega),
    fun sv hge hnone => by
      rcases sv with ⟨f, x⟩
      rw [hpop_scoped]
      have hgt' : f + 1 ≥ 0 := by change f ≥ 0 at hge; omega
      have h_push : pushFrameMap k' φ ⟨f + 1, x⟩ = φ ⟨f, x⟩ := by
        cases f with
        | ofNat n => rfl
        | negSucc n => exfalso; change (Int.negSucc n : Int) ≥ 0 at hge; contradiction
      rw [hnone] at h_push
      exact hrel.caller_none ⟨f + 1, x⟩ hgt' h_push,
    hcaller_inj,
    fun u => by rw [hpop_unnamed]; exact hrel.unnamed_rel u,
    fun sv y hphi => by
      rcases sv with ⟨f, x⟩
      rw [hpop_scoped]
      cases f with
      | ofNat n =>
        have h_push : pushFrameMap k' φ ⟨Int.ofNat (n + 1), x⟩ = φ ⟨Int.ofNat n, x⟩ := rfl
        rw [hphi] at h_push
        have h_eq : (Int.ofNat n + 1 : Int) = Int.ofNat (n + 1) := rfl
        rw [h_eq]
        exact hrel.var_rel ⟨Int.ofNat (n + 1), x⟩ y h_push
      | negSucc n =>
        have := hcaller_callee ⟨Int.negSucc n, x⟩ (by simp)
        rw [hphi] at this; contradiction,
    fun y hnone => ?_⟩
  · by_cases hcallee : ∃ x, y = shiftVar k' x
    · obtain ⟨x, rfl⟩ := hcallee
      have hvar := hrel.var_rel ⟨0, x⟩ (shiftVar k' x) rfl
      rw [hcallee_erased x] at hvar
      exact optRel_inv_none_left hvar
    · apply hrel.var_none y
      intro sv'
      rcases sv' with ⟨f, x⟩
      cases f with
      | ofNat n =>
        cases n with
        | zero =>
          intro h_eq
          change some (shiftVar k' x) = some y at h_eq
          cases h_eq
          exact hcallee ⟨x, rfl⟩
        | succ n =>
          intro h_eq
          change φ ⟨Int.ofNat n, x⟩ = some y at h_eq
          exact hnone ⟨Int.ofNat n, x⟩ h_eq
      | negSucc n =>
        intro h_eq
        change (none : Option Var) = some y at h_eq
        contradiction

theorem StackRel.pushFrame_empty {k k' : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var}
    {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k φ Ω S)
    (hcallee_none : ∀ x, S (.var (shiftVar k' x)) = none)
    (hcaller_callee : ∀ sv, sv.frame < 0 → φ sv = none)
    (hfresh_k' : ∀ sv y, φ sv = some y → (∀ x, y ≠ shiftVar k' x)) :
    StackRel k' (pushFrameMap k' φ) Ω.pushFrame S := by
  have hpop_scoped : ∀ f x, Ω.pushFrame (.scoped ⟨f, x⟩) = Ω (.scoped ⟨f - 1, x⟩) := by
    intro f x; change (Ω.shiftFrame 1) (.scoped ⟨f, x⟩) = _; rw [LeanDev.LLBC.State.shiftFrame_apply]; rfl
  have hpop_unnamed : ∀ u, Ω.pushFrame (.unnamed u) = Ω (.unnamed u) := by
    intro u; change (Ω.shiftFrame 1) (.unnamed u) = _; rw [LeanDev.LLBC.State.shiftFrame_apply]; rfl
  refine ⟨hrel.abs_empty,
    hrel.is_llbc.shiftFrame 1,
    fun x _ => rfl,
    fun x y h => by cases h; rfl,
    fun sv x hgt hphi => ?_,
    fun sv hlt hnone => ?_,
    fun sv hlt => ?_,
    fun sv hgt hnone => ?_,
    fun sv₁ sv₂ y h₁ h₂ => ?_,
    fun u => ?_,
    fun sv y hphi => ?_,
    fun y hnone => ?_⟩
  · rcases sv with ⟨f, z⟩
    cases f with
    | ofNat n =>
      cases n with
      | zero => exfalso; change (0 : Int) > 0 at hgt; contradiction
      | succ n =>
        have : pushFrameMap k' φ ⟨Int.ofNat (n + 1), z⟩ = φ ⟨Int.ofNat n, z⟩ := rfl
        rw [this] at hphi
        exact hfresh_k' ⟨Int.ofNat n, z⟩ (shiftVar k' x) hphi x rfl
    | negSucc n => exfalso; change (Int.negSucc n : Int) > 0 at hgt; contradiction
  · rcases sv with ⟨f, x⟩
    cases f with
    | ofNat n => contradiction
    | negSucc n =>
      rw [hpop_scoped]
      have hlt' : (Int.negSucc n : Int) - 1 < 0 := by simp
      have hnone' : φ ⟨Int.negSucc n - 1, x⟩ = none := hcaller_callee ⟨Int.negSucc n - 1, x⟩ hlt'
      exact hrel.callee_none ⟨Int.negSucc n - 1, x⟩ hlt' hnone'
  · rcases sv with ⟨f, x⟩
    cases f with
    | ofNat n => exfalso; have := hlt; simp at this; omega
    | negSucc n => rfl
  · rcases sv with ⟨f, x⟩
    rw [hpop_scoped]
    cases f with
    | ofNat n =>
      cases n with
      | zero => contradiction
      | succ n =>
        have h_push : pushFrameMap k' φ ⟨Int.ofNat (n + 1), x⟩ = φ ⟨Int.ofNat n, x⟩ := rfl
        rw [h_push] at hnone
        cases n with
        | zero =>
          have h_eq : (Int.ofNat (0 + 1) - 1 : Int) = 0 := rfl
          rw [h_eq]
          by_cases h0 : Ω (.scoped ⟨0, x⟩) = none
          · exact h0
          · have := hrel.active_frame x h0
            change φ ⟨0, x⟩ = none at hnone
            rw [this] at hnone; cases hnone
        | succ n =>
          have hgt' : (n + 1 : Int) > 0 := by omega
          have h_eq : (Int.ofNat (n + 1 + 1) - 1 : Int) = Int.ofNat (n + 1) := by
            change (n + 1 + 1 : Int) - 1 = (n + 1 : Int); omega
          rw [h_eq]
          exact hrel.caller_none ⟨Int.ofNat (n + 1), x⟩ (by change (n + 1 : Int) ≥ 0; omega) hnone
    | negSucc n => contradiction
  · rcases sv₁ with ⟨f₁, x₁⟩
    rcases sv₂ with ⟨f₂, x₂⟩
    cases f₁ with
    | ofNat n₁ =>
      cases n₁ with
      | zero =>
        change some (shiftVar k' x₁) = some y at h₁
        cases h₁
        cases f₂ with
        | ofNat n₂ =>
          cases n₂ with
          | zero =>
            have h_inj : shiftVar k' x₂ = shiftVar k' x₁ := Option.some.inj h₂
            have h_x : x₂ = x₁ := (shiftVar_inj k').mp h_inj
            subst h_x; rfl
          | succ n₂ =>
            change φ ⟨Int.ofNat n₂, x₂⟩ = some (shiftVar k' x₁) at h₂
            exfalso; exact hfresh_k' ⟨Int.ofNat n₂, x₂⟩ (shiftVar k' x₁) h₂ x₁ rfl
        | negSucc n₂ => cases h₂
      | succ n₁ =>
        change φ ⟨Int.ofNat n₁, x₁⟩ = some y at h₁
        cases f₂ with
        | ofNat n₂ =>
          cases n₂ with
          | zero =>
            change some (shiftVar k' x₂) = some y at h₂
            cases h₂
            exfalso; exact hfresh_k' ⟨Int.ofNat n₁, x₁⟩ (shiftVar k' x₂) h₁ x₂ rfl
          | succ n₂ =>
            change φ ⟨Int.ofNat n₂, x₂⟩ = some y at h₂
            have := hrel.injective ⟨Int.ofNat n₁, x₁⟩ ⟨Int.ofNat n₂, x₂⟩ y h₁ h₂
            cases this; rfl
        | negSucc n₂ => cases h₂
    | negSucc n₁ => cases h₁
  · rw [hpop_unnamed]; exact hrel.unnamed_rel u
  · rcases sv with ⟨f, x⟩
    rw [hpop_scoped]
    cases f with
    | ofNat n =>
      cases n with
      | zero =>
        change some (shiftVar k' x) = some y at hphi
        cases hphi
        rw [hcallee_none x]
        have h_eq : (Int.ofNat 0 - 1 : Int) = -1 := rfl
        rw [h_eq]
        have hlt' : (-1 : Int) < 0 := by omega
        rw [hrel.callee_none ⟨-1, x⟩ hlt' (hcaller_callee ⟨-1, x⟩ hlt')]
        exact .none
      | succ n =>
        change φ ⟨Int.ofNat n, x⟩ = some y at hphi
        have h_eq : (Int.ofNat (n + 1) - 1 : Int) = Int.ofNat n := by
          change (n + 1 : Int) - 1 = (n : Int); omega
        rw [h_eq]
        exact hrel.var_rel ⟨Int.ofNat n, x⟩ y hphi
    | negSucc n => cases hphi
  · by_cases hcallee : ∃ x, y = shiftVar k' x
    · obtain ⟨x, rfl⟩ := hcallee
      have hsome : pushFrameMap k' φ ⟨0, x⟩ = some (shiftVar k' x) := rfl
      exact False.elim (hnone ⟨0, x⟩ hsome)
    · apply hrel.var_none y
      intro sv'
      rcases sv' with ⟨f, x⟩
      cases f with
      | ofNat n =>
        have h_push : pushFrameMap k' φ ⟨Int.ofNat (n + 1), x⟩ = φ ⟨Int.ofNat n, x⟩ := rfl
        intro h_eq
        rw [h_eq] at h_push
        exact hnone ⟨Int.ofNat (n + 1), x⟩ h_push
      | negSucc n =>
        intro h_eq
        have := hcaller_callee ⟨Int.negSucc n, x⟩ (by simp)
        rw [this] at h_eq; cases h_eq

theorem HoleRel.update {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var} {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k φ Ω S) {h_l : LeanDev.LLBC.Hole} {h_s : Hole} (h : HoleRel φ h_l h_s)
    {w_l : LeanDev.LLBC.Val} {w_s : Val} (hw : ValEraseRel w_l w_s) {S' : State}
    (hupd : S.update h_s w_s = some S') :
    ∃ Ω', Ω.update h_l w_l = some Ω' ∧ StackRel k φ Ω' S' := by
  induction h generalizing Ω S w_l w_s with
  | id_scoped hphi =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    exact ⟨_, rfl, StackRel.set_scoped hrel hphi hw⟩
  | id_unnamed u =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    exact ⟨_, rfl, StackRel.set_unnamed hrel u hw⟩
  | @step h_l h_s δ h ih =>
    have hlook := HoleRel.lookup hrel h
    cases h_opt : S.lookup h_s with
    | none =>
      cases δ <;> simp [State.update, h_opt] at hupd
    | some v_s =>
      rw [h_opt] at hlook
      obtain ⟨v_l, hlookup_l, hv⟩ := optRel_inv_some hlook
      cases δ <;> cases hv <;>
        simp only [State.update, LeanDev.LLBC.State.update, ofSymbolicValStep, h_opt, hlookup_l] at hupd ⊢ <;>
        try contradiction
      · rename_i hv₀ hv₁; exact ih hrel (.pair hw hv₁) hupd
      · rename_i hv₀ hv₁; exact ih hrel (.pair hv₀ hw) hupd
      · rename_i hv₀ hsz; exact ih hrel (.left hw hsz) hupd
      · rename_i hv₀ hsz; exact ih hrel (.right hw hsz) hupd
      · rename_i ℓ _ _ hv₀; exact ih hrel (.borrowMut ℓ hw) hupd
      · rename_i ℓ _ _ hv₀; exact ih hrel (.loanShr ℓ hw) hupd

theorem StackRel.exists_phi_of_some {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var} {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k φ Ω S) {sv : LeanDev.LLBC.ScopedVar} {v : LeanDev.LLBC.Val}
    (hlook : Ω (.scoped sv) = some v) : ∃ y, φ sv = some y := by
  rcases sv with ⟨f, x⟩
  cases f with
  | ofNat n =>
    cases n with
    | zero => exact ⟨shiftVar k x, hrel.active_frame x (by intro h; have h_eq : (0 : Int) = Int.ofNat 0 := rfl; rw [h_eq] at h; rw [hlook] at h; cases h)⟩
    | succ n =>
      have hgt : (0 : Int) < Int.ofNat (n + 1) := by
        change (0 : Int) < (n + 1 : Int)
        omega
      have hne : Ω (.scoped ⟨Int.ofNat (n + 1), x⟩) ≠ none := by
        rw [hlook]; intro h; cases h
      cases h_phi : φ ⟨Int.ofNat (n + 1), x⟩ with
      | none =>
        have := hrel.caller_none ⟨Int.ofNat (n + 1), x⟩ (by change (n + 1 : Int) ≥ 0; omega) h_phi
        contradiction
      | some y => exact ⟨y, rfl⟩
  | negSucc n =>
    have hlt : (Int.negSucc n : Int) < 0 := by simp
    have hne : Ω (.scoped ⟨Int.negSucc n, x⟩) ≠ none := by
      rw [hlook]; intro h; cases h
    cases h_phi : φ ⟨Int.negSucc n, x⟩ with
    | none =>
      have := hrel.callee_none ⟨Int.negSucc n, x⟩ hlt h_phi
      contradiction
    | some y => exact ⟨y, rfl⟩

theorem StackRel.exists_sv_of_var_some {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var} {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k φ Ω S) {y : Var} {w : Val}
    (hlook : S (.var y) = some w) : ∃ sv, φ sv = some y := by
  by_cases h : ∃ sv, φ sv = some y
  · exact h
  · exfalso
    have := hrel.var_none y (fun sv hsome => h ⟨sv, hsome⟩)
    rw [hlook] at this; cases this

theorem HoleRel.of_lookup {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var} {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k φ Ω S) {h_s : Hole} {w_s : Val}
    (hlook : S.lookup h_s = some w_s) :
    ∃ h_l v_l, HoleRel φ h_l h_s ∧ Ω.lookup h_l = some v_l ∧ ValEraseRel v_l w_s := by
  induction h_s generalizing w_s with
  | id i =>
    cases i with
    | var y =>
      change S (.var y) = some w_s at hlook
      obtain ⟨sv, hphi⟩ := hrel.exists_sv_of_var_some hlook
      have hvar := hrel.var_rel sv y hphi
      rw [hlook] at hvar
      obtain ⟨v_l, h_opt, hv⟩ := optRel_inv_some hvar
      exact ⟨.id (.scoped sv), v_l, .id_scoped hphi, h_opt, hv⟩
    | unnamed u =>
      change S (.unnamed u) = some w_s at hlook
      have hunn := hrel.unnamed_rel u
      rw [hlook] at hunn
      obtain ⟨v_l, h_opt, hv⟩ := optRel_inv_some hunn
      exact ⟨.id (.unnamed u), v_l, .id_unnamed u, h_opt, hv⟩
  | abs absId h_inner =>
    simp [State.lookup, State.findAbs?, hrel.abs_empty] at hlook
  | @step h_inner δ ih =>
    cases hparent : S.lookup h_inner with
    | none =>
      cases δ <;> simp [State.lookup, hparent] at hlook
    | some cur =>
      obtain ⟨h_l', v_l, hhole', hlookup_l', hv⟩ := ih hparent
      cases δ <;> cases hv <;>
        simp only [State.lookup, hparent, Option.some.injEq] at hlook <;> try contradiction
      all_goals
        subst hlook
        refine ⟨_, _, .step hhole', ?_, by assumption⟩
        simp [LeanDev.LLBC.State.lookup, ofSymbolicValStep, hlookup_l']

theorem StackRel.containsLoan_iff {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var} {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k φ Ω S) (ℓ : Loan) :
    S.containsLoan ℓ ↔ Ω.containsLoan ℓ := by
  simp only [State.containsLoan, LeanDev.LLBC.State.containsLoan, hrel.abs_empty,
    List.not_mem_nil, false_and, exists_false, or_false]
  refine ⟨?_, ?_⟩
  · rintro ⟨id, w, hlook, hloan⟩
    cases id with
    | var y =>
      obtain ⟨sv, hphi⟩ := hrel.exists_sv_of_var_some hlook
      have hvar := hrel.var_rel sv y hphi
      rw [hlook] at hvar
      obtain ⟨v, h_opt, hv⟩ := optRel_inv_some hvar
      exact ⟨.scoped sv, v, h_opt, by rwa [hv.containsLoan_eq]⟩
    | unnamed u =>
      have hunn := hrel.unnamed_rel u
      rw [hlook] at hunn
      obtain ⟨v, h_opt, hv⟩ := optRel_inv_some hunn
      exact ⟨.unnamed u, v, h_opt, by rwa [hv.containsLoan_eq]⟩
  · rintro ⟨id, v, hlook, hloan⟩
    cases id with
    | «scoped» sv =>
      obtain ⟨y, hphi⟩ := hrel.exists_phi_of_some hlook
      have hvar := hrel.var_rel sv y hphi
      rw [hlook] at hvar
      obtain ⟨w, hw, hv⟩ := optRel_inv_some_left hvar
      exact ⟨.var y, w, hw, by rwa [← hv.containsLoan_eq]⟩
    | «unnamed» u =>
      have hunn := hrel.unnamed_rel u
      rw [hlook] at hunn
      obtain ⟨w, hw, hv⟩ := optRel_inv_some_left hunn
      exact ⟨.unnamed u, w, hw, by rwa [← hv.containsLoan_eq]⟩

theorem StackRel.freshLoan_iff {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var} {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k φ Ω S) (ℓ : Loan) :
    S.FreshLoan ℓ ↔ Ω.FreshLoan ℓ :=
  not_congr (hrel.containsLoan_iff ℓ)

theorem StackRel.containsBorrowShrRes_iff {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var} {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k φ Ω S) (ℓ : Loan) :
    S.containsBorrowShrRes ℓ ↔ Ω.containsBorrowShrRes ℓ := by
  simp only [State.containsBorrowShrRes, LeanDev.LLBC.State.containsBorrowShrRes, hrel.abs_empty,
    List.not_mem_nil, false_and, exists_false, or_false]
  refine ⟨?_, ?_⟩
  · rintro ⟨id, w, hlook, hbor⟩
    cases id with
    | var y =>
      obtain ⟨sv, hphi⟩ := hrel.exists_sv_of_var_some hlook
      have hvar := hrel.var_rel sv y hphi
      rw [hlook] at hvar
      obtain ⟨v, h_opt, hv⟩ := optRel_inv_some hvar
      exact ⟨.scoped sv, v, h_opt, by rwa [hv.containsBorrowShrRes_eq]⟩
    | unnamed u =>
      have hunn := hrel.unnamed_rel u
      rw [hlook] at hunn
      obtain ⟨v, h_opt, hv⟩ := optRel_inv_some hunn
      exact ⟨.unnamed u, v, h_opt, by rwa [hv.containsBorrowShrRes_eq]⟩
  · rintro ⟨id, v, hlook, hbor⟩
    cases id with
    | «scoped» sv =>
      obtain ⟨y, hphi⟩ := hrel.exists_phi_of_some hlook
      have hvar := hrel.var_rel sv y hphi
      rw [hlook] at hvar
      obtain ⟨w, hw, hv⟩ := optRel_inv_some_left hvar
      exact ⟨.var y, w, hw, by rwa [← hv.containsBorrowShrRes_eq]⟩
    | «unnamed» u =>
      have hunn := hrel.unnamed_rel u
      rw [hlook] at hunn
      obtain ⟨w, hw, hv⟩ := optRel_inv_some_left hunn
      exact ⟨.unnamed u, w, hw, by rwa [← hv.containsBorrowShrRes_eq]⟩

theorem StackRel.inDom_iff {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var} {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k φ Ω S) (x : Var)
    (hstage : ∀ z, Ω (.scoped ⟨-1, z⟩) ≠ none → φ ⟨-1, z⟩ ≠ some (shiftVar k x)) :
    S.inDom (shiftVar k x) ↔ Ω.inDom x := by
  constructor
  · intro hdom
    have hsome : (S (.var (shiftVar k x))).isSome := hdom
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨sv, hphi⟩ := hrel.exists_sv_of_var_some hv
    have hvar := hrel.var_rel sv (shiftVar k x) hphi
    rw [hv] at hvar
    obtain ⟨v_l, h_opt, _⟩ := optRel_inv_some hvar
    have h_isSome : (Ω (.scoped sv)).isSome := by simp [h_opt]
    rcases sv with ⟨f, z⟩
    by_cases hf : f = 0
    · subst hf
      have hy := hrel.active_map z (shiftVar k x) hphi
      have : z = x := (shiftVar_inj k).mp hy.symm
      subst this
      exact h_isSome
    · exfalso
      by_cases hgt : f > 0
      · exact hrel.caller_fresh ⟨f, z⟩ x hgt hphi
      · have hlt : f < 0 := by omega
        by_cases hneg1 : f = -1
        · subst hneg1
          exact hstage z (Option.isSome_iff_ne_none.mp h_isSome) hphi
        · have hlt' : f < -1 := by omega
          have := hrel.stage_none ⟨f, z⟩ hlt'
          rw [this] at hphi; cases hphi
  · intro hdom
    have hsome : (Ω (.scoped ⟨0, x⟩)).isSome := hdom
    obtain ⟨v_l, hv_l⟩ := Option.isSome_iff_exists.mp hsome
    have hne : Ω (.scoped ⟨0, x⟩) ≠ none := by simp [hv_l]
    have hphi := hrel.active_frame x hne
    have hvar := hrel.var_rel ⟨0, x⟩ (shiftVar k x) hphi
    rw [hv_l] at hvar
    obtain ⟨w, hw, _⟩ := optRel_inv_some_left hvar
    simp [State.inDom, hw]

theorem ResolvePlace.to_llbc_stack {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var} {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k φ Ω S) {cap : Cap} {p : Place} {h_s : Hole}
    (hres : ResolvePlace S cap p h_s)
    {p₀ : Place} (hp : p₀.renameVars (shiftVar k) = p)
    (hstage : ∀ z, Ω (.scoped ⟨-1, z⟩) ≠ none → φ ⟨-1, z⟩ ≠ some p.rootVar) :
    ∃ h_l, HoleRel φ h_l h_s ∧
      LeanDev.LLBC.ResolvePlace .llbc Ω (ofSymbolicCap cap) (ofSymbolicPlace p₀) h_l := by
  have this_rec := @ResolvePlace.rec S
    (fun cap p h_s _ => ∀ {p₀ : Place}, p₀.renameVars (shiftVar k) = p →
      (∀ z, Ω (.scoped ⟨-1, z⟩) ≠ none → φ ⟨-1, z⟩ ≠ some p.rootVar) →
      ∃ h_l, HoleRel φ h_l h_s ∧
        LeanDev.LLBC.ResolvePlace .llbc Ω (ofSymbolicCap cap) (ofSymbolicPlace p₀) h_l)
    (fun cap p h_s _ => ∀ {p₀ : Place}, p₀.renameVars (shiftVar k) = p →
      (∀ z, Ω (.scoped ⟨-1, z⟩) ≠ none → φ ⟨-1, z⟩ ≠ some p.rootVar) →
      ∃ h_l, HoleRel φ h_l h_s ∧
        LeanDev.LLBC.ResolvePlaceIn .llbc Ω (ofSymbolicCap cap) (ofSymbolicPlace p₀) h_l)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ cap p h_s hres
  exact this_rec hp hstage
  · intro cap y τ hdom p₀ hp hst
    cases p₀ <;> simp [Place.renameVars] at hp
    obtain ⟨rfl, rfl⟩ := hp
    have hdom_l := (hrel.inDom_iff _ hst).mp hdom
    have hne_l : Ω (.scoped ⟨0, _⟩) ≠ none := Option.isSome_iff_ne_none.mp hdom_l
    refine ⟨.id (.scoped ⟨0, _⟩), .id_scoped (hrel.active_frame _ hne_l), .base hdom_l⟩
  · intro cap p h_s v₀ v₁ _ hlook ih p₀ hp hst
    cases p₀ with
    | proj p₀' f =>
      simp only [Place.renameVars, Place.proj.injEq] at hp
      obtain ⟨hp', rfl⟩ := hp
      obtain ⟨h_l', hhole', ih'⟩ := ih hp' hst
      obtain ⟨v, hlook_l, hv⟩ := HoleRel.lookup_inv hrel hhole' hlook
      cases hv with
      | pair _ _ =>
        exact ⟨.step h_l' .fst, .step (δ := .fst) hhole', .projPairFst ih' hlook_l⟩
    | _ => simp [Place.renameVars] at hp
  · intro cap p h_s v₀ v₁ _ hlook hfst ih p₀ hp hst
    cases p₀ with
    | proj p₀' f =>
      simp only [Place.renameVars, Place.proj.injEq] at hp
      obtain ⟨hp', rfl⟩ := hp
      obtain ⟨h_l', hhole', ih'⟩ := ih hp' hst
      obtain ⟨v, hlook_l, hv⟩ := HoleRel.lookup_inv hrel hhole' hlook
      cases hv with
      | pair hv₀ _ =>
        exact ⟨.step h_l' .snd, .step (δ := .snd) hhole',
          .projPairSnd ih' hlook_l (by simpa [← hv₀.sizeof_eq, ← hp', Place.ty_renameVars] using hfst)⟩
    | _ => simp [Place.renameVars] at hp
  · intro cap p h_s v₀ τ₁ _ hlook ih p₀ hp hst
    cases p₀ with
    | proj p₀' f =>
      simp only [Place.renameVars, Place.proj.injEq] at hp
      obtain ⟨hp', rfl⟩ := hp
      obtain ⟨h_l', hhole', ih'⟩ := ih hp' hst
      obtain ⟨v, hlook_l, hv⟩ := HoleRel.lookup_inv hrel hhole' hlook
      cases hv with
      | left _ _ =>
        exact ⟨.step h_l' .left, .step (δ := .left) hhole', .projSumLeft ih' hlook_l⟩
    | _ => simp [Place.renameVars] at hp
  · intro cap p h_s v₀ τ₀ _ hlook ih p₀ hp hst
    cases p₀ with
    | proj p₀' f =>
      simp only [Place.renameVars, Place.proj.injEq] at hp
      obtain ⟨hp', rfl⟩ := hp
      obtain ⟨h_l', hhole', ih'⟩ := ih hp' hst
      obtain ⟨v, hlook_l, hv⟩ := HoleRel.lookup_inv hrel hhole' hlook
      cases hv with
      | right _ _ =>
        exact ⟨.step h_l' .right, .step (δ := .right) hhole', .projSumRight ih' hlook_l⟩
    | _ => simp [Place.renameVars] at hp
  · intro cap p h_s ℓ v₀ hk _ hlook ih p₀ hp hst
    cases p₀ with
    | deref p₀' =>
      simp only [Place.renameVars, Place.deref.injEq] at hp
      obtain ⟨h_l', hhole', ih'⟩ := ih hp hst
      obtain ⟨v, hlook_l, hv⟩ := HoleRel.lookup_inv hrel hhole' hlook
      cases hv with
      | borrowMut _ _ =>
        refine ⟨.step h_l' .borrowMut, .step (δ := .borrowMut) hhole',
          .derefMutBorrow (Or.inl rfl) (by rcases hk with rfl | rfl <;> simp [ofSymbolicCap]) ih' hlook_l⟩
    | _ => simp [Place.renameVars] at hp
  · intro p h_s h_loan ℓ τ_b v _ hlook hloan ih p₀ hp hst
    cases p₀ with
    | deref p₀' =>
      simp only [Place.renameVars, Place.deref.injEq] at hp
      obtain ⟨h_l', hhole', ih'⟩ := ih hp hst
      obtain ⟨v_b, hlook_l, hv_b⟩ := HoleRel.lookup_inv hrel hhole' hlook
      cases hv_b with
      | borrowShr _ _ =>
        obtain ⟨h_loan_l, v_loan_l, hhole_loan, hlook_loan_l, hv_loan⟩ := HoleRel.of_lookup hrel hloan
        cases hv_loan with
        | loanShr _ _ =>
          refine ⟨h_loan_l, hhole_loan, .derefSharedBorrow (Or.inl rfl) ih' hlook_l hlook_loan_l⟩
    | _ => simp [Place.renameVars] at hp
  · intro _ _ _ _ ih p₀ hp hst
    obtain ⟨h_l', hhole', ih'⟩ := ih hp hst
    exact ⟨h_l', hhole', .sub ih'⟩
  · intro _ _ _ _ _ hlook ih p₀ hp hst
    obtain ⟨h_l', hhole', ih'⟩ := ih hp hst
    obtain ⟨v, hlook_l, hv⟩ := HoleRel.lookup_inv hrel hhole' hlook
    cases hv with
    | loanShr _ _ =>
      exact ⟨.step h_l' .loanShr, .step (δ := .loanShr) hhole', .sharedLoan (Or.inl rfl) ih' hlook_l⟩

theorem ReadPlace.to_llbc_stack {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var} {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k φ Ω S) {cap : Cap} {p₀ : Place} {p : Place} {w_s : Val}
    (hp : p₀.renameVars (shiftVar k) = p) (hread : ReadPlace S cap p w_s)
    (hstage : ∀ z, Ω (.scoped ⟨-1, z⟩) ≠ none → φ ⟨-1, z⟩ ≠ some p.rootVar) :
    ∃ v₀, ValEraseRel v₀ w_s ∧
      LeanDev.LLBC.ReadPlace .llbc Ω (ofSymbolicCap cap) (ofSymbolicPlace p₀) v₀ := by
  rcases hread with ⟨hres, hlook, hsize⟩
  obtain ⟨h_l, hhole, hres_l⟩ := ResolvePlace.to_llbc_stack hrel hres hp hstage
  obtain ⟨v₀, hlook_l, hv₀⟩ := HoleRel.lookup_inv hrel hhole hlook
  refine ⟨v₀, hv₀, hres_l, hlook_l, ?_⟩
  have hty : p₀.ty = p.ty := by rw [← Place.ty_renameVars (shiftVar k) p₀, hp]
  simpa [← hv₀.sizeof_eq, hty] using hsize

theorem llbc_update_scoped_none {Ω Ω' : LeanDev.LLBC.State} {h : LeanDev.LLBC.Hole}
    {v w : LeanDev.LLBC.Val} {sv : LeanDev.LLBC.ScopedVar}
    (hlook : Ω.lookup h = some v) (hupd : Ω.update h w = some Ω')
    (hnone : Ω (.scoped sv) = none) :
    Ω' (.scoped sv) = none := by
  induction h generalizing Ω Ω' v w with
  | id i =>
    simp only [LeanDev.LLBC.State.lookup] at hlook
    simp only [LeanDev.LLBC.State.update, Option.some.injEq] at hupd
    subst hupd
    rw [LeanDev.LLBC.State.set_apply]
    have hne : i ≠ .scoped sv := by
      rintro rfl
      rw [hlook] at hnone
      contradiction
    have : ((LeanDev.LLBC.Ident.scoped sv == i) = false) := by
      apply beq_false_of_ne; exact hne.symm
    simp [this, hnone]
  | step h δ ih =>
    cases δ <;> (
      simp only [LeanDev.LLBC.State.lookup, LeanDev.LLBC.State.update] at hlook hupd
      split at hlook <;> try contradiction
      split at hupd <;> try contradiction
      rename_i v_prev hv_prev
      exact ih hv_prev hupd hnone
    )

theorem llbc_update_scoped_none_of_lookup {Ω₀ Ω Ω' : LeanDev.LLBC.State} {h : LeanDev.LLBC.Hole}
    {v w : LeanDev.LLBC.Val} {sv : LeanDev.LLBC.ScopedVar}
    (hlook : Ω₀.lookup h = some v) (hupd : Ω.update h w = some Ω')
    (hnone₀ : Ω₀ (.scoped sv) = none) (hnone : Ω (.scoped sv) = none) :
    Ω' (.scoped sv) = none := by
  induction h generalizing Ω' v w with
  | id i =>
    simp only [LeanDev.LLBC.State.lookup] at hlook
    simp only [LeanDev.LLBC.State.update, Option.some.injEq] at hupd
    subst hupd
    rw [LeanDev.LLBC.State.set_apply]
    have hne : i ≠ .scoped sv := by
      rintro rfl
      rw [hlook] at hnone₀
      contradiction
    have : ((LeanDev.LLBC.Ident.scoped sv == i) = false) := by
      apply beq_false_of_ne; exact hne.symm
    simp [this, hnone]
  | step h δ ih =>
    cases δ <;> (
      simp only [LeanDev.LLBC.State.lookup, LeanDev.LLBC.State.update] at hlook hupd
      split at hlook <;> try contradiction
      split at hupd <;> try contradiction
      exact ih ‹Ω₀.lookup h = some _› hupd
    )

theorem llbc_evalOp_scoped_none {m : LeanDev.LLBC.LangMode} {Ω Ω' : LeanDev.LLBC.State}
    {op : LeanDev.LLBC.Operand} {v : LeanDev.LLBC.Val} {sv : LeanDev.LLBC.ScopedVar}
    (heval : LeanDev.LLBC.EvalOp m Ω op v Ω') (hnone : Ω (.scoped sv) = none) :
    Ω' (.scoped sv) = none := by
  induction heval with
  | move _ hlook _ hupd _ => exact llbc_update_scoped_none hlook hupd hnone
  | copy => exact hnone
  | const => exact hnone
  | sumLeft _ ih => exact ih hnone
  | sumRight _ ih => exact ih hnone
  | pair _ _ ih₀ ih₁ => exact ih₁ (ih₀ hnone)

theorem llbc_reorg_scoped_none {m : LeanDev.LLBC.LangMode} {Ω Ω' : LeanDev.LLBC.State}
    {sv : LeanDev.LLBC.ScopedVar}
    (hreorg : LeanDev.LLBC.Reorg m Ω Ω') (hnone : Ω (.scoped sv) = none) :
    Ω' (.scoped sv) = none := by
  induction hreorg with
  | endMutBorrow _ hloan hbor _ _ hupd₁ hupd₂ =>
    have hnone₁ := llbc_update_scoped_none hbor hupd₁ hnone
    exact llbc_update_scoped_none_of_lookup hloan hupd₂ hnone hnone₁
  | endSharedReservedBorrow _ hlook _ _ _ hupd =>
    exact llbc_update_scoped_none hlook hupd hnone
  | endSharedLoan _ hlook _ _ hupd =>
    exact llbc_update_scoped_none hlook hupd hnone
  | activateReserved _ hloan hbor _ _ _ _ _ hupd₁ hupd₂ =>
    have hnone₁ := llbc_update_scoped_none hbor hupd₁ hnone
    exact llbc_update_scoped_none_of_lookup hloan hupd₂ hnone hnone₁
  | endPointer _ hlook hupd =>
    exact llbc_update_scoped_none hlook hupd hnone
  | endLoc _ hlook _ _ hupd =>
    exact llbc_update_scoped_none hlook hupd hnone
  | sharedLoanToLoc _ hlook _ hupd =>
    exact llbc_update_scoped_none hlook hupd hnone
  | seq _ _ ih₁ ih₂ =>
    exact ih₂ (ih₁ hnone)
  | none => exact hnone

theorem llbc_evalRval_scoped_none {m : LeanDev.LLBC.LangMode} {Ω Ω' : LeanDev.LLBC.State}
    {rv : LeanDev.LLBC.Rval} {v : LeanDev.LLBC.Val} {sv : LeanDev.LLBC.ScopedVar}
    (heval : LeanDev.LLBC.EvalRval m Ω rv v Ω') (hnone : Ω (.scoped sv) = none) :
    Ω' (.scoped sv) = none := by
  cases heval with
  | op he => exact llbc_evalOp_scoped_none he hnone
  | mutBorrow _ _ hlook _ _ hupd _ => exact llbc_update_scoped_none hlook hupd hnone
  | sharedBorrow _ _ hlook _ _ hupd => exact llbc_update_scoped_none hlook hupd hnone
  | reservedBorrow _ _ hlook _ _ hupd => exact llbc_update_scoped_none hlook hupd hnone
  | pointer _ _ _ hlook _ hupd => exact llbc_update_scoped_none hlook hupd hnone
  | unOpNeg he => exact llbc_evalOp_scoped_none he hnone
  | unOpNot he => exact llbc_evalOp_scoped_none he hnone
  | binOpAdd he₀ he₁ => exact llbc_evalOp_scoped_none he₁ (llbc_evalOp_scoped_none he₀ hnone)
  | binOpSub he₀ he₁ => exact llbc_evalOp_scoped_none he₁ (llbc_evalOp_scoped_none he₀ hnone)
  | binOpMul he₀ he₁ => exact llbc_evalOp_scoped_none he₁ (llbc_evalOp_scoped_none he₀ hnone)
  | binOpLe he₀ he₁ => exact llbc_evalOp_scoped_none he₁ (llbc_evalOp_scoped_none he₀ hnone)
  | binOpEq he₀ he₁ => exact llbc_evalOp_scoped_none he₁ (llbc_evalOp_scoped_none he₀ hnone)

theorem llbc_dropVars_scoped_none {m : LeanDev.LLBC.LangMode} {Ω Ω' : LeanDev.LLBC.State}
    {xs : List (LeanDev.LLBC.Var × LeanDev.LLBC.Ty)}
    (hdrop : LeanDev.LLBC.DropVars m Ω xs Ω') {sv : LeanDev.LLBC.ScopedVar}
    (hnone : Ω (.scoped sv) = none) :
    Ω' (.scoped sv) = none := by
  induction hdrop with
  | nil => exact hnone
  | @cons Ω₀ Ω₁ Ω₂ x τ xs' h v_p u hres hlook hoverwrite hupd hfresh hrest hsize ih =>
    have hupd_none := llbc_update_scoped_none hlook hupd hnone
    have hset_none : (Ω₁.set (.unnamed u) v_p) (.scoped sv) = none := by
      have hne : (LeanDev.LLBC.Ident.scoped sv == LeanDev.LLBC.Ident.unnamed u) = false := rfl
      rw [LeanDev.LLBC.State.set_apply, hne]
      exact hupd_none
    have herase_none : ((Ω₁.set (.unnamed u) v_p).erase (.var x)) (.scoped sv) = none := by
      rw [LeanDev.LLBC.State.erase_apply]
      split
      · rfl
      · exact hset_none
    exact ih herase_none

theorem state_erase_var_scoped_none (Ω : LeanDev.LLBC.State) (x : LeanDev.LLBC.Var) :
    (Ω.erase (.var x)) (.scoped ⟨0, x⟩) = none := by
  rw [LeanDev.LLBC.State.erase_apply]
  have heq : (LeanDev.LLBC.Ident.scoped ⟨0, x⟩ == LeanDev.LLBC.Ident.var x) = true := by
    simp [LeanDev.LLBC.Ident.var]
  rw [heq]
  rfl

theorem llbc_dropVars_scoped_mem_none {m : LeanDev.LLBC.LangMode} {Ω Ω' : LeanDev.LLBC.State}
    {xs : List (LeanDev.LLBC.Var × LeanDev.LLBC.Ty)}
    (hdrop : LeanDev.LLBC.DropVars m Ω xs Ω') {x_target : LeanDev.LLBC.Var}
    (hx : x_target ∈ xs.map Prod.fst) :
    Ω' (.scoped ⟨0, x_target⟩) = none := by
  induction hdrop with
  | nil => cases hx
  | cons hres hlook hoverwrite hupd hfresh hrest hsize ih =>
    simp only [List.map_cons, List.mem_cons] at hx
    cases hx with
    | inl heq =>
      subst heq
      exact llbc_dropVars_scoped_none hrest (state_erase_var_scoped_none _ _)
    | inr hmem =>
      exact ih hmem

theorem llbc_passArgs_scoped_nonneg_none {m : LeanDev.LLBC.LangMode} {Ω Ω' : LeanDev.LLBC.State}
    {params : List (LeanDev.LLBC.Var × LeanDev.LLBC.Ty)} {ops : List LeanDev.LLBC.Operand}
    (hargs : LeanDev.LLBC.PassArgs m Ω params ops Ω')
    {f : Int} (hf : f ≥ 0) {x : LeanDev.LLBC.Var}
    (hnone : Ω (.scoped ⟨f, x⟩) = none) :
    Ω' (.scoped ⟨f, x⟩) = none := by
  induction hargs with
  | nil => exact hnone
  | cons hop hfresh hrest hsize ih =>
    rename_i Ω₀ Ω₁ Ω₂ x_hd τ xs op' ops' v
    have hop_none := llbc_evalOp_scoped_none hop hnone
    have hne : (LeanDev.LLBC.Ident.scoped ⟨f, x⟩ == LeanDev.LLBC.Ident.calleeVar x_hd) = false := by
      apply beq_false_of_ne
      intro h
      simp [LeanDev.LLBC.Ident.calleeVar] at h
      obtain ⟨hf1, _⟩ := h
      omega
    have hset_none : (Ω₁.set (.calleeVar x_hd) v) (.scoped ⟨f, x⟩) = none := by
      rw [LeanDev.LLBC.State.set_apply, hne]
      exact hop_none
    exact ih hset_none

theorem llbc_passArgs_callee_none {m : LeanDev.LLBC.LangMode} {Ω Ω' : LeanDev.LLBC.State}
    {params : List (LeanDev.LLBC.Var × LeanDev.LLBC.Ty)} {ops : List LeanDev.LLBC.Operand}
    (hargs : LeanDev.LLBC.PassArgs m Ω params ops Ω')
    {z : LeanDev.LLBC.Var} (hz : z ∉ params.map Prod.fst)
    (hnone : Ω (.scoped ⟨-1, z⟩) = none) :
    Ω' (.scoped ⟨-1, z⟩) = none := by
  induction hargs with
  | nil => exact hnone
  | cons hop hfresh hrest hsize ih =>
    rename_i Ω₀ Ω₁ Ω₂ x_hd τ xs op' ops' v
    simp only [List.map_cons, List.mem_cons, not_or] at hz
    obtain ⟨hne_z, hz_rest⟩ := hz
    have hop_none := llbc_evalOp_scoped_none hop hnone
    have hne : (LeanDev.LLBC.Ident.scoped ⟨-1, z⟩ == LeanDev.LLBC.Ident.calleeVar x_hd) = false := by
      apply beq_false_of_ne
      intro h
      simp [LeanDev.LLBC.Ident.calleeVar] at h
      exact hne_z h
    have hset_none : (Ω₁.set (.calleeVar x_hd) v) (.scoped ⟨-1, z⟩) = none := by
      rw [LeanDev.LLBC.State.set_apply, hne]
      exact hop_none
    exact ih hz_rest hset_none

theorem llbc_initVars_scoped_pos_none {Ω Ω' : LeanDev.LLBC.State}
    {xs : List (LeanDev.LLBC.Var × LeanDev.LLBC.Ty)}
    (hinit : LeanDev.LLBC.InitVars Ω xs Ω')
    {f : Int} (hf : f > 0) {x : LeanDev.LLBC.Var}
    (hnone : Ω (.scoped ⟨f, x⟩) = none) :
    Ω' (.scoped ⟨f, x⟩) = none := by
  induction hinit with
  | nil => exact hnone
  | cons hfresh hrest ih =>
    rename_i Ω₀ Ω₁ x_hd τ xs'
    have hne : (LeanDev.LLBC.Ident.scoped ⟨f, x⟩ == LeanDev.LLBC.Ident.var x_hd) = false := by
      apply beq_false_of_ne
      intro h
      simp [LeanDev.LLBC.Ident.var] at h
      obtain ⟨hf0, _⟩ := h
      omega
    have hset_none : (Ω₀.set (.var x_hd) (.bot τ)) (.scoped ⟨f, x⟩) = none := by
      rw [LeanDev.LLBC.State.set_apply, hne]
      exact hnone
    exact ih hset_none

theorem llbc_initVars_active_none {Ω Ω' : LeanDev.LLBC.State}
    {xs : List (LeanDev.LLBC.Var × LeanDev.LLBC.Ty)}
    (hinit : LeanDev.LLBC.InitVars Ω xs Ω')
    {x : LeanDev.LLBC.Var} (hx : x ∉ xs.map Prod.fst)
    (hnone : Ω (.scoped ⟨0, x⟩) = none) :
    Ω' (.scoped ⟨0, x⟩) = none := by
  induction hinit with
  | nil => exact hnone
  | cons hfresh hrest ih =>
    rename_i Ω₀ Ω₁ x_hd τ xs'
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    obtain ⟨hne_x, hx_rest⟩ := hx
    have hne : (LeanDev.LLBC.Ident.scoped ⟨0, x⟩ == LeanDev.LLBC.Ident.var x_hd) = false := by
      apply beq_false_of_ne
      intro h
      simp [LeanDev.LLBC.Ident.var] at h
      exact hne_x h
    have hset_none : (Ω₀.set (.var x_hd) (.bot τ)) (.scoped ⟨0, x⟩) = none := by
      rw [LeanDev.LLBC.State.set_apply, hne]
      exact hnone
    exact ih hx_rest hset_none

theorem llbc_popReturn_scoped_none {m : LeanDev.LLBC.LangMode} {Ω Ω' : LeanDev.LLBC.State}
    {retVar : LeanDev.LLBC.Var} {retTy : LeanDev.LLBC.Ty} {dest : LeanDev.LLBC.Place}
    (hpop : LeanDev.LLBC.PopReturn m Ω retVar retTy dest Ω')
    {f : Int} (hf : f ≥ 0) {x : LeanDev.LLBC.Var}
    (hnone : Ω (.scoped ⟨f + 1, x⟩) = none) :
    Ω' (.scoped ⟨f, x⟩) = none := by
  cases hpop with
  | mk hmove hres hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    have hmove_none := llbc_evalOp_scoped_none hmove hnone
    have herase_none : ∀ (Ω_mid : LeanDev.LLBC.State), Ω_mid (.scoped ⟨f + 1, x⟩) = none →
        (Ω_mid.erase (.var retVar)) (.scoped ⟨f + 1, x⟩) = none := by
      intro Ω_mid hmid
      have hne : (LeanDev.LLBC.Ident.scoped ⟨f + 1, x⟩ == LeanDev.LLBC.Ident.var retVar) = false := by
        apply beq_false_of_ne
        intro h
        simp [LeanDev.LLBC.Ident.var] at h
        obtain ⟨hf1, _⟩ := h
        omega
      rw [LeanDev.LLBC.State.erase_apply, hne]
      exact hmid
    have hpop_none : ∀ (Ω_mid : LeanDev.LLBC.State), Ω_mid (.scoped ⟨f + 1, x⟩) = none →
        (Ω_mid.popFrame) (.scoped ⟨f, x⟩) = none := by
      intro Ω_mid hmid
      have hshift := LeanDev.LLBC.State.shiftFrame_apply (-1) Ω_mid (.scoped ⟨f, x⟩)
      rw [hshift]
      have hsv : (LeanDev.LLBC.Ident.scoped ⟨f, x⟩).shiftFrame (- -1) = LeanDev.LLBC.Ident.scoped ⟨f + 1, x⟩ := by
        simp [LeanDev.LLBC.Ident.shiftFrame_scoped, LeanDev.LLBC.ScopedVar.shiftFrame]
      rw [hsv]
      exact hmid
    have hupd_none := llbc_update_scoped_none hlook hupd (hpop_none _ (herase_none _ hmove_none))
    have hne_u : ∀ u_id : LeanDev.LLBC.Unnamed, (LeanDev.LLBC.Ident.scoped ⟨f, x⟩ == LeanDev.LLBC.Ident.unnamed u_id) = false := fun _ => rfl
    rw [LeanDev.LLBC.State.set_apply, hne_u]
    exact hupd_none

theorem llbc_stepEvalStmt_nonneg_none {prog : LeanDev.LLBC.Prog} {n : Nat}
    {Ω : LeanDev.LLBC.State} {s : LeanDev.LLBC.Stmt} {res : LeanDev.LLBC.StepResult}
    (heval : LeanDev.LLBC.StepEvalStmt .llbc prog n Ω s res) :
    ∀ {r : LeanDev.LLBC.Outcome} {Ω' : LeanDev.LLBC.State},
      res = .done r Ω' → r ≠ .panic →
      ∀ {f : Int} (_hf : f ≥ 0) {x : LeanDev.LLBC.Var},
      Ω (.scoped ⟨f, x⟩) = none → Ω' (.scoped ⟨f, x⟩) = none := by
  induction heval with
  | zero => intro _ _ hres; cases hres
  | reorg hreorg _ ih =>
    intro r Ω' hres hr f hf x hnone
    exact ih hres hr hf (llbc_reorg_scoped_none hreorg hnone)
  | postReorg _ hreorg ih =>
    intro r Ω' hres hr f hf x hnone
    cases hres
    exact llbc_reorg_scoped_none hreorg (ih rfl hr hf hnone)
  | skip =>
    intro r Ω' hres _ f hf x hnone
    cases hres
    exact hnone
  | seqUnit heval₀ heval₁ ih₀ ih₁ =>
    intro r Ω' hres hr f hf x hnone
    have h1 := ih₀ rfl (by decide) hf hnone
    exact ih₁ hres hr hf h1
  | seqPropagate _ _ ih =>
    intro r Ω' hres hr f hf x hnone
    exact ih hres hr hf hnone
  | seqDiv => intro _ _ hres; cases hres
  | ifTrue hcond _ ih =>
    intro r Ω' hres hr f hf x hnone
    exact ih hres hr hf (llbc_evalOp_scoped_none hcond hnone)
  | ifFalse hcond _ ih =>
    intro r Ω' hres hr f hf x hnone
    exact ih hres hr hf (llbc_evalOp_scoped_none hcond hnone)
  | matchSum _ _ _ ih =>
    intro r Ω' hres hr f hf x hnone
    exact ih hres hr hf hnone
  | output =>
    intro r Ω' hres _ f hf x hnone
    cases hres
    exact hnone
  | assign heval_rv _ hlook _ hupd _ _ _ =>
    intro r Ω' hres _ f hf x hnone
    cases hres
    have h1 := llbc_evalRval_scoped_none heval_rv hnone
    have h2 := llbc_update_scoped_none hlook hupd h1
    have hne : ∀ u_id : LeanDev.LLBC.Unnamed, (LeanDev.LLBC.Ident.scoped ⟨f, x⟩ == LeanDev.LLBC.Ident.unnamed u_id) = false := fun _ => rfl
    rw [LeanDev.LLBC.State.set_apply, hne]
    exact h2
  | ret =>
    intro r Ω' hres _ f hf x hnone
    cases hres
    exact hnone
  | panic =>
    intro r Ω' hres hr _ _ _ _
    cases hres
    exact (hr rfl).elim
  | brk =>
    intro r Ω' hres _ f hf x hnone
    cases hres
    exact hnone
  | cont =>
    intro r Ω' hres _ f hf x hnone
    cases hres
    exact hnone
  | loopBreakInner _ ih =>
    intro r Ω' hres _ f hf x hnone
    cases hres
    exact ih rfl (by decide) hf hnone
  | loopBreakOuter _ ih =>
    intro r Ω' hres _ f hf x hnone
    cases hres
    exact ih rfl (fun h => by cases h) hf hnone
  | loopContinueInner heval₀ heval₁ ih₀ ih₁ =>
    intro r Ω' hres hr f hf x hnone
    have h1 := ih₀ rfl (by decide) hf hnone
    exact ih₁ hres hr hf h1
  | loopContinueOuter _ ih =>
    intro r Ω' hres _ f hf x hnone
    cases hres
    exact ih rfl (fun h => by cases h) hf hnone
  | loopPanic =>
    intro r Ω' hres hr _ _ _ _
    cases hres
    exact (hr rfl).elim
  | loopReturn _ ih =>
    intro r Ω' hres hr f hf x hnone
    exact ih hres hr hf hnone
  | loopDiv => intro _ _ hres; cases hres
  | callRet _ hargs hinit hbody hdrop hpop ih =>
    intro r Ω' hres _ f hf x hnone
    cases hres
    have h1 := llbc_passArgs_scoped_nonneg_none hargs hf hnone
    have hpush : ∀ (Ω_mid : LeanDev.LLBC.State), Ω_mid (.scoped ⟨f, x⟩) = none → (Ω_mid.pushFrame) (.scoped ⟨f + 1, x⟩) = none := by
      intro Ω_mid hmid
      have hshift := LeanDev.LLBC.State.shiftFrame_apply 1 Ω_mid (.scoped ⟨f + 1, x⟩)
      rw [hshift]
      have hsv : (LeanDev.LLBC.Ident.scoped ⟨f + 1, x⟩).shiftFrame (-1) = LeanDev.LLBC.Ident.scoped ⟨f, x⟩ := by
        simp [LeanDev.LLBC.Ident.shiftFrame_scoped, LeanDev.LLBC.ScopedVar.shiftFrame]
        omega
      rw [hsv]
      exact hmid
    have h2 := llbc_initVars_scoped_pos_none hinit (by omega) (hpush _ h1)
    have h3 := ih rfl (by decide) (by omega) h2
    have h4 := llbc_dropVars_scoped_none hdrop h3
    exact llbc_popReturn_scoped_none hpop hf h4
  | callPanic =>
    intro r Ω' hres hr _ _ _ _
    cases hres
    exact (hr rfl).elim
  | callDiv => intro _ _ hres; cases hres

theorem llbc_stepEvalStmt_done_nonneg_none {prog : LeanDev.LLBC.Prog} {n : Nat}
    {Ω Ω' : LeanDev.LLBC.State} {s : LeanDev.LLBC.Stmt} {r : LeanDev.LLBC.Outcome}
    (heval : LeanDev.LLBC.StepEvalStmt .llbc prog n Ω s (.done r Ω'))
    (hr : r ≠ .panic)
    {f : Int} (hf : f ≥ 0) {x : LeanDev.LLBC.Var}
    (hnone : Ω (.scoped ⟨f, x⟩) = none) :
    Ω' (.scoped ⟨f, x⟩) = none :=
  llbc_stepEvalStmt_nonneg_none heval rfl hr hf hnone

end LeanDev.LLBCSharp

namespace LeanDev

/-- Bind a list of `(Var, Ty)` variables to `.bot τ` in a concrete `LLBC` state `Ω`. -/
def LLBC.State.bindBotVars (Ω : LLBC.State) : List (LLBC.Var × LLBC.Ty) → LLBC.State
  | [] => Ω
  | (x, τ) :: rest => (Ω.set (.var x) (.bot τ)).bindBotVars rest

/-- Canonical concrete initial `LLBC` state for a parameterless function `fd`:
    binds all local variables in `fd.locals` and `fd.retVar` to `.bot`. -/
def LLBC.FunDecl.initState (fd : LLBC.FunDecl) : LLBC.State :=
  (LLBC.State.empty.bindBotVars fd.locals).set (.var fd.retVar) (.bot fd.retTy)

theorem toSymbolicState_bindBotVars (Ω : LLBC.State) (vars : List (LLBC.Var × LLBC.Ty)) :
    LLBCSharp.toSymbolicState (Ω.bindBotVars vars) =
      (LLBCSharp.toSymbolicState Ω).bindBotVars (vars.map (fun (x, τ) => (x, LLBCSharp.toSymbolicTy τ))) := by
  induction vars generalizing Ω with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨x, τ⟩
    simp only [LLBC.State.bindBotVars, List.map_cons, LLBCSharp.State.bindBotVars]
    rw [ih (Ω.set (.var x) (.bot τ))]
    rw [LLBCSharp.toSymbolicState_set]
    rfl

theorem isLLBC_set_bot {Ω : LLBC.State} (hΩ : Ω.isLLBC) (id : LLBC.Ident) (τ : LLBC.Ty) :
    (Ω.set id (.bot τ)).isLLBC := by
  intro id' v h
  simp only [LLBC.State.set_apply] at h
  split at h
  · cases h; rfl
  · exact hΩ id' v h

theorem isLLBC_bindBotVars {Ω : LLBC.State} (hΩ : Ω.isLLBC) (vars : List (LLBC.Var × LLBC.Ty)) :
    (Ω.bindBotVars vars).isLLBC := by
  induction vars generalizing Ω with
  | nil => exact hΩ
  | cons hd tl ih =>
    rcases hd with ⟨x, τ⟩
    exact ih (isLLBC_set_bot hΩ (.var x) τ)

theorem LLBC.FunDecl.initState_isLLBC (fd : LLBC.FunDecl) : fd.initState.isLLBC := by
  have hempty : LLBC.State.empty.isLLBC := fun _ _ h => by simp [LLBC.State.empty] at h
  exact isLLBC_set_bot (isLLBC_bindBotVars hempty fd.locals) (.var fd.retVar) fd.retTy

theorem isHLPL_set_bot {Ω : LLBC.State} (hΩ : Ω.isHLPL) (id : LLBC.Ident) (τ : LLBC.Ty) :
    (Ω.set id (.bot τ)).isHLPL := by
  intro id' v h
  simp only [LLBC.State.set_apply] at h
  split at h
  · cases h; rfl
  · exact hΩ id' v h

theorem isHLPL_bindBotVars {Ω : LLBC.State} (hΩ : Ω.isHLPL) (vars : List (LLBC.Var × LLBC.Ty)) :
    (Ω.bindBotVars vars).isHLPL := by
  induction vars generalizing Ω with
  | nil => exact hΩ
  | cons hd tl ih =>
    rcases hd with ⟨x, τ⟩
    exact ih (isHLPL_set_bot hΩ (.var x) τ)

theorem LLBC.FunDecl.initState_isHLPL (fd : LLBC.FunDecl) : fd.initState.isHLPL := by
  have hempty : LLBC.State.empty.isHLPL := fun _ _ h => by simp [LLBC.State.empty] at h
  exact isHLPL_set_bot (isHLPL_bindBotVars hempty fd.locals) (.var fd.retVar) fd.retTy

theorem isSingleFrame_bindBotVars {Ω : LLBC.State} (hΩ : Ω.isSingleFrame) (vars : List (LLBC.Var × LLBC.Ty)) :
    (Ω.bindBotVars vars).isSingleFrame := by
  induction vars generalizing Ω with
  | nil => exact hΩ
  | cons hd tl ih =>
    rcases hd with ⟨x, τ⟩
    exact ih (LLBCSharp.isSingleFrame.set_var hΩ x (.bot τ))

theorem LLBC.FunDecl.initState_isSingleFrame (fd : LLBC.FunDecl) : fd.initState.isSingleFrame := by
  have hempty : LLBC.State.empty.isSingleFrame := fun _ _ _ => by simp [LLBC.State.empty]
  exact LLBCSharp.isSingleFrame.set_var (isSingleFrame_bindBotVars hempty fd.locals) fd.retVar (.bot fd.retTy)

theorem LLBC.FunDecl.toSymbolicState_initState {fd : LLBC.FunDecl} (hparams : fd.params = []) :
    LLBCSharp.toSymbolicState fd.initState = (LLBCSharp.toSymbolicFunDecl fd).initSymState [] [] := by
  have hparams_sym : (LLBCSharp.toSymbolicFunDecl fd).params = [] := by
    simp [LLBCSharp.toSymbolicFunDecl, hparams]
  apply LLBCSharp.State.ext
  · intro id
    simp only [initState, LLBCSharp.FunDecl.initSymState, hparams_sym]
    change (LLBCSharp.toSymbolicState ((LLBC.State.empty.bindBotVars fd.locals).set (.var fd.retVar) (.bot fd.retTy))) id =
      ((((LLBCSharp.State.empty.bindVars []).bindBotVars (LLBCSharp.toSymbolicFunDecl fd).locals).set
        (.var (LLBCSharp.toSymbolicFunDecl fd).retVar) (.bot (LLBCSharp.toSymbolicTy fd.retTy))).pushAbsList []).get? id
    simp only [LLBCSharp.State.bindVars, LLBCSharp.State.pushAbsList]
    rw [LLBCSharp.toSymbolicState_set, toSymbolicState_bindBotVars, LLBCSharp.toSymbolicState_empty]
    rfl
  · simp only [initState, LLBCSharp.toSymbolicState_abs, LLBCSharp.FunDecl.initSymState_abs]

theorem LLBC.FunDecl.toSymbolicEnvState_initState {fd : LLBC.FunDecl} (hparams : fd.params = [])
    (ρ : LLBCSharp.HLLCEnv := []) :
    LLBCSharp.toSymbolicEnvState fd.initState ρ =
      LLBCSharp.EnvState.ofState ((LLBCSharp.toSymbolicFunDecl fd).initSymState [] []) ρ := by
  simp [LLBCSharp.toSymbolicEnvState, LLBCSharp.EnvState.ofState, fd.toSymbolicState_initState hparams]

theorem LLBCSharp.StackRel.initState {fd : LLBC.FunDecl} (hparams : fd.params = []) :
    LLBCSharp.StackRel 0 LLBCSharp.φ_top fd.initState ((LLBCSharp.toSymbolicFunDecl fd).initSymState [] []) := by
  rw [← fd.toSymbolicState_initState hparams]
  exact LLBCSharp.StackRel.top fd.initState fd.initState_isLLBC fd.initState_isSingleFrame

theorem LLBCSharp.StackRelEnv.initState {fd : LLBC.FunDecl} (hparams : fd.params = [])
    (ρ : LLBCSharp.HLLCEnv := []) :
    LLBCSharp.StackRelEnv 0 LLBCSharp.φ_top fd.initState
      (LLBCSharp.EnvState.ofState ((LLBCSharp.toSymbolicFunDecl fd).initSymState [] []) ρ) :=
  LLBCSharp.StackRel.initState hparams

end LeanDev
