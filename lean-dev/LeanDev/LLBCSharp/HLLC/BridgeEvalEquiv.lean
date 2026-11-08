import LeanDev.LLBCSharp.HLLC.SimulationHLLCHelpers

/-!
# Algebraic, Substitution, and Continuation Congruence Metatheory for `EvalEquiv`

This module provides:
1. Determinism-across-fuel helpers for `HLLC.StepEval` and constructors for `EvalEquiv`.
2. Beta / `letIn` / `letTuple` / `bindValSyms` reduction bridges under `Expr.substMany`.
3. Structural congruences for `EvalEquiv`.
4. `ClosureSemWF`, `AppOnlySim` closure equivalence composition, and `StateRelEnv.envEquiv`
   continuation congruence theorems.
-/

namespace LeanDev.LLBCSharp

/-! ## 1. Fuel-Independent Determinism & Basic `EvalEquiv` Builders -/

theorem stepEval_det_nondiv {prog : HLLC.Prog} {m₁ m₂ : Nat} {e : HLLC.Expr}
    {r₁ r₂ : HLLC.Result} (h₁ : HLLC.StepEval prog m₁ e r₁) (h₂ : HLLC.StepEval prog m₂ e r₂)
    (hne₁ : r₁ ≠ .div) (hne₂ : r₂ ≠ .div) : r₁ = r₂ := by
  have hm₁ := HLLC.StepEval.mono_fuel (Nat.le_max_left m₁ m₂) h₁ hne₁
  have hm₂ := HLLC.StepEval.mono_fuel (Nat.le_max_right m₁ m₂) h₂ hne₂
  exact HLLC.StepEval.deterministic hm₁ hm₂

theorem EvalEquiv.of_stepEval_val {prog : HLLC.Prog} {m₁ m₂ : Nat} {e₁ e₂ : HLLC.Expr}
    {v₁ v₂ : HLLC.Val}
    (h₁ : HLLC.StepEval prog m₁ e₁ (.val v₁))
    (h₂ : HLLC.StepEval prog m₂ e₂ (.val v₂))
    (hrel : HLLCValEquiv v₁ v₂) :
    EvalEquiv prog e₁ e₂ := by
  refine ⟨fun m res hne hev => ?_, fun m res hne hev => ?_⟩
  · have heq := stepEval_det_nondiv hev h₁ hne nofun
    subst heq
    exact ⟨m₂, .val v₂, h₂, .val hrel⟩
  · have heq := stepEval_det_nondiv hev h₂ hne nofun
    subst heq
    exact ⟨m₁, .val v₁, h₁, .val hrel⟩

theorem EvalEquiv.of_stepEval_eq {prog : HLLC.Prog} {m₁ m₂ : Nat} {e₁ e₂ : HLLC.Expr}
    {res : HLLC.Result} (hne : res ≠ .div)
    (h₁ : HLLC.StepEval prog m₁ e₁ res)
    (h₂ : HLLC.StepEval prog m₂ e₂ res) :
    EvalEquiv prog e₁ e₂ := by
  refine ⟨fun m r hne_r hev => ?_, fun m r hne_r hev => ?_⟩
  · have heq := stepEval_det_nondiv hev h₁ hne_r hne
    cases heq
    exact ⟨m₂, _, h₂, .refl hne⟩
  · have heq := stepEval_det_nondiv hev h₂ hne_r hne
    cases heq
    exact ⟨m₁, _, h₁, .refl hne⟩

theorem EvalEquiv.letIn_of_stepEval_val {prog : HLLC.Prog} {m₀ : Nat}
    {x : Var} {e₁ k : HLLC.Expr} {hv : HLLC.Val}
    (he₁ : HLLC.StepEval prog m₀ e₁ (.val hv)) :
    EvalEquiv prog (.letIn x e₁ k) (k.subst x hv) := by
  refine ⟨fun m res hne hev => ?_, fun m res hne hev => ?_⟩
  · cases hev with
    | zero => exact False.elim (hne rfl)
    | letVal he₁' he₂ =>
      have heq := stepEval_det_nondiv he₁' he₁ nofun nofun
      injection heq with hv_eq; subst hv_eq
      exact ⟨_, res, he₂, .refl hne⟩
    | letAbort he₁' habort =>
      have hne_ab : _ ≠ HLLC.Result.div := hne
      have heq := stepEval_det_nondiv he₁' he₁ hne_ab nofun
      subst heq; cases habort
  · have hM₁ := HLLC.StepEval.mono_fuel (Nat.le_add_right m₀ (m + 1)) he₁ nofun
    have hM₂ := HLLC.StepEval.mono_fuel (by omega : m ≤ m₀ + m + 1) hev hne
    have hM₁' : HLLC.StepEval prog ((m₀ + m) + 1) e₁ (.val hv) := by
      simpa [Nat.add_assoc] using hM₁
    have hM₂' : HLLC.StepEval prog ((m₀ + m) + 1) (k.subst x hv) res := by
      simpa [Nat.add_assoc] using hM₂
    exact ⟨(m₀ + m) + 1, res, .letVal hM₁' hM₂', .refl hne⟩

theorem EvalEquiv.substMany_letIn_of_stepEval_val {prog : HLLC.Prog} {m₀ : Nat}
    {x : Var} {e₁ k : HLLC.Expr} {ρ : HLLCEnv} {hv : HLLC.Val}
    (he₁ : HLLC.StepEval prog m₀ (e₁.substMany ρ) (.val hv)) :
    EvalEquiv prog ((HLLC.Expr.letIn x e₁ k).substMany ρ) (k.substMany (ρ.set x hv)) := by
  rw [Expr.substMany_letIn, ← Expr.subst_substMany_erase]
  exact EvalEquiv.letIn_of_stepEval_val he₁

theorem EvalEquiv.substMany_letIn_of_evalPure (prog : HLLC.Prog)
    {x : Var} {e₁ k : HLLC.Expr} {ρ : HLLCEnv} {hv : HLLC.Val}
    (he₁ : EvalPureHLLC (e₁.substMany ρ) (some hv)) :
    EvalEquiv prog ((HLLC.Expr.letIn x e₁ k).substMany ρ) (k.substMany (ρ.set x hv)) := by
  cases he₁ with
  | val hev => exact EvalEquiv.substMany_letIn_of_stepEval_val hev.prog_weaken_empty

/-! ## 2. Structural Congruences for `EvalEquiv` -/

private theorem stepEval_ite_fwd {prog : HLLC.Prog} {ec ec' et et' ee ee' : HLLC.Expr}
    (hc : EvalEquiv prog ec ec') (ht : EvalEquiv prog et et') (he : EvalEquiv prog ee ee')
    {m : Nat} {res : HLLC.Result} (hne : res ≠ .div)
    (hev : HLLC.StepEval prog m (.ite ec et ee) res) :
    ∃ m' res', HLLC.StepEval prog m' (.ite ec' et' ee') res' ∧ HLLCResultEquiv res res' := by
  cases hev with
  | zero => exact False.elim (hne rfl)
  | iteTrue hc₀ ht₀ =>
    obtain ⟨mc, rc, hc', hrc⟩ := hc.1 _ _ (HLLC.Result.val_ne_div _) hc₀
    cases hrc with | val hvc =>
    cases hvc with | lit _ =>
    obtain ⟨mt, rt, ht', hrt⟩ := ht.1 _ _ hne ht₀
    refine ⟨max mc mt + 1, rt, .iteTrue ?_ ?_, hrt⟩
    · exact HLLC.StepEval.mono_fuel (by omega) hc' nofun
    · exact HLLC.StepEval.mono_fuel (by omega) ht' hrt.ne_div_right
  | iteFalse hc₀ he₀ =>
    obtain ⟨mc, rc, hc', hrc⟩ := hc.1 _ _ (HLLC.Result.val_ne_div _) hc₀
    cases hrc with | val hvc =>
    cases hvc with | lit _ =>
    obtain ⟨me, re, he', hre⟩ := he.1 _ _ hne he₀
    refine ⟨max mc me + 1, re, .iteFalse ?_ ?_, hre⟩
    · exact HLLC.StepEval.mono_fuel (by omega) hc' nofun
    · exact HLLC.StepEval.mono_fuel (by omega) he' hre.ne_div_right
  | iteAbort hc₀ habort =>
    obtain ⟨mc, rc, hc', hrc⟩ := hc.1 _ _ hne hc₀
    cases hrc with
    | val _ => cases habort
    | panic => exact ⟨mc + 1, .panic, .iteAbort (HLLC.StepEval.mono_fuel (by omega) hc' nofun) trivial, .panic⟩

theorem EvalEquiv.ite_congr {prog : HLLC.Prog} {ec ec' et et' ee ee' : HLLC.Expr}
    (hc : EvalEquiv prog ec ec') (ht : EvalEquiv prog et et') (he : EvalEquiv prog ee ee') :
    EvalEquiv prog (.ite ec et ee) (.ite ec' et' ee') :=
  ⟨fun _ _ hne hev => stepEval_ite_fwd hc ht he hne hev,
   fun _ _ hne hev => by
     obtain ⟨m', r', h', hrel⟩ := stepEval_ite_fwd hc.symm ht.symm he.symm hne hev
     exact ⟨m', r', h', hrel.symm⟩⟩

private theorem stepEval_pair_fwd {prog : HLLC.Prog} {a a' b b' : HLLC.Expr}
    (ha : EvalEquiv prog a a') (hb : EvalEquiv prog b b')
    {m : Nat} {res : HLLC.Result} (hne : res ≠ .div)
    (hev : HLLC.StepEval prog m (.pair a b) res) :
    ∃ m' res', HLLC.StepEval prog m' (.pair a' b') res' ∧ HLLCResultEquiv res res' := by
  cases hev with
  | zero => exact False.elim (hne rfl)
  | pairVal ha₀ hb₀ =>
    obtain ⟨ma, ra, ha', hra⟩ := ha.1 _ _ (HLLC.Result.val_ne_div _) ha₀
    obtain ⟨mb, rb, hb', hrb⟩ := hb.1 _ _ (HLLC.Result.val_ne_div _) hb₀
    cases hra with | val hva =>
    cases hrb with | val hvb =>
    exact ⟨max ma mb + 1, .val (.pair _ _),
      .pairVal (HLLC.StepEval.mono_fuel (by omega) ha' nofun)
        (HLLC.StepEval.mono_fuel (by omega) hb' nofun),
      .val (.pair hva hvb)⟩
  | pairAbortLeft ha₀ habort =>
    obtain ⟨ma, ra, ha', hra⟩ := ha.1 _ _ hne ha₀
    cases hra with
    | val _ => cases habort
    | panic => exact ⟨ma + 1, .panic, .pairAbortLeft (HLLC.StepEval.mono_fuel (by omega) ha' nofun) trivial, .panic⟩
  | pairAbortRight ha₀ hb₀ habort =>
    obtain ⟨ma, ra, ha', hra⟩ := ha.1 _ _ (HLLC.Result.val_ne_div _) ha₀
    obtain ⟨mb, rb, hb', hrb⟩ := hb.1 _ _ hne hb₀
    cases hra with | val _ =>
    cases hrb with
    | val _ => cases habort
    | panic =>
      exact ⟨max ma mb + 1, .panic,
        .pairAbortRight (HLLC.StepEval.mono_fuel (by omega) ha' nofun)
          (HLLC.StepEval.mono_fuel (by omega) hb' nofun) trivial,
        .panic⟩

theorem EvalEquiv.pair_congr {prog : HLLC.Prog} {a a' b b' : HLLC.Expr}
    (ha : EvalEquiv prog a a') (hb : EvalEquiv prog b b') :
    EvalEquiv prog (.pair a b) (.pair a' b') :=
  ⟨fun _ _ hne hev => stepEval_pair_fwd ha hb hne hev,
   fun _ _ hne hev => by
     obtain ⟨m', r', h', hrel⟩ := stepEval_pair_fwd ha.symm hb.symm hne hev
     exact ⟨m', r', h', hrel.symm⟩⟩

private theorem stepEval_fst_fwd {prog : HLLC.Prog} {e e' : HLLC.Expr}
    (he : EvalEquiv prog e e') {m : Nat} {res : HLLC.Result} (hne : res ≠ .div)
    (hev : HLLC.StepEval prog m (.fst e) res) :
    ∃ m' res', HLLC.StepEval prog m' (.fst e') res' ∧ HLLCResultEquiv res res' := by
  cases hev with
  | zero => exact False.elim (hne rfl)
  | fstVal he₀ =>
    obtain ⟨me, re, he', hre⟩ := he.1 _ _ (HLLC.Result.val_ne_div _) he₀
    cases hre with | val hv =>
    cases hv with | pair h₀ _ =>
    exact ⟨me + 1, .val _, .fstVal (HLLC.StepEval.mono_fuel (by omega) he' nofun), .val h₀⟩
  | fstAbort he₀ habort =>
    obtain ⟨me, re, he', hre⟩ := he.1 _ _ hne he₀
    cases hre with
    | val _ => cases habort
    | panic => exact ⟨me + 1, .panic, .fstAbort (HLLC.StepEval.mono_fuel (by omega) he' nofun) trivial, .panic⟩

theorem EvalEquiv.fst_congr {prog : HLLC.Prog} {e e' : HLLC.Expr} (he : EvalEquiv prog e e') :
    EvalEquiv prog (.fst e) (.fst e') :=
  ⟨fun _ _ hne hev => stepEval_fst_fwd he hne hev,
   fun _ _ hne hev => by obtain ⟨m', r', h', hr⟩ := stepEval_fst_fwd he.symm hne hev; exact ⟨m', r', h', hr.symm⟩⟩

private theorem stepEval_snd_fwd {prog : HLLC.Prog} {e e' : HLLC.Expr}
    (he : EvalEquiv prog e e') {m : Nat} {res : HLLC.Result} (hne : res ≠ .div)
    (hev : HLLC.StepEval prog m (.snd e) res) :
    ∃ m' res', HLLC.StepEval prog m' (.snd e') res' ∧ HLLCResultEquiv res res' := by
  cases hev with
  | zero => exact False.elim (hne rfl)
  | sndVal he₀ =>
    obtain ⟨me, re, he', hre⟩ := he.1 _ _ (HLLC.Result.val_ne_div _) he₀
    cases hre with | val hv =>
    cases hv with | pair _ h₁ =>
    exact ⟨me + 1, .val _, .sndVal (HLLC.StepEval.mono_fuel (by omega) he' nofun), .val h₁⟩
  | sndAbort he₀ habort =>
    obtain ⟨me, re, he', hre⟩ := he.1 _ _ hne he₀
    cases hre with
    | val _ => cases habort
    | panic => exact ⟨me + 1, .panic, .sndAbort (HLLC.StepEval.mono_fuel (by omega) he' nofun) trivial, .panic⟩

theorem EvalEquiv.snd_congr {prog : HLLC.Prog} {e e' : HLLC.Expr} (he : EvalEquiv prog e e') :
    EvalEquiv prog (.snd e) (.snd e') :=
  ⟨fun _ _ hne hev => stepEval_snd_fwd he hne hev,
   fun _ _ hne hev => by obtain ⟨m', r', h', hr⟩ := stepEval_snd_fwd he.symm hne hev; exact ⟨m', r', h', hr.symm⟩⟩

private theorem stepEval_inl_fwd {prog : HLLC.Prog} {e e' : HLLC.Expr}
    (he : EvalEquiv prog e e') {m : Nat} {res : HLLC.Result} (hne : res ≠ .div)
    (hev : HLLC.StepEval prog m (.inl e) res) :
    ∃ m' res', HLLC.StepEval prog m' (.inl e') res' ∧ HLLCResultEquiv res res' := by
  cases hev with
  | zero => exact False.elim (hne rfl)
  | inlVal he₀ =>
    obtain ⟨me, re, he', hre⟩ := he.1 _ _ (HLLC.Result.val_ne_div _) he₀
    cases hre with | val hv =>
    exact ⟨me + 1, .val _, .inlVal (HLLC.StepEval.mono_fuel (by omega) he' nofun), .val (.inl hv)⟩
  | inlAbort he₀ habort =>
    obtain ⟨me, re, he', hre⟩ := he.1 _ _ hne he₀
    cases hre with
    | val _ => cases habort
    | panic => exact ⟨me + 1, .panic, .inlAbort (HLLC.StepEval.mono_fuel (by omega) he' nofun) trivial, .panic⟩

theorem EvalEquiv.inl_congr {prog : HLLC.Prog} {e e' : HLLC.Expr} (he : EvalEquiv prog e e') :
    EvalEquiv prog (.inl e) (.inl e') :=
  ⟨fun _ _ hne hev => stepEval_inl_fwd he hne hev,
   fun _ _ hne hev => by obtain ⟨m', r', h', hr⟩ := stepEval_inl_fwd he.symm hne hev; exact ⟨m', r', h', hr.symm⟩⟩

private theorem stepEval_inr_fwd {prog : HLLC.Prog} {e e' : HLLC.Expr}
    (he : EvalEquiv prog e e') {m : Nat} {res : HLLC.Result} (hne : res ≠ .div)
    (hev : HLLC.StepEval prog m (.inr e) res) :
    ∃ m' res', HLLC.StepEval prog m' (.inr e') res' ∧ HLLCResultEquiv res res' := by
  cases hev with
  | zero => exact False.elim (hne rfl)
  | inrVal he₀ =>
    obtain ⟨me, re, he', hre⟩ := he.1 _ _ (HLLC.Result.val_ne_div _) he₀
    cases hre with | val hv =>
    exact ⟨me + 1, .val _, .inrVal (HLLC.StepEval.mono_fuel (by omega) he' nofun), .val (.inr hv)⟩
  | inrAbort he₀ habort =>
    obtain ⟨me, re, he', hre⟩ := he.1 _ _ hne he₀
    cases hre with
    | val _ => cases habort
    | panic => exact ⟨me + 1, .panic, .inrAbort (HLLC.StepEval.mono_fuel (by omega) he' nofun) trivial, .panic⟩

theorem EvalEquiv.inr_congr {prog : HLLC.Prog} {e e' : HLLC.Expr} (he : EvalEquiv prog e e') :
    EvalEquiv prog (.inr e) (.inr e') :=
  ⟨fun _ _ hne hev => stepEval_inr_fwd he hne hev,
   fun _ _ hne hev => by obtain ⟨m', r', h', hr⟩ := stepEval_inr_fwd he.symm hne hev; exact ⟨m', r', h', hr.symm⟩⟩

theorem EvalEquiv.letIn_congr_eq {prog : HLLC.Prog} {x : Var} {e₁ k k' : HLLC.Expr}
    (hk : ∀ hv, EvalEquiv prog (k.subst x hv) (k'.subst x hv)) :
    EvalEquiv prog (.letIn x e₁ k) (.letIn x e₁ k') := by
  refine ⟨fun m res hne hev => ?_, fun m res hne hev => ?_⟩
  · cases hev with
    | zero => exact False.elim (hne rfl)
    | @letVal n _ _ _ _ _ he₁ he₂ =>
      obtain ⟨m₂, res₂, he₂', hrel⟩ := (hk _).1 _ _ hne he₂
      exact ⟨max (n + 1) m₂ + 1, res₂,
        .letVal (HLLC.StepEval.mono_fuel (by omega) he₁ nofun)
          (HLLC.StepEval.mono_fuel (by omega) he₂' hrel.ne_div_right), hrel⟩
    | letAbort he₁ habort =>
      exact ⟨_, res, .letAbort he₁ habort, .refl hne⟩
  · cases hev with
    | zero => exact False.elim (hne rfl)
    | @letVal n _ _ _ _ _ he₁ he₂' =>
      obtain ⟨m₁, res₁, he₂, hrel⟩ := (hk _).2 _ _ hne he₂'
      exact ⟨max (n + 1) m₁ + 1, res₁,
        .letVal (HLLC.StepEval.mono_fuel (by omega) he₁ nofun)
          (HLLC.StepEval.mono_fuel (by omega) he₂ hrel.ne_div_left), hrel⟩
    | letAbort he₁ habort =>
      exact ⟨_, res, .letAbort he₁ habort, .refl hne⟩

theorem EvalEquiv.letIn_congr_noLam {prog : HLLC.Prog} {x : Var} {e₁ e₁' k k' : HLLC.Expr}
    (he₁ : EvalEquiv prog e₁ e₁')
    (hnolam : ∀ m v, HLLC.StepEval prog m e₁ (.val v) → hllcValHasNoLam v = Bool.true)
    (hk : ∀ hv, EvalEquiv prog (k.subst x hv) (k'.subst x hv)) :
    EvalEquiv prog (.letIn x e₁ k) (.letIn x e₁' k') := by
  refine (EvalEquiv.letIn_congr_eq hk).trans ⟨fun m res hne hev => ?_, fun m res hne hev => ?_⟩
  · cases hev with
    | zero => exact False.elim (hne rfl)
    | @letVal n _ _ _ _ _ h₁ h₂ =>
      obtain ⟨m₁', r₁', h₁', hr₁⟩ := he₁.1 _ _ (HLLC.Result.val_ne_div _) h₁
      cases hr₁ with | val hv_eq =>
      have heq := hv_eq.eq_of_hasNoLam (hnolam _ _ h₁)
      subst heq
      exact ⟨max m₁' (n + 1) + 1, res,
        .letVal (HLLC.StepEval.mono_fuel (by omega) h₁' nofun)
          (HLLC.StepEval.mono_fuel (by omega) h₂ hne), .refl hne⟩
    | letAbort h₁ habort =>
      obtain ⟨m₁', r₁', h₁', hr₁⟩ := he₁.1 _ _ hne h₁
      cases hr₁ with
      | val _ => cases habort
      | panic => exact ⟨m₁' + 1, .panic, .letAbort (HLLC.StepEval.mono_fuel (by omega) h₁' nofun) trivial, .panic⟩
  · cases hev with
    | zero => exact False.elim (hne rfl)
    | @letVal n _ _ _ _ _ h₁' h₂' =>
      obtain ⟨m₁, r₁, h₁, hr₁⟩ := he₁.2 _ _ (HLLC.Result.val_ne_div _) h₁'
      cases hr₁ with | val hv_eq =>
      have heq := hv_eq.eq_of_hasNoLam (hnolam _ _ h₁)
      subst heq
      exact ⟨max m₁ (n + 1) + 1, res,
        .letVal (HLLC.StepEval.mono_fuel (by omega) h₁ nofun)
          (HLLC.StepEval.mono_fuel (by omega) h₂' hne), .refl hne⟩
    | letAbort h₁' habort =>
      obtain ⟨m₁, r₁, h₁, hr₁⟩ := he₁.2 _ _ hne h₁'
      cases hr₁ with
      | val _ => cases habort
      | panic => exact ⟨m₁ + 1, .panic, .letAbort (HLLC.StepEval.mono_fuel (by omega) h₁ nofun) trivial, .panic⟩

theorem EvalEquiv.matchSum_congr_eq {prog : HLLC.Prog} {e : HLLC.Expr}
    {x₀ : Var} {e₀ e₀' : HLLC.Expr} {x₁ : Var} {e₁ e₁' : HLLC.Expr}
    (h₀ : ∀ hv, EvalEquiv prog (e₀.subst x₀ hv) (e₀'.subst x₀ hv))
    (h₁ : ∀ hv, EvalEquiv prog (e₁.subst x₁ hv) (e₁'.subst x₁ hv)) :
    EvalEquiv prog (.matchSum e x₀ e₀ x₁ e₁) (.matchSum e x₀ e₀' x₁ e₁') := by
  refine ⟨fun m res hne hev => ?_, fun m res hne hev => ?_⟩
  · cases hev with
    | zero => exact False.elim (hne rfl)
    | @matchInl n _ _ _ _ _ _ _ he hb =>
      obtain ⟨mb, rb, hb', hrb⟩ := (h₀ _).1 _ _ hne hb
      exact ⟨max (n + 1) mb + 1, rb,
        .matchInl (HLLC.StepEval.mono_fuel (by omega) he nofun)
          (HLLC.StepEval.mono_fuel (by omega) hb' hrb.ne_div_right), hrb⟩
    | @matchInr n _ _ _ _ _ _ _ he hb =>
      obtain ⟨mb, rb, hb', hrb⟩ := (h₁ _).1 _ _ hne hb
      exact ⟨max (n + 1) mb + 1, rb,
        .matchInr (HLLC.StepEval.mono_fuel (by omega) he nofun)
          (HLLC.StepEval.mono_fuel (by omega) hb' hrb.ne_div_right), hrb⟩
    | matchAbort he habort => exact ⟨_, res, .matchAbort he habort, .refl hne⟩
  · cases hev with
    | zero => exact False.elim (hne rfl)
    | @matchInl n _ _ _ _ _ _ _ he hb' =>
      obtain ⟨mb, rb, hb, hrb⟩ := (h₀ _).2 _ _ hne hb'
      exact ⟨max (n + 1) mb + 1, rb,
        .matchInl (HLLC.StepEval.mono_fuel (by omega) he nofun)
          (HLLC.StepEval.mono_fuel (by omega) hb hrb.ne_div_left), hrb⟩
    | @matchInr n _ _ _ _ _ _ _ he hb' =>
      obtain ⟨mb, rb, hb, hrb⟩ := (h₁ _).2 _ _ hne hb'
      exact ⟨max (n + 1) mb + 1, rb,
        .matchInr (HLLC.StepEval.mono_fuel (by omega) he nofun)
          (HLLC.StepEval.mono_fuel (by omega) hb hrb.ne_div_left), hrb⟩
    | matchAbort he habort => exact ⟨_, res, .matchAbort he habort, .refl hne⟩

private theorem stepEval_unop_fwd {prog : HLLC.Prog} {op : LeanDev.LLBC.UnOp} {e e' : HLLC.Expr}
    (he : EvalEquiv prog e e') {m : Nat} {res : HLLC.Result} (hne : res ≠ .div)
    (hev : HLLC.StepEval prog m (.unop op e) res) :
    ∃ m' res', HLLC.StepEval prog m' (.unop op e') res' ∧ HLLCResultEquiv res res' := by
  cases hev with
  | zero => exact False.elim (hne rfl)
  | @unopVal _ _ _ v _ he₀ hop =>
    obtain ⟨me, re, he', hre⟩ := he.1 _ _ (HLLC.Result.val_ne_div _) he₀
    cases hre with | @val _ v₂ hv =>
    have heq : v = v₂ := by
      cases op <;> cases hv <;> simp [HLLC.evalUnOp] at hop <;> rfl
    subst heq
    exact ⟨me + 1, .val _, .unopVal (HLLC.StepEval.mono_fuel (by omega) he' nofun) hop,
      .val (.refl _)⟩
  | unopAbort he₀ habort =>
    obtain ⟨me, re, he', hre⟩ := he.1 _ _ hne he₀
    cases hre with
    | val _ => cases habort
    | panic => exact ⟨me + 1, .panic, .unopAbort (HLLC.StepEval.mono_fuel (by omega) he' nofun) trivial, .panic⟩

theorem EvalEquiv.unop_congr {prog : HLLC.Prog} {op : LeanDev.LLBC.UnOp} {e e' : HLLC.Expr}
    (he : EvalEquiv prog e e') : EvalEquiv prog (.unop op e) (.unop op e') :=
  ⟨fun _ _ hne hev => stepEval_unop_fwd he hne hev,
   fun _ _ hne hev => by obtain ⟨m', r', h', hr⟩ := stepEval_unop_fwd he.symm hne hev; exact ⟨m', r', h', hr.symm⟩⟩

private theorem stepEval_binop_fwd {prog : HLLC.Prog} {op : LeanDev.LLBC.BinOp} {a a' b b' : HLLC.Expr}
    (ha : EvalEquiv prog a a') (hb : EvalEquiv prog b b')
    {m : Nat} {res : HLLC.Result} (hne : res ≠ .div)
    (hev : HLLC.StepEval prog m (.binop op a b) res) :
    ∃ m' res', HLLC.StepEval prog m' (.binop op a' b') res' ∧ HLLCResultEquiv res res' := by
  cases hev with
  | zero => exact False.elim (hne rfl)
  | @binopVal _ _ _ _ v₀ v₁ _ ha₀ hb₀ hop =>
    obtain ⟨ma, ra, ha', hra⟩ := ha.1 _ _ (HLLC.Result.val_ne_div _) ha₀
    obtain ⟨mb, rb, hb', hrb⟩ := hb.1 _ _ (HLLC.Result.val_ne_div _) hb₀
    cases hra with | @val _ w₀ hva =>
    cases hrb with | @val _ w₁ hvb =>
    have heq₀ : v₀ = w₀ := by
      cases op <;> cases hva <;> simp [HLLC.evalBinOp] at hop <;> rfl
    have heq₁ : v₁ = w₁ := by
      cases op <;> cases hvb <;> simp [HLLC.evalBinOp] at hop <;> rfl
    subst heq₀; subst heq₁
    exact ⟨max ma mb + 1, .val _,
      .binopVal (HLLC.StepEval.mono_fuel (by omega) ha' nofun)
        (HLLC.StepEval.mono_fuel (by omega) hb' nofun) hop,
      .val (.refl _)⟩
  | binopAbortLeft ha₀ habort =>
    obtain ⟨ma, ra, ha', hra⟩ := ha.1 _ _ hne ha₀
    cases hra with
    | val _ => cases habort
    | panic => exact ⟨ma + 1, .panic, .binopAbortLeft (HLLC.StepEval.mono_fuel (by omega) ha' nofun) trivial, .panic⟩
  | binopAbortRight ha₀ hb₀ habort =>
    obtain ⟨ma, ra, ha', hra⟩ := ha.1 _ _ (HLLC.Result.val_ne_div _) ha₀
    obtain ⟨mb, rb, hb', hrb⟩ := hb.1 _ _ hne hb₀
    cases hra with | val _ =>
    cases hrb with
    | val _ => cases habort
    | panic =>
      exact ⟨max ma mb + 1, .panic,
        .binopAbortRight (HLLC.StepEval.mono_fuel (by omega) ha' nofun)
          (HLLC.StepEval.mono_fuel (by omega) hb' nofun) trivial, .panic⟩

theorem EvalEquiv.binop_congr {prog : HLLC.Prog} {op : LeanDev.LLBC.BinOp} {a a' b b' : HLLC.Expr}
    (ha : EvalEquiv prog a a') (hb : EvalEquiv prog b b') :
    EvalEquiv prog (.binop op a b) (.binop op a' b') :=
  ⟨fun _ _ hne hev => stepEval_binop_fwd ha hb hne hev,
   fun _ _ hne hev => by obtain ⟨m', r', h', hr⟩ := stepEval_binop_fwd ha.symm hb.symm hne hev; exact ⟨m', r', h', hr.symm⟩⟩

/-! ## 3. Tuple Evaluation, Typing, and `letTuple` Bridges -/

theorem stepEval_mkTupleExpr {prog : HLLC.Prog} {n : Nat} {es : List HLLC.Expr} {vs : List HLLC.Val}
    (h : List.Forall₂ (fun e v => HLLC.StepEval prog (n + 1) e (.val v)) es vs) :
    HLLC.StepEval prog (n + 1) (mkTupleExpr es) (.val (mkTupleVal vs)) := by
  induction h with
  | nil => exact .val n (.lit .unit)
  | @cons e v es vs he hrest ih =>
    cases hrest with
    | nil => exact he
    | cons _ _ => exact .pairVal he ih

theorem valHasType_mkTupleVal {prog : HLLC.Prog} {vs : List HLLC.Val} {τs : List HLLC.Ty}
    (h : List.Forall₂ (HLLC.ValHasType prog) vs τs) :
    HLLC.ValHasType prog (mkTupleVal vs) (mkTupleTy τs) := by
  induction h with
  | nil => exact .litUnit
  | cons hv hrest ih =>
    cases hrest with
    | nil => exact hv
    | cons _ _ => exact .pair hv ih

theorem exists_of_valHasType_mkTupleTy {prog : HLLC.Prog} :
    ∀ (τs : List HLLC.Ty) {hv : HLLC.Val},
      HLLC.ValHasType prog hv (mkTupleTy τs) →
      ∃ vs : List HLLC.Val, hv = mkTupleVal vs ∧ List.Forall₂ (HLLC.ValHasType prog) vs τs
  | [], _, ht => by
    cases ht with | litUnit => exact ⟨[], rfl, .nil⟩
  | [τ], hv, ht => ⟨[hv], rfl, .cons ht .nil⟩
  | τ :: τ₁ :: rest, _, ht => by
    obtain ⟨v₀, v_tl, rfl, hv₀, hv_tl⟩ := HLLC.ValHasType.canonical_pair ht
    obtain ⟨vs_tl, rfl, hvs_tl⟩ := exists_of_valHasType_mkTupleTy (τ₁ :: rest) hv_tl
    cases vs_tl with
    | nil => cases hvs_tl
    | cons _ _ => exact ⟨v₀ :: _, rfl, .cons hv₀ hvs_tl⟩

/-- Syntactic side-condition that `e` contains no free `tmpVar` occurrences. -/
def ExprNoTmpVars (e : HLLC.Expr) : Prop :=
  ∀ idx, e.hasVar (tmpVar idx) = Bool.false

mutual
theorem HasType.hasVar_false_of_lookup?_none {prog : HLLC.Prog} {Γ : HLLC.TyEnv} {e : HLLC.Expr}
    {τ : HLLC.Ty} {x : Var} (ht : HLLC.HasType prog Γ e τ) (hn : HLLC.TyEnv.lookup? Γ x = none) :
    e.hasVar x = Bool.false :=
  match ht with
  | .val _ | .panic => rfl
  | .var hlook => by
    dsimp [HLLC.Expr.hasVar]
    exact beq_false_of_ne (fun h => by subst h; rw [hn] at hlook; cases hlook)
  | .unop he _ => by simpa [HLLC.Expr.hasVar] using HasType.hasVar_false_of_lookup?_none he hn
  | .fst he => by simpa [HLLC.Expr.hasVar] using HasType.hasVar_false_of_lookup?_none he hn
  | .snd he => by simpa [HLLC.Expr.hasVar] using HasType.hasVar_false_of_lookup?_none he hn
  | .inl he => by simpa [HLLC.Expr.hasVar] using HasType.hasVar_false_of_lookup?_none he hn
  | .inr he => by simpa [HLLC.Expr.hasVar] using HasType.hasVar_false_of_lookup?_none he hn
  | .binop he₀ he₁ _ => by
    simp [HLLC.Expr.hasVar, HasType.hasVar_false_of_lookup?_none he₀ hn,
      HasType.hasVar_false_of_lookup?_none he₁ hn]
  | .pair he₀ he₁ => by
    simp [HLLC.Expr.hasVar, HasType.hasVar_false_of_lookup?_none he₀ hn,
      HasType.hasVar_false_of_lookup?_none he₁ hn]
  | .app he₀ he₁ => by
    simp [HLLC.Expr.hasVar, HasType.hasVar_false_of_lookup?_none he₀ hn,
      HasType.hasVar_false_of_lookup?_none he₁ hn]
  | .ite hc ht₀ he₀ => by
    simp [HLLC.Expr.hasVar, HasType.hasVar_false_of_lookup?_none hc hn,
      HasType.hasVar_false_of_lookup?_none ht₀ hn, HasType.hasVar_false_of_lookup?_none he₀ hn]
  | .letIn (x := y) he₁ he₂ | .loop (x_acc := y) he₁ he₂ => by
    simp only [HLLC.Expr.hasVar, HasType.hasVar_false_of_lookup?_none he₁ hn, Bool.false_or]
    by_cases hxy : y = x
    · subst hxy; simp
    · simp [HasType.hasVar_false_of_lookup?_none he₂ ((HLLC.TyEnv.lookup?_cons_ne hxy).trans hn)]
  | .lam (x := y) hbody => by
    simp only [HLLC.Expr.hasVar]
    by_cases hxy : y = x
    · subst hxy; simp
    · simp [HasType.hasVar_false_of_lookup?_none hbody ((HLLC.TyEnv.lookup?_cons_ne hxy).trans hn)]
  | .matchSum (e₀ := e₀) (e₁ := e₁) (x₀ := x₀) (x₁ := x₁) he he₀ he₁ => by
    simp only [HLLC.Expr.hasVar, HasType.hasVar_false_of_lookup?_none he hn, Bool.false_or]
    have hb₀ : (x₀ != x && e₀.hasVar x) = Bool.false := by
      by_cases hx₀ : x₀ = x
      · subst hx₀; simp
      · simp [HasType.hasVar_false_of_lookup?_none he₀ ((HLLC.TyEnv.lookup?_cons_ne hx₀).trans hn)]
    have hb₁ : (x₁ != x && e₁.hasVar x) = Bool.false := by
      by_cases hx₁ : x₁ = x
      · subst hx₁; simp
      · simp [HasType.hasVar_false_of_lookup?_none he₁ ((HLLC.TyEnv.lookup?_cons_ne hx₁).trans hn)]
    rw [hb₀, hb₁]; rfl
  | .call _ hargs =>
    ArgsHaveType.hasVarList_false_of_lookup?_none hargs hn

theorem ArgsHaveType.hasVarList_false_of_lookup?_none {prog : HLLC.Prog} {Γ : HLLC.TyEnv}
    {es : List HLLC.Expr} {τs : List HLLC.Ty} {x : Var}
    (ht : HLLC.ArgsHaveType prog Γ es τs) (hn : HLLC.TyEnv.lookup? Γ x = none) :
    HLLC.Expr.hasVarList x es = Bool.false :=
  match ht with
  | .nil => rfl
  | .cons he hes => by
    simp [HLLC.Expr.hasVarList, HasType.hasVar_false_of_lookup?_none he hn,
      ArgsHaveType.hasVarList_false_of_lookup?_none hes hn]
end

theorem HasType.exprNoTmpVars {prog : HLLC.Prog} {Γ : HLLC.TyEnv} {e : HLLC.Expr} {τ : HLLC.Ty}
    (ht : HLLC.HasType prog Γ e τ) (hn : ∀ idx, HLLC.TyEnv.lookup? Γ (tmpVar idx) = none) :
    ExprNoTmpVars e :=
  fun idx => HasType.hasVar_false_of_lookup?_none ht (hn idx)

/-- Sequentially set a list of `(Var, HLLC.Val)` bindings in `ρ` from left to right. -/
def HLLCEnv.setList (ρ : HLLCEnv) : List (Var × HLLC.Val) → HLLCEnv
  | [] => ρ
  | (x, v) :: rest => (ρ.set x v).setList rest

theorem HLLCEnv.lookup?_setList_congr {ρ₀ ρ₁ : HLLCEnv} {bs : List (Var × HLLC.Val)} {y : Var}
    (hy : ρ₀.lookup? y = ρ₁.lookup? y) :
    (ρ₀.setList bs).lookup? y = (ρ₁.setList bs).lookup? y := by
  induction bs generalizing ρ₀ ρ₁ with
  | nil => exact hy
  | cons hd tl ih =>
    rcases hd with ⟨x, v⟩
    apply ih
    simp only [HLLCEnv.lookup?_set]
    split
    · rfl
    · exact hy

theorem EvalEquiv.substMany_letTuple {prog : HLLC.Prog} :
    ∀ (xs : List Var) (vs : List HLLC.Val) {m₀ : Nat} {e_tup body : HLLC.Expr}
      {ρ : HLLCEnv} {tmpBase : Nat},
      HLLC.StepEval prog m₀ (e_tup.substMany ρ) (.val (mkTupleVal vs)) →
      xs.length = vs.length →
      (∀ x ∈ xs, ∀ j, tmpBase ≤ j → x ≠ tmpVar j) →
      (∀ j, tmpBase ≤ j → body.hasVar (tmpVar j) = Bool.false) →
      EvalEquiv prog ((letTuple xs e_tup body tmpBase).substMany ρ)
        (body.substMany (ρ.setList (xs.zip vs)))
  | [], [], _, _, body, ρ, tmpBase, he_tup, _, _, hbody => by
    dsimp [letTuple, HLLCEnv.setList]
    have h₁ := EvalEquiv.substMany_letIn_of_stepEval_val (x := tmpVar tmpBase) (k := body) he_tup
    rwa [Expr.substMany_set_of_hasVar_false (hbody tmpBase (Nat.le_refl _))] at h₁
  | [x], [v], _, _, body, ρ, tmpBase, he_tup, _, _, _ => by
    dsimp [letTuple, mkTupleVal, HLLCEnv.setList] at he_tup ⊢
    exact EvalEquiv.substMany_letIn_of_stepEval_val he_tup
  | x :: x₁ :: rx, v :: v₁ :: rv, _, e_tup, body, ρ, tmpBase, he_tup, hlen, hxs, hbody => by
    dsimp [letTuple, mkTupleVal] at he_tup ⊢
    let t := tmpVar tmpBase
    let v_tl := mkTupleVal (v₁ :: rv)
    have h₁ := EvalEquiv.substMany_letIn_of_stepEval_val (x := t)
      (k := .letIn x (.fst (.var t)) (letTuple (x₁ :: rx) (.snd (.var t)) body (tmpBase + 1))) he_tup
    have hfst : HLLC.StepEval prog 1 (((HLLC.Expr.fst (.var t)).substMany (ρ.set t (.pair v v_tl)))) (.val v) := by
      rw [Expr.substMany_fst, Expr.substMany_var_of_lookup?_some (hv := .pair v v_tl) (by simp)]
      exact .fstVal (.val 0 _)
    have h₂ := EvalEquiv.substMany_letIn_of_stepEval_val (x := x)
      (k := letTuple (x₁ :: rx) (.snd (.var t)) body (tmpBase + 1)) hfst
    let ρ₁ := (ρ.set t (.pair v v_tl)).set x v
    have hxt : t ≠ x := (hxs x (.head _) tmpBase (Nat.le_refl _)).symm
    have hsnd : HLLC.StepEval prog 1 (((HLLC.Expr.snd (.var t)).substMany ρ₁)) (.val v_tl) := by
      rw [Expr.substMany_snd, Expr.substMany_var_of_lookup?_some (hv := .pair v v_tl) (by simp [ρ₁, hxt])]
      exact .sndVal (.val 0 _)
    have h₃ := EvalEquiv.substMany_letTuple (x₁ :: rx) (v₁ :: rv) (tmpBase := tmpBase + 1) hsnd
      (Nat.succ.inj hlen)
      (fun y hy j hj => hxs y (.tail _ hy) j (by omega))
      (fun j hj => hbody j (by omega))
    have heq_body : body.substMany (ρ₁.setList ((x₁ :: rx).zip (v₁ :: rv))) =
        body.substMany ((ρ.set x v).setList ((x₁ :: rx).zip (v₁ :: rv))) := by
      refine Expr.substMany_congr_lookup (fun y hy => HLLCEnv.lookup?_setList_congr ?_)
      have hyt : y ≠ t := fun h => by subst h; rw [hbody tmpBase (Nat.le_refl _)] at hy; cases hy
      simp [ρ₁, hyt]
    rw [heq_body] at h₃
    exact (h₁.trans h₂).trans h₃
  | [], _ :: _, _, _, _, _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, _, _, _, hlen, _, _ => by simp at hlen
  | [_], _ :: _ :: _, _, _, _, _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _ :: _, [_], _, _, _, _, _, _, hlen, _, _ => by simp at hlen

theorem EvalEquiv.evalPureHLLC_some_iff_of_hasNoLam {e₁ e₂ : HLLC.Expr} {out : HLLC.Val}
    (h : EvalEquiv [] e₁ e₂) (hnolam : hllcValHasNoLam out = Bool.true) :
    EvalPureHLLC e₁ (some out) ↔ EvalPureHLLC e₂ (some out) := by
  constructor
  · rintro ⟨he₁⟩
    obtain ⟨m₂, res₂, he₂, hrel⟩ := h.1 _ _ (HLLC.Result.val_ne_div out) he₁
    cases hrel with | val hv => rw [hv.eq_of_hasNoLam hnolam]; exact .val he₂
  · rintro ⟨he₂⟩
    obtain ⟨m₁, res₁, he₁, hrel⟩ := h.2 _ _ (HLLC.Result.val_ne_div out) he₂
    cases hrel with | val hv => rw [hv.symm.eq_of_hasNoLam hnolam]; exact .val he₁

/-! ## 4. `bindValSyms` Evaluation and `ExprNoTmpVars` Bridges -/

theorem lookup?_bindValSymsEnv_of_not_mem_allSyms (v : Val) (hv : HLLC.Val) (ρ : HLLCEnv)
    {y : Var} (hy : ∀ σ ∈ v.allSyms, y ≠ symVar σ) :
    (bindValSymsEnv v hv ρ).lookup? y = ρ.lookup? y := by
  induction v generalizing hv ρ with
  | sym σ _ =>
    have hne : y ≠ symVar σ := hy σ (by simp [Val.allSyms])
    simp [bindValSymsEnv, hne]
  | pair v₀ v₁ ih₀ ih₁ =>
    have h₀ : ∀ σ ∈ v₀.allSyms, y ≠ symVar σ := fun σ h => hy σ (by simp [Val.allSyms, h])
    have h₁ : ∀ σ ∈ v₁.allSyms, y ≠ symVar σ := fun σ h => hy σ (by simp [Val.allSyms, h])
    cases hv with
    | pair a b => dsimp [bindValSymsEnv]; rw [ih₁ b _ h₁, ih₀ a _ h₀]
    | _ => simp only [bindValSymsEnv]; rw [ih₁ _ _ h₁, ih₀ _ _ h₀]
  | left v _ ih =>
    have hv' : ∀ σ ∈ v.allSyms, y ≠ symVar σ := fun σ h => hy σ (by simpa [Val.allSyms] using h)
    cases hv with
    | inl a => exact ih a ρ hv'
    | _ => exact ih _ ρ hv'
  | right v _ ih =>
    have hv' : ∀ σ ∈ v.allSyms, y ≠ symVar σ := fun σ h => hy σ (by simpa [Val.allSyms] using h)
    cases hv with
    | inr a => exact ih a ρ hv'
    | _ => exact ih _ ρ hv'
  | borrowMut _ v ih | loanShr _ v ih =>
    exact ih hv ρ (fun σ h => hy σ (by simpa [Val.allSyms] using h))
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl

theorem EvalEquiv.substMany_bindValSyms {prog : HLLC.Prog} {v : Val} {hv : HLLC.Val}
    {m₀ : Nat} {e k : HLLC.Expr} {ρ : HLLCEnv}
    (he : HLLC.StepEval prog m₀ (e.substMany ρ) (.val hv))
    (hshape : ValLiveAgree v hv hv)
    (hno_sym : ∀ σ ∈ v.allSyms, e.hasVar (symVar σ) = Bool.false) :
    EvalEquiv prog ((bindValSyms v e k).substMany ρ) (k.substMany (bindValSymsEnv v hv ρ)) := by
  induction v generalizing hv m₀ e k ρ with
  | sym σ _ =>
    dsimp [bindValSyms, bindValSymsEnv]
    exact EvalEquiv.substMany_letIn_of_stepEval_val he
  | pair v₀ v₁ ih₀ ih₁ =>
    cases hshape with | @pair _ _ hv₀ hv₁ _ _ hs₀ hs₁ =>
    dsimp [bindValSyms, bindValSymsEnv]
    have he₀ : HLLC.StepEval prog (m₀ + 1) (((HLLC.Expr.fst e).substMany ρ)) (.val hv₀) := by
      rw [Expr.substMany_fst]
      exact .fstVal (HLLC.StepEval.mono_fuel (Nat.le_add_right m₀ 1) he nofun)
    have h_step₀ := ih₀ he₀ hs₀ (fun σ h => hno_sym σ (by simp [Val.allSyms, h]))
      (k := bindValSyms v₁ (.snd e) k)
    let ρ₀ := bindValSymsEnv v₀ hv₀ ρ
    have he_eq : e.substMany ρ₀ = e.substMany ρ := by
      refine Expr.substMany_congr_lookup (fun y hy =>
        lookup?_bindValSymsEnv_of_not_mem_allSyms v₀ hv₀ ρ (fun σ hσ heq => ?_))
      subst heq
      rw [hno_sym σ (by simp [Val.allSyms, hσ])] at hy; cases hy
    have he₁ : HLLC.StepEval prog (m₀ + 1) (((HLLC.Expr.snd e).substMany ρ₀)) (.val hv₁) := by
      rw [Expr.substMany_snd, he_eq]
      exact .sndVal (HLLC.StepEval.mono_fuel (Nat.le_add_right m₀ 1) he nofun)
    exact h_step₀.trans (ih₁ he₁ hs₁ (fun σ h => hno_sym σ (by simp [Val.allSyms, h])))
  | left v _ ih =>
    cases hshape with | @left _ _ hv₀ _ hs =>
    dsimp [bindValSyms, bindValSymsEnv]
    let em := HLLC.Expr.matchSum e (tmpVar 0) (.var (tmpVar 0)) (tmpVar 0) .panic
    have hem : HLLC.StepEval prog (m₀ + 1) (em.substMany ρ) (.val hv₀) := by
      simp only [em, Expr.substMany_matchSum, Expr.substMany_panic,
        Expr.substMany_var_of_lookup?_none (by simp : (ρ.erase (tmpVar 0)).lookup? (tmpVar 0) = none)]
      have hsub : HLLC.StepEval prog (m₀ + 1) (((HLLC.Expr.var (tmpVar 0)).subst (tmpVar 0) hv₀)) (.val hv₀) := by
        simpa [HLLC.Expr.subst] using HLLC.StepEval.val m₀ hv₀
      exact .matchInl (HLLC.StepEval.mono_fuel (Nat.le_add_right m₀ 1) he nofun) hsub
    refine ih hem hs (fun σ h => ?_)
    have hs₀ := hno_sym σ (by simpa [Val.allSyms] using h)
    have hne : (tmpVar 0 == symVar σ) = Bool.false := beq_false_of_ne (symVar_ne_tmpVar σ 0).symm
    simp [HLLC.Expr.hasVar, hs₀, hne]
  | right v _ ih =>
    cases hshape with | @right _ _ hv₀ _ hs =>
    dsimp [bindValSyms, bindValSymsEnv]
    let em := HLLC.Expr.matchSum e (tmpVar 0) .panic (tmpVar 0) (.var (tmpVar 0))
    have hem : HLLC.StepEval prog (m₀ + 1) (em.substMany ρ) (.val hv₀) := by
      simp only [em, Expr.substMany_matchSum, Expr.substMany_panic,
        Expr.substMany_var_of_lookup?_none (by simp : (ρ.erase (tmpVar 0)).lookup? (tmpVar 0) = none)]
      have hsub : HLLC.StepEval prog (m₀ + 1) (((HLLC.Expr.var (tmpVar 0)).subst (tmpVar 0) hv₀)) (.val hv₀) := by
        simpa [HLLC.Expr.subst] using HLLC.StepEval.val m₀ hv₀
      exact .matchInr (HLLC.StepEval.mono_fuel (Nat.le_add_right m₀ 1) he nofun) hsub
    refine ih hem hs (fun σ h => ?_)
    have hs₀ := hno_sym σ (by simpa [Val.allSyms] using h)
    have hne : (tmpVar 0 == symVar σ) = Bool.false := beq_false_of_ne (symVar_ne_tmpVar σ 0).symm
    simp [HLLC.Expr.hasVar, hs₀, hne]
  | borrowMut _ v ih =>
    cases hshape with | borrowMut _ hs =>
    exact ih he hs (fun σ h => hno_sym σ (by simpa [Val.allSyms] using h))
  | loanShr _ v ih =>
    cases hshape with | loanShr _ hs =>
    exact ih he hs (fun σ h => hno_sym σ (by simpa [Val.allSyms] using h))
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    exact .refl prog _

theorem exprNoTmpVars_bindValSyms (v : Val) {e k : HLLC.Expr}
    (he : ExprNoTmpVars e) (hk : ExprNoTmpVars k) :
    ExprNoTmpVars (bindValSyms v e k) := by
  induction v generalizing e k with
  | sym σ _ =>
    intro idx; simp [bindValSyms, HLLC.Expr.hasVar, he idx, hk idx]
  | pair v₀ v₁ ih₀ ih₁ =>
    exact ih₀ (fun idx => he idx) (ih₁ (fun idx => he idx) hk)
  | left v _ ih =>
    refine ih (fun idx => ?_) hk
    by_cases h0 : idx = 0
    · subst h0; simp [HLLC.Expr.hasVar, he 0]
    · have hbeq : (tmpVar 0 == tmpVar idx) = Bool.false := beq_false_of_ne (mt tmpVar_inj.mp (Ne.symm h0))
      simp [HLLC.Expr.hasVar, he idx, hbeq]
  | right v _ ih =>
    refine ih (fun idx => ?_) hk
    by_cases h0 : idx = 0
    · subst h0; simp [HLLC.Expr.hasVar, he 0]
    · have hbeq : (tmpVar 0 == tmpVar idx) = Bool.false := beq_false_of_ne (mt tmpVar_inj.mp (Ne.symm h0))
      simp [HLLC.Expr.hasVar, he idx, hbeq]
  | borrowMut _ v ih | loanShr _ v ih => exact ih he hk
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => exact hk

/-! ## 5. Semantic Backward-Closure Well-Formedness (`ClosureSemWF`) and `AppOnlySim` -/

/-- Semantic well-formedness of a region-abstraction backward closure `f`:
`f` is a lambda closure that evaluates purely and totally on every closed input value of type
`τ_arg` to some closed output value of type `τ_ret`. -/
def ClosureSemWF (τ_arg τ_ret : HLLC.Ty) (f : HLLC.Val) : Prop :=
  (∃ x body, f = .lam x body) ∧
  ∀ arg : HLLC.Val, HLLC.ValHasType [] arg τ_arg →
    ∃ out : HLLC.Val,
      EvalPureHLLC (.app (.val f) (.val arg)) (some out) ∧
      HLLC.ValHasType [] out τ_ret

theorem ClosureSemWF.of_closureEquiv {τ_arg τ_ret : HLLC.Ty} {f₀ f₁ : HLLC.Val}
    (hwf : ClosureSemWF τ_arg τ_ret f₀) (hlam₁ : ∃ x body, f₁ = .lam x body)
    (hcl : ClosureEquiv f₀ f₁) :
    ClosureSemWF τ_arg τ_ret f₁ :=
  ⟨hlam₁, fun arg harg => by
    obtain ⟨out, heval₀, hout⟩ := hwf.2 arg harg
    exact ⟨out, (hcl arg (some out)).mp heval₀, hout⟩⟩

theorem ClosureSemWF.of_valEquiv {τ_arg τ_ret : HLLC.Ty} {f₀ f₁ : HLLC.Val}
    (hwf : ClosureSemWF τ_arg τ_ret f₀) (heq : HLLCValEquiv f₀ f₁) :
    ClosureSemWF τ_arg τ_ret f₁ := by
  rcases hwf with ⟨⟨x₀, b₀, rfl⟩, htot⟩
  cases heq with
  | @lam _ x₁ _ b₁ hcl => exact ClosureSemWF.of_closureEquiv ⟨⟨x₀, b₀, rfl⟩, htot⟩ ⟨x₁, b₁, rfl⟩ hcl

/-- Syntactic/pure simulation relation for synthesized backward closure bodies:
relates identical syntax, closed pure expressions evaluating to the same value, and
first-order closure calls `.app (.val f₀) a₀` / `.app (.val f₁) a₁` under `ClosureEquiv f₀ f₁`. -/
inductive AppOnlySim : HLLC.Expr → HLLC.Expr → Prop where
  | refl (e : HLLC.Expr) : AppOnlySim e e
  | pureClosed {e₀ e₁ : HLLC.Expr} {v : HLLC.Val}
      (hc₀ : ∀ x, e₀.hasVar x = Bool.false) (hc₁ : ∀ x, e₁.hasVar x = Bool.false)
      (h₀ : EvalPureHLLC e₀ (some v)) (h₁ : EvalPureHLLC e₁ (some v)) :
      AppOnlySim e₀ e₁
  | unop {op : LeanDev.LLBC.UnOp} {e₀ e₁ : HLLC.Expr}
      (he : AppOnlySim e₀ e₁) : AppOnlySim (.unop op e₀) (.unop op e₁)
  | binop {op : LeanDev.LLBC.BinOp} {a₀ a₁ b₀ b₁ : HLLC.Expr}
      (ha : AppOnlySim a₀ a₁) (hb : AppOnlySim b₀ b₁) : AppOnlySim (.binop op a₀ b₀) (.binop op a₁ b₁)
  | pair {a₀ a₁ b₀ b₁ : HLLC.Expr}
      (ha : AppOnlySim a₀ a₁) (hb : AppOnlySim b₀ b₁) : AppOnlySim (.pair a₀ b₀) (.pair a₁ b₁)
  | fst {e₀ e₁ : HLLC.Expr} (he : AppOnlySim e₀ e₁) : AppOnlySim (.fst e₀) (.fst e₁)
  | snd {e₀ e₁ : HLLC.Expr} (he : AppOnlySim e₀ e₁) : AppOnlySim (.snd e₀) (.snd e₁)
  | inl {e₀ e₁ : HLLC.Expr} (he : AppOnlySim e₀ e₁) : AppOnlySim (.inl e₀) (.inl e₁)
  | inr {e₀ e₁ : HLLC.Expr} (he : AppOnlySim e₀ e₁) : AppOnlySim (.inr e₀) (.inr e₁)
  | ite {c₀ c₁ t₀ t₁ e₀ e₁ : HLLC.Expr}
      (hc : AppOnlySim c₀ c₁) (ht : AppOnlySim t₀ t₁) (he : AppOnlySim e₀ e₁) :
      AppOnlySim (.ite c₀ t₀ e₀) (.ite c₁ t₁ e₁)
  | letIn (x : Var) {a₀ a₁ b₀ b₁ : HLLC.Expr}
      (ha : AppOnlySim a₀ a₁) (hb : AppOnlySim b₀ b₁) :
      AppOnlySim (.letIn x a₀ b₀) (.letIn x a₁ b₁)
  | matchSum {s₀ s₁ : HLLC.Expr} (x₀ : Var) {l₀ l₁ : HLLC.Expr} (x₁ : Var) {r₀ r₁ : HLLC.Expr}
      (hs : AppOnlySim s₀ s₁) (hl : AppOnlySim l₀ l₁) (hr : AppOnlySim r₀ r₁) :
      AppOnlySim (.matchSum s₀ x₀ l₀ x₁ r₀) (.matchSum s₁ x₀ l₁ x₁ r₁)
  | appClosure {f₀ f₁ : HLLC.Val} {a₀ a₁ : HLLC.Expr}
      (hcl : ClosureEquiv f₀ f₁) (ha : AppOnlySim a₀ a₁) :
      AppOnlySim (.app (.val f₀) a₀) (.app (.val f₁) a₁)

theorem AppOnlySim.symm {e₀ e₁ : HLLC.Expr} (h : AppOnlySim e₀ e₁) : AppOnlySim e₁ e₀ := by
  induction h with
  | refl e => exact .refl e
  | pureClosed hc₀ hc₁ h₀ h₁ => exact .pureClosed hc₁ hc₀ h₁ h₀
  | unop _ ih => exact .unop ih
  | binop _ _ iha ihb => exact .binop iha ihb
  | pair _ _ iha ihb => exact .pair iha ihb
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | ite _ _ _ ihc iht ihe => exact .ite ihc iht ihe
  | letIn x _ _ iha ihb => exact .letIn x iha ihb
  | matchSum x₀ x₁ _ _ _ ihs ihl ihr => exact .matchSum x₀ x₁ ihs ihl ihr
  | appClosure hcl _ iha => exact .appClosure hcl.symm iha

theorem AppOnlySim.subst {e₀ e₁ : HLLC.Expr} (h : AppOnlySim e₀ e₁) (x : Var) (v : HLLC.Val) :
    AppOnlySim (e₀.subst x v) (e₁.subst x v) := by
  induction h with
  | refl e => exact .refl (e.subst x v)
  | pureClosed hc₀ hc₁ h₀ h₁ =>
    rw [Expr.subst_of_hasVar_false (hc₀ x), Expr.subst_of_hasVar_false (hc₁ x)]
    exact .pureClosed hc₀ hc₁ h₀ h₁
  | unop _ ih => exact .unop ih
  | binop _ _ iha ihb => exact .binop iha ihb
  | pair _ _ iha ihb => exact .pair iha ihb
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | ite _ _ _ ihc iht ihe => exact .ite ihc iht ihe
  | letIn y _ hb iha ihb =>
    dsimp [HLLC.Expr.subst]; split
    · exact .letIn y iha hb
    · exact .letIn y iha ihb
  | matchSum x₀ x₁ _ hl hr ihs ihl ihr =>
    dsimp [HLLC.Expr.subst]
    exact .matchSum x₀ x₁ ihs (by split; exact hl; exact ihl) (by split; exact hr; exact ihr)
  | appClosure hcl _ iha => exact .appClosure hcl iha

private theorem AppOnlySim.stepEval_val_aux :
    ∀ (N : Nat) {e₀ e₁ : HLLC.Expr} {m : Nat} {v : HLLC.Val},
      e₀.numNodes ≤ N → AppOnlySim e₀ e₁ → HLLC.StepEval [] m e₀ (.val v) →
      ∃ m', HLLC.StepEval [] (m' + 1) e₁ (.val v)
  | 0, e₀, _, _, _, hN, _, _ => by
    cases e₀ <;> simp [HLLC.Expr.numNodes] at hN
  | N + 1, _, _, m, v, hN, hsim, hev => by
    have mono {k : Nat} (K : Nat) {e : HLLC.Expr} {w : HLLC.Val} (hle : k ≤ K)
        (h : HLLC.StepEval [] k e (.val w)) : HLLC.StepEval [] K e (.val w) :=
      HLLC.StepEval.mono_fuel hle h nofun
    cases hsim with
    | refl _ => cases m with | zero => cases hev | succ m' => exact ⟨m', hev⟩
    | pureClosed _ _ h₀ h₁ =>
      cases h₀ with | val he₀ =>
      cases h₁ with | @val m₁ _ he₁ =>
      have heq := stepEval_det_nondiv hev he₀ nofun nofun
      injection heq with hv; subst hv
      cases m₁ with | zero => cases he₁ | succ m₁' => exact ⟨m₁', he₁⟩
    | unop he =>
      cases hev with
      | unopVal ha hop =>
        obtain ⟨ma, ha'⟩ := stepEval_val_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) he ha
        exact ⟨ma, .unopVal ha' hop⟩
      | unopAbort _ hab => cases hab
    | binop ha hb =>
      cases hev with
      | binopVal ha₀ hb₀ hop =>
        obtain ⟨ma, ha'⟩ := stepEval_val_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) ha ha₀
        obtain ⟨mb, hb'⟩ := stepEval_val_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) hb hb₀
        exact ⟨max ma mb, .binopVal (mono _ (by omega) ha') (mono _ (by omega) hb') hop⟩
      | binopAbortLeft _ hab | binopAbortRight _ _ hab => cases hab
    | pair ha hb =>
      cases hev with
      | pairVal ha₀ hb₀ =>
        obtain ⟨ma, ha'⟩ := stepEval_val_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) ha ha₀
        obtain ⟨mb, hb'⟩ := stepEval_val_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) hb hb₀
        exact ⟨max ma mb, .pairVal (mono _ (by omega) ha') (mono _ (by omega) hb')⟩
      | pairAbortLeft _ hab | pairAbortRight _ _ hab => cases hab
    | fst he =>
      cases hev with
      | fstVal ha =>
        obtain ⟨ma, ha'⟩ := stepEval_val_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) he ha
        exact ⟨ma, .fstVal ha'⟩
      | fstAbort _ hab => cases hab
    | snd he =>
      cases hev with
      | sndVal ha =>
        obtain ⟨ma, ha'⟩ := stepEval_val_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) he ha
        exact ⟨ma, .sndVal ha'⟩
      | sndAbort _ hab => cases hab
    | inl he =>
      cases hev with
      | inlVal ha =>
        obtain ⟨ma, ha'⟩ := stepEval_val_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) he ha
        exact ⟨ma, .inlVal ha'⟩
      | inlAbort _ hab => cases hab
    | inr he =>
      cases hev with
      | inrVal ha =>
        obtain ⟨ma, ha'⟩ := stepEval_val_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) he ha
        exact ⟨ma, .inrVal ha'⟩
      | inrAbort _ hab => cases hab
    | ite hc ht he =>
      cases hev with
      | iteTrue hc₀ ht₀ =>
        obtain ⟨mc, hc'⟩ := stepEval_val_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) hc hc₀
        obtain ⟨mt, ht'⟩ := stepEval_val_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) ht ht₀
        exact ⟨max mc mt, .iteTrue (mono _ (by omega) hc') (mono _ (by omega) ht')⟩
      | iteFalse hc₀ he₀ =>
        obtain ⟨mc, hc'⟩ := stepEval_val_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) hc hc₀
        obtain ⟨me, he'⟩ := stepEval_val_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) he he₀
        exact ⟨max mc me, .iteFalse (mono _ (by omega) hc') (mono _ (by omega) he')⟩
      | iteAbort _ hab => cases hab
    | letIn y ha hb =>
      cases hev with
      | letVal ha₀ hb₀ =>
        obtain ⟨ma, ha'⟩ := stepEval_val_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) ha ha₀
        obtain ⟨mb, hb'⟩ := stepEval_val_aux N
          (by simp [HLLC.Expr.numNodes] at hN; rw [HLLC.Expr.numNodes_subst]; omega) (hb.subst y _) hb₀
        exact ⟨max ma mb, .letVal (mono _ (by omega) ha') (mono _ (by omega) hb')⟩
      | letAbort _ hab => cases hab
    | matchSum x₀ x₁ hs hl hr =>
      cases hev with
      | matchInl hs₀ hl₀ =>
        obtain ⟨ms, hs'⟩ := stepEval_val_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) hs hs₀
        obtain ⟨ml, hl'⟩ := stepEval_val_aux N
          (by simp [HLLC.Expr.numNodes] at hN; rw [HLLC.Expr.numNodes_subst]; omega) (hl.subst x₀ _) hl₀
        exact ⟨max ms ml, .matchInl (mono _ (by omega) hs') (mono _ (by omega) hl')⟩
      | matchInr hs₀ hr₀ =>
        obtain ⟨ms, hs'⟩ := stepEval_val_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) hs hs₀
        obtain ⟨mr, hr'⟩ := stepEval_val_aux N
          (by simp [HLLC.Expr.numNodes] at hN; rw [HLLC.Expr.numNodes_subst]; omega) (hr.subst x₁ _) hr₀
        exact ⟨max ms mr, .matchInr (mono _ (by omega) hs') (mono _ (by omega) hr')⟩
      | matchAbort _ hab => cases hab
    | appClosure hcl ha =>
      cases hev with
      | @appVal k _ _ body₀ y₀ va _ hf₀ ha₀ hb₀ =>
        cases hf₀ with | val _ _ =>
        obtain ⟨ma, ha'⟩ := stepEval_val_aux N (by simp [HLLC.Expr.numNodes] at hN; omega) ha ha₀
        have hpure₀ : EvalPureHLLC (.app (.val (.lam y₀ body₀)) (.val va)) (some v) :=
          .val (.appVal (.val k _) (.val k va) hb₀)
        have hpure₁ := (hcl va (some v)).mp hpure₀
        cases hpure₁ with | val he₁ =>
        cases he₁ with
        | @appVal mf _ _ body₁ y₁ _ _ hf₁ ha₁ hb₁ =>
          cases hf₁ with | val _ _ =>
          cases ha₁ with | val _ _ =>
          exact ⟨max ma mf, .appVal (.val (max ma mf) _)
            (mono (max ma mf + 1) (by omega) ha') (mono (max ma mf) (by omega) hb₁)⟩
        | appAbortFn _ hab | appAbortArg _ _ hab => cases hab
      | appAbortFn _ hab | appAbortArg _ _ hab => cases hab

theorem AppOnlySim.evalPureHLLC_some_iff {e₀ e₁ : HLLC.Expr} (h : AppOnlySim e₀ e₁) (v : HLLC.Val) :
    EvalPureHLLC e₀ (some v) ↔ EvalPureHLLC e₁ (some v) := by
  constructor
  · rintro ⟨hev⟩; obtain ⟨m', hm'⟩ := h.stepEval_val_aux e₀.numNodes (Nat.le_refl _) hev; exact .val hm'
  · rintro ⟨hev⟩; obtain ⟨m', hm'⟩ := h.symm.stepEval_val_aux e₁.numNodes (Nat.le_refl _) hev; exact .val hm'

theorem AppOnlySim.evalPureHLLC_iff {e₀ e₁ : HLLC.Expr} (h : AppOnlySim e₀ e₁)
    (out : Option HLLC.Val) : EvalPureHLLC e₀ out ↔ EvalPureHLLC e₁ out := by
  cases out with
  | some v => exact h.evalPureHLLC_some_iff v
  | none =>
    constructor
    · intro hp₀
      cases hp₀ with
      | fail hn₀ =>
        exact .fail (fun n v hv₁ => by
          cases (h.evalPureHLLC_some_iff v).mpr (.val hv₁) with
          | val hv₀ => exact hn₀ _ v hv₀)
    · intro hp₁
      cases hp₁ with
      | fail hn₁ =>
        exact .fail (fun n v hv₀ => by
          cases (h.evalPureHLLC_some_iff v).mp (.val hv₀) with
          | val hv₁ => exact hn₁ _ v hv₁)

theorem AppOnlySim.closureEquiv_lam (x : Var) {b₀ b₁ : HLLC.Expr} (h : AppOnlySim b₀ b₁) :
    ClosureEquiv (.lam x b₀) (.lam x b₁) := by
  intro arg out
  have happ_iff (b : HLLC.Expr) :
      EvalPureHLLC (.app (.val (.lam x b)) (.val arg)) out ↔ EvalPureHLLC (b.subst x arg) out := by
    cases out with
    | some v =>
      constructor
      · intro hp
        cases hp with
        | val hev =>
          cases hev with
          | appVal hf ha hb => cases hf; cases ha; exact .val hb
          | appAbortFn _ hab | appAbortArg _ _ hab => cases hab
      · intro hp
        cases hp with
        | @val m _ hb => exact .val (.appVal (.val m _) (.val m _) hb)
    | none =>
      constructor
      · intro hp
        cases hp with
        | fail hn => exact .fail (fun m v hb => hn (m + 1) v (.appVal (.val m _) (.val m _) hb))
      · intro hp
        cases hp with
        | fail hn =>
          exact .fail (fun m v hev => by
            cases hev with
            | appVal hf ha hb => cases hf; cases ha; exact hn _ v hb
            | appAbortFn _ hab | appAbortArg _ _ hab => cases hab)
  exact (happ_iff b₀).trans (((h.subst x arg).evalPureHLLC_iff out).trans (happ_iff b₁).symm)

theorem AppOnlySim.mkTupleExpr {es₀ es₁ : List HLLC.Expr}
    (h : List.Forall₂ AppOnlySim es₀ es₁) : AppOnlySim (LeanDev.LLBCSharp.mkTupleExpr es₀) (LeanDev.LLBCSharp.mkTupleExpr es₁) := by
  induction h with
  | nil => exact .refl _
  | cons he hrest ih =>
    cases hrest with
    | nil => exact he
    | cons _ _ => exact .pair he ih

theorem AppOnlySim.letTuple :
    ∀ (xs : List Var) {t₀ t₁ b₀ b₁ : HLLC.Expr} (tmpBase : Nat),
      AppOnlySim t₀ t₁ → AppOnlySim b₀ b₁ →
      AppOnlySim (LeanDev.LLBCSharp.letTuple xs t₀ b₀ tmpBase) (LeanDev.LLBCSharp.letTuple xs t₁ b₁ tmpBase)
  | [], _, _, _, _, tmpBase, ht, hb => .letIn (tmpVar tmpBase) ht hb
  | [x], _, _, _, _, _, ht, hb => .letIn x ht hb
  | x :: x₁ :: rx, _, _, _, _, tmpBase, ht, hb =>
    .letIn (tmpVar tmpBase) ht
      (.letIn x (.refl _) (AppOnlySim.letTuple (x₁ :: rx) (tmpBase + 1) (.refl _) hb))

theorem EvalEquiv.val_of_valEquiv (prog : HLLC.Prog) {v₀ v₁ : HLLC.Val}
    (h : HLLCValEquiv v₀ v₁) : EvalEquiv prog (.val v₀) (.val v₁) :=
  ⟨fun _ _ hne hev => by cases hev with | zero => exact False.elim (hne rfl) | val n _ => exact ⟨n + 1, .val v₁, .val n v₁, .val h⟩,
   fun _ _ hne hev => by cases hev with | zero => exact False.elim (hne rfl) | val n _ => exact ⟨n + 1, .val v₀, .val n v₀, .val h⟩⟩

theorem EvalEquiv.mkTupleExpr_congr {prog : HLLC.Prog} {es₀ es₁ : List HLLC.Expr}
    (h : List.Forall₂ (EvalEquiv prog) es₀ es₁) :
    EvalEquiv prog (mkTupleExpr es₀) (mkTupleExpr es₁) := by
  induction h with
  | nil => exact .refl prog _
  | cons he hrest ih =>
    cases hrest with
    | nil => exact he
    | cons _ _ => exact EvalEquiv.pair_congr he ih

/-- True iff `v` contains no `.bot`, `.loanMut`, or `.ignored` leaves. -/
def Val.hasNoDeadLeaves : Val → Bool
  | .lit _ | .sym _ _ | .borrowShr _ _ | .borrowRes _ _ => Bool.true
  | .bot _ | .loanMut _ _ | .ignored _ => Bool.false
  | .pair v₀ v₁ => v₀.hasNoDeadLeaves && v₁.hasNoDeadLeaves
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.hasNoDeadLeaves

theorem ValLiveAgree.eq_of_hasNoDeadLeaves {w : Val} {hv₀ hv₁ : HLLC.Val}
    (hagree : ValLiveAgree w hv₀ hv₁) (hnd : w.hasNoDeadLeaves = Bool.true) : hv₀ = hv₁ := by
  induction hagree with
  | lit _ _ | sym _ _ | borrowShr _ _ _ | borrowRes _ _ _ => rfl
  | bot _ _ _ | loanMut _ _ _ _ | ignored _ _ _ => simp [Val.hasNoDeadLeaves] at hnd
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.hasNoDeadLeaves, Bool.and_eq_true] at hnd
    rw [ih₀ hnd.1, ih₁ hnd.2]
  | left _ _ ih => rw [ih hnd]
  | right _ _ ih => rw [ih hnd]
  | borrowMut _ _ ih => exact ih hnd
  | loanShr _ _ ih => exact ih hnd

theorem EvalEquiv.finalContHLLC_congr (prog : HLLC.Prog) (fd : FunDecl) (absIds : List AbsId)
    {ρ₀ ρ₁ : HLLCEnv}
    (hret : fd.retTy == .unit ∨ ρ₀.lookup? (progVar fd.retVar) = ρ₁.lookup? (progVar fd.retVar))
    (habs : ∀ id ∈ absIds, ∃ f₀ f₁,
      ρ₀.lookup? (backVar id) = some f₀ ∧ ρ₁.lookup? (backVar id) = some f₁ ∧ HLLCValEquiv f₀ f₁) :
    EvalEquiv prog ((finalContHLLC fd absIds).substMany ρ₀) ((finalContHLLC fd absIds).substMany ρ₁) := by
  let e_ret := if fd.retTy == .unit then HLLC.Expr.val (.lit .unit) else .var (progVar fd.retVar)
  have heret : e_ret.substMany ρ₀ = e_ret.substMany ρ₁ := by
    dsimp only [e_ret]
    by_cases hu : (fd.retTy == .unit) = true
    · simp [hu]
    · simp only [Bool.not_eq_true] at hu
      rcases hret with h | h
      · rw [hu] at h; cases h
      · simp only [hu, Bool.false_eq_true, ↓reduceIte, Expr.substMany_var, h]
  have htuple : ∀ l : List AbsId, (∀ id ∈ l, id ∈ absIds) →
      EvalEquiv prog ((mkTupleExpr (l.map (fun id => HLLC.Expr.var (backVar id)))).substMany ρ₀)
        ((mkTupleExpr (l.map (fun id => HLLC.Expr.var (backVar id)))).substMany ρ₁) := by
    intro l hmem
    rw [substMany_mkTupleExpr, substMany_mkTupleExpr, List.map_map, List.map_map]
    apply EvalEquiv.mkTupleExpr_congr
    induction l with
    | nil => exact .nil
    | cons a la ih =>
      obtain ⟨f₀, f₁, hf₀, hf₁, hfeq⟩ := habs a (hmem a List.mem_cons_self)
      refine .cons ?_ (ih (fun x hx => hmem x (List.mem_cons_of_mem _ hx)))
      simp only [Function.comp_apply, Expr.substMany_var, hf₀, hf₁]
      exact EvalEquiv.val_of_valEquiv prog hfeq
  unfold finalContHLLC
  change EvalEquiv prog
    ((if fd.params.any (fun (_, τ) => τ.hasMutBorrows) then
        match absIds.map (fun id => HLLC.Expr.var (backVar id)) with
        | [] => e_ret
        | _ => .pair e_ret (mkTupleExpr (absIds.map (fun id => HLLC.Expr.var (backVar id))))
      else e_ret).substMany ρ₀)
    ((if fd.params.any (fun (_, τ) => τ.hasMutBorrows) then
        match absIds.map (fun id => HLLC.Expr.var (backVar id)) with
        | [] => e_ret
        | _ => .pair e_ret (mkTupleExpr (absIds.map (fun id => HLLC.Expr.var (backVar id))))
      else e_ret).substMany ρ₁)
  split
  · cases absIds with
    | nil => simp only [List.map_nil, heret]; exact .refl prog _
    | cons id₀ ids =>
      simp only [List.map_cons, Expr.substMany_pair]
      exact EvalEquiv.pair_congr (by rw [heret]; exact .refl prog _) (htuple (id₀ :: ids) (fun _ hx => hx))
  · rw [heret]; exact .refl prog _

end LeanDev.LLBCSharp
