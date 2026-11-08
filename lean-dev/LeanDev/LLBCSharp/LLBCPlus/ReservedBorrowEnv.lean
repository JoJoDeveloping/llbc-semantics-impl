/-
  Lifting of `LLBCPlus/ReservedBorrow.lean` (shared / reserved borrow at a `.mut`-resolved place)
  from `StateRel` / `ValStateRel` to `StateRelEnv` / `ValStateRelEnv`.

  Section 1: finishers (`finish_sharedLoan_fresh_env`, `finish_shrResBorrow_disjoint_env`) and the
  generic closing helper `StateRelEnv.close_mkBor` for the bottom edge of each commuting square.
-/
import LeanDev.LLBCSharp.LLBCPlus.SharedBorrow.EnvInfra
import LeanDev.LLBCSharp.Reorg.Pullback

namespace LeanDev.LLBCSharp

/-! ## 0. Public copies of hole-lookup / update lemmas through `pushAbs` / `pushAbsList` -/

theorem State.lookup_pushAbs_of_not_insideAbs_env
    (Ω : State) (A : RegionAbs) {h : Hole} (hnotAbs : h.insideAbs = Bool.false) :
    (Ω.pushAbs A).lookup h = Ω.lookup h := by
  induction h with
  | id _ => rfl
  | abs _ _ => cases hnotAbs
  | step _ δ ih => cases δ <;> simp [State.lookup, ih hnotAbs]

theorem State.update_pushAbs_of_not_insideAbs_env
    (Ω : State) (A : RegionAbs) {h : Hole} (w : Val) (hnotAbs : h.insideAbs = Bool.false) :
    (Ω.pushAbs A).update h w = (Ω.update h w).map (fun Ω' => Ω'.pushAbs A) := by
  induction h generalizing w with
  | id _ => rfl
  | abs _ _ => cases hnotAbs
  | step h' δ ih =>
    have hlook_eq := State.lookup_pushAbs_of_not_insideAbs_env Ω A (h := h') hnotAbs
    cases δ <;> simp only [State.update] <;> rw [hlook_eq]
    all_goals split <;> simp [ih _ hnotAbs]

theorem State.lookup_pushAbsList_of_not_insideAbs_env
    (Ω : State) (As : List RegionAbs) {h : Hole} (hnotAbs : h.insideAbs = Bool.false) :
    (Ω.pushAbsList As).lookup h = Ω.lookup h := by
  induction h with
  | id _ => rfl
  | abs _ _ => cases hnotAbs
  | step _ δ ih => cases δ <;> simp [State.lookup, ih hnotAbs]

theorem State.update_pushAbsList_of_not_insideAbs_env
    (Ω : State) (As : List RegionAbs) {h : Hole} (w : Val) (hnotAbs : h.insideAbs = Bool.false) :
    (Ω.pushAbsList As).update h w = (Ω.update h w).map (fun Ω' => Ω'.pushAbsList As) := by
  induction h generalizing w with
  | id _ => rfl
  | abs _ _ => cases hnotAbs
  | step h' δ ih =>
    have hlook_eq := State.lookup_pushAbsList_of_not_insideAbs_env Ω As (h := h') hnotAbs
    cases δ <;> simp only [State.update] <;> rw [hlook_eq]
    all_goals split <;> simp [ih _ hnotAbs]

/-! ## 1. Well-formedness of wrapping a hole in a fresh shared loan -/

theorem Hole.ne_step_loanShr_of_not_insideSharedValue {h : Hole}
    (hnotShr : h.insideSharedValue = Bool.false) (h' : Hole) : h ≠ .step h' .loanShr := by
  rintro rfl
  simp [Hole.insideSharedValue, ValStep.isShared] at hnotShr

theorem StateRelEnv.wrap_loanShr_uniq {S : EnvState} {Ω' : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hlook : S.Ω.lookup h = some v)
    (hnot : ∀ ℓ₀ w, v ≠ .loanShr ℓ₀ w)
    (hfresh : S.Ω.FreshLoan ℓ)
    (hupd : S.Ω.update h (.loanShr ℓ v) = some Ω')
    (huniq : h.UniqueAbsIn S.Ω)
    (hne_step : ∀ h', h ≠ .step h' .loanShr)
    (himm : v.canTakeImmBor = Bool.true) :
    StateRelEnv S (S.stepTo Ω' S.ρ) :=
  StateRelEnv.freshSharedLoan hlook hfresh hupd hnot huniq hne_step himm

/-- Wrapping the value `v` at a hole `h` (outside abstractions and shared values) in a fresh shared
loan is a `StateRelEnv.freshSharedLoan` step. -/
theorem StateRelEnv.wrap_loanShr {S : EnvState} {Ω' : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hlook : S.Ω.lookup h = some v)
    (hnot : ∀ ℓ₀ w, v ≠ .loanShr ℓ₀ w)
    (hfresh : S.Ω.FreshLoan ℓ)
    (hupd : S.Ω.update h (.loanShr ℓ v) = some Ω')
    (hnotAbs : h.insideAbs = Bool.false)
    (hnotShr : h.insideSharedValue = Bool.false)
    (himm : v.canTakeImmBor = Bool.true) :
    StateRelEnv S (S.stepTo Ω' S.ρ) :=
  StateRelEnv.wrap_loanShr_uniq hlook hnot hfresh hupd (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs)
    (Hole.ne_step_loanShr_of_not_insideSharedValue hnotShr) himm

theorem EnvState.WF.wrap_loanShr_uniq {S : EnvState} {Ω' : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hS : S.WF)
    (hlook : S.Ω.lookup h = some v)
    (hnot : ∀ ℓ₀ w, v ≠ .loanShr ℓ₀ w)
    (hfresh : S.Ω.FreshLoan ℓ)
    (hupd : S.Ω.update h (.loanShr ℓ v) = some Ω')
    (huniq : h.UniqueAbsIn S.Ω)
    (hne_step : ∀ h', h ≠ .step h' .loanShr)
    (himm : v.canTakeImmBor = Bool.true) :
    (S.stepTo Ω' S.ρ).WF :=
  (StateRelEnv.wrap_loanShr_uniq hlook hnot hfresh hupd huniq hne_step himm).preserves_wf hS

theorem EnvState.WF.wrap_loanShr {S : EnvState} {Ω' : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hS : S.WF)
    (hlook : S.Ω.lookup h = some v)
    (hnot : ∀ ℓ₀ w, v ≠ .loanShr ℓ₀ w)
    (hfresh : S.Ω.FreshLoan ℓ)
    (hupd : S.Ω.update h (.loanShr ℓ v) = some Ω')
    (hnotAbs : h.insideAbs = Bool.false)
    (hnotShr : h.insideSharedValue = Bool.false)
    (himm : v.canTakeImmBor = Bool.true) :
    (S.stepTo Ω' S.ρ).WF :=
  (StateRelEnv.wrap_loanShr hlook hnot hfresh hupd hnotAbs hnotShr himm).preserves_wf hS

theorem EnvState.WF.findSharedLoanVal?_of_lookup_loanShr_uniq {S : EnvState} (hS : S.WF) {h : Hole}
    {ℓ : Loan} {w : Val} (hlook : S.Ω.lookup h = some (.loanShr ℓ w))
    (huniq : h.UniqueAbsIn S.Ω) :
    S.Ω.findSharedLoanVal? ℓ = some w :=
  State.findSharedLoanVal?_of_lookup_loanShr (hS.uniqueLoanShr ℓ) hlook huniq

/-- The shared loan `ℓ` at a hole `h` (outside abstractions) is found by `findSharedLoanVal?`. -/
theorem EnvState.WF.findSharedLoanVal?_of_lookup_loanShr {S : EnvState} (hS : S.WF) {h : Hole}
    {ℓ : Loan} {w : Val} (hlook : S.Ω.lookup h = some (.loanShr ℓ w))
    (hnotAbs : h.insideAbs = Bool.false) :
    S.Ω.findSharedLoanVal? ℓ = some w :=
  hS.findSharedLoanVal?_of_lookup_loanShr_uniq hlook (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs)

theorem EnvState.WF.exists_evalVal_mkBor_uniq {S : EnvState} (hS : S.WF) (isShr : Bool) {h : Hole}
    {ℓ : Loan} {w : Val} (τ : Ty) (hlook : S.Ω.lookup h = some (.loanShr ℓ w))
    (huniq : h.UniqueAbsIn S.Ω) :
    ∃ hv, EvalVal S.Ω S.ρ (mkBor isShr ℓ τ) (some hv) := by
  obtain ⟨hv, hev⟩ := hS.evalVal_of_findSharedLoanVal? (hS.findSharedLoanVal?_of_lookup_loanShr_uniq hlook huniq)
  exact ⟨hv, EvalVal.mkBor_of_find isShr τ (hS.findSharedLoanVal?_of_lookup_loanShr_uniq hlook huniq) hev⟩

/-- Evaluation of a borrow of the shared loan `ℓ` (at a hole outside abstractions) always exists. -/
theorem EnvState.WF.exists_evalVal_mkBor {S : EnvState} (hS : S.WF) (isShr : Bool) {h : Hole}
    {ℓ : Loan} {w : Val} (τ : Ty) (hlook : S.Ω.lookup h = some (.loanShr ℓ w))
    (hnotAbs : h.insideAbs = Bool.false) :
    ∃ hv, EvalVal S.Ω S.ρ (mkBor isShr ℓ τ) (some hv) :=
  hS.exists_evalVal_mkBor_uniq isShr τ hlook (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs)

/-! ## 2. Closing the bottom edge of a commuting square -/

/-- **Bottom-edge closer (`UniqueAbsIn` form).** -/
theorem StateRelEnv.close_mkBor_uniq (isShr : Bool) {τ_bor : Ty} {x : Var} {ℓ : Loan}
    {Ω_a Ω_b : State} {ρ_a ρ_b ρ_res : HLLCEnv} {h_a h_b : Hole} {w_a w_b : Val}
    {hv_a? hv_b? : Option HLLC.Val}
    (hwf_a : EnvState.WF { Ω := Ω_a, ρ := ρ_a })
    (hwf_b : EnvState.WF { Ω := Ω_b, ρ := ρ_b })
    (hlook_a : Ω_a.lookup h_a = some (.loanShr ℓ w_a))
    (hlook_b : Ω_b.lookup h_b = some (.loanShr ℓ w_b))
    (huniq_a : h_a.UniqueAbsIn Ω_a)
    (huniq_b : h_b.UniqueAbsIn Ω_b)
    (hty_a : EqUpToRegions τ_bor w_a.ty)
    (hty_b : EqUpToRegions τ_bor w_b.ty)
    (hx_a : Ω_a (.var x) = none)
    (hx_b : Ω_b (.var x) = none)
    (hev_a : EvalVal Ω_a ρ_a (mkBor isShr ℓ τ_bor) hv_a?)
    (hev_b : EvalVal Ω_b ρ_b (mkBor isShr ℓ τ_bor) hv_b?)
    (hrel : StateRelEnv { Ω := Ω_a.set (.var x) (mkBor isShr ℓ τ_bor), ρ := ρ_a.setOpt (progVar x) hv_a? }
                        { Ω := Ω_b.set (.var x) (mkBor isShr ℓ τ_bor), ρ := ρ_res })
    (hag : AgreeExceptVar x hv_a? ρ_b ρ_res) :
    StateRelEnv { Ω := Ω_a.set (.var x) (mkBor isShr ℓ τ_bor), ρ := ρ_a.setOpt (progVar x) hv_a? }
                { Ω := Ω_b.set (.var x) (mkBor isShr ℓ τ_bor), ρ := ρ_b.setOpt (progVar x) hv_b? } :=
  hrel.close_except_var
    (hwf_a.set_fresh_mkBor isShr hx_a (hwf_a.findSharedLoanVal?_of_lookup_loanShr_uniq hlook_a huniq_a) hty_a hev_a)
    (hwf_b.set_fresh_mkBor isShr hx_b (hwf_b.findSharedLoanVal?_of_lookup_loanShr_uniq hlook_b huniq_b) hty_b hev_b)
    hag

/-- **Bottom-edge closer.** Given a `StateRelEnv` step from the borrow-extended left state
`⟨Ω_a.set x bor, ρ_a[x ↦ hv_a?]⟩` to some state over `Ω_b.set x bor` whose environment agrees with
`ρ_b` away from `progVar x`, conclude the refinement to the target `⟨Ω_b.set x bor, ρ_b[x ↦ hv_b?]⟩`.
Both borrow-extended states are shown well-formed from the well-formedness of `⟨Ω_a, ρ_a⟩` and
`⟨Ω_b, ρ_b⟩` (which must both contain the shared loan `ℓ` at a hole outside abstractions). -/
theorem StateRelEnv.close_mkBor (isShr : Bool) {τ_bor : Ty} {x : Var} {ℓ : Loan}
    {Ω_a Ω_b : State} {ρ_a ρ_b ρ_res : HLLCEnv} {h_a h_b : Hole} {w_a w_b : Val}
    {hv_a? hv_b? : Option HLLC.Val}
    (hwf_a : EnvState.WF { Ω := Ω_a, ρ := ρ_a })
    (hwf_b : EnvState.WF { Ω := Ω_b, ρ := ρ_b })
    (hlook_a : Ω_a.lookup h_a = some (.loanShr ℓ w_a))
    (hlook_b : Ω_b.lookup h_b = some (.loanShr ℓ w_b))
    (hnotAbs_a : h_a.insideAbs = Bool.false)
    (hnotAbs_b : h_b.insideAbs = Bool.false)
    (hty_a : EqUpToRegions τ_bor w_a.ty)
    (hty_b : EqUpToRegions τ_bor w_b.ty)
    (hx_a : Ω_a (.var x) = none)
    (hx_b : Ω_b (.var x) = none)
    (hev_a : EvalVal Ω_a ρ_a (mkBor isShr ℓ τ_bor) hv_a?)
    (hev_b : EvalVal Ω_b ρ_b (mkBor isShr ℓ τ_bor) hv_b?)
    (hrel : StateRelEnv { Ω := Ω_a.set (.var x) (mkBor isShr ℓ τ_bor), ρ := ρ_a.setOpt (progVar x) hv_a? }
                        { Ω := Ω_b.set (.var x) (mkBor isShr ℓ τ_bor), ρ := ρ_res })
    (hag : AgreeExceptVar x hv_a? ρ_b ρ_res) :
    StateRelEnv { Ω := Ω_a.set (.var x) (mkBor isShr ℓ τ_bor), ρ := ρ_a.setOpt (progVar x) hv_a? }
                { Ω := Ω_b.set (.var x) (mkBor isShr ℓ τ_bor), ρ := ρ_b.setOpt (progVar x) hv_b? } :=
  StateRelEnv.close_mkBor_uniq isShr hwf_a hwf_b hlook_a hlook_b
    (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs_a) (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs_b)
    hty_a hty_b hx_a hx_b hev_a hev_b hrel hag

theorem StateRelEnv.close_mkBor_symBack_uniq (isShr : Bool) {τ_bor : Ty} {x : Var} {ℓ : Loan}
    {Ω_a Ω_b : State} {ρ_a ρ_b ρ_res : HLLCEnv} {h_a h_b : Hole} {w_a w_b : Val}
    {hv_a? hv_b? : Option HLLC.Val}
    (hwf_a : EnvState.WF { Ω := Ω_a, ρ := ρ_a })
    (hwf_b : EnvState.WF { Ω := Ω_b, ρ := ρ_b })
    (hlook_a : Ω_a.lookup h_a = some (.loanShr ℓ w_a))
    (hlook_b : Ω_b.lookup h_b = some (.loanShr ℓ w_b))
    (huniq_a : h_a.UniqueAbsIn Ω_a)
    (huniq_b : h_b.UniqueAbsIn Ω_b)
    (hty_a : EqUpToRegions τ_bor w_a.ty)
    (hty_b : EqUpToRegions τ_bor w_b.ty)
    (hx_a : Ω_a (.var x) = none)
    (hx_b : Ω_b (.var x) = none)
    (hev_a : EvalVal Ω_a ρ_a (mkBor isShr ℓ τ_bor) hv_a?)
    (hev_b : EvalVal Ω_b ρ_b (mkBor isShr ℓ τ_bor) hv_b?)
    (hrel : StateRelEnv { Ω := Ω_a.set (.var x) (mkBor isShr ℓ τ_bor), ρ := ρ_a.setOpt (progVar x) hv_a? }
                        { Ω := Ω_b.set (.var x) (mkBor isShr ℓ τ_bor), ρ := ρ_res })
    (hag : AgreeSymBack ρ_b ρ_res) :
    StateRelEnv { Ω := Ω_a.set (.var x) (mkBor isShr ℓ τ_bor), ρ := ρ_a.setOpt (progVar x) hv_a? }
                { Ω := Ω_b.set (.var x) (mkBor isShr ℓ τ_bor), ρ := ρ_b.setOpt (progVar x) hv_b? } :=
  hrel.close_sym_back
    (hwf_a.set_fresh_mkBor isShr hx_a (hwf_a.findSharedLoanVal?_of_lookup_loanShr_uniq hlook_a huniq_a) hty_a hev_a)
    (hwf_b.set_fresh_mkBor isShr hx_b (hwf_b.findSharedLoanVal?_of_lookup_loanShr_uniq hlook_b huniq_b) hty_b hev_b)
    ((AgreeSymBack.setOpt_progVar ρ_b x hv_b?).symm.trans hag)

/-- **Bottom-edge closer (symbolic / backward agreement form).** As `StateRelEnv.close_mkBor`, but only
requiring the bottom step's output environment to agree with `ρ_b` on symbolic variables and backward
closures away from `progVar x` (all identifier bindings are reconciled by `ValCoherent`). -/
theorem StateRelEnv.close_mkBor_symBack (isShr : Bool) {τ_bor : Ty} {x : Var} {ℓ : Loan}
    {Ω_a Ω_b : State} {ρ_a ρ_b ρ_res : HLLCEnv} {h_a h_b : Hole} {w_a w_b : Val}
    {hv_a? hv_b? : Option HLLC.Val}
    (hwf_a : EnvState.WF { Ω := Ω_a, ρ := ρ_a })
    (hwf_b : EnvState.WF { Ω := Ω_b, ρ := ρ_b })
    (hlook_a : Ω_a.lookup h_a = some (.loanShr ℓ w_a))
    (hlook_b : Ω_b.lookup h_b = some (.loanShr ℓ w_b))
    (hnotAbs_a : h_a.insideAbs = Bool.false)
    (hnotAbs_b : h_b.insideAbs = Bool.false)
    (hty_a : EqUpToRegions τ_bor w_a.ty)
    (hty_b : EqUpToRegions τ_bor w_b.ty)
    (hx_a : Ω_a (.var x) = none)
    (hx_b : Ω_b (.var x) = none)
    (hev_a : EvalVal Ω_a ρ_a (mkBor isShr ℓ τ_bor) hv_a?)
    (hev_b : EvalVal Ω_b ρ_b (mkBor isShr ℓ τ_bor) hv_b?)
    (hrel : StateRelEnv { Ω := Ω_a.set (.var x) (mkBor isShr ℓ τ_bor), ρ := ρ_a.setOpt (progVar x) hv_a? }
                        { Ω := Ω_b.set (.var x) (mkBor isShr ℓ τ_bor), ρ := ρ_res })
    (hag : AgreeSymBack ρ_b ρ_res) :
    StateRelEnv { Ω := Ω_a.set (.var x) (mkBor isShr ℓ τ_bor), ρ := ρ_a.setOpt (progVar x) hv_a? }
                { Ω := Ω_b.set (.var x) (mkBor isShr ℓ τ_bor), ρ := ρ_b.setOpt (progVar x) hv_b? } :=
  StateRelEnv.close_mkBor_symBack_uniq isShr hwf_a hwf_b hlook_a hlook_b
    (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs_a) (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs_b)
    hty_a hty_b hx_a hx_b hev_a hev_b hrel hag

theorem StateRelEnv.close_mkBor_same_ρ_uniq (isShr : Bool) {τ_bor : Ty} {x : Var} {ℓ : Loan}
    {Ω_a Ω_b : State} {ρ : HLLCEnv} {h_a h_b : Hole} {w_a w_b : Val}
    {hv_a? hv_b? : Option HLLC.Val}
    (hwf_a : EnvState.WF { Ω := Ω_a, ρ := ρ })
    (hwf_b : EnvState.WF { Ω := Ω_b, ρ := ρ })
    (hlook_a : Ω_a.lookup h_a = some (.loanShr ℓ w_a))
    (hlook_b : Ω_b.lookup h_b = some (.loanShr ℓ w_b))
    (huniq_a : h_a.UniqueAbsIn Ω_a)
    (huniq_b : h_b.UniqueAbsIn Ω_b)
    (hty_a : EqUpToRegions τ_bor w_a.ty)
    (hty_b : EqUpToRegions τ_bor w_b.ty)
    (hx_a : Ω_a (.var x) = none)
    (hx_b : Ω_b (.var x) = none)
    (hev_a : EvalVal Ω_a ρ (mkBor isShr ℓ τ_bor) hv_a?)
    (hev_b : EvalVal Ω_b ρ (mkBor isShr ℓ τ_bor) hv_b?)
    (hrel : StateRelEnv { Ω := Ω_a.set (.var x) (mkBor isShr ℓ τ_bor), ρ := ρ.setOpt (progVar x) hv_a? }
                        { Ω := Ω_b.set (.var x) (mkBor isShr ℓ τ_bor), ρ := ρ.setOpt (progVar x) hv_a? }) :
    StateRelEnv { Ω := Ω_a.set (.var x) (mkBor isShr ℓ τ_bor), ρ := ρ.setOpt (progVar x) hv_a? }
                { Ω := Ω_b.set (.var x) (mkBor isShr ℓ τ_bor), ρ := ρ.setOpt (progVar x) hv_b? } :=
  StateRelEnv.close_mkBor_uniq isShr hwf_a hwf_b hlook_a hlook_b huniq_a huniq_b hty_a hty_b hx_a hx_b
    hev_a hev_b hrel (AgreeExceptVar.refl x hv_a? ρ)

/-- Special case of `StateRelEnv.close_mkBor` where the bottom edge is a `StateRelEnv` step that
leaves the environment untouched (`ρ_res = ρ_a.setOpt (progVar x) hv_a?` and `ρ_b = ρ_a`). -/
theorem StateRelEnv.close_mkBor_same_ρ (isShr : Bool) {τ_bor : Ty} {x : Var} {ℓ : Loan}
    {Ω_a Ω_b : State} {ρ : HLLCEnv} {h_a h_b : Hole} {w_a w_b : Val}
    {hv_a? hv_b? : Option HLLC.Val}
    (hwf_a : EnvState.WF { Ω := Ω_a, ρ := ρ })
    (hwf_b : EnvState.WF { Ω := Ω_b, ρ := ρ })
    (hlook_a : Ω_a.lookup h_a = some (.loanShr ℓ w_a))
    (hlook_b : Ω_b.lookup h_b = some (.loanShr ℓ w_b))
    (hnotAbs_a : h_a.insideAbs = Bool.false)
    (hnotAbs_b : h_b.insideAbs = Bool.false)
    (hty_a : EqUpToRegions τ_bor w_a.ty)
    (hty_b : EqUpToRegions τ_bor w_b.ty)
    (hx_a : Ω_a (.var x) = none)
    (hx_b : Ω_b (.var x) = none)
    (hev_a : EvalVal Ω_a ρ (mkBor isShr ℓ τ_bor) hv_a?)
    (hev_b : EvalVal Ω_b ρ (mkBor isShr ℓ τ_bor) hv_b?)
    (hrel : StateRelEnv { Ω := Ω_a.set (.var x) (mkBor isShr ℓ τ_bor), ρ := ρ.setOpt (progVar x) hv_a? }
                        { Ω := Ω_b.set (.var x) (mkBor isShr ℓ τ_bor), ρ := ρ.setOpt (progVar x) hv_a? }) :
    StateRelEnv { Ω := Ω_a.set (.var x) (mkBor isShr ℓ τ_bor), ρ := ρ.setOpt (progVar x) hv_a? }
                { Ω := Ω_b.set (.var x) (mkBor isShr ℓ τ_bor), ρ := ρ.setOpt (progVar x) hv_b? } :=
  StateRelEnv.close_mkBor_same_ρ_uniq isShr hwf_a hwf_b hlook_a hlook_b
    (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs_a) (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs_b)
    hty_a hty_b hx_a hx_b hev_a hev_b hrel

/-! ## 3. Finisher for the fresh-loan branch of `SharedLoanStep` -/

/-- **Fresh-loan finisher (`UniqueAbsIn` form).** -/
theorem finish_sharedLoan_fresh_uniq_env
    (isShr : Bool) {τ_bor : Ty}
    {S_l S_r : EnvState} {Ω'_r : State} {h_l h_r : Hole} {v_l v_r : Val} {ℓ_r : Loan}
    (hS_l : S_l.WF) (hS_r : S_r.WF)
    (huniq_l : h_l.UniqueAbsIn S_l.Ω) (hne_step_l : ∀ h', h_l ≠ .step h' .loanShr)
    (huniq_r : h_r.UniqueAbsIn S_r.Ω) (hne_step_r : ∀ h', h_r ≠ .step h' .loanShr)
    (hlook_l : S_l.Ω.lookup h_l = some v_l)
    (hnot_l : ∀ ℓ₀ w, v_l ≠ .loanShr ℓ₀ w)
    (himm_l : v_l.canTakeImmBor = Bool.true)
    (hlook_r : S_r.Ω.lookup h_r = some v_r)
    (hnot_r : ∀ ℓ₀ w, v_r ≠ .loanShr ℓ₀ w)
    (himm_r : v_r.canTakeImmBor = Bool.true)
    (hty_l : EqUpToRegions τ_bor v_l.ty) (hty_r : EqUpToRegions τ_bor v_r.ty)
    (hfresh_r : S_r.Ω.FreshLoan ℓ_r)
    (hupd_r : S_r.Ω.update h_r (.loanShr ℓ_r v_r) = some Ω'_r)
    (bound : Nat)
    (hstep : ∀ ℓ : Loan, S_l.Ω.FreshLoan ℓ → S_r.Ω.FreshLoan ℓ → bound ≤ ℓ →
      ∀ Ω'_l Ω'_r_ℓ,
        S_l.Ω.update h_l (.loanShr ℓ v_l) = some Ω'_l →
        S_r.Ω.update h_r (.loanShr ℓ v_r) = some Ω'_r_ℓ →
        ValStateRelEnv (mkBor isShr ℓ τ_bor) (S_l.stepTo Ω'_l S_l.ρ)
                       (mkBor isShr ℓ τ_bor) (S_r.stepTo Ω'_r_ℓ S_r.ρ)) :
    ∃ v'_l ℓ_l Ω'_l,
      SharedLoanStep S_l.Ω v_l v'_l ℓ_l ∧
      S_l.Ω.update h_l v'_l = some Ω'_l ∧
      ValStateRelEnv (mkBor isShr ℓ_l τ_bor) (S_l.stepTo Ω'_l S_l.ρ)
                     (mkBor isShr ℓ_r τ_bor) (S_r.stepTo Ω'_r S_r.ρ) := by
  let ℓ : Loan := max (S_l.Ω.maxLoan + 1) (max (S_r.Ω.maxLoan + 1) (max (ℓ_r + 1) bound))
  have hlt_l : S_l.Ω.maxLoan < ℓ := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
  have hmr : max (S_r.Ω.maxLoan + 1) (max (ℓ_r + 1) bound) ≤ ℓ := Nat.le_max_right _ _
  have hlt_r : S_r.Ω.maxLoan < ℓ := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_max_left _ _) hmr)
  have hmr2 : max (ℓ_r + 1) bound ≤ ℓ := Nat.le_trans (Nat.le_max_right _ _) hmr
  have hlt_ℓr : ℓ_r < ℓ := Nat.lt_of_lt_of_le (Nat.lt_succ_self ℓ_r) (Nat.le_trans (Nat.le_max_left _ _) hmr2)
  have hle_b : bound ≤ ℓ := Nat.le_trans (Nat.le_max_right _ _) hmr2
  have hne_r_ℓ : ℓ_r ≠ ℓ := Nat.ne_of_lt hlt_ℓr
  have hfresh_ℓ_l : S_l.Ω.FreshLoan ℓ := State.freshLoan_of_maxLoan_lt hlt_l
  have hfresh_ℓ_r : S_r.Ω.FreshLoan ℓ := State.freshLoan_of_maxLoan_lt hlt_r
  obtain ⟨Ω'_l, hupd_ℓ_l, hlook_ℓ_l⟩ := State.update_lookup_self hlook_l (.loanShr ℓ v_l)
  obtain ⟨Ω'_r_ℓ, hupd_ℓ_r, hlook_ℓ_r⟩ := State.update_lookup_self hlook_r (.loanShr ℓ v_r)
  have hlook'_r : Ω'_r.lookup h_r = some (.loanShr ℓ_r v_r) := State.lookup_of_update hupd_r
  refine ⟨.loanShr ℓ v_l, ℓ, Ω'_l, Or.inr ⟨hnot_l, hfresh_ℓ_l, rfl⟩, hupd_ℓ_l, ?_⟩
  intro x hv_l? hv_r? hx_l' hx_r' hev_l hev_r
  change Ω'_l (.var x) = none at hx_l'
  change Ω'_r (.var x) = none at hx_r'
  change EvalVal Ω'_l S_l.ρ (mkBor isShr ℓ τ_bor) hv_l? at hev_l
  change EvalVal Ω'_r S_r.ρ (mkBor isShr ℓ_r τ_bor) hv_r? at hev_r
  change StateRelEnv { Ω := Ω'_l.set (.var x) (mkBor isShr ℓ τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_l? }
                     { Ω := Ω'_r.set (.var x) (mkBor isShr ℓ_r τ_bor), ρ := S_r.ρ.setOpt (progVar x) hv_r? }
  have hx_l : S_l.Ω (.var x) = none := (State.update_eq_none_iff hlook_l hupd_ℓ_l (.var x)).mp hx_l'
  have hx_r : S_r.Ω (.var x) = none := (State.update_eq_none_iff hlook_r hupd_r (.var x)).mp hx_r'
  have hx_rℓ : Ω'_r_ℓ (.var x) = none := (State.update_eq_none_iff hlook_r hupd_ℓ_r (.var x)).mpr hx_r
  have hwf_l' : EnvState.WF { Ω := Ω'_l, ρ := S_l.ρ } :=
    hS_l.wrap_loanShr_uniq hlook_l hnot_l hfresh_ℓ_l hupd_ℓ_l huniq_l hne_step_l himm_l
  have hwf_rℓ : EnvState.WF { Ω := Ω'_r_ℓ, ρ := S_r.ρ } :=
    hS_r.wrap_loanShr_uniq hlook_r hnot_r hfresh_ℓ_r hupd_ℓ_r huniq_r hne_step_r himm_r
  have hwf_r' : EnvState.WF { Ω := Ω'_r, ρ := S_r.ρ } :=
    hS_r.wrap_loanShr_uniq hlook_r hnot_r hfresh_r hupd_r huniq_r hne_step_r himm_r
  obtain ⟨hv_m, hev_m⟩ := hwf_rℓ.exists_evalVal_mkBor_uniq isShr τ_bor hlook_ℓ_r (huniq_r.of_update hupd_ℓ_r)
  have hrel_ℓ : StateRelEnv
      { Ω := Ω'_l.set (.var x) (mkBor isShr ℓ τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_l? }
      { Ω := Ω'_r_ℓ.set (.var x) (mkBor isShr ℓ τ_bor), ρ := S_r.ρ.setOpt (progVar x) (some hv_m) } :=
    hstep ℓ hfresh_ℓ_l hfresh_ℓ_r hle_b Ω'_l Ω'_r_ℓ hupd_ℓ_l hupd_ℓ_r x hv_l? (some hv_m) hx_l' hx_rℓ hev_l hev_m
  -- rename `ℓ ↦ ℓ_r` on the right
  have hfresh_set_r : (Ω'_r_ℓ.set (.var x) (mkBor isShr ℓ τ_bor)).FreshLoan ℓ_r :=
    State.FreshLoan.set_of_false
      (State.freshLoan_of_update_loanShr_ne hfresh_r hlook_r hne_r_ℓ hupd_ℓ_r)
      (.var x) (mkBor_containsLoan isShr ℓ ℓ_r τ_bor hne_r_ℓ)
  have hne_root_r : h_r.root ≠ .id (.var x) := State.root_ne_id_of_lookup_of_eq_none hlook_r hx_r
  have hlook_set_r : (Ω'_r_ℓ.set (.var x) (mkBor isShr ℓ τ_bor)).lookup h_r = some (.loanShr ℓ v_r) := by
    rw [State.lookup_set_ne_root _ _ hne_root_r, hlook_ℓ_r]
  have hshr_set : (Ω'_r_ℓ.set (.var x) (mkBor isShr ℓ τ_bor)).containsLoanShr ℓ :=
    (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
      (State.AnyValTree.of_lookup hlook_set_r (by simp [Val.treeSum, fLoanShr]))
  have hno_lm_r : ¬ Ω'_r_ℓ.containsLoanMut ℓ := by
    intro hlm
    apply hfresh_ℓ_r; apply State.containsLoan_of_containsLoanMut
    rw [State.containsLoanMut_iff_anyValTree] at hlm ⊢
    rcases State.AnyValTree.of_update hupd_ℓ_r hlm with hΩ | hw
    · exact hΩ
    · simp only [Val.treeSum, fLoanMut, Nat.zero_add] at hw
      exact State.AnyValTree.of_lookup hlook_r hw
  have hno_bm_r : ¬ Ω'_r_ℓ.containsBorrowMut ℓ := by
    intro hbm
    apply hfresh_ℓ_r; apply State.containsLoan_of_containsBorrowMut
    rw [State.containsBorrowMut_iff_anyValTree] at hbm ⊢
    rcases State.AnyValTree.of_update hupd_ℓ_r hbm with hΩ | hw
    · exact hΩ
    · simp only [Val.treeSum, fBorMut, Nat.zero_add] at hw
      exact State.AnyValTree.of_lookup hlook_r hw
  have hvalid : (Ω'_r_ℓ.set (.var x) (mkBor isShr ℓ τ_bor)).ValidSubstLoan ℓ :=
    Or.inr ⟨hshr_set,
      State.not_containsLoanMut_set_of_false hno_lm_r (.var x) (mkBor_containsLoanMut isShr ℓ ℓ τ_bor),
      State.not_containsBorrowMut_set_of_false hno_bm_r (.var x) (mkBor_containsBorrowMut isShr ℓ ℓ τ_bor)⟩
  have hsubst_eq : (Ω'_r_ℓ.set (.var x) (mkBor isShr ℓ τ_bor)).substLoan ℓ_r ℓ =
      Ω'_r.set (.var x) (mkBor isShr ℓ_r τ_bor) := by
    rw [State.substLoan_set_comm, State.substLoan_of_update_loanShr_fresh hfresh_ℓ_r hlook_r hupd_ℓ_r hupd_r,
        mkBor_substLoan]
    simp
  have hs := StateRelEnv.substLoan
    (S_l := { Ω := Ω'_r_ℓ.set (.var x) (mkBor isShr ℓ τ_bor), ρ := S_r.ρ.setOpt (progVar x) (some hv_m) })
    hfresh_set_r hvalid
  dsimp only [EnvState.stepTo] at hs
  rw [hsubst_eq] at hs
  refine (hrel_ℓ.trans hs).close_except_var ?_ ?_ (AgreeExceptVar.refl x (some hv_m) S_r.ρ)
  · exact hwf_l'.set_fresh_mkBor isShr hx_l' (hwf_l'.findSharedLoanVal?_of_lookup_loanShr_uniq hlook_ℓ_l (huniq_l.of_update hupd_ℓ_l)) hty_l hev_l
  · exact hwf_r'.set_fresh_mkBor isShr hx_r' (hwf_r'.findSharedLoanVal?_of_lookup_loanShr_uniq hlook'_r (huniq_r.of_update hupd_r)) hty_r hev_r

/-- **Fresh-loan finisher (lifted `finish_sharedLoan_fresh`).** -/
theorem finish_sharedLoan_fresh_env
    (isShr : Bool) {τ_bor : Ty}
    {S_l S_r : EnvState} {Ω'_r : State} {h_l h_r : Hole} {v_l v_r : Val} {ℓ_r : Loan}
    (hS_l : S_l.WF) (hS_r : S_r.WF)
    (hnotAbs_l : h_l.insideAbs = Bool.false) (hnotShr_l : h_l.insideSharedValue = Bool.false)
    (hnotAbs_r : h_r.insideAbs = Bool.false) (hnotShr_r : h_r.insideSharedValue = Bool.false)
    (hlook_l : S_l.Ω.lookup h_l = some v_l)
    (hnot_l : ∀ ℓ₀ w, v_l ≠ .loanShr ℓ₀ w)
    (himm_l : v_l.canTakeImmBor = Bool.true)
    (hlook_r : S_r.Ω.lookup h_r = some v_r)
    (hnot_r : ∀ ℓ₀ w, v_r ≠ .loanShr ℓ₀ w)
    (himm_r : v_r.canTakeImmBor = Bool.true)
    (hty_l : EqUpToRegions τ_bor v_l.ty) (hty_r : EqUpToRegions τ_bor v_r.ty)
    (hfresh_r : S_r.Ω.FreshLoan ℓ_r)
    (hupd_r : S_r.Ω.update h_r (.loanShr ℓ_r v_r) = some Ω'_r)
    (bound : Nat)
    (hstep : ∀ ℓ : Loan, S_l.Ω.FreshLoan ℓ → S_r.Ω.FreshLoan ℓ → bound ≤ ℓ →
      ∀ Ω'_l Ω'_r_ℓ,
        S_l.Ω.update h_l (.loanShr ℓ v_l) = some Ω'_l →
        S_r.Ω.update h_r (.loanShr ℓ v_r) = some Ω'_r_ℓ →
        ValStateRelEnv (mkBor isShr ℓ τ_bor) (S_l.stepTo Ω'_l S_l.ρ)
                       (mkBor isShr ℓ τ_bor) (S_r.stepTo Ω'_r_ℓ S_r.ρ)) :
    ∃ v'_l ℓ_l Ω'_l,
      SharedLoanStep S_l.Ω v_l v'_l ℓ_l ∧
      S_l.Ω.update h_l v'_l = some Ω'_l ∧
      ValStateRelEnv (mkBor isShr ℓ_l τ_bor) (S_l.stepTo Ω'_l S_l.ρ)
                     (mkBor isShr ℓ_r τ_bor) (S_r.stepTo Ω'_r S_r.ρ) :=
  finish_sharedLoan_fresh_uniq_env isShr hS_l hS_r
    (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs_l) (Hole.ne_step_loanShr_of_not_insideSharedValue hnotShr_l)
    (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs_r) (Hole.ne_step_loanShr_of_not_insideSharedValue hnotShr_r)
    hlook_l hnot_l himm_l hlook_r hnot_r himm_r hty_l hty_r hfresh_r hupd_r bound hstep

/-! ## 4. Finisher for steps disjoint from the borrowed hole -/

/-- **Disjoint-step finisher (lifted `finish_shrResBorrow_disjoint`).** When the `StateRelEnv` step
does not change the value at `h` (`hlook_eq`), both the existing-loan and fresh-loan branches of
`SharedLoanStep` reduce to a single obligation `hlift` on states `Ω_a ≤ Ω_b` that both already
contain `.loanShr ℓ w` at `h`. -/
theorem finish_shrResBorrow_disjoint_env
    (isShr : Bool) {τ_bor : Ty}
    {S_l S_r : EnvState} {Ω'_r : State} {h : Hole} {v_l v_r v'_r : Val} {ℓ_r : Loan}
    (hS_l : S_l.WF) (hS_r : S_r.WF)
    (hnotAbs : h.insideAbs = Bool.false) (hnotShr : h.insideSharedValue = Bool.false)
    (hlook_l : S_l.Ω.lookup h = some v_l)
    (hlook_r : S_r.Ω.lookup h = some v_r)
    (hlook_eq : S_r.Ω.lookup h = S_l.Ω.lookup h)
    (himm_r : v_r.canTakeImmBor = Bool.true)
    (hty : EqUpToRegions τ_bor v_l.ty)
    (hloan_r : SharedLoanStep S_r.Ω v_r v'_r ℓ_r)
    (hupd_r : S_r.Ω.update h v'_r = some Ω'_r)
    (bound : Nat)
    (hlift : ∀ {ℓ : Loan} {w : Val} {Ω_a Ω_b : State} (x : Var) (hv_a? hv_b? : Option HLLC.Val),
      S_l.Ω.update h (.loanShr ℓ w) = some Ω_a →
      S_r.Ω.update h (.loanShr ℓ w) = some Ω_b →
      Ω_a.lookup h = some (.loanShr ℓ w) →
      Ω_b.lookup h = some (.loanShr ℓ w) →
      EnvState.WF { Ω := Ω_a, ρ := S_l.ρ } →
      EnvState.WF { Ω := Ω_b, ρ := S_r.ρ } →
      EqUpToRegions τ_bor w.ty →
      Ω_a (.var x) = none →
      Ω_b (.var x) = none →
      EvalVal Ω_a S_l.ρ (mkBor isShr ℓ τ_bor) hv_a? →
      EvalVal Ω_b S_r.ρ (mkBor isShr ℓ τ_bor) hv_b? →
      (Ω_a = S_l.Ω ∧ Ω_b = S_r.Ω ∨ w = v_l ∧ bound ≤ ℓ ∧ S_l.Ω.FreshLoan ℓ ∧ S_r.Ω.FreshLoan ℓ) →
      StateRelEnv { Ω := Ω_a.set (.var x) (mkBor isShr ℓ τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_a? }
                  { Ω := Ω_b.set (.var x) (mkBor isShr ℓ τ_bor), ρ := S_r.ρ.setOpt (progVar x) hv_b? }) :
    ∃ v'_l ℓ_l Ω'_l,
      SharedLoanStep S_l.Ω v_l v'_l ℓ_l ∧
      S_l.Ω.update h v'_l = some Ω'_l ∧
      ValStateRelEnv (mkBor isShr ℓ_l τ_bor) (S_l.stepTo Ω'_l S_l.ρ)
                     (mkBor isShr ℓ_r τ_bor) (S_r.stepTo Ω'_r S_r.ρ) := by
  have hv_eq : v_l = v_r := by
    rw [hlook_l] at hlook_eq; rw [hlook_eq] at hlook_r; exact Option.some.inj hlook_r
  subst hv_eq
  rcases hloan_r with ⟨w, rfl, rfl⟩ | ⟨hnot_r, hfresh_r, rfl⟩
  · have hupd_self_r := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_r
    rw [hupd_self_r] at hupd_r
    injection hupd_r with hEq; subst hEq
    have hupd_self_l := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_l
    refine ⟨.loanShr ℓ_r w, ℓ_r, S_l.Ω, Or.inl ⟨w, rfl, rfl⟩, hupd_self_l,
      fun x hv_a? hv_b? hx_l hx_r hev_l hev_r => ?_⟩
    exact hlift x hv_a? hv_b? hupd_self_l hupd_self_r hlook_l hlook_r hS_l hS_r hty hx_l hx_r hev_l hev_r
      (Or.inl ⟨rfl, rfl⟩)
  · refine finish_sharedLoan_fresh_env isShr hS_l hS_r hnotAbs hnotShr hnotAbs hnotShr hlook_l hnot_r himm_r
      hlook_r hnot_r himm_r hty hty hfresh_r hupd_r bound ?_
    intro ℓ hfl_l hfl_r hle Ω_a Ω_b hupd_a hupd_b x hv_a? hv_b? hx_a hx_b hev_a hev_b
    change Ω_a (.var x) = none at hx_a
    change Ω_b (.var x) = none at hx_b
    exact hlift x hv_a? hv_b? hupd_a hupd_b (State.lookup_of_update hupd_a) (State.lookup_of_update hupd_b)
      (hS_l.wrap_loanShr hlook_l hnot_r hfl_l hupd_a hnotAbs hnotShr himm_r)
      (hS_r.wrap_loanShr hlook_r hnot_r hfl_r hupd_b hnotAbs hnotShr himm_r)
      hty hx_a hx_b hev_a hev_b (Or.inr ⟨rfl, hle, hfl_l, hfl_r⟩)

/-! ## 5. Well-formedness after a `SharedLoanStep` -/

theorem SharedLoanStep.wf_and_lookup_uniq_env {S : EnvState} {h : Hole} {v v' : Val} {ℓ : Loan} {Ω' : State}
    (hS : S.WF) (huniq : h.UniqueAbsIn S.Ω) (hne_step : ∀ h', h ≠ .step h' .loanShr)
    (hlook : S.Ω.lookup h = some v) (himm : v.canTakeImmBor = Bool.true)
    (hloan : SharedLoanStep S.Ω v v' ℓ) (hupd : S.Ω.update h v' = some Ω') :
    EnvState.WF { Ω := Ω', ρ := S.ρ } ∧ ∃ w, Ω'.lookup h = some (.loanShr ℓ w) ∧ w.ty = v.ty ∧ h.UniqueAbsIn Ω' := by
  rcases hloan with ⟨w, rfl, rfl⟩ | ⟨hnot, hfresh, rfl⟩
  · rw [State.update_self_of_lookup_uniqueAbsIn huniq hlook] at hupd
    injection hupd with hEq; subst hEq
    exact ⟨hS, w, hlook, rfl, huniq⟩
  · exact ⟨hS.wrap_loanShr_uniq hlook hnot hfresh hupd huniq hne_step himm, v,
      State.lookup_of_update hupd, rfl, huniq.of_update hupd⟩

/-- After `SharedLoanStep` at a hole `h` outside abstractions and shared values, the resulting state
is well-formed and holds `.loanShr ℓ w` at `h` with `w.ty = v.ty`. -/
theorem SharedLoanStep.wf_and_lookup_env {S : EnvState} {h : Hole} {v v' : Val} {ℓ : Loan} {Ω' : State}
    (hS : S.WF) (hnotAbs : h.insideAbs = Bool.false) (hnotShr : h.insideSharedValue = Bool.false)
    (hlook : S.Ω.lookup h = some v) (himm : v.canTakeImmBor = Bool.true)
    (hloan : SharedLoanStep S.Ω v v' ℓ) (hupd : S.Ω.update h v' = some Ω') :
    EnvState.WF { Ω := Ω', ρ := S.ρ } ∧ ∃ w, Ω'.lookup h = some (.loanShr ℓ w) ∧ w.ty = v.ty := by
  obtain ⟨hwf, w, hlook', hty, _⟩ := hloan.wf_and_lookup_uniq_env hS
    (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs) (Hole.ne_step_loanShr_of_not_insideSharedValue hnotShr)
    hlook himm hupd
  exact ⟨hwf, w, hlook', hty⟩

theorem SharedLoanStep.exists_evalVal_mkBor_uniq_env {S : EnvState} {h : Hole} {v v' : Val} {ℓ : Loan} {Ω' : State}
    (hS : S.WF) (huniq : h.UniqueAbsIn S.Ω) (hne_step : ∀ h', h ≠ .step h' .loanShr)
    (hlook : S.Ω.lookup h = some v) (himm : v.canTakeImmBor = Bool.true)
    (hloan : SharedLoanStep S.Ω v v' ℓ) (hupd : S.Ω.update h v' = some Ω') (isShr : Bool) (τ : Ty) :
    ∃ hv?, EvalVal (S.stepTo Ω' S.ρ).Ω (S.stepTo Ω' S.ρ).ρ (mkBor isShr ℓ τ) hv? := by
  obtain ⟨hwf, w, hlook', _, huniq'⟩ := hloan.wf_and_lookup_uniq_env hS huniq hne_step hlook himm hupd
  obtain ⟨hv, hev⟩ := hwf.exists_evalVal_mkBor_uniq isShr τ hlook' huniq'
  exact ⟨some hv, hev⟩

theorem SharedLoanStep.exists_evalVal_mkBor_env {S : EnvState} {h : Hole} {v v' : Val} {ℓ : Loan} {Ω' : State}
    (hS : S.WF) (hnotAbs : h.insideAbs = Bool.false) (hnotShr : h.insideSharedValue = Bool.false)
    (hlook : S.Ω.lookup h = some v) (himm : v.canTakeImmBor = Bool.true)
    (hloan : SharedLoanStep S.Ω v v' ℓ) (hupd : S.Ω.update h v' = some Ω') (isShr : Bool) (τ : Ty) :
    ∃ hv?, EvalVal (S.stepTo Ω' S.ρ).Ω (S.stepTo Ω' S.ρ).ρ (mkBor isShr ℓ τ) hv? :=
  hloan.exists_evalVal_mkBor_uniq_env hS
    (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs) (Hole.ne_step_loanShr_of_not_insideSharedValue hnotShr)
    hlook himm hupd isShr τ

/-- Adjust the right-hand borrow type from `τ₁` to `τ₂` (equal up to regions) via `borrowCongr`. -/
theorem ValStateRelEnv.mkBor_congr (isShr : Bool) {ℓ_l ℓ_r : Loan} {τ₁ τ₂ : Ty}
    {S_l S_r : EnvState} {h_r : Hole} {w_r : Val}
    (hval : ValStateRelEnv (mkBor isShr ℓ_l τ₁) S_l (mkBor isShr ℓ_r τ₁) S_r)
    (hS_r : S_r.WF)
    (hlook_r : S_r.Ω.lookup h_r = some (.loanShr ℓ_r w_r))
    (huniq_r : h_r.UniqueAbsIn S_r.Ω)
    (hty₁ : EqUpToRegions τ₁ w_r.ty)
    (hty₂ : EqUpToRegions τ₂ w_r.ty)
    (hty₁₂ : EqUpToRegions τ₁ τ₂) :
    ValStateRelEnv (mkBor isShr ℓ_l τ₁) S_l (mkBor isShr ℓ_r τ₂) S_r := by
  obtain ⟨hv_m, hev_m⟩ := hS_r.exists_evalVal_mkBor_uniq isShr τ₁ hlook_r huniq_r
  refine hval.trans ?_ ⟨some hv_m, hev_m⟩
  intro x hv₀? hv₁? hx₀ hx₁ hev₀ hev₁
  have hlook_x : (S_r.Ω.set (.var x) (mkBor isShr ℓ_r τ₁)).lookup (.id (.var x)) =
      some (mkBor isShr ℓ_r τ₁) := by simp [State.lookup]
  have hupd_x : (S_r.Ω.set (.var x) (mkBor isShr ℓ_r τ₁)).update (.id (.var x)) (mkBor isShr ℓ_r τ₂) =
      some (S_r.Ω.set (.var x) (mkBor isShr ℓ_r τ₂)) := by simp [State.update, State.set_set_self]
  have hstep : StateRelEnv
      (S_r.stepTo (S_r.Ω.set (.var x) (mkBor isShr ℓ_r τ₁)) (S_r.ρ.setOpt (progVar x) hv₀?))
      (S_r.stepTo (S_r.Ω.set (.var x) (mkBor isShr ℓ_r τ₂)) (S_r.ρ.setOpt (progVar x) hv₀?)) := by
    cases isShr
    · exact StateRelEnv.borrowCongr (Or.inr ⟨rfl, rfl⟩) hlook_x hupd_x hty₁₂ trivial
    · exact StateRelEnv.borrowCongr (Or.inl ⟨rfl, rfl⟩) hlook_x hupd_x hty₁₂ trivial
  have hfind := hS_r.findSharedLoanVal?_of_lookup_loanShr_uniq hlook_r huniq_r
  exact hstep.close_except_var
    (hS_r.set_fresh_mkBor isShr hx₀ hfind hty₁ hev₀)
    (hS_r.set_fresh_mkBor isShr hx₁ hfind hty₂ hev₁)
    (AgreeExceptVar.refl x hv₀? S_r.ρ)

/-! ## 6. Shared-reborrow bottom-edge evaluation & environment helpers -/

/-- From `EvalVal Ω_a ρ w (some hv_w)`, produce `EvalHoleOrVal` at any hole `h_loan'` after
extending `Ω_a` at a fresh variable `x` with `mkBor isShr ℓ τ_bor` and setting `progVar x`. -/
theorem evalHoleOrVal_set_mkBor_of_evalVal (isShr : Bool) {τ_bor : Ty} {x : Var} {ℓ : Loan}
    {Ω_a : State} {ρ : HLLCEnv} {hv_a? : Option HLLC.Val} {w : Val} {hv_w : HLLC.Val}
    (hwf_a : EnvState.WF { Ω := Ω_a, ρ := ρ })
    (hx_a : Ω_a (.var x) = none)
    (hev_w : EvalVal Ω_a ρ w (some hv_w))
    (h_loan' : Hole) :
    EvalHoleOrVal (Ω_a.set (.var x) (mkBor isShr ℓ τ_bor)) (ρ.setOpt (progVar x) hv_a?) h_loan' w (some hv_w) := by
  have hev_wx : EvalVal (Ω_a.set (.var x) (mkBor isShr ℓ τ_bor)) (ρ.setOpt (progVar x) hv_a?) w (some hv_w) :=
    hev_w.congr_find_sym'
      (fun ℓ' u hf => (State.findSharedLoanVal?_set_mkBor isShr ℓ τ_bor hwf_a.uniqueLoanShr hx_a ℓ').symm ▸ hf)
      (fun σ => HLLCEnv.lookup?_setOpt_of_ne ρ (progVar_ne_symVar x σ).symm hv_a?)
  cases hh : holeToExprStateHLLC (Ω_a.set (.var x) (mkBor isShr ℓ τ_bor)) h_loan' with
  | none => exact .noneHole hh (EvalValDefault.of_evalVal_some hev_wx)
  | some _ => exact .someHole hh (EvalValWithPrev.of_evalVal_some hev_wx _)

/-- Framing `EvalVal S_l.Ω S_l.ρ w (some hv_w)` (where `w` is the inner value of an existing shared loan
`ℓ₀`) across wrapping a hole `h` in a fresh shared loan `ℓ`. -/
theorem evalVal_frame_wrap_loanShr {S_l : EnvState} {Ω'_l : State} {h : Hole} {v_l w : Val}
    {ℓ ℓ₀ : Loan} {hv_w : HLLC.Val}
    (hS_l : S_l.WF)
    (hwf'_l : EnvState.WF { Ω := Ω'_l, ρ := S_l.ρ })
    (hlook_l : S_l.Ω.lookup h = some v_l)
    (hupd_ℓ_l : S_l.Ω.update h (.loanShr ℓ v_l) = some Ω'_l)
    (huniq_l : h.UniqueAbsIn S_l.Ω)
    (hfl_l : S_l.Ω.FreshLoan ℓ)
    (hf₀ : S_l.Ω.findSharedLoanVal? ℓ₀ = some w)
    (hev_w : EvalVal S_l.Ω S_l.ρ w (some hv_w)) :
    EvalVal Ω'_l S_l.ρ w (some hv_w) := by
  have hpres : SharedLoansEvalPreserved S_l { Ω := Ω'_l, ρ := S_l.ρ } :=
    SharedLoansEvalPreserved.of_hole_update_sub (ρ₂ := S_l.ρ) hS_l hwf'_l.uniqueLoanShr
      hlook_l hupd_ℓ_l huniq_l (fun _ _ => rfl)
      (fun ℓ' _ hbor hfu => by
        have hne : ℓ ≠ ℓ' := fun he =>
          hfl_l (State.containsLoan_of_containsLoanShr (he ▸ hS_l.wf_Ω.borrowShrResHasLoan ℓ' hbor))
        simp [Val.findSharedLoan?, beq_false_of_ne hne, hfu])
      (.inr fun _ _ hev_u => .loanShr ℓ hev_u)
  exact hev_w.frame (S₂ := { Ω := Ω'_l, ρ := S_l.ρ }) (fun _ _ => rfl)
    (fun ℓ' hb => containsBorrowShrRes_of_findSharedLoanVal? hf₀ hb) hpres

/-- `AgreeExceptVar` for the post-environment of `reborrowSharedBorrow` / `reborrowSharedLoan`. -/
theorem agreeExceptVar_reborrow_env (x : Var) (hv_a? : Option HLLC.Val)
    (v_fresh : Val) (hv? : Option HLLC.Val) (absId : AbsId) (ρ : HLLCEnv) :
    AgreeExceptVar x hv_a?
      ((bindValSymsOptEnv v_fresh hv? ρ).set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))
      ((bindValSymsOptEnv v_fresh hv? (ρ.setOpt (progVar x) hv_a?)).set
        (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit)))) :=
  (bindValSymsOptEnv_agreeExceptVar v_fresh hv? (AgreeExceptVar.refl x hv_a? ρ)).set_ne
    (progVar_ne_backVar x absId).symm (.lam (tmpVar 0) (.val (.lit .unit)))

end LeanDev.LLBCSharp
