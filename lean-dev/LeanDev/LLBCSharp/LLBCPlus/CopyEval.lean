import LeanDev.LLBCSharp.LLBCPlus.MatchBranch

/-!
# Semantic (HLLC-evaluation) facts used by `copy_preserves_holds`

This file collects the purely *semantic* lemmas needed to lift `copy_preserves_holds`
(`LLBCPlus/Copy.lean`) to `EnvState`: immutable reads evaluate to projections of the root
variable's HLLC binding, copies preserve evaluation, and the HLLC bindings of program variables
are unchanged by every single-step `StateRelEnv` constructor.
-/

namespace LeanDev.LLBCSharp

/-- HLLC value of a place computed from the runtime environment alone: the projections of the
root variable's binding, with dereferences erased (references are erased in HLLC). -/
def placeHLLCVal (ρ : HLLCEnv) : Place → Option HLLC.Val
  | .var x _ => ρ.lookup? (progVar x)
  | .deref p => placeHLLCVal ρ p
  | .proj p .fst => fstHLLCOpt (placeHLLCVal ρ p)
  | .proj p .snd => sndHLLCOpt (placeHLLCVal ρ p)
  | .proj p .left => inlPrevHLLCOpt (placeHLLCVal ρ p)
  | .proj p .right => inrPrevHLLCOpt (placeHLLCVal ρ p)

private theorem evalVal_of_evalValWithPrev_noBot {Ω : State} {ρ : HLLCEnv} {v : Val}
    {prev? out? : Option HLLC.Val} (hno : v.hasNoBotLoanMutIgnored = Bool.true)
    (hev : EvalValWithPrev Ω ρ v prev? out?) : EvalVal Ω ρ v out? := by
  induction hev with
  | lit l _ => exact .lit l
  | sym σ τ _ => exact .sym σ τ
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.hasNoBotLoanMutIgnored, Bool.and_eq_true] at hno
    exact .pair (ih₀ hno.1) (ih₁ hno.2)
  | left τ _ ih => exact .left τ (ih hno)
  | right τ _ ih => exact .right τ (ih hno)
  | borrowMut ℓ _ ih => exact .borrowMut ℓ (ih hno)
  | loanShr ℓ _ ih => exact .loanShr ℓ (ih hno)
  | borrowShr τ _ hf he => exact .borrowShr τ hf he
  | borrowRes τ _ hf he => exact .borrowRes τ hf he
  | bot _ _ | loanMut _ _ _ | ignored _ _ => simp [Val.hasNoBotLoanMutIgnored] at hno

private theorem ResolvePlace.evalValWithPrev_placeHLLCVal {S : EnvState} (hS : S.WF) {k : Cap}
    {p : Place} {h : Hole} (hres : ResolvePlace S.Ω k p h) (hk : k = .imm) {u : Val}
    (hlook : S.Ω.lookup h = some u) (hnb : u.isBot = Bool.false) :
    ∃ hv, placeHLLCVal S.ρ p = some hv ∧ EvalValWithPrev S.Ω S.ρ u (some hv) (some hv) := by
  refine @ResolvePlace.rec S.Ω
    (fun k p h _ => k = .imm → ∀ u, S.Ω.lookup h = some u → u.isBot = Bool.false →
      ∃ hv, placeHLLCVal S.ρ p = some hv ∧ EvalValWithPrev S.Ω S.ρ u (some hv) (some hv))
    (fun k p h _ => k = .imm → ∀ u, S.Ω.lookup h = some u → u.isBot = Bool.false →
      ∃ hv, placeHLLCVal S.ρ p = some hv ∧ EvalValWithPrev S.Ω S.ρ u (some hv) (some hv))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres hk u hlook hnb
  · intro _ x _ _ _ u hl hnb_u
    exact hS.val_coherent (.var x) u hl hnb_u
  · intro _ p _ v₀ v₁ _ hlook_p ih hk' u hl _
    simp only [State.lookup, hlook_p, Option.some.injEq] at hl; subst hl
    obtain ⟨hv_p, hep, hevp⟩ := ih hk' _ hlook_p rfl
    generalize hout : (some hv_p : Option HLLC.Val) = out at hevp
    cases hevp with | @pair _ _ _ a? b? h₀ _ =>
      cases a? <;> cases b? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
      subst hout; exact ⟨_, by simp [placeHLLCVal, hep, fstHLLCOpt], h₀⟩
  · intro _ p _ v₀ v₁ _ hlook_p _ ih hk' u hl _
    simp only [State.lookup, hlook_p, Option.some.injEq] at hl; subst hl
    obtain ⟨hv_p, hep, hevp⟩ := ih hk' _ hlook_p rfl
    generalize hout : (some hv_p : Option HLLC.Val) = out at hevp
    cases hevp with | @pair _ _ _ a? b? _ h₁ =>
      cases a? <;> cases b? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
      subst hout; exact ⟨_, by simp [placeHLLCVal, hep, sndHLLCOpt], h₁⟩
  · intro _ p _ v₀ τ₁ _ hlook_p ih hk' u hl _
    simp only [State.lookup, hlook_p, Option.some.injEq] at hl; subst hl
    obtain ⟨hv_l, hel, hevl⟩ := ih hk' _ hlook_p rfl
    generalize hout : (some hv_l : Option HLLC.Val) = out at hevl
    cases hevl with | @left _ _ _ a? h₀ =>
      cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
      subst hout; exact ⟨_, by simp [placeHLLCVal, hel, inlPrevHLLCOpt], h₀⟩
  · intro _ p _ v₀ τ₀ _ hlook_p ih hk' u hl _
    simp only [State.lookup, hlook_p, Option.some.injEq] at hl; subst hl
    obtain ⟨hv_r, her, hevr⟩ := ih hk' _ hlook_p rfl
    generalize hout : (some hv_r : Option HLLC.Val) = out at hevr
    cases hevr with | @right _ _ _ a? h₀ =>
      cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
      subst hout; exact ⟨_, by simp [placeHLLCVal, her, inrPrevHLLCOpt], h₀⟩
  · intro _ p _ _ _ _ _ hlook_p ih hk' u hl _
    simp only [State.lookup, hlook_p, Option.some.injEq] at hl; subst hl
    obtain ⟨hv_b, heb, hevb⟩ := ih hk' _ hlook_p rfl
    cases hevb with | borrowMut _ h₀ => exact ⟨hv_b, heb, h₀⟩
  · intro p h₀ h_loan ℓ τ_b v₀ _ hlook_b hloan ih _ u hl _
    rw [hloan] at hl; injection hl with hu; subst hu
    obtain ⟨hv_b, heb, hevb⟩ := ih rfl _ hlook_b rfl
    cases hevb with | borrowShr _ _ hfind heval_w =>
      have hfind₀ := State.findSharedLoanVal?_of_lookup_loanShr
        (hS.uniqueLoanShr ℓ) hloan (hS.wf_Ω.allUniqueAbs.uniqueAbsIn h_loan)
      rw [hfind₀] at hfind; injection hfind with hw; subst hw
      exact ⟨hv_b, heb, .loanShr ℓ (EvalValWithPrev.of_evalVal_some heval_w (some hv_b))⟩
  · intro _ _ _ _ ih; exact ih
  · intro p _ _ _ _ hlook_p ih _ u hl _
    simp only [State.lookup, hlook_p, Option.some.injEq] at hl; subst hl
    obtain ⟨hv_l, hel, hevl⟩ := ih rfl _ hlook_p rfl
    cases hevl with | loanShr _ h₀ => exact ⟨hv_l, hel, h₀⟩

/-- (H1) In a well-formed bundled state, an immutably read value with no dead leaves evaluates to
the HLLC projection of its root variable's binding (dereferences of shared borrows chase to the
shared loan's value, which is exactly what `EvalVal` does for `.borrowShr`). -/
theorem ReadPlace.evalVal_placeHLLCVal {S : EnvState} (hS : S.WF) {p : Place} {v : Val}
    (hread : ReadPlace S.Ω .imm p v) (hno : v.hasNoBotLoanMutIgnored = Bool.true) :
    ∃ hv, placeHLLCVal S.ρ p = some hv ∧ EvalVal S.Ω S.ρ v (some hv) := by
  obtain ⟨hres, hlook, _⟩ := hread
  have hnb : v.isBot = Bool.false := by
    cases v <;> simp_all [Val.hasNoBotLoanMutIgnored, Val.isBot]
  obtain ⟨hv, hp, hevp⟩ := hres.evalValWithPrev_placeHLLCVal hS rfl hlook hnb
  exact ⟨hv, hp, evalVal_of_evalValWithPrev_noBot hno hevp⟩

/-- (H3) The environment produced by a copy agrees with the source environment away from the
fresh symbolic variables of the copy. -/
theorem CopyValEnv.lookup?_eq_of_not_containsSym {m : SymMode} {S : EnvState} {v v' : Val}
    {ρ' : HLLCEnv} (hcopy : CopyValEnv m S v v' ρ') {z : Var}
    (hz : ∀ σ, v'.containsSym σ = Bool.true → z ≠ symVar σ) :
    ρ'.lookup? z = S.ρ.lookup? z := by
  induction hcopy with
  | scalar _ _ | sharedBorrow _ _ _ => rfl
  | sharedLoan _ ih => exact ih hz
  | sumLeft _ ih | sumRight _ ih =>
    exact ih (fun σ hσ => hz σ (by simpa [Val.containsSym] using hσ))
  | pair _ _ _ ih₀ ih₁ =>
    exact (ih₁ (fun σ hσ => hz σ (by simp [Val.containsSym, hσ]))).trans
      (ih₀ (fun σ hσ => hz σ (by simp [Val.containsSym, hσ])))
  | @sym _ _ σ' _ _ _ _ _ =>
    have hne : z ≠ symVar σ' := hz σ' (by simp [Val.containsSym])
    simp [HLLCEnv.lookup?_set, hne]

/-- Every symbolic variable occurring in the result of a copy is fresh in the source state. -/
theorem CopyValEnv.freshSym_of_containsSym {m : SymMode} {S : EnvState} {v v' : Val}
    {ρ' : HLLCEnv} (hcopy : CopyValEnv m S v v' ρ') {σ : SymId}
    (hσ : v'.containsSym σ = Bool.true) : S.Ω.FreshSym σ := by
  induction hcopy with
  | scalar _ _ | sharedBorrow _ _ _ => simp [Val.containsSym] at hσ
  | sharedLoan _ ih => exact ih hσ
  | sumLeft _ ih | sumRight _ ih => exact ih (by simpa [Val.containsSym] using hσ)
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Val.containsSym, Bool.or_eq_true] at hσ
    exact hσ.elim ih₀ ih₁
  | @sym _ _ σ' _ _ _ hfresh _ =>
    simp only [Val.containsSym, beq_iff_eq] at hσ
    subst hσ
    exact hfresh

/-- (H2) Copying preserves HLLC evaluation: the copy evaluates (in the extended environment) to
the same HLLC value as the source. The source must only mention symbolic variables of the state
(otherwise a freshly chosen copy symbol could shadow a symbol of the source). -/
theorem CopyValEnv.evalVal_copy {m : SymMode} {S : EnvState} {v v' : Val} {ρ' : HLLCEnv}
    {hv : HLLC.Val}
    (hcopy : CopyValEnv m S v v' ρ')
    (hvin : ∀ σ, v.containsSym σ = Bool.true → ¬ S.Ω.FreshSym σ)
    (hev : EvalVal S.Ω S.ρ v (some hv)) :
    EvalVal S.Ω ρ' v' (some hv) := by
  induction hcopy generalizing hv with
  | scalar _ _ | sharedBorrow _ _ _ => exact hev
  | sharedLoan _ ih =>
    cases hev with
    | loanShr _ hev₀ => exact ih (fun σ hσ => hvin σ (by simpa [Val.containsSym] using hσ)) hev₀
  | @sumLeft _ _ _ τ₁ _ _ ih =>
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev with
    | @left _ _ hv? hev₀ =>
      cases hv? <;> simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq] at hout
      subst hout
      exact .left τ₁ (ih (fun σ hσ => hvin σ (by simpa [Val.containsSym] using hσ)) hev₀)
  | @sumRight _ _ _ τ₀ _ _ ih =>
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev with
    | @right _ _ hv? hev₀ =>
      cases hv? <;> simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq] at hout
      subst hout
      exact .right τ₀ (ih (fun σ hσ => hvin σ (by simpa [Val.containsSym] using hσ)) hev₀)
  | @pair S v₀ v'₀ v₁ v'₁ ρ₁ ρ₂ hcopy₀ hcopy₁ hdisj ih₀ ih₁ =>
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev with
    | @pair _ _ hv₀? hv₁? hev₀ hev₁ =>
      cases hv₀? <;> cases hv₁? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
      subst hout
      rename_i a b
      have hvin₀ : ∀ σ, v₀.containsSym σ = Bool.true → ¬ S.Ω.FreshSym σ :=
        fun σ hσ => hvin σ (by simp [Val.containsSym, hσ])
      have hvin₁ : ∀ σ, v₁.containsSym σ = Bool.true → ¬ S.Ω.FreshSym σ :=
        fun σ hσ => hvin σ (by simp [Val.containsSym, hσ])
      have hsym₁ : ∀ σ, ¬ S.Ω.FreshSym σ → S.ρ.lookup? (symVar σ) = ρ₁.lookup? (symVar σ) :=
        fun σ hnot => (hcopy₀.lookup?_eq_of_not_containsSym (fun σ' hσ' heq => by
          have e := symVar_inj.mp heq; subst e
          exact hnot (hcopy₀.freshSym_of_containsSym hσ'))).symm
      have hev₁' : EvalVal S.Ω ρ₁ v₁ (some b) := hev₁.congr_sym hvin₁ hsym₁
      have ih₁' : EvalVal S.Ω ρ₂ v'₁ (some b) := ih₁ hvin₁ hev₁'
      have ih₀' : EvalVal S.Ω ρ₂ v'₀ (some a) := by
        refine (ih₀ hvin₀ hev₀).congr_find_and_sym (fun _ => rfl) (fun σ hσ => ?_) (fun ℓ w σ hfind hσ => ?_)
        · exact hcopy₁.lookup?_eq_of_not_containsSym (fun σ' hσ' heq => by
            have := hdisj σ hσ; rw [symVar_inj.mp heq] at this; rw [this] at hσ'; cases hσ')
        · exact hcopy₁.lookup?_eq_of_not_containsSym (fun σ' hσ' heq => by
            have hfr := hcopy₁.freshSym_of_containsSym hσ'
            have e := symVar_inj.mp heq; subst e
            exact hfr (EnvState.containsSym_of_findSharedLoanVal? hfind hσ))
      exact .pair ih₀' ih₁'
  | @sym S σ σ' τ hv₀ _ _ hlook_ρ =>
    generalize hout : (some hv : Option HLLC.Val) = out at hev ⊢
    cases hev
    rw [hlook_ρ]
    simpa [HLLCEnv.lookup?_set] using
      EvalVal.sym (Ω := S.Ω) (ρ := S.ρ.set (symVar σ') hv₀) σ' τ

/-- Specialization of `CopyValEnv.evalVal_copy` when the source value is read from a place in `S.Ω`
(so its symbolic variables automatically belong to `S.Ω`). -/
theorem CopyValEnv.evalVal_copy_of_readPlace {m : SymMode} {S : EnvState} {k : Cap} {p : Place}
    {v v' : Val} {ρ' : HLLCEnv} {hv : HLLC.Val}
    (hread : ReadPlace S.Ω k p v)
    (hcopy : CopyValEnv m S v v' ρ')
    (hev : EvalVal S.Ω S.ρ v (some hv)) :
    EvalVal S.Ω ρ' v' (some hv) := by
  obtain ⟨_, hlook, _⟩ := hread
  exact hcopy.evalVal_copy (fun _ hσ hf => hf (State.containsSym_of_lookup_any hlook hσ)) hev

/-- (H4) Two evaluations of the same value to the same HLLC result agree on the bindings of the
symbolic variables occurring (syntactically) in the value. -/
theorem EvalVal.lookup?_symVar_eq_of_eq {Ω₀ Ω₁ : State} {ρ₀ ρ₁ : HLLCEnv} {v : Val}
    {hv : HLLC.Val}
    (h₀ : EvalVal Ω₀ ρ₀ v (some hv)) (h₁ : EvalVal Ω₁ ρ₁ v (some hv)) {σ : SymId}
    (hσ : v.containsSym σ = Bool.true) :
    ρ₀.lookup? (symVar σ) = ρ₁.lookup? (symVar σ) := by
  generalize hout₀ : (some hv : Option HLLC.Val) = out₀ at h₀
  generalize hout₁ : (some hv : Option HLLC.Val) = out₁ at h₁
  induction h₀ generalizing hv out₁ with
  | lit _ | borrowShr _ _ _ | borrowRes _ _ _ | bot _ | loanMut _ _ | ignored _ =>
    simp [Val.containsSym] at hσ
  | sym σ' τ =>
    simp only [Val.containsSym, beq_iff_eq] at hσ
    subst hσ
    cases h₁
    exact hout₀.symm.trans hout₁
  | @pair v₀ v₁ hv₀? hv₁? _ _ ih₀ ih₁ =>
    cases h₁ with
    | @pair _ _ hv₀?' hv₁?' g₀ g₁ =>
      cases hv₀? <;> cases hv₁? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout₀
      cases hv₀?' <;> cases hv₁?' <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout₁
      rw [hout₀] at hout₁
      simp only [HLLC.Val.pair.injEq] at hout₁
      obtain ⟨e₀, e₁⟩ := hout₁
      subst e₀ e₁
      simp only [Val.containsSym, Bool.or_eq_true] at hσ
      rcases hσ with hσ₀ | hσ₁
      · exact ih₀ hσ₀ rfl _ rfl g₀
      · exact ih₁ hσ₁ rfl _ rfl g₁
  | @left v₀ τ hv? _ ih =>
    cases h₁ with
    | @left _ _ hv?' g =>
      cases hv? <;> simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq] at hout₀
      cases hv?' <;> simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq] at hout₁
      rw [hout₀] at hout₁
      simp only [HLLC.Val.inl.injEq] at hout₁
      subst hout₁
      exact ih (by simpa [Val.containsSym] using hσ) rfl _ rfl g
  | @right v₀ τ hv? _ ih =>
    cases h₁ with
    | @right _ _ hv?' g =>
      cases hv? <;> simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq] at hout₀
      cases hv?' <;> simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq] at hout₁
      rw [hout₀] at hout₁
      simp only [HLLC.Val.inr.injEq] at hout₁
      subst hout₁
      exact ih (by simpa [Val.containsSym] using hσ) rfl _ rfl g
  | borrowMut _ _ ih =>
    cases h₁ with
    | borrowMut _ g => exact ih hσ hout₀ _ hout₁ g
  | loanShr _ _ ih =>
    cases h₁ with
    | loanShr _ g => exact ih hσ hout₀ _ hout₁ g

/-- (H5) Sources and results of `CopyVal` have no dead leaves. -/
theorem CopyVal.hasNoBotLoanMutIgnored {m : SymMode} {Ω : State} {v v' : Val}
    (hcopy : CopyVal m Ω v v') :
    v.hasNoBotLoanMutIgnored = Bool.true ∧ v'.hasNoBotLoanMutIgnored = Bool.true := by
  induction hcopy with
  | scalar _ | sharedBorrow _ _ | sym _ _ => exact ⟨rfl, rfl⟩
  | sharedLoan _ ih => exact ⟨by simpa [Val.hasNoBotLoanMutIgnored] using ih.1, ih.2⟩
  | sumLeft _ ih | sumRight _ ih =>
    exact ⟨by simpa [Val.hasNoBotLoanMutIgnored] using ih.1,
      by simpa [Val.hasNoBotLoanMutIgnored] using ih.2⟩
  | pair _ _ _ ih₀ ih₁ =>
    exact ⟨by simp [Val.hasNoBotLoanMutIgnored, ih₀.1, ih₁.1],
      by simp [Val.hasNoBotLoanMutIgnored, ih₀.2, ih₁.2]⟩

/-- (H6a) `StateRelEnv.moveValue` leaves the HLLC bindings of all live program variables
unchanged (the refresh of the root variable of `h` recomputes exactly its previous binding). -/
theorem StateRelEnv.moveValue_lookup?_progVar_eq {S_l : EnvState} {Ω₁ : State} {h : Hole}
    {v : Val} {u : Unnamed} {τ : Ty} {hv? : Option HLLC.Val} {ρ' : HLLCEnv}
    (hS_l : S_l.WF)
    (hlook : S_l.lookup h = some v)
    (hnoOuterLoan : v.hasOuterLoan = Bool.false)
    (hnotInBor : h.insideBorrowedValue = Bool.false)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hupd : S_l.Ω.update h (.bot τ) = some Ω₁)
    (hfresh : Ω₁ (.unnamed u) = none)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h v hv?)
    (href : RefreshHoleRootEnv (Ω₁.set (.unnamed u) v) h (S_l.ρ.setOpt (anonVar u) hv?) ρ')
    (hsize : v.sizeof = τ.sizeof)
    (hnotBot : v.isBot = Bool.false)
    (hty : EqUpToRegions (stateValTy S_l.Ω v) τ)
    {y : Var} {w_l : Val} (hy : S_l.Ω (.var y) = some w_l) (hnb : w_l.isBot = Bool.false) :
    ρ'.lookup? (progVar y) = S_l.ρ.lookup? (progVar y) := by
  let _ := hnoOuterLoan; let _ := hnotInAbs; let _ := heval
  let _ := hsize; let _ := hnotBot; let _ := hty
  let ρ_base := S_l.ρ.setOpt (anonVar u) hv?
  have hbase : ρ_base.lookup? (progVar y) = S_l.ρ.lookup? (progVar y) :=
    HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (progVar_ne_anonVar y u) hv?
  cases href with
  | noneRoot _ => exact hbase
  | @someRoot id₀ _ hroot hr =>
    by_cases hid : id₀ = .var y
    · subst hid
      cases hr with
      | inactive _ => exact hbase
      | @active w hv_upd? hlook_w _ heval_w =>
        let S_set : EnvState := { Ω := Ω₁.set (.unnamed u) v, ρ := ρ_base }
        have hsym : ∀ σ, S_set.ρ.lookup? (symVar σ) = S_l.ρ.lookup? (symVar σ) :=
          fun σ => HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_symVar u σ).symm hv?
        have hshr : SharedLoansEvalPreserved S_l S_set :=
          SharedLoansEvalPreserved.of_findSharedLoanVal?_eq (fun σ _ => hsym σ) (fun ℓ _ =>
            findSharedLoanVal?_hole_relocate hS_l.wf_Ω.allUniqueAbs hS_l.uniqueLoanShr
              (insideSharedValue_of_insideBorrowedValue_false hnotInBor) hlook hupd hfresh
              rfl (Nat.le_refl _) rfl)
        have hw₁ : Ω₁ (.var y) = some w := by
          simpa [State.set_ne] using hlook_w
        obtain ⟨hv₀, hlook_ρ, hev₁⟩ := hS_l.val_coherent (.var y) w_l hy hnb
        have hev₂ : EvalValWithPrev S_set.Ω S_set.ρ w (some hv₀) (some hv₀) :=
          evalValWithPrev_root_of_hole_update_tgt hroot hlook hupd hy hw₁ hlook_ρ hev₁
            hshr (fun σ _ => hsym σ) (fun hv_u _ _ => .bot τ (some hv_u))
        have hprev : ρ_base.lookup? (identToHLLC (.var y)) = some hv₀ := hbase.trans hlook_ρ
        rw [hprev] at heval_w
        cases heval_w.det hev₂
        simpa [identToHLLC, HLLCEnv.setOpt] using hlook_ρ.symm
    · exact (hr.lookup?_ne (fun hc => hid (identToHLLC_inj.mp hc.symm))).trans hbase

/-- (H6b) `StateRelEnv.freshMutLoan` leaves the HLLC bindings of all live program variables
unchanged. -/
theorem StateRelEnv.freshMutLoan_lookup?_progVar_eq {S_l : EnvState} {Ω₁ : State} {h : Hole}
    {v : Val} {ℓ : Loan} {τ : Ty} {u : Unnamed} {hv? : Option HLLC.Val} {ρ' : HLLCEnv}
    (hS_l : S_l.WF)
    (hlook : S_l.lookup h = some v)
    (hfreshLoan : S_l.FreshLoan ℓ)
    (hupd : S_l.Ω.update h (.loanMut ℓ τ) = some Ω₁)
    (hfreshAnon : Ω₁ (.unnamed u) = none)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h v hv?)
    (href : RefreshHoleRootEnv (Ω₁.set (.unnamed u) (.borrowMut ℓ v)) h
      (initFreshMutLoanRootEnv h v τ (S_l.ρ.setOpt (anonVar u) hv?)) ρ')
    (hsize : v.sizeof = τ.sizeof)
    (hnotInShr : h.insideSharedValue = Bool.false)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hty : EqUpToRegions (stateValTy S_l.Ω v) τ)
    {y : Var} {w_l : Val} (hy : S_l.Ω (.var y) = some w_l) (hnb : w_l.isBot = Bool.false) :
    ρ'.lookup? (progVar y) = S_l.ρ.lookup? (progVar y) := by
  let _ := hfreshLoan; let _ := heval; let _ := hsize; let _ := hnotInAbs; let _ := hty
  let ρ_base := initFreshMutLoanRootEnv h v τ (S_l.ρ.setOpt (anonVar u) hv?)
  have hbase : ρ_base.lookup? (progVar y) = S_l.ρ.lookup? (progVar y) := by
    have hu_ne : (S_l.ρ.setOpt (anonVar u) hv?).lookup? (progVar y) = S_l.ρ.lookup? (progVar y) :=
      HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (progVar_ne_anonVar y u) hv?
    cases h with
    | id id_r =>
      dsimp only [ρ_base, initFreshMutLoanRootEnv]
      split
      · rename_i hbot
        have hne_id : progVar y ≠ identToHLLC id_r := fun hc => by
          change identToHLLC (.var y) = identToHLLC id_r at hc
          have heq := identToHLLC_inj.mp hc; subst heq
          change S_l.Ω (.var y) = some v at hlook
          rw [hy] at hlook; injection hlook with hw; subst hw
          rw [hnb] at hbot; cases hbot
        simpa [HLLCEnv.lookup?_set, hne_id] using hu_ne
      · exact hu_ne
    | _ => exact hu_ne
  cases href with
  | noneRoot _ => exact hbase
  | @someRoot id₀ _ hroot hr =>
    by_cases hid : id₀ = .var y
    · subst hid
      cases hr with
      | inactive _ => exact hbase
      | @active w hv_upd? hlook_w _ heval_w =>
        let S_set : EnvState := { Ω := Ω₁.set (.unnamed u) (.borrowMut ℓ v), ρ := ρ_base }
        have hsym : ∀ σ, S_set.ρ.lookup? (symVar σ) = S_l.ρ.lookup? (symVar σ) := fun σ =>
          (initFreshMutLoanRootEnv_lookup?_symVar h v τ _ σ).trans
            (HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (anonVar_ne_symVar u σ).symm hv?)
        have hshr : SharedLoansEvalPreserved S_l S_set :=
          SharedLoansEvalPreserved.of_findSharedLoanVal?_eq (fun σ _ => hsym σ) (fun ℓ' _ =>
            findSharedLoanVal?_hole_relocate hS_l.wf_Ω.allUniqueAbs hS_l.uniqueLoanShr
              hnotInShr hlook hupd hfreshAnon rfl (Nat.le_refl _) rfl)
        have hw₁ : Ω₁ (.var y) = some w := by
          simpa [State.set_ne] using hlook_w
        obtain ⟨hv₀, hlook_ρ, hev₁⟩ := hS_l.val_coherent (.var y) w_l hy hnb
        have hev₂ : EvalValWithPrev S_set.Ω S_set.ρ w (some hv₀) (some hv₀) :=
          evalValWithPrev_root_of_hole_update_tgt hroot hlook hupd hy hw₁ hlook_ρ hev₁
            hshr (fun σ _ => hsym σ) (fun hv_u _ _ => .loanMut ℓ τ (some hv_u))
        have hprev : ρ_base.lookup? (identToHLLC (.var y)) = some hv₀ := hbase.trans hlook_ρ
        rw [hprev] at heval_w
        cases heval_w.det hev₂
        simpa [identToHLLC, HLLCEnv.setOpt] using hlook_ρ.symm
    · exact (hr.lookup?_ne (fun hc => hid (identToHLLC_inj.mp hc.symm))).trans hbase

end LeanDev.LLBCSharp
