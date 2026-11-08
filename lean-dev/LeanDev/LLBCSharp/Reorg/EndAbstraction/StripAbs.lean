import LeanDev.LLBCSharp.Reorg.EndAbstraction.Reborrow
import LeanDev.LLBCSharp.Reorg.EndSharedLoan
import LeanDev.LLBCSharp.Reorg.EndMutBorrow

namespace LeanDev.LLBCSharp

theorem ReleaseAbsValsHLLC.containsLoanShr_false {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) {w : Val} (hw : w ∈ vs) (ℓ : Loan) :
    w.containsLoanShr ℓ = Bool.false := by
  induction hrel with
  | nil _ => nomatch hw
  | plain hp _ ih =>
    rcases List.mem_cons.mp hw with rfl | hw'
    · cases hc : w.containsLoanShr ℓ with
      | false => rfl
      | true =>
        have h := Val.containsLoan_of_containsLoanShr hc
        rw [Val.containsLoan_false_of_hasNoLoansOrBorrows hp ℓ] at h
        contradiction
    · exact ih hw'
  | sharedBorrow _ _ ih =>
    rcases List.mem_cons.mp hw with rfl | hw'
    · rfl
    · exact ih hw'
  | @mutBorrow _ _ ℓ' v' _ _ _ _ _ _ _ _ _ _ _ hp ih =>
    rcases List.mem_cons.mp hw with rfl | hw'
    · cases hc : v'.containsLoanShr ℓ with
      | false => exact hc
      | true =>
        have h := Val.containsLoan_of_containsLoanShr hc
        rw [Val.containsLoan_false_of_hasNoLoansOrBorrows
          (Val.hasNoLoansOrBorrows_of_isPlainOrIgnored hp) ℓ] at h
        contradiction
    · exact ih hw'

theorem Val.containsLoanShr_of_lookup {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hcon : u.containsLoanShr ℓ = Bool.true) :
    v.containsLoanShr ℓ = Bool.true := by
  induction vh generalizing u with
  | here =>
    simp [lookup] at hlook; subst hlook; exact hcon
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      exact ih hpair (by simp [containsLoanShr, hcon])
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      exact ih hpair (by simp [containsLoanShr, hcon])
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; cases hlook
      exact ih hleft hcon
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; cases hlook
      exact ih hright hcon
    · split at hlook <;> try contradiction
      rename_i ℓ₀ v₀ hbor; cases hlook
      exact ih hbor hcon
    · split at hlook <;> try contradiction
      rename_i ℓ₀ v₀ hloan; cases hlook
      exact ih hloan (by simp [containsLoanShr, hcon])

theorem Val.containsLoanMut_of_lookup {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hcon : u.containsLoanMut ℓ = Bool.true) :
    v.containsLoanMut ℓ = Bool.true := by
  induction vh generalizing u with
  | here =>
    simp [lookup] at hlook; subst hlook; exact hcon
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      exact ih hpair (by simp [containsLoanMut, hcon])
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      exact ih hpair (by simp [containsLoanMut, hcon])
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; cases hlook
      exact ih hleft hcon
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; cases hlook
      exact ih hright hcon
    · split at hlook <;> try contradiction
      rename_i ℓ₀ v₀ hbor; cases hlook
      exact ih hbor hcon
    · split at hlook <;> try contradiction
      rename_i ℓ₀ v₀ hloan; cases hlook
      exact ih hloan hcon

theorem Hole.root_absId?_ne_some_of_lookup_loanMut
    {Ω : State} {A : RegionAbs} {h : Hole} {ℓ : Loan} {τ : Ty} {Ω' : State}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hlook : Ω.lookup h = some (.loanMut ℓ τ))
    (hA : Ω.findAbs? A.absId = some A)
    (hrel : ReleaseAbsValsHLLC (Ω.removeAbs A.absId) A.vals Ω' pairs shrPairs) :
    h.root.absId? ≠ some A.absId := by
  intro heq
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  cases hr : h.root with
  | id i =>
    rw [hr] at heq; simp [HoleRoot.absId?] at heq
  | abs absId idx =>
    rw [hr] at heq h_eq
    simp only [HoleRoot.absId?, Option.some.injEq] at heq
    subst heq
    simp only [Hole.ofRoot] at h_eq
    rw [h_eq] at hlook
    cases hlook₀ : Ω.lookup (.abs A.absId idx) with
    | none =>
      rw [State.lookup_append_none hlook₀] at hlook; contradiction
    | some w =>
      rw [State.lookup_append hlook₀] at hlook
      simp only [State.lookup] at hlook₀
      rw [hA] at hlook₀; simp only at hlook₀
      have hw_mem : w ∈ A.vals := List.mem_of_getElem? hlook₀
      have hcon := Val.containsLoanMut_of_lookup (ℓ := ℓ) hlook (by simp [Val.containsLoanMut])
      have hfalse := hrel.containsLoanMut_false hw_mem ℓ
      rw [hfalse] at hcon
      contradiction

/-- `ReorgEnv.endAbstraction` commutes across `StateRelMEnv.freshSharedBorrow`. -/
theorem endAbstraction_comm_freshSharedBorrow {S_l : EnvState} {Ω'_r : State} {h : Hole}
    {ℓ : Loan} {v : Val} {u : Unnamed} {τ : Ty} {hv? : Option HLLC.Val} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ρ'_r : HLLCEnv}
    (hS_l : S_l.WF)
    (hlook : S_l.lookup h = some (.loanShr ℓ v))
    (hfreshAnon : S_l (.unnamed u) = Option.none)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h v hv?)
    (hty : EqUpToRegions v.ty τ)
    (hA : (S_l.stepTo (S_l.Ω.set (.unnamed u) (.borrowShr ℓ τ)) (S_l.ρ.setOpt (anonVar u) hv?)).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsValsHLLC ((S_l.Ω.set (.unnamed u) (.borrowShr ℓ τ)).removeAbs A.absId) A.vals Ω'_r pairs shrPairs)
    (happly : ApplyReleaseAbsValsEnv ((S_l.Ω.set (.unnamed u) (.borrowShr ℓ τ)).removeAbs A.absId)
      A.absId (S_l.ρ.setOpt (anonVar u) hv?) pairs shrPairs ρ'_r)
    (huniqA : (S_l.stepTo (S_l.Ω.set (.unnamed u) (.borrowShr ℓ τ)) (S_l.ρ.setOpt (anonVar u) hv?)).UniqueAbsAt A.absId) :
    ∃ S'_l, IsEndAbstractionAt A.absId S_l S'_l ∧
      StateRelMEnv 0 S'_l ((S_l.stepTo (S_l.Ω.set (.unnamed u) (.borrowShr ℓ τ)) (S_l.ρ.setOpt (anonVar u) hv?)).stepTo Ω'_r ρ'_r) := by
  let S_r := S_l.stepTo (S_l.Ω.set (.unnamed u) (.borrowShr ℓ τ)) (S_l.ρ.setOpt (anonVar u) hv?)
  have hS_r : S_r.WF := (StateRelMEnv.freshSharedBorrow hlook hfreshAnon heval hty).preserves_wf hS_l
  have hA_l : S_l.findAbs? A.absId = some A := hA
  have huniqA_l : S_l.UniqueAbsAt A.absId := huniqA
  let bound := max u h.root.unnamedId
  obtain ⟨Ω'_min, p_min, sp_min, ρ'_min, hmin, ha_min, hrel_min⟩ :=
    ReleaseAbsValsHLLC.exists_min_rel hS_r hA huniqA hrel_vals happly bound
  have hS'_min : (S_r.stepTo Ω'_min ρ'_min).WF :=
    ReorgEnv.preserves_wf hS_r (.endAbstraction (Or.inl rfl) hA hmin.to_releaseAbsValsHLLC ha_min huniqA)
  dsimp only [S_r, EnvState.stepTo] at hmin; rw [State.removeAbs_set] at hmin
  obtain ⟨Ω'_l, hmin_l, rfl⟩ := hmin.pullback_set hfreshAnon (Nat.le_max_left u h.root.unnamedId)
  have hrel_vals_l := hmin_l.to_releaseAbsValsHLLC
  have hne : h.root.absId? ≠ some A.absId :=
    Hole.root_absId?_ne_some_of_lookup_loanShr hlook hA_l hrel_vals_l
  obtain ⟨ρ'_l, ha_l⟩ := ApplyReleaseAbsValsEnv.exists_of_wf hS_l hA_l hrel_vals_l
  have hend_l : IsEndAbstractionAt A.absId S_l (S_l.stepTo Ω'_l ρ'_l) :=
    .step hA_l hrel_vals_l ha_l huniqA_l
  have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hend_l.toReorg
  have hlook'_l : (S_l.stepTo Ω'_l ρ'_l).lookup h = some (.loanShr ℓ v) := by
    change Ω'_l.lookup h = _
    rw [hmin_l.lookup_eq (Nat.le_max_right u h.root.unnamedId),
        State.lookup_removeAbs_ne_root S_l.Ω hne]; exact hlook
  have hfresh'_l : (S_l.stepTo Ω'_l ρ'_l) (.unnamed u) = Option.none := by
    change Ω'_l (.unnamed u) = _
    rw [hmin_l.apply_le_bound (id := .unnamed u) (Nat.le_max_left u h.root.unnamedId)]
    exact hfreshAnon
  obtain ⟨hv'_l, heval_l'⟩ := EvalHoleOrVal.exists_of_wf hS'_l h
    (fun _ hc => containsBorrowShrRes_of_lookup hlook'_l (by simpa [Val.containsBorrowShrRes] using hc))
  have hstep := StateRelMEnv.freshSharedBorrow (S_l := S_l.stepTo Ω'_l ρ'_l) hlook'_l hfresh'_l heval_l' hty
  obtain ⟨x₀, b₀, hA_ρ⟩ := hS_l.abs_bound A (State.mem_abs_of_findAbs? hA_l).1
  obtain ⟨hback_eq, hsym_eq⟩ := ha_l.sym_back_eq_of_backVar_eq ha_min
    ⟨x₀, b₀, hA_ρ, by dsimp [S_r, EnvState.stepTo]; rw [HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u A.absId).symm]; exact hA_ρ⟩
  have heq_mid : StateRelMEnv 0
      ((S_l.stepTo Ω'_l ρ'_l).stepTo (Ω'_l.set (.unnamed u) (.borrowShr ℓ τ)) (ρ'_l.setOpt (anonVar u) hv'_l))
      (S_r.stepTo (Ω'_l.set (.unnamed u) (.borrowShr ℓ τ)) ρ'_min) := by
    refine StateRelMEnv.of_wf_sym_abs ?_ (hstep.preserves_wf hS'_l) hS'_min
      (fun σ₀ _ => ?_) (fun B _ f₀ f₁ hf₀ hf₁ => ?_)
    · rfl
    · dsimp [S_r, EnvState.stepTo]
      rw [HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u σ₀).symm]
      rcases hsym_eq σ₀ with ⟨_, h₁₂⟩ | ⟨_, h₁, h₂⟩
      · exact h₁₂
      · dsimp [S_r, EnvState.stepTo] at h₂
        rw [h₁, h₂, HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u σ₀).symm]
    · dsimp [S_r, EnvState.stepTo] at hf₀ hf₁
      rw [HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u B.absId).symm, (hback_eq B.absId).1] at hf₀
      rw [(hback_eq B.absId).2] at hf₁
      dsimp [S_r, EnvState.stepTo] at hf₁
      have h : (S_l.ρ.erase (backVar A.absId)).lookup? (backVar B.absId) =
          ((S_l.ρ.setOpt (anonVar u) hv?).erase (backVar A.absId)).lookup? (backVar B.absId) := by
        simp [HLLCEnv.lookup?_erase, HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u B.absId).symm]
      rw [h, hf₁] at hf₀; injection hf₀ with hEq; subst hEq; exact .refl _
  exact ⟨_, hend_l, (hstep.trans₀ heq_mid).trans₀ hrel_min⟩

/-- `ReorgEnv.endAbstraction` commutes across `StateRelMEnv.freshMutLoan`. -/
theorem endAbstraction_comm_freshMutLoan {S_l : EnvState} {Ω₁ Ω'_r : State} {h : Hole} {v : Val}
    {ℓ : Loan} {τ : Ty} {u : Unnamed} {hv? : Option HLLC.Val} {ρ_fm ρ'_r : HLLCEnv} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hS_l : S_l.WF)
    (hlook : S_l.lookup h = some v)
    (hfreshLoan : S_l.FreshLoan ℓ)
    (hupd : S_l.Ω.update h (.loanMut ℓ τ) = some Ω₁)
    (hfreshAnon : Ω₁ (.unnamed u) = Option.none)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h v hv?)
    (href : RefreshHoleRootEnv (Ω₁.set (.unnamed u) (.borrowMut ℓ v)) h
      (initFreshMutLoanRootEnv h v τ (S_l.ρ.setOpt (anonVar u) hv?)) ρ_fm)
    (hsize : v.sizeof = τ.sizeof)
    (hnotInShr : h.insideSharedValue = Bool.false)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hty : EqUpToRegions (stateValTy S_l.Ω v) τ)
    (hA : (S_l.stepTo (Ω₁.set (.unnamed u) (.borrowMut ℓ v)) ρ_fm).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsValsHLLC ((Ω₁.set (.unnamed u) (.borrowMut ℓ v)).removeAbs A.absId) A.vals Ω'_r pairs shrPairs)
    (happly : ApplyReleaseAbsValsEnv ((Ω₁.set (.unnamed u) (.borrowMut ℓ v)).removeAbs A.absId) A.absId ρ_fm pairs shrPairs ρ'_r)
    (huniqA : (S_l.stepTo (Ω₁.set (.unnamed u) (.borrowMut ℓ v)) ρ_fm).UniqueAbsAt A.absId) :
    ∃ S'_l, IsEndAbstractionAt A.absId S_l S'_l ∧
      StateRelMEnv 0 S'_l ((S_l.stepTo (Ω₁.set (.unnamed u) (.borrowMut ℓ v)) ρ_fm).stepTo Ω'_r ρ'_r) := by
  let S_r := S_l.stepTo (Ω₁.set (.unnamed u) (.borrowMut ℓ v)) ρ_fm
  have hS_r : S_r.WF :=
    (StateRelMEnv.freshMutLoan hlook hfreshLoan hupd hfreshAnon heval href hsize hnotInShr hnotInAbs hty).preserves_wf hS_l
  have hne : h.root.absId? ≠ some A.absId :=
    Hole.root_absId?_ne_some_of_not_insideAbs hnotInAbs A.absId
  have hA₁ : Ω₁.findAbs? A.absId = some A := hA
  have hA_l : S_l.findAbs? A.absId = some A := by
    change S_l.Ω.findAbs? A.absId = some A
    rwa [State.findAbs?_of_update_ne_root_absId hne hupd] at hA₁
  have huniqA_l : S_l.UniqueAbsAt A.absId := State.uniqueAbsAt_of_update_inv hupd huniqA
  let bound := max (S_l.Ω.removeAbs A.absId).maxSym (max u h.root.unnamedId)
  obtain ⟨Ω'_min, p_min, sp_min, ρ'_min, hmin, ha_min, hrel_min⟩ :=
    ReleaseAbsValsHLLC.exists_min_rel hS_r hA huniqA hrel_vals happly bound
  have hS'_min : (S_r.stepTo Ω'_min ρ'_min).WF :=
    ReorgEnv.preserves_wf hS_r (.endAbstraction (Or.inl rfl) hA hmin.to_releaseAbsValsHLLC ha_min huniqA)
  dsimp only [S_r, EnvState.stepTo] at hmin; rw [State.removeAbs_set] at hmin
  obtain ⟨Ω₁'_l, hmin₁, rfl⟩ :=
    hmin.pullback_set hfreshAnon (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have hupd_rem : (S_l.Ω.removeAbs A.absId).update h (.loanMut ℓ τ) = some (Ω₁.removeAbs A.absId) :=
    State.update_removeAbs_ne_root hne hupd
  have hlook_rem : (S_l.Ω.removeAbs A.absId).lookup h = some v := by
    rw [State.lookup_removeAbs_ne_root S_l.Ω hne]; exact hlook
  obtain ⟨Ω'_l, hmin_l, hupd_l'⟩ :=
    hmin₁.pullback_update hupd_rem
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      (fun σ' hgt _ => State.freshSym_of_maxSym_lt (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hgt))
  have hlook_l' : (S_l.stepTo Ω'_l S_l.ρ).lookup h = some v := by
    change Ω'_l.lookup h = _
    rw [hmin_l.lookup_eq (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)), hlook_rem]
  have hfresh_l' : Ω₁'_l (.unnamed u) = Option.none := by
    rw [hmin₁.apply_le_bound (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))]; exact hfreshAnon
  have ⟨hA_mem, _⟩ := State.mem_abs_of_findAbs? hA_l
  have hvs : ∀ w ∈ A.vals, w.containsLoan ℓ = Bool.false :=
    fun w hw => State.FreshLoan.containsLoan_false_of_mem_abs hfreshLoan hA_mem hw
  have hfreshLoan_l' : Ω'_l.FreshLoan ℓ :=
    ReleaseAbsValsMin.freshLoan hmin_l hvs (State.FreshLoan.of_removeAbs hfreshLoan A.absId)
  obtain ⟨ρ'_l, ha_l⟩ := ApplyReleaseAbsValsEnv.exists_of_wf hS_l hA_l hmin_l.to_releaseAbsValsHLLC
  have hend_l : IsEndAbstractionAt A.absId S_l (S_l.stepTo Ω'_l ρ'_l) :=
    .step hA_l hmin_l.to_releaseAbsValsHLLC ha_l huniqA_l
  have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hend_l.toReorg
  obtain ⟨hv?', heval'⟩ := EvalHoleOrVal.exists_of_wf hS'_l h (fun _ hc => containsBorrowShrRes_of_lookup hlook_l' hc)
  obtain ⟨ρ'_mid, href'⟩ := RefreshHoleRootEnv.exists_of_wf_find hS'_min hS'_min.wf_Ω hS'_min.uniqueLoanShr
    h (initFreshMutLoanRootEnv h v τ (ρ'_l.setOpt (anonVar u) hv?')) (fun _ _ => rfl)
  have hstep : StateRelMEnv 0 (S_l.stepTo Ω'_l ρ'_l)
      ((S_l.stepTo Ω'_l ρ'_l).stepTo (Ω₁'_l.set (.unnamed u) (.borrowMut ℓ v)) ρ'_mid) :=
    .freshMutLoan hlook_l' hfreshLoan_l' hupd_l' hfresh_l' heval' href' hsize hnotInShr hnotInAbs hty
  obtain ⟨x₀, b₀, hA_ρ⟩ := hS_l.abs_bound A hA_mem
  have hfm_back (a : AbsId) : ρ_fm.lookup? (backVar a) = S_l.ρ.lookup? (backVar a) :=
    (href.lookup?_backVar a).trans ((initFreshMutLoanRootEnv_lookup?_backVar h v τ _ a).trans
      (HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u a).symm hv?))
  have hfm_sym (σ₀ : SymId) : ρ_fm.lookup? (symVar σ₀) = S_l.ρ.lookup? (symVar σ₀) :=
    (href.lookup?_symVar σ₀).trans ((initFreshMutLoanRootEnv_lookup?_symVar h v τ _ σ₀).trans
      (HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u σ₀).symm hv?))
  obtain ⟨hback_eq, hsym_eq⟩ := ha_l.sym_back_eq_of_backVar_eq ha_min ⟨x₀, b₀, hA_ρ, (hfm_back A.absId).trans hA_ρ⟩
  have heq_mid : StateRelMEnv 0
      ((S_l.stepTo Ω'_l ρ'_l).stepTo (Ω₁'_l.set (.unnamed u) (.borrowMut ℓ v)) ρ'_mid)
      (S_r.stepTo (Ω₁'_l.set (.unnamed u) (.borrowMut ℓ v)) ρ'_min) := by
    refine StateRelMEnv.of_wf_sym_abs ?_ (hstep.preserves_wf hS'_l) hS'_min
      (fun σ₀ _ => ?_) (fun B _ f₀ f₁ hf₀ hf₁ => ?_)
    · rfl
    · dsimp [S_r, EnvState.stepTo]
      rw [href'.lookup?_symVar, initFreshMutLoanRootEnv_lookup?_symVar,
          HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u σ₀).symm]
      rcases hsym_eq σ₀ with ⟨_, h₁₂⟩ | ⟨_, h₁, h₂⟩
      · exact h₁₂
      · exact h₁.trans ((hfm_sym σ₀).symm.trans h₂.symm)
    · dsimp [S_r, EnvState.stepTo] at hf₀ hf₁
      rw [href'.lookup?_backVar, initFreshMutLoanRootEnv_lookup?_backVar,
          HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u B.absId).symm, (hback_eq B.absId).1] at hf₀
      rw [(hback_eq B.absId).2] at hf₁; dsimp [S_r, EnvState.stepTo] at hf₁
      have h : (S_l.ρ.erase (backVar A.absId)).lookup? (backVar B.absId) =
          (ρ_fm.erase (backVar A.absId)).lookup? (backVar B.absId) := by
        simp [HLLCEnv.lookup?_erase, hfm_back B.absId]
      rw [h, hf₁] at hf₀; injection hf₀ with hEq; subst hEq; exact .refl _
  exact ⟨_, hend_l, (hstep.trans₀ heq_mid).trans₀ hrel_min⟩

theorem ReleaseAbsValsHLLC.hasNoLoansOrBorrows_of_mem_of_hasNoBorrows {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) {w : Val} (hw : w ∈ vs)
    (hnobor : w.hasNoBorrows = Bool.true) :
    w.hasNoLoansOrBorrows = Bool.true := by
  induction hrel with
  | nil _ => nomatch hw
  | plain hp _ ih =>
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact hp
    · exact ih hw'
  | sharedBorrow _ _ ih =>
    rcases List.mem_cons.mp hw with rfl | hw'
    · simp [Val.hasNoBorrows] at hnobor
    · exact ih hw'
  | mutBorrow _ _ _ _ _ _ ih =>
    rcases List.mem_cons.mp hw with rfl | hw'
    · simp [Val.hasNoBorrows] at hnobor
    · exact ih hw'

/-- `ReorgEnv.endAbstraction` commutes across `StateRelMEnv.absDeconstructPair`. -/
theorem endAbstraction_comm_absDeconstructPair {S_l : EnvState} {Ω'_r : State} {A_dec A : RegionAbs}
    {v₀ v₁ : Val} {pre suf : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ρ'_r : HLLCEnv}
    (hS_l : S_l.WF)
    (hA_dec : S_l.findAbs? A_dec.absId = some A_dec)
    (hvals : A_dec.vals = pre ++ [.pair v₀ v₁] ++ suf)
    (hplain₀ : v₀.hasNoBorrows = Bool.true)
    (hplain₁ : v₁.hasNoBorrows = Bool.true)
    (huniq_dec : S_l.UniqueAbsAt A_dec.absId)
    (hA : (S_l.stepTo (S_l.Ω.updateAbsVals A_dec.absId (pre ++ [v₀, v₁] ++ suf)) S_l.ρ).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsValsHLLC ((S_l.Ω.updateAbsVals A_dec.absId (pre ++ [v₀, v₁] ++ suf)).removeAbs A.absId)
      A.vals Ω'_r pairs shrPairs)
    (happly : ApplyReleaseAbsValsEnv ((S_l.Ω.updateAbsVals A_dec.absId (pre ++ [v₀, v₁] ++ suf)).removeAbs A.absId)
      A.absId S_l.ρ pairs shrPairs ρ'_r)
    (huniqA : (S_l.stepTo (S_l.Ω.updateAbsVals A_dec.absId (pre ++ [v₀, v₁] ++ suf)) S_l.ρ).UniqueAbsAt A.absId) :
    ∃ S'_l, IsEndAbstractionAt A.absId S_l S'_l ∧
      StateRelMEnv 0 S'_l ((S_l.stepTo (S_l.Ω.updateAbsVals A_dec.absId (pre ++ [v₀, v₁] ++ suf)) S_l.ρ).stepTo Ω'_r ρ'_r) := by
  by_cases hEq_id : A.absId = A_dec.absId
  · have hA_eq : A = { A_dec with vals := pre ++ [v₀, v₁] ++ suf } := by
      change (S_l.Ω.updateAbsVals A_dec.absId (pre ++ [v₀, v₁] ++ suf)).findAbs? A.absId = some A at hA
      rw [hEq_id, State.findAbs?_updateAbsVals_self hA_dec] at hA
      exact (Option.some.inj hA).symm
    have hrem_eq : (S_l.Ω.updateAbsVals A_dec.absId (pre ++ [v₀, v₁] ++ suf)).removeAbs A.absId =
        S_l.Ω.removeAbs A_dec.absId := by
      rw [hEq_id]; exact State.removeAbs_updateAbsVals_self S_l.Ω A_dec.absId (pre ++ [v₀, v₁] ++ suf)
    rw [hrem_eq, hA_eq] at hrel_vals
    rw [hrem_eq, hEq_id] at happly
    have hplain₀_nlb : v₀.hasNoLoansOrBorrows = Bool.true :=
      hrel_vals.hasNoLoansOrBorrows_of_mem_of_hasNoBorrows (by simp) hplain₀
    have hplain₁_nlb : v₁.hasNoLoansOrBorrows = Bool.true :=
      hrel_vals.hasNoLoansOrBorrows_of_mem_of_hasNoBorrows (by simp) hplain₁
    have hplain_pair : (Val.pair v₀ v₁).hasNoLoansOrBorrows = Bool.true := by
      simp [Val.hasNoLoansOrBorrows, hplain₀_nlb, hplain₁_nlb]
    have hrel_vals_l : ReleaseAbsValsHLLC (S_l.Ω.removeAbs A_dec.absId) A_dec.vals Ω'_r pairs shrPairs := by
      rw [hvals]
      have h1 : ReleaseAbsValsHLLC (S_l.Ω.removeAbs A_dec.absId) (pre ++ [v₀, v₁] ++ suf) Ω'_r pairs shrPairs ↔
                ReleaseAbsValsHLLC (S_l.Ω.removeAbs A_dec.absId) (pre ++ suf) Ω'_r pairs shrPairs := by
        have h_cons : pre ++ [v₀, v₁] ++ suf = pre ++ [v₀] ++ ([v₁] ++ suf) := by simp
        rw [h_cons, ReleaseAbsValsHLLC.insert_plain_iff hplain₀_nlb, ← List.append_assoc]
        exact ReleaseAbsValsHLLC.insert_plain_iff hplain₁_nlb
      exact (ReleaseAbsValsHLLC.insert_plain_iff hplain_pair).mpr (h1.mp hrel_vals)
    exact ⟨S_l.stepTo Ω'_r ρ'_r, .step hA_dec hrel_vals_l happly huniq_dec, .refl _⟩
  · let S_r := S_l.stepTo (S_l.Ω.updateAbsVals A_dec.absId (pre ++ [v₀, v₁] ++ suf)) S_l.ρ
    have hS_r : S_r.WF := (StateRelMEnv.absDeconstructPair hA_dec hvals hplain₀ hplain₁ huniq_dec).preserves_wf hS_l
    have hA_l : S_l.findAbs? A.absId = some A := by
      change S_l.Ω.findAbs? A.absId = some A
      change (S_l.Ω.updateAbsVals A_dec.absId (pre ++ [v₀, v₁] ++ suf)).findAbs? A.absId = some A at hA
      rwa [State.findAbs?_updateAbsVals_ne S_l.Ω hEq_id] at hA
    have huniqA_l : S_l.UniqueAbsAt A.absId :=
      (State.uniqueAbsAt_updateAbsVals S_l.Ω A_dec.absId _ A.absId).mp huniqA
    let bound := (S_l.Ω.removeAbs A.absId).maxSym
    obtain ⟨Ω'_min, p_min, sp_min, ρ'_min, hmin, ha_min, hrel_min⟩ :=
      ReleaseAbsValsHLLC.exists_min_rel hS_r hA huniqA hrel_vals happly bound
    have hS'_min : (S_r.stepTo Ω'_min ρ'_min).WF :=
      ReorgEnv.preserves_wf hS_r (.endAbstraction (Or.inl rfl) hA hmin.to_releaseAbsValsHLLC ha_min huniqA)
    dsimp only [S_r, EnvState.stepTo] at hmin
    rw [State.removeAbs_updateAbsVals_ne S_l.Ω (Ne.symm hEq_id)] at hmin
    let Ω'_l : State := { Ω'_min with abs := (S_l.Ω.removeAbs A.absId).abs }
    have hmin_l : ReleaseAbsValsMin bound (S_l.Ω.removeAbs A.absId) A.vals Ω'_l p_min sp_min :=
      hmin.with_abs_of_maxSym_le (Nat.le_refl bound)
    have hA_dec' : (S_l.stepTo Ω'_l S_l.ρ).findAbs? A_dec.absId = some A_dec := by
      change (S_l.Ω.removeAbs A.absId).findAbs? A_dec.absId = some A_dec
      rwa [State.findAbs?_removeAbs_ne S_l.Ω (Ne.symm hEq_id)]
    have hupd_eq : Ω'_l.updateAbsVals A_dec.absId (pre ++ [v₀, v₁] ++ suf) = Ω'_min :=
      State.ext (fun _ => rfl) (by simp only [State.updateAbsVals, Ω'_l]; exact hmin.abs_eq.symm)
    obtain ⟨ρ'_l, ha_l⟩ := ApplyReleaseAbsValsEnv.exists_of_wf hS_l hA_l hmin_l.to_releaseAbsValsHLLC
    have hend_l : IsEndAbstractionAt A.absId S_l (S_l.stepTo Ω'_l ρ'_l) :=
      .step hA_l hmin_l.to_releaseAbsValsHLLC ha_l huniqA_l
    have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hend_l.toReorg
    have hstep : StateRelMEnv 0 (S_l.stepTo Ω'_l ρ'_l) ((S_l.stepTo Ω'_l ρ'_l).stepTo Ω'_min ρ'_l) := by
      have h := StateRelMEnv.absDeconstructPair (S_l := S_l.stepTo Ω'_l ρ'_l) hA_dec' hvals hplain₀ hplain₁ (huniq_dec.removeAbs A.absId)
      dsimp only [EnvState.stepTo] at h; rwa [hupd_eq] at h
    obtain ⟨x₀, b₀, hA_ρ⟩ := hS_l.abs_bound A (State.mem_abs_of_findAbs? hA_l).1
    obtain ⟨hback_eq, hsym_eq⟩ := ha_l.sym_back_eq_of_backVar_eq ha_min ⟨x₀, b₀, hA_ρ, hA_ρ⟩
    have heq_mid : StateRelMEnv 0 ((S_l.stepTo Ω'_l ρ'_l).stepTo Ω'_min ρ'_l) (S_r.stepTo Ω'_min ρ'_min) :=
      StateRelMEnv.of_wf_sym_abs rfl (hstep.preserves_wf hS'_l) hS'_min
        (fun σ₀ _ => by rcases hsym_eq σ₀ with ⟨_, h₁₂⟩ | ⟨_, h₁, h₂⟩; exact h₁₂; exact h₁.trans h₂.symm)
        (fun B _ f₀ f₁ hf₀ hf₁ => by
          dsimp [S_r, EnvState.stepTo] at hf₀ hf₁
          rw [(hback_eq B.absId).1.trans (hback_eq B.absId).2.symm, hf₁] at hf₀
          injection hf₀ with hEq; subst hEq; exact .refl _)
    exact ⟨_, hend_l, (hstep.trans₀ heq_mid).trans₀ hrel_min⟩

/-- `ReorgEnv.endAbstraction` commutes across `StateRelMEnv.absDeconstructSum`. -/
theorem endAbstraction_comm_absDeconstructSum {S_l : EnvState} {Ω'_r : State} {A_dec A : RegionAbs}
    {w v : Val} {τ : Ty} {pre suf : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ρ'_r : HLLCEnv}
    (hS_l : S_l.WF)
    (hA_dec : S_l.findAbs? A_dec.absId = some A_dec)
    (hw : w = .left v τ ∨ w = .right v τ)
    (hvals : A_dec.vals = pre ++ [w] ++ suf)
    (hplain : v.hasNoBorrows = Bool.true)
    (huniq_dec : S_l.UniqueAbsAt A_dec.absId)
    (hA : (S_l.stepTo (S_l.Ω.updateAbsVals A_dec.absId (pre ++ [v] ++ suf)) S_l.ρ).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsValsHLLC ((S_l.Ω.updateAbsVals A_dec.absId (pre ++ [v] ++ suf)).removeAbs A.absId)
      A.vals Ω'_r pairs shrPairs)
    (happly : ApplyReleaseAbsValsEnv ((S_l.Ω.updateAbsVals A_dec.absId (pre ++ [v] ++ suf)).removeAbs A.absId)
      A.absId S_l.ρ pairs shrPairs ρ'_r)
    (huniqA : (S_l.stepTo (S_l.Ω.updateAbsVals A_dec.absId (pre ++ [v] ++ suf)) S_l.ρ).UniqueAbsAt A.absId) :
    ∃ S'_l, IsEndAbstractionAt A.absId S_l S'_l ∧
      StateRelMEnv 0 S'_l ((S_l.stepTo (S_l.Ω.updateAbsVals A_dec.absId (pre ++ [v] ++ suf)) S_l.ρ).stepTo Ω'_r ρ'_r) := by
  by_cases hEq_id : A.absId = A_dec.absId
  · have hA_eq : A = { A_dec with vals := pre ++ [v] ++ suf } := by
      change (S_l.Ω.updateAbsVals A_dec.absId (pre ++ [v] ++ suf)).findAbs? A.absId = some A at hA
      rw [hEq_id, State.findAbs?_updateAbsVals_self hA_dec] at hA
      exact (Option.some.inj hA).symm
    have hrem_eq : (S_l.Ω.updateAbsVals A_dec.absId (pre ++ [v] ++ suf)).removeAbs A.absId =
        S_l.Ω.removeAbs A_dec.absId := by
      rw [hEq_id]; exact State.removeAbs_updateAbsVals_self S_l.Ω A_dec.absId (pre ++ [v] ++ suf)
    rw [hrem_eq, hA_eq] at hrel_vals
    rw [hrem_eq, hEq_id] at happly
    have hplain_nlb : v.hasNoLoansOrBorrows = Bool.true :=
      hrel_vals.hasNoLoansOrBorrows_of_mem_of_hasNoBorrows (by simp) hplain
    have hplain_w : w.hasNoLoansOrBorrows = Bool.true := by
      rcases hw with rfl | rfl <;> simp [Val.hasNoLoansOrBorrows, hplain_nlb]
    have hrel_vals_l : ReleaseAbsValsHLLC (S_l.Ω.removeAbs A_dec.absId) A_dec.vals Ω'_r pairs shrPairs := by
      rw [hvals]
      exact (ReleaseAbsValsHLLC.insert_plain_iff hplain_w).mpr
        ((ReleaseAbsValsHLLC.insert_plain_iff hplain_nlb).mp hrel_vals)
    exact ⟨S_l.stepTo Ω'_r ρ'_r, .step hA_dec hrel_vals_l happly huniq_dec, .refl _⟩
  · let S_r := S_l.stepTo (S_l.Ω.updateAbsVals A_dec.absId (pre ++ [v] ++ suf)) S_l.ρ
    have hS_r : S_r.WF := (StateRelMEnv.absDeconstructSum hA_dec hw hvals hplain huniq_dec).preserves_wf hS_l
    have hA_l : S_l.findAbs? A.absId = some A := by
      change S_l.Ω.findAbs? A.absId = some A
      change (S_l.Ω.updateAbsVals A_dec.absId (pre ++ [v] ++ suf)).findAbs? A.absId = some A at hA
      rwa [State.findAbs?_updateAbsVals_ne S_l.Ω hEq_id] at hA
    have huniqA_l : S_l.UniqueAbsAt A.absId :=
      (State.uniqueAbsAt_updateAbsVals S_l.Ω A_dec.absId _ A.absId).mp huniqA
    let bound := (S_l.Ω.removeAbs A.absId).maxSym
    obtain ⟨Ω'_min, p_min, sp_min, ρ'_min, hmin, ha_min, hrel_min⟩ :=
      ReleaseAbsValsHLLC.exists_min_rel hS_r hA huniqA hrel_vals happly bound
    have hS'_min : (S_r.stepTo Ω'_min ρ'_min).WF :=
      ReorgEnv.preserves_wf hS_r (.endAbstraction (Or.inl rfl) hA hmin.to_releaseAbsValsHLLC ha_min huniqA)
    dsimp only [S_r, EnvState.stepTo] at hmin
    rw [State.removeAbs_updateAbsVals_ne S_l.Ω (Ne.symm hEq_id)] at hmin
    let Ω'_l : State := { Ω'_min with abs := (S_l.Ω.removeAbs A.absId).abs }
    have hmin_l : ReleaseAbsValsMin bound (S_l.Ω.removeAbs A.absId) A.vals Ω'_l p_min sp_min :=
      hmin.with_abs_of_maxSym_le (Nat.le_refl bound)
    have hA_dec' : (S_l.stepTo Ω'_l S_l.ρ).findAbs? A_dec.absId = some A_dec := by
      change (S_l.Ω.removeAbs A.absId).findAbs? A_dec.absId = some A_dec
      rwa [State.findAbs?_removeAbs_ne S_l.Ω (Ne.symm hEq_id)]
    have hupd_eq : Ω'_l.updateAbsVals A_dec.absId (pre ++ [v] ++ suf) = Ω'_min :=
      State.ext (fun _ => rfl) (by simp only [State.updateAbsVals, Ω'_l]; exact hmin.abs_eq.symm)
    obtain ⟨ρ'_l, ha_l⟩ := ApplyReleaseAbsValsEnv.exists_of_wf hS_l hA_l hmin_l.to_releaseAbsValsHLLC
    have hend_l : IsEndAbstractionAt A.absId S_l (S_l.stepTo Ω'_l ρ'_l) :=
      .step hA_l hmin_l.to_releaseAbsValsHLLC ha_l huniqA_l
    have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hend_l.toReorg
    have hstep : StateRelMEnv 0 (S_l.stepTo Ω'_l ρ'_l) ((S_l.stepTo Ω'_l ρ'_l).stepTo Ω'_min ρ'_l) := by
      have h := StateRelMEnv.absDeconstructSum (S_l := S_l.stepTo Ω'_l ρ'_l) hA_dec' hw hvals hplain (huniq_dec.removeAbs A.absId)
      dsimp only [EnvState.stepTo] at h; rwa [hupd_eq] at h
    obtain ⟨x₀, b₀, hA_ρ⟩ := hS_l.abs_bound A (State.mem_abs_of_findAbs? hA_l).1
    obtain ⟨hback_eq, hsym_eq⟩ := ha_l.sym_back_eq_of_backVar_eq ha_min ⟨x₀, b₀, hA_ρ, hA_ρ⟩
    have heq_mid : StateRelMEnv 0 ((S_l.stepTo Ω'_l ρ'_l).stepTo Ω'_min ρ'_l) (S_r.stepTo Ω'_min ρ'_min) :=
      StateRelMEnv.of_wf_sym_abs rfl (hstep.preserves_wf hS'_l) hS'_min
        (fun σ₀ _ => by rcases hsym_eq σ₀ with ⟨_, h₁₂⟩ | ⟨_, h₁, h₂⟩; exact h₁₂; exact h₁.trans h₂.symm)
        (fun B _ f₀ f₁ hf₀ hf₁ => by
          dsimp [S_r, EnvState.stepTo] at hf₀ hf₁
          rw [(hback_eq B.absId).1.trans (hback_eq B.absId).2.symm, hf₁] at hf₀
          injection hf₀ with hEq; subst hEq; exact .refl _)
    exact ⟨_, hend_l, (hstep.trans₀ heq_mid).trans₀ hrel_min⟩

/-- `ReorgEnv.endAbstraction` commutes across `StateRelMEnv.freshSharedLoan`. -/
theorem endAbstraction_comm_freshSharedLoan {S_l : EnvState} {Ω_r Ω'_r : State} {h : Hole} {v : Val}
    {ℓ : Loan} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ρ'_r : HLLCEnv}
    (hS_l : S_l.WF)
    (hlook : S_l.lookup h = some v)
    (hfreshLoan : S_l.FreshLoan ℓ)
    (hupd : S_l.Ω.update h (.loanShr ℓ v) = some Ω_r)
    (hnotLoanShr : ∀ ℓ₀ w, v ≠ .loanShr ℓ₀ w)
    (huniq : h.UniqueAbsIn S_l.Ω)
    (hnotStepShr : ∀ h', h ≠ .step h' .loanShr)
    (hcan : v.canTakeImmBor = Bool.true)
    (hA : (S_l.stepTo Ω_r S_l.ρ).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsValsHLLC (Ω_r.removeAbs A.absId) A.vals Ω'_r pairs shrPairs)
    (happly : ApplyReleaseAbsValsEnv (Ω_r.removeAbs A.absId) A.absId S_l.ρ pairs shrPairs ρ'_r)
    (huniqA : (S_l.stepTo Ω_r S_l.ρ).UniqueAbsAt A.absId) :
    ∃ S'_l, IsEndAbstractionAt A.absId S_l S'_l ∧
      StateRelMEnv 0 S'_l ((S_l.stepTo Ω_r S_l.ρ).stepTo Ω'_r ρ'_r) := by
  let S_r := S_l.stepTo Ω_r S_l.ρ
  have hS_r : S_r.WF :=
    (StateRelMEnv.freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan).preserves_wf hS_l
  have hlook_r : Ω_r.lookup h = some (.loanShr ℓ v) := State.lookup_of_update hupd
  have hne : h.root.absId? ≠ some A.absId :=
    Hole.root_absId?_ne_some_of_lookup_loanShr hlook_r hA hrel_vals
  have hA_l : S_l.findAbs? A.absId = some A := by
    change S_l.Ω.findAbs? A.absId = some A
    change Ω_r.findAbs? A.absId = some A at hA
    rwa [State.findAbs?_of_update_ne_root_absId hne hupd] at hA
  have huniqA_l : S_l.UniqueAbsAt A.absId := State.uniqueAbsAt_of_update_inv hupd huniqA
  let bound := max (S_l.Ω.removeAbs A.absId).maxSym h.root.unnamedId
  obtain ⟨Ω'_min, p_min, sp_min, ρ'_min, hmin, ha_min, hrel_min⟩ :=
    ReleaseAbsValsHLLC.exists_min_rel hS_r hA huniqA hrel_vals happly bound
  have hS'_min : (S_r.stepTo Ω'_min ρ'_min).WF :=
    ReorgEnv.preserves_wf hS_r (.endAbstraction (Or.inl rfl) hA hmin.to_releaseAbsValsHLLC ha_min huniqA)
  have hupd_rem : (S_l.Ω.removeAbs A.absId).update h (.loanShr ℓ v) = some (Ω_r.removeAbs A.absId) :=
    State.update_removeAbs_ne_root hne hupd
  have hlook_rem : (S_l.Ω.removeAbs A.absId).lookup h = some v := by
    rw [State.lookup_removeAbs_ne_root S_l.Ω hne]; exact hlook
  obtain ⟨Ω'_l, hmin_l, hupd_l'⟩ :=
    hmin.pullback_update hupd_rem
      (Nat.le_max_right _ _)
      (fun σ' hgt _ => State.freshSym_of_maxSym_lt (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hgt))
  have ⟨hA_mem, _⟩ := State.mem_abs_of_findAbs? hA_l
  have hvs : ∀ w ∈ A.vals, w.containsLoan ℓ = Bool.false :=
    fun w hw => State.FreshLoan.containsLoan_false_of_mem_abs hfreshLoan hA_mem hw
  have hfreshLoan_l' : Ω'_l.FreshLoan ℓ :=
    ReleaseAbsValsMin.freshLoan hmin_l hvs (State.FreshLoan.of_removeAbs hfreshLoan A.absId)
  have huniq_l' : h.UniqueAbsIn Ω'_l :=
    (hmin_l.uniqueAbsIn_iff h).mpr (huniq.removeAbs A.absId)
  obtain ⟨ρ'_l, ha_l⟩ := ApplyReleaseAbsValsEnv.exists_of_wf hS_l hA_l hmin_l.to_releaseAbsValsHLLC
  have hend_l : IsEndAbstractionAt A.absId S_l (S_l.stepTo Ω'_l ρ'_l) :=
    .step hA_l hmin_l.to_releaseAbsValsHLLC ha_l huniqA_l
  have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hend_l.toReorg
  have hlook_l' : (S_l.stepTo Ω'_l ρ'_l).lookup h = some v := by
    change Ω'_l.lookup h = _
    rw [hmin_l.lookup_eq (Nat.le_max_right _ _), hlook_rem]
  have hstep : StateRelMEnv 0 (S_l.stepTo Ω'_l ρ'_l) ((S_l.stepTo Ω'_l ρ'_l).stepTo Ω'_min ρ'_l) :=
    .freshSharedLoan hlook_l' hfreshLoan_l' hupd_l' hnotLoanShr huniq_l' hnotStepShr hcan
  obtain ⟨x₀, b₀, hA_ρ⟩ := hS_l.abs_bound A hA_mem
  obtain ⟨hback_eq, hsym_eq⟩ := ha_l.sym_back_eq_of_backVar_eq ha_min ⟨x₀, b₀, hA_ρ, hA_ρ⟩
  have heq_mid : StateRelMEnv 0 ((S_l.stepTo Ω'_l ρ'_l).stepTo Ω'_min ρ'_l) (S_r.stepTo Ω'_min ρ'_min) :=
    StateRelMEnv.of_wf_sym_abs rfl (hstep.preserves_wf hS'_l) hS'_min
      (fun σ₀ _ => by rcases hsym_eq σ₀ with ⟨_, h₁₂⟩ | ⟨_, h₁, h₂⟩; exact h₁₂; exact h₁.trans h₂.symm)
      (fun B _ f₀ f₁ hf₀ hf₁ => by
        dsimp [S_r, EnvState.stepTo] at hf₀ hf₁
        rw [(hback_eq B.absId).1.trans (hback_eq B.absId).2.symm, hf₁] at hf₀
        injection hf₀ with hEq; subst hEq; exact .refl _)
  exact ⟨_, hend_l, (hstep.trans₀ heq_mid).trans₀ hrel_min⟩

theorem ReleaseAbsValsHLLC.not_mem_reborrowSharedLoan_abs
    {Ω : State} {absId : AbsId} {regions : List RegionVar} {ℓ₁ ℓ₀ : Loan} {τ : Ty} {v_keep : Val}
    {A : RegionAbs} {Ω' : State}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hA : A = { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ τ, .loanShr ℓ₀ v_keep] })
    (hrel : ReleaseAbsValsHLLC Ω A.vals Ω' pairs shrPairs) : False := by
  have hmem : Val.loanShr ℓ₀ v_keep ∈ A.vals := by rw [hA]; simp
  exact ReleaseAbsValsHLLC.not_loanShr_mem hrel hmem

theorem ReleaseAbsValsHLLC.not_mem_reborrowSharedBorrow_abs
    {Ω : State} {absId : AbsId} {regions : List RegionVar} {ℓ₀ ℓ₁ : Loan} {τ : Ty} {v_fresh : Val}
    {A : RegionAbs} {Ω' : State}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hA : A = { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ τ, .loanShr ℓ₁ v_fresh] })
    (hrel : ReleaseAbsValsHLLC Ω A.vals Ω' pairs shrPairs) : False := by
  have hmem : Val.loanShr ℓ₁ v_fresh ∈ A.vals := by rw [hA]; simp
  exact ReleaseAbsValsHLLC.not_loanShr_mem hrel hmem

/-- `ReorgEnv.endAbstraction` commutes across `StateRelMEnv.toSymbolic` when `h.root.absId? ≠ some A.absId`. -/
theorem endAbstraction_comm_toSymbolic_ne {S_l : EnvState} {Ω_r Ω'_r : State} {h : Hole} {v : Val}
    {σ : SymId} {τ : Ty} {hv : HLLC.Val} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ρ'_r : HLLCEnv}
    (hS_l : S_l.WF)
    (hlook : S_l.lookup h = some v)
    (hplain : v.isPlainVal = Bool.true)
    (hfresh : S_l.FreshSym σ)
    (hupd : S_l.Ω.update h (.sym σ τ) = some Ω_r)
    (heval : EvalVal S_l.Ω S_l.ρ v (some hv))
    (hsize : v.sizeof = τ.sizeof)
    (hty : v.ty = τ)
    (huniq_sym : h.UniqueAbsIn S_l.Ω)
    (hne : h.root.absId? ≠ some A.absId)
    (hA : (S_l.stepTo Ω_r (S_l.ρ.set (symVar σ) hv)).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsValsHLLC (Ω_r.removeAbs A.absId) A.vals Ω'_r pairs shrPairs)
    (happly : ApplyReleaseAbsValsEnv (Ω_r.removeAbs A.absId) A.absId (S_l.ρ.set (symVar σ) hv) pairs shrPairs ρ'_r)
    (huniqA : (S_l.stepTo Ω_r (S_l.ρ.set (symVar σ) hv)).UniqueAbsAt A.absId) :
    ∃ S'_l, IsEndAbstractionAt A.absId S_l S'_l ∧
      StateRelMEnv 0 S'_l ((S_l.stepTo Ω_r (S_l.ρ.set (symVar σ) hv)).stepTo Ω'_r ρ'_r) := by
  let S_r := S_l.stepTo Ω_r (S_l.ρ.set (symVar σ) hv)
  have hS_r : S_r.WF := (StateRelMEnv.toSymbolic hlook hplain hfresh hupd heval hsize hty huniq_sym).preserves_wf hS_l
  have hA_l : S_l.findAbs? A.absId = some A := by
    change S_l.Ω.findAbs? A.absId = some A
    change Ω_r.findAbs? A.absId = some A at hA
    rwa [State.findAbs?_of_update_ne_root_absId hne hupd] at hA
  have huniqA_l : S_l.UniqueAbsAt A.absId := State.uniqueAbsAt_of_update_inv hupd huniqA
  let bound := max (S_l.Ω.removeAbs A.absId).maxSym (max σ h.root.unnamedId)
  obtain ⟨Ω'_min, pairs_min, shrPairs_min, ρ'_min, hmin, ha_min, hrel_min⟩ :=
    ReleaseAbsValsHLLC.exists_min_rel hS_r hA huniqA hrel_vals happly bound
  have hupd_rem : (S_l.Ω.removeAbs A.absId).update h (.sym σ τ) = some (Ω_r.removeAbs A.absId) :=
    State.update_removeAbs_ne_root hne hupd
  have hlook_rem : (S_l.Ω.removeAbs A.absId).lookup h = some v := by
    rw [State.lookup_removeAbs_ne_root S_l.Ω hne]; exact hlook
  obtain ⟨Ω'_l, hrel_l_min, hupd_l'⟩ :=
    hmin.pullback_update hupd_rem
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      (fun σ' hgt _ => State.freshSym_of_maxSym_lt (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hgt))
  have hlook_l' : Ω'_l.lookup h = some v := by
    rw [hrel_l_min.lookup_eq (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)), hlook_rem]
  have hfresh_l' : Ω'_l.FreshSym σ :=
    hrel_l_min.freshSym_of_le_bound
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      (State.FreshSym.of_removeAbs hfresh A.absId)
  have huniq_sym' : h.UniqueAbsIn Ω'_l :=
    (hrel_l_min.uniqueAbsIn_iff h).mpr (huniq_sym.removeAbs A.absId)
  obtain ⟨ρ'_l, ha_l⟩ := ApplyReleaseAbsValsEnv.exists_of_wf hS_l hA_l hrel_l_min.to_releaseAbsValsHLLC
  have hend_l : IsEndAbstractionAt A.absId S_l (S_l.stepTo Ω'_l ρ'_l) :=
    .step hA_l hrel_l_min.to_releaseAbsValsHLLC ha_l huniqA_l
  have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hend_l.toReorg
  have hS'_min : (S_r.stepTo Ω'_min ρ'_min).WF :=
    ReorgEnv.preserves_wf hS_r (.endAbstraction (Or.inl rfl) hA hmin.to_releaseAbsValsHLLC ha_min huniqA)
  obtain ⟨x₀, b₀, hA_ρ⟩ := hS_l.abs_bound A (List.mem_of_find?_eq_some hA_l)
  obtain ⟨hback_eq, hsym_eq⟩ := ha_l.sym_back_eq_of_backVar_eq ha_min
    ⟨x₀, b₀, hA_ρ, by dsimp [S_r, EnvState.stepTo]; simp [(symVar_ne_backVar σ A.absId).symm, hA_ρ]⟩
  have hstep_sym : StateRelMEnv 0 (S_l.stepTo Ω'_l ρ'_l) ((S_l.stepTo Ω'_l ρ'_l).stepTo Ω'_min (ρ'_l.set (symVar σ) hv)) :=
    .toSymbolic hlook_l' hplain hfresh_l' hupd_l'
      (heval.of_isPlainVal hplain fun σ₀ hc => by
        have hcon := EnvState.containsSym_of_lookup hlook_rem hc
        rcases hsym_eq σ₀ with ⟨⟨u', τ', hm⟩, _⟩ | ⟨_, h₁, _⟩
        · exact False.elim (State.freshSym_of_maxSym_lt
            (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (hmin.pairs_gt_bound hm).2) hcon)
        · exact h₁)
      hsize hty huniq_sym'
  have heq_mid : StateRelMEnv 0 ((S_l.stepTo Ω'_l ρ'_l).stepTo Ω'_min (ρ'_l.set (symVar σ) hv))
      (S_r.stepTo Ω'_min ρ'_min) :=
    StateRelMEnv.of_wf_sym_abs rfl (hstep_sym.preserves_wf hS'_l) hS'_min
      (fun σ₀ _ => by
        dsimp [S_r, EnvState.stepTo]
        by_cases he : σ₀ = σ
        · subst he
          have hnot_σ : ∀ u' τ', (u', σ₀, τ') ∉ pairs_min := fun _ _ hm =>
            Nat.not_lt.mpr (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (hmin.pairs_gt_bound hm).2
          rcases hsym_eq σ₀ with ⟨⟨u', τ', hm⟩, _⟩ | ⟨_, _, h₂⟩
          · exact False.elim (hnot_σ u' τ' hm)
          · rw [h₂]; dsimp [S_r, EnvState.stepTo]; simp
        · simp only [HLLCEnv.lookup?_set, mt symVar_inj.mp he, ↓reduceIte]
          rcases hsym_eq σ₀ with ⟨_, h₁₂⟩ | ⟨_, h₁, h₂⟩
          · exact h₁₂
          · rw [h₁, h₂]; dsimp [S_r, EnvState.stepTo]; simp [mt symVar_inj.mp he])
      (fun B _ f₀ f₁ hf₀ hf₁ => by
        dsimp [S_r, EnvState.stepTo] at hf₀ hf₁
        have h := (hback_eq B.absId).1.trans (by simp [(symVar_ne_backVar σ B.absId).symm] :
          (S_l.ρ.erase (backVar A.absId)).lookup? (backVar B.absId) =
          ((S_l.ρ.set (symVar σ) hv).erase (backVar A.absId)).lookup? (backVar B.absId)) |>.trans (hback_eq B.absId).2.symm
        simp only [HLLCEnv.lookup?_set, (symVar_ne_backVar σ B.absId).symm, ↓reduceIte] at hf₀
        rw [h, hf₁] at hf₀; injection hf₀ with hEq; subst hEq; exact .refl _)
  exact ⟨_, hend_l, (hstep_sym.trans₀ heq_mid).trans₀ hrel_min⟩

/-- `ReorgEnv.endAbstraction` commutes across `StateRelMEnv.toSymbolic` when `h.root.absId? = some A.absId`. -/
theorem endAbstraction_comm_toSymbolic_in_abs
    {S_l : EnvState} {Ω_r Ω'_r : State} {h : Hole} {v : Val} {σ : SymId} {τ : Ty}
    {hv : HLLC.Val} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ρ'_r : HLLCEnv}
    (hS_l : S_l.WF)
    (hlook : S_l.lookup h = some v)
    (hplain : v.isPlainVal = Bool.true)
    (hfresh : S_l.FreshSym σ)
    (hupd : S_l.Ω.update h (.sym σ τ) = some Ω_r)
    (heval : EvalVal S_l.Ω S_l.ρ v (some hv))
    (hsize : v.sizeof = τ.sizeof)
    (hty : v.ty = τ)
    (huniq_sym : h.UniqueAbsIn S_l.Ω)
    (hroot : h.root.absId? = some A.absId)
    (hA : Ω_r.findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsValsHLLC (Ω_r.removeAbs A.absId) A.vals Ω'_r pairs shrPairs)
    (happly_r : ApplyReleaseAbsValsEnv (Ω_r.removeAbs A.absId) A.absId (S_l.ρ.set (symVar σ) hv) pairs shrPairs ρ'_r)
    (huniqA : Ω_r.UniqueAbsAt A.absId) :
    ∃ S'_l, IsEndAbstractionAt A.absId S_l S'_l ∧
      StateRelMEnv 0 S'_l ((S_l.stepTo Ω_r (S_l.ρ.set (symVar σ) hv)).stepTo Ω'_r ρ'_r) := by
  let S_r := S_l.stepTo Ω_r (S_l.ρ.set (symVar σ) hv)
  have hS_r : S_r.WF :=
    (StateRelMEnv.toSymbolic hlook hplain hfresh hupd heval hsize hty huniq_sym).preserves_wf hS_l
  have huniqA_l : S_l.UniqueAbsAt A.absId := State.uniqueAbsAt_of_update_inv hupd huniqA
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  cases hr : h.root with
  | id i => rw [hr] at hroot; simp [HoleRoot.absId?] at hroot
  | abs absId₀ idx =>
    rw [hr] at hroot h_eq
    simp only [HoleRoot.absId?, Option.some.injEq] at hroot
    rw [hroot] at h_eq; simp only [Hole.ofRoot] at h_eq
    change S_l.Ω.lookup h = some v at hlook
    rw [h_eq] at hlook hupd
    cases hlook₀ : S_l.Ω.lookup (.abs A.absId idx) with
    | none => rw [State.lookup_append_none hlook₀] at hlook; contradiction
    | some w_l =>
      rw [State.lookup_append hlook₀] at hlook
      obtain ⟨w_r, hw_upd, hupd₀⟩ := State.update_append_inv hlook₀ vh hupd
      simp only [State.lookup] at hlook₀; simp only [State.update] at hupd₀
      cases hA_l : S_l.Ω.findAbs? A.absId with
      | none => simp [hA_l] at hlook₀
      | some A_l =>
        simp only [hA_l] at hlook₀ hupd₀
        have hlt : idx < A_l.vals.length := (List.getElem?_eq_some_iff.mp hlook₀).1
        simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd₀; subst hupd₀
        have hA_eq : A = { A_l with vals := A_l.vals.set idx w_r } := by
          rw [findAbs?_updateAbsVals_eq hA_l] at hA; exact (Option.some.inj hA).symm
        have hId_l : A_l.absId = A.absId := (State.mem_abs_of_findAbs? hA_l).2
        have hrel_vals' : ReleaseAbsValsHLLC (S_l.Ω.removeAbs A.absId) (A_l.vals.set idx w_r) Ω'_r pairs shrPairs := by
          rw [State.removeAbs_updateAbsVals_self, hA_eq] at hrel_vals; dsimp only at hrel_vals; simpa [hId_l] using hrel_vals
        have hrel_l : ReleaseAbsValsHLLC (S_l.Ω.removeAbs A_l.absId) A_l.vals Ω'_r pairs shrPairs :=
          hId_l.symm ▸ ReleaseAbsValsHLLC.of_set_update_sym hlook₀ hlook hplain hw_upd hsize hty hrel_vals'
        have hA_l' : S_l.findAbs? A_l.absId = some A_l := hId_l.symm ▸ hA_l
        obtain ⟨ρ'_l, ha_l⟩ := ApplyReleaseAbsValsEnv.exists_of_wf hS_l hA_l' hrel_l
        have hend_l : IsEndAbstractionAt A.absId S_l (S_l.stepTo Ω'_r ρ'_l) :=
          .step hA_l' hrel_l ha_l (hId_l.symm ▸ huniqA_l) hId_l
        have hend_r : ReorgEnv .llbcPlus S_r (S_r.stepTo Ω'_r ρ'_r) :=
          .endAbstraction (Or.inl rfl) hA hrel_vals happly_r huniqA
        obtain ⟨x₀, b₀, hA_ρ⟩ := hS_l.abs_bound A_l (State.mem_abs_of_findAbs? hA_l).1
        obtain ⟨hback_eq, hsym_eq⟩ := (hId_l ▸ ha_l).sym_back_eq_of_backVar_eq happly_r
          ⟨x₀, b₀, hId_l ▸ hA_ρ, by simp [(symVar_ne_backVar σ A.absId).symm, hId_l ▸ hA_ρ]⟩
        refine ⟨S_l.stepTo Ω'_r ρ'_l, hend_l, StateRelMEnv.of_wf_sym_abs rfl
          (hend_l.toReorg.preserves_wf (m := .llbcPlus) hS_l) (hend_r.preserves_wf (m := .llbcPlus) hS_r)
          (fun σ₀ hnot_fr => ?_) (fun B _ f₀ f₁ hf₀ hf₁ => ?_)⟩
        · rcases hsym_eq σ₀ with ⟨_, h₁₂⟩ | ⟨hnot_mem, h₁, h₂⟩
          · exact h₁₂
          · have hne : σ₀ ≠ σ := by
              rintro rfl; exact hnot_fr (hrel_l.freshSym_of_not_mem hnot_mem (State.FreshSym.of_removeAbs hfresh _))
            dsimp [S_r, EnvState.stepTo]; rw [h₁, h₂]; simp [mt symVar_inj.mp hne]
        · dsimp [S_r, EnvState.stepTo] at hf₀ hf₁
          have h := (hback_eq B.absId).1.trans (by
            simpa [(symVar_ne_backVar σ B.absId).symm] using (hback_eq B.absId).2.symm)
          rw [h, hf₁] at hf₀; injection hf₀ with hEq; subst hEq; exact .refl _

/-- `ReorgEnv.endAbstraction` commutes across `StateRelMEnv.moveValue`. -/
theorem endAbstraction_comm_moveValue {S_l : EnvState} {Ω₁ Ω'_r : State} {h : Hole} {v : Val}
    {u : Unnamed} {τ : Ty} {hv? : Option HLLC.Val} {ρ_mv ρ'_r : HLLCEnv} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hS_l : S_l.WF)
    (hlook : S_l.lookup h = some v)
    (hnoOuterLoan : v.hasOuterLoan = Bool.false)
    (hnotInBor : h.insideBorrowedValue = Bool.false)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hupd : S_l.Ω.update h (.bot τ) = some Ω₁)
    (hfresh : Ω₁ (.unnamed u) = Option.none)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h v hv?)
    (href : RefreshHoleRootEnv (Ω₁.set (.unnamed u) v) h (S_l.ρ.setOpt (anonVar u) hv?) ρ_mv)
    (hsize : v.sizeof = τ.sizeof)
    (hnotBot : v.isBot = Bool.false)
    (hty : EqUpToRegions (stateValTy S_l.Ω v) τ)
    (hA : (S_l.stepTo (Ω₁.set (.unnamed u) v) ρ_mv).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsValsHLLC ((Ω₁.set (.unnamed u) v).removeAbs A.absId) A.vals Ω'_r pairs shrPairs)
    (happly : ApplyReleaseAbsValsEnv ((Ω₁.set (.unnamed u) v).removeAbs A.absId) A.absId ρ_mv pairs shrPairs ρ'_r)
    (huniqA : (S_l.stepTo (Ω₁.set (.unnamed u) v) ρ_mv).UniqueAbsAt A.absId) :
    ∃ S'_l, IsEndAbstractionAt A.absId S_l S'_l ∧
      StateRelMEnv 0 S'_l ((S_l.stepTo (Ω₁.set (.unnamed u) v) ρ_mv).stepTo Ω'_r ρ'_r) := by
  let S_r := S_l.stepTo (Ω₁.set (.unnamed u) v) ρ_mv
  have hS_r : S_r.WF :=
    (StateRelMEnv.moveValue hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh heval href hsize hnotBot hty).preserves_wf hS_l
  have hne : h.root.absId? ≠ some A.absId :=
    Hole.root_absId?_ne_some_of_not_insideAbs hnotInAbs A.absId
  have hA₁ : Ω₁.findAbs? A.absId = some A := hA
  have hA_l : S_l.findAbs? A.absId = some A := by
    change S_l.Ω.findAbs? A.absId = some A
    rwa [State.findAbs?_of_update_ne_root_absId hne hupd] at hA₁
  have huniqA_l : S_l.UniqueAbsAt A.absId := State.uniqueAbsAt_of_update_inv hupd huniqA
  let bound := max (S_l.Ω.removeAbs A.absId).maxSym (max u h.root.unnamedId)
  obtain ⟨Ω'_min, pairs_min, shrPairs_min, ρ'_min, hmin, ha_min, hrel_min⟩ :=
    ReleaseAbsValsHLLC.exists_min_rel hS_r hA huniqA hrel_vals happly bound
  have hS'_min : (S_r.stepTo Ω'_min ρ'_min).WF :=
    ReorgEnv.preserves_wf hS_r (.endAbstraction (Or.inl rfl) hA hmin.to_releaseAbsValsHLLC ha_min huniqA)
  dsimp only [S_r, EnvState.stepTo] at hmin; rw [State.removeAbs_set] at hmin
  obtain ⟨Ω₁'_l, hmin₁, rfl⟩ :=
    hmin.pullback_set hfresh (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have hupd_rem : (S_l.Ω.removeAbs A.absId).update h (.bot τ) = some (Ω₁.removeAbs A.absId) :=
    State.update_removeAbs_ne_root hne hupd
  have hlook_rem : (S_l.Ω.removeAbs A.absId).lookup h = some v := by
    rw [State.lookup_removeAbs_ne_root S_l.Ω hne]; exact hlook
  obtain ⟨Ω'_l, hmin_l, hupd_l'⟩ :=
    hmin₁.pullback_update hupd_rem
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      (fun σ' hgt _ => State.freshSym_of_maxSym_lt (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hgt))
  have hlook_l' : Ω'_l.lookup h = some v := by
    rw [hmin_l.lookup_eq (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)), hlook_rem]
  have hfresh_l' : Ω₁'_l (.unnamed u) = Option.none := by
    rw [hmin₁.apply_le_bound (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))]; exact hfresh
  obtain ⟨ρ'_l, ha_l⟩ := ApplyReleaseAbsValsEnv.exists_of_wf hS_l hA_l hmin_l.to_releaseAbsValsHLLC
  have hend_l : IsEndAbstractionAt A.absId S_l (S_l.stepTo Ω'_l ρ'_l) :=
    .step hA_l hmin_l.to_releaseAbsValsHLLC ha_l huniqA_l
  have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hend_l.toReorg
  obtain ⟨hv?', heval'⟩ := EvalHoleOrVal.exists_of_wf hS'_l h (fun _ hc => containsBorrowShrRes_of_lookup hlook_l' hc)
  obtain ⟨ρ'_mid, href'⟩ := RefreshHoleRootEnv.exists_of_wf_find hS'_min hS'_min.wf_Ω hS'_min.uniqueLoanShr
    h (ρ'_l.setOpt (anonVar u) hv?') (fun _ _ => rfl)
  have hty_l' : EqUpToRegions (stateValTy Ω'_l v) τ := hty
  have hstep_mv : StateRelMEnv 0 (S_l.stepTo Ω'_l ρ'_l)
      ((S_l.stepTo Ω'_l ρ'_l).stepTo (Ω₁'_l.set (.unnamed u) v) ρ'_mid) :=
    .moveValue hlook_l' hnoOuterLoan hnotInBor hnotInAbs hupd_l' hfresh_l' heval' href' hsize hnotBot hty_l'
  obtain ⟨x₀, b₀, hA_ρ⟩ := hS_l.abs_bound A (List.mem_of_find?_eq_some hA_l)
  have hmv_back (a : AbsId) : ρ_mv.lookup? (backVar a) = S_l.ρ.lookup? (backVar a) :=
    (href.lookup?_backVar a).trans (HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u a).symm hv?)
  have hmv_sym (σ₀ : SymId) : ρ_mv.lookup? (symVar σ₀) = S_l.ρ.lookup? (symVar σ₀) :=
    (href.lookup?_symVar σ₀).trans (HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u σ₀).symm hv?)
  obtain ⟨hback_eq, hsym_eq⟩ := ha_l.sym_back_eq_of_backVar_eq ha_min ⟨x₀, b₀, hA_ρ, (hmv_back A.absId).trans hA_ρ⟩
  have heq_mid : StateRelMEnv 0 ((S_l.stepTo Ω'_l ρ'_l).stepTo (Ω₁'_l.set (.unnamed u) v) ρ'_mid)
      (S_r.stepTo (Ω₁'_l.set (.unnamed u) v) ρ'_min) :=
    StateRelMEnv.of_wf_sym_abs rfl (hstep_mv.preserves_wf hS'_l) hS'_min
      (fun σ₀ _ => by
        dsimp [S_r, EnvState.stepTo]
        rw [href'.lookup?_symVar, HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u σ₀).symm]
        rcases hsym_eq σ₀ with ⟨_, h₁₂⟩ | ⟨_, h₁, h₂⟩
        · exact h₁₂
        · exact h₁.trans ((hmv_sym σ₀).symm.trans h₂.symm) |>.trans rfl)
      (fun B _ f₀ f₁ hf₀ hf₁ => by
        dsimp [S_r, EnvState.stepTo] at hf₀ hf₁
        rw [href'.lookup?_backVar, HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u B.absId).symm,
            (hback_eq B.absId).1] at hf₀
        rw [(hback_eq B.absId).2] at hf₁
        dsimp [S_r, EnvState.stepTo] at hf₁
        have h : (S_l.ρ.erase (backVar A.absId)).lookup? (backVar B.absId) =
            (ρ_mv.erase (backVar A.absId)).lookup? (backVar B.absId) := by
          simp [HLLCEnv.lookup?_erase, hmv_back B.absId]
        rw [h, hf₁] at hf₀; injection hf₀ with hEq; subst hEq; exact .refl _)
  exact ⟨_, hend_l, (hstep_mv.trans₀ heq_mid).trans₀ hrel_min⟩

/-- `ReorgEnv.endAbstraction` commutes across `StateRelMEnv.toAbs` when `∀ B ∈ As, B.absId ≠ A.absId`. -/
theorem endAbstraction_comm_toAbs_not_mem {S_l : EnvState} {Ω'_r : State} {u : Unnamed} {v : Val}
    {As : List RegionAbs} {e_src : HLLC.Expr} {ρ_out ρ'_r : HLLCEnv} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hS_l : S_l.WF) (hlook : S_l (.unnamed u) = some v)
    (hsrc : ToAbsSourceExpr S_l.Ω S_l.ρ u v e_src)
    (htoAbs : ToAbsEnv e_src v As (S_l.ρ.erase (anonVar u)) 0 ρ_out)
    (hnodup : (As.map RegionAbs.absId).Nodup) (hfresh : ∀ B ∈ As, S_l.FreshAbsId B.absId)
    (hne : ∀ B ∈ As, B.absId ≠ A.absId)
    (hA : (S_l.stepTo ((S_l.Ω.erase (.unnamed u)).pushAbsList As) ρ_out).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsValsHLLC (((S_l.Ω.erase (.unnamed u)).pushAbsList As).removeAbs A.absId) A.vals Ω'_r pairs shrPairs)
    (happly : ApplyReleaseAbsValsEnv (((S_l.Ω.erase (.unnamed u)).pushAbsList As).removeAbs A.absId) A.absId ρ_out pairs shrPairs ρ'_r)
    (huniqA : (S_l.stepTo ((S_l.Ω.erase (.unnamed u)).pushAbsList As) ρ_out).UniqueAbsAt A.absId) :
    ∃ S'_l, IsEndAbstractionAt A.absId S_l S'_l ∧
      StateRelMEnv 0 S'_l ((S_l.stepTo ((S_l.Ω.erase (.unnamed u)).pushAbsList As) ρ_out).stepTo Ω'_r ρ'_r) := by
  let S_r := S_l.stepTo ((S_l.Ω.erase (.unnamed u)).pushAbsList As) ρ_out
  have hS_r : S_r.WF := (StateRelMEnv.toAbs hlook hsrc htoAbs hnodup hfresh).preserves_wf hS_l
  have hA_l : S_l.findAbs? A.absId = some A := by
    change S_l.Ω.findAbs? A.absId = some A
    change ((S_l.Ω.erase (.unnamed u)).pushAbsList As).findAbs? A.absId = some A at hA
    simp only [State.findAbs?, State.pushAbsList, State.erase_abs, List.find?_append] at hA
    cases hfind : S_l.Ω.findAbs? A.absId with
    | some B => simp only [State.findAbs?] at hfind; rw [hfind] at hA; simpa [State.findAbs?, hfind] using hA
    | none => simp only [State.findAbs?] at hfind; rw [hfind, Option.none_or] at hA; exact False.elim (hne A (List.mem_of_find?_eq_some hA) rfl)
  have huniqA_l : S_l.UniqueAbsAt A.absId := State.uniqueAbsAt_of_pushAbsList huniqA
  let bound := max u v.maxSym
  obtain ⟨Ω'_min, pairs_min, shrPairs_min, ρ'_min, hmin, ha_min, hrel_min⟩ :=
    ReleaseAbsValsHLLC.exists_min_rel hS_r hA huniqA hrel_vals happly bound
  have hS'_min : (S_r.stepTo Ω'_min ρ'_min).WF :=
    ReorgEnv.preserves_wf hS_r (.endAbstraction (Or.inl rfl) hA hmin.to_releaseAbsValsHLLC ha_min huniqA)
  dsimp only [S_r, EnvState.stepTo] at hmin
  rw [State.removeAbs_pushAbsList_of_not_mem _ hne, State.removeAbs_erase] at hmin
  let Ω_erased := (S_l.Ω.removeAbs A.absId).erase (.unnamed u)
  let Ω'_erased : State := { Ω'_min with abs := Ω_erased.abs }
  have hmin_erased : ReleaseAbsValsMin bound Ω_erased A.vals Ω'_erased pairs_min shrPairs_min :=
    hmin.with_abs (fun _ _ ⟨B, hB, hcon⟩ => ⟨B, List.mem_append_left As hB, hcon⟩)
  have hmin_set : ReleaseAbsValsMin bound (Ω_erased.set (.unnamed u) v) A.vals
      (Ω'_erased.set (.unnamed u) v) pairs_min shrPairs_min :=
    hmin_erased.set_comm (id := .unnamed u) (v₀ := v) (Nat.le_max_left u v.maxSym) (Nat.le_max_right u v.maxSym)
  have hlook_rem : (S_l.Ω.removeAbs A.absId) (.unnamed u) = some v := hlook
  rw [State.set_erase_of_eq hlook_rem] at hmin_set
  let Ω'_l := Ω'_erased.set (.unnamed u) v
  have hlook'_l : Ω'_l (.unnamed u) = some v := State.set_self _ _ _
  have herase'_l : Ω'_l.erase (.unnamed u) = Ω'_erased :=
    State.erase_set_of_none (by
      rw [hmin_erased.apply_le_bound (id := .unnamed u) (Nat.le_max_left u v.maxSym)]; exact State.erase_self _ _) v
  have hpush_eq : (Ω'_l.erase (.unnamed u)).pushAbsList As = Ω'_min := by
    rw [herase'_l]; refine State.ext (Ω₁ := Ω'_erased.pushAbsList As) (Ω₂ := Ω'_min) (fun _ => rfl) ?_
    simp only [State.pushAbsList, Ω'_erased, Ω_erased, State.erase_abs]; exact hmin.abs_eq.symm
  have hfresh'_l : ∀ B ∈ As, Ω'_l.FreshAbsId B.absId := fun B hB =>
    State.FreshAbsId.of_removeAbs (hfresh B hB) A.absId
  obtain ⟨ρ'_l, ha_l⟩ := ApplyReleaseAbsValsEnv.exists_of_wf hS_l hA_l hmin_set.to_releaseAbsValsHLLC
  have hend_l : IsEndAbstractionAt A.absId S_l (S_l.stepTo Ω'_l ρ'_l) :=
    .step hA_l hmin_set.to_releaseAbsValsHLLC ha_l huniqA_l
  have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hend_l.toReorg
  have hu_eq : ρ'_l.lookup? (anonVar u) = S_l.ρ.lookup? (anonVar u) :=
    ha_l.lookup?_anonVar_of_not_mem
      (fun _ _ hm => Nat.not_lt.mpr (Nat.le_max_left u v.maxSym) (hmin.pairs_gt_bound hm).1)
      (fun _ _ hm => Nat.not_lt.mpr (Nat.le_max_left u v.maxSym) (hmin.shrPairs_gt_bound hm))
  have he_src : ∀ ρ : HLLCEnv, e_src.substMany ρ = e_src := by cases hsrc <;> intro _ <;> simp
  have hsrc' : ToAbsSourceExpr Ω'_l ρ'_l u v e_src := by
    cases hsrc with
    | bound hb => exact .bound (hu_eq.trans hb)
    | unbound hbot hu => exact .unbound hbot (hu_eq.trans hu)
  obtain ⟨ρ'_mid, htoAbs', hs_ta, hb_ta, hm_ta⟩ := htoAbs.reexec_closed he_src (ρ'_l.erase (anonVar u))
  have hstep_toAbs : StateRelMEnv 0 (S_l.stepTo Ω'_l ρ'_l) ((S_l.stepTo Ω'_l ρ'_l).stepTo Ω'_min ρ'_mid) := by
    have h := StateRelMEnv.toAbs (S_l := S_l.stepTo Ω'_l ρ'_l) hlook'_l hsrc' htoAbs' hnodup hfresh'_l
    dsimp only [EnvState.stepTo] at h; rwa [hpush_eq] at h
  obtain ⟨x₀, b₀, hA_ρ⟩ := hS_l.abs_bound A (List.mem_of_find?_eq_some hA_l)
  have hA_out : ρ_out.lookup? (backVar A.absId) = S_l.ρ.lookup? (backVar A.absId) :=
    (hb_ta A.absId hne).2.trans (by simp [(anonVar_ne_backVar u A.absId).symm])
  obtain ⟨hback_eq, hsym_eq⟩ := ha_l.sym_back_eq_of_backVar_eq ha_min ⟨x₀, b₀, hA_ρ, hA_out.trans hA_ρ⟩
  dsimp [S_r, EnvState.stepTo] at hback_eq hsym_eq
  have heq_mid : StateRelMEnv 0 ((S_l.stepTo Ω'_l ρ'_l).stepTo Ω'_min ρ'_mid) (S_r.stepTo Ω'_min ρ'_min) :=
    StateRelMEnv.of_wf_sym_abs rfl (hstep_toAbs.preserves_wf hS'_l) hS'_min
      (fun σ₀ _ => by
        dsimp [S_r, EnvState.stepTo]
        rw [(hs_ta σ₀).1]; simp only [HLLCEnv.lookup?_erase, (anonVar_ne_symVar u σ₀).symm, ↓reduceIte]
        rcases hsym_eq σ₀ with ⟨_, h₁₂⟩ | ⟨_, h₁, h₂⟩
        · exact h₁₂
        · rw [h₁, h₂, (hs_ta σ₀).2]; simp [(anonVar_ne_symVar u σ₀).symm])
      (fun B _ f₀ f₁ hf₀ hf₁ => by
        dsimp [S_r, EnvState.stepTo] at hf₀ hf₁
        by_cases hex : ∃ C ∈ As, C.absId = B.absId
        · obtain ⟨C, hC, hEq⟩ := hex
          have h := (hm_ta C hC).trans (by simp [mt backVar_inj.mp (hne C hC)] :
            ρ_out.lookup? (backVar C.absId) = (ρ_out.erase (backVar A.absId)).lookup? (backVar C.absId))
            |>.trans (hback_eq C.absId).2.symm
          rw [hEq] at h; rw [h, hf₁] at hf₀; injection hf₀ with hEq'; subst hEq'; exact .refl _
        · have hnotB : ∀ C ∈ As, C.absId ≠ B.absId := fun C hC hEq => hex ⟨C, hC, hEq⟩
          have h := (hb_ta B.absId hnotB).1.trans (by simp [(anonVar_ne_backVar u B.absId).symm]) |>.trans (hback_eq B.absId).1
            |>.trans (by simp [HLLCEnv.lookup?_erase, (hb_ta B.absId hnotB).2, (anonVar_ne_backVar u B.absId).symm] :
              (S_l.ρ.erase (backVar A.absId)).lookup? (backVar B.absId) =
              (ρ_out.erase (backVar A.absId)).lookup? (backVar B.absId))
            |>.trans (hback_eq B.absId).2.symm
          rw [h, hf₁] at hf₀; injection hf₀ with hEq; subst hEq; exact .refl _)
  exact ⟨_, hend_l, (hstep_toAbs.trans₀ heq_mid).trans₀ hrel_min⟩

theorem endAbstraction_comm_toAbs_mem
    {S_l : EnvState} {Ω'_r : State} {u : Unnamed} {v : Val} {As : List RegionAbs}
    {e_src : HLLC.Expr} {ρ_out ρ'_r : HLLCEnv} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hS_l : S_l.WF)
    (hlook : S_l (.unnamed u) = some v)
    (hsrc : ToAbsSourceExpr S_l.Ω S_l.ρ u v e_src)
    (htoAbs : ToAbsEnv e_src v As (S_l.ρ.erase (anonVar u)) 0 ρ_out)
    (hnodup : (As.map RegionAbs.absId).Nodup)
    (hfresh : ∀ B ∈ As, S_l.FreshAbsId B.absId)
    (hnot_ne : ¬ ∀ B ∈ As, B.absId ≠ A.absId)
    (hA : ((S_l.Ω.erase (.unnamed u)).pushAbsList As).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsValsHLLC (((S_l.Ω.erase (.unnamed u)).pushAbsList As).removeAbs A.absId) A.vals Ω'_r pairs shrPairs)
    (happly : ApplyReleaseAbsValsEnv (((S_l.Ω.erase (.unnamed u)).pushAbsList As).removeAbs A.absId) A.absId ρ_out pairs shrPairs ρ'_r) :
    StateRelMEnv 0 S_l ((S_l.stepTo ((S_l.Ω.erase (.unnamed u)).pushAbsList As) ρ_out).stepTo Ω'_r ρ'_r) :=
  StateRelMEnv.endAbstraction_toAbs_mem hS_l hlook hsrc htoAbs hnodup hfresh hnot_ne hA hrel_vals happly

theorem endAbstraction_comm_clearAbs {S_l : EnvState} {Ω'_r : State} {A_clear A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ρ'_r : HLLCEnv}
    (hS_l : S_l.WF)
    (hA_clear : S_l.findAbs? A_clear.absId = some A_clear)
    (hempty : A_clear.vals = [])
    (huniq_clear : S_l.UniqueAbsAt A_clear.absId)
    (hA : (S_l.stepTo (S_l.Ω.removeAbs A_clear.absId) (S_l.ρ.erase (backVar A_clear.absId))).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsValsHLLC ((S_l.Ω.removeAbs A_clear.absId).removeAbs A.absId) A.vals Ω'_r pairs shrPairs)
    (happly : ApplyReleaseAbsValsEnv ((S_l.Ω.removeAbs A_clear.absId).removeAbs A.absId)
      A.absId (S_l.ρ.erase (backVar A_clear.absId)) pairs shrPairs ρ'_r)
    (huniqA : (S_l.stepTo (S_l.Ω.removeAbs A_clear.absId) (S_l.ρ.erase (backVar A_clear.absId))).UniqueAbsAt A.absId) :
    ∃ S'_l, IsEndAbstractionAt A.absId S_l S'_l ∧
      StateRelMEnv 0 S'_l ((S_l.stepTo (S_l.Ω.removeAbs A_clear.absId) (S_l.ρ.erase (backVar A_clear.absId))).stepTo Ω'_r ρ'_r) := by
  let S_r := S_l.stepTo (S_l.Ω.removeAbs A_clear.absId) (S_l.ρ.erase (backVar A_clear.absId))
  have hS_r : S_r.WF := (StateRelMEnv.clearAbs hA_clear hempty huniq_clear).preserves_wf hS_l
  have hne : A.absId ≠ A_clear.absId := fun hEq => by
    change (S_l.Ω.removeAbs A_clear.absId).findAbs? A.absId = some A at hA
    rw [hEq, State.findAbs?_removeAbs_self] at hA; contradiction
  have hA_l : S_l.findAbs? A.absId = some A := by
    change S_l.Ω.findAbs? A.absId = some A
    change (S_l.Ω.removeAbs A_clear.absId).findAbs? A.absId = some A at hA
    rwa [State.findAbs?_removeAbs_ne S_l.Ω hne] at hA
  have huniqA_l : S_l.UniqueAbsAt A.absId := State.uniqueAbsAt_of_removeAbs_ne hne huniqA
  let bound := (S_l.Ω.removeAbs A.absId).maxSym
  obtain ⟨Ω'_min, pairs_min, shrPairs_min, ρ'_min, hmin, ha_min, hrel_min⟩ :=
    ReleaseAbsValsHLLC.exists_min_rel hS_r hA huniqA hrel_vals happly bound
  have hS'_min : (S_r.stepTo Ω'_min ρ'_min).WF :=
    ReorgEnv.preserves_wf hS_r (.endAbstraction (Or.inl rfl) hA hmin.to_releaseAbsValsHLLC ha_min huniqA)
  dsimp only [S_r, EnvState.stepTo] at hmin; rw [State.removeAbs_comm] at hmin
  let Ω'_l : State := { Ω'_min with abs := (S_l.Ω.removeAbs A.absId).abs }
  have hmin_l : ReleaseAbsValsMin bound (S_l.Ω.removeAbs A.absId) A.vals Ω'_l pairs_min shrPairs_min :=
    hmin.with_abs_of_maxSym_le (Nat.le_refl bound)
  have hA_clear' : (S_l.stepTo Ω'_l S_l.ρ).findAbs? A_clear.absId = some A_clear := by
    change (S_l.Ω.removeAbs A.absId).findAbs? A_clear.absId = some A_clear
    rwa [State.findAbs?_removeAbs_ne S_l.Ω hne.symm]
  have hrem_eq : Ω'_l.removeAbs A_clear.absId = Ω'_min :=
    State.ext (fun _ => rfl) (by simp only [State.removeAbs, Ω'_l]; exact hmin.abs_eq.symm)
  obtain ⟨ρ'_l, ha_l⟩ := ApplyReleaseAbsValsEnv.exists_of_wf hS_l hA_l hmin_l.to_releaseAbsValsHLLC
  have hend_l : IsEndAbstractionAt A.absId S_l (S_l.stepTo Ω'_l ρ'_l) :=
    .step hA_l hmin_l.to_releaseAbsValsHLLC ha_l huniqA_l
  have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hend_l.toReorg
  have hstep : StateRelMEnv 0 (S_l.stepTo Ω'_l ρ'_l)
      ((S_l.stepTo Ω'_l ρ'_l).stepTo Ω'_min (ρ'_l.erase (backVar A_clear.absId))) := by
    have h := StateRelMEnv.clearAbs (S_l := S_l.stepTo Ω'_l ρ'_l) hA_clear' hempty (huniq_clear.removeAbs A.absId)
    dsimp only [EnvState.stepTo] at h; rwa [hrem_eq] at h
  obtain ⟨x₀, b₀, hA_ρ⟩ := hS_l.abs_bound A (List.mem_of_find?_eq_some hA_l)
  obtain ⟨hback_eq, hsym_eq⟩ := ha_l.sym_back_eq_of_backVar_eq ha_min
    ⟨x₀, b₀, hA_ρ, by dsimp [S_r, EnvState.stepTo]; simp [mt backVar_inj.mp hne, hA_ρ]⟩
  dsimp [S_r, EnvState.stepTo] at hback_eq hsym_eq
  have heq_mid : StateRelMEnv 0 ((S_l.stepTo Ω'_l ρ'_l).stepTo Ω'_min (ρ'_l.erase (backVar A_clear.absId)))
      (S_r.stepTo Ω'_min ρ'_min) :=
    StateRelMEnv.of_wf_sym_abs rfl (hstep.preserves_wf hS'_l) hS'_min
      (fun σ₀ _ => by
        dsimp [S_r, EnvState.stepTo]; simp only [HLLCEnv.lookup?_erase, symVar_ne_backVar, ↓reduceIte]
        rcases hsym_eq σ₀ with ⟨_, h₁₂⟩ | ⟨_, h₁, h₂⟩
        · exact h₁₂
        · rw [h₁, h₂]; simp [symVar_ne_backVar])
      (fun B _ f₀ f₁ hf₀ hf₁ => by
        dsimp [S_r, EnvState.stepTo] at hf₀ hf₁
        have h : (ρ'_l.erase (backVar A_clear.absId)).lookup? (backVar B.absId) = ρ'_min.lookup? (backVar B.absId) := by
          simp only [HLLCEnv.lookup?_erase, (hback_eq B.absId).1, (hback_eq B.absId).2]
          by_cases h₁ : backVar B.absId = backVar A_clear.absId <;>
          by_cases h₂ : backVar B.absId = backVar A.absId <;> simp [h₁, h₂]
        rw [h, hf₁] at hf₀; injection hf₀ with hEq; subst hEq; exact .refl _)
  exact ⟨_, hend_l, (hstep.trans₀ heq_mid).trans₀ hrel_min⟩

theorem endAbstraction_comm_anonValue {S_l : EnvState} {Ω'_r : State} {u : Unnamed} {v : Val}
    {hv? : Option HLLC.Val} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ρ'_r : HLLCEnv}
    (hS_l : S_l.WF)
    (hfreshAnon : S_l (.unnamed u) = Option.none)
    (hclear : v.isAnonClearable = Bool.true)
    (heval : EvalValDefault S_l.Ω S_l.ρ v hv?)
    (hA : (S_l.stepTo (S_l.Ω.set (.unnamed u) v) (S_l.ρ.setOpt (anonVar u) hv?)).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsValsHLLC ((S_l.Ω.set (.unnamed u) v).removeAbs A.absId) A.vals Ω'_r pairs shrPairs)
    (happly : ApplyReleaseAbsValsEnv ((S_l.Ω.set (.unnamed u) v).removeAbs A.absId)
      A.absId (S_l.ρ.setOpt (anonVar u) hv?) pairs shrPairs ρ'_r)
    (huniqA : (S_l.stepTo (S_l.Ω.set (.unnamed u) v) (S_l.ρ.setOpt (anonVar u) hv?)).UniqueAbsAt A.absId) :
    ∃ S'_l, IsEndAbstractionAt A.absId S_l S'_l ∧
      StateRelMEnv 0 S'_l ((S_l.stepTo (S_l.Ω.set (.unnamed u) v) (S_l.ρ.setOpt (anonVar u) hv?)).stepTo Ω'_r ρ'_r) := by
  let S_r := S_l.stepTo (S_l.Ω.set (.unnamed u) v) (S_l.ρ.setOpt (anonVar u) hv?)
  have hS_r : S_r.WF := (StateRelMEnv.anonValue hfreshAnon hclear heval).preserves_wf hS_l
  have hA_l : S_l.findAbs? A.absId = some A := hA
  have huniqA_l : S_l.UniqueAbsAt A.absId := huniqA
  obtain ⟨Ω'_min, pairs_min, shrPairs_min, ρ'_min, hmin, ha_min, hrel_min⟩ :=
    ReleaseAbsValsHLLC.exists_min_rel hS_r hA huniqA hrel_vals happly u
  have hS'_min : (S_r.stepTo Ω'_min ρ'_min).WF :=
    ReorgEnv.preserves_wf hS_r (.endAbstraction (Or.inl rfl) hA hmin.to_releaseAbsValsHLLC ha_min huniqA)
  dsimp only [S_r, EnvState.stepTo] at hmin; rw [State.removeAbs_set] at hmin
  obtain ⟨Ω'_l, hmin_l, rfl⟩ := hmin.pullback_set hfreshAnon (Nat.le_refl u)
  have hfresh'_l : Ω'_l (.unnamed u) = Option.none := by
    rw [hmin_l.apply_le_bound (id := .unnamed u) (Nat.le_refl u)]; exact hfreshAnon
  obtain ⟨ρ'_l, ha_l⟩ := ApplyReleaseAbsValsEnv.exists_of_wf hS_l hA_l hmin_l.to_releaseAbsValsHLLC
  have hend_l : IsEndAbstractionAt A.absId S_l (S_l.stepTo Ω'_l ρ'_l) :=
    .step hA_l hmin_l.to_releaseAbsValsHLLC ha_l huniqA_l
  have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hend_l.toReorg
  obtain ⟨hv?', heval'⟩ := EvalValDefault.exists_of_isAnonClearable Ω'_l ρ'_l hclear
  have hstep : StateRelMEnv 0 (S_l.stepTo Ω'_l ρ'_l) _ :=
    StateRelMEnv.anonValue (S_l := S_l.stepTo Ω'_l ρ'_l) hfresh'_l hclear heval'
  obtain ⟨x₀, b₀, hA_ρ⟩ := hS_l.abs_bound A (List.mem_of_find?_eq_some hA_l)
  obtain ⟨hback_eq, hsym_eq⟩ := ha_l.sym_back_eq_of_backVar_eq ha_min
    ⟨x₀, b₀, hA_ρ, by dsimp [S_r, EnvState.stepTo]; rw [HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u A.absId).symm]; exact hA_ρ⟩
  dsimp [S_r, EnvState.stepTo] at hback_eq hsym_eq
  have heq_mid : StateRelMEnv 0 ((S_l.stepTo Ω'_l ρ'_l).stepTo (Ω'_l.set (.unnamed u) v) (ρ'_l.setOpt (anonVar u) hv?'))
      (S_r.stepTo (Ω'_l.set (.unnamed u) v) ρ'_min) :=
    StateRelMEnv.of_wf_sym_abs rfl (hstep.preserves_wf hS'_l) hS'_min
      (fun σ₀ _ => by
        dsimp [S_r, EnvState.stepTo]
        rw [HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u σ₀).symm]
        rcases hsym_eq σ₀ with ⟨_, h₁₂⟩ | ⟨_, h₁, h₂⟩
        · exact h₁₂
        · rw [h₁, h₂, HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u σ₀).symm])
      (fun B _ f₀ f₁ hf₀ hf₁ => by
        dsimp [S_r, EnvState.stepTo] at hf₀ hf₁
        rw [HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u B.absId).symm, (hback_eq B.absId).1] at hf₀
        rw [(hback_eq B.absId).2] at hf₁
        have h : (S_l.ρ.erase (backVar A.absId)).lookup? (backVar B.absId) =
            ((S_l.ρ.setOpt (anonVar u) hv?).erase (backVar A.absId)).lookup? (backVar B.absId) := by
          simp [HLLCEnv.lookup?_erase, HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u B.absId).symm]
        rw [h, hf₁] at hf₀; injection hf₀ with hEq; subst hEq; exact .refl _)
  exact ⟨_, hend_l, (hstep.trans₀ heq_mid).trans₀ hrel_min⟩

theorem endAbstraction_comm_absClearValue {S_l : EnvState} {Ω'_r : State} {A_clear A : RegionAbs}
    {v : Val} {pre suf : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ρ'_r : HLLCEnv}
    (hS_l : S_l.WF)
    (hA_clear : S_l.findAbs? A_clear.absId = some A_clear)
    (hplain : v.hasNoLoansOrBorrows = Bool.true)
    (hvals : A_clear.vals = pre ++ [v] ++ suf)
    (huniq_clear : S_l.UniqueAbsAt A_clear.absId)
    (hA : (S_l.stepTo (S_l.Ω.updateAbsVals A_clear.absId (pre ++ suf)) S_l.ρ).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsValsHLLC ((S_l.Ω.updateAbsVals A_clear.absId (pre ++ suf)).removeAbs A.absId)
      A.vals Ω'_r pairs shrPairs)
    (happly : ApplyReleaseAbsValsEnv ((S_l.Ω.updateAbsVals A_clear.absId (pre ++ suf)).removeAbs A.absId)
      A.absId S_l.ρ pairs shrPairs ρ'_r)
    (huniqA : (S_l.stepTo (S_l.Ω.updateAbsVals A_clear.absId (pre ++ suf)) S_l.ρ).UniqueAbsAt A.absId) :
    ∃ S'_l, IsEndAbstractionAt A.absId S_l S'_l ∧
      StateRelMEnv 0 S'_l ((S_l.stepTo (S_l.Ω.updateAbsVals A_clear.absId (pre ++ suf)) S_l.ρ).stepTo Ω'_r ρ'_r) := by
  by_cases hEq_id : A.absId = A_clear.absId
  · have hA_eq : A = { A_clear with vals := pre ++ suf } := by
      change (S_l.Ω.updateAbsVals A_clear.absId (pre ++ suf)).findAbs? A.absId = some A at hA
      rw [hEq_id, State.findAbs?_updateAbsVals_self hA_clear] at hA
      exact (Option.some.inj hA).symm
    have hrem_eq : (S_l.Ω.updateAbsVals A_clear.absId (pre ++ suf)).removeAbs A.absId =
        S_l.Ω.removeAbs A_clear.absId := by
      rw [hEq_id]; exact State.removeAbs_updateAbsVals_self S_l.Ω A_clear.absId (pre ++ suf)
    rw [hrem_eq, hA_eq] at hrel_vals
    rw [hrem_eq, hEq_id] at happly
    have hrel_vals_l : ReleaseAbsValsHLLC (S_l.Ω.removeAbs A_clear.absId) A_clear.vals Ω'_r pairs shrPairs := by
      rw [hvals]; exact (ReleaseAbsValsHLLC.insert_plain_iff hplain).mpr hrel_vals
    exact ⟨S_l.stepTo Ω'_r ρ'_r, .step hA_clear hrel_vals_l happly huniq_clear hEq_id.symm, .refl _⟩
  · let S_r := S_l.stepTo (S_l.Ω.updateAbsVals A_clear.absId (pre ++ suf)) S_l.ρ
    have hS_r : S_r.WF := (StateRelMEnv.absClearValue hA_clear hplain hvals huniq_clear).preserves_wf hS_l
    have hA_l : S_l.findAbs? A.absId = some A := by
      change S_l.Ω.findAbs? A.absId = some A
      change (S_l.Ω.updateAbsVals A_clear.absId (pre ++ suf)).findAbs? A.absId = some A at hA
      rwa [State.findAbs?_updateAbsVals_ne S_l.Ω hEq_id] at hA
    have huniqA_l : S_l.UniqueAbsAt A.absId :=
      (State.uniqueAbsAt_updateAbsVals S_l.Ω A_clear.absId _ A.absId).mp huniqA
    let bound := (S_l.Ω.removeAbs A.absId).maxSym
    obtain ⟨Ω'_min, pairs_min, shrPairs_min, ρ'_min, hmin, ha_min, hrel_min⟩ :=
      ReleaseAbsValsHLLC.exists_min_rel hS_r hA huniqA hrel_vals happly bound
    have hS'_min : (S_r.stepTo Ω'_min ρ'_min).WF :=
      ReorgEnv.preserves_wf hS_r (.endAbstraction (Or.inl rfl) hA hmin.to_releaseAbsValsHLLC ha_min huniqA)
    dsimp only [S_r, EnvState.stepTo] at hmin
    rw [State.removeAbs_updateAbsVals_ne S_l.Ω (Ne.symm hEq_id)] at hmin
    let Ω'_l : State := { Ω'_min with abs := (S_l.Ω.removeAbs A.absId).abs }
    have hmin_l : ReleaseAbsValsMin bound (S_l.Ω.removeAbs A.absId) A.vals Ω'_l pairs_min shrPairs_min :=
      hmin.with_abs_of_maxSym_le (Nat.le_refl bound)
    have hA_clear' : (S_l.stepTo Ω'_l S_l.ρ).findAbs? A_clear.absId = some A_clear := by
      change (S_l.Ω.removeAbs A.absId).findAbs? A_clear.absId = some A_clear
      rwa [State.findAbs?_removeAbs_ne S_l.Ω (Ne.symm hEq_id)]
    have hupd_eq : Ω'_l.updateAbsVals A_clear.absId (pre ++ suf) = Ω'_min :=
      State.ext (fun _ => rfl) (by simp only [State.updateAbsVals, Ω'_l]; exact hmin.abs_eq.symm)
    obtain ⟨ρ'_l, ha_l⟩ := ApplyReleaseAbsValsEnv.exists_of_wf hS_l hA_l hmin_l.to_releaseAbsValsHLLC
    have hend_l : IsEndAbstractionAt A.absId S_l (S_l.stepTo Ω'_l ρ'_l) :=
      .step hA_l hmin_l.to_releaseAbsValsHLLC ha_l huniqA_l
    have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hend_l.toReorg
    have hstep : StateRelMEnv 0 (S_l.stepTo Ω'_l ρ'_l) ((S_l.stepTo Ω'_l ρ'_l).stepTo Ω'_min ρ'_l) := by
      have h : StateRelMEnv 0 (S_l.stepTo Ω'_l ρ'_l) _ :=
        StateRelMEnv.absClearValue (S_l := S_l.stepTo Ω'_l ρ'_l) hA_clear' hplain hvals (huniq_clear.removeAbs A.absId)
      dsimp only [EnvState.stepTo] at h; rwa [hupd_eq] at h
    obtain ⟨x₀, b₀, hA_ρ⟩ := hS_l.abs_bound A (List.mem_of_find?_eq_some hA_l)
    obtain ⟨hback_eq, hsym_eq⟩ := ha_l.sym_back_eq_of_backVar_eq ha_min ⟨x₀, b₀, hA_ρ, hA_ρ⟩
    have heq_mid : StateRelMEnv 0 ((S_l.stepTo Ω'_l ρ'_l).stepTo Ω'_min ρ'_l) (S_r.stepTo Ω'_min ρ'_min) :=
      StateRelMEnv.of_wf_sym_abs rfl (hstep.preserves_wf hS'_l) hS'_min
        (fun σ₀ _ => by
          rcases hsym_eq σ₀ with ⟨_, h₁₂⟩ | ⟨_, h₁, h₂⟩
          · exact h₁₂
          · exact h₁.trans h₂.symm)
        (fun B _ f₀ f₁ hf₀ hf₁ => by
          dsimp [S_r, EnvState.stepTo] at hf₀ hf₁
          have h := (hback_eq B.absId).1.trans (hback_eq B.absId).2.symm
          rw [h, hf₁] at hf₀; injection hf₀ with hEq; subst hEq; exact .refl _)
    exact ⟨_, hend_l, (hstep.trans₀ heq_mid).trans₀ hrel_min⟩

theorem applyAbsPermHLLC_eval_unit {A : RegionAbs} {vals' : List Val} {ρ : HLLCEnv} {f_A : HLLC.Val}
    (hA_noLoans : A.loansMutTyped = [])
    (hA'_noLoans : ({ A with vals := vals' } : RegionAbs).loansMutTyped = [])
    (hno : ρ.NoTmpVars)
    (hlk : ρ.lookup? (backVar A.absId) = some f_A)
    (hf : ClosureSemWF (mkTupleTy A.loanMutTys) (mkTupleTy A.borrowMutTys) f_A) :
    let A' : RegionAbs := { A with vals := vals' }
    ∃ f' bvs,
      (applyAbsPermHLLC A vals' ρ).lookup? (backVar A.absId) = some f' ∧
      List.Forall₂ (HLLC.ValHasType []) bvs A.borrowMutTys ∧
      EvalPureHLLC (.app (.val f_A) (.val (.lit .unit))) (some (mkTupleVal bvs)) ∧
      EvalPureHLLC (.app (.val f') (.val (.lit .unit)))
        (some (mkTupleVal (A'.borrowsMutTyped.map (lookupLoanVal (A.borrowsMutTyped.zip bvs))))) := by
  intro A'
  have hunit : HLLC.ValHasType [] (.lit .unit) (mkTupleTy A.loanMutTys) := by
    simpa [RegionAbs.loanMutTys, hA_noLoans, mkTupleVal] using valHasType_mkTupleVal (prog := []) (vs := []) (τs := []) .nil
  obtain ⟨out_A, hp_A, hout_ty⟩ := hf.2 (.lit .unit) hunit
  obtain ⟨bvs, rfl, hbvs⟩ := exists_of_valHasType_mkTupleTy A.borrowMutTys hout_ty
  let m' := A'.loansMutTyped.length; let n := A.borrowsMutTyped.length
  let inVars' := (List.range m').map (fun i => tmpVar (1 + i))
  let outVars := (List.range n).map (fun i => tmpVar (1 + m' + i))
  let inTable' := A'.loansMutTyped.zip inVars'; let outTable := A.borrowsMutTyped.zip outVars
  let argsForA := A.loansMutTyped.map (lookupLoanVarExpr inTable')
  let outExprs' := A'.borrowsMutTyped.map (lookupLoanVarExpr outTable)
  let tmpScratch := 1 + m' + n + 1
  let body := letTuple inVars' (.var (tmpVar 0))
    (letTuple outVars (.app (.var (backVar A.absId)) (mkTupleExpr argsForA))
      (mkTupleExpr outExprs') (tmpScratch + inVars'.length)) tmpScratch
  refine ⟨.lam (tmpVar 0) (body.substMany ρ), bvs,
    by dsimp only [applyAbsPermHLLC]; rw [HLLCEnv.lookup?_set]; simp only [↓reduceIte]; rfl,
    hbvs, hp_A, ?_⟩
  have hm'_zero : m' = 0 := by dsimp [m', A']; rw [hA'_noLoans]; rfl
  have hin_nil : inVars' = [] := by simp [inVars', hm'_zero]
  have ha_eq : mkTupleExpr argsForA = .val (.lit .unit) := by simp [argsForA, hA_noLoans, mkTupleExpr]
  have hout_rng : ∀ q x, (q, x) ∈ outTable → ∃ k, 1 + m' ≤ k ∧ k < 1 + m' + n ∧ x = tmpVar k := fun _ x hxz => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.of_mem_zip hxz).2; have := List.mem_range.mp hi; exact ⟨1 + m' + i, by omega, by omega, rfl⟩
  have hout_sub : (mkTupleExpr outExprs').substMany ρ = mkTupleExpr outExprs' := by
    rw [substMany_mkTupleExpr, List.map_map]; congr 1
    exact List.map_congr_left (fun p _ => substMany_lookupLoanVarExpr_of_noTmpVars hno (fun q x h => by obtain ⟨k, _, _, hk⟩ := hout_rng q x h; exact ⟨k, hk⟩) p)
  have hsub : body.substMany ρ = letTuple [] (.var (tmpVar 0))
      (letTuple outVars (.app (.val f_A) (.val (.lit .unit))) (mkTupleExpr outExprs') (tmpScratch + 0)) tmpScratch := by
    dsimp only [body]; rw [hin_nil, ha_eq]
    rw [substMany_letTuple_of_noTmpVars hno [] _ _ _ (by simp), HLLC.Expr.substMany_var, hno 0,
        substMany_letTuple_of_noTmpVars hno outVars _ _ _ (fun x hx => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact ⟨1 + m' + i, rfl⟩),
        HLLC.Expr.substMany_app, HLLC.Expr.substMany_var, hlk, HLLC.Expr.substMany_val, hout_sub]; rfl
  rw [hsub]
  have hout_ty' : HLLC.ValHasType [] (mkTupleVal (A'.borrowsMutTyped.map (lookupLoanVal (A.borrowsMutTyped.zip bvs)))) (mkTupleTy A'.borrowMutTys) := by
    refine valHasType_mkTupleVal ?_; dsimp only [RegionAbs.borrowMutTys]
    clear hp_A hout_ty
    induction A'.borrowsMutTyped with
    | nil => exact .nil
    | cons p ps ih => exact .cons (lookupLoanVal_hasType hbvs p) ih
  have hnolam := valHasType_hasNoLam_of_hasNoFn hout_ty' (borrowMutTys_hasNoFn A')
  have h_hv : ∀ idx, (idx = 0 ∨ tmpScratch ≤ idx) → (mkTupleExpr outExprs').hasVar (tmpVar idx) = Bool.false := fun idx hidx =>
    hasVar_mkTupleExpr_false (fun e he => by
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
      exact hasVar_lookupLoanVarExpr_false (fun q x h hE => by obtain ⟨k, _, _, rfl⟩ := hout_rng q x h; have := tmpVar_inj.mp hE; omega) p)
  refine evalPure_app_letTuple_lam (lvs := []) hnolam rfl (by simp)
    (hasVar_letTuple_false _ _ _ _ rfl (h_hv 0 (.inl rfl)))
    (fun j hj => hasVar_letTuple_false _ _ _ _ rfl (h_hv j (.inr hj))) ?_
  refine evalPure_letTuple_exact (lvs := bvs) hnolam
    (by have := hbvs.length_eq; simp [outVars, n, RegionAbs.borrowMutTys] at this ⊢; omega)
    (fun x hx j hj hE => by obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; have := List.mem_range.mp hi; have := tmpVar_inj.mp hE; omega)
    (fun j hj => h_hv j (.inr (by omega)))
    (by simp [HLLC.Expr.substMany_app, HLLC.Expr.substMany_val]; exact hp_A) ?_
  have hvta := VarValTableAgree.of_setList_zip (loans := A.borrowsMutTyped) (xs := outVars) (vs := bvs)
    (HLLCEnv.setList [] ([] : List (Var × HLLC.Val)))
    (nodup_map_tmpVar_range (1 + m') n) (by simp [outVars, n]) (by simpa [RegionAbs.borrowMutTys] using hbvs.length_eq)
  exact .val (mkTupleExpr_stepEval_map _ _ _ (fun p _ => hvta.stepEval p))

theorem endAbstraction_comm_absPerm_eq {S_l : EnvState} {Ω'_r : State} {A_perm A : RegionAbs}
    {vals' : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ρ'_r : HLLCEnv}
    (hS_l : S_l.SemWF [])
    (hA_perm : S_l.findAbs? A_perm.absId = some A_perm)
    (hperm : A_perm.vals.Perm vals')
    (huniq_perm : S_l.UniqueAbsAt A_perm.absId)
    (hEq_id : A.absId = A_perm.absId)
    (hA : (S_l.permAbsVals A_perm vals').findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsValsHLLC ((S_l.permAbsVals A_perm vals').Ω.removeAbs A.absId) A.vals Ω'_r pairs shrPairs)
    (happly : ApplyReleaseAbsValsEnv ((S_l.permAbsVals A_perm vals').Ω.removeAbs A.absId)
      A.absId (S_l.permAbsVals A_perm vals').ρ pairs shrPairs ρ'_r)
    (huniqA : (S_l.permAbsVals A_perm vals').UniqueAbsAt A.absId) :
    ∃ S'_l, IsEndAbstractionAt A.absId S_l S'_l ∧
      StateRelMEnv 0 S'_l ((S_l.permAbsVals A_perm vals').stepTo Ω'_r ρ'_r) := by
  let S_r := S_l.permAbsVals A_perm vals'
  have hS_r_wf : S_r.WF := (StateRelMEnv.absPerm hA_perm hperm huniq_perm).preserves_wf hS_l.wf
  have hend_r : ReorgEnv .llbcPlus S_r (S_r.stepTo Ω'_r ρ'_r) :=
    .endAbstraction (Or.inl rfl) hA hrel_vals happly huniqA
  have hA_eq : A = { A_perm with vals := vals' } := by
    change (S_l.Ω.updateAbsVals A_perm.absId vals').findAbs? A.absId = some A at hA
    rw [hEq_id, State.findAbs?_updateAbsVals_self hA_perm] at hA
    exact (Option.some.inj hA).symm
  have hrem_eq : S_r.Ω.removeAbs A.absId = S_l.Ω.removeAbs A_perm.absId := by
    change (S_l.Ω.updateAbsVals A_perm.absId vals').removeAbs A.absId = _
    rw [hEq_id]; exact State.removeAbs_updateAbsVals_self S_l.Ω A_perm.absId vals'
  rw [hrem_eq, hA_eq] at hrel_vals
  rw [hrem_eq, hEq_id] at happly
  obtain ⟨p_l, sp_l, hp_perm, _, hrel_vals_l⟩ := ReleaseAbsValsHLLC.of_perm hperm hrel_vals
  obtain ⟨ρ'_l, ha_l⟩ := ApplyReleaseAbsValsEnv.exists_of_wf hS_l.wf hA_perm hrel_vals_l
  have hend_l : IsEndAbstractionAt A.absId S_l (S_l.stepTo Ω'_r ρ'_l) :=
    .step hA_perm hrel_vals_l ha_l huniq_perm hEq_id.symm
  have hAp_noLoans : A_perm.loansMutTyped = [] := List.flatMap_eq_nil_iff.mpr (fun w hw =>
    Val.activeLoansMutTyped_eq_nil_of_containsLoanMut_false (hrel_vals_l.containsLoanMut_false hw))
  have hA'_noLoans : ({ A_perm with vals := vals' } : RegionAbs).loansMutTyped = [] := List.flatMap_eq_nil_iff.mpr (fun w hw =>
    Val.activeLoansMutTyped_eq_nil_of_containsLoanMut_false (hrel_vals.containsLoanMut_false hw))
  obtain ⟨f_perm, hlk_perm, hf_perm⟩ := hS_l.abs_wt A_perm (State.mem_abs_of_findAbs? hA_perm).1
  obtain ⟨f', bvs, hlk_f', hbvs, hp_perm_ev, hfp_ev⟩ :=
    applyAbsPermHLLC_eval_unit hAp_noLoans hA'_noLoans hS_l.wf.no_tmp hlk_perm hf_perm
  obtain ⟨hback_l, hsym_l_not, hsym_l_mem⟩ := ha_l.eval_lookup_sym_back hlk_perm hp_perm_ev
  obtain ⟨hback_r, hsym_r_not, hsym_r_mem⟩ := happly.eval_lookup_sym_back hlk_f' hfp_ev
  refine ⟨S_l.stepTo Ω'_r ρ'_l, hend_l, StateRelMEnv.of_wf_sym_abs rfl
    (hend_l.toReorg.preserves_wf hS_l.wf) (hend_r.preserves_wf hS_r_wf)
    (fun σ hnot => ?_) (fun B _ f₀ f₁ hf₀ hf₁ => ?_)⟩
  · rcases hrel_vals_l.containsSym_inv (Classical.not_not.mp hnot) with hc_rem | ⟨u, τ, hm_l⟩
    · have hnp_l : ∀ u τ, (u, σ, τ) ∉ p_l := fun u τ h => (hrel_vals_l.freshSym_of_mem_pairs h) hc_rem
      have hnp_r : ∀ u τ, (u, σ, τ) ∉ pairs := fun u τ h => (hrel_vals.freshSym_of_mem_pairs h) hc_rem
      change ρ'_l.lookup? (symVar σ) = ρ'_r.lookup? (symVar σ)
      rw [hsym_l_not σ hnp_l, hsym_r_not σ hnp_r]
      dsimp [S_r, EnvState.permAbsVals, EnvState.stepTo, applyAbsPermHLLC]
      simp [HLLCEnv.lookup?_set, symVar_ne_backVar]
    · have hlen : bvs.length = A_perm.borrowsMutTyped.length := by simpa [RegionAbs.borrowMutTys] using hbvs.length_eq
      obtain ⟨ℓ_l, hget_l, _, hlk_l⟩ := hsym_l_mem hrel_vals_l
        (hS_l.wf.wf_Ω.nodup_borrowsMutTyped (State.mem_abs_of_findAbs? hA_perm).1) hlen hm_l
      have hnd_r := hA_eq ▸ hS_r_wf.wf_Ω.nodup_borrowsMutTyped (State.mem_abs_of_findAbs? hA).1
      obtain ⟨ℓ_r, hget_r, hmem_r, hlk_r⟩ := hsym_r_mem hrel_vals hnd_r (by simp [RegionAbs.borrowsMutTyped]) (hp_perm.mem_iff.mp hm_l)
      rw [hget_r] at hget_l; injection hget_l with hEq; cases hEq
      let A'_perm : RegionAbs := { absId := A_perm.absId, regions := A_perm.regions, vals := vals' }
      change ρ'_r.lookup? (symVar σ) =
        some (lookupLoanVal (A'_perm.borrowsMutTyped.zip
          (List.map (lookupLoanVal (A_perm.borrowsMutTyped.zip bvs)) A'_perm.borrowsMutTyped))
          (ℓ_l, eraseTySharp τ)) at hlk_r
      rw [lookupLoanVal_zip_map _ hnd_r hmem_r] at hlk_r
      exact hlk_l.trans hlk_r.symm
  · dsimp [S_r, EnvState.permAbsVals, EnvState.stepTo] at hf₀ hf₁
    rw [hback_l B.absId] at hf₀; rw [hback_r B.absId] at hf₁
    dsimp [S_r, EnvState.permAbsVals, EnvState.stepTo] at hf₁
    have h : (S_l.ρ.erase (backVar A_perm.absId)).lookup? (backVar B.absId) =
        ((applyAbsPermHLLC A_perm vals' S_l.ρ).erase (backVar A_perm.absId)).lookup? (backVar B.absId) := by
      dsimp [applyAbsPermHLLC]; by_cases hb : backVar B.absId = backVar A_perm.absId <;> simp [hb]
    rw [h, hf₁] at hf₀; injection hf₀ with hEq; subst hEq; exact .refl _

theorem endAbstraction_comm_absPerm {S_l : EnvState} {Ω'_r : State} {A_perm A : RegionAbs}
    {vals' : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ρ'_r : HLLCEnv}
    (hS_l : S_l.SemWF [])
    (hA_perm : S_l.findAbs? A_perm.absId = some A_perm)
    (hperm : A_perm.vals.Perm vals')
    (huniq_perm : S_l.UniqueAbsAt A_perm.absId)
    (hA : (S_l.permAbsVals A_perm vals').findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsValsHLLC ((S_l.permAbsVals A_perm vals').Ω.removeAbs A.absId) A.vals Ω'_r pairs shrPairs)
    (happly : ApplyReleaseAbsValsEnv ((S_l.permAbsVals A_perm vals').Ω.removeAbs A.absId)
      A.absId (S_l.permAbsVals A_perm vals').ρ pairs shrPairs ρ'_r)
    (huniqA : (S_l.permAbsVals A_perm vals').UniqueAbsAt A.absId) :
    ∃ S'_l, IsEndAbstractionAt A.absId S_l S'_l ∧
      StateRelMEnv 0 S'_l ((S_l.permAbsVals A_perm vals').stepTo Ω'_r ρ'_r) := by
  by_cases hEq_id : A.absId = A_perm.absId
  · exact endAbstraction_comm_absPerm_eq hS_l hA_perm hperm huniq_perm hEq_id hA hrel_vals happly huniqA
  · let S_r := S_l.permAbsVals A_perm vals'
    have hS_r : S_r.WF := (StateRelMEnv.absPerm hA_perm hperm huniq_perm).preserves_wf hS_l.wf
    have hA_l : S_l.findAbs? A.absId = some A := by
      change S_l.Ω.findAbs? A.absId = some A
      change (S_l.Ω.updateAbsVals A_perm.absId vals').findAbs? A.absId = some A at hA
      rwa [State.findAbs?_updateAbsVals_ne S_l.Ω hEq_id] at hA
    have huniqA_l : S_l.UniqueAbsAt A.absId :=
      (State.uniqueAbsAt_updateAbsVals S_l.Ω A_perm.absId _ A.absId).mp huniqA
    let bound := (S_l.Ω.removeAbs A.absId).maxSym
    obtain ⟨Ω'_min, pairs_min, shrPairs_min, ρ'_min, hmin, ha_min, hrel_min⟩ :=
      ReleaseAbsValsHLLC.exists_min_rel hS_r hA huniqA hrel_vals happly bound
    have hS'_min : (S_r.stepTo Ω'_min ρ'_min).WF :=
      ReorgEnv.preserves_wf hS_r (.endAbstraction (Or.inl rfl) hA hmin.to_releaseAbsValsHLLC ha_min huniqA)
    dsimp [S_r, EnvState.permAbsVals, EnvState.stepTo] at hmin
    rw [State.removeAbs_updateAbsVals_ne S_l.Ω (Ne.symm hEq_id)] at hmin
    let Ω'_l : State := { Ω'_min with abs := (S_l.Ω.removeAbs A.absId).abs }
    have hmin_l : ReleaseAbsValsMin bound (S_l.Ω.removeAbs A.absId) A.vals Ω'_l pairs_min shrPairs_min :=
      hmin.with_abs_of_maxSym_le (Nat.le_refl bound)
    have hA_perm' : (S_l.stepTo Ω'_l S_l.ρ).findAbs? A_perm.absId = some A_perm := by
      change (S_l.Ω.removeAbs A.absId).findAbs? A_perm.absId = some A_perm
      rwa [State.findAbs?_removeAbs_ne S_l.Ω (Ne.symm hEq_id)]
    have hupd_eq : Ω'_l.updateAbsVals A_perm.absId vals' = Ω'_min :=
      State.ext (fun _ => rfl) (by simp only [State.updateAbsVals, Ω'_l]; exact hmin.abs_eq.symm)
    obtain ⟨ρ'_l, ha_l⟩ := ApplyReleaseAbsValsEnv.exists_of_wf hS_l.wf hA_l hmin_l.to_releaseAbsValsHLLC
    have hend_l : IsEndAbstractionAt A.absId S_l (S_l.stepTo Ω'_l ρ'_l) :=
      .step hA_l hmin_l.to_releaseAbsValsHLLC ha_l huniqA_l
    have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l.wf hend_l.toReorg
    have hstep : StateRelMEnv 0 (S_l.stepTo Ω'_l ρ'_l) _ :=
      StateRelMEnv.absPerm (S_l := S_l.stepTo Ω'_l ρ'_l) hA_perm' hperm (huniq_perm.removeAbs A.absId)
    obtain ⟨x₀, b₀, hA_ρ⟩ := hS_l.wf.abs_bound A (List.mem_of_find?_eq_some hA_l)
    obtain ⟨hback_eq, hsym_eq⟩ := ha_l.sym_back_eq_of_backVar_eq ha_min
      ⟨x₀, b₀, hA_ρ, by
        dsimp [S_r, EnvState.permAbsVals, EnvState.stepTo, applyAbsPermHLLC]
        simp [mt backVar_inj.mp hEq_id, hA_ρ]⟩
    dsimp [S_r, EnvState.permAbsVals, EnvState.stepTo] at hback_eq hsym_eq
    have hperm_back_eq : ρ'_l.lookup? (backVar A_perm.absId) = S_l.ρ.lookup? (backVar A_perm.absId) :=
      (hback_eq A_perm.absId).1.trans (by simp [mt backVar_inj.mp (Ne.symm hEq_id)])
    have heq_mid : StateRelMEnv 0 ((S_l.stepTo Ω'_l ρ'_l).permAbsVals A_perm vals') (S_r.stepTo Ω'_min ρ'_min) :=
      StateRelMEnv.of_wf_sym_abs (by dsimp [EnvState.permAbsVals, EnvState.stepTo]; exact hupd_eq)
        (hstep.preserves_wf hS'_l) hS'_min
        (fun σ₀ _ => by
          dsimp [S_r, EnvState.permAbsVals, EnvState.stepTo, applyAbsPermHLLC]
          simp only [HLLCEnv.lookup?_set, symVar_ne_backVar, ↓reduceIte]
          rcases hsym_eq σ₀ with ⟨_, h₁₂⟩ | ⟨_, h₁, h₂⟩
          · exact h₁₂
          · rw [h₁, h₂]; dsimp [applyAbsPermHLLC]; simp only [HLLCEnv.lookup?_set, symVar_ne_backVar, ↓reduceIte])
        (fun B _ f₀ f₁ hf₀ hf₁ => by
          dsimp [S_r, EnvState.permAbsVals, EnvState.stepTo] at hf₀ hf₁
          rw [applyAbsPermHLLC_lookup?_eq A_perm vals' (show ρ'_l.NoTmpVars from hS'_l.no_tmp) hS_l.wf.no_tmp hperm_back_eq B.absId] at hf₀
          rw [(hback_eq B.absId).2] at hf₁
          by_cases hb : B.absId = A_perm.absId
          · simp only [hb, ↓reduceIte] at hf₀
            simp only [hb, HLLCEnv.lookup?_erase, mt backVar_inj.mp (Ne.symm hEq_id), ↓reduceIte] at hf₁
            rw [hf₁] at hf₀; injection hf₀ with hEq; subst hEq; exact .refl _
          · simp only [hb, ↓reduceIte, (hback_eq B.absId).1] at hf₀
            have h : (S_l.ρ.erase (backVar A.absId)).lookup? (backVar B.absId) =
                ((applyAbsPermHLLC A_perm vals' S_l.ρ).erase (backVar A.absId)).lookup? (backVar B.absId) := by
              dsimp [applyAbsPermHLLC]; simp [HLLCEnv.lookup?_erase, mt backVar_inj.mp hb]
            rw [h, hf₁] at hf₀; injection hf₀ with hEq; subst hEq; exact .refl _)
    exact ⟨_, hend_l, (hstep.trans₀ heq_mid).trans₀ hrel_min⟩

private theorem State.not_containsBorrowShrRes_set_of_false {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsBorrowShrRes ℓ) (id : Ident) {v : Val}
    (hv : v.containsBorrowShrRes ℓ = Bool.false) :
    ¬ (Ω.set id v).containsBorrowShrRes ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook; rw [hv] at hcon; cases hcon
    · exact hno (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

private theorem State.not_containsLoanShr_set_of_false {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanShr ℓ) (id : Ident) {v : Val}
    (hv : v.containsLoanShr ℓ = Bool.false) :
    ¬ (Ω.set id v).containsLoanShr ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook; rw [hv] at hcon; cases hcon
    · exact hno (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

private theorem State.not_containsLoanMut_set_of_false {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanMut ℓ) (id : Ident) {v : Val}
    (hv : v.containsLoanMut ℓ = Bool.false) :
    ¬ (Ω.set id v).containsLoanMut ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook; rw [hv] at hcon; cases hcon
    · exact hno (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

private theorem State.not_containsBorrowMut_set_of_false {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsBorrowMut ℓ) (id : Ident) {v : Val}
    (hv : v.containsBorrowMut ℓ = Bool.false) :
    ¬ (Ω.set id v).containsBorrowMut ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook; rw [hv] at hcon; cases hcon
    · exact hno (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

private theorem State.ValidSubstLoan.set_of_copyVal {Ω : State} {id : Ident} {v : Val} {ℓ : Loan}
    (hnone : Ω id = none)
    (hlm_no : v.containsLoanMut ℓ = Bool.false)
    (hbm_no : v.containsBorrowMut ℓ = Bool.false)
    (hls_no : v.containsLoanShr ℓ = Bool.false)
    (hbr_imp : ¬ Ω.containsBorrowShrRes ℓ → v.containsBorrowShrRes ℓ = Bool.false)
    (hvalid : Ω.ValidSubstLoan ℓ) :
    (Ω.set id v).ValidSubstLoan ℓ := by
  have _hv_cnt : v.countBorrowMut ℓ = 0 := Val.countBorrowMut_eq_zero_of_containsBorrowMut_false hbm_no
  rcases hvalid with ⟨hlm, ⟨hcnt, hpair, habs, hcross⟩, hnls, hnbr⟩ | ⟨hls, hnlm, hnbm⟩
  · refine Or.inl ⟨?_, ⟨?_, ?_, habs, ?_⟩,
      State.not_containsLoanShr_set_of_false hnls id hls_no,
      State.not_containsBorrowShrRes_set_of_false hnbr id (hbr_imp hnbr)⟩
    · rcases hlm with ⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩
      · have hne : id' ≠ id := fun e => by rw [e, hnone] at hlook; cases hlook
        exact Or.inl ⟨id', w, (State.set_ne Ω v hne).trans hlook, hcon⟩
      · exact Or.inr ⟨A, hA, hcon⟩
    · intro id' w hlook
      simp only [State.set_apply] at hlook
      split at hlook
      · cases hlook; omega
      · exact hcnt id' w hlook
    · intro id₁ id₂ v₁ v₂ hne hlook₁ hlook₂ hcon₁
      simp only [State.set_apply] at hlook₁ hlook₂
      split at hlook₁
      · cases hlook₁; rw [hbm_no] at hcon₁; cases hcon₁
      · split at hlook₂
        · cases hlook₂; exact hbm_no
        · exact hpair id₁ id₂ v₁ v₂ hne hlook₁ hlook₂ hcon₁
    · rintro ⟨⟨id', w, hlook, hcon⟩, habs₁⟩
      simp only [State.set_apply] at hlook
      split at hlook
      · cases hlook; rw [hbm_no] at hcon; cases hcon
      · exact hcross ⟨⟨id', w, hlook, hcon⟩, habs₁⟩
  · refine Or.inr ⟨?_,
      State.not_containsLoanMut_set_of_false hnlm id hlm_no,
      State.not_containsBorrowMut_set_of_false hnbm id hbm_no⟩
    rcases hls with ⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩
    · have hne : id' ≠ id := fun e => by rw [e, hnone] at hlook; cases hlook
      exact Or.inl ⟨id', w, (State.set_ne Ω v hne).trans hlook, hcon⟩
    · exact Or.inr ⟨A, hA, hcon⟩

theorem ReleaseAbsValsMin.validSubstLoan {bound : Nat} {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ℓ : Loan}
    (hmin : ReleaseAbsValsMin bound Ω vs Ω' pairs shrPairs)
    (hno_lm : ∀ w ∈ vs, w.containsLoanMut ℓ = Bool.false)
    (hno_bm : ∀ w ∈ vs, w.containsBorrowMut ℓ = Bool.false)
    (hno_ls : ∀ w ∈ vs, w.containsLoanShr ℓ = Bool.false)
    (hno_bs : ∀ w ∈ vs, w.containsBorrowShrRes ℓ = Bool.false)
    (hvalid : Ω.ValidSubstLoan ℓ) :
    Ω'.ValidSubstLoan ℓ := by
  induction hmin with
  | nil _ => exact hvalid
  | plain _ _ ih =>
    exact ih (fun w hw => hno_lm w (.tail _ hw)) (fun w hw => hno_bm w (.tail _ hw))
      (fun w hw => hno_ls w (.tail _ hw)) (fun w hw => hno_bs w (.tail _ hw)) hvalid
  | @sharedBorrow _ _ ℓ₀ τ₀ _ u _ _ _ hnone _ ih =>
    apply ih (fun w hw => hno_lm w (.tail _ hw)) (fun w hw => hno_bm w (.tail _ hw))
      (fun w hw => hno_ls w (.tail _ hw)) (fun w hw => hno_bs w (.tail _ hw))
    have hbs₀ : (Val.borrowShr ℓ₀ τ₀).containsBorrowShrRes ℓ = Bool.false := hno_bs (.borrowShr ℓ₀ τ₀) (.head _)
    exact State.ValidSubstLoan.set_of_copyVal hnone rfl rfl rfl (fun _ => hbs₀) hvalid
  | @mutBorrow _ _ ℓ₀ v' _ u σ τ _ _ _ _ hnone_anon _ _ _ _ _ ih =>
    apply ih (fun w hw => hno_lm w (.tail _ hw)) (fun w hw => hno_bm w (.tail _ hw))
      (fun w hw => hno_ls w (.tail _ hw)) (fun w hw => hno_bs w (.tail _ hw))
    have hbm₀ : (Val.borrowMut ℓ₀ v').containsBorrowMut ℓ = Bool.false := hno_bm (.borrowMut ℓ₀ v') (.head _)
    simp only [Val.containsBorrowMut, Bool.or_eq_false_iff] at hbm₀
    have hbm_new : (Val.borrowMut ℓ₀ (.sym σ τ)).containsBorrowMut ℓ = Bool.false := by simp [Val.containsBorrowMut, hbm₀.1]
    exact State.ValidSubstLoan.set_of_copyVal hnone_anon rfl hbm_new rfl (fun _ => rfl) hvalid

theorem endAbstraction_comm_absEndSharedLoan_ne {S_l : EnvState} {Ω_r Ω'_r : State} {h : Hole} {ℓ : Loan} {v : Val}
    {A : RegionAbs} {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ρ'_r : HLLCEnv}
    (hS_l : S_l.WF)
    (hinAbs : h.insideAbs = Bool.true)
    (hlook : S_l.lookup h = some (.loanShr ℓ v))
    (hnoBor : ¬ S_l.Ω.containsBorrowShrRes ℓ)
    (hupd : S_l.Ω.update h v = some Ω_r)
    (hfreshLoan : Ω_r.FreshLoan ℓ)
    (huniq : h.UniqueAbsIn S_l.Ω)
    (hne : h.root.absId? ≠ some A.absId)
    (hA : (S_l.stepTo Ω_r S_l.ρ).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsValsHLLC (Ω_r.removeAbs A.absId) A.vals Ω'_r pairs shrPairs)
    (happly : ApplyReleaseAbsValsEnv (Ω_r.removeAbs A.absId) A.absId S_l.ρ pairs shrPairs ρ'_r)
    (huniqA : (S_l.stepTo Ω_r S_l.ρ).UniqueAbsAt A.absId) :
    ∃ S'_l, IsEndAbstractionAt A.absId S_l S'_l ∧
      StateRelMEnv 0 S'_l ((S_l.stepTo Ω_r S_l.ρ).stepTo Ω'_r ρ'_r) := by
  let S_r := S_l.stepTo Ω_r S_l.ρ
  have hS_r : S_r.WF := (StateRelMEnv.absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq).preserves_wf hS_l
  have hA_l : S_l.findAbs? A.absId = some A := by
    change S_l.Ω.findAbs? A.absId = some A
    change Ω_r.findAbs? A.absId = some A at hA
    rwa [State.findAbs?_of_update_ne_root_absId hne hupd] at hA
  have huniqA_l : S_l.UniqueAbsAt A.absId := State.uniqueAbsAt_of_update_inv hupd huniqA
  let bound := max (S_l.Ω.removeAbs A.absId).maxSym h.root.unnamedId
  obtain ⟨Ω'_min, p_min, sp_min, ρ'_min, hmin, ha_min, hrel_min⟩ :=
    ReleaseAbsValsHLLC.exists_min_rel hS_r hA huniqA hrel_vals happly bound
  have hS'_min : (S_r.stepTo Ω'_min ρ'_min).WF :=
    ReorgEnv.preserves_wf hS_r (.endAbstraction (Or.inl rfl) hA hmin.to_releaseAbsValsHLLC ha_min huniqA)
  have hupd_rem : (S_l.Ω.removeAbs A.absId).update h v = some (Ω_r.removeAbs A.absId) :=
    State.update_removeAbs_ne_root hne hupd
  have hlook_rem : (S_l.Ω.removeAbs A.absId).lookup h = some (.loanShr ℓ v) := by
    rw [State.lookup_removeAbs_ne_root S_l.Ω hne]; exact hlook
  obtain ⟨Ω'_l, hmin_l, hupd_l'⟩ :=
    hmin.pullback_update hupd_rem (Nat.le_max_right _ _)
      (fun σ' hgt _ => State.freshSym_of_maxSym_lt (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hgt))
  have ⟨hA_mem, _⟩ := State.mem_abs_of_findAbs? hA_l
  have hvs_bs : ∀ w ∈ A.vals, w.containsBorrowShrRes ℓ = Bool.false := fun w hw => by
    cases hc : w.containsBorrowShrRes ℓ with
    | false => rfl
    | true => exact False.elim (hnoBor (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨w, hw, hc⟩⟩))
  have hnoBor_rem : ¬ (S_l.Ω.removeAbs A.absId).containsBorrowShrRes ℓ := fun hc => by
    rcases hc with ⟨id, w, hlook_w, hcon⟩ | ⟨B, hB, hcon⟩
    · exact hnoBor (Or.inl ⟨id, w, hlook_w, hcon⟩)
    · exact hnoBor (Or.inr ⟨B, (List.mem_filter.mp hB).1, hcon⟩)
  have hnoBor_l' : ¬ Ω'_l.containsBorrowShrRes ℓ :=
    ReleaseAbsValsMin.not_containsBorrowShrRes hmin_l hvs_bs hnoBor_rem
  have ⟨hA_r_mem, _⟩ := State.mem_abs_of_findAbs? hA
  have hvs_fl : ∀ w ∈ A.vals, w.containsLoan ℓ = Bool.false :=
    fun w hw => State.FreshLoan.containsLoan_false_of_mem_abs hfreshLoan hA_r_mem hw
  have hfreshLoan_min : Ω'_min.FreshLoan ℓ :=
    ReleaseAbsValsMin.freshLoan hmin hvs_fl (State.FreshLoan.of_removeAbs hfreshLoan A.absId)
  have huniq_l' : h.UniqueAbsIn Ω'_l := (hmin_l.uniqueAbsIn_iff h).mpr (huniq.removeAbs A.absId)
  obtain ⟨ρ'_l, ha_l⟩ := ApplyReleaseAbsValsEnv.exists_of_wf hS_l hA_l hmin_l.to_releaseAbsValsHLLC
  have hend_l : IsEndAbstractionAt A.absId S_l (S_l.stepTo Ω'_l ρ'_l) :=
    .step hA_l hmin_l.to_releaseAbsValsHLLC ha_l huniqA_l
  have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hend_l.toReorg
  have hlook_l' : (S_l.stepTo Ω'_l ρ'_l).lookup h = some (.loanShr ℓ v) := by
    change Ω'_l.lookup h = _; rw [hmin_l.lookup_eq (Nat.le_max_right _ _), hlook_rem]
  have hstep : StateRelMEnv 0 (S_l.stepTo Ω'_l ρ'_l) ((S_l.stepTo Ω'_l ρ'_l).stepTo Ω'_min ρ'_l) :=
    .absEndSharedLoan hinAbs hlook_l' hnoBor_l' hupd_l' hfreshLoan_min huniq_l'
  obtain ⟨x₀, b₀, hA_ρ⟩ := hS_l.abs_bound A hA_mem
  obtain ⟨hback_eq, hsym_eq⟩ := ha_l.sym_back_eq_of_backVar_eq ha_min ⟨x₀, b₀, hA_ρ, hA_ρ⟩
  have heq_mid : StateRelMEnv 0 ((S_l.stepTo Ω'_l ρ'_l).stepTo Ω'_min ρ'_l) (S_r.stepTo Ω'_min ρ'_min) :=
    StateRelMEnv.of_wf_sym_abs rfl (hstep.preserves_wf hS'_l) hS'_min
      (fun σ₀ _ => by rcases hsym_eq σ₀ with ⟨_, h₁₂⟩ | ⟨_, h₁, h₂⟩; exact h₁₂; exact h₁.trans h₂.symm)
      (fun B _ f₀ f₁ hf₀ hf₁ => by
        dsimp [S_r, EnvState.stepTo] at hf₀ hf₁
        rw [(hback_eq B.absId).1.trans (hback_eq B.absId).2.symm, hf₁] at hf₀
        injection hf₀ with hEq; subst hEq; exact .refl _)
  exact ⟨_, hend_l, (hstep.trans₀ heq_mid).trans₀ hrel_min⟩

theorem State.uniqueAbsAt_substLoan {Ω : State} (ℓ_new ℓ_old : Loan) (a : AbsId) :
    (Ω.substLoan ℓ_new ℓ_old).UniqueAbsAt a ↔ Ω.UniqueAbsAt a := by
  simp only [State.UniqueAbsAt, State.substLoan, List.countP_map]
  rfl

theorem ReleaseAbsValsHLLC.preserves_atMostOneBorrowMut {Ω Ω' : State} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hA : Ω.findAbs? A.absId = some A)
    (hrel : ReleaseAbsValsHLLC (Ω.removeAbs A.absId) A.vals Ω' pairs shrPairs)
    {ℓ : Loan} (hamo_bm : Ω.AtMostOneBorrowMut ℓ) :
    Ω'.AtMostOneBorrowMut ℓ := by
  rw [atMostOneBorrowMut_iff] at hamo_bm ⊢
  rcases hamo_bm with ⟨hcnt, hpair, habs, hcross⟩
  have hfind := absSumCnt_removeAbs_add_of_find (Val.countBorrowMut ℓ) (As := Ω.abs) hA
  by_cases hpos : 1 ≤ listSumCnt (Val.countBorrowMut ℓ) A.vals
  · have habs_rem_z : absSumCnt (Val.countBorrowMut ℓ) (Ω.removeAbs A.absId).abs = 0 := by
      change absSumCnt (Val.countBorrowMut ℓ) (Ω.abs.filter (fun B => B.absId != A.absId)) = 0; omega
    have henv_z : ∀ id v, (Ω.removeAbs A.absId) id = some v → (Val.countBorrowMut ℓ) v = 0 := fun id v hg => by
      cases hc : (Val.countBorrowMut ℓ) v with
      | zero => rfl
      | succ n => exact False.elim (hcross ⟨⟨id, v, hg, by omega⟩, by omega⟩)
    exact hrel.preserves_atMostOneBorrowMut_of_zero ⟨henv_z, habs_rem_z⟩ (by omega)
  · have hle := absSumCnt_removeAbs_le (Val.countBorrowMut ℓ) Ω.abs A.absId
    exact hrel.preserves_atMostOneBorrowMut_of_zero_sum
      ⟨hcnt, hpair, Nat.le_trans hle habs, fun ⟨he, ha⟩ => hcross ⟨he, Nat.le_trans ha hle⟩⟩ (by omega)

private theorem State.containsLoanMut_set {Ω : State} {id : Ident} {v : Val} {ℓ : Loan}
    (hlm : Ω.containsLoanMut ℓ) (hnone : Ω id = none) :
    (Ω.set id v).containsLoanMut ℓ := by
  rcases hlm with ⟨id', w, hlook, hc⟩ | ⟨A, hA, hc⟩
  · have hne : id' ≠ id := fun e => by rw [e, hnone] at hlook; cases hlook
    exact Or.inl ⟨id', w, by rw [State.set_ne _ _ hne, hlook], hc⟩
  · exact Or.inr ⟨A, hA, hc⟩

private theorem ReleaseAbsValsMin.preserves_containsLoanMut {bound : Nat} {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ℓ : Loan}
    (hmin : ReleaseAbsValsMin bound Ω vs Ω' pairs shrPairs) (hlm : Ω.containsLoanMut ℓ) : Ω'.containsLoanMut ℓ := by
  induction hmin with
  | nil _ => exact hlm
  | plain _ _ ih => exact ih hlm
  | sharedBorrow _ hnone _ ih => exact ih (State.containsLoanMut_set hlm hnone)
  | mutBorrow _ _ hnone _ _ _ _ _ ih => exact ih (State.containsLoanMut_set hlm hnone)

private theorem ReleaseAbsValsMin.preserves_containsLoanShr {bound : Nat} {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ℓ : Loan}
    (hmin : ReleaseAbsValsMin bound Ω vs Ω' pairs shrPairs) (hls : Ω.containsLoanShr ℓ) : Ω'.containsLoanShr ℓ := by
  induction hmin with
  | nil _ => exact hls
  | plain _ _ ih => exact ih hls
  | sharedBorrow _ hnone _ ih => exact ih (State.containsLoanShr_set hls hnone)
  | mutBorrow _ _ hnone _ _ _ _ _ ih => exact ih (State.containsLoanShr_set hls hnone)

private theorem ReleaseAbsValsMin.preserves_not_containsLoanMut {bound : Nat} {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ℓ : Loan}
    (hmin : ReleaseAbsValsMin bound Ω vs Ω' pairs shrPairs) (hnlm : ¬ Ω.containsLoanMut ℓ) : ¬ Ω'.containsLoanMut ℓ := by
  induction hmin with
  | nil _ => exact hnlm
  | plain _ _ ih => exact ih hnlm
  | sharedBorrow _ _ _ ih => exact ih (State.not_containsLoanMut_set_of_false hnlm _ rfl)
  | mutBorrow _ _ _ _ _ _ _ _ ih => exact ih (State.not_containsLoanMut_set_of_false hnlm _ rfl)

private theorem ReleaseAbsValsMin.preserves_not_containsLoanShr {bound : Nat} {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ℓ : Loan}
    (hmin : ReleaseAbsValsMin bound Ω vs Ω' pairs shrPairs) (hnls : ¬ Ω.containsLoanShr ℓ) : ¬ Ω'.containsLoanShr ℓ := by
  induction hmin with
  | nil _ => exact hnls
  | plain _ _ ih => exact ih hnls
  | sharedBorrow _ _ _ ih => exact ih (State.not_containsLoanShr_set_of_false hnls _ rfl)
  | mutBorrow _ _ _ _ _ _ _ _ ih => exact ih (State.not_containsLoanShr_set_of_false hnls _ rfl)

private theorem ReleaseAbsValsMin.preserves_not_containsBorrowShrRes {bound : Nat} {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ℓ : Loan}
    (hmin : ReleaseAbsValsMin bound Ω vs Ω' pairs shrPairs)
    (hno_bs : ∀ w ∈ vs, w.containsBorrowShrRes ℓ = Bool.false) (hnbr : ¬ Ω.containsBorrowShrRes ℓ) :
    ¬ Ω'.containsBorrowShrRes ℓ := by
  induction hmin with
  | nil _ => exact hnbr
  | plain _ _ ih => exact ih (fun w hw => hno_bs w (.tail _ hw)) hnbr
  | @sharedBorrow _ _ ℓ₀ τ₀ _ u _ _ _ _ _ ih =>
    exact ih (fun w hw => hno_bs w (.tail _ hw))
      (State.not_containsBorrowShrRes_set_of_false hnbr (.unnamed u) (hno_bs (.borrowShr ℓ₀ τ₀) (.head _)))
  | @mutBorrow _ _ _ _ _ u _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    exact ih (fun w hw => hno_bs w (.tail _ hw)) (State.not_containsBorrowShrRes_set_of_false hnbr (.unnamed u) rfl)

private theorem ReleaseAbsValsMin.preserves_not_containsBorrowMut {bound : Nat} {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ℓ : Loan}
    (hmin : ReleaseAbsValsMin bound Ω vs Ω' pairs shrPairs)
    (hno_bm : ∀ w ∈ vs, w.containsBorrowMut ℓ = Bool.false) (hnbm : ¬ Ω.containsBorrowMut ℓ) :
    ¬ Ω'.containsBorrowMut ℓ := by
  induction hmin with
  | nil _ => exact hnbm
  | plain _ _ ih => exact ih (fun w hw => hno_bm w (.tail _ hw)) hnbm
  | @sharedBorrow _ _ _ _ _ u _ _ _ _ _ ih =>
    exact ih (fun w hw => hno_bm w (.tail _ hw)) (State.not_containsBorrowMut_set_of_false hnbm (.unnamed u) rfl)
  | @mutBorrow _ _ ℓ₀ v' _ u σ τ _ _ _ _ _ _ _ _ _ _ ih =>
    apply ih (fun w hw => hno_bm w (.tail _ hw))
    have hbm₀ := hno_bm (.borrowMut ℓ₀ v') (.head _)
    simp only [Val.containsBorrowMut, Bool.or_eq_false_iff] at hbm₀
    exact State.not_containsBorrowMut_set_of_false hnbm (.unnamed u) (by simp [Val.containsBorrowMut, hbm₀.1])

theorem ReleaseAbsValsMin.preserves_validSubstLoan_of_findAbs
    {bound : Nat} {Ω Ω' : State} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ℓ : Loan}
    (hA : Ω.findAbs? A.absId = some A)
    (huniqA : Ω.UniqueAbsAt A.absId)
    (hmin : ReleaseAbsValsMin bound (Ω.removeAbs A.absId) A.vals Ω' pairs shrPairs)
    (hvalid : Ω.ValidSubstLoan ℓ) :
    Ω'.ValidSubstLoan ℓ := by
  have hrel := hmin.to_releaseAbsValsHLLC
  have ⟨hA_mem, _⟩ := State.mem_abs_of_findAbs? hA
  have hno_ls : ∀ w ∈ A.vals, w.containsLoanShr ℓ = Bool.false := fun w hw => hrel.containsLoanShr_false hw ℓ
  have hno_lm : ∀ w ∈ A.vals, w.containsLoanMut ℓ = Bool.false := fun w hw => hrel.containsLoanMut_false hw ℓ
  rcases hvalid with ⟨hlm, hamo, hnls, hnbr⟩ | ⟨hls, hnlm, hnbm⟩
  · have hno_bs : ∀ w ∈ A.vals, w.containsBorrowShrRes ℓ = Bool.false := fun w hw => by
      cases hc : w.containsBorrowShrRes ℓ with
      | false => rfl
      | true => exact False.elim (hnbr (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨w, hw, hc⟩⟩))
    have hlm_rem : (Ω.removeAbs A.absId).containsLoanMut ℓ := by
      rcases hlm with ⟨id, v, hlook, hc⟩ | ⟨B, hB, hc⟩
      · exact Or.inl ⟨id, v, hlook, hc⟩
      · by_cases heq : B.absId = A.absId
        · cases eq_of_findAbs?_local huniqA hA B hB heq
          obtain ⟨w, hw, hc'⟩ := List.any_eq_true.mp hc; rw [hno_lm w hw] at hc'; contradiction
        · exact Or.inr ⟨B, List.mem_filter.mpr ⟨hB, by simpa using heq⟩, hc⟩
    have hnls_rem : ¬ (Ω.removeAbs A.absId).containsLoanShr ℓ := fun hc => by
      rcases hc with ⟨id, v, hlook, hc⟩ | ⟨B, hB, hc⟩
      · exact hnls (Or.inl ⟨id, v, hlook, hc⟩)
      · exact hnls (Or.inr ⟨B, (List.mem_filter.mp hB).1, hc⟩)
    have hnbr_rem : ¬ (Ω.removeAbs A.absId).containsBorrowShrRes ℓ := fun hc => by
      rcases hc with ⟨id, v, hlook, hc⟩ | ⟨B, hB, hc⟩
      · exact hnbr (Or.inl ⟨id, v, hlook, hc⟩)
      · exact hnbr (Or.inr ⟨B, (List.mem_filter.mp hB).1, hc⟩)
    exact Or.inl ⟨ReleaseAbsValsMin.preserves_containsLoanMut hmin hlm_rem,
      ReleaseAbsValsHLLC.preserves_atMostOneBorrowMut hA hrel hamo,
      ReleaseAbsValsMin.preserves_not_containsLoanShr hmin hnls_rem,
      ReleaseAbsValsMin.preserves_not_containsBorrowShrRes hmin hno_bs hnbr_rem⟩
  · have hno_bm : ∀ w ∈ A.vals, w.containsBorrowMut ℓ = Bool.false := fun w hw => by
      cases hc : w.containsBorrowMut ℓ with
      | false => rfl
      | true => exact False.elim (hnbm (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨w, hw, hc⟩⟩))
    have hls_rem : (Ω.removeAbs A.absId).containsLoanShr ℓ := by
      rcases hls with ⟨id, v, hlook, hc⟩ | ⟨B, hB, hc⟩
      · exact Or.inl ⟨id, v, hlook, hc⟩
      · by_cases heq : B.absId = A.absId
        · cases eq_of_findAbs?_local huniqA hA B hB heq
          obtain ⟨w, hw, hc'⟩ := List.any_eq_true.mp hc; rw [hno_ls w hw] at hc'; contradiction
        · exact Or.inr ⟨B, List.mem_filter.mpr ⟨hB, by simpa using heq⟩, hc⟩
    have hnlm_rem : ¬ (Ω.removeAbs A.absId).containsLoanMut ℓ := fun hc => by
      rcases hc with ⟨id, v, hlook, hc⟩ | ⟨B, hB, hc⟩
      · exact hnlm (Or.inl ⟨id, v, hlook, hc⟩)
      · exact hnlm (Or.inr ⟨B, (List.mem_filter.mp hB).1, hc⟩)
    have hnbm_rem : ¬ (Ω.removeAbs A.absId).containsBorrowMut ℓ := fun hc => by
      rcases hc with ⟨id, v, hlook, hc⟩ | ⟨B, hB, hc⟩
      · exact hnbm (Or.inl ⟨id, v, hlook, hc⟩)
      · exact hnbm (Or.inr ⟨B, (List.mem_filter.mp hB).1, hc⟩)
    exact Or.inr ⟨ReleaseAbsValsMin.preserves_containsLoanShr hmin hls_rem,
      ReleaseAbsValsMin.preserves_not_containsLoanMut hmin hnlm_rem,
      ReleaseAbsValsMin.preserves_not_containsBorrowMut hmin hno_bm hnbm_rem⟩

/-- `ReorgEnv.endAbstraction` commutes across `StateRelMEnv.substLoan`. -/
theorem endAbstraction_comm_substLoan {S_l : EnvState} {Ω'_r : State} {ℓ_new ℓ_old : Loan} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ρ'_r : HLLCEnv}
    (hS_l : S_l.WF)
    (hfresh : S_l.FreshLoan ℓ_new)
    (hvalid : S_l.Ω.ValidSubstLoan ℓ_old)
    (hA : (S_l.substLoan ℓ_new ℓ_old).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsValsHLLC ((S_l.Ω.substLoan ℓ_new ℓ_old).removeAbs A.absId) A.vals Ω'_r pairs shrPairs)
    (happly : ApplyReleaseAbsValsEnv ((S_l.Ω.substLoan ℓ_new ℓ_old).removeAbs A.absId) A.absId S_l.ρ pairs shrPairs ρ'_r)
    (huniqA : (S_l.substLoan ℓ_new ℓ_old).UniqueAbsAt A.absId) :
    ∃ S'_l, IsEndAbstractionAt A.absId S_l S'_l ∧
      StateRelMEnv 0 S'_l ((S_l.substLoan ℓ_new ℓ_old).stepTo Ω'_r ρ'_r) := by
  let S_r := S_l.substLoan ℓ_new ℓ_old
  have hS_r : S_r.WF := (StateRelMEnv.substLoan hfresh hvalid).preserves_wf hS_l
  have hfind := State.findAbs?_substLoan S_l.Ω ℓ_new ℓ_old A.absId
  change (S_l.Ω.substLoan ℓ_new ℓ_old).findAbs? A.absId = some A at hA
  rw [hA] at hfind
  cases hA_l : S_l.Ω.findAbs? A.absId with
  | none => simp [hA_l] at hfind
  | some A_l =>
    simp only [hA_l, Option.map_some, Option.some.injEq] at hfind
    subst hfind
    have hId_l : (A_l.substLoan ℓ_new ℓ_old).absId = A_l.absId := rfl
    have huniqA_l : S_l.UniqueAbsAt A_l.absId :=
      (State.uniqueAbsAt_substLoan ℓ_new ℓ_old A_l.absId).mp (hId_l ▸ huniqA)
    let bound := (S_l.Ω.removeAbs A_l.absId).maxSym
    obtain ⟨Ω'_min, p_min, sp_min, ρ'_min, hmin, ha_min, hrel_min⟩ :=
      ReleaseAbsValsHLLC.exists_min_rel hS_r hA huniqA hrel_vals happly bound
    have hS'_min : (S_r.stepTo Ω'_min ρ'_min).WF :=
      ReorgEnv.preserves_wf hS_r (.endAbstraction (Or.inl rfl) hA hmin.to_releaseAbsValsHLLC ha_min huniqA)
    have hrem : (S_l.Ω.substLoan ℓ_new ℓ_old).removeAbs (A_l.substLoan ℓ_new ℓ_old).absId =
        (S_l.Ω.removeAbs A_l.absId).substLoan ℓ_new ℓ_old := by rw [hId_l, State.removeAbs_substLoan]
    have hvals : (A_l.substLoan ℓ_new ℓ_old).vals = A_l.vals.map (Val.substLoan ℓ_new ℓ_old) := rfl
    dsimp [S_r, EnvState.substLoan, EnvState.stepTo] at hmin ha_min
    rw [hrem, hvals] at hmin
    obtain ⟨Ω₁'_l, sp_l, hmin_l, rfl⟩ := ReleaseAbsValsMin.of_substLoan hmin
    have hA_l' : S_l.findAbs? A_l.absId = some A_l := (State.mem_abs_of_findAbs? hA_l).2.symm ▸ hA_l
    obtain ⟨ρ'_l, ha_l⟩ := ApplyReleaseAbsValsEnv.exists_of_wf hS_l hA_l' hmin_l.to_releaseAbsValsHLLC
    have hend_l : IsEndAbstractionAt (A_l.substLoan ℓ_new ℓ_old).absId S_l (S_l.stepTo Ω₁'_l ρ'_l) :=
      .step hA_l' hmin_l.to_releaseAbsValsHLLC ha_l huniqA_l hId_l.symm
    have hS'_l : (S_l.stepTo Ω₁'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hend_l.toReorg
    have ⟨hA_mem, _⟩ := State.mem_abs_of_findAbs? hA_l'
    have hfresh_l' : Ω₁'_l.FreshLoan ℓ_new := ReleaseAbsValsMin.freshLoan hmin_l
      (fun w hw => State.FreshLoan.containsLoan_false_of_mem_abs hfresh hA_mem hw)
      (State.FreshLoan.of_removeAbs hfresh A_l.absId)
    have hvalid_l' : Ω₁'_l.ValidSubstLoan ℓ_old :=
      ReleaseAbsValsMin.preserves_validSubstLoan_of_findAbs hA_l' huniqA_l hmin_l hvalid
    have hstep : StateRelMEnv 0 (S_l.stepTo Ω₁'_l ρ'_l) _ :=
      StateRelMEnv.substLoan (S_l := S_l.stepTo Ω₁'_l ρ'_l) (ℓ_new := ℓ_new) (ℓ_old := ℓ_old) hfresh_l' hvalid_l'
    have hsb : (∀ σ₀, ρ'_l.lookup? (symVar σ₀) = ρ'_min.lookup? (symVar σ₀)) ∧
        (∀ b, ρ'_l.lookup? (backVar b) = ρ'_min.lookup? (backVar b)) := by
      cases ha_l with | mk hev₁ hshr₁ =>
      cases ha_min with | mk hev₂ hshr₂ =>
      cases hev₁.det hev₂
      exact ⟨fun σ₀ => (hshr₁.lookup?_symVar σ₀).trans (hshr₂.lookup?_symVar σ₀).symm,
             fun b => (hshr₁.lookup?_backVar b).trans (hshr₂.lookup?_backVar b).symm⟩
    have heq_mid : StateRelMEnv 0 ((S_l.stepTo Ω₁'_l ρ'_l).substLoan ℓ_new ℓ_old) (S_r.stepTo (Ω₁'_l.substLoan ℓ_new ℓ_old) ρ'_min) :=
      StateRelMEnv.of_wf_sym_abs rfl (hstep.preserves_wf hS'_l) hS'_min
        (fun σ₀ _ => hsb.1 σ₀)
        (fun B _ f₀ f₁ hf₀ hf₁ => by
          dsimp [S_r, EnvState.substLoan, EnvState.stepTo] at hf₀ hf₁
          rw [hsb.2 B.absId, hf₁] at hf₀; injection hf₀ with hEq; subst hEq; exact .refl _)
    exact ⟨_, hend_l, (hstep.trans₀ heq_mid).trans₀ hrel_min⟩

theorem endAbstraction_comm_reborrowMutBorrow_in_abs {S_l : EnvState} {Ω₁ Ω'_r : State} {h : Hole}
    {ℓ₀ ℓ₁ : Loan} {v : Val} {τ : Ty} {u : Unnamed} {hv? : Option HLLC.Val} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ρ'_r : HLLCEnv}
    (hS_l : S_l.WF)
    (hlook : S_l.lookup h = some (.borrowMut ℓ₀ v))
    (hfreshLoan : S_l.FreshLoan ℓ₁)
    (hupd : S_l.Ω.update h (.borrowMut ℓ₁ v) = some Ω₁)
    (hfreshAnon : Ω₁ (.unnamed u) = Option.none)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h v hv?)
    (hsize : v.sizeof = τ.sizeof)
    (hty : EqUpToRegions (stateValTy S_l.Ω v) τ)
    (hne : h.root.absId? = some A.absId)
    (hA : (S_l.stepTo (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) (S_l.ρ.setOpt (anonVar u) hv?)).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsValsHLLC ((Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).removeAbs A.absId) A.vals Ω'_r pairs shrPairs)
    (happly : ApplyReleaseAbsValsEnv ((Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).removeAbs A.absId) A.absId (S_l.ρ.setOpt (anonVar u) hv?) pairs shrPairs ρ'_r)
    (huniqA : (S_l.stepTo (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) (S_l.ρ.setOpt (anonVar u) hv?)).UniqueAbsAt A.absId) :
    ∃ S'_l, IsEndAbstractionAt A.absId S_l S'_l ∧
      StateRelMEnv 0 S'_l ((S_l.stepTo (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) (S_l.ρ.setOpt (anonVar u) hv?)).stepTo Ω'_r ρ'_r) := by
  have huniqA_l : S_l.UniqueAbsAt A.absId := State.uniqueAbsAt_of_update_inv hupd huniqA
  have huniq : h.UniqueAbsIn S_l.Ω := by
    simp only [Hole.UniqueAbsIn, Hole.absId?_eq_root_absId?, hne]; exact huniqA_l
  exact endAbstraction_comm_reborrowMutBorrow hS_l hlook hfreshLoan hupd hfreshAnon heval
    hsize huniq hty hA hrel_vals happly huniqA

theorem endAbstraction_comm_reborrowMutBorrow_ne {S_l : EnvState} {Ω₁ Ω'_r : State} {h : Hole}
    {ℓ₀ ℓ₁ : Loan} {v : Val} {τ : Ty} {u : Unnamed} {hv? : Option HLLC.Val} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ρ'_r : HLLCEnv}
    (hS_l : S_l.WF)
    (hlook : S_l.lookup h = some (.borrowMut ℓ₀ v))
    (hfreshLoan : S_l.FreshLoan ℓ₁)
    (hupd : S_l.Ω.update h (.borrowMut ℓ₁ v) = some Ω₁)
    (hfreshAnon : Ω₁ (.unnamed u) = Option.none)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h v hv?)
    (hsize : v.sizeof = τ.sizeof)
    (huniq : h.UniqueAbsIn S_l.Ω)
    (hty : EqUpToRegions (stateValTy S_l.Ω v) τ)
    (_hne : h.root.absId? ≠ some A.absId)
    (hA : (S_l.stepTo (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) (S_l.ρ.setOpt (anonVar u) hv?)).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsValsHLLC ((Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).removeAbs A.absId) A.vals Ω'_r pairs shrPairs)
    (happly : ApplyReleaseAbsValsEnv ((Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).removeAbs A.absId) A.absId (S_l.ρ.setOpt (anonVar u) hv?) pairs shrPairs ρ'_r)
    (huniqA : (S_l.stepTo (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) (S_l.ρ.setOpt (anonVar u) hv?)).UniqueAbsAt A.absId) :
    ∃ S'_l, IsEndAbstractionAt A.absId S_l S'_l ∧
      StateRelMEnv 0 S'_l ((S_l.stepTo (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) (S_l.ρ.setOpt (anonVar u) hv?)).stepTo Ω'_r ρ'_r) :=
  endAbstraction_comm_reborrowMutBorrow hS_l hlook hfreshLoan hupd hfreshAnon heval
    hsize huniq hty hA hrel_vals happly huniqA

/-- Converts `MergeAbs` to `MergeAbsSameTy`. -/
theorem MergeAbs.to_sameTy {A₀ A₁ A_m : RegionAbs}
    (h : MergeAbs A₀ A₁ A_m) : MergeAbsSameTy A₀ A₁ A_m := by
  induction h with
  | union A₀ A₁ absId => exact .union A₀ A₁ absId
  | sharedCancel hloan hvals₁ _ ih => exact .sharedCancel hloan hvals₁ ih
  | mutCancel hvals₀ hvals₁ _ ih => exact .mutCancel hvals₀ hvals₁ ih

/-- `ReorgEnv.endAbstraction` commutes across `StateRelEnv.mergeAbs` when `A_step.absId = A_m.absId`. -/
theorem endAbstraction_comm_mergeAbs_eq {S_l : EnvState} {Ω'_r : State}
    {A₀ A₁ A_m A_step : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ρ'_r : HLLCEnv}
    (hS_l : S_l.SemWF [])
    (hA₀ : S_l.findAbs? A₀.absId = some A₀)
    (hA₁ : S_l.findAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId)
    (hmerge : MergeAbs A₀ A₁ A_m)
    (huniq₀ : S_l.UniqueAbsAt A₀.absId)
    (huniq₁ : S_l.UniqueAbsAt A₁.absId)
    (hfreshAbs : ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A_m.absId)
    (hnoDupShr : ∀ ℓ : Loan,
      A₁.containsBorrowShrRes ℓ = Bool.true → A_m.containsBorrowShrRes ℓ = Bool.false →
        ¬ ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ)
    (hnoDupMut : ∀ ℓ : Loan,
      A₀.containsLoanMut ℓ = Bool.true → A_m.containsLoanMut ℓ = Bool.false →
        ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A_m.containsLoan ℓ = Bool.false)
    (hEq_m : A_step.absId = A_m.absId)
    (hA : (((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A_m).findAbs? A_step.absId = some A_step)
    (hrel_vals : ReleaseAbsValsHLLC
      ((((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A_m).removeAbs A_step.absId)
      A_step.vals Ω'_r pairs shrPairs)
    (happly : ApplyReleaseAbsValsEnv
      ((((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A_m).removeAbs A_step.absId)
      A_step.absId (applyMergeAbsHLLC A₀ A₁ A_m S_l.ρ) pairs shrPairs ρ'_r)
    (_huniqA : (((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A_m).UniqueAbsAt A_step.absId) :
    ∃ S'_l, ReorgEnv .llbcPlus S_l S'_l ∧ StateRelEnv S'_l (S_l.stepTo Ω'_r ρ'_r) :=
  endAbstraction_comm_mergeAbs_same_ty hS_l hA₀ hA₁ hne hmerge.to_sameTy huniq₀ huniq₁ hfreshAbs
    hnoDupShr hnoDupMut hEq_m hA hrel_vals happly

/-! ## `State.stripAbs` and `Hole.stripLoansShr` -/

/-- Strip `loan^s` wrappers in `B.vals` if `B.absId == a`, else leave `B` unchanged. -/
def RegionAbs.stripAt (a : AbsId) (B : RegionAbs) : RegionAbs :=
  if B.absId == a then { B with vals := B.vals.map Val.stripLoansShr } else B

@[simp]
theorem RegionAbs.stripAt_absId (a : AbsId) (B : RegionAbs) :
    (B.stripAt a).absId = B.absId := by
  simp only [RegionAbs.stripAt]; split <;> rfl

/-- Strip all `loan^s` wrappers inside region abstraction `a`, leaving `env` and all other
    region abstractions unchanged. -/
def State.stripAbs (Ω : State) (a : AbsId) : State :=
  { Ω with abs := Ω.abs.map (RegionAbs.stripAt a) }

@[simp]
theorem State.stripAbs_apply (Ω : State) (a : AbsId) (id : Ident) :
    (Ω.stripAbs a) id = Ω id := rfl

@[simp]
theorem State.stripAbs_set (Ω : State) (a : AbsId) (id : Ident) (w : Val) :
    (Ω.set id w).stripAbs a = (Ω.stripAbs a).set id w := rfl

@[simp]
theorem State.stripAbs_erase (Ω : State) (a : AbsId) (id : Ident) :
    (Ω.erase id).stripAbs a = (Ω.stripAbs a).erase id := rfl

theorem State.findAbs?_stripAbs_self (Ω : State) (a : AbsId) :
    (Ω.stripAbs a).findAbs? a =
      (Ω.findAbs? a).map (fun A => { A with vals := A.vals.map Val.stripLoansShr }) := by
  rcases Ω with ⟨_, abs⟩
  simp only [State.stripAbs, State.findAbs?]
  induction abs with
  | nil => rfl
  | cons B tl ih =>
    simp only [List.map_cons, List.find?_cons, RegionAbs.stripAt_absId]
    cases hEq : B.absId == a
    · exact ih
    · simp [RegionAbs.stripAt, hEq]

theorem State.findAbs?_stripAbs_ne (Ω : State) {a b : AbsId} (hne : b ≠ a) :
    (Ω.stripAbs a).findAbs? b = Ω.findAbs? b := by
  rcases Ω with ⟨_, abs⟩
  simp only [State.stripAbs, State.findAbs?]
  induction abs with
  | nil => rfl
  | cons B tl ih =>
    simp only [List.map_cons, List.find?_cons, RegionAbs.stripAt_absId]
    cases hBb : B.absId == b
    · exact ih
    · have hBa : (B.absId == a) = Bool.false := by
        rw [eq_of_beq hBb]; exact beq_false_of_ne hne
      simp [RegionAbs.stripAt, hBa]

@[simp]
theorem State.removeAbs_stripAbs_self (Ω : State) (a : AbsId) :
    (Ω.stripAbs a).removeAbs a = Ω.removeAbs a := by
  refine State.ext (fun _ => rfl) ?_
  rcases Ω with ⟨_, abs⟩
  simp only [State.stripAbs, State.removeAbs]
  induction abs with
  | nil => rfl
  | cons B tl ih =>
    simp only [List.map_cons, List.filter_cons, RegionAbs.stripAt_absId]
    cases hBa : B.absId == a
    · simp only [bne, hBa, Bool.not_false, ↓reduceIte, RegionAbs.stripAt]
      exact congrArg (B :: ·) ih
    · simp only [bne, hBa, Bool.not_true]
      exact ih

theorem State.stripAbs_removeAbs_comm (Ω : State) (a b : AbsId) :
    (Ω.removeAbs b).stripAbs a = (Ω.stripAbs a).removeAbs b := by
  refine State.ext (fun _ => rfl) ?_
  rcases Ω with ⟨_, abs⟩
  simp only [State.stripAbs, State.removeAbs]
  induction abs with
  | nil => rfl
  | cons B tl ih =>
    simp only [List.filter_cons, List.map_cons, RegionAbs.stripAt_absId]
    cases hBb : B.absId != b
    · exact ih
    · simp only [↓reduceIte, List.map_cons]
      exact congrArg (B.stripAt a :: ·) ih

@[simp]
theorem State.uniqueAbsAt_stripAbs (Ω : State) (a b : AbsId) :
    (Ω.stripAbs a).UniqueAbsAt b ↔ Ω.UniqueAbsAt b := by
  rcases Ω with ⟨_, abs⟩
  suffices ((abs.map (RegionAbs.stripAt a)).countP (fun C => C.absId == b)) =
      abs.countP (fun C => C.absId == b) by
    simp only [State.UniqueAbsAt, State.stripAbs, this]
  induction abs with
  | nil => rfl
  | cons B tl ih =>
    simp only [List.map_cons, List.countP_cons, RegionAbs.stripAt_absId, ih]

/-- Remove `.loanShr` hole steps when `h` is rooted in abstraction `a`. -/
def Hole.stripLoansShr (a : AbsId) : Hole → Hole
  | .id i => .id i
  | .abs absId idx => .abs absId idx
  | .step h δ =>
    if h.root.absId? == some a && δ == .loanShr then
      h.stripLoansShr a
    else
      .step (h.stripLoansShr a) δ

@[simp]
theorem Hole.root_stripLoansShr (a : AbsId) (h : Hole) :
    (h.stripLoansShr a).root = h.root := by
  induction h with
  | id _ | abs _ _ => rfl
  | step h δ ih =>
    simp only [Hole.stripLoansShr]
    split <;> simp [Hole.root, ih]

theorem Hole.stripLoansShr_of_ne {a : AbsId} {h : Hole} (hne : h.root.absId? ≠ some a) :
    h.stripLoansShr a = h := by
  induction h with
  | id _ | abs _ _ => rfl
  | step h δ ih =>
    simp only [Hole.root] at hne
    have hfalse : (h.root.absId? == some a) = Bool.false := beq_false_of_ne hne
    simp [Hole.stripLoansShr, hfalse, ih hne]

@[simp]
theorem Hole.uniqueAbsIn_stripAbs (Ω : State) (a : AbsId) (h : Hole) :
    (h.stripLoansShr a).UniqueAbsIn (Ω.stripAbs a) ↔ h.UniqueAbsIn Ω := by
  simp only [Hole.UniqueAbsIn, Hole.absId?_eq_root_absId?, Hole.root_stripLoansShr]
  cases h.root.absId? with
  | none => exact Iff.rfl
  | some b => exact State.uniqueAbsAt_stripAbs Ω a b

theorem State.lookup_stripAbs_ne (Ω : State) {a : AbsId} {h : Hole}
    (hne : h.root.absId? ≠ some a) :
    (Ω.stripAbs a).lookup h = Ω.lookup h := by
  induction h with
  | id _ => rfl
  | abs absId idx =>
    simp only [Hole.root, HoleRoot.absId?, ne_eq, Option.some.injEq] at hne
    simp [State.lookup, State.findAbs?_stripAbs_ne Ω hne]
  | step h δ ih =>
    simp only [Hole.root] at hne
    cases δ <;> simp [State.lookup, ih hne]

theorem State.lookup_stripAbs_eq {Ω : State} {a : AbsId} {h : Hole} {u : Val}
    (heq : h.root.absId? = some a)
    (hlook : Ω.lookup h = some u) :
    (Ω.stripAbs a).lookup (h.stripLoansShr a) = some u.stripLoansShr := by
  induction h generalizing u with
  | id _ => simp [Hole.root, HoleRoot.absId?] at heq
  | abs absId idx =>
    simp only [Hole.root, HoleRoot.absId?, Option.some.injEq] at heq
    subst heq
    simp only [Hole.stripLoansShr, State.lookup] at hlook ⊢
    rw [State.findAbs?_stripAbs_self]
    cases hf : Ω.findAbs? absId with
    | none => simp [hf] at hlook
    | some A =>
      simp only [hf, Option.map_some, List.getElem?_map] at hlook ⊢
      simp [hlook]
  | step h δ ih =>
    simp only [Hole.root] at heq
    have hbeq : (h.root.absId? == some a) = Bool.true := beq_iff_eq.mpr heq
    cases δ <;> simp only [State.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hp; injection hlook with hEq; subst hEq
      simp [Hole.stripLoansShr, hbeq, State.lookup, ih heq hp, Val.stripLoansShr]
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hp; injection hlook with hEq; subst hEq
      simp [Hole.stripLoansShr, hbeq, State.lookup, ih heq hp, Val.stripLoansShr]
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hl; injection hlook with hEq; subst hEq
      simp [Hole.stripLoansShr, hbeq, State.lookup, ih heq hl, Val.stripLoansShr]
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hr; injection hlook with hEq; subst hEq
      simp [Hole.stripLoansShr, hbeq, State.lookup, ih heq hr, Val.stripLoansShr]
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hb; injection hlook with hEq; subst hEq
      simp [Hole.stripLoansShr, hbeq, State.lookup, ih heq hb, Val.stripLoansShr]
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hs; injection hlook with hEq; subst hEq
      simpa [Hole.stripLoansShr, hbeq, Val.stripLoansShr] using ih heq hs

theorem State.stripAbs_updateAbsVals_self (Ω : State) (a : AbsId) (vals' : List Val) :
    (Ω.updateAbsVals a vals').stripAbs a =
      (Ω.stripAbs a).updateAbsVals a (vals'.map Val.stripLoansShr) := by
  refine State.ext (fun _ => rfl) ?_
  rcases Ω with ⟨_, abs⟩
  simp only [State.stripAbs, State.updateAbsVals, List.map_map]
  refine List.map_congr_left (fun B _ => ?_)
  simp only [Function.comp_apply, RegionAbs.stripAt_absId]
  cases hBa : B.absId == a <;> simp [RegionAbs.stripAt, hBa]

theorem State.stripAbs_updateAbsVals_ne (Ω : State) {a b : AbsId} (hne : b ≠ a) (vals' : List Val) :
    (Ω.updateAbsVals b vals').stripAbs a = (Ω.stripAbs a).updateAbsVals b vals' := by
  refine State.ext (fun _ => rfl) ?_
  rcases Ω with ⟨_, abs⟩
  simp only [State.stripAbs, State.updateAbsVals, List.map_map]
  refine List.map_congr_left (fun B _ => ?_)
  simp only [Function.comp_apply, RegionAbs.stripAt_absId]
  cases hBb : B.absId == b
  · rfl
  · have hBa : (B.absId == a) = Bool.false := by
      rw [eq_of_beq hBb]; exact beq_false_of_ne hne
    simp [RegionAbs.stripAt, hBa]

theorem State.update_stripAbs_ne {Ω Ω' : State} {a : AbsId} {h : Hole} {w : Val}
    (hne : h.root.absId? ≠ some a)
    (hupd : Ω.update h w = some Ω') :
    (Ω.stripAbs a).update h w = some (Ω'.stripAbs a) := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd; rfl
  | abs absId idx =>
    simp only [Hole.root, HoleRoot.absId?, ne_eq, Option.some.injEq] at hne
    simp only [State.update] at hupd ⊢
    rw [State.findAbs?_stripAbs_ne Ω hne]
    cases hf : Ω.findAbs? absId with
    | none => simp [hf] at hupd
    | some A =>
      simp only [hf] at hupd ⊢
      split at hupd <;> try contradiction
      rename_i hlt; injection hupd with hEq; subst hEq
      simp [hlt, State.stripAbs_updateAbsVals_ne Ω hne]
  | step h δ ih =>
    simp only [Hole.root] at hne
    cases δ <;> simp only [State.update, State.lookup_stripAbs_ne Ω hne] at hupd ⊢ <;>
    · split at hupd <;> try contradiction
      exact ih hne hupd

theorem State.update_stripAbs_eq {Ω Ω' : State} {a : AbsId} {h : Hole} {w : Val}
    (heq : h.root.absId? = some a)
    (hupd : Ω.update h w = some Ω') :
    (Ω.stripAbs a).update (h.stripLoansShr a) w.stripLoansShr = some (Ω'.stripAbs a) := by
  induction h generalizing w Ω' with
  | id _ => simp [Hole.root, HoleRoot.absId?] at heq
  | abs absId idx =>
    simp only [Hole.root, HoleRoot.absId?, Option.some.injEq] at heq
    subst heq
    simp only [Hole.stripLoansShr, State.update, State.findAbs?_stripAbs_self] at hupd ⊢
    cases hf : Ω.findAbs? absId with
    | none => simp [hf] at hupd
    | some A =>
      simp only [hf, Option.map_some, List.length_map] at hupd ⊢
      split at hupd <;> try contradiction
      rename_i hlt; injection hupd with hEq; subst hEq
      simp [hlt, State.stripAbs_updateAbsVals_self, List.map_set]
  | step h δ ih =>
    simp only [Hole.root] at heq
    have hbeq : (h.root.absId? == some a) = Bool.true := beq_iff_eq.mpr heq
    cases δ <;> simp only [State.update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hp
      simp [Hole.stripLoansShr, hbeq, State.update, State.lookup_stripAbs_eq heq hp,
        Val.stripLoansShr]
      exact ih heq hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hp
      simp [Hole.stripLoansShr, hbeq, State.update, State.lookup_stripAbs_eq heq hp,
        Val.stripLoansShr]
      exact ih heq hupd
    · split at hupd <;> try contradiction
      rename_i v₀ τ₁ hl
      simp [Hole.stripLoansShr, hbeq, State.update, State.lookup_stripAbs_eq heq hl,
        Val.stripLoansShr]
      exact ih heq hupd
    · split at hupd <;> try contradiction
      rename_i v₀ τ₀ hr
      simp [Hole.stripLoansShr, hbeq, State.update, State.lookup_stripAbs_eq heq hr,
        Val.stripLoansShr]
      exact ih heq hupd
    · split at hupd <;> try contradiction
      rename_i ℓ v₀ hb
      simp [Hole.stripLoansShr, hbeq, State.update, State.lookup_stripAbs_eq heq hb,
        Val.stripLoansShr]
      exact ih heq hupd
    · split at hupd <;> try contradiction
      rename_i ℓ v₀ hs
      simpa [Hole.stripLoansShr, hbeq, Val.stripLoansShr] using ih heq hupd

theorem State.stripAbs_pushAbs_ne (Ω : State) {a : AbsId} {B : RegionAbs} (hne : B.absId ≠ a) :
    (Ω.pushAbs B).stripAbs a = (Ω.stripAbs a).pushAbs B := by
  refine State.ext (fun _ => rfl) ?_
  have hBa : (B.absId == a) = Bool.false := beq_false_of_ne hne
  simp [State.stripAbs, State.pushAbs, RegionAbs.stripAt, hBa]

theorem State.stripAbs_pushAbsList_ne (Ω : State) {a : AbsId} {As : List RegionAbs}
    (hne : ∀ B ∈ As, B.absId ≠ a) :
    (Ω.pushAbsList As).stripAbs a = (Ω.stripAbs a).pushAbsList As := by
  refine State.ext (fun _ => rfl) ?_
  simp only [State.stripAbs, State.pushAbsList, List.map_append]
  congr 1
  induction As with
  | nil => rfl
  | cons B tl ih =>
    simp [RegionAbs.stripAt, beq_false_of_ne (hne B (.head tl)),
      ih (fun C hC => hne C (.tail B hC))]

@[simp]
theorem State.freshAbsId_stripAbs (Ω : State) (a b : AbsId) :
    (Ω.stripAbs a).FreshAbsId b ↔ Ω.FreshAbsId b := by
  simp [State.FreshAbsId, State.containsAbsId, State.stripAbs]

@[simp]
theorem State.freshSym_stripAbs (Ω : State) (a : AbsId) (σ : SymId) :
    (Ω.stripAbs a).FreshSym σ ↔ Ω.FreshSym σ := by
  constructor
  · intro hf hc
    rcases hc with h | ⟨B, hB, hc⟩
    · exact hf (Or.inl h)
    · refine hf (Or.inr ⟨B.stripAt a, List.mem_map_of_mem hB, ?_⟩)
      simp only [RegionAbs.stripAt]
      split
      · obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hc
        exact List.any_eq_true.mpr ⟨w.stripLoansShr, List.mem_map_of_mem hw, by simpa using hcw⟩
      · exact hc
  · intro hf hc
    rcases hc with h | ⟨B, hB, hc⟩
    · exact hf (Or.inl h)
    · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      refine hf (Or.inr ⟨B₀, hB₀, ?_⟩)
      simp only [RegionAbs.stripAt] at hc
      split at hc
      · obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hc
        obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
        exact List.any_eq_true.mpr ⟨w₀, hw₀, by simpa using hcw⟩
      · exact hc

theorem State.FreshLoan.stripAbs {Ω : State} {ℓ : Loan} (hf : Ω.FreshLoan ℓ) (a : AbsId) :
    (Ω.stripAbs a).FreshLoan ℓ := by
  rintro (h | ⟨B, hB, hc⟩)
  · exact hf (Or.inl h)
  · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
    refine hf (Or.inr ⟨B₀, hB₀, ?_⟩)
    simp only [RegionAbs.stripAt] at hc
    split at hc
    · obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hc
      obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
      refine List.any_eq_true.mpr ⟨w₀, hw₀, ?_⟩
      rw [Val.containsLoan_eq_or_stripLoansShr, hcw, Bool.or_true]
    · exact hc

@[simp]
theorem State.containsBorrowShrRes_stripAbs (Ω : State) (a : AbsId) (ℓ : Loan) :
    (Ω.stripAbs a).containsBorrowShrRes ℓ ↔ Ω.containsBorrowShrRes ℓ := by
  constructor <;> intro hc <;> rcases hc with h | ⟨B, hB, hcb⟩
  · exact Or.inl h
  · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
    refine Or.inr ⟨B₀, hB₀, ?_⟩
    simp only [RegionAbs.stripAt] at hcb
    split at hcb
    · obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hcb
      obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
      exact List.any_eq_true.mpr ⟨w₀, hw₀, by simpa using hcw⟩
    · exact hcb
  · exact Or.inl h
  · refine Or.inr ⟨B.stripAt a, List.mem_map_of_mem hB, ?_⟩
    simp only [RegionAbs.stripAt]
    split
    · obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hcb
      exact List.any_eq_true.mpr ⟨w.stripLoansShr, List.mem_map_of_mem hw, by simpa using hcw⟩
    · exact hcb

theorem State.stripAbs_eq_updateAbsVals {Ω : State} {a : AbsId} {A : RegionAbs}
    (hA : Ω.findAbs? a = some A) (huniq : Ω.UniqueAbsAt a) :
    Ω.stripAbs a = Ω.updateAbsVals a (A.vals.map Val.stripLoansShr) := by
  refine State.ext (fun _ => rfl) ?_
  refine List.map_congr_left (fun B hB => ?_)
  by_cases hBa : B.absId = a
  · have hEq := uniqueAbsAt_eq_of_findAbs huniq hA B hB hBa
    subst hEq
    simp [RegionAbs.stripAt, hBa]
  · simp [RegionAbs.stripAt, beq_false_of_ne hBa]

theorem State.stripAbs_eq_self_of_findAbs?_none {Ω : State} {a : AbsId}
    (hnone : Ω.findAbs? a = Option.none) : Ω.stripAbs a = Ω := by
  refine State.ext (fun _ => rfl) ?_
  have hall : ∀ B ∈ Ω.abs, (B.absId == a) = Bool.false := by
    intro B hB
    cases h : B.absId == a with
    | false => rfl
    | true => exact absurd h ((List.find?_eq_none.mp hnone) B hB)
  exact List.map_congr_left (fun B hB => by simp [RegionAbs.stripAt, hall B hB]) |>.trans (List.map_id _)

/-- Strip all `loan^s` wrappers inside region abstraction `a`, leaving `ρ` unchanged. -/
def EnvState.stripAbs (S : EnvState) (a : AbsId) : EnvState :=
  S.stepTo (S.Ω.stripAbs a) S.ρ

@[simp]
theorem EnvState.stripAbs_Ω (S : EnvState) (a : AbsId) :
    (S.stripAbs a).Ω = S.Ω.stripAbs a := rfl

@[simp]
theorem EnvState.stripAbs_ρ (S : EnvState) (a : AbsId) :
    (S.stripAbs a).ρ = S.ρ := rfl

theorem EnvState.stripAbs_reorg_of_extra {a : AbsId} {S : EnvState}
    (hall : S.Ω.AllUniqueAbs)
    (hextra : ∀ A, S.findAbs? a = some A →
      (A.vals.flatMap Val.allLoansShr).Nodup ∧
      ∀ ℓ ∈ A.vals.flatMap Val.allLoansShr,
        (S.Ω.removeAbs a).FreshLoan ℓ ∧
        ∀ w ∈ A.vals.map Val.stripLoansShr, w.containsLoan ℓ = Bool.false) :
    ReorgEnv .llbcPlus S (S.stripAbs a) := by
  cases hA : S.findAbs? a with
  | none =>
    have heq : S.stripAbs a = S := by
      rcases S with ⟨Ω, ρ⟩
      simp [EnvState.stripAbs, EnvState.stepTo, State.stripAbs_eq_self_of_findAbs?_none hA]
    rw [heq]; exact .none
  | some A =>
    obtain ⟨hnodup, hfresh⟩ := hextra A hA
    have huniq : S.UniqueAbsAt a := hall.uniqueAbsAt a
    unfold EnvState.stripAbs
    rw [State.stripAbs_eq_updateAbsVals hA huniq]
    exact stripLoansInAbs_reorg_aux _ rfl hA huniq hnodup hfresh

theorem CanEndAbsWithLoans.to_isEndAbstractionAt_stripAbs {a : AbsId} {S S' : EnvState}
    (h : CanEndAbsWithLoans a S S') :
    IsEndAbstractionAt a (S.stripAbs a) S' := by
  cases h with
  | mk hA huniq hrel happly _hnodup _hfresh =>
    rename_i Ω' A pairs shrPairs ρ'
    have hId : A.absId = a :=
      eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == a) hA)
    have hfind : (S.stripAbs a).findAbs? A.absId =
        some { A with vals := A.vals.map Val.stripLoansShr } := by
      dsimp only [EnvState.findAbs?, EnvState.stripAbs_Ω]
      rw [hId, State.findAbs?_stripAbs_self]
      dsimp only [EnvState.findAbs?] at hA
      simp [hA, hId]
    have hrel' : ReleaseAbsValsHLLC ((S.stripAbs a).Ω.removeAbs A.absId)
        (A.vals.map Val.stripLoansShr) Ω' pairs shrPairs := by
      simpa [hId, State.removeAbs_stripAbs_self] using hrel
    have happly' : ApplyReleaseAbsValsEnv ((S.stripAbs a).Ω.removeAbs A.absId)
        A.absId (S.stripAbs a).ρ pairs shrPairs ρ' := by
      simpa [hId, State.removeAbs_stripAbs_self] using happly
    have huniq' : (S.stripAbs a).UniqueAbsAt A.absId := by
      simpa [EnvState.UniqueAbsAt, hId, State.uniqueAbsAt_stripAbs] using huniq
    exact IsEndAbstractionAt.step (S := S.stripAbs a)
      (A := { A with vals := A.vals.map Val.stripLoansShr })
      hfind hrel' happly' huniq' hId

theorem isEndAbsWithLoans_of_stripAbs {a : AbsId} {S S' : EnvState}
    (hs : IsEndAbstractionAt a (S.stripAbs a) S')
    (hextra : ∀ A, S.findAbs? a = some A →
      (A.vals.flatMap Val.allLoansShr).Nodup ∧
      ∀ ℓ ∈ A.vals.flatMap Val.allLoansShr,
        (S.Ω.removeAbs a).FreshLoan ℓ ∧
        ∀ w ∈ A.vals.map Val.stripLoansShr, w.containsLoan ℓ = Bool.false) :
    IsEndAbsWithLoans a S S' := by
  cases hs with
  | step hfind hrel happly huniq hId =>
    rename_i Ω' A_st pairs shrPairs ρ'
    dsimp only [EnvState.findAbs?, EnvState.stripAbs_Ω] at hfind
    rw [hId, State.findAbs?_stripAbs_self] at hfind
    cases hA : S.Ω.findAbs? a with
    | none => simp [hA] at hfind
    | some A =>
      have hA_id : A.absId = a :=
        eq_of_beq (List.find?_some (p := fun (C : RegionAbs) => C.absId == a) hA)
      simp only [hA, Option.map_some, Option.some.injEq] at hfind
      rw [← hfind] at hrel
      simp only [EnvState.stripAbs_Ω, EnvState.stripAbs_ρ, hId, hA_id, State.removeAbs_stripAbs_self] at hrel happly
      have huniq_S : S.UniqueAbsAt a := by
        simpa [EnvState.UniqueAbsAt, hId, State.uniqueAbsAt_stripAbs] using huniq
      obtain ⟨hnodup, hfresh⟩ := hextra A hA
      exact CanEndAbsWithLoans.mk (S := S) hA huniq_S hrel happly hnodup hfresh |>.to_isEndAbsWithLoans

/-! ## `PostEndAbsSeq` and `AtMostOneEndAbsSeq` -/

/-- Sequence of non-`endAbstraction` `ReorgEnv .llbcPlus` steps that commute directly across
    `StateRelMEnv m` without increasing `m`. -/
inductive PostEndAbsSeq : EnvState → EnvState → Prop where
  | refl (S : EnvState) : PostEndAbsSeq S S
  | trans {S₀ S₁ S₂ : EnvState} :
      PostEndAbsSeq S₀ S₁ → PostEndAbsSeq S₁ S₂ → PostEndAbsSeq S₀ S₂
  | shrResBor {S : EnvState} {Ω' : State} :
      IsZeroOrOneEndSharedReservedBorrow S.Ω Ω' → PostEndAbsSeq S (S.stepTo Ω' S.ρ)
  | mutBor {S S' : EnvState} : IsZeroOrOneEndMutBorrowEnv S S' → PostEndAbsSeq S S'
  | shrLoanNotAbs {S : EnvState} {Ω' : State} :
      IsZeroOrOneEndSharedLoanNotAbs S.Ω Ω' → PostEndAbsSeq S (S.stepTo Ω' S.ρ)

theorem PostEndAbsSeq.toEndAbsOrLoanSeq {S S' : EnvState}
    (h : PostEndAbsSeq S S') : IsEndAbsOrLoanSeq S S' := by
  induction h with
  | refl S => exact .refl S
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | shrResBor h => exact .shrResBor h
  | mutBor h => exact .mutBor h
  | shrLoanNotAbs h => exact .shrLoanNotAbs h

theorem PostEndAbsSeq.toReorg {S S' : EnvState}
    (h : PostEndAbsSeq S S') : ReorgEnv .llbcPlus S S' :=
  h.toEndAbsOrLoanSeq.toReorg

theorem PostEndAbsSeq.comm_stateRelMEnv {m : Nat} {S_l S_r S'_r : EnvState}
    (hS_l : S_l.WF)
    (hrel : StateRelMEnv m S_l S_r)
    (hseq : PostEndAbsSeq S_r S'_r) :
    ∃ S'_l, PostEndAbsSeq S_l S'_l ∧ StateRelMEnv m S'_l S'_r := by
  induction hseq generalizing S_l with
  | refl _ => exact ⟨S_l, .refl S_l, hrel⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨S_mid, hs₁, hrel_mid⟩ := ih₁ hS_l hrel
    have hS_mid : S_mid.WF := ReorgEnv.preserves_wf hS_l hs₁.toReorg
    obtain ⟨S'_l, hs₂, hrel'⟩ := ih₂ hS_mid hrel_mid
    exact ⟨S'_l, .trans hs₁ hs₂, hrel'⟩
  | shrResBor hs =>
    obtain ⟨Ω'_l, hs', hrel'⟩ := endSharedReservedBorrow_step_m_eq hS_l hrel hs
    exact ⟨_, .shrResBor hs', hrel'⟩
  | mutBor hs =>
    obtain ⟨S'_l, hs', hrel'⟩ := endMutBorrow_step_m_eq hS_l hrel hs
    exact ⟨S'_l, .mutBor hs', hrel'⟩
  | shrLoanNotAbs hs =>
    obtain ⟨Ω'_l, hs', hrel'⟩ := endSharedLoan_not_insideAbs_step_m_eq hS_l hrel hs
    exact ⟨_, .shrLoanNotAbs hs', hrel'⟩

/-- At most one `IsEndAbsWithLoans` step followed by `PostEndAbsSeq`. -/
inductive AtMostOneEndAbsSeq : EnvState → EnvState → Prop where
  | post {S S' : EnvState} : PostEndAbsSeq S S' → AtMostOneEndAbsSeq S S'
  | oneAbs {a : AbsId} {S₀ S₁ S₂ : EnvState} :
      IsEndAbsWithLoans a S₀ S₁ → PostEndAbsSeq S₁ S₂ → AtMostOneEndAbsSeq S₀ S₂

theorem AtMostOneEndAbsSeq.ofEndAbs {a : AbsId} {S S' : EnvState}
    (h : IsEndAbsWithLoans a S S') : AtMostOneEndAbsSeq S S' :=
  .oneAbs h (.refl S')

theorem AtMostOneEndAbsSeq.appendPost {S₀ S₁ S₂ : EnvState}
    (h : AtMostOneEndAbsSeq S₀ S₁) (hp : PostEndAbsSeq S₁ S₂) :
    AtMostOneEndAbsSeq S₀ S₂ := by
  cases h with
  | post hp₀ => exact .post (.trans hp₀ hp)
  | oneAbs ha hp₀ => exact .oneAbs ha (.trans hp₀ hp)

theorem AtMostOneEndAbsSeq.toEndAbsOrLoanSeq {S S' : EnvState}
    (h : AtMostOneEndAbsSeq S S') : IsEndAbsOrLoanSeq S S' := by
  cases h with
  | post hp => exact hp.toEndAbsOrLoanSeq
  | oneAbs ha hp => exact .trans (.endAbs ha) hp.toEndAbsOrLoanSeq

theorem IsEndLoanNotAbsSeq.toPostEndAbsSeq {S : EnvState} {Ω' : State}
    (h : IsEndLoanNotAbsSeq S.Ω Ω') : PostEndAbsSeq S (S.stepTo Ω' S.ρ) := by
  rcases S with ⟨Ω₀, ρ⟩
  dsimp only [EnvState.stepTo] at h ⊢
  induction h with
  | refl Ω => exact .refl { Ω := Ω, ρ := ρ }
  | step h₁ _ ih => exact .trans (.shrLoanNotAbs h₁) ih

theorem endAbsWithLoans_comm_absEndSharedLoan_eq {S_l S'_r : EnvState} {Ω_r : State}
    {h : Hole} {ℓ : Loan} {v : Val} {a : AbsId}
    (hroot : h.root.absId? = some a)
    (hlook : S_l.lookup h = some (.loanShr ℓ v))
    (hnoBor : ¬ S_l.Ω.containsBorrowShrRes ℓ)
    (hupd : S_l.Ω.update h v = some Ω_r)
    (hfreshLoan : Ω_r.FreshLoan ℓ)
    (huniq : h.UniqueAbsIn S_l.Ω)
    (hstep : IsEndAbsWithLoans a (S_l.stepTo Ω_r S_l.ρ) S'_r) :
    ∃ S'_l, AtMostOneEndAbsSeq S_l S'_l ∧ StateRelMEnv 0 S'_l S'_r :=
  ⟨S'_r, .ofEndAbs (.endLoan hroot hlook hnoBor hupd hfreshLoan huniq hstep), .refl S'_r⟩

theorem endAbsWithLoans_comm_absEndDupSharedBorrow_eq {S_l S'_r : EnvState}
    {A_dup : RegionAbs} {ℓ : Loan} {τ₁ τ₂ : Ty} {pre suf : List Val} {a : AbsId}
    (hS_l : S_l.WF)
    (hA_dup : S_l.findAbs? A_dup.absId = some A_dup)
    (hvals : A_dup.vals = pre ++ [.borrowShr ℓ τ₁, .borrowShr ℓ τ₂] ++ suf)
    (hloan : ∃ h v, S_l.lookup h = some (.loanShr ℓ v))
    (huniq_dup : S_l.UniqueAbsAt A_dup.absId)
    (hEq_id : a = A_dup.absId)
    (hstep : IsEndAbsWithLoans a (S_l.stepTo (S_l.Ω.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)) S_l.ρ) S'_r) :
    ∃ S'_l, AtMostOneEndAbsSeq S_l S'_l ∧ StateRelMEnv 0 S'_l S'_r := by
  subst hEq_id
  let S_r := S_l.stepTo (S_l.Ω.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)) S_l.ρ
  have hS_r : S_r.WF :=
    (StateRelMEnv.absEndDupSharedBorrow hA_dup hvals hloan huniq_dup).preserves_wf hS_l
  obtain ⟨h_l, v_l, hlook_l⟩ := hloan
  cases hstep.to_canEndAbsWithLoans with
  | mk hA huniq_r hrel_vals happly hnodup hfresh =>
    rename_i Ω'_r A_r p_r sp_r ρ'_r
    let bound := h_l.root.unnamedId
    obtain ⟨Ω'_min, p_min, sp_min, ρ'_min, hmin, ha_min, hwf_min, hrel_min⟩ :=
      CanEndAbsWithLoans.exists_min_rel hS_r hA huniq_r hrel_vals happly hnodup hfresh bound
    dsimp only [S_r, EnvState.findAbs?, EnvState.stepTo] at hA
    rw [State.findAbs?_updateAbsVals_self hA_dup] at hA
    injection hA with hA_eq; subst hA_eq
    dsimp only [S_r, EnvState.stepTo] at hmin ha_min hfresh
    rw [State.removeAbs_updateAbsVals_self] at hmin ha_min hfresh
    obtain ⟨u_dup, hgt_dup, hfresh_dup⟩ := Ω'_min.exists_fresh_unnamed_gt bound
    have hmin_st : ReleaseAbsValsHLLC (S_l.Ω.removeAbs A_dup.absId)
        ((pre.map Val.stripLoansShr ++ [.borrowShr ℓ τ₁]) ++ suf.map Val.stripLoansShr)
        Ω'_min p_min sp_min := by
      simpa [List.map_append, Val.stripLoansShr] using hmin.to_releaseAbsValsHLLC
    obtain ⟨sp_dup, hrel_dup₀⟩ :=
      hmin_st.insert_sharedBorrow (pre := pre.map Val.stripLoansShr ++ [.borrowShr ℓ τ₁])
        (suf := suf.map Val.stripLoansShr) (ℓ := ℓ) (τ := τ₂) hfresh_dup
    have hvals_strip_eq :
        (pre.map Val.stripLoansShr ++ [Val.borrowShr ℓ τ₁]) ++ Val.borrowShr ℓ τ₂ :: suf.map Val.stripLoansShr =
        A_dup.vals.map Val.stripLoansShr := by
      simp [hvals, List.map_append, Val.stripLoansShr, List.append_assoc]
    have hrel_dup : ReleaseAbsValsHLLC (S_l.Ω.removeAbs A_dup.absId) (A_dup.vals.map Val.stripLoansShr)
        (Ω'_min.set (.unnamed u_dup) (.borrowShr ℓ τ₂)) p_min sp_dup :=
      hvals_strip_eq ▸ hrel_dup₀
    have hall_eq : A_dup.vals.flatMap Val.allLoansShr =
        (pre ++ [Val.borrowShr ℓ τ₁] ++ suf).flatMap Val.allLoansShr := by
      simp [hvals, Val.allLoansShr]
    have hfresh_dup_loans : ∀ ℓ' ∈ A_dup.vals.flatMap Val.allLoansShr,
        (S_l.Ω.removeAbs A_dup.absId).FreshLoan ℓ' ∧
        ∀ w ∈ A_dup.vals.map Val.stripLoansShr, w.containsLoan ℓ' = Bool.false := by
      intro ℓ' hℓ'
      obtain ⟨hf_rem, hf_strip⟩ := hfresh ℓ' (hall_eq ▸ hℓ')
      refine ⟨hf_rem, fun w hw => ?_⟩
      rw [hvals] at hw
      simp only [List.map_append, List.map_cons, List.map_nil, Val.stripLoansShr,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with (hw | rfl | rfl) | hw
      · exact hf_strip w (by simp [hw])
      · exact hf_strip _ (by simp [Val.stripLoansShr])
      · simpa [Val.containsLoan] using hf_strip (.borrowShr ℓ τ₁) (by simp [Val.stripLoansShr])
      · exact hf_strip w (by simp [hw])
    have hne_loan : h_l.root.absId? ≠ some A_dup.absId := by
      intro heq
      obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h_l
      cases hr : h_l.root with
      | id i => rw [hr] at heq; simp [HoleRoot.absId?] at heq
      | abs absId idx =>
        rw [hr] at heq h_eq
        simp only [HoleRoot.absId?, Option.some.injEq] at heq
        rw [heq, Hole.ofRoot] at h_eq; change S_l.Ω.lookup h_l = _ at hlook_l; rw [h_eq] at hlook_l
        cases hlook₀ : S_l.Ω.lookup (.abs A_dup.absId idx) with
        | none => rw [State.lookup_append_none hlook₀] at hlook_l; contradiction
        | some w =>
          rw [State.lookup_append hlook₀] at hlook_l
          dsimp only [EnvState.findAbs?] at hA_dup
          simp only [State.lookup, hA_dup] at hlook₀
          have hw_mem : w ∈ A_dup.vals := List.mem_of_getElem? hlook₀
          have hcon : w.containsLoanShr ℓ = Bool.true :=
            Val.containsLoanShr_of_lookup hlook_l (by simp [Val.containsLoanShr])
          have hℓ_mem : ℓ ∈ (pre ++ [Val.borrowShr ℓ τ₁] ++ suf).flatMap Val.allLoansShr := by
            rw [← hall_eq]
            exact List.mem_flatMap.mpr ⟨w, hw_mem, Val.mem_allLoansShr_iff.mpr hcon⟩
          have hfalse := (hfresh ℓ hℓ_mem).2 (.borrowShr ℓ τ₁) (by simp [Val.stripLoansShr])
          simp [Val.containsLoan] at hfalse
    have hlook_min : Ω'_min.lookup h_l = some (.loanShr ℓ v_l) := by
      rw [hmin.lookup_eq (Nat.le_refl bound), State.lookup_removeAbs_ne_root S_l.Ω hne_loan]; exact hlook_l
    have hne_root_dup : h_l.root ≠ .id (.unnamed u_dup) := fun hEq => by
      have : h_l.root.unnamedId = u_dup := by rw [hEq]; rfl
      omega
    let Ω₁_l := Ω'_min.set (.unnamed u_dup) (.borrowShr ℓ τ₂)
    have hlook₁_loan : Ω₁_l.lookup h_l = some (.loanShr ℓ v_l) := by
      rw [State.lookup_set_ne_root Ω'_min _ hne_root_dup, hlook_min]
    have hlook₁_bor : Ω₁_l.lookup (.id (.unnamed u_dup)) = some (.borrowShr ℓ τ₂) :=
      State.set_self Ω'_min (.unnamed u_dup) (.borrowShr ℓ τ₂)
    have hupd₁_bot : Ω₁_l.update (.id (.unnamed u_dup)) (.bot (.ref 0 τ₂)) =
        some (Ω'_min.set (.unnamed u_dup) (.bot (.ref 0 τ₂))) := by
      simp [Ω₁_l, State.update, State.set_set_self]
    have hstep_shr : IsZeroOrOneEndSharedReservedBorrow Ω₁_l (Ω'_min.set (.unnamed u_dup) (.bot (.ref 0 τ₂))) :=
      Or.inr ⟨.id (.unnamed u_dup), h_l, ℓ, .borrowShr ℓ τ₂, v_l,
        hlook₁_bor, ⟨τ₂, Or.inl rfl⟩, rfl, rfl, hlook₁_loan, hupd₁_bot⟩
    obtain ⟨ρ₁_l, ha_l, hend_dup⟩ :=
      IsEndAbsWithLoans.exists_of_wf hS_l hA_dup huniq_dup hrel_dup (hall_eq ▸ hnodup) hfresh_dup_loans
    have hseq_l : AtMostOneEndAbsSeq S_l (S_l.stepTo (Ω'_min.set (.unnamed u_dup) (.bot (.ref 0 τ₂))) ρ₁_l) :=
      .oneAbs hend_dup (.shrResBor hstep_shr)
    have hS₂_l : (S_l.stepTo (Ω'_min.set (.unnamed u_dup) (.bot (.ref 0 τ₂))) ρ₁_l).WF :=
      hseq_l.toEndAbsOrLoanSeq.toReorg.preserves_wf hS_l
    have hbot : StateRelMEnv 0 (S_l.stepTo (Ω'_min.set (.unnamed u_dup) (.bot (.ref 0 τ₂))) ρ₁_l)
        (S_l.stepTo Ω'_min (ρ₁_l.erase (anonVar u_dup))) :=
      StateRelMEnv.of_set_bot rfl hfresh_dup
    obtain ⟨x₀, b₀, hA_ρ⟩ := hS_l.abs_bound A_dup (List.mem_of_find?_eq_some hA_dup)
    obtain ⟨hback_eq, hsym_eq⟩ := ha_l.sym_back_eq_of_backVar_eq₂ ha_min ⟨x₀, b₀, hA_ρ, hA_ρ⟩
    have heq_mid : StateRelMEnv 0 (S_l.stepTo Ω'_min (ρ₁_l.erase (anonVar u_dup))) (S_r.stepTo Ω'_min ρ'_min) :=
      StateRelMEnv.of_wf_sym_abs rfl (hbot.preserves_wf hS₂_l) hwf_min
        (fun σ₀ _ => by
          dsimp [S_r, EnvState.stepTo]
          simp only [HLLCEnv.lookup?_erase, (anonVar_ne_symVar u_dup σ₀).symm, ↓reduceIte]
          rcases hsym_eq σ₀ with ⟨_, h₁₂⟩ | ⟨_, h₁, h₂⟩
          · exact h₁₂
          · exact h₁.trans h₂.symm)
        (fun B _ f₀ f₁ hf₀ hf₁ => by
          dsimp [S_r, EnvState.stepTo] at hf₀ hf₁
          simp only [HLLCEnv.lookup?_erase, (anonVar_ne_backVar u_dup B.absId).symm, ↓reduceIte] at hf₀
          rw [(hback_eq B.absId).1] at hf₀; rw [(hback_eq B.absId).2] at hf₁
          rw [hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _)
    exact ⟨_, hseq_l, (hbot.trans₀ heq_mid).trans₀ hrel_min⟩

/-! ## Helpers for `endAbsWithLoans_comm_toAbs_mem` -/

private theorem ToAbs.flatMap_allLoansShr {w : Val} {As : List RegionAbs}
    (h : ToAbs w As) :
    (As.flatMap RegionAbs.vals).flatMap Val.allLoansShr = w.allLoansShr := by
  induction h with
  | empty hp =>
    have hnil : ∀ u : Val, u.hasNoLoansOrBorrows = Bool.true → u.allLoansShr = [] := by
      intro u hu; induction u <;> simp_all [Val.hasNoLoansOrBorrows, Val.allLoansShr]
    simp [hnil _ hp]
  | plain _ _ hp =>
    have hnil : ∀ u : Val, u.isPlainVal = Bool.true → u.allLoansShr = [] := by
      intro u hu; induction u <;> simp_all [Val.isPlainVal, Val.allLoansShr]
    simp [hnil _ hp]
  | sumLeft _ ih | sumRight _ ih => simpa [Val.allLoansShr] using ih
  | pair _ _ _ ih_l ih_r => simp [Val.allLoansShr, List.flatMap_append, ih_l, ih_r]
  | sharedBorrow _ _ _ _ | mutLoan _ _ _ _ => simp [Val.allLoansShr]
  | sharedLoan _ _ _ _ => simp [Val.allLoansShr]
  | mutBorrow _ _ _ _ _ _ _ ih => simpa [Val.allLoansShr] using ih

private theorem ToAbs.containsBorrowShrRes_mem {w : Val} {As : List RegionAbs} {ℓ : Loan}
    (h : ToAbs w As) (hc : w.containsBorrowShrRes ℓ = Bool.true) :
    ∃ B ∈ As, ∃ y ∈ B.vals, y.containsBorrowShrRes ℓ = Bool.true := by
  induction h with
  | empty hp => rw [Val.containsBorrowShrRes_false_of_hasNoLoansOrBorrows hp ℓ] at hc; cases hc
  | plain _ _ hp => rw [Val.containsBorrowShrRes_false_of_isPlainVal hp ℓ] at hc; cases hc
  | sumLeft _ ih | sumRight _ ih => exact ih hc
  | pair _ _ _ ih_l ih_r =>
    rcases (Bool.or_eq_true _ _).mp hc with h_l | h_r
    · obtain ⟨B, hB, y, hy, hyc⟩ := ih_l h_l
      exact ⟨B, List.mem_append_left _ hB, y, hy, hyc⟩
    · obtain ⟨B, hB, y, hy, hyc⟩ := ih_r h_r
      exact ⟨B, List.mem_append_right _ hB, y, hy, hyc⟩
  | sharedBorrow absId regions ℓ_b τ_b =>
    exact ⟨_, .head [], .borrowShr ℓ_b τ_b, .head [], hc⟩
  | sharedLoan absId regions ℓ_s y =>
    exact ⟨_, .head [], .loanShr ℓ_s y, .head [], hc⟩
  | mutLoan _ _ _ _ => simp [Val.containsBorrowShrRes] at hc
  | mutBorrow _ _ hnoBorBot _ _ _ _ _ =>
    simp only [Val.containsBorrowShrRes] at hc
    rw [Val.containsBorrowShrRes_false_of_hasNoBorrowsOrBot hnoBorBot ℓ] at hc; cases hc

private theorem ToAbs.containsLoanMut_mem {w : Val} {As : List RegionAbs} {ℓ : Loan}
    (h : ToAbs w As) (hc : w.containsLoanMut ℓ = Bool.true) :
    ∃ B ∈ As, ∃ y ∈ B.vals, y.containsLoanMut ℓ = Bool.true := by
  induction h with
  | empty hp =>
    have hf : ∀ u : Val, u.hasNoLoansOrBorrows = Bool.true → u.containsLoanMut ℓ = Bool.false := by
      intro u hu; induction u <;> simp_all [Val.hasNoLoansOrBorrows, Val.containsLoanMut]
    rw [hf _ hp] at hc; cases hc
  | plain _ _ hp =>
    exact ⟨_, .head [], _, .head [], hc⟩
  | sumLeft _ ih | sumRight _ ih => exact ih hc
  | pair _ _ _ ih_l ih_r =>
    rcases (Bool.or_eq_true _ _).mp hc with h_l | h_r
    · obtain ⟨B, hB, y, hy, hyc⟩ := ih_l h_l
      exact ⟨B, List.mem_append_left _ hB, y, hy, hyc⟩
    · obtain ⟨B, hB, y, hy, hyc⟩ := ih_r h_r
      exact ⟨B, List.mem_append_right _ hB, y, hy, hyc⟩
  | sharedBorrow _ _ _ _ => simp [Val.containsLoanMut] at hc
  | sharedLoan _ _ ℓ_s y => exact ⟨_, .head [], .loanShr ℓ_s y, .head [], hc⟩
  | mutLoan _ _ ℓ_m τ => exact ⟨_, .head [], .loanMut ℓ_m τ, .head [], hc⟩
  | mutBorrow _ _ _ _ _ _ _ ih =>
    obtain ⟨B, hB, y, hy, hyc⟩ := ih hc
    exact ⟨_, .head [], y, .tail _ (List.mem_flatMap.mpr ⟨B, hB, hy⟩), hyc⟩

private theorem Val.isPlainVal_stripLoansShr_of_hasNoBorrowsOrBot {w : Val}
    (hno : w.hasNoBorrowsOrBot = Bool.true)
    (hnoMut : ∀ ℓ, w.containsLoanMut ℓ = Bool.false) :
    w.stripLoansShr.isPlainVal = Bool.true := by
  induction w with
  | lit _ | sym _ _ => rfl
  | bot _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.hasNoBorrowsOrBot] at hno
  | loanMut ℓ _ =>
    have hf := hnoMut ℓ; simp [Val.containsLoanMut] at hf
  | left v τ ih | right v τ ih =>
    simp only [Val.hasNoBorrowsOrBot] at hno
    simp only [Val.stripLoansShr, Val.isPlainVal]
    exact ih hno (fun ℓ => hnoMut ℓ)
  | loanShr _ v ih =>
    simp only [Val.hasNoBorrowsOrBot] at hno
    exact ih hno (fun ℓ => hnoMut ℓ)
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.hasNoBorrowsOrBot, Bool.and_eq_true] at hno
    have hm₀ : ∀ ℓ, v₀.containsLoanMut ℓ = Bool.false := fun ℓ => by
      have h := hnoMut ℓ; simp [Val.containsLoanMut] at h; exact h.1
    have hm₁ : ∀ ℓ, v₁.containsLoanMut ℓ = Bool.false := fun ℓ => by
      have h := hnoMut ℓ; simp [Val.containsLoanMut] at h; exact h.2
    simp [Val.stripLoansShr, Val.isPlainVal, ih₀ hno.1 hm₀, ih₁ hno.2 hm₁]

private theorem endHoleLoansShr_aux :
    ∀ n {S : EnvState} {h : Hole} {u₀ : Val},
      u₀.allLoansShr.length = n →
      h.insideAbs = Bool.false →
      S.Ω.lookup h = some u₀ →
      (∀ ℓ' ∈ u₀.allLoansShr, ¬ S.Ω.containsBorrowShrRes ℓ') →
      ∃ Ω', S.Ω.update h u₀.stripLoansShr = some Ω' ∧ PostEndAbsSeq S (S.stepTo Ω' S.ρ)
  | 0, S, h, u₀, hlen, hnotAbs, hlook, _ => by
    have hnil : u₀.allLoansShr = [] := List.eq_nil_of_length_eq_zero hlen
    rw [Val.stripLoansShr_eq_self_of_allLoansShr_nil hnil]
    have hself : S.stepTo S.Ω S.ρ = S := by cases S; rfl
    exact ⟨S.Ω, State.update_self_of_lookup_not_insideAbs hnotAbs hlook, hself ▸ .refl S⟩
  | n + 1, S, h, u₀, hlen, hnotAbs, hlook, hnoBor => by
    let Ω := S.Ω
    have hne : u₀.allLoansShr ≠ [] := fun e => by simp [e] at hlen
    obtain ⟨vh_in, ℓ', w_in, u_mid, hl_in, hu_in⟩ :=
      Val.exists_lookup_loanShr_of_allLoansShr_ne_nil hne
    obtain ⟨hs_mid, hp_mid⟩ := Val.update_loanShr_invariants hl_in hu_in
    have hlen_mid : u_mid.allLoansShr.length = n := by
      have hp_len := hp_mid.length_eq
      simp only [List.length_cons, hlen] at hp_len
      omega
    obtain ⟨Ω_mid, hupd_mid, hlook_mid⟩ := State.update_lookup_self hlook u_mid
    have hupd_in : Ω.update (h.append vh_in) w_in = some Ω_mid := by
      rw [State.update_append hlook vh_in hu_in]; exact hupd_mid
    have hlook_in : Ω.lookup (h.append vh_in) = some (.loanShr ℓ' w_in) := by
      rw [State.lookup_append hlook]; exact hl_in
    have hnotAbs_in : (h.append vh_in).insideAbs = Bool.false := by
      rw [Hole.insideAbs_append]; exact hnotAbs
    have hnoBor_ℓ' : ¬ Ω.containsBorrowShrRes ℓ' :=
      hnoBor ℓ' (hp_mid.mem_iff.mpr (.head _))
    have hstep₁ : IsZeroOrOneEndSharedLoanNotAbs S.Ω Ω_mid :=
      Or.inr ⟨h.append vh_in, ℓ', w_in, hnotAbs_in, hlook_in, hnoBor_ℓ', hupd_in⟩
    have hnoBor_mid : ∀ ℓ'' ∈ u_mid.allLoansShr, ¬ Ω_mid.containsBorrowShrRes ℓ'' := by
      intro ℓ'' hℓ''
      have hno_orig := hnoBor ℓ'' (hp_mid.mem_iff.mpr (.tail _ hℓ''))
      obtain ⟨i_r, hr_id⟩ := Hole.root_eq_id_of_not_insideAbs hnotAbs_in
      obtain ⟨vh_r, h_r_eq⟩ := Hole.exists_root_append (h.append vh_in)
      rw [hr_id, Hole.ofRoot] at h_r_eq
      rw [h_r_eq] at hlook_in hupd_in
      have hl_r : ∃ v_r, Ω.lookup (.id i_r) = some v_r := by
        cases hv : Ω.lookup (.id i_r) with
        | none => rw [State.lookup_append_none hv] at hlook_in; cases hlook_in
        | some v_r => exact ⟨v_r, rfl⟩
      obtain ⟨v_r, hl_r⟩ := hl_r
      rw [State.lookup_append hl_r] at hlook_in
      obtain ⟨v_r', hv_r_upd, hupd_root⟩ := State.update_append_inv hl_r vh_r hupd_in
      simp only [State.update, Option.some.injEq] at hupd_root; subst hupd_root
      obtain ⟨hs_r, _⟩ := Val.update_loanShr_invariants hlook_in hv_r_upd
      rintro (⟨id', z, hget, hcon⟩ | hB)
      · by_cases hid : id' = i_r
        · subst hid; rw [State.set_self] at hget; injection hget with hz; subst hz
          rw [← Val.stripLoansShr_containsBorrowShrRes, hs_r,
              Val.stripLoansShr_containsBorrowShrRes] at hcon
          exact hno_orig (Or.inl ⟨id', v_r, hl_r, hcon⟩)
        · rw [State.set_ne _ _ hid] at hget
          exact hno_orig (Or.inl ⟨id', z, hget, hcon⟩)
      · exact hno_orig (Or.inr hB)
    obtain ⟨Ω', hupd_fin, hseq_rest⟩ :=
      endHoleLoansShr_aux n (S := S.stepTo Ω_mid S.ρ) hlen_mid hnotAbs hlook_mid hnoBor_mid
    dsimp only [EnvState.stepTo] at hupd_fin
    rw [hs_mid, State.update_idem hupd_mid] at hupd_fin
    exact ⟨Ω', hupd_fin, .trans (.shrLoanNotAbs hstep₁) hseq_rest⟩

private theorem endHoleLoansShr {S : EnvState} {h : Hole} {u₀ : Val}
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : S.Ω.lookup h = some u₀)
    (hnoBor : ∀ ℓ' ∈ u₀.allLoansShr, ¬ S.Ω.containsBorrowShrRes ℓ') :
    ∃ Ω', S.Ω.update h u₀.stripLoansShr = some Ω' ∧ PostEndAbsSeq S (S.stepTo Ω' S.ρ) :=
  endHoleLoansShr_aux u₀.allLoansShr.length rfl hnotAbs hlook hnoBor

private theorem Val.hasNoBorrows_of_hasNoBorrowsOrBot {w : Val}
    (h : w.hasNoBorrowsOrBot = Bool.true) : w.hasNoBorrows = Bool.true := by
  induction w <;> simp_all [Val.hasNoBorrowsOrBot, Val.hasNoBorrows]

private theorem ToAbs.hasNoBorrows_of_hasNoBorrowsOrBot {w : Val} {As : List RegionAbs}
    (hno : w.hasNoBorrowsOrBot = Bool.true) (hto : ToAbs w As) :
    ∀ B ∈ As, ∀ y ∈ B.vals, y.hasNoBorrows = Bool.true := by
  induction hto with
  | empty _ => intro _ hB; nomatch hB
  | plain _ _ _ =>
    intro B hB y hy
    rcases List.mem_singleton.mp hB with rfl
    rcases List.mem_singleton.mp hy with rfl
    exact Val.hasNoBorrows_of_hasNoBorrowsOrBot hno
  | sumLeft _ ih | sumRight _ ih => exact ih hno
  | pair _ _ _ ih_l ih_r =>
    simp only [Val.hasNoBorrowsOrBot, Bool.and_eq_true] at hno
    intro B hB
    rcases List.mem_append.mp hB with hB_l | hB_r
    · exact ih_l hno.1 B hB_l
    · exact ih_r hno.2 B hB_r
  | sharedBorrow _ _ _ _ | mutBorrow _ _ _ _ _ _ _ _ =>
    simp [Val.hasNoBorrowsOrBot] at hno
  | sharedLoan _ _ _ _ =>
    intro B hB y hy
    rcases List.mem_singleton.mp hB with rfl
    rcases List.mem_singleton.mp hy with rfl
    exact Val.hasNoBorrows_of_hasNoBorrowsOrBot hno
  | mutLoan _ _ _ _ =>
    intro B hB y hy
    rcases List.mem_singleton.mp hB with rfl
    rcases List.mem_singleton.mp hy with rfl
    rfl

private theorem Val.hasNoBorrowsOrBot_and_hasNoLoansOrBorrows_of_isPlainVal {u : Val}
    (h : u.isPlainVal = Bool.true) :
    u.hasNoBorrowsOrBot = Bool.true ∧ u.hasNoLoansOrBorrows = Bool.true := by
  induction u <;> simp_all [Val.isPlainVal, Val.hasNoBorrowsOrBot, Val.hasNoLoansOrBorrows]

private theorem absId_mem_of_replaceAt {As : List RegionAbs} {A A₁ : RegionAbs}
    (hId : A₁.absId = A.absId) (hm : A ∈ As) {id : AbsId}
    (hid : id ∈ (As.map (fun B => if B.absId == A.absId then A₁ else B)).map RegionAbs.absId) :
    id ∈ As.map RegionAbs.absId := by
  simp only [List.map_map, List.mem_map, Function.comp_apply] at hid ⊢
  obtain ⟨C, hC, rfl⟩ := hid
  by_cases h : C.absId == A.absId
  · simp only [h, ite_true, hId]; exact ⟨A, hm, rfl⟩
  · simp only [h]; exact ⟨C, hC, rfl⟩

private theorem Val.activeLoansMut_eq_nil_of_nlb {w : Val}
    (h : w.hasNoLoansOrBorrows = Bool.true) :
    w.activeLoansMut = [] ∧ w.activeLoansMutTyped = [] := by
  induction w with
  | lit _ | bot _ | sym _ _ | ignored _ => exact ⟨rfl, rfl⟩
  | left a _ ih | right a _ ih => exact ih h
  | pair a b iha ihb =>
    simp only [Val.hasNoLoansOrBorrows, Bool.and_eq_true] at h
    simp [Val.activeLoansMut, Val.activeLoansMutTyped,
      (iha h.1).1, (iha h.1).2, (ihb h.2).1, (ihb h.2).2]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ =>
    simp [Val.hasNoLoansOrBorrows] at h

private theorem Val.activeLoansMut_stripLoansShr (w : Val) :
    w.stripLoansShr.activeLoansMut = w.activeLoansMut ∧
    w.stripLoansShr.activeLoansMutTyped = w.activeLoansMutTyped := by
  induction w <;> simp_all [Val.stripLoansShr, Val.activeLoansMut, Val.activeLoansMutTyped]

private theorem reconstructBorrowedVal_of_stripLoansShr_plain {w : Val}
    (hp : w.stripLoansShr.isPlainVal = Bool.true)
    (e_u : HLLC.Expr) (table : List ((Loan × HLLC.Ty) × Var)) :
    reconstructBorrowedVal w e_u table = e_u := by
  induction w generalizing e_u with
  | lit _ | sym _ _ => rfl
  | loanShr _ v ih => exact ih hp e_u
  | left v _ _ | right v _ _ =>
    have hnb := (Val.hasNoBorrowsOrBot_and_hasNoLoansOrBorrows_of_isPlainVal hp).2
    have hnil : v.activeLoansMut = [] :=
      (Val.activeLoansMut_stripLoansShr v).1.symm.trans (Val.activeLoansMut_eq_nil_of_nlb hnb).1
    simp [reconstructBorrowedVal, hnil]
  | pair v₀ v₁ _ _ =>
    simp only [Val.stripLoansShr, Val.isPlainVal, Bool.and_eq_true] at hp
    have hnb₀ := (Val.hasNoBorrowsOrBot_and_hasNoLoansOrBorrows_of_isPlainVal hp.1).2
    have hnb₁ := (Val.hasNoBorrowsOrBot_and_hasNoLoansOrBorrows_of_isPlainVal hp.2).2
    have hnil₀ : v₀.activeLoansMut = [] :=
      (Val.activeLoansMut_stripLoansShr v₀).1.symm.trans (Val.activeLoansMut_eq_nil_of_nlb hnb₀).1
    have hnil₁ : v₁.activeLoansMut = [] :=
      (Val.activeLoansMut_stripLoansShr v₁).1.symm.trans (Val.activeLoansMut_eq_nil_of_nlb hnb₁).1
    simp [reconstructBorrowedVal, hnil₀, hnil₁]
  | bot _ | ignored _ | loanMut _ _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ =>
    simp [Val.stripLoansShr, Val.isPlainVal] at hp

private theorem extractBorrowsMutExprs_of_stripLoansShr_borrowMut {w w_b : Val} {ℓ_b : Loan}
    (hws : w.stripLoansShr = .borrowMut ℓ_b w_b) (hp : w_b.isPlainVal = Bool.true)
    (e_u : HLLC.Expr) :
    w.activeLoansMutTyped = [] ∧ extractBorrowsMutExprs w e_u [] = [e_u] := by
  induction w with
  | loanShr _ v ih => exact ih hws
  | borrowMut ℓ' u _ =>
    simp only [Val.stripLoansShr, Val.borrowMut.injEq] at hws
    rcases hws with ⟨rfl, rfl⟩
    have hnb := (Val.hasNoBorrowsOrBot_and_hasNoLoansOrBorrows_of_isPlainVal hp).2
    have hnil : u.activeLoansMutTyped = [] :=
      (Val.activeLoansMut_stripLoansShr u).2.symm.trans (Val.activeLoansMut_eq_nil_of_nlb hnb).2
    exact ⟨hnil, by simp [extractBorrowsMutExprs, reconstructBorrowedVal_of_stripLoansShr_plain hp]⟩
  | lit _ | bot _ | sym _ _ | ignored _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | left _ _ _ | right _ _ _ | pair _ _ _ _ =>
    simp [Val.stripLoansShr] at hws
private theorem ToAbsEnv.locate_mem {Ω : State} {ρ_s : HLLCEnv}
    {e_u : HLLC.Expr} {v : Val} {As : List RegionAbs} {ρ_r ρ_out : HLLCEnv} {idx : Nat}
    {A : RegionAbs} {Ω_base Ω'_r : State}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hto : ToAbsEnv e_u v As ρ_r idx ρ_out)
    {hv : HLLC.Val} (he_u : e_u = .val hv)
    (hev : EvalValWithPrev Ω ρ_s v (some hv) (some hv))
    (hmemA : A ∈ As)
    (hrel : ReleaseAbsValsHLLC Ω_base (A.vals.map Val.stripLoansShr) Ω'_r pairs shrPairs)
    (henv : v.isEnvVal = Bool.true) :
    ∃ (vh : ValHole) (u₀ : Val),
      v.lookup vh = some u₀ ∧
      u₀.allLoansShr = A.vals.flatMap Val.allLoansShr ∧
      ∀ v₁, v.update vh u₀.stripLoansShr = some v₁ →
        (Ω'_r = Ω_base ∧ pairs = [] ∧ shrPairs = [] ∧
          ∀ ρ_l, ∃ ρ_l_out,
            ToAbsEnv (.val hv) v₁ (As.filter (fun B => B.absId != A.absId)) ρ_l idx ρ_l_out ∧
            ∀ B ∈ As, B.absId ≠ A.absId →
              ρ_l_out.lookup? (backVar B.absId) = ρ_out.lookup? (backVar B.absId)) ∨
        (∃ A₁ : RegionAbs,
          A₁.absId = A.absId ∧
          ReleaseAbsValsHLLC Ω_base A₁.vals Ω'_r pairs shrPairs ∧
          ∀ ρ_l, ∃ ρ_l_out,
            ToAbsEnv (.val hv) v₁ (As.map (fun B => if B.absId == A.absId then A₁ else B)) ρ_l idx ρ_l_out ∧
            (∀ B ∈ As, B.absId ≠ A.absId →
              ρ_l_out.lookup? (backVar B.absId) = ρ_out.lookup? (backVar B.absId)) ∧
            (pairs = [] ∨ ρ_l_out.lookup? (backVar A.absId) = ρ_out.lookup? (backVar A.absId))) := by
  induction hto generalizing hv with
  | empty _ => nomatch hmemA
  | plain absId regions hp =>
    rcases List.mem_singleton.mp hmemA with rfl
    have hnil : ∀ u : Val, u.isPlainVal = Bool.true → u.allLoansShr = [] := by
      intro u hu; induction u <;> simp_all [Val.isPlainVal, Val.allLoansShr]
    have hst : (h_v : Val) → h_v.isPlainVal = Bool.true → h_v.stripLoansShr = h_v :=
      fun _ hu => Val.stripLoansShr_eq_self_of_allLoansShr_nil (hnil _ hu)
    refine ⟨.here, _, rfl, by simp [hnil _ hp], fun v₁ hv₁ => ?_⟩
    simp only [Val.update, Option.some.injEq] at hv₁
    subst hv₁
    simp only [List.map_cons, List.map_nil] at hrel
    rw [hst _ hp] at hrel ⊢
    refine Or.inr ⟨_, rfl, hrel, fun ρ_l => ⟨_, by simpa using ToAbsEnv.plain absId regions hp, ?_, Or.inr (by simp)⟩⟩
    intro B hB hne; simp only [List.mem_singleton] at hB; subst hB; exact False.elim (hne rfl)
  | @sumLeft e_cur v₀ τ₁ As₀ ρ_cur ρ_out₀ idx₀ _ ih =>
    subst he_u
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev with
    | @left _ _ _ a? hev₀ =>
      cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
      rename_i hv₀; subst hout
      obtain ⟨vh₀, u₀, hl₀, hall₀, hkont⟩ := ih rfl hev₀ hmemA henv
      refine ⟨Hole.ValHole.prepend .left vh₀, u₀,
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl₀, hall₀, fun v₁ hv₁ => ?_⟩
      rw [Val.update_prepend] at hv₁
      rcases Option.map_eq_some_iff.mp hv₁ with ⟨v'₁, hv'₁, rfl⟩
      rcases hkont v'₁ hv'₁ with ⟨hEq, hp_eq, hs_eq, hto'⟩ | ⟨A₁, hId, hrel₁, hto₁⟩
      · refine Or.inl ⟨hEq, hp_eq, hs_eq, fun ρ_l => ?_⟩
        obtain ⟨ρ_l_out, h, hb⟩ := hto' ρ_l; exact ⟨ρ_l_out, .sumLeft h, hb⟩
      · refine Or.inr ⟨A₁, hId, hrel₁, fun ρ_l => ?_⟩
        obtain ⟨ρ_l_out, h, hb, hA⟩ := hto₁ ρ_l; exact ⟨ρ_l_out, .sumLeft h, hb, hA⟩
  | @sumRight e_cur v₀ τ₀ As₀ ρ_cur ρ_out₀ idx₀ _ ih =>
    subst he_u
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev with
    | @right _ _ _ a? hev₀ =>
      cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
      rename_i hv₀; subst hout
      obtain ⟨vh₀, u₀, hl₀, hall₀, hkont⟩ := ih rfl hev₀ hmemA henv
      refine ⟨Hole.ValHole.prepend .right vh₀, u₀,
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl₀, hall₀, fun v₁ hv₁ => ?_⟩
      rw [Val.update_prepend] at hv₁
      rcases Option.map_eq_some_iff.mp hv₁ with ⟨v'₁, hv'₁, rfl⟩
      rcases hkont v'₁ hv'₁ with ⟨hEq, hp_eq, hs_eq, hto'⟩ | ⟨A₁, hId, hrel₁, hto₁⟩
      · refine Or.inl ⟨hEq, hp_eq, hs_eq, fun ρ_l => ?_⟩
        obtain ⟨ρ_l_out, h, hb⟩ := hto' ρ_l; exact ⟨ρ_l_out, .sumRight h, hb⟩
      · refine Or.inr ⟨A₁, hId, hrel₁, fun ρ_l => ?_⟩
        obtain ⟨ρ_l_out, h, hb, hA⟩ := hto₁ ρ_l; exact ⟨ρ_l_out, .sumRight h, hb, hA⟩
  | @pair e_cur v_l v_r As_l As_r ρ_cur ρ₁_r ρ_out₀ idx₀ hl hr hdisj ih_l ih_r =>
    subst he_u
    simp only [Val.isEnvVal, Bool.and_eq_true] at henv
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev with
    | @pair _ _ _ a? b? hev₀ hev₁ =>
      cases a? <;> cases b? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
      rename_i hv₀ hv₁; subst hout
      have hl_val : ToAbsEnv (.val hv₀) v_l As_l ρ_cur (idx₀ + 2) ρ₁_r := hl
      have hr_val : ToAbsEnv (.val hv₁) v_r As_r ρ₁_r (idx₀ + 2) ρ_out₀ := hr
      rcases List.mem_append.mp hmemA with hm_l | hm_r
      · obtain ⟨vh₀, u₀, hl₀, hall₀, hkont⟩ := ih_l rfl hev₀ hm_l henv.1
        have hne_r : ∀ B ∈ As_r, B.absId ≠ A.absId := fun B hB hEq =>
          hdisj A.absId (List.mem_map_of_mem hm_l) (hEq ▸ List.mem_map_of_mem hB)
        have hfilt_r : As_r.filter (fun B => B.absId != A.absId) = As_r :=
          List.filter_eq_self.mpr fun B hB => bne_iff_ne.mpr (hne_r B hB)
        refine ⟨Hole.ValHole.prepend .fst vh₀, u₀,
          by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl₀, hall₀, fun v₁ hv_upd => ?_⟩
        rw [Val.update_prepend] at hv_upd
        rcases Option.map_eq_some_iff.mp hv_upd with ⟨v'₁, hv'₁, rfl⟩
        rcases hkont v'₁ hv'₁ with ⟨hEq, hp_eq, hs_eq, hto'⟩ | ⟨A₁, hId, hrel₁, hto₁⟩
        · refine Or.inl ⟨hEq, hp_eq, hs_eq, fun ρ_l => ?_⟩
          rw [List.filter_append, hfilt_r]
          obtain ⟨ρ_l₁, hl', hb₁⟩ := hto' ρ_l
          obtain ⟨ρ_l_out, hr', _, hnotin_r, hin_r⟩ := hr_val.reexec_closed (HLLC.Expr.substMany_val hv₁) ρ_l₁
          refine ⟨ρ_l_out, .pair hl' hr' (fun id hid => by
            obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hid
            exact hdisj B.absId (List.mem_map_of_mem (List.mem_filter.mp hB).1)), fun B hB hne => ?_⟩
          rcases List.mem_append.mp hB with hBl | hBr
          · have hnr : ∀ C ∈ As_r, C.absId ≠ B.absId := fun C hC e =>
              hdisj B.absId (List.mem_map_of_mem hBl) (e ▸ List.mem_map_of_mem hC)
            exact (hnotin_r B.absId hnr).1.trans ((hb₁ B hBl hne).trans (hnotin_r B.absId hnr).2.symm)
          · exact hin_r B hBr
        · refine Or.inr ⟨A₁, hId, hrel₁, fun ρ_l => ?_⟩
          have hmap_r : As_r.map (fun B => if B.absId == A.absId then A₁ else B) = As_r :=
            List.map_congr_left (fun B hB => by simp [beq_false_of_ne (hne_r B hB)]) |>.trans (List.map_id _)
          rw [List.map_append, hmap_r]
          obtain ⟨ρ_l₁, hl', hb₁, hA₁_b⟩ := hto₁ ρ_l
          obtain ⟨ρ_l_out, hr', _, hnotin_r, hin_r⟩ := hr_val.reexec_closed (HLLC.Expr.substMany_val hv₁) ρ_l₁
          refine ⟨ρ_l_out, .pair hl' hr' (fun id hid => hdisj id (absId_mem_of_replaceAt hId hm_l hid)),
            fun B hB hne => ?_, ?_⟩
          · rcases List.mem_append.mp hB with hBl | hBr
            · have hnr : ∀ C ∈ As_r, C.absId ≠ B.absId := fun C hC e =>
                hdisj B.absId (List.mem_map_of_mem hBl) (e ▸ List.mem_map_of_mem hC)
              exact (hnotin_r B.absId hnr).1.trans ((hb₁ B hBl hne).trans (hnotin_r B.absId hnr).2.symm)
            · exact hin_r B hBr
          · rcases hA₁_b with hp_eq | hA_eq
            · exact Or.inl hp_eq
            · exact Or.inr ((hnotin_r A.absId hne_r).1.trans (hA_eq.trans (hnotin_r A.absId hne_r).2.symm))
      · obtain ⟨vh₀, u₀, hl₀, hall₀, hkont⟩ := ih_r rfl hev₁ hm_r henv.2
        have hne_l : ∀ B ∈ As_l, B.absId ≠ A.absId := fun B hB hEq =>
          hdisj B.absId (List.mem_map_of_mem hB) (hEq ▸ List.mem_map_of_mem hm_r)
        have hfilt_l : As_l.filter (fun B => B.absId != A.absId) = As_l :=
          List.filter_eq_self.mpr fun B hB => bne_iff_ne.mpr (hne_l B hB)
        refine ⟨Hole.ValHole.prepend .snd vh₀, u₀,
          by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl₀, hall₀, fun v₁ hv_upd => ?_⟩
        rw [Val.update_prepend] at hv_upd
        rcases Option.map_eq_some_iff.mp hv_upd with ⟨v'₁, hv'₁, rfl⟩
        rcases hkont v'₁ hv'₁ with ⟨hEq, hp_eq, hs_eq, hto'⟩ | ⟨A₁, hId, hrel₁, hto₁⟩
        · refine Or.inl ⟨hEq, hp_eq, hs_eq, fun ρ_l => ?_⟩
          rw [List.filter_append, hfilt_l]
          obtain ⟨ρ_l₁, hl', _, _, hin_l⟩ := hl_val.reexec_closed (HLLC.Expr.substMany_val hv₀) ρ_l
          obtain ⟨ρ_l_out, hr', hb_r⟩ := hto' ρ_l₁
          have hdisj' : ∀ id ∈ As_l.map RegionAbs.absId,
              id ∉ (As_r.filter (fun B => B.absId != A.absId)).map RegionAbs.absId :=
            fun id hid hid_r => by
              obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hid_r
              exact hdisj B.absId hid (List.mem_map_of_mem (List.mem_filter.mp hB).1)
          refine ⟨ρ_l_out, .pair hl' hr' hdisj', fun B hB hne => ?_⟩
          rcases List.mem_append.mp hB with hBl | hBr
          · have hnr' : ∀ C ∈ As_r.filter (fun D => D.absId != A.absId), C.absId ≠ B.absId := fun C hC e =>
              hdisj' B.absId (List.mem_map_of_mem hBl) (e ▸ List.mem_map_of_mem hC)
            have hnr : ∀ C ∈ As_r, C.absId ≠ B.absId := fun C hC e =>
              hdisj B.absId (List.mem_map_of_mem hBl) (e ▸ List.mem_map_of_mem hC)
            exact ((hr'.reexec_closed (HLLC.Expr.substMany_val hv₁) ρ_l₁).choose_spec.2.2.1 B.absId hnr').2.trans
              ((hin_l B hBl).trans
                ((hr_val.reexec_closed (HLLC.Expr.substMany_val hv₁) ρ₁_r).choose_spec.2.2.1 B.absId hnr).2.symm)
          · exact hb_r B hBr hne
        · refine Or.inr ⟨A₁, hId, hrel₁, fun ρ_l => ?_⟩
          have hmap_l : As_l.map (fun B => if B.absId == A.absId then A₁ else B) = As_l :=
            List.map_congr_left (fun B hB => by simp [beq_false_of_ne (hne_l B hB)]) |>.trans (List.map_id _)
          rw [List.map_append, hmap_l]
          obtain ⟨ρ_l₁, hl', _, _, hin_l⟩ := hl_val.reexec_closed (HLLC.Expr.substMany_val hv₀) ρ_l
          obtain ⟨ρ_l_out, hr', hb_r, hA₁_b⟩ := hto₁ ρ_l₁
          have hdisj' : ∀ id ∈ As_l.map RegionAbs.absId,
              id ∉ (As_r.map (fun B => if B.absId == A.absId then A₁ else B)).map RegionAbs.absId :=
            fun id hid hid_r => hdisj id hid (absId_mem_of_replaceAt hId hm_r hid_r)
          refine ⟨ρ_l_out, .pair hl' hr' hdisj', fun B hB hne => ?_, hA₁_b⟩
          rcases List.mem_append.mp hB with hBl | hBr
          · have hnr' : ∀ C ∈ As_r.map (fun D => if D.absId == A.absId then A₁ else D), C.absId ≠ B.absId :=
              fun C hC e => hdisj' B.absId (List.mem_map_of_mem hBl) (e ▸ List.mem_map_of_mem hC)
            have hnr : ∀ C ∈ As_r, C.absId ≠ B.absId := fun C hC e =>
              hdisj B.absId (List.mem_map_of_mem hBl) (e ▸ List.mem_map_of_mem hC)
            exact ((hr'.reexec_closed (HLLC.Expr.substMany_val hv₁) ρ_l₁).choose_spec.2.2.1 B.absId hnr').2.trans
              ((hin_l B hBl).trans
                ((hr_val.reexec_closed (HLLC.Expr.substMany_val hv₁) ρ₁_r).choose_spec.2.2.1 B.absId hnr).2.symm)
          · exact hb_r B hBr hne
  | sharedBorrow absId regions ℓ τ =>
    rcases List.mem_singleton.mp hmemA with rfl
    refine ⟨.here, .borrowShr ℓ τ, rfl, rfl, fun v₁ hv₁ => ?_⟩
    simp only [Val.update, Val.stripLoansShr, Option.some.injEq] at hv₁; subst hv₁
    refine Or.inr ⟨_, rfl, hrel, fun ρ_l => ⟨_, by simpa using ToAbsEnv.sharedBorrow absId regions ℓ τ,
      fun _ h hne => by simp only [List.mem_singleton] at h; subst h; exact False.elim (hne rfl), Or.inr (by simp)⟩⟩
  | mutLoan absId regions ℓ τ =>
    rcases List.mem_singleton.mp hmemA with rfl
    exact False.elim (hrel.not_loanMut_mem (.head []))
  | @mutBorrow e_cur ℓ w As_in absId regions τ ρ_cur idx₀ hnoBorBot hinner _ hsize hty =>
    subst he_u
    rcases List.mem_singleton.mp hmemA with rfl
    refine ⟨.here, .borrowMut ℓ w, rfl, ?_, fun v₁ hv₁ => ?_⟩
    · simpa [Val.allLoansShr] using hinner.flatMap_allLoansShr.symm
    · simp only [Val.update, Val.stripLoansShr, Option.some.injEq] at hv₁; subst hv₁
      have hnoMut_w : ∀ ℓ', w.containsLoanMut ℓ' = Bool.false := by
        intro ℓ'
        cases hc : w.containsLoanMut ℓ' with
        | false => rfl
        | true =>
          obtain ⟨B, hB, y, hy, hyc⟩ := hinner.containsLoanMut_mem hc
          rw [← Val.stripLoansShr_containsLoanMut] at hyc
          have hmem_strip : y.stripLoansShr ∈
              (Val.borrowMut ℓ (.ignored τ) :: As_in.flatMap RegionAbs.vals).map Val.stripLoansShr :=
            .tail _ (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨B, hB, hy⟩))
          rw [hrel.containsLoanMut_false hmem_strip ℓ'] at hyc; cases hyc
      have hw_plain : w.stripLoansShr.isPlainVal = Bool.true :=
        Val.isPlainVal_stripLoansShr_of_hasNoBorrowsOrBot hnoBorBot hnoMut_w
      obtain ⟨hw_nbb, hw_nlb⟩ :=
        Val.hasNoBorrowsOrBot_and_hasNoLoansOrBorrows_of_isPlainVal hw_plain
      simp only [List.map_cons, Val.stripLoansShr] at hrel
      cases hrel with
      | plain hp _ => simp [Val.hasNoLoansOrBorrows] at hp
      | @mutBorrow _ _ _ _ _ u' σ τ' _ _ hfa hfs hrest _ hty_ign _ =>
        simp only [Val.ty] at hty_ign; subst hty_ign
        have htail_nlb : ∀ z ∈ (As_in.flatMap RegionAbs.vals).map Val.stripLoansShr,
            z.hasNoLoansOrBorrows = Bool.true := by
          intro z hz
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
          obtain ⟨B, hB, hyB⟩ := List.mem_flatMap.mp hy
          have hnb : y.stripLoansShr.hasNoBorrows = Bool.true := by
            rw [Val.stripLoansShr_hasNoBorrows]
            exact hinner.hasNoBorrows_of_hasNoBorrowsOrBot hnoBorBot B hB y hyB
          exact hrest.hasNoLoansOrBorrows_of_mem_of_hasNoBorrows hz hnb
        rcases ReleaseAbsValsHLLC.eq_of_all_hasNoLoansOrBorrows hrest htail_nlb with ⟨rfl, rfl, rfl⟩
        have hloans_nil : (As_in.flatMap RegionAbs.vals).flatMap Val.activeLoansMutTyped = [] :=
          List.flatMap_eq_nil_iff.mpr fun y hy =>
            (Val.activeLoansMut_stripLoansShr y).2.symm.trans
              (Val.activeLoansMut_eq_nil_of_nlb (htail_nlb y.stripLoansShr (List.mem_map_of_mem hy))).2
        let A₁ : RegionAbs :=
          { absId := absId, regions := regions, vals := [.borrowMut ℓ (.ignored τ)] }
        have hrel₁ : ReleaseAbsValsHLLC Ω_base A₁.vals
            (Ω_base.set (.unnamed u') (.borrowMut ℓ (.sym σ τ))) [(u', σ, τ)] [] :=
          .mutBorrow hfa hfs (.nil _) rfl rfl rfl
        refine Or.inr ⟨A₁, rfl, hrel₁, fun ρ_l => ?_⟩
        have hto₁ : ToAbsEnv (.val hv) (.borrowMut ℓ w.stripLoansShr) [A₁] ρ_l idx₀ _ :=
          ToAbsEnv.mutBorrow absId regions hw_nbb (.empty hw_nlb) (by simp)
            (by simpa using hsize) (by simpa using hty)
        have hst_plain : w.stripLoansShr.stripLoansShr.isPlainVal = Bool.true := by
          have hid : ∀ u : Val, u.stripLoansShr.stripLoansShr = u.stripLoansShr := by
            intro u; induction u <;> simp_all [Val.stripLoansShr]
          rw [hid]; exact hw_plain
        refine ⟨_, by simpa using hto₁,
          fun _ h hne => by simp only [List.mem_singleton] at h; subst h; exact False.elim (hne rfl), Or.inr ?_⟩
        simp [applyToAbsMutBorrowEnv, hloans_nil, HLLC.Expr.substMany_val,
          reconstructBorrowedVal_of_stripLoansShr_plain hw_plain,
          reconstructBorrowedVal_of_stripLoansShr_plain hst_plain]
  | @sharedLoan e_cur absId regions ℓ w ρ_cur idx₀ =>
    subst he_u
    rcases List.mem_singleton.mp hmemA with rfl
    refine ⟨.here, .loanShr ℓ w, rfl, by simp [Val.allLoansShr], fun v₁ hv₁ => ?_⟩
    simp only [Val.update, Val.stripLoansShr, Option.some.injEq] at hv₁; subst hv₁
    simp only [List.map_cons, List.map_nil, Val.stripLoansShr] at hrel
    generalize hws : w.stripLoansShr = ws at hrel ⊢
    have hws_env : ws.isEnvVal = Bool.true := by
      rw [← hws, Val.stripLoansShr_isEnvVal]; exact henv
    cases hrel with
    | plain hp hrest =>
      cases hrest
      exact Or.inl ⟨rfl, rfl, rfl, fun ρ_l => ⟨ρ_l, by simpa using ToAbsEnv.empty hp,
        fun _ h hne => by simp only [List.mem_singleton] at h; subst h; exact False.elim (hne rfl)⟩⟩
    | @sharedBorrow _ _ ℓ_b τ_b _ u' _ _ hf hrest =>
      cases hrest
      let A₁ : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ_b τ_b] }
      exact Or.inr ⟨A₁, rfl, .sharedBorrow hf (.nil _), fun ρ_l =>
        ⟨_, by simpa using ToAbsEnv.sharedBorrow absId regions ℓ_b τ_b,
          fun _ h hne => by simp only [List.mem_singleton] at h; subst h; exact False.elim (hne rfl), Or.inl rfl⟩⟩
    | @mutBorrow _ _ ℓ_b w_b _ u' σ τ _ _ hfa hfs hrest hsize hty hv' =>
      cases hrest
      have hw_b_plain : w_b.isPlainVal = Bool.true :=
        Val.isPlainVal_of_isPlainOrIgnored_of_isEnvVal hv' hws_env
      obtain ⟨hw_b_nbb, hw_b_nlb⟩ :=
        Val.hasNoBorrowsOrBot_and_hasNoLoansOrBorrows_of_isPlainVal hw_b_plain
      obtain ⟨hw_loans_nil, hextr⟩ := extractBorrowsMutExprs_of_stripLoansShr_borrowMut hws hw_b_plain (.val hv)
      have hw_b_st_plain : w_b.stripLoansShr.isPlainVal = Bool.true := by
        have hst_eq : w_b.stripLoansShr = w_b := by
          have hid : ∀ u : Val, u.stripLoansShr.stripLoansShr = u.stripLoansShr := by
            intro u; induction u <;> simp_all [Val.stripLoansShr]
          have h := hid w; rw [hws] at h; simp only [Val.stripLoansShr, Val.borrowMut.injEq] at h; exact h.2
        rw [hst_eq]; exact hw_b_plain
      let A₁ : RegionAbs :=
        { absId := absId, regions := regions, vals := [.borrowMut ℓ_b (.ignored τ)] }
      have hrel₁ : ReleaseAbsValsHLLC Ω_base A₁.vals
          (Ω_base.set (.unnamed u') (.borrowMut ℓ_b (.sym σ τ))) [(u', σ, τ)] [] :=
        .mutBorrow hfa hfs (.nil _) rfl rfl rfl
      refine Or.inr ⟨A₁, rfl, hrel₁, fun ρ_l => ?_⟩
      have hto₁ : ToAbsEnv (.val hv) (.borrowMut ℓ_b w_b) [A₁] ρ_l idx₀ _ :=
        ToAbsEnv.mutBorrow absId regions hw_b_nbb (.empty hw_b_nlb) (by simp) hsize hty
      refine ⟨_, by simpa using hto₁,
        fun _ h hne => by simp only [List.mem_singleton] at h; subst h; exact False.elim (hne rfl), Or.inr ?_⟩
      simp [applyToAbsMutBorrowEnv, applyToAbsSharedLoanEnv, hw_loans_nil, HLLC.Expr.substMany_val,
        hextr, mkTupleExpr, reconstructBorrowedVal_of_stripLoansShr_plain hw_b_st_plain]

private theorem nodup_map_eq_of_mem {α β : Type _} (f : α → β) {l : List α}
    (hnodup : (l.map f).Nodup) {x y : α} (hx : x ∈ l) (hy : y ∈ l) (heq : f x = f y) :
    x = y := by
  induction l with
  | nil => nomatch hx
  | cons hd tl ih =>
    obtain ⟨hnot, hnodup'⟩ := List.nodup_cons.mp hnodup
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact False.elim (hnot (heq ▸ List.mem_map_of_mem hy'))
    · exact False.elim (hnot (heq.symm ▸ List.mem_map_of_mem hx'))
    · exact ih hnodup' hx' hy'

private theorem find?_replaceAt {As : List RegionAbs} {A A₁ : RegionAbs}
    (hnodup : (As.map RegionAbs.absId).Nodup) (hmem : A ∈ As) (hId₁ : A₁.absId = A.absId) :
    (As.map (fun B => if B.absId == A.absId then A₁ else B)).find?
      (fun B => B.absId == A₁.absId) = some A₁ := by
  induction As with
  | nil => nomatch hmem
  | cons hd tl ih =>
    obtain ⟨hnot_tl, hnodup_tl⟩ := List.nodup_cons.mp hnodup
    rcases List.mem_cons.mp hmem with rfl | hm_tl
    · simp [hId₁]
    · have hne_hd : (hd.absId == A.absId) = Bool.false :=
        beq_false_of_ne fun e => hnot_tl (e ▸ List.mem_map_of_mem hm_tl)
      have hne_hd₁ : (hd.absId == A₁.absId) = Bool.false := by rw [hId₁]; exact hne_hd
      rw [List.map_cons, List.find?_cons]
      simp only [hne_hd, Bool.false_eq_true, ↓reduceIte, hne_hd₁]
      exact ih hnodup_tl hm_tl

private theorem filter_replaceAt (As : List RegionAbs) {A A₁ : RegionAbs}
    (hId₁ : A₁.absId = A.absId) :
    (As.map (fun B => if B.absId == A.absId then A₁ else B)).filter
      (fun B => B.absId != A₁.absId) =
    As.filter (fun B => B.absId != A.absId) := by
  induction As with
  | nil => rfl
  | cons hd tl ih =>
    simp only [hId₁, beq_iff_eq] at ih ⊢
    by_cases h : hd.absId = A.absId
    · simp [h, ih, hId₁]
    · simp [h, ih]

theorem endAbsWithLoans_comm_toAbs_mem
    {S_l S'_r : EnvState} {u : Unnamed} {v : Val} {As : List RegionAbs}
    {e_src : HLLC.Expr} {ρ_out : HLLCEnv} {a : AbsId}
    (hS_l : S_l.WF)
    (hlook : S_l (.unnamed u) = some v)
    (hsrc : ToAbsSourceExpr S_l.Ω S_l.ρ u v e_src)
    (htoAbs : ToAbsEnv e_src v As (S_l.ρ.erase (anonVar u)) 0 ρ_out)
    (hnodup : (As.map RegionAbs.absId).Nodup)
    (hfresh : ∀ B ∈ As, S_l.FreshAbsId B.absId)
    (hnot_ne : ¬ ∀ B ∈ As, B.absId ≠ a)
    (hstep : IsEndAbsWithLoans a (S_l.stepTo ((S_l.Ω.erase (.unnamed u)).pushAbsList As) ρ_out) S'_r) :
    ∃ S'_l, AtMostOneEndAbsSeq S_l S'_l ∧ StateRelMEnv 0 S'_l S'_r := by
  let S_r := S_l.stepTo ((S_l.Ω.erase (.unnamed u)).pushAbsList As) ρ_out
  have hS_r : S_r.WF := (StateRelMEnv.toAbs hlook hsrc htoAbs hnodup hfresh).preserves_wf hS_l
  have hS'_r : S'_r.WF :=
    (AtMostOneEndAbsSeq.ofEndAbs hstep).toEndAbsOrLoanSeq.toReorg.preserves_wf hS_r
  have henv : v.isEnvVal = Bool.true := hS_l.wf_Ω.envIsEnvVal _ _ hlook
  have hex : ∃ B ∈ As, B.absId = a :=
    Classical.byContradiction fun hall => hnot_ne (fun B hB hEq => hall ⟨B, hB, hEq⟩)
  obtain ⟨B₀, hB₀_mem, hB₀_id⟩ := hex
  have hfreshA : S_l.Ω.FreshAbsId a := hB₀_id ▸ hfresh B₀ hB₀_mem
  cases hstep.to_canEndAbsWithLoans with
  | @mk Ω'_r A pairs shrPairs ρ'_r hA _ hrel_vals happly _ hfresh_loans =>
    have hId : A.absId = a :=
      eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == a) hA)
    subst hId
    have hmemA : A ∈ As := by
      dsimp only [S_r, EnvState.findAbs?, EnvState.stepTo] at hA
      simp only [State.findAbs?, State.pushAbsList, State.erase_abs, List.find?_append] at hA
      have hnone : S_l.Ω.abs.find? (fun B => B.absId == A.absId) = Option.none :=
        List.find?_eq_none.mpr fun C hC hEq => hfreshA ⟨C, hC, eq_of_beq hEq⟩
      rw [hnone, Option.none_or] at hA
      exact List.mem_of_find?_eq_some hA
    have hv_nbot : v.isBot = Bool.false := by
      cases htoAbs.toToAbs with
      | empty _ => nomatch hmemA
      | plain _ _ hp => cases v <;> first | rfl | cases hp
      | _ => rfl
    obtain ⟨hv_u, hρ_u, hev_u⟩ := hS_l.val_coherent (.unnamed u) v hlook hv_nbot
    have he_src : e_src = .val hv_u := hsrc.det (.bound hρ_u)
    obtain ⟨_, _, hsym_r, hnotin_r, _⟩ :=
      (he_src ▸ htoAbs).reexec_closed (HLLC.Expr.substMany_val hv_u) (S_l.ρ.erase (anonVar u))
    let As' := As.filter (fun B => B.absId != A.absId)
    let Ω_base := (S_l.Ω.erase (.unnamed u)).pushAbsList As'
    have hrem_eq : ((S_l.Ω.erase (.unnamed u)).pushAbsList As).removeAbs A.absId = Ω_base :=
      State.removeAbs_pushAbsList_eq hfreshA
    dsimp only [S_r, EnvState.stepTo] at hrel_vals happly hfresh_loans
    rw [hrem_eq] at hrel_vals happly hfresh_loans
    obtain ⟨vh, u₀, hl_vh, hall_u₀, hkont⟩ := htoAbs.locate_mem he_src hev_u hmemA hrel_vals henv
    have hnoBor_u₀ : ∀ ℓ' ∈ u₀.allLoansShr, ¬ S_l.Ω.containsBorrowShrRes ℓ' := by
      intro ℓ' hℓ'
      obtain ⟨hf_base, hf_strip⟩ := hfresh_loans ℓ' (hall_u₀ ▸ hℓ')
      rintro (⟨id', z, hget, hcon⟩ | ⟨B, hB, hcon⟩)
      · by_cases hid : id' = .unnamed u
        · subst hid; change S_l.Ω (.unnamed u) = some v at hlook
          rw [hlook] at hget; injection hget with hz; subst hz
          obtain ⟨B, hB, y, hy, hyc⟩ := htoAbs.toToAbs.containsBorrowShrRes_mem hcon
          by_cases hBA : B.absId = A.absId
          · have hB_eq : B = A := nodup_map_eq_of_mem RegionAbs.absId hnodup hB hmemA hBA
            subst hB_eq
            have hc_st : y.stripLoansShr.containsLoan ℓ' = Bool.true :=
              Val.containsLoan_of_containsBorrowShrRes
                (by rwa [Val.stripLoansShr_containsBorrowShrRes])
            rw [hf_strip y.stripLoansShr (List.mem_map_of_mem hy)] at hc_st; cases hc_st
          · have hB_in : B ∈ Ω_base.abs :=
              List.mem_append_right _ (List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr hBA⟩)
            exact hf_base (Or.inr ⟨B, hB_in,
              List.any_eq_true.mpr ⟨y, hy, Val.containsLoan_of_containsBorrowShrRes hyc⟩⟩)
        · have hg_base : Ω_base id' = some z := by
            simp only [Ω_base, State.pushAbsList_apply, State.erase_ne S_l.Ω hid]; exact hget
          exact hf_base (Or.inl ⟨id', z, hg_base, Val.containsLoan_of_containsBorrowShrRes hcon⟩)
      · obtain ⟨y, hy, hyc⟩ := List.any_eq_true.mp hcon
        exact hf_base (Or.inr ⟨B, List.mem_append_left As' hB,
          List.any_eq_true.mpr ⟨y, hy, Val.containsLoan_of_containsBorrowShrRes hyc⟩⟩)
    have hlook_root : S_l.Ω.lookup (.id (.unnamed u)) = some v := hlook
    have hlook_full : S_l.Ω.lookup ((Hole.id (.unnamed u)).append vh) = some u₀ := by
      rw [State.lookup_append hlook_root]; exact hl_vh
    have hnotAbs_full : ((Hole.id (.unnamed u)).append vh).insideAbs = Bool.false := by
      rw [Hole.insideAbs_append]; rfl
    obtain ⟨Ω_l₁, hupd_full, hseq⟩ := endHoleLoansShr (S := S_l) hnotAbs_full hlook_full hnoBor_u₀
    obtain ⟨v₁, hv₁_upd, hupd_root⟩ := State.update_append_inv hlook_root vh hupd_full
    simp only [State.update, Option.some.injEq] at hupd_root; subst hupd_root
    let Ω_s := S_l.Ω.set (.unnamed u) v₁
    let S_s := S_l.stepTo Ω_s S_l.ρ
    have hS_s : S_s.WF := ReorgEnv.preserves_wf hS_l hseq.toReorg
    have herase_s : Ω_s.erase (.unnamed u) = S_l.Ω.erase (.unnamed u) :=
      State.erase_set_self S_l.Ω (.unnamed u) v₁
    have hlook_s : S_s (.unnamed u) = some v₁ := State.set_self _ _ _
    have hsym_out : ∀ σ, ρ_out.lookup? (symVar σ) = S_l.ρ.lookup? (symVar σ) :=
      fun σ => (hsym_r σ).2.trans (by simp [(anonVar_ne_symVar u σ).symm])
    have hnotin_out : ∀ b, (∀ B ∈ As, B.absId ≠ b) → ρ_out.lookup? (backVar b) = S_l.ρ.lookup? (backVar b) :=
      fun b hb => (hnotin_r b hb).2.trans (by simp [(anonVar_ne_backVar u b).symm])
    have hne_base_A : ∀ B ∈ Ω_base.abs, B.absId ≠ A.absId := fun B hB hEq => by
      rcases List.mem_append.mp hB with hBl | hBr
      · exact hfreshA ⟨B, hBl, hEq⟩
      · exact bne_iff_ne.mp (List.mem_filter.mp hBr).2 hEq
    have hback_r_base : ∀ B ∈ Ω_base.abs, ρ'_r.lookup? (backVar B.absId) = ρ_out.lookup? (backVar B.absId) := by
      intro B hB; cases happly with | mk _ hshr =>
        rw [hshr.lookup?_backVar, lookup?_backVar_bindReleaseTupleEnv]
        simp [mt backVar_inj.mp (hne_base_A B hB)]
    rcases hkont v₁ hv₁_upd with ⟨rfl, rfl, rfl, hto'⟩ | ⟨A₁, hId₁, hrel₁, hto₁⟩
    · obtain ⟨ρ_l_out, hto_l, hb_l⟩ := hto' (S_l.ρ.erase (anonVar u))
      obtain ⟨_, _, hsym_l, hnotin_l, _⟩ :=
        hto_l.reexec_closed (HLLC.Expr.substMany_val hv_u) (S_l.ρ.erase (anonVar u))
      have hfresh' : ∀ B ∈ As', S_s.FreshAbsId B.absId := fun B hB => hfresh B (List.mem_filter.mp hB).1
      have hstep_to : StateRelMEnv 0 S_s (S_s.stepTo Ω_base ρ_l_out) := by
        have h := StateRelMEnv.toAbs (S_l := S_s) hlook_s (.bound hρ_u) hto_l hto_l.nodup_absId hfresh'
        dsimp only [S_s, EnvState.stepTo] at h; rwa [herase_s] at h
      refine ⟨S_s, .post hseq, hstep_to.trans₀ (StateRelMEnv.of_wf_sym_abs rfl
        (hstep_to.preserves_wf hS_s) hS'_r (fun σ _ => ?_) (fun B hB f₀ f₁ hf₀ hf₁ => ?_))⟩
      · cases happly with | mk _ hshr =>
        cases hshr
        dsimp [S_r, S_s, EnvState.stepTo, bindReleaseTupleEnv]
        exact (hsym_l σ).2.trans (by simp [(anonVar_ne_symVar u σ).symm, symVar_ne_backVar σ A.absId, hsym_out σ])
      · have hEq_b : ρ_l_out.lookup? (backVar B.absId) = ρ'_r.lookup? (backVar B.absId) := by
          rw [hback_r_base B hB]
          rcases List.mem_append.mp hB with hBl | hBr
          · exact (hnotin_l B.absId fun C hC e => hfresh' C hC ⟨B, hBl, e.symm⟩).2.trans
              ((by simp [(anonVar_ne_backVar u B.absId).symm] : (S_l.ρ.erase (anonVar u)).lookup? (backVar B.absId) = _).trans
                (hnotin_out B.absId fun C hC e => hfresh C hC ⟨B, hBl, e.symm⟩).symm)
          · obtain ⟨hB_As, hB_ne⟩ := List.mem_filter.mp hBr
            exact hb_l B hB_As (bne_iff_ne.mp hB_ne)
        dsimp [S_r, S_s, EnvState.stepTo] at hf₀ hf₁; rw [hEq_b, hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _
    · let As₁ := As.map (fun B => if B.absId == A.absId then A₁ else B)
      obtain ⟨ρ₁_out, hto_m, hb_m, hA_back⟩ := hto₁ (S_l.ρ.erase (anonVar u))
      obtain ⟨_, _, hsym_m, hnotin_m, _⟩ :=
        hto_m.reexec_closed (HLLC.Expr.substMany_val hv_u) (S_l.ρ.erase (anonVar u))
      have hmap_ids : As₁.map RegionAbs.absId = As.map RegionAbs.absId := by
        simp only [As₁, List.map_map]
        congr 1; funext B; simp only [Function.comp_apply]
        by_cases h : B.absId == A.absId
        · simp [hId₁, eq_of_beq h]
        · simp [h]
      have hfresh₁ : ∀ B ∈ As₁, S_s.FreshAbsId B.absId := by
        intro B hB
        have hid_mem : B.absId ∈ As.map RegionAbs.absId := hmap_ids ▸ List.mem_map_of_mem hB
        obtain ⟨C, hC, hCid⟩ := List.mem_map.mp hid_mem
        exact hCid ▸ hfresh C hC
      have hA₁_mem : A₁ ∈ As₁ := List.mem_map.mpr ⟨A, hmemA, by simp⟩
      have hnot_ne₁ : ¬ ∀ B ∈ As₁, B.absId ≠ A₁.absId := fun hall => hall A₁ hA₁_mem rfl
      have hfind_As₁ : As₁.find? (fun B => B.absId == A₁.absId) = some A₁ :=
        find?_replaceAt hnodup hmemA hId₁
      have hfind₁ : ((Ω_s.erase (.unnamed u)).pushAbsList As₁).findAbs? A₁.absId = some A₁ := by
        rw [herase_s]
        simp only [State.findAbs?, State.pushAbsList, State.erase_abs, List.find?_append]
        have hnone : S_l.Ω.abs.find? (fun B => B.absId == A₁.absId) = Option.none :=
          List.find?_eq_none.mpr fun C hC hEq => hfreshA ⟨C, hC, (eq_of_beq hEq).trans hId₁⟩
        rw [hnone, Option.none_or]; exact hfind_As₁
      have hfilt_As₁ : As₁.filter (fun B => B.absId != A₁.absId) = As' :=
        filter_replaceAt As hId₁
      have hrem₁ : ((Ω_s.erase (.unnamed u)).pushAbsList As₁).removeAbs A₁.absId = Ω_base := by
        rw [herase_s, State.removeAbs_pushAbsList_eq (hId₁ ▸ hfreshA), hfilt_As₁]
      let S_r₁ := S_s.stepTo ((Ω_s.erase (.unnamed u)).pushAbsList As₁) ρ₁_out
      have hS_r₁ : S_r₁.WF :=
        (StateRelMEnv.toAbs (S_l := S_s) hlook_s (.bound hρ_u) hto_m (hmap_ids ▸ hnodup) hfresh₁).preserves_wf hS_s
      obtain ⟨ρ'_r₁, happly₁⟩ := ApplyReleaseAbsValsEnv.exists_of_wf hS_r₁ hfind₁ (hrem₁ ▸ hrel₁)
      have hrel_to := endAbstraction_comm_toAbs_mem hS_s hlook_s (.bound hρ_u) hto_m (hmap_ids ▸ hnodup)
        hfresh₁ hnot_ne₁ hfind₁ (hrem₁ ▸ hrel₁) happly₁
      have hS'_r₁ : (S_r₁.stepTo Ω'_r ρ'_r₁).WF := hrel_to.preserves_wf hS_s
      have hsym₁_eq : ∀ σ, ρ₁_out.lookup? (symVar σ) = ρ_out.lookup? (symVar σ) := fun σ => by
        rw [(hsym_m σ).2, hsym_out σ]; simp [(anonVar_ne_symVar u σ).symm]
      have hb₁_eq : ∀ b, b ≠ A.absId → ρ₁_out.lookup? (backVar b) = ρ_out.lookup? (backVar b) := by
        intro b hne
        by_cases hexC : ∃ C ∈ As, C.absId = b
        · obtain ⟨C, hC, rfl⟩ := hexC; exact hb_m C hC hne
        · have hnotC : ∀ C ∈ As, C.absId ≠ b := fun C hC e => hexC ⟨C, hC, e⟩
          have hnotC₁ : ∀ C ∈ As₁, C.absId ≠ b := fun C hC e => by
            have hm : b ∈ As.map RegionAbs.absId := e ▸ hmap_ids ▸ List.mem_map_of_mem hC
            obtain ⟨D, hD, hDe⟩ := List.mem_map.mp hm; exact hnotC D hD hDe
          rw [(hnotin_m b hnotC₁).2, hnotin_out b hnotC]; simp [(anonVar_ne_backVar u b).symm]
      refine ⟨S_s, .post hseq, hrel_to.trans₀ (StateRelMEnv.of_wf_sym_abs rfl hS'_r₁ hS'_r
        (fun σ _ => ?_) (fun B hB f₀ f₁ hf₀ hf₁ => ?_))⟩
      · dsimp [S_r₁, S_r, S_s, EnvState.stepTo]
        rcases hA_back with rfl | hA_eq
        · cases happly₁ with | mk _ hshr₁ =>
          cases happly with | mk _ hshr =>
            dsimp only [S_r₁, EnvState.stepTo] at hshr₁
            rw [hshr₁.lookup?_symVar, hshr.lookup?_symVar]
            dsimp [bindReleaseTupleEnv]
            simp [hId₁, symVar_ne_backVar, hsym₁_eq σ]
        · obtain ⟨x₀, b₀, hA_ρ⟩ := hS_r.abs_bound A (List.mem_of_find?_eq_some hA)
          have ha₁' : ApplyReleaseAbsValsEnv Ω_base A.absId ρ₁_out pairs shrPairs ρ'_r₁ := by
            dsimp only [S_r₁, EnvState.stepTo] at happly₁; rwa [hrem₁, hId₁] at happly₁
          obtain ⟨_, hsym_eq⟩ := ha₁'.sym_back_eq_of_backVar_eq₂ happly ⟨x₀, b₀, hA_eq.trans hA_ρ, hA_ρ⟩
          rcases hsym_eq σ with ⟨_, h₁₂⟩ | ⟨_, h₁, h₂⟩
          · exact h₁₂
          · exact h₁.trans ((hsym₁_eq σ).trans h₂.symm)
      · have hB_base : B ∈ Ω_base.abs := hrel_vals.abs_eq ▸ hB
        have hEq_b : ρ'_r₁.lookup? (backVar B.absId) = ρ'_r.lookup? (backVar B.absId) := by
          rw [hback_r_base B hB_base, ← hb₁_eq B.absId (hne_base_A B hB_base)]
          cases happly₁ with | mk _ hshr₁ =>
            dsimp only [S_r₁, EnvState.stepTo] at hshr₁
            rw [hshr₁.lookup?_backVar, lookup?_backVar_bindReleaseTupleEnv]
            simp [hId₁, mt backVar_inj.mp (hne_base_A B hB_base)]
        dsimp [S_r₁, S_r, S_s, EnvState.stepTo] at hf₀ hf₁; rw [hEq_b, hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _

/-! ## Step 8a: `IsEndAbsWithLoans` Commutation (Unchanged / Rewritten `a`) -/

/-- Side-condition on `a` ensuring that `S.stripAbs a` is reachable by a `ReorgEnv .llbcPlus` sequence. -/
def State.StripAbsExtra (a : AbsId) (Ω : State) : Prop :=
  ∀ A, Ω.findAbs? a = some A →
    (A.vals.flatMap Val.allLoansShr).Nodup ∧
    ∀ ℓ ∈ A.vals.flatMap Val.allLoansShr,
      (Ω.removeAbs a).FreshLoan ℓ ∧
      ∀ w ∈ A.vals.map Val.stripLoansShr, w.containsLoan ℓ = Bool.false

theorem IsEndAbsWithLoans.stripAbs_extra {a : AbsId} {S S' : EnvState}
    (h : IsEndAbsWithLoans a S S') : S.Ω.StripAbsExtra a := by
  intro A hA
  cases h.to_canEndAbsWithLoans with
  | mk hA₀ _ _ _ hnodup hfresh =>
    dsimp only [EnvState.findAbs?] at hA₀
    rw [hA] at hA₀; injection hA₀ with hEq; subst hEq; exact ⟨hnodup, hfresh⟩

theorem State.StripAbsExtra.of_unchanged {a : AbsId} {S_l S_r S'_r : EnvState}
    (hstep : IsEndAbsWithLoans a S_r S'_r)
    (hfind_eq : S_r.Ω.findAbs? a = S_l.Ω.findAbs? a)
    (hf_back : ∀ A, S_l.Ω.findAbs? a = some A → ∀ ℓ ∈ A.vals.flatMap Val.allLoansShr,
      (S_r.Ω.removeAbs a).FreshLoan ℓ → (S_l.Ω.removeAbs a).FreshLoan ℓ) :
    S_l.Ω.StripAbsExtra a := fun A hA_l => by
  obtain ⟨hnodup, hfresh⟩ := hstep.stripAbs_extra A (hfind_eq.trans hA_l)
  exact ⟨hnodup, fun ℓ hℓ => ⟨hf_back A hA_l ℓ hℓ (hfresh ℓ hℓ).1, (hfresh ℓ hℓ).2⟩⟩

theorem EnvState.WF.stripAbs_of_extra {a : AbsId} {S : EnvState}
    (hS : S.WF) (hextra : S.Ω.StripAbsExtra a) : (S.stripAbs a).WF :=
  (EnvState.stripAbs_reorg_of_extra hS.wf_Ω.allUniqueAbs hextra).preserves_wf hS

theorem IsEndAbsWithLoans.stripAbs_step {a : AbsId} {S S' : EnvState}
    (h : IsEndAbsWithLoans a S S') :
    ∃ (Ω' : State) (A : RegionAbs) (pairs : List (Unnamed × SymId × Ty))
      (shrPairs : List (Unnamed × Loan × Ty)) (ρ' : HLLCEnv),
      S' = S.stepTo Ω' ρ' ∧
      (S.stripAbs a).findAbs? A.absId = some A ∧
      ReleaseAbsValsHLLC ((S.stripAbs a).Ω.removeAbs A.absId) A.vals Ω' pairs shrPairs ∧
      ApplyReleaseAbsValsEnv ((S.stripAbs a).Ω.removeAbs A.absId) A.absId (S.stripAbs a).ρ pairs shrPairs ρ' ∧
      (S.stripAbs a).UniqueAbsAt A.absId ∧ A.absId = a := by
  cases h.to_canEndAbsWithLoans.to_isEndAbstractionAt_stripAbs with
  | step hA hrel happly huniq hId =>
    exact ⟨_, _, _, _, _, rfl, hA, hrel, happly, huniq, hId⟩

theorem lift_isEndAbsWithLoans_unchanged {a : AbsId} {S_l S_r S'_l S'_r : EnvState}
    (hstep : IsEndAbsWithLoans a S_r S'_r)
    (hs_l : IsEndAbstractionAt a (S_l.stripAbs a) S'_l)
    (hfind_eq : S_r.Ω.findAbs? a = S_l.Ω.findAbs? a)
    (hf_back : ∀ A, S_l.Ω.findAbs? a = some A → ∀ ℓ ∈ A.vals.flatMap Val.allLoansShr,
      (S_r.Ω.removeAbs a).FreshLoan ℓ → (S_l.Ω.removeAbs a).FreshLoan ℓ) :
    IsEndAbsWithLoans a S_l S'_l :=
  isEndAbsWithLoans_of_stripAbs hs_l (State.StripAbsExtra.of_unchanged hstep hfind_eq hf_back)

theorem State.FreshLoan.of_set_none_local {Ω : State} {id : Ident} {w : Val} {ℓ : Loan}
    (hnone : Ω id = Option.none) (hf : (Ω.set id w).FreshLoan ℓ) :
    Ω.FreshLoan ℓ ∧ w.containsLoan ℓ = Bool.false := by
  refine ⟨?_, ?_⟩
  · rintro (⟨id', z, hget, hc⟩ | hB)
    · have hne : id' ≠ id := fun e => by rw [e, hnone] at hget; cases hget
      exact hf (Or.inl ⟨id', z, by rw [State.set_ne _ _ hne, hget], hc⟩)
    · exact hf (Or.inr hB)
  · cases hc : w.containsLoan ℓ with
    | false => rfl
    | true => exact False.elim (hf (Or.inl ⟨id, w, State.set_self _ _ _, hc⟩))

theorem State.FreshLoan.of_update_removeAbs_ne {Ω_l Ω₁ : State} {a : AbsId}
    {h : Hole} {u w : Val} {ℓ : Loan}
    (hlook : Ω_l.lookup h = some u)
    (hupd : Ω_l.update h w = some Ω₁)
    (huniq : h.UniqueAbsIn Ω_l)
    (hne : h.root.absId? ≠ some a)
    (hu : u.containsLoan ℓ = Bool.false)
    (hf : (Ω₁.removeAbs a).FreshLoan ℓ) :
    (Ω_l.removeAbs a).FreshLoan ℓ := by
  have hlook_rem : (Ω_l.removeAbs a).lookup h = some u := by
    rw [State.lookup_removeAbs_ne_root Ω_l hne, hlook]
  have hupd_rem : (Ω_l.removeAbs a).update h w = some (Ω₁.removeAbs a) :=
    State.update_removeAbs_ne_root hne hupd
  have hinv : (Ω₁.removeAbs a).update h u = some (Ω_l.removeAbs a) :=
    (State.update_idem hupd_rem _).trans
      (State.update_self_of_lookup_uniqueAbsIn (huniq.removeAbs a) hlook_rem)
  exact State.FreshLoan.of_update hf hinv hu

theorem Hole.UniqueAbsIn.stripAbs_ne {Ω : State} {a : AbsId} {h : Hole}
    (hne : h.root.absId? ≠ some a) (huniq : h.UniqueAbsIn Ω) :
    h.UniqueAbsIn (Ω.stripAbs a) :=
  Hole.stripLoansShr_of_ne hne ▸ (Hole.uniqueAbsIn_stripAbs Ω a h).mpr huniq

theorem mem_flatMap_allLoansShr_of_lookup {Ω : State} {a : AbsId} {A : RegionAbs}
    {h : Hole} {ℓ : Loan} {v : Val}
    (hA : Ω.findAbs? a = some A)
    (heq : h.root.absId? = some a)
    (hlook : Ω.lookup h = some (.loanShr ℓ v)) :
    ℓ ∈ A.vals.flatMap Val.allLoansShr := by
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  cases hr : h.root with
  | id i => rw [hr] at heq; simp [HoleRoot.absId?] at heq
  | abs absId idx =>
    rw [hr] at heq h_eq; simp only [HoleRoot.absId?, Option.some.injEq] at heq
    rw [heq, Hole.ofRoot] at h_eq; rw [h_eq] at hlook
    cases hlook₀ : Ω.lookup (.abs a idx) with
    | none => rw [State.lookup_append_none hlook₀] at hlook; cases hlook
    | some w =>
      rw [State.lookup_append hlook₀] at hlook
      simp only [State.lookup, hA] at hlook₀
      exact List.mem_flatMap.mpr ⟨w, List.mem_of_getElem? hlook₀,
        Val.mem_allLoansShr_iff.mpr (Val.containsLoanShr_of_lookup hlook (by simp [Val.containsLoanShr]))⟩

theorem findSharedLoanVal?_stripAbs_of_extra {a : AbsId} {Ω : State}
    (hΩ : Ω.WF) (hu : Ω.UniqueLoanShr) (hextra : Ω.StripAbsExtra a)
    {ℓ : Loan} (hbor : Ω.containsBorrowShrRes ℓ) :
    (Ω.stripAbs a).findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ := by
  cases hA : Ω.findAbs? a with
  | none => rw [State.stripAbs_eq_self_of_findAbs?_none hA]
  | some A =>
    have hA_id : A.absId = a := (State.mem_abs_of_findAbs? hA).2
    have huniq : Ω.UniqueAbsAt a := hΩ.allUniqueAbs.uniqueAbsAt a
    have hnot_mem : ℓ ∉ A.vals.flatMap Val.allLoansShr := fun hℓ => by
      obtain ⟨hf_rem, hf_strip⟩ := (hextra A hA).2 ℓ hℓ
      rcases hbor with ⟨id, z, hg, hc⟩ | ⟨B, hB, hcb⟩
      · exact hf_rem (Or.inl ⟨id, z, hg, Val.containsBorrowShrRes_imp_containsLoan hc⟩)
      · by_cases hBa : B.absId = a
        · rw [eq_of_findAbs?_local huniq hA B hB hBa] at hcb
          obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hcb
          have hc' := Val.containsBorrowShrRes_imp_containsLoan
            ((Val.stripLoansShr_containsBorrowShrRes z ℓ).trans hzc)
          rw [hf_strip z.stripLoansShr (List.mem_map_of_mem hz)] at hc'; cases hc'
        · exact hf_rem (Or.inr ⟨B, List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr hBa⟩,
            by obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hcb
               exact List.any_eq_true.mpr ⟨z, hz, Val.containsBorrowShrRes_imp_containsLoan hzc⟩⟩)
    rw [State.stripAbs_eq_updateAbsVals hA huniq, ← hA_id]
    refine findSharedLoanVal?_updateAbsVals hu (hA_id.symm ▸ hA) (hA_id.symm ▸ huniq) ?_ (fun w => ?_)
    · have hz : listSumCnt (Val.countLoanShr ℓ) (A.vals.map Val.stripLoansShr) = 0 :=
        list_sum_eq_zero_iff.mpr fun _ hm => by
          obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hm
          obtain ⟨z, _, rfl⟩ := List.mem_map.mp hz'
          exact Val.countLoanShr_eq_zero_of_containsLoanShr_false (Val.stripLoansShr_containsLoanShr z ℓ)
      omega
    · refine ⟨fun ⟨z', hz', hfz⟩ => ?_, fun ⟨z, hz, hfz⟩ => ?_⟩
      · obtain ⟨z, _, rfl⟩ := List.mem_map.mp hz'
        rw [Val.findSharedLoan?_eq_none_iff.mpr (Val.countLoanShr_eq_zero_of_containsLoanShr_false
          (Val.stripLoansShr_containsLoanShr z ℓ))] at hfz; cases hfz
      · have hc_f : z.containsLoanShr ℓ = Bool.false :=
          Bool.eq_false_iff.mpr fun hc_t => hnot_mem (List.mem_flatMap.mpr ⟨z, hz, Val.mem_allLoansShr_iff.mpr hc_t⟩)
        rw [Val.findSharedLoan?_eq_none_iff.mpr (Val.countLoanShr_eq_zero_of_containsLoanShr_false hc_f)] at hfz
        cases hfz

theorem EvalVal.stripAbs_of_extra {a : AbsId} {Ω : State} {ρ : HLLCEnv} {v : Val} {hv? : Option HLLC.Val}
    (hΩ : Ω.WF) (hu : Ω.UniqueLoanShr) (hextra : Ω.StripAbsExtra a)
    (heval : EvalVal Ω ρ v hv?)
    (hbor : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → Ω.containsBorrowShrRes ℓ) :
    EvalVal (Ω.stripAbs a) ρ v hv? := by
  induction heval with
  | lit l => exact .lit l
  | sym σ τ => exact .sym σ τ
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ
  | pair _ _ ih₀ ih₁ =>
    exact .pair (ih₀ fun ℓ h => hbor ℓ (by simp [Val.containsBorrowShrRes, h]))
      (ih₁ fun ℓ h => hbor ℓ (by simp [Val.containsBorrowShrRes, h]))
  | left τ _ ih => exact .left τ (ih fun ℓ h => hbor ℓ (by simpa [Val.containsBorrowShrRes] using h))
  | right τ _ ih => exact .right τ (ih fun ℓ h => hbor ℓ (by simpa [Val.containsBorrowShrRes] using h))
  | borrowMut ℓ _ ih => exact .borrowMut ℓ (ih fun ℓ' h => hbor ℓ' (by simpa [Val.containsBorrowShrRes] using h))
  | loanShr ℓ _ ih => exact .loanShr ℓ (ih fun ℓ' h => hbor ℓ' (by simpa [Val.containsBorrowShrRes] using h))
  | borrowShr τ hf _ ih =>
    exact .borrowShr τ ((findSharedLoanVal?_stripAbs_of_extra hΩ hu hextra (hbor _ (by simp [Val.containsBorrowShrRes]))).trans hf)
      (ih fun _ hc => containsBorrowShrRes_of_findSharedLoanVal? hf hc)
  | borrowRes τ hf _ ih =>
    exact .borrowRes τ ((findSharedLoanVal?_stripAbs_of_extra hΩ hu hextra (hbor _ (by simp [Val.containsBorrowShrRes]))).trans hf)
      (ih fun _ hc => containsBorrowShrRes_of_findSharedLoanVal? hf hc)

theorem EvalValWithPrev.stripAbs_of_extra {a : AbsId} {Ω : State} {ρ : HLLCEnv} {v : Val}
    {prev? hv? : Option HLLC.Val}
    (hΩ : Ω.WF) (hu : Ω.UniqueLoanShr) (hextra : Ω.StripAbsExtra a)
    (heval : EvalValWithPrev Ω ρ v prev? hv?)
    (hbor : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → Ω.containsBorrowShrRes ℓ) :
    EvalValWithPrev (Ω.stripAbs a) ρ v prev? hv? := by
  induction heval with
  | lit l p => exact .lit l p
  | sym σ τ p => exact .sym σ τ p
  | bot τ p => exact .bot τ p
  | loanMut ℓ τ p => exact .loanMut ℓ τ p
  | ignored τ p => exact .ignored τ p
  | pair _ _ ih₀ ih₁ =>
    exact .pair (ih₀ fun ℓ h => hbor ℓ (by simp [Val.containsBorrowShrRes, h]))
      (ih₁ fun ℓ h => hbor ℓ (by simp [Val.containsBorrowShrRes, h]))
  | left τ _ ih => exact .left τ (ih fun ℓ h => hbor ℓ (by simpa [Val.containsBorrowShrRes] using h))
  | right τ _ ih => exact .right τ (ih fun ℓ h => hbor ℓ (by simpa [Val.containsBorrowShrRes] using h))
  | borrowMut ℓ _ ih => exact .borrowMut ℓ (ih fun ℓ' h => hbor ℓ' (by simpa [Val.containsBorrowShrRes] using h))
  | loanShr ℓ _ ih => exact .loanShr ℓ (ih fun ℓ' h => hbor ℓ' (by simpa [Val.containsBorrowShrRes] using h))
  | borrowShr τ p hf hev =>
    exact .borrowShr τ p ((findSharedLoanVal?_stripAbs_of_extra hΩ hu hextra (hbor _ (by simp [Val.containsBorrowShrRes]))).trans hf)
      (hev.stripAbs_of_extra hΩ hu hextra fun _ hc => containsBorrowShrRes_of_findSharedLoanVal? hf hc)
  | borrowRes τ p hf hev =>
    exact .borrowRes τ p ((findSharedLoanVal?_stripAbs_of_extra hΩ hu hextra (hbor _ (by simp [Val.containsBorrowShrRes]))).trans hf)
      (hev.stripAbs_of_extra hΩ hu hextra fun _ hc => containsBorrowShrRes_of_findSharedLoanVal? hf hc)

theorem EvalValDefault.stripAbs_of_extra {a : AbsId} {Ω : State} {ρ : HLLCEnv} {v : Val} {hv? : Option HLLC.Val}
    (hΩ : Ω.WF) (hu : Ω.UniqueLoanShr) (hextra : Ω.StripAbsExtra a)
    (heval : EvalValDefault Ω ρ v hv?)
    (hbor : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → Ω.containsBorrowShrRes ℓ) :
    EvalValDefault (Ω.stripAbs a) ρ v hv? := by
  induction heval with
  | lit l => exact .lit l
  | sym σ τ => exact .sym σ τ
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ
  | pair _ _ ih₀ ih₁ =>
    exact .pair (ih₀ fun ℓ h => hbor ℓ (by simp [Val.containsBorrowShrRes, h]))
      (ih₁ fun ℓ h => hbor ℓ (by simp [Val.containsBorrowShrRes, h]))
  | left τ _ ih => exact .left τ (ih fun ℓ h => hbor ℓ (by simpa [Val.containsBorrowShrRes] using h))
  | right τ _ ih => exact .right τ (ih fun ℓ h => hbor ℓ (by simpa [Val.containsBorrowShrRes] using h))
  | borrowMut ℓ _ ih => exact .borrowMut ℓ (ih fun ℓ' h => hbor ℓ' (by simpa [Val.containsBorrowShrRes] using h))
  | loanShr ℓ _ ih => exact .loanShr ℓ (ih fun ℓ' h => hbor ℓ' (by simpa [Val.containsBorrowShrRes] using h))
  | borrowShr τ hf _ ih =>
    exact .borrowShr τ ((findSharedLoanVal?_stripAbs_of_extra hΩ hu hextra (hbor _ (by simp [Val.containsBorrowShrRes]))).trans hf)
      (ih fun _ hc => containsBorrowShrRes_of_findSharedLoanVal? hf hc)
  | borrowRes τ hf _ ih =>
    exact .borrowRes τ ((findSharedLoanVal?_stripAbs_of_extra hΩ hu hextra (hbor _ (by simp [Val.containsBorrowShrRes]))).trans hf)
      (ih fun _ hc => containsBorrowShrRes_of_findSharedLoanVal? hf hc)

theorem EvalHoleOrVal.stripAbs_ne {a : AbsId} {Ω : State} {ρ : HLLCEnv} {h : Hole} {v : Val} {hv? : Option HLLC.Val}
    (hΩ : Ω.WF) (hu : Ω.UniqueLoanShr) (hextra : Ω.StripAbsExtra a)
    (hne : h.root.absId? ≠ some a)
    (heval : EvalHoleOrVal Ω ρ h v hv?)
    (hbor : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → Ω.containsBorrowShrRes ℓ) :
    EvalHoleOrVal (Ω.stripAbs a) ρ h v hv? := by
  have hht : holeToExprStateHLLC (Ω.stripAbs a) h = holeToExprStateHLLC Ω h := by
    unfold holeToExprStateHLLC; rw [State.lookup_stripAbs_ne Ω hne]
  cases heval with
  | someHole hs hev => exact .someHole (hht.trans hs) (hev.stripAbs_of_extra hΩ hu hextra hbor)
  | noneHole hn hev => exact .noneHole (hht.trans hn) (hev.stripAbs_of_extra hΩ hu hextra hbor)

theorem RefreshHoleRootEnv.stripAbs_of_extra {a : AbsId} {Ω_upd : State} {h : Hole} {ρ ρ' : HLLCEnv}
    (hΩ : Ω_upd.WF) (hu : Ω_upd.UniqueLoanShr) (hextra : Ω_upd.StripAbsExtra a)
    (href : RefreshHoleRootEnv Ω_upd h ρ ρ') :
    RefreshHoleRootEnv (Ω_upd.stripAbs a) h ρ ρ' := by
  cases href with
  | noneRoot hr => exact .noneRoot hr
  | someRoot hr hrid =>
    cases hrid with
    | inactive hinact => exact .someRoot hr (.inactive hinact)
    | active hlook hnb hev =>
      exact .someRoot hr (.active hlook hnb (hev.stripAbs_of_extra hΩ hu hextra fun _ hc => Or.inl ⟨_, _, hlook, hc⟩))

theorem endAbsWithLoans_comm_freshSharedBorrow {S_l S'_r : EnvState} {h : Hole} {ℓ : Loan} {v : Val}
    {u : Unnamed} {τ : Ty} {hv? : Option HLLC.Val} {a : AbsId}
    (hS_l : S_l.WF)
    (hlook : S_l.lookup h = some (.loanShr ℓ v))
    (hfreshAnon : S_l (.unnamed u) = Option.none)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h v hv?)
    (hty : EqUpToRegions v.ty τ)
    (hstep : IsEndAbsWithLoans a (S_l.stepTo (S_l.Ω.set (.unnamed u) (.borrowShr ℓ τ)) (S_l.ρ.setOpt (anonVar u) hv?)) S'_r) :
    ∃ S'_l, AtMostOneEndAbsSeq S_l S'_l ∧ StateRelMEnv 0 S'_l S'_r := by
  have hne : h.root.absId? ≠ some a := by
    intro heq
    cases hstep.to_canEndAbsWithLoans with
    | mk hA _ _ _ _ hfresh =>
      have hA_l : S_l.Ω.findAbs? a = some _ := hA
      have hf := (hfresh ℓ (mem_flatMap_allLoansShr_of_lookup hA_l heq hlook)).1
      dsimp only [EnvState.stepTo] at hf; rw [State.removeAbs_set] at hf
      have hc := (State.FreshLoan.of_set_none_local (Ω := S_l.Ω.removeAbs _) hfreshAnon hf).2
      simp [Val.containsLoan] at hc
  have hextra_l : S_l.Ω.StripAbsExtra a := State.StripAbsExtra.of_unchanged hstep rfl (fun _ _ _ _ hf => by
    dsimp only [EnvState.stepTo] at hf; rw [State.removeAbs_set] at hf
    exact (State.FreshLoan.of_set_none_local (Ω := S_l.Ω.removeAbs _) hfreshAnon hf).1)
  have hlook_st : (S_l.stripAbs a).lookup h = some (.loanShr ℓ v) := by
    change (S_l.Ω.stripAbs a).lookup h = _; rw [State.lookup_stripAbs_ne S_l.Ω hne]; exact hlook
  have heval_st := heval.stripAbs_ne hS_l.wf_Ω hS_l.uniqueLoanShr hextra_l hne
    (fun _ hc => containsBorrowShrRes_of_lookup hlook (by simpa [Val.containsBorrowShrRes] using hc))
  obtain ⟨Ω'_r, A_st, pairs, shrPairs, ρ'_r, rfl, hA_st, hrel_st, happly_st, huniq_st, hId_st⟩ := hstep.stripAbs_step
  subst hId_st
  dsimp only [EnvState.stripAbs, EnvState.stepTo, EnvState.findAbs?, EnvState.UniqueAbsAt] at hA_st hrel_st happly_st huniq_st
  rw [State.stripAbs_set] at hA_st hrel_st happly_st huniq_st
  obtain ⟨S'_l, hs_l, hrel'⟩ := endAbstraction_comm_freshSharedBorrow (S_l := S_l.stripAbs A_st.absId)
    (hS_l.stripAbs_of_extra hextra_l) hlook_st hfreshAnon heval_st hty hA_st hrel_st happly_st huniq_st
  exact ⟨S'_l, .ofEndAbs (isEndAbsWithLoans_of_stripAbs hs_l hextra_l), hrel'⟩

theorem endAbsWithLoans_comm_freshMutLoan {S_l S'_r : EnvState} {Ω₁ : State} {h : Hole} {v : Val}
    {ℓ : Loan} {τ : Ty} {u : Unnamed} {hv? : Option HLLC.Val} {ρ_fm : HLLCEnv} {a : AbsId}
    (hS_l : S_l.WF)
    (hlook : S_l.lookup h = some v)
    (hfreshLoan : S_l.FreshLoan ℓ)
    (hupd : S_l.Ω.update h (.loanMut ℓ τ) = some Ω₁)
    (hfreshAnon : Ω₁ (.unnamed u) = Option.none)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h v hv?)
    (href : RefreshHoleRootEnv (Ω₁.set (.unnamed u) (.borrowMut ℓ v)) h
      (initFreshMutLoanRootEnv h v τ (S_l.ρ.setOpt (anonVar u) hv?)) ρ_fm)
    (hsize : v.sizeof = τ.sizeof)
    (hnotInShr : h.insideSharedValue = Bool.false)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hty : EqUpToRegions (stateValTy S_l.Ω v) τ)
    (hstep : IsEndAbsWithLoans a (S_l.stepTo (Ω₁.set (.unnamed u) (.borrowMut ℓ v)) ρ_fm) S'_r) :
    ∃ S'_l, AtMostOneEndAbsSeq S_l S'_l ∧ StateRelMEnv 0 S'_l S'_r := by
  have hS_r : (S_l.stepTo (Ω₁.set (.unnamed u) (.borrowMut ℓ v)) ρ_fm).WF :=
    (StateRelMEnv.freshMutLoan hlook hfreshLoan hupd hfreshAnon heval href hsize hnotInShr hnotInAbs hty).preserves_wf hS_l
  have hne : h.root.absId? ≠ some a := Hole.root_absId?_ne_some_of_not_insideAbs hnotInAbs a
  have hfind_eq : (Ω₁.set (.unnamed u) (.borrowMut ℓ v)).findAbs? a = S_l.Ω.findAbs? a :=
    State.findAbs?_of_update_ne_root_absId (Ω' := Ω₁) hne hupd
  have hextra_l : S_l.Ω.StripAbsExtra a := State.StripAbsExtra.of_unchanged hstep hfind_eq (fun _ _ _ _ hf => by
    dsimp only [EnvState.stepTo] at hf; rw [State.removeAbs_set] at hf
    obtain ⟨hf₁, hbv⟩ := State.FreshLoan.of_set_none_local (Ω := Ω₁.removeAbs _) hfreshAnon hf
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hbv
    exact State.FreshLoan.of_update_removeAbs_ne hlook hupd (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs) hne hbv.2 hf₁)
  have hlook_st : (S_l.stripAbs a).lookup h = some v := by
    change (S_l.Ω.stripAbs a).lookup h = _; rw [State.lookup_stripAbs_ne S_l.Ω hne]; exact hlook
  have hupd_st : (S_l.Ω.stripAbs a).update h (.loanMut ℓ τ) = some (Ω₁.stripAbs a) :=
    State.update_stripAbs_ne hne hupd
  have heval_st := heval.stripAbs_ne hS_l.wf_Ω hS_l.uniqueLoanShr hextra_l hne
    (fun _ hc => containsBorrowShrRes_of_lookup hlook hc)
  have href_st : RefreshHoleRootEnv ((Ω₁.stripAbs a).set (.unnamed u) (.borrowMut ℓ v)) h
      (initFreshMutLoanRootEnv h v τ (S_l.ρ.setOpt (anonVar u) hv?)) ρ_fm := by
    rw [← State.stripAbs_set]; exact href.stripAbs_of_extra hS_r.wf_Ω hS_r.uniqueLoanShr hstep.stripAbs_extra
  obtain ⟨Ω'_r, A_st, pairs, shrPairs, ρ'_r, rfl, hA_st, hrel_st, happly_st, huniq_st, hId_st⟩ := hstep.stripAbs_step
  subst hId_st
  dsimp only [EnvState.stripAbs, EnvState.stepTo, EnvState.findAbs?, EnvState.UniqueAbsAt] at hA_st hrel_st happly_st huniq_st
  rw [State.stripAbs_set] at hA_st hrel_st happly_st huniq_st
  obtain ⟨S'_l, hs_l, hrel'⟩ := endAbstraction_comm_freshMutLoan (S_l := S_l.stripAbs A_st.absId)
    (hS_l.stripAbs_of_extra hextra_l) hlook_st (hfreshLoan.stripAbs _) hupd_st hfreshAnon
    heval_st href_st hsize hnotInShr hnotInAbs hty hA_st hrel_st happly_st huniq_st
  exact ⟨S'_l, .ofEndAbs (isEndAbsWithLoans_of_stripAbs hs_l hextra_l), hrel'⟩

theorem endAbsWithLoans_comm_freshSharedLoan_ne {S_l S'_r : EnvState} {Ω_r : State} {h : Hole} {v : Val}
    {ℓ : Loan} {a : AbsId}
    (hS_l : S_l.WF)
    (hlook : S_l.lookup h = some v)
    (hfreshLoan : S_l.FreshLoan ℓ)
    (hupd : S_l.Ω.update h (.loanShr ℓ v) = some Ω_r)
    (hnotLoanShr : ∀ ℓ₀ w, v ≠ .loanShr ℓ₀ w)
    (huniq : h.UniqueAbsIn S_l.Ω)
    (hnotStepShr : ∀ h', h ≠ .step h' .loanShr)
    (hcan : v.canTakeImmBor = Bool.true)
    (hne : h.root.absId? ≠ some a)
    (hstep : IsEndAbsWithLoans a (S_l.stepTo Ω_r S_l.ρ) S'_r) :
    ∃ S'_l, AtMostOneEndAbsSeq S_l S'_l ∧ StateRelMEnv 0 S'_l S'_r := by
  have hfind_eq := State.findAbs?_of_update_ne_root_absId hne hupd
  have hextra_l : S_l.Ω.StripAbsExtra a := State.StripAbsExtra.of_unchanged hstep hfind_eq (fun _ _ _ _ hf => by
    dsimp only [EnvState.stepTo] at hf
    have hlook_rem : (Ω_r.removeAbs a).lookup h = some (.loanShr ℓ v) := by
      rw [State.lookup_removeAbs_ne_root Ω_r hne, State.lookup_of_update hupd]
    have hc := hf.containsLoan_false_of_lookup hlook_rem
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc
    exact State.FreshLoan.of_update_removeAbs_ne hlook hupd huniq hne hc.2 hf)
  have hlook_st : (S_l.stripAbs a).lookup h = some v := by
    change (S_l.Ω.stripAbs a).lookup h = _; rw [State.lookup_stripAbs_ne S_l.Ω hne]; exact hlook
  have hupd_st : (S_l.Ω.stripAbs a).update h (.loanShr ℓ v) = some (Ω_r.stripAbs a) :=
    State.update_stripAbs_ne hne hupd
  obtain ⟨Ω'_r, A_st, pairs, shrPairs, ρ'_r, rfl, hA_st, hrel_st, happly_st, huniq_st, hId_st⟩ := hstep.stripAbs_step
  subst hId_st
  obtain ⟨S'_l, hs_l, hrel'⟩ := endAbstraction_comm_freshSharedLoan (S_l := S_l.stripAbs A_st.absId)
    (hS_l.stripAbs_of_extra hextra_l) hlook_st (hfreshLoan.stripAbs _) hupd_st hnotLoanShr
    (huniq.stripAbs_ne hne) hnotStepShr hcan hA_st hrel_st happly_st huniq_st
  exact ⟨S'_l, .ofEndAbs (isEndAbsWithLoans_of_stripAbs hs_l hextra_l), hrel'⟩

theorem endAbsWithLoans_comm_toSymbolic_ne {S_l S'_r : EnvState} {Ω_r : State} {h : Hole} {v : Val}
    {σ : SymId} {τ : Ty} {hv : HLLC.Val} {a : AbsId}
    (hS_l : S_l.WF)
    (hlook : S_l.lookup h = some v)
    (hplain : v.isPlainVal = Bool.true)
    (hfresh : S_l.FreshSym σ)
    (hupd : S_l.Ω.update h (.sym σ τ) = some Ω_r)
    (heval : EvalVal S_l.Ω S_l.ρ v (some hv))
    (hsize : v.sizeof = τ.sizeof)
    (hty : v.ty = τ)
    (huniq_sym : h.UniqueAbsIn S_l.Ω)
    (hne : h.root.absId? ≠ some a)
    (hstep : IsEndAbsWithLoans a (S_l.stepTo Ω_r (S_l.ρ.set (symVar σ) hv)) S'_r) :
    ∃ S'_l, AtMostOneEndAbsSeq S_l S'_l ∧ StateRelMEnv 0 S'_l S'_r := by
  have hfind_eq := State.findAbs?_of_update_ne_root_absId hne hupd
  have hextra_l : S_l.Ω.StripAbsExtra a := State.StripAbsExtra.of_unchanged hstep hfind_eq (fun _ _ ℓ' _ hf =>
    State.FreshLoan.of_update_removeAbs_ne hlook hupd huniq_sym hne (Val.containsLoan_false_of_isPlainVal hplain ℓ') hf)
  have hlook_st : (S_l.stripAbs a).lookup h = some v := by
    change (S_l.Ω.stripAbs a).lookup h = _; rw [State.lookup_stripAbs_ne S_l.Ω hne]; exact hlook
  have hupd_st : (S_l.Ω.stripAbs a).update h (.sym σ τ) = some (Ω_r.stripAbs a) :=
    State.update_stripAbs_ne hne hupd
  have heval_st := heval.stripAbs_of_extra hS_l.wf_Ω hS_l.uniqueLoanShr hextra_l
    (fun _ hc => containsBorrowShrRes_of_lookup hlook hc)
  obtain ⟨Ω'_r, A_st, pairs, shrPairs, ρ'_r, rfl, hA_st, hrel_st, happly_st, huniq_st, hId_st⟩ := hstep.stripAbs_step
  subst hId_st
  obtain ⟨S'_l, hs_l, hrel'⟩ := endAbstraction_comm_toSymbolic_ne (S_l := S_l.stripAbs A_st.absId)
    (hS_l.stripAbs_of_extra hextra_l) hlook_st hplain ((State.freshSym_stripAbs S_l.Ω _ σ).mpr hfresh)
    hupd_st heval_st hsize hty (huniq_sym.stripAbs_ne hne) hne hA_st hrel_st happly_st huniq_st
  exact ⟨S'_l, .ofEndAbs (isEndAbsWithLoans_of_stripAbs hs_l hextra_l), hrel'⟩

theorem endAbsWithLoans_comm_moveValue {S_l S'_r : EnvState} {Ω₁ : State} {h : Hole} {v : Val}
    {u : Unnamed} {τ : Ty} {hv? : Option HLLC.Val} {ρ_mv : HLLCEnv} {a : AbsId}
    (hS_l : S_l.WF)
    (hlook : S_l.lookup h = some v)
    (hnoOuterLoan : v.hasOuterLoan = Bool.false)
    (hnotInBor : h.insideBorrowedValue = Bool.false)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hupd : S_l.Ω.update h (.bot τ) = some Ω₁)
    (hfresh : Ω₁ (.unnamed u) = Option.none)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h v hv?)
    (href : RefreshHoleRootEnv (Ω₁.set (.unnamed u) v) h (S_l.ρ.setOpt (anonVar u) hv?) ρ_mv)
    (hsize : v.sizeof = τ.sizeof)
    (hnotBot : v.isBot = Bool.false)
    (hty : EqUpToRegions (stateValTy S_l.Ω v) τ)
    (hstep : IsEndAbsWithLoans a (S_l.stepTo (Ω₁.set (.unnamed u) v) ρ_mv) S'_r) :
    ∃ S'_l, AtMostOneEndAbsSeq S_l S'_l ∧ StateRelMEnv 0 S'_l S'_r := by
  have hS_r : (S_l.stepTo (Ω₁.set (.unnamed u) v) ρ_mv).WF :=
    (StateRelMEnv.moveValue hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh heval href hsize hnotBot hty).preserves_wf hS_l
  have hne : h.root.absId? ≠ some a := Hole.root_absId?_ne_some_of_not_insideAbs hnotInAbs a
  have hfind_eq : (Ω₁.set (.unnamed u) v).findAbs? a = S_l.Ω.findAbs? a :=
    State.findAbs?_of_update_ne_root_absId (Ω' := Ω₁) hne hupd
  have hextra_l : S_l.Ω.StripAbsExtra a := State.StripAbsExtra.of_unchanged hstep hfind_eq (fun _ _ _ _ hf => by
    dsimp only [EnvState.stepTo] at hf; rw [State.removeAbs_set] at hf
    obtain ⟨hf₁, hv_false⟩ := State.FreshLoan.of_set_none_local (Ω := Ω₁.removeAbs _) hfresh hf
    exact State.FreshLoan.of_update_removeAbs_ne hlook hupd (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs) hne hv_false hf₁)
  have hlook_st : (S_l.stripAbs a).lookup h = some v := by
    change (S_l.Ω.stripAbs a).lookup h = _; rw [State.lookup_stripAbs_ne S_l.Ω hne]; exact hlook
  have hupd_st : (S_l.Ω.stripAbs a).update h (.bot τ) = some (Ω₁.stripAbs a) :=
    State.update_stripAbs_ne hne hupd
  have heval_st := heval.stripAbs_ne hS_l.wf_Ω hS_l.uniqueLoanShr hextra_l hne
    (fun _ hc => containsBorrowShrRes_of_lookup hlook hc)
  have href_st : RefreshHoleRootEnv ((Ω₁.stripAbs a).set (.unnamed u) v) h (S_l.ρ.setOpt (anonVar u) hv?) ρ_mv := by
    rw [← State.stripAbs_set]; exact href.stripAbs_of_extra hS_r.wf_Ω hS_r.uniqueLoanShr hstep.stripAbs_extra
  obtain ⟨Ω'_r, A_st, pairs, shrPairs, ρ'_r, rfl, hA_st, hrel_st, happly_st, huniq_st, hId_st⟩ := hstep.stripAbs_step
  subst hId_st
  dsimp only [EnvState.stripAbs, EnvState.stepTo, EnvState.findAbs?, EnvState.UniqueAbsAt] at hA_st hrel_st happly_st huniq_st
  rw [State.stripAbs_set] at hA_st hrel_st happly_st huniq_st
  obtain ⟨S'_l, hs_l, hrel'⟩ := endAbstraction_comm_moveValue (S_l := S_l.stripAbs A_st.absId)
    (hS_l.stripAbs_of_extra hextra_l) hlook_st hnoOuterLoan hnotInBor hnotInAbs hupd_st hfresh
    heval_st href_st hsize hnotBot hty hA_st hrel_st happly_st huniq_st
  exact ⟨S'_l, .ofEndAbs (isEndAbsWithLoans_of_stripAbs hs_l hextra_l), hrel'⟩

private theorem ToAbs.containsLoan_false_of_forall_mem {v : Val} {As : List RegionAbs} {ℓ : Loan}
    (hto : ToAbs v As) (hall : ∀ B ∈ As, ∀ y ∈ B.vals, y.containsLoan ℓ = Bool.false) :
    v.containsLoan ℓ = Bool.false := by
  induction hto with
  | empty hp => exact Val.containsLoan_false_of_hasNoLoansOrBorrows hp ℓ
  | plain _ _ hp => exact Val.containsLoan_false_of_isPlainVal hp ℓ
  | sumLeft _ ih | sumRight _ ih => exact ih hall
  | pair _ _ _ ih_l ih_r =>
    simp [Val.containsLoan, ih_l (fun B hB => hall B (List.mem_append_left _ hB)),
      ih_r (fun B hB => hall B (List.mem_append_right _ hB))]
  | sharedBorrow _ _ ℓ_b τ_b => exact hall _ (.head []) (.borrowShr ℓ_b τ_b) (.head [])
  | sharedLoan _ _ ℓ_s w => exact hall _ (.head []) (.loanShr ℓ_s w) (.head [])
  | mutLoan _ _ ℓ_m τ => exact hall _ (.head []) (.loanMut ℓ_m τ) (.head [])
  | mutBorrow absId regions _ _ _ _ _ ih =>
    have hhd := hall _ (.head []) _ (List.Mem.head _)
    simp only [Val.containsLoan, Bool.or_false] at hhd
    have htl := ih (fun B hB y hy => hall _ (.head []) y (.tail _ (List.mem_flatMap.mpr ⟨B, hB, hy⟩)))
    simp [Val.containsLoan, hhd, htl]

theorem endAbsWithLoans_comm_toAbs_not_mem {S_l S'_r : EnvState} {u : Unnamed} {v : Val}
    {As : List RegionAbs} {e_src : HLLC.Expr} {ρ_out : HLLCEnv} {a : AbsId}
    (hS_l : S_l.WF)
    (hlook : S_l (.unnamed u) = some v)
    (hsrc : ToAbsSourceExpr S_l.Ω S_l.ρ u v e_src)
    (htoAbs : ToAbsEnv e_src v As (S_l.ρ.erase (anonVar u)) 0 ρ_out)
    (hnodup : (As.map RegionAbs.absId).Nodup)
    (hfresh : ∀ B ∈ As, S_l.FreshAbsId B.absId)
    (hne : ∀ B ∈ As, B.absId ≠ a)
    (hstep : IsEndAbsWithLoans a (S_l.stepTo ((S_l.Ω.erase (.unnamed u)).pushAbsList As) ρ_out) S'_r) :
    ∃ S'_l, AtMostOneEndAbsSeq S_l S'_l ∧ StateRelMEnv 0 S'_l S'_r := by
  have hfind_eq : ((S_l.Ω.erase (.unnamed u)).pushAbsList As).findAbs? a = S_l.Ω.findAbs? a := by
    simp only [State.findAbs?, State.pushAbsList, State.erase_abs, List.find?_append]
    have hnone : As.find? (fun B => B.absId == a) = Option.none :=
      List.find?_eq_none.mpr fun B hB hEq => hne B hB (eq_of_beq hEq)
    simp [hnone]
  have hextra_l : S_l.Ω.StripAbsExtra a := State.StripAbsExtra.of_unchanged hstep hfind_eq (fun _ _ ℓ' _ hf => by
    dsimp only [EnvState.stepTo] at hf
    rw [State.removeAbs_pushAbsList_of_not_mem _ hne, State.removeAbs_erase] at hf
    have hv_false : v.containsLoan ℓ' = Bool.false :=
      htoAbs.toToAbs.containsLoan_false_of_forall_mem (fun B hB y hy =>
        hf.containsLoan_false_of_mem_abs (List.mem_append_right _ hB) hy)
    rintro (⟨id', z, hget, hc⟩ | ⟨B, hB, hc⟩)
    · by_cases hid : id' = .unnamed u
      · subst hid; change S_l (.unnamed u) = some z at hget
        rw [hlook] at hget; injection hget with hz; subst hz; rw [hv_false] at hc; cases hc
      · exact hf (Or.inl ⟨id', z, by simp [State.erase_ne _ hid, hget], hc⟩)
    · exact hf (Or.inr ⟨B, List.mem_append_left As hB, hc⟩))
  have hsrc_st : ToAbsSourceExpr (S_l.stripAbs a).Ω (S_l.stripAbs a).ρ u v e_src := by
    cases hsrc with
    | bound hb => exact .bound hb
    | unbound hbot hu => exact .unbound hbot hu
  obtain ⟨Ω'_r, A_st, pairs, shrPairs, ρ'_r, rfl, hA_st, hrel_st, happly_st, huniq_st, hId_st⟩ := hstep.stripAbs_step
  subst hId_st
  dsimp only [EnvState.stripAbs, EnvState.stepTo, EnvState.findAbs?, EnvState.UniqueAbsAt] at hA_st hrel_st happly_st huniq_st
  rw [State.stripAbs_pushAbsList_ne _ hne, State.stripAbs_erase] at hA_st hrel_st happly_st huniq_st
  obtain ⟨S'_l, hs_l, hrel'⟩ := endAbstraction_comm_toAbs_not_mem (S_l := S_l.stripAbs A_st.absId)
    (hS_l.stripAbs_of_extra hextra_l) hlook hsrc_st htoAbs hnodup
    (fun B hB => (State.freshAbsId_stripAbs S_l.Ω _ B.absId).mpr (hfresh B hB)) hne hA_st hrel_st happly_st huniq_st
  exact ⟨S'_l, .ofEndAbs (isEndAbsWithLoans_of_stripAbs hs_l hextra_l), hrel'⟩

theorem endAbsWithLoans_comm_clearAbs {S_l S'_r : EnvState} {A_clear : RegionAbs} {a : AbsId}
    (hS_l : S_l.WF)
    (hA_clear : S_l.findAbs? A_clear.absId = some A_clear)
    (hempty : A_clear.vals = [])
    (huniq_clear : S_l.UniqueAbsAt A_clear.absId)
    (hstep : IsEndAbsWithLoans a (S_l.stepTo (S_l.Ω.removeAbs A_clear.absId) (S_l.ρ.erase (backVar A_clear.absId))) S'_r) :
    ∃ S'_l, AtMostOneEndAbsSeq S_l S'_l ∧ StateRelMEnv 0 S'_l S'_r := by
  have hne_cl : a ≠ A_clear.absId := by
    intro hEq; cases hstep.to_canEndAbsWithLoans with
    | mk hA _ _ _ _ _ => dsimp [EnvState.findAbs?] at hA; rw [hEq, State.findAbs?_removeAbs_self] at hA; cases hA
  have hfind_eq := State.findAbs?_removeAbs_ne S_l.Ω hne_cl
  have hextra_l : S_l.Ω.StripAbsExtra a := State.StripAbsExtra.of_unchanged hstep hfind_eq (fun _ _ ℓ' _ hf => by
    dsimp only [EnvState.stepTo] at hf
    rintro (h | ⟨B, hB, hc⟩)
    · exact hf (Or.inl h)
    · obtain ⟨hB_mem, hBa⟩ := List.mem_filter.mp hB
      by_cases hBcl : B.absId = A_clear.absId
      · have hBeq := eq_of_findAbs?_local huniq_clear hA_clear B hB_mem hBcl
        subst hBeq; simp [RegionAbs.containsLoan, hempty] at hc
      · exact hf (Or.inr ⟨B, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hB_mem, bne_iff_ne.mpr hBcl⟩, hBa⟩, hc⟩))
  obtain ⟨Ω'_r, A_st, pairs, shrPairs, ρ'_r, rfl, hA_st, hrel_st, happly_st, huniq_st, hId_st⟩ := hstep.stripAbs_step
  subst hId_st
  dsimp only [EnvState.stripAbs, EnvState.stepTo, EnvState.findAbs?, EnvState.UniqueAbsAt] at hA_st hrel_st happly_st huniq_st
  rw [State.stripAbs_removeAbs_comm] at hA_st hrel_st happly_st huniq_st
  have hA_cl_st : (S_l.stripAbs A_st.absId).findAbs? A_clear.absId = some A_clear := by
    change (S_l.Ω.stripAbs A_st.absId).findAbs? _ = _
    rw [State.findAbs?_stripAbs_ne S_l.Ω hne_cl.symm]; exact hA_clear
  obtain ⟨S'_l, hs_l, hrel'⟩ := endAbstraction_comm_clearAbs (S_l := S_l.stripAbs A_st.absId)
    (hS_l.stripAbs_of_extra hextra_l) hA_cl_st hempty
    ((State.uniqueAbsAt_stripAbs S_l.Ω _ _).mpr huniq_clear) hA_st hrel_st happly_st huniq_st
  exact ⟨S'_l, .ofEndAbs (isEndAbsWithLoans_of_stripAbs hs_l hextra_l), hrel'⟩

theorem endAbsWithLoans_comm_anonValue {S_l S'_r : EnvState} {u : Unnamed} {v : Val}
    {hv? : Option HLLC.Val} {a : AbsId}
    (hS_l : S_l.WF)
    (hfreshAnon : S_l (.unnamed u) = Option.none)
    (hclear : v.isAnonClearable = Bool.true)
    (heval : EvalValDefault S_l.Ω S_l.ρ v hv?)
    (hstep : IsEndAbsWithLoans a (S_l.stepTo (S_l.Ω.set (.unnamed u) v) (S_l.ρ.setOpt (anonVar u) hv?)) S'_r) :
    ∃ S'_l, AtMostOneEndAbsSeq S_l S'_l ∧ StateRelMEnv 0 S'_l S'_r := by
  have hextra_l : S_l.Ω.StripAbsExtra a := State.StripAbsExtra.of_unchanged hstep rfl (fun _ _ _ _ hf => by
    dsimp only [EnvState.stepTo] at hf; rw [State.removeAbs_set] at hf
    exact (State.FreshLoan.of_set_none_local (Ω := S_l.Ω.removeAbs _) hfreshAnon hf).1)
  have heval_st := heval.stripAbs_of_extra hS_l.wf_Ω hS_l.uniqueLoanShr hextra_l (fun ℓ hc => by
    have hf : ∀ w : Val, w.isAnonClearable = Bool.true → w.containsBorrowShrRes ℓ = Bool.false := by
      intro w hw; induction w <;> simp_all [Val.isAnonClearable, Val.containsBorrowShrRes]
    rw [hf v hclear] at hc; cases hc)
  obtain ⟨Ω'_r, A_st, pairs, shrPairs, ρ'_r, rfl, hA_st, hrel_st, happly_st, huniq_st, hId_st⟩ := hstep.stripAbs_step
  subst hId_st
  dsimp only [EnvState.stripAbs, EnvState.stepTo, EnvState.findAbs?, EnvState.UniqueAbsAt] at hA_st hrel_st happly_st huniq_st
  rw [State.stripAbs_set] at hA_st hrel_st happly_st huniq_st
  obtain ⟨S'_l, hs_l, hrel'⟩ := endAbstraction_comm_anonValue (S_l := S_l.stripAbs A_st.absId)
    (hS_l.stripAbs_of_extra hextra_l) hfreshAnon hclear heval_st hA_st hrel_st happly_st huniq_st
  exact ⟨S'_l, .ofEndAbs (isEndAbsWithLoans_of_stripAbs hs_l hextra_l), hrel'⟩

theorem endAbsWithLoans_comm_absEndSharedLoan_ne {S_l S'_r : EnvState} {Ω_r : State} {h : Hole} {ℓ : Loan} {v : Val}
    {a : AbsId}
    (hS_l : S_l.WF)
    (hinAbs : h.insideAbs = Bool.true)
    (hlook : S_l.lookup h = some (.loanShr ℓ v))
    (hnoBor : ¬ S_l.Ω.containsBorrowShrRes ℓ)
    (hupd : S_l.Ω.update h v = some Ω_r)
    (hfreshLoan : Ω_r.FreshLoan ℓ)
    (huniq : h.UniqueAbsIn S_l.Ω)
    (hne : h.root.absId? ≠ some a)
    (hstep : IsEndAbsWithLoans a (S_l.stepTo Ω_r S_l.ρ) S'_r) :
    ∃ S'_l, AtMostOneEndAbsSeq S_l S'_l ∧ StateRelMEnv 0 S'_l S'_r := by
  have hfind_eq := State.findAbs?_of_update_ne_root_absId hne hupd
  have hextra_l : S_l.Ω.StripAbsExtra a := State.StripAbsExtra.of_unchanged hstep hfind_eq (fun A hA_l ℓ' hℓ' hf => by
    dsimp only [EnvState.stepTo] at hf
    have hA_r : Ω_r.findAbs? a = some A := hfind_eq.trans hA_l
    obtain ⟨w, hw_mem, hw_ls⟩ := List.mem_flatMap.mp hℓ'
    have hne_ℓ : ℓ' ≠ ℓ := fun e => by
      subst e
      have hc := Val.containsLoan_of_containsLoanShr (Val.mem_allLoansShr_iff.mp hw_ls)
      rw [hfreshLoan.containsLoan_false_of_mem_abs (State.mem_abs_of_findAbs? hA_r).1 hw_mem] at hc
      cases hc
    have hlook_rem : (Ω_r.removeAbs a).lookup h = some v := by
      rw [State.lookup_removeAbs_ne_root Ω_r hne, State.lookup_of_update hupd]
    have hv_false := hf.containsLoan_false_of_lookup hlook_rem
    exact State.FreshLoan.of_update_removeAbs_ne hlook hupd huniq hne (by simp [Val.containsLoan, hne_ℓ, hv_false]) hf)
  have hlook_st : (S_l.stripAbs a).lookup h = some (.loanShr ℓ v) := by
    change (S_l.Ω.stripAbs a).lookup h = _; rw [State.lookup_stripAbs_ne S_l.Ω hne]; exact hlook
  have hupd_st : (S_l.Ω.stripAbs a).update h v = some (Ω_r.stripAbs a) :=
    State.update_stripAbs_ne hne hupd
  obtain ⟨Ω'_r, A_st, pairs, shrPairs, ρ'_r, rfl, hA_st, hrel_st, happly_st, huniq_st, hId_st⟩ := hstep.stripAbs_step
  subst hId_st
  obtain ⟨S'_l, hs_l, hrel'⟩ := endAbstraction_comm_absEndSharedLoan_ne (S_l := S_l.stripAbs A_st.absId)
    (hS_l.stripAbs_of_extra hextra_l) hinAbs hlook_st
    (mt (State.containsBorrowShrRes_stripAbs S_l.Ω _ ℓ).mp hnoBor) hupd_st
    (hfreshLoan.stripAbs _) (huniq.stripAbs_ne hne) hne hA_st hrel_st happly_st huniq_st
  exact ⟨S'_l, .ofEndAbs (isEndAbsWithLoans_of_stripAbs hs_l hextra_l), hrel'⟩

theorem endAbsWithLoans_comm_absEndDupSharedBorrow_ne {S_l S'_r : EnvState} {A_dup : RegionAbs}
    {ℓ : Loan} {τ₁ τ₂ : Ty} {pre suf : List Val} {a : AbsId}
    (hS_l : S_l.WF)
    (hA_dup : S_l.findAbs? A_dup.absId = some A_dup)
    (hvals : A_dup.vals = pre ++ [.borrowShr ℓ τ₁, .borrowShr ℓ τ₂] ++ suf)
    (hloan : ∃ h v, S_l.lookup h = some (.loanShr ℓ v))
    (huniq_dup : S_l.UniqueAbsAt A_dup.absId)
    (hne : a ≠ A_dup.absId)
    (hstep : IsEndAbsWithLoans a (S_l.stepTo (S_l.Ω.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)) S_l.ρ) S'_r) :
    ∃ S'_l, AtMostOneEndAbsSeq S_l S'_l ∧ StateRelMEnv 0 S'_l S'_r := by
  obtain ⟨h_l, v_l, hlook_l⟩ := hloan
  have hne_hl : h_l.root.absId? ≠ some a := by
    intro heq
    cases hstep.to_canEndAbsWithLoans with
    | mk hA _ _ _ _ hfresh =>
      dsimp only [EnvState.findAbs?, EnvState.stepTo] at hA
      rw [State.findAbs?_updateAbsVals_ne S_l.Ω hne] at hA
      have hf := (hfresh ℓ (mem_flatMap_allLoansShr_of_lookup hA heq hlook_l)).1
      dsimp only [EnvState.stepTo] at hf
      have hfind_dup : ((S_l.Ω.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)).removeAbs a).findAbs?
          A_dup.absId = some { A_dup with vals := pre ++ [.borrowShr ℓ τ₁] ++ suf } := by
        rw [State.findAbs?_removeAbs_ne _ hne.symm, State.findAbs?_updateAbsVals_self hA_dup]
      have hc := hf.containsLoan_false_of_mem_abs (State.mem_abs_of_findAbs? hfind_dup).1 (w := .borrowShr ℓ τ₁) (by simp)
      simp [Val.containsLoan] at hc
  have hfind_eq := State.findAbs?_updateAbsVals_ne S_l.Ω hne (vals' := pre ++ [.borrowShr ℓ τ₁] ++ suf)
  have hextra_l : S_l.Ω.StripAbsExtra a := State.StripAbsExtra.of_unchanged hstep hfind_eq (fun _ _ ℓ' _ hf => by
    dsimp only [EnvState.stepTo] at hf
    rintro (h | ⟨B, hB, hc⟩)
    · exact hf (Or.inl h)
    · obtain ⟨hB_mem, hBa⟩ := List.mem_filter.mp hB
      by_cases hBdup : B.absId = A_dup.absId
      · have hBeq := eq_of_findAbs?_local huniq_dup hA_dup B hB_mem hBdup
        rw [hBeq] at hc hBa hB_mem
        obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
        have ⟨w', hw', hwc'⟩ : ∃ w' ∈ pre ++ [Val.borrowShr ℓ τ₁] ++ suf, w'.containsLoan ℓ' = Bool.true := by
          rw [hvals] at hw; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with (hw | rfl | rfl) | hw
          · exact ⟨w, by simp [hw], hwc⟩
          · exact ⟨_, by simp, hwc⟩
          · exact ⟨.borrowShr ℓ τ₁, by simp, by simpa [Val.containsLoan] using hwc⟩
          · exact ⟨w, by simp [hw], hwc⟩
        have hB'_mem : { A_dup with vals := pre ++ [Val.borrowShr ℓ τ₁] ++ suf } ∈
            ((S_l.Ω.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)).removeAbs a).abs :=
          List.mem_filter.mpr ⟨List.mem_map.mpr ⟨A_dup, hB_mem, by simp⟩, hBa⟩
        exact hf (Or.inr ⟨_, hB'_mem, List.any_eq_true.mpr ⟨w', hw', hwc'⟩⟩)
      · have hB'_mem : B ∈
            ((S_l.Ω.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)).removeAbs a).abs :=
          List.mem_filter.mpr ⟨List.mem_map.mpr ⟨B, hB_mem, by simp [beq_false_of_ne hBdup]⟩, hBa⟩
        exact hf (Or.inr ⟨B, hB'_mem, hc⟩))
  have hloan_st : ∃ h v, (S_l.stripAbs a).lookup h = some (.loanShr ℓ v) :=
    ⟨h_l, v_l, by change (S_l.Ω.stripAbs a).lookup _ = _; rw [State.lookup_stripAbs_ne S_l.Ω hne_hl]; exact hlook_l⟩
  obtain ⟨Ω'_r, A_st, pairs, shrPairs, ρ'_r, rfl, hA_st, hrel_st, happly_st, huniq_st, hId_st⟩ := hstep.stripAbs_step
  subst hId_st
  dsimp only [EnvState.stripAbs, EnvState.stepTo, EnvState.findAbs?, EnvState.UniqueAbsAt] at hA_st hrel_st happly_st huniq_st
  rw [State.stripAbs_updateAbsVals_ne S_l.Ω hne.symm] at hA_st hrel_st happly_st huniq_st
  have hA_dup_st : (S_l.stripAbs A_st.absId).findAbs? A_dup.absId = some A_dup := by
    change (S_l.Ω.stripAbs _).findAbs? _ = _; rw [State.findAbs?_stripAbs_ne S_l.Ω hne.symm]; exact hA_dup
  obtain ⟨S'_l, hs_l, hrel'⟩ := endAbstraction_comm_absEndDupSharedBorrow_ne (S_l := S_l.stripAbs A_st.absId)
    (hS_l.stripAbs_of_extra hextra_l) hA_dup_st hvals hloan_st
    ((State.uniqueAbsAt_stripAbs S_l.Ω _ _).mpr huniq_dup) hne hA_st hrel_st happly_st huniq_st
  exact ⟨S'_l, .ofEndAbs (isEndAbsWithLoans_of_stripAbs hs_l hextra_l), hrel'⟩

theorem endAbsWithLoans_comm_reborrowMutBorrow_ne {S_l S'_r : EnvState} {Ω₁ : State} {h : Hole} {ℓ₀ ℓ₁ : Loan}
    {v : Val} {τ : Ty} {u : Unnamed} {hv? : Option HLLC.Val} {a : AbsId}
    (hS_l : S_l.WF)
    (hlook : S_l.lookup h = some (.borrowMut ℓ₀ v))
    (hfreshLoan : S_l.FreshLoan ℓ₁)
    (hupd : S_l.Ω.update h (.borrowMut ℓ₁ v) = some Ω₁)
    (hfreshAnon : Ω₁ (.unnamed u) = Option.none)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h v hv?)
    (hsize : v.sizeof = τ.sizeof)
    (huniq : h.UniqueAbsIn S_l.Ω)
    (hty : EqUpToRegions (stateValTy S_l.Ω v) τ)
    (hne : h.root.absId? ≠ some a)
    (hstep : IsEndAbsWithLoans a (S_l.stepTo (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) (S_l.ρ.setOpt (anonVar u) hv?)) S'_r) :
    ∃ S'_l, AtMostOneEndAbsSeq S_l S'_l ∧ StateRelMEnv 0 S'_l S'_r := by
  have hfind_eq : (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).findAbs? a = S_l.Ω.findAbs? a :=
    State.findAbs?_of_update_ne_root_absId (Ω' := Ω₁) hne hupd
  have hextra_l : S_l.Ω.StripAbsExtra a := State.StripAbsExtra.of_unchanged hstep hfind_eq (fun _ _ ℓ' _ hf => by
    dsimp only [EnvState.stepTo] at hf; rw [State.removeAbs_set] at hf
    obtain ⟨hf₁, hbm₀⟩ := State.FreshLoan.of_set_none_local (Ω := Ω₁.removeAbs _) hfreshAnon hf
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hbm₀
    have hlook_rem : (Ω₁.removeAbs a).lookup h = some (.borrowMut ℓ₁ v) := by
      rw [State.lookup_removeAbs_ne_root Ω₁ hne, State.lookup_of_update hupd]
    have hbm₁ := hf₁.containsLoan_false_of_lookup hlook_rem
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hbm₁
    exact State.FreshLoan.of_update_removeAbs_ne hlook hupd huniq hne (by simp [Val.containsLoan, hbm₀.1, hbm₁.2]) hf₁)
  have hlook_st : (S_l.stripAbs a).lookup h = some (.borrowMut ℓ₀ v) := by
    change (S_l.Ω.stripAbs a).lookup h = _; rw [State.lookup_stripAbs_ne S_l.Ω hne]; exact hlook
  have hupd_st : (S_l.Ω.stripAbs a).update h (.borrowMut ℓ₁ v) = some (Ω₁.stripAbs a) :=
    State.update_stripAbs_ne hne hupd
  have heval_st := heval.stripAbs_ne hS_l.wf_Ω hS_l.uniqueLoanShr hextra_l hne
    (fun _ hc => containsBorrowShrRes_of_lookup hlook (by simpa [Val.containsBorrowShrRes] using hc))
  obtain ⟨Ω'_r, A_st, pairs, shrPairs, ρ'_r, rfl, hA_st, hrel_st, happly_st, huniq_st, hId_st⟩ := hstep.stripAbs_step
  subst hId_st
  dsimp only [EnvState.stripAbs, EnvState.stepTo, EnvState.findAbs?, EnvState.UniqueAbsAt] at hA_st hrel_st happly_st huniq_st
  rw [State.stripAbs_set] at hA_st hrel_st happly_st huniq_st
  obtain ⟨S'_l, hs_l, hrel'⟩ := endAbstraction_comm_reborrowMutBorrow_ne (S_l := S_l.stripAbs A_st.absId)
    (hS_l.stripAbs_of_extra hextra_l) hlook_st (hfreshLoan.stripAbs _) hupd_st hfreshAnon
    heval_st hsize (huniq.stripAbs_ne hne) hty hne hA_st hrel_st happly_st huniq_st
  exact ⟨S'_l, .ofEndAbs (isEndAbsWithLoans_of_stripAbs hs_l hextra_l), hrel'⟩

end LeanDev.LLBCSharp
