import LeanDev.LLBCSharp.Reorg.EndAbstraction.Reborrow
import LeanDev.LLBCSharp.Reorg.EndSharedLoan
import LeanDev.LLBCSharp.Reorg.EndMutBorrow

namespace LeanDev.LLBCSharp

theorem ReleaseAbsVals.containsLoanShr_false {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω vs Ω') {w : Val} (hw : w ∈ vs) (ℓ : Loan) :
    w.containsLoanShr ℓ = Bool.false := by
  obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hw
  have hperm : (w :: (pre ++ suf)).Perm (pre ++ w :: suf) := List.perm_middle.symm
  have hrel' := hrel.of_perm hperm
  cases hrel' with
  | plain hp _ =>
    have hcon := Val.containsLoan_of_containsLoanShr (v := w) (ℓ := ℓ)
    cases hc : w.containsLoanShr ℓ with
    | false => rfl
    | true =>
      have h := hcon hc
      rw [Val.containsLoan_false_of_hasNoLoansOrBorrows hp ℓ] at h
      contradiction
  | sharedBorrow _ _ => rfl
  | @mutBorrow _ _ ℓ' v' _ u σ τ _ _ _ _ _ hp =>
    have hcon := Val.containsLoan_of_containsLoanShr (v := v') (ℓ := ℓ)
    cases hc : v'.containsLoanShr ℓ with
    | false => exact hc
    | true =>
      have h := hcon hc
      rw [Val.containsLoan_false_of_hasNoLoansOrBorrows
        (Val.hasNoLoansOrBorrows_of_isPlainOrIgnored hp) ℓ] at h
      contradiction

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
    (hlook : Ω.lookup h = some (.loanMut ℓ τ))
    (hA : Ω.findAbs? A.absId = some A)
    (hrel : ReleaseAbsVals (Ω.removeAbs A.absId) A.vals Ω') :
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

/-- `Reorg.endAbstraction` commutes across `StateRel.freshSharedBorrow`. -/
theorem endAbstraction_comm_freshSharedBorrow {Ω_l Ω'_r : State} {h : Hole} {ℓ : Loan} {v : Val}
    {u : Unnamed} {τ : Ty} {A : RegionAbs}
    (hlook : Ω_l.lookup h = some (.loanShr ℓ v))
    (hfreshAnon : Ω_l (.unnamed u) = Option.none)
    (hty : EqUpToRegions v.ty τ)
    (hA : (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals ((Ω_l.set (.unnamed u) (.borrowShr ℓ τ)).removeAbs A.absId) A.vals Ω'_r)
    (huniqA : (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)).UniqueAbsAt A.absId) :
    ∃ Ω'_l, IsEndAbstractionAt A.absId Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  have hA_l : Ω_l.findAbs? A.absId = some A := hA
  have huniqA_l : Ω_l.UniqueAbsAt A.absId := huniqA
  let bound := max u h.root.unnamedId
  obtain ⟨Ω'_min, hmin, hrel_min⟩ :=
    ReleaseAbsVals.exists_min_rel_m hrel_vals bound
  rw [State.removeAbs_set] at hmin
  have hfresh_rem : (Ω_l.removeAbs A.absId) (.unnamed u) = Option.none := hfreshAnon
  obtain ⟨Ω'_l, hmin_l, rfl⟩ :=
    hmin.pullback_set hfresh_rem (Nat.le_max_left u h.root.unnamedId)
  have hrel_vals_l := hmin_l.to_releaseAbsVals
  have hne : h.root.absId? ≠ some A.absId :=
    Hole.root_absId?_ne_some_of_lookup_loanShr hlook hA_l hrel_vals_l
  have hlook_rem : (Ω_l.removeAbs A.absId).lookup h = some (.loanShr ℓ v) := by
    rw [State.lookup_removeAbs_ne_root Ω_l hne, hlook]
  have hlook'_l : Ω'_l.lookup h = some (.loanShr ℓ v) := by
    rw [hmin_l.lookup_eq (Nat.le_max_right u h.root.unnamedId), hlook_rem]
  have hfresh'_l : Ω'_l (.unnamed u) = Option.none := by
    rw [hmin_l.apply_le_bound (id := .unnamed u) (Nat.le_max_left u h.root.unnamedId)]
    exact hfreshAnon
  refine ⟨Ω'_l, .step hA_l hrel_vals_l huniqA_l, ?_⟩
  exact StateRelM.trans₀ (StateRelM.freshSharedBorrow hlook'_l hfresh'_l hty) hrel_min

/-- `Reorg.endAbstraction` commutes across `StateRel.freshMutLoan`. -/
theorem endAbstraction_comm_freshMutLoan {Ω_l Ω₁ Ω'_r : State} {h : Hole} {v : Val}
    {ℓ : Loan} {τ : Ty} {u : Unnamed} {A : RegionAbs}
    (hlook : Ω_l.lookup h = some v)
    (hfreshLoan : Ω_l.FreshLoan ℓ)
    (hupd : Ω_l.update h (.loanMut ℓ τ) = some Ω₁)
    (hfreshAnon : Ω₁ (.unnamed u) = Option.none)
    (hsize : v.sizeof = τ.sizeof)
    (hnotInShr : h.insideSharedValue = Bool.false)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hty : EqUpToRegions (stateValTy Ω_l v) τ)
    (hA : (Ω₁.set (.unnamed u) (.borrowMut ℓ v)).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals ((Ω₁.set (.unnamed u) (.borrowMut ℓ v)).removeAbs A.absId) A.vals Ω'_r)
    (huniqA : (Ω₁.set (.unnamed u) (.borrowMut ℓ v)).UniqueAbsAt A.absId) :
    ∃ Ω'_l, IsEndAbstractionAt A.absId Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  have hne : h.root.absId? ≠ some A.absId :=
    Hole.root_absId?_ne_some_of_not_insideAbs hnotInAbs A.absId
  have hA₁ : Ω₁.findAbs? A.absId = some A := hA
  have hA_l : Ω_l.findAbs? A.absId = some A := by
    rwa [State.findAbs?_of_update_ne_root_absId hne hupd] at hA₁
  have huniqA_l : Ω_l.UniqueAbsAt A.absId :=
    State.uniqueAbsAt_of_update_inv hupd huniqA
  let bound := max (Ω_l.removeAbs A.absId).maxSym (max u h.root.unnamedId)
  obtain ⟨Ω'_min, hmin, hrel_min⟩ :=
    ReleaseAbsVals.exists_min_rel_m hrel_vals bound
  rw [State.removeAbs_set] at hmin
  obtain ⟨Ω₁'_l, hmin₁, rfl⟩ :=
    hmin.pullback_set hfreshAnon
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have hupd_rem : (Ω_l.removeAbs A.absId).update h (.loanMut ℓ τ) = some (Ω₁.removeAbs A.absId) :=
    State.update_removeAbs_ne_root hne hupd
  have hlook_rem : (Ω_l.removeAbs A.absId).lookup h = some v := by
    rw [State.lookup_removeAbs_ne_root Ω_l hne, hlook]
  obtain ⟨Ω'_l, hmin_l, hupd_l'⟩ :=
    hmin₁.pullback_update hupd_rem
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      (fun σ' hgt _ => State.freshSym_of_maxSym_lt (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hgt))
  have hlook_l' : Ω'_l.lookup h = some v := by
    rw [hmin_l.lookup_eq (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)), hlook_rem]
  have hfresh_l' : Ω₁'_l (.unnamed u) = Option.none := by
    rw [hmin₁.apply_le_bound (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))]
    exact hfreshAnon
  have ⟨hA_mem, _⟩ := State.mem_abs_of_findAbs? hA_l
  have hvs : ∀ w ∈ A.vals, w.containsLoan ℓ = Bool.false :=
    fun w hw => State.FreshLoan.containsLoan_false_of_mem_abs hfreshLoan hA_mem hw
  have hfreshLoan_l' : Ω'_l.FreshLoan ℓ :=
    ReleaseAbsValsMin.freshLoan hmin_l hvs (hfreshLoan.of_removeAbs A.absId)
  refine ⟨Ω'_l, .step hA_l hmin_l.to_releaseAbsVals huniqA_l, ?_⟩
  exact StateRelM.trans₀
    (StateRelM.freshMutLoan hlook_l' hfreshLoan_l' hupd_l' hfresh_l' hsize hnotInShr hnotInAbs hty)
    hrel_min

theorem ReleaseAbsVals.hasNoLoansOrBorrows_of_mem_of_hasNoBorrows {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω vs Ω') {w : Val} (hw : w ∈ vs)
    (hnobor : w.hasNoBorrows = Bool.true) :
    w.hasNoLoansOrBorrows = Bool.true := by
  obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hw
  have hperm : (w :: (pre ++ suf)).Perm (pre ++ w :: suf) := List.perm_middle.symm
  have hrel' := hrel.of_perm hperm
  cases hrel' with
  | plain hp _ => exact hp
  | sharedBorrow _ _ => simp [Val.hasNoBorrows] at hnobor
  | mutBorrow _ _ _ _ _ _ => simp [Val.hasNoBorrows] at hnobor

/-- `Reorg.endAbstraction` commutes across `StateRel.absDeconstructPair`. -/
theorem endAbstraction_comm_absDeconstructPair {Ω_l Ω'_r : State} {A_dec A : RegionAbs}
    {v₀ v₁ : Val} {pre suf : List Val}
    (hA_dec : Ω_l.findAbs? A_dec.absId = some A_dec)
    (hvals : A_dec.vals = pre ++ [.pair v₀ v₁] ++ suf)
    (hplain₀ : v₀.hasNoBorrows = Bool.true)
    (hplain₁ : v₁.hasNoBorrows = Bool.true)
    (huniq_dec : Ω_l.UniqueAbsAt A_dec.absId)
    (hA : (Ω_l.updateAbsVals A_dec.absId (pre ++ [v₀, v₁] ++ suf)).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals ((Ω_l.updateAbsVals A_dec.absId (pre ++ [v₀, v₁] ++ suf)).removeAbs A.absId) A.vals Ω'_r)
    (huniqA : (Ω_l.updateAbsVals A_dec.absId (pre ++ [v₀, v₁] ++ suf)).UniqueAbsAt A.absId) :
    ∃ Ω'_l, IsEndAbstractionAt A.absId Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  by_cases hEq_id : A.absId = A_dec.absId
  · have hA_eq : A = { A_dec with vals := pre ++ [v₀, v₁] ++ suf } := by
      rw [hEq_id, State.findAbs?_updateAbsVals_self hA_dec] at hA
      exact (Option.some.inj hA).symm
    have hrem_eq : (Ω_l.updateAbsVals A_dec.absId (pre ++ [v₀, v₁] ++ suf)).removeAbs A.absId =
        Ω_l.removeAbs A_dec.absId := by
      rw [hEq_id]
      exact State.removeAbs_updateAbsVals_self Ω_l A_dec.absId (pre ++ [v₀, v₁] ++ suf)
    rw [hrem_eq, hA_eq] at hrel_vals
    have hplain₀_nlb : v₀.hasNoLoansOrBorrows = Bool.true :=
      hrel_vals.hasNoLoansOrBorrows_of_mem_of_hasNoBorrows (by simp) hplain₀
    have hplain₁_nlb : v₁.hasNoLoansOrBorrows = Bool.true :=
      hrel_vals.hasNoLoansOrBorrows_of_mem_of_hasNoBorrows (by simp) hplain₁
    have hplain_pair : (Val.pair v₀ v₁).hasNoLoansOrBorrows = Bool.true := by
      simp [Val.hasNoLoansOrBorrows, hplain₀_nlb, hplain₁_nlb]
    have hrel_vals_l : ReleaseAbsVals (Ω_l.removeAbs A_dec.absId) A_dec.vals Ω'_r := by
      rw [hvals]
      have h1 : ReleaseAbsVals (Ω_l.removeAbs A_dec.absId) (pre ++ [v₀, v₁] ++ suf) Ω'_r ↔
                ReleaseAbsVals (Ω_l.removeAbs A_dec.absId) (pre ++ suf) Ω'_r := by
        have h_cons : pre ++ [v₀, v₁] ++ suf = pre ++ [v₀] ++ ([v₁] ++ suf) := by simp
        rw [h_cons, ReleaseAbsVals.insert_plain_iff hplain₀_nlb, ← List.append_assoc]
        exact ReleaseAbsVals.insert_plain_iff hplain₁_nlb
      have h2 : ReleaseAbsVals (Ω_l.removeAbs A_dec.absId) (pre ++ [.pair v₀ v₁] ++ suf) Ω'_r ↔
                ReleaseAbsVals (Ω_l.removeAbs A_dec.absId) (pre ++ suf) Ω'_r :=
        ReleaseAbsVals.insert_plain_iff hplain_pair
      exact h2.mpr (h1.mp hrel_vals)
    exact ⟨Ω'_r, .step hA_dec hrel_vals_l huniq_dec, .refl Ω'_r⟩
  · have hA_l : Ω_l.findAbs? A.absId = some A := by
      rwa [State.findAbs?_updateAbsVals_ne Ω_l hEq_id] at hA
    have huniqA_l : Ω_l.UniqueAbsAt A.absId :=
      (State.uniqueAbsAt_updateAbsVals Ω_l A_dec.absId _ A.absId).mp huniqA
    let bound := (Ω_l.removeAbs A.absId).maxSym
    obtain ⟨Ω'_min, hmin, hrel_min⟩ :=
      ReleaseAbsVals.exists_min_rel_m hrel_vals bound
    rw [State.removeAbs_updateAbsVals_ne Ω_l (Ne.symm hEq_id)] at hmin
    let Ω'_l : State := { Ω'_min with abs := (Ω_l.removeAbs A.absId).abs }
    have hmin_l : ReleaseAbsValsMin bound (Ω_l.removeAbs A.absId) A.vals Ω'_l :=
      hmin.with_abs_of_maxSym_le (Nat.le_refl bound)
    have hA_dec' : Ω'_l.findAbs? A_dec.absId = some A_dec := by
      change (Ω_l.removeAbs A.absId).findAbs? A_dec.absId = some A_dec
      rw [State.findAbs?_removeAbs_ne Ω_l (Ne.symm hEq_id)]
      exact hA_dec
    have hupd_eq : Ω'_l.updateAbsVals A_dec.absId (pre ++ [v₀, v₁] ++ suf) = Ω'_min := by
      apply State.ext
      · intro id'; rfl
      · simp only [State.updateAbsVals, Ω'_l]
        exact hmin.abs_eq.symm
    refine ⟨Ω'_l, .step hA_l hmin_l.to_releaseAbsVals huniqA_l, ?_⟩
    have hstep := StateRelM.absDeconstructPair hA_dec' hvals hplain₀ hplain₁ (huniq_dec.removeAbs A.absId)
    rw [hupd_eq] at hstep
    exact StateRelM.trans₀ hstep hrel_min

/-- `Reorg.endAbstraction` commutes across `StateRel.absDeconstructSum`. -/
theorem endAbstraction_comm_absDeconstructSum {Ω_l Ω'_r : State} {A_dec A : RegionAbs}
    {w v : Val} {τ : Ty} {pre suf : List Val}
    (hA_dec : Ω_l.findAbs? A_dec.absId = some A_dec)
    (hw : w = .left v τ ∨ w = .right v τ)
    (hvals : A_dec.vals = pre ++ [w] ++ suf)
    (hplain : v.hasNoBorrows = Bool.true)
    (huniq_dec : Ω_l.UniqueAbsAt A_dec.absId)
    (hA : (Ω_l.updateAbsVals A_dec.absId (pre ++ [v] ++ suf)).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals ((Ω_l.updateAbsVals A_dec.absId (pre ++ [v] ++ suf)).removeAbs A.absId) A.vals Ω'_r)
    (huniqA : (Ω_l.updateAbsVals A_dec.absId (pre ++ [v] ++ suf)).UniqueAbsAt A.absId) :
    ∃ Ω'_l, IsEndAbstractionAt A.absId Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  by_cases hEq_id : A.absId = A_dec.absId
  · have hA_eq : A = { A_dec with vals := pre ++ [v] ++ suf } := by
      rw [hEq_id, State.findAbs?_updateAbsVals_self hA_dec] at hA
      exact (Option.some.inj hA).symm
    have hrem_eq : (Ω_l.updateAbsVals A_dec.absId (pre ++ [v] ++ suf)).removeAbs A.absId =
        Ω_l.removeAbs A_dec.absId := by
      rw [hEq_id]
      exact State.removeAbs_updateAbsVals_self Ω_l A_dec.absId (pre ++ [v] ++ suf)
    rw [hrem_eq, hA_eq] at hrel_vals
    have hplain_nlb : v.hasNoLoansOrBorrows = Bool.true :=
      hrel_vals.hasNoLoansOrBorrows_of_mem_of_hasNoBorrows (by simp) hplain
    have hplain_w : w.hasNoLoansOrBorrows = Bool.true := by
      rcases hw with rfl | rfl <;> simp [Val.hasNoLoansOrBorrows, hplain_nlb]
    have hrel_vals_l : ReleaseAbsVals (Ω_l.removeAbs A_dec.absId) A_dec.vals Ω'_r := by
      rw [hvals]
      have h1 : ReleaseAbsVals (Ω_l.removeAbs A_dec.absId) (pre ++ [v] ++ suf) Ω'_r ↔
                ReleaseAbsVals (Ω_l.removeAbs A_dec.absId) (pre ++ suf) Ω'_r :=
        ReleaseAbsVals.insert_plain_iff hplain_nlb
      have h2 : ReleaseAbsVals (Ω_l.removeAbs A_dec.absId) (pre ++ [w] ++ suf) Ω'_r ↔
                ReleaseAbsVals (Ω_l.removeAbs A_dec.absId) (pre ++ suf) Ω'_r :=
        ReleaseAbsVals.insert_plain_iff hplain_w
      exact h2.mpr (h1.mp hrel_vals)
    exact ⟨Ω'_r, .step hA_dec hrel_vals_l huniq_dec, .refl Ω'_r⟩
  · have hA_l : Ω_l.findAbs? A.absId = some A := by
      rwa [State.findAbs?_updateAbsVals_ne Ω_l hEq_id] at hA
    have huniqA_l : Ω_l.UniqueAbsAt A.absId :=
      (State.uniqueAbsAt_updateAbsVals Ω_l A_dec.absId _ A.absId).mp huniqA
    let bound := (Ω_l.removeAbs A.absId).maxSym
    obtain ⟨Ω'_min, hmin, hrel_min⟩ :=
      ReleaseAbsVals.exists_min_rel_m hrel_vals bound
    rw [State.removeAbs_updateAbsVals_ne Ω_l (Ne.symm hEq_id)] at hmin
    let Ω'_l : State := { Ω'_min with abs := (Ω_l.removeAbs A.absId).abs }
    have hmin_l : ReleaseAbsValsMin bound (Ω_l.removeAbs A.absId) A.vals Ω'_l :=
      hmin.with_abs_of_maxSym_le (Nat.le_refl bound)
    have hA_dec' : Ω'_l.findAbs? A_dec.absId = some A_dec := by
      change (Ω_l.removeAbs A.absId).findAbs? A_dec.absId = some A_dec
      rw [State.findAbs?_removeAbs_ne Ω_l (Ne.symm hEq_id)]
      exact hA_dec
    have hupd_eq : Ω'_l.updateAbsVals A_dec.absId (pre ++ [v] ++ suf) = Ω'_min := by
      apply State.ext
      · intro id'; rfl
      · simp only [State.updateAbsVals, Ω'_l]
        exact hmin.abs_eq.symm
    refine ⟨Ω'_l, .step hA_l hmin_l.to_releaseAbsVals huniqA_l, ?_⟩
    have hstep := StateRelM.absDeconstructSum hA_dec' hw hvals hplain (huniq_dec.removeAbs A.absId)
    rw [hupd_eq] at hstep
    exact StateRelM.trans₀ hstep hrel_min

/-- `Reorg.endAbstraction` commutes across `StateRel.freshSharedLoan`. -/
theorem endAbstraction_comm_freshSharedLoan {Ω_l Ω_r Ω'_r : State} {h : Hole} {v : Val}
    {ℓ : Loan} {A : RegionAbs}
    (hlook : Ω_l.lookup h = some v)
    (hfreshLoan : Ω_l.FreshLoan ℓ)
    (hupd : Ω_l.update h (.loanShr ℓ v) = some Ω_r)
    (hnotLoanShr : ∀ ℓ₀ w, v ≠ .loanShr ℓ₀ w)
    (huniq : h.UniqueAbsIn Ω_l)
    (hnotStepShr : ∀ h', h ≠ .step h' .loanShr)
    (hcan : v.canTakeImmBor = Bool.true)
    (hA : Ω_r.findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals (Ω_r.removeAbs A.absId) A.vals Ω'_r)
    (huniqA : Ω_r.UniqueAbsAt A.absId) :
    ∃ Ω'_l, IsEndAbstractionAt A.absId Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  have hlook_r : Ω_r.lookup h = some (.loanShr ℓ v) := State.lookup_of_update hupd
  have hne : h.root.absId? ≠ some A.absId :=
    Hole.root_absId?_ne_some_of_lookup_loanShr hlook_r hA hrel_vals
  have hA_l : Ω_l.findAbs? A.absId = some A := by
    rwa [State.findAbs?_of_update_ne_root_absId hne hupd] at hA
  have huniqA_l : Ω_l.UniqueAbsAt A.absId :=
    State.uniqueAbsAt_of_update_inv hupd huniqA
  let bound := max (Ω_l.removeAbs A.absId).maxSym h.root.unnamedId
  obtain ⟨Ω'_min, hmin, hrel_min⟩ :=
    ReleaseAbsVals.exists_min_rel_m hrel_vals bound
  have hupd_rem : (Ω_l.removeAbs A.absId).update h (.loanShr ℓ v) = some (Ω_r.removeAbs A.absId) :=
    State.update_removeAbs_ne_root hne hupd
  have hlook_rem : (Ω_l.removeAbs A.absId).lookup h = some v := by
    rw [State.lookup_removeAbs_ne_root Ω_l hne, hlook]
  obtain ⟨Ω'_l, hmin_l, hupd_l'⟩ :=
    hmin.pullback_update hupd_rem
      (Nat.le_max_right _ _)
      (fun σ' hgt _ => State.freshSym_of_maxSym_lt (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hgt))
  have hlook_l' : Ω'_l.lookup h = some v := by
    rw [hmin_l.lookup_eq (Nat.le_max_right _ _), hlook_rem]
  have ⟨hA_mem, _⟩ := State.mem_abs_of_findAbs? hA_l
  have hvs : ∀ w ∈ A.vals, w.containsLoan ℓ = Bool.false :=
    fun w hw => State.FreshLoan.containsLoan_false_of_mem_abs hfreshLoan hA_mem hw
  have hfreshLoan_l' : Ω'_l.FreshLoan ℓ :=
    ReleaseAbsValsMin.freshLoan hmin_l hvs (hfreshLoan.of_removeAbs A.absId)
  have huniq_l' : h.UniqueAbsIn Ω'_l := by
    have huniq_rem := huniq.removeAbs A.absId
    unfold Hole.UniqueAbsIn at huniq_rem ⊢
    revert huniq_rem
    cases h.absId? with
    | none => intro _; trivial
    | some a =>
      intro huniq_rem
      change (Ω'_l.abs.countP _) ≤ 1
      rw [hmin_l.abs_eq]
      exact huniq_rem
  refine ⟨Ω'_l, .step hA_l hmin_l.to_releaseAbsVals huniqA_l, ?_⟩
  exact StateRelM.trans₀
    (StateRelM.freshSharedLoan hlook_l' hfreshLoan_l' hupd_l' hnotLoanShr huniq_l' hnotStepShr hcan)
    hrel_min

theorem ReleaseAbsVals.not_mem_reborrowSharedLoan_abs
    {Ω : State} {absId : AbsId} {regions : List RegionVar} {ℓ₁ ℓ₀ : Loan} {τ : Ty} {v_keep : Val}
    {A : RegionAbs} {Ω' : State}
    (hA : A = { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ τ, .loanShr ℓ₀ v_keep] })
    (hrel : ReleaseAbsVals Ω A.vals Ω') : False := by
  have hmem : Val.loanShr ℓ₀ v_keep ∈ A.vals := by rw [hA]; simp
  exact ReleaseAbsVals.not_loanShr_mem hrel hmem

theorem ReleaseAbsVals.not_mem_reborrowSharedBorrow_abs
    {Ω : State} {absId : AbsId} {regions : List RegionVar} {ℓ₀ ℓ₁ : Loan} {τ : Ty} {v_fresh : Val}
    {A : RegionAbs} {Ω' : State}
    (hA : A = { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ τ, .loanShr ℓ₁ v_fresh] })
    (hrel : ReleaseAbsVals Ω A.vals Ω') : False := by
  have hmem : Val.loanShr ℓ₁ v_fresh ∈ A.vals := by rw [hA]; simp
  exact ReleaseAbsVals.not_loanShr_mem hrel hmem

/-- `Reorg.endAbstraction` commutes across `StateRel.toSymbolic` when `h.root.absId? ≠ some A.absId`. -/
theorem endAbstraction_comm_toSymbolic_ne {Ω_l Ω_r Ω'_r : State} {h : Hole} {v : Val}
    {σ : SymId} {τ : Ty} {A : RegionAbs}
    (hlook : Ω_l.lookup h = some v)
    (hplain : v.isPlainVal = Bool.true)
    (hfresh : Ω_l.FreshSym σ)
    (hupd : Ω_l.update h (.sym σ τ) = some Ω_r)
    (hsize : v.sizeof = τ.sizeof)
    (hty : v.ty = τ)
    (huniq_sym : h.UniqueAbsIn Ω_l)
    (hne : h.root.absId? ≠ some A.absId)
    (hA : Ω_r.findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals (Ω_r.removeAbs A.absId) A.vals Ω'_r)
    (huniqA : Ω_r.UniqueAbsAt A.absId) :
    ∃ Ω'_l, IsEndAbstractionAt A.absId Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  have hA_l : Ω_l.findAbs? A.absId = some A := by
    rwa [State.findAbs?_of_update_ne_root_absId hne hupd] at hA
  have huniqA_l : Ω_l.UniqueAbsAt A.absId := State.uniqueAbsAt_of_update_inv hupd huniqA
  let bound := max (Ω_l.removeAbs A.absId).maxSym (max σ h.root.unnamedId)
  obtain ⟨Ω'_min, hmin, hrel_min⟩ :=
    ReleaseAbsVals.exists_min_rel_m hrel_vals bound
  have hupd_rem : (Ω_l.removeAbs A.absId).update h (.sym σ τ) = some (Ω_r.removeAbs A.absId) :=
    State.update_removeAbs_ne_root hne hupd
  have hlook_rem : (Ω_l.removeAbs A.absId).lookup h = some v := by
    rw [State.lookup_removeAbs_ne_root Ω_l hne, hlook]
  obtain ⟨Ω'_l, hrel_l_min, hupd_l'⟩ :=
    hmin.pullback_update hupd_rem
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      (fun σ' hgt _ => State.freshSym_of_maxSym_lt (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hgt))
  have hlook_l' : Ω'_l.lookup h = some v := by
    rw [hrel_l_min.lookup_eq (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)), hlook_rem]
  have hfresh_l' : Ω'_l.FreshSym σ :=
    hrel_l_min.freshSym_of_le_bound
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      (hfresh.of_removeAbs A.absId)
  have huniq_sym' : h.UniqueAbsIn Ω'_l :=
    (hrel_l_min.uniqueAbsIn_iff h).mpr (huniq_sym.removeAbs A.absId)
  refine ⟨Ω'_l, .step hA_l hrel_l_min.to_releaseAbsVals huniqA_l, ?_⟩
  exact StateRelM.trans₀ (StateRelM.toSymbolic hlook_l' hplain hfresh_l' hupd_l' hsize hty huniq_sym') hrel_min

/-- `Reorg.endAbstraction` commutes across `StateRel.toSymbolic` when `h.root.absId? = some A.absId`. -/
theorem endAbstraction_comm_toSymbolic_in_abs
    {Ω_l Ω_r Ω'_r : State} {h : Hole} {v : Val} {σ : SymId} {τ : Ty} {A : RegionAbs}
    (hlook : Ω_l.lookup h = some v)
    (hplain : v.isPlainVal = Bool.true)
    (_hfresh : Ω_l.FreshSym σ)
    (hupd : Ω_l.update h (.sym σ τ) = some Ω_r)
    (hsize : v.sizeof = τ.sizeof)
    (hty : v.ty = τ)
    (_huniq_sym : h.UniqueAbsIn Ω_l)
    (hroot : h.root.absId? = some A.absId)
    (hA : Ω_r.findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals (Ω_r.removeAbs A.absId) A.vals Ω'_r)
    (huniqA : Ω_r.UniqueAbsAt A.absId) :
    ∃ Ω'_l, IsEndAbstractionAt A.absId Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  have huniqA_l : Ω_l.UniqueAbsAt A.absId := State.uniqueAbsAt_of_update_inv hupd huniqA
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  cases hr : h.root with
  | id i =>
    rw [hr] at hroot
    simp [HoleRoot.absId?] at hroot
  | abs absId₀ idx =>
    rw [hr] at hroot h_eq
    simp only [HoleRoot.absId?, Option.some.injEq] at hroot
    rw [hroot] at h_eq
    simp only [Hole.ofRoot] at h_eq
    rw [h_eq] at hlook hupd
    cases hlook₀ : Ω_l.lookup (.abs A.absId idx) with
    | none =>
      rw [State.lookup_append_none hlook₀] at hlook
      contradiction
    | some w_l =>
      rw [State.lookup_append hlook₀] at hlook
      obtain ⟨w_r, hw_upd, hupd₀⟩ := State.update_append_inv hlook₀ vh hupd
      simp only [State.lookup] at hlook₀
      simp only [State.update] at hupd₀
      cases hA_l : Ω_l.findAbs? A.absId with
      | none => simp [hA_l] at hlook₀
      | some A_l =>
        simp only [hA_l] at hlook₀ hupd₀
        have hlt : idx < A_l.vals.length := (List.getElem?_eq_some_iff.mp hlook₀).1
        simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd₀
        subst hupd₀
        have hA_eq : A = { A_l with vals := A_l.vals.set idx w_r } := by
          have hfind' := findAbs?_updateAbsVals_eq hA_l (A_l.vals.set idx w_r)
          rw [hfind'] at hA
          exact (Option.some.inj hA).symm
        have hId_l : A_l.absId = A.absId := by
          simp only [State.findAbs?] at hA_l
          exact eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == A.absId) hA_l)
        have hrel_vals' : ReleaseAbsVals (Ω_l.removeAbs A.absId) (A_l.vals.set idx w_r) Ω'_r := by
          rw [State.removeAbs_updateAbsVals_self, hA_eq] at hrel_vals
          simpa [hId_l] using hrel_vals
        have hrel_l : ReleaseAbsVals (Ω_l.removeAbs A_l.absId) A_l.vals Ω'_r := by
          rw [hId_l]
          exact ReleaseAbsVals.of_set_update_sym hlook₀ hlook hplain hw_upd hsize hty hrel_vals'
        exact ⟨Ω'_r, .step (hId_l ▸ hA_l) hrel_l (hId_l ▸ huniqA_l), .refl Ω'_r⟩

/-- `Reorg.endAbstraction` commutes across `StateRel.moveValue`. -/
theorem endAbstraction_comm_moveValue {Ω_l Ω₁ Ω'_r : State} {h : Hole} {v : Val}
    {u : Unnamed} {τ : Ty} {A : RegionAbs}
    (hlook : Ω_l.lookup h = some v)
    (hnoOuterLoan : v.hasOuterLoan = Bool.false)
    (hnotInBor : h.insideBorrowedValue = Bool.false)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hupd : Ω_l.update h (.bot τ) = some Ω₁)
    (hfresh : Ω₁ (.unnamed u) = Option.none)
    (hsize : v.sizeof = τ.sizeof)
    (hnotBot : v.isBot = Bool.false)
    (hty : EqUpToRegions (stateValTy Ω_l v) τ)
    (hA : (Ω₁.set (.unnamed u) v).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals ((Ω₁.set (.unnamed u) v).removeAbs A.absId) A.vals Ω'_r)
    (huniqA : (Ω₁.set (.unnamed u) v).UniqueAbsAt A.absId) :
    ∃ Ω'_l, IsEndAbstractionAt A.absId Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  have hne : h.root.absId? ≠ some A.absId :=
    Hole.root_absId?_ne_some_of_not_insideAbs hnotInAbs A.absId
  have hA₁ : Ω₁.findAbs? A.absId = some A := hA
  have hA_l : Ω_l.findAbs? A.absId = some A := by
    rwa [State.findAbs?_of_update_ne_root_absId hne hupd] at hA₁
  have huniqA_l : Ω_l.UniqueAbsAt A.absId :=
    State.uniqueAbsAt_of_update_inv hupd huniqA
  let bound := max (Ω_l.removeAbs A.absId).maxSym (max u h.root.unnamedId)
  obtain ⟨Ω'_min, hmin, hrel_min⟩ :=
    ReleaseAbsVals.exists_min_rel_m hrel_vals bound
  rw [State.removeAbs_set] at hmin
  obtain ⟨Ω₁'_l, hmin₁, rfl⟩ :=
    hmin.pullback_set hfresh
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have hupd_rem : (Ω_l.removeAbs A.absId).update h (.bot τ) = some (Ω₁.removeAbs A.absId) :=
    State.update_removeAbs_ne_root hne hupd
  have hlook_rem : (Ω_l.removeAbs A.absId).lookup h = some v := by
    rw [State.lookup_removeAbs_ne_root Ω_l hne, hlook]
  obtain ⟨Ω'_l, hmin_l, hupd_l'⟩ :=
    hmin₁.pullback_update hupd_rem
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      (fun σ' hgt _ => State.freshSym_of_maxSym_lt (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hgt))
  have hlook_l' : Ω'_l.lookup h = some v := by
    rw [hmin_l.lookup_eq (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)), hlook_rem]
  have hfresh_l' : Ω₁'_l (.unnamed u) = Option.none := by
    rw [hmin₁.apply_le_bound (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))]
    exact hfresh
  refine ⟨Ω'_l, .step hA_l hmin_l.to_releaseAbsVals huniqA_l, ?_⟩
  exact StateRelM.trans₀
    (StateRelM.moveValue hlook_l' hnoOuterLoan hnotInBor hnotInAbs hupd_l' hfresh_l' hsize hnotBot hty)
    hrel_min

/-- `Reorg.endAbstraction` commutes across `StateRel.toAbs` when `∀ B ∈ As, B.absId ≠ A.absId`. -/
theorem endAbstraction_comm_toAbs_not_mem {Ω_l Ω'_r : State} {u : Unnamed} {v : Val}
    {As : List RegionAbs} {A : RegionAbs}
    (hlook : Ω_l (.unnamed u) = some v)
    (htoAbs : ToAbs v As)
    (hnodup : (As.map RegionAbs.absId).Nodup)
    (hfresh : ∀ B ∈ As, Ω_l.FreshAbsId B.absId)
    (hne : ∀ B ∈ As, B.absId ≠ A.absId)
    (hA : ((Ω_l.erase (.unnamed u)).pushAbsList As).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals (((Ω_l.erase (.unnamed u)).pushAbsList As).removeAbs A.absId) A.vals Ω'_r)
    (huniqA : ((Ω_l.erase (.unnamed u)).pushAbsList As).UniqueAbsAt A.absId) :
    ∃ Ω'_l, IsEndAbstractionAt A.absId Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  have hA_l : Ω_l.findAbs? A.absId = some A := by
    simp only [State.findAbs?, State.pushAbsList, State.erase_abs] at hA
    rw [List.find?_append] at hA
    cases hfind : Ω_l.findAbs? A.absId with
    | some B =>
      simp only [State.findAbs?] at hfind
      rw [hfind] at hA
      simpa [State.findAbs?, hfind] using hA
    | none =>
      simp only [State.findAbs?] at hfind
      rw [hfind, Option.none_or] at hA
      have hmem := List.mem_of_find?_eq_some hA
      have hEq : A.absId = A.absId := rfl
      exact False.elim (hne A hmem hEq)
  have huniqA_l : Ω_l.UniqueAbsAt A.absId := State.uniqueAbsAt_of_pushAbsList huniqA
  let bound := max u v.maxSym
  obtain ⟨Ω'_min, hmin, hrel_min⟩ :=
    ReleaseAbsVals.exists_min_rel_m hrel_vals bound
  rw [State.removeAbs_pushAbsList_of_not_mem _ hne, State.removeAbs_erase] at hmin
  let Ω_erased := (Ω_l.removeAbs A.absId).erase (.unnamed u)
  let Ω'_erased : State := { Ω'_min with abs := Ω_erased.abs }
  have hmin_erased : ReleaseAbsValsMin bound Ω_erased A.vals Ω'_erased :=
    hmin.with_abs (fun _ _ ⟨B, hB, hcon⟩ => ⟨B, List.mem_append_left As hB, hcon⟩)
  have hmin_set : ReleaseAbsValsMin bound (Ω_erased.set (.unnamed u) v) A.vals
      (Ω'_erased.set (.unnamed u) v) :=
    hmin_erased.set_comm (id := .unnamed u) (v₀ := v)
      (Nat.le_max_left u v.maxSym)
      (Nat.le_max_right u v.maxSym)
  have hlook_rem : (Ω_l.removeAbs A.absId) (.unnamed u) = some v := hlook
  have hset_eq : Ω_erased.set (.unnamed u) v = Ω_l.removeAbs A.absId :=
    State.set_erase_of_eq hlook_rem
  rw [hset_eq] at hmin_set
  let Ω'_l := Ω'_erased.set (.unnamed u) v
  have hlook'_l : Ω'_l (.unnamed u) = some v := State.set_self _ _ _
  have herase'_l : Ω'_l.erase (.unnamed u) = Ω'_erased := by
    apply State.erase_set_of_none
    rw [hmin_erased.apply_le_bound (id := .unnamed u) (Nat.le_max_left u v.maxSym)]
    exact State.erase_self _ _
  have hpush_eq : (Ω'_l.erase (.unnamed u)).pushAbsList As = Ω'_min := by
    rw [herase'_l]
    apply State.ext
    · intro id'; rfl
    · simp only [State.pushAbsList, Ω'_erased, Ω_erased, State.erase_abs]
      exact hmin.abs_eq.symm
  have hfresh'_l : ∀ B ∈ As, Ω'_l.FreshAbsId B.absId := by
    intro B hB
    exact (hfresh B hB).of_removeAbs A.absId
  refine ⟨Ω'_l, .step hA_l hmin_set.to_releaseAbsVals huniqA_l, ?_⟩
  have hstep_toAbs := StateRelM.toAbs hlook'_l htoAbs hnodup hfresh'_l
  rw [hpush_eq] at hstep_toAbs
  exact StateRelM.trans₀ hstep_toAbs hrel_min

theorem endAbstraction_comm_toAbs_mem
    {Ω_l Ω'_r : State} {u : Unnamed} {v : Val} {As : List RegionAbs} {A : RegionAbs}
    (hlook : Ω_l (.unnamed u) = some v)
    (htoAbs : ToAbs v As)
    (_hnodup : (As.map RegionAbs.absId).Nodup)
    (hfresh : ∀ B ∈ As, Ω_l.FreshAbsId B.absId)
    (hnot_ne : ¬ ∀ B ∈ As, B.absId ≠ A.absId)
    (hA : ((Ω_l.erase (.unnamed u)).pushAbsList As).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals (((Ω_l.erase (.unnamed u)).pushAbsList As).removeAbs A.absId) A.vals Ω'_r) :
    StateRelM 0 Ω_l Ω'_r := by
  have hex : ∃ B ∈ As, B.absId = A.absId :=
    Classical.byContradiction fun hall =>
      hnot_ne (fun B hB hEq => hall ⟨B, hB, hEq⟩)
  obtain ⟨B₀, hB₀_mem, hB₀_id⟩ := hex
  have hfreshA : Ω_l.FreshAbsId A.absId := hB₀_id ▸ hfresh B₀ hB₀_mem
  have hmemA : A ∈ As := by
    simp only [State.findAbs?, State.pushAbsList, State.erase_abs, List.find?_append] at hA
    have hnone : Ω_l.abs.find? (fun B => B.absId == A.absId) = Option.none := by
      rw [List.find?_eq_none]
      intro C hC hEq
      exact hfreshA ⟨C, hC, eq_of_beq hEq⟩
    rw [hnone, Option.none_or] at hA
    exact List.mem_of_find?_eq_some hA
  let As' := As.filter (fun B => B.absId != A.absId)
  let Ω_base := (Ω_l.erase (.unnamed u)).pushAbsList As'
  have hrem_eq : ((Ω_l.erase (.unnamed u)).pushAbsList As).removeAbs A.absId = Ω_base :=
    State.removeAbs_pushAbsList_eq hfreshA
  rw [hrem_eq] at hrel_vals
  have hfresh' : ∀ B ∈ As', Ω_l.FreshAbsId B.absId :=
    fun B hB => hfresh B (List.mem_filter.mp hB).1
  have hnoShrA : ∀ ℓ y, .loanShr ℓ y ∉ A.vals :=
    fun ℓ y h => ReleaseAbsVals.not_loanShr_mem hrel_vals h
  have hnoMutA : ∀ ℓ τ', .loanMut ℓ τ' ∉ A.vals :=
    fun ℓ τ' h => ReleaseAbsVals.not_loanMut_mem hrel_vals h
  rcases htoAbs.extract_mem hmemA hnoShrA hnoMutA with
    ⟨hvals, hto'⟩ |
    ⟨vh, ℓ, τ, hvals, hlook_vh, hnoBor_vh, hupd_to⟩ |
    ⟨vh, ℓ, w, τ, vs_rest, hvals, hrest_plain, hlook_vh, hw_plain, hw_size, hw_ty, hnoBor_vh, hupd_to⟩
  · -- Case 1: `A` held only plain values (`ToAbs.plain`).
    have hEq := ReleaseAbsVals.eq_of_all_hasNoLoansOrBorrows hrel_vals hvals
    subst hEq
    exact StateRelM.toAbs hlook hto' hto'.nodup_absId hfresh'
  · -- Case 2: `A` came from `ToAbs.sharedBorrow` (`A.vals = [.borrowShr ℓ τ]`).
    rw [hvals] at hrel_vals
    cases hrel_vals with
    | plain hp _ => simp [Val.hasNoLoansOrBorrows] at hp
    | @sharedBorrow _ _ _ _ _ u' hfresh_u' hrest =>
      cases hrest with
      | nil _ =>
        obtain ⟨u_tmp, hgt_tmp, hfresh_tmp_l⟩ := Ω_l.exists_fresh_unnamed_gt (max u u')
        have hne_u_tmp : u ≠ u_tmp := Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hgt_tmp)
        have hne_tmp_u' : u_tmp ≠ u' := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hgt_tmp)
        obtain ⟨v', hv'_upd, _⟩ := Val.update_lookup_self v vh hlook_vh (.bot (.ref 0 τ))
        have hlook_root : Ω_l.lookup (.id (.unnamed u)) = some v := hlook
        have hlook_h : Ω_l.lookup ((Hole.id (.unnamed u)).append vh) = some (.borrowShr ℓ τ) := by
          rw [State.lookup_append hlook_root]; exact hlook_vh
        have hupd_h : Ω_l.update ((Hole.id (.unnamed u)).append vh) (.bot (.ref 0 τ)) =
            some (Ω_l.set (.unnamed u) v') :=
          State.update_append hlook_root vh hv'_upd
        have hnotInBor : ((Hole.id (.unnamed u)).append vh).insideBorrowedValue = Bool.false :=
          hnoBor_vh _ rfl
        have hnotInAbs : ((Hole.id (.unnamed u)).append vh).insideAbs = Bool.false := by
          rw [Hole.insideAbs_append]; rfl
        have hfresh_tmp₁ : (Ω_l.set (.unnamed u) v') (.unnamed u_tmp) = Option.none := by
          rw [State.set_ne _ _ (fun h => hne_u_tmp (Ident.unnamed.inj h).symm), hfresh_tmp_l]
        have hstep₁ : StateRelM 0 Ω_l ((Ω_l.set (.unnamed u) v').set (.unnamed u_tmp) (.borrowShr ℓ τ)) :=
          StateRelM.moveValue hlook_h rfl hnotInBor hnotInAbs hupd_h hfresh_tmp₁ rfl rfl
            (eqUpToRegions_stateValTy_iff.mpr (.refl _))
        let Ω_mid := (Ω_l.set (.unnamed u) v').set (.unnamed u_tmp) (.borrowShr ℓ τ)
        have hlook_mid_u : Ω_mid (.unnamed u) = some v' := by
          simp only [Ω_mid]
          rw [State.set_ne _ _ (fun h => hne_u_tmp (Ident.unnamed.inj h)), State.set_self]
        have hto'_v' : ToAbs v' As' := hupd_to v' hv'_upd
        have hstep₂ : StateRelM 0 Ω_mid ((Ω_mid.erase (.unnamed u)).pushAbsList As') :=
          StateRelM.toAbs hlook_mid_u hto'_v' hto'_v'.nodup_absId (fun B hB => hfresh' B hB)
        have herase_mid : (Ω_mid.erase (.unnamed u)).pushAbsList As' =
            Ω_base.set (.unnamed u_tmp) (.borrowShr ℓ τ) := by
          simp only [Ω_mid, Ω_base]
          rw [State.erase_set_ne _ _ (fun h => hne_u_tmp (Ident.unnamed.inj h).symm),
              State.erase_set_self]
          apply State.ext
          · intro _; rfl
          · simp [State.pushAbsList]
        rw [herase_mid] at hstep₂
        have hlook_base_tmp : (Ω_base.set (.unnamed u_tmp) (.borrowShr ℓ τ)) (.unnamed u_tmp) =
            some (.borrowShr ℓ τ) := State.set_self _ _ _
        have hfresh_base_u' : (Ω_base.set (.unnamed u_tmp) (.borrowShr ℓ τ)) (.unnamed u') = Option.none := by
          rw [State.set_ne _ _ (fun h => hne_tmp_u' (Ident.unnamed.inj h).symm), hfresh_u']
        have hstep₃ := StateRelM.move_unnamed_to_unnamed hlook_base_tmp rfl hne_tmp_u' hfresh_base_u'
        have hfresh_base_tmp : Ω_base (.unnamed u_tmp) = Option.none := by
          simp only [Ω_base, State.pushAbsList_apply]
          rw [State.erase_ne _ (fun h => hne_u_tmp (Ident.unnamed.inj h).symm), hfresh_tmp_l]
        rw [State.erase_set_of_none hfresh_base_tmp] at hstep₃
        exact StateRelM.trans₀ hstep₁ (StateRelM.trans₀ hstep₂ hstep₃)
  · -- Case 3: `A` came from `ToAbs.mutBorrow` (`A.vals = .borrowMut ℓ (.ignored τ) :: vs_rest`).
    rw [hvals] at hrel_vals
    cases hrel_vals with
    | plain hp _ => simp [Val.hasNoLoansOrBorrows] at hp
    | @mutBorrow _ _ _ _ _ u' σ τ' hfresh_u' hfresh_σ hrest _ hty_ign _ =>
      simp only [Val.ty] at hty_ign
      subst hty_ign
      have hEq := ReleaseAbsVals.eq_of_all_hasNoLoansOrBorrows hrest hrest_plain
      subst hEq
      obtain ⟨u_tmp, hgt_tmp, hfresh_tmp_l⟩ := Ω_l.exists_fresh_unnamed_gt (max u u')
      have hne_u_tmp : u ≠ u_tmp := Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hgt_tmp)
      have hne_tmp_u' : u_tmp ≠ u' := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hgt_tmp)
      obtain ⟨v', hv'_upd, _⟩ := Val.update_lookup_self v vh hlook_vh (.bot (.refMut 0 τ))
      have hlook_root : Ω_l.lookup (.id (.unnamed u)) = some v := hlook
      have hlook_h : Ω_l.lookup ((Hole.id (.unnamed u)).append vh) = some (.borrowMut ℓ w) := by
        rw [State.lookup_append hlook_root]; exact hlook_vh
      have hupd_h : Ω_l.update ((Hole.id (.unnamed u)).append vh) (.bot (.refMut 0 τ)) =
          some (Ω_l.set (.unnamed u) v') :=
        State.update_append hlook_root vh hv'_upd
      have hnotInBor : ((Hole.id (.unnamed u)).append vh).insideBorrowedValue = Bool.false :=
        hnoBor_vh _ rfl
      have hnotInAbs : ((Hole.id (.unnamed u)).append vh).insideAbs = Bool.false := by
        rw [Hole.insideAbs_append]; rfl
      have hfresh_tmp₁ : (Ω_l.set (.unnamed u) v') (.unnamed u_tmp) = Option.none := by
        rw [State.set_ne _ _ (fun h => hne_u_tmp (Ident.unnamed.inj h).symm), hfresh_tmp_l]
      have hstep₁ : StateRelM 0 Ω_l ((Ω_l.set (.unnamed u) v').set (.unnamed u_tmp) (.borrowMut ℓ w)) :=
        StateRelM.moveValue hlook_h rfl hnotInBor hnotInAbs hupd_h hfresh_tmp₁ rfl rfl
          (eqUpToRegions_stateValTy_iff.mpr (.refMut 0 0 (hw_ty ▸ .refl _)))
      let Ω_mid := (Ω_l.set (.unnamed u) v').set (.unnamed u_tmp) (.borrowMut ℓ w)
      have hlook_mid_u : Ω_mid (.unnamed u) = some v' := by
        simp only [Ω_mid]
        rw [State.set_ne _ _ (fun h => hne_u_tmp (Ident.unnamed.inj h)), State.set_self]
      have hto'_v' : ToAbs v' As' := hupd_to v' hv'_upd
      have hstep₂ : StateRelM 0 Ω_mid ((Ω_mid.erase (.unnamed u)).pushAbsList As') :=
        StateRelM.toAbs hlook_mid_u hto'_v' hto'_v'.nodup_absId (fun B hB => hfresh' B hB)
      have herase_mid : (Ω_mid.erase (.unnamed u)).pushAbsList As' =
          Ω_base.set (.unnamed u_tmp) (.borrowMut ℓ w) := by
        simp only [Ω_mid, Ω_base]
        rw [State.erase_set_ne _ _ (fun h => hne_u_tmp (Ident.unnamed.inj h).symm),
            State.erase_set_self]
        apply State.ext
        · intro _; rfl
        · simp [State.pushAbsList]
      rw [herase_mid] at hstep₂
      have hlook_sym : (Ω_base.set (.unnamed u_tmp) (.borrowMut ℓ w)).lookup
          (.step (.id (.unnamed u_tmp)) .borrowMut) = some w := by
        simp [State.lookup]
      have hupd_sym : (Ω_base.set (.unnamed u_tmp) (.borrowMut ℓ w)).update
          (.step (.id (.unnamed u_tmp)) .borrowMut) (.sym σ τ) =
          some (Ω_base.set (.unnamed u_tmp) (.borrowMut ℓ (.sym σ τ))) := by
        simp [State.update, State.lookup, State.set_set_self]
      have hstep_sym : StateRelM 0 (Ω_base.set (.unnamed u_tmp) (.borrowMut ℓ w))
          (Ω_base.set (.unnamed u_tmp) (.borrowMut ℓ (.sym σ τ))) := by
        refine StateRelM.toSymbolic_of_freshOutsideHole hlook_sym hw_plain hupd_sym hw_size hw_ty trivial ?_
        intro w' hw' Ω' hupd'
        simp only [State.update, State.lookup, State.set_self, State.set_set_self,
          Option.some.injEq] at hupd'
        subst hupd'
        rintro (⟨id', z, hget, hcon⟩ | hA_con)
        · by_cases hid : id' = .unnamed u_tmp
          · subst hid
            rw [State.set_self] at hget
            injection hget with hz
            subst hz
            simp [Val.containsSym, hw'] at hcon
          · rw [State.set_ne _ _ hid] at hget
            exact hfresh_σ (Or.inl ⟨id', z, hget, hcon⟩)
        · exact hfresh_σ (Or.inr hA_con)
      have hlook_base_tmp : (Ω_base.set (.unnamed u_tmp) (.borrowMut ℓ (.sym σ τ))) (.unnamed u_tmp) =
          some (.borrowMut ℓ (.sym σ τ)) := State.set_self _ _ _
      have hfresh_base_u' : (Ω_base.set (.unnamed u_tmp) (.borrowMut ℓ (.sym σ τ))) (.unnamed u') = Option.none := by
        rw [State.set_ne _ _ (fun h => hne_tmp_u' (Ident.unnamed.inj h).symm), hfresh_u']
      have hstep₃ := StateRelM.move_unnamed_to_unnamed hlook_base_tmp rfl hne_tmp_u' hfresh_base_u'
      have hfresh_base_tmp : Ω_base (.unnamed u_tmp) = Option.none := by
        simp only [Ω_base, State.pushAbsList_apply]
        rw [State.erase_ne _ (fun h => hne_u_tmp (Ident.unnamed.inj h).symm), hfresh_tmp_l]
      rw [State.erase_set_of_none hfresh_base_tmp] at hstep₃
      exact StateRelM.trans₀ hstep₁ (StateRelM.trans₀ hstep₂ (StateRelM.trans₀ hstep_sym hstep₃))

theorem endAbstraction_comm_clearAbs {Ω_l Ω'_r : State} {A_clear A : RegionAbs}
    (hA_clear : Ω_l.findAbs? A_clear.absId = some A_clear)
    (hempty : A_clear.vals = [])
    (huniq_clear : Ω_l.UniqueAbsAt A_clear.absId)
    (hA : (Ω_l.removeAbs A_clear.absId).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals ((Ω_l.removeAbs A_clear.absId).removeAbs A.absId) A.vals Ω'_r)
    (huniqA : (Ω_l.removeAbs A_clear.absId).UniqueAbsAt A.absId) :
    ∃ Ω'_l, IsEndAbstractionAt A.absId Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  have hne : A.absId ≠ A_clear.absId := by
    intro hEq
    rw [hEq, State.findAbs?_removeAbs_self] at hA
    contradiction
  have hA_l : Ω_l.findAbs? A.absId = some A := by
    rwa [State.findAbs?_removeAbs_ne Ω_l hne] at hA
  have huniqA_l : Ω_l.UniqueAbsAt A.absId := State.uniqueAbsAt_of_removeAbs_ne hne huniqA
  let bound := (Ω_l.removeAbs A.absId).maxSym
  obtain ⟨Ω'_min, hmin, hrel_min⟩ :=
    ReleaseAbsVals.exists_min_rel_m hrel_vals bound
  rw [State.removeAbs_comm] at hmin
  let Ω'_l : State := { Ω'_min with abs := (Ω_l.removeAbs A.absId).abs }
  have hmin_l : ReleaseAbsValsMin bound (Ω_l.removeAbs A.absId) A.vals Ω'_l :=
    hmin.with_abs_of_maxSym_le (Nat.le_refl bound)
  have hA_clear' : Ω'_l.findAbs? A_clear.absId = some A_clear := by
    change (Ω_l.removeAbs A.absId).findAbs? A_clear.absId = some A_clear
    rw [State.findAbs?_removeAbs_ne Ω_l hne.symm]
    exact hA_clear
  have hrem_eq : Ω'_l.removeAbs A_clear.absId = Ω'_min := by
    apply State.ext
    · intro id'; rfl
    · simp only [State.removeAbs, Ω'_l]
      exact hmin.abs_eq.symm
  refine ⟨Ω'_l, .step hA_l hmin_l.to_releaseAbsVals huniqA_l, ?_⟩
  have hstep := StateRelM.clearAbs hA_clear' hempty (huniq_clear.removeAbs A.absId)
  rw [hrem_eq] at hstep
  exact StateRelM.trans₀ hstep hrel_min

theorem endAbstraction_comm_anonValue {Ω_l Ω'_r : State} {u : Unnamed} {v : Val}
    {A : RegionAbs}
    (hfreshAnon : Ω_l (.unnamed u) = Option.none)
    (hclear : v.isAnonClearable = Bool.true)
    (hA : (Ω_l.set (.unnamed u) v).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals ((Ω_l.set (.unnamed u) v).removeAbs A.absId) A.vals Ω'_r)
    (huniqA : (Ω_l.set (.unnamed u) v).UniqueAbsAt A.absId) :
    ∃ Ω'_l, IsEndAbstractionAt A.absId Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  have hA_l : Ω_l.findAbs? A.absId = some A := hA
  have huniqA_l : Ω_l.UniqueAbsAt A.absId := huniqA
  obtain ⟨Ω'_min, hmin, hrel_min⟩ :=
    ReleaseAbsVals.exists_min_rel_m hrel_vals u
  rw [State.removeAbs_set] at hmin
  obtain ⟨Ω'_l, hmin_l, rfl⟩ :=
    hmin.pullback_set hfreshAnon (Nat.le_refl u)
  have hfresh'_l : Ω'_l (.unnamed u) = Option.none := by
    rw [hmin_l.apply_le_bound (id := .unnamed u) (Nat.le_refl u)]
    exact hfreshAnon
  refine ⟨Ω'_l, .step hA_l hmin_l.to_releaseAbsVals huniqA_l, ?_⟩
  exact StateRelM.trans₀ (StateRelM.anonValue hfresh'_l hclear) hrel_min

theorem endAbstraction_comm_absClearValue {Ω_l Ω'_r : State} {A_clear A : RegionAbs}
    {v : Val} {pre suf : List Val}
    (hA_clear : Ω_l.findAbs? A_clear.absId = some A_clear)
    (hplain : v.hasNoLoansOrBorrows = Bool.true)
    (hvals : A_clear.vals = pre ++ [v] ++ suf)
    (huniq_clear : Ω_l.UniqueAbsAt A_clear.absId)
    (hA : (Ω_l.updateAbsVals A_clear.absId (pre ++ suf)).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals ((Ω_l.updateAbsVals A_clear.absId (pre ++ suf)).removeAbs A.absId) A.vals Ω'_r)
    (huniqA : (Ω_l.updateAbsVals A_clear.absId (pre ++ suf)).UniqueAbsAt A.absId) :
    ∃ Ω'_l, IsEndAbstractionAt A.absId Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  by_cases hEq_id : A.absId = A_clear.absId
  · have hA_eq : A = { A_clear with vals := pre ++ suf } := by
      rw [hEq_id, State.findAbs?_updateAbsVals_self hA_clear] at hA
      exact (Option.some.inj hA).symm
    have hrem_eq : (Ω_l.updateAbsVals A_clear.absId (pre ++ suf)).removeAbs A.absId =
        Ω_l.removeAbs A_clear.absId := by
      rw [hEq_id]
      exact State.removeAbs_updateAbsVals_self Ω_l A_clear.absId (pre ++ suf)
    rw [hrem_eq, hA_eq] at hrel_vals
    have hrel_vals_l : ReleaseAbsVals (Ω_l.removeAbs A_clear.absId) A_clear.vals Ω'_r := by
      rw [hvals]
      exact (ReleaseAbsVals.insert_plain_iff hplain).mpr hrel_vals
    exact ⟨Ω'_r, .step hA_clear hrel_vals_l huniq_clear, .refl Ω'_r⟩
  · have hA_l : Ω_l.findAbs? A.absId = some A := by
      rwa [State.findAbs?_updateAbsVals_ne Ω_l hEq_id] at hA
    have huniqA_l : Ω_l.UniqueAbsAt A.absId :=
      (State.uniqueAbsAt_updateAbsVals Ω_l A_clear.absId _ A.absId).mp huniqA
    let bound := (Ω_l.removeAbs A.absId).maxSym
    obtain ⟨Ω'_min, hmin, hrel_min⟩ :=
      ReleaseAbsVals.exists_min_rel_m hrel_vals bound
    rw [State.removeAbs_updateAbsVals_ne Ω_l (Ne.symm hEq_id)] at hmin
    let Ω'_l : State := { Ω'_min with abs := (Ω_l.removeAbs A.absId).abs }
    have hmin_l : ReleaseAbsValsMin bound (Ω_l.removeAbs A.absId) A.vals Ω'_l :=
      hmin.with_abs_of_maxSym_le (Nat.le_refl bound)
    have hA_clear' : Ω'_l.findAbs? A_clear.absId = some A_clear := by
      change (Ω_l.removeAbs A.absId).findAbs? A_clear.absId = some A_clear
      rw [State.findAbs?_removeAbs_ne Ω_l (Ne.symm hEq_id)]
      exact hA_clear
    have hupd_eq : Ω'_l.updateAbsVals A_clear.absId (pre ++ suf) = Ω'_min := by
      apply State.ext
      · intro id'; rfl
      · simp only [State.updateAbsVals, Ω'_l]
        exact hmin.abs_eq.symm
    refine ⟨Ω'_l, .step hA_l hmin_l.to_releaseAbsVals huniqA_l, ?_⟩
    have hstep := StateRelM.absClearValue hA_clear' hplain hvals (huniq_clear.removeAbs A.absId)
    rw [hupd_eq] at hstep
    exact StateRelM.trans₀ hstep hrel_min

theorem endAbstraction_comm_absPerm {Ω_l Ω'_r : State} {A_perm A : RegionAbs}
    {vals' : List Val}
    (hA_perm : Ω_l.findAbs? A_perm.absId = some A_perm)
    (hperm : A_perm.vals.Perm vals')
    (huniq_perm : Ω_l.UniqueAbsAt A_perm.absId)
    (hA : (Ω_l.updateAbsVals A_perm.absId vals').findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals ((Ω_l.updateAbsVals A_perm.absId vals').removeAbs A.absId) A.vals Ω'_r)
    (huniqA : (Ω_l.updateAbsVals A_perm.absId vals').UniqueAbsAt A.absId) :
    ∃ Ω'_l, IsEndAbstractionAt A.absId Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  by_cases hEq_id : A.absId = A_perm.absId
  · have hA_eq : A = { A_perm with vals := vals' } := by
      rw [hEq_id, State.findAbs?_updateAbsVals_self hA_perm] at hA
      exact (Option.some.inj hA).symm
    have hrem_eq : (Ω_l.updateAbsVals A_perm.absId vals').removeAbs A.absId =
        Ω_l.removeAbs A_perm.absId := by
      rw [hEq_id]
      exact State.removeAbs_updateAbsVals_self Ω_l A_perm.absId vals'
    rw [hrem_eq, hA_eq] at hrel_vals
    have hrel_vals_l : ReleaseAbsVals (Ω_l.removeAbs A_perm.absId) A_perm.vals Ω'_r :=
      hrel_vals.of_perm hperm
    exact ⟨Ω'_r, .step hA_perm hrel_vals_l huniq_perm, .refl Ω'_r⟩
  · have hA_l : Ω_l.findAbs? A.absId = some A := by
      rwa [State.findAbs?_updateAbsVals_ne Ω_l hEq_id] at hA
    have huniqA_l : Ω_l.UniqueAbsAt A.absId :=
      (State.uniqueAbsAt_updateAbsVals Ω_l A_perm.absId _ A.absId).mp huniqA
    let bound := (Ω_l.removeAbs A.absId).maxSym
    obtain ⟨Ω'_min, hmin, hrel_min⟩ :=
      ReleaseAbsVals.exists_min_rel_m hrel_vals bound
    rw [State.removeAbs_updateAbsVals_ne Ω_l (Ne.symm hEq_id)] at hmin
    let Ω'_l : State := { Ω'_min with abs := (Ω_l.removeAbs A.absId).abs }
    have hmin_l : ReleaseAbsValsMin bound (Ω_l.removeAbs A.absId) A.vals Ω'_l :=
      hmin.with_abs_of_maxSym_le (Nat.le_refl bound)
    have hA_perm' : Ω'_l.findAbs? A_perm.absId = some A_perm := by
      change (Ω_l.removeAbs A.absId).findAbs? A_perm.absId = some A_perm
      rw [State.findAbs?_removeAbs_ne Ω_l (Ne.symm hEq_id)]
      exact hA_perm
    have hupd_eq : Ω'_l.updateAbsVals A_perm.absId vals' = Ω'_min := by
      apply State.ext
      · intro id'; rfl
      · simp only [State.updateAbsVals, Ω'_l]
        exact hmin.abs_eq.symm
    refine ⟨Ω'_l, .step hA_l hmin_l.to_releaseAbsVals huniqA_l, ?_⟩
    have hstep := StateRelM.absPerm hA_perm' hperm (huniq_perm.removeAbs A.absId)
    rw [hupd_eq] at hstep
    exact StateRelM.trans₀ hstep hrel_min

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

theorem ReleaseAbsValsMin.validSubstLoan {bound : Nat} {Ω Ω' : State} {vs : List Val} {ℓ : Loan}
    (hmin : ReleaseAbsValsMin bound Ω vs Ω')
    (hno_lm : ∀ w ∈ vs, w.containsLoanMut ℓ = Bool.false)
    (hno_bm : ∀ w ∈ vs, w.containsBorrowMut ℓ = Bool.false)
    (hno_ls : ∀ w ∈ vs, w.containsLoanShr ℓ = Bool.false)
    (hno_bs : ∀ w ∈ vs, w.containsBorrowShrRes ℓ = Bool.false)
    (hvalid : Ω.ValidSubstLoan ℓ) :
    Ω'.ValidSubstLoan ℓ := by
  induction hmin with
  | nil _ => exact hvalid
  | plain _ _ ih =>
    exact ih (fun w hw => hno_lm w (.tail _ hw))
      (fun w hw => hno_bm w (.tail _ hw))
      (fun w hw => hno_ls w (.tail _ hw))
      (fun w hw => hno_bs w (.tail _ hw))
      hvalid
  | @sharedBorrow _ _ ℓ₀ τ₀ _ u _ hnone _ ih =>
    apply ih (fun w hw => hno_lm w (.tail _ hw))
      (fun w hw => hno_bm w (.tail _ hw))
      (fun w hw => hno_ls w (.tail _ hw))
      (fun w hw => hno_bs w (.tail _ hw))
    have hbs₀ : (Val.borrowShr ℓ₀ τ₀).containsBorrowShrRes ℓ = Bool.false :=
      hno_bs (.borrowShr ℓ₀ τ₀) (.head _)
    exact State.ValidSubstLoan.set_of_copyVal hnone rfl rfl rfl (fun _ => hbs₀) hvalid
  | @mutBorrow _ _ ℓ₀ v' _ u σ τ _ _ hnone_anon _ _ _ _ _ ih =>
    apply ih (fun w hw => hno_lm w (.tail _ hw))
      (fun w hw => hno_bm w (.tail _ hw))
      (fun w hw => hno_ls w (.tail _ hw))
      (fun w hw => hno_bs w (.tail _ hw))
    have hbm₀ : (Val.borrowMut ℓ₀ v').containsBorrowMut ℓ = Bool.false :=
      hno_bm (.borrowMut ℓ₀ v') (.head _)
    simp only [Val.containsBorrowMut, Bool.or_eq_false_iff] at hbm₀
    have hbm_new : (Val.borrowMut ℓ₀ (.sym σ τ)).containsBorrowMut ℓ = Bool.false := by
      simp [Val.containsBorrowMut, hbm₀.1]
    exact State.ValidSubstLoan.set_of_copyVal hnone_anon rfl hbm_new rfl (fun _ => rfl) hvalid

theorem endAbstraction_comm_absEndSharedLoan_ne {Ω_l Ω_r Ω'_r : State} {h : Hole} {ℓ : Loan} {v : Val}
    {A : RegionAbs}
    (hinAbs : h.insideAbs = Bool.true)
    (hlook : Ω_l.lookup h = some (.loanShr ℓ v))
    (hnoBor : ¬ Ω_l.containsBorrowShrRes ℓ)
    (hupd : Ω_l.update h v = some Ω_r)
    (hfreshLoan : Ω_r.FreshLoan ℓ)
    (huniq : h.UniqueAbsIn Ω_l)
    (hne : h.root.absId? ≠ some A.absId)
    (hA : Ω_r.findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals (Ω_r.removeAbs A.absId) A.vals Ω'_r)
    (huniqA : Ω_r.UniqueAbsAt A.absId) :
    ∃ Ω'_l, IsEndAbstractionAt A.absId Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  have hA_l : Ω_l.findAbs? A.absId = some A := by
    rwa [State.findAbs?_of_update_ne_root_absId hne hupd] at hA
  have huniqA_l : Ω_l.UniqueAbsAt A.absId :=
    State.uniqueAbsAt_of_update_inv hupd huniqA
  let bound := max (Ω_l.removeAbs A.absId).maxSym h.root.unnamedId
  obtain ⟨Ω'_min, hmin, hrel_min⟩ :=
    ReleaseAbsVals.exists_min_rel_m hrel_vals bound
  have hupd_rem : (Ω_l.removeAbs A.absId).update h v = some (Ω_r.removeAbs A.absId) :=
    State.update_removeAbs_ne_root hne hupd
  have hlook_rem : (Ω_l.removeAbs A.absId).lookup h = some (.loanShr ℓ v) := by
    rw [State.lookup_removeAbs_ne_root Ω_l hne, hlook]
  obtain ⟨Ω'_l, hmin_l, hupd_l'⟩ :=
    hmin.pullback_update hupd_rem
      (Nat.le_max_right _ _)
      (fun σ' hgt _ => State.freshSym_of_maxSym_lt (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hgt))
  have hlook_l' : Ω'_l.lookup h = some (.loanShr ℓ v) := by
    rw [hmin_l.lookup_eq (Nat.le_max_right _ _), hlook_rem]
  have ⟨hA_mem, _⟩ := State.mem_abs_of_findAbs? hA_l
  have hvs_bs : ∀ w ∈ A.vals, w.containsBorrowShrRes ℓ = Bool.false := fun w hw => by
    cases hc : w.containsBorrowShrRes ℓ with
    | false => rfl
    | true =>
      have hc' : Ω_l.containsBorrowShrRes ℓ := Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨w, hw, hc⟩⟩
      contradiction
  have hnoBor_rem : ¬ (Ω_l.removeAbs A.absId).containsBorrowShrRes ℓ := fun hc => by
    rcases hc with ⟨id, w, hlook_w, hcon⟩ | ⟨B, hB, hcon⟩
    · exact hnoBor (Or.inl ⟨id, w, hlook_w, hcon⟩)
    · exact hnoBor (Or.inr ⟨B, (List.mem_filter.mp hB).1, hcon⟩)
  have hnoBor_l' : ¬ Ω'_l.containsBorrowShrRes ℓ :=
    ReleaseAbsValsMin.not_containsBorrowShrRes hmin_l hvs_bs hnoBor_rem
  have ⟨hA_r_mem, _⟩ := State.mem_abs_of_findAbs? hA
  have hvs_fl : ∀ w ∈ A.vals, w.containsLoan ℓ = Bool.false :=
    fun w hw => State.FreshLoan.containsLoan_false_of_mem_abs hfreshLoan hA_r_mem hw
  have hfreshLoan_rem : (Ω_r.removeAbs A.absId).FreshLoan ℓ := hfreshLoan.of_removeAbs A.absId
  have hfreshLoan_min : Ω'_min.FreshLoan ℓ :=
    ReleaseAbsValsMin.freshLoan hmin hvs_fl hfreshLoan_rem
  have huniq_l' : h.UniqueAbsIn Ω'_l := by
    have huniq_rem := huniq.removeAbs A.absId
    unfold Hole.UniqueAbsIn at huniq_rem ⊢
    revert huniq_rem
    cases h.absId? with
    | none => intro _; trivial
    | some a =>
      intro huniq_rem
      change (Ω'_l.abs.countP _) ≤ 1
      rw [hmin_l.abs_eq]
      exact huniq_rem
  refine ⟨Ω'_l, .step hA_l hmin_l.to_releaseAbsVals huniqA_l, ?_⟩
  exact StateRelM.trans₀
    (StateRelM.absEndSharedLoan hinAbs hlook_l' hnoBor_l' hupd_l' hfreshLoan_min huniq_l')
    hrel_min

theorem State.uniqueAbsAt_substLoan {Ω : State} (ℓ_new ℓ_old : Loan) (a : AbsId) :
    (Ω.substLoan ℓ_new ℓ_old).UniqueAbsAt a ↔ Ω.UniqueAbsAt a := by
  simp only [State.UniqueAbsAt, State.substLoan, List.countP_map]
  rfl

theorem ReleaseAbsVals.preserves_atMostOneBorrowMut {Ω Ω' : State} {A : RegionAbs}
    (hA : Ω.findAbs? A.absId = some A)
    (hrel : ReleaseAbsVals (Ω.removeAbs A.absId) A.vals Ω')
    {ℓ : Loan} (hamo_bm : Ω.AtMostOneBorrowMut ℓ) :
    Ω'.AtMostOneBorrowMut ℓ := by
  rw [atMostOneBorrowMut_iff] at hamo_bm ⊢
  rcases hamo_bm with ⟨hcnt, hpair, habs, hcross⟩
  have hfind := absSumCnt_removeAbs_add_of_find (Val.countBorrowMut ℓ) (As := Ω.abs) hA
  by_cases hpos : 1 ≤ listSumCnt (Val.countBorrowMut ℓ) A.vals
  · have habs_rem_z : absSumCnt (Val.countBorrowMut ℓ) (Ω.removeAbs A.absId).abs = 0 := by
      change absSumCnt (Val.countBorrowMut ℓ) (Ω.abs.filter (fun B => B.absId != A.absId)) = 0
      omega
    have henv_z : ∀ id v, (Ω.removeAbs A.absId) id = some v → (Val.countBorrowMut ℓ) v = 0 := by
      intro id v hg
      cases hc : (Val.countBorrowMut ℓ) v with
      | zero => rfl
      | succ n =>
        exfalso
        apply hcross
        refine ⟨⟨id, v, hg, by omega⟩, by omega⟩
    have hz : IsZeroOf (Val.countBorrowMut ℓ) (Ω.removeAbs A.absId) := ⟨henv_z, habs_rem_z⟩
    have hsum_le : listSumCnt (Val.countBorrowMut ℓ) A.vals ≤ 1 := by omega
    exact hrel.preserves_atMostOneBorrowMut_of_zero hz hsum_le
  · have hzero : listSumCnt (Val.countBorrowMut ℓ) A.vals = 0 := by omega
    have hle := absSumCnt_removeAbs_le (Val.countBorrowMut ℓ) Ω.abs A.absId
    have hamo_rem : AtMostOneOf (Val.countBorrowMut ℓ) (Ω.removeAbs A.absId) :=
      ⟨hcnt, hpair, Nat.le_trans hle habs, fun ⟨he, ha⟩ => hcross ⟨he, Nat.le_trans ha hle⟩⟩
    exact hrel.preserves_atMostOneBorrowMut_of_zero_sum hamo_rem hzero

private theorem State.containsLoanMut_set {Ω : State} {id : Ident} {v : Val} {ℓ : Loan}
    (hlm : Ω.containsLoanMut ℓ) (hnone : Ω id = none) :
    (Ω.set id v).containsLoanMut ℓ := by
  rcases hlm with ⟨id', w, hlook, hc⟩ | ⟨A, hA, hc⟩
  · have hne : id' ≠ id := fun e => by rw [e, hnone] at hlook; cases hlook
    exact Or.inl ⟨id', w, by rw [State.set_ne _ _ hne, hlook], hc⟩
  · exact Or.inr ⟨A, hA, hc⟩

private theorem ReleaseAbsValsMin.preserves_containsLoanMut {bound : Nat} {Ω Ω' : State} {vs : List Val} {ℓ : Loan}
    (hmin : ReleaseAbsValsMin bound Ω vs Ω')
    (hlm : Ω.containsLoanMut ℓ) :
    Ω'.containsLoanMut ℓ := by
  induction hmin with
  | nil _ => exact hlm
  | plain _ _ ih => exact ih hlm
  | sharedBorrow _ hnone _ ih =>
    exact ih (State.containsLoanMut_set hlm hnone)
  | mutBorrow _ _ hnone _ _ _ _ _ ih =>
    exact ih (State.containsLoanMut_set hlm hnone)

private theorem ReleaseAbsValsMin.preserves_containsLoanShr {bound : Nat} {Ω Ω' : State} {vs : List Val} {ℓ : Loan}
    (hmin : ReleaseAbsValsMin bound Ω vs Ω')
    (hls : Ω.containsLoanShr ℓ) :
    Ω'.containsLoanShr ℓ := by
  induction hmin with
  | nil _ => exact hls
  | plain _ _ ih => exact ih hls
  | sharedBorrow _ hnone _ ih =>
    exact ih (State.containsLoanShr_set hls hnone)
  | mutBorrow _ _ hnone _ _ _ _ _ ih =>
    exact ih (State.containsLoanShr_set hls hnone)

private theorem ReleaseAbsValsMin.preserves_not_containsLoanMut {bound : Nat} {Ω Ω' : State} {vs : List Val} {ℓ : Loan}
    (hmin : ReleaseAbsValsMin bound Ω vs Ω')
    (hnlm : ¬ Ω.containsLoanMut ℓ) :
    ¬ Ω'.containsLoanMut ℓ := by
  induction hmin with
  | nil _ => exact hnlm
  | plain _ _ ih => exact ih hnlm
  | sharedBorrow _ _ _ ih =>
    exact ih (State.not_containsLoanMut_set_of_false hnlm _ rfl)
  | mutBorrow _ _ _ _ _ _ _ _ ih =>
    exact ih (State.not_containsLoanMut_set_of_false hnlm _ rfl)

private theorem ReleaseAbsValsMin.preserves_not_containsLoanShr {bound : Nat} {Ω Ω' : State} {vs : List Val} {ℓ : Loan}
    (hmin : ReleaseAbsValsMin bound Ω vs Ω')
    (hnls : ¬ Ω.containsLoanShr ℓ) :
    ¬ Ω'.containsLoanShr ℓ := by
  induction hmin with
  | nil _ => exact hnls
  | plain _ _ ih => exact ih hnls
  | sharedBorrow _ _ _ ih =>
    exact ih (State.not_containsLoanShr_set_of_false hnls _ rfl)
  | mutBorrow _ _ _ _ _ _ _ _ ih =>
    exact ih (State.not_containsLoanShr_set_of_false hnls _ rfl)

private theorem ReleaseAbsValsMin.preserves_not_containsBorrowShrRes {bound : Nat} {Ω Ω' : State} {vs : List Val} {ℓ : Loan}
    (hmin : ReleaseAbsValsMin bound Ω vs Ω')
    (hno_bs : ∀ w ∈ vs, w.containsBorrowShrRes ℓ = Bool.false)
    (hnbr : ¬ Ω.containsBorrowShrRes ℓ) :
    ¬ Ω'.containsBorrowShrRes ℓ := by
  induction hmin with
  | nil _ => exact hnbr
  | plain _ _ ih =>
    exact ih (fun w hw => hno_bs w (.tail _ hw)) hnbr
  | @sharedBorrow _ _ ℓ₀ τ₀ _ u _ _ _ ih =>
    apply ih (fun w hw => hno_bs w (.tail _ hw))
    have hbs₀ : (Val.borrowShr ℓ₀ τ₀).containsBorrowShrRes ℓ = Bool.false :=
      hno_bs (.borrowShr ℓ₀ τ₀) (.head _)
    exact State.not_containsBorrowShrRes_set_of_false hnbr (.unnamed u) hbs₀
  | @mutBorrow _ _ ℓ₀ v' _ u σ τ _ _ _ _ _ _ _ _ ih =>
    apply ih (fun w hw => hno_bs w (.tail _ hw))
    exact State.not_containsBorrowShrRes_set_of_false hnbr (.unnamed u) rfl

private theorem ReleaseAbsValsMin.preserves_not_containsBorrowMut {bound : Nat} {Ω Ω' : State} {vs : List Val} {ℓ : Loan}
    (hmin : ReleaseAbsValsMin bound Ω vs Ω')
    (hno_bm : ∀ w ∈ vs, w.containsBorrowMut ℓ = Bool.false)
    (hnbm : ¬ Ω.containsBorrowMut ℓ) :
    ¬ Ω'.containsBorrowMut ℓ := by
  induction hmin with
  | nil _ => exact hnbm
  | plain _ _ ih =>
    exact ih (fun w hw => hno_bm w (.tail _ hw)) hnbm
  | @sharedBorrow _ _ ℓ₀ τ₀ _ u _ _ _ ih =>
    apply ih (fun w hw => hno_bm w (.tail _ hw))
    exact State.not_containsBorrowMut_set_of_false hnbm (.unnamed u) rfl
  | @mutBorrow _ _ ℓ₀ v' _ u σ τ _ _ _ _ _ _ _ _ ih =>
    apply ih (fun w hw => hno_bm w (.tail _ hw))
    have hbm₀ : (Val.borrowMut ℓ₀ v').containsBorrowMut ℓ = Bool.false :=
      hno_bm (.borrowMut ℓ₀ v') (.head _)
    simp only [Val.containsBorrowMut, Bool.or_eq_false_iff] at hbm₀
    have hbm_new : (Val.borrowMut ℓ₀ (.sym σ τ)).containsBorrowMut ℓ = Bool.false := by
      simp [Val.containsBorrowMut, hbm₀.1]
    exact State.not_containsBorrowMut_set_of_false hnbm (.unnamed u) hbm_new

theorem ReleaseAbsValsMin.preserves_validSubstLoan_of_findAbs
    {bound : Nat} {Ω Ω' : State} {A : RegionAbs} {ℓ : Loan}
    (hA : Ω.findAbs? A.absId = some A)
    (huniqA : Ω.UniqueAbsAt A.absId)
    (hmin : ReleaseAbsValsMin bound (Ω.removeAbs A.absId) A.vals Ω')
    (hvalid : Ω.ValidSubstLoan ℓ) :
    Ω'.ValidSubstLoan ℓ := by
  have hrel := hmin.to_releaseAbsVals
  have ⟨hA_mem, _⟩ := State.mem_abs_of_findAbs? hA
  have hno_ls : ∀ w ∈ A.vals, w.containsLoanShr ℓ = Bool.false :=
    fun w hw => hrel.containsLoanShr_false hw ℓ
  have hno_lm : ∀ w ∈ A.vals, w.containsLoanMut ℓ = Bool.false :=
    fun w hw => hrel.containsLoanMut_false hw ℓ
  rcases hvalid with ⟨hlm, hamo, hnls, hnbr⟩ | ⟨hls, hnlm, hnbm⟩
  · have hno_bs : ∀ w ∈ A.vals, w.containsBorrowShrRes ℓ = Bool.false := fun w hw => by
      cases hc : w.containsBorrowShrRes ℓ with
      | false => rfl
      | true =>
        have : Ω.containsBorrowShrRes ℓ := Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨w, hw, hc⟩⟩
        contradiction
    have hlm_rem : (Ω.removeAbs A.absId).containsLoanMut ℓ := by
      rcases hlm with ⟨id, v, hlook, hc⟩ | ⟨B, hB, hc⟩
      · exact Or.inl ⟨id, v, hlook, hc⟩
      · by_cases heq : B.absId = A.absId
        · have hBeq : B = A := eq_of_findAbs?_local huniqA hA B hB heq
          subst hBeq
          simp only [RegionAbs.containsLoanMut, List.any_eq_true] at hc
          obtain ⟨w, hw, hc'⟩ := hc
          have hfalse := hno_lm w hw
          rw [hfalse] at hc'; contradiction
        · exact Or.inr ⟨B, List.mem_filter.mpr ⟨hB, by simpa using heq⟩, hc⟩
    have hlm' : Ω'.containsLoanMut ℓ :=
      ReleaseAbsValsMin.preserves_containsLoanMut hmin hlm_rem
    have hamo' : Ω'.AtMostOneBorrowMut ℓ :=
      ReleaseAbsVals.preserves_atMostOneBorrowMut hA hrel hamo
    have hnls_rem : ¬ (Ω.removeAbs A.absId).containsLoanShr ℓ := fun hc => by
      rcases hc with ⟨id, v, hlook, hc⟩ | ⟨B, hB, hc⟩
      · exact hnls (Or.inl ⟨id, v, hlook, hc⟩)
      · exact hnls (Or.inr ⟨B, (List.mem_filter.mp hB).1, hc⟩)
    have hnls' : ¬ Ω'.containsLoanShr ℓ :=
      ReleaseAbsValsMin.preserves_not_containsLoanShr hmin hnls_rem
    have hnbr_rem : ¬ (Ω.removeAbs A.absId).containsBorrowShrRes ℓ := fun hc => by
      rcases hc with ⟨id, v, hlook, hc⟩ | ⟨B, hB, hc⟩
      · exact hnbr (Or.inl ⟨id, v, hlook, hc⟩)
      · exact hnbr (Or.inr ⟨B, (List.mem_filter.mp hB).1, hc⟩)
    have hnbr' : ¬ Ω'.containsBorrowShrRes ℓ :=
      ReleaseAbsValsMin.preserves_not_containsBorrowShrRes hmin hno_bs hnbr_rem
    exact Or.inl ⟨hlm', hamo', hnls', hnbr'⟩
  · have hno_bm : ∀ w ∈ A.vals, w.containsBorrowMut ℓ = Bool.false := fun w hw => by
      cases hc : w.containsBorrowMut ℓ with
      | false => rfl
      | true =>
        have : Ω.containsBorrowMut ℓ := Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨w, hw, hc⟩⟩
        contradiction
    have hls_rem : (Ω.removeAbs A.absId).containsLoanShr ℓ := by
      rcases hls with ⟨id, v, hlook, hc⟩ | ⟨B, hB, hc⟩
      · exact Or.inl ⟨id, v, hlook, hc⟩
      · by_cases heq : B.absId = A.absId
        · have hBeq : B = A := eq_of_findAbs?_local huniqA hA B hB heq
          subst hBeq
          simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hc
          obtain ⟨w, hw, hc'⟩ := hc
          have hfalse := hno_ls w hw
          rw [hfalse] at hc'; contradiction
        · exact Or.inr ⟨B, List.mem_filter.mpr ⟨hB, by simpa using heq⟩, hc⟩
    have hls' : Ω'.containsLoanShr ℓ :=
      ReleaseAbsValsMin.preserves_containsLoanShr hmin hls_rem
    have hnlm_rem : ¬ (Ω.removeAbs A.absId).containsLoanMut ℓ := fun hc => by
      rcases hc with ⟨id, v, hlook, hc⟩ | ⟨B, hB, hc⟩
      · exact hnlm (Or.inl ⟨id, v, hlook, hc⟩)
      · exact hnlm (Or.inr ⟨B, (List.mem_filter.mp hB).1, hc⟩)
    have hnlm' : ¬ Ω'.containsLoanMut ℓ :=
      ReleaseAbsValsMin.preserves_not_containsLoanMut hmin hnlm_rem
    have hnbm_rem : ¬ (Ω.removeAbs A.absId).containsBorrowMut ℓ := fun hc => by
      rcases hc with ⟨id, v, hlook, hc⟩ | ⟨B, hB, hc⟩
      · exact hnbm (Or.inl ⟨id, v, hlook, hc⟩)
      · exact hnbm (Or.inr ⟨B, (List.mem_filter.mp hB).1, hc⟩)
    have hnbm' : ¬ Ω'.containsBorrowMut ℓ :=
      ReleaseAbsValsMin.preserves_not_containsBorrowMut hmin hno_bm hnbm_rem
    exact Or.inr ⟨hls', hnlm', hnbm'⟩

/-- `Reorg.endAbstraction` commutes across `StateRel.substLoan`. -/
theorem endAbstraction_comm_substLoan {Ω_l Ω'_r : State} {ℓ_new ℓ_old : Loan} {A : RegionAbs}
    (hfresh : Ω_l.FreshLoan ℓ_new)
    (hvalid : Ω_l.ValidSubstLoan ℓ_old)
    (hA : (Ω_l.substLoan ℓ_new ℓ_old).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals ((Ω_l.substLoan ℓ_new ℓ_old).removeAbs A.absId) A.vals Ω'_r)
    (huniqA : (Ω_l.substLoan ℓ_new ℓ_old).UniqueAbsAt A.absId) :
    ∃ Ω'_l, IsEndAbstractionAt A.absId Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  have hfind := State.findAbs?_substLoan Ω_l ℓ_new ℓ_old A.absId
  rw [hA] at hfind
  cases hA_l : Ω_l.findAbs? A.absId with
  | none => simp [hA_l] at hfind
  | some A_l =>
    simp only [hA_l, Option.map_some, Option.some.injEq] at hfind
    subst hfind
    have hId_l : (A_l.substLoan ℓ_new ℓ_old).absId = A_l.absId := rfl
    have huniqA_l : Ω_l.UniqueAbsAt A_l.absId :=
      (State.uniqueAbsAt_substLoan ℓ_new ℓ_old A_l.absId).mp (hId_l ▸ huniqA)
    have hrem : (Ω_l.substLoan ℓ_new ℓ_old).removeAbs (A_l.substLoan ℓ_new ℓ_old).absId =
        (Ω_l.removeAbs A_l.absId).substLoan ℓ_new ℓ_old := by
      rw [hId_l, State.removeAbs_substLoan]
    have hvals : (A_l.substLoan ℓ_new ℓ_old).vals = A_l.vals.map (Val.substLoan ℓ_new ℓ_old) := rfl
    rw [hrem, hvals] at hrel_vals
    let bound := (Ω_l.removeAbs A_l.absId).maxSym
    obtain ⟨Ω'_min, hmin, hrel_min⟩ := ReleaseAbsVals.exists_min_rel_m hrel_vals bound
    obtain ⟨Ω₁'_l, hmin_l, rfl⟩ := ReleaseAbsValsMin.of_substLoan hmin
    refine ⟨Ω₁'_l, .step hA_l hmin_l.to_releaseAbsVals huniqA_l, ?_⟩
    have hfresh_rem : (Ω_l.removeAbs A_l.absId).FreshLoan ℓ_new := hfresh.of_removeAbs A_l.absId
    have ⟨hA_mem, _⟩ := State.mem_abs_of_findAbs? hA_l
    have hvs : ∀ w ∈ A_l.vals, w.containsLoan ℓ_new = Bool.false :=
      fun w hw => State.FreshLoan.containsLoan_false_of_mem_abs hfresh hA_mem hw
    have hfresh_l' : Ω₁'_l.FreshLoan ℓ_new :=
      ReleaseAbsValsMin.freshLoan hmin_l hvs hfresh_rem
    have hvalid_l' : Ω₁'_l.ValidSubstLoan ℓ_old :=
      ReleaseAbsValsMin.preserves_validSubstLoan_of_findAbs hA_l huniqA_l hmin_l hvalid
    exact StateRelM.trans₀ (StateRelM.substLoan hfresh_l' hvalid_l') hrel_min

theorem endAbstraction_comm_reborrowMutBorrow_in_abs {Ω_l Ω₁ Ω'_r : State} {h : Hole} {ℓ₀ ℓ₁ : Loan}
    {v : Val} {τ : Ty} {u : Unnamed} {A : RegionAbs}
    (hlook : Ω_l.lookup h = some (.borrowMut ℓ₀ v))
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hupd : Ω_l.update h (.borrowMut ℓ₁ v) = some Ω₁)
    (hfreshAnon : Ω₁ (.unnamed u) = Option.none)
    (hsize : v.sizeof = τ.sizeof)
    (hty : EqUpToRegions (stateValTy Ω_l v) τ)
    (hne : h.root.absId? = some A.absId)
    (hA : (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals ((Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).removeAbs A.absId) A.vals Ω'_r)
    (huniqA : (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).UniqueAbsAt A.absId) :
    ∃ Ω'_l, IsEndAbstractionAt A.absId Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  have hA₁ : Ω₁.findAbs? A.absId = some A := hA
  have huniqA_l : Ω_l.UniqueAbsAt A.absId := State.uniqueAbsAt_of_update_inv hupd huniqA
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  cases hr : h.root with
  | id i => rw [hr] at hne; simp [HoleRoot.absId?] at hne
  | abs absId₀ idx =>
    rw [hr] at hne h_eq
    simp only [HoleRoot.absId?, Option.some.injEq] at hne
    rw [hne, Hole.ofRoot] at h_eq
    rw [h_eq] at hlook hupd
    cases hlook₀ : Ω_l.lookup (.abs A.absId idx) with
    | none => rw [State.lookup_append_none hlook₀] at hlook; contradiction
    | some w_l =>
      rw [State.lookup_append hlook₀] at hlook
      obtain ⟨w_r, hw_upd, hupd₀⟩ := State.update_append_inv hlook₀ vh hupd
      have hlook_wr : w_r.lookup vh = some (.borrowMut ℓ₁ v) := Val.lookup_of_update hw_upd
      simp only [State.lookup] at hlook₀
      simp only [State.update] at hupd₀
      cases hA_l : Ω_l.findAbs? A.absId with
      | none => simp [hA_l] at hlook₀
      | some A_l =>
        simp only [hA_l] at hlook₀ hupd₀
        have hlt : idx < A_l.vals.length := (List.getElem?_eq_some_iff.mp hlook₀).1
        simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd₀
        subst hupd₀
        have hId_l : A_l.absId = A.absId :=
          eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == A.absId) hA_l)
        have hA_eq : A = { A_l with vals := A_l.vals.set idx w_r } := by
          have hfind' := findAbs?_updateAbsVals_eq hA_l (A_l.vals.set idx w_r)
          rw [hfind'] at hA₁
          exact (Option.some.inj hA₁).symm
        have hwr_mem : w_r ∈ A.vals := by
          rw [hA_eq]
          exact List.mem_of_getElem? (by rw [List.getElem?_set_self hlt])
        have hvh_here : vh = .here :=
          ReleaseAbsVals.valHole_eq_here_of_lookup_borrowMut hrel_vals hwr_mem hlook_wr
        subst hvh_here
        simp only [Val.lookup, Option.some.injEq] at hlook
        simp only [Val.update, Option.some.injEq] at hw_upd
        subst hlook; subst hw_upd
        obtain ⟨Ω'_min, hmin, hrel_min⟩ := ReleaseAbsVals.exists_min_rel_m hrel_vals u
        rw [State.removeAbs_set, State.removeAbs_updateAbsVals_self, hA_eq] at hmin
        obtain ⟨Ω₁'_l, hmin₁, rfl⟩ := hmin.pullback_set hfreshAnon (Nat.le_refl u)
        obtain ⟨Ω'_l, u', σ', τ', hmin_l, hlook_u', hupd_u', hsize_τ', hty_τ'⟩ :=
          ReleaseAbsValsMin.of_set_borrowMut hlook₀ hmin₁
        have hfresh_u : Ω₁'_l (.unnamed u) = Option.none := by
          rw [hmin₁.apply_le_bound (id := .unnamed u) (Nat.le_refl u)]
          exact hfreshAnon
        have ⟨hAl_mem, _⟩ := State.mem_abs_of_findAbs? hA_l
        have hvs : ∀ w ∈ A_l.vals, w.containsLoan ℓ₁ = Bool.false :=
          fun w hw => State.FreshLoan.containsLoan_false_of_mem_abs hfreshLoan hAl_mem hw
        have hfreshLoan_l' : Ω'_l.FreshLoan ℓ₁ :=
          ReleaseAbsValsMin.freshLoan hmin_l hvs (hfreshLoan.of_removeAbs A_l.absId)
        have hsize_sym : (Val.sym σ' τ').sizeof = τ.sizeof := by
          simp [Val.sizeof, ← hsize_τ', hsize]
        have hty_sym : EqUpToRegions (stateValTy Ω'_l (.sym σ' τ')) τ := by
          simpa [stateValTy_eq, Val.ty, ← hty_τ'] using hty
        refine ⟨Ω'_l, .step (hId_l ▸ hA_l) (hId_l ▸ hmin_l.to_releaseAbsVals) (hId_l ▸ huniqA_l), ?_⟩
        exact StateRelM.trans₀
          (StateRelM.reborrowMutBorrow hlook_u' hfreshLoan_l' hupd_u' hfresh_u hsize_sym trivial hty_sym)
          hrel_min

theorem endAbstraction_comm_reborrowMutBorrow_ne {Ω_l Ω₁ Ω'_r : State} {h : Hole} {ℓ₀ ℓ₁ : Loan}
    {v : Val} {τ : Ty} {u : Unnamed} {A : RegionAbs}
    (hlook : Ω_l.lookup h = some (.borrowMut ℓ₀ v))
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hupd : Ω_l.update h (.borrowMut ℓ₁ v) = some Ω₁)
    (hfreshAnon : Ω₁ (.unnamed u) = Option.none)
    (hsize : v.sizeof = τ.sizeof)
    (huniq : h.UniqueAbsIn Ω_l)
    (hty : EqUpToRegions (stateValTy Ω_l v) τ)
    (hne : h.root.absId? ≠ some A.absId)
    (hA : (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals ((Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).removeAbs A.absId) A.vals Ω'_r)
    (huniqA : (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).UniqueAbsAt A.absId) :
    ∃ Ω'_l, IsEndAbstractionAt A.absId Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  have hA₁ : Ω₁.findAbs? A.absId = some A := hA
  have huniqA_l : Ω_l.UniqueAbsAt A.absId := State.uniqueAbsAt_of_update_inv hupd huniqA
  have hA_l : Ω_l.findAbs? A.absId = some A := by
    rwa [State.findAbs?_of_update_ne_root_absId hne hupd] at hA₁
  let bound := max (Ω_l.removeAbs A.absId).maxSym (max u h.root.unnamedId)
  obtain ⟨Ω'_min, hmin, hrel_min⟩ := ReleaseAbsVals.exists_min_rel_m hrel_vals bound
  rw [State.removeAbs_set] at hmin
  obtain ⟨Ω₁'_l, hmin₁, rfl⟩ :=
    hmin.pullback_set hfreshAnon
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have hupd_rem : (Ω_l.removeAbs A.absId).update h (.borrowMut ℓ₁ v) = some (Ω₁.removeAbs A.absId) :=
    State.update_removeAbs_ne_root hne hupd
  have hlook_rem : (Ω_l.removeAbs A.absId).lookup h = some (.borrowMut ℓ₀ v) := by
    rw [State.lookup_removeAbs_ne_root Ω_l hne, hlook]
  obtain ⟨Ω'_l, hmin_l, hupd_l'⟩ :=
    hmin₁.pullback_update hupd_rem
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      (fun σ' hgt _ => State.freshSym_of_maxSym_lt (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hgt))
  have hlook_l' : Ω'_l.lookup h = some (.borrowMut ℓ₀ v) := by
    rw [hmin_l.lookup_eq (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)), hlook_rem]
  have hfresh_l' : Ω₁'_l (.unnamed u) = Option.none := by
    rw [hmin₁.apply_le_bound (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))]
    exact hfreshAnon
  have ⟨hA_mem, _⟩ := State.mem_abs_of_findAbs? hA_l
  have hvs : ∀ w ∈ A.vals, w.containsLoan ℓ₁ = Bool.false :=
    fun w hw => State.FreshLoan.containsLoan_false_of_mem_abs hfreshLoan hA_mem hw
  have hfreshLoan_l' : Ω'_l.FreshLoan ℓ₁ :=
    ReleaseAbsValsMin.freshLoan hmin_l hvs (hfreshLoan.of_removeAbs A.absId)
  have huniq_l' : h.UniqueAbsIn Ω'_l :=
    (hmin_l.uniqueAbsIn_iff h).mpr (huniq.removeAbs A.absId)
  refine ⟨Ω'_l, .step hA_l hmin_l.to_releaseAbsVals huniqA_l, ?_⟩
  exact StateRelM.trans₀
    (StateRelM.reborrowMutBorrow hlook_l' hfreshLoan_l' hupd_l' hfresh_l' hsize huniq_l' hty)
    hrel_min

/-- Converts `MergeAbs` to `MergeAbsSameTy`. -/
theorem MergeAbs.to_sameTy {A₀ A₁ A_m : RegionAbs}
    (h : MergeAbs A₀ A₁ A_m) : MergeAbsSameTy A₀ A₁ A_m := by
  induction h with
  | union A₀ A₁ absId => exact .union A₀ A₁ absId
  | sharedCancel hloan hvals₁ _ ih => exact .sharedCancel hloan hvals₁ ih
  | mutCancel hvals₀ hvals₁ _ ih => exact .mutCancel hvals₀ hvals₁ ih

/-- `Reorg.endAbstraction` commutes across `StateRel.mergeAbs` when `A_step.absId = A_m.absId`. -/
theorem endAbstraction_comm_mergeAbs_eq {Ω_l Ω'_r : State} {A₀ A₁ A_m A_step : RegionAbs}
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀)
    (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId)
    (hmerge : MergeAbs A₀ A₁ A_m)
    (huniq₀ : Ω_l.UniqueAbsAt A₀.absId)
    (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
    (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A_m.absId)
    (_hnoDupShr : ∀ ℓ : Loan,
      A₁.containsBorrowShrRes ℓ = Bool.true → A_m.containsBorrowShrRes ℓ = Bool.false →
        ¬ ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ)
    (_hnoDupMut : ∀ ℓ : Loan,
      A₀.containsLoanMut ℓ = Bool.true → A_m.containsLoanMut ℓ = Bool.false →
        ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A_m.containsLoan ℓ = Bool.false)
    (hEq_m : A_step.absId = A_m.absId)
    (hA : (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A_m).findAbs? A_step.absId = some A_step)
    (hrel_vals : ReleaseAbsVals
      ((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A_m).removeAbs A_step.absId)
      A_step.vals Ω'_r)
    (_huniqA : (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A_m).UniqueAbsAt A_step.absId) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r :=
  endAbstraction_comm_mergeAbs_same_ty hA₀ hA₁ hne hmerge.to_sameTy huniq₀ huniq₁ hfreshAbs
    hEq_m hA hrel_vals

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

theorem CanEndAbsWithLoans.to_isEndAbstractionAt_stripAbs {a : AbsId} {Ω Ω' : State}
    (h : CanEndAbsWithLoans a Ω Ω') :
    IsEndAbstractionAt a (Ω.stripAbs a) Ω' := by
  cases h with
  | @mk A hA huniq hrel _ _ =>
    have hId : A.absId = a :=
      eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == a) hA)
    have hfind : (Ω.stripAbs a).findAbs? A.absId =
        some { A with vals := A.vals.map Val.stripLoansShr } := by
      simp [State.findAbs?_stripAbs_self, hId, hA]
    have hrel' : ReleaseAbsVals ((Ω.stripAbs a).removeAbs A.absId)
        (A.vals.map Val.stripLoansShr) Ω' := by
      rwa [hId, State.removeAbs_stripAbs_self]
    have huniq' : (Ω.stripAbs a).UniqueAbsAt A.absId := by
      rwa [hId, State.uniqueAbsAt_stripAbs]
    exact IsEndAbstractionAt.step (A := { A with vals := A.vals.map Val.stripLoansShr })
      hfind hrel' huniq' hId

theorem isEndAbsWithLoans_of_stripAbs {a : AbsId} {Ω Ω' : State}
    (hs : IsEndAbstractionAt a (Ω.stripAbs a) Ω')
    (hextra : ∀ A, Ω.findAbs? a = some A →
      (A.vals.flatMap Val.allLoansShr).Nodup ∧
      ∀ ℓ ∈ A.vals.flatMap Val.allLoansShr,
        (Ω.removeAbs a).FreshLoan ℓ ∧
        ∀ w ∈ A.vals.map Val.stripLoansShr, w.containsLoan ℓ = Bool.false) :
    IsEndAbsWithLoans a Ω Ω' := by
  cases hs with
  | step hfind hrel huniq hId =>
    rw [hId, State.findAbs?_stripAbs_self] at hfind
    cases hA : Ω.findAbs? a with
    | none => simp [hA] at hfind
    | some A =>
      have hA_id : A.absId = a :=
        eq_of_beq (List.find?_some (p := fun (C : RegionAbs) => C.absId == a) hA)
      simp only [hA, Option.map_some, Option.some.injEq] at hfind
      rw [← hfind] at hrel
      simp only [hA_id, State.removeAbs_stripAbs_self] at hrel
      rw [hId, State.uniqueAbsAt_stripAbs] at huniq
      obtain ⟨hnodup, hfresh⟩ := hextra A hA
      exact CanEndAbsWithLoans.mk hA huniq hrel hnodup hfresh |>.to_isEndAbsWithLoans

/-! ## `PostEndAbsSeq` and `AtMostOneEndAbsSeq` -/

/-- Sequence of non-`endAbstraction` `Reorg .llbcPlus` steps that commute directly across
    `StateRelM m` without increasing `m`. -/
inductive PostEndAbsSeq : State → State → Prop where
  | refl (Ω : State) : PostEndAbsSeq Ω Ω
  | trans {Ω₀ Ω₁ Ω₂ : State} :
      PostEndAbsSeq Ω₀ Ω₁ → PostEndAbsSeq Ω₁ Ω₂ → PostEndAbsSeq Ω₀ Ω₂
  | shrResBor {Ω Ω' : State} : IsZeroOrOneEndSharedReservedBorrow Ω Ω' → PostEndAbsSeq Ω Ω'
  | mutBor {Ω Ω' : State} : IsZeroOrOneEndMutBorrow Ω Ω' → PostEndAbsSeq Ω Ω'
  | shrLoanNotAbs {Ω Ω' : State} : IsZeroOrOneEndSharedLoanNotAbs Ω Ω' → PostEndAbsSeq Ω Ω'

theorem PostEndAbsSeq.toEndAbsOrLoanSeq {Ω Ω' : State}
    (h : PostEndAbsSeq Ω Ω') : IsEndAbsOrLoanSeq Ω Ω' := by
  induction h with
  | refl Ω => exact .refl Ω
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | shrResBor h => exact .shrResBor h
  | mutBor h => exact .mutBor h
  | shrLoanNotAbs h => exact .shrLoanNotAbs h

theorem PostEndAbsSeq.toReorg {Ω Ω' : State}
    (h : PostEndAbsSeq Ω Ω') : Reorg .llbcPlus Ω Ω' :=
  h.toEndAbsOrLoanSeq.toReorg

theorem PostEndAbsSeq.comm_stateRelM {m : Nat} {Ω_l Ω_r Ω'_r : State}
    (hΩ_l : Ω_l.WF)
    (hrel : StateRelM m Ω_l Ω_r)
    (hseq : PostEndAbsSeq Ω_r Ω'_r) :
    ∃ Ω'_l, PostEndAbsSeq Ω_l Ω'_l ∧ StateRelM m Ω'_l Ω'_r := by
  induction hseq generalizing Ω_l with
  | refl _ => exact ⟨Ω_l, .refl Ω_l, hrel⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨Ω_mid, hs₁, hrel_mid⟩ := ih₁ hΩ_l hrel
    have hΩ_mid : Ω_mid.WF := Reorg.preserves_wf hΩ_l hs₁.toReorg
    obtain ⟨Ω'_l, hs₂, hrel'⟩ := ih₂ hΩ_mid hrel_mid
    exact ⟨Ω'_l, .trans hs₁ hs₂, hrel'⟩
  | shrResBor hs =>
    obtain ⟨Ω'_l, hs', hrel'⟩ := endSharedReservedBorrow_step_m_eq hrel hΩ_l.noMixedLoans hs
    exact ⟨Ω'_l, .shrResBor hs', hrel'⟩
  | mutBor hs =>
    obtain ⟨Ω'_l, hs', hrel'⟩ := endMutBorrow_step_m_eq hΩ_l hrel hs
    exact ⟨Ω'_l, .mutBor hs', hrel'⟩
  | shrLoanNotAbs hs =>
    obtain ⟨Ω'_l, hs', hrel'⟩ := endSharedLoan_not_insideAbs_step_m_eq hrel hs
    exact ⟨Ω'_l, .shrLoanNotAbs hs', hrel'⟩

/-- At most one `IsEndAbsWithLoans` step followed by `PostEndAbsSeq`. -/
inductive AtMostOneEndAbsSeq : State → State → Prop where
  | post {Ω Ω' : State} : PostEndAbsSeq Ω Ω' → AtMostOneEndAbsSeq Ω Ω'
  | oneAbs {a : AbsId} {Ω₀ Ω₁ Ω₂ : State} :
      IsEndAbsWithLoans a Ω₀ Ω₁ → PostEndAbsSeq Ω₁ Ω₂ → AtMostOneEndAbsSeq Ω₀ Ω₂

theorem AtMostOneEndAbsSeq.ofEndAbs {a : AbsId} {Ω Ω' : State}
    (h : IsEndAbsWithLoans a Ω Ω') : AtMostOneEndAbsSeq Ω Ω' :=
  .oneAbs h (.refl Ω')

theorem AtMostOneEndAbsSeq.appendPost {Ω₀ Ω₁ Ω₂ : State}
    (h : AtMostOneEndAbsSeq Ω₀ Ω₁) (hp : PostEndAbsSeq Ω₁ Ω₂) :
    AtMostOneEndAbsSeq Ω₀ Ω₂ := by
  cases h with
  | post hp₀ => exact .post (.trans hp₀ hp)
  | oneAbs ha hp₀ => exact .oneAbs ha (.trans hp₀ hp)

theorem AtMostOneEndAbsSeq.toEndAbsOrLoanSeq {Ω Ω' : State}
    (h : AtMostOneEndAbsSeq Ω Ω') : IsEndAbsOrLoanSeq Ω Ω' := by
  cases h with
  | post hp => exact hp.toEndAbsOrLoanSeq
  | oneAbs ha hp => exact .trans (.endAbs ha) hp.toEndAbsOrLoanSeq

theorem IsEndLoanNotAbsSeq.toPostEndAbsSeq {Ω Ω' : State}
    (h : IsEndLoanNotAbsSeq Ω Ω') : PostEndAbsSeq Ω Ω' := by
  induction h with
  | refl Ω => exact .refl Ω
  | step h₁ _ ih => exact .trans (.shrLoanNotAbs h₁) ih

theorem endAbsWithLoans_comm_absEndSharedLoan_eq {Ω_l Ω_r Ω'_r : State}
    {h : Hole} {ℓ : Loan} {v : Val} {a : AbsId}
    (hroot : h.root.absId? = some a)
    (hlook : Ω_l.lookup h = some (.loanShr ℓ v))
    (hnoBor : ¬ Ω_l.containsBorrowShrRes ℓ)
    (hupd : Ω_l.update h v = some Ω_r)
    (hfreshLoan : Ω_r.FreshLoan ℓ)
    (huniq : h.UniqueAbsIn Ω_l)
    (hstep : IsEndAbsWithLoans a Ω_r Ω'_r) :
    ∃ Ω'_l, AtMostOneEndAbsSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r :=
  ⟨Ω'_r, .ofEndAbs (.endLoan hroot hlook hnoBor hupd hfreshLoan huniq hstep), .refl Ω'_r⟩

theorem endAbsWithLoans_comm_absEndDupSharedBorrow_eq {Ω_l Ω'_r : State}
    {A_dup : RegionAbs} {ℓ : Loan} {τ₁ τ₂ : Ty} {pre suf : List Val} {a : AbsId}
    (hA_dup : Ω_l.findAbs? A_dup.absId = some A_dup)
    (hvals : A_dup.vals = pre ++ [.borrowShr ℓ τ₁, .borrowShr ℓ τ₂] ++ suf)
    (hloan : ∃ h v, Ω_l.lookup h = some (.loanShr ℓ v))
    (huniq_dup : Ω_l.UniqueAbsAt A_dup.absId)
    (hEq_id : a = A_dup.absId)
    (hstep : IsEndAbsWithLoans a (Ω_l.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)) Ω'_r) :
    ∃ Ω'_l, AtMostOneEndAbsSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  subst hEq_id
  obtain ⟨h_l, v_l, hlook_l⟩ := hloan
  rcases hstep.to_canEndAbsWithLoans with ⟨hA, _, hrel_vals, hnodup, hfresh⟩
  rw [State.findAbs?_updateAbsVals_self hA_dup] at hA
  injection hA with hA_eq; subst hA_eq
  rw [State.removeAbs_updateAbsVals_self] at hrel_vals hfresh
  let bound := h_l.root.unnamedId
  obtain ⟨Ω'_min, hmin, hrel_min⟩ := ReleaseAbsVals.exists_min_rel_m hrel_vals bound
  obtain ⟨u_dup, hgt_dup, hfresh_dup⟩ := Ω'_min.exists_fresh_unnamed_gt bound
  have hperm_strip : (((pre ++ [Val.borrowShr ℓ τ₁] ++ suf).map Val.stripLoansShr) ++ [Val.borrowShr ℓ τ₂]).Perm
      (A_dup.vals.map Val.stripLoansShr) := by
    have hperm_raw : ((pre ++ [Val.borrowShr ℓ τ₁] ++ suf) ++ [Val.borrowShr ℓ τ₂]).Perm A_dup.vals := by
      rw [hvals]
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        List.Perm.append_left pre
          (List.Perm.cons (Val.borrowShr ℓ τ₁) (List.perm_append_singleton (Val.borrowShr ℓ τ₂) suf))
    simpa [Val.stripLoansShr] using hperm_raw.map Val.stripLoansShr
  have hrel_dup : ReleaseAbsVals (Ω_l.removeAbs A_dup.absId) (A_dup.vals.map Val.stripLoansShr)
      (Ω'_min.set (.unnamed u_dup) (.borrowShr ℓ τ₂)) :=
    (hmin.to_releaseAbsVals.snoc_sharedBorrow_local hfresh_dup).of_perm hperm_strip.symm
  have hall_eq : A_dup.vals.flatMap Val.allLoansShr =
      (pre ++ [Val.borrowShr ℓ τ₁] ++ suf).flatMap Val.allLoansShr := by
    simp [hvals, Val.allLoansShr]
  have hcan_dup : CanEndAbsWithLoans A_dup.absId Ω_l (Ω'_min.set (.unnamed u_dup) (.borrowShr ℓ τ₂)) := by
    refine ⟨hA_dup, huniq_dup, hrel_dup, hall_eq ▸ hnodup, ?_⟩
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
      rw [heq, Hole.ofRoot] at h_eq; rw [h_eq] at hlook_l
      cases hlook₀ : Ω_l.lookup (.abs A_dup.absId idx) with
      | none => rw [State.lookup_append_none hlook₀] at hlook_l; contradiction
      | some w =>
        rw [State.lookup_append hlook₀] at hlook_l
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
    rw [hmin.lookup_eq (Nat.le_refl bound), State.lookup_removeAbs_ne_root Ω_l hne_loan, hlook_l]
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
  exact ⟨Ω'_min.set (.unnamed u_dup) (.bot (.ref 0 τ₂)),
    .oneAbs hcan_dup.to_isEndAbsWithLoans (.shrResBor hstep_shr),
    (StateRelM.of_set_bot hfresh_dup).trans₀ hrel_min⟩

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
    ∀ n {Ω : State} {h : Hole} {u₀ : Val},
      u₀.allLoansShr.length = n →
      h.insideAbs = Bool.false →
      Ω.lookup h = some u₀ →
      (∀ ℓ' ∈ u₀.allLoansShr, ¬ Ω.containsBorrowShrRes ℓ') →
      ∃ Ω', Ω.update h u₀.stripLoansShr = some Ω' ∧ PostEndAbsSeq Ω Ω'
  | 0, Ω, h, u₀, hlen, hnotAbs, hlook, _ => by
    have hnil : u₀.allLoansShr = [] := List.eq_nil_of_length_eq_zero hlen
    rw [Val.stripLoansShr_eq_self_of_allLoansShr_nil hnil]
    exact ⟨Ω, State.update_self_of_lookup_not_insideAbs hnotAbs hlook, .refl Ω⟩
  | n + 1, Ω, h, u₀, hlen, hnotAbs, hlook, hnoBor => by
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
    have hstep₁ : IsZeroOrOneEndSharedLoanNotAbs Ω Ω_mid :=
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
      endHoleLoansShr_aux n hlen_mid hnotAbs hlook_mid hnoBor_mid
    rw [hs_mid, State.update_idem hupd_mid] at hupd_fin
    exact ⟨Ω', hupd_fin, .trans (.shrLoanNotAbs hstep₁) hseq_rest⟩

private theorem endHoleLoansShr {Ω : State} {h : Hole} {u₀ : Val}
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω.lookup h = some u₀)
    (hnoBor : ∀ ℓ' ∈ u₀.allLoansShr, ¬ Ω.containsBorrowShrRes ℓ') :
    ∃ Ω', Ω.update h u₀.stripLoansShr = some Ω' ∧ PostEndAbsSeq Ω Ω' :=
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

private theorem ToAbs.locate_mem {v : Val} {As : List RegionAbs} {A : RegionAbs}
    {Ω_base Ω'_r : State}
    (hto : ToAbs v As)
    (hmemA : A ∈ As)
    (hrel : ReleaseAbsVals Ω_base (A.vals.map Val.stripLoansShr) Ω'_r)
    (henv : v.isEnvVal = Bool.true) :
    ∃ (vh : ValHole) (u₀ : Val),
      v.lookup vh = some u₀ ∧
      u₀.allLoansShr = A.vals.flatMap Val.allLoansShr ∧
      ∀ v₁, v.update vh u₀.stripLoansShr = some v₁ →
        (Ω'_r = Ω_base ∧ ToAbs v₁ (As.filter (fun B => B.absId != A.absId))) ∨
        (∃ A₁ : RegionAbs,
          A₁.absId = A.absId ∧
          ReleaseAbsVals Ω_base A₁.vals Ω'_r ∧
          ToAbs v₁ (As.map (fun B => if B.absId == A.absId then A₁ else B))) := by
  induction hto with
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
    exact Or.inr ⟨_, rfl, hrel, by simpa using ToAbs.plain absId regions hp⟩
  | sumLeft _ ih =>
    obtain ⟨vh₀, u₀, hl₀, hall₀, hkont⟩ := ih hmemA henv
    refine ⟨Hole.ValHole.prepend .left vh₀, u₀,
      by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl₀, hall₀, fun v₁ hv₁ => ?_⟩
    rw [Val.update_prepend] at hv₁
    rcases Option.map_eq_some_iff.mp hv₁ with ⟨v'₁, hv'₁, rfl⟩
    rcases hkont v'₁ hv'₁ with ⟨hEq, hto'⟩ | ⟨A₁, hId, hrel₁, hto₁⟩
    · exact Or.inl ⟨hEq, .sumLeft hto'⟩
    · exact Or.inr ⟨A₁, hId, hrel₁, .sumLeft hto₁⟩
  | sumRight _ ih =>
    obtain ⟨vh₀, u₀, hl₀, hall₀, hkont⟩ := ih hmemA henv
    refine ⟨Hole.ValHole.prepend .right vh₀, u₀,
      by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl₀, hall₀, fun v₁ hv₁ => ?_⟩
    rw [Val.update_prepend] at hv₁
    rcases Option.map_eq_some_iff.mp hv₁ with ⟨v'₁, hv'₁, rfl⟩
    rcases hkont v'₁ hv'₁ with ⟨hEq, hto'⟩ | ⟨A₁, hId, hrel₁, hto₁⟩
    · exact Or.inl ⟨hEq, .sumRight hto'⟩
    · exact Or.inr ⟨A₁, hId, hrel₁, .sumRight hto₁⟩
  | @pair v_l v_r As_l As_r hl hr hdisj ih_l ih_r =>
    simp only [Val.isEnvVal, Bool.and_eq_true] at henv
    rcases List.mem_append.mp hmemA with hm_l | hm_r
    · obtain ⟨vh₀, u₀, hl₀, hall₀, hkont⟩ := ih_l hm_l henv.1
      have hne_r : ∀ B ∈ As_r, B.absId ≠ A.absId := fun B hB hEq =>
        hdisj A.absId (List.mem_map_of_mem hm_l) (hEq ▸ List.mem_map_of_mem hB)
      have hfilt_r : As_r.filter (fun B => B.absId != A.absId) = As_r :=
        List.filter_eq_self.mpr fun B hB => bne_iff_ne.mpr (hne_r B hB)
      refine ⟨Hole.ValHole.prepend .fst vh₀, u₀,
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl₀, hall₀, fun v₁ hv₁ => ?_⟩
      rw [Val.update_prepend] at hv₁
      rcases Option.map_eq_some_iff.mp hv₁ with ⟨v'₁, hv'₁, rfl⟩
      rcases hkont v'₁ hv'₁ with ⟨hEq, hto'⟩ | ⟨A₁, hId, hrel₁, hto₁⟩
      · refine Or.inl ⟨hEq, ?_⟩
        rw [List.filter_append, hfilt_r]
        refine .pair hto' hr (fun id hid => hdisj id ?_)
        obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hid
        exact List.mem_map_of_mem (List.mem_filter.mp hB).1
      · refine Or.inr ⟨A₁, hId, hrel₁, ?_⟩
        have hmap_r : As_r.map (fun B => if B.absId == A.absId then A₁ else B) = As_r :=
          List.map_congr_left (fun B hB => by simp [beq_false_of_ne (hne_r B hB)]) |>.trans (List.map_id _)
        rw [List.map_append, hmap_r]
        exact .pair hto₁ hr (fun id hid => hdisj id (absId_mem_of_replaceAt hId hm_l hid))
    · obtain ⟨vh₀, u₀, hl₀, hall₀, hkont⟩ := ih_r hm_r henv.2
      have hne_l : ∀ B ∈ As_l, B.absId ≠ A.absId := fun B hB hEq =>
        hdisj B.absId (List.mem_map_of_mem hB) (hEq ▸ List.mem_map_of_mem hm_r)
      have hfilt_l : As_l.filter (fun B => B.absId != A.absId) = As_l :=
        List.filter_eq_self.mpr fun B hB => bne_iff_ne.mpr (hne_l B hB)
      refine ⟨Hole.ValHole.prepend .snd vh₀, u₀,
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl₀, hall₀, fun v₁ hv₁ => ?_⟩
      rw [Val.update_prepend] at hv₁
      rcases Option.map_eq_some_iff.mp hv₁ with ⟨v'₁, hv'₁, rfl⟩
      rcases hkont v'₁ hv'₁ with ⟨hEq, hto'⟩ | ⟨A₁, hId, hrel₁, hto₁⟩
      · refine Or.inl ⟨hEq, ?_⟩
        rw [List.filter_append, hfilt_l]
        refine .pair hl hto' (fun id hid hid_r => hdisj id hid ?_)
        obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hid_r
        exact List.mem_map_of_mem (List.mem_filter.mp hB).1
      · refine Or.inr ⟨A₁, hId, hrel₁, ?_⟩
        have hmap_l : As_l.map (fun B => if B.absId == A.absId then A₁ else B) = As_l :=
          List.map_congr_left (fun B hB => by simp [beq_false_of_ne (hne_l B hB)]) |>.trans (List.map_id _)
        rw [List.map_append, hmap_l]
        exact .pair hl hto₁ (fun id hid hid_r => hdisj id hid (absId_mem_of_replaceAt hId hm_r hid_r))
  | sharedBorrow absId regions ℓ τ =>
    rcases List.mem_singleton.mp hmemA with rfl
    refine ⟨.here, .borrowShr ℓ τ, rfl, rfl, fun v₁ hv₁ => ?_⟩
    simp only [Val.update, Val.stripLoansShr, Option.some.injEq] at hv₁; subst hv₁
    exact Or.inr ⟨_, rfl, hrel, by simpa using ToAbs.sharedBorrow absId regions ℓ τ⟩
  | mutLoan absId regions ℓ τ =>
    rcases List.mem_singleton.mp hmemA with rfl
    exact False.elim (hrel.not_loanMut_mem (.head []))
  | @mutBorrow ℓ w As_in absId regions τ hnoBorBot hinner _ hsize hty =>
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
      | @mutBorrow _ _ _ _ _ u' σ τ' hfa hfs hrest _ hty_ign _ =>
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
        have hEq := ReleaseAbsVals.eq_of_all_hasNoLoansOrBorrows hrest htail_nlb
        subst hEq
        let A₁ : RegionAbs :=
          { absId := absId, regions := regions, vals := [.borrowMut ℓ (.ignored τ)] }
        have hrel₁ : ReleaseAbsVals Ω_base A₁.vals
            (Ω_base.set (.unnamed u') (.borrowMut ℓ (.sym σ τ))) :=
          .mutBorrow hfa hfs (.nil _) rfl rfl rfl
        have hto₁ : ToAbs (.borrowMut ℓ w.stripLoansShr) [A₁] :=
          ToAbs.mutBorrow absId regions hw_nbb (.empty hw_nlb) (by simp)
            (by simpa using hsize) (by simpa using hty)
        exact Or.inr ⟨A₁, rfl, hrel₁, by simpa using hto₁⟩
  | sharedLoan absId regions ℓ w =>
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
      exact Or.inl ⟨rfl, by simpa using ToAbs.empty hp⟩
    | @sharedBorrow _ _ ℓ_b τ_b _ u' hf hrest =>
      cases hrest
      let A₁ : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ_b τ_b] }
      exact Or.inr ⟨A₁, rfl, .sharedBorrow hf (.nil _),
        by simpa using ToAbs.sharedBorrow absId regions ℓ_b τ_b⟩
    | @mutBorrow _ _ ℓ_b w_b _ u' σ τ hfa hfs hrest hsize hty hv' =>
      cases hrest
      have hw_b_plain : w_b.isPlainVal = Bool.true :=
        Val.isPlainVal_of_isPlainOrIgnored_of_isEnvVal hv' hws_env
      obtain ⟨hw_b_nbb, hw_b_nlb⟩ :=
        Val.hasNoBorrowsOrBot_and_hasNoLoansOrBorrows_of_isPlainVal hw_b_plain
      let A₁ : RegionAbs :=
        { absId := absId, regions := regions, vals := [.borrowMut ℓ_b (.ignored τ)] }
      have hrel₁ : ReleaseAbsVals Ω_base A₁.vals
          (Ω_base.set (.unnamed u') (.borrowMut ℓ_b (.sym σ τ))) :=
        .mutBorrow hfa hfs (.nil _) rfl rfl rfl
      have hto₁ : ToAbs (.borrowMut ℓ_b w_b) [A₁] :=
        ToAbs.mutBorrow absId regions hw_b_nbb (.empty hw_b_nlb) (by simp) hsize hty
      exact Or.inr ⟨A₁, rfl, hrel₁, by simpa using hto₁⟩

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
    {Ω_l Ω'_r : State} {u : Unnamed} {v : Val} {As : List RegionAbs} {a : AbsId}
    (hlook : Ω_l (.unnamed u) = some v)
    (htoAbs : ToAbs v As)
    (hnodup : (As.map RegionAbs.absId).Nodup)
    (hfresh : ∀ B ∈ As, Ω_l.FreshAbsId B.absId)
    (hnot_ne : ¬ ∀ B ∈ As, B.absId ≠ a)
    (henv : v.isEnvVal = Bool.true)
    (hstep : IsEndAbsWithLoans a ((Ω_l.erase (.unnamed u)).pushAbsList As) Ω'_r) :
    ∃ Ω'_l, AtMostOneEndAbsSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  have hex : ∃ B ∈ As, B.absId = a :=
    Classical.byContradiction fun hall => hnot_ne (fun B hB hEq => hall ⟨B, hB, hEq⟩)
  obtain ⟨B₀, hB₀_mem, hB₀_id⟩ := hex
  have hfreshA : Ω_l.FreshAbsId a := hB₀_id ▸ hfresh B₀ hB₀_mem
  cases hstep.to_canEndAbsWithLoans with
  | @mk A hA _ hrel_vals _ hfresh_loans =>
    have hId : A.absId = a :=
      eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == a) hA)
    subst hId
    have hmemA : A ∈ As := by
      simp only [State.findAbs?, State.pushAbsList, State.erase_abs, List.find?_append] at hA
      have hnone : Ω_l.abs.find? (fun B => B.absId == A.absId) = Option.none :=
        List.find?_eq_none.mpr fun C hC hEq => hfreshA ⟨C, hC, eq_of_beq hEq⟩
      rw [hnone, Option.none_or] at hA
      exact List.mem_of_find?_eq_some hA
    let As' := As.filter (fun B => B.absId != A.absId)
    let Ω_base := (Ω_l.erase (.unnamed u)).pushAbsList As'
    have hrem_eq : ((Ω_l.erase (.unnamed u)).pushAbsList As).removeAbs A.absId = Ω_base :=
      State.removeAbs_pushAbsList_eq hfreshA
    rw [hrem_eq] at hrel_vals hfresh_loans
    obtain ⟨vh, u₀, hl_vh, hall_u₀, hkont⟩ := htoAbs.locate_mem hmemA hrel_vals henv
    have hnoBor_u₀ : ∀ ℓ' ∈ u₀.allLoansShr, ¬ Ω_l.containsBorrowShrRes ℓ' := by
      intro ℓ' hℓ'
      obtain ⟨hf_base, hf_strip⟩ := hfresh_loans ℓ' (hall_u₀ ▸ hℓ')
      rintro (⟨id', z, hget, hcon⟩ | ⟨B, hB, hcon⟩)
      · by_cases hid : id' = .unnamed u
        · subst hid; rw [hlook] at hget; injection hget with hz; subst hz
          obtain ⟨B, hB, y, hy, hyc⟩ := htoAbs.containsBorrowShrRes_mem hcon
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
            simp only [Ω_base, State.pushAbsList_apply, State.erase_ne Ω_l hid]; exact hget
          exact hf_base (Or.inl ⟨id', z, hg_base, Val.containsLoan_of_containsBorrowShrRes hcon⟩)
      · obtain ⟨y, hy, hyc⟩ := List.any_eq_true.mp hcon
        exact hf_base (Or.inr ⟨B, List.mem_append_left As' hB,
          List.any_eq_true.mpr ⟨y, hy, Val.containsLoan_of_containsBorrowShrRes hyc⟩⟩)
    have hlook_root : Ω_l.lookup (.id (.unnamed u)) = some v := hlook
    have hlook_full : Ω_l.lookup ((Hole.id (.unnamed u)).append vh) = some u₀ := by
      rw [State.lookup_append hlook_root]; exact hl_vh
    have hnotAbs_full : ((Hole.id (.unnamed u)).append vh).insideAbs = Bool.false := by
      rw [Hole.insideAbs_append]; rfl
    obtain ⟨Ω_l₁, hupd_full, hseq⟩ := endHoleLoansShr hnotAbs_full hlook_full hnoBor_u₀
    obtain ⟨v₁, hv₁_upd, hupd_root⟩ := State.update_append_inv hlook_root vh hupd_full
    simp only [State.update, Option.some.injEq] at hupd_root; subst hupd_root
    let Ω_s := Ω_l.set (.unnamed u) v₁
    have herase_s : Ω_s.erase (.unnamed u) = Ω_l.erase (.unnamed u) :=
      State.erase_set_self Ω_l (.unnamed u) v₁
    have hlook_s : Ω_s (.unnamed u) = some v₁ := State.set_self _ _ _
    rcases hkont v₁ hv₁_upd with ⟨rfl, hto'⟩ | ⟨A₁, hId₁, hrel₁, hto₁⟩
    · have hstep_to := StateRelM.toAbs hlook_s hto' hto'.nodup_absId
        (fun B hB => hfresh B (List.mem_filter.mp hB).1)
      rw [herase_s] at hstep_to
      exact ⟨Ω_s, .post hseq, hstep_to⟩
    · let As₁ := As.map (fun B => if B.absId == A.absId then A₁ else B)
      have hmap_ids : As₁.map RegionAbs.absId = As.map RegionAbs.absId := by
        simp only [As₁, List.map_map]
        congr 1; funext B; simp only [Function.comp_apply]
        by_cases h : B.absId == A.absId
        · simp [hId₁, eq_of_beq h]
        · simp [h]
      have hfresh₁ : ∀ B ∈ As₁, Ω_s.FreshAbsId B.absId := by
        intro B hB
        have hid_mem : B.absId ∈ As.map RegionAbs.absId := hmap_ids ▸ List.mem_map_of_mem hB
        obtain ⟨C, hC, hCid⟩ := List.mem_map.mp hid_mem
        exact hCid ▸ hfresh C hC
      have hA₁_mem : A₁ ∈ As₁ := by
        exact List.mem_map.mpr ⟨A, hmemA, by simp⟩
      have hnot_ne₁ : ¬ ∀ B ∈ As₁, B.absId ≠ A₁.absId := fun hall => hall A₁ hA₁_mem rfl
      have hfind_As₁ : As₁.find? (fun B => B.absId == A₁.absId) = some A₁ :=
        find?_replaceAt hnodup hmemA hId₁
      have hfind₁ : ((Ω_s.erase (.unnamed u)).pushAbsList As₁).findAbs? A₁.absId = some A₁ := by
        rw [herase_s]
        simp only [State.findAbs?, State.pushAbsList, State.erase_abs, List.find?_append]
        have hnone : Ω_l.abs.find? (fun B => B.absId == A₁.absId) = Option.none :=
          List.find?_eq_none.mpr fun C hC hEq => hfreshA ⟨C, hC, (eq_of_beq hEq).trans hId₁⟩
        rw [hnone, Option.none_or]; exact hfind_As₁
      have hfilt_As₁ : As₁.filter (fun B => B.absId != A₁.absId) = As' :=
        filter_replaceAt As hId₁
      have hrem₁ : ((Ω_s.erase (.unnamed u)).pushAbsList As₁).removeAbs A₁.absId = Ω_base := by
        rw [herase_s, State.removeAbs_pushAbsList_eq (hId₁ ▸ hfreshA), hfilt_As₁]
      have hrel_to := endAbstraction_comm_toAbs_mem hlook_s hto₁ (hmap_ids ▸ hnodup)
        hfresh₁ hnot_ne₁ hfind₁ (hrem₁ ▸ hrel₁)
      exact ⟨Ω_s, .post hseq, hrel_to⟩

/-! ## Step 8a: `IsEndAbsWithLoans` Commutation (Unchanged / Rewritten `a`) -/

theorem IsEndAbsWithLoans.stripAbs_step {a : AbsId} {Ω Ω' : State}
    (h : IsEndAbsWithLoans a Ω Ω') :
    ∃ A : RegionAbs, (Ω.stripAbs a).findAbs? A.absId = some A ∧
      ReleaseAbsVals ((Ω.stripAbs a).removeAbs A.absId) A.vals Ω' ∧
      (Ω.stripAbs a).UniqueAbsAt A.absId ∧ A.absId = a := by
  cases h.to_canEndAbsWithLoans.to_isEndAbstractionAt_stripAbs with
  | @step A hA hrel huniq hId => exact ⟨A, hA, hrel, huniq, hId⟩

theorem lift_isEndAbsWithLoans_unchanged {a : AbsId} {Ω_l Ω_r Ω'_l Ω'_r : State}
    (hstep : IsEndAbsWithLoans a Ω_r Ω'_r)
    (hs_l : IsEndAbstractionAt a (Ω_l.stripAbs a) Ω'_l)
    (hfind_eq : Ω_r.findAbs? a = Ω_l.findAbs? a)
    (hf_back : ∀ A, Ω_l.findAbs? a = some A → ∀ ℓ ∈ A.vals.flatMap Val.allLoansShr,
      (Ω_r.removeAbs a).FreshLoan ℓ → (Ω_l.removeAbs a).FreshLoan ℓ) :
    IsEndAbsWithLoans a Ω_l Ω'_l := by
  refine isEndAbsWithLoans_of_stripAbs hs_l (fun A hA_l => ?_)
  cases hstep.to_canEndAbsWithLoans with
  | @mk A_r hA_r _ _ hnodup hfresh =>
    rw [hfind_eq, hA_l] at hA_r
    injection hA_r with hEq; subst hEq
    exact ⟨hnodup, fun ℓ hℓ => ⟨hf_back A hA_l ℓ hℓ (hfresh ℓ hℓ).1, (hfresh ℓ hℓ).2⟩⟩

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

theorem endAbsWithLoans_comm_freshSharedBorrow {Ω_l Ω'_r : State} {h : Hole} {ℓ : Loan} {v : Val}
    {u : Unnamed} {τ : Ty} {a : AbsId}
    (hlook : Ω_l.lookup h = some (.loanShr ℓ v))
    (hfreshAnon : Ω_l (.unnamed u) = Option.none)
    (hty : EqUpToRegions v.ty τ)
    (hstep : IsEndAbsWithLoans a (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)) Ω'_r) :
    ∃ Ω'_l, AtMostOneEndAbsSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  have hne : h.root.absId? ≠ some a := by
    intro heq
    cases hstep.to_canEndAbsWithLoans with
    | @mk A hA _ _ _ hfresh =>
      have hA_l : Ω_l.findAbs? a = some A := hA
      have hf := (hfresh ℓ (mem_flatMap_allLoansShr_of_lookup hA_l heq hlook)).1
      rw [State.removeAbs_set] at hf
      have hc := (State.FreshLoan.of_set_none_local (Ω := Ω_l.removeAbs _) hfreshAnon hf).2
      simp [Val.containsLoan] at hc
  have hlook_st : (Ω_l.stripAbs a).lookup h = some (.loanShr ℓ v) := by
    rw [State.lookup_stripAbs_ne Ω_l hne, hlook]
  obtain ⟨A_st, hA_st, hrel_st, huniq_st, hId_st⟩ := hstep.stripAbs_step
  subst hId_st
  rw [State.stripAbs_set] at hA_st hrel_st huniq_st
  obtain ⟨Ω'_l, hs_l, hrel'⟩ :=
    endAbstraction_comm_freshSharedBorrow hlook_st hfreshAnon hty hA_st hrel_st huniq_st
  refine ⟨Ω'_l, .ofEndAbs (lift_isEndAbsWithLoans_unchanged hstep hs_l rfl (fun _ _ _ _ hf => ?_)), hrel'⟩
  rw [State.removeAbs_set] at hf
  exact (State.FreshLoan.of_set_none_local (Ω := Ω_l.removeAbs _) hfreshAnon hf).1

theorem endAbsWithLoans_comm_freshMutLoan {Ω_l Ω₁ Ω'_r : State} {h : Hole} {v : Val}
    {ℓ : Loan} {τ : Ty} {u : Unnamed} {a : AbsId}
    (hlook : Ω_l.lookup h = some v)
    (hfreshLoan : Ω_l.FreshLoan ℓ)
    (hupd : Ω_l.update h (.loanMut ℓ τ) = some Ω₁)
    (hfreshAnon : Ω₁ (.unnamed u) = Option.none)
    (hsize : v.sizeof = τ.sizeof)
    (hnotInShr : h.insideSharedValue = Bool.false)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hty : EqUpToRegions (stateValTy Ω_l v) τ)
    (hstep : IsEndAbsWithLoans a (Ω₁.set (.unnamed u) (.borrowMut ℓ v)) Ω'_r) :
    ∃ Ω'_l, AtMostOneEndAbsSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  have hne : h.root.absId? ≠ some a := Hole.root_absId?_ne_some_of_not_insideAbs hnotInAbs a
  have hlook_st : (Ω_l.stripAbs a).lookup h = some v := by
    rw [State.lookup_stripAbs_ne Ω_l hne, hlook]
  have hupd_st : (Ω_l.stripAbs a).update h (.loanMut ℓ τ) = some (Ω₁.stripAbs a) :=
    State.update_stripAbs_ne hne hupd
  obtain ⟨A_st, hA_st, hrel_st, huniq_st, hId_st⟩ := hstep.stripAbs_step
  subst hId_st
  rw [State.stripAbs_set] at hA_st hrel_st huniq_st
  obtain ⟨Ω'_l, hs_l, hrel'⟩ := endAbstraction_comm_freshMutLoan
    hlook_st (hfreshLoan.stripAbs _) hupd_st hfreshAnon hsize hnotInShr hnotInAbs hty hA_st hrel_st huniq_st
  have hfind_eq : (Ω₁.set (.unnamed u) (.borrowMut ℓ v)).findAbs? _ = Ω_l.findAbs? _ :=
    State.findAbs?_of_update_ne_root_absId (Ω' := Ω₁) hne hupd
  refine ⟨Ω'_l, .ofEndAbs (lift_isEndAbsWithLoans_unchanged hstep hs_l hfind_eq (fun _ _ _ _ hf => ?_)), hrel'⟩
  rw [State.removeAbs_set] at hf
  obtain ⟨hf₁, hbv⟩ := State.FreshLoan.of_set_none_local (Ω := Ω₁.removeAbs _) hfreshAnon hf
  simp only [Val.containsLoan, Bool.or_eq_false_iff] at hbv
  exact State.FreshLoan.of_update_removeAbs_ne hlook hupd
    (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs) hne hbv.2 hf₁

theorem endAbsWithLoans_comm_freshSharedLoan_ne {Ω_l Ω_r Ω'_r : State} {h : Hole} {v : Val}
    {ℓ : Loan} {a : AbsId}
    (hlook : Ω_l.lookup h = some v)
    (hfreshLoan : Ω_l.FreshLoan ℓ)
    (hupd : Ω_l.update h (.loanShr ℓ v) = some Ω_r)
    (hnotLoanShr : ∀ ℓ₀ w, v ≠ .loanShr ℓ₀ w)
    (huniq : h.UniqueAbsIn Ω_l)
    (hnotStepShr : ∀ h', h ≠ .step h' .loanShr)
    (hcan : v.canTakeImmBor = Bool.true)
    (hne : h.root.absId? ≠ some a)
    (hstep : IsEndAbsWithLoans a Ω_r Ω'_r) :
    ∃ Ω'_l, AtMostOneEndAbsSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  have hlook_st : (Ω_l.stripAbs a).lookup h = some v := by
    rw [State.lookup_stripAbs_ne Ω_l hne, hlook]
  have hupd_st : (Ω_l.stripAbs a).update h (.loanShr ℓ v) = some (Ω_r.stripAbs a) :=
    State.update_stripAbs_ne hne hupd
  obtain ⟨A_st, hA_st, hrel_st, huniq_st, hId_st⟩ := hstep.stripAbs_step
  subst hId_st
  obtain ⟨Ω'_l, hs_l, hrel'⟩ := endAbstraction_comm_freshSharedLoan
    hlook_st (hfreshLoan.stripAbs _) hupd_st hnotLoanShr (huniq.stripAbs_ne hne) hnotStepShr hcan hA_st hrel_st huniq_st
  have hfind_eq := State.findAbs?_of_update_ne_root_absId hne hupd
  refine ⟨Ω'_l, .ofEndAbs (lift_isEndAbsWithLoans_unchanged hstep hs_l hfind_eq (fun _ _ _ _ hf => ?_)), hrel'⟩
  have hlook_rem : (Ω_r.removeAbs A_st.absId).lookup h = some (.loanShr ℓ v) := by
    rw [State.lookup_removeAbs_ne_root Ω_r hne, State.lookup_of_update hupd]
  have hc := hf.containsLoan_false_of_lookup hlook_rem
  simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc
  exact State.FreshLoan.of_update_removeAbs_ne hlook hupd huniq hne hc.2 hf

theorem endAbsWithLoans_comm_toSymbolic_ne {Ω_l Ω_r Ω'_r : State} {h : Hole} {v : Val}
    {σ : SymId} {τ : Ty} {a : AbsId}
    (hlook : Ω_l.lookup h = some v)
    (hplain : v.isPlainVal = Bool.true)
    (hfresh : Ω_l.FreshSym σ)
    (hupd : Ω_l.update h (.sym σ τ) = some Ω_r)
    (hsize : v.sizeof = τ.sizeof)
    (hty : v.ty = τ)
    (huniq_sym : h.UniqueAbsIn Ω_l)
    (hne : h.root.absId? ≠ some a)
    (hstep : IsEndAbsWithLoans a Ω_r Ω'_r) :
    ∃ Ω'_l, AtMostOneEndAbsSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  have hlook_st : (Ω_l.stripAbs a).lookup h = some v := by
    rw [State.lookup_stripAbs_ne Ω_l hne, hlook]
  have hupd_st : (Ω_l.stripAbs a).update h (.sym σ τ) = some (Ω_r.stripAbs a) :=
    State.update_stripAbs_ne hne hupd
  obtain ⟨A_st, hA_st, hrel_st, huniq_st, hId_st⟩ := hstep.stripAbs_step
  subst hId_st
  obtain ⟨Ω'_l, hs_l, hrel'⟩ := endAbstraction_comm_toSymbolic_ne
    hlook_st hplain ((State.freshSym_stripAbs Ω_l _ σ).mpr hfresh) hupd_st hsize hty
    (huniq_sym.stripAbs_ne hne) hne hA_st hrel_st huniq_st
  have hfind_eq := State.findAbs?_of_update_ne_root_absId hne hupd
  refine ⟨Ω'_l, .ofEndAbs (lift_isEndAbsWithLoans_unchanged hstep hs_l hfind_eq (fun _ _ ℓ' _ hf => ?_)), hrel'⟩
  exact State.FreshLoan.of_update_removeAbs_ne hlook hupd huniq_sym hne
    (Val.containsLoan_false_of_isPlainVal hplain ℓ') hf

theorem endAbsWithLoans_comm_moveValue {Ω_l Ω₁ Ω'_r : State} {h : Hole} {v : Val}
    {u : Unnamed} {τ : Ty} {a : AbsId}
    (hlook : Ω_l.lookup h = some v)
    (hnoOuterLoan : v.hasOuterLoan = Bool.false)
    (hnotInBor : h.insideBorrowedValue = Bool.false)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hupd : Ω_l.update h (.bot τ) = some Ω₁)
    (hfresh : Ω₁ (.unnamed u) = Option.none)
    (hsize : v.sizeof = τ.sizeof)
    (hnotBot : v.isBot = Bool.false)
    (hty : EqUpToRegions (stateValTy Ω_l v) τ)
    (hstep : IsEndAbsWithLoans a (Ω₁.set (.unnamed u) v) Ω'_r) :
    ∃ Ω'_l, AtMostOneEndAbsSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  have hne : h.root.absId? ≠ some a := Hole.root_absId?_ne_some_of_not_insideAbs hnotInAbs a
  have hlook_st : (Ω_l.stripAbs a).lookup h = some v := by
    rw [State.lookup_stripAbs_ne Ω_l hne, hlook]
  have hupd_st : (Ω_l.stripAbs a).update h (.bot τ) = some (Ω₁.stripAbs a) :=
    State.update_stripAbs_ne hne hupd
  obtain ⟨A_st, hA_st, hrel_st, huniq_st, hId_st⟩ := hstep.stripAbs_step
  subst hId_st
  rw [State.stripAbs_set] at hA_st hrel_st huniq_st
  obtain ⟨Ω'_l, hs_l, hrel'⟩ := endAbstraction_comm_moveValue
    hlook_st hnoOuterLoan hnotInBor hnotInAbs hupd_st hfresh hsize hnotBot hty hA_st hrel_st huniq_st
  have hfind_eq : (Ω₁.set (.unnamed u) v).findAbs? _ = Ω_l.findAbs? _ :=
    State.findAbs?_of_update_ne_root_absId (Ω' := Ω₁) hne hupd
  refine ⟨Ω'_l, .ofEndAbs (lift_isEndAbsWithLoans_unchanged hstep hs_l hfind_eq (fun _ _ _ _ hf => ?_)), hrel'⟩
  rw [State.removeAbs_set] at hf
  obtain ⟨hf₁, hv_false⟩ := State.FreshLoan.of_set_none_local (Ω := Ω₁.removeAbs _) hfresh hf
  exact State.FreshLoan.of_update_removeAbs_ne hlook hupd
    (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs) hne hv_false hf₁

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

theorem endAbsWithLoans_comm_toAbs_not_mem {Ω_l Ω'_r : State} {u : Unnamed} {v : Val}
    {As : List RegionAbs} {a : AbsId}
    (hlook : Ω_l (.unnamed u) = some v)
    (htoAbs : ToAbs v As)
    (hnodup : (As.map RegionAbs.absId).Nodup)
    (hfresh : ∀ B ∈ As, Ω_l.FreshAbsId B.absId)
    (hne : ∀ B ∈ As, B.absId ≠ a)
    (hstep : IsEndAbsWithLoans a ((Ω_l.erase (.unnamed u)).pushAbsList As) Ω'_r) :
    ∃ Ω'_l, AtMostOneEndAbsSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  obtain ⟨A_st, hA_st, hrel_st, huniq_st, hId_st⟩ := hstep.stripAbs_step
  subst hId_st
  rw [State.stripAbs_pushAbsList_ne _ hne, State.stripAbs_erase] at hA_st hrel_st huniq_st
  obtain ⟨Ω'_l, hs_l, hrel'⟩ := endAbstraction_comm_toAbs_not_mem (Ω_l := Ω_l.stripAbs A_st.absId) hlook htoAbs hnodup
    (fun B hB => (State.freshAbsId_stripAbs Ω_l _ B.absId).mpr (hfresh B hB)) hne hA_st hrel_st huniq_st
  have hfind_eq : ((Ω_l.erase (.unnamed u)).pushAbsList As).findAbs? A_st.absId = Ω_l.findAbs? A_st.absId := by
    simp only [State.findAbs?, State.pushAbsList, State.erase_abs, List.find?_append]
    have hnone : As.find? (fun B => B.absId == A_st.absId) = Option.none :=
      List.find?_eq_none.mpr fun B hB hEq => hne B hB (eq_of_beq hEq)
    simp [hnone]
  refine ⟨Ω'_l, .ofEndAbs (lift_isEndAbsWithLoans_unchanged hstep hs_l hfind_eq (fun _ _ ℓ' _ hf => ?_)), hrel'⟩
  rw [State.removeAbs_pushAbsList_of_not_mem _ hne, State.removeAbs_erase] at hf
  have hv_false : v.containsLoan ℓ' = Bool.false :=
    htoAbs.containsLoan_false_of_forall_mem (fun B hB y hy =>
      hf.containsLoan_false_of_mem_abs (List.mem_append_right _ hB) hy)
  rintro (⟨id', z, hget, hc⟩ | ⟨B, hB, hc⟩)
  · by_cases hid : id' = .unnamed u
    · subst hid; change Ω_l (.unnamed u) = some z at hget
      rw [hlook] at hget; injection hget with hz; subst hz; rw [hv_false] at hc; cases hc
    · exact hf (Or.inl ⟨id', z, by simp [State.erase_ne _ hid, hget], hc⟩)
  · exact hf (Or.inr ⟨B, List.mem_append_left As hB, hc⟩)

theorem endAbsWithLoans_comm_clearAbs {Ω_l Ω'_r : State} {A_clear : RegionAbs} {a : AbsId}
    (hA_clear : Ω_l.findAbs? A_clear.absId = some A_clear)
    (hempty : A_clear.vals = [])
    (huniq_clear : Ω_l.UniqueAbsAt A_clear.absId)
    (hstep : IsEndAbsWithLoans a (Ω_l.removeAbs A_clear.absId) Ω'_r) :
    ∃ Ω'_l, AtMostOneEndAbsSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  have hne_cl : a ≠ A_clear.absId := by
    intro hEq; cases hstep.to_canEndAbsWithLoans with
    | @mk _ hA _ _ _ _ => rw [hEq, State.findAbs?_removeAbs_self] at hA; cases hA
  obtain ⟨A_st, hA_st, hrel_st, huniq_st, hId_st⟩ := hstep.stripAbs_step
  subst hId_st
  rw [State.stripAbs_removeAbs_comm] at hA_st hrel_st huniq_st
  have hA_cl_st : (Ω_l.stripAbs A_st.absId).findAbs? A_clear.absId = some A_clear := by
    rw [State.findAbs?_stripAbs_ne Ω_l hne_cl.symm, hA_clear]
  obtain ⟨Ω'_l, hs_l, hrel'⟩ := endAbstraction_comm_clearAbs hA_cl_st hempty
    ((State.uniqueAbsAt_stripAbs Ω_l _ _).mpr huniq_clear) hA_st hrel_st huniq_st
  have hfind_eq := State.findAbs?_removeAbs_ne Ω_l hne_cl
  refine ⟨Ω'_l, .ofEndAbs (lift_isEndAbsWithLoans_unchanged hstep hs_l hfind_eq (fun _ _ ℓ' _ hf => ?_)), hrel'⟩
  rintro (h | ⟨B, hB, hc⟩)
  · exact hf (Or.inl h)
  · obtain ⟨hB_mem, hBa⟩ := List.mem_filter.mp hB
    by_cases hBcl : B.absId = A_clear.absId
    · have hBeq := eq_of_findAbs?_local huniq_clear hA_clear B hB_mem hBcl
      subst hBeq; simp [RegionAbs.containsLoan, hempty] at hc
    · exact hf (Or.inr ⟨B, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hB_mem, bne_iff_ne.mpr hBcl⟩, hBa⟩, hc⟩)

theorem endAbsWithLoans_comm_anonValue {Ω_l Ω'_r : State} {u : Unnamed} {v : Val} {a : AbsId}
    (hfreshAnon : Ω_l (.unnamed u) = Option.none)
    (hclear : v.isAnonClearable = Bool.true)
    (hstep : IsEndAbsWithLoans a (Ω_l.set (.unnamed u) v) Ω'_r) :
    ∃ Ω'_l, AtMostOneEndAbsSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  obtain ⟨A_st, hA_st, hrel_st, huniq_st, hId_st⟩ := hstep.stripAbs_step
  subst hId_st
  rw [State.stripAbs_set] at hA_st hrel_st huniq_st
  obtain ⟨Ω'_l, hs_l, hrel'⟩ := endAbstraction_comm_anonValue (Ω_l := Ω_l.stripAbs A_st.absId) hfreshAnon hclear hA_st hrel_st huniq_st
  refine ⟨Ω'_l, .ofEndAbs (lift_isEndAbsWithLoans_unchanged hstep hs_l rfl (fun _ _ _ _ hf => ?_)), hrel'⟩
  rw [State.removeAbs_set] at hf
  exact (State.FreshLoan.of_set_none_local (Ω := Ω_l.removeAbs _) hfreshAnon hf).1

theorem endAbsWithLoans_comm_absEndSharedLoan_ne {Ω_l Ω_r Ω'_r : State} {h : Hole} {ℓ : Loan} {v : Val}
    {a : AbsId}
    (hinAbs : h.insideAbs = Bool.true)
    (hlook : Ω_l.lookup h = some (.loanShr ℓ v))
    (hnoBor : ¬ Ω_l.containsBorrowShrRes ℓ)
    (hupd : Ω_l.update h v = some Ω_r)
    (hfreshLoan : Ω_r.FreshLoan ℓ)
    (huniq : h.UniqueAbsIn Ω_l)
    (hne : h.root.absId? ≠ some a)
    (hstep : IsEndAbsWithLoans a Ω_r Ω'_r) :
    ∃ Ω'_l, AtMostOneEndAbsSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  have hlook_st : (Ω_l.stripAbs a).lookup h = some (.loanShr ℓ v) := by
    rw [State.lookup_stripAbs_ne Ω_l hne, hlook]
  have hupd_st : (Ω_l.stripAbs a).update h v = some (Ω_r.stripAbs a) :=
    State.update_stripAbs_ne hne hupd
  obtain ⟨A_st, hA_st, hrel_st, huniq_st, hId_st⟩ := hstep.stripAbs_step
  subst hId_st
  obtain ⟨Ω'_l, hs_l, hrel'⟩ := endAbstraction_comm_absEndSharedLoan_ne hinAbs hlook_st
    (mt (State.containsBorrowShrRes_stripAbs Ω_l _ ℓ).mp hnoBor) hupd_st
    (hfreshLoan.stripAbs _) (huniq.stripAbs_ne hne) hne hA_st hrel_st huniq_st
  have hfind_eq := State.findAbs?_of_update_ne_root_absId hne hupd
  refine ⟨Ω'_l, .ofEndAbs (lift_isEndAbsWithLoans_unchanged hstep hs_l hfind_eq (fun A hA_l ℓ' hℓ' hf => ?_)), hrel'⟩
  have hA_r : Ω_r.findAbs? A_st.absId = some A := hfind_eq.trans hA_l
  obtain ⟨w, hw_mem, hw_ls⟩ := List.mem_flatMap.mp hℓ'
  have hne_ℓ : ℓ' ≠ ℓ := fun e => by
    subst e
    have hc := Val.containsLoan_of_containsLoanShr (Val.mem_allLoansShr_iff.mp hw_ls)
    rw [hfreshLoan.containsLoan_false_of_mem_abs (State.mem_abs_of_findAbs? hA_r).1 hw_mem] at hc
    cases hc
  have hlook_rem : (Ω_r.removeAbs A_st.absId).lookup h = some v := by
    rw [State.lookup_removeAbs_ne_root Ω_r hne, State.lookup_of_update hupd]
  have hv_false := hf.containsLoan_false_of_lookup hlook_rem
  exact State.FreshLoan.of_update_removeAbs_ne hlook hupd huniq hne
    (by simp [Val.containsLoan, hne_ℓ, hv_false]) hf

theorem endAbsWithLoans_comm_absEndDupSharedBorrow_ne {Ω_l Ω'_r : State} {A_dup : RegionAbs}
    {ℓ : Loan} {τ₁ τ₂ : Ty} {pre suf : List Val} {a : AbsId}
    (hA_dup : Ω_l.findAbs? A_dup.absId = some A_dup)
    (hvals : A_dup.vals = pre ++ [.borrowShr ℓ τ₁, .borrowShr ℓ τ₂] ++ suf)
    (hloan : ∃ h v, Ω_l.lookup h = some (.loanShr ℓ v))
    (huniq_dup : Ω_l.UniqueAbsAt A_dup.absId)
    (hne : a ≠ A_dup.absId)
    (hstep : IsEndAbsWithLoans a (Ω_l.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)) Ω'_r) :
    ∃ Ω'_l, AtMostOneEndAbsSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  obtain ⟨h_l, v_l, hlook_l⟩ := hloan
  have hne_hl : h_l.root.absId? ≠ some a := by
    intro heq
    cases hstep.to_canEndAbsWithLoans with
    | @mk A hA _ _ _ hfresh =>
      have hA_l : Ω_l.findAbs? a = some A := by
        rwa [State.findAbs?_updateAbsVals_ne Ω_l hne] at hA
      have hf := (hfresh ℓ (mem_flatMap_allLoansShr_of_lookup hA_l heq hlook_l)).1
      have hfind_dup : ((Ω_l.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)).removeAbs a).findAbs?
          A_dup.absId = some { A_dup with vals := pre ++ [.borrowShr ℓ τ₁] ++ suf } := by
        rw [State.findAbs?_removeAbs_ne _ hne.symm, State.findAbs?_updateAbsVals_self hA_dup]
      have hc := hf.containsLoan_false_of_mem_abs (State.mem_abs_of_findAbs? hfind_dup).1 (w := .borrowShr ℓ τ₁) (by simp)
      simp [Val.containsLoan] at hc
  have hloan_st : ∃ h v, (Ω_l.stripAbs a).lookup h = some (.loanShr ℓ v) :=
    ⟨h_l, v_l, by rw [State.lookup_stripAbs_ne Ω_l hne_hl, hlook_l]⟩
  obtain ⟨A_st, hA_st, hrel_st, huniq_st, hId_st⟩ := hstep.stripAbs_step
  subst hId_st
  rw [State.stripAbs_updateAbsVals_ne Ω_l hne.symm] at hA_st hrel_st huniq_st
  have hA_dup_st : (Ω_l.stripAbs A_st.absId).findAbs? A_dup.absId = some A_dup := by
    rw [State.findAbs?_stripAbs_ne Ω_l hne.symm, hA_dup]
  obtain ⟨Ω'_l, hs_l, hrel'⟩ := endAbstraction_comm_absEndDupSharedBorrow_ne
    hA_dup_st hvals hloan_st ((State.uniqueAbsAt_stripAbs Ω_l _ _).mpr huniq_dup)
    hne hA_st hrel_st huniq_st
  have hfind_eq := State.findAbs?_updateAbsVals_ne Ω_l hne (vals' := pre ++ [.borrowShr ℓ τ₁] ++ suf)
  refine ⟨Ω'_l, .ofEndAbs (lift_isEndAbsWithLoans_unchanged hstep hs_l hfind_eq (fun _ _ ℓ' _ hf => ?_)), hrel'⟩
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
          ((Ω_l.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)).removeAbs A_st.absId).abs := by
        refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨A_dup, hB_mem, by simp⟩, hBa⟩
      exact hf (Or.inr ⟨_, hB'_mem, List.any_eq_true.mpr ⟨w', hw', hwc'⟩⟩)
    · have hB'_mem : B ∈
          ((Ω_l.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)).removeAbs A_st.absId).abs := by
        refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨B, hB_mem, by simp [beq_false_of_ne hBdup]⟩, hBa⟩
      exact hf (Or.inr ⟨B, hB'_mem, hc⟩)

theorem endAbsWithLoans_comm_reborrowMutBorrow_ne {Ω_l Ω₁ Ω'_r : State} {h : Hole} {ℓ₀ ℓ₁ : Loan}
    {v : Val} {τ : Ty} {u : Unnamed} {a : AbsId}
    (hlook : Ω_l.lookup h = some (.borrowMut ℓ₀ v))
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hupd : Ω_l.update h (.borrowMut ℓ₁ v) = some Ω₁)
    (hfreshAnon : Ω₁ (.unnamed u) = Option.none)
    (hsize : v.sizeof = τ.sizeof)
    (huniq : h.UniqueAbsIn Ω_l)
    (hty : EqUpToRegions (stateValTy Ω_l v) τ)
    (hne : h.root.absId? ≠ some a)
    (hstep : IsEndAbsWithLoans a (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) Ω'_r) :
    ∃ Ω'_l, AtMostOneEndAbsSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  have hlook_st : (Ω_l.stripAbs a).lookup h = some (.borrowMut ℓ₀ v) := by
    rw [State.lookup_stripAbs_ne Ω_l hne, hlook]
  have hupd_st : (Ω_l.stripAbs a).update h (.borrowMut ℓ₁ v) = some (Ω₁.stripAbs a) :=
    State.update_stripAbs_ne hne hupd
  obtain ⟨A_st, hA_st, hrel_st, huniq_st, hId_st⟩ := hstep.stripAbs_step
  subst hId_st
  rw [State.stripAbs_set] at hA_st hrel_st huniq_st
  obtain ⟨Ω'_l, hs_l, hrel'⟩ := endAbstraction_comm_reborrowMutBorrow_ne hlook_st
    (hfreshLoan.stripAbs _) hupd_st hfreshAnon hsize (huniq.stripAbs_ne hne) hty hne hA_st hrel_st huniq_st
  have hfind_eq : (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).findAbs? _ = Ω_l.findAbs? _ :=
    State.findAbs?_of_update_ne_root_absId (Ω' := Ω₁) hne hupd
  refine ⟨Ω'_l, .ofEndAbs (lift_isEndAbsWithLoans_unchanged hstep hs_l hfind_eq (fun _ _ ℓ' _ hf => ?_)), hrel'⟩
  rw [State.removeAbs_set] at hf
  obtain ⟨hf₁, hbm₀⟩ := State.FreshLoan.of_set_none_local (Ω := Ω₁.removeAbs _) hfreshAnon hf
  simp only [Val.containsLoan, Bool.or_eq_false_iff] at hbm₀
  have hlook_rem : (Ω₁.removeAbs A_st.absId).lookup h = some (.borrowMut ℓ₁ v) := by
    rw [State.lookup_removeAbs_ne_root Ω₁ hne, State.lookup_of_update hupd]
  have hbm₁ := hf₁.containsLoan_false_of_lookup hlook_rem
  simp only [Val.containsLoan, Bool.or_eq_false_iff] at hbm₁
  exact State.FreshLoan.of_update_removeAbs_ne hlook hupd huniq hne
    (by simp [Val.containsLoan, hbm₀.1, hbm₁.2]) hf₁

end LeanDev.LLBCSharp
