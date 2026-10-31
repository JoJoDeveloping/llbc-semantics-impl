import LeanDev.LLBCSharp.ReorgPreservation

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
      rw [Val.containsLoan_false_of_hasNoLoansOrBorrows hp ℓ] at h
      contradiction

theorem ReleaseAbsVals.containsLoanMut_false {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω vs Ω') {w : Val} (hw : w ∈ vs) (ℓ : Loan) :
    w.containsLoanMut ℓ = Bool.false := by
  obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hw
  have hperm : (w :: (pre ++ suf)).Perm (pre ++ w :: suf) := List.perm_middle.symm
  have hrel' := hrel.of_perm hperm
  cases hrel' with
  | plain hp _ =>
    have hcon := Val.containsLoan_of_containsLoanMut (v := w) (ℓ := ℓ)
    cases hc : w.containsLoanMut ℓ with
    | false => rfl
    | true =>
      have h := hcon hc
      rw [Val.containsLoan_false_of_hasNoLoansOrBorrows hp ℓ] at h
      contradiction
  | sharedBorrow _ _ => rfl
  | @mutBorrow _ _ ℓ' v' _ u σ τ _ _ _ _ _ hp =>
    have hcon := Val.containsLoan_of_containsLoanMut (v := v') (ℓ := ℓ)
    cases hc : v'.containsLoanMut ℓ with
    | false => exact hc
    | true =>
      have h := hcon hc
      rw [Val.containsLoan_false_of_hasNoLoansOrBorrows hp ℓ] at h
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

theorem Hole.root_absId?_ne_some_of_lookup_loanShr
    {Ω : State} {A : RegionAbs} {h : Hole} {ℓ : Loan} {v : Val} {Ω' : State}
    (hlook : Ω.lookup h = some (.loanShr ℓ v))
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
      have hcon := Val.containsLoanShr_of_lookup (ℓ := ℓ) hlook (by simp [Val.containsLoanShr])
      have hfalse := hrel.containsLoanShr_false hw_mem ℓ
      rw [hfalse] at hcon
      contradiction

/-- A zero or one `Reorg.endAbstraction` step. -/
inductive IsEndAbstractionSeq : State → State → Prop where
  | refl (Ω : State) : IsEndAbstractionSeq Ω Ω
  | step {Ω Ω' : State} {A : RegionAbs}
      (hA : Ω.findAbs? A.absId = some A)
      (hrel : ReleaseAbsVals (Ω.removeAbs A.absId) A.vals Ω')
      (huniq : Ω.UniqueAbsAt A.absId) :
      IsEndAbstractionSeq Ω Ω'

theorem IsEndAbstractionSeq.toReorg {Ω Ω' : State}
    (h : IsEndAbstractionSeq Ω Ω') : Reorg .llbcPlus Ω Ω' := by
  induction h with
  | refl => exact .none _
  | step hA hrel huniq => exact .endAbstraction (Or.inl rfl) hA hrel huniq

/-- `Reorg.endAbstraction` commutes across `StateRel.freshSharedBorrow`. -/
theorem endAbstraction_comm_freshSharedBorrow {Ω_l Ω'_r : State} {h : Hole} {ℓ : Loan} {v : Val}
    {u : Unnamed} {A : RegionAbs}
    (hlook : Ω_l.lookup h = some (.loanShr ℓ v))
    (hfreshAnon : Ω_l (.unnamed u) = Option.none)
    (hA : (Ω_l.set (.unnamed u) (.borrowShr ℓ)).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals ((Ω_l.set (.unnamed u) (.borrowShr ℓ)).removeAbs A.absId) A.vals Ω'_r)
    (huniqA : (Ω_l.set (.unnamed u) (.borrowShr ℓ)).UniqueAbsAt A.absId) :
    ∃ Ω'_l, IsEndAbstractionSeq Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hA_l : Ω_l.findAbs? A.absId = some A := hA
  have huniqA_l : Ω_l.UniqueAbsAt A.absId := huniqA
  let bound := max u h.root.unnamedId
  obtain ⟨Ω'_min, hmin, hrel_min⟩ :=
    ReleaseAbsVals.exists_min_rel hrel_vals bound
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
  exact StateRel.trans (StateRel.freshSharedBorrow hlook'_l hfresh'_l) hrel_min

theorem State.FreshLoan.containsLoan_false_of_mem_abs {Ω : State} {ℓ : Loan} {A : RegionAbs}
    (hf : Ω.FreshLoan ℓ) (hA : A ∈ Ω.abs) {w : Val} (hw : w ∈ A.vals) :
    w.containsLoan ℓ = Bool.false := by
  cases hc : w.containsLoan ℓ with
  | false => rfl
  | true =>
    exfalso
    apply hf
    exact Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨w, hw, hc⟩⟩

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
    (hA : (Ω₁.set (.unnamed u) (.borrowMut ℓ v)).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals ((Ω₁.set (.unnamed u) (.borrowMut ℓ v)).removeAbs A.absId) A.vals Ω'_r)
    (huniqA : (Ω₁.set (.unnamed u) (.borrowMut ℓ v)).UniqueAbsAt A.absId) :
    ∃ Ω'_l, IsEndAbstractionSeq Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hne : h.root.absId? ≠ some A.absId :=
    Hole.root_absId?_ne_some_of_not_insideAbs hnotInAbs A.absId
  have hA₁ : Ω₁.findAbs? A.absId = some A := hA
  have hA_l : Ω_l.findAbs? A.absId = some A := by
    rwa [State.findAbs?_of_update_ne_root_absId hne hupd] at hA₁
  have huniqA_l : Ω_l.UniqueAbsAt A.absId :=
    State.uniqueAbsAt_of_update_inv hupd huniqA
  let bound := max (Ω_l.removeAbs A.absId).maxSym (max u h.root.unnamedId)
  obtain ⟨Ω'_min, hmin, hrel_min⟩ :=
    ReleaseAbsVals.exists_min_rel hrel_vals bound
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
  exact StateRel.trans
    (StateRel.freshMutLoan hlook_l' hfreshLoan_l' hupd_l' hfresh_l' hsize hnotInShr hnotInAbs)
    hrel_min

/-- `Reorg.endAbstraction` commutes across `StateRel.absDeconstructPair`. -/
theorem endAbstraction_comm_absDeconstructPair {Ω_l Ω'_r : State} {A_dec A : RegionAbs}
    {v₀ v₁ : Val} {pre suf : List Val}
    (hA_dec : Ω_l.findAbs? A_dec.absId = some A_dec)
    (hvals : A_dec.vals = pre ++ [.pair v₀ v₁] ++ suf)
    (hplain₀ : v₀.hasNoLoansOrBorrows = Bool.true)
    (hplain₁ : v₁.hasNoLoansOrBorrows = Bool.true)
    (huniq_dec : Ω_l.UniqueAbsAt A_dec.absId)
    (hA : (Ω_l.updateAbsVals A_dec.absId (pre ++ [v₀, v₁] ++ suf)).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals ((Ω_l.updateAbsVals A_dec.absId (pre ++ [v₀, v₁] ++ suf)).removeAbs A.absId) A.vals Ω'_r)
    (huniqA : (Ω_l.updateAbsVals A_dec.absId (pre ++ [v₀, v₁] ++ suf)).UniqueAbsAt A.absId) :
    ∃ Ω'_l, IsEndAbstractionSeq Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hplain_pair : (Val.pair v₀ v₁).hasNoLoansOrBorrows = Bool.true := by
    simp [Val.hasNoLoansOrBorrows, hplain₀, hplain₁]
  by_cases hEq_id : A.absId = A_dec.absId
  · have hA_eq : A = { A_dec with vals := pre ++ [v₀, v₁] ++ suf } := by
      rw [hEq_id, State.findAbs?_updateAbsVals_self hA_dec] at hA
      exact (Option.some.inj hA).symm
    have hrem_eq : (Ω_l.updateAbsVals A_dec.absId (pre ++ [v₀, v₁] ++ suf)).removeAbs A.absId =
        Ω_l.removeAbs A_dec.absId := by
      rw [hEq_id]
      exact State.removeAbs_updateAbsVals_self Ω_l A_dec.absId (pre ++ [v₀, v₁] ++ suf)
    rw [hrem_eq, hA_eq] at hrel_vals
    have hrel_vals_l : ReleaseAbsVals (Ω_l.removeAbs A_dec.absId) A_dec.vals Ω'_r := by
      rw [hvals]
      have h1 : ReleaseAbsVals (Ω_l.removeAbs A_dec.absId) (pre ++ [v₀, v₁] ++ suf) Ω'_r ↔
                ReleaseAbsVals (Ω_l.removeAbs A_dec.absId) (pre ++ suf) Ω'_r := by
        have h_cons : pre ++ [v₀, v₁] ++ suf = pre ++ [v₀] ++ ([v₁] ++ suf) := by simp
        rw [h_cons, ReleaseAbsVals.insert_plain_iff hplain₀, ← List.append_assoc]
        exact ReleaseAbsVals.insert_plain_iff hplain₁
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
      ReleaseAbsVals.exists_min_rel hrel_vals bound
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
    have hstep := StateRel.absDeconstructPair hA_dec' hvals hplain₀ hplain₁ (huniq_dec.removeAbs A.absId)
    rw [hupd_eq] at hstep
    exact StateRel.trans hstep hrel_min

/-- `Reorg.endAbstraction` commutes across `StateRel.absDeconstructSum`. -/
theorem endAbstraction_comm_absDeconstructSum {Ω_l Ω'_r : State} {A_dec A : RegionAbs}
    {w v : Val} {τ : Ty} {pre suf : List Val}
    (hA_dec : Ω_l.findAbs? A_dec.absId = some A_dec)
    (hw : w = .left v τ ∨ w = .right v τ)
    (hvals : A_dec.vals = pre ++ [w] ++ suf)
    (hplain : v.hasNoLoansOrBorrows = Bool.true)
    (huniq_dec : Ω_l.UniqueAbsAt A_dec.absId)
    (hA : (Ω_l.updateAbsVals A_dec.absId (pre ++ [v] ++ suf)).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals ((Ω_l.updateAbsVals A_dec.absId (pre ++ [v] ++ suf)).removeAbs A.absId) A.vals Ω'_r)
    (huniqA : (Ω_l.updateAbsVals A_dec.absId (pre ++ [v] ++ suf)).UniqueAbsAt A.absId) :
    ∃ Ω'_l, IsEndAbstractionSeq Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hplain_w : w.hasNoLoansOrBorrows = Bool.true := by
    rcases hw with rfl | rfl <;> simp [Val.hasNoLoansOrBorrows, hplain]
  by_cases hEq_id : A.absId = A_dec.absId
  · have hA_eq : A = { A_dec with vals := pre ++ [v] ++ suf } := by
      rw [hEq_id, State.findAbs?_updateAbsVals_self hA_dec] at hA
      exact (Option.some.inj hA).symm
    have hrem_eq : (Ω_l.updateAbsVals A_dec.absId (pre ++ [v] ++ suf)).removeAbs A.absId =
        Ω_l.removeAbs A_dec.absId := by
      rw [hEq_id]
      exact State.removeAbs_updateAbsVals_self Ω_l A_dec.absId (pre ++ [v] ++ suf)
    rw [hrem_eq, hA_eq] at hrel_vals
    have hrel_vals_l : ReleaseAbsVals (Ω_l.removeAbs A_dec.absId) A_dec.vals Ω'_r := by
      rw [hvals]
      have h1 : ReleaseAbsVals (Ω_l.removeAbs A_dec.absId) (pre ++ [v] ++ suf) Ω'_r ↔
                ReleaseAbsVals (Ω_l.removeAbs A_dec.absId) (pre ++ suf) Ω'_r :=
        ReleaseAbsVals.insert_plain_iff hplain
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
      ReleaseAbsVals.exists_min_rel hrel_vals bound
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
    have hstep := StateRel.absDeconstructSum hA_dec' hw hvals hplain (huniq_dec.removeAbs A.absId)
    rw [hupd_eq] at hstep
    exact StateRel.trans hstep hrel_min

/-- `Reorg.endAbstraction` commutes across `StateRel.freshSharedLoan`. -/
theorem endAbstraction_comm_freshSharedLoan {Ω_l Ω_r Ω'_r : State} {h : Hole} {v : Val}
    {ℓ : Loan} {A : RegionAbs}
    (hlook : Ω_l.lookup h = some v)
    (hfreshLoan : Ω_l.FreshLoan ℓ)
    (hupd : Ω_l.update h (.loanShr ℓ v) = some Ω_r)
    (hnotLoanShr : ∀ ℓ₀ w, v ≠ .loanShr ℓ₀ w)
    (huniq : h.UniqueAbsIn Ω_l)
    (hA : Ω_r.findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals (Ω_r.removeAbs A.absId) A.vals Ω'_r)
    (huniqA : Ω_r.UniqueAbsAt A.absId) :
    ∃ Ω'_l, IsEndAbstractionSeq Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hlook_r : Ω_r.lookup h = some (.loanShr ℓ v) := State.lookup_of_update hupd
  have hne : h.root.absId? ≠ some A.absId :=
    Hole.root_absId?_ne_some_of_lookup_loanShr hlook_r hA hrel_vals
  have hA_l : Ω_l.findAbs? A.absId = some A := by
    rwa [State.findAbs?_of_update_ne_root_absId hne hupd] at hA
  have huniqA_l : Ω_l.UniqueAbsAt A.absId :=
    State.uniqueAbsAt_of_update_inv hupd huniqA
  let bound := max (Ω_l.removeAbs A.absId).maxSym h.root.unnamedId
  obtain ⟨Ω'_min, hmin, hrel_min⟩ :=
    ReleaseAbsVals.exists_min_rel hrel_vals bound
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
  exact StateRel.trans
    (StateRel.freshSharedLoan hlook_l' hfreshLoan_l' hupd_l' hnotLoanShr huniq_l')
    hrel_min

theorem ReleaseAbsVals.not_mem_reborrowSharedLoan_abs
    {Ω : State} {absId : AbsId} {regions : List RegionVar} {ℓ₁ ℓ₀ : Loan} {v_keep : Val}
    {A : RegionAbs} {Ω' : State}
    (hA : A = { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] })
    (hrel : ReleaseAbsVals Ω A.vals Ω') : False := by
  have hmem : Val.loanShr ℓ₀ v_keep ∈ A.vals := by rw [hA]; simp
  exact ReleaseAbsVals.not_loanShr_mem hrel hmem

theorem ReleaseAbsVals.not_mem_reborrowSharedBorrow_abs
    {Ω : State} {absId : AbsId} {regions : List RegionVar} {ℓ₀ ℓ₁ : Loan} {v_fresh : Val}
    {A : RegionAbs} {Ω' : State}
    (hA : A = { absId := absId, regions := regions, vals := [.borrowShr ℓ₀, .loanShr ℓ₁ v_fresh] })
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
    ∃ Ω'_l, IsEndAbstractionSeq Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hA_l : Ω_l.findAbs? A.absId = some A := by
    rwa [State.findAbs?_of_update_ne_root_absId hne hupd] at hA
  have huniqA_l : Ω_l.UniqueAbsAt A.absId := State.uniqueAbsAt_of_update_inv hupd huniqA
  let bound := max (Ω_l.removeAbs A.absId).maxSym (max σ h.root.unnamedId)
  obtain ⟨Ω'_min, hmin, hrel_min⟩ :=
    ReleaseAbsVals.exists_min_rel hrel_vals bound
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
  exact StateRel.trans (StateRel.toSymbolic hlook_l' hplain hfresh_l' hupd_l' hsize hty huniq_sym') hrel_min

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
    ∃ Ω'_l, IsEndAbstractionSeq Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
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
    (hA : (Ω₁.set (.unnamed u) v).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals ((Ω₁.set (.unnamed u) v).removeAbs A.absId) A.vals Ω'_r)
    (huniqA : (Ω₁.set (.unnamed u) v).UniqueAbsAt A.absId) :
    ∃ Ω'_l, IsEndAbstractionSeq Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hne : h.root.absId? ≠ some A.absId :=
    Hole.root_absId?_ne_some_of_not_insideAbs hnotInAbs A.absId
  have hA₁ : Ω₁.findAbs? A.absId = some A := hA
  have hA_l : Ω_l.findAbs? A.absId = some A := by
    rwa [State.findAbs?_of_update_ne_root_absId hne hupd] at hA₁
  have huniqA_l : Ω_l.UniqueAbsAt A.absId :=
    State.uniqueAbsAt_of_update_inv hupd huniqA
  let bound := max (Ω_l.removeAbs A.absId).maxSym (max u h.root.unnamedId)
  obtain ⟨Ω'_min, hmin, hrel_min⟩ :=
    ReleaseAbsVals.exists_min_rel hrel_vals bound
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
  exact StateRel.trans
    (StateRel.moveValue hlook_l' hnoOuterLoan hnotInBor hnotInAbs hupd_l' hfresh_l' hsize)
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
    ∃ Ω'_l, IsEndAbstractionSeq Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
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
    ReleaseAbsVals.exists_min_rel hrel_vals bound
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
  have hstep_toAbs := StateRel.toAbs hlook'_l htoAbs hnodup hfresh'_l
  rw [hpush_eq] at hstep_toAbs
  exact StateRel.trans hstep_toAbs hrel_min

theorem endAbstraction_comm_toAbs_mem
    {Ω_l Ω'_r : State} {u : Unnamed} {v : Val} {As : List RegionAbs} {A : RegionAbs}
    (hlook : Ω_l (.unnamed u) = some v)
    (htoAbs : ToAbs v As)
    (_hnodup : (As.map RegionAbs.absId).Nodup)
    (hfresh : ∀ B ∈ As, Ω_l.FreshAbsId B.absId)
    (hnot_ne : ¬ ∀ B ∈ As, B.absId ≠ A.absId)
    (hA : ((Ω_l.erase (.unnamed u)).pushAbsList As).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals (((Ω_l.erase (.unnamed u)).pushAbsList As).removeAbs A.absId) A.vals Ω'_r) :
    ∃ Ω'_l, IsEndAbstractionSeq Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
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
    ⟨vh, ℓ, hvals, hlook_vh, hnoBor_vh, hupd_to⟩ |
    ⟨vh, ℓ, w, τ, vs_rest, hvals, hrest_plain, hlook_vh, hw_plain, hw_size, hw_ty, hnoBor_vh, hupd_to⟩
  · -- Case 1: `A` held only plain values (`ToAbs.plain`).
    have hEq := ReleaseAbsVals.eq_of_all_hasNoLoansOrBorrows hrel_vals hvals
    subst hEq
    exact ⟨Ω_l, .refl Ω_l, StateRel.toAbs hlook hto' hto'.nodup_absId hfresh'⟩
  · -- Case 2: `A` came from `ToAbs.sharedBorrow` (`A.vals = [.borrowShr ℓ]`).
    rw [hvals] at hrel_vals
    cases hrel_vals with
    | plain hp _ => simp [Val.hasNoLoansOrBorrows] at hp
    | @sharedBorrow _ _ _ _ u' hfresh_u' hrest =>
      cases hrest with
      | nil _ =>
        obtain ⟨u_tmp, hgt_tmp, hfresh_tmp_l⟩ := Ω_l.exists_fresh_unnamed_gt (max u u')
        have hne_u_tmp : u ≠ u_tmp := Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hgt_tmp)
        have hne_tmp_u' : u_tmp ≠ u' := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hgt_tmp)
        obtain ⟨v', hv'_upd, _⟩ := Val.update_lookup_self v vh hlook_vh (.bot (.ref 0 .unit))
        have hlook_root : Ω_l.lookup (.id (.unnamed u)) = some v := hlook
        have hlook_h : Ω_l.lookup ((Hole.id (.unnamed u)).append vh) = some (.borrowShr ℓ) := by
          rw [State.lookup_append hlook_root]; exact hlook_vh
        have hupd_h : Ω_l.update ((Hole.id (.unnamed u)).append vh) (.bot (.ref 0 .unit)) =
            some (Ω_l.set (.unnamed u) v') :=
          State.update_append hlook_root vh hv'_upd
        have hnotInBor : ((Hole.id (.unnamed u)).append vh).insideBorrowedValue = Bool.false :=
          hnoBor_vh _ rfl
        have hnotInAbs : ((Hole.id (.unnamed u)).append vh).insideAbs = Bool.false := by
          rw [Hole.insideAbs_append]; rfl
        have hfresh_tmp₁ : (Ω_l.set (.unnamed u) v') (.unnamed u_tmp) = Option.none := by
          rw [State.set_ne _ _ (fun h => hne_u_tmp (Ident.unnamed.inj h).symm), hfresh_tmp_l]
        have hstep₁ : StateRel Ω_l ((Ω_l.set (.unnamed u) v').set (.unnamed u_tmp) (.borrowShr ℓ)) :=
          StateRel.moveValue hlook_h rfl hnotInBor hnotInAbs hupd_h hfresh_tmp₁ rfl
        let Ω_mid := (Ω_l.set (.unnamed u) v').set (.unnamed u_tmp) (.borrowShr ℓ)
        have hlook_mid_u : Ω_mid (.unnamed u) = some v' := by
          simp only [Ω_mid]
          rw [State.set_ne _ _ (fun h => hne_u_tmp (Ident.unnamed.inj h)), State.set_self]
        have hto'_v' : ToAbs v' As' := hupd_to v' hv'_upd
        have hstep₂ : StateRel Ω_mid ((Ω_mid.erase (.unnamed u)).pushAbsList As') :=
          StateRel.toAbs hlook_mid_u hto'_v' hto'_v'.nodup_absId (fun B hB => hfresh' B hB)
        have herase_mid : (Ω_mid.erase (.unnamed u)).pushAbsList As' =
            Ω_base.set (.unnamed u_tmp) (.borrowShr ℓ) := by
          simp only [Ω_mid, Ω_base]
          rw [State.erase_set_ne _ _ (fun h => hne_u_tmp (Ident.unnamed.inj h).symm),
              State.erase_set_self]
          apply State.ext
          · intro _; rfl
          · simp [State.pushAbsList]
        rw [herase_mid] at hstep₂
        have hlook_base_tmp : (Ω_base.set (.unnamed u_tmp) (.borrowShr ℓ)) (.unnamed u_tmp) =
            some (.borrowShr ℓ) := State.set_self _ _ _
        have hfresh_base_u' : (Ω_base.set (.unnamed u_tmp) (.borrowShr ℓ)) (.unnamed u') = Option.none := by
          rw [State.set_ne _ _ (fun h => hne_tmp_u' (Ident.unnamed.inj h).symm), hfresh_u']
        have hstep₃ := StateRel.move_unnamed_to_unnamed hlook_base_tmp rfl hne_tmp_u' hfresh_base_u'
        have hfresh_base_tmp : Ω_base (.unnamed u_tmp) = Option.none := by
          simp only [Ω_base, State.pushAbsList_apply]
          rw [State.erase_ne _ (fun h => hne_u_tmp (Ident.unnamed.inj h).symm), hfresh_tmp_l]
        rw [State.erase_set_of_none hfresh_base_tmp] at hstep₃
        exact ⟨Ω_l, .refl Ω_l, StateRel.trans hstep₁ (StateRel.trans hstep₂ hstep₃)⟩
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
      have hstep₁ : StateRel Ω_l ((Ω_l.set (.unnamed u) v').set (.unnamed u_tmp) (.borrowMut ℓ w)) :=
        StateRel.moveValue hlook_h rfl hnotInBor hnotInAbs hupd_h hfresh_tmp₁ rfl
      let Ω_mid := (Ω_l.set (.unnamed u) v').set (.unnamed u_tmp) (.borrowMut ℓ w)
      have hlook_mid_u : Ω_mid (.unnamed u) = some v' := by
        simp only [Ω_mid]
        rw [State.set_ne _ _ (fun h => hne_u_tmp (Ident.unnamed.inj h)), State.set_self]
      have hto'_v' : ToAbs v' As' := hupd_to v' hv'_upd
      have hstep₂ : StateRel Ω_mid ((Ω_mid.erase (.unnamed u)).pushAbsList As') :=
        StateRel.toAbs hlook_mid_u hto'_v' hto'_v'.nodup_absId (fun B hB => hfresh' B hB)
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
      have hstep_sym : StateRel (Ω_base.set (.unnamed u_tmp) (.borrowMut ℓ w))
          (Ω_base.set (.unnamed u_tmp) (.borrowMut ℓ (.sym σ τ))) := by
        refine StateRel.toSymbolic_of_freshOutsideHole hlook_sym hw_plain hupd_sym hw_size hw_ty trivial ?_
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
      have hstep₃ := StateRel.move_unnamed_to_unnamed hlook_base_tmp rfl hne_tmp_u' hfresh_base_u'
      have hfresh_base_tmp : Ω_base (.unnamed u_tmp) = Option.none := by
        simp only [Ω_base, State.pushAbsList_apply]
        rw [State.erase_ne _ (fun h => hne_u_tmp (Ident.unnamed.inj h).symm), hfresh_tmp_l]
      rw [State.erase_set_of_none hfresh_base_tmp] at hstep₃
      exact ⟨Ω_l, .refl Ω_l,
        StateRel.trans hstep₁ (StateRel.trans hstep₂ (StateRel.trans hstep_sym hstep₃))⟩

theorem endAbstraction_comm_clearAbs {Ω_l Ω'_r : State} {A_clear A : RegionAbs}
    (hA_clear : Ω_l.findAbs? A_clear.absId = some A_clear)
    (hempty : A_clear.vals = [])
    (huniq_clear : Ω_l.UniqueAbsAt A_clear.absId)
    (hA : (Ω_l.removeAbs A_clear.absId).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals ((Ω_l.removeAbs A_clear.absId).removeAbs A.absId) A.vals Ω'_r)
    (huniqA : (Ω_l.removeAbs A_clear.absId).UniqueAbsAt A.absId) :
    ∃ Ω'_l, IsEndAbstractionSeq Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hne : A.absId ≠ A_clear.absId := by
    intro hEq
    rw [hEq, State.findAbs?_removeAbs_self] at hA
    contradiction
  have hA_l : Ω_l.findAbs? A.absId = some A := by
    rwa [State.findAbs?_removeAbs_ne Ω_l hne] at hA
  have huniqA_l : Ω_l.UniqueAbsAt A.absId := State.uniqueAbsAt_of_removeAbs_ne hne huniqA
  let bound := (Ω_l.removeAbs A.absId).maxSym
  obtain ⟨Ω'_min, hmin, hrel_min⟩ :=
    ReleaseAbsVals.exists_min_rel hrel_vals bound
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
  have hstep := StateRel.clearAbs hA_clear' hempty (huniq_clear.removeAbs A.absId)
  rw [hrem_eq] at hstep
  exact StateRel.trans hstep hrel_min

theorem endAbstraction_comm_anonValue {Ω_l Ω'_r : State} {u : Unnamed} {v : Val}
    {A : RegionAbs}
    (hfreshAnon : Ω_l (.unnamed u) = Option.none)
    (hclear : v.isAnonClearable = Bool.true)
    (hA : (Ω_l.set (.unnamed u) v).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals ((Ω_l.set (.unnamed u) v).removeAbs A.absId) A.vals Ω'_r)
    (huniqA : (Ω_l.set (.unnamed u) v).UniqueAbsAt A.absId) :
    ∃ Ω'_l, IsEndAbstractionSeq Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hA_l : Ω_l.findAbs? A.absId = some A := hA
  have huniqA_l : Ω_l.UniqueAbsAt A.absId := huniqA
  obtain ⟨Ω'_min, hmin, hrel_min⟩ :=
    ReleaseAbsVals.exists_min_rel hrel_vals u
  rw [State.removeAbs_set] at hmin
  obtain ⟨Ω'_l, hmin_l, rfl⟩ :=
    hmin.pullback_set hfreshAnon (Nat.le_refl u)
  have hfresh'_l : Ω'_l (.unnamed u) = Option.none := by
    rw [hmin_l.apply_le_bound (id := .unnamed u) (Nat.le_refl u)]
    exact hfreshAnon
  refine ⟨Ω'_l, .step hA_l hmin_l.to_releaseAbsVals huniqA_l, ?_⟩
  exact StateRel.trans (StateRel.anonValue hfresh'_l hclear) hrel_min

theorem endAbstraction_comm_absClearValue {Ω_l Ω'_r : State} {A_clear A : RegionAbs}
    {v : Val} {pre suf : List Val}
    (hA_clear : Ω_l.findAbs? A_clear.absId = some A_clear)
    (hplain : v.hasNoLoansOrBorrows = Bool.true)
    (hvals : A_clear.vals = pre ++ [v] ++ suf)
    (huniq_clear : Ω_l.UniqueAbsAt A_clear.absId)
    (hA : (Ω_l.updateAbsVals A_clear.absId (pre ++ suf)).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals ((Ω_l.updateAbsVals A_clear.absId (pre ++ suf)).removeAbs A.absId) A.vals Ω'_r)
    (huniqA : (Ω_l.updateAbsVals A_clear.absId (pre ++ suf)).UniqueAbsAt A.absId) :
    ∃ Ω'_l, IsEndAbstractionSeq Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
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
      ReleaseAbsVals.exists_min_rel hrel_vals bound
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
    have hstep := StateRel.absClearValue hA_clear' hplain hvals (huniq_clear.removeAbs A.absId)
    rw [hupd_eq] at hstep
    exact StateRel.trans hstep hrel_min

theorem endAbstraction_comm_absPerm {Ω_l Ω'_r : State} {A_perm A : RegionAbs}
    {vals' : List Val}
    (hA_perm : Ω_l.findAbs? A_perm.absId = some A_perm)
    (hperm : A_perm.vals.Perm vals')
    (huniq_perm : Ω_l.UniqueAbsAt A_perm.absId)
    (hA : (Ω_l.updateAbsVals A_perm.absId vals').findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals ((Ω_l.updateAbsVals A_perm.absId vals').removeAbs A.absId) A.vals Ω'_r)
    (huniqA : (Ω_l.updateAbsVals A_perm.absId vals').UniqueAbsAt A.absId) :
    ∃ Ω'_l, IsEndAbstractionSeq Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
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
      ReleaseAbsVals.exists_min_rel hrel_vals bound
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
    have hstep := StateRel.absPerm hA_perm' hperm (huniq_perm.removeAbs A.absId)
    rw [hupd_eq] at hstep
    exact StateRel.trans hstep hrel_min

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
  | @sharedBorrow _ _ ℓ₀ _ u _ hnone _ ih =>
    apply ih (fun w hw => hno_lm w (.tail _ hw))
      (fun w hw => hno_bm w (.tail _ hw))
      (fun w hw => hno_ls w (.tail _ hw))
      (fun w hw => hno_bs w (.tail _ hw))
    have hbs₀ : (Val.borrowShr ℓ₀).containsBorrowShrRes ℓ = Bool.false :=
      hno_bs (.borrowShr ℓ₀) (.head _)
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
    ∃ Ω'_l, IsEndAbstractionSeq Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hA_l : Ω_l.findAbs? A.absId = some A := by
    rwa [State.findAbs?_of_update_ne_root_absId hne hupd] at hA
  have huniqA_l : Ω_l.UniqueAbsAt A.absId :=
    State.uniqueAbsAt_of_update_inv hupd huniqA
  let bound := max (Ω_l.removeAbs A.absId).maxSym h.root.unnamedId
  obtain ⟨Ω'_min, hmin, hrel_min⟩ :=
    ReleaseAbsVals.exists_min_rel hrel_vals bound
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
  exact StateRel.trans
    (StateRel.absEndSharedLoan hinAbs hlook_l' hnoBor_l' hupd_l' hfreshLoan_min huniq_l')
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

private theorem State.containsLoanShr_set {Ω : State} {id : Ident} {v : Val} {ℓ : Loan}
    (hls : Ω.containsLoanShr ℓ) (hnone : Ω id = none) :
    (Ω.set id v).containsLoanShr ℓ := by
  rcases hls with ⟨id', w, hlook, hc⟩ | ⟨A, hA, hc⟩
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
  | @sharedBorrow _ _ ℓ₀ _ u _ _ _ ih =>
    have hbs₀ : (Val.borrowShr ℓ₀).containsBorrowShrRes ℓ = Bool.false :=
      hno_bs (.borrowShr ℓ₀) (.head _)
    have hnbr' : ¬ (Ω.set (.unnamed u) (.borrowShr ℓ₀)).containsBorrowShrRes ℓ :=
      State.not_containsBorrowShrRes_set_of_false hnbr (.unnamed u) hbs₀
    exact ih (fun w hw => hno_bs w (.tail _ hw)) hnbr'
  | @mutBorrow _ _ ℓ₀ v' _ u σ τ _ _ _ _ _ _ _ _ ih =>
    have hnbr' : ¬ (Ω.set (.unnamed u) (.borrowMut ℓ₀ (.sym σ τ))).containsBorrowShrRes ℓ :=
      State.not_containsBorrowShrRes_set_of_false hnbr (.unnamed u) rfl
    exact ih (fun w hw => hno_bs w (.tail _ hw)) hnbr'

private theorem ReleaseAbsValsMin.preserves_not_containsBorrowMut {bound : Nat} {Ω Ω' : State} {vs : List Val} {ℓ : Loan}
    (hmin : ReleaseAbsValsMin bound Ω vs Ω')
    (hno_bm : ∀ w ∈ vs, w.containsBorrowMut ℓ = Bool.false)
    (hnbm : ¬ Ω.containsBorrowMut ℓ) :
    ¬ Ω'.containsBorrowMut ℓ := by
  induction hmin with
  | nil _ => exact hnbm
  | plain _ _ ih =>
    exact ih (fun w hw => hno_bm w (.tail _ hw)) hnbm
  | @sharedBorrow _ _ ℓ₀ _ u _ _ _ ih =>
    have hnbm' : ¬ (Ω.set (.unnamed u) (.borrowShr ℓ₀)).containsBorrowMut ℓ :=
      State.not_containsBorrowMut_set_of_false hnbm (.unnamed u) rfl
    exact ih (fun w hw => hno_bm w (.tail _ hw)) hnbm'
  | @mutBorrow _ _ ℓ₀ v' _ u σ τ _ _ _ _ _ _ _ _ ih =>
    have hbm₀ : (Val.borrowMut ℓ₀ v').containsBorrowMut ℓ = Bool.false :=
      hno_bm (.borrowMut ℓ₀ v') (.head _)
    simp only [Val.containsBorrowMut, Bool.or_eq_false_iff] at hbm₀
    have hbm_new : (Val.borrowMut ℓ₀ (.sym σ τ)).containsBorrowMut ℓ = Bool.false := by
      simp [Val.containsBorrowMut, hbm₀.1]
    have hnbm' : ¬ (Ω.set (.unnamed u) (.borrowMut ℓ₀ (.sym σ τ))).containsBorrowMut ℓ :=
      State.not_containsBorrowMut_set_of_false hnbm (.unnamed u) hbm_new
    exact ih (fun w hw => hno_bm w (.tail _ hw)) hnbm'

/-- `Reorg.endAbstraction` commutes across `StateRel.substLoan`. -/
theorem endAbstraction_comm_substLoan {Ω_l Ω'_r : State} {ℓ_new ℓ_old : Loan} {A : RegionAbs}
    (hfresh : Ω_l.FreshLoan ℓ_new)
    (hvalid : Ω_l.ValidSubstLoan ℓ_old)
    (hA : (Ω_l.substLoan ℓ_new ℓ_old).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals ((Ω_l.substLoan ℓ_new ℓ_old).removeAbs A.absId) A.vals Ω'_r)
    (huniqA : (Ω_l.substLoan ℓ_new ℓ_old).UniqueAbsAt A.absId) :
    ∃ Ω'_l, IsEndAbstractionSeq Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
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
    obtain ⟨Ω'_min, hmin, hrel_min⟩ := ReleaseAbsVals.exists_min_rel hrel_vals bound
    obtain ⟨Ω₁'_l, hmin_l, rfl⟩ := ReleaseAbsValsMin.of_substLoan hmin
    refine ⟨Ω₁'_l, .step hA_l hmin_l.to_releaseAbsVals huniqA_l, ?_⟩
    have hfresh_rem : (Ω_l.removeAbs A_l.absId).FreshLoan ℓ_new := hfresh.of_removeAbs A_l.absId
    have ⟨hA_mem, _⟩ := State.mem_abs_of_findAbs? hA_l
    have hvs : ∀ w ∈ A_l.vals, w.containsLoan ℓ_new = Bool.false :=
      fun w hw => State.FreshLoan.containsLoan_false_of_mem_abs hfresh hA_mem hw
    have hfresh_l' : Ω₁'_l.FreshLoan ℓ_new :=
      ReleaseAbsValsMin.freshLoan hmin_l hvs hfresh_rem
    have hvalid_l' : Ω₁'_l.ValidSubstLoan ℓ_old := sorry
    exact StateRel.trans (StateRel.substLoan hfresh_l' hvalid_l') hrel_min

theorem endAbstraction_edge_step {Ω_l Ω_r Ω'_r : State}
    (hrel : StateRel Ω_l Ω_r)
    (hstep : IsEndAbstractionSeq Ω_r Ω'_r) :
    ∃ Ω'_l, IsEndAbstractionSeq Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  induction hrel generalizing Ω'_r with
  | refl _ =>
    exact ⟨Ω'_r, hstep, .refl Ω'_r⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨Ω'_mid, hs_mid, hr₂⟩ := ih₂ hstep
    obtain ⟨Ω'_l, hs_l, hr₁⟩ := ih₁ hs_mid
    exact ⟨Ω'_l, hs_l, .trans hr₁ hr₂⟩
  | @toSymbolic Ω_l Ω_r h_sym v_sym σ τ_sym hlook hplain hfresh hupd hsize hty huniq =>
    cases hstep with
    | refl => exact ⟨_, .refl _, StateRel.toSymbolic hlook hplain hfresh hupd hsize hty huniq⟩
    | step hA hrel_vals huniqA =>
      rename_i A
      by_cases hne : h_sym.root.absId? = some A.absId
      · exact endAbstraction_comm_toSymbolic_in_abs hlook hplain hfresh hupd hsize hty huniq hne hA hrel_vals huniqA
      · exact endAbstraction_comm_toSymbolic_ne hlook hplain hfresh hupd hsize hty huniq hne hA hrel_vals huniqA
  | moveValue hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfreshAnon hsize =>
    cases hstep with
    | refl => exact ⟨_, .refl _, StateRel.moveValue hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfreshAnon hsize⟩
    | step hA hrel_vals huniqA =>
      exact endAbstraction_comm_moveValue hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfreshAnon hsize hA hrel_vals huniqA
  | @toAbs _ _ _ As hlook htoAbs hnodup hfresh =>
    cases hstep with
    | refl => exact ⟨_, .refl _, StateRel.toAbs hlook htoAbs hnodup hfresh⟩
    | step hA hrel_vals huniqA =>
      rename_i A
      by_cases hne : ∀ B ∈ As, B.absId ≠ A.absId
      · exact endAbstraction_comm_toAbs_not_mem hlook htoAbs hnodup hfresh hne hA hrel_vals huniqA
      · exact endAbstraction_comm_toAbs_mem hlook htoAbs hnodup hfresh hne hA hrel_vals
  | clearAbs hA_clear hempty huniq_clear =>
    cases hstep with
    | refl => exact ⟨_, .refl _, StateRel.clearAbs hA_clear hempty huniq_clear⟩
    | step hA hrel_vals huniqA =>
      exact endAbstraction_comm_clearAbs hA_clear hempty huniq_clear hA hrel_vals huniqA
  | anonValue hfreshAnon hclear =>
    cases hstep with
    | refl => exact ⟨_, .refl _, StateRel.anonValue hfreshAnon hclear⟩
    | step hA hrel_vals huniqA =>
      exact endAbstraction_comm_anonValue hfreshAnon hclear hA hrel_vals huniqA
  | absClearValue hA_clear hplain hvals huniq_clear =>
    cases hstep with
    | refl => exact ⟨_, .refl _, StateRel.absClearValue hA_clear hplain hvals huniq_clear⟩
    | step hA hrel_vals huniqA =>
      exact endAbstraction_comm_absClearValue hA_clear hplain hvals huniq_clear hA hrel_vals huniqA
  | absPerm hA_perm hperm huniq_perm =>
    cases hstep with
    | refl => exact ⟨_, .refl _, StateRel.absPerm hA_perm hperm huniq_perm⟩
    | step hA hrel_vals huniqA =>
      exact endAbstraction_comm_absPerm hA_perm hperm huniq_perm hA hrel_vals huniqA
  | absDeconstructPair hA_dec hvals hplain₀ hplain₁ huniq_dec =>
    cases hstep with
    | refl => exact ⟨_, .refl _, StateRel.absDeconstructPair hA_dec hvals hplain₀ hplain₁ huniq_dec⟩
    | step hA hrel_vals huniqA =>
      exact endAbstraction_comm_absDeconstructPair hA_dec hvals hplain₀ hplain₁ huniq_dec hA hrel_vals huniqA
  | absDeconstructSum hA_dec hw hvals hplain huniq_dec =>
    cases hstep with
    | refl => exact ⟨_, .refl _, StateRel.absDeconstructSum hA_dec hw hvals hplain huniq_dec⟩
    | step hA hrel_vals huniqA =>
      exact endAbstraction_comm_absDeconstructSum hA_dec hw hvals hplain huniq_dec hA hrel_vals huniqA
  | freshSharedBorrow hlook hfreshAnon =>
    cases hstep with
    | refl => exact ⟨_, .refl _, StateRel.freshSharedBorrow hlook hfreshAnon⟩
    | step hA hrel_vals huniqA =>
      exact endAbstraction_comm_freshSharedBorrow hlook hfreshAnon hA hrel_vals huniqA
  | freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs =>
    cases hstep with
    | refl => exact ⟨_, .refl _, StateRel.freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs⟩
    | step hA hrel_vals huniqA =>
      exact endAbstraction_comm_freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs hA hrel_vals huniqA
  | freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq =>
    cases hstep with
    | refl => exact ⟨_, .refl _, StateRel.freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq⟩
    | step hA hrel_vals huniqA =>
      exact endAbstraction_comm_freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hA hrel_vals huniqA
  | @mergeAbs Ω_l A₀ A₁ A_m hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    cases hstep with
    | refl => exact ⟨_, .refl _, StateRel.mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut⟩
    | step hA hrel_vals huniqA =>
      rename_i A_step
      by_cases hne_m : A_step.absId = A_m.absId
      · sorry
      · sorry
  | substLoan hfresh hvalid =>
    cases hstep with
    | refl => exact ⟨_, .refl _, StateRel.substLoan hfresh hvalid⟩
    | step hA hrel_vals huniqA =>
      exact endAbstraction_comm_substLoan hfresh hvalid hA hrel_vals huniqA
  | @absEndSharedLoan Ω_l Ω_r h ℓ v hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    cases hstep with
    | refl => exact ⟨_, .refl _, StateRel.absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq⟩
    | step hA hrel_vals huniqA =>
      rename_i A
      by_cases hne : h.root.absId? = some A.absId
      · sorry
      · exact endAbstraction_comm_absEndSharedLoan_ne hinAbs hlook hnoBor hupd hfreshLoan huniq hne hA hrel_vals huniqA
  | absEndDupSharedBorrow hA_dup hvals hloan huniq_dup =>
    cases hstep with
    | refl => exact ⟨_, .refl _, StateRel.absEndDupSharedBorrow hA_dup hvals hloan huniq_dup⟩
    | step hA hrel_vals huniqA =>
      sorry
  | reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq =>
    cases hstep with
    | refl => exact ⟨_, .refl _, StateRel.reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq⟩
    | step hA hrel_vals huniqA =>
      sorry
  | reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq =>
    cases hstep with
    | refl => exact ⟨_, .refl _, StateRel.reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq⟩
    | step hA hrel_vals huniqA =>
      sorry
  | reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq =>
    cases hstep with
    | refl => exact ⟨_, .refl _, StateRel.reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq⟩
    | step hA hrel_vals huniqA =>
      sorry
  | splitSharedLoan hinShr hlook hfreshLoan hupd hnoInner hnoOuter hrew huniq =>
    cases hstep with
    | refl => exact ⟨_, .refl _, StateRel.splitSharedLoan hinShr hlook hfreshLoan hupd hnoInner hnoOuter hrew huniq⟩
    | step hA hrel_vals huniqA =>
      sorry

end LeanDev.LLBCSharp
