import LeanDev.LLBCSharp.ReorgPreservation
import LeanDev.LLBCSharp.ReorgEdge_EndAbsHelpers
import LeanDev.LLBCSharp.ReorgEdge_EndSharedLoan
import LeanDev.LLBCSharp.ReorgEdge_EndMutBorrow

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
    {u : Unnamed} {A : RegionAbs}
    (hlook : Ω_l.lookup h = some (.loanShr ℓ v))
    (hfreshAnon : Ω_l (.unnamed u) = Option.none)
    (hA : (Ω_l.set (.unnamed u) (.borrowShr ℓ)).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals ((Ω_l.set (.unnamed u) (.borrowShr ℓ)).removeAbs A.absId) A.vals Ω'_r)
    (huniqA : (Ω_l.set (.unnamed u) (.borrowShr ℓ)).UniqueAbsAt A.absId) :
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
  exact StateRelM.trans₀ (StateRelM.freshSharedBorrow hlook'_l hfresh'_l) hrel_min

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
    (StateRelM.freshMutLoan hlook_l' hfreshLoan_l' hupd_l' hfresh_l' hsize hnotInShr hnotInAbs)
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
    (StateRelM.freshSharedLoan hlook_l' hfreshLoan_l' hupd_l' hnotLoanShr huniq_l' hnotStepShr)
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
    (StateRelM.moveValue hlook_l' hnoOuterLoan hnotInBor hnotInAbs hupd_l' hfresh_l' hsize)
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
    ⟨vh, ℓ, hvals, hlook_vh, hnoBor_vh, hupd_to⟩ |
    ⟨vh, ℓ, w, τ, vs_rest, hvals, hrest_plain, hlook_vh, hw_plain, hw_size, hw_ty, hnoBor_vh, hupd_to⟩
  · -- Case 1: `A` held only plain values (`ToAbs.plain`).
    have hEq := ReleaseAbsVals.eq_of_all_hasNoLoansOrBorrows hrel_vals hvals
    subst hEq
    exact StateRelM.toAbs hlook hto' hto'.nodup_absId hfresh'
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
        have hstep₁ : StateRelM 0 Ω_l ((Ω_l.set (.unnamed u) v').set (.unnamed u_tmp) (.borrowShr ℓ)) :=
          StateRelM.moveValue hlook_h rfl hnotInBor hnotInAbs hupd_h hfresh_tmp₁ rfl
        let Ω_mid := (Ω_l.set (.unnamed u) v').set (.unnamed u_tmp) (.borrowShr ℓ)
        have hlook_mid_u : Ω_mid (.unnamed u) = some v' := by
          simp only [Ω_mid]
          rw [State.set_ne _ _ (fun h => hne_u_tmp (Ident.unnamed.inj h)), State.set_self]
        have hto'_v' : ToAbs v' As' := hupd_to v' hv'_upd
        have hstep₂ : StateRelM 0 Ω_mid ((Ω_mid.erase (.unnamed u)).pushAbsList As') :=
          StateRelM.toAbs hlook_mid_u hto'_v' hto'_v'.nodup_absId (fun B hB => hfresh' B hB)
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
        StateRelM.moveValue hlook_h rfl hnotInBor hnotInAbs hupd_h hfresh_tmp₁ rfl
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
  | @sharedBorrow _ _ ℓ₀ _ u _ _ _ ih =>
    apply ih (fun w hw => hno_bs w (.tail _ hw))
    have hbs₀ : (Val.borrowShr ℓ₀).containsBorrowShrRes ℓ = Bool.false :=
      hno_bs (.borrowShr ℓ₀) (.head _)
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
  | @sharedBorrow _ _ ℓ₀ _ u _ _ _ ih =>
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
        obtain ⟨Ω'_l, u', σ', τ', hmin_l, hlook_u', hupd_u', hsize_τ'⟩ :=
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
        refine ⟨Ω'_l, .step (hId_l ▸ hA_l) (hId_l ▸ hmin_l.to_releaseAbsVals) (hId_l ▸ huniqA_l), ?_⟩
        exact StateRelM.trans₀
          (StateRelM.reborrowMutBorrow hlook_u' hfreshLoan_l' hupd_u' hfresh_u hsize_sym trivial)
          hrel_min

theorem endAbstraction_comm_reborrowMutBorrow_ne {Ω_l Ω₁ Ω'_r : State} {h : Hole} {ℓ₀ ℓ₁ : Loan}
    {v : Val} {τ : Ty} {u : Unnamed} {A : RegionAbs}
    (hlook : Ω_l.lookup h = some (.borrowMut ℓ₀ v))
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hupd : Ω_l.update h (.borrowMut ℓ₁ v) = some Ω₁)
    (hfreshAnon : Ω₁ (.unnamed u) = Option.none)
    (hsize : v.sizeof = τ.sizeof)
    (huniq : h.UniqueAbsIn Ω_l)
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
    (StateRelM.reborrowMutBorrow hlook_l' hfreshLoan_l' hupd_l' hfresh_l' hsize huniq_l')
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
    obtain ⟨Ω'_l, hs', hrel'⟩ := endSharedReservedBorrow_edge_step_m_eq hrel hΩ_l.noMixedLoans hs
    exact ⟨Ω'_l, .shrResBor hs', hrel'⟩
  | mutBor hs =>
    obtain ⟨Ω'_l, hs', hrel'⟩ := endMutBorrow_edge_step_m_eq hΩ_l hrel hs
    exact ⟨Ω'_l, .mutBor hs', hrel'⟩
  | shrLoanNotAbs hs =>
    obtain ⟨Ω'_l, hs', hrel'⟩ := endSharedLoan_not_insideAbs_edge_step_m_eq hrel hs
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
    {A_dup : RegionAbs} {ℓ : Loan} {pre suf : List Val} {a : AbsId}
    (hA_dup : Ω_l.findAbs? A_dup.absId = some A_dup)
    (hvals : A_dup.vals = pre ++ [.borrowShr ℓ, .borrowShr ℓ] ++ suf)
    (hloan : ∃ h v, Ω_l.lookup h = some (.loanShr ℓ v))
    (huniq_dup : Ω_l.UniqueAbsAt A_dup.absId)
    (hEq_id : a = A_dup.absId)
    (hstep : IsEndAbsWithLoans a (Ω_l.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ] ++ suf)) Ω'_r) :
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
  have hperm_strip : (((pre ++ [Val.borrowShr ℓ] ++ suf).map Val.stripLoansShr) ++ [Val.borrowShr ℓ]).Perm
      (A_dup.vals.map Val.stripLoansShr) := by
    have hperm_raw : ((pre ++ [Val.borrowShr ℓ] ++ suf) ++ [Val.borrowShr ℓ]).Perm A_dup.vals := by
      rw [hvals]
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        List.Perm.append_left pre
          (List.Perm.cons (Val.borrowShr ℓ) (List.perm_append_singleton (Val.borrowShr ℓ) suf))
    simpa [Val.stripLoansShr] using hperm_raw.map Val.stripLoansShr
  have hrel_dup : ReleaseAbsVals (Ω_l.removeAbs A_dup.absId) (A_dup.vals.map Val.stripLoansShr)
      (Ω'_min.set (.unnamed u_dup) (.borrowShr ℓ)) :=
    (hmin.to_releaseAbsVals.snoc_sharedBorrow_local hfresh_dup).of_perm hperm_strip.symm
  have hall_eq : A_dup.vals.flatMap Val.allLoansShr =
      (pre ++ [Val.borrowShr ℓ] ++ suf).flatMap Val.allLoansShr := by
    simp [hvals, Val.allLoansShr]
  have hcan_dup : CanEndAbsWithLoans A_dup.absId Ω_l (Ω'_min.set (.unnamed u_dup) (.borrowShr ℓ)) := by
    refine ⟨hA_dup, huniq_dup, hrel_dup, hall_eq ▸ hnodup, ?_⟩
    intro ℓ' hℓ'
    obtain ⟨hf_rem, hf_strip⟩ := hfresh ℓ' (hall_eq ▸ hℓ')
    refine ⟨hf_rem, fun w hw => hf_strip w ?_⟩
    rw [hvals] at hw
    simp [Val.stripLoansShr] at hw ⊢
    rcases hw with hw | rfl | hw
    · exact Or.inl hw
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr hw)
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
        have hℓ_mem : ℓ ∈ (pre ++ [Val.borrowShr ℓ] ++ suf).flatMap Val.allLoansShr := by
          rw [← hall_eq]
          exact List.mem_flatMap.mpr ⟨w, hw_mem, Val.mem_allLoansShr_iff.mpr hcon⟩
        have hfalse := (hfresh ℓ hℓ_mem).2 (.borrowShr ℓ) (by simp [Val.stripLoansShr])
        simp [Val.containsLoan] at hfalse
  have hlook_min : Ω'_min.lookup h_l = some (.loanShr ℓ v_l) := by
    rw [hmin.lookup_eq (Nat.le_refl bound), State.lookup_removeAbs_ne_root Ω_l hne_loan, hlook_l]
  have hne_root_dup : h_l.root ≠ .id (.unnamed u_dup) := fun hEq => by
    have : h_l.root.unnamedId = u_dup := by rw [hEq]; rfl
    omega
  let Ω₁_l := Ω'_min.set (.unnamed u_dup) (.borrowShr ℓ)
  have hlook₁_loan : Ω₁_l.lookup h_l = some (.loanShr ℓ v_l) := by
    rw [State.lookup_set_ne_root Ω'_min _ hne_root_dup, hlook_min]
  have hlook₁_bor : Ω₁_l.lookup (.id (.unnamed u_dup)) = some (.borrowShr ℓ) :=
    State.set_self Ω'_min (.unnamed u_dup) (.borrowShr ℓ)
  have hupd₁_bot : Ω₁_l.update (.id (.unnamed u_dup)) .bot =
      some (Ω'_min.set (.unnamed u_dup) .bot) := by
    simp [Ω₁_l, State.update, State.set_set_self]
  have hstep_shr : IsZeroOrOneEndSharedReservedBorrow Ω₁_l (Ω'_min.set (.unnamed u_dup) .bot) :=
    Or.inr ⟨.id (.unnamed u_dup), h_l, ℓ, .borrowShr ℓ, v_l,
      hlook₁_bor, Or.inl rfl, rfl, rfl, hlook₁_loan, hupd₁_bot⟩
  exact ⟨Ω'_min.set (.unnamed u_dup) .bot,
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
  | sharedBorrow _ _ _ | mutLoan _ _ _ _ => simp [Val.allLoansShr]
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
  | sharedBorrow absId regions ℓ_b =>
    exact ⟨_, .head [], .borrowShr ℓ_b, .head [], hc⟩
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
  | sharedBorrow _ _ _ => simp [Val.containsLoanMut] at hc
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
  | bot _ | borrowMut _ _ | borrowShr _ | borrowRes _ | ignored _ =>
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
  | sharedBorrow _ _ _ | mutBorrow _ _ _ _ _ _ _ _ =>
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
  · simp only [h, if_true, hId]; exact ⟨A, hm, rfl⟩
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
  | sharedBorrow absId regions ℓ =>
    rcases List.mem_singleton.mp hmemA with rfl
    refine ⟨.here, .borrowShr ℓ, rfl, rfl, fun v₁ hv₁ => ?_⟩
    simp only [Val.update, Val.stripLoansShr, Option.some.injEq] at hv₁; subst hv₁
    exact Or.inr ⟨_, rfl, hrel, by simpa using ToAbs.sharedBorrow absId regions ℓ⟩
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
    | @sharedBorrow _ _ ℓ_b _ u' hf hrest =>
      cases hrest
      let A₁ : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ_b] }
      exact Or.inr ⟨A₁, rfl, .sharedBorrow hf (.nil _),
        by simpa using ToAbs.sharedBorrow absId regions ℓ_b⟩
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
    · simp [h, ih, hId₁]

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
        · simp [h, hId₁, eq_of_beq h]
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

private theorem IsEndAbsWithLoans.stripAbs_step {a : AbsId} {Ω Ω' : State}
    (h : IsEndAbsWithLoans a Ω Ω') :
    ∃ A : RegionAbs, (Ω.stripAbs a).findAbs? A.absId = some A ∧
      ReleaseAbsVals ((Ω.stripAbs a).removeAbs A.absId) A.vals Ω' ∧
      (Ω.stripAbs a).UniqueAbsAt A.absId ∧ A.absId = a := by
  cases h.to_canEndAbsWithLoans.to_isEndAbstractionAt_stripAbs with
  | @step A hA hrel huniq hId => exact ⟨A, hA, hrel, huniq, hId⟩

private theorem lift_isEndAbsWithLoans_unchanged {a : AbsId} {Ω_l Ω_r Ω'_l Ω'_r : State}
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

private theorem State.FreshLoan.of_set_none_local {Ω : State} {id : Ident} {w : Val} {ℓ : Loan}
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

private theorem State.FreshLoan.of_update_removeAbs_ne {Ω_l Ω₁ : State} {a : AbsId}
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

private theorem Hole.UniqueAbsIn.stripAbs_ne {Ω : State} {a : AbsId} {h : Hole}
    (hne : h.root.absId? ≠ some a) (huniq : h.UniqueAbsIn Ω) :
    h.UniqueAbsIn (Ω.stripAbs a) :=
  Hole.stripLoansShr_of_ne hne ▸ (Hole.uniqueAbsIn_stripAbs Ω a h).mpr huniq

private theorem mem_flatMap_allLoansShr_of_lookup {Ω : State} {a : AbsId} {A : RegionAbs}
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
    {u : Unnamed} {a : AbsId}
    (hlook : Ω_l.lookup h = some (.loanShr ℓ v))
    (hfreshAnon : Ω_l (.unnamed u) = Option.none)
    (hstep : IsEndAbsWithLoans a (Ω_l.set (.unnamed u) (.borrowShr ℓ)) Ω'_r) :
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
    endAbstraction_comm_freshSharedBorrow hlook_st hfreshAnon hA_st hrel_st huniq_st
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
    hlook_st (hfreshLoan.stripAbs _) hupd_st hfreshAnon hsize hnotInShr hnotInAbs hA_st hrel_st huniq_st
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
    hlook_st (hfreshLoan.stripAbs _) hupd_st hnotLoanShr (huniq.stripAbs_ne hne) hnotStepShr hA_st hrel_st huniq_st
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
    hlook_st hnoOuterLoan hnotInBor hnotInAbs hupd_st hfresh hsize hA_st hrel_st huniq_st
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
  | sharedBorrow _ _ ℓ_b => exact hall _ (.head []) (.borrowShr ℓ_b) (.head [])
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
    (by simp [Val.containsLoan, hne_ℓ, hne_ℓ.symm, hv_false]) hf

theorem endAbsWithLoans_comm_absEndDupSharedBorrow_ne {Ω_l Ω'_r : State} {A_dup : RegionAbs}
    {ℓ : Loan} {pre suf : List Val} {a : AbsId}
    (hA_dup : Ω_l.findAbs? A_dup.absId = some A_dup)
    (hvals : A_dup.vals = pre ++ [.borrowShr ℓ, .borrowShr ℓ] ++ suf)
    (hloan : ∃ h v, Ω_l.lookup h = some (.loanShr ℓ v))
    (huniq_dup : Ω_l.UniqueAbsAt A_dup.absId)
    (hne : a ≠ A_dup.absId)
    (hstep : IsEndAbsWithLoans a (Ω_l.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ] ++ suf)) Ω'_r) :
    ∃ Ω'_l, AtMostOneEndAbsSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  obtain ⟨h_l, v_l, hlook_l⟩ := hloan
  have hne_hl : h_l.root.absId? ≠ some a := by
    intro heq
    cases hstep.to_canEndAbsWithLoans with
    | @mk A hA _ _ _ hfresh =>
      have hA_l : Ω_l.findAbs? a = some A := by
        rwa [State.findAbs?_updateAbsVals_ne Ω_l hne] at hA
      have hf := (hfresh ℓ (mem_flatMap_allLoansShr_of_lookup hA_l heq hlook_l)).1
      have hfind_dup : ((Ω_l.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ] ++ suf)).removeAbs a).findAbs?
          A_dup.absId = some { A_dup with vals := pre ++ [.borrowShr ℓ] ++ suf } := by
        rw [State.findAbs?_removeAbs_ne _ hne.symm, State.findAbs?_updateAbsVals_self hA_dup]
      have hc := hf.containsLoan_false_of_mem_abs (State.mem_abs_of_findAbs? hfind_dup).1 (w := .borrowShr ℓ) (by simp)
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
  have hfind_eq := State.findAbs?_updateAbsVals_ne Ω_l hne (vals' := pre ++ [.borrowShr ℓ] ++ suf)
  refine ⟨Ω'_l, .ofEndAbs (lift_isEndAbsWithLoans_unchanged hstep hs_l hfind_eq (fun _ _ ℓ' _ hf => ?_)), hrel'⟩
  rintro (h | ⟨B, hB, hc⟩)
  · exact hf (Or.inl h)
  · obtain ⟨hB_mem, hBa⟩ := List.mem_filter.mp hB
    by_cases hBdup : B.absId = A_dup.absId
    · have hBeq := eq_of_findAbs?_local huniq_dup hA_dup B hB_mem hBdup
      rw [hBeq] at hc hBa hB_mem
      obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
      have hw' : w ∈ pre ++ [Val.borrowShr ℓ] ++ suf := by
        rw [hvals] at hw; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
        rcases hw with (hw | rfl | rfl) | hw
        · exact Or.inl (Or.inl hw)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr hw
      have hB'_mem : { A_dup with vals := pre ++ [Val.borrowShr ℓ] ++ suf } ∈
          ((Ω_l.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ] ++ suf)).removeAbs A_st.absId).abs := by
        refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨A_dup, hB_mem, by simp⟩, hBa⟩
      exact hf (Or.inr ⟨_, hB'_mem, List.any_eq_true.mpr ⟨w, hw', hwc⟩⟩)
    · have hB'_mem : B ∈
          ((Ω_l.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ] ++ suf)).removeAbs A_st.absId).abs := by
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
    (hfreshLoan.stripAbs _) hupd_st hfreshAnon hsize (huniq.stripAbs_ne hne) hne hA_st hrel_st huniq_st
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

/-! ## Step B: Unifying Helpers for `stripAbs` Freshness -/

theorem State.freshLoan_stripAbs_iff {Ω : State} {a : AbsId} {A : RegionAbs} {ℓ : Loan}
    (huniq : Ω.UniqueAbsAt a) (hA : Ω.findAbs? a = some A) :
    (Ω.stripAbs a).FreshLoan ℓ ↔
      (Ω.removeAbs a).FreshLoan ℓ ∧
      ∀ w ∈ A.vals.map Val.stripLoansShr, w.containsLoan ℓ = Bool.false := by
  have hId : A.absId = a :=
    eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == a) hA)
  constructor
  · intro hf
    refine ⟨?_, ?_⟩
    · rintro (⟨id, v, hget, hc⟩ | ⟨B, hB, hc⟩)
      · exact hf (Or.inl ⟨id, v, hget, hc⟩)
      · obtain ⟨hB_mem, hBa⟩ := List.mem_filter.mp hB
        have hne : (B.absId == a) = Bool.false := by simpa [bne] using hBa
        refine hf (Or.inr ⟨B, List.mem_map.mpr ⟨B, hB_mem, ?_⟩, hc⟩)
        simp [RegionAbs.stripAt, hne]
    · intro w hw
      cases hc : w.containsLoan ℓ with
      | false => rfl
      | true =>
        exfalso
        have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
        refine hf (Or.inr ⟨A.stripAt a, List.mem_map_of_mem hA_mem, ?_⟩)
        simp only [RegionAbs.stripAt, hId, beq_self_eq_true, ↓reduceIte, RegionAbs.containsLoan]
        exact List.any_eq_true.mpr ⟨w, hw, hc⟩
  · rintro ⟨hrem, hvals⟩ (⟨id, v, hget, hc⟩ | ⟨B, hB, hc⟩)
    · exact hrem (Or.inl ⟨id, v, hget, hc⟩)
    · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      by_cases hBa : B₀.absId = a
      · have hEq := eq_of_findAbs?_local huniq hA B₀ hB₀ hBa
        subst hEq
        simp only [RegionAbs.stripAt, hBa, beq_self_eq_true, ↓reduceIte, RegionAbs.containsLoan] at hc
        obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
        rw [hvals w hw] at hwc; cases hwc
      · have hBa' : (B₀.absId == a) = Bool.false := beq_false_of_ne hBa
        simp only [RegionAbs.stripAt, hBa', Bool.false_eq_true, ↓reduceIte] at hc
        exact hrem (Or.inr ⟨B₀, List.mem_filter.mpr ⟨hB₀, by simpa [bne] using hBa'⟩, hc⟩)

/-- Transfer `stripAbs`-freshness backwards across a single hole update. -/
theorem State.FreshLoan.stripAbs_of_update {Ω Ω' : State} {a : AbsId} {h : Hole} {u w : Val}
    {ℓ : Loan}
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω')
    (huniq : h.UniqueAbsIn Ω)
    (hu : h.root.absId? = some a → u.stripLoansShr.containsLoan ℓ = Bool.false)
    (hu' : h.root.absId? ≠ some a → u.containsLoan ℓ = Bool.false)
    (hf : (Ω'.stripAbs a).FreshLoan ℓ) :
    (Ω.stripAbs a).FreshLoan ℓ := by
  by_cases heq : h.root.absId? = some a
  · have hlook_st := State.lookup_stripAbs_eq heq hlook
    have hupd_st := State.update_stripAbs_eq heq hupd
    have huniq_st : (h.stripLoansShr a).UniqueAbsIn (Ω.stripAbs a) :=
      (Hole.uniqueAbsIn_stripAbs Ω a h).mpr huniq
    have hinv : (Ω'.stripAbs a).update (h.stripLoansShr a) u.stripLoansShr = some (Ω.stripAbs a) :=
      (State.update_idem hupd_st _).trans (State.update_self_of_lookup_uniqueAbsIn huniq_st hlook_st)
    exact State.FreshLoan.of_update hf hinv (hu heq)
  · have hlook_st : (Ω.stripAbs a).lookup h = some u := by
      rw [State.lookup_stripAbs_ne Ω heq, hlook]
    have hupd_st := State.update_stripAbs_ne heq hupd
    have hinv : (Ω'.stripAbs a).update h u = some (Ω.stripAbs a) :=
      (State.update_idem hupd_st _).trans
        (State.update_self_of_lookup_uniqueAbsIn (huniq.stripAbs_ne heq) hlook_st)
    exact State.FreshLoan.of_update hf hinv (hu' heq)

/-! ## Step 8b: `updateAbsVals` Steps (`absClearValue`, `absPerm`, `absDeconstruct*`) -/

private theorem freshLoan_removeAbs_of_updateAbsVals {Ω : State} {a b : AbsId} {B : RegionAbs}
    {vals' : List Val} {ℓ : Loan}
    (hB : Ω.findAbs? b = some B) (huniq : Ω.UniqueAbsAt b)
    (hsub : ∀ w ∈ B.vals, w.containsLoan ℓ = Bool.true → ∃ w' ∈ vals', w'.containsLoan ℓ = Bool.true)
    (hf : ((Ω.updateAbsVals b vals').removeAbs a).FreshLoan ℓ) :
    (Ω.removeAbs a).FreshLoan ℓ := by
  have hBid : B.absId = b :=
    eq_of_beq (List.find?_some (p := fun (C : RegionAbs) => C.absId == b) hB)
  rintro (h | ⟨C, hC, hc⟩)
  · exact hf (Or.inl h)
  · obtain ⟨hC_mem, hCa⟩ := List.mem_filter.mp hC
    by_cases hCb : C.absId = b
    · have hCeq := eq_of_findAbs?_local huniq hB C hC_mem hCb
      rw [hCeq] at hc hCa hC_mem
      obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
      obtain ⟨w', hw', hw'c⟩ := hsub w hw hwc
      have hmem : { B with vals := vals' } ∈ ((Ω.updateAbsVals b vals').removeAbs a).abs := by
        refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨B, hC_mem, by simp [hBid]⟩, by simpa using hCa⟩
      exact hf (Or.inr ⟨_, hmem, List.any_eq_true.mpr ⟨w', hw', hw'c⟩⟩)
    · have hmem : C ∈ ((Ω.updateAbsVals b vals').removeAbs a).abs :=
        List.mem_filter.mpr ⟨List.mem_map.mpr ⟨C, hC_mem, by simp [beq_false_of_ne hCb]⟩, hCa⟩
      exact hf (Or.inr ⟨C, hmem, hc⟩)

private theorem lift_isEndAbsWithLoans_updateAbsVals_self {a : AbsId} {Ω_l Ω'_l Ω'_r : State}
    {B : RegionAbs} {vals' : List Val}
    (hB : Ω_l.findAbs? a = some B)
    (hstep : IsEndAbsWithLoans a (Ω_l.updateAbsVals a vals') Ω'_r)
    (hs_l : IsEndAbstractionAt a (Ω_l.stripAbs a) Ω'_l)
    (hperm : (B.vals.flatMap Val.allLoansShr).Perm (vals'.flatMap Val.allLoansShr))
    (hsub : ∀ ℓ, ∀ w ∈ B.vals, w.stripLoansShr.containsLoan ℓ = Bool.true →
      ∃ w' ∈ vals', w'.stripLoansShr.containsLoan ℓ = Bool.true) :
    IsEndAbsWithLoans a Ω_l Ω'_l := by
  refine isEndAbsWithLoans_of_stripAbs hs_l (fun A hA => ?_)
  rw [hB] at hA; injection hA with hEq; subst hEq
  cases hstep.to_canEndAbsWithLoans with
  | @mk A_r hA_r _ _ hnodup hfresh =>
    rw [State.findAbs?_updateAbsVals_self hB] at hA_r
    injection hA_r with hEq; subst hEq
    refine ⟨hperm.nodup_iff.mpr hnodup, fun ℓ hℓ => ?_⟩
    obtain ⟨hf, hstr⟩ := hfresh ℓ (hperm.mem_iff.mp hℓ)
    rw [State.removeAbs_updateAbsVals_self] at hf
    refine ⟨hf, fun w hw => ?_⟩
    obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
    cases hc : w₀.stripLoansShr.containsLoan ℓ with
    | false => rfl
    | true =>
      obtain ⟨w', hw', hw'c⟩ := hsub ℓ w₀ hw₀ hc
      rw [hstr _ (List.mem_map_of_mem hw')] at hw'c; cases hw'c

theorem endAbsWithLoans_comm_absPerm {Ω_l Ω'_r : State} {A_perm : RegionAbs} {vals' : List Val}
    {a : AbsId}
    (hA_perm : Ω_l.findAbs? A_perm.absId = some A_perm)
    (hperm : A_perm.vals.Perm vals')
    (huniq_perm : Ω_l.UniqueAbsAt A_perm.absId)
    (hstep : IsEndAbsWithLoans a (Ω_l.updateAbsVals A_perm.absId vals') Ω'_r) :
    ∃ Ω'_l, AtMostOneEndAbsSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  obtain ⟨A_st, hA_st, hrel_st, huniq_st, hId_st⟩ := hstep.stripAbs_step
  by_cases hEq : A_perm.absId = a
  · subst hEq
    rw [State.stripAbs_updateAbsVals_self] at hA_st hrel_st huniq_st
    have hA_perm' : (Ω_l.stripAbs A_perm.absId).findAbs?
        ({ A_perm with vals := A_perm.vals.map Val.stripLoansShr } : RegionAbs).absId =
        some { A_perm with vals := A_perm.vals.map Val.stripLoansShr } := by
      simp [State.findAbs?_stripAbs_self, hA_perm]
    obtain ⟨Ω'_l, hs_l, hrel'⟩ := endAbstraction_comm_absPerm hA_perm' (hperm.map _)
      ((State.uniqueAbsAt_stripAbs Ω_l _ _).mpr huniq_perm) hA_st hrel_st huniq_st
    rw [hId_st] at hs_l
    refine ⟨Ω'_l, .ofEndAbs (lift_isEndAbsWithLoans_updateAbsVals_self hA_perm hstep hs_l
      (hperm.flatMap_right _) (fun ℓ w hw hc => ⟨w, hperm.mem_iff.mp hw, hc⟩)), hrel'⟩
  · have hne : a ≠ A_perm.absId := Ne.symm hEq
    rw [State.stripAbs_updateAbsVals_ne Ω_l hEq] at hA_st hrel_st huniq_st
    have hA_perm_st : (Ω_l.stripAbs a).findAbs? A_perm.absId = some A_perm := by
      rw [State.findAbs?_stripAbs_ne Ω_l hEq, hA_perm]
    obtain ⟨Ω'_l, hs_l, hrel'⟩ := endAbstraction_comm_absPerm hA_perm_st hperm
      ((State.uniqueAbsAt_stripAbs Ω_l _ _).mpr huniq_perm) hA_st hrel_st huniq_st
    rw [hId_st] at hs_l
    have hfind_eq := State.findAbs?_updateAbsVals_ne Ω_l hne (vals' := vals')
    refine ⟨Ω'_l, .ofEndAbs (lift_isEndAbsWithLoans_unchanged hstep hs_l hfind_eq
      (fun _ _ ℓ' _ hf => ?_)), hrel'⟩
    exact freshLoan_removeAbs_of_updateAbsVals hA_perm huniq_perm
      (fun w hw hc => ⟨w, hperm.mem_iff.mp hw, hc⟩) hf

private theorem Val.allLoansShr_eq_nil_of_hasNoLoansOrBorrows {v : Val}
    (h : v.hasNoLoansOrBorrows = Bool.true) : v.allLoansShr = [] := by
  induction v <;> simp_all [Val.hasNoLoansOrBorrows, Val.allLoansShr]

theorem endAbsWithLoans_comm_absClearValue {Ω_l Ω'_r : State} {A_clear : RegionAbs} {v : Val}
    {pre suf : List Val} {a : AbsId}
    (hA_clear : Ω_l.findAbs? A_clear.absId = some A_clear)
    (hplain : v.hasNoLoansOrBorrows = Bool.true)
    (hvals : A_clear.vals = pre ++ [v] ++ suf)
    (huniq_clear : Ω_l.UniqueAbsAt A_clear.absId)
    (hstep : IsEndAbsWithLoans a (Ω_l.updateAbsVals A_clear.absId (pre ++ suf)) Ω'_r) :
    ∃ Ω'_l, AtMostOneEndAbsSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  have hv_nil := Val.allLoansShr_eq_nil_of_hasNoLoansOrBorrows hplain
  have hv_strip : v.stripLoansShr = v := Val.stripLoansShr_eq_self_of_allLoansShr_nil hv_nil
  have hmem_of : ∀ w ∈ A_clear.vals, w ≠ v → w ∈ pre ++ suf := by
    intro w hw hne
    rw [hvals] at hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    rcases hw with (hw | rfl) | hw
    · exact Or.inl hw
    · exact absurd rfl hne
    · exact Or.inr hw
  obtain ⟨A_st, hA_st, hrel_st, huniq_st, hId_st⟩ := hstep.stripAbs_step
  by_cases hEq : A_clear.absId = a
  · subst hEq
    rw [State.stripAbs_updateAbsVals_self, List.map_append] at hA_st hrel_st huniq_st
    have hA' : (Ω_l.stripAbs A_clear.absId).findAbs?
        ({ A_clear with vals := A_clear.vals.map Val.stripLoansShr } : RegionAbs).absId =
        some { A_clear with vals := A_clear.vals.map Val.stripLoansShr } := by
      simp [State.findAbs?_stripAbs_self, hA_clear]
    have hvals' : ({ A_clear with vals := A_clear.vals.map Val.stripLoansShr } : RegionAbs).vals =
        pre.map Val.stripLoansShr ++ [v.stripLoansShr] ++ suf.map Val.stripLoansShr := by
      simp [hvals]
    obtain ⟨Ω'_l, hs_l, hrel'⟩ := endAbstraction_comm_absClearValue hA' (by rw [hv_strip]; exact hplain)
      hvals' ((State.uniqueAbsAt_stripAbs Ω_l _ _).mpr huniq_clear) hA_st hrel_st huniq_st
    rw [hId_st] at hs_l
    refine ⟨Ω'_l, .ofEndAbs (lift_isEndAbsWithLoans_updateAbsVals_self hA_clear hstep hs_l ?_ ?_), hrel'⟩
    · rw [hvals]; simp [List.flatMap_append, hv_nil]
    · intro ℓ w hw hc
      refine ⟨w, hmem_of w hw (fun e => ?_), hc⟩
      subst e
      rw [hv_strip, Val.containsLoan_false_of_hasNoLoansOrBorrows hplain ℓ] at hc; cases hc
  · have hne : a ≠ A_clear.absId := Ne.symm hEq
    rw [State.stripAbs_updateAbsVals_ne Ω_l hEq] at hA_st hrel_st huniq_st
    have hA_st' : (Ω_l.stripAbs a).findAbs? A_clear.absId = some A_clear := by
      rw [State.findAbs?_stripAbs_ne Ω_l hEq, hA_clear]
    obtain ⟨Ω'_l, hs_l, hrel'⟩ := endAbstraction_comm_absClearValue hA_st' hplain hvals
      ((State.uniqueAbsAt_stripAbs Ω_l _ _).mpr huniq_clear) hA_st hrel_st huniq_st
    rw [hId_st] at hs_l
    have hfind_eq := State.findAbs?_updateAbsVals_ne Ω_l hne (vals' := pre ++ suf)
    refine ⟨Ω'_l, .ofEndAbs (lift_isEndAbsWithLoans_unchanged hstep hs_l hfind_eq
      (fun _ _ ℓ' _ hf => ?_)), hrel'⟩
    refine freshLoan_removeAbs_of_updateAbsVals hA_clear huniq_clear (fun w hw hc => ?_) hf
    refine ⟨w, hmem_of w hw (fun e => ?_), hc⟩
    subst e
    rw [Val.containsLoan_false_of_hasNoLoansOrBorrows hplain ℓ'] at hc; cases hc

theorem endAbsWithLoans_comm_absDeconstructPair {Ω_l Ω'_r : State} {A_dec : RegionAbs}
    {v₀ v₁ : Val} {pre suf : List Val} {a : AbsId}
    (hA_dec : Ω_l.findAbs? A_dec.absId = some A_dec)
    (hvals : A_dec.vals = pre ++ [.pair v₀ v₁] ++ suf)
    (hplain₀ : v₀.hasNoBorrows = Bool.true)
    (hplain₁ : v₁.hasNoBorrows = Bool.true)
    (huniq_dec : Ω_l.UniqueAbsAt A_dec.absId)
    (hstep : IsEndAbsWithLoans a (Ω_l.updateAbsVals A_dec.absId (pre ++ [v₀, v₁] ++ suf)) Ω'_r) :
    ∃ Ω'_l, AtMostOneEndAbsSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  have hsub_gen : ∀ (f : Val → Val) (ℓ : Loan),
      (∀ x y, (f (.pair x y)).containsLoan ℓ = ((f x).containsLoan ℓ || (f y).containsLoan ℓ)) →
      ∀ w ∈ A_dec.vals, (f w).containsLoan ℓ = Bool.true →
        ∃ w' ∈ pre ++ [v₀, v₁] ++ suf, (f w').containsLoan ℓ = Bool.true := by
    intro f ℓ hf w hw hc
    rw [hvals] at hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (hw | rfl) | hw
    · exact ⟨w, by simp [hw], hc⟩
    · rw [hf] at hc
      rcases Bool.or_eq_true_iff.mp hc with h | h
      · exact ⟨v₀, by simp, h⟩
      · exact ⟨v₁, by simp, h⟩
    · exact ⟨w, by simp [hw], hc⟩
  obtain ⟨A_st, hA_st, hrel_st, huniq_st, hId_st⟩ := hstep.stripAbs_step
  by_cases hEq : A_dec.absId = a
  · subst hEq
    rw [State.stripAbs_updateAbsVals_self] at hA_st hrel_st huniq_st
    have hmap : (pre ++ [v₀, v₁] ++ suf).map Val.stripLoansShr =
        pre.map Val.stripLoansShr ++ [v₀.stripLoansShr, v₁.stripLoansShr] ++ suf.map Val.stripLoansShr := by
      simp
    rw [hmap] at hA_st hrel_st huniq_st
    have hA' : (Ω_l.stripAbs A_dec.absId).findAbs?
        ({ A_dec with vals := A_dec.vals.map Val.stripLoansShr } : RegionAbs).absId =
        some { A_dec with vals := A_dec.vals.map Val.stripLoansShr } := by
      simp [State.findAbs?_stripAbs_self, hA_dec]
    have hvals' : ({ A_dec with vals := A_dec.vals.map Val.stripLoansShr } : RegionAbs).vals =
        pre.map Val.stripLoansShr ++ [.pair v₀.stripLoansShr v₁.stripLoansShr] ++
          suf.map Val.stripLoansShr := by
      simp [hvals, Val.stripLoansShr]
    obtain ⟨Ω'_l, hs_l, hrel'⟩ := endAbstraction_comm_absDeconstructPair hA' hvals'
      (by simpa using hplain₀) (by simpa using hplain₁)
      ((State.uniqueAbsAt_stripAbs Ω_l _ _).mpr huniq_dec) hA_st hrel_st huniq_st
    rw [hId_st] at hs_l
    refine ⟨Ω'_l, .ofEndAbs (lift_isEndAbsWithLoans_updateAbsVals_self hA_dec hstep hs_l ?_ ?_), hrel'⟩
    · rw [hvals]; simp [List.flatMap_append, Val.allLoansShr]
    · exact fun ℓ => hsub_gen Val.stripLoansShr ℓ
        (fun x y => by simp [Val.stripLoansShr, Val.containsLoan])
  · have hne : a ≠ A_dec.absId := Ne.symm hEq
    rw [State.stripAbs_updateAbsVals_ne Ω_l hEq] at hA_st hrel_st huniq_st
    have hA_st' : (Ω_l.stripAbs a).findAbs? A_dec.absId = some A_dec := by
      rw [State.findAbs?_stripAbs_ne Ω_l hEq, hA_dec]
    obtain ⟨Ω'_l, hs_l, hrel'⟩ := endAbstraction_comm_absDeconstructPair hA_st' hvals hplain₀ hplain₁
      ((State.uniqueAbsAt_stripAbs Ω_l _ _).mpr huniq_dec) hA_st hrel_st huniq_st
    rw [hId_st] at hs_l
    have hfind_eq := State.findAbs?_updateAbsVals_ne Ω_l hne (vals' := pre ++ [v₀, v₁] ++ suf)
    refine ⟨Ω'_l, .ofEndAbs (lift_isEndAbsWithLoans_unchanged hstep hs_l hfind_eq
      (fun _ _ ℓ' _ hf => ?_)), hrel'⟩
    exact freshLoan_removeAbs_of_updateAbsVals hA_dec huniq_dec
      (hsub_gen id ℓ' (fun x y => by simp [Val.containsLoan])) hf

theorem endAbsWithLoans_comm_absDeconstructSum {Ω_l Ω'_r : State} {A_dec : RegionAbs}
    {w v : Val} {τ : Ty} {pre suf : List Val} {a : AbsId}
    (hA_dec : Ω_l.findAbs? A_dec.absId = some A_dec)
    (hw : w = .left v τ ∨ w = .right v τ)
    (hvals : A_dec.vals = pre ++ [w] ++ suf)
    (hplain : v.hasNoBorrows = Bool.true)
    (huniq_dec : Ω_l.UniqueAbsAt A_dec.absId)
    (hstep : IsEndAbsWithLoans a (Ω_l.updateAbsVals A_dec.absId (pre ++ [v] ++ suf)) Ω'_r) :
    ∃ Ω'_l, AtMostOneEndAbsSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  have hsub_gen : ∀ (f : Val → Val) (ℓ : Loan), (f w).containsLoan ℓ = (f v).containsLoan ℓ →
      ∀ w₀ ∈ A_dec.vals, (f w₀).containsLoan ℓ = Bool.true →
        ∃ w' ∈ pre ++ [v] ++ suf, (f w').containsLoan ℓ = Bool.true := by
    intro f ℓ hf w₀ hw₀ hc
    rw [hvals] at hw₀
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw₀
    rcases hw₀ with (hw₀ | rfl) | hw₀
    · exact ⟨w₀, by simp [hw₀], hc⟩
    · exact ⟨v, by simp, hf ▸ hc⟩
    · exact ⟨w₀, by simp [hw₀], hc⟩
  obtain ⟨A_st, hA_st, hrel_st, huniq_st, hId_st⟩ := hstep.stripAbs_step
  by_cases hEq : A_dec.absId = a
  · subst hEq
    rw [State.stripAbs_updateAbsVals_self] at hA_st hrel_st huniq_st
    have hmap : (pre ++ [v] ++ suf).map Val.stripLoansShr =
        pre.map Val.stripLoansShr ++ [v.stripLoansShr] ++ suf.map Val.stripLoansShr := by
      simp
    rw [hmap] at hA_st hrel_st huniq_st
    have hA' : (Ω_l.stripAbs A_dec.absId).findAbs?
        ({ A_dec with vals := A_dec.vals.map Val.stripLoansShr } : RegionAbs).absId =
        some { A_dec with vals := A_dec.vals.map Val.stripLoansShr } := by
      simp [State.findAbs?_stripAbs_self, hA_dec]
    have hvals' : ({ A_dec with vals := A_dec.vals.map Val.stripLoansShr } : RegionAbs).vals =
        pre.map Val.stripLoansShr ++ [w.stripLoansShr] ++ suf.map Val.stripLoansShr := by
      simp [hvals]
    have hw' : w.stripLoansShr = .left v.stripLoansShr τ ∨ w.stripLoansShr = .right v.stripLoansShr τ := by
      rcases hw with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    obtain ⟨Ω'_l, hs_l, hrel'⟩ := endAbstraction_comm_absDeconstructSum hA' hw' hvals'
      (by simpa using hplain)
      ((State.uniqueAbsAt_stripAbs Ω_l _ _).mpr huniq_dec) hA_st hrel_st huniq_st
    rw [hId_st] at hs_l
    refine ⟨Ω'_l, .ofEndAbs (lift_isEndAbsWithLoans_updateAbsVals_self hA_dec hstep hs_l ?_ ?_), hrel'⟩
    · rw [hvals]; rcases hw with rfl | rfl <;> simp [List.flatMap_append, Val.allLoansShr]
    · exact fun ℓ => hsub_gen Val.stripLoansShr ℓ
        (by rcases hw with rfl | rfl <;> simp [Val.stripLoansShr, Val.containsLoan])
  · have hne : a ≠ A_dec.absId := Ne.symm hEq
    rw [State.stripAbs_updateAbsVals_ne Ω_l hEq] at hA_st hrel_st huniq_st
    have hA_st' : (Ω_l.stripAbs a).findAbs? A_dec.absId = some A_dec := by
      rw [State.findAbs?_stripAbs_ne Ω_l hEq, hA_dec]
    obtain ⟨Ω'_l, hs_l, hrel'⟩ := endAbstraction_comm_absDeconstructSum hA_st' hw hvals hplain
      ((State.uniqueAbsAt_stripAbs Ω_l _ _).mpr huniq_dec) hA_st hrel_st huniq_st
    rw [hId_st] at hs_l
    have hfind_eq := State.findAbs?_updateAbsVals_ne Ω_l hne (vals' := pre ++ [v] ++ suf)
    refine ⟨Ω'_l, .ofEndAbs (lift_isEndAbsWithLoans_unchanged hstep hs_l hfind_eq
      (fun _ _ ℓ' _ hf => ?_)), hrel'⟩
    exact freshLoan_removeAbs_of_updateAbsVals hA_dec huniq_dec
      (hsub_gen id ℓ' (by rcases hw with rfl | rfl <;> simp [Val.containsLoan])) hf

/-! ## Step B (cont.): `allLoansShr` Bookkeeping Under Updates Inside an Abstraction -/

theorem Val.update_allLoansShr_perm {v : Val} {vh : ValHole} {u u' v' : Val}
    (hlook : v.lookup vh = some u) (hupd : v.update vh u' = some v') :
    (v.allLoansShr ++ u'.allLoansShr).Perm (v'.allLoansShr ++ u.allLoansShr) := by
  induction vh generalizing u u' v' with
  | here =>
    simp only [Val.lookup, Option.some.injEq] at hlook
    simp only [Val.update, Option.some.injEq] at hupd
    subst hlook hupd
    exact List.perm_append_comm
  | step vh δ ih =>
    cases hp : v.lookup vh with
    | none => cases δ <;> simp [Val.lookup, hp] at hlook
    | some p =>
      cases δ <;> cases p <;> simp [Val.lookup, Val.update, hp] at hlook hupd <;>
      (subst hlook
       have h := ih hp hupd
       rw [List.perm_iff_count] at h ⊢
       intro x; have := h x
       simp only [Val.allLoansShr, List.count_append, List.count_cons] at this ⊢
       omega)

theorem List.flatMap_set_perm_append {l : List Val} {idx : Nat} {x x' : Val} {L L' : List Loan}
    (hget : l[idx]? = some x)
    (hp : (x.allLoansShr ++ L).Perm (x'.allLoansShr ++ L')) :
    (l.flatMap Val.allLoansShr ++ L).Perm ((l.set idx x').flatMap Val.allLoansShr ++ L') := by
  induction l generalizing idx with
  | nil => simp at hget
  | cons hd tl ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      rw [List.perm_iff_count] at hp ⊢
      intro y; have := hp y
      simp only [List.set_cons_zero, List.flatMap_cons, List.count_append] at this ⊢
      omega
    | succ n =>
      simp only [List.getElem?_cons_succ] at hget
      have h := ih hget
      rw [List.perm_iff_count] at h ⊢
      intro y; have := h y
      simp only [List.set_cons_succ, List.flatMap_cons, List.count_append] at this ⊢
      omega

theorem State.findAbs?_update_in_abs_perm {Ω Ω' : State} {a : AbsId} {h : Hole} {u w : Val}
    {A : RegionAbs}
    (heq : h.root.absId? = some a) (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω') (hA : Ω.findAbs? a = some A) :
    ∃ A', Ω'.findAbs? a = some A' ∧
      (A.vals.flatMap Val.allLoansShr ++ w.allLoansShr).Perm
        (A'.vals.flatMap Val.allLoansShr ++ u.allLoansShr) := by
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  cases hr : h.root with
  | id i => rw [hr] at heq; simp [HoleRoot.absId?] at heq
  | abs absId₀ idx =>
    rw [hr] at heq h_eq
    simp only [HoleRoot.absId?, Option.some.injEq] at heq
    rw [heq] at h_eq
    simp only [Hole.ofRoot] at h_eq
    rw [h_eq] at hlook hupd
    cases hlook₀ : Ω.lookup (.abs a idx) with
    | none => rw [State.lookup_append_none hlook₀] at hlook; cases hlook
    | some x =>
      rw [State.lookup_append hlook₀] at hlook
      obtain ⟨x', hx_upd, hupd₀⟩ := State.update_append_inv hlook₀ vh hupd
      simp only [State.lookup, hA] at hlook₀
      simp only [State.update, hA] at hupd₀
      have hlt : idx < A.vals.length := (List.getElem?_eq_some_iff.mp hlook₀).1
      simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd₀
      subst hupd₀
      have hId : A.absId = a :=
        eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == a) hA)
      refine ⟨{ A with vals := A.vals.set idx x' }, ?_, ?_⟩
      · simpa [hId] using State.findAbs?_updateAbsVals_self hA (A.vals.set idx x')
      · exact List.flatMap_set_perm_append hlook₀ (Val.update_allLoansShr_perm hlook hx_upd)

private theorem IsEndAbsWithLoans.stripFresh {a : AbsId} {Ω Ω' : State}
    (h : IsEndAbsWithLoans a Ω Ω') :
    ∀ A, Ω.findAbs? a = some A →
      (A.vals.flatMap Val.allLoansShr).Nodup ∧
      ∀ ℓ ∈ A.vals.flatMap Val.allLoansShr, (Ω.stripAbs a).FreshLoan ℓ := by
  intro A hA
  cases h.to_canEndAbsWithLoans with
  | @mk A_r hA_r huniq_r _ hnodup hfresh =>
    rw [hA] at hA_r; injection hA_r with hEq; subst hEq
    exact ⟨hnodup, fun ℓ hℓ => (State.freshLoan_stripAbs_iff huniq_r hA).mpr (hfresh ℓ hℓ)⟩

private theorem Hole.UniqueAbsIn.uniqueAbsAt_of_root {Ω : State} {h : Hole} {a : AbsId}
    (huniq : h.UniqueAbsIn Ω) (heq : h.root.absId? = some a) : Ω.UniqueAbsAt a := by
  simp only [Hole.UniqueAbsIn, Hole.absId?_eq_root_absId?, heq] at huniq
  exact huniq

/-- Generic lift for steps updating a hole inside the ended abstraction `a`. -/
private theorem lift_isEndAbsWithLoans_update_in_abs {a : AbsId} {Ω_l Ω_r Ω'_l : State}
    {h : Hole} {u w : Val} {ext : List Loan}
    (hlook : Ω_l.lookup h = some u) (hupd : Ω_l.update h w = some Ω_r)
    (huniq : h.UniqueAbsIn Ω_l) (heq : h.root.absId? = some a)
    (hR : ∀ A, Ω_r.findAbs? a = some A →
      (A.vals.flatMap Val.allLoansShr).Nodup ∧
      ∀ ℓ ∈ A.vals.flatMap Val.allLoansShr, (Ω_r.stripAbs a).FreshLoan ℓ ∧
        (w.stripLoansShr.containsLoan ℓ = Bool.false → u.stripLoansShr.containsLoan ℓ = Bool.false))
    (hs_l : IsEndAbstractionAt a (Ω_l.stripAbs a) Ω'_l)
    (hw : w.allLoansShr.Perm (ext ++ u.allLoansShr)) :
    IsEndAbsWithLoans a Ω_l Ω'_l := by
  refine isEndAbsWithLoans_of_stripAbs hs_l (fun A hA => ?_)
  have huniqA := huniq.uniqueAbsAt_of_root heq
  obtain ⟨A', hA', hperm⟩ := State.findAbs?_update_in_abs_perm heq hlook hupd hA
  obtain ⟨hnodup, hfresh⟩ := hR A' hA'
  have hp : (A.vals.flatMap Val.allLoansShr ++ ext).Perm (A'.vals.flatMap Val.allLoansShr) := by
    have h1 := (List.Perm.append_left (A.vals.flatMap Val.allLoansShr) hw).symm.trans hperm
    rw [← List.append_assoc] at h1
    exact List.perm_append_right_iff _ |>.mp h1
  refine ⟨List.Nodup.sublist (List.sublist_append_left _ _) (hp.nodup_iff.mpr hnodup),
    fun ℓ hℓ => ?_⟩
  obtain ⟨hf_r, hstrip⟩ := hfresh ℓ (hp.subset (List.mem_append_left _ hℓ))
  have hw_false : w.stripLoansShr.containsLoan ℓ = Bool.false :=
    hf_r.containsLoan_false_of_lookup (State.lookup_stripAbs_eq heq (State.lookup_of_update hupd))
  have hf_l := State.FreshLoan.stripAbs_of_update hlook hupd huniq (fun _ => hstrip hw_false)
    (fun hne => absurd heq hne) hf_r
  exact (State.freshLoan_stripAbs_iff huniqA hA).mp hf_l

theorem endAbsWithLoans_comm_toSymbolic_in_abs {Ω_l Ω_r Ω'_r : State} {h : Hole} {v : Val}
    {σ : SymId} {τ : Ty} {a : AbsId}
    (hlook : Ω_l.lookup h = some v)
    (hplain : v.isPlainVal = Bool.true)
    (hfresh : Ω_l.FreshSym σ)
    (hupd : Ω_l.update h (.sym σ τ) = some Ω_r)
    (hsize : v.sizeof = τ.sizeof)
    (hty : v.ty = τ)
    (huniq_sym : h.UniqueAbsIn Ω_l)
    (heq : h.root.absId? = some a)
    (hstep : IsEndAbsWithLoans a Ω_r Ω'_r) :
    ∃ Ω'_l, AtMostOneEndAbsSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  have hv_nil := Val.allLoansShr_eq_nil_of_isPlainVal hplain
  have hv_strip : v.stripLoansShr = v := Val.stripLoansShr_eq_self_of_allLoansShr_nil hv_nil
  have hlook_st := State.lookup_stripAbs_eq heq hlook
  rw [hv_strip] at hlook_st
  have hupd_st := State.update_stripAbs_eq heq hupd
  simp only [Val.stripLoansShr] at hupd_st
  obtain ⟨A_st, hA_st, hrel_st, huniq_st, hId_st⟩ := hstep.stripAbs_step
  subst hId_st
  obtain ⟨Ω'_l, hs_l, hrel'⟩ := endAbstraction_comm_toSymbolic_in_abs hlook_st hplain
    ((State.freshSym_stripAbs Ω_l _ σ).mpr hfresh) hupd_st hsize hty
    ((Hole.uniqueAbsIn_stripAbs Ω_l _ h).mpr huniq_sym)
    (by rw [Hole.root_stripLoansShr]; exact heq) hA_st hrel_st huniq_st
  refine ⟨Ω'_l, .ofEndAbs (lift_isEndAbsWithLoans_update_in_abs (ext := []) hlook hupd huniq_sym
    heq (fun A hA => ?_) hs_l (by simp [Val.allLoansShr, hv_nil])), hrel'⟩
  obtain ⟨hn, hf⟩ := hstep.stripFresh A hA
  refine ⟨hn, fun ℓ hℓ => ⟨hf ℓ hℓ, fun _ => ?_⟩⟩
  rw [hv_strip]; exact Val.containsLoan_false_of_isPlainVal hplain ℓ

theorem endAbsWithLoans_comm_freshSharedLoan_eq {Ω_l Ω_r Ω'_r : State} {h : Hole} {v : Val}
    {ℓ : Loan} {a : AbsId}
    (hlook : Ω_l.lookup h = some v)
    (hupd : Ω_l.update h (.loanShr ℓ v) = some Ω_r)
    (huniq : h.UniqueAbsIn Ω_l)
    (heq : h.root.absId? = some a)
    (hstep : IsEndAbsWithLoans a Ω_r Ω'_r) :
    ∃ Ω'_l, AtMostOneEndAbsSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  have hlook_st := State.lookup_stripAbs_eq heq hlook
  have hupd_st := State.update_stripAbs_eq heq hupd
  simp only [Val.stripLoansShr] at hupd_st
  have hself := State.update_self_of_lookup_uniqueAbsIn
    ((Hole.uniqueAbsIn_stripAbs Ω_l a h).mpr huniq) hlook_st
  rw [hself] at hupd_st
  injection hupd_st with hst_eq
  have hs_r := hstep.to_canEndAbsWithLoans.to_isEndAbstractionAt_stripAbs
  rw [← hst_eq] at hs_r
  refine ⟨Ω'_r, .ofEndAbs (lift_isEndAbsWithLoans_update_in_abs (ext := [ℓ]) hlook hupd huniq
    heq (fun A hA => ?_) hs_r (by simp [Val.allLoansShr])), .refl Ω'_r⟩
  obtain ⟨hn, hf⟩ := hstep.stripFresh A hA
  exact ⟨hn, fun ℓ' hℓ' => ⟨hf ℓ' hℓ', fun hc => by simpa [Val.stripLoansShr] using hc⟩⟩

theorem endAbsWithLoans_comm_reborrowMutBorrow_in_abs {Ω_l Ω₁ Ω'_r : State} {h : Hole}
    {ℓ₀ ℓ₁ : Loan} {v : Val} {τ : Ty} {u : Unnamed} {a : AbsId}
    (hlook : Ω_l.lookup h = some (.borrowMut ℓ₀ v))
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hupd : Ω_l.update h (.borrowMut ℓ₁ v) = some Ω₁)
    (hfreshAnon : Ω₁ (.unnamed u) = Option.none)
    (hsize : v.sizeof = τ.sizeof)
    (huniq : h.UniqueAbsIn Ω_l)
    (heq : h.root.absId? = some a)
    (hstep : IsEndAbsWithLoans a (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) Ω'_r) :
    ∃ Ω'_l, AtMostOneEndAbsSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  have hlook_st := State.lookup_stripAbs_eq heq hlook
  simp only [Val.stripLoansShr] at hlook_st
  have hupd_st := State.update_stripAbs_eq heq hupd
  simp only [Val.stripLoansShr] at hupd_st
  obtain ⟨A_st, hA_st, hrel_st, huniq_st, hId_st⟩ := hstep.stripAbs_step
  subst hId_st
  rw [State.stripAbs_set] at hA_st hrel_st huniq_st
  obtain ⟨Ω'_l, hs_l, hrel'⟩ := endAbstraction_comm_reborrowMutBorrow_in_abs hlook_st
    (hfreshLoan.stripAbs _) hupd_st hfreshAnon (by rw [Val.stripLoansShr_sizeof]; exact hsize)
    (by rw [Hole.root_stripLoansShr]; exact heq) hA_st hrel_st huniq_st
  refine ⟨Ω'_l, .ofEndAbs (lift_isEndAbsWithLoans_update_in_abs (ext := []) hlook hupd huniq
    heq (fun A hA => ?_) hs_l (by simp [Val.allLoansShr])), hrel'⟩
  obtain ⟨hn, hf⟩ := hstep.stripFresh A hA
  refine ⟨hn, fun ℓ hℓ => ?_⟩
  have hf' := hf ℓ hℓ
  rw [State.stripAbs_set] at hf'
  obtain ⟨hf₁, hbm⟩ := State.FreshLoan.of_set_none_local (Ω := Ω₁.stripAbs A_st.absId) hfreshAnon hf'
  simp only [Val.containsLoan, Bool.or_eq_false_iff] at hbm
  refine ⟨hf₁, fun hc => ?_⟩
  simp only [Val.stripLoansShr, Val.containsLoan, Bool.or_eq_false_iff] at hc ⊢
  exact ⟨hbm.1, hc.2⟩

/-! ## Step 8b (cont.): `substLoan` -/

theorem Val.stripLoansShr_substLoan (ℓ_new ℓ_old : Loan) (v : Val) :
    (v.substLoan ℓ_new ℓ_old).stripLoansShr = v.stripLoansShr.substLoan ℓ_new ℓ_old := by
  induction v <;> simp_all [Val.substLoan, Val.stripLoansShr]

theorem Val.allLoansShr_substLoan (ℓ_new ℓ_old : Loan) (v : Val) :
    (v.substLoan ℓ_new ℓ_old).allLoansShr =
      v.allLoansShr.map (fun l => if l == ℓ_old then ℓ_new else l) := by
  induction v <;> simp_all [Val.substLoan, Val.allLoansShr]

private theorem flatMap_allLoansShr_substLoan (ℓ_new ℓ_old : Loan) (vs : List Val) :
    (vs.map (Val.substLoan ℓ_new ℓ_old)).flatMap Val.allLoansShr =
      (vs.flatMap Val.allLoansShr).map (fun l => if l == ℓ_old then ℓ_new else l) := by
  induction vs <;> simp_all [Val.allLoansShr_substLoan]

theorem State.stripAbs_substLoan (Ω : State) (a : AbsId) (ℓ_new ℓ_old : Loan) :
    (Ω.substLoan ℓ_new ℓ_old).stripAbs a = (Ω.stripAbs a).substLoan ℓ_new ℓ_old := by
  refine State.ext (fun _ => rfl) ?_
  simp only [State.stripAbs, State.substLoan, List.map_map]
  refine List.map_congr_left (fun B _ => ?_)
  simp only [Function.comp_apply, RegionAbs.stripAt, RegionAbs.substLoan]
  by_cases h : B.absId == a <;> simp [h, Val.stripLoansShr_substLoan, Function.comp_def]

private theorem RegionAbs.stripAt_any {g : Val → Bool} (hg : ∀ v, g v.stripLoansShr = g v)
    (a : AbsId) (B : RegionAbs) : (B.stripAt a).vals.any g = B.vals.any g := by
  unfold RegionAbs.stripAt
  split
  · simp [List.any_map, Function.comp_def, hg]
  · rfl

private theorem Val.stripLoansShr_countBorrowMut (v : Val) (ℓ : Loan) :
    v.stripLoansShr.countBorrowMut ℓ = v.countBorrowMut ℓ := by
  induction v <;> simp_all [Val.stripLoansShr, Val.countBorrowMut]

theorem State.containsLoanMut_stripAbs (Ω : State) (a : AbsId) (ℓ : Loan) :
    (Ω.stripAbs a).containsLoanMut ℓ ↔ Ω.containsLoanMut ℓ := by
  have hg := RegionAbs.stripAt_any (g := fun v => v.containsLoanMut ℓ)
    (fun v => Val.stripLoansShr_containsLoanMut v ℓ) a
  constructor
  · rintro (h | ⟨B, hB, hc⟩)
    · exact Or.inl h
    · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      exact Or.inr ⟨B₀, hB₀, by simpa [RegionAbs.containsLoanMut, hg] using hc⟩
  · rintro (h | ⟨B, hB, hc⟩)
    · exact Or.inl h
    · exact Or.inr ⟨B.stripAt a, List.mem_map_of_mem hB,
        by simpa [RegionAbs.containsLoanMut, hg] using hc⟩

theorem State.containsBorrowMut_stripAbs (Ω : State) (a : AbsId) (ℓ : Loan) :
    (Ω.stripAbs a).containsBorrowMut ℓ ↔ Ω.containsBorrowMut ℓ := by
  have hg := RegionAbs.stripAt_any (g := fun v => v.containsBorrowMut ℓ)
    (fun v => Val.stripLoansShr_containsBorrowMut v ℓ) a
  constructor
  · rintro (h | ⟨B, hB, hc⟩)
    · exact Or.inl h
    · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      exact Or.inr ⟨B₀, hB₀, by simpa [RegionAbs.containsBorrowMut, hg] using hc⟩
  · rintro (h | ⟨B, hB, hc⟩)
    · exact Or.inl h
    · exact Or.inr ⟨B.stripAt a, List.mem_map_of_mem hB,
        by simpa [RegionAbs.containsBorrowMut, hg] using hc⟩

theorem State.absCountBorrowMut_stripAbs (Ω : State) (a : AbsId) (ℓ : Loan) :
    (Ω.stripAbs a).absCountBorrowMut ℓ = Ω.absCountBorrowMut ℓ := by
  simp only [State.absCountBorrowMut, State.stripAbs, List.map_map]
  congr 1
  refine List.map_congr_left (fun B _ => ?_)
  simp only [Function.comp_apply, RegionAbs.countBorrowMut, RegionAbs.stripAt]
  split
  · simp [List.map_map, Function.comp_def, Val.stripLoansShr_countBorrowMut]
  · rfl

theorem State.atMostOneBorrowMut_stripAbs (Ω : State) (a : AbsId) (ℓ : Loan) :
    (Ω.stripAbs a).AtMostOneBorrowMut ℓ ↔ Ω.AtMostOneBorrowMut ℓ := by
  simp only [State.AtMostOneBorrowMut, State.stripAbs_apply, State.absCountBorrowMut_stripAbs]

theorem State.containsLoanShr_of_stripAbs {Ω : State} {a : AbsId} {ℓ : Loan}
    (h : (Ω.stripAbs a).containsLoanShr ℓ) : Ω.containsLoanShr ℓ := by
  rcases h with h | ⟨B, hB, hc⟩
  · exact Or.inl h
  · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
    refine Or.inr ⟨B₀, hB₀, ?_⟩
    simp only [RegionAbs.stripAt] at hc
    split at hc
    · obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
      obtain ⟨w₀, _, rfl⟩ := List.mem_map.mp hw
      rw [Val.stripLoansShr_containsLoanShr] at hwc; cases hwc
    · exact hc

theorem State.containsLoanShr_stripAbs_of_not_mem {Ω : State} {a : AbsId} {A : RegionAbs}
    {ℓ : Loan} (huniq : Ω.UniqueAbsAt a) (hA : Ω.findAbs? a = some A)
    (hnot : ℓ ∉ A.vals.flatMap Val.allLoansShr)
    (h : Ω.containsLoanShr ℓ) : (Ω.stripAbs a).containsLoanShr ℓ := by
  rcases h with h | ⟨B, hB, hc⟩
  · exact Or.inl h
  · by_cases hBa : B.absId = a
    · have hEq := eq_of_findAbs?_local huniq hA B hB hBa
      subst hEq
      obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
      exact absurd (List.mem_flatMap.mpr ⟨w, hw, Val.mem_allLoansShr_iff.mpr hwc⟩) hnot
    · refine Or.inr ⟨B, List.mem_map.mpr ⟨B, hB, ?_⟩, hc⟩
      simp [RegionAbs.stripAt, beq_false_of_ne hBa]

theorem State.validSubstLoan_stripAbs {Ω : State} {a : AbsId} {A : RegionAbs} {ℓ : Loan}
    (huniq : Ω.UniqueAbsAt a) (hA : Ω.findAbs? a = some A)
    (hnot : ℓ ∉ A.vals.flatMap Val.allLoansShr)
    (hvalid : Ω.ValidSubstLoan ℓ) : (Ω.stripAbs a).ValidSubstLoan ℓ := by
  rcases hvalid with ⟨hm, hamo, hns, hnb⟩ | ⟨hs, hnm, hnbm⟩
  · exact Or.inl ⟨(State.containsLoanMut_stripAbs Ω a ℓ).mpr hm,
      (State.atMostOneBorrowMut_stripAbs Ω a ℓ).mpr hamo,
      fun h => hns (State.containsLoanShr_of_stripAbs h),
      fun h => hnb ((State.containsBorrowShrRes_stripAbs Ω a ℓ).mp h)⟩
  · exact Or.inr ⟨State.containsLoanShr_stripAbs_of_not_mem huniq hA hnot hs,
      fun h => hnm ((State.containsLoanMut_stripAbs Ω a ℓ).mp h),
      fun h => hnbm ((State.containsBorrowMut_stripAbs Ω a ℓ).mp h)⟩

theorem endAbsWithLoans_comm_substLoan {Ω_l Ω'_r : State} {ℓ_new ℓ_old : Loan} {a : AbsId}
    (hfresh : Ω_l.FreshLoan ℓ_new)
    (hvalid : Ω_l.ValidSubstLoan ℓ_old)
    (hstep : IsEndAbsWithLoans a (Ω_l.substLoan ℓ_new ℓ_old) Ω'_r) :
    ∃ Ω'_l, AtMostOneEndAbsSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  obtain ⟨A_l, hA_l, huniq_l⟩ : ∃ A_l, Ω_l.findAbs? a = some A_l ∧ Ω_l.UniqueAbsAt a := by
    cases hstep.to_canEndAbsWithLoans with
    | @mk A_r hA_r huniq_r _ _ _ =>
      rw [State.findAbs?_substLoan] at hA_r
      cases hAl : Ω_l.findAbs? a with
      | none => simp [hAl] at hA_r
      | some A_l => exact ⟨A_l, rfl, (State.uniqueAbsAt_substLoan ℓ_new ℓ_old a).mp huniq_r⟩
  have hA_r : (Ω_l.substLoan ℓ_new ℓ_old).findAbs? a = some (A_l.substLoan ℓ_new ℓ_old) := by
    rw [State.findAbs?_substLoan, hA_l]; rfl
  obtain ⟨hnodup_r, hfresh_r⟩ := hstep.stripFresh _ hA_r
  have hfm : (A_l.substLoan ℓ_new ℓ_old).vals.flatMap Val.allLoansShr =
      (A_l.vals.flatMap Val.allLoansShr).map (fun l => if l == ℓ_old then ℓ_new else l) :=
    flatMap_allLoansShr_substLoan ℓ_new ℓ_old A_l.vals
  rw [hfm] at hnodup_r hfresh_r
  have hA_mem : A_l ∈ Ω_l.abs := List.mem_of_find?_eq_some hA_l
  have hnew_not : ℓ_new ∉ A_l.vals.flatMap Val.allLoansShr := by
    intro hmem
    obtain ⟨w, hw, hwl⟩ := List.mem_flatMap.mp hmem
    have hc := Val.containsLoan_of_containsLoanShr (Val.mem_allLoansShr_iff.mp hwl)
    rw [hfresh.containsLoan_false_of_mem_abs hA_mem hw] at hc; cases hc
  have hfresh_l : ∀ ℓ ∈ A_l.vals.flatMap Val.allLoansShr, (Ω_l.stripAbs a).FreshLoan ℓ := by
    intro ℓ hℓ
    have hf := hfresh_r _ (List.mem_map_of_mem hℓ)
    rw [State.stripAbs_substLoan] at hf
    by_cases hℓo : ℓ = ℓ_old
    · subst hℓo
      simp only [beq_self_eq_true, ↓reduceIte] at hf
      exact State.FreshLoan.of_substLoan_new hf
    · have hne_new : ℓ ≠ ℓ_new := fun e => hnew_not (e ▸ hℓ)
      simp only [beq_false_of_ne hℓo, Bool.false_eq_true, ↓reduceIte] at hf
      exact State.FreshLoan.of_substLoan_other hne_new hℓo hf
  have hextra : ∀ A, Ω_l.findAbs? a = some A →
      (A.vals.flatMap Val.allLoansShr).Nodup ∧
      ∀ ℓ ∈ A.vals.flatMap Val.allLoansShr,
        (Ω_l.removeAbs a).FreshLoan ℓ ∧
        ∀ w ∈ A.vals.map Val.stripLoansShr, w.containsLoan ℓ = Bool.false := by
    intro A hA
    rw [hA_l] at hA; injection hA with hEq; subst hEq
    exact ⟨FromMathlib.List.Nodup.of_map _ hnodup_r,
      fun ℓ hℓ => (State.freshLoan_stripAbs_iff huniq_l hA_l).mp (hfresh_l ℓ hℓ)⟩
  by_cases hmem_old : ℓ_old ∈ A_l.vals.flatMap Val.allLoansShr
  · have hself : (Ω_l.stripAbs a).substLoan ℓ_new ℓ_old = Ω_l.stripAbs a :=
      State.substLoan_eq_self_of_freshLoan (hfresh_l ℓ_old hmem_old)
    have hs := hstep.to_canEndAbsWithLoans.to_isEndAbstractionAt_stripAbs
    rw [State.stripAbs_substLoan, hself] at hs
    exact ⟨Ω'_r, .ofEndAbs (isEndAbsWithLoans_of_stripAbs hs hextra), .refl Ω'_r⟩
  · have hvalid' := State.validSubstLoan_stripAbs huniq_l hA_l hmem_old hvalid
    obtain ⟨A_st, hA_st, hrel_st, huniq_st, hId_st⟩ := hstep.stripAbs_step
    rw [State.stripAbs_substLoan] at hA_st hrel_st huniq_st
    obtain ⟨Ω'_l, hs_l, hrel'⟩ := endAbstraction_comm_substLoan (hfresh.stripAbs a) hvalid'
      hA_st hrel_st huniq_st
    rw [hId_st] at hs_l
    exact ⟨Ω'_l, .ofEndAbs (isEndAbsWithLoans_of_stripAbs hs_l hextra), hrel'⟩

/-! ## Step C: `RewriteBorrowShr` Across `stripAbs` and `splitSharedLoan` -/

private theorem IsEndAbstractionAt.uniqueAbsAt {a : AbsId} {Ω Ω' : State}
    (h : IsEndAbstractionAt a Ω Ω') : Ω.UniqueAbsAt a := by
  cases h with
  | step _ _ huniq hId => exact hId ▸ huniq

private theorem hnoOuter_stripAbs_ne {Ω : State} {a : AbsId} {h : Hole} {ℓ : Loan} {v : Val}
    (hlook : Ω.lookup h = some v) (hne : h.root.absId? ≠ some a)
    (hnoOuter : ∀ Ω_c, Ω.update h (.lit .unit) = some Ω_c →
      ¬ Ω_c.containsLoanShr ℓ ∧ ¬ Ω_c.containsLoanMut ℓ ∧ ¬ Ω_c.containsBorrowMut ℓ) :
    ∀ Ω_c, (Ω.stripAbs a).update h (.lit .unit) = some Ω_c →
      ¬ Ω_c.containsLoanShr ℓ ∧ ¬ Ω_c.containsLoanMut ℓ ∧ ¬ Ω_c.containsBorrowMut ℓ := by
  intro Ω_c hc
  obtain ⟨Ω_c0, hc0, -⟩ := State.update_lookup_self hlook (.lit .unit)
  rw [State.update_stripAbs_ne hne hc0] at hc
  injection hc with hEq; subst hEq
  obtain ⟨h₁, h₂, h₃⟩ := hnoOuter _ hc0
  exact ⟨fun hc => h₁ (State.containsLoanShr_of_stripAbs hc),
    fun hc => h₂ ((State.containsLoanMut_stripAbs _ _ _).mp hc),
    fun hc => h₃ ((State.containsBorrowMut_stripAbs _ _ _).mp hc)⟩

theorem RewriteBorrowShr.stripAbs {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) (a : AbsId) :
    RewriteBorrowShr ℓ₀ ℓ₁ (Ω₁.stripAbs a) (Ω₂.stripAbs a) := by
  induction hrew with
  | refl => exact .refl _
  | @step Ωm Ω₂' h _ hlook hupd huniq ih =>
    by_cases heq : h.root.absId? = some a
    · exact .step ih (by simpa [Val.stripLoansShr] using State.lookup_stripAbs_eq heq hlook)
        (by simpa [Val.stripLoansShr] using State.update_stripAbs_eq heq hupd)
        ((Hole.uniqueAbsIn_stripAbs _ a h).mpr huniq)
    · exact .step ih (by rw [State.lookup_stripAbs_ne _ heq, hlook]) (State.update_stripAbs_ne heq hupd)
        (huniq.stripAbs_ne heq)

theorem RewriteBorrowShr.freshLoan_stripAbs_back {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State} {a : AbsId}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) {ℓ : Loan} (hne : ℓ ≠ ℓ₀)
    (hf : (Ω₂.stripAbs a).FreshLoan ℓ) : (Ω₁.stripAbs a).FreshLoan ℓ := by
  induction hrew with
  | refl => exact hf
  | step _ hlook hupd huniq ih =>
    exact ih (State.FreshLoan.stripAbs_of_update hlook hupd huniq
      (fun _ => by simp [Val.stripLoansShr, Val.containsLoan, hne, Ne.symm hne])
      (fun _ => by simp [Val.containsLoan, hne, Ne.symm hne]) hf)

theorem RewriteBorrowShr.containsLoanShr_of {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) {ℓ : Loan} (h : Ω₁.containsLoanShr ℓ) :
    Ω₂.containsLoanShr ℓ := by
  induction hrew with
  | refl => exact h
  | step _ hlook hupd huniq ih =>
    have hiff := IsZeroOf.iff_of_update_eq (valHoleAdditive_countLoanShr ℓ) hlook hupd huniq rfl
    rw [isZeroOf_countLoanShr_iff, isZeroOf_countLoanShr_iff] at hiff
    exact Classical.byContradiction fun hn => (hiff.mp hn) ih

theorem RewriteBorrowShr.findAbs?_perm {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) (a : AbsId) {A₁ : RegionAbs}
    (hA₁ : Ω₁.findAbs? a = some A₁) :
    ∃ A₂, Ω₂.findAbs? a = some A₂ ∧
      (A₁.vals.flatMap Val.allLoansShr).Perm (A₂.vals.flatMap Val.allLoansShr) := by
  induction hrew with
  | refl => exact ⟨A₁, hA₁, .refl _⟩
  | @step Ωm Ω₂' h _ hlook hupd huniq ih =>
    obtain ⟨Am, hAm, hpm⟩ := ih
    by_cases heq : h.root.absId? = some a
    · obtain ⟨A', hA', hp'⟩ := State.findAbs?_update_in_abs_perm heq hlook hupd hAm
      exact ⟨A', hA', hpm.trans (by simpa [Val.allLoansShr] using hp')⟩
    · exact ⟨Am, (State.findAbs?_of_update_ne_root_absId heq hupd).trans hAm, hpm⟩

theorem RewriteBorrowShrList.stripAbs {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) (a : AbsId) :
    RewriteBorrowShrList splits (Ω₁.stripAbs a) (Ω₂.stripAbs a) := by
  induction hrew with
  | nil => exact .nil _
  | cons hstep _ ih => exact .cons (hstep.stripAbs a) ih

theorem RewriteBorrowShrList.freshLoan_stripAbs_back {splits : List (Loan × Loan)}
    {Ω₁ Ω₂ : State} {a : AbsId}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) {ℓ : Loan} (hne : ∀ p ∈ splits, ℓ ≠ p.1)
    (hf : (Ω₂.stripAbs a).FreshLoan ℓ) : (Ω₁.stripAbs a).FreshLoan ℓ := by
  induction hrew with
  | nil => exact hf
  | @cons ℓ₀ ℓ₁ _ _ _ _ hstep _ ih =>
    exact hstep.freshLoan_stripAbs_back (hne (ℓ₀, ℓ₁) (.head _))
      (ih (fun p hp => hne p (.tail _ hp)) hf)

theorem RewriteBorrowShrList.containsLoanShr_of {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) {ℓ : Loan} (h : Ω₁.containsLoanShr ℓ) :
    Ω₂.containsLoanShr ℓ := by
  induction hrew with
  | nil => exact h
  | cons hstep _ ih => exact ih (hstep.containsLoanShr_of h)

theorem RewriteBorrowShrList.findAbs?_perm {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) (a : AbsId) {A₁ : RegionAbs}
    (hA₁ : Ω₁.findAbs? a = some A₁) :
    ∃ A₂, Ω₂.findAbs? a = some A₂ ∧
      (A₁.vals.flatMap Val.allLoansShr).Perm (A₂.vals.flatMap Val.allLoansShr) := by
  induction hrew generalizing A₁ with
  | nil => exact ⟨A₁, hA₁, .refl _⟩
  | cons hstep _ ih =>
    obtain ⟨Am, hAm, hpm⟩ := hstep.findAbs?_perm a hA₁
    obtain ⟨A₂, hA₂, hp₂⟩ := ih hAm
    exact ⟨A₂, hA₂, hpm.trans hp₂⟩

/-! ## Step C (cont.): `reborrowSharedBorrow` / `reborrowSharedLoan` with `a ≠ absId` -/

private theorem exists_findAbs?_of_lookup {Ω : State} {h : Hole} {a : AbsId} {w : Val}
    (heq : h.root.absId? = some a) (hlook : Ω.lookup h = some w) :
    ∃ A, Ω.findAbs? a = some A := by
  cases hf : Ω.findAbs? a with
  | some A => exact ⟨A, rfl⟩
  | none =>
    exfalso
    obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
    cases hr : h.root with
    | id i => rw [hr] at heq; simp [HoleRoot.absId?] at heq
    | abs absId idx =>
      rw [hr] at heq h_eq; simp only [HoleRoot.absId?, Option.some.injEq] at heq
      rw [heq, Hole.ofRoot] at h_eq; rw [h_eq] at hlook
      rw [State.lookup_append_none (by simp [State.lookup, hf])] at hlook; cases hlook

private theorem State.FreshLoan.of_pushAbs {Ω : State} {B : RegionAbs} {ℓ : Loan}
    (hf : (Ω.pushAbs B).FreshLoan ℓ) :
    Ω.FreshLoan ℓ ∧ ∀ w ∈ B.vals, w.containsLoan ℓ = Bool.false := by
  refine ⟨fun hc => hf ?_, fun w hw => ?_⟩
  · rcases hc with h | ⟨C, hC, hc⟩
    · exact Or.inl h
    · exact Or.inr ⟨C, List.mem_append_left _ hC, hc⟩
  · cases hc : w.containsLoan ℓ with
    | false => rfl
    | true =>
      exact absurd (Or.inr ⟨B, List.mem_append_right _ (List.mem_singleton_self B),
        List.any_eq_true.mpr ⟨w, hw, hc⟩⟩) hf

private theorem SharedReborrowVal.containsLoan_split {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} {ℓ : Loan}
    (hpart : SharedReborrowVal Ω v v_k v_f splits) (hc : v.containsLoan ℓ = Bool.true) :
    v_k.containsLoan ℓ = Bool.true ∨ v_f.containsLoan ℓ = Bool.true := by
  induction hpart with
  | lit _ | borrowShr _ => exact Or.inl hc
  | sym _ _ _ _ => exact Or.inl hc
  | left _ _ ih | right _ _ ih => exact ih hc
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_true] at hc ⊢
    rcases hc with h | h
    · rcases ih₀ h with h' | h' <;> simp [h']
    · rcases ih₁ h with h' | h' <;> simp [h']
  | loanShr_keep _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_true] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · rcases ih h with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr h'
  | loanShr_fresh _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_true] at hc ⊢
    rcases hc with h | h
    · exact Or.inr (Or.inl h)
    · rcases ih h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr h')
  | loanShr_split_keep _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_true] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · rcases ih h with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr (Or.inr h')
  | loanShr_split_fresh _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_true] at hc ⊢
    rcases hc with h | h
    · exact Or.inr (Or.inl h)
    · rcases ih h with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr (Or.inr h')

private theorem SharedReborrowVal.split_fst_containsLoanShr {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (hpart : SharedReborrowVal Ω v v_k v_f splits)
    {p : Loan × Loan} (hp : p ∈ splits) :
    v_k.containsLoanShr p.1 = Bool.true ∨ v_f.containsLoanShr p.1 = Bool.true := by
  induction hpart with
  | lit _ | borrowShr _ | sym _ _ _ _ => nomatch hp
  | left _ _ ih | right _ _ ih => exact ih hp
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Val.containsLoanShr, Bool.or_eq_true]
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · rcases ih₀ hp₀ with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
    · rcases ih₁ hp₁ with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
  | loanShr_keep _ ih =>
    rcases ih hp with h | h
    · exact Or.inl (by simp [Val.containsLoanShr, h])
    · exact Or.inr h
  | loanShr_fresh _ ih =>
    rcases ih hp with h | h
    · exact Or.inl h
    · exact Or.inr (by simp [Val.containsLoanShr, h])
  | loanShr_split_keep _ ih =>
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact Or.inl (by simp [Val.containsLoanShr])
    · rcases ih hp' with h | h
      · exact Or.inl (by simp [Val.containsLoanShr, h])
      · exact Or.inr (by simp [Val.containsLoanShr, h])
  | loanShr_split_fresh _ ih =>
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact Or.inr (by simp [Val.containsLoanShr])
    · rcases ih hp' with h | h
      · exact Or.inl (by simp [Val.containsLoanShr, h])
      · exact Or.inr (by simp [Val.containsLoanShr, h])

theorem endAbsWithLoans_comm_reborrowSharedBorrow_ne {Ω_l Ω₁ Ω₂ Ω_r Ω'_r : State}
    {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
    {splits : List (Loan × Loan)}
    {absId a : AbsId} {regions : List RegionVar}
    (hloan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr,
        ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hne : a ≠ absId)
    (hstep : IsEndAbsWithLoans a
      (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀, .loanShr ℓ₁ v_fresh] })
      Ω'_r) :
    ∃ Ω'_l, AtMostOneEndAbsSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  have hextract : ∀ ℓ,
      ((Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀, .loanShr ℓ₁ v_fresh] }).stripAbs a).FreshLoan ℓ →
      (Ω_r.stripAbs a).FreshLoan ℓ ∧ ℓ ≠ ℓ₀ ∧ v_fresh.containsLoan ℓ = Bool.false := by
    intro ℓ hf
    rw [State.stripAbs_pushAbs_ne _ (Ne.symm hne)] at hf
    obtain ⟨hf1, hB⟩ := hf.of_pushAbs
    have h0 := hB _ (.head _)
    have h1 := hB _ (.tail _ (.head _))
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at h0 h1
    refine ⟨hf1, fun e => ?_, h1.2⟩
    subst e; simp at h0
  have hfind_push : ∀ A, Ω_r.findAbs? a = some A →
      (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀, .loanShr ℓ₁ v_fresh] }).findAbs? a = some A := by
    intro A hA; rw [State.findAbs?_pushAbs_ne Ω_r hne]; exact hA
  have hlook₁ : Ω₁.lookup h_loan = some (.loanShr ℓ₀ v_keep) := State.lookup_of_update hupd
  have hne_root : h_loan.root.absId? ≠ some a := by
    intro heq
    obtain ⟨A₁, hA₁⟩ := exists_findAbs?_of_lookup heq hlook₁
    have hmem := mem_flatMap_allLoansShr_of_lookup hA₁ heq hlook₁
    obtain ⟨A₂, hA₂, hperm₁⟩ := hrew.findAbs?_perm a hA₁
    obtain ⟨A_r, hA_r, hperm₂⟩ := hrewSplits.findAbs?_perm a hA₂
    have hf := (hstep.stripFresh A_r (hfind_push A_r hA_r)).2 ℓ₀ (hperm₂.subset (hperm₁.subset hmem))
    exact (hextract ℓ₀ hf).2.1 rfl
  obtain ⟨A_st, hA_st, hrel_st, huniq_st, hId_st⟩ := hstep.stripAbs_step
  subst hId_st
  rw [State.stripAbs_pushAbs_ne _ (Ne.symm hne)] at hA_st hrel_st huniq_st
  have hloan_st : (Ω_l.stripAbs A_st.absId).lookup h_loan = some (.loanShr ℓ₀ v) := by
    rw [State.lookup_stripAbs_ne Ω_l hne_root, hloan]
  obtain ⟨Ω'_l, hs_l, hrel'⟩ := endAbstraction_comm_reborrowSharedBorrow hloan_st
    (hpart.mono_freshSym (fun σ hσ => (State.freshSym_stripAbs _ _ σ).mpr hσ))
    (hfreshLoan.stripAbs _) ((State.freshAbsId_stripAbs _ _ _).mpr hfreshAbs)
    (State.update_stripAbs_ne hne_root hupd) (hrew.stripAbs _) hnodupInner
    (fun Ω_c hc ℓ' hℓ' => hnoOuter_stripAbs_ne hloan hne_root
      (fun Ω_c' hc' => huniqInner Ω_c' hc' ℓ' hℓ') Ω_c hc)
    (huniq.stripAbs_ne hne_root)
    (fun p hp => (hfreshSplits p hp).stripAbs _) hneSplits hnodupSplits (hrewSplits.stripAbs _)
    hA_st hrel_st huniq_st
  have hfind_eq : Ω₁.findAbs? A_st.absId = Ω_l.findAbs? A_st.absId :=
    State.findAbs?_of_update_ne_root_absId hne_root hupd
  have huniqA_l : Ω_l.UniqueAbsAt A_st.absId :=
    (State.uniqueAbsAt_stripAbs Ω_l _ _).mp hs_l.uniqueAbsAt
  have hlook₁_st : (Ω₁.stripAbs A_st.absId).lookup h_loan = some (.loanShr ℓ₀ v_keep) := by
    rw [State.lookup_stripAbs_ne Ω₁ hne_root, hlook₁]
  refine ⟨Ω'_l, .ofEndAbs (isEndAbsWithLoans_of_stripAbs hs_l (fun A hA => ?_)), hrel'⟩
  obtain ⟨A_m, hA_m, hperm₁⟩ := hrew.findAbs?_perm _ (hfind_eq.trans hA)
  obtain ⟨A₂, hA₂, hperm₂⟩ := hrewSplits.findAbs?_perm _ hA_m
  have hperm := hperm₁.trans hperm₂
  obtain ⟨hn, hf⟩ := hstep.stripFresh A₂ (hfind_push A₂ hA₂)
  refine ⟨hperm.nodup_iff.mpr hn, fun ℓ hℓ => ?_⟩
  obtain ⟨hfr, hne0, hvf⟩ := hextract ℓ (hf ℓ (hperm.subset hℓ))
  have hne_splits : ∀ p ∈ splits, ℓ ≠ p.1 := by
    intro p hp heq
    subst heq
    rcases hpart.split_fst_containsLoanShr hp with hvk_c | hvf_c
    · have hc₁ : (Ω₁.stripAbs A_st.absId).containsLoanShr p.1 :=
        State.containsLoanShr_of_lookup_val hlook₁_st (by simp [Val.containsLoanShr, hvk_c])
      have hc_r : (Ω_r.stripAbs A_st.absId).containsLoanShr p.1 :=
        (hrewSplits.stripAbs _).containsLoanShr_of ((hrew.stripAbs _).containsLoanShr_of hc₁)
      exact hfr (State.containsLoan_of_containsLoanShr hc_r)
    · have hc_f := Val.containsLoan_of_containsLoanShr hvf_c
      rw [hvf] at hc_f; cases hc_f
  have hf₂ := hrewSplits.freshLoan_stripAbs_back hne_splits hfr
  have hf₁ := hrew.freshLoan_stripAbs_back hne0 hf₂
  have hvk := hf₁.containsLoan_false_of_lookup hlook₁_st
  simp only [Val.containsLoan, Bool.or_eq_false_iff] at hvk
  have hv : v.containsLoan ℓ = Bool.false := by
    cases hc : v.containsLoan ℓ with
    | false => rfl
    | true =>
      rcases hpart.containsLoan_split hc with h | h
      · rw [hvk.2] at h; cases h
      · rw [hvf] at h; cases h
  have hf_l := State.FreshLoan.stripAbs_of_update hloan hupd huniq (fun h => absurd h hne_root)
    (fun _ => by simp only [Val.containsLoan, Bool.or_eq_false_iff]; exact ⟨hvk.1, hv⟩) hf₁
  exact (State.freshLoan_stripAbs_iff huniqA_l hA).mp hf_l

theorem RewriteBorrowShrRes.stripAbs {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) (a : AbsId) :
    RewriteBorrowShrRes ℓ₀ ℓ₁ (Ω₁.stripAbs a) (Ω₂.stripAbs a) := by
  induction hrew with
  | refl => exact .refl _
  | @stepShr Ωm Ω₂' h _ hlook hupd huniq ih =>
    by_cases heq : h.root.absId? = some a
    · exact .stepShr ih (by simpa [Val.stripLoansShr] using State.lookup_stripAbs_eq heq hlook)
        (by simpa [Val.stripLoansShr] using State.update_stripAbs_eq heq hupd)
        ((Hole.uniqueAbsIn_stripAbs _ a h).mpr huniq)
    · exact .stepShr ih (by rw [State.lookup_stripAbs_ne _ heq, hlook])
        (State.update_stripAbs_ne heq hupd) (huniq.stripAbs_ne heq)
  | @stepRes Ωm Ω₂' h _ hlook hupd huniq ih =>
    by_cases heq : h.root.absId? = some a
    · exact .stepRes ih (by simpa [Val.stripLoansShr] using State.lookup_stripAbs_eq heq hlook)
        (by simpa [Val.stripLoansShr] using State.update_stripAbs_eq heq hupd)
        ((Hole.uniqueAbsIn_stripAbs _ a h).mpr huniq)
    · exact .stepRes ih (by rw [State.lookup_stripAbs_ne _ heq, hlook])
        (State.update_stripAbs_ne heq hupd) (huniq.stripAbs_ne heq)

theorem RewriteBorrowShrRes.freshLoan_stripAbs_back {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State} {a : AbsId}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) {ℓ : Loan} (hne : ℓ ≠ ℓ₀)
    (hf : (Ω₂.stripAbs a).FreshLoan ℓ) : (Ω₁.stripAbs a).FreshLoan ℓ := by
  induction hrew with
  | refl => exact hf
  | stepShr _ hlook hupd huniq ih =>
    exact ih (State.FreshLoan.stripAbs_of_update hlook hupd huniq
      (fun _ => by simp [Val.stripLoansShr, Val.containsLoan, hne, Ne.symm hne])
      (fun _ => by simp [Val.containsLoan, hne, Ne.symm hne]) hf)
  | stepRes _ hlook hupd huniq ih =>
    exact ih (State.FreshLoan.stripAbs_of_update hlook hupd huniq
      (fun _ => by simp [Val.stripLoansShr, Val.containsLoan, hne, Ne.symm hne])
      (fun _ => by simp [Val.containsLoan, hne, Ne.symm hne]) hf)

theorem RewriteBorrowShrRes.containsLoanShr_of {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) {ℓ : Loan} (h : Ω₁.containsLoanShr ℓ) :
    Ω₂.containsLoanShr ℓ := by
  induction hrew with
  | refl => exact h
  | stepShr _ hlook hupd huniq ih =>
    have hiff := IsZeroOf.iff_of_update_eq (valHoleAdditive_countLoanShr ℓ) hlook hupd huniq rfl
    rw [isZeroOf_countLoanShr_iff, isZeroOf_countLoanShr_iff] at hiff
    exact Classical.byContradiction fun hn => (hiff.mp hn) ih
  | stepRes _ hlook hupd huniq ih =>
    have hiff := IsZeroOf.iff_of_update_eq (valHoleAdditive_countLoanShr ℓ) hlook hupd huniq rfl
    rw [isZeroOf_countLoanShr_iff, isZeroOf_countLoanShr_iff] at hiff
    exact Classical.byContradiction fun hn => (hiff.mp hn) ih

theorem RewriteBorrowShrRes.findAbs?_perm {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) (a : AbsId) {A₁ : RegionAbs}
    (hA₁ : Ω₁.findAbs? a = some A₁) :
    ∃ A₂, Ω₂.findAbs? a = some A₂ ∧
      (A₁.vals.flatMap Val.allLoansShr).Perm (A₂.vals.flatMap Val.allLoansShr) := by
  induction hrew with
  | refl => exact ⟨A₁, hA₁, .refl _⟩
  | @stepShr Ωm Ω₂' h _ hlook hupd huniq ih =>
    obtain ⟨Am, hAm, hpm⟩ := ih
    by_cases heq : h.root.absId? = some a
    · obtain ⟨A', hA', hp'⟩ := State.findAbs?_update_in_abs_perm heq hlook hupd hAm
      exact ⟨A', hA', hpm.trans (by simpa [Val.allLoansShr] using hp')⟩
    · exact ⟨Am, (State.findAbs?_of_update_ne_root_absId heq hupd).trans hAm, hpm⟩
  | @stepRes Ωm Ω₂' h _ hlook hupd huniq ih =>
    obtain ⟨Am, hAm, hpm⟩ := ih
    by_cases heq : h.root.absId? = some a
    · obtain ⟨A', hA', hp'⟩ := State.findAbs?_update_in_abs_perm heq hlook hupd hAm
      exact ⟨A', hA', hpm.trans (by simpa [Val.allLoansShr] using hp')⟩
    · exact ⟨Am, (State.findAbs?_of_update_ne_root_absId heq hupd).trans hAm, hpm⟩

theorem endAbsWithLoans_comm_reborrowSharedLoan_ne {Ω_l Ω₁ Ω₂ Ω₃ Ω'_r : State}
    {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
    {splits : List (Loan × Loan)}
    {absId a : AbsId} {regions : List RegionVar}
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr,
        ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃)
    (hne : a ≠ absId)
    (hstep : IsEndAbsWithLoans a
      (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] })
      Ω'_r) :
    ∃ Ω'_l, AtMostOneEndAbsSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  have hextract : ∀ ℓ,
      ((Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).stripAbs a).FreshLoan ℓ →
      (Ω₃.stripAbs a).FreshLoan ℓ ∧ ℓ ≠ ℓ₁ ∧ ℓ ≠ ℓ₀ ∧ v_keep.containsLoan ℓ = Bool.false := by
    intro ℓ hf
    rw [State.stripAbs_pushAbs_ne _ (Ne.symm hne)] at hf
    obtain ⟨hf1, hB⟩ := hf.of_pushAbs
    have h0 := hB _ (.head _)
    have h1 := hB _ (.tail _ (.head _))
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at h0 h1
    refine ⟨hf1, fun e => ?_, fun e => ?_, h1.2⟩
    · subst e; simp at h0
    · subst e; simp at h1
  have hfind_push : ∀ A, Ω₃.findAbs? a = some A →
      (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).findAbs? a = some A := by
    intro A hA; rw [State.findAbs?_pushAbs_ne Ω₃ hne]; exact hA
  have hlook₁ : Ω₁.lookup h_loan = some (.loanShr ℓ₁ v_fresh) := State.lookup_of_update hupd
  have hne_root : h_loan.root.absId? ≠ some a := by
    intro heq
    obtain ⟨A₁, hA₁⟩ := exists_findAbs?_of_lookup heq hlook₁
    have hmem := mem_flatMap_allLoansShr_of_lookup hA₁ heq hlook₁
    obtain ⟨A₂, hA₂, hperm₁⟩ := hrew.findAbs?_perm a hA₁
    obtain ⟨A_r, hA_r, hperm₂⟩ := hrewSplits.findAbs?_perm a hA₂
    have hf := (hstep.stripFresh A_r (hfind_push A_r hA_r)).2 ℓ₁ (hperm₂.subset (hperm₁.subset hmem))
    exact (hextract ℓ₁ hf).2.1 rfl
  obtain ⟨A_st, hA_st, hrel_st, huniq_st, hId_st⟩ := hstep.stripAbs_step
  subst hId_st
  rw [State.stripAbs_pushAbs_ne _ (Ne.symm hne)] at hA_st hrel_st huniq_st
  have hlook_st : (Ω_l.stripAbs A_st.absId).lookup h_loan = some (.loanShr ℓ₀ v) := by
    rw [State.lookup_stripAbs_ne Ω_l hne_root, hlook]
  have hnoMut_st : Ω₁.stripAbs A_st.absId = Ω₂.stripAbs A_st.absId ∨
      (¬ (Ω₂.stripAbs A_st.absId).containsBorrowShrRes ℓ₀ →
        (Ω₂.stripAbs A_st.absId).FreshLoan ℓ₀) := by
    rcases hnoMut with hEq | himp
    · exact Or.inl (hEq ▸ rfl)
    · exact Or.inr fun hnb =>
        (himp (fun hb => hnb ((State.containsBorrowShrRes_stripAbs _ _ _).mpr hb))).stripAbs _
  obtain ⟨Ω'_l, hs_l, hrel'⟩ := endAbstraction_comm_reborrowSharedLoan hlook_st
    (hpart.mono_freshSym (fun σ hσ => (State.freshSym_stripAbs _ _ σ).mpr hσ))
    (hfreshLoan.stripAbs _) ((State.freshAbsId_stripAbs _ _ _).mpr hfreshAbs)
    (State.update_stripAbs_ne hne_root hupd)
    (fun hc => hnoLoanShr (State.containsLoanShr_of_stripAbs hc))
    (hrew.stripAbs _) hnoMut_st hnodupInner
    (fun Ω_c hc ℓ' hℓ' => hnoOuter_stripAbs_ne hlook hne_root
      (fun Ω_c' hc' => huniqInner Ω_c' hc' ℓ' hℓ') Ω_c hc)
    (huniq.stripAbs_ne hne_root)
    (fun p hp => (hfreshSplits p hp).stripAbs _) hneSplits hnodupSplits (hrewSplits.stripAbs _)
    hA_st hrel_st huniq_st
  have hfind_eq : Ω₁.findAbs? A_st.absId = Ω_l.findAbs? A_st.absId :=
    State.findAbs?_of_update_ne_root_absId hne_root hupd
  have huniqA_l : Ω_l.UniqueAbsAt A_st.absId :=
    (State.uniqueAbsAt_stripAbs Ω_l _ _).mp hs_l.uniqueAbsAt
  have hlook₁_st : (Ω₁.stripAbs A_st.absId).lookup h_loan = some (.loanShr ℓ₁ v_fresh) := by
    rw [State.lookup_stripAbs_ne Ω₁ hne_root, hlook₁]
  refine ⟨Ω'_l, .ofEndAbs (isEndAbsWithLoans_of_stripAbs hs_l (fun A hA => ?_)), hrel'⟩
  obtain ⟨A_m, hA_m, hperm₁⟩ := hrew.findAbs?_perm _ (hfind_eq.trans hA)
  obtain ⟨A₃, hA₃, hperm₂⟩ := hrewSplits.findAbs?_perm _ hA_m
  have hperm := hperm₁.trans hperm₂
  obtain ⟨hn, hf⟩ := hstep.stripFresh A₃ (hfind_push A₃ hA₃)
  refine ⟨hperm.nodup_iff.mpr hn, fun ℓ hℓ => ?_⟩
  obtain ⟨hfr, _, hne0, hvk⟩ := hextract ℓ (hf ℓ (hperm.subset hℓ))
  have hne_splits : ∀ p ∈ splits, ℓ ≠ p.1 := by
    intro p hp heq
    subst heq
    rcases hpart.split_fst_containsLoanShr hp with hvk_c | hvf_c
    · have hc_k := Val.containsLoan_of_containsLoanShr hvk_c
      rw [hvk] at hc_k; cases hc_k
    · have hc₁ : (Ω₁.stripAbs A_st.absId).containsLoanShr p.1 :=
        State.containsLoanShr_of_lookup_val hlook₁_st (by simp [Val.containsLoanShr, hvf_c])
      have hc_r : (Ω₃.stripAbs A_st.absId).containsLoanShr p.1 :=
        (hrewSplits.stripAbs _).containsLoanShr_of ((hrew.stripAbs _).containsLoanShr_of hc₁)
      exact hfr (State.containsLoan_of_containsLoanShr hc_r)
  have hf₂ := hrewSplits.freshLoan_stripAbs_back hne_splits hfr
  have hf₁ := hrew.freshLoan_stripAbs_back hne0 hf₂
  have hvf := hf₁.containsLoan_false_of_lookup hlook₁_st
  simp only [Val.containsLoan, Bool.or_eq_false_iff] at hvf
  have hv : v.containsLoan ℓ = Bool.false := by
    cases hc : v.containsLoan ℓ with
    | false => rfl
    | true =>
      rcases hpart.containsLoan_split hc with h | h
      · rw [hvk] at h; cases h
      · rw [hvf.2] at h; cases h
  have hf_l := State.FreshLoan.stripAbs_of_update hlook hupd huniq (fun h => absurd h hne_root)
    (fun _ => by
      simp only [Val.containsLoan, Bool.or_eq_false_iff]
      exact ⟨by simpa using hne0, hv⟩) hf₁
  exact (State.freshLoan_stripAbs_iff huniqA_l hA).mp hf_l

/-! ## Step C (cont.): `mergeAbs` with `a ≠ A_m.absId` -/

private theorem MergeAbs.containsLoan_cases {A₀ A₁ A : RegionAbs} (hmerge : MergeAbs A₀ A₁ A)
    {ℓ : Loan} :
    ∀ w ∈ A₀.vals ++ A₁.vals, w.containsLoan ℓ = Bool.true →
      A.containsLoan ℓ = Bool.true ∨ A₀.containsLoanMut ℓ = Bool.true := by
  induction hmerge with
  | union A₀ A₁ absId =>
    intro w hw hc
    exact Or.inl (List.any_eq_true.mpr ⟨w, hw, hc⟩)
  | @mutCancel A₀ A₁ A ℓ' τ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ ih =>
    intro w hw hc
    have hlm : A₀.containsLoanMut ℓ' = Bool.true :=
      List.any_eq_true.mpr ⟨.loanMut ℓ' τ, by rw [hvals₀]; simp, by simp [Val.containsLoanMut]⟩
    have hsub : ({ A₀ with vals := pre₀ ++ suf₀ } : RegionAbs).containsLoanMut ℓ = Bool.true →
        A₀.containsLoanMut ℓ = Bool.true := by
      intro h
      obtain ⟨x, hx, hxc⟩ := List.any_eq_true.mp h
      refine List.any_eq_true.mpr ⟨x, ?_, hxc⟩
      rw [hvals₀]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inr hx
    rw [hvals₀, hvals₁] at hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with ((h | rfl) | h) | ((h | rfl) | h)
    · rcases ih w (by simp [h]) hc with h' | h'
      · exact Or.inl h'
      · exact Or.inr (hsub h')
    · simp only [Val.containsLoan, beq_iff_eq] at hc; subst hc; exact Or.inr hlm
    · rcases ih w (by simp [h]) hc with h' | h'
      · exact Or.inl h'
      · exact Or.inr (hsub h')
    · rcases ih w (by simp [h]) hc with h' | h'
      · exact Or.inl h'
      · exact Or.inr (hsub h')
    · simp only [Val.containsLoan, Bool.or_false, beq_iff_eq] at hc; subst hc; exact Or.inr hlm
    · rcases ih w (by simp [h]) hc with h' | h'
      · exact Or.inl h'
      · exact Or.inr (hsub h')
  | @sharedCancel A₀ A₁ A ℓ' v pre₁ suf₁ hloan hvals₁ _ ih =>
    intro w hw hc
    rw [List.mem_append, hvals₁] at hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with h | (h | rfl) | h
    · exact ih w (List.mem_append_left _ h) hc
    · exact ih w (List.mem_append_right _ (by simp [h])) hc
    · simp only [Val.containsLoan, beq_iff_eq] at hc; subst hc
      exact ih _ (List.mem_append_left _ hloan) (by simp [Val.containsLoan])
    · exact ih w (List.mem_append_right _ (by simp [h])) hc

theorem endAbsWithLoans_comm_mergeAbs_ne {Ω_l Ω'_r : State} {A₀ A₁ A_m : RegionAbs} {a : AbsId}
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀)
    (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId)
    (hmerge : MergeAbs A₀ A₁ A_m)
    (huniq₀ : Ω_l.UniqueAbsAt A₀.absId)
    (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
    (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A_m.absId)
    (hnoDupShr : ∀ ℓ : Loan,
      A₁.containsBorrowShrRes ℓ = Bool.true → A_m.containsBorrowShrRes ℓ = Bool.false →
        ¬ ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ)
    (hnoDupMut : ∀ ℓ : Loan,
      A₀.containsLoanMut ℓ = Bool.true → A_m.containsLoanMut ℓ = Bool.false →
        ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A_m.containsLoan ℓ = Bool.false)
    (hne_m : a ≠ A_m.absId)
    (hstep : IsEndAbsWithLoans a (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A_m) Ω'_r) :
    ∃ Ω'_l, IsEndAbsWithLoans a Ω_l Ω'_l ∧ StateRelM 1 Ω'_l Ω'_r := by
  have hfind_push : (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A_m).findAbs? a =
      ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).findAbs? a :=
    State.findAbs?_pushAbs_ne _ hne_m
  obtain ⟨A, hA_r⟩ : ∃ A, (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A_m).findAbs? a = some A := by
    cases hstep.to_canEndAbsWithLoans with
    | @mk A hA _ _ _ _ => exact ⟨A, hA⟩
  have hA_rem : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).findAbs? a = some A := hfind_push ▸ hA_r
  have hne₁ : a ≠ A₁.absId := fun hEq => by
    rw [hEq, State.findAbs?_removeAbs_self] at hA_rem; cases hA_rem
  have hne₀ : a ≠ A₀.absId := fun hEq => by
    rw [State.findAbs?_removeAbs_ne _ hne₁, hEq, State.findAbs?_removeAbs_self] at hA_rem
    cases hA_rem
  have hA_l : Ω_l.findAbs? a = some A := by
    rwa [State.findAbs?_removeAbs_ne _ hne₁, State.findAbs?_removeAbs_ne _ hne₀] at hA_rem
  obtain ⟨A_st, hA_st, hrel_st, huniq_st, hId_st⟩ := hstep.stripAbs_step
  subst hId_st
  rw [State.stripAbs_pushAbs_ne _ (Ne.symm hne_m), State.stripAbs_removeAbs_comm,
    State.stripAbs_removeAbs_comm] at hA_st hrel_st huniq_st
  have hcomm : ((Ω_l.stripAbs A_st.absId).removeAbs A₀.absId).removeAbs A₁.absId =
      ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).stripAbs A_st.absId := by
    rw [State.stripAbs_removeAbs_comm, State.stripAbs_removeAbs_comm]
  obtain ⟨Ω'_l, hs_l, hrel'⟩ := endAbstraction_comm_mergeAbs_ne
    (by rw [State.findAbs?_stripAbs_ne Ω_l (Ne.symm hne₀), hA₀])
    (by rw [State.findAbs?_stripAbs_ne Ω_l (Ne.symm hne₁), hA₁]) hne hmerge
    ((State.uniqueAbsAt_stripAbs Ω_l _ _).mpr huniq₀)
    ((State.uniqueAbsAt_stripAbs Ω_l _ _).mpr huniq₁)
    (by rw [hcomm]; exact (State.freshAbsId_stripAbs _ _ _).mpr hfreshAbs)
    (fun ℓ h₁ h₂ hc => hnoDupShr ℓ h₁ h₂ (State.containsLoanShr_of_stripAbs (hcomm ▸ hc)))
    (fun ℓ h₁ h₂ => by
      obtain ⟨hf, hc⟩ := hnoDupMut ℓ h₁ h₂
      exact ⟨hcomm ▸ hf.stripAbs _, hc⟩)
    hne_m hA_st hrel_st huniq_st
  refine ⟨Ω'_l, lift_isEndAbsWithLoans_unchanged hstep hs_l (hfind_push.trans
    (by rw [State.findAbs?_removeAbs_ne _ hne₁, State.findAbs?_removeAbs_ne _ hne₀]))
    (fun A' hA' ℓ hℓ hf => ?_), hrel'⟩
  rw [hA_l] at hA'; injection hA' with hEq; subst hEq
  have hA_rem_mem : A ∈ ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs :=
    List.mem_of_find?_eq_some hA_rem
  have hnotFresh_rem : ¬ ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ := by
    intro hfr
    obtain ⟨w, hw, hwl⟩ := List.mem_flatMap.mp hℓ
    have hc := Val.containsLoan_of_containsLoanShr (Val.mem_allLoansShr_iff.mp hwl)
    rw [hfr.containsLoan_false_of_mem_abs hA_rem_mem hw] at hc; cases hc
  have hAm_mem : A_m ∈ ((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A_m).removeAbs
      A_st.absId).abs := by
    rw [State.removeAbs_pushAbs_ne _ (Ne.symm hne_m)]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have hAm_false : A_m.containsLoan ℓ = Bool.false := by
    cases hc : A_m.containsLoan ℓ with
    | false => rfl
    | true => exact absurd (Or.inr ⟨A_m, hAm_mem, hc⟩) hf
  have hlost : ∀ w ∈ A₀.vals ++ A₁.vals, w.containsLoan ℓ = Bool.false := by
    intro w hw
    cases hc : w.containsLoan ℓ with
    | false => rfl
    | true =>
      exfalso
      rcases hmerge.containsLoan_cases w hw hc with h | h
      · rw [hAm_false] at h; cases h
      · cases hm : A_m.containsLoanMut ℓ with
        | true =>
          have := RegionAbs.containsLoan_of_containsLoanMut hm
          rw [hAm_false] at this; cases this
        | false => exact hnotFresh_rem (hnoDupMut ℓ h hm).1
  rintro (h | ⟨B, hB, hc⟩)
  · exact hf (Or.inl h)
  · obtain ⟨hB_mem, hBa⟩ := List.mem_filter.mp hB
    by_cases hB0 : B.absId = A₀.absId
    · have hEq := eq_of_findAbs?_local huniq₀ hA₀ B hB_mem hB0
      subst hEq
      obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
      rw [hlost w (List.mem_append_left _ hw)] at hwc; cases hwc
    · by_cases hB1 : B.absId = A₁.absId
      · have hEq := eq_of_findAbs?_local huniq₁ hA₁ B hB_mem hB1
        subst hEq
        obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
        rw [hlost w (List.mem_append_right _ hw)] at hwc; cases hwc
      · refine hf (Or.inr ⟨B, ?_, hc⟩)
        rw [State.removeAbs_pushAbs_ne _ (Ne.symm hne_m)]
        refine List.mem_append_left _ (List.mem_filter.mpr ⟨?_, hBa⟩)
        exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hB_mem, bne_iff_ne.mpr hB0⟩,
          bne_iff_ne.mpr hB1⟩

/-! ## Step E: Main Induction and `Reorg.endAbstraction_edge_holds` -/

private theorem State.containsBorrowShrRes_of_lookup_val' {Ω : State} {h : Hole} {v : Val}
    {ℓ : Loan} (hlook : Ω.lookup h = some v) (hcon : v.containsBorrowShrRes ℓ = Bool.true) :
    Ω.containsBorrowShrRes ℓ := by
  induction h generalizing v with
  | id i => exact Or.inl ⟨i, v, hlook, hcon⟩
  | abs absId idx =>
    simp only [State.lookup] at hlook
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hlook
    | some A =>
      simp only [hfind] at hlook
      exact Or.inr ⟨A, List.mem_of_find?_eq_some hfind,
        List.any_eq_true.mpr ⟨v, List.mem_of_getElem? hlook, hcon⟩⟩
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i u₀ u₁ hp; cases hlook; exact ih hp (by simp [Val.containsBorrowShrRes, hcon])
    · split at hlook <;> try contradiction
      rename_i u₀ u₁ hp; cases hlook; exact ih hp (by simp [Val.containsBorrowShrRes, hcon])
    · split at hlook <;> try contradiction
      rename_i u₀ τ₁ hp; cases hlook; exact ih hp (by simp [Val.containsBorrowShrRes, hcon])
    · split at hlook <;> try contradiction
      rename_i u₀ τ₀ hp; cases hlook; exact ih hp (by simp [Val.containsBorrowShrRes, hcon])
    · split at hlook <;> try contradiction
      rename_i ℓ₀ u₀ hp; cases hlook; exact ih hp (by simp [Val.containsBorrowShrRes, hcon])
    · split at hlook <;> try contradiction
      rename_i ℓ₀ u₀ hp; cases hlook; exact ih hp (by simp [Val.containsBorrowShrRes, hcon])

private theorem borrowShr_lookup_hasLoan {Ω : State} (hΩ : Ω.WF) (ℓ : Loan)
    (hex : ∃ h, Ω.lookup h = some (.borrowShr ℓ)) : Ω.containsLoanShr ℓ := by
  obtain ⟨h, hlook⟩ := hex
  exact hΩ.borrowShrResHasLoan ℓ
    (State.containsBorrowShrRes_of_lookup_val' hlook (by simp [Val.containsBorrowShrRes]))

theorem AtMostOneEndAbsSeq.toReorg {Ω Ω' : State}
    (h : AtMostOneEndAbsSeq Ω Ω') : Reorg .llbcPlus Ω Ω' :=
  h.toEndAbsOrLoanSeq.toReorg

/-- Commute a single `IsEndAbsWithLoans` step across a `mergeAbs`-free `StateRelM 0`. -/
theorem endAbsWithLoans_comm_stateRelM_zero {m : Nat} {Ω_l Ω_r : State}
    (hrel : StateRelM m Ω_l Ω_r) (hm : m = 0) (hΩ_l : Ω_l.WF) {a : AbsId} {Ω'_r : State}
    (hstep : IsEndAbsWithLoans a Ω_r Ω'_r) :
    ∃ Ω'_l, AtMostOneEndAbsSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  induction hrel generalizing a Ω'_r with
  | refl Ω => exact ⟨Ω'_r, .ofEndAbs hstep, .refl _⟩
  | @trans m₁ m₂ Ω₀ Ω₁ Ω₂ h₁ h₂ ih₁ ih₂ =>
    have hm₁ : m₁ = 0 := by omega
    have hm₂ : m₂ = 0 := by omega
    subst hm₁ hm₂
    have hΩ₁ : Ω₁.WF := h₁.preserves_wf hΩ_l
    obtain ⟨X, hx, hrelX⟩ := ih₂ rfl hΩ₁ hstep
    cases hx with
    | post hp =>
      obtain ⟨Y, hp', hrelY⟩ := PostEndAbsSeq.comm_stateRelM hΩ_l h₁ hp
      exact ⟨Y, .post hp', StateRelM.trans₀ hrelY hrelX⟩
    | oneAbs hb hp =>
      obtain ⟨Z, hz, hrelZ⟩ := ih₁ rfl hΩ_l hb
      have hΩZ : Z.WF := Reorg.preserves_wf hΩ_l hz.toReorg
      obtain ⟨W, hpW, hrelW⟩ := PostEndAbsSeq.comm_stateRelM hΩZ hrelZ hp
      exact ⟨W, hz.appendPost hpW, StateRelM.trans₀ hrelW hrelX⟩
  | @toSymbolic _ _ h _ _ _ hlook hplain hfresh hupd hsize hty huniq =>
    by_cases heq : h.root.absId? = some a
    · exact endAbsWithLoans_comm_toSymbolic_in_abs hlook hplain hfresh hupd hsize hty huniq heq hstep
    · exact endAbsWithLoans_comm_toSymbolic_ne hlook hplain hfresh hupd hsize hty huniq heq hstep
  | moveValue hlook hnoOuter hnotInBor hnotInAbs hupd hfresh hsize =>
    exact endAbsWithLoans_comm_moveValue hlook hnoOuter hnotInBor hnotInAbs hupd hfresh hsize hstep
  | @toAbs _ _ _ As hlook htoAbs hnodup hfresh =>
    by_cases hne : ∀ B ∈ As, B.absId ≠ a
    · exact endAbsWithLoans_comm_toAbs_not_mem hlook htoAbs hnodup hfresh hne hstep
    · exact endAbsWithLoans_comm_toAbs_mem hlook htoAbs hnodup hfresh hne (hΩ_l.envIsEnvVal _ _ hlook) hstep
  | mergeAbs => exact absurd hm (by decide)
  | clearAbs hA hempty huniq => exact endAbsWithLoans_comm_clearAbs hA hempty huniq hstep
  | freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs =>
    exact endAbsWithLoans_comm_freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize hnotInShr
      hnotInAbs hstep
  | @freshSharedLoan _ _ h _ _ hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr =>
    by_cases heq : h.root.absId? = some a
    · exact endAbsWithLoans_comm_freshSharedLoan_eq hlook hupd huniq heq hstep
    · exact endAbsWithLoans_comm_freshSharedLoan_ne hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr heq hstep
  | @reborrowMutBorrow _ _ h _ _ _ _ _ hlook hfreshLoan hupd hfreshAnon hsize huniq =>
    by_cases heq : h.root.absId? = some a
    · exact endAbsWithLoans_comm_reborrowMutBorrow_in_abs hlook hfreshLoan hupd hfreshAnon hsize
        huniq heq hstep
    · exact endAbsWithLoans_comm_reborrowMutBorrow_ne hlook hfreshLoan hupd hfreshAnon hsize huniq
        heq hstep
  | freshSharedBorrow hlook hfreshAnon =>
    exact endAbsWithLoans_comm_freshSharedBorrow hlook hfreshAnon hstep
  | @reborrowSharedLoan _ _ _ _ _ _ _ _ _ _ _ absId _ hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr
      hrew hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    by_cases hEq : a = absId
    · obtain ⟨Ω'_l, hseq, hrel'⟩ := endAbsWithLoans_comm_reborrowSharedLoan_eq hΩ_l
        (borrowShr_lookup_hasLoan hΩ_l) hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut
        hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits hEq hstep
      exact ⟨Ω'_l, .post hseq.toPostEndAbsSeq, hrel'⟩
    · exact endAbsWithLoans_comm_reborrowSharedLoan_ne hlook hpart hfreshLoan hfreshAbs hupd
        hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq
        hfreshSplits hneSplits hnodupSplits hrewSplits hEq hstep
  | @absEndSharedLoan _ _ h _ _ hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    by_cases heq : h.root.absId? = some a
    · exact endAbsWithLoans_comm_absEndSharedLoan_eq heq hlook hnoBor hupd hfreshLoan huniq hstep
    · exact endAbsWithLoans_comm_absEndSharedLoan_ne hinAbs hlook hnoBor hupd hfreshLoan huniq heq
        hstep
  | @absEndDupSharedBorrow _ A _ _ _ hA hvals hloan huniq =>
    by_cases hEq : a = A.absId
    · exact endAbsWithLoans_comm_absEndDupSharedBorrow_eq hA hvals hloan huniq hEq hstep
    · exact endAbsWithLoans_comm_absEndDupSharedBorrow_ne hA hvals hloan huniq hEq hstep
  | @reborrowSharedBorrow _ _ _ _ _ _ _ _ _ _ _ absId _ hloan hpart hfreshLoan hfreshAbs hupd hrew
      hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    by_cases hEq : a = absId
    · obtain ⟨Ω'_l, hseq, hrel'⟩ := endAbsWithLoans_comm_reborrowSharedBorrow_eq hΩ_l
        (borrowShr_lookup_hasLoan hΩ_l) hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner
        huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits hEq hstep
      exact ⟨Ω'_l, .post hseq.toPostEndAbsSeq, hrel'⟩
    · exact endAbsWithLoans_comm_reborrowSharedBorrow_ne hloan hpart hfreshLoan hfreshAbs hupd hrew
        hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits hEq hstep
  | absClearValue hA hplain hvals huniq =>
    exact endAbsWithLoans_comm_absClearValue hA hplain hvals huniq hstep
  | absDeconstructPair hA hvals hplain₀ hplain₁ huniq =>
    exact endAbsWithLoans_comm_absDeconstructPair hA hvals hplain₀ hplain₁ huniq hstep
  | absDeconstructSum hA hw hvals hplain huniq =>
    exact endAbsWithLoans_comm_absDeconstructSum hA hw hvals hplain huniq hstep
  | anonValue hfreshAnon hclear => exact endAbsWithLoans_comm_anonValue hfreshAnon hclear hstep
  | absPerm hA hperm huniq => exact endAbsWithLoans_comm_absPerm hA hperm huniq hstep
  | substLoan hfresh hvalid => exact endAbsWithLoans_comm_substLoan hfresh hvalid hstep

/-- A single `Le-MergeAbs` step. -/
inductive MergeAbsStep : State → State → Prop where
  | mk {Ω_l : State} {A₀ A₁ A : RegionAbs}
      (hA₀ : Ω_l.findAbs? A₀.absId = some A₀) (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
      (hne : A₀.absId ≠ A₁.absId) (hmerge : MergeAbs A₀ A₁ A)
      (huniq₀ : Ω_l.UniqueAbsAt A₀.absId)
      (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
      (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId)
      (hnoDupShr : ∀ ℓ : Loan,
        A₁.containsBorrowShrRes ℓ = Bool.true → A.containsBorrowShrRes ℓ = Bool.false →
          ¬ ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ)
      (hnoDupMut : ∀ ℓ : Loan,
        A₀.containsLoanMut ℓ = Bool.true → A.containsLoanMut ℓ = Bool.false →
          ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A.containsLoan ℓ = Bool.false) :
      MergeAbsStep Ω_l (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A)

theorem MergeAbsStep.toStateRelM {Ω Ω' : State} (h : MergeAbsStep Ω Ω') : StateRelM 1 Ω Ω' := by
  cases h with
  | mk hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    exact .mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut

/-- Split off the last `mergeAbs` step of a `StateRelM (m + 1)` derivation. -/
theorem StateRelM.decompose_last_mergeAbs {n : Nat} {Ω_l Ω_r : State}
    (hrel : StateRelM n Ω_l Ω_r) :
    ∀ m, n = m + 1 → ∃ Ω_a Ω_b, StateRelM m Ω_l Ω_a ∧ MergeAbsStep Ω_a Ω_b ∧ StateRelM 0 Ω_b Ω_r := by
  induction hrel
  case trans m₁ m₂ Ω₀ Ω₁ Ω₂ h₁ h₂ ih₁ ih₂ =>
    intro m hm
    cases m₂ with
    | zero =>
      obtain ⟨Ω_a, Ω_b, hR, hM, hR₀⟩ := ih₁ m (by omega)
      exact ⟨Ω_a, Ω_b, hR, hM, StateRelM.trans₀ hR₀ h₂⟩
    | succ k =>
      obtain ⟨Ω_a, Ω_b, hR, hM, hR₀⟩ := ih₂ k rfl
      obtain rfl : m = m₁ + k := by omega
      exact ⟨Ω_a, Ω_b, h₁.trans hR, hM, hR₀⟩
  case mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    intro m hm
    obtain rfl : m = 0 := by omega
    exact ⟨_, _, .refl _, .mk hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut, .refl _⟩
  all_goals (intro m hm; omega)

/-- Commute a sequence of `endAbstraction`/`endLoan` steps across `StateRelM m`
    (strong induction on the number `m` of `mergeAbs` steps). -/
theorem endAbsOrLoanSeq_comm_stateRelM (m : Nat) :
    ∀ {Ω_l Ω_r Ω'_r : State}, Ω_l.WF → StateRelM m Ω_l Ω_r → IsEndAbsOrLoanSeq Ω_r Ω'_r →
      ∃ Ω'_l, IsEndAbsOrLoanSeq Ω_l Ω'_l ∧ ∃ m' ≤ m, StateRelM m' Ω'_l Ω'_r := by
  induction m using Nat.strongRecOn with
  | ind m IH =>
  have hT : ∀ {Ω_l Ω_r Ω'_r : State} {a : AbsId}, Ω_l.WF → StateRelM m Ω_l Ω_r →
      IsEndAbsWithLoans a Ω_r Ω'_r →
      ∃ Ω'_l, IsEndAbsOrLoanSeq Ω_l Ω'_l ∧ ∃ m' ≤ m, StateRelM m' Ω'_l Ω'_r := by
    intro Ω_l Ω_r Ω'_r a hΩ hrel hstep
    cases m with
    | zero =>
      obtain ⟨X, hx, hr⟩ := endAbsWithLoans_comm_stateRelM_zero hrel rfl hΩ hstep
      exact ⟨X, hx.toEndAbsOrLoanSeq, 0, Nat.le_refl _, hr⟩
    | succ m₁ =>
      obtain ⟨Ω_a, Ω_b, hR₁, hM, hR₀⟩ := hrel.decompose_last_mergeAbs m₁ rfl
      have hΩa : Ω_a.WF := hR₁.preserves_wf hΩ
      have hΩb : Ω_b.WF := hM.toStateRelM.preserves_wf hΩa
      obtain ⟨X, hx, hrelX⟩ := endAbsWithLoans_comm_stateRelM_zero hR₀ rfl hΩb hstep
      cases hx with
      | post hp =>
        obtain ⟨Y, hpY, hrelY⟩ := PostEndAbsSeq.comm_stateRelM hΩ (hR₁.trans hM.toStateRelM) hp
        exact ⟨Y, hpY.toEndAbsOrLoanSeq, m₁ + 1, Nat.le_refl _, hrelY.trans hrelX⟩
      | @oneAbs b _ Z _ hb hp =>
        obtain ⟨Z', hz', δ, hδ, hrelZ'⟩ :
            ∃ Z', IsEndAbsOrLoanSeq Ω_a Z' ∧ ∃ δ ≤ 1, StateRelM δ Z' Z := by
          cases hM with
          | @mk A₀ A₁ A_m hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
            by_cases hb_eq : b = A_m.absId
            · obtain ⟨Z', hz, hr⟩ := endAbsWithLoans_comm_mergeAbs_same_ty hA₀ hA₁ hne
                hmerge.to_sameTy huniq₀ huniq₁ hfreshAbs hnoDupMut hb_eq hb
              exact ⟨Z', hz, 0, Nat.zero_le _, hr⟩
            · obtain ⟨Z', hz, hr⟩ := endAbsWithLoans_comm_mergeAbs_ne hA₀ hA₁ hne hmerge huniq₀
                huniq₁ hfreshAbs hnoDupShr hnoDupMut hb_eq hb
              exact ⟨Z', .endAbs hz, 1, Nat.le_refl _, hr⟩
        obtain ⟨W, hw, k, hk, hrelW⟩ := IH m₁ (Nat.lt_succ_self _) hΩ hR₁ hz'
        have hΩW : W.WF := Reorg.preserves_wf hΩ hw.toReorg
        obtain ⟨V, hpV, hrelV⟩ := PostEndAbsSeq.comm_stateRelM hΩW (hrelW.trans hrelZ') hp
        exact ⟨V, .trans hw hpV.toEndAbsOrLoanSeq, k + δ + 0, by omega, hrelV.trans hrelX⟩
  suffices H : ∀ {Ω_r Ω'_r : State}, IsEndAbsOrLoanSeq Ω_r Ω'_r →
      ∀ {Ω_l : State} {m₀ : Nat}, m₀ ≤ m → Ω_l.WF → StateRelM m₀ Ω_l Ω_r →
        ∃ Ω'_l, IsEndAbsOrLoanSeq Ω_l Ω'_l ∧ ∃ m' ≤ m₀, StateRelM m' Ω'_l Ω'_r by
    intro Ω_l Ω_r Ω'_r hΩ hrel hseq
    exact H hseq (Nat.le_refl m) hΩ hrel
  intro Ω_r Ω'_r hseq
  induction hseq with
  | refl Ω =>
    intro Ω_l m₀ _ _ hrel
    exact ⟨Ω_l, .refl _, m₀, Nat.le_refl _, hrel⟩
  | trans _ _ ih₁ ih₂ =>
    intro Ω_l m₀ hle hΩ hrel
    obtain ⟨X, hx, m₁, hm₁, hrelX⟩ := ih₁ hle hΩ hrel
    have hΩX : X.WF := Reorg.preserves_wf hΩ hx.toReorg
    obtain ⟨Y, hy, m₂, hm₂, hrelY⟩ := ih₂ (Nat.le_trans hm₁ hle) hΩX hrelX
    exact ⟨Y, .trans hx hy, m₂, Nat.le_trans hm₂ hm₁, hrelY⟩
  | endAbs hb =>
    intro Ω_l m₀ hle hΩ hrel
    rcases Nat.lt_or_eq_of_le hle with hlt | rfl
    · exact IH m₀ hlt hΩ hrel (.endAbs hb)
    · exact hT hΩ hrel hb
  | shrResBor h =>
    intro Ω_l m₀ _ hΩ hrel
    obtain ⟨Y, hp, hr⟩ := PostEndAbsSeq.comm_stateRelM hΩ hrel (.shrResBor h)
    exact ⟨Y, hp.toEndAbsOrLoanSeq, m₀, Nat.le_refl _, hr⟩
  | mutBor h =>
    intro Ω_l m₀ _ hΩ hrel
    obtain ⟨Y, hp, hr⟩ := PostEndAbsSeq.comm_stateRelM hΩ hrel (.mutBor h)
    exact ⟨Y, hp.toEndAbsOrLoanSeq, m₀, Nat.le_refl _, hr⟩
  | shrLoanNotAbs h =>
    intro Ω_l m₀ _ hΩ hrel
    obtain ⟨Y, hp, hr⟩ := PostEndAbsSeq.comm_stateRelM hΩ hrel (.shrLoanNotAbs h)
    exact ⟨Y, hp.toEndAbsOrLoanSeq, m₀, Nat.le_refl _, hr⟩

theorem Reorg.endAbstraction_edge_holds
    {Ω_l Ω_r Ω'_r : State} {A : RegionAbs}
    (hΩ_l : Ω_l.WF)
    (hrel : StateRel Ω_l Ω_r)
    (hA : Ω_r.findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals (Ω_r.removeAbs A.absId) A.vals Ω'_r)
    (huniqA : Ω_r.UniqueAbsAt A.absId) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  obtain ⟨m, hrel_m⟩ := StateRel.to_stateRelM hrel
  obtain ⟨Ω'_l, hseq, _, _, hrel'⟩ := endAbsOrLoanSeq_comm_stateRelM m hΩ_l hrel_m
    (.endAbs (.endAbs hA hrel_vals huniqA))
  exact ⟨Ω'_l, hseq.toReorg, hrel'.to_stateRel⟩

end LeanDev.LLBCSharp
