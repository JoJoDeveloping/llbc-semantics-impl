import LeanDev.LLBCSharp.ReorgPreservation

namespace LeanDev.LLBCSharp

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

private theorem State.FreshLoan.containsLoan_false_of_mem_abs' {Ω : State} {ℓ : Loan} {A : RegionAbs}
    (hf : Ω.FreshLoan ℓ) (hA : A ∈ Ω.abs) {w : Val} (hw : w ∈ A.vals) :
    w.containsLoan ℓ = Bool.false := by
  cases hc : w.containsLoan ℓ with
  | false => rfl
  | true =>
    exfalso
    exact hf (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨w, hw, hc⟩⟩)

private theorem Val.containsBorrowMut_of_lookup_any {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hcon : u.containsBorrowMut ℓ = Bool.true) :
    v.containsLoan ℓ = Bool.true := by
  exact Val.containsLoan_of_lookup hlook (Val.containsLoan_of_containsBorrowMut hcon)

private theorem Val.not_lookup_borrowMut_of_hasNoLoansOrBorrows {v w : Val} {vh : ValHole} {ℓ : Loan}
    (hplain : v.hasNoLoansOrBorrows = Bool.true)
    (hlook : v.lookup vh = some (.borrowMut ℓ w)) : False := by
  have hcon : v.containsLoan ℓ = Bool.true :=
    Val.containsLoan_of_lookup hlook (by simp [Val.containsLoan])
  rw [Val.containsLoan_false_of_hasNoLoansOrBorrows hplain ℓ] at hcon
  cases hcon

private theorem State.set_comm_of_ne (Ω : State) {id₁ id₂ : Ident} (hne : id₁ ≠ id₂) (v₁ v₂ : Val) :
    (Ω.set id₁ v₁).set id₂ v₂ = (Ω.set id₂ v₂).set id₁ v₁ := by
  apply State.ext
  · intro id'
    simp only [State.set_apply]
    by_cases h₁ : id' = id₁
    · subst h₁
      have h₂ : id' ≠ id₂ := hne
      simp [h₂]
    · by_cases h₂ : id' = id₂
      · subst h₂; simp [h₁]
      · simp [h₁, h₂]
  · rfl

private theorem State.FreshSym.set_eq_of_containsSym_eq {Ω : State} {id : Ident} {w₁ w₂ : Val} {σ : SymId}
    (hsym : ∀ σ', w₂.containsSym σ' = w₁.containsSym σ')
    (hf : (Ω.set id w₁).FreshSym σ) :
    (Ω.set id w₂).FreshSym σ := by
  rintro (⟨id', z, hget, hcon⟩ | hA)
  · by_cases heq : id' = id
    · subst heq
      rw [State.set_self] at hget
      injection hget with hz; subst hz
      rw [hsym] at hcon
      exact hf (Or.inl ⟨id', w₁, State.set_self _ _ _, hcon⟩)
    · rw [State.set_ne _ _ heq] at hget
      exact hf (Or.inl ⟨id', z, by rw [State.set_ne _ _ heq, hget], hcon⟩)
  · exact hf (Or.inr hA)

private theorem ReleaseAbsValsMin.set_some_comm {bound : Nat} {Ω Ω' : State} {vs : List Val}
    {id : Ident} {w₁ w₂ : Val}
    (hrel : ReleaseAbsValsMin bound (Ω.set id w₁) vs Ω')
    (hsym : ∀ σ, w₂.containsSym σ = w₁.containsSym σ) :
    ReleaseAbsValsMin bound (Ω.set id w₂) vs (Ω'.set id w₂) ∧ Ω' id = some w₁ := by
  generalize hΩ₀ : Ω.set id w₁ = Ω₀ at hrel
  induction hrel generalizing Ω with
  | nil _ =>
    subst hΩ₀
    rw [State.set_set_self]
    exact ⟨.nil _, State.set_self _ _ _⟩
  | plain hplain _ ih =>
    obtain ⟨hrel₂, hget⟩ := ih hΩ₀
    exact ⟨.plain hplain hrel₂, hget⟩
  | @sharedBorrow _ _ ℓ _ u hgt hfresh _ ih =>
    subst hΩ₀
    have hne : id ≠ .unnamed u := fun e => by
      rw [← e, State.set_self] at hfresh; cases hfresh
    have hfresh₂ : (Ω.set id w₂) (.unnamed u) = none := by
      rw [State.set_ne _ _ hne.symm]
      rwa [State.set_ne _ _ hne.symm] at hfresh
    obtain ⟨hrel₂, hget⟩ := ih (State.set_comm_of_ne Ω hne w₁ (.borrowShr ℓ)).symm
    rw [← State.set_comm_of_ne Ω hne w₂ (.borrowShr ℓ)] at hrel₂
    exact ⟨.sharedBorrow hgt hfresh₂ hrel₂, hget⟩
  | @mutBorrow _ _ ℓ v' _ u σ τ hgtAnon hgtSym hfreshAnon hfreshSym _ hsize hty hv' ih =>
    subst hΩ₀
    have hne : id ≠ .unnamed u := fun e => by
      rw [← e, State.set_self] at hfreshAnon; cases hfreshAnon
    have hfreshAnon₂ : (Ω.set id w₂) (.unnamed u) = none := by
      rw [State.set_ne _ _ hne.symm]
      rwa [State.set_ne _ _ hne.symm] at hfreshAnon
    have hfreshSym₂ : (Ω.set id w₂).FreshSym σ :=
      State.FreshSym.set_eq_of_containsSym_eq hsym hfreshSym
    obtain ⟨hrel₂, hget⟩ := ih (State.set_comm_of_ne Ω hne w₁ (.borrowMut ℓ (.sym σ τ))).symm
    rw [← State.set_comm_of_ne Ω hne w₂ (.borrowMut ℓ (.sym σ τ))] at hrel₂
    exact ⟨.mutBorrow hgtAnon hgtSym hfreshAnon₂ hfreshSym₂ hrel₂ hsize hty hv', hget⟩

private theorem ReleaseAbsVals.valHole_eq_here_of_lookup_borrowMut {Ω₀ Ω' : State}
    {vs : List Val} {w : Val} {vh : ValHole} {ℓ : Loan} {v : Val}
    (hrel : ReleaseAbsVals Ω₀ vs Ω')
    (hw : w ∈ vs)
    (hlook : w.lookup vh = some (.borrowMut ℓ v)) :
    vh = .here := by
  obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hw
  have hperm : (w :: (pre ++ suf)).Perm (pre ++ w :: suf) := List.perm_middle.symm
  have hrel' := hrel.of_perm hperm
  cases hrel' with
  | plain hp _ =>
    exact False.elim (Val.not_lookup_borrowMut_of_hasNoLoansOrBorrows hp hlook)
  | sharedBorrow _ _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; cases δ <;> simp [Val.lookup] at hlook
  | mutBorrow _ _ _ _ _ hv' =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · rfl
    · rw [Val.lookup_prepend] at hlook
      cases δ <;> simp [Val.lookup] at hlook
      exact False.elim (Val.not_lookup_borrowMut_of_hasNoLoansOrBorrows hv' hlook)

private theorem ReleaseAbsValsMin.of_set_borrowMut {bound : Nat} {Ω₀ Ω₁' : State}
    {vals : List Val} {idx : Nat} {ℓ₀ ℓ₁ : Loan} {v : Val}
    (hget : vals[idx]? = some (.borrowMut ℓ₀ v))
    (hmin : ReleaseAbsValsMin bound Ω₀ (vals.set idx (.borrowMut ℓ₁ v)) Ω₁') :
    ∃ Ω₀' u' σ' τ',
      ReleaseAbsValsMin bound Ω₀ vals Ω₀' ∧
      Ω₀'.lookup (.id (.unnamed u')) = some (.borrowMut ℓ₀ (.sym σ' τ')) ∧
      Ω₀'.update (.id (.unnamed u')) (.borrowMut ℓ₁ (.sym σ' τ')) = some Ω₁' ∧
      v.sizeof = τ'.sizeof := by
  induction vals generalizing idx Ω₀ with
  | nil => simp at hget
  | cons hd tl ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp only [List.set_cons_zero] at hmin
      cases hmin with
      | plain hp _ => simp [Val.hasNoLoansOrBorrows] at hp
      | @mutBorrow _ _ _ _ _ u' σ' τ' hgtAnon hgtSym hfreshAnon hfreshSym hrest hsize hty hv' =>
        obtain ⟨hrest₀, hget₁'⟩ :=
          hrest.set_some_comm (w₂ := .borrowMut ℓ₀ (.sym σ' τ')) (fun _ => rfl)
        refine ⟨Ω₁'.set (.unnamed u') (.borrowMut ℓ₀ (.sym σ' τ')), u', σ', τ',
          .mutBorrow hgtAnon hgtSym hfreshAnon hfreshSym hrest₀ hsize hty hv',
          State.set_self _ _ _, ?_, hsize⟩
        simp only [State.update, State.set_set_self, Option.some.injEq]
        refine State.ext (fun id' => ?_) rfl
        by_cases h : id' = .unnamed u'
        · subst h; rw [State.set_self, hget₁']
        · rw [State.set_ne _ _ h]
    | succ idx' =>
      simp only [List.getElem?_cons_succ] at hget
      simp only [List.set_cons_succ] at hmin
      cases hmin with
      | plain hp hrest =>
        obtain ⟨Ω₀', u', σ', τ', hrel₀, hlook', hupd', hsize'⟩ := ih hget hrest
        exact ⟨Ω₀', u', σ', τ', .plain hp hrel₀, hlook', hupd', hsize'⟩
      | sharedBorrow hgt hfresh hrest =>
        obtain ⟨Ω₀', u', σ', τ', hrel₀, hlook', hupd', hsize'⟩ := ih hget hrest
        exact ⟨Ω₀', u', σ', τ', .sharedBorrow hgt hfresh hrel₀, hlook', hupd', hsize'⟩
      | mutBorrow hgtAnon hgtSym hfreshAnon hfreshSym hrest hsize hty hv' =>
        obtain ⟨Ω₀', u', σ', τ', hrel₀, hlook', hupd', hsize'⟩ := ih hget hrest
        exact ⟨Ω₀', u', σ', τ',
          .mutBorrow hgtAnon hgtSym hfreshAnon hfreshSym hrel₀ hsize hty hv',
          hlook', hupd', hsize'⟩

/-- `Reorg.endAbstraction` commutes across `StateRel.reborrowMutBorrow`. -/
theorem endAbstraction_comm_reborrowMutBorrow {Ω_l Ω₁ Ω'_r : State} {h : Hole} {ℓ₀ ℓ₁ : Loan}
    {v : Val} {τ : Ty} {u : Unnamed} {A : RegionAbs}
    (hlook : Ω_l.lookup h = some (.borrowMut ℓ₀ v))
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hupd : Ω_l.update h (.borrowMut ℓ₁ v) = some Ω₁)
    (hfreshAnon : Ω₁ (.unnamed u) = Option.none)
    (hsize : v.sizeof = τ.sizeof)
    (huniq : h.UniqueAbsIn Ω_l)
    (hA : (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals ((Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).removeAbs A.absId) A.vals Ω'_r)
    (huniqA : (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).UniqueAbsAt A.absId) :
    ∃ Ω'_l, IsEndAbstractionSeq Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hA₁ : Ω₁.findAbs? A.absId = some A := hA
  have huniqA_l : Ω_l.UniqueAbsAt A.absId := State.uniqueAbsAt_of_update_inv hupd huniqA
  by_cases hne : h.root.absId? = some A.absId
  · obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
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
          obtain ⟨Ω'_min, hmin, hrel_min⟩ := ReleaseAbsVals.exists_min_rel hrel_vals u
          rw [State.removeAbs_set, State.removeAbs_updateAbsVals_self, hA_eq] at hmin
          obtain ⟨Ω₁'_l, hmin₁, rfl⟩ := hmin.pullback_set hfreshAnon (Nat.le_refl u)
          obtain ⟨Ω'_l, u', σ', τ', hmin_l, hlook_u', hupd_u', hsize_τ'⟩ :=
            ReleaseAbsValsMin.of_set_borrowMut hlook₀ hmin₁
          have hfresh_u : Ω₁'_l (.unnamed u) = Option.none := by
            rw [hmin₁.apply_le_bound (id := .unnamed u) (Nat.le_refl u)]
            exact hfreshAnon
          have ⟨hAl_mem, _⟩ := State.mem_abs_of_findAbs? hA_l
          have hvs : ∀ w ∈ A_l.vals, w.containsLoan ℓ₁ = Bool.false :=
            fun w hw => State.FreshLoan.containsLoan_false_of_mem_abs' hfreshLoan hAl_mem hw
          have hfreshLoan_l' : Ω'_l.FreshLoan ℓ₁ :=
            ReleaseAbsValsMin.freshLoan hmin_l hvs (hfreshLoan.of_removeAbs A_l.absId)
          have hsize_sym : (Val.sym σ' τ').sizeof = τ.sizeof := by
            simp [Val.sizeof, ← hsize_τ', hsize]
          refine ⟨Ω'_l, .step (hId_l ▸ hA_l) (hId_l ▸ hmin_l.to_releaseAbsVals) (hId_l ▸ huniqA_l), ?_⟩
          exact StateRel.trans
            (StateRel.reborrowMutBorrow hlook_u' hfreshLoan_l' hupd_u' hfresh_u hsize_sym trivial)
            hrel_min
  · have hA_l : Ω_l.findAbs? A.absId = some A := by
      rwa [State.findAbs?_of_update_ne_root_absId hne hupd] at hA₁
    let bound := max (Ω_l.removeAbs A.absId).maxSym (max u h.root.unnamedId)
    obtain ⟨Ω'_min, hmin, hrel_min⟩ := ReleaseAbsVals.exists_min_rel hrel_vals bound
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
      fun w hw => State.FreshLoan.containsLoan_false_of_mem_abs' hfreshLoan hA_mem hw
    have hfreshLoan_l' : Ω'_l.FreshLoan ℓ₁ :=
      ReleaseAbsValsMin.freshLoan hmin_l hvs (hfreshLoan.of_removeAbs A.absId)
    have huniq_l' : h.UniqueAbsIn Ω'_l :=
      (hmin_l.uniqueAbsIn_iff h).mpr (huniq.removeAbs A.absId)
    refine ⟨Ω'_l, .step hA_l hmin_l.to_releaseAbsVals huniqA_l, ?_⟩
    exact StateRel.trans
      (StateRel.reborrowMutBorrow hlook_l' hfreshLoan_l' hupd_l' hfresh_l' hsize huniq_l')
      hrel_min

private theorem ReleaseAbsVals.not_lookup_loanShr {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω vs Ω') {w : Val} (hw : w ∈ vs) {vh : ValHole} {ℓ : Loan} {v : Val}
    (hlook : w.lookup vh = some (.loanShr ℓ v)) : False := by
  obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hw
  have hperm : (w :: (pre ++ suf)).Perm (pre ++ w :: suf) := List.perm_middle.symm
  have hrel' := hrel.of_perm hperm
  cases hrel' with
  | plain hp _ =>
    have hcon := Val.containsLoan_of_lookup (ℓ := ℓ) hlook (by simp [Val.containsLoan])
    rw [Val.containsLoan_false_of_hasNoLoansOrBorrows hp ℓ] at hcon; cases hcon
  | sharedBorrow _ _ =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr _) hlook; cases hEq
  | mutBorrow _ _ _ _ _ hp =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook
      cases δ <;> simp [Val.lookup] at hlook
      have hcon := Val.containsLoan_of_lookup (ℓ := ℓ) hlook (by simp [Val.containsLoan])
      rw [Val.containsLoan_false_of_hasNoLoansOrBorrows hp ℓ] at hcon; cases hcon

private theorem Hole.root_absId?_ne_some_of_lookup_loanShr'
    {Ω : State} {A : RegionAbs} {h : Hole} {ℓ : Loan} {v : Val} {Ω' : State}
    (hlook : Ω.lookup h = some (.loanShr ℓ v))
    (hA : Ω.findAbs? A.absId = some A)
    (hrel : ReleaseAbsVals (Ω.removeAbs A.absId) A.vals Ω') :
    h.root.absId? ≠ some A.absId := by
  intro heq
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  cases hr : h.root with
  | id i => rw [hr] at heq; simp [HoleRoot.absId?] at heq
  | abs absId idx =>
    rw [hr] at heq h_eq
    simp only [HoleRoot.absId?, Option.some.injEq] at heq; subst heq
    rw [Hole.ofRoot] at h_eq; rw [h_eq] at hlook
    cases hlook₀ : Ω.lookup (.abs A.absId idx) with
    | none => rw [State.lookup_append_none hlook₀] at hlook; contradiction
    | some w =>
      rw [State.lookup_append hlook₀] at hlook
      simp only [State.lookup, hA] at hlook₀
      exact hrel.not_lookup_loanShr (List.mem_of_getElem? hlook₀) hlook

/-- `Reorg.endAbstraction` commutes across `StateRel.absEndDupSharedBorrow` when `A.absId ≠ A_dup.absId`. -/
theorem endAbstraction_comm_absEndDupSharedBorrow_ne {Ω_l Ω'_r : State} {A_dup A : RegionAbs}
    {ℓ : Loan} {pre suf : List Val}
    (hA_dup : Ω_l.findAbs? A_dup.absId = some A_dup)
    (hvals : A_dup.vals = pre ++ [.borrowShr ℓ, .borrowShr ℓ] ++ suf)
    (hloan : ∃ h v, Ω_l.lookup h = some (.loanShr ℓ v))
    (huniq_dup : Ω_l.UniqueAbsAt A_dup.absId)
    (hEq_id : A.absId ≠ A_dup.absId)
    (hA : (Ω_l.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ] ++ suf)).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals ((Ω_l.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ] ++ suf)).removeAbs A.absId) A.vals Ω'_r)
    (huniqA : (Ω_l.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ] ++ suf)).UniqueAbsAt A.absId) :
    ∃ Ω'_l, IsEndAbstractionSeq Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  obtain ⟨h_l, v_l, hlook_l⟩ := hloan
  have hA_l : Ω_l.findAbs? A.absId = some A := by
    rwa [State.findAbs?_updateAbsVals_ne Ω_l hEq_id] at hA
  have huniqA_l : Ω_l.UniqueAbsAt A.absId :=
    (State.uniqueAbsAt_updateAbsVals Ω_l A_dup.absId _ A.absId).mp huniqA
  let bound := max (Ω_l.removeAbs A.absId).maxSym h_l.root.unnamedId
  obtain ⟨Ω'_min, hmin, hrel_min⟩ := ReleaseAbsVals.exists_min_rel hrel_vals bound
  rw [State.removeAbs_updateAbsVals_ne Ω_l (Ne.symm hEq_id)] at hmin
  let Ω'_l : State := { Ω'_min with abs := (Ω_l.removeAbs A.absId).abs }
  have hmin_l : ReleaseAbsValsMin bound (Ω_l.removeAbs A.absId) A.vals Ω'_l :=
    hmin.with_abs_of_maxSym_le (Nat.le_max_left _ _)
  have hrel_l := hmin_l.to_releaseAbsVals
  have hne_loan : h_l.root.absId? ≠ some A.absId :=
    Hole.root_absId?_ne_some_of_lookup_loanShr' hlook_l hA_l hrel_l
  have hlook_l' : Ω'_l.lookup h_l = some (.loanShr ℓ v_l) := by
    rw [hmin_l.lookup_eq (Nat.le_max_right _ _), State.lookup_removeAbs_ne_root Ω_l hne_loan, hlook_l]
  have hA_dup' : Ω'_l.findAbs? A_dup.absId = some A_dup := by
    change (Ω_l.removeAbs A.absId).findAbs? A_dup.absId = some A_dup
    rw [State.findAbs?_removeAbs_ne Ω_l (Ne.symm hEq_id)]
    exact hA_dup
  have hupd_eq : Ω'_l.updateAbsVals A_dup.absId (pre ++ [.borrowShr ℓ] ++ suf) = Ω'_min := by
    refine State.ext (fun _ => rfl) ?_
    simp only [State.updateAbsVals, Ω'_l]
    exact hmin.abs_eq.symm
  refine ⟨Ω'_l, .step hA_l hrel_l huniqA_l, ?_⟩
  have hstep := StateRel.absEndDupSharedBorrow hA_dup' hvals ⟨h_l, v_l, hlook_l'⟩ (huniq_dup.removeAbs A.absId)
  rw [hupd_eq] at hstep
  exact StateRel.trans hstep hrel_min

private theorem ReleaseAbsVals.valHole_eq_here_of_lookup_borrowShr {Ω₀ Ω' : State}
    {vs : List Val} {w : Val} {vh : ValHole} {ℓ : Loan}
    (hrel : ReleaseAbsVals Ω₀ vs Ω') (hw : w ∈ vs)
    (hlook : w.lookup vh = some (.borrowShr ℓ)) : vh = .here := by
  obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hw
  have hrel' := hrel.of_perm List.perm_middle.symm
  cases hrel' with
  | plain hp _ =>
    have hcon := Val.containsLoan_of_lookup (ℓ := ℓ) hlook (by simp [Val.containsLoan])
    rw [Val.containsLoan_false_of_hasNoLoansOrBorrows hp ℓ] at hcon; cases hcon
  | sharedBorrow _ _ =>
    exact (Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr _) hlook).1
  | mutBorrow _ _ _ _ _ hp =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook
      cases δ <;> simp [Val.lookup] at hlook
      have hcon := Val.containsLoan_of_lookup (ℓ := ℓ) hlook (by simp [Val.containsLoan])
      rw [Val.containsLoan_false_of_hasNoLoansOrBorrows hp ℓ] at hcon; cases hcon

private theorem ReleaseAbsVals.not_lookup_borrowRes {Ω₀ Ω' : State}
    {vs : List Val} {w : Val} {vh : ValHole} {ℓ : Loan}
    (hrel : ReleaseAbsVals Ω₀ vs Ω') (hw : w ∈ vs)
    (hlook : w.lookup vh = some (.borrowRes ℓ)) : False := by
  obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hw
  have hrel' := hrel.of_perm List.perm_middle.symm
  cases hrel' with
  | plain hp _ =>
    have hcon := Val.containsLoan_of_lookup (ℓ := ℓ) hlook (by simp [Val.containsLoan])
    rw [Val.containsLoan_false_of_hasNoLoansOrBorrows hp ℓ] at hcon; cases hcon
  | sharedBorrow _ _ =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr _) hlook; cases hEq
  | mutBorrow _ _ _ _ _ hp =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook
      cases δ <;> simp [Val.lookup] at hlook
      have hcon := Val.containsLoan_of_lookup (ℓ := ℓ) hlook (by simp [Val.containsLoan])
      rw [Val.containsLoan_false_of_hasNoLoansOrBorrows hp ℓ] at hcon; cases hcon

private theorem ReleaseAbsValsMin.of_set_borrowShr {bound : Nat} {Ω₀ Ω₁' : State}
    {vals : List Val} {idx : Nat} {ℓ₀ ℓ₁ : Loan}
    (hget : vals[idx]? = some (.borrowShr ℓ₀))
    (hmin : ReleaseAbsValsMin bound Ω₀ (vals.set idx (.borrowShr ℓ₁)) Ω₁') :
    ∃ Ω₀' u',
      ReleaseAbsValsMin bound Ω₀ vals Ω₀' ∧
      Ω₀'.lookup (.id (.unnamed u')) = some (.borrowShr ℓ₀) ∧
      Ω₀'.update (.id (.unnamed u')) (.borrowShr ℓ₁) = some Ω₁' := by
  induction vals generalizing idx Ω₀ with
  | nil => simp at hget
  | cons hd tl ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      simp only [List.set_cons_zero] at hmin
      cases hmin with
      | plain hp _ => simp [Val.hasNoLoansOrBorrows] at hp
      | @sharedBorrow _ _ _ _ u' hgt hfresh hrest =>
        obtain ⟨hrest₀, hget₁'⟩ := hrest.set_some_comm (w₂ := .borrowShr ℓ₀) (fun _ => rfl)
        refine ⟨Ω₁'.set (.unnamed u') (.borrowShr ℓ₀), u',
          .sharedBorrow hgt hfresh hrest₀, State.set_self _ _ _, ?_⟩
        simp only [State.update, State.set_set_self, Option.some.injEq]
        refine State.ext (fun id' => ?_) rfl
        by_cases h : id' = .unnamed u'
        · subst h; rw [State.set_self, hget₁']
        · rw [State.set_ne _ _ h]
    | succ idx' =>
      simp only [List.getElem?_cons_succ] at hget
      simp only [List.set_cons_succ] at hmin
      cases hmin with
      | plain hp hrest =>
        obtain ⟨Ω₀', u', hrel₀, hlook', hupd'⟩ := ih hget hrest
        exact ⟨Ω₀', u', .plain hp hrel₀, hlook', hupd'⟩
      | sharedBorrow hgt hfresh hrest =>
        obtain ⟨Ω₀', u', hrel₀, hlook', hupd'⟩ := ih hget hrest
        exact ⟨Ω₀', u', .sharedBorrow hgt hfresh hrel₀, hlook', hupd'⟩
      | mutBorrow hgtAnon hgtSym hfreshAnon hfreshSym hrest hsize hty hv' =>
        obtain ⟨Ω₀', u', hrel₀, hlook', hupd'⟩ := ih hget hrest
        exact ⟨Ω₀', u', .mutBorrow hgtAnon hgtSym hfreshAnon hfreshSym hrel₀ hsize hty hv', hlook', hupd'⟩

end LeanDev.LLBCSharp
