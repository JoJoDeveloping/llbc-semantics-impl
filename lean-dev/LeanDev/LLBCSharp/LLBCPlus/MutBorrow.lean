import LeanDev.LLBCSharp.LLBCPlus.ResolveAndAssign

namespace LeanDev.LLBCSharp

/-! ### Part 3: Mutable Borrow Lifting and `mutBorrow_preserves_holds` -/

theorem Val.containsLoan_of_containsBorrowShrRes_priv {v : Val} {ℓ : Loan}
    (h : v.containsBorrowShrRes ℓ = Bool.true) : v.containsLoan ℓ = Bool.true := by
  induction v with
  | borrowShr _ _ | borrowRes _ _ => exact h
  | lit _ | bot _ | loanMut _ _ | sym _ _ | ignored _ => simp [Val.containsBorrowShrRes] at h
  | left _ _ ih | right _ _ ih => exact ih h
  | borrowMut _ _ ih | loanShr _ _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_true]; exact Or.inr (ih h)
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at h
    simp only [Val.containsLoan, Bool.or_eq_true]; exact h.imp ih₀ ih₁

theorem RegionAbs.containsLoan_of_containsBorrowShrRes_priv {A : RegionAbs} {ℓ : Loan}
    (h : A.containsBorrowShrRes ℓ = Bool.true) : A.containsLoan ℓ = Bool.true := by
  obtain ⟨v, hv, hbr⟩ := List.any_eq_true.mp h
  exact List.any_eq_true.mpr ⟨v, hv, Val.containsLoan_of_containsBorrowShrRes_priv hbr⟩

theorem State.containsLoan_of_containsBorrowShrRes_priv {Ω : State} {ℓ : Loan}
    (h : Ω.containsBorrowShrRes ℓ) : Ω.containsLoan ℓ := by
  rcases h with ⟨id, v, hid, hv⟩ | ⟨A, hA, hAbr⟩
  · exact Or.inl ⟨id, v, hid, Val.containsLoan_of_containsBorrowShrRes_priv hv⟩
  · exact Or.inr ⟨A, hA, RegionAbs.containsLoan_of_containsBorrowShrRes_priv hAbr⟩

theorem State.FreshLoan.set_of_false {Ω : State} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) (id : Ident) {v : Val} (hv : v.containsLoan ℓ = Bool.false) :
    (Ω.set id v).FreshLoan ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook; rw [hv] at hcon; cases hcon
    · exact hfresh (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hfresh (Or.inr ⟨A, hA, hcon⟩)

theorem State.canTakeMutBor_of_lookup_root_id {Ω : State} {h : Hole} {id : Ident} {v₀ u : Val}
    (hroot : h.root = .id id)
    (hid : Ω id = some v₀)
    (hv₀ : v₀.canTakeMutBor = Bool.true)
    (hlook : Ω.lookup h = some u) :
    u.canTakeMutBor = Bool.true := by
  induction h generalizing u with
  | id i =>
    injection hroot with hi
    subst hi
    simp only [State.lookup] at hlook
    rw [hid] at hlook
    injection hlook with hu
    subst hu
    exact hv₀
  | abs _ _ => cases hroot
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i w₀ w₁ hpair
      injection hlook with hu; subst hu
      have hw := ih hroot hpair
      simp only [Val.canTakeMutBor, Bool.and_eq_true] at hw
      exact hw.1
    · split at hlook <;> try contradiction
      rename_i w₀ w₁ hpair
      injection hlook with hu; subst hu
      have hw := ih hroot hpair
      simp only [Val.canTakeMutBor, Bool.and_eq_true] at hw
      exact hw.2
    · split at hlook <;> try contradiction
      rename_i w₀ τ₁ hleft
      injection hlook with hu; subst hu
      have hw := ih hroot hleft
      simpa [Val.canTakeMutBor] using hw
    · split at hlook <;> try contradiction
      rename_i w₀ τ₀ hright
      injection hlook with hu; subst hu
      have hw := ih hroot hright
      simpa [Val.canTakeMutBor] using hw
    · split at hlook <;> try contradiction
      rename_i ℓ w₀ hbor
      injection hlook with hu; subst hu
      have hw := ih hroot hbor
      simpa [Val.canTakeMutBor] using hw
    · split at hlook <;> try contradiction
      rename_i ℓ w₀ hloan
      have hw := ih hroot hloan
      simp [Val.canTakeMutBor] at hw

theorem State.root_ne_id_of_lookup_loanShr_of_canTakeMutBor
    {Ω : State} {h : Hole} {id : Ident} {v₀ w : Val} {ℓ : Loan}
    (hid : Ω id = some v₀)
    (hv₀ : v₀.canTakeMutBor = Bool.true)
    (hlook : Ω.lookup h = some (.loanShr ℓ w)) :
    h.root ≠ .id id := by
  intro hroot
  have hbad := State.canTakeMutBor_of_lookup_root_id hroot hid hv₀ hlook
  simp [Val.canTakeMutBor] at hbad

def Ty.dummyVal (τ : Ty) : Val := .ignored τ

def Val.isPureLit : Val → Bool
  | .ignored _ => Bool.true
  | _ => Bool.false

theorem Ty.sizeof_dummyVal (τ : Ty) : τ.dummyVal.sizeof = τ.sizeof := rfl

theorem Ty.ty_dummyVal (τ : Ty) : τ.dummyVal.ty = τ := rfl

theorem Ty.isPureLit_dummyVal (τ : Ty) : τ.dummyVal.isPureLit = Bool.true := rfl

theorem Val.isPureLit_of_lookup {d u : Val} {vh : ValHole}
    (hpure : d.isPureLit = Bool.true) (hlook : d.lookup vh = some u) :
    u.isPureLit = Bool.true := by
  cases d <;> simp [Val.isPureLit] at hpure
  obtain ⟨rfl, rfl⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_ignored _) hlook
  rfl

theorem Val.containsLoan_false_of_isPureLit {d : Val} (hpure : d.isPureLit = Bool.true) (ℓ : Loan) :
    d.containsLoan ℓ = Bool.false := by
  cases d <;> simp_all [Val.isPureLit, Val.containsLoan]

theorem Val.containsLoanShr_false_of_isPureLit {d : Val} (hpure : d.isPureLit = Bool.true) (ℓ : Loan) :
    d.containsLoanShr ℓ = Bool.false := by
  cases d <;> simp_all [Val.isPureLit, Val.containsLoanShr]

theorem Val.containsLoanMut_false_of_isPureLit {d : Val} (hpure : d.isPureLit = Bool.true) (ℓ : Loan) :
    d.containsLoanMut ℓ = Bool.false := by
  cases d <;> simp_all [Val.isPureLit, Val.containsLoanMut]

theorem Val.containsBorrowMut_false_of_isPureLit {d : Val} (hpure : d.isPureLit = Bool.true) (ℓ : Loan) :
    d.containsBorrowMut ℓ = Bool.false := by
  cases d <;> simp_all [Val.isPureLit, Val.containsBorrowMut]

theorem Val.countBorrowMut_zero_of_isPureLit {d : Val} (hpure : d.isPureLit = Bool.true) (ℓ : Loan) :
    d.countBorrowMut ℓ = 0 := by
  cases d <;> simp_all [Val.isPureLit, Val.countBorrowMut]

theorem Val.containsBorrowShrRes_false_of_isPureLit {d : Val} (hpure : d.isPureLit = Bool.true) (ℓ : Loan) :
    d.containsBorrowShrRes ℓ = Bool.false := by
  cases d <;> simp_all [Val.isPureLit, Val.containsBorrowShrRes]

theorem Val.containsSym_false_of_isPureLit {d : Val} (hpure : d.isPureLit = Bool.true) (σ : SymId) :
    d.containsSym σ = Bool.false := by
  cases d <;> simp_all [Val.isPureLit, Val.containsSym]

theorem Val.substLoan_eq_of_isPureLit {d : Val} (hpure : d.isPureLit = Bool.true)
    (ℓ_new ℓ_old : Loan) : d.substLoan ℓ_new ℓ_old = d := by
  cases d <;> simp_all [Val.isPureLit, Val.substLoan]

theorem Val.isPureLit_substLoan (ℓ_new ℓ_old : Loan) (u : Val) :
    (u.substLoan ℓ_new ℓ_old).isPureLit = u.isPureLit := by
  cases u <;> simp_all [Val.substLoan, Val.isPureLit] <;> split <;> rfl

theorem Val.substLoan_eq_self_of_containsLoan_false' {v : Val} {ℓ_old : Loan}
    (h : v.containsLoan ℓ_old = Bool.false) (ℓ_new : Loan) :
    v.substLoan ℓ_new ℓ_old = v := by
  induction v with
  | lit _ | bot _ | sym _ _ | ignored _ => rfl
  | left v τ₁ ih =>
    simp [Val.substLoan, ih h]
  | right v τ₀ ih =>
    simp [Val.substLoan, ih h]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at h
    simp [Val.substLoan, ih₀ h.1, ih₁ h.2]
  | loanMut ℓ _ | borrowShr ℓ _ | borrowRes ℓ _ =>
    simp only [Val.containsLoan, beq_eq_false_iff_ne] at h
    have hne : (ℓ == ℓ_old) = Bool.false := beq_false_of_ne h.symm
    simp [Val.substLoan, hne]
  | borrowMut ℓ v ih | loanShr ℓ v ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    have hne : (ℓ == ℓ_old) = Bool.false := beq_false_of_ne h.1.symm
    simp [Val.substLoan, hne, ih h.2]

theorem RegionAbs.substLoan_eq_self_of_containsLoan_false {A : RegionAbs} {ℓ_old : Loan}
    (h : A.containsLoan ℓ_old = Bool.false) (ℓ_new : Loan) :
    A.substLoan ℓ_new ℓ_old = A := by
  rcases A with ⟨absId, regions, vals⟩
  simp only [RegionAbs.containsLoan, List.any_eq_false] at h
  simp only [RegionAbs.substLoan, RegionAbs.mk.injEq, true_and]
  induction vals with
  | nil => rfl
  | cons v vs ih =>
    have hv : v.containsLoan ℓ_old = Bool.false := by simpa using h v (.head vs)
    have hvs : ∀ u ∈ vs, ¬ u.containsLoan ℓ_old = Bool.true := fun u hu => h u (.tail v hu)
    simp [Val.substLoan_eq_self_of_containsLoan_false' hv ℓ_new, ih hvs]

theorem State.substLoan_eq_self_of_freshLoan' {Ω : State} {ℓ_old : Loan}
    (hfresh : Ω.FreshLoan ℓ_old) (ℓ_new : Loan) :
    Ω.substLoan ℓ_new ℓ_old = Ω := by
  apply State.ext
  · intro id
    simp only [State.substLoan_apply]
    cases hid : Ω id with
    | none => rfl
    | some v =>
      have hv : v.containsLoan ℓ_old = Bool.false := by
        cases hc : v.containsLoan ℓ_old
        · rfl
        · exact False.elim (hfresh (Or.inl ⟨id, v, hid, hc⟩))
      simp [Val.substLoan_eq_self_of_containsLoan_false' hv ℓ_new]
  · simp only [State.substLoan]
    have habs : ∀ A ∈ Ω.abs, A.substLoan ℓ_new ℓ_old = A := by
      intro A hA
      have hc : A.containsLoan ℓ_old = Bool.false := by
        cases hA_c : A.containsLoan ℓ_old
        · rfl
        · exact False.elim (hfresh (Or.inr ⟨A, hA, hA_c⟩))
      exact RegionAbs.substLoan_eq_self_of_containsLoan_false hc ℓ_new
    generalize Ω.abs = As at habs ⊢
    induction As with
    | nil => rfl
    | cons A As ih =>
      simp [habs A (.head As), ih (fun B hB => habs B (.tail A hB))]

theorem Hole.disjoint_of_root_ne_priv {h₁ h₂ : Hole} (hne : h₁.root ≠ h₂.root) :
    h₁.Disjoint h₂ := by
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rw [Hole.root_append] at hne
    exact hne rfl
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rw [Hole.root_append] at hne
    exact hne rfl

theorem Hole.disjoint_of_lookup_isPureLit {Ω : State} {h₀ h : Hole} {w d : Val}
    (hnotShr : h.insideSharedValue = Bool.false)
    (hlook₀ : Ω.lookup h₀ = some w)
    (hlook_h : Ω.lookup h = some d)
    (hpure : d.isPureLit = Bool.true)
    (hw : (w.IsAtomic ∧ w.isPureLit = Bool.false) ∨ ∃ ℓ u, w = .loanShr ℓ u) :
    h₀.Disjoint h := by
  have hw_notPure : w.isPureLit = Bool.false := by
    rcases hw with ⟨_, hf⟩ | ⟨_, _, rfl⟩
    · exact hf
    · rfl
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rw [State.lookup_append hlook₀ vh] at hlook_h
    rcases hw with ⟨hatom, _⟩ | ⟨ℓ, u, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Val.lookup_eq_of_isAtomic hatom hlook_h
      rw [hpure] at hw_notPure
      cases hw_notPure
    · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · simp [Val.lookup] at hlook_h
        subst hlook_h
        simp [Val.isPureLit] at hpure
      · rw [Val.lookup_prepend] at hlook_h
        cases δ₀ <;> simp [Val.lookup] at hlook_h
        rw [Hole.append_prepend, Hole.insideSharedValue_step_loanShr_append] at hnotShr
        contradiction
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rw [State.lookup_append hlook_h vh] at hlook₀
    have hw_pure := Val.isPureLit_of_lookup hpure hlook₀
    rw [hw_pure] at hw_notPure
    cases hw_notPure

theorem State.lookup_eq_of_isPureLit_of_update {Ω₀ Ω₁ : State} {h₀ h : Hole} {w d : Val}
    (hnotShr : h.insideSharedValue = Bool.false)
    (hupd : Ω₀.update h₀ w = some Ω₁)
    (hlook₁ : Ω₁.lookup h = some d)
    (hpure : d.isPureLit = Bool.true)
    (hw : (w.IsAtomic ∧ w.isPureLit = Bool.false) ∨ ∃ ℓ u, w = .loanShr ℓ u) :
    Ω₀.lookup h = some d := by
  have hdisj := Hole.disjoint_of_lookup_isPureLit hnotShr (State.lookup_of_update hupd) hlook₁ hpure hw
  rw [← State.lookup_of_update_disjoint hdisj hupd]
  exact hlook₁

theorem RewriteBorrowShr.lookup_eq_of_isPureLit {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) {h : Hole} {d : Val}
    (hnotShr : h.insideSharedValue = Bool.false)
    (hlook₂ : Ω₂.lookup h = some d)
    (hpure : d.isPureLit = Bool.true) :
    Ω₁.lookup h = some d := by
  induction hrew with
  | refl => exact hlook₂
  | step _ _ hupd _ ih =>
    exact ih (State.lookup_eq_of_isPureLit_of_update hnotShr hupd hlook₂ hpure
      (Or.inl ⟨Val.isAtomic_borrowShr ℓ₁, rfl⟩))

theorem RewriteBorrowShrRes.lookup_eq_of_isPureLit {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) {h : Hole} {d : Val}
    (hnotShr : h.insideSharedValue = Bool.false)
    (hlook₂ : Ω₂.lookup h = some d)
    (hpure : d.isPureLit = Bool.true) :
    Ω₁.lookup h = some d := by
  induction hrew with
  | refl => exact hlook₂
  | stepShr _ _ hupd _ ih =>
    exact ih (State.lookup_eq_of_isPureLit_of_update hnotShr hupd hlook₂ hpure
      (Or.inl ⟨Val.isAtomic_borrowShr ℓ₁, rfl⟩))
  | stepRes _ _ hupd _ ih =>
    exact ih (State.lookup_eq_of_isPureLit_of_update hnotShr hupd hlook₂ hpure
      (Or.inl ⟨Val.isAtomic_borrowRes ℓ₁, rfl⟩))

theorem RewriteBorrowShrList.lookup_eq_of_isPureLit {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) {h : Hole} {d : Val}
    (hnotShr : h.insideSharedValue = Bool.false)
    (hlook₂ : Ω₂.lookup h = some d)
    (hpure : d.isPureLit = Bool.true) :
    Ω₁.lookup h = some d := by
  induction hrew with
  | nil => exact hlook₂
  | cons hstep _ ih =>
    exact hstep.lookup_eq_of_isPureLit hnotShr (ih hlook₂) hpure

theorem State.lookup_eq_of_root_id {Ω₁ Ω₂ : State} {h : Hole} {id : Ident} {d : Val}
    (hroot : h.root = .id id) (hlook : Ω₂.lookup h = some d) (heq : Ω₁ id = Ω₂ id) :
    Ω₁.lookup h = some d :=
  (State.lookup_congr_of_root_id hroot heq).trans hlook

theorem StateRel.lookup_eq_of_isPureLit {Ω_l Ω_r : State} (hrel : StateRel Ω_l Ω_r)
    {h : Hole} {x : Var} {d : Val}
    (hroot : h.root = .id (.var x))
    (hnotShr : h.insideSharedValue = Bool.false)
    (hlook_r : Ω_r.lookup h = some d)
    (hpure : d.isPureLit = Bool.true) :
    Ω_l.lookup h = some d := by
  induction hrel with
  | refl => exact hlook_r
  | trans _ _ ih₁ ih₂ => exact ih₁ (ih₂ hlook_r)
  | @toSymbolic _ _ _ _ σ τ _ _ _ hupd _ _ _ =>
    exact State.lookup_eq_of_isPureLit_of_update hnotShr hupd hlook_r hpure
      (Or.inl ⟨Val.isAtomic_sym σ τ, rfl⟩)
  | @moveValue _ Ω₁ _ v u₀ τ _ _ _ _ hupd _ _ _ _ =>
    have hne : h.root ≠ .id (.unnamed u₀) := by
      rw [hroot]; intro heq; exact Ident.noConfusion (HoleRoot.id.inj heq)
    rw [State.lookup_set_ne_root Ω₁ v hne] at hlook_r
    exact State.lookup_eq_of_isPureLit_of_update hnotShr hupd hlook_r hpure
      (Or.inl ⟨Val.isAtomic_bot, rfl⟩)
  | @toAbs Ω_a u₀ _ _ _ _ _ _ =>
    have hne : Ident.var x ≠ .unnamed u₀ := fun heq => Ident.noConfusion heq
    exact State.lookup_eq_of_root_id hroot hlook_r (State.erase_ne Ω_a hne).symm
  | mergeAbs _ _ _ _ _ _ _ _ _ =>
    exact State.lookup_eq_of_root_id hroot hlook_r rfl
  | clearAbs _ _ _ =>
    exact State.lookup_eq_of_root_id hroot hlook_r rfl
  | @freshMutLoan _ Ω₁ _ v ℓ τ u₀ _ _ hupd _ _ _ _ _ =>
    have hne : h.root ≠ .id (.unnamed u₀) := by
      rw [hroot]; intro heq; exact Ident.noConfusion (HoleRoot.id.inj heq)
    rw [State.lookup_set_ne_root Ω₁ (.borrowMut ℓ v) hne] at hlook_r
    exact State.lookup_eq_of_isPureLit_of_update hnotShr hupd hlook_r hpure
      (Or.inl ⟨Val.isAtomic_loanMut ℓ, rfl⟩)
  | @freshSharedLoan _ _ _ v ℓ _ _ hupd _ _ _ _ =>
    exact State.lookup_eq_of_isPureLit_of_update hnotShr hupd hlook_r hpure (Or.inr ⟨ℓ, v, rfl⟩)
  | @reborrowMutBorrow Ω_a Ω₁ h₀ ℓ₀ ℓ₁ v τ u₀ hlook₀ _ hupd _ _ _ _ =>
    have hne : h.root ≠ .id (.unnamed u₀) := by
      rw [hroot]; intro heq; exact Ident.noConfusion (HoleRoot.id.inj heq)
    rw [State.lookup_set_ne_root Ω₁ (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)) hne] at hlook_r
    have hlook₁ : Ω₁.lookup h₀ = some (.borrowMut ℓ₁ v) := State.lookup_of_update hupd
    have hnot_hp : ¬ h.IsPrefixOf h₀ := by
      intro hp
      obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      rw [State.lookup_append hlook_r vh] at hlook₁
      have hbad := Val.isPureLit_of_lookup hpure hlook₁
      simp [Val.isPureLit] at hbad
    by_cases hp₀ : h₀.IsPrefixOf h
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp₀
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · rw [Hole.append_here, hlook₁] at hlook_r
        injection hlook_r with hEq
        subst hEq
        simp [Val.isPureLit] at hpure
      · rw [Hole.append_prepend] at hlook_r ⊢
        have hδ : δ₀ = .borrowMut := by
          by_cases hd : δ₀ = .borrowMut
          · exact hd
          · have hnone : Ω₁.lookup (h₀.step δ₀) = none := by
              cases δ₀ <;> simp_all [State.lookup]
            rw [State.lookup_append_none hnone vh'] at hlook_r
            contradiction
        subst hδ
        have hstep₁ : Ω₁.lookup (h₀.step .borrowMut) = some v := by simp [State.lookup, hlook₁]
        have hstep_a : Ω_a.lookup (h₀.step .borrowMut) = some v := by simp [State.lookup, hlook₀]
        rw [State.lookup_append hstep₁ vh'] at hlook_r
        rw [State.lookup_append hstep_a vh', hlook_r]
    · have hdisj : h₀.Disjoint h := ⟨hp₀, hnot_hp⟩
      rw [← State.lookup_of_update_disjoint hdisj hupd]
      exact hlook_r
  | @freshSharedBorrow _ _ ℓ _ u₀ τ₀ _ _ _ =>
    have hne : h.root ≠ .id (.unnamed u₀) := by
      rw [hroot]; intro heq; exact Ident.noConfusion (HoleRoot.id.inj heq)
    rw [State.lookup_set_ne_root _ (.borrowShr ℓ τ₀) hne] at hlook_r
    exact hlook_r
  | @reborrowSharedLoan _ Ω₁ Ω₂ Ω₃ _ ℓ₀ ℓ₁ _ v_keep v_fresh splits absId regions _ _ _ _ hupd _ hrew _ _ _ _ _ _ _ hrewSplits =>
    have hlook₃ : Ω₃.lookup h = some d := State.lookup_eq_of_root_id hroot hlook_r rfl
    have hlook₂ := hrewSplits.lookup_eq_of_isPureLit hnotShr hlook₃ hpure
    have hlook₁ := hrew.lookup_eq_of_isPureLit hnotShr hlook₂ hpure
    exact State.lookup_eq_of_isPureLit_of_update hnotShr hupd hlook₁ hpure
      (Or.inr ⟨ℓ₁, v_fresh, rfl⟩)
  | @absEndSharedLoan _ _ h₀ _ _ hinAbs _ _ hupd _ _ =>
    have hne_root : h₀.root ≠ h.root := by
      intro heq
      rw [hroot] at heq
      rw [Hole.insideAbs_eq_false_of_root_id heq] at hinAbs
      cases hinAbs
    rw [← State.lookup_of_update_disjoint (Hole.disjoint_of_root_ne_priv hne_root) hupd]
    exact hlook_r
  | absEndDupSharedBorrow _ _ _ _ =>
    exact State.lookup_eq_of_root_id hroot hlook_r rfl
  | @reborrowSharedBorrow _ Ω₁ Ω₂ Ω_r _ ℓ₀ ℓ₁ _ v_keep v_fresh splits absId regions _ _ _ _ hupd hrew _ _ _ _ _ _ hrewSplits =>
    have hlook_r' : Ω_r.lookup h = some d := State.lookup_eq_of_root_id hroot hlook_r rfl
    have hlook₂ := hrewSplits.lookup_eq_of_isPureLit hnotShr hlook_r' hpure
    have hlook₁ := hrew.lookup_eq_of_isPureLit hnotShr hlook₂ hpure
    exact State.lookup_eq_of_isPureLit_of_update hnotShr hupd hlook₁ hpure
      (Or.inr ⟨ℓ₀, v_keep, rfl⟩)
  | absClearValue _ _ _ _ =>
    exact State.lookup_eq_of_root_id hroot hlook_r rfl
  | absDeconstructPair _ _ _ _ _ =>
    exact State.lookup_eq_of_root_id hroot hlook_r rfl
  | absDeconstructSum _ _ _ _ _ =>
    exact State.lookup_eq_of_root_id hroot hlook_r rfl
  | @anonValue _ u₀ v _ _ =>
    have hne : h.root ≠ .id (.unnamed u₀) := by
      rw [hroot]; intro heq; exact Ident.noConfusion (HoleRoot.id.inj heq)
    rw [State.lookup_set_ne_root _ v hne] at hlook_r
    exact hlook_r
  | absPerm _ _ _ =>
    exact State.lookup_eq_of_root_id hroot hlook_r rfl
  | @substLoan Ω_a ℓ_new ℓ_old _ _ =>
    rw [State.lookup_substLoan_of_root_id hroot] at hlook_r
    cases hl : Ω_a.lookup h with
    | none => simp [hl] at hlook_r
    | some u =>
      simp only [hl, Option.map_some, Option.some.injEq] at hlook_r
      have hu_pure : u.isPureLit = Bool.true := by
        rw [← Val.isPureLit_substLoan ℓ_new ℓ_old u, hlook_r, hpure]
      rw [Val.substLoan_eq_of_isPureLit hu_pure ℓ_new ℓ_old] at hlook_r
      subst hlook_r
      rfl
  | @botCongr _ _ _ _ τ₂ _ hupd _ _ =>
    exact State.lookup_eq_of_isPureLit_of_update hnotShr hupd hlook_r hpure
      (Or.inl ⟨Val.isAtomic_bot, rfl⟩)
  | @borrowCongr _ _ _ ℓ _ τ₂ _ _ hv _ hupd _ _ =>
    rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact State.lookup_eq_of_isPureLit_of_update hnotShr hupd hlook_r hpure
        (Or.inl ⟨Val.isAtomic_borrowShr ℓ, rfl⟩)
    · exact State.lookup_eq_of_isPureLit_of_update hnotShr hupd hlook_r hpure
        (Or.inl ⟨Val.isAtomic_borrowRes ℓ, rfl⟩)

/-! #### `Hole.wrapBorrowMut` and `State.wrapBorrowMutHole` -/

def Hole.wrapBorrowMut (y : Var) : Hole → Hole
  | .id i =>
    if i = .var y then .step (.id (.var y)) .borrowMut else .id i
  | .abs absId idx => .abs absId idx
  | .step h₀ δ => .step (h₀.wrapBorrowMut y) δ

@[simp]
theorem Hole.root_wrapBorrowMut (y : Var) (h₀ : Hole) :
    (h₀.wrapBorrowMut y).root = h₀.root := by
  induction h₀ with
  | id i =>
    simp only [Hole.wrapBorrowMut]
    split
    · rename_i heq; subst heq; rfl
    · rfl
  | abs _ _ => rfl
  | step _ _ ih => exact ih

@[simp]
theorem Hole.absId?_wrapBorrowMut (y : Var) (h₀ : Hole) :
    (h₀.wrapBorrowMut y).absId? = h₀.absId? := by
  induction h₀ with
  | id i =>
    simp only [Hole.wrapBorrowMut]
    split <;> rfl
  | abs _ _ => rfl
  | step _ _ ih => exact ih

@[simp]
theorem Hole.insideAbs_wrapBorrowMut (y : Var) (h₀ : Hole) :
    (h₀.wrapBorrowMut y).insideAbs = h₀.insideAbs := by
  induction h₀ with
  | id i =>
    simp only [Hole.wrapBorrowMut]
    split <;> rfl
  | abs _ _ => rfl
  | step _ _ ih => simp [Hole.wrapBorrowMut, Hole.insideAbs, ih]

@[simp]
theorem Hole.insideSharedValue_wrapBorrowMut (y : Var) (h₀ : Hole) :
    (h₀.wrapBorrowMut y).insideSharedValue = h₀.insideSharedValue := by
  induction h₀ with
  | id i =>
    simp only [Hole.wrapBorrowMut]
    split <;> rfl
  | abs _ _ => rfl
  | step _ _ ih => simp [Hole.wrapBorrowMut, Hole.insideSharedValue, ih]

theorem Hole.wrapBorrowMut_of_root_ne {y : Var} {h₀ : Hole}
    (hne : h₀.root ≠ .id (.var y)) :
    h₀.wrapBorrowMut y = h₀ := by
  induction h₀ with
  | id i =>
    have hne_i : i ≠ .var y := fun heq => hne (by subst heq; rfl)
    simp [Hole.wrapBorrowMut, hne_i]
  | abs _ _ => rfl
  | step h₀ δ ih =>
    simp [Hole.wrapBorrowMut, ih hne]

theorem Hole.wrapBorrowMut_id_var_append (y : Var) (vh : ValHole) :
    ((Hole.id (.var y)).append vh).wrapBorrowMut y =
      (Hole.step (.id (.var y)) .borrowMut).append vh := by
  induction vh with
  | here => simp [Hole.append, Hole.wrapBorrowMut]
  | step vh δ ih => simp [Hole.append, Hole.wrapBorrowMut, ih]

theorem Hole.wrapBorrowMut_ne_step_loanShr {y : Var} {h₀ : Hole}
    (hnot : ∀ h', h₀ ≠ .step h' .loanShr) :
    ∀ h', h₀.wrapBorrowMut y ≠ .step h' .loanShr := by
  intro h' heq
  cases h₀ with
  | id i =>
    simp only [Hole.wrapBorrowMut] at heq
    split at heq
    · injection heq with _ hδ; contradiction
    · contradiction
  | abs _ _ => contradiction
  | step h_prev δ =>
    simp only [Hole.wrapBorrowMut] at heq
    injection heq with _ hδ; subst hδ
    exact hnot h_prev rfl

def State.wrapBorrowMutHole (y : Var) (h : Hole) (ℓ : Loan) (τ : Ty) (Ω : State) : State :=
  let Ω₀ : State := { env := Ω.env, abs := [] }
  let env' :=
    ((Ω₀ (.var y)).bind fun v =>
     (Ω₀.update h (.loanMut ℓ τ)).map fun Ω_mid =>
     (Ω_mid.set (.var y) (.borrowMut ℓ v)).env).getD Ω.env
  { env := env', abs := Ω.abs }

@[simp]
theorem State.wrapBorrowMutHole_abs (y : Var) (h : Hole) (ℓ : Loan) (τ : Ty) (Ω : State) :
    (Ω.wrapBorrowMutHole y h ℓ τ).abs = Ω.abs := rfl

@[simp]
theorem State.findAbs?_wrapBorrowMutHole (y : Var) (h : Hole) (ℓ : Loan) (τ : Ty)
    (Ω : State) (absId : AbsId) :
    (Ω.wrapBorrowMutHole y h ℓ τ).findAbs? absId = Ω.findAbs? absId := rfl

theorem State.FreshAbsId.wrapBorrowMutHole {Ω : State} {absId : AbsId}
    (hfresh : Ω.FreshAbsId absId) (y : Var) (h : Hole) (ℓ : Loan) (τ : Ty) :
    (Ω.wrapBorrowMutHole y h ℓ τ).FreshAbsId absId :=
  hfresh

theorem Hole.uniqueAbsIn_wrapBorrowMutHole (y : Var) (h : Hole) (ℓ : Loan) (τ : Ty)
    {h₀ : Hole} {Ω : State} (huniq : h₀.UniqueAbsIn Ω) :
    (h₀.wrapBorrowMut y).UniqueAbsIn (Ω.wrapBorrowMutHole y h ℓ τ) := by
  unfold Hole.UniqueAbsIn at huniq ⊢
  rw [Hole.absId?_wrapBorrowMut]
  rcases ha : h₀.absId? with _ | a <;> rw [ha] at huniq <;> exact huniq

theorem State.wrapBorrowMutHole_pushAbs (y : Var) (h : Hole) (ℓ : Loan) (τ : Ty)
    (Ω : State) (A : RegionAbs) :
    (Ω.pushAbs A).wrapBorrowMutHole y h ℓ τ = (Ω.wrapBorrowMutHole y h ℓ τ).pushAbs A := rfl

theorem State.wrapBorrowMutHole_pushAbsList (y : Var) (h : Hole) (ℓ : Loan) (τ : Ty)
    (Ω : State) (As : List RegionAbs) :
    (Ω.pushAbsList As).wrapBorrowMutHole y h ℓ τ = (Ω.wrapBorrowMutHole y h ℓ τ).pushAbsList As := rfl

theorem State.wrapBorrowMutHole_removeAbs (y : Var) (h : Hole) (ℓ : Loan) (τ : Ty)
    (Ω : State) (absId : AbsId) :
    (Ω.removeAbs absId).wrapBorrowMutHole y h ℓ τ = (Ω.wrapBorrowMutHole y h ℓ τ).removeAbs absId := rfl

theorem State.wrapBorrowMutHole_updateAbsVals (y : Var) (h : Hole) (ℓ : Loan) (τ : Ty)
    (Ω : State) (absId : AbsId) (vals' : List Val) :
    (Ω.updateAbsVals absId vals').wrapBorrowMutHole y h ℓ τ =
      (Ω.wrapBorrowMutHole y h ℓ τ).updateAbsVals absId vals' := rfl

theorem State.wrapBorrowMutHole_eq_of_root_id (y : Var) {h : Hole} {id_p : Ident}
    (hroot : h.root = .id id_p) (ℓ : Loan) (τ : Ty) (Ω : State) :
    Ω.wrapBorrowMutHole y h ℓ τ =
      ((Ω (.var y)).bind fun v =>
       (Ω.update h (.loanMut ℓ τ)).map fun Ω_mid =>
       Ω_mid.set (.var y) (.borrowMut ℓ v)).getD Ω := by
  have hy_eq : ({ env := Ω.env, abs := [] } : State) (.var y) = Ω (.var y) := rfl
  have hupd := State.update_withAbsEmpty_of_root_id (Ω := Ω) hroot (.loanMut ℓ τ)
  unfold State.wrapBorrowMutHole
  dsimp only
  rw [hy_eq]
  cases Ω (.var y) with
  | none => cases Ω; rfl
  | some v =>
    simp only [Option.bind_some, hupd]
    cases hu : Ω.update h (.loanMut ℓ τ) with
    | none => cases Ω; rfl
    | some Ω_mid =>
      have habs : Ω_mid.abs = Ω.abs :=
        State.update_abs_eq_of_not_insideAbs (Hole.insideAbs_eq_false_of_root_id hroot) hu
      apply State.ext
      · intro id; rfl
      · exact habs.symm

theorem State.wrapBorrowMutHole_eq_of_update {Ω Ω_mid : State} {y : Var} {h : Hole}
    {id_p : Ident} {v : Val} {ℓ : Loan} {τ : Ty}
    (hroot : h.root = .id id_p)
    (hy : Ω (.var y) = some v)
    (hupd : Ω.update h (.loanMut ℓ τ) = some Ω_mid) :
    Ω.wrapBorrowMutHole y h ℓ τ = Ω_mid.set (.var y) (.borrowMut ℓ v) := by
  rw [State.wrapBorrowMutHole_eq_of_root_id y hroot ℓ τ Ω, hy, hupd]
  rfl

theorem State.wrapBorrowMutHole_apply_ne {Ω : State} {y : Var} {h : Hole}
    {id_p id : Ident} {ℓ : Loan} {τ : Ty}
    (hroot : h.root = .id id_p)
    (hne_y : id ≠ .var y) (hne_h : h.root ≠ .id id) :
    (Ω.wrapBorrowMutHole y h ℓ τ) id = Ω id := by
  rw [State.wrapBorrowMutHole_eq_of_root_id y hroot ℓ τ Ω]
  cases Ω (.var y) with
  | none => rfl
  | some v =>
    simp only [Option.bind_some]
    cases hupd : Ω.update h (.loanMut ℓ τ) with
    | none => rfl
    | some Ω_mid =>
      simp only [Option.map_some, Option.getD_some]
      rw [State.set_ne _ _ hne_y, State.update_apply_ne_root hupd hne_h]

theorem State.wrapBorrowMutHole_apply_unnamed (y : Var) {x_p : Var} {h : Hole}
    (hroot : h.root = .id (.var x_p)) (ℓ : Loan) (τ : Ty) (Ω : State) (u : Unnamed) :
    (Ω.wrapBorrowMutHole y h ℓ τ) (.unnamed u) = Ω (.unnamed u) :=
  State.wrapBorrowMutHole_apply_ne hroot (fun heq => Ident.noConfusion heq)
    (by rw [hroot]; intro heq; exact Ident.noConfusion (HoleRoot.id.inj heq))

theorem State.wrapBorrowMutHole_set_unnamed (y : Var) {x_p : Var} {h : Hole}
    (hroot : h.root = .id (.var x_p)) (ℓ : Loan) (τ : Ty) (Ω : State) (u : Unnamed) (w : Val) :
    (Ω.set (.unnamed u) w).wrapBorrowMutHole y h ℓ τ =
      (Ω.wrapBorrowMutHole y h ℓ τ).set (.unnamed u) w := by
  have hne_yu : Ident.var y ≠ .unnamed u := fun heq => Ident.noConfusion heq
  have hne_hu : h.root ≠ .id (.unnamed u) := by
    rw [hroot]; intro heq; exact Ident.noConfusion (HoleRoot.id.inj heq)
  rw [State.wrapBorrowMutHole_eq_of_root_id y hroot ℓ τ (Ω.set (.unnamed u) w),
      State.wrapBorrowMutHole_eq_of_root_id y hroot ℓ τ Ω,
      State.set_ne Ω w hne_yu, State.update_set_ne_root Ω w (.loanMut ℓ τ) hne_hu]
  cases Ω (.var y) with
  | none => rfl
  | some v =>
    simp only [Option.bind_some]
    cases Ω.update h (.loanMut ℓ τ) with
    | none => rfl
    | some Ω_mid =>
      simp [State.set_set_comm Ω_mid w (.borrowMut ℓ v) hne_yu.symm]

theorem State.wrapBorrowMutHole_erase_unnamed (y : Var) {x_p : Var} {h : Hole}
    (hroot : h.root = .id (.var x_p)) (ℓ : Loan) (τ : Ty) (Ω : State) (u : Unnamed) :
    (Ω.erase (.unnamed u)).wrapBorrowMutHole y h ℓ τ =
      (Ω.wrapBorrowMutHole y h ℓ τ).erase (.unnamed u) := by
  have hne_yu : Ident.var y ≠ .unnamed u := fun heq => Ident.noConfusion heq
  have hne_hu : h.root ≠ .id (.unnamed u) := by
    rw [hroot]; intro heq; exact Ident.noConfusion (HoleRoot.id.inj heq)
  rw [State.wrapBorrowMutHole_eq_of_root_id y hroot ℓ τ (Ω.erase (.unnamed u)),
      State.wrapBorrowMutHole_eq_of_root_id y hroot ℓ τ Ω,
      State.erase_ne Ω hne_yu, State.update_erase_ne_root Ω (.loanMut ℓ τ) hne_hu]
  cases Ω (.var y) with
  | none => rfl
  | some v =>
    simp only [Option.bind_some]
    cases Ω.update h (.loanMut ℓ τ) with
    | none => rfl
    | some Ω_mid =>
      simp [State.erase_set_ne Ω_mid (.borrowMut ℓ v) hne_yu]

theorem State.wrapBorrowMutHole_substLoan_ne (y : Var) {x_p : Var} {h : Hole}
    (hroot : h.root = .id (.var x_p)) {ℓ ℓ_new ℓ_old : Loan} (hne : ℓ ≠ ℓ_old)
    (τ : Ty) (Ω : State) :
    (Ω.substLoan ℓ_new ℓ_old).wrapBorrowMutHole y h ℓ τ =
      (Ω.wrapBorrowMutHole y h ℓ τ).substLoan ℓ_new ℓ_old := by
  have hbeq : (ℓ == ℓ_old) = Bool.false := beq_false_of_ne hne
  have hloan_eq : (Val.loanMut ℓ τ).substLoan ℓ_new ℓ_old = .loanMut ℓ τ := by
    simp [Val.substLoan, hbeq]
  rw [State.wrapBorrowMutHole_eq_of_root_id y hroot ℓ τ (Ω.substLoan ℓ_new ℓ_old),
      State.wrapBorrowMutHole_eq_of_root_id y hroot ℓ τ Ω,
      State.substLoan_apply]
  cases Ω (.var y) with
  | none => rfl
  | some v =>
    simp only [Option.map_some, Option.bind_some]
    have hupd := State.update_substLoan_of_root_id (Ω := Ω) hroot ℓ_new ℓ_old (.loanMut ℓ τ)
    rw [hloan_eq] at hupd
    rw [hupd]
    cases Ω.update h (.loanMut ℓ τ) with
    | none => rfl
    | some Ω_mid =>
      simp only [Option.map_some, Option.getD_some]
      apply State.ext
      · intro id
        simp only [State.set_apply, State.substLoan_apply]
        by_cases hi : id == .var y
        · simp [hi, Val.substLoan, hbeq]
        · simp [hi]
      · rfl

theorem State.substLoan_wrapBorrowMutHole_self_of_freshLoan (y : Var) {x_p : Var} {h : Hole}
    (hroot : h.root = .id (.var x_p)) {Ω : State} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) (ℓ_r : Loan) (τ : Ty) :
    (Ω.wrapBorrowMutHole y h ℓ τ).substLoan ℓ_r ℓ = Ω.wrapBorrowMutHole y h ℓ_r τ := by
  have hsub_Ω : Ω.substLoan ℓ_r ℓ = Ω := State.substLoan_eq_self_of_freshLoan' hfresh ℓ_r
  rw [State.wrapBorrowMutHole_eq_of_root_id y hroot ℓ τ Ω,
      State.wrapBorrowMutHole_eq_of_root_id y hroot ℓ_r τ Ω]
  cases hy : Ω (.var y) with
  | none =>
    simp only [Option.bind_none, Option.getD_none, hsub_Ω]
  | some v =>
    have hv_false : v.containsLoan ℓ = Bool.false := by
      cases hc : v.containsLoan ℓ
      · rfl
      · exact False.elim (hfresh (Or.inl ⟨.var y, v, hy, hc⟩))
    have hv_sub : v.substLoan ℓ_r ℓ = v := Val.substLoan_eq_self_of_containsLoan_false' hv_false ℓ_r
    have hupd := State.update_substLoan_of_root_id (Ω := Ω) hroot ℓ_r ℓ (.loanMut ℓ τ)
    simp only [hsub_Ω, Val.substLoan, beq_self_eq_true, ↓reduceIte] at hupd
    simp only [Option.bind_some, hupd]
    cases Ω.update h (.loanMut ℓ τ) with
    | none =>
      simp [hsub_Ω]
    | some Ω_mid =>
      simp only [Option.map_some, Option.getD_some]
      apply State.ext
      · intro id
        simp only [State.substLoan_apply, State.set_apply]
        by_cases hi : id == .var y
        · simp [hi, Val.substLoan, hv_sub]
        · simp [hi]
      · rfl

/-! #### Lookup and Update Preservation Under `wrapBorrowMutHole` -/

theorem State.lookup_wrapBorrowMutHole {Ω : State} {y x_p : Var} {h h₀ : Hole}
    {v_y d : Val} {ℓ : Loan} {τ : Ty}
    (_hne_yp : y ≠ x_p)
    (hroot : h.root = .id (.var x_p))
    (hy : Ω (.var y) = some v_y)
    (hd : Ω.lookup h = some d)
    (hdisj : h₀.Disjoint h) :
    (Ω.wrapBorrowMutHole y h ℓ τ).lookup (h₀.wrapBorrowMut y) = Ω.lookup h₀ := by
  have hnotAbs : h.insideAbs = Bool.false := Hole.insideAbs_eq_false_of_root_id hroot
  obtain ⟨Ω_mid, hupd_h, _⟩ := State.update_lookup_self_of_not_insideAbs hnotAbs hd (.loanMut ℓ τ)
  rw [State.wrapBorrowMutHole_eq_of_update hroot hy hupd_h]
  by_cases hy₀ : h₀.root = .id (.var y)
  · obtain ⟨vh, h₀_eq⟩ := Hole.exists_root_append h₀
    rw [hy₀, Hole.ofRoot] at h₀_eq
    subst h₀_eq
    rw [Hole.wrapBorrowMut_id_var_append]
    have hstep : (Ω_mid.set (.var y) (.borrowMut ℓ v_y)).lookup (.step (.id (.var y)) .borrowMut) =
        some v_y := by
      simp [State.lookup]
    have hy_look : Ω.lookup (.id (.var y)) = some v_y := hy
    rw [State.lookup_append hstep vh, State.lookup_append hy_look vh]
  · rw [Hole.wrapBorrowMut_of_root_ne hy₀,
        State.lookup_set_ne_root Ω_mid (.borrowMut ℓ v_y) hy₀,
        State.lookup_of_update_disjoint (Hole.disjoint_symm.mp hdisj) hupd_h]

theorem State.update_wrapBorrowMutHole {Ω Ω' : State} {y x_p : Var} {h h₀ : Hole}
    {v_y d w : Val}
    (hne_yp : y ≠ x_p)
    (hroot : h.root = .id (.var x_p))
    (hy : Ω (.var y) = some v_y)
    (hd : Ω.lookup h = some d)
    (hdisj : h₀.Disjoint h)
    (hupd₀ : Ω.update h₀ w = some Ω')
    (ℓ : Loan) (τ : Ty) :
    (Ω.wrapBorrowMutHole y h ℓ τ).update (h₀.wrapBorrowMut y) w =
      some (Ω'.wrapBorrowMutHole y h ℓ τ) := by
  have hnotAbs : h.insideAbs = Bool.false := Hole.insideAbs_eq_false_of_root_id hroot
  obtain ⟨Ω_mid, hupd_h, _⟩ := State.update_lookup_self_of_not_insideAbs hnotAbs hd (.loanMut ℓ τ)
  have hne_hy : h.root ≠ .id (.var y) := by
    rw [hroot]; intro heq; exact hne_yp (Ident.var.inj (HoleRoot.id.inj heq)).symm
  by_cases hy₀ : h₀.root = .id (.var y)
  · obtain ⟨vh, h₀_eq⟩ := Hole.exists_root_append h₀
    rw [hy₀, Hole.ofRoot] at h₀_eq
    subst h₀_eq
    have hy_look : Ω.lookup (.id (.var y)) = some v_y := hy
    obtain ⟨v_y', hv_upd, hupd_y'⟩ := State.update_append_inv hy_look vh hupd₀
    simp only [State.update, Option.some.injEq] at hupd_y'
    subst hupd_y'
    have hy' : (Ω.set (.var y) v_y') (.var y) = some v_y' := State.set_self Ω (.var y) v_y'
    have hupd_h' : (Ω.set (.var y) v_y').update h (.loanMut ℓ τ) = some (Ω_mid.set (.var y) v_y') := by
      rw [State.update_set_ne_root Ω v_y' (.loanMut ℓ τ) hne_hy, hupd_h]; rfl
    rw [State.wrapBorrowMutHole_eq_of_update hroot hy hupd_h,
        State.wrapBorrowMutHole_eq_of_update hroot hy' hupd_h',
        State.set_set_self, Hole.wrapBorrowMut_id_var_append]
    have hstep : (Ω_mid.set (.var y) (.borrowMut ℓ v_y)).lookup (.step (.id (.var y)) .borrowMut) =
        some v_y := by
      simp [State.lookup]
    rw [State.update_append hstep vh hv_upd]
    simp [State.update, State.lookup, State.set_set_self]
  · obtain ⟨Ω_mid', hupd_mid, hupd_h'⟩ :=
      State.update_comm_of_disjoint (Hole.disjoint_symm.mp hdisj) hupd_h hupd₀
    have hy' : Ω' (.var y) = some v_y := by
      rw [State.update_apply_ne_root hupd₀ hy₀, hy]
    rw [State.wrapBorrowMutHole_eq_of_update hroot hy hupd_h,
        State.wrapBorrowMutHole_eq_of_update hroot hy' hupd_h',
        Hole.wrapBorrowMut_of_root_ne hy₀,
        State.update_set_ne_root Ω_mid (.borrowMut ℓ v_y) w hy₀, hupd_mid]
    rfl

theorem State.reborrowMutBorrow_wrapBorrowMutHole_of_isPrefixOf
    {Ω_a Ω₁ : State} {y x_p : Var} {h h₀ : Hole} {ℓ₀ ℓ₁ ℓ : Loan} {u v_l d : Val} {τ : Ty}
    (hne_yp : y ≠ x_p)
    (hroot : h.root = .id (.var x_p))
    (hy_a : Ω_a (.var y) = some v_l)
    (hd_a : Ω_a.lookup h = some d)
    (hpure : d.isPureLit = Bool.true)
    (hd_sz : d.sizeof = τ.sizeof)
    (hd_ty : EqUpToRegions d.ty τ)
    (hlook₀ : Ω_a.lookup h₀ = some (.borrowMut ℓ₀ u))
    (hupd₀ : Ω_a.update h₀ (.borrowMut ℓ₁ u) = some Ω₁)
    (hp₀ : h₀.IsPrefixOf h) :
    ∃ u',
      u'.sizeof = u.sizeof ∧
      EqUpToRegions u'.ty u.ty ∧
      (Ω_a.wrapBorrowMutHole y h ℓ τ).lookup h₀ = some (.borrowMut ℓ₀ u') ∧
      (Ω_a.wrapBorrowMutHole y h ℓ τ).update h₀ (.borrowMut ℓ₁ u') =
        some (Ω₁.wrapBorrowMutHole y h ℓ τ) := by
  obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp₀
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
  · rw [Hole.append_here, hlook₀] at hd_a
    injection hd_a with hEq; subst hEq
    simp [Val.isPureLit] at hpure
  · rw [Hole.append_prepend] at hd_a hroot ⊢
    have hδ : δ = .borrowMut := by
      by_cases htest : δ = .borrowMut
      · exact htest
      · have hnone : Ω_a.lookup (h₀.step δ) = none := by
          cases δ <;> simp_all [State.lookup]
        rw [State.lookup_append_none hnone vh'] at hd_a
        contradiction
    subst hδ
    have hlook_step : Ω_a.lookup (h₀.step .borrowMut) = some u := by
      simp [State.lookup, hlook₀]
    have hu_look : u.lookup vh' = some d := by
      rw [← State.lookup_append hlook_step vh']
      exact hd_a
    obtain ⟨u', hu_upd, _⟩ := Val.update_lookup_self u vh' hu_look (.loanMut ℓ τ)
    have hsize_u' : u'.sizeof = u.sizeof :=
      Val.update_sizeof_eq hu_look hu_upd (by simp [Val.sizeof, hd_sz])
    have hty_u' : EqUpToRegions u'.ty u.ty :=
      Val.update_ty_eqUpToRegions hu_look hu_upd hd_ty.symm
    obtain ⟨Ω_a_mid, hupd_a_mid, hlook_a_mid⟩ := State.update_lookup_self hlook₀ (.borrowMut ℓ₀ u')
    have hupd_a_h : Ω_a.update ((h₀.step .borrowMut).append vh') (.loanMut ℓ τ) = some Ω_a_mid := by
      rw [State.update_append hlook_step vh' hu_upd]
      simp [State.update, hlook₀, hupd_a_mid]
    have hlook₁ : Ω₁.lookup h₀ = some (.borrowMut ℓ₁ u) := State.lookup_of_update hupd₀
    have hlook₁_step : Ω₁.lookup (h₀.step .borrowMut) = some u := by
      simp [State.lookup, hlook₁]
    have hroot₀ : h₀.root = .id (.var x_p) := by
      simpa [Hole.root] using hroot
    have hne_root₀ : h₀.root ≠ .id (.var y) := by
      rw [hroot₀]; intro heq; exact hne_yp (Ident.var.inj (HoleRoot.id.inj heq)).symm
    have hy₁ : Ω₁ (.var y) = some v_l := by
      rw [State.update_apply_ne_root hupd₀ hne_root₀, hy_a]
    obtain ⟨Ω₁_mid, hupd₁_mid, _⟩ := State.update_lookup_self hlook₀ (.borrowMut ℓ₁ u')
    have hupd₁_h : Ω₁.update ((h₀.step .borrowMut).append vh') (.loanMut ℓ τ) = some Ω₁_mid := by
      rw [State.update_append hlook₁_step vh' hu_upd]
      simp [State.update, hlook₁, State.update_idem hupd₀, hupd₁_mid]
    rw [State.wrapBorrowMutHole_eq_of_update hroot hy_a hupd_a_h,
        State.wrapBorrowMutHole_eq_of_update hroot hy₁ hupd₁_h]
    refine ⟨u', hsize_u', hty_u', ?_, ?_⟩
    · rw [State.lookup_set_ne_root Ω_a_mid (.borrowMut ℓ v_l) hne_root₀, hlook_a_mid]
    · rw [State.update_set_ne_root Ω_a_mid (.borrowMut ℓ v_l) (.borrowMut ℓ₁ u') hne_root₀,
          State.update_idem hupd_a_mid (.borrowMut ℓ₁ u'), hupd₁_mid]
      rfl

/-! #### Freshness, Containment, and `ValidSubstLoan` Under `wrapBorrowMutHole` -/

theorem State.containsLoanMut_of_lookup_not_insideAbs {Ω : State} {h : Hole} {u : Val} {ℓ : Loan}
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω.lookup h = some u)
    (hcon : u.containsLoanMut ℓ = Bool.true) :
    Ω.containsLoanMut ℓ := by
  induction h generalizing u with
  | id i => exact Or.inl ⟨i, u, hlook, hcon⟩
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h₀ δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [State.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals
      rename_i hmatch; cases hlook
      exact ih hnotAbs hmatch (by simp [Val.containsLoanMut, hcon])

theorem State.containsLoanMut_of_update_not_insideAbs {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
    (hnotAbs : h.insideAbs = Bool.false)
    (hupd : Ω.update h w = some Ω')
    (hcon : Ω'.containsLoanMut ℓ) :
    Ω.containsLoanMut ℓ ∨ w.containsLoanMut ℓ = Bool.true := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    rcases hcon with ⟨id', u, hlook, hcon_u⟩ | ⟨A, hA, hcon_A⟩
    · simp only [State.set_apply] at hlook
      split at hlook
      · cases hlook; exact Or.inr hcon_u
      · exact Or.inl (Or.inl ⟨id', u, hlook, hcon_u⟩)
    · exact Or.inl (Or.inr ⟨A, hA, hcon_A⟩)
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h₀ δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    · rename_i v₀ v₁ hmatch
      rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · simp only [Val.containsLoanMut, Bool.or_eq_true] at hcon_w
        rcases hcon_w with h₁ | h₂
        · exact Or.inr h₁
        · exact Or.inl (State.containsLoanMut_of_lookup_not_insideAbs hnotAbs hmatch
            (by simp [Val.containsLoanMut, h₂]))
    · rename_i v₀ v₁ hmatch
      rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · simp only [Val.containsLoanMut, Bool.or_eq_true] at hcon_w
        rcases hcon_w with h₁ | h₂
        · exact Or.inl (State.containsLoanMut_of_lookup_not_insideAbs hnotAbs hmatch
            (by simp [Val.containsLoanMut, h₁]))
        · exact Or.inr h₂
    · rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · exact Or.inr hcon_w
    · rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · exact Or.inr hcon_w
    · rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · exact Or.inr hcon_w
    · rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · exact Or.inr hcon_w

theorem State.containsBorrowMut_of_lookup_not_insideAbs {Ω : State} {h : Hole} {u : Val} {ℓ : Loan}
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω.lookup h = some u)
    (hcon : u.containsBorrowMut ℓ = Bool.true) :
    Ω.containsBorrowMut ℓ := by
  induction h generalizing u with
  | id i => exact Or.inl ⟨i, u, hlook, hcon⟩
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h₀ δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [State.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals
      rename_i hmatch; cases hlook
      exact ih hnotAbs hmatch (by simp [Val.containsBorrowMut, hcon])

theorem State.containsBorrowMut_of_update_not_insideAbs {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
    (hnotAbs : h.insideAbs = Bool.false)
    (hupd : Ω.update h w = some Ω')
    (hcon : Ω'.containsBorrowMut ℓ) :
    Ω.containsBorrowMut ℓ ∨ w.containsBorrowMut ℓ = Bool.true := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    rcases hcon with ⟨id', u, hlook, hcon_u⟩ | ⟨A, hA, hcon_A⟩
    · simp only [State.set_apply] at hlook
      split at hlook
      · cases hlook; exact Or.inr hcon_u
      · exact Or.inl (Or.inl ⟨id', u, hlook, hcon_u⟩)
    · exact Or.inl (Or.inr ⟨A, hA, hcon_A⟩)
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h₀ δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    · rename_i v₀ v₁ hmatch
      rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · simp only [Val.containsBorrowMut, Bool.or_eq_true] at hcon_w
        rcases hcon_w with h₁ | h₂
        · exact Or.inr h₁
        · exact Or.inl (State.containsBorrowMut_of_lookup_not_insideAbs hnotAbs hmatch
            (by simp [Val.containsBorrowMut, h₂]))
    · rename_i v₀ v₁ hmatch
      rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · simp only [Val.containsBorrowMut, Bool.or_eq_true] at hcon_w
        rcases hcon_w with h₁ | h₂
        · exact Or.inl (State.containsBorrowMut_of_lookup_not_insideAbs hnotAbs hmatch
            (by simp [Val.containsBorrowMut, h₁]))
        · exact Or.inr h₂
    · rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · exact Or.inr hcon_w
    · rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · exact Or.inr hcon_w
    · rename_i ℓ' v₀ hmatch
      rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · simp only [Val.containsBorrowMut, Bool.or_eq_true] at hcon_w
        rcases hcon_w with h₁ | h₂
        · exact Or.inl (State.containsBorrowMut_of_lookup_not_insideAbs hnotAbs hmatch
            (by simp [Val.containsBorrowMut, h₁]))
        · exact Or.inr h₂
    · rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · exact Or.inr hcon_w

theorem State.FreshSym.wrapBorrowMutHole {Ω : State} {σ : SymId}
    (hfresh : Ω.FreshSym σ) (y : Var) {h : Hole} {id_p : Ident}
    (hroot : h.root = .id id_p) (ℓ : Loan) (τ : Ty) :
    (Ω.wrapBorrowMutHole y h ℓ τ).FreshSym σ := by
  have hnotAbs : h.insideAbs = Bool.false := Hole.insideAbs_eq_false_of_root_id hroot
  rw [State.wrapBorrowMutHole_eq_of_root_id y hroot ℓ τ Ω]
  cases hy : Ω (.var y) with
  | none => exact hfresh
  | some v =>
    simp only [Option.bind_some]
    cases hupd : Ω.update h (.loanMut ℓ τ) with
    | none => exact hfresh
    | some Ω_mid =>
      simp only [Option.map_some, Option.getD_some]
      intro hcon
      rcases State.containsSym_of_update_not_insideAbs (h := .id (.var y)) rfl rfl hcon with hcon_mid | hcon_v
      · rcases State.containsSym_of_update_not_insideAbs hnotAbs hupd hcon_mid with hcon_Ω | hcon_l
        · exact hfresh hcon_Ω
        · simp [Val.containsSym] at hcon_l
      · exact hfresh (Or.inl ⟨.var y, v, hy, hcon_v⟩)

theorem State.FreshLoan.wrapBorrowMutHole_ne {Ω : State} {ℓ ℓ' : Loan}
    (hfresh : Ω.FreshLoan ℓ') (hne : ℓ' ≠ ℓ) (y : Var) {h : Hole} {id_p : Ident}
    (hroot : h.root = .id id_p) (τ : Ty) :
    (Ω.wrapBorrowMutHole y h ℓ τ).FreshLoan ℓ' := by
  have hnotAbs : h.insideAbs = Bool.false := Hole.insideAbs_eq_false_of_root_id hroot
  have hbeq : (ℓ' == ℓ) = Bool.false := beq_false_of_ne hne
  rw [State.wrapBorrowMutHole_eq_of_root_id y hroot ℓ τ Ω]
  cases hy : Ω (.var y) with
  | none => exact hfresh
  | some v =>
    simp only [Option.bind_some]
    cases hupd : Ω.update h (.loanMut ℓ τ) with
    | none => exact hfresh
    | some Ω_mid =>
      simp only [Option.map_some, Option.getD_some]
      intro hcon
      rcases State.containsLoan_of_update_not_insideAbs (h := .id (.var y)) rfl rfl hcon with hcon_mid | hcon_v
      · rcases State.containsLoan_of_update_not_insideAbs hnotAbs hupd hcon_mid with hcon_Ω | hcon_l
        · exact hfresh hcon_Ω
        · simp [Val.containsLoan, hbeq] at hcon_l
      · simp only [Val.containsLoan, hbeq, Bool.false_or] at hcon_v
        exact hfresh (Or.inl ⟨.var y, v, hy, hcon_v⟩)

theorem State.not_containsBorrowShrRes_wrapBorrowMutHole {Ω : State} {ℓ' : Loan}
    (hno : ¬ Ω.containsBorrowShrRes ℓ') (y : Var) {h : Hole} {id_p : Ident}
    (hroot : h.root = .id id_p) (ℓ : Loan) (τ : Ty) :
    ¬ (Ω.wrapBorrowMutHole y h ℓ τ).containsBorrowShrRes ℓ' := by
  have hnotAbs : h.insideAbs = Bool.false := Hole.insideAbs_eq_false_of_root_id hroot
  rw [State.wrapBorrowMutHole_eq_of_root_id y hroot ℓ τ Ω]
  cases hy : Ω (.var y) with
  | none => exact hno
  | some v =>
    simp only [Option.bind_some]
    cases hupd : Ω.update h (.loanMut ℓ τ) with
    | none => exact hno
    | some Ω_mid =>
      simp only [Option.map_some, Option.getD_some]
      intro hcon
      rcases State.containsBorrowShrRes_of_update_not_insideAbs (h := .id (.var y)) rfl rfl hcon with hcon_mid | hcon_v
      · rcases State.containsBorrowShrRes_of_update_not_insideAbs hnotAbs hupd hcon_mid with hcon_Ω | hcon_l
        · exact hno hcon_Ω
        · simp [Val.containsBorrowShrRes] at hcon_l
      · exact hno (Or.inl ⟨.var y, v, hy, hcon_v⟩)

theorem State.not_containsLoanShr_wrapBorrowMutHole {Ω : State} {ℓ' : Loan}
    (hno : ¬ Ω.containsLoanShr ℓ') (y : Var) {h : Hole} {id_p : Ident}
    (hroot : h.root = .id id_p) (ℓ : Loan) (τ : Ty) :
    ¬ (Ω.wrapBorrowMutHole y h ℓ τ).containsLoanShr ℓ' := by
  have hnotAbs : h.insideAbs = Bool.false := Hole.insideAbs_eq_false_of_root_id hroot
  rw [State.wrapBorrowMutHole_eq_of_root_id y hroot ℓ τ Ω]
  cases hy : Ω (.var y) with
  | none => exact hno
  | some v =>
    simp only [Option.bind_some]
    cases hupd : Ω.update h (.loanMut ℓ τ) with
    | none => exact hno
    | some Ω_mid =>
      simp only [Option.map_some, Option.getD_some]
      intro hcon
      rcases State.containsLoanShr_of_update_not_insideAbs (h := .id (.var y)) rfl rfl hcon with hcon_mid | hcon_v
      · rcases State.containsLoanShr_of_update_not_insideAbs hnotAbs hupd hcon_mid with hcon_Ω | hcon_l
        · exact hno hcon_Ω
        · simp [Val.containsLoanShr] at hcon_l
      · exact hno (Or.inl ⟨.var y, v, hy, hcon_v⟩)

theorem State.not_containsLoanMut_wrapBorrowMutHole_ne {Ω : State} {ℓ ℓ' : Loan}
    (hno : ¬ Ω.containsLoanMut ℓ') (hne : ℓ' ≠ ℓ) (y : Var) {h : Hole} {id_p : Ident}
    (hroot : h.root = .id id_p) (τ : Ty) :
    ¬ (Ω.wrapBorrowMutHole y h ℓ τ).containsLoanMut ℓ' := by
  have hnotAbs : h.insideAbs = Bool.false := Hole.insideAbs_eq_false_of_root_id hroot
  have hbeq : (ℓ' == ℓ) = Bool.false := beq_false_of_ne hne
  rw [State.wrapBorrowMutHole_eq_of_root_id y hroot ℓ τ Ω]
  cases hy : Ω (.var y) with
  | none => exact hno
  | some v =>
    simp only [Option.bind_some]
    cases hupd : Ω.update h (.loanMut ℓ τ) with
    | none => exact hno
    | some Ω_mid =>
      simp only [Option.map_some, Option.getD_some]
      intro hcon
      rcases State.containsLoanMut_of_update_not_insideAbs (h := .id (.var y)) rfl rfl hcon with hcon_mid | hcon_v
      · rcases State.containsLoanMut_of_update_not_insideAbs hnotAbs hupd hcon_mid with hcon_Ω | hcon_l
        · exact hno hcon_Ω
        · simp [Val.containsLoanMut, hbeq] at hcon_l
      · exact hno (Or.inl ⟨.var y, v, hy, hcon_v⟩)

theorem State.not_containsBorrowMut_wrapBorrowMutHole_ne {Ω : State} {ℓ ℓ' : Loan}
    (hno : ¬ Ω.containsBorrowMut ℓ') (hne : ℓ' ≠ ℓ) (y : Var) {h : Hole} {id_p : Ident}
    (hroot : h.root = .id id_p) (τ : Ty) :
    ¬ (Ω.wrapBorrowMutHole y h ℓ τ).containsBorrowMut ℓ' := by
  have hnotAbs : h.insideAbs = Bool.false := Hole.insideAbs_eq_false_of_root_id hroot
  have hbeq : (ℓ' == ℓ) = Bool.false := beq_false_of_ne hne
  rw [State.wrapBorrowMutHole_eq_of_root_id y hroot ℓ τ Ω]
  cases hy : Ω (.var y) with
  | none => exact hno
  | some v =>
    simp only [Option.bind_some]
    cases hupd : Ω.update h (.loanMut ℓ τ) with
    | none => exact hno
    | some Ω_mid =>
      simp only [Option.map_some, Option.getD_some]
      intro hcon
      rcases State.containsBorrowMut_of_update_not_insideAbs (h := .id (.var y)) rfl rfl hcon with hcon_mid | hcon_v
      · rcases State.containsBorrowMut_of_update_not_insideAbs hnotAbs hupd hcon_mid with hcon_Ω | hcon_l
        · exact hno hcon_Ω
        · simp [Val.containsBorrowMut] at hcon_l
      · simp only [Val.containsBorrowMut, hbeq, Bool.false_or] at hcon_v
        exact hno (Or.inl ⟨.var y, v, hy, hcon_v⟩)

theorem State.wrapBorrowMutHole_decomp {Ω : State} {y x_p : Var} {h : Hole} {v_y d : Val}
    (hroot : h.root = .id (.var x_p))
    (hy : Ω (.var y) = some v_y)
    (hd : Ω.lookup h = some d)
    (ℓ : Loan) (τ : Ty) :
    ∃ vh_p v_xp v_xp',
      h = (Hole.id (.var x_p)).append vh_p ∧
      Ω (.var x_p) = some v_xp ∧
      v_xp.lookup vh_p = some d ∧
      v_xp.update vh_p (.loanMut ℓ τ) = some v_xp' ∧
      Ω.update h (.loanMut ℓ τ) = some (Ω.set (.var x_p) v_xp') ∧
      Ω.wrapBorrowMutHole y h ℓ τ =
        (Ω.set (.var x_p) v_xp').set (.var y) (.borrowMut ℓ v_y) := by
  obtain ⟨vh_p, hp_eq⟩ := Hole.exists_root_append h
  rw [hroot, Hole.ofRoot] at hp_eq
  cases hxp : Ω (.var x_p) with
  | none =>
    have hnone : Ω.lookup h = none := by
      rw [hp_eq]
      exact State.lookup_append_none (h := .id (.var x_p)) hxp vh_p
    rw [hnone] at hd
    cases hd
  | some v_xp =>
    have hd_sub : v_xp.lookup vh_p = some d := by
      rw [← State.lookup_append (h := .id (.var x_p)) hxp vh_p, ← hp_eq, hd]
    obtain ⟨v_xp', hv_upd, _⟩ := Val.update_lookup_self v_xp vh_p hd_sub (.loanMut ℓ τ)
    have hupd_h : Ω.update h (.loanMut ℓ τ) = some (Ω.set (.var x_p) v_xp') := by
      rw [hp_eq, State.update_append (h := .id (.var x_p)) hxp vh_p hv_upd]
      rfl
    exact ⟨vh_p, v_xp, v_xp', hp_eq, rfl, hd_sub, hv_upd, hupd_h,
      State.wrapBorrowMutHole_eq_of_update hroot hy hupd_h⟩

theorem State.containsBorrowShrRes_wrapBorrowMutHole_of_contains
    {Ω : State} {y x_p : Var} {h : Hole} {v_y d : Val} {ℓ ℓ' : Loan} {τ : Ty}
    (hne_yp : y ≠ x_p)
    (hroot : h.root = .id (.var x_p))
    (hy : Ω (.var y) = some v_y)
    (hd : Ω.lookup h = some d)
    (hpure : d.isPureLit = Bool.true)
    (hcon : Ω.containsBorrowShrRes ℓ') :
    (Ω.wrapBorrowMutHole y h ℓ τ).containsBorrowShrRes ℓ' := by
  obtain ⟨vh_p, v_xp, v_xp', _, hxp, hd_sub, hv_upd, _, hwrap_eq⟩ :=
    State.wrapBorrowMutHole_decomp hroot hy hd ℓ τ
  rw [hwrap_eq]
  rcases hcon with ⟨id', u, hid', hu⟩ | ⟨A, hA, hA_con⟩
  · by_cases hiy : id' = .var y
    · subst hiy
      rw [hy] at hid'; injection hid' with hEq; subst hEq
      exact Or.inl ⟨.var y, .borrowMut ℓ v_y, State.set_self _ _ _, hu⟩
    · by_cases hix : id' = .var x_p
      · subst hix
        rw [hxp] at hid'; injection hid' with hEq; subst hEq
        have hne_id : Ident.var x_p ≠ .var y := fun heq => hne_yp (Ident.var.inj heq).symm
        let f : Val → Nat := fun | .borrowShr ℓ'' _ | .borrowRes ℓ'' _ => if ℓ' == ℓ'' then 1 else 0 | _ => 0
        have hsum := Val.treeSum_update_add f hd_sub hv_upd
        have hd_zero : d.treeSum f = 0 := by
          cases hd_b : d.containsBorrowShrRes ℓ'
          · apply Classical.byContradiction
            intro hnz
            have htr := (Val.containsBorrowShrRes_iff_treeSum_pos ℓ' d).mpr (Nat.pos_of_ne_zero hnz)
            rw [hd_b] at htr; cases htr
          · rw [Val.containsBorrowShrRes_false_of_isPureLit hpure ℓ'] at hd_b; cases hd_b
        have hpos : 1 ≤ v_xp.treeSum f := (Val.containsBorrowShrRes_iff_treeSum_pos ℓ' v_xp).mp hu
        have hpos' : 1 ≤ v_xp'.treeSum f := by
          simp only [f, Val.treeSum] at hsum hd_zero hpos ⊢
          omega
        exact Or.inl ⟨.var x_p, v_xp',
          by rw [State.set_ne _ _ hne_id, State.set_self],
          (Val.containsBorrowShrRes_iff_treeSum_pos ℓ' v_xp').mpr hpos'⟩
      · exact Or.inl ⟨id', u,
          by rw [State.set_ne _ _ hiy, State.set_ne _ _ hix, hid'], hu⟩
  · exact Or.inr ⟨A, hA, hA_con⟩

theorem State.ValidSubstLoan.wrapBorrowMutHole_ne
    {Ω : State} {y x_p : Var} {h : Hole} {v_y d : Val} {ℓ ℓ_old : Loan} {τ : Ty}
    (hne_yp : y ≠ x_p)
    (hroot : h.root = .id (.var x_p))
    (hy : Ω (.var y) = some v_y)
    (hd : Ω.lookup h = some d)
    (hpure : d.isPureLit = Bool.true)
    (hne_loan : ℓ_old ≠ ℓ)
    (hvalid : Ω.ValidSubstLoan ℓ_old) :
    (Ω.wrapBorrowMutHole y h ℓ τ).ValidSubstLoan ℓ_old := by
  obtain ⟨vh_p, v_xp, v_xp', _, hxp, hd_sub, hv_upd, _, hwrap_eq⟩ :=
    State.wrapBorrowMutHole_decomp hroot hy hd ℓ τ
  have hbeq : (ℓ_old == ℓ) = Bool.false := beq_false_of_ne hne_loan
  have hne_id : Ident.var x_p ≠ .var y := fun heq => hne_yp (Ident.var.inj heq).symm
  have hcnt_xp : v_xp'.countBorrowMut ℓ_old = v_xp.countBorrowMut ℓ_old := by
    have hs := Val.treeSum_update_add (fBorMut ℓ_old) hd_sub hv_upd
    simp only [Val.treeSum_borMut_eq, Val.treeSum, fBorMut] at hs
    rw [Val.countBorrowMut_zero_of_isPureLit hpure ℓ_old] at hs
    omega
  have hbm_xp : v_xp'.containsBorrowMut ℓ_old = v_xp.containsBorrowMut ℓ_old := by
    apply Bool.eq_iff_iff.mpr
    rw [Val.containsBorrowMut_iff_countBorrowMut_pos, Val.containsBorrowMut_iff_countBorrowMut_pos, hcnt_xp]
  have hcnt_y : (Val.borrowMut ℓ v_y).countBorrowMut ℓ_old = v_y.countBorrowMut ℓ_old := by
    simp [Val.countBorrowMut, hbeq]
  have hbm_y : (Val.borrowMut ℓ v_y).containsBorrowMut ℓ_old = v_y.containsBorrowMut ℓ_old := by
    simp [Val.containsBorrowMut, hbeq]
  have hpointwise : ∀ id' u',
      ((Ω.set (.var x_p) v_xp').set (.var y) (.borrowMut ℓ v_y)) id' = some u' →
      ∃ u, Ω id' = some u ∧
        u'.countBorrowMut ℓ_old = u.countBorrowMut ℓ_old ∧
        u'.containsBorrowMut ℓ_old = u.containsBorrowMut ℓ_old := by
    intro id' u' hlook'
    by_cases hiy : id' = .var y
    · subst hiy
      rw [State.set_self] at hlook'; injection hlook' with hEq; subst hEq
      exact ⟨v_y, hy, hcnt_y, hbm_y⟩
    · rw [State.set_ne _ _ hiy] at hlook'
      by_cases hix : id' = .var x_p
      · subst hix
        rw [State.set_self] at hlook'; injection hlook' with hEq; subst hEq
        exact ⟨v_xp, hxp, hcnt_xp, hbm_xp⟩
      · rw [State.set_ne _ _ hix] at hlook'
        exact ⟨u', hlook', rfl, rfl⟩
  rcases hvalid with ⟨hlm, hamo, hnls, hnbr⟩ | ⟨hls, hnlm, hnbm⟩
  · left
    refine ⟨?_, ?_,
      State.not_containsLoanShr_wrapBorrowMutHole hnls y hroot ℓ τ,
      State.not_containsBorrowShrRes_wrapBorrowMutHole hnbr y hroot ℓ τ⟩
    · rw [hwrap_eq]
      rcases hlm with ⟨id', u, hid', hu⟩ | ⟨A, hA, hA_lm⟩
      · by_cases hiy : id' = .var y
        · subst hiy
          rw [hy] at hid'; injection hid' with hEq; subst hEq
          exact Or.inl ⟨.var y, .borrowMut ℓ v_y, State.set_self _ _ _, hu⟩
        · by_cases hix : id' = .var x_p
          · subst hix
            rw [hxp] at hid'; injection hid' with hEq; subst hEq
            let f : Val → Nat := fLoanMut ℓ_old
            have hsum := Val.treeSum_update_add f hd_sub hv_upd
            have hd_zero : d.treeSum f = 0 := by
              cases hd_m : d.containsLoanMut ℓ_old
              · apply Classical.byContradiction
                intro hnz
                have htr := (Val.containsLoanMut_iff_treeSum_pos ℓ_old d).mpr (Nat.pos_of_ne_zero hnz)
                rw [hd_m] at htr; cases htr
              · rw [Val.containsLoanMut_false_of_isPureLit hpure ℓ_old] at hd_m; cases hd_m
            have hpos := (Val.containsLoanMut_iff_treeSum_pos ℓ_old v_xp).mp hu
            have hpos' : 1 ≤ v_xp'.treeSum f := by
              simp only [f, Val.treeSum, fLoanMut, hbeq, Bool.false_eq_true, ↓reduceIte] at hsum hd_zero hpos ⊢
              omega
            exact Or.inl ⟨.var x_p, v_xp',
              by rw [State.set_ne _ _ hne_id, State.set_self],
              (Val.containsLoanMut_iff_treeSum_pos ℓ_old v_xp').mpr hpos'⟩
          · exact Or.inl ⟨id', u, by rw [State.set_ne _ _ hiy, State.set_ne _ _ hix, hid'], hu⟩
      · exact Or.inr ⟨A, hA, hA_lm⟩
    · rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
      rw [hwrap_eq]
      refine ⟨?_, ?_, habs, ?_⟩
      · intro id' u' hlook'
        obtain ⟨u, hid, hc, _⟩ := hpointwise id' u' hlook'
        rw [hc]
        exact hcnt id' u hid
      · intro id₁ id₂ u₁' u₂' hne₁₂ hlook₁ hlook₂ hb₁
        obtain ⟨u₁, hid₁, _, hb_eq₁⟩ := hpointwise id₁ u₁' hlook₁
        obtain ⟨u₂, hid₂, _, hb_eq₂⟩ := hpointwise id₂ u₂' hlook₂
        rw [hb_eq₁] at hb₁
        rw [hb_eq₂]
        exact hpair id₁ id₂ u₁ u₂ hne₁₂ hid₁ hid₂ hb₁
      · rintro ⟨⟨id', u', hlook', hb'⟩, habs_pos⟩
        obtain ⟨u, hid, _, hb_eq⟩ := hpointwise id' u' hlook'
        rw [hb_eq] at hb'
        exact hcross ⟨⟨id', u, hid, hb'⟩, habs_pos⟩
  · right
    refine ⟨?_,
      State.not_containsLoanMut_wrapBorrowMutHole_ne hnlm hne_loan y hroot τ,
      State.not_containsBorrowMut_wrapBorrowMutHole_ne hnbm hne_loan y hroot τ⟩
    rw [hwrap_eq]
    rcases hls with ⟨id', u, hid', hu⟩ | ⟨A, hA, hA_ls⟩
    · by_cases hiy : id' = .var y
      · subst hiy
        rw [hy] at hid'; injection hid' with hEq; subst hEq
        exact Or.inl ⟨.var y, .borrowMut ℓ v_y, State.set_self _ _ _, hu⟩
      · by_cases hix : id' = .var x_p
        · subst hix
          rw [hxp] at hid'; injection hid' with hEq; subst hEq
          let f : Val → Nat := fLoanShr ℓ_old
          have hsum := Val.treeSum_update_add f hd_sub hv_upd
          have hd_zero : d.treeSum f = 0 := by
            cases hd_s : d.containsLoanShr ℓ_old
            · apply Classical.byContradiction
              intro hnz
              have htr := (Val.containsLoanShr_iff_treeSum_pos ℓ_old d).mpr (Nat.pos_of_ne_zero hnz)
              rw [hd_s] at htr; cases htr
            · rw [Val.containsLoanShr_false_of_isPureLit hpure ℓ_old] at hd_s; cases hd_s
          have hpos := (Val.containsLoanShr_iff_treeSum_pos ℓ_old v_xp).mp hu
          have hpos' : 1 ≤ v_xp'.treeSum f := by
            simp only [f, Val.treeSum, fLoanShr] at hsum hd_zero hpos ⊢
            omega
          exact Or.inl ⟨.var x_p, v_xp',
            by rw [State.set_ne _ _ hne_id, State.set_self],
            (Val.containsLoanShr_iff_treeSum_pos ℓ_old v_xp').mpr hpos'⟩
        · exact Or.inl ⟨id', u, by rw [State.set_ne _ _ hiy, State.set_ne _ _ hix, hid'], hu⟩
    · exact Or.inr ⟨A, hA, hA_ls⟩

theorem State.ValidSubstLoan.wrapBorrowMutHole_self_of_freshLoan
    {Ω : State} {y x_p : Var} {h : Hole} {v_y d : Val} {ℓ : Loan} {τ : Ty}
    (hne_yp : y ≠ x_p)
    (hroot : h.root = .id (.var x_p))
    (hy : Ω (.var y) = some v_y)
    (hd : Ω.lookup h = some d)
    (hfresh : Ω.FreshLoan ℓ) :
    (Ω.wrapBorrowMutHole y h ℓ τ).ValidSubstLoan ℓ := by
  obtain ⟨vh_p, v_xp, v_xp', hp_eq, hxp, hd_sub, hv_upd, hupd_h, hwrap_eq⟩ :=
    State.wrapBorrowMutHole_decomp hroot hy hd ℓ τ
  have hnotAbs : h.insideAbs = Bool.false := Hole.insideAbs_eq_false_of_root_id hroot
  have hne_hy : h.root ≠ .id (.var y) := by
    rw [hroot]; intro heq; exact hne_yp (Ident.var.inj (HoleRoot.id.inj heq)).symm
  left
  refine ⟨?_, ?_,
    State.not_containsLoanShr_wrapBorrowMutHole (State.not_containsLoanShr_of_freshLoan hfresh) y hroot ℓ τ,
    State.not_containsBorrowShrRes_wrapBorrowMutHole
      (fun hc => hfresh (by
        rcases hc with ⟨id', u, hid', hu⟩ | ⟨A, hA, hA_br⟩
        · exact Or.inl ⟨id', u, hid', Val.containsLoan_of_containsBorrowShrRes_priv hu⟩
        · obtain ⟨w, hw, hbr⟩ := List.any_eq_true.mp hA_br
          exact Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨w, hw, Val.containsLoan_of_containsBorrowShrRes_priv hbr⟩⟩))
      y hroot ℓ τ⟩
  · rw [hwrap_eq]
    have hlook_wrap : ((Ω.set (.var x_p) v_xp').set (.var y) (.borrowMut ℓ v_y)).lookup h =
        some (.loanMut ℓ τ) := by
      rw [State.lookup_set_ne_root _ _ hne_hy]
      exact State.lookup_of_update hupd_h
    exact State.containsLoanMut_of_lookup_not_insideAbs hnotAbs hlook_wrap (by simp [Val.containsLoanMut])
  · rw [hwrap_eq]
    have hno_bm_mid : ∀ id' u, (Ω.set (.var x_p) v_xp') id' = some u → u.containsBorrowMut ℓ = Bool.false := by
      intro id' u hid'
      cases hb : u.containsBorrowMut ℓ
      · rfl
      · rcases State.containsBorrowMut_of_update_not_insideAbs hnotAbs hupd_h (Or.inl ⟨id', u, hid', hb⟩) with hcon_Ω | hcon_l
        · exact False.elim (hfresh (State.containsLoan_of_containsBorrowMut hcon_Ω))
        · simp [Val.containsBorrowMut] at hcon_l
    have habs_zero : Ω.absCountBorrowMut ℓ = 0 := by
      unfold State.absCountBorrowMut
      have hall : ∀ A ∈ Ω.abs, A.countBorrowMut ℓ = 0 := by
        intro A hA
        apply Classical.byContradiction
        intro hnz
        have hbm := RegionAbs.containsBorrowMut_iff_countBorrowMut_pos.mpr (Nat.pos_of_ne_zero hnz)
        exact hfresh (Or.inr ⟨A, hA, RegionAbs.containsLoan_of_containsBorrowMut hbm⟩)
      generalize Ω.abs = As at hall ⊢
      induction As with
      | nil => rfl
      | cons A As ih =>
        simp [hall A (.head As), ih (fun B hB => hall B (.tail A hB))]
    have hvy_zero : v_y.countBorrowMut ℓ = 0 := by
      apply Val.countBorrowMut_eq_zero_of_containsBorrowMut_false
      cases hb : v_y.containsBorrowMut ℓ
      · rfl
      · exact False.elim (hfresh (Or.inl ⟨.var y, v_y, hy, Val.containsLoan_of_containsBorrowMut hb⟩))
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro id' u hlook'
      by_cases hiy : id' = .var y
      · subst hiy
        rw [State.set_self] at hlook'; injection hlook' with hEq; subst hEq
        simp [Val.countBorrowMut, hvy_zero]
      · rw [State.set_ne _ _ hiy] at hlook'
        rw [Val.countBorrowMut_eq_zero_of_containsBorrowMut_false (hno_bm_mid id' u hlook')]
        omega
    · intro id₁ id₂ u₁ u₂ hne₁₂ hlook₁ hlook₂ hb₁
      by_cases hiy₁ : id₁ = .var y
      · subst hiy₁
        have hiy₂ : id₂ ≠ .var y := fun heq => hne₁₂ heq.symm
        rw [State.set_ne _ _ hiy₂] at hlook₂
        exact hno_bm_mid id₂ u₂ hlook₂
      · rw [State.set_ne _ _ hiy₁] at hlook₁
        rw [hno_bm_mid id₁ u₁ hlook₁] at hb₁
        cases hb₁
    · change Ω.absCountBorrowMut ℓ ≤ 1
      omega
    · change ¬ (_ ∧ 1 ≤ Ω.absCountBorrowMut ℓ)
      rw [habs_zero]
      intro ⟨_, hbad⟩
      omega

theorem RewriteBorrowShr.wrapBorrowMutHole {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    {y x_p : Var} {h : Hole} {v_y₂ d : Val}
    (hne_yp : y ≠ x_p)
    (hroot : h.root = .id (.var x_p))
    (hnotShr : h.insideSharedValue = Bool.false)
    (hy₂ : Ω₂ (.var y) = some v_y₂)
    (hd₂ : Ω₂.lookup h = some d)
    (hpure : d.isPureLit = Bool.true)
    (ℓ : Loan) (τ : Ty) :
    RewriteBorrowShr ℓ₀ ℓ₁ (Ω₁.wrapBorrowMutHole y h ℓ τ) (Ω₂.wrapBorrowMutHole y h ℓ τ) := by
  induction hrew generalizing v_y₂ with
  | refl => exact .refl _
  | @step Ω_b Ω_c h_b τ_b _ hlook_b hupd_b huniq ih =>
    obtain ⟨v_yb, hy_b, _⟩ := State.lookup_refinesAtHole_of_update (h := .id (.var y)) rfl
      hlook_b hupd_b ⟨rfl, id, id, id, by nofun, by nofun, id, .refl _⟩ (Or.inl (Val.isAtomic_borrowShr ℓ₁)) hy₂
    have hd_b : Ω_b.lookup h = some d :=
      State.lookup_eq_of_isPureLit_of_update hnotShr hupd_b hd₂ hpure
        (Or.inl ⟨Val.isAtomic_borrowShr ℓ₁, rfl⟩)
    have hdisj : h_b.Disjoint h :=
      Hole.disjoint_of_lookup_isPureLit hnotShr hlook_b hd_b hpure
        (Or.inl ⟨Val.isAtomic_borrowShr ℓ₀, rfl⟩)
    have hlook_b' : (Ω_b.wrapBorrowMutHole y h ℓ τ).lookup (h_b.wrapBorrowMut y) = some (.borrowShr ℓ₀ τ_b) := by
      rw [State.lookup_wrapBorrowMutHole hne_yp hroot hy_b hd_b hdisj, hlook_b]
    have hupd_b' := State.update_wrapBorrowMutHole hne_yp hroot hy_b hd_b hdisj hupd_b ℓ τ
    exact .step (ih hy_b hd_b) hlook_b' hupd_b' (Hole.uniqueAbsIn_wrapBorrowMutHole y h ℓ τ huniq)

theorem RewriteBorrowShrRes.wrapBorrowMutHole {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    {y x_p : Var} {h : Hole} {v_y₂ d : Val}
    (hne_yp : y ≠ x_p)
    (hroot : h.root = .id (.var x_p))
    (hnotShr : h.insideSharedValue = Bool.false)
    (hy₂ : Ω₂ (.var y) = some v_y₂)
    (hd₂ : Ω₂.lookup h = some d)
    (hpure : d.isPureLit = Bool.true)
    (ℓ : Loan) (τ : Ty) :
    RewriteBorrowShrRes ℓ₀ ℓ₁ (Ω₁.wrapBorrowMutHole y h ℓ τ) (Ω₂.wrapBorrowMutHole y h ℓ τ) := by
  induction hrew generalizing v_y₂ with
  | refl => exact .refl _
  | @stepShr Ω_b Ω_c h_b τ_b _ hlook_b hupd_b huniq ih =>
    obtain ⟨v_yb, hy_b, _⟩ := State.lookup_refinesAtHole_of_update (h := .id (.var y)) rfl
      hlook_b hupd_b ⟨rfl, id, id, id, by nofun, by nofun, id, .refl _⟩ (Or.inl (Val.isAtomic_borrowShr ℓ₁)) hy₂
    have hd_b : Ω_b.lookup h = some d :=
      State.lookup_eq_of_isPureLit_of_update hnotShr hupd_b hd₂ hpure
        (Or.inl ⟨Val.isAtomic_borrowShr ℓ₁, rfl⟩)
    have hdisj : h_b.Disjoint h :=
      Hole.disjoint_of_lookup_isPureLit hnotShr hlook_b hd_b hpure
        (Or.inl ⟨Val.isAtomic_borrowShr ℓ₀, rfl⟩)
    have hlook_b' : (Ω_b.wrapBorrowMutHole y h ℓ τ).lookup (h_b.wrapBorrowMut y) = some (.borrowShr ℓ₀ τ_b) := by
      rw [State.lookup_wrapBorrowMutHole hne_yp hroot hy_b hd_b hdisj, hlook_b]
    have hupd_b' := State.update_wrapBorrowMutHole hne_yp hroot hy_b hd_b hdisj hupd_b ℓ τ
    exact .stepShr (ih hy_b hd_b) hlook_b' hupd_b' (Hole.uniqueAbsIn_wrapBorrowMutHole y h ℓ τ huniq)
  | @stepRes Ω_b Ω_c h_b τ_b _ hlook_b hupd_b huniq ih =>
    obtain ⟨v_yb, hy_b, _⟩ := State.lookup_refinesAtHole_of_update (h := .id (.var y)) rfl
      hlook_b hupd_b ⟨rfl, id, id, id, by nofun, by nofun, id, .refl _⟩ (Or.inl (Val.isAtomic_borrowRes ℓ₁)) hy₂
    have hd_b : Ω_b.lookup h = some d :=
      State.lookup_eq_of_isPureLit_of_update hnotShr hupd_b hd₂ hpure
        (Or.inl ⟨Val.isAtomic_borrowRes ℓ₁, rfl⟩)
    have hdisj : h_b.Disjoint h :=
      Hole.disjoint_of_lookup_isPureLit hnotShr hlook_b hd_b hpure
        (Or.inl ⟨Val.isAtomic_borrowRes ℓ₀, rfl⟩)
    have hlook_b' : (Ω_b.wrapBorrowMutHole y h ℓ τ).lookup (h_b.wrapBorrowMut y) = some (.borrowRes ℓ₀ τ_b) := by
      rw [State.lookup_wrapBorrowMutHole hne_yp hroot hy_b hd_b hdisj, hlook_b]
    have hupd_b' := State.update_wrapBorrowMutHole hne_yp hroot hy_b hd_b hdisj hupd_b ℓ τ
    exact .stepRes (ih hy_b hd_b) hlook_b' hupd_b' (Hole.uniqueAbsIn_wrapBorrowMutHole y h ℓ τ huniq)

theorem RewriteBorrowShrList.wrapBorrowMutHole {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂)
    {y x_p : Var} {h : Hole} {v_y₂ d : Val}
    (hne_yp : y ≠ x_p)
    (hroot : h.root = .id (.var x_p))
    (hnotShr : h.insideSharedValue = Bool.false)
    (hy₂ : Ω₂ (.var y) = some v_y₂)
    (hd₂ : Ω₂.lookup h = some d)
    (hpure : d.isPureLit = Bool.true)
    (ℓ : Loan) (τ : Ty) :
    RewriteBorrowShrList splits (Ω₁.wrapBorrowMutHole y h ℓ τ) (Ω₂.wrapBorrowMutHole y h ℓ τ) := by
  induction hrew generalizing v_y₂ with
  | nil => exact .nil _
  | @cons ℓ₀ ℓ₁ rest Ω_a Ω_b Ω_c hstep hrest ih =>
    obtain ⟨v_yb, hy_b, _⟩ := State.lookup_refinesAtHole_of_rewriteBorrowShrList (h := .id (.var y))
      (by simp [Hole.insideSharedValue]) hrest (by simpa [State.lookup] using hy₂)
    have hd_b : Ω_b.lookup h = some d :=
      hrest.lookup_eq_of_isPureLit hnotShr hd₂ hpure
    have hstep' := hstep.wrapBorrowMutHole hne_yp hroot hnotShr (by simpa [State.lookup] using hy_b) hd_b hpure ℓ τ
    have hrest' := ih hy₂ hd₂
    exact .cons hstep' hrest'

def List.maxSnd : List (Loan × Loan) → Nat
  | [] => 0
  | (_, ℓ) :: ps => max (ℓ + 1) (List.maxSnd ps)

theorem List.lt_maxSnd {splits : List (Loan × Loan)} {p : Loan × Loan} (hp : p ∈ splits) :
    p.2 < List.maxSnd splits := by
  induction splits with
  | nil => contradiction
  | cons q rest ih =>
    cases hp with
    | head =>
      dsimp [List.maxSnd]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
    | tail _ hmem =>
      dsimp [List.maxSnd]
      exact Nat.lt_of_lt_of_le (ih hmem) (Nat.le_max_right _ _)

theorem finish_wrap_borrowMutHole
    {Ω_a Ω_b : State} {y x_p : Var} {h : Hole} {v_r d : Val} {ℓ_r : Loan} {τ : Ty}
    (hne_yp : y ≠ x_p)
    (hroot : h.root = .id (.var x_p))
    (hy_b : Ω_b (.var y) = some v_r)
    (hd_b : Ω_b.lookup h = some d)
    (hfresh_r : Ω_b.FreshLoan ℓ_r)
    (bound : Nat)
    (hstep : ∀ ℓ : Loan,
      Ω_a.FreshLoan ℓ → Ω_b.FreshLoan ℓ → bound ≤ ℓ →
      StateRel (Ω_a.wrapBorrowMutHole y h ℓ τ) (Ω_b.wrapBorrowMutHole y h ℓ τ)) :
    ∃ ℓ_l : Loan,
      Ω_a.FreshLoan ℓ_l ∧
      StateRel (Ω_a.wrapBorrowMutHole y h ℓ_l τ) (Ω_b.wrapBorrowMutHole y h ℓ_r τ) := by
  let ℓ : Nat := max (Ω_a.maxLoan + 1) (max (Ω_b.maxLoan + 1) (max (ℓ_r + 1) bound))
  have hmax₁ : Ω_a.maxLoan < ℓ := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
  have hmax_r1 : max (Ω_b.maxLoan + 1) (max (ℓ_r + 1) bound) ≤ ℓ := Nat.le_max_right _ _
  have hmax₂ : Ω_b.maxLoan < ℓ := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_max_left _ _) hmax_r1)
  have hmax_r2 : max (ℓ_r + 1) bound ≤ ℓ := Nat.le_trans (Nat.le_max_right _ _) hmax_r1
  have hfresh_a : Ω_a.FreshLoan ℓ := State.freshLoan_of_maxLoan_lt hmax₁
  have hfresh_b : Ω_b.FreshLoan ℓ := State.freshLoan_of_maxLoan_lt hmax₂
  have hne_rl : ℓ_r ≠ ℓ := Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_max_left _ _) hmax_r2))
  have hrel_step : StateRel (Ω_a.wrapBorrowMutHole y h ℓ τ) (Ω_b.wrapBorrowMutHole y h ℓ τ) :=
    hstep ℓ hfresh_a hfresh_b (Nat.le_trans (Nat.le_max_right _ _) hmax_r2)
  have hfresh_r_wrap : (Ω_b.wrapBorrowMutHole y h ℓ τ).FreshLoan ℓ_r :=
    hfresh_r.wrapBorrowMutHole_ne hne_rl y hroot τ
  have hvalid_wrap : (Ω_b.wrapBorrowMutHole y h ℓ τ).ValidSubstLoan ℓ :=
    State.ValidSubstLoan.wrapBorrowMutHole_self_of_freshLoan hne_yp hroot hy_b hd_b hfresh_b
  have hrel_subst : StateRel (Ω_b.wrapBorrowMutHole y h ℓ τ)
      ((Ω_b.wrapBorrowMutHole y h ℓ τ).substLoan ℓ_r ℓ) :=
    StateRel.substLoan hfresh_r_wrap hvalid_wrap
  rw [State.substLoan_wrapBorrowMutHole_self_of_freshLoan y hroot hfresh_b ℓ_r τ] at hrel_subst
  exact ⟨ℓ, hfresh_a, StateRel.trans hrel_step hrel_subst⟩

theorem StateRel.wrap_var_borrowMutHole
    {Ω_a Ω_b : State} (hrel : StateRel Ω_a Ω_b)
    {y x_p : Var} {h : Hole} {v_r d : Val} {ℓ_r : Loan} {τ : Ty}
    (hne_yp : y ≠ x_p)
    (hroot : h.root = .id (.var x_p))
    (hnotShr : h.insideSharedValue = Bool.false)
    (hy_b : Ω_b (.var y) = some v_r)
    (hvalid_r : v_r.canTakeMutBor = Bool.true)
    (hd_b : Ω_b.lookup h = some d)
    (hpure : d.isPureLit = Bool.true)
    (hd_sz : d.sizeof = τ.sizeof)
    (hd_ty : EqUpToRegions d.ty τ)
    (hfresh_r : Ω_b.FreshLoan ℓ_r) :
    ∃ ℓ_l : Loan,
      Ω_a.FreshLoan ℓ_l ∧
      StateRel (Ω_a.wrapBorrowMutHole y h ℓ_l τ) (Ω_b.wrapBorrowMutHole y h ℓ_r τ) := by
  induction hrel generalizing v_r ℓ_r with
  | refl Ω =>
    exact ⟨ℓ_r, hfresh_r, StateRel.refl _⟩
  | @trans Ω_l Ω_mid Ω_r h₁ h₂ ih₁ ih₂ =>
    obtain ⟨v_mid, hy_mid, href_mid⟩ :=
      h₂.lookup_refinesAtHole (h := .id (.var y)) (x := y) rfl rfl hy_b
    have hvalid_mid : v_mid.canTakeMutBor = Bool.true := href_mid.2.2.1 hvalid_r
    have hd_mid : Ω_mid.lookup h = some d := h₂.lookup_eq_of_isPureLit hroot hnotShr hd_b hpure
    obtain ⟨ℓ_mid, hfresh_mid, hrel₂⟩ := ih₂ hy_b hvalid_r hd_b hfresh_r
    obtain ⟨ℓ_l, hfresh_l, hrel₁⟩ := ih₁ hy_mid hvalid_mid hd_mid hfresh_mid
    exact ⟨ℓ_l, hfresh_l, StateRel.trans hrel₁ hrel₂⟩
  | @toSymbolic Ω_l Ω_r h₀ u σ τ₀ hlook hplain hfreshSym hupd hsize hty huniq =>
    have hstep₀ := StateRel.toSymbolic hlook hplain hfreshSym hupd hsize hty huniq
    obtain ⟨v_l, hy_a, _⟩ := hstep₀.lookup_refinesAtHole (h := .id (.var y)) (x := y) rfl rfl hy_b
    have hd_a : Ω_l.lookup h = some d := hstep₀.lookup_eq_of_isPureLit hroot hnotShr hd_b hpure
    have hdisj : h₀.Disjoint h :=
      Hole.disjoint_of_lookup_isPureLit hnotShr (State.lookup_of_update hupd) hd_b hpure
        (Or.inl ⟨Val.isAtomic_sym σ τ₀, rfl⟩)
    refine finish_wrap_borrowMutHole hne_yp hroot hy_b hd_b hfresh_r 0 ?_
    intro ℓ _ _ _
    have hlook' : (Ω_l.wrapBorrowMutHole y h ℓ τ).lookup (h₀.wrapBorrowMut y) = some u := by
      rw [State.lookup_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj, hlook]
    have hupd' := State.update_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj hupd ℓ τ
    exact StateRel.toSymbolic hlook' hplain (hfreshSym.wrapBorrowMutHole y hroot ℓ τ)
      hupd' hsize hty (Hole.uniqueAbsIn_wrapBorrowMutHole y h ℓ τ huniq)
  | @moveValue Ω_l Ω₁ h₀ u u₀ τ₀ hlook hnoOuter hnotInBor hnotInAbs hupd hfreshAnon hsize hnotBot hty =>
    have hstep₀ := StateRel.moveValue hlook hnoOuter hnotInBor hnotInAbs hupd hfreshAnon hsize hnotBot hty
    obtain ⟨v_l, hy_a, _⟩ := hstep₀.lookup_refinesAtHole (h := .id (.var y)) (x := y) rfl rfl hy_b
    have hd_a : Ω_l.lookup h = some d := hstep₀.lookup_eq_of_isPureLit hroot hnotShr hd_b hpure
    have hne_yu : Ident.var y ≠ .unnamed u₀ := fun heq => Ident.noConfusion heq
    have hne_hu : h.root ≠ .id (.unnamed u₀) := by
      rw [hroot]; intro heq; exact Ident.noConfusion (HoleRoot.id.inj heq)
    have hy₁ : Ω₁ (.var y) = some v_r := by
      rw [← State.set_ne Ω₁ u hne_yu, hy_b]
    have hd₁ : Ω₁.lookup h = some d := by
      rw [← State.lookup_set_ne_root Ω₁ u hne_hu, hd_b]
    have hlook₁ : Ω₁.lookup h₀ = some (.bot τ₀) := State.lookup_of_update hupd
    have hdisj : h₀.Disjoint h :=
      Hole.disjoint_of_lookup_isPureLit hnotShr hlook₁ hd₁ hpure
        (Or.inl ⟨Val.isAtomic_bot, rfl⟩)
    have hne_y₀ : h₀.root ≠ .id (.var y) := by
      intro hr
      have hbad := State.canTakeMutBor_of_lookup_root_id hr hy₁ hvalid_r hlook₁
      simp [Val.canTakeMutBor] at hbad
    refine finish_wrap_borrowMutHole hne_yp hroot hy_b hd_b hfresh_r 0 ?_
    intro ℓ _ _ _
    have hlook' : (Ω_l.wrapBorrowMutHole y h ℓ τ).lookup (h₀.wrapBorrowMut y) = some u := by
      rw [State.lookup_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj, hlook]
    have hupd' := State.update_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj hupd ℓ τ
    have hfresh' : (Ω₁.wrapBorrowMutHole y h ℓ τ) (.unnamed u₀) = none := by
      rw [State.wrapBorrowMutHole_apply_unnamed y hroot ℓ τ Ω₁ u₀, hfreshAnon]
    rw [State.wrapBorrowMutHole_set_unnamed y hroot ℓ τ Ω₁ u₀ u]
    exact StateRel.moveValue hlook' hnoOuter
      (by rw [Hole.wrapBorrowMut_of_root_ne hne_y₀, hnotInBor])
      (by rw [Hole.insideAbs_wrapBorrowMut, hnotInAbs])
      hupd' hfresh' hsize hnotBot (by simpa [stateValTy_eq] using hty)
  | @toAbs Ω_l u₀ u As hlook htoAbs hnodup hfresh =>
    refine finish_wrap_borrowMutHole hne_yp hroot hy_b hd_b hfresh_r 0 ?_
    intro ℓ _ _ _
    have hlook' : (Ω_l.wrapBorrowMutHole y h ℓ τ) (.unnamed u₀) = some u := by
      rw [State.wrapBorrowMutHole_apply_unnamed y hroot ℓ τ Ω_l u₀, hlook]
    rw [State.wrapBorrowMutHole_pushAbsList, State.wrapBorrowMutHole_erase_unnamed y hroot ℓ τ]
    exact StateRel.toAbs hlook' htoAbs hnodup (fun A hA => hfresh A hA)
  | @mergeAbs Ω_l A₀ A₁ A hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    refine finish_wrap_borrowMutHole hne_yp hroot hy_b hd_b hfresh_r 0 ?_
    intro ℓ hfresh_a _ _
    rw [State.wrapBorrowMutHole_pushAbs, State.wrapBorrowMutHole_removeAbs, State.wrapBorrowMutHole_removeAbs]
    refine StateRel.mergeAbs (by simpa using hA₀) (by simpa using hA₁) hne hmerge huniq₀ huniq₁
      hfreshAbs ?_ ?_
    · intro ℓ' h₁ h₂
      rw [← State.wrapBorrowMutHole_removeAbs, ← State.wrapBorrowMutHole_removeAbs]
      exact State.not_containsLoanShr_wrapBorrowMutHole (hnoDupShr ℓ' h₁ h₂) y hroot ℓ τ
    · intro ℓ' h₁ h₂
      obtain ⟨hf, hc⟩ := hnoDupMut ℓ' h₁ h₂
      have hmem₀ : A₀ ∈ Ω_l.abs := List.mem_of_find?_eq_some hA₀
      have hne_l' : ℓ' ≠ ℓ := by
        intro heq; subst heq
        exact hfresh_a (Or.inr ⟨A₀, hmem₀, RegionAbs.containsLoan_of_containsLoanMut h₁⟩)
      rw [← State.wrapBorrowMutHole_removeAbs, ← State.wrapBorrowMutHole_removeAbs]
      exact ⟨hf.wrapBorrowMutHole_ne hne_l' y hroot τ, hc⟩
  | @clearAbs Ω_l A hA hempty huniq =>
    refine finish_wrap_borrowMutHole hne_yp hroot hy_b hd_b hfresh_r 0 ?_
    intro ℓ _ _ _
    rw [State.wrapBorrowMutHole_removeAbs]
    exact StateRel.clearAbs (by simpa using hA) hempty huniq
  | @freshMutLoan Ω_l Ω₁ h₀ u ℓ₀ τ₀ u₀ hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs hty =>
    have hstep₀ := StateRel.freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs hty
    obtain ⟨v_l, hy_a, _⟩ := hstep₀.lookup_refinesAtHole (h := .id (.var y)) (x := y) rfl rfl hy_b
    have hd_a : Ω_l.lookup h = some d := hstep₀.lookup_eq_of_isPureLit hroot hnotShr hd_b hpure
    have hne_hu : h.root ≠ .id (.unnamed u₀) := by
      rw [hroot]; intro heq; exact Ident.noConfusion (HoleRoot.id.inj heq)
    have hd₁ : Ω₁.lookup h = some d := by
      rw [← State.lookup_set_ne_root Ω₁ (.borrowMut ℓ₀ u) hne_hu, hd_b]
    have hdisj : h₀.Disjoint h :=
      Hole.disjoint_of_lookup_isPureLit hnotShr (State.lookup_of_update hupd) hd₁ hpure
        (Or.inl ⟨Val.isAtomic_loanMut ℓ₀, rfl⟩)
    refine finish_wrap_borrowMutHole hne_yp hroot hy_b hd_b hfresh_r (ℓ₀ + 1) ?_
    intro ℓ _ _ hbound
    have hne_l : ℓ₀ ≠ ℓ := Nat.ne_of_lt hbound
    have hlook' : (Ω_l.wrapBorrowMutHole y h ℓ τ).lookup (h₀.wrapBorrowMut y) = some u := by
      rw [State.lookup_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj, hlook]
    have hupd' := State.update_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj hupd ℓ τ
    have hfresh' : (Ω₁.wrapBorrowMutHole y h ℓ τ) (.unnamed u₀) = none := by
      rw [State.wrapBorrowMutHole_apply_unnamed y hroot ℓ τ Ω₁ u₀, hfreshAnon]
    rw [State.wrapBorrowMutHole_set_unnamed y hroot ℓ τ Ω₁ u₀ (.borrowMut ℓ₀ u)]
    exact StateRel.freshMutLoan hlook' (hfreshLoan.wrapBorrowMutHole_ne hne_l y hroot τ)
      hupd' hfresh' hsize
      (by rw [Hole.insideSharedValue_wrapBorrowMut, hnotInShr])
      (by rw [Hole.insideAbs_wrapBorrowMut, hnotInAbs])
      (by simpa [stateValTy_eq] using hty)
  | @freshSharedLoan Ω_l Ω_r h₀ u ℓ₀ hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan =>
    have hstep₀ := StateRel.freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan
    obtain ⟨v_l, hy_a, _⟩ := hstep₀.lookup_refinesAtHole (h := .id (.var y)) (x := y) rfl rfl hy_b
    have hd_a : Ω_l.lookup h = some d := hstep₀.lookup_eq_of_isPureLit hroot hnotShr hd_b hpure
    have hdisj : h₀.Disjoint h :=
      Hole.disjoint_of_lookup_isPureLit hnotShr (State.lookup_of_update hupd) hd_b hpure
        (Or.inr ⟨ℓ₀, u, rfl⟩)
    refine finish_wrap_borrowMutHole hne_yp hroot hy_b hd_b hfresh_r (ℓ₀ + 1) ?_
    intro ℓ _ _ hbound
    have hne_l : ℓ₀ ≠ ℓ := Nat.ne_of_lt hbound
    have hlook' : (Ω_l.wrapBorrowMutHole y h ℓ τ).lookup (h₀.wrapBorrowMut y) = some u := by
      rw [State.lookup_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj, hlook]
    have hupd' := State.update_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj hupd ℓ τ
    exact StateRel.freshSharedLoan hlook' (hfreshLoan.wrapBorrowMutHole_ne hne_l y hroot τ)
      hupd' hnotLoanShr (Hole.uniqueAbsIn_wrapBorrowMutHole y h ℓ τ huniq)
      (Hole.wrapBorrowMut_ne_step_loanShr hnotStepShr) hcan
  | @reborrowMutBorrow Ω_l Ω₁ h₀ ℓ₀ ℓ₁ u τ₀ u₀ hlook hfreshLoan hupd hfreshAnon hsize huniq hty =>
    have hstep₀ := StateRel.reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq hty
    obtain ⟨v_l, hy_a, _⟩ := hstep₀.lookup_refinesAtHole (h := .id (.var y)) (x := y) rfl rfl hy_b
    have hd_a : Ω_l.lookup h = some d := hstep₀.lookup_eq_of_isPureLit hroot hnotShr hd_b hpure
    have hne_hu : h.root ≠ .id (.unnamed u₀) := by
      rw [hroot]; intro heq; exact Ident.noConfusion (HoleRoot.id.inj heq)
    have hd₁ : Ω₁.lookup h = some d := by
      rw [← State.lookup_set_ne_root Ω₁ (.borrowMut ℓ₀ (.loanMut ℓ₁ τ₀)) hne_hu, hd_b]
    have hlook₁ : Ω₁.lookup h₀ = some (.borrowMut ℓ₁ u) := State.lookup_of_update hupd
    have hnot_hp : ¬ h.IsPrefixOf h₀ := by
      intro hp
      obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      rw [State.lookup_append hd₁ vh] at hlook₁
      have hbad := Val.isPureLit_of_lookup hpure hlook₁
      simp [Val.isPureLit] at hbad
    refine finish_wrap_borrowMutHole hne_yp hroot hy_b hd_b hfresh_r (ℓ₁ + 1) ?_
    intro ℓ _ _ hbound
    have hne_l : ℓ₁ ≠ ℓ := Nat.ne_of_lt hbound
    have hfresh' : (Ω₁.wrapBorrowMutHole y h ℓ τ) (.unnamed u₀) = none := by
      rw [State.wrapBorrowMutHole_apply_unnamed y hroot ℓ τ Ω₁ u₀, hfreshAnon]
    rw [State.wrapBorrowMutHole_set_unnamed y hroot ℓ τ Ω₁ u₀ (.borrowMut ℓ₀ (.loanMut ℓ₁ τ₀))]
    by_cases hp₀ : h₀.IsPrefixOf h
    · obtain ⟨u', hsize_u', hty_u', hlook', hupd'⟩ :=
        State.reborrowMutBorrow_wrapBorrowMutHole_of_isPrefixOf
          hne_yp hroot hy_a hd_a hpure hd_sz hd_ty hlook hupd hp₀
      have huniq' : h₀.UniqueAbsIn (Ω_l.wrapBorrowMutHole y h ℓ τ) := by
        unfold Hole.UniqueAbsIn at huniq ⊢
        rcases ha : h₀.absId? with _ | a <;> rw [ha] at huniq <;> exact huniq
      exact StateRel.reborrowMutBorrow hlook' (hfreshLoan.wrapBorrowMutHole_ne hne_l y hroot τ)
        hupd' hfresh' (hsize_u'.trans hsize) huniq'
        (eqUpToRegions_stateValTy_iff.mpr (hty_u'.trans (eqUpToRegions_stateValTy_iff.mp hty)))
    · have hdisj : h₀.Disjoint h := ⟨hp₀, hnot_hp⟩
      have hlook' : (Ω_l.wrapBorrowMutHole y h ℓ τ).lookup (h₀.wrapBorrowMut y) = some (.borrowMut ℓ₀ u) := by
        rw [State.lookup_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj, hlook]
      have hupd' := State.update_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj hupd ℓ τ
      exact StateRel.reborrowMutBorrow hlook' (hfreshLoan.wrapBorrowMutHole_ne hne_l y hroot τ)
        hupd' hfresh' hsize (Hole.uniqueAbsIn_wrapBorrowMutHole y h ℓ τ huniq)
        (by simpa [stateValTy_eq] using hty)
  | @freshSharedBorrow Ω_l h₀ ℓ₀ u u₀ τ₀ hlook hfreshAnon hty =>
    have hstep₀ := StateRel.freshSharedBorrow hlook hfreshAnon hty
    obtain ⟨v_l, hy_a, _⟩ := hstep₀.lookup_refinesAtHole (h := .id (.var y)) (x := y) rfl rfl hy_b
    have hd_a : Ω_l.lookup h = some d := hstep₀.lookup_eq_of_isPureLit hroot hnotShr hd_b hpure
    have hdisj : h₀.Disjoint h :=
      Hole.disjoint_of_lookup_isPureLit hnotShr hlook hd_a hpure (Or.inr ⟨ℓ₀, u, rfl⟩)
    refine finish_wrap_borrowMutHole hne_yp hroot hy_b hd_b hfresh_r 0 ?_
    intro ℓ _ _ _
    have hlook' : (Ω_l.wrapBorrowMutHole y h ℓ τ).lookup (h₀.wrapBorrowMut y) = some (.loanShr ℓ₀ u) := by
      rw [State.lookup_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj, hlook]
    have hfresh' : (Ω_l.wrapBorrowMutHole y h ℓ τ) (.unnamed u₀) = none := by
      rw [State.wrapBorrowMutHole_apply_unnamed y hroot ℓ τ Ω_l u₀, hfreshAnon]
    rw [State.wrapBorrowMutHole_set_unnamed y hroot ℓ τ Ω_l u₀ (.borrowShr ℓ₀ τ₀)]
    exact StateRel.freshSharedBorrow hlook' hfresh' hty
  | @reborrowSharedLoan Ω_l Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ u v_keep v_fresh splits absId regions
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    have hstep₀ := StateRel.reborrowSharedLoan (regions := regions) hlook hpart hfreshLoan hfreshAbs hupd
      hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
    obtain ⟨v_l, hy_a, _⟩ := hstep₀.lookup_refinesAtHole (h := .id (.var y)) (x := y) rfl rfl hy_b
    have hd_a : Ω_l.lookup h = some d := hstep₀.lookup_eq_of_isPureLit hroot hnotShr hd_b hpure
    have hy₃ : Ω₃ (.var y) = some v_r := hy_b
    have hd₃ : Ω₃.lookup h = some d := State.lookup_eq_of_root_id hroot hd_b rfl
    obtain ⟨v_y₂, hy₂, _⟩ := State.lookup_refinesAtHole_of_rewriteBorrowShrList (h := .id (.var y))
      (by simp [Hole.insideSharedValue]) hrewSplits (by simpa [State.lookup] using hy₃)
    have hd₂ : Ω₂.lookup h = some d := hrewSplits.lookup_eq_of_isPureLit hnotShr hd₃ hpure
    have hdisj : h_loan.Disjoint h :=
      Hole.disjoint_of_lookup_isPureLit hnotShr hlook hd_a hpure (Or.inr ⟨ℓ₀, u, rfl⟩)
    refine finish_wrap_borrowMutHole hne_yp hroot hy_b hd_b hfresh_r
        (max (ℓ₀ + 1) (max (ℓ₁ + 1) (max (u.maxLoan + 1) (List.maxSnd splits)))) ?_
    intro ℓ _ _ hbound
    have hne_l₀ : ℓ₀ ≠ ℓ := Nat.ne_of_lt (Nat.le_trans (Nat.le_max_left _ _) hbound)
    have hmax₁ : max (ℓ₁ + 1) (max (u.maxLoan + 1) (List.maxSnd splits)) ≤ ℓ := Nat.le_trans (Nat.le_max_right _ _) hbound
    have hne_l₁ : ℓ₁ ≠ ℓ := Nat.ne_of_lt (Nat.le_trans (Nat.le_max_left _ _) hmax₁)
    have hmax₂ : max (u.maxLoan + 1) (List.maxSnd splits) ≤ ℓ := Nat.le_trans (Nat.le_max_right _ _) hmax₁
    have hu_max : u.maxLoan < ℓ := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_max_left _ _) hmax₂)
    have hmax_splits : List.maxSnd splits ≤ ℓ := Nat.le_trans (Nat.le_max_right _ _) hmax₂
    have hlook' : (Ω_l.wrapBorrowMutHole y h ℓ τ).lookup (h_loan.wrapBorrowMut y) =
        some (.loanShr ℓ₀ u) := by
      rw [State.lookup_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj, hlook]
    have hupd' := State.update_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj hupd ℓ τ
    rw [State.wrapBorrowMutHole_pushAbs]
    refine StateRel.reborrowSharedLoan hlook'
      (hpart.mono_freshSym (fun _ hf => hf.wrapBorrowMutHole y hroot ℓ τ))
      (hfreshLoan.wrapBorrowMutHole_ne hne_l₁ y hroot τ)
      hfreshAbs
      hupd'
      (State.not_containsLoanShr_wrapBorrowMutHole hnoLoanShr y hroot ℓ τ)
      (hrew.wrapBorrowMutHole hne_yp hroot hnotShr (by simpa [State.lookup] using hy₂) hd₂ hpure ℓ τ)
      ?_ hnodupInner ?_
      (Hole.uniqueAbsIn_wrapBorrowMutHole y h ℓ τ huniq)
      (fun p hp => (hfreshSplits p hp).wrapBorrowMutHole_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (List.lt_maxSnd hp) hmax_splits)) y hroot τ)
      hneSplits
      hnodupSplits
      (hrewSplits.wrapBorrowMutHole hne_yp hroot hnotShr (by simpa [State.lookup] using hy₃) hd₃ hpure ℓ τ)
    · rcases hnoMut with rfl | hfn
      · left; rfl
      · right
        intro hnoBor'
        have hnoBor₂ : ¬ Ω₂.containsBorrowShrRes ℓ₀ :=
          fun hc => hnoBor' (State.containsBorrowShrRes_wrapBorrowMutHole_of_contains
            hne_yp hroot (by simpa [State.lookup] using hy₂) hd₂ hpure hc)
        exact (hfn hnoBor₂).wrapBorrowMutHole_ne hne_l₀ y hroot τ
    · intro Ω_c' hupd_c' ℓ' hmem'
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
      have hupd_c_w := State.update_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj hupd_c ℓ τ
      rw [hupd_c_w] at hupd_c'
      injection hupd_c' with hEq; subst hEq
      have hne_l' : ℓ' ≠ ℓ := by
        intro heq; subst heq
        have hc := Val.containsLoan_of_containsLoanShr (Val.mem_allLoansShr_iff.mp hmem')
        rw [Val.containsLoan_false_of_maxLoan_lt hu_max] at hc
        cases hc
      obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
      exact ⟨State.not_containsLoanShr_wrapBorrowMutHole h₁ y hroot ℓ τ,
        State.not_containsLoanMut_wrapBorrowMutHole_ne h₂ hne_l' y hroot τ,
        State.not_containsBorrowMut_wrapBorrowMutHole_ne h₃ hne_l' y hroot τ⟩
  | @absEndSharedLoan Ω_l Ω_r h₀ ℓ₀ u hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    have hstep₀ := StateRel.absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq
    obtain ⟨v_l, hy_a, _⟩ := hstep₀.lookup_refinesAtHole (h := .id (.var y)) (x := y) rfl rfl hy_b
    have hd_a : Ω_l.lookup h = some d := hstep₀.lookup_eq_of_isPureLit hroot hnotShr hd_b hpure
    have hne_root : h₀.root ≠ h.root := by
      intro heq
      rw [hroot] at heq
      rw [Hole.insideAbs_eq_false_of_root_id heq] at hinAbs
      cases hinAbs
    have hdisj : h₀.Disjoint h := Hole.disjoint_of_root_ne_priv hne_root
    refine finish_wrap_borrowMutHole hne_yp hroot hy_b hd_b hfresh_r (ℓ₀ + 1) ?_
    intro ℓ _ _ hbound
    have hne_l : ℓ₀ ≠ ℓ := Nat.ne_of_lt hbound
    have hlook' : (Ω_l.wrapBorrowMutHole y h ℓ τ).lookup (h₀.wrapBorrowMut y) = some (.loanShr ℓ₀ u) := by
      rw [State.lookup_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj, hlook]
    have hupd' := State.update_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj hupd ℓ τ
    exact StateRel.absEndSharedLoan
      (by rw [Hole.insideAbs_wrapBorrowMut, hinAbs])
      hlook'
      (State.not_containsBorrowShrRes_wrapBorrowMutHole hnoBor y hroot ℓ τ)
      hupd'
      (hfreshLoan.wrapBorrowMutHole_ne hne_l y hroot τ)
      (Hole.uniqueAbsIn_wrapBorrowMutHole y h ℓ τ huniq)
  | @absEndDupSharedBorrow Ω_l A ℓ₀ τ₁ τ₂ pre suf hA hvals hloan huniq =>
    have hstep₀ := StateRel.absEndDupSharedBorrow hA hvals hloan huniq
    obtain ⟨v_l, hy_a, _⟩ := hstep₀.lookup_refinesAtHole (h := .id (.var y)) (x := y) rfl rfl hy_b
    have hd_a : Ω_l.lookup h = some d := hstep₀.lookup_eq_of_isPureLit hroot hnotShr hd_b hpure
    obtain ⟨h_l, w_l, hlook_l⟩ := hloan
    have hdisj : h_l.Disjoint h :=
      Hole.disjoint_of_lookup_isPureLit hnotShr hlook_l hd_a hpure (Or.inr ⟨ℓ₀, w_l, rfl⟩)
    refine finish_wrap_borrowMutHole hne_yp hroot hy_b hd_b hfresh_r 0 ?_
    intro ℓ _ _ _
    have hlook_l' : (Ω_l.wrapBorrowMutHole y h ℓ τ).lookup (h_l.wrapBorrowMut y) = some (.loanShr ℓ₀ w_l) := by
      rw [State.lookup_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj, hlook_l]
    rw [State.wrapBorrowMutHole_updateAbsVals]
    exact StateRel.absEndDupSharedBorrow (by simpa using hA) hvals ⟨_, w_l, hlook_l'⟩ huniq
  | @reborrowSharedBorrow Ω_l Ω₁ Ω₂ Ω_r h_loan ℓ₀ ℓ₁ u v_keep v_fresh splits absId regions
      hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    have hstep₀ := StateRel.reborrowSharedBorrow (regions := regions) hloan hpart hfreshLoan hfreshAbs hupd hrew
      hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
    obtain ⟨v_l, hy_a, _⟩ := hstep₀.lookup_refinesAtHole (h := .id (.var y)) (x := y) rfl rfl hy_b
    have hd_a : Ω_l.lookup h = some d := hstep₀.lookup_eq_of_isPureLit hroot hnotShr hd_b hpure
    have hy_r' : Ω_r (.var y) = some v_r := hy_b
    have hd_r' : Ω_r.lookup h = some d := State.lookup_eq_of_root_id hroot hd_b rfl
    obtain ⟨v_y₂, hy₂, _⟩ := State.lookup_refinesAtHole_of_rewriteBorrowShrList (h := .id (.var y))
      (by simp [Hole.insideSharedValue]) hrewSplits (by simpa [State.lookup] using hy_r')
    have hd₂ : Ω₂.lookup h = some d := hrewSplits.lookup_eq_of_isPureLit hnotShr hd_r' hpure
    have hdisj : h_loan.Disjoint h :=
      Hole.disjoint_of_lookup_isPureLit hnotShr hloan hd_a hpure (Or.inr ⟨ℓ₀, u, rfl⟩)
    refine finish_wrap_borrowMutHole hne_yp hroot hy_b hd_b hfresh_r
        (max (ℓ₁ + 1) (max (u.maxLoan + 1) (List.maxSnd splits))) ?_
    intro ℓ _ _ hbound
    have hne_l₁ : ℓ₁ ≠ ℓ := Nat.ne_of_lt (Nat.le_trans (Nat.le_max_left _ _) hbound)
    have hmax₁ : max (u.maxLoan + 1) (List.maxSnd splits) ≤ ℓ := Nat.le_trans (Nat.le_max_right _ _) hbound
    have hu_max : u.maxLoan < ℓ := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_max_left _ _) hmax₁)
    have hmax_splits : List.maxSnd splits ≤ ℓ := Nat.le_trans (Nat.le_max_right _ _) hmax₁
    have hloan' : (Ω_l.wrapBorrowMutHole y h ℓ τ).lookup (h_loan.wrapBorrowMut y) =
        some (.loanShr ℓ₀ u) := by
      rw [State.lookup_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj, hloan]
    have hupd' := State.update_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj hupd ℓ τ
    rw [State.wrapBorrowMutHole_pushAbs]
    refine StateRel.reborrowSharedBorrow hloan'
      (hpart.mono_freshSym (fun _ hf => hf.wrapBorrowMutHole y hroot ℓ τ))
      (hfreshLoan.wrapBorrowMutHole_ne hne_l₁ y hroot τ)
      hfreshAbs
      hupd'
      (hrew.wrapBorrowMutHole hne_yp hroot hnotShr (by simpa [State.lookup] using hy₂) hd₂ hpure ℓ τ)
      hnodupInner ?_
      (Hole.uniqueAbsIn_wrapBorrowMutHole y h ℓ τ huniq)
      (fun p hp => (hfreshSplits p hp).wrapBorrowMutHole_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (List.lt_maxSnd hp) hmax_splits)) y hroot τ)
      hneSplits
      hnodupSplits
      (hrewSplits.wrapBorrowMutHole hne_yp hroot hnotShr (by simpa [State.lookup] using hy_r') hd_r' hpure ℓ τ)
    intro Ω_c' hupd_c' ℓ' hmem'
    obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hloan (.lit .unit)
    have hupd_c_w := State.update_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj hupd_c ℓ τ
    rw [hupd_c_w] at hupd_c'
    injection hupd_c' with hEq; subst hEq
    have hne_l' : ℓ' ≠ ℓ := by
      intro heq; subst heq
      have hc := Val.containsLoan_of_containsLoanShr (Val.mem_allLoansShr_iff.mp hmem')
      rw [Val.containsLoan_false_of_maxLoan_lt hu_max] at hc
      cases hc
    obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
    exact ⟨State.not_containsLoanShr_wrapBorrowMutHole h₁ y hroot ℓ τ,
      State.not_containsLoanMut_wrapBorrowMutHole_ne h₂ hne_l' y hroot τ,
      State.not_containsBorrowMut_wrapBorrowMutHole_ne h₃ hne_l' y hroot τ⟩
  | @absClearValue Ω_l A u pre suf hA hplain hvals huniq =>
    refine finish_wrap_borrowMutHole hne_yp hroot hy_b hd_b hfresh_r 0 ?_
    intro ℓ _ _ _
    rw [State.wrapBorrowMutHole_updateAbsVals]
    exact StateRel.absClearValue (by simpa using hA) hplain hvals huniq
  | @absDeconstructPair Ω_l A v₀ v₁ pre suf hA hvals hplain₀ hplain₁ huniq =>
    refine finish_wrap_borrowMutHole hne_yp hroot hy_b hd_b hfresh_r 0 ?_
    intro ℓ _ _ _
    rw [State.wrapBorrowMutHole_updateAbsVals]
    exact StateRel.absDeconstructPair (by simpa using hA) hvals hplain₀ hplain₁ huniq
  | @absDeconstructSum Ω_l A w u τ₀ pre suf hA hw hvals hplain huniq =>
    refine finish_wrap_borrowMutHole hne_yp hroot hy_b hd_b hfresh_r 0 ?_
    intro ℓ _ _ _
    rw [State.wrapBorrowMutHole_updateAbsVals]
    exact StateRel.absDeconstructSum (by simpa using hA) hw hvals hplain huniq
  | @anonValue Ω_l u₀ u hfreshAnon hclear =>
    refine finish_wrap_borrowMutHole hne_yp hroot hy_b hd_b hfresh_r 0 ?_
    intro ℓ _ _ _
    have hfresh' : (Ω_l.wrapBorrowMutHole y h ℓ τ) (.unnamed u₀) = none := by
      rw [State.wrapBorrowMutHole_apply_unnamed y hroot ℓ τ Ω_l u₀, hfreshAnon]
    rw [State.wrapBorrowMutHole_set_unnamed y hroot ℓ τ Ω_l u₀ u]
    exact StateRel.anonValue hfresh' hclear
  | @absPerm Ω_l A vals' hA hperm huniq =>
    refine finish_wrap_borrowMutHole hne_yp hroot hy_b hd_b hfresh_r 0 ?_
    intro ℓ _ _ _
    rw [State.wrapBorrowMutHole_updateAbsVals]
    exact StateRel.absPerm (by simpa using hA) hperm huniq
  | @substLoan Ω_l ℓ_new ℓ_old hfresh hvalid =>
    have hstep₀ := StateRel.substLoan hfresh hvalid
    obtain ⟨v_l, hy_a, _⟩ := hstep₀.lookup_refinesAtHole (h := .id (.var y)) (x := y) rfl rfl hy_b
    have hd_a : Ω_l.lookup h = some d := hstep₀.lookup_eq_of_isPureLit hroot hnotShr hd_b hpure
    refine finish_wrap_borrowMutHole hne_yp hroot hy_b hd_b hfresh_r
        (max (ℓ_new + 1) (ℓ_old + 1)) ?_
    intro ℓ _ _ hbound
    have hne_new : ℓ_new ≠ ℓ := Nat.ne_of_lt (Nat.le_trans (Nat.le_max_left _ _) hbound)
    have hne_old : ℓ_old ≠ ℓ := Nat.ne_of_lt (Nat.le_trans (Nat.le_max_right _ _) hbound)
    rw [State.wrapBorrowMutHole_substLoan_ne y hroot hne_old.symm τ Ω_l]
    exact StateRel.substLoan
      (hfresh.wrapBorrowMutHole_ne hne_new y hroot τ)
      (hvalid.wrapBorrowMutHole_ne hne_yp hroot hy_a hd_a hpure hne_old)
  | @botCongr Ω_l Ω_r h₀ τ₁ τ₂ hlook hupd hty huniq =>
    have hstep₀ := StateRel.botCongr hlook hupd hty huniq
    obtain ⟨v_l, hy_a, _⟩ := hstep₀.lookup_refinesAtHole (h := .id (.var y)) (x := y) rfl rfl hy_b
    have hd_a : Ω_l.lookup h = some d := hstep₀.lookup_eq_of_isPureLit hroot hnotShr hd_b hpure
    have hdisj : h₀.Disjoint h :=
      Hole.disjoint_of_lookup_isPureLit hnotShr hlook hd_a hpure
        (Or.inl ⟨Val.isAtomic_bot, rfl⟩)
    refine finish_wrap_borrowMutHole hne_yp hroot hy_b hd_b hfresh_r 0 ?_
    intro ℓ _ _ _
    have hlook' : (Ω_l.wrapBorrowMutHole y h ℓ τ).lookup (h₀.wrapBorrowMut y) = some (.bot τ₁) := by
      rw [State.lookup_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj, hlook]
    have hupd' := State.update_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj hupd ℓ τ
    exact StateRel.botCongr hlook' hupd' hty (Hole.uniqueAbsIn_wrapBorrowMutHole y h ℓ τ huniq)
  | @borrowCongr Ω_l Ω_r h₀ ℓ₀ τ₁ τ₂ v₁ v₂ hv hlook hupd hty huniq =>
    have hstep₀ := StateRel.borrowCongr hv hlook hupd hty huniq
    obtain ⟨v_l, hy_a, _⟩ := hstep₀.lookup_refinesAtHole (h := .id (.var y)) (x := y) rfl rfl hy_b
    have hd_a : Ω_l.lookup h = some d := hstep₀.lookup_eq_of_isPureLit hroot hnotShr hd_b hpure
    have hdisj : h₀.Disjoint h := by
      rcases hv with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Hole.disjoint_of_lookup_isPureLit hnotShr hlook hd_a hpure
          (Or.inl ⟨Val.isAtomic_borrowShr ℓ₀, rfl⟩)
      · exact Hole.disjoint_of_lookup_isPureLit hnotShr hlook hd_a hpure
          (Or.inl ⟨Val.isAtomic_borrowRes ℓ₀, rfl⟩)
    refine finish_wrap_borrowMutHole hne_yp hroot hy_b hd_b hfresh_r 0 ?_
    intro ℓ _ _ _
    have hlook' : (Ω_l.wrapBorrowMutHole y h ℓ τ).lookup (h₀.wrapBorrowMut y) = some v₁ := by
      rw [State.lookup_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj, hlook]
    have hupd' := State.update_wrapBorrowMutHole hne_yp hroot hy_a hd_a hdisj hupd ℓ τ
    exact StateRel.borrowCongr hv hlook' hupd' hty (Hole.uniqueAbsIn_wrapBorrowMutHole y h ℓ τ huniq)

theorem State.FreshSym.set_ignored {Ω : State} {σ : SymId}
    (hfresh : Ω.FreshSym σ) (id : Ident) (τ : Ty) :
    (Ω.set id (.ignored τ)).FreshSym σ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook; cases hcon
    · exact hfresh (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hfresh (Or.inr ⟨A, hA, hcon⟩)

theorem State.not_containsLoanShr_set_ignored {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanShr ℓ) (id : Ident) (τ : Ty) :
    ¬ (Ω.set id (.ignored τ)).containsLoanShr ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook; cases hcon
    · exact hno (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

theorem State.not_containsLoanMut_set_ignored {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanMut ℓ) (id : Ident) (τ : Ty) :
    ¬ (Ω.set id (.ignored τ)).containsLoanMut ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook; cases hcon
    · exact hno (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

theorem State.not_containsBorrowMut_set_ignored {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsBorrowMut ℓ) (id : Ident) (τ : Ty) :
    ¬ (Ω.set id (.ignored τ)).containsBorrowMut ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook; cases hcon
    · exact hno (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

theorem State.not_containsBorrowShrRes_set_ignored {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsBorrowShrRes ℓ) (id : Ident) (τ : Ty) :
    ¬ (Ω.set id (.ignored τ)).containsBorrowShrRes ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook; cases hcon
    · exact hno (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

theorem State.ValidSubstLoan.set_ignored {Ω : State} {id : Ident} {ℓ : Loan}
    (hnone : Ω id = none) (τ : Ty) (hvalid : Ω.ValidSubstLoan ℓ) :
    (Ω.set id (.ignored τ)).ValidSubstLoan ℓ := by
  rcases hvalid with ⟨hlm, ⟨hcnt, hpair, habs, hcross⟩, hnls, hnbr⟩ | ⟨hls, hnlm, hnbm⟩
  · refine Or.inl ⟨?_, ⟨?_, ?_, habs, ?_⟩,
      State.not_containsLoanShr_set_ignored hnls id τ,
      State.not_containsBorrowShrRes_set_ignored hnbr id τ⟩
    · rcases hlm with ⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩
      · have hne : id' ≠ id := fun e => by rw [e, hnone] at hlook; cases hlook
        exact Or.inl ⟨id', w, (State.set_ne Ω (.ignored τ) hne).trans hlook, hcon⟩
      · exact Or.inr ⟨A, hA, hcon⟩
    · intro id' w hlook
      simp only [State.set_apply] at hlook
      split at hlook
      · cases hlook; simp [Val.countBorrowMut]
      · exact hcnt id' w hlook
    · intro id₁ id₂ v₁ v₂ hne hlook₁ hlook₂ hcon₁
      simp only [State.set_apply] at hlook₁ hlook₂
      split at hlook₁
      · cases hlook₁; cases hcon₁
      · split at hlook₂
        · cases hlook₂; rfl
        · exact hpair id₁ id₂ v₁ v₂ hne hlook₁ hlook₂ hcon₁
    · rintro ⟨⟨id', w, hlook, hcon⟩, habs₁⟩
      simp only [State.set_apply] at hlook
      split at hlook
      · cases hlook; cases hcon
      · exact hcross ⟨⟨id', w, hlook, hcon⟩, habs₁⟩
  · refine Or.inr ⟨?_,
      State.not_containsLoanMut_set_ignored hnlm id τ,
      State.not_containsBorrowMut_set_ignored hnbm id τ⟩
    rcases hls with ⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩
    · have hne : id' ≠ id := fun e => by rw [e, hnone] at hlook; cases hlook
      exact Or.inl ⟨id', w, (State.set_ne Ω (.ignored τ) hne).trans hlook, hcon⟩
    · exact Or.inr ⟨A, hA, hcon⟩

theorem StateRel.set_var_ignored {Ω_l Ω_r : State}
    (hrel : StateRel Ω_l Ω_r) {x : Var} (hx_l : Ω_l (.var x) = none) (τ_i : Ty) :
    StateRel (Ω_l.set (.var x) (.ignored τ_i)) (Ω_r.set (.var x) (.ignored τ_i)) := by
  let v : Val := .ignored τ_i
  have hne_uv : ∀ u₀ : Unnamed, Ident.unnamed u₀ ≠ .var x := fun _ h => Ident.noConfusion h
  induction hrel with
  | refl Ω => exact StateRel.refl (Ω.set (.var x) v)
  | @trans Ω_a Ω_mid Ω_b h₁ _ ih₁ ih₂ =>
    exact StateRel.trans (ih₁ hx_l) (ih₂ ((h₁.var_eq_none_iff x).mp hx_l))
  | @toSymbolic Ω_l Ω_r h w σ τ hlook hplain hfresh hupd hsize hty huniq =>
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    have hlook' : (Ω_l.set (.var x) v).lookup h = some w := by
      rw [State.lookup_set_ne_root Ω_l v hne, hlook]
    have hupd' : (Ω_l.set (.var x) v).update h (.sym σ τ) = some (Ω_r.set (.var x) v) := by
      rw [State.update_set_ne_root Ω_l v (.sym σ τ) hne, hupd]; rfl
    exact StateRel.toSymbolic hlook' hplain (hfresh.set_ignored (.var x) τ_i) hupd' hsize hty
      ((Hole.uniqueAbsIn_set h Ω_l (.var x) v).mpr huniq)
  | @moveValue Ω_l Ω₁ h w u₀ τ hlook hnoOuter hnotInBor hnotInAbs hupd hfresh hsize hnotBot hty =>
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    have hlook' : (Ω_l.set (.var x) v).lookup h = some w := by
      rw [State.lookup_set_ne_root Ω_l v hne, hlook]
    have hupd' : (Ω_l.set (.var x) v).update h (.bot τ) = some (Ω₁.set (.var x) v) := by
      rw [State.update_set_ne_root Ω_l v (.bot τ) hne, hupd]; rfl
    have hfresh' : (Ω₁.set (.var x) v) (.unnamed u₀) = none := by
      rw [State.set_ne _ _ (hne_uv u₀), hfresh]
    rw [State.set_set_comm Ω₁ w v (hne_uv u₀)]
    exact StateRel.moveValue hlook' hnoOuter hnotInBor hnotInAbs hupd' hfresh' hsize hnotBot hty
  | @toAbs Ω_l u₀ w As hlook htoAbs hnodup hfresh =>
    have hlook' : (Ω_l.set (.var x) v) (.unnamed u₀) = some w := by
      rw [State.set_ne _ _ (hne_uv u₀), hlook]
    have hcomm : ((Ω_l.erase (.unnamed u₀)).pushAbsList As).set (.var x) v =
        (((Ω_l.set (.var x) v).erase (.unnamed u₀)).pushAbsList As) := by
      apply State.ext
      · intro id'
        simp only [State.set_apply, State.pushAbsList_apply, State.erase_apply]
        by_cases h₁ : id' == .var x <;> by_cases h₂ : id' == .unnamed u₀
        · have e₁ := eq_of_beq h₁; subst e₁; simp at h₂
        · simp [h₁, h₂]
        · simp [h₁, h₂]
        · simp [h₁, h₂]
      · rfl
    rw [hcomm]
    exact StateRel.toAbs hlook' htoAbs hnodup (fun A hA => (hfresh A hA).set (.var x) v)
  | @mergeAbs Ω_l A₀ A₁ A hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    refine StateRel.mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs ?_ ?_
    · intro ℓ h₁ h₂
      exact State.not_containsLoanShr_set_ignored (hnoDupShr ℓ h₁ h₂) (.var x) τ_i
    · intro ℓ h₁ h₂
      obtain ⟨hf, hc⟩ := hnoDupMut ℓ h₁ h₂
      exact ⟨hf.set_of_false (.var x) rfl, hc⟩
  | @clearAbs Ω_l A hA hempty huniq =>
    exact StateRel.clearAbs hA hempty huniq
  | @freshMutLoan Ω_l Ω₁ h w ℓ τ u₀ hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs hty =>
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    have hlook' : (Ω_l.set (.var x) v).lookup h = some w := by
      rw [State.lookup_set_ne_root Ω_l v hne, hlook]
    have hupd' : (Ω_l.set (.var x) v).update h (.loanMut ℓ τ) = some (Ω₁.set (.var x) v) := by
      rw [State.update_set_ne_root Ω_l v (.loanMut ℓ τ) hne, hupd]; rfl
    have hfresh' : (Ω₁.set (.var x) v) (.unnamed u₀) = none := by
      rw [State.set_ne _ _ (hne_uv u₀), hfreshAnon]
    rw [State.set_set_comm Ω₁ (.borrowMut ℓ w) v (hne_uv u₀)]
    exact StateRel.freshMutLoan hlook' (hfreshLoan.set_of_false (.var x) rfl) hupd' hfresh' hsize
      hnotInShr hnotInAbs hty
  | @freshSharedLoan Ω_l Ω_r h w ℓ hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan =>
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    have hlook' : (Ω_l.set (.var x) v).lookup h = some w := by
      rw [State.lookup_set_ne_root Ω_l v hne, hlook]
    have hupd' : (Ω_l.set (.var x) v).update h (.loanShr ℓ w) = some (Ω_r.set (.var x) v) := by
      rw [State.update_set_ne_root Ω_l v (.loanShr ℓ w) hne, hupd]; rfl
    exact StateRel.freshSharedLoan hlook' (hfreshLoan.set_of_false (.var x) rfl) hupd' hnotLoanShr
      ((Hole.uniqueAbsIn_set h Ω_l (.var x) v).mpr huniq) hnotStepShr hcan
  | @reborrowMutBorrow Ω_l Ω₁ h ℓ₀ ℓ₁ w τ u₀ hlook hfreshLoan hupd hfreshAnon hsize huniq hty =>
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    have hlook' : (Ω_l.set (.var x) v).lookup h = some (.borrowMut ℓ₀ w) := by
      rw [State.lookup_set_ne_root Ω_l v hne, hlook]
    have hupd' : (Ω_l.set (.var x) v).update h (.borrowMut ℓ₁ w) = some (Ω₁.set (.var x) v) := by
      rw [State.update_set_ne_root Ω_l v (.borrowMut ℓ₁ w) hne, hupd]; rfl
    have hfresh' : (Ω₁.set (.var x) v) (.unnamed u₀) = none := by
      rw [State.set_ne _ _ (hne_uv u₀), hfreshAnon]
    rw [State.set_set_comm Ω₁ (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)) v (hne_uv u₀)]
    exact StateRel.reborrowMutBorrow hlook' (hfreshLoan.set_of_false (.var x) rfl) hupd' hfresh' hsize
      ((Hole.uniqueAbsIn_set h Ω_l (.var x) v).mpr huniq) hty
  | @freshSharedBorrow Ω_l h ℓ w u₀ τ hlook hfreshAnon hty =>
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    have hlook' : (Ω_l.set (.var x) v).lookup h = some (.loanShr ℓ w) := by
      rw [State.lookup_set_ne_root Ω_l v hne, hlook]
    have hfresh' : (Ω_l.set (.var x) v) (.unnamed u₀) = none := by
      rw [State.set_ne _ _ (hne_uv u₀), hfreshAnon]
    rw [State.set_set_comm Ω_l (.borrowShr ℓ τ) v (hne_uv u₀)]
    exact StateRel.freshSharedBorrow hlook' hfresh' hty
  | @reborrowSharedLoan Ω_l Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ w w_keep w_fresh splits absId regions
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    have hlook' : (Ω_l.set (.var x) v).lookup h_loan = some (.loanShr ℓ₀ w) := by
      rw [State.lookup_set_ne_root Ω_l v hne, hlook]
    have hupd' : (Ω_l.set (.var x) v).update h_loan (.loanShr ℓ₁ w_fresh) = some (Ω₁.set (.var x) v) := by
      rw [State.update_set_ne_root Ω_l v (.loanShr ℓ₁ w_fresh) hne, hupd]; rfl
    have hx₁ : Ω₁ (.var x) = none := (State.update_eq_none_iff hlook hupd (.var x)).mpr hx_l
    have hx₂ : Ω₂ (.var x) = none := (hrew.eq_none_iff (.var x)).mp hx₁
    refine StateRel.reborrowSharedLoan hlook'
      (hpart.mono_freshSym (fun _ hf => hf.set_ignored (.var x) τ_i))
      (hfreshLoan.set_of_false (.var x) rfl) hfreshAbs hupd'
      (State.not_containsLoanShr_set_ignored hnoLoanShr (.var x) τ_i)
      (hrew.set_ne_root hx₁ v) ?_ hnodupInner ?_
      ((Hole.uniqueAbsIn_set h_loan Ω_l (.var x) v).mpr huniq)
      (fun p hp => (hfreshSplits p hp).set_of_false (.var x) rfl)
      hneSplits hnodupSplits (hrewSplits.set_ne_root hx₂ v)
    · rcases hnoMut with rfl | hfn
      · left; rfl
      · right
        intro hnoBor'
        exact (hfn (fun hb => hnoBor' (State.containsBorrowShrRes_set_of_none hx₂ hb))).set_of_false (.var x) rfl
    · intro Ω_c' hupd_c' ℓ' hmem'
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
      have hupd_c_set : (Ω_l.set (.var x) v).update h_loan (.lit .unit) = some (Ω_c.set (.var x) v) := by
        rw [State.update_set_ne_root Ω_l v (.lit .unit) hne, hupd_c]; rfl
      rw [hupd_c_set] at hupd_c'; injection hupd_c' with hEq; subst hEq
      obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
      exact ⟨State.not_containsLoanShr_set_ignored h₁ (.var x) τ_i,
        State.not_containsLoanMut_set_ignored h₂ (.var x) τ_i,
        State.not_containsBorrowMut_set_ignored h₃ (.var x) τ_i⟩
  | @absEndSharedLoan Ω_l Ω_r h ℓ w hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    have hlook' : (Ω_l.set (.var x) v).lookup h = some (.loanShr ℓ w) := by
      rw [State.lookup_set_ne_root Ω_l v hne, hlook]
    have hupd' : (Ω_l.set (.var x) v).update h w = some (Ω_r.set (.var x) v) := by
      rw [State.update_set_ne_root Ω_l v w hne, hupd]; rfl
    exact StateRel.absEndSharedLoan hinAbs hlook'
      (State.not_containsBorrowShrRes_set_ignored hnoBor (.var x) τ_i) hupd'
      (hfreshLoan.set_of_false (.var x) rfl) ((Hole.uniqueAbsIn_set h Ω_l (.var x) v).mpr huniq)
  | @absEndDupSharedBorrow Ω_l A ℓ τ₁ τ₂ pre suf hA hvals hloan huniq =>
    obtain ⟨h_l, v_l, hlook_l⟩ := hloan
    have hne_l := State.root_ne_id_of_lookup_of_eq_none hlook_l hx_l
    have hlook_l' : (Ω_l.set (.var x) v).lookup h_l = some (.loanShr ℓ v_l) := by
      rw [State.lookup_set_ne_root Ω_l v hne_l, hlook_l]
    exact StateRel.absEndDupSharedBorrow hA hvals ⟨h_l, v_l, hlook_l'⟩ huniq
  | @reborrowSharedBorrow Ω_l Ω₁ Ω₂ Ω_r h_loan ℓ₀ ℓ₁ w w_keep w_fresh splits absId regions
      hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    have hne_loan := State.root_ne_id_of_lookup_of_eq_none hloan hx_l
    have hloan' : (Ω_l.set (.var x) v).lookup h_loan = some (.loanShr ℓ₀ w) := by
      rw [State.lookup_set_ne_root Ω_l v hne_loan, hloan]
    have hupd' : (Ω_l.set (.var x) v).update h_loan (.loanShr ℓ₀ w_keep) = some (Ω₁.set (.var x) v) := by
      rw [State.update_set_ne_root Ω_l v (.loanShr ℓ₀ w_keep) hne_loan, hupd]; rfl
    have hx₁ : Ω₁ (.var x) = none := (State.update_eq_none_iff hloan hupd (.var x)).mpr hx_l
    have hx₂ : Ω₂ (.var x) = none := (hrew.eq_none_iff (.var x)).mp hx₁
    refine StateRel.reborrowSharedBorrow hloan'
      (hpart.mono_freshSym (fun _ hf => hf.set_ignored (.var x) τ_i))
      (hfreshLoan.set_of_false (.var x) rfl) hfreshAbs hupd' (hrew.set_ne_root hx₁ v) hnodupInner ?_
      ((Hole.uniqueAbsIn_set h_loan Ω_l (.var x) v).mpr huniq)
      (fun p hp => (hfreshSplits p hp).set_of_false (.var x) rfl)
      hneSplits hnodupSplits (hrewSplits.set_ne_root hx₂ v)
    intro Ω_c' hupd_c' ℓ' hmem'
    obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hloan (.lit .unit)
    have hupd_c_set : (Ω_l.set (.var x) v).update h_loan (.lit .unit) = some (Ω_c.set (.var x) v) := by
      rw [State.update_set_ne_root Ω_l v (.lit .unit) hne_loan, hupd_c]; rfl
    rw [hupd_c_set] at hupd_c'; injection hupd_c' with hEq; subst hEq
    obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
    exact ⟨State.not_containsLoanShr_set_ignored h₁ (.var x) τ_i,
      State.not_containsLoanMut_set_ignored h₂ (.var x) τ_i,
      State.not_containsBorrowMut_set_ignored h₃ (.var x) τ_i⟩
  | @absClearValue Ω_l A w pre suf hA hplain hvals huniq =>
    exact StateRel.absClearValue hA hplain hvals huniq
  | @absDeconstructPair Ω_l A v₀ v₁ pre suf hA hvals hplain₀ hplain₁ huniq =>
    exact StateRel.absDeconstructPair hA hvals hplain₀ hplain₁ huniq
  | @absDeconstructSum Ω_l A w v₀ τ pre suf hA hw hvals hplain huniq =>
    exact StateRel.absDeconstructSum hA hw hvals hplain huniq
  | @anonValue Ω_l u₀ w hfreshAnon hclear =>
    have hfresh' : (Ω_l.set (.var x) v) (.unnamed u₀) = none := by
      rw [State.set_ne _ _ (hne_uv u₀), hfreshAnon]
    rw [State.set_set_comm Ω_l w v (hne_uv u₀)]
    exact StateRel.anonValue hfresh' hclear
  | @absPerm Ω_l A vals' hA hperm huniq =>
    exact StateRel.absPerm hA hperm huniq
  | @substLoan Ω_l ℓ_new ℓ_old hfresh hvalid =>
    have hsub_eq : (Ω_l.substLoan ℓ_new ℓ_old).set (.var x) v =
        (Ω_l.set (.var x) v).substLoan ℓ_new ℓ_old := by
      apply State.ext
      · intro id'; simp only [State.set_apply, State.substLoan_apply]
        by_cases h₁ : id' == .var x <;> simp [h₁, v, Val.substLoan]
      · rfl
    rw [hsub_eq]
    exact StateRel.substLoan (hfresh.set_of_false (.var x) rfl) (hvalid.set_ignored hx_l τ_i)
  | @botCongr Ω_l Ω_r h τ₁ τ₂ hlook hupd hty huniq =>
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    have hlook' : (Ω_l.set (.var x) v).lookup h = some (.bot τ₁) := by
      rw [State.lookup_set_ne_root Ω_l v hne, hlook]
    have hupd' : (Ω_l.set (.var x) v).update h (.bot τ₂) = some (Ω_r.set (.var x) v) := by
      rw [State.update_set_ne_root Ω_l v (.bot τ₂) hne, hupd]; rfl
    exact StateRel.botCongr hlook' hupd' hty ((Hole.uniqueAbsIn_set h Ω_l (.var x) v).mpr huniq)
  | @borrowCongr Ω_l Ω_r h ℓ τ₁ τ₂ v₁ v₂ hv hlook hupd hty huniq =>
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    have hlook' : (Ω_l.set (.var x) v).lookup h = some v₁ := by
      rw [State.lookup_set_ne_root Ω_l v hne, hlook]
    have hupd' : (Ω_l.set (.var x) v).update h v₂ = some (Ω_r.set (.var x) v) := by
      rw [State.update_set_ne_root Ω_l v v₂ hne, hupd]; rfl
    exact StateRel.borrowCongr hv hlook' hupd' hty ((Hole.uniqueAbsIn_set h Ω_l (.var x) v).mpr huniq)

theorem mutBorrow_preserves_holds
    {Ω_l Ω_r Ω'_r : State} {p : Place} {h : Hole} {v_l v_r : Val} {ℓ_r : Loan} {τ : Ty}
    (hrel : StateRel Ω_l Ω_r)
    (_hres_l : ResolvePlace Ω_l .mut p h)
    (hres_r : ResolvePlace Ω_r .mut p h)
    (hlook_l : Ω_l.lookup h = some v_l)
    (hlook_r : Ω_r.lookup h = some v_r)
    (_hvalid_l : v_l.canTakeMutBor = Bool.true)
    (hvalid_r : v_r.canTakeMutBor = Bool.true)
    (hfresh_r : Ω_r.FreshLoan ℓ_r)
    (hupd_r : Ω_r.update h (.loanMut ℓ_r τ) = some Ω'_r)
    (_hsz_l : v_l.sizeof = τ.sizeof)
    (hsz_r : v_r.sizeof = τ.sizeof)
    (hty_r : EqUpToRegions v_r.ty τ) :
    ∃ ℓ_l Ω'_l,
      Ω_l.FreshLoan ℓ_l ∧
      Ω_l.update h (.loanMut ℓ_l τ) = some Ω'_l ∧
      ValStateRel (.borrowMut ℓ_l v_l) Ω'_l (.borrowMut ℓ_r v_r) Ω'_r := by
  have hk : (Cap.mut : Cap) ≠ .imm := by decide
  obtain ⟨hroot, hnotAbs, hnotShr, _, _⟩ := ResolvePlace.root_and_flags_of_ne_imm hres_r hk
  let d := τ.dummyVal
  have hpure : d.isPureLit = Bool.true := Ty.isPureLit_dummyVal τ
  have hd_sz : d.sizeof = τ.sizeof := Ty.sizeof_dummyVal τ
  have hd_ty : EqUpToRegions d.ty τ := .refl _
  obtain ⟨y, hne_yp, hy_l, hy_r⟩ := State.exists_fresh_var_ne Ω_l Ω_r p.rootVar
  have hne_hy : h.root ≠ .id (.var y) := by
    rw [hroot]; intro heq; exact hne_yp (Ident.var.inj (HoleRoot.id.inj heq)).symm
  -- Step 1: set `.var y` to `d` and swap `y` with `h` across `StateRel`
  have hrel_set_d : StateRel (Ω_l.set (.var y) d) (Ω_r.set (.var y) d) :=
    hrel.set_var_ignored hy_l τ
  obtain ⟨Ω_d_l, hupd_d_l, hlook_d_l⟩ :=
    State.update_lookup_self_of_not_insideAbs hnotAbs hlook_l d
  obtain ⟨Ω_d_r, hupd_d_r, hlook_d_r⟩ :=
    State.update_lookup_self_of_not_insideAbs hnotAbs hlook_r d
  have hy_set_l : (Ω_l.set (.var y) d) (.var y) = some d := State.set_self Ω_l (.var y) d
  have hy_set_r : (Ω_r.set (.var y) d) (.var y) = some d := State.set_self Ω_r (.var y) d
  have hp_set_l : (Ω_l.set (.var y) d).lookup h = some v_l := by
    rw [State.lookup_set_ne_root Ω_l d hne_hy, hlook_l]
  have hp_set_r : (Ω_r.set (.var y) d).lookup h = some v_r := by
    rw [State.lookup_set_ne_root Ω_r d hne_hy, hlook_r]
  have hupd_set_l : (Ω_l.set (.var y) d).update h d = some (Ω_d_l.set (.var y) d) := by
    rw [State.update_set_ne_root Ω_l d d hne_hy, hupd_d_l]; rfl
  have hupd_set_r : (Ω_r.set (.var y) d).update h d = some (Ω_d_r.set (.var y) d) := by
    rw [State.update_set_ne_root Ω_r d d hne_hy, hupd_d_r]; rfl
  have hswap_eq_l : (Ω_l.set (.var y) d).swapVarHole y h = Ω_d_l.set (.var y) v_l := by
    rw [State.swapVarHole_eq_of_update hroot hy_set_l hp_set_l hupd_set_l, State.set_set_self]
  have hswap_eq_r : (Ω_r.set (.var y) d).swapVarHole y h = Ω_d_r.set (.var y) v_r := by
    rw [State.swapVarHole_eq_of_update hroot hy_set_r hp_set_r hupd_set_r, State.set_set_self]
  have hrel_y : StateRel (Ω_d_l.set (.var y) v_l) (Ω_d_r.set (.var y) v_r) := by
    have hs := hrel_set_d.swapVarHole_gen hne_yp hroot hnotShr
      (Or.inr (Or.inr ⟨τ, rfl⟩)) hy_set_r hp_set_r (hd_sz.trans hsz_r.symm)
      (fun _ => hd_ty.trans hty_r.symm)
    rwa [hswap_eq_l, hswap_eq_r] at hs
  have hfresh_y_r : (Ω_d_r.set (.var y) v_r).FreshLoan ℓ_r := by
    have hf_set := State.FreshLoan.set_of_false hfresh_r (.var y)
      (Val.containsLoan_false_of_isPureLit hpure ℓ_r)
    have hf_sw := hf_set.swapVarHole y hroot
    rwa [hswap_eq_r] at hf_sw
  -- Step 2: replace `d` at `h` with `.loanMut` and wrap `.var y` in `.borrowMut` across `StateRel`
  have hy_dl_y : (Ω_d_l.set (.var y) v_l) (.var y) = some v_l := State.set_self Ω_d_l (.var y) v_l
  have hy_dr_y : (Ω_d_r.set (.var y) v_r) (.var y) = some v_r := State.set_self Ω_d_r (.var y) v_r
  have hd_dl : (Ω_d_l.set (.var y) v_l).lookup h = some d := by
    rw [State.lookup_set_ne_root Ω_d_l v_l hne_hy, hlook_d_l]
  have hd_dr : (Ω_d_r.set (.var y) v_r).lookup h = some d := by
    rw [State.lookup_set_ne_root Ω_d_r v_r hne_hy, hlook_d_r]
  obtain ⟨ℓ_l, hfresh_y_l, hrel_wrap⟩ :=
    hrel_y.wrap_var_borrowMutHole hne_yp hroot hnotShr hy_dr_y hvalid_r hd_dr hpure hd_sz hd_ty hfresh_y_r
  -- Recover `Ω_l.FreshLoan ℓ_l` by swapping `y` and `h` back in `Ω_d_l.set (.var y) v_l`
  have hfresh_l : Ω_l.FreshLoan ℓ_l := by
    have hupd_back_l : (Ω_d_l.set (.var y) v_l).update h v_l = some (Ω_l.set (.var y) v_l) := by
      rw [State.update_set_ne_root Ω_d_l v_l v_l hne_hy, State.update_idem hupd_d_l v_l,
          State.update_self_of_lookup_not_insideAbs hnotAbs hlook_l]
      rfl
    have hswap_back_l : (Ω_d_l.set (.var y) v_l).swapVarHole y h = Ω_l.set (.var y) d := by
      rw [State.swapVarHole_eq_of_update hroot hy_dl_y hd_dl hupd_back_l, State.set_set_self]
    have hf_back := hfresh_y_l.swapVarHole y hroot
    rw [hswap_back_l] at hf_back
    rintro (⟨id', u, hid', hu⟩ | ⟨A, hA, hAl⟩)
    · have hne_id : id' ≠ .var y := by
        intro heq; subst heq; rw [hy_l] at hid'; cases hid'
      exact hf_back (Or.inl ⟨id', u, by rw [State.set_ne _ _ hne_id, hid'], hu⟩)
    · exact hf_back (Or.inr ⟨A, hA, hAl⟩)
  -- Simplify `wrapBorrowMutHole` on both sides and conclude `ValStateRel`
  obtain ⟨Ω'_l, hupd_l, _⟩ :=
    State.update_lookup_self_of_not_insideAbs hnotAbs hlook_l (.loanMut ℓ_l τ)
  have hupd_wrap_l : (Ω_d_l.set (.var y) v_l).update h (.loanMut ℓ_l τ) = some (Ω'_l.set (.var y) v_l) := by
    rw [State.update_set_ne_root Ω_d_l v_l (.loanMut ℓ_l τ) hne_hy,
        State.update_idem hupd_d_l (.loanMut ℓ_l τ), hupd_l]
    rfl
  have hupd_wrap_r : (Ω_d_r.set (.var y) v_r).update h (.loanMut ℓ_r τ) = some (Ω'_r.set (.var y) v_r) := by
    rw [State.update_set_ne_root Ω_d_r v_r (.loanMut ℓ_r τ) hne_hy,
        State.update_idem hupd_d_r (.loanMut ℓ_r τ), hupd_r]
    rfl
  rw [State.wrapBorrowMutHole_eq_of_update hroot hy_dl_y hupd_wrap_l, State.set_set_self,
      State.wrapBorrowMutHole_eq_of_update hroot hy_dr_y hupd_wrap_r, State.set_set_self] at hrel_wrap
  have hy'_l : Ω'_l (.var y) = none := by
    rw [State.update_apply_ne_root hupd_l hne_hy, hy_l]
  have hy'_r : Ω'_r (.var y) = none := by
    rw [State.update_apply_ne_root hupd_r hne_hy, hy_r]
  exact ⟨ℓ_l, Ω'_l, hfresh_l, hupd_l, ValStateRel.of_set_fresh_var hy'_l hy'_r hrel_wrap⟩

end LeanDev.LLBCSharp
