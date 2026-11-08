import LeanDev.LLBCSharp.LLBCPlus.ResolveAndAssign
import LeanDev.LLBCSharp.LLBCPlus.MatchBranch
import LeanDev.LLBCSharp.StateWF.SemanticsCoherent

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

theorem StateRelEnv.lookup_eq_of_isPureLit {S_l S_r : EnvState} (hrel : StateRelEnv S_l S_r)
    {h : Hole} {x : Var} {d : Val}
    (hroot : h.root = .id (.var x))
    (hnotShr : h.insideSharedValue = Bool.false)
    (hlook_r : S_r.Ω.lookup h = some d)
    (hpure : d.isPureLit = Bool.true) :
    S_l.Ω.lookup h = some d := by
  induction hrel with
  | refl => exact hlook_r
  | envEquiv => exact hlook_r
  | trans _ _ ih₁ ih₂ => exact ih₁ (ih₂ hlook_r)
  | @toSymbolic S_l Ω_r h₀ v σ τ hv hlook hplain hfresh hupd heval hsize hty huniq =>
    dsimp only [EnvState.stepTo] at hlook_r
    exact State.lookup_eq_of_isPureLit_of_update hnotShr hupd hlook_r hpure
      (Or.inl ⟨Val.isAtomic_sym σ τ, rfl⟩)
  | @moveValue S_l Ω₁ h₀ v u τ hv? ρ' hlook hnoOuter hnotInBor hnotInAbs hupd hfresh heval href hsize hnotBot hty =>
    dsimp only [EnvState.stepTo] at hlook_r
    have hne : h.root ≠ .id (.unnamed u) := by
      rw [hroot]; intro heq; exact Ident.noConfusion (HoleRoot.id.inj heq)
    rw [State.lookup_set_ne_root _ v hne] at hlook_r
    exact State.lookup_eq_of_isPureLit_of_update hnotShr hupd hlook_r hpure
      (Or.inl ⟨Val.isAtomic_bot, rfl⟩)
  | @toAbs S_l u v As e_src ρ_out hlook hsrc htoAbs hnodup hfresh =>
    dsimp only [EnvState.stepTo] at hlook_r
    have hne : Ident.var x ≠ .unnamed u := fun heq => Ident.noConfusion heq
    exact State.lookup_eq_of_root_id hroot hlook_r (State.erase_ne S_l.Ω hne).symm
  | mergeAbs =>
    dsimp only [EnvState.stepTo] at hlook_r
    exact State.lookup_eq_of_root_id hroot hlook_r rfl
  | clearAbs =>
    dsimp only [EnvState.stepTo] at hlook_r
    exact State.lookup_eq_of_root_id hroot hlook_r rfl
  | @freshMutLoan S_l Ω₁ h₀ w ℓ τ u hv? ρ' hlook hfreshLoan hupd hfreshAnon heval href hsize hnotInShr hnotInAbs hty =>
    dsimp only [EnvState.stepTo] at hlook_r
    have hne : h.root ≠ .id (.unnamed u) := by
      rw [hroot]; intro heq; exact Ident.noConfusion (HoleRoot.id.inj heq)
    rw [State.lookup_set_ne_root _ (.borrowMut ℓ w) hne] at hlook_r
    exact State.lookup_eq_of_isPureLit_of_update hnotShr hupd hlook_r hpure
      (Or.inl ⟨Val.isAtomic_loanMut ℓ, rfl⟩)
  | @freshSharedLoan S_l Ω_r h₀ v ℓ hlook hfreshLoan hupd hnoLoanShr huniq hnotStepShr hcan =>
    dsimp only [EnvState.stepTo] at hlook_r
    exact State.lookup_eq_of_isPureLit_of_update hnotShr hupd hlook_r hpure (Or.inr ⟨ℓ, v, rfl⟩)
  | @reborrowMutBorrow S_l Ω₁ h₀ ℓ₀ ℓ₁ v τ u hv? hlook₀ hfreshLoan hupd hfreshAnon heval hsize huniq hty =>
    dsimp only [EnvState.stepTo] at hlook_r
    have hne : h.root ≠ .id (.unnamed u) := by
      rw [hroot]; intro heq; exact Ident.noConfusion (HoleRoot.id.inj heq)
    rw [State.lookup_set_ne_root _ (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)) hne] at hlook_r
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
        have hstep_a : S_l.Ω.lookup (h₀.step .borrowMut) = some v := by
          dsimp only [EnvState.lookup] at hlook₀
          simp [State.lookup, hlook₀]
        rw [State.lookup_append hstep₁ vh'] at hlook_r
        rw [State.lookup_append hstep_a vh', hlook_r]
    · have hdisj : h₀.Disjoint h := ⟨hp₀, hnot_hp⟩
      rw [← State.lookup_of_update_disjoint hdisj hupd]
      exact hlook_r
  | @freshSharedBorrow S_l h₀ ℓ v u τ hv? hlook hfreshAnon heval hty =>
    dsimp only [EnvState.stepTo] at hlook_r
    have hne : h.root ≠ .id (.unnamed u) := by
      rw [hroot]; intro heq; exact Ident.noConfusion (HoleRoot.id.inj heq)
    rw [State.lookup_set_ne_root _ (.borrowShr ℓ τ) hne] at hlook_r
    exact hlook_r
  | @reborrowSharedLoan S_l Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions hv?
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    dsimp only [EnvState.stepTo] at hlook_r
    have hlook₃ : Ω₃.lookup h = some d := State.lookup_eq_of_root_id hroot hlook_r rfl
    have hlook₂ := hrewSplits.lookup_eq_of_isPureLit hnotShr hlook₃ hpure
    have hlook₁ := hrew.lookup_eq_of_isPureLit hnotShr hlook₂ hpure
    exact State.lookup_eq_of_isPureLit_of_update hnotShr hupd hlook₁ hpure
      (Or.inr ⟨ℓ₁, v_fresh, rfl⟩)
  | @absEndSharedLoan S_l Ω_r h₀ ℓ v hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    dsimp only [EnvState.stepTo] at hlook_r
    have hne_root : h₀.root ≠ h.root := by
      intro heq
      rw [hroot] at heq
      rw [Hole.insideAbs_eq_false_of_root_id heq] at hinAbs
      cases hinAbs
    rw [← State.lookup_of_update_disjoint (Hole.disjoint_of_root_ne_priv hne_root) hupd]
    exact hlook_r
  | absEndDupSharedBorrow =>
    dsimp only [EnvState.stepTo] at hlook_r
    exact State.lookup_eq_of_root_id hroot hlook_r rfl
  | @reborrowSharedBorrow S_l Ω₁ Ω₂ Ω_r h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions hv?
      hloan hpart hfreshLoan hfreshAbs hupd hrew heval hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    dsimp only [EnvState.stepTo] at hlook_r
    have hlook_r' : Ω_r.lookup h = some d := State.lookup_eq_of_root_id hroot hlook_r rfl
    have hlook₂ := hrewSplits.lookup_eq_of_isPureLit hnotShr hlook_r' hpure
    have hlook₁ := hrew.lookup_eq_of_isPureLit hnotShr hlook₂ hpure
    exact State.lookup_eq_of_isPureLit_of_update hnotShr hupd hlook₁ hpure
      (Or.inr ⟨ℓ₀, v_keep, rfl⟩)
  | absClearValue =>
    dsimp only [EnvState.stepTo] at hlook_r
    exact State.lookup_eq_of_root_id hroot hlook_r rfl
  | absDeconstructPair =>
    dsimp only [EnvState.stepTo] at hlook_r
    exact State.lookup_eq_of_root_id hroot hlook_r rfl
  | absDeconstructSum =>
    dsimp only [EnvState.stepTo] at hlook_r
    exact State.lookup_eq_of_root_id hroot hlook_r rfl
  | @anonValue S_l u v hfreshAnon hclear =>
    dsimp only [EnvState.stepTo] at hlook_r
    have hne : h.root ≠ .id (.unnamed u) := by
      rw [hroot]; intro heq; exact Ident.noConfusion (HoleRoot.id.inj heq)
    rw [State.lookup_set_ne_root _ v hne] at hlook_r
    exact hlook_r
  | absPerm =>
    exact State.lookup_eq_of_root_id hroot hlook_r rfl
  | @substLoan S_l ℓ_new ℓ_old hfresh hvalid =>
    dsimp only [EnvState.stepTo] at hlook_r
    rw [State.lookup_substLoan_of_root_id hroot] at hlook_r
    cases hl : S_l.Ω.lookup h with
    | none => simp [hl] at hlook_r
    | some u =>
      simp only [hl, Option.map_some, Option.some.injEq] at hlook_r
      have hu_pure : u.isPureLit = Bool.true := by
        rw [← Val.isPureLit_substLoan ℓ_new ℓ_old u, hlook_r, hpure]
      rw [Val.substLoan_eq_of_isPureLit hu_pure ℓ_new ℓ_old] at hlook_r
      subst hlook_r
      rfl
  | @botCongr S_l Ω_r h₀ τ₁ τ₂ hlook hupd hty huniq =>
    dsimp only [EnvState.stepTo] at hlook_r
    exact State.lookup_eq_of_isPureLit_of_update hnotShr hupd hlook_r hpure
      (Or.inl ⟨Val.isAtomic_bot, rfl⟩)
  | @borrowCongr S_l Ω_r h₀ ℓ τ₁ τ₂ v₁ v₂ hv hlook hupd hty huniq =>
    dsimp only [EnvState.stepTo] at hlook_r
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
    {S_a S_b : EnvState} {y x_p : Var} {h : Hole} {v_r d : Val} {ℓ_r : Loan} {τ : Ty}
    (hne_yp : y ≠ x_p)
    (hroot : h.root = .id (.var x_p))
    (hy_b : S_b.Ω (.var y) = some v_r)
    (hd_b : S_b.Ω.lookup h = some d)
    (hfresh_r : S_b.Ω.FreshLoan ℓ_r)
    (bound : Nat)
    (hstep : ∀ ℓ : Loan,
      S_a.Ω.FreshLoan ℓ → S_b.Ω.FreshLoan ℓ → bound ≤ ℓ →
      StateRelEnv (S_a.stepTo (S_a.Ω.wrapBorrowMutHole y h ℓ τ) S_a.ρ)
                  (S_b.stepTo (S_b.Ω.wrapBorrowMutHole y h ℓ τ) S_b.ρ)) :
    ∃ ℓ_l : Loan,
      S_a.Ω.FreshLoan ℓ_l ∧
      StateRelEnv (S_a.stepTo (S_a.Ω.wrapBorrowMutHole y h ℓ_l τ) S_a.ρ)
                  (S_b.stepTo (S_b.Ω.wrapBorrowMutHole y h ℓ_r τ) S_b.ρ) := by
  let ℓ : Nat := max (S_a.Ω.maxLoan + 1) (max (S_b.Ω.maxLoan + 1) (max (ℓ_r + 1) bound))
  have hmax₁ : S_a.Ω.maxLoan < ℓ := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
  have hmax_r1 : max (S_b.Ω.maxLoan + 1) (max (ℓ_r + 1) bound) ≤ ℓ := Nat.le_max_right _ _
  have hmax₂ : S_b.Ω.maxLoan < ℓ := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_max_left _ _) hmax_r1)
  have hmax_r2 : max (ℓ_r + 1) bound ≤ ℓ := Nat.le_trans (Nat.le_max_right _ _) hmax_r1
  have hfresh_a : S_a.Ω.FreshLoan ℓ := State.freshLoan_of_maxLoan_lt hmax₁
  have hfresh_b : S_b.Ω.FreshLoan ℓ := State.freshLoan_of_maxLoan_lt hmax₂
  have hne_rl : ℓ_r ≠ ℓ := Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_max_left _ _) hmax_r2))
  have hrel_step : StateRelEnv (S_a.stepTo (S_a.Ω.wrapBorrowMutHole y h ℓ τ) S_a.ρ)
                               (S_b.stepTo (S_b.Ω.wrapBorrowMutHole y h ℓ τ) S_b.ρ) :=
    hstep ℓ hfresh_a hfresh_b (Nat.le_trans (Nat.le_max_right _ _) hmax_r2)
  have hfresh_r_wrap : (S_b.Ω.wrapBorrowMutHole y h ℓ τ).FreshLoan ℓ_r :=
    hfresh_r.wrapBorrowMutHole_ne hne_rl y hroot τ
  have hvalid_wrap : (S_b.Ω.wrapBorrowMutHole y h ℓ τ).ValidSubstLoan ℓ :=
    State.ValidSubstLoan.wrapBorrowMutHole_self_of_freshLoan hne_yp hroot hy_b hd_b hfresh_b
  have hrel_subst : StateRelEnv (S_b.stepTo (S_b.Ω.wrapBorrowMutHole y h ℓ τ) S_b.ρ)
      ((S_b.stepTo (S_b.Ω.wrapBorrowMutHole y h ℓ τ) S_b.ρ).stepTo ((S_b.Ω.wrapBorrowMutHole y h ℓ τ).substLoan ℓ_r ℓ) S_b.ρ) :=
    StateRelEnv.substLoan (S_l := S_b.stepTo (S_b.Ω.wrapBorrowMutHole y h ℓ τ) S_b.ρ) hfresh_r_wrap hvalid_wrap
  rw [State.substLoan_wrapBorrowMutHole_self_of_freshLoan y hroot hfresh_b ℓ_r τ] at hrel_subst
  exact ⟨ℓ, hfresh_a, StateRelEnv.trans hrel_step hrel_subst⟩


/-! #### Direct `mutBorrow` commutation: environment-agreement toolkit (private copy) -/

/-- `ρ_mod` agrees with `ρ_orig.setOpt (progVar x) hv?` everywhere. -/
private def AgreeExceptPV (x : Var) (hv? : Option HLLC.Val) (ρ_orig ρ_mod : HLLCEnv) : Prop :=
  ∀ z, ρ_mod.lookup? z = (ρ_orig.setOpt (progVar x) hv?).lookup? z

private theorem AgreeExceptPV.refl (x : Var) (hv? : Option HLLC.Val) (ρ : HLLCEnv) :
    AgreeExceptPV x hv? ρ (ρ.setOpt (progVar x) hv?) :=
  fun _ => rfl

private theorem AgreeExceptPV.lookup?_ne {x : Var} {hv? : Option HLLC.Val} {ρ₁ ρ₂ : HLLCEnv}
    (h : AgreeExceptPV x hv? ρ₁ ρ₂) {z : Var} (hz : z ≠ progVar x) :
    ρ₂.lookup? z = ρ₁.lookup? z :=
  (h z).trans (HLLCEnv.lookup?_setOpt_of_ne ρ₁ hz hv?)

private theorem AgreeExceptPV.lookup?_symVar {x : Var} {hv? : Option HLLC.Val} {ρ₁ ρ₂ : HLLCEnv}
    (h : AgreeExceptPV x hv? ρ₁ ρ₂) (σ : SymId) :
    ρ₂.lookup? (symVar σ) = ρ₁.lookup? (symVar σ) :=
  h.lookup?_ne (progVar_ne_symVar x σ).symm

private theorem AgreeExceptPV.set_ne {x : Var} {hv? : Option HLLC.Val} {ρ₁ ρ₂ : HLLCEnv}
    (h : AgreeExceptPV x hv? ρ₁ ρ₂) {k : Var} (hk : k ≠ progVar x) (w : HLLC.Val) :
    AgreeExceptPV x hv? (ρ₁.set k w) (ρ₂.set k w) := by
  intro z; by_cases hz : z = k
  · subst hz
    simp only [HLLCEnv.lookup?_set, ↓reduceIte, HLLCEnv.lookup?_setOpt_of_ne _ hk hv?]
  · simp only [HLLCEnv.lookup?_set, hz, ↓reduceIte, h z]
    cases hv? <;> simp [HLLCEnv.setOpt, HLLCEnv.lookup?_set, hz]

private theorem AgreeExceptPV.setOpt_ne {x : Var} {hv? : Option HLLC.Val} {ρ₁ ρ₂ : HLLCEnv}
    (h : AgreeExceptPV x hv? ρ₁ ρ₂) {k : Var} (hk : k ≠ progVar x) (w? : Option HLLC.Val) :
    AgreeExceptPV x hv? (ρ₁.setOpt k w?) (ρ₂.setOpt k w?) := by
  cases w? with | none => exact h | some w => exact h.set_ne hk w

private theorem AgreeExceptPV.erase_ne {x : Var} {hv? : Option HLLC.Val} {ρ₁ ρ₂ : HLLCEnv}
    (h : AgreeExceptPV x hv? ρ₁ ρ₂) {k : Var} (hk : k ≠ progVar x) :
    AgreeExceptPV x hv? (ρ₁.erase k) (ρ₂.erase k) := by
  intro z; by_cases hz : z = k
  · subst hz
    simp only [HLLCEnv.lookup?_erase, ↓reduceIte, HLLCEnv.lookup?_setOpt_of_ne _ hk hv?]
  · simp only [HLLCEnv.lookup?_erase, hz, ↓reduceIte, h z]
    cases hv? <;> simp [HLLCEnv.setOpt, HLLCEnv.lookup?_set, HLLCEnv.lookup?_erase, hz]

private theorem AgreeExceptPV.substMany_eq {x : Var} {hv? : Option HLLC.Val} {ρ₁ ρ₂ : HLLCEnv}
    (h : AgreeExceptPV x hv? ρ₁ ρ₂) {e : HLLC.Expr} (he : e.hasVar (progVar x) = Bool.false) :
    e.substMany ρ₂ = e.substMany ρ₁ :=
  e.substMany_congr fun z hz => h.lookup?_ne fun hzx => by rw [hzx, he] at hz; cases hz

private theorem EvalVal.congr_find_sym_mb {Ω₁ Ω₂ : State} {ρ₁ ρ₂ : HLLCEnv} {v : Val}
    {hv? : Option HLLC.Val} (h : EvalVal Ω₁ ρ₁ v hv?)
    (hf : ∀ ℓ w, Ω₁.findSharedLoanVal? ℓ = some w → Ω₂.findSharedLoanVal? ℓ = some w)
    (hs : ∀ σ, ρ₂.lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) :
    EvalVal Ω₂ ρ₂ v hv? := by
  induction h with
  | lit l => exact .lit l
  | sym σ τ => rw [← hs σ]; exact .sym σ τ
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih
  | borrowShr τ hfind _ ih => exact .borrowShr τ (hf _ _ hfind) ih
  | borrowRes τ hfind _ ih => exact .borrowRes τ (hf _ _ hfind) ih
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ

private theorem EvalValWithPrev.congr_find_sym_mb {Ω₁ Ω₂ : State} {ρ₁ ρ₂ : HLLCEnv} {v : Val}
    {prev? hv? : Option HLLC.Val} (h : EvalValWithPrev Ω₁ ρ₁ v prev? hv?)
    (hf : ∀ ℓ w, Ω₁.findSharedLoanVal? ℓ = some w → Ω₂.findSharedLoanVal? ℓ = some w)
    (hs : ∀ σ, ρ₂.lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) :
    EvalValWithPrev Ω₂ ρ₂ v prev? hv? := by
  induction h with
  | lit l p => exact .lit l p
  | sym σ τ p => rw [← hs σ]; exact .sym σ τ p
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih
  | borrowShr τ p hfind hev => exact .borrowShr τ p (hf _ _ hfind) (hev.congr_find_sym_mb hf hs)
  | borrowRes τ p hfind hev => exact .borrowRes τ p (hf _ _ hfind) (hev.congr_find_sym_mb hf hs)
  | bot τ p => exact .bot τ p
  | loanMut ℓ τ p => exact .loanMut ℓ τ p
  | ignored τ p => exact .ignored τ p

private theorem EvalValDefault.congr_find_sym_mb {Ω₁ Ω₂ : State} {ρ₁ ρ₂ : HLLCEnv} {v : Val}
    {hv? : Option HLLC.Val} (h : EvalValDefault Ω₁ ρ₁ v hv?)
    (hf : ∀ ℓ w, Ω₁.findSharedLoanVal? ℓ = some w → Ω₂.findSharedLoanVal? ℓ = some w)
    (hs : ∀ σ, ρ₂.lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) :
    EvalValDefault Ω₂ ρ₂ v hv? := by
  induction h with
  | lit l => exact .lit l
  | sym σ τ => rw [← hs σ]; exact .sym σ τ
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih
  | borrowShr τ hfind _ ih => exact .borrowShr τ (hf _ _ hfind) ih
  | borrowRes τ hfind _ ih => exact .borrowRes τ (hf _ _ hfind) ih
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ

/-- `evalHolePrev?` only inspects the binding of the root identifier of the hole. -/
private theorem evalHolePrev?_congr_root_mb {ρ₁ ρ₂ : HLLCEnv} :
    ∀ {h : Hole}, (∀ id, h.root = .id id → ρ₂.lookup? (identToHLLC id) = ρ₁.lookup? (identToHLLC id)) →
      evalHolePrev? ρ₂ h = evalHolePrev? ρ₁ h
  | .id id₀, hr => hr id₀ rfl
  | .abs _ _, _ => rfl
  | .step h' δ, hr => by
    have ih := evalHolePrev?_congr_root_mb (h := h') (fun id hid => hr id (by simpa [Hole.root] using hid))
    cases δ <;> simp [evalHolePrev?, ih]

private theorem evalHolePrev?_agreeExceptPV {x : Var} {hv? : Option HLLC.Val} {ρ₁ ρ₂ : HLLCEnv}
    (hag : AgreeExceptPV x hv? ρ₁ ρ₂) {h : Hole} (hroot : h.root ≠ .id (.var x)) :
    evalHolePrev? ρ₂ h = evalHolePrev? ρ₁ h :=
  evalHolePrev?_congr_root_mb fun id hid => hag.lookup?_ne fun e =>
    hroot (by rw [hid, (identToHLLC_inj (id₁ := id) (id₂ := .var x)).mp e])

/-- General transport of `EvalHoleOrVal` across a change of state, hole, and environment. -/
private theorem EvalHoleOrVal.transport_mb {Ω₁ Ω₂ : State} {ρ₁ ρ₂ : HLLCEnv} {h₁ h₂ : Hole} {v : Val}
    {hv? : Option HLLC.Val} (hev : EvalHoleOrVal Ω₁ ρ₁ h₁ v hv?)
    (hlook : Ω₂.lookup h₂ = Ω₁.lookup h₁)
    (hhole : holeToExprHLLC h₂ = holeToExprHLLC h₁)
    (hprev : evalHolePrev? ρ₂ h₂ = evalHolePrev? ρ₁ h₁)
    (hf : ∀ ℓ w, Ω₁.findSharedLoanVal? ℓ = some w → Ω₂.findSharedLoanVal? ℓ = some w)
    (hs : ∀ σ, ρ₂.lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) :
    EvalHoleOrVal Ω₂ ρ₂ h₂ v hv? := by
  have he_eq : holeToExprStateHLLC Ω₂ h₂ = holeToExprStateHLLC Ω₁ h₁ := by
    unfold holeToExprStateHLLC; rw [hlook, hhole]
  cases hev with
  | someHole hs₁ hev₁ =>
    exact .someHole (he_eq.trans hs₁) (hprev ▸ hev₁.congr_find_sym_mb hf hs)
  | noneHole hn₁ hev₁ =>
    exact .noneHole (he_eq.trans hn₁) (hev₁.congr_find_sym_mb hf hs)

private theorem Hole.rootIdent?_ne_var_of_root_ne_mb {x : Var} {h : Hole} {id₀ : Ident}
    (hr : h.root ≠ .id (.var x)) (hi : h.rootIdent? = some id₀) : id₀ ≠ .var x := by
  induction h with
  | id i => cases hi; exact fun he => hr (by simp [Hole.root, he])
  | abs _ _ => cases hi
  | step h' _ ih => exact ih (by simpa [Hole.root] using hr) hi

private theorem RefreshHoleRootEnv.agreeExceptPV {Ω₁ Ω₂ : State} {h : Hole}
    {ρ₁ ρ'₁ ρ₂ : HLLCEnv} {x : Var} {hv? : Option HLLC.Val}
    (hroot : h.root ≠ .id (.var x))
    (hΩ : ∀ id, h.rootIdent? = some id → Ω₂ id = Ω₁ id)
    (hf : ∀ ℓ w, Ω₁.findSharedLoanVal? ℓ = some w → Ω₂.findSharedLoanVal? ℓ = some w)
    (hag : AgreeExceptPV x hv? ρ₁ ρ₂)
    (href : RefreshHoleRootEnv Ω₁ h ρ₁ ρ'₁) :
    ∃ ρ'₂, RefreshHoleRootEnv Ω₂ h ρ₂ ρ'₂ ∧ AgreeExceptPV x hv? ρ'₁ ρ'₂ := by
  cases href with
  | noneRoot hr => exact ⟨ρ₂, .noneRoot hr, hag⟩
  | someRoot hr href_id =>
    have hne_id := Hole.rootIdent?_ne_var_of_root_ne_mb hroot hr
    have hne_hllc : identToHLLC _ ≠ progVar x :=
      fun e => hne_id ((identToHLLC_inj (id₁ := _) (id₂ := .var x)).mp e)
    have hΩ_id := hΩ _ hr
    cases href_id with
    | @active w hw? hlook hnb heval =>
      refine ⟨ρ₂.setOpt (identToHLLC _) hw?,
        .someRoot hr (.active (by rw [hΩ_id, hlook]) hnb ?_), hag.setOpt_ne hne_hllc hw?⟩
      rw [hag.lookup?_ne hne_hllc]
      exact heval.congr_find_sym_mb hf hag.lookup?_symVar
    | inactive hinact =>
      refine ⟨ρ₂, .someRoot hr (.inactive ?_), hag⟩
      rcases hinact with hn | ⟨w, hl, hb⟩
      · exact .inl (by rw [hΩ_id, hn])
      · exact .inr ⟨w, by rw [hΩ_id, hl], hb⟩

private theorem initFreshMutLoanRootEnv_agreeExceptPV {h : Hole} (w : Val) (τ : Ty)
    {x : Var} {hv? : Option HLLC.Val} {ρ₁ ρ₂ : HLLCEnv}
    (hroot : h.root ≠ .id (.var x)) (hag : AgreeExceptPV x hv? ρ₁ ρ₂) :
    AgreeExceptPV x hv? (initFreshMutLoanRootEnv h w τ ρ₁) (initFreshMutLoanRootEnv h w τ ρ₂) := by
  cases h with
  | id id₀ =>
    have hne : identToHLLC id₀ ≠ progVar x :=
      fun e => hroot (by have := (identToHLLC_inj (id₁ := id₀) (id₂ := .var x)).mp e; simp [Hole.root, this])
    simp only [initFreshMutLoanRootEnv]
    cases w.isBot <;> first | exact hag | exact hag.set_ne hne _
  | abs _ _ | step _ _ => exact hag

private theorem bindValSymsEnv_agreeExceptPV {x : Var} {hv? : Option HLLC.Val}
    (w : Val) (hw : HLLC.Val) {ρ₁ ρ₂ : HLLCEnv}
    (hag : AgreeExceptPV x hv? ρ₁ ρ₂) :
    AgreeExceptPV x hv? (bindValSymsEnv w hw ρ₁) (bindValSymsEnv w hw ρ₂) := by
  induction w generalizing hw ρ₁ ρ₂ with
  | sym σ _ => exact hag.set_ne (progVar_ne_symVar x σ).symm hw
  | pair v₀ v₁ ih₀ ih₁ =>
    cases hw <;> exact ih₁ _ (ih₀ _ hag)
  | left v _ ih | right v _ ih =>
    cases hw <;> exact ih _ hag
  | borrowMut _ v ih | loanShr _ v ih =>
    exact ih hw hag
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    exact hag

private theorem lookupLoanVarExpr_hasVar_false_mb {z : Var}
    (table : List ((Loan × HLLC.Ty) × Var)) (hnot : ∀ p ∈ table, p.2 ≠ z) (k : Loan × HLLC.Ty) :
    (lookupLoanVarExpr table k).hasVar z = Bool.false := by
  unfold lookupLoanVarExpr lookupLoanExpr
  induction table with
  | nil => rfl
  | cons q rest ih =>
    simp only [List.map_cons, List.findSome?_cons]
    by_cases hq : q.1 == k
    · simp [hq, HLLC.Expr.hasVar, beq_false_of_ne (hnot q (.head _))]
    · simp only [hq]
      exact ih fun p hp => hnot p (.tail _ hp)

private theorem mkTupleExpr_hasVar_false_mb {z : Var} :
    ∀ (es : List HLLC.Expr), (∀ e ∈ es, e.hasVar z = Bool.false) → (mkTupleExpr es).hasVar z = Bool.false
  | [], _ => rfl
  | [e], h => h e (.head _)
  | e :: e' :: es, h => by
    simp [mkTupleExpr, HLLC.Expr.hasVar, h e (.head _),
      mkTupleExpr_hasVar_false_mb (e' :: es) fun a ha => h a (.tail _ ha)]

private theorem letTuple_hasVar_false_mb {z : Var} (hz_tmp : ∀ idx, z ≠ tmpVar idx) :
    ∀ (xs : List Var) (e_tup body : HLLC.Expr) (tmpBase : Nat),
      e_tup.hasVar z = Bool.false → body.hasVar z = Bool.false →
      (letTuple xs e_tup body tmpBase).hasVar z = Bool.false
  | [], e_tup, body, tmpBase, he, hb => by simp [letTuple, HLLC.Expr.hasVar, he, hb]
  | [y], e_tup, body, tmpBase, he, hb => by simp [letTuple, HLLC.Expr.hasVar, he, hb]
  | y :: y' :: rest, e_tup, body, tmpBase, he, hb => by
    have ht : (tmpVar tmpBase == z) = Bool.false := beq_false_of_ne (hz_tmp tmpBase).symm
    simp [letTuple, HLLC.Expr.hasVar, he, ht,
      letTuple_hasVar_false_mb hz_tmp (y' :: rest) (.snd (.var (tmpVar tmpBase))) body (tmpBase + 1)
        (by simp [HLLC.Expr.hasVar, ht]) hb]

private theorem zip_tmpVars_ne_mb {α : Type} {z : Var} (hz_tmp : ∀ idx, z ≠ tmpVar idx)
    (xs : List α) (f : Nat → Nat) (n : Nat) :
    ∀ p ∈ xs.zip ((List.range n).map (fun i => tmpVar (f i))), p.2 ≠ z := by
  intro p hp
  have hm := List.of_mem_zip hp
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hm.2
  rw [← hi]
  exact (hz_tmp (f i)).symm

private theorem projectExpr_hasVar_false_mb {z : Var} (hz_tmp : ∀ idx, z ≠ tmpVar idx)
    {e : HLLC.Expr} (he : e.hasVar z = Bool.false) (idx : Nat) :
    (projectSumLeftExpr e idx).hasVar z = Bool.false ∧
    (projectSumRightExpr e idx).hasVar z = Bool.false ∧
    (projectFstExpr e).hasVar z = Bool.false ∧
    (projectSndExpr e).hasVar z = Bool.false := by
  have ht : (tmpVar (idx + 1) == z) = Bool.false := beq_false_of_ne (hz_tmp (idx + 1)).symm
  have hml : (HLLC.Expr.matchSum e (tmpVar (idx + 1)) (.var (tmpVar (idx + 1))) (tmpVar (idx + 1)) .panic).hasVar z =
      Bool.false := by simp [HLLC.Expr.hasVar, he, ht]
  have hmr : (HLLC.Expr.matchSum e (tmpVar (idx + 1)) .panic (tmpVar (idx + 1)) (.var (tmpVar (idx + 1)))).hasVar z =
      Bool.false := by simp [HLLC.Expr.hasVar, he, ht]
  have hfst : (HLLC.Expr.fst e).hasVar z = Bool.false := he
  have hsnd : (HLLC.Expr.snd e).hasVar z = Bool.false := he
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases e with
    | val v => cases v <;> first | rfl | exact hml
    | inl e' => exact he
    | _ => exact hml
  · cases e with
    | val v => cases v <;> first | rfl | exact hmr
    | inr e' => exact he
    | _ => exact hmr
  · cases e with
    | val v => cases v <;> first | rfl | exact hfst
    | pair e₀ e₁ => simp only [HLLC.Expr.hasVar, Bool.or_eq_false_iff] at he; exact he.1
    | _ => exact hfst
  · cases e with
    | val v => cases v <;> first | rfl | exact hsnd
    | pair e₀ e₁ => simp only [HLLC.Expr.hasVar, Bool.or_eq_false_iff] at he; exact he.2
    | _ => exact hsnd

private theorem mergeAbsBody_hasVar_false_mb (A₀ A₁ A : RegionAbs) {z : Var}
    (hz_tmp : ∀ idx, z ≠ tmpVar idx) (hz_back : ∀ a, z ≠ backVar a) :
    let m := A.numLoansMut; let m₁ := A₁.numLoansMut
    let n₀ := A₀.numBorrowsMut; let n₁ := A₁.numBorrowsMut
    let inVars := (List.range m).map (fun i => tmpVar (1 + i))
    let outVars₁ := (List.range n₁).map (fun i => tmpVar (1 + m + i))
    let outVars₀ := (List.range n₀).map (fun i => tmpVar (1 + m + n₁ + i))
    let inTable := A.loansMutTyped.zip inVars
    let outTable₁ := A₁.borrowsMutTyped.zip outVars₁
    let outTable₀ := A₀.borrowsMutTyped.zip outVars₀
    let argsFor₁ := A₁.loansMutTyped.map (lookupLoanVarExpr inTable)
    let argsFor₀ := A₀.loansMutTyped.map (lookupLoanVarExpr (outTable₁ ++ inTable))
    let mergedOutExprs := A.borrowsMutTyped.map (lookupLoanVarExpr (outTable₀ ++ outTable₁))
    let call₁ := HLLC.Expr.app (.var (backVar A₁.absId)) (mkTupleExpr argsFor₁)
    let call₀ := HLLC.Expr.app (.var (backVar A₀.absId)) (mkTupleExpr argsFor₀)
    let tmpScratch := 1 + m + m₁ + n₁ + n₀ + 1
    (letTuple inVars (.var (tmpVar 0))
      (letTuple outVars₁ call₁
        (letTuple outVars₀ call₀ (mkTupleExpr mergedOutExprs)
          (tmpScratch + inVars.length + outVars₁.length))
        (tmpScratch + inVars.length)) tmpScratch).hasVar z = Bool.false := by
  dsimp only
  have hin := zip_tmpVars_ne_mb hz_tmp A.loansMutTyped (1 + ·) A.numLoansMut
  have hout₁ := zip_tmpVars_ne_mb hz_tmp A₁.borrowsMutTyped (1 + A.numLoansMut + ·) A₁.numBorrowsMut
  have hout₀ := zip_tmpVars_ne_mb hz_tmp A₀.borrowsMutTyped (1 + A.numLoansMut + A₁.numBorrowsMut + ·) A₀.numBorrowsMut
  apply letTuple_hasVar_false_mb hz_tmp
  · simp [HLLC.Expr.hasVar, beq_false_of_ne (hz_tmp 0).symm]
  · apply letTuple_hasVar_false_mb hz_tmp
    · simp only [HLLC.Expr.hasVar, beq_false_of_ne (hz_back A₁.absId).symm, Bool.false_or]
      exact mkTupleExpr_hasVar_false_mb _ fun e he => by
        obtain ⟨k, _, hk⟩ := List.mem_map.mp he; rw [← hk]
        exact lookupLoanVarExpr_hasVar_false_mb _ hin k
    · apply letTuple_hasVar_false_mb hz_tmp
      · simp only [HLLC.Expr.hasVar, beq_false_of_ne (hz_back A₀.absId).symm, Bool.false_or]
        exact mkTupleExpr_hasVar_false_mb _ fun e he => by
          obtain ⟨k, _, hk⟩ := List.mem_map.mp he; rw [← hk]
          exact lookupLoanVarExpr_hasVar_false_mb _ (fun p hp => (List.mem_append.mp hp).elim (hout₁ p) (hin p)) k
      · exact mkTupleExpr_hasVar_false_mb _ fun e he => by
          obtain ⟨k, _, hk⟩ := List.mem_map.mp he; rw [← hk]
          exact lookupLoanVarExpr_hasVar_false_mb _ (fun p hp => (List.mem_append.mp hp).elim (hout₀ p) (hout₁ p)) k

private theorem ToAbsEnv.agreeExceptPV {e_u : HLLC.Expr} {w : Val} {As : List RegionAbs}
    {ρ₁ ρ_out₁ ρ₂ : HLLCEnv} {idx : Nat} {x : Var} {hv? : Option HLLC.Val}
    (he : e_u.hasVar (progVar x) = Bool.false) (hag : AgreeExceptPV x hv? ρ₁ ρ₂)
    (hto : ToAbsEnv e_u w As ρ₁ idx ρ_out₁) :
    ∃ ρ_out₂, ToAbsEnv e_u w As ρ₂ idx ρ_out₂ ∧ AgreeExceptPV x hv? ρ_out₁ ρ_out₂ := by
  induction hto generalizing ρ₂ with
  | empty hp => exact ⟨ρ₂, .empty hp, hag⟩
  | plain a r hp => exact ⟨_, .plain a r hp, hag.set_ne (progVar_ne_backVar x a).symm _⟩
  | sharedBorrow a r ℓ τ => exact ⟨_, .sharedBorrow a r ℓ τ, hag.set_ne (progVar_ne_backVar x a).symm _⟩
  | mutLoan a r ℓ τ => exact ⟨_, .mutLoan a r ℓ τ, hag.set_ne (progVar_ne_backVar x a).symm _⟩
  | sharedLoan a r ℓ v₀ =>
    refine ⟨_, .sharedLoan a r ℓ v₀, ?_⟩
    unfold applyToAbsSharedLoanEnv
    rw [hag.substMany_eq he]; exact hag.set_ne (progVar_ne_backVar x a).symm _
  | mutBorrow a r hnb hin hnm hs ht =>
    refine ⟨_, .mutBorrow a r hnb hin hnm hs ht, ?_⟩
    unfold applyToAbsMutBorrowEnv
    rw [hag.substMany_eq he]; exact hag.set_ne (progVar_ne_backVar x a).symm _
  | @sumLeft _ _ _ _ _ _ idx₀ _ ih =>
    obtain ⟨ρ', h', ha'⟩ := ih (projectExpr_hasVar_false_mb (progVar_ne_tmpVar x) he idx₀).1 hag
    exact ⟨ρ', .sumLeft h', ha'⟩
  | @sumRight _ _ _ _ _ _ idx₀ _ ih =>
    obtain ⟨ρ', h', ha'⟩ := ih (projectExpr_hasVar_false_mb (progVar_ne_tmpVar x) he idx₀).2.1 hag
    exact ⟨ρ', .sumRight h', ha'⟩
  | pair _ _ hdisj ihl ihr =>
    obtain ⟨ρ_m, hl, hal⟩ := ihl (projectExpr_hasVar_false_mb (progVar_ne_tmpVar x) he 0).2.2.1 hag
    obtain ⟨ρ_o, hr, har⟩ := ihr (projectExpr_hasVar_false_mb (progVar_ne_tmpVar x) he 0).2.2.2 hal
    exact ⟨ρ_o, .pair hl hr hdisj, har⟩

private theorem MergeAbsEnv.agreeExceptPV {A₀ A₁ A : RegionAbs} {ρ₁ ρ_out₁ ρ₂ : HLLCEnv}
    {x : Var} {hv? : Option HLLC.Val} (hag : AgreeExceptPV x hv? ρ₁ ρ₂)
    (hm : MergeAbsEnv A₀ A₁ A ρ₁ ρ_out₁) :
    ∃ ρ_out₂, MergeAbsEnv A₀ A₁ A ρ₂ ρ_out₂ ∧ AgreeExceptPV x hv? ρ_out₁ ρ_out₂ := by
  cases hm with
  | mk hmg =>
    refine ⟨_, .mk hmg, ?_⟩
    unfold applyMergeAbsHLLC; dsimp only
    rw [hag.substMany_eq (mergeAbsBody_hasVar_false_mb A₀ A₁ A (progVar_ne_tmpVar x) (progVar_ne_backVar x))]
    exact ((hag.erase_ne (progVar_ne_backVar x _).symm).erase_ne (progVar_ne_backVar x _).symm).set_ne
      (progVar_ne_backVar x _).symm _

/-! #### Direct `mutBorrow` commutation: finishing lemmas -/

/-- Rename the common fresh loan `ℓ` of a mut-borrow on the right to `ℓ_r` via `substLoan`. -/
private theorem valStateRelEnv_mutBorrow_rename
    {S_b : EnvState} {Ω''_b Ω'_b : State} {p : Place} {h : Hole} {v_b : Val} {ℓ ℓ_r : Loan} {τ : Ty}
    (hS_b : S_b.WF)
    (hres_b : ResolvePlace S_b.Ω .mut p h)
    (hlook_b : S_b.lookup h = some v_b)
    (hvalid_b : v_b.canTakeMutBor = Bool.true)
    (hfresh_b : S_b.FreshLoan ℓ)
    (hfresh_r : S_b.FreshLoan ℓ_r)
    (hne : ℓ_r ≠ ℓ)
    (hupd'' : S_b.Ω.update h (.loanMut ℓ τ) = some Ω''_b)
    (hupd' : S_b.Ω.update h (.loanMut ℓ_r τ) = some Ω'_b)
    (hsz_b : v_b.sizeof = τ.sizeof)
    (hty_b : EqUpToRegions v_b.ty τ) :
    ValStateRelEnv (.borrowMut ℓ v_b) (S_b.stepTo Ω''_b S_b.ρ) (.borrowMut ℓ_r v_b) (S_b.stepTo Ω'_b S_b.ρ) := by
  intro x hv₁? hv₂? hx₁ _ hev₁ hev₂
  obtain ⟨hroot, hnotAbs, hnotShr, _, _⟩ := hres_b.root_and_flags_of_ne_imm (by decide)
  have hS'' : (S_b.stepTo Ω''_b S_b.ρ).WF :=
    (EvalRvalEnv.mutBorrow (m := .llbcPlus) hres_b hlook_b hvalid_b hfresh_b hupd'' hsz_b hty_b).preserves_wf hS_b
  have hupd_mid : Ω''_b.update h (.loanMut ℓ_r τ) = some Ω'_b := (State.update_idem hupd'' _).trans hupd'
  have hlook_mid : Ω''_b.lookup h = some (.loanMut ℓ τ) := State.lookup_of_update hupd''
  have hfind : ∀ ℓ', Ω'_b.findSharedLoanVal? ℓ' = Ω''_b.findSharedLoanVal? ℓ' := fun ℓ' =>
    update_preserves_findSharedLoanVal?_of_find_eq hS''.wf_Ω.allUniqueAbs hS''.uniqueLoanShr hnotShr
      hlook_mid hupd_mid (Nat.le_refl _) rfl
  have hev₂' : EvalVal Ω''_b S_b.ρ (.borrowMut ℓ v_b) hv₂? := by
    dsimp only [EnvState.stepTo] at hev₂
    cases hev₂ with
    | borrowMut _ hev => exact .borrowMut ℓ (hev.congr_findSharedLoanVal?_eq (fun ℓ' => (hfind ℓ').symm))
  have heq : hv₁? = hv₂? := EvalVal.det hev₁ hev₂'
  subst heq
  have hx_b : S_b.Ω (.var x) = none := (State.update_eq_none_iff hlook_b hupd'' (.var x)).mp hx₁
  have hne_hx : h.root ≠ .id (.var x) := State.root_ne_id_of_lookup_of_eq_none hlook_b hx_b
  have hne_xp : x ≠ p.rootVar := fun heq => hne_hx (by rw [hroot, heq])
  have hy : (S_b.Ω.set (.var x) v_b) (.var x) = some v_b := State.set_self _ _ _
  have hd : (S_b.Ω.set (.var x) v_b).lookup h = some v_b := by
    rw [State.lookup_set_ne_root _ _ hne_hx]; exact hlook_b
  have hupd_set : (S_b.Ω.set (.var x) v_b).update h (.loanMut ℓ τ) = some (Ω''_b.set (.var x) v_b) := by
    rw [State.update_set_ne_root _ _ _ hne_hx, hupd'']; rfl
  have hupd_set' : (S_b.Ω.set (.var x) v_b).update h (.loanMut ℓ_r τ) = some (Ω'_b.set (.var x) v_b) := by
    rw [State.update_set_ne_root _ _ _ hne_hx, hupd']; rfl
  have hwrap : (S_b.Ω.set (.var x) v_b).wrapBorrowMutHole x h ℓ τ = Ω''_b.set (.var x) (.borrowMut ℓ v_b) := by
    rw [State.wrapBorrowMutHole_eq_of_update hroot hy hupd_set, State.set_set_self]
  have hwrap' : (S_b.Ω.set (.var x) v_b).wrapBorrowMutHole x h ℓ_r τ = Ω'_b.set (.var x) (.borrowMut ℓ_r v_b) := by
    rw [State.wrapBorrowMutHole_eq_of_update hroot hy hupd_set', State.set_set_self]
  have hfresh_set : (S_b.Ω.set (.var x) v_b).FreshLoan ℓ :=
    State.FreshLoan.set_of_false hfresh_b (.var x) (hfresh_b.containsLoan_false_of_lookup hlook_b)
  have hfresh_r_set : (S_b.Ω.set (.var x) v_b).FreshLoan ℓ_r :=
    State.FreshLoan.set_of_false hfresh_r (.var x) (hfresh_r.containsLoan_false_of_lookup hlook_b)
  have hsub := State.substLoan_wrapBorrowMutHole_self_of_freshLoan x hroot hfresh_set ℓ_r τ
  have hfresh_wrap : ((S_b.Ω.set (.var x) v_b).wrapBorrowMutHole x h ℓ τ).FreshLoan ℓ_r :=
    hfresh_r_set.wrapBorrowMutHole_ne hne x hroot τ
  have hvalid_wrap : ((S_b.Ω.set (.var x) v_b).wrapBorrowMutHole x h ℓ τ).ValidSubstLoan ℓ :=
    State.ValidSubstLoan.wrapBorrowMutHole_self_of_freshLoan hne_xp hroot hy hd hfresh_set
  have hstep := StateRelEnv.substLoan
    (S_l := { Ω := (S_b.Ω.set (.var x) v_b).wrapBorrowMutHole x h ℓ τ, ρ := S_b.ρ.setOpt (progVar x) hv₁? })
    (ℓ_new := ℓ_r) (ℓ_old := ℓ) hfresh_wrap hvalid_wrap
  dsimp only [EnvState.stepTo] at hstep ⊢
  rw [hsub, hwrap, hwrap'] at hstep
  exact hstep

/-- Pick a common fresh loan `ℓ` (above `bound`), replay the mut-borrow on both sides with it, and
    rename it to `ℓ_r` on the right. -/
private theorem finish_mutBorrow
    {S_a S_b : EnvState} {Ω'_b : State} {p : Place} {h : Hole} {v_a v_b : Val} {ℓ_r : Loan} {τ : Ty}
    (hS_b : S_b.WF)
    (hres_b : ResolvePlace S_b.Ω .mut p h)
    (hlook_a : S_a.lookup h = some v_a)
    (hlook_b : S_b.lookup h = some v_b)
    (hvalid_b : v_b.canTakeMutBor = Bool.true)
    (hfresh_r : S_b.FreshLoan ℓ_r)
    (hupd_b : S_b.Ω.update h (.loanMut ℓ_r τ) = some Ω'_b)
    (hsz_b : v_b.sizeof = τ.sizeof)
    (hty_b : EqUpToRegions v_b.ty τ)
    (bound : Nat)
    (hstep : ∀ ℓ, S_a.FreshLoan ℓ → S_b.FreshLoan ℓ → bound ≤ ℓ →
      ∀ Ω'_a Ω''_b, S_a.Ω.update h (.loanMut ℓ τ) = some Ω'_a → S_b.Ω.update h (.loanMut ℓ τ) = some Ω''_b →
      ValStateRelEnv (.borrowMut ℓ v_a) (S_a.stepTo Ω'_a S_a.ρ) (.borrowMut ℓ v_b) (S_b.stepTo Ω''_b S_b.ρ)) :
    ∃ ℓ_l Ω'_a,
      S_a.FreshLoan ℓ_l ∧
      S_a.Ω.update h (.loanMut ℓ_l τ) = some Ω'_a ∧
      ValStateRelEnv (.borrowMut ℓ_l v_a) (S_a.stepTo Ω'_a S_a.ρ) (.borrowMut ℓ_r v_b) (S_b.stepTo Ω'_b S_b.ρ) := by
  let ℓ : Nat := max (S_a.Ω.maxLoan + 1) (max (S_b.Ω.maxLoan + 1) (max (ℓ_r + 1) bound))
  have hmax₁ : S_a.Ω.maxLoan < ℓ := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
  have hmax_r1 : max (S_b.Ω.maxLoan + 1) (max (ℓ_r + 1) bound) ≤ ℓ := Nat.le_max_right _ _
  have hmax₂ : S_b.Ω.maxLoan < ℓ :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_max_left _ _) hmax_r1)
  have hmax_r2 : max (ℓ_r + 1) bound ≤ ℓ := Nat.le_trans (Nat.le_max_right _ _) hmax_r1
  have hfresh_a : S_a.FreshLoan ℓ := State.freshLoan_of_maxLoan_lt hmax₁
  have hfresh_b : S_b.FreshLoan ℓ := State.freshLoan_of_maxLoan_lt hmax₂
  have hne_rl : ℓ_r ≠ ℓ :=
    Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_max_left _ _) hmax_r2))
  have hbound : bound ≤ ℓ := Nat.le_trans (Nat.le_max_right _ _) hmax_r2
  have hnotAbs : h.insideAbs = Bool.false := hres_b.insideAbs_false_of_ne_imm (by decide)
  obtain ⟨Ω'_a, hupd_a, _⟩ := State.update_lookup_self_of_not_insideAbs hnotAbs hlook_a (.loanMut ℓ τ)
  obtain ⟨Ω''_b, hupd''_b, _⟩ := State.update_lookup_self_of_not_insideAbs hnotAbs hlook_b (.loanMut ℓ τ)
  have hval := hstep ℓ hfresh_a hfresh_b hbound Ω'_a Ω''_b hupd_a hupd''_b
  have hrename := valStateRelEnv_mutBorrow_rename hS_b hres_b hlook_b hvalid_b hfresh_b hfresh_r hne_rl
    hupd''_b hupd_b hsz_b hty_b
  obtain ⟨_, hv_mid, hev_mid⟩ :=
    (EvalRvalEnv.mutBorrow (m := .llbcPlus) hres_b hlook_b hvalid_b hfresh_b hupd''_b hsz_b hty_b).evalVal_some hS_b
  exact ⟨ℓ, Ω'_a, hfresh_a, hupd_a, hval.trans hrename ⟨some hv_mid, hev_mid⟩⟩

/-- Well-formedness of the state obtained by mut-borrowing `h` into a fresh variable `x`. -/
private theorem mutBorrow_set_wf {S : EnvState} {Ω' : State} {p : Place} {h : Hole} {v : Val}
    {ℓ : Loan} {τ : Ty} {x : Var} {hv? : Option HLLC.Val}
    (hS : S.WF) (hres : ResolvePlace S.Ω .mut p h) (hlook : S.lookup h = some v)
    (hvalid : v.canTakeMutBor = Bool.true) (hfresh : S.FreshLoan ℓ)
    (hupd : S.Ω.update h (.loanMut ℓ τ) = some Ω') (hsize : v.sizeof = τ.sizeof)
    (hty : EqUpToRegions v.ty τ)
    (hx : Ω' (.var x) = none)
    (hev : EvalVal Ω' S.ρ (.borrowMut ℓ v) hv?) :
    (∃ hv, hv? = some hv) ∧
    ({ Ω := Ω'.set (.var x) (.borrowMut ℓ v), ρ := S.ρ.setOpt (progVar x) hv? } : EnvState).WF := by
  have hrv := EvalRvalEnv.mutBorrow (m := .llbcPlus) hres hlook hvalid hfresh hupd hsize hty
  have hS₁ : (S.stepTo Ω' S.ρ).WF := hrv.preserves_wf hS
  obtain ⟨_, hv₀, hev₀⟩ := hrv.evalVal_some hS
  have hhv : hv? = some hv₀ := EvalVal.det hev hev₀
  subst hhv
  refine ⟨⟨hv₀, rfl⟩, ?_⟩
  have hno_shr := hrv.toEvalRval.no_loanShr_and_clean
  have hf_eq : ∀ ℓ', (Ω'.set (.var x) (.borrowMut ℓ v)).findSharedLoanVal? ℓ' = Ω'.findSharedLoanVal? ℓ' :=
    fun ℓ' => State.findSharedLoanVal?_eq_of_set_no_loanShr (hS₁.uniqueLoanShr ℓ')
      (fun _ hw => by cases hx.symm.trans hw) (hno_shr.1 ℓ')
  refine ⟨{ sym_bound := fun σ hnot => ?_, abs_bound := fun A hA => ?_,
            no_tmp := HLLCEnv.noTmpVars_setOpt hS₁.toRhoWF.no_tmp (progVar_ne_tmpVar x) (some hv₀) },
    (EvalRval.preserves_wf hS.wf_Ω hrv.toEvalRval).2 (.var x) hx,
    fun ℓ' => (hS₁.uniqueLoanShr ℓ').of_set_zero_general (.var x)
      (Val.countLoanShr_eq_zero_of_containsLoanShr_false (hno_shr.1 ℓ')),
    hS₁.loanShrClean.of_set_zero_general (.var x) hno_shr.2.1,
    EnvState.ValCoherent.set_ident hS₁.val_coherent (fun ℓ' _ => hf_eq ℓ') fun _ =>
      ⟨hv₀, rfl, EvalValWithPrev.of_evalVal_some (hev₀.congr_findSharedLoanVal?_eq hf_eq) (some hv₀)⟩⟩
  · dsimp only at hnot ⊢
    rw [HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar x σ).symm]
    rcases EnvState.containsSym_set (Classical.not_not.mp hnot) with hv_c | hΩ₁
    · exact (hrv.preserves_rhoWF_and_sym_bound hS.toRhoWF).2 σ hv_c
    · exact hS₁.toRhoWF.sym_bound σ fun hf => hf hΩ₁
  · dsimp only at hA ⊢
    rw [HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_backVar x A.absId).symm]
    exact hS₁.toRhoWF.abs_bound A hA

/-- `EvalValWithPrev` on a value without dead leaves is plain `EvalVal`. -/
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

/-- Close a replayed square `L ≤ R''` into `L ≤ R` when `R''` and `R` share their `State` and their
    environments agree pointwise after setting `progVar x` on the right. -/
private theorem finish_replay {L R'' : EnvState} {Ω_R : State} {ρ_b : HLLCEnv} {x : Var}
    {ℓ : Loan} {v_b : Val} {hv_a? hv_b? : Option HLLC.Val}
    (hL : L.WF) (hsq : StateRelEnv L R'')
    (hΩ : R''.Ω = Ω_R)
    (hxR : Ω_R (.var x) = some (.borrowMut ℓ v_b))
    (hvalid : v_b.canTakeMutBor = Bool.true)
    (hag : ∀ z, R''.ρ.lookup? z = (ρ_b.setOpt (progVar x) hv_a?).lookup? z)
    (hev_b : EvalVal Ω_R (ρ_b.setOpt (progVar x) hv_b?) (.borrowMut ℓ v_b) hv_b?) :
    StateRelEnv L { Ω := Ω_R, ρ := ρ_b.setOpt (progVar x) hv_b? } := by
  have hR'' : R''.WF := hsq.preserves_wf hL
  have hxR'' : R''.Ω (.var x) = some (.borrowMut ℓ v_b) := hΩ ▸ hxR
  obtain ⟨H, hH, hevp⟩ := hR''.val_coherent (.var x) _ hxR'' (by simp [Val.isBot])
  have hno : (Val.borrowMut ℓ v_b).hasNoBotLoanMutIgnored = Bool.true := by
    simpa [Val.hasNoBotLoanMutIgnored] using
      Val.hasNoBotLoanMutIgnored_of_canTakeImmBor (Val.canTakeImmBor_of_canTakeMutBor hvalid)
  have hev'' : EvalVal Ω_R (ρ_b.setOpt (progVar x) hv_b?) (.borrowMut ℓ v_b) (some H) := by
    rw [hΩ] at hevp
    refine (evalVal_of_evalValWithPrev_noBot hno hevp).congr_sym_all fun σ => ?_
    rw [hag (symVar σ), HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar x σ).symm,
      HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar x σ).symm]
  have hb : hv_b? = some H := EvalVal.det hev_b hev''
  subst hb
  have hρ : ∀ z, R''.ρ.lookup? z = (ρ_b.setOpt (progVar x) (some H)).lookup? z := by
    intro z
    by_cases hz : z = progVar x
    · subst hz
      have hH' : R''.ρ.lookup? (progVar x) = some H := hH
      rw [hH']; simp [HLLCEnv.setOpt, HLLCEnv.lookup?_set]
    · rw [hag z, HLLCEnv.lookup?_setOpt_of_ne _ hz, HLLCEnv.lookup?_setOpt_of_ne _ hz]
  exact hsq.trans (StateRelEnv.envEquiv_of_wf_lookup?_eq hR'' hΩ hρ)

private theorem AgreeExceptPV.lookup?_backVar {x : Var} {hv? : Option HLLC.Val} {ρ₁ ρ₂ : HLLCEnv}
    (h : AgreeExceptPV x hv? ρ₁ ρ₂) (a : AbsId) :
    ρ₂.lookup? (backVar a) = ρ₁.lookup? (backVar a) :=
  h.lookup?_ne (progVar_ne_backVar x a).symm

private theorem applyAbsPermHLLC_agreeExceptPV (A : RegionAbs) (vals' : List Val)
    {x : Var} {hv? : Option HLLC.Val} {ρ₁ ρ₂ : HLLCEnv}
    (hag : AgreeExceptPV x hv? ρ₁ ρ₂) :
    AgreeExceptPV x hv? (applyAbsPermHLLC A vals' ρ₁) (applyAbsPermHLLC A vals' ρ₂) := by
  unfold applyAbsPermHLLC; dsimp only
  have hb :
      (let A' : RegionAbs := { A with vals := vals' }
       let m' := A'.loansMutTyped.length; let n := A.borrowsMutTyped.length
       let inVars' := (List.range m').map (fun i => tmpVar (1 + i))
       let outVars := (List.range n).map (fun i => tmpVar (1 + m' + i))
       let inTable' := A'.loansMutTyped.zip inVars'; let outTable := A.borrowsMutTyped.zip outVars
       let callA := HLLC.Expr.app (.var (backVar A.absId))
         (mkTupleExpr (A.loansMutTyped.map (lookupLoanVarExpr inTable')))
       let tmpScratch := 1 + m' + n + 1
       letTuple inVars' (.var (tmpVar 0))
         (letTuple outVars callA (mkTupleExpr (A'.borrowsMutTyped.map (lookupLoanVarExpr outTable)))
           (tmpScratch + inVars'.length)) tmpScratch).hasVar (progVar x) = Bool.false := by
    dsimp only
    have hin := zip_tmpVars_ne_mb (progVar_ne_tmpVar x) ({ A with vals := vals' } : RegionAbs).loansMutTyped (1 + ·)
      ({ A with vals := vals' } : RegionAbs).loansMutTyped.length
    have hout := zip_tmpVars_ne_mb (progVar_ne_tmpVar x) A.borrowsMutTyped
      (1 + ({ A with vals := vals' } : RegionAbs).loansMutTyped.length + ·) A.borrowsMutTyped.length
    apply letTuple_hasVar_false_mb (progVar_ne_tmpVar x)
    · simp [HLLC.Expr.hasVar, beq_false_of_ne (progVar_ne_tmpVar x 0).symm]
    · apply letTuple_hasVar_false_mb (progVar_ne_tmpVar x)
      · simp only [HLLC.Expr.hasVar, beq_false_of_ne (progVar_ne_backVar x A.absId).symm, Bool.false_or]
        exact mkTupleExpr_hasVar_false_mb _ fun e he => by
          obtain ⟨k, _, hk⟩ := List.mem_map.mp he; rw [← hk]; exact lookupLoanVarExpr_hasVar_false_mb _ hin k
      · exact mkTupleExpr_hasVar_false_mb _ fun e he => by
          obtain ⟨k, _, hk⟩ := List.mem_map.mp he; rw [← hk]; exact lookupLoanVarExpr_hasVar_false_mb _ hout k
  rw [hag.substMany_eq hb]
  exact hag.set_ne (progVar_ne_backVar x A.absId).symm _

private theorem ValLiveAgree.of_evalValWithPrev₂_mb {Ω : State} {ρ₀ ρ₁ : HLLCEnv} {w : Val} {hv₀ hv₁ : HLLC.Val}
    (h₀ : EvalValWithPrev Ω ρ₀ w (some hv₀) (some hv₀))
    (h₁ : EvalValWithPrev Ω ρ₁ w (some hv₁) (some hv₁))
    (hwin : ∀ σ, w.containsSym σ = Bool.true → ¬ Ω.FreshSym σ)
    (hsym : ∀ σ, ¬ Ω.FreshSym σ → ρ₀.lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) :
    ValLiveAgree w hv₀ hv₁ := by
  induction w generalizing hv₀ hv₁ with
  | lit l =>
    generalize e₀ : (some hv₀ : Option HLLC.Val) = out₀ at h₀
    generalize e₁ : (some hv₁ : Option HLLC.Val) = out₁ at h₁
    cases h₀; cases h₁; cases e₀; cases e₁; exact .lit l _
  | sym σ τ =>
    generalize e₀ : (some hv₀ : Option HLLC.Val) = out₀ at h₀
    generalize e₁ : (some hv₁ : Option HLLC.Val) = out₁ at h₁
    cases h₀; cases h₁; rw [hsym σ (hwin σ (by simp [Val.containsSym])), ← e₁] at e₀; cases e₀; exact .sym σ τ _
  | pair v₀ v₁ ih₀ ih₁ =>
    generalize e₀ : (some hv₀ : Option HLLC.Val) = out₀ at h₀
    generalize e₁ : (some hv₁ : Option HLLC.Val) = out₁ at h₁
    cases h₀ with | @pair _ _ _ a₀? b₀? g₀₀ g₀₁ => cases h₁ with | @pair _ _ _ a₁? b₁? g₁₀ g₁₁ =>
      cases a₀? <;> cases b₀? <;> simp [pairHLLCOpt] at e₀
      cases a₁? <;> cases b₁? <;> simp [pairHLLCOpt] at e₁
      subst e₀; subst e₁
      exact .pair (ih₀ g₀₀ g₁₀ fun σ h => hwin σ (by simp [Val.containsSym, h]))
        (ih₁ g₀₁ g₁₁ fun σ h => hwin σ (by simp [Val.containsSym, h]))
  | left v τ ih =>
    generalize e₀ : (some hv₀ : Option HLLC.Val) = out₀ at h₀
    generalize e₁ : (some hv₁ : Option HLLC.Val) = out₁ at h₁
    cases h₀ with | @left _ _ _ a₀? g₀ => cases h₁ with | @left _ _ _ a₁? g₁ =>
      cases a₀? <;> simp at e₀; cases a₁? <;> simp at e₁; subst e₀; subst e₁
      exact .left τ (ih g₀ g₁ fun σ h => hwin σ (by simpa [Val.containsSym] using h))
  | right v τ ih =>
    generalize e₀ : (some hv₀ : Option HLLC.Val) = out₀ at h₀
    generalize e₁ : (some hv₁ : Option HLLC.Val) = out₁ at h₁
    cases h₀ with | @right _ _ _ a₀? g₀ => cases h₁ with | @right _ _ _ a₁? g₁ =>
      cases a₀? <;> simp at e₀; cases a₁? <;> simp at e₁; subst e₀; subst e₁
      exact .right τ (ih g₀ g₁ fun σ h => hwin σ (by simpa [Val.containsSym] using h))
  | borrowMut ℓ v ih =>
    cases h₀ with | borrowMut _ g₀ => cases h₁ with | borrowMut _ g₁ =>
      exact .borrowMut ℓ (ih g₀ g₁ fun σ h => hwin σ (by simpa [Val.containsSym] using h))
  | loanShr ℓ v ih =>
    cases h₀ with | loanShr _ g₀ => cases h₁ with | loanShr _ g₁ =>
      exact .loanShr ℓ (ih g₀ g₁ fun σ h => hwin σ (by simpa [Val.containsSym] using h))
  | borrowShr ℓ τ =>
    generalize e₀ : (some hv₀ : Option HLLC.Val) = out₀ at h₀
    generalize e₁ : (some hv₁ : Option HLLC.Val) = out₁ at h₁
    cases h₀ with | borrowShr _ _ hf₀ ev₀ => cases h₁ with | borrowShr _ _ hf₁ ev₁ =>
      rw [hf₀] at hf₁; cases hf₁
      have ev₀' := ev₀.congr_sym (fun _ h hf => hf (EnvState.containsSym_of_findSharedLoanVal? hf₀ h)) hsym
      rw [← e₀, ← e₁] at *; cases ev₀'.det ev₁; exact .borrowShr ℓ τ _
  | borrowRes ℓ τ =>
    generalize e₀ : (some hv₀ : Option HLLC.Val) = out₀ at h₀
    generalize e₁ : (some hv₁ : Option HLLC.Val) = out₁ at h₁
    cases h₀ with | borrowRes _ _ hf₀ ev₀ => cases h₁ with | borrowRes _ _ hf₁ ev₁ =>
      rw [hf₀] at hf₁; cases hf₁
      have ev₀' := ev₀.congr_sym (fun _ h hf => hf (EnvState.containsSym_of_findSharedLoanVal? hf₀ h)) hsym
      rw [← e₀, ← e₁] at *; cases ev₀'.det ev₁; exact .borrowRes ℓ τ _
  | bot τ => exact .bot τ hv₀ hv₁
  | loanMut ℓ τ => exact .loanMut ℓ τ hv₀ hv₁
  | ignored τ => exact .ignored τ hv₀ hv₁

private theorem StateRelEnv.of_wf_sym_abs_mb {S₀ S₁ : EnvState}
    (hΩ : S₀.Ω = S₁.Ω) (hwf₀ : S₀.WF) (hwf₁ : S₁.WF)
    (hsym : ∀ σ, ¬ S₀.Ω.FreshSym σ → S₀.ρ.lookup? (symVar σ) = S₁.ρ.lookup? (symVar σ))
    (habs : ∀ A ∈ S₀.Ω.abs, ∀ f₀ f₁,
      S₀.ρ.lookup? (backVar A.absId) = some f₀ →
      S₁.ρ.lookup? (backVar A.absId) = some f₁ →
      ClosureEquiv f₀ f₁) :
    StateRelEnv S₀ S₁ := by
  rcases S₀ with ⟨Ω, ρ₀⟩; rcases S₁ with ⟨Ω₁, ρ₁⟩
  dsimp only at hΩ; subst hΩ
  refine .envEquiv (fun σ hnot => ?_) (fun A hA => ?_) (fun id w hlook hnb => ?_) (fun idx => ?_)
  · obtain ⟨hv, h₀⟩ := hwf₀.sym_bound σ hnot
    exact ⟨hv, h₀, (hsym σ hnot).symm.trans h₀⟩
  · obtain ⟨x₀, b₀, h₀⟩ := hwf₀.abs_bound A hA
    obtain ⟨x₁, b₁, h₁⟩ := hwf₁.abs_bound A hA
    exact ⟨x₀, b₀, x₁, b₁, h₀, h₁, habs A hA _ _ h₀ h₁⟩
  · obtain ⟨hv₀, hl₀, hev₀⟩ := hwf₀.val_coherent id w hlook hnb
    obtain ⟨hv₁, hl₁, hev₁⟩ := hwf₁.val_coherent id w hlook hnb
    exact ⟨hv₀, hv₁, hl₀, hl₁, ValLiveAgree.of_evalValWithPrev₂_mb hev₀ hev₁
      (fun _ hc hf => hf (.inl ⟨id, w, hlook, hc⟩)) hsym⟩
  · exact (hwf₀.no_tmp idx).trans (hwf₁.no_tmp idx).symm

private def AgreeSymBack_mb (ρ_tgt ρ_res : HLLCEnv) : Prop :=
  (∀ σ, ρ_res.lookup? (symVar σ) = ρ_tgt.lookup? (symVar σ)) ∧
  (∀ a, ρ_res.lookup? (backVar a) = ρ_tgt.lookup? (backVar a))

private theorem AgreeExceptPV.toAgreeSymBack {x : Var} {hv? hv'? : Option HLLC.Val} {ρ₁ ρ₂ : HLLCEnv}
    (h : AgreeExceptPV x hv? ρ₁ ρ₂) :
    AgreeSymBack_mb (ρ₁.setOpt (progVar x) hv'?) ρ₂ :=
  ⟨fun σ => (h.lookup?_symVar σ).trans (HLLCEnv.lookup?_setOpt_of_ne ρ₁ (progVar_ne_symVar x σ).symm hv'?).symm,
   fun a => (h.lookup?_backVar a).trans (HLLCEnv.lookup?_setOpt_of_ne ρ₁ (progVar_ne_backVar x a).symm hv'?).symm⟩

private theorem StateRelEnv.close_sym_back_mb {S : EnvState} {Ω_b : State} {ρ_res ρ_tgt : HLLCEnv}
    (hrel : StateRelEnv S { Ω := Ω_b, ρ := ρ_res })
    (hwf_S : S.WF)
    (hwf_target : EnvState.WF { Ω := Ω_b, ρ := ρ_tgt })
    (hag : AgreeSymBack_mb ρ_tgt ρ_res) :
    StateRelEnv S { Ω := Ω_b, ρ := ρ_tgt } :=
  hrel.trans (StateRelEnv.of_wf_sym_abs_mb rfl (hrel.preserves_wf hwf_S) hwf_target
    (fun σ _ => hag.1 σ)
    (fun B _ f₀ f₁ hf₀ hf₁ => by
      dsimp only at hf₀ hf₁; rw [hag.2 B.absId, hf₁] at hf₀
      injection hf₀ with e; subst e; exact .refl _))

private theorem EvalVal.exists_any_ρ_mb {Ω₁ Ω₂ : State} {ρ₁ : HLLCEnv} {w : Val} {hv₁? : Option HLLC.Val}
    (hev : EvalVal Ω₁ ρ₁ w hv₁?)
    (hw_bor : ∀ ℓ, w.containsBorrowShrRes ℓ = Bool.true → Ω₂.containsBorrowShrRes ℓ)
    (hfind : ∀ ℓ, Ω₂.containsBorrowShrRes ℓ → Ω₂.findSharedLoanVal? ℓ = Ω₁.findSharedLoanVal? ℓ)
    (ρ₂ : HLLCEnv) :
    ∃ hv₂?, EvalVal Ω₂ ρ₂ w hv₂? := by
  induction hev with
  | lit l => exact ⟨_, .lit l⟩
  | sym σ τ => exact ⟨_, .sym σ τ⟩
  | pair _ _ ih₀ ih₁ =>
    obtain ⟨_, g₀⟩ := ih₀ fun ℓ h => hw_bor ℓ (by simp [Val.containsBorrowShrRes, h])
    obtain ⟨_, g₁⟩ := ih₁ fun ℓ h => hw_bor ℓ (by simp [Val.containsBorrowShrRes, h])
    exact ⟨_, .pair g₀ g₁⟩
  | left τ _ ih | right τ _ ih | borrowMut τ _ ih | loanShr τ _ ih =>
    obtain ⟨_, g⟩ := ih fun ℓ' h => hw_bor ℓ' (by simpa [Val.containsBorrowShrRes] using h)
    first | exact ⟨_, .left τ g⟩ | exact ⟨_, .right τ g⟩ | exact ⟨_, .borrowMut τ g⟩ | exact ⟨_, .loanShr τ g⟩
  | @borrowShr ℓ τ _ _ hf _ ih =>
    have hf₂ := (hfind ℓ (hw_bor ℓ (by simp [Val.containsBorrowShrRes]))).trans hf
    obtain ⟨_, g⟩ := ih fun _ h => containsBorrowShrRes_of_findSharedLoanVal? hf₂ h
    exact ⟨_, .borrowShr τ hf₂ g⟩
  | @borrowRes ℓ τ _ _ hf _ ih =>
    have hf₂ := (hfind ℓ (hw_bor ℓ (by simp [Val.containsBorrowShrRes]))).trans hf
    obtain ⟨_, g⟩ := ih fun _ h => containsBorrowShrRes_of_findSharedLoanVal? hf₂ h
    exact ⟨_, .borrowRes τ hf₂ g⟩
  | bot τ => exact ⟨_, .bot τ⟩
  | loanMut ℓ τ => exact .intro _ (.loanMut ℓ τ)
  | ignored τ => exact .intro _ (.ignored τ)

private theorem RefreshHoleRootEnv.exists_of_wf_find_mb {S : EnvState} {Ω₂ : State}
    (hS : S.WF) (hWF₂ : Ω₂.WF) (huniq₂ : Ω₂.UniqueLoanShr) (h : Hole) (ρ_in : HLLCEnv)
    (hfind : ∀ ℓ, Ω₂.containsBorrowShrRes ℓ → Ω₂.findSharedLoanVal? ℓ = S.Ω.findSharedLoanVal? ℓ) :
    ∃ ρ', RefreshHoleRootEnv Ω₂ h ρ_in ρ' := by
  cases hr : h.rootIdent? with
  | none => exact ⟨ρ_in, .noneRoot hr⟩
  | some id_r =>
    obtain ⟨ρ', href⟩ := RefreshIdentEnv.exists Ω₂ id_r ρ_in fun w hw _ =>
      EvalValWithPrev.exists ρ_in w _ fun ℓ hc => by
        have hb₂ : Ω₂.containsBorrowShrRes ℓ := .inl ⟨id_r, w, hw, hc⟩
        obtain ⟨z, hf₂⟩ := State.exists_findSharedLoanVal?_of_containsLoanShr (huniq₂ ℓ)
          (hWF₂.borrowShrResHasLoan ℓ hb₂)
        obtain ⟨_, hev₁⟩ := hS.evalVal_of_findSharedLoanVal? ((hfind ℓ hb₂).symm.trans hf₂)
        obtain ⟨hv₂?, hev₂⟩ := hev₁.exists_any_ρ_mb
          (fun _ h => containsBorrowShrRes_of_findSharedLoanVal? hf₂ h) hfind ρ_in
        exact ⟨z, hv₂?, hf₂, hev₂⟩
    exact ⟨ρ', .someRoot hr href⟩

private theorem EvalHoleOrVal.exists_of_wf_mb {S : EnvState} (hS : S.WF) (h : Hole) {v : Val}
    (hbor : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → S.Ω.containsBorrowShrRes ℓ) :
    ∃ hv?, EvalHoleOrVal S.Ω S.ρ h v hv? := by
  refine EvalHoleOrVal.exists S.ρ h v fun ℓ hc => ?_
  obtain ⟨w, hf⟩ := State.exists_findSharedLoanVal?_of_containsLoanShr (hS.uniqueLoanShr ℓ)
    (hS.wf_Ω.borrowShrResHasLoan ℓ (hbor ℓ hc))
  obtain ⟨hv, hev⟩ := hS.evalVal_of_findSharedLoanVal? hf
  exact ⟨w, some hv, some hv, hf, hev, EvalValDefault.of_evalVal_some hev⟩

private theorem AgreeSymBack_mb.refl (ρ : HLLCEnv) : AgreeSymBack_mb ρ ρ := ⟨fun _ => rfl, fun _ => rfl⟩

private theorem AgreeSymBack_mb.setOpt_ident {ρ₁ ρ₂ : HLLCEnv} (h : AgreeSymBack_mb ρ₁ ρ₂) (id : Ident)
    (hv₁? hv₂? : Option HLLC.Val) :
    AgreeSymBack_mb (ρ₁.setOpt (identToHLLC id) hv₁?) (ρ₂.setOpt (identToHLLC id) hv₂?) :=
  ⟨fun σ => by
    rw [HLLCEnv.lookup?_setOpt_of_ne _ (identToHLLC_ne_symVar id σ).symm,
      HLLCEnv.lookup?_setOpt_of_ne _ (identToHLLC_ne_symVar id σ).symm]; exact h.1 σ,
   fun a => by
    rw [HLLCEnv.lookup?_setOpt_of_ne _ (identToHLLC_ne_backVar id a).symm,
      HLLCEnv.lookup?_setOpt_of_ne _ (identToHLLC_ne_backVar id a).symm]; exact h.2 a⟩

private theorem AgreeSymBack_mb.setOpt_anonVar {ρ₁ ρ₂ : HLLCEnv} (h : AgreeSymBack_mb ρ₁ ρ₂) (u : Unnamed)
    (hv₁? hv₂? : Option HLLC.Val) :
    AgreeSymBack_mb (ρ₁.setOpt (anonVar u) hv₁?) (ρ₂.setOpt (anonVar u) hv₂?) :=
  h.setOpt_ident (.unnamed u) hv₁? hv₂?

private theorem AgreeSymBack_mb.setOpt_progVar_left {ρ₁ ρ₂ : HLLCEnv} (h : AgreeSymBack_mb ρ₁ ρ₂) (x : Var)
    (hv? : Option HLLC.Val) :
    AgreeSymBack_mb (ρ₁.setOpt (progVar x) hv?) ρ₂ :=
  ⟨fun σ => (h.1 σ).trans (HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar x σ).symm hv?).symm,
   fun a => (h.2 a).trans (HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_backVar x a).symm hv?).symm⟩

private theorem AgreeSymBack_mb.setOpt_progVar_right {ρ₁ ρ₂ : HLLCEnv} (h : AgreeSymBack_mb ρ₁ ρ₂) (x : Var)
    (hv? : Option HLLC.Val) :
    AgreeSymBack_mb ρ₁ (ρ₂.setOpt (progVar x) hv?) :=
  ⟨fun σ => (HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar x σ).symm hv?).trans (h.1 σ),
   fun a => (HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_backVar x a).symm hv?).trans (h.2 a)⟩

private theorem AgreeSymBack_mb.refresh_holeRoot {Ω₁ Ω₂ : State} {h₁ h₂ : Hole} {ρ₁ ρ'₁ ρ₂ ρ'₂ : HLLCEnv}
    (h : AgreeSymBack_mb ρ₁ ρ₂)
    (href₁ : RefreshHoleRootEnv Ω₁ h₁ ρ₁ ρ'₁) (href₂ : RefreshHoleRootEnv Ω₂ h₂ ρ₂ ρ'₂) :
    AgreeSymBack_mb ρ'₁ ρ'₂ :=
  ⟨fun σ => by rw [href₁.lookup?_symVar, href₂.lookup?_symVar]; exact h.1 σ,
   fun a => by rw [href₁.lookup?_backVar, href₂.lookup?_backVar]; exact h.2 a⟩

private theorem AgreeSymBack_mb.init_freshMutLoanRoot {ρ₁ ρ₂ : HLLCEnv} (h : AgreeSymBack_mb ρ₁ ρ₂)
    (h₀ : Hole) (w : Val) (τ : Ty) :
    AgreeSymBack_mb (initFreshMutLoanRootEnv h₀ w τ ρ₁) (initFreshMutLoanRootEnv h₀ w τ ρ₂) := by
  cases h₀ with
  | id id₀ =>
    simp only [initFreshMutLoanRootEnv]
    cases w.isBot
    · exact h
    · exact h.setOpt_ident id₀ (some _) (some _)
  | abs _ _ | step _ _ => exact h

private theorem Val.canTakeMutBor_of_lookup_mb {v w : Val} {vh : ValHole}
    (hv : v.canTakeMutBor = Bool.true) (hlook : v.lookup vh = some w) :
    w.canTakeMutBor = Bool.true := by
  induction vh generalizing w with
  | here => simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hv
  | step vh' δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals
      rename_i hmatch; cases hlook
      have hu := ih hmatch
      simp_all [Val.canTakeMutBor]

private theorem Hole.disjoint_of_canTakeMutBor_mb {Ω : State} {h₀ h : Hole} {w d : Val}
    (hnotShr : h.insideSharedValue = Bool.false)
    (hlook₀ : Ω.lookup h₀ = some w)
    (hlook_h : Ω.lookup h = some d)
    (hvalid : d.canTakeMutBor = Bool.true)
    (hw : (w.IsAtomic ∧ w.canTakeMutBor = Bool.false) ∨ ∃ ℓ u, w = .loanShr ℓ u) :
    h₀.Disjoint h := by
  have hw_false : w.canTakeMutBor = Bool.false := by
    rcases hw with ⟨_, hf⟩ | ⟨_, _, rfl⟩
    · exact hf
    · rfl
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rw [State.lookup_append hlook₀ vh] at hlook_h
    rcases hw with ⟨hatom, _⟩ | ⟨ℓ, u, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Val.lookup_eq_of_isAtomic hatom hlook_h
      rw [hvalid] at hw_false; cases hw_false
    · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · simp [Val.lookup] at hlook_h; subst hlook_h; simp [Val.canTakeMutBor] at hvalid
      · rw [Val.lookup_prepend] at hlook_h
        cases δ₀ <;> simp [Val.lookup] at hlook_h
        rw [Hole.append_prepend, Hole.insideSharedValue_step_loanShr_append] at hnotShr; contradiction
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rw [State.lookup_append hlook_h vh] at hlook₀
    rw [Val.canTakeMutBor_of_lookup_mb hvalid hlook₀] at hw_false; cases hw_false

private theorem Hole.disjoint_of_not_isPrefixOf_of_isAtomic_mb {Ω : State} {h₀ h : Hole} {w d : Val}
    (hlook₀ : Ω.lookup h₀ = some w) (hatom : w.IsAtomic)
    (hlook_h : Ω.lookup h = some d) (hnot : ¬ h.IsPrefixOf h₀) :
    h₀.Disjoint h := by
  refine ⟨fun hp => ?_, hnot⟩
  obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
  rw [State.lookup_append hlook₀ vh] at hlook_h
  obtain ⟨rfl, _⟩ := Val.lookup_eq_of_isAtomic hatom hlook_h
  exact hnot (Hole.isPrefixOf_iff_append.mpr ⟨.here, by simp [Hole.append]⟩)

private theorem mutBorrow_inside_comm {Ω_a Ω_b Ω'_a Ω'_b : State} {h h₀ : Hole}
    {u_a u_b w_old w_new : Val} {ℓ : Loan} {τ : Ty} {x : Var}
    (_hnotAbs : h.insideAbs = Bool.false)
    (hlook_a : Ω_a.lookup h = some u_a) (hupd_a : Ω_a.update h (.loanMut ℓ τ) = some Ω'_a)
    (hlook_b : Ω_b.lookup h = some u_b) (hupd_b : Ω_b.update h (.loanMut ℓ τ) = some Ω'_b)
    (hlook₀ : Ω_a.lookup h₀ = some w_old) (hupd₀ : Ω_a.update h₀ w_new = some Ω_b)
    (hp : h.IsPrefixOf h₀) :
    ∃ vh,
      h₀ = h.append vh ∧
      u_a.lookup vh = some w_old ∧
      u_a.update vh w_new = some u_b ∧
      Ω'_b = Ω'_a ∧
      (Ω'_a.set (.var x) (.borrowMut ℓ u_a)).lookup ((Hole.step (.id (.var x)) .borrowMut).append vh) = some w_old ∧
      (Ω'_a.set (.var x) (.borrowMut ℓ u_a)).update ((Hole.step (.id (.var x)) .borrowMut).append vh) w_new =
        some (Ω'_b.set (.var x) (.borrowMut ℓ u_b)) ∧
      ((Hole.step (.id (.var x)) .borrowMut).append vh).insideAbs = Bool.false := by
  obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
  have hu_look : u_a.lookup vh = some w_old := by rw [← State.lookup_append hlook_a vh, hlook₀]
  obtain ⟨u_a', hu_upd, _⟩ := Val.update_lookup_self u_a vh hu_look w_new
  have hupd_ab : Ω_a.update h u_a' = some Ω_b := by rw [← State.update_append hlook_a vh hu_upd, hupd₀]
  have hu_eq : u_a' = u_b := by
    have hl := State.lookup_of_update hupd_ab
    rw [hlook_b] at hl; injection hl.symm
  subst hu_eq
  have hΩ_eq : Ω'_a = Ω'_b := by
    have hi := ((State.update_idem hupd_ab (.loanMut ℓ τ)).trans hupd_a).symm.trans hupd_b
    injection hi
  rcases hΩ_eq with rfl
  have hstep : (Ω'_a.set (.var x) (.borrowMut ℓ u_a)).lookup (.step (.id (.var x)) .borrowMut) = some u_a := by
    simp [State.lookup]
  refine ⟨vh, rfl, hu_look, hu_upd, rfl,
    by rw [State.lookup_append hstep vh, hu_look],
    by rw [State.update_append hstep vh hu_upd]; simp [State.update, State.lookup, State.set_set_self],
    Hole.insideAbs_eq_false_of_root_id (i := .var x) (by rw [Hole.root_append]; rfl)⟩

private theorem mutBorrow_disjoint_comm {Ω_a Ω_b Ω'_a Ω'_b : State} {h h₀ : Hole}
    {u_a u_b w_old w_new : Val} {ℓ : Loan} {τ : Ty} {x : Var}
    (hx_a : Ω_a (.var x) = none)
    (hlook_a : Ω_a.lookup h = some u_a) (hupd_a : Ω_a.update h (.loanMut ℓ τ) = some Ω'_a)
    (hlook_b : Ω_b.lookup h = some u_b) (hupd_b : Ω_b.update h (.loanMut ℓ τ) = some Ω'_b)
    (hlook₀ : Ω_a.lookup h₀ = some w_old) (hupd₀ : Ω_a.update h₀ w_new = some Ω_b)
    (hdisj : h₀.Disjoint h) :
    u_a = u_b ∧
    h₀.root ≠ .id (.var x) ∧
    Ω'_a.update h₀ w_new = some Ω'_b ∧
    (Ω'_a.set (.var x) (.borrowMut ℓ u_a)).lookup h₀ = some w_old ∧
    (Ω'_a.set (.var x) (.borrowMut ℓ u_a)).update h₀ w_new = some (Ω'_b.set (.var x) (.borrowMut ℓ u_b)) := by
  have hne_x0 : h₀.root ≠ .id (.var x) := State.root_ne_id_of_lookup_of_eq_none hlook₀ hx_a
  have hu_eq : u_a = u_b := by
    have hl := State.lookup_of_update_disjoint hdisj hupd₀
    rw [hlook_b, hlook_a] at hl; injection hl.symm
  subst hu_eq
  obtain ⟨Ω_m, hupd_m, hupd_h'⟩ := State.update_comm_of_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a hupd₀
  rw [hupd_b] at hupd_h'; injection hupd_h' with heq; subst heq
  exact ⟨rfl, hne_x0, hupd_m,
    by rw [State.lookup_set_ne_root _ _ hne_x0, State.lookup_of_update_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a, hlook₀],
    by rw [State.update_set_ne_root _ _ _ hne_x0, hupd_m]; rfl⟩

private theorem finish_mutBorrow_step
    {S_a S_b : EnvState} {Ω'_b : State} {p : Place} {h : Hole} {v_a v_b : Val} {ℓ_r : Loan} {τ : Ty}
    (hstep_rel : StateRelEnv S_a S_b)
    (hS_a : S_a.WF)
    (hres_b : ResolvePlace S_b.Ω .mut p h)
    (hlook_a : S_a.lookup h = some v_a) (hlook_b : S_b.lookup h = some v_b)
    (hvalid_a : v_a.canTakeMutBor = Bool.true) (hvalid_b : v_b.canTakeMutBor = Bool.true)
    (hfresh_r : S_b.FreshLoan ℓ_r) (hupd_b : S_b.Ω.update h (.loanMut ℓ_r τ) = some Ω'_b)
    (hsz_a : v_a.sizeof = τ.sizeof) (hsz_b : v_b.sizeof = τ.sizeof)
    (hty_b : EqUpToRegions v_b.ty τ)
    (bound : Nat)
    (hmain :
      S_b.WF →
      h.root = .id (.var p.rootVar) → h.insideAbs = Bool.false → h.insideSharedValue = Bool.false →
      ∀ (ℓ : Loan), S_a.FreshLoan ℓ → S_b.FreshLoan ℓ → bound ≤ ℓ →
      ∀ (Ω'_a Ω''_b : State), S_a.Ω.update h (.loanMut ℓ τ) = some Ω'_a → S_b.Ω.update h (.loanMut ℓ τ) = some Ω''_b →
      ∀ (x : Var) (hv_a? hv_b? : Option HLLC.Val),
        S_a.Ω (.var x) = none → S_b.Ω (.var x) = none →
        h.root ≠ .id (.var x) → x ≠ p.rootVar →
        ({ Ω := Ω'_a.set (.var x) (.borrowMut ℓ v_a), ρ := S_a.ρ.setOpt (progVar x) hv_a? } : EnvState).WF →
        ({ Ω := Ω''_b.set (.var x) (.borrowMut ℓ v_b), ρ := S_b.ρ.setOpt (progVar x) hv_b? } : EnvState).WF →
        (S_a.Ω.set (.var x) v_a).wrapBorrowMutHole x h ℓ τ = Ω'_a.set (.var x) (.borrowMut ℓ v_a) →
        (S_b.Ω.set (.var x) v_b).wrapBorrowMutHole x h ℓ τ = Ω''_b.set (.var x) (.borrowMut ℓ v_b) →
        (∀ ℓ', (Ω'_a.set (.var x) (.borrowMut ℓ v_a)).findSharedLoanVal? ℓ' = S_a.Ω.findSharedLoanVal? ℓ') →
      ∃ ρ_res,
        StateRelEnv { Ω := Ω'_a.set (.var x) (.borrowMut ℓ v_a), ρ := S_a.ρ.setOpt (progVar x) hv_a? }
          { Ω := Ω''_b.set (.var x) (.borrowMut ℓ v_b), ρ := ρ_res } ∧
        AgreeSymBack_mb (S_b.ρ.setOpt (progVar x) hv_b?) ρ_res) :
    ∃ ℓ_l Ω'_a,
      S_a.FreshLoan ℓ_l ∧
      S_a.Ω.update h (.loanMut ℓ_l τ) = some Ω'_a ∧
      ValStateRelEnv (.borrowMut ℓ_l v_a) (S_a.stepTo Ω'_a S_a.ρ) (.borrowMut ℓ_r v_b) (S_b.stepTo Ω'_b S_b.ρ) := by
  have hk : (Cap.mut : Cap) ≠ .imm := by decide
  have hS_b : S_b.WF := hstep_rel.preserves_wf hS_a
  have hres_a : ResolvePlace S_a.Ω .mut p h := hres_b.of_stateRelEnv_ne_imm hstep_rel hk
  obtain ⟨hroot, hnotAbs, hnotShr, _, _⟩ := hres_b.root_and_flags_of_ne_imm hk
  obtain ⟨v_a', hlook_a', href_a⟩ := hstep_rel.lookup_refinesAtHole hroot hnotShr hlook_b
  rw [hlook_a] at hlook_a'; injection hlook_a' with hv_eq; subst hv_eq
  have hty_a : EqUpToRegions v_a.ty τ := href_a.eqUpToRegions.trans hty_b
  refine finish_mutBorrow hS_b hres_b hlook_a hlook_b hvalid_b hfresh_r hupd_b hsz_b hty_b bound
    fun ℓ hfresh_a hfresh_b hbound Ω'_a Ω''_b hupd_a hupd''_b x hv_a? hv_b? hx₁ hx₂ hev₁ hev₂ => ?_
  have hL_wf := (mutBorrow_set_wf hS_a hres_a hlook_a hvalid_a hfresh_a hupd_a hsz_a hty_a hx₁ hev₁).2
  have hR_wf := (mutBorrow_set_wf hS_b hres_b hlook_b hvalid_b hfresh_b hupd''_b hsz_b hty_b hx₂ hev₂).2
  have hx_a : S_a.Ω (.var x) = none := (State.update_eq_none_iff hlook_a hupd_a (.var x)).mp hx₁
  have hx_b : S_b.Ω (.var x) = none := (State.update_eq_none_iff hlook_b hupd''_b (.var x)).mp hx₂
  have hne_hx : h.root ≠ .id (.var x) := State.root_ne_id_of_lookup_of_eq_none hlook_a hx_a
  have hne_xp : x ≠ p.rootVar := fun heq => hne_hx (by rw [hroot, heq])
  have hwrap_a : (S_a.Ω.set (.var x) v_a).wrapBorrowMutHole x h ℓ τ = Ω'_a.set (.var x) (.borrowMut ℓ v_a) := by
    have hupd_s : (S_a.Ω.set (.var x) v_a).update h (.loanMut ℓ τ) = some (Ω'_a.set (.var x) v_a) := by
      rw [State.update_set_ne_root _ _ _ hne_hx, hupd_a]; rfl
    rw [State.wrapBorrowMutHole_eq_of_update hroot (State.set_self _ _ _) hupd_s, State.set_set_self]
  have hwrap_b : (S_b.Ω.set (.var x) v_b).wrapBorrowMutHole x h ℓ τ = Ω''_b.set (.var x) (.borrowMut ℓ v_b) := by
    have hupd_s : (S_b.Ω.set (.var x) v_b).update h (.loanMut ℓ τ) = some (Ω''_b.set (.var x) v_b) := by
      rw [State.update_set_ne_root _ _ _ hne_hx, hupd''_b]; rfl
    rw [State.wrapBorrowMutHole_eq_of_update hroot (State.set_self _ _ _) hupd_s, State.set_set_self]
  have hf_L : ∀ ℓ', (Ω'_a.set (.var x) (.borrowMut ℓ v_a)).findSharedLoanVal? ℓ' = S_a.Ω.findSharedLoanVal? ℓ' :=
    fun ℓ' => findSharedLoanVal?_hole_relocate hS_a.wf_Ω.allUniqueAbs hS_a.uniqueLoanShr hnotShr
      hlook_a hupd_a hx₁ rfl (Nat.le_refl _) rfl
  obtain ⟨ρ_res, hrel_L, hag_res⟩ :=
    hmain hS_b hroot hnotAbs hnotShr ℓ hfresh_a hfresh_b hbound Ω'_a Ω''_b hupd_a hupd''_b
      x hv_a? hv_b? hx_a hx_b hne_hx hne_xp hL_wf hR_wf hwrap_a hwrap_b hf_L
  exact hrel_L.close_sym_back_mb hL_wf hR_wf hag_res

private theorem RewriteBorrowShr.eq_none_mb {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) {id : Ident} (h₂ : Ω₂ id = none) : Ω₁ id = none := by
  induction hrew with
  | refl => exact h₂
  | step _ hlook hupd _ ih => exact ih ((State.update_eq_none_iff hlook hupd id).mp h₂)

private theorem RewriteBorrowShrList.eq_none_mb {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) {id : Ident} (h₂ : Ω₂ id = none) : Ω₁ id = none := by
  induction hrew with
  | nil => exact h₂
  | cons hs _ ih => exact hs.eq_none_mb (ih h₂)

private theorem RewriteBorrowShr.comm_mutBorrow {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ Ω'_1 Ω'_2 : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    {x : Var} {h : Hole} {u₁ u₂ : Val} {ℓ : Loan} {τ : Ty}
    (hnotAbs : h.insideAbs = Bool.false) (hnotShr : h.insideSharedValue = Bool.false)
    (hx₂ : Ω₂ (.var x) = none)
    (hd₁ : Ω₁.lookup h = some u₁) (hupd₁ : Ω₁.update h (.loanMut ℓ τ) = some Ω'_1)
    (hd₂ : Ω₂.lookup h = some u₂) (hupd₂ : Ω₂.update h (.loanMut ℓ τ) = some Ω'_2) :
    RewriteBorrowShr ℓ₀ ℓ₁ (Ω'_1.set (.var x) (.borrowMut ℓ u₁)) (Ω'_2.set (.var x) (.borrowMut ℓ u₂)) := by
  induction hrew generalizing u₂ Ω'_2 with
  | refl =>
    rw [hd₁] at hd₂; injection hd₂ with e; subst e
    rw [hupd₁] at hupd₂; injection hupd₂ with e; subst e; exact .refl _
  | @step Ω_b Ω_c h_b τ_b _ hlook_b hupd_b huniq ih =>
    have hx_b : Ω_b (.var x) = none := (State.update_eq_none_iff hlook_b hupd_b (.var x)).mp hx₂
    obtain ⟨u_b, hd_b, _⟩ := State.lookup_refinesAtHole_of_update hnotShr hlook_b hupd_b
      ⟨rfl, id, id, id, by nofun, by nofun, id, .refl _⟩ (Or.inl (Val.isAtomic_borrowShr ℓ₁)) hd₂
    obtain ⟨Ω'_b, hupd'_b, _⟩ := State.update_lookup_self_of_not_insideAbs hnotAbs hd_b (.loanMut ℓ τ)
    have hprev' := ih hx_b hd_b hupd'_b
    by_cases hp : h.IsPrefixOf h_b
    · obtain ⟨_, _, _, _, _, hlook', hupd', hna'⟩ :=
        mutBorrow_inside_comm hnotAbs hd_b hupd'_b hd₂ hupd₂ hlook_b hupd_b hp
      exact .step hprev' hlook' hupd' (Hole.uniqueAbsIn_of_insideAbs_false hna')
    · have hdisj := Hole.disjoint_of_not_isPrefixOf_of_isAtomic_mb hlook_b (Val.isAtomic_borrowShr ℓ₀) hd_b hp
      obtain ⟨_, _, _, hlook', hupd'⟩ := mutBorrow_disjoint_comm hx_b hd_b hupd'_b hd₂ hupd₂ hlook_b hupd_b hdisj
      have huniq' : h_b.UniqueAbsIn (Ω'_b.set (.var x) (.borrowMut ℓ u_b)) := by
        cases ha : h_b.absId? with
        | none => simp [Hole.UniqueAbsIn, ha]
        | some a =>
          simp only [Hole.UniqueAbsIn, State.UniqueAbsAt, ha] at huniq ⊢
          rw [State.set_abs, State.update_abs_eq_of_not_insideAbs hnotAbs hupd'_b]; exact huniq
      exact .step hprev' hlook' hupd' huniq'

private theorem RewriteBorrowShrRes.comm_mutBorrow {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ Ω'_1 Ω'_2 : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    {x : Var} {h : Hole} {u₁ u₂ : Val} {ℓ : Loan} {τ : Ty}
    (hnotAbs : h.insideAbs = Bool.false) (hnotShr : h.insideSharedValue = Bool.false)
    (hx₂ : Ω₂ (.var x) = none)
    (hd₁ : Ω₁.lookup h = some u₁) (hupd₁ : Ω₁.update h (.loanMut ℓ τ) = some Ω'_1)
    (hd₂ : Ω₂.lookup h = some u₂) (hupd₂ : Ω₂.update h (.loanMut ℓ τ) = some Ω'_2) :
    RewriteBorrowShrRes ℓ₀ ℓ₁ (Ω'_1.set (.var x) (.borrowMut ℓ u₁)) (Ω'_2.set (.var x) (.borrowMut ℓ u₂)) := by
  induction hrew generalizing u₂ Ω'_2 with
  | refl =>
    rw [hd₁] at hd₂; injection hd₂ with e; subst e
    rw [hupd₁] at hupd₂; injection hupd₂ with e; subst e; exact .refl _
  | @stepShr Ω_b Ω_c h_b τ_b _ hlook_b hupd_b huniq ih =>
    have hx_b : Ω_b (.var x) = none := (State.update_eq_none_iff hlook_b hupd_b (.var x)).mp hx₂
    obtain ⟨u_b, hd_b, _⟩ := State.lookup_refinesAtHole_of_update hnotShr hlook_b hupd_b
      ⟨rfl, id, id, id, by nofun, by nofun, id, .refl _⟩ (Or.inl (Val.isAtomic_borrowShr ℓ₁)) hd₂
    obtain ⟨Ω'_b, hupd'_b, _⟩ := State.update_lookup_self_of_not_insideAbs hnotAbs hd_b (.loanMut ℓ τ)
    have hprev' := ih hx_b hd_b hupd'_b
    by_cases hp : h.IsPrefixOf h_b
    · obtain ⟨_, _, _, _, _, hlook', hupd', hna'⟩ :=
        mutBorrow_inside_comm hnotAbs hd_b hupd'_b hd₂ hupd₂ hlook_b hupd_b hp
      exact .stepShr hprev' hlook' hupd' (Hole.uniqueAbsIn_of_insideAbs_false hna')
    · have hdisj := Hole.disjoint_of_not_isPrefixOf_of_isAtomic_mb hlook_b (Val.isAtomic_borrowShr ℓ₀) hd_b hp
      obtain ⟨_, _, _, hlook', hupd'⟩ := mutBorrow_disjoint_comm hx_b hd_b hupd'_b hd₂ hupd₂ hlook_b hupd_b hdisj
      have huniq' : h_b.UniqueAbsIn (Ω'_b.set (.var x) (.borrowMut ℓ u_b)) := by
        cases ha : h_b.absId? with
        | none => simp [Hole.UniqueAbsIn, ha]
        | some a =>
          simp only [Hole.UniqueAbsIn, State.UniqueAbsAt, ha] at huniq ⊢
          rw [State.set_abs, State.update_abs_eq_of_not_insideAbs hnotAbs hupd'_b]; exact huniq
      exact .stepShr hprev' hlook' hupd' huniq'
  | @stepRes Ω_b Ω_c h_b τ_b _ hlook_b hupd_b huniq ih =>
    have hx_b : Ω_b (.var x) = none := (State.update_eq_none_iff hlook_b hupd_b (.var x)).mp hx₂
    obtain ⟨u_b, hd_b, _⟩ := State.lookup_refinesAtHole_of_update hnotShr hlook_b hupd_b
      ⟨rfl, id, id, id, by nofun, by nofun, id, .refl _⟩ (Or.inl (Val.isAtomic_borrowRes ℓ₁)) hd₂
    obtain ⟨Ω'_b, hupd'_b, _⟩ := State.update_lookup_self_of_not_insideAbs hnotAbs hd_b (.loanMut ℓ τ)
    have hprev' := ih hx_b hd_b hupd'_b
    by_cases hp : h.IsPrefixOf h_b
    · obtain ⟨_, _, _, _, _, hlook', hupd', hna'⟩ :=
        mutBorrow_inside_comm hnotAbs hd_b hupd'_b hd₂ hupd₂ hlook_b hupd_b hp
      exact .stepRes hprev' hlook' hupd' (Hole.uniqueAbsIn_of_insideAbs_false hna')
    · have hdisj := Hole.disjoint_of_not_isPrefixOf_of_isAtomic_mb hlook_b (Val.isAtomic_borrowRes ℓ₀) hd_b hp
      obtain ⟨_, _, _, hlook', hupd'⟩ := mutBorrow_disjoint_comm hx_b hd_b hupd'_b hd₂ hupd₂ hlook_b hupd_b hdisj
      have huniq' : h_b.UniqueAbsIn (Ω'_b.set (.var x) (.borrowMut ℓ u_b)) := by
        cases ha : h_b.absId? with
        | none => simp [Hole.UniqueAbsIn, ha]
        | some a =>
          simp only [Hole.UniqueAbsIn, State.UniqueAbsAt, ha] at huniq ⊢
          rw [State.set_abs, State.update_abs_eq_of_not_insideAbs hnotAbs hupd'_b]; exact huniq
      exact .stepRes hprev' hlook' hupd' huniq'

private theorem RewriteBorrowShrList.comm_mutBorrow {splits : List (Loan × Loan)} {Ω₁ Ω₂ Ω'_1 Ω'_2 : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂)
    {x : Var} {h : Hole} {u₁ u₂ : Val} {ℓ : Loan} {τ : Ty}
    (hnotAbs : h.insideAbs = Bool.false) (hnotShr : h.insideSharedValue = Bool.false)
    (hx₂ : Ω₂ (.var x) = none)
    (hd₁ : Ω₁.lookup h = some u₁) (hupd₁ : Ω₁.update h (.loanMut ℓ τ) = some Ω'_1)
    (hd₂ : Ω₂.lookup h = some u₂) (hupd₂ : Ω₂.update h (.loanMut ℓ τ) = some Ω'_2) :
    RewriteBorrowShrList splits (Ω'_1.set (.var x) (.borrowMut ℓ u₁)) (Ω'_2.set (.var x) (.borrowMut ℓ u₂)) := by
  induction hrew generalizing u₁ Ω'_1 u₂ Ω'_2 with
  | nil =>
    rw [hd₁] at hd₂; injection hd₂ with e; subst e
    rw [hupd₁] at hupd₂; injection hupd₂ with e; subst e; exact .nil _
  | @cons ℓ₀ ℓ₁ rest Ω_a Ω_b Ω_c hstep hrest ih =>
    have hx_b : Ω_b (.var x) = none := hrest.eq_none_mb hx₂
    obtain ⟨u_b, hd_b, _⟩ := State.lookup_refinesAtHole_of_rewriteBorrowShrList hnotShr hrest hd₂
    obtain ⟨Ω'_b, hupd'_b, _⟩ := State.update_lookup_self_of_not_insideAbs hnotAbs hd_b (.loanMut ℓ τ)
    exact .cons (hstep.comm_mutBorrow hnotAbs hnotShr hx_b hd₁ hupd₁ hd_b hupd'_b)
      (ih hx₂ hd_b hupd'_b hd₂ hupd₂)

private theorem State.containsBorrowShrRes_of_mutBorrow_mb
    {Ω Ω' : State} {x x_p : Var} {h : Hole} {d : Val} {ℓ ℓ' : Loan} {τ : Ty}
    (hne_xp : x ≠ x_p) (hroot : h.root = .id (.var x_p))
    (hx : Ω (.var x) = none) (hd : Ω.lookup h = some d)
    (hupd : Ω.update h (.loanMut ℓ τ) = some Ω')
    (hcon : Ω.containsBorrowShrRes ℓ') :
    (Ω'.set (.var x) (.borrowMut ℓ d)).containsBorrowShrRes ℓ' := by
  have hne_hx : h.root ≠ .id (.var x) := State.root_ne_id_of_lookup_of_eq_none hd hx
  have hne_id : Ident.var x_p ≠ .var x := fun e => hne_xp (Ident.var.inj e).symm
  obtain ⟨vh_p, v_xp, v_xp', _, hxp, hd_sub, hv_upd, hupd_s, hwrap_eq⟩ :=
    State.wrapBorrowMutHole_decomp hroot (State.set_self Ω (.var x) d)
      (by rw [State.lookup_set_ne_root _ _ hne_hx]; exact hd) ℓ τ
  rw [State.set_ne _ _ hne_id] at hxp
  have hupd_s' : (Ω.set (.var x) d).update h (.loanMut ℓ τ) = some (Ω'.set (.var x) d) := by
    rw [State.update_set_ne_root _ _ _ hne_hx, hupd]; rfl
  have hΩ'_eq : Ω'.set (.var x) (.borrowMut ℓ d) =
      (Ω.set (.var x_p) v_xp').set (.var x) (.borrowMut ℓ d) := by
    have hw := (State.wrapBorrowMutHole_eq_of_update hroot (State.set_self Ω (.var x) d) hupd_s').symm.trans hwrap_eq
    rw [State.set_set_self] at hw
    rw [hw, State.set_set_comm Ω d v_xp' hne_id.symm, State.set_set_self]
  rw [hΩ'_eq]
  rcases hcon with ⟨id', u, hid', hu⟩ | ⟨A, hA, hAbr⟩
  · by_cases hiy : id' = .var x
    · subst hiy; rw [hx] at hid'; cases hid'
    · by_cases hix : id' = .var x_p
      · subst hix; rw [hxp] at hid'; injection hid' with e; subst e
        have hsum := Val.treeSum_update_add (fBorShrRes ℓ') hd_sub hv_upd
        have hpos := (Val.containsBorrowShrRes_iff_treeSum_pos ℓ' v_xp).mp hu
        by_cases hpd : 1 ≤ d.treeSum (fBorShrRes ℓ')
        · exact .inl ⟨.var x, .borrowMut ℓ d, State.set_self _ _ _,
            (Val.containsBorrowShrRes_iff_treeSum_pos ℓ' d).mpr hpd⟩
        · have hp' : 1 ≤ v_xp'.treeSum (fBorShrRes ℓ') := by
            simp only [Val.treeSum, fBorShrRes] at hsum hpos hpd ⊢; omega
          exact .inl ⟨.var x_p, v_xp',
            by rw [State.set_ne _ _ hne_id, State.set_self],
            (Val.containsBorrowShrRes_iff_treeSum_pos ℓ' v_xp').mpr hp'⟩
      · exact .inl ⟨id', u, by rw [State.set_ne _ _ hiy, State.set_ne _ _ hix, hid'], hu⟩
  · exact .inr ⟨A, hA, hAbr⟩

private theorem State.ValidSubstLoan.mutBorrow_ne_mb
    {Ω : State} {x x_p : Var} {h : Hole} {d : Val} {ℓ ℓ_old : Loan} {τ : Ty}
    (hne_xp : x ≠ x_p) (hroot : h.root = .id (.var x_p))
    (hx : Ω (.var x) = none) (hd : Ω.lookup h = some d)
    (hne_loan : ℓ_old ≠ ℓ) (hvalid : Ω.ValidSubstLoan ℓ_old) :
    ((Ω.set (.var x) d).wrapBorrowMutHole x h ℓ τ).ValidSubstLoan ℓ_old := by
  have hne_hx : h.root ≠ .id (.var x) := State.root_ne_id_of_lookup_of_eq_none hd hx
  have hd_set : (Ω.set (.var x) d).lookup h = some d := by rw [State.lookup_set_ne_root _ _ hne_hx, hd]
  obtain ⟨vh_p, v_xp, v_xp', _, hxp_s, hd_sub, hv_upd, _, hwrap_eq⟩ :=
    State.wrapBorrowMutHole_decomp hroot (State.set_self Ω (.var x) d) hd_set ℓ τ
  have hne_id : Ident.var x_p ≠ .var x := fun e => hne_xp (Ident.var.inj e).symm
  have hxp : Ω (.var x_p) = some v_xp := by rwa [State.set_ne _ _ hne_id] at hxp_s
  have hwrap_eq' : (Ω.set (.var x) d).wrapBorrowMutHole x h ℓ τ =
      (Ω.set (.var x_p) v_xp').set (.var x) (.borrowMut ℓ d) := by
    rw [hwrap_eq, State.set_set_comm Ω d v_xp' hne_id.symm, State.set_set_self]
  have hbeq : (ℓ_old == ℓ) = Bool.false := beq_false_of_ne hne_loan
  have hsum_bm : v_xp.countBorrowMut ℓ_old =
      v_xp'.countBorrowMut ℓ_old + (Val.borrowMut ℓ d).countBorrowMut ℓ_old := by
    have hs := Val.treeSum_update_add (fBorMut ℓ_old) hd_sub hv_upd
    simp only [Val.treeSum_borMut_eq, Val.treeSum, fBorMut, Val.countBorrowMut, hbeq, Bool.false_eq_true, ↓reduceIte] at hs ⊢
    omega
  rcases hvalid with ⟨hlm, ⟨hcnt, hpair, habs, hcross⟩, hnls, hnbr⟩ | ⟨hls, hnlm, hnbm⟩
  · left
    have hset_nls : ¬ (Ω.set (.var x) d).containsLoanShr ℓ_old := fun hc => hnls <| by
      rcases hc with ⟨id', u, hi, hu⟩ | hA
      · by_cases hy : id' = .var x
        · subst hy; rw [State.set_self] at hi; injection hi with e; subst e
          exact State.containsLoanShr_of_lookup_not_insideAbs (Hole.insideAbs_eq_false_of_root_id hroot) hd hu
        · rw [State.set_ne _ _ hy] at hi; exact .inl ⟨id', u, hi, hu⟩
      · exact .inr hA
    have hset_nbr : ¬ (Ω.set (.var x) d).containsBorrowShrRes ℓ_old := fun hc => hnbr <| by
      rcases hc with ⟨id', u, hi, hu⟩ | hA
      · by_cases hy : id' = .var x
        · subst hy; rw [State.set_self] at hi; injection hi with e; subst e
          exact containsBorrowShrRes_of_lookup hd hu
        · rw [State.set_ne _ _ hy] at hi; exact .inl ⟨id', u, hi, hu⟩
      · exact .inr hA
    refine ⟨?_, ?_,
      State.not_containsLoanShr_wrapBorrowMutHole hset_nls x hroot ℓ τ,
      State.not_containsBorrowShrRes_wrapBorrowMutHole hset_nbr x hroot ℓ τ⟩
    · rw [hwrap_eq']
      rcases hlm with ⟨id', u, hid', hu⟩ | hA
      · by_cases hy : id' = .var x
        · subst hy; rw [hx] at hid'; cases hid'
        · by_cases hix : id' = .var x_p
          · subst hix; rw [hxp] at hid'; injection hid' with e; subst e
            have hs := Val.treeSum_update_add (fLoanMut ℓ_old) hd_sub hv_upd
            have hp := (Val.containsLoanMut_iff_treeSum_pos ℓ_old v_xp).mp hu
            by_cases hpd : 1 ≤ d.treeSum (fLoanMut ℓ_old)
            · exact .inl ⟨.var x, .borrowMut ℓ d, State.set_self _ _ _,
                by simp [Val.containsLoanMut, (Val.containsLoanMut_iff_treeSum_pos ℓ_old d).mpr hpd]⟩
            · have hp' : 1 ≤ v_xp'.treeSum (fLoanMut ℓ_old) := by
                simp only [Val.treeSum, fLoanMut, hbeq, Bool.false_eq_true, ↓reduceIte] at hs hp hpd ⊢; omega
              exact .inl ⟨.var x_p, v_xp', by rw [State.set_ne _ _ hne_id, State.set_self],
                (Val.containsLoanMut_iff_treeSum_pos ℓ_old v_xp').mpr hp'⟩
          · exact .inl ⟨id', u, by rw [State.set_ne _ _ hy, State.set_ne _ _ hix, hid'], hu⟩
      · exact .inr hA
    · rw [hwrap_eq']
      have hxp_le := hcnt (.var x_p) v_xp hxp
      refine ⟨fun id' u' hl' => ?_, fun id₁ id₂ u₁ u₂ hne₁₂ hl₁ hl₂ hb₁ => ?_, habs, ?_⟩
      · by_cases hy : id' = .var x
        · subst hy; rw [State.set_self] at hl'; injection hl' with e; subst e; omega
        · rw [State.set_ne _ _ hy] at hl'
          by_cases hix : id' = .var x_p
          · subst hix; rw [State.set_self] at hl'; injection hl' with e; subst e; omega
          · rw [State.set_ne _ _ hix] at hl'; exact hcnt id' u' hl'
      · have hxp_pos : ∀ id_a u_a,
            ((Ω.set (.var x_p) v_xp').set (.var x) (.borrowMut ℓ d)) id_a = some u_a →
            u_a.containsBorrowMut ℓ_old = Bool.true →
            (id_a = .var x ∨ id_a = .var x_p) → v_xp.containsBorrowMut ℓ_old = Bool.true := by
          intro id_a u_a hl_a hb_a hor
          have hp_a := Val.containsBorrowMut_iff_countBorrowMut_pos.mp hb_a
          apply Val.containsBorrowMut_iff_countBorrowMut_pos.mpr
          rcases hor with rfl | rfl
          · rw [State.set_self] at hl_a; injection hl_a with e; subst e; omega
          · rw [State.set_ne _ _ hne_id, State.set_self] at hl_a; injection hl_a with e; subst e; omega
        by_cases h₁ : id₁ = .var x ∨ id₁ = .var x_p
        · have hvxp_b := hxp_pos id₁ u₁ hl₁ hb₁ h₁
          by_cases h₂ : id₂ = .var x ∨ id₂ = .var x_p
          · apply Bool.eq_false_iff.mpr; intro hb₂
            have hp₁ := Val.containsBorrowMut_iff_countBorrowMut_pos.mp hb₁
            have hp₂ := Val.containsBorrowMut_iff_countBorrowMut_pos.mp hb₂
            rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
            · exact hne₁₂ rfl
            · rw [State.set_self] at hl₁; rw [State.set_ne _ _ hne_id, State.set_self] at hl₂
              injection hl₁ with e₁; injection hl₂ with e₂; subst e₁ e₂; omega
            · rw [State.set_ne _ _ hne_id, State.set_self] at hl₁; rw [State.set_self] at hl₂
              injection hl₁ with e₁; injection hl₂ with e₂; subst e₁ e₂; omega
            · exact hne₁₂ rfl
          · rw [State.set_ne _ _ (fun e => h₂ (.inl e)), State.set_ne _ _ (fun e => h₂ (.inr e))] at hl₂
            exact hpair (.var x_p) id₂ v_xp u₂ (fun e => h₂ (.inr e.symm)) hxp hl₂ hvxp_b
        · rw [State.set_ne _ _ (fun e => h₁ (.inl e)), State.set_ne _ _ (fun e => h₁ (.inr e))] at hl₁
          by_cases h₂ : id₂ = .var x ∨ id₂ = .var x_p
          · apply Bool.eq_false_iff.mpr; intro hb₂
            have hvxp_b := hxp_pos id₂ u₂ hl₂ hb₂ h₂
            have hf := hpair id₁ (.var x_p) u₁ v_xp (fun e => h₁ (.inr e)) hl₁ hxp hb₁
            rw [hvxp_b] at hf; cases hf
          · rw [State.set_ne _ _ (fun e => h₂ (.inl e)), State.set_ne _ _ (fun e => h₂ (.inr e))] at hl₂
            exact hpair id₁ id₂ u₁ u₂ hne₁₂ hl₁ hl₂ hb₁
      · rintro ⟨⟨id', u', hl', hb'⟩, habs_pos⟩
        by_cases h' : id' = .var x ∨ id' = .var x_p
        · have hp' := Val.containsBorrowMut_iff_countBorrowMut_pos.mp hb'
          have hvxp_b : v_xp.containsBorrowMut ℓ_old = Bool.true := by
            apply Val.containsBorrowMut_iff_countBorrowMut_pos.mpr
            rcases h' with rfl | rfl
            · rw [State.set_self] at hl'; injection hl' with e; subst e; omega
            · rw [State.set_ne _ _ hne_id, State.set_self] at hl'; injection hl' with e; subst e; omega
          exact hcross ⟨⟨.var x_p, v_xp, hxp, hvxp_b⟩, habs_pos⟩
        · rw [State.set_ne _ _ (fun e => h' (.inl e)), State.set_ne _ _ (fun e => h' (.inr e))] at hl'
          exact hcross ⟨⟨id', u', hl', hb'⟩, habs_pos⟩
  · right
    have hset_nlm : ¬ (Ω.set (.var x) d).containsLoanMut ℓ_old := fun hc => hnlm <| by
      rcases hc with ⟨id', u, hi, hu⟩ | hA
      · by_cases hy : id' = .var x
        · subst hy; rw [State.set_self] at hi; injection hi with e; subst e
          exact State.containsLoanMut_of_lookup_not_insideAbs (Hole.insideAbs_eq_false_of_root_id hroot) hd hu
        · rw [State.set_ne _ _ hy] at hi; exact .inl ⟨id', u, hi, hu⟩
      · exact .inr hA
    have hset_nbm : ¬ (Ω.set (.var x) d).containsBorrowMut ℓ_old := fun hc => hnbm <| by
      rcases hc with ⟨id', u, hi, hu⟩ | hA
      · by_cases hy : id' = .var x
        · subst hy; rw [State.set_self] at hi; injection hi with e; subst e
          exact State.containsBorrowMut_of_lookup_not_insideAbs (Hole.insideAbs_eq_false_of_root_id hroot) hd hu
        · rw [State.set_ne _ _ hy] at hi; exact .inl ⟨id', u, hi, hu⟩
      · exact .inr hA
    refine ⟨?_,
      State.not_containsLoanMut_wrapBorrowMutHole_ne hset_nlm hne_loan x hroot τ,
      State.not_containsBorrowMut_wrapBorrowMutHole_ne hset_nbm hne_loan x hroot τ⟩
    rw [hwrap_eq']
    rcases hls with ⟨id', u, hid', hu⟩ | hA
    · by_cases hy : id' = .var x
      · subst hy; rw [hx] at hid'; cases hid'
      · by_cases hix : id' = .var x_p
        · subst hix; rw [hxp] at hid'; injection hid' with e; subst e
          have hs := Val.treeSum_update_add (fLoanShr ℓ_old) hd_sub hv_upd
          have hp := (Val.containsLoanShr_iff_treeSum_pos ℓ_old v_xp).mp hu
          by_cases hpd : 1 ≤ d.treeSum (fLoanShr ℓ_old)
          · exact .inl ⟨.var x, .borrowMut ℓ d, State.set_self _ _ _,
              by simp [Val.containsLoanShr, (Val.containsLoanShr_iff_treeSum_pos ℓ_old d).mpr hpd]⟩
          · have hp' : 1 ≤ v_xp'.treeSum (fLoanShr ℓ_old) := by
              simp only [Val.treeSum, fLoanShr] at hs hp hpd ⊢; omega
            exact .inl ⟨.var x_p, v_xp', by rw [State.set_ne _ _ hne_id, State.set_self],
              (Val.containsLoanShr_iff_treeSum_pos ℓ_old v_xp').mpr hp'⟩
        · exact .inl ⟨id', u, by rw [State.set_ne _ _ hy, State.set_ne _ _ hix, hid'], hu⟩
    · exact .inr hA

private theorem State.FreshSym.set_lookup_mb {Ω : State} {h : Hole} {v : Val} {σ : SymId}
    (hfresh : Ω.FreshSym σ) (hlook : Ω.lookup h = some v) (x : Var) :
    (Ω.set (.var x) v).FreshSym σ := fun hc => hfresh <| by
  rcases hc with ⟨id', w, hi, hw⟩ | hB
  · by_cases hy : id' = .var x
    · subst hy; rw [State.set_self] at hi; injection hi with e; subst e
      exact EnvState.containsSym_of_lookup hlook hw
    · rw [State.set_ne _ _ hy] at hi; exact .inl ⟨id', w, hi, hw⟩
  · exact .inr hB

private theorem reborrowShared_uniqInner_mb
    {Ω_a Ω'_a : State} {x x_p : Var} {h h_loan : Hole} {v_l u : Val} {ℓ₀ ℓ : Loan} {τ : Ty}
    (hroot : h.root = .id (.var x_p)) (hnotAbs : h.insideAbs = Bool.false)
    (hx_a : Ω_a (.var x) = none) (hlook_l : Ω_a.lookup h = some v_l)
    (hupd_a : Ω_a.update h (.loanMut ℓ τ) = some Ω'_a)
    (hlook : Ω_a.lookup h_loan = some (.loanShr ℓ₀ u)) (hdisj : h_loan.Disjoint h)
    (hu_max : u.maxLoan < ℓ)
    (huniqInner : ∀ Ω_c, Ω_a.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ u.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ') :
    ∀ Ω_c', (Ω'_a.set (.var x) (.borrowMut ℓ v_l)).update h_loan (.lit .unit) = some Ω_c' →
      ∀ ℓ' ∈ u.allLoansShr, ¬ Ω_c'.containsLoanShr ℓ' ∧ ¬ Ω_c'.containsLoanMut ℓ' ∧ ¬ Ω_c'.containsBorrowMut ℓ' := by
  intro Ω_c' hupd_c' ℓ' hmem'
  obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
  have hd_c : Ω_c.lookup h = some v_l := by rw [State.lookup_of_update_disjoint hdisj hupd_c, hlook_l]
  obtain ⟨Ω'_c, hupd'_c, _⟩ := State.update_lookup_self_of_not_insideAbs hnotAbs hd_c (.loanMut ℓ τ)
  obtain ⟨_, _, _, _, hupd_mc⟩ := mutBorrow_disjoint_comm hx_a hlook_l hupd_a hd_c hupd'_c hlook hupd_c hdisj
  rw [hupd_mc] at hupd_c'; injection hupd_c' with heq; subst heq
  have hne_hx : h.root ≠ .id (.var x) := State.root_ne_id_of_lookup_of_eq_none hlook_l hx_a
  have hwrap_c : (Ω_c.set (.var x) v_l).wrapBorrowMutHole x h ℓ τ = Ω'_c.set (.var x) (.borrowMut ℓ v_l) := by
    have hs : (Ω_c.set (.var x) v_l).update h (.loanMut ℓ τ) = some (Ω'_c.set (.var x) v_l) := by
      rw [State.update_set_ne_root _ _ _ hne_hx, hupd'_c]; rfl
    rw [State.wrapBorrowMutHole_eq_of_update hroot (State.set_self _ _ _) hs, State.set_set_self]
  have hne_l' : ℓ' ≠ ℓ := fun heq => by
    subst heq; have hc := Val.containsLoan_of_containsLoanShr (Val.mem_allLoansShr_iff.mp hmem')
    rw [Val.containsLoan_false_of_maxLoan_lt hu_max] at hc; cases hc
  obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
  rw [← hwrap_c]
  have hs₁ : ¬ (Ω_c.set (.var x) v_l).containsLoanShr ℓ' := fun hc => h₁ <| by
    rcases hc with ⟨id', w, hi, hw⟩ | hB
    · by_cases hy : id' = .var x
      · subst hy; rw [State.set_self] at hi; injection hi with e; subst e
        exact State.containsLoanShr_of_lookup_not_insideAbs hnotAbs hd_c hw
      · rw [State.set_ne _ _ hy] at hi; exact .inl ⟨id', w, hi, hw⟩
    · exact .inr hB
  have hs₂ : ¬ (Ω_c.set (.var x) v_l).containsLoanMut ℓ' := fun hc => h₂ <| by
    rcases hc with ⟨id', w, hi, hw⟩ | hB
    · by_cases hy : id' = .var x
      · subst hy; rw [State.set_self] at hi; injection hi with e; subst e
        exact State.containsLoanMut_of_lookup_not_insideAbs hnotAbs hd_c hw
      · rw [State.set_ne _ _ hy] at hi; exact .inl ⟨id', w, hi, hw⟩
    · exact .inr hB
  have hs₃ : ¬ (Ω_c.set (.var x) v_l).containsBorrowMut ℓ' := fun hc => h₃ <| by
    rcases hc with ⟨id', w, hi, hw⟩ | hB
    · by_cases hy : id' = .var x
      · subst hy; rw [State.set_self] at hi; injection hi with e; subst e
        exact State.containsBorrowMut_of_lookup_not_insideAbs hnotAbs hd_c hw
      · rw [State.set_ne _ _ hy] at hi; exact .inl ⟨id', w, hi, hw⟩
    · exact .inr hB
  exact ⟨State.not_containsLoanShr_wrapBorrowMutHole hs₁ x hroot ℓ τ,
    State.not_containsLoanMut_wrapBorrowMutHole_ne hs₂ hne_l' x hroot τ,
    State.not_containsBorrowMut_wrapBorrowMutHole_ne hs₃ hne_l' x hroot τ⟩

theorem mutBorrow_preserves_holds
    {S_l S_r : EnvState} {Ω'_r : State} {p : Place} {h : Hole} {v_l v_r : Val} {ℓ_r : Loan} {τ : Ty}
    (hS_l : S_l.WF)
    (hrel : StateRelEnv S_l S_r)
    (_hres_l : ResolvePlace S_l.Ω .mut p h)
    (hres_r : ResolvePlace S_r.Ω .mut p h)
    (hlook_l : S_l.lookup h = some v_l)
    (hlook_r : S_r.lookup h = some v_r)
    (_hvalid_l : v_l.canTakeMutBor = Bool.true)
    (hvalid_r : v_r.canTakeMutBor = Bool.true)
    (hfresh_r : S_r.FreshLoan ℓ_r)
    (hupd_r : S_r.Ω.update h (.loanMut ℓ_r τ) = some Ω'_r)
    (_hsz_l : v_l.sizeof = τ.sizeof)
    (hsz_r : v_r.sizeof = τ.sizeof)
    (hty_r : EqUpToRegions v_r.ty τ) :
    ∃ ℓ_l Ω'_l,
      S_l.FreshLoan ℓ_l ∧
      S_l.Ω.update h (.loanMut ℓ_l τ) = some Ω'_l ∧
      ValStateRelEnv (.borrowMut ℓ_l v_l) (S_l.stepTo Ω'_l S_l.ρ) (.borrowMut ℓ_r v_r) (S_r.stepTo Ω'_r S_r.ρ) := by
  induction hrel generalizing v_l v_r ℓ_r Ω'_r with
  | refl =>
    have heq_v : v_l = v_r := by
      simp only [hlook_l] at hlook_r; injection hlook_r
    subst heq_v
    exact ⟨ℓ_r, Ω'_r, hfresh_r, hupd_r, ValStateRelEnv.refl _ _⟩
  | @trans S_a S_mid S_b h₁ h₂ ih₁ ih₂ =>
    have hk : (Cap.mut : Cap) ≠ .imm := by decide
    have hres_mid : ResolvePlace S_mid.Ω .mut p h := hres_r.of_stateRelEnv_ne_imm h₂ hk
    obtain ⟨hroot, _, hnotShr, _, _⟩ := hres_r.root_and_flags_of_ne_imm hk
    obtain ⟨v_mid, hlook_mid, href_mid⟩ := h₂.lookup_refinesAtHole hroot hnotShr hlook_r
    have hvalid_mid : v_mid.canTakeMutBor = Bool.true := href_mid.2.2.1 hvalid_r
    have hsz_mid : v_mid.sizeof = τ.sizeof := href_mid.1.trans hsz_r
    have hty_mid : EqUpToRegions v_mid.ty τ := href_mid.eqUpToRegions.trans hty_r
    have hwf_mid := h₁.preserves_wf hS_l
    obtain ⟨ℓ_mid, Ω'_mid, hfresh_mid, hupd_mid, hval₂⟩ :=
      ih₂ hwf_mid hres_mid hres_r hlook_mid hlook_r hvalid_mid hvalid_r hfresh_r hupd_r hsz_mid hsz_r hty_r
    obtain ⟨ℓ_l, Ω'_l, hfresh_l, hupd_l, hval₁⟩ :=
      ih₁ hS_l _hres_l hres_mid hlook_l hlook_mid _hvalid_l hvalid_mid hfresh_mid hupd_mid _hsz_l hsz_mid hty_mid
    obtain ⟨_, hv_mid, hev_v_mid_some⟩ :=
      (EvalRvalEnv.mutBorrow (m := .llbcPlus) hres_mid hlook_mid hvalid_mid hfresh_mid hupd_mid hsz_mid hty_mid).evalVal_some hwf_mid
    have hev_v_mid : ∃ hv_mid?, EvalVal (S_mid.stepTo Ω'_mid S_mid.ρ).Ω (S_mid.stepTo Ω'_mid S_mid.ρ).ρ (.borrowMut ℓ_mid v_mid) hv_mid? :=
      ⟨some hv_mid, hev_v_mid_some⟩
    exact ⟨ℓ_l, Ω'_l, hfresh_l, hupd_l, hval₁.trans hval₂ hev_v_mid⟩
  | @envEquiv Ω ρ₀ ρ₁ hsym habs hlive htmp =>
    have heq_v : v_l = v_r := by injection hlook_l.symm.trans hlook_r
    subst heq_v
    refine finish_mutBorrow_step (.envEquiv hsym habs hlive htmp) hS_l hres_r hlook_l hlook_r
      _hvalid_l hvalid_r hfresh_r hupd_r _hsz_l hsz_r hty_r 0
      fun _ hroot hnotAbs _ ℓ _ _ _ Ω'_a Ω''_b hupd_a hupd''_b x hv_a? hv_b? _ _ _ _ hL_wf hR_wf hwrap_a _ _ => ?_
    rw [hupd_a] at hupd''_b; injection hupd''_b with e; subst e
    refine ⟨ρ₁.setOpt (progVar x) hv_b?, StateRelEnv.of_wf_sym_abs_mb rfl hL_wf hR_wf (fun σ hnot => ?_) (fun A hA f₀ f₁ hf₀ hf₁ => ?_), .refl _⟩
    · dsimp only
      rw [HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar x σ).symm, HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar x σ).symm]
      have hnot_Ω : ¬ Ω.FreshSym σ := fun hfr => hnot <| by
        rw [← hwrap_a]
        have hf_s : (Ω.set (.var x) v_l).FreshSym σ := fun hc => hfr <| by
          rcases hc with ⟨id', u, hi, hu⟩ | hA
          · by_cases hy : id' = .var x
            · subst hy; rw [State.set_self] at hi; injection hi with e; subst e; exact EnvState.containsSym_of_lookup hlook_l hu
            · rw [State.set_ne _ _ hy] at hi; exact .inl ⟨id', u, hi, hu⟩
          · exact .inr hA
        exact hf_s.wrapBorrowMutHole x hroot ℓ τ
      obtain ⟨hv, g₀, g₁⟩ := hsym σ hnot_Ω; exact g₀.trans g₁.symm
    · dsimp only at hA hf₀ hf₁
      rw [State.set_abs, State.update_abs_eq_of_not_insideAbs hnotAbs hupd_a] at hA
      rw [HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_backVar x A.absId).symm] at hf₀ hf₁
      obtain ⟨_, _, _, _, g₀, g₁, hce⟩ := habs A hA
      rw [hf₀] at g₀; rw [hf₁] at g₁; injection g₀ with e₀; injection g₁ with e₁; subst e₀ e₁; exact hce
  | @toAbs S_a u₀ u As e_src ρ_out hlook hsrc htoAbs hnodup hfresh =>
    refine finish_mutBorrow_step (.toAbs hlook hsrc htoAbs hnodup hfresh) hS_l hres_r hlook_l hlook_r
      _hvalid_l hvalid_r hfresh_r hupd_r _hsz_l hsz_r hty_r 0
      fun _ hroot _ _ ℓ _ _ _ _ _ _ _ x hv_a? _ _ _ _ _ _ _ hwrap_a hwrap_b _ => ?_
    have hv_eq : v_l = v_r := by
      have hl := State.lookup_eq_of_root_id hroot hlook_r (State.erase_ne S_a.Ω (fun e => Ident.noConfusion e)).symm
      injection hlook_l.symm.trans hl
    subst hv_eq
    have hag₀ := AgreeExceptPV.refl x hv_a? S_a.ρ
    have hsrc' : ToAbsSourceExpr ((S_a.Ω.set (.var x) v_l).wrapBorrowMutHole x h ℓ τ) (S_a.ρ.setOpt (progVar x) hv_a?) u₀ u e_src := by
      cases hsrc with
      | bound hb => exact .bound ((hag₀.lookup?_ne (progVar_ne_anonVar x u₀).symm).trans hb)
      | unbound hbot hb => exact .unbound hbot ((hag₀.lookup?_ne (progVar_ne_anonVar x u₀).symm).trans hb)
    have he_x : e_src.hasVar (progVar x) = Bool.false := by cases hsrc <;> rfl
    obtain ⟨ρ_out₂, hto₂, hag_out⟩ := htoAbs.agreeExceptPV he_x (hag₀.erase_ne (progVar_ne_anonVar x u₀).symm)
    have hlook' : ((S_a.Ω.set (.var x) v_l).wrapBorrowMutHole x h ℓ τ) (.unnamed u₀) = some u := by
      rw [State.wrapBorrowMutHole_apply_unnamed x hroot ℓ τ, State.set_ne _ _ (fun e => Ident.noConfusion e)]; exact hlook
    have hR_eq : (((S_a.Ω.erase (.unnamed u₀)).pushAbsList As).set (.var x) v_l) =
        (((S_a.Ω.set (.var x) v_l).erase (.unnamed u₀)).pushAbsList As) := by
      apply State.ext
      · intro id'
        simp only [State.set_apply, State.pushAbsList_apply, State.erase_apply]
        by_cases hy : id' == .var x
        · have hnu : (id' == .unnamed u₀) = Bool.false := beq_false_of_ne fun e => by rw [eq_of_beq hy] at e; cases e
          simp [hy, hnu]
        · simp [hy]
      · rfl
    refine ⟨ρ_out₂, ?_, hag_out.toAgreeSymBack⟩
    rw [← hwrap_a, ← hwrap_b]; dsimp only [EnvState.stepTo]
    rw [hR_eq, State.wrapBorrowMutHole_pushAbsList, State.wrapBorrowMutHole_erase_unnamed x hroot ℓ τ]
    exact .toAbs hlook' hsrc' hto₂ hnodup (fun A hA => hfresh A hA)
  | @mergeAbs S_a A₀ A₁ A ρ_out hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    refine finish_mutBorrow_step (.mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut) hS_l hres_r hlook_l hlook_r
      _hvalid_l hvalid_r hfresh_r hupd_r _hsz_l hsz_r hty_r 0
      fun _ hroot _ _ ℓ hfresh_a _ _ _ _ _ _ x hv_a? _ _ _ _ _ _ _ hwrap_a hwrap_b _ => ?_
    have hv_eq : v_l = v_r := by
      have hl := State.lookup_eq_of_root_id (Ω₁ := S_a.Ω) hroot hlook_r rfl; injection hlook_l.symm.trans hl
    subst hv_eq
    obtain ⟨ρ_out₂, hmerge₂, hag_out⟩ := hmerge.agreeExceptPV (AgreeExceptPV.refl x hv_a? S_a.ρ)
    refine ⟨ρ_out₂, ?_, hag_out.toAgreeSymBack⟩
    rw [← hwrap_a, ← hwrap_b]; dsimp only [EnvState.stepTo]
    have hR_eq : ((((S_a.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).set (.var x) v_l) =
        ((((S_a.Ω.set (.var x) v_l).removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) := rfl
    rw [hR_eq, State.wrapBorrowMutHole_pushAbs, State.wrapBorrowMutHole_removeAbs, State.wrapBorrowMutHole_removeAbs]
    refine .mergeAbs hA₀ hA₁ hne hmerge₂ huniq₀ huniq₁ hfreshAbs
      (fun ℓ' h₁ h₂ => ?_) (fun ℓ' h₁ h₂ => ?_)
    · rw [← State.wrapBorrowMutHole_removeAbs, ← State.wrapBorrowMutHole_removeAbs]
      have hset_ns : ¬ (((S_a.Ω.set (.var x) v_l).removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ' := fun hc =>
        hnoDupShr ℓ' h₁ h₂ <| by
          rcases hc with ⟨id', u, hi, hu⟩ | hB
          · by_cases hy : id' = .var x
            · subst hy; change (S_a.Ω.set (.var x) v_l) (.var x) = some u at hi
              rw [State.set_self] at hi; injection hi with e; subst e
              exact State.containsLoanShr_of_lookup_not_insideAbs (Hole.insideAbs_eq_false_of_root_id hroot)
                (State.lookup_eq_of_root_id hroot hlook_l rfl) hu
            · exact .inl ⟨id', u, by simpa [State.set_ne _ _ hy] using hi, hu⟩
          · exact .inr hB
      exact State.not_containsLoanShr_wrapBorrowMutHole hset_ns x hroot ℓ τ
    · obtain ⟨hf, hc⟩ := hnoDupMut ℓ' h₁ h₂
      have hne_l' : ℓ' ≠ ℓ := fun heq => by
        subst heq; exact hfresh_a (.inr ⟨A₀, List.mem_of_find?_eq_some hA₀, RegionAbs.containsLoan_of_containsLoanMut h₁⟩)
      rw [← State.wrapBorrowMutHole_removeAbs, ← State.wrapBorrowMutHole_removeAbs]
      have hf_set : (((S_a.Ω.set (.var x) v_l).removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ' :=
        State.FreshLoan.set_of_false hf (.var x) (hf.containsLoan_false_of_lookup (State.lookup_eq_of_root_id hroot hlook_l rfl))
      exact ⟨hf_set.wrapBorrowMutHole_ne hne_l' x hroot τ, hc⟩
  | @clearAbs S_a A hA hempty huniq =>
    refine finish_mutBorrow_step (.clearAbs hA hempty huniq) hS_l hres_r hlook_l hlook_r
      _hvalid_l hvalid_r hfresh_r hupd_r _hsz_l hsz_r hty_r 0
      fun _ hroot _ _ ℓ _ _ _ _ _ _ _ x hv_a? _ _ _ _ _ _ _ hwrap_a hwrap_b _ => ?_
    have hv_eq : v_l = v_r := by
      have hl := State.lookup_eq_of_root_id (Ω₁ := S_a.Ω) hroot hlook_r rfl; injection hlook_l.symm.trans hl
    subst hv_eq
    refine ⟨(S_a.ρ.setOpt (progVar x) hv_a?).erase (backVar A.absId), ?_,
      ((AgreeExceptPV.refl x hv_a? S_a.ρ).erase_ne (progVar_ne_backVar x A.absId).symm).toAgreeSymBack⟩
    rw [← hwrap_a, ← hwrap_b]; dsimp only [EnvState.stepTo]
    have hR_eq : ((S_a.Ω.removeAbs A.absId).set (.var x) v_l) = ((S_a.Ω.set (.var x) v_l).removeAbs A.absId) := rfl
    rw [hR_eq, State.wrapBorrowMutHole_removeAbs]
    exact .clearAbs hA hempty huniq
  | @absClearValue S_a A u pre suf hA hplain hvals huniq =>
    refine finish_mutBorrow_step (.absClearValue hA hplain hvals huniq) hS_l hres_r hlook_l hlook_r
      _hvalid_l hvalid_r hfresh_r hupd_r _hsz_l hsz_r hty_r 0
      fun _ hroot _ _ ℓ _ _ _ _ _ _ _ x hv_a? _ _ _ _ _ _ _ hwrap_a hwrap_b _ => ?_
    have hv_eq : v_l = v_r := by
      have hl := State.lookup_eq_of_root_id (Ω₁ := S_a.Ω) hroot hlook_r rfl; injection hlook_l.symm.trans hl
    subst hv_eq
    refine ⟨S_a.ρ.setOpt (progVar x) hv_a?, ?_, (AgreeExceptPV.refl x hv_a? S_a.ρ).toAgreeSymBack⟩
    rw [← hwrap_a, ← hwrap_b]; dsimp only [EnvState.stepTo]
    have hR_eq : ((S_a.Ω.updateAbsVals A.absId (pre ++ suf)).set (.var x) v_l) =
        ((S_a.Ω.set (.var x) v_l).updateAbsVals A.absId (pre ++ suf)) := rfl
    rw [hR_eq, State.wrapBorrowMutHole_updateAbsVals]
    exact .absClearValue hA hplain hvals huniq
  | @absDeconstructPair S_a A v₀ v₁ pre suf hA hvals hplain₀ hplain₁ huniq =>
    refine finish_mutBorrow_step (.absDeconstructPair hA hvals hplain₀ hplain₁ huniq) hS_l hres_r hlook_l hlook_r
      _hvalid_l hvalid_r hfresh_r hupd_r _hsz_l hsz_r hty_r 0
      fun _ hroot _ _ ℓ _ _ _ _ _ _ _ x hv_a? _ _ _ _ _ _ _ hwrap_a hwrap_b _ => ?_
    have hv_eq : v_l = v_r := by
      have hl := State.lookup_eq_of_root_id (Ω₁ := S_a.Ω) hroot hlook_r rfl; injection hlook_l.symm.trans hl
    subst hv_eq
    refine ⟨S_a.ρ.setOpt (progVar x) hv_a?, ?_, (AgreeExceptPV.refl x hv_a? S_a.ρ).toAgreeSymBack⟩
    rw [← hwrap_a, ← hwrap_b]; dsimp only [EnvState.stepTo]
    have hR_eq : ((S_a.Ω.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)).set (.var x) v_l) =
        ((S_a.Ω.set (.var x) v_l).updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)) := rfl
    rw [hR_eq, State.wrapBorrowMutHole_updateAbsVals]
    exact .absDeconstructPair hA hvals hplain₀ hplain₁ huniq
  | @absDeconstructSum S_a A w u τ₀ pre suf hA hw hvals hplain huniq =>
    refine finish_mutBorrow_step (.absDeconstructSum hA hw hvals hplain huniq) hS_l hres_r hlook_l hlook_r
      _hvalid_l hvalid_r hfresh_r hupd_r _hsz_l hsz_r hty_r 0
      fun _ hroot _ _ ℓ _ _ _ _ _ _ _ x hv_a? _ _ _ _ _ _ _ hwrap_a hwrap_b _ => ?_
    have hv_eq : v_l = v_r := by
      have hl := State.lookup_eq_of_root_id (Ω₁ := S_a.Ω) hroot hlook_r rfl; injection hlook_l.symm.trans hl
    subst hv_eq
    refine ⟨S_a.ρ.setOpt (progVar x) hv_a?, ?_, (AgreeExceptPV.refl x hv_a? S_a.ρ).toAgreeSymBack⟩
    rw [← hwrap_a, ← hwrap_b]; dsimp only [EnvState.stepTo]
    have hR_eq : ((S_a.Ω.updateAbsVals A.absId (pre ++ [u] ++ suf)).set (.var x) v_l) =
        ((S_a.Ω.set (.var x) v_l).updateAbsVals A.absId (pre ++ [u] ++ suf)) := rfl
    rw [hR_eq, State.wrapBorrowMutHole_updateAbsVals]
    exact .absDeconstructSum hA hw hvals hplain huniq
  | @absPerm S_a A vals' hA hperm huniq =>
    refine finish_mutBorrow_step (.absPerm hA hperm huniq) hS_l hres_r hlook_l hlook_r
      _hvalid_l hvalid_r hfresh_r hupd_r _hsz_l hsz_r hty_r 0
      fun _ hroot _ _ ℓ _ _ _ _ _ _ _ x hv_a? _ _ _ _ _ _ _ hwrap_a hwrap_b _ => ?_
    have hv_eq : v_l = v_r := by
      have hl := State.lookup_eq_of_root_id (Ω₁ := S_a.Ω) hroot hlook_r rfl; injection hlook_l.symm.trans hl
    subst hv_eq
    refine ⟨applyAbsPermHLLC A vals' (S_a.ρ.setOpt (progVar x) hv_a?), ?_,
      (applyAbsPermHLLC_agreeExceptPV A vals' (AgreeExceptPV.refl x hv_a? S_a.ρ)).toAgreeSymBack⟩
    rw [← hwrap_a, ← hwrap_b]; dsimp only [EnvState.permAbsVals, EnvState.stepTo]
    have hR_eq : ((S_a.Ω.updateAbsVals A.absId vals').set (.var x) v_l) =
        ((S_a.Ω.set (.var x) v_l).updateAbsVals A.absId vals') := rfl
    rw [hR_eq, State.wrapBorrowMutHole_updateAbsVals]
    exact .absPerm hA hperm huniq
  | @anonValue S_a u₀ u hv? hfreshAnon hclear heval =>
    refine finish_mutBorrow_step (.anonValue hfreshAnon hclear heval) hS_l hres_r hlook_l hlook_r
      _hvalid_l hvalid_r hfresh_r hupd_r _hsz_l hsz_r hty_r 0
      fun _ hroot _ _ ℓ _ _ _ Ω'_a Ω''_b hupd_a hupd''_b x hv_a? _ _ _ _ _ _ _ _ _ hf_L => ?_
    have hne_hu : h.root ≠ .id (.unnamed u₀) := by
      rw [hroot]; intro e; exact Ident.noConfusion (HoleRoot.id.inj e)
    dsimp only [EnvState.lookup, EnvState.stepTo] at hlook_l hlook_r hupd''_b
    have hv_eq : v_l = v_r := by
      rw [State.lookup_set_ne_root _ _ hne_hu, hlook_l] at hlook_r; injection hlook_r
    subst hv_eq
    have hΩ''_eq : Ω''_b = Ω'_a.set (.unnamed u₀) u := by
      rw [State.update_set_ne_root _ _ _ hne_hu, hupd_a] at hupd''_b; injection hupd''_b.symm
    subst hΩ''_eq
    have hag₀ := AgreeExceptPV.refl x hv_a? S_a.ρ
    have hfresh' : (Ω'_a.set (.var x) (.borrowMut ℓ v_l)) (.unnamed u₀) = none := by
      rw [State.set_ne _ _ (fun e => Ident.noConfusion e), State.update_apply_ne_root hupd_a hne_hu]; exact hfreshAnon
    have heval' := heval.congr_find_sym_mb (fun ℓ' _ hf => (hf_L ℓ').trans hf) hag₀.lookup?_symVar
    refine ⟨(S_a.ρ.setOpt (progVar x) hv_a?).setOpt (anonVar u₀) hv?, ?_,
      (hag₀.setOpt_ne (progVar_ne_anonVar x u₀).symm hv?).toAgreeSymBack⟩
    rw [State.set_set_comm Ω'_a u (.borrowMut ℓ v_l) (fun e => Ident.noConfusion e)]
    exact .anonValue hfresh' hclear heval'
  | @absEndDupSharedBorrow S_a A ℓ₀ τ₁ τ₂ pre suf hA hvals hloan huniq =>
    refine finish_mutBorrow_step (.absEndDupSharedBorrow hA hvals hloan huniq) hS_l hres_r hlook_l hlook_r
      _hvalid_l hvalid_r hfresh_r hupd_r _hsz_l hsz_r hty_r 0
      fun _ hroot _ hnotShr ℓ _ _ _ Ω'_a _ hupd_a _ x hv_a? _ hx_a _ _ _ _ _ hwrap_a hwrap_b _ => ?_
    have hv_eq : v_l = v_r := by
      have hl := State.lookup_eq_of_root_id (Ω₁ := S_a.Ω) hroot hlook_r rfl; injection hlook_l.symm.trans hl
    subst hv_eq
    obtain ⟨h_l, w_l, hlook_loan⟩ := hloan
    have hdisj := Hole.disjoint_of_canTakeMutBor_mb hnotShr hlook_loan hlook_l _hvalid_l (.inr ⟨ℓ₀, w_l, rfl⟩)
    have hne_xl : h_l.root ≠ .id (.var x) := State.root_ne_id_of_lookup_of_eq_none hlook_loan hx_a
    have hlook_l' : ((S_a.Ω.set (.var x) v_l).wrapBorrowMutHole x h ℓ τ).lookup h_l = some (.loanShr ℓ₀ w_l) := by
      rw [hwrap_a, State.lookup_set_ne_root _ _ hne_xl,
        State.lookup_of_update_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a]; exact hlook_loan
    refine ⟨S_a.ρ.setOpt (progVar x) hv_a?, ?_, (AgreeExceptPV.refl x hv_a? S_a.ρ).toAgreeSymBack⟩
    rw [← hwrap_a, ← hwrap_b]; dsimp only [EnvState.stepTo]
    have hR_eq : ((S_a.Ω.updateAbsVals A.absId (pre ++ [.borrowShr ℓ₀ τ₁] ++ suf)).set (.var x) v_l) =
        ((S_a.Ω.set (.var x) v_l).updateAbsVals A.absId (pre ++ [.borrowShr ℓ₀ τ₁] ++ suf)) := rfl
    rw [hR_eq, State.wrapBorrowMutHole_updateAbsVals]
    exact .absEndDupSharedBorrow hA hvals ⟨h_l, w_l, hlook_l'⟩ huniq
  | @absEndSharedLoan S_a Ω_r h₀ ℓ₀ u hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    refine finish_mutBorrow_step (.absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq) hS_l hres_r hlook_l hlook_r
      _hvalid_l hvalid_r hfresh_r hupd_r _hsz_l hsz_r hty_r (ℓ₀ + 1)
      fun _ hroot _ hnotShr ℓ _ _ hbound Ω'_a Ω''_b hupd_a hupd''_b x hv_a? _ hx_a _ _ _ _ _ hwrap_a hwrap_b _ => ?_
    have hdisj := Hole.disjoint_of_canTakeMutBor_mb hnotShr hlook hlook_l _hvalid_l (.inr ⟨ℓ₀, u, rfl⟩)
    obtain ⟨hv_eq, _, _, hlook', hupd'⟩ :=
      mutBorrow_disjoint_comm hx_a hlook_l hupd_a hlook_r hupd''_b hlook hupd hdisj
    subst hv_eq
    have hset_nbr : ¬ (S_a.Ω.set (.var x) v_l).containsBorrowShrRes ℓ₀ := fun hc => hnoBor <| by
      rcases hc with ⟨id', w, hi, hw⟩ | hB
      · by_cases hy : id' = .var x
        · subst hy; rw [State.set_self] at hi; injection hi with e; subst e; exact containsBorrowShrRes_of_lookup hlook_l hw
        · rw [State.set_ne _ _ hy] at hi; exact .inl ⟨id', w, hi, hw⟩
      · exact .inr hB
    have hnoBor' : ¬ (Ω'_a.set (.var x) (.borrowMut ℓ v_l)).containsBorrowShrRes ℓ₀ := by
      rw [← hwrap_a]; exact State.not_containsBorrowShrRes_wrapBorrowMutHole hset_nbr x hroot ℓ τ
    have hfresh' : (Ω''_b.set (.var x) (.borrowMut ℓ v_l)).FreshLoan ℓ₀ := by
      rw [← hwrap_b]
      exact (State.FreshLoan.set_of_false hfreshLoan (.var x)
        (hfreshLoan.containsLoan_false_of_lookup hlook_r)).wrapBorrowMutHole_ne (Nat.ne_of_lt hbound) x hroot τ
    have huniq' : h₀.UniqueAbsIn (Ω'_a.set (.var x) (.borrowMut ℓ v_l)) := by rw [← hwrap_a]; exact huniq
    exact ⟨S_a.ρ.setOpt (progVar x) hv_a?, .absEndSharedLoan hinAbs hlook' hnoBor' hupd' hfresh' huniq',
      (AgreeExceptPV.refl x hv_a? S_a.ρ).toAgreeSymBack⟩
  | @botCongr S_a Ω_r h₀ τ₁ τ₂ hlook hupd hty huniq =>
    refine finish_mutBorrow_step (.botCongr hlook hupd hty huniq) hS_l hres_r hlook_l hlook_r
      _hvalid_l hvalid_r hfresh_r hupd_r _hsz_l hsz_r hty_r 0
      fun _ _ _ hnotShr ℓ _ _ _ Ω'_a Ω''_b hupd_a hupd''_b x hv_a? _ hx_a _ _ _ _ _ hwrap_a _ _ => ?_
    have hdisj := Hole.disjoint_of_canTakeMutBor_mb hnotShr hlook hlook_l _hvalid_l (.inl ⟨Val.isAtomic_bot, rfl⟩)
    obtain ⟨hv_eq, _, _, hlook', hupd'⟩ :=
      mutBorrow_disjoint_comm hx_a hlook_l hupd_a hlook_r hupd''_b hlook hupd hdisj
    subst hv_eq
    have huniq' : h₀.UniqueAbsIn (Ω'_a.set (.var x) (.borrowMut ℓ v_l)) := by rw [← hwrap_a]; exact huniq
    exact ⟨S_a.ρ.setOpt (progVar x) hv_a?, .botCongr hlook' hupd' hty huniq',
      (AgreeExceptPV.refl x hv_a? S_a.ρ).toAgreeSymBack⟩
  | @freshSharedLoan S_a Ω_r h₀ u ℓ₀ hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan =>
    refine finish_mutBorrow_step (.freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan) hS_l hres_r
      hlook_l hlook_r _hvalid_l hvalid_r hfresh_r hupd_r _hsz_l hsz_r hty_r (ℓ₀ + 1)
      fun _ hroot _ hnotShr ℓ _ _ hbound Ω'_a Ω''_b hupd_a hupd''_b x hv_a? _ hx_a _ _ _ _ _ hwrap_a _ _ => ?_
    have hdisj := Hole.disjoint_of_canTakeMutBor_mb hnotShr (State.lookup_of_update hupd) hlook_r hvalid_r (.inr ⟨ℓ₀, u, rfl⟩)
    obtain ⟨hv_eq, _, _, hlook', hupd'⟩ :=
      mutBorrow_disjoint_comm hx_a hlook_l hupd_a hlook_r hupd''_b hlook hupd hdisj
    subst hv_eq
    have hfresh' : (Ω'_a.set (.var x) (.borrowMut ℓ v_l)).FreshLoan ℓ₀ := by
      rw [← hwrap_a]
      exact (State.FreshLoan.set_of_false hfreshLoan (.var x)
        (hfreshLoan.containsLoan_false_of_lookup hlook_l)).wrapBorrowMutHole_ne (Nat.ne_of_lt hbound) x hroot τ
    have huniq' : h₀.UniqueAbsIn (Ω'_a.set (.var x) (.borrowMut ℓ v_l)) := by rw [← hwrap_a]; exact huniq
    exact ⟨S_a.ρ.setOpt (progVar x) hv_a?, .freshSharedLoan hlook' hfresh' hupd' hnotLoanShr huniq' hnotStepShr hcan,
      (AgreeExceptPV.refl x hv_a? S_a.ρ).toAgreeSymBack⟩
  | @freshSharedBorrow S_a h₀ ℓ₀ u u₀ τ₀ hv? hlook hfreshAnon heval hty =>
    refine finish_mutBorrow_step (.freshSharedBorrow hlook hfreshAnon heval hty) hS_l hres_r hlook_l hlook_r
      _hvalid_l hvalid_r hfresh_r hupd_r _hsz_l hsz_r hty_r 0
      fun _ hroot _ hnotShr ℓ _ _ _ Ω'_a Ω''_b hupd_a hupd''_b x hv_a? hv_b? hx_a _ _ _ hL_wf _ _ _ _ => ?_
    have hne_hu : h.root ≠ .id (.unnamed u₀) := by
      rw [hroot]; intro e; exact Ident.noConfusion (HoleRoot.id.inj e)
    dsimp only [EnvState.lookup, EnvState.stepTo] at hlook_l hlook_r hupd''_b
    have hv_eq : v_l = v_r := by
      rw [State.lookup_set_ne_root _ _ hne_hu, hlook_l] at hlook_r; injection hlook_r
    subst hv_eq
    have hΩ''_eq : Ω''_b = Ω'_a.set (.unnamed u₀) (.borrowShr ℓ₀ τ₀) := by
      rw [State.update_set_ne_root _ _ _ hne_hu, hupd_a] at hupd''_b; injection hupd''_b.symm
    subst hΩ''_eq
    have hdisj := Hole.disjoint_of_canTakeMutBor_mb hnotShr hlook hlook_l _hvalid_l (.inr ⟨ℓ₀, u, rfl⟩)
    have hne_x0 := State.root_ne_id_of_lookup_of_eq_none hlook hx_a
    have hlook' : (Ω'_a.set (.var x) (.borrowMut ℓ v_l)).lookup h₀ = some (.loanShr ℓ₀ u) := by
      rw [State.lookup_set_ne_root _ _ hne_x0,
        State.lookup_of_update_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a]; exact hlook
    have hfresh' : (Ω'_a.set (.var x) (.borrowMut ℓ v_l)) (.unnamed u₀) = none := by
      rw [State.set_ne _ _ (fun e => Ident.noConfusion e), State.update_apply_ne_root hupd_a hne_hu]; exact hfreshAnon
    obtain ⟨hw?, hev'⟩ := EvalHoleOrVal.exists_of_wf_mb (v := u) hL_wf h₀
      (fun _ hb => containsBorrowShrRes_of_lookup hlook' hb)
    refine ⟨(S_a.ρ.setOpt (progVar x) hv_a?).setOpt (anonVar u₀) hw?, ?_,
      (((AgreeSymBack_mb.refl S_a.ρ).setOpt_progVar_right x hv_a?).setOpt_anonVar u₀ hv? hw?).setOpt_progVar_left x hv_b?⟩
    rw [State.set_set_comm Ω'_a (.borrowShr ℓ₀ τ₀) (.borrowMut ℓ v_l) (fun e => Ident.noConfusion e)]
    exact .freshSharedBorrow hlook' hfresh' hev' hty
  | @substLoan S_a ℓ_new ℓ_old hfresh hvalid =>
    refine finish_mutBorrow_step (.substLoan hfresh hvalid) hS_l hres_r hlook_l hlook_r
      _hvalid_l hvalid_r hfresh_r hupd_r _hsz_l hsz_r hty_r (max (ℓ_new + 1) (ℓ_old + 1))
      fun _ hroot _ _ ℓ _ _ hbound _ _ _ _ x hv_a? _ hx_a _ _ hne_xp _ _ hwrap_a hwrap_b _ => ?_
    have hne_new : ℓ_new ≠ ℓ := Nat.ne_of_lt (Nat.le_trans (Nat.le_max_left _ _) hbound)
    have hne_old : ℓ_old ≠ ℓ := Nat.ne_of_lt (Nat.le_trans (Nat.le_max_right _ _) hbound)
    dsimp only [EnvState.lookup, EnvState.stepTo] at hlook_l hlook_r
    have hv_eq : v_l.substLoan ℓ_new ℓ_old = v_r := by
      rw [State.lookup_substLoan_of_root_id hroot, hlook_l, Option.map_some] at hlook_r; injection hlook_r
    subst hv_eq
    have hset_sub : (S_a.Ω.substLoan ℓ_new ℓ_old).set (.var x) (v_l.substLoan ℓ_new ℓ_old) =
        (S_a.Ω.set (.var x) v_l).substLoan ℓ_new ℓ_old := by
      apply State.ext
      · intro id'; simp only [State.set_apply, State.substLoan_apply]
        by_cases hi : id' == .var x <;> simp [hi]
      · rfl
    refine ⟨S_a.ρ.setOpt (progVar x) hv_a?, ?_, (AgreeExceptPV.refl x hv_a? S_a.ρ).toAgreeSymBack⟩
    rw [← hwrap_a, ← hwrap_b]; dsimp only [EnvState.stepTo]
    rw [hset_sub, State.wrapBorrowMutHole_substLoan_ne x hroot hne_old.symm τ]
    exact .substLoan
      ((State.FreshLoan.set_of_false hfresh (.var x)
        (hfresh.containsLoan_false_of_lookup hlook_l)).wrapBorrowMutHole_ne hne_new x hroot τ)
      (State.ValidSubstLoan.mutBorrow_ne_mb hne_xp hroot hx_a hlook_l hne_old hvalid)
  | @moveValue S_a Ω₁ h₀ u u₀ τ₀ hv? ρ' hlook hnoOuter hnotInBor hnotInAbs hupd hfreshAnon heval href hsize hnotBot hty =>
    refine finish_mutBorrow_step (.moveValue hlook hnoOuter hnotInBor hnotInAbs hupd hfreshAnon heval href hsize hnotBot hty)
      hS_l hres_r hlook_l hlook_r _hvalid_l hvalid_r hfresh_r hupd_r _hsz_l hsz_r hty_r 0
      fun _ hroot hnotAbs hnotShr ℓ _ _ _ Ω'_a Ω''_b hupd_a hupd''_b x hv_a? hv_b? hx_a _ _ _ hL_wf hR_wf _ _ _ => ?_
    have hne_hu : h.root ≠ .id (.unnamed u₀) := by
      rw [hroot]; intro e; exact Ident.noConfusion (HoleRoot.id.inj e)
    dsimp only [EnvState.lookup, EnvState.stepTo] at hlook_l hlook_r hupd''_b hR_wf
    have hd₁ : Ω₁.lookup h = some v_r := by rw [← State.lookup_set_ne_root _ u hne_hu, hlook_r]
    obtain ⟨Ω'_1, hupd'_1, _⟩ := State.update_lookup_self_of_not_insideAbs hnotAbs hd₁ (.loanMut ℓ τ)
    have hΩ''_eq : Ω''_b = Ω'_1.set (.unnamed u₀) u := by
      rw [State.update_set_ne_root _ _ _ hne_hu, hupd'_1] at hupd''_b; injection hupd''_b.symm
    subst hΩ''_eq
    have hdisj := Hole.disjoint_of_canTakeMutBor_mb hnotShr (State.lookup_of_update hupd) hd₁ hvalid_r
      (.inl ⟨Val.isAtomic_bot, rfl⟩)
    obtain ⟨hv_eq, _, _, hlook', hupd'⟩ := mutBorrow_disjoint_comm hx_a hlook_l hupd_a hd₁ hupd'_1 hlook hupd hdisj
    subst hv_eq
    have hfresh' : (Ω'_1.set (.var x) (.borrowMut ℓ v_l)) (.unnamed u₀) = none := by
      rw [State.set_ne _ _ (fun e => Ident.noConfusion e), State.update_apply_ne_root hupd'_1 hne_hu]; exact hfreshAnon
    obtain ⟨hw?, hev'⟩ := EvalHoleOrVal.exists_of_wf_mb (v := u) hL_wf h₀
      (fun _ hb => containsBorrowShrRes_of_lookup hlook' hb)
    have hset_comm := State.set_set_comm Ω'_1 (id₁ := .unnamed u₀) (id₂ := .var x) u (.borrowMut ℓ v_l)
      (fun e => Ident.noConfusion e)
    rw [hset_comm] at hR_wf ⊢
    obtain ⟨ρ_res, href'⟩ := RefreshHoleRootEnv.exists_of_wf_find_mb hR_wf hR_wf.wf_Ω hR_wf.uniqueLoanShr h₀
      ((S_a.ρ.setOpt (progVar x) hv_a?).setOpt (anonVar u₀) hw?) (fun _ _ => rfl)
    exact ⟨ρ_res, .moveValue hlook' hnoOuter hnotInBor hnotInAbs hupd' hfresh' hev' href' hsize hnotBot
        (by simpa [stateValTy_eq] using hty),
      ((((AgreeSymBack_mb.refl S_a.ρ).setOpt_progVar_right x hv_a?).setOpt_anonVar u₀ hv? hw?).refresh_holeRoot
        href href').setOpt_progVar_left x hv_b?⟩
  | @freshMutLoan S_a Ω₁ h₀ u ℓ₀ τ₀ u₀ hv? ρ' hlook hfreshLoan hupd hfreshAnon heval href hsize hnotInShr hnotInAbs hty =>
    refine finish_mutBorrow_step (.freshMutLoan hlook hfreshLoan hupd hfreshAnon heval href hsize hnotInShr hnotInAbs hty)
      hS_l hres_r hlook_l hlook_r _hvalid_l hvalid_r hfresh_r hupd_r _hsz_l hsz_r hty_r (ℓ₀ + 1)
      fun _ hroot hnotAbs hnotShr ℓ _ _ hbound Ω'_a Ω''_b hupd_a hupd''_b x hv_a? hv_b? hx_a _ _ _ hL_wf hR_wf hwrap_a _ _ => ?_
    have hne_hu : h.root ≠ .id (.unnamed u₀) := by
      rw [hroot]; intro e; exact Ident.noConfusion (HoleRoot.id.inj e)
    dsimp only [EnvState.lookup, EnvState.stepTo] at hlook_l hlook_r hupd''_b hR_wf
    have hd₁ : Ω₁.lookup h = some v_r := by rw [← State.lookup_set_ne_root _ (.borrowMut ℓ₀ u) hne_hu, hlook_r]
    obtain ⟨Ω'_1, hupd'_1, _⟩ := State.update_lookup_self_of_not_insideAbs hnotAbs hd₁ (.loanMut ℓ τ)
    have hΩ''_eq : Ω''_b = Ω'_1.set (.unnamed u₀) (.borrowMut ℓ₀ u) := by
      rw [State.update_set_ne_root _ _ _ hne_hu, hupd'_1] at hupd''_b; injection hupd''_b.symm
    subst hΩ''_eq
    have hdisj := Hole.disjoint_of_canTakeMutBor_mb hnotShr (State.lookup_of_update hupd) hd₁ hvalid_r
      (.inl ⟨Val.isAtomic_loanMut ℓ₀, rfl⟩)
    obtain ⟨hv_eq, _, _, hlook', hupd'⟩ := mutBorrow_disjoint_comm hx_a hlook_l hupd_a hd₁ hupd'_1 hlook hupd hdisj
    subst hv_eq
    have hfreshLoan' : (Ω'_a.set (.var x) (.borrowMut ℓ v_l)).FreshLoan ℓ₀ := by
      rw [← hwrap_a]
      exact (State.FreshLoan.set_of_false hfreshLoan (.var x)
        (hfreshLoan.containsLoan_false_of_lookup hlook_l)).wrapBorrowMutHole_ne (Nat.ne_of_lt hbound) x hroot τ
    have hfreshAnon' : (Ω'_1.set (.var x) (.borrowMut ℓ v_l)) (.unnamed u₀) = none := by
      rw [State.set_ne _ _ (fun e => Ident.noConfusion e), State.update_apply_ne_root hupd'_1 hne_hu]; exact hfreshAnon
    obtain ⟨hw?, hev'⟩ := EvalHoleOrVal.exists_of_wf_mb (v := u) hL_wf h₀
      (fun _ hb => containsBorrowShrRes_of_lookup hlook' hb)
    have hset_comm := State.set_set_comm Ω'_1 (id₁ := .unnamed u₀) (id₂ := .var x) (.borrowMut ℓ₀ u) (.borrowMut ℓ v_l)
      (fun e => Ident.noConfusion e)
    rw [hset_comm] at hR_wf ⊢
    obtain ⟨ρ_res, href'⟩ := RefreshHoleRootEnv.exists_of_wf_find_mb hR_wf hR_wf.wf_Ω hR_wf.uniqueLoanShr h₀
      (initFreshMutLoanRootEnv h₀ u τ₀ ((S_a.ρ.setOpt (progVar x) hv_a?).setOpt (anonVar u₀) hw?)) (fun _ _ => rfl)
    exact ⟨ρ_res, .freshMutLoan hlook' hfreshLoan' hupd' hfreshAnon' hev' href' hsize hnotInShr hnotInAbs
        (by simpa [stateValTy_eq] using hty),
      (((((AgreeSymBack_mb.refl S_a.ρ).setOpt_progVar_right x hv_a?).setOpt_anonVar u₀ hv? hw?).init_freshMutLoanRoot
        h₀ u τ₀).refresh_holeRoot href href').setOpt_progVar_left x hv_b?⟩
  | @toSymbolic S_a Ω_r h₀ u σ τ₀ hv hlook hplain hfresh hupd heval hsize hty huniq =>
    refine finish_mutBorrow_step (.toSymbolic hlook hplain hfresh hupd heval hsize hty huniq)
      hS_l hres_r hlook_l hlook_r _hvalid_l hvalid_r hfresh_r hupd_r _hsz_l hsz_r hty_r 0
      fun _ hroot hnotAbs _ ℓ _ _ _ Ω'_a Ω''_b hupd_a hupd''_b x hv_a? _ hx_a _ _ _ _ _ hwrap_a _ hf_L => ?_
    have hag₀ := AgreeExceptPV.refl x hv_a? S_a.ρ
    have heval' := heval.congr_find_sym_mb (fun ℓ' _ hf => (hf_L ℓ').trans hf) hag₀.lookup?_symVar
    have hfresh_set : (S_a.Ω.set (.var x) v_l).FreshSym σ := fun hc => hfresh <| by
      rcases hc with ⟨id', w, hi, hw⟩ | hB
      · by_cases hy : id' = .var x
        · subst hy; rw [State.set_self] at hi; injection hi with e; subst e; exact EnvState.containsSym_of_lookup hlook_l hw
        · rw [State.set_ne _ _ hy] at hi; exact .inl ⟨id', w, hi, hw⟩
      · exact .inr hB
    have hfresh' : (Ω'_a.set (.var x) (.borrowMut ℓ v_l)).FreshSym σ := by
      rw [← hwrap_a]; exact hfresh_set.wrapBorrowMutHole x hroot ℓ τ
    refine ⟨(S_a.ρ.setOpt (progVar x) hv_a?).set (symVar σ) hv, ?_,
      (hag₀.set_ne (progVar_ne_symVar x σ).symm hv).toAgreeSymBack⟩
    by_cases hp : h.IsPrefixOf h₀
    · obtain ⟨_, _, _, _, _, hlook', hupd', hna'⟩ :=
        mutBorrow_inside_comm hnotAbs hlook_l hupd_a hlook_r hupd''_b hlook hupd hp
      exact .toSymbolic hlook' hplain hfresh' hupd' heval' hsize hty (Hole.uniqueAbsIn_of_insideAbs_false hna')
    · have hdisj := Hole.disjoint_of_not_isPrefixOf_of_isAtomic_mb (State.lookup_of_update hupd)
        (fun δ => by cases δ <;> rfl) hlook_r hp
      obtain ⟨_, _, _, hlook', hupd'⟩ := mutBorrow_disjoint_comm hx_a hlook_l hupd_a hlook_r hupd''_b hlook hupd hdisj
      have huniq' : h₀.UniqueAbsIn (Ω'_a.set (.var x) (.borrowMut ℓ v_l)) := by rw [← hwrap_a]; exact huniq
      exact .toSymbolic hlook' hplain hfresh' hupd' heval' hsize hty huniq'
  | @borrowCongr S_a Ω_r h₀ ℓ₀ τ₁ τ₂ v₁ v₂ hv hlook hupd hty huniq =>
    refine finish_mutBorrow_step (.borrowCongr hv hlook hupd hty huniq)
      hS_l hres_r hlook_l hlook_r _hvalid_l hvalid_r hfresh_r hupd_r _hsz_l hsz_r hty_r 0
      fun _ _ hnotAbs _ ℓ _ _ _ Ω'_a Ω''_b hupd_a hupd''_b x hv_a? _ hx_a _ _ _ _ _ hwrap_a _ _ => ?_
    refine ⟨S_a.ρ.setOpt (progVar x) hv_a?, ?_, (AgreeExceptPV.refl x hv_a? S_a.ρ).toAgreeSymBack⟩
    by_cases hp : h.IsPrefixOf h₀
    · obtain ⟨_, _, _, _, _, hlook', hupd', hna'⟩ :=
        mutBorrow_inside_comm hnotAbs hlook_l hupd_a hlook_r hupd''_b hlook hupd hp
      exact .borrowCongr hv hlook' hupd' hty (Hole.uniqueAbsIn_of_insideAbs_false hna')
    · have hatom : v₁.IsAtomic := by rcases hv with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact fun δ => by cases δ <;> rfl
      have hdisj := Hole.disjoint_of_not_isPrefixOf_of_isAtomic_mb hlook hatom hlook_l hp
      obtain ⟨_, _, _, hlook', hupd'⟩ := mutBorrow_disjoint_comm hx_a hlook_l hupd_a hlook_r hupd''_b hlook hupd hdisj
      have huniq' : h₀.UniqueAbsIn (Ω'_a.set (.var x) (.borrowMut ℓ v_l)) := by rw [← hwrap_a]; exact huniq
      exact .borrowCongr hv hlook' hupd' hty huniq'
  | @reborrowMutBorrow S_a Ω₁ h₀ ℓ₀ ℓ₁ u τ₀ u₀ hv? hlook hfreshLoan hupd hfreshAnon heval hsize huniq hty =>
    refine finish_mutBorrow_step (.reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon heval hsize huniq hty)
      hS_l hres_r hlook_l hlook_r _hvalid_l hvalid_r hfresh_r hupd_r _hsz_l hsz_r hty_r (ℓ₁ + 1)
      fun _ hroot hnotAbs _ ℓ _ _ hbound Ω'_a Ω''_b hupd_a hupd''_b x hv_a? hv_b? hx_a _ _ _ hL_wf _ hwrap_a _ _ => ?_
    have hne_hu : h.root ≠ .id (.unnamed u₀) := by
      rw [hroot]; intro e; exact Ident.noConfusion (HoleRoot.id.inj e)
    dsimp only [EnvState.lookup, EnvState.stepTo] at hlook hlook_l hlook_r hupd''_b
    have hd₁ : Ω₁.lookup h = some v_r := by
      rw [← State.lookup_set_ne_root _ (.borrowMut ℓ₀ (.loanMut ℓ₁ τ₀)) hne_hu, hlook_r]
    obtain ⟨Ω'_1, hupd'_1, _⟩ := State.update_lookup_self_of_not_insideAbs hnotAbs hd₁ (.loanMut ℓ τ)
    have hΩ''_eq : Ω''_b = Ω'_1.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ₀)) := by
      rw [State.update_set_ne_root _ _ _ hne_hu, hupd'_1] at hupd''_b; injection hupd''_b.symm
    subst hΩ''_eq
    have hfreshLoan' : (Ω'_a.set (.var x) (.borrowMut ℓ v_l)).FreshLoan ℓ₁ := by
      rw [← hwrap_a]
      exact (State.FreshLoan.set_of_false hfreshLoan (.var x)
        (hfreshLoan.containsLoan_false_of_lookup hlook_l)).wrapBorrowMutHole_ne (Nat.ne_of_lt hbound) x hroot τ
    have hfreshAnon' : (Ω'_1.set (.var x) (.borrowMut ℓ v_r)) (.unnamed u₀) = none := by
      rw [State.set_ne _ _ (fun e => Ident.noConfusion e), State.update_apply_ne_root hupd'_1 hne_hu]; exact hfreshAnon
    have hset_comm := State.set_set_comm Ω'_1 (id₁ := .unnamed u₀) (id₂ := .var x)
      (.borrowMut ℓ₀ (.loanMut ℓ₁ τ₀)) (.borrowMut ℓ v_r) (fun e => Ident.noConfusion e)
    have huniq₀ : h₀.UniqueAbsIn (Ω'_a.set (.var x) (.borrowMut ℓ v_l)) := by rw [← hwrap_a]; exact huniq
    by_cases hp : h.IsPrefixOf h₀
    · obtain ⟨vh, _, _, _, _, hlook', hupd', hna'⟩ :=
        mutBorrow_inside_comm hnotAbs hlook_l hupd_a hd₁ hupd'_1 hlook hupd hp
      obtain ⟨hw?, hev'⟩ := EvalHoleOrVal.exists_of_wf_mb (v := u) hL_wf
        ((Hole.step (.id (.var x)) .borrowMut).append vh) (fun _ hb => containsBorrowShrRes_of_lookup hlook' hb)
      refine ⟨(S_a.ρ.setOpt (progVar x) hv_a?).setOpt (anonVar u₀) hw?, ?_,
        (((AgreeSymBack_mb.refl S_a.ρ).setOpt_progVar_right x hv_a?).setOpt_anonVar u₀ hv? hw?).setOpt_progVar_left x hv_b?⟩
      rw [hset_comm]
      exact .reborrowMutBorrow hlook' hfreshLoan' hupd' hfreshAnon' hev' hsize
        (Hole.uniqueAbsIn_of_insideAbs_false hna') (by simpa [stateValTy_eq] using hty)
    · by_cases hp₀ : h₀.IsPrefixOf h
      · obtain ⟨vh, h_eq⟩ := Hole.isPrefixOf_iff_append.mp hp₀
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · rw [Hole.append_here] at h_eq; subst h_eq
          exact False.elim (hp (Hole.isPrefixOf_iff_append.mpr ⟨.here, by simp [Hole.append]⟩))
        · rw [Hole.append_prepend] at h_eq
          rw [h_eq] at hlook_l hd₁ hupd_a hupd'_1
          have hδ : δ = .borrowMut := by
            by_cases ht : δ = .borrowMut; · exact ht
            · have hn : S_a.Ω.lookup (h₀.step δ) = none := by cases δ <;> simp_all [State.lookup]
              rw [State.lookup_append_none hn vh'] at hlook_l; cases hlook_l
          subst hδ
          have hlook_s : S_a.Ω.lookup (h₀.step .borrowMut) = some u := by simp [State.lookup, hlook]
          have hlook₁ := State.lookup_of_update hupd
          have hlook₁_s : Ω₁.lookup (h₀.step .borrowMut) = some u := by simp [State.lookup, hlook₁]
          have hu_look : u.lookup vh' = some v_l := by rw [← State.lookup_append hlook_s vh', hlook_l]
          have hv_eq : v_l = v_r := by
            have hr : u.lookup vh' = some v_r := by rw [← State.lookup_append hlook₁_s vh', hd₁]
            injection hu_look.symm.trans hr
          subst hv_eq
          obtain ⟨u', hu_upd, _⟩ := Val.update_lookup_self u vh' hu_look (.loanMut ℓ τ)
          have hupd_a0 : S_a.Ω.update h₀ (.borrowMut ℓ₀ u') = some Ω'_a := by
            rw [State.update_append hlook_s vh' hu_upd] at hupd_a; simpa [State.update, hlook] using hupd_a
          have hupd_10 : S_a.Ω.update h₀ (.borrowMut ℓ₁ u') = some Ω'_1 := by
            rw [State.update_append hlook₁_s vh' hu_upd] at hupd'_1
            simpa [State.update, hlook₁, State.update_idem hupd] using hupd'_1
          have hne_x0 := State.root_ne_id_of_lookup_of_eq_none hlook hx_a
          have hlook' : (Ω'_a.set (.var x) (.borrowMut ℓ v_l)).lookup h₀ = some (.borrowMut ℓ₀ u') := by
            rw [State.lookup_set_ne_root _ _ hne_x0, State.lookup_of_update hupd_a0]
          have hupd' : (Ω'_a.set (.var x) (.borrowMut ℓ v_l)).update h₀ (.borrowMut ℓ₁ u') =
              some (Ω'_1.set (.var x) (.borrowMut ℓ v_l)) := by
            rw [State.update_set_ne_root _ _ _ hne_x0, State.update_idem hupd_a0, hupd_10]; rfl
          obtain ⟨hw?, hev'⟩ := EvalHoleOrVal.exists_of_wf_mb (v := u') hL_wf h₀
            (fun _ hb => containsBorrowShrRes_of_lookup hlook' hb)
          refine ⟨(S_a.ρ.setOpt (progVar x) hv_a?).setOpt (anonVar u₀) hw?, ?_,
            (((AgreeSymBack_mb.refl S_a.ρ).setOpt_progVar_right x hv_a?).setOpt_anonVar u₀ hv? hw?).setOpt_progVar_left x hv_b?⟩
          rw [hset_comm]
          exact .reborrowMutBorrow hlook' hfreshLoan' hupd' hfreshAnon' hev'
            ((Val.update_sizeof_eq hu_look hu_upd (by simp [Val.sizeof, _hsz_l])).trans hsize) huniq₀
            (eqUpToRegions_stateValTy_iff.mpr ((Val.update_ty_eqUpToRegions hu_look hu_upd hty_r.symm).trans
              (eqUpToRegions_stateValTy_iff.mp hty)))
      · obtain ⟨hv_eq, _, _, hlook', hupd'⟩ :=
          mutBorrow_disjoint_comm hx_a hlook_l hupd_a hd₁ hupd'_1 hlook hupd ⟨hp₀, hp⟩
        subst hv_eq
        obtain ⟨hw?, hev'⟩ := EvalHoleOrVal.exists_of_wf_mb (v := u) hL_wf h₀
          (fun _ hb => containsBorrowShrRes_of_lookup hlook' hb)
        refine ⟨(S_a.ρ.setOpt (progVar x) hv_a?).setOpt (anonVar u₀) hw?, ?_,
          (((AgreeSymBack_mb.refl S_a.ρ).setOpt_progVar_right x hv_a?).setOpt_anonVar u₀ hv? hw?).setOpt_progVar_left x hv_b?⟩
        rw [hset_comm]
        exact .reborrowMutBorrow hlook' hfreshLoan' hupd' hfreshAnon' hev' hsize huniq₀
          (by simpa [stateValTy_eq] using hty)
  | @reborrowSharedLoan S_a Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ u v_keep v_fresh splits absId regions hv?
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    refine finish_mutBorrow_step
      (.reborrowSharedLoan (regions := regions) hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut
        hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits)
      hS_l hres_r hlook_l hlook_r _hvalid_l hvalid_r hfresh_r hupd_r _hsz_l hsz_r hty_r
      (max (ℓ₀ + 1) (max (ℓ₁ + 1) (max (u.maxLoan + 1) (List.maxSnd splits))))
      fun _ hroot hnotAbs hnotShr ℓ _ _ hbound Ω'_a Ω''_b hupd_a _ x hv_a? _ hx_a hx_b hne_hx hne_xp _ _ hwrap_a hwrap_b hf_L => ?_
    dsimp only [EnvState.lookup, EnvState.stepTo] at hlook hlook_l hlook_r hx_b hwrap_b
    have hne_l₀ : ℓ₀ ≠ ℓ := Nat.ne_of_lt (Nat.le_trans (Nat.le_max_left _ _) hbound)
    have hmax₁ := Nat.le_trans (Nat.le_max_right _ _) hbound
    have hne_l₁ : ℓ₁ ≠ ℓ := Nat.ne_of_lt (Nat.le_trans (Nat.le_max_left _ _) hmax₁)
    have hmax₂ := Nat.le_trans (Nat.le_max_right _ _) hmax₁
    have hu_max : u.maxLoan < ℓ := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_max_left _ _) hmax₂)
    have hmax_splits : List.maxSnd splits ≤ ℓ := Nat.le_trans (Nat.le_max_right _ _) hmax₂
    have hx₃ : Ω₃ (.var x) = none := hx_b
    have hd₃ : Ω₃.lookup h = some v_r := State.lookup_eq_of_root_id (Ω₁ := Ω₃) hroot hlook_r rfl
    obtain ⟨Ω'_3, hupd'_3, _⟩ := State.update_lookup_self_of_not_insideAbs hnotAbs hd₃ (.loanMut ℓ τ)
    have hwrap_3 : (Ω₃.set (.var x) v_r).wrapBorrowMutHole x h ℓ τ = Ω'_3.set (.var x) (.borrowMut ℓ v_r) := by
      have hs : (Ω₃.set (.var x) v_r).update h (.loanMut ℓ τ) = some (Ω'_3.set (.var x) v_r) := by
        rw [State.update_set_ne_root _ _ _ hne_hx, hupd'_3]; rfl
      rw [State.wrapBorrowMutHole_eq_of_update hroot (State.set_self _ _ _) hs, State.set_set_self]
    have hR_eq : Ω''_b.set (.var x) (.borrowMut ℓ v_r) = (Ω'_3.set (.var x) (.borrowMut ℓ v_r)).pushAbs
        { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] } := by
      rw [← hwrap_b, ← hwrap_3]; rfl
    have hx₂ : Ω₂ (.var x) = none := hrewSplits.eq_none_mb hx₃
    obtain ⟨u₂, hd₂, _⟩ := State.lookup_refinesAtHole_of_rewriteBorrowShrList hnotShr hrewSplits hd₃
    obtain ⟨Ω'_2, hupd'_2, _⟩ := State.update_lookup_self_of_not_insideAbs hnotAbs hd₂ (.loanMut ℓ τ)
    have hdisj := Hole.disjoint_of_canTakeMutBor_mb hnotShr hlook hlook_l _hvalid_l (.inr ⟨ℓ₀, u, rfl⟩)
    have hd₁ : Ω₁.lookup h = some v_l := by rw [State.lookup_of_update_disjoint hdisj hupd, hlook_l]
    obtain ⟨Ω'_1, hupd'_1, _⟩ := State.update_lookup_self_of_not_insideAbs hnotAbs hd₁ (.loanMut ℓ τ)
    obtain ⟨_, hne_x0, _, hlook', hupd'⟩ := mutBorrow_disjoint_comm hx_a hlook_l hupd_a hd₁ hupd'_1 hlook hupd hdisj
    have hwrap_1 : (Ω₁.set (.var x) v_l).wrapBorrowMutHole x h ℓ τ = Ω'_1.set (.var x) (.borrowMut ℓ v_l) := by
      have hs : (Ω₁.set (.var x) v_l).update h (.loanMut ℓ τ) = some (Ω'_1.set (.var x) v_l) := by
        rw [State.update_set_ne_root _ _ _ hne_hx, hupd'_1]; rfl
      rw [State.wrapBorrowMutHole_eq_of_update hroot (State.set_self _ _ _) hs, State.set_set_self]
    have hnoLoanShr' : ¬ (Ω'_1.set (.var x) (.borrowMut ℓ v_l)).containsLoanShr ℓ₀ := by
      rw [← hwrap_1]
      refine State.not_containsLoanShr_wrapBorrowMutHole (fun hc => hnoLoanShr ?_) x hroot ℓ τ
      rcases hc with ⟨id', w, hi, hw⟩ | hB
      · by_cases hy : id' = .var x
        · subst hy; rw [State.set_self] at hi; injection hi with e; subst e
          exact State.containsLoanShr_of_lookup_not_insideAbs hnotAbs hd₁ hw
        · rw [State.set_ne _ _ hy] at hi; exact .inl ⟨id', w, hi, hw⟩
      · exact .inr hB
    have hag₀ := AgreeExceptPV.refl x hv_a? S_a.ρ
    have heval' := heval.transport_mb (hlook'.trans hlook.symm) rfl (evalHolePrev?_agreeExceptPV hag₀ hne_x0)
      (fun ℓ' _ hf => (hf_L ℓ').trans hf) hag₀.lookup?_symVar
    have hnoMut' : Ω'_1.set (.var x) (.borrowMut ℓ v_l) = Ω'_2.set (.var x) (.borrowMut ℓ u₂) ∨
        (¬ (Ω'_2.set (.var x) (.borrowMut ℓ u₂)).containsBorrowShrRes ℓ₀ →
          (Ω'_2.set (.var x) (.borrowMut ℓ u₂)).FreshLoan ℓ₀) := by
      rcases hnoMut with rfl | hfn
      · rw [hd₁] at hd₂; injection hd₂ with e; subst e
        rw [hupd'_1] at hupd'_2; injection hupd'_2 with e; subst e; left; rfl
      · right; intro hnoBor'
        have hf₂ := hfn fun hc => hnoBor' (State.containsBorrowShrRes_of_mutBorrow_mb hne_xp hroot hx₂ hd₂ hupd'_2 hc)
        have hs₂ : (Ω₂.set (.var x) u₂).update h (.loanMut ℓ τ) = some (Ω'_2.set (.var x) u₂) := by
          rw [State.update_set_ne_root _ _ _ hne_hx, hupd'_2]; rfl
        rw [← State.set_set_self Ω'_2 (.var x) u₂ (.borrowMut ℓ u₂),
          ← State.wrapBorrowMutHole_eq_of_update hroot (State.set_self _ _ _) hs₂]
        exact (State.FreshLoan.set_of_false hf₂ (.var x)
          (hf₂.containsLoan_false_of_lookup hd₂)).wrapBorrowMutHole_ne hne_l₀ x hroot τ
    refine ⟨(bindValSymsOptEnv v_fresh hv? (S_a.ρ.setOpt (progVar x) hv_a?)).set
        (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))), ?_,
      ((bindValSymsEnv_agreeExceptPV v_fresh _ hag₀).set_ne (progVar_ne_backVar x absId).symm _).toAgreeSymBack⟩
    rw [hR_eq]
    exact .reborrowSharedLoan hlook'
      (hpart.mono_freshSym fun _ hf => by rw [← hwrap_a]; exact (hf.set_lookup_mb hlook_l x).wrapBorrowMutHole x hroot ℓ τ)
      (by rw [← hwrap_a]; exact (State.FreshLoan.set_of_false hfreshLoan (.var x)
        (hfreshLoan.containsLoan_false_of_lookup hlook_l)).wrapBorrowMutHole_ne hne_l₁ x hroot τ)
      (by rw [← hwrap_a]; exact hfreshAbs)
      hupd' hnoLoanShr' (hrew.comm_mutBorrow hnotAbs hnotShr hx₂ hd₁ hupd'_1 hd₂ hupd'_2) heval' hnoMut' hnodupInner
      (reborrowShared_uniqInner_mb hroot hnotAbs hx_a hlook_l hupd_a hlook hdisj hu_max huniqInner)
      (by rw [← hwrap_a]; exact huniq)
      (fun q hq => by
        rw [← hwrap_a]
        exact (State.FreshLoan.set_of_false (hfreshSplits q hq) (.var x)
          ((hfreshSplits q hq).containsLoan_false_of_lookup hlook_l)).wrapBorrowMutHole_ne
          (Nat.ne_of_lt (Nat.lt_of_lt_of_le (List.lt_maxSnd hq) hmax_splits)) x hroot τ)
      hneSplits hnodupSplits (hrewSplits.comm_mutBorrow hnotAbs hnotShr hx₃ hd₂ hupd'_2 hd₃ hupd'_3)
  | @reborrowSharedBorrow S_a Ω₁ Ω₂ Ω_r h_loan ℓ₀ ℓ₁ u v_keep v_fresh splits absId regions hv?
      hloan hpart hfreshLoan hfreshAbs hupd hrew heval hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    refine finish_mutBorrow_step
      (.reborrowSharedBorrow (regions := regions) hloan hpart hfreshLoan hfreshAbs hupd hrew heval
        hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits)
      hS_l hres_r hlook_l hlook_r _hvalid_l hvalid_r hfresh_r hupd_r _hsz_l hsz_r hty_r
      (max (ℓ₁ + 1) (max (u.maxLoan + 1) (List.maxSnd splits)))
      fun _ hroot hnotAbs hnotShr ℓ _ _ hbound Ω'_a Ω''_b hupd_a _ x hv_a? _ hx_a hx_b hne_hx _ _ _ hwrap_a hwrap_b hf_L => ?_
    dsimp only [EnvState.lookup, EnvState.stepTo] at hloan hlook_l hlook_r hx_b hwrap_b
    have hne_l₁ : ℓ₁ ≠ ℓ := Nat.ne_of_lt (Nat.le_trans (Nat.le_max_left _ _) hbound)
    have hmax₁ := Nat.le_trans (Nat.le_max_right _ _) hbound
    have hu_max : u.maxLoan < ℓ := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_max_left _ _) hmax₁)
    have hmax_splits : List.maxSnd splits ≤ ℓ := Nat.le_trans (Nat.le_max_right _ _) hmax₁
    have hx_r : Ω_r (.var x) = none := hx_b
    have hd_r : Ω_r.lookup h = some v_r := State.lookup_eq_of_root_id (Ω₁ := Ω_r) hroot hlook_r rfl
    obtain ⟨Ω'_r3, hupd'_r3, _⟩ := State.update_lookup_self_of_not_insideAbs hnotAbs hd_r (.loanMut ℓ τ)
    have hwrap_r3 : (Ω_r.set (.var x) v_r).wrapBorrowMutHole x h ℓ τ = Ω'_r3.set (.var x) (.borrowMut ℓ v_r) := by
      have hs : (Ω_r.set (.var x) v_r).update h (.loanMut ℓ τ) = some (Ω'_r3.set (.var x) v_r) := by
        rw [State.update_set_ne_root _ _ _ hne_hx, hupd'_r3]; rfl
      rw [State.wrapBorrowMutHole_eq_of_update hroot (State.set_self _ _ _) hs, State.set_set_self]
    have hR_eq : Ω''_b.set (.var x) (.borrowMut ℓ v_r) = (Ω'_r3.set (.var x) (.borrowMut ℓ v_r)).pushAbs
        { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] } := by
      rw [← hwrap_b, ← hwrap_r3]; rfl
    have hx₂ : Ω₂ (.var x) = none := hrewSplits.eq_none_mb hx_r
    obtain ⟨u₂, hd₂, _⟩ := State.lookup_refinesAtHole_of_rewriteBorrowShrList hnotShr hrewSplits hd_r
    obtain ⟨Ω'_2, hupd'_2, _⟩ := State.update_lookup_self_of_not_insideAbs hnotAbs hd₂ (.loanMut ℓ τ)
    have hdisj := Hole.disjoint_of_canTakeMutBor_mb hnotShr hloan hlook_l _hvalid_l (.inr ⟨ℓ₀, u, rfl⟩)
    have hd₁ : Ω₁.lookup h = some v_l := by rw [State.lookup_of_update_disjoint hdisj hupd, hlook_l]
    obtain ⟨Ω'_1, hupd'_1, _⟩ := State.update_lookup_self_of_not_insideAbs hnotAbs hd₁ (.loanMut ℓ τ)
    obtain ⟨_, hne_x0, _, hloan', hupd'⟩ := mutBorrow_disjoint_comm hx_a hlook_l hupd_a hd₁ hupd'_1 hloan hupd hdisj
    have hag₀ := AgreeExceptPV.refl x hv_a? S_a.ρ
    have heval' := heval.transport_mb (hloan'.trans hloan.symm) rfl (evalHolePrev?_agreeExceptPV hag₀ hne_x0)
      (fun ℓ' _ hf => (hf_L ℓ').trans hf) hag₀.lookup?_symVar
    refine ⟨(bindValSymsOptEnv v_fresh hv? (S_a.ρ.setOpt (progVar x) hv_a?)).set
        (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))), ?_,
      ((bindValSymsEnv_agreeExceptPV v_fresh _ hag₀).set_ne (progVar_ne_backVar x absId).symm _).toAgreeSymBack⟩
    rw [hR_eq]
    exact .reborrowSharedBorrow hloan'
      (hpart.mono_freshSym fun _ hf => by rw [← hwrap_a]; exact (hf.set_lookup_mb hlook_l x).wrapBorrowMutHole x hroot ℓ τ)
      (by rw [← hwrap_a]; exact (State.FreshLoan.set_of_false hfreshLoan (.var x)
        (hfreshLoan.containsLoan_false_of_lookup hlook_l)).wrapBorrowMutHole_ne hne_l₁ x hroot τ)
      (by rw [← hwrap_a]; exact hfreshAbs)
      hupd' (hrew.comm_mutBorrow hnotAbs hnotShr hx₂ hd₁ hupd'_1 hd₂ hupd'_2) heval' hnodupInner
      (reborrowShared_uniqInner_mb hroot hnotAbs hx_a hlook_l hupd_a hloan hdisj hu_max huniqInner)
      (by rw [← hwrap_a]; exact huniq)
      (fun q hq => by
        rw [← hwrap_a]
        exact (State.FreshLoan.set_of_false (hfreshSplits q hq) (.var x)
          ((hfreshSplits q hq).containsLoan_false_of_lookup hlook_l)).wrapBorrowMutHole_ne
          (Nat.ne_of_lt (Nat.lt_of_lt_of_le (List.lt_maxSnd hq) hmax_splits)) x hroot τ)
      hneSplits hnodupSplits (hrewSplits.comm_mutBorrow hnotAbs hnotShr hx_r hd₂ hupd'_2 hd_r hupd'_r3)



end LeanDev.LLBCSharp
