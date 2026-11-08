import LeanDev.LLBCSharp.LLBCPlus.MatchBranch
import LeanDev.LLBCSharp.LLBCPlus.CopyEval
import LeanDev.LLBCSharp.LLBCPlus.CopyAgree

namespace LeanDev.LLBCSharp

/-! ### Part 2: `CopyVal` Lifting and `copy_preserves_holds` -/


private theorem Val.containsLoan_of_containsBorrowShrRes_priv {v : Val} {ℓ : Loan}
    (h : v.containsBorrowShrRes ℓ = Bool.true) : v.containsLoan ℓ = Bool.true := by
  induction v with
  | borrowShr _ | borrowRes _ => exact h
  | lit _ | bot _ | loanMut _ _ | sym _ _ | ignored _ => simp [Val.containsBorrowShrRes] at h
  | left _ _ ih | right _ _ ih => exact ih h
  | borrowMut _ _ ih | loanShr _ _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_true]; exact Or.inr (ih h)
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at h
    simp only [Val.containsLoan, Bool.or_eq_true]; exact h.imp ih₀ ih₁

private theorem RegionAbs.containsLoan_of_containsBorrowShrRes_priv {A : RegionAbs} {ℓ : Loan}
    (h : A.containsBorrowShrRes ℓ = Bool.true) : A.containsLoan ℓ = Bool.true := by
  obtain ⟨v, hv, hbr⟩ := List.any_eq_true.mp h
  exact List.any_eq_true.mpr ⟨v, hv, Val.containsLoan_of_containsBorrowShrRes_priv hbr⟩

private theorem State.containsLoan_of_containsBorrowShrRes_priv {Ω : State} {ℓ : Loan}
    (h : Ω.containsBorrowShrRes ℓ) : Ω.containsLoan ℓ := by
  rcases h with ⟨id, v, hid, hv⟩ | ⟨A, hA, hAbr⟩
  · exact Or.inl ⟨id, v, hid, Val.containsLoan_of_containsBorrowShrRes_priv hv⟩
  · exact Or.inr ⟨A, hA, RegionAbs.containsLoan_of_containsBorrowShrRes_priv hAbr⟩

private theorem State.FreshLoan.set_of_false {Ω : State} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) (id : Ident) {v : Val} (hv : v.containsLoan ℓ = Bool.false) :
    (Ω.set id v).FreshLoan ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook; rw [hv] at hcon; cases hcon
    · exact hfresh (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hfresh (Or.inr ⟨A, hA, hcon⟩)

theorem State.FreshSym.set_of_false {Ω : State} {σ : SymId}
    (hfresh : Ω.FreshSym σ) (id : Ident) {v : Val} (hv : v.containsSym σ = Bool.false) :
    (Ω.set id v).FreshSym σ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook; rw [hv] at hcon; cases hcon
    · exact hfresh (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hfresh (Or.inr ⟨A, hA, hcon⟩)

theorem State.not_containsBorrowShrRes_set_of_false {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsBorrowShrRes ℓ) (id : Ident) {v : Val}
    (hv : v.containsBorrowShrRes ℓ = Bool.false) :
    ¬ (Ω.set id v).containsBorrowShrRes ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook; rw [hv] at hcon; cases hcon
    · exact hno (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

theorem State.not_containsLoanShr_set_of_false {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanShr ℓ) (id : Ident) {v : Val}
    (hv : v.containsLoanShr ℓ = Bool.false) :
    ¬ (Ω.set id v).containsLoanShr ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook; rw [hv] at hcon; cases hcon
    · exact hno (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

theorem State.not_containsLoanMut_set_of_false {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanMut ℓ) (id : Ident) {v : Val}
    (hv : v.containsLoanMut ℓ = Bool.false) :
    ¬ (Ω.set id v).containsLoanMut ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook; rw [hv] at hcon; cases hcon
    · exact hno (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

theorem State.not_containsBorrowMut_set_of_false {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsBorrowMut ℓ) (id : Ident) {v : Val}
    (hv : v.containsBorrowMut ℓ = Bool.false) :
    ¬ (Ω.set id v).containsBorrowMut ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook; rw [hv] at hcon; cases hcon
    · exact hno (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

theorem State.containsBorrowShrRes_set_of_none_priv {Ω : State} {id : Ident} {v : Val} {ℓ : Loan}
    (hnone : Ω id = none) (h : Ω.containsBorrowShrRes ℓ) :
    (Ω.set id v).containsBorrowShrRes ℓ := by
  rcases h with ⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩
  · have hne : id' ≠ id := fun e => by rw [e, hnone] at hlook; cases hlook
    exact Or.inl ⟨id', w, (State.set_ne Ω v hne).trans hlook, hcon⟩
  · exact Or.inr ⟨A, hA, hcon⟩

theorem State.ValidSubstLoan.set_of_copyVal {Ω : State} {id : Ident} {v : Val} {ℓ : Loan}
    (hnone : Ω id = none)
    (hlm_no : v.containsLoanMut ℓ = Bool.false)
    (hbm_no : v.containsBorrowMut ℓ = Bool.false)
    (hls_no : v.containsLoanShr ℓ = Bool.false)
    (hbr_imp : ¬ Ω.containsBorrowShrRes ℓ → v.containsBorrowShrRes ℓ = Bool.false)
    (hvalid : Ω.ValidSubstLoan ℓ) :
    (Ω.set id v).ValidSubstLoan ℓ := by
  have hv_cnt : v.countBorrowMut ℓ = 0 := Val.countBorrowMut_eq_zero_of_containsBorrowMut_false hbm_no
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

theorem State.FreshSym.containsSym_false_of_lookup_priv {Ω : State} {σ : SymId}
    (hfresh : Ω.FreshSym σ) {h : Hole} {u : Val} (hlook : Ω.lookup h = some u) :
    u.containsSym σ = Bool.false := by
  cases hc : u.containsSym σ
  · rfl
  · exact False.elim (hfresh (State.containsSym_of_lookup_any hlook hc))

theorem State.env_containsSym_of_lookup_root_id {Ω : State} {h : Hole} {id : Ident} {v : Val} {σ : SymId}
    (hroot : h.root = .id id)
    (hlook : Ω.lookup h = some v)
    (hcon : v.containsSym σ = Bool.true) :
    ∃ u, Ω id = some u ∧ u.containsSym σ = Bool.true := by
  induction h generalizing v with
  | id i =>
    injection hroot with hi; subst hi
    exact ⟨v, hlook, hcon⟩
  | abs _ _ => cases hroot
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals
      rename_i hmatch; cases hlook
      exact ih hroot hmatch (by simp [Val.containsSym, hcon])

theorem State.env_containsSym_of_update_not_insideAbs
    {Ω Ω' : State} {h : Hole} {w u' : Val} {id : Ident} {σ : SymId}
    (hnotAbs : h.insideAbs = Bool.false)
    (hupd : Ω.update h w = some Ω')
    (hlook' : Ω' id = some u')
    (hcon' : u'.containsSym σ = Bool.true) :
    (∃ id₀ u₀, Ω id₀ = some u₀ ∧ u₀.containsSym σ = Bool.true) ∨ w.containsSym σ = Bool.true := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    simp only [State.set_apply] at hlook'
    split at hlook'
    · cases hlook'; exact Or.inr hcon'
    · exact Or.inl ⟨id, u', hlook', hcon'⟩
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h₀ δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    obtain ⟨id₀, hroot₀⟩ := Hole.root_eq_id_of_not_insideAbs hnotAbs
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    · rename_i v₀ v₁ hmatch
      rcases ih hnotAbs hupd hlook' with hΩ | hw
      · exact Or.inl hΩ
      · simp only [Val.containsSym, Bool.or_eq_true] at hw
        rcases hw with h₁ | h₂
        · exact Or.inr h₁
        · obtain ⟨u₀, hu₀, hcon₀⟩ := State.env_containsSym_of_lookup_root_id (σ := σ) hroot₀ hmatch
            (by simp [Val.containsSym, h₂])
          exact Or.inl ⟨id₀, u₀, hu₀, hcon₀⟩
    · rename_i v₀ v₁ hmatch
      rcases ih hnotAbs hupd hlook' with hΩ | hw
      · exact Or.inl hΩ
      · simp only [Val.containsSym, Bool.or_eq_true] at hw
        rcases hw with h₁ | h₂
        · obtain ⟨u₀, hu₀, hcon₀⟩ := State.env_containsSym_of_lookup_root_id (σ := σ) hroot₀ hmatch
            (by simp [Val.containsSym, h₁])
          exact Or.inl ⟨id₀, u₀, hu₀, hcon₀⟩
        · exact Or.inr h₂
    · simpa [Val.containsSym] using ih hnotAbs hupd hlook'
    · simpa [Val.containsSym] using ih hnotAbs hupd hlook'
    · simpa [Val.containsSym] using ih hnotAbs hupd hlook'
    · simpa [Val.containsSym] using ih hnotAbs hupd hlook'

theorem State.FreshSym.of_update_not_insideAbs {Ω Ω' : State} {h : Hole} {w : Val} {σ : SymId}
    (hnotAbs : h.insideAbs = Bool.false)
    (hupd : Ω.update h w = some Ω')
    (hfresh : Ω.FreshSym σ)
    (hw : w.containsSym σ = Bool.false) :
    Ω'.FreshSym σ := by
  have habs : Ω'.abs = Ω.abs := State.update_abs_eq_of_not_insideAbs hnotAbs hupd
  rintro (⟨id, u', hlook', hcon'⟩ | ⟨A, hA, hcon⟩)
  · rcases State.env_containsSym_of_update_not_insideAbs hnotAbs hupd hlook' hcon' with
      ⟨id₀, u₀, hu₀, hcon₀⟩ | hw_con
    · exact hfresh (Or.inl ⟨id₀, u₀, hu₀, hcon₀⟩)
    · rw [hw] at hw_con; cases hw_con
  · rw [habs] at hA
    exact hfresh (Or.inr ⟨A, hA, hcon⟩)

theorem StateRelEnv.of_update_self_priv {S_cur : EnvState} {Ω_next : State} {h : Hole} {u : Val}
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : S_cur.lookup h = some u)
    (hupd : S_cur.Ω.update h u = some Ω_next) :
    StateRelEnv S_cur (S_cur.stepTo Ω_next S_cur.ρ) := by
  rw [State.update_self_of_lookup_not_insideAbs hnotAbs hlook] at hupd
  injection hupd with hEq
  subst hEq
  exact .refl _

abbrev StateRel.of_update_self_priv := @StateRelEnv.of_update_self_priv

theorem Val.exists_lookup_sym_of_containsSym {w : Val} {σ : SymId}
    (hc : w.containsSym σ = Bool.true) :
    ∃ vh τ, w.lookup vh = some (.sym σ τ) := by
  induction w with
  | sym σ' τ =>
    simp only [Val.containsSym, beq_iff_eq] at hc
    subst hc
    exact ⟨.here, τ, rfl⟩
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    simp [Val.containsSym] at hc
  | left v _ ih =>
    obtain ⟨vh, τ, hlook⟩ := ih hc
    exact ⟨Hole.ValHole.prepend .left vh, τ, by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook⟩
  | right v _ ih =>
    obtain ⟨vh, τ, hlook⟩ := ih hc
    exact ⟨Hole.ValHole.prepend .right vh, τ, by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook⟩
  | borrowMut _ v ih =>
    obtain ⟨vh, τ, hlook⟩ := ih hc
    exact ⟨Hole.ValHole.prepend .borrowMut vh, τ, by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook⟩
  | loanShr _ v ih =>
    obtain ⟨vh, τ, hlook⟩ := ih hc
    exact ⟨Hole.ValHole.prepend .loanShr vh, τ, by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsSym, Bool.or_eq_true] at hc
    rcases hc with hc₀ | hc₁
    · obtain ⟨vh, τ, hlook⟩ := ih₀ hc₀
      exact ⟨Hole.ValHole.prepend .fst vh, τ, by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook⟩
    · obtain ⟨vh, τ, hlook⟩ := ih₁ hc₁
      exact ⟨Hole.ValHole.prepend .snd vh, τ, by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook⟩

theorem Hole.disjoint_of_lookup_atomic_ne {Ω : State} {h₁ h₂ : Hole} {u₁ u₂ : Val}
    (hlook₁ : Ω.lookup h₁ = some u₁) (hlook₂ : Ω.lookup h₂ = some u₂)
    (hat₁ : u₁.IsAtomic) (hat₂ : u₂.IsAtomic)
    (hne : u₁ ≠ u₂) :
    h₁.Disjoint h₂ := by
  refine ⟨?_, ?_⟩
  · intro hp
    obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rw [State.lookup_append hlook₁ vh] at hlook₂
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic hat₁ hlook₂
    exact hne hEq.symm
  · intro hp
    obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rw [State.lookup_append hlook₂ vh] at hlook₁
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic hat₂ hlook₁
    exact hne hEq

theorem RewriteBorrowShrRes.lookup_sym_preserve {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) {h_sym : Hole} {σ : SymId} {τ : Ty}
    (hlook : Ω₁.lookup h_sym = some (.sym σ τ)) :
    Ω₂.lookup h_sym = some (.sym σ τ) := by
  induction hrew with
  | refl => exact hlook
  | stepShr _ hlook_b hupd_b _ ih =>
    have hdisj := Hole.disjoint_of_lookup_atomic_ne hlook_b ih
      (Val.isAtomic_borrowShr ℓ₀) (Val.isAtomic_sym σ τ) (by intro h; cases h)
    rw [State.lookup_of_update_disjoint hdisj hupd_b]
    exact ih
  | stepRes _ hlook_b hupd_b _ ih =>
    have hdisj := Hole.disjoint_of_lookup_atomic_ne hlook_b ih
      (Val.isAtomic_borrowRes ℓ₀) (Val.isAtomic_sym σ τ) (by intro h; cases h)
    rw [State.lookup_of_update_disjoint hdisj hupd_b]
    exact ih

theorem RewriteBorrowShr.lookup_sym_preserve {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) {h_sym : Hole} {σ : SymId} {τ : Ty}
    (hlook : Ω₁.lookup h_sym = some (.sym σ τ)) :
    Ω₂.lookup h_sym = some (.sym σ τ) := by
  induction hrew with
  | refl => exact hlook
  | step _ hlook_b hupd_b _ ih =>
    have hdisj := Hole.disjoint_of_lookup_atomic_ne hlook_b ih
      (Val.isAtomic_borrowShr ℓ₀) (Val.isAtomic_sym σ τ) (by intro h; cases h)
    rw [State.lookup_of_update_disjoint hdisj hupd_b]
    exact ih

theorem RewriteBorrowShrList.lookup_sym_preserve {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) {h_sym : Hole} {σ : SymId} {τ : Ty}
    (hlook : Ω₁.lookup h_sym = some (.sym σ τ)) :
    Ω₂.lookup h_sym = some (.sym σ τ) := by
  induction hrew with
  | nil => exact hlook
  | cons hstep _ ih => exact ih (hstep.lookup_sym_preserve hlook)

theorem State.containsSym_pushAbs_of_containsSym {Ω : State} {A : RegionAbs} {σ : SymId}
    (h : Ω.containsSym σ) : (Ω.pushAbs A).containsSym σ := by
  rcases h with ⟨id, v, hid, hv⟩ | ⟨B, hB, hBs⟩
  · exact Or.inl ⟨id, v, hid, hv⟩
  · exact Or.inr ⟨B, List.mem_append_left _ hB, hBs⟩

theorem SharedReborrowVal.set_of_not_containsSym_fresh {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) (id : Ident) {u : Val}
    (hno : ∀ σ : SymId, v_f.containsSym σ = Bool.true → u.containsSym σ = Bool.false) :
    SharedReborrowVal (Ω.set id u) v v_k v_f splits := by
  induction h with
  | lit l => exact .lit l
  | borrowShr ℓ τ => exact .borrowShr ℓ τ
  | @sym _ σ _ hplain hfs hsize hty =>
    exact .sym hplain (State.FreshSym.set_of_false hfs id (hno σ (by simp [Val.containsSym]))) hsize hty
  | left τ _ ih =>
    exact .left τ (ih fun σ hc => hno σ (by simpa [Val.containsSym] using hc))
  | right τ _ ih =>
    exact .right τ (ih fun σ hc => hno σ (by simpa [Val.containsSym] using hc))
  | pair _ _ hdisj ih₁ ih₂ =>
    exact .pair
      (ih₁ fun σ hc => hno σ (by simp [Val.containsSym, hc]))
      (ih₂ fun σ hc => hno σ (by simp [Val.containsSym, hc]))
      hdisj
  | loanShr_keep _ ih =>
    exact .loanShr_keep (ih hno)
  | loanShr_fresh _ ih =>
    exact .loanShr_fresh (ih fun σ hc => hno σ (by simpa [Val.containsSym] using hc))
  | loanShr_split_keep _ ih =>
    exact .loanShr_split_keep (ih fun σ hc => hno σ (by simpa [Val.containsSym] using hc))
  | loanShr_split_fresh _ ih =>
    exact .loanShr_split_fresh (ih fun σ hc => hno σ (by simpa [Val.containsSym] using hc))

inductive ValCopyLoanRel (R : Loan → Loan → Prop) : Val → Val → Prop where
  | lit (l : Lit) : ValCopyLoanRel R (.lit l) (.lit l)
  | sym (σ : SymId) (τ : Ty) : ValCopyLoanRel R (.sym σ τ) (.sym σ τ)
  | borrowShr {ℓ_l ℓ_r : Loan} (τ : Ty) (hR : R ℓ_l ℓ_r) :
      ValCopyLoanRel R (.borrowShr ℓ_l τ) (.borrowShr ℓ_r τ)
  | left {u₀ w₀ : Val} (τ₁ : Ty) (h : ValCopyLoanRel R u₀ w₀) :
      ValCopyLoanRel R (.left u₀ τ₁) (.left w₀ τ₁)
  | right {u₀ w₀ : Val} (τ₀ : Ty) (h : ValCopyLoanRel R u₀ w₀) :
      ValCopyLoanRel R (.right u₀ τ₀) (.right w₀ τ₀)
  | pair {u₀ w₀ u₁ w₁ : Val} (h₀ : ValCopyLoanRel R u₀ w₀) (h₁ : ValCopyLoanRel R u₁ w₁) :
      ValCopyLoanRel R (.pair u₀ u₁) (.pair w₀ w₁)

theorem ValCopyLoanRel.eq_of_imp_eq {R : Loan → Loan → Prop} {u w : Val}
    (h : ValCopyLoanRel R u w) (himp : ∀ ℓ_l ℓ_r, R ℓ_l ℓ_r → ℓ_l = ℓ_r) : w = u := by
  induction h with
  | lit _ | sym _ _ => rfl
  | borrowShr _ hR => rw [himp _ _ hR]
  | left _ _ ih | right _ _ ih => rw [ih]
  | pair _ _ ih₀ ih₁ => rw [ih₀, ih₁]

theorem ValCopyLoanRel.containsSym_eq {R : Loan → Loan → Prop} {u w : Val}
    (h : ValCopyLoanRel R u w) (σ : SymId) : w.containsSym σ = u.containsSym σ := by
  induction h with
  | lit _ | sym _ _ | borrowShr _ _ => rfl
  | left _ _ ih | right _ _ ih => simpa [Val.containsSym] using ih
  | pair _ _ ih₀ ih₁ => simp [Val.containsSym, ih₀, ih₁]

theorem ValCopyLoanRel.containsLoanShr_false_left {R : Loan → Loan → Prop} {u w : Val}
    (h : ValCopyLoanRel R u w) (ℓ : Loan) : u.containsLoanShr ℓ = Bool.false := by
  induction h with
  | lit _ | sym _ _ | borrowShr _ _ => rfl
  | left _ _ ih | right _ _ ih => simpa [Val.containsLoanShr] using ih
  | pair _ _ ih₀ ih₁ => simp [Val.containsLoanShr, ih₀, ih₁]

theorem ValCopyLoanRel.containsLoanMut_false_left {R : Loan → Loan → Prop} {u w : Val}
    (h : ValCopyLoanRel R u w) (ℓ : Loan) : u.containsLoanMut ℓ = Bool.false := by
  induction h with
  | lit _ | sym _ _ | borrowShr _ _ => rfl
  | left _ _ ih | right _ _ ih => simpa [Val.containsLoanMut] using ih
  | pair _ _ ih₀ ih₁ => simp [Val.containsLoanMut, ih₀, ih₁]

theorem ValCopyLoanRel.containsBorrowMut_false_left {R : Loan → Loan → Prop} {u w : Val}
    (h : ValCopyLoanRel R u w) (ℓ : Loan) : u.containsBorrowMut ℓ = Bool.false := by
  induction h with
  | lit _ | sym _ _ | borrowShr _ _ => rfl
  | left _ _ ih | right _ _ ih => simpa [Val.containsBorrowMut] using ih
  | pair _ _ ih₀ ih₁ => simp [Val.containsBorrowMut, ih₀, ih₁]

theorem ValCopyLoanRel.containsLoan_eq_containsBorrowShrRes_right {R : Loan → Loan → Prop} {u w : Val}
    (h : ValCopyLoanRel R u w) (ℓ : Loan) : w.containsLoan ℓ = w.containsBorrowShrRes ℓ := by
  induction h with
  | lit _ | sym _ _ | borrowShr _ _ => rfl
  | left _ _ ih | right _ _ ih => simpa [Val.containsLoan, Val.containsBorrowShrRes] using ih
  | pair _ _ ih₀ ih₁ => simp [Val.containsLoan, Val.containsBorrowShrRes, ih₀, ih₁]

theorem ValCopyLoanRel.containsLoan_false_left {R : Loan → Loan → Prop} {u w : Val}
    (h : ValCopyLoanRel R u w) {ℓ_bad : Loan}
    (hno : ∀ ℓ_l ℓ_r, R ℓ_l ℓ_r → ℓ_l ≠ ℓ_bad) :
    u.containsLoan ℓ_bad = Bool.false := by
  induction h with
  | lit _ | sym _ _ => rfl
  | borrowShr _ hR =>
    simp only [Val.containsLoan, beq_eq_false_iff_ne]
    exact (hno _ _ hR).symm
  | left _ _ ih | right _ _ ih => simpa [Val.containsLoan] using ih
  | pair _ _ ih₀ ih₁ => simp [Val.containsLoan, ih₀, ih₁]

theorem ValCopyLoanRel.containsBorrowShrRes_false_left {R : Loan → Loan → Prop} {u w : Val}
    (h : ValCopyLoanRel R u w) {ℓ_bad : Loan}
    (hno : ∀ ℓ_l ℓ_r, R ℓ_l ℓ_r → ℓ_l ≠ ℓ_bad) :
    u.containsBorrowShrRes ℓ_bad = Bool.false := by
  cases hc : u.containsBorrowShrRes ℓ_bad
  · rfl
  · have hloan := Val.containsLoan_of_containsBorrowShrRes_priv hc
    rw [h.containsLoan_false_left hno] at hloan
    cases hloan

theorem ValCopyLoanRel.substLoan_eq {R : Loan → Loan → Prop} {ℓ_new ℓ_old : Loan} {u w : Val}
    (h : ValCopyLoanRel R u w)
    (hmap : ∀ ℓ_l ℓ_r, R ℓ_l ℓ_r → (if ℓ_l == ℓ_old then ℓ_new else ℓ_l) = ℓ_r) :
    w = u.substLoan ℓ_new ℓ_old := by
  induction h with
  | lit _ | sym _ _ => rfl
  | borrowShr _ hR => simp [Val.substLoan, ← hmap _ _ hR]
  | left _ _ ih | right _ _ ih => simp [Val.substLoan, ← ih]
  | pair _ _ ih₀ ih₁ => simp [Val.substLoan, ← ih₀, ← ih₁]

theorem ReborrowLoanRel.to_rewriteRel {ℓ₀ ℓ₁ : Loan} {splits : List (Loan × Loan)} {ℓ_l ℓ_r : Loan}
    (hsplits : splits = [] := by rfl)
    (hR : ReborrowLoanRel ℓ₀ ℓ₁ splits ℓ_l ℓ_r) :
    ℓ_l ≠ ℓ₁ ∧ ((ℓ_r = ℓ₁ ∧ ℓ_l = ℓ₀) ∨ (ℓ_r ≠ ℓ₁ ∧ ℓ_l = ℓ_r)) := by
  subst hsplits
  rcases hR with ⟨hne, _, ⟨rfl, rfl⟩ | ⟨p, hp, _⟩ | ⟨hne_r, _, rfl⟩⟩
  · exact ⟨hne, Or.inl ⟨rfl, rfl⟩⟩
  · cases hp
  · exact ⟨hne, Or.inr ⟨hne_r, rfl⟩⟩

theorem ValCopyLoanRel.mono {R₁ R₂ : Loan → Loan → Prop} (himp : ∀ ℓ_l ℓ_r, R₁ ℓ_l ℓ_r → R₂ ℓ_l ℓ_r)
    {u w : Val} (h : ValCopyLoanRel R₁ u w) : ValCopyLoanRel R₂ u w := by
  induction h with
  | lit l => exact .lit l
  | sym σ τ => exact .sym σ τ
  | borrowShr τ hR => exact .borrowShr τ (himp _ _ hR)
  | left τ₁ _ ih => exact .left τ₁ ih
  | right τ₀ _ ih => exact .right τ₀ ih
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁

theorem ValCopyLoanRel.of_reborrow_nil {ℓ₀ ℓ₁ : Loan} {u w : Val}
    (h : ValCopyLoanRel (ReborrowLoanRel ℓ₀ ℓ₁ []) u w) :
    ValCopyLoanRel (fun ℓ_l ℓ_r => ℓ_l ≠ ℓ₁ ∧ ((ℓ_r = ℓ₁ ∧ ℓ_l = ℓ₀) ∨ (ℓ_r ≠ ℓ₁ ∧ ℓ_l = ℓ_r))) u w := by
  induction h with
  | lit l => exact .lit l
  | sym σ τ => exact .sym σ τ
  | borrowShr τ hR =>
    refine .borrowShr τ ⟨hR.1, ?_⟩
    rcases hR.2.2 with ⟨rfl, rfl⟩ | ⟨_, hp, _⟩ | ⟨hne, _, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · cases hp
    · exact Or.inr ⟨hne, rfl⟩
  | left τ₁ _ ih => exact .left τ₁ ih
  | right τ₀ _ ih => exact .right τ₀ ih
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁

theorem ValCopyLoanRel.reborrow_fst_step {ℓ₀ ℓ₁ : Loan} {splits : List (Loan × Loan)} {u w : Val}
    (hloan : ValCopyLoanRel (ReborrowLoanRel ℓ₀ ℓ₁ splits) u w) :
    ValCopyLoanRel (fun ℓ_l ℓ_r => ℓ_l ≠ ℓ₁ ∧ ((ℓ_r = ℓ₁ ∧ ℓ_l = ℓ₀) ∨ (ℓ_r ≠ ℓ₁ ∧ ℓ_l = ℓ_r)))
      u (u.substLoan ℓ₁ ℓ₀) := by
  induction hloan with
  | lit l => exact .lit l
  | sym σ τ => exact .sym σ τ
  | borrowShr τ hR =>
    simp only [Val.substLoan]
    split
    · rename_i hEq
      simp only [beq_iff_eq] at hEq; subst hEq
      exact .borrowShr τ ⟨hR.1, Or.inl ⟨rfl, rfl⟩⟩
    · rename_i hNe
      simp only [beq_iff_eq] at hNe
      exact .borrowShr τ ⟨hR.1, Or.inr ⟨hR.1, rfl⟩⟩
  | left τ₁ _ ih => exact .left τ₁ ih
  | right τ₀ _ ih => exact .right τ₀ ih
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁

theorem ValCopyLoanRel.rewriteBorrowShr {ℓ₀ ℓ₁ : Loan} {u w : Val}
    (hrel : ValCopyLoanRel
      (fun ℓ_l ℓ_r => ℓ_l ≠ ℓ₁ ∧ ((ℓ_r = ℓ₁ ∧ ℓ_l = ℓ₀) ∨ (ℓ_r ≠ ℓ₁ ∧ ℓ_l = ℓ_r))) u w)
    {h : Hole} {Ω_cur Ω_next : State}
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω_cur.lookup h = some u)
    (hupd : Ω_cur.update h w = some Ω_next) :
    RewriteBorrowShr ℓ₀ ℓ₁ Ω_cur Ω_next := by
  induction hrel generalizing h Ω_cur Ω_next with
  | lit _ | sym _ _ =>
    rw [State.update_self_of_lookup_not_insideAbs hnotAbs hlook] at hupd
    injection hupd with hEq; subst hEq
    exact .refl _
  | borrowShr _ hR =>
    rcases hR.2 with ⟨rfl, rfl⟩ | ⟨_, rfl⟩
    · exact .step (.refl _) hlook hupd (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs)
    · rw [State.update_self_of_lookup_not_insideAbs hnotAbs hlook] at hupd
      injection hupd with hEq; subst hEq
      exact .refl _
  | left τ₁ _ ih =>
    exact ih (h := .step h .left) hnotAbs
      (by simp [State.lookup, hlook])
      (by simp [State.update, hlook, hupd])
  | right τ₀ _ ih =>
    exact ih (h := .step h .right) hnotAbs
      (by simp [State.lookup, hlook])
      (by simp [State.update, hlook, hupd])
  | @pair u₀ w₀ u₁ w₁ _ _ ih₀ ih₁ =>
    obtain ⟨Ω_mid, hupd_mid, hlook_mid⟩ := State.update_lookup_self_of_not_insideAbs hnotAbs hlook (.pair w₀ u₁)
    have h₁ := ih₀ (h := .step h .fst) (Ω_cur := Ω_cur) (Ω_next := Ω_mid) hnotAbs
      (by simp [State.lookup, hlook])
      (by simp [State.update, hlook, hupd_mid])
    have hupd_snd : Ω_mid.update (.step h .snd) w₁ = some Ω_next := by
      simp only [State.update, hlook_mid]
      exact (State.update_idem hupd_mid (.pair w₀ w₁)).trans hupd
    have h₂ := ih₁ (h := .step h .snd) (Ω_cur := Ω_mid) (Ω_next := Ω_next) hnotAbs
      (by simp [State.lookup, hlook_mid])
      hupd_snd
    exact RewriteBorrowShr.trans h₁ h₂

theorem ValCopyLoanRel.rewriteBorrowShrRes {ℓ₀ ℓ₁ : Loan} {u w : Val}
    (hrel : ValCopyLoanRel
      (fun ℓ_l ℓ_r => ℓ_l ≠ ℓ₁ ∧ ((ℓ_r = ℓ₁ ∧ ℓ_l = ℓ₀) ∨ (ℓ_r ≠ ℓ₁ ∧ ℓ_l = ℓ_r))) u w)
    {h : Hole} {Ω_cur Ω_next : State}
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω_cur.lookup h = some u)
    (hupd : Ω_cur.update h w = some Ω_next) :
    RewriteBorrowShrRes ℓ₀ ℓ₁ Ω_cur Ω_next := by
  induction hrel generalizing h Ω_cur Ω_next with
  | lit _ | sym _ _ =>
    rw [State.update_self_of_lookup_not_insideAbs hnotAbs hlook] at hupd
    injection hupd with hEq; subst hEq
    exact .refl _
  | borrowShr _ hR =>
    rcases hR.2 with ⟨rfl, rfl⟩ | ⟨_, rfl⟩
    · exact .stepShr (.refl _) hlook hupd (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs)
    · rw [State.update_self_of_lookup_not_insideAbs hnotAbs hlook] at hupd
      injection hupd with hEq; subst hEq
      exact .refl _
  | left τ₁ _ ih =>
    exact ih (h := .step h .left) hnotAbs
      (by simp [State.lookup, hlook])
      (by simp [State.update, hlook, hupd])
  | right τ₀ _ ih =>
    exact ih (h := .step h .right) hnotAbs
      (by simp [State.lookup, hlook])
      (by simp [State.update, hlook, hupd])
  | @pair u₀ w₀ u₁ w₁ _ _ ih₀ ih₁ =>
    obtain ⟨Ω_mid, hupd_mid, hlook_mid⟩ := State.update_lookup_self_of_not_insideAbs hnotAbs hlook (.pair w₀ u₁)
    have h₁ := ih₀ (h := .step h .fst) (Ω_cur := Ω_cur) (Ω_next := Ω_mid) hnotAbs
      (by simp [State.lookup, hlook])
      (by simp [State.update, hlook, hupd_mid])
    have hupd_snd : Ω_mid.update (.step h .snd) w₁ = some Ω_next := by
      simp only [State.update, hlook_mid]
      exact (State.update_idem hupd_mid (.pair w₀ w₁)).trans hupd
    have h₂ := ih₁ (h := .step h .snd) (Ω_cur := Ω_mid) (Ω_next := Ω_next) hnotAbs
      (by simp [State.lookup, hlook_mid])
      hupd_snd
    exact RewriteBorrowShrRes.trans h₁ h₂

inductive ValCopyLoanRelList : List (Loan × Loan) → Val → Val → Prop where
  | nil (u : Val) : ValCopyLoanRelList [] u u
  | cons {ℓ₀ ℓ₁ : Loan} {splits : List (Loan × Loan)} {u v w : Val}
      (hstep : ValCopyLoanRel (fun ℓ_l ℓ_r => ℓ_l ≠ ℓ₁ ∧ ((ℓ_r = ℓ₁ ∧ ℓ_l = ℓ₀) ∨ (ℓ_r ≠ ℓ₁ ∧ ℓ_l = ℓ_r))) u v)
      (hrest : ValCopyLoanRelList splits v w) :
      ValCopyLoanRelList ((ℓ₀, ℓ₁) :: splits) u w

theorem RewriteBorrowShrList.set_splits {splits : List (Loan × Loan)} {Ω_start Ω_end : State}
    (hrew : RewriteBorrowShrList splits Ω_start Ω_end)
    {x : Var} (hx : Ω_start (.var x) = none)
    {u w : Val} (hval : ValCopyLoanRelList splits u w) :
    RewriteBorrowShrList splits (Ω_start.set (.var x) u) (Ω_end.set (.var x) w) := by
  induction hrew generalizing u w with
  | nil Ω =>
    cases hval with
    | nil => exact .nil _
  | @cons ℓ₀ ℓ₁ _ Ω₀ Ω_mid Ω₂ hstep hrest ih =>
    cases hval with
    | cons hstep_val hrest_val =>
      rename_i v_val
      have hx_mid := (hstep.eq_none_iff (.var x)).mp hx
      have hstep₁ := hstep.set_ne_root hx u
      have hlook : (Ω_mid.set (.var x) u).lookup (.id (.var x)) = some u := State.set_self _ _ _
      have hupd : (Ω_mid.set (.var x) u).update (.id (.var x)) v_val = some (Ω_mid.set (.var x) v_val) := by
        simp [State.update, State.set_set_self]
      have hstep₂ := hstep_val.rewriteBorrowShr rfl hlook hupd
      exact .cons (RewriteBorrowShr.trans hstep₁ hstep₂) (ih hx_mid hrest_val)

def SplitsRel (splits : List (Loan × Loan)) (ℓ_l ℓ_r : Loan) : Prop :=
  (∀ p ∈ splits, ℓ_l ≠ p.2) ∧
  ((∃ p ∈ splits, ℓ_l = p.1 ∧ ℓ_r = p.2) ∨
   ((∀ p ∈ splits, ℓ_r ≠ p.2) ∧ ℓ_l = ℓ_r))

theorem SplitsRel.nil {ℓ_l ℓ_r : Loan} (h : SplitsRel [] ℓ_l ℓ_r) : ℓ_l = ℓ_r := by
  rcases h with ⟨_, ⟨p, hp, _⟩ | ⟨_, heq⟩⟩
  · cases hp
  · exact heq

theorem ValCopyLoanRel.decompose_reborrow {ℓ₀ ℓ₁ : Loan} {splits : List (Loan × Loan)}
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    {u w : Val} (h : ValCopyLoanRel (ReborrowLoanRel ℓ₀ ℓ₁ splits) u w) :
    ∃ v, ValCopyLoanRel (fun ℓ_l ℓ_r => ℓ_l ≠ ℓ₁ ∧ ((ℓ_r = ℓ₁ ∧ ℓ_l = ℓ₀) ∨ (ℓ_r ≠ ℓ₁ ∧ ℓ_l = ℓ_r))) u v ∧
         ValCopyLoanRel (SplitsRel splits) v w := by
  induction h with
  | lit l => exact ⟨.lit l, .lit l, .lit l⟩
  | sym σ τ => exact ⟨.sym σ τ, .sym σ τ, .sym σ τ⟩
  | left τ₁ _ ih =>
    obtain ⟨v, h₁, h₂⟩ := ih
    exact ⟨.left v τ₁, .left τ₁ h₁, .left τ₁ h₂⟩
  | right τ₀ _ ih =>
    obtain ⟨v, h₁, h₂⟩ := ih
    exact ⟨.right v τ₀, .right τ₀ h₁, .right τ₀ h₂⟩
  | pair _ _ ih₀ ih₁ =>
    obtain ⟨v₀, h₁₀, h₂₀⟩ := ih₀
    obtain ⟨v₁, h₁₁, h₂₁⟩ := ih₁
    exact ⟨.pair v₀ v₁, .pair h₁₀ h₁₁, .pair h₂₀ h₂₁⟩
  | @borrowShr ℓ_l ℓ_r τ hR =>
    by_cases heq : ℓ_r = ℓ₁
    · rcases hR.2.2 with ⟨h₁, h₂⟩ | ⟨p, hp, _, heq_bad⟩ | ⟨hbad, _, _⟩
      · subst h₁ h₂
        refine ⟨.borrowShr ℓ_r τ, .borrowShr τ ⟨hR.1, Or.inl ⟨rfl, rfl⟩⟩, .borrowShr τ ⟨?_, Or.inr ⟨?_, rfl⟩⟩⟩
        · intro p hp; exact (hneSplits p hp).symm
        · intro p hp; exact (hneSplits p hp).symm
      · exact False.elim (hneSplits p hp (heq ▸ heq_bad.symm))
      · exact False.elim (hbad heq)
    · refine ⟨.borrowShr ℓ_l τ, .borrowShr τ ⟨hR.1, Or.inr ⟨hR.1, rfl⟩⟩, .borrowShr τ ⟨hR.2.1, ?_⟩⟩
      rcases hR.2.2 with ⟨heq_bad, _⟩ | ⟨p, hp, heq₁, heq₂⟩ | ⟨_, hnot_r, rfl⟩
      · exact False.elim (heq heq_bad)
      · exact Or.inl ⟨p, hp, heq₁, heq₂⟩
      · exact Or.inr ⟨hnot_r, rfl⟩

theorem ValCopyLoanRel.step_splits {p₀ p₁ : Loan} {rest : List (Loan × Loan)}
    (hnot_rest : ∀ q ∈ rest, q.2 ≠ p₁)
    {u w : Val} (h : ValCopyLoanRel (SplitsRel ((p₀, p₁) :: rest)) u w) :
    ∃ v, ValCopyLoanRel (fun ℓ_l ℓ_r => ℓ_l ≠ p₁ ∧ ((ℓ_r = p₁ ∧ ℓ_l = p₀) ∨ (ℓ_r ≠ p₁ ∧ ℓ_l = ℓ_r))) u v ∧
         ValCopyLoanRel (SplitsRel rest) v w := by
  induction h with
  | lit l => exact ⟨.lit l, .lit l, .lit l⟩
  | sym σ τ => exact ⟨.sym σ τ, .sym σ τ, .sym σ τ⟩
  | left τ₁ _ ih =>
    obtain ⟨v, h₁, h₂⟩ := ih
    exact ⟨.left v τ₁, .left τ₁ h₁, .left τ₁ h₂⟩
  | right τ₀ _ ih =>
    obtain ⟨v, h₁, h₂⟩ := ih
    exact ⟨.right v τ₀, .right τ₀ h₁, .right τ₀ h₂⟩
  | pair _ _ ih₀ ih₁ =>
    obtain ⟨v₀, h₁₀, h₂₀⟩ := ih₀
    obtain ⟨v₁, h₁₁, h₂₁⟩ := ih₁
    exact ⟨.pair v₀ v₁, .pair h₁₀ h₁₁, .pair h₂₀ h₂₁⟩
  | @borrowShr ℓ_l ℓ_r τ hR =>
    by_cases heq : ℓ_r = p₁
    · rcases hR.2 with ⟨p, hp, heq₁, heq₂⟩ | ⟨hnot, _⟩
      · cases hp with
        | head =>
          have hne₁ : ℓ_l ≠ p₁ := hR.1 (p₀, p₁) (.head _)
          refine ⟨.borrowShr p₁ τ, .borrowShr τ ⟨hne₁, Or.inl ⟨rfl, heq₁⟩⟩, .borrowShr τ ⟨?_, Or.inr ⟨?_, heq.symm⟩⟩⟩
          · intro q hq; exact (hnot_rest q hq).symm
          · intro q hq; exact heq ▸ (hnot_rest q hq).symm
        | tail _ hmem =>
          exact False.elim (hnot_rest p hmem (heq ▸ heq₂.symm))
      · exact False.elim (hnot (p₀, p₁) (.head _) heq)
    · have hne₁ : ℓ_l ≠ p₁ := hR.1 (p₀, p₁) (.head _)
      refine ⟨.borrowShr ℓ_l τ, .borrowShr τ ⟨hne₁, Or.inr ⟨hne₁, rfl⟩⟩, .borrowShr τ ⟨fun q hq => hR.1 q (.tail _ hq), ?_⟩⟩
      rcases hR.2 with ⟨p, hp, heq₁, heq₂⟩ | ⟨hnot, heq_l⟩
      · cases hp with
        | head => exact False.elim (heq heq₂)
        | tail _ hmem => exact Or.inl ⟨p, hmem, heq₁, heq₂⟩
      · exact Or.inr ⟨fun q hq => hnot q (.tail _ hq), heq_l⟩

theorem ValCopyLoanRel.toList {splits : List (Loan × Loan)}
    (hnodup : (splits.map Prod.snd).Nodup)
    {u w : Val} (h : ValCopyLoanRel (SplitsRel splits) u w) :
    ValCopyLoanRelList splits u w := by
  induction splits generalizing u w with
  | nil =>
    have heq : w = u := h.eq_of_imp_eq (fun _ _ hR => SplitsRel.nil hR)
    subst heq
    exact .nil _
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    obtain ⟨v, hstep, hrest⟩ := ValCopyLoanRel.step_splits
      (fun q hq heq => hnodup.1 (by rw [← heq]; exact List.mem_map_of_mem (f := Prod.snd) hq)) h
    exact .cons hstep (ih hnodup.2 hrest)

theorem ValCopyLoanRel.to_fst_and_list {ℓ₀ ℓ₁ : Loan} {splits : List (Loan × Loan)}
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    {u w : Val} (h : ValCopyLoanRel (ReborrowLoanRel ℓ₀ ℓ₁ splits) u w) :
    ∃ v, ValCopyLoanRel (fun ℓ_l ℓ_r => ℓ_l ≠ ℓ₁ ∧ ((ℓ_r = ℓ₁ ∧ ℓ_l = ℓ₀) ∨ (ℓ_r ≠ ℓ₁ ∧ ℓ_l = ℓ_r))) u v ∧
         ValCopyLoanRelList splits v w := by
  obtain ⟨v, hstep, hsplits⟩ := ValCopyLoanRel.decompose_reborrow hneSplits h
  exact ⟨v, hstep, ValCopyLoanRel.toList hnodupSplits hsplits⟩


inductive ValSymRel (Ω_r : State) : Val → Val → Prop where
  | lit (l : Lit) : ValSymRel Ω_r (.lit l) (.lit l)
  | borrowShr (ℓ : Loan) {τ_l τ_r : Ty}
      (hty : EqUpToRegions τ_l τ_r := by exact .refl _) :
      ValSymRel Ω_r (.borrowShr ℓ τ_l) (.borrowShr ℓ τ_r)
  | sym (u : Val) (σ' : SymId) (τ : Ty)
      (hplain : u.isPlainVal = Bool.true)
      (hsz : u.sizeof = τ.sizeof)
      (hty : u.ty = τ)
      (hfresh : Ω_r.FreshSym σ') :
      ValSymRel Ω_r u (.sym σ' τ)
  | left {u₀ w₀ : Val} (τ₁ : Ty) (h : ValSymRel Ω_r u₀ w₀) :
      ValSymRel Ω_r (.left u₀ τ₁) (.left w₀ τ₁)
  | right {u₀ w₀ : Val} (τ₀ : Ty) (h : ValSymRel Ω_r u₀ w₀) :
      ValSymRel Ω_r (.right u₀ τ₀) (.right w₀ τ₀)
  | pair {u₀ w₀ u₁ w₁ : Val}
      (h₀ : ValSymRel Ω_r u₀ w₀)
      (h₁ : ValSymRel Ω_r u₁ w₁)
      (hdisj : ∀ σ, w₀.containsSym σ = Bool.true → w₁.containsSym σ = Bool.false) :
      ValSymRel Ω_r (.pair u₀ u₁) (.pair w₀ w₁)



def Val.copyPlainFrom : Val → Nat → Val × Nat
  | .lit l, s => (.lit l, s)
  | .sym _ τ, s => (.sym s τ, s + 1)
  | .left v τ₁, s =>
    let res := v.copyPlainFrom s
    (.left res.1 τ₁, res.2)
  | .right v τ₀, s =>
    let res := v.copyPlainFrom s
    (.right res.1 τ₀, res.2)
  | .pair v₀ v₁, s =>
    let res₀ := v₀.copyPlainFrom s
    let res₁ := v₁.copyPlainFrom res₀.2
    (.pair res₀.1 res₁.1, res₁.2)
  | v, s => (v, s)

theorem Val.copyPlainFrom_spec {R : Loan → Loan → Prop} {Ω_l : State} {u : Val}
    (hplain : u.isPlainVal = Bool.true) {s : Nat} (hs : Ω_l.maxSym < s) :
    s ≤ (u.copyPlainFrom s).2 ∧
    (∀ σ, (u.copyPlainFrom s).1.containsSym σ = Bool.true → s ≤ σ ∧ σ < (u.copyPlainFrom s).2) ∧
    CopyVal .llbcPlus Ω_l u (u.copyPlainFrom s).1 ∧
    (u.copyPlainFrom s).1.isPlainVal = Bool.true ∧
    (u.copyPlainFrom s).1.sizeof = u.sizeof ∧
    (u.copyPlainFrom s).1.ty = u.ty ∧
    ValCopyLoanRel R (u.copyPlainFrom s).1 (u.copyPlainFrom s).1 := by
  induction u generalizing s with
  | lit l =>
    refine ⟨Nat.le_refl s, ?_, .scalar l, rfl, rfl, rfl, .lit l⟩
    intro σ hc; simp [Val.copyPlainFrom, Val.containsSym] at hc
  | sym σ₀ τ =>
    refine ⟨by simp [Val.copyPlainFrom], ?_, .sym (Or.inl rfl) (State.freshSym_of_maxSym_lt hs),
      rfl, rfl, rfl, .sym s τ⟩
    intro σ hc
    simp only [Val.copyPlainFrom, Val.containsSym, beq_iff_eq] at hc
    subst hc
    simp [Val.copyPlainFrom]
  | left v τ₁ ih =>
    simp only [Val.isPlainVal] at hplain
    obtain ⟨hle, hbounds, hcopy, hp', hsz', hty', hloan⟩ := ih hplain hs
    refine ⟨hle, ?_, .sumLeft hcopy, hp', ?_, ?_, .left τ₁ hloan⟩
    · intro σ hc
      exact hbounds σ (by simpa [Val.copyPlainFrom, Val.containsSym] using hc)
    · simp [Val.copyPlainFrom, Val.sizeof, hsz']
    · simp [Val.copyPlainFrom, Val.ty, hty']
  | right v τ₀ ih =>
    simp only [Val.isPlainVal] at hplain
    obtain ⟨hle, hbounds, hcopy, hp', hsz', hty', hloan⟩ := ih hplain hs
    refine ⟨hle, ?_, .sumRight hcopy, hp', ?_, ?_, .right τ₀ hloan⟩
    · intro σ hc
      exact hbounds σ (by simpa [Val.copyPlainFrom, Val.containsSym] using hc)
    · simp [Val.copyPlainFrom, Val.sizeof, hsz']
    · simp [Val.copyPlainFrom, Val.ty, hty']
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hplain
    obtain ⟨hle₀, hbounds₀, hcopy₀, hp₀, hsz₀, hty₀, hloan₀⟩ := ih₀ hplain.1 hs
    obtain ⟨hle₁, hbounds₁, hcopy₁, hp₁, hsz₁, hty₁, hloan₁⟩ :=
      ih₁ hplain.2 (Nat.lt_of_lt_of_le hs hle₀)
    have hdisj : ∀ σ, (v₀.copyPlainFrom s).1.containsSym σ = Bool.true →
        (v₁.copyPlainFrom (v₀.copyPlainFrom s).2).1.containsSym σ = Bool.false := by
      intro σ hc₀
      cases hc₁ : (v₁.copyPlainFrom (v₀.copyPlainFrom s).2).1.containsSym σ
      · rfl
      · have hb₀ := hbounds₀ σ hc₀
        have hb₁ := hbounds₁ σ hc₁
        exact False.elim (Nat.not_lt_of_ge hb₁.1 hb₀.2)
    refine ⟨Nat.le_trans hle₀ hle₁, ?_, .pair hcopy₀ hcopy₁ hdisj,
      by simp [Val.copyPlainFrom, Val.isPlainVal, hp₀, hp₁],
      by simp [Val.copyPlainFrom, Val.sizeof, hsz₀, hsz₁],
      by simp [Val.copyPlainFrom, Val.ty, hty₀, hty₁],
      .pair hloan₀ hloan₁⟩
    intro σ hc
    simp only [Val.copyPlainFrom, Val.containsSym, Bool.or_eq_true] at hc
    rcases hc with hc₀ | hc₁
    · have hb₀ := hbounds₀ σ hc₀
      exact ⟨hb₀.1, Nat.lt_of_lt_of_le hb₀.2 hle₁⟩
    · have hb₁ := hbounds₁ σ hc₁
      exact ⟨Nat.le_trans hle₀ hb₁.1, hb₁.2⟩
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    simp [Val.isPlainVal] at hplain

theorem Val.ImmValRel.lift_copyVal {R : Loan → Loan → Prop} {Ω_l Ω_r : State}
    {v_l v_r v'_r : Val}
    (hrel_v : Val.ImmValRel R v_l v_r)
    (hcopy_r : CopyVal .llbcPlus Ω_r v_r v'_r)
    {s : Nat} (hs : Ω_l.maxSym < s) :
    ∃ v'_l v'_mid : Val, ∃ next : Nat,
      s ≤ next ∧
      (∀ σ, v'_l.containsSym σ = Bool.true → s ≤ σ ∧ σ < next) ∧
      CopyVal .llbcPlus Ω_l v_l v'_l ∧
      ValCopyLoanRel R v'_l v'_mid ∧
      ValSymRel Ω_r v'_mid v'_r := by
  induction hrel_v generalizing v'_r s with
  | bot _ _ _ | loanMut _ _ _ _ | ignored _ _ _ | borrowRes _ _ _ | borrowMut _ =>
    cases hcopy_r
  | loanShr_l _ ih =>
    obtain ⟨v'_l, v'_mid, next, hle, hbounds, hcopy_l, hloan, hsym⟩ := ih hcopy_r hs
    exact ⟨v'_l, v'_mid, next, hle, hbounds, .sharedLoan hcopy_l, hloan, hsym⟩
  | loanShr_r _ ih =>
    cases hcopy_r with
    | sharedLoan hcopy₀_r =>
      exact ih hcopy₀_r hs
  | lit l =>
    cases hcopy_r with
    | scalar _ =>
      exact ⟨.lit l, .lit l, s, Nat.le_refl s,
        fun σ hc => by simp [Val.containsSym] at hc,
        .scalar l, .lit l, .lit l⟩
  | @borrowShr ℓ_l ℓ_r τ_l τ_r hR hty =>
    cases hcopy_r with
    | sharedBorrow _ _ =>
      exact ⟨.borrowShr ℓ_l τ_l, .borrowShr ℓ_r τ_l, s, Nat.le_refl s,
        fun σ hc => by simp [Val.containsSym] at hc,
        .sharedBorrow ℓ_l τ_l, .borrowShr τ_l hR, .borrowShr ℓ_r hty⟩
  | sym σ τ u_l hplain hsz hty =>
    cases hcopy_r with
    | @sym _ σ' _ _ hfresh_r =>
      obtain ⟨hle, hbounds, hcopy_l, hp', hsz', hty', hloan⟩ :=
        Val.copyPlainFrom_spec (R := R) hplain hs
      exact ⟨(u_l.copyPlainFrom s).1, (u_l.copyPlainFrom s).1, (u_l.copyPlainFrom s).2,
        hle, hbounds, hcopy_l, hloan,
        .sym _ σ' τ hp' (hsz'.trans hsz) (hty'.trans hty) hfresh_r⟩
  | left τ₁ _ ih =>
    cases hcopy_r with
    | sumLeft hcopy₀_r =>
      obtain ⟨u_l, u_mid, next, hle, hbounds, hcopy₀_l, hloan₀, hsym₀⟩ := ih hcopy₀_r hs
      exact ⟨.left u_l τ₁, .left u_mid τ₁, next, hle,
        fun σ hc => hbounds σ (by simpa [Val.containsSym] using hc),
        .sumLeft hcopy₀_l, .left τ₁ hloan₀, .left τ₁ hsym₀⟩
  | right τ₀ _ ih =>
    cases hcopy_r with
    | sumRight hcopy₀_r =>
      obtain ⟨u_l, u_mid, next, hle, hbounds, hcopy₀_l, hloan₀, hsym₀⟩ := ih hcopy₀_r hs
      exact ⟨.right u_l τ₀, .right u_mid τ₀, next, hle,
        fun σ hc => hbounds σ (by simpa [Val.containsSym] using hc),
        .sumRight hcopy₀_l, .right τ₀ hloan₀, .right τ₀ hsym₀⟩
  | pair _ _ ih₀ ih₁ =>
    cases hcopy_r with
    | pair hcopy₀_r hcopy₁_r hdisj_r =>
      obtain ⟨u₀_l, u₀_mid, mid, hle₀, hbounds₀, hcopy₀_l, hloan₀, hsym₀⟩ := ih₀ hcopy₀_r hs
      obtain ⟨u₁_l, u₁_mid, next, hle₁, hbounds₁, hcopy₁_l, hloan₁, hsym₁⟩ :=
        ih₁ hcopy₁_r (Nat.lt_of_lt_of_le hs hle₀)
      have hdisj_l : ∀ σ, u₀_l.containsSym σ = Bool.true → u₁_l.containsSym σ = Bool.false := by
        intro σ hc₀
        cases hc₁ : u₁_l.containsSym σ
        · rfl
        · have hb₀ := hbounds₀ σ hc₀
          have hb₁ := hbounds₁ σ hc₁
          exact False.elim (Nat.not_lt_of_ge hb₁.1 hb₀.2)
      refine ⟨.pair u₀_l u₁_l, .pair u₀_mid u₁_mid, next, Nat.le_trans hle₀ hle₁, ?_,
        .pair hcopy₀_l hcopy₁_l hdisj_l, .pair hloan₀ hloan₁, .pair hsym₀ hsym₁ hdisj_r⟩
      intro σ hc
      simp only [Val.containsSym, Bool.or_eq_true] at hc
      rcases hc with hc₀ | hc₁
      · have hb₀ := hbounds₀ σ hc₀
        exact ⟨hb₀.1, Nat.lt_of_lt_of_le hb₀.2 hle₁⟩
      · have hb₁ := hbounds₁ σ hc₁
        exact ⟨Nat.le_trans hle₀ hb₁.1, hb₁.2⟩

theorem ValSymRel.freshSym_of_containsSym {Ω_base : State} {u w : Val}
    (hsym : ValSymRel Ω_base u w) {σ : SymId}
    (hc : w.containsSym σ = Bool.true) :
    Ω_base.FreshSym σ := by
  induction hsym with
  | lit _ | borrowShr _ _ => simp [Val.containsSym] at hc
  | sym _ σ' _ _ _ _ hfresh =>
    simp only [Val.containsSym, beq_iff_eq] at hc
    subst hc
    exact hfresh
  | left _ _ ih | right _ _ ih =>
    exact ih (by simpa [Val.containsSym] using hc)
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Val.containsSym, Bool.or_eq_true] at hc
    exact hc.elim ih₀ ih₁

theorem State.NoMixedLoans.set_of_no_loans {Ω : State} (hno : Ω.NoMixedLoans)
    (id : Ident) {w : Val}
    (hls : ∀ ℓ, w.containsLoanShr ℓ = Bool.false)
    (hlm : ∀ ℓ, w.containsLoanMut ℓ = Bool.false)
    (hbm : ∀ ℓ, w.containsBorrowMut ℓ = Bool.false) :
    (Ω.set id w).NoMixedLoans := by
  intro ℓ hshr
  have hshr_Ω : Ω.containsLoanShr ℓ := by
    rcases hshr with ⟨id', u, hid, hc⟩ | hA
    · simp only [State.set_apply] at hid
      split at hid
      · cases hid; rw [hls ℓ] at hc; cases hc
      · exact Or.inl ⟨id', u, hid, hc⟩
    · exact Or.inr hA
  exact ⟨State.not_containsLoanMut_set_of_false (hno ℓ hshr_Ω).1 id (hlm ℓ),
    State.not_containsBorrowMut_set_of_false (hno ℓ hshr_Ω).2 id (hbm ℓ)⟩

theorem StateRel.reborrowSharedLoan_freshLoan_of_noMixedLoans
    {Ω_l Ω₁ Ω₂ : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
    {splits : List (Loan × Loan)}
    (hnoMixed : Ω_l.NoMixedLoans)
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnoBor : ¬ Ω₂.containsBorrowShrRes ℓ₀) :
    Ω₂.FreshLoan ℓ₀ := by
  intro hcon
  have hshr_l : Ω_l.containsLoanShr ℓ₀ :=
    (State.containsLoanShr_iff_anyValTree _ ℓ₀).mpr
      (State.AnyValTree.of_lookup hlook (by simp [Val.treeSum, fLoanShr]))
  obtain ⟨hno_lm, hno_bm⟩ := hnoMixed ℓ₀ hshr_l
  rcases (State.containsLoan_iff_four Ω₂ ℓ₀).mp hcon with hls | hbs | hlm | hbm
  · apply hnoLoanShr
    rw [State.containsLoanShr_iff_anyValTree] at hls ⊢
    exact hrew.anyValTree_imp (fun _ _ => rfl) (fun _ _ => rfl) hls
  · exact hnoBor hbs
  · apply hno_lm
    rw [State.containsLoanMut_iff_anyValTree] at hlm ⊢
    rcases State.AnyValTree.of_update hupd
        (hrew.anyValTree_imp (fun _ _ => rfl) (fun _ _ => rfl) hlm) with hΩ | hvf
    · exact hΩ
    · simp only [Val.treeSum, fLoanMut, Nat.zero_add] at hvf
      exact State.AnyValTree.of_lookup hlook (by
        simp only [Val.treeSum, fLoanMut, Nat.zero_add]
        exact hpart.treeSum_pos_imp (fun _ _ => rfl) (Or.inr hvf))
  · apply hno_bm
    rw [State.containsBorrowMut_iff_anyValTree] at hbm ⊢
    rcases State.AnyValTree.of_update hupd
        (hrew.anyValTree_imp (fun _ _ => rfl) (fun _ _ => rfl) hbm) with hΩ | hvf
    · exact hΩ
    · simp only [Val.treeSum, fBorMut, Nat.zero_add] at hvf
      exact State.AnyValTree.of_lookup hlook (by
        simp only [Val.treeSum, fBorMut, Nat.zero_add]
        exact hpart.treeSum_pos_imp (fun _ _ => rfl) (Or.inr hvf))

private theorem placeHLLCVal_congr_rootVar {ρ₁ ρ₂ : HLLCEnv} {p : Place}
    (h : ρ₁.lookup? (progVar p.rootVar) = ρ₂.lookup? (progVar p.rootVar)) :
    placeHLLCVal ρ₁ p = placeHLLCVal ρ₂ p := by
  induction p with
  | var _ _ => exact h
  | deref _ ih => exact ih h
  | proj _ fk ih => cases fk <;> dsimp [placeHLLCVal] <;> rw [ih h]

private theorem Val.isBot_false_of_hasNoBotLoanMutIgnored {v : Val}
    (h : v.hasNoBotLoanMutIgnored = Bool.true) : v.isBot = Bool.false := by
  cases v <;> first | rfl | simp [Val.hasNoBotLoanMutIgnored] at h

private theorem ReadPlace.exists_rootVar_not_bot {Ω : State} {p : Place} {v : Val}
    (hread : ReadPlace Ω .imm p v) (hno : v.hasNoBotLoanMutIgnored = Bool.true) :
    ∃ w, Ω (.var p.rootVar) = some w ∧ w.isBot = Bool.false := by
  cases hread with
  | mk hres hlook _ =>
    refine @ResolvePlace.rec Ω
      (fun _ p h _ => ∀ u, Ω.lookup h = some u → u.isBot = Bool.false →
        ∃ w, Ω (.var p.rootVar) = some w ∧ w.isBot = Bool.false)
      (fun _ p h _ => ∀ u, Ω.lookup h = some u → u.isBot = Bool.false →
        ∃ w, Ω (.var p.rootVar) = some w ∧ w.isBot = Bool.false)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ .imm p _ hres v hlook (Val.isBot_false_of_hasNoBotLoanMutIgnored hno)
    · intro _ _ _ _ u hl hnb; exact ⟨u, hl, hnb⟩
    · intro _ _ _ _ _ _ hl ih _ _ _; exact ih _ hl rfl
    · intro _ _ _ _ _ _ hl _ ih _ _ _; exact ih _ hl rfl
    · intro _ _ _ _ _ _ hl ih _ _ _; exact ih _ hl rfl
    · intro _ _ _ _ _ _ hl ih _ _ _; exact ih _ hl rfl
    · intro _ _ _ _ _ _ _ hl ih _ _ _; exact ih _ hl rfl
    · intro _ _ _ _ _ _ _ hl _ ih _ _ _; exact ih _ hl rfl
    · intro _ _ _ _ ih; exact ih
    · intro _ _ _ _ _ hl ih _ _ _; exact ih _ hl rfl

private theorem ValCopyLoanRel.eq_of_isPlainVal_right {R : Loan → Loan → Prop} {u_l u : Val}
    (hplain : u.isPlainVal = Bool.true) (hrel : ValCopyLoanRel R u_l u) : u_l = u := by
  induction hrel with
  | lit _ | sym _ _ => rfl
  | borrowShr _ _ => simp [Val.isPlainVal] at hplain
  | left τ _ ih => exact congrArg (Val.left · τ) (ih (by simpa [Val.isPlainVal] using hplain))
  | right τ _ ih => exact congrArg (Val.right · τ) (ih (by simpa [Val.isPlainVal] using hplain))
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hplain
    rw [ih₀ hplain.1, ih₁ hplain.2]

private theorem EvalVal.of_isPlainVal {Ω₁ Ω₂ : State} {ρ₁ ρ₂ : HLLCEnv} {u : Val} {hu? : Option HLLC.Val}
    (hplain : u.isPlainVal = Bool.true) (hev : EvalVal Ω₁ ρ₁ u hu?)
    (hsym : ∀ σ, u.containsSym σ = Bool.true → ρ₂.lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) :
    EvalVal Ω₂ ρ₂ u hu? := by
  induction hev with
  | lit l => exact .lit l
  | sym σ τ => rw [← hsym σ (by simp [Val.containsSym])]; exact .sym σ τ
  | left τ _ ih =>
    exact .left τ (ih (by simpa [Val.isPlainVal] using hplain) fun σ hσ => hsym σ (by simpa [Val.containsSym] using hσ))
  | right τ _ ih =>
    exact .right τ (ih (by simpa [Val.isPlainVal] using hplain) fun σ hσ => hsym σ (by simpa [Val.containsSym] using hσ))
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hplain
    exact .pair (ih₀ hplain.1 fun σ hσ => hsym σ (by simp [Val.containsSym, hσ]))
      (ih₁ hplain.2 fun σ hσ => hsym σ (by simp [Val.containsSym, hσ]))
  | _ => simp [Val.isPlainVal] at hplain

private theorem ValSymRel.stateRelEnv_of_update {R : Loan → Loan → Prop}
    {Ω_l Ω_base : State} {ρ'_l ρ'_r : HLLCEnv} {u_l u w : Val} {hv_sub : HLLC.Val}
    (hsym : ValSymRel Ω_base u w) (hloan : ValCopyLoanRel R u_l u)
    (hev_l : EvalVal Ω_l ρ'_l u_l (some hv_sub)) (hev_r : EvalVal Ω_base ρ'_r w (some hv_sub))
    (hdisj_lw : ∀ σ, u_l.containsSym σ = Bool.true → w.containsSym σ = Bool.false)
    {h : Hole} {Ω_cur Ω_next : State} {ρ_cur : HLLCEnv}
    (hnotAbs : h.insideAbs = Bool.false) (hlook : Ω_cur.lookup h = some u)
    (hupd : Ω_cur.update h w = some Ω_next)
    (hfresh_all : ∀ σ, w.containsSym σ = Bool.true → Ω_cur.FreshSym σ)
    (hsym_u : ∀ σ, u_l.containsSym σ = Bool.true → ρ_cur.lookup? (symVar σ) = ρ'_l.lookup? (symVar σ)) :
    ∃ ρ_end,
      StateRelEnv { Ω := Ω_cur, ρ := ρ_cur } { Ω := Ω_next, ρ := ρ_end } ∧
      (∀ σ', w.containsSym σ' = Bool.true → ρ_end.lookup? (symVar σ') = ρ'_r.lookup? (symVar σ')) ∧
      (∀ z, (∀ σ', w.containsSym σ' = Bool.true → z ≠ symVar σ') → ρ_end.lookup? z = ρ_cur.lookup? z) := by
  induction hsym generalizing u_l hv_sub h Ω_cur Ω_next ρ_cur with
  | lit _ =>
    exact ⟨ρ_cur, StateRelEnv.of_update_self_priv hnotAbs hlook hupd,
      fun _ hc => by simp [Val.containsSym] at hc, fun _ _ => rfl⟩
  | borrowShr _ hty =>
    exact ⟨ρ_cur, StateRelEnv.borrowCongr (Or.inl ⟨rfl, rfl⟩) hlook hupd hty
      (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs),
      fun _ hc => by simp [Val.containsSym] at hc, fun _ _ => rfl⟩
  | sym u σ' τ hplain hsz hty _ =>
    have hu_eq := ValCopyLoanRel.eq_of_isPlainVal_right hplain hloan; subst hu_eq
    have hev_cur := EvalVal.of_isPlainVal (Ω₂ := Ω_cur) hplain hev_l hsym_u
    have hlook_r : ρ'_r.lookup? (symVar σ') = some hv_sub := (hev_r.det (.sym σ' τ)).symm
    refine ⟨ρ_cur.set (symVar σ') hv_sub,
      StateRelEnv.toSymbolic hlook hplain (hfresh_all σ' (by simp [Val.containsSym])) hupd
        hev_cur hsz hty (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs),
      fun σ'' hc => ?_, fun z hz => ?_⟩
    · simp only [Val.containsSym, beq_iff_eq] at hc; subst hc; simp [HLLCEnv.lookup?_set, hlook_r]
    · rw [HLLCEnv.lookup?_set]; simp [hz σ' (by simp [Val.containsSym])]
  | left τ₁ _ ih =>
    cases hloan with | left _ hloan₀ =>
    generalize ho_l : (some hv_sub : Option HLLC.Val) = o_l at hev_l
    cases hev_l with | left _ hev₀_l =>
    rename_i a_l?
    cases a_l? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at ho_l
    subst ho_l
    generalize ho_r : (some (.inl _) : Option HLLC.Val) = o_r at hev_r
    cases hev_r with | left _ hev₀_r =>
    rename_i a_r?
    cases a_r? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq, HLLC.Val.inl.injEq] at ho_r
    subst ho_r
    simpa [Val.containsSym] using ih hloan₀ hev₀_l hev₀_r
      (fun σ hc => by simpa [Val.containsSym] using hdisj_lw σ (by simpa [Val.containsSym] using hc))
      (h := .step h .left) hnotAbs (by simp [State.lookup, hlook]) (by simp [State.update, hlook, hupd])
      (fun σ hc => hfresh_all σ (by simpa [Val.containsSym] using hc))
      (fun σ hc => hsym_u σ (by simpa [Val.containsSym] using hc))
  | right τ₀ _ ih =>
    cases hloan with | right _ hloan₀ =>
    generalize ho_l : (some hv_sub : Option HLLC.Val) = o_l at hev_l
    cases hev_l with | right _ hev₀_l =>
    rename_i a_l?
    cases a_l? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at ho_l
    subst ho_l
    generalize ho_r : (some (.inr _) : Option HLLC.Val) = o_r at hev_r
    cases hev_r with | right _ hev₀_r =>
    rename_i a_r?
    cases a_r? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq, HLLC.Val.inr.injEq] at ho_r
    subst ho_r
    simpa [Val.containsSym] using ih hloan₀ hev₀_l hev₀_r
      (fun σ hc => by simpa [Val.containsSym] using hdisj_lw σ (by simpa [Val.containsSym] using hc))
      (h := .step h .right) hnotAbs (by simp [State.lookup, hlook]) (by simp [State.update, hlook, hupd])
      (fun σ hc => hfresh_all σ (by simpa [Val.containsSym] using hc))
      (fun σ hc => hsym_u σ (by simpa [Val.containsSym] using hc))
  | @pair u₀ w₀ u₁ w₁ _ _ hdisj ih₀ ih₁ =>
    cases hloan with | @pair u₀_l _ u₁_l _ hloan₀ hloan₁ =>
    generalize ho_l : (some hv_sub : Option HLLC.Val) = o_l at hev_l
    cases hev_l with | @pair _ _ a_l? b_l? hev₀_l hev₁_l =>
    cases a_l? <;> cases b_l? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at ho_l
    subst ho_l
    generalize ho_r : (some (.pair _ _) : Option HLLC.Val) = o_r at hev_r
    cases hev_r with | @pair _ _ a_r? b_r? hev₀_r hev₁_r =>
    cases a_r? <;> cases b_r? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq, HLLC.Val.pair.injEq] at ho_r
    rcases ho_r with ⟨rfl, rfl⟩
    obtain ⟨Ω_mid, hupd_mid, hlook_mid⟩ := State.update_lookup_self_of_not_insideAbs hnotAbs hlook (.pair w₀ u₁)
    obtain ⟨ρ_mid, h₁, hsym_w₀, hkeep₀⟩ := ih₀ hloan₀ hev₀_l hev₀_r
      (fun σ hc => (Bool.or_eq_false_iff.mp (hdisj_lw σ (by simp [Val.containsSym, hc]))).1)
      (h := .step h .fst) (Ω_cur := Ω_cur) (Ω_next := Ω_mid) hnotAbs
      (by simp [State.lookup, hlook]) (by simp [State.update, hlook, hupd_mid])
      (fun σ hσ => hfresh_all σ (by simp [Val.containsSym, hσ]))
      (fun σ hc => hsym_u σ (by simp [Val.containsSym, hc]))
    have hfresh_mid : ∀ σ, w₁.containsSym σ = Bool.true → Ω_mid.FreshSym σ := fun σ hσ₁ => by
      have hfresh_cur := hfresh_all σ (by simp [Val.containsSym, hσ₁])
      have hw₀_no : w₀.containsSym σ = Bool.false := by
        cases hc : w₀.containsSym σ with | false => rfl | true => rw [hdisj σ hc] at hσ₁; cases hσ₁
      have hu₁_no := State.FreshSym.containsSym_false_of_lookup_priv hfresh_cur (by simp [State.lookup, hlook] : Ω_cur.lookup (.step h .snd) = some u₁)
      exact State.FreshSym.of_update_not_insideAbs hnotAbs hupd_mid hfresh_cur (by simp [Val.containsSym, hw₀_no, hu₁_no])
    obtain ⟨ρ_end, h₂, hsym_w₁, hkeep₁⟩ := ih₁ hloan₁ hev₁_l hev₁_r
      (fun σ hc => (Bool.or_eq_false_iff.mp (hdisj_lw σ (by simp [Val.containsSym, hc]))).2)
      (h := .step h .snd) (Ω_cur := Ω_mid) (Ω_next := Ω_next) hnotAbs (by simp [State.lookup, hlook_mid])
      (by simp only [State.update, hlook_mid]; exact (State.update_idem hupd_mid (.pair w₀ w₁)).trans hupd)
      hfresh_mid (fun σ hc => (hkeep₀ (symVar σ) fun σ' hσ' heq => by
        rw [← symVar_inj.mp heq, (Bool.or_eq_false_iff.mp (hdisj_lw σ (by simp [Val.containsSym, hc]))).1] at hσ'; cases hσ').trans
        (hsym_u σ (by simp [Val.containsSym, hc])))
    refine ⟨ρ_end, h₁.trans h₂, fun σ' hc => ?_, fun z hz => ?_⟩
    · simp only [Val.containsSym, Bool.or_eq_true] at hc
      rcases hc with hc₀ | hc₁
      · exact (hkeep₁ (symVar σ') fun σ'' hc₁' heq => by
          rw [← symVar_inj.mp heq, hdisj σ' hc₀] at hc₁'; cases hc₁').trans (hsym_w₀ σ' hc₀)
      · exact hsym_w₁ σ' hc₁
    · exact (hkeep₁ z fun σ' hc => hz σ' (by simp [Val.containsSym, hc])).trans
        (hkeep₀ z fun σ' hc => hz σ' (by simp [Val.containsSym, hc]))

private theorem close_copy_envEquiv {S_r : EnvState} {x : Var} {v_r v'_l v'_r : Val}
    {hv : HLLC.Val} {ρ_ref ρ_mid ρ_end ρ'_r : HLLCEnv}
    (hS_r : S_r.WF) (hcopy_r : CopyValEnv .llbcPlus S_r v_r v'_r ρ'_r)
    (hev_r' : EvalVal S_r.Ω ρ'_r v'_r (some hv))
    (hmax_r : ∀ σ, v'_l.containsSym σ = Bool.true → S_r.Ω.maxSym < σ)
    (href_x : ρ_ref.lookup? (progVar x) = some hv)
    (hag_mid : CopyAgree x v'_l ρ_ref S_r.ρ ρ_mid)
    (hsym_end : ∀ σ', v'_r.containsSym σ' = Bool.true → ρ_end.lookup? (symVar σ') = ρ'_r.lookup? (symVar σ'))
    (hkeep_end : ∀ z, (∀ σ', v'_r.containsSym σ' = Bool.true → z ≠ symVar σ') → ρ_end.lookup? z = ρ_mid.lookup? z) :
    StateRelEnv
      { Ω := S_r.Ω.set (.var x) v'_r, ρ := ρ_end }
      { Ω := S_r.Ω.set (.var x) v'_r, ρ := ρ'_r.set (progVar x) hv } := by
  refine StateRelEnv.envEquiv (fun σ hnot => ?_) (fun A hA => ?_) (fun id' w hlook hnb => ?_) (fun idx => ?_)
  · have hr_set : (ρ'_r.set (progVar x) hv).lookup? (symVar σ) = ρ'_r.lookup? (symVar σ) := by
      rw [HLLCEnv.lookup?_set]; simp [(progVar_ne_symVar x σ).symm]
    cases hc : v'_r.containsSym σ
    · have hnot_r : ¬ S_r.Ω.FreshSym σ := mt (fun hf => State.FreshSym.set_of_false hf (.var x) hc) hnot
      obtain ⟨hw, hbase⟩ := hS_r.sym_bound σ hnot_r
      have hvl_no : v'_l.containsSym σ = Bool.false := by
        cases hcl : v'_l.containsSym σ with
        | false => rfl
        | true => exact absurd (State.freshSym_of_maxSym_lt (hmax_r σ hcl)) hnot_r
      have hend : ρ_end.lookup? (symVar σ) = some hw :=
        ((hkeep_end (symVar σ) fun σ' hc' heq => by rw [← symVar_inj.mp heq, hc] at hc'; cases hc').trans
          (hag_mid.lookup?_ne (CopyMod.not_symVar_of_not_contains hvl_no))).trans hbase
      have hr' : ρ'_r.lookup? (symVar σ) = some hw :=
        (hcopy_r.lookup?_eq_of_not_containsSym fun σ' hc' heq => by
          rw [← symVar_inj.mp heq, hc] at hc'; cases hc').trans hbase
      exact ⟨hw, hend, hr_set.trans hr'⟩
    · obtain ⟨hw, hlook_r⟩ := hcopy_r.sym_bound_and_lookup.2.2 σ hc
      exact ⟨hw, (hsym_end σ hc).trans hlook_r, hr_set.trans hlook_r⟩
  · obtain ⟨x₀, b₀, hlook_A⟩ := hS_r.abs_bound A hA
    have hend := ((hkeep_end (backVar A.absId) fun σ' _ => (symVar_ne_backVar σ' A.absId).symm).trans
      (hag_mid.lookup?_ne (CopyMod.not_backVar x v'_l A.absId))).trans hlook_A
    have hr := (by rw [HLLCEnv.lookup?_set]; simp [(progVar_ne_backVar x A.absId).symm] :
      (ρ'_r.set (progVar x) hv).lookup? (backVar A.absId) = ρ'_r.lookup? (backVar A.absId)).trans
      ((hcopy_r.sym_bound_and_lookup.2.1 A.absId).trans hlook_A)
    exact ⟨x₀, b₀, x₀, b₀, hend, hr, .refl _⟩
  · by_cases heq : id' = .var x
    · subst heq; rw [State.set_self] at hlook; injection hlook with hvw; subst hvw
      have hend := ((hkeep_end (progVar x) fun σ' _ => progVar_ne_symVar x σ').trans
        (hag_mid.lookup?_mod (Or.inl rfl))).trans href_x
      exact ⟨hv, hv, hend, by simp [identToHLLC, HLLCEnv.lookup?_set],
        ValLiveAgree.of_evalValWithPrev (EvalValWithPrev.of_evalVal_some hev_r' (some hv))⟩
    · rw [State.set_ne _ _ heq] at hlook
      obtain ⟨hv₀, hlook_id, hevp⟩ := hS_r.val_coherent id' w hlook hnb
      have hne_hllc : identToHLLC id' ≠ progVar x :=
        fun e => heq (identToHLLC_inj (id₁ := id') (id₂ := .var x) |>.mp e)
      have hend := ((hkeep_end (identToHLLC id') fun σ' _ e => by
          cases id' with
          | var y => exact progVar_ne_symVar y σ' e
          | unnamed u => exact anonVar_ne_symVar u σ' e).trans
        (hag_mid.lookup?_ne (CopyMod.not_identToHLLC_of_ne v'_l heq))).trans hlook_id
      have hr := (by rw [HLLCEnv.lookup?_set]; simp [hne_hllc] :
        (ρ'_r.set (progVar x) hv).lookup? (identToHLLC id') = ρ'_r.lookup? (identToHLLC id')).trans
        ((hcopy_r.lookup?_eq_of_not_containsSym fun σ' _ e => by
          cases id' with
          | var y => exact progVar_ne_symVar y σ' e
          | unnamed u => exact anonVar_ne_symVar u σ' e).trans hlook_id)
      exact ⟨hv₀, hv₀, hend, hr, ValLiveAgree.of_evalValWithPrev hevp⟩
  · have hend := (hkeep_end (tmpVar idx) fun σ' _ => (symVar_ne_tmpVar σ' idx).symm).trans
      (hag_mid.lookup?_ne (CopyMod.not_tmpVar x v'_l idx))
    have hr := (by rw [HLLCEnv.lookup?_set]; simp [(progVar_ne_tmpVar x idx).symm] :
      (ρ'_r.set (progVar x) hv).lookup? (tmpVar idx) = ρ'_r.lookup? (tmpVar idx)).trans
      (hcopy_r.lookup?_eq_of_not_containsSym fun σ' _ => (symVar_ne_tmpVar σ' idx).symm)
    exact hend.trans hr.symm

private theorem finish_copy_step_env {R : Loan → Loan → Prop} {S_l S_r : EnvState}
    {p : Place} {v_r v'_r : Val} {ρ'_r : HLLCEnv}
    (hS_l : S_l.WF) (hS_r : S_r.WF)
    (hstep : State.ImmStepRel R S_l.Ω S_r.Ω)
    (hroot_ρ : ∀ w_l, S_l.Ω (.var p.rootVar) = some w_l → w_l.isBot = Bool.false →
      S_r.ρ.lookup? (progVar p.rootVar) = S_l.ρ.lookup? (progVar p.rootVar))
    (hread_r : ReadPlace S_r.Ω .imm p v_r)
    (hcopy_r : CopyValEnv .llbcPlus S_r v_r v'_r ρ'_r)
    (hphase1 : ∀ {x : Var} {v'_l v'_mid : Val} {ρ_ref : HLLCEnv},
      S_l.Ω (.var x) = none →
      S_r.Ω (.var x) = none →
      CopyCtx x v'_l S_l.Ω →
      CopyCtx x v'_l S_r.Ω →
      ValCopyLoanRel R v'_l v'_mid →
      (∀ σ, v'_l.containsSym σ = Bool.true → S_r.Ω.maxSym < σ) →
      CopyAgree x v'_l ρ_ref S_l.ρ ρ_ref →
      ∃ ρ_mid,
        StateRelEnv { Ω := S_l.Ω.set (.var x) v'_l, ρ := ρ_ref }
                    { Ω := S_r.Ω.set (.var x) v'_mid, ρ := ρ_mid } ∧
        CopyAgree x v'_l ρ_ref S_r.ρ ρ_mid) :
    ∃ v_l v'_l ρ'_l,
      ReadPlace S_l.Ω .imm p v_l ∧
      CopyValEnv .llbcPlus S_l v_l v'_l ρ'_l ∧
      ValStateRelEnv v'_l (S_l.stepTo S_l.Ω ρ'_l) v'_r (S_r.stepTo S_r.Ω ρ'_r) := by
  cases hread_r with
  | mk hres_r hlook_r hsize_r =>
    obtain ⟨h_l, v_l, hres_l, hlook_l, hrel_v⟩ := hres_r.of_immStepRel hstep hlook_r
    have hread_l : ReadPlace S_l.Ω .imm p v_l := .mk hres_l hlook_l (hrel_v.sizeof_eq.trans hsize_r)
    have hread_r' : ReadPlace S_r.Ω .imm p v_r := .mk hres_r hlook_r hsize_r
    let s := max S_l.Ω.maxSym (max S_r.Ω.maxSym v'_r.maxSym) + 1
    obtain ⟨v'_l, v'_mid, _, _, hbounds, hcopy_l_st, hloan, hsym⟩ :=
      hrel_v.lift_copyVal hcopy_r.toCopyVal (s := s) (Nat.lt_succ_of_le (Nat.le_max_left _ _))
    obtain ⟨ρ'_l, hcopy_l⟩ := hcopy_l_st.exists_env hS_l.toRhoWF
      fun _ hc hf => hf (State.containsSym_of_lookup_any hlook_l hc)
    obtain ⟨hv_l, hp_l, hev_vl⟩ := hread_l.evalVal_placeHLLCVal hS_l hcopy_l_st.hasNoBotLoanMutIgnored.1
    obtain ⟨hv, hp_r, hev_vr⟩ := hread_r'.evalVal_placeHLLCVal hS_r hcopy_r.toCopyVal.hasNoBotLoanMutIgnored.1
    obtain ⟨w_l, hw_l, hnb_wl⟩ := hread_l.exists_rootVar_not_bot hcopy_l_st.hasNoBotLoanMutIgnored.1
    have hp_eq : some hv = some hv_l :=
      hp_r.symm.trans ((placeHLLCVal_congr_rootVar (hroot_ρ w_l hw_l hnb_wl)).trans hp_l)
    injection hp_eq with hvv; subst hvv
    have hev_v'l := hcopy_l.evalVal_copy_of_readPlace hread_l hev_vl
    have hev_v'r := hcopy_r.evalVal_copy_of_readPlace hread_r' hev_vr
    refine ⟨v_l, v'_l, ρ'_l, hread_l, hcopy_l, fun x hv_l? hv_r? hx_l hx_r hev_l' hev_r' => ?_⟩
    cases hev_l'.det hev_v'l; cases hev_r'.det hev_v'r
    let ρ_ref := ρ'_l.set (progVar x) hv
    have hmax_r : ∀ σ, v'_l.containsSym σ = Bool.true → S_r.Ω.maxSym < σ := fun σ hc =>
      Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
        (hbounds σ hc).1
    have hdisj_lr : ∀ σ, v'_l.containsSym σ = Bool.true → v'_r.containsSym σ = Bool.false := fun σ hc => by
      cases hcr : v'_r.containsSym σ with
      | false => rfl
      | true =>
        exact False.elim (Nat.not_lt_of_ge (Val.le_maxSym_of_containsSym hcr)
          (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
            (hbounds σ hc).1))
    have hc_l : CopyCtx x v'_l S_l.Ω :=
      ⟨hS_l.uniqueLoanShr, hx_l, hloan.containsLoanShr_false_left, fun _ hc => hcopy_l.freshSym_of_containsSym hc⟩
    have hc_r : CopyCtx x v'_l S_r.Ω :=
      ⟨hS_r.uniqueLoanShr, hx_r, hloan.containsLoanShr_false_left, fun σ hc => State.freshSym_of_maxSym_lt (hmax_r σ hc)⟩
    have hag₀ : CopyAgree x v'_l ρ_ref S_l.ρ ρ_ref :=
      ⟨fun _ _ => rfl, fun z hz => by
        have hne_z : z ≠ progVar x := fun e => hz (Or.inl e)
        exact (by simp [ρ_ref, HLLCEnv.lookup?_set, hne_z] : ρ_ref.lookup? z = ρ'_l.lookup? z).trans
          (hcopy_l.lookup?_eq_of_not_containsSym fun σ hc e => hz (Or.inr ⟨σ, hc, e⟩))⟩
    obtain ⟨ρ_mid, hrel₁, hag_mid⟩ := hphase1 hx_l hx_r hc_l hc_r hloan hmax_r hag₀
    have hfresh_phase2 : ∀ σ, v'_r.containsSym σ = Bool.true → (S_r.Ω.set (.var x) v'_mid).FreshSym σ := fun σ hc_r =>
      State.FreshSym.set_of_false (hsym.freshSym_of_containsSym hc_r) (.var x) (by
        rw [hloan.containsSym_eq σ]
        cases hcl : v'_l.containsSym σ with
        | false => rfl
        | true => rw [hdisj_lr σ hcl] at hc_r; cases hc_r)
    obtain ⟨ρ_end, hrel₂, hsym_end, hkeep_end⟩ := hsym.stateRelEnv_of_update hloan hev_v'l hev_v'r hdisj_lr
      (h := .id (.var x)) (Ω_cur := S_r.Ω.set (.var x) v'_mid) (Ω_next := S_r.Ω.set (.var x) v'_r) rfl
      (State.set_self S_r.Ω (.var x) v'_mid) (by simp [State.update, State.set_set_self])
      hfresh_phase2 (fun σ hc => (hag_mid.lookup?_mod (Or.inr ⟨σ, hc, rfl⟩)).trans
        (by simp [ρ_ref, HLLCEnv.lookup?_set, (progVar_ne_symVar x σ).symm]))
    dsimp only [EnvState.stepTo, HLLCEnv.setOpt]
    exact (hrel₁.trans hrel₂).trans
      (close_copy_envEquiv (S_r := S_r) hS_r hcopy_r hev_v'r hmax_r (by simp [ρ_ref, HLLCEnv.lookup?_set])
        hag_mid hsym_end hkeep_end)

private theorem copy_preserves_envEquiv {Ω : State} {ρ₀ ρ₁ : HLLCEnv}
    {p : Place} {v_r v'_r : Val} {ρ'_r : HLLCEnv}
    (hS_l : ({ Ω := Ω, ρ := ρ₀ } : EnvState).WF)
    (hsym : ∀ σ, ¬ Ω.FreshSym σ → ∃ hv, ρ₀.lookup? (symVar σ) = some hv ∧ ρ₁.lookup? (symVar σ) = some hv)
    (habs : ∀ A ∈ Ω.abs, ∃ x₀ b₀ x₁ b₁,
      ρ₀.lookup? (backVar A.absId) = some (.lam x₀ b₀) ∧
      ρ₁.lookup? (backVar A.absId) = some (.lam x₁ b₁) ∧
      ClosureEquiv (.lam x₀ b₀) (.lam x₁ b₁))
    (hlive : ∀ id w, Ω id = some w → w.isBot = Bool.false →
      ∃ hv₀ hv₁, ρ₀.lookup? (identToHLLC id) = some hv₀ ∧
        ρ₁.lookup? (identToHLLC id) = some hv₁ ∧ ValLiveAgree w hv₀ hv₁)
    (htmp : ∀ idx, ρ₀.lookup? (tmpVar idx) = ρ₁.lookup? (tmpVar idx))
    (hread_r : ReadPlace Ω .imm p v_r)
    (hcopy_r : CopyValEnv .llbcPlus { Ω := Ω, ρ := ρ₁ } v_r v'_r ρ'_r) :
    ∃ v_l v'_l ρ'_l,
      ReadPlace Ω .imm p v_l ∧
      CopyValEnv .llbcPlus { Ω := Ω, ρ := ρ₀ } v_l v'_l ρ'_l ∧
      ValStateRelEnv v'_l ({ Ω := Ω, ρ := ρ'_l }) v'_r ({ Ω := Ω, ρ := ρ'_r }) := by
  let S_l : EnvState := { Ω := Ω, ρ := ρ₀ }
  let S_r : EnvState := { Ω := Ω, ρ := ρ₁ }
  have hS_r : S_r.WF := (StateRelEnv.envEquiv hsym habs hlive htmp).preserves_wf hS_l
  rcases hread_r with ⟨hres_r, hlook_r, hsize_r⟩
  have hread_r : ReadPlace Ω .imm p v_r := .mk hres_r hlook_r hsize_r
  obtain ⟨ρ'_l, hcopy_l⟩ := CopyVal.exists_env (S := S_l) hcopy_r.toCopyVal hS_l.toRhoWF
    fun _ hc hf => hf (State.containsSym_of_lookup_any hlook_r hc)
  obtain ⟨hv, _, hev_vl⟩ := ReadPlace.evalVal_placeHLLCVal hS_l hread_r hcopy_r.toCopyVal.hasNoBotLoanMutIgnored.1
  obtain ⟨hv₁, _, hev_vr⟩ := ReadPlace.evalVal_placeHLLCVal hS_r hread_r hcopy_r.toCopyVal.hasNoBotLoanMutIgnored.1
  have hsym_eq : ∀ σ, ¬ Ω.FreshSym σ → ρ₁.lookup? (symVar σ) = ρ₀.lookup? (symVar σ) := fun σ hn => by
    obtain ⟨w, h₀, h₁⟩ := hsym σ hn; exact h₁.trans h₀.symm
  have hev_vl_as_r : EvalVal Ω ρ₁ v_r (some hv) :=
    hev_vl.congr_find_and_sym (fun _ => rfl)
      (fun σ hc => hsym_eq σ fun hf => hf (State.containsSym_of_lookup_any hlook_r hc))
      (fun _ _ σ hf hc => hsym_eq σ fun hfr => hfr (EnvState.containsSym_of_findSharedLoanVal? hf hc))
  cases hev_vr.det hev_vl_as_r
  have hev_v'l := hcopy_l.evalVal_copy_of_readPlace hread_r hev_vl
  have hev_v'r := hcopy_r.evalVal_copy_of_readPlace hread_r hev_vr
  refine ⟨v_r, v'_r, ρ'_l, hread_r, hcopy_l, fun x hv_l? hv_r? _ _ hev_l' hev_r' => ?_⟩
  cases hev_l'.det hev_v'l; cases hev_r'.det hev_v'r
  dsimp only [EnvState.stepTo, HLLCEnv.setOpt]
  refine StateRelEnv.envEquiv (fun σ hnot => ?_) (fun A hA => ?_) (fun id' w hlook hnb => ?_) (fun idx => ?_)
  · have hl_s : (ρ'_l.set (progVar x) hv).lookup? (symVar σ) = ρ'_l.lookup? (symVar σ) := by
      rw [HLLCEnv.lookup?_set]; simp [(progVar_ne_symVar x σ).symm]
    have hr_s : (ρ'_r.set (progVar x) hv).lookup? (symVar σ) = ρ'_r.lookup? (symVar σ) := by
      rw [HLLCEnv.lookup?_set]; simp [(progVar_ne_symVar x σ).symm]
    cases hc : v'_r.containsSym σ
    · obtain ⟨hw, h₀, h₁⟩ := hsym σ (mt (fun hf => State.FreshSym.set_of_false hf (.var x) hc) hnot)
      exact ⟨hw, hl_s.trans ((hcopy_l.lookup?_eq_of_not_containsSym fun σ' hc' e => by
          rw [← symVar_inj.mp e, hc] at hc'; cases hc').trans h₀),
        hr_s.trans ((hcopy_r.lookup?_eq_of_not_containsSym fun σ' hc' e => by
          rw [← symVar_inj.mp e, hc] at hc'; cases hc').trans h₁)⟩
    · obtain ⟨hw, hlook_r'⟩ := hcopy_r.sym_bound_and_lookup.2.2 σ hc
      exact ⟨hw, hl_s.trans ((EvalVal.lookup?_symVar_eq_of_eq hev_v'l hev_v'r hc).trans hlook_r'),
        hr_s.trans hlook_r'⟩
  · obtain ⟨x₀, b₀, x₁, b₁, h₀, h₁, hcl⟩ := habs A hA
    exact ⟨x₀, b₀, x₁, b₁,
      (by rw [HLLCEnv.lookup?_set]; simp [(progVar_ne_backVar x A.absId).symm] :
        (ρ'_l.set (progVar x) hv).lookup? (backVar A.absId) = _).trans ((hcopy_l.sym_bound_and_lookup.2.1 A.absId).trans h₀),
      (by rw [HLLCEnv.lookup?_set]; simp [(progVar_ne_backVar x A.absId).symm] :
        (ρ'_r.set (progVar x) hv).lookup? (backVar A.absId) = _).trans ((hcopy_r.sym_bound_and_lookup.2.1 A.absId).trans h₁),
      hcl⟩
  · by_cases heq : id' = .var x
    · subst heq; rw [State.set_self] at hlook; injection hlook with hvw; subst hvw
      exact ⟨hv, hv, by simp [identToHLLC, HLLCEnv.lookup?_set], by simp [identToHLLC, HLLCEnv.lookup?_set],
        ValLiveAgree.of_evalValWithPrev (EvalValWithPrev.of_evalVal_some hev_v'r (some hv))⟩
    · rw [State.set_ne _ _ heq] at hlook
      obtain ⟨hv₀, hv₁, h₀, h₁, hal⟩ := hlive id' w hlook hnb
      have hne_id : identToHLLC id' ≠ progVar x := fun e => heq (identToHLLC_inj (id₁ := id') (id₂ := .var x) |>.mp e)
      have hne_sym : ∀ σ', v'_r.containsSym σ' = Bool.true → identToHLLC id' ≠ symVar σ' := fun σ' _ e => by
        cases id' with | var y => exact progVar_ne_symVar y σ' e | unnamed u => exact anonVar_ne_symVar u σ' e
      exact ⟨hv₀, hv₁,
        (by rw [HLLCEnv.lookup?_set]; simp [hne_id] : (ρ'_l.set (progVar x) hv).lookup? _ = _).trans
          ((hcopy_l.lookup?_eq_of_not_containsSym hne_sym).trans h₀),
        (by rw [HLLCEnv.lookup?_set]; simp [hne_id] : (ρ'_r.set (progVar x) hv).lookup? _ = _).trans
          ((hcopy_r.lookup?_eq_of_not_containsSym hne_sym).trans h₁), hal⟩
  · exact ((by rw [HLLCEnv.lookup?_set]; simp [(progVar_ne_tmpVar x idx).symm] :
        (ρ'_l.set (progVar x) hv).lookup? (tmpVar idx) = _).trans
      (hcopy_l.lookup?_eq_of_not_containsSym fun σ' _ => (symVar_ne_tmpVar σ' idx).symm)).trans
      ((htmp idx).trans ((by rw [HLLCEnv.lookup?_set]; simp [(progVar_ne_tmpVar x idx).symm] :
        (ρ'_r.set (progVar x) hv).lookup? (tmpVar idx) = _).trans
        (hcopy_r.lookup?_eq_of_not_containsSym fun σ' _ => (symVar_ne_tmpVar σ' idx).symm)).symm)

private theorem ToAbsEnv.lookup?_progVar_eq {e_u : HLLC.Expr} {w : Val} {As : List RegionAbs}
    {ρ_in ρ_out : HLLCEnv} {idx : Nat} (hto : ToAbsEnv e_u w As ρ_in idx ρ_out) (y : Var) :
    ρ_out.lookup? (progVar y) = ρ_in.lookup? (progVar y) := by
  induction hto with
  | empty _ => rfl
  | plain a _ _ | sharedBorrow a _ _ _ | mutLoan a _ _ _ =>
    rw [HLLCEnv.lookup?_set]; simp [progVar_ne_backVar y a]
  | sharedLoan a _ _ _ =>
    unfold applyToAbsSharedLoanEnv; rw [HLLCEnv.lookup?_set]; simp [progVar_ne_backVar y a]
  | mutBorrow a _ _ _ _ _ _ =>
    unfold applyToAbsMutBorrowEnv; rw [HLLCEnv.lookup?_set]; simp [progVar_ne_backVar y a]
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ihl ihr => exact ihr.trans ihl

private theorem bindValSymsEnv_lookup?_progVar_eq (w : Val) (hw : HLLC.Val) (ρ : HLLCEnv) (y : Var) :
    (bindValSymsEnv w hw ρ).lookup? (progVar y) = ρ.lookup? (progVar y) := by
  induction w generalizing hw ρ with
  | sym σ _ => simp [bindValSymsEnv, HLLCEnv.lookup?_set, progVar_ne_symVar y σ]
  | pair _ _ ih₀ ih₁ => cases hw <;> exact (ih₁ _ _).trans (ih₀ _ _)
  | left _ _ ih | right _ _ ih => cases hw <;> exact ih _ _
  | borrowMut _ _ ih | loanShr _ _ ih => exact ih hw ρ
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl

/-- Preservation of `StateRelEnv` across `copy` across all `StateRelEnv` constructors. -/
theorem copy_preserves_holds {S_l S_r : EnvState} {p : Place} {v_r v'_r : Val} {ρ'_r : HLLCEnv}
    (hS_l : S_l.WF)
    (hrel : StateRelEnv S_l S_r)
    (hread_r : ReadPlace S_r.Ω .imm p v_r)
    (hcopy_r : CopyValEnv .llbcPlus S_r v_r v'_r ρ'_r) :
    ∃ v_l v'_l ρ'_l,
      ReadPlace S_l.Ω .imm p v_l ∧
      CopyValEnv .llbcPlus S_l v_l v'_l ρ'_l ∧
      ValStateRelEnv v'_l (S_l.stepTo S_l.Ω ρ'_l) v'_r (S_r.stepTo S_r.Ω ρ'_r) := by
  have hne_uv : ∀ (x : Var) (u₀ : Unnamed), Ident.unnamed u₀ ≠ .var x := fun _ _ h => Ident.noConfusion h
  induction hrel generalizing v_r v'_r ρ'_r with
  | refl S =>
    exact ⟨v_r, v'_r, ρ'_r, hread_r, hcopy_r, ValStateRelEnv.refl v'_r (S.stepTo S.Ω ρ'_r)⟩
  | @envEquiv Ω ρ₀ ρ₁ hsym habs hlive htmp =>
    exact copy_preserves_envEquiv hS_l hsym habs hlive htmp hread_r hcopy_r
  | @trans S_a S_mid S_b hrel₁ hrel₂ ih₁ ih₂ =>
    have hS_mid := hrel₁.preserves_wf hS_l
    obtain ⟨v_mid, v'_mid, ρ'_mid, hread_mid, hcopy_mid, hval₂⟩ := ih₂ hS_mid hread_r hcopy_r
    obtain ⟨v_l, v'_l, ρ'_l, hread_l, hcopy_l, hval₁⟩ := ih₁ hS_l hread_mid hcopy_mid
    obtain ⟨hv_mid, _, hev_vmid⟩ := hread_mid.evalVal_placeHLLCVal hS_mid hcopy_mid.toCopyVal.hasNoBotLoanMutIgnored.1
    have hev_v'mid := hcopy_mid.evalVal_copy_of_readPlace hread_mid hev_vmid
    refine ⟨v_l, v'_l, ρ'_l, hread_l, hcopy_l, fun x hv_l? hv_r? hx_l hx_r hev_l hev_r => ?_⟩
    have hx_mid : (S_mid.stepTo S_mid.Ω ρ'_mid) (.var x) = none := (hrel₁.var_eq_none_iff x).mp hx_l
    exact (hval₁ x hv_l? (some hv_mid) hx_l hx_mid hev_l hev_v'mid).trans
      (hval₂ x (some hv_mid) hv_r? hx_mid hx_r hev_v'mid hev_r)
  | @toSymbolic S_l Ω_r h₀ w σ₀ τ hw hlook hplain hfreshSym hupd heval hsize hty huniq =>
    have hS_r := (StateRelEnv.toSymbolic hlook hplain hfreshSym hupd heval hsize hty huniq).preserves_wf hS_l
    refine finish_copy_step_env hS_l hS_r (immStepRel_toSymbolic hlook hplain hupd hsize hty)
      (fun _ _ _ => by dsimp [EnvState.stepTo]; rw [HLLCEnv.lookup?_set]; simp [progVar_ne_symVar p.rootVar σ₀])
      hread_r hcopy_r ?_
    intro x v'_l v'_mid ρ_ref hx_l _ hc_l _ hloan hmax_r hag₀
    rw [hloan.eq_of_imp_eq fun _ _ h => h]
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    have hv_no_σ₀ : v'_l.containsSym σ₀ = Bool.false := by
      cases hc : v'_l.containsSym σ₀ with
      | false => rfl
      | true => exact False.elim (State.freshSym_of_maxSym_lt (hmax_r σ₀ hc)
          (State.containsSym_of_lookup_any (State.lookup_of_update hupd) (by simp [Val.containsSym])))
    exact ⟨ρ_ref.set (symVar σ₀) hw,
      StateRelEnv.toSymbolic (S_l := { Ω := S_l.Ω.set (.var x) v'_l, ρ := ρ_ref })
        ((State.lookup_set_ne_root S_l.Ω v'_l hne).trans hlook) hplain
        (State.FreshSym.set_of_false hfreshSym (.var x) hv_no_σ₀)
        (by rw [State.update_set_ne_root S_l.Ω v'_l (.sym σ₀ τ) hne, hupd]; rfl)
        (hc_l.evalVal hag₀ heval fun _ hσ hf => hf (State.containsSym_of_lookup_any hlook hσ))
        hsize hty ((Hole.uniqueAbsIn_set h₀ S_l.Ω (.var x) v'_l).mpr huniq),
      hag₀.set_ne (CopyMod.not_symVar_of_not_contains hv_no_σ₀) hw⟩
  | @moveValue S_l Ω₁ h₀ w u₀ τ hw? ρ' hlook hnoOuter hnotInBor hnotInAbs hupd hfreshAnon heval href hsize hnotBot hty =>
    have hS_r := (StateRelEnv.moveValue hlook hnoOuter hnotInBor hnotInAbs hupd hfreshAnon heval href hsize hnotBot hty).preserves_wf hS_l
    refine finish_copy_step_env hS_l hS_r (immStepRel_moveValue hlook hupd hsize)
      (fun _ hw_l hnb => StateRelEnv.moveValue_lookup?_progVar_eq hS_l hlook hnoOuter hnotInBor hnotInAbs
        hupd hfreshAnon heval href hsize hnotBot hty hw_l hnb) hread_r hcopy_r ?_
    intro x v'_l v'_mid ρ_ref hx_l _ hc_l hc_r hloan _ hag₀
    rw [hloan.eq_of_imp_eq fun _ _ h => h]
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    obtain ⟨ρ_mid, href', hag_mid⟩ := href.copyAgree hc_r hne (hag₀.setOpt_ne (CopyMod.not_anonVar x v'_l u₀) hw?)
    have hcomm := State.set_set_comm Ω₁ w v'_l (hne_uv x u₀)
    have hstep := StateRelEnv.moveValue (S_l := { Ω := S_l.Ω.set (.var x) v'_l, ρ := ρ_ref })
      ((State.lookup_set_ne_root S_l.Ω v'_l hne).trans hlook) hnoOuter hnotInBor hnotInAbs
      (by rw [State.update_set_ne_root S_l.Ω v'_l (.bot τ) hne, hupd]; rfl)
      ((State.set_ne _ _ (hne_uv x u₀)).trans hfreshAnon)
      (hc_l.evalHoleOrVal hag₀ hne heval fun _ hσ hf => hf (State.containsSym_of_lookup_any hlook hσ))
      (by simpa [hcomm] using href') hsize hnotBot hty
    exact ⟨ρ_mid, by simpa [EnvState.stepTo, hcomm] using hstep, hag_mid⟩
  | @toAbs S_l u₀ w As e_src ρ_out hu hsrc htoAbs hnodup hfresh =>
    have hS_r := (StateRelEnv.toAbs hu hsrc htoAbs hnodup hfresh).preserves_wf hS_l
    refine finish_copy_step_env hS_l hS_r (immStepRel_toAbs hu htoAbs.toToAbs)
      (fun _ _ _ => (htoAbs.lookup?_progVar_eq p.rootVar).trans
        (by rw [HLLCEnv.lookup?_erase]; simp [progVar_ne_anonVar p.rootVar u₀])) hread_r hcopy_r ?_
    intro x v'_l v'_mid ρ_ref _ _ _ _ hloan _ hag₀
    rw [hloan.eq_of_imp_eq fun _ _ h => h.1]
    obtain ⟨hsrc', hsrc_novar⟩ := hsrc.copyAgree (v := v'_l) hag₀
    obtain ⟨ρ_mid, htoAbs', hag_mid⟩ := htoAbs.copyAgree hsrc_novar (hag₀.erase_ne (CopyMod.not_anonVar x v'_l u₀))
    have her_eq : ((S_l.Ω.set (.var x) v'_l).erase (.unnamed u₀)).pushAbsList As =
        ((S_l.Ω.erase (.unnamed u₀)).pushAbsList As).set (.var x) v'_l := by
      rw [State.erase_set_comm S_l.Ω v'_l (hne_uv x u₀).symm]; rfl
    have hstep := StateRelEnv.toAbs (S_l := { Ω := S_l.Ω.set (.var x) v'_l, ρ := ρ_ref })
      ((State.set_ne S_l.Ω v'_l (hne_uv x u₀)).trans hu) hsrc' htoAbs' hnodup
      (fun A hA => (hfresh A hA).set (.var x) v'_l)
    exact ⟨ρ_mid, by simpa [EnvState.stepTo, her_eq] using hstep, hag_mid⟩
  | @mergeAbs S_l A₀ A₁ A ρ_out hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    have hS_r := (StateRelEnv.mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut).preserves_wf hS_l
    refine finish_copy_step_env hS_l hS_r (immStepRel_mergeAbs hA₀ hA₁ hmerge.toMergeAbs)
      (fun _ _ _ => by
        cases hmerge with | mk _ =>
        unfold applyMergeAbsHLLC; simp [HLLCEnv.lookup?_set, HLLCEnv.lookup?_erase, progVar_ne_backVar])
      hread_r hcopy_r ?_
    intro x v'_l v'_mid ρ_ref _ _ _ _ hloan _ hag₀
    rw [hloan.eq_of_imp_eq fun _ _ h => h.1]
    obtain ⟨ρ_mid, hmerge', hag_mid⟩ := hmerge.copyAgree hag₀
    refine ⟨ρ_mid, StateRelEnv.mergeAbs (S_l := { Ω := S_l.Ω.set (.var x) v'_l, ρ := ρ_ref })
      hA₀ hA₁ hne hmerge' huniq₀ huniq₁ hfreshAbs
      (fun ℓ h₁ h₂ => State.not_containsLoanShr_set_of_false (hnoDupShr ℓ h₁ h₂) (.var x)
        (hloan.containsLoanShr_false_left ℓ)) (fun ℓ h₁ h₂ => ?_), hag_mid⟩
    obtain ⟨hfl_rem, hA_no⟩ := hnoDupMut ℓ h₁ h₂
    have hno_r : ¬ (((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).containsBorrowShrRes ℓ := fun hbr_r => by
      rcases State.containsLoan_of_containsBorrowShrRes_priv hbr_r with ⟨id', u', hid', hu'⟩ | ⟨B, hB, hB_con⟩
      · exact hfl_rem (Or.inl ⟨id', u', hid', hu'⟩)
      · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
        rcases hB with hB_old | rfl
        · exact hfl_rem (Or.inr ⟨B, hB_old, hB_con⟩)
        · rw [hA_no] at hB_con; cases hB_con
    exact ⟨State.FreshLoan.set_of_false hfl_rem (.var x)
      (hloan.containsLoan_false_left fun _ _ hR heq => hno_r (heq ▸ hR.1 ▸ hR.2)), hA_no⟩
  | @clearAbs S_l A hA hempty huniq =>
    have hS_r := (StateRelEnv.clearAbs hA hempty huniq).preserves_wf hS_l
    refine finish_copy_step_env hS_l hS_r (immStepRel_clearAbs _ _)
      (fun _ _ _ => by dsimp [EnvState.stepTo]; rw [HLLCEnv.lookup?_erase]; simp [progVar_ne_backVar])
      hread_r hcopy_r ?_
    intro x v'_l v'_mid ρ_ref _ _ _ _ hloan _ hag₀
    rw [hloan.eq_of_imp_eq fun _ _ h => h.1]
    exact ⟨ρ_ref.erase (backVar A.absId),
      StateRelEnv.clearAbs (S_l := { Ω := S_l.Ω.set (.var x) v'_l, ρ := ρ_ref }) hA hempty huniq,
      hag₀.erase_ne (CopyMod.not_backVar x v'_l A.absId)⟩
  | @freshMutLoan S_l Ω₁ h₀ w ℓ τ u₀ hw? ρ' hlook hfreshLoan hupd hfreshAnon heval href hsize hnotInShr hnotInAbs hty =>
    have hS_r := (StateRelEnv.freshMutLoan hlook hfreshLoan hupd hfreshAnon heval href hsize hnotInShr hnotInAbs hty).preserves_wf hS_l
    refine finish_copy_step_env hS_l hS_r (immStepRel_freshMutLoan hlook hfreshLoan hupd hsize)
      (fun _ hw_l hnb => StateRelEnv.freshMutLoan_lookup?_progVar_eq hS_l hlook hfreshLoan hupd hfreshAnon
        heval href hsize hnotInShr hnotInAbs hty hw_l hnb) hread_r hcopy_r ?_
    intro x v'_l v'_mid ρ_ref hx_l _ hc_l hc_r hloan _ hag₀
    rw [hloan.eq_of_imp_eq fun _ _ h => h.1]
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    obtain ⟨ρ_mid, href', hag_mid⟩ := href.copyAgree hc_r hne
      (initFreshMutLoanRootEnv_copyAgree w τ hne (hag₀.setOpt_ne (CopyMod.not_anonVar x v'_l u₀) hw?))
    have hcomm := State.set_set_comm Ω₁ (.borrowMut ℓ w) v'_l (hne_uv x u₀)
    have hstep := StateRelEnv.freshMutLoan (S_l := { Ω := S_l.Ω.set (.var x) v'_l, ρ := ρ_ref })
      ((State.lookup_set_ne_root S_l.Ω v'_l hne).trans hlook)
      (State.FreshLoan.set_of_false hfreshLoan (.var x) (hloan.containsLoan_false_left fun _ _ h => h.2))
      (by rw [State.update_set_ne_root S_l.Ω v'_l (.loanMut ℓ τ) hne, hupd]; rfl)
      ((State.set_ne _ _ (hne_uv x u₀)).trans hfreshAnon)
      (hc_l.evalHoleOrVal hag₀ hne heval fun _ hσ hf => hf (State.containsSym_of_lookup_any hlook hσ))
      (by simpa [hcomm] using href') hsize hnotInShr hnotInAbs hty
    exact ⟨ρ_mid, by simpa [EnvState.stepTo, hcomm] using hstep, hag_mid⟩
  | @freshSharedLoan S_l Ω_r h₀ w ℓ₀ hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan =>
    have hS_r := (StateRelEnv.freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan).preserves_wf hS_l
    refine finish_copy_step_env hS_l hS_r (immStepRel_freshSharedLoan hlook hfreshLoan hupd)
      (fun _ _ _ => rfl) hread_r hcopy_r ?_
    intro x v'_l v'_mid ρ_ref hx_l _ _ _ hloan _ hag₀
    rw [hloan.eq_of_imp_eq fun _ _ h => h.1]
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    exact ⟨ρ_ref, StateRelEnv.freshSharedLoan (S_l := { Ω := S_l.Ω.set (.var x) v'_l, ρ := ρ_ref })
      ((State.lookup_set_ne_root S_l.Ω v'_l hne).trans hlook)
      (State.FreshLoan.set_of_false hfreshLoan (.var x) (hloan.containsLoan_false_left fun _ _ h => h.2))
      (by rw [State.update_set_ne_root S_l.Ω v'_l (.loanShr ℓ₀ w) hne, hupd]; rfl)
      hnotLoanShr ((Hole.uniqueAbsIn_set h₀ S_l.Ω (.var x) v'_l).mpr huniq) hnotStepShr hcan, hag₀⟩
  | @reborrowMutBorrow S_l Ω₁ h₀ ℓ₀ ℓ₁ w τ u₀ hw? hlook hfreshLoan hupd hfreshAnon heval hsize huniq hty =>
    have hS_r := (StateRelEnv.reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon heval hsize huniq hty).preserves_wf hS_l
    refine finish_copy_step_env hS_l hS_r (immStepRel_reborrowMutBorrow hlook hfreshLoan hupd)
      (fun _ _ _ => HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (progVar_ne_anonVar p.rootVar u₀) hw?) hread_r hcopy_r ?_
    intro x v'_l v'_mid ρ_ref hx_l _ hc_l _ hloan _ hag₀
    rw [hloan.eq_of_imp_eq fun _ _ h => h.1]
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    have hcomm := State.set_set_comm Ω₁ (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)) v'_l (hne_uv x u₀)
    have hstep := StateRelEnv.reborrowMutBorrow (S_l := { Ω := S_l.Ω.set (.var x) v'_l, ρ := ρ_ref })
      ((State.lookup_set_ne_root S_l.Ω v'_l hne).trans hlook)
      (State.FreshLoan.set_of_false hfreshLoan (.var x) (hloan.containsLoan_false_left fun _ _ h => h.2))
      (by rw [State.update_set_ne_root S_l.Ω v'_l (.borrowMut ℓ₁ w) hne, hupd]; rfl)
      ((State.set_ne _ _ (hne_uv x u₀)).trans hfreshAnon)
      (hc_l.evalHoleOrVal hag₀ hne heval fun _ hσ hf => hf (State.containsSym_of_lookup_any hlook hσ))
      hsize ((Hole.uniqueAbsIn_set h₀ S_l.Ω (.var x) v'_l).mpr huniq) hty
    exact ⟨ρ_ref.setOpt (anonVar u₀) hw?, by simpa [EnvState.stepTo, hcomm] using hstep,
      hag₀.setOpt_ne (CopyMod.not_anonVar x v'_l u₀) hw?⟩
  | @freshSharedBorrow S_l h₀ ℓ w u₀ τ hw? hlook hfreshAnon heval hty =>
    have hS_r := (StateRelEnv.freshSharedBorrow hlook hfreshAnon heval hty).preserves_wf hS_l
    refine finish_copy_step_env hS_l hS_r (immStepRel_freshSharedBorrow _ _ _ _)
      (fun _ _ _ => HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (progVar_ne_anonVar p.rootVar u₀) hw?) hread_r hcopy_r ?_
    intro x v'_l v'_mid ρ_ref hx_l _ hc_l _ hloan _ hag₀
    rw [hloan.eq_of_imp_eq fun _ _ h => h.1]
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    have hcomm := State.set_set_comm S_l.Ω (.borrowShr ℓ τ) v'_l (hne_uv x u₀)
    have hstep := StateRelEnv.freshSharedBorrow (S_l := { Ω := S_l.Ω.set (.var x) v'_l, ρ := ρ_ref })
      ((State.lookup_set_ne_root S_l.Ω v'_l hne).trans hlook)
      ((State.set_ne _ _ (hne_uv x u₀)).trans hfreshAnon)
      (hc_l.evalHoleOrVal hag₀ hne heval fun _ hσ hf => hf (State.containsSym_of_lookup_any hlook hσ)) hty
    exact ⟨ρ_ref.setOpt (anonVar u₀) hw?, by simpa [EnvState.stepTo, hcomm] using hstep,
      hag₀.setOpt_ne (CopyMod.not_anonVar x v'_l u₀) hw?⟩
  | @reborrowSharedLoan S_l Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ w v_keep v_fresh splits absId regions hw?
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    have hS_r := (StateRelEnv.reborrowSharedLoan (regions := regions) hlook hpart hfreshLoan hfreshAbs hupd
      hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits).preserves_wf hS_l
    refine finish_copy_step_env hS_l hS_r
      (immStepRel_reborrowSharedLoan hlook hpart hfreshLoan hfreshSplits hneSplits hnodupSplits hupd hrew hrewSplits)
      (fun _ _ _ => by
        dsimp [EnvState.stepTo]; rw [HLLCEnv.lookup?_set]
        simp only [progVar_ne_backVar p.rootVar absId, ↓reduceIte]
        exact bindValSymsEnv_lookup?_progVar_eq v_fresh (hw?.getD (defaultHLLCVal v_fresh.ty)) S_l.ρ p.rootVar)
      hread_r hcopy_r ?_
    intro x v'_l v'_mid ρ_ref hx_l _ hc_l _ hloan hmax_r hag₀
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    have hx₁ : Ω₁ (.var x) = none := (State.update_eq_none_iff hlook hupd (.var x)).mpr hx_l
    have hx₂ : Ω₂ (.var x) = none := (hrew.eq_none_iff (.var x)).mp hx₁
    have hno_sym : ∀ σ, v_fresh.containsSym σ = Bool.true → v'_l.containsSym σ = Bool.false := fun σ hσ => by
      cases hc : v'_l.containsSym σ with
      | false => rfl
      | true =>
        obtain ⟨vh_sym, τ_sym, hvh_sym⟩ := Val.exists_lookup_sym_of_containsSym hσ
        have hstep₁ : Ω₁.lookup (h_loan.step .loanShr) = some v_fresh := by simp [State.lookup, State.lookup_of_update hupd]
        have hlook_sym₁ : Ω₁.lookup ((h_loan.step .loanShr).append vh_sym) = some (.sym σ τ_sym) := by
          rw [State.lookup_append hstep₁ vh_sym, hvh_sym]
        have hcon₃ : Ω₃.containsSym σ := State.containsSym_of_lookup_any
          (hrewSplits.lookup_sym_preserve (hrew.lookup_sym_preserve hlook_sym₁)) (by simp [Val.containsSym])
        exact False.elim (State.freshSym_of_maxSym_lt (hmax_r σ hc) (State.containsSym_pushAbs_of_containsSym
          (A := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) hcon₃))
    have hpart' := hpart.set_of_not_containsSym_fresh (.var x) hno_sym
    obtain ⟨v'_mid0, hstep₀, hlist⟩ := ValCopyLoanRel.to_fst_and_list hneSplits hnodupSplits hloan
    have hrew_trans := RewriteBorrowShrRes.trans (hrew.set_ne_root hx₁ v'_l)
      (hstep₀.rewriteBorrowShrRes (h := .id (.var x)) (Ω_cur := Ω₂.set (.var x) v'_l) (Ω_next := Ω₂.set (.var x) v'_mid0)
        rfl (State.set_self Ω₂ (.var x) v'_l) (by simp [State.update, State.set_set_self]))
    have hnoMixed_set : (S_l.Ω.set (.var x) v'_l).NoMixedLoans :=
      hS_l.wf_Ω.noMixedLoans.set_of_no_loans (.var x) hloan.containsLoanShr_false_left
        hloan.containsLoanMut_false_left hloan.containsBorrowMut_false_left
    have hlook_set : ({ Ω := S_l.Ω.set (.var x) v'_l, ρ := ρ_ref } : EnvState).lookup h_loan = some (.loanShr ℓ₀ w) :=
      (State.lookup_set_ne_root S_l.Ω v'_l hne).trans hlook
    have hupd_set : (S_l.Ω.set (.var x) v'_l).update h_loan (.loanShr ℓ₁ v_fresh) = some (Ω₁.set (.var x) v'_l) := by
      rw [State.update_set_ne_root S_l.Ω v'_l (.loanShr ℓ₁ v_fresh) hne, hupd]; rfl
    have hnoLoanShr_set : ¬ (Ω₁.set (.var x) v'_l).containsLoanShr ℓ₀ :=
      State.not_containsLoanShr_set_of_false hnoLoanShr (.var x) (hloan.containsLoanShr_false_left ℓ₀)
    refine ⟨(bindValSymsOptEnv v_fresh hw? ρ_ref).set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))),
      StateRelEnv.reborrowSharedLoan (S_l := { Ω := S_l.Ω.set (.var x) v'_l, ρ := ρ_ref }) hlook_set hpart'
        (State.FreshLoan.set_of_false hfreshLoan (.var x) (hloan.containsLoan_false_left fun _ _ h => h.1))
        (hfreshAbs.set (.var x) v'_l) hupd_set hnoLoanShr_set hrew_trans
        (hc_l.evalHoleOrVal hag₀ hne heval fun _ hσ hf => hf (State.containsSym_of_lookup_any hlook hσ))
        (Or.inr (StateRel.reborrowSharedLoan_freshLoan_of_noMixedLoans hnoMixed_set hlook_set hpart' hupd_set hnoLoanShr_set hrew_trans))
        hnodupInner ?_ ((Hole.uniqueAbsIn_set h_loan S_l.Ω (.var x) v'_l).mpr huniq)
        (fun p' hp' => State.FreshLoan.set_of_false (hfreshSplits p' hp') (.var x)
          (hloan.containsLoan_false_left fun _ _ h => h.2.1 p' hp'))
        hneSplits hnodupSplits (hrewSplits.set_splits hx₂ hlist),
      (bindValSymsOptEnv_copyAgree v_fresh hw? hno_sym hag₀).set_ne (CopyMod.not_backVar x v'_l absId) _⟩
    intro Ω_c' hupd_c' ℓ' hmem'
    obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
    rw [State.update_set_ne_root S_l.Ω v'_l (.lit .unit) hne, hupd_c] at hupd_c'
    injection hupd_c' with hEq; subst hEq
    obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
    exact ⟨State.not_containsLoanShr_set_of_false h₁ (.var x) (hloan.containsLoanShr_false_left ℓ'),
      State.not_containsLoanMut_set_of_false h₂ (.var x) (hloan.containsLoanMut_false_left ℓ'),
      State.not_containsBorrowMut_set_of_false h₃ (.var x) (hloan.containsBorrowMut_false_left ℓ')⟩
  | @absEndSharedLoan S_l Ω_r h₀ ℓ w hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    have hS_r := (StateRelEnv.absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq).preserves_wf hS_l
    refine finish_copy_step_env hS_l hS_r (immStepRel_absEndSharedLoan hinAbs hlook hnoBor hupd)
      (fun _ _ _ => rfl) hread_r hcopy_r ?_
    intro x v'_l v'_mid ρ_ref hx_l _ _ _ hloan _ hag₀
    rw [hloan.eq_of_imp_eq fun _ _ h => h.1]
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    exact ⟨ρ_ref, StateRelEnv.absEndSharedLoan (S_l := { Ω := S_l.Ω.set (.var x) v'_l, ρ := ρ_ref }) hinAbs
      ((State.lookup_set_ne_root S_l.Ω v'_l hne).trans hlook)
      (State.not_containsBorrowShrRes_set_of_false hnoBor (.var x) (hloan.containsBorrowShrRes_false_left fun _ _ h => h.2))
      (by rw [State.update_set_ne_root S_l.Ω v'_l w hne, hupd]; rfl)
      (State.FreshLoan.set_of_false hfreshLoan (.var x) (hloan.containsLoan_false_left fun _ _ h => h.2))
      ((Hole.uniqueAbsIn_set h₀ S_l.Ω (.var x) v'_l).mpr huniq), hag₀⟩
  | @absEndDupSharedBorrow S_l A ℓ τ₁ τ₂ pre suf hA hvals hloan_ex huniq =>
    have hS_r := (StateRelEnv.absEndDupSharedBorrow hA hvals hloan_ex huniq).preserves_wf hS_l
    refine finish_copy_step_env hS_l hS_r (immStepRel_absEndDupSharedBorrow hA hvals)
      (fun _ _ _ => rfl) hread_r hcopy_r ?_
    intro x v'_l v'_mid ρ_ref hx_l _ _ _ hloan _ hag₀
    rw [hloan.eq_of_imp_eq fun _ _ h => h.1]
    obtain ⟨h_l, v_l, hlook_l⟩ := hloan_ex
    have hne_l := State.root_ne_id_of_lookup_of_eq_none hlook_l hx_l
    exact ⟨ρ_ref, StateRelEnv.absEndDupSharedBorrow (S_l := { Ω := S_l.Ω.set (.var x) v'_l, ρ := ρ_ref }) hA hvals
      ⟨h_l, v_l, (State.lookup_set_ne_root S_l.Ω v'_l hne_l).trans hlook_l⟩ huniq, hag₀⟩
  | @reborrowSharedBorrow S_l Ω₁ Ω₂ Ω_r h_loan ℓ₀ ℓ₁ w v_keep v_fresh splits absId regions hw?
      hloan_look hpart hfreshLoan hfreshAbs hupd hrew heval hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    have hS_r := (StateRelEnv.reborrowSharedBorrow (regions := regions) hloan_look hpart hfreshLoan hfreshAbs hupd
      hrew heval hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits).preserves_wf hS_l
    refine finish_copy_step_env hS_l hS_r
      (immStepRel_reborrowSharedBorrow hloan_look hpart hfreshLoan hfreshSplits hneSplits hnodupSplits hupd hrew hrewSplits)
      (fun _ _ _ => by
        dsimp [EnvState.stepTo]; rw [HLLCEnv.lookup?_set]
        simp only [progVar_ne_backVar p.rootVar absId, ↓reduceIte]
        exact bindValSymsEnv_lookup?_progVar_eq v_fresh (hw?.getD (defaultHLLCVal v_fresh.ty)) S_l.ρ p.rootVar)
      hread_r hcopy_r ?_
    intro x v'_l v'_mid ρ_ref hx_l _ hc_l _ hloan hmax_r hag₀
    have hne := State.root_ne_id_of_lookup_of_eq_none hloan_look hx_l
    have hx₁ : Ω₁ (.var x) = none := (State.update_eq_none_iff hloan_look hupd (.var x)).mpr hx_l
    have hx₂ : Ω₂ (.var x) = none := (hrew.eq_none_iff (.var x)).mp hx₁
    have hno_sym : ∀ σ, v_fresh.containsSym σ = Bool.true → v'_l.containsSym σ = Bool.false := fun σ hσ => by
      cases hc : v'_l.containsSym σ with
      | false => rfl
      | true =>
        let A_new : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }
        have hcon_r : (Ω_r.pushAbs A_new).containsSym σ :=
          Or.inr ⟨A_new, by simp [State.pushAbs], by simp [A_new, RegionAbs.containsSym, Val.containsSym, hσ]⟩
        exact False.elim (State.freshSym_of_maxSym_lt (hmax_r σ hc) hcon_r)
    obtain ⟨v'_mid0, hstep₀, hlist⟩ := ValCopyLoanRel.to_fst_and_list hneSplits hnodupSplits hloan
    refine ⟨(bindValSymsOptEnv v_fresh hw? ρ_ref).set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))),
      StateRelEnv.reborrowSharedBorrow (S_l := { Ω := S_l.Ω.set (.var x) v'_l, ρ := ρ_ref })
        ((State.lookup_set_ne_root S_l.Ω v'_l hne).trans hloan_look)
        (hpart.set_of_not_containsSym_fresh (.var x) hno_sym)
        (State.FreshLoan.set_of_false hfreshLoan (.var x) (hloan.containsLoan_false_left fun _ _ h => h.1))
        (hfreshAbs.set (.var x) v'_l)
        (by rw [State.update_set_ne_root S_l.Ω v'_l (.loanShr ℓ₀ v_keep) hne, hupd]; rfl)
        (RewriteBorrowShr.trans (hrew.set_ne_root hx₁ v'_l)
          (hstep₀.rewriteBorrowShr (h := .id (.var x)) (Ω_cur := Ω₂.set (.var x) v'_l) (Ω_next := Ω₂.set (.var x) v'_mid0)
            rfl (State.set_self Ω₂ (.var x) v'_l) (by simp [State.update, State.set_set_self])))
        (hc_l.evalHoleOrVal hag₀ hne heval fun _ hσ hf => hf (State.containsSym_of_lookup_any hloan_look hσ))
        hnodupInner ?_ ((Hole.uniqueAbsIn_set h_loan S_l.Ω (.var x) v'_l).mpr huniq)
        (fun p' hp' => State.FreshLoan.set_of_false (hfreshSplits p' hp') (.var x)
          (hloan.containsLoan_false_left fun _ _ h => h.2.1 p' hp'))
        hneSplits hnodupSplits (hrewSplits.set_splits hx₂ hlist),
      (bindValSymsOptEnv_copyAgree v_fresh hw? hno_sym hag₀).set_ne (CopyMod.not_backVar x v'_l absId) _⟩
    intro Ω_c' hupd_c' ℓ' hmem'
    obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hloan_look (.lit .unit)
    rw [State.update_set_ne_root S_l.Ω v'_l (.lit .unit) hne, hupd_c] at hupd_c'
    injection hupd_c' with hEq; subst hEq
    obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
    exact ⟨State.not_containsLoanShr_set_of_false h₁ (.var x) (hloan.containsLoanShr_false_left ℓ'),
      State.not_containsLoanMut_set_of_false h₂ (.var x) (hloan.containsLoanMut_false_left ℓ'),
      State.not_containsBorrowMut_set_of_false h₃ (.var x) (hloan.containsBorrowMut_false_left ℓ')⟩
  | @absClearValue S_l A w pre suf hA hplain hvals huniq =>
    have hS_r := (StateRelEnv.absClearValue hA hplain hvals huniq).preserves_wf hS_l
    refine finish_copy_step_env hS_l hS_r (immStepRel_absClearValue hA hvals) (fun _ _ _ => rfl) hread_r hcopy_r ?_
    intro x v'_l v'_mid ρ_ref _ _ _ _ hloan _ hag₀
    rw [hloan.eq_of_imp_eq fun _ _ h => h.1]
    exact ⟨ρ_ref, StateRelEnv.absClearValue (S_l := { Ω := S_l.Ω.set (.var x) v'_l, ρ := ρ_ref }) hA hplain hvals huniq, hag₀⟩
  | @absDeconstructPair S_l A v₀ v₁ pre suf hA hvals hplain₀ hplain₁ huniq =>
    have hS_r := (StateRelEnv.absDeconstructPair hA hvals hplain₀ hplain₁ huniq).preserves_wf hS_l
    refine finish_copy_step_env hS_l hS_r (immStepRel_absDeconstructPair hA hvals) (fun _ _ _ => rfl) hread_r hcopy_r ?_
    intro x v'_l v'_mid ρ_ref _ _ _ _ hloan _ hag₀
    rw [hloan.eq_of_imp_eq fun _ _ h => h.1]
    exact ⟨ρ_ref, StateRelEnv.absDeconstructPair (S_l := { Ω := S_l.Ω.set (.var x) v'_l, ρ := ρ_ref }) hA hvals hplain₀ hplain₁ huniq, hag₀⟩
  | @absDeconstructSum S_l A w w₀ τ pre suf hA hw hvals hplain huniq =>
    have hS_r := (StateRelEnv.absDeconstructSum hA hw hvals hplain huniq).preserves_wf hS_l
    refine finish_copy_step_env hS_l hS_r (immStepRel_absDeconstructSum hA hw hvals) (fun _ _ _ => rfl) hread_r hcopy_r ?_
    intro x v'_l v'_mid ρ_ref _ _ _ _ hloan _ hag₀
    rw [hloan.eq_of_imp_eq fun _ _ h => h.1]
    exact ⟨ρ_ref, StateRelEnv.absDeconstructSum (S_l := { Ω := S_l.Ω.set (.var x) v'_l, ρ := ρ_ref }) hA hw hvals hplain huniq, hag₀⟩
  | @anonValue S_l u₀ w hw? hfreshAnon hclear heval =>
    have hS_r := (StateRelEnv.anonValue hfreshAnon hclear heval).preserves_wf hS_l
    refine finish_copy_step_env hS_l hS_r (immStepRel_anonValue hclear)
      (fun _ _ _ => HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (progVar_ne_anonVar p.rootVar u₀) hw?) hread_r hcopy_r ?_
    intro x v'_l v'_mid ρ_ref _ _ hc_l _ hloan hmax_r hag₀
    rw [hloan.eq_of_imp_eq fun _ _ h => h.1]
    have hcomm := State.set_set_comm S_l.Ω w v'_l (hne_uv x u₀)
    have hstep := StateRelEnv.anonValue (S_l := { Ω := S_l.Ω.set (.var x) v'_l, ρ := ρ_ref })
      ((State.set_ne _ _ (hne_uv x u₀)).trans hfreshAnon) hclear
      (hc_l.evalValDefault hag₀ heval fun σ hσ => by
        cases hc : v'_l.containsSym σ with
        | false => rfl
        | true => exact False.elim (State.freshSym_of_maxSym_lt (hmax_r σ hc)
            (Or.inl ⟨.unnamed u₀, w, State.set_self _ _ _, hσ⟩)))
    exact ⟨ρ_ref.setOpt (anonVar u₀) hw?, by simpa [EnvState.stepTo, hcomm] using hstep,
      hag₀.setOpt_ne (CopyMod.not_anonVar x v'_l u₀) hw?⟩
  | @absPerm S_l A vals' hA hperm huniq =>
    have hS_r := (StateRelEnv.absPerm hA hperm huniq).preserves_wf hS_l
    refine finish_copy_step_env hS_l hS_r (immStepRel_absPerm hA hperm)
      (fun _ _ _ => by dsimp [EnvState.permAbsVals]; unfold applyAbsPermHLLC; simp [HLLCEnv.lookup?_set, progVar_ne_backVar])
      hread_r hcopy_r ?_
    intro x v'_l v'_mid ρ_ref _ _ _ _ hloan _ hag₀
    rw [hloan.eq_of_imp_eq fun _ _ h => h.1]
    exact ⟨applyAbsPermHLLC A vals' ρ_ref,
      StateRelEnv.absPerm (S_l := { Ω := S_l.Ω.set (.var x) v'_l, ρ := ρ_ref }) hA hperm huniq,
      applyAbsPermHLLC_copyAgree A vals' hag₀⟩
  | @substLoan S_l ℓ_new ℓ_old hfresh hvalid =>
    have hS_r := (StateRelEnv.substLoan hfresh hvalid).preserves_wf hS_l
    refine finish_copy_step_env hS_l hS_r (immStepRel_substLoan hfresh) (fun _ _ _ => rfl) hread_r hcopy_r ?_
    intro x v'_l v'_mid ρ_ref hx_l _ _ _ hloan _ hag₀
    rw [hloan.substLoan_eq fun _ _ h => h.2.2]
    have hsub_eq : (S_l.Ω.set (.var x) v'_l).substLoan ℓ_new ℓ_old =
        (S_l.Ω.substLoan ℓ_new ℓ_old).set (.var x) (v'_l.substLoan ℓ_new ℓ_old) := by
      apply State.ext
      · intro id'; simp only [State.set_apply, State.substLoan_apply]
        by_cases h₁ : id' == .var x <;> simp [h₁]
      · rfl
    have hstep := StateRelEnv.substLoan (S_l := { Ω := S_l.Ω.set (.var x) v'_l, ρ := ρ_ref })
      (State.FreshLoan.set_of_false hfresh (.var x) (hloan.containsLoan_false_left fun _ _ h => h.2.1))
      (State.ValidSubstLoan.set_of_copyVal hx_l
        (hloan.containsLoanMut_false_left ℓ_old) (hloan.containsBorrowMut_false_left ℓ_old)
        (hloan.containsLoanShr_false_left ℓ_old)
        (fun hnbr => hloan.containsBorrowShrRes_false_left fun _ _ hR heq => hnbr (heq ▸ hR.1)) hvalid)
    exact ⟨ρ_ref, by simpa [EnvState.stepTo, hsub_eq] using hstep, hag₀⟩
  | @botCongr S_l Ω_r h₀ τ₁ τ₂ hlook hupd hty huniq =>
    have hS_r := (StateRelEnv.botCongr hlook hupd hty huniq).preserves_wf hS_l
    refine finish_copy_step_env hS_l hS_r (immStepRel_botCongr hlook hupd hty) (fun _ _ _ => rfl) hread_r hcopy_r ?_
    intro x v'_l v'_mid ρ_ref hx_l _ _ _ hloan _ hag₀
    rw [hloan.eq_of_imp_eq fun _ _ h => h]
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    exact ⟨ρ_ref, StateRelEnv.botCongr (S_l := { Ω := S_l.Ω.set (.var x) v'_l, ρ := ρ_ref })
      ((State.lookup_set_ne_root S_l.Ω v'_l hne).trans hlook)
      (by rw [State.update_set_ne_root S_l.Ω v'_l (.bot τ₂) hne, hupd]; rfl)
      hty ((Hole.uniqueAbsIn_set h₀ S_l.Ω (.var x) v'_l).mpr huniq), hag₀⟩
  | @borrowCongr S_l Ω_r h₀ ℓ τ₁ τ₂ v₁ v₂ hv hlook hupd hty huniq =>
    have hS_r := (StateRelEnv.borrowCongr hv hlook hupd hty huniq).preserves_wf hS_l
    refine finish_copy_step_env hS_l hS_r (immStepRel_borrowCongr hv hlook hupd hty) (fun _ _ _ => rfl) hread_r hcopy_r ?_
    intro x v'_l v'_mid ρ_ref hx_l _ _ _ hloan _ hag₀
    rw [hloan.eq_of_imp_eq fun _ _ h => h]
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    exact ⟨ρ_ref, StateRelEnv.borrowCongr (S_l := { Ω := S_l.Ω.set (.var x) v'_l, ρ := ρ_ref }) hv
      ((State.lookup_set_ne_root S_l.Ω v'_l hne).trans hlook)
      (by rw [State.update_set_ne_root S_l.Ω v'_l v₂ hne, hupd]; rfl)
      hty ((Hole.uniqueAbsIn_set h₀ S_l.Ω (.var x) v'_l).mpr huniq), hag₀⟩


end LeanDev.LLBCSharp
