import LeanDev.LLBCSharp.Reorg.ExpandPair.Helpers
import LeanDev.LLBCSharp.Reborrow.Closure

namespace LeanDev.LLBCSharp

theorem Hole.uniqueAbsIn_iff_of_update {Ω Ω' : State} {h h' : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    h'.UniqueAbsIn Ω ↔ h'.UniqueAbsIn Ω' := by
  unfold UniqueAbsIn State.UniqueAbsAt
  cases habs : h'.absId? with
  | none => simp
  | some a =>
    simp only []
    rw [State.countP_absId_eq_of_update a hupd]

theorem RewriteBorrowShr.comm_expandPair
    {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {Ω'_₂ : State}
    (hlook : Ω₂.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hfresh₀ : Ω₂.FreshSym σ₀)
    (hfresh₁ : Ω₂.FreshSym σ₁)
    (_hne : σ₀ ≠ σ₁)
    (hupd : Ω₂.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_₂)
    (huniq : h.UniqueAbsIn Ω₂) :
    ∃ Ω'_₁, Ω₁.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_₁ ∧
      RewriteBorrowShr ℓ₀ ℓ₁ Ω'_₁ Ω'_₂ ∧
      Ω₁.lookup h = some (.sym σ (.pair τ₀ τ₁)) ∧
      Ω₁.FreshSym σ₀ ∧ Ω₁.FreshSym σ₁ ∧ h.UniqueAbsIn Ω₁ := by
  induction hrew generalizing Ω'_₂ with
  | refl =>
    exact ⟨Ω'_₂, hupd, .refl _, hlook, hfresh₀, hfresh₁, huniq⟩
  | @step Ω_a Ω_b h_b τ_b hprev hlook_b hupd_b huniq_b ih =>
    have hatom_sym : (Val.sym σ (.pair τ₀ τ₁)).IsAtomic := Val.isAtomic_sym σ (.pair τ₀ τ₁)
    have hlook_b₂ : Ω_b.lookup h_b = some (.borrowShr ℓ₁ τ_b) := State.lookup_of_update hupd_b
    rcases Hole.trichotomy_of_lookup_isAtomic hlook hatom_sym hlook_b₂ with ⟨vh, heq⟩ | hdisj
    · have hl : (Val.borrowShr ℓ₁ τ_b).lookup vh = some (.sym σ (.pair τ₀ τ₁)) := by
        have hl' := hlook; rw [heq, State.lookup_append hlook_b₂ vh] at hl'; exact hl'
      obtain ⟨_, heq'⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr _) hl
      cases heq'
    · have hdisj' : h_b.Disjoint h := hdisj.symm
      have hlook_a : Ω_a.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
        rw [← State.lookup_of_update_disjoint hdisj' hupd_b, hlook]
      obtain ⟨Ω'_a, hupd_a, _⟩ := State.update_lookup_self hlook_a (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))
      obtain ⟨Ω_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj' hupd_b hupd_a
      rw [hupd] at hc₁; injection hc₁ with heq; subst heq
      have hfresh₀_a : Ω_a.FreshSym σ₀ :=
        State.FreshSym.of_lookup_false_update hlook_b hupd_b (by simp [Val.containsSym])
          (Hole.uniqueAbsIn_iff_countP.mp huniq_b) hfresh₀
      have hfresh₁_a : Ω_a.FreshSym σ₁ :=
        State.FreshSym.of_lookup_false_update hlook_b hupd_b (by simp [Val.containsSym])
          (Hole.uniqueAbsIn_iff_countP.mp huniq_b) hfresh₁
      have huniq_a : h.UniqueAbsIn Ω_a := (Hole.uniqueAbsIn_iff_of_update hupd_b).mpr huniq
      obtain ⟨Ω'_₁, hupd_₁, hrew', hlook_₁, hfresh₀_₁, hfresh₁_₁, huniq_₁⟩ :=
        ih hlook_a hfresh₀_a hfresh₁_a hupd_a huniq_a
      refine ⟨Ω'_₁, hupd_₁, .step hrew' ?_ hc₂ (huniq_b.of_update hupd_a), hlook_₁, hfresh₀_₁, hfresh₁_₁, huniq_₁⟩
      rw [State.lookup_of_update_disjoint hdisj hupd_a, hlook_b]

theorem RewriteBorrowShrRes.comm_expandPair
    {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {Ω'_₂ : State}
    (hlook : Ω₂.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hfresh₀ : Ω₂.FreshSym σ₀)
    (hfresh₁ : Ω₂.FreshSym σ₁)
    (_hne : σ₀ ≠ σ₁)
    (hupd : Ω₂.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_₂)
    (huniq : h.UniqueAbsIn Ω₂) :
    ∃ Ω'_₁, Ω₁.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_₁ ∧
      RewriteBorrowShrRes ℓ₀ ℓ₁ Ω'_₁ Ω'_₂ ∧
      Ω₁.lookup h = some (.sym σ (.pair τ₀ τ₁)) ∧
      Ω₁.FreshSym σ₀ ∧ Ω₁.FreshSym σ₁ ∧ h.UniqueAbsIn Ω₁ := by
  induction hrew generalizing Ω'_₂ with
  | refl =>
    exact ⟨Ω'_₂, hupd, .refl _, hlook, hfresh₀, hfresh₁, huniq⟩
  | @stepShr Ω_a Ω_b h_b τ_b hprev hlook_b hupd_b huniq_b ih =>
    have hatom_sym : (Val.sym σ (.pair τ₀ τ₁)).IsAtomic := Val.isAtomic_sym σ (.pair τ₀ τ₁)
    have hlook_b₂ : Ω_b.lookup h_b = some (.borrowShr ℓ₁ τ_b) := State.lookup_of_update hupd_b
    rcases Hole.trichotomy_of_lookup_isAtomic hlook hatom_sym hlook_b₂ with ⟨vh, heq⟩ | hdisj
    · have hl : (Val.borrowShr ℓ₁ τ_b).lookup vh = some (.sym σ (.pair τ₀ τ₁)) := by
        have hl' := hlook; rw [heq, State.lookup_append hlook_b₂ vh] at hl'; exact hl'
      obtain ⟨_, heq'⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr _) hl
      cases heq'
    · have hdisj' : h_b.Disjoint h := hdisj.symm
      have hlook_a : Ω_a.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
        rw [← State.lookup_of_update_disjoint hdisj' hupd_b, hlook]
      obtain ⟨Ω'_a, hupd_a, _⟩ := State.update_lookup_self hlook_a (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))
      obtain ⟨Ω_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj' hupd_b hupd_a
      rw [hupd] at hc₁; injection hc₁ with heq; subst heq
      have hfresh₀_a : Ω_a.FreshSym σ₀ :=
        State.FreshSym.of_lookup_false_update hlook_b hupd_b (by simp [Val.containsSym])
          (Hole.uniqueAbsIn_iff_countP.mp huniq_b) hfresh₀
      have hfresh₁_a : Ω_a.FreshSym σ₁ :=
        State.FreshSym.of_lookup_false_update hlook_b hupd_b (by simp [Val.containsSym])
          (Hole.uniqueAbsIn_iff_countP.mp huniq_b) hfresh₁
      have huniq_a : h.UniqueAbsIn Ω_a := (Hole.uniqueAbsIn_iff_of_update hupd_b).mpr huniq
      obtain ⟨Ω'_₁, hupd_₁, hrew', hlook_₁, hfresh₀_₁, hfresh₁_₁, huniq_₁⟩ :=
        ih hlook_a hfresh₀_a hfresh₁_a hupd_a huniq_a
      refine ⟨Ω'_₁, hupd_₁, .stepShr hrew' ?_ hc₂ (huniq_b.of_update hupd_a), hlook_₁, hfresh₀_₁, hfresh₁_₁, huniq_₁⟩
      rw [State.lookup_of_update_disjoint hdisj hupd_a, hlook_b]
  | @stepRes Ω_a Ω_b h_b τ_b hprev hlook_b hupd_b huniq_b ih =>
    have hatom_sym : (Val.sym σ (.pair τ₀ τ₁)).IsAtomic := Val.isAtomic_sym σ (.pair τ₀ τ₁)
    have hlook_b₂ : Ω_b.lookup h_b = some (.borrowRes ℓ₁ τ_b) := State.lookup_of_update hupd_b
    rcases Hole.trichotomy_of_lookup_isAtomic hlook hatom_sym hlook_b₂ with ⟨vh, heq⟩ | hdisj
    · have hl : (Val.borrowRes ℓ₁ τ_b).lookup vh = some (.sym σ (.pair τ₀ τ₁)) := by
        have hl' := hlook; rw [heq, State.lookup_append hlook_b₂ vh] at hl'; exact hl'
      obtain ⟨_, heq'⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowRes _) hl
      cases heq'
    · have hdisj' : h_b.Disjoint h := hdisj.symm
      have hlook_a : Ω_a.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
        rw [← State.lookup_of_update_disjoint hdisj' hupd_b, hlook]
      obtain ⟨Ω'_a, hupd_a, _⟩ := State.update_lookup_self hlook_a (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))
      obtain ⟨Ω_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj' hupd_b hupd_a
      rw [hupd] at hc₁; injection hc₁ with heq; subst heq
      have hfresh₀_a : Ω_a.FreshSym σ₀ :=
        State.FreshSym.of_lookup_false_update hlook_b hupd_b (by simp [Val.containsSym])
          (Hole.uniqueAbsIn_iff_countP.mp huniq_b) hfresh₀
      have hfresh₁_a : Ω_a.FreshSym σ₁ :=
        State.FreshSym.of_lookup_false_update hlook_b hupd_b (by simp [Val.containsSym])
          (Hole.uniqueAbsIn_iff_countP.mp huniq_b) hfresh₁
      have huniq_a : h.UniqueAbsIn Ω_a := (Hole.uniqueAbsIn_iff_of_update hupd_b).mpr huniq
      obtain ⟨Ω'_₁, hupd_₁, hrew', hlook_₁, hfresh₀_₁, hfresh₁_₁, huniq_₁⟩ :=
        ih hlook_a hfresh₀_a hfresh₁_a hupd_a huniq_a
      refine ⟨Ω'_₁, hupd_₁, .stepRes hrew' ?_ hc₂ (huniq_b.of_update hupd_a), hlook_₁, hfresh₀_₁, hfresh₁_₁, huniq_₁⟩
      rw [State.lookup_of_update_disjoint hdisj hupd_a, hlook_b]

theorem RewriteBorrowShrList.comm_expandPair
    {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂)
    {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {Ω'_₂ : State}
    (hlook : Ω₂.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hfresh₀ : Ω₂.FreshSym σ₀)
    (hfresh₁ : Ω₂.FreshSym σ₁)
    (hne : σ₀ ≠ σ₁)
    (hupd : Ω₂.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_₂)
    (huniq : h.UniqueAbsIn Ω₂) :
    ∃ Ω'_₁, Ω₁.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_₁ ∧
      RewriteBorrowShrList splits Ω'_₁ Ω'_₂ ∧
      Ω₁.lookup h = some (.sym σ (.pair τ₀ τ₁)) ∧
      Ω₁.FreshSym σ₀ ∧ Ω₁.FreshSym σ₁ ∧ h.UniqueAbsIn Ω₁ := by
  induction hrew generalizing Ω'_₂ with
  | nil =>
    exact ⟨Ω'_₂, hupd, .nil _, hlook, hfresh₀, hfresh₁, huniq⟩
  | cons hstep _ ih =>
    obtain ⟨Ω'_mid, hupd_mid, hrest', hlook_mid, hfresh₀_mid, hfresh₁_mid, huniq_mid⟩ :=
      ih hlook hfresh₀ hfresh₁ hupd huniq
    obtain ⟨Ω'_₁, hupd_₁, hstep', hlook_₁, hfresh₀_₁, hfresh₁_₁, huniq_₁⟩ :=
      RewriteBorrowShr.comm_expandPair hstep hlook_mid hfresh₀_mid hfresh₁_mid hne hupd_mid huniq_mid
    exact ⟨Ω'_₁, hupd_₁, .cons hstep' hrest', hlook_₁, hfresh₀_₁, hfresh₁_₁, huniq_₁⟩

theorem State.FreshSym.of_pushAbs {Ω : State} {A : RegionAbs} {σ : SymId}
    (h : (Ω.pushAbs A).FreshSym σ) : Ω.FreshSym σ := by
  intro hcon
  apply h
  rcases hcon with ⟨id, v, hid, hv⟩ | ⟨B, hB, hBsym⟩
  · exact Or.inl ⟨id, v, hid, hv⟩
  · exact Or.inr ⟨B, by simp [State.pushAbs, hB], hBsym⟩

theorem SharedReborrowVal.containsSym_keep_iff {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) (σ : SymId) :
    v_k.containsSym σ = v.containsSym σ := by
  induction h with
  | lit _ | borrowShr _ => rfl
  | sym _ _ _ _ => rfl
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    simpa [Val.containsSym] using ih
  | pair _ _ _ iha ihb =>
    simp only [Val.containsSym, iha, ihb]

theorem SharedReborrowVal.mono_update {Ω Ω' : State} {h : Hole} {w : Val}
    {v v_k v_f : Val} {splits : List (Loan × Loan)} (hpart : SharedReborrowVal Ω v v_k v_f splits)
    (hupd : Ω.update h w = some Ω')
    (hdisj : ∀ σ : SymId, v_f.containsSym σ = Bool.true → w.containsSym σ = Bool.false) :
    SharedReborrowVal Ω' v v_k v_f splits := by
  induction hpart with
  | lit l => exact .lit l
  | borrowShr ℓ τ => exact .borrowShr ℓ τ
  | sym hplain hfresh hsize hty =>
    refine .sym hplain (State.FreshSym.of_update hfresh hupd ?_) hsize hty
    exact hdisj _ (by simp [Val.containsSym])
  | left τ _ ih =>
    exact .left τ (ih fun σ hc => hdisj σ (by simpa [Val.containsSym] using hc))
  | right τ _ ih =>
    exact .right τ (ih fun σ hc => hdisj σ (by simpa [Val.containsSym] using hc))
  | pair ha hb hdisj_pair iha ihb =>
    refine .pair (iha fun σ hc => hdisj σ (by simp [Val.containsSym, hc]))
                 (ihb fun σ hc => hdisj σ (by simp [Val.containsSym, hc]))
                 hdisj_pair
  | loanShr_keep _ ih =>
    exact .loanShr_keep (ih hdisj)
  | loanShr_fresh _ ih =>
    exact .loanShr_fresh (ih fun σ hc => hdisj σ (by simpa [Val.containsSym] using hc))
  | loanShr_split_keep _ ih =>
    exact .loanShr_split_keep (ih fun σ hc => hdisj σ (by simpa [Val.containsSym] using hc))
  | loanShr_split_fresh _ ih =>
    exact .loanShr_split_fresh (ih fun σ hc => hdisj σ (by simpa [Val.containsSym] using hc))

theorem Val.eq_pair_or_sym_of_isPlainVal_pair {v : Val} {τ₀ τ₁ : Ty}
    (hplain : v.isPlainVal = Bool.true) (hty : v.ty = .pair τ₀ τ₁) :
    (∃ a b, v = .pair a b) ∨ (∃ σ, v = .sym σ (.pair τ₀ τ₁)) := by
  cases v with
  | lit l => cases l <;> cases hty
  | pair a b => exact Or.inl ⟨a, b, rfl⟩
  | sym σ τ =>
    simp only [Val.ty] at hty; subst hty
    exact Or.inr ⟨σ, rfl⟩
  | left _ _ | right _ _ => cases hty
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    cases hplain

theorem SharedReborrowVal.expand_keep {Ω : State} {v v_k v_f v'_k : Val} {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω v v_k v_f splits)
    {vh_k : ValHole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    (hlook_k : v_k.lookup vh_k = some (.sym σ (.pair τ₀ τ₁)))
    (hupd_k : v_k.update vh_k (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some v'_k) :
    ∃ vh_v v',
      v.lookup vh_v = some (.sym σ (.pair τ₀ τ₁)) ∧
      v.update vh_v (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some v' ∧
      SharedReborrowVal Ω v' v'_k v_f splits ∧
      v'.allLoansShr = v.allLoansShr := by
  induction hpart generalizing vh_k v'_k with
  | lit l =>
    obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_lit l) hlook_k; cases heq
  | borrowShr ℓ =>
    obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ) hlook_k; cases heq
  | @sym v_inner σ_f τ_f hplain hfresh hsize hty =>
    have hw_plain : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).isPlainVal = Bool.true := by simp [Val.isPlainVal]
    have hplain' : v'_k.isPlainVal = Bool.true := Val.isPlainVal_update hplain hw_plain hupd_k
    have hw_sz : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).sizeof = (Val.sym σ (.pair τ₀ τ₁)).sizeof := by simp [Val.sizeof, Ty.sizeof]
    have hsz_eq := Val.update_sizeof_eq hlook_k hupd_k hw_sz
    have hsz : v'_k.sizeof = τ_f.sizeof := by rw [hsz_eq, hsize]
    have hw_ty : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).ty = (Val.sym σ (.pair τ₀ τ₁)).ty := by simp [Val.ty]
    have hty_eq := Val.update_ty_eq hlook_k hupd_k hw_ty
    have hty' : v'_k.ty = τ_f := by rw [hty_eq, hty]
    have hall : v'_k.allLoansShr = v_inner.allLoansShr := by
      rw [Val.allLoansShr_eq_nil_of_isPlainVal hplain', Val.allLoansShr_eq_nil_of_isPlainVal hplain]
    exact ⟨vh_k, v'_k, hlook_k, hupd_k, .sym hplain' hfresh hsz hty', hall⟩
  | left τ _ ih =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook_k
    · rw [Val.lookup_prepend] at hlook_k; cases δ₀ <;> simp [Val.lookup] at hlook_k
      rw [Val.update_prepend] at hupd_k; rcases Option.map_eq_some_iff.mp hupd_k with ⟨v'_k_inner, hv_upd, rfl⟩
      obtain ⟨vh_v, v'_inner, hlook_v, hupd_v, hpart', hall'⟩ := ih hlook_k hv_upd
      refine ⟨Hole.ValHole.prepend .left vh_v, .left v'_inner τ, ?_, ?_, .left τ hpart', ?_⟩
      · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_v
      · rw [Val.update_prepend]; simp [hupd_v]
      · simp [Val.allLoansShr, hall']
  | right τ _ ih =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook_k
    · rw [Val.lookup_prepend] at hlook_k; cases δ₀ <;> simp [Val.lookup] at hlook_k
      rw [Val.update_prepend] at hupd_k; rcases Option.map_eq_some_iff.mp hupd_k with ⟨v'_k_inner, hv_upd, rfl⟩
      obtain ⟨vh_v, v'_inner, hlook_v, hupd_v, hpart', hall'⟩ := ih hlook_k hv_upd
      refine ⟨Hole.ValHole.prepend .right vh_v, .right v'_inner τ, ?_, ?_, .right τ hpart', ?_⟩
      · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_v
      · rw [Val.update_prepend]; simp [hupd_v]
      · simp [Val.allLoansShr, hall']
  | pair ha hb hdisj iha ihb =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook_k
    · rw [Val.lookup_prepend] at hlook_k
      cases δ₀ <;> simp only [Val.lookup, Option.bind] at hlook_k <;> try contradiction
      · rw [Val.update_prepend] at hupd_k; rcases Option.map_eq_some_iff.mp hupd_k with ⟨a'_k, hv_upd, rfl⟩
        obtain ⟨vh_v, a', hlook_v, hupd_v, hpart', hall'⟩ := iha hlook_k hv_upd
        refine ⟨Hole.ValHole.prepend .fst vh_v, .pair a' _, ?_, ?_, .pair hpart' hb hdisj, ?_⟩
        · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_v
        · rw [Val.update_prepend]; simp [hupd_v]
        · simp [Val.allLoansShr, hall']
      · rw [Val.update_prepend] at hupd_k; rcases Option.map_eq_some_iff.mp hupd_k with ⟨b'_k, hv_upd, rfl⟩
        obtain ⟨vh_v, b', hlook_v, hupd_v, hpart', hall'⟩ := ihb hlook_k hv_upd
        refine ⟨Hole.ValHole.prepend .snd vh_v, .pair _ b', ?_, ?_, .pair ha hpart' hdisj, ?_⟩
        · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_v
        · rw [Val.update_prepend]; simp [hupd_v]
        · simp [Val.allLoansShr, hall']
  | loanShr_keep _ ih =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook_k
    · rw [Val.lookup_prepend] at hlook_k; cases δ₀ <;> simp [Val.lookup] at hlook_k
      rw [Val.update_prepend] at hupd_k; rcases Option.map_eq_some_iff.mp hupd_k with ⟨v'_k_inner, hv_upd, rfl⟩
      obtain ⟨vh_v, v'_inner, hlook_v, hupd_v, hpart', hall'⟩ := ih hlook_k hv_upd
      refine ⟨Hole.ValHole.prepend .loanShr vh_v, .loanShr _ v'_inner, ?_, ?_, .loanShr_keep hpart', ?_⟩
      · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_v
      · rw [Val.update_prepend]; simp [hupd_v]
      · simp [Val.allLoansShr, hall']
  | loanShr_fresh _ ih =>
    obtain ⟨vh_v, v'_inner, hlook_v, hupd_v, hpart', hall'⟩ := ih hlook_k hupd_k
    refine ⟨Hole.ValHole.prepend .loanShr vh_v, .loanShr _ v'_inner, ?_, ?_, .loanShr_fresh hpart', ?_⟩
    · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_v
    · rw [Val.update_prepend]; simp [hupd_v]
    · simp [Val.allLoansShr, hall']
  | loanShr_split_keep _ ih =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook_k
    · rw [Val.lookup_prepend] at hlook_k; cases δ₀ <;> simp [Val.lookup] at hlook_k
      rw [Val.update_prepend] at hupd_k; rcases Option.map_eq_some_iff.mp hupd_k with ⟨v'_k_inner, hv_upd, rfl⟩
      obtain ⟨vh_v, v'_inner, hlook_v, hupd_v, hpart', hall'⟩ := ih hlook_k hv_upd
      refine ⟨Hole.ValHole.prepend .loanShr vh_v, .loanShr _ v'_inner, ?_, ?_, .loanShr_split_keep hpart', ?_⟩
      · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_v
      · rw [Val.update_prepend]; simp [hupd_v]
      · simp [Val.allLoansShr, hall']
  | loanShr_split_fresh _ ih =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook_k
    · rw [Val.lookup_prepend] at hlook_k; cases δ₀ <;> simp [Val.lookup] at hlook_k
      rw [Val.update_prepend] at hupd_k; rcases Option.map_eq_some_iff.mp hupd_k with ⟨v'_k_inner, hv_upd, rfl⟩
      obtain ⟨vh_v, v'_inner, hlook_v, hupd_v, hpart', hall'⟩ := ih hlook_k hv_upd
      refine ⟨Hole.ValHole.prepend .loanShr vh_v, .loanShr _ v'_inner, ?_, ?_, .loanShr_split_fresh hpart', ?_⟩
      · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_v
      · rw [Val.update_prepend]; simp [hupd_v]
      · simp [Val.allLoansShr, hall']

theorem SharedReborrowVal.expand_fresh {Ω : State} {v v_k v_f v'_f : Val} {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω v v_k v_f splits)
    {vh_f : ValHole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    (hlook_f : v_f.lookup vh_f = some (.sym σ (.pair τ₀ τ₁)))
    (hupd_f : v_f.update vh_f (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some v'_f)
    (hfresh₀ : Ω.FreshSym σ₀)
    (hfresh₁ : Ω.FreshSym σ₁)
    (hne : σ₀ ≠ σ₁)
    (hno_f₀ : v_f.containsSym σ₀ = Bool.false)
    (hno_f₁ : v_f.containsSym σ₁ = Bool.false) :
    SharedReborrowVal Ω v v_k v'_f splits ∨
    (∃ vh_v vh_k σ',
      v.lookup vh_v = some (.sym σ' (.pair τ₀ τ₁)) ∧
      v_k.lookup vh_k = some (.sym σ' (.pair τ₀ τ₁)) ∧
      ∀ (σ₀' σ₁' : SymId),
        ∃ v' v'_k,
          v.update vh_v (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁)) = some v' ∧
          v_k.update vh_k (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁)) = some v'_k ∧
          SharedReborrowVal Ω v' v'_k v'_f splits ∧
          v'.allLoansShr = v.allLoansShr) := by
  induction hpart generalizing vh_f v'_f with
  | lit l =>
    obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_lit l) hlook_f; cases heq
  | borrowShr ℓ =>
    obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ) hlook_f; cases heq
  | @sym v_inner σ_f τ_f hplain hfresh hsize hty =>
    obtain ⟨rfl, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_sym σ_f τ_f) hlook_f
    cases heq
    simp only [Val.update, Option.some.injEq] at hupd_f; subst hupd_f
    rcases Val.eq_pair_or_sym_of_isPlainVal_pair hplain hty with ⟨a, b, rfl⟩ | ⟨σ', rfl⟩
    · simp only [Val.isPlainVal, Bool.and_eq_true] at hplain
      simp only [Val.ty, Ty.pair.injEq] at hty
      have ha : SharedReborrowVal Ω a a (.sym σ₀ τ₀) [] :=
        .sym hplain.1 hfresh₀ (by rw [← hty.1, Val.sizeof_ty]) hty.1
      have hb : SharedReborrowVal Ω b b (.sym σ₁ τ₁) [] :=
        .sym hplain.2 hfresh₁ (by rw [← hty.2, Val.sizeof_ty]) hty.2
      have hdisj : ∀ σ'', Val.containsSym σ'' (.sym σ₀ τ₀) = Bool.false ∨ Val.containsSym σ'' (.sym σ₁ τ₁) = Bool.false := by
        intro σ''
        by_cases h0 : σ'' = σ₀
        · subst h0; right; simp [Val.containsSym, beq_false_of_ne hne]
        · left; simp [Val.containsSym, beq_false_of_ne h0]
      exact Or.inl (.pair ha hb hdisj)
    · have hdisj : ∀ σ'', Val.containsSym σ'' (.sym σ₀ τ₀) = Bool.false ∨ Val.containsSym σ'' (.sym σ₁ τ₁) = Bool.false := by
        intro σ''
        by_cases h0 : σ'' = σ₀
        · subst h0; right; simp [Val.containsSym, beq_false_of_ne hne]
        · left; simp [Val.containsSym, beq_false_of_ne h0]
      refine Or.inr ⟨.here, .here, σ', rfl, rfl, fun σ₀' σ₁' => ?_⟩
      refine ⟨.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁), .pair (.sym σ₀' τ₀) (.sym σ₁' τ₁), rfl, rfl, ?_, rfl⟩
      have ha : SharedReborrowVal Ω (.sym σ₀' τ₀) (.sym σ₀' τ₀) (.sym σ₀ τ₀) [] :=
        .sym rfl hfresh₀ (by simp [Val.sizeof]) rfl
      have hb : SharedReborrowVal Ω (.sym σ₁' τ₁) (.sym σ₁' τ₁) (.sym σ₁ τ₁) [] :=
        .sym rfl hfresh₁ (by simp [Val.sizeof]) rfl
      exact .pair ha hb hdisj
  | left τ _ ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook_f
    · rw [Val.lookup_prepend] at hlook_f; cases δ₀ <;> simp [Val.lookup] at hlook_f
      rw [Val.update_prepend] at hupd_f; rcases Option.map_eq_some_iff.mp hupd_f with ⟨v'_f_inner, hv_upd, rfl⟩
      simp only [Val.containsSym] at hno_f₀ hno_f₁
      rcases ih hlook_f hv_upd hno_f₀ hno_f₁ with hinner' | ⟨vh_v, vh_k, σ', hlook_v, hlook_k, hupd_all⟩
      · exact Or.inl (.left τ hinner')
      · refine Or.inr ⟨Hole.ValHole.prepend .left vh_v, Hole.ValHole.prepend .left vh_k, σ', ?_, ?_, fun σ₀' σ₁' => ?_⟩
        · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_v
        · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_k
        · obtain ⟨v'_inner, v'_k_inner, hupd_v_in, hupd_k_in, hpart', hall'⟩ := hupd_all σ₀' σ₁'
          refine ⟨.left v'_inner τ, .left v'_k_inner τ, ?_, ?_, .left τ hpart', ?_⟩
          · rw [Val.update_prepend]; simp [hupd_v_in]
          · rw [Val.update_prepend]; simp [hupd_k_in]
          · simp [Val.allLoansShr, hall']
  | right τ _ ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook_f
    · rw [Val.lookup_prepend] at hlook_f; cases δ₀ <;> simp [Val.lookup] at hlook_f
      rw [Val.update_prepend] at hupd_f; rcases Option.map_eq_some_iff.mp hupd_f with ⟨v'_f_inner, hv_upd, rfl⟩
      simp only [Val.containsSym] at hno_f₀ hno_f₁
      rcases ih hlook_f hv_upd hno_f₀ hno_f₁ with hinner' | ⟨vh_v, vh_k, σ', hlook_v, hlook_k, hupd_all⟩
      · exact Or.inl (.right τ hinner')
      · refine Or.inr ⟨Hole.ValHole.prepend .right vh_v, Hole.ValHole.prepend .right vh_k, σ', ?_, ?_, fun σ₀' σ₁' => ?_⟩
        · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_v
        · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_k
        · obtain ⟨v'_inner, v'_k_inner, hupd_v_in, hupd_k_in, hpart', hall'⟩ := hupd_all σ₀' σ₁'
          refine ⟨.right v'_inner τ, .right v'_k_inner τ, ?_, ?_, .right τ hpart', ?_⟩
          · rw [Val.update_prepend]; simp [hupd_v_in]
          · rw [Val.update_prepend]; simp [hupd_k_in]
          · simp [Val.allLoansShr, hall']
  | @pair a a_k a_f b b_k b_f splits_a splits_b ha hb hdisj iha ihb =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook_f
    · rw [Val.lookup_prepend] at hlook_f
      cases δ₀ <;> simp only [Val.lookup, Option.bind] at hlook_f <;> try contradiction
      · rw [Val.update_prepend] at hupd_f; rcases Option.map_eq_some_iff.mp hupd_f with ⟨a'_f, hv_upd, rfl⟩
        simp only [Val.containsSym, Bool.or_eq_false_iff] at hno_f₀ hno_f₁
        have hdisj' : ∀ σ', Val.containsSym σ' a'_f = Bool.false ∨ Val.containsSym σ' b_f = Bool.false := by
          intro σ'
          cases hc : Val.containsSym σ' b_f with
          | false => exact Or.inr rfl
          | true =>
            left
            cases hcon : Val.containsSym σ' a'_f with
            | false => rfl
            | true =>
              rcases Val.containsSym_of_update hv_upd hcon with h_old | h_new
              · have h_or := hdisj σ'
                rw [h_old, hc] at h_or; cases h_or <;> contradiction
              · simp only [Val.containsSym, beq_iff_eq, Bool.or_eq_true] at h_new
                rcases h_new with rfl | rfl
                · rw [hno_f₀.2] at hc; contradiction
                · rw [hno_f₁.2] at hc; contradiction
        rcases iha hlook_f hv_upd hno_f₀.1 hno_f₁.1 with ha' | ⟨vh_v, vh_k, σ', hlook_v, hlook_k, hupd_all⟩
        · exact Or.inl (.pair ha' hb hdisj')
        · refine Or.inr ⟨Hole.ValHole.prepend .fst vh_v, Hole.ValHole.prepend .fst vh_k, σ', ?_, ?_, fun σ₀' σ₁' => ?_⟩
          · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_v
          · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_k
          · obtain ⟨a', a'_k, hupd_a, hupd_a_k, hpart_a, hall_a⟩ := hupd_all σ₀' σ₁'
            refine ⟨.pair a' b, .pair a'_k b_k, ?_, ?_, .pair hpart_a hb hdisj', ?_⟩
            · rw [Val.update_prepend]; simp [hupd_a]
            · rw [Val.update_prepend]; simp [hupd_a_k]
            · simp [Val.allLoansShr, hall_a]
      · rw [Val.update_prepend] at hupd_f; rcases Option.map_eq_some_iff.mp hupd_f with ⟨b'_f, hv_upd, rfl⟩
        simp only [Val.containsSym, Bool.or_eq_false_iff] at hno_f₀ hno_f₁
        have hdisj' : ∀ σ', Val.containsSym σ' a_f = Bool.false ∨ Val.containsSym σ' b'_f = Bool.false := by
          intro σ'
          cases hc : Val.containsSym σ' a_f with
          | false => exact Or.inl rfl
          | true =>
            right
            cases hcon : Val.containsSym σ' b'_f with
            | false => rfl
            | true =>
              rcases Val.containsSym_of_update hv_upd hcon with h_old | h_new
              · have h_or := hdisj σ'
                rw [h_old, hc] at h_or; cases h_or <;> contradiction
              · simp only [Val.containsSym, beq_iff_eq, Bool.or_eq_true] at h_new
                rcases h_new with rfl | rfl
                · rw [hno_f₀.1] at hc; contradiction
                · rw [hno_f₁.1] at hc; contradiction
        rcases ihb hlook_f hv_upd hno_f₀.2 hno_f₁.2 with hb' | ⟨vh_v, vh_k, σ', hlook_v, hlook_k, hupd_all⟩
        · exact Or.inl (.pair ha hb' hdisj')
        · refine Or.inr ⟨Hole.ValHole.prepend .snd vh_v, Hole.ValHole.prepend .snd vh_k, σ', ?_, ?_, fun σ₀' σ₁' => ?_⟩
          · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_v
          · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_k
          · obtain ⟨b', b'_k, hupd_b, hupd_b_k, hpart_b, hall_b⟩ := hupd_all σ₀' σ₁'
            refine ⟨.pair a b', .pair a_k b'_k, ?_, ?_, .pair ha hpart_b hdisj', ?_⟩
            · rw [Val.update_prepend]; simp [hupd_b]
            · rw [Val.update_prepend]; simp [hupd_b_k]
            · simp [Val.allLoansShr, hall_b]
  | @loanShr_keep ℓ v_inner v_k_in v_f_in splits_in hinner ih =>
    rcases ih hlook_f hupd_f hno_f₀ hno_f₁ with hinner' | ⟨vh_v, vh_k, σ', hlook_v, hlook_k, hupd_all⟩
    · exact Or.inl (.loanShr_keep hinner')
    · refine Or.inr ⟨Hole.ValHole.prepend .loanShr vh_v, Hole.ValHole.prepend .loanShr vh_k, σ', ?_, ?_, fun σ₀' σ₁' => ?_⟩
      · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_v
      · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_k
      · obtain ⟨v'_inner, v'_k_inner, hupd_v_in, hupd_k_in, hpart', hall'⟩ := hupd_all σ₀' σ₁'
        refine ⟨.loanShr ℓ v'_inner, .loanShr ℓ v'_k_inner, ?_, ?_, .loanShr_keep hpart', ?_⟩
        · rw [Val.update_prepend]; simp [hupd_v_in]
        · rw [Val.update_prepend]; simp [hupd_k_in]
        · simp [Val.allLoansShr, hall']
  | @loanShr_fresh ℓ v_inner v_k_in v_f_in splits_in hinner ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook_f
    · rw [Val.lookup_prepend] at hlook_f; cases δ₀ <;> simp [Val.lookup] at hlook_f
      rw [Val.update_prepend] at hupd_f; rcases Option.map_eq_some_iff.mp hupd_f with ⟨v'_f_inner, hv_upd, rfl⟩
      simp only [Val.containsSym] at hno_f₀ hno_f₁
      rcases ih hlook_f hv_upd hno_f₀ hno_f₁ with hinner' | ⟨vh_v, vh_k, σ', hlook_v, hlook_k, hupd_all⟩
      · exact Or.inl (.loanShr_fresh hinner')
      · refine Or.inr ⟨Hole.ValHole.prepend .loanShr vh_v, vh_k, σ', ?_, hlook_k, fun σ₀' σ₁' => ?_⟩
        · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_v
        · obtain ⟨v'_inner, v'_k, hupd_v_in, hupd_k_in, hpart', hall'⟩ := hupd_all σ₀' σ₁'
          refine ⟨.loanShr ℓ v'_inner, v'_k, ?_, hupd_k_in, .loanShr_fresh hpart', ?_⟩
          · rw [Val.update_prepend]; simp [hupd_v_in]
          · simp [Val.allLoansShr, hall']
  | @loanShr_split_keep ℓ_a ℓ_r v_inner v_k_in v_f_in splits_in hinner ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook_f
    · rw [Val.lookup_prepend] at hlook_f; cases δ₀ <;> simp [Val.lookup] at hlook_f
      rw [Val.update_prepend] at hupd_f; rcases Option.map_eq_some_iff.mp hupd_f with ⟨v'_f_inner, hv_upd, rfl⟩
      simp only [Val.containsSym] at hno_f₀ hno_f₁
      rcases ih hlook_f hv_upd hno_f₀ hno_f₁ with hinner' | ⟨vh_v, vh_k, σ', hlook_v, hlook_k, hupd_all⟩
      · exact Or.inl (.loanShr_split_keep hinner')
      · refine Or.inr ⟨Hole.ValHole.prepend .loanShr vh_v, Hole.ValHole.prepend .loanShr vh_k, σ', ?_, ?_, fun σ₀' σ₁' => ?_⟩
        · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_v
        · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_k
        · obtain ⟨v'_inner, v'_k_inner, hupd_v_in, hupd_k_in, hpart', hall'⟩ := hupd_all σ₀' σ₁'
          refine ⟨.loanShr ℓ_a v'_inner, .loanShr ℓ_a v'_k_inner, ?_, ?_, .loanShr_split_keep hpart', ?_⟩
          · rw [Val.update_prepend]; simp [hupd_v_in]
          · rw [Val.update_prepend]; simp [hupd_k_in]
          · simp [Val.allLoansShr, hall']
  | @loanShr_split_fresh ℓ_a ℓ_r v_inner v_k_in v_f_in splits_in hinner ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook_f
    · rw [Val.lookup_prepend] at hlook_f; cases δ₀ <;> simp [Val.lookup] at hlook_f
      rw [Val.update_prepend] at hupd_f; rcases Option.map_eq_some_iff.mp hupd_f with ⟨v'_f_inner, hv_upd, rfl⟩
      simp only [Val.containsSym] at hno_f₀ hno_f₁
      rcases ih hlook_f hv_upd hno_f₀ hno_f₁ with hinner' | ⟨vh_v, vh_k, σ', hlook_v, hlook_k, hupd_all⟩
      · exact Or.inl (.loanShr_split_fresh hinner')
      · refine Or.inr ⟨Hole.ValHole.prepend .loanShr vh_v, Hole.ValHole.prepend .loanShr vh_k, σ', ?_, ?_, fun σ₀' σ₁' => ?_⟩
        · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_v
        · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_k
        · obtain ⟨v'_inner, v'_k_inner, hupd_v_in, hupd_k_in, hpart', hall'⟩ := hupd_all σ₀' σ₁'
          refine ⟨.loanShr ℓ_a v'_inner, .loanShr ℓ_r v'_k_inner, ?_, ?_, .loanShr_split_fresh hpart', ?_⟩
          · rw [Val.update_prepend]; simp [hupd_v_in]
          · rw [Val.update_prepend]; simp [hupd_k_in]
          · simp [Val.allLoansShr, hall']

theorem State.FreshSym.pushAbs {Ω : State} {A : RegionAbs} {σ : SymId}
    (hΩ : Ω.FreshSym σ) (hA : A.containsSym σ = Bool.false) :
    (Ω.pushAbs A).FreshSym σ := by
  rintro (⟨id, v, hid, hv⟩ | ⟨B, hB, hBsym⟩)
  · exact hΩ (Or.inl ⟨id, v, hid, hv⟩)
  · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
    rcases hB with hB | rfl
    · exact hΩ (Or.inr ⟨B, hB, hBsym⟩)
    · rw [hA] at hBsym; cases hBsym

theorem RewriteBorrowShr.freshSym_of_right {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) {σ : SymId} (hf : Ω₂.FreshSym σ) : Ω₁.FreshSym σ := by
  induction hrew with
  | refl => exact hf
  | step _ hlook_b hupd_b huniq_b ih =>
    exact ih (State.FreshSym.of_lookup_false_update hlook_b hupd_b (by simp [Val.containsSym])
      (Hole.uniqueAbsIn_iff_countP.mp huniq_b) hf)

theorem RewriteBorrowShr.preserves_freshSym {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) {σ : SymId} (hf : Ω₁.FreshSym σ) : Ω₂.FreshSym σ := by
  induction hrew with
  | refl => exact hf
  | step _ _ hupd_b _ ih =>
    exact State.FreshSym.of_update ih hupd_b (by simp [Val.containsSym])

theorem RewriteBorrowShrRes.freshSym_of_right {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) {σ : SymId} (hf : Ω₂.FreshSym σ) : Ω₁.FreshSym σ := by
  induction hrew with
  | refl => exact hf
  | stepShr _ hlook_b hupd_b huniq_b ih =>
    exact ih (State.FreshSym.of_lookup_false_update hlook_b hupd_b (by simp [Val.containsSym])
      (Hole.uniqueAbsIn_iff_countP.mp huniq_b) hf)
  | stepRes _ hlook_b hupd_b huniq_b ih =>
    exact ih (State.FreshSym.of_lookup_false_update hlook_b hupd_b (by simp [Val.containsSym])
      (Hole.uniqueAbsIn_iff_countP.mp huniq_b) hf)

theorem RewriteBorrowShrRes.preserves_freshSym {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) {σ : SymId} (hf : Ω₁.FreshSym σ) : Ω₂.FreshSym σ := by
  induction hrew with
  | refl => exact hf
  | stepShr _ _ hupd_b _ ih =>
    exact State.FreshSym.of_update ih hupd_b (by simp [Val.containsSym])
  | stepRes _ _ hupd_b _ ih =>
    exact State.FreshSym.of_update ih hupd_b (by simp [Val.containsSym])

theorem freshSym_of_uniqueSym_update_sym {Ω Ω' : State} {h : Hole} {σ : SymId} {τ : Ty} {w : Val}
    (huniqSym : Ω.UniqueSym)
    (hlook : Ω.lookup h = some (.sym σ τ))
    (hupd : Ω.update h w = some Ω')
    (huniq : h.UniqueAbsIn Ω)
    (hw : w.containsSym σ = Bool.false) :
    Ω'.FreshSym σ := by
  have hamo : AtMostOneOf (Val.countSym σ) Ω := atMostOneSym_iff.mp (huniqSym σ)
  have hpos : 1 ≤ (Val.sym σ τ).countSym σ := by simp [Val.countSym]
  have hw_z : w.countSym σ = 0 := by
    cases hc : w.countSym σ with
    | zero => rfl
    | succ n =>
      have ht := (Val.containsSym_iff_countSym_pos (v := w) (σ := σ)).mpr (by omega)
      rw [hw] at ht; cases ht
  obtain ⟨_, hz⟩ := hamo.zero_of_update_pos (valStepAdditive_countSym σ) hlook hupd huniq hpos hw_z
  rintro (⟨id, v, hg, hc⟩ | ⟨A, hA, hc⟩)
  · have hv_z := hz.1 id v hg
    have hv_p := Val.containsSym_iff_countSym_pos.mp hc
    omega
  · have hA_p := RegionAbs.containsSym_iff_countSym_pos.mp hc
    have hA_z := list_sum_eq_zero_iff.mp hz.2 (listSumCnt (Val.countSym σ) A.vals)
      (List.mem_map.mpr ⟨A, hA, rfl⟩)
    change 1 ≤ listSumCnt (Val.countSym σ) A.vals at hA_p
    omega

theorem not_lookup_sym_of_borrowRes {ℓ : Loan} {τ_b : Ty} {σ : SymId} {τ : Ty} {vh : ValHole}
    (hl : (Val.borrowRes ℓ τ_b).lookup vh = some (.sym σ τ)) : False := by
  obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowRes _) hl
  cases heq

theorem Hole.absId?_ne_of_lookup_freshAbsId {Ω : State} {h : Hole} {v : Val} {a : AbsId}
    (hlook : Ω.lookup h = some v) (hfresh : Ω.FreshAbsId a) :
    h.absId? ≠ some a := by
  intro habs
  have hsome := Hole.findAbs?_isSome_of_lookup_absId? hlook habs
  cases hfind : Ω.findAbs? a with
  | none => simp [hfind] at hsome
  | some B =>
    have ⟨hmem, hid⟩ := State.mem_abs_of_findAbs? hfind
    exact hfresh ⟨B, hmem, hid⟩

theorem RewriteBorrowShr.forward_update_sym
    {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ Ω'₁ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    {h : Hole} {σ : SymId} {τ : Ty} {w : Val}
    (hlook : Ω₁.lookup h = some (.sym σ τ))
    (hupd : Ω₁.update h w = some Ω'₁)
    (huniq : h.UniqueAbsIn Ω₁) :
    ∃ Ω'₂, Ω₂.lookup h = some (.sym σ τ) ∧
      Ω₂.update h w = some Ω'₂ ∧
      RewriteBorrowShr ℓ₀ ℓ₁ Ω'₁ Ω'₂ ∧
      h.UniqueAbsIn Ω₂ := by
  induction hrew with
  | refl =>
    exact ⟨Ω'₁, hlook, hupd, .refl _, huniq⟩
  | @step Ω_a Ω_b h_b τ_b _ hlook_b hupd_b huniq_b ih =>
    obtain ⟨Ω'_a, hlook_a, hupd_a, hrew', huniq_a⟩ := ih
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_a (Val.isAtomic_sym σ τ) hlook_b with ⟨vh, heq⟩ | hdisj
    · rw [heq, State.lookup_append hlook_b vh] at hlook_a
      exact False.elim (not_lookup_sym_of_borrowShr hlook_a)
    · have hlook_b' : Ω_b.lookup h = some (.sym σ τ) := by
        rw [State.lookup_of_update_disjoint hdisj.symm hupd_b, hlook_a]
      obtain ⟨Ω'_b, hupd_b', _⟩ := State.update_lookup_self hlook_b' w
      obtain ⟨Ω_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj.symm hupd_b hupd_a
      rw [hupd_b'] at hc₁; injection hc₁ with heq; subst heq
      have hlook_hb' : Ω'_a.lookup h_b = some (.borrowShr ℓ₀ τ_b) := by
        rw [State.lookup_of_update_disjoint hdisj hupd_a, hlook_b]
      exact ⟨Ω'_b, hlook_b', hupd_b', .step hrew' hlook_hb' hc₂ (huniq_b.of_update hupd_a), huniq_a.of_update hupd_b⟩

theorem RewriteBorrowShrRes.forward_update_sym
    {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ Ω'₁ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    {h : Hole} {σ : SymId} {τ : Ty} {w : Val}
    (hlook : Ω₁.lookup h = some (.sym σ τ))
    (hupd : Ω₁.update h w = some Ω'₁)
    (huniq : h.UniqueAbsIn Ω₁) :
    ∃ Ω'₂, Ω₂.lookup h = some (.sym σ τ) ∧
      Ω₂.update h w = some Ω'₂ ∧
      RewriteBorrowShrRes ℓ₀ ℓ₁ Ω'₁ Ω'₂ ∧
      h.UniqueAbsIn Ω₂ := by
  induction hrew with
  | refl =>
    exact ⟨Ω'₁, hlook, hupd, .refl _, huniq⟩
  | @stepShr Ω_a Ω_b h_b τ_b _ hlook_b hupd_b huniq_b ih =>
    obtain ⟨Ω'_a, hlook_a, hupd_a, hrew', huniq_a⟩ := ih
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_a (Val.isAtomic_sym σ τ) hlook_b with ⟨vh, heq⟩ | hdisj
    · rw [heq, State.lookup_append hlook_b vh] at hlook_a
      exact False.elim (not_lookup_sym_of_borrowShr hlook_a)
    · have hlook_b' : Ω_b.lookup h = some (.sym σ τ) := by
        rw [State.lookup_of_update_disjoint hdisj.symm hupd_b, hlook_a]
      obtain ⟨Ω'_b, hupd_b', _⟩ := State.update_lookup_self hlook_b' w
      obtain ⟨Ω_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj.symm hupd_b hupd_a
      rw [hupd_b'] at hc₁; injection hc₁ with heq; subst heq
      have hlook_hb' : Ω'_a.lookup h_b = some (.borrowShr ℓ₀ τ_b) := by
        rw [State.lookup_of_update_disjoint hdisj hupd_a, hlook_b]
      exact ⟨Ω'_b, hlook_b', hupd_b', .stepShr hrew' hlook_hb' hc₂ (huniq_b.of_update hupd_a), huniq_a.of_update hupd_b⟩
  | @stepRes Ω_a Ω_b h_b τ_b _ hlook_b hupd_b huniq_b ih =>
    obtain ⟨Ω'_a, hlook_a, hupd_a, hrew', huniq_a⟩ := ih
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_a (Val.isAtomic_sym σ τ) hlook_b with ⟨vh, heq⟩ | hdisj
    · rw [heq, State.lookup_append hlook_b vh] at hlook_a
      exact False.elim (not_lookup_sym_of_borrowRes hlook_a)
    · have hlook_b' : Ω_b.lookup h = some (.sym σ τ) := by
        rw [State.lookup_of_update_disjoint hdisj.symm hupd_b, hlook_a]
      obtain ⟨Ω'_b, hupd_b', _⟩ := State.update_lookup_self hlook_b' w
      obtain ⟨Ω_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj.symm hupd_b hupd_a
      rw [hupd_b'] at hc₁; injection hc₁ with heq; subst heq
      have hlook_hb' : Ω'_a.lookup h_b = some (.borrowRes ℓ₀ τ_b) := by
        rw [State.lookup_of_update_disjoint hdisj hupd_a, hlook_b]
      exact ⟨Ω'_b, hlook_b', hupd_b', .stepRes hrew' hlook_hb' hc₂ (huniq_b.of_update hupd_a), huniq_a.of_update hupd_b⟩

theorem RewriteBorrowShrList.freshSym_of_right {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) {σ : SymId} (hf : Ω₂.FreshSym σ) : Ω₁.FreshSym σ := by
  induction hrew with
  | nil => exact hf
  | cons hstep _ ih => exact hstep.freshSym_of_right (ih hf)

theorem RewriteBorrowShrList.preserves_freshSym {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) {σ : SymId} (hf : Ω₁.FreshSym σ) : Ω₂.FreshSym σ := by
  induction hrew with
  | nil => exact hf
  | cons hstep _ ih => exact ih (hstep.preserves_freshSym hf)

theorem RewriteBorrowShrList.preserves_freshAbsId {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) {a : AbsId} (hf : Ω₁.FreshAbsId a) : Ω₂.FreshAbsId a := by
  induction hrew with
  | nil => exact hf
  | cons hstep _ ih => exact ih (RewriteBorrowShr.preserves_freshAbsId hstep hf)

theorem RewriteBorrowShrList.forward_update_sym
    {splits : List (Loan × Loan)} {Ω₁ Ω₂ Ω'₁ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂)
    {h : Hole} {σ : SymId} {τ : Ty} {w : Val}
    (hlook : Ω₁.lookup h = some (.sym σ τ))
    (hupd : Ω₁.update h w = some Ω'₁)
    (huniq : h.UniqueAbsIn Ω₁) :
    ∃ Ω'₂, Ω₂.lookup h = some (.sym σ τ) ∧
      Ω₂.update h w = some Ω'₂ ∧
      RewriteBorrowShrList splits Ω'₁ Ω'₂ ∧
      h.UniqueAbsIn Ω₂ := by
  induction hrew generalizing Ω'₁ with
  | nil =>
    exact ⟨Ω'₁, hlook, hupd, .nil _, huniq⟩
  | cons hstep _ ih =>
    obtain ⟨Ω'_mid, hlook_mid, hupd_mid, hstep', huniq_mid⟩ :=
      RewriteBorrowShr.forward_update_sym hstep hlook hupd huniq
    obtain ⟨Ω'₂, hlook_₂, hupd_₂, hrest', huniq_₂⟩ :=
      ih hlook_mid hupd_mid huniq_mid
    exact ⟨Ω'₂, hlook_₂, hupd_₂, .cons hstep' hrest', huniq_₂⟩

theorem expandPair_comm_reborrowSharedBorrow
    {Ω_l Ω₁ Ω₂ Ω_r Ω'_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
    {splits : List (Loan × Loan)}
    {absId : AbsId} {regions : List RegionVar}
    (hΩ_l : Ω_l.WF)
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hstep : IsZeroOrOneExpandPair
      (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }) Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneExpandPair Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  let A : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }
  rcases hstep with rfl | ⟨h, σ, σ₀, σ₁, τ₀, τ₁, hlook_r, hfresh₀_r, hfresh₁_r, hne, hupd_r, huniq_r⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRel.reborrowSharedBorrow hlook hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits⟩
  · by_cases hne_abs : h.absId? = some A.absId
    · obtain ⟨vh, heq_h⟩ := Hole.exists_root_append h
      cases hr : h.root with
      | id i =>
        rw [Hole.absId?_eq_root_absId?, hr] at hne_abs; cases hne_abs
      | abs a idx =>
        have heq_id : a = absId := by simpa [Hole.absId?, hr, HoleRoot.absId?, A] using hne_abs
        subst a
        rw [hr, Hole.ofRoot] at heq_h; subst heq_h
        have hfreshAbs₁ : Ω₁.FreshAbsId absId := State.freshAbsId_of_update hfreshAbs hupd
        have hfreshAbs₂ : Ω₂.FreshAbsId absId := RewriteBorrowShr.preserves_freshAbsId hrew hfreshAbs₁
        have hfreshAbs_r : Ω_r.FreshAbsId absId := hrewSplits.preserves_freshAbsId hfreshAbs₂
        have hfindA : (Ω_r.pushAbs A).findAbs? absId = some A := State.findAbs?_pushAbs_self hfreshAbs_r
        have hlook_abs : (Ω_r.pushAbs A).lookup (.abs absId idx) = A.vals[idx]? := by
          simp only [State.lookup, hfindA]
        revert hlook_r hupd_r huniq_r
        rcases idx with _ | _ | idx''
        · intro hlook_r hupd_r huniq_r
          have hlook_0 : (Ω_r.pushAbs A).lookup (.abs absId 0) = some (.borrowShr ℓ₀ v_keep.ty) := by
            simp [hlook_abs, A]
          rw [State.lookup_append hlook_0] at hlook_r
          exact False.elim (not_lookup_sym_of_borrowShr hlook_r)
        · intro hlook_r hupd_r huniq_r
          have hlook_1 : (Ω_r.pushAbs A).lookup (.abs absId 1) = some (.loanShr ℓ₁ v_fresh) := by
            simp [hlook_abs, A]
          rw [State.lookup_append hlook_1] at hlook_r
          rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
          · cases hlook_r
          · rw [Val.lookup_prepend] at hlook_r
            cases δ₀ <;> simp only [Val.lookup, Option.bind] at hlook_r <;> try contradiction
            obtain ⟨v'_fresh, hv_f_upd, _⟩ := Val.update_lookup_self v_fresh vh' hlook_r (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))
            have hw_f_upd : (Val.loanShr ℓ₁ v_fresh).update (Hole.ValHole.prepend .loanShr vh') (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) =
                some (.loanShr ℓ₁ v'_fresh) := by
              rw [Val.update_prepend]; simp [hv_f_upd]
            have hupd_r_abs : (Ω_r.pushAbs A).update (.abs absId 1) (.loanShr ℓ₁ v'_fresh) = some Ω'_r := by
              rw [← State.update_append hlook_1 (Hole.ValHole.prepend .loanShr vh') hw_f_upd]
              exact hupd_r
            let A' : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v'_fresh] }
            have hΩ'_r_eq : Ω'_r = Ω_r.pushAbs A' := by
              simp only [State.update, hfindA] at hupd_r_abs
              have hlt : 1 < A.vals.length := by simp [A]
              simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd_r_abs
              rw [← hupd_r_abs, State.updateAbsVals_pushAbs_self A _ hfreshAbs_r]
              rfl
            have hfresh₀_₁ : Ω₁.FreshSym σ₀ := hrew.freshSym_of_right (hrewSplits.freshSym_of_right (State.FreshSym.of_pushAbs hfresh₀_r))
            have hfresh₁_₁ : Ω₁.FreshSym σ₁ := hrew.freshSym_of_right (hrewSplits.freshSym_of_right (State.FreshSym.of_pushAbs hfresh₁_r))
            have hlook_loan_1 : Ω₁.lookup h_loan = some (.loanShr ℓ₀ v_keep) := State.lookup_of_update hupd
            have hfresh₀_l : Ω_l.FreshSym σ₀ :=
              State.FreshSym.of_lookup_false_update hlook hupd
                (by
                  have hcon := hfresh₀_₁.containsSym_false_of_lookup hlook_loan_1
                  simp only [Val.containsSym] at hcon ⊢
                  rwa [← hpart.containsSym_keep_iff])
                (Hole.uniqueAbsIn_iff_countP.mp huniq) hfresh₀_₁
            have hfresh₁_l : Ω_l.FreshSym σ₁ :=
              State.FreshSym.of_lookup_false_update hlook hupd
                (by
                  have hcon := hfresh₁_₁.containsSym_false_of_lookup hlook_loan_1
                  simp only [Val.containsSym] at hcon ⊢
                  rwa [← hpart.containsSym_keep_iff])
                (Hole.uniqueAbsIn_iff_countP.mp huniq) hfresh₁_₁
            have hno_f₀ : v_fresh.containsSym σ₀ = Bool.false := by
              cases hc : v_fresh.containsSym σ₀ with
              | false => rfl
              | true =>
                exact False.elim (hfresh₀_r (Or.inr ⟨A, by simp [State.pushAbs, A], by simp [A, RegionAbs.containsSym, Val.containsSym, hc]⟩))
            have hno_f₁ : v_fresh.containsSym σ₁ = Bool.false := by
              cases hc : v_fresh.containsSym σ₁ with
              | false => rfl
              | true =>
                exact False.elim (hfresh₁_r (Or.inr ⟨A, by simp [State.pushAbs, A], by simp [A, RegionAbs.containsSym, Val.containsSym, hc]⟩))
            rcases SharedReborrowVal.expand_fresh hpart hlook_r hv_f_upd hfresh₀_l hfresh₁_l hne hno_f₀ hno_f₁ with
              hpart' | ⟨vh_v, vh_k, σ', hlook_v, hlook_k, hupd_all⟩
            · rw [hΩ'_r_eq]
              exact ⟨Ω_l, Or.inl rfl, StateRel.reborrowSharedBorrow hlook hpart' hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits⟩
            · obtain ⟨σ₀', hgt₀', hfresh₀'_pa⟩ := (Ω_l.pushAbs A').exists_fresh_sym_gt σ'
              obtain ⟨σ₁', hgt₁', hfresh₁'_pa⟩ := (Ω_l.pushAbs A').exists_fresh_sym_gt σ₀'
              have hfresh₀' : Ω_l.FreshSym σ₀' := State.FreshSym.of_pushAbs hfresh₀'_pa
              have hfresh₁' : Ω_l.FreshSym σ₁' := State.FreshSym.of_pushAbs hfresh₁'_pa
              have hne' : σ₀' ≠ σ₁' := Nat.ne_of_lt hgt₁'
              obtain ⟨v', v'_keep, hupd_v, hupd_k, hpart', hall_eq⟩ := hupd_all σ₀' σ₁'
              let h_v := h_loan.append (Hole.ValHole.prepend .loanShr vh_v)
              let h_k := h_loan.append (Hole.ValHole.prepend .loanShr vh_k)
              have hw_l_upd : (Val.loanShr ℓ₀ v).update (Hole.ValHole.prepend .loanShr vh_v) (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁)) =
                  some (.loanShr ℓ₀ v') := by
                rw [Val.update_prepend]; simp [hupd_v]
              have hlook_l_v : Ω_l.lookup h_v = some (.sym σ' (.pair τ₀ τ₁)) := by
                rw [State.lookup_append hlook, Val.lookup_prepend]; simp [Val.lookup, hlook_v]
              obtain ⟨Ω'_l, hupd_l_v', _⟩ := State.update_lookup_self hlook (.loanShr ℓ₀ v')
              have hupd_l : Ω_l.update h_v (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁)) = some Ω'_l := by
                rw [State.update_append hlook (Hole.ValHole.prepend .loanShr vh_v) hw_l_upd, hupd_l_v']
              have huniq_v : h_v.UniqueAbsIn Ω_l := by
                unfold Hole.UniqueAbsIn at huniq ⊢
                have habs_eq : h_v.absId? = h_loan.absId? := by
                  simp only [h_v, Hole.absId?_eq_root_absId?, Hole.root_append]
                rw [habs_eq]; exact huniq
              have hlook'_loan : Ω'_l.lookup h_loan = some (.loanShr ℓ₀ v') := State.lookup_of_update hupd_l_v'
              have hw_1_upd : (Val.loanShr ℓ₀ v_keep).update (Hole.ValHole.prepend .loanShr vh_k) (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁)) =
                  some (.loanShr ℓ₀ v'_keep) := by
                rw [Val.update_prepend]; simp [hupd_k]
              have hlook_1_k : Ω₁.lookup h_k = some (.sym σ' (.pair τ₀ τ₁)) := by
                rw [State.lookup_append hlook_loan_1, Val.lookup_prepend]; simp [Val.lookup, hlook_k]
              obtain ⟨Ω'₁, hupd_1_v'k, _⟩ := State.update_lookup_self hlook_loan_1 (.loanShr ℓ₀ v'_keep)
              have hupd_1_k : Ω₁.update h_k (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁)) = some Ω'₁ := by
                rw [State.update_append hlook_loan_1 (Hole.ValHole.prepend .loanShr vh_k) hw_1_upd, hupd_1_v'k]
              have hupd'_loan : Ω'_l.update h_loan (.loanShr ℓ₀ v'_keep) = some Ω'₁ := by
                rw [State.update_idem hupd_l_v', ← State.update_idem hupd, hupd_1_v'k]
              have huniq_1_k : h_k.UniqueAbsIn Ω₁ := by
                have hu₁ : h_loan.UniqueAbsIn Ω₁ := huniq.of_update hupd
                unfold Hole.UniqueAbsIn at hu₁ ⊢
                have habs_eq : h_k.absId? = h_loan.absId? := by
                  simp only [h_k, Hole.absId?_eq_root_absId?, Hole.root_append]
                rw [habs_eq]; exact hu₁
              obtain ⟨Ω'₂, hlook_2_k, hupd_2_k, hrew', huniq_2_k⟩ :=
                RewriteBorrowShr.forward_update_sym hrew hlook_1_k hupd_1_k huniq_1_k
              obtain ⟨Ω'_r_inner, hlook_r_k, hupd_r_k, hrewSplits', huniq_r_k⟩ :=
                RewriteBorrowShrList.forward_update_sym hrewSplits hlook_2_k hupd_2_k huniq_2_k
              have hpart'' : SharedReborrowVal Ω'_l v' v'_keep v'_fresh splits :=
                hpart'.mono_update hupd_l (by
                  intro σ'' hc
                  have hcon_A' : A'.containsSym σ'' = Bool.true := by
                    simp [A', RegionAbs.containsSym, Val.containsSym, hc]
                  have hnot₀ : σ'' ≠ σ₀' := by
                    rintro rfl
                    exact hfresh₀'_pa (Or.inr ⟨A', by simp [State.pushAbs, A'], hcon_A'⟩)
                  have hnot₁ : σ'' ≠ σ₁' := by
                    rintro rfl
                    exact hfresh₁'_pa (Or.inr ⟨A', by simp [State.pushAbs, A'], hcon_A'⟩)
                  simp [Val.containsSym, beq_eq_false_iff_ne.mpr hnot₀, beq_eq_false_iff_ne.mpr hnot₁])
              have hfreshLoan' : Ω'_l.FreshLoan ℓ₁ :=
                State.FreshLoan.of_update hfreshLoan hupd_l (by simp [Val.containsLoan])
              have hfreshSplits' : ∀ p ∈ splits, Ω'_l.FreshLoan p.2 := fun p hp =>
                State.FreshLoan.of_update (hfreshSplits p hp) hupd_l (by simp [Val.containsLoan])
              have hfreshAbs' : Ω'_l.FreshAbsId absId :=
                State.freshAbsId_of_update hfreshAbs hupd_l
              have hnodupInner' : v'.allLoansShr.Nodup := hall_eq ▸ hnodupInner
              have huniqInner' : ∀ Ω'_c, Ω'_l.update h_loan (.lit .unit) = some Ω'_c →
                  ∀ ℓ' ∈ v'.allLoansShr, ¬ Ω'_c.containsLoanShr ℓ' ∧ ¬ Ω'_c.containsLoanMut ℓ' ∧ ¬ Ω'_c.containsBorrowMut ℓ' := by
                intro Ω'_c hupd_c' ℓ' hmem
                rw [State.update_idem hupd_l_v'] at hupd_c'
                rw [hall_eq] at hmem
                exact huniqInner Ω'_c hupd_c' ℓ' hmem
              have huniq'_loan : h_loan.UniqueAbsIn Ω'_l := huniq.of_update hupd_l
              have hty_k : v'_keep.ty = v_keep.ty := Val.update_ty_eq hlook_k hupd_k rfl
              have hrel_reb : StateRel Ω'_l (Ω'_r_inner.pushAbs A') := by
                dsimp only [A']; rw [← hty_k]
                exact StateRel.reborrowSharedBorrow hlook'_loan hpart'' hfreshLoan' hfreshAbs' hupd'_loan hrew' hnodupInner' huniqInner' huniq'_loan hfreshSplits' hneSplits hnodupSplits hrewSplits'
              have hne_hk_A' : h_k.absId? ≠ some A'.absId := by
                have habs_eq : h_k.absId? = h_loan.absId? := by
                  simp only [h_k, Hole.absId?_eq_root_absId?, Hole.root_append]
                rw [habs_eq]
                exact Hole.absId?_ne_of_lookup_freshAbsId hlook hfreshAbs
              have hlook_r'_k : Ω'_r_inner.lookup h_k = some (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁)) :=
                State.lookup_of_update hupd_r_k
              have hlook_k_push : (Ω'_r_inner.pushAbs A').lookup h_k = some (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁)) := by
                rw [State.lookup_pushAbs_of_absId?_ne hne_hk_A', hlook_r'_k]
              have hne_σ'₀ : σ' ≠ σ₀' := Nat.ne_of_lt hgt₀'
              have hne_σ'₁ : σ' ≠ σ₁' := Nat.ne_of_lt (Nat.lt_trans hgt₀' hgt₁')
              have hfresh_σ'_l' : Ω'_l.FreshSym σ' :=
                freshSym_of_uniqueSym_update_sym hΩ_l.uniqueSym hlook_l_v hupd_l huniq_v
                  (by simp [Val.containsSym, beq_eq_false_iff_ne.mpr hne_σ'₀, beq_eq_false_iff_ne.mpr hne_σ'₁])
              have hfresh_σ'_1' : Ω'₁.FreshSym σ' :=
                State.FreshSym.of_update hfresh_σ'_l' hupd'_loan (by
                  have hcon := hfresh_σ'_l'.containsSym_false_of_lookup hlook'_loan
                  simp only [Val.containsSym] at hcon ⊢
                  rwa [hpart'.containsSym_keep_iff])
              have hfresh_σ'_r' : Ω'_r_inner.FreshSym σ' :=
                hrewSplits'.preserves_freshSym (hrew'.preserves_freshSym hfresh_σ'_1')
              have hnot_fresh_σ' : ¬ Ω_l.FreshSym σ' := by
                intro hf
                have hcon := hf.containsSym_false_of_lookup hlook_l_v
                simp [Val.containsSym] at hcon
              have hv'f_no_σ' : v'_fresh.containsSym σ' = Bool.false := by
                cases hc : v'_fresh.containsSym σ' with
                | false => rfl
                | true =>
                  exfalso
                  rcases Val.containsSym_of_update hv_f_upd hc with hold | hnew
                  · exact hnot_fresh_σ' ((sharedReborrowVal_countSym hpart σ').2.2
                      (Val.containsSym_iff_countSym_pos.mp hold))
                  · simp only [Val.containsSym, beq_iff_eq, Bool.or_eq_true] at hnew
                    rcases hnew with rfl | rfl
                    · exact hnot_fresh_σ' hfresh₀_l
                    · exact hnot_fresh_σ' hfresh₁_l
              have hfresh_σ'_push : (Ω'_r_inner.pushAbs A').FreshSym σ' :=
                State.FreshSym.pushAbs hfresh_σ'_r' (by simp [A', RegionAbs.containsSym, Val.containsSym, hv'f_no_σ'])
              have hupd_k_push : (Ω'_r_inner.pushAbs A').update h_k (.sym σ' (.pair τ₀ τ₁)) = some (Ω_r.pushAbs A') := by
                rw [State.update_pushAbs_of_absId?_ne Ω'_r_inner A' (.sym σ' (.pair τ₀ τ₁)) hne_hk_A',
                    State.update_idem hupd_r_k, State.update_self_of_lookup_uniqueAbsIn huniq_r_k hlook_r_k]
                rfl
              have hfreshAbs'_r : Ω'_r_inner.FreshAbsId A'.absId :=
                hrewSplits'.preserves_freshAbsId (hrew'.preserves_freshAbsId (State.freshAbsId_of_update hfreshAbs' hupd'_loan))
              have huniq_k_push : h_k.UniqueAbsIn (Ω'_r_inner.pushAbs A') :=
                (huniq_r_k.of_update hupd_r_k).pushAbs_of_lookup_freshAbsId hlook_r'_k hfreshAbs'_r
              have hrel_sym : StateRel (Ω'_r_inner.pushAbs A') (Ω_r.pushAbs A') :=
                StateRel.toSymbolic hlook_k_push rfl hfresh_σ'_push hupd_k_push
                  (by simp [Val.sizeof, Ty.sizeof]) rfl huniq_k_push
              have hrel_final : StateRel Ω'_l Ω'_r := by
                rw [hΩ'_r_eq]
                exact StateRel.trans hrel_reb hrel_sym
              exact ⟨Ω'_l, Or.inr ⟨h_v, σ', σ₀', σ₁', τ₀, τ₁, hlook_l_v, hfresh₀', hfresh₁', hne', hupd_l, huniq_v⟩, hrel_final⟩
        · intro hlook_r hupd_r huniq_r
          have hlook_ge : (Ω_r.pushAbs A).lookup (.abs absId (idx'' + 2)) = none := by
            simp [hlook_abs, A]
          rw [State.lookup_append_none hlook_ge] at hlook_r
          cases hlook_r
    · have hlook_r_inner : Ω_r.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
        rw [← State.lookup_pushAbs_of_absId?_ne hne_abs, hlook_r]
      rw [State.update_pushAbs_of_absId?_ne Ω_r A (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) hne_abs] at hupd_r
      rcases Option.map_eq_some_iff.mp hupd_r with ⟨Ω'_r_inner, hupd_r_inner, rfl⟩
      have huniq_r_inner : h.UniqueAbsIn Ω_r := Hole.uniqueAbsIn_of_pushAbs huniq_r
      have hfresh₀_r_inner : Ω_r.FreshSym σ₀ := State.FreshSym.of_pushAbs hfresh₀_r
      have hfresh₁_r_inner : Ω_r.FreshSym σ₁ := State.FreshSym.of_pushAbs hfresh₁_r
      obtain ⟨Ω'₂, hupd_2, hrewSplits', hlook_2, hfresh₀_2, hfresh₁_2, huniq_2⟩ :=
        RewriteBorrowShrList.comm_expandPair hrewSplits hlook_r_inner hfresh₀_r_inner hfresh₁_r_inner hne hupd_r_inner huniq_r_inner
      obtain ⟨Ω'₁, hupd_₁, hrew', hlook_₁, hfresh₀_₁, hfresh₁_₁, huniq_₁⟩ :=
        RewriteBorrowShr.comm_expandPair hrew hlook_2 hfresh₀_2 hfresh₁_2 hne hupd_2 huniq_2
      have hlook_loan_1 : Ω₁.lookup h_loan = some (.loanShr ℓ₀ v_keep) := State.lookup_of_update hupd
      have hatom : (Val.sym σ (.pair τ₀ τ₁)).IsAtomic := Val.isAtomic_sym σ (.pair τ₀ τ₁)
      rcases Hole.trichotomy_of_lookup_isAtomic hlook_₁ hatom hlook_loan_1 with ⟨vh, heq⟩ | hdisj
      · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
        · rw [Hole.append] at heq; subst heq
          rw [hlook_loan_1] at hlook_₁; cases hlook_₁
        · rw [heq, State.lookup_append hlook_loan_1, Val.lookup_prepend] at hlook_₁
          cases δ₀ <;> simp only [Val.lookup, Option.bind] at hlook_₁ <;> try contradiction
          obtain ⟨v'_keep, hv_upd, _⟩ := Val.update_lookup_self v_keep vh' hlook_₁ (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))
          obtain ⟨vh_v, v', hlook_v, hupd_v, hpart', hall_eq⟩ := SharedReborrowVal.expand_keep hpart hlook_₁ hv_upd
          have hw_l_upd : (Val.loanShr ℓ₀ v).update (Hole.ValHole.prepend .loanShr vh_v) (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) =
              some (.loanShr ℓ₀ v') := by
            rw [Val.update_prepend]; simp [hupd_v]
          have hlook_l_in : Ω_l.lookup (h_loan.append (Hole.ValHole.prepend .loanShr vh_v)) = some (.sym σ (.pair τ₀ τ₁)) := by
            rw [State.lookup_append hlook, Val.lookup_prepend]; simp [Val.lookup, hlook_v]
          obtain ⟨Ω'_l, hupd_l_v', _⟩ := State.update_lookup_self hlook (.loanShr ℓ₀ v')
          have hupd_l : Ω_l.update (h_loan.append (Hole.ValHole.prepend .loanShr vh_v)) (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_l := by
            rw [State.update_append hlook (Hole.ValHole.prepend .loanShr vh_v) hw_l_upd, hupd_l_v']
          have hlook'_loan : Ω'_l.lookup h_loan = some (.loanShr ℓ₀ v') := State.lookup_of_update hupd_l_v'
          obtain ⟨Ω'_target, hupd'_loan, _⟩ := State.update_lookup_self hlook'_loan (.loanShr ℓ₀ v'_keep)
          have hw_upd : (Val.loanShr ℓ₀ v_keep).update (Hole.ValHole.prepend .loanShr vh') (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) =
              some (.loanShr ℓ₀ v'_keep) := by
            rw [Val.update_prepend]; simp [hv_upd]
          have hupd_1_eq : Ω₁.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = Ω₁.update h_loan (.loanShr ℓ₀ v'_keep) := by
            rw [heq]
            exact State.update_append hlook_loan_1 (Hole.ValHole.prepend .loanShr vh') hw_upd
          rw [hupd_1_eq] at hupd_₁
          have hupd_1_idem := State.update_idem hupd (.loanShr ℓ₀ v'_keep)
          have hupd'_l_idem := State.update_idem hupd_l_v' (.loanShr ℓ₀ v'_keep)
          have hΩ'_eq : Ω'_target = Ω'₁ := by
            rw [hupd'_l_idem, ← hupd_1_idem, hupd_₁] at hupd'_loan
            cases hupd'_loan; rfl
          subst hΩ'_eq
          have hw_noLoan : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).containsLoan ℓ₁ = Bool.false := by
            simp [Val.containsLoan]
          have hfreshLoan' : Ω'_l.FreshLoan ℓ₁ :=
            State.FreshLoan.of_update hfreshLoan hupd_l hw_noLoan
          have hfreshSplits' : ∀ p ∈ splits, Ω'_l.FreshLoan p.2 := fun p hp =>
            State.FreshLoan.of_update (hfreshSplits p hp) hupd_l (by simp [Val.containsLoan])
          have hfreshAbs' : Ω'_l.FreshAbsId absId :=
            State.freshAbsId_of_update hfreshAbs hupd_l
          have huniq'_loan : h_loan.UniqueAbsIn Ω'_l := huniq.of_update hupd_l
          have huniq_l : (h_loan.append (Hole.ValHole.prepend .loanShr vh_v)).UniqueAbsIn Ω_l := by
            have hroot_eq : (h_loan.append (Hole.ValHole.prepend .loanShr vh_v)).root = h.root := by
              rw [Hole.root_append, heq, Hole.root_append]
            have habs_eq : (h_loan.append (Hole.ValHole.prepend .loanShr vh_v)).absId? = h.absId? := by
              simp only [Hole.absId?_eq_root_absId?, hroot_eq]
            have hu := (Hole.uniqueAbsIn_iff_of_update hupd).mpr huniq_₁
            unfold Hole.UniqueAbsIn at hu ⊢; rw [habs_eq]; exact hu
          have hfresh₀_l : Ω_l.FreshSym σ₀ :=
            State.FreshSym.of_lookup_false_update hlook hupd
              (by
                have hcon := hfresh₀_₁.containsSym_false_of_lookup hlook_loan_1
                simp only [Val.containsSym] at hcon ⊢
                rwa [← hpart.containsSym_keep_iff])
              (Hole.uniqueAbsIn_iff_countP.mp huniq) hfresh₀_₁
          have hfresh₁_l : Ω_l.FreshSym σ₁ :=
            State.FreshSym.of_lookup_false_update hlook hupd
              (by
                have hcon := hfresh₁_₁.containsSym_false_of_lookup hlook_loan_1
                simp only [Val.containsSym] at hcon ⊢
                rwa [← hpart.containsSym_keep_iff])
              (Hole.uniqueAbsIn_iff_countP.mp huniq) hfresh₁_₁
          have hnodupInner' : v'.allLoansShr.Nodup := by
            rw [hall_eq]; exact hnodupInner
          have huniqInner' : ∀ Ω'_c, Ω'_l.update h_loan (.lit .unit) = some Ω'_c →
              ∀ ℓ' ∈ v'.allLoansShr, ¬ Ω'_c.containsLoanShr ℓ' ∧ ¬ Ω'_c.containsLoanMut ℓ' ∧ ¬ Ω'_c.containsBorrowMut ℓ' := by
            intro Ω'_c hupd_c' ℓ' hmem
            have hsame : Ω'_l.update h_loan (.lit .unit) = Ω_l.update h_loan (.lit .unit) := by
              rw [State.update_idem hupd_l_v']
            rw [hsame] at hupd_c'
            rw [hall_eq] at hmem
            exact huniqInner Ω'_c hupd_c' ℓ' hmem
          have hpart'' : SharedReborrowVal Ω'_l v' v'_keep v_fresh splits :=
            hpart'.mono_update hupd_l (by
              intro σ' hc
              have hcon_A : A.containsSym σ' = Bool.true := by
                simp [A, RegionAbs.containsSym, Val.containsSym, hc]
              have hnot₀ : σ' ≠ σ₀ := by
                rintro rfl
                exact hfresh₀_r (Or.inr ⟨A, by simp [State.pushAbs, A], hcon_A⟩)
              have hnot₁ : σ' ≠ σ₁ := by
                rintro rfl
                exact hfresh₁_r (Or.inr ⟨A, by simp [State.pushAbs, A], hcon_A⟩)
              simp [Val.containsSym, beq_eq_false_iff_ne.mpr hnot₀, beq_eq_false_iff_ne.mpr hnot₁])
          have hty_k : v'_keep.ty = v_keep.ty := Val.update_ty_eq hlook_₁ hv_upd rfl
          refine ⟨Ω'_l,
            Or.inr ⟨h_loan.append (Hole.ValHole.prepend .loanShr vh_v), σ, σ₀, σ₁, τ₀, τ₁,
              hlook_l_in, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l⟩, ?_⟩
          dsimp only [A]; rw [← hty_k]
          exact StateRel.reborrowSharedBorrow hlook'_loan hpart'' hfreshLoan' hfreshAbs' hupd'_loan hrew' hnodupInner' huniqInner' huniq'_loan hfreshSplits' hneSplits hnodupSplits hrewSplits'
      · have hdisj' : h_loan.Disjoint h := hdisj.symm
        have hlook_l : Ω_l.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
          rw [← State.lookup_of_update_disjoint hdisj' hupd, hlook_₁]
        obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))
        obtain ⟨Ω_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj' hupd hupd_l
        rw [hupd_₁] at hc₁; injection hc₁ with heq; subst heq
        have hlook'_loan : Ω'_l.lookup h_loan = some (.loanShr ℓ₀ v) := by
          rw [State.lookup_of_update_disjoint hdisj hupd_l, hlook]
        have hw_noLoan : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).containsLoan ℓ₁ = Bool.false := by
          simp [Val.containsLoan]
        have hfreshLoan' : Ω'_l.FreshLoan ℓ₁ :=
          State.FreshLoan.of_update hfreshLoan hupd_l hw_noLoan
        have hfreshSplits' : ∀ p ∈ splits, Ω'_l.FreshLoan p.2 := fun p hp =>
          State.FreshLoan.of_update (hfreshSplits p hp) hupd_l (by simp [Val.containsLoan])
        have hfreshAbs' : Ω'_l.FreshAbsId absId :=
          State.freshAbsId_of_update hfreshAbs hupd_l
        have hpart' : SharedReborrowVal Ω'_l v v_keep v_fresh splits :=
          hpart.mono_update hupd_l (by
            intro σ' hc
            have hcon_A : A.containsSym σ' = Bool.true := by
              simp [A, RegionAbs.containsSym, Val.containsSym, hc]
            have hnot₀ : σ' ≠ σ₀ := by
              rintro rfl
              exact hfresh₀_r (Or.inr ⟨A, by simp [State.pushAbs, A], hcon_A⟩)
            have hnot₁ : σ' ≠ σ₁ := by
              rintro rfl
              exact hfresh₁_r (Or.inr ⟨A, by simp [State.pushAbs, A], hcon_A⟩)
            simp [Val.containsSym, beq_eq_false_iff_ne.mpr hnot₀, beq_eq_false_iff_ne.mpr hnot₁])
        have huniq'_loan : h_loan.UniqueAbsIn Ω'_l := huniq.of_update hupd_l
        have huniq_l : h.UniqueAbsIn Ω_l := (Hole.uniqueAbsIn_iff_of_update hupd).mpr huniq_₁
        have hfresh₀_l : Ω_l.FreshSym σ₀ :=
          State.FreshSym.of_lookup_false_update hlook hupd
            (by
              have hcon := hfresh₀_₁.containsSym_false_of_lookup hlook_loan_1
              simp only [Val.containsSym] at hcon ⊢
              rwa [← hpart.containsSym_keep_iff])
            (Hole.uniqueAbsIn_iff_countP.mp huniq) hfresh₀_₁
        have hfresh₁_l : Ω_l.FreshSym σ₁ :=
          State.FreshSym.of_lookup_false_update hlook hupd
            (by
              have hcon := hfresh₁_₁.containsSym_false_of_lookup hlook_loan_1
              simp only [Val.containsSym] at hcon ⊢
              rwa [← hpart.containsSym_keep_iff])
            (Hole.uniqueAbsIn_iff_countP.mp huniq) hfresh₁_₁
        have huniqInner' : ∀ Ω'_c, Ω'_l.update h_loan (.lit .unit) = some Ω'_c →
            ∀ ℓ' ∈ v.allLoansShr, ¬ Ω'_c.containsLoanShr ℓ' ∧ ¬ Ω'_c.containsLoanMut ℓ' ∧ ¬ Ω'_c.containsBorrowMut ℓ' := by
          intro Ω'_c hupd_c' ℓ' hmem
          obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
          obtain ⟨Ω_m, hc1, hc2⟩ := State.update_comm_of_disjoint hdisj hupd_l hupd_c
          rw [hupd_c'] at hc1; injection hc1 with e; subst e
          have hno := huniqInner Ω_c hupd_c ℓ' hmem
          have hw_no_ls : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).containsLoanShr ℓ' = Bool.false := by simp [Val.containsLoanShr]
          have hw_no_lm : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).containsLoanMut ℓ' = Bool.false := by simp [Val.containsLoanMut]
          have hw_no_bm : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).containsBorrowMut ℓ' = Bool.false := by simp [Val.containsBorrowMut]
          refine ⟨State.not_containsLoanShr_of_update_any hc2 hno.1 hw_no_ls,
                  State.not_containsLoanMut_of_update_any hc2 hno.2.1 hw_no_lm,
                  State.not_containsBorrowMut_of_update_any hc2 hno.2.2 hw_no_bm⟩
        exact ⟨Ω'_l,
          Or.inr ⟨h, σ, σ₀, σ₁, τ₀, τ₁, hlook_l, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l⟩,
          StateRel.reborrowSharedBorrow hlook'_loan hpart' hfreshLoan' hfreshAbs' hc₂ hrew' hnodupInner huniqInner' huniq'_loan hfreshSplits' hneSplits hnodupSplits hrewSplits'⟩

theorem State.uniqueAbsAt_pushAbs_self {Ω : State} {A : RegionAbs}
    (hfresh : Ω.FreshAbsId A.absId) :
    (Ω.pushAbs A).UniqueAbsAt A.absId := by
  simp only [State.UniqueAbsAt, State.pushAbs, List.countP_append, List.countP_singleton, beq_self_eq_true, ↓reduceIte]
  have hzero : Ω.abs.countP (fun B => B.absId == A.absId) = 0 := by
    rw [List.countP_eq_zero]
    intro B hB
    simp only [beq_iff_eq]
    exact fun hEq => hfresh ⟨B, hB, hEq⟩
  omega

theorem comm_expandPair_reborrowSharedLoan_rew
    {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ Ω'₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    (hlook_2 : Ω₂.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hfresh₀_2 : Ω₂.FreshSym σ₀)
    (hfresh₁_2 : Ω₂.FreshSym σ₁)
    (hne : σ₀ ≠ σ₁)
    (hupd_2 : Ω₂.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'₂)
    (huniq_2 : h.UniqueAbsIn Ω₂) :
    ∃ Ω'₁, Ω₁.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'₁ ∧
      RewriteBorrowShrRes ℓ₀ ℓ₁ Ω'₁ Ω'₂ ∧
      (Ω'₁ = Ω'₂ ∨ (¬ Ω'₂.containsBorrowShrRes ℓ₀ → Ω'₂.FreshLoan ℓ₀)) ∧
      Ω₁.lookup h = some (.sym σ (.pair τ₀ τ₁)) ∧
      Ω₁.FreshSym σ₀ ∧ Ω₁.FreshSym σ₁ ∧ h.UniqueAbsIn Ω₁ := by
  rcases hnoMut with rfl | hfresh_imp
  · exact ⟨Ω'₂, hupd_2, .refl Ω'₂, Or.inl rfl, hlook_2, hfresh₀_2, hfresh₁_2, huniq_2⟩
  · obtain ⟨Ω'₁, hupd_₁, hrew', hlook_₁, hfresh₀_₁, hfresh₁_₁, huniq_₁⟩ :=
      RewriteBorrowShrRes.comm_expandPair hrew hlook_2 hfresh₀_2 hfresh₁_2 hne hupd_2 huniq_2
    refine ⟨Ω'₁, hupd_₁, hrew', Or.inr fun hn' => ?_, hlook_₁, hfresh₀_₁, hfresh₁_₁, huniq_₁⟩
    have hbs_iff := IsZeroOf.iff_of_update_eq (valHoleAdditive_countBorrowShrRes ℓ₀) hlook_2 hupd_2 huniq_2 rfl
    rw [isZeroOf_countBorrowShrRes_iff, isZeroOf_countBorrowShrRes_iff] at hbs_iff
    exact State.FreshLoan.of_update (hfresh_imp (hbs_iff.mp hn')) hupd_2 (by simp [Val.containsLoan])

theorem expandPair_comm_reborrowSharedLoan
    {Ω_l Ω₁ Ω₂ Ω₃ Ω'_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
    {splits : List (Loan × Loan)}
    {absId : AbsId} {regions : List RegionVar}
    (hΩ_l : Ω_l.WF)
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
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃)
    (hstep : IsZeroOrOneExpandPair
      (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneExpandPair Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  let A : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }
  rcases hstep with rfl | ⟨h, σ, σ₀, σ₁, τ₀, τ₁, hlook_r, hfresh₀_r, hfresh₁_r, hne, hupd_r, huniq_r⟩
  · exact ⟨Ω_l, Or.inl rfl,
      StateRel.reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits⟩
  · have hno_k₀ : v_keep.containsSym σ₀ = Bool.false := by
      cases hc : v_keep.containsSym σ₀ with
      | false => rfl
      | true =>
        exact False.elim (hfresh₀_r (Or.inr ⟨A, by simp [State.pushAbs, A], by simp [A, RegionAbs.containsSym, Val.containsSym, hc]⟩))
    have hno_k₁ : v_keep.containsSym σ₁ = Bool.false := by
      cases hc : v_keep.containsSym σ₁ with
      | false => rfl
      | true =>
        exact False.elim (hfresh₁_r (Or.inr ⟨A, by simp [State.pushAbs, A], by simp [A, RegionAbs.containsSym, Val.containsSym, hc]⟩))
    have hfresh₀_₁_pre : Ω₁.FreshSym σ₀ := hrew.freshSym_of_right (hrewSplits.freshSym_of_right (State.FreshSym.of_pushAbs hfresh₀_r))
    have hfresh₁_₁_pre : Ω₁.FreshSym σ₁ := hrew.freshSym_of_right (hrewSplits.freshSym_of_right (State.FreshSym.of_pushAbs hfresh₁_r))
    have hfresh₀_l : Ω_l.FreshSym σ₀ :=
      State.FreshSym.of_lookup_false_update hlook hupd
        (by simp only [Val.containsSym]; rw [← hpart.containsSym_keep_iff]; exact hno_k₀)
        (Hole.uniqueAbsIn_iff_countP.mp huniq) hfresh₀_₁_pre
    have hfresh₁_l : Ω_l.FreshSym σ₁ :=
      State.FreshSym.of_lookup_false_update hlook hupd
        (by simp only [Val.containsSym]; rw [← hpart.containsSym_keep_iff]; exact hno_k₁)
        (Hole.uniqueAbsIn_iff_countP.mp huniq) hfresh₁_₁_pre
    by_cases hne_abs : h.absId? = some A.absId
    · obtain ⟨vh, heq_h⟩ := Hole.exists_root_append h
      cases hr : h.root with
      | id i =>
        rw [Hole.absId?_eq_root_absId?, hr] at hne_abs; cases hne_abs
      | abs a idx =>
        have heq_id : a = absId := by simpa [Hole.absId?, hr, HoleRoot.absId?, A] using hne_abs
        subst a
        rw [hr, Hole.ofRoot] at heq_h; subst heq_h
        have hfreshAbs₁ : Ω₁.FreshAbsId absId := State.freshAbsId_of_update hfreshAbs hupd
        have hfreshAbs₂ : Ω₂.FreshAbsId absId := RewriteBorrowShrRes.preserves_freshAbsId hrew hfreshAbs₁
        have hfreshAbs₃ : Ω₃.FreshAbsId absId := hrewSplits.preserves_freshAbsId hfreshAbs₂
        have hfindA : (Ω₃.pushAbs A).findAbs? absId = some A := State.findAbs?_pushAbs_self hfreshAbs₃
        have hlook_abs : (Ω₃.pushAbs A).lookup (.abs absId idx) = A.vals[idx]? := by
          simp only [State.lookup, hfindA]
        revert hlook_r hupd_r huniq_r
        rcases idx with _ | _ | idx''
        · intro hlook_r hupd_r huniq_r
          have hlook_0 : (Ω₃.pushAbs A).lookup (.abs absId 0) = some (.borrowShr ℓ₁ v_fresh.ty) := by
            simp [hlook_abs, A]
          rw [State.lookup_append hlook_0] at hlook_r
          exact False.elim (not_lookup_sym_of_borrowShr hlook_r)
        · intro hlook_r hupd_r huniq_r
          have hlook_1 : (Ω₃.pushAbs A).lookup (.abs absId 1) = some (.loanShr ℓ₀ v_keep) := by
            simp [hlook_abs, A]
          rw [State.lookup_append hlook_1] at hlook_r
          rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
          · cases hlook_r
          · rw [Val.lookup_prepend] at hlook_r
            cases δ₀ <;> simp only [Val.lookup, Option.bind] at hlook_r <;> try contradiction
            obtain ⟨v'_keep, hv_k_upd, _⟩ := Val.update_lookup_self v_keep vh' hlook_r (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))
            have hw_k_upd : (Val.loanShr ℓ₀ v_keep).update (Hole.ValHole.prepend .loanShr vh') (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) =
                some (.loanShr ℓ₀ v'_keep) := by
              rw [Val.update_prepend]; simp [hv_k_upd]
            have hupd_r_abs : (Ω₃.pushAbs A).update (.abs absId 1) (.loanShr ℓ₀ v'_keep) = some Ω'_r := by
              rw [← State.update_append hlook_1 (Hole.ValHole.prepend .loanShr vh') hw_k_upd]
              exact hupd_r
            let A' : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v'_keep] }
            have hΩ'_r_eq : Ω'_r = Ω₃.pushAbs A' := by
              simp only [State.update, hfindA] at hupd_r_abs
              have hlt : 1 < A.vals.length := by simp [A]
              simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd_r_abs
              rw [← hupd_r_abs, State.updateAbsVals_pushAbs_self A _ hfreshAbs₃]
              rfl
            obtain ⟨vh_v, v', hlook_v, hupd_v, hpart', hall_eq⟩ := SharedReborrowVal.expand_keep hpart hlook_r hv_k_upd
            let h_v := h_loan.append (Hole.ValHole.prepend .loanShr vh_v)
            have hw_l_upd : (Val.loanShr ℓ₀ v).update (Hole.ValHole.prepend .loanShr vh_v) (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) =
                some (.loanShr ℓ₀ v') := by
              rw [Val.update_prepend]; simp [hupd_v]
            have hlook_l_v : Ω_l.lookup h_v = some (.sym σ (.pair τ₀ τ₁)) := by
              rw [State.lookup_append hlook, Val.lookup_prepend]; simp [Val.lookup, hlook_v]
            obtain ⟨Ω'_l, hupd_l_v', _⟩ := State.update_lookup_self hlook (.loanShr ℓ₀ v')
            have hupd_l : Ω_l.update h_v (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_l := by
              rw [State.update_append hlook (Hole.ValHole.prepend .loanShr vh_v) hw_l_upd, hupd_l_v']
            have huniq_v : h_v.UniqueAbsIn Ω_l := by
              unfold Hole.UniqueAbsIn at huniq ⊢
              have habs_eq : h_v.absId? = h_loan.absId? := by
                simp only [h_v, Hole.absId?_eq_root_absId?, Hole.root_append]
              rw [habs_eq]; exact huniq
            have hlook'_loan : Ω'_l.lookup h_loan = some (.loanShr ℓ₀ v') := State.lookup_of_update hupd_l_v'
            have hupd'_loan : Ω'_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁ := by
              rw [State.update_idem hupd_l_v', hupd]
            have hlook_loan_1 : Ω₁.lookup h_loan = some (.loanShr ℓ₁ v_fresh) := State.lookup_of_update hupd
            have hpart'' : SharedReborrowVal Ω'_l v' v'_keep v_fresh splits :=
              hpart'.mono_update hupd_l (by
                intro σ'' hc
                have hnot₀ : σ'' ≠ σ₀ := by
                  rintro rfl
                  have hcon := hfresh₀_₁_pre.containsSym_false_of_lookup hlook_loan_1
                  simp [Val.containsSym, hc] at hcon
                have hnot₁ : σ'' ≠ σ₁ := by
                  rintro rfl
                  have hcon := hfresh₁_₁_pre.containsSym_false_of_lookup hlook_loan_1
                  simp [Val.containsSym, hc] at hcon
                simp [Val.containsSym, beq_eq_false_iff_ne.mpr hnot₀, beq_eq_false_iff_ne.mpr hnot₁])
            have hfreshLoan' : Ω'_l.FreshLoan ℓ₁ :=
              State.FreshLoan.of_update hfreshLoan hupd_l (by simp [Val.containsLoan])
            have hfreshSplits' : ∀ p ∈ splits, Ω'_l.FreshLoan p.2 := fun p hp =>
              State.FreshLoan.of_update (hfreshSplits p hp) hupd_l (by simp [Val.containsLoan])
            have hfreshAbs' : Ω'_l.FreshAbsId absId :=
              State.freshAbsId_of_update hfreshAbs hupd_l
            have hnodupInner' : v'.allLoansShr.Nodup := hall_eq ▸ hnodupInner
            have huniqInner' : ∀ Ω'_c, Ω'_l.update h_loan (.lit .unit) = some Ω'_c →
                ∀ ℓ' ∈ v'.allLoansShr, ¬ Ω'_c.containsLoanShr ℓ' ∧ ¬ Ω'_c.containsLoanMut ℓ' ∧ ¬ Ω'_c.containsBorrowMut ℓ' := by
              intro Ω'_c hupd_c' ℓ' hmem
              rw [State.update_idem hupd_l_v'] at hupd_c'
              rw [hall_eq] at hmem
              exact huniqInner Ω'_c hupd_c' ℓ' hmem
            have huniq'_loan : h_loan.UniqueAbsIn Ω'_l := huniq.of_update hupd_l
            rw [hΩ'_r_eq]
            exact ⟨Ω'_l, Or.inr ⟨h_v, σ, σ₀, σ₁, τ₀, τ₁, hlook_l_v, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_v⟩,
              StateRel.reborrowSharedLoan hlook'_loan hpart'' hfreshLoan' hfreshAbs' hupd'_loan hnoLoanShr hrew hnoMut hnodupInner' huniqInner' huniq'_loan hfreshSplits' hneSplits hnodupSplits hrewSplits⟩
        · intro hlook_r hupd_r huniq_r
          have hlook_ge : (Ω₃.pushAbs A).lookup (.abs absId (idx'' + 2)) = none := by
            simp [hlook_abs, A]
          rw [State.lookup_append_none hlook_ge] at hlook_r
          cases hlook_r
    · have hlook_3 : Ω₃.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
        rw [← State.lookup_pushAbs_of_absId?_ne hne_abs, hlook_r]
      rw [State.update_pushAbs_of_absId?_ne Ω₃ A (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) hne_abs] at hupd_r
      rcases Option.map_eq_some_iff.mp hupd_r with ⟨Ω'₃, hupd_3, rfl⟩
      have huniq_3 : h.UniqueAbsIn Ω₃ := Hole.uniqueAbsIn_of_pushAbs huniq_r
      have hfresh₀_3 : Ω₃.FreshSym σ₀ := State.FreshSym.of_pushAbs hfresh₀_r
      have hfresh₁_3 : Ω₃.FreshSym σ₁ := State.FreshSym.of_pushAbs hfresh₁_r
      obtain ⟨Ω'₂, hupd_2, hrewSplits', hlook_2, hfresh₀_2, hfresh₁_2, huniq_2⟩ :=
        RewriteBorrowShrList.comm_expandPair hrewSplits hlook_3 hfresh₀_3 hfresh₁_3 hne hupd_3 huniq_3
      obtain ⟨Ω'₁, hupd_₁, hrew', hnoMut', hlook_₁, hfresh₀_₁, hfresh₁_₁, huniq_₁⟩ :=
        comm_expandPair_reborrowSharedLoan_rew hrew hnoMut hlook_2 hfresh₀_2 hfresh₁_2 hne hupd_2 huniq_2
      have hnoLoanShr' : ¬ Ω'₁.containsLoanShr ℓ₀ :=
        State.not_containsLoanShr_of_update_any hupd_₁ hnoLoanShr (by simp [Val.containsLoanShr])
      have hlook_loan_1 : Ω₁.lookup h_loan = some (.loanShr ℓ₁ v_fresh) := State.lookup_of_update hupd
      have hatom : (Val.sym σ (.pair τ₀ τ₁)).IsAtomic := Val.isAtomic_sym σ (.pair τ₀ τ₁)
      rcases Hole.trichotomy_of_lookup_isAtomic hlook_₁ hatom hlook_loan_1 with ⟨vh, heq⟩ | hdisj
      · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
        · rw [Hole.append] at heq; subst heq
          rw [hlook_loan_1] at hlook_₁; cases hlook_₁
        · rw [heq, State.lookup_append hlook_loan_1, Val.lookup_prepend] at hlook_₁
          cases δ₀ <;> simp only [Val.lookup, Option.bind] at hlook_₁ <;> try contradiction
          obtain ⟨v'_fresh, hv_f_upd, _⟩ := Val.update_lookup_self v_fresh vh' hlook_₁ (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))
          have hw_f_upd : (Val.loanShr ℓ₁ v_fresh).update (Hole.ValHole.prepend .loanShr vh') (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) =
              some (.loanShr ℓ₁ v'_fresh) := by
            rw [Val.update_prepend]; simp [hv_f_upd]
          have hupd_1_eq : Ω₁.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = Ω₁.update h_loan (.loanShr ℓ₁ v'_fresh) := by
            rw [heq]
            exact State.update_append hlook_loan_1 (Hole.ValHole.prepend .loanShr vh') hw_f_upd
          have hupd_l_v'f : Ω_l.update h_loan (.loanShr ℓ₁ v'_fresh) = some Ω'₁ := by
            rw [← State.update_idem hupd, ← hupd_1_eq, hupd_₁]
          have hno_f₀ : v_fresh.containsSym σ₀ = Bool.false := by
            have hcon := hfresh₀_₁.containsSym_false_of_lookup hlook_loan_1
            simpa [Val.containsSym] using hcon
          have hno_f₁ : v_fresh.containsSym σ₁ = Bool.false := by
            have hcon := hfresh₁_₁.containsSym_false_of_lookup hlook_loan_1
            simpa [Val.containsSym] using hcon
          have hty_f : v'_fresh.ty = v_fresh.ty := Val.update_ty_eq hlook_₁ hv_f_upd rfl
          rcases SharedReborrowVal.expand_fresh hpart hlook_₁ hv_f_upd hfresh₀_l hfresh₁_l hne hno_f₀ hno_f₁ with
            hpart' | ⟨vh_v, vh_k, σ', hlook_v, hlook_k, hupd_all⟩
          · refine ⟨Ω_l, Or.inl rfl, ?_⟩
            dsimp only [A]; rw [← hty_f]
            exact StateRel.reborrowSharedLoan hlook hpart' hfreshLoan hfreshAbs hupd_l_v'f hnoLoanShr' hrew' hnoMut' hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits'
          · let B_guard : RegionAbs := { absId := absId, regions := regions, vals := [v'_fresh] }
            obtain ⟨σ₀', hgt₀', hfresh₀'_pa⟩ := (Ω_l.pushAbs B_guard).exists_fresh_sym_gt σ'
            obtain ⟨σ₁', hgt₁', hfresh₁'_pa⟩ := (Ω_l.pushAbs B_guard).exists_fresh_sym_gt σ₀'
            have hfresh₀' : Ω_l.FreshSym σ₀' := State.FreshSym.of_pushAbs hfresh₀'_pa
            have hfresh₁' : Ω_l.FreshSym σ₁' := State.FreshSym.of_pushAbs hfresh₁'_pa
            have hne' : σ₀' ≠ σ₁' := Nat.ne_of_lt hgt₁'
            obtain ⟨v', v'_keep, hupd_v, hupd_k, hpart', hall_eq⟩ := hupd_all σ₀' σ₁'
            let h_v := h_loan.append (Hole.ValHole.prepend .loanShr vh_v)
            have hw_l_upd : (Val.loanShr ℓ₀ v).update (Hole.ValHole.prepend .loanShr vh_v) (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁)) =
                some (.loanShr ℓ₀ v') := by
              rw [Val.update_prepend]; simp [hupd_v]
            have hlook_l_v : Ω_l.lookup h_v = some (.sym σ' (.pair τ₀ τ₁)) := by
              rw [State.lookup_append hlook, Val.lookup_prepend]; simp [Val.lookup, hlook_v]
            obtain ⟨Ω'_l, hupd_l_v', _⟩ := State.update_lookup_self hlook (.loanShr ℓ₀ v')
            have hupd_l : Ω_l.update h_v (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁)) = some Ω'_l := by
              rw [State.update_append hlook (Hole.ValHole.prepend .loanShr vh_v) hw_l_upd, hupd_l_v']
            have huniq_v : h_v.UniqueAbsIn Ω_l := by
              unfold Hole.UniqueAbsIn at huniq ⊢
              have habs_eq : h_v.absId? = h_loan.absId? := by
                simp only [h_v, Hole.absId?_eq_root_absId?, Hole.root_append]
              rw [habs_eq]; exact huniq
            let A' : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v'_keep] }
            have hlook'_loan : Ω'_l.lookup h_loan = some (.loanShr ℓ₀ v') := State.lookup_of_update hupd_l_v'
            have hupd'_loan : Ω'_l.update h_loan (.loanShr ℓ₁ v'_fresh) = some Ω'₁ := by
              rw [State.update_idem hupd_l_v', hupd_l_v'f]
            have hpart'' : SharedReborrowVal Ω'_l v' v'_keep v'_fresh splits :=
              hpart'.mono_update hupd_l (by
                intro σ'' hc
                have hcon_B : B_guard.containsSym σ'' = Bool.true := by
                  simp [B_guard, RegionAbs.containsSym, hc]
                have hnot₀ : σ'' ≠ σ₀' := by
                  rintro rfl
                  exact hfresh₀'_pa (Or.inr ⟨B_guard, by simp [State.pushAbs, B_guard], hcon_B⟩)
                have hnot₁ : σ'' ≠ σ₁' := by
                  rintro rfl
                  exact hfresh₁'_pa (Or.inr ⟨B_guard, by simp [State.pushAbs, B_guard], hcon_B⟩)
                simp [Val.containsSym, beq_eq_false_iff_ne.mpr hnot₀, beq_eq_false_iff_ne.mpr hnot₁])
            have hfreshLoan' : Ω'_l.FreshLoan ℓ₁ :=
              State.FreshLoan.of_update hfreshLoan hupd_l (by simp [Val.containsLoan])
            have hfreshSplits' : ∀ p ∈ splits, Ω'_l.FreshLoan p.2 := fun p hp =>
              State.FreshLoan.of_update (hfreshSplits p hp) hupd_l (by simp [Val.containsLoan])
            have hfreshAbs' : Ω'_l.FreshAbsId absId :=
              State.freshAbsId_of_update hfreshAbs hupd_l
            have hnodupInner' : v'.allLoansShr.Nodup := hall_eq ▸ hnodupInner
            have huniqInner' : ∀ Ω'_c, Ω'_l.update h_loan (.lit .unit) = some Ω'_c →
                ∀ ℓ' ∈ v'.allLoansShr, ¬ Ω'_c.containsLoanShr ℓ' ∧ ¬ Ω'_c.containsLoanMut ℓ' ∧ ¬ Ω'_c.containsBorrowMut ℓ' := by
              intro Ω'_c hupd_c' ℓ' hmem
              rw [State.update_idem hupd_l_v'] at hupd_c'
              rw [hall_eq] at hmem
              exact huniqInner Ω'_c hupd_c' ℓ' hmem
            have huniq'_loan : h_loan.UniqueAbsIn Ω'_l := huniq.of_update hupd_l
            have hrel_reb : StateRel Ω'_l (Ω'₃.pushAbs A') := by
              dsimp only [A']; rw [← hty_f]
              exact StateRel.reborrowSharedLoan hlook'_loan hpart'' hfreshLoan' hfreshAbs' hupd'_loan hnoLoanShr' hrew' hnoMut' hnodupInner' huniqInner' huniq'_loan hfreshSplits' hneSplits hnodupSplits hrewSplits'
            have hfreshAbs'₃ : Ω'₃.FreshAbsId A'.absId :=
              hrewSplits'.preserves_freshAbsId (hrew'.preserves_freshAbsId (State.freshAbsId_of_update hfreshAbs' hupd'_loan))
            have hfindA' : (Ω'₃.pushAbs A').findAbs? absId = some A' := State.findAbs?_pushAbs_self hfreshAbs'₃
            have hlook_abs_1 : (Ω'₃.pushAbs A').lookup (.abs absId 1) = some (.loanShr ℓ₀ v'_keep) := by
              simp [State.lookup, hfindA', A']
            have hlook_v'k : v'_keep.lookup vh_k = some (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁)) :=
              Val.lookup_of_update hupd_k
            have hupd_v'k_back : v'_keep.update vh_k (.sym σ' (.pair τ₀ τ₁)) = some v_keep := by
              rw [Val.update_idem hupd_k, Val.update_self_of_lookup hlook_k]
            have hw_abs_back : (Val.loanShr ℓ₀ v'_keep).update (Hole.ValHole.prepend .loanShr vh_k) (.sym σ' (.pair τ₀ τ₁)) =
                some (.loanShr ℓ₀ v_keep) := by
              rw [Val.update_prepend]; simp [hupd_v'k_back]
            let h_abs_k := Hole.append (.abs absId 1) (Hole.ValHole.prepend .loanShr vh_k)
            have hlook_abs_k : (Ω'₃.pushAbs A').lookup h_abs_k = some (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁)) := by
              rw [State.lookup_append hlook_abs_1, Val.lookup_prepend]; simp [Val.lookup, hlook_v'k]
            have hupd_abs_k : (Ω'₃.pushAbs A').update h_abs_k (.sym σ' (.pair τ₀ τ₁)) = some (Ω'₃.pushAbs A) := by
              rw [State.update_append hlook_abs_1 (Hole.ValHole.prepend .loanShr vh_k) hw_abs_back]
              simp only [State.update, hfindA']
              have hlt : 1 < A'.vals.length := by simp [A']
              simp only [hlt, ↓reduceIte, Option.some.injEq]
              exact State.updateAbsVals_pushAbs_self A' _ hfreshAbs'₃
            have hne_σ'₀ : σ' ≠ σ₀' := Nat.ne_of_lt hgt₀'
            have hne_σ'₁ : σ' ≠ σ₁' := Nat.ne_of_lt (Nat.lt_trans hgt₀' hgt₁')
            have hfresh_σ'_l' : Ω'_l.FreshSym σ' :=
              freshSym_of_uniqueSym_update_sym hΩ_l.uniqueSym hlook_l_v hupd_l huniq_v
                (by simp [Val.containsSym, beq_eq_false_iff_ne.mpr hne_σ'₀, beq_eq_false_iff_ne.mpr hne_σ'₁])
            have hnot_fresh_σ' : ¬ Ω_l.FreshSym σ' := by
              intro hf
              have hcon := hf.containsSym_false_of_lookup hlook_l_v
              simp [Val.containsSym] at hcon
            have hv'f_no_σ' : v'_fresh.containsSym σ' = Bool.false := by
              cases hc : v'_fresh.containsSym σ' with
              | false => rfl
              | true =>
                exfalso
                rcases Val.containsSym_of_update hv_f_upd hc with hold | hnew
                · exact hnot_fresh_σ' ((sharedReborrowVal_countSym hpart σ').2.2
                    (Val.containsSym_iff_countSym_pos.mp hold))
                · simp only [Val.containsSym, beq_iff_eq, Bool.or_eq_true] at hnew
                  rcases hnew with rfl | rfl
                  · exact hnot_fresh_σ' hfresh₀_l
                  · exact hnot_fresh_σ' hfresh₁_l
            have hfresh_σ'_1' : Ω'₁.FreshSym σ' :=
              State.FreshSym.of_update hfresh_σ'_l' hupd'_loan (by simp [Val.containsSym, hv'f_no_σ'])
            have hfresh_σ'_3' : Ω'₃.FreshSym σ' := hrewSplits'.preserves_freshSym (hrew'.preserves_freshSym hfresh_σ'_1')
            have hv'k_no_σ' : v'_keep.containsSym σ' = Bool.false := by
              rw [hpart'.containsSym_keep_iff]
              have hcon := hfresh_σ'_l'.containsSym_false_of_lookup hlook'_loan
              simpa [Val.containsSym] using hcon
            have hfresh_σ'_push : (Ω'₃.pushAbs A').FreshSym σ' :=
              State.FreshSym.pushAbs hfresh_σ'_3' (by simp [A', RegionAbs.containsSym, Val.containsSym, hv'k_no_σ'])
            have huniq_abs_k : h_abs_k.UniqueAbsIn (Ω'₃.pushAbs A') := by
              unfold Hole.UniqueAbsIn
              have habs_eq : h_abs_k.absId? = some A'.absId := by
                simp [h_abs_k, Hole.absId?_eq_root_absId?, Hole.root_append, Hole.root, HoleRoot.absId?, A']
              rw [habs_eq]
              exact State.uniqueAbsAt_pushAbs_self hfreshAbs'₃
            have hrel_sym : StateRel (Ω'₃.pushAbs A') (Ω'₃.pushAbs A) :=
              StateRel.toSymbolic hlook_abs_k rfl hfresh_σ'_push hupd_abs_k
                (by simp [Val.sizeof, Ty.sizeof]) rfl huniq_abs_k
            exact ⟨Ω'_l, Or.inr ⟨h_v, σ', σ₀', σ₁', τ₀, τ₁, hlook_l_v, hfresh₀', hfresh₁', hne', hupd_l, huniq_v⟩,
              StateRel.trans hrel_reb hrel_sym⟩
      · have hdisj' : h_loan.Disjoint h := hdisj.symm
        have hlook_l : Ω_l.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
          rw [← State.lookup_of_update_disjoint hdisj' hupd, hlook_₁]
        obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))
        obtain ⟨Ω_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj' hupd hupd_l
        rw [hupd_₁] at hc₁; injection hc₁ with heq; subst heq
        have hlook'_loan : Ω'_l.lookup h_loan = some (.loanShr ℓ₀ v) := by
          rw [State.lookup_of_update_disjoint hdisj hupd_l, hlook]
        have hfreshLoan' : Ω'_l.FreshLoan ℓ₁ :=
          State.FreshLoan.of_update hfreshLoan hupd_l (by simp [Val.containsLoan])
        have hfreshSplits' : ∀ p ∈ splits, Ω'_l.FreshLoan p.2 := fun p hp =>
          State.FreshLoan.of_update (hfreshSplits p hp) hupd_l (by simp [Val.containsLoan])
        have hfreshAbs' : Ω'_l.FreshAbsId absId :=
          State.freshAbsId_of_update hfreshAbs hupd_l
        have hpart' : SharedReborrowVal Ω'_l v v_keep v_fresh splits :=
          hpart.mono_update hupd_l (by
            intro σ'' hc
            have hnot₀ : σ'' ≠ σ₀ := by
              rintro rfl
              have hcon := hfresh₀_₁.containsSym_false_of_lookup hlook_loan_1
              simp [Val.containsSym, hc] at hcon
            have hnot₁ : σ'' ≠ σ₁ := by
              rintro rfl
              have hcon := hfresh₁_₁.containsSym_false_of_lookup hlook_loan_1
              simp [Val.containsSym, hc] at hcon
            simp [Val.containsSym, beq_eq_false_iff_ne.mpr hnot₀, beq_eq_false_iff_ne.mpr hnot₁])
        have huniq'_loan : h_loan.UniqueAbsIn Ω'_l := huniq.of_update hupd_l
        have huniq_l : h.UniqueAbsIn Ω_l := (Hole.uniqueAbsIn_iff_of_update hupd).mpr huniq_₁
        have huniqInner' : ∀ Ω'_c, Ω'_l.update h_loan (.lit .unit) = some Ω'_c →
            ∀ ℓ' ∈ v.allLoansShr, ¬ Ω'_c.containsLoanShr ℓ' ∧ ¬ Ω'_c.containsLoanMut ℓ' ∧ ¬ Ω'_c.containsBorrowMut ℓ' := by
          intro Ω'_c hupd_c' ℓ' hmem
          obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
          obtain ⟨Ω_m, hc1, hc2⟩ := State.update_comm_of_disjoint hdisj hupd_l hupd_c
          rw [hupd_c'] at hc1; injection hc1 with e; subst e
          have hno := huniqInner Ω_c hupd_c ℓ' hmem
          refine ⟨State.not_containsLoanShr_of_update_any hc2 hno.1 (by simp [Val.containsLoanShr]),
                  State.not_containsLoanMut_of_update_any hc2 hno.2.1 (by simp [Val.containsLoanMut]),
                  State.not_containsBorrowMut_of_update_any hc2 hno.2.2 (by simp [Val.containsBorrowMut])⟩
        exact ⟨Ω'_l,
          Or.inr ⟨h, σ, σ₀, σ₁, τ₀, τ₁, hlook_l, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l⟩,
          StateRel.reborrowSharedLoan hlook'_loan hpart' hfreshLoan' hfreshAbs' hc₂ hnoLoanShr' hrew' hnoMut' hnodupInner huniqInner' huniq'_loan hfreshSplits' hneSplits hnodupSplits hrewSplits'⟩

end LeanDev.LLBCSharp
