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

private theorem Val.containsSym_true_of_lookup_sym {v : Val} {vh : ValHole} {σ : SymId} {τ : Ty}
    (hlook : v.lookup vh = some (.sym σ τ)) : v.containsSym σ = Bool.true := by
  induction v generalizing vh with
  | sym s _ =>
    obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_sym s _) hlook
    cases heq; simp [Val.containsSym]
  | lit l => obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_lit l) hlook; cases heq
  | bot _ => obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic Val.isAtomic_bot hlook; cases heq
  | loanMut ℓ _ => obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_loanMut ℓ) hlook; cases heq
  | borrowShr ℓ => obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ) hlook; cases heq
  | borrowRes ℓ => obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowRes ℓ) hlook; cases heq
  | ignored _ => obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_ignored _) hlook; cases heq
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup, Option.bind] at hlook <;> try contradiction
      · simp [Val.containsSym, iha hlook]
      · simp [Val.containsSym, ihb hlook]
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup, Option.bind] at hlook <;> try contradiction
      exact ih hlook

private theorem bindValSymsEnv_lookup?_symVar_of_containsSym_false
    {v : Val} (hv : HLLC.Val) (ρ : HLLCEnv) {s : SymId}
    (hno : v.containsSym s = Bool.false) :
    (bindValSymsEnv v hv ρ).lookup? (symVar s) = ρ.lookup? (symVar s) := by
  induction v generalizing hv ρ with
  | sym σ _ =>
    have hne : symVar s ≠ symVar σ := mt symVar_inj.mp (fun he => by simp [Val.containsSym, he] at hno)
    simp [bindValSymsEnv, hne]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsSym, Bool.or_eq_false_iff] at hno
    cases hv <;> exact (ih₁ _ _ hno.2).trans (ih₀ _ _ hno.1)
  | left v _ ih | right v _ ih => cases hv <;> exact ih _ ρ hno
  | borrowMut _ v ih | loanShr _ v ih => exact ih hv ρ hno
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl

private theorem bindValSymsEnv_lookup?_congr_at (v : Val) (hv : HLLC.Val) {ρ₁ ρ₂ : HLLCEnv} {y : Var}
    (heq : ρ₁.lookup? y = ρ₂.lookup? y) :
    (bindValSymsEnv v hv ρ₁).lookup? y = (bindValSymsEnv v hv ρ₂).lookup? y := by
  induction v generalizing hv ρ₁ ρ₂ with
  | sym σ _ =>
    by_cases hy : y = symVar σ
    · subst hy; simp [bindValSymsEnv]
    · simp [bindValSymsEnv, hy, heq]
  | pair _ _ ih₀ ih₁ => cases hv <;> exact ih₁ _ (ih₀ _ heq)
  | left _ _ ih | right _ _ ih => cases hv <;> exact ih _ heq
  | borrowMut _ _ ih | loanShr _ _ ih => exact ih hv heq
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => exact heq

private theorem bindValSymsEnv_expandPair
    {u u' : Val} {vh : ValHole} {σ σ₀ σ₁ s : SymId} {τ₀ τ₁ : Ty}
    {hv hv₀ hv₁ : HLLC.Val} {ρ : HLLCEnv}
    (hlook : u.lookup vh = some (.sym σ (.pair τ₀ τ₁)))
    (hupd : u.update vh (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some u')
    (hcnt : u.countSym σ ≤ 1)
    (hno₀ : u.containsSym σ₀ = Bool.false)
    (hno₁ : u.containsSym σ₁ = Bool.false)
    (hlook_σ : (bindValSymsEnv u hv ρ).lookup? (symVar σ) = some (.pair hv₀ hv₁))
    (hne_s : s ≠ σ) :
    (bindValSymsEnv u' hv ρ).lookup? (symVar s) =
      (((bindValSymsEnv u hv ρ).set (symVar σ₀) hv₀).set (symVar σ₁) hv₁).lookup? (symVar s) := by
  induction u generalizing vh u' hv ρ with
  | sym σ_u τ_u =>
    obtain ⟨rfl, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_sym σ_u τ_u) hlook
    cases heq
    simp only [Val.update, Option.some.injEq] at hupd; subst hupd
    simp only [bindValSymsEnv, HLLCEnv.lookup?_set_self, Option.some.injEq] at hlook_σ
    subst hlook_σ
    by_cases hs₁ : s = σ₁
    · subst hs₁; simp [bindValSymsEnv]
    · by_cases hs₀ : s = σ₀
      · subst hs₀; simp [bindValSymsEnv, mt symVar_inj.mp hs₁]
      · simp [bindValSymsEnv, mt symVar_inj.mp hs₁, mt symVar_inj.mp hs₀, mt symVar_inj.mp hne_s]
  | lit l => obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_lit l) hlook; cases heq
  | bot _ => obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic Val.isAtomic_bot hlook; cases heq
  | loanMut ℓ _ => obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_loanMut ℓ) hlook; cases heq
  | borrowShr ℓ => obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ) hlook; cases heq
  | borrowRes ℓ => obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowRes ℓ) hlook; cases heq
  | ignored _ => obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_ignored _) hlook; cases heq
  | pair u₀ u₁ ih₀ ih₁ =>
    have ⟨ha, hb, hpair_u, hpair_u'⟩ : ∃ ha hb,
        bindValSymsEnv (.pair u₀ u₁) hv ρ = bindValSymsEnv u₁ hb (bindValSymsEnv u₀ ha ρ) ∧
        ∀ x y, x.ty = u₀.ty → y.ty = u₁.ty →
          bindValSymsEnv (.pair x y) hv ρ = bindValSymsEnv y hb (bindValSymsEnv x ha ρ) := by
      cases hv <;> exact ⟨_, _, rfl, fun _ _ hx hy => by simp [bindValSymsEnv, hx, hy]⟩
    simp only [Val.containsSym, Bool.or_eq_false_iff] at hno₀ hno₁
    simp only [Val.countSym] at hcnt
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup, Option.bind] at hlook <;> try contradiction
      · rw [Val.update_prepend] at hupd; rcases Option.map_eq_some_iff.mp hupd with ⟨u₀', hup, rfl⟩
        have hty₀ : u₀'.ty = u₀.ty := Val.update_ty_eq hlook hup rfl
        have hu₀_pos : 1 ≤ u₀.countSym σ := Val.containsSym_iff_countSym_pos.mp (Val.containsSym_true_of_lookup_sym hlook)
        have hu₁_no : u₁.containsSym σ = Bool.false := by
          cases hc : u₁.containsSym σ with
          | false => rfl
          | true => have hp := Val.containsSym_iff_countSym_pos.mp hc; omega
        have hlook_σ₀ : (bindValSymsEnv u₀ ha ρ).lookup? (symVar σ) = some (.pair hv₀ hv₁) := by
          rwa [hpair_u, bindValSymsEnv_lookup?_symVar_of_containsSym_false hb _ hu₁_no] at hlook_σ
        have hih := ih₀ hlook hup (by omega) hno₀.1 hno₁.1 hlook_σ₀
        rw [hpair_u' u₀' u₁ hty₀ rfl]
        by_cases hs₁ : s = σ₁
        · subst hs₁
          rw [bindValSymsEnv_lookup?_symVar_of_containsSym_false hb _ hno₁.2, hih]; simp
        · by_cases hs₀ : s = σ₀
          · subst hs₀
            rw [bindValSymsEnv_lookup?_symVar_of_containsSym_false hb _ hno₀.2, hih]
            simp [mt symVar_inj.mp hs₁]
          · simp only [HLLCEnv.lookup?_set_ne (mt symVar_inj.mp hs₁),
              HLLCEnv.lookup?_set_ne (mt symVar_inj.mp hs₀), hpair_u]
            refine bindValSymsEnv_lookup?_congr_at u₁ hb ?_
            simpa [mt symVar_inj.mp hs₁, mt symVar_inj.mp hs₀] using hih
      · rw [Val.update_prepend] at hupd; rcases Option.map_eq_some_iff.mp hupd with ⟨u₁', hup, rfl⟩
        have hty₁ : u₁'.ty = u₁.ty := Val.update_ty_eq hlook hup rfl
        rw [hpair_u] at hlook_σ ⊢
        rw [hpair_u' u₀ u₁' rfl hty₁]
        exact ih₁ hlook hup (by omega) hno₀.2 hno₁.2 hlook_σ
  | left u₀ τ ih =>
    have ⟨ha, hl_u, hl_u'⟩ : ∃ ha, bindValSymsEnv (.left u₀ τ) hv ρ = bindValSymsEnv u₀ ha ρ ∧
        ∀ x, x.ty = u₀.ty → bindValSymsEnv (.left x τ) hv ρ = bindValSymsEnv x ha ρ := by
      cases hv <;> exact ⟨_, rfl, fun _ hx => by simp [bindValSymsEnv, hx]⟩
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; cases δ₀ <;> simp only [Val.lookup, Option.bind] at hlook <;> try contradiction
      rw [Val.update_prepend] at hupd; rcases Option.map_eq_some_iff.mp hupd with ⟨u₀', hup, rfl⟩
      rw [hl_u] at hlook_σ ⊢; rw [hl_u' u₀' (Val.update_ty_eq hlook hup rfl)]
      exact ih hlook hup hcnt hno₀ hno₁ hlook_σ
  | right u₀ τ ih =>
    have ⟨ha, hl_u, hl_u'⟩ : ∃ ha, bindValSymsEnv (.right u₀ τ) hv ρ = bindValSymsEnv u₀ ha ρ ∧
        ∀ x, x.ty = u₀.ty → bindValSymsEnv (.right x τ) hv ρ = bindValSymsEnv x ha ρ := by
      cases hv <;> exact ⟨_, rfl, fun _ hx => by simp [bindValSymsEnv, hx]⟩
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; cases δ₀ <;> simp only [Val.lookup, Option.bind] at hlook <;> try contradiction
      rw [Val.update_prepend] at hupd; rcases Option.map_eq_some_iff.mp hupd with ⟨u₀', hup, rfl⟩
      rw [hl_u] at hlook_σ ⊢; rw [hl_u' u₀' (Val.update_ty_eq hlook hup rfl)]
      exact ih hlook hup hcnt hno₀ hno₁ hlook_σ
  | borrowMut _ u₀ ih | loanShr _ u₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; cases δ₀ <;> simp only [Val.lookup, Option.bind] at hlook <;> try contradiction
      rw [Val.update_prepend] at hupd; rcases Option.map_eq_some_iff.mp hupd with ⟨u₀', hup, rfl⟩
      simp only [bindValSymsEnv]; exact ih hlook hup hcnt hno₀ hno₁ hlook_σ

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
      (∀ {ρ₀ ρ : HLLCEnv} {hv_v w_sub : HLLC.Val},
        EvalVal Ω ρ₀ v (some hv_v) →
        (bindValSymsEnv v_f hv_v ρ).lookup? (symVar σ) = some w_sub →
        ρ₀.lookup? (symVar σ') = some w_sub) ∧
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
      refine Or.inr ⟨.here, .here, σ', rfl, rfl, ?_, fun σ₀' σ₁' => ?_⟩
      · intro ρ₀ ρ hv_v w_sub hev hlk
        generalize hout : (some hv_v : Option HLLC.Val) = out at hev
        cases hev; simp only [bindValSymsEnv, HLLCEnv.lookup?_set_self, Option.some.injEq] at hlk
        subst hlk; exact hout.symm
      · refine ⟨.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁), .pair (.sym σ₀' τ₀) (.sym σ₁' τ₁), rfl, rfl, ?_, rfl⟩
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
      rcases ih hlook_f hv_upd hno_f₀ hno_f₁ with hinner' | ⟨vh_v, vh_k, σ', hlook_v, hlook_k, hev_lk, hupd_all⟩
      · exact Or.inl (.left τ hinner')
      · refine Or.inr ⟨Hole.ValHole.prepend .left vh_v, Hole.ValHole.prepend .left vh_k, σ', ?_, ?_, ?_, fun σ₀' σ₁' => ?_⟩
        · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_v
        · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_k
        · intro ρ₀ ρ hv_v w_sub hev hlk
          generalize hout : (some hv_v : Option HLLC.Val) = out at hev
          cases hev with | @left _ _ hv? hev_in =>
          cases hv? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
          subst hout; exact hev_lk hev_in hlk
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
      rcases ih hlook_f hv_upd hno_f₀ hno_f₁ with hinner' | ⟨vh_v, vh_k, σ', hlook_v, hlook_k, hev_lk, hupd_all⟩
      · exact Or.inl (.right τ hinner')
      · refine Or.inr ⟨Hole.ValHole.prepend .right vh_v, Hole.ValHole.prepend .right vh_k, σ', ?_, ?_, ?_, fun σ₀' σ₁' => ?_⟩
        · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_v
        · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_k
        · intro ρ₀ ρ hv_v w_sub hev hlk
          generalize hout : (some hv_v : Option HLLC.Val) = out at hev
          cases hev with | @right _ _ hv? hev_in =>
          cases hv? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
          subst hout; exact hev_lk hev_in hlk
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
        rcases iha hlook_f hv_upd hno_f₀.1 hno_f₁.1 with ha' | ⟨vh_v, vh_k, σ', hlook_v, hlook_k, hev_lk, hupd_all⟩
        · exact Or.inl (.pair ha' hb hdisj')
        · refine Or.inr ⟨Hole.ValHole.prepend .fst vh_v, Hole.ValHole.prepend .fst vh_k, σ', ?_, ?_, ?_, fun σ₀' σ₁' => ?_⟩
          · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_v
          · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_k
          · intro ρ₀ ρ hv_v w_sub hev hlk
            generalize hout : (some hv_v : Option HLLC.Val) = out at hev
            cases hev with | @pair _ _ hv₀? hv₁? heva hevb =>
            cases hv₀? <;> cases hv₁? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
            subst hout
            have hb_no : b_f.containsSym σ = Bool.false := by
              have h_or := hdisj σ
              rw [Val.containsSym_true_of_lookup_sym hlook_f] at h_or
              rcases h_or with hbad | hok; · cases hbad
              · exact hok
            simp only [bindValSymsEnv] at hlk
            rw [bindValSymsEnv_lookup?_symVar_of_containsSym_false _ _ hb_no] at hlk
            exact hev_lk heva hlk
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
        rcases ihb hlook_f hv_upd hno_f₀.2 hno_f₁.2 with hb' | ⟨vh_v, vh_k, σ', hlook_v, hlook_k, hev_lk, hupd_all⟩
        · exact Or.inl (.pair ha hb' hdisj')
        · refine Or.inr ⟨Hole.ValHole.prepend .snd vh_v, Hole.ValHole.prepend .snd vh_k, σ', ?_, ?_, ?_, fun σ₀' σ₁' => ?_⟩
          · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_v
          · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_k
          · intro ρ₀ ρ hv_v w_sub hev hlk
            generalize hout : (some hv_v : Option HLLC.Val) = out at hev
            cases hev with | @pair _ _ hv₀? hv₁? heva hevb =>
            cases hv₀? <;> cases hv₁? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
            subst hout; exact hev_lk hevb hlk
          · obtain ⟨b', b'_k, hupd_b, hupd_b_k, hpart_b, hall_b⟩ := hupd_all σ₀' σ₁'
            refine ⟨.pair a b', .pair a_k b'_k, ?_, ?_, .pair ha hpart_b hdisj', ?_⟩
            · rw [Val.update_prepend]; simp [hupd_b]
            · rw [Val.update_prepend]; simp [hupd_b_k]
            · simp [Val.allLoansShr, hall_b]
  | @loanShr_keep ℓ v_inner v_k_in v_f_in splits_in hinner ih =>
    rcases ih hlook_f hupd_f hno_f₀ hno_f₁ with hinner' | ⟨vh_v, vh_k, σ', hlook_v, hlook_k, hev_lk, hupd_all⟩
    · exact Or.inl (.loanShr_keep hinner')
    · refine Or.inr ⟨Hole.ValHole.prepend .loanShr vh_v, Hole.ValHole.prepend .loanShr vh_k, σ', ?_, ?_, ?_, fun σ₀' σ₁' => ?_⟩
      · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_v
      · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_k
      · intro ρ₀ ρ hv_v w_sub hev hlk
        cases hev with | loanShr _ hev_in => exact hev_lk hev_in hlk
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
      rcases ih hlook_f hv_upd hno_f₀ hno_f₁ with hinner' | ⟨vh_v, vh_k, σ', hlook_v, hlook_k, hev_lk, hupd_all⟩
      · exact Or.inl (.loanShr_fresh hinner')
      · refine Or.inr ⟨Hole.ValHole.prepend .loanShr vh_v, vh_k, σ', ?_, hlook_k, ?_, fun σ₀' σ₁' => ?_⟩
        · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_v
        · intro ρ₀ ρ hv_v w_sub hev hlk
          cases hev with | loanShr _ hev_in => exact hev_lk hev_in hlk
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
      rcases ih hlook_f hv_upd hno_f₀ hno_f₁ with hinner' | ⟨vh_v, vh_k, σ', hlook_v, hlook_k, hev_lk, hupd_all⟩
      · exact Or.inl (.loanShr_split_keep hinner')
      · refine Or.inr ⟨Hole.ValHole.prepend .loanShr vh_v, Hole.ValHole.prepend .loanShr vh_k, σ', ?_, ?_, ?_, fun σ₀' σ₁' => ?_⟩
        · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_v
        · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_k
        · intro ρ₀ ρ hv_v w_sub hev hlk
          cases hev with | loanShr _ hev_in => exact hev_lk hev_in hlk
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
      rcases ih hlook_f hv_upd hno_f₀ hno_f₁ with hinner' | ⟨vh_v, vh_k, σ', hlook_v, hlook_k, hev_lk, hupd_all⟩
      · exact Or.inl (.loanShr_split_fresh hinner')
      · refine Or.inr ⟨Hole.ValHole.prepend .loanShr vh_v, Hole.ValHole.prepend .loanShr vh_k, σ', ?_, ?_, ?_, fun σ₀' σ₁' => ?_⟩
        · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_v
        · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_k
        · intro ρ₀ ρ hv_v w_sub hev hlk
          cases hev with | loanShr _ hev_in => exact hev_lk hev_in hlk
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

private theorem EvalHoleOrVal.of_evalVal_some_intro {Ω : State} {ρ : HLLCEnv} (h : Hole) {v : Val} {hv : HLLC.Val}
    (hev : EvalVal Ω ρ v (some hv)) : EvalHoleOrVal Ω ρ h v (some hv) := by
  cases hh : holeToExprStateHLLC Ω h with
  | some _ => exact .someHole hh (EvalValWithPrev.of_evalVal_some hev _)
  | none => exact .noneHole hh (EvalValDefault.of_evalVal_some hev)

private theorem EvalVal.of_val_update {Ω : State} {ρ : HLLCEnv} {v u w v' : Val} {vh : ValHole}
    {out : Option HLLC.Val}
    (hlook : v.lookup vh = some u) (hupd : v.update vh w = some v')
    (hw : ∀ out_u, EvalVal Ω ρ u out_u → EvalVal Ω ρ w out_u)
    (hev : EvalVal Ω ρ v out) : EvalVal Ω ρ v' out := by
  induction vh generalizing u w v' out with
  | here =>
    simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd
    subst hlook; subst hupd; exact hw out hev
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> simp only [Val.update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hm; cases hlook; rw [hm] at hupd
      exact ih hm hupd (fun _ hp => by cases hp with | pair ha hb => exact .pair (hw _ ha) hb) hev
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hm; cases hlook; rw [hm] at hupd
      exact ih hm hupd (fun _ hp => by cases hp with | pair ha hb => exact .pair ha (hw _ hb)) hev
    · split at hlook <;> try contradiction
      rename_i v₀ τ hm; cases hlook; rw [hm] at hupd
      exact ih hm hupd (fun _ hp => by cases hp with | left _ ha => exact .left τ (hw _ ha)) hev
    · split at hlook <;> try contradiction
      rename_i v₀ τ hm; cases hlook; rw [hm] at hupd
      exact ih hm hupd (fun _ hp => by cases hp with | right _ ha => exact .right τ (hw _ ha)) hev
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hm; cases hlook; rw [hm] at hupd
      exact ih hm hupd (fun _ hp => by cases hp with | borrowMut _ ha => exact .borrowMut ℓ (hw _ ha)) hev
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hm; cases hlook; rw [hm] at hupd
      exact ih hm hupd (fun _ hp => by cases hp with | loanShr _ ha => exact .loanShr ℓ (hw _ ha)) hev

private theorem EvalVal.of_expandPair_step
    {S_l : EnvState} {Ω'_l : State} {h_loan h_exp : Hole} {ℓ₀ : Loan} {v : Val}
    {σ' σ₀' σ₁' : SymId} {τ₀ τ₁ : Ty} {hv_v hv₀ hv₁ : HLLC.Val}
    (hS_l : S_l.WF)
    (hlook_loan : S_l.Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hev_v : EvalVal S_l.Ω S_l.ρ v (some hv_v))
    (hlook_h : S_l.Ω.lookup h_exp = some (.sym σ' (.pair τ₀ τ₁)))
    (hlook_ρ : S_l.ρ.lookup? (symVar σ') = some (.pair hv₀ hv₁))
    (hfresh₀ : S_l.Ω.FreshSym σ₀') (hfresh₁ : S_l.Ω.FreshSym σ₁') (hne : σ₀' ≠ σ₁')
    (hupd_h : S_l.Ω.update h_exp (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁)) = some Ω'_l)
    (huniq_h : h_exp.UniqueAbsIn S_l.Ω) :
    EvalVal Ω'_l ((S_l.ρ.set (symVar σ₀') hv₀).set (symVar σ₁') hv₁) v (some hv_v) ∧
    (∀ {vh_v : ValHole} {v' : Val},
      v.lookup vh_v = some (.sym σ' (.pair τ₀ τ₁)) →
      v.update vh_v (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁)) = some v' →
      EvalVal Ω'_l ((S_l.ρ.set (symVar σ₀') hv₀).set (symVar σ₁') hv₁) v' (some hv_v)) := by
  let ρ'_l := (S_l.ρ.set (symVar σ₀') hv₀).set (symVar σ₁') hv₁
  have hstep_l : IsZeroOrOneExpandPairEnv S_l (S_l.stepTo Ω'_l ρ'_l) :=
    Or.inr ⟨Ω'_l, h_exp, σ', σ₀', σ₁', τ₀, τ₁, hv₀, hv₁, hlook_h, hlook_ρ,
      hfresh₀, hfresh₁, hne, hupd_h, huniq_h, rfl⟩
  have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hstep_l.toReorgEnv
  have hsym : ∀ s, ¬ S_l.Ω.FreshSym s → ρ'_l.lookup? (symVar s) = S_l.ρ.lookup? (symVar s) := fun s hnot => by
    have hne₁ : symVar s ≠ symVar σ₁' := mt symVar_inj.mp fun he => hnot (he ▸ hfresh₁)
    have hne₀ : symVar s ≠ symVar σ₀' := mt symVar_inj.mp fun he => hnot (he ▸ hfresh₀)
    simp [ρ'_l, hne₁, hne₀]
  have hl₀ : ρ'_l.lookup? (symVar σ₀') = some hv₀ := by simp [ρ'_l, mt symVar_inj.mp hne]
  have hl₁ : ρ'_l.lookup? (symVar σ₁') = some hv₁ := by simp [ρ'_l]
  have hshr := SharedLoansEvalPreserved.of_hole_update_sub (ρ₂ := ρ'_l) hS_l hS'_l.uniqueLoanShr
    hlook_h hupd_h huniq_h hsym
    (fun _ _ _ hfu => by simp [Val.findSharedLoan?] at hfu)
    (.inr fun hv_u hev_u _ => by
      cases hev_u.det (by simpa [hlook_ρ] using EvalVal.sym (Ω := S_l.Ω) (ρ := S_l.ρ) σ' (.pair τ₀ τ₁))
      exact .pair (by simpa [hl₀] using EvalVal.sym (Ω := Ω'_l) (ρ := ρ'_l) σ₀' τ₀)
        (by simpa [hl₁] using EvalVal.sym (Ω := Ω'_l) (ρ := ρ'_l) σ₁' τ₁))
  have hev_framed : EvalVal Ω'_l ρ'_l v (some hv_v) :=
    hev_v.frame (S₂ := S_l.stepTo Ω'_l ρ'_l)
      (fun s hs => hsym s fun hf => by
        have hc := hf.containsSym_false_of_lookup hlook_loan
        simp [Val.containsSym, hs] at hc)
      (fun ℓ hb => containsBorrowShrRes_of_lookup hlook_loan (by simpa [Val.containsBorrowShrRes] using hb))
      hshr
  refine ⟨hev_framed, fun hlook_vh hupd_vh => ?_⟩
  have hnot_fr : ¬ S_l.Ω.FreshSym σ' := fun hf => by
    have hc := hf.containsSym_false_of_lookup hlook_h
    simp [Val.containsSym] at hc
  have hlk_σ' : ρ'_l.lookup? (symVar σ') = some (.pair hv₀ hv₁) := (hsym σ' hnot_fr).trans hlook_ρ
  refine EvalVal.of_val_update hlook_vh hupd_vh (fun out_u hu => ?_) hev_framed
  cases hu
  rw [hlk_σ']
  exact .pair (by simpa [hl₀] using EvalVal.sym (Ω := Ω'_l) (ρ := ρ'_l) σ₀' τ₀)
    (by simpa [hl₁] using EvalVal.sym (Ω := Ω'_l) (ρ := ρ'_l) σ₁' τ₁)

private theorem closureEquiv_of_lookup?_eq {ρ₀ ρ₁ : HLLCEnv} {x : Var} {f₀ f₁ : HLLC.Val}
    (heq : ρ₀.lookup? x = ρ₁.lookup? x) (h₀ : ρ₀.lookup? x = some f₀) (h₁ : ρ₁.lookup? x = some f₁) :
    ClosureEquiv f₀ f₁ := by
  rw [heq, h₁] at h₀; injection h₀ with e; subst e; exact .refl _

private theorem lookup?_backVar_bind_set_eq (v₁ : Val) (hv₁ : HLLC.Val) (ρ₁ : HLLCEnv)
    (v₂ : Val) (hv₂ : HLLC.Val) (ρ₂ : HLLCEnv) (absId a : AbsId) (f_back : HLLC.Val)
    (hρ : ρ₁.lookup? (backVar a) = ρ₂.lookup? (backVar a)) :
    ((bindValSymsEnv v₁ hv₁ ρ₁).set (backVar absId) f_back).lookup? (backVar a) =
      ((bindValSymsEnv v₂ hv₂ ρ₂).set (backVar absId) f_back).lookup? (backVar a) := by
  by_cases ha : a = absId
  · subst ha; simp
  · simp [mt backVar_inj.mp ha, HLLCEnv.lookup?_bindValSymsEnv_backVar, hρ]

theorem expandPair_comm_reborrowSharedBorrow
    {S_l S'_r : EnvState} {Ω₁ Ω₂ Ω_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
    {splits : List (Loan × Loan)}
    {absId : AbsId} {regions : List RegionVar} {hv? : Option HLLC.Val}
    (hS_l : S_l.WF)
    (hlook : S_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
    (hfreshLoan : S_l.FreshLoan ℓ₁)
    (hfreshAbs : S_l.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ splits, S_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hstep : IsZeroOrOneExpandPairEnv
      (S_l.stepTo
        (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] })
        ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set
          (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit)))))
      S'_r) :
    ∃ S'_l, IsZeroOrOneExpandPairEnv S_l S'_l ∧ StateRelEnv S'_l S'_r := by
  let A : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }
  let f_back : HLLC.Val := .lam (tmpVar 0) (.val (.lit .unit))
  have hΩ_l : S_l.Ω.WF := hS_l.wf_Ω
  have hrel_orig : StateRelEnv S_l
      (S_l.stepTo (Ω_r.pushAbs A) ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set (backVar absId) f_back)) :=
    StateRelEnv.reborrowSharedBorrow hlook hpart hfreshLoan hfreshAbs hupd hrew heval
      hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
  rcases hstep with rfl | ⟨Ω'_r, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁,
    hlook_r, hlook_ρ, hfresh₀_r, hfresh₁_r, hne, hupd_r, huniq_r, rfl⟩
  · exact ⟨S_l, Or.inl rfl, hrel_orig⟩
  · change (Ω_r.pushAbs A).lookup h = some (.sym σ (.pair τ₀ τ₁)) at hlook_r
    change (Ω_r.pushAbs A).update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r at hupd_r
    change h.UniqueAbsIn (Ω_r.pushAbs A) at huniq_r
    change (Ω_r.pushAbs A).FreshSym σ₀ at hfresh₀_r
    change (Ω_r.pushAbs A).FreshSym σ₁ at hfresh₁_r
    have hS_mid := hrel_orig.preserves_wf hS_l
    have hstep_r : IsZeroOrOneExpandPairEnv
        (S_l.stepTo (Ω_r.pushAbs A) ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set (backVar absId) f_back))
        ((S_l.stepTo (Ω_r.pushAbs A) ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set (backVar absId) f_back)).stepTo
          Ω'_r ((((bindValSymsOptEnv v_fresh hv? S_l.ρ).set (backVar absId) f_back).set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)) :=
      Or.inr ⟨Ω'_r, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook_r, hlook_ρ, hfresh₀_r, hfresh₁_r, hne, hupd_r, huniq_r, rfl⟩
    have hS'_r := ReorgEnv.preserves_wf hS_mid hstep_r.toReorgEnv
    have hf₀ := State.findSharedLoanVal?_of_lookup_loanShr (hS_l.uniqueLoanShr ℓ₀) hlook huniq
    obtain ⟨hv_v, hev_v⟩ := hS_l.evalVal_of_findSharedLoanVal? hf₀
    cases EvalHoleOrVal.of_evalVal_some hev_v heval
    have hlook_ρ_f : (bindValSymsEnv v_fresh hv_v S_l.ρ).lookup? (symVar σ) = some (.pair hv₀ hv₁) := by
      simpa [bindValSymsOptEnv, f_back, symVar_ne_backVar σ absId] using hlook_ρ
    have hfresh_σ_r' : Ω'_r.FreshSym σ := by
      have hnot_fr : ¬ (Ω_r.pushAbs A).FreshSym σ := fun hf => by
        have hc := hf.containsSym_false_of_lookup hlook_r; simp [Val.containsSym] at hc
      have hne₀ : σ ≠ σ₀ := fun he => hnot_fr (he ▸ hfresh₀_r)
      have hne₁ : σ ≠ σ₁ := fun he => hnot_fr (he ▸ hfresh₁_r)
      exact freshSym_of_uniqueSym_update_sym hS_mid.wf_Ω.uniqueSym hlook_r hupd_r huniq_r
        (by simp [Val.containsSym, beq_eq_false_iff_ne.mpr hne₀, beq_eq_false_iff_ne.mpr hne₁])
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
            have hfresh₀_l : S_l.Ω.FreshSym σ₀ :=
              State.FreshSym.of_lookup_false_update hlook hupd
                (by
                  have hcon := hfresh₀_₁.containsSym_false_of_lookup hlook_loan_1
                  simp only [Val.containsSym] at hcon ⊢
                  rwa [← hpart.containsSym_keep_iff])
                (Hole.uniqueAbsIn_iff_countP.mp huniq) hfresh₀_₁
            have hfresh₁_l : S_l.Ω.FreshSym σ₁ :=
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
              hpart' | ⟨vh_v, vh_k, σ', hlook_v, hlook_k, hev_lk, hupd_all⟩
            · have hrel_reb : StateRelEnv S_l
                  (S_l.stepTo (Ω_r.pushAbs A') ((bindValSymsOptEnv v'_fresh (some hv_v) S_l.ρ).set (backVar absId) f_back)) :=
                StateRelEnv.reborrowSharedBorrow hlook hpart' hfreshLoan hfreshAbs hupd hrew heval
                  hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
              have hS_reb := hrel_reb.preserves_wf hS_l
              refine ⟨S_l, Or.inl rfl, hrel_reb.trans (StateRelEnv.of_wf_sym_abs hΩ'_r_eq.symm hS_reb hS'_r ?_ ?_)⟩
              · intro s hnot_s
                have hne_s : s ≠ σ := fun he => hnot_s (he ▸ (hΩ'_r_eq ▸ hfresh_σ_r'))
                have hbind := bindValSymsEnv_expandPair hlook_r hv_f_upd (sharedReborrowVal_countSym hpart σ).2.1
                  hno_f₀ hno_f₁ hlook_ρ_f hne_s
                by_cases hs₁ : s = σ₁
                · subst s; simpa [bindValSymsOptEnv, f_back, symVar_ne_backVar σ₁ absId] using hbind
                · by_cases hs₀ : s = σ₀
                  · subst s; simpa [bindValSymsOptEnv, f_back, symVar_ne_backVar σ₀ absId, mt symVar_inj.mp hs₁] using hbind
                  · simpa [bindValSymsOptEnv, f_back, symVar_ne_backVar s absId, mt symVar_inj.mp hs₁, mt symVar_inj.mp hs₀] using hbind
              · intro B _ f₀ f₁ h₀ h₁
                refine closureEquiv_of_lookup?_eq ?_ h₀ h₁
                simpa [bindValSymsOptEnv, (symVar_ne_backVar σ₁ B.absId).symm, (symVar_ne_backVar σ₀ B.absId).symm] using
                  lookup?_backVar_bind_set_eq v'_fresh hv_v S_l.ρ v_fresh hv_v S_l.ρ absId B.absId f_back rfl
            · let b_sym : Nat := max (max (S_l.Ω.pushAbs A').maxSym Ω'_r.maxSym) σ'
              let σ₀' : SymId := b_sym + 1
              let σ₁' : SymId := b_sym + 2
              have hgt₀' : σ' < σ₀' := Nat.lt_succ_of_le (Nat.le_max_right _ _)
              have hgt₁' : σ₀' < σ₁' := Nat.lt_succ_self (b_sym + 1)
              have hfresh₀'_pa : (S_l.Ω.pushAbs A').FreshSym σ₀' := State.freshSym_of_maxSym_lt (by dsimp [σ₀', b_sym]; omega)
              have hfresh₁'_pa : (S_l.Ω.pushAbs A').FreshSym σ₁' := State.freshSym_of_maxSym_lt (by dsimp [σ₁', b_sym]; omega)
              have hfresh₀'_r' : Ω'_r.FreshSym σ₀' := State.freshSym_of_maxSym_lt (by dsimp [σ₀', b_sym]; omega)
              have hfresh₁'_r' : Ω'_r.FreshSym σ₁' := State.freshSym_of_maxSym_lt (by dsimp [σ₁', b_sym]; omega)
              have hfresh₀' : S_l.Ω.FreshSym σ₀' := State.FreshSym.of_pushAbs hfresh₀'_pa
              have hfresh₁' : S_l.Ω.FreshSym σ₁' := State.FreshSym.of_pushAbs hfresh₁'_pa
              have hne' : σ₀' ≠ σ₁' := Nat.ne_of_lt hgt₁'
              obtain ⟨v', v'_keep, hupd_v, hupd_k, hpart', hall_eq⟩ := hupd_all σ₀' σ₁'
              let h_v := h_loan.append (Hole.ValHole.prepend .loanShr vh_v)
              let h_k := h_loan.append (Hole.ValHole.prepend .loanShr vh_k)
              have hw_l_upd : (Val.loanShr ℓ₀ v).update (Hole.ValHole.prepend .loanShr vh_v) (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁)) =
                  some (.loanShr ℓ₀ v') := by
                rw [Val.update_prepend]; simp [hupd_v]
              have hlook_l_v : S_l.Ω.lookup h_v = some (.sym σ' (.pair τ₀ τ₁)) := by
                rw [State.lookup_append hlook, Val.lookup_prepend]; simp [Val.lookup, hlook_v]
              obtain ⟨Ω'_l, hupd_l_v', _⟩ := State.update_lookup_self hlook (.loanShr ℓ₀ v')
              have hupd_l : S_l.Ω.update h_v (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁)) = some Ω'_l := by
                rw [State.update_append hlook (Hole.ValHole.prepend .loanShr vh_v) hw_l_upd, hupd_l_v']
              have huniq_v : h_v.UniqueAbsIn S_l.Ω := by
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
              let ρ'_l := (S_l.ρ.set (symVar σ₀') hv₀).set (symVar σ₁') hv₁
              let S'_l := S_l.stepTo Ω'_l ρ'_l
              have hlook_ρ_l : S_l.ρ.lookup? (symVar σ') = some (.pair hv₀ hv₁) := hev_lk hev_v hlook_ρ_f
              have hstep_l : IsZeroOrOneExpandPairEnv S_l S'_l :=
                Or.inr ⟨Ω'_l, h_v, σ', σ₀', σ₁', τ₀, τ₁, hv₀, hv₁, hlook_l_v, hlook_ρ_l, hfresh₀', hfresh₁', hne', hupd_l, huniq_v, rfl⟩
              have hS'_l : S'_l.WF := ReorgEnv.preserves_wf hS_l hstep_l.toReorgEnv
              have heval' : EvalHoleOrVal S'_l.Ω S'_l.ρ h_loan v' (some hv_v) :=
                EvalHoleOrVal.of_evalVal_some_intro h_loan
                  ((EvalVal.of_expandPair_step hS_l hlook hev_v hlook_l_v hlook_ρ_l hfresh₀' hfresh₁' hne' hupd_l huniq_v).2 hlook_v hupd_v)
              let ρ_reb := (bindValSymsOptEnv v'_fresh (some hv_v) ρ'_l).set (backVar absId) f_back
              have hrel_reb : StateRelEnv S'_l (S'_l.stepTo (Ω'_r_inner.pushAbs A') ρ_reb) := by
                dsimp only [A']; rw [← hty_k]
                exact StateRelEnv.reborrowSharedBorrow hlook'_loan hpart'' hfreshLoan' hfreshAbs' hupd'_loan hrew' heval'
                  hnodupInner' huniqInner' huniq'_loan hfreshSplits' hneSplits hnodupSplits hrewSplits'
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
              have hnot_fresh_σ' : ¬ S_l.Ω.FreshSym σ' := by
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
              have hv'f_no_0' : v'_fresh.containsSym σ₀' = Bool.false := by
                cases hc : v'_fresh.containsSym σ₀' with
                | false => rfl
                | true => exact False.elim (hfresh₀'_pa (Or.inr ⟨A', by simp [State.pushAbs, A'], by simp [A', RegionAbs.containsSym, Val.containsSym, hc]⟩))
              have hv'f_no_1' : v'_fresh.containsSym σ₁' = Bool.false := by
                cases hc : v'_fresh.containsSym σ₁' with
                | false => rfl
                | true => exact False.elim (hfresh₁'_pa (Or.inr ⟨A', by simp [State.pushAbs, A'], by simp [A', RegionAbs.containsSym, Val.containsSym, hc]⟩))
              have hl_reb₀ : ρ_reb.lookup? (symVar σ₀') = some hv₀ := by
                simp only [ρ_reb, bindValSymsOptEnv, Option.getD_some, HLLCEnv.lookup?_set_ne (symVar_ne_backVar σ₀' absId),
                  bindValSymsEnv_lookup?_symVar_of_containsSym_false hv_v ρ'_l hv'f_no_0']
                simp [ρ'_l, mt symVar_inj.mp hne']
              have hl_reb₁ : ρ_reb.lookup? (symVar σ₁') = some hv₁ := by
                simp only [ρ_reb, bindValSymsOptEnv, Option.getD_some, HLLCEnv.lookup?_set_ne (symVar_ne_backVar σ₁' absId),
                  bindValSymsEnv_lookup?_symVar_of_containsSym_false hv_v ρ'_l hv'f_no_1']
                simp [ρ'_l]
              have hev_pair : EvalVal (Ω'_r_inner.pushAbs A') ρ_reb (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁)) (some (.pair hv₀ hv₁)) :=
                .pair (by simpa [hl_reb₀] using EvalVal.sym (Ω := Ω'_r_inner.pushAbs A') (ρ := ρ_reb) σ₀' τ₀)
                      (by simpa [hl_reb₁] using EvalVal.sym (Ω := Ω'_r_inner.pushAbs A') (ρ := ρ_reb) σ₁' τ₁)
              have hrel_sym : StateRelEnv (S'_l.stepTo (Ω'_r_inner.pushAbs A') ρ_reb)
                  ((S'_l.stepTo (Ω'_r_inner.pushAbs A') ρ_reb).stepTo (Ω_r.pushAbs A') (ρ_reb.set (symVar σ') (.pair hv₀ hv₁))) :=
                StateRelEnv.toSymbolic hlook_k_push rfl hfresh_σ'_push hupd_k_push hev_pair
                  (by simp [Val.sizeof, Ty.sizeof]) rfl huniq_k_push
              have hS_sym := hrel_sym.preserves_wf (hrel_reb.preserves_wf hS'_l)
              refine ⟨S'_l, hstep_l, hrel_reb.trans (hrel_sym.trans (StateRelEnv.of_wf_sym_abs hΩ'_r_eq.symm hS_sym hS'_r ?_ ?_))⟩
              · intro s hnot_s
                have hnot_r' : ¬ Ω'_r.FreshSym s := hΩ'_r_eq ▸ hnot_s
                have hne_s : s ≠ σ := fun he => hnot_r' (he ▸ hfresh_σ_r')
                have hne_s0' : s ≠ σ₀' := fun he => hnot_r' (he ▸ hfresh₀'_r')
                have hne_s1' : s ≠ σ₁' := fun he => hnot_r' (he ▸ hfresh₁'_r')
                by_cases hs' : s = σ'
                · subst s
                  have hne_0 : σ' ≠ σ₀ := fun he => hnot_fresh_σ' (he ▸ hfresh₀_l)
                  have hne_1 : σ' ≠ σ₁ := fun he => hnot_fresh_σ' (he ▸ hfresh₁_l)
                  have hvf_no : v_fresh.containsSym σ' = Bool.false := by
                    cases hc : v_fresh.containsSym σ' with
                    | false => rfl
                    | true => exact False.elim (hnot_fresh_σ' ((sharedReborrowVal_countSym hpart σ').2.2 (Val.containsSym_iff_countSym_pos.mp hc)))
                  simp [bindValSymsOptEnv, symVar_ne_backVar σ' absId, mt symVar_inj.mp hne_1, mt symVar_inj.mp hne_0,
                    bindValSymsEnv_lookup?_symVar_of_containsSym_false hv_v S_l.ρ hvf_no, hlook_ρ_l]
                · have hcongr : (bindValSymsEnv v'_fresh hv_v ρ'_l).lookup? (symVar s) =
                      (bindValSymsEnv v'_fresh hv_v S_l.ρ).lookup? (symVar s) :=
                    bindValSymsEnv_lookup?_congr_at v'_fresh hv_v (by simp [ρ'_l, mt symVar_inj.mp hne_s1', mt symVar_inj.mp hne_s0'])
                  have hbind := hcongr.trans (bindValSymsEnv_expandPair hlook_r hv_f_upd
                    (sharedReborrowVal_countSym hpart σ).2.1 hno_f₀ hno_f₁ hlook_ρ_f hne_s)
                  by_cases hs₁ : s = σ₁
                  · subst s; simpa [ρ_reb, bindValSymsOptEnv, f_back, symVar_ne_backVar σ₁ absId, mt symVar_inj.mp hs'] using hbind
                  · by_cases hs₀ : s = σ₀
                    · subst s; simpa [ρ_reb, bindValSymsOptEnv, f_back, symVar_ne_backVar σ₀ absId, mt symVar_inj.mp hs', mt symVar_inj.mp hs₁] using hbind
                    · simpa [ρ_reb, bindValSymsOptEnv, f_back, symVar_ne_backVar s absId, mt symVar_inj.mp hs', mt symVar_inj.mp hs₁, mt symVar_inj.mp hs₀] using hbind
              · intro B _ f₀ f₁ h₀ h₁
                refine closureEquiv_of_lookup?_eq ?_ h₀ h₁
                simpa [ρ_reb, bindValSymsOptEnv, (symVar_ne_backVar σ' B.absId).symm,
                  (symVar_ne_backVar σ₁ B.absId).symm, (symVar_ne_backVar σ₀ B.absId).symm] using
                  lookup?_backVar_bind_set_eq v'_fresh hv_v ρ'_l v_fresh hv_v S_l.ρ absId B.absId f_back
                    (by simp [ρ'_l, (symVar_ne_backVar σ₁' B.absId).symm, (symVar_ne_backVar σ₀' B.absId).symm])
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
          have hlook_l_in : S_l.Ω.lookup (h_loan.append (Hole.ValHole.prepend .loanShr vh_v)) = some (.sym σ (.pair τ₀ τ₁)) := by
            rw [State.lookup_append hlook, Val.lookup_prepend]; simp [Val.lookup, hlook_v]
          obtain ⟨Ω'_l, hupd_l_v', _⟩ := State.update_lookup_self hlook (.loanShr ℓ₀ v')
          have hupd_l : S_l.Ω.update (h_loan.append (Hole.ValHole.prepend .loanShr vh_v)) (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_l := by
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
          have huniq_l : (h_loan.append (Hole.ValHole.prepend .loanShr vh_v)).UniqueAbsIn S_l.Ω := by
            have hroot_eq : (h_loan.append (Hole.ValHole.prepend .loanShr vh_v)).root = h.root := by
              rw [Hole.root_append, heq, Hole.root_append]
            have habs_eq : (h_loan.append (Hole.ValHole.prepend .loanShr vh_v)).absId? = h.absId? := by
              simp only [Hole.absId?_eq_root_absId?, hroot_eq]
            have hu := (Hole.uniqueAbsIn_iff_of_update hupd).mpr huniq_₁
            unfold Hole.UniqueAbsIn at hu ⊢; rw [habs_eq]; exact hu
          have hfresh₀_l : S_l.Ω.FreshSym σ₀ :=
            State.FreshSym.of_lookup_false_update hlook hupd
              (by
                have hcon := hfresh₀_₁.containsSym_false_of_lookup hlook_loan_1
                simp only [Val.containsSym] at hcon ⊢
                rwa [← hpart.containsSym_keep_iff])
              (Hole.uniqueAbsIn_iff_countP.mp huniq) hfresh₀_₁
          have hfresh₁_l : S_l.Ω.FreshSym σ₁ :=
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
            have hsame : Ω'_l.update h_loan (.lit .unit) = S_l.Ω.update h_loan (.lit .unit) := by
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
          have hnot_fr_σ : ¬ S_l.Ω.FreshSym σ := fun hf => by
            have hc := hf.containsSym_false_of_lookup hlook_l_in; simp [Val.containsSym] at hc
          have hvf_no_σ : v_fresh.containsSym σ = Bool.false := by
            cases hc : v_fresh.containsSym σ with
            | false => rfl
            | true => exact False.elim (hnot_fr_σ ((sharedReborrowVal_countSym hpart σ).2.2 (Val.containsSym_iff_countSym_pos.mp hc)))
          have hlook_ρ_l : S_l.ρ.lookup? (symVar σ) = some (.pair hv₀ hv₁) := by
            rwa [bindValSymsEnv_lookup?_symVar_of_containsSym_false hv_v S_l.ρ hvf_no_σ] at hlook_ρ_f
          let ρ'_l := (S_l.ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁
          let S'_l := S_l.stepTo Ω'_l ρ'_l
          have hstep_l : IsZeroOrOneExpandPairEnv S_l S'_l :=
            Or.inr ⟨Ω'_l, h_loan.append (Hole.ValHole.prepend .loanShr vh_v), σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁,
              hlook_l_in, hlook_ρ_l, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l, rfl⟩
          have hS'_l : S'_l.WF := ReorgEnv.preserves_wf hS_l hstep_l.toReorgEnv
          have heval' : EvalHoleOrVal S'_l.Ω S'_l.ρ h_loan v' (some hv_v) :=
            EvalHoleOrVal.of_evalVal_some_intro h_loan
              ((EvalVal.of_expandPair_step hS_l hlook hev_v hlook_l_in hlook_ρ_l hfresh₀_l hfresh₁_l hne hupd_l huniq_l).2 hlook_v hupd_v)
          have hrel_reb : StateRelEnv S'_l
              (S'_l.stepTo (Ω'_r_inner.pushAbs A) ((bindValSymsOptEnv v_fresh (some hv_v) ρ'_l).set (backVar absId) f_back)) := by
            dsimp only [A]; rw [← hty_k]
            exact StateRelEnv.reborrowSharedBorrow hlook'_loan hpart'' hfreshLoan' hfreshAbs' hupd'_loan hrew' heval'
              hnodupInner' huniqInner' huniq'_loan hfreshSplits' hneSplits hnodupSplits hrewSplits'
          have hno_f₀ : v_fresh.containsSym σ₀ = Bool.false := by
            cases hc : v_fresh.containsSym σ₀ with
            | false => rfl
            | true => exact False.elim (hfresh₀_r (Or.inr ⟨A, by simp [State.pushAbs, A], by simp [A, RegionAbs.containsSym, Val.containsSym, hc]⟩))
          have hno_f₁ : v_fresh.containsSym σ₁ = Bool.false := by
            cases hc : v_fresh.containsSym σ₁ with
            | false => rfl
            | true => exact False.elim (hfresh₁_r (Or.inr ⟨A, by simp [State.pushAbs, A], by simp [A, RegionAbs.containsSym, Val.containsSym, hc]⟩))
          refine ⟨S'_l, hstep_l, hrel_reb.trans (StateRelEnv.of_wf_sym_abs rfl (hrel_reb.preserves_wf hS'_l) hS'_r ?_ ?_)⟩
          · intro s _
            by_cases hs₁ : s = σ₁
            · subst s
              simp [bindValSymsOptEnv, symVar_ne_backVar σ₁ absId,
                bindValSymsEnv_lookup?_symVar_of_containsSym_false hv_v ρ'_l hno_f₁, ρ'_l]
            · by_cases hs₀ : s = σ₀
              · subst s
                simp [bindValSymsOptEnv, symVar_ne_backVar σ₀ absId, mt symVar_inj.mp hs₁,
                  bindValSymsEnv_lookup?_symVar_of_containsSym_false hv_v ρ'_l hno_f₀, ρ'_l]
              · simpa [bindValSymsOptEnv, f_back, symVar_ne_backVar s absId, mt symVar_inj.mp hs₁, mt symVar_inj.mp hs₀] using
                  bindValSymsEnv_lookup?_congr_at v_fresh hv_v (by simp [ρ'_l, mt symVar_inj.mp hs₁, mt symVar_inj.mp hs₀])
          · intro B _ f₀ f₁ h₀ h₁
            refine closureEquiv_of_lookup?_eq ?_ h₀ h₁
            simpa [bindValSymsOptEnv, (symVar_ne_backVar σ₁ B.absId).symm, (symVar_ne_backVar σ₀ B.absId).symm] using
              lookup?_backVar_bind_set_eq v_fresh hv_v ρ'_l v_fresh hv_v S_l.ρ absId B.absId f_back
                (by simp [ρ'_l, (symVar_ne_backVar σ₁ B.absId).symm, (symVar_ne_backVar σ₀ B.absId).symm])
      · have hdisj' : h_loan.Disjoint h := hdisj.symm
        have hlook_l : S_l.Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
          rw [← State.lookup_of_update_disjoint hdisj' hupd, hlook_₁]
        obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))
        obtain ⟨Ω_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj' hupd hupd_l
        rw [hupd_₁] at hc₁; injection hc₁ with heq; subst heq
        have hlook'_loan : Ω'_l.lookup h_loan = some (.loanShr ℓ₀ v) := by
          rw [State.lookup_of_update_disjoint hdisj hupd_l]; exact hlook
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
        have huniq_l : h.UniqueAbsIn S_l.Ω := (Hole.uniqueAbsIn_iff_of_update hupd).mpr huniq_₁
        have hfresh₀_l : S_l.Ω.FreshSym σ₀ :=
          State.FreshSym.of_lookup_false_update hlook hupd
            (by
              have hcon := hfresh₀_₁.containsSym_false_of_lookup hlook_loan_1
              simp only [Val.containsSym] at hcon ⊢
              rwa [← hpart.containsSym_keep_iff])
            (Hole.uniqueAbsIn_iff_countP.mp huniq) hfresh₀_₁
        have hfresh₁_l : S_l.Ω.FreshSym σ₁ :=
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
        have hnot_fr_σ : ¬ S_l.Ω.FreshSym σ := fun hf => by
          have hc := hf.containsSym_false_of_lookup hlook_l; simp [Val.containsSym] at hc
        have hvf_no_σ : v_fresh.containsSym σ = Bool.false := by
          cases hc : v_fresh.containsSym σ with
          | false => rfl
          | true => exact False.elim (hnot_fr_σ ((sharedReborrowVal_countSym hpart σ).2.2 (Val.containsSym_iff_countSym_pos.mp hc)))
        have hlook_ρ_l : S_l.ρ.lookup? (symVar σ) = some (.pair hv₀ hv₁) := by
          rwa [bindValSymsEnv_lookup?_symVar_of_containsSym_false hv_v S_l.ρ hvf_no_σ] at hlook_ρ_f
        let ρ'_l := (S_l.ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁
        let S'_l := S_l.stepTo Ω'_l ρ'_l
        have hstep_l : IsZeroOrOneExpandPairEnv S_l S'_l :=
          Or.inr ⟨Ω'_l, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook_l, hlook_ρ_l, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l, rfl⟩
        have hS'_l : S'_l.WF := ReorgEnv.preserves_wf hS_l hstep_l.toReorgEnv
        have heval' : EvalHoleOrVal S'_l.Ω S'_l.ρ h_loan v (some hv_v) :=
          EvalHoleOrVal.of_evalVal_some_intro h_loan
            (EvalVal.of_expandPair_step hS_l hlook hev_v hlook_l hlook_ρ_l hfresh₀_l hfresh₁_l hne hupd_l huniq_l).1
        have hrel_reb : StateRelEnv S'_l
            (S'_l.stepTo (Ω'_r_inner.pushAbs A) ((bindValSymsOptEnv v_fresh (some hv_v) ρ'_l).set (backVar absId) f_back)) :=
          StateRelEnv.reborrowSharedBorrow hlook'_loan hpart' hfreshLoan' hfreshAbs' hc₂ hrew' heval'
            hnodupInner huniqInner' huniq'_loan hfreshSplits' hneSplits hnodupSplits hrewSplits'
        have hno_f₀ : v_fresh.containsSym σ₀ = Bool.false := by
          cases hc : v_fresh.containsSym σ₀ with
          | false => rfl
          | true => exact False.elim (hfresh₀_r (Or.inr ⟨A, by simp [State.pushAbs, A], by simp [A, RegionAbs.containsSym, Val.containsSym, hc]⟩))
        have hno_f₁ : v_fresh.containsSym σ₁ = Bool.false := by
          cases hc : v_fresh.containsSym σ₁ with
          | false => rfl
          | true => exact False.elim (hfresh₁_r (Or.inr ⟨A, by simp [State.pushAbs, A], by simp [A, RegionAbs.containsSym, Val.containsSym, hc]⟩))
        refine ⟨S'_l, hstep_l, hrel_reb.trans (StateRelEnv.of_wf_sym_abs rfl (hrel_reb.preserves_wf hS'_l) hS'_r ?_ ?_)⟩
        · intro s _
          by_cases hs₁ : s = σ₁
          · subst s
            simp [bindValSymsOptEnv, symVar_ne_backVar σ₁ absId,
              bindValSymsEnv_lookup?_symVar_of_containsSym_false hv_v ρ'_l hno_f₁, ρ'_l]
          · by_cases hs₀ : s = σ₀
            · subst s
              simp [bindValSymsOptEnv, symVar_ne_backVar σ₀ absId, mt symVar_inj.mp hs₁,
                bindValSymsEnv_lookup?_symVar_of_containsSym_false hv_v ρ'_l hno_f₀, ρ'_l]
            · simpa [bindValSymsOptEnv, f_back, symVar_ne_backVar s absId, mt symVar_inj.mp hs₁, mt symVar_inj.mp hs₀] using
                bindValSymsEnv_lookup?_congr_at v_fresh hv_v (by simp [ρ'_l, mt symVar_inj.mp hs₁, mt symVar_inj.mp hs₀])
        · intro B _ f₀ f₁ h₀ h₁
          refine closureEquiv_of_lookup?_eq ?_ h₀ h₁
          simpa [bindValSymsOptEnv, (symVar_ne_backVar σ₁ B.absId).symm, (symVar_ne_backVar σ₀ B.absId).symm] using
            lookup?_backVar_bind_set_eq v_fresh hv_v ρ'_l v_fresh hv_v S_l.ρ absId B.absId f_back
              (by simp [ρ'_l, (symVar_ne_backVar σ₁ B.absId).symm, (symVar_ne_backVar σ₀ B.absId).symm])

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
    {S_l S'_r : EnvState} {Ω₁ Ω₂ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
    {splits : List (Loan × Loan)}
    {absId : AbsId} {regions : List RegionVar} {hv? : Option HLLC.Val}
    (hS_l : S_l.WF)
    (hlook : S_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
    (hfreshLoan : S_l.FreshLoan ℓ₁)
    (hfreshAbs : S_l.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ splits, S_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃)
    (hstep : IsZeroOrOneExpandPairEnv
      (S_l.stepTo
        (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] })
        ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set
          (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit)))))
      S'_r) :
    ∃ S'_l, IsZeroOrOneExpandPairEnv S_l S'_l ∧ StateRelEnv S'_l S'_r := by
  let A : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }
  let f_back : HLLC.Val := .lam (tmpVar 0) (.val (.lit .unit))
  have hΩ_l : S_l.Ω.WF := hS_l.wf_Ω
  have hrel_orig : StateRelEnv S_l
      (S_l.stepTo (Ω₃.pushAbs A) ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set (backVar absId) f_back)) :=
    StateRelEnv.reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval
      hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
  rcases hstep with rfl | ⟨Ω'_r, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁,
    hlook_r, hlook_ρ, hfresh₀_r, hfresh₁_r, hne, hupd_r, huniq_r, rfl⟩
  · exact ⟨S_l, Or.inl rfl, hrel_orig⟩
  · change (Ω₃.pushAbs A).lookup h = some (.sym σ (.pair τ₀ τ₁)) at hlook_r
    change (Ω₃.pushAbs A).update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r at hupd_r
    change h.UniqueAbsIn (Ω₃.pushAbs A) at huniq_r
    change (Ω₃.pushAbs A).FreshSym σ₀ at hfresh₀_r
    change (Ω₃.pushAbs A).FreshSym σ₁ at hfresh₁_r
    have hS_mid := hrel_orig.preserves_wf hS_l
    have hstep_r : IsZeroOrOneExpandPairEnv
        (S_l.stepTo (Ω₃.pushAbs A) ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set (backVar absId) f_back))
        ((S_l.stepTo (Ω₃.pushAbs A) ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set (backVar absId) f_back)).stepTo
          Ω'_r ((((bindValSymsOptEnv v_fresh hv? S_l.ρ).set (backVar absId) f_back).set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)) :=
      Or.inr ⟨Ω'_r, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook_r, hlook_ρ, hfresh₀_r, hfresh₁_r, hne, hupd_r, huniq_r, rfl⟩
    have hS'_r := ReorgEnv.preserves_wf hS_mid hstep_r.toReorgEnv
    have hf₀ := State.findSharedLoanVal?_of_lookup_loanShr (hS_l.uniqueLoanShr ℓ₀) hlook huniq
    obtain ⟨hv_v, hev_v⟩ := hS_l.evalVal_of_findSharedLoanVal? hf₀
    cases EvalHoleOrVal.of_evalVal_some hev_v heval
    have hlook_ρ_f : (bindValSymsEnv v_fresh hv_v S_l.ρ).lookup? (symVar σ) = some (.pair hv₀ hv₁) := by
      simpa [bindValSymsOptEnv, f_back, symVar_ne_backVar σ absId] using hlook_ρ
    have hfresh_σ_r' : Ω'_r.FreshSym σ := by
      have hnot_fr : ¬ (Ω₃.pushAbs A).FreshSym σ := fun hf => by
        have hc := hf.containsSym_false_of_lookup hlook_r; simp [Val.containsSym] at hc
      have hne₀ : σ ≠ σ₀ := fun he => hnot_fr (he ▸ hfresh₀_r)
      have hne₁ : σ ≠ σ₁ := fun he => hnot_fr (he ▸ hfresh₁_r)
      exact freshSym_of_uniqueSym_update_sym hS_mid.wf_Ω.uniqueSym hlook_r hupd_r huniq_r
        (by simp [Val.containsSym, beq_eq_false_iff_ne.mpr hne₀, beq_eq_false_iff_ne.mpr hne₁])
    have hno_k₀ : v_keep.containsSym σ₀ = Bool.false := by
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
    have hfresh₀_l : S_l.Ω.FreshSym σ₀ :=
      State.FreshSym.of_lookup_false_update hlook hupd
        (by simp only [Val.containsSym]; rw [← hpart.containsSym_keep_iff]; exact hno_k₀)
        (Hole.uniqueAbsIn_iff_countP.mp huniq) hfresh₀_₁_pre
    have hfresh₁_l : S_l.Ω.FreshSym σ₁ :=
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
            have hlook_l_v : S_l.Ω.lookup h_v = some (.sym σ (.pair τ₀ τ₁)) := by
              rw [State.lookup_append hlook, Val.lookup_prepend]; simp [Val.lookup, hlook_v]
            obtain ⟨Ω'_l, hupd_l_v', _⟩ := State.update_lookup_self hlook (.loanShr ℓ₀ v')
            have hupd_l : S_l.Ω.update h_v (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_l := by
              rw [State.update_append hlook (Hole.ValHole.prepend .loanShr vh_v) hw_l_upd, hupd_l_v']
            have huniq_v : h_v.UniqueAbsIn S_l.Ω := by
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
            have hnot_fr_σ : ¬ S_l.Ω.FreshSym σ := fun hf => by
              have hc := hf.containsSym_false_of_lookup hlook_l_v; simp [Val.containsSym] at hc
            have hvf_no_σ : v_fresh.containsSym σ = Bool.false := by
              cases hc : v_fresh.containsSym σ with
              | false => rfl
              | true => exact False.elim (hnot_fr_σ ((sharedReborrowVal_countSym hpart σ).2.2 (Val.containsSym_iff_countSym_pos.mp hc)))
            have hlook_ρ_l : S_l.ρ.lookup? (symVar σ) = some (.pair hv₀ hv₁) := by
              rwa [bindValSymsEnv_lookup?_symVar_of_containsSym_false hv_v S_l.ρ hvf_no_σ] at hlook_ρ_f
            let ρ'_l := (S_l.ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁
            let S'_l := S_l.stepTo Ω'_l ρ'_l
            have hstep_l : IsZeroOrOneExpandPairEnv S_l S'_l :=
              Or.inr ⟨Ω'_l, h_v, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook_l_v, hlook_ρ_l, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_v, rfl⟩
            have hS'_l : S'_l.WF := ReorgEnv.preserves_wf hS_l hstep_l.toReorgEnv
            have heval' : EvalHoleOrVal S'_l.Ω S'_l.ρ h_loan v' (some hv_v) :=
              EvalHoleOrVal.of_evalVal_some_intro h_loan
                ((EvalVal.of_expandPair_step hS_l hlook hev_v hlook_l_v hlook_ρ_l hfresh₀_l hfresh₁_l hne hupd_l huniq_v).2 hlook_v hupd_v)
            have hrel_reb : StateRelEnv S'_l
                (S'_l.stepTo (Ω₃.pushAbs A') ((bindValSymsOptEnv v_fresh (some hv_v) ρ'_l).set (backVar absId) f_back)) :=
              StateRelEnv.reborrowSharedLoan hlook'_loan hpart'' hfreshLoan' hfreshAbs' hupd'_loan hnoLoanShr hrew heval'
                hnoMut hnodupInner' huniqInner' huniq'_loan hfreshSplits' hneSplits hnodupSplits hrewSplits
            have hno_f₀ : v_fresh.containsSym σ₀ = Bool.false := by
              simpa [Val.containsSym] using hfresh₀_₁_pre.containsSym_false_of_lookup hlook_loan_1
            have hno_f₁ : v_fresh.containsSym σ₁ = Bool.false := by
              simpa [Val.containsSym] using hfresh₁_₁_pre.containsSym_false_of_lookup hlook_loan_1
            refine ⟨S'_l, hstep_l, hrel_reb.trans (StateRelEnv.of_wf_sym_abs hΩ'_r_eq.symm (hrel_reb.preserves_wf hS'_l) hS'_r ?_ ?_)⟩
            · intro s _
              by_cases hs₁ : s = σ₁
              · subst s
                simp [bindValSymsOptEnv, symVar_ne_backVar σ₁ absId,
                  bindValSymsEnv_lookup?_symVar_of_containsSym_false hv_v ρ'_l hno_f₁, ρ'_l]
              · by_cases hs₀ : s = σ₀
                · subst s
                  simp [bindValSymsOptEnv, symVar_ne_backVar σ₀ absId, mt symVar_inj.mp hs₁,
                    bindValSymsEnv_lookup?_symVar_of_containsSym_false hv_v ρ'_l hno_f₀, ρ'_l]
                · simpa [bindValSymsOptEnv, f_back, symVar_ne_backVar s absId, mt symVar_inj.mp hs₁, mt symVar_inj.mp hs₀] using
                    bindValSymsEnv_lookup?_congr_at v_fresh hv_v (by simp [ρ'_l, mt symVar_inj.mp hs₁, mt symVar_inj.mp hs₀])
            · intro B _ f₀ f₁ h₀ h₁
              refine closureEquiv_of_lookup?_eq ?_ h₀ h₁
              simpa [bindValSymsOptEnv, (symVar_ne_backVar σ₁ B.absId).symm, (symVar_ne_backVar σ₀ B.absId).symm] using
                lookup?_backVar_bind_set_eq v_fresh hv_v ρ'_l v_fresh hv_v S_l.ρ absId B.absId f_back
                  (by simp [ρ'_l, (symVar_ne_backVar σ₁ B.absId).symm, (symVar_ne_backVar σ₀ B.absId).symm])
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
          have hupd_l_v'f : S_l.Ω.update h_loan (.loanShr ℓ₁ v'_fresh) = some Ω'₁ := by
            rw [← State.update_idem hupd, ← hupd_1_eq, hupd_₁]
          have hno_f₀ : v_fresh.containsSym σ₀ = Bool.false := by
            have hcon := hfresh₀_₁.containsSym_false_of_lookup hlook_loan_1
            simpa [Val.containsSym] using hcon
          have hno_f₁ : v_fresh.containsSym σ₁ = Bool.false := by
            have hcon := hfresh₁_₁.containsSym_false_of_lookup hlook_loan_1
            simpa [Val.containsSym] using hcon
          have hty_f : v'_fresh.ty = v_fresh.ty := Val.update_ty_eq hlook_₁ hv_f_upd rfl
          rcases SharedReborrowVal.expand_fresh hpart hlook_₁ hv_f_upd hfresh₀_l hfresh₁_l hne hno_f₀ hno_f₁ with
            hpart' | ⟨vh_v, vh_k, σ', hlook_v, hlook_k, hev_lk, hupd_all⟩
          · have hrel_reb : StateRelEnv S_l
                (S_l.stepTo (Ω'₃.pushAbs A) ((bindValSymsOptEnv v'_fresh (some hv_v) S_l.ρ).set (backVar absId) f_back)) := by
              dsimp only [A]; rw [← hty_f]
              exact StateRelEnv.reborrowSharedLoan hlook hpart' hfreshLoan hfreshAbs hupd_l_v'f hnoLoanShr' hrew' heval
                hnoMut' hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits'
            refine ⟨S_l, Or.inl rfl, hrel_reb.trans (StateRelEnv.of_wf_sym_abs rfl (hrel_reb.preserves_wf hS_l) hS'_r ?_ ?_)⟩
            · intro s hnot_s
              have hne_s : s ≠ σ := fun he => hnot_s (he ▸ hfresh_σ_r')
              have hbind := bindValSymsEnv_expandPair hlook_₁ hv_f_upd (sharedReborrowVal_countSym hpart σ).2.1
                hno_f₀ hno_f₁ hlook_ρ_f hne_s
              by_cases hs₁ : s = σ₁
              · subst s; simpa [bindValSymsOptEnv, f_back, symVar_ne_backVar σ₁ absId] using hbind
              · by_cases hs₀ : s = σ₀
                · subst s; simpa [bindValSymsOptEnv, f_back, symVar_ne_backVar σ₀ absId, mt symVar_inj.mp hs₁] using hbind
                · simpa [bindValSymsOptEnv, f_back, symVar_ne_backVar s absId, mt symVar_inj.mp hs₁, mt symVar_inj.mp hs₀] using hbind
            · intro B _ f₀ f₁ h₀ h₁
              refine closureEquiv_of_lookup?_eq ?_ h₀ h₁
              simpa [bindValSymsOptEnv, (symVar_ne_backVar σ₁ B.absId).symm, (symVar_ne_backVar σ₀ B.absId).symm] using
                lookup?_backVar_bind_set_eq v'_fresh hv_v S_l.ρ v_fresh hv_v S_l.ρ absId B.absId f_back rfl
          · let B_guard : RegionAbs := { absId := absId, regions := regions, vals := [v'_fresh] }
            let b_sym : Nat := max (max (S_l.Ω.pushAbs B_guard).maxSym (Ω'₃.pushAbs A).maxSym) σ'
            let σ₀' : SymId := b_sym + 1
            let σ₁' : SymId := b_sym + 2
            have hgt₀' : σ' < σ₀' := Nat.lt_succ_of_le (Nat.le_max_right _ _)
            have hgt₁' : σ₀' < σ₁' := Nat.lt_succ_self (b_sym + 1)
            have hfresh₀'_pa : (S_l.Ω.pushAbs B_guard).FreshSym σ₀' := State.freshSym_of_maxSym_lt (by dsimp [σ₀', b_sym]; omega)
            have hfresh₁'_pa : (S_l.Ω.pushAbs B_guard).FreshSym σ₁' := State.freshSym_of_maxSym_lt (by dsimp [σ₁', b_sym]; omega)
            have hfresh₀'_r' : (Ω'₃.pushAbs A).FreshSym σ₀' := State.freshSym_of_maxSym_lt (by dsimp [σ₀', b_sym]; omega)
            have hfresh₁'_r' : (Ω'₃.pushAbs A).FreshSym σ₁' := State.freshSym_of_maxSym_lt (by dsimp [σ₁', b_sym]; omega)
            have hfresh₀' : S_l.Ω.FreshSym σ₀' := State.FreshSym.of_pushAbs hfresh₀'_pa
            have hfresh₁' : S_l.Ω.FreshSym σ₁' := State.FreshSym.of_pushAbs hfresh₁'_pa
            have hne' : σ₀' ≠ σ₁' := Nat.ne_of_lt hgt₁'
            obtain ⟨v', v'_keep, hupd_v, hupd_k, hpart', hall_eq⟩ := hupd_all σ₀' σ₁'
            let h_v := h_loan.append (Hole.ValHole.prepend .loanShr vh_v)
            have hw_l_upd : (Val.loanShr ℓ₀ v).update (Hole.ValHole.prepend .loanShr vh_v) (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁)) =
                some (.loanShr ℓ₀ v') := by
              rw [Val.update_prepend]; simp [hupd_v]
            have hlook_l_v : S_l.Ω.lookup h_v = some (.sym σ' (.pair τ₀ τ₁)) := by
              rw [State.lookup_append hlook, Val.lookup_prepend]; simp [Val.lookup, hlook_v]
            obtain ⟨Ω'_l, hupd_l_v', _⟩ := State.update_lookup_self hlook (.loanShr ℓ₀ v')
            have hupd_l : S_l.Ω.update h_v (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁)) = some Ω'_l := by
              rw [State.update_append hlook (Hole.ValHole.prepend .loanShr vh_v) hw_l_upd, hupd_l_v']
            have huniq_v : h_v.UniqueAbsIn S_l.Ω := by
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
            let ρ'_l := (S_l.ρ.set (symVar σ₀') hv₀).set (symVar σ₁') hv₁
            let S'_l := S_l.stepTo Ω'_l ρ'_l
            have hlook_ρ_l : S_l.ρ.lookup? (symVar σ') = some (.pair hv₀ hv₁) := hev_lk hev_v hlook_ρ_f
            have hstep_l : IsZeroOrOneExpandPairEnv S_l S'_l :=
              Or.inr ⟨Ω'_l, h_v, σ', σ₀', σ₁', τ₀, τ₁, hv₀, hv₁, hlook_l_v, hlook_ρ_l, hfresh₀', hfresh₁', hne', hupd_l, huniq_v, rfl⟩
            have hS'_l : S'_l.WF := ReorgEnv.preserves_wf hS_l hstep_l.toReorgEnv
            have heval' : EvalHoleOrVal S'_l.Ω S'_l.ρ h_loan v' (some hv_v) :=
              EvalHoleOrVal.of_evalVal_some_intro h_loan
                ((EvalVal.of_expandPair_step hS_l hlook hev_v hlook_l_v hlook_ρ_l hfresh₀' hfresh₁' hne' hupd_l huniq_v).2 hlook_v hupd_v)
            let ρ_reb := (bindValSymsOptEnv v'_fresh (some hv_v) ρ'_l).set (backVar absId) f_back
            have hrel_reb : StateRelEnv S'_l (S'_l.stepTo (Ω'₃.pushAbs A') ρ_reb) := by
              dsimp only [A']; rw [← hty_f]
              exact StateRelEnv.reborrowSharedLoan hlook'_loan hpart'' hfreshLoan' hfreshAbs' hupd'_loan hnoLoanShr' hrew' heval'
                hnoMut' hnodupInner' huniqInner' huniq'_loan hfreshSplits' hneSplits hnodupSplits hrewSplits'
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
            have hnot_fresh_σ' : ¬ S_l.Ω.FreshSym σ' := by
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
            have hv'f_no_0' : v'_fresh.containsSym σ₀' = Bool.false := by
              cases hc : v'_fresh.containsSym σ₀' with
              | false => rfl
              | true => exact False.elim (hfresh₀'_pa (Or.inr ⟨B_guard, by simp [State.pushAbs, B_guard], by simp [B_guard, RegionAbs.containsSym, hc]⟩))
            have hv'f_no_1' : v'_fresh.containsSym σ₁' = Bool.false := by
              cases hc : v'_fresh.containsSym σ₁' with
              | false => rfl
              | true => exact False.elim (hfresh₁'_pa (Or.inr ⟨B_guard, by simp [State.pushAbs, B_guard], by simp [B_guard, RegionAbs.containsSym, hc]⟩))
            have hl_reb₀ : ρ_reb.lookup? (symVar σ₀') = some hv₀ := by
              simp only [ρ_reb, bindValSymsOptEnv, Option.getD_some, HLLCEnv.lookup?_set_ne (symVar_ne_backVar σ₀' absId),
                bindValSymsEnv_lookup?_symVar_of_containsSym_false hv_v ρ'_l hv'f_no_0']
              simp [ρ'_l, mt symVar_inj.mp hne']
            have hl_reb₁ : ρ_reb.lookup? (symVar σ₁') = some hv₁ := by
              simp only [ρ_reb, bindValSymsOptEnv, Option.getD_some, HLLCEnv.lookup?_set_ne (symVar_ne_backVar σ₁' absId),
                bindValSymsEnv_lookup?_symVar_of_containsSym_false hv_v ρ'_l hv'f_no_1']
              simp [ρ'_l]
            have hev_pair : EvalVal (Ω'₃.pushAbs A') ρ_reb (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁)) (some (.pair hv₀ hv₁)) :=
              .pair (by simpa [hl_reb₀] using EvalVal.sym (Ω := Ω'₃.pushAbs A') (ρ := ρ_reb) σ₀' τ₀)
                    (by simpa [hl_reb₁] using EvalVal.sym (Ω := Ω'₃.pushAbs A') (ρ := ρ_reb) σ₁' τ₁)
            have hrel_sym : StateRelEnv (S'_l.stepTo (Ω'₃.pushAbs A') ρ_reb)
                ((S'_l.stepTo (Ω'₃.pushAbs A') ρ_reb).stepTo (Ω'₃.pushAbs A) (ρ_reb.set (symVar σ') (.pair hv₀ hv₁))) :=
              StateRelEnv.toSymbolic hlook_abs_k rfl hfresh_σ'_push hupd_abs_k hev_pair
                (by simp [Val.sizeof, Ty.sizeof]) rfl huniq_abs_k
            have hS_sym := hrel_sym.preserves_wf (hrel_reb.preserves_wf hS'_l)
            refine ⟨S'_l, hstep_l, hrel_reb.trans (hrel_sym.trans (StateRelEnv.of_wf_sym_abs rfl hS_sym hS'_r ?_ ?_))⟩
            · intro s hnot_s
              have hne_s : s ≠ σ := fun he => hnot_s (he ▸ hfresh_σ_r')
              have hne_s0' : s ≠ σ₀' := fun he => hnot_s (he ▸ hfresh₀'_r')
              have hne_s1' : s ≠ σ₁' := fun he => hnot_s (he ▸ hfresh₁'_r')
              by_cases hs' : s = σ'
              · subst s
                have hne_0 : σ' ≠ σ₀ := fun he => hnot_fresh_σ' (he ▸ hfresh₀_l)
                have hne_1 : σ' ≠ σ₁ := fun he => hnot_fresh_σ' (he ▸ hfresh₁_l)
                have hvf_no : v_fresh.containsSym σ' = Bool.false := by
                  cases hc : v_fresh.containsSym σ' with
                  | false => rfl
                  | true => exact False.elim (hnot_fresh_σ' ((sharedReborrowVal_countSym hpart σ').2.2 (Val.containsSym_iff_countSym_pos.mp hc)))
                simp [bindValSymsOptEnv, symVar_ne_backVar σ' absId, mt symVar_inj.mp hne_1, mt symVar_inj.mp hne_0,
                  bindValSymsEnv_lookup?_symVar_of_containsSym_false hv_v S_l.ρ hvf_no, hlook_ρ_l]
              · have hcongr : (bindValSymsEnv v'_fresh hv_v ρ'_l).lookup? (symVar s) =
                    (bindValSymsEnv v'_fresh hv_v S_l.ρ).lookup? (symVar s) :=
                  bindValSymsEnv_lookup?_congr_at v'_fresh hv_v (by simp [ρ'_l, mt symVar_inj.mp hne_s1', mt symVar_inj.mp hne_s0'])
                have hbind := hcongr.trans (bindValSymsEnv_expandPair hlook_₁ hv_f_upd
                  (sharedReborrowVal_countSym hpart σ).2.1 hno_f₀ hno_f₁ hlook_ρ_f hne_s)
                by_cases hs₁ : s = σ₁
                · subst s; simpa [ρ_reb, bindValSymsOptEnv, f_back, symVar_ne_backVar σ₁ absId, mt symVar_inj.mp hs'] using hbind
                · by_cases hs₀ : s = σ₀
                  · subst s; simpa [ρ_reb, bindValSymsOptEnv, f_back, symVar_ne_backVar σ₀ absId, mt symVar_inj.mp hs', mt symVar_inj.mp hs₁] using hbind
                  · simpa [ρ_reb, bindValSymsOptEnv, f_back, symVar_ne_backVar s absId, mt symVar_inj.mp hs', mt symVar_inj.mp hs₁, mt symVar_inj.mp hs₀] using hbind
            · intro B _ f₀ f₁ h₀ h₁
              refine closureEquiv_of_lookup?_eq ?_ h₀ h₁
              simpa [ρ_reb, bindValSymsOptEnv, (symVar_ne_backVar σ' B.absId).symm,
                (symVar_ne_backVar σ₁ B.absId).symm, (symVar_ne_backVar σ₀ B.absId).symm] using
                lookup?_backVar_bind_set_eq v'_fresh hv_v ρ'_l v_fresh hv_v S_l.ρ absId B.absId f_back
                  (by simp [ρ'_l, (symVar_ne_backVar σ₁' B.absId).symm, (symVar_ne_backVar σ₀' B.absId).symm])
      · have hdisj' : h_loan.Disjoint h := hdisj.symm
        have hlook_l : S_l.Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
          rw [← State.lookup_of_update_disjoint hdisj' hupd, hlook_₁]
        obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))
        obtain ⟨Ω_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj' hupd hupd_l
        rw [hupd_₁] at hc₁; injection hc₁ with heq; subst heq
        have hlook'_loan : Ω'_l.lookup h_loan = some (.loanShr ℓ₀ v) := by
          rw [State.lookup_of_update_disjoint hdisj hupd_l]; exact hlook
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
        have huniq_l : h.UniqueAbsIn S_l.Ω := (Hole.uniqueAbsIn_iff_of_update hupd).mpr huniq_₁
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
        have hnot_fr_σ : ¬ S_l.Ω.FreshSym σ := fun hf => by
          have hc := hf.containsSym_false_of_lookup hlook_l; simp [Val.containsSym] at hc
        have hvf_no_σ : v_fresh.containsSym σ = Bool.false := by
          cases hc : v_fresh.containsSym σ with
          | false => rfl
          | true => exact False.elim (hnot_fr_σ ((sharedReborrowVal_countSym hpart σ).2.2 (Val.containsSym_iff_countSym_pos.mp hc)))
        have hlook_ρ_l : S_l.ρ.lookup? (symVar σ) = some (.pair hv₀ hv₁) := by
          rwa [bindValSymsEnv_lookup?_symVar_of_containsSym_false hv_v S_l.ρ hvf_no_σ] at hlook_ρ_f
        let ρ'_l := (S_l.ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁
        let S'_l := S_l.stepTo Ω'_l ρ'_l
        have hstep_l : IsZeroOrOneExpandPairEnv S_l S'_l :=
          Or.inr ⟨Ω'_l, h, σ, σ₀, σ₁, τ₀, τ₁, hv₀, hv₁, hlook_l, hlook_ρ_l, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l, rfl⟩
        have hS'_l : S'_l.WF := ReorgEnv.preserves_wf hS_l hstep_l.toReorgEnv
        have heval' : EvalHoleOrVal S'_l.Ω S'_l.ρ h_loan v (some hv_v) :=
          EvalHoleOrVal.of_evalVal_some_intro h_loan
            (EvalVal.of_expandPair_step hS_l hlook hev_v hlook_l hlook_ρ_l hfresh₀_l hfresh₁_l hne hupd_l huniq_l).1
        have hrel_reb : StateRelEnv S'_l
            (S'_l.stepTo (Ω'₃.pushAbs A) ((bindValSymsOptEnv v_fresh (some hv_v) ρ'_l).set (backVar absId) f_back)) :=
          StateRelEnv.reborrowSharedLoan hlook'_loan hpart' hfreshLoan' hfreshAbs' hc₂ hnoLoanShr' hrew' heval'
            hnoMut' hnodupInner huniqInner' huniq'_loan hfreshSplits' hneSplits hnodupSplits hrewSplits'
        have hno_f₀ : v_fresh.containsSym σ₀ = Bool.false := by
          simpa [Val.containsSym] using hfresh₀_₁.containsSym_false_of_lookup hlook_loan_1
        have hno_f₁ : v_fresh.containsSym σ₁ = Bool.false := by
          simpa [Val.containsSym] using hfresh₁_₁.containsSym_false_of_lookup hlook_loan_1
        refine ⟨S'_l, hstep_l, hrel_reb.trans (StateRelEnv.of_wf_sym_abs rfl (hrel_reb.preserves_wf hS'_l) hS'_r ?_ ?_)⟩
        · intro s _
          by_cases hs₁ : s = σ₁
          · subst s
            simp [bindValSymsOptEnv, symVar_ne_backVar σ₁ absId,
              bindValSymsEnv_lookup?_symVar_of_containsSym_false hv_v ρ'_l hno_f₁, ρ'_l]
          · by_cases hs₀ : s = σ₀
            · subst s
              simp [bindValSymsOptEnv, symVar_ne_backVar σ₀ absId, mt symVar_inj.mp hs₁,
                bindValSymsEnv_lookup?_symVar_of_containsSym_false hv_v ρ'_l hno_f₀, ρ'_l]
            · simpa [bindValSymsOptEnv, f_back, symVar_ne_backVar s absId, mt symVar_inj.mp hs₁, mt symVar_inj.mp hs₀] using
                bindValSymsEnv_lookup?_congr_at v_fresh hv_v (by simp [ρ'_l, mt symVar_inj.mp hs₁, mt symVar_inj.mp hs₀])
        · intro B _ f₀ f₁ h₀ h₁
          refine closureEquiv_of_lookup?_eq ?_ h₀ h₁
          simpa [bindValSymsOptEnv, (symVar_ne_backVar σ₁ B.absId).symm, (symVar_ne_backVar σ₀ B.absId).symm] using
            lookup?_backVar_bind_set_eq v_fresh hv_v ρ'_l v_fresh hv_v S_l.ρ absId B.absId f_back
              (by simp [ρ'_l, (symVar_ne_backVar σ₁ B.absId).symm, (symVar_ne_backVar σ₀ B.absId).symm])

end LeanDev.LLBCSharp
