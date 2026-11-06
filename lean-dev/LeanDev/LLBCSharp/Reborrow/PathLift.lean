import LeanDev.LLBCSharp.Reborrow.Closure

namespace LeanDev.LLBCSharp

/-!
# Path-Lifting Infrastructure for `SharedReborrowVal`

Provides:
- `Val.RPathLift`, `Val.RLoanShrChain`, `Val.RPathLift.to_pathLift_gen`
- `Val.PathLiftIn`, `Val.PathLift`, and `Val.RPathLift.to_pathLift`
- Inner-loan update path-lifting lemmas (`Val.RPathLift.of_update_loanShr_inside`,
  `Val.RPathLift.of_update_loanShr_not_inside`)
-/

theorem SharedReborrowVal.sizeof_keep {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω v v_k v_f splits) :
    v_k.sizeof = v.sizeof := by
  induction h with
  | lit _ | borrowShr _ | sym _ _ _ _ => rfl
  | left _ _ ih | right _ _ ih => simp [Val.sizeof, ih]
  | pair _ _ _ ih1 ih2 => simp [Val.sizeof, ih1, ih2]
  | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    simpa [Val.sizeof] using ih

theorem SharedReborrowVal.sizeof_fresh {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω v v_k v_f splits) :
    v_f.sizeof = v.sizeof := by
  induction h with
  | lit _ | borrowShr _ => rfl
  | sym _ _ hsize _ => exact hsize.symm
  | left _ _ ih | right _ _ ih => simp [Val.sizeof, ih]
  | pair _ _ _ ih1 ih2 => simp [Val.sizeof, ih1, ih2]
  | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    simpa [Val.sizeof] using ih

theorem SharedReborrowVal.ty_keep {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω v v_k v_f splits) :
    v_k.ty = v.ty := by
  induction h with
  | lit _ | borrowShr _ _ | sym _ _ _ _ => rfl
  | left _ _ ih | right _ _ ih => simp [Val.ty, ih]
  | pair _ _ _ ih1 ih2 => simp [Val.ty, ih1, ih2]
  | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    simpa [Val.ty] using ih

theorem SharedReborrowVal.ty_fresh {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω v v_k v_f splits) :
    v_f.ty = v.ty := by
  induction h with
  | lit _ | borrowShr _ _ => rfl
  | sym _ _ _ hty => exact hty.symm
  | left _ _ ih | right _ _ ih => simp [Val.ty, ih]
  | pair _ _ _ ih1 ih2 => simp [Val.ty, ih1, ih2]
  | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    simpa [Val.ty] using ih

theorem Val.canTakeImmBor_of_isPlainVal_priv {v : Val} (h : v.isPlainVal = Bool.true) :
    v.canTakeImmBor = Bool.true := by
  induction v <;> simp_all [Val.isPlainVal, Val.canTakeImmBor]

theorem SharedReborrowVal.canTakeImmBor_keep {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω v v_k v_f splits) :
    v_k.canTakeImmBor = v.canTakeImmBor := by
  induction h with
  | lit _ | borrowShr _ | sym _ _ _ _ => rfl
  | left _ _ ih | right _ _ ih => simpa [Val.canTakeImmBor] using ih
  | pair _ _ _ ih1 ih2 => simp [Val.canTakeImmBor, ih1, ih2]
  | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    simpa [Val.canTakeImmBor] using ih

theorem SharedReborrowVal.canTakeImmBor_fresh {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω v v_k v_f splits) :
    v_f.canTakeImmBor = v.canTakeImmBor := by
  induction h with
  | lit _ | borrowShr _ => rfl
  | sym hplain _ _ _ => exact (Val.canTakeImmBor_of_isPlainVal_priv hplain).symm
  | left _ _ ih | right _ _ ih => simpa [Val.canTakeImmBor] using ih
  | pair _ _ _ ih1 ih2 => simp [Val.canTakeImmBor, ih1, ih2]
  | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    simpa [Val.canTakeImmBor] using ih

theorem Hole.ValHole.prepend_here_eq (δ : ValStep) :
    Hole.ValHole.prepend δ .here = .step .here δ := rfl

theorem Hole.ValHole.prepend_step_eq (δ₀ : ValStep) (vh : ValHole) (δ : ValStep) :
    Hole.ValHole.prepend δ₀ (.step vh δ) = .step (Hole.ValHole.prepend δ₀ vh) δ := rfl

theorem Hole.ValHole.prepend_inj {δ₁ δ₂ : ValStep} {vh₁ vh₂ : ValHole}
    (h : Hole.ValHole.prepend δ₁ vh₁ = Hole.ValHole.prepend δ₂ vh₂) :
    δ₁ = δ₂ ∧ vh₁ = vh₂ := by
  induction vh₁ generalizing vh₂ with
  | here =>
    cases vh₂ with
    | here =>
      simp [Hole.ValHole.prepend] at h
      exact ⟨h, rfl⟩
    | step vh₂' δ' =>
      simp [Hole.ValHole.prepend] at h
      exact False.elim (Hole.ValHole.prepend_ne_here _ _ h.1.symm)
  | step vh₁' δ' ih =>
    cases vh₂ with
    | here =>
      simp [Hole.ValHole.prepend] at h
      exact False.elim (Hole.ValHole.prepend_ne_here _ _ h.1)
    | step vh₂' δ'' =>
      simp [Hole.ValHole.prepend] at h
      rcases h with ⟨hpre, rfl⟩
      rcases ih hpre with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

theorem ValHole.here_append_eq (vh : ValHole) :
    ValHole.here.append vh = vh := by
  induction vh with
  | here => rfl
  | step vh δ ih => simp [ValHole.append, ih]

theorem ValHole.prepend_append_eq (δ₀ : ValStep) (vh₁ vh₂ : ValHole) :
    (Hole.ValHole.prepend δ₀ vh₁).append vh₂ = Hole.ValHole.prepend δ₀ (vh₁.append vh₂) := by
  induction vh₂ with
  | here => rfl
  | step vh₂ δ ih => simp [ValHole.append, Hole.ValHole.prepend, ih]

theorem ValHole.step_here_append (δ₀ : ValStep) (vh : ValHole) :
    (ValHole.step .here δ₀).append vh = Hole.ValHole.prepend δ₀ vh := by
  rw [← Hole.ValHole.prepend_here_eq, ValHole.prepend_append_eq, ValHole.here_append_eq]

theorem ValHole.prepend_step_append (δ₀ : ValStep) (vh₁ : ValHole) (δ : ValStep) (vh₂ : ValHole) :
    ((Hole.ValHole.prepend δ₀ vh₁).step δ).append vh₂ =
      Hole.ValHole.prepend δ₀ ((vh₁.step δ).append vh₂) := by
  rw [← Hole.ValHole.prepend_step_eq, ValHole.prepend_append_eq]

/-- Value-hole relation lifting a `ValHole` in `v_f` (or `v_k`) back to a `ValHole` in `v`.
Replays `fst`, `snd` (with equal `fst.sizeof`), `left`, `right`, `borrowMut`, and `loanShr` steps,
and allows extra `.loanShr` steps on the left before any non-`.here` step. -/
inductive Val.RPathLift : Val → Val → ValHole → ValHole → Prop where
  | here {v v_f : Val} :
      Val.RPathLift v v_f .here .here
  | dropLoanShr {ℓ : Loan} {w v_f : Val} {vh_f vh_l : ValHole} :
      vh_f ≠ .here →
      Val.RPathLift w v_f vh_f vh_l →
      Val.RPathLift (.loanShr ℓ w) v_f vh_f (Hole.ValHole.prepend .loanShr vh_l)
  | fst {v1 v2 v1_f v2_f : Val} {vh_f vh_l : ValHole} :
      Val.RPathLift v1 v1_f vh_f vh_l →
      Val.RPathLift (.pair v1 v2) (.pair v1_f v2_f)
        (Hole.ValHole.prepend .fst vh_f) (Hole.ValHole.prepend .fst vh_l)
  | snd {v1 v2 v1_f v2_f : Val} {vh_f vh_l : ValHole} :
      v1.sizeof = v1_f.sizeof →
      Val.RPathLift v2 v2_f vh_f vh_l →
      Val.RPathLift (.pair v1 v2) (.pair v1_f v2_f)
        (Hole.ValHole.prepend .snd vh_f) (Hole.ValHole.prepend .snd vh_l)
  | left {τ : Ty} {v v_f : Val} {vh_f vh_l : ValHole} :
      Val.RPathLift v v_f vh_f vh_l →
      Val.RPathLift (.left v τ) (.left v_f τ)
        (Hole.ValHole.prepend .left vh_f) (Hole.ValHole.prepend .left vh_l)
  | right {τ : Ty} {v v_f : Val} {vh_f vh_l : ValHole} :
      Val.RPathLift v v_f vh_f vh_l →
      Val.RPathLift (.right v τ) (.right v_f τ)
        (Hole.ValHole.prepend .right vh_f) (Hole.ValHole.prepend .right vh_l)
  | borrowMut {ℓ ℓ_f : Loan} {v v_f : Val} {vh_f vh_l : ValHole} :
      Val.RPathLift v v_f vh_f vh_l →
      Val.RPathLift (.borrowMut ℓ v) (.borrowMut ℓ_f v_f)
        (Hole.ValHole.prepend .borrowMut vh_f) (Hole.ValHole.prepend .borrowMut vh_l)
  | loanShr {ℓ ℓ_f : Loan} {v v_f : Val} {vh_f vh_l : ValHole} :
      Val.RPathLift v v_f vh_f vh_l →
      Val.RPathLift (.loanShr ℓ v) (.loanShr ℓ_f v_f)
        (Hole.ValHole.prepend .loanShr vh_f) (Hole.ValHole.prepend .loanShr vh_l)

theorem Val.RPathLift.here_inv {v v_f : Val} {vh_l : ValHole}
    (h : Val.RPathLift v v_f .here vh_l) :
    vh_l = .here := by
  generalize hvh : (ValHole.here : ValHole) = vh_f at h
  cases h with
  | here => rfl
  | dropLoanShr hne _ => exact False.elim (hne hvh.symm)
  | fst _ => exact False.elim (Hole.ValHole.prepend_ne_here _ _ hvh.symm)
  | snd _ _ => exact False.elim (Hole.ValHole.prepend_ne_here _ _ hvh.symm)
  | left _ => exact False.elim (Hole.ValHole.prepend_ne_here _ _ hvh.symm)
  | right _ => exact False.elim (Hole.ValHole.prepend_ne_here _ _ hvh.symm)
  | borrowMut _ => exact False.elim (Hole.ValHole.prepend_ne_here _ _ hvh.symm)
  | loanShr _ => exact False.elim (Hole.ValHole.prepend_ne_here _ _ hvh.symm)

theorem Val.RPathLift.refl {v : Val} {vh : ValHole} {u : Val}
    (hlook : v.lookup vh = some u) :
    Val.RPathLift v v vh vh := by
  induction v generalizing vh with
  | lit l =>
    have hvh := Val.lookup_eq_of_isAtomic (Val.isAtomic_lit l) hlook
    rcases hvh with ⟨rfl, _⟩; exact .here
  | borrowShr ℓ =>
    have hvh := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ) hlook
    rcases hvh with ⟨rfl, _⟩; exact .here
  | borrowRes ℓ =>
    have hvh := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowRes ℓ) hlook
    rcases hvh with ⟨rfl, _⟩; exact .here
  | sym s τ =>
    have hvh := Val.lookup_eq_of_isAtomic (Val.isAtomic_sym s τ) hlook
    rcases hvh with ⟨rfl, _⟩; exact .here
  | bot τ =>
    have hvh := Val.lookup_eq_of_isAtomic Val.isAtomic_bot hlook
    rcases hvh with ⟨rfl, _⟩; exact .here
  | loanMut ℓ τ =>
    have hvh := Val.lookup_eq_of_isAtomic (Val.isAtomic_loanMut ℓ) hlook
    rcases hvh with ⟨rfl, _⟩; exact .here
  | ignored τ =>
    have hvh := Val.lookup_eq_of_isAtomic (Val.isAtomic_ignored τ) hlook
    rcases hvh with ⟨rfl, _⟩; exact .here
  | pair v1 v2 ih1 ih2 =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · exact .here
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp [Val.lookup] at hlook
      · exact .fst (ih1 hlook)
      · exact .snd rfl (ih2 hlook)
  | left v1 τ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · exact .here
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp [Val.lookup] at hlook
      exact .left (ih hlook)
  | right v1 τ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · exact .here
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp [Val.lookup] at hlook
      exact .right (ih hlook)
  | borrowMut ℓ v1 ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · exact .here
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp [Val.lookup] at hlook
      exact .borrowMut (ih hlook)
  | loanShr ℓ v1 ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · exact .here
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp [Val.lookup] at hlook
      exact .loanShr (ih hlook)

/-- A chain of `.loanShr` steps inside `w_l` from `vh₁` to `vh₂`. -/
inductive Val.RLoanShrChain (w_l : Val) : ValHole → ValHole → Prop where
  | refl (vh : ValHole) :
      Val.RLoanShrChain w_l vh vh
  | step {vh₁ vh₂ : ValHole} {ℓ : Loan} {v : Val} :
      Val.RLoanShrChain w_l vh₁ vh₂ →
      w_l.lookup vh₂ = some (.loanShr ℓ v) →
      Val.RLoanShrChain w_l vh₁ (vh₂.step .loanShr)

theorem Val.RLoanShrChain.trans {w_l : Val} {vh₁ vh₂ vh₃ : ValHole}
    (h₁ : Val.RLoanShrChain w_l vh₁ vh₂) (h₂ : Val.RLoanShrChain w_l vh₂ vh₃) :
    Val.RLoanShrChain w_l vh₁ vh₃ := by
  induction h₂ with
  | refl => exact h₁
  | step _ hlook ih => exact .step ih hlook

theorem Val.RLoanShrChain.prepend {v_outer w_l : Val} {δ₀ : ValStep}
    (hstep : v_outer.lookup (.step .here δ₀) = some w_l)
    {vh₁ vh₂ : ValHole} (h : Val.RLoanShrChain w_l vh₁ vh₂) :
    Val.RLoanShrChain v_outer (Hole.ValHole.prepend δ₀ vh₁) (Hole.ValHole.prepend δ₀ vh₂) := by
  induction h with
  | refl => exact .refl (Hole.ValHole.prepend δ₀ vh₁)
  | @step vh₂ ℓ v _ hlook ih =>
    rw [Hole.ValHole.prepend_step_eq]
    have hlook' : v_outer.lookup (Hole.ValHole.prepend δ₀ vh₂) = some (.loanShr ℓ v) := by
      rw [Val.lookup_prepend, hstep]
      exact hlook
    exact .step ih hlook'

theorem Val.RPathLift.step_inv {w_l w_r : Val} {vh : ValHole} {δ : ValStep} {vh_l : ValHole}
    (hpl : Val.RPathLift w_l w_r (vh.step δ) vh_l) :
    ∃ vh_base vh₀_l,
      Val.RPathLift w_l w_r vh vh_base ∧
      Val.RLoanShrChain w_l vh_base vh₀_l ∧
      vh_l = vh₀_l.step δ ∧
      (∀ v₀ v₁, δ = .fst → w_r.lookup vh = some (.pair v₀ v₁) →
        ∃ v₀' v₁', w_l.lookup vh₀_l = some (.pair v₀' v₁')) ∧
      (∀ v₀ v₁, δ = .snd → w_r.lookup vh = some (.pair v₀ v₁) →
        ∃ v₀' v₁', w_l.lookup vh₀_l = some (.pair v₀' v₁') ∧ v₀'.sizeof = v₀.sizeof) ∧
      (∀ v₀ τ, δ = .left → w_r.lookup vh = some (.left v₀ τ) →
        ∃ v₀', w_l.lookup vh₀_l = some (.left v₀' τ)) ∧
      (∀ v₀ τ, δ = .right → w_r.lookup vh = some (.right v₀ τ) →
        ∃ v₀', w_l.lookup vh₀_l = some (.right v₀' τ)) ∧
      (∀ ℓ v₀, δ = .borrowMut → w_r.lookup vh = some (.borrowMut ℓ v₀) →
        ∃ ℓ' v₀', w_l.lookup vh₀_l = some (.borrowMut ℓ' v₀')) ∧
      (∀ ℓ v₀, δ = .loanShr → w_r.lookup vh = some (.loanShr ℓ v₀) →
        ∃ ℓ' v₀', w_l.lookup vh₀_l = some (.loanShr ℓ' v₀')) := by
  generalize hvh : vh.step δ = vh_f at hpl
  induction hpl generalizing vh with
  | here =>
    cases vh <;> cases hvh
  | @dropLoanShr ℓ w v_f vh_f' vh_l' hne hpl' ih =>
    subst hvh
    obtain ⟨vh_base, vh₀_l, hpl_b, hch, rfl, hfst, hsnd, hleft, hright, hbm, hls⟩ := ih rfl
    have hstep_w : (Val.loanShr ℓ w).lookup (.step .here .loanShr) = some w := rfl
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · have hbase_eq : vh_base = .here := hpl_b.here_inv
      subst hbase_eq
      have hch1 : Val.RLoanShrChain (.loanShr ℓ w) .here (.step .here .loanShr) :=
        .step (.refl .here) rfl
      have hch2 : Val.RLoanShrChain (.loanShr ℓ w) (.step .here .loanShr)
          (Hole.ValHole.prepend .loanShr vh₀_l) :=
        hch.prepend hstep_w
      refine ⟨.here, Hole.ValHole.prepend .loanShr vh₀_l, .here, hch1.trans hch2, rfl,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals
        intro a b hd hlook
        rw [Val.lookup_prepend]; simp only [Val.lookup, Option.bind_some]
      · exact hfst a b hd hlook
      · exact hsnd a b hd hlook
      · exact hleft a b hd hlook
      · exact hright a b hd hlook
      · exact hbm a b hd hlook
      · exact hls a b hd hlook
    · refine ⟨Hole.ValHole.prepend .loanShr vh_base, Hole.ValHole.prepend .loanShr vh₀_l,
        .dropLoanShr (Hole.ValHole.prepend_ne_here _ _) hpl_b,
        hch.prepend hstep_w, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals
        intro a b hd hlook
        rw [Val.lookup_prepend]; simp only [Val.lookup, Option.bind_some]
      · exact hfst a b hd hlook
      · exact hsnd a b hd hlook
      · exact hleft a b hd hlook
      · exact hright a b hd hlook
      · exact hbm a b hd hlook
      · exact hls a b hd hlook
  | @fst v1 v2 v1_f v2_f vh_f' vh_l' hpl' ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · rw [← Hole.ValHole.prepend_here_eq] at hvh
      rcases Hole.ValHole.prepend_inj hvh with ⟨rfl, hvh_f⟩
      subst hvh_f
      have hvh_l := hpl'.here_inv
      subst hvh_l
      refine ⟨.here, .here, .here, .refl .here, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro v₀ v₁ _ _; exact ⟨v1, v2, rfl⟩
      · intro _ _ hd; cases hd
      · intro _ _ hd; cases hd
      · intro _ _ hd; cases hd
      · intro _ _ hd; cases hd
      · intro _ _ hd; cases hd
    · rw [← Hole.ValHole.prepend_step_eq] at hvh
      rcases Hole.ValHole.prepend_inj hvh with ⟨rfl, hvh_f⟩
      obtain ⟨vh_base, vh₀_l, hpl_b, hch, rfl, hfst, hsnd, hleft, hright, hbm, hls⟩ := ih hvh_f
      have hstep_v : (Val.pair v1 v2).lookup (.step .here .fst) = some v1 := rfl
      refine ⟨Hole.ValHole.prepend .fst vh_base, Hole.ValHole.prepend .fst vh₀_l,
        .fst hpl_b, hch.prepend hstep_v, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals
        intro a b hd hlook
        rw [Val.lookup_prepend] at hlook ⊢
        simp only [Val.lookup, Option.bind_some] at hlook ⊢
      · exact hfst a b hd hlook
      · exact hsnd a b hd hlook
      · exact hleft a b hd hlook
      · exact hright a b hd hlook
      · exact hbm a b hd hlook
      · exact hls a b hd hlook
  | @snd v1 v2 v1_f v2_f vh_f' vh_l' hsz hpl' ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · rw [← Hole.ValHole.prepend_here_eq] at hvh
      rcases Hole.ValHole.prepend_inj hvh with ⟨rfl, hvh_f⟩
      subst hvh_f
      have hvh_l := hpl'.here_inv
      subst hvh_l
      refine ⟨.here, .here, .here, .refl .here, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _ _ hd; cases hd
      · intro v₀ v₁ _ hlook
        simp [Val.lookup] at hlook
        rcases hlook with ⟨rfl, rfl⟩
        exact ⟨v1, v2, rfl, hsz⟩
      · intro _ _ hd; cases hd
      · intro _ _ hd; cases hd
      · intro _ _ hd; cases hd
      · intro _ _ hd; cases hd
    · rw [← Hole.ValHole.prepend_step_eq] at hvh
      rcases Hole.ValHole.prepend_inj hvh with ⟨rfl, hvh_f⟩
      obtain ⟨vh_base, vh₀_l, hpl_b, hch, rfl, hfst, hsnd, hleft, hright, hbm, hls⟩ := ih hvh_f
      have hstep_v : (Val.pair v1 v2).lookup (.step .here .snd) = some v2 := rfl
      refine ⟨Hole.ValHole.prepend .snd vh_base, Hole.ValHole.prepend .snd vh₀_l,
        .snd hsz hpl_b, hch.prepend hstep_v, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals
        intro a b hd hlook
        rw [Val.lookup_prepend] at hlook ⊢
        simp only [Val.lookup, Option.bind_some] at hlook ⊢
      · exact hfst a b hd hlook
      · exact hsnd a b hd hlook
      · exact hleft a b hd hlook
      · exact hright a b hd hlook
      · exact hbm a b hd hlook
      · exact hls a b hd hlook
  | @left τ v1 v1_f vh_f' vh_l' hpl' ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · rw [← Hole.ValHole.prepend_here_eq] at hvh
      rcases Hole.ValHole.prepend_inj hvh with ⟨rfl, hvh_f⟩
      subst hvh_f
      have hvh_l := hpl'.here_inv
      subst hvh_l
      refine ⟨.here, .here, .here, .refl .here, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _ _ hd; cases hd
      · intro _ _ hd; cases hd
      · intro v₀ τ' _ hlook
        simp [Val.lookup] at hlook
        rcases hlook with ⟨rfl, rfl⟩
        exact ⟨v1, rfl⟩
      · intro _ _ hd; cases hd
      · intro _ _ hd; cases hd
      · intro _ _ hd; cases hd
    · rw [← Hole.ValHole.prepend_step_eq] at hvh
      rcases Hole.ValHole.prepend_inj hvh with ⟨rfl, hvh_f⟩
      obtain ⟨vh_base, vh₀_l, hpl_b, hch, rfl, hfst, hsnd, hleft, hright, hbm, hls⟩ := ih hvh_f
      have hstep_v : (Val.left v1 τ).lookup (.step .here .left) = some v1 := rfl
      refine ⟨Hole.ValHole.prepend .left vh_base, Hole.ValHole.prepend .left vh₀_l,
        .left hpl_b, hch.prepend hstep_v, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals
        intro a b hd hlook
        rw [Val.lookup_prepend] at hlook ⊢
        simp only [Val.lookup, Option.bind_some] at hlook ⊢
      · exact hfst a b hd hlook
      · exact hsnd a b hd hlook
      · exact hleft a b hd hlook
      · exact hright a b hd hlook
      · exact hbm a b hd hlook
      · exact hls a b hd hlook
  | @right τ v1 v1_f vh_f' vh_l' hpl' ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · rw [← Hole.ValHole.prepend_here_eq] at hvh
      rcases Hole.ValHole.prepend_inj hvh with ⟨rfl, hvh_f⟩
      subst hvh_f
      have hvh_l := hpl'.here_inv
      subst hvh_l
      refine ⟨.here, .here, .here, .refl .here, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _ _ hd; cases hd
      · intro _ _ hd; cases hd
      · intro _ _ hd; cases hd
      · intro v₀ τ' _ hlook
        simp [Val.lookup] at hlook
        rcases hlook with ⟨rfl, rfl⟩
        exact ⟨v1, rfl⟩
      · intro _ _ hd; cases hd
      · intro _ _ hd; cases hd
    · rw [← Hole.ValHole.prepend_step_eq] at hvh
      rcases Hole.ValHole.prepend_inj hvh with ⟨rfl, hvh_f⟩
      obtain ⟨vh_base, vh₀_l, hpl_b, hch, rfl, hfst, hsnd, hleft, hright, hbm, hls⟩ := ih hvh_f
      have hstep_v : (Val.right v1 τ).lookup (.step .here .right) = some v1 := rfl
      refine ⟨Hole.ValHole.prepend .right vh_base, Hole.ValHole.prepend .right vh₀_l,
        .right hpl_b, hch.prepend hstep_v, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals
        intro a b hd hlook
        rw [Val.lookup_prepend] at hlook ⊢
        simp only [Val.lookup, Option.bind_some] at hlook ⊢
      · exact hfst a b hd hlook
      · exact hsnd a b hd hlook
      · exact hleft a b hd hlook
      · exact hright a b hd hlook
      · exact hbm a b hd hlook
      · exact hls a b hd hlook
  | @borrowMut ℓ ℓ_f v1 v1_f vh_f' vh_l' hpl' ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · rw [← Hole.ValHole.prepend_here_eq] at hvh
      rcases Hole.ValHole.prepend_inj hvh with ⟨rfl, hvh_f⟩
      subst hvh_f
      have hvh_l := hpl'.here_inv
      subst hvh_l
      refine ⟨.here, .here, .here, .refl .here, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _ _ hd; cases hd
      · intro _ _ hd; cases hd
      · intro _ _ hd; cases hd
      · intro _ _ hd; cases hd
      · intro _ _ _ _; exact ⟨ℓ, v1, rfl⟩
      · intro _ _ hd; cases hd
    · rw [← Hole.ValHole.prepend_step_eq] at hvh
      rcases Hole.ValHole.prepend_inj hvh with ⟨rfl, hvh_f⟩
      obtain ⟨vh_base, vh₀_l, hpl_b, hch, rfl, hfst, hsnd, hleft, hright, hbm, hls⟩ := ih hvh_f
      have hstep_v : (Val.borrowMut ℓ v1).lookup (.step .here .borrowMut) = some v1 := rfl
      refine ⟨Hole.ValHole.prepend .borrowMut vh_base, Hole.ValHole.prepend .borrowMut vh₀_l,
        .borrowMut hpl_b, hch.prepend hstep_v, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals
        intro a b hd hlook
        rw [Val.lookup_prepend] at hlook ⊢
        simp only [Val.lookup, Option.bind_some] at hlook ⊢
      · exact hfst a b hd hlook
      · exact hsnd a b hd hlook
      · exact hleft a b hd hlook
      · exact hright a b hd hlook
      · exact hbm a b hd hlook
      · exact hls a b hd hlook
  | @loanShr ℓ ℓ_f v1 v1_f vh_f' vh_l' hpl' ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · rw [← Hole.ValHole.prepend_here_eq] at hvh
      rcases Hole.ValHole.prepend_inj hvh with ⟨rfl, hvh_f⟩
      subst hvh_f
      have hvh_l := hpl'.here_inv
      subst hvh_l
      refine ⟨.here, .here, .here, .refl .here, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _ _ hd; cases hd
      · intro _ _ hd; cases hd
      · intro _ _ hd; cases hd
      · intro _ _ hd; cases hd
      · intro _ _ hd; cases hd
      · intro _ _ _ _; exact ⟨ℓ, v1, rfl⟩
    · rw [← Hole.ValHole.prepend_step_eq] at hvh
      rcases Hole.ValHole.prepend_inj hvh with ⟨rfl, hvh_f⟩
      obtain ⟨vh_base, vh₀_l, hpl_b, hch, rfl, hfst, hsnd, hleft, hright, hbm, hls⟩ := ih hvh_f
      have hstep_v : (Val.loanShr ℓ v1).lookup (.step .here .loanShr) = some v1 := rfl
      refine ⟨Hole.ValHole.prepend .loanShr vh_base, Hole.ValHole.prepend .loanShr vh₀_l,
        .loanShr hpl_b, hch.prepend hstep_v, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals
        intro a b hd hlook
        rw [Val.lookup_prepend] at hlook ⊢
        simp only [Val.lookup, Option.bind_some] at hlook ⊢
      · exact hfst a b hd hlook
      · exact hsnd a b hd hlook
      · exact hleft a b hd hlook
      · exact hright a b hd hlook
      · exact hbm a b hd hlook
      · exact hls a b hd hlook

/-- Generic eliminator bridging `Val.RPathLift` to any `PL` / `PLIn` satisfying the constructors
of `LLBCPlusPreservation.lean`'s `Val.PathLift` and `Val.PathLiftIn`. -/
theorem Val.RPathLift.to_pathLift_gen
    {PLIn PL : Val → Val → ValHole → ValHole → Prop}
    (of_path : ∀ {w_l w_r vh vh_l}, PL w_l w_r vh vh_l → PLIn w_l w_r vh vh_l)
    (step_loanShr : ∀ {w_l w_r vh vh_l ℓ ℓ' v v'},
      PLIn w_l w_r vh vh_l →
      w_r.lookup vh = some (.loanShr ℓ v) →
      w_l.lookup vh_l = some (.loanShr ℓ' v') →
      PLIn w_l w_r (.step vh .loanShr) (.step vh_l .loanShr))
    (extra_loanShr : ∀ {w_l w_r vh vh_l ℓ v},
      PLIn w_l w_r vh vh_l →
      w_l.lookup vh_l = some (.loanShr ℓ v) →
      PLIn w_l w_r vh (.step vh_l .loanShr))
    (here : ∀ {w_l w_r}, PL w_l w_r .here .here)
    (projPairFst : ∀ {w_l w_r vh vh_l v₀ v₁ v₀' v₁'},
      PLIn w_l w_r vh vh_l →
      w_r.lookup vh = some (.pair v₀ v₁) →
      w_l.lookup vh_l = some (.pair v₀' v₁') →
      PL w_l w_r (.step vh .fst) (.step vh_l .fst))
    (projPairSnd : ∀ {w_l w_r vh vh_l v₀ v₁ v₀' v₁'},
      PLIn w_l w_r vh vh_l →
      w_r.lookup vh = some (.pair v₀ v₁) →
      w_l.lookup vh_l = some (.pair v₀' v₁') →
      v₀'.sizeof = v₀.sizeof →
      PL w_l w_r (.step vh .snd) (.step vh_l .snd))
    (projSumLeft : ∀ {w_l w_r vh vh_l v v' τ},
      PLIn w_l w_r vh vh_l →
      w_r.lookup vh = some (.left v τ) →
      w_l.lookup vh_l = some (.left v' τ) →
      PL w_l w_r (.step vh .left) (.step vh_l .left))
    (projSumRight : ∀ {w_l w_r vh vh_l v v' τ},
      PLIn w_l w_r vh vh_l →
      w_r.lookup vh = some (.right v τ) →
      w_l.lookup vh_l = some (.right v' τ) →
      PL w_l w_r (.step vh .right) (.step vh_l .right))
    (derefMutBorrow : ∀ {w_l w_r vh vh_l ℓ ℓ' v v'},
      PLIn w_l w_r vh vh_l →
      w_r.lookup vh = some (.borrowMut ℓ v) →
      w_l.lookup vh_l = some (.borrowMut ℓ' v') →
      PL w_l w_r (.step vh .borrowMut) (.step vh_l .borrowMut))
    {w_l w_r : Val} {vh vh_l : ValHole} {u_r : Val}
    (hpl : Val.RPathLift w_l w_r vh vh_l)
    (hlook : w_r.lookup vh = some u_r)
    (hnot : ∀ vh' δ, vh = .step vh' δ → δ ≠ .loanShr) :
    PL w_l w_r vh vh_l := by
  have hchain : ∀ {vh' vh_b vh_0}, PLIn w_l w_r vh' vh_b →
      Val.RLoanShrChain w_l vh_b vh_0 → PLIn w_l w_r vh' vh_0 := by
    intro vh' vh_b vh_0 hIn hch
    induction hch with
    | refl => exact hIn
    | step _ hlk ih => exact extra_loanShr ih hlk
  have hmain : ∀ {vh' vh_l' u_r'},
      Val.RPathLift w_l w_r vh' vh_l' →
      w_r.lookup vh' = some u_r' →
      PLIn w_l w_r vh' vh_l' ∧
        ((∀ vh'' δ, vh' = .step vh'' δ → δ ≠ .loanShr) → PL w_l w_r vh' vh_l') := by
    intro vh'
    induction vh' with
    | here =>
      intro vh_l' u_r' hpl' _
      have heq := hpl'.here_inv
      subst heq
      exact ⟨of_path here, fun _ => here⟩
    | step vh'' δ ih =>
      intro vh_l' u_r' hpl' hlk'
      obtain ⟨vh_base, vh₀_l, hpl_b, hch, rfl, hfst, hsnd, hleft, hright, hbm, hls⟩ := hpl'.step_inv
      cases δ with
      | fst =>
        dsimp [Val.lookup] at hlk'
        split at hlk' <;> try contradiction
        rename_i v₀ v₁ heq
        have hIn := hchain (ih hpl_b heq).1 hch
        obtain ⟨v₀', v₁', hlk_l⟩ := hfst v₀ v₁ rfl heq
        have hP := projPairFst hIn heq hlk_l
        exact ⟨of_path hP, fun _ => hP⟩
      | snd =>
        dsimp [Val.lookup] at hlk'
        split at hlk' <;> try contradiction
        rename_i v₀ v₁ heq
        have hIn := hchain (ih hpl_b heq).1 hch
        obtain ⟨v₀', v₁', hlk_l, hsz⟩ := hsnd v₀ v₁ rfl heq
        have hP := projPairSnd hIn heq hlk_l hsz
        exact ⟨of_path hP, fun _ => hP⟩
      | left =>
        dsimp [Val.lookup] at hlk'
        split at hlk' <;> try contradiction
        rename_i v₀ τ heq
        have hIn := hchain (ih hpl_b heq).1 hch
        obtain ⟨v₀', hlk_l⟩ := hleft v₀ τ rfl heq
        have hP := projSumLeft hIn heq hlk_l
        exact ⟨of_path hP, fun _ => hP⟩
      | right =>
        dsimp [Val.lookup] at hlk'
        split at hlk' <;> try contradiction
        rename_i v₀ τ heq
        have hIn := hchain (ih hpl_b heq).1 hch
        obtain ⟨v₀', hlk_l⟩ := hright v₀ τ rfl heq
        have hP := projSumRight hIn heq hlk_l
        exact ⟨of_path hP, fun _ => hP⟩
      | borrowMut =>
        dsimp [Val.lookup] at hlk'
        split at hlk' <;> try contradiction
        rename_i ℓ v₀ heq
        have hIn := hchain (ih hpl_b heq).1 hch
        obtain ⟨ℓ', v₀', hlk_l⟩ := hbm ℓ v₀ rfl heq
        have hP := derefMutBorrow hIn heq hlk_l
        exact ⟨of_path hP, fun _ => hP⟩
      | loanShr =>
        dsimp [Val.lookup] at hlk'
        split at hlk' <;> try contradiction
        rename_i ℓ v₀ heq
        have hIn := hchain (ih hpl_b heq).1 hch
        obtain ⟨ℓ', v₀', hlk_l⟩ := hls ℓ v₀ rfl heq
        exact ⟨step_loanShr hIn heq hlk_l, fun hno => False.elim (hno vh'' .loanShr rfl rfl)⟩
  exact (hmain hpl hlook).2 hnot

theorem State.lookup_append_congr {Ω₁ Ω₂ : State} {h₁ h₂ : Hole}
    (heq : Ω₁.lookup h₁ = Ω₂.lookup h₂) (vh : ValHole) :
    Ω₁.lookup (h₁.append vh) = Ω₂.lookup (h₂.append vh) := by
  cases h : Ω₂.lookup h₂ with
  | none => rw [h] at heq; rw [State.lookup_append_none heq, State.lookup_append_none h]
  | some w => rw [h] at heq; rw [State.lookup_append heq, State.lookup_append h]

theorem State.lookup_step_loanShr_append_congr
    {Ω₁ Ω₂ : State} {h₁ h₂ : Hole} {ℓ₁ ℓ₂ : Loan} {w : Val}
    (h₁_look : Ω₁.lookup h₁ = some (.loanShr ℓ₁ w))
    (h₂_look : Ω₂.lookup h₂ = some (.loanShr ℓ₂ w)) (vh : ValHole) :
    Ω₁.lookup ((h₁.step .loanShr).append vh) = Ω₂.lookup ((h₂.step .loanShr).append vh) :=
  State.lookup_append_congr (by simp [State.lookup, h₁_look, h₂_look]) vh

theorem State.lookup_step_loanShr_append
    {Ω : State} {h : Hole} {ℓ : Loan} {w : Val}
    (hlook : Ω.lookup h = some (.loanShr ℓ w)) (vh : ValHole) :
    Ω.lookup ((h.step .loanShr).append vh) = w.lookup vh := by
  have hstep : Ω.lookup (h.step .loanShr) = some w := by simp [State.lookup, hlook]
  exact State.lookup_append hstep vh

mutual
inductive Val.PathLiftIn : Val → Val → ValHole → ValHole → Prop where
  | of_path {w_l w_r : Val} {vh vh_l : ValHole}
      (h : Val.PathLift w_l w_r vh vh_l) :
      Val.PathLiftIn w_l w_r vh vh_l
  | step_loanShr {w_l w_r : Val} {vh vh_l : ValHole} {ℓ ℓ' : Loan} {v v' : Val}
      (h : Val.PathLiftIn w_l w_r vh vh_l)
      (hlook_r : w_r.lookup vh = some (.loanShr ℓ v))
      (hlook_l : w_l.lookup vh_l = some (.loanShr ℓ' v')) :
      Val.PathLiftIn w_l w_r (.step vh .loanShr) (.step vh_l .loanShr)
  | extra_loanShr {w_l w_r : Val} {vh vh_l : ValHole} {ℓ : Loan} {v : Val}
      (h : Val.PathLiftIn w_l w_r vh vh_l)
      (hlook_l : w_l.lookup vh_l = some (.loanShr ℓ v)) :
      Val.PathLiftIn w_l w_r vh (.step vh_l .loanShr)

inductive Val.PathLift : Val → Val → ValHole → ValHole → Prop where
  | here {w_l w_r : Val} :
      Val.PathLift w_l w_r .here .here
  | projPairFst {w_l w_r : Val} {vh vh_l : ValHole} {v₀ v₁ : Val} {v₀' v₁' : Val}
      (h : Val.PathLiftIn w_l w_r vh vh_l)
      (hlook_r : w_r.lookup vh = some (.pair v₀ v₁))
      (hlook_l : w_l.lookup vh_l = some (.pair v₀' v₁')) :
      Val.PathLift w_l w_r (.step vh .fst) (.step vh_l .fst)
  | projPairSnd {w_l w_r : Val} {vh vh_l : ValHole} {v₀ v₁ : Val} {v₀' v₁' : Val}
      (h : Val.PathLiftIn w_l w_r vh vh_l)
      (hlook_r : w_r.lookup vh = some (.pair v₀ v₁))
      (hlook_l : w_l.lookup vh_l = some (.pair v₀' v₁'))
      (hsz : v₀'.sizeof = v₀.sizeof) :
      Val.PathLift w_l w_r (.step vh .snd) (.step vh_l .snd)
  | projSumLeft {w_l w_r : Val} {vh vh_l : ValHole} {v : Val} {v' : Val} {τ : Ty}
      (h : Val.PathLiftIn w_l w_r vh vh_l)
      (hlook_r : w_r.lookup vh = some (.left v τ))
      (hlook_l : w_l.lookup vh_l = some (.left v' τ)) :
      Val.PathLift w_l w_r (.step vh .left) (.step vh_l .left)
  | projSumRight {w_l w_r : Val} {vh vh_l : ValHole} {v : Val} {v' : Val} {τ : Ty}
      (h : Val.PathLiftIn w_l w_r vh vh_l)
      (hlook_r : w_r.lookup vh = some (.right v τ))
      (hlook_l : w_l.lookup vh_l = some (.right v' τ)) :
      Val.PathLift w_l w_r (.step vh .right) (.step vh_l .right)
  | derefMutBorrow {w_l w_r : Val} {vh vh_l : ValHole} {ℓ ℓ' : Loan} {v v' : Val}
      (h : Val.PathLiftIn w_l w_r vh vh_l)
      (hlook_r : w_r.lookup vh = some (.borrowMut ℓ v))
      (hlook_l : w_l.lookup vh_l = some (.borrowMut ℓ' v')) :
      Val.PathLift w_l w_r (.step vh .borrowMut) (.step vh_l .borrowMut)
end

theorem Val.RPathLift.to_pathLift {w_l w_r : Val} {vh vh_l : ValHole} {u_r : Val}
    (hpl : Val.RPathLift w_l w_r vh vh_l)
    (hlook : w_r.lookup vh = some u_r)
    (hnot : ∀ vh' δ, vh = .step vh' δ → δ ≠ .loanShr) :
    Val.PathLift w_l w_r vh vh_l :=
  hpl.to_pathLift_gen
    Val.PathLiftIn.of_path
    Val.PathLiftIn.step_loanShr
    Val.PathLiftIn.extra_loanShr
    Val.PathLift.here
    Val.PathLift.projPairFst
    Val.PathLift.projPairSnd
    Val.PathLift.projSumLeft
    Val.PathLift.projSumRight
    Val.PathLift.derefMutBorrow
    hlook hnot

theorem ResolvePlaceIn.of_pathLiftIn_here
    {Ω_l : State} {p : Place} {h₀_l : Hole} {ℓ_l : Loan} {w_l v_r : Val} {vh_l : ValHole}
    (hres₀ : ResolvePlace Ω_l .imm p h₀_l)
    (hlook₀_l : Ω_l.lookup h₀_l = some (.loanShr ℓ_l w_l))
    (hlift : Val.PathLiftIn w_l v_r .here vh_l) :
    ResolvePlaceIn Ω_l .imm p ((h₀_l.step .loanShr).append vh_l) := by
  induction vh_l with
  | here =>
    cases hlift with
    | of_path h => cases h; exact .sharedLoan (.sub hres₀) hlook₀_l
  | step vh_l' δ ih =>
    cases hlift with
    | of_path h => cases h
    | extra_loanShr h hlook_l =>
      rw [Hole.append_step]
      have hlook_step : ∃ ℓ v, Ω_l.lookup ((h₀_l.step .loanShr).append vh_l') = some (.loanShr ℓ v) :=
        ⟨_, _, by rw [State.lookup_step_loanShr_append hlook₀_l, hlook_l]⟩
      obtain ⟨ℓ, v, h_eq⟩ := hlook_step
      exact .sharedLoan (ih h) h_eq

theorem ResolvePlaceIn.of_pathLiftIn_sub
    {Ω_l : State} {p : Place} {h₀_l : Hole} {ℓ_l : Loan} {w_l w_r : Val} {vh vh_l : ValHole}
    (hlift : ∀ vh_l', Val.PathLift w_l w_r vh vh_l' → ResolvePlace Ω_l .imm p ((h₀_l.step .loanShr).append vh_l'))
    (hlook₀_l : Ω_l.lookup h₀_l = some (.loanShr ℓ_l w_l))
    (hpath : Val.PathLiftIn w_l w_r vh vh_l)
    (hnotLoan : ∀ vh' δ, vh = .step vh' δ → δ ≠ .loanShr) :
    ResolvePlaceIn Ω_l .imm p ((h₀_l.step .loanShr).append vh_l) := by
  induction vh_l with
  | here =>
    cases hpath with
    | of_path h => exact .sub (hlift _ h)
  | step vh_l' δ ih =>
    cases hpath with
    | of_path h => exact .sub (hlift _ h)
    | step_loanShr _ hlook_r _ =>
      exfalso; exact hnotLoan _ _ rfl rfl
    | extra_loanShr h hlook_l =>
      rw [Hole.append_step]
      have hlook_step : ∃ ℓ v, Ω_l.lookup ((h₀_l.step .loanShr).append vh_l') = some (.loanShr ℓ v) :=
        ⟨_, _, by rw [State.lookup_step_loanShr_append hlook₀_l, hlook_l]⟩
      obtain ⟨ℓ, v, h_eq⟩ := hlook_step
      exact .sharedLoan (ih h) h_eq

theorem ResolvePlaceIn.of_pathLiftIn_step_loanShr
    {Ω_l : State} {p : Place} {h₀_l : Hole} {ℓ_l : Loan} {w_l w_r : Val} {vh vh_l : ValHole}
    (hlift : ∀ vh_l', Val.PathLiftIn w_l w_r vh vh_l' → ResolvePlaceIn Ω_l .imm p ((h₀_l.step .loanShr).append vh_l'))
    (hlook₀_l : Ω_l.lookup h₀_l = some (.loanShr ℓ_l w_l))
    (hpath : Val.PathLiftIn w_l w_r (.step vh .loanShr) vh_l) :
    ResolvePlaceIn Ω_l .imm p ((h₀_l.step .loanShr).append vh_l) := by
  induction vh_l with
  | here =>
    cases hpath with
    | of_path h => cases h
  | step vh_l' δ ih =>
    cases hpath with
    | of_path h => cases h
    | step_loanShr h hlook_r hlook_l =>
      rw [Hole.append_step]
      have hlook_step : ∃ ℓ v, Ω_l.lookup ((h₀_l.step .loanShr).append vh_l') = some (.loanShr ℓ v) :=
        ⟨_, _, by rw [State.lookup_step_loanShr_append hlook₀_l, hlook_l]⟩
      obtain ⟨ℓ, v, h_eq⟩ := hlook_step
      exact .sharedLoan (hlift vh_l' h) h_eq
    | extra_loanShr h hlook_l =>
      rw [Hole.append_step]
      have hlook_step : ∃ ℓ v, Ω_l.lookup ((h₀_l.step .loanShr).append vh_l') = some (.loanShr ℓ v) :=
        ⟨_, _, by rw [State.lookup_step_loanShr_append hlook₀_l, hlook_l]⟩
      obtain ⟨ℓ, v, h_eq⟩ := hlook_step
      exact .sharedLoan (ih h) h_eq

end LeanDev.LLBCSharp
