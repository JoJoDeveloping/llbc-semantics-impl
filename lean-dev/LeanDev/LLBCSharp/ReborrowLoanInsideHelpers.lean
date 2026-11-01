import LeanDev.LLBCSharp.HoleLemmas
import LeanDev.LLBCSharp.Simulation
import LeanDev.LLBCSharp.StateWF
import LeanDev.LLBCSharp.ReborrowClosureHelpers
import LeanDev.LLBCSharp.ReborrowSplitHelpers

namespace LeanDev.LLBCSharp

/-!
# Inside-Case Helpers for `sharedBorrow_reborrowSharedLoan`

Provides:
0. Self-contained path-lifting relation `Val.RPathLift`, `Val.RPathLift.to_pathLift_gen`,
   and borrow-rewrite / inner-loan update path-lifting lemmas.
1. Synchronized path-lifting relations `SharedReborrowSyncFresh` and `SharedReborrowSyncKeep`
   connecting `Val.RPathLift` (both direct and via an inner `.loanShr`) with the exact left-hand
   value hole `vh_l` used by the reuse, wrap, and split-loan closures.
2. Post-state `ValStateRel` constructors for `StateRel.reborrowSharedLoan` across all inside-`v_fresh`
   and inside-`v_keep` branches (reuse, direct wrap, symbolic plain-value wrap, and loan split).
3. Unified inside-case resolution and step theorems for `sharedBorrow_reborrowSharedLoan`.
-/

/-! ## Section 0: Path-Lifting & Borrow-Rewrite Infrastructure -/

private theorem SharedReborrowVal.sizeof_keep {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω v v_k v_f splits) :
    v_k.sizeof = v.sizeof := by
  induction h with
  | lit _ | borrowShr _ | sym _ _ _ _ => rfl
  | left _ _ ih | right _ _ ih => simp [Val.sizeof, ih]
  | pair _ _ _ ih1 ih2 => simp [Val.sizeof, ih1, ih2]
  | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    simpa [Val.sizeof] using ih

private theorem SharedReborrowVal.sizeof_fresh {Ω : State} {v v_k v_f : Val}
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

private theorem Val.canTakeImmBor_of_isPlainVal_priv {v : Val} (h : v.isPlainVal = Bool.true) :
    v.canTakeImmBor = Bool.true := by
  induction v <;> simp_all [Val.isPlainVal, Val.canTakeImmBor]

private theorem SharedReborrowVal.canTakeImmBor_keep {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω v v_k v_f splits) :
    v_k.canTakeImmBor = v.canTakeImmBor := by
  induction h with
  | lit _ | borrowShr _ | sym _ _ _ _ => rfl
  | left _ _ ih | right _ _ ih => simpa [Val.canTakeImmBor] using ih
  | pair _ _ _ ih1 ih2 => simp [Val.canTakeImmBor, ih1, ih2]
  | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    simpa [Val.canTakeImmBor] using ih

private theorem SharedReborrowVal.canTakeImmBor_fresh {Ω : State} {v v_k v_f : Val}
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

private theorem Hole.ValHole.prepend_here_eq (δ : ValStep) :
    Hole.ValHole.prepend δ .here = .step .here δ := rfl

private theorem Hole.ValHole.prepend_step_eq (δ₀ : ValStep) (vh : ValHole) (δ : ValStep) :
    Hole.ValHole.prepend δ₀ (.step vh δ) = .step (Hole.ValHole.prepend δ₀ vh) δ := rfl

private theorem Hole.ValHole.prepend_inj {δ₁ δ₂ : ValStep} {vh₁ vh₂ : ValHole}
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

private theorem ValHole.here_append_eq (vh : ValHole) :
    ValHole.here.append vh = vh := by
  induction vh with
  | here => rfl
  | step vh δ ih => simp [ValHole.append, ih]

private theorem ValHole.prepend_append_eq (δ₀ : ValStep) (vh₁ vh₂ : ValHole) :
    (Hole.ValHole.prepend δ₀ vh₁).append vh₂ = Hole.ValHole.prepend δ₀ (vh₁.append vh₂) := by
  induction vh₂ with
  | here => rfl
  | step vh₂ δ ih => simp [ValHole.append, Hole.ValHole.prepend, ih]

private theorem ValHole.step_here_append (δ₀ : ValStep) (vh : ValHole) :
    (ValHole.step .here δ₀).append vh = Hole.ValHole.prepend δ₀ vh := by
  rw [← Hole.ValHole.prepend_here_eq, ValHole.prepend_append_eq, ValHole.here_append_eq]

private theorem ValHole.prepend_step_append (δ₀ : ValStep) (vh₁ : ValHole) (δ : ValStep) (vh₂ : ValHole) :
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

private inductive Val.BorrowRewrite : Val → Val → Prop where
  | lit (l : Lit) : Val.BorrowRewrite (.lit l) (.lit l)
  | borrowShr (ℓ₁ ℓ₂ : Loan) : Val.BorrowRewrite (.borrowShr ℓ₁) (.borrowShr ℓ₂)
  | borrowRes (ℓ₁ ℓ₂ : Loan) : Val.BorrowRewrite (.borrowRes ℓ₁) (.borrowRes ℓ₂)
  | sym (σ : SymId) (τ : Ty) : Val.BorrowRewrite (.sym σ τ) (.sym σ τ)
  | bot (τ : Ty) : Val.BorrowRewrite (.bot τ) (.bot τ)
  | loanMut (ℓ : Loan) (τ : Ty) : Val.BorrowRewrite (.loanMut ℓ τ) (.loanMut ℓ τ)
  | ignored (τ : Ty) : Val.BorrowRewrite (.ignored τ) (.ignored τ)
  | left (τ : Ty) {v₁ v₂ : Val} :
      Val.BorrowRewrite v₁ v₂ → Val.BorrowRewrite (.left v₁ τ) (.left v₂ τ)
  | right (τ : Ty) {v₁ v₂ : Val} :
      Val.BorrowRewrite v₁ v₂ → Val.BorrowRewrite (.right v₁ τ) (.right v₂ τ)
  | pair {a₁ b₁ a₂ b₂ : Val} :
      Val.BorrowRewrite a₁ a₂ → Val.BorrowRewrite b₁ b₂ →
      Val.BorrowRewrite (.pair a₁ b₁) (.pair a₂ b₂)
  | borrowMut (ℓ : Loan) {v₁ v₂ : Val} :
      Val.BorrowRewrite v₁ v₂ → Val.BorrowRewrite (.borrowMut ℓ v₁) (.borrowMut ℓ v₂)
  | loanShr (ℓ : Loan) {v₁ v₂ : Val} :
      Val.BorrowRewrite v₁ v₂ → Val.BorrowRewrite (.loanShr ℓ v₁) (.loanShr ℓ v₂)

private theorem Val.BorrowRewrite.refl (v : Val) : Val.BorrowRewrite v v := by
  induction v with
  | lit l => exact .lit l
  | borrowShr ℓ => exact .borrowShr ℓ ℓ
  | borrowRes ℓ => exact .borrowRes ℓ ℓ
  | sym σ τ => exact .sym σ τ
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ
  | left _ τ ih => exact .left τ ih
  | right _ τ ih => exact .right τ ih
  | pair _ _ ih₁ ih₂ => exact .pair ih₁ ih₂
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih

private theorem Val.BorrowRewrite.symm {v₁ v₂ : Val} (h : Val.BorrowRewrite v₁ v₂) :
    Val.BorrowRewrite v₂ v₁ := by
  induction h with
  | lit l => exact .lit l
  | borrowShr ℓ₁ ℓ₂ => exact .borrowShr ℓ₂ ℓ₁
  | borrowRes ℓ₁ ℓ₂ => exact .borrowRes ℓ₂ ℓ₁
  | sym σ τ => exact .sym σ τ
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | pair _ _ ih₁ ih₂ => exact .pair ih₁ ih₂
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih

private theorem Val.BorrowRewrite.trans {v₁ v₂ v₃ : Val}
    (h₁ : Val.BorrowRewrite v₁ v₂) (h₂ : Val.BorrowRewrite v₂ v₃) :
    Val.BorrowRewrite v₁ v₃ := by
  induction h₁ generalizing v₃ with
  | lit _ | sym _ _ | bot _ | loanMut _ _ | ignored _ => exact h₂
  | borrowShr ℓ₁ _ =>
    cases h₂ with
    | borrowShr _ ℓ₃ => exact .borrowShr ℓ₁ ℓ₃
  | borrowRes ℓ₁ _ =>
    cases h₂ with
    | borrowRes _ ℓ₃ => exact .borrowRes ℓ₁ ℓ₃
  | left τ _ ih =>
    cases h₂ with
    | left _ h₂' => exact .left τ (ih h₂')
  | right τ _ ih =>
    cases h₂ with
    | right _ h₂' => exact .right τ (ih h₂')
  | pair _ _ ih₁ ih₂ =>
    cases h₂ with
    | pair h₂a h₂b => exact .pair (ih₁ h₂a) (ih₂ h₂b)
  | borrowMut ℓ _ ih =>
    cases h₂ with
    | borrowMut _ h₂' => exact .borrowMut ℓ (ih h₂')
  | loanShr ℓ _ ih =>
    cases h₂ with
    | loanShr _ h₂' => exact .loanShr ℓ (ih h₂')

private theorem Val.BorrowRewrite.sizeof_eq {v₁ v₂ : Val} (h : Val.BorrowRewrite v₁ v₂) :
    v₁.sizeof = v₂.sizeof := by
  induction h with
  | lit _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | bot _ | loanMut _ _ | ignored _ => rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simp [Val.sizeof, ih]
  | pair _ _ ih₁ ih₂ =>
    simp [Val.sizeof, ih₁, ih₂]

private theorem Val.BorrowRewrite.canTakeImmBor_eq {v₁ v₂ : Val} (h : Val.BorrowRewrite v₁ v₂) :
    v₁.canTakeImmBor = v₂.canTakeImmBor := by
  induction h with
  | lit _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | bot _ | loanMut _ _ | ignored _ => rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [Val.canTakeImmBor] using ih
  | pair _ _ ih₁ ih₂ =>
    simp [Val.canTakeImmBor, ih₁, ih₂]

private theorem Val.BorrowRewrite.loanShr_inv_right {v₁ w₂ : Val} {ℓ : Loan}
    (h : Val.BorrowRewrite v₁ (.loanShr ℓ w₂)) :
    ∃ w₁, v₁ = .loanShr ℓ w₁ ∧ Val.BorrowRewrite w₁ w₂ := by
  cases h with
  | loanShr _ h' => exact ⟨_, rfl, h'⟩

private theorem Val.BorrowRewrite.loanShr_inv_left {w₁ v₂ : Val} {ℓ : Loan}
    (h : Val.BorrowRewrite (.loanShr ℓ w₁) v₂) :
    ∃ w₂, v₂ = .loanShr ℓ w₂ ∧ Val.BorrowRewrite w₁ w₂ := by
  cases h with
  | loanShr _ h' => exact ⟨_, rfl, h'⟩

private theorem Val.BorrowRewrite.lookup_right {v₁ v₂ : Val} (h : Val.BorrowRewrite v₁ v₂)
    {vh : ValHole} {u₂ : Val} (hlook₂ : v₂.lookup vh = some u₂) :
    ∃ u₁, v₁.lookup vh = some u₁ ∧ Val.BorrowRewrite u₁ u₂ := by
  induction h generalizing vh u₂ with
  | lit l =>
    obtain ⟨rfl, rfl⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_lit l) hlook₂
    exact ⟨.lit l, rfl, .lit l⟩
  | borrowShr ℓ₁ ℓ₂ =>
    obtain ⟨rfl, rfl⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ₂) hlook₂
    exact ⟨.borrowShr ℓ₁, rfl, .borrowShr ℓ₁ ℓ₂⟩
  | borrowRes ℓ₁ ℓ₂ =>
    obtain ⟨rfl, rfl⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowRes ℓ₂) hlook₂
    exact ⟨.borrowRes ℓ₁, rfl, .borrowRes ℓ₁ ℓ₂⟩
  | sym σ τ =>
    obtain ⟨rfl, rfl⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_sym σ τ) hlook₂
    exact ⟨.sym σ τ, rfl, .sym σ τ⟩
  | bot τ =>
    obtain ⟨rfl, rfl⟩ := Val.lookup_eq_of_isAtomic Val.isAtomic_bot hlook₂
    exact ⟨.bot τ, rfl, .bot τ⟩
  | loanMut ℓ τ =>
    obtain ⟨rfl, rfl⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_loanMut ℓ) hlook₂
    exact ⟨.loanMut ℓ τ, rfl, .loanMut ℓ τ⟩
  | ignored τ =>
    obtain ⟨rfl, rfl⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_ignored τ) hlook₂
    exact ⟨.ignored τ, rfl, .ignored τ⟩
  | left τ h' ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook₂; subst hlook₂
      exact ⟨_, rfl, .left τ h'⟩
    · rw [Val.lookup_prepend] at hlook₂ ⊢
      cases δ₀ <;> simp [Val.lookup] at hlook₂ ⊢
      exact ih hlook₂
  | right τ h' ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook₂; subst hlook₂
      exact ⟨_, rfl, .right τ h'⟩
    · rw [Val.lookup_prepend] at hlook₂ ⊢
      cases δ₀ <;> simp [Val.lookup] at hlook₂ ⊢
      exact ih hlook₂
  | pair h₁ h₂ ih₁ ih₂ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook₂; subst hlook₂
      exact ⟨_, rfl, .pair h₁ h₂⟩
    · rw [Val.lookup_prepend] at hlook₂ ⊢
      cases δ₀ <;> simp [Val.lookup] at hlook₂ ⊢
      · exact ih₁ hlook₂
      · exact ih₂ hlook₂
  | borrowMut ℓ h' ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook₂; subst hlook₂
      exact ⟨_, rfl, .borrowMut ℓ h'⟩
    · rw [Val.lookup_prepend] at hlook₂ ⊢
      cases δ₀ <;> simp [Val.lookup] at hlook₂ ⊢
      exact ih hlook₂
  | loanShr ℓ h' ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook₂; subst hlook₂
      exact ⟨_, rfl, .loanShr ℓ h'⟩
    · rw [Val.lookup_prepend] at hlook₂ ⊢
      cases δ₀ <;> simp [Val.lookup] at hlook₂ ⊢
      exact ih hlook₂

private theorem Val.BorrowRewrite.pathLift_right {v v₁ v₂ : Val} {vh vh_l : ValHole}
    (hrew : Val.BorrowRewrite v₁ v₂) (hpl : Val.RPathLift v v₁ vh vh_l) :
    Val.RPathLift v v₂ vh vh_l := by
  induction hpl generalizing v₂ with
  | here => exact .here
  | dropLoanShr hne _ ih => exact .dropLoanShr hne (ih hrew)
  | fst _ ih =>
    cases hrew with
    | pair h₁ _ => exact .fst (ih h₁)
  | snd hsz _ ih =>
    cases hrew with
    | pair h₁ h₂ => exact .snd (hsz.trans h₁.sizeof_eq) (ih h₂)
  | left _ ih =>
    cases hrew with
    | left _ h₁ => exact .left (ih h₁)
  | right _ ih =>
    cases hrew with
    | right _ h₁ => exact .right (ih h₁)
  | borrowMut _ ih =>
    cases hrew with
    | borrowMut _ h₁ => exact .borrowMut (ih h₁)
  | loanShr _ ih =>
    cases hrew with
    | loanShr _ h₁ => exact .loanShr (ih h₁)

private theorem Val.BorrowRewrite.of_update_right {v₁ u₁ u₂ v₂ : Val} {vh : ValHole}
    (hlook : v₁.lookup vh = some u₁) (hupd : v₁.update vh u₂ = some v₂)
    (hu : Val.BorrowRewrite u₁ u₂) :
    Val.BorrowRewrite v₁ v₂ := by
  induction vh generalizing u₁ u₂ v₂ with
  | here =>
    simp [Val.lookup, Val.update] at hlook hupd
    subst hlook hupd
    exact hu
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> simp only [Val.update] at hupd
    · split at hlook <;> try contradiction
      rename_i a b hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.pair hu (.refl b))
    · split at hlook <;> try contradiction
      rename_i a b hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.pair (.refl a) hu)
    · split at hlook <;> try contradiction
      rename_i a τ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.left τ hu)
    · split at hlook <;> try contradiction
      rename_i a τ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.right τ hu)
    · split at hlook <;> try contradiction
      rename_i ℓ a hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.borrowMut ℓ hu)
    · split at hlook <;> try contradiction
      rename_i ℓ a hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.loanShr ℓ hu)

private theorem RewriteBorrowShr.lookup_borrowRewrite_forward
    {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State} {h : Hole} {v₁ : Val}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hlook₁ : Ω₁.lookup h = some v₁) :
    ∃ v₂, Ω₂.lookup h = some v₂ ∧ Val.BorrowRewrite v₁ v₂ := by
  induction hrew with
  | refl => exact ⟨v₁, hlook₁, .refl v₁⟩
  | @step Ω_a Ω_b h_b _ hlook_b hupd_b _ ih =>
    obtain ⟨v_a, hlook_a, hrew_a⟩ := ih
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_b (Val.isAtomic_borrowShr ℓ₀) hlook_a with
      ⟨vh, rfl⟩ | hdisj
    · obtain ⟨v_b, hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_a vh hupd_b
      have hlook_vh : v_a.lookup vh = some (.borrowShr ℓ₀) := by
        rw [← State.lookup_append hlook_a vh]; exact hlook_b
      exact ⟨v_b, State.lookup_of_update hΩ_upd,
        hrew_a.trans (.of_update_right hlook_vh hv_upd (.borrowShr ℓ₀ ℓ₁))⟩
    · exact ⟨v_a, by rw [State.lookup_of_update_disjoint hdisj hupd_b, hlook_a], hrew_a⟩

private theorem RewriteBorrowShr.lookup_borrowRewrite_back
    {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State} {h : Hole} {v₂ : Val}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hlook₂ : Ω₂.lookup h = some v₂) :
    ∃ v₁, Ω₁.lookup h = some v₁ ∧ Val.BorrowRewrite v₁ v₂ := by
  induction hrew generalizing v₂ with
  | refl => exact ⟨v₂, hlook₂, .refl v₂⟩
  | @step Ω_a Ω_b h_b _ hlook_b hupd_b huniq_b ih =>
    have hlook_b' := State.lookup_of_update hupd_b
    have hinv : Ω_b.update h_b (.borrowShr ℓ₀) = some Ω_a :=
      (State.update_idem hupd_b (.borrowShr ℓ₀)).trans
        (State.update_self_of_lookup_uniqueAbsIn huniq_b hlook_b)
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_b' (Val.isAtomic_borrowShr ℓ₁) hlook₂ with
      ⟨vh, rfl⟩ | hdisj
    · obtain ⟨v_a, hv_upd, hΩ_upd⟩ := State.update_append_inv hlook₂ vh hinv
      have hlook_vh : v₂.lookup vh = some (.borrowShr ℓ₁) := by
        rw [← State.lookup_append hlook₂ vh]; exact hlook_b'
      have hrew_ba : Val.BorrowRewrite v₂ v_a :=
        .of_update_right hlook_vh hv_upd (.borrowShr ℓ₁ ℓ₀)
      obtain ⟨v₁, hlook₁, hrew₁⟩ := ih (State.lookup_of_update hΩ_upd)
      exact ⟨v₁, hlook₁, hrew₁.trans hrew_ba.symm⟩
    · obtain ⟨v₁, hlook₁, hrew₁⟩ := ih (by rw [State.lookup_of_update_disjoint hdisj hinv, hlook₂])
      exact ⟨v₁, hlook₁, hrew₁⟩

private theorem RewriteBorrowShrRes.lookup_borrowRewrite_forward
    {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State} {h : Hole} {v₁ : Val}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hlook₁ : Ω₁.lookup h = some v₁) :
    ∃ v₂, Ω₂.lookup h = some v₂ ∧ Val.BorrowRewrite v₁ v₂ := by
  induction hrew with
  | refl => exact ⟨v₁, hlook₁, .refl v₁⟩
  | @stepShr Ω_a Ω_b h_b _ hlook_b hupd_b _ ih =>
    obtain ⟨v_a, hlook_a, hrew_a⟩ := ih
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_b (Val.isAtomic_borrowShr ℓ₀) hlook_a with
      ⟨vh, rfl⟩ | hdisj
    · obtain ⟨v_b, hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_a vh hupd_b
      have hlook_vh : v_a.lookup vh = some (.borrowShr ℓ₀) := by
        rw [← State.lookup_append hlook_a vh]; exact hlook_b
      exact ⟨v_b, State.lookup_of_update hΩ_upd,
        hrew_a.trans (.of_update_right hlook_vh hv_upd (.borrowShr ℓ₀ ℓ₁))⟩
    · exact ⟨v_a, by rw [State.lookup_of_update_disjoint hdisj hupd_b, hlook_a], hrew_a⟩
  | @stepRes Ω_a Ω_b h_b _ hlook_b hupd_b _ ih =>
    obtain ⟨v_a, hlook_a, hrew_a⟩ := ih
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_b (Val.isAtomic_borrowRes ℓ₀) hlook_a with
      ⟨vh, rfl⟩ | hdisj
    · obtain ⟨v_b, hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_a vh hupd_b
      have hlook_vh : v_a.lookup vh = some (.borrowRes ℓ₀) := by
        rw [← State.lookup_append hlook_a vh]; exact hlook_b
      exact ⟨v_b, State.lookup_of_update hΩ_upd,
        hrew_a.trans (.of_update_right hlook_vh hv_upd (.borrowRes ℓ₀ ℓ₁))⟩
    · exact ⟨v_a, by rw [State.lookup_of_update_disjoint hdisj hupd_b, hlook_a], hrew_a⟩

private theorem RewriteBorrowShrRes.lookup_borrowRewrite_back
    {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State} {h : Hole} {v₂ : Val}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hlook₂ : Ω₂.lookup h = some v₂) :
    ∃ v₁, Ω₁.lookup h = some v₁ ∧ Val.BorrowRewrite v₁ v₂ := by
  induction hrew generalizing v₂ with
  | refl => exact ⟨v₂, hlook₂, .refl v₂⟩
  | @stepShr Ω_a Ω_b h_b _ hlook_b hupd_b huniq_b ih =>
    have hlook_b' := State.lookup_of_update hupd_b
    have hinv : Ω_b.update h_b (.borrowShr ℓ₀) = some Ω_a :=
      (State.update_idem hupd_b (.borrowShr ℓ₀)).trans
        (State.update_self_of_lookup_uniqueAbsIn huniq_b hlook_b)
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_b' (Val.isAtomic_borrowShr ℓ₁) hlook₂ with
      ⟨vh, rfl⟩ | hdisj
    · obtain ⟨v_a, hv_upd, hΩ_upd⟩ := State.update_append_inv hlook₂ vh hinv
      have hlook_vh : v₂.lookup vh = some (.borrowShr ℓ₁) := by
        rw [← State.lookup_append hlook₂ vh]; exact hlook_b'
      have hrew_ba : Val.BorrowRewrite v₂ v_a :=
        .of_update_right hlook_vh hv_upd (.borrowShr ℓ₁ ℓ₀)
      obtain ⟨v₁, hlook₁, hrew₁⟩ := ih (State.lookup_of_update hΩ_upd)
      exact ⟨v₁, hlook₁, hrew₁.trans hrew_ba.symm⟩
    · obtain ⟨v₁, hlook₁, hrew₁⟩ := ih (by rw [State.lookup_of_update_disjoint hdisj hinv, hlook₂])
      exact ⟨v₁, hlook₁, hrew₁⟩
  | @stepRes Ω_a Ω_b h_b _ hlook_b hupd_b huniq_b ih =>
    have hlook_b' := State.lookup_of_update hupd_b
    have hinv : Ω_b.update h_b (.borrowRes ℓ₀) = some Ω_a :=
      (State.update_idem hupd_b (.borrowRes ℓ₀)).trans
        (State.update_self_of_lookup_uniqueAbsIn huniq_b hlook_b)
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_b' (Val.isAtomic_borrowRes ℓ₁) hlook₂ with
      ⟨vh, rfl⟩ | hdisj
    · obtain ⟨v_a, hv_upd, hΩ_upd⟩ := State.update_append_inv hlook₂ vh hinv
      have hlook_vh : v₂.lookup vh = some (.borrowRes ℓ₁) := by
        rw [← State.lookup_append hlook₂ vh]; exact hlook_b'
      have hrew_ba : Val.BorrowRewrite v₂ v_a :=
        .of_update_right hlook_vh hv_upd (.borrowRes ℓ₁ ℓ₀)
      obtain ⟨v₁, hlook₁, hrew₁⟩ := ih (State.lookup_of_update hΩ_upd)
      exact ⟨v₁, hlook₁, hrew₁.trans hrew_ba.symm⟩
    · obtain ⟨v₁, hlook₁, hrew₁⟩ := ih (by rw [State.lookup_of_update_disjoint hdisj hinv, hlook₂])
      exact ⟨v₁, hlook₁, hrew₁⟩

private theorem RewriteBorrowShrList.lookup_borrowRewrite_forward
    {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State} {h : Hole} {v₁ : Val}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂)
    (hlook₁ : Ω₁.lookup h = some v₁) :
    ∃ v₂, Ω₂.lookup h = some v₂ ∧ Val.BorrowRewrite v₁ v₂ := by
  induction hrew generalizing v₁ with
  | nil _ => exact ⟨v₁, hlook₁, .refl v₁⟩
  | cons hstep _ ih =>
    obtain ⟨v_mid, hlook_mid, hrew_mid⟩ := hstep.lookup_borrowRewrite_forward hlook₁
    obtain ⟨v₂, hlook₂, hrew₂⟩ := ih hlook_mid
    exact ⟨v₂, hlook₂, hrew_mid.trans hrew₂⟩

private theorem RewriteBorrowShrList.lookup_borrowRewrite_back
    {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State} {h : Hole} {v₂ : Val}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂)
    (hlook₂ : Ω₂.lookup h = some v₂) :
    ∃ v₁, Ω₁.lookup h = some v₁ ∧ Val.BorrowRewrite v₁ v₂ := by
  induction hrew generalizing v₂ with
  | nil _ => exact ⟨v₂, hlook₂, .refl v₂⟩
  | cons hstep _ ih =>
    obtain ⟨v_mid, hlook_mid, hrew_mid⟩ := ih hlook₂
    obtain ⟨v₁, hlook₁, hrew₁⟩ := hstep.lookup_borrowRewrite_back hlook_mid
    exact ⟨v₁, hlook₁, hrew₁.trans hrew_mid⟩

private theorem Hole.step_append_eq_step_append_iff {h₁ h₂ : Hole} {δ₁ δ₂ : ValStep} {vh₁ vh₂ : ValHole}
    (heq : (h₁.step δ₁).append vh₁ = (h₂.step δ₂).append vh₂) :
    (h₁ = h₂ ∧ δ₁ = δ₂ ∧ vh₁ = vh₂) ∨
    (∃ vh₀, h₂ = (h₁.step δ₁).append vh₀ ∧ vh₁ = (vh₀.step δ₂).append vh₂) ∨
    (∃ vh₀, h₁ = (h₂.step δ₂).append vh₀ ∧ vh₂ = (vh₀.step δ₁).append vh₁) := by
  induction vh₁ generalizing vh₂ with
  | here =>
    cases vh₂ with
    | here =>
      simp only [Hole.append_here, Hole.step.injEq] at heq
      exact Or.inl ⟨heq.1, heq.2, rfl⟩
    | step vh₂' δ =>
      simp only [Hole.append_here, Hole.append_step, Hole.step.injEq] at heq
      rcases heq with ⟨rfl, hδ⟩
      subst hδ
      exact Or.inr (Or.inr ⟨vh₂', rfl, rfl⟩)
  | step vh₁' δ ih =>
    cases vh₂ with
    | here =>
      simp only [Hole.append_here, Hole.append_step, Hole.step.injEq] at heq
      rcases heq with ⟨h₂_eq, rfl⟩
      exact Or.inr (Or.inl ⟨vh₁', h₂_eq.symm, rfl⟩)
    | step vh₂' δ' =>
      simp only [Hole.append_step, Hole.step.injEq] at heq
      rcases heq with ⟨heq', rfl⟩
      rcases ih heq' with ⟨rfl, rfl, rfl⟩ | ⟨vh₀, h₂_eq, rfl⟩ | ⟨vh₀, h₁_eq, rfl⟩
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨vh₀, h₂_eq, rfl⟩)
      · exact Or.inr (Or.inr ⟨vh₀, h₁_eq, rfl⟩)

theorem Val.RPathLift.of_update_loanShr_inside
    {w_l w₁ v v_upd : Val} {vh_loan vh_in vh_in_l : ValHole} {ℓ₀ ℓ_upd : Loan}
    (hlook_loan : w_l.lookup vh_loan = some (.loanShr ℓ₀ v))
    (hupd_loan : w_l.update vh_loan (.loanShr ℓ_upd v_upd) = some w₁)
    (hpl_in : Val.RPathLift v v_upd vh_in vh_in_l) :
    Val.RPathLift w_l w₁ ((vh_loan.step .loanShr).append vh_in)
      ((vh_loan.step .loanShr).append vh_in_l) := by
  induction w_l generalizing vh_loan w₁ with
  | lit l =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_lit l) hlook_loan
    cases hEq
  | borrowShr ℓ =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ) hlook_loan
    cases hEq
  | borrowRes ℓ =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowRes ℓ) hlook_loan
    cases hEq
  | sym σ τ =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_sym σ τ) hlook_loan
    cases hEq
  | bot τ =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic Val.isAtomic_bot hlook_loan
    cases hEq
  | loanMut ℓ τ =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_loanMut ℓ) hlook_loan
    cases hEq
  | ignored τ =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_ignored τ) hlook_loan
    cases hEq
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh_loan with rfl | ⟨δ₀, vh_loan', rfl⟩
    · simp [Val.lookup] at hlook_loan
    · rw [Val.lookup_prepend] at hlook_loan
      rw [Val.update_prepend] at hupd_loan
      cases δ₀ <;> simp [Val.lookup] at hlook_loan hupd_loan
      · obtain ⟨a', ha_upd, rfl⟩ := hupd_loan
        rw [ValHole.prepend_step_append, ValHole.prepend_step_append]
        exact .fst (iha hlook_loan ha_upd)
      · obtain ⟨b', hb_upd, rfl⟩ := hupd_loan
        rw [ValHole.prepend_step_append, ValHole.prepend_step_append]
        exact .snd rfl (ihb hlook_loan hb_upd)
  | left a τ ih =>
    rcases Hole.ValHole.cases_head vh_loan with rfl | ⟨δ₀, vh_loan', rfl⟩
    · simp [Val.lookup] at hlook_loan
    · rw [Val.lookup_prepend] at hlook_loan
      rw [Val.update_prepend] at hupd_loan
      cases δ₀ <;> simp [Val.lookup] at hlook_loan hupd_loan
      obtain ⟨a', ha_upd, rfl⟩ := hupd_loan
      rw [ValHole.prepend_step_append, ValHole.prepend_step_append]
      exact .left (ih hlook_loan ha_upd)
  | right a τ ih =>
    rcases Hole.ValHole.cases_head vh_loan with rfl | ⟨δ₀, vh_loan', rfl⟩
    · simp [Val.lookup] at hlook_loan
    · rw [Val.lookup_prepend] at hlook_loan
      rw [Val.update_prepend] at hupd_loan
      cases δ₀ <;> simp [Val.lookup] at hlook_loan hupd_loan
      obtain ⟨a', ha_upd, rfl⟩ := hupd_loan
      rw [ValHole.prepend_step_append, ValHole.prepend_step_append]
      exact .right (ih hlook_loan ha_upd)
  | borrowMut ℓ a ih =>
    rcases Hole.ValHole.cases_head vh_loan with rfl | ⟨δ₀, vh_loan', rfl⟩
    · simp [Val.lookup] at hlook_loan
    · rw [Val.lookup_prepend] at hlook_loan
      rw [Val.update_prepend] at hupd_loan
      cases δ₀ <;> simp [Val.lookup] at hlook_loan hupd_loan
      obtain ⟨a', ha_upd, rfl⟩ := hupd_loan
      rw [ValHole.prepend_step_append, ValHole.prepend_step_append]
      exact .borrowMut (ih hlook_loan ha_upd)
  | loanShr ℓ a ih =>
    rcases Hole.ValHole.cases_head vh_loan with rfl | ⟨δ₀, vh_loan', rfl⟩
    · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hlook_loan
      rcases hlook_loan with ⟨rfl, rfl⟩
      simp only [Val.update, Option.some.injEq] at hupd_loan
      subst hupd_loan
      simp only [ValHole.step_here_append]
      exact .loanShr hpl_in
    · rw [Val.lookup_prepend] at hlook_loan
      rw [Val.update_prepend] at hupd_loan
      cases δ₀ <;> simp [Val.lookup] at hlook_loan hupd_loan
      obtain ⟨a', ha_upd, rfl⟩ := hupd_loan
      rw [ValHole.prepend_step_append, ValHole.prepend_step_append]
      exact .loanShr (ih hlook_loan ha_upd)

theorem Val.RPathLift.of_update_loanShr_not_inside
    {w_l w₁ v v_upd u₁ : Val} {vh_loan vh : ValHole} {ℓ₀ ℓ_upd : Loan}
    (hlook_loan : w_l.lookup vh_loan = some (.loanShr ℓ₀ v))
    (hupd_loan : w_l.update vh_loan (.loanShr ℓ_upd v_upd) = some w₁)
    (hsz : v_upd.sizeof = v.sizeof)
    (hlook_vh : w₁.lookup vh = some u₁)
    (hnot_in : ∀ vh_rest, vh ≠ (vh_loan.step .loanShr).append vh_rest) :
    Val.RPathLift w_l w₁ vh vh := by
  induction w_l generalizing vh_loan w₁ vh u₁ with
  | lit l =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_lit l) hlook_loan
    cases hEq
  | borrowShr ℓ =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ) hlook_loan
    cases hEq
  | borrowRes ℓ =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowRes ℓ) hlook_loan
    cases hEq
  | sym σ τ =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_sym σ τ) hlook_loan
    cases hEq
  | bot τ =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic Val.isAtomic_bot hlook_loan
    cases hEq
  | loanMut ℓ τ =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_loanMut ℓ) hlook_loan
    cases hEq
  | ignored τ =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_ignored τ) hlook_loan
    cases hEq
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh_loan with rfl | ⟨δ_loan, vh_loan', rfl⟩
    · simp [Val.lookup] at hlook_loan
    · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · exact .here
      · rw [Val.lookup_prepend] at hlook_loan hlook_vh
        rw [Val.update_prepend] at hupd_loan
        cases δ_loan <;> simp [Val.lookup] at hlook_loan hupd_loan
        · obtain ⟨a', ha_upd, rfl⟩ := hupd_loan
          cases δ <;> simp [Val.lookup] at hlook_vh
          · refine .fst (iha hlook_loan ha_upd hlook_vh fun vh_rest heq => hnot_in vh_rest ?_)
            rw [heq, ValHole.prepend_step_append]
          · have hsz_a : a.sizeof = a'.sizeof :=
              (Val.update_sizeof_eq hlook_loan ha_upd (by simpa [Val.sizeof] using hsz)).symm
            exact .snd hsz_a (Val.RPathLift.refl hlook_vh)
        · obtain ⟨b', hb_upd, rfl⟩ := hupd_loan
          cases δ <;> simp [Val.lookup] at hlook_vh
          · exact .fst (Val.RPathLift.refl hlook_vh)
          · refine .snd rfl (ihb hlook_loan hb_upd hlook_vh fun vh_rest heq => hnot_in vh_rest ?_)
            rw [heq, ValHole.prepend_step_append]
  | left a τ ih =>
    rcases Hole.ValHole.cases_head vh_loan with rfl | ⟨δ_loan, vh_loan', rfl⟩
    · simp [Val.lookup] at hlook_loan
    · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · exact .here
      · rw [Val.lookup_prepend] at hlook_loan hlook_vh
        rw [Val.update_prepend] at hupd_loan
        cases δ_loan <;> simp [Val.lookup] at hlook_loan hupd_loan
        obtain ⟨a', ha_upd, rfl⟩ := hupd_loan
        cases δ <;> simp [Val.lookup] at hlook_vh
        refine .left (ih hlook_loan ha_upd hlook_vh fun vh_rest heq => hnot_in vh_rest ?_)
        rw [heq, ValHole.prepend_step_append]
  | right a τ ih =>
    rcases Hole.ValHole.cases_head vh_loan with rfl | ⟨δ_loan, vh_loan', rfl⟩
    · simp [Val.lookup] at hlook_loan
    · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · exact .here
      · rw [Val.lookup_prepend] at hlook_loan hlook_vh
        rw [Val.update_prepend] at hupd_loan
        cases δ_loan <;> simp [Val.lookup] at hlook_loan hupd_loan
        obtain ⟨a', ha_upd, rfl⟩ := hupd_loan
        cases δ <;> simp [Val.lookup] at hlook_vh
        refine .right (ih hlook_loan ha_upd hlook_vh fun vh_rest heq => hnot_in vh_rest ?_)
        rw [heq, ValHole.prepend_step_append]
  | borrowMut ℓ a ih =>
    rcases Hole.ValHole.cases_head vh_loan with rfl | ⟨δ_loan, vh_loan', rfl⟩
    · simp [Val.lookup] at hlook_loan
    · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · exact .here
      · rw [Val.lookup_prepend] at hlook_loan hlook_vh
        rw [Val.update_prepend] at hupd_loan
        cases δ_loan <;> simp [Val.lookup] at hlook_loan hupd_loan
        obtain ⟨a', ha_upd, rfl⟩ := hupd_loan
        cases δ <;> simp [Val.lookup] at hlook_vh
        refine .borrowMut (ih hlook_loan ha_upd hlook_vh fun vh_rest heq => hnot_in vh_rest ?_)
        rw [heq, ValHole.prepend_step_append]
  | loanShr ℓ a ih =>
    rcases Hole.ValHole.cases_head vh_loan with rfl | ⟨δ_loan, vh_loan', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd_loan
      subst hupd_loan
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · exact .here
      · rw [Val.lookup_prepend] at hlook_vh
        cases δ <;> simp [Val.lookup] at hlook_vh
        exfalso
        exact hnot_in vh' (ValHole.step_here_append .loanShr vh').symm
    · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · exact .here
      · rw [Val.lookup_prepend] at hlook_loan hlook_vh
        rw [Val.update_prepend] at hupd_loan
        cases δ_loan <;> simp [Val.lookup] at hlook_loan hupd_loan
        obtain ⟨a', ha_upd, rfl⟩ := hupd_loan
        cases δ <;> simp [Val.lookup] at hlook_vh
        refine .loanShr (ih hlook_loan ha_upd hlook_vh fun vh_rest heq => hnot_in vh_rest ?_)
        rw [heq, ValHole.prepend_step_append]

/-! ## Section 1: Synchronized Path-Lifting Relations -/

private theorem ValHole.step_append_ne_here (vh₀ : ValHole) (δ : ValStep) (vh : ValHole) :
    (vh₀.step δ).append vh ≠ .here := by
  cases vh <;> simp [ValHole.append]

/-- Synchronized path-lifting witness from `vh_f` in `v_f` to `vh_l` in `v` along `SharedReborrowVal`. -/
inductive SharedReborrowSyncFresh (Ω : State) :
    Val → Val → Val → List (Loan × Loan) → ValHole → ValHole → Prop where
  | here {v v_k v_f : Val} {splits : List (Loan × Loan)} :
      SharedReborrowVal Ω v v_k v_f splits →
      SharedReborrowSyncFresh Ω v v_k v_f splits .here .here
  | left {v v_k v_f : Val} {splits : List (Loan × Loan)} {vh_f vh_l : ValHole} (τ : Ty) :
      SharedReborrowSyncFresh Ω v v_k v_f splits vh_f vh_l →
      SharedReborrowSyncFresh Ω (.left v τ) (.left v_k τ) (.left v_f τ) splits
        (Hole.ValHole.prepend .left vh_f) (Hole.ValHole.prepend .left vh_l)
  | right {v v_k v_f : Val} {splits : List (Loan × Loan)} {vh_f vh_l : ValHole} (τ : Ty) :
      SharedReborrowSyncFresh Ω v v_k v_f splits vh_f vh_l →
      SharedReborrowSyncFresh Ω (.right v τ) (.right v_k τ) (.right v_f τ) splits
        (Hole.ValHole.prepend .right vh_f) (Hole.ValHole.prepend .right vh_l)
  | fst {a a_k a_f b b_k b_f : Val} {splits_a splits_b : List (Loan × Loan)}
      {vh_f vh_l : ValHole} :
      SharedReborrowSyncFresh Ω a a_k a_f splits_a vh_f vh_l →
      SharedReborrowVal Ω b b_k b_f splits_b →
      SharedReborrowSyncFresh Ω (.pair a b) (.pair a_k b_k) (.pair a_f b_f) (splits_a ++ splits_b)
        (Hole.ValHole.prepend .fst vh_f) (Hole.ValHole.prepend .fst vh_l)
  | snd {a a_k a_f b b_k b_f : Val} {splits_a splits_b : List (Loan × Loan)}
      {vh_f vh_l : ValHole} :
      SharedReborrowVal Ω a a_k a_f splits_a →
      SharedReborrowSyncFresh Ω b b_k b_f splits_b vh_f vh_l →
      SharedReborrowSyncFresh Ω (.pair a b) (.pair a_k b_k) (.pair a_f b_f) (splits_a ++ splits_b)
        (Hole.ValHole.prepend .snd vh_f) (Hole.ValHole.prepend .snd vh_l)
  | loanShr_keep {ℓ : Loan} {v v_k v_f : Val} {splits : List (Loan × Loan)}
      {vh_f vh_l : ValHole} :
      vh_f ≠ .here →
      SharedReborrowSyncFresh Ω v v_k v_f splits vh_f vh_l →
      SharedReborrowSyncFresh Ω (.loanShr ℓ v) (.loanShr ℓ v_k) v_f splits
        vh_f (Hole.ValHole.prepend .loanShr vh_l)
  | loanShr_fresh {ℓ : Loan} {v v_k v_f : Val} {splits : List (Loan × Loan)}
      {vh_f vh_l : ValHole} :
      SharedReborrowSyncFresh Ω v v_k v_f splits vh_f vh_l →
      SharedReborrowSyncFresh Ω (.loanShr ℓ v) v_k (.loanShr ℓ v_f) splits
        (Hole.ValHole.prepend .loanShr vh_f) (Hole.ValHole.prepend .loanShr vh_l)
  | loanShr_split_keep {ℓ_a ℓ_r : Loan} {v v_k v_f : Val} {splits : List (Loan × Loan)}
      {vh_f vh_l : ValHole} :
      SharedReborrowSyncFresh Ω v v_k v_f splits vh_f vh_l →
      SharedReborrowSyncFresh Ω (.loanShr ℓ_a v) (.loanShr ℓ_a v_k) (.loanShr ℓ_r v_f)
        ((ℓ_a, ℓ_r) :: splits)
        (Hole.ValHole.prepend .loanShr vh_f) (Hole.ValHole.prepend .loanShr vh_l)
  | loanShr_split_fresh {ℓ_a ℓ_r : Loan} {v v_k v_f : Val} {splits : List (Loan × Loan)}
      {vh_f vh_l : ValHole} :
      SharedReborrowSyncFresh Ω v v_k v_f splits vh_f vh_l →
      SharedReborrowSyncFresh Ω (.loanShr ℓ_a v) (.loanShr ℓ_r v_k) (.loanShr ℓ_a v_f)
        ((ℓ_a, ℓ_r) :: splits)
        (Hole.ValHole.prepend .loanShr vh_f) (Hole.ValHole.prepend .loanShr vh_l)

theorem SharedReborrowSyncFresh.to_pathLift {Ω : State}
    {v v_k v_f : Val} {splits : List (Loan × Loan)} {vh_f vh_l : ValHole}
    (hsync : SharedReborrowSyncFresh Ω v v_k v_f splits vh_f vh_l) :
    Val.RPathLift v v_f vh_f vh_l := by
  induction hsync with
  | here _ => exact .here
  | left _ _ ih => exact .left ih
  | right _ _ ih => exact .right ih
  | fst _ _ ih => exact .fst ih
  | snd ha _ ih => exact .snd ha.sizeof_fresh.symm ih
  | loanShr_keep hne _ ih => exact .dropLoanShr hne ih
  | loanShr_fresh _ ih => exact .loanShr ih
  | loanShr_split_keep _ ih => exact .loanShr ih
  | loanShr_split_fresh _ ih => exact .loanShr ih

theorem SharedReborrowSyncFresh.via_inner_loanShr {Ω : State}
    {v v_k v_f : Val} {splits : List (Loan × Loan)} {vh_f vh_l vh₀ vh : ValHole}
    {ℓ_b : Loan} {w_f : Val}
    (hsync : SharedReborrowSyncFresh Ω v v_k v_f splits vh_f vh_l)
    (heq : vh_f = (vh₀.step .loanShr).append vh)
    (hlook₀ : v_f.lookup vh₀ = some (.loanShr ℓ_b w_f)) :
    ∃ vh₀_l ℓ_l w_l vh₁_l,
      vh_l = (vh₀_l.step .loanShr).append vh₁_l ∧
      v.lookup vh₀_l = some (.loanShr ℓ_l w_l) ∧
      ℓ_l ∈ v.allLoansShr ∧
      ((ℓ_l = ℓ_b ∧ ℓ_b ∈ v.allLoansShr) ∨ (ℓ_l, ℓ_b) ∈ splits) ∧
      Val.RPathLift w_l w_f vh vh₁_l := by
  induction hsync generalizing vh₀ with
  | here =>
    exact False.elim (ValHole.step_append_ne_here vh₀ .loanShr vh heq.symm)
  | left τ _ ih =>
    rcases Hole.ValHole.cases_head vh₀ with rfl | ⟨δ₀, vh₀', rfl⟩
    · rw [ValHole.step_here_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨⟨⟩, _⟩
    · rw [ValHole.prepend_step_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨rfl, heq'⟩
      simp only [Val.lookup_prepend_eq] at hlook₀
      obtain ⟨vh₀_l, ℓ_l, w_l, vh₁_l, rfl, hlook_l, hmem, hsp, hpl⟩ := ih heq' hlook₀
      refine ⟨Hole.ValHole.prepend .left vh₀_l, ℓ_l, w_l, vh₁_l,
        (ValHole.prepend_step_append .left vh₀_l .loanShr vh₁_l).symm,
        by simpa [Val.lookup_prepend_eq] using hlook_l, hmem, hsp, hpl⟩
  | right τ _ ih =>
    rcases Hole.ValHole.cases_head vh₀ with rfl | ⟨δ₀, vh₀', rfl⟩
    · rw [ValHole.step_here_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨⟨⟩, _⟩
    · rw [ValHole.prepend_step_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨rfl, heq'⟩
      simp only [Val.lookup_prepend_eq] at hlook₀
      obtain ⟨vh₀_l, ℓ_l, w_l, vh₁_l, rfl, hlook_l, hmem, hsp, hpl⟩ := ih heq' hlook₀
      refine ⟨Hole.ValHole.prepend .right vh₀_l, ℓ_l, w_l, vh₁_l,
        (ValHole.prepend_step_append .right vh₀_l .loanShr vh₁_l).symm,
        by simpa [Val.lookup_prepend_eq] using hlook_l, hmem, hsp, hpl⟩
  | fst _ _ ih =>
    rcases Hole.ValHole.cases_head vh₀ with rfl | ⟨δ₀, vh₀', rfl⟩
    · rw [ValHole.step_here_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨⟨⟩, _⟩
    · rw [ValHole.prepend_step_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨rfl, heq'⟩
      simp only [Val.lookup_prepend_eq] at hlook₀
      obtain ⟨vh₀_l, ℓ_l, w_l, vh₁_l, rfl, hlook_l, hmem, hsp, hpl⟩ := ih heq' hlook₀
      refine ⟨Hole.ValHole.prepend .fst vh₀_l, ℓ_l, w_l, vh₁_l,
        (ValHole.prepend_step_append .fst vh₀_l .loanShr vh₁_l).symm,
        by simpa [Val.lookup_prepend_eq] using hlook_l,
        List.mem_append_left _ hmem, ?_, hpl⟩
      rcases hsp with ⟨rfl, hmem_b⟩ | hsp
      · exact Or.inl ⟨rfl, List.mem_append_left _ hmem_b⟩
      · exact Or.inr (List.mem_append_left _ hsp)
  | snd _ _ ih =>
    rcases Hole.ValHole.cases_head vh₀ with rfl | ⟨δ₀, vh₀', rfl⟩
    · rw [ValHole.step_here_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨⟨⟩, _⟩
    · rw [ValHole.prepend_step_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨rfl, heq'⟩
      simp only [Val.lookup_prepend_eq] at hlook₀
      obtain ⟨vh₀_l, ℓ_l, w_l, vh₁_l, rfl, hlook_l, hmem, hsp, hpl⟩ := ih heq' hlook₀
      refine ⟨Hole.ValHole.prepend .snd vh₀_l, ℓ_l, w_l, vh₁_l,
        (ValHole.prepend_step_append .snd vh₀_l .loanShr vh₁_l).symm,
        by simpa [Val.lookup_prepend_eq] using hlook_l,
        List.mem_append_right _ hmem, ?_, hpl⟩
      rcases hsp with ⟨rfl, hmem_b⟩ | hsp
      · exact Or.inl ⟨rfl, List.mem_append_right _ hmem_b⟩
      · exact Or.inr (List.mem_append_right _ hsp)
  | loanShr_keep _ _ ih =>
    obtain ⟨vh₀_l, ℓ_l, w_l, vh₁_l, rfl, hlook_l, hmem, hsp, hpl⟩ := ih heq hlook₀
    refine ⟨Hole.ValHole.prepend .loanShr vh₀_l, ℓ_l, w_l, vh₁_l,
      (ValHole.prepend_step_append .loanShr vh₀_l .loanShr vh₁_l).symm,
      by simpa [Val.lookup_prepend_eq] using hlook_l,
      List.mem_cons_of_mem _ hmem, ?_, hpl⟩
    rcases hsp with ⟨rfl, hmem_b⟩ | hsp
    · exact Or.inl ⟨rfl, List.mem_cons_of_mem _ hmem_b⟩
    · exact Or.inr hsp
  | loanShr_fresh hsync' ih =>
    rcases Hole.ValHole.cases_head vh₀ with rfl | ⟨δ₀, vh₀', rfl⟩
    · rw [ValHole.step_here_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨_, rfl⟩
      simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hlook₀
      rcases hlook₀ with ⟨rfl, rfl⟩
      exact ⟨.here, _, _, _, (ValHole.step_here_append .loanShr _).symm,
        rfl, List.mem_cons_self, Or.inl ⟨rfl, List.mem_cons_self⟩, hsync'.to_pathLift⟩
    · rw [ValHole.prepend_step_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨rfl, heq'⟩
      simp only [Val.lookup_prepend_eq] at hlook₀
      obtain ⟨vh₀_l, ℓ_l, w_l, vh₁_l, rfl, hlook_l, hmem, hsp, hpl⟩ := ih heq' hlook₀
      refine ⟨Hole.ValHole.prepend .loanShr vh₀_l, ℓ_l, w_l, vh₁_l,
        (ValHole.prepend_step_append .loanShr vh₀_l .loanShr vh₁_l).symm,
        by simpa [Val.lookup_prepend_eq] using hlook_l,
        List.mem_cons_of_mem _ hmem, ?_, hpl⟩
      rcases hsp with ⟨rfl, hmem_b⟩ | hsp
      · exact Or.inl ⟨rfl, List.mem_cons_of_mem _ hmem_b⟩
      · exact Or.inr hsp
  | loanShr_split_keep hsync' ih =>
    rcases Hole.ValHole.cases_head vh₀ with rfl | ⟨δ₀, vh₀', rfl⟩
    · rw [ValHole.step_here_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨_, rfl⟩
      simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hlook₀
      rcases hlook₀ with ⟨rfl, rfl⟩
      exact ⟨.here, _, _, _, (ValHole.step_here_append .loanShr _).symm,
        rfl, List.mem_cons_self, Or.inr List.mem_cons_self, hsync'.to_pathLift⟩
    · rw [ValHole.prepend_step_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨rfl, heq'⟩
      simp only [Val.lookup_prepend_eq] at hlook₀
      obtain ⟨vh₀_l, ℓ_l, w_l, vh₁_l, rfl, hlook_l, hmem, hsp, hpl⟩ := ih heq' hlook₀
      refine ⟨Hole.ValHole.prepend .loanShr vh₀_l, ℓ_l, w_l, vh₁_l,
        (ValHole.prepend_step_append .loanShr vh₀_l .loanShr vh₁_l).symm,
        by simpa [Val.lookup_prepend_eq] using hlook_l,
        List.mem_cons_of_mem _ hmem, ?_, hpl⟩
      rcases hsp with ⟨rfl, hmem_b⟩ | hsp
      · exact Or.inl ⟨rfl, List.mem_cons_of_mem _ hmem_b⟩
      · exact Or.inr (List.mem_cons_of_mem _ hsp)
  | loanShr_split_fresh hsync' ih =>
    rcases Hole.ValHole.cases_head vh₀ with rfl | ⟨δ₀, vh₀', rfl⟩
    · rw [ValHole.step_here_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨_, rfl⟩
      simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hlook₀
      rcases hlook₀ with ⟨rfl, rfl⟩
      exact ⟨.here, _, _, _, (ValHole.step_here_append .loanShr _).symm,
        rfl, List.mem_cons_self, Or.inl ⟨rfl, List.mem_cons_self⟩, hsync'.to_pathLift⟩
    · rw [ValHole.prepend_step_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨rfl, heq'⟩
      simp only [Val.lookup_prepend_eq] at hlook₀
      obtain ⟨vh₀_l, ℓ_l, w_l, vh₁_l, rfl, hlook_l, hmem, hsp, hpl⟩ := ih heq' hlook₀
      refine ⟨Hole.ValHole.prepend .loanShr vh₀_l, ℓ_l, w_l, vh₁_l,
        (ValHole.prepend_step_append .loanShr vh₀_l .loanShr vh₁_l).symm,
        by simpa [Val.lookup_prepend_eq] using hlook_l,
        List.mem_cons_of_mem _ hmem, ?_, hpl⟩
      rcases hsp with ⟨rfl, hmem_b⟩ | hsp
      · exact Or.inl ⟨rfl, List.mem_cons_of_mem _ hmem_b⟩
      · exact Or.inr (List.mem_cons_of_mem _ hsp)

/-- Synchronized path-lifting witness from `vh_k` in `v_k` to `vh_l` in `v` along `SharedReborrowVal`. -/
inductive SharedReborrowSyncKeep (Ω : State) :
    Val → Val → Val → List (Loan × Loan) → ValHole → ValHole → Prop where
  | here {v v_k v_f : Val} {splits : List (Loan × Loan)} :
      SharedReborrowVal Ω v v_k v_f splits →
      SharedReborrowSyncKeep Ω v v_k v_f splits .here .here
  | sym {v : Val} {σ : SymId} {τ : Ty} {vh_k : ValHole} {u_k : Val} :
      v.isPlainVal = Bool.true →
      Ω.FreshSym σ →
      v.sizeof = τ.sizeof →
      v.ty = τ →
      v.lookup vh_k = some u_k →
      SharedReborrowSyncKeep Ω v v (.sym σ τ) [] vh_k vh_k
  | left {v v_k v_f : Val} {splits : List (Loan × Loan)} {vh_k vh_l : ValHole} (τ : Ty) :
      SharedReborrowSyncKeep Ω v v_k v_f splits vh_k vh_l →
      SharedReborrowSyncKeep Ω (.left v τ) (.left v_k τ) (.left v_f τ) splits
        (Hole.ValHole.prepend .left vh_k) (Hole.ValHole.prepend .left vh_l)
  | right {v v_k v_f : Val} {splits : List (Loan × Loan)} {vh_k vh_l : ValHole} (τ : Ty) :
      SharedReborrowSyncKeep Ω v v_k v_f splits vh_k vh_l →
      SharedReborrowSyncKeep Ω (.right v τ) (.right v_k τ) (.right v_f τ) splits
        (Hole.ValHole.prepend .right vh_k) (Hole.ValHole.prepend .right vh_l)
  | fst {a a_k a_f b b_k b_f : Val} {splits_a splits_b : List (Loan × Loan)}
      {vh_k vh_l : ValHole} :
      SharedReborrowSyncKeep Ω a a_k a_f splits_a vh_k vh_l →
      SharedReborrowVal Ω b b_k b_f splits_b →
      SharedReborrowSyncKeep Ω (.pair a b) (.pair a_k b_k) (.pair a_f b_f) (splits_a ++ splits_b)
        (Hole.ValHole.prepend .fst vh_k) (Hole.ValHole.prepend .fst vh_l)
  | snd {a a_k a_f b b_k b_f : Val} {splits_a splits_b : List (Loan × Loan)}
      {vh_k vh_l : ValHole} :
      SharedReborrowVal Ω a a_k a_f splits_a →
      SharedReborrowSyncKeep Ω b b_k b_f splits_b vh_k vh_l →
      SharedReborrowSyncKeep Ω (.pair a b) (.pair a_k b_k) (.pair a_f b_f) (splits_a ++ splits_b)
        (Hole.ValHole.prepend .snd vh_k) (Hole.ValHole.prepend .snd vh_l)
  | loanShr_keep {ℓ : Loan} {v v_k v_f : Val} {splits : List (Loan × Loan)}
      {vh_k vh_l : ValHole} :
      SharedReborrowSyncKeep Ω v v_k v_f splits vh_k vh_l →
      SharedReborrowSyncKeep Ω (.loanShr ℓ v) (.loanShr ℓ v_k) v_f splits
        (Hole.ValHole.prepend .loanShr vh_k) (Hole.ValHole.prepend .loanShr vh_l)
  | loanShr_fresh {ℓ : Loan} {v v_k v_f : Val} {splits : List (Loan × Loan)}
      {vh_k vh_l : ValHole} :
      vh_k ≠ .here →
      SharedReborrowSyncKeep Ω v v_k v_f splits vh_k vh_l →
      SharedReborrowSyncKeep Ω (.loanShr ℓ v) v_k (.loanShr ℓ v_f) splits
        vh_k (Hole.ValHole.prepend .loanShr vh_l)
  | loanShr_split_keep {ℓ_a ℓ_r : Loan} {v v_k v_f : Val} {splits : List (Loan × Loan)}
      {vh_k vh_l : ValHole} :
      SharedReborrowSyncKeep Ω v v_k v_f splits vh_k vh_l →
      SharedReborrowSyncKeep Ω (.loanShr ℓ_a v) (.loanShr ℓ_a v_k) (.loanShr ℓ_r v_f)
        ((ℓ_a, ℓ_r) :: splits)
        (Hole.ValHole.prepend .loanShr vh_k) (Hole.ValHole.prepend .loanShr vh_l)
  | loanShr_split_fresh {ℓ_a ℓ_r : Loan} {v v_k v_f : Val} {splits : List (Loan × Loan)}
      {vh_k vh_l : ValHole} :
      SharedReborrowSyncKeep Ω v v_k v_f splits vh_k vh_l →
      SharedReborrowSyncKeep Ω (.loanShr ℓ_a v) (.loanShr ℓ_r v_k) (.loanShr ℓ_a v_f)
        ((ℓ_a, ℓ_r) :: splits)
        (Hole.ValHole.prepend .loanShr vh_k) (Hole.ValHole.prepend .loanShr vh_l)

theorem SharedReborrowSyncKeep.to_pathLift {Ω : State}
    {v v_k v_f : Val} {splits : List (Loan × Loan)} {vh_k vh_l : ValHole}
    (hsync : SharedReborrowSyncKeep Ω v v_k v_f splits vh_k vh_l) :
    Val.RPathLift v v_k vh_k vh_l := by
  induction hsync with
  | here _ => exact .here
  | sym _ _ _ _ hlook => exact Val.RPathLift.refl hlook
  | left _ _ ih => exact .left ih
  | right _ _ ih => exact .right ih
  | fst _ _ ih => exact .fst ih
  | snd ha _ ih => exact .snd ha.sizeof_keep.symm ih
  | loanShr_keep _ ih => exact .loanShr ih
  | loanShr_fresh hne _ ih => exact .dropLoanShr hne ih
  | loanShr_split_keep _ ih => exact .loanShr ih
  | loanShr_split_fresh _ ih => exact .loanShr ih

private theorem Val.isPlainVal_of_lookup_priv {v u : Val} {vh : ValHole}
    (hv : v.isPlainVal = Bool.true) (hlook : v.lookup vh = some u) :
    u.isPlainVal = Bool.true := by
  induction vh generalizing u with
  | here => simp [Val.lookup] at hlook; subst hlook; exact hv
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i a b hp; cases hlook
      have hp' := ih hp; simp [Val.isPlainVal] at hp'; exact hp'.1
    · split at hlook <;> try contradiction
      rename_i a b hp; cases hlook
      have hp' := ih hp; simp [Val.isPlainVal] at hp'; exact hp'.2
    · split at hlook <;> try contradiction
      rename_i a τ hp; cases hlook
      have hp' := ih hp; simpa [Val.isPlainVal] using hp'
    · split at hlook <;> try contradiction
      rename_i a τ hp; cases hlook
      have hp' := ih hp; simpa [Val.isPlainVal] using hp'
    · split at hlook <;> try contradiction
      rename_i ℓ a hp
      have hp' := ih hp; simp [Val.isPlainVal] at hp'
    · split at hlook <;> try contradiction
      rename_i ℓ a hp
      have hp' := ih hp; simp [Val.isPlainVal] at hp'

theorem SharedReborrowSyncKeep.via_inner_loanShr {Ω : State}
    {v v_k v_f : Val} {splits : List (Loan × Loan)} {vh_k vh_l vh₀ vh : ValHole}
    {ℓ_b : Loan} {w_k : Val}
    (hsync : SharedReborrowSyncKeep Ω v v_k v_f splits vh_k vh_l)
    (heq : vh_k = (vh₀.step .loanShr).append vh)
    (hlook₀ : v_k.lookup vh₀ = some (.loanShr ℓ_b w_k)) :
    ∃ vh₀_l ℓ_l w_l vh₁_l,
      vh_l = (vh₀_l.step .loanShr).append vh₁_l ∧
      v.lookup vh₀_l = some (.loanShr ℓ_l w_l) ∧
      ℓ_l ∈ v.allLoansShr ∧
      ((ℓ_l = ℓ_b ∧ ℓ_b ∈ v.allLoansShr) ∨ (ℓ_l, ℓ_b) ∈ splits) ∧
      Val.RPathLift w_l w_k vh vh₁_l := by
  induction hsync generalizing vh₀ with
  | here =>
    exact False.elim (ValHole.step_append_ne_here vh₀ .loanShr vh heq.symm)
  | sym hplain _ _ _ _ =>
    have hbad := Val.isPlainVal_of_lookup_priv hplain hlook₀
    simp [Val.isPlainVal] at hbad
  | left τ _ ih =>
    rcases Hole.ValHole.cases_head vh₀ with rfl | ⟨δ₀, vh₀', rfl⟩
    · rw [ValHole.step_here_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨⟨⟩, _⟩
    · rw [ValHole.prepend_step_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨rfl, heq'⟩
      simp only [Val.lookup_prepend_eq] at hlook₀
      obtain ⟨vh₀_l, ℓ_l, w_l, vh₁_l, rfl, hlook_l, hmem, hsp, hpl⟩ := ih heq' hlook₀
      refine ⟨Hole.ValHole.prepend .left vh₀_l, ℓ_l, w_l, vh₁_l,
        (ValHole.prepend_step_append .left vh₀_l .loanShr vh₁_l).symm,
        by simpa [Val.lookup_prepend_eq] using hlook_l, hmem, hsp, hpl⟩
  | right τ _ ih =>
    rcases Hole.ValHole.cases_head vh₀ with rfl | ⟨δ₀, vh₀', rfl⟩
    · rw [ValHole.step_here_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨⟨⟩, _⟩
    · rw [ValHole.prepend_step_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨rfl, heq'⟩
      simp only [Val.lookup_prepend_eq] at hlook₀
      obtain ⟨vh₀_l, ℓ_l, w_l, vh₁_l, rfl, hlook_l, hmem, hsp, hpl⟩ := ih heq' hlook₀
      refine ⟨Hole.ValHole.prepend .right vh₀_l, ℓ_l, w_l, vh₁_l,
        (ValHole.prepend_step_append .right vh₀_l .loanShr vh₁_l).symm,
        by simpa [Val.lookup_prepend_eq] using hlook_l, hmem, hsp, hpl⟩
  | fst _ _ ih =>
    rcases Hole.ValHole.cases_head vh₀ with rfl | ⟨δ₀, vh₀', rfl⟩
    · rw [ValHole.step_here_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨⟨⟩, _⟩
    · rw [ValHole.prepend_step_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨rfl, heq'⟩
      simp only [Val.lookup_prepend_eq] at hlook₀
      obtain ⟨vh₀_l, ℓ_l, w_l, vh₁_l, rfl, hlook_l, hmem, hsp, hpl⟩ := ih heq' hlook₀
      refine ⟨Hole.ValHole.prepend .fst vh₀_l, ℓ_l, w_l, vh₁_l,
        (ValHole.prepend_step_append .fst vh₀_l .loanShr vh₁_l).symm,
        by simpa [Val.lookup_prepend_eq] using hlook_l,
        List.mem_append_left _ hmem, ?_, hpl⟩
      rcases hsp with ⟨rfl, hmem_b⟩ | hsp
      · exact Or.inl ⟨rfl, List.mem_append_left _ hmem_b⟩
      · exact Or.inr (List.mem_append_left _ hsp)
  | snd _ _ ih =>
    rcases Hole.ValHole.cases_head vh₀ with rfl | ⟨δ₀, vh₀', rfl⟩
    · rw [ValHole.step_here_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨⟨⟩, _⟩
    · rw [ValHole.prepend_step_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨rfl, heq'⟩
      simp only [Val.lookup_prepend_eq] at hlook₀
      obtain ⟨vh₀_l, ℓ_l, w_l, vh₁_l, rfl, hlook_l, hmem, hsp, hpl⟩ := ih heq' hlook₀
      refine ⟨Hole.ValHole.prepend .snd vh₀_l, ℓ_l, w_l, vh₁_l,
        (ValHole.prepend_step_append .snd vh₀_l .loanShr vh₁_l).symm,
        by simpa [Val.lookup_prepend_eq] using hlook_l,
        List.mem_append_right _ hmem, ?_, hpl⟩
      rcases hsp with ⟨rfl, hmem_b⟩ | hsp
      · exact Or.inl ⟨rfl, List.mem_append_right _ hmem_b⟩
      · exact Or.inr (List.mem_append_right _ hsp)
  | loanShr_keep hsync' ih =>
    rcases Hole.ValHole.cases_head vh₀ with rfl | ⟨δ₀, vh₀', rfl⟩
    · rw [ValHole.step_here_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨_, rfl⟩
      simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hlook₀
      rcases hlook₀ with ⟨rfl, rfl⟩
      exact ⟨.here, _, _, _, (ValHole.step_here_append .loanShr _).symm,
        rfl, List.mem_cons_self, Or.inl ⟨rfl, List.mem_cons_self⟩, hsync'.to_pathLift⟩
    · rw [ValHole.prepend_step_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨rfl, heq'⟩
      simp only [Val.lookup_prepend_eq] at hlook₀
      obtain ⟨vh₀_l, ℓ_l, w_l, vh₁_l, rfl, hlook_l, hmem, hsp, hpl⟩ := ih heq' hlook₀
      refine ⟨Hole.ValHole.prepend .loanShr vh₀_l, ℓ_l, w_l, vh₁_l,
        (ValHole.prepend_step_append .loanShr vh₀_l .loanShr vh₁_l).symm,
        by simpa [Val.lookup_prepend_eq] using hlook_l,
        List.mem_cons_of_mem _ hmem, ?_, hpl⟩
      rcases hsp with ⟨rfl, hmem_b⟩ | hsp
      · exact Or.inl ⟨rfl, List.mem_cons_of_mem _ hmem_b⟩
      · exact Or.inr hsp
  | loanShr_fresh _ _ ih =>
    obtain ⟨vh₀_l, ℓ_l, w_l, vh₁_l, rfl, hlook_l, hmem, hsp, hpl⟩ := ih heq hlook₀
    refine ⟨Hole.ValHole.prepend .loanShr vh₀_l, ℓ_l, w_l, vh₁_l,
      (ValHole.prepend_step_append .loanShr vh₀_l .loanShr vh₁_l).symm,
      by simpa [Val.lookup_prepend_eq] using hlook_l,
      List.mem_cons_of_mem _ hmem, ?_, hpl⟩
    rcases hsp with ⟨rfl, hmem_b⟩ | hsp
    · exact Or.inl ⟨rfl, List.mem_cons_of_mem _ hmem_b⟩
    · exact Or.inr hsp
  | loanShr_split_keep hsync' ih =>
    rcases Hole.ValHole.cases_head vh₀ with rfl | ⟨δ₀, vh₀', rfl⟩
    · rw [ValHole.step_here_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨_, rfl⟩
      simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hlook₀
      rcases hlook₀ with ⟨rfl, rfl⟩
      exact ⟨.here, _, _, _, (ValHole.step_here_append .loanShr _).symm,
        rfl, List.mem_cons_self, Or.inl ⟨rfl, List.mem_cons_self⟩, hsync'.to_pathLift⟩
    · rw [ValHole.prepend_step_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨rfl, heq'⟩
      simp only [Val.lookup_prepend_eq] at hlook₀
      obtain ⟨vh₀_l, ℓ_l, w_l, vh₁_l, rfl, hlook_l, hmem, hsp, hpl⟩ := ih heq' hlook₀
      refine ⟨Hole.ValHole.prepend .loanShr vh₀_l, ℓ_l, w_l, vh₁_l,
        (ValHole.prepend_step_append .loanShr vh₀_l .loanShr vh₁_l).symm,
        by simpa [Val.lookup_prepend_eq] using hlook_l,
        List.mem_cons_of_mem _ hmem, ?_, hpl⟩
      rcases hsp with ⟨rfl, hmem_b⟩ | hsp
      · exact Or.inl ⟨rfl, List.mem_cons_of_mem _ hmem_b⟩
      · exact Or.inr (List.mem_cons_of_mem _ hsp)
  | loanShr_split_fresh hsync' ih =>
    rcases Hole.ValHole.cases_head vh₀ with rfl | ⟨δ₀, vh₀', rfl⟩
    · rw [ValHole.step_here_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨_, rfl⟩
      simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hlook₀
      rcases hlook₀ with ⟨rfl, rfl⟩
      exact ⟨.here, _, _, _, (ValHole.step_here_append .loanShr _).symm,
        rfl, List.mem_cons_self, Or.inr List.mem_cons_self, hsync'.to_pathLift⟩
    · rw [ValHole.prepend_step_append] at heq
      rcases Hole.ValHole.prepend_inj heq with ⟨rfl, heq'⟩
      simp only [Val.lookup_prepend_eq] at hlook₀
      obtain ⟨vh₀_l, ℓ_l, w_l, vh₁_l, rfl, hlook_l, hmem, hsp, hpl⟩ := ih heq' hlook₀
      refine ⟨Hole.ValHole.prepend .loanShr vh₀_l, ℓ_l, w_l, vh₁_l,
        (ValHole.prepend_step_append .loanShr vh₀_l .loanShr vh₁_l).symm,
        by simpa [Val.lookup_prepend_eq] using hlook_l,
        List.mem_cons_of_mem _ hmem, ?_, hpl⟩
      rcases hsp with ⟨rfl, hmem_b⟩ | hsp
      · exact Or.inl ⟨rfl, List.mem_cons_of_mem _ hmem_b⟩
      · exact Or.inr (List.mem_cons_of_mem _ hsp)

/-! ### Synchronized Reuse & Wrap/Split Theorems -/

private theorem SharedReborrowVal.isLoanShr_left_of_fresh {Ω : State}
    {v v_k : Val} {ℓ_r : Loan} {w_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k (.loanShr ℓ_r w_f) splits) :
    ∃ ℓ w, v = .loanShr ℓ w := by
  generalize hvf : Val.loanShr ℓ_r w_f = vf at h
  cases h with
  | loanShr_keep _ | loanShr_fresh _ | loanShr_split_keep _ | loanShr_split_fresh _ =>
    exact ⟨_, _, rfl⟩
  | _ => cases hvf

private theorem SharedReborrowVal.isLoanShr_left_of_keep {Ω : State}
    {v v_f : Val} {ℓ_r : Loan} {w_k : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v (.loanShr ℓ_r w_k) v_f splits) :
    ∃ ℓ w, v = .loanShr ℓ w := by
  generalize hvk : Val.loanShr ℓ_r w_k = vk at h
  cases h with
  | sym hplain _ _ _ => subst hvk; simp [Val.isPlainVal] at hplain
  | loanShr_keep _ | loanShr_fresh _ | loanShr_split_keep _ | loanShr_split_fresh _ =>
    exact ⟨_, _, rfl⟩
  | _ => cases hvk

theorem SharedReborrowSyncFresh.of_lookup_loanShr {Ω : State}
    {v v_k v_f w_f : Val} {splits : List (Loan × Loan)} {vh_f : ValHole} {ℓ_r : Loan}
    (hpart : SharedReborrowVal Ω v v_k v_f splits)
    (hns : v.noStackedLoanShr = Bool.true)
    (hlook_f : v_f.lookup vh_f = some (.loanShr ℓ_r w_f)) :
    ∃ vh_l ℓ_l w_l,
      SharedReborrowSyncFresh Ω v v_k v_f splits vh_f vh_l ∧
      v.lookup vh_l = some (.loanShr ℓ_l w_l) ∧
      ℓ_l ∈ v.allLoansShr ∧
      ((ℓ_l = ℓ_r ∧ ℓ_r ∈ v.allLoansShr) ∨ (ℓ_l, ℓ_r) ∈ splits) := by
  induction hpart generalizing vh_f with
  | lit l =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_lit l) hlook_f
    cases hEq
  | borrowShr ℓ =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ) hlook_f
    cases hEq
  | sym _ _ _ _ =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_sym _ _) hlook_f
    cases hEq
  | left τ _ ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · simp [Val.lookup] at hlook_f
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_f
      obtain ⟨vh_l, ℓ_l, w_l, hsync, hlook_l, hmem, hsp⟩ := ih hns hlook_f
      exact ⟨Hole.ValHole.prepend .left vh_l, ℓ_l, w_l, .left τ hsync,
        by simpa [Val.lookup_prepend_eq] using hlook_l, hmem, hsp⟩
  | right τ _ ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · simp [Val.lookup] at hlook_f
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_f
      obtain ⟨vh_l, ℓ_l, w_l, hsync, hlook_l, hmem, hsp⟩ := ih hns hlook_f
      exact ⟨Hole.ValHole.prepend .right vh_l, ℓ_l, w_l, .right τ hsync,
        by simpa [Val.lookup_prepend_eq] using hlook_l, hmem, hsp⟩
  | pair ha hb _ iha ihb =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · simp [Val.lookup] at hlook_f
    · simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns
      cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_f
      · obtain ⟨vh_l, ℓ_l, w_l, hsync, hlook_l, hmem, hsp⟩ := iha hns.1 hlook_f
        refine ⟨Hole.ValHole.prepend .fst vh_l, ℓ_l, w_l, .fst hsync hb,
          by simpa [Val.lookup_prepend_eq] using hlook_l,
          List.mem_append_left _ hmem, ?_⟩
        rcases hsp with ⟨rfl, hmem_r⟩ | hsp
        · exact Or.inl ⟨rfl, List.mem_append_left _ hmem_r⟩
        · exact Or.inr (List.mem_append_left _ hsp)
      · obtain ⟨vh_l, ℓ_l, w_l, hsync, hlook_l, hmem, hsp⟩ := ihb hns.2 hlook_f
        refine ⟨Hole.ValHole.prepend .snd vh_l, ℓ_l, w_l, .snd ha hsync,
          by simpa [Val.lookup_prepend_eq] using hlook_l,
          List.mem_append_right _ hmem, ?_⟩
        rcases hsp with ⟨rfl, hmem_r⟩ | hsp
        · exact Or.inl ⟨rfl, List.mem_append_right _ hmem_r⟩
        · exact Or.inr (List.mem_append_right _ hsp)
  | loanShr_keep hinner ih =>
    simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns
    have hne : vh_f ≠ .here := by
      rintro rfl
      simp only [Val.lookup, Option.some.injEq] at hlook_f
      subst hlook_f
      obtain ⟨ℓ', w', hEq⟩ := hinner.isLoanShr_left_of_fresh
      exact Val.outerLoanShr?_isNone_iff.mp hns.1 ℓ' w' hEq
    obtain ⟨vh_l, ℓ_l, w_l, hsync, hlook_l, hmem, hsp⟩ := ih hns.2 hlook_f
    refine ⟨Hole.ValHole.prepend .loanShr vh_l, ℓ_l, w_l, .loanShr_keep hne hsync,
      by simpa [Val.lookup_prepend_eq] using hlook_l,
      List.mem_cons_of_mem _ hmem, ?_⟩
    rcases hsp with ⟨rfl, hmem_r⟩ | hsp
    · exact Or.inl ⟨rfl, List.mem_cons_of_mem _ hmem_r⟩
    · exact Or.inr hsp
  | loanShr_fresh hinner ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hlook_f
      rcases hlook_f with ⟨rfl, rfl⟩
      exact ⟨.here, _, _, .here (.loanShr_fresh hinner), rfl,
        List.mem_cons_self, Or.inl ⟨rfl, List.mem_cons_self⟩⟩
    · simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns
      cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_f
      obtain ⟨vh_l, ℓ_l, w_l, hsync, hlook_l, hmem, hsp⟩ := ih hns.2 hlook_f
      refine ⟨Hole.ValHole.prepend .loanShr vh_l, ℓ_l, w_l, .loanShr_fresh hsync,
        by simpa [Val.lookup_prepend_eq] using hlook_l,
        List.mem_cons_of_mem _ hmem, ?_⟩
      rcases hsp with ⟨rfl, hmem_r⟩ | hsp
      · exact Or.inl ⟨rfl, List.mem_cons_of_mem _ hmem_r⟩
      · exact Or.inr hsp
  | loanShr_split_keep hinner ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hlook_f
      rcases hlook_f with ⟨rfl, rfl⟩
      exact ⟨.here, _, _, .here (.loanShr_split_keep hinner), rfl,
        List.mem_cons_self, Or.inr List.mem_cons_self⟩
    · simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns
      cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_f
      obtain ⟨vh_l, ℓ_l, w_l, hsync, hlook_l, hmem, hsp⟩ := ih hns.2 hlook_f
      refine ⟨Hole.ValHole.prepend .loanShr vh_l, ℓ_l, w_l, .loanShr_split_keep hsync,
        by simpa [Val.lookup_prepend_eq] using hlook_l,
        List.mem_cons_of_mem _ hmem, ?_⟩
      rcases hsp with ⟨rfl, hmem_r⟩ | hsp
      · exact Or.inl ⟨rfl, List.mem_cons_of_mem _ hmem_r⟩
      · exact Or.inr (List.mem_cons_of_mem _ hsp)
  | loanShr_split_fresh hinner ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hlook_f
      rcases hlook_f with ⟨rfl, rfl⟩
      exact ⟨.here, _, _, .here (.loanShr_split_fresh hinner), rfl,
        List.mem_cons_self, Or.inl ⟨rfl, List.mem_cons_self⟩⟩
    · simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns
      cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_f
      obtain ⟨vh_l, ℓ_l, w_l, hsync, hlook_l, hmem, hsp⟩ := ih hns.2 hlook_f
      refine ⟨Hole.ValHole.prepend .loanShr vh_l, ℓ_l, w_l, .loanShr_split_fresh hsync,
        by simpa [Val.lookup_prepend_eq] using hlook_l,
        List.mem_cons_of_mem _ hmem, ?_⟩
      rcases hsp with ⟨rfl, hmem_r⟩ | hsp
      · exact Or.inl ⟨rfl, List.mem_cons_of_mem _ hmem_r⟩
      · exact Or.inr (List.mem_cons_of_mem _ hsp)

theorem SharedReborrowSyncKeep.of_lookup_loanShr {Ω : State}
    {v v_k v_f w_k : Val} {splits : List (Loan × Loan)} {vh_k : ValHole} {ℓ_r : Loan}
    (hpart : SharedReborrowVal Ω v v_k v_f splits)
    (hns : v.noStackedLoanShr = Bool.true)
    (hlook_k : v_k.lookup vh_k = some (.loanShr ℓ_r w_k)) :
    ∃ vh_l ℓ_l w_l,
      SharedReborrowSyncKeep Ω v v_k v_f splits vh_k vh_l ∧
      v.lookup vh_l = some (.loanShr ℓ_l w_l) ∧
      ℓ_l ∈ v.allLoansShr ∧
      ((ℓ_l = ℓ_r ∧ ℓ_r ∈ v.allLoansShr) ∨ (ℓ_l, ℓ_r) ∈ splits) := by
  induction hpart generalizing vh_k with
  | lit l =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_lit l) hlook_k
    cases hEq
  | borrowShr ℓ =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ) hlook_k
    cases hEq
  | sym hplain _ _ _ =>
    have hbad := Val.isPlainVal_of_lookup_priv hplain hlook_k
    simp [Val.isPlainVal] at hbad
  | left τ _ ih =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh_k', rfl⟩
    · simp [Val.lookup] at hlook_k
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_k
      obtain ⟨vh_l, ℓ_l, w_l, hsync, hlook_l, hmem, hsp⟩ := ih hns hlook_k
      exact ⟨Hole.ValHole.prepend .left vh_l, ℓ_l, w_l, .left τ hsync,
        by simpa [Val.lookup_prepend_eq] using hlook_l, hmem, hsp⟩
  | right τ _ ih =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh_k', rfl⟩
    · simp [Val.lookup] at hlook_k
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_k
      obtain ⟨vh_l, ℓ_l, w_l, hsync, hlook_l, hmem, hsp⟩ := ih hns hlook_k
      exact ⟨Hole.ValHole.prepend .right vh_l, ℓ_l, w_l, .right τ hsync,
        by simpa [Val.lookup_prepend_eq] using hlook_l, hmem, hsp⟩
  | pair ha hb _ iha ihb =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh_k', rfl⟩
    · simp [Val.lookup] at hlook_k
    · simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns
      cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_k
      · obtain ⟨vh_l, ℓ_l, w_l, hsync, hlook_l, hmem, hsp⟩ := iha hns.1 hlook_k
        refine ⟨Hole.ValHole.prepend .fst vh_l, ℓ_l, w_l, .fst hsync hb,
          by simpa [Val.lookup_prepend_eq] using hlook_l,
          List.mem_append_left _ hmem, ?_⟩
        rcases hsp with ⟨rfl, hmem_r⟩ | hsp
        · exact Or.inl ⟨rfl, List.mem_append_left _ hmem_r⟩
        · exact Or.inr (List.mem_append_left _ hsp)
      · obtain ⟨vh_l, ℓ_l, w_l, hsync, hlook_l, hmem, hsp⟩ := ihb hns.2 hlook_k
        refine ⟨Hole.ValHole.prepend .snd vh_l, ℓ_l, w_l, .snd ha hsync,
          by simpa [Val.lookup_prepend_eq] using hlook_l,
          List.mem_append_right _ hmem, ?_⟩
        rcases hsp with ⟨rfl, hmem_r⟩ | hsp
        · exact Or.inl ⟨rfl, List.mem_append_right _ hmem_r⟩
        · exact Or.inr (List.mem_append_right _ hsp)
  | loanShr_keep hinner ih =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh_k', rfl⟩
    · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hlook_k
      rcases hlook_k with ⟨rfl, rfl⟩
      exact ⟨.here, _, _, .here (.loanShr_keep hinner), rfl,
        List.mem_cons_self, Or.inl ⟨rfl, List.mem_cons_self⟩⟩
    · simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns
      cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_k
      obtain ⟨vh_l, ℓ_l, w_l, hsync, hlook_l, hmem, hsp⟩ := ih hns.2 hlook_k
      refine ⟨Hole.ValHole.prepend .loanShr vh_l, ℓ_l, w_l, .loanShr_keep hsync,
        by simpa [Val.lookup_prepend_eq] using hlook_l,
        List.mem_cons_of_mem _ hmem, ?_⟩
      rcases hsp with ⟨rfl, hmem_r⟩ | hsp
      · exact Or.inl ⟨rfl, List.mem_cons_of_mem _ hmem_r⟩
      · exact Or.inr hsp
  | loanShr_fresh hinner ih =>
    simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns
    have hne : vh_k ≠ .here := by
      rintro rfl
      simp only [Val.lookup, Option.some.injEq] at hlook_k
      subst hlook_k
      obtain ⟨ℓ', w', hEq⟩ := hinner.isLoanShr_left_of_keep
      exact Val.outerLoanShr?_isNone_iff.mp hns.1 ℓ' w' hEq
    obtain ⟨vh_l, ℓ_l, w_l, hsync, hlook_l, hmem, hsp⟩ := ih hns.2 hlook_k
    refine ⟨Hole.ValHole.prepend .loanShr vh_l, ℓ_l, w_l, .loanShr_fresh hne hsync,
      by simpa [Val.lookup_prepend_eq] using hlook_l,
      List.mem_cons_of_mem _ hmem, ?_⟩
    rcases hsp with ⟨rfl, hmem_r⟩ | hsp
    · exact Or.inl ⟨rfl, List.mem_cons_of_mem _ hmem_r⟩
    · exact Or.inr hsp
  | loanShr_split_keep hinner ih =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh_k', rfl⟩
    · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hlook_k
      rcases hlook_k with ⟨rfl, rfl⟩
      exact ⟨.here, _, _, .here (.loanShr_split_keep hinner), rfl,
        List.mem_cons_self, Or.inl ⟨rfl, List.mem_cons_self⟩⟩
    · simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns
      cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_k
      obtain ⟨vh_l, ℓ_l, w_l, hsync, hlook_l, hmem, hsp⟩ := ih hns.2 hlook_k
      refine ⟨Hole.ValHole.prepend .loanShr vh_l, ℓ_l, w_l, .loanShr_split_keep hsync,
        by simpa [Val.lookup_prepend_eq] using hlook_l,
        List.mem_cons_of_mem _ hmem, ?_⟩
      rcases hsp with ⟨rfl, hmem_r⟩ | hsp
      · exact Or.inl ⟨rfl, List.mem_cons_of_mem _ hmem_r⟩
      · exact Or.inr (List.mem_cons_of_mem _ hsp)
  | loanShr_split_fresh hinner ih =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh_k', rfl⟩
    · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hlook_k
      rcases hlook_k with ⟨rfl, rfl⟩
      exact ⟨.here, _, _, .here (.loanShr_split_fresh hinner), rfl,
        List.mem_cons_self, Or.inr List.mem_cons_self⟩
    · simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns
      cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_k
      obtain ⟨vh_l, ℓ_l, w_l, hsync, hlook_l, hmem, hsp⟩ := ih hns.2 hlook_k
      refine ⟨Hole.ValHole.prepend .loanShr vh_l, ℓ_l, w_l, .loanShr_split_fresh hsync,
        by simpa [Val.lookup_prepend_eq] using hlook_l,
        List.mem_cons_of_mem _ hmem, ?_⟩
      rcases hsp with ⟨rfl, hmem_r⟩ | hsp
      · exact Or.inl ⟨rfl, List.mem_cons_of_mem _ hmem_r⟩
      · exact Or.inr (List.mem_cons_of_mem _ hsp)

theorem SharedReborrowVal.sync_wrap_or_split_kept_of_lookup_fresh {Ω : State}
    {v v_k v_f u_f v'_f : Val} {splits : List (Loan × Loan)} {vh_f : ValHole} {ℓ_r : Loan}
    (hpart : SharedReborrowVal Ω v v_k v_f splits)
    (hlook_f : v_f.lookup vh_f = some u_f)
    (hnotLoan_f : ∀ ℓ w, u_f ≠ .loanShr ℓ w)
    (hnotStep_f : ¬ Hole.ValHole.EndsWithLoanShr vh_f)
    (hupd_f : v_f.update vh_f (.loanShr ℓ_r u_f) = some v'_f) :
    (∃ vh_l u_l v',
      SharedReborrowSyncFresh Ω v v_k v_f splits vh_f vh_l ∧
      v.lookup vh_l = some u_l ∧
      (∀ ℓ w, u_l ≠ .loanShr ℓ w) ∧
      ¬ Hole.ValHole.EndsWithLoanShr vh_l ∧
      (vh_f ≠ .here → vh_l ≠ .here) ∧
      v.update vh_l (.loanShr ℓ_r u_l) = some v' ∧
      SharedReborrowVal Ω v' v_k v'_f splits) ∨
    (∃ vh_l ℓ_a u_l u_k splits_u pre suf,
      SharedReborrowSyncFresh Ω v v_k v_f splits vh_f vh_l ∧
      SharedReborrowKeptLoanAt Ω ℓ_a vh_l vh_f v v_k v_f splits u_l u_k u_f splits_u pre suf ∧
      SharedReborrowVal Ω v v_k v'_f (pre ++ (ℓ_a, ℓ_r) :: suf)) := by
  induction hpart generalizing vh_f v'_f with
  | lit l =>
    obtain ⟨rfl, _⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_lit l) hlook_f
    simp only [Val.lookup, Option.some.injEq] at hlook_f; subst hlook_f
    simp only [Val.update, Option.some.injEq] at hupd_f; subst hupd_f
    left
    exact ⟨.here, .lit l, .loanShr ℓ_r (.lit l), .here (.lit l), rfl, (fun _ _ h => nomatch h),
      Hole.ValHole.not_endsWithLoanShr_here, (fun h => False.elim (h rfl)), rfl, .loanShr_fresh (.lit l)⟩
  | borrowShr ℓ =>
    obtain ⟨rfl, _⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ) hlook_f
    simp only [Val.lookup, Option.some.injEq] at hlook_f; subst hlook_f
    simp only [Val.update, Option.some.injEq] at hupd_f; subst hupd_f
    left
    exact ⟨.here, .borrowShr ℓ, .loanShr ℓ_r (.borrowShr ℓ), .here (.borrowShr ℓ), rfl, (fun _ _ h => nomatch h),
      Hole.ValHole.not_endsWithLoanShr_here, (fun h => False.elim (h rfl)), rfl, .loanShr_fresh (.borrowShr ℓ)⟩
  | sym hplain hfresh hsize hty =>
    obtain ⟨rfl, _⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_sym _ _) hlook_f
    simp only [Val.lookup, Option.some.injEq] at hlook_f; subst hlook_f
    simp only [Val.update, Option.some.injEq] at hupd_f; subst hupd_f
    left
    refine ⟨.here, _, .loanShr ℓ_r _, .here (.sym hplain hfresh hsize hty), rfl, ?_,
      Hole.ValHole.not_endsWithLoanShr_here, (fun h => False.elim (h rfl)), rfl,
      .loanShr_fresh (.sym hplain hfresh hsize hty)⟩
    intro ℓ w hEq; subst hEq; simp [Val.isPlainVal] at hplain
  | left τ hinner ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook_f; subst hlook_f
      simp only [Val.update, Option.some.injEq] at hupd_f; subst hupd_f
      left
      exact ⟨.here, _, _, .here (.left τ hinner), rfl, (fun _ _ h => nomatch h),
        Hole.ValHole.not_endsWithLoanShr_here, (fun h => False.elim (h rfl)), rfl,
        .loanShr_fresh (.left τ hinner)⟩
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_f
      rw [Val.update_prepend_eq] at hupd_f
      simp only [Option.map_eq_some_iff] at hupd_f
      obtain ⟨v_f₀', hupd_f₀, rfl⟩ := hupd_f
      have hnotStep_f' : ¬ Hole.ValHole.EndsWithLoanShr vh_f' :=
        fun h => hnotStep_f (Hole.ValHole.endsWithLoanShr_prepend .left h)
      rcases ih hlook_f hnotStep_f' hupd_f₀ with
        ⟨vh_l', u_l, v₀', hsync', hlook_l', hnotLoan_l, hnotStep_l', _, hupd_l', hpart'⟩ |
        ⟨vh_l', ℓ_a, u_l, u_k, splits_u, pre, suf, hsync', hkept, hpart'⟩
      · left
        refine ⟨Hole.ValHole.prepend .left vh_l', u_l, .left v₀' τ, .left τ hsync',
          by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
          Hole.ValHole.not_endsWithLoanShr_prepend_of_ne hnotStep_l' (by decide),
          fun _ => Hole.ValHole.prepend_ne_here .left vh_l',
          Val.update_prepend_left hupd_l', .left τ hpart'⟩
      · right
        exact ⟨Hole.ValHole.prepend .left vh_l', ℓ_a, u_l, u_k, splits_u, pre, suf,
          .left τ hsync', .left τ hkept, .left τ hpart'⟩
  | right τ hinner ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook_f; subst hlook_f
      simp only [Val.update, Option.some.injEq] at hupd_f; subst hupd_f
      left
      exact ⟨.here, _, _, .here (.right τ hinner), rfl, (fun _ _ h => nomatch h),
        Hole.ValHole.not_endsWithLoanShr_here, (fun h => False.elim (h rfl)), rfl,
        .loanShr_fresh (.right τ hinner)⟩
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_f
      rw [Val.update_prepend_eq] at hupd_f
      simp only [Option.map_eq_some_iff] at hupd_f
      obtain ⟨v_f₀', hupd_f₀, rfl⟩ := hupd_f
      have hnotStep_f' : ¬ Hole.ValHole.EndsWithLoanShr vh_f' :=
        fun h => hnotStep_f (Hole.ValHole.endsWithLoanShr_prepend .right h)
      rcases ih hlook_f hnotStep_f' hupd_f₀ with
        ⟨vh_l', u_l, v₀', hsync', hlook_l', hnotLoan_l, hnotStep_l', _, hupd_l', hpart'⟩ |
        ⟨vh_l', ℓ_a, u_l, u_k, splits_u, pre, suf, hsync', hkept, hpart'⟩
      · left
        refine ⟨Hole.ValHole.prepend .right vh_l', u_l, .right v₀' τ, .right τ hsync',
          by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
          Hole.ValHole.not_endsWithLoanShr_prepend_of_ne hnotStep_l' (by decide),
          fun _ => Hole.ValHole.prepend_ne_here .right vh_l',
          Val.update_prepend_right hupd_l', .right τ hpart'⟩
      · right
        exact ⟨Hole.ValHole.prepend .right vh_l', ℓ_a, u_l, u_k, splits_u, pre, suf,
          .right τ hsync', .right τ hkept, .right τ hpart'⟩
  | pair ha hb hdisj iha ihb =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook_f; subst hlook_f
      simp only [Val.update, Option.some.injEq] at hupd_f; subst hupd_f
      left
      exact ⟨.here, _, _, .here (.pair ha hb hdisj), rfl, (fun _ _ h => nomatch h),
        Hole.ValHole.not_endsWithLoanShr_here, (fun h => False.elim (h rfl)), rfl,
        .loanShr_fresh (.pair ha hb hdisj)⟩
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_f
      · rw [Val.update_prepend_eq] at hupd_f
        simp only [Option.map_eq_some_iff] at hupd_f
        obtain ⟨a_f', hupd_fa, rfl⟩ := hupd_f
        have hnotStep_f' : ¬ Hole.ValHole.EndsWithLoanShr vh_f' :=
          fun h => hnotStep_f (Hole.ValHole.endsWithLoanShr_prepend .fst h)
        rcases iha hlook_f hnotStep_f' hupd_fa with
          ⟨vh_l', u_l, a', hsync', hlook_l', hnotLoan_l, hnotStep_l', _, hupd_l', hpart_a'⟩ |
          ⟨vh_l', ℓ_a, u_l, u_k, splits_u, pre, suf, hsync', hkept, hpart_a'⟩
        · left
          refine ⟨Hole.ValHole.prepend .fst vh_l', u_l, .pair a' _, .fst hsync' hb,
            by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
            Hole.ValHole.not_endsWithLoanShr_prepend_of_ne hnotStep_l' (by decide),
            fun _ => Hole.ValHole.prepend_ne_here .fst vh_l',
            Val.update_prepend_fst hupd_l',
            .pair hpart_a' hb (by
              intro σ
              rw [Val.containsSym_update_loanShr hlook_f hupd_fa σ]
              exact hdisj σ)⟩
        · right
          refine ⟨Hole.ValHole.prepend .fst vh_l', ℓ_a, u_l, u_k, splits_u, pre, suf ++ _,
            .fst hsync' hb, .fst hkept hb hdisj, ?_⟩
          simpa [List.append_assoc] using SharedReborrowVal.pair hpart_a' hb (by
            intro σ
            rw [Val.containsSym_update_loanShr hlook_f hupd_fa σ]
            exact hdisj σ)
      · rw [Val.update_prepend_eq] at hupd_f
        simp only [Option.map_eq_some_iff] at hupd_f
        obtain ⟨b_f', hupd_fb, rfl⟩ := hupd_f
        have hnotStep_f' : ¬ Hole.ValHole.EndsWithLoanShr vh_f' :=
          fun h => hnotStep_f (Hole.ValHole.endsWithLoanShr_prepend .snd h)
        rcases ihb hlook_f hnotStep_f' hupd_fb with
          ⟨vh_l', u_l, b', hsync', hlook_l', hnotLoan_l, hnotStep_l', _, hupd_l', hpart_b'⟩ |
          ⟨vh_l', ℓ_a, u_l, u_k, splits_u, pre, suf, hsync', hkept, hpart_b'⟩
        · left
          refine ⟨Hole.ValHole.prepend .snd vh_l', u_l, .pair _ b', .snd ha hsync',
            by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
            Hole.ValHole.not_endsWithLoanShr_prepend_of_ne hnotStep_l' (by decide),
            fun _ => Hole.ValHole.prepend_ne_here .snd vh_l',
            Val.update_prepend_snd hupd_l',
            .pair ha hpart_b' (by
              intro σ
              rw [Val.containsSym_update_loanShr hlook_f hupd_fb σ]
              exact hdisj σ)⟩
        · right
          refine ⟨Hole.ValHole.prepend .snd vh_l', ℓ_a, u_l, u_k, splits_u, _ ++ pre, suf,
            .snd ha hsync', .snd ha hkept hdisj, ?_⟩
          simpa [List.append_assoc] using SharedReborrowVal.pair ha hpart_b' (by
            intro σ
            rw [Val.containsSym_update_loanShr hlook_f hupd_fb σ]
            exact hdisj σ)
  | loanShr_keep hinner ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook_f; subst hlook_f
      simp only [Val.update, Option.some.injEq] at hupd_f; subst hupd_f
      right
      exact ⟨.here, _, _, _, _, [], _, .here (.loanShr_keep hinner),
        .here hinner, .loanShr_split_keep hinner⟩
    · have hne_f : Hole.ValHole.prepend δ₀ vh_f' ≠ .here := Hole.ValHole.prepend_ne_here δ₀ vh_f'
      rcases ih hlook_f hnotStep_f hupd_f with
        ⟨vh_l', u_l, v₀', hsync', hlook_l', hnotLoan_l, hnotStep_l', hne_here_l', hupd_l', hpart'⟩ |
        ⟨vh_l', ℓ_a, u_l, u_k, splits_u, pre, suf, hsync', hkept, hpart'⟩
      · have hne_l' : vh_l' ≠ .here := hne_here_l' hne_f
        left
        refine ⟨Hole.ValHole.prepend .loanShr vh_l', u_l, .loanShr _ v₀',
          .loanShr_keep hne_f hsync',
          by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
          Hole.ValHole.not_endsWithLoanShr_prepend_loanShr_of_ne_here hnotStep_l' hne_l',
          fun _ => Hole.ValHole.prepend_ne_here .loanShr vh_l',
          Val.update_prepend_loanShr hupd_l', .loanShr_keep hpart'⟩
      · right
        exact ⟨Hole.ValHole.prepend .loanShr vh_l', ℓ_a, u_l, u_k, splits_u, pre, suf,
          .loanShr_keep hne_f hsync', .loanShr_keep hkept, .loanShr_keep hpart'⟩
  | loanShr_fresh hinner ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook_f
      exact False.elim (hnotLoan_f _ _ hlook_f.symm)
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_f
      rw [Val.update_prepend_eq] at hupd_f
      simp only [Option.map_eq_some_iff] at hupd_f
      obtain ⟨v_f₀', hupd_f₀, rfl⟩ := hupd_f
      have hne_here_f : vh_f' ≠ .here := fun hEq => by
        subst hEq; exact hnotStep_f ⟨.here, rfl⟩
      have hnotStep_f' : ¬ Hole.ValHole.EndsWithLoanShr vh_f' :=
        fun h => hnotStep_f (Hole.ValHole.endsWithLoanShr_prepend .loanShr h)
      rcases ih hlook_f hnotStep_f' hupd_f₀ with
        ⟨vh_l', u_l, v₀', hsync', hlook_l', hnotLoan_l, hnotStep_l', hne_here_l', hupd_l', hpart'⟩ |
        ⟨vh_l', ℓ_a, u_l, u_k, splits_u, pre, suf, hsync', hkept, hpart'⟩
      · left
        refine ⟨Hole.ValHole.prepend .loanShr vh_l', u_l, .loanShr _ v₀', .loanShr_fresh hsync',
          by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
          Hole.ValHole.not_endsWithLoanShr_prepend_loanShr_of_ne_here hnotStep_l' (hne_here_l' hne_here_f),
          fun _ => Hole.ValHole.prepend_ne_here .loanShr vh_l',
          Val.update_prepend_loanShr hupd_l', .loanShr_fresh hpart'⟩
      · right
        exact ⟨Hole.ValHole.prepend .loanShr vh_l', ℓ_a, u_l, u_k, splits_u, pre, suf,
          .loanShr_fresh hsync', .loanShr_fresh hkept, .loanShr_fresh hpart'⟩
  | loanShr_split_keep hinner ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook_f
      exact False.elim (hnotLoan_f _ _ hlook_f.symm)
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_f
      rw [Val.update_prepend_eq] at hupd_f
      simp only [Option.map_eq_some_iff] at hupd_f
      obtain ⟨v_f₀', hupd_f₀, rfl⟩ := hupd_f
      have hne_here_f : vh_f' ≠ .here := fun hEq => by
        subst hEq; exact hnotStep_f ⟨.here, rfl⟩
      have hnotStep_f' : ¬ Hole.ValHole.EndsWithLoanShr vh_f' :=
        fun h => hnotStep_f (Hole.ValHole.endsWithLoanShr_prepend .loanShr h)
      rcases ih hlook_f hnotStep_f' hupd_f₀ with
        ⟨vh_l', u_l, v₀', hsync', hlook_l', hnotLoan_l, hnotStep_l', hne_here_l', hupd_l', hpart'⟩ |
        ⟨vh_l', ℓ_a, u_l, u_k, splits_u, pre, suf, hsync', hkept, hpart'⟩
      · left
        refine ⟨Hole.ValHole.prepend .loanShr vh_l', u_l, .loanShr _ v₀', .loanShr_split_keep hsync',
          by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
          Hole.ValHole.not_endsWithLoanShr_prepend_loanShr_of_ne_here hnotStep_l' (hne_here_l' hne_here_f),
          fun _ => Hole.ValHole.prepend_ne_here .loanShr vh_l',
          Val.update_prepend_loanShr hupd_l', .loanShr_split_keep hpart'⟩
      · right
        exact ⟨Hole.ValHole.prepend .loanShr vh_l', ℓ_a, u_l, u_k, splits_u,
          (_, _) :: pre, suf, .loanShr_split_keep hsync', .loanShr_split_keep hkept,
          .loanShr_split_keep hpart'⟩
  | loanShr_split_fresh hinner ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook_f
      exact False.elim (hnotLoan_f _ _ hlook_f.symm)
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_f
      rw [Val.update_prepend_eq] at hupd_f
      simp only [Option.map_eq_some_iff] at hupd_f
      obtain ⟨v_f₀', hupd_f₀, rfl⟩ := hupd_f
      have hne_here_f : vh_f' ≠ .here := fun hEq => by
        subst hEq; exact hnotStep_f ⟨.here, rfl⟩
      have hnotStep_f' : ¬ Hole.ValHole.EndsWithLoanShr vh_f' :=
        fun h => hnotStep_f (Hole.ValHole.endsWithLoanShr_prepend .loanShr h)
      rcases ih hlook_f hnotStep_f' hupd_f₀ with
        ⟨vh_l', u_l, v₀', hsync', hlook_l', hnotLoan_l, hnotStep_l', hne_here_l', hupd_l', hpart'⟩ |
        ⟨vh_l', ℓ_a, u_l, u_k, splits_u, pre, suf, hsync', hkept, hpart'⟩
      · left
        refine ⟨Hole.ValHole.prepend .loanShr vh_l', u_l, .loanShr _ v₀', .loanShr_split_fresh hsync',
          by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
          Hole.ValHole.not_endsWithLoanShr_prepend_loanShr_of_ne_here hnotStep_l' (hne_here_l' hne_here_f),
          fun _ => Hole.ValHole.prepend_ne_here .loanShr vh_l',
          Val.update_prepend_loanShr hupd_l', .loanShr_split_fresh hpart'⟩
      · right
        exact ⟨Hole.ValHole.prepend .loanShr vh_l', ℓ_a, u_l, u_k, splits_u,
          (_, _) :: pre, suf, .loanShr_split_fresh hsync', .loanShr_split_fresh hkept,
          .loanShr_split_fresh hpart'⟩

private theorem SharedReborrowVal.keep_wrap_of_isPlainVal_here_priv {Ω : State} {v u v' : Val}
    {ℓ_r : Loan} (base : Nat)
    (hbase : Ω.maxSym < base)
    (hv : v.isPlainVal = Bool.true)
    (hlook : v.lookup .here = some u)
    (hupd : v.update .here (.loanShr ℓ_r u) = some v') :
    ∃ w_f_mid : Val,
      SharedReborrowVal Ω v' v' w_f_mid [] ∧
      w_f_mid.isPlainVal = Bool.true ∧
      w_f_mid.sizeof = v.sizeof ∧
      w_f_mid.ty = v.ty ∧
      (∀ σ : SymId, σ < base → w_f_mid.containsSym σ = Bool.false) := by
  simp only [Val.lookup, Option.some.injEq] at hlook
  simp only [Val.update, Option.some.injEq] at hupd
  subst hlook; subst hupd
  refine ⟨.sym base v.ty,
    .loanShr_keep (.sym hv (State.freshSym_of_maxSym_lt hbase) v.sizeof_ty.symm rfl),
    rfl, v.sizeof_ty, rfl, ?_⟩
  intro σ hlt; exact beq_false_of_ne (Nat.ne_of_lt hlt)

private theorem SharedReborrowVal.keep_wrap_of_isPlainVal_priv {Ω : State} {v u v' : Val}
    {vh : ValHole} {ℓ_r : Loan} (base : Nat)
    (hbase : Ω.maxSym < base)
    (hv : v.isPlainVal = Bool.true)
    (hlook : v.lookup vh = some u)
    (hupd : v.update vh (.loanShr ℓ_r u) = some v') :
    ∃ w_f_mid : Val,
      SharedReborrowVal Ω v' v' w_f_mid [] ∧
      w_f_mid.isPlainVal = Bool.true ∧
      w_f_mid.sizeof = v.sizeof ∧
      w_f_mid.ty = v.ty ∧
      (∀ σ : SymId, σ < base → w_f_mid.containsSym σ = Bool.false) := by
  induction v generalizing vh v' base with
  | lit l =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · exact SharedReborrowVal.keep_wrap_of_isPlainVal_here_priv base hbase hv hlook hupd
    · cases δ₀ <;> simp [Val.lookup_prepend_eq] at hlook
  | sym σ₀ τ₀ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · exact SharedReborrowVal.keep_wrap_of_isPlainVal_here_priv base hbase hv hlook hupd
    · cases δ₀ <;> simp [Val.lookup_prepend_eq] at hlook
  | left v₀ τ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · exact SharedReborrowVal.keep_wrap_of_isPlainVal_here_priv base hbase hv hlook hupd
    · simp only [Val.isPlainVal] at hv
      cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook
      rw [Val.update_prepend_eq] at hupd
      simp only [Option.map_eq_some_iff] at hupd
      obtain ⟨v₀', hupd₀, rfl⟩ := hupd
      obtain ⟨w₀, hpart₀, hplain₀, hsz₀, hty₀, hno₀⟩ := ih base hbase hv hlook hupd₀
      exact ⟨.left w₀ τ, .left τ hpart₀, hplain₀,
        by simp [Val.sizeof, hsz₀], by simp [Val.ty, hty₀], hno₀⟩
  | right v₀ τ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · exact SharedReborrowVal.keep_wrap_of_isPlainVal_here_priv base hbase hv hlook hupd
    · simp only [Val.isPlainVal] at hv
      cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook
      rw [Val.update_prepend_eq] at hupd
      simp only [Option.map_eq_some_iff] at hupd
      obtain ⟨v₀', hupd₀, rfl⟩ := hupd
      obtain ⟨w₀, hpart₀, hplain₀, hsz₀, hty₀, hno₀⟩ := ih base hbase hv hlook hupd₀
      exact ⟨.right w₀ τ, .right τ hpart₀, hplain₀,
        by simp [Val.sizeof, hsz₀], by simp [Val.ty, hty₀], hno₀⟩
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · exact SharedReborrowVal.keep_wrap_of_isPlainVal_here_priv base hbase hv hlook hupd
    · simp only [Val.isPlainVal, Bool.and_eq_true] at hv
      cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook
      · rw [Val.update_prepend_eq] at hupd
        simp only [Option.map_eq_some_iff] at hupd
        obtain ⟨a', hupd_a, rfl⟩ := hupd
        obtain ⟨w_a, hpart_a, hplain_a, hsz_a, hty_a, hno_a⟩ :=
          iha (base + 1) (Nat.lt_succ_of_lt hbase) hv.1 hlook hupd_a
        have hb_part : SharedReborrowVal Ω b b (.sym base b.ty) [] :=
          .sym hv.2 (State.freshSym_of_maxSym_lt hbase) b.sizeof_ty.symm rfl
        refine ⟨.pair w_a (.sym base b.ty), .pair hpart_a hb_part ?_, ?_, ?_, ?_, ?_⟩
        · intro σ
          by_cases hEq : σ = base
          · rw [hEq]; exact Or.inl (hno_a base (Nat.lt_succ_self base))
          · exact Or.inr (beq_false_of_ne hEq)
        · simp [Val.isPlainVal, hplain_a]
        · simp [Val.sizeof, hsz_a, b.sizeof_ty]
        · simp [Val.ty, hty_a]
        · intro σ hlt
          simp [Val.containsSym, hno_a σ (Nat.lt_succ_of_lt hlt), beq_false_of_ne (Nat.ne_of_lt hlt)]
      · rw [Val.update_prepend_eq] at hupd
        simp only [Option.map_eq_some_iff] at hupd
        obtain ⟨b', hupd_b, rfl⟩ := hupd
        obtain ⟨w_b, hpart_b, hplain_b, hsz_b, hty_b, hno_b⟩ :=
          ihb (base + 1) (Nat.lt_succ_of_lt hbase) hv.2 hlook hupd_b
        have ha_part : SharedReborrowVal Ω a a (.sym base a.ty) [] :=
          .sym hv.1 (State.freshSym_of_maxSym_lt hbase) a.sizeof_ty.symm rfl
        refine ⟨.pair (.sym base a.ty) w_b, .pair ha_part hpart_b ?_, ?_, ?_, ?_, ?_⟩
        · intro σ
          by_cases hEq : σ = base
          · rw [hEq]; exact Or.inr (hno_b base (Nat.lt_succ_self base))
          · exact Or.inl (beq_false_of_ne hEq)
        · simp [Val.isPlainVal, hplain_b]
        · simp [Val.sizeof, hsz_b, a.sizeof_ty]
        · simp [Val.ty, hty_b]
        · intro σ hlt
          simp [Val.containsSym, hno_b σ (Nat.lt_succ_of_lt hlt), beq_false_of_ne (Nat.ne_of_lt hlt)]
  | bot _ | borrowShr _ | borrowMut _ _ | borrowRes _
  | loanShr _ _ | loanMut _ _ | ignored _ =>
    simp [Val.isPlainVal] at hv

private theorem Val.containsSym_false_of_update_sym_priv {u w_sym u' : Val} {vh : ValHole} {σ₀ σ : SymId} {τ : Ty}
    (hlook : u.lookup vh = some w_sym)
    (hupd : u.update vh (.sym σ₀ τ) = some u')
    (hw : w_sym.containsSym σ = Bool.false)
    (hfalse : u'.containsSym σ = Bool.false) :
    u.containsSym σ = Bool.false := by
  induction u generalizing vh u' with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hw
    · cases δ₀ <;> simp [Val.lookup_prepend_eq] at hlook
  | left v₀ τ₁ ih | right v₀ τ₁ ih | borrowMut _ v₀ ih | loanShr _ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hw
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook
      rw [Val.update_prepend_eq] at hupd
      obtain ⟨v₀', hv₀', rfl⟩ := Option.map_eq_some_iff.mp hupd
      exact ih hlook hv₀' hfalse
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hw
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook
      · rw [Val.update_prepend_eq] at hupd
        obtain ⟨a', ha', rfl⟩ := Option.map_eq_some_iff.mp hupd
        simp only [Val.containsSym, Bool.or_eq_false_iff] at hfalse ⊢
        exact ⟨iha hlook ha' hfalse.1, hfalse.2⟩
      · rw [Val.update_prepend_eq] at hupd
        obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hupd
        simp only [Val.containsSym, Bool.or_eq_false_iff] at hfalse ⊢
        exact ⟨hfalse.1, ihb hlook hb' hfalse.2⟩

private theorem Val.containsSym_true_of_update_sym_priv {u w_sym u' : Val} {vh : ValHole} {σ₀ : SymId} {τ : Ty}
    (hlook : u.lookup vh = some w_sym)
    (hupd : u.update vh (.sym σ₀ τ) = some u') :
    u'.containsSym σ₀ = Bool.true := by
  induction u generalizing vh u' with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd
      simp [Val.containsSym]
    · cases δ₀ <;> simp [Val.lookup_prepend_eq] at hlook
  | left v₀ τ₁ ih | right v₀ τ₁ ih | borrowMut _ v₀ ih | loanShr _ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd
      simp [Val.containsSym]
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook
      rw [Val.update_prepend_eq] at hupd
      obtain ⟨v₀', hv₀', rfl⟩ := Option.map_eq_some_iff.mp hupd
      simpa [Val.containsSym] using ih hlook hv₀'
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd
      simp [Val.containsSym]
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook
      · rw [Val.update_prepend_eq] at hupd
        obtain ⟨a', ha', rfl⟩ := Option.map_eq_some_iff.mp hupd
        simp [Val.containsSym, iha hlook ha']
      · rw [Val.update_prepend_eq] at hupd
        obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hupd
        simp [Val.containsSym, ihb hlook hb']

private theorem SharedReborrowVal.sync_wrap_or_split_fresh_of_lookup_keep_aux {Ω : State}
    {v v_k v_f u_k v'_k : Val} {splits : List (Loan × Loan)} {vh_k : ValHole} {ℓ_r : Loan}
    (base : Nat) (hbase : max Ω.maxSym v_f.maxSym < base)
    (hpart : SharedReborrowVal Ω v v_k v_f splits)
    (hlook_k : v_k.lookup vh_k = some u_k)
    (hnotLoan_k : ∀ ℓ w, u_k ≠ .loanShr ℓ w)
    (hnotStep_k : ¬ Hole.ValHole.EndsWithLoanShr vh_k)
    (hupd_k : v_k.update vh_k (.loanShr ℓ_r u_k) = some v'_k) :
    (∃ vh_l u_l v',
      SharedReborrowSyncKeep Ω v v_k v_f splits vh_k vh_l ∧
      v.lookup vh_l = some u_l ∧
      (∀ ℓ w, u_l ≠ .loanShr ℓ w) ∧
      ¬ Hole.ValHole.EndsWithLoanShr vh_l ∧
      (vh_k ≠ .here → vh_l ≠ .here) ∧
      v.update vh_l (.loanShr ℓ_r u_l) = some v' ∧
      SharedReborrowVal Ω v' v'_k v_f splits) ∨
    (∃ vh_l u_l v' vh_f_sym w_sym σ τ v_f_mid,
      SharedReborrowSyncKeep Ω v v_k v_f splits vh_k vh_l ∧
      v.lookup vh_l = some u_l ∧
      (∀ ℓ w, u_l ≠ .loanShr ℓ w) ∧
      ¬ Hole.ValHole.EndsWithLoanShr vh_l ∧
      (vh_k ≠ .here → vh_l ≠ .here) ∧
      v.update vh_l (.loanShr ℓ_r u_l) = some v' ∧
      SharedReborrowVal Ω v' v'_k v_f_mid splits ∧
      v_f_mid.lookup vh_f_sym = some w_sym ∧
      v_f_mid.update vh_f_sym (.sym σ τ) = some v_f ∧
      v_f_mid.containsSym σ = Bool.false ∧
      (∀ σ' : SymId, σ' < base → w_sym.containsSym σ' = Bool.false) ∧
      w_sym.isPlainVal = Bool.true ∧
      Ω.FreshSym σ ∧
      w_sym.sizeof = τ.sizeof ∧
      w_sym.ty = τ) ∨
    (∃ vh_l ℓ_a u_l u_f splits_u pre suf,
      SharedReborrowSyncKeep Ω v v_k v_f splits vh_k vh_l ∧
      SharedReborrowFreshLoanAt Ω ℓ_a vh_l vh_k v v_k v_f splits u_l u_k u_f splits_u pre suf ∧
      SharedReborrowVal Ω v v'_k v_f (pre ++ (ℓ_a, ℓ_r) :: suf)) := by
  induction hpart generalizing vh_k v'_k with
  | lit l =>
    obtain ⟨rfl, _⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_lit l) hlook_k
    simp only [Val.lookup, Option.some.injEq] at hlook_k; subst hlook_k
    simp only [Val.update, Option.some.injEq] at hupd_k; subst hupd_k
    left
    exact ⟨.here, .lit l, .loanShr ℓ_r (.lit l), .here (.lit l), rfl, (fun _ _ h => nomatch h),
      Hole.ValHole.not_endsWithLoanShr_here, (fun h => False.elim (h rfl)), rfl, .loanShr_keep (.lit l)⟩
  | borrowShr ℓ =>
    obtain ⟨rfl, _⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ) hlook_k
    simp only [Val.lookup, Option.some.injEq] at hlook_k; subst hlook_k
    simp only [Val.update, Option.some.injEq] at hupd_k; subst hupd_k
    left
    exact ⟨.here, .borrowShr ℓ, .loanShr ℓ_r (.borrowShr ℓ), .here (.borrowShr ℓ), rfl, (fun _ _ h => nomatch h),
      Hole.ValHole.not_endsWithLoanShr_here, (fun h => False.elim (h rfl)), rfl, .loanShr_keep (.borrowShr ℓ)⟩
  | @sym v_s σ τ hplain hfresh hsize hty =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh_k', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook_k; subst hlook_k
      simp only [Val.update, Option.some.injEq] at hupd_k; subst hupd_k
      left
      refine ⟨.here, v_s, .loanShr ℓ_r v_s, .here (.sym hplain hfresh hsize hty), rfl, hnotLoan_k,
        Hole.ValHole.not_endsWithLoanShr_here, (fun h => False.elim (h rfl)), rfl,
        .loanShr_keep (.sym hplain hfresh hsize hty)⟩
    · right; left
      have hbase_Ω : Ω.maxSym < base := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hbase
      have hbase_σ : σ < base := by
        have hle : σ ≤ (Val.sym σ τ).maxSym := Nat.le_refl _
        exact Nat.lt_of_le_of_lt (Nat.le_trans hle (Nat.le_max_right _ _)) hbase
      obtain ⟨w_sym, hpart_w, hplain_w, hsz_w, hty_w, hno_w⟩ :=
        SharedReborrowVal.keep_wrap_of_isPlainVal_priv base hbase_Ω hplain hlook_k hupd_k
      refine ⟨Hole.ValHole.prepend δ₀ vh_k', u_k, v'_k, .here, w_sym, σ, τ, w_sym,
        .sym hplain hfresh hsize hty hlook_k,
        hlook_k, hnotLoan_k, hnotStep_k, id, hupd_k,
        hpart_w, rfl, rfl, hno_w σ hbase_σ, hno_w,
        hplain_w, hfresh, hsz_w.trans hsize, hty_w.trans hty⟩
  | left τ hinner ih =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh_k', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook_k; subst hlook_k
      simp only [Val.update, Option.some.injEq] at hupd_k; subst hupd_k
      left
      exact ⟨.here, _, _, .here (.left τ hinner), rfl, (fun _ _ h => nomatch h),
        Hole.ValHole.not_endsWithLoanShr_here, (fun h => False.elim (h rfl)), rfl,
        .loanShr_keep (.left τ hinner)⟩
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_k
      rw [Val.update_prepend_eq] at hupd_k
      simp only [Option.map_eq_some_iff] at hupd_k
      obtain ⟨v_k₀', hupd_k₀, rfl⟩ := hupd_k
      have hnotStep_k' : ¬ Hole.ValHole.EndsWithLoanShr vh_k' :=
        fun h => hnotStep_k (Hole.ValHole.endsWithLoanShr_prepend .left h)
      rcases ih hbase hlook_k hnotStep_k' hupd_k₀ with
        ⟨vh_l', u_l, v₀', hsync', hlook_l', hnotLoan_l, hnotStep_l', _, hupd_l', hpart'⟩ |
        ⟨vh_l', u_l, v₀', vh_f_sym, w_sym, σ, τ_s, v_f_mid,
          hsync', hlook_l', hnotLoan_l, hnotStep_l', _, hupd_l', hpart',
          hlook_sym, hupd_sym, hno_sym, hno_w, hplain_w, hfresh_s, hsize_w, hty_w⟩ |
        ⟨vh_l', ℓ_a, u_l, u_f, splits_u, pre, suf, hsync', hfresh_at, hpart'⟩
      · left
        refine ⟨Hole.ValHole.prepend .left vh_l', u_l, .left v₀' τ, .left τ hsync',
          by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
          Hole.ValHole.not_endsWithLoanShr_prepend_of_ne hnotStep_l' (by decide),
          fun _ => Hole.ValHole.prepend_ne_here .left vh_l',
          Val.update_prepend_left hupd_l', .left τ hpart'⟩
      · right; left
        refine ⟨Hole.ValHole.prepend .left vh_l', u_l, .left v₀' τ,
          Hole.ValHole.prepend .left vh_f_sym, w_sym, σ, τ_s, .left v_f_mid τ,
          .left τ hsync',
          by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
          Hole.ValHole.not_endsWithLoanShr_prepend_of_ne hnotStep_l' (by decide),
          fun _ => Hole.ValHole.prepend_ne_here .left vh_l',
          Val.update_prepend_left hupd_l', .left τ hpart',
          by simpa [Val.lookup_prepend_eq] using hlook_sym,
          Val.update_prepend_left hupd_sym,
          by simpa [Val.containsSym] using hno_sym,
          hno_w, hplain_w, hfresh_s, hsize_w, hty_w⟩
      · right; right
        exact ⟨Hole.ValHole.prepend .left vh_l', ℓ_a, u_l, u_f, splits_u, pre, suf,
          .left τ hsync', .left τ hfresh_at, .left τ hpart'⟩
  | right τ hinner ih =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh_k', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook_k; subst hlook_k
      simp only [Val.update, Option.some.injEq] at hupd_k; subst hupd_k
      left
      exact ⟨.here, _, _, .here (.right τ hinner), rfl, (fun _ _ h => nomatch h),
        Hole.ValHole.not_endsWithLoanShr_here, (fun h => False.elim (h rfl)), rfl,
        .loanShr_keep (.right τ hinner)⟩
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_k
      rw [Val.update_prepend_eq] at hupd_k
      simp only [Option.map_eq_some_iff] at hupd_k
      obtain ⟨v_k₀', hupd_k₀, rfl⟩ := hupd_k
      have hnotStep_k' : ¬ Hole.ValHole.EndsWithLoanShr vh_k' :=
        fun h => hnotStep_k (Hole.ValHole.endsWithLoanShr_prepend .right h)
      rcases ih hbase hlook_k hnotStep_k' hupd_k₀ with
        ⟨vh_l', u_l, v₀', hsync', hlook_l', hnotLoan_l, hnotStep_l', _, hupd_l', hpart'⟩ |
        ⟨vh_l', u_l, v₀', vh_f_sym, w_sym, σ, τ_s, v_f_mid,
          hsync', hlook_l', hnotLoan_l, hnotStep_l', _, hupd_l', hpart',
          hlook_sym, hupd_sym, hno_sym, hno_w, hplain_w, hfresh_s, hsize_w, hty_w⟩ |
        ⟨vh_l', ℓ_a, u_l, u_f, splits_u, pre, suf, hsync', hfresh_at, hpart'⟩
      · left
        refine ⟨Hole.ValHole.prepend .right vh_l', u_l, .right v₀' τ, .right τ hsync',
          by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
          Hole.ValHole.not_endsWithLoanShr_prepend_of_ne hnotStep_l' (by decide),
          fun _ => Hole.ValHole.prepend_ne_here .right vh_l',
          Val.update_prepend_right hupd_l', .right τ hpart'⟩
      · right; left
        refine ⟨Hole.ValHole.prepend .right vh_l', u_l, .right v₀' τ,
          Hole.ValHole.prepend .right vh_f_sym, w_sym, σ, τ_s, .right v_f_mid τ,
          .right τ hsync',
          by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
          Hole.ValHole.not_endsWithLoanShr_prepend_of_ne hnotStep_l' (by decide),
          fun _ => Hole.ValHole.prepend_ne_here .right vh_l',
          Val.update_prepend_right hupd_l', .right τ hpart',
          by simpa [Val.lookup_prepend_eq] using hlook_sym,
          Val.update_prepend_right hupd_sym,
          by simpa [Val.containsSym] using hno_sym,
          hno_w, hplain_w, hfresh_s, hsize_w, hty_w⟩
      · right; right
        exact ⟨Hole.ValHole.prepend .right vh_l', ℓ_a, u_l, u_f, splits_u, pre, suf,
          .right τ hsync', .right τ hfresh_at, .right τ hpart'⟩
  | @pair a a_k a_f b b_k b_f splits_a splits_b ha hb hdisj iha ihb =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh_k', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook_k; subst hlook_k
      simp only [Val.update, Option.some.injEq] at hupd_k; subst hupd_k
      left
      exact ⟨.here, _, _, .here (.pair ha hb hdisj), rfl, (fun _ _ h => nomatch h),
        Hole.ValHole.not_endsWithLoanShr_here, (fun h => False.elim (h rfl)), rfl,
        .loanShr_keep (.pair ha hb hdisj)⟩
    · simp only [Val.maxSym] at hbase
      have hbase_a : max Ω.maxSym a_f.maxSym < base := by omega
      have hbase_b : max Ω.maxSym b_f.maxSym < base := by omega
      have ha_max : a_f.maxSym < base := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hbase_a
      have hb_max : b_f.maxSym < base := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hbase_b
      cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_k
      · rw [Val.update_prepend_eq] at hupd_k
        simp only [Option.map_eq_some_iff] at hupd_k
        obtain ⟨a_k', hupd_ka, rfl⟩ := hupd_k
        have hnotStep_k' : ¬ Hole.ValHole.EndsWithLoanShr vh_k' :=
          fun h => hnotStep_k (Hole.ValHole.endsWithLoanShr_prepend .fst h)
        rcases iha hbase_a hlook_k hnotStep_k' hupd_ka with
          ⟨vh_l', u_l, a', hsync', hlook_l', hnotLoan_l, hnotStep_l', _, hupd_l', hpart_a'⟩ |
          ⟨vh_l', u_l, a', vh_f_sym, w_sym, σ, τ_s, a_f_mid,
            hsync', hlook_l', hnotLoan_l, hnotStep_l', _, hupd_l', hpart_a',
            hlook_sym, hupd_sym, hno_sym, hno_w, hplain_w, hfresh_s, hsize_w, hty_w⟩ |
          ⟨vh_l', ℓ_a, u_l, u_f, splits_u, pre, suf, hsync', hfresh_at, hpart_a'⟩
        · left
          refine ⟨Hole.ValHole.prepend .fst vh_l', u_l, .pair a' _, .fst hsync' hb,
            by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
            Hole.ValHole.not_endsWithLoanShr_prepend_of_ne hnotStep_l' (by decide),
            fun _ => Hole.ValHole.prepend_ne_here .fst vh_l',
            Val.update_prepend_fst hupd_l',
            .pair hpart_a' hb hdisj⟩
        · right; left
          have hdisj_mid : ∀ σ' : SymId, a_f_mid.containsSym σ' = Bool.false ∨ b_f.containsSym σ' = Bool.false := by
            intro σ'
            by_cases hlt : σ' < base
            · rcases hdisj σ' with ha_f | hb_f
              · exact Or.inl (Val.containsSym_false_of_update_sym_priv hlook_sym hupd_sym (hno_w σ' hlt) ha_f)
              · exact Or.inr hb_f
            · exact Or.inr (Val.containsSym_false_of_maxSym_lt (Nat.lt_of_lt_of_le hb_max (Nat.le_of_not_lt hlt)))
          have hb_no_sym : b_f.containsSym σ = Bool.false := by
            rcases hdisj σ with ha_f | hb_f
            · rw [Val.containsSym_true_of_update_sym_priv hlook_sym hupd_sym] at ha_f
              cases ha_f
            · exact hb_f
          refine ⟨Hole.ValHole.prepend .fst vh_l', u_l, .pair a' _,
            Hole.ValHole.prepend .fst vh_f_sym, w_sym, σ, τ_s, .pair a_f_mid _,
            .fst hsync' hb,
            by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
            Hole.ValHole.not_endsWithLoanShr_prepend_of_ne hnotStep_l' (by decide),
            fun _ => Hole.ValHole.prepend_ne_here .fst vh_l',
            Val.update_prepend_fst hupd_l',
            .pair hpart_a' hb hdisj_mid,
            by simpa [Val.lookup_prepend_eq] using hlook_sym,
            Val.update_prepend_fst hupd_sym,
            by simp [Val.containsSym, hno_sym, hb_no_sym],
            hno_w, hplain_w, hfresh_s, hsize_w, hty_w⟩
        · right; right
          refine ⟨Hole.ValHole.prepend .fst vh_l', ℓ_a, u_l, u_f, splits_u, pre, suf ++ _,
            .fst hsync' hb, .fst hfresh_at hb hdisj, ?_⟩
          simpa [List.append_assoc] using SharedReborrowVal.pair hpart_a' hb hdisj
      · rw [Val.update_prepend_eq] at hupd_k
        simp only [Option.map_eq_some_iff] at hupd_k
        obtain ⟨b_k', hupd_kb, rfl⟩ := hupd_k
        have hnotStep_k' : ¬ Hole.ValHole.EndsWithLoanShr vh_k' :=
          fun h => hnotStep_k (Hole.ValHole.endsWithLoanShr_prepend .snd h)
        rcases ihb hbase_b hlook_k hnotStep_k' hupd_kb with
          ⟨vh_l', u_l, b', hsync', hlook_l', hnotLoan_l, hnotStep_l', _, hupd_l', hpart_b'⟩ |
          ⟨vh_l', u_l, b', vh_f_sym, w_sym, σ, τ_s, b_f_mid,
            hsync', hlook_l', hnotLoan_l, hnotStep_l', _, hupd_l', hpart_b',
            hlook_sym, hupd_sym, hno_sym, hno_w, hplain_w, hfresh_s, hsize_w, hty_w⟩ |
          ⟨vh_l', ℓ_a, u_l, u_f, splits_u, pre, suf, hsync', hfresh_at, hpart_b'⟩
        · left
          refine ⟨Hole.ValHole.prepend .snd vh_l', u_l, .pair _ b', .snd ha hsync',
            by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
            Hole.ValHole.not_endsWithLoanShr_prepend_of_ne hnotStep_l' (by decide),
            fun _ => Hole.ValHole.prepend_ne_here .snd vh_l',
            Val.update_prepend_snd hupd_l',
            .pair ha hpart_b' hdisj⟩
        · right; left
          have hdisj_mid : ∀ σ' : SymId, a_f.containsSym σ' = Bool.false ∨ b_f_mid.containsSym σ' = Bool.false := by
            intro σ'
            by_cases hlt : σ' < base
            · rcases hdisj σ' with ha_f | hb_f
              · exact Or.inl ha_f
              · exact Or.inr (Val.containsSym_false_of_update_sym_priv hlook_sym hupd_sym (hno_w σ' hlt) hb_f)
            · exact Or.inl (Val.containsSym_false_of_maxSym_lt (Nat.lt_of_lt_of_le ha_max (Nat.le_of_not_lt hlt)))
          have ha_no_sym : a_f.containsSym σ = Bool.false := by
            rcases hdisj σ with ha_f | hb_f
            · exact ha_f
            · rw [Val.containsSym_true_of_update_sym_priv hlook_sym hupd_sym] at hb_f
              cases hb_f
          refine ⟨Hole.ValHole.prepend .snd vh_l', u_l, .pair _ b',
            Hole.ValHole.prepend .snd vh_f_sym, w_sym, σ, τ_s, .pair _ b_f_mid,
            .snd ha hsync',
            by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
            Hole.ValHole.not_endsWithLoanShr_prepend_of_ne hnotStep_l' (by decide),
            fun _ => Hole.ValHole.prepend_ne_here .snd vh_l',
            Val.update_prepend_snd hupd_l',
            .pair ha hpart_b' hdisj_mid,
            by simpa [Val.lookup_prepend_eq] using hlook_sym,
            Val.update_prepend_snd hupd_sym,
            by simp [Val.containsSym, ha_no_sym, hno_sym],
            hno_w, hplain_w, hfresh_s, hsize_w, hty_w⟩
        · right; right
          refine ⟨Hole.ValHole.prepend .snd vh_l', ℓ_a, u_l, u_f, splits_u, _ ++ pre, suf,
            .snd ha hsync', .snd ha hfresh_at hdisj, ?_⟩
          simpa [List.append_assoc] using SharedReborrowVal.pair ha hpart_b' hdisj
  | loanShr_keep hinner ih =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh_k', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook_k
      exact False.elim (hnotLoan_k _ _ hlook_k.symm)
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_k
      rw [Val.update_prepend_eq] at hupd_k
      simp only [Option.map_eq_some_iff] at hupd_k
      obtain ⟨v_k₀', hupd_k₀, rfl⟩ := hupd_k
      have hne_here_k : vh_k' ≠ .here := fun hEq => by
        subst hEq; exact hnotStep_k ⟨.here, rfl⟩
      have hnotStep_k' : ¬ Hole.ValHole.EndsWithLoanShr vh_k' :=
        fun h => hnotStep_k (Hole.ValHole.endsWithLoanShr_prepend .loanShr h)
      rcases ih hbase hlook_k hnotStep_k' hupd_k₀ with
        ⟨vh_l', u_l, v₀', hsync', hlook_l', hnotLoan_l, hnotStep_l', hne_here_l', hupd_l', hpart'⟩ |
        ⟨vh_l', u_l, v₀', vh_f_sym, w_sym, σ, τ_s, v_f_mid,
          hsync', hlook_l', hnotLoan_l, hnotStep_l', hne_here_l', hupd_l', hpart',
          hlook_sym, hupd_sym, hno_sym, hno_w, hplain_w, hfresh_s, hsize_w, hty_w⟩ |
        ⟨vh_l', ℓ_a, u_l, u_f, splits_u, pre, suf, hsync', hfresh_at, hpart'⟩
      · left
        refine ⟨Hole.ValHole.prepend .loanShr vh_l', u_l, .loanShr _ v₀', .loanShr_keep hsync',
          by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
          Hole.ValHole.not_endsWithLoanShr_prepend_loanShr_of_ne_here hnotStep_l' (hne_here_l' hne_here_k),
          fun _ => Hole.ValHole.prepend_ne_here .loanShr vh_l',
          Val.update_prepend_loanShr hupd_l', .loanShr_keep hpart'⟩
      · right; left
        refine ⟨Hole.ValHole.prepend .loanShr vh_l', u_l, .loanShr _ v₀',
          vh_f_sym, w_sym, σ, τ_s, v_f_mid,
          .loanShr_keep hsync',
          by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
          Hole.ValHole.not_endsWithLoanShr_prepend_loanShr_of_ne_here hnotStep_l' (hne_here_l' hne_here_k),
          fun _ => Hole.ValHole.prepend_ne_here .loanShr vh_l',
          Val.update_prepend_loanShr hupd_l', .loanShr_keep hpart',
          hlook_sym, hupd_sym, hno_sym, hno_w, hplain_w, hfresh_s, hsize_w, hty_w⟩
      · right; right
        exact ⟨Hole.ValHole.prepend .loanShr vh_l', ℓ_a, u_l, u_f, splits_u, pre, suf,
          .loanShr_keep hsync', .loanShr_keep hfresh_at, .loanShr_keep hpart'⟩
  | loanShr_fresh hinner ih =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh_k', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook_k; subst hlook_k
      simp only [Val.update, Option.some.injEq] at hupd_k; subst hupd_k
      right; right
      exact ⟨.here, _, _, _, _, [], _, .here (.loanShr_fresh hinner),
        .here hinner, .loanShr_split_fresh hinner⟩
    · have hne_k : Hole.ValHole.prepend δ₀ vh_k' ≠ .here := Hole.ValHole.prepend_ne_here δ₀ vh_k'
      rcases ih hbase hlook_k hnotStep_k hupd_k with
        ⟨vh_l', u_l, v₀', hsync', hlook_l', hnotLoan_l, hnotStep_l', hne_here_l', hupd_l', hpart'⟩ |
        ⟨vh_l', u_l, v₀', vh_f_sym, w_sym, σ, τ_s, v_f_mid,
          hsync', hlook_l', hnotLoan_l, hnotStep_l', hne_here_l', hupd_l', hpart',
          hlook_sym, hupd_sym, hno_sym, hno_w, hplain_w, hfresh_s, hsize_w, hty_w⟩ |
        ⟨vh_l', ℓ_a, u_l, u_f, splits_u, pre, suf, hsync', hfresh_at, hpart'⟩
      · have hne_l' : vh_l' ≠ .here := hne_here_l' hne_k
        left
        refine ⟨Hole.ValHole.prepend .loanShr vh_l', u_l, .loanShr _ v₀',
          .loanShr_fresh hne_k hsync',
          by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
          Hole.ValHole.not_endsWithLoanShr_prepend_loanShr_of_ne_here hnotStep_l' hne_l',
          fun _ => Hole.ValHole.prepend_ne_here .loanShr vh_l',
          Val.update_prepend_loanShr hupd_l', .loanShr_fresh hpart'⟩
      · have hne_l' : vh_l' ≠ .here := hne_here_l' hne_k
        right; left
        refine ⟨Hole.ValHole.prepend .loanShr vh_l', u_l, .loanShr _ v₀',
          Hole.ValHole.prepend .loanShr vh_f_sym, w_sym, σ, τ_s, .loanShr _ v_f_mid,
          .loanShr_fresh hne_k hsync',
          by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
          Hole.ValHole.not_endsWithLoanShr_prepend_loanShr_of_ne_here hnotStep_l' hne_l',
          fun _ => Hole.ValHole.prepend_ne_here .loanShr vh_l',
          Val.update_prepend_loanShr hupd_l', .loanShr_fresh hpart',
          by simpa [Val.lookup_prepend_eq] using hlook_sym,
          Val.update_prepend_loanShr hupd_sym,
          by simpa [Val.containsSym] using hno_sym,
          hno_w, hplain_w, hfresh_s, hsize_w, hty_w⟩
      · right; right
        exact ⟨Hole.ValHole.prepend .loanShr vh_l', ℓ_a, u_l, u_f, splits_u, pre, suf,
          .loanShr_fresh hne_k hsync', .loanShr_fresh hfresh_at, .loanShr_fresh hpart'⟩
  | loanShr_split_keep hinner ih =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh_k', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook_k
      exact False.elim (hnotLoan_k _ _ hlook_k.symm)
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_k
      rw [Val.update_prepend_eq] at hupd_k
      simp only [Option.map_eq_some_iff] at hupd_k
      obtain ⟨v_k₀', hupd_k₀, rfl⟩ := hupd_k
      have hne_here_k : vh_k' ≠ .here := fun hEq => by
        subst hEq; exact hnotStep_k ⟨.here, rfl⟩
      have hnotStep_k' : ¬ Hole.ValHole.EndsWithLoanShr vh_k' :=
        fun h => hnotStep_k (Hole.ValHole.endsWithLoanShr_prepend .loanShr h)
      rcases ih hbase hlook_k hnotStep_k' hupd_k₀ with
        ⟨vh_l', u_l, v₀', hsync', hlook_l', hnotLoan_l, hnotStep_l', hne_here_l', hupd_l', hpart'⟩ |
        ⟨vh_l', u_l, v₀', vh_f_sym, w_sym, σ, τ_s, v_f_mid,
          hsync', hlook_l', hnotLoan_l, hnotStep_l', hne_here_l', hupd_l', hpart',
          hlook_sym, hupd_sym, hno_sym, hno_w, hplain_w, hfresh_s, hsize_w, hty_w⟩ |
        ⟨vh_l', ℓ_a, u_l, u_f, splits_u, pre, suf, hsync', hfresh_at, hpart'⟩
      · left
        refine ⟨Hole.ValHole.prepend .loanShr vh_l', u_l, .loanShr _ v₀', .loanShr_split_keep hsync',
          by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
          Hole.ValHole.not_endsWithLoanShr_prepend_loanShr_of_ne_here hnotStep_l' (hne_here_l' hne_here_k),
          fun _ => Hole.ValHole.prepend_ne_here .loanShr vh_l',
          Val.update_prepend_loanShr hupd_l', .loanShr_split_keep hpart'⟩
      · right; left
        refine ⟨Hole.ValHole.prepend .loanShr vh_l', u_l, .loanShr _ v₀',
          Hole.ValHole.prepend .loanShr vh_f_sym, w_sym, σ, τ_s, .loanShr _ v_f_mid,
          .loanShr_split_keep hsync',
          by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
          Hole.ValHole.not_endsWithLoanShr_prepend_loanShr_of_ne_here hnotStep_l' (hne_here_l' hne_here_k),
          fun _ => Hole.ValHole.prepend_ne_here .loanShr vh_l',
          Val.update_prepend_loanShr hupd_l', .loanShr_split_keep hpart',
          by simpa [Val.lookup_prepend_eq] using hlook_sym,
          Val.update_prepend_loanShr hupd_sym,
          by simpa [Val.containsSym] using hno_sym,
          hno_w, hplain_w, hfresh_s, hsize_w, hty_w⟩
      · right; right
        exact ⟨Hole.ValHole.prepend .loanShr vh_l', ℓ_a, u_l, u_f, splits_u,
          (_, _) :: pre, suf, .loanShr_split_keep hsync', .loanShr_split_keep hfresh_at,
          .loanShr_split_keep hpart'⟩
  | loanShr_split_fresh hinner ih =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh_k', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook_k
      exact False.elim (hnotLoan_k _ _ hlook_k.symm)
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_k
      rw [Val.update_prepend_eq] at hupd_k
      simp only [Option.map_eq_some_iff] at hupd_k
      obtain ⟨v_k₀', hupd_k₀, rfl⟩ := hupd_k
      have hne_here_k : vh_k' ≠ .here := fun hEq => by
        subst hEq; exact hnotStep_k ⟨.here, rfl⟩
      have hnotStep_k' : ¬ Hole.ValHole.EndsWithLoanShr vh_k' :=
        fun h => hnotStep_k (Hole.ValHole.endsWithLoanShr_prepend .loanShr h)
      rcases ih hbase hlook_k hnotStep_k' hupd_k₀ with
        ⟨vh_l', u_l, v₀', hsync', hlook_l', hnotLoan_l, hnotStep_l', hne_here_l', hupd_l', hpart'⟩ |
        ⟨vh_l', u_l, v₀', vh_f_sym, w_sym, σ, τ_s, v_f_mid,
          hsync', hlook_l', hnotLoan_l, hnotStep_l', hne_here_l', hupd_l', hpart',
          hlook_sym, hupd_sym, hno_sym, hno_w, hplain_w, hfresh_s, hsize_w, hty_w⟩ |
        ⟨vh_l', ℓ_a, u_l, u_f, splits_u, pre, suf, hsync', hfresh_at, hpart'⟩
      · left
        refine ⟨Hole.ValHole.prepend .loanShr vh_l', u_l, .loanShr _ v₀', .loanShr_split_fresh hsync',
          by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
          Hole.ValHole.not_endsWithLoanShr_prepend_loanShr_of_ne_here hnotStep_l' (hne_here_l' hne_here_k),
          fun _ => Hole.ValHole.prepend_ne_here .loanShr vh_l',
          Val.update_prepend_loanShr hupd_l', .loanShr_split_fresh hpart'⟩
      · right; left
        refine ⟨Hole.ValHole.prepend .loanShr vh_l', u_l, .loanShr _ v₀',
          Hole.ValHole.prepend .loanShr vh_f_sym, w_sym, σ, τ_s, .loanShr _ v_f_mid,
          .loanShr_split_fresh hsync',
          by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
          Hole.ValHole.not_endsWithLoanShr_prepend_loanShr_of_ne_here hnotStep_l' (hne_here_l' hne_here_k),
          fun _ => Hole.ValHole.prepend_ne_here .loanShr vh_l',
          Val.update_prepend_loanShr hupd_l', .loanShr_split_fresh hpart',
          by simpa [Val.lookup_prepend_eq] using hlook_sym,
          Val.update_prepend_loanShr hupd_sym,
          by simpa [Val.containsSym] using hno_sym,
          hno_w, hplain_w, hfresh_s, hsize_w, hty_w⟩
      · right; right
        exact ⟨Hole.ValHole.prepend .loanShr vh_l', ℓ_a, u_l, u_f, splits_u,
          (_, _) :: pre, suf, .loanShr_split_fresh hsync', .loanShr_split_fresh hfresh_at,
          .loanShr_split_fresh hpart'⟩

theorem SharedReborrowVal.sync_wrap_or_split_fresh_of_lookup_keep {Ω : State}
    {v v_k v_f u_k v'_k : Val} {splits : List (Loan × Loan)} {vh_k : ValHole} {ℓ_r : Loan}
    (hpart : SharedReborrowVal Ω v v_k v_f splits)
    (hlook_k : v_k.lookup vh_k = some u_k)
    (hnotLoan_k : ∀ ℓ w, u_k ≠ .loanShr ℓ w)
    (hnotStep_k : ¬ Hole.ValHole.EndsWithLoanShr vh_k)
    (hupd_k : v_k.update vh_k (.loanShr ℓ_r u_k) = some v'_k) :
    (∃ vh_l u_l v',
      SharedReborrowSyncKeep Ω v v_k v_f splits vh_k vh_l ∧
      v.lookup vh_l = some u_l ∧
      (∀ ℓ w, u_l ≠ .loanShr ℓ w) ∧
      ¬ Hole.ValHole.EndsWithLoanShr vh_l ∧
      (vh_k ≠ .here → vh_l ≠ .here) ∧
      v.update vh_l (.loanShr ℓ_r u_l) = some v' ∧
      SharedReborrowVal Ω v' v'_k v_f splits) ∨
    (∃ vh_l u_l v' vh_f_sym w_sym σ τ v_f_mid,
      SharedReborrowSyncKeep Ω v v_k v_f splits vh_k vh_l ∧
      v.lookup vh_l = some u_l ∧
      (∀ ℓ w, u_l ≠ .loanShr ℓ w) ∧
      ¬ Hole.ValHole.EndsWithLoanShr vh_l ∧
      (vh_k ≠ .here → vh_l ≠ .here) ∧
      v.update vh_l (.loanShr ℓ_r u_l) = some v' ∧
      SharedReborrowVal Ω v' v'_k v_f_mid splits ∧
      v_f_mid.lookup vh_f_sym = some w_sym ∧
      v_f_mid.update vh_f_sym (.sym σ τ) = some v_f ∧
      v_f_mid.containsSym σ = Bool.false ∧
      w_sym.isPlainVal = Bool.true ∧
      Ω.FreshSym σ ∧
      w_sym.sizeof = τ.sizeof ∧
      w_sym.ty = τ) ∨
    (∃ vh_l ℓ_a u_l u_f splits_u pre suf,
      SharedReborrowSyncKeep Ω v v_k v_f splits vh_k vh_l ∧
      SharedReborrowFreshLoanAt Ω ℓ_a vh_l vh_k v v_k v_f splits u_l u_k u_f splits_u pre suf ∧
      SharedReborrowVal Ω v v'_k v_f (pre ++ (ℓ_a, ℓ_r) :: suf)) := by
  rcases hpart.sync_wrap_or_split_fresh_of_lookup_keep_aux (max Ω.maxSym v_f.maxSym + 1)
      (Nat.lt_succ_self _) hlook_k hnotLoan_k hnotStep_k hupd_k with
    h₁ | ⟨vh_l, u_l, v', vh_f_sym, w_sym, σ, τ, v_f_mid,
      hsync, hl, hnotL, hnotS, hne, hupd, hp, hlook_s, hupd_s, hno_s, _, hpl, hfr, hsz, hty⟩ | h₃
  · exact Or.inl h₁
  · exact Or.inr (Or.inl ⟨vh_l, u_l, v', vh_f_sym, w_sym, σ, τ, v_f_mid,
      hsync, hl, hnotL, hnotS, hne, hupd, hp, hlook_s, hupd_s, hno_s, hpl, hfr, hsz, hty⟩)
  · exact Or.inr (Or.inr h₃)

/-! ## Section 2: Post-State `ValStateRel` Constructors for `StateRel.reborrowSharedLoan` -/

private theorem RewriteBorrowShrList.insert_split_step_priv
    {pre suf : List (Loan × Loan)} {ℓ_a ℓ_r : Loan}
    {Ω₀ Ω₁ : State} {x : Var}
    (hrew : RewriteBorrowShrList (pre ++ suf) Ω₀ Ω₁)
    (hx₀ : Ω₀ (.var x) = none) :
    RewriteBorrowShrList (pre ++ (ℓ_a, ℓ_r) :: suf)
      (Ω₀.set (.var x) (.borrowShr ℓ_a))
      (Ω₁.set (.var x) (.borrowShr ℓ_r)) := by
  induction pre generalizing Ω₀ with
  | nil =>
    exact RewriteBorrowShrList.cons_split_step hrew hx₀
  | cons p pre ih =>
    rcases p with ⟨ℓ₀, ℓ₁⟩
    cases hrew with
    | cons hstep hrest =>
      have hx_mid : _ = none := (hstep.eq_none_iff (.var x)).mp hx₀
      exact .cons (hstep.set_ne_root hx₀ (.borrowShr ℓ_a)) (ih hrest hx_mid)

private theorem State.wrapLoanShr_prefix_lookup_update
    {Ω Ω_w Ω₁ : State} {h_t : Hole} {vh : ValHole} {v_t w₀ : Val} (ℓ : Loan)
    (hlook_t : Ω.lookup h_t = some v_t)
    (hupd_w : Ω.update h_t (.loanShr ℓ v_t) = some Ω_w)
    (hupd₀ : Ω.update (h_t.append vh) w₀ = some Ω₁) :
    ∃ v_t' Ω₁_w,
      v_t.update vh w₀ = some v_t' ∧
      Ω₁.lookup h_t = some v_t' ∧
      Ω_w.lookup ((h_t.step .loanShr).append vh) = Ω.lookup (h_t.append vh) ∧
      Ω₁.update h_t (.loanShr ℓ v_t') = some Ω₁_w ∧
      Ω_w.update ((h_t.step .loanShr).append vh) w₀ = some Ω₁_w := by
  obtain ⟨v_t', hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_t vh hupd₀
  have hlook₁_t : Ω₁.lookup h_t = some v_t' := State.lookup_of_update hΩ_upd
  have hlook_w_t : Ω_w.lookup h_t = some (.loanShr ℓ v_t) := State.lookup_of_update hupd_w
  have hlook_w_step : Ω_w.lookup (h_t.step .loanShr) = some v_t := by
    simp [State.lookup, hlook_w_t]
  have hlook_eq : Ω_w.lookup ((h_t.step .loanShr).append vh) = Ω.lookup (h_t.append vh) := by
    rw [State.lookup_append hlook_w_step vh, State.lookup_append hlook_t vh]
  obtain ⟨Ω₁_w, hupd₁_w, _⟩ := State.update_lookup_self hlook₁_t (.loanShr ℓ v_t')
  have hupd_w_step : Ω_w.update (h_t.step .loanShr) v_t' = some Ω₁_w := by
    simp only [State.update, hlook_w_t, State.update_idem hupd_w, ← State.update_idem hΩ_upd, hupd₁_w]
  have hupd_w_app : Ω_w.update ((h_t.step .loanShr).append vh) w₀ = some Ω₁_w := by
    rw [State.update_append hlook_w_step vh hv_upd]
    exact hupd_w_step
  exact ⟨v_t', Ω₁_w, hv_upd, hlook₁_t, hlook_eq, hupd₁_w, hupd_w_app⟩

private theorem State.wrapLoanShr_disjoint_lookup_update
    {Ω Ω_w Ω₁ : State} {h_t h₀ : Hole} {v_t w₀ : Val} (ℓ : Loan)
    (hdisj : h₀.Disjoint h_t)
    (hlook_t : Ω.lookup h_t = some v_t)
    (hupd_w : Ω.update h_t (.loanShr ℓ v_t) = some Ω_w)
    (hupd₀ : Ω.update h₀ w₀ = some Ω₁) :
    ∃ Ω₁_w,
      Ω₁.lookup h_t = some v_t ∧
      Ω_w.lookup h₀ = Ω.lookup h₀ ∧
      Ω₁.update h_t (.loanShr ℓ v_t) = some Ω₁_w ∧
      Ω_w.update h₀ w₀ = some Ω₁_w := by
  have hlook₁_t : Ω₁.lookup h_t = some v_t := by
    rw [State.lookup_of_update_disjoint hdisj hupd₀, hlook_t]
  have hlook_w₀ : Ω_w.lookup h₀ = Ω.lookup h₀ :=
    State.lookup_of_update_disjoint (Hole.disjoint_symm.mp hdisj) hupd_w
  obtain ⟨Ω₁_w, h₁, h₂⟩ := State.update_comm_of_disjoint (Hole.disjoint_symm.mp hdisj) hupd_w hupd₀
  exact ⟨Ω₁_w, hlook₁_t, hlook_w₀, h₂, h₁⟩

private theorem Hole.prefix_or_disjoint_of_lookup_isAtomic
    {Ω : State} {h_t h₀ : Hole} {v_t u₀ : Val}
    (hlook_t : Ω.lookup h_t = some v_t)
    (hlook₀ : Ω.lookup h₀ = some u₀)
    (hatom : u₀.IsAtomic) :
    (∃ vh : ValHole, h₀ = h_t.append vh) ∨ h₀.Disjoint h_t := by
  by_cases hp : h_t.IsPrefixOf h₀
  · exact Or.inl (Hole.isPrefixOf_iff_append.mp hp)
  · right
    refine ⟨fun hp₀ => ?_, hp⟩
    obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp₀
    rw [State.lookup_append hlook₀ vh] at hlook_t
    obtain ⟨rfl, _⟩ := Val.lookup_eq_of_isAtomic hatom hlook_t
    exact hp (Hole.isPrefixOf_refl h₀)

@[simp]
private theorem Hole.absId?_step_priv (h : Hole) (δ : ValStep) :
    (h.step δ).absId? = h.absId? := rfl

@[simp]
private theorem Hole.absId?_append (h : Hole) (vh : ValHole) :
    (h.append vh).absId? = h.absId? := by
  induction vh with
  | here => rfl
  | step _ _ ih => exact ih

private theorem RewriteBorrowShr.of_wrapLoanShr_priv
    {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ Ω₁_w : State} {h_t : Hole} {v₁ : Val}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hlook₁ : Ω₁.lookup h_t = some v₁)
    (hupd₁_w : Ω₁.update h_t (.loanShr ℓ v₁) = some Ω₁_w) :
    ∃ v₂ Ω₂_w,
      Ω₂.lookup h_t = some v₂ ∧
      Ω₂.update h_t (.loanShr ℓ v₂) = some Ω₂_w ∧
      RewriteBorrowShr ℓ₀ ℓ₁ Ω₁_w Ω₂_w := by
  induction hrew with
  | refl => exact ⟨v₁, Ω₁_w, hlook₁, hupd₁_w, .refl _⟩
  | @step Ω_a Ω_b h_b _ hlook_b hupd_b huniq_b ih =>
    obtain ⟨v_a, Ω_a_w, hlook_at, hupd_aw, hrew_1a⟩ := ih
    rcases Hole.prefix_or_disjoint_of_lookup_isAtomic hlook_at hlook_b (Val.isAtomic_borrowShr ℓ₀) with ⟨vh, rfl⟩ | hdisj
    · obtain ⟨v_b, Ω_b_w, _, hlook_bt, hlook_wb, hupd_bw, hupd_wb⟩ :=
        State.wrapLoanShr_prefix_lookup_update ℓ hlook_at hupd_aw hupd_b
      rw [hlook_b] at hlook_wb
      have huniq_wb : ((h_t.step .loanShr).append vh).UniqueAbsIn Ω_a_w :=
        (huniq_b.of_update hupd_aw).of_absId?_eq (by simp)
      exact ⟨v_b, Ω_b_w, hlook_bt, hupd_bw, .step hrew_1a hlook_wb hupd_wb huniq_wb⟩
    · obtain ⟨Ω_b_w, hlook_bt, hlook_wb, hupd_bw, hupd_wb⟩ :=
        State.wrapLoanShr_disjoint_lookup_update ℓ hdisj hlook_at hupd_aw hupd_b
      rw [hlook_b] at hlook_wb
      exact ⟨v_a, Ω_b_w, hlook_bt, hupd_bw, .step hrew_1a hlook_wb hupd_wb (huniq_b.of_update hupd_aw)⟩

private theorem RewriteBorrowShrRes.of_wrapLoanShr_priv
    {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ Ω₁_w : State} {h_t : Hole} {v₁ : Val}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hlook₁ : Ω₁.lookup h_t = some v₁)
    (hupd₁_w : Ω₁.update h_t (.loanShr ℓ v₁) = some Ω₁_w) :
    ∃ v₂ Ω₂_w,
      Ω₂.lookup h_t = some v₂ ∧
      Ω₂.update h_t (.loanShr ℓ v₂) = some Ω₂_w ∧
      RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁_w Ω₂_w := by
  induction hrew with
  | refl => exact ⟨v₁, Ω₁_w, hlook₁, hupd₁_w, .refl _⟩
  | @stepShr Ω_a Ω_b h_b _ hlook_b hupd_b huniq_b ih =>
    obtain ⟨v_a, Ω_a_w, hlook_at, hupd_aw, hrew_1a⟩ := ih
    rcases Hole.prefix_or_disjoint_of_lookup_isAtomic hlook_at hlook_b (Val.isAtomic_borrowShr ℓ₀) with ⟨vh, rfl⟩ | hdisj
    · obtain ⟨v_b, Ω_b_w, _, hlook_bt, hlook_wb, hupd_bw, hupd_wb⟩ :=
        State.wrapLoanShr_prefix_lookup_update ℓ hlook_at hupd_aw hupd_b
      rw [hlook_b] at hlook_wb
      have huniq_wb : ((h_t.step .loanShr).append vh).UniqueAbsIn Ω_a_w :=
        (huniq_b.of_update hupd_aw).of_absId?_eq (by simp)
      exact ⟨v_b, Ω_b_w, hlook_bt, hupd_bw, .stepShr hrew_1a hlook_wb hupd_wb huniq_wb⟩
    · obtain ⟨Ω_b_w, hlook_bt, hlook_wb, hupd_bw, hupd_wb⟩ :=
        State.wrapLoanShr_disjoint_lookup_update ℓ hdisj hlook_at hupd_aw hupd_b
      rw [hlook_b] at hlook_wb
      exact ⟨v_a, Ω_b_w, hlook_bt, hupd_bw, .stepShr hrew_1a hlook_wb hupd_wb (huniq_b.of_update hupd_aw)⟩
  | @stepRes Ω_a Ω_b h_b _ hlook_b hupd_b huniq_b ih =>
    obtain ⟨v_a, Ω_a_w, hlook_at, hupd_aw, hrew_1a⟩ := ih
    rcases Hole.prefix_or_disjoint_of_lookup_isAtomic hlook_at hlook_b (Val.isAtomic_borrowRes ℓ₀) with ⟨vh, rfl⟩ | hdisj
    · obtain ⟨v_b, Ω_b_w, _, hlook_bt, hlook_wb, hupd_bw, hupd_wb⟩ :=
        State.wrapLoanShr_prefix_lookup_update ℓ hlook_at hupd_aw hupd_b
      rw [hlook_b] at hlook_wb
      have huniq_wb : ((h_t.step .loanShr).append vh).UniqueAbsIn Ω_a_w :=
        (huniq_b.of_update hupd_aw).of_absId?_eq (by simp)
      exact ⟨v_b, Ω_b_w, hlook_bt, hupd_bw, .stepRes hrew_1a hlook_wb hupd_wb huniq_wb⟩
    · obtain ⟨Ω_b_w, hlook_bt, hlook_wb, hupd_bw, hupd_wb⟩ :=
        State.wrapLoanShr_disjoint_lookup_update ℓ hdisj hlook_at hupd_aw hupd_b
      rw [hlook_b] at hlook_wb
      exact ⟨v_a, Ω_b_w, hlook_bt, hupd_bw, .stepRes hrew_1a hlook_wb hupd_wb (huniq_b.of_update hupd_aw)⟩

private theorem RewriteBorrowShrList.of_wrapLoanShr_priv
    {splits : List (Loan × Loan)} {ℓ : Loan} {Ω₁ Ω₂ Ω₁_w : State} {h_t : Hole} {v₁ : Val}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂)
    (hlook₁ : Ω₁.lookup h_t = some v₁)
    (hupd₁_w : Ω₁.update h_t (.loanShr ℓ v₁) = some Ω₁_w) :
    ∃ v₂ Ω₂_w,
      Ω₂.lookup h_t = some v₂ ∧
      Ω₂.update h_t (.loanShr ℓ v₂) = some Ω₂_w ∧
      RewriteBorrowShrList splits Ω₁_w Ω₂_w := by
  induction hrew generalizing v₁ Ω₁_w with
  | nil _ => exact ⟨v₁, Ω₁_w, hlook₁, hupd₁_w, .nil _⟩
  | cons hstep _ ih =>
    obtain ⟨v_mid, Ω_mid_w, hlook_mid, hupd_mid, hstep_w⟩ := hstep.of_wrapLoanShr_priv hlook₁ hupd₁_w
    obtain ⟨v₂, Ω₂_w, hlook₂, hupd₂, hrest_w⟩ := ih hlook_mid hupd_mid
    exact ⟨v₂, Ω₂_w, hlook₂, hupd₂, .cons hstep_w hrest_w⟩

private theorem State.unreplace_sym_step
    {Ω_a_mid Ω_a Ω_b : State} {h_sym h_b : Hole} {w_sym u_b w_b : Val} {σ : SymId} {τ : Ty}
    (hlook_mid : Ω_a_mid.lookup h_sym = some w_sym)
    (hupd_a : Ω_a_mid.update h_sym (.sym σ τ) = some Ω_a)
    (hlook_b : Ω_a.lookup h_b = some u_b)
    (hatom_b : u_b.IsAtomic)
    (hne_b : u_b ≠ .sym σ τ)
    (hupd_b : Ω_a.update h_b w_b = some Ω_b)
    (huniq_b : h_b.UniqueAbsIn Ω_a) :
    ∃ Ω_b_mid,
      Ω_a_mid.lookup h_b = some u_b ∧
      Ω_a_mid.update h_b w_b = some Ω_b_mid ∧
      h_b.UniqueAbsIn Ω_a_mid ∧
      Ω_b_mid.lookup h_sym = some w_sym ∧
      Ω_b_mid.update h_sym (.sym σ τ) = some Ω_b := by
  have hlook_a_sym : Ω_a.lookup h_sym = some (.sym σ τ) := State.lookup_of_update hupd_a
  have hdisj : h_b.Disjoint h_sym := by
    rcases Hole.prefix_or_disjoint_of_lookup_isAtomic hlook_a_sym hlook_b hatom_b with ⟨vh, rfl⟩ | hdisj
    · rw [State.lookup_append hlook_a_sym vh] at hlook_b
      obtain ⟨rfl, _⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_sym σ τ) hlook_b
      simp only [Val.lookup, Option.some.injEq] at hlook_b
      exact False.elim (hne_b hlook_b.symm)
    · exact hdisj
  have hlook_mid_b : Ω_a_mid.lookup h_b = some u_b := by
    rw [← State.lookup_of_update_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a, hlook_b]
  obtain ⟨Ω_b_mid, hupd_mid_b, _⟩ := State.update_lookup_self hlook_mid_b w_b
  have hlook_b_mid_sym : Ω_b_mid.lookup h_sym = some w_sym := by
    rw [State.lookup_of_update_disjoint hdisj hupd_mid_b, hlook_mid]
  obtain ⟨Ω_b', h₁, h₂⟩ := State.update_comm_of_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a hupd_mid_b
  rw [hupd_b] at h₁
  injection h₁ with hEqΩ
  subst hEqΩ
  have huniq_mid_b : h_b.UniqueAbsIn Ω_a_mid := by
    unfold Hole.UniqueAbsIn at huniq_b ⊢
    cases habs : h_b.absId? with
    | none => trivial
    | some a =>
      rw [habs] at huniq_b
      exact (State.uniqueAbsAt_iff_of_update hupd_a a).mpr huniq_b
  exact ⟨Ω_b_mid, hlook_mid_b, hupd_mid_b, huniq_mid_b, hlook_b_mid_sym, h₂⟩

private theorem RewriteBorrowShr.of_unreplace_sym_priv
    {ℓ₀ ℓ₁ : Loan} {Ω₁_mid Ω₁ Ω₂ : State} {h_sym : Hole} {w_sym : Val} {σ : SymId} {τ : Ty}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hlook₁ : Ω₁_mid.lookup h_sym = some w_sym)
    (hupd₁ : Ω₁_mid.update h_sym (.sym σ τ) = some Ω₁) :
    ∃ Ω₂_mid,
      Ω₂_mid.lookup h_sym = some w_sym ∧
      Ω₂_mid.update h_sym (.sym σ τ) = some Ω₂ ∧
      RewriteBorrowShr ℓ₀ ℓ₁ Ω₁_mid Ω₂_mid := by
  induction hrew with
  | refl => exact ⟨Ω₁_mid, hlook₁, hupd₁, .refl _⟩
  | @step Ω_a Ω_b h_b _ hlook_b hupd_b huniq_b ih =>
    obtain ⟨Ω_a_mid, hlook_a_mid, hupd_a, hrew_mid⟩ := ih
    obtain ⟨Ω_b_mid, hlook_mid_b, hupd_mid_b, huniq_mid_b, hlook_b_mid, hupd_b_sym⟩ :=
      State.unreplace_sym_step hlook_a_mid hupd_a hlook_b (Val.isAtomic_borrowShr ℓ₀)
        (fun h => nomatch h) hupd_b huniq_b
    exact ⟨Ω_b_mid, hlook_b_mid, hupd_b_sym, .step hrew_mid hlook_mid_b hupd_mid_b huniq_mid_b⟩

private theorem RewriteBorrowShrRes.of_unreplace_sym_priv
    {ℓ₀ ℓ₁ : Loan} {Ω₁_mid Ω₁ Ω₂ : State} {h_sym : Hole} {w_sym : Val} {σ : SymId} {τ : Ty}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hlook₁ : Ω₁_mid.lookup h_sym = some w_sym)
    (hupd₁ : Ω₁_mid.update h_sym (.sym σ τ) = some Ω₁) :
    ∃ Ω₂_mid,
      Ω₂_mid.lookup h_sym = some w_sym ∧
      Ω₂_mid.update h_sym (.sym σ τ) = some Ω₂ ∧
      RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁_mid Ω₂_mid := by
  induction hrew with
  | refl => exact ⟨Ω₁_mid, hlook₁, hupd₁, .refl _⟩
  | @stepShr Ω_a Ω_b h_b _ hlook_b hupd_b huniq_b ih =>
    obtain ⟨Ω_a_mid, hlook_a_mid, hupd_a, hrew_mid⟩ := ih
    obtain ⟨Ω_b_mid, hlook_mid_b, hupd_mid_b, huniq_mid_b, hlook_b_mid, hupd_b_sym⟩ :=
      State.unreplace_sym_step hlook_a_mid hupd_a hlook_b (Val.isAtomic_borrowShr ℓ₀)
        (fun h => nomatch h) hupd_b huniq_b
    exact ⟨Ω_b_mid, hlook_b_mid, hupd_b_sym, .stepShr hrew_mid hlook_mid_b hupd_mid_b huniq_mid_b⟩
  | @stepRes Ω_a Ω_b h_b _ hlook_b hupd_b huniq_b ih =>
    obtain ⟨Ω_a_mid, hlook_a_mid, hupd_a, hrew_mid⟩ := ih
    obtain ⟨Ω_b_mid, hlook_mid_b, hupd_mid_b, huniq_mid_b, hlook_b_mid, hupd_b_sym⟩ :=
      State.unreplace_sym_step hlook_a_mid hupd_a hlook_b (Val.isAtomic_borrowRes ℓ₀)
        (fun h => nomatch h) hupd_b huniq_b
    exact ⟨Ω_b_mid, hlook_b_mid, hupd_b_sym, .stepRes hrew_mid hlook_mid_b hupd_mid_b huniq_mid_b⟩

private theorem RewriteBorrowShrList.of_unreplace_sym_priv
    {splits : List (Loan × Loan)} {Ω₁_mid Ω₁ Ω₂ : State} {h_sym : Hole} {w_sym : Val} {σ : SymId} {τ : Ty}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂)
    (hlook₁ : Ω₁_mid.lookup h_sym = some w_sym)
    (hupd₁ : Ω₁_mid.update h_sym (.sym σ τ) = some Ω₁) :
    ∃ Ω₂_mid,
      Ω₂_mid.lookup h_sym = some w_sym ∧
      Ω₂_mid.update h_sym (.sym σ τ) = some Ω₂ ∧
      RewriteBorrowShrList splits Ω₁_mid Ω₂_mid := by
  induction hrew generalizing Ω₁_mid with
  | nil _ => exact ⟨Ω₁_mid, hlook₁, hupd₁, .nil _⟩
  | cons hstep _ ih =>
    obtain ⟨Ω_mid, hlook_mid, hupd_mid, hstep_mid⟩ := hstep.of_unreplace_sym_priv hlook₁ hupd₁
    obtain ⟨Ω₂_mid, hlook₂, hupd₂, hrest_mid⟩ := ih hlook_mid hupd_mid
    exact ⟨Ω₂_mid, hlook₂, hupd₂, .cons hstep_mid hrest_mid⟩

private theorem SharedReborrowVal.containsSym_keep_eq_priv
    {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) (σ : SymId) :
    v_k.containsSym σ = v.containsSym σ := by
  induction h with
  | lit _ | sym _ _ _ | borrowShr _ => rfl
  | loanShr_keep _ ih => exact ih
  | loanShr_fresh _ ih => exact ih
  | loanShr_split_keep _ ih => exact ih
  | loanShr_split_fresh _ ih => exact ih
  | pair _ _ _ iha ihb => simp [Val.containsSym, iha, ihb]
  | left _ _ ih | right _ _ ih => simp [Val.containsSym, ih]

private theorem Val.containsSym_false_of_lookup_freshSym_priv {Ω : State} {h : Hole} {v : Val} {σ : SymId}
    (hlook : Ω.lookup h = some v) (hfresh : Ω.FreshSym σ) :
    v.containsSym σ = Bool.false := by
  induction h generalizing v with
  | id i =>
    rcases Bool.eq_false_or_eq_true (v.containsSym σ) with ht | hf
    · exfalso; exact hfresh (Or.inl ⟨i, v, hlook, ht⟩)
    · exact hf
  | abs id₀ idx =>
    simp only [State.lookup] at hlook
    cases hfind : Ω.findAbs? id₀ with
    | none => simp [hfind] at hlook
    | some A =>
      simp only [hfind] at hlook
      rcases Bool.eq_false_or_eq_true (v.containsSym σ) with ht | hf
      · exfalso
        refine hfresh (Or.inr ⟨A, List.mem_of_find?_eq_some hfind, ?_⟩)
        simp only [RegionAbs.containsSym, List.any_eq_true]
        exact ⟨v, List.mem_of_getElem? hlook, ht⟩
      · exact hf
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;>
      (split at hlook <;> try contradiction) <;>
      cases hlook <;> have hp := ih ‹_› <;> simp_all [Val.containsSym]

private theorem State.FreshSym.set_of_false_priv {Ω : State} {σ : SymId}
    (hfresh : Ω.FreshSym σ) (id : Ident) {v : Val} (hv : v.containsSym σ = Bool.false) :
    (Ω.set id v).FreshSym σ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook; rw [hv] at hcon; contradiction
    · exact hfresh (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hfresh (Or.inr ⟨A, hA, hcon⟩)

private theorem State.FreshSym.of_update_any_priv {Ω Ω' : State} {h : Hole} {w : Val} {σ : SymId}
    (hfresh : Ω.FreshSym σ) (hupd : Ω.update h w = some Ω')
    (hw : w.containsSym σ = Bool.false) :
    Ω'.FreshSym σ := by
  induction h generalizing w Ω' with
  | id i =>
    simp [State.update] at hupd; subst hupd
    exact hfresh.set_of_false_priv i hw
  | abs id₀ idx =>
    simp only [State.update] at hupd
    cases hfind : Ω.findAbs? id₀ with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      cases hupd
      rintro (⟨id', v', hget, hcon⟩ | ⟨B', hB', hcon⟩)
      · exact hfresh (Or.inl ⟨id', v', hget, hcon⟩)
      · simp only [State.updateAbsVals, List.mem_map] at hB'
        obtain ⟨B, hB, rfl⟩ := hB'
        by_cases hEq : B.absId == id₀
        · simp only [hEq, ↓reduceIte, RegionAbs.containsSym, List.any_eq_true] at hcon
          obtain ⟨u, hu, hucon⟩ := hcon
          rcases List.mem_or_eq_of_mem_set hu with huA | rfl
          · refine hfresh (Or.inr ⟨A, List.mem_of_find?_eq_some hfind, ?_⟩)
            simp only [RegionAbs.containsSym, List.any_eq_true]
            exact ⟨u, huA, hucon⟩
          · rw [hw] at hucon; contradiction
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hcon
          exact hfresh (Or.inr ⟨B, hB, hcon⟩)
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsSym_false_of_lookup_freshSym_priv hpair hfresh
      simp only [Val.containsSym, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsSym, hw, hp.2])
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsSym_false_of_lookup_freshSym_priv hpair hfresh
      simp only [Val.containsSym, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsSym, hp.1, hw])
    · split at hupd <;> try contradiction
      exact ih hupd hw
    · split at hupd <;> try contradiction
      exact ih hupd hw
    · split at hupd <;> try contradiction
      exact ih hupd hw
    · split at hupd <;> try contradiction
      exact ih hupd hw

private theorem State.FreshSym.of_update_loanShr_priv {Ω Ω' : State} {h : Hole} {u : Val} {ℓ : Loan} {σ : SymId}
    (hfresh : Ω.FreshSym σ) (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h (.loanShr ℓ u) = some Ω') :
    Ω'.FreshSym σ :=
  hfresh.of_update_any_priv hupd (by simpa [Val.containsSym] using Val.containsSym_false_of_lookup_freshSym_priv hlook hfresh)

private theorem SharedReborrowVal.of_update_loanShr_priv {Ω Ω' : State} {h : Hole} {u : Val} {ℓ : Loan}
    {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω v v_k v_f splits)
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h (.loanShr ℓ u) = some Ω') :
    SharedReborrowVal Ω' v v_k v_f splits :=
  hpart.mono_freshSym (fun _ hf => hf.of_update_loanShr_priv hlook hupd)

private theorem SharedReborrowVal.set_borrowShr_priv {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω v v_k v_f splits) (id : Ident) (ℓ : Loan) :
    SharedReborrowVal (Ω.set id (.borrowShr ℓ)) v v_k v_f splits :=
  hpart.mono_freshSym (fun _ hf => hf.set_of_false_priv id rfl)

private theorem State.FreshSym.of_rewriteBorrowShr_priv {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State} {σ : SymId}
    (hfresh : Ω₀.FreshSym σ) (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁) :
    Ω₁.FreshSym σ := by
  induction hrew with
  | refl => exact hfresh
  | step _ _ hupd _ ih => exact ih.of_update_any_priv hupd rfl

private theorem State.FreshSym.of_rewriteBorrowShrRes_priv {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State} {σ : SymId}
    (hfresh : Ω₀.FreshSym σ) (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁) :
    Ω₁.FreshSym σ := by
  induction hrew with
  | refl => exact hfresh
  | stepShr _ _ hupd _ ih => exact ih.of_update_any_priv hupd rfl
  | stepRes _ _ hupd _ ih => exact ih.of_update_any_priv hupd rfl

private theorem State.FreshSym.of_rewriteBorrowShrList_priv {splits : List (Loan × Loan)} {Ω₀ Ω₁ : State} {σ : SymId}
    (hfresh : Ω₀.FreshSym σ) (hrew : RewriteBorrowShrList splits Ω₀ Ω₁) :
    Ω₁.FreshSym σ := by
  induction hrew with
  | nil _ => exact hfresh
  | cons hstep _ ih => exact ih (hfresh.of_rewriteBorrowShr_priv hstep)

private theorem State.FreshSym.pushAbs_of_false_priv {Ω : State} {A : RegionAbs} {σ : SymId}
    (hfresh : Ω.FreshSym σ) (hA : A.containsSym σ = Bool.false) :
    (Ω.pushAbs A).FreshSym σ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨B, hB, hcon⟩)
  · exact hfresh (Or.inl ⟨id', w, hlook, hcon⟩)
  · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
    rcases hB with hB | rfl
    · exact hfresh (Or.inr ⟨B, hB, hcon⟩)
    · rw [hA] at hcon; cases hcon

private theorem State.FreshAbsId.of_update_priv {Ω Ω' : State} {absId : AbsId} {h : Hole} {w : Val}
    (hfresh : Ω.FreshAbsId absId) (hupd : Ω.update h w = some Ω') :
    Ω'.FreshAbsId absId := by
  induction h generalizing w Ω' with
  | id i =>
    simp [State.update] at hupd; subst hupd; exact hfresh
  | abs id₀ idx =>
    simp only [State.update] at hupd
    cases hfind : Ω.findAbs? id₀ with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      cases hupd
      rintro ⟨B', hB', hId⟩
      simp only [State.updateAbsVals, List.mem_map] at hB'
      obtain ⟨B, hB, rfl⟩ := hB'
      by_cases hEq : B.absId == id₀
      · simp only [hEq, ↓reduceIte] at hId
        exact hfresh ⟨B, hB, hId⟩
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hId
        exact hfresh ⟨B, hB, hId⟩
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd <;>
      (split at hupd <;> try contradiction) <;>
      exact ih hupd

private theorem State.FreshLoan.set_of_false_priv {Ω : State} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) (id : Ident) {v : Val} (hv : v.containsLoan ℓ = Bool.false) :
    (Ω.set id v).FreshLoan ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook; rw [hv] at hcon; contradiction
    · exact hfresh (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hfresh (Or.inr ⟨A, hA, hcon⟩)

private theorem State.FreshLoan.set_borrowShr_of_ne_priv {Ω : State} {ℓ ℓ' : Loan}
    (hfresh : Ω.FreshLoan ℓ) (id : Ident) (hne : ℓ ≠ ℓ') :
    (Ω.set id (.borrowShr ℓ')).FreshLoan ℓ :=
  hfresh.set_of_false_priv id (beq_false_of_ne hne)

private theorem State.not_containsLoanShr_set_of_false_priv {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanShr ℓ) (id : Ident) {v : Val} (hv : v.containsLoanShr ℓ = Bool.false) :
    ¬ (Ω.set id v).containsLoanShr ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook; rw [hv] at hcon; contradiction
    · exact hno (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

private theorem State.not_containsLoanMut_set_of_false_priv {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanMut ℓ) (id : Ident) {v : Val} (hv : v.containsLoanMut ℓ = Bool.false) :
    ¬ (Ω.set id v).containsLoanMut ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook; rw [hv] at hcon; contradiction
    · exact hno (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

private theorem State.not_containsBorrowMut_set_of_false_priv {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsBorrowMut ℓ) (id : Ident) {v : Val} (hv : v.containsBorrowMut ℓ = Bool.false) :
    ¬ (Ω.set id v).containsBorrowMut ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook; rw [hv] at hcon; contradiction
    · exact hno (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

private theorem State.containsBorrowShrRes_set_of_none_priv {Ω : State} {id : Ident} {v : Val} {ℓ : Loan}
    (hnone : Ω id = none) (h : Ω.containsBorrowShrRes ℓ) :
    (Ω.set id v).containsBorrowShrRes ℓ := by
  rcases h with ⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩
  · have hne : id' ≠ id := fun e => by rw [e, hnone] at hlook; cases hlook
    exact Or.inl ⟨id', w, (State.set_ne Ω v hne).trans hlook, hcon⟩
  · exact Or.inr ⟨A, hA, hcon⟩

private theorem State.not_containsLoanShr_of_update_loanShr_ne_priv {Ω Ω' : State} {h : Hole} {u : Val} {ℓ ℓ_r : Loan}
    (hno : ¬ Ω.containsLoanShr ℓ) (hlook : Ω.lookup h = some u)
    (hne : ℓ ≠ ℓ_r) (hupd : Ω.update h (.loanShr ℓ_r u) = some Ω') :
    ¬ Ω'.containsLoanShr ℓ := by
  have hu : u.containsLoanShr ℓ = Bool.false :=
    Val.containsLoanShr_false_of_lookup_not_containsLoanShr hlook hno
  exact State.not_containsLoanShr_of_update_any hupd hno
    (by simp [Val.containsLoanShr, beq_false_of_ne hne, hu])

private theorem Val.containsLoan_false_of_lookup_freshLoan_priv {Ω : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some v) (hfresh : Ω.FreshLoan ℓ) :
    v.containsLoan ℓ = Bool.false := by
  induction h generalizing v with
  | id i =>
    rcases Bool.eq_false_or_eq_true (v.containsLoan ℓ) with ht | hf
    · exfalso; exact hfresh (Or.inl ⟨i, v, hlook, ht⟩)
    · exact hf
  | abs id₀ idx =>
    simp only [State.lookup] at hlook
    cases hfind : Ω.findAbs? id₀ with
    | none => simp [hfind] at hlook
    | some A =>
      simp only [hfind] at hlook
      rcases Bool.eq_false_or_eq_true (v.containsLoan ℓ) with ht | hf
      · exfalso
        refine hfresh (Or.inr ⟨A, List.mem_of_find?_eq_some hfind, ?_⟩)
        simp only [RegionAbs.containsLoan, List.any_eq_true]
        exact ⟨v, List.mem_of_getElem? hlook, ht⟩
      · exact hf
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;>
      (split at hlook <;> try contradiction) <;>
      cases hlook <;> have hp := ih ‹_› <;> simp_all [Val.containsLoan]

private theorem State.FreshLoan.of_update_loanShr_ne_priv {Ω Ω' : State} {h : Hole} {u : Val} {ℓ ℓ_r : Loan}
    (hfresh : Ω.FreshLoan ℓ) (hlook : Ω.lookup h = some u)
    (hne : ℓ ≠ ℓ_r) (hupd : Ω.update h (.loanShr ℓ_r u) = some Ω') :
    Ω'.FreshLoan ℓ := by
  have hu : u.containsLoan ℓ = Bool.false :=
    Val.containsLoan_false_of_lookup_freshLoan_priv hlook hfresh
  exact hfresh.of_update hupd (by simp [Val.containsLoan, beq_false_of_ne hne, hu])

private theorem State.not_containsBorrowShrRes_set_of_false_priv {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsBorrowShrRes ℓ) (id : Ident) {v : Val} (hv : v.containsBorrowShrRes ℓ = Bool.false) :
    ¬ (Ω.set id v).containsBorrowShrRes ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook; rw [hv] at hcon; contradiction
    · exact hno (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

private theorem Val.containsBorrowShrRes_false_of_lookup_not_containsBorrowShrRes_priv
    {Ω : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some v) (hno : ¬ Ω.containsBorrowShrRes ℓ) :
    v.containsBorrowShrRes ℓ = Bool.false := by
  induction h generalizing v with
  | id i =>
    rcases Bool.eq_false_or_eq_true (v.containsBorrowShrRes ℓ) with ht | hf
    · exfalso; exact hno (Or.inl ⟨i, v, hlook, ht⟩)
    · exact hf
  | abs id₀ idx =>
    simp only [State.lookup] at hlook
    cases hfind : Ω.findAbs? id₀ with
    | none => simp [hfind] at hlook
    | some A =>
      simp only [hfind] at hlook
      rcases Bool.eq_false_or_eq_true (v.containsBorrowShrRes ℓ) with ht | hf
      · exfalso
        refine hno (Or.inr ⟨A, List.mem_of_find?_eq_some hfind, ?_⟩)
        simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true]
        exact ⟨v, List.mem_of_getElem? hlook, ht⟩
      · exact hf
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;>
      (split at hlook <;> try contradiction) <;>
      cases hlook <;> have hp := ih ‹_› <;> simp_all [Val.containsBorrowShrRes]

private theorem State.not_containsBorrowShrRes_of_update_any_priv {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
    (hno : ¬ Ω.containsBorrowShrRes ℓ) (hupd : Ω.update h w = some Ω')
    (hw : w.containsBorrowShrRes ℓ = Bool.false) :
    ¬ Ω'.containsBorrowShrRes ℓ := by
  induction h generalizing w Ω' with
  | id i =>
    simp [State.update] at hupd; subst hupd
    exact State.not_containsBorrowShrRes_set_of_false_priv hno i hw
  | abs id₀ idx =>
    simp only [State.update] at hupd
    cases hfind : Ω.findAbs? id₀ with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      cases hupd
      rintro (⟨id', v', hget, hcon⟩ | ⟨B', hB', hcon⟩)
      · exact hno (Or.inl ⟨id', v', hget, hcon⟩)
      · simp only [State.updateAbsVals, List.mem_map] at hB'
        obtain ⟨B, hB, rfl⟩ := hB'
        by_cases hEq : B.absId == id₀
        · simp only [hEq, ↓reduceIte, RegionAbs.containsBorrowShrRes, List.any_eq_true] at hcon
          obtain ⟨u, hu, hucon⟩ := hcon
          rcases List.mem_or_eq_of_mem_set hu with huA | rfl
          · refine hno (Or.inr ⟨A, List.mem_of_find?_eq_some hfind, ?_⟩)
            simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true]
            exact ⟨u, huA, hucon⟩
          · rw [hw] at hucon; contradiction
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hcon
          exact hno (Or.inr ⟨B, hB, hcon⟩)
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsBorrowShrRes_false_of_lookup_not_containsBorrowShrRes_priv hpair hno
      simp only [Val.containsBorrowShrRes, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsBorrowShrRes, hw, hp.2])
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsBorrowShrRes_false_of_lookup_not_containsBorrowShrRes_priv hpair hno
      simp only [Val.containsBorrowShrRes, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsBorrowShrRes, hp.1, hw])
    · split at hupd <;> try contradiction
      exact ih hupd hw
    · split at hupd <;> try contradiction
      exact ih hupd hw
    · split at hupd <;> try contradiction
      exact ih hupd hw
    · split at hupd <;> try contradiction
      exact ih hupd hw

private theorem Val.containsLoanShr_false_of_isPlainVal_priv {v : Val} (h : v.isPlainVal = Bool.true) (ℓ : Loan) :
    v.containsLoanShr ℓ = Bool.false := by
  induction v with
  | lit _ | sym _ _ => rfl
  | left _ _ ih | right _ _ ih =>
    simp only [Val.isPlainVal] at h; exact ih h
  | pair _ _ iha ihb =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at h
    simp [Val.containsLoanShr, iha h.1, ihb h.2]
  | bot _ | borrowShr _ | borrowMut _ _ | borrowRes _ | loanShr _ _ | loanMut _ _ | ignored _ =>
    simp [Val.isPlainVal] at h

private theorem State.update_inv_of_uniqueAbsIn_priv {Ω Ω' : State} {h : Hole} {u w : Val}
    (huniq : h.UniqueAbsIn Ω)
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω') :
    Ω'.update h u = some Ω := by
  rw [State.update_idem hupd u]
  exact State.update_self_of_lookup_uniqueAbsIn huniq hlook

private theorem Hole.UniqueAbsIn.of_rewriteBorrowShr_priv {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State} {h : Hole}
    (huniq : h.UniqueAbsIn Ω₁) (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) : h.UniqueAbsIn Ω₂ := by
  induction hrew with
  | refl => exact huniq
  | step _ _ hupd _ ih => exact ih.of_update hupd

private theorem Hole.UniqueAbsIn.of_rewriteBorrowShrRes_priv {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State} {h : Hole}
    (huniq : h.UniqueAbsIn Ω₁) (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) : h.UniqueAbsIn Ω₂ := by
  induction hrew with
  | refl => exact huniq
  | stepShr _ _ hupd _ ih => exact ih.of_update hupd
  | stepRes _ _ hupd _ ih => exact ih.of_update hupd

private theorem Hole.UniqueAbsIn.of_rewriteBorrowShrList_priv {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State} {h : Hole}
    (huniq : h.UniqueAbsIn Ω₁) (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) : h.UniqueAbsIn Ω₂ := by
  induction hrew with
  | nil _ => exact huniq
  | cons hstep _ ih => exact ih (huniq.of_rewriteBorrowShr_priv hstep)

private theorem State.findAbs?_pushAbs_of_freshAbsId_priv {Ω : State} {A : RegionAbs}
    (hfresh : Ω.FreshAbsId A.absId) :
    (Ω.pushAbs A).findAbs? A.absId = some A := by
  simp only [State.findAbs?, State.pushAbs, List.find?_append]
  have hnone : Ω.abs.find? (fun B => B.absId == A.absId) = none := by
    rw [List.find?_eq_none]
    intro B hB hEq
    exact hfresh ⟨B, hB, eq_of_beq hEq⟩
  simp [hnone]

private theorem State.updateAbsVals_pushAbs_of_freshAbsId_priv {Ω : State} {absId : AbsId}
    {regions : List RegionVar} {vals vals' : List Val}
    (hfresh : Ω.FreshAbsId absId) :
    (Ω.pushAbs { absId := absId, regions := regions, vals := vals }).updateAbsVals absId vals' =
      Ω.pushAbs { absId := absId, regions := regions, vals := vals' } := by
  cases Ω with
  | mk env abs =>
    simp only [State.updateAbsVals, State.pushAbs, List.map_append, List.map_cons, List.map_nil,
      beq_self_eq_true, ↓reduceIte, State.mk.injEq, true_and]
    congr 1
    induction abs with
    | nil => rfl
    | cons B bs ih =>
      have hne : (B.absId == absId) = Bool.false :=
        beq_false_of_ne fun hEq => hfresh ⟨B, List.mem_cons_self .., hEq⟩
      have hfresh' : (State.mk env bs).FreshAbsId absId :=
        fun ⟨B', hB', hEq⟩ => hfresh ⟨B', List.mem_cons_of_mem B hB', hEq⟩
      simp only [List.map_cons, hne, Bool.false_eq_true, ↓reduceIte, ih hfresh']

private theorem State.uniqueAbsAt_pushAbs_of_freshAbsId_priv {Ω : State} {A : RegionAbs}
    (hfresh : Ω.FreshAbsId A.absId) :
    (Ω.pushAbs A).UniqueAbsAt A.absId := by
  simp only [State.UniqueAbsAt, State.pushAbs, List.countP_append, List.countP_cons, List.countP_nil,
    beq_self_eq_true, ↓reduceIte]
  have hzero : Ω.abs.countP (fun B => B.absId == A.absId) = 0 := by
    rw [List.countP_eq_zero]
    intro B hB hEq
    exact hfresh ⟨B, hB, eq_of_beq hEq⟩
  omega

private theorem State.lookup_pushAbs_slot1_loanShr_append_priv
    {Ω : State} {absId : AbsId} {regions : List RegionVar} {v₀ v₁ : Val} {ℓ₁ : Loan}
    (hfreshAbs : Ω.FreshAbsId absId) (vh : ValHole) :
    (Ω.pushAbs { absId := absId, regions := regions, vals := [v₀, .loanShr ℓ₁ v₁] }).lookup
      (((Hole.abs absId 1).step .loanShr).append vh) = v₁.lookup vh := by
  let A : RegionAbs := { absId := absId, regions := regions, vals := [v₀, .loanShr ℓ₁ v₁] }
  have hfind : (Ω.pushAbs A).findAbs? absId = some A :=
    State.findAbs?_pushAbs_of_freshAbsId_priv hfreshAbs
  have hstep : (Ω.pushAbs A).lookup ((Hole.abs absId 1).step .loanShr) = some v₁ := by
    simp [State.lookup, hfind, A]
  exact State.lookup_append hstep vh

private theorem State.update_pushAbs_slot1_loanShr_append_priv
    {Ω : State} {absId : AbsId} {regions : List RegionVar} {v₀ v₁ v₁' w : Val} {ℓ₁ : Loan}
    (hfreshAbs : Ω.FreshAbsId absId) {vh : ValHole}
    (hupd_v : v₁.update vh w = some v₁') :
    (Ω.pushAbs { absId := absId, regions := regions, vals := [v₀, .loanShr ℓ₁ v₁] }).update
      (((Hole.abs absId 1).step .loanShr).append vh) w =
      some (Ω.pushAbs { absId := absId, regions := regions, vals := [v₀, .loanShr ℓ₁ v₁'] }) := by
  let A : RegionAbs := { absId := absId, regions := regions, vals := [v₀, .loanShr ℓ₁ v₁] }
  have hfind : (Ω.pushAbs A).findAbs? absId = some A :=
    State.findAbs?_pushAbs_of_freshAbsId_priv hfreshAbs
  have hstep : (Ω.pushAbs A).lookup ((Hole.abs absId 1).step .loanShr) = some v₁ := by
    simp [State.lookup, hfind, A]
  rw [State.update_append hstep vh hupd_v]
  simp [State.update, State.lookup, hfind, A, State.updateAbsVals_pushAbs_of_freshAbsId_priv hfreshAbs]

private theorem Hole.uniqueAbsIn_pushAbs_slot1_loanShr_append_priv
    {Ω : State} {absId : AbsId} {regions : List RegionVar} {vals : List Val}
    (hfreshAbs : Ω.FreshAbsId absId) (vh : ValHole) :
    (((Hole.abs absId 1).step .loanShr).append vh).UniqueAbsIn
      (Ω.pushAbs { absId := absId, regions := regions, vals := vals }) := by
  unfold Hole.UniqueAbsIn
  rw [Hole.absId?_append]
  exact State.uniqueAbsAt_pushAbs_of_freshAbsId_priv hfreshAbs

private theorem State.ne_of_lookup_loanShr_of_freshLoan_priv {Ω : State} {h : Hole} {ℓ_a ℓ : Loan} {w : Val}
    (hlook : Ω.lookup h = some (.loanShr ℓ_a w)) (hfresh : Ω.FreshLoan ℓ) :
    ℓ ≠ ℓ_a := by
  rintro rfl
  have hfalse := Val.containsLoan_false_of_lookup_freshLoan_priv hlook hfresh
  simp [Val.containsLoan] at hfalse

private theorem State.update_loanShr_sub_props_priv
    {Ω_l : State} {h_loan : Hole} {ℓ₀ ℓ_r : Loan} {v v'_l w_l : Val} {vh_l : ValHole}
    (hloan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hlook_vl : v.lookup vh_l = some w_l)
    (hupd_vl : v.update vh_l (.loanShr ℓ_r w_l) = some v'_l)
    (hfresh_r : Ω_l.FreshLoan ℓ_r)
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ') :
    ∃ Ω'_l,
      Ω_l.lookup ((h_loan.step .loanShr).append vh_l) = some w_l ∧
      Ω_l.update ((h_loan.step .loanShr).append vh_l) (.loanShr ℓ_r w_l) = some Ω'_l ∧
      Ω_l.update h_loan (.loanShr ℓ₀ v'_l) = some Ω'_l ∧
      Ω'_l.lookup h_loan = some (.loanShr ℓ₀ v'_l) ∧
      (∀ w, Ω'_l.update h_loan w = Ω_l.update h_loan w) ∧
      v'_l.allLoansShr.Nodup ∧
      (∀ Ω_c, Ω'_l.update h_loan (.lit .unit) = some Ω_c →
        ∀ ℓ' ∈ v'_l.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ') := by
  have hstep : Ω_l.lookup (h_loan.step .loanShr) = some v := by
    simp [State.lookup, hloan]
  have hlook_full : Ω_l.lookup ((h_loan.step .loanShr).append vh_l) = some w_l := by
    rw [State.lookup_append hstep vh_l, hlook_vl]
  obtain ⟨Ω'_l, hupd_hloan, hlook_hloan'⟩ := State.update_lookup_self hloan (.loanShr ℓ₀ v'_l)
  have hupd_full : Ω_l.update ((h_loan.step .loanShr).append vh_l) (.loanShr ℓ_r w_l) = some Ω'_l := by
    rw [State.update_append hstep vh_l hupd_vl]
    simpa [State.update, hloan] using hupd_hloan
  have hnot_mem : ℓ_r ∉ v.allLoansShr :=
    hfresh_r.not_mem_allLoansShr_of_lookup hloan
  have hnodup' : v'_l.allLoansShr.Nodup :=
    Val.nodup_allLoansShr_of_wrap hlook_vl hupd_vl hnodupInner hnot_mem
  exact ⟨Ω'_l, hlook_full, hupd_full, hupd_hloan, hlook_hloan',
    fun w => State.update_idem hupd_hloan w, hnodup',
    State.huniqInner_of_wrap hlook_vl hupd_vl hupd_hloan hfresh_r huniqInner⟩

private theorem List.nodup_map_snd_insert_priv {pre suf : List (Loan × Loan)} {ℓ_a ℓ_r : Loan}
    (hnodup : ((pre ++ suf).map Prod.snd).Nodup)
    (hne : ∀ p ∈ pre ++ suf, ℓ_r ≠ p.2) :
    ((pre ++ (ℓ_a, ℓ_r) :: suf).map Prod.snd).Nodup := by
  rw [List.map_append] at hnodup ⊢
  simp only [List.map_cons]
  rw [List.nodup_append] at hnodup ⊢
  rcases hnodup with ⟨hpre, hsuf, hdisj⟩
  refine ⟨hpre, List.nodup_cons.mpr ⟨?_, hsuf⟩, ?_⟩
  · intro hmem
    obtain ⟨p, hp, hEq⟩ := List.mem_map.mp hmem
    exact hne p (List.mem_append_right _ hp) hEq.symm
  · intro x hx y hy hEq
    subst hEq
    rcases List.mem_cons.mp hy with rfl | hy'
    · obtain ⟨p, hp, hEq⟩ := List.mem_map.mp hx
      exact hne p (List.mem_append_left _ hp) hEq.symm
    · exact hdisj x hx x hy' rfl

/-- Base `ValStateRel` wrapper for `StateRel.reborrowSharedLoan` when the borrow loan `ℓ`
    is identical on both sides (`ℓ ≠ ℓ₁` and `∀ p ∈ splits, p.2 ≠ ℓ`). -/
theorem reborrowSL_valStateRel_same
    {Ω_l Ω₁ Ω₂ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ : Loan}
    {v v_keep v_fresh : Val} {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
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
    (hne_1 : ℓ₁ ≠ ℓ)
    (hne_splits : ∀ p ∈ splits, p.2 ≠ ℓ) :
    ValStateRel (.borrowShr ℓ) Ω_l (.borrowShr ℓ)
      (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }) := by
  intro x hx_l _
  have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
  have hx₁ : Ω₁ (.var x) = none := (State.update_eq_none_iff hlook hupd (.var x)).mpr hx_l
  have hx₂ : Ω₂ (.var x) = none := (hrew.eq_none_iff (.var x)).mp hx₁
  have hnoMut_set :
      Ω₁.set (.var x) (.borrowShr ℓ) = Ω₂.set (.var x) (.borrowShr ℓ) ∨
      (¬ (Ω₂.set (.var x) (.borrowShr ℓ)).containsBorrowShrRes ℓ₀ →
        (Ω₂.set (.var x) (.borrowShr ℓ)).FreshLoan ℓ₀) := by
    rcases hnoMut with rfl | hfn
    · exact Or.inl rfl
    · refine Or.inr (fun hno_set => ?_)
      have hne_0 : ℓ₀ ≠ ℓ := fun hEq => by
        subst hEq
        exact hno_set (Or.inl ⟨.var x, .borrowShr ℓ₀, State.set_self Ω₂ (.var x) (.borrowShr ℓ₀),
          by simp [Val.containsBorrowShrRes]⟩)
      have hno₂ : ¬ Ω₂.containsBorrowShrRes ℓ₀ :=
        fun h => hno_set (State.containsBorrowShrRes_set_of_none_priv hx₂ h)
      exact (hfn hno₂).set_borrowShr_of_ne_priv (.var x) hne_0
  refine StateRel.reborrowSharedLoan (regions := regions)
    (by rw [State.lookup_set_ne_root _ _ hne, hlook])
    (hpart.set_borrowShr_priv (.var x) ℓ)
    (hfreshLoan.set_borrowShr_of_ne_priv (.var x) hne_1)
    hfreshAbs
    (by rw [State.update_set_ne_root _ _ _ hne, hupd]; rfl)
    (State.not_containsLoanShr_set_of_false_priv hnoLoanShr (.var x) rfl)
    (hrew.set_ne_root hx₁ (.borrowShr ℓ))
    hnoMut_set
    hnodupInner ?_
    ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq)
    (fun p hp => (hfreshSplits p hp).set_borrowShr_of_ne_priv (.var x) (hne_splits p hp))
    hneSplits
    hnodupSplits
    (hrewSplits.set_ne_root hx₂ (.borrowShr ℓ))
  intro Ω_c' hupd_c' ℓ' hmem'
  obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
  rw [State.update_set_ne_root _ _ _ hne, hupd_c] at hupd_c'
  injection hupd_c' with hEq; subst hEq
  obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
  exact ⟨State.not_containsLoanShr_set_of_false_priv h₁ (.var x) rfl,
    State.not_containsLoanMut_set_of_false_priv h₂ (.var x) rfl,
    State.not_containsBorrowMut_set_of_false_priv h₃ (.var x) rfl⟩

/-- `ValStateRel` wrapper for `StateRel.reborrowSharedLoan` when `(ℓ_a, ℓ_r) ∈ splits`
    is an existing split pair. -/
theorem reborrowSL_valStateRel_mem_split
    {Ω_l Ω₁ Ω₂ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ_a ℓ_r : Loan}
    {v v_keep v_fresh : Val} {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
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
    (hmem : (ℓ_a, ℓ_r) ∈ splits)
    (hne_1a : ℓ₁ ≠ ℓ_a)
    (hne_splits_a : ∀ p ∈ splits, p.2 ≠ ℓ_a) :
    ValStateRel (.borrowShr ℓ_a) Ω_l (.borrowShr ℓ_r)
      (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }) := by
  intro x hx_l _
  have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
  have hx₁ : Ω₁ (.var x) = none := (State.update_eq_none_iff hlook hupd (.var x)).mpr hx_l
  have hx₂ : Ω₂ (.var x) = none := (hrew.eq_none_iff (.var x)).mp hx₁
  have hnoMut_set :
      Ω₁.set (.var x) (.borrowShr ℓ_a) = Ω₂.set (.var x) (.borrowShr ℓ_a) ∨
      (¬ (Ω₂.set (.var x) (.borrowShr ℓ_a)).containsBorrowShrRes ℓ₀ →
        (Ω₂.set (.var x) (.borrowShr ℓ_a)).FreshLoan ℓ₀) := by
    rcases hnoMut with rfl | hfn
    · exact Or.inl rfl
    · refine Or.inr (fun hno_set => ?_)
      have hne_0 : ℓ₀ ≠ ℓ_a := fun hEq => by
        subst hEq
        exact hno_set (Or.inl ⟨.var x, .borrowShr ℓ₀, State.set_self Ω₂ (.var x) (.borrowShr ℓ₀),
          by simp [Val.containsBorrowShrRes]⟩)
      have hno₂ : ¬ Ω₂.containsBorrowShrRes ℓ₀ :=
        fun h => hno_set (State.containsBorrowShrRes_set_of_none_priv hx₂ h)
      exact (hfn hno₂).set_borrowShr_of_ne_priv (.var x) hne_0
  refine StateRel.reborrowSharedLoan (regions := regions)
    (by rw [State.lookup_set_ne_root _ _ hne, hlook])
    (hpart.set_borrowShr_priv (.var x) ℓ_a)
    (hfreshLoan.set_borrowShr_of_ne_priv (.var x) hne_1a)
    hfreshAbs
    (by rw [State.update_set_ne_root _ _ _ hne, hupd]; rfl)
    (State.not_containsLoanShr_set_of_false_priv hnoLoanShr (.var x) rfl)
    (hrew.set_ne_root hx₁ (.borrowShr ℓ_a))
    hnoMut_set
    hnodupInner ?_
    ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq)
    (fun p hp => (hfreshSplits p hp).set_borrowShr_of_ne_priv (.var x) (hne_splits_a p hp))
    hneSplits
    hnodupSplits
    (RewriteBorrowShrList.mem_split_step hmem hrewSplits hx₂)
  intro Ω_c' hupd_c' ℓ' hmem'
  obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
  rw [State.update_set_ne_root _ _ _ hne, hupd_c] at hupd_c'
  injection hupd_c' with hEq; subst hEq
  obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
  exact ⟨State.not_containsLoanShr_set_of_false_priv h₁ (.var x) rfl,
    State.not_containsLoanMut_set_of_false_priv h₂ (.var x) rfl,
    State.not_containsBorrowMut_set_of_false_priv h₃ (.var x) rfl⟩

private theorem State.NoMixedLoans.set_of_no_loans_priv {Ω : State} (hno : Ω.NoMixedLoans)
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
  exact ⟨State.not_containsLoanMut_set_of_false_priv (hno ℓ hshr_Ω).1 id (hlm ℓ),
    State.not_containsBorrowMut_set_of_false_priv (hno ℓ hshr_Ω).2 id (hbm ℓ)⟩

private theorem reborrowSL_freshLoan_of_noMixedLoans_priv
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
    exact hrew.anyValTree_imp (fun _ => rfl) (fun _ => rfl) hls
  · exact hnoBor hbs
  · apply hno_lm
    rw [State.containsLoanMut_iff_anyValTree] at hlm ⊢
    rcases State.AnyValTree.of_update hupd
        (hrew.anyValTree_imp (fun _ => rfl) (fun _ => rfl) hlm) with hΩ | hvf
    · exact hΩ
    · simp only [Val.treeSum, fLoanMut, Nat.zero_add] at hvf
      exact State.AnyValTree.of_lookup hlook (by
        simp only [Val.treeSum, fLoanMut, Nat.zero_add]
        exact hpart.treeSum_pos_imp (fun _ _ => rfl) (Or.inr hvf))
  · apply hno_bm
    rw [State.containsBorrowMut_iff_anyValTree] at hbm ⊢
    rcases State.AnyValTree.of_update hupd
        (hrew.anyValTree_imp (fun _ => rfl) (fun _ => rfl) hbm) with hΩ | hvf
    · exact hΩ
    · simp only [Val.treeSum, fBorMut, Nat.zero_add] at hvf
      exact State.AnyValTree.of_lookup hlook (by
        simp only [Val.treeSum, fBorMut, Nat.zero_add]
        exact hpart.treeSum_pos_imp (fun _ _ => rfl) (Or.inr hvf))

/-- `ValStateRel` wrapper for `StateRel.reborrowSharedLoan` when `h_r = h_loan`
    (so `.borrowShr ℓ₀` on the left is rewritten to `.borrowShr ℓ₁` on the right). -/
theorem reborrowSL_valStateRel_01
    {Ω_l Ω₁ Ω₂ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan}
    {v v_keep v_fresh : Val} {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    (hnoMixed : Ω_l.NoMixedLoans)
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃) :
    ValStateRel (.borrowShr ℓ₀) Ω_l (.borrowShr ℓ₁)
      (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }) := by
  intro x hx_l _
  have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
  have hx₁ : Ω₁ (.var x) = none := (State.update_eq_none_iff hlook hupd (.var x)).mpr hx_l
  have hx₂ : Ω₂ (.var x) = none := (hrew.eq_none_iff (.var x)).mp hx₁
  have hne_10 : ℓ₁ ≠ ℓ₀ := State.ne_of_lookup_loanShr_of_freshLoan_priv hlook hfreshLoan
  have hne_splits_0 : ∀ p ∈ splits, p.2 ≠ ℓ₀ :=
    fun p hp => State.ne_of_lookup_loanShr_of_freshLoan_priv hlook (hfreshSplits p hp)
  have hrew_full : RewriteBorrowShrRes ℓ₀ ℓ₁ (Ω₁.set (.var x) (.borrowShr ℓ₀)) (Ω₂.set (.var x) (.borrowShr ℓ₁)) :=
    RewriteBorrowShrRes.stepShr_set_var hrew hx₁
  have hlook_set : (Ω_l.set (.var x) (.borrowShr ℓ₀)).lookup h_loan = some (.loanShr ℓ₀ v) := by
    rw [State.lookup_set_ne_root _ _ hne, hlook]
  have hpart_set : SharedReborrowVal (Ω_l.set (.var x) (.borrowShr ℓ₀)) v v_keep v_fresh splits :=
    hpart.set_borrowShr_priv (.var x) ℓ₀
  have hupd_set : (Ω_l.set (.var x) (.borrowShr ℓ₀)).update h_loan (.loanShr ℓ₁ v_fresh) =
      some (Ω₁.set (.var x) (.borrowShr ℓ₀)) := by
    rw [State.update_set_ne_root _ _ _ hne, hupd]; rfl
  have hnoLS_set : ¬ (Ω₁.set (.var x) (.borrowShr ℓ₀)).containsLoanShr ℓ₀ :=
    State.not_containsLoanShr_set_of_false_priv hnoLoanShr (.var x) rfl
  have hnoMixed_set : (Ω_l.set (.var x) (.borrowShr ℓ₀)).NoMixedLoans :=
    hnoMixed.set_of_no_loans_priv (.var x) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  refine StateRel.reborrowSharedLoan (regions := regions)
    hlook_set hpart_set
    (hfreshLoan.set_borrowShr_of_ne_priv (.var x) hne_10)
    hfreshAbs
    hupd_set hnoLS_set hrew_full
    (Or.inr (reborrowSL_freshLoan_of_noMixedLoans_priv hnoMixed_set
      hlook_set hpart_set hupd_set hnoLS_set hrew_full))
    hnodupInner ?_
    ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq)
    (fun p hp => (hfreshSplits p hp).set_borrowShr_of_ne_priv (.var x) (hne_splits_0 p hp))
    hneSplits
    hnodupSplits
    (hrewSplits.set_ne_root hx₂ (.borrowShr ℓ₁))
  intro Ω_c' hupd_c' ℓ' hmem'
  obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
  rw [State.update_set_ne_root _ _ _ hne, hupd_c] at hupd_c'
  injection hupd_c' with hEq; subst hEq
  obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
  exact ⟨State.not_containsLoanShr_set_of_false_priv h₁ (.var x) rfl,
    State.not_containsLoanMut_set_of_false_priv h₂ (.var x) rfl,
    State.not_containsBorrowMut_set_of_false_priv h₃ (.var x) rfl⟩

/-- `ValStateRel` wrapper for `StateRel.reborrowSharedLoan` when a new split `(ℓ_a, ℓ_r)`
    is inserted into `splits = pre ++ suf`. -/
theorem reborrowSL_valStateRel_insert_split
    {Ω_l Ω₁ Ω₂ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ_a ℓ_r : Loan}
    {v v'_k v_fresh : Val} {pre suf : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v'_k v_fresh (pre ++ (ℓ_a, ℓ_r) :: suf))
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfresh_r : Ω_l.FreshLoan ℓ_r)
    (hne_r1 : ℓ_r ≠ ℓ₁)
    (hne_r_splits : ∀ p ∈ pre ++ suf, ℓ_r ≠ p.2)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ pre ++ suf, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ pre ++ suf, p.2 ≠ ℓ₁)
    (hnodupSplits : ((pre ++ suf).map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList (pre ++ suf) Ω₂ Ω₃)
    (hne_1a : ℓ₁ ≠ ℓ_a)
    (hne_ra : ℓ_r ≠ ℓ_a)
    (hne_splits_a : ∀ p ∈ pre ++ suf, p.2 ≠ ℓ_a) :
    ValStateRel (.borrowShr ℓ_a) Ω_l (.borrowShr ℓ_r)
      (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v'_k] }) := by
  intro x hx_l _
  have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
  have hx₁ : Ω₁ (.var x) = none := (State.update_eq_none_iff hlook hupd (.var x)).mpr hx_l
  have hx₂ : Ω₂ (.var x) = none := (hrew.eq_none_iff (.var x)).mp hx₁
  have hnoMut_set :
      Ω₁.set (.var x) (.borrowShr ℓ_a) = Ω₂.set (.var x) (.borrowShr ℓ_a) ∨
      (¬ (Ω₂.set (.var x) (.borrowShr ℓ_a)).containsBorrowShrRes ℓ₀ →
        (Ω₂.set (.var x) (.borrowShr ℓ_a)).FreshLoan ℓ₀) := by
    rcases hnoMut with rfl | hfn
    · exact Or.inl rfl
    · refine Or.inr (fun hno_set => ?_)
      have hne_0a : ℓ₀ ≠ ℓ_a := fun hEq => by
        subst hEq
        exact hno_set (Or.inl ⟨.var x, .borrowShr ℓ₀, State.set_self Ω₂ (.var x) (.borrowShr ℓ₀),
          by simp [Val.containsBorrowShrRes]⟩)
      have hno₂ : ¬ Ω₂.containsBorrowShrRes ℓ₀ :=
        fun h => hno_set (State.containsBorrowShrRes_set_of_none_priv hx₂ h)
      exact (hfn hno₂).set_borrowShr_of_ne_priv (.var x) hne_0a
  refine StateRel.reborrowSharedLoan (regions := regions)
    (by rw [State.lookup_set_ne_root _ _ hne, hlook])
    (hpart.set_borrowShr_priv (.var x) ℓ_a)
    (hfreshLoan.set_borrowShr_of_ne_priv (.var x) hne_1a)
    hfreshAbs
    (by rw [State.update_set_ne_root _ _ _ hne, hupd]; rfl)
    (State.not_containsLoanShr_set_of_false_priv hnoLoanShr (.var x) rfl)
    (hrew.set_ne_root hx₁ (.borrowShr ℓ_a))
    hnoMut_set
    hnodupInner ?_
    ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq)
    ?_
    ?_
    (List.nodup_map_snd_insert_priv hnodupSplits hne_r_splits)
    (RewriteBorrowShrList.insert_split_step_priv hrewSplits hx₂)
  · intro Ω_c' hupd_c' ℓ' hmem'
    obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
    rw [State.update_set_ne_root _ _ _ hne, hupd_c] at hupd_c'
    injection hupd_c' with hEq; subst hEq
    obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
    exact ⟨State.not_containsLoanShr_set_of_false_priv h₁ (.var x) rfl,
      State.not_containsLoanMut_set_of_false_priv h₂ (.var x) rfl,
      State.not_containsBorrowMut_set_of_false_priv h₃ (.var x) rfl⟩
  · intro p hp
    rcases List.mem_append.mp hp with hp_pre | hp_cons
    · have hp_all : p ∈ pre ++ suf := List.mem_append_left _ hp_pre
      exact (hfreshSplits p hp_all).set_borrowShr_of_ne_priv (.var x) (hne_splits_a p hp_all)
    · rcases List.mem_cons.mp hp_cons with rfl | hp_suf
      · exact hfresh_r.set_borrowShr_of_ne_priv (.var x) hne_ra
      · have hp_all : p ∈ pre ++ suf := List.mem_append_right _ hp_suf
        exact (hfreshSplits p hp_all).set_borrowShr_of_ne_priv (.var x) (hne_splits_a p hp_all)
  · intro p hp
    rcases List.mem_append.mp hp with hp_pre | hp_cons
    · exact hneSplits p (List.mem_append_left _ hp_pre)
    · rcases List.mem_cons.mp hp_cons with rfl | hp_suf
      · exact hne_r1
      · exact hneSplits p (List.mem_append_right _ hp_suf)

private theorem State.not_containsLoanShr_of_update_priv
    {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanShr ℓ) (hupd : Ω.update h w = some Ω')
    (hw : w.containsLoanShr ℓ = Bool.false) :
    ¬ Ω'.containsLoanShr ℓ :=
  State.not_containsLoanShr_of_update_any hupd hno hw

private theorem Val.containsLoan_false_of_isPlainVal_priv {v : Val} (hplain : v.isPlainVal = Bool.true) (ℓ : Loan) :
    v.containsLoan ℓ = Bool.false := by
  induction v with
  | lit _ | sym _ _ => rfl
  | bot _ | borrowShr _ | borrowRes _ | borrowMut _ _ | loanShr _ _ | loanMut _ _ | ignored _ =>
    simp [Val.isPlainVal] at hplain
  | left _ _ ih | right _ _ ih => exact ih hplain
  | pair a b iha ihb =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hplain
    simp [Val.containsLoan, iha hplain.1, ihb hplain.2]

private theorem ValStateRel.toSymbolic_right_priv
    {v_l : Val} {Ω_l Ω_mid Ω_r : State} {ℓ : Loan} {h_sym : Hole} {w_sym : Val} {σ : SymId} {τ : Ty}
    (hval : ValStateRel v_l Ω_l (.borrowShr ℓ) Ω_mid)
    (hlook : Ω_mid.lookup h_sym = some w_sym)
    (hplain : w_sym.isPlainVal = Bool.true)
    (hfreshSym : Ω_mid.FreshSym σ)
    (hupd : Ω_mid.update h_sym (.sym σ τ) = some Ω_r)
    (hsize : w_sym.sizeof = τ.sizeof)
    (hty : w_sym.ty = τ)
    (huniq : h_sym.UniqueAbsIn Ω_mid) :
    ValStateRel v_l Ω_l (.borrowShr ℓ) Ω_r := by
  intro x hx_l hx_r
  have hx_mid : Ω_mid (.var x) = none := (State.update_eq_none_iff hlook hupd (.var x)).mp hx_r
  have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_mid
  refine (hval x hx_l hx_mid).trans ?_
  exact StateRel.toSymbolic
    (by rw [State.lookup_set_ne_root _ _ hne, hlook])
    hplain
    (hfreshSym.set_of_false_priv (.var x) rfl)
    (by rw [State.update_set_ne_root _ _ _ hne, hupd]; rfl)
    hsize hty
    ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq)

private theorem Hole.absId?_ne_of_lookup_of_freshAbsId_priv {Ω : State} {h : Hole} {v : Val} {absId : AbsId}
    (hlook : Ω.lookup h = some v) (hfresh : Ω.FreshAbsId absId) :
    h.absId? ≠ some absId := by
  induction h generalizing v with
  | id _ => intro hc; cases hc
  | abs id₀ idx =>
    rintro ⟨⟩
    simp only [State.lookup] at hlook
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hlook
    | some A =>
      simp only [State.findAbs?] at hfind
      have hp : (A.absId == absId) = Bool.true :=
        List.find?_some (p := fun B : RegionAbs => B.absId == absId) hfind
      exact hfresh ⟨A, List.mem_of_find?_eq_some hfind, eq_of_beq hp⟩
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;>
      (split at hlook <;> try contradiction) <;>
      exact ih ‹_›

private theorem State.findAbs?_pushAbs_of_ne_priv {Ω : State} {A : RegionAbs} {id₀ : AbsId}
    (hne : id₀ ≠ A.absId) :
    (Ω.pushAbs A).findAbs? id₀ = Ω.findAbs? id₀ := by
  simp only [State.findAbs?, State.pushAbs, List.find?_append]
  cases Ω.abs.find? (fun B => B.absId == id₀) with
  | some B => rfl
  | none =>
    have hfalse : (A.absId == id₀) = Bool.false := beq_false_of_ne hne.symm
    simp [hfalse]

private theorem State.updateAbsVals_pushAbs_of_ne_priv {Ω : State} {A : RegionAbs} {id₀ : AbsId} {vals' : List Val}
    (hne : id₀ ≠ A.absId) :
    (Ω.pushAbs A).updateAbsVals id₀ vals' = (Ω.updateAbsVals id₀ vals').pushAbs A :=
  State.updateAbsVals_pushAbs_ne Ω A id₀ vals' hne

private theorem State.lookup_pushAbs_of_absId?_ne_priv {Ω : State} {A : RegionAbs} {h : Hole}
    (hne : h.absId? ≠ some A.absId) :
    (Ω.pushAbs A).lookup h = Ω.lookup h := by
  induction h with
  | id _ => rfl
  | abs id₀ idx =>
    have hne_id : id₀ ≠ A.absId := fun e => hne (by simp [Hole.absId?, e])
    simp [State.lookup, State.findAbs?_pushAbs_of_ne_priv hne_id]
  | step h₀ δ ih =>
    have ih₀ := ih hne
    cases δ <;> simp [State.lookup, ih₀]

private theorem State.update_pushAbs_of_absId?_ne_priv {Ω : State} {A : RegionAbs} {h : Hole} {w : Val}
    (hne : h.absId? ≠ some A.absId) :
    (Ω.pushAbs A).update h w = (Ω.update h w).map (fun Ω' => Ω'.pushAbs A) := by
  induction h generalizing w with
  | id i => rfl
  | abs id₀ idx =>
    have hne_id : id₀ ≠ A.absId := fun e => hne (by simp [Hole.absId?, e])
    simp only [State.update, State.findAbs?_pushAbs_of_ne_priv hne_id]
    cases Ω.findAbs? id₀ with
    | none => rfl
    | some B =>
      split
      · simp [State.updateAbsVals_pushAbs_of_ne_priv hne_id]
      · rfl
  | step h₀ δ ih =>
    have hlook₀ : (Ω.pushAbs A).lookup h₀ = Ω.lookup h₀ := State.lookup_pushAbs_of_absId?_ne_priv hne
    cases δ <;> simp only [State.update, hlook₀] <;>
      (split <;> try rfl) <;>
      exact ih hne

/-- Direct-Wrap branch for `reborrowSharedLoan` when `SharedLoanStep.fresh` updates `v_fresh`
    to `v'_f` at `vh_f` (so `h_r = (h_loan.step .loanShr).append vh_f`) and `v` is directly wrapped at `vh_l`. -/
theorem reborrowSL_post_rel_fresh_wrap
    {Ω_l Ω₁ Ω₂ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ_r : Loan}
    {v v_keep v_fresh v'_f v'_l u_f w_l : Val} {vh_f vh_l : ValHole}
    {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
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
    (hfresh_push : (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).FreshLoan ℓ_r)
    (hlook_f : v_fresh.lookup vh_f = some u_f)
    (hupd_f : v_fresh.update vh_f (.loanShr ℓ_r u_f) = some v'_f)
    (hlook_l : v.lookup vh_l = some w_l)
    (hupd_l : v.update vh_l (.loanShr ℓ_r w_l) = some v'_l)
    (hpart' : SharedReborrowVal Ω_l v'_l v_keep v'_f splits) :
    ∃ Ω'_l u_r Ω'_3,
      Ω_l.lookup ((h_loan.step .loanShr).append vh_l) = some w_l ∧
      Ω_l.update ((h_loan.step .loanShr).append vh_l) (.loanShr ℓ_r w_l) = some Ω'_l ∧
      Ω₃.lookup ((h_loan.step .loanShr).append vh_f) = some u_r ∧
      Ω₃.update ((h_loan.step .loanShr).append vh_f) (.loanShr ℓ_r u_r) = some Ω'_3 ∧
      ValStateRel (.borrowShr ℓ_r) Ω'_l (.borrowShr ℓ_r)
        (Ω'_3.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }) := by
  obtain ⟨hfresh_r, hne_r0, hne_r1, hne_r_splits⟩ :=
    reborrowSL_freshLoan_back hlook hpart hupd hrew hrewSplits hfresh_push
  have hne_r_snd : ∀ p ∈ splits, ℓ_r ≠ p.2 := fun p hp => (hne_r_splits p hp).2
  obtain ⟨Ω'_l, hlook_full, hupd_full, _, hlook_hloan', hupd_eq, hnodup', huniqInner'⟩ :=
    State.update_loanShr_sub_props_priv hlook hlook_l hupd_l hfresh_r hnodupInner huniqInner
  have hlook₁ : Ω₁.lookup h_loan = some (.loanShr ℓ₁ v_fresh) := State.lookup_of_update hupd
  have hstep₁ : Ω₁.lookup (h_loan.step .loanShr) = some v_fresh := by simp [State.lookup, hlook₁]
  have hlook₁_f : Ω₁.lookup ((h_loan.step .loanShr).append vh_f) = some u_f :=
    (State.lookup_append hstep₁ vh_f).trans hlook_f
  obtain ⟨Ω'_1, hupd'_1, _⟩ := State.update_lookup_self hlook₁ (.loanShr ℓ₁ v'_f)
  have hupd₁_f : Ω₁.update ((h_loan.step .loanShr).append vh_f) (.loanShr ℓ_r u_f) = some Ω'_1 := by
    rw [State.update_append hstep₁ vh_f hupd_f]
    simpa [State.update, hlook₁] using hupd'_1
  have hupd'_hloan : Ω'_l.update h_loan (.loanShr ℓ₁ v'_f) = some Ω'_1 := by
    rw [hupd_eq, ← State.update_idem hupd (.loanShr ℓ₁ v'_f)]
    exact hupd'_1
  obtain ⟨u₂, Ω'_2, hlook₂_f, hupd₂_f, hrew'⟩ := hrew.of_wrapLoanShr_priv hlook₁_f hupd₁_f
  obtain ⟨u_r, Ω'_3, hlook_3f, hupd_3f, hrewSplits'⟩ := hrewSplits.of_wrapLoanShr_priv hlook₂_f hupd₂_f
  have hnoLoanShr' : ¬ Ω'_1.containsLoanShr ℓ₀ :=
    State.not_containsLoanShr_of_update_loanShr_ne_priv hnoLoanShr hlook₁_f hne_r0.symm hupd₁_f
  have hnoMut' : Ω'_1 = Ω'_2 ∨ (¬ Ω'_2.containsBorrowShrRes ℓ₀ → Ω'_2.FreshLoan ℓ₀) := by
    rcases hnoMut with rfl | hfn
    · left
      rw [hlook₁_f] at hlook₂_f; injection hlook₂_f with hEq_u; subst hEq_u
      rw [hupd₁_f] at hupd₂_f; injection hupd₂_f with hEq_2
    · right
      intro hno'_2
      have huniq_2 : ((h_loan.step .loanShr).append vh_f).UniqueAbsIn Ω₂ :=
        (((huniq.of_update hupd).of_absId?_eq (by simp)).of_rewriteBorrowShrRes_priv hrew)
      have hinv_2 : Ω'_2.update ((h_loan.step .loanShr).append vh_f) u₂ = some Ω₂ :=
        State.update_inv_of_uniqueAbsIn_priv huniq_2 hlook₂_f hupd₂_f
      have hu₂_no : u₂.containsBorrowShrRes ℓ₀ = Bool.false := by
        have h := Val.containsBorrowShrRes_false_of_lookup_not_containsBorrowShrRes_priv
          (State.lookup_of_update hupd₂_f) hno'_2
        simpa [Val.containsBorrowShrRes] using h
      have hno_2 : ¬ Ω₂.containsBorrowShrRes ℓ₀ :=
        State.not_containsBorrowShrRes_of_update_any_priv hno'_2 hinv_2 hu₂_no
      exact (hfn hno_2).of_update_loanShr_ne_priv hlook₂_f hne_r0.symm hupd₂_f
  refine ⟨Ω'_l, u_r, Ω'_3, hlook_full, hupd_full, hlook_3f, hupd_3f, ?_⟩
  exact reborrowSL_valStateRel_same
    hlook_hloan'
    (hpart'.of_update_loanShr_priv hlook_full hupd_full)
    (hfreshLoan.of_update_loanShr_ne_priv hlook_full hne_r1.symm hupd_full)
    (hfreshAbs.of_update_priv hupd_full)
    hupd'_hloan hnoLoanShr' hrew' hnoMut' hnodup' huniqInner'
    (huniq.of_update hupd_full)
    (fun p hp => (hfreshSplits p hp).of_update_loanShr_ne_priv hlook_full (hne_r_snd p hp).symm hupd_full)
    hneSplits hnodupSplits hrewSplits'
    hne_r1.symm
    (fun p hp => (hne_r_snd p hp).symm)

/-- Split-Kept branch for `reborrowSharedLoan` when `SharedLoanStep.fresh` updates `v_fresh`
    to `v'_f` at `vh_f` and `v.lookup vh_l = some (.loanShr ℓ_a w_l)` is reused on the left via a new split `(ℓ_a, ℓ_r)`. -/
theorem reborrowSL_post_rel_fresh_split
    {Ω_l Ω₁ Ω₂ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ_a ℓ_r : Loan}
    {v v_keep v_fresh v'_f u_f w_l : Val} {vh_f vh_l : ValHole}
    {splits pre suf : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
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
    (hfresh_push : (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).FreshLoan ℓ_r)
    (hlook_f : v_fresh.lookup vh_f = some u_f)
    (hupd_f : v_fresh.update vh_f (.loanShr ℓ_r u_f) = some v'_f)
    (hlook_l : v.lookup vh_l = some (.loanShr ℓ_a w_l))
    (hsplit_eq : splits = pre ++ suf)
    (hpart' : SharedReborrowVal Ω_l v v_keep v'_f (pre ++ (ℓ_a, ℓ_r) :: suf)) :
    ∃ u_r Ω'_3,
      Ω_l.lookup ((h_loan.step .loanShr).append vh_l) = some (.loanShr ℓ_a w_l) ∧
      Ω₃.lookup ((h_loan.step .loanShr).append vh_f) = some u_r ∧
      Ω₃.update ((h_loan.step .loanShr).append vh_f) (.loanShr ℓ_r u_r) = some Ω'_3 ∧
      ValStateRel (.borrowShr ℓ_a) Ω_l (.borrowShr ℓ_r)
        (Ω'_3.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }) := by
  obtain ⟨hfresh_r, hne_r0, hne_r1, hne_r_splits⟩ :=
    reborrowSL_freshLoan_back hlook hpart hupd hrew hrewSplits hfresh_push
  have hne_r_snd : ∀ p ∈ splits, ℓ_r ≠ p.2 := fun p hp => (hne_r_splits p hp).2
  have hstep : Ω_l.lookup (h_loan.step .loanShr) = some v := by simp [State.lookup, hlook]
  have hlook_full : Ω_l.lookup ((h_loan.step .loanShr).append vh_l) = some (.loanShr ℓ_a w_l) :=
    (State.lookup_append hstep vh_l).trans hlook_l
  have hlook₁ : Ω₁.lookup h_loan = some (.loanShr ℓ₁ v_fresh) := State.lookup_of_update hupd
  have hstep₁ : Ω₁.lookup (h_loan.step .loanShr) = some v_fresh := by simp [State.lookup, hlook₁]
  have hlook₁_f : Ω₁.lookup ((h_loan.step .loanShr).append vh_f) = some u_f :=
    (State.lookup_append hstep₁ vh_f).trans hlook_f
  obtain ⟨Ω'_1, hupd'_1, _⟩ := State.update_lookup_self hlook₁ (.loanShr ℓ₁ v'_f)
  have hupd₁_f : Ω₁.update ((h_loan.step .loanShr).append vh_f) (.loanShr ℓ_r u_f) = some Ω'_1 := by
    rw [State.update_append hstep₁ vh_f hupd_f]
    simpa [State.update, hlook₁] using hupd'_1
  have hupd'_hloan : Ω_l.update h_loan (.loanShr ℓ₁ v'_f) = some Ω'_1 := by
    rw [← State.update_idem hupd (.loanShr ℓ₁ v'_f)]
    exact hupd'_1
  obtain ⟨u₂, Ω'_2, hlook₂_f, hupd₂_f, hrew'⟩ := hrew.of_wrapLoanShr_priv hlook₁_f hupd₁_f
  obtain ⟨u_r, Ω'_3, hlook_3f, hupd_3f, hrewSplits'⟩ := (hsplit_eq ▸ hrewSplits).of_wrapLoanShr_priv hlook₂_f hupd₂_f
  have hnoLoanShr' : ¬ Ω'_1.containsLoanShr ℓ₀ :=
    State.not_containsLoanShr_of_update_loanShr_ne_priv hnoLoanShr hlook₁_f hne_r0.symm hupd₁_f
  have hnoMut' : Ω'_1 = Ω'_2 ∨ (¬ Ω'_2.containsBorrowShrRes ℓ₀ → Ω'_2.FreshLoan ℓ₀) := by
    rcases hnoMut with rfl | hfn
    · left
      rw [hlook₁_f] at hlook₂_f; injection hlook₂_f with hEq_u; subst hEq_u
      rw [hupd₁_f] at hupd₂_f; injection hupd₂_f with hEq_2
    · right
      intro hno'_2
      have huniq_2 : ((h_loan.step .loanShr).append vh_f).UniqueAbsIn Ω₂ :=
        (((huniq.of_update hupd).of_absId?_eq (by simp)).of_rewriteBorrowShrRes_priv hrew)
      have hinv_2 : Ω'_2.update ((h_loan.step .loanShr).append vh_f) u₂ = some Ω₂ :=
        State.update_inv_of_uniqueAbsIn_priv huniq_2 hlook₂_f hupd₂_f
      have hu₂_no : u₂.containsBorrowShrRes ℓ₀ = Bool.false := by
        have h := Val.containsBorrowShrRes_false_of_lookup_not_containsBorrowShrRes_priv
          (State.lookup_of_update hupd₂_f) hno'_2
        simpa [Val.containsBorrowShrRes] using h
      have hno_2 : ¬ Ω₂.containsBorrowShrRes ℓ₀ :=
        State.not_containsBorrowShrRes_of_update_any_priv hno'_2 hinv_2 hu₂_no
      exact (hfn hno_2).of_update_loanShr_ne_priv hlook₂_f hne_r0.symm hupd₂_f
  have hne_1a : ℓ₁ ≠ ℓ_a := State.ne_of_lookup_loanShr_of_freshLoan_priv hlook_full hfreshLoan
  have hne_ra : ℓ_r ≠ ℓ_a := State.ne_of_lookup_loanShr_of_freshLoan_priv hlook_full hfresh_r
  have hne_splits_a : ∀ p ∈ pre ++ suf, p.2 ≠ ℓ_a :=
    fun p hp => State.ne_of_lookup_loanShr_of_freshLoan_priv hlook_full (hfreshSplits p (hsplit_eq ▸ hp))
  exact ⟨u_r, Ω'_3, hlook_full, hlook_3f, hupd_3f,
    reborrowSL_valStateRel_insert_split
      hlook hpart' hfreshLoan hfresh_r hne_r1
      (fun p hp => hne_r_snd p (hsplit_eq ▸ hp))
      hfreshAbs hupd'_hloan hnoLoanShr' hrew' hnoMut' hnodupInner huniqInner huniq
      (fun p hp => hfreshSplits p (hsplit_eq ▸ hp))
      (fun p hp => hneSplits p (hsplit_eq ▸ hp))
      (hsplit_eq ▸ hnodupSplits)
      hrewSplits'
      hne_1a hne_ra hne_splits_a⟩

/-- Direct-Wrap branch for `reborrowSharedLoan` when `SharedLoanStep.fresh` updates `v_keep`
    to `v'_k` at `vh_k` in `A_new` and `v` is directly wrapped at `vh_l` into `v'_l`. -/
theorem reborrowSL_post_rel_keep_wrap
    {Ω_l Ω₁ Ω₂ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ_r : Loan}
    {v v_keep v_fresh v'_k v'_l w_l : Val} {vh_l : ValHole}
    {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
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
    (hfresh_push : (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).FreshLoan ℓ_r)
    (hlook_l : v.lookup vh_l = some w_l)
    (hupd_l : v.update vh_l (.loanShr ℓ_r w_l) = some v'_l)
    (hpart' : SharedReborrowVal Ω_l v'_l v'_k v_fresh splits) :
    ∃ Ω'_l,
      Ω_l.lookup ((h_loan.step .loanShr).append vh_l) = some w_l ∧
      Ω_l.update ((h_loan.step .loanShr).append vh_l) (.loanShr ℓ_r w_l) = some Ω'_l ∧
      ValStateRel (.borrowShr ℓ_r) Ω'_l (.borrowShr ℓ_r)
        (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v'_k] }) := by
  obtain ⟨hfresh_r, _, hne_r1, hne_r_splits⟩ :=
    reborrowSL_freshLoan_back hlook hpart hupd hrew hrewSplits hfresh_push
  have hne_r_snd : ∀ p ∈ splits, ℓ_r ≠ p.2 := fun p hp => (hne_r_splits p hp).2
  obtain ⟨Ω'_l, hlook_full, hupd_full, _, hlook_hloan', hupd_eq, hnodup', huniqInner'⟩ :=
    State.update_loanShr_sub_props_priv hlook hlook_l hupd_l hfresh_r hnodupInner huniqInner
  refine ⟨Ω'_l, hlook_full, hupd_full, ?_⟩
  exact reborrowSL_valStateRel_same
    hlook_hloan'
    (hpart'.of_update_loanShr_priv hlook_full hupd_full)
    (hfreshLoan.of_update_loanShr_ne_priv hlook_full hne_r1.symm hupd_full)
    (hfreshAbs.of_update_priv hupd_full)
    ((hupd_eq _).trans hupd)
    hnoLoanShr hrew hnoMut hnodup' huniqInner'
    (huniq.of_update hupd_full)
    (fun p hp => (hfreshSplits p hp).of_update_loanShr_ne_priv hlook_full (hne_r_snd p hp).symm hupd_full)
    hneSplits hnodupSplits hrewSplits
    hne_r1.symm
    (fun p hp => (hne_r_snd p hp).symm)

/-- Sym-Wrap branch for `reborrowSharedLoan` when `SharedLoanStep.fresh` updates `v_keep`
    inside a `.sym σ τ`-coarsened subvalue of `v_fresh`. -/
theorem reborrowSL_post_rel_keep_sym_wrap
    {Ω_l Ω₁ Ω₂ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ_r : Loan}
    {v v_keep v_fresh v'_k v'_l v_f_mid w_l w_sym : Val} {vh_l vh_f_sym : ValHole}
    {σ : SymId} {τ : Ty}
    {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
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
    (hfresh_push : (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).FreshLoan ℓ_r)
    (hlook_l : v.lookup vh_l = some w_l)
    (hupd_l : v.update vh_l (.loanShr ℓ_r w_l) = some v'_l)
    (hpart_mid : SharedReborrowVal Ω_l v'_l v'_k v_f_mid splits)
    (hlook_sym : v_f_mid.lookup vh_f_sym = some w_sym)
    (hupd_sym : v_f_mid.update vh_f_sym (.sym σ τ) = some v_fresh)
    (hplain : w_sym.isPlainVal = Bool.true)
    (hfreshSym : Ω_l.FreshSym σ)
    (hsize : w_sym.sizeof = τ.sizeof)
    (hty : w_sym.ty = τ)
    (hnot_sym_mid : v_f_mid.containsSym σ = Bool.false) :
    ∃ Ω'_l,
      Ω_l.lookup ((h_loan.step .loanShr).append vh_l) = some w_l ∧
      Ω_l.update ((h_loan.step .loanShr).append vh_l) (.loanShr ℓ_r w_l) = some Ω'_l ∧
      ValStateRel (.borrowShr ℓ_r) Ω'_l (.borrowShr ℓ_r)
        (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v'_k] }) := by
  obtain ⟨hfresh_r, _, hne_r1, hne_r_splits⟩ :=
    reborrowSL_freshLoan_back hlook hpart hupd hrew hrewSplits hfresh_push
  have hne_r_snd : ∀ p ∈ splits, ℓ_r ≠ p.2 := fun p hp => (hne_r_splits p hp).2
  obtain ⟨Ω'_l, hlook_full, hupd_full, _, hlook_hloan', hupd_eq, hnodup', huniqInner'⟩ :=
    State.update_loanShr_sub_props_priv hlook hlook_l hupd_l hfresh_r hnodupInner huniqInner
  obtain ⟨Ω₁_mid, hupd₁_mid, hlook₁_mid⟩ := State.update_lookup_self hlook_hloan' (.loanShr ℓ₁ v_f_mid)
  have hstep₁_mid : Ω₁_mid.lookup (h_loan.step .loanShr) = some v_f_mid := by
    simp [State.lookup, hlook₁_mid]
  let h_sym : Hole := (h_loan.step .loanShr).append vh_f_sym
  have hlook₁_sym : Ω₁_mid.lookup h_sym = some w_sym :=
    (State.lookup_append hstep₁_mid vh_f_sym).trans hlook_sym
  have hupd₁_sym : Ω₁_mid.update h_sym (.sym σ τ) = some Ω₁ := by
    rw [State.update_append hstep₁_mid vh_f_sym hupd_sym]
    simp only [State.update, hlook₁_mid]
    rw [State.update_idem hupd₁_mid, hupd_eq]
    exact hupd
  obtain ⟨Ω₂_mid, hlook₂_sym, hupd₂_sym, hrew_mid⟩ :=
    hrew.of_unreplace_sym_priv hlook₁_sym hupd₁_sym
  obtain ⟨Ω₃_mid, hlook₃_sym, hupd₃_sym, hrewSplits_mid⟩ :=
    hrewSplits.of_unreplace_sym_priv hlook₂_sym hupd₂_sym
  have huniq_1_mid : h_sym.UniqueAbsIn Ω₁_mid :=
    ((huniq.of_update hupd_full).of_update hupd₁_mid).of_absId?_eq (by simp [h_sym])
  have hinv_1 : Ω₁.update h_sym w_sym = some Ω₁_mid :=
    State.update_inv_of_uniqueAbsIn_priv huniq_1_mid hlook₁_sym hupd₁_sym
  have hnoLoanShr_mid : ¬ Ω₁_mid.containsLoanShr ℓ₀ :=
    State.not_containsLoanShr_of_update_priv hnoLoanShr hinv_1 (Val.containsLoanShr_false_of_isPlainVal_priv hplain ℓ₀)
  have huniq_2_mid : h_sym.UniqueAbsIn Ω₂_mid := huniq_1_mid.of_rewriteBorrowShrRes_priv hrew_mid
  have hinv_2 : Ω₂.update h_sym w_sym = some Ω₂_mid :=
    State.update_inv_of_uniqueAbsIn_priv huniq_2_mid hlook₂_sym hupd₂_sym
  have hnoMut_mid : Ω₁_mid = Ω₂_mid ∨ (¬ Ω₂_mid.containsBorrowShrRes ℓ₀ → Ω₂_mid.FreshLoan ℓ₀) := by
    rcases hnoMut with rfl | hfn
    · left
      rw [hinv_1] at hinv_2; injection hinv_2 with hEq
    · right
      intro hno_mid
      have hno_2 : ¬ Ω₂.containsBorrowShrRes ℓ₀ :=
        State.not_containsBorrowShrRes_of_update_any_priv hno_mid hupd₂_sym rfl
      exact (hfn hno_2).of_update hinv_2 (Val.containsLoan_false_of_isPlainVal_priv hplain ℓ₀)
  have hval_mid :
      ValStateRel (.borrowShr ℓ_r) Ω'_l (.borrowShr ℓ_r)
        (Ω₃_mid.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v'_k] }) :=
    reborrowSL_valStateRel_same
      hlook_hloan'
      (hpart_mid.of_update_loanShr_priv hlook_full hupd_full)
      (hfreshLoan.of_update_loanShr_ne_priv hlook_full hne_r1.symm hupd_full)
      (hfreshAbs.of_update_priv hupd_full)
      hupd₁_mid hnoLoanShr_mid hrew_mid hnoMut_mid hnodup' huniqInner'
      (huniq.of_update hupd_full)
      (fun p hp => (hfreshSplits p hp).of_update_loanShr_ne_priv hlook_full (hne_r_snd p hp).symm hupd_full)
      hneSplits hnodupSplits hrewSplits_mid
      hne_r1.symm
      (fun p hp => (hne_r_snd p hp).symm)
  have hne_abs : h_sym.absId? ≠ some absId := by
    have hne_loan := Hole.absId?_ne_of_lookup_of_freshAbsId_priv hlook hfreshAbs
    simpa [h_sym] using hne_loan
  let A_k : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v'_k] }
  have hlook_push_sym : (Ω₃_mid.pushAbs A_k).lookup h_sym = some w_sym :=
    (State.lookup_pushAbs_of_absId?_ne_priv hne_abs).trans hlook₃_sym
  have hupd_push_sym : (Ω₃_mid.pushAbs A_k).update h_sym (.sym σ τ) = some (Ω₃.pushAbs A_k) := by
    rw [State.update_pushAbs_of_absId?_ne_priv hne_abs, hupd₃_sym]; rfl
  have hfreshSym_l' : Ω'_l.FreshSym σ := hfreshSym.of_update_loanShr_priv hlook_full hupd_full
  have hvk'_no_sym : v'_k.containsSym σ = Bool.false := by
    have hpart_upd := hpart_mid.of_update_loanShr_priv hlook_full hupd_full
    rw [hpart_upd.containsSym_keep_eq_priv σ]
    simpa [Val.containsSym] using Val.containsSym_false_of_lookup_freshSym_priv hlook_hloan' hfreshSym_l'
  have hfreshSym_1_mid : Ω₁_mid.FreshSym σ :=
    hfreshSym_l'.of_update_any_priv hupd₁_mid (by simpa [Val.containsSym] using hnot_sym_mid)
  have hfreshSym_3_mid : Ω₃_mid.FreshSym σ :=
    (hfreshSym_1_mid.of_rewriteBorrowShrRes_priv hrew_mid).of_rewriteBorrowShrList_priv hrewSplits_mid
  have hfreshSym_push_mid : (Ω₃_mid.pushAbs A_k).FreshSym σ :=
    hfreshSym_3_mid.pushAbs_of_false_priv
      (by simp [A_k, RegionAbs.containsSym, List.any_cons, List.any_nil, Val.containsSym, hvk'_no_sym])
  have huniq_3_mid : h_sym.UniqueAbsIn Ω₃_mid := huniq_2_mid.of_rewriteBorrowShrList_priv hrewSplits_mid
  have huniq_push_mid : h_sym.UniqueAbsIn (Ω₃_mid.pushAbs A_k) := by
    unfold Hole.UniqueAbsIn at huniq_3_mid ⊢
    cases habs : h_sym.absId? with
    | none => trivial
    | some a =>
      rw [habs] at huniq_3_mid
      have hne_a : a ≠ absId := fun e => hne_abs (habs.trans (congrArg some e))
      simp only [State.UniqueAbsAt, State.pushAbs, List.countP_append, List.countP_cons, List.countP_nil]
      have hfalse : (A_k.absId == a) = Bool.false := beq_false_of_ne hne_a.symm
      rw [hfalse]
      exact huniq_3_mid
  refine ⟨Ω'_l, hlook_full, hupd_full, ?_⟩
  exact hval_mid.toSymbolic_right_priv
    hlook_push_sym hplain hfreshSym_push_mid hupd_push_sym hsize hty huniq_push_mid

/-- Split-Fresh branch for `reborrowSharedLoan` when `SharedLoanStep.fresh` updates `v_keep`
    to `v'_k` at `vh_k` in `A_new` and `v.lookup vh_l = some (.loanShr ℓ_a w_l)` is reused on the left via a new split `(ℓ_a, ℓ_r)`. -/
theorem reborrowSL_post_rel_keep_split
    {Ω_l Ω₁ Ω₂ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ_a ℓ_r : Loan}
    {v v_keep v_fresh v'_k w_l : Val} {vh_l : ValHole}
    {splits pre suf : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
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
    (hfresh_push : (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).FreshLoan ℓ_r)
    (hlook_l : v.lookup vh_l = some (.loanShr ℓ_a w_l))
    (hsplit_eq : splits = pre ++ suf)
    (hpart' : SharedReborrowVal Ω_l v v'_k v_fresh (pre ++ (ℓ_a, ℓ_r) :: suf)) :
    Ω_l.lookup ((h_loan.step .loanShr).append vh_l) = some (.loanShr ℓ_a w_l) ∧
    ValStateRel (.borrowShr ℓ_a) Ω_l (.borrowShr ℓ_r)
      (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v'_k] }) := by
  obtain ⟨hfresh_r, _, hne_r1, hne_r_splits⟩ :=
    reborrowSL_freshLoan_back hlook hpart hupd hrew hrewSplits hfresh_push
  have hne_r_snd : ∀ p ∈ splits, ℓ_r ≠ p.2 := fun p hp => (hne_r_splits p hp).2
  have hstep : Ω_l.lookup (h_loan.step .loanShr) = some v := by simp [State.lookup, hlook]
  have hlook_full : Ω_l.lookup ((h_loan.step .loanShr).append vh_l) = some (.loanShr ℓ_a w_l) :=
    (State.lookup_append hstep vh_l).trans hlook_l
  have hne_1a : ℓ₁ ≠ ℓ_a := State.ne_of_lookup_loanShr_of_freshLoan_priv hlook_full hfreshLoan
  have hne_ra : ℓ_r ≠ ℓ_a := State.ne_of_lookup_loanShr_of_freshLoan_priv hlook_full hfresh_r
  have hne_splits_a : ∀ p ∈ pre ++ suf, p.2 ≠ ℓ_a :=
    fun p hp => State.ne_of_lookup_loanShr_of_freshLoan_priv hlook_full (hfreshSplits p (hsplit_eq ▸ hp))
  exact ⟨hlook_full,
    reborrowSL_valStateRel_insert_split
      hlook hpart' hfreshLoan hfresh_r hne_r1
      (fun p hp => hne_r_snd p (hsplit_eq ▸ hp))
      hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq
      (fun p hp => hfreshSplits p (hsplit_eq ▸ hp))
      (fun p hp => hneSplits p (hsplit_eq ▸ hp))
      (hsplit_eq ▸ hnodupSplits)
      (hsplit_eq ▸ hrewSplits)
      hne_1a hne_ra hne_splits_a⟩

end LeanDev.LLBCSharp
