import LeanDev.LLBCSharp.HoleLemmas
import LeanDev.LLBCSharp.StateWF

namespace LeanDev.LLBCSharp

/-!
# Reborrow Path & Value-Hole Helpers (M3)

Defines `Val.wrapLoansShr`, `Val.PathLift`, `Val.LoanShrChain`, and proves
`SharedReborrowVal.path_fresh`, `SharedReborrowVal.path_keep`, and related
path/place lifting lemmas for M1 and M4.
-/

/-- Wrap a value in a list of shared loans `.loanShr`. -/
def Val.wrapLoansShr : List Loan → Val → Val
  | [], u => u
  | ℓ :: ls, u => .loanShr ℓ (wrapLoansShr ls u)

@[simp]
theorem Val.wrapLoansShr_nil (u : Val) :
    Val.wrapLoansShr [] u = u := rfl

@[simp]
theorem Val.wrapLoansShr_cons (ℓ : Loan) (ls : List Loan) (u : Val) :
    Val.wrapLoansShr (ℓ :: ls) u = .loanShr ℓ (Val.wrapLoansShr ls u) := rfl

@[simp]
theorem Val.wrapLoansShr_append (ls₁ ls₂ : List Loan) (u : Val) :
    Val.wrapLoansShr (ls₁ ++ ls₂) u = Val.wrapLoansShr ls₁ (Val.wrapLoansShr ls₂ u) := by
  induction ls₁ with
  | nil => rfl
  | cons ℓ ls₁ ih => simp [ih]

@[simp]
theorem Val.sizeof_wrapLoansShr (ks : List Loan) (u : Val) :
    (Val.wrapLoansShr ks u).sizeof = u.sizeof := by
  induction ks with
  | nil => rfl
  | cons _ _ ih => simpa [Val.wrapLoansShr, Val.sizeof] using ih

@[simp]
theorem Val.canTakeImmBor_wrapLoansShr (ks : List Loan) (u : Val) :
    (Val.wrapLoansShr ks u).canTakeImmBor = u.canTakeImmBor := by
  induction ks with
  | nil => rfl
  | cons _ _ ih => simpa [Val.wrapLoansShr, Val.canTakeImmBor] using ih

/-- If `(Val.wrapLoansShr ks u).outerLoanShr?.isNone = Bool.true`, then `ks = []` and `u` is not a `.loanShr`. -/
theorem Val.outerLoanShr?_wrapLoansShr_isNone {ks : List Loan} {u : Val}
    (h : (Val.wrapLoansShr ks u).outerLoanShr?.isNone = Bool.true) :
    ks = [] ∧ ∀ ℓ w, u ≠ .loanShr ℓ w := by
  cases ks with
  | nil =>
    simp only [Val.wrapLoansShr_nil] at h
    exact ⟨rfl, Val.outerLoanShr?_isNone_iff.mp h⟩
  | cons ℓ ks' =>
    simp [Val.wrapLoansShr, Val.outerLoanShr?] at h

/-- Any subterm of a plain value is also a plain value. -/
theorem Val.isPlainVal_of_lookup {v u : Val} {vh : ValHole}
    (hv : v.isPlainVal = Bool.true) (hlook : v.lookup vh = some u) :
    u.isPlainVal = Bool.true := by
  induction vh generalizing u with
  | here =>
    simp [Val.lookup] at hlook
    subst hlook; exact hv
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have hp := ih hpair; simp [Val.isPlainVal] at hp; exact hp.1
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have hp := ih hpair; simp [Val.isPlainVal] at hp; exact hp.2
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; cases hlook
      have hp := ih hleft; simpa [Val.isPlainVal] using hp
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; cases hlook
      have hp := ih hright; simpa [Val.isPlainVal] using hp
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor; cases hlook
      have hp := ih hbor; simp [Val.isPlainVal] at hp
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan; cases hlook
      have hp := ih hloan; simp [Val.isPlainVal] at hp

/-- `sizeof` of `v_k` equals `sizeof` of `v` under `SharedReborrowVal`. -/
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

/-- `sizeof` of `v_f` equals `sizeof` of `v` under `SharedReborrowVal`. -/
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

private theorem Val.canTakeImmBor_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true) :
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
  | sym hplain _ _ _ => exact (Val.canTakeImmBor_of_isPlainVal hplain).symm
  | left _ _ ih | right _ _ ih => simpa [Val.canTakeImmBor] using ih
  | pair _ _ _ ih1 ih2 => simp [Val.canTakeImmBor, ih1, ih2]
  | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    simpa [Val.canTakeImmBor] using ih

@[simp]
theorem Hole.ValHole.prepend_here (δ : ValStep) :
    Hole.ValHole.prepend δ .here = .step .here δ := rfl

@[simp]
theorem Hole.ValHole.prepend_step (δ₀ : ValStep) (vh : ValHole) (δ : ValStep) :
    Hole.ValHole.prepend δ₀ (.step vh δ) = .step (Hole.ValHole.prepend δ₀ vh) δ := rfl

private theorem Hole.ValHole.prepend_ne_here {δ : ValStep} {vh : ValHole} :
    Hole.ValHole.prepend δ vh ≠ .here := by
  cases vh <;> intro h <;> cases h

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
      exact False.elim (Hole.ValHole.prepend_ne_here h.1.symm)
  | step vh₁' δ' ih =>
    cases vh₂ with
    | here =>
      simp [Hole.ValHole.prepend] at h
      exact False.elim (Hole.ValHole.prepend_ne_here h.1)
    | step vh₂' δ'' =>
      simp [Hole.ValHole.prepend] at h
      rcases h with ⟨hpre, rfl⟩
      rcases ih hpre with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

/-- Value-hole relation lifting a `ValHole` in `v_f` (or `v_k`) back to a `ValHole` in `v`.
Replays `fst`, `snd` (with equal `fst.sizeof`), `left`, `right`, `borrowMut`, and `loanShr` steps,
and allows extra `.loanShr` steps on the left before any non-`.here` step. -/
inductive Val.PathLift : Val → Val → ValHole → ValHole → Prop where
  | here {v v_f : Val} :
      Val.PathLift v v_f .here .here
  | dropLoanShr {ℓ : Loan} {w v_f : Val} {vh_f vh_l : ValHole} :
      vh_f ≠ .here →
      Val.PathLift w v_f vh_f vh_l →
      Val.PathLift (.loanShr ℓ w) v_f vh_f (Hole.ValHole.prepend .loanShr vh_l)
  | fst {v1 v2 v1_f v2_f : Val} {vh_f vh_l : ValHole} :
      Val.PathLift v1 v1_f vh_f vh_l →
      Val.PathLift (.pair v1 v2) (.pair v1_f v2_f)
        (Hole.ValHole.prepend .fst vh_f) (Hole.ValHole.prepend .fst vh_l)
  | snd {v1 v2 v1_f v2_f : Val} {vh_f vh_l : ValHole} :
      v1.sizeof = v1_f.sizeof →
      Val.PathLift v2 v2_f vh_f vh_l →
      Val.PathLift (.pair v1 v2) (.pair v1_f v2_f)
        (Hole.ValHole.prepend .snd vh_f) (Hole.ValHole.prepend .snd vh_l)
  | left {τ : Ty} {v v_f : Val} {vh_f vh_l : ValHole} :
      Val.PathLift v v_f vh_f vh_l →
      Val.PathLift (.left v τ) (.left v_f τ)
        (Hole.ValHole.prepend .left vh_f) (Hole.ValHole.prepend .left vh_l)
  | right {τ : Ty} {v v_f : Val} {vh_f vh_l : ValHole} :
      Val.PathLift v v_f vh_f vh_l →
      Val.PathLift (.right v τ) (.right v_f τ)
        (Hole.ValHole.prepend .right vh_f) (Hole.ValHole.prepend .right vh_l)
  | borrowMut {ℓ ℓ_f : Loan} {v v_f : Val} {vh_f vh_l : ValHole} :
      Val.PathLift v v_f vh_f vh_l →
      Val.PathLift (.borrowMut ℓ v) (.borrowMut ℓ_f v_f)
        (Hole.ValHole.prepend .borrowMut vh_f) (Hole.ValHole.prepend .borrowMut vh_l)
  | loanShr {ℓ ℓ_f : Loan} {v v_f : Val} {vh_f vh_l : ValHole} :
      Val.PathLift v v_f vh_f vh_l →
      Val.PathLift (.loanShr ℓ v) (.loanShr ℓ_f v_f)
        (Hole.ValHole.prepend .loanShr vh_f) (Hole.ValHole.prepend .loanShr vh_l)

/-- At `.here`, `Val.PathLift` has no trailing `.loanShr` steps (`vh_l = .here`). -/
theorem Val.PathLift.here_inv {v v_f : Val} {vh_l : ValHole}
    (h : Val.PathLift v v_f .here vh_l) :
    vh_l = .here := by
  generalize hvh : (ValHole.here : ValHole) = vh_f at h
  cases h with
  | here => rfl
  | dropLoanShr hne _ => exact False.elim (hne hvh.symm)
  | fst _ => exact False.elim (Hole.ValHole.prepend_ne_here hvh.symm)
  | snd _ _ => exact False.elim (Hole.ValHole.prepend_ne_here hvh.symm)
  | left _ => exact False.elim (Hole.ValHole.prepend_ne_here hvh.symm)
  | right _ => exact False.elim (Hole.ValHole.prepend_ne_here hvh.symm)
  | borrowMut _ => exact False.elim (Hole.ValHole.prepend_ne_here hvh.symm)
  | loanShr _ => exact False.elim (Hole.ValHole.prepend_ne_here hvh.symm)

/-- Reflexivity of `Val.PathLift` for any valid lookup path in `v`. -/
theorem Val.PathLift.refl {v : Val} {vh : ValHole} {u : Val}
    (hlook : v.lookup vh = some u) :
    Val.PathLift v v vh vh := by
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
inductive Val.LoanShrChain (w_l : Val) : ValHole → ValHole → Prop where
  | refl (vh : ValHole) :
      Val.LoanShrChain w_l vh vh
  | step {vh₁ vh₂ : ValHole} {ℓ : Loan} {v : Val} :
      Val.LoanShrChain w_l vh₁ vh₂ →
      w_l.lookup vh₂ = some (.loanShr ℓ v) →
      Val.LoanShrChain w_l vh₁ (vh₂.step .loanShr)

theorem Val.LoanShrChain.trans {w_l : Val} {vh₁ vh₂ vh₃ : ValHole}
    (h₁ : Val.LoanShrChain w_l vh₁ vh₂) (h₂ : Val.LoanShrChain w_l vh₂ vh₃) :
    Val.LoanShrChain w_l vh₁ vh₃ := by
  induction h₂ with
  | refl => exact h₁
  | step _ hlook ih => exact .step ih hlook

theorem Val.LoanShrChain.prepend {v_outer w_l : Val} {δ₀ : ValStep}
    (hstep : v_outer.lookup (.step .here δ₀) = some w_l)
    {vh₁ vh₂ : ValHole} (h : Val.LoanShrChain w_l vh₁ vh₂) :
    Val.LoanShrChain v_outer (Hole.ValHole.prepend δ₀ vh₁) (Hole.ValHole.prepend δ₀ vh₂) := by
  induction h with
  | refl => exact .refl (Hole.ValHole.prepend δ₀ vh₁)
  | @step vh₂ ℓ v _ hlook ih =>
    rw [Hole.ValHole.prepend_step]
    have hlook' : v_outer.lookup (Hole.ValHole.prepend δ₀ vh₂) = some (.loanShr ℓ v) := by
      rw [Val.lookup_prepend, hstep]
      exact hlook
    exact .step ih hlook'

theorem Val.LoanShrChain.resolvePlaceIn {Ω : State} {p : Place} {h₀ : Hole}
    {ℓ₀ : Loan} {w_l : Val} {vh₁ vh₂ : ValHole}
    (hlook₀ : Ω.lookup h₀ = some (.loanShr ℓ₀ w_l))
    (hchain : Val.LoanShrChain w_l vh₁ vh₂)
    (hres : ResolvePlaceIn Ω .imm p ((h₀.step .loanShr).append vh₁)) :
    ResolvePlaceIn Ω .imm p ((h₀.step .loanShr).append vh₂) := by
  have hstep₀ : Ω.lookup (h₀.step .loanShr) = some w_l := by simp [State.lookup, hlook₀]
  induction hchain with
  | refl => exact hres
  | @step vh₂ ℓ v _ hlook ih =>
    rw [Hole.append_step]
    have hlook' : Ω.lookup ((h₀.step .loanShr).append vh₂) = some (.loanShr ℓ v) := by
      rw [State.lookup_append hstep₀, hlook]
    exact ResolvePlaceIn.sharedLoan ih hlook'

/-- Step-at-the-end inversion for `Val.PathLift`:
if `Val.PathLift w_l w_r (vh.step δ) vh_l`, then `vh_l` decomposes into a lifted prefix
`vh_base` for `vh`, followed by a `Val.LoanShrChain` to `vh₀_l`, followed by `.step vh₀_l δ`,
with matching constructors at `vh₀_l` and `vh`. -/
theorem Val.PathLift.step_inv {w_l w_r : Val} {vh : ValHole} {δ : ValStep} {vh_l : ValHole}
    (hpl : Val.PathLift w_l w_r (vh.step δ) vh_l) :
    ∃ vh_base vh₀_l,
      Val.PathLift w_l w_r vh vh_base ∧
      Val.LoanShrChain w_l vh_base vh₀_l ∧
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
      have hch1 : Val.LoanShrChain (.loanShr ℓ w) .here (.step .here .loanShr) :=
        .step (.refl .here) rfl
      have hch2 : Val.LoanShrChain (.loanShr ℓ w) (.step .here .loanShr)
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
        .dropLoanShr (Hole.ValHole.prepend_ne_here) hpl_b,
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
    · rw [← Hole.ValHole.prepend_here] at hvh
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
    · rw [← Hole.ValHole.prepend_step] at hvh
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
    · rw [← Hole.ValHole.prepend_here] at hvh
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
    · rw [← Hole.ValHole.prepend_step] at hvh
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
    · rw [← Hole.ValHole.prepend_here] at hvh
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
    · rw [← Hole.ValHole.prepend_step] at hvh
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
    · rw [← Hole.ValHole.prepend_here] at hvh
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
    · rw [← Hole.ValHole.prepend_step] at hvh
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
    · rw [← Hole.ValHole.prepend_here] at hvh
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
    · rw [← Hole.ValHole.prepend_step] at hvh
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
    · rw [← Hole.ValHole.prepend_here] at hvh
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
    · rw [← Hole.ValHole.prepend_step] at hvh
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

/-- Core path-lifting theorem for the fresh value `v_f` of `SharedReborrowVal`. -/
theorem SharedReborrowVal.path_fresh_core {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)}
    (hreb : SharedReborrowVal Ω v v_k v_f splits)
    {vh_f : ValHole} {u_f : Val} (hlook_f : v_f.lookup vh_f = some u_f) :
    ∃ vh_l ks u_l u_k vh_k splits_u,
      Val.PathLift v v_f vh_f vh_l ∧
      (vh_f = .here → vh_l = .here ∧ vh_k = .here) ∧
      v.lookup vh_l = some (Val.wrapLoansShr ks u_l) ∧
      v_k.lookup vh_k = some (Val.wrapLoansShr ks u_k) ∧
      SharedReborrowVal Ω u_l u_k u_f splits_u ∧
      splits_u.Sublist splits ∧
      ((∃ ℓ w, u_l = .loanShr ℓ w) ↔ (∃ ℓ' w', u_f = .loanShr ℓ' w')) ∧
      (v.noStackedLoanShr = Bool.true →
        ks = [] ∨ ∃ ℓ_a, ks = [ℓ_a] ∧ ∀ ℓ w, u_l ≠ .loanShr ℓ w) ∧
      (∀ ℓ_r w_f, u_f = .loanShr ℓ_r w_f →
        (v.noStackedLoanShr = Bool.true → ks = []) ∧
        ∃ ℓ_l w_l,
          u_l = .loanShr ℓ_l w_l ∧
          ℓ_l ∈ v.allLoansShr ∧
          ((ℓ_l = ℓ_r ∧ ℓ_r ∈ v.allLoansShr) ∨ (ℓ_l, ℓ_r) ∈ splits)) := by
  induction hreb generalizing vh_f u_f with
  | lit l =>
    have hvh := Val.lookup_eq_of_isAtomic (Val.isAtomic_lit l) hlook_f
    rcases hvh with ⟨rfl, rfl⟩
    refine ⟨.here, [], .lit l, .lit l, .here, [], .here, fun _ => ⟨rfl, rfl⟩,
      rfl, rfl, .lit l, .slnil, by simp, fun _ => Or.inl rfl, ?_⟩
    intro ℓ_r w_f h; cases h
  | borrowShr ℓ =>
    have hvh := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ) hlook_f
    rcases hvh with ⟨rfl, rfl⟩
    refine ⟨.here, [], .borrowShr ℓ, .borrowShr ℓ, .here, [], .here, fun _ => ⟨rfl, rfl⟩,
      rfl, rfl, .borrowShr ℓ, .slnil, by simp, fun _ => Or.inl rfl, ?_⟩
    intro ℓ_r w_f h; cases h
  | @sym v1 σ τ hplain hfresh hsize hty =>
    have hvh := Val.lookup_eq_of_isAtomic (Val.isAtomic_sym σ τ) hlook_f
    rcases hvh with ⟨rfl, rfl⟩
    have hnot : ∀ ℓ w, v1 ≠ .loanShr ℓ w :=
      Val.outerLoanShr?_isNone_iff.mp (Val.outerLoanShr?_isNone_of_isPlainVal hplain)
    refine ⟨.here, [], v1, v1, .here, [], .here, fun _ => ⟨rfl, rfl⟩,
      rfl, rfl, .sym hplain hfresh hsize hty, .slnil, ?_, fun _ => Or.inl rfl, ?_⟩
    · simp [hnot]
    · intro ℓ_r w_f h; cases h
  | @left v1 v1_k v1_f τ splits hinner ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · simp [Val.lookup] at hlook_f
      subst hlook_f
      refine ⟨.here, [], .left v1 τ, .left v1_k τ, .here, splits, .here, fun _ => ⟨rfl, rfl⟩,
        rfl, rfl, .left τ hinner, List.Sublist.refl _, by simp, fun _ => Or.inl rfl, ?_⟩
      intro ℓ_r w_f h; cases h
    · rw [Val.lookup_prepend] at hlook_f
      cases δ₀ <;> simp [Val.lookup] at hlook_f
      obtain ⟨vh_l, ks, u_l, u_k, vh_k, splits_u, hpl, _, hl_v, hl_k, hreb_u, hsub, hiff, hns_ks, hloan⟩ :=
        ih hlook_f
      refine ⟨Hole.ValHole.prepend .left vh_l, ks, u_l, u_k, Hole.ValHole.prepend .left vh_k, splits_u,
        .left hpl, fun h => False.elim (Hole.ValHole.prepend_ne_here h),
        ?_, ?_, hreb_u, hsub, hiff, fun hns => hns_ks hns, ?_⟩
      · rw [Val.lookup_prepend]; simp [Val.lookup, hl_v]
      · rw [Val.lookup_prepend]; simp [Val.lookup, hl_k]
      · intro ℓ_r w_f hu_f
        exact hloan ℓ_r w_f hu_f
  | @right v1 v1_k v1_f τ splits hinner ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · simp [Val.lookup] at hlook_f
      subst hlook_f
      refine ⟨.here, [], .right v1 τ, .right v1_k τ, .here, splits, .here, fun _ => ⟨rfl, rfl⟩,
        rfl, rfl, .right τ hinner, List.Sublist.refl _, by simp, fun _ => Or.inl rfl, ?_⟩
      intro ℓ_r w_f h; cases h
    · rw [Val.lookup_prepend] at hlook_f
      cases δ₀ <;> simp [Val.lookup] at hlook_f
      obtain ⟨vh_l, ks, u_l, u_k, vh_k, splits_u, hpl, _, hl_v, hl_k, hreb_u, hsub, hiff, hns_ks, hloan⟩ :=
        ih hlook_f
      refine ⟨Hole.ValHole.prepend .right vh_l, ks, u_l, u_k, Hole.ValHole.prepend .right vh_k, splits_u,
        .right hpl, fun h => False.elim (Hole.ValHole.prepend_ne_here h),
        ?_, ?_, hreb_u, hsub, hiff, fun hns => hns_ks hns, ?_⟩
      · rw [Val.lookup_prepend]; simp [Val.lookup, hl_v]
      · rw [Val.lookup_prepend]; simp [Val.lookup, hl_k]
      · intro ℓ_r w_f hu_f
        exact hloan ℓ_r w_f hu_f
  | @pair a a_k a_f b b_k b_f splits_a splits_b ha hb hdisj iha ihb =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · simp [Val.lookup] at hlook_f
      subst hlook_f
      refine ⟨.here, [], .pair a b, .pair a_k b_k, .here, splits_a ++ splits_b, .here,
        fun _ => ⟨rfl, rfl⟩, rfl, rfl, .pair ha hb hdisj, List.Sublist.refl _, by simp,
        fun _ => Or.inl rfl, ?_⟩
      intro ℓ_r w_f h; cases h
    · rw [Val.lookup_prepend] at hlook_f
      cases δ₀ <;> simp [Val.lookup] at hlook_f
      · obtain ⟨vh_l, ks, u_l, u_k, vh_k, splits_u, hpl, _, hl_v, hl_k, hreb_u, hsub, hiff, hns_ks, hloan⟩ :=
          iha hlook_f
        refine ⟨Hole.ValHole.prepend .fst vh_l, ks, u_l, u_k, Hole.ValHole.prepend .fst vh_k, splits_u,
          .fst hpl, fun h => False.elim (Hole.ValHole.prepend_ne_here h),
          ?_, ?_, hreb_u, hsub.trans (List.sublist_append_left splits_a splits_b), hiff,
          fun hns => hns_ks (by simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns; exact hns.1), ?_⟩
        · rw [Val.lookup_prepend]; simp [Val.lookup, hl_v]
        · rw [Val.lookup_prepend]; simp [Val.lookup, hl_k]
        · intro ℓ_r w_f hu_f
          obtain ⟨hks_nil, ℓ_l, w_l, hu_l, hmem1, hsp⟩ := hloan ℓ_r w_f hu_f
          refine ⟨fun hns => hks_nil (by simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns; exact hns.1),
            ℓ_l, w_l, hu_l, by simp [Val.allLoansShr, hmem1], ?_⟩
          rcases hsp with ⟨rfl, hmem_r⟩ | hsp
          · exact Or.inl ⟨rfl, by simp [Val.allLoansShr, hmem_r]⟩
          · exact Or.inr (List.mem_append_left splits_b hsp)
      · obtain ⟨vh_l, ks, u_l, u_k, vh_k, splits_u, hpl, _, hl_v, hl_k, hreb_u, hsub, hiff, hns_ks, hloan⟩ :=
          ihb hlook_f
        refine ⟨Hole.ValHole.prepend .snd vh_l, ks, u_l, u_k, Hole.ValHole.prepend .snd vh_k, splits_u,
          .snd ha.sizeof_fresh.symm hpl, fun h => False.elim (Hole.ValHole.prepend_ne_here h),
          ?_, ?_, hreb_u, hsub.trans (List.sublist_append_right splits_a splits_b), hiff,
          fun hns => hns_ks (by simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns; exact hns.2), ?_⟩
        · rw [Val.lookup_prepend]; simp [Val.lookup, hl_v]
        · rw [Val.lookup_prepend]; simp [Val.lookup, hl_k]
        · intro ℓ_r w_f hu_f
          obtain ⟨hks_nil, ℓ_l, w_l, hu_l, hmem2, hsp⟩ := hloan ℓ_r w_f hu_f
          refine ⟨fun hns => hks_nil (by simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns; exact hns.2),
            ℓ_l, w_l, hu_l, by simp [Val.allLoansShr, hmem2], ?_⟩
          rcases hsp with ⟨rfl, hmem_r⟩ | hsp
          · exact Or.inl ⟨rfl, by simp [Val.allLoansShr, hmem_r]⟩
          · exact Or.inr (List.mem_append_right splits_a hsp)
  | @loanShr_keep ℓ v1 v1_k v1_f splits hinner ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · obtain ⟨vh_l, ks, u_l, u_k, vh_k, splits_u, hpl, hhere, hl_v, hl_k, hreb_u, hsub, hiff, _, hloan⟩ :=
        ih hlook_f
      rcases hhere rfl with ⟨rfl, rfl⟩
      simp only [Val.lookup, Option.some.injEq] at hl_v hl_k
      refine ⟨.here, ℓ :: ks, u_l, u_k, .here, splits_u, .here, fun _ => ⟨rfl, rfl⟩,
        ?_, ?_, hreb_u, hsub, hiff, ?_, ?_⟩
      · simp [Val.lookup, Val.wrapLoansShr, hl_v]
      · simp [Val.lookup, Val.wrapLoansShr, hl_k]
      · intro hns
        simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns
        rw [hl_v] at hns
        obtain ⟨rfl, hnot⟩ := Val.outerLoanShr?_wrapLoansShr_isNone hns.1
        exact Or.inr ⟨ℓ, rfl, hnot⟩
      · intro ℓ_r w_f hu_f
        obtain ⟨_, ℓ_l, w_l, hu_l, hmem1, hsp⟩ := hloan ℓ_r w_f hu_f
        refine ⟨?_, ℓ_l, w_l, hu_l, by simp [Val.allLoansShr, hmem1], ?_⟩
        · intro hns
          simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns
          rw [hl_v] at hns
          obtain ⟨_, hnot⟩ := Val.outerLoanShr?_wrapLoansShr_isNone hns.1
          exact False.elim (hnot ℓ_l w_l hu_l)
        · rcases hsp with ⟨rfl, hmem_r⟩ | hsp
          · exact Or.inl ⟨rfl, by simp [Val.allLoansShr, hmem_r]⟩
          · exact Or.inr hsp
    · obtain ⟨vh_l, ks, u_l, u_k, vh_k, splits_u, hpl, _, hl_v, hl_k, hreb_u, hsub, hiff, hns_ks, hloan⟩ :=
        ih hlook_f
      refine ⟨Hole.ValHole.prepend .loanShr vh_l, ks, u_l, u_k, Hole.ValHole.prepend .loanShr vh_k, splits_u,
        .dropLoanShr (Hole.ValHole.prepend_ne_here) hpl,
        fun h => False.elim (Hole.ValHole.prepend_ne_here h),
        ?_, ?_, hreb_u, hsub, hiff,
        fun hns => hns_ks (by simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns; exact hns.2), ?_⟩
      · rw [Val.lookup_prepend]; simp [Val.lookup, hl_v]
      · rw [Val.lookup_prepend]; simp [Val.lookup, hl_k]
      · intro ℓ_r w_f hu_f
        obtain ⟨hks_nil, ℓ_l, w_l, hu_l, hmem1, hsp⟩ := hloan ℓ_r w_f hu_f
        refine ⟨fun hns => hks_nil (by simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns; exact hns.2),
          ℓ_l, w_l, hu_l, by simp [Val.allLoansShr, hmem1], ?_⟩
        rcases hsp with ⟨rfl, hmem_r⟩ | hsp
        · exact Or.inl ⟨rfl, by simp [Val.allLoansShr, hmem_r]⟩
        · exact Or.inr hsp
  | @loanShr_fresh ℓ v1 v1_k v1_f splits hinner ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · simp [Val.lookup] at hlook_f
      subst hlook_f
      refine ⟨.here, [], .loanShr ℓ v1, v1_k, .here, splits, .here, fun _ => ⟨rfl, rfl⟩,
        rfl, rfl, .loanShr_fresh hinner, List.Sublist.refl _,
        ⟨fun _ => ⟨ℓ, v1_f, rfl⟩, fun _ => ⟨ℓ, v1, rfl⟩⟩, fun _ => Or.inl rfl, ?_⟩
      intro ℓ_r w_f hu_f
      cases hu_f
      exact ⟨fun _ => rfl, ℓ, v1, rfl, by simp [Val.allLoansShr], Or.inl ⟨rfl, by simp [Val.allLoansShr]⟩⟩
    · rw [Val.lookup_prepend] at hlook_f
      cases δ₀ <;> simp [Val.lookup] at hlook_f
      obtain ⟨vh_l, ks, u_l, u_k, vh_k, splits_u, hpl, _, hl_v, hl_k, hreb_u, hsub, hiff, hns_ks, hloan⟩ :=
        ih hlook_f
      refine ⟨Hole.ValHole.prepend .loanShr vh_l, ks, u_l, u_k, vh_k, splits_u,
        .loanShr hpl, fun h => False.elim (Hole.ValHole.prepend_ne_here h),
        ?_, hl_k, hreb_u, hsub, hiff,
        fun hns => hns_ks (by simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns; exact hns.2), ?_⟩
      · rw [Val.lookup_prepend]; simp [Val.lookup, hl_v]
      · intro ℓ_r w_f hu_f
        obtain ⟨hks_nil, ℓ_l, w_l, hu_l, hmem1, hsp⟩ := hloan ℓ_r w_f hu_f
        refine ⟨fun hns => hks_nil (by simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns; exact hns.2),
          ℓ_l, w_l, hu_l, by simp [Val.allLoansShr, hmem1], ?_⟩
        rcases hsp with ⟨rfl, hmem_r⟩ | hsp
        · exact Or.inl ⟨rfl, by simp [Val.allLoansShr, hmem_r]⟩
        · exact Or.inr hsp
  | @loanShr_split_keep ℓ_a ℓ_r v1 v1_k v1_f splits hinner ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · simp [Val.lookup] at hlook_f
      subst hlook_f
      refine ⟨.here, [], .loanShr ℓ_a v1, .loanShr ℓ_a v1_k, .here, (ℓ_a, ℓ_r) :: splits, .here,
        fun _ => ⟨rfl, rfl⟩, rfl, rfl, .loanShr_split_keep hinner, List.Sublist.refl _,
        ⟨fun _ => ⟨ℓ_r, v1_f, rfl⟩, fun _ => ⟨ℓ_a, v1, rfl⟩⟩, fun _ => Or.inl rfl, ?_⟩
      intro ℓ_r' w_f hu_f
      cases hu_f
      exact ⟨fun _ => rfl, ℓ_a, v1, rfl, by simp [Val.allLoansShr], Or.inr (List.Mem.head _)⟩
    · rw [Val.lookup_prepend] at hlook_f
      cases δ₀ <;> simp [Val.lookup] at hlook_f
      obtain ⟨vh_l, ks, u_l, u_k, vh_k, splits_u, hpl, _, hl_v, hl_k, hreb_u, hsub, hiff, hns_ks, hloan⟩ :=
        ih hlook_f
      refine ⟨Hole.ValHole.prepend .loanShr vh_l, ks, u_l, u_k, Hole.ValHole.prepend .loanShr vh_k, splits_u,
        .loanShr hpl, fun h => False.elim (Hole.ValHole.prepend_ne_here h),
        ?_, ?_, hreb_u, List.Sublist.cons _ hsub, hiff,
        fun hns => hns_ks (by simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns; exact hns.2), ?_⟩
      · rw [Val.lookup_prepend]; simp [Val.lookup, hl_v]
      · rw [Val.lookup_prepend]; simp [Val.lookup, hl_k]
      · intro ℓ_r' w_f hu_f
        obtain ⟨hks_nil, ℓ_l, w_l, hu_l, hmem1, hsp⟩ := hloan ℓ_r' w_f hu_f
        refine ⟨fun hns => hks_nil (by simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns; exact hns.2),
          ℓ_l, w_l, hu_l, by simp [Val.allLoansShr, hmem1], ?_⟩
        rcases hsp with ⟨rfl, hmem_r⟩ | hsp
        · exact Or.inl ⟨rfl, by simp [Val.allLoansShr, hmem_r]⟩
        · exact Or.inr (List.Mem.tail _ hsp)
  | @loanShr_split_fresh ℓ_a ℓ_r v1 v1_k v1_f splits hinner ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · simp [Val.lookup] at hlook_f
      subst hlook_f
      refine ⟨.here, [], .loanShr ℓ_a v1, .loanShr ℓ_r v1_k, .here, (ℓ_a, ℓ_r) :: splits, .here,
        fun _ => ⟨rfl, rfl⟩, rfl, rfl, .loanShr_split_fresh hinner, List.Sublist.refl _,
        ⟨fun _ => ⟨ℓ_a, v1_f, rfl⟩, fun _ => ⟨ℓ_a, v1, rfl⟩⟩, fun _ => Or.inl rfl, ?_⟩
      intro ℓ_r' w_f hu_f
      cases hu_f
      exact ⟨fun _ => rfl, ℓ_a, v1, rfl, by simp [Val.allLoansShr], Or.inl ⟨rfl, by simp [Val.allLoansShr]⟩⟩
    · rw [Val.lookup_prepend] at hlook_f
      cases δ₀ <;> simp [Val.lookup] at hlook_f
      obtain ⟨vh_l, ks, u_l, u_k, vh_k, splits_u, hpl, _, hl_v, hl_k, hreb_u, hsub, hiff, hns_ks, hloan⟩ :=
        ih hlook_f
      refine ⟨Hole.ValHole.prepend .loanShr vh_l, ks, u_l, u_k, Hole.ValHole.prepend .loanShr vh_k, splits_u,
        .loanShr hpl, fun h => False.elim (Hole.ValHole.prepend_ne_here h),
        ?_, ?_, hreb_u, List.Sublist.cons _ hsub, hiff,
        fun hns => hns_ks (by simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns; exact hns.2), ?_⟩
      · rw [Val.lookup_prepend]; simp [Val.lookup, hl_v]
      · rw [Val.lookup_prepend]; simp [Val.lookup, hl_k]
      · intro ℓ_r' w_f hu_f
        obtain ⟨hks_nil, ℓ_l, w_l, hu_l, hmem1, hsp⟩ := hloan ℓ_r' w_f hu_f
        refine ⟨fun hns => hks_nil (by simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns; exact hns.2),
          ℓ_l, w_l, hu_l, by simp [Val.allLoansShr, hmem1], ?_⟩
        rcases hsp with ⟨rfl, hmem_r⟩ | hsp
        · exact Or.inl ⟨rfl, by simp [Val.allLoansShr, hmem_r]⟩
        · exact Or.inr (List.Mem.tail _ hsp)

/-- Full specification of `SharedReborrowVal.path_fresh` matching M3 (§4.2). -/
theorem SharedReborrowVal.path_fresh {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)}
    (hreb : SharedReborrowVal Ω v v_k v_f splits)
    {vh_f : ValHole} {u_f : Val} (hlook_f : v_f.lookup vh_f = some u_f) :
    ∃ vh_l ks u_l u_k vh_k splits_u,
      Val.PathLift v v_f vh_f vh_l ∧
      v.lookup vh_l = some (Val.wrapLoansShr ks u_l) ∧
      v_k.lookup vh_k = some (Val.wrapLoansShr ks u_k) ∧
      SharedReborrowVal Ω u_l u_k u_f splits_u ∧
      splits_u.Sublist splits ∧
      ((∃ ℓ w, u_l = .loanShr ℓ w) ↔ (∃ ℓ' w', u_f = .loanShr ℓ' w')) ∧
      (v.noStackedLoanShr = Bool.true →
        ks = [] ∨ ∃ ℓ_a, ks = [ℓ_a] ∧ ∀ ℓ w, u_l ≠ .loanShr ℓ w) ∧
      (∀ ℓ_r w_f, u_f = .loanShr ℓ_r w_f →
        (v.noStackedLoanShr = Bool.true → ks = []) ∧
        ∃ ℓ_l w_l,
          u_l = .loanShr ℓ_l w_l ∧
          ℓ_l ∈ v.allLoansShr ∧
          ((ℓ_l = ℓ_r ∧ ℓ_r ∈ v.allLoansShr) ∨ (ℓ_l, ℓ_r) ∈ splits) ∧
          ((∀ p ∈ splits, p.2 ∉ v.allLoansShr) →
            (ℓ_l = ℓ_r ∧ (∀ p ∈ splits, ℓ_r ≠ p.2)) ∨ (ℓ_l, ℓ_r) ∈ splits)) := by
  obtain ⟨vh_l, ks, u_l, u_k, vh_k, splits_u, hpl, _, hl_v, hl_k, hreb_u, hsub, hiff, hns_ks, hloan⟩ :=
    hreb.path_fresh_core hlook_f
  refine ⟨vh_l, ks, u_l, u_k, vh_k, splits_u, hpl, hl_v, hl_k, hreb_u, hsub, hiff, hns_ks, ?_⟩
  intro ℓ_r w_f hu_f
  obtain ⟨hks_nil, ℓ_l, w_l, hu_l, hmem, hsp⟩ := hloan ℓ_r w_f hu_f
  refine ⟨hks_nil, ℓ_l, w_l, hu_l, hmem, hsp, ?_⟩
  intro hfresh
  rcases hsp with ⟨rfl, hmem_r⟩ | hsp
  · refine Or.inl ⟨rfl, ?_⟩
    intro p hp hEq
    subst hEq
    exact hfresh p hp hmem_r
  · exact Or.inr hsp

/-- Core path-lifting theorem for the kept value `v_k` of `SharedReborrowVal`. -/
theorem SharedReborrowVal.path_keep_core {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)}
    (hreb : SharedReborrowVal Ω v v_k v_f splits)
    {vh_k : ValHole} {u_k : Val} (hlook_k : v_k.lookup vh_k = some u_k) :
    ∃ vh_l fs u_l,
      Val.PathLift v v_k vh_k vh_l ∧
      (vh_k = .here → vh_l = .here) ∧
      v.lookup vh_l = some (Val.wrapLoansShr fs u_l) ∧
      ((∃ u_f vh_f splits_u,
          (vh_k = .here → vh_f = .here) ∧
          v_f.lookup vh_f = some (Val.wrapLoansShr fs u_f) ∧
          SharedReborrowVal Ω u_l u_k u_f splits_u ∧
          splits_u.Sublist splits) ∨
       (vh_k ≠ .here ∧ fs = [] ∧ u_l = u_k ∧ u_l.isPlainVal = Bool.true)) ∧
      ((∃ ℓ w, u_l = .loanShr ℓ w) ↔ (∃ ℓ' w', u_k = .loanShr ℓ' w')) ∧
      (v.noStackedLoanShr = Bool.true →
        fs = [] ∨ ∃ ℓ_a, fs = [ℓ_a] ∧ ∀ ℓ w, u_l ≠ .loanShr ℓ w) ∧
      (∀ ℓ_r w_k, u_k = .loanShr ℓ_r w_k →
        (v.noStackedLoanShr = Bool.true → fs = []) ∧
        ∃ ℓ_l w_l,
          u_l = .loanShr ℓ_l w_l ∧
          ℓ_l ∈ v.allLoansShr ∧
          ((ℓ_l = ℓ_r ∧ ℓ_r ∈ v.allLoansShr) ∨ (ℓ_l, ℓ_r) ∈ splits)) := by
  induction hreb generalizing vh_k u_k with
  | lit l =>
    have hvh := Val.lookup_eq_of_isAtomic (Val.isAtomic_lit l) hlook_k
    rcases hvh with ⟨rfl, rfl⟩
    refine ⟨.here, [], .lit l, .here, fun _ => rfl, rfl,
      Or.inl ⟨.lit l, .here, [], fun _ => rfl, rfl, .lit l, .slnil⟩,
      by simp, fun _ => Or.inl rfl, ?_⟩
    intro ℓ_r w_k h; cases h
  | borrowShr ℓ =>
    have hvh := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ) hlook_k
    rcases hvh with ⟨rfl, rfl⟩
    refine ⟨.here, [], .borrowShr ℓ, .here, fun _ => rfl, rfl,
      Or.inl ⟨.borrowShr ℓ, .here, [], fun _ => rfl, rfl, .borrowShr ℓ, .slnil⟩,
      by simp, fun _ => Or.inl rfl, ?_⟩
    intro ℓ_r w_k h; cases h
  | @sym v1 σ τ hplain hfresh hsize hty =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh_k', rfl⟩
    · simp [Val.lookup] at hlook_k
      subst hlook_k
      refine ⟨.here, [], v1, .here, fun _ => rfl, rfl,
        Or.inl ⟨.sym σ τ, .here, [], fun _ => rfl, rfl, .sym hplain hfresh hsize hty, .slnil⟩,
        Iff.rfl, fun _ => Or.inl rfl, ?_⟩
      intro ℓ_r w_k h
      have hnot := Val.outerLoanShr?_isNone_iff.mp (Val.outerLoanShr?_isNone_of_isPlainVal hplain)
      exact False.elim (hnot ℓ_r w_k h)
    · have hu_plain : u_k.isPlainVal = Bool.true := Val.isPlainVal_of_lookup hplain hlook_k
      have hnot : ∀ ℓ w, u_k ≠ .loanShr ℓ w :=
        Val.outerLoanShr?_isNone_iff.mp (Val.outerLoanShr?_isNone_of_isPlainVal hu_plain)
      refine ⟨Hole.ValHole.prepend δ₀ vh_k', [], u_k, Val.PathLift.refl hlook_k,
        fun h => False.elim (Hole.ValHole.prepend_ne_here h), hlook_k,
        Or.inr ⟨Hole.ValHole.prepend_ne_here, rfl, rfl, hu_plain⟩,
        Iff.rfl, fun _ => Or.inl rfl, ?_⟩
      intro ℓ_r w_k h
      exact False.elim (hnot ℓ_r w_k h)
  | @left v1 v1_k v1_f τ splits hinner ih =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh_k', rfl⟩
    · simp [Val.lookup] at hlook_k
      subst hlook_k
      refine ⟨.here, [], .left v1 τ, .here, fun _ => rfl, rfl,
        Or.inl ⟨.left v1_f τ, .here, splits, fun _ => rfl, rfl, .left τ hinner, List.Sublist.refl _⟩,
        by simp, fun _ => Or.inl rfl, ?_⟩
      intro ℓ_r w_k h; cases h
    · rw [Val.lookup_prepend] at hlook_k
      cases δ₀ <;> simp [Val.lookup] at hlook_k
      obtain ⟨vh_l, fs, u_l, hpl, _, hl_v, hrel_f, hiff, hns_fs, hloan⟩ := ih hlook_k
      refine ⟨Hole.ValHole.prepend .left vh_l, fs, u_l, .left hpl,
        fun h => False.elim (Hole.ValHole.prepend_ne_here h), ?_, ?_, hiff,
        fun hns => hns_fs hns, hloan⟩
      · rw [Val.lookup_prepend]; simp [Val.lookup, hl_v]
      · rcases hrel_f with ⟨u_f, vh_f, splits_u, _, hl_f, hreb_u, hsub⟩ | ⟨_, hfs, hu_eq, hpl_u⟩
        · refine Or.inl ⟨u_f, Hole.ValHole.prepend .left vh_f, splits_u,
            fun h => False.elim (Hole.ValHole.prepend_ne_here h), ?_, hreb_u, hsub⟩
          rw [Val.lookup_prepend]; simp [Val.lookup, hl_f]
        · exact Or.inr ⟨Hole.ValHole.prepend_ne_here, hfs, hu_eq, hpl_u⟩
  | @right v1 v1_k v1_f τ splits hinner ih =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh_k', rfl⟩
    · simp [Val.lookup] at hlook_k
      subst hlook_k
      refine ⟨.here, [], .right v1 τ, .here, fun _ => rfl, rfl,
        Or.inl ⟨.right v1_f τ, .here, splits, fun _ => rfl, rfl, .right τ hinner, List.Sublist.refl _⟩,
        by simp, fun _ => Or.inl rfl, ?_⟩
      intro ℓ_r w_k h; cases h
    · rw [Val.lookup_prepend] at hlook_k
      cases δ₀ <;> simp [Val.lookup] at hlook_k
      obtain ⟨vh_l, fs, u_l, hpl, _, hl_v, hrel_f, hiff, hns_fs, hloan⟩ := ih hlook_k
      refine ⟨Hole.ValHole.prepend .right vh_l, fs, u_l, .right hpl,
        fun h => False.elim (Hole.ValHole.prepend_ne_here h), ?_, ?_, hiff,
        fun hns => hns_fs hns, hloan⟩
      · rw [Val.lookup_prepend]; simp [Val.lookup, hl_v]
      · rcases hrel_f with ⟨u_f, vh_f, splits_u, _, hl_f, hreb_u, hsub⟩ | ⟨_, hfs, hu_eq, hpl_u⟩
        · refine Or.inl ⟨u_f, Hole.ValHole.prepend .right vh_f, splits_u,
            fun h => False.elim (Hole.ValHole.prepend_ne_here h), ?_, hreb_u, hsub⟩
          rw [Val.lookup_prepend]; simp [Val.lookup, hl_f]
        · exact Or.inr ⟨Hole.ValHole.prepend_ne_here, hfs, hu_eq, hpl_u⟩
  | @pair a a_k a_f b b_k b_f splits_a splits_b ha hb hdisj iha ihb =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh_k', rfl⟩
    · simp [Val.lookup] at hlook_k
      subst hlook_k
      refine ⟨.here, [], .pair a b, .here, fun _ => rfl, rfl,
        Or.inl ⟨.pair a_f b_f, .here, splits_a ++ splits_b, fun _ => rfl, rfl,
          .pair ha hb hdisj, List.Sublist.refl _⟩,
        by simp, fun _ => Or.inl rfl, ?_⟩
      intro ℓ_r w_k h; cases h
    · rw [Val.lookup_prepend] at hlook_k
      cases δ₀ <;> simp [Val.lookup] at hlook_k
      · obtain ⟨vh_l, fs, u_l, hpl, _, hl_v, hrel_f, hiff, hns_fs, hloan⟩ := iha hlook_k
        refine ⟨Hole.ValHole.prepend .fst vh_l, fs, u_l, .fst hpl,
          fun h => False.elim (Hole.ValHole.prepend_ne_here h), ?_, ?_, hiff,
          fun hns => hns_fs (by simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns; exact hns.1), ?_⟩
        · rw [Val.lookup_prepend]; simp [Val.lookup, hl_v]
        · rcases hrel_f with ⟨u_f, vh_f, splits_u, _, hl_f, hreb_u, hsub⟩ | ⟨_, hfs, hu_eq, hpl_u⟩
          · refine Or.inl ⟨u_f, Hole.ValHole.prepend .fst vh_f, splits_u,
              fun h => False.elim (Hole.ValHole.prepend_ne_here h), ?_, hreb_u,
              hsub.trans (List.sublist_append_left splits_a splits_b)⟩
            rw [Val.lookup_prepend]; simp [Val.lookup, hl_f]
          · exact Or.inr ⟨Hole.ValHole.prepend_ne_here, hfs, hu_eq, hpl_u⟩
        · intro ℓ_r w_k hu_k
          obtain ⟨hfs_nil, ℓ_l, w_l, hu_l, hmem1, hsp⟩ := hloan ℓ_r w_k hu_k
          refine ⟨fun hns => hfs_nil (by simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns; exact hns.1),
            ℓ_l, w_l, hu_l, by simp [Val.allLoansShr, hmem1], ?_⟩
          rcases hsp with ⟨rfl, hmem_r⟩ | hsp
          · exact Or.inl ⟨rfl, by simp [Val.allLoansShr, hmem_r]⟩
          · exact Or.inr (List.mem_append_left splits_b hsp)
      · obtain ⟨vh_l, fs, u_l, hpl, _, hl_v, hrel_f, hiff, hns_fs, hloan⟩ := ihb hlook_k
        refine ⟨Hole.ValHole.prepend .snd vh_l, fs, u_l, .snd ha.sizeof_keep.symm hpl,
          fun h => False.elim (Hole.ValHole.prepend_ne_here h), ?_, ?_, hiff,
          fun hns => hns_fs (by simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns; exact hns.2), ?_⟩
        · rw [Val.lookup_prepend]; simp [Val.lookup, hl_v]
        · rcases hrel_f with ⟨u_f, vh_f, splits_u, _, hl_f, hreb_u, hsub⟩ | ⟨_, hfs, hu_eq, hpl_u⟩
          · refine Or.inl ⟨u_f, Hole.ValHole.prepend .snd vh_f, splits_u,
              fun h => False.elim (Hole.ValHole.prepend_ne_here h), ?_, hreb_u,
              hsub.trans (List.sublist_append_right splits_a splits_b)⟩
            rw [Val.lookup_prepend]; simp [Val.lookup, hl_f]
          · exact Or.inr ⟨Hole.ValHole.prepend_ne_here, hfs, hu_eq, hpl_u⟩
        · intro ℓ_r w_k hu_k
          obtain ⟨hfs_nil, ℓ_l, w_l, hu_l, hmem2, hsp⟩ := hloan ℓ_r w_k hu_k
          refine ⟨fun hns => hfs_nil (by simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns; exact hns.2),
            ℓ_l, w_l, hu_l, by simp [Val.allLoansShr, hmem2], ?_⟩
          rcases hsp with ⟨rfl, hmem_r⟩ | hsp
          · exact Or.inl ⟨rfl, by simp [Val.allLoansShr, hmem_r]⟩
          · exact Or.inr (List.mem_append_right splits_a hsp)
  | @loanShr_keep ℓ v1 v1_k v1_f splits hinner ih =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh_k', rfl⟩
    · simp [Val.lookup] at hlook_k
      subst hlook_k
      refine ⟨.here, [], .loanShr ℓ v1, .here, fun _ => rfl, rfl,
        Or.inl ⟨v1_f, .here, splits, fun _ => rfl, rfl, .loanShr_keep hinner, List.Sublist.refl _⟩,
        ⟨fun _ => ⟨ℓ, v1_k, rfl⟩, fun _ => ⟨ℓ, v1, rfl⟩⟩, fun _ => Or.inl rfl, ?_⟩
      intro ℓ_r w_k hu_k
      cases hu_k
      exact ⟨fun _ => rfl, ℓ, v1, rfl, by simp [Val.allLoansShr], Or.inl ⟨rfl, by simp [Val.allLoansShr]⟩⟩
    · rw [Val.lookup_prepend] at hlook_k
      cases δ₀ <;> simp [Val.lookup] at hlook_k
      obtain ⟨vh_l, fs, u_l, hpl, _, hl_v, hrel_f, hiff, hns_fs, hloan⟩ := ih hlook_k
      refine ⟨Hole.ValHole.prepend .loanShr vh_l, fs, u_l, .loanShr hpl,
        fun h => False.elim (Hole.ValHole.prepend_ne_here h), ?_, ?_, hiff,
        fun hns => hns_fs (by simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns; exact hns.2), ?_⟩
      · rw [Val.lookup_prepend]; simp [Val.lookup, hl_v]
      · rcases hrel_f with ⟨u_f, vh_f, splits_u, _, hl_f, hreb_u, hsub⟩ | ⟨_, hfs, hu_eq, hpl_u⟩
        · exact Or.inl ⟨u_f, vh_f, splits_u, fun h => False.elim (Hole.ValHole.prepend_ne_here h),
            hl_f, hreb_u, hsub⟩
        · exact Or.inr ⟨Hole.ValHole.prepend_ne_here, hfs, hu_eq, hpl_u⟩
      · intro ℓ_r w_k hu_k
        obtain ⟨hfs_nil, ℓ_l, w_l, hu_l, hmem1, hsp⟩ := hloan ℓ_r w_k hu_k
        refine ⟨fun hns => hfs_nil (by simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns; exact hns.2),
          ℓ_l, w_l, hu_l, by simp [Val.allLoansShr, hmem1], ?_⟩
        rcases hsp with ⟨rfl, hmem_r⟩ | hsp
        · exact Or.inl ⟨rfl, by simp [Val.allLoansShr, hmem_r]⟩
        · exact Or.inr hsp
  | @loanShr_fresh ℓ v1 v1_k v1_f splits hinner ih =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh_k', rfl⟩
    · obtain ⟨vh_l, fs, u_l, hpl, hhere, hl_v, hrel_f, hiff, _, hloan⟩ := ih hlook_k
      have hvh_l := hhere rfl
      subst hvh_l
      simp only [Val.lookup, Option.some.injEq] at hl_v
      rcases hrel_f with ⟨u_f, vh_f, splits_u, hhere_f, hl_f, hreb_u, hsub⟩ | ⟨hne, _, _, _⟩
      · have hvh_f := hhere_f rfl
        subst hvh_f
        simp only [Val.lookup, Option.some.injEq] at hl_f
        refine ⟨.here, ℓ :: fs, u_l, .here, fun _ => rfl, ?_,
          Or.inl ⟨u_f, .here, splits_u, fun _ => rfl, ?_, hreb_u, hsub⟩,
          hiff, ?_, ?_⟩
        · simp [Val.lookup, Val.wrapLoansShr, hl_v]
        · simp [Val.lookup, Val.wrapLoansShr, hl_f]
        · intro hns
          simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns
          rw [hl_v] at hns
          obtain ⟨rfl, hnot⟩ := Val.outerLoanShr?_wrapLoansShr_isNone hns.1
          exact Or.inr ⟨ℓ, rfl, hnot⟩
        · intro ℓ_r w_k hu_k
          obtain ⟨_, ℓ_l, w_l, hu_l, hmem1, hsp⟩ := hloan ℓ_r w_k hu_k
          refine ⟨?_, ℓ_l, w_l, hu_l, by simp [Val.allLoansShr, hmem1], ?_⟩
          · intro hns
            simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns
            rw [hl_v] at hns
            obtain ⟨_, hnot⟩ := Val.outerLoanShr?_wrapLoansShr_isNone hns.1
            exact False.elim (hnot ℓ_l w_l hu_l)
          · rcases hsp with ⟨rfl, hmem_r⟩ | hsp
            · exact Or.inl ⟨rfl, by simp [Val.allLoansShr, hmem_r]⟩
            · exact Or.inr hsp
      · exact False.elim (hne rfl)
    · obtain ⟨vh_l, fs, u_l, hpl, _, hl_v, hrel_f, hiff, hns_fs, hloan⟩ := ih hlook_k
      refine ⟨Hole.ValHole.prepend .loanShr vh_l, fs, u_l,
        .dropLoanShr (Hole.ValHole.prepend_ne_here) hpl,
        fun h => False.elim (Hole.ValHole.prepend_ne_here h), ?_, ?_, hiff,
        fun hns => hns_fs (by simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns; exact hns.2), ?_⟩
      · rw [Val.lookup_prepend]; simp [Val.lookup, hl_v]
      · rcases hrel_f with ⟨u_f, vh_f, splits_u, _, hl_f, hreb_u, hsub⟩ | ⟨_, hfs, hu_eq, hpl_u⟩
        · refine Or.inl ⟨u_f, Hole.ValHole.prepend .loanShr vh_f, splits_u,
            fun h => False.elim (Hole.ValHole.prepend_ne_here h), ?_, hreb_u, hsub⟩
          rw [Val.lookup_prepend]; simp [Val.lookup, hl_f]
        · exact Or.inr ⟨Hole.ValHole.prepend_ne_here, hfs, hu_eq, hpl_u⟩
      · intro ℓ_r w_k hu_k
        obtain ⟨hfs_nil, ℓ_l, w_l, hu_l, hmem1, hsp⟩ := hloan ℓ_r w_k hu_k
        refine ⟨fun hns => hfs_nil (by simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns; exact hns.2),
          ℓ_l, w_l, hu_l, by simp [Val.allLoansShr, hmem1], ?_⟩
        rcases hsp with ⟨rfl, hmem_r⟩ | hsp
        · exact Or.inl ⟨rfl, by simp [Val.allLoansShr, hmem_r]⟩
        · exact Or.inr hsp
  | @loanShr_split_keep ℓ_a ℓ_r v1 v1_k v1_f splits hinner ih =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh_k', rfl⟩
    · simp [Val.lookup] at hlook_k
      subst hlook_k
      refine ⟨.here, [], .loanShr ℓ_a v1, .here, fun _ => rfl, rfl,
        Or.inl ⟨.loanShr ℓ_r v1_f, .here, (ℓ_a, ℓ_r) :: splits, fun _ => rfl, rfl,
          .loanShr_split_keep hinner, List.Sublist.refl _⟩,
        ⟨fun _ => ⟨ℓ_a, v1_k, rfl⟩, fun _ => ⟨ℓ_a, v1, rfl⟩⟩, fun _ => Or.inl rfl, ?_⟩
      intro ℓ_r' w_k hu_k
      cases hu_k
      exact ⟨fun _ => rfl, ℓ_a, v1, rfl, by simp [Val.allLoansShr], Or.inl ⟨rfl, by simp [Val.allLoansShr]⟩⟩
    · rw [Val.lookup_prepend] at hlook_k
      cases δ₀ <;> simp [Val.lookup] at hlook_k
      obtain ⟨vh_l, fs, u_l, hpl, _, hl_v, hrel_f, hiff, hns_fs, hloan⟩ := ih hlook_k
      refine ⟨Hole.ValHole.prepend .loanShr vh_l, fs, u_l, .loanShr hpl,
        fun h => False.elim (Hole.ValHole.prepend_ne_here h), ?_, ?_, hiff,
        fun hns => hns_fs (by simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns; exact hns.2), ?_⟩
      · rw [Val.lookup_prepend]; simp [Val.lookup, hl_v]
      · rcases hrel_f with ⟨u_f, vh_f, splits_u, _, hl_f, hreb_u, hsub⟩ | ⟨_, hfs, hu_eq, hpl_u⟩
        · refine Or.inl ⟨u_f, Hole.ValHole.prepend .loanShr vh_f, splits_u,
            fun h => False.elim (Hole.ValHole.prepend_ne_here h), ?_, hreb_u, List.Sublist.cons _ hsub⟩
          rw [Val.lookup_prepend]; simp [Val.lookup, hl_f]
        · exact Or.inr ⟨Hole.ValHole.prepend_ne_here, hfs, hu_eq, hpl_u⟩
      · intro ℓ_r' w_k hu_k
        obtain ⟨hfs_nil, ℓ_l, w_l, hu_l, hmem1, hsp⟩ := hloan ℓ_r' w_k hu_k
        refine ⟨fun hns => hfs_nil (by simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns; exact hns.2),
          ℓ_l, w_l, hu_l, by simp [Val.allLoansShr, hmem1], ?_⟩
        rcases hsp with ⟨rfl, hmem_r⟩ | hsp
        · exact Or.inl ⟨rfl, by simp [Val.allLoansShr, hmem_r]⟩
        · exact Or.inr (List.Mem.tail _ hsp)
  | @loanShr_split_fresh ℓ_a ℓ_r v1 v1_k v1_f splits hinner ih =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh_k', rfl⟩
    · simp [Val.lookup] at hlook_k
      subst hlook_k
      refine ⟨.here, [], .loanShr ℓ_a v1, .here, fun _ => rfl, rfl,
        Or.inl ⟨.loanShr ℓ_a v1_f, .here, (ℓ_a, ℓ_r) :: splits, fun _ => rfl, rfl,
          .loanShr_split_fresh hinner, List.Sublist.refl _⟩,
        ⟨fun _ => ⟨ℓ_r, v1_k, rfl⟩, fun _ => ⟨ℓ_a, v1, rfl⟩⟩, fun _ => Or.inl rfl, ?_⟩
      intro ℓ_r' w_k hu_k
      cases hu_k
      exact ⟨fun _ => rfl, ℓ_a, v1, rfl, by simp [Val.allLoansShr], Or.inr (List.Mem.head _)⟩
    · rw [Val.lookup_prepend] at hlook_k
      cases δ₀ <;> simp [Val.lookup] at hlook_k
      obtain ⟨vh_l, fs, u_l, hpl, _, hl_v, hrel_f, hiff, hns_fs, hloan⟩ := ih hlook_k
      refine ⟨Hole.ValHole.prepend .loanShr vh_l, fs, u_l, .loanShr hpl,
        fun h => False.elim (Hole.ValHole.prepend_ne_here h), ?_, ?_, hiff,
        fun hns => hns_fs (by simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns; exact hns.2), ?_⟩
      · rw [Val.lookup_prepend]; simp [Val.lookup, hl_v]
      · rcases hrel_f with ⟨u_f, vh_f, splits_u, _, hl_f, hreb_u, hsub⟩ | ⟨_, hfs, hu_eq, hpl_u⟩
        · refine Or.inl ⟨u_f, Hole.ValHole.prepend .loanShr vh_f, splits_u,
            fun h => False.elim (Hole.ValHole.prepend_ne_here h), ?_, hreb_u, List.Sublist.cons _ hsub⟩
          rw [Val.lookup_prepend]; simp [Val.lookup, hl_f]
        · exact Or.inr ⟨Hole.ValHole.prepend_ne_here, hfs, hu_eq, hpl_u⟩
      · intro ℓ_r' w_k hu_k
        obtain ⟨hfs_nil, ℓ_l, w_l, hu_l, hmem1, hsp⟩ := hloan ℓ_r' w_k hu_k
        refine ⟨fun hns => hfs_nil (by simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns; exact hns.2),
          ℓ_l, w_l, hu_l, by simp [Val.allLoansShr, hmem1], ?_⟩
        rcases hsp with ⟨rfl, hmem_r⟩ | hsp
        · exact Or.inl ⟨rfl, by simp [Val.allLoansShr, hmem_r]⟩
        · exact Or.inr (List.Mem.tail _ hsp)

/-- Full specification of `SharedReborrowVal.path_keep` matching M3 (§4.2). -/
theorem SharedReborrowVal.path_keep {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)}
    (hreb : SharedReborrowVal Ω v v_k v_f splits)
    {vh_k : ValHole} {u_k : Val} (hlook_k : v_k.lookup vh_k = some u_k) :
    ∃ vh_l fs u_l,
      Val.PathLift v v_k vh_k vh_l ∧
      v.lookup vh_l = some (Val.wrapLoansShr fs u_l) ∧
      ((∃ u_f vh_f splits_u,
          v_f.lookup vh_f = some (Val.wrapLoansShr fs u_f) ∧
          SharedReborrowVal Ω u_l u_k u_f splits_u ∧
          splits_u.Sublist splits) ∨
       (fs = [] ∧ u_l = u_k ∧ u_l.isPlainVal = Bool.true)) ∧
      ((∃ ℓ w, u_l = .loanShr ℓ w) ↔ (∃ ℓ' w', u_k = .loanShr ℓ' w')) ∧
      (v.noStackedLoanShr = Bool.true →
        fs = [] ∨ ∃ ℓ_a, fs = [ℓ_a] ∧ ∀ ℓ w, u_l ≠ .loanShr ℓ w) ∧
      (∀ ℓ_r w_k, u_k = .loanShr ℓ_r w_k →
        (v.noStackedLoanShr = Bool.true → fs = []) ∧
        ∃ ℓ_l w_l,
          u_l = .loanShr ℓ_l w_l ∧
          ℓ_l ∈ v.allLoansShr ∧
          ((ℓ_l = ℓ_r ∧ ℓ_r ∈ v.allLoansShr) ∨ (ℓ_l, ℓ_r) ∈ splits) ∧
          ((∀ p ∈ splits, p.2 ∉ v.allLoansShr) →
            (ℓ_l = ℓ_r ∧ (∀ p ∈ splits, ℓ_r ≠ p.2)) ∨ (ℓ_l, ℓ_r) ∈ splits)) := by
  obtain ⟨vh_l, fs, u_l, hpl, _, hl_v, hrel_f, hiff, hns_fs, hloan⟩ :=
    hreb.path_keep_core hlook_k
  refine ⟨vh_l, fs, u_l, hpl, hl_v, ?_, hiff, hns_fs, ?_⟩
  · rcases hrel_f with ⟨u_f, vh_f, splits_u, _, hl_f, hreb_u, hsub⟩ | ⟨_, hfs, hu_eq, hpl_u⟩
    · exact Or.inl ⟨u_f, vh_f, splits_u, hl_f, hreb_u, hsub⟩
    · exact Or.inr ⟨hfs, hu_eq, hpl_u⟩
  · intro ℓ_r w_k hu_k
    obtain ⟨hfs_nil, ℓ_l, w_l, hu_l, hmem, hsp⟩ := hloan ℓ_r w_k hu_k
    refine ⟨hfs_nil, ℓ_l, w_l, hu_l, hmem, hsp, ?_⟩
    intro hfresh
    rcases hsp with ⟨rfl, hmem_r⟩ | hsp
    · refine Or.inl ⟨rfl, ?_⟩
      intro p hp hEq
      subst hEq
      exact hfresh p hp hmem_r
    · exact Or.inr hsp

/-!
## `ResolvePlace.decompose_not_mut_imm_pathLift` and `Val.BorrowRewrite`
-/

/-- Compatibility wrapper for `Val.PathLift.refl` ignoring trailing-`.loanShr` side conditions. -/
theorem Val.PathLift.refl_of_not_loanShr {v u : Val} {vh : ValHole}
    (hlook : v.lookup vh = some u) (_hnot : ∀ vh', vh ≠ .step vh' .loanShr) :
    Val.PathLift v v vh vh :=
  Val.PathLift.refl hlook

theorem State.lookup_step_loanShr_append_eq
    {Ω : State} {h : Hole} {ℓ : Loan} {w : Val}
    (hlook : Ω.lookup h = some (.loanShr ℓ w)) (vh : ValHole) :
    Ω.lookup ((h.step .loanShr).append vh) = w.lookup vh := by
  have hstep : Ω.lookup (h.step .loanShr) = some w := by simp [State.lookup, hlook]
  exact State.lookup_append hstep vh

/-- Decompose a non-`mut` `.imm` place resolution `ResolvePlace Ω_r .imm p h_r` into either:
1. A direct shared-borrow dereference at `h_r` (`p = .deref p'`), or
2. A base `.loanShr ℓ_b w_r` at `h₀_r` with `h_r = (h₀_r.step .loanShr).append vh` and a
   path-lifting eliminator along any `Val.PathLift w_l w_r vh vh_l`. -/
theorem ResolvePlace.decompose_not_mut_imm_pathLift
    {Ω_r : State} {p : Place} {h_r : Hole}
    (hres_r : ResolvePlace Ω_r .imm p h_r)
    (hnotMut : ¬ ResolvePlace Ω_r .mut p h_r) :
    (∃ p' h_bor ℓ v, p = .deref p' ∧ ResolvePlaceIn Ω_r .imm p' h_bor ∧
      Ω_r.lookup h_bor = some (.borrowShr ℓ) ∧ Ω_r.lookup h_r = some (.loanShr ℓ v)) ∨
    (∃ p₀ h₀_r ℓ_b w_r vh,
      h_r = (h₀_r.step .loanShr).append vh ∧
      Ω_r.lookup h₀_r = some (.loanShr ℓ_b w_r) ∧
      (∀ Ω_l h₀_l ℓ_l w_l vh_l,
        ResolvePlace Ω_l .imm p₀ h₀_l →
        Ω_l.lookup h₀_l = some (.loanShr ℓ_l w_l) →
        Val.PathLift w_l w_r vh vh_l →
        ResolvePlace Ω_l .imm p ((h₀_l.step .loanShr).append vh_l)) ∧
      (ResolvePlace Ω_r .mut p₀ h₀_r ∨
       (∃ p' h_bor_r,
        p₀ = .deref p' ∧
        ResolvePlaceIn Ω_r .imm p' h_bor_r ∧
        Ω_r.lookup h_bor_r = some (.borrowShr ℓ_b)))) := by
  refine @ResolvePlace.rec Ω_r
    (fun k p h_r _ => k = .imm → ¬ ResolvePlace Ω_r .mut p h_r →
      (∃ p' h_bor ℓ v, p = .deref p' ∧ ResolvePlaceIn Ω_r .imm p' h_bor ∧
        Ω_r.lookup h_bor = some (.borrowShr ℓ) ∧ Ω_r.lookup h_r = some (.loanShr ℓ v)) ∨
      (∃ p₀ h₀_r ℓ_b w_r vh,
        h_r = (h₀_r.step .loanShr).append vh ∧
        Ω_r.lookup h₀_r = some (.loanShr ℓ_b w_r) ∧
        (∀ Ω_l h₀_l ℓ_l w_l vh_l,
          ResolvePlace Ω_l .imm p₀ h₀_l →
          Ω_l.lookup h₀_l = some (.loanShr ℓ_l w_l) →
          Val.PathLift w_l w_r vh vh_l →
          ResolvePlace Ω_l .imm p ((h₀_l.step .loanShr).append vh_l)) ∧
        (ResolvePlace Ω_r .mut p₀ h₀_r ∨
         (∃ p' h_bor_r,
          p₀ = .deref p' ∧
          ResolvePlaceIn Ω_r .imm p' h_bor_r ∧
          Ω_r.lookup h_bor_r = some (.borrowShr ℓ_b)))))
    (fun k p h_r _ => k = .imm → ¬ ResolvePlaceIn Ω_r .mut p h_r →
      (∃ p' h_bor ℓ v, p = .deref p' ∧ ResolvePlaceIn Ω_r .imm p' h_bor ∧
        Ω_r.lookup h_bor = some (.borrowShr ℓ) ∧ Ω_r.lookup h_r = some (.loanShr ℓ v)) ∨
      (∃ p₀ h₀_r ℓ_b w_r vh,
        h_r = (h₀_r.step .loanShr).append vh ∧
        Ω_r.lookup h₀_r = some (.loanShr ℓ_b w_r) ∧
        (∀ Ω_l h₀_l ℓ_l w_l vh_base vh₀_l,
          ResolvePlace Ω_l .imm p₀ h₀_l →
          Ω_l.lookup h₀_l = some (.loanShr ℓ_l w_l) →
          Val.PathLift w_l w_r vh vh_base →
          Val.LoanShrChain w_l vh_base vh₀_l →
          ResolvePlaceIn Ω_l .imm p ((h₀_l.step .loanShr).append vh₀_l)) ∧
        (ResolvePlace Ω_r .mut p₀ h₀_r ∨
         (∃ p' h_bor_r,
          p₀ = .deref p' ∧
          ResolvePlaceIn Ω_r .imm p' h_bor_r ∧
          Ω_r.lookup h_bor_r = some (.borrowShr ℓ_b)))))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ .imm p h_r hres_r rfl hnotMut
  · intro _ _ _ hdom _ hnotMut
    exact False.elim (hnotMut (.base hdom))
  · intro _ _ _ v₀ v₁ _ hlook ih hk hnotMut
    rcases ih hk (fun hm => hnotMut (.projPairFst hm hlook)) with
      ⟨_, _, _, _, _, _, _, hloan⟩ | ⟨p₀, h₀_r, ℓ_b, w_r, vh, rfl, hlook₀, hlift, hbase⟩
    · rw [hlook] at hloan; cases hloan
    · refine Or.inr ⟨p₀, h₀_r, ℓ_b, w_r, .step vh .fst, rfl, hlook₀, ?_, hbase⟩
      intro Ω_l h₀_l ℓ_l w_l vh_l hres₀ hlook₀_l hpath
      obtain ⟨vh_base, vh₀_l, hpl_b, hch, rfl, hfst, _, _, _, _, _⟩ := hpath.step_inv
      have hlook_wr : w_r.lookup vh = some (.pair v₀ v₁) :=
        (State.lookup_step_loanShr_append_eq hlook₀ vh).symm.trans hlook
      obtain ⟨v₀', v₁', hlook_wl⟩ := hfst v₀ v₁ rfl hlook_wr
      have hp_in := hlift Ω_l h₀_l ℓ_l w_l vh_base vh₀_l hres₀ hlook₀_l hpl_b hch
      have hlook_Ω_l := (State.lookup_step_loanShr_append_eq hlook₀_l vh₀_l).trans hlook_wl
      exact .projPairFst hp_in hlook_Ω_l
  · intro _ _ _ v₀ v₁ _ hlook hfst_sz ih hk hnotMut
    rcases ih hk (fun hm => hnotMut (.projPairSnd hm hlook hfst_sz)) with
      ⟨_, _, _, _, _, _, _, hloan⟩ | ⟨p₀, h₀_r, ℓ_b, w_r, vh, rfl, hlook₀, hlift, hbase⟩
    · rw [hlook] at hloan; cases hloan
    · refine Or.inr ⟨p₀, h₀_r, ℓ_b, w_r, .step vh .snd, rfl, hlook₀, ?_, hbase⟩
      intro Ω_l h₀_l ℓ_l w_l vh_l hres₀ hlook₀_l hpath
      obtain ⟨vh_base, vh₀_l, hpl_b, hch, rfl, _, hsnd, _, _, _, _⟩ := hpath.step_inv
      have hlook_wr : w_r.lookup vh = some (.pair v₀ v₁) :=
        (State.lookup_step_loanShr_append_eq hlook₀ vh).symm.trans hlook
      obtain ⟨v₀', v₁', hlook_wl, hsz⟩ := hsnd v₀ v₁ rfl hlook_wr
      have hp_in := hlift Ω_l h₀_l ℓ_l w_l vh_base vh₀_l hres₀ hlook₀_l hpl_b hch
      have hlook_Ω_l := (State.lookup_step_loanShr_append_eq hlook₀_l vh₀_l).trans hlook_wl
      exact .projPairSnd hp_in hlook_Ω_l (hsz.trans hfst_sz)
  · intro _ _ _ v₀ τ _ hlook ih hk hnotMut
    rcases ih hk (fun hm => hnotMut (.projSumLeft hm hlook)) with
      ⟨_, _, _, _, _, _, _, hloan⟩ | ⟨p₀, h₀_r, ℓ_b, w_r, vh, rfl, hlook₀, hlift, hbase⟩
    · rw [hlook] at hloan; cases hloan
    · refine Or.inr ⟨p₀, h₀_r, ℓ_b, w_r, .step vh .left, rfl, hlook₀, ?_, hbase⟩
      intro Ω_l h₀_l ℓ_l w_l vh_l hres₀ hlook₀_l hpath
      obtain ⟨vh_base, vh₀_l, hpl_b, hch, rfl, _, _, hleft, _, _, _⟩ := hpath.step_inv
      have hlook_wr : w_r.lookup vh = some (.left v₀ τ) :=
        (State.lookup_step_loanShr_append_eq hlook₀ vh).symm.trans hlook
      obtain ⟨v₀', hlook_wl⟩ := hleft v₀ τ rfl hlook_wr
      have hp_in := hlift Ω_l h₀_l ℓ_l w_l vh_base vh₀_l hres₀ hlook₀_l hpl_b hch
      have hlook_Ω_l := (State.lookup_step_loanShr_append_eq hlook₀_l vh₀_l).trans hlook_wl
      exact .projSumLeft hp_in hlook_Ω_l
  · intro _ _ _ v₀ τ _ hlook ih hk hnotMut
    rcases ih hk (fun hm => hnotMut (.projSumRight hm hlook)) with
      ⟨_, _, _, _, _, _, _, hloan⟩ | ⟨p₀, h₀_r, ℓ_b, w_r, vh, rfl, hlook₀, hlift, hbase⟩
    · rw [hlook] at hloan; cases hloan
    · refine Or.inr ⟨p₀, h₀_r, ℓ_b, w_r, .step vh .right, rfl, hlook₀, ?_, hbase⟩
      intro Ω_l h₀_l ℓ_l w_l vh_l hres₀ hlook₀_l hpath
      obtain ⟨vh_base, vh₀_l, hpl_b, hch, rfl, _, _, _, hright, _, _⟩ := hpath.step_inv
      have hlook_wr : w_r.lookup vh = some (.right v₀ τ) :=
        (State.lookup_step_loanShr_append_eq hlook₀ vh).symm.trans hlook
      obtain ⟨v₀', hlook_wl⟩ := hright v₀ τ rfl hlook_wr
      have hp_in := hlift Ω_l h₀_l ℓ_l w_l vh_base vh₀_l hres₀ hlook₀_l hpl_b hch
      have hlook_Ω_l := (State.lookup_step_loanShr_append_eq hlook₀_l vh₀_l).trans hlook_wl
      exact .projSumRight hp_in hlook_Ω_l
  · intro _ _ _ ℓ v₀ _ _ hlook ih hk hnotMut
    rcases ih hk (fun hm => hnotMut (.derefMutBorrow (Or.inr rfl) hm hlook)) with
      ⟨_, _, _, _, _, _, _, hloan⟩ | ⟨p₀, h₀_r, ℓ_b, w_r, vh, rfl, hlook₀, hlift, hbase⟩
    · rw [hlook] at hloan; cases hloan
    · refine Or.inr ⟨p₀, h₀_r, ℓ_b, w_r, .step vh .borrowMut, rfl, hlook₀, ?_, hbase⟩
      intro Ω_l h₀_l ℓ_l w_l vh_l hres₀ hlook₀_l hpath
      obtain ⟨vh_base, vh₀_l, hpl_b, hch, rfl, _, _, _, _, hbm, _⟩ := hpath.step_inv
      have hlook_wr : w_r.lookup vh = some (.borrowMut ℓ v₀) :=
        (State.lookup_step_loanShr_append_eq hlook₀ vh).symm.trans hlook
      obtain ⟨ℓ', v₀', hlook_wl⟩ := hbm ℓ v₀ rfl hlook_wr
      have hp_in := hlift Ω_l h₀_l ℓ_l w_l vh_base vh₀_l hres₀ hlook₀_l hpl_b hch
      have hlook_Ω_l := (State.lookup_step_loanShr_append_eq hlook₀_l vh₀_l).trans hlook_wl
      exact .derefMutBorrow (Or.inl rfl) hp_in hlook_Ω_l
  · intro p' h_bor _ ℓ v hp_bor hlook_bor hlook_loan _ _ _
    exact Or.inl ⟨p', h_bor, ℓ, v, rfl, hp_bor, hlook_bor, hlook_loan⟩
  · intro _ _ _ _ ih hk hnotMut
    rcases ih hk (fun hm => hnotMut (.sub hm)) with
      h_dir | ⟨p₀, h₀_r, ℓ_b, w_r, vh, rfl, hlook₀, hlift, hbase⟩
    · exact Or.inl h_dir
    · refine Or.inr ⟨p₀, h₀_r, ℓ_b, w_r, vh, rfl, hlook₀, ?_, hbase⟩
      intro Ω_l h₀_l ℓ_l w_l vh_base vh₀_l hres₀ hlook₀_l hpl_b hch
      exact hch.resolvePlaceIn hlook₀_l (.sub (hlift Ω_l h₀_l ℓ_l w_l vh_base hres₀ hlook₀_l hpl_b))
  · intro p' h' ℓ v _ hlook ih hk _
    by_cases hm : ResolvePlaceIn Ω_r .mut p' h'
    · have hm_res : ResolvePlace Ω_r .mut p' h' := by cases hm with | sub h => exact h
      refine Or.inr ⟨p', h', ℓ, v, .here, rfl, hlook, ?_, Or.inl hm_res⟩
      intro Ω_l h₀_l ℓ_l w_l vh_base vh₀_l hres₀ hlook₀_l hpl_b hch
      have hbase_eq := hpl_b.here_inv
      subst hbase_eq
      exact hch.resolvePlaceIn hlook₀_l (.sharedLoan (.sub hres₀) hlook₀_l)
    · rcases ih hk hm with
        ⟨p'', h_bor, ℓ_b, w_r, rfl, hp_bor, hlook_bor, hlook_loan⟩ |
        ⟨p₀, h₀_r, ℓ_b, w_r, vh, rfl, hlook₀, hlift_ih, hbase⟩
      · rw [hlook_loan] at hlook; injection hlook with hEq; injection hEq with h₁ h₂; subst h₁ h₂
        refine Or.inr ⟨.deref p'', h', ℓ_b, w_r, .here, rfl, hlook_loan, ?_,
          Or.inr ⟨p'', h_bor, rfl, hp_bor, hlook_bor⟩⟩
        intro Ω_l h₀_l ℓ_l w_l vh_base vh₀_l hres₀ hlook₀_l hpl_b hch
        have hbase_eq := hpl_b.here_inv
        subst hbase_eq
        exact hch.resolvePlaceIn hlook₀_l (.sharedLoan (.sub hres₀) hlook₀_l)
      · refine Or.inr ⟨p₀, h₀_r, ℓ_b, w_r, .step vh .loanShr, rfl, hlook₀, ?_, hbase⟩
        intro Ω_l h₀_l ℓ_l w_l vh_base vh₀_l hres₀ hlook₀_l hpl_b hch
        obtain ⟨vh_b0, vh_m, hpl_b0, hch_in, rfl, _, _, _, _, _, hls⟩ := hpl_b.step_inv
        have hlook_wr : w_r.lookup vh = some (.loanShr ℓ v) :=
          (State.lookup_step_loanShr_append_eq hlook₀ vh).symm.trans hlook
        obtain ⟨ℓ', v₀', hlook_wl⟩ := hls ℓ v rfl hlook_wr
        have hch_all : Val.LoanShrChain w_l vh_b0 vh₀_l :=
          (hch_in.step hlook_wl).trans hch
        exact hlift_ih Ω_l h₀_l ℓ_l w_l vh_b0 vh₀_l hres₀ hlook₀_l hpl_b0 hch_all

/-- Structural value congruence allowing `.borrowShr` and `.borrowRes` loan IDs to be rewritten. -/
inductive Val.BorrowRewrite : Val → Val → Prop where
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

theorem Val.BorrowRewrite.refl (v : Val) : Val.BorrowRewrite v v := by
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

theorem Val.BorrowRewrite.symm {v₁ v₂ : Val} (h : Val.BorrowRewrite v₁ v₂) :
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

theorem Val.BorrowRewrite.trans {v₁ v₂ v₃ : Val}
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

theorem Val.BorrowRewrite.sizeof_eq {v₁ v₂ : Val} (h : Val.BorrowRewrite v₁ v₂) :
    v₁.sizeof = v₂.sizeof := by
  induction h with
  | lit _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | bot _ | loanMut _ _ | ignored _ => rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simp [Val.sizeof, ih]
  | pair _ _ ih₁ ih₂ =>
    simp [Val.sizeof, ih₁, ih₂]

theorem Val.BorrowRewrite.canTakeImmBor_eq {v₁ v₂ : Val} (h : Val.BorrowRewrite v₁ v₂) :
    v₁.canTakeImmBor = v₂.canTakeImmBor := by
  induction h with
  | lit _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | bot _ | loanMut _ _ | ignored _ => rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [Val.canTakeImmBor] using ih
  | pair _ _ ih₁ ih₂ =>
    simp [Val.canTakeImmBor, ih₁, ih₂]

theorem Val.BorrowRewrite.outerLoanShr?_eq {v₁ v₂ : Val} (h : Val.BorrowRewrite v₁ v₂) :
    v₁.outerLoanShr? = v₂.outerLoanShr? := by
  cases h <;> rfl

theorem Val.BorrowRewrite.loanShr_inv_right {v₁ w₂ : Val} {ℓ : Loan}
    (h : Val.BorrowRewrite v₁ (.loanShr ℓ w₂)) :
    ∃ w₁, v₁ = .loanShr ℓ w₁ ∧ Val.BorrowRewrite w₁ w₂ := by
  cases h with
  | loanShr _ h' => exact ⟨_, rfl, h'⟩

theorem Val.BorrowRewrite.loanShr_inv_left {w₁ v₂ : Val} {ℓ : Loan}
    (h : Val.BorrowRewrite (.loanShr ℓ w₁) v₂) :
    ∃ w₂, v₂ = .loanShr ℓ w₂ ∧ Val.BorrowRewrite w₁ w₂ := by
  cases h with
  | loanShr _ h' => exact ⟨_, rfl, h'⟩

theorem Val.BorrowRewrite.isLoanShr_iff {v₁ v₂ : Val} (h : Val.BorrowRewrite v₁ v₂) :
    (∃ ℓ w, v₁ = .loanShr ℓ w) ↔ (∃ ℓ w, v₂ = .loanShr ℓ w) := by
  constructor
  · rintro ⟨ℓ, w₁, rfl⟩
    obtain ⟨w₂, rfl, _⟩ := h.loanShr_inv_left
    exact ⟨ℓ, w₂, rfl⟩
  · rintro ⟨ℓ, w₂, rfl⟩
    obtain ⟨w₁, rfl, _⟩ := h.loanShr_inv_right
    exact ⟨ℓ, w₁, rfl⟩

theorem Val.BorrowRewrite.lookup_right {v₁ v₂ : Val} (h : Val.BorrowRewrite v₁ v₂)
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

theorem Val.BorrowRewrite.lookup_left {v₁ v₂ : Val} (h : Val.BorrowRewrite v₁ v₂)
    {vh : ValHole} {u₁ : Val} (hlook₁ : v₁.lookup vh = some u₁) :
    ∃ u₂, v₂.lookup vh = some u₂ ∧ Val.BorrowRewrite u₁ u₂ := by
  obtain ⟨u₂, hlook₂, hrew⟩ := h.symm.lookup_right hlook₁
  exact ⟨u₂, hlook₂, hrew.symm⟩

theorem Val.BorrowRewrite.pathLift_right {v v₁ v₂ : Val} {vh vh_l : ValHole}
    (hrew : Val.BorrowRewrite v₁ v₂) (hpl : Val.PathLift v v₁ vh vh_l) :
    Val.PathLift v v₂ vh vh_l := by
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

theorem Val.BorrowRewrite.pathLift_left {v₁ v₂ v_r : Val} {vh vh_l : ValHole}
    (hrew : Val.BorrowRewrite v₁ v₂) (hpl : Val.PathLift v₁ v_r vh vh_l) :
    Val.PathLift v₂ v_r vh vh_l := by
  induction hpl generalizing v₂ with
  | here => exact .here
  | dropLoanShr hne _ ih =>
    cases hrew with
    | loanShr _ h₁ => exact .dropLoanShr hne (ih h₁)
  | fst _ ih =>
    cases hrew with
    | pair h₁ _ => exact .fst (ih h₁)
  | snd hsz _ ih =>
    cases hrew with
    | pair h₁ h₂ => exact .snd (h₁.sizeof_eq.symm.trans hsz) (ih h₂)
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

theorem Val.BorrowRewrite.of_update_right {v₁ u₁ u₂ v₂ : Val} {vh : ValHole}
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

theorem RewriteBorrowShr.lookup_borrowRewrite_forward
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

theorem RewriteBorrowShr.lookup_borrowRewrite_back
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

theorem RewriteBorrowShrRes.lookup_borrowRewrite_forward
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

theorem RewriteBorrowShrRes.lookup_borrowRewrite_back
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

theorem RewriteBorrowShrList.lookup_borrowRewrite_forward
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

theorem RewriteBorrowShrList.lookup_borrowRewrite_back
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

/-!
## `ValHole.append`, Prefix Comparison, and Value-Update Path Lifting
-/

@[simp]
theorem ValHole.here_append (vh : ValHole) :
    ValHole.here.append vh = vh := by
  induction vh with
  | here => rfl
  | step vh δ ih => simp [ValHole.append, ih]

@[simp]
theorem ValHole.prepend_append (δ₀ : ValStep) (vh₁ vh₂ : ValHole) :
    (Hole.ValHole.prepend δ₀ vh₁).append vh₂ = Hole.ValHole.prepend δ₀ (vh₁.append vh₂) := by
  induction vh₂ with
  | here => rfl
  | step vh₂ δ ih => simp [ValHole.append, ih]

@[simp]
theorem ValHole.step_here_append (δ₀ : ValStep) (vh : ValHole) :
    (ValHole.step .here δ₀).append vh = Hole.ValHole.prepend δ₀ vh := by
  rw [← Hole.ValHole.prepend_here, ValHole.prepend_append, ValHole.here_append]

theorem ValHole.prepend_step_append (δ₀ : ValStep) (vh₁ : ValHole) (δ : ValStep) (vh₂ : ValHole) :
    ((Hole.ValHole.prepend δ₀ vh₁).step δ).append vh₂ =
      Hole.ValHole.prepend δ₀ ((vh₁.step δ).append vh₂) := by
  rw [← Hole.ValHole.prepend_step, ValHole.prepend_append]

theorem Val.outerLoanShr?_of_update_prepend_eq {v v' w : Val} {δ₀ : ValStep} {vh : ValHole}
    (hupd : v.update (Hole.ValHole.prepend δ₀ vh) w = some v') :
    v'.outerLoanShr? = v.outerLoanShr? := by
  rw [Val.update_prepend] at hupd
  cases v <;> cases δ₀ <;> simp only [Option.map_eq_some_iff] at hupd <;>
    try contradiction
  all_goals
    obtain ⟨_, _, rfl⟩ := hupd
    rfl

theorem Val.lookup_append (v : Val) (vh₁ vh₂ : ValHole) :
    v.lookup (vh₁.append vh₂) = (v.lookup vh₁).bind (fun u => u.lookup vh₂) := by
  induction vh₂ with
  | here =>
    simp only [ValHole.append, Val.lookup]
    cases v.lookup vh₁ <;> rfl
  | step vh₂ δ ih =>
    cases δ <;> simp only [ValHole.append, Val.lookup, ih] <;>
      cases v.lookup vh₁ <;> rfl

theorem Hole.append_inj {h : Hole} {vh₁ vh₂ : ValHole}
    (heq : h.append vh₁ = h.append vh₂) :
    vh₁ = vh₂ := by
  induction vh₁ generalizing vh₂ with
  | here =>
    cases vh₂ with
    | here => rfl
    | step vh₂' δ =>
      have hdep := congrArg Hole.depth heq
      simp [Hole.depth] at hdep
      omega
  | step vh₁' δ₁ ih =>
    cases vh₂ with
    | here =>
      have hdep := congrArg Hole.depth heq
      simp [Hole.depth] at hdep
      omega
    | step vh₂' δ₂ =>
      simp only [Hole.append, Hole.step.injEq] at heq
      rcases heq with ⟨heq', rfl⟩
      rw [ih heq']

theorem Hole.step_append_eq_step_append_iff {h₁ h₂ : Hole} {δ₁ δ₂ : ValStep} {vh₁ vh₂ : ValHole}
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

theorem Val.canTakeImmBor_of_update_eq {v v' u w : Val} {vh : ValHole}
    (hlook : v.lookup vh = some u) (hupd : v.update vh w = some v')
    (himm : w.canTakeImmBor = u.canTakeImmBor) :
    v'.canTakeImmBor = v.canTakeImmBor := by
  induction vh generalizing u w v' with
  | here =>
    simp [Val.lookup, Val.update] at hlook hupd
    subst hlook hupd
    exact himm
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> simp only [Val.update] at hupd
    · split at hlook <;> try contradiction
      rename_i a b hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.canTakeImmBor, himm])
    · split at hlook <;> try contradiction
      rename_i a b hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.canTakeImmBor, himm])
    · split at hlook <;> try contradiction
      rename_i a τ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.canTakeImmBor, himm])
    · split at hlook <;> try contradiction
      rename_i a τ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.canTakeImmBor, himm])
    · split at hlook <;> try contradiction
      rename_i ℓ a hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.canTakeImmBor, himm])
    · split at hlook <;> try contradiction
      rename_i ℓ a hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.canTakeImmBor, himm])

theorem Val.PathLift.of_update_loanShr_inside
    {w_l w₁ v v_upd : Val} {vh_loan vh_in vh_in_l : ValHole} {ℓ₀ ℓ_upd : Loan}
    (hlook_loan : w_l.lookup vh_loan = some (.loanShr ℓ₀ v))
    (hupd_loan : w_l.update vh_loan (.loanShr ℓ_upd v_upd) = some w₁)
    (hpl_in : Val.PathLift v v_upd vh_in vh_in_l) :
    Val.PathLift w_l w₁ ((vh_loan.step .loanShr).append vh_in)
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

theorem Val.PathLift.of_update_loanShr_not_inside
    {w_l w₁ v v_upd u₁ : Val} {vh_loan vh : ValHole} {ℓ₀ ℓ_upd : Loan}
    (hlook_loan : w_l.lookup vh_loan = some (.loanShr ℓ₀ v))
    (hupd_loan : w_l.update vh_loan (.loanShr ℓ_upd v_upd) = some w₁)
    (hsz : v_upd.sizeof = v.sizeof)
    (hlook_vh : w₁.lookup vh = some u₁)
    (hnot_in : ∀ vh_rest, vh ≠ (vh_loan.step .loanShr).append vh_rest) :
    Val.PathLift w_l w₁ vh vh := by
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
            exact .snd hsz_a (Val.PathLift.refl hlook_vh)
        · obtain ⟨b', hb_upd, rfl⟩ := hupd_loan
          cases δ <;> simp [Val.lookup] at hlook_vh
          · exact .fst (Val.PathLift.refl hlook_vh)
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

theorem Val.lookup_of_update_loanShr_not_inside
    {w_l w₁ v v_upd u₁ : Val} {vh_loan vh : ValHole} {ℓ₀ ℓ_upd : Loan}
    (hlook_loan : w_l.lookup vh_loan = some (.loanShr ℓ₀ v))
    (hupd_loan : w_l.update vh_loan (.loanShr ℓ_upd v_upd) = some w₁)
    (himm : v_upd.canTakeImmBor = v.canTakeImmBor)
    (hlook_vh : w₁.lookup vh = some u₁)
    (hne : vh ≠ vh_loan)
    (hnot_in : ∀ vh_rest, vh ≠ (vh_loan.step .loanShr).append vh_rest) :
    ∃ u_l, w_l.lookup vh = some u_l ∧
      u_l.canTakeImmBor = u₁.canTakeImmBor ∧
      u_l.outerLoanShr? = u₁.outerLoanShr? := by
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
      · simp only [Val.lookup, Option.some.injEq] at hlook_vh
        subst hlook_vh
        have himm_eq := (Val.canTakeImmBor_of_update_eq hlook_loan hupd_loan
          (by simpa [Val.canTakeImmBor] using himm)).symm
        have hout_eq := (Val.outerLoanShr?_of_update_prepend_eq hupd_loan).symm
        exact ⟨.pair a b, rfl, himm_eq, hout_eq⟩
      · rw [Val.lookup_prepend] at hlook_loan hlook_vh ⊢
        rw [Val.update_prepend] at hupd_loan
        cases δ_loan <;> simp [Val.lookup] at hlook_loan hupd_loan
        · obtain ⟨a', ha_upd, rfl⟩ := hupd_loan
          cases δ <;> simp [Val.lookup] at hlook_vh ⊢
          · exact iha hlook_loan ha_upd hlook_vh
              (fun heq => hne (by simp [heq]))
              (fun vh_rest heq => hnot_in vh_rest (by rw [heq, ValHole.prepend_step_append]))
          · exact ⟨u₁, hlook_vh, rfl, rfl⟩
        · obtain ⟨b', hb_upd, rfl⟩ := hupd_loan
          cases δ <;> simp [Val.lookup] at hlook_vh ⊢
          · exact ⟨u₁, hlook_vh, rfl, rfl⟩
          · exact ihb hlook_loan hb_upd hlook_vh
              (fun heq => hne (by simp [heq]))
              (fun vh_rest heq => hnot_in vh_rest (by rw [heq, ValHole.prepend_step_append]))
  | left a τ ih =>
    rcases Hole.ValHole.cases_head vh_loan with rfl | ⟨δ_loan, vh_loan', rfl⟩
    · simp [Val.lookup] at hlook_loan
    · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp only [Val.lookup, Option.some.injEq] at hlook_vh
        subst hlook_vh
        have himm_eq := (Val.canTakeImmBor_of_update_eq hlook_loan hupd_loan
          (by simpa [Val.canTakeImmBor] using himm)).symm
        have hout_eq := (Val.outerLoanShr?_of_update_prepend_eq hupd_loan).symm
        exact ⟨.left a τ, rfl, himm_eq, hout_eq⟩
      · rw [Val.lookup_prepend] at hlook_loan hlook_vh ⊢
        rw [Val.update_prepend] at hupd_loan
        cases δ_loan <;> simp [Val.lookup] at hlook_loan hupd_loan
        obtain ⟨a', ha_upd, rfl⟩ := hupd_loan
        cases δ <;> simp [Val.lookup] at hlook_vh ⊢
        exact ih hlook_loan ha_upd hlook_vh
          (fun heq => hne (by simp [heq]))
          (fun vh_rest heq => hnot_in vh_rest (by rw [heq, ValHole.prepend_step_append]))
  | right a τ ih =>
    rcases Hole.ValHole.cases_head vh_loan with rfl | ⟨δ_loan, vh_loan', rfl⟩
    · simp [Val.lookup] at hlook_loan
    · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp only [Val.lookup, Option.some.injEq] at hlook_vh
        subst hlook_vh
        have himm_eq := (Val.canTakeImmBor_of_update_eq hlook_loan hupd_loan
          (by simpa [Val.canTakeImmBor] using himm)).symm
        have hout_eq := (Val.outerLoanShr?_of_update_prepend_eq hupd_loan).symm
        exact ⟨.right a τ, rfl, himm_eq, hout_eq⟩
      · rw [Val.lookup_prepend] at hlook_loan hlook_vh ⊢
        rw [Val.update_prepend] at hupd_loan
        cases δ_loan <;> simp [Val.lookup] at hlook_loan hupd_loan
        obtain ⟨a', ha_upd, rfl⟩ := hupd_loan
        cases δ <;> simp [Val.lookup] at hlook_vh ⊢
        exact ih hlook_loan ha_upd hlook_vh
          (fun heq => hne (by simp [heq]))
          (fun vh_rest heq => hnot_in vh_rest (by rw [heq, ValHole.prepend_step_append]))
  | borrowMut ℓ a ih =>
    rcases Hole.ValHole.cases_head vh_loan with rfl | ⟨δ_loan, vh_loan', rfl⟩
    · simp [Val.lookup] at hlook_loan
    · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp only [Val.lookup, Option.some.injEq] at hlook_vh
        subst hlook_vh
        have himm_eq := (Val.canTakeImmBor_of_update_eq hlook_loan hupd_loan
          (by simpa [Val.canTakeImmBor] using himm)).symm
        have hout_eq := (Val.outerLoanShr?_of_update_prepend_eq hupd_loan).symm
        exact ⟨.borrowMut ℓ a, rfl, himm_eq, hout_eq⟩
      · rw [Val.lookup_prepend] at hlook_loan hlook_vh ⊢
        rw [Val.update_prepend] at hupd_loan
        cases δ_loan <;> simp [Val.lookup] at hlook_loan hupd_loan
        obtain ⟨a', ha_upd, rfl⟩ := hupd_loan
        cases δ <;> simp [Val.lookup] at hlook_vh ⊢
        exact ih hlook_loan ha_upd hlook_vh
          (fun heq => hne (by simp [heq]))
          (fun vh_rest heq => hnot_in vh_rest (by rw [heq, ValHole.prepend_step_append]))
  | loanShr ℓ a ih =>
    rcases Hole.ValHole.cases_head vh_loan with rfl | ⟨δ_loan, vh_loan', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd_loan
      subst hupd_loan
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · exact False.elim (hne rfl)
      · rw [Val.lookup_prepend] at hlook_vh
        cases δ <;> simp [Val.lookup] at hlook_vh
        exfalso
        exact hnot_in vh' (ValHole.step_here_append .loanShr vh').symm
    · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp only [Val.lookup, Option.some.injEq] at hlook_vh
        subst hlook_vh
        have himm_eq := (Val.canTakeImmBor_of_update_eq hlook_loan hupd_loan
          (by simpa [Val.canTakeImmBor] using himm)).symm
        have hout_eq := (Val.outerLoanShr?_of_update_prepend_eq hupd_loan).symm
        exact ⟨.loanShr ℓ a, rfl, himm_eq, hout_eq⟩
      · rw [Val.lookup_prepend] at hlook_loan hlook_vh ⊢
        rw [Val.update_prepend] at hupd_loan
        cases δ_loan <;> simp [Val.lookup] at hlook_loan hupd_loan
        obtain ⟨a', ha_upd, rfl⟩ := hupd_loan
        cases δ <;> simp [Val.lookup] at hlook_vh ⊢
        exact ih hlook_loan ha_upd hlook_vh
          (fun heq => hne (by simp [heq]))
          (fun vh_rest heq => hnot_in vh_rest (by rw [heq, ValHole.prepend_step_append]))

theorem State.loanShr_strict_prefix_update_inv_eq {Ω Ω' : State} {h_loan h₀ : Hole}
    {u w w' : Val} {ℓ : Loan}
    (hnot : ¬ h₀.IsPrefixOf h_loan)
    (hp : h_loan.IsPrefixOf h₀)
    (hlook₀ : Ω.lookup h₀ = some u)
    (hupd₀ : Ω.update h₀ w = some Ω')
    (hloan' : Ω'.lookup h_loan = some (.loanShr ℓ w')) :
    ∃ vh w₀,
      h₀ = (h_loan.step .loanShr).append vh ∧
      Ω.lookup h_loan = some (.loanShr ℓ w₀) ∧
      w₀.lookup vh = some u ∧
      w₀.update vh w = some w' := by
  obtain ⟨vh₀, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
  rcases Hole.ValHole.cases_head vh₀ with rfl | ⟨δ₀, vh, rfl⟩
  · exact False.elim (hnot (Hole.isPrefixOf_refl _))
  · cases hloan : Ω.lookup h_loan with
    | none =>
      rw [State.lookup_append_none hloan] at hlook₀
      cases hlook₀
    | some v_loan =>
      obtain ⟨v_loan', hv_upd, hΩ_upd⟩ :=
        State.update_append_inv hloan (Hole.ValHole.prepend δ₀ vh) hupd₀
      have hEq : v_loan' = .loanShr ℓ w' :=
        Option.some.inj ((State.lookup_of_update hΩ_upd).symm.trans hloan')
      subst hEq
      cases v_loan with
      | loanShr ℓ₀ w₀ =>
        cases δ₀ with
        | loanShr =>
          simp [Val.update_prepend] at hv_upd
          obtain ⟨hw_upd, rfl⟩ := hv_upd
          have hstep : Ω.lookup (h_loan.step .loanShr) = some w₀ := by
            simp [State.lookup, hloan]
          have hsub : w₀.lookup vh = some u := by
            rw [Hole.append_prepend, State.lookup_append hstep vh] at hlook₀
            exact hlook₀
          exact ⟨vh, w₀, Hole.append_prepend h_loan .loanShr vh, rfl, hsub, hw_upd⟩
        | _ => simp [Val.update_prepend] at hv_upd
      | _ =>
        cases δ₀ <;> simp [Val.update_prepend] at hv_upd

/-!
## Two-Stage `SharedReborrowVal` Path Lifting via an Inner `.loanShr`
-/

theorem Val.noStackedLoanShr_of_lookup {v u : Val} {vh : ValHole}
    (hv : v.noStackedLoanShr = Bool.true) (hlook : v.lookup vh = some u) :
    u.noStackedLoanShr = Bool.true := by
  induction vh generalizing u with
  | here =>
    simp [Val.lookup] at hlook
    subst hlook; exact hv
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have hp := ih hpair; simp [Val.noStackedLoanShr] at hp; exact hp.1
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have hp := ih hpair; simp [Val.noStackedLoanShr] at hp; exact hp.2
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; cases hlook
      have hp := ih hleft; simpa [Val.noStackedLoanShr] using hp
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; cases hlook
      have hp := ih hright; simpa [Val.noStackedLoanShr] using hp
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor; cases hlook
      have hp := ih hbor; simpa [Val.noStackedLoanShr] using hp
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan; cases hlook
      have hp := ih hloan; simp [Val.noStackedLoanShr] at hp; exact hp.2

theorem Val.allLoansShr_subset_of_lookup {v u : Val} {vh : ValHole}
    (hlook : v.lookup vh = some u) {ℓ : Loan} (hmem : ℓ ∈ u.allLoansShr) :
    ℓ ∈ v.allLoansShr := by
  induction vh generalizing u with
  | here =>
    simp [Val.lookup] at hlook
    subst hlook; exact hmem
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      exact ih hpair (by simp [Val.allLoansShr, hmem])
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      exact ih hpair (by simp [Val.allLoansShr, hmem])
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; cases hlook
      exact ih hleft (by simpa [Val.allLoansShr] using hmem)
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; cases hlook
      exact ih hright (by simpa [Val.allLoansShr] using hmem)
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hbor; cases hlook
      exact ih hbor (by simpa [Val.allLoansShr] using hmem)
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hloan; cases hlook
      exact ih hloan (by simp [Val.allLoansShr, hmem])

theorem SharedReborrowVal.loanShr_inv_fresh {Ω : State} {ℓ_l ℓ_b : Loan} {w_l u_k w_f : Val}
    {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω (.loanShr ℓ_l w_l) u_k (.loanShr ℓ_b w_f) splits)
    (hnot : ∀ ℓ w, w_l ≠ .loanShr ℓ w) :
    ∃ w_k vh_step splits_w,
      u_k.lookup vh_step = some w_k ∧
      SharedReborrowVal Ω w_l w_k w_f splits_w ∧
      splits_w.Sublist splits := by
  generalize hv : Val.loanShr ℓ_l w_l = v₀ at h
  generalize hvf : Val.loanShr ℓ_b w_f = vf₀ at h
  cases h with
  | lit _ | borrowShr _ | left _ _ | right _ _ | pair _ _ _ => cases hv
  | sym hplain _ _ _ =>
    subst hv; simp [Val.isPlainVal] at hplain
  | loanShr_keep hinner =>
    injection hv with _ hw; subst hw
    subst hvf
    cases hinner <;> exact False.elim (hnot _ _ rfl)
  | loanShr_fresh hinner =>
    injection hv with _ hw; subst hw
    injection hvf with _ hwf; subst hwf
    exact ⟨u_k, .here, splits, rfl, hinner, List.Sublist.refl _⟩
  | @loanShr_split_keep ℓ_a ℓ_r _ v1_k _ splits_w hinner =>
    injection hv with _ hw; subst hw
    injection hvf with _ hwf; subst hwf
    exact ⟨v1_k, .step .here .loanShr, splits_w, rfl, hinner, List.Sublist.cons _ (List.Sublist.refl _)⟩
  | @loanShr_split_fresh ℓ_a ℓ_r _ v1_k _ splits_w hinner =>
    injection hv with _ hw; subst hw
    injection hvf with _ hwf; subst hwf
    exact ⟨v1_k, .step .here .loanShr, splits_w, rfl, hinner, List.Sublist.cons _ (List.Sublist.refl _)⟩

theorem SharedReborrowVal.loanShr_inv_keep {Ω : State} {ℓ_l ℓ_b : Loan} {w_l w_k u_f : Val}
    {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω (.loanShr ℓ_l w_l) (.loanShr ℓ_b w_k) u_f splits)
    (hnot : ∀ ℓ w, w_l ≠ .loanShr ℓ w) :
    ∃ w_f vh_step splits_w,
      u_f.lookup vh_step = some w_f ∧
      SharedReborrowVal Ω w_l w_k w_f splits_w ∧
      splits_w.Sublist splits := by
  generalize hv : Val.loanShr ℓ_l w_l = v₀ at h
  generalize hvk : Val.loanShr ℓ_b w_k = vk₀ at h
  cases h with
  | lit _ | borrowShr _ | left _ _ | right _ _ | pair _ _ _ => cases hv
  | sym hplain _ _ _ =>
    subst hv; simp [Val.isPlainVal] at hplain
  | loanShr_keep hinner =>
    injection hv with _ hw; subst hw
    injection hvk with _ hwk; subst hwk
    exact ⟨u_f, .here, splits, rfl, hinner, List.Sublist.refl _⟩
  | loanShr_fresh hinner =>
    injection hv with _ hw; subst hw
    subst hvk
    cases hinner <;> exact False.elim (hnot _ _ rfl)
  | @loanShr_split_keep ℓ_a ℓ_r _ _ v1_f splits_w hinner =>
    injection hv with _ hw; subst hw
    injection hvk with _ hwk; subst hwk
    exact ⟨v1_f, .step .here .loanShr, splits_w, rfl, hinner, List.Sublist.cons _ (List.Sublist.refl _)⟩
  | @loanShr_split_fresh ℓ_a ℓ_r _ _ v1_f splits_w hinner =>
    injection hv with _ hw; subst hw
    injection hvk with _ hwk; subst hwk
    exact ⟨v1_f, .step .here .loanShr, splits_w, rfl, hinner, List.Sublist.cons _ (List.Sublist.refl _)⟩

theorem SharedReborrowVal.path_fresh_via_inner_loanShr {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)}
    (hreb : SharedReborrowVal Ω v v_k v_f splits)
    (hns : v.noStackedLoanShr = Bool.true)
    {vh₀ vh : ValHole} {ℓ_b : Loan} {w_f u_f : Val}
    (hlook₀_f : v_f.lookup vh₀ = some (.loanShr ℓ_b w_f))
    (hlook_vh : w_f.lookup vh = some u_f) :
    ∃ vh₀_l ℓ_l w_l vh₁_l ks u_l u_k vh_k splits_u,
      v.lookup vh₀_l = some (.loanShr ℓ_l w_l) ∧
      ℓ_l ∈ v.allLoansShr ∧
      ((ℓ_l = ℓ_b ∧ ℓ_b ∈ v.allLoansShr) ∨ (ℓ_l, ℓ_b) ∈ splits) ∧
      Val.PathLift w_l w_f vh vh₁_l ∧
      v.lookup ((vh₀_l.step .loanShr).append vh₁_l) = some (Val.wrapLoansShr ks u_l) ∧
      v_k.lookup vh_k = some (Val.wrapLoansShr ks u_k) ∧
      SharedReborrowVal Ω u_l u_k u_f splits_u ∧
      splits_u.Sublist splits ∧
      ((∃ ℓ w, u_l = .loanShr ℓ w) ↔ (∃ ℓ' w', u_f = .loanShr ℓ' w')) ∧
      (ks = [] ∨ ∃ ℓ_a, ks = [ℓ_a] ∧ ∀ ℓ w, u_l ≠ .loanShr ℓ w) ∧
      (∀ ℓ_r w_f', u_f = .loanShr ℓ_r w_f' →
        ks = [] ∧
        ∃ ℓ_l' w_l',
          u_l = .loanShr ℓ_l' w_l' ∧
          ℓ_l' ∈ v.allLoansShr ∧
          ((ℓ_l' = ℓ_r ∧ ℓ_r ∈ v.allLoansShr) ∨ (ℓ_l', ℓ_r) ∈ splits) ∧
          ((∀ p ∈ splits, p.2 ∉ v.allLoansShr) →
            (ℓ_l' = ℓ_r ∧ (∀ p ∈ splits, ℓ_r ≠ p.2)) ∨ (ℓ_l', ℓ_r) ∈ splits)) := by
  obtain ⟨vh₀_l, ks₀, u₀_l, u₀_k, vh₀_k, splits₀, _, hl_v₀, hl_k₀, hreb₀, hsub₀, _, _, hloan₀⟩ :=
    hreb.path_fresh hlook₀_f
  obtain ⟨hks₀, ℓ_l, w_l, rfl, hmem_ℓ, hsp_ℓ, _⟩ := hloan₀ ℓ_b w_f rfl
  have hks_nil := hks₀ hns
  subst hks_nil
  simp only [Val.wrapLoansShr_nil] at hl_v₀ hl_k₀
  have hns_loan : (Val.loanShr ℓ_l w_l).noStackedLoanShr = Bool.true :=
    Val.noStackedLoanShr_of_lookup hns hl_v₀
  simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns_loan
  have hnot_wl : ∀ ℓ w, w_l ≠ .loanShr ℓ w :=
    Val.outerLoanShr?_isNone_iff.mp hns_loan.1
  obtain ⟨w_k, vh_step, splits_w, hl_wk, hreb_w, hsub_w⟩ :=
    hreb₀.loanShr_inv_fresh hnot_wl
  have hsub_w_all : splits_w.Sublist splits := hsub_w.trans hsub₀
  obtain ⟨vh₁_l, ks, u_l, u_k, vh₁_k, splits_u, hpl₁, hl_w₁, hl_k₁, hreb_u, hsub_u, hiff, hks_cases, hloan₁⟩ :=
    hreb_w.path_fresh hlook_vh
  have hsub_wl : ∀ {ℓ : Loan}, ℓ ∈ w_l.allLoansShr → ℓ ∈ v.allLoansShr := by
    intro ℓ hm
    exact Val.allLoansShr_subset_of_lookup hl_v₀ (by simp [Val.allLoansShr, hm])
  refine ⟨vh₀_l, ℓ_l, w_l, vh₁_l, ks, u_l, u_k, (vh₀_k.append vh_step).append vh₁_k, splits_u,
    hl_v₀, hmem_ℓ, hsp_ℓ, hpl₁, ?_, ?_, hreb_u, hsub_u.trans hsub_w_all, hiff, hks_cases hns_loan.2, ?_⟩
  · rw [Val.lookup_append]; simp [Val.lookup, hl_v₀, hl_w₁]
  · rw [Val.lookup_append, Val.lookup_append, hl_k₀]; simp [hl_wk, hl_k₁]
  · intro ℓ_r w_f' hu_f
    obtain ⟨hks_fn, ℓ_l', w_l', hu_l', hmem', hsp', _⟩ := hloan₁ ℓ_r w_f' hu_f
    have hmem_v : ℓ_l' ∈ v.allLoansShr := hsub_wl hmem'
    have hsp_v : (ℓ_l' = ℓ_r ∧ ℓ_r ∈ v.allLoansShr) ∨ (ℓ_l', ℓ_r) ∈ splits := by
      rcases hsp' with ⟨rfl, hmr⟩ | hsp'
      · exact Or.inl ⟨rfl, hsub_wl hmr⟩
      · exact Or.inr (hsub_w_all.subset hsp')
    refine ⟨hks_fn hns_loan.2, ℓ_l', w_l', hu_l', hmem_v, hsp_v, ?_⟩
    intro hfresh
    rcases hsp_v with ⟨rfl, hmr⟩ | hsp_v
    · exact Or.inl ⟨rfl, fun p hp hEq => hfresh p hp (hEq ▸ hmr)⟩
    · exact Or.inr hsp_v

theorem SharedReborrowVal.path_keep_via_inner_loanShr {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)}
    (hreb : SharedReborrowVal Ω v v_k v_f splits)
    (hns : v.noStackedLoanShr = Bool.true)
    {vh₀ vh : ValHole} {ℓ_b : Loan} {w_k u_k : Val}
    (hlook₀_k : v_k.lookup vh₀ = some (.loanShr ℓ_b w_k))
    (hlook_vh : w_k.lookup vh = some u_k) :
    ∃ vh₀_l ℓ_l w_l vh₁_l fs u_l,
      v.lookup vh₀_l = some (.loanShr ℓ_l w_l) ∧
      ℓ_l ∈ v.allLoansShr ∧
      ((ℓ_l = ℓ_b ∧ ℓ_b ∈ v.allLoansShr) ∨ (ℓ_l, ℓ_b) ∈ splits) ∧
      Val.PathLift w_l w_k vh vh₁_l ∧
      v.lookup ((vh₀_l.step .loanShr).append vh₁_l) = some (Val.wrapLoansShr fs u_l) ∧
      ((∃ u_f vh_f splits_u,
          v_f.lookup vh_f = some (Val.wrapLoansShr fs u_f) ∧
          SharedReborrowVal Ω u_l u_k u_f splits_u ∧
          splits_u.Sublist splits) ∨
       (fs = [] ∧ u_l = u_k ∧ u_l.isPlainVal = Bool.true)) ∧
      ((∃ ℓ w, u_l = .loanShr ℓ w) ↔ (∃ ℓ' w', u_k = .loanShr ℓ' w')) ∧
      (fs = [] ∨ ∃ ℓ_a, fs = [ℓ_a] ∧ ∀ ℓ w, u_l ≠ .loanShr ℓ w) ∧
      (∀ ℓ_r w_k', u_k = .loanShr ℓ_r w_k' →
        fs = [] ∧
        ∃ ℓ_l' w_l',
          u_l = .loanShr ℓ_l' w_l' ∧
          ℓ_l' ∈ v.allLoansShr ∧
          ((ℓ_l' = ℓ_r ∧ ℓ_r ∈ v.allLoansShr) ∨ (ℓ_l', ℓ_r) ∈ splits) ∧
          ((∀ p ∈ splits, p.2 ∉ v.allLoansShr) →
            (ℓ_l' = ℓ_r ∧ (∀ p ∈ splits, ℓ_r ≠ p.2)) ∨ (ℓ_l', ℓ_r) ∈ splits)) := by
  obtain ⟨vh₀_l, fs₀, u₀_l, _, hl_v₀, hrel₀_f, _, _, hloan₀⟩ :=
    hreb.path_keep hlook₀_k
  obtain ⟨hfs₀, ℓ_l, w_l, rfl, hmem_ℓ, hsp_ℓ, _⟩ := hloan₀ ℓ_b w_k rfl
  have hfs_nil := hfs₀ hns
  subst hfs_nil
  simp only [Val.wrapLoansShr_nil] at hl_v₀ hrel₀_f
  rcases hrel₀_f with ⟨u₀_f, vh₀_f, splits₀, hl_f₀, hreb₀, hsub₀⟩ | ⟨_, _, hplain_bad⟩
  · have hns_loan : (Val.loanShr ℓ_l w_l).noStackedLoanShr = Bool.true :=
      Val.noStackedLoanShr_of_lookup hns hl_v₀
    simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns_loan
    have hnot_wl : ∀ ℓ w, w_l ≠ .loanShr ℓ w :=
      Val.outerLoanShr?_isNone_iff.mp hns_loan.1
    obtain ⟨w_f, vh_step, splits_w, hl_wf, hreb_w, hsub_w⟩ :=
      hreb₀.loanShr_inv_keep hnot_wl
    have hsub_w_all : splits_w.Sublist splits := hsub_w.trans hsub₀
    obtain ⟨vh₁_l, fs, u_l, hpl₁, hl_w₁, hrel₁_f, hiff, hfs_cases, hloan₁⟩ :=
      hreb_w.path_keep hlook_vh
    have hsub_wl : ∀ {ℓ : Loan}, ℓ ∈ w_l.allLoansShr → ℓ ∈ v.allLoansShr := by
      intro ℓ hm
      exact Val.allLoansShr_subset_of_lookup hl_v₀ (by simp [Val.allLoansShr, hm])
    refine ⟨vh₀_l, ℓ_l, w_l, vh₁_l, fs, u_l, hl_v₀, hmem_ℓ, hsp_ℓ, hpl₁, ?_, ?_,
      hiff, hfs_cases hns_loan.2, ?_⟩
    · rw [Val.lookup_append]; simp [Val.lookup, hl_v₀, hl_w₁]
    · rcases hrel₁_f with ⟨u_f, vh₁_f, splits_u, hl_f₁, hreb_u, hsub_u⟩ | hplain
      · refine Or.inl ⟨u_f, (vh₀_f.append vh_step).append vh₁_f, splits_u, ?_, hreb_u, hsub_u.trans hsub_w_all⟩
        rw [Val.lookup_append, Val.lookup_append, hl_f₀]; simp [hl_wf, hl_f₁]
      · exact Or.inr hplain
    · intro ℓ_r w_k' hu_k
      obtain ⟨hfs_fn, ℓ_l', w_l', hu_l', hmem', hsp', _⟩ := hloan₁ ℓ_r w_k' hu_k
      have hmem_v : ℓ_l' ∈ v.allLoansShr := hsub_wl hmem'
      have hsp_v : (ℓ_l' = ℓ_r ∧ ℓ_r ∈ v.allLoansShr) ∨ (ℓ_l', ℓ_r) ∈ splits := by
        rcases hsp' with ⟨rfl, hmr⟩ | hsp'
        · exact Or.inl ⟨rfl, hsub_wl hmr⟩
        · exact Or.inr (hsub_w_all.subset hsp')
      refine ⟨hfs_fn hns_loan.2, ℓ_l', w_l', hu_l', hmem_v, hsp_v, ?_⟩
      intro hfresh
      rcases hsp_v with ⟨rfl, hmr⟩ | hsp_v
      · exact Or.inl ⟨rfl, fun p hp hEq => hfresh p hp (hEq ▸ hmr)⟩
      · exact Or.inr hsp_v
  · simp [Val.isPlainVal] at hplain_bad

end LeanDev.LLBCSharp
