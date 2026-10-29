/-
  Preservation of the Refinement Relation `StateRel` (`≤`) under `LLBC+` State Reorganization
  (Lemma C.3 of arXiv:2404.02680).
-/
import LeanDev.LLBCSharp.HoleLemmas
import LeanDev.LLBCSharp.Simulation

namespace LeanDev.LLBCSharp

/-! ## Section 1: Value, Hole, and `StateRel` Helper Lemmas -/

theorem List.set_eq_self_of_getElem? {α : Type _} {l : List α} {idx : Nat} {v : α}
    (h : l[idx]? = some v) : l.set idx v = l := by
  induction l generalizing idx with
  | nil => simp at h
  | cons hd tl ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      rfl
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      simp [List.set, ih h]

/-- If `h.insideAbs = Bool.true`, then `h = (Hole.abs absId idx).append vh` for some `absId, idx, vh`. -/
theorem Hole.exists_abs_append_of_insideAbs_true {h : Hole} (hin : h.insideAbs = Bool.true) :
    ∃ absId idx vh, h = (Hole.abs absId idx).append vh := by
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  cases hr : h.root with
  | id i =>
    have hfalse := Hole.insideAbs_eq_false_of_root_id hr
    rw [hin] at hfalse
    contradiction
  | abs absId idx =>
    rw [hr] at h_eq
    exact ⟨absId, idx, vh, h_eq⟩

/-- Updating a hole `h` in `Ω` with the value `v` already at `h` yields a state `Ω'`
    satisfying `StateRel Ω Ω'` (when `h.UniqueAbsIn Ω` holds). -/
theorem StateRel.of_update_self {Ω Ω' : State} {h : Hole} {v : Val}
    (hlook : Ω.lookup h = some v) (hupd : Ω.update h v = some Ω')
    (huniq : h.UniqueAbsIn Ω := by
      first | trivial | decide | assumption | (apply Hole.uniqueAbsIn_of_insideAbs_false; assumption)) :
    StateRel Ω Ω' := by
  rw [State.update_self_of_lookup_uniqueAbsIn huniq hlook] at hupd
  injection hupd with hEq
  subst hEq
  exact StateRel.refl Ω

/-- Renaming a fresh symbolic value inside a mutable borrow bound to an anonymous variable `_u`:
    `StateRel (Ω.set (.unnamed u) (.borrowMut ℓ (.sym σ₁ τ))) (Ω.set (.unnamed u) (.borrowMut ℓ (.sym σ₂ τ)))`
    when `σ₂` is fresh in `Ω.set (.unnamed u) (.borrowMut ℓ (.sym σ₁ τ))`. -/
theorem StateRel.rename_mutBorrow_sym {Ω : State} {u : Unnamed} {ℓ : Loan} {σ₁ σ₂ : SymId} {τ : Ty}
    (hfresh : (Ω.set (.unnamed u) (.borrowMut ℓ (.sym σ₁ τ))).FreshSym σ₂) :
    StateRel (Ω.set (.unnamed u) (.borrowMut ℓ (.sym σ₁ τ)))
      (Ω.set (.unnamed u) (.borrowMut ℓ (.sym σ₂ τ))) := by
  have hlook : (Ω.set (.unnamed u) (.borrowMut ℓ (.sym σ₁ τ))).lookup (.step (.id (.unnamed u)) .borrowMut) =
      some (.sym σ₁ τ) := by
    simp [State.lookup]
  have hupd : (Ω.set (.unnamed u) (.borrowMut ℓ (.sym σ₁ τ))).update (.step (.id (.unnamed u)) .borrowMut)
      (.sym σ₂ τ) = some (Ω.set (.unnamed u) (.borrowMut ℓ (.sym σ₂ τ))) := by
    simp [State.update, State.lookup, State.set_set_self]
  exact StateRel.toSymbolic hlook rfl hfresh hupd rfl

/-! ### Value Predicate Lemmas under `Val.lookup` and `Val.update` -/

namespace Val

theorem isPlainVal_of_lookup {v u : Val} {vh : ValHole}
    (hv : v.isPlainVal = Bool.true) (hlook : v.lookup vh = some u) :
    u.isPlainVal = Bool.true := by
  induction vh generalizing u with
  | here =>
    simp [lookup] at hlook
    subst hlook; exact hv
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have hp := ih hpair; simp [isPlainVal] at hp; exact hp.1
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have hp := ih hpair; simp [isPlainVal] at hp; exact hp.2
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; cases hlook
      have hp := ih hleft; simp [isPlainVal] at hp; exact hp
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; cases hlook
      have hp := ih hright; simp [isPlainVal] at hp; exact hp
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor
      have hp := ih hbor; simp [isPlainVal] at hp
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan
      have hp := ih hloan; simp [isPlainVal] at hp

theorem isPlainVal_update {v w v' : Val} {vh : ValHole}
    (hv : v.isPlainVal = Bool.true) (hw : w.isPlainVal = Bool.true)
    (hupd : v.update vh w = some v') :
    v'.isPlainVal = Bool.true := by
  induction vh generalizing w v' with
  | here =>
    simp [update] at hupd
    subst hupd; exact hw
  | step vh δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := isPlainVal_of_lookup hv hpair
      simp [isPlainVal] at hp
      exact ih (by simp [isPlainVal, hw, hp.2]) hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := isPlainVal_of_lookup hv hpair
      simp [isPlainVal] at hp
      exact ih (by simp [isPlainVal, hp.1, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [isPlainVal, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [isPlainVal, hw]) hupd
    · split at hupd <;> try contradiction
      rename_i ℓ v₀ hbor
      have hp := isPlainVal_of_lookup hv hbor
      simp [isPlainVal] at hp
    · split at hupd <;> try contradiction
      rename_i ℓ v₀ hloan
      have hp := isPlainVal_of_lookup hv hloan
      simp [isPlainVal] at hp

theorem hasNoLoansOrBorrows_of_lookup {v u : Val} {vh : ValHole}
    (hv : v.hasNoLoansOrBorrows = Bool.true) (hlook : v.lookup vh = some u) :
    u.hasNoLoansOrBorrows = Bool.true := by
  induction vh generalizing u with
  | here =>
    simp [lookup] at hlook
    subst hlook; exact hv
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have hp := ih hpair; simp [hasNoLoansOrBorrows] at hp; exact hp.1
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have hp := ih hpair; simp [hasNoLoansOrBorrows] at hp; exact hp.2
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; cases hlook
      have hp := ih hleft; simp [hasNoLoansOrBorrows] at hp; exact hp
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; cases hlook
      have hp := ih hright; simp [hasNoLoansOrBorrows] at hp; exact hp
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor
      have hp := ih hbor; simp [hasNoLoansOrBorrows] at hp
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan
      have hp := ih hloan; simp [hasNoLoansOrBorrows] at hp

theorem hasNoLoansOrBorrows_update {v w v' : Val} {vh : ValHole}
    (hv : v.hasNoLoansOrBorrows = Bool.true) (hw : w.hasNoLoansOrBorrows = Bool.true)
    (hupd : v.update vh w = some v') :
    v'.hasNoLoansOrBorrows = Bool.true := by
  induction vh generalizing w v' with
  | here =>
    simp [update] at hupd
    subst hupd; exact hw
  | step vh δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := hasNoLoansOrBorrows_of_lookup hv hpair
      simp [hasNoLoansOrBorrows] at hp
      exact ih (by simp [hasNoLoansOrBorrows, hw, hp.2]) hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := hasNoLoansOrBorrows_of_lookup hv hpair
      simp [hasNoLoansOrBorrows] at hp
      exact ih (by simp [hasNoLoansOrBorrows, hp.1, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [hasNoLoansOrBorrows, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [hasNoLoansOrBorrows, hw]) hupd
    · split at hupd <;> try contradiction
      rename_i ℓ v₀ hbor
      have hp := hasNoLoansOrBorrows_of_lookup hv hbor
      simp [hasNoLoansOrBorrows] at hp
    · split at hupd <;> try contradiction
      rename_i ℓ v₀ hloan
      have hp := hasNoLoansOrBorrows_of_lookup hv hloan
      simp [hasNoLoansOrBorrows] at hp

theorem canEndMutBor_of_lookup {v u : Val} {vh : ValHole}
    (hv : v.canEndMutBor = Bool.true) (hlook : v.lookup vh = some u) :
    u.canEndMutBor = Bool.true := by
  induction vh generalizing u with
  | here =>
    simp [lookup] at hlook
    subst hlook; exact hv
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have hp := ih hpair; simp [canEndMutBor] at hp; exact hp.1
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have hp := ih hpair; simp [canEndMutBor] at hp; exact hp.2
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; cases hlook
      have hp := ih hleft; simp [canEndMutBor] at hp; exact hp
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; cases hlook
      have hp := ih hright; simp [canEndMutBor] at hp; exact hp
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor; cases hlook
      have hp := ih hbor; simp [canEndMutBor] at hp; exact hp
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan
      have hp := ih hloan; simp [canEndMutBor] at hp

theorem canEndMutBor_update {v w v' : Val} {vh : ValHole}
    (hv : v.canEndMutBor = Bool.true) (hw : w.canEndMutBor = Bool.true)
    (hupd : v.update vh w = some v') :
    v'.canEndMutBor = Bool.true := by
  induction vh generalizing w v' with
  | here =>
    simp [update] at hupd
    subst hupd; exact hw
  | step vh δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := canEndMutBor_of_lookup hv hpair
      simp [canEndMutBor] at hp
      exact ih (by simp [canEndMutBor, hw, hp.2]) hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := canEndMutBor_of_lookup hv hpair
      simp [canEndMutBor] at hp
      exact ih (by simp [canEndMutBor, hp.1, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [canEndMutBor, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [canEndMutBor, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [canEndMutBor, hw]) hupd
    · split at hupd <;> try contradiction
      rename_i ℓ v₀ hloan
      have hp := canEndMutBor_of_lookup hv hloan
      simp [canEndMutBor] at hp

theorem update_prepend (v : Val) (δ₀ : ValStep) (vh : ValHole) (w : Val) :
    v.update (Hole.ValHole.prepend δ₀ vh) w =
      match δ₀, v with
      | .fst, .pair v₀ v₁ => (v₀.update vh w).map (fun v₀' => .pair v₀' v₁)
      | .snd, .pair v₀ v₁ => (v₁.update vh w).map (fun v₁' => .pair v₀ v₁')
      | .left, .left v₀ τ₁ => (v₀.update vh w).map (fun v₀' => .left v₀' τ₁)
      | .right, .right v₀ τ₀ => (v₀.update vh w).map (fun v₀' => .right v₀' τ₀)
      | .borrowMut, .borrowMut ℓ v₀ => (v₀.update vh w).map (fun v₀' => .borrowMut ℓ v₀')
      | .loanShr, .loanShr ℓ v₀ => (v₀.update vh w).map (fun v₀' => .loanShr ℓ v₀')
      | _, _ => none := by
  induction vh generalizing w with
  | here =>
    cases δ₀ <;> cases v <;> rfl
  | step vh δ ih =>
    cases δ <;> simp only [Hole.ValHole.prepend, update, lookup_prepend] <;>
      cases δ₀ <;> cases v <;> simp only [lookup, Option.bind] <;>
      (try rfl) <;>
      (split <;> simp [ih])

theorem hasOuterLoan_false_update {v w v' : Val} {vh : ValHole}
    (hv : v.hasOuterLoan = Bool.false) (hw : w.hasOuterLoan = Bool.false)
    (hupd : v.update vh w = some v') :
    v'.hasOuterLoan = Bool.false := by
  induction v generalizing vh v' with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [update] at hupd; subst hupd; exact hw
    · rw [update_prepend] at hupd; cases δ₀ <;> simp at hupd
  | loanShr _ _ =>
    simp [hasOuterLoan] at hv
  | borrowMut ℓ v₀ _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [update] at hupd; subst hupd; exact hw
    · rw [update_prepend] at hupd
      cases δ₀ <;> simp at hupd
      obtain ⟨v₀', _, rfl⟩ := hupd
      rfl
  | left v₀ τ₁ ih =>
    simp [hasOuterLoan] at hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [update] at hupd; subst hupd; exact hw
    · rw [update_prepend] at hupd
      cases δ₀ <;> simp at hupd
      obtain ⟨v₀', hupd₀, rfl⟩ := hupd
      simp [hasOuterLoan, ih hv hupd₀]
  | right v₀ τ₀ ih =>
    simp [hasOuterLoan] at hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [update] at hupd; subst hupd; exact hw
    · rw [update_prepend] at hupd
      cases δ₀ <;> simp at hupd
      obtain ⟨v₀', hupd₀, rfl⟩ := hupd
      simp [hasOuterLoan, ih hv hupd₀]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [hasOuterLoan, Bool.or_eq_false_iff] at hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [update] at hupd; subst hupd; exact hw
    · rw [update_prepend] at hupd
      cases δ₀ <;> simp at hupd
      · obtain ⟨v₀', hupd₀, rfl⟩ := hupd
        simp [hasOuterLoan, ih₀ hv.1 hupd₀, hv.2]
      · obtain ⟨v₁', hupd₁, rfl⟩ := hupd
        simp [hasOuterLoan, hv.1, ih₁ hv.2 hupd₁]

theorem containsLoan_of_lookup {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hcon : u.containsLoan ℓ = Bool.true) :
    v.containsLoan ℓ = Bool.true := by
  induction vh generalizing u with
  | here =>
    simp [lookup] at hlook
    subst hlook; exact hcon
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      exact ih hpair (by simp [containsLoan, hcon])
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      exact ih hpair (by simp [containsLoan, hcon])
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; cases hlook
      exact ih hleft hcon
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; cases hlook
      exact ih hright hcon
    · split at hlook <;> try contradiction
      rename_i ℓ₀ v₀ hbor; cases hlook
      exact ih hbor (by simp [containsLoan, hcon])
    · split at hlook <;> try contradiction
      rename_i ℓ₀ v₀ hloan; cases hlook
      exact ih hloan (by simp [containsLoan, hcon])

theorem containsSym_of_lookup {v u : Val} {vh : ValHole} {σ : SymId}
    (hlook : v.lookup vh = some u) (hcon : u.containsSym σ = Bool.true) :
    v.containsSym σ = Bool.true := by
  induction vh generalizing u with
  | here =>
    simp [lookup] at hlook
    subst hlook; exact hcon
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      exact ih hpair (by simp [containsSym, hcon])
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      exact ih hpair (by simp [containsSym, hcon])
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

theorem containsBorrowShrRes_of_lookup {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hcon : u.containsBorrowShrRes ℓ = Bool.true) :
    v.containsBorrowShrRes ℓ = Bool.true := by
  induction vh generalizing u with
  | here =>
    simp [lookup] at hlook
    subst hlook; exact hcon
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      exact ih hpair (by simp [containsBorrowShrRes, hcon])
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      exact ih hpair (by simp [containsBorrowShrRes, hcon])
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

theorem containsLoan_of_update {v w v' : Val} {vh : ValHole} {ℓ : Loan}
    (hupd : v.update vh w = some v') (hcon : v'.containsLoan ℓ = Bool.true) :
    v.containsLoan ℓ = Bool.true ∨ w.containsLoan ℓ = Bool.true := by
  induction vh generalizing w v' with
  | here =>
    simp [update] at hupd
    subst hupd; exact Or.inr hcon
  | step vh δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      rcases ih hupd hcon with hv | hw
      · exact Or.inl hv
      · simp only [containsLoan, Bool.or_eq_true] at hw
        rcases hw with hw | hv₁
        · exact Or.inr hw
        · exact Or.inl (containsLoan_of_lookup hpair (by simp [containsLoan, hv₁]))
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      rcases ih hupd hcon with hv | hw
      · exact Or.inl hv
      · simp only [containsLoan, Bool.or_eq_true] at hw
        rcases hw with hv₀ | hw
        · exact Or.inl (containsLoan_of_lookup hpair (by simp [containsLoan, hv₀]))
        · exact Or.inr hw
    · split at hupd <;> try contradiction
      simpa [containsLoan] using ih hupd hcon
    · split at hupd <;> try contradiction
      simpa [containsLoan] using ih hupd hcon
    · split at hupd <;> try contradiction
      rename_i ℓ₀ v₀ hbor
      rcases ih hupd hcon with hv | hw
      · exact Or.inl hv
      · simp only [containsLoan, Bool.or_eq_true] at hw
        rcases hw with hℓ₀ | hw
        · exact Or.inl (containsLoan_of_lookup hbor (by simp [containsLoan, hℓ₀]))
        · exact Or.inr hw
    · split at hupd <;> try contradiction
      rename_i ℓ₀ v₀ hloan
      rcases ih hupd hcon with hv | hw
      · exact Or.inl hv
      · simp only [containsLoan, Bool.or_eq_true] at hw
        rcases hw with hℓ₀ | hw
        · exact Or.inl (containsLoan_of_lookup hloan (by simp [containsLoan, hℓ₀]))
        · exact Or.inr hw

theorem containsSym_of_update {v w v' : Val} {vh : ValHole} {σ : SymId}
    (hupd : v.update vh w = some v') (hcon : v'.containsSym σ = Bool.true) :
    v.containsSym σ = Bool.true ∨ w.containsSym σ = Bool.true := by
  induction vh generalizing w v' with
  | here =>
    simp [update] at hupd
    subst hupd; exact Or.inr hcon
  | step vh δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      rcases ih hupd hcon with hv | hw
      · exact Or.inl hv
      · simp only [containsSym, Bool.or_eq_true] at hw
        rcases hw with hw | hv₁
        · exact Or.inr hw
        · exact Or.inl (containsSym_of_lookup hpair (by simp [containsSym, hv₁]))
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      rcases ih hupd hcon with hv | hw
      · exact Or.inl hv
      · simp only [containsSym, Bool.or_eq_true] at hw
        rcases hw with hv₀ | hw
        · exact Or.inl (containsSym_of_lookup hpair (by simp [containsSym, hv₀]))
        · exact Or.inr hw
    · split at hupd <;> try contradiction
      simpa [containsSym] using ih hupd hcon
    · split at hupd <;> try contradiction
      simpa [containsSym] using ih hupd hcon
    · split at hupd <;> try contradiction
      simpa [containsSym] using ih hupd hcon
    · split at hupd <;> try contradiction
      simpa [containsSym] using ih hupd hcon

theorem containsBorrowShrRes_of_update {v w v' : Val} {vh : ValHole} {ℓ : Loan}
    (hupd : v.update vh w = some v') (hcon : v'.containsBorrowShrRes ℓ = Bool.true) :
    v.containsBorrowShrRes ℓ = Bool.true ∨ w.containsBorrowShrRes ℓ = Bool.true := by
  induction vh generalizing w v' with
  | here =>
    simp [update] at hupd
    subst hupd; exact Or.inr hcon
  | step vh δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      rcases ih hupd hcon with hv | hw
      · exact Or.inl hv
      · simp only [containsBorrowShrRes, Bool.or_eq_true] at hw
        rcases hw with hw | hv₁
        · exact Or.inr hw
        · exact Or.inl (containsBorrowShrRes_of_lookup hpair (by simp [containsBorrowShrRes, hv₁]))
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      rcases ih hupd hcon with hv | hw
      · exact Or.inl hv
      · simp only [containsBorrowShrRes, Bool.or_eq_true] at hw
        rcases hw with hv₀ | hw
        · exact Or.inl (containsBorrowShrRes_of_lookup hpair (by simp [containsBorrowShrRes, hv₀]))
        · exact Or.inr hw
    · split at hupd <;> try contradiction
      simpa [containsBorrowShrRes] using ih hupd hcon
    · split at hupd <;> try contradiction
      simpa [containsBorrowShrRes] using ih hupd hcon
    · split at hupd <;> try contradiction
      simpa [containsBorrowShrRes] using ih hupd hcon
    · split at hupd <;> try contradiction
      simpa [containsBorrowShrRes] using ih hupd hcon

theorem containsBorrowShrRes_of_lookup_false_update {v u w v' : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hupd : v.update vh w = some v')
    (hu : u.containsBorrowShrRes ℓ = Bool.false)
    (hv : v.containsBorrowShrRes ℓ = Bool.true) :
    v'.containsBorrowShrRes ℓ = Bool.true := by
  induction vh generalizing u w v' with
  | here =>
    simp [lookup] at hlook
    subst hlook
    rw [hu] at hv
    contradiction
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook <;> simp only [update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook; rw [hpair] at hupd
      by_cases hv₁ : v₁.containsBorrowShrRes ℓ = Bool.true
      · have hcon : (Val.pair w v₁).containsBorrowShrRes ℓ = Bool.true := by
          simp [containsBorrowShrRes, hv₁]
        exact containsBorrowShrRes_of_lookup (Val.lookup_of_update hupd) hcon
      · simp only [Bool.not_eq_true] at hv₁
        exact ih hpair hupd (by simp [containsBorrowShrRes, hu, hv₁])
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook; rw [hpair] at hupd
      by_cases hv₀ : v₀.containsBorrowShrRes ℓ = Bool.true
      · have hcon : (Val.pair v₀ w).containsBorrowShrRes ℓ = Bool.true := by
          simp [containsBorrowShrRes, hv₀]
        exact containsBorrowShrRes_of_lookup (Val.lookup_of_update hupd) hcon
      · simp only [Bool.not_eq_true] at hv₀
        exact ih hpair hupd (by simp [containsBorrowShrRes, hv₀, hu])
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; cases hlook; rw [hleft] at hupd
      exact ih hleft hupd (by simp [containsBorrowShrRes, hu])
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; cases hlook; rw [hright] at hupd
      exact ih hright hupd (by simp [containsBorrowShrRes, hu])
    · split at hlook <;> try contradiction
      rename_i ℓ₀ v₀ hbor; cases hlook; rw [hbor] at hupd
      exact ih hbor hupd (by simp [containsBorrowShrRes, hu])
    · split at hlook <;> try contradiction
      rename_i ℓ₀ v₀ hloan; cases hlook; rw [hloan] at hupd
      exact ih hloan hupd (by simp [containsBorrowShrRes, hu])

theorem containsLoan_of_lookup_false_update {v u w v' : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hupd : v.update vh w = some v')
    (hu : u.containsLoan ℓ = Bool.false)
    (hv : v.containsLoan ℓ = Bool.true) :
    v'.containsLoan ℓ = Bool.true := by
  induction vh generalizing u w v' with
  | here =>
    simp [lookup] at hlook
    subst hlook
    rw [hu] at hv
    contradiction
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook <;> simp only [update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook; rw [hpair] at hupd
      by_cases hv₁ : v₁.containsLoan ℓ = Bool.true
      · have hcon : (Val.pair w v₁).containsLoan ℓ = Bool.true := by
          simp [containsLoan, hv₁]
        exact containsLoan_of_lookup (Val.lookup_of_update hupd) hcon
      · simp only [Bool.not_eq_true] at hv₁
        exact ih hpair hupd (by simp [containsLoan, hu, hv₁])
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook; rw [hpair] at hupd
      by_cases hv₀ : v₀.containsLoan ℓ = Bool.true
      · have hcon : (Val.pair v₀ w).containsLoan ℓ = Bool.true := by
          simp [containsLoan, hv₀]
        exact containsLoan_of_lookup (Val.lookup_of_update hupd) hcon
      · simp only [Bool.not_eq_true] at hv₀
        exact ih hpair hupd (by simp [containsLoan, hv₀, hu])
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; cases hlook; rw [hleft] at hupd
      exact ih hleft hupd (by simp [containsLoan, hu])
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; cases hlook; rw [hright] at hupd
      exact ih hright hupd (by simp [containsLoan, hu])
    · split at hlook <;> try contradiction
      rename_i ℓ₀ v₀ hbor; cases hlook; rw [hbor] at hupd
      by_cases hℓ₀ : (ℓ == ℓ₀) = Bool.true
      · have hcon : (Val.borrowMut ℓ₀ w).containsLoan ℓ = Bool.true := by
          simp [containsLoan, hℓ₀]
        exact containsLoan_of_lookup (Val.lookup_of_update hupd) hcon
      · simp only [Bool.not_eq_true] at hℓ₀
        exact ih hbor hupd (by simp [containsLoan, hℓ₀, hu])
    · split at hlook <;> try contradiction
      rename_i ℓ₀ v₀ hloan; cases hlook; rw [hloan] at hupd
      by_cases hℓ₀ : (ℓ == ℓ₀) = Bool.true
      · have hcon : (Val.loanShr ℓ₀ w).containsLoan ℓ = Bool.true := by
          simp [containsLoan, hℓ₀]
        exact containsLoan_of_lookup (Val.lookup_of_update hupd) hcon
      · simp only [Bool.not_eq_true] at hℓ₀
        exact ih hloan hupd (by simp [containsLoan, hℓ₀, hu])

theorem containsSym_of_lookup_false_update {v u w v' : Val} {vh : ValHole} {σ : SymId}
    (hlook : v.lookup vh = some u) (hupd : v.update vh w = some v')
    (hu : u.containsSym σ = Bool.false)
    (hv : v.containsSym σ = Bool.true) :
    v'.containsSym σ = Bool.true := by
  induction vh generalizing u w v' with
  | here =>
    simp [lookup] at hlook
    subst hlook
    rw [hu] at hv
    contradiction
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook <;> simp only [update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook; rw [hpair] at hupd
      by_cases hv₁ : v₁.containsSym σ = Bool.true
      · have hcon : (Val.pair w v₁).containsSym σ = Bool.true := by
          simp [containsSym, hv₁]
        exact containsSym_of_lookup (Val.lookup_of_update hupd) hcon
      · simp only [Bool.not_eq_true] at hv₁
        exact ih hpair hupd (by simp [containsSym, hu, hv₁])
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook; rw [hpair] at hupd
      by_cases hv₀ : v₀.containsSym σ = Bool.true
      · have hcon : (Val.pair v₀ w).containsSym σ = Bool.true := by
          simp [containsSym, hv₀]
        exact containsSym_of_lookup (Val.lookup_of_update hupd) hcon
      · simp only [Bool.not_eq_true] at hv₀
        exact ih hpair hupd (by simp [containsSym, hv₀, hu])
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; cases hlook; rw [hleft] at hupd
      exact ih hleft hupd (by simp [containsSym, hu])
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; cases hlook; rw [hright] at hupd
      exact ih hright hupd (by simp [containsSym, hu])
    · split at hlook <;> try contradiction
      rename_i ℓ₀ v₀ hbor; cases hlook; rw [hbor] at hupd
      exact ih hbor hupd (by simp [containsSym, hu])
    · split at hlook <;> try contradiction
      rename_i ℓ₀ v₀ hloan; cases hlook; rw [hloan] at hupd
      exact ih hloan hupd (by simp [containsSym, hu])

end Val

/-! ### State-Level Lookup/Update Lemmas for `FreshLoan`, `FreshSym`, `FreshAbsId`, and `containsBorrowShrRes` -/

namespace State

theorem mem_abs_of_findAbs? {Ω : State} {absId : AbsId} {A : RegionAbs}
    (hA : Ω.findAbs? absId = some A) : A ∈ Ω.abs ∧ A.absId = absId := by
  simp only [findAbs?] at hA
  exact ⟨List.mem_of_find?_eq_some hA,
    eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == absId) hA)⟩

theorem containsLoan_of_lookup {Ω : State} {h : Hole} {u : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some u) (hcon : u.containsLoan ℓ = Bool.true) :
    Ω.containsLoan ℓ := by
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  rw [h_eq] at hlook
  cases hlook₀ : Ω.lookup (Hole.ofRoot h.root) with
  | none =>
    rw [lookup_append_none hlook₀] at hlook
    contradiction
  | some v₀ =>
    rw [lookup_append hlook₀] at hlook
    have hcon₀ := Val.containsLoan_of_lookup hlook hcon
    cases hr : h.root with
    | id id =>
      rw [hr] at hlook₀
      exact Or.inl ⟨id, v₀, hlook₀, hcon₀⟩
    | abs absId idx =>
      rw [hr] at hlook₀
      simp only [Hole.ofRoot, lookup] at hlook₀
      cases hA : Ω.findAbs? absId with
      | none => simp [hA] at hlook₀
      | some A =>
        simp only [hA] at hlook₀
        have hmem_v₀ : v₀ ∈ A.vals := List.mem_of_getElem? hlook₀
        have ⟨hmem_A, _⟩ := mem_abs_of_findAbs? hA
        exact Or.inr ⟨A, hmem_A, List.any_eq_true.mpr ⟨v₀, hmem_v₀, hcon₀⟩⟩

theorem containsSym_of_lookup {Ω : State} {h : Hole} {u : Val} {σ : SymId}
    (hlook : Ω.lookup h = some u) (hcon : u.containsSym σ = Bool.true) :
    Ω.containsSym σ := by
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  rw [h_eq] at hlook
  cases hlook₀ : Ω.lookup (Hole.ofRoot h.root) with
  | none =>
    rw [lookup_append_none hlook₀] at hlook
    contradiction
  | some v₀ =>
    rw [lookup_append hlook₀] at hlook
    have hcon₀ := Val.containsSym_of_lookup hlook hcon
    cases hr : h.root with
    | id id =>
      rw [hr] at hlook₀
      exact Or.inl ⟨id, v₀, hlook₀, hcon₀⟩
    | abs absId idx =>
      rw [hr] at hlook₀
      simp only [Hole.ofRoot, lookup] at hlook₀
      cases hA : Ω.findAbs? absId with
      | none => simp [hA] at hlook₀
      | some A =>
        simp only [hA] at hlook₀
        have hmem_v₀ : v₀ ∈ A.vals := List.mem_of_getElem? hlook₀
        have ⟨hmem_A, _⟩ := mem_abs_of_findAbs? hA
        exact Or.inr ⟨A, hmem_A, List.any_eq_true.mpr ⟨v₀, hmem_v₀, hcon₀⟩⟩

theorem containsBorrowShrRes_of_lookup {Ω : State} {h : Hole} {u : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some u) (hcon : u.containsBorrowShrRes ℓ = Bool.true) :
    Ω.containsBorrowShrRes ℓ := by
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  rw [h_eq] at hlook
  cases hlook₀ : Ω.lookup (Hole.ofRoot h.root) with
  | none =>
    rw [lookup_append_none hlook₀] at hlook
    contradiction
  | some v₀ =>
    rw [lookup_append hlook₀] at hlook
    have hcon₀ := Val.containsBorrowShrRes_of_lookup hlook hcon
    cases hr : h.root with
    | id id =>
      rw [hr] at hlook₀
      exact Or.inl ⟨id, v₀, hlook₀, hcon₀⟩
    | abs absId idx =>
      rw [hr] at hlook₀
      simp only [Hole.ofRoot, lookup] at hlook₀
      cases hA : Ω.findAbs? absId with
      | none => simp [hA] at hlook₀
      | some A =>
        simp only [hA] at hlook₀
        have hmem_v₀ : v₀ ∈ A.vals := List.mem_of_getElem? hlook₀
        have ⟨hmem_A, _⟩ := mem_abs_of_findAbs? hA
        exact Or.inr ⟨A, hmem_A, List.any_eq_true.mpr ⟨v₀, hmem_v₀, hcon₀⟩⟩

theorem FreshLoan.containsLoan_false_of_lookup {Ω : State} {h : Hole} {u : Val} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) (hlook : Ω.lookup h = some u) :
    u.containsLoan ℓ = Bool.false := by
  cases hcon : u.containsLoan ℓ
  · rfl
  · exact False.elim (hfresh (containsLoan_of_lookup hlook hcon))

theorem FreshSym.containsSym_false_of_lookup {Ω : State} {h : Hole} {u : Val} {σ : SymId}
    (hfresh : Ω.FreshSym σ) (hlook : Ω.lookup h = some u) :
    u.containsSym σ = Bool.false := by
  cases hcon : u.containsSym σ
  · rfl
  · exact False.elim (hfresh (containsSym_of_lookup hlook hcon))

theorem not_containsBorrowShrRes_of_lookup {Ω : State} {h : Hole} {u : Val} {ℓ : Loan}
    (hno : ¬ Ω.containsBorrowShrRes ℓ) (hlook : Ω.lookup h = some u) :
    u.containsBorrowShrRes ℓ = Bool.false := by
  cases hcon : u.containsBorrowShrRes ℓ
  · rfl
  · exact False.elim (hno (containsBorrowShrRes_of_lookup hlook hcon))

theorem mem_of_mem_set {α : Type _} {l : List α} {idx : Nat} {w x : α}
    (h : x ∈ l.set idx w) : x = w ∨ x ∈ l := by
  induction l generalizing idx with
  | nil => simp at h
  | cons hd tl ih =>
    cases idx with
    | zero =>
      simp only [List.set] at h
      rcases List.mem_cons.mp h with rfl | htl
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem hd htl)
    | succ i =>
      simp only [List.set] at h
      rcases List.mem_cons.mp h with rfl | htl
      · exact Or.inr (.head tl)
      · rcases ih htl with rfl | hmem
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem hd hmem)

theorem containsLoan_of_update {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
    (hupd : Ω.update h w = some Ω') (hcon : Ω'.containsLoan ℓ) :
    Ω.containsLoan ℓ ∨ w.containsLoan ℓ = Bool.true := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [update, Option.some.injEq] at hupd
    subst hupd
    rcases hcon with ⟨id', v', hlook', hcon'⟩ | ⟨A, hA, hcon'⟩
    · simp only [set_apply] at hlook'
      split at hlook'
      · injection hlook' with hEq; subst hEq; exact Or.inr hcon'
      · exact Or.inl (Or.inl ⟨id', v', hlook', hcon'⟩)
    · exact Or.inl (Or.inr ⟨A, hA, hcon'⟩)
  | abs absId idx =>
    simp only [update] at hupd
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      simp only [Option.some.injEq] at hupd
      subst hupd
      rcases hcon with ⟨id', v', hlook', hcon'⟩ | ⟨B, hB, hcon'⟩
      · exact Or.inl (Or.inl ⟨id', v', hlook', hcon'⟩)
      · simp only [updateAbsVals, List.mem_map] at hB
        obtain ⟨B₀, hB₀, rfl⟩ := hB
        split at hcon'
        · simp only [RegionAbs.containsLoan, List.any_eq_true] at hcon'
          obtain ⟨v', hv', hcon_v'⟩ := hcon'
          rcases mem_of_mem_set hv' with rfl | hmem_A
          · exact Or.inr hcon_v'
          · have ⟨hA_mem, _⟩ := mem_abs_of_findAbs? hfind
            exact Or.inl (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨v', hmem_A, hcon_v'⟩⟩)
        · exact Or.inl (Or.inr ⟨B₀, hB₀, hcon'⟩)
  | step h δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      rcases ih hupd hcon with hΩ | hpair_con
      · exact Or.inl hΩ
      · simp only [Val.containsLoan, Bool.or_eq_true] at hpair_con
        rcases hpair_con with hw | hv₁
        · exact Or.inr hw
        · exact Or.inl (containsLoan_of_lookup hpair (by simp [Val.containsLoan, hv₁]))
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      rcases ih hupd hcon with hΩ | hpair_con
      · exact Or.inl hΩ
      · simp only [Val.containsLoan, Bool.or_eq_true] at hpair_con
        rcases hpair_con with hv₀ | hw
        · exact Or.inl (containsLoan_of_lookup hpair (by simp [Val.containsLoan, hv₀]))
        · exact Or.inr hw
    · split at hupd <;> try contradiction
      simpa [Val.containsLoan] using ih hupd hcon
    · split at hupd <;> try contradiction
      simpa [Val.containsLoan] using ih hupd hcon
    · split at hupd <;> try contradiction
      rename_i ℓ₀ v₀ hbor
      rcases ih hupd hcon with hΩ | hbor_con
      · exact Or.inl hΩ
      · simp only [Val.containsLoan, Bool.or_eq_true] at hbor_con
        rcases hbor_con with hℓ₀ | hw
        · exact Or.inl (containsLoan_of_lookup hbor (by simp [Val.containsLoan, hℓ₀]))
        · exact Or.inr hw
    · split at hupd <;> try contradiction
      rename_i ℓ₀ v₀ hloan
      rcases ih hupd hcon with hΩ | hloan_con
      · exact Or.inl hΩ
      · simp only [Val.containsLoan, Bool.or_eq_true] at hloan_con
        rcases hloan_con with hℓ₀ | hw
        · exact Or.inl (containsLoan_of_lookup hloan (by simp [Val.containsLoan, hℓ₀]))
        · exact Or.inr hw

theorem containsSym_of_update {Ω Ω' : State} {h : Hole} {w : Val} {σ : SymId}
    (hupd : Ω.update h w = some Ω') (hcon : Ω'.containsSym σ) :
    Ω.containsSym σ ∨ w.containsSym σ = Bool.true := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [update, Option.some.injEq] at hupd
    subst hupd
    rcases hcon with ⟨id', v', hlook', hcon'⟩ | ⟨A, hA, hcon'⟩
    · simp only [set_apply] at hlook'
      split at hlook'
      · injection hlook' with hEq; subst hEq; exact Or.inr hcon'
      · exact Or.inl (Or.inl ⟨id', v', hlook', hcon'⟩)
    · exact Or.inl (Or.inr ⟨A, hA, hcon'⟩)
  | abs absId idx =>
    simp only [update] at hupd
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      simp only [Option.some.injEq] at hupd
      subst hupd
      rcases hcon with ⟨id', v', hlook', hcon'⟩ | ⟨B, hB, hcon'⟩
      · exact Or.inl (Or.inl ⟨id', v', hlook', hcon'⟩)
      · simp only [updateAbsVals, List.mem_map] at hB
        obtain ⟨B₀, hB₀, rfl⟩ := hB
        split at hcon'
        · simp only [RegionAbs.containsSym, List.any_eq_true] at hcon'
          obtain ⟨v', hv', hcon_v'⟩ := hcon'
          rcases mem_of_mem_set hv' with rfl | hmem_A
          · exact Or.inr hcon_v'
          · have ⟨hA_mem, _⟩ := mem_abs_of_findAbs? hfind
            exact Or.inl (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨v', hmem_A, hcon_v'⟩⟩)
        · exact Or.inl (Or.inr ⟨B₀, hB₀, hcon'⟩)
  | step h δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      rcases ih hupd hcon with hΩ | hpair_con
      · exact Or.inl hΩ
      · simp only [Val.containsSym, Bool.or_eq_true] at hpair_con
        rcases hpair_con with hw | hv₁
        · exact Or.inr hw
        · exact Or.inl (containsSym_of_lookup hpair (by simp [Val.containsSym, hv₁]))
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      rcases ih hupd hcon with hΩ | hpair_con
      · exact Or.inl hΩ
      · simp only [Val.containsSym, Bool.or_eq_true] at hpair_con
        rcases hpair_con with hv₀ | hw
        · exact Or.inl (containsSym_of_lookup hpair (by simp [Val.containsSym, hv₀]))
        · exact Or.inr hw
    · split at hupd <;> try contradiction
      simpa [Val.containsSym] using ih hupd hcon
    · split at hupd <;> try contradiction
      simpa [Val.containsSym] using ih hupd hcon
    · split at hupd <;> try contradiction
      simpa [Val.containsSym] using ih hupd hcon
    · split at hupd <;> try contradiction
      simpa [Val.containsSym] using ih hupd hcon

theorem containsBorrowShrRes_of_update {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
    (hupd : Ω.update h w = some Ω') (hcon : Ω'.containsBorrowShrRes ℓ) :
    Ω.containsBorrowShrRes ℓ ∨ w.containsBorrowShrRes ℓ = Bool.true := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [update, Option.some.injEq] at hupd
    subst hupd
    rcases hcon with ⟨id', v', hlook', hcon'⟩ | ⟨A, hA, hcon'⟩
    · simp only [set_apply] at hlook'
      split at hlook'
      · injection hlook' with hEq; subst hEq; exact Or.inr hcon'
      · exact Or.inl (Or.inl ⟨id', v', hlook', hcon'⟩)
    · exact Or.inl (Or.inr ⟨A, hA, hcon'⟩)
  | abs absId idx =>
    simp only [update] at hupd
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      simp only [Option.some.injEq] at hupd
      subst hupd
      rcases hcon with ⟨id', v', hlook', hcon'⟩ | ⟨B, hB, hcon'⟩
      · exact Or.inl (Or.inl ⟨id', v', hlook', hcon'⟩)
      · simp only [updateAbsVals, List.mem_map] at hB
        obtain ⟨B₀, hB₀, rfl⟩ := hB
        split at hcon'
        · simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hcon'
          obtain ⟨v', hv', hcon_v'⟩ := hcon'
          rcases mem_of_mem_set hv' with rfl | hmem_A
          · exact Or.inr hcon_v'
          · have ⟨hA_mem, _⟩ := mem_abs_of_findAbs? hfind
            exact Or.inl (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨v', hmem_A, hcon_v'⟩⟩)
        · exact Or.inl (Or.inr ⟨B₀, hB₀, hcon'⟩)
  | step h δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      rcases ih hupd hcon with hΩ | hpair_con
      · exact Or.inl hΩ
      · simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hpair_con
        rcases hpair_con with hw | hv₁
        · exact Or.inr hw
        · exact Or.inl (containsBorrowShrRes_of_lookup hpair (by simp [Val.containsBorrowShrRes, hv₁]))
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      rcases ih hupd hcon with hΩ | hpair_con
      · exact Or.inl hΩ
      · simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hpair_con
        rcases hpair_con with hv₀ | hw
        · exact Or.inl (containsBorrowShrRes_of_lookup hpair (by simp [Val.containsBorrowShrRes, hv₀]))
        · exact Or.inr hw
    · split at hupd <;> try contradiction
      simpa [Val.containsBorrowShrRes] using ih hupd hcon
    · split at hupd <;> try contradiction
      simpa [Val.containsBorrowShrRes] using ih hupd hcon
    · split at hupd <;> try contradiction
      simpa [Val.containsBorrowShrRes] using ih hupd hcon
    · split at hupd <;> try contradiction
      simpa [Val.containsBorrowShrRes] using ih hupd hcon

theorem FreshLoan.of_update {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) (hupd : Ω.update h w = some Ω')
    (hw : w.containsLoan ℓ = Bool.false) :
    Ω'.FreshLoan ℓ := by
  intro hcon
  rcases containsLoan_of_update hupd hcon with hΩ | hw'
  · exact hfresh hΩ
  · rw [hw] at hw'; contradiction

theorem FreshSym.of_update {Ω Ω' : State} {h : Hole} {w : Val} {σ : SymId}
    (hfresh : Ω.FreshSym σ) (hupd : Ω.update h w = some Ω')
    (hw : w.containsSym σ = Bool.false) :
    Ω'.FreshSym σ := by
  intro hcon
  rcases containsSym_of_update hupd hcon with hΩ | hw'
  · exact hfresh hΩ
  · rw [hw] at hw'; contradiction

theorem not_containsBorrowShrRes_of_update {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
    (hno : ¬ Ω.containsBorrowShrRes ℓ) (hupd : Ω.update h w = some Ω')
    (hw : w.containsBorrowShrRes ℓ = Bool.false) :
    ¬ Ω'.containsBorrowShrRes ℓ := by
  intro hcon
  rcases containsBorrowShrRes_of_update hupd hcon with hΩ | hw'
  · exact hno hΩ
  · rw [hw] at hw'; contradiction

end State

/-! ## Section 2: `ToAbs` and `MergeAbs` Structural Lemmas -/

theorem Val.containsBorrowShrRes_false_of_hasNoLoansOrBorrows {v : Val}
    (hv : v.hasNoLoansOrBorrows = Bool.true) (ℓ : Loan) :
    v.containsBorrowShrRes ℓ = Bool.false := by
  induction v with
  | lit _ | bot _ | sym _ _ | ignored _ => rfl
  | left v _ ih | right v _ ih =>
    simp [Val.hasNoLoansOrBorrows] at hv
    exact ih hv
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.hasNoLoansOrBorrows] at hv
    simp [Val.containsBorrowShrRes, ih₀ hv.1, ih₁ hv.2]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ =>
    simp [Val.hasNoLoansOrBorrows] at hv

theorem Val.containsLoan_false_of_hasNoLoansOrBorrows {v : Val}
    (hv : v.hasNoLoansOrBorrows = Bool.true) (ℓ : Loan) :
    v.containsLoan ℓ = Bool.false := by
  induction v with
  | lit _ | bot _ | sym _ _ | ignored _ => rfl
  | left v _ ih | right v _ ih =>
    simp [Val.hasNoLoansOrBorrows] at hv
    exact ih hv
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.hasNoLoansOrBorrows] at hv
    simp [Val.containsLoan, ih₀ hv.1, ih₁ hv.2]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ =>
    simp [Val.hasNoLoansOrBorrows] at hv

theorem ToAbs.containsLoan_imp {v : Val} {As : List RegionAbs}
    (h : ToAbs v As) {A : RegionAbs} (hA : A ∈ As) {ℓ : Loan}
    (hcon : A.containsLoan ℓ = Bool.true) :
    v.containsLoan ℓ = Bool.true := by
  induction h generalizing A with
  | empty _ => nomatch hA
  | plain _ _ _ | sharedBorrow _ _ _ | sharedLoan _ _ _ _ | mutLoan _ _ _ _ =>
    simp only [List.mem_singleton] at hA
    subst hA
    simpa [RegionAbs.containsLoan] using hcon
  | sumLeft _ ih | sumRight _ ih =>
    simpa [Val.containsLoan] using ih hA hcon
  | pair _ _ _ ih_l ih_r =>
    rcases List.mem_append.mp hA with hl | hr
    · simp [Val.containsLoan, ih_l hl hcon]
    · simp [Val.containsLoan, ih_r hr hcon]
  | mutBorrow _ _ _ _ _ _ _ ih =>
    simp only [List.mem_singleton] at hA
    subst hA
    simp only [RegionAbs.containsLoan, List.any_cons, Bool.or_eq_true] at hcon
    rcases hcon with hhead | htail
    · simp only [Val.containsLoan, Bool.or_false] at hhead
      simp [Val.containsLoan, hhead]
    · simp only [List.any_eq_true, List.mem_flatMap] at htail
      obtain ⟨w, ⟨B, hB, hw⟩, hcon_w⟩ := htail
      have hB_con : B.containsLoan ℓ = Bool.true :=
        List.any_eq_true.mpr ⟨w, hw, hcon_w⟩
      simp [Val.containsLoan, ih hB hB_con]

theorem ToAbs.containsSym_imp {v : Val} {As : List RegionAbs}
    (h : ToAbs v As) {A : RegionAbs} (hA : A ∈ As) {σ : SymId}
    (hcon : A.containsSym σ = Bool.true) :
    v.containsSym σ = Bool.true := by
  induction h generalizing A with
  | empty _ => nomatch hA
  | plain _ _ _ | sharedBorrow _ _ _ | sharedLoan _ _ _ _ | mutLoan _ _ _ _ =>
    simp only [List.mem_singleton] at hA
    subst hA
    simpa [RegionAbs.containsSym] using hcon
  | sumLeft _ ih | sumRight _ ih =>
    simpa [Val.containsSym] using ih hA hcon
  | pair _ _ _ ih_l ih_r =>
    rcases List.mem_append.mp hA with hl | hr
    · simp [Val.containsSym, ih_l hl hcon]
    · simp [Val.containsSym, ih_r hr hcon]
  | mutBorrow _ _ _ _ _ _ _ ih =>
    simp only [List.mem_singleton] at hA
    subst hA
    simp only [RegionAbs.containsSym, List.any_cons, Bool.or_eq_true] at hcon
    rcases hcon with hhead | htail
    · simp [Val.containsSym] at hhead
    · simp only [List.any_eq_true, List.mem_flatMap] at htail
      obtain ⟨w, ⟨B, hB, hw⟩, hcon_w⟩ := htail
      have hB_con : B.containsSym σ = Bool.true :=
        List.any_eq_true.mpr ⟨w, hw, hcon_w⟩
      simpa [Val.containsSym] using ih hB hB_con

theorem ToAbs.containsBorrowShrRes_iff {v : Val} {As : List RegionAbs}
    (h : ToAbs v As) (ℓ : Loan) :
    (∃ A ∈ As, A.containsBorrowShrRes ℓ = Bool.true) ↔ v.containsBorrowShrRes ℓ = Bool.true := by
  induction h with
  | empty hplain =>
    simp [Val.containsBorrowShrRes_false_of_hasNoLoansOrBorrows hplain ℓ]
  | plain _ _ _ | sharedBorrow _ _ _ | sharedLoan _ _ _ _ | mutLoan _ _ _ _ =>
    simp [RegionAbs.containsBorrowShrRes, Val.containsBorrowShrRes]
  | sumLeft _ ih | sumRight _ ih =>
    simpa [Val.containsBorrowShrRes] using ih
  | pair _ _ _ ih_l ih_r =>
    simp only [List.mem_append, Val.containsBorrowShrRes, Bool.or_eq_true, ← ih_l, ← ih_r]
    constructor
    · rintro ⟨A, hl | hr, hcon⟩
      · exact Or.inl ⟨A, hl, hcon⟩
      · exact Or.inr ⟨A, hr, hcon⟩
    · rintro (⟨A, hl, hcon⟩ | ⟨A, hr, hcon⟩)
      · exact ⟨A, Or.inl hl, hcon⟩
      · exact ⟨A, Or.inr hr, hcon⟩
  | mutBorrow _ _ _ _ _ _ _ ih =>
    simp only [List.mem_singleton, exists_eq_left, RegionAbs.containsBorrowShrRes,
      List.any_cons, Val.containsBorrowShrRes, Bool.false_or, ← ih]
    simp only [List.any_eq_true, List.mem_flatMap]
    constructor
    · rintro ⟨w, ⟨B, hB, hw⟩, hcon⟩
      exact ⟨B, hB, w, hw, hcon⟩
    · rintro ⟨B, hB, w, hw, hcon_w⟩
      exact ⟨w, ⟨B, hB, hw⟩, hcon_w⟩

theorem MergeAbs.regions {A₀ A₁ A : RegionAbs}
    (h : MergeAbs A₀ A₁ A) :
    A.regions = A₀.regions ++ A₁.regions := by
  induction h with
  | union _ _ _ => rfl
  | mutCancel _ _ _ _ ih => exact ih
  | sharedCancel _ _ _ ih => exact ih

theorem MergeAbs.vals_subset {A₀ A₁ A : RegionAbs}
    (h : MergeAbs A₀ A₁ A) {w : Val} (hw : w ∈ A.vals) :
    w ∈ A₀.vals ∨ w ∈ A₁.vals := by
  induction h with
  | union A₀ A₁ _ =>
    exact List.mem_append.mp hw
  | @mutCancel A₀ A₁ A ℓ τ τ' pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ _ ih =>
    rcases ih hw with h₀ | h₁
    · left; rw [hvals₀]
      rcases List.mem_append.mp h₀ with hpre | hsuf
      · exact List.mem_append_left _ (List.mem_append_left _ hpre)
      · exact List.mem_append_right _ hsuf
    · right; rw [hvals₁]
      rcases List.mem_append.mp h₁ with hpre | hsuf
      · exact List.mem_append_left _ (List.mem_append_left _ hpre)
      · exact List.mem_append_right _ hsuf
  | @sharedCancel A₀ A₁ A ℓ v pre₁ suf₁ _ hvals₁ _ ih =>
    rcases ih hw with h₀ | h₁
    · exact Or.inl h₀
    · right; rw [hvals₁]
      rcases List.mem_append.mp h₁ with hpre | hsuf
      · exact List.mem_append_left _ (List.mem_append_left _ hpre)
      · exact List.mem_append_right _ hsuf

theorem MergeAbs.containsLoan_imp {A₀ A₁ A : RegionAbs}
    (h : MergeAbs A₀ A₁ A) {ℓ : Loan} (hcon : A.containsLoan ℓ = Bool.true) :
    A₀.containsLoan ℓ = Bool.true ∨ A₁.containsLoan ℓ = Bool.true := by
  obtain ⟨w, hw, hcon_w⟩ := List.any_eq_true.mp hcon
  rcases h.vals_subset hw with h₀ | h₁
  · exact Or.inl (List.any_eq_true.mpr ⟨w, h₀, hcon_w⟩)
  · exact Or.inr (List.any_eq_true.mpr ⟨w, h₁, hcon_w⟩)

theorem MergeAbs.containsSym_imp {A₀ A₁ A : RegionAbs}
    (h : MergeAbs A₀ A₁ A) {σ : SymId} (hcon : A.containsSym σ = Bool.true) :
    A₀.containsSym σ = Bool.true ∨ A₁.containsSym σ = Bool.true := by
  obtain ⟨w, hw, hcon_w⟩ := List.any_eq_true.mp hcon
  rcases h.vals_subset hw with h₀ | h₁
  · exact Or.inl (List.any_eq_true.mpr ⟨w, h₀, hcon_w⟩)
  · exact Or.inr (List.any_eq_true.mpr ⟨w, h₁, hcon_w⟩)

theorem MergeAbs.containsBorrowShrRes_imp {A₀ A₁ A : RegionAbs}
    (h : MergeAbs A₀ A₁ A) {ℓ : Loan} (hcon : A.containsBorrowShrRes ℓ = Bool.true) :
    A₀.containsBorrowShrRes ℓ = Bool.true ∨ A₁.containsBorrowShrRes ℓ = Bool.true := by
  obtain ⟨w, hw, hcon_w⟩ := List.any_eq_true.mp hcon
  rcases h.vals_subset hw with h₀ | h₁
  · exact Or.inl (List.any_eq_true.mpr ⟨w, h₀, hcon_w⟩)
  · exact Or.inr (List.any_eq_true.mpr ⟨w, h₁, hcon_w⟩)

theorem MergeAbs.loanShr_mem_left {A₀ A₁ A : RegionAbs}
    (h : MergeAbs A₀ A₁ A) {ℓ : Loan} {v : Val} (hmem : .loanShr ℓ v ∈ A₀.vals) :
    .loanShr ℓ v ∈ A.vals := by
  induction h with
  | union A₀ A₁ _ =>
    exact List.mem_append_left _ hmem
  | @mutCancel A₀ A₁ A ℓ' τ τ' pre₀ suf₀ pre₁ suf₁ hvals₀ _ _ _ ih =>
    apply ih
    rw [hvals₀] at hmem
    rcases List.mem_append.mp hmem with hpre_mid | hsuf
    · rcases List.mem_append.mp hpre_mid with hpre | hmid
      · exact List.mem_append_left _ hpre
      · simp at hmid
    · exact List.mem_append_right _ hsuf
  | sharedCancel _ _ _ ih =>
    exact ih hmem

theorem MergeAbs.containsBorrowShrRes_of_left {A₀ A₁ A : RegionAbs}
    (h : MergeAbs A₀ A₁ A) {ℓ : Loan} (hcon : A₀.containsBorrowShrRes ℓ = Bool.true) :
    A.containsBorrowShrRes ℓ = Bool.true := by
  induction h with
  | union A₀ A₁ _ =>
    obtain ⟨w, hw, hcon_w⟩ := List.any_eq_true.mp hcon
    exact List.any_eq_true.mpr ⟨w, List.mem_append_left _ hw, hcon_w⟩
  | @mutCancel A₀ A₁ A ℓ' τ τ' pre₀ suf₀ pre₁ suf₁ hvals₀ _ _ _ ih =>
    apply ih
    obtain ⟨w, hw, hcon_w⟩ := List.any_eq_true.mp hcon
    rw [hvals₀] at hw
    rcases List.mem_append.mp hw with hpre_mid | hsuf
    · rcases List.mem_append.mp hpre_mid with hpre | hmid
      · exact List.any_eq_true.mpr ⟨w, List.mem_append_left _ hpre, hcon_w⟩
      · simp only [List.mem_singleton] at hmid
        subst hmid; simp [Val.containsBorrowShrRes] at hcon_w
    · exact List.any_eq_true.mpr ⟨w, List.mem_append_right _ hsuf, hcon_w⟩
  | sharedCancel _ _ _ ih =>
    exact ih hcon

theorem MergeAbs.containsBorrowShrRes_of_right {A₀ A₁ A : RegionAbs}
    (h : MergeAbs A₀ A₁ A) {ℓ : Loan} (hcon : A₁.containsBorrowShrRes ℓ = Bool.true) :
    A.containsBorrowShrRes ℓ = Bool.true ∨ ∃ v, .loanShr ℓ v ∈ A₀.vals := by
  induction h with
  | union A₀ A₁ _ =>
    obtain ⟨w, hw, hcon_w⟩ := List.any_eq_true.mp hcon
    exact Or.inl (List.any_eq_true.mpr ⟨w, List.mem_append_right _ hw, hcon_w⟩)
  | @mutCancel A₀ A₁ A ℓ' τ τ' pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ _ ih =>
    have hcon' : ({ A₁ with vals := pre₁ ++ suf₁ } : RegionAbs).containsBorrowShrRes ℓ = Bool.true := by
      obtain ⟨w, hw, hcon_w⟩ := List.any_eq_true.mp hcon
      rw [hvals₁] at hw
      rcases List.mem_append.mp hw with hpre_mid | hsuf
      · rcases List.mem_append.mp hpre_mid with hpre | hmid
        · exact List.any_eq_true.mpr ⟨w, List.mem_append_left _ hpre, hcon_w⟩
        · simp only [List.mem_singleton] at hmid
          subst hmid; simp [Val.containsBorrowShrRes] at hcon_w
      · exact List.any_eq_true.mpr ⟨w, List.mem_append_right _ hsuf, hcon_w⟩
    rcases ih hcon' with hA | ⟨v, hv⟩
    · exact Or.inl hA
    · right
      refine ⟨v, ?_⟩
      rw [hvals₀]
      rcases List.mem_append.mp hv with hpre | hsuf
      · exact List.mem_append_left _ (List.mem_append_left _ hpre)
      · exact List.mem_append_right _ hsuf
  | @sharedCancel A₀ A₁ A ℓ' v₀ pre₁ suf₁ hloan hvals₁ _ ih =>
    obtain ⟨w, hw, hcon_w⟩ := List.any_eq_true.mp hcon
    rw [hvals₁] at hw
    rcases List.mem_append.mp hw with hpre_mid | hsuf
    · rcases List.mem_append.mp hpre_mid with hpre | hmid
      · exact ih (List.any_eq_true.mpr ⟨w, List.mem_append_left _ hpre, hcon_w⟩)
      · simp only [List.mem_singleton] at hmid
        subst hmid
        simp only [Val.containsBorrowShrRes] at hcon_w
        have hEq : ℓ = ℓ' := eq_of_beq hcon_w
        subst hEq
        exact Or.inr ⟨v₀, hloan⟩
    · exact ih (List.any_eq_true.mpr ⟨w, List.mem_append_right _ hsuf, hcon_w⟩)

/-! ## Section 3: `ReleaseAbsValsMin` and `ReleaseAbsVals` Commutation Lemmas -/

/-- Bounded version of `ReleaseAbsVals` where all chosen anonymous variable IDs `u`
    and symbolic value IDs `σ` satisfy `bound < u` and `bound < σ`. -/
inductive ReleaseAbsValsMin (bound : Nat) : State → List Val → State → Prop where
  | nil (Ω : State) :
      ReleaseAbsValsMin bound Ω [] Ω
  | plain {Ω Ω' : State} {v : Val} {vs : List Val}
      (hplain : v.hasNoLoansOrBorrows = Bool.true)
      (hrest : ReleaseAbsValsMin bound Ω vs Ω') :
      ReleaseAbsValsMin bound Ω (v :: vs) Ω'
  | sharedBorrow {Ω Ω' : State} {ℓ : Loan} {vs : List Val} {u : Unnamed}
      (hgt : bound < u)
      (hfresh : Ω (.unnamed u) = none)
      (hrest : ReleaseAbsValsMin bound (Ω.set (.unnamed u) (.borrowShr ℓ)) vs Ω') :
      ReleaseAbsValsMin bound Ω (.borrowShr ℓ :: vs) Ω'
  | mutBorrow {Ω Ω' : State} {ℓ : Loan} {v' : Val} {vs : List Val} {u : Unnamed} {σ : SymId} {τ : Ty}
      (hgtAnon : bound < u)
      (hgtSym : bound < σ)
      (hfreshAnon : Ω (.unnamed u) = none)
      (hfreshSym : Ω.FreshSym σ)
      (hrest : ReleaseAbsValsMin bound (Ω.set (.unnamed u) (.borrowMut ℓ (.sym σ τ))) vs Ω')
      (hsize : v'.sizeof = τ.sizeof := by rfl)
      (hty : v'.ty = τ := by first | rfl | assumption)
      (hv' : v'.hasNoLoansOrBorrows = Bool.true := by rfl) :
      ReleaseAbsValsMin bound Ω (.borrowMut ℓ v' :: vs) Ω'

theorem ReleaseAbsValsMin.to_releaseAbsVals {bound : Nat} {Ω Ω' : State} {vs : List Val}
    (h : ReleaseAbsValsMin bound Ω vs Ω') :
    ReleaseAbsVals Ω vs Ω' := by
  induction h with
  | nil Ω => exact .nil Ω
  | plain hplain _ ih => exact .plain hplain ih
  | sharedBorrow _ hfresh _ ih => exact .sharedBorrow hfresh ih
  | mutBorrow _ _ hfreshAnon hfreshSym _ hsize hty hv' ih =>
    exact .mutBorrow hfreshAnon hfreshSym ih hsize hty hv'

theorem ReleaseAbsValsMin.mono {b₁ b₂ : Nat} (hle : b₁ ≤ b₂) {Ω Ω' : State} {vs : List Val}
    (h : ReleaseAbsValsMin b₂ Ω vs Ω') :
    ReleaseAbsValsMin b₁ Ω vs Ω' := by
  induction h with
  | nil Ω => exact .nil Ω
  | plain hplain _ ih => exact .plain hplain ih
  | sharedBorrow hgt hfresh _ ih =>
    exact .sharedBorrow (Nat.lt_of_le_of_lt hle hgt) hfresh ih
  | mutBorrow hgtAnon hgtSym hfreshAnon hfreshSym _ hsize hty hv' ih =>
    exact .mutBorrow (Nat.lt_of_le_of_lt hle hgtAnon) (Nat.lt_of_le_of_lt hle hgtSym)
      hfreshAnon hfreshSym ih hsize hty hv'

/-- Extract the anonymous variable ID of an `Ident` (`0` for named variables). -/
def Ident.unnamedId : Ident → Nat
  | .var _ => 0
  | .unnamed u => u

/-- Extract the anonymous variable ID of a `HoleRoot` (`0` for named variables or abstractions). -/
def HoleRoot.unnamedId : HoleRoot → Nat
  | .id i => i.unnamedId
  | .abs _ _ => 0

theorem Ident.ne_unnamed_of_unnamedId_le {id : Ident} {bound : Nat} {u : Unnamed}
    (hid : id.unnamedId ≤ bound) (hgt : bound < u) :
    id ≠ .unnamed u := by
  intro hEq
  subst hEq
  exact Nat.not_lt.mpr hid hgt

theorem HoleRoot.ne_unnamed_of_unnamedId_le {r : HoleRoot} {bound : Nat} {u : Unnamed}
    (hr : r.unnamedId ≤ bound) (hgt : bound < u) :
    r ≠ .id (.unnamed u) := by
  intro hEq
  subst hEq
  exact Nat.not_lt.mpr hr hgt

theorem State.set_erase_of_eq {Ω : State} {id : Ident} {v : Val} (h : Ω id = some v) :
    (Ω.erase id).set id v = Ω := by
  apply State.ext
  · intro id'
    simp only [State.set_apply, State.erase_apply]
    split
    · rename_i heq
      rw [eq_of_beq heq]
      exact h.symm
    · rfl
  · rfl

theorem ReleaseAbsValsMin.apply_le_bound {bound : Nat} {Ω Ω' : State} {vs : List Val}
    (h : ReleaseAbsValsMin bound Ω vs Ω') {id : Ident}
    (hid : id.unnamedId ≤ bound) :
    Ω' id = Ω id := by
  induction h with
  | nil _ => rfl
  | plain _ _ ih => exact ih
  | @sharedBorrow Ω₀ Ω₁ ℓ _ u hgt _ _ ih =>
    have hne : id ≠ .unnamed u := Ident.ne_unnamed_of_unnamedId_le hid hgt
    rw [ih, State.set_ne Ω₀ _ hne]
  | @mutBorrow Ω₀ Ω₁ ℓ v' _ u σ τ hgtAnon _ _ _ _ _ _ _ ih =>
    have hne : id ≠ .unnamed u := Ident.ne_unnamed_of_unnamedId_le hid hgtAnon
    rw [ih, State.set_ne Ω₀ _ hne]

theorem ReleaseAbsValsMin.abs_eq {bound : Nat} {Ω Ω' : State} {vs : List Val}
    (h : ReleaseAbsValsMin bound Ω vs Ω') :
    Ω'.abs = Ω.abs := by
  induction h with
  | nil _ => rfl
  | plain _ _ ih => exact ih
  | sharedBorrow _ _ _ ih => exact ih
  | mutBorrow _ _ _ _ _ _ _ _ ih => exact ih

theorem ReleaseAbsValsMin.uniqueAbsAt_iff {bound : Nat} {Ω Ω' : State} {vs : List Val}
    (h : ReleaseAbsValsMin bound Ω vs Ω') (a : AbsId) :
    Ω'.UniqueAbsAt a ↔ Ω.UniqueAbsAt a := by
  simp [State.UniqueAbsAt, h.abs_eq]

theorem ReleaseAbsValsMin.uniqueAbsIn_iff {bound : Nat} {Ω Ω' : State} {vs : List Val}
    (h : ReleaseAbsValsMin bound Ω vs Ω') (h₀ : Hole) :
    h₀.UniqueAbsIn Ω' ↔ h₀.UniqueAbsIn Ω := by
  unfold Hole.UniqueAbsIn
  cases h₀.absId? with
  | none => exact Iff.rfl
  | some a => exact h.uniqueAbsAt_iff a

theorem ReleaseAbsValsMin.containsSym_false_le_bound {bound : Nat} {Ω Ω' : State} {vs : List Val}
    (h : ReleaseAbsValsMin bound Ω vs Ω') {σ₀ : SymId} (hσ₀ : σ₀ ≤ bound)
    (hfresh : Ω.FreshSym σ₀) :
    Ω'.FreshSym σ₀ := by
  induction h with
  | nil _ => exact hfresh
  | plain _ _ ih => exact ih hfresh
  | sharedBorrow _ _ _ ih =>
    apply ih
    exact State.FreshSym.of_update (h := .id _) hfresh rfl rfl
  | @mutBorrow _ _ ℓ v' _ u σ τ _ hgtSym _ _ _ _ _ _ ih =>
    apply ih
    have hne : (σ₀ == σ) = Bool.false :=
      beq_false_of_ne (fun hEq => by subst hEq; exact Nat.not_lt.mpr hσ₀ hgtSym)
    exact State.FreshSym.of_update (h := .id _) hfresh rfl (by simp [Val.containsSym, hne])

theorem ReleaseAbsValsMin.set_comm {bound : Nat} {Ω Ω' : State} {vs : List Val}
    (h : ReleaseAbsValsMin bound Ω vs Ω') {id : Ident} {v₀ : Val}
    (hid : id.unnamedId ≤ bound)
    (hsym : v₀.maxSym ≤ bound) :
    ReleaseAbsValsMin bound (Ω.set id v₀) vs (Ω'.set id v₀) := by
  induction h with
  | nil Ω => exact .nil (Ω.set id v₀)
  | plain hplain _ ih => exact .plain hplain ih
  | @sharedBorrow Ω₀ Ω₁ ℓ vs u hgt hfresh _ ih =>
    have hne : Ident.unnamed u ≠ id := (Ident.ne_unnamed_of_unnamedId_le hid hgt).symm
    have hfresh' : (Ω₀.set id v₀) (.unnamed u) = none := by
      rw [State.set_ne Ω₀ v₀ hne, hfresh]
    exact .sharedBorrow hgt hfresh'
      (by simpa [State.set_set_comm Ω₀ v₀ (.borrowShr ℓ) hne.symm] using ih)
  | @mutBorrow Ω₀ Ω₁ ℓ v' vs u σ τ hgtAnon hgtSym hfreshAnon hfreshSym _ hsize hty hv' ih =>
    have hne : Ident.unnamed u ≠ id := (Ident.ne_unnamed_of_unnamedId_le hid hgtAnon).symm
    have hfreshAnon' : (Ω₀.set id v₀) (.unnamed u) = none := by
      rw [State.set_ne Ω₀ v₀ hne, hfreshAnon]
    have hcon_false : v₀.containsSym σ = Bool.false :=
      Val.containsSym_false_of_maxSym_lt (Nat.lt_of_le_of_lt hsym hgtSym)
    have hfreshSym' : (Ω₀.set id v₀).FreshSym σ :=
      State.FreshSym.of_update (h := .id id) hfreshSym rfl hcon_false
    exact .mutBorrow hgtAnon hgtSym hfreshAnon' hfreshSym'
      (by simpa [State.set_set_comm Ω₀ v₀ (.borrowMut ℓ (.sym σ τ)) hne.symm] using ih) hsize hty hv'

theorem ReleaseAbsValsMin.erase_comm {bound : Nat} {Ω Ω' : State} {vs : List Val}
    (h : ReleaseAbsValsMin bound Ω vs Ω') {id : Ident}
    (hid : id.unnamedId ≤ bound) :
    ReleaseAbsValsMin bound (Ω.erase id) vs (Ω'.erase id) := by
  induction h with
  | nil Ω => exact .nil (Ω.erase id)
  | plain hplain _ ih => exact .plain hplain ih
  | @sharedBorrow Ω₀ Ω₁ ℓ vs u hgt hfresh _ ih =>
    have hne : Ident.unnamed u ≠ id := (Ident.ne_unnamed_of_unnamedId_le hid hgt).symm
    have hfresh' : (Ω₀.erase id) (.unnamed u) = none := by
      rw [State.erase_ne Ω₀ hne, hfresh]
    exact .sharedBorrow hgt hfresh'
      (by simpa [State.erase_set_ne Ω₀ (.borrowShr ℓ) hne] using ih)
  | @mutBorrow Ω₀ Ω₁ ℓ v' vs u σ τ hgtAnon hgtSym hfreshAnon hfreshSym _ hsize hty hv' ih =>
    have hne : Ident.unnamed u ≠ id := (Ident.ne_unnamed_of_unnamedId_le hid hgtAnon).symm
    have hfreshAnon' : (Ω₀.erase id) (.unnamed u) = none := by
      rw [State.erase_ne Ω₀ hne, hfreshAnon]
    have hfreshSym' : (Ω₀.erase id).FreshSym σ := by
      rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
      · simp only [State.erase_apply] at hlook
        split at hlook
        · contradiction
        · exact hfreshSym (Or.inl ⟨id', w, hlook, hcon⟩)
      · exact hfreshSym (Or.inr ⟨A, hA, hcon⟩)
    exact .mutBorrow hgtAnon hgtSym hfreshAnon' hfreshSym'
      (by simpa [State.erase_set_ne Ω₀ (.borrowMut ℓ (.sym σ τ)) hne] using ih) hsize hty hv'

theorem ReleaseAbsValsMin.lookup_eq {bound : Nat} {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsValsMin bound Ω vs Ω') {h : Hole}
    (hroot : h.root.unnamedId ≤ bound) :
    Ω'.lookup h = Ω.lookup h := by
  induction hrel with
  | nil _ => rfl
  | plain _ _ ih => exact ih
  | @sharedBorrow Ω₀ _ ℓ _ u hgt _ _ ih =>
    have hne : h.root ≠ .id (.unnamed u) := HoleRoot.ne_unnamed_of_unnamedId_le hroot hgt
    rw [ih, State.lookup_set_ne_root Ω₀ (.borrowShr ℓ) hne]
  | @mutBorrow Ω₀ _ ℓ v' _ u σ τ hgtAnon _ _ _ _ _ _ _ ih =>
    have hne : h.root ≠ .id (.unnamed u) := HoleRoot.ne_unnamed_of_unnamedId_le hroot hgtAnon
    rw [ih, State.lookup_set_ne_root Ω₀ (.borrowMut ℓ (.sym σ τ)) hne]

theorem ReleaseAbsValsMin.update_comm {bound : Nat} {Ω Ω' Ω₁ : State} {vs : List Val}
    (hrel : ReleaseAbsValsMin bound Ω vs Ω') {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω₁)
    (hroot : h.root.unnamedId ≤ bound)
    (hsym : w.maxSym ≤ bound) :
    ∃ Ω'₁, Ω'.update h w = some Ω'₁ ∧ ReleaseAbsValsMin bound Ω₁ vs Ω'₁ := by
  induction hrel generalizing Ω₁ with
  | nil _ => exact ⟨Ω₁, hupd, .nil Ω₁⟩
  | plain hplain _ ih =>
    obtain ⟨Ω'₁, hupd', hrel'⟩ := ih hupd
    exact ⟨Ω'₁, hupd', .plain hplain hrel'⟩
  | @sharedBorrow Ω₀ _ ℓ _ u hgt hfresh _ ih =>
    have hne : h.root ≠ .id (.unnamed u) := HoleRoot.ne_unnamed_of_unnamedId_le hroot hgt
    have hupd_set : (Ω₀.set (.unnamed u) (.borrowShr ℓ)).update h w =
        some (Ω₁.set (.unnamed u) (.borrowShr ℓ)) := by
      rw [State.update_set_ne_root Ω₀ (.borrowShr ℓ) w hne, hupd]
      rfl
    obtain ⟨Ω'₁, hupd', hrel'⟩ := ih hupd_set
    have hfresh' : Ω₁ (.unnamed u) = none := by
      rw [State.update_apply_ne_root hupd hne, hfresh]
    exact ⟨Ω'₁, hupd', .sharedBorrow hgt hfresh' hrel'⟩
  | @mutBorrow Ω₀ _ ℓ v' _ u σ τ hgtAnon hgtSym hfreshAnon hfreshSym _ hsize hty hv' ih =>
    have hne : h.root ≠ .id (.unnamed u) := HoleRoot.ne_unnamed_of_unnamedId_le hroot hgtAnon
    have hupd_set : (Ω₀.set (.unnamed u) (.borrowMut ℓ (.sym σ τ))).update h w =
        some (Ω₁.set (.unnamed u) (.borrowMut ℓ (.sym σ τ))) := by
      rw [State.update_set_ne_root Ω₀ (.borrowMut ℓ (.sym σ τ)) w hne, hupd]
      rfl
    obtain ⟨Ω'₁, hupd', hrel'⟩ := ih hupd_set
    have hfreshAnon' : Ω₁ (.unnamed u) = none := by
      rw [State.update_apply_ne_root hupd hne, hfreshAnon]
    have hcon_false : w.containsSym σ = Bool.false :=
      Val.containsSym_false_of_maxSym_lt (Nat.lt_of_le_of_lt hsym hgtSym)
    have hfreshSym' : Ω₁.FreshSym σ :=
      State.FreshSym.of_update hfreshSym hupd hcon_false
    exact ⟨Ω'₁, hupd', .mutBorrow hgtAnon hgtSym hfreshAnon' hfreshSym' hrel' hsize hty hv'⟩

theorem ReleaseAbsValsMin.updateAll_comm {bound : Nat} {Ω Ω' Ω₁ : State} {vs : List Val}
    (hrel : ReleaseAbsValsMin bound Ω vs Ω') {hs : List Hole} {w : Val}
    (hupds : Ω.updateAll hs w = some Ω₁)
    (hroots : ∀ h ∈ hs, h.root.unnamedId ≤ bound)
    (hsym : w.maxSym ≤ bound) :
    ∃ Ω'₁, Ω'.updateAll hs w = some Ω'₁ ∧ ReleaseAbsValsMin bound Ω₁ vs Ω'₁ := by
  induction hs generalizing Ω Ω' with
  | nil =>
    simp only [State.updateAll, Option.some.injEq] at hupds
    subst hupds
    exact ⟨Ω', rfl, hrel⟩
  | cons h hs ih =>
    simp only [State.updateAll] at hupds ⊢
    cases hupd : Ω.update h w with
    | none => simp [hupd] at hupds
    | some Ω_mid =>
      simp only [hupd] at hupds
      obtain ⟨Ω'_mid, hupd', hrel_mid⟩ :=
        hrel.update_comm hupd (hroots h (.head hs)) hsym
      rw [hupd']
      exact ih hrel_mid hupds (fun h' hh' => hroots h' (.tail h hh'))

theorem ReleaseAbsValsMin.with_abs {bound : Nat} {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsValsMin bound Ω vs Ω') {abs' : List RegionAbs}
    (habs : ∀ σ, bound < σ →
      (∃ A ∈ abs', A.containsSym σ = Bool.true) →
      (∃ A ∈ Ω.abs, A.containsSym σ = Bool.true)) :
    ReleaseAbsValsMin bound { Ω with abs := abs' } vs { Ω' with abs := abs' } := by
  induction hrel with
  | nil Ω₀ => exact .nil { Ω₀ with abs := abs' }
  | plain hplain _ ih => exact .plain hplain (ih habs)
  | sharedBorrow hgt hfresh _ ih =>
    exact .sharedBorrow hgt hfresh (ih habs)
  | @mutBorrow Ω₀ _ ℓ v' _ u σ τ hgtAnon hgtSym hfreshAnon hfreshSym _ hsize hty hv' ih =>
    have hfreshSym' : ({ Ω₀ with abs := abs' } : State).FreshSym σ := by
      rintro (⟨id, w, hlook, hcon⟩ | hA)
      · exact hfreshSym (Or.inl ⟨id, w, hlook, hcon⟩)
      · exact hfreshSym (Or.inr (habs σ hgtSym hA))
    exact .mutBorrow hgtAnon hgtSym hfreshAnon hfreshSym' (ih habs) hsize hty hv'

/-- Any `ReleaseAbsVals Ω vs Ω'` can be shifted to `ReleaseAbsValsMin bound Ω vs Ω'_min`
    for an arbitrary `bound : Nat`, such that `StateRel Ω'_min Ω'`. -/
theorem ReleaseAbsVals.exists_min_rel {Ω Ω' : State} {vs : List Val}
    (h : ReleaseAbsVals Ω vs Ω') (bound : Nat) :
    ∃ Ω'_min, ReleaseAbsValsMin bound Ω vs Ω'_min ∧ StateRel Ω'_min Ω' := by
  induction h generalizing bound with
  | nil Ω₀ => exact ⟨Ω₀, .nil Ω₀, .refl Ω₀⟩
  | plain hplain _ ih =>
    obtain ⟨Ω'_min, hmin, hrel⟩ := ih bound
    exact ⟨Ω'_min, .plain hplain hmin, hrel⟩
  | @sharedBorrow Ω₀ Ω₁ ℓ vs u hfresh _ ih =>
    obtain ⟨u', hu', hfresh_u'⟩ := Ω₀.exists_fresh_unnamed_gt (max bound u)
    have hbound_lt_u' : bound < u' := Nat.lt_of_le_of_lt (Nat.le_max_left bound u) hu'
    have hu_lt_u' : u < u' := Nat.lt_of_le_of_lt (Nat.le_max_right bound u) hu'
    have hne_u : Ident.unnamed u' ≠ .unnamed u := by
      intro hEq; injection hEq with hEq'; exact Nat.ne_of_gt hu_lt_u' hEq'
    obtain ⟨Ω'_min₀, hmin₀, hrel₀⟩ := ih u'
    let Ω_base := Ω'_min₀.erase (.unnamed u)
    have hmin_erased : ReleaseAbsValsMin u' Ω₀ vs Ω_base := by
      have h := hmin₀.erase_comm (id := .unnamed u) (Nat.le_of_lt hu_lt_u')
      rwa [State.erase_set_of_none hfresh] at h
    have hmin_set : ReleaseAbsValsMin u' (Ω₀.set (.unnamed u') (.borrowShr ℓ)) vs
        (Ω_base.set (.unnamed u') (.borrowShr ℓ)) :=
      hmin_erased.set_comm (id := .unnamed u') (v₀ := .borrowShr ℓ) (Nat.le_refl u') (Nat.zero_le u')
    have hmin_step : ReleaseAbsValsMin bound Ω₀ (.borrowShr ℓ :: vs)
        (Ω_base.set (.unnamed u') (.borrowShr ℓ)) :=
      .sharedBorrow hbound_lt_u' hfresh_u' (hmin_set.mono (Nat.le_of_lt hbound_lt_u'))
    have hbase_u : Ω_base (.unnamed u) = none := Ω'_min₀.erase_self (.unnamed u)
    have hbase_u' : Ω_base (.unnamed u') = none := by
      rw [State.erase_ne Ω'_min₀ hne_u,
          hmin₀.apply_le_bound (id := .unnamed u') (Nat.le_refl u'),
          State.set_ne Ω₀ _ hne_u, hfresh_u']
    have hmin₀_u : Ω'_min₀ (.unnamed u) = some (.borrowShr ℓ) := by
      rw [hmin₀.apply_le_bound (id := .unnamed u) (Nat.le_of_lt hu_lt_u'),
          State.set_self Ω₀ (.unnamed u) (.borrowShr ℓ)]
    have hset_base_u : Ω_base.set (.unnamed u) (.borrowShr ℓ) = Ω'_min₀ :=
      State.set_erase_of_eq hmin₀_u
    have hrel_rename : StateRel (Ω_base.set (.unnamed u') (.borrowShr ℓ)) Ω'_min₀ := by
      rw [← hset_base_u]
      exact StateRel.rename_unnamed hbase_u' hbase_u rfl
    exact ⟨Ω_base.set (.unnamed u') (.borrowShr ℓ), hmin_step, .trans hrel_rename hrel₀⟩
  | @mutBorrow Ω₀ Ω₁ ℓ v' vs u σ τ hfreshAnon hfreshSym _ hsize hty hv' ih =>
    obtain ⟨u', hu', hfresh_u'⟩ := Ω₀.exists_fresh_unnamed_gt (max bound u)
    obtain ⟨σ', hσ', hfresh_σ'⟩ := Ω₀.exists_fresh_sym_gt (max bound σ)
    let b₁ := max u' σ'
    have hbound_lt_u' : bound < u' := Nat.lt_of_le_of_lt (Nat.le_max_left bound u) hu'
    have hu_lt_u' : u < u' := Nat.lt_of_le_of_lt (Nat.le_max_right bound u) hu'
    have hbound_lt_σ' : bound < σ' := Nat.lt_of_le_of_lt (Nat.le_max_left bound σ) hσ'
    have hσ_lt_σ' : σ < σ' := Nat.lt_of_le_of_lt (Nat.le_max_right bound σ) hσ'
    have hu'_le_b₁ : u' ≤ b₁ := Nat.le_max_left u' σ'
    have hσ'_le_b₁ : σ' ≤ b₁ := Nat.le_max_right u' σ'
    have hu_le_b₁ : u ≤ b₁ := Nat.le_trans (Nat.le_of_lt hu_lt_u') hu'_le_b₁
    have hσ_le_b₁ : σ ≤ b₁ := Nat.le_trans (Nat.le_of_lt hσ_lt_σ') hσ'_le_b₁
    have hbound_le_b₁ : bound ≤ b₁ := Nat.le_trans (Nat.le_of_lt hbound_lt_u') hu'_le_b₁
    have hne_u : Ident.unnamed u' ≠ .unnamed u := by
      intro hEq; injection hEq with hEq'; exact Nat.ne_of_gt hu_lt_u' hEq'
    obtain ⟨Ω'_min₀, hmin₀, hrel₀⟩ := ih b₁
    let Ω_base := Ω'_min₀.erase (.unnamed u)
    have hmin_erased : ReleaseAbsValsMin b₁ Ω₀ vs Ω_base := by
      have h := hmin₀.erase_comm (id := .unnamed u) hu_le_b₁
      rwa [State.erase_set_of_none hfreshAnon] at h
    have hmin_set : ReleaseAbsValsMin b₁ (Ω₀.set (.unnamed u') (.borrowMut ℓ (.sym σ' τ))) vs
        (Ω_base.set (.unnamed u') (.borrowMut ℓ (.sym σ' τ))) :=
      hmin_erased.set_comm (id := .unnamed u') (v₀ := .borrowMut ℓ (.sym σ' τ)) hu'_le_b₁ hσ'_le_b₁
    have hmin_step : ReleaseAbsValsMin bound Ω₀ (.borrowMut ℓ v' :: vs)
        (Ω_base.set (.unnamed u') (.borrowMut ℓ (.sym σ' τ))) :=
      .mutBorrow hbound_lt_u' hbound_lt_σ' hfresh_u' hfresh_σ'
        (hmin_set.mono hbound_le_b₁) hsize hty hv'
    have hbase_u : Ω_base (.unnamed u) = none := Ω'_min₀.erase_self (.unnamed u)
    have hbase_u' : Ω_base (.unnamed u') = none := by
      rw [State.erase_ne Ω'_min₀ hne_u,
          hmin₀.apply_le_bound (id := .unnamed u') hu'_le_b₁,
          State.set_ne Ω₀ _ hne_u, hfresh_u']
    have hmin₀_u : Ω'_min₀ (.unnamed u) = some (.borrowMut ℓ (.sym σ τ)) := by
      rw [hmin₀.apply_le_bound (id := .unnamed u) hu_le_b₁,
          State.set_self Ω₀ (.unnamed u) (.borrowMut ℓ (.sym σ τ))]
    have hset_base_u : Ω_base.set (.unnamed u) (.borrowMut ℓ (.sym σ τ)) = Ω'_min₀ :=
      State.set_erase_of_eq hmin₀_u
    have hrel_rename_u : StateRel (Ω_base.set (.unnamed u') (.borrowMut ℓ (.sym σ' τ)))
        (Ω_base.set (.unnamed u) (.borrowMut ℓ (.sym σ' τ))) :=
      StateRel.rename_unnamed hbase_u' hbase_u rfl
    have hfresh_σ_base : Ω_base.FreshSym σ :=
      hmin_erased.containsSym_false_le_bound hσ_le_b₁ hfreshSym
    have hfresh_σ_set : (Ω_base.set (.unnamed u) (.borrowMut ℓ (.sym σ' τ))).FreshSym σ := by
      have hne_σ : (σ == σ') = Bool.false :=
        beq_false_of_ne (Nat.ne_of_lt hσ_lt_σ')
      exact State.FreshSym.of_update (h := .id (.unnamed u)) hfresh_σ_base rfl
        (by simp [Val.containsSym, hne_σ])
    have hrel_rename_σ : StateRel (Ω_base.set (.unnamed u) (.borrowMut ℓ (.sym σ' τ))) Ω'_min₀ := by
      rw [← hset_base_u]
      exact StateRel.rename_mutBorrow_sym hfresh_σ_set
    exact ⟨Ω_base.set (.unnamed u') (.borrowMut ℓ (.sym σ' τ)),
      hmin_step, .trans hrel_rename_u (.trans hrel_rename_σ hrel₀)⟩

theorem ReleaseAbsVals.swap_head {Ω Ω' : State} {x y : Val} {vs : List Val}
    (h : ReleaseAbsVals Ω (y :: x :: vs) Ω') :
    ReleaseAbsVals Ω (x :: y :: vs) Ω' := by
  cases h with
  | plain hy hrest =>
    cases hrest with
    | plain hx hrest' => exact .plain hx (.plain hy hrest')
    | sharedBorrow hfresh hrest' => exact .sharedBorrow hfresh (.plain hy hrest')
    | mutBorrow hfreshAnon hfreshSym hrest' hsize hty hv' =>
      exact .mutBorrow hfreshAnon hfreshSym (.plain hy hrest') hsize hty hv'
  | @sharedBorrow _ _ ℓ₁ _ u₁ hfresh₁ hrest =>
    cases hrest with
    | plain hx hrest' =>
      exact .plain hx (.sharedBorrow hfresh₁ hrest')
    | @sharedBorrow _ _ ℓ₂ _ u₂ hfresh₂ hrest' =>
      have hne : Ident.unnamed u₁ ≠ .unnamed u₂ := by
        intro hEq
        rw [← hEq, State.set_self] at hfresh₂
        contradiction
      have hfresh₂' : Ω (.unnamed u₂) = none := by
        rwa [State.set_ne Ω _ hne.symm] at hfresh₂
      have hfresh₁' : (Ω.set (.unnamed u₂) (.borrowShr ℓ₂)) (.unnamed u₁) = none := by
        rw [State.set_ne Ω _ hne, hfresh₁]
      rw [State.set_set_comm Ω (.borrowShr ℓ₁) (.borrowShr ℓ₂) hne] at hrest'
      exact .sharedBorrow hfresh₂' (.sharedBorrow hfresh₁' hrest')
    | @mutBorrow _ _ ℓ₂ v₂ _ u₂ σ₂ τ₂ hfreshAnon₂ hfreshSym₂ hrest' hsize₂ hty₂ hv₂ =>
      have hne : Ident.unnamed u₁ ≠ .unnamed u₂ := by
        intro hEq
        rw [← hEq, State.set_self] at hfreshAnon₂
        contradiction
      have hfreshAnon₂' : Ω (.unnamed u₂) = none := by
        rwa [State.set_ne Ω _ hne.symm] at hfreshAnon₂
      have hfreshSym₂' : Ω.FreshSym σ₂ := by
        intro hcon
        apply hfreshSym₂
        rcases hcon with ⟨id, w, hlook, hcon_w⟩ | hA
        · by_cases hid : id = .unnamed u₁
          · subst hid; rw [ hfresh₁] at hlook; contradiction
          · exact Or.inl ⟨id, w, by rw [State.set_ne Ω _ hid, hlook], hcon_w⟩
        · exact Or.inr hA
      have hfresh₁' : (Ω.set (.unnamed u₂) (.borrowMut ℓ₂ (.sym σ₂ τ₂))) (.unnamed u₁) = none := by
        rw [State.set_ne Ω _ hne, hfresh₁]
      rw [State.set_set_comm Ω (.borrowShr ℓ₁) (.borrowMut ℓ₂ (.sym σ₂ τ₂)) hne] at hrest'
      exact .mutBorrow hfreshAnon₂' hfreshSym₂' (.sharedBorrow hfresh₁' hrest') hsize₂ hty₂ hv₂
  | @mutBorrow _ _ ℓ₁ v₁ _ u₁ σ₁ τ₁ hfreshAnon₁ hfreshSym₁ hrest hsize₁ hty₁ hv₁ =>
    cases hrest with
    | plain hx hrest' =>
      exact .plain hx (.mutBorrow hfreshAnon₁ hfreshSym₁ hrest' hsize₁ hty₁ hv₁)
    | @sharedBorrow _ _ ℓ₂ _ u₂ hfresh₂ hrest' =>
      have hne : Ident.unnamed u₁ ≠ .unnamed u₂ := by
        intro hEq
        rw [← hEq, State.set_self] at hfresh₂
        contradiction
      have hfresh₂' : Ω (.unnamed u₂) = none := by
        rwa [State.set_ne Ω _ hne.symm] at hfresh₂
      have hfreshAnon₁' : (Ω.set (.unnamed u₂) (.borrowShr ℓ₂)) (.unnamed u₁) = none := by
        rw [State.set_ne Ω _ hne, hfreshAnon₁]
      have hfreshSym₁' : (Ω.set (.unnamed u₂) (.borrowShr ℓ₂)).FreshSym σ₁ :=
        State.FreshSym.of_update (h := .id (.unnamed u₂)) hfreshSym₁ rfl rfl
      rw [State.set_set_comm Ω (.borrowMut ℓ₁ (.sym σ₁ τ₁)) (.borrowShr ℓ₂) hne] at hrest'
      exact .sharedBorrow hfresh₂' (.mutBorrow hfreshAnon₁' hfreshSym₁' hrest' hsize₁ hty₁ hv₁)
    | @mutBorrow _ _ ℓ₂ v₂ _ u₂ σ₂ τ₂ hfreshAnon₂ hfreshSym₂ hrest' hsize₂ hty₂ hv₂ =>
      have hne : Ident.unnamed u₁ ≠ .unnamed u₂ := by
        intro hEq
        rw [← hEq, State.set_self] at hfreshAnon₂
        contradiction
      have hfreshAnon₂' : Ω (.unnamed u₂) = none := by
        rwa [State.set_ne Ω _ hne.symm] at hfreshAnon₂
      have hne_σ : σ₁ ≠ σ₂ := by
        intro hEq
        subst hEq
        apply hfreshSym₂
        exact Or.inl ⟨.unnamed u₁, .borrowMut ℓ₁ (.sym σ₁ τ₁),
          State.set_self Ω (.unnamed u₁) _, by simp [Val.containsSym]⟩
      have hfreshSym₂' : Ω.FreshSym σ₂ := by
        intro hcon
        apply hfreshSym₂
        rcases hcon with ⟨id, w, hlook, hcon_w⟩ | hA
        · by_cases hid : id = .unnamed u₁
          · subst hid; rw [hfreshAnon₁] at hlook; contradiction
          · exact Or.inl ⟨id, w, by rw [State.set_ne Ω _ hid, hlook], hcon_w⟩
        · exact Or.inr hA
      have hfreshAnon₁' : (Ω.set (.unnamed u₂) (.borrowMut ℓ₂ (.sym σ₂ τ₂))) (.unnamed u₁) = none := by
        rw [State.set_ne Ω _ hne, hfreshAnon₁]
      have hfreshSym₁' : (Ω.set (.unnamed u₂) (.borrowMut ℓ₂ (.sym σ₂ τ₂))).FreshSym σ₁ := by
        have hbeq : (σ₁ == σ₂) = Bool.false := beq_false_of_ne hne_σ
        exact State.FreshSym.of_update (h := .id (.unnamed u₂)) hfreshSym₁ rfl
          (by simp [Val.containsSym, hbeq])
      rw [State.set_set_comm Ω (.borrowMut ℓ₁ (.sym σ₁ τ₁)) (.borrowMut ℓ₂ (.sym σ₂ τ₂)) hne] at hrest'
      exact .mutBorrow hfreshAnon₂' hfreshSym₂'
        (.mutBorrow hfreshAnon₁' hfreshSym₁' hrest' hsize₁ hty₁ hv₁) hsize₂ hty₂ hv₂

theorem ReleaseAbsVals.of_perm {Ω Ω' : State} {vs₁ vs₂ : List Val}
    (hperm : vs₁.Perm vs₂) (hrel : ReleaseAbsVals Ω vs₂ Ω') :
    ReleaseAbsVals Ω vs₁ Ω' := by
  induction hperm generalizing Ω with
  | nil => exact hrel
  | cons x _ ih =>
    cases hrel with
    | plain hplain hrest => exact .plain hplain (ih hrest)
    | sharedBorrow hfresh hrest => exact .sharedBorrow hfresh (ih hrest)
    | mutBorrow hfreshAnon hfreshSym hrest hsize hty hv' =>
      exact .mutBorrow hfreshAnon hfreshSym (ih hrest) hsize hty hv'
  | swap x y l => exact hrel.swap_head
  | trans _ _ ih₁ ih₂ => exact ih₁ (ih₂ hrel)

theorem ReleaseAbsVals.mem_cases {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω vs Ω') {w : Val} (hw : w ∈ vs) :
    w.hasNoLoansOrBorrows = Bool.true ∨
    (∃ ℓ, w = .borrowShr ℓ) ∨
    (∃ ℓ v', w = .borrowMut ℓ v') := by
  obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hw
  have hperm : (w :: (pre ++ suf)).Perm (pre ++ w :: suf) := List.perm_middle.symm
  have hrel' := hrel.of_perm hperm
  cases hrel' with
  | plain hplain _ => exact Or.inl hplain
  | sharedBorrow _ _ => exact Or.inr (Or.inl ⟨_, rfl⟩)
  | mutBorrow _ _ _ _ _ _ => exact Or.inr (Or.inr ⟨_, _, rfl⟩)

theorem ReleaseAbsVals.not_loanShr_mem {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω vs Ω') {ℓ : Loan} {v : Val} :
    Val.loanShr ℓ v ∉ vs := by
  intro hmem
  rcases hrel.mem_cases hmem with hplain | ⟨_, hEq⟩ | ⟨_, _, hEq⟩
  · simp [Val.hasNoLoansOrBorrows] at hplain
  · cases hEq
  · cases hEq

theorem ReleaseAbsVals.not_loanMut_mem {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω vs Ω') {ℓ : Loan} {τ : Ty} :
    Val.loanMut ℓ τ ∉ vs := by
  intro hmem
  rcases hrel.mem_cases hmem with hplain | ⟨_, hEq⟩ | ⟨_, _, hEq⟩
  · simp [Val.hasNoLoansOrBorrows] at hplain
  · cases hEq
  · cases hEq

theorem ReleaseAbsVals.insert_plain_iff {Ω Ω' : State} {pre suf : List Val} {v : Val}
    (hplain : v.hasNoLoansOrBorrows = Bool.true) :
    ReleaseAbsVals Ω (pre ++ [v] ++ suf) Ω' ↔ ReleaseAbsVals Ω (pre ++ suf) Ω' := by
  have hperm : (v :: (pre ++ suf)).Perm (pre ++ [v] ++ suf) := by
    simpa using (List.perm_middle (l₁ := pre) (a := v) (l₂ := suf)).symm
  constructor
  · intro hrel
    have hrel' := hrel.of_perm hperm
    cases hrel' with
    | plain _ hrest => exact hrest
    | sharedBorrow _ _ => simp [Val.hasNoLoansOrBorrows] at hplain
    | mutBorrow _ _ _ _ _ _ => simp [Val.hasNoLoansOrBorrows] at hplain
  · intro hrel
    exact (ReleaseAbsVals.plain hplain hrel).of_perm hperm.symm

theorem ReleaseAbsVals.append_iff {Ω Ω' : State} {vs₁ vs₂ : List Val} :
    ReleaseAbsVals Ω (vs₁ ++ vs₂) Ω' ↔
    ∃ Ω_mid, ReleaseAbsVals Ω vs₁ Ω_mid ∧ ReleaseAbsVals Ω_mid vs₂ Ω' := by
  induction vs₁ generalizing Ω with
  | nil =>
    simp only [List.nil_append]
    exact ⟨fun h => ⟨Ω, .nil Ω, h⟩, fun ⟨_, h₁, h₂⟩ => by cases h₁; exact h₂⟩
  | cons v vs₁ ih =>
    simp only [List.cons_append]
    constructor
    · intro h
      cases h with
      | plain hplain hrest =>
        obtain ⟨Ω_mid, h₁, h₂⟩ := ih.mp hrest
        exact ⟨Ω_mid, .plain hplain h₁, h₂⟩
      | sharedBorrow hfresh hrest =>
        obtain ⟨Ω_mid, h₁, h₂⟩ := ih.mp hrest
        exact ⟨Ω_mid, .sharedBorrow hfresh h₁, h₂⟩
      | mutBorrow hfreshAnon hfreshSym hrest hsize hty hv' =>
        obtain ⟨Ω_mid, h₁, h₂⟩ := ih.mp hrest
        exact ⟨Ω_mid, .mutBorrow hfreshAnon hfreshSym h₁ hsize hty hv', h₂⟩
    · rintro ⟨Ω_mid, h₁, h₂⟩
      cases h₁ with
      | plain hplain hrest =>
        exact .plain hplain (ih.mpr ⟨Ω_mid, hrest, h₂⟩)
      | sharedBorrow hfresh hrest =>
        exact .sharedBorrow hfresh (ih.mpr ⟨Ω_mid, hrest, h₂⟩)
      | mutBorrow hfreshAnon hfreshSym hrest hsize hty hv' =>
        exact .mutBorrow hfreshAnon hfreshSym (ih.mpr ⟨Ω_mid, hrest, h₂⟩) hsize hty hv'

theorem ReleaseAbsValsMin.append_iff {bound : Nat} {Ω Ω' : State} {vs₁ vs₂ : List Val} :
    ReleaseAbsValsMin bound Ω (vs₁ ++ vs₂) Ω' ↔
    ∃ Ω_mid, ReleaseAbsValsMin bound Ω vs₁ Ω_mid ∧ ReleaseAbsValsMin bound Ω_mid vs₂ Ω' := by
  induction vs₁ generalizing Ω with
  | nil =>
    simp only [List.nil_append]
    exact ⟨fun h => ⟨Ω, .nil Ω, h⟩, fun ⟨_, h₁, h₂⟩ => by cases h₁; exact h₂⟩
  | cons v vs₁ ih =>
    simp only [List.cons_append]
    constructor
    · intro h
      cases h with
      | plain hplain hrest =>
        obtain ⟨Ω_mid, h₁, h₂⟩ := ih.mp hrest
        exact ⟨Ω_mid, .plain hplain h₁, h₂⟩
      | sharedBorrow hgt hfresh hrest =>
        obtain ⟨Ω_mid, h₁, h₂⟩ := ih.mp hrest
        exact ⟨Ω_mid, .sharedBorrow hgt hfresh h₁, h₂⟩
      | mutBorrow hgtAnon hgtSym hfreshAnon hfreshSym hrest hsize hty hv' =>
        obtain ⟨Ω_mid, h₁, h₂⟩ := ih.mp hrest
        exact ⟨Ω_mid, .mutBorrow hgtAnon hgtSym hfreshAnon hfreshSym h₁ hsize hty hv', h₂⟩
    · rintro ⟨Ω_mid, h₁, h₂⟩
      cases h₁ with
      | plain hplain hrest =>
        exact .plain hplain (ih.mpr ⟨Ω_mid, hrest, h₂⟩)
      | sharedBorrow hgt hfresh hrest =>
        exact .sharedBorrow hgt hfresh (ih.mpr ⟨Ω_mid, hrest, h₂⟩)
      | mutBorrow hgtAnon hgtSym hfreshAnon hfreshSym hrest hsize hty hv' =>
        exact .mutBorrow hgtAnon hgtSym hfreshAnon hfreshSym (ih.mpr ⟨Ω_mid, hrest, h₂⟩) hsize hty hv'

@[simp]
theorem Val.hasNoLoansOrBorrows_substLoan (ℓ₁ ℓ₀ : Loan) (v : Val) :
    (v.substLoan ℓ₁ ℓ₀).hasNoLoansOrBorrows = v.hasNoLoansOrBorrows := by
  induction v <;> simp_all [Val.substLoan, Val.hasNoLoansOrBorrows]

@[simp]
theorem Val.containsSym_substLoan (ℓ₁ ℓ₀ : Loan) (v : Val) (σ : SymId) :
    (v.substLoan ℓ₁ ℓ₀).containsSym σ = v.containsSym σ := by
  induction v <;> simp_all [Val.substLoan, Val.containsSym]

@[simp]
theorem RegionAbs.containsSym_substLoan (ℓ₁ ℓ₀ : Loan) (A : RegionAbs) (σ : SymId) :
    (A.substLoan ℓ₁ ℓ₀).containsSym σ = A.containsSym σ := by
  simp [RegionAbs.substLoan, RegionAbs.containsSym, Function.comp_def]

theorem State.containsSym_substLoan_iff {Ω : State} {ℓ₁ ℓ₀ : Loan} {σ : SymId} :
    (Ω.substLoan ℓ₁ ℓ₀).containsSym σ ↔ Ω.containsSym σ := by
  constructor
  · rintro (⟨id, w, hlook, hcon⟩ | ⟨A', hA', hcon⟩)
    · simp only [State.substLoan_apply, Option.map_eq_some_iff] at hlook
      obtain ⟨v, hv, rfl⟩ := hlook
      rw [Val.containsSym_substLoan] at hcon
      exact Or.inl ⟨id, v, hv, hcon⟩
    · simp only [State.substLoan, List.mem_map] at hA'
      obtain ⟨A, hA, rfl⟩ := hA'
      rw [RegionAbs.containsSym_substLoan] at hcon
      exact Or.inr ⟨A, hA, hcon⟩
  · rintro (⟨id, v, hv, hcon⟩ | ⟨A, hA, hcon⟩)
    · refine Or.inl ⟨id, v.substLoan ℓ₁ ℓ₀, ?_, ?_⟩
      · simp [hv]
      · rwa [Val.containsSym_substLoan]
    · refine Or.inr ⟨A.substLoan ℓ₁ ℓ₀, ?_, ?_⟩
      · simp only [State.substLoan, List.mem_map]
        exact ⟨A, hA, rfl⟩
      · rwa [RegionAbs.containsSym_substLoan]

theorem State.FreshSym.substLoan_iff {Ω : State} {ℓ₁ ℓ₀ : Loan} {σ : SymId} :
    (Ω.substLoan ℓ₁ ℓ₀).FreshSym σ ↔ Ω.FreshSym σ :=
  not_congr State.containsSym_substLoan_iff

theorem State.substLoan_set (Ω : State) (ℓ₁ ℓ₀ : Loan) (id : Ident) (w : Val) :
    (Ω.set id w).substLoan ℓ₁ ℓ₀ = (Ω.substLoan ℓ₁ ℓ₀).set id (w.substLoan ℓ₁ ℓ₀) := by
  apply State.ext
  · intro id'
    simp only [State.substLoan_apply, State.set_apply]
    split <;> rfl
  · rfl

theorem ReleaseAbsValsMin.of_substLoan {bound : Nat} {Ω Ω' : State} {vs : List Val} {ℓ₁ ℓ₀ : Loan}
    (h : ReleaseAbsValsMin bound (Ω.substLoan ℓ₁ ℓ₀) (vs.map (Val.substLoan ℓ₁ ℓ₀)) Ω') :
    ∃ Ω₁, ReleaseAbsValsMin bound Ω vs Ω₁ ∧ Ω' = Ω₁.substLoan ℓ₁ ℓ₀ := by
  induction vs generalizing Ω with
  | nil =>
    cases h with
    | nil _ => exact ⟨Ω, .nil Ω, rfl⟩
  | cons v vs ih =>
    simp only [List.map_cons] at h
    cases v with
    | borrowShr ℓ =>
      simp only [Val.substLoan] at h
      cases h with
      | plain hplain _ => simp [Val.hasNoLoansOrBorrows] at hplain
      | @sharedBorrow _ _ _ _ u hgt hfresh hrest =>
        have hfresh' : Ω (.unnamed u) = none :=
          (Ω.substLoan_eq_none_iff (.unnamed u) ℓ₁ ℓ₀).mp hfresh
        have hset_eq : (Ω.substLoan ℓ₁ ℓ₀).set (.unnamed u) (.borrowShr (if ℓ == ℓ₀ then ℓ₁ else ℓ)) =
            (Ω.set (.unnamed u) (.borrowShr ℓ)).substLoan ℓ₁ ℓ₀ := by
          rw [State.substLoan_set]; rfl
        rw [hset_eq] at hrest
        obtain ⟨Ω₁, hrel₁, hEq⟩ := ih hrest
        exact ⟨Ω₁, .sharedBorrow hgt hfresh' hrel₁, hEq⟩
    | borrowMut ℓ v' =>
      simp only [Val.substLoan] at h
      cases h with
      | plain hplain _ => simp [Val.hasNoLoansOrBorrows] at hplain
      | @mutBorrow _ _ _ _ _ u σ τ hgtAnon hgtSym hfreshAnon hfreshSym hrest hsize hty hv' =>
        have hfreshAnon' : Ω (.unnamed u) = none :=
          (Ω.substLoan_eq_none_iff (.unnamed u) ℓ₁ ℓ₀).mp hfreshAnon
        have hfreshSym' : Ω.FreshSym σ :=
          State.FreshSym.substLoan_iff.mp hfreshSym
        have hsize' : v'.sizeof = τ.sizeof := by
          rwa [Val.sizeof_substLoan] at hsize
        have hty' : v'.ty = τ := by
          rwa [Val.ty_substLoan] at hty
        have hv'' : v'.hasNoLoansOrBorrows = Bool.true := by
          rwa [Val.hasNoLoansOrBorrows_substLoan] at hv'
        have hset_eq : (Ω.substLoan ℓ₁ ℓ₀).set (.unnamed u)
              (.borrowMut (if ℓ == ℓ₀ then ℓ₁ else ℓ) (.sym σ τ)) =
            (Ω.set (.unnamed u) (.borrowMut ℓ (.sym σ τ))).substLoan ℓ₁ ℓ₀ := by
          rw [State.substLoan_set]; rfl
        rw [hset_eq] at hrest
        obtain ⟨Ω₁, hrel₁, hEq⟩ := ih hrest
        exact ⟨Ω₁, .mutBorrow hgtAnon hgtSym hfreshAnon' hfreshSym' hrel₁ hsize' hty' hv'', hEq⟩
    | lit _ | left _ _ | right _ _ | pair _ _ | bot _ | loanMut _ _ | loanShr _ _ | borrowRes _ | sym _ _ | ignored _ =>
      cases h with
      | plain hplain hrest =>
        rw [Val.hasNoLoansOrBorrows_substLoan] at hplain
        obtain ⟨Ω₁, hrel₁, hEq⟩ := ih hrest
        exact ⟨Ω₁, .plain hplain hrel₁, hEq⟩

theorem ReleaseAbsValsMin.freshLoan {bound : Nat} {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsValsMin bound Ω vs Ω') {ℓ₀ : Loan}
    (hvs : ∀ w ∈ vs, w.containsLoan ℓ₀ = Bool.false)
    (hfresh : Ω.FreshLoan ℓ₀) :
    Ω'.FreshLoan ℓ₀ := by
  induction hrel with
  | nil _ => exact hfresh
  | plain _ _ ih =>
    exact ih (fun w hw => hvs w (.tail _ hw)) hfresh
  | @sharedBorrow _ _ ℓ _ u _ _ _ ih =>
    apply ih (fun w hw => hvs w (.tail _ hw))
    have hcon : (Val.borrowShr ℓ).containsLoan ℓ₀ = Bool.false := hvs (.borrowShr ℓ) (.head _)
    exact State.FreshLoan.of_update (h := .id (.unnamed u)) hfresh rfl hcon
  | @mutBorrow _ _ ℓ v' _ u σ τ _ _ _ _ _ _ _ _ ih =>
    apply ih (fun w hw => hvs w (.tail _ hw))
    have hcon₀ : (Val.borrowMut ℓ v').containsLoan ℓ₀ = Bool.false := hvs (.borrowMut ℓ v') (.head _)
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hcon₀
    exact State.FreshLoan.of_update (h := .id (.unnamed u)) hfresh rfl
      (by simp [Val.containsLoan, hcon₀.1])

theorem ReleaseAbsValsMin.not_containsBorrowShrRes {bound : Nat} {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsValsMin bound Ω vs Ω') {ℓ₀ : Loan}
    (hvs : ∀ w ∈ vs, w.containsBorrowShrRes ℓ₀ = Bool.false)
    (hno : ¬ Ω.containsBorrowShrRes ℓ₀) :
    ¬ Ω'.containsBorrowShrRes ℓ₀ := by
  induction hrel with
  | nil _ => exact hno
  | plain _ _ ih =>
    exact ih (fun w hw => hvs w (.tail _ hw)) hno
  | @sharedBorrow _ _ ℓ _ u _ _ _ ih =>
    apply ih (fun w hw => hvs w (.tail _ hw))
    have hcon : (Val.borrowShr ℓ).containsBorrowShrRes ℓ₀ = Bool.false := hvs (.borrowShr ℓ) (.head _)
    exact State.not_containsBorrowShrRes_of_update (h := .id (.unnamed u)) hno rfl hcon
  | @mutBorrow _ _ ℓ v' _ u σ τ _ _ _ _ _ _ _ _ ih =>
    apply ih (fun w hw => hvs w (.tail _ hw))
    exact State.not_containsBorrowShrRes_of_update (h := .id (.unnamed u)) hno rfl rfl

theorem State.lookup_with_abs_of_not_insideAbs (Ω : State) (abs' : List RegionAbs)
    {h : Hole} (hnotAbs : h.insideAbs = Bool.false) :
    ({ Ω with abs := abs' } : State).lookup h = Ω.lookup h := by
  induction h with
  | id _ => rfl
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h₀ δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    cases δ <;> simp [State.lookup, ih hnotAbs]

theorem State.update_with_abs_of_not_insideAbs {Ω Ω' : State} (abs' : List RegionAbs)
    {h : Hole} {w : Val} (hnotAbs : h.insideAbs = Bool.false)
    (hupd : Ω.update h w = some Ω') :
    ({ Ω with abs := abs' } : State).update h w = some { Ω' with abs := abs' } := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    rfl
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h₀ δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    have hlook_eq := State.lookup_with_abs_of_not_insideAbs Ω abs' hnotAbs
    cases δ <;> simp only [State.update] at hupd ⊢ <;> rw [hlook_eq]
    · split at hupd <;> try contradiction
      exact ih hnotAbs hupd
    · split at hupd <;> try contradiction
      exact ih hnotAbs hupd
    · split at hupd <;> try contradiction
      exact ih hnotAbs hupd
    · split at hupd <;> try contradiction
      exact ih hnotAbs hupd
    · split at hupd <;> try contradiction
      exact ih hnotAbs hupd
    · split at hupd <;> try contradiction
      exact ih hnotAbs hupd

/-- Extract the region abstraction ID of a `HoleRoot` (`none` for environment identifiers). -/
def HoleRoot.absId? : HoleRoot → Option AbsId
  | .id _ => none
  | .abs absId _ => some absId

@[simp]
private theorem Hole.absId?_eq_root_absId? (h : Hole) :
    h.absId? = h.root.absId? := by
  induction h with
  | id _ | abs _ _ => rfl
  | step _ _ ih => exact ih

private theorem Hole.uniqueAbsIn_iff_countP {h : Hole} {Ω : State} :
    h.UniqueAbsIn Ω ↔
      (∀ absId, h.root.absId? = some absId → Ω.abs.countP (fun B => B.absId == absId) ≤ 1) := by
  unfold Hole.UniqueAbsIn State.UniqueAbsAt
  rw [Hole.absId?_eq_root_absId?]
  cases h.root.absId? with
  | none => simp
  | some a =>
    constructor
    · intro hcnt absId hEq; injection hEq with hEq'; subst hEq'; exact hcnt
    · intro hall; exact hall a rfl

private theorem Hole.absId?_append (h : Hole) (vh : ValHole) :
    (h.append vh).absId? = h.absId? := by
  induction vh with
  | here => rfl
  | step _ _ ih => exact ih

private theorem Hole.uniqueAbsIn_append_iff (h : Hole) (vh : ValHole) (Ω : State) :
    (h.append vh).UniqueAbsIn Ω ↔ h.UniqueAbsIn Ω := by
  unfold Hole.UniqueAbsIn
  rw [Hole.absId?_append]

private theorem State.uniqueAbsAt_of_update_inv {Ω Ω' : State} {h : Hole} {w : Val} {a : AbsId}
    (hupd : Ω.update h w = some Ω') (huniq : Ω'.UniqueAbsAt a) :
    Ω.UniqueAbsAt a := by
  induction h generalizing Ω w Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd; exact huniq
  | abs absId idx =>
    simp only [State.update] at hupd
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd <;> simp only [Option.some.injEq, reduceCtorEq] at hupd
      subst hupd
      exact (State.uniqueAbsAt_updateAbsVals Ω absId _ a).mp huniq
  | step h δ ih =>
    cases δ <;> simp only [State.update] at hupd
    all_goals
      split at hupd <;> try contradiction
      exact ih ‹_› huniq

private theorem State.uniqueAbsAt_of_pushAbsList {Ω : State} {As : List RegionAbs} {a : AbsId}
    (huniq : (Ω.pushAbsList As).UniqueAbsAt a) :
    Ω.UniqueAbsAt a := by
  simp only [State.UniqueAbsAt, State.pushAbsList, List.countP_append] at huniq ⊢
  omega

private theorem State.uniqueAbsAt_of_removeAbs_ne {Ω : State} {a b : AbsId}
    (hne : a ≠ b) (huniq : (Ω.removeAbs b).UniqueAbsAt a) :
    Ω.UniqueAbsAt a := by
  simp only [State.UniqueAbsAt, State.removeAbs] at huniq ⊢
  have hEq : (Ω.abs.filter (fun B => B.absId != b)).countP (fun B => B.absId == a) =
      Ω.abs.countP (fun B => B.absId == a) := by
    induction Ω.abs with
    | nil => rfl
    | cons B Bs ih =>
      by_cases hb : B.absId = b
      · simp [hb, hne.symm, ih]
      · simp [List.countP_cons, hb, ih]
  omega

@[simp]
theorem State.removeAbs_set (Ω : State) (id : Ident) (w : Val) (absId : AbsId) :
    (Ω.set id w).removeAbs absId = (Ω.removeAbs absId).set id w := rfl

@[simp]
theorem State.removeAbs_erase (Ω : State) (id : Ident) (absId : AbsId) :
    (Ω.erase id).removeAbs absId = (Ω.removeAbs absId).erase id := rfl

theorem State.removeAbs_comm (Ω : State) (absId₁ absId₂ : AbsId) :
    (Ω.removeAbs absId₁).removeAbs absId₂ = (Ω.removeAbs absId₂).removeAbs absId₁ := by
  cases Ω with
  | mk env abs =>
    simp only [State.removeAbs, State.mk.injEq, true_and]
    rw [List.filter_filter, List.filter_filter]
    congr 1
    funext A
    exact Bool.and_comm _ _

theorem State.findAbs?_removeAbs_ne (Ω : State) {absId₁ absId₂ : AbsId}
    (hne : absId₁ ≠ absId₂) :
    (Ω.removeAbs absId₂).findAbs? absId₁ = Ω.findAbs? absId₁ := by
  cases Ω with
  | mk env abs =>
    simp only [State.removeAbs, State.findAbs?]
    induction abs with
    | nil => rfl
    | cons B Bs ih =>
      simp only [List.filter_cons, List.find?_cons]
      by_cases h₁ : B.absId == absId₁
      · have hEq : B.absId = absId₁ := eq_of_beq h₁
        have h₂ : (B.absId != absId₂) = Bool.true := by
          simp [bne_iff_ne, hEq, hne]
        simp [h₁, h₂]
      · by_cases h₂ : B.absId != absId₂ <;> simp [h₁, h₂, ih]

theorem State.findAbs?_removeAbs_self (Ω : State) (absId : AbsId) :
    (Ω.removeAbs absId).findAbs? absId = none := by
  cases Ω with
  | mk env abs =>
    simp only [State.removeAbs, State.findAbs?]
    induction abs with
    | nil => rfl
    | cons B Bs ih =>
      simp only [List.filter_cons]
      by_cases h : B.absId != absId
      · have hfalse : (B.absId == absId) = Bool.false := by
          simpa [bne] using h
        simp [h, hfalse, ih]
      · simp [h, ih]

theorem State.findAbs?_pushAbs_self {Ω : State} {A : RegionAbs}
    (hfresh : Ω.FreshAbsId A.absId) :
    (Ω.pushAbs A).findAbs? A.absId = some A := by
  cases Ω with
  | mk env abs =>
    simp only [State.pushAbs, State.findAbs?]
    induction abs with
    | nil => simp
    | cons B Bs ih =>
      have hne : (B.absId == A.absId) = Bool.false :=
        beq_false_of_ne (fun hEq => hfresh ⟨B, .head Bs, hEq⟩)
      have hfresh' : ({ env := env, abs := Bs } : State).FreshAbsId A.absId :=
        fun ⟨C, hC, hEq⟩ => hfresh ⟨C, .tail B hC, hEq⟩
      simp [hne, ih hfresh']

theorem State.findAbs?_pushAbs_ne (Ω : State) {A : RegionAbs} {absId : AbsId}
    (hne : absId ≠ A.absId) :
    (Ω.pushAbs A).findAbs? absId = Ω.findAbs? absId := by
  cases Ω with
  | mk env abs =>
    simp only [State.pushAbs, State.findAbs?]
    induction abs with
    | nil =>
      have hfalse : (A.absId == absId) = Bool.false := beq_false_of_ne hne.symm
      simp [hfalse]
    | cons B Bs ih =>
      simp only [List.cons_append, List.find?_cons]
      split <;> simp [ih]

theorem State.removeAbs_pushAbs_self {Ω : State} {A : RegionAbs}
    (hfresh : Ω.FreshAbsId A.absId) :
    (Ω.pushAbs A).removeAbs A.absId = Ω := by
  cases Ω with
  | mk env abs =>
    simp only [State.pushAbs, State.removeAbs, List.filter_append, List.filter_cons,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil,
      State.mk.injEq, true_and]
    rw [List.filter_eq_self]
    intro B hB
    simp only [bne_iff_ne]
    exact fun hEq => hfresh ⟨B, hB, hEq⟩

theorem State.removeAbs_pushAbs_ne (Ω : State) {A : RegionAbs} {absId : AbsId}
    (hne : A.absId ≠ absId) :
    (Ω.pushAbs A).removeAbs absId = (Ω.removeAbs absId).pushAbs A := by
  cases Ω with
  | mk env abs =>
    have htrue : (A.absId != absId) = Bool.true := bne_iff_ne.mpr hne
    simp [State.pushAbs, State.removeAbs, List.filter_append, htrue]

theorem State.removeAbs_pushAbsList_of_not_mem (Ω : State) {As : List RegionAbs} {absId : AbsId}
    (hnot : ∀ B ∈ As, B.absId ≠ absId) :
    (Ω.pushAbsList As).removeAbs absId = (Ω.removeAbs absId).pushAbsList As := by
  cases Ω with
  | mk env abs =>
    simp only [State.pushAbsList, State.removeAbs, List.filter_append, State.mk.injEq, true_and]
    congr 1
    rw [List.filter_eq_self]
    intro B hB
    exact bne_iff_ne.mpr (hnot B hB)

theorem State.removeAbs_pushAbsList_of_fresh {Ω : State} {As : List RegionAbs} {absId : AbsId}
    (hfresh : Ω.FreshAbsId absId) :
    (Ω.pushAbsList As).removeAbs absId = Ω.pushAbsList (As.filter (·.absId != absId)) := by
  cases Ω with
  | mk env abs =>
    simp only [State.pushAbsList, State.removeAbs, List.filter_append, State.mk.injEq, true_and]
    congr 1
    rw [List.filter_eq_self]
    intro B hB
    exact bne_iff_ne.mpr (fun hEq => hfresh ⟨B, hB, hEq⟩)

theorem State.removeAbs_updateAbsVals_self (Ω : State) (absId : AbsId) (vals' : List Val) :
    (Ω.updateAbsVals absId vals').removeAbs absId = Ω.removeAbs absId := by
  cases Ω with
  | mk env abs =>
    simp only [State.updateAbsVals, State.removeAbs, State.mk.injEq, true_and]
    induction abs with
    | nil => rfl
    | cons B Bs ih =>
      simp only [List.map_cons, List.filter_cons]
      by_cases h : B.absId == absId
      · have hfalse : (B.absId != absId) = Bool.false := by
          simpa [bne] using h
        simp only [h, hfalse, ↓reduceIte, Bool.false_eq_true, ih]
      · have hne : (B.absId != absId) = Bool.true := by
          simpa [bne] using h
        simp only [h, hne, Bool.false_eq_true, ↓reduceIte, ih]

theorem State.removeAbs_updateAbsVals_ne (Ω : State) {absId₁ absId₂ : AbsId}
    (hne : absId₁ ≠ absId₂) (vals' : List Val) :
    (Ω.updateAbsVals absId₁ vals').removeAbs absId₂ =
      (Ω.removeAbs absId₂).updateAbsVals absId₁ vals' := by
  cases Ω with
  | mk env abs =>
    simp only [State.updateAbsVals, State.removeAbs, State.mk.injEq, true_and]
    induction abs with
    | nil => rfl
    | cons B Bs ih =>
      simp only [List.map_cons, List.filter_cons]
      by_cases h₁ : B.absId == absId₁
      · have hEq : B.absId = absId₁ := eq_of_beq h₁
        have h₂ : (B.absId != absId₂) = Bool.true := bne_iff_ne.mpr (hEq ▸ hne)
        simp only [h₁, h₂, ↓reduceIte, List.map_cons, ih]
      · by_cases h₂ : B.absId != absId₂ <;>
          simp only [h₁, h₂, Bool.false_eq_true, ↓reduceIte, List.map_cons, ih]

theorem State.removeAbs_substLoan (Ω : State) (ℓ₁ ℓ₀ : Loan) (absId : AbsId) :
    (Ω.substLoan ℓ₁ ℓ₀).removeAbs absId = (Ω.removeAbs absId).substLoan ℓ₁ ℓ₀ := by
  cases Ω with
  | mk env abs =>
    simp only [State.substLoan, State.removeAbs, State.mk.injEq, true_and]
    induction abs with
    | nil => rfl
    | cons B Bs ih =>
      have habs : (B.substLoan ℓ₁ ℓ₀).absId = B.absId := rfl
      simp only [List.map_cons, List.filter_cons, habs]
      split <;> simp [ih]

theorem State.findAbs?_substLoan (Ω : State) (ℓ₁ ℓ₀ : Loan) (absId : AbsId) :
    (Ω.substLoan ℓ₁ ℓ₀).findAbs? absId = (Ω.findAbs? absId).map (RegionAbs.substLoan ℓ₁ ℓ₀) := by
  cases Ω with
  | mk env abs =>
    simp only [State.substLoan, State.findAbs?]
    induction abs with
    | nil => rfl
    | cons B Bs ih =>
      have habs : (B.substLoan ℓ₁ ℓ₀).absId = B.absId := rfl
      simp only [List.map_cons, List.find?_cons, habs]
      split <;> simp [ih]

theorem State.lookup_removeAbs_ne_root (Ω : State) {h : Hole} {absId : AbsId}
    (hne : h.root.absId? ≠ some absId) :
    (Ω.removeAbs absId).lookup h = Ω.lookup h := by
  induction h with
  | id _ => rfl
  | abs absId₁ idx =>
    have hne_id : absId₁ ≠ absId := fun hEq => hne (by simp [Hole.root, HoleRoot.absId?, hEq])
    simp [State.lookup, State.findAbs?_removeAbs_ne Ω hne_id]
  | step h₀ δ ih =>
    cases δ <;> simp [State.lookup, ih hne]

theorem State.update_removeAbs_ne_root {Ω Ω₁ : State} {h : Hole} {w : Val} {absId : AbsId}
    (hne : h.root.absId? ≠ some absId)
    (hupd : Ω.update h w = some Ω₁) :
    (Ω.removeAbs absId).update h w = some (Ω₁.removeAbs absId) := by
  induction h generalizing w Ω₁ with
  | id _ =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    rfl
  | abs absId₁ idx =>
    have hne_id : absId₁ ≠ absId := fun hEq => hne (by simp [Hole.root, HoleRoot.absId?, hEq])
    simp only [State.update, State.findAbs?_removeAbs_ne Ω hne_id] at hupd ⊢
    cases hfind : Ω.findAbs? absId₁ with
    | none => simp [hfind] at hupd
    | some A₁ =>
      by_cases hlt : idx < A₁.vals.length
      · simp only [hfind, hlt, ↓reduceIte, Option.some.injEq] at hupd ⊢
        subst hupd
        exact (State.removeAbs_updateAbsVals_ne Ω hne_id _).symm
      · simp [hfind, hlt] at hupd
  | step h₀ δ ih =>
    have hlook_eq := State.lookup_removeAbs_ne_root Ω (h := h₀) hne
    cases δ <;> simp only [State.update] at hupd ⊢ <;> rw [hlook_eq]
    · split at hupd <;> try contradiction
      exact ih hne hupd
    · split at hupd <;> try contradiction
      exact ih hne hupd
    · split at hupd <;> try contradiction
      exact ih hne hupd
    · split at hupd <;> try contradiction
      exact ih hne hupd
    · split at hupd <;> try contradiction
      exact ih hne hupd
    · split at hupd <;> try contradiction
      exact ih hne hupd

theorem State.updateAll_removeAbs_ne_root {Ω Ω₁ : State} {hs : List Hole} {w : Val} {absId : AbsId}
    (hne : ∀ h ∈ hs, h.root.absId? ≠ some absId)
    (hupds : Ω.updateAll hs w = some Ω₁) :
    (Ω.removeAbs absId).updateAll hs w = some (Ω₁.removeAbs absId) := by
  induction hs generalizing Ω with
  | nil =>
    simp only [State.updateAll, Option.some.injEq] at hupds
    subst hupds
    rfl
  | cons h hs ih =>
    simp only [State.updateAll] at hupds ⊢
    cases hupd : Ω.update h w with
    | none => simp [hupd] at hupds
    | some Ω_mid =>
      simp only [hupd] at hupds
      rw [State.update_removeAbs_ne_root (hne h (.head hs)) hupd]
      exact ih (fun h' hh' => hne h' (.tail h hh')) hupds

theorem ReleaseAbsValsMin.removeAbs_comm {bound : Nat} {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsValsMin bound Ω vs Ω') (absId : AbsId) :
    ReleaseAbsValsMin bound (Ω.removeAbs absId) vs (Ω'.removeAbs absId) := by
  simp only [State.removeAbs, hrel.abs_eq]
  apply hrel.with_abs
  intro σ _ ⟨B, hB, hcon⟩
  exact ⟨B, (List.mem_filter.mp hB).1, hcon⟩

theorem ReleaseAbsValsMin.pushAbs_comm {bound : Nat} {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsValsMin bound Ω vs Ω') {A : RegionAbs}
    (hsym : ∀ v ∈ A.vals, v.maxSym ≤ bound) :
    ReleaseAbsValsMin bound (Ω.pushAbs A) vs (Ω'.pushAbs A) := by
  simp only [State.pushAbs, hrel.abs_eq]
  apply hrel.with_abs
  intro σ hgt ⟨B, hB, hcon⟩
  rcases List.mem_append.mp hB with hB_old | hB_new
  · exact ⟨B, hB_old, hcon⟩
  · simp only [List.mem_singleton] at hB_new
    subst hB_new
    simp only [RegionAbs.containsSym, List.any_eq_true] at hcon
    obtain ⟨v, hv, hcon_v⟩ := hcon
    rw [Val.containsSym_false_of_maxSym_lt (Nat.lt_of_le_of_lt (hsym v hv) hgt)] at hcon_v
    contradiction

theorem ReleaseAbsValsMin.pushAbsList_comm {bound : Nat} {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsValsMin bound Ω vs Ω') {As : List RegionAbs}
    (hsym : ∀ A ∈ As, ∀ v ∈ A.vals, v.maxSym ≤ bound) :
    ReleaseAbsValsMin bound (Ω.pushAbsList As) vs (Ω'.pushAbsList As) := by
  simp only [State.pushAbsList, hrel.abs_eq]
  apply hrel.with_abs
  intro σ hgt ⟨B, hB, hcon⟩
  rcases List.mem_append.mp hB with hB_old | hB_new
  · exact ⟨B, hB_old, hcon⟩
  · simp only [RegionAbs.containsSym, List.any_eq_true] at hcon
    obtain ⟨v, hv, hcon_v⟩ := hcon
    rw [Val.containsSym_false_of_maxSym_lt (Nat.lt_of_le_of_lt (hsym B hB_new v hv) hgt)] at hcon_v
    contradiction

theorem ReleaseAbsValsMin.updateAbsVals_comm {bound : Nat} {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsValsMin bound Ω vs Ω') {absId : AbsId} {vals' : List Val}
    (hsym : ∀ v ∈ vals', v.maxSym ≤ bound) :
    ReleaseAbsValsMin bound (Ω.updateAbsVals absId vals') vs (Ω'.updateAbsVals absId vals') := by
  simp only [State.updateAbsVals, hrel.abs_eq]
  apply hrel.with_abs
  intro σ hgt ⟨B', hB', hcon⟩
  simp only [List.mem_map] at hB'
  obtain ⟨B, hB, hB'_eq⟩ := hB'
  by_cases h : B.absId == absId
  · simp only [h, ↓reduceIte] at hB'_eq
    subst hB'_eq
    simp only [RegionAbs.containsSym, List.any_eq_true] at hcon
    obtain ⟨v, hv, hcon_v⟩ := hcon
    rw [Val.containsSym_false_of_maxSym_lt (Nat.lt_of_le_of_lt (hsym v hv) hgt)] at hcon_v
    contradiction
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hB'_eq
    subst hB'_eq
    exact ⟨B, hB, hcon⟩

/-- Mode conversion: any `Reorg m Ω Ω'` holds in `.llbcPlus`. -/
theorem Reorg.to_llbcPlus {m : SymMode} {Ω Ω' : State}
    (h : Reorg m Ω Ω') : Reorg .llbcPlus Ω Ω' :=
  h.mono_mode (fun _ => Or.inl rfl)

theorem Hole.root_absId?_eq_none_of_not_insideAbs {h : Hole}
    (hnot : h.insideAbs = Bool.false) :
    h.root.absId? = Option.none := by
  induction h with
  | id _ => rfl
  | abs _ _ => simp [Hole.insideAbs] at hnot
  | step h₀ _ ih => exact ih hnot

theorem Hole.root_absId?_ne_some_of_not_insideAbs {h : Hole}
    (hnot : h.insideAbs = Bool.false) (absId : AbsId) :
    h.root.absId? ≠ some absId := by
  rw [Hole.root_absId?_eq_none_of_not_insideAbs hnot]
  intro hc; cases hc

theorem State.findAbs?_of_update_ne_root_absId {Ω Ω' : State} {h : Hole} {w : Val} {absId : AbsId}
    (hne : h.root.absId? ≠ some absId)
    (hupd : Ω.update h w = some Ω') :
    Ω'.findAbs? absId = Ω.findAbs? absId := by
  induction h generalizing w Ω' with
  | id _ =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd; rfl
  | abs absId₁ idx =>
    have hne_id : absId₁ ≠ absId := fun hEq => hne (by simp [Hole.root, HoleRoot.absId?, hEq])
    simp only [State.update] at hupd
    cases hfind : Ω.findAbs? absId₁ with
    | none => simp [hfind] at hupd
    | some A₁ =>
      by_cases hlt : idx < A₁.vals.length
      · simp only [hfind, hlt, ↓reduceIte, Option.some.injEq] at hupd
        subst hupd
        exact State.findAbs?_updateAbsVals_ne Ω hne_id.symm _
      · simp [hfind, hlt] at hupd
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    all_goals exact ih hne hupd

theorem State.findAbs?_of_updateAll_ne_root_absId {Ω Ω' : State} {hs : List Hole} {w : Val} {absId : AbsId}
    (hne : ∀ h ∈ hs, h.root.absId? ≠ some absId)
    (hupds : Ω.updateAll hs w = some Ω') :
    Ω'.findAbs? absId = Ω.findAbs? absId := by
  induction hs generalizing Ω with
  | nil =>
    simp only [State.updateAll, Option.some.injEq] at hupds
    subst hupds; rfl
  | cons h hs ih =>
    simp only [State.updateAll] at hupds
    cases hupd : Ω.update h w with
    | none => simp [hupd] at hupds
    | some Ω_mid =>
      simp only [hupd] at hupds
      rw [ih (fun h' hh' => hne h' (.tail h hh')) hupds]
      exact State.findAbs?_of_update_ne_root_absId (hne h (.head hs)) hupd

theorem State.FreshAbsId.of_removeAbs {Ω : State} {absId : AbsId}
    (hfresh : Ω.FreshAbsId absId) (absId' : AbsId) :
    (Ω.removeAbs absId').FreshAbsId absId := by
  rintro ⟨B, hB, hEq⟩
  exact hfresh ⟨B, (List.mem_filter.mp hB).1, hEq⟩

theorem ReleaseAbsValsMin.freshAbsId {bound : Nat} {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsValsMin bound Ω vs Ω') {absId : AbsId}
    (hfresh : Ω.FreshAbsId absId) :
    Ω'.FreshAbsId absId := by
  rintro ⟨B, hB, hEq⟩
  rw [hrel.abs_eq] at hB
  exact hfresh ⟨B, hB, hEq⟩

theorem ReleaseAbsValsMin.freshSym_of_le_bound {bound : Nat} {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsValsMin bound Ω vs Ω') {σ : SymId}
    (hle : σ ≤ bound) (hfresh : Ω.FreshSym σ) :
    Ω'.FreshSym σ := by
  induction hrel with
  | nil _ => exact hfresh
  | plain _ _ ih => exact ih hfresh
  | @sharedBorrow _ _ ℓ _ u _ _ _ ih =>
    exact ih (State.FreshSym.of_update (h := .id (.unnamed u)) hfresh rfl rfl)
  | @mutBorrow _ _ ℓ v' _ u σ' τ _ hgt _ _ _ _ _ _ ih =>
    have hne : σ ≠ σ' := Nat.ne_of_lt (Nat.lt_of_le_of_lt hle hgt)
    have hcon : (Val.borrowMut ℓ (.sym σ' τ)).containsSym σ = Bool.false := by
      simp [Val.containsSym, hne]
    exact ih (State.FreshSym.of_update (h := .id (.unnamed u)) hfresh rfl hcon)

theorem State.FreshLoan.of_removeAbs {Ω : State} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) (absId : AbsId) :
    (Ω.removeAbs absId).FreshLoan ℓ := by
  rintro (⟨id, v, hlook, hcon⟩ | ⟨B, hB, hcon⟩)
  · exact hfresh (Or.inl ⟨id, v, hlook, hcon⟩)
  · exact hfresh (Or.inr ⟨B, (List.mem_filter.mp hB).1, hcon⟩)

theorem State.FreshSym.of_removeAbs {Ω : State} {σ : SymId}
    (hfresh : Ω.FreshSym σ) (absId : AbsId) :
    (Ω.removeAbs absId).FreshSym σ := by
  rintro (⟨id, v, hlook, hcon⟩ | ⟨B, hB, hcon⟩)
  · exact hfresh (Or.inl ⟨id, v, hlook, hcon⟩)
  · exact hfresh (Or.inr ⟨B, (List.mem_filter.mp hB).1, hcon⟩)

theorem State.not_containsBorrowShrRes_of_removeAbs {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsBorrowShrRes ℓ) (absId : AbsId) :
    ¬ (Ω.removeAbs absId).containsBorrowShrRes ℓ := by
  rintro (⟨id, v, hlook, hcon⟩ | ⟨B, hB, hcon⟩)
  · exact hno (Or.inl ⟨id, v, hlook, hcon⟩)
  · exact hno (Or.inr ⟨B, (List.mem_filter.mp hB).1, hcon⟩)

private def listValMaxSym : List Val → Nat
  | [] => 0
  | v :: vs => max v.maxSym (listValMaxSym vs)

private theorem maxSym_le_listValMaxSym {vs : List Val} {v : Val} (hmem : v ∈ vs) :
    v.maxSym ≤ listValMaxSym vs := by
  induction vs with
  | nil => nomatch hmem
  | cons hd tl ih =>
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

private def listAbsMaxSym : List RegionAbs → Nat
  | [] => 0
  | A :: As => max (listValMaxSym A.vals) (listAbsMaxSym As)

private theorem maxSym_le_listAbsMaxSym {As : List RegionAbs} {A : RegionAbs} {v : Val}
    (hA : A ∈ As) (hv : v ∈ A.vals) :
    v.maxSym ≤ listAbsMaxSym As := by
  induction As with
  | nil => nomatch hA
  | cons hd tl ih =>
    rcases List.mem_cons.mp hA with rfl | htl
    · exact Nat.le_trans (maxSym_le_listValMaxSym hv) (Nat.le_max_left _ _)
    · exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

private def listEnvMaxSym : List (Ident × Val) → Nat
  | [] => 0
  | (_, v) :: xs => max v.maxSym (listEnvMaxSym xs)

private theorem maxSym_le_listEnvMaxSym {xs : List (Ident × Val)} {id : Ident} {v : Val}
    (hmem : (id, v) ∈ xs) :
    v.maxSym ≤ listEnvMaxSym xs := by
  induction xs with
  | nil => nomatch hmem
  | cons hd tl ih =>
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

private def State.maxSym (Ω : State) : Nat :=
  max (listEnvMaxSym (Iris.Std.FiniteMap.toList (M := StateF) Ω.env)) (listAbsMaxSym Ω.abs)

private theorem State.freshSym_of_maxSym_lt {Ω : State} {σ : SymId} (hlt : Ω.maxSym < σ) :
    Ω.FreshSym σ := by
  let xs := Iris.Std.FiniteMap.toList (M := StateF) Ω.env
  have hlt' : max (listEnvMaxSym xs) (listAbsMaxSym Ω.abs) < σ := hlt
  rintro (⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · have hmem : (id, v) ∈ xs :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mpr hlook
    have hle := maxSym_le_listEnvMaxSym hmem
    have hv_lt : v.maxSym < σ := by omega
    rw [Val.containsSym_false_of_maxSym_lt hv_lt] at hcon
    contradiction
  · simp only [RegionAbs.containsSym, List.any_eq_true] at hcon
    obtain ⟨v, hv, hcon_v⟩ := hcon
    have hle := maxSym_le_listAbsMaxSym hA hv
    have hv_lt : v.maxSym < σ := by omega
    rw [Val.containsSym_false_of_maxSym_lt hv_lt] at hcon_v
    contradiction

/-! ## Section 4: Constructive Commutation Lemmas for `Reorg.endAbstraction` -/

theorem ReleaseAbsValsMin.pullback_set {bound : Nat} {Ω_l Ω'_r : State} {id : Ident} {v₀ : Val}
    {vs : List Val}
    (hrel : ReleaseAbsValsMin bound (Ω_l.set id v₀) vs Ω'_r)
    (hnone : Ω_l id = none)
    (hid : id.unnamedId ≤ bound) :
    ∃ Ω'_l, ReleaseAbsValsMin bound Ω_l vs Ω'_l ∧ Ω'_r = Ω'_l.set id v₀ := by
  have herase : ReleaseAbsValsMin bound Ω_l vs (Ω'_r.erase id) := by
    have h := hrel.erase_comm hid
    rwa [State.erase_set_of_none hnone] at h
  have hget : Ω'_r id = some v₀ := by
    rw [hrel.apply_le_bound hid, State.set_self]
  exact ⟨Ω'_r.erase id, herase, (State.set_erase_of_eq hget).symm⟩

theorem ReleaseAbsValsMin.pullback_update {bound : Nat} {Ω_l Ω_r Ω'_r : State} {h : Hole} {w : Val}
    {vs : List Val}
    (hupd : Ω_l.update h w = some Ω_r)
    (hroot : h.root.unnamedId ≤ bound)
    (hfresh_imp : ∀ σ, bound < σ → Ω_r.FreshSym σ → Ω_l.FreshSym σ)
    (hrel : ReleaseAbsValsMin bound Ω_r vs Ω'_r) :
    ∃ Ω'_l, ReleaseAbsValsMin bound Ω_l vs Ω'_l ∧ Ω'_l.update h w = some Ω'_r := by
  induction hrel generalizing Ω_l with
  | nil _ =>
    exact ⟨Ω_l, .nil Ω_l, hupd⟩
  | plain hplain _ ih =>
    obtain ⟨Ω'_l, hrel_l, hupd_l⟩ := ih hupd hfresh_imp
    exact ⟨Ω'_l, .plain hplain hrel_l, hupd_l⟩
  | @sharedBorrow Ω₀ _ ℓ _ u hgt hfresh _ ih =>
    have hne : h.root ≠ .id (.unnamed u) := HoleRoot.ne_unnamed_of_unnamedId_le hroot hgt
    have hfresh_l : Ω_l (.unnamed u) = none := by
      rw [← State.update_apply_ne_root hupd hne, hfresh]
    have hupd_set : (Ω_l.set (.unnamed u) (.borrowShr ℓ)).update h w =
        some (Ω₀.set (.unnamed u) (.borrowShr ℓ)) := by
      rw [State.update_set_ne_root Ω_l (.borrowShr ℓ) w hne, hupd]; rfl
    have hfresh_imp_set : ∀ σ, bound < σ →
        (Ω₀.set (.unnamed u) (.borrowShr ℓ)).FreshSym σ →
        (Ω_l.set (.unnamed u) (.borrowShr ℓ)).FreshSym σ := by
      intro σ hσ hfr_set
      have hfr₀ : Ω₀.FreshSym σ := by
        rintro (⟨id', v', hlook', hcon'⟩ | hA)
        · by_cases hid : id' = .unnamed u
          · subst hid; rw [hfresh] at hlook'; contradiction
          · exact hfr_set (Or.inl ⟨id', v', by rw [State.set_ne Ω₀ _ hid, hlook'], hcon'⟩)
        · exact hfr_set (Or.inr hA)
      exact State.FreshSym.of_update (h := .id (.unnamed u)) (hfresh_imp σ hσ hfr₀) rfl rfl
    obtain ⟨Ω'_l, hrel_l, hupd_l⟩ := ih hupd_set hfresh_imp_set
    exact ⟨Ω'_l, .sharedBorrow hgt hfresh_l hrel_l, hupd_l⟩
  | @mutBorrow Ω₀ _ ℓ v' _ u σ₀ τ hgtAnon hgtSym hfreshAnon hfreshSym _ hsize hty hv' ih =>
    have hne : h.root ≠ .id (.unnamed u) := HoleRoot.ne_unnamed_of_unnamedId_le hroot hgtAnon
    have hfreshAnon_l : Ω_l (.unnamed u) = none := by
      rw [← State.update_apply_ne_root hupd hne, hfreshAnon]
    have hfreshSym_l : Ω_l.FreshSym σ₀ := hfresh_imp σ₀ hgtSym hfreshSym
    have hupd_set : (Ω_l.set (.unnamed u) (.borrowMut ℓ (.sym σ₀ τ))).update h w =
        some (Ω₀.set (.unnamed u) (.borrowMut ℓ (.sym σ₀ τ))) := by
      rw [State.update_set_ne_root Ω_l (.borrowMut ℓ (.sym σ₀ τ)) w hne, hupd]; rfl
    have hfresh_imp_set : ∀ σ, bound < σ →
        (Ω₀.set (.unnamed u) (.borrowMut ℓ (.sym σ₀ τ))).FreshSym σ →
        (Ω_l.set (.unnamed u) (.borrowMut ℓ (.sym σ₀ τ))).FreshSym σ := by
      intro σ hσ hfr_set
      have hne_σ : σ ≠ σ₀ := by
        intro hEq
        subst hEq
        exact hfr_set (Or.inl ⟨.unnamed u, .borrowMut ℓ (.sym σ τ),
          State.set_self Ω₀ (.unnamed u) _, by simp [Val.containsSym]⟩)
      have hfr₀ : Ω₀.FreshSym σ := by
        rintro (⟨id', v'', hlook', hcon'⟩ | hA)
        · by_cases hid : id' = .unnamed u
          · subst hid; rw [hfreshAnon] at hlook'; contradiction
          · exact hfr_set (Or.inl ⟨id', v'', by rw [State.set_ne Ω₀ _ hid, hlook'], hcon'⟩)
        · exact hfr_set (Or.inr hA)
      exact State.FreshSym.of_update (h := .id (.unnamed u)) (hfresh_imp σ hσ hfr₀) rfl
        (by simp [Val.containsSym, hne_σ])
    obtain ⟨Ω'_l, hrel_l, hupd_l⟩ := ih hupd_set hfresh_imp_set
    exact ⟨Ω'_l, .mutBorrow hgtAnon hgtSym hfreshAnon_l hfreshSym_l hrel_l hsize hty hv', hupd_l⟩

/-- `Reorg.endAbstraction` commutes across `StateRel.toSymbolic` when `h.root.absId? ≠ some A.absId`. -/
theorem Reorg.endAbstraction_comm_toSymbolic_ne {Ω_l Ω_r Ω'_r : State} {h : Hole} {v : Val}
    {σ : SymId} {τ : Ty} {A : RegionAbs}
    (hlook : Ω_l.lookup h = some v)
    (hplain : v.isPlainVal = Bool.true)
    (hfresh : Ω_l.FreshSym σ)
    (hupd : Ω_l.update h (.sym σ τ) = some Ω_r)
    (hsize : v.sizeof = τ.sizeof := by rfl)
    (hty : v.ty = τ := by first | rfl | assumption)
    (huniq_sym : h.UniqueAbsIn Ω_l)
    (hne : h.root.absId? ≠ some A.absId)
    (hA : Ω_r.findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals (Ω_r.removeAbs A.absId) A.vals Ω'_r)
    (huniqA : Ω_r.UniqueAbsAt A.absId) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hA_l : Ω_l.findAbs? A.absId = some A := by
    rwa [State.findAbs?_of_update_ne_root_absId hne hupd] at hA
  have huniqA_l : Ω_l.UniqueAbsAt A.absId := State.uniqueAbsAt_of_update_inv hupd huniqA
  let bound := max (Ω_l.removeAbs A.absId).maxSym (max σ h.root.unnamedId)
  obtain ⟨Ω'_min, hmin, hrel_min⟩ :=
    ReleaseAbsVals.exists_min_rel hrel_vals bound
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
  refine ⟨Ω'_l, .endAbstraction (Or.inl rfl) hA_l hrel_l_min.to_releaseAbsVals huniqA_l, ?_⟩
  exact StateRel.trans (StateRel.toSymbolic hlook_l' hplain hfresh_l' hupd_l' hsize hty huniq_sym') hrel_min

/-- `Reorg.endAbstraction` commutes across `StateRel.moveValue`. -/
theorem Reorg.endAbstraction_comm_moveValue {Ω_l Ω₁ Ω'_r : State} {h : Hole} {v : Val}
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
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hne : h.root.absId? ≠ some A.absId :=
    Hole.root_absId?_ne_some_of_not_insideAbs hnotInAbs A.absId
  have hA₁ : Ω₁.findAbs? A.absId = some A := hA
  have hA_l : Ω_l.findAbs? A.absId = some A := by
    rwa [State.findAbs?_of_update_ne_root_absId hne hupd] at hA₁
  have huniqA_l : Ω_l.UniqueAbsAt A.absId :=
    State.uniqueAbsAt_of_update_inv hupd huniqA
  let bound := max (Ω_l.removeAbs A.absId).maxSym (max u h.root.unnamedId)
  obtain ⟨Ω'_min, hmin, hrel_min⟩ :=
    ReleaseAbsVals.exists_min_rel hrel_vals bound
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
  refine ⟨Ω'_l, .endAbstraction (Or.inl rfl) hA_l hmin_l.to_releaseAbsVals huniqA_l, ?_⟩
  exact StateRel.trans
    (StateRel.moveValue hlook_l' hnoOuterLoan hnotInBor hnotInAbs hupd_l' hfresh_l' hsize)
    hrel_min

/-- `Reorg.endAbstraction` commutes across `StateRel.toAbs` when `∀ B ∈ As, B.absId ≠ A.absId`. -/
theorem Reorg.endAbstraction_comm_toAbs_not_mem {Ω_l Ω'_r : State} {u : Unnamed} {v : Val}
    {As : List RegionAbs} {A : RegionAbs}
    (hlook : Ω_l (.unnamed u) = some v)
    (htoAbs : ToAbs v As)
    (hnodup : (As.map RegionAbs.absId).Nodup)
    (hfresh : ∀ B ∈ As, Ω_l.FreshAbsId B.absId)
    (hne : ∀ B ∈ As, B.absId ≠ A.absId)
    (hA : ((Ω_l.erase (.unnamed u)).pushAbsList As).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals (((Ω_l.erase (.unnamed u)).pushAbsList As).removeAbs A.absId) A.vals Ω'_r)
    (huniqA : ((Ω_l.erase (.unnamed u)).pushAbsList As).UniqueAbsAt A.absId) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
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
    ReleaseAbsVals.exists_min_rel hrel_vals bound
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
  refine ⟨Ω'_l, .endAbstraction (Or.inl rfl) hA_l hmin_set.to_releaseAbsVals huniqA_l, ?_⟩
  have hstep_toAbs := StateRel.toAbs hlook'_l htoAbs hnodup hfresh'_l
  rw [hpush_eq] at hstep_toAbs
  exact StateRel.trans hstep_toAbs hrel_min

theorem ReleaseAbsValsMin.with_abs_of_maxSym_le {bound : Nat} {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsValsMin bound Ω vs Ω') {abs' : List RegionAbs}
    (hsym : ({ Ω with abs := abs' } : State).maxSym ≤ bound) :
    ReleaseAbsValsMin bound { Ω with abs := abs' } vs { Ω' with abs := abs' } := by
  apply hrel.with_abs
  intro σ hgt hA
  exfalso
  exact State.freshSym_of_maxSym_lt (Nat.lt_of_le_of_lt hsym hgt) (Or.inr hA)

/-- `Reorg.endAbstraction` commutes across `StateRel.clearAbs`. -/
theorem Reorg.endAbstraction_comm_clearAbs {Ω_l Ω'_r : State} {A_clear A : RegionAbs}
    (hA_clear : Ω_l.findAbs? A_clear.absId = some A_clear)
    (hempty : A_clear.vals = [])
    (huniq_clear : Ω_l.UniqueAbsAt A_clear.absId)
    (hA : (Ω_l.removeAbs A_clear.absId).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals ((Ω_l.removeAbs A_clear.absId).removeAbs A.absId) A.vals Ω'_r)
    (huniqA : (Ω_l.removeAbs A_clear.absId).UniqueAbsAt A.absId) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hne : A.absId ≠ A_clear.absId := by
    intro hEq
    rw [hEq, State.findAbs?_removeAbs_self] at hA
    contradiction
  have hA_l : Ω_l.findAbs? A.absId = some A := by
    rwa [State.findAbs?_removeAbs_ne Ω_l hne] at hA
  have huniqA_l : Ω_l.UniqueAbsAt A.absId := State.uniqueAbsAt_of_removeAbs_ne hne huniqA
  let bound := (Ω_l.removeAbs A.absId).maxSym
  obtain ⟨Ω'_min, hmin, hrel_min⟩ :=
    ReleaseAbsVals.exists_min_rel hrel_vals bound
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
  refine ⟨Ω'_l, .endAbstraction (Or.inl rfl) hA_l hmin_l.to_releaseAbsVals huniqA_l, ?_⟩
  have hstep := StateRel.clearAbs hA_clear' hempty (huniq_clear.removeAbs A.absId)
  rw [hrem_eq] at hstep
  exact StateRel.trans hstep hrel_min

/-- `Reorg.endAbstraction` commutes across `StateRel.anonValue`. -/
theorem Reorg.endAbstraction_comm_anonValue {Ω_l Ω'_r : State} {u : Unnamed} {v : Val}
    {A : RegionAbs}
    (hfreshAnon : Ω_l (.unnamed u) = Option.none)
    (hclear : v.isAnonClearable = Bool.true)
    (hA : (Ω_l.set (.unnamed u) v).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals ((Ω_l.set (.unnamed u) v).removeAbs A.absId) A.vals Ω'_r)
    (huniqA : (Ω_l.set (.unnamed u) v).UniqueAbsAt A.absId) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hA_l : Ω_l.findAbs? A.absId = some A := hA
  have huniqA_l : Ω_l.UniqueAbsAt A.absId := huniqA
  obtain ⟨Ω'_min, hmin, hrel_min⟩ :=
    ReleaseAbsVals.exists_min_rel hrel_vals u
  rw [State.removeAbs_set] at hmin
  obtain ⟨Ω'_l, hmin_l, rfl⟩ :=
    hmin.pullback_set hfreshAnon (Nat.le_refl u)
  have hfresh'_l : Ω'_l (.unnamed u) = Option.none := by
    rw [hmin_l.apply_le_bound (id := .unnamed u) (Nat.le_refl u)]
    exact hfreshAnon
  refine ⟨Ω'_l, .endAbstraction (Or.inl rfl) hA_l hmin_l.to_releaseAbsVals huniqA_l, ?_⟩
  exact StateRel.trans (StateRel.anonValue hfresh'_l hclear) hrel_min

/-- `Reorg.endAbstraction` commutes across `StateRel.absClearValue`. -/
theorem Reorg.endAbstraction_comm_absClearValue {Ω_l Ω'_r : State} {A_clear A : RegionAbs}
    {v : Val} {pre suf : List Val}
    (hA_clear : Ω_l.findAbs? A_clear.absId = some A_clear)
    (hplain : v.hasNoLoansOrBorrows = Bool.true)
    (hvals : A_clear.vals = pre ++ [v] ++ suf)
    (huniq_clear : Ω_l.UniqueAbsAt A_clear.absId)
    (hA : (Ω_l.updateAbsVals A_clear.absId (pre ++ suf)).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals ((Ω_l.updateAbsVals A_clear.absId (pre ++ suf)).removeAbs A.absId) A.vals Ω'_r)
    (huniqA : (Ω_l.updateAbsVals A_clear.absId (pre ++ suf)).UniqueAbsAt A.absId) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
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
    exact ⟨Ω'_r, .endAbstraction (Or.inl rfl) hA_clear hrel_vals_l huniq_clear, .refl Ω'_r⟩
  · have hA_l : Ω_l.findAbs? A.absId = some A := by
      rwa [State.findAbs?_updateAbsVals_ne Ω_l hEq_id] at hA
    have huniqA_l : Ω_l.UniqueAbsAt A.absId :=
      (State.uniqueAbsAt_updateAbsVals Ω_l A_clear.absId _ A.absId).mp huniqA
    let bound := (Ω_l.removeAbs A.absId).maxSym
    obtain ⟨Ω'_min, hmin, hrel_min⟩ :=
      ReleaseAbsVals.exists_min_rel hrel_vals bound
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
    refine ⟨Ω'_l, .endAbstraction (Or.inl rfl) hA_l hmin_l.to_releaseAbsVals huniqA_l, ?_⟩
    have hstep := StateRel.absClearValue hA_clear' hplain hvals (huniq_clear.removeAbs A.absId)
    rw [hupd_eq] at hstep
    exact StateRel.trans hstep hrel_min

/-- `Reorg.endAbstraction` commutes across `StateRel.absPerm`. -/
theorem Reorg.endAbstraction_comm_absPerm {Ω_l Ω'_r : State} {A_perm A : RegionAbs}
    {vals' : List Val}
    (hA_perm : Ω_l.findAbs? A_perm.absId = some A_perm)
    (hperm : A_perm.vals.Perm vals')
    (huniq_perm : Ω_l.UniqueAbsAt A_perm.absId)
    (hA : (Ω_l.updateAbsVals A_perm.absId vals').findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals ((Ω_l.updateAbsVals A_perm.absId vals').removeAbs A.absId) A.vals Ω'_r)
    (huniqA : (Ω_l.updateAbsVals A_perm.absId vals').UniqueAbsAt A.absId) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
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
    exact ⟨Ω'_r, .endAbstraction (Or.inl rfl) hA_perm hrel_vals_l huniq_perm, .refl Ω'_r⟩
  · have hA_l : Ω_l.findAbs? A.absId = some A := by
      rwa [State.findAbs?_updateAbsVals_ne Ω_l hEq_id] at hA
    have huniqA_l : Ω_l.UniqueAbsAt A.absId :=
      (State.uniqueAbsAt_updateAbsVals Ω_l A_perm.absId _ A.absId).mp huniqA
    let bound := (Ω_l.removeAbs A.absId).maxSym
    obtain ⟨Ω'_min, hmin, hrel_min⟩ :=
      ReleaseAbsVals.exists_min_rel hrel_vals bound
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
    refine ⟨Ω'_l, .endAbstraction (Or.inl rfl) hA_l hmin_l.to_releaseAbsVals huniqA_l, ?_⟩
    have hstep := StateRel.absPerm hA_perm' hperm (huniq_perm.removeAbs A.absId)
    rw [hupd_eq] at hstep
    exact StateRel.trans hstep hrel_min

/-! ## Section 5: Constructive Commutation Lemmas for `endSharedLoan`, `endSharedReservedBorrow`, `activateReserved`, and `endMutBorrow` -/

theorem State.lookup_eq_of_env_eq_not_insideAbs {Ω₁ Ω₂ : State}
    (henv : Ω₁.env = Ω₂.env) {h : Hole} (hnotAbs : h.insideAbs = Bool.false) :
    Ω₁.lookup h = Ω₂.lookup h := by
  have h₁ := State.lookup_with_abs_of_not_insideAbs Ω₁ Ω₂.abs hnotAbs
  have h₂ : ({ Ω₁ with abs := Ω₂.abs } : State) = Ω₂ := by
    cases Ω₁; cases Ω₂; simp only [State.mk.injEq] at henv ⊢; exact ⟨henv, trivial⟩
  rw [h₂] at h₁
  exact h₁.symm

theorem State.update_of_env_eq_not_insideAbs {Ω₁ Ω₂ Ω₁' : State}
    (henv : Ω₁.env = Ω₂.env) {h : Hole} {w : Val}
    (hnotAbs : h.insideAbs = Bool.false)
    (hupd : Ω₁.update h w = some Ω₁') :
    Ω₂.update h w = some { Ω₁' with abs := Ω₂.abs } ∧ Ω₁'.abs = Ω₁.abs := by
  have h₁ := State.update_with_abs_of_not_insideAbs Ω₂.abs hnotAbs hupd
  have h_eq : ({ Ω₁ with abs := Ω₂.abs } : State) = Ω₂ := by
    cases Ω₁; cases Ω₂; simp only [State.mk.injEq] at henv ⊢; exact ⟨henv, trivial⟩
  rw [h_eq] at h₁
  have h₂ := State.update_with_abs_of_not_insideAbs Ω₁.abs hnotAbs hupd
  have h_eq₁ : ({ Ω₁ with abs := Ω₁.abs } : State) = Ω₁ := by cases Ω₁; rfl
  rw [h_eq₁, hupd] at h₂
  injection h₂ with hEq
  have habs : Ω₁'.abs = Ω₁.abs := by rw [hEq]
  exact ⟨h₁, habs⟩

theorem State.root_ne_unnamed_of_lookup_containsLoan {Ω : State} {u : Unnamed} {v_anon : Val}
    (hclear : v_anon.isAnonClearable = Bool.true)
    {h : Hole} {w : Val} (ℓ : Loan)
    (hlook : (Ω.set (.unnamed u) v_anon).lookup h = some w)
    (hcon : w.containsLoan ℓ = Bool.true) :
    h.root ≠ .id (.unnamed u) := by
  intro hroot
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  rw [hroot, Hole.ofRoot] at h_eq
  have hlook_u : (Ω.set (.unnamed u) v_anon).lookup (.id (.unnamed u)) = some v_anon :=
    State.set_self Ω (.unnamed u) v_anon
  rw [h_eq, State.lookup_append hlook_u vh] at hlook
  have hcon_anon := Val.containsLoan_of_lookup hlook hcon
  rw [Val.containsLoan_false_of_isAnonClearable hclear ℓ] at hcon_anon
  contradiction

/-- When `h.insideAbs = Bool.true`, `Reorg.endSharedLoan` on `Ω_r` is a `StateRel.absEndSharedLoan`
    step `Ω_r ≤ Ω'_r`, so `Ω_l` needs no reorganization at all (`Reorg.none Ω_l`). -/
theorem Reorg.endSharedLoan_of_insideAbs {Ω_l Ω_r Ω'_r : State} {h : Hole} {ℓ : Loan} {v : Val}
    (hrel : StateRel Ω_l Ω_r)
    (hinAbs : h.insideAbs = Bool.true)
    (hlook : Ω_r.lookup h = some (.loanShr ℓ v))
    (hnoBor : ¬ Ω_r.containsBorrowShrRes ℓ)
    (hupd : Ω_r.update h v = some Ω'_r)
    (hfres_abs : h.insideAbs = Bool.true → Ω'_r.FreshLoan ℓ)
    (huniq : h.UniqueAbsIn Ω_r) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r :=
  ⟨Ω_l, .none Ω_l,
    StateRel.trans hrel (StateRel.absEndSharedLoan hinAbs hlook hnoBor hupd (hfres_abs hinAbs) huniq)⟩

/-- `Reorg.endSharedLoan` commutes across `StateRel.anonValue` when `h.insideAbs = Bool.false`. -/
theorem Reorg.endSharedLoan_comm_anonValue {Ω_l Ω'_r : State} {u : Unnamed} {v_anon : Val}
    {h : Hole} {ℓ : Loan} {v : Val}
    (hfreshAnon : Ω_l (.unnamed u) = Option.none)
    (hclear : v_anon.isAnonClearable = Bool.true)
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : (Ω_l.set (.unnamed u) v_anon).lookup h = some (.loanShr ℓ v))
    (hnoBor : ¬ (Ω_l.set (.unnamed u) v_anon).containsBorrowShrRes ℓ)
    (hupd : (Ω_l.set (.unnamed u) v_anon).update h v = some Ω'_r) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hne : h.root ≠ .id (.unnamed u) :=
    State.root_ne_unnamed_of_lookup_containsLoan hclear ℓ hlook (by simp [Val.containsLoan])
  have hlook_l : Ω_l.lookup h = some (.loanShr ℓ v) := by
    rwa [State.lookup_set_ne_root Ω_l v_anon hne] at hlook
  have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ := by
    rintro (⟨id', w, hlook', hcon'⟩ | hA)
    · by_cases hid : id' = .unnamed u
      · subst hid; rw [hfreshAnon] at hlook'; contradiction
      · exact hnoBor (Or.inl ⟨id', w, by rw [State.set_ne Ω_l _ hid, hlook'], hcon'⟩)
    · exact hnoBor (Or.inr hA)
  rw [State.update_set_ne_root Ω_l v_anon v hne] at hupd
  cases hupd_l : Ω_l.update h v with
  | none => simp [hupd_l] at hupd
  | some Ω'_l =>
    simp only [hupd_l, Option.map_some, Option.some.injEq] at hupd
    subst hupd
    have hfresh'_l : Ω'_l (.unnamed u) = Option.none := by
      rw [State.update_apply_ne_root hupd_l hne, hfreshAnon]
    exact ⟨Ω'_l,
      .endSharedLoan hlook_l hnoBor_l hupd_l
        (fun hc => by rw [hnotAbs] at hc; cases hc)
        (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs),
      StateRel.anonValue hfresh'_l hclear⟩

theorem Hole.disjoint_of_lookup_borrowShrRes_not_insideBorrowedValue {Ω : State}
    {h h_loan₀ : Hole} {ℓ ℓ₀ : Loan} {v v₀ : Val}
    (hlook : Ω.lookup h = some v)
    (hv : v = .borrowShr ℓ ∨ v = .borrowRes ℓ)
    (hnotInBor : h.insideBorrowedValue = Bool.false)
    (hloan₀ : Ω.lookup h_loan₀ = some (.loanShr ℓ₀ v₀)) :
    h.Disjoint h_loan₀ := by
  have hatom : v.IsAtomic := by
    rcases hv with rfl | rfl
    · exact Val.isAtomic_borrowShr ℓ
    · exact Val.isAtomic_borrowRes ℓ
  rcases Hole.trichotomy_of_lookup_isAtomic hlook hatom hloan₀ with ⟨vh, h_eq⟩ | hdisj
  · exfalso
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Hole.append] at h_eq
      subst h_eq
      rw [hlook] at hloan₀
      rcases hv with rfl | rfl <;> cases hloan₀
    · have hlook_prep := hlook
      rw [h_eq, State.lookup_append hloan₀, Val.lookup_prepend] at hlook_prep
      cases δ <;> try (simp [Val.lookup] at hlook_prep)
      rw [Hole.append_prepend] at h_eq
      have hbor := Hole.insideBorrowedValue_step_loanShr_append h_loan₀ vh'
      rw [← h_eq, hnotInBor] at hbor
      contradiction
  · exact hdisj

/-- `Reorg.endSharedReservedBorrow` commutes across `StateRel.freshSharedBorrow`. -/
theorem Reorg.endSharedReservedBorrow_comm_freshSharedBorrow {Ω_l Ω'_r : State}
    {h₀ h h_loan : Hole} {ℓ₀ ℓ : Loan} {v₀ v v' : Val} {u : Unnamed}
    (hloan₀ : Ω_l.lookup h₀ = some (.loanShr ℓ₀ v₀))
    (hfreshAnon : Ω_l (.unnamed u) = Option.none)
    (hlook : (Ω_l.set (.unnamed u) (.borrowShr ℓ₀)).lookup h = some v)
    (hv : v = .borrowShr ℓ ∨ v = .borrowRes ℓ)
    (hnotInBor : h.insideBorrowedValue = Bool.false)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hloan : (Ω_l.set (.unnamed u) (.borrowShr ℓ₀)).lookup h_loan = some (.loanShr ℓ v'))
    (hupd : (Ω_l.set (.unnamed u) (.borrowShr ℓ₀)).update h .bot = some Ω'_r) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  by_cases hroot : h.root = .id (.unnamed u)
  · obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
    rw [hroot, Hole.ofRoot] at h_eq
    have hlook_u : (Ω_l.set (.unnamed u) (.borrowShr ℓ₀)).lookup (.id (.unnamed u)) =
        some (.borrowShr ℓ₀) := State.set_self Ω_l (.unnamed u) _
    rw [h_eq, State.lookup_append hlook_u vh] at hlook
    obtain ⟨rfl, _⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ₀) hlook
    simp only [Hole.append] at h_eq
    subst h_eq
    simp only [State.update, State.set_set_self, Option.some.injEq] at hupd
    subst hupd
    exact ⟨Ω_l, .none Ω_l, StateRel.anonValue hfreshAnon rfl⟩
  · have hne_loan : h_loan.root ≠ .id (.unnamed u) := by
      intro hroot_loan
      obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h_loan
      rw [hroot_loan, Hole.ofRoot] at h_eq
      have hlook_u : (Ω_l.set (.unnamed u) (.borrowShr ℓ₀)).lookup (.id (.unnamed u)) =
          some (.borrowShr ℓ₀) := State.set_self Ω_l (.unnamed u) _
      rw [h_eq, State.lookup_append hlook_u vh] at hloan
      obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ₀) hloan
      cases hEq
    have hlook_l : Ω_l.lookup h = some v := by
      rwa [State.lookup_set_ne_root Ω_l (.borrowShr ℓ₀) hroot] at hlook
    have hloan_l : Ω_l.lookup h_loan = some (.loanShr ℓ v') := by
      rwa [State.lookup_set_ne_root Ω_l (.borrowShr ℓ₀) hne_loan] at hloan
    rw [State.update_set_ne_root Ω_l (.borrowShr ℓ₀) .bot hroot] at hupd
    cases hupd_l : Ω_l.update h .bot with
    | none => simp [hupd_l] at hupd
    | some Ω'_l =>
      simp only [hupd_l, Option.map_some, Option.some.injEq] at hupd
      subst hupd
      have hdisj := Hole.disjoint_of_lookup_borrowShrRes_not_insideBorrowedValue
        hlook_l hv hnotInBor hloan₀
      have hloan₀' : Ω'_l.lookup h₀ = some (.loanShr ℓ₀ v₀) := by
        rw [State.lookup_of_update_disjoint hdisj hupd_l, hloan₀]
      have hfresh'_l : Ω'_l (.unnamed u) = Option.none := by
        rw [State.update_apply_ne_root hupd_l hroot, hfreshAnon]
      exact ⟨Ω'_l,
        .endSharedReservedBorrow hlook_l hv hnotInBor hnotInAbs hloan_l hupd_l,
        StateRel.freshSharedBorrow hloan₀' hfresh'_l⟩

/-- `Reorg.endSharedReservedBorrow` commutes across `StateRel.anonValue`. -/
theorem Reorg.endSharedReservedBorrow_comm_anonValue {Ω_l Ω'_r : State}
    {u : Unnamed} {v_anon : Val} {h h_loan : Hole} {ℓ : Loan} {v v' : Val}
    (hfreshAnon : Ω_l (.unnamed u) = Option.none)
    (hclear : v_anon.isAnonClearable = Bool.true)
    (hlook : (Ω_l.set (.unnamed u) v_anon).lookup h = some v)
    (hv : v = .borrowShr ℓ ∨ v = .borrowRes ℓ)
    (hnotInBor : h.insideBorrowedValue = Bool.false)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hloan : (Ω_l.set (.unnamed u) v_anon).lookup h_loan = some (.loanShr ℓ v'))
    (hupd : (Ω_l.set (.unnamed u) v_anon).update h .bot = some Ω'_r) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hcon_v : v.containsLoan ℓ = Bool.true := by
    rcases hv with rfl | rfl <;> simp [Val.containsLoan]
  have hne_h : h.root ≠ .id (.unnamed u) :=
    State.root_ne_unnamed_of_lookup_containsLoan hclear ℓ hlook hcon_v
  have hne_loan : h_loan.root ≠ .id (.unnamed u) :=
    State.root_ne_unnamed_of_lookup_containsLoan hclear ℓ hloan (by simp [Val.containsLoan])
  have hlook_l : Ω_l.lookup h = some v := by
    rwa [State.lookup_set_ne_root Ω_l v_anon hne_h] at hlook
  have hloan_l : Ω_l.lookup h_loan = some (.loanShr ℓ v') := by
    rwa [State.lookup_set_ne_root Ω_l v_anon hne_loan] at hloan
  rw [State.update_set_ne_root Ω_l v_anon .bot hne_h] at hupd
  cases hupd_l : Ω_l.update h .bot with
  | none => simp [hupd_l] at hupd
  | some Ω'_l =>
    simp only [hupd_l, Option.map_some, Option.some.injEq] at hupd
    subst hupd
    have hfresh'_l : Ω'_l (.unnamed u) = Option.none := by
      rw [State.update_apply_ne_root hupd_l hne_h, hfreshAnon]
    exact ⟨Ω'_l,
      .endSharedReservedBorrow hlook_l hv hnotInBor hnotInAbs hloan_l hupd_l,
      StateRel.anonValue hfresh'_l hclear⟩

theorem State.with_abs_eq_self {Ω : State} {abs' : List RegionAbs} (h : abs' = Ω.abs) :
    ({ Ω with abs := abs' } : State) = Ω := by
  cases Ω; subst h; rfl

/-- When `h_loan.insideAbs = Bool.false`, `Reorg.endSharedReservedBorrow` commutes across any
    `.abs`-only `StateRel` step (`clearAbs`, `mergeAbs`, `absEndDupSharedBorrow`, `absClearValue`,
    `absDeconstructPair`, `absDeconstructSum`, `absPerm`). -/
theorem Reorg.endSharedReservedBorrow_comm_abs_only {Ω_l Ω_r Ω'_r : State}
    {h h_loan : Hole} {ℓ : Loan} {v v' : Val}
    (hlook : Ω_r.lookup h = some v)
    (hv : v = .borrowShr ℓ ∨ v = .borrowRes ℓ)
    (hnotInBor : h.insideBorrowedValue = Bool.false)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hloanNotAbs : h_loan.insideAbs = Bool.false)
    (hloan : Ω_r.lookup h_loan = some (.loanShr ℓ v'))
    (hupd : Ω_r.update h .bot = some Ω'_r)
    (henv : Ω_r.env = Ω_l.env)
    (hstep : ∀ Ω'_r : State, StateRel { Ω'_r with abs := Ω_l.abs } { Ω'_r with abs := Ω_r.abs }) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hlook_l : Ω_l.lookup h = some v := by
    rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hnotInAbs, hlook]
  have hloan_l : Ω_l.lookup h_loan = some (.loanShr ℓ v') := by
    rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hloanNotAbs, hloan]
  obtain ⟨hupd_l, habs_eq⟩ := State.update_of_env_eq_not_insideAbs henv hnotInAbs hupd
  have hrel_step := hstep Ω'_r
  rw [State.with_abs_eq_self habs_eq.symm] at hrel_step
  exact ⟨{ Ω'_r with abs := Ω_l.abs },
    .endSharedReservedBorrow hlook_l hv hnotInBor hnotInAbs hloan_l hupd_l,
    hrel_step⟩

/-- `Reorg.activateReserved` commutes across `StateRel.anonValue`. -/
theorem Reorg.activateReserved_comm_anonValue {Ω_l Ω₁_r Ω₂_r Ω₃_r Ω'_r : State}
    {u : Unnamed} {v_anon : Val}
    {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
    (hfreshAnon : Ω_l (.unnamed u) = Option.none)
    (hclear : v_anon.isAnonClearable = Bool.true)
    (hloan : (Ω_l.set (.unnamed u) v_anon).lookup h_loan = some (.loanShr ℓ v))
    (hbor : (Ω_l.set (.unnamed u) v_anon).lookup h_borrow = some (.borrowRes ℓ))
    (hloanNotAbs : h_loan.insideAbs = Bool.false)
    (hborNotAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hnotInShr : h_loan.insideSharedValue = Bool.false)
    (hclear₁ : (Ω_l.set (.unnamed u) v_anon).update h_borrow .bot = some Ω₁_r)
    (hclear₂ : Ω₁_r.update h_loan v = some Ω₂_r)
    (hnoLoan : Ω₂_r.FreshLoan ℓ)
    (hupd₁ : (Ω_l.set (.unnamed u) v_anon).update h_borrow (.borrowMut ℓ v) = some Ω₃_r)
    (hupd₂ : Ω₃_r.update h_loan (.loanMut ℓ τ) = some Ω'_r)
    (hsize : v.sizeof = τ.sizeof) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hne_loan : h_loan.root ≠ .id (.unnamed u) :=
    State.root_ne_unnamed_of_lookup_containsLoan hclear ℓ hloan (by simp [Val.containsLoan])
  have hne_bor : h_borrow.root ≠ .id (.unnamed u) :=
    State.root_ne_unnamed_of_lookup_containsLoan hclear ℓ hbor (by simp [Val.containsLoan])
  have hloan_l : Ω_l.lookup h_loan = some (.loanShr ℓ v) := by
    rwa [State.lookup_set_ne_root Ω_l v_anon hne_loan] at hloan
  have hbor_l : Ω_l.lookup h_borrow = some (.borrowRes ℓ) := by
    rwa [State.lookup_set_ne_root Ω_l v_anon hne_bor] at hbor
  rw [State.update_set_ne_root Ω_l v_anon .bot hne_bor] at hclear₁
  cases hclear₁_l : Ω_l.update h_borrow .bot with
  | none => simp [hclear₁_l] at hclear₁
  | some Ω₁_l =>
    simp only [hclear₁_l, Option.map_some, Option.some.injEq] at hclear₁
    subst hclear₁
    rw [State.update_set_ne_root Ω₁_l v_anon v hne_loan] at hclear₂
    cases hclear₂_l : Ω₁_l.update h_loan v with
    | none => simp [hclear₂_l] at hclear₂
    | some Ω₂_l =>
      simp only [hclear₂_l, Option.map_some, Option.some.injEq] at hclear₂
      subst hclear₂
      have hfresh₂_l : Ω₂_l (.unnamed u) = Option.none := by
        rw [State.update_apply_ne_root hclear₂_l hne_loan,
            State.update_apply_ne_root hclear₁_l hne_bor, hfreshAnon]
      have hnoLoan_l : Ω₂_l.FreshLoan ℓ := by
        rintro (⟨id', w, hlook', hcon'⟩ | hA)
        · by_cases hid : id' = .unnamed u
          · subst hid; rw [hfresh₂_l] at hlook'; contradiction
          · exact hnoLoan (Or.inl ⟨id', w, by rw [State.set_ne Ω₂_l _ hid, hlook'], hcon'⟩)
        · exact hnoLoan (Or.inr hA)
      rw [State.update_set_ne_root Ω_l v_anon (.borrowMut ℓ v) hne_bor] at hupd₁
      cases hupd₁_l : Ω_l.update h_borrow (.borrowMut ℓ v) with
      | none => simp [hupd₁_l] at hupd₁
      | some Ω₃_l =>
        simp only [hupd₁_l, Option.map_some, Option.some.injEq] at hupd₁
        subst hupd₁
        rw [State.update_set_ne_root Ω₃_l v_anon (.loanMut ℓ τ) hne_loan] at hupd₂
        cases hupd₂_l : Ω₃_l.update h_loan (.loanMut ℓ τ) with
        | none => simp [hupd₂_l] at hupd₂
        | some Ω'_l =>
          simp only [hupd₂_l, Option.map_some, Option.some.injEq] at hupd₂
          subst hupd₂
          have hfresh'_l : Ω'_l (.unnamed u) = Option.none := by
            rw [State.update_apply_ne_root hupd₂_l hne_loan,
                State.update_apply_ne_root hupd₁_l hne_bor, hfreshAnon]
          exact ⟨Ω'_l,
            .activateReserved hloan_l hbor_l hloanNotAbs hborNotAbs hvalid hnotInShr
              hclear₁_l hclear₂_l hnoLoan_l hupd₁_l hupd₂_l hsize,
            StateRel.anonValue hfresh'_l hclear⟩

/-- `Reorg.endMutBorrow` commutes across `StateRel.anonValue`. -/
theorem Reorg.endMutBorrow_comm_anonValue {Ω_l Ω₁_r Ω'_r : State}
    {u : Unnamed} {v_anon : Val}
    {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
    (hfreshAnon : Ω_l (.unnamed u) = Option.none)
    (hclear : v_anon.isAnonClearable = Bool.true)
    (hloan : (Ω_l.set (.unnamed u) v_anon).lookup h_loan = some (.loanMut ℓ τ))
    (hbor : (Ω_l.set (.unnamed u) v_anon).lookup h_borrow = some (.borrowMut ℓ v))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : (Ω_l.set (.unnamed u) v_anon).update h_borrow .bot = some Ω₁_r)
    (hupd₂ : Ω₁_r.update h_loan v = some Ω'_r)
    (hsize : v.sizeof = τ.sizeof)
    (hplain_abs : h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true)
    (huniq : h_loan.UniqueAbsIn (Ω_l.set (.unnamed u) v_anon)) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hne_loan : h_loan.root ≠ .id (.unnamed u) :=
    State.root_ne_unnamed_of_lookup_containsLoan hclear ℓ hloan (by simp [Val.containsLoan])
  have hne_bor : h_borrow.root ≠ .id (.unnamed u) :=
    State.root_ne_unnamed_of_lookup_containsLoan hclear ℓ hbor (by simp [Val.containsLoan])
  have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
    rwa [State.lookup_set_ne_root Ω_l v_anon hne_loan] at hloan
  have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v) := by
    rwa [State.lookup_set_ne_root Ω_l v_anon hne_bor] at hbor
  have huniq_l : h_loan.UniqueAbsIn Ω_l :=
    (Hole.uniqueAbsIn_set h_loan Ω_l (.unnamed u) v_anon).mp huniq
  rw [State.update_set_ne_root Ω_l v_anon .bot hne_bor] at hupd₁
  cases hupd₁_l : Ω_l.update h_borrow .bot with
  | none => simp [hupd₁_l] at hupd₁
  | some Ω₁_l =>
    simp only [hupd₁_l, Option.map_some, Option.some.injEq] at hupd₁
    subst hupd₁
    rw [State.update_set_ne_root Ω₁_l v_anon v hne_loan] at hupd₂
    cases hupd₂_l : Ω₁_l.update h_loan v with
    | none => simp [hupd₂_l] at hupd₂
    | some Ω'_l =>
      simp only [hupd₂_l, Option.map_some, Option.some.injEq] at hupd₂
      subst hupd₂
      have hfresh'_l : Ω'_l (.unnamed u) = Option.none := by
        rw [State.update_apply_ne_root hupd₂_l hne_loan,
            State.update_apply_ne_root hupd₁_l hne_bor, hfreshAnon]
      exact ⟨Ω'_l,
        .endMutBorrow hloan_l hbor_l hnotInBor hnotInAbs hvalid hupd₁_l hupd₂_l hsize hplain_abs huniq_l,
        StateRel.anonValue hfresh'_l hclear⟩

/-- When `h_loan.insideAbs = Bool.false`, `Reorg.endMutBorrow` commutes across any
    `.abs`-only `StateRel` step (`clearAbs`, `absClearValue`,
    `absDeconstructPair`, `absDeconstructSum`, `absPerm`). -/
theorem Reorg.endMutBorrow_comm_abs_only {Ω_l Ω_r Ω₁_r Ω'_r : State}
    {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
    (hloan : Ω_r.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : Ω_r.lookup h_borrow = some (.borrowMut ℓ v))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hloanNotAbs : h_loan.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : Ω_r.update h_borrow .bot = some Ω₁_r)
    (hupd₂ : Ω₁_r.update h_loan v = some Ω'_r)
    (hsize : v.sizeof = τ.sizeof)
    (hplain_abs : h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true)
    (henv : Ω_r.env = Ω_l.env)
    (hstep : ∀ Ω'_r : State, StateRel { Ω'_r with abs := Ω_l.abs } { Ω'_r with abs := Ω_r.abs }) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
    rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hloanNotAbs, hloan]
  have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v) := by
    rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hnotInAbs, hbor]
  obtain ⟨hupd₁_l, habs₁⟩ := State.update_of_env_eq_not_insideAbs henv hnotInAbs hupd₁
  obtain ⟨hupd₂_l, habs₂⟩ :=
    State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₁_r) (Ω₂ := { Ω₁_r with abs := Ω_l.abs }) rfl hloanNotAbs hupd₂
  have hrel_step := hstep Ω'_r
  rw [State.with_abs_eq_self (habs₂.trans habs₁).symm] at hrel_step
  exact ⟨{ Ω'_r with abs := Ω_l.abs },
    .endMutBorrow hloan_l hbor_l hnotInBor hnotInAbs hvalid hupd₁_l hupd₂_l hsize hplain_abs
      (Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs),
    hrel_step⟩

/-! ## Section 6: `ReorgEdgeCaseHyp` and `Reorg.preserves_rel` (Lemma C.3 of arXiv:2404.02680) -/

/-- Hypothesis bundle capturing the remaining reorganization preservation subcases across `StateRel`
    that depend on the side-condition refinements in `Refinement.lean` / `Semantics.lean`
    (analogous to `RvalEdgeCaseHyp` in `LLBCPlusPreservation.lean`). -/
structure ReorgEdgeCaseHyp : Prop where
  endAbstraction_toSymbolic_in_abs :
    ∀ {Ω_l Ω_r Ω'_r : State} {h : Hole} {v : Val} {σ : SymId} {τ : Ty} {A : RegionAbs},
      Ω_l.lookup h = some v →
      v.isPlainVal = Bool.true →
      Ω_l.FreshSym σ →
      Ω_l.update h (.sym σ τ) = some Ω_r →
      v.sizeof = τ.sizeof →
      v.ty = τ →
      h.UniqueAbsIn Ω_l →
      h.root.absId? = some A.absId →
      Ω_r.findAbs? A.absId = some A →
      ReleaseAbsVals (Ω_r.removeAbs A.absId) A.vals Ω'_r →
      Ω_r.UniqueAbsAt A.absId →
      ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r

  endAbstraction_toAbs_mem :
    ∀ {Ω_l Ω'_r : State} {u : Unnamed} {v : Val} {As : List RegionAbs} {A : RegionAbs},
      Ω_l (.unnamed u) = some v →
      ToAbs v As →
      (As.map RegionAbs.absId).Nodup →
      (∀ B ∈ As, Ω_l.FreshAbsId B.absId) →
      (¬ ∀ B ∈ As, B.absId ≠ A.absId) →
      ((Ω_l.erase (.unnamed u)).pushAbsList As).findAbs? A.absId = some A →
      ReleaseAbsVals (((Ω_l.erase (.unnamed u)).pushAbsList As).removeAbs A.absId) A.vals Ω'_r →
      ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r

  endAbstraction_edge :
    ∀ {Ω_l Ω_r Ω'_r : State} {A : RegionAbs},
      StateRel Ω_l Ω_r →
      Ω_r.findAbs? A.absId = some A →
      ReleaseAbsVals (Ω_r.removeAbs A.absId) A.vals Ω'_r →
      Ω_r.UniqueAbsAt A.absId →
      ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r

  endSharedLoan_not_insideAbs_edge :
    ∀ {Ω_l Ω_r Ω'_r : State} {h : Hole} {ℓ : Loan} {v : Val},
      StateRel Ω_l Ω_r →
      h.insideAbs = Bool.false →
      Ω_r.lookup h = some (.loanShr ℓ v) →
      ¬ Ω_r.containsBorrowShrRes ℓ →
      Ω_r.update h v = some Ω'_r →
      ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r

  endSharedReservedBorrow_edge :
    ∀ {Ω_l Ω_r Ω'_r : State} {h h_loan : Hole} {ℓ : Loan} {v v' : Val},
      StateRel Ω_l Ω_r →
      Ω_r.lookup h = some v →
      (v = .borrowShr ℓ ∨ v = .borrowRes ℓ) →
      h.insideBorrowedValue = Bool.false →
      h.insideAbs = Bool.false →
      Ω_r.lookup h_loan = some (.loanShr ℓ v') →
      Ω_r.update h .bot = some Ω'_r →
      ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r

  activateReserved_edge :
    ∀ {Ω_l Ω_r Ω₁_r Ω₂_r Ω₃_r Ω'_r : State} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val},
      StateRel Ω_l Ω_r →
      Ω_r.lookup h_loan = some (.loanShr ℓ v) →
      Ω_r.lookup h_borrow = some (.borrowRes ℓ) →
      h_loan.insideAbs = Bool.false →
      h_borrow.insideAbs = Bool.false →
      v.canEndMutBor = Bool.true →
      h_loan.insideSharedValue = Bool.false →
      Ω_r.update h_borrow .bot = some Ω₁_r →
      Ω₁_r.update h_loan v = some Ω₂_r →
      Ω₂_r.FreshLoan ℓ →
      Ω_r.update h_borrow (.borrowMut ℓ v) = some Ω₃_r →
      Ω₃_r.update h_loan (.loanMut ℓ τ) = some Ω'_r →
      v.sizeof = τ.sizeof →
      ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r

  endMutBorrow_edge :
    ∀ {Ω_l Ω_r Ω₁_r Ω'_r : State} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val},
      StateRel Ω_l Ω_r →
      Ω_r.lookup h_loan = some (.loanMut ℓ τ) →
      Ω_r.lookup h_borrow = some (.borrowMut ℓ v) →
      h_borrow.insideBorrowedValue = Bool.false →
      h_borrow.insideAbs = Bool.false →
      v.canEndMutBor = Bool.true →
      Ω_r.update h_borrow .bot = some Ω₁_r →
      Ω₁_r.update h_loan v = some Ω'_r →
      v.sizeof = τ.sizeof →
      (h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true) →
      h_loan.UniqueAbsIn Ω_r →
      ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r

  expandPair_edge :
    ∀ {Ω_l Ω_r Ω'_r : State} {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty},
      StateRel Ω_l Ω_r →
      Ω_r.lookup h = some (.sym σ (.pair τ₀ τ₁)) →
      Ω_r.FreshSym σ₀ →
      Ω_r.FreshSym σ₁ →
      σ₀ ≠ σ₁ →
      Ω_r.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r →
      h.UniqueAbsIn Ω_r →
      ∃ Ω'_l,
        Reorg .llbcPlus Ω_l Ω'_l ∧
        StateRel Ω'_l Ω'_r

/-- Preservation of `StateRel` across `Reorg.endAbstraction`. -/
theorem Reorg.endAbstraction_preserves_rel (hhyp : ReorgEdgeCaseHyp)
    {Ω_l Ω_r Ω'_r : State} {A : RegionAbs}
    (hrel : StateRel Ω_l Ω_r)
    (hA : Ω_r.findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals (Ω_r.removeAbs A.absId) A.vals Ω'_r)
    (huniqA : Ω_r.UniqueAbsAt A.absId) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hrel₀ := hrel
  cases hrel with
  | refl _ =>
    exact ⟨Ω'_r, .endAbstraction (Or.inl rfl) hA hrel_vals huniqA, .refl Ω'_r⟩
  | @toSymbolic _ _ h_sym _ _ _ hlook hplain hfresh hupd hsize hty huniq_sym =>
    by_cases hne : h_sym.root.absId? = some A.absId
    · exact hhyp.endAbstraction_toSymbolic_in_abs hlook hplain hfresh hupd hsize hty huniq_sym hne hA hrel_vals huniqA
    · exact Reorg.endAbstraction_comm_toSymbolic_ne hlook hplain hfresh hupd hsize hty huniq_sym hne hA hrel_vals huniqA
  | moveValue hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh hsize =>
    exact Reorg.endAbstraction_comm_moveValue
      hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh hsize hA hrel_vals huniqA
  | @toAbs _ _ _ As hlook htoAbs hnodup hfresh =>
    by_cases hne : ∀ B ∈ As, B.absId ≠ A.absId
    · exact Reorg.endAbstraction_comm_toAbs_not_mem hlook htoAbs hnodup hfresh hne hA hrel_vals huniqA
    · exact hhyp.endAbstraction_toAbs_mem hlook htoAbs hnodup hfresh hne hA hrel_vals
  | clearAbs hA_clear hempty huniq_clear =>
    exact Reorg.endAbstraction_comm_clearAbs hA_clear hempty huniq_clear hA hrel_vals huniqA
  | anonValue hfreshAnon hclear =>
    exact Reorg.endAbstraction_comm_anonValue hfreshAnon hclear hA hrel_vals huniqA
  | absClearValue hA_clear hplain hvals huniq_clear =>
    exact Reorg.endAbstraction_comm_absClearValue hA_clear hplain hvals huniq_clear hA hrel_vals huniqA
  | absPerm hA_perm hperm huniq_perm =>
    exact Reorg.endAbstraction_comm_absPerm hA_perm hperm huniq_perm hA hrel_vals huniqA
  | _ =>
    exact hhyp.endAbstraction_edge hrel₀ hA hrel_vals huniqA

/-- Preservation of `StateRel` across `Reorg.endSharedLoan`. -/
theorem Reorg.endSharedLoan_preserves_rel (hhyp : ReorgEdgeCaseHyp)
    {Ω_l Ω_r Ω'_r : State} {h : Hole} {ℓ : Loan} {v : Val}
    (hrel : StateRel Ω_l Ω_r)
    (hlook : Ω_r.lookup h = some (.loanShr ℓ v))
    (hnoBor : ¬ Ω_r.containsBorrowShrRes ℓ)
    (hupd : Ω_r.update h v = some Ω'_r)
    (hfres_abs : h.insideAbs = Bool.true → Ω'_r.FreshLoan ℓ)
    (huniq : h.UniqueAbsIn Ω_r) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  by_cases hinAbs : h.insideAbs = Bool.true
  · exact Reorg.endSharedLoan_of_insideAbs hrel hinAbs hlook hnoBor hupd hfres_abs huniq
  · have hnotAbs : h.insideAbs = Bool.false := Bool.eq_false_iff.mpr hinAbs
    have hrel₀ := hrel
    cases hrel with
    | refl _ =>
      exact ⟨Ω'_r, .endSharedLoan hlook hnoBor hupd hfres_abs huniq, .refl Ω'_r⟩
    | anonValue hfreshAnon hclear =>
      exact Reorg.endSharedLoan_comm_anonValue hfreshAnon hclear hnotAbs hlook hnoBor hupd
    | _ =>
      exact hhyp.endSharedLoan_not_insideAbs_edge hrel₀ hnotAbs hlook hnoBor hupd

/-- Preservation of `StateRel` across `Reorg.endSharedReservedBorrow`. -/
theorem Reorg.endSharedReservedBorrow_preserves_rel (hhyp : ReorgEdgeCaseHyp)
    {Ω_l Ω_r Ω'_r : State} {h h_loan : Hole} {ℓ : Loan} {v v' : Val}
    (hrel : StateRel Ω_l Ω_r)
    (hlook : Ω_r.lookup h = some v)
    (hv : v = .borrowShr ℓ ∨ v = .borrowRes ℓ)
    (hnotInBor : h.insideBorrowedValue = Bool.false)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hloan : Ω_r.lookup h_loan = some (.loanShr ℓ v'))
    (hupd : Ω_r.update h .bot = some Ω'_r) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hrel₀ := hrel
  cases hrel with
  | refl _ =>
    exact ⟨Ω'_r, .endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd, .refl Ω'_r⟩
  | freshSharedBorrow hloan₀ hfreshAnon =>
    exact Reorg.endSharedReservedBorrow_comm_freshSharedBorrow
      hloan₀ hfreshAnon hlook hv hnotInBor hnotInAbs hloan hupd
  | anonValue hfreshAnon hclear =>
    exact Reorg.endSharedReservedBorrow_comm_anonValue
      hfreshAnon hclear hlook hv hnotInBor hnotInAbs hloan hupd
  | clearAbs hA hempty huniq =>
    by_cases hloanAbs : h_loan.insideAbs = Bool.false
    · exact Reorg.endSharedReservedBorrow_comm_abs_only
        hlook hv hnotInBor hnotInAbs hloanAbs hloan hupd rfl
        (fun x => StateRel.clearAbs (Ω_l := { x with abs := Ω_l.abs }) hA hempty huniq)
    · exact hhyp.endSharedReservedBorrow_edge hrel₀
        hlook hv hnotInBor hnotInAbs hloan hupd
  | absClearValue hA hplain hvals huniq =>
    by_cases hloanAbs : h_loan.insideAbs = Bool.false
    · exact Reorg.endSharedReservedBorrow_comm_abs_only
        hlook hv hnotInBor hnotInAbs hloanAbs hloan hupd rfl
        (fun x => StateRel.absClearValue (Ω_l := { x with abs := Ω_l.abs }) hA hplain hvals huniq)
    · exact hhyp.endSharedReservedBorrow_edge hrel₀
        hlook hv hnotInBor hnotInAbs hloan hupd
  | absDeconstructPair hA hvals hplain₀ hplain₁ huniq =>
    by_cases hloanAbs : h_loan.insideAbs = Bool.false
    · exact Reorg.endSharedReservedBorrow_comm_abs_only
        hlook hv hnotInBor hnotInAbs hloanAbs hloan hupd rfl
        (fun x => StateRel.absDeconstructPair (Ω_l := { x with abs := Ω_l.abs }) hA hvals hplain₀ hplain₁ huniq)
    · exact hhyp.endSharedReservedBorrow_edge hrel₀
        hlook hv hnotInBor hnotInAbs hloan hupd
  | absDeconstructSum hA hw hvals hplain huniq =>
    by_cases hloanAbs : h_loan.insideAbs = Bool.false
    · exact Reorg.endSharedReservedBorrow_comm_abs_only
        hlook hv hnotInBor hnotInAbs hloanAbs hloan hupd rfl
        (fun x => StateRel.absDeconstructSum (Ω_l := { x with abs := Ω_l.abs }) hA hw hvals hplain huniq)
    · exact hhyp.endSharedReservedBorrow_edge hrel₀
        hlook hv hnotInBor hnotInAbs hloan hupd
  | absPerm hA hperm huniq =>
    by_cases hloanAbs : h_loan.insideAbs = Bool.false
    · exact Reorg.endSharedReservedBorrow_comm_abs_only
        hlook hv hnotInBor hnotInAbs hloanAbs hloan hupd rfl
        (fun x => StateRel.absPerm (Ω_l := { x with abs := Ω_l.abs }) hA hperm huniq)
    · exact hhyp.endSharedReservedBorrow_edge hrel₀
        hlook hv hnotInBor hnotInAbs hloan hupd
  | _ =>
    exact hhyp.endSharedReservedBorrow_edge hrel₀ hlook hv hnotInBor hnotInAbs hloan hupd

/-- Preservation of `StateRel` across `Reorg.activateReserved`. -/
theorem Reorg.activateReserved_preserves_rel (hhyp : ReorgEdgeCaseHyp)
    {Ω_l Ω_r Ω₁_r Ω₂_r Ω₃_r Ω'_r : State} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
    (hrel : StateRel Ω_l Ω_r)
    (hloan : Ω_r.lookup h_loan = some (.loanShr ℓ v))
    (hbor : Ω_r.lookup h_borrow = some (.borrowRes ℓ))
    (hloanNotAbs : h_loan.insideAbs = Bool.false)
    (hborNotAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hnotInShr : h_loan.insideSharedValue = Bool.false)
    (hclear₁ : Ω_r.update h_borrow .bot = some Ω₁_r)
    (hclear₂ : Ω₁_r.update h_loan v = some Ω₂_r)
    (hnoLoan : Ω₂_r.FreshLoan ℓ)
    (hupd₁ : Ω_r.update h_borrow (.borrowMut ℓ v) = some Ω₃_r)
    (hupd₂ : Ω₃_r.update h_loan (.loanMut ℓ τ) = some Ω'_r)
    (hsize : v.sizeof = τ.sizeof) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hrel₀ := hrel
  cases hrel with
  | refl _ =>
    exact ⟨Ω'_r,
      .activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr
        hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize,
      .refl Ω'_r⟩
  | anonValue hfreshAnon hclear =>
    exact Reorg.activateReserved_comm_anonValue
      hfreshAnon hclear hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr
      hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize
  | _ =>
    exact hhyp.activateReserved_edge hrel₀
      hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr
      hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize

/-- Preservation of `StateRel` across `Reorg.endMutBorrow`. -/
theorem Reorg.endMutBorrow_preserves_rel (hhyp : ReorgEdgeCaseHyp)
    {Ω_l Ω_r Ω₁_r Ω'_r : State} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
    (hrel : StateRel Ω_l Ω_r)
    (hloan : Ω_r.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : Ω_r.lookup h_borrow = some (.borrowMut ℓ v))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : Ω_r.update h_borrow .bot = some Ω₁_r)
    (hupd₂ : Ω₁_r.update h_loan v = some Ω'_r)
    (hsize : v.sizeof = τ.sizeof)
    (hplain_abs : h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true)
    (huniq_loan : h_loan.UniqueAbsIn Ω_r) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hrel₀ := hrel
  cases hrel with
  | refl _ =>
    exact ⟨Ω'_r,
      .endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq_loan,
      .refl Ω'_r⟩
  | anonValue hfreshAnon hclear =>
    exact Reorg.endMutBorrow_comm_anonValue
      hfreshAnon hclear hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq_loan
  | clearAbs hA hempty huniq =>
    by_cases hloanAbs : h_loan.insideAbs = Bool.false
    · exact Reorg.endMutBorrow_comm_abs_only
        hloan hbor hnotInBor hnotInAbs hloanAbs hvalid hupd₁ hupd₂ hsize hplain_abs rfl
        (fun x => StateRel.clearAbs (Ω_l := { x with abs := Ω_l.abs }) hA hempty huniq)
    · exact hhyp.endMutBorrow_edge hrel₀
        hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq_loan
  | absClearValue hA hplain hvals huniq =>
    by_cases hloanAbs : h_loan.insideAbs = Bool.false
    · exact Reorg.endMutBorrow_comm_abs_only
        hloan hbor hnotInBor hnotInAbs hloanAbs hvalid hupd₁ hupd₂ hsize hplain_abs rfl
        (fun x => StateRel.absClearValue (Ω_l := { x with abs := Ω_l.abs }) hA hplain hvals huniq)
    · exact hhyp.endMutBorrow_edge hrel₀
        hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq_loan
  | absDeconstructPair hA hvals hplain₀ hplain₁ huniq =>
    by_cases hloanAbs : h_loan.insideAbs = Bool.false
    · exact Reorg.endMutBorrow_comm_abs_only
        hloan hbor hnotInBor hnotInAbs hloanAbs hvalid hupd₁ hupd₂ hsize hplain_abs rfl
        (fun x => StateRel.absDeconstructPair (Ω_l := { x with abs := Ω_l.abs }) hA hvals hplain₀ hplain₁ huniq)
    · exact hhyp.endMutBorrow_edge hrel₀
        hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq_loan
  | absDeconstructSum hA hw hvals hplain huniq =>
    by_cases hloanAbs : h_loan.insideAbs = Bool.false
    · exact Reorg.endMutBorrow_comm_abs_only
        hloan hbor hnotInBor hnotInAbs hloanAbs hvalid hupd₁ hupd₂ hsize hplain_abs rfl
        (fun x => StateRel.absDeconstructSum (Ω_l := { x with abs := Ω_l.abs }) hA hw hvals hplain huniq)
    · exact hhyp.endMutBorrow_edge hrel₀
        hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq_loan
  | absPerm hA hperm huniq =>
    by_cases hloanAbs : h_loan.insideAbs = Bool.false
    · exact Reorg.endMutBorrow_comm_abs_only
        hloan hbor hnotInBor hnotInAbs hloanAbs hvalid hupd₁ hupd₂ hsize hplain_abs rfl
        (fun x => StateRel.absPerm (Ω_l := { x with abs := Ω_l.abs }) hA hperm huniq)
    · exact hhyp.endMutBorrow_edge hrel₀
        hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq_loan
  | _ =>
    exact hhyp.endMutBorrow_edge hrel₀
      hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq_loan

/-- Preservation of `StateRel` across `Reorg.expandPair`. -/
theorem Reorg.expandPair_preserves_rel (hhyp : ReorgEdgeCaseHyp)
    {Ω_l Ω_r Ω'_r : State} {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    (hrel : StateRel Ω_l Ω_r)
    (hlook : Ω_r.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hfresh₀ : Ω_r.FreshSym σ₀)
    (hfresh₁ : Ω_r.FreshSym σ₁)
    (hne : σ₀ ≠ σ₁)
    (hupd : Ω_r.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r)
    (huniq : h.UniqueAbsIn Ω_r) :
    ∃ Ω'_l,
      Reorg .llbcPlus Ω_l Ω'_l ∧
      StateRel Ω'_l Ω'_r := by
  have hrel₀ := hrel
  cases hrel with
  | refl _ =>
    exact ⟨Ω'_r, .expandPair (Or.inl rfl) hlook hfresh₀ hfresh₁ hne hupd huniq, .refl Ω'_r⟩
  | _ =>
    exact hhyp.expandPair_edge hrel₀ hlook hfresh₀ hfresh₁ hne hupd huniq

/-- **Lemma C.3 of arXiv:2404.02680 (`Reorg.preserves_rel`)**:
    If `Ω_l ≤ Ω_r` (`StateRel Ω_l Ω_r`) and `Ω_r ↪_{LLBC+} Ω'_r` (`Reorg .llbcPlus Ω_r Ω'_r`),
    then there exists `Ω'_l` such that `Ω_l ↪_{LLBC+} Ω'_l` and `Ω'_l ≤ Ω'_r`. -/
theorem Reorg.preserves_rel (hhyp : ReorgEdgeCaseHyp)
    {Ω_l Ω_r Ω'_r : State}
    (hrel : StateRel Ω_l Ω_r)
    (hreorg : Reorg .llbcPlus Ω_r Ω'_r) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  induction hreorg generalizing Ω_l with
  | none _ =>
    exact ⟨Ω_l, .none Ω_l, hrel⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨Ω_mid, hreorg₁, hrel_mid⟩ := ih₁ hrel
    obtain ⟨Ω'_l, hreorg₂, hrel'⟩ := ih₂ hrel_mid
    exact ⟨Ω'_l, .seq hreorg₁ hreorg₂, hrel'⟩
  | endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq =>
    exact Reorg.endMutBorrow_preserves_rel hhyp hrel
      hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq
  | endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd =>
    exact Reorg.endSharedReservedBorrow_preserves_rel hhyp hrel
      hlook hv hnotInBor hnotInAbs hloan hupd
  | endSharedLoan hlook hnoBor hupd hfres_abs huniq =>
    exact Reorg.endSharedLoan_preserves_rel hhyp hrel hlook hnoBor hupd hfres_abs huniq
  | activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr
      hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize =>
    exact Reorg.activateReserved_preserves_rel hhyp hrel
      hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr
      hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize
  | expandPair _ hlook hfresh₀ hfresh₁ hne hupd huniq =>
    exact Reorg.expandPair_preserves_rel hhyp hrel hlook hfresh₀ hfresh₁ hne hupd huniq
  | endAbstraction _ hA hrel_vals huniqA =>
    exact Reorg.endAbstraction_preserves_rel hhyp hrel hA hrel_vals huniqA

/-- Mode conversion: any `Reorg m Ω Ω'` holds in `.llbcSharp`. -/
theorem Reorg.to_llbcSharp {m : SymMode} {Ω Ω' : State}
    (h : Reorg m Ω Ω') : Reorg .llbcSharp Ω Ω' :=
  h.mono_mode (fun _ => Or.inr rfl)

/-- Mode-polymorphic corollary of `Reorg.preserves_rel`. -/
theorem Reorg.preserves_rel_of_mode (hhyp : ReorgEdgeCaseHyp)
    {m : SymMode} {Ω_l Ω_r Ω'_r : State}
    (hrel : StateRel Ω_l Ω_r)
    (hreorg : Reorg m Ω_r Ω'_r) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r :=
  Reorg.preserves_rel hhyp hrel hreorg.to_llbcPlus

/-- Corollary of `Reorg.preserves_rel` for `Reorg .llbcSharp`. -/
theorem Reorg.preserves_rel_llbcSharp (hhyp : ReorgEdgeCaseHyp)
    {Ω_l Ω_r Ω'_r : State}
    (hrel : StateRel Ω_l Ω_r)
    (hreorg : Reorg .llbcSharp Ω_r Ω'_r) :
    ∃ Ω'_l, Reorg .llbcSharp Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  obtain ⟨Ω'_l, hreorg_l, hrel'⟩ := Reorg.preserves_rel hhyp hrel hreorg.to_llbcPlus
  exact ⟨Ω'_l, hreorg_l.to_llbcSharp, hrel'⟩


/-! ## Section 7: Discharging `ReorgEdgeCaseHyp` (Fields 1–2 & Base-Independent Helpers) -/

/-! ### 1. `StateRel.toSymbolic_of_freshOutsideHole` -/

private theorem StateRel.toSymbolic_of_freshOutsideHole {Ω_l Ω_r : State} {h : Hole}
    {w : Val} {σ : SymId} {τ : Ty}
    (hlook : Ω_l.lookup h = some w)
    (hplain : w.isPlainVal = Bool.true)
    (hupd : Ω_l.update h (.sym σ τ) = some Ω_r)
    (hsize : w.sizeof = τ.sizeof)
    (hty : w.ty = τ)
    (huniq : h.UniqueAbsIn Ω_l)
    (hfreshOut : ∀ w', w'.containsSym σ = Bool.false → ∀ Ω', Ω_l.update h w' = some Ω' → Ω'.FreshSym σ) :
    StateRel Ω_l Ω_r := by
  obtain ⟨σ_tmp, hgt, hfresh_tmp⟩ := Ω_l.exists_fresh_sym_gt σ
  have hne : σ ≠ σ_tmp := Nat.ne_of_lt hgt
  obtain ⟨Ω_tmp, hupd_tmp, hlook_tmp⟩ := State.update_lookup_self hlook (.sym σ_tmp τ)
  have hstep₁ : StateRel Ω_l Ω_tmp :=
    StateRel.toSymbolic hlook hplain hfresh_tmp hupd_tmp hsize hty huniq
  have hnosym_tmp : (Val.sym σ_tmp τ).containsSym σ = Bool.false := by
    simp [Val.containsSym, hne]
  have hfresh_σ : Ω_tmp.FreshSym σ := hfreshOut (.sym σ_tmp τ) hnosym_tmp Ω_tmp hupd_tmp
  have hupd_r : Ω_tmp.update h (.sym σ τ) = some Ω_r :=
    (State.update_idem hupd_tmp (.sym σ τ)).trans hupd
  have hstep₂ : StateRel Ω_tmp Ω_r :=
    StateRel.toSymbolic hlook_tmp rfl hfresh_σ hupd_r rfl rfl (huniq.of_update hupd_tmp)
  exact StateRel.trans hstep₁ hstep₂

/-! ### 2. Field 1 (`endAbstraction_toSymbolic_in_abs`) -/

private theorem Val.hasNoLoansOrBorrows_of_isPlainVal' {v : Val}
    (h : v.isPlainVal = Bool.true) :
    v.hasNoLoansOrBorrows = Bool.true := by
  induction v with
  | lit _ | sym _ _ => rfl
  | left v _ ih | right v _ ih => exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at h
    simp [Val.hasNoLoansOrBorrows, ih₀ h.1, ih₁ h.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    cases h

private theorem Val.hasNoLoansOrBorrows_of_lookup_update {v u w v' : Val} {vh : ValHole}
    (hlook : v.lookup vh = some u)
    (hu : u.hasNoLoansOrBorrows = Bool.true)
    (hupd : v.update vh w = some v')
    (hv' : v'.hasNoLoansOrBorrows = Bool.true) :
    v.hasNoLoansOrBorrows = Bool.true := by
  induction vh generalizing u w v' with
  | here =>
    simp only [Val.lookup, Option.some.injEq] at hlook
    subst hlook
    exact hu
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> simp only [Val.update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      have hv₁ : v₁.hasNoLoansOrBorrows = Bool.true := by
        have hp := Val.hasNoLoansOrBorrows_of_lookup hv' (Val.lookup_of_update hupd)
        simp only [Val.hasNoLoansOrBorrows, Bool.and_eq_true] at hp
        exact hp.2
      exact ih hmatch (by simp [Val.hasNoLoansOrBorrows, hu, hv₁]) hupd hv'
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      have hv₀ : v₀.hasNoLoansOrBorrows = Bool.true := by
        have hp := Val.hasNoLoansOrBorrows_of_lookup hv' (Val.lookup_of_update hupd)
        simp only [Val.hasNoLoansOrBorrows, Bool.and_eq_true] at hp
        exact hp.1
      exact ih hmatch (by simp [Val.hasNoLoansOrBorrows, hv₀, hu]) hupd hv'
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hu hupd hv'
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hu hupd hv'
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact False.elim (by
        have hfalse : (Val.borrowMut ℓ w).hasNoLoansOrBorrows = Bool.false := rfl
        have hp := Val.hasNoLoansOrBorrows_of_lookup hv' (Val.lookup_of_update hupd)
        rw [hfalse] at hp; contradiction)
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact False.elim (by
        have hfalse : (Val.loanShr ℓ w).hasNoLoansOrBorrows = Bool.false := rfl
        have hp := Val.hasNoLoansOrBorrows_of_lookup hv' (Val.lookup_of_update hupd)
        rw [hfalse] at hp; contradiction)

private theorem Val.update_ty_eq {v v' u w : Val} {vh : ValHole}
    (hlook : v.lookup vh = some u)
    (hupd : v.update vh w = some v')
    (hty : w.ty = u.ty) :
    v'.ty = v.ty := by
  induction vh generalizing u w v' with
  | here =>
    simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd
    subst hlook hupd
    exact hty
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> simp only [Val.update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.ty, hty])
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.ty, hty])
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.ty, hty])
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.ty, hty])
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.ty, hty])
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.ty, hty])

private theorem Val.not_update_eq_borrowShr {v : Val} {vh : ValHole}
    {σ : SymId} {τ : Ty} {ℓ : Loan} :
    v.update vh (.sym σ τ) ≠ some (.borrowShr ℓ) := by
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
  · simp [Val.update]
  · rw [Val.update_prepend]
    cases δ <;> cases v <;> simp
    all_goals (split <;> simp_all)

private theorem Val.borrowMut_of_update_eq_borrowMut {v v'_r : Val} {vh : ValHole}
    {σ : SymId} {τ : Ty} {ℓ : Loan} {u : Val}
    (hlook : v.lookup vh = some u)
    (hupd : v.update vh (.sym σ τ) = some (.borrowMut ℓ v'_r)) :
    ∃ v'_l vh', v = .borrowMut ℓ v'_l ∧ vh = Hole.ValHole.prepend .borrowMut vh' ∧
      v'_l.lookup vh' = some u ∧ v'_l.update vh' (.sym σ τ) = some v'_r := by
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
  · simp [Val.update] at hupd
  · rw [Val.update_prepend] at hupd
    cases δ <;> cases v <;> simp at hupd
    rename_i ℓ₀ v'_l
    rcases hupd with ⟨hw', rfl⟩
    have hlook' : v'_l.lookup vh' = some u := by
      rwa [Val.lookup_prepend] at hlook
    exact ⟨v'_l, vh', rfl, rfl, hlook', hw'⟩

private theorem ReleaseAbsVals.of_set_update_sym {Ω₀ Ω' : State} {vals : List Val} {idx : Nat}
    {w_l w_r v : Val} {vh : ValHole} {σ : SymId} {τ : Ty}
    (hget : vals[idx]? = some w_l)
    (hlook : w_l.lookup vh = some v)
    (hplain : v.isPlainVal = Bool.true)
    (hupd : w_l.update vh (.sym σ τ) = some w_r)
    (hsize : v.sizeof = τ.sizeof)
    (hty : v.ty = τ)
    (hrel : ReleaseAbsVals Ω₀ (vals.set idx w_r) Ω') :
    ReleaseAbsVals Ω₀ vals Ω' := by
  induction vals generalizing Ω₀ idx with
  | nil => simp at hget
  | cons hd tl ih =>
    cases idx with
    | succ i =>
      simp only [List.getElem?_cons_succ] at hget
      simp only [List.set_cons_succ] at hrel
      cases hrel with
      | plain hhd hrest =>
        exact .plain hhd (ih hget hrest)
      | sharedBorrow hfresh hrest =>
        exact .sharedBorrow hfresh (ih hget hrest)
      | mutBorrow hfreshAnon hfreshSym hrest hsize' hty' hv' =>
        exact .mutBorrow hfreshAnon hfreshSym (ih hget hrest) hsize' hty' hv'
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp only [List.set_cons_zero] at hrel
      cases hrel with
      | plain hw_r_plain hrest =>
        have hw_l_plain : hd.hasNoLoansOrBorrows = Bool.true :=
          Val.hasNoLoansOrBorrows_of_lookup_update hlook
            (Val.hasNoLoansOrBorrows_of_isPlainVal' hplain) hupd hw_r_plain
        exact .plain hw_l_plain hrest
      | sharedBorrow _ _ =>
        exact False.elim (Val.not_update_eq_borrowShr hupd)
      | @mutBorrow _ _ ℓ v'_r _ u_rel σ_rel τ_rel hfreshAnon hfreshSym hrest hsize' hty' hv'_r =>
        obtain ⟨v'_l, vh', rfl, _, hlook', hupd'⟩ :=
          Val.borrowMut_of_update_eq_borrowMut hlook hupd
        have hsize_l : v'_l.sizeof = τ_rel.sizeof := by
          have heq := Val.update_sizeof_eq hlook' hupd' (by simpa [Val.sizeof] using hsize.symm)
          omega
        have hty_l : v'_l.ty = τ_rel := by
          have heq := Val.update_ty_eq hlook' hupd' (by simpa [Val.ty] using hty.symm)
          exact heq.symm.trans hty'
        have hv'_l : v'_l.hasNoLoansOrBorrows = Bool.true :=
          Val.hasNoLoansOrBorrows_of_lookup_update hlook'
            (Val.hasNoLoansOrBorrows_of_isPlainVal' hplain) hupd' hv'_r
        exact .mutBorrow hfreshAnon hfreshSym hrest hsize_l hty_l hv'_l

private theorem findAbs?_updateAbsVals_eq {Ω : State} {absId : AbsId} {A_l : RegionAbs}
    (hfind : Ω.findAbs? absId = some A_l) (vals' : List Val) :
    (Ω.updateAbsVals absId vals').findAbs? absId = some { A_l with vals := vals' } := by
  rcases Ω with ⟨env, abs⟩
  simp only [State.findAbs?, State.updateAbsVals] at hfind ⊢
  induction abs with
  | nil => simp at hfind
  | cons B Bs ih =>
    simp only [List.find?_cons] at hfind
    simp only [List.map_cons, List.find?_cons]
    cases hbeq : B.absId == absId
    · rw [hbeq] at hfind
      simp only [Bool.false_eq_true, ↓reduceIte, hbeq]
      exact ih hfind
    · rw [hbeq] at hfind
      simp only [Option.some.injEq] at hfind
      subst hfind
      simp [hbeq]

private theorem Reorg.endAbstraction_toSymbolic_in_abs_holds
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
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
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
        exact ⟨Ω'_r, .endAbstraction (Or.inl rfl) (hId_l ▸ hA_l) hrel_l (hId_l ▸ huniqA_l), .refl Ω'_r⟩


private theorem ReleaseAbsVals.eq_of_all_hasNoLoansOrBorrows {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω vs Ω')
    (hall : ∀ x ∈ vs, x.hasNoLoansOrBorrows = Bool.true) :
    Ω' = Ω := by
  induction hrel with
  | nil _ => rfl
  | plain _ _ ih =>
    exact ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
  | sharedBorrow =>
    have hfalse := hall _ List.mem_cons_self
    simp [Val.hasNoLoansOrBorrows] at hfalse
  | mutBorrow =>
    have hfalse := hall _ List.mem_cons_self
    simp [Val.hasNoLoansOrBorrows] at hfalse

private theorem ToAbs.noLoans_and_vals_plain_of_noBorBot {w : Val} {As_inner : List RegionAbs}
    (hto : ToAbs w As_inner)
    (hnoBorBot : w.hasNoBorrowsOrBot = Bool.true)
    (hnoShr : ∀ ℓ y, .loanShr ℓ y ∉ As_inner.flatMap RegionAbs.vals)
    (hnoMut : ∀ ℓ τ', .loanMut ℓ τ' ∉ As_inner.flatMap RegionAbs.vals) :
    w.hasNoLoansOrBorrows = Bool.true ∧
      (∀ x ∈ As_inner.flatMap RegionAbs.vals, x.hasNoLoansOrBorrows = Bool.true) := by
  induction hto with
  | empty hplain =>
    exact ⟨hplain, by simp⟩
  | plain _ _ hplain =>
    have hp := Val.hasNoLoansOrBorrows_of_isPlainVal' hplain
    exact ⟨hp, by simp [hp]⟩
  | sumLeft _ ih =>
    exact ih hnoBorBot hnoShr hnoMut
  | sumRight _ ih =>
    exact ih hnoBorBot hnoShr hnoMut
  | pair _ _ _ ih_l ih_r =>
    simp only [Val.hasNoBorrowsOrBot, Bool.and_eq_true] at hnoBorBot
    simp only [List.flatMap_append, List.mem_append, not_or] at hnoShr hnoMut
    obtain ⟨hl₁, hl₂⟩ := ih_l hnoBorBot.1 (fun ℓ y => (hnoShr ℓ y).1) (fun ℓ τ' => (hnoMut ℓ τ').1)
    obtain ⟨hr₁, hr₂⟩ := ih_r hnoBorBot.2 (fun ℓ y => (hnoShr ℓ y).2) (fun ℓ τ' => (hnoMut ℓ τ').2)
    refine ⟨by simp [Val.hasNoLoansOrBorrows, hl₁, hr₁], ?_⟩
    intro x hx
    rw [List.flatMap_append, List.mem_append] at hx
    rcases hx with hx | hx
    · exact hl₂ x hx
    · exact hr₂ x hx
  | sharedBorrow =>
    simp [Val.hasNoBorrowsOrBot] at hnoBorBot
  | sharedLoan _ _ ℓ y =>
    exact False.elim (hnoShr ℓ y (by simp))
  | mutLoan _ _ ℓ τ' =>
    exact False.elim (hnoMut ℓ τ' (by simp))
  | mutBorrow =>
    simp [Val.hasNoBorrowsOrBot] at hnoBorBot

private inductive ExtractedToAbs (A : RegionAbs) (v : Val) (As' : List RegionAbs) : Prop where
  | plainCase
      (hvals : ∀ x ∈ A.vals, x.hasNoLoansOrBorrows = Bool.true)
      (hto' : ToAbs v As')
  | sharedBorrowCase (vh : ValHole) (ℓ : Loan)
      (hvals : A.vals = [.borrowShr ℓ])
      (hlook : v.lookup vh = some (.borrowShr ℓ))
      (hnoBor : ∀ h₀ : Hole, h₀.insideBorrowedValue = Bool.false →
        (h₀.append vh).insideBorrowedValue = Bool.false)
      (hupd_to : ∀ v', v.update vh (.bot (.ref 0 .unit)) = some v' → ToAbs v' As')
  | mutBorrowCase (vh : ValHole) (ℓ : Loan) (w : Val) (τ : Ty) (vs_rest : List Val)
      (hvals : A.vals = .borrowMut ℓ (.ignored τ) :: vs_rest)
      (hrest_plain : ∀ x ∈ vs_rest, x.hasNoLoansOrBorrows = Bool.true)
      (hlook : v.lookup vh = some (.borrowMut ℓ w))
      (hw_plain : w.isPlainVal = Bool.true)
      (hw_size : w.sizeof = τ.sizeof)
      (hw_ty : w.ty = τ)
      (hnoBor : ∀ h₀ : Hole, h₀.insideBorrowedValue = Bool.false →
        (h₀.append vh).insideBorrowedValue = Bool.false)
      (hupd_to : ∀ v', v.update vh (.bot (.refMut 0 τ)) = some v' → ToAbs v' As')

private theorem ToAbs.extract_mem {v : Val} {As : List RegionAbs} {A : RegionAbs}
    (hnoIgn : ∀ w : Val, w.hasNoBorrowsOrBot = Bool.true → w.hasNoLoansOrBorrows = Bool.true →
      w.isPlainVal = Bool.true)
    (hto : ToAbs v As)
    (hmem : A ∈ As)
    (hnoShr : ∀ ℓ y, .loanShr ℓ y ∉ A.vals)
    (hnoMut : ∀ ℓ τ', .loanMut ℓ τ' ∉ A.vals) :
    ExtractedToAbs A v (As.filter (fun B => B.absId != A.absId)) := by
  induction hto with
  | empty => cases hmem
  | plain absId regions hplain =>
    simp only [List.mem_singleton] at hmem
    subst hmem
    simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      List.filter_nil]
    exact .plainCase
      (by intro x hx; simp only [List.mem_singleton] at hx; subst hx
          exact Val.hasNoLoansOrBorrows_of_isPlainVal' hplain)
      (.empty (Val.hasNoLoansOrBorrows_of_isPlainVal' hplain))
  | sharedBorrow absId regions ℓ =>
    simp only [List.mem_singleton] at hmem
    subst hmem
    simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      List.filter_nil]
    refine .sharedBorrowCase .here ℓ rfl rfl (fun _ h => h) ?_
    intro v' hv'
    simp only [Val.update, Option.some.injEq] at hv'
    subst hv'
    exact .empty rfl
  | sharedLoan _ _ ℓ y =>
    simp only [List.mem_singleton] at hmem
    subst hmem
    exact False.elim (hnoShr ℓ y (by simp))
  | mutLoan _ _ ℓ τ' =>
    simp only [List.mem_singleton] at hmem
    subst hmem
    exact False.elim (hnoMut ℓ τ' (by simp))
  | @mutBorrow ℓ w As_inner absId regions τ hnoBorBot hinner _ hsize hty =>
    simp only [List.mem_singleton] at hmem
    subst hmem
    simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      List.filter_nil]
    obtain ⟨hw_noLB, hrest_plain⟩ :=
      ToAbs.noLoans_and_vals_plain_of_noBorBot hinner hnoBorBot
        (fun ℓ' y h => hnoShr ℓ' y (List.mem_cons_of_mem _ h))
        (fun ℓ' τ' h => hnoMut ℓ' τ' (List.mem_cons_of_mem _ h))
    refine .mutBorrowCase .here ℓ w τ (As_inner.flatMap RegionAbs.vals)
      rfl hrest_plain rfl (hnoIgn w hnoBorBot hw_noLB) hsize hty (fun _ h => h) ?_
    intro v' hv'
    simp only [Val.update, Option.some.injEq] at hv'
    subst hv'
    exact .empty rfl
  | @sumLeft v₀ τ₁ As₀ _ ih =>
    rcases ih hmem with ⟨hvals, hto'⟩ | ⟨vh, ℓ, hvals, hlook, hnoBor, hupd_to⟩ |
      ⟨vh, ℓ, w, τ, vs_rest, hvals, hrest_plain, hlook, hw_plain, hw_size, hw_ty, hnoBor, hupd_to⟩
    · exact .plainCase hvals (.sumLeft hto')
    · refine .sharedBorrowCase (Hole.ValHole.prepend .left vh) ℓ hvals
        (by rw [Val.lookup_prepend]; exact hlook)
        (fun h₀ hh₀ => by rw [Hole.append_prepend]; exact hnoBor _ (by simp [Hole.insideBorrowedValue, ValStep.isBorrowed, hh₀]))
        ?_
      intro v' hv'
      rw [Val.update_prepend] at hv'
      cases hupd₀ : v₀.update vh (.bot (.ref 0 .unit)) with
      | none => simp [hupd₀] at hv'
      | some v₀' =>
        simp [hupd₀] at hv'
        subst hv'
        exact .sumLeft (hupd_to v₀' hupd₀)
    · refine .mutBorrowCase (Hole.ValHole.prepend .left vh) ℓ w τ vs_rest hvals hrest_plain
        (by rw [Val.lookup_prepend]; exact hlook) hw_plain hw_size hw_ty
        (fun h₀ hh₀ => by rw [Hole.append_prepend]; exact hnoBor _ (by simp [Hole.insideBorrowedValue, ValStep.isBorrowed, hh₀]))
        ?_
      intro v' hv'
      rw [Val.update_prepend] at hv'
      cases hupd₀ : v₀.update vh (.bot (.refMut 0 τ)) with
      | none => simp [hupd₀] at hv'
      | some v₀' =>
        simp [hupd₀] at hv'
        subst hv'
        exact .sumLeft (hupd_to v₀' hupd₀)
  | @sumRight v₀ τ₀ As₀ _ ih =>
    rcases ih hmem with ⟨hvals, hto'⟩ | ⟨vh, ℓ, hvals, hlook, hnoBor, hupd_to⟩ |
      ⟨vh, ℓ, w, τ, vs_rest, hvals, hrest_plain, hlook, hw_plain, hw_size, hw_ty, hnoBor, hupd_to⟩
    · exact .plainCase hvals (.sumRight hto')
    · refine .sharedBorrowCase (Hole.ValHole.prepend .right vh) ℓ hvals
        (by rw [Val.lookup_prepend]; exact hlook)
        (fun h₀ hh₀ => by rw [Hole.append_prepend]; exact hnoBor _ (by simp [Hole.insideBorrowedValue, ValStep.isBorrowed, hh₀]))
        ?_
      intro v' hv'
      rw [Val.update_prepend] at hv'
      cases hupd₀ : v₀.update vh (.bot (.ref 0 .unit)) with
      | none => simp [hupd₀] at hv'
      | some v₀' =>
        simp [hupd₀] at hv'
        subst hv'
        exact .sumRight (hupd_to v₀' hupd₀)
    · refine .mutBorrowCase (Hole.ValHole.prepend .right vh) ℓ w τ vs_rest hvals hrest_plain
        (by rw [Val.lookup_prepend]; exact hlook) hw_plain hw_size hw_ty
        (fun h₀ hh₀ => by rw [Hole.append_prepend]; exact hnoBor _ (by simp [Hole.insideBorrowedValue, ValStep.isBorrowed, hh₀]))
        ?_
      intro v' hv'
      rw [Val.update_prepend] at hv'
      cases hupd₀ : v₀.update vh (.bot (.refMut 0 τ)) with
      | none => simp [hupd₀] at hv'
      | some v₀' =>
        simp [hupd₀] at hv'
        subst hv'
        exact .sumRight (hupd_to v₀' hupd₀)
  | @pair v_l v_r As_l As_r hl hr hdisj ih_l ih_r =>
    rw [List.filter_append]
    rcases List.mem_append.mp hmem with hmem_l | hmem_r
    · have hfilt_r : As_r.filter (fun B => B.absId != A.absId) = As_r := by
        apply List.filter_eq_self.mpr
        intro B hB
        simp only [bne_iff_ne, ne_eq]
        intro hEq
        exact hdisj A.absId (List.mem_map_of_mem hmem_l) (hEq ▸ List.mem_map_of_mem hB)
      rw [hfilt_r]
      have hdisj' : ∀ id ∈ (As_l.filter (fun B => B.absId != A.absId)).map RegionAbs.absId,
          id ∉ As_r.map RegionAbs.absId := by
        intro id hid
        rw [List.mem_map] at hid
        obtain ⟨B, hB, rfl⟩ := hid
        exact hdisj B.absId (List.mem_map_of_mem (List.mem_filter.mp hB).1)
      rcases ih_l hmem_l with ⟨hvals, hto'⟩ | ⟨vh, ℓ, hvals, hlook, hnoBor, hupd_to⟩ |
        ⟨vh, ℓ, w, τ, vs_rest, hvals, hrest_plain, hlook, hw_plain, hw_size, hw_ty, hnoBor, hupd_to⟩
      · exact .plainCase hvals (.pair hto' hr hdisj')
      · refine .sharedBorrowCase (Hole.ValHole.prepend .fst vh) ℓ hvals
          (by rw [Val.lookup_prepend]; exact hlook)
          (fun h₀ hh₀ => by rw [Hole.append_prepend]; exact hnoBor _ (by simp [Hole.insideBorrowedValue, ValStep.isBorrowed, hh₀]))
          ?_
        intro v' hv'
        rw [Val.update_prepend] at hv'
        cases hupd₀ : v_l.update vh (.bot (.ref 0 .unit)) with
        | none => simp [hupd₀] at hv'
        | some v_l' =>
          simp [hupd₀] at hv'
          subst hv'
          exact .pair (hupd_to v_l' hupd₀) hr hdisj'
      · refine .mutBorrowCase (Hole.ValHole.prepend .fst vh) ℓ w τ vs_rest hvals hrest_plain
          (by rw [Val.lookup_prepend]; exact hlook) hw_plain hw_size hw_ty
          (fun h₀ hh₀ => by rw [Hole.append_prepend]; exact hnoBor _ (by simp [Hole.insideBorrowedValue, ValStep.isBorrowed, hh₀]))
          ?_
        intro v' hv'
        rw [Val.update_prepend] at hv'
        cases hupd₀ : v_l.update vh (.bot (.refMut 0 τ)) with
        | none => simp [hupd₀] at hv'
        | some v_l' =>
          simp [hupd₀] at hv'
          subst hv'
          exact .pair (hupd_to v_l' hupd₀) hr hdisj'
    · have hfilt_l : As_l.filter (fun B => B.absId != A.absId) = As_l := by
        apply List.filter_eq_self.mpr
        intro B hB
        simp only [bne_iff_ne, ne_eq]
        intro hEq
        exact hdisj B.absId (List.mem_map_of_mem hB) (hEq ▸ List.mem_map_of_mem hmem_r)
      rw [hfilt_l]
      have hdisj' : ∀ id ∈ As_l.map RegionAbs.absId,
          id ∉ (As_r.filter (fun B => B.absId != A.absId)).map RegionAbs.absId := by
        intro id hid hmem_map
        rw [List.mem_map] at hmem_map
        obtain ⟨B, hB, rfl⟩ := hmem_map
        exact hdisj B.absId hid (List.mem_map_of_mem (List.mem_filter.mp hB).1)
      rcases ih_r hmem_r with ⟨hvals, hto'⟩ | ⟨vh, ℓ, hvals, hlook, hnoBor, hupd_to⟩ |
        ⟨vh, ℓ, w, τ, vs_rest, hvals, hrest_plain, hlook, hw_plain, hw_size, hw_ty, hnoBor, hupd_to⟩
      · exact .plainCase hvals (.pair hl hto' hdisj')
      · refine .sharedBorrowCase (Hole.ValHole.prepend .snd vh) ℓ hvals
          (by rw [Val.lookup_prepend]; exact hlook)
          (fun h₀ hh₀ => by rw [Hole.append_prepend]; exact hnoBor _ (by simp [Hole.insideBorrowedValue, ValStep.isBorrowed, hh₀]))
          ?_
        intro v' hv'
        rw [Val.update_prepend] at hv'
        cases hupd₀ : v_r.update vh (.bot (.ref 0 .unit)) with
        | none => simp [hupd₀] at hv'
        | some v_r' =>
          simp [hupd₀] at hv'
          subst hv'
          exact .pair hl (hupd_to v_r' hupd₀) hdisj'
      · refine .mutBorrowCase (Hole.ValHole.prepend .snd vh) ℓ w τ vs_rest hvals hrest_plain
          (by rw [Val.lookup_prepend]; exact hlook) hw_plain hw_size hw_ty
          (fun h₀ hh₀ => by rw [Hole.append_prepend]; exact hnoBor _ (by simp [Hole.insideBorrowedValue, ValStep.isBorrowed, hh₀]))
          ?_
        intro v' hv'
        rw [Val.update_prepend] at hv'
        cases hupd₀ : v_r.update vh (.bot (.refMut 0 τ)) with
        | none => simp [hupd₀] at hv'
        | some v_r' =>
          simp [hupd₀] at hv'
          subst hv'
          exact .pair hl (hupd_to v_r' hupd₀) hdisj'

private theorem insideSharedValue_eq_false_of_insideBorrowedValue_eq_false {h : Hole}
    (hnoBor : h.insideBorrowedValue = Bool.false) :
    h.insideSharedValue = Bool.false := by
  induction h with
  | id _ | abs _ _ => rfl
  | step h δ ih =>
    simp only [Hole.insideBorrowedValue, Bool.or_eq_false_iff] at hnoBor
    simp only [Hole.insideSharedValue, ih hnoBor.2, Bool.or_false]
    cases δ <;> simp [ValStep.isBorrowed, ValStep.isShared] at hnoBor ⊢

private theorem pushAbsList_nil_eq (Ω : State) : Ω.pushAbsList [] = Ω := by
  apply State.ext
  · intro _; rfl
  · simp [State.pushAbsList]

private theorem StateRel.move_unnamed_to_unnamed {Ω : State} {u_src u_dst : Unnamed} {w : Val}
    (hlook : Ω (.unnamed u_src) = some w)
    (hnoOuter : w.hasOuterLoan = Bool.false)
    (hne : u_src ≠ u_dst)
    (hfresh : Ω (.unnamed u_dst) = none) :
    StateRel Ω ((Ω.erase (.unnamed u_src)).set (.unnamed u_dst) w) := by
  have hne_id : Ident.unnamed u_src ≠ Ident.unnamed u_dst := fun h => hne (Ident.unnamed.inj h)
  have hlook_h : Ω.lookup (.id (.unnamed u_src)) = some w := hlook
  have hupd_h : Ω.update (.id (.unnamed u_src)) (.bot w.ty) =
      some (Ω.set (.unnamed u_src) (.bot w.ty)) := rfl
  have hfresh' : (Ω.set (.unnamed u_src) (.bot w.ty)) (.unnamed u_dst) = none := by
    rw [State.set_ne _ _ hne_id.symm, hfresh]
  have hstep₁ : StateRel Ω
      ((Ω.set (.unnamed u_src) (.bot w.ty)).set (.unnamed u_dst) w) :=
    StateRel.moveValue hlook_h hnoOuter rfl rfl hupd_h hfresh' w.sizeof_ty.symm
  have hlook_bot :
      ((Ω.set (.unnamed u_src) (.bot w.ty)).set (.unnamed u_dst) w) (.unnamed u_src) =
        some (.bot w.ty) := by
    rw [State.set_ne _ _ hne_id, State.set_self]
  have hstep₂ := StateRel.toAbs hlook_bot (ToAbs.empty (v := .bot w.ty) rfl) (by simp) (by simp)
  rw [pushAbsList_nil_eq] at hstep₂
  have heq :
      ((Ω.set (.unnamed u_src) (.bot w.ty)).set (.unnamed u_dst) w).erase (.unnamed u_src) =
        (Ω.erase (.unnamed u_src)).set (.unnamed u_dst) w := by
    rw [State.erase_set_ne _ _ hne_id.symm, State.erase_set_self]
  rw [heq] at hstep₂
  exact StateRel.trans hstep₁ hstep₂

private theorem State.removeAbs_pushAbsList_eq {Ω : State} {As : List RegionAbs} {absId : AbsId}
    (hfresh : Ω.FreshAbsId absId) :
    (Ω.pushAbsList As).removeAbs absId =
      Ω.pushAbsList (As.filter (fun B => B.absId != absId)) := by
  apply State.ext
  · intro _; rfl
  · simp only [State.removeAbs, State.pushAbsList, List.filter_append]
    have hrem : Ω.abs.filter (fun B => B.absId != absId) = Ω.abs := by
      apply List.filter_eq_self.mpr
      intro B hB
      simp only [bne_iff_ne, ne_eq]
      intro hEq
      exact hfresh ⟨B, hB, hEq⟩
    rw [hrem]

private theorem Reorg.endAbstraction_toAbs_mem_of_noIgnored
    (hnoIgn : ∀ w : Val, w.hasNoBorrowsOrBot = Bool.true → w.hasNoLoansOrBorrows = Bool.true →
      w.isPlainVal = Bool.true)
    {Ω_l Ω'_r : State} {u : Unnamed} {v : Val} {As : List RegionAbs} {A : RegionAbs}
    (hlook : Ω_l (.unnamed u) = some v)
    (htoAbs : ToAbs v As)
    (_hnodup : (As.map RegionAbs.absId).Nodup)
    (hfresh : ∀ B ∈ As, Ω_l.FreshAbsId B.absId)
    (hnot_ne : ¬ ∀ B ∈ As, B.absId ≠ A.absId)
    (hA : ((Ω_l.erase (.unnamed u)).pushAbsList As).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals (((Ω_l.erase (.unnamed u)).pushAbsList As).removeAbs A.absId) A.vals Ω'_r) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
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
  rcases htoAbs.extract_mem hnoIgn hmemA hnoShrA hnoMutA with
    ⟨hvals, hto'⟩ |
    ⟨vh, ℓ, hvals, hlook_vh, hnoBor_vh, hupd_to⟩ |
    ⟨vh, ℓ, w, τ, vs_rest, hvals, hrest_plain, hlook_vh, hw_plain, hw_size, hw_ty, hnoBor_vh, hupd_to⟩
  · -- Case 1: `A` held only plain values (`ToAbs.plain`).
    have hEq := ReleaseAbsVals.eq_of_all_hasNoLoansOrBorrows hrel_vals hvals
    subst hEq
    exact ⟨Ω_l, .none Ω_l, StateRel.toAbs hlook hto' hto'.nodup_absId hfresh'⟩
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
        have hstep₁ : StateRel Ω_l ((Ω_l.set (.unnamed u) v').set (.unnamed u_tmp) (.borrowShr ℓ)) :=
          StateRel.moveValue hlook_h rfl hnotInBor hnotInAbs hupd_h hfresh_tmp₁ rfl
        let Ω_mid := (Ω_l.set (.unnamed u) v').set (.unnamed u_tmp) (.borrowShr ℓ)
        have hlook_mid_u : Ω_mid (.unnamed u) = some v' := by
          simp only [Ω_mid]
          rw [State.set_ne _ _ (fun h => hne_u_tmp (Ident.unnamed.inj h)), State.set_self]
        have hto'_v' : ToAbs v' As' := hupd_to v' hv'_upd
        have hstep₂ : StateRel Ω_mid ((Ω_mid.erase (.unnamed u)).pushAbsList As') :=
          StateRel.toAbs hlook_mid_u hto'_v' hto'_v'.nodup_absId (fun B hB => hfresh' B hB)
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
        have hstep₃ := StateRel.move_unnamed_to_unnamed hlook_base_tmp rfl hne_tmp_u' hfresh_base_u'
        have hfresh_base_tmp : Ω_base (.unnamed u_tmp) = Option.none := by
          simp only [Ω_base, State.pushAbsList_apply]
          rw [State.erase_ne _ (fun h => hne_u_tmp (Ident.unnamed.inj h).symm), hfresh_tmp_l]
        rw [State.erase_set_of_none hfresh_base_tmp] at hstep₃
        exact ⟨Ω_l, .none Ω_l, StateRel.trans hstep₁ (StateRel.trans hstep₂ hstep₃)⟩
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
      have hstep₁ : StateRel Ω_l ((Ω_l.set (.unnamed u) v').set (.unnamed u_tmp) (.borrowMut ℓ w)) :=
        StateRel.moveValue hlook_h rfl hnotInBor hnotInAbs hupd_h hfresh_tmp₁ rfl
      let Ω_mid := (Ω_l.set (.unnamed u) v').set (.unnamed u_tmp) (.borrowMut ℓ w)
      have hlook_mid_u : Ω_mid (.unnamed u) = some v' := by
        simp only [Ω_mid]
        rw [State.set_ne _ _ (fun h => hne_u_tmp (Ident.unnamed.inj h)), State.set_self]
      have hto'_v' : ToAbs v' As' := hupd_to v' hv'_upd
      have hstep₂ : StateRel Ω_mid ((Ω_mid.erase (.unnamed u)).pushAbsList As') :=
        StateRel.toAbs hlook_mid_u hto'_v' hto'_v'.nodup_absId (fun B hB => hfresh' B hB)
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
      have hstep_sym : StateRel (Ω_base.set (.unnamed u_tmp) (.borrowMut ℓ w))
          (Ω_base.set (.unnamed u_tmp) (.borrowMut ℓ (.sym σ τ))) := by
        refine StateRel.toSymbolic_of_freshOutsideHole hlook_sym hw_plain hupd_sym hw_size hw_ty trivial ?_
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
      have hstep₃ := StateRel.move_unnamed_to_unnamed hlook_base_tmp rfl hne_tmp_u' hfresh_base_u'
      have hfresh_base_tmp : Ω_base (.unnamed u_tmp) = Option.none := by
        simp only [Ω_base, State.pushAbsList_apply]
        rw [State.erase_ne _ (fun h => hne_u_tmp (Ident.unnamed.inj h).symm), hfresh_tmp_l]
      rw [State.erase_set_of_none hfresh_base_tmp] at hstep₃
      exact ⟨Ω_l, .none Ω_l,
        StateRel.trans hstep₁ (StateRel.trans hstep₂ (StateRel.trans hstep_sym hstep₃))⟩


/-! ### 1. Uniqueness of `absId`s & Inverse Freshness Across `State.update` -/

private theorem RegionAbs.eq_of_countP_le_one {abs : List RegionAbs} {absId : AbsId}
    (hcnt : abs.countP (fun B => B.absId == absId) ≤ 1)
    {A B : RegionAbs} (hA : A ∈ abs) (hB : B ∈ abs)
    (hA_id : A.absId = absId) (hB_id : B.absId = absId) :
    B = A := by
  induction abs with
  | nil => nomatch hA
  | cons hd tl ih =>
    simp only [List.countP_cons] at hcnt
    rcases List.mem_cons.mp hA with rfl | hA_tl <;>
    rcases List.mem_cons.mp hB with rfl | hB_tl
    · rfl
    · have hhd : (A.absId == absId) = Bool.true := beq_iff_eq.mpr hA_id
      simp only [hhd, ↓reduceIte] at hcnt
      have hpos : 0 < tl.countP (fun C => C.absId == absId) :=
        List.countP_pos_iff.mpr ⟨B, hB_tl, beq_iff_eq.mpr hB_id⟩
      omega
    · have hhd : (B.absId == absId) = Bool.true := beq_iff_eq.mpr hB_id
      simp only [hhd, ↓reduceIte] at hcnt
      have hpos : 0 < tl.countP (fun C => C.absId == absId) :=
        List.countP_pos_iff.mpr ⟨A, hA_tl, beq_iff_eq.mpr hA_id⟩
      omega
    · exact ih (Nat.le_trans (Nat.le_add_right _ _) hcnt) hA_tl hB_tl

private theorem State.FreshSym.of_lookup_false_update {Ω Ω' : State} {h : Hole} {u w : Val} {σ : SymId}
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω')
    (hu : u.containsSym σ = Bool.false)
    (huniq : ∀ absId, h.root.absId? = some absId → Ω.abs.countP (fun B => B.absId == absId) ≤ 1)
    (hfresh' : Ω'.FreshSym σ) :
    Ω.FreshSym σ := by
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  rw [h_eq] at hlook hupd
  cases hlook₀ : Ω.lookup (Hole.ofRoot h.root) with
  | none =>
    rw [State.lookup_append_none hlook₀] at hlook
    contradiction
  | some v₀ =>
    rw [State.lookup_append hlook₀] at hlook
    obtain ⟨v₀', hv₀_upd, hupd₀⟩ := State.update_append_inv hlook₀ vh hupd
    rintro (⟨id, z, hget, hcon⟩ | ⟨B, hB, hcon⟩)
    · cases hr : h.root with
      | abs absId idx =>
        rw [hr] at hupd₀
        simp only [Hole.ofRoot, State.update] at hupd₀
        cases hfind : Ω.findAbs? absId with
        | none => simp [hfind] at hupd₀
        | some A =>
          simp only [hfind] at hupd₀
          split at hupd₀ <;> try contradiction
          simp only [Option.some.injEq] at hupd₀
          subst hupd₀
          exact hfresh' (Or.inl ⟨id, z, hget, hcon⟩)
      | id id₀ =>
        rw [hr] at hlook₀ hupd₀
        simp only [Hole.ofRoot, State.lookup, State.update, Option.some.injEq] at hlook₀ hupd₀
        subst hupd₀
        by_cases hid : id = id₀
        · subst hid
          rw [hlook₀] at hget
          injection hget with hz; subst hz
          have hcon' := Val.containsSym_of_lookup_false_update hlook hv₀_upd hu hcon
          exact hfresh' (Or.inl ⟨id, v₀', State.set_self _ _ _, hcon'⟩)
        · exact hfresh' (Or.inl ⟨id, z, by rw [State.set_ne _ _ hid, hget], hcon⟩)
    · cases hr : h.root with
      | id id₀ =>
        rw [hr] at hupd₀
        simp only [Hole.ofRoot, State.update, Option.some.injEq] at hupd₀
        subst hupd₀
        exact hfresh' (Or.inr ⟨B, hB, hcon⟩)
      | abs absId idx =>
        have hcnt := huniq absId (by simp [hr, HoleRoot.absId?])
        rw [hr] at hlook₀ hupd₀
        simp only [Hole.ofRoot, State.lookup, State.update] at hlook₀ hupd₀
        cases hfind : Ω.findAbs? absId with
        | none => simp [hfind] at hlook₀
        | some A =>
          simp only [hfind] at hlook₀ hupd₀
          have hlt : idx < A.vals.length := (List.getElem?_eq_some_iff.mp hlook₀).1
          simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd₀
          subst hupd₀
          have ⟨hA_mem, hA_id⟩ := State.mem_abs_of_findAbs? hfind
          by_cases hBeq : B.absId == absId
          · have hBA : B = A :=
              RegionAbs.eq_of_countP_le_one hcnt hA_mem hB hA_id (eq_of_beq hBeq)
            subst hBA
            simp only [RegionAbs.containsSym, List.any_eq_true] at hcon
            obtain ⟨z, hz, hz_con⟩ := hcon
            obtain ⟨j, hj_lt, rfl⟩ := List.getElem_of_mem hz
            have hB'_mem : { B with vals := B.vals.set idx v₀' } ∈
                (Ω.updateAbsVals absId (B.vals.set idx v₀')).abs := by
              simp only [State.updateAbsVals, List.mem_map]
              exact ⟨B, hB, by simp [hBeq]⟩
            by_cases hj : j = idx
            · subst hj
              have hv₀_eq : B.vals[j] = v₀ := by
                rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hlook₀
                exact hlook₀
              rw [hv₀_eq] at hz_con
              have hcon' := Val.containsSym_of_lookup_false_update hlook hv₀_upd hu hz_con
              have hv₀'_mem : v₀' ∈ B.vals.set j v₀' := by
                have hget_set : (B.vals.set j v₀')[j]? = some v₀' := by
                  rw [List.getElem?_set_self hlt]
                exact List.mem_of_getElem? hget_set
              exact hfresh' (Or.inr ⟨_, hB'_mem, List.any_eq_true.mpr ⟨v₀', hv₀'_mem, hcon'⟩⟩)
            · have hz_mem : B.vals[j] ∈ B.vals.set idx v₀' := by
                have hget_set : (B.vals.set idx v₀')[j]? = some B.vals[j] := by
                  rw [List.getElem?_set_ne (Ne.symm hj), List.getElem?_eq_getElem hj_lt]
                exact List.mem_of_getElem? hget_set
              exact hfresh' (Or.inr ⟨_, hB'_mem, List.any_eq_true.mpr ⟨B.vals[j], hz_mem, hz_con⟩⟩)
          · have hB'_mem : B ∈ (Ω.updateAbsVals absId (A.vals.set idx v₀')).abs := by
              simp only [State.updateAbsVals, List.mem_map]
              exact ⟨B, hB, by simp [hBeq]⟩
            exact hfresh' (Or.inr ⟨B, hB'_mem, hcon⟩)

private theorem State.FreshLoan.of_lookup_false_update {Ω Ω' : State} {h : Hole} {u w : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω')
    (hu : u.containsLoan ℓ = Bool.false)
    (huniq : ∀ absId, h.root.absId? = some absId → Ω.abs.countP (fun B => B.absId == absId) ≤ 1)
    (hfresh' : Ω'.FreshLoan ℓ) :
    Ω.FreshLoan ℓ := by
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  rw [h_eq] at hlook hupd
  cases hlook₀ : Ω.lookup (Hole.ofRoot h.root) with
  | none =>
    rw [State.lookup_append_none hlook₀] at hlook
    contradiction
  | some v₀ =>
    rw [State.lookup_append hlook₀] at hlook
    obtain ⟨v₀', hv₀_upd, hupd₀⟩ := State.update_append_inv hlook₀ vh hupd
    rintro (⟨id, z, hget, hcon⟩ | ⟨B, hB, hcon⟩)
    · cases hr : h.root with
      | abs absId idx =>
        rw [hr] at hupd₀
        simp only [Hole.ofRoot, State.update] at hupd₀
        cases hfind : Ω.findAbs? absId with
        | none => simp [hfind] at hupd₀
        | some A =>
          simp only [hfind] at hupd₀
          split at hupd₀ <;> try contradiction
          simp only [Option.some.injEq] at hupd₀
          subst hupd₀
          exact hfresh' (Or.inl ⟨id, z, hget, hcon⟩)
      | id id₀ =>
        rw [hr] at hlook₀ hupd₀
        simp only [Hole.ofRoot, State.lookup, State.update, Option.some.injEq] at hlook₀ hupd₀
        subst hupd₀
        by_cases hid : id = id₀
        · subst hid
          rw [hlook₀] at hget
          injection hget with hz; subst hz
          have hcon' := Val.containsLoan_of_lookup_false_update hlook hv₀_upd hu hcon
          exact hfresh' (Or.inl ⟨id, v₀', State.set_self _ _ _, hcon'⟩)
        · exact hfresh' (Or.inl ⟨id, z, by rw [State.set_ne _ _ hid, hget], hcon⟩)
    · cases hr : h.root with
      | id id₀ =>
        rw [hr] at hupd₀
        simp only [Hole.ofRoot, State.update, Option.some.injEq] at hupd₀
        subst hupd₀
        exact hfresh' (Or.inr ⟨B, hB, hcon⟩)
      | abs absId idx =>
        have hcnt := huniq absId (by simp [hr, HoleRoot.absId?])
        rw [hr] at hlook₀ hupd₀
        simp only [Hole.ofRoot, State.lookup, State.update] at hlook₀ hupd₀
        cases hfind : Ω.findAbs? absId with
        | none => simp [hfind] at hlook₀
        | some A =>
          simp only [hfind] at hlook₀ hupd₀
          have hlt : idx < A.vals.length := (List.getElem?_eq_some_iff.mp hlook₀).1
          simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd₀
          subst hupd₀
          have ⟨hA_mem, hA_id⟩ := State.mem_abs_of_findAbs? hfind
          by_cases hBeq : B.absId == absId
          · have hBA : B = A :=
              RegionAbs.eq_of_countP_le_one hcnt hA_mem hB hA_id (eq_of_beq hBeq)
            subst hBA
            simp only [RegionAbs.containsLoan, List.any_eq_true] at hcon
            obtain ⟨z, hz, hz_con⟩ := hcon
            obtain ⟨j, hj_lt, rfl⟩ := List.getElem_of_mem hz
            have hB'_mem : { B with vals := B.vals.set idx v₀' } ∈
                (Ω.updateAbsVals absId (B.vals.set idx v₀')).abs := by
              simp only [State.updateAbsVals, List.mem_map]
              exact ⟨B, hB, by simp [hBeq]⟩
            by_cases hj : j = idx
            · subst hj
              have hv₀_eq : B.vals[j] = v₀ := by
                rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hlook₀
                exact hlook₀
              rw [hv₀_eq] at hz_con
              have hcon' := Val.containsLoan_of_lookup_false_update hlook hv₀_upd hu hz_con
              have hv₀'_mem : v₀' ∈ B.vals.set j v₀' := by
                have hget_set : (B.vals.set j v₀')[j]? = some v₀' := by
                  rw [List.getElem?_set_self hlt]
                exact List.mem_of_getElem? hget_set
              exact hfresh' (Or.inr ⟨_, hB'_mem, List.any_eq_true.mpr ⟨v₀', hv₀'_mem, hcon'⟩⟩)
            · have hz_mem : B.vals[j] ∈ B.vals.set idx v₀' := by
                have hget_set : (B.vals.set idx v₀')[j]? = some B.vals[j] := by
                  rw [List.getElem?_set_ne (Ne.symm hj), List.getElem?_eq_getElem hj_lt]
                exact List.mem_of_getElem? hget_set
              exact hfresh' (Or.inr ⟨_, hB'_mem, List.any_eq_true.mpr ⟨B.vals[j], hz_mem, hz_con⟩⟩)
          · have hB'_mem : B ∈ (Ω.updateAbsVals absId (A.vals.set idx v₀')).abs := by
              simp only [State.updateAbsVals, List.mem_map]
              exact ⟨B, hB, by simp [hBeq]⟩
            exact hfresh' (Or.inr ⟨B, hB'_mem, hcon⟩)

private theorem State.not_containsBorrowShrRes_of_lookup_false_update
    {Ω Ω' : State} {h : Hole} {u w : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω')
    (hu : u.containsBorrowShrRes ℓ = Bool.false)
    (huniq : ∀ absId, h.root.absId? = some absId → Ω.abs.countP (fun B => B.absId == absId) ≤ 1)
    (hno' : ¬ Ω'.containsBorrowShrRes ℓ) :
    ¬ Ω.containsBorrowShrRes ℓ := by
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  rw [h_eq] at hlook hupd
  cases hlook₀ : Ω.lookup (Hole.ofRoot h.root) with
  | none =>
    rw [State.lookup_append_none hlook₀] at hlook
    contradiction
  | some v₀ =>
    rw [State.lookup_append hlook₀] at hlook
    obtain ⟨v₀', hv₀_upd, hupd₀⟩ := State.update_append_inv hlook₀ vh hupd
    rintro (⟨id, z, hget, hcon⟩ | ⟨B, hB, hcon⟩)
    · cases hr : h.root with
      | abs absId idx =>
        rw [hr] at hupd₀
        simp only [Hole.ofRoot, State.update] at hupd₀
        cases hfind : Ω.findAbs? absId with
        | none => simp [hfind] at hupd₀
        | some A =>
          simp only [hfind] at hupd₀
          split at hupd₀ <;> try contradiction
          simp only [Option.some.injEq] at hupd₀
          subst hupd₀
          exact hno' (Or.inl ⟨id, z, hget, hcon⟩)
      | id id₀ =>
        rw [hr] at hlook₀ hupd₀
        simp only [Hole.ofRoot, State.lookup, State.update, Option.some.injEq] at hlook₀ hupd₀
        subst hupd₀
        by_cases hid : id = id₀
        · subst hid
          rw [hlook₀] at hget
          injection hget with hz; subst hz
          have hcon' := Val.containsBorrowShrRes_of_lookup_false_update hlook hv₀_upd hu hcon
          exact hno' (Or.inl ⟨id, v₀', State.set_self _ _ _, hcon'⟩)
        · exact hno' (Or.inl ⟨id, z, by rw [State.set_ne _ _ hid, hget], hcon⟩)
    · cases hr : h.root with
      | id id₀ =>
        rw [hr] at hupd₀
        simp only [Hole.ofRoot, State.update, Option.some.injEq] at hupd₀
        subst hupd₀
        exact hno' (Or.inr ⟨B, hB, hcon⟩)
      | abs absId idx =>
        have hcnt := huniq absId (by simp [hr, HoleRoot.absId?])
        rw [hr] at hlook₀ hupd₀
        simp only [Hole.ofRoot, State.lookup, State.update] at hlook₀ hupd₀
        cases hfind : Ω.findAbs? absId with
        | none => simp [hfind] at hlook₀
        | some A =>
          simp only [hfind] at hlook₀ hupd₀
          have hlt : idx < A.vals.length := (List.getElem?_eq_some_iff.mp hlook₀).1
          simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd₀
          subst hupd₀
          have ⟨hA_mem, hA_id⟩ := State.mem_abs_of_findAbs? hfind
          by_cases hBeq : B.absId == absId
          · have hBA : B = A :=
              RegionAbs.eq_of_countP_le_one hcnt hA_mem hB hA_id (eq_of_beq hBeq)
            subst hBA
            simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hcon
            obtain ⟨z, hz, hz_con⟩ := hcon
            obtain ⟨j, hj_lt, rfl⟩ := List.getElem_of_mem hz
            have hB'_mem : { B with vals := B.vals.set idx v₀' } ∈
                (Ω.updateAbsVals absId (B.vals.set idx v₀')).abs := by
              simp only [State.updateAbsVals, List.mem_map]
              exact ⟨B, hB, by simp [hBeq]⟩
            by_cases hj : j = idx
            · subst hj
              have hv₀_eq : B.vals[j] = v₀ := by
                rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hlook₀
                exact hlook₀
              rw [hv₀_eq] at hz_con
              have hcon' := Val.containsBorrowShrRes_of_lookup_false_update hlook hv₀_upd hu hz_con
              have hv₀'_mem : v₀' ∈ B.vals.set j v₀' := by
                have hget_set : (B.vals.set j v₀')[j]? = some v₀' := by
                  rw [List.getElem?_set_self hlt]
                exact List.mem_of_getElem? hget_set
              exact hno' (Or.inr ⟨_, hB'_mem, List.any_eq_true.mpr ⟨v₀', hv₀'_mem, hcon'⟩⟩)
            · have hz_mem : B.vals[j] ∈ B.vals.set idx v₀' := by
                have hget_set : (B.vals.set idx v₀')[j]? = some B.vals[j] := by
                  rw [List.getElem?_set_ne (Ne.symm hj), List.getElem?_eq_getElem hj_lt]
                exact List.mem_of_getElem? hget_set
              exact hno' (Or.inr ⟨_, hB'_mem, List.any_eq_true.mpr ⟨B.vals[j], hz_mem, hz_con⟩⟩)
          · have hB'_mem : B ∈ (Ω.updateAbsVals absId (A.vals.set idx v₀')).abs := by
              simp only [State.updateAbsVals, List.mem_map]
              exact ⟨B, hB, by simp [hBeq]⟩
            exact hno' (Or.inr ⟨B, hB'_mem, hcon⟩)

/-! ### 2. `StateRel.toSymbolic_pair_of_update_fresh` -/

private theorem State.countP_absId_eq_of_update {Ω Ω' : State} {h : Hole} {w : Val} (a : AbsId)
    (hupd : Ω.update h w = some Ω') :
    Ω'.abs.countP (fun B => B.absId == a) = Ω.abs.countP (fun B => B.absId == a) := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd; rfl
  | abs absId idx =>
    simp only [State.update] at hupd
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      simp only [Option.some.injEq] at hupd
      subst hupd
      simp only [State.updateAbsVals, List.countP_map]
      congr 1; funext B; simp only [Function.comp_apply]; split <;> rfl
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    all_goals exact ih hupd

private theorem Hole.absId?_eq_none_of_not_insideAbs {h : Hole}
    (hnotAbs : h.insideAbs = Bool.false) :
    h.root.absId? = Option.none := by
  induction h with
  | id _ => rfl
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step _ _ ih => exact ih hnotAbs

private theorem StateRel.toSymbolic_pair_of_update_fresh
    {Ω_l Ω_ref Ω'_r : State} {h : Hole} {w₀ w₁ z : Val} {σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    (hlook : Ω_l.lookup h = some (.pair w₀ w₁))
    (hw₀ : w₀.isPlainVal = Bool.true)
    (hw₁ : w₁.isPlainVal = Bool.true)
    (hty₀ : w₀.ty = τ₀)
    (hty₁ : w₁.ty = τ₁)
    (huniq : ∀ absId, h.root.absId? = some absId → Ω_l.abs.countP (fun B => B.absId == absId) ≤ 1)
    (hupd_ref : Ω_l.update h z = some Ω_ref)
    (hfresh₀ : Ω_ref.FreshSym σ₀)
    (hfresh₁ : Ω_ref.FreshSym σ₁)
    (hne : σ₀ ≠ σ₁)
    (hupd_r : Ω_l.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r) :
    StateRel Ω_l Ω'_r := by
  have huniq_in : h.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_iff_countP.mpr huniq
  obtain ⟨σ₀_t, hgt₀, hfresh_0t⟩ := Ω_l.exists_fresh_sym_gt (max σ₀ σ₁)
  obtain ⟨σ₁_t, hgt₁, hfresh_1t_l⟩ := Ω_l.exists_fresh_sym_gt σ₀_t
  have h0_lt_0t : σ₀ < σ₀_t := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hgt₀
  have h1_lt_0t : σ₁ < σ₀_t := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hgt₀
  have hne_t : σ₀_t ≠ σ₁_t := Nat.ne_of_lt hgt₁
  obtain ⟨Ω₁, hupd₁, hlook₁⟩ := State.update_lookup_self hlook (.pair (.sym σ₀_t τ₀) w₁)
  have hlook_fst : Ω_l.lookup (.step h .fst) = some w₀ := by simp [State.lookup, hlook]
  have hupd_fst : Ω_l.update (.step h .fst) (.sym σ₀_t τ₀) = some Ω₁ := by
    simp [State.update, hlook, hupd₁]
  have hsize₀ : w₀.sizeof = τ₀.sizeof := by rw [← hty₀, Val.sizeof_ty]
  have hsize₁ : w₁.sizeof = τ₁.sizeof := by rw [← hty₁, Val.sizeof_ty]
  have hstep₁ : StateRel Ω_l Ω₁ :=
    StateRel.toSymbolic hlook_fst hw₀ hfresh_0t hupd_fst hsize₀ hty₀ huniq_in
  have hfresh_1t : Ω₁.FreshSym σ₁_t :=
    State.FreshSym.of_update hfresh_1t_l hupd_fst (by simp [Val.containsSym, hne_t.symm])
  obtain ⟨Ω₂, hupd₂_from_l, hlook₂⟩ :=
    State.update_lookup_self hlook (.pair (.sym σ₀_t τ₀) (.sym σ₁_t τ₁))
  have hupd₂ : Ω₁.update h (.pair (.sym σ₀_t τ₀) (.sym σ₁_t τ₁)) = some Ω₂ :=
    (State.update_idem hupd₁ _).trans hupd₂_from_l
  have hlook_snd₁ : Ω₁.lookup (.step h .snd) = some w₁ := by simp [State.lookup, hlook₁]
  have hupd_snd₁ : Ω₁.update (.step h .snd) (.sym σ₁_t τ₁) = some Ω₂ := by
    simp [State.update, hlook₁, hupd₂]
  have hstep₂ : StateRel Ω₁ Ω₂ :=
    StateRel.toSymbolic hlook_snd₁ hw₁ hfresh_1t hupd_snd₁ hsize₁ hty₁ (huniq_in.of_update hupd₁)
  have huniq₂ : ∀ absId, h.root.absId? = some absId → Ω₂.abs.countP (fun B => B.absId == absId) ≤ 1 :=
    fun a ha => by rw [State.countP_absId_eq_of_update a hupd₂_from_l]; exact huniq a ha
  have hupd₂_ref : Ω₂.update h z = some Ω_ref :=
    (State.update_idem hupd₂_from_l z).trans hupd_ref
  have hfresh₀_Ω₂ : Ω₂.FreshSym σ₀ :=
    State.FreshSym.of_lookup_false_update hlook₂ hupd₂_ref
      (by simp [Val.containsSym, Nat.ne_of_lt h0_lt_0t, Nat.ne_of_lt (Nat.lt_trans h0_lt_0t hgt₁)])
      huniq₂ hfresh₀
  obtain ⟨Ω₃, hupd₃_from_l, hlook₃⟩ :=
    State.update_lookup_self hlook (.pair (.sym σ₀ τ₀) (.sym σ₁_t τ₁))
  have hupd₃ : Ω₂.update h (.pair (.sym σ₀ τ₀) (.sym σ₁_t τ₁)) = some Ω₃ :=
    (State.update_idem hupd₂_from_l _).trans hupd₃_from_l
  have hlook_fst₂ : Ω₂.lookup (.step h .fst) = some (.sym σ₀_t τ₀) := by simp [State.lookup, hlook₂]
  have hupd_fst₂ : Ω₂.update (.step h .fst) (.sym σ₀ τ₀) = some Ω₃ := by
    simp [State.update, hlook₂, hupd₃]
  have hstep₃ : StateRel Ω₂ Ω₃ :=
    StateRel.toSymbolic hlook_fst₂ rfl hfresh₀_Ω₂ hupd_fst₂ rfl rfl (huniq_in.of_update hupd₂_from_l)
  have huniq₃ : ∀ absId, h.root.absId? = some absId → Ω₃.abs.countP (fun B => B.absId == absId) ≤ 1 :=
    fun a ha => by rw [State.countP_absId_eq_of_update a hupd₃_from_l]; exact huniq a ha
  have hupd₃_ref : Ω₃.update h z = some Ω_ref :=
    (State.update_idem hupd₃_from_l z).trans hupd_ref
  have hfresh₁_Ω₃ : Ω₃.FreshSym σ₁ :=
    State.FreshSym.of_lookup_false_update hlook₃ hupd₃_ref
      (by simp [Val.containsSym, hne.symm, Nat.ne_of_lt (Nat.lt_trans h1_lt_0t hgt₁)])
      huniq₃ hfresh₁
  have hupd₄ : Ω₃.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r :=
    (State.update_idem hupd₃_from_l _).trans hupd_r
  have hlook_snd₃ : Ω₃.lookup (.step h .snd) = some (.sym σ₁_t τ₁) := by simp [State.lookup, hlook₃]
  have hupd_snd₃ : Ω₃.update (.step h .snd) (.sym σ₁ τ₁) = some Ω'_r := by
    simp [State.update, hlook₃, hupd₄]
  have hstep₄ : StateRel Ω₃ Ω'_r :=
    StateRel.toSymbolic hlook_snd₃ rfl hfresh₁_Ω₃ hupd_snd₃ rfl rfl (huniq_in.of_update hupd₃_from_l)
  exact StateRel.trans hstep₁ (StateRel.trans hstep₂ (StateRel.trans hstep₃ hstep₄))

/-! ### 3. Plain-Value Containment & `toSymbolic` Commutation Helpers -/

private theorem Val.containsBorrowShrRes_false_of_isPlainVal {v : Val}
    (h : v.isPlainVal = Bool.true) (ℓ : Loan) :
    v.containsBorrowShrRes ℓ = Bool.false := by
  induction v with
  | lit _ | sym _ _ => rfl
  | left v _ ih | right v _ ih => exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at h
    simp [Val.containsBorrowShrRes, ih₀ h.1, ih₁ h.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    cases h

private theorem Val.containsLoan_false_of_isPlainVal {v : Val}
    (h : v.isPlainVal = Bool.true) (ℓ : Loan) :
    v.containsLoan ℓ = Bool.false := by
  induction v with
  | lit _ | sym _ _ => rfl
  | left v _ ih | right v _ ih => exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at h
    simp [Val.containsLoan, ih₀ h.1, ih₁ h.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    cases h

private theorem Val.canEndMutBor_of_isPlainVal {v : Val}
    (h : v.isPlainVal = Bool.true) :
    v.canEndMutBor = Bool.true := by
  induction v with
  | lit _ | sym _ _ => rfl
  | left v _ ih | right v _ ih => exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at h
    simp [Val.canEndMutBor, ih₀ h.1, ih₁ h.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    cases h

private theorem Val.canEndMutBor_of_lookup_update {v u w v' : Val} {vh : ValHole}
    (hlook : v.lookup vh = some u)
    (hu : u.canEndMutBor = Bool.true)
    (hupd : v.update vh w = some v')
    (hv' : v'.canEndMutBor = Bool.true) :
    v.canEndMutBor = Bool.true := by
  induction vh generalizing u w v' with
  | here =>
    simp only [Val.lookup, Option.some.injEq] at hlook
    subst hlook; exact hu
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> simp only [Val.update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      have hv₁ : v₁.canEndMutBor = Bool.true := by
        have hp := Val.canEndMutBor_of_lookup hv' (Val.lookup_of_update hupd)
        simp only [Val.canEndMutBor, Bool.and_eq_true] at hp
        exact hp.2
      exact ih hmatch (by simp [Val.canEndMutBor, hu, hv₁]) hupd hv'
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      have hv₀ : v₀.canEndMutBor = Bool.true := by
        have hp := Val.canEndMutBor_of_lookup hv' (Val.lookup_of_update hupd)
        simp only [Val.canEndMutBor, Bool.and_eq_true] at hp
        exact hp.1
      exact ih hmatch (by simp [Val.canEndMutBor, hv₀, hu]) hupd hv'
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hu hupd hv'
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hu hupd hv'
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch (by simp [Val.canEndMutBor, hu]) hupd hv'
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact False.elim (by
        have hfalse : (Val.loanShr ℓ w).canEndMutBor = Bool.false := rfl
        have hp := Val.canEndMutBor_of_lookup hv' (Val.lookup_of_update hupd)
        rw [hfalse] at hp; contradiction)

private theorem Val.loanShr_of_update_eq_loanShr {v v'_r : Val} {vh : ValHole}
    {σ : SymId} {τ : Ty} {ℓ : Loan} {u : Val}
    (hlook : v.lookup vh = some u)
    (hupd : v.update vh (.sym σ τ) = some (.loanShr ℓ v'_r)) :
    ∃ v'_l vh', v = .loanShr ℓ v'_l ∧ vh = Hole.ValHole.prepend .loanShr vh' ∧
      v'_l.lookup vh' = some u ∧ v'_l.update vh' (.sym σ τ) = some v'_r := by
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
  · simp [Val.update] at hupd
  · rw [Val.update_prepend] at hupd
    cases δ <;> cases v <;> simp at hupd
    rename_i ℓ₀ v'_l
    rcases hupd with ⟨hw', rfl⟩
    have hlook' : v'_l.lookup vh' = some u := by
      rwa [Val.lookup_prepend] at hlook
    exact ⟨v'_l, vh', rfl, rfl, hlook', hw'⟩

private theorem Reorg.endSharedLoan_not_insideAbs_comm_toSymbolic
    {Ω_l Ω_r Ω'_r : State} {h_sym h : Hole} {v_sym : Val} {σ : SymId} {τ : Ty}
    {ℓ : Loan} {v_r : Val}
    (hlook_sym : Ω_l.lookup h_sym = some v_sym)
    (hplain_sym : v_sym.isPlainVal = Bool.true)
    (hfresh_sym : Ω_l.FreshSym σ)
    (hupd_sym : Ω_l.update h_sym (.sym σ τ) = some Ω_r)
    (hsize_sym : v_sym.sizeof = τ.sizeof)
    (hty_sym : v_sym.ty = τ)
    (huniq_sym : ∀ absId, h_sym.root.absId? = some absId → Ω_l.abs.countP (fun B => B.absId == absId) ≤ 1)
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω_r.lookup h = some (.loanShr ℓ v_r))
    (hnoBor : ¬ Ω_r.containsBorrowShrRes ℓ)
    (hupd : Ω_r.update h v_r = some Ω'_r) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have huniq_in : h_sym.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_iff_countP.mpr huniq_sym
  have hlook_sym_r : Ω_r.lookup h_sym = some (.sym σ τ) := State.lookup_of_update hupd_sym
  have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ :=
    State.not_containsBorrowShrRes_of_lookup_false_update hlook_sym hupd_sym
      (Val.containsBorrowShrRes_false_of_isPlainVal hplain_sym ℓ) huniq_sym hnoBor
  rcases Hole.trichotomy_of_lookup_isAtomic hlook_sym_r (Val.isAtomic_sym σ τ) hlook with
    ⟨vh, rfl⟩ | hdisj
  · cases hlook_l : Ω_l.lookup h with
    | none =>
      rw [State.lookup_append_none hlook_l] at hlook_sym
      contradiction
    | some w_l =>
      have hw_look : w_l.lookup vh = some v_sym := by
        rwa [State.lookup_append hlook_l] at hlook_sym
      obtain ⟨w_r, hw_upd, hupd_h_r⟩ := State.update_append_inv hlook_l vh hupd_sym
      have hw_r_eq : w_r = .loanShr ℓ v_r := by
        have hlr := State.lookup_of_update hupd_h_r
        rw [hlook] at hlr
        exact (Option.some.inj hlr).symm
      subst hw_r_eq
      obtain ⟨v_l, vh', rfl, rfl, hv_look, hv_upd⟩ :=
        Val.loanShr_of_update_eq_loanShr hw_look hw_upd
      obtain ⟨Ω'_l, hupd_l, hlook'_l⟩ := State.update_lookup_self hlook_l v_l
      have hlook_vl : Ω_l.lookup (.step h .loanShr) = some v_l := by simp [State.lookup, hlook_l]
      have hfresh'_l : Ω'_l.FreshSym σ :=
        State.FreshSym.of_update hfresh_sym hupd_l
          (hfresh_sym.containsSym_false_of_lookup hlook_vl)
      have hlook'_vh : Ω'_l.lookup (h.append vh') = some v_sym := by
        rw [State.lookup_append hlook'_l]
        exact hv_look
      have hupd'_vh : Ω'_l.update (h.append vh') (.sym σ τ) = some Ω'_r := by
        rw [State.update_append hlook'_l vh' hv_upd]
        exact (State.update_idem hupd_l v_r).trans ((State.update_idem hupd_h_r v_r).symm.trans hupd)
      exact ⟨Ω'_l,
        .endSharedLoan hlook_l hnoBor_l hupd_l
          (fun hc => by rw [hnotAbs] at hc; cases hc)
          (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs),
        StateRel.toSymbolic hlook'_vh hplain_sym hfresh'_l hupd'_vh hsize_sym hty_sym
          (Hole.uniqueAbsIn_of_insideAbs_false (by rw [Hole.insideAbs_append]; exact hnotAbs))⟩
  · have hlook_l : Ω_l.lookup h = some (.loanShr ℓ v_r) := by
      rwa [State.lookup_of_update_disjoint hdisj hupd_sym] at hlook
    obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l v_r
    obtain ⟨Ω_end, hcomm₁, hcomm₂⟩ := State.update_comm_of_disjoint hdisj hupd_sym hupd_l
    rw [hupd] at hcomm₁
    injection hcomm₁ with hEq; subst hEq
    have hlook'_sym : Ω'_l.lookup h_sym = some v_sym := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd_l, hlook_sym]
    have hlook_vr : Ω_l.lookup (.step h .loanShr) = some v_r := by simp [State.lookup, hlook_l]
    have hfresh'_l : Ω'_l.FreshSym σ :=
      State.FreshSym.of_update hfresh_sym hupd_l
        (hfresh_sym.containsSym_false_of_lookup hlook_vr)
    exact ⟨Ω'_l,
      .endSharedLoan hlook_l hnoBor_l hupd_l
        (fun hc => by rw [hnotAbs] at hc; cases hc)
        (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs),
      StateRel.toSymbolic hlook'_sym hplain_sym hfresh'_l hcomm₂ hsize_sym hty_sym
        (huniq_in.of_update hupd_l)⟩

private theorem Reorg.endSharedReservedBorrow_comm_toSymbolic
    {Ω_l Ω_r Ω'_r : State} {h_sym h h_loan : Hole} {v_sym v v'_r : Val}
    {σ : SymId} {τ : Ty} {ℓ : Loan}
    (hlook_sym : Ω_l.lookup h_sym = some v_sym)
    (hplain_sym : v_sym.isPlainVal = Bool.true)
    (hfresh_sym : Ω_l.FreshSym σ)
    (hupd_sym : Ω_l.update h_sym (.sym σ τ) = some Ω_r)
    (hsize_sym : v_sym.sizeof = τ.sizeof)
    (hty_sym : v_sym.ty = τ)
    (huniq_sym : h_sym.UniqueAbsIn Ω_l)
    (hlook : Ω_r.lookup h = some v)
    (hv : v = .borrowShr ℓ ∨ v = .borrowRes ℓ)
    (hnotInBor : h.insideBorrowedValue = Bool.false)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hloan : Ω_r.lookup h_loan = some (.loanShr ℓ v'_r))
    (hupd : Ω_r.update h .bot = some Ω'_r) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hlook_sym_r : Ω_r.lookup h_sym = some (.sym σ τ) := State.lookup_of_update hupd_sym
  have hdisj_h : h_sym.Disjoint h := by
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_sym_r (Val.isAtomic_sym σ τ) hlook with
      ⟨vh, rfl⟩ | hdisj
    · exfalso
      have hatom_v : v.IsAtomic := by
        rcases hv with rfl | rfl
        · exact Val.isAtomic_borrowShr ℓ
        · exact Val.isAtomic_borrowRes ℓ
      rw [State.lookup_append hlook vh] at hlook_sym_r
      obtain ⟨rfl, heq⟩ := Val.lookup_eq_of_isAtomic hatom_v hlook_sym_r
      rcases hv with rfl | rfl <;> cases heq
    · exact hdisj
  have hex_loan_l : ∃ v'_l, Ω_l.lookup h_loan = some (.loanShr ℓ v'_l) := by
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_sym_r (Val.isAtomic_sym σ τ) hloan with
      ⟨vh, rfl⟩ | hdisj_loan
    · cases hlook_loan_l : Ω_l.lookup h_loan with
      | none =>
        rw [State.lookup_append_none hlook_loan_l] at hlook_sym
        contradiction
      | some w_l =>
        have hw_look : w_l.lookup vh = some v_sym := by
          rwa [State.lookup_append hlook_loan_l] at hlook_sym
        obtain ⟨w_r, hw_upd, hupd_loan_r⟩ := State.update_append_inv hlook_loan_l vh hupd_sym
        have hw_r_eq : w_r = .loanShr ℓ v'_r := by
          have hlr := State.lookup_of_update hupd_loan_r
          rw [hloan] at hlr
          exact (Option.some.inj hlr).symm
        subst hw_r_eq
        obtain ⟨v'_l, _, rfl, _, _, _⟩ := Val.loanShr_of_update_eq_loanShr hw_look hw_upd
        exact ⟨v'_l, rfl⟩
    · exact ⟨v'_r, by rwa [State.lookup_of_update_disjoint hdisj_loan hupd_sym] at hloan⟩
  obtain ⟨v'_l, hloan_l⟩ := hex_loan_l
  have hlook_l : Ω_l.lookup h = some v := by
    rwa [State.lookup_of_update_disjoint hdisj_h hupd_sym] at hlook
  obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l .bot
  obtain ⟨Ω_end, hcomm₁, hcomm₂⟩ := State.update_comm_of_disjoint hdisj_h hupd_sym hupd_l
  rw [hupd] at hcomm₁
  injection hcomm₁ with hEq; subst hEq
  have hlook'_sym : Ω'_l.lookup h_sym = some v_sym := by
    rw [State.lookup_of_update_disjoint hdisj_h.symm hupd_l, hlook_sym]
  have hfresh'_l : Ω'_l.FreshSym σ :=
    State.FreshSym.of_update hfresh_sym hupd_l rfl
  exact ⟨Ω'_l, .endSharedReservedBorrow hlook_l hv hnotInBor hnotInAbs hloan_l hupd_l,
    StateRel.toSymbolic hlook'_sym hplain_sym hfresh'_l hcomm₂ hsize_sym hty_sym
      (huniq_sym.of_update hupd_l)⟩

private theorem Reorg.activateReserved_comm_toSymbolic
    {Ω_l Ω_r Ω₁_r Ω₂_r Ω₃_r Ω'_r : State} {h_sym h_loan h_borrow : Hole}
    {v_sym v_r : Val} {σ : SymId} {τ_sym τ : Ty} {ℓ : Loan}
    (hlook_sym : Ω_l.lookup h_sym = some v_sym)
    (hplain_sym : v_sym.isPlainVal = Bool.true)
    (hfresh_sym : Ω_l.FreshSym σ)
    (hupd_sym : Ω_l.update h_sym (.sym σ τ_sym) = some Ω_r)
    (hsize_sym : v_sym.sizeof = τ_sym.sizeof)
    (hty_sym : v_sym.ty = τ_sym)
    (huniq_sym : ∀ absId, h_sym.root.absId? = some absId → Ω_l.abs.countP (fun B => B.absId == absId) ≤ 1)
    (hloan : Ω_r.lookup h_loan = some (.loanShr ℓ v_r))
    (hbor : Ω_r.lookup h_borrow = some (.borrowRes ℓ))
    (hloanNotAbs : h_loan.insideAbs = Bool.false)
    (hborNotAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v_r.canEndMutBor = Bool.true)
    (hnotInShr : h_loan.insideSharedValue = Bool.false)
    (hclear₁ : Ω_r.update h_borrow .bot = some Ω₁_r)
    (hclear₂ : Ω₁_r.update h_loan v_r = some Ω₂_r)
    (hnoLoan : Ω₂_r.FreshLoan ℓ)
    (hupd₁ : Ω_r.update h_borrow (.borrowMut ℓ v_r) = some Ω₃_r)
    (hupd₂ : Ω₃_r.update h_loan (.loanMut ℓ τ) = some Ω'_r)
    (hsize : v_r.sizeof = τ.sizeof) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have huniq_in : h_sym.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_iff_countP.mpr huniq_sym
  have hlook_sym_r : Ω_r.lookup h_sym = some (.sym σ τ_sym) := State.lookup_of_update hupd_sym
  have hdisj_bor : h_sym.Disjoint h_borrow := by
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_sym_r (Val.isAtomic_sym σ τ_sym) hbor with
      ⟨vh, rfl⟩ | hdisj
    · exfalso
      rw [State.lookup_append hbor vh] at hlook_sym_r
      obtain ⟨rfl, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowRes ℓ) hlook_sym_r
      cases heq
    · exact hdisj
  have hdisj_bor_loan : h_borrow.Disjoint h_loan := by
    rcases Hole.trichotomy_of_lookup_isAtomic hbor (Val.isAtomic_borrowRes ℓ) hloan with
      ⟨vh, rfl⟩ | hdisj
    · exfalso
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp [Hole.append] at hbor; rw [hbor] at hloan; cases hloan
      · have hbr := hbor
        rw [State.lookup_append hloan, Val.lookup_prepend] at hbr
        cases δ <;> try (simp [Val.lookup] at hbr)
        have hv_look : v_r.lookup vh' = some (.borrowRes ℓ) := by simpa [Val.lookup] using hbr
        have hc := Val.canEndMutBor_of_lookup hvalid hv_look
        simp [Val.canEndMutBor] at hc
    · exact hdisj
  have hbor_l : Ω_l.lookup h_borrow = some (.borrowRes ℓ) := by
    rwa [State.lookup_of_update_disjoint hdisj_bor hupd_sym] at hbor
  rcases Hole.trichotomy_of_lookup_isAtomic hlook_sym_r (Val.isAtomic_sym σ τ_sym) hloan with
    ⟨vh, rfl⟩ | hdisj_loan
  · -- `h_sym` is inside `h_loan` (`h_sym = h_loan.append vh`).
    cases hloan_l_opt : Ω_l.lookup h_loan with
    | none =>
      rw [State.lookup_append_none hloan_l_opt] at hlook_sym
      contradiction
    | some w_l =>
      have hw_look : w_l.lookup vh = some v_sym := by
        rwa [State.lookup_append hloan_l_opt] at hlook_sym
      obtain ⟨w_r, hw_upd, hupd_loan_r⟩ := State.update_append_inv hloan_l_opt vh hupd_sym
      have hw_r_eq : w_r = .loanShr ℓ v_r := by
        have hlr := State.lookup_of_update hupd_loan_r
        rw [hloan] at hlr
        exact (Option.some.inj hlr).symm
      subst hw_r_eq
      obtain ⟨v_l, vh', rfl, rfl, hv_look, hv_upd⟩ :=
        Val.loanShr_of_update_eq_loanShr hw_look hw_upd
      have hvalid_l : v_l.canEndMutBor = Bool.true :=
        Val.canEndMutBor_of_lookup_update hv_look
          (Val.canEndMutBor_of_isPlainVal hplain_sym) hv_upd hvalid
      have hsize_l : v_l.sizeof = τ.sizeof := by
        have heq := Val.update_sizeof_eq hv_look hv_upd (by simpa [Val.sizeof] using hsize_sym.symm)
        omega
      obtain ⟨Ω₁_l, hclear₁_l, _⟩ := State.update_lookup_self hbor_l .bot
      have hloan_1l : Ω₁_l.lookup h_loan = some (.loanShr ℓ v_l) := by
        rw [State.lookup_of_update_disjoint hdisj_bor_loan hclear₁_l, hloan_l_opt]
      obtain ⟨Ω₂_l, hclear₂_l, hlook_2l⟩ := State.update_lookup_self hloan_1l v_l
      obtain ⟨Ω₁_mid, hcomm_c1, hcomm_c2⟩ :=
        State.update_comm_of_disjoint hdisj_bor_loan hclear₁_l hupd_loan_r
      rw [hclear₁] at hcomm_c2
      injection hcomm_c2 with hEq1; subst hEq1
      have hupd_2_to_r : Ω₂_l.update (h_loan.append vh') (.sym σ τ_sym) = some Ω₂_r := by
        rw [State.update_append hlook_2l vh' hv_upd]
        exact (State.update_idem hclear₂_l v_r).trans
          ((State.update_idem hcomm_c1 v_r).symm.trans hclear₂)
      have hlook_2_vh : Ω₂_l.lookup (h_loan.append vh') = some v_sym := by
        rw [State.lookup_append hlook_2l]; exact hv_look
      have hnotAbs_2_vh : (h_loan.append vh').insideAbs = Bool.false := by
        rw [Hole.insideAbs_append]; exact hloanNotAbs
      have hnoLoan_l : Ω₂_l.FreshLoan ℓ :=
        State.FreshLoan.of_lookup_false_update hlook_2_vh hupd_2_to_r
          (Val.containsLoan_false_of_isPlainVal hplain_sym ℓ)
          (fun _ hc => by rw [Hole.absId?_eq_none_of_not_insideAbs hnotAbs_2_vh] at hc; cases hc) hnoLoan
      obtain ⟨Ω₃_l, hupd₁_l, hlook_3l_bor⟩ := State.update_lookup_self hbor_l (.borrowMut ℓ v_l)
      have hloan_3l : Ω₃_l.lookup h_loan = some (.loanShr ℓ v_l) := by
        rw [State.lookup_of_update_disjoint hdisj_bor_loan hupd₁_l, hloan_l_opt]
      obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_3l (.loanMut ℓ τ)
      have hlook_final_bor : Ω'_l.lookup h_borrow = some (.borrowMut ℓ v_l) := by
        rw [State.lookup_of_update_disjoint hdisj_bor_loan.symm hupd₂_l, hlook_3l_bor]
      have hlook_final_vh : Ω'_l.lookup ((Hole.step h_borrow .borrowMut).append vh') = some v_sym := by
        have hstep_bor : Ω'_l.lookup (.step h_borrow .borrowMut) = some v_l := by
          simp [State.lookup, hlook_final_bor]
        rw [State.lookup_append hstep_bor]; exact hv_look
      have hupd_final_vh : Ω'_l.update ((Hole.step h_borrow .borrowMut).append vh') (.sym σ τ_sym) =
          some Ω'_r := by
        have hbor_upd : (Val.borrowMut ℓ v_l).update (Hole.ValHole.prepend .borrowMut vh') (.sym σ τ_sym) =
            some (.borrowMut ℓ v_r) := by
          rw [Val.update_prepend]; simp [hv_upd]
        rw [← Hole.append_prepend, State.update_append hlook_final_bor _ hbor_upd]
        obtain ⟨Ω_vr, h_vr, _⟩ := State.update_lookup_self hbor_l (.borrowMut ℓ v_r)
        obtain ⟨Ω₃_mid, hc₁, hc₂⟩ :=
          State.update_comm_of_disjoint hdisj_bor_loan.symm hupd_loan_r h_vr
        rw [hupd₁] at hc₁
        injection hc₁ with hEq3; subst hEq3
        have h_vr_loan : Ω_vr.update h_loan (.loanMut ℓ τ) = some Ω'_r :=
          (State.update_idem hc₂ (.loanMut ℓ τ)).symm.trans hupd₂
        have h3l_bor : Ω₃_l.update h_borrow (.borrowMut ℓ v_r) = some Ω_vr :=
          (State.update_idem hupd₁_l (.borrowMut ℓ v_r)).trans h_vr
        obtain ⟨Ω_end, hd₁, hd₂⟩ :=
          State.update_comm_of_disjoint hdisj_bor_loan.symm hupd₂_l h3l_bor
        rw [h_vr_loan] at hd₂
        injection hd₂ with hEq4; subst hEq4
        exact hd₁
      have hlook_vl : Ω_l.lookup (.step h_loan .loanShr) = some v_l := by
        simp [State.lookup, hloan_l_opt]
      have hfresh_3l : Ω₃_l.FreshSym σ := by
        have hnosym_vl : v_l.containsSym σ = Bool.false :=
          hfresh_sym.containsSym_false_of_lookup hlook_vl
        exact State.FreshSym.of_update hfresh_sym hupd₁_l (by simp [Val.containsSym, hnosym_vl])
      have hfresh'_l : Ω'_l.FreshSym σ :=
        State.FreshSym.of_update hfresh_3l hupd₂_l rfl
      exact ⟨Ω'_l,
        .activateReserved hloan_l_opt hbor_l hloanNotAbs hborNotAbs hvalid_l hnotInShr
          hclear₁_l hclear₂_l hnoLoan_l hupd₁_l hupd₂_l hsize_l,
        StateRel.toSymbolic hlook_final_vh hplain_sym hfresh'_l hupd_final_vh hsize_sym hty_sym
          (Hole.uniqueAbsIn_of_insideAbs_false (by rw [Hole.insideAbs_append]; exact hborNotAbs))⟩
  · -- `h_sym` is disjoint from BOTH `h_borrow` and `h_loan`.
    have hloan_l : Ω_l.lookup h_loan = some (.loanShr ℓ v_r) := by
      rwa [State.lookup_of_update_disjoint hdisj_loan hupd_sym] at hloan
    obtain ⟨Ω₁_l, hclear₁_l, _⟩ := State.update_lookup_self hbor_l .bot
    have hloan_1l : Ω₁_l.lookup h_loan = some (.loanShr ℓ v_r) := by
      rw [State.lookup_of_update_disjoint hdisj_bor_loan hclear₁_l, hloan_l]
    obtain ⟨Ω₂_l, hclear₂_l, _⟩ := State.update_lookup_self hloan_1l v_r
    obtain ⟨Ω₁_mid, hc₁, hc₂⟩ :=
      State.update_comm_of_disjoint hdisj_bor hupd_sym hclear₁_l
    rw [hclear₁] at hc₁; injection hc₁ with hEq1; subst hEq1
    obtain ⟨Ω₂_mid, hd₁, hd₂⟩ :=
      State.update_comm_of_disjoint hdisj_loan hc₂ hclear₂_l
    rw [hclear₂] at hd₁; injection hd₁ with hEq2; subst hEq2
    have hlook_2_sym : Ω₂_l.lookup h_sym = some v_sym := by
      rw [State.lookup_of_update_disjoint hdisj_loan.symm hclear₂_l,
          State.lookup_of_update_disjoint hdisj_bor.symm hclear₁_l, hlook_sym]
    have huniq_2 : ∀ absId, h_sym.root.absId? = some absId → Ω₂_l.abs.countP (fun B => B.absId == absId) ≤ 1 :=
      fun a ha => by
        rw [State.countP_absId_eq_of_update a hclear₂_l, State.countP_absId_eq_of_update a hclear₁_l]
        exact huniq_sym a ha
    have hnoLoan_l : Ω₂_l.FreshLoan ℓ :=
      State.FreshLoan.of_lookup_false_update hlook_2_sym hd₂
        (Val.containsLoan_false_of_isPlainVal hplain_sym ℓ) huniq_2 hnoLoan
    obtain ⟨Ω₃_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l (.borrowMut ℓ v_r)
    have hloan_3l : Ω₃_l.lookup h_loan = some (.loanShr ℓ v_r) := by
      rw [State.lookup_of_update_disjoint hdisj_bor_loan hupd₁_l, hloan_l]
    obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_3l (.loanMut ℓ τ)
    obtain ⟨Ω₃_mid, he₁, he₂⟩ :=
      State.update_comm_of_disjoint hdisj_bor hupd_sym hupd₁_l
    rw [hupd₁] at he₁; injection he₁ with hEq3; subst hEq3
    obtain ⟨Ω'_mid, hf₁, hf₂⟩ :=
      State.update_comm_of_disjoint hdisj_loan he₂ hupd₂_l
    rw [hupd₂] at hf₁; injection hf₁ with hEq4; subst hEq4
    have hlook'_sym : Ω'_l.lookup h_sym = some v_sym := by
      rw [State.lookup_of_update_disjoint hdisj_loan.symm hupd₂_l,
          State.lookup_of_update_disjoint hdisj_bor.symm hupd₁_l, hlook_sym]
    have hlook_vr : Ω_l.lookup (.step h_loan .loanShr) = some v_r := by
      simp [State.lookup, hloan_l]
    have hfresh_3l : Ω₃_l.FreshSym σ := by
      have hnosym_vr : v_r.containsSym σ = Bool.false :=
        hfresh_sym.containsSym_false_of_lookup hlook_vr
      exact State.FreshSym.of_update hfresh_sym hupd₁_l (by simp [Val.containsSym, hnosym_vr])
    have hfresh'_l : Ω'_l.FreshSym σ :=
      State.FreshSym.of_update hfresh_3l hupd₂_l rfl
    exact ⟨Ω'_l,
      .activateReserved hloan_l hbor_l hloanNotAbs hborNotAbs hvalid hnotInShr
        hclear₁_l hclear₂_l hnoLoan_l hupd₁_l hupd₂_l hsize,
      StateRel.toSymbolic hlook'_sym hplain_sym hfresh'_l hf₂ hsize_sym hty_sym
        ((huniq_in.of_update hupd₁_l).of_update hupd₂_l)⟩

/-! ### 4. `Reorg.expandPair` Commutation Helpers -/

private theorem Reorg.expandPair_comm_toSymbolic
    {Ω_l Ω_r Ω'_r : State} {h_sym h : Hole} {v_sym : Val}
    {σ_s σ σ₀ σ₁ : SymId} {τ_s τ₀ τ₁ : Ty}
    (hlook_sym : Ω_l.lookup h_sym = some v_sym)
    (hplain_sym : v_sym.isPlainVal = Bool.true)
    (hfresh_sym : Ω_l.FreshSym σ_s)
    (hupd_sym : Ω_l.update h_sym (.sym σ_s τ_s) = some Ω_r)
    (hsize_sym : v_sym.sizeof = τ_s.sizeof)
    (hty_sym : v_sym.ty = τ_s)
    (huniq_sym : ∀ absId, h_sym.root.absId? = some absId → Ω_l.abs.countP (fun B => B.absId == absId) ≤ 1)
    (huniq_h : ∀ absId, h.root.absId? = some absId → Ω_l.abs.countP (fun B => B.absId == absId) ≤ 1)
    (hlook : Ω_r.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hfresh₀ : Ω_r.FreshSym σ₀)
    (hfresh₁ : Ω_r.FreshSym σ₁)
    (hne : σ₀ ≠ σ₁)
    (hupd : Ω_r.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have huniq_sym_in : h_sym.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_iff_countP.mpr huniq_sym
  have huniq_h_in : h.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_iff_countP.mpr huniq_h
  have hlook_sym_r : Ω_r.lookup h_sym = some (.sym σ_s τ_s) := State.lookup_of_update hupd_sym
  rcases Hole.trichotomy_of_lookup_isAtomic hlook_sym_r (Val.isAtomic_sym σ_s τ_s) hlook with
    ⟨vh, rfl⟩ | hdisj
  · rw [State.lookup_append hlook vh] at hlook_sym_r
    obtain ⟨rfl, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_sym σ (.pair τ₀ τ₁)) hlook_sym_r
    simp only [Hole.append] at hlook_sym hupd_sym huniq_sym
    cases heq
    have hupd_l_r : Ω_l.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r :=
      (State.update_idem hupd_sym _).symm.trans hupd
    cases v_sym with
    | pair w₀ w₁ =>
      simp only [Val.isPlainVal, Bool.and_eq_true] at hplain_sym
      simp only [Val.ty, Ty.pair.injEq] at hty_sym
      exact ⟨Ω_l, .none Ω_l,
        StateRel.toSymbolic_pair_of_update_fresh hlook_sym hplain_sym.1 hplain_sym.2
          hty_sym.1 hty_sym.2 huniq_h hupd_sym hfresh₀ hfresh₁ hne hupd_l_r⟩
    | sym σ_l τ_l =>
      simp only [Val.ty] at hty_sym
      subst hty_sym
      obtain ⟨σ₀', hgt₀', hfresh₀'⟩ := Ω_l.exists_fresh_sym_gt 0
      obtain ⟨σ₁', hgt₁', hfresh₁'⟩ := Ω_l.exists_fresh_sym_gt σ₀'
      have hne' : σ₀' ≠ σ₁' := Nat.ne_of_lt hgt₁'
      obtain ⟨Ω'_l, hupd_exp, hlook_exp⟩ :=
        State.update_lookup_self hlook_sym (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁))
      have huniq_exp : ∀ absId, h.root.absId? = some absId → Ω'_l.abs.countP (fun B => B.absId == absId) ≤ 1 :=
        fun a ha => by rw [State.countP_absId_eq_of_update a hupd_exp]; exact huniq_h a ha
      have hupd_exp_ref : Ω'_l.update h (.sym σ_s (.pair τ₀ τ₁)) = some Ω_r :=
        (State.update_idem hupd_exp _).trans hupd_sym
      have hupd_exp_r : Ω'_l.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r :=
        (State.update_idem hupd_exp _).trans hupd_l_r
      exact ⟨Ω'_l, .expandPair (Or.inl rfl) hlook_sym hfresh₀' hfresh₁' hne' hupd_exp huniq_h_in,
        StateRel.toSymbolic_pair_of_update_fresh hlook_exp rfl rfl rfl rfl
          huniq_exp hupd_exp_ref hfresh₀ hfresh₁ hne hupd_exp_r⟩
    | lit l => cases l <;> cases hty_sym
    | left _ _ | right _ _ => cases hty_sym
    | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | ignored _ =>
      cases hplain_sym
  · -- `h_sym.Disjoint h`:
    have hlook_l : Ω_l.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
      rwa [State.lookup_of_update_disjoint hdisj hupd_sym] at hlook
    obtain ⟨σ₀', hgt₀', hfresh₀'⟩ := Ω_l.exists_fresh_sym_gt σ_s
    obtain ⟨σ₁', hgt₁', hfresh₁'⟩ := Ω_l.exists_fresh_sym_gt σ₀'
    have hne' : σ₀' ≠ σ₁' := Nat.ne_of_lt hgt₁'
    have hne_s0 : σ_s ≠ σ₀' := Nat.ne_of_lt hgt₀'
    have hne_s1 : σ_s ≠ σ₁' := Nat.ne_of_lt (Nat.lt_trans hgt₀' hgt₁')
    obtain ⟨Ω'_l, hupd_exp, _⟩ :=
      State.update_lookup_self hlook_l (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁))
    obtain ⟨Ω_mid, hc₁, hc₂⟩ :=
      State.update_comm_of_disjoint hdisj hupd_sym hupd_exp
    have hlook'_sym : Ω'_l.lookup h_sym = some v_sym := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd_exp, hlook_sym]
    have hfresh_s_exp : Ω'_l.FreshSym σ_s :=
      State.FreshSym.of_update hfresh_sym hupd_exp
        (by simp [Val.containsSym, hne_s0, hne_s1])
    have hstep_sym : StateRel Ω'_l Ω_mid :=
      StateRel.toSymbolic hlook'_sym hplain_sym hfresh_s_exp hc₂ hsize_sym hty_sym
        (huniq_sym_in.of_update hupd_exp)
    have hlook_mid : Ω_mid.lookup h = some (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁)) :=
      State.lookup_of_update hc₁
    have huniq_mid : ∀ absId, h.root.absId? = some absId → Ω_mid.abs.countP (fun B => B.absId == absId) ≤ 1 :=
      fun a ha => by
        rw [State.countP_absId_eq_of_update a hc₁, State.countP_absId_eq_of_update a hupd_sym]
        exact huniq_h a ha
    obtain ⟨Ω_ref, hupd_r_self, _⟩ :=
      State.update_lookup_self hlook (.sym σ (.pair τ₀ τ₁))
    have hfresh₀_ref : Ω_ref.FreshSym σ₀ :=
      State.FreshSym.of_update hfresh₀ hupd_r_self (hfresh₀.containsSym_false_of_lookup hlook)
    have hfresh₁_ref : Ω_ref.FreshSym σ₁ :=
      State.FreshSym.of_update hfresh₁ hupd_r_self (hfresh₁.containsSym_false_of_lookup hlook)
    have hupd_mid_ref : Ω_mid.update h (.sym σ (.pair τ₀ τ₁)) = some Ω_ref :=
      (State.update_idem hc₁ _).trans hupd_r_self
    have hupd_mid_r : Ω_mid.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r :=
      (State.update_idem hc₁ _).trans hupd
    exact ⟨Ω'_l, .expandPair (Or.inl rfl) hlook_l hfresh₀' hfresh₁' hne' hupd_exp huniq_h_in,
      StateRel.trans hstep_sym
        (StateRel.toSymbolic_pair_of_update_fresh hlook_mid rfl rfl rfl rfl
          huniq_mid hupd_mid_ref hfresh₀_ref hfresh₁_ref hne hupd_mid_r)⟩

private theorem State.root_ne_unnamed_of_lookup_containsSym {Ω : State} {u : Unnamed} {v_anon : Val}
    (hclear : v_anon.isAnonClearable = Bool.true)
    {h : Hole} {w : Val} (σ : SymId)
    (hlook : (Ω.set (.unnamed u) v_anon).lookup h = some w)
    (hcon : w.containsSym σ = Bool.true) :
    h.root ≠ .id (.unnamed u) := by
  intro hroot
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  rw [hroot, Hole.ofRoot] at h_eq
  have hlook_u : (Ω.set (.unnamed u) v_anon).lookup (.id (.unnamed u)) = some v_anon :=
    State.set_self Ω (.unnamed u) v_anon
  rw [h_eq, State.lookup_append hlook_u vh] at hlook
  have hcon_anon := Val.containsSym_of_lookup hlook hcon
  rw [Val.containsSym_false_of_isAnonClearable hclear σ] at hcon_anon
  contradiction

private theorem Reorg.expandPair_comm_anonValue
    {Ω_l Ω'_r : State} {u : Unnamed} {v_anon : Val}
    {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    (hfreshAnon : Ω_l (.unnamed u) = Option.none)
    (hclear : v_anon.isAnonClearable = Bool.true)
    (hlook : (Ω_l.set (.unnamed u) v_anon).lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hfresh₀ : (Ω_l.set (.unnamed u) v_anon).FreshSym σ₀)
    (hfresh₁ : (Ω_l.set (.unnamed u) v_anon).FreshSym σ₁)
    (hne : σ₀ ≠ σ₁)
    (hupd : (Ω_l.set (.unnamed u) v_anon).update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r)
    (huniq : h.UniqueAbsIn (Ω_l.set (.unnamed u) v_anon)) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hne_root : h.root ≠ .id (.unnamed u) :=
    State.root_ne_unnamed_of_lookup_containsSym hclear σ hlook (by simp [Val.containsSym])
  have hlook_l : Ω_l.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
    rwa [State.lookup_set_ne_root Ω_l v_anon hne_root] at hlook
  have huniq_l : h.UniqueAbsIn Ω_l := (Hole.uniqueAbsIn_set h Ω_l (.unnamed u) v_anon).mp huniq
  have hfresh₀_l : Ω_l.FreshSym σ₀ := by
    rintro (⟨id', w, hget, hcon⟩ | hA)
    · by_cases hid : id' = .unnamed u
      · subst hid; rw [hfreshAnon] at hget; contradiction
      · exact hfresh₀ (Or.inl ⟨id', w, by rw [State.set_ne Ω_l _ hid, hget], hcon⟩)
    · exact hfresh₀ (Or.inr hA)
  have hfresh₁_l : Ω_l.FreshSym σ₁ := by
    rintro (⟨id', w, hget, hcon⟩ | hA)
    · by_cases hid : id' = .unnamed u
      · subst hid; rw [hfreshAnon] at hget; contradiction
      · exact hfresh₁ (Or.inl ⟨id', w, by rw [State.set_ne Ω_l _ hid, hget], hcon⟩)
    · exact hfresh₁ (Or.inr hA)
  rw [State.update_set_ne_root Ω_l v_anon _ hne_root] at hupd
  cases hupd_l : Ω_l.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) with
  | none => simp [hupd_l] at hupd
  | some Ω'_l =>
    simp only [hupd_l, Option.map_some, Option.some.injEq] at hupd
    subst hupd
    have hfreshAnon' : Ω'_l (.unnamed u) = Option.none := by
      rw [State.update_apply_ne_root hupd_l hne_root, hfreshAnon]
    exact ⟨Ω'_l, .expandPair (Or.inl rfl) hlook_l hfresh₀_l hfresh₁_l hne hupd_l huniq_l,
      StateRel.anonValue hfreshAnon' hclear⟩

private theorem Reorg.expandPair_comm_abs_only
    {Ω_l Ω_r Ω'_r : State} {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω_r.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hfresh₀ : Ω_r.FreshSym σ₀)
    (hfresh₁ : Ω_r.FreshSym σ₁)
    (hne : σ₀ ≠ σ₁)
    (hupd : Ω_r.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r)
    (henv : Ω_r.env = Ω_l.env)
    (hstep : ∀ x : State, StateRel { x with abs := Ω_l.abs } { x with abs := Ω_r.abs }) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hlook_l : Ω_l.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
    rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hnotAbs, hlook]
  obtain ⟨σ₀', hgt₀', hfresh₀'⟩ := Ω_l.exists_fresh_sym_gt 0
  obtain ⟨σ₁', hgt₁', hfresh₁'⟩ := Ω_l.exists_fresh_sym_gt σ₀'
  have hne' : σ₀' ≠ σ₁' := Nat.ne_of_lt hgt₁'
  obtain ⟨Ω'_l, hupd_l, _⟩ :=
    State.update_lookup_self hlook_l (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁))
  obtain ⟨hupd_mid, habs'_l⟩ :=
    State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_l) (Ω₂ := Ω_r) henv.symm hnotAbs hupd_l
  let Ω_mid : State := { Ω'_l with abs := Ω_r.abs }
  have hstep_abs : StateRel Ω'_l Ω_mid := by
    have hs := hstep Ω'_l
    rwa [State.with_abs_eq_self habs'_l.symm] at hs
  obtain ⟨Ω_ref, hupd_r_self, _⟩ :=
    State.update_lookup_self hlook (.sym σ (.pair τ₀ τ₁))
  have hfresh₀_ref : Ω_ref.FreshSym σ₀ :=
    State.FreshSym.of_update hfresh₀ hupd_r_self (hfresh₀.containsSym_false_of_lookup hlook)
  have hfresh₁_ref : Ω_ref.FreshSym σ₁ :=
    State.FreshSym.of_update hfresh₁ hupd_r_self (hfresh₁.containsSym_false_of_lookup hlook)
  have hlook_mid : Ω_mid.lookup h = some (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁)) :=
    State.lookup_of_update hupd_mid
  have hupd_mid_ref : Ω_mid.update h (.sym σ (.pair τ₀ τ₁)) = some Ω_ref :=
    (State.update_idem hupd_mid _).trans hupd_r_self
  have hupd_mid_r : Ω_mid.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r :=
    (State.update_idem hupd_mid _).trans hupd
  exact ⟨Ω'_l,
    .expandPair (Or.inl rfl) hlook_l hfresh₀' hfresh₁' hne' hupd_l
      (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs),
    StateRel.trans hstep_abs
      (StateRel.toSymbolic_pair_of_update_fresh hlook_mid rfl rfl rfl rfl
        (fun _ hc => by rw [Hole.absId?_eq_none_of_not_insideAbs hnotAbs] at hc; cases hc)
        hupd_mid_ref hfresh₀_ref hfresh₁_ref hne hupd_mid_r)⟩

private theorem Val.isPlainVal_of_lookup_update {v u w v' : Val} {vh : ValHole}
    (hlook : v.lookup vh = some u)
    (hu : u.isPlainVal = Bool.true)
    (hupd : v.update vh w = some v')
    (hv' : v'.isPlainVal = Bool.true) :
    v.isPlainVal = Bool.true := by
  induction vh generalizing u w v' with
  | here =>
    simp only [Val.lookup, Option.some.injEq] at hlook
    subst hlook; exact hu
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> simp only [Val.update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      have hv₁ : v₁.isPlainVal = Bool.true := by
        have hp := Val.isPlainVal_of_lookup hv' (Val.lookup_of_update hupd)
        simp only [Val.isPlainVal, Bool.and_eq_true] at hp
        exact hp.2
      exact ih hmatch (by simp [Val.isPlainVal, hu, hv₁]) hupd hv'
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      have hv₀ : v₀.isPlainVal = Bool.true := by
        have hp := Val.isPlainVal_of_lookup hv' (Val.lookup_of_update hupd)
        simp only [Val.isPlainVal, Bool.and_eq_true] at hp
        exact hp.1
      exact ih hmatch (by simp [Val.isPlainVal, hv₀, hu]) hupd hv'
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hu hupd hv'
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hu hupd hv'
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact False.elim (by
        have hfalse : (Val.borrowMut ℓ w).isPlainVal = Bool.false := rfl
        have hp := Val.isPlainVal_of_lookup hv' (Val.lookup_of_update hupd)
        rw [hfalse] at hp; contradiction)
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact False.elim (by
        have hfalse : (Val.loanShr ℓ w).isPlainVal = Bool.false := rfl
        have hp := Val.isPlainVal_of_lookup hv' (Val.lookup_of_update hupd)
        rw [hfalse] at hp; contradiction)

private theorem Hole.uniqueAbsIn_of_update_inv {Ω Ω' : State} {h h' : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') (huniq : h'.UniqueAbsIn Ω') :
    h'.UniqueAbsIn Ω := by
  unfold Hole.UniqueAbsIn at huniq ⊢
  cases habs : h'.absId? with
  | none => trivial
  | some a =>
    rw [habs] at huniq
    exact State.uniqueAbsAt_of_update_inv hupd huniq

private theorem Reorg.endMutBorrow_comm_toSymbolic
    {Ω_l Ω_r Ω₁_r Ω'_r : State} {h_sym h_loan h_borrow : Hole}
    {v_sym v_r : Val} {σ : SymId} {τ_sym τ : Ty} {ℓ : Loan}
    (hlook_sym : Ω_l.lookup h_sym = some v_sym)
    (hplain_sym : v_sym.isPlainVal = Bool.true)
    (hfresh_sym : Ω_l.FreshSym σ)
    (hupd_sym : Ω_l.update h_sym (.sym σ τ_sym) = some Ω_r)
    (hsize_sym : v_sym.sizeof = τ_sym.sizeof)
    (hty_sym : v_sym.ty = τ_sym)
    (huniq_sym : h_sym.UniqueAbsIn Ω_l)
    (hloan : Ω_r.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : Ω_r.lookup h_borrow = some (.borrowMut ℓ v_r))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v_r.canEndMutBor = Bool.true)
    (hupd₁ : Ω_r.update h_borrow .bot = some Ω₁_r)
    (hupd₂ : Ω₁_r.update h_loan v_r = some Ω'_r)
    (hsize : v_r.sizeof = τ.sizeof)
    (hplain_abs : h_loan.insideAbs = Bool.true → v_r.hasPlainTy τ = Bool.true)
    (huniq_loan : h_loan.UniqueAbsIn Ω_r) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have huniq_loan_l : h_loan.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_of_update_inv hupd_sym huniq_loan
  have hlook_sym_r : Ω_r.lookup h_sym = some (.sym σ τ_sym) := State.lookup_of_update hupd_sym
  have hdisj_loan : h_sym.Disjoint h_loan := by
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_sym_r (Val.isAtomic_sym σ τ_sym) hloan with
      ⟨vh, rfl⟩ | hdisj
    · exfalso
      rw [State.lookup_append hloan vh] at hlook_sym_r
      obtain ⟨rfl, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_loanMut ℓ) hlook_sym_r
      cases heq
    · exact hdisj
  have hdisj_loan_bor : h_loan.Disjoint h_borrow := by
    rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with
      ⟨vh, rfl⟩ | hdisj
    · exfalso
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp [Hole.append] at hloan; rw [hloan] at hbor; cases hbor
      · have hln := hloan
        rw [State.lookup_append hbor, Val.lookup_prepend] at hln
        cases δ <;> try (simp [Val.lookup] at hln)
        have hv_look : v_r.lookup vh' = some (.loanMut ℓ τ) := by simpa [Val.lookup] using hln
        have hc := Val.canEndMutBor_of_lookup hvalid hv_look
        simp [Val.canEndMutBor] at hc
    · exact hdisj
  have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
    rwa [State.lookup_of_update_disjoint hdisj_loan hupd_sym] at hloan
  rcases Hole.trichotomy_of_lookup_isAtomic hlook_sym_r (Val.isAtomic_sym σ τ_sym) hbor with
    ⟨vh, rfl⟩ | hdisj_bor
  · -- `h_sym` is inside `h_borrow` (`h_sym = h_borrow.append vh`).
    cases hbor_l_opt : Ω_l.lookup h_borrow with
    | none =>
      rw [State.lookup_append_none hbor_l_opt] at hlook_sym
      contradiction
    | some w_l =>
      have hw_look : w_l.lookup vh = some v_sym := by
        rwa [State.lookup_append hbor_l_opt] at hlook_sym
      obtain ⟨w_r, hw_upd, hupd_bor_r⟩ := State.update_append_inv hbor_l_opt vh hupd_sym
      have hw_r_eq : w_r = .borrowMut ℓ v_r := by
        have hbr := State.lookup_of_update hupd_bor_r
        rw [hbor] at hbr
        exact (Option.some.inj hbr).symm
      subst hw_r_eq
      obtain ⟨v_l, vh', rfl, rfl, hv_look, hv_upd⟩ :=
        Val.borrowMut_of_update_eq_borrowMut hw_look hw_upd
      have hvalid_l : v_l.canEndMutBor = Bool.true :=
        Val.canEndMutBor_of_lookup_update hv_look
          (Val.canEndMutBor_of_isPlainVal hplain_sym) hv_upd hvalid
      have hsize_l : v_l.sizeof = τ.sizeof := by
        have heq := Val.update_sizeof_eq hv_look hv_upd (by simpa [Val.sizeof] using hsize_sym.symm)
        omega
      have hplain_abs_l : h_loan.insideAbs = Bool.true → v_l.hasPlainTy τ = Bool.true := by
        intro hin
        have hpr := hplain_abs hin
        have hvl_plain : v_l.isPlainVal = Bool.true :=
          Val.isPlainVal_of_lookup_update hv_look hplain_sym hv_upd (Val.isPlainVal_of_hasPlainTy hpr)
        have hty_eq : v_r.ty = v_l.ty :=
          Val.update_ty_eq hv_look hv_upd (by simpa [Val.ty] using hty_sym.symm)
        exact Val.hasPlainTy_iff.mpr ⟨hvl_plain, hty_eq.symm.trans (Val.ty_eq_of_hasPlainTy hpr)⟩
      obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l_opt .bot
      have h1_eq : Ω₁_l = Ω₁_r := by
        have h := (State.update_idem hupd_bor_r .bot).symm.trans hupd₁
        rw [hupd₁_l] at h
        exact Option.some.inj h
      subst h1_eq
      have hloan_1 : Ω₁_l.lookup h_loan = some (.loanMut ℓ τ) := by
        rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_l, hloan_l]
      obtain ⟨Ω'_l, hupd₂_l, hlook'_loan⟩ := State.update_lookup_self hloan_1 v_l
      have hlook'_vh : Ω'_l.lookup (h_loan.append vh') = some v_sym := by
        rw [State.lookup_append hlook'_loan]; exact hv_look
      have hupd'_vh : Ω'_l.update (h_loan.append vh') (.sym σ τ_sym) = some Ω'_r := by
        rw [State.update_append hlook'_loan vh' hv_upd]
        exact (State.update_idem hupd₂_l v_r).trans hupd₂
      have hlook_vl : Ω_l.lookup (.step h_borrow .borrowMut) = some v_l := by
        simp [State.lookup, hbor_l_opt]
      have hnosym_vl : v_l.containsSym σ = Bool.false :=
        hfresh_sym.containsSym_false_of_lookup hlook_vl
      have hfresh_1 : Ω₁_l.FreshSym σ :=
        State.FreshSym.of_update hfresh_sym hupd₁_l rfl
      have hfresh'_l : Ω'_l.FreshSym σ :=
        State.FreshSym.of_update hfresh_1 hupd₂_l hnosym_vl
      have huniq'_vh : (h_loan.append vh').UniqueAbsIn Ω'_l :=
        (Hole.uniqueAbsIn_append_iff h_loan vh' Ω'_l).mpr
          ((huniq_loan_l.of_update hupd₁_l).of_update hupd₂_l)
      exact ⟨Ω'_l,
        .endMutBorrow hloan_l hbor_l_opt hnotInBor hnotInAbs hvalid_l hupd₁_l hupd₂_l hsize_l
          hplain_abs_l huniq_loan_l,
        StateRel.toSymbolic hlook'_vh hplain_sym hfresh'_l hupd'_vh hsize_sym hty_sym huniq'_vh⟩
  · -- `h_sym` is disjoint from BOTH `h_loan` and `h_borrow`.
    have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
      rwa [State.lookup_of_update_disjoint hdisj_bor hupd_sym] at hbor
    obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l .bot
    have hloan_1l : Ω₁_l.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_l, hloan_l]
    obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_1l v_r
    obtain ⟨Ω₁_mid, hc₁, hc₂⟩ :=
      State.update_comm_of_disjoint hdisj_bor hupd_sym hupd₁_l
    rw [hupd₁] at hc₁; injection hc₁ with hEq1; subst hEq1
    obtain ⟨Ω'_mid, hd₁, hd₂⟩ :=
      State.update_comm_of_disjoint hdisj_loan hc₂ hupd₂_l
    rw [hupd₂] at hd₁; injection hd₁ with hEq2; subst hEq2
    have hlook'_sym : Ω'_l.lookup h_sym = some v_sym := by
      rw [State.lookup_of_update_disjoint hdisj_loan.symm hupd₂_l,
          State.lookup_of_update_disjoint hdisj_bor.symm hupd₁_l, hlook_sym]
    have hlook_vr : Ω_l.lookup (.step h_borrow .borrowMut) = some v_r := by
      simp [State.lookup, hbor_l]
    have hfresh_1l : Ω₁_l.FreshSym σ :=
      State.FreshSym.of_update hfresh_sym hupd₁_l rfl
    have hfresh'_l : Ω'_l.FreshSym σ :=
      State.FreshSym.of_update hfresh_1l hupd₂_l (hfresh_sym.containsSym_false_of_lookup hlook_vr)
    exact ⟨Ω'_l,
      .endMutBorrow hloan_l hbor_l hnotInBor hnotInAbs hvalid hupd₁_l hupd₂_l hsize
        hplain_abs huniq_loan_l,
      StateRel.toSymbolic hlook'_sym hplain_sym hfresh'_l hd₂ hsize_sym hty_sym
        ((huniq_sym.of_update hupd₁_l).of_update hupd₂_l)⟩

private theorem Reorg.endSharedLoan_not_insideAbs_comm_abs_only
    {Ω_l Ω_r Ω'_r : State} {h : Hole} {ℓ : Loan} {v : Val}
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω_r.lookup h = some (.loanShr ℓ v))
    (hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ)
    (hupd : Ω_r.update h v = some Ω'_r)
    (henv : Ω_r.env = Ω_l.env)
    (hstep : ∀ x : State, StateRel { x with abs := Ω_l.abs } { x with abs := Ω_r.abs }) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hlook_l : Ω_l.lookup h = some (.loanShr ℓ v) := by
    rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hnotAbs, hlook]
  obtain ⟨hupd_l, habs_eq⟩ := State.update_of_env_eq_not_insideAbs henv hnotAbs hupd
  have hrel_step := hstep Ω'_r
  rw [State.with_abs_eq_self habs_eq.symm] at hrel_step
  exact ⟨{ Ω'_r with abs := Ω_l.abs },
    .endSharedLoan hlook_l hnoBor_l hupd_l
      (fun hc => by rw [hnotAbs] at hc; cases hc)
      (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs),
    hrel_step⟩

private theorem Reorg.activateReserved_comm_abs_only
    {Ω_l Ω_r Ω₁_r Ω₂_r Ω₃_r Ω'_r : State} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
    (hloan : Ω_r.lookup h_loan = some (.loanShr ℓ v))
    (hbor : Ω_r.lookup h_borrow = some (.borrowRes ℓ))
    (hloanNotAbs : h_loan.insideAbs = Bool.false)
    (hborNotAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hnotInShr : h_loan.insideSharedValue = Bool.false)
    (hclear₁ : Ω_r.update h_borrow .bot = some Ω₁_r)
    (hclear₂ : Ω₁_r.update h_loan v = some Ω₂_r)
    (hnoLoan_l : ({ Ω₂_r with abs := Ω_l.abs } : State).FreshLoan ℓ)
    (hupd₁ : Ω_r.update h_borrow (.borrowMut ℓ v) = some Ω₃_r)
    (hupd₂ : Ω₃_r.update h_loan (.loanMut ℓ τ) = some Ω'_r)
    (hsize : v.sizeof = τ.sizeof)
    (henv : Ω_r.env = Ω_l.env)
    (hstep : ∀ x : State, StateRel { x with abs := Ω_l.abs } { x with abs := Ω_r.abs }) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hloan_l : Ω_l.lookup h_loan = some (.loanShr ℓ v) := by
    rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hloanNotAbs, hloan]
  have hbor_l : Ω_l.lookup h_borrow = some (.borrowRes ℓ) := by
    rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hborNotAbs, hbor]
  obtain ⟨hclear₁_l, _⟩ := State.update_of_env_eq_not_insideAbs henv hborNotAbs hclear₁
  obtain ⟨hclear₂_l, _⟩ :=
    State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₁_r) (Ω₂ := { Ω₁_r with abs := Ω_l.abs })
      rfl hloanNotAbs hclear₂
  obtain ⟨hupd₁_l, habs₁⟩ := State.update_of_env_eq_not_insideAbs henv hborNotAbs hupd₁
  obtain ⟨hupd₂_l, habs₂⟩ :=
    State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₃_r) (Ω₂ := { Ω₃_r with abs := Ω_l.abs })
      rfl hloanNotAbs hupd₂
  have hrel_step := hstep Ω'_r
  rw [State.with_abs_eq_self (habs₂.trans habs₁).symm] at hrel_step
  exact ⟨{ Ω'_r with abs := Ω_l.abs },
    .activateReserved hloan_l hbor_l hloanNotAbs hborNotAbs hvalid hnotInShr
      hclear₁_l hclear₂_l hnoLoan_l hupd₁_l hupd₂_l hsize,
    hrel_step⟩

end LeanDev.LLBCSharp
