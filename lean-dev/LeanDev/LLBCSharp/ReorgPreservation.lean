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
        (fun x => StateRel.clearAbs  hA hempty huniq)
    · exact hhyp.endSharedReservedBorrow_edge hrel₀
        hlook hv hnotInBor hnotInAbs hloan hupd
  | absClearValue hA hplain hvals huniq =>
    by_cases hloanAbs : h_loan.insideAbs = Bool.false
    · exact Reorg.endSharedReservedBorrow_comm_abs_only
        hlook hv hnotInBor hnotInAbs hloanAbs hloan hupd rfl
        (fun x => StateRel.absClearValue  hA hplain hvals huniq)
    · exact hhyp.endSharedReservedBorrow_edge hrel₀
        hlook hv hnotInBor hnotInAbs hloan hupd
  | absDeconstructPair hA hvals hplain₀ hplain₁ huniq =>
    by_cases hloanAbs : h_loan.insideAbs = Bool.false
    · exact Reorg.endSharedReservedBorrow_comm_abs_only
        hlook hv hnotInBor hnotInAbs hloanAbs hloan hupd rfl
        (fun x => StateRel.absDeconstructPair  hA hvals hplain₀ hplain₁ huniq)
    · exact hhyp.endSharedReservedBorrow_edge hrel₀
        hlook hv hnotInBor hnotInAbs hloan hupd
  | absDeconstructSum hA hw hvals hplain huniq =>
    by_cases hloanAbs : h_loan.insideAbs = Bool.false
    · exact Reorg.endSharedReservedBorrow_comm_abs_only
        hlook hv hnotInBor hnotInAbs hloanAbs hloan hupd rfl
        (fun x => StateRel.absDeconstructSum  hA hw hvals hplain huniq)
    · exact hhyp.endSharedReservedBorrow_edge hrel₀
        hlook hv hnotInBor hnotInAbs hloan hupd
  | absPerm hA hperm huniq =>
    by_cases hloanAbs : h_loan.insideAbs = Bool.false
    · exact Reorg.endSharedReservedBorrow_comm_abs_only
        hlook hv hnotInBor hnotInAbs hloanAbs hloan hupd rfl
        (fun x => StateRel.absPerm  hA hperm huniq)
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
        (fun x => StateRel.clearAbs  hA hempty huniq)
    · exact hhyp.endMutBorrow_edge hrel₀
        hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq_loan
  | absClearValue hA hplain hvals huniq =>
    by_cases hloanAbs : h_loan.insideAbs = Bool.false
    · exact Reorg.endMutBorrow_comm_abs_only
        hloan hbor hnotInBor hnotInAbs hloanAbs hvalid hupd₁ hupd₂ hsize hplain_abs rfl
        (fun x => StateRel.absClearValue  hA hplain hvals huniq)
    · exact hhyp.endMutBorrow_edge hrel₀
        hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq_loan
  | absDeconstructPair hA hvals hplain₀ hplain₁ huniq =>
    by_cases hloanAbs : h_loan.insideAbs = Bool.false
    · exact Reorg.endMutBorrow_comm_abs_only
        hloan hbor hnotInBor hnotInAbs hloanAbs hvalid hupd₁ hupd₂ hsize hplain_abs rfl
        (fun x => StateRel.absDeconstructPair  hA hvals hplain₀ hplain₁ huniq)
    · exact hhyp.endMutBorrow_edge hrel₀
        hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq_loan
  | absDeconstructSum hA hw hvals hplain huniq =>
    by_cases hloanAbs : h_loan.insideAbs = Bool.false
    · exact Reorg.endMutBorrow_comm_abs_only
        hloan hbor hnotInBor hnotInAbs hloanAbs hvalid hupd₁ hupd₂ hsize hplain_abs rfl
        (fun x => StateRel.absDeconstructSum  hA hw hvals hplain huniq)
    · exact hhyp.endMutBorrow_edge hrel₀
        hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq_loan
  | absPerm hA hperm huniq =>
    by_cases hloanAbs : h_loan.insideAbs = Bool.false
    · exact Reorg.endMutBorrow_comm_abs_only
        hloan hbor hnotInBor hnotInAbs hloanAbs hvalid hupd₁ hupd₂ hsize hplain_abs rfl
        (fun x => StateRel.absPerm  hA hperm huniq)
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

private def IsActivateReservedStep (Ω Ω' : State) : Prop :=
  ∃ Ω₁ Ω₂ Ω₃ h_loan h_borrow ℓ τ v,
    Ω.lookup h_loan = some (.loanShr ℓ v) ∧
    Ω.lookup h_borrow = some (.borrowRes ℓ) ∧
    h_loan.insideAbs = Bool.false ∧
    h_borrow.insideAbs = Bool.false ∧
    v.canEndMutBor = Bool.true ∧
    h_loan.insideSharedValue = Bool.false ∧
    Ω.update h_borrow .bot = some Ω₁ ∧
    Ω₁.update h_loan v = some Ω₂ ∧
    Ω₂.FreshLoan ℓ ∧
    Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃ ∧
    Ω₃.update h_loan (.loanMut ℓ τ) = some Ω' ∧
    v.sizeof = τ.sizeof

private theorem IsActivateReservedStep.toReorg {Ω Ω' : State}
    (h : IsActivateReservedStep Ω Ω') : Reorg .llbcPlus Ω Ω' := by
  obtain ⟨Ω₁, Ω₂, Ω₃, h_loan, h_borrow, ℓ, τ, v,
    hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
    hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize⟩ := h
  exact .activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr
    hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize

private def IsZeroOrOneEndSharedLoanNotAbs (Ω Ω' : State) : Prop :=
  Ω' = Ω ∨
  ∃ h ℓ v,
    h.insideAbs = Bool.false ∧
    Ω.lookup h = some (.loanShr ℓ v) ∧
    ¬ Ω.containsBorrowShrRes ℓ ∧
    Ω.update h v = some Ω'

private theorem IsZeroOrOneEndSharedLoanNotAbs.toReorg {Ω Ω' : State}
    (h : IsZeroOrOneEndSharedLoanNotAbs Ω Ω') : Reorg .llbcPlus Ω Ω' := by
  rcases h with rfl | ⟨h, ℓ, v, hnotAbs, hlook, hnoBor, hupd⟩
  · exact .none _
  · exact .endSharedLoan hlook hnoBor hupd
      (fun hc => by rw [hnotAbs] at hc; cases hc)
      (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs)

private def IsZeroOrOneExpandPair (Ω Ω' : State) : Prop :=
  Ω' = Ω ∨
  ∃ h σ σ₀ σ₁ τ₀ τ₁,
    Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)) ∧
    Ω.FreshSym σ₀ ∧
    Ω.FreshSym σ₁ ∧
    σ₀ ≠ σ₁ ∧
    Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω' ∧
    h.UniqueAbsIn Ω

private theorem IsZeroOrOneExpandPair.toReorg {Ω Ω' : State}
    (h : IsZeroOrOneExpandPair Ω Ω') : Reorg .llbcPlus Ω Ω' := by
  rcases h with rfl | ⟨h, σ, σ₀, σ₁, τ₀, τ₁, hlook, hfresh₀, hfresh₁, hne, hupd, huniq⟩
  · exact .none _
  · exact .expandPair (Or.inl rfl) hlook hfresh₀ hfresh₁ hne hupd huniq

private def IsZeroOrOneEndMutBorrow (Ω Ω' : State) : Prop :=
  Ω' = Ω ∨
  ∃ Ω₁ h_loan h_borrow ℓ τ v,
    Ω.lookup h_loan = some (.loanMut ℓ τ) ∧
    Ω.lookup h_borrow = some (.borrowMut ℓ v) ∧
    h_borrow.insideBorrowedValue = Bool.false ∧
    h_borrow.insideAbs = Bool.false ∧
    v.canEndMutBor = Bool.true ∧
    Ω.update h_borrow .bot = some Ω₁ ∧
    Ω₁.update h_loan v = some Ω' ∧
    v.sizeof = τ.sizeof ∧
    (h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true) ∧
    h_loan.UniqueAbsIn Ω

private theorem IsZeroOrOneEndMutBorrow.toReorg {Ω Ω' : State}
    (h : IsZeroOrOneEndMutBorrow Ω Ω') : Reorg .llbcPlus Ω Ω' := by
  rcases h with rfl | ⟨Ω₁, h_loan, h_borrow, ℓ, τ, v,
    hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize, hplain_abs, huniq⟩
  · exact .none _
  · exact .endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq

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
    ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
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
        Or.inr ⟨h, ℓ, v_l, hnotAbs, hlook_l, hnoBor_l, hupd_l⟩,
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
      Or.inr ⟨h, ℓ, v_r, hnotAbs, hlook_l, hnoBor_l, hupd_l⟩,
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
    ∃ Ω'_l, IsActivateReservedStep Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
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
        ⟨Ω₁_l, Ω₂_l, Ω₃_l, h_loan, h_borrow, ℓ, τ, v_l,
          hloan_l_opt, hbor_l, hloanNotAbs, hborNotAbs, hvalid_l, hnotInShr,
          hclear₁_l, hclear₂_l, hnoLoan_l, hupd₁_l, hupd₂_l, hsize_l⟩,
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
      ⟨Ω₁_l, Ω₂_l, Ω₃_l, h_loan, h_borrow, ℓ, τ, v_r,
        hloan_l, hbor_l, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
        hclear₁_l, hclear₂_l, hnoLoan_l, hupd₁_l, hupd₂_l, hsize⟩,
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
    ∃ Ω'_l, IsZeroOrOneExpandPair Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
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
      exact ⟨_, Or.inl rfl,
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
      exact ⟨Ω'_l, Or.inr ⟨h, σ_l, σ₀', σ₁', τ₀, τ₁, hlook_sym, hfresh₀', hfresh₁', hne', hupd_exp, huniq_h_in⟩,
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
    exact ⟨Ω'_l, Or.inr ⟨h, σ, σ₀', σ₁', τ₀, τ₁, hlook_l, hfresh₀', hfresh₁', hne', hupd_exp, huniq_h_in⟩,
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
    ∃ Ω'_l, IsZeroOrOneExpandPair Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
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
    exact ⟨Ω'_l, Or.inr ⟨h, σ, σ₀, σ₁, τ₀, τ₁, hlook_l, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l⟩,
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
    ∃ Ω'_l, IsZeroOrOneExpandPair Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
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
    Or.inr ⟨h, σ, σ₀', σ₁', τ₀, τ₁, hlook_l, hfresh₀', hfresh₁', hne', hupd_l,
      Hole.uniqueAbsIn_of_insideAbs_false hnotAbs⟩,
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
    ∃ Ω'_l, IsZeroOrOneEndMutBorrow Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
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
        Or.inr ⟨Ω₁_l, h_loan, h_borrow, ℓ, τ, v_l,
          hloan_l, hbor_l_opt, hnotInBor, hnotInAbs, hvalid_l, hupd₁_l, hupd₂_l, hsize_l,
          hplain_abs_l, huniq_loan_l⟩,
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
      Or.inr ⟨Ω₁_l, h_loan, h_borrow, ℓ, τ, v_r,
        hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, hsize,
        hplain_abs, huniq_loan_l⟩,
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
    ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hlook_l : Ω_l.lookup h = some (.loanShr ℓ v) := by
    rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hnotAbs, hlook]
  obtain ⟨hupd_l, habs_eq⟩ := State.update_of_env_eq_not_insideAbs henv hnotAbs hupd
  have hrel_step := hstep Ω'_r
  rw [State.with_abs_eq_self habs_eq.symm] at hrel_step
  exact ⟨{ Ω'_r with abs := Ω_l.abs },
    Or.inr ⟨h, ℓ, v, hnotAbs, hlook_l, hnoBor_l, hupd_l⟩,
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
    ∃ Ω'_l, IsActivateReservedStep Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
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
    ⟨{ Ω₁_r with abs := Ω_l.abs }, { Ω₂_r with abs := Ω_l.abs }, { Ω₃_r with abs := Ω_l.abs },
      h_loan, h_borrow, ℓ, τ, v,
      hloan_l, hbor_l, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
      hclear₁_l, hclear₂_l, hnoLoan_l, hupd₁_l, hupd₂_l, hsize⟩,
    hrel_step⟩

/-! ### 5. `UniqueSym`, `UniqueLoanMut`, and Generic At-Most-One Invariant Toolkit -/

/-- Number of occurrences of symbolic value `σ` anywhere in `v`. -/
def Val.countSym (σ : SymId) : Val → Nat
  | .sym σ' _ => if σ == σ' then 1 else 0
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ | .borrowRes _ | .ignored _ => 0
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.countSym σ
  | .pair v₀ v₁ => v₀.countSym σ + v₁.countSym σ

theorem Val.containsSym_iff_countSym_pos {v : Val} {σ : SymId} :
    v.containsSym σ = Bool.true ↔ 1 ≤ v.countSym σ := by
  induction v with
  | sym σ' _ =>
    simp only [Val.containsSym, Val.countSym]
    by_cases hEq : (σ == σ') = Bool.true
    · simp [hEq]
    · simp only [Bool.not_eq_true] at hEq; simp [hEq]
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    simp [Val.containsSym, Val.countSym]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsSym, Val.countSym, Bool.or_eq_true, ih₀, ih₁]
    omega

/-- Number of occurrences of symbolic value `σ` across all values of `A`. -/
def RegionAbs.countSym (σ : SymId) (A : RegionAbs) : Nat :=
  (A.vals.map (Val.countSym σ)).sum

theorem RegionAbs.containsSym_iff_countSym_pos {σ : SymId} {A : RegionAbs} :
    A.containsSym σ = Bool.true ↔ 1 ≤ A.countSym σ := by
  rcases A with ⟨absId, regions, vals⟩
  simp only [RegionAbs.containsSym, RegionAbs.countSym]
  induction vals with
  | nil => simp
  | cons v vs ih =>
    simp only [List.any_cons, List.map_cons, List.sum_cons, Bool.or_eq_true,
      Val.containsSym_iff_countSym_pos, ih]
    omega

/-- Total number of symbolic value `σ` occurrences across all region abstractions in `Ω.abs`. -/
def State.absCountSym (Ω : State) (σ : SymId) : Nat :=
  (Ω.abs.map (RegionAbs.countSym σ)).sum

/-- At most one occurrence of symbolic value `σ` appears anywhere in `Ω` (`env` and `abs`). -/
def State.AtMostOneSym (Ω : State) (σ : SymId) : Prop :=
  (∀ id v, Ω id = some v → v.countSym σ ≤ 1) ∧
  (∀ id₁ id₂ v₁ v₂, id₁ ≠ id₂ → Ω id₁ = some v₁ → Ω id₂ = some v₂ →
    v₁.containsSym σ = Bool.true → v₂.containsSym σ = Bool.false) ∧
  Ω.absCountSym σ ≤ 1 ∧
  ¬ ((∃ id v, Ω id = some v ∧ v.containsSym σ = Bool.true) ∧ 1 ≤ Ω.absCountSym σ)

/-- Every symbolic value identifier `σ` appears at most once across `Ω`. -/
def State.UniqueSym (Ω : State) : Prop :=
  ∀ σ : SymId, Ω.AtMostOneSym σ

/-- Number of occurrences of `loan^m ℓ _` anywhere in `v`. -/
def Val.countLoanMut (ℓ : Loan) : Val → Nat
  | .loanMut ℓ' _ => if ℓ == ℓ' then 1 else 0
  | .lit _ | .bot _ | .borrowShr _ | .borrowRes _ | .sym _ _ | .ignored _ => 0
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.countLoanMut ℓ
  | .pair v₀ v₁ => v₀.countLoanMut ℓ + v₁.countLoanMut ℓ

theorem Val.containsLoanMut_iff_countLoanMut_pos {v : Val} {ℓ : Loan} :
    v.containsLoanMut ℓ = Bool.true ↔ 1 ≤ v.countLoanMut ℓ := by
  induction v with
  | loanMut ℓ' _ =>
    simp only [Val.containsLoanMut, Val.countLoanMut]
    by_cases hEq : (ℓ == ℓ') = Bool.true
    · simp [hEq]
    · simp only [Bool.not_eq_true] at hEq; simp [hEq]
  | lit _ | bot _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
    simp [Val.containsLoanMut, Val.countLoanMut]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsLoanMut, Val.countLoanMut, Bool.or_eq_true, ih₀, ih₁]
    omega

/-- Number of occurrences of `loan^m ℓ _` across all values of `A`. -/
def RegionAbs.countLoanMut (ℓ : Loan) (A : RegionAbs) : Nat :=
  (A.vals.map (Val.countLoanMut ℓ)).sum

theorem RegionAbs.containsLoanMut_iff_countLoanMut_pos {ℓ : Loan} {A : RegionAbs} :
    A.containsLoanMut ℓ = Bool.true ↔ 1 ≤ A.countLoanMut ℓ := by
  rcases A with ⟨absId, regions, vals⟩
  simp only [RegionAbs.containsLoanMut, RegionAbs.countLoanMut]
  induction vals with
  | nil => simp
  | cons v vs ih =>
    simp only [List.any_cons, List.map_cons, List.sum_cons, Bool.or_eq_true,
      Val.containsLoanMut_iff_countLoanMut_pos, ih]
    omega

/-- Total number of `loan^m ℓ _` occurrences across all region abstractions in `Ω.abs`. -/
def State.absCountLoanMut (Ω : State) (ℓ : Loan) : Nat :=
  (Ω.abs.map (RegionAbs.countLoanMut ℓ)).sum

/-- At most one `loan^m ℓ _` occurs anywhere in `Ω` (across `Ω.env` and `Ω.abs`). -/
def State.AtMostOneLoanMut (Ω : State) (ℓ : Loan) : Prop :=
  (∀ id v, Ω id = some v → v.countLoanMut ℓ ≤ 1) ∧
  (∀ id₁ id₂ v₁ v₂, id₁ ≠ id₂ → Ω id₁ = some v₁ → Ω id₂ = some v₂ →
    v₁.containsLoanMut ℓ = Bool.true → v₂.containsLoanMut ℓ = Bool.false) ∧
  Ω.absCountLoanMut ℓ ≤ 1 ∧
  ¬ ((∃ id v, Ω id = some v ∧ v.containsLoanMut ℓ = Bool.true) ∧ 1 ≤ Ω.absCountLoanMut ℓ)

/-- Every mutable loan identifier `ℓ` appears at most once as `loan^m ℓ _` across `Ω`. -/
def State.UniqueLoanMut (Ω : State) : Prop :=
  ∀ ℓ : Loan, Ω.AtMostOneLoanMut ℓ

private structure ValStepAdditive (cnt : Val → Nat) : Prop where
  lit_zero : ∀ l, cnt (.lit l) = 0
  bot_zero : ∀ τ, cnt (.bot τ) = 0
  ignored_zero : ∀ τ, cnt (.ignored τ) = 0
  borrowShr_zero : ∀ ℓ, cnt (.borrowShr ℓ) = 0
  borrowRes_zero : ∀ ℓ, cnt (.borrowRes ℓ) = 0
  pair_add : ∀ v₀ v₁, cnt (.pair v₀ v₁) = cnt v₀ + cnt v₁
  left_eq : ∀ v τ, cnt (.left v τ) = cnt v
  right_eq : ∀ v τ, cnt (.right v τ) = cnt v
  loanShr_eq : ∀ ℓ v, cnt (.loanShr ℓ v) = cnt v
  borrowMut_ge : ∀ ℓ v, cnt v ≤ cnt (.borrowMut ℓ v)
  borrowMut_diff : ∀ ℓ v w, cnt (.borrowMut ℓ w) + cnt v = cnt (.borrowMut ℓ v) + cnt w

private theorem valStepAdditive_countSym (σ : SymId) : ValStepAdditive (Val.countSym σ) where
  lit_zero _ := rfl
  bot_zero _ := rfl
  ignored_zero _ := rfl
  borrowShr_zero _ := rfl
  borrowRes_zero _ := rfl
  pair_add _ _ := rfl
  left_eq _ _ := rfl
  right_eq _ _ := rfl
  loanShr_eq _ _ := rfl
  borrowMut_ge _ _ := Nat.le_refl _
  borrowMut_diff _ _ _ := by simp [Val.countSym]; omega

private theorem valStepAdditive_countLoanMut (ℓ : Loan) : ValStepAdditive (Val.countLoanMut ℓ) where
  lit_zero _ := rfl
  bot_zero _ := rfl
  ignored_zero _ := rfl
  borrowShr_zero _ := rfl
  borrowRes_zero _ := rfl
  pair_add _ _ := rfl
  left_eq _ _ := rfl
  right_eq _ _ := rfl
  loanShr_eq _ _ := rfl
  borrowMut_ge _ _ := Nat.le_refl _
  borrowMut_diff _ _ _ := by simp [Val.countLoanMut]; omega

private theorem valStepAdditive_countBorrowMut (ℓ : Loan) : ValStepAdditive (Val.countBorrowMut ℓ) where
  lit_zero _ := rfl
  bot_zero _ := rfl
  ignored_zero _ := rfl
  borrowShr_zero _ := rfl
  borrowRes_zero _ := rfl
  pair_add _ _ := rfl
  left_eq _ _ := rfl
  right_eq _ _ := rfl
  loanShr_eq _ _ := rfl
  borrowMut_ge _ _ := by simp [Val.countBorrowMut]
  borrowMut_diff _ _ _ := by simp [Val.countBorrowMut]; omega

private theorem list_map_eq_self {α : Type _} {xs : List α} {f : α → α}
    (hf : ∀ x ∈ xs, f x = x) : xs.map f = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons]
    rw [hf x List.mem_cons_self, ih (fun y hy => hf y (List.mem_cons_of_mem x hy))]

private theorem list_sum_eq_zero_iff {xs : List Nat} :
    xs.sum = 0 ↔ ∀ x ∈ xs, x = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.mem_cons, forall_eq_or_imp]
    constructor
    · intro h
      have hx : x = 0 := by omega
      have hxs : xs.sum = 0 := by omega
      exact ⟨hx, ih.mp hxs⟩
    · rintro ⟨rfl, hxs⟩
      have := ih.mpr hxs
      omega

private theorem list_perm_sum_eq {xs ys : List Nat} (hp : xs.Perm ys) :
    xs.sum = ys.sum := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y zs => simp; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private def listSumCnt (cnt : Val → Nat) (vs : List Val) : Nat :=
  (vs.map cnt).sum

private def absSumCnt (cnt : Val → Nat) (As : List RegionAbs) : Nat :=
  (As.map (fun A => listSumCnt cnt A.vals)).sum

private def IsZeroOf (cnt : Val → Nat) (Ω : State) : Prop :=
  (∀ id v, Ω id = some v → cnt v = 0) ∧ absSumCnt cnt Ω.abs = 0

private def AtMostOneOf (cnt : Val → Nat) (Ω : State) : Prop :=
  (∀ id v, Ω id = some v → cnt v ≤ 1) ∧
  (∀ id₁ id₂ v₁ v₂, id₁ ≠ id₂ → Ω id₁ = some v₁ → Ω id₂ = some v₂ →
    1 ≤ cnt v₁ → cnt v₂ = 0) ∧
  absSumCnt cnt Ω.abs ≤ 1 ∧
  ¬ ((∃ id v, Ω id = some v ∧ 1 ≤ cnt v) ∧ 1 ≤ absSumCnt cnt Ω.abs)

private theorem atMostOneSym_iff {Ω : State} {σ : SymId} :
    Ω.AtMostOneSym σ ↔ AtMostOneOf (Val.countSym σ) Ω := by
  have hzero : ∀ v : Val, v.containsSym σ = Bool.false ↔ v.countSym σ = 0 := by
    intro v
    constructor
    · intro hf
      cases hc : v.countSym σ with
      | zero => rfl
      | succ n =>
        have ht := Val.containsSym_iff_countSym_pos (v := v) (σ := σ).mpr (by omega)
        rw [hf] at ht; cases ht
    · intro hz
      apply Bool.eq_false_iff.mpr
      intro ht
      have hp := Val.containsSym_iff_countSym_pos.mp ht
      omega
  have habs : Ω.absCountSym σ = absSumCnt (Val.countSym σ) Ω.abs := rfl
  simp only [State.AtMostOneSym, AtMostOneOf, habs, Val.containsSym_iff_countSym_pos, hzero]

private theorem atMostOneLoanMut_iff {Ω : State} {ℓ : Loan} :
    Ω.AtMostOneLoanMut ℓ ↔ AtMostOneOf (Val.countLoanMut ℓ) Ω := by
  have hzero : ∀ v : Val, v.containsLoanMut ℓ = Bool.false ↔ v.countLoanMut ℓ = 0 := by
    intro v
    constructor
    · intro hf
      cases hc : v.countLoanMut ℓ with
      | zero => rfl
      | succ n =>
        have ht := Val.containsLoanMut_iff_countLoanMut_pos (v := v) (ℓ := ℓ).mpr (by omega)
        rw [hf] at ht; cases ht
    · intro hz
      apply Bool.eq_false_iff.mpr
      intro ht
      have hp := Val.containsLoanMut_iff_countLoanMut_pos.mp ht
      omega
  have habs : Ω.absCountLoanMut ℓ = absSumCnt (Val.countLoanMut ℓ) Ω.abs := rfl
  simp only [State.AtMostOneLoanMut, AtMostOneOf, habs, Val.containsLoanMut_iff_countLoanMut_pos, hzero]

private theorem atMostOneBorrowMut_iff {Ω : State} {ℓ : Loan} :
    Ω.AtMostOneBorrowMut ℓ ↔ AtMostOneOf (Val.countBorrowMut ℓ) Ω := by
  have hzero : ∀ v : Val, v.containsBorrowMut ℓ = Bool.false ↔ v.countBorrowMut ℓ = 0 := by
    intro v
    constructor
    · exact Val.countBorrowMut_eq_zero_of_containsBorrowMut_false
    · intro hz
      apply Bool.eq_false_iff.mpr
      intro ht
      have hp := Val.containsBorrowMut_iff_countBorrowMut_pos.mp ht
      omega
  have habs : Ω.absCountBorrowMut ℓ = absSumCnt (Val.countBorrowMut ℓ) Ω.abs := rfl
  simp only [State.AtMostOneBorrowMut, AtMostOneOf, habs, Val.containsBorrowMut_iff_countBorrowMut_pos, hzero]

private theorem listSumCnt_append (cnt : Val → Nat) (vs₁ vs₂ : List Val) :
    listSumCnt cnt (vs₁ ++ vs₂) = listSumCnt cnt vs₁ + listSumCnt cnt vs₂ := by
  simp [listSumCnt, List.map_append, List.sum_append]

private theorem absSumCnt_append (cnt : Val → Nat) (As₁ As₂ : List RegionAbs) :
    absSumCnt cnt (As₁ ++ As₂) = absSumCnt cnt As₁ + absSumCnt cnt As₂ := by
  simp [absSumCnt, List.map_append, List.sum_append]

private theorem listSumCnt_set_eq (cnt : Val → Nat) {vs : List Val} {idx : Nat} {u : Val} (w : Val)
    (hget : vs[idx]? = some u) :
    cnt u ≤ listSumCnt cnt vs ∧
    listSumCnt cnt (vs.set idx w) + cnt u = listSumCnt cnt vs + cnt w := by
  induction vs generalizing idx with
  | nil => simp at hget
  | cons v vs ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp only [listSumCnt, List.set_cons_zero, List.map_cons, List.sum_cons]
      omega
    | succ idx =>
      simp only [List.getElem?_cons_succ] at hget
      obtain ⟨hle, heq⟩ := ih hget
      simp only [listSumCnt, List.set_cons_succ, List.map_cons, List.sum_cons] at hle heq ⊢
      omega

private theorem absSumCnt_cons (cnt : Val → Nat) (B : RegionAbs) (Bs : List RegionAbs) :
    absSumCnt cnt (B :: Bs) = listSumCnt cnt B.vals + absSumCnt cnt Bs := rfl

private theorem listSumCnt_cons (cnt : Val → Nat) (v : Val) (vs : List Val) :
    listSumCnt cnt (v :: vs) = cnt v + listSumCnt cnt vs := rfl

private theorem absSumCnt_updateAbsVals_eq (cnt : Val → Nat) {As : List RegionAbs}
    {absId : AbsId} {A : RegionAbs} (vals' : List Val)
    (hfind : As.find? (fun B => B.absId == absId) = some A)
    (huniq : As.countP (fun B => B.absId == absId) ≤ 1) :
    listSumCnt cnt A.vals ≤ absSumCnt cnt As ∧
    absSumCnt cnt (As.map (fun B => if B.absId == absId then { B with vals := vals' } else B)) +
      listSumCnt cnt A.vals = absSumCnt cnt As + listSumCnt cnt vals' := by
  induction As with
  | nil => simp at hfind
  | cons B Bs ih =>
    by_cases hEq : (B.absId == absId) = Bool.true
    · simp only [List.find?_cons, hEq] at hfind
      injection hfind with hAB; subst hAB
      simp only [List.countP_cons, hEq, ite_true] at huniq
      have hzero : Bs.countP (fun C => C.absId == absId) = 0 := by omega
      have hmap_id : Bs.map (fun C => if C.absId == absId then { C with vals := vals' } else C) = Bs := by
        apply list_map_eq_self
        intro C hC
        have hfalse : (C.absId == absId) = Bool.false :=
          Bool.eq_false_iff.mpr (List.countP_eq_zero.mp hzero C hC)
        simp [hfalse]
      simp only [List.map_cons, hEq, ite_true, hmap_id, absSumCnt_cons]
      omega
    · have hfalse : (B.absId == absId) = Bool.false := Bool.eq_false_iff.mpr hEq
      simp only [List.find?_cons, hfalse] at hfind
      simp only [List.countP_cons, hfalse, Bool.false_eq_true, ite_false] at huniq
      obtain ⟨hle, heq⟩ := ih hfind (by omega)
      simp only [List.map_cons, hfalse, Bool.false_eq_true, ite_false, absSumCnt_cons]
      omega

private theorem state_update_cnt_balance {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {Ω Ω' : State} {h : Hole} {u w : Val}
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω')
    (huniq : h.UniqueAbsIn Ω) :
    (h.insideAbs = Bool.false →
      ∃ id v₀ v₀', Ω id = some v₀ ∧ Ω' = Ω.set id v₀' ∧
        cnt u ≤ cnt v₀ ∧ cnt v₀' + cnt u = cnt v₀ + cnt w) ∧
    (h.insideAbs = Bool.true →
      Ω'.env = Ω.env ∧ cnt u ≤ absSumCnt cnt Ω.abs ∧
        absSumCnt cnt Ω'.abs + cnt u = absSumCnt cnt Ω.abs + cnt w) := by
  induction h generalizing u w Ω' with
  | id id =>
    simp only [State.lookup, State.update, Option.some.injEq] at hlook hupd
    subst hupd
    refine ⟨fun _ => ⟨id, u, w, hlook, rfl, Nat.le_refl _, by omega⟩,
      fun hc => by simp [Hole.insideAbs] at hc⟩
  | abs absId idx =>
    simp only [State.lookup, State.update] at hlook hupd
    cases hA : Ω.findAbs? absId with
    | none => rw [hA] at hlook; cases hlook
    | some A =>
      rw [hA] at hlook hupd
      have hlt : idx < A.vals.length := (List.getElem?_eq_some_iff.mp hlook).1
      simp only [hlt, ite_true, Option.some.injEq] at hupd
      subst hupd
      have huniqA : Ω.abs.countP (fun B => B.absId == absId) ≤ 1 := huniq
      obtain ⟨hle_set, heq_set⟩ := listSumCnt_set_eq cnt w hlook
      obtain ⟨hle_abs, heq_abs⟩ := absSumCnt_updateAbsVals_eq cnt (A.vals.set idx w) hA huniqA
      refine ⟨fun hc => by simp [Hole.insideAbs] at hc,
        fun _ => ⟨rfl, Nat.le_trans hle_set hle_abs, by simp only [State.updateAbsVals]; omega⟩⟩
  | step h δ ih =>
    have huniq_h : h.UniqueAbsIn Ω := huniq
    cases δ <;> simp only [State.lookup, State.update] at hlook hupd
    · -- `.fst`
      split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      injection hlook with hu; subst hu
      rw [hpair] at hupd
      obtain ⟨hfalse, htrue⟩ := ih hpair hupd huniq_h
      have hp := hadd.pair_add v₀ v₁
      have hp' := hadd.pair_add w v₁
      refine ⟨fun hn => ?_, fun hy => ?_⟩
      · obtain ⟨id, z₀, z₀', hz, hΩ', hle, heq⟩ := hfalse hn
        exact ⟨id, z₀, z₀', hz, hΩ', by omega, by omega⟩
      · obtain ⟨henv, hle, heq⟩ := htrue hy
        exact ⟨henv, by omega, by omega⟩
    · -- `.snd`
      split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      injection hlook with hu; subst hu
      rw [hpair] at hupd
      obtain ⟨hfalse, htrue⟩ := ih hpair hupd huniq_h
      have hp := hadd.pair_add v₀ v₁
      have hp' := hadd.pair_add v₀ w
      refine ⟨fun hn => ?_, fun hy => ?_⟩
      · obtain ⟨id, z₀, z₀', hz, hΩ', hle, heq⟩ := hfalse hn
        exact ⟨id, z₀, z₀', hz, hΩ', by omega, by omega⟩
      · obtain ⟨henv, hle, heq⟩ := htrue hy
        exact ⟨henv, by omega, by omega⟩
    · -- `.left`
      split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft
      injection hlook with hu; subst hu
      rw [hleft] at hupd
      obtain ⟨hfalse, htrue⟩ := ih hleft hupd huniq_h
      have hl := hadd.left_eq v₀ τ₁
      have hl' := hadd.left_eq w τ₁
      refine ⟨fun hn => ?_, fun hy => ?_⟩
      · obtain ⟨id, z₀, z₀', hz, hΩ', hle, heq⟩ := hfalse hn
        exact ⟨id, z₀, z₀', hz, hΩ', by omega, by omega⟩
      · obtain ⟨henv, hle, heq⟩ := htrue hy
        exact ⟨henv, by omega, by omega⟩
    · -- `.right`
      split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright
      injection hlook with hu; subst hu
      rw [hright] at hupd
      obtain ⟨hfalse, htrue⟩ := ih hright hupd huniq_h
      have hr := hadd.right_eq v₀ τ₀
      have hr' := hadd.right_eq w τ₀
      refine ⟨fun hn => ?_, fun hy => ?_⟩
      · obtain ⟨id, z₀, z₀', hz, hΩ', hle, heq⟩ := hfalse hn
        exact ⟨id, z₀, z₀', hz, hΩ', by omega, by omega⟩
      · obtain ⟨henv, hle, heq⟩ := htrue hy
        exact ⟨henv, by omega, by omega⟩
    · -- `.borrowMut`
      split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor
      injection hlook with hu; subst hu
      rw [hbor] at hupd
      obtain ⟨hfalse, htrue⟩ := ih hbor hupd huniq_h
      have hbge := hadd.borrowMut_ge ℓ v₀
      have hbd := hadd.borrowMut_diff ℓ v₀ w
      refine ⟨fun hn => ?_, fun hy => ?_⟩
      · obtain ⟨id, z₀, z₀', hz, hΩ', hle, heq⟩ := hfalse hn
        exact ⟨id, z₀, z₀', hz, hΩ', by omega, by omega⟩
      · obtain ⟨henv, hle, heq⟩ := htrue hy
        exact ⟨henv, by omega, by omega⟩
    · -- `.loanShr`
      split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan
      injection hlook with hu; subst hu
      rw [hloan] at hupd
      obtain ⟨hfalse, htrue⟩ := ih hloan hupd huniq_h
      have hls := hadd.loanShr_eq ℓ v₀
      have hls' := hadd.loanShr_eq ℓ w
      refine ⟨fun hn => ?_, fun hy => ?_⟩
      · obtain ⟨id, z₀, z₀', hz, hΩ', hle, heq⟩ := hfalse hn
        exact ⟨id, z₀, z₀', hz, hΩ', by omega, by omega⟩
      · obtain ⟨henv, hle, heq⟩ := htrue hy
        exact ⟨henv, by omega, by omega⟩

private theorem AtMostOneOf.of_zero {cnt : Val → Nat} {Ω : State} (hz : IsZeroOf cnt Ω) :
    AtMostOneOf cnt Ω := by
  have hz2 := hz.2
  refine ⟨fun id v h => by have := hz.1 id v h; omega,
    fun _ id₂ _ v₂ _ _ h₂ _ => hz.1 id₂ v₂ h₂,
    by omega,
    fun ⟨_, ha⟩ => by omega⟩

private theorem AtMostOneOf.of_zero_set {cnt : Val → Nat} {Ω : State} (hz : IsZeroOf cnt Ω)
    (id : Ident) {w : Val} (hw : cnt w ≤ 1) :
    AtMostOneOf cnt (Ω.set id w) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro id' v hget
    by_cases heq : id' = id
    · subst heq; rw [State.set_self] at hget; injection hget with hv; subst hv; exact hw
    · rw [State.set_ne Ω w heq] at hget; have := hz.1 id' v hget; omega
  · intro id₁ id₂ v₁ v₂ hne h₁ h₂ hpos₁
    by_cases heq₁ : id₁ = id
    · subst heq₁
      rw [State.set_ne Ω w hne.symm] at h₂
      exact hz.1 id₂ v₂ h₂
    · rw [State.set_ne Ω w heq₁] at h₁
      have := hz.1 id₁ v₁ h₁; omega
  · simp [hz.2]
  · rintro ⟨_, ha⟩; simp [hz.2] at ha

private theorem AtMostOneOf.of_zero_pushAbs {cnt : Val → Nat} {Ω : State} (hz : IsZeroOf cnt Ω)
    {A : RegionAbs} (hA : listSumCnt cnt A.vals ≤ 1) :
    AtMostOneOf cnt (Ω.pushAbs A) := by
  have habs : absSumCnt cnt (Ω.pushAbs A).abs ≤ 1 := by
    simp only [State.pushAbs, absSumCnt_append, hz.2]
    simpa [absSumCnt] using hA
  refine ⟨fun id v h => by have := hz.1 id v h; omega,
    fun _ id₂ _ v₂ _ _ h₂ _ => hz.1 id₂ v₂ h₂,
    habs,
    fun ⟨⟨id, v, hget, hp⟩, _⟩ => by have := hz.1 id v hget; omega⟩

private theorem AtMostOneOf.of_zero_update {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {Ω Ω' : State} {h : Hole} {u w : Val}
    (hz : IsZeroOf cnt Ω)
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω')
    (huniq : h.UniqueAbsIn Ω)
    (hw : cnt w ≤ 1) :
    AtMostOneOf cnt Ω' := by
  obtain ⟨hfalse, htrue⟩ := state_update_cnt_balance hadd hlook hupd huniq
  cases hin : h.insideAbs with
  | false =>
    obtain ⟨id, v₀, v₀', hv₀, rfl, hle, heq⟩ := hfalse hin
    have hv₀_z : cnt v₀ = 0 := hz.1 id v₀ hv₀
    exact AtMostOneOf.of_zero_set hz id (by omega)
  | true =>
    obtain ⟨henv, hle, heq⟩ := htrue hin
    have habs_z : absSumCnt cnt Ω.abs = 0 := hz.2
    have hget_eq : ∀ id, Ω' id = Ω id := fun id => by simp [State.get?, henv]
    refine ⟨fun id v hg => by rw [hget_eq] at hg; have := hz.1 id v hg; omega,
      fun _ id₂ _ v₂ _ _ h₂ _ => by rw [hget_eq] at h₂; exact hz.1 id₂ v₂ h₂,
      by omega,
      fun ⟨⟨id, v, hg, hp⟩, _⟩ => by rw [hget_eq] at hg; have := hz.1 id v hg; omega⟩

private theorem AtMostOneOf.of_set_zero {cnt : Val → Nat} {Ω : State}
    (hamo : AtMostOneOf cnt Ω) {id : Ident} (hnone : Ω id = none) {w : Val} (hw : cnt w = 0) :
    AtMostOneOf cnt (Ω.set id w) := by
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  refine ⟨?_, ?_, habs, ?_⟩
  · intro id' v hg
    by_cases heq : id' = id
    · subst heq; rw [State.set_self] at hg; injection hg with hv; subst hv; omega
    · rw [State.set_ne Ω w heq] at hg; exact hcnt id' v hg
  · intro id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁
    by_cases heq₁ : id₁ = id
    · subst heq₁; rw [State.set_self] at h₁; injection h₁ with hv; subst hv; omega
    · rw [State.set_ne Ω w heq₁] at h₁
      by_cases heq₂ : id₂ = id
      · subst heq₂; rw [State.set_self] at h₂; injection h₂ with hv; subst hv; exact hw
      · rw [State.set_ne Ω w heq₂] at h₂
        exact hpair id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁
  · rintro ⟨⟨id', v, hg, hp⟩, ha⟩
    by_cases heq : id' = id
    · subst heq; rw [State.set_self] at hg; injection hg with hv; subst hv; omega
    · rw [State.set_ne Ω w heq] at hg
      exact hcross ⟨⟨id', v, hg, hp⟩, ha⟩

private theorem AtMostOneOf.of_pushAbs_zero {cnt : Val → Nat} {Ω : State}
    (hamo : AtMostOneOf cnt Ω) {A : RegionAbs} (hA : listSumCnt cnt A.vals = 0) :
    AtMostOneOf cnt (Ω.pushAbs A) := by
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  have habs_eq : absSumCnt cnt (Ω.pushAbs A).abs = absSumCnt cnt Ω.abs := by
    simp [State.pushAbs, absSumCnt, hA]
  exact ⟨hcnt, hpair, by omega, fun ⟨he, ha⟩ => hcross ⟨he, by omega⟩⟩

private theorem AtMostOneOf.of_update_le {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {Ω Ω' : State} {h : Hole} {u w : Val}
    (hamo : AtMostOneOf cnt Ω)
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω')
    (huniq : h.UniqueAbsIn Ω)
    (hle_w : cnt w ≤ cnt u) :
    AtMostOneOf cnt Ω' := by
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  obtain ⟨hfalse, htrue⟩ := state_update_cnt_balance hadd hlook hupd huniq
  cases hin : h.insideAbs with
  | false =>
    obtain ⟨id₀, v₀, v₀', hv₀, rfl, hle_u, heq⟩ := hfalse hin
    have hv₀_le : cnt v₀ ≤ 1 := hcnt id₀ v₀ hv₀
    have hv₀'_le : cnt v₀' ≤ cnt v₀ := by omega
    refine ⟨?_, ?_, habs, ?_⟩
    · intro id' v hg
      by_cases heq_id : id' = id₀
      · subst heq_id; rw [State.set_self] at hg; injection hg with hv; subst hv; omega
      · rw [State.set_ne Ω v₀' heq_id] at hg; exact hcnt id' v hg
    · intro id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁
      by_cases heq₁ : id₁ = id₀
      · subst heq₁
        rw [State.set_self] at h₁; injection h₁ with hv₁; subst hv₁
        rw [State.set_ne Ω v₀' hne.symm] at h₂
        exact hpair id₁ id₂ v₀ v₂ hne hv₀ h₂ (by omega)
      · rw [State.set_ne Ω v₀' heq₁] at h₁
        by_cases heq₂ : id₂ = id₀
        · subst heq₂
          rw [State.set_self] at h₂; injection h₂ with hv₂; subst hv₂
          have hz₀ := hpair id₁ id₂ v₁ v₀ hne h₁ hv₀ hp₁
          omega
        · rw [State.set_ne Ω v₀' heq₂] at h₂
          exact hpair id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁
    · rintro ⟨⟨id', v, hg, hp⟩, ha⟩
      by_cases heq_id : id' = id₀
      · subst heq_id; rw [State.set_self] at hg; injection hg with hv; subst hv
        exact hcross ⟨⟨id', v₀, hv₀, by omega⟩, ha⟩
      · rw [State.set_ne Ω v₀' heq_id] at hg
        exact hcross ⟨⟨id', v, hg, hp⟩, ha⟩
  | true =>
    obtain ⟨henv, hle_u, heq⟩ := htrue hin
    have hget_eq : ∀ id, Ω' id = Ω id := fun id => by simp [State.get?, henv]
    have habs'_le : absSumCnt cnt Ω'.abs ≤ absSumCnt cnt Ω.abs := by omega
    refine ⟨fun id v hg => hcnt id v (by rwa [← hget_eq]),
      fun id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁ =>
        hpair id₁ id₂ v₁ v₂ hne (by rwa [← hget_eq]) (by rwa [← hget_eq]) hp₁,
      by omega,
      fun ⟨⟨id, v, hg, hp⟩, ha⟩ => hcross ⟨⟨id, v, by rwa [← hget_eq], hp⟩, by omega⟩⟩

private theorem AtMostOneOf.zero_of_update_pos {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {Ω Ω' : State} {h : Hole} {u w : Val}
    (hamo : AtMostOneOf cnt Ω)
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω')
    (huniq : h.UniqueAbsIn Ω)
    (hpos : 1 ≤ cnt u)
    (hw : cnt w = 0) :
    cnt u = 1 ∧ IsZeroOf cnt Ω' := by
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  obtain ⟨hfalse, htrue⟩ := state_update_cnt_balance hadd hlook hupd huniq
  cases hin : h.insideAbs with
  | false =>
    obtain ⟨id, v₀, v₀', hv₀, rfl, hle_u, heq⟩ := hfalse hin
    have hv₀_le : cnt v₀ ≤ 1 := hcnt id v₀ hv₀
    have hu1 : cnt u = 1 := by omega
    have hv₀'_z : cnt v₀' = 0 := by omega
    refine ⟨hu1, ?_, ?_⟩
    · intro id' v hg
      by_cases heq_id : id' = id
      · subst heq_id; rw [State.set_self] at hg; injection hg with hv; subst hv; exact hv₀'_z
      · rw [State.set_ne Ω v₀' heq_id] at hg
        exact hpair id id' v₀ v (Ne.symm heq_id) hv₀ hg (by omega)
    · simp only [State.set_abs]
      cases hc : absSumCnt cnt Ω.abs with
      | zero => rfl
      | succ n => exfalso; exact hcross ⟨⟨id, v₀, hv₀, by omega⟩, by omega⟩
  | true =>
    obtain ⟨henv, hle_u, heq⟩ := htrue hin
    have hu1 : cnt u = 1 := by omega
    have habs'_z : absSumCnt cnt Ω'.abs = 0 := by omega
    have hget_eq : ∀ id, Ω' id = Ω id := fun id => by simp [State.get?, henv]
    refine ⟨hu1, ?_, habs'_z⟩
    intro id v hg
    rw [hget_eq] at hg
    cases hc : cnt v with
    | zero => rfl
    | succ n => exfalso; exact hcross ⟨⟨id, v, hg, by omega⟩, by omega⟩

private theorem AtMostOneOf.of_move_to_set {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {Ω Ω₁ : State} {h : Hole} {u w_h w_id : Val} {id : Ident}
    (hamo : AtMostOneOf cnt Ω)
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w_h = some Ω₁)
    (huniq : h.UniqueAbsIn Ω)
    (hw_h : cnt w_h = 0)
    (hnone : Ω₁ id = none)
    (hw_id : cnt w_id ≤ cnt u) :
    AtMostOneOf cnt (Ω₁.set id w_id) := by
  cases hcu : cnt u with
  | zero =>
    have h₁ := hamo.of_update_le hadd hlook hupd huniq (by omega)
    exact h₁.of_set_zero hnone (by omega)
  | succ n =>
    obtain ⟨hu1, hz₁⟩ := hamo.zero_of_update_pos hadd hlook hupd huniq (by omega) hw_h
    exact AtMostOneOf.of_zero_set hz₁ id (by omega)

private theorem AtMostOneOf.of_move_to_pushAbs {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {Ω Ω₁ : State} {h : Hole} {u w_h : Val} {A : RegionAbs}
    (hamo : AtMostOneOf cnt Ω)
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w_h = some Ω₁)
    (huniq : h.UniqueAbsIn Ω)
    (hw_h : cnt w_h = 0)
    (hA : listSumCnt cnt A.vals ≤ cnt u) :
    AtMostOneOf cnt (Ω₁.pushAbs A) := by
  cases hcu : cnt u with
  | zero =>
    have h₁ := hamo.of_update_le hadd hlook hupd huniq (by omega)
    exact h₁.of_pushAbs_zero (by omega)
  | succ n =>
    obtain ⟨hu1, hz₁⟩ := hamo.zero_of_update_pos hadd hlook hupd huniq (by omega) hw_h
    exact AtMostOneOf.of_zero_pushAbs hz₁ (by omega)

private theorem AtMostOneOf.of_erase_pushAbsList {cnt : Val → Nat}
    {Ω : State} {id : Ident} {u : Val} {As : List RegionAbs}
    (hamo : AtMostOneOf cnt Ω)
    (hlook : Ω id = some u)
    (hAs : absSumCnt cnt As ≤ cnt u) :
    AtMostOneOf cnt ((Ω.erase id).pushAbsList As) := by
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  have hu_le : cnt u ≤ 1 := hcnt id u hlook
  cases hcu : cnt u with
  | zero =>
    have hAs_z : absSumCnt cnt As = 0 := by omega
    have habs_eq : absSumCnt cnt ((Ω.erase id).pushAbsList As).abs = absSumCnt cnt Ω.abs := by
      simp [State.pushAbsList, State.erase, absSumCnt_append, hAs_z]
    refine ⟨?_, ?_, by omega, ?_⟩
    · intro id' v hg
      simp only [State.pushAbsList_apply, State.erase_apply] at hg
      by_cases heq : id' == id
      · simp [heq] at hg
      · simp only [heq, Bool.false_eq_true, ite_false] at hg
        exact hcnt id' v hg
    · intro id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁
      simp only [State.pushAbsList_apply, State.erase_apply] at h₁ h₂
      by_cases heq₁ : id₁ == id
      · simp [heq₁] at h₁
      · by_cases heq₂ : id₂ == id
        · simp [heq₂] at h₂
        · simp only [heq₁, heq₂, Bool.false_eq_true, ite_false] at h₁ h₂
          exact hpair id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁
    · rintro ⟨⟨id', v, hg, hp⟩, ha⟩
      simp only [State.pushAbsList_apply, State.erase_apply] at hg
      by_cases heq : id' == id
      · simp [heq] at hg
      · simp only [heq, Bool.false_eq_true, ite_false] at hg
        exact hcross ⟨⟨id', v, hg, hp⟩, by omega⟩
  | succ n =>
    have habs_z : absSumCnt cnt Ω.abs = 0 := by
      cases hc : absSumCnt cnt Ω.abs with
      | zero => rfl
      | succ m => exfalso; exact hcross ⟨⟨id, u, hlook, by omega⟩, by omega⟩
    have henv_z : ∀ id' v, ((Ω.erase id).pushAbsList As) id' = some v → cnt v = 0 := by
      intro id' v hg
      simp only [State.pushAbsList_apply, State.erase_apply] at hg
      by_cases heq : id' == id
      · simp [heq] at hg
      · simp only [heq, Bool.false_eq_true, ite_false] at hg
        have hne_id : id ≠ id' := fun e => by subst e; simp at heq
        exact hpair id id' u v hne_id hlook hg (by omega)
    have habs_le : absSumCnt cnt ((Ω.erase id).pushAbsList As).abs ≤ 1 := by
      simp only [State.pushAbsList, State.erase, absSumCnt_append, habs_z]
      omega
    refine ⟨fun id' v hg => by have := henv_z id' v hg; omega,
      fun _ id₂ _ v₂ _ _ h₂ _ => henv_z id₂ v₂ h₂,
      habs_le,
      fun ⟨⟨id', v, hg, hp⟩, _⟩ => by have := henv_z id' v hg; omega⟩

private theorem absSumCnt_removeAbs_le (cnt : Val → Nat) (As : List RegionAbs) (absId : AbsId) :
    absSumCnt cnt (As.filter (fun B => B.absId != absId)) ≤ absSumCnt cnt As := by
  induction As with
  | nil => simp [absSumCnt]
  | cons B Bs ih =>
    by_cases hB : (B.absId != absId) = Bool.true
    · simp only [List.filter_cons, hB, ite_true, absSumCnt_cons]; omega
    · have hf : (B.absId != absId) = Bool.false := Bool.eq_false_iff.mpr hB
      simp only [List.filter_cons, hf, Bool.false_eq_true, ite_false, absSumCnt_cons]; omega

private theorem absSumCnt_removeAbs_add_of_find (cnt : Val → Nat) {As : List RegionAbs}
    {absId : AbsId} {A : RegionAbs}
    (hfind : As.find? (fun B => B.absId == absId) = some A) :
    absSumCnt cnt (As.filter (fun B => B.absId != absId)) + listSumCnt cnt A.vals ≤ absSumCnt cnt As := by
  induction As with
  | nil => simp at hfind
  | cons B Bs ih =>
    by_cases hEq : (B.absId == absId) = Bool.true
    · simp only [List.find?_cons, hEq] at hfind
      injection hfind with hAB; subst hAB
      have hbne : (B.absId != absId) = Bool.false := by simp [bne, hEq]
      have hsub := absSumCnt_removeAbs_le cnt Bs absId
      simp only [List.filter_cons, hbne, Bool.false_eq_true, ite_false, absSumCnt_cons] at hsub ⊢
      omega
    · have hfalse : (B.absId == absId) = Bool.false := Bool.eq_false_iff.mpr hEq
      have hbne : (B.absId != absId) = Bool.true := by simp [bne, hfalse]
      simp only [List.find?_cons, hfalse] at hfind
      have hih := ih hfind
      simp only [List.filter_cons, hbne, ite_true, absSumCnt_cons] at hih ⊢
      omega

private theorem toAbs_absSumCnt_le {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    (hplain_empty : ∀ w : Val, w.hasNoLoansOrBorrows = Bool.true → cnt w ≤ cnt w)
    {v : Val} {As : List RegionAbs} (htoAbs : ToAbs v As)
    (hemp : ∀ w : Val, w.hasNoLoansOrBorrows = Bool.true → 0 ≤ cnt w) :
    absSumCnt cnt As ≤ cnt v := by
  let _ := hplain_empty; let _ := hemp
  have hflat : ∀ Xs : List RegionAbs, listSumCnt cnt (Xs.flatMap RegionAbs.vals) = absSumCnt cnt Xs := by
    intro Xs
    induction Xs with
    | nil => simp [listSumCnt, absSumCnt]
    | cons B Bs ihB =>
      simp only [List.flatMap_cons, listSumCnt_append, absSumCnt_cons, ihB]
  induction htoAbs with
  | empty _ => simp [absSumCnt]
  | plain absId regions _ => simp [absSumCnt, listSumCnt]
  | sumLeft _ ih => rw [hadd.left_eq]; exact ih
  | sumRight _ ih => rw [hadd.right_eq]; exact ih
  | pair _ _ _ ih_l ih_r =>
    rw [absSumCnt_append, hadd.pair_add]; omega
  | sharedBorrow _ _ ℓ => simp [absSumCnt, listSumCnt, hadd.borrowShr_zero]
  | sharedLoan _ _ ℓ w => simp [absSumCnt, listSumCnt, hadd.loanShr_eq]
  | mutLoan _ _ ℓ τ => simp [absSumCnt, listSumCnt]
  | @mutBorrow ℓ w As_in absId regions τ _ _ _ _ _ ih =>
    have hfl := hflat As_in
    have hign : cnt (.borrowMut ℓ (.ignored τ)) ≤ cnt (.borrowMut ℓ w) - cnt w := by
      have hd := hadd.borrowMut_diff ℓ w (.ignored τ)
      have hge := hadd.borrowMut_ge ℓ w
      rw [hadd.ignored_zero] at hd
      omega
    have hge := hadd.borrowMut_ge ℓ w
    have hcons : absSumCnt cnt [{ absId := absId, regions := regions, vals := .borrowMut ℓ (.ignored τ) :: As_in.flatMap RegionAbs.vals }] =
        cnt (.borrowMut ℓ (.ignored τ)) + listSumCnt cnt (As_in.flatMap RegionAbs.vals) := by
      simp [absSumCnt, listSumCnt]
    rw [hcons, hfl]
    omega

private theorem mergeAbs_listSumCnt_le (cnt : Val → Nat) {A₀ A₁ A : RegionAbs}
    (hmerge : MergeAbs A₀ A₁ A) :
    listSumCnt cnt A.vals ≤ listSumCnt cnt A₀.vals + listSumCnt cnt A₁.vals := by
  induction hmerge with
  | union B₀ B₁ _ => simp [listSumCnt_append]
  | @mutCancel B₀ B₁ B ℓ τ τ' pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ _ ih =>
    have h₀ : listSumCnt cnt B₀.vals = listSumCnt cnt pre₀ + cnt (.loanMut ℓ τ) + listSumCnt cnt suf₀ := by
      simp [hvals₀, listSumCnt, Nat.add_assoc]
    have h₁ : listSumCnt cnt B₁.vals = listSumCnt cnt pre₁ + cnt (.borrowMut ℓ (.ignored τ')) + listSumCnt cnt suf₁ := by
      simp [hvals₁, listSumCnt, Nat.add_assoc]
    have h₀' : listSumCnt cnt { B₀ with vals := pre₀ ++ suf₀ }.vals = listSumCnt cnt pre₀ + listSumCnt cnt suf₀ :=
      listSumCnt_append cnt pre₀ suf₀
    have h₁' : listSumCnt cnt { B₁ with vals := pre₁ ++ suf₁ }.vals = listSumCnt cnt pre₁ + listSumCnt cnt suf₁ :=
      listSumCnt_append cnt pre₁ suf₁
    omega
  | @sharedCancel B₀ B₁ B ℓ v pre₁ suf₁ _ hvals₁ _ ih =>
    have h₁ : listSumCnt cnt B₁.vals = listSumCnt cnt pre₁ + cnt (.borrowShr ℓ) + listSumCnt cnt suf₁ := by
      simp [hvals₁, listSumCnt, Nat.add_assoc]
    have h₁' : listSumCnt cnt { B₁ with vals := pre₁ ++ suf₁ }.vals = listSumCnt cnt pre₁ + listSumCnt cnt suf₁ :=
      listSumCnt_append cnt pre₁ suf₁
    omega

private theorem IsZeroOf.of_update_zero {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {Ω Ω' : State} {h : Hole} {u w : Val}
    (hz : IsZeroOf cnt Ω)
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω')
    (huniq : h.UniqueAbsIn Ω)
    (hw : cnt w = 0) :
    IsZeroOf cnt Ω' := by
  obtain ⟨hfalse, htrue⟩ := state_update_cnt_balance hadd hlook hupd huniq
  cases hin : h.insideAbs with
  | false =>
    obtain ⟨id, v₀, v₀', hv₀, rfl, hle, heq⟩ := hfalse hin
    have hv₀_z := hz.1 id v₀ hv₀
    refine ⟨fun id' z hg => ?_, hz.2⟩
    by_cases he : id' = id
    · subst he; rw [State.set_self] at hg; injection hg with hz'; subst hz'; omega
    · rw [State.set_ne _ _ he] at hg; exact hz.1 id' z hg
  | true =>
    obtain ⟨henv, hle, heq⟩ := htrue hin
    have habs_z := hz.2
    exact ⟨fun id' z hg => hz.1 id' z (by simpa [State.get?, henv] using hg), by omega⟩

private theorem rewriteBorrowShr_preserves_isZeroOf {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State} (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁)
    (hz : IsZeroOf cnt Ω₀) : IsZeroOf cnt Ω₁ := by
  induction hrew with
  | refl => exact hz
  | step _ hlook hupd huniq ih =>
    exact ih.of_update_zero hadd hlook hupd huniq (hadd.borrowShr_zero ℓ₁)

private theorem rewriteBorrowShrRes_preserves_isZeroOf {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State} (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁)
    (hz : IsZeroOf cnt Ω₀) : IsZeroOf cnt Ω₁ := by
  induction hrew with
  | refl => exact hz
  | stepShr _ hlook hupd huniq ih =>
    exact ih.of_update_zero hadd hlook hupd huniq (hadd.borrowShr_zero ℓ₁)
  | stepRes _ hlook hupd huniq ih =>
    exact ih.of_update_zero hadd hlook hupd huniq (hadd.borrowRes_zero ℓ₁)

private theorem rewriteBorrowShr_preserves_atMostOneOf {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State} (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁)
    (hamo : AtMostOneOf cnt Ω₀) : AtMostOneOf cnt Ω₁ := by
  induction hrew with
  | refl => exact hamo
  | step _ hlook hupd huniq ih =>
    exact ih.of_update_le hadd hlook hupd huniq
      (by rw [hadd.borrowShr_zero, hadd.borrowShr_zero]; exact Nat.le_refl 0)

private theorem rewriteBorrowShrRes_preserves_atMostOneOf {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State} (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁)
    (hamo : AtMostOneOf cnt Ω₀) : AtMostOneOf cnt Ω₁ := by
  induction hrew with
  | refl => exact hamo
  | stepShr _ hlook hupd huniq ih =>
    exact ih.of_update_le hadd hlook hupd huniq
      (by rw [hadd.borrowShr_zero, hadd.borrowShr_zero]; exact Nat.le_refl 0)
  | stepRes _ hlook hupd huniq ih =>
    exact ih.of_update_le hadd hlook hupd huniq
      (by rw [hadd.borrowRes_zero, hadd.borrowRes_zero]; exact Nat.le_refl 0)

private theorem sharedReborrowVal_countLoanMut_zero {Ω : State} {v v_k v_f : Val}
    (hpart : SharedReborrowVal Ω v v_k v_f) (ℓ : Loan) :
    v.countLoanMut ℓ = 0 ∧ v_k.countLoanMut ℓ = 0 ∧ v_f.countLoanMut ℓ = 0 := by
  induction hpart with
  | lit _ | borrowShr _ => simp [Val.countLoanMut]
  | @sym w _ _ hplain _ _ _ =>
    have hf : w.containsLoanMut ℓ = Bool.false := by
      cases hc : w.containsLoanMut ℓ with
      | false => rfl
      | true =>
        have hl := Val.containsLoan_of_containsLoanMut hc
        rw [Val.containsLoan_false_of_isPlainVal hplain ℓ] at hl; cases hl
    have hz : w.countLoanMut ℓ = 0 := by
      cases hc : w.countLoanMut ℓ with
      | zero => rfl
      | succ n =>
        have ht := (Val.containsLoanMut_iff_countLoanMut_pos (v := w) (ℓ := ℓ)).mpr (by omega)
        rw [hf] at ht; cases ht
    exact ⟨hz, hz, rfl⟩
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih | loanShr_fresh _ ih =>
    simpa [Val.countLoanMut] using ih
  | pair _ _ _ ih₁ ih₂ =>
    simp only [Val.countLoanMut]
    omega

private theorem sharedReborrowVal_countSym {Ω : State} {v v_k v_f : Val}
    (hpart : SharedReborrowVal Ω v v_k v_f) (σ : SymId) :
    v_k.countSym σ = v.countSym σ ∧
    v_f.countSym σ ≤ 1 ∧
    (1 ≤ v_f.countSym σ → Ω.FreshSym σ) := by
  induction hpart with
  | lit _ | borrowShr _ =>
    refine ⟨rfl, by simp [Val.countSym], fun h => by simp [Val.countSym] at h⟩
  | @sym w σ' τ _ hfresh _ _ =>
    refine ⟨rfl, ?_, ?_⟩
    · simp only [Val.countSym]; split <;> omega
    · intro hpos
      simp only [Val.countSym] at hpos
      by_cases hEq : σ == σ'
      · rw [eq_of_beq hEq]; exact hfresh
      · simp [hEq] at hpos
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih | loanShr_fresh _ ih =>
    simpa [Val.countSym] using ih
  | @pair a a_k a_f b b_k b_f _ _ hdisj ih₁ ih₂ =>
    rcases ih₁ with ⟨hk₁, hf₁, hfr₁⟩
    rcases ih₂ with ⟨hk₂, hf₂, hfr₂⟩
    have hdisj_cnt : a_f.countSym σ = 0 ∨ b_f.countSym σ = 0 := by
      rcases hdisj σ with ha | hb
      · left
        cases hc : a_f.countSym σ with
        | zero => rfl
        | succ n =>
          have ht := (Val.containsSym_iff_countSym_pos (v := a_f) (σ := σ)).mpr (by omega)
          rw [ha] at ht; cases ht
      · right
        cases hc : b_f.countSym σ with
        | zero => rfl
        | succ n =>
          have ht := (Val.containsSym_iff_countSym_pos (v := b_f) (σ := σ)).mpr (by omega)
          rw [hb] at ht; cases ht
    refine ⟨by simp [Val.countSym, hk₁, hk₂], ?_, ?_⟩
    · simp only [Val.countSym]; omega
    · intro hpos
      simp only [Val.countSym] at hpos
      by_cases hp₁ : 1 ≤ a_f.countSym σ
      · exact hfr₁ hp₁
      · exact hfr₂ (by omega)

private theorem isZeroOf_countSym_of_freshSym {Ω : State} {σ : SymId} (hf : Ω.FreshSym σ) :
    IsZeroOf (Val.countSym σ) Ω := by
  refine ⟨?_, ?_⟩
  · intro id v hg
    cases hc : v.countSym σ with
    | zero => rfl
    | succ n =>
      exfalso
      exact hf (Or.inl ⟨id, v, hg, (Val.containsSym_iff_countSym_pos (v := v) (σ := σ)).mpr (by omega)⟩)
  · simp only [absSumCnt]
    rw [list_sum_eq_zero_iff]
    intro x hx
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hx
    cases hc : listSumCnt (Val.countSym σ) A.vals with
    | zero => rfl
    | succ n =>
      exfalso
      have hcon : A.containsSym σ = Bool.true :=
        (RegionAbs.containsSym_iff_countSym_pos (A := A) (σ := σ)).mpr
          (by change 1 ≤ listSumCnt (Val.countSym σ) A.vals; omega)
      exact hf (Or.inr ⟨A, hA, hcon⟩)

private theorem isZeroOf_countLoanMut_of_freshLoan {Ω : State} {ℓ : Loan} (hf : Ω.FreshLoan ℓ) :
    IsZeroOf (Val.countLoanMut ℓ) Ω := by
  refine ⟨?_, ?_⟩
  · intro id v hg
    cases hc : v.countLoanMut ℓ with
    | zero => rfl
    | succ n =>
      exfalso
      exact hf (State.containsLoan_of_containsLoanMut
        (Or.inl ⟨id, v, hg, (Val.containsLoanMut_iff_countLoanMut_pos (v := v) (ℓ := ℓ)).mpr (by omega)⟩))
  · simp only [absSumCnt]
    rw [list_sum_eq_zero_iff]
    intro x hx
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hx
    cases hc : listSumCnt (Val.countLoanMut ℓ) A.vals with
    | zero => rfl
    | succ n =>
      exfalso
      have hcon : A.containsLoanMut ℓ = Bool.true :=
        (RegionAbs.containsLoanMut_iff_countLoanMut_pos (A := A) (ℓ := ℓ)).mpr
          (by change 1 ≤ listSumCnt (Val.countLoanMut ℓ) A.vals; omega)
      exact hf (State.containsLoan_of_containsLoanMut (Or.inr ⟨A, hA, hcon⟩))

/-- Every concrete `LLBC` state trivially satisfies `State.UniqueSym`. -/
theorem State.isConcrete.uniqueSym {Ω : State} (hconc : Ω.isConcrete) : Ω.UniqueSym := by
  intro σ
  rw [atMostOneSym_iff]
  apply AtMostOneOf.of_zero
  apply isZeroOf_countSym_of_freshSym
  rintro (⟨id, v, hg, hcon⟩ | ⟨A, hA, _⟩)
  · rw [Val.containsSym_eq_false_of_isConcrete (hconc.2 id v hg) σ] at hcon
    cases hcon
  · rw [hconc.1] at hA; cases hA

private theorem val_countSym_substLoan (ℓ_new ℓ_old : Loan) (v : Val) (σ : SymId) :
    (v.substLoan ℓ_new ℓ_old).countSym σ = v.countSym σ := by
  induction v <;> simp_all [Val.substLoan, Val.countSym]

private theorem val_countLoanMut_substLoan (ℓ_new ℓ_old : Loan) (v : Val) (ℓ : Loan) :
    (v.substLoan ℓ_new ℓ_old).countLoanMut ℓ =
      if ℓ == ℓ_new then
        (if ℓ_old == ℓ_new then v.countLoanMut ℓ_new else v.countLoanMut ℓ_new + v.countLoanMut ℓ_old)
      else if ℓ == ℓ_old then 0
      else v.countLoanMut ℓ := by
  induction v with
  | loanMut ℓ' τ =>
    simp only [Val.substLoan, Val.countLoanMut]
    by_cases h₁ : ℓ' = ℓ_old
    · subst h₁
      by_cases h₂ : ℓ = ℓ_new
      · subst h₂
        by_cases h₃ : ℓ' = ℓ
        · subst h₃; simp
        · simp [beq_false_of_ne h₃, beq_false_of_ne (Ne.symm h₃)]
      · by_cases h₃ : ℓ = ℓ'
        · subst h₃; simp [h₂]
        · simp [h₂, h₃]
    · simp only [beq_false_of_ne h₁, Bool.false_eq_true, ite_false]
      by_cases h₂ : ℓ = ℓ_new
      · subst h₂
        by_cases h₃ : ℓ_old = ℓ
        · subst h₃; simp
        · simp [beq_false_of_ne h₃, beq_false_of_ne (Ne.symm h₁)]
      · by_cases h₃ : ℓ = ℓ_old
        · subst h₃; simp [h₂, beq_false_of_ne (Ne.symm h₁)]
        · simp [h₂, h₃]
  | lit _ | bot _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
    simp [Val.substLoan, Val.countLoanMut]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [Val.substLoan, Val.countLoanMut] using ih
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.substLoan, Val.countLoanMut, ih₀, ih₁]
    split <;> try split
    all_goals omega

private theorem atMostOneOf_mergeAbs {cnt : Val → Nat} {Ω_l : State} {A₀ A₁ A : RegionAbs}
    (hamo : AtMostOneOf cnt Ω_l)
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀)
    (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId)
    (hmerge : MergeAbs A₀ A₁ A) :
    AtMostOneOf cnt (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) := by
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  have hA₁_rem : (Ω_l.removeAbs A₀.absId).findAbs? A₁.absId = some A₁ := by
    rw [State.findAbs?_removeAbs_ne Ω_l hne.symm, hA₁]
  have hb₀ := absSumCnt_removeAbs_add_of_find cnt hA₀
  have hb₁ := absSumCnt_removeAbs_add_of_find cnt (As := (Ω_l.removeAbs A₀.absId).abs) hA₁_rem
  have hm := mergeAbs_listSumCnt_le cnt hmerge
  have hsingle : absSumCnt cnt [A] = listSumCnt cnt A.vals := by simp [absSumCnt]
  have habs_le : absSumCnt cnt (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).abs ≤
      absSumCnt cnt Ω_l.abs := by
    simp only [State.pushAbs, absSumCnt_append, hsingle]
    simp only [State.removeAbs] at hb₀ hb₁ ⊢
    omega
  refine ⟨hcnt, hpair, by omega, fun ⟨he, ha⟩ => hcross ⟨he, by omega⟩⟩

/-- `StateRel` preserves `State.UniqueSym` across all 22 constructors. -/
theorem StateRel.preserves_uniqueSym {Ω_l Ω_r : State}
    (hrel : StateRel Ω_l Ω_r) (huniqSym : Ω_l.UniqueSym) : Ω_r.UniqueSym := by
  induction hrel with
  | refl _ => exact huniqSym
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ huniqSym)
  | @toSymbolic Ω_l Ω_r h v σ τ hlook _ hfresh hupd _ _ huniq =>
    intro σ'
    rw [atMostOneSym_iff]
    have hamo := (atMostOneSym_iff).mp (huniqSym σ')
    have hadd := valStepAdditive_countSym σ'
    by_cases hEq : σ' = σ
    · subst hEq
      exact AtMostOneOf.of_zero_update hadd (isZeroOf_countSym_of_freshSym hfresh)
        hlook hupd huniq (by simp [Val.countSym])
    · have hzero : (Val.sym σ τ).countSym σ' = 0 := by simp [Val.countSym, hEq]
      exact hamo.of_update_le hadd hlook hupd huniq (by omega)
  | moveValue hlook _ _ hnotInAbs hupd hfresh _ =>
    intro σ'
    rw [atMostOneSym_iff]
    exact ((atMostOneSym_iff).mp (huniqSym σ')).of_move_to_set (valStepAdditive_countSym σ')
      hlook hupd (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs) rfl hfresh (Nat.le_refl _)
  | toAbs hlook htoAbs _ _ =>
    intro σ'
    rw [atMostOneSym_iff]
    exact ((atMostOneSym_iff).mp (huniqSym σ')).of_erase_pushAbsList hlook
      (toAbs_absSumCnt_le (valStepAdditive_countSym σ') (fun _ _ => Nat.le_refl _) htoAbs (fun _ _ => Nat.zero_le _))
  | mergeAbs hA₀ hA₁ hne hmerge _ _ _ _ _ =>
    intro σ'
    rw [atMostOneSym_iff]
    exact atMostOneOf_mergeAbs ((atMostOneSym_iff).mp (huniqSym σ')) hA₀ hA₁ hne hmerge
  | @clearAbs Ω_l A _ _ _ =>
    intro σ'
    rw [atMostOneSym_iff]
    rcases (atMostOneSym_iff).mp (huniqSym σ') with ⟨hcnt, hpair, habs, hcross⟩
    have hle := absSumCnt_removeAbs_le (Val.countSym σ') Ω_l.abs A.absId
    exact ⟨hcnt, hpair, Nat.le_trans hle habs, fun ⟨he, ha⟩ => hcross ⟨he, Nat.le_trans ha hle⟩⟩
  | freshMutLoan hlook _ hupd hfreshAnon _ _ hnotInAbs =>
    intro σ'
    rw [atMostOneSym_iff]
    exact ((atMostOneSym_iff).mp (huniqSym σ')).of_move_to_set (valStepAdditive_countSym σ')
      hlook hupd (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs) rfl hfreshAnon (Nat.le_refl _)
  | freshSharedLoan hlook _ hupd _ huniq =>
    intro σ'
    rw [atMostOneSym_iff]
    exact ((atMostOneSym_iff).mp (huniqSym σ')).of_update_le (valStepAdditive_countSym σ')
      hlook hupd huniq (Nat.le_refl _)
  | reborrowMutBorrow hlook _ hupd hfreshAnon _ huniq =>
    intro σ'
    rw [atMostOneSym_iff]
    have h₁ := ((atMostOneSym_iff).mp (huniqSym σ')).of_update_le (valStepAdditive_countSym σ')
      hlook hupd huniq (Nat.le_refl _)
    exact h₁.of_set_zero hfreshAnon rfl
  | freshSharedBorrow _ hfreshAnon =>
    intro σ'
    rw [atMostOneSym_iff]
    exact ((atMostOneSym_iff).mp (huniqSym σ')).of_set_zero hfreshAnon rfl
  | @reborrowSharedLoan Ω_l Ω₁ Ω₂ h_loan ℓ₀ ℓ₁ v v_keep v_fresh absId regions hlook hpart _ _ hupd _ hrew _ _ _ huniq =>
    intro σ'
    rw [atMostOneSym_iff]
    have hadd := valStepAdditive_countSym σ'
    obtain ⟨hk, hf_le, hf_fr⟩ := sharedReborrowVal_countSym hpart σ'
    by_cases hpos : 1 ≤ v_fresh.countSym σ'
    · have hz := isZeroOf_countSym_of_freshSym (hf_fr hpos)
      have hv_z : v_keep.countSym σ' = 0 := by
        rw [hk]
        obtain ⟨hfalse, htrue⟩ := state_update_cnt_balance hadd hlook hupd huniq
        cases hin : h_loan.insideAbs with
        | false =>
          obtain ⟨id, v₀, _, hv₀, _, hle, _⟩ := hfalse hin
          have := hz.1 id v₀ hv₀; simp [Val.countSym] at hle; omega
        | true =>
          obtain ⟨_, hle, _⟩ := htrue hin
          have := hz.2; simp [Val.countSym] at hle; omega
      have h₁ := AtMostOneOf.of_zero_update hadd hz hlook hupd huniq (by simpa [Val.countSym] using hf_le)
      have h₂ := rewriteBorrowShrRes_preserves_atMostOneOf hadd hrew h₁
      exact h₂.of_pushAbs_zero (by simp [listSumCnt, Val.countSym, hv_z])
    · have hvf_z : v_fresh.countSym σ' = 0 := by omega
      have hamo₀ := (atMostOneSym_iff).mp (huniqSym σ')
      cases hcv : (Val.loanShr ℓ₀ v).countSym σ' with
      | zero =>
        have h₁ := hamo₀.of_update_le hadd hlook hupd huniq (by simp [Val.countSym, hvf_z])
        have h₂ := rewriteBorrowShrRes_preserves_atMostOneOf hadd hrew h₁
        simp only [Val.countSym] at hcv
        exact h₂.of_pushAbs_zero (by simp [listSumCnt, Val.countSym, hk, hcv])
      | succ n =>
        obtain ⟨hu1, hz₁⟩ := hamo₀.zero_of_update_pos hadd hlook hupd huniq (by omega)
          (by simp [Val.countSym, hvf_z])
        have hz₂ := rewriteBorrowShrRes_preserves_isZeroOf hadd hrew hz₁
        simp only [Val.countSym] at hu1
        exact AtMostOneOf.of_zero_pushAbs hz₂ (by simp [listSumCnt, Val.countSym, hk, hu1])
  | absEndSharedLoan _ hlook _ hupd _ huniq =>
    intro σ'
    rw [atMostOneSym_iff]
    exact ((atMostOneSym_iff).mp (huniqSym σ')).of_update_le (valStepAdditive_countSym σ')
      hlook hupd huniq (Nat.le_refl _)
  | @absEndDupSharedBorrow Ω_l A ℓ pre suf hA hvals _ huniq =>
    intro σ'
    rw [atMostOneSym_iff]
    rcases (atMostOneSym_iff).mp (huniqSym σ') with ⟨hcnt, hpair, habs, hcross⟩
    obtain ⟨_, heq⟩ := absSumCnt_updateAbsVals_eq (Val.countSym σ')
      (pre ++ [.borrowShr ℓ] ++ suf) hA huniq
    have hA_sum : listSumCnt (Val.countSym σ') A.vals =
        listSumCnt (Val.countSym σ') pre + listSumCnt (Val.countSym σ') suf := by
      simp [hvals, listSumCnt, Val.countSym]
    have hnew_sum : listSumCnt (Val.countSym σ') (pre ++ [.borrowShr ℓ] ++ suf) =
        listSumCnt (Val.countSym σ') pre + listSumCnt (Val.countSym σ') suf := by
      simp [listSumCnt, Val.countSym]
    have hle : absSumCnt (Val.countSym σ') (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ] ++ suf)).abs ≤
        absSumCnt (Val.countSym σ') Ω_l.abs := by
      simp only [State.updateAbsVals]; omega
    exact ⟨hcnt, hpair, by omega, fun ⟨he, ha⟩ => hcross ⟨he, by omega⟩⟩
  | @reborrowSharedBorrow Ω_l Ω₁ Ω_r h_loan ℓ₀ ℓ₁ v v_keep v_fresh absId regions hloan hpart _ _ hupd hrew _ _ huniq =>
    intro σ'
    rw [atMostOneSym_iff]
    have hadd := valStepAdditive_countSym σ'
    obtain ⟨hk, hf_le, hf_fr⟩ := sharedReborrowVal_countSym hpart σ'
    by_cases hpos : 1 ≤ v_fresh.countSym σ'
    · have hz := isZeroOf_countSym_of_freshSym (hf_fr hpos)
      have hv_z : v_keep.countSym σ' = 0 := by
        rw [hk]
        obtain ⟨hfalse, htrue⟩ := state_update_cnt_balance hadd hloan hupd huniq
        cases hin : h_loan.insideAbs with
        | false =>
          obtain ⟨id, v₀, _, hv₀, _, hle, _⟩ := hfalse hin
          have := hz.1 id v₀ hv₀; simp [Val.countSym] at hle; omega
        | true =>
          obtain ⟨_, hle, _⟩ := htrue hin
          have := hz.2; simp [Val.countSym] at hle; omega
      have hz₁ := hz.of_update_zero hadd hloan hupd huniq (by simp [Val.countSym, hv_z])
      have hz₂ := rewriteBorrowShr_preserves_isZeroOf hadd hrew hz₁
      exact AtMostOneOf.of_zero_pushAbs hz₂ (by simpa [listSumCnt, Val.countSym] using hf_le)
    · have hvf_z : v_fresh.countSym σ' = 0 := by omega
      have h₁ := ((atMostOneSym_iff).mp (huniqSym σ')).of_update_le hadd hloan hupd huniq
        (by simp [Val.countSym, hk])
      have h₂ := rewriteBorrowShr_preserves_atMostOneOf hadd hrew h₁
      exact h₂.of_pushAbs_zero (by simp [listSumCnt, Val.countSym, hvf_z])
  | splitSharedLoan _ hlook _ hupd _ _ hrew huniq =>
    intro σ'
    rw [atMostOneSym_iff]
    have hadd := valStepAdditive_countSym σ'
    have h₁ := ((atMostOneSym_iff).mp (huniqSym σ')).of_update_le hadd hlook hupd huniq
      (by simp [Val.countSym])
    exact rewriteBorrowShr_preserves_atMostOneOf hadd hrew h₁
  | @absClearValue Ω_l A v pre suf hA _ hvals huniq =>
    intro σ'
    rw [atMostOneSym_iff]
    rcases (atMostOneSym_iff).mp (huniqSym σ') with ⟨hcnt, hpair, habs, hcross⟩
    obtain ⟨_, heq⟩ := absSumCnt_updateAbsVals_eq (Val.countSym σ') (pre ++ suf) hA huniq
    have hA_sum : listSumCnt (Val.countSym σ') A.vals =
        listSumCnt (Val.countSym σ') pre + v.countSym σ' + listSumCnt (Val.countSym σ') suf := by
      simp [hvals, listSumCnt, Nat.add_assoc]
    have hnew_sum : listSumCnt (Val.countSym σ') (pre ++ suf) =
        listSumCnt (Val.countSym σ') pre + listSumCnt (Val.countSym σ') suf :=
      listSumCnt_append _ _ _
    have hle : absSumCnt (Val.countSym σ') (Ω_l.updateAbsVals A.absId (pre ++ suf)).abs ≤
        absSumCnt (Val.countSym σ') Ω_l.abs := by
      simp only [State.updateAbsVals]; omega
    exact ⟨hcnt, hpair, by omega, fun ⟨he, ha⟩ => hcross ⟨he, by omega⟩⟩
  | @absDeconstructPair Ω_l A v₀ v₁ pre suf hA hvals _ _ huniq =>
    intro σ'
    rw [atMostOneSym_iff]
    rcases (atMostOneSym_iff).mp (huniqSym σ') with ⟨hcnt, hpair, habs, hcross⟩
    obtain ⟨_, heq⟩ := absSumCnt_updateAbsVals_eq (Val.countSym σ') (pre ++ [v₀, v₁] ++ suf) hA huniq
    have hA_sum : listSumCnt (Val.countSym σ') A.vals =
        listSumCnt (Val.countSym σ') pre + (v₀.countSym σ' + v₁.countSym σ') + listSumCnt (Val.countSym σ') suf := by
      rw [hvals, listSumCnt_append, listSumCnt_append, listSumCnt_cons]; simp [listSumCnt, Val.countSym]
    have hnew_sum : listSumCnt (Val.countSym σ') (pre ++ [v₀, v₁] ++ suf) =
        listSumCnt (Val.countSym σ') pre + (v₀.countSym σ' + v₁.countSym σ') + listSumCnt (Val.countSym σ') suf := by
      rw [listSumCnt_append, listSumCnt_append, listSumCnt_cons, listSumCnt_cons]; simp [listSumCnt]
    have hle : absSumCnt (Val.countSym σ') (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)).abs ≤
        absSumCnt (Val.countSym σ') Ω_l.abs := by
      simp only [State.updateAbsVals]; omega
    exact ⟨hcnt, hpair, by omega, fun ⟨he, ha⟩ => hcross ⟨he, by omega⟩⟩
  | @absDeconstructSum Ω_l A w v τ pre suf hA hw hvals _ huniq =>
    intro σ'
    rw [atMostOneSym_iff]
    rcases (atMostOneSym_iff).mp (huniqSym σ') with ⟨hcnt, hpair, habs, hcross⟩
    obtain ⟨_, heq⟩ := absSumCnt_updateAbsVals_eq (Val.countSym σ') (pre ++ [v] ++ suf) hA huniq
    have hw_eq : w.countSym σ' = v.countSym σ' := by rcases hw with rfl | rfl <;> rfl
    have hA_sum : listSumCnt (Val.countSym σ') A.vals =
        listSumCnt (Val.countSym σ') pre + v.countSym σ' + listSumCnt (Val.countSym σ') suf := by
      simp [hvals, hw_eq, listSumCnt, Nat.add_assoc]
    have hnew_sum : listSumCnt (Val.countSym σ') (pre ++ [v] ++ suf) =
        listSumCnt (Val.countSym σ') pre + v.countSym σ' + listSumCnt (Val.countSym σ') suf := by
      simp [listSumCnt, Nat.add_assoc]
    have hle : absSumCnt (Val.countSym σ') (Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf)).abs ≤
        absSumCnt (Val.countSym σ') Ω_l.abs := by
      simp only [State.updateAbsVals]; omega
    exact ⟨hcnt, hpair, by omega, fun ⟨he, ha⟩ => hcross ⟨he, by omega⟩⟩
  | @anonValue Ω_l u v hfreshAnon hclear =>
    intro σ'
    rw [atMostOneSym_iff]
    have hz : v.countSym σ' = 0 := by
      have hf := Val.containsSym_false_of_isAnonClearable hclear σ'
      cases hc : v.countSym σ' with
      | zero => rfl
      | succ n =>
        have ht := (Val.containsSym_iff_countSym_pos (v := v) (σ := σ')).mpr (by omega)
        rw [hf] at ht; cases ht
    exact ((atMostOneSym_iff).mp (huniqSym σ')).of_set_zero hfreshAnon hz
  | @absPerm Ω_l A vals' hA hperm huniq =>
    intro σ'
    rw [atMostOneSym_iff]
    rcases (atMostOneSym_iff).mp (huniqSym σ') with ⟨hcnt, hpair, habs, hcross⟩
    obtain ⟨_, heq⟩ := absSumCnt_updateAbsVals_eq (Val.countSym σ') vals' hA huniq
    have hp : listSumCnt (Val.countSym σ') vals' = listSumCnt (Val.countSym σ') A.vals :=
      (list_perm_sum_eq (hperm.map (Val.countSym σ'))).symm
    have hle : absSumCnt (Val.countSym σ') (Ω_l.updateAbsVals A.absId vals').abs =
        absSumCnt (Val.countSym σ') Ω_l.abs := by
      simp only [State.updateAbsVals]; omega
    exact ⟨hcnt, hpair, by omega, fun ⟨he, ha⟩ => hcross ⟨he, by omega⟩⟩
  | @substLoan Ω_l ℓ_new ℓ_old _ _ =>
    intro σ'
    rw [atMostOneSym_iff]
    rcases (atMostOneSym_iff).mp (huniqSym σ') with ⟨hcnt, hpair, habs, hcross⟩
    have habs_eq : absSumCnt (Val.countSym σ') (Ω_l.substLoan ℓ_new ℓ_old).abs =
        absSumCnt (Val.countSym σ') Ω_l.abs := by
      simp only [State.substLoan, absSumCnt, List.map_map]
      congr 1; apply List.map_congr_left
      intro A _
      simp only [RegionAbs.substLoan, listSumCnt, List.map_map, Function.comp_def]
      congr 1; apply List.map_congr_left
      intro u _; exact val_countSym_substLoan ℓ_new ℓ_old u σ'
    refine ⟨?_, ?_, by omega, ?_⟩
    · intro id v hg
      rw [State.substLoan_apply] at hg
      obtain ⟨v₀, hv₀, rfl⟩ := Option.map_eq_some_iff.mp hg
      rw [val_countSym_substLoan]; exact hcnt id v₀ hv₀
    · intro id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁
      rw [State.substLoan_apply] at h₁ h₂
      obtain ⟨u₁, hu₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
      obtain ⟨u₂, hu₂, rfl⟩ := Option.map_eq_some_iff.mp h₂
      rw [val_countSym_substLoan] at hp₁ ⊢
      exact hpair id₁ id₂ u₁ u₂ hne hu₁ hu₂ hp₁
    · rintro ⟨⟨id, v, hg, hp⟩, ha⟩
      rw [State.substLoan_apply] at hg
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hg
      rw [val_countSym_substLoan] at hp
      exact hcross ⟨⟨id, u, hu, hp⟩, by omega⟩

/-- `StateRel` preserves `State.UniqueLoanMut` across all 22 constructors. -/
theorem StateRel.preserves_uniqueLoanMut {Ω_l Ω_r : State}
    (hrel : StateRel Ω_l Ω_r) (huniqMut : Ω_l.UniqueLoanMut) : Ω_r.UniqueLoanMut := by
  induction hrel with
  | refl _ => exact huniqMut
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ huniqMut)
  | toSymbolic hlook _ _ hupd _ _ huniq =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    exact ((atMostOneLoanMut_iff).mp (huniqMut ℓ')).of_update_le (valStepAdditive_countLoanMut ℓ')
      hlook hupd huniq (Nat.zero_le _)
  | moveValue hlook _ _ hnotInAbs hupd hfresh _ =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    exact ((atMostOneLoanMut_iff).mp (huniqMut ℓ')).of_move_to_set (valStepAdditive_countLoanMut ℓ')
      hlook hupd (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs) rfl hfresh (Nat.le_refl _)
  | toAbs hlook htoAbs _ _ =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    exact ((atMostOneLoanMut_iff).mp (huniqMut ℓ')).of_erase_pushAbsList hlook
      (toAbs_absSumCnt_le (valStepAdditive_countLoanMut ℓ') (fun _ _ => Nat.le_refl _) htoAbs (fun _ _ => Nat.zero_le _))
  | mergeAbs hA₀ hA₁ hne hmerge _ _ _ _ _ =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    exact atMostOneOf_mergeAbs ((atMostOneLoanMut_iff).mp (huniqMut ℓ')) hA₀ hA₁ hne hmerge
  | @clearAbs Ω_l A _ _ _ =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    rcases (atMostOneLoanMut_iff).mp (huniqMut ℓ') with ⟨hcnt, hpair, habs, hcross⟩
    have hle := absSumCnt_removeAbs_le (Val.countLoanMut ℓ') Ω_l.abs A.absId
    exact ⟨hcnt, hpair, Nat.le_trans hle habs, fun ⟨he, ha⟩ => hcross ⟨he, Nat.le_trans ha hle⟩⟩
  | @freshMutLoan Ω_l Ω₁ h v ℓ τ u hlook hfreshLoan hupd hfreshAnon _ _ hnotInAbs =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    have hadd := valStepAdditive_countLoanMut ℓ'
    have huniq := Hole.uniqueAbsIn_of_insideAbs_false (Ω := Ω_l) hnotInAbs
    by_cases hEq : ℓ' = ℓ
    · subst hEq
      have hz := isZeroOf_countLoanMut_of_freshLoan hfreshLoan
      have hv_z : v.countLoanMut ℓ' = 0 := by
        obtain ⟨hfalse, _⟩ := state_update_cnt_balance hadd hlook hupd huniq
        obtain ⟨id, v₀, _, hv₀, _, hle, _⟩ := hfalse hnotInAbs
        have := hz.1 id v₀ hv₀; omega
      have h₁ := AtMostOneOf.of_zero_update hadd hz hlook hupd huniq (by simp [Val.countLoanMut])
      exact h₁.of_set_zero hfreshAnon (by simp [Val.countLoanMut, hv_z])
    · have hzero : (Val.loanMut ℓ τ).countLoanMut ℓ' = 0 := by simp [Val.countLoanMut, hEq]
      exact ((atMostOneLoanMut_iff).mp (huniqMut ℓ')).of_move_to_set hadd
        hlook hupd huniq hzero hfreshAnon (by simp [Val.countLoanMut])
  | freshSharedLoan hlook _ hupd _ huniq =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    exact ((atMostOneLoanMut_iff).mp (huniqMut ℓ')).of_update_le (valStepAdditive_countLoanMut ℓ')
      hlook hupd huniq (Nat.le_refl _)
  | @reborrowMutBorrow Ω_l Ω₁ h ℓ₀ ℓ₁ v τ u hlook hfreshLoan hupd hfreshAnon _ huniq =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    have hadd := valStepAdditive_countLoanMut ℓ'
    by_cases hEq : ℓ' = ℓ₁
    · subst hEq
      have hz := isZeroOf_countLoanMut_of_freshLoan hfreshLoan
      have hv_z : v.countLoanMut ℓ' = 0 := by
        obtain ⟨hfalse, htrue⟩ := state_update_cnt_balance hadd hlook hupd huniq
        cases hin : h.insideAbs with
        | false =>
          obtain ⟨id, v₀, _, hv₀, _, hle, _⟩ := hfalse hin
          have := hz.1 id v₀ hv₀; simp [Val.countLoanMut] at hle; omega
        | true =>
          obtain ⟨_, hle, _⟩ := htrue hin
          have := hz.2; simp [Val.countLoanMut] at hle; omega
      have hz₁ := hz.of_update_zero hadd hlook hupd huniq (by simp [Val.countLoanMut, hv_z])
      exact AtMostOneOf.of_zero_set hz₁ (.unnamed u) (by simp [Val.countLoanMut])
    · have h₁ := ((atMostOneLoanMut_iff).mp (huniqMut ℓ')).of_update_le hadd hlook hupd huniq
        (Nat.le_refl _)
      exact h₁.of_set_zero hfreshAnon (by simp [Val.countLoanMut, hEq])
  | freshSharedBorrow _ hfreshAnon =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    exact ((atMostOneLoanMut_iff).mp (huniqMut ℓ')).of_set_zero hfreshAnon rfl
  | reborrowSharedLoan hlook hpart _ _ hupd _ hrew _ _ _ huniq =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    have hadd := valStepAdditive_countLoanMut ℓ'
    obtain ⟨hv, hvk, hvf⟩ := sharedReborrowVal_countLoanMut_zero hpart ℓ'
    have h₁ := ((atMostOneLoanMut_iff).mp (huniqMut ℓ')).of_update_le hadd hlook hupd huniq
      (by simp [Val.countLoanMut, hv, hvf])
    have h₂ := rewriteBorrowShrRes_preserves_atMostOneOf hadd hrew h₁
    exact h₂.of_pushAbs_zero (by simp [listSumCnt, Val.countLoanMut, hvk])
  | absEndSharedLoan _ hlook _ hupd _ huniq =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    exact ((atMostOneLoanMut_iff).mp (huniqMut ℓ')).of_update_le (valStepAdditive_countLoanMut ℓ')
      hlook hupd huniq (Nat.le_refl _)
  | @absEndDupSharedBorrow Ω_l A ℓ pre suf hA hvals _ huniq =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    rcases (atMostOneLoanMut_iff).mp (huniqMut ℓ') with ⟨hcnt, hpair, habs, hcross⟩
    obtain ⟨_, heq⟩ := absSumCnt_updateAbsVals_eq (Val.countLoanMut ℓ')
      (pre ++ [.borrowShr ℓ] ++ suf) hA huniq
    have hA_sum : listSumCnt (Val.countLoanMut ℓ') A.vals =
        listSumCnt (Val.countLoanMut ℓ') pre + listSumCnt (Val.countLoanMut ℓ') suf := by
      simp [hvals, listSumCnt, Val.countLoanMut]
    have hnew_sum : listSumCnt (Val.countLoanMut ℓ') (pre ++ [.borrowShr ℓ] ++ suf) =
        listSumCnt (Val.countLoanMut ℓ') pre + listSumCnt (Val.countLoanMut ℓ') suf := by
      simp [listSumCnt, Val.countLoanMut]
    have hle : absSumCnt (Val.countLoanMut ℓ') (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ] ++ suf)).abs ≤
        absSumCnt (Val.countLoanMut ℓ') Ω_l.abs := by
      simp only [State.updateAbsVals]; omega
    exact ⟨hcnt, hpair, by omega, fun ⟨he, ha⟩ => hcross ⟨he, by omega⟩⟩
  | reborrowSharedBorrow hloan hpart _ _ hupd hrew _ _ huniq =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    have hadd := valStepAdditive_countLoanMut ℓ'
    obtain ⟨hv, hvk, hvf⟩ := sharedReborrowVal_countLoanMut_zero hpart ℓ'
    have h₁ := ((atMostOneLoanMut_iff).mp (huniqMut ℓ')).of_update_le hadd hloan hupd huniq
      (by simp [Val.countLoanMut, hv, hvk])
    have h₂ := rewriteBorrowShr_preserves_atMostOneOf hadd hrew h₁
    exact h₂.of_pushAbs_zero (by simp [listSumCnt, Val.countLoanMut, hvf])
  | splitSharedLoan _ hlook _ hupd _ _ hrew huniq =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    have hadd := valStepAdditive_countLoanMut ℓ'
    have h₁ := ((atMostOneLoanMut_iff).mp (huniqMut ℓ')).of_update_le hadd hlook hupd huniq
      (by simp [Val.countLoanMut])
    exact rewriteBorrowShr_preserves_atMostOneOf hadd hrew h₁
  | @absClearValue Ω_l A v pre suf hA _ hvals huniq =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    rcases (atMostOneLoanMut_iff).mp (huniqMut ℓ') with ⟨hcnt, hpair, habs, hcross⟩
    obtain ⟨_, heq⟩ := absSumCnt_updateAbsVals_eq (Val.countLoanMut ℓ') (pre ++ suf) hA huniq
    have hA_sum : listSumCnt (Val.countLoanMut ℓ') A.vals =
        listSumCnt (Val.countLoanMut ℓ') pre + v.countLoanMut ℓ' + listSumCnt (Val.countLoanMut ℓ') suf := by
      simp [hvals, listSumCnt, Nat.add_assoc]
    have hnew_sum : listSumCnt (Val.countLoanMut ℓ') (pre ++ suf) =
        listSumCnt (Val.countLoanMut ℓ') pre + listSumCnt (Val.countLoanMut ℓ') suf :=
      listSumCnt_append _ _ _
    have hle : absSumCnt (Val.countLoanMut ℓ') (Ω_l.updateAbsVals A.absId (pre ++ suf)).abs ≤
        absSumCnt (Val.countLoanMut ℓ') Ω_l.abs := by
      simp only [State.updateAbsVals]; omega
    exact ⟨hcnt, hpair, by omega, fun ⟨he, ha⟩ => hcross ⟨he, by omega⟩⟩
  | @absDeconstructPair Ω_l A v₀ v₁ pre suf hA hvals _ _ huniq =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    rcases (atMostOneLoanMut_iff).mp (huniqMut ℓ') with ⟨hcnt, hpair, habs, hcross⟩
    obtain ⟨_, heq⟩ := absSumCnt_updateAbsVals_eq (Val.countLoanMut ℓ') (pre ++ [v₀, v₁] ++ suf) hA huniq
    have hA_sum : listSumCnt (Val.countLoanMut ℓ') A.vals =
        listSumCnt (Val.countLoanMut ℓ') pre + (v₀.countLoanMut ℓ' + v₁.countLoanMut ℓ') + listSumCnt (Val.countLoanMut ℓ') suf := by
      rw [hvals, listSumCnt_append, listSumCnt_append, listSumCnt_cons]; simp [listSumCnt, Val.countLoanMut]
    have hnew_sum : listSumCnt (Val.countLoanMut ℓ') (pre ++ [v₀, v₁] ++ suf) =
        listSumCnt (Val.countLoanMut ℓ') pre + (v₀.countLoanMut ℓ' + v₁.countLoanMut ℓ') + listSumCnt (Val.countLoanMut ℓ') suf := by
      rw [listSumCnt_append, listSumCnt_append, listSumCnt_cons, listSumCnt_cons]; simp [listSumCnt]
    have hle : absSumCnt (Val.countLoanMut ℓ') (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)).abs ≤
        absSumCnt (Val.countLoanMut ℓ') Ω_l.abs := by
      simp only [State.updateAbsVals]; omega
    exact ⟨hcnt, hpair, by omega, fun ⟨he, ha⟩ => hcross ⟨he, by omega⟩⟩
  | @absDeconstructSum Ω_l A w v τ pre suf hA hw hvals _ huniq =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    rcases (atMostOneLoanMut_iff).mp (huniqMut ℓ') with ⟨hcnt, hpair, habs, hcross⟩
    obtain ⟨_, heq⟩ := absSumCnt_updateAbsVals_eq (Val.countLoanMut ℓ') (pre ++ [v] ++ suf) hA huniq
    have hw_eq : w.countLoanMut ℓ' = v.countLoanMut ℓ' := by rcases hw with rfl | rfl <;> rfl
    have hA_sum : listSumCnt (Val.countLoanMut ℓ') A.vals =
        listSumCnt (Val.countLoanMut ℓ') pre + v.countLoanMut ℓ' + listSumCnt (Val.countLoanMut ℓ') suf := by
      simp [hvals, hw_eq, listSumCnt, Nat.add_assoc]
    have hnew_sum : listSumCnt (Val.countLoanMut ℓ') (pre ++ [v] ++ suf) =
        listSumCnt (Val.countLoanMut ℓ') pre + v.countLoanMut ℓ' + listSumCnt (Val.countLoanMut ℓ') suf := by
      simp [listSumCnt, Nat.add_assoc]
    have hle : absSumCnt (Val.countLoanMut ℓ') (Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf)).abs ≤
        absSumCnt (Val.countLoanMut ℓ') Ω_l.abs := by
      simp only [State.updateAbsVals]; omega
    exact ⟨hcnt, hpair, by omega, fun ⟨he, ha⟩ => hcross ⟨he, by omega⟩⟩
  | @anonValue Ω_l u v hfreshAnon hclear =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    have hz : v.countLoanMut ℓ' = 0 := by
      have hf := Val.containsLoan_false_of_isAnonClearable hclear ℓ'
      cases hc : v.countLoanMut ℓ' with
      | zero => rfl
      | succ n =>
        have ht := Val.containsLoan_of_containsLoanMut
          ((Val.containsLoanMut_iff_countLoanMut_pos (v := v) (ℓ := ℓ')).mpr (by omega))
        rw [hf] at ht; cases ht
    exact ((atMostOneLoanMut_iff).mp (huniqMut ℓ')).of_set_zero hfreshAnon hz
  | @absPerm Ω_l A vals' hA hperm huniq =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    rcases (atMostOneLoanMut_iff).mp (huniqMut ℓ') with ⟨hcnt, hpair, habs, hcross⟩
    obtain ⟨_, heq⟩ := absSumCnt_updateAbsVals_eq (Val.countLoanMut ℓ') vals' hA huniq
    have hp : listSumCnt (Val.countLoanMut ℓ') vals' = listSumCnt (Val.countLoanMut ℓ') A.vals :=
      (list_perm_sum_eq (hperm.map (Val.countLoanMut ℓ'))).symm
    have hle : absSumCnt (Val.countLoanMut ℓ') (Ω_l.updateAbsVals A.absId vals').abs =
        absSumCnt (Val.countLoanMut ℓ') Ω_l.abs := by
      simp only [State.updateAbsVals]; omega
    exact ⟨hcnt, hpair, by omega, fun ⟨he, ha⟩ => hcross ⟨he, by omega⟩⟩
  | @substLoan Ω_l ℓ_new ℓ_old hfresh _ =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    by_cases hEq_new : ℓ' = ℓ_new
    · subst hEq_new
      have hz_new := isZeroOf_countLoanMut_of_freshLoan hfresh
      rcases (atMostOneLoanMut_iff).mp (huniqMut ℓ_old) with ⟨hcnt, hpair, habs, hcross⟩
      have hvals_le : ∀ vs : List Val,
          listSumCnt (Val.countLoanMut ℓ') (vs.map (Val.substLoan ℓ' ℓ_old)) ≤
            listSumCnt (Val.countLoanMut ℓ_old) vs + listSumCnt (Val.countLoanMut ℓ') vs := by
        intro vs
        induction vs with
        | nil => simp [listSumCnt]
        | cons w ws ihw =>
          simp only [List.map_cons, listSumCnt_cons]
          rw [val_countLoanMut_substLoan]
          simp only [beq_self_eq_true, ite_true]
          split <;> omega
      have habs_eq : ∀ Xs : List RegionAbs,
          absSumCnt (Val.countLoanMut ℓ') (Xs.map (RegionAbs.substLoan ℓ' ℓ_old)) ≤
            absSumCnt (Val.countLoanMut ℓ_old) Xs + absSumCnt (Val.countLoanMut ℓ') Xs := by
        intro Xs
        induction Xs with
        | nil => simp [absSumCnt]
        | cons A As ih =>
          have hA : listSumCnt (Val.countLoanMut ℓ') (A.substLoan ℓ' ℓ_old).vals ≤
              listSumCnt (Val.countLoanMut ℓ_old) A.vals + listSumCnt (Val.countLoanMut ℓ') A.vals :=
            hvals_le A.vals
          simp only [List.map_cons, absSumCnt_cons]
          omega
      have habs_le : absSumCnt (Val.countLoanMut ℓ') (Ω_l.substLoan ℓ' ℓ_old).abs ≤
          absSumCnt (Val.countLoanMut ℓ_old) Ω_l.abs + absSumCnt (Val.countLoanMut ℓ') Ω_l.abs :=
        habs_eq Ω_l.abs
      have hz_abs := hz_new.2
      refine ⟨?_, ?_, by omega, ?_⟩
      · intro id v hg
        rw [State.substLoan_apply] at hg
        obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hg
        have huz := hz_new.1 id u hu
        have hule := hcnt id u hu
        rw [val_countLoanMut_substLoan]; simp only [beq_self_eq_true, ite_true]; split <;> omega
      · intro id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁
        rw [State.substLoan_apply] at h₁ h₂
        obtain ⟨u₁, hu₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
        obtain ⟨u₂, hu₂, rfl⟩ := Option.map_eq_some_iff.mp h₂
        have hz₁ := hz_new.1 id₁ u₁ hu₁
        have hz₂ := hz_new.1 id₂ u₂ hu₂
        rw [val_countLoanMut_substLoan] at hp₁ ⊢
        simp only [beq_self_eq_true, ite_true] at hp₁ ⊢
        by_cases he : ℓ_old = ℓ'
        · subst he; simp only [beq_self_eq_true, ite_true] at hp₁ ⊢; omega
        · simp only [beq_false_of_ne he, Bool.false_eq_true, ite_false] at hp₁ ⊢
          have hp_old := hpair id₁ id₂ u₁ u₂ hne hu₁ hu₂ (by omega)
          omega
      · rintro ⟨⟨id, v, hg, hp⟩, ha⟩
        rw [State.substLoan_apply] at hg
        obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hg
        have huz := hz_new.1 id u hu
        rw [val_countLoanMut_substLoan] at hp
        simp only [beq_self_eq_true, ite_true] at hp
        by_cases he : ℓ_old = ℓ'
        · subst he; simp only [beq_self_eq_true, ite_true] at hp; omega
        · simp only [beq_false_of_ne he, Bool.false_eq_true, ite_false] at hp
          exact hcross ⟨⟨id, u, hu, by omega⟩, by omega⟩
    · by_cases hEq_old : ℓ' = ℓ_old
      · subst hEq_old
        apply AtMostOneOf.of_zero
        refine ⟨?_, ?_⟩
        · intro id v hg
          rw [State.substLoan_apply] at hg
          obtain ⟨u, _, rfl⟩ := Option.map_eq_some_iff.mp hg
          rw [val_countLoanMut_substLoan]
          simp [beq_false_of_ne hEq_new]
        · simp only [State.substLoan, absSumCnt]
          rw [list_sum_eq_zero_iff]
          intro x hx
          obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hx
          obtain ⟨A, _, rfl⟩ := List.mem_map.mp hB
          simp only [RegionAbs.substLoan, listSumCnt]
          rw [list_sum_eq_zero_iff]
          intro y hy
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
          obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw
          rw [val_countLoanMut_substLoan]
          simp [beq_false_of_ne hEq_new]
      · rcases (atMostOneLoanMut_iff).mp (huniqMut ℓ') with ⟨hcnt, hpair, habs, hcross⟩
        have hval_eq : ∀ u : Val, (u.substLoan ℓ_new ℓ_old).countLoanMut ℓ' = u.countLoanMut ℓ' := by
          intro u; rw [val_countLoanMut_substLoan]
          simp [beq_false_of_ne hEq_new, beq_false_of_ne hEq_old]
        have habs_eq : absSumCnt (Val.countLoanMut ℓ') (Ω_l.substLoan ℓ_new ℓ_old).abs =
            absSumCnt (Val.countLoanMut ℓ') Ω_l.abs := by
          simp only [State.substLoan, absSumCnt, List.map_map]
          congr 1; apply List.map_congr_left
          intro A _
          simp only [RegionAbs.substLoan, listSumCnt, List.map_map, Function.comp_def]
          congr 1; apply List.map_congr_left
          intro u _; exact hval_eq u
        refine ⟨?_, ?_, by omega, ?_⟩
        · intro id v hg
          rw [State.substLoan_apply] at hg
          obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hg
          rw [hval_eq]; exact hcnt id u hu
        · intro id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁
          rw [State.substLoan_apply] at h₁ h₂
          obtain ⟨u₁, hu₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
          obtain ⟨u₂, hu₂, rfl⟩ := Option.map_eq_some_iff.mp h₂
          rw [hval_eq] at hp₁ ⊢
          exact hpair id₁ id₂ u₁ u₂ hne hu₁ hu₂ hp₁
        · rintro ⟨⟨id, v, hg, hp⟩, ha⟩
          rw [State.substLoan_apply] at hg
          obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hg
          rw [hval_eq] at hp
          exact hcross ⟨⟨id, u, hu, hp⟩, by omega⟩

/-! ### 6. `State.substLoan` Lookup, Update, and Freshness Pullback Lemmas -/

private theorem State.lookup_substLoan (Ω : State) (h : Hole) (ℓ_new ℓ_old : Loan) :
    (Ω.substLoan ℓ_new ℓ_old).lookup h = (Ω.lookup h).map (Val.substLoan ℓ_new ℓ_old) := by
  induction h with
  | id i => exact State.substLoan_apply Ω ℓ_new ℓ_old i
  | abs absId idx =>
    simp only [State.lookup, State.findAbs?_substLoan]
    cases Ω.findAbs? absId with
    | none => rfl
    | some A => simp [RegionAbs.substLoan]
  | step h δ ih =>
    cases δ <;> simp only [State.lookup, ih]
    all_goals {
      cases Ω.lookup h with
      | none => rfl
      | some v => cases v <;> rfl
    }

private theorem State.update_substLoan (Ω : State) (h : Hole) (w : Val) (ℓ_new ℓ_old : Loan) :
    (Ω.substLoan ℓ_new ℓ_old).update h (w.substLoan ℓ_new ℓ_old) =
      (Ω.update h w).map (fun Ω' => Ω'.substLoan ℓ_new ℓ_old) := by
  induction h generalizing w with
  | id i =>
    simp [State.update, State.substLoan_set]
  | abs absId idx =>
    simp only [State.update, State.findAbs?_substLoan]
    cases hA : Ω.findAbs? absId with
    | none => rfl
    | some A =>
      simp only [Option.map_some, RegionAbs.substLoan, List.length_map]
      by_cases hlt : idx < A.vals.length
      · simp only [hlt, ite_true, Option.map_some, Option.some.injEq]
        apply State.ext
        · intro id; simp
        · simp only [State.updateAbsVals, State.substLoan, List.map_map]
          apply List.map_congr_left
          intro B _
          by_cases hB : B.absId = absId
          · simp [hB, RegionAbs.substLoan, List.map_set]
          · simp [hB, RegionAbs.substLoan]
      · simp [hlt]
  | step h δ ih =>
    cases δ <;> simp only [State.update, State.lookup_substLoan]
    · cases hl : Ω.lookup h with
      | none => rfl
      | some v =>
        cases v <;> try rfl
        rename_i v₀ v₁
        rw [← ih (.pair w v₁)]; rfl
    · cases hl : Ω.lookup h with
      | none => rfl
      | some v =>
        cases v <;> try rfl
        rename_i v₀ v₁
        rw [← ih (.pair v₀ w)]; rfl
    · cases hl : Ω.lookup h with
      | none => rfl
      | some v =>
        cases v <;> try rfl
        rename_i v₀ τ₁
        rw [← ih (.left w τ₁)]; rfl
    · cases hl : Ω.lookup h with
      | none => rfl
      | some v =>
        cases v <;> try rfl
        rename_i v₀ τ₀
        rw [← ih (.right w τ₀)]; rfl
    · cases hl : Ω.lookup h with
      | none => rfl
      | some v =>
        cases v <;> try rfl
        rename_i ℓ v₀
        rw [← ih (.borrowMut ℓ w)]; rfl
    · cases hl : Ω.lookup h with
      | none => rfl
      | some v =>
        cases v <;> try rfl
        rename_i ℓ v₀
        rw [← ih (.loanShr ℓ w)]; rfl

private theorem Val.substLoan_eq_self_of_containsLoan_false {v : Val} {ℓ_new ℓ_old : Loan}
    (h : v.containsLoan ℓ_old = Bool.false) : v.substLoan ℓ_new ℓ_old = v := by
  induction v with
  | lit _ | bot _ | sym _ _ | ignored _ => rfl
  | loanMut ℓ τ | borrowShr ℓ | borrowRes ℓ =>
    simp only [Val.containsLoan] at h
    have hne : (ℓ == ℓ_old) = Bool.false := by
      cases he : ℓ == ℓ_old with
      | false => rfl
      | true => rw [eq_of_beq he] at h; simp at h
    simp [Val.substLoan, hne]
  | borrowMut ℓ v ih | loanShr ℓ v ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at h
    have hne : (ℓ == ℓ_old) = Bool.false := by
      cases he : ℓ == ℓ_old with
      | false => rfl
      | true => rw [eq_of_beq he] at h; simp at h
    simp [Val.substLoan, hne, ih h.2]
  | left v _ ih | right v _ ih =>
    simp only [Val.containsLoan] at h
    simp [Val.substLoan, ih h]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at h
    simp [Val.substLoan, ih₀ h.1, ih₁ h.2]

private theorem State.substLoan_eq_self_of_freshLoan {Ω : State} {ℓ_new ℓ_old : Loan}
    (hfresh : Ω.FreshLoan ℓ_old) : Ω.substLoan ℓ_new ℓ_old = Ω := by
  apply State.ext
  · intro id
    rw [State.substLoan_apply]
    cases hg : Ω id with
    | none => rfl
    | some v =>
      have hf : v.containsLoan ℓ_old = Bool.false :=
        Bool.eq_false_iff.mpr (fun hc => hfresh (Or.inl ⟨id, v, hg, hc⟩))
      simp [Val.substLoan_eq_self_of_containsLoan_false hf]
  · simp only [State.substLoan]
    apply list_map_eq_self
    intro A hA
    rcases A with ⟨absId, regions, vals⟩
    simp only [RegionAbs.substLoan, RegionAbs.mk.injEq, true_and]
    apply list_map_eq_self
    intro v hv
    have hf : v.containsLoan ℓ_old = Bool.false :=
      Bool.eq_false_iff.mpr (fun hc => hfresh (Or.inr ⟨⟨absId, regions, vals⟩, hA,
        by simp only [RegionAbs.containsLoan, List.any_eq_true]; exact ⟨v, hv, hc⟩⟩))
    exact Val.substLoan_eq_self_of_containsLoan_false hf

private theorem Val.canEndMutBor_substLoan (ℓ_new ℓ_old : Loan) (v : Val) :
    (v.substLoan ℓ_new ℓ_old).canEndMutBor = v.canEndMutBor := by
  induction v <;> simp_all [Val.substLoan, Val.canEndMutBor]

private theorem Val.isPlainVal_substLoan (ℓ_new ℓ_old : Loan) (v : Val) :
    (v.substLoan ℓ_new ℓ_old).isPlainVal = v.isPlainVal := by
  induction v <;> simp_all [Val.substLoan, Val.isPlainVal]

private theorem Hole.uniqueAbsIn_substLoan {h : Hole} {Ω : State} (ℓ_new ℓ_old : Loan) :
    h.UniqueAbsIn (Ω.substLoan ℓ_new ℓ_old) ↔ h.UniqueAbsIn Ω := by
  unfold Hole.UniqueAbsIn
  cases h.absId? with
  | none => simp
  | some a =>
    simp only [State.UniqueAbsAt, State.substLoan, List.countP_map]
    rfl

/-! ### 7. Universal `moveValue` and `freshMutLoan` Step Pullback Toolkit -/

private def Hole.replaceIdRoot : Hole → Ident → Hole → Hole
  | .id i, target, replacement => if i = target then replacement else .id i
  | .abs a idx, _, _ => .abs a idx
  | .step h δ, target, replacement => .step (h.replaceIdRoot target replacement) δ

private theorem Hole.replaceIdRoot_eq_self {target : Ident} {rep h : Hole}
    (hne : h.root ≠ .id target) : h.replaceIdRoot target rep = h := by
  induction h with
  | id i =>
    have hi : i ≠ target := fun e => hne (by simp [Hole.root, e])
    simp [Hole.replaceIdRoot, hi]
  | abs _ _ => rfl
  | step h δ ih => simp [Hole.replaceIdRoot, ih hne]

private theorem Hole.replaceIdRoot_id_append (target : Ident) (rep : Hole) (vh : ValHole) :
    ((Hole.id target).append vh).replaceIdRoot target rep = rep.append vh := by
  induction vh with
  | here => simp [Hole.replaceIdRoot]
  | step vh δ ih => simp [Hole.append, Hole.replaceIdRoot, ih]

private theorem Hole.insideAbs_replaceIdRoot {target : Ident} {rep h : Hole}
    (hrep : rep.insideAbs = Bool.false) :
    (h.replaceIdRoot target rep).insideAbs = h.insideAbs := by
  induction h with
  | id i =>
    simp only [Hole.replaceIdRoot]
    split <;> simp [hrep, Hole.insideAbs]
  | abs _ _ => rfl
  | step h _ ih => exact ih

private theorem Hole.insideBorrowedValue_replaceIdRoot {target : Ident} {rep h : Hole}
    (hrep : rep.insideBorrowedValue = Bool.false) :
    (h.replaceIdRoot target rep).insideBorrowedValue = h.insideBorrowedValue := by
  induction h with
  | id i =>
    simp only [Hole.replaceIdRoot]
    split <;> simp [hrep, Hole.insideBorrowedValue]
  | abs _ _ => rfl
  | step h δ ih => simp [Hole.replaceIdRoot, Hole.insideBorrowedValue, ih]

private theorem Hole.insideSharedValue_of_insideBorrowedValue_false {h : Hole}
    (hb : h.insideBorrowedValue = Bool.false) : h.insideSharedValue = Bool.false := by
  induction h with
  | id _ | abs _ _ => rfl
  | step h δ ih =>
    simp only [Hole.insideBorrowedValue, Bool.or_eq_false_iff] at hb
    simp only [Hole.insideSharedValue, ih hb.2, Bool.or_false]
    cases δ <;> simp_all [ValStep.isBorrowed, ValStep.isShared]

private theorem Hole.insideSharedValue_replaceIdRoot {target : Ident} {rep h : Hole}
    (hrep : rep.insideSharedValue = Bool.false) :
    (h.replaceIdRoot target rep).insideSharedValue = h.insideSharedValue := by
  induction h with
  | id i =>
    simp only [Hole.replaceIdRoot]
    split <;> simp [hrep, Hole.insideSharedValue]
  | abs _ _ => rfl
  | step h δ ih => simp [Hole.replaceIdRoot, Hole.insideSharedValue, ih]

private theorem Val.hasOuterLoan_of_update {v u w v' : Val} {vh : ValHole}
    (hv : v.hasOuterLoan = Bool.false)
    (hlook : v.lookup vh = some u)
    (hupd : v.update vh w = some v')
    (hw : w.hasOuterLoan = Bool.false ∨ u.hasOuterLoan = Bool.true) :
    v'.hasOuterLoan = Bool.false := by
  induction v generalizing vh v' with
  | loanMut _ _ | loanShr _ _ => cases hv
  | lit _ | bot _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook
      simp only [Val.update, Option.some.injEq] at hupd
      subst hlook hupd
      exact hw.elim id (fun hu => by rw [hv] at hu; cases hu)
    · rw [Val.lookup_prepend] at hlook; cases δ <;> simp [Val.lookup] at hlook
  | borrowMut ℓ v₀ _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook
      simp only [Val.update, Option.some.injEq] at hupd
      subst hlook hupd
      exact hw.elim id (fun hu => by cases hu)
    · rw [Val.update_prepend] at hupd
      cases δ <;> simp at hupd
      rcases hupd with ⟨_, _, rfl⟩
      rfl
  | left v₀ τ₁ ih | right v₀ τ₁ ih =>
    simp only [Val.hasOuterLoan] at hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook
      simp only [Val.update, Option.some.injEq] at hupd
      subst hlook hupd
      exact hw.elim id (fun hu => by simp [Val.hasOuterLoan, hv] at hu)
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ <;> simp [Val.lookup] at hlook hupd
      rcases hupd with ⟨v'₀, hv'₀, rfl⟩
      simpa [Val.hasOuterLoan] using ih hv hlook hv'₀
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.hasOuterLoan, Bool.or_eq_false_iff] at hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook
      simp only [Val.update, Option.some.injEq] at hupd
      subst hlook hupd
      exact hw.elim id (fun hu => by simp [Val.hasOuterLoan, hv.1, hv.2] at hu)
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ <;> simp [Val.lookup] at hlook hupd
      · rcases hupd with ⟨v'₀, hv'₀, rfl⟩
        simp [Val.hasOuterLoan, ih₀ hv.1 hlook hv'₀, hv.2]
      · rcases hupd with ⟨v'₁, hv'₁, rfl⟩
        simp [Val.hasOuterLoan, hv.1, ih₁ hv.2 hlook hv'₁]

private def MoveValueRel (h_mv : Hole) (u : Unnamed) (τ_mv : Ty) (Ω_l Ω_r : State) : Prop :=
  h_mv.insideBorrowedValue = Bool.false ∧
  h_mv.insideAbs = Bool.false ∧
  ∃ v_mv Ω₁,
    Ω_l.lookup h_mv = some v_mv ∧
    v_mv.hasOuterLoan = Bool.false ∧
    Ω_l.update h_mv (.bot τ_mv) = some Ω₁ ∧
    Ω₁ (.unnamed u) = Option.none ∧
    v_mv.sizeof = τ_mv.sizeof ∧
    Ω_r = Ω₁.set (.unnamed u) v_mv

private theorem MoveValueRel.toStateRel {h_mv : Hole} {u : Unnamed} {τ_mv : Ty} {Ω_l Ω_r : State}
    (hm : MoveValueRel h_mv u τ_mv Ω_l Ω_r) : StateRel Ω_l Ω_r := by
  obtain ⟨hnotBor, hnotAbs, v_mv, Ω₁, hlook, hnoOuter, hupd, hfresh, hsize, rfl⟩ := hm
  exact StateRel.moveValue hlook hnoOuter hnotBor hnotAbs hupd hfresh hsize

private theorem MoveValueRel.step_pullback
    {h_mv h : Hole} {u : Unnamed} {τ_mv : Ty} {Ω_l Ω_r Ω'_r : State} {u_val w_val : Val}
    (hm : MoveValueRel h_mv u τ_mv Ω_l Ω_r)
    (hlook : Ω_r.lookup h = some u_val)
    (hupd : Ω_r.update h w_val = some Ω'_r)
    (hbot_guard : ∀ vh, u_val.lookup vh = some (.bot τ_mv) →
      ∃ δ vh', vh = Hole.ValHole.prepend δ vh' ∧ δ.isBorrowed = Bool.true)
    (hsize_w : w_val.sizeof = u_val.sizeof)
    (houter_w : w_val.hasOuterLoan = Bool.false ∨ u_val.hasOuterLoan = Bool.true) :
    ∃ Ω'_l,
      Ω_l.lookup (h.replaceIdRoot (.unnamed u) h_mv) = some u_val ∧
      Ω_l.update (h.replaceIdRoot (.unnamed u) h_mv) w_val = some Ω'_l ∧
      MoveValueRel h_mv u τ_mv Ω'_l Ω'_r := by
  obtain ⟨hnotBor, hnotAbs, v_mv, Ω₁, hlook_mv, hnoOuter, hupd_mv, hfresh_u, hsize_mv, rfl⟩ := hm
  by_cases hroot : h.root = .id (.unnamed u)
  · obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
    rw [hroot, Hole.ofRoot] at h_eq
    subst h_eq
    rw [Hole.replaceIdRoot_id_append]
    have hlook_u : (Ω₁.set (.unnamed u) v_mv).lookup (.id (.unnamed u)) = some v_mv :=
      State.set_self Ω₁ (.unnamed u) v_mv
    have hv_look : v_mv.lookup vh = some u_val := by
      rwa [State.lookup_append hlook_u vh] at hlook
    obtain ⟨v'_mv, hv_upd, hupd_u⟩ := State.update_append_inv hlook_u vh hupd
    simp only [State.update, State.set_set_self, Option.some.injEq] at hupd_u
    subst hupd_u
    have hlook'_l : Ω_l.lookup (h_mv.append vh) = some u_val := by
      rw [State.lookup_append hlook_mv vh]; exact hv_look
    obtain ⟨Ω'_l, hupd_mv', hlook_mv'⟩ := State.update_lookup_self hlook_mv v'_mv
    have hupd'_l : Ω_l.update (h_mv.append vh) w_val = some Ω'_l := by
      rw [State.update_append hlook_mv vh hv_upd]; exact hupd_mv'
    have hupd_bot' : Ω'_l.update h_mv (.bot τ_mv) = some Ω₁ :=
      (State.update_idem hupd_mv' _).trans hupd_mv
    have hsize' : v'_mv.sizeof = τ_mv.sizeof := by
      rw [Val.update_sizeof_eq hv_look hv_upd hsize_w, hsize_mv]
    have houter' : v'_mv.hasOuterLoan = Bool.false :=
      Val.hasOuterLoan_of_update hnoOuter hv_look hv_upd houter_w
    exact ⟨Ω'_l, hlook'_l, hupd'_l, hnotBor, hnotAbs, v'_mv, Ω₁,
      hlook_mv', houter', hupd_bot', hfresh_u, hsize', rfl⟩
  · rw [Hole.replaceIdRoot_eq_self hroot]
    have hlook₁ : Ω₁.lookup h = some u_val := by
      rwa [State.lookup_set_ne_root Ω₁ v_mv hroot] at hlook
    have hlook_bot : Ω₁.lookup h_mv = some (.bot τ_mv) := State.lookup_of_update hupd_mv
    have hdisj : h_mv.Disjoint h := by
      rcases Hole.trichotomy_of_lookup_isAtomic hlook_bot Val.isAtomic_bot hlook₁ with
        ⟨vh, heq⟩ | hdisj
      · exfalso
        rw [heq, State.lookup_append hlook₁ vh] at hlook_bot
        obtain ⟨δ, vh', rfl, hbor_δ⟩ := hbot_guard vh hlook_bot
        rw [Hole.append_prepend] at heq
        have hin : h_mv.insideBorrowedValue = Bool.true := by
          rw [heq, Hole.insideBorrowedValue_append, Hole.insideBorrowedValue, hbor_δ]
          simp
        rw [hnotBor] at hin; cases hin
      · exact hdisj
    have hlook_l : Ω_l.lookup h = some u_val := by
      rwa [State.lookup_of_update_disjoint hdisj hupd_mv] at hlook₁
    rw [State.update_set_ne_root Ω₁ v_mv w_val hroot] at hupd
    cases hupd₁ : Ω₁.update h w_val with
    | none => simp [hupd₁] at hupd
    | some Ω'₁ =>
      simp only [hupd₁, Option.map_some, Option.some.injEq] at hupd
      subst hupd
      obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l w_val
      obtain ⟨Ω_end, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj hupd_mv hupd_l
      rw [hupd₁] at hc₁; injection hc₁ with hEq; subst hEq
      have hlook_mv' : Ω'_l.lookup h_mv = some v_mv := by
        rw [State.lookup_of_update_disjoint hdisj.symm hupd_l, hlook_mv]
      have hfresh_u' : Ω'₁ (.unnamed u) = Option.none := by
        rw [State.update_apply_ne_root hupd₁ hroot, hfresh_u]
      exact ⟨Ω'_l, hlook_l, hupd_l, hnotBor, hnotAbs, v_mv, Ω'₁,
        hlook_mv', hnoOuter, hc₂, hfresh_u', hsize_mv, rfl⟩

private theorem MoveValueRel.freshLoan {h_mv : Hole} {u : Unnamed} {τ_mv : Ty} {Ω_l Ω_r : State} {ℓ : Loan}
    (hm : MoveValueRel h_mv u τ_mv Ω_l Ω_r) (hf : Ω_r.FreshLoan ℓ) : Ω_l.FreshLoan ℓ := by
  obtain ⟨_, hnotAbs, v_mv, Ω₁, hlook_mv, _, hupd_mv, hfresh_u, _, rfl⟩ := hm
  have hv_no : v_mv.containsLoan ℓ = Bool.false :=
    hf.containsLoan_false_of_lookup (h := .id (.unnamed u)) (State.set_self Ω₁ (.unnamed u) v_mv)
  have hf₁ : Ω₁.FreshLoan ℓ := by
    rintro (⟨id', w, hget, hcon⟩ | hA)
    · by_cases hid : id' = .unnamed u
      · subst hid; rw [hfresh_u] at hget; cases hget
      · exact hf (Or.inl ⟨id', w, by rw [State.set_ne Ω₁ v_mv hid, hget], hcon⟩)
    · exact hf (Or.inr hA)
  exact State.FreshLoan.of_lookup_false_update hlook_mv hupd_mv hv_no
    (fun _ hc => by rw [Hole.absId?_eq_none_of_not_insideAbs hnotAbs] at hc; cases hc) hf₁

private theorem MoveValueRel.not_containsBorrowShrRes
    {h_mv : Hole} {u : Unnamed} {τ_mv : Ty} {Ω_l Ω_r : State} {ℓ : Loan}
    (hm : MoveValueRel h_mv u τ_mv Ω_l Ω_r) (hno : ¬ Ω_r.containsBorrowShrRes ℓ) :
    ¬ Ω_l.containsBorrowShrRes ℓ := by
  obtain ⟨_, hnotAbs, v_mv, Ω₁, hlook_mv, _, hupd_mv, hfresh_u, _, rfl⟩ := hm
  have hv_no : v_mv.containsBorrowShrRes ℓ = Bool.false := by
    cases hc : v_mv.containsBorrowShrRes ℓ with
    | false => rfl
    | true => exact False.elim (hno (Or.inl ⟨.unnamed u, v_mv, State.set_self Ω₁ _ v_mv, hc⟩))
  have hno₁ : ¬ Ω₁.containsBorrowShrRes ℓ := by
    rintro (⟨id', w, hget, hcon⟩ | hA)
    · by_cases hid : id' = .unnamed u
      · subst hid; rw [hfresh_u] at hget; cases hget
      · exact hno (Or.inl ⟨id', w, by rw [State.set_ne Ω₁ v_mv hid, hget], hcon⟩)
    · exact hno (Or.inr hA)
  exact State.not_containsBorrowShrRes_of_lookup_false_update hlook_mv hupd_mv hv_no
    (fun _ hc => by rw [Hole.absId?_eq_none_of_not_insideAbs hnotAbs] at hc; cases hc) hno₁

private theorem MoveValueRel.freshSym {h_mv : Hole} {u : Unnamed} {τ_mv : Ty} {Ω_l Ω_r : State} {σ : SymId}
    (hm : MoveValueRel h_mv u τ_mv Ω_l Ω_r) (hf : Ω_r.FreshSym σ) : Ω_l.FreshSym σ := by
  obtain ⟨_, hnotAbs, v_mv, Ω₁, hlook_mv, _, hupd_mv, hfresh_u, _, rfl⟩ := hm
  have hv_no : v_mv.containsSym σ = Bool.false :=
    hf.containsSym_false_of_lookup (h := .id (.unnamed u)) (State.set_self Ω₁ (.unnamed u) v_mv)
  have hf₁ : Ω₁.FreshSym σ := by
    rintro (⟨id', w, hget, hcon⟩ | hA)
    · by_cases hid : id' = .unnamed u
      · subst hid; rw [hfresh_u] at hget; cases hget
      · exact hf (Or.inl ⟨id', w, by rw [State.set_ne Ω₁ v_mv hid, hget], hcon⟩)
    · exact hf (Or.inr hA)
  exact State.FreshSym.of_lookup_false_update hlook_mv hupd_mv hv_no
    (fun _ hc => by rw [Hole.absId?_eq_none_of_not_insideAbs hnotAbs] at hc; cases hc) hf₁

private theorem MoveValueRel.uniqueAbsIn {h_mv h : Hole} {u : Unnamed} {τ_mv : Ty} {Ω_l Ω_r : State}
    (hm : MoveValueRel h_mv u τ_mv Ω_l Ω_r) (hu : h.UniqueAbsIn Ω_r) :
    (h.replaceIdRoot (.unnamed u) h_mv).UniqueAbsIn Ω_l := by
  obtain ⟨_, hnotAbs, v_mv, Ω₁, _, _, hupd_mv, _, _, rfl⟩ := hm
  by_cases hr : h.root = .id (.unnamed u)
  · obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
    rw [hr, Hole.ofRoot] at h_eq
    rw [h_eq, Hole.replaceIdRoot_id_append]
    exact Hole.uniqueAbsIn_of_insideAbs_false (by rw [Hole.insideAbs_append]; exact hnotAbs)
  · rw [Hole.replaceIdRoot_eq_self hr]
    exact Hole.uniqueAbsIn_of_update_inv hupd_mv ((Hole.uniqueAbsIn_set h Ω₁ (.unnamed u) v_mv).mp hu)

private def Hole.unwrapIdBorrowMut : Hole → Ident → Hole → Hole
  | .id i, _, _ => .id i
  | .abs a idx, _, _ => .abs a idx
  | .step h δ, target, rep =>
    if h = .id target ∧ δ = .borrowMut then
      rep
    else
      .step (h.unwrapIdBorrowMut target rep) δ

private theorem Hole.unwrapIdBorrowMut_eq_self {target : Ident} {rep h : Hole}
    (hne : h.root ≠ .id target) : h.unwrapIdBorrowMut target rep = h := by
  induction h with
  | id _ | abs _ _ => rfl
  | step h δ ih =>
    have hc : ¬ (h = .id target ∧ δ = .borrowMut) := by
      rintro ⟨rfl, _⟩; exact hne rfl
    simp [Hole.unwrapIdBorrowMut, hc, ih hne]

private theorem Hole.unwrapIdBorrowMut_step_append (target : Ident) (rep : Hole) (vh : ValHole) :
    ((Hole.step (.id target) .borrowMut).append vh).unwrapIdBorrowMut target rep = rep.append vh := by
  induction vh with
  | here => simp [Hole.unwrapIdBorrowMut]
  | step vh δ ih =>
    have hne : (Hole.step (.id target) .borrowMut).append vh ≠ .id target := by
      intro heq
      have hd := congrArg Hole.depth heq
      simp [Hole.depth] at hd
    simp [Hole.append, Hole.unwrapIdBorrowMut, hne, ih]

private theorem Hole.insideAbs_unwrapIdBorrowMut {target : Ident} {rep h : Hole}
    (hrep : rep.insideAbs = Bool.false) :
    (h.unwrapIdBorrowMut target rep).insideAbs = h.insideAbs := by
  induction h with
  | id _ | abs _ _ => rfl
  | step h δ ih =>
    simp only [Hole.unwrapIdBorrowMut]
    split
    · rename_i hc; rw [hc.1]; simp [hrep, Hole.insideAbs]
    · simp [Hole.insideAbs, ih]

private theorem Hole.insideSharedValue_unwrapIdBorrowMut_false {target : Ident} {rep h : Hole}
    (hrep : rep.insideSharedValue = Bool.false)
    (hh : h.insideSharedValue = Bool.false) :
    (h.unwrapIdBorrowMut target rep).insideSharedValue = Bool.false := by
  induction h with
  | id _ | abs _ _ => rfl
  | step h δ ih =>
    simp only [Hole.insideSharedValue, Bool.or_eq_false_iff] at hh
    simp only [Hole.unwrapIdBorrowMut]
    split
    · exact hrep
    · simp [Hole.insideSharedValue, hh.1, ih hh.2]

private def FreshMutLoanRel (h_m : Hole) (ℓ_m : Loan) (τ_m : Ty) (u : Unnamed) (Ω_l Ω_r : State) : Prop :=
  h_m.insideSharedValue = Bool.false ∧
  h_m.insideAbs = Bool.false ∧
  Ω_l.FreshLoan ℓ_m ∧
  ∃ v_m Ω₁,
    Ω_l.lookup h_m = some v_m ∧
    Ω_l.update h_m (.loanMut ℓ_m τ_m) = some Ω₁ ∧
    Ω₁ (.unnamed u) = Option.none ∧
    v_m.sizeof = τ_m.sizeof ∧
    Ω_r = Ω₁.set (.unnamed u) (.borrowMut ℓ_m v_m)

private theorem FreshMutLoanRel.toStateRel
    {h_m : Hole} {ℓ_m : Loan} {τ_m : Ty} {u : Unnamed} {Ω_l Ω_r : State}
    (hm : FreshMutLoanRel h_m ℓ_m τ_m u Ω_l Ω_r) : StateRel Ω_l Ω_r := by
  obtain ⟨hnotShr, hnotAbs, hfreshL, v_m, Ω₁, hlook, hupd, hfreshU, hsize, rfl⟩ := hm
  exact StateRel.freshMutLoan hlook hfreshL hupd hfreshU hsize hnotShr hnotAbs

private theorem FreshMutLoanRel.step_pullback
    {h_m h : Hole} {ℓ_m : Loan} {τ_m : Ty} {u : Unnamed} {Ω_l Ω_r Ω'_r : State} {u_val w_val : Val}
    (hm : FreshMutLoanRel h_m ℓ_m τ_m u Ω_l Ω_r)
    (hlook : Ω_r.lookup h = some u_val)
    (hupd : Ω_r.update h w_val = some Ω'_r)
    (hne_u : h ≠ .id (.unnamed u))
    (hlm_guard : ∀ vh, u_val.lookup vh = some (.loanMut ℓ_m τ_m) →
      vh ≠ .here ∧ ∃ vh', vh = Hole.ValHole.prepend .loanShr vh')
    (hsize_w : w_val.sizeof = u_val.sizeof)
    (hw_noLoan : w_val.containsLoan ℓ_m = Bool.false) :
    ∃ Ω'_l,
      Ω_l.lookup (h.unwrapIdBorrowMut (.unnamed u) h_m) = some u_val ∧
      Ω_l.update (h.unwrapIdBorrowMut (.unnamed u) h_m) w_val = some Ω'_l ∧
      FreshMutLoanRel h_m ℓ_m τ_m u Ω'_l Ω'_r := by
  obtain ⟨hnotShr, hnotAbs, hfreshL, v_m, Ω₁, hlook_m, hupd_m, hfreshU, hsize_m, rfl⟩ := hm
  by_cases hroot : h.root = .id (.unnamed u)
  · obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
    rw [hroot, Hole.ofRoot] at h_eq
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · exact False.elim (hne_u h_eq)
    · have hlook_u : (Ω₁.set (.unnamed u) (.borrowMut ℓ_m v_m)).lookup (.id (.unnamed u)) =
          some (.borrowMut ℓ_m v_m) := State.set_self Ω₁ (.unnamed u) _
      have hl := hlook
      rw [h_eq, State.lookup_append hlook_u, Val.lookup_prepend] at hl
      cases δ <;> simp [Val.lookup] at hl
      rw [h_eq] at hupd
      obtain ⟨w_u, hw_upd, hupd_u⟩ :=
        State.update_append_inv hlook_u (Hole.ValHole.prepend .borrowMut vh') hupd
      rw [Hole.append_prepend] at h_eq
      subst h_eq
      rw [Hole.unwrapIdBorrowMut_step_append]
      rw [Val.update_prepend] at hw_upd
      rcases Option.map_eq_some_iff.mp hw_upd with ⟨v'_m, hv_upd, rfl⟩
      simp only [State.update, State.set_set_self, Option.some.injEq] at hupd_u
      subst hupd_u
      have hlook'_l : Ω_l.lookup (h_m.append vh') = some u_val := by
        rw [State.lookup_append hlook_m vh']; exact hl
      obtain ⟨Ω'_l, hupd_m', hlook_m'⟩ := State.update_lookup_self hlook_m v'_m
      have hupd'_l : Ω_l.update (h_m.append vh') w_val = some Ω'_l := by
        rw [State.update_append hlook_m vh' hv_upd]; exact hupd_m'
      have hupd_lm' : Ω'_l.update h_m (.loanMut ℓ_m τ_m) = some Ω₁ :=
        (State.update_idem hupd_m' _).trans hupd_m
      have hsize' : v'_m.sizeof = τ_m.sizeof := by
        rw [Val.update_sizeof_eq hl hv_upd hsize_w, hsize_m]
      have hfreshL' : Ω'_l.FreshLoan ℓ_m :=
        State.FreshLoan.of_update hfreshL hupd'_l hw_noLoan
      exact ⟨Ω'_l, hlook'_l, hupd'_l, hnotShr, hnotAbs, hfreshL', v'_m, Ω₁,
        hlook_m', hupd_lm', hfreshU, hsize', rfl⟩
  · rw [Hole.unwrapIdBorrowMut_eq_self hroot]
    have hlook₁ : Ω₁.lookup h = some u_val := by
      rwa [State.lookup_set_ne_root Ω₁ _ hroot] at hlook
    have hlook_lm : Ω₁.lookup h_m = some (.loanMut ℓ_m τ_m) := State.lookup_of_update hupd_m
    have hdisj : h_m.Disjoint h := by
      rcases Hole.trichotomy_of_lookup_isAtomic hlook_lm (Val.isAtomic_loanMut ℓ_m) hlook₁ with
        ⟨vh, heq⟩ | hdisj
      · exfalso
        rw [heq, State.lookup_append hlook₁ vh] at hlook_lm
        obtain ⟨_, vh', rfl⟩ := hlm_guard vh hlook_lm
        rw [Hole.append_prepend] at heq
        have hin : h_m.insideSharedValue = Bool.true := by
          rw [heq]; exact Hole.insideSharedValue_step_loanShr_append h vh'
        rw [hnotShr] at hin; cases hin
      · exact hdisj
    have hlook_l : Ω_l.lookup h = some u_val := by
      rwa [State.lookup_of_update_disjoint hdisj hupd_m] at hlook₁
    rw [State.update_set_ne_root Ω₁ _ w_val hroot] at hupd
    cases hupd₁ : Ω₁.update h w_val with
    | none => simp [hupd₁] at hupd
    | some Ω'₁ =>
      simp only [hupd₁, Option.map_some, Option.some.injEq] at hupd
      subst hupd
      obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l w_val
      obtain ⟨Ω_end, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj hupd_m hupd_l
      rw [hupd₁] at hc₁; injection hc₁ with hEq; subst hEq
      have hlook_m' : Ω'_l.lookup h_m = some v_m := by
        rw [State.lookup_of_update_disjoint hdisj.symm hupd_l, hlook_m]
      have hfreshU' : Ω'₁ (.unnamed u) = Option.none := by
        rw [State.update_apply_ne_root hupd₁ hroot, hfreshU]
      have hfreshL' : Ω'_l.FreshLoan ℓ_m :=
        State.FreshLoan.of_update hfreshL hupd_l hw_noLoan
      exact ⟨Ω'_l, hlook_l, hupd_l, hnotShr, hnotAbs, hfreshL', v_m, Ω'₁,
        hlook_m', hc₂, hfreshU', hsize_m, rfl⟩

private theorem FreshMutLoanRel.freshLoan
    {h_m : Hole} {ℓ_m ℓ : Loan} {τ_m : Ty} {u : Unnamed} {Ω_l Ω_r : State}
    (hm : FreshMutLoanRel h_m ℓ_m τ_m u Ω_l Ω_r) (hf : Ω_r.FreshLoan ℓ) : Ω_l.FreshLoan ℓ := by
  obtain ⟨_, hnotAbs, _, v_m, Ω₁, hlook_m, hupd_m, hfreshU, _, rfl⟩ := hm
  have hv_bor : (Val.borrowMut ℓ_m v_m).containsLoan ℓ = Bool.false :=
    hf.containsLoan_false_of_lookup (h := .id (.unnamed u)) (State.set_self Ω₁ (.unnamed u) _)
  have hv_no : v_m.containsLoan ℓ = Bool.false := by
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hv_bor; exact hv_bor.2
  have hf₁ : Ω₁.FreshLoan ℓ := by
    rintro (⟨id', w, hget, hcon⟩ | hA)
    · by_cases hid : id' = .unnamed u
      · subst hid; rw [hfreshU] at hget; cases hget
      · exact hf (Or.inl ⟨id', w, by rw [State.set_ne Ω₁ _ hid, hget], hcon⟩)
    · exact hf (Or.inr hA)
  exact State.FreshLoan.of_lookup_false_update hlook_m hupd_m hv_no
    (fun _ hc => by rw [Hole.absId?_eq_none_of_not_insideAbs hnotAbs] at hc; cases hc) hf₁

private theorem FreshMutLoanRel.not_containsBorrowShrRes
    {h_m : Hole} {ℓ_m ℓ : Loan} {τ_m : Ty} {u : Unnamed} {Ω_l Ω_r : State}
    (hm : FreshMutLoanRel h_m ℓ_m τ_m u Ω_l Ω_r) (hno : ¬ Ω_r.containsBorrowShrRes ℓ) :
    ¬ Ω_l.containsBorrowShrRes ℓ := by
  obtain ⟨_, hnotAbs, _, v_m, Ω₁, hlook_m, hupd_m, hfreshU, _, rfl⟩ := hm
  have hv_no : v_m.containsBorrowShrRes ℓ = Bool.false := by
    cases hc : v_m.containsBorrowShrRes ℓ with
    | false => rfl
    | true =>
      exact False.elim (hno (Or.inl ⟨.unnamed u, .borrowMut ℓ_m v_m,
        State.set_self Ω₁ _ _, by simp [Val.containsBorrowShrRes, hc]⟩))
  have hno₁ : ¬ Ω₁.containsBorrowShrRes ℓ := by
    rintro (⟨id', w, hget, hcon⟩ | hA)
    · by_cases hid : id' = .unnamed u
      · subst hid; rw [hfreshU] at hget; cases hget
      · exact hno (Or.inl ⟨id', w, by rw [State.set_ne Ω₁ _ hid, hget], hcon⟩)
    · exact hno (Or.inr hA)
  exact State.not_containsBorrowShrRes_of_lookup_false_update hlook_m hupd_m hv_no
    (fun _ hc => by rw [Hole.absId?_eq_none_of_not_insideAbs hnotAbs] at hc; cases hc) hno₁

private theorem FreshMutLoanRel.freshSym
    {h_m : Hole} {ℓ_m : Loan} {τ_m : Ty} {u : Unnamed} {Ω_l Ω_r : State} {σ : SymId}
    (hm : FreshMutLoanRel h_m ℓ_m τ_m u Ω_l Ω_r) (hf : Ω_r.FreshSym σ) : Ω_l.FreshSym σ := by
  obtain ⟨_, hnotAbs, _, v_m, Ω₁, hlook_m, hupd_m, hfreshU, _, rfl⟩ := hm
  have hv_bor : (Val.borrowMut ℓ_m v_m).containsSym σ = Bool.false :=
    hf.containsSym_false_of_lookup (h := .id (.unnamed u)) (State.set_self Ω₁ (.unnamed u) _)
  have hv_no : v_m.containsSym σ = Bool.false := hv_bor
  have hf₁ : Ω₁.FreshSym σ := by
    rintro (⟨id', w, hget, hcon⟩ | hA)
    · by_cases hid : id' = .unnamed u
      · subst hid; rw [hfreshU] at hget; cases hget
      · exact hf (Or.inl ⟨id', w, by rw [State.set_ne Ω₁ _ hid, hget], hcon⟩)
    · exact hf (Or.inr hA)
  exact State.FreshSym.of_lookup_false_update hlook_m hupd_m hv_no
    (fun _ hc => by rw [Hole.absId?_eq_none_of_not_insideAbs hnotAbs] at hc; cases hc) hf₁

private theorem FreshMutLoanRel.uniqueAbsIn
    {h_m h : Hole} {ℓ_m : Loan} {τ_m : Ty} {u : Unnamed} {Ω_l Ω_r : State}
    (hm : FreshMutLoanRel h_m ℓ_m τ_m u Ω_l Ω_r) (hu : h.UniqueAbsIn Ω_r) :
    (h.unwrapIdBorrowMut (.unnamed u) h_m).UniqueAbsIn Ω_l := by
  obtain ⟨_, hnotAbs, _, v_m, Ω₁, _, hupd_m, _, _, rfl⟩ := hm
  by_cases hr : h.root = .id (.unnamed u)
  · have hnotAbs_h : h.insideAbs = Bool.false := Hole.insideAbs_eq_false_of_root_id hr
    exact Hole.uniqueAbsIn_of_insideAbs_false
      (by rw [Hole.insideAbs_unwrapIdBorrowMut hnotAbs]; exact hnotAbs_h)
  · rw [Hole.unwrapIdBorrowMut_eq_self hr]
    exact Hole.uniqueAbsIn_of_update_inv hupd_m
      ((Hole.uniqueAbsIn_set h Ω₁ (.unnamed u) (.borrowMut ℓ_m v_m)).mp hu)

/-! ### 8. `Reorg.activateReserved` Edge Helpers and `activateReserved_edge_holds` -/

private def IsActivateReservedStepOn (ℓ : Loan) (Ω Ω' : State) : Prop :=
  ∃ Ω₁ Ω₂ Ω₃ h_loan h_borrow τ v,
    Ω.lookup h_loan = some (.loanShr ℓ v) ∧
    Ω.lookup h_borrow = some (.borrowRes ℓ) ∧
    h_loan.insideAbs = Bool.false ∧
    h_borrow.insideAbs = Bool.false ∧
    v.canEndMutBor = Bool.true ∧
    h_loan.insideSharedValue = Bool.false ∧
    Ω.update h_borrow .bot = some Ω₁ ∧
    Ω₁.update h_loan v = some Ω₂ ∧
    Ω₂.FreshLoan ℓ ∧
    Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃ ∧
    Ω₃.update h_loan (.loanMut ℓ τ) = some Ω' ∧
    v.sizeof = τ.sizeof

private theorem IsActivateReservedStepOn.toStep {ℓ : Loan} {Ω Ω' : State}
    (h : IsActivateReservedStepOn ℓ Ω Ω') : IsActivateReservedStep Ω Ω' := by
  obtain ⟨Ω₁, Ω₂, Ω₃, h_loan, h_borrow, τ, v, rest⟩ := h
  exact ⟨Ω₁, Ω₂, Ω₃, h_loan, h_borrow, ℓ, τ, v, rest⟩

private theorem activateReserved_disj_bor_loan
    {Ω : State} {h_loan h_borrow : Hole} {ℓ : Loan} {v : Val}
    (hloan : Ω.lookup h_loan = some (.loanShr ℓ v))
    (hbor : Ω.lookup h_borrow = some (.borrowRes ℓ))
    (hvalid : v.canEndMutBor = Bool.true) :
    h_borrow.Disjoint h_loan := by
  rcases Hole.trichotomy_of_lookup_isAtomic hbor (Val.isAtomic_borrowRes ℓ) hloan with
    ⟨vh, rfl⟩ | hdisj
  · exfalso
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Hole.append] at hbor; rw [hbor] at hloan; cases hloan
    · have hbr := hbor
      rw [State.lookup_append hloan, Val.lookup_prepend] at hbr
      cases δ <;> try (simp [Val.lookup] at hbr)
      have hv_look : v.lookup vh' = some (.borrowRes ℓ) := by simpa [Val.lookup] using hbr
      have hc := Val.canEndMutBor_of_lookup hvalid hv_look
      simp [Val.canEndMutBor] at hc
  · exact hdisj

private theorem activateReserved_comm_borrowResStep
    {Ω_l Ω_r Ω'_r : State} {h_b : Hole} {ℓ₀ ℓ₁ ℓ : Loan}
    (hlook_b : Ω_l.lookup h_b = some (.borrowRes ℓ₀))
    (hupd_b : Ω_l.update h_b (.borrowRes ℓ₁) = some Ω_r)
    (huniq_b : h_b.UniqueAbsIn Ω_l)
    (hne₀ : ℓ ≠ ℓ₀) (hne₁ : ℓ ≠ ℓ₁)
    (hstep : IsActivateReservedStepOn ℓ Ω_r Ω'_r) :
    ∃ Ω'_l, IsActivateReservedStepOn ℓ Ω_l Ω'_l ∧
      ∃ h'_b, Ω'_l.lookup h'_b = some (.borrowRes ℓ₀) ∧
        Ω'_l.update h'_b (.borrowRes ℓ₁) = some Ω'_r ∧ h'_b.UniqueAbsIn Ω'_l := by
  obtain ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_borrow, τ, v_r,
    hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
    hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize⟩ := hstep
  have hlook_b_r : Ω_r.lookup h_b = some (.borrowRes ℓ₁) := State.lookup_of_update hupd_b
  have hdisj_bor : h_b.Disjoint h_borrow := by
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_b_r (Val.isAtomic_borrowRes ℓ₁) hbor with
      ⟨vh, rfl⟩ | hdisj
    · exfalso
      rw [State.lookup_append hbor vh] at hlook_b_r
      obtain ⟨rfl, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowRes ℓ) hlook_b_r
      cases heq; exact hne₁ rfl
    · exact hdisj
  have hdisj_loan : h_b.Disjoint h_loan := by
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_b_r (Val.isAtomic_borrowRes ℓ₁) hloan with
      ⟨vh, rfl⟩ | hdisj
    · exfalso
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp [Hole.append] at hlook_b_r; rw [hlook_b_r] at hloan; cases hloan
      · rw [State.lookup_append hloan, Val.lookup_prepend] at hlook_b_r
        cases δ <;> try (simp [Val.lookup] at hlook_b_r)
        have hv_look : v_r.lookup vh' = some (.borrowRes ℓ₁) := by simpa [Val.lookup] using hlook_b_r
        have hc := Val.canEndMutBor_of_lookup hvalid hv_look
        simp [Val.canEndMutBor] at hc
    · exact hdisj
  have hdisj_bor_loan := activateReserved_disj_bor_loan hloan hbor hvalid
  have hbor_l : Ω_l.lookup h_borrow = some (.borrowRes ℓ) := by
    rwa [State.lookup_of_update_disjoint hdisj_bor hupd_b] at hbor
  have hloan_l : Ω_l.lookup h_loan = some (.loanShr ℓ v_r) := by
    rwa [State.lookup_of_update_disjoint hdisj_loan hupd_b] at hloan
  obtain ⟨Ω₁_l, hclear₁_l, _⟩ := State.update_lookup_self hbor_l .bot
  have hloan_1l : Ω₁_l.lookup h_loan = some (.loanShr ℓ v_r) := by
    rw [State.lookup_of_update_disjoint hdisj_bor_loan hclear₁_l, hloan_l]
  obtain ⟨Ω₂_l, hclear₂_l, _⟩ := State.update_lookup_self hloan_1l v_r
  obtain ⟨Ω₁_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj_bor hupd_b hclear₁_l
  rw [hclear₁] at hc₁; injection hc₁ with e1; subst e1
  obtain ⟨Ω₂_mid, hd₁, hd₂⟩ := State.update_comm_of_disjoint hdisj_loan hc₂ hclear₂_l
  rw [hclear₂] at hd₁; injection hd₁ with e2; subst e2
  have hlook_2_b : Ω₂_l.lookup h_b = some (.borrowRes ℓ₀) := by
    rw [State.lookup_of_update_disjoint hdisj_loan.symm hclear₂_l,
        State.lookup_of_update_disjoint hdisj_bor.symm hclear₁_l, hlook_b]
  have huniq_2 : ∀ a, h_b.root.absId? = some a → Ω₂_l.abs.countP (fun B => B.absId == a) ≤ 1 :=
    fun a ha => by
      rw [State.countP_absId_eq_of_update a hclear₂_l, State.countP_absId_eq_of_update a hclear₁_l]
      exact Hole.uniqueAbsIn_iff_countP.mp huniq_b a ha
  have hnoLoan_l : Ω₂_l.FreshLoan ℓ :=
    State.FreshLoan.of_lookup_false_update hlook_2_b hd₂
      (by simp [Val.containsLoan, beq_false_of_ne hne₀]) huniq_2 hnoLoan
  obtain ⟨Ω₃_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l (.borrowMut ℓ v_r)
  have hloan_3l : Ω₃_l.lookup h_loan = some (.loanShr ℓ v_r) := by
    rw [State.lookup_of_update_disjoint hdisj_bor_loan hupd₁_l, hloan_l]
  obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_3l (.loanMut ℓ τ)
  obtain ⟨Ω₃_mid, he₁, he₂⟩ := State.update_comm_of_disjoint hdisj_bor hupd_b hupd₁_l
  rw [hupd₁] at he₁; injection he₁ with e3; subst e3
  obtain ⟨Ω'_mid, hf₁, hf₂⟩ := State.update_comm_of_disjoint hdisj_loan he₂ hupd₂_l
  rw [hupd₂] at hf₁; injection hf₁ with e4; subst e4
  have hlook'_b : Ω'_l.lookup h_b = some (.borrowRes ℓ₀) := by
    rw [State.lookup_of_update_disjoint hdisj_loan.symm hupd₂_l,
        State.lookup_of_update_disjoint hdisj_bor.symm hupd₁_l, hlook_b]
  exact ⟨Ω'_l,
    ⟨Ω₁_l, Ω₂_l, Ω₃_l, h_loan, h_borrow, τ, v_r,
      hloan_l, hbor_l, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
      hclear₁_l, hclear₂_l, hnoLoan_l, hupd₁_l, hupd₂_l, hsize⟩,
    h_b, hlook'_b, hf₂, (huniq_b.of_update hupd₁_l).of_update hupd₂_l⟩

private theorem Val.loanShr_of_update_ne_loanShr {w_l u w v_r : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : w_l.lookup vh = some u)
    (hupd : w_l.update vh w = some (.loanShr ℓ v_r))
    (hne : w ≠ .loanShr ℓ v_r) :
    ∃ v_l vh', w_l = .loanShr ℓ v_l ∧ vh = Hole.ValHole.prepend .loanShr vh' ∧
      v_l.lookup vh' = some u ∧ v_l.update vh' w = some v_r := by
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
  · simp only [Val.update, Option.some.injEq] at hupd
    exact False.elim (hne hupd)
  · cases w_l <;> rw [Val.update_prepend] at hupd <;> cases δ <;> simp at hupd
    rename_i ℓ' v_l
    rcases hupd with ⟨hv_upd, rfl⟩
    rw [Val.lookup_prepend] at hlook
    exact ⟨v_l, vh', rfl, rfl, by simpa [Val.lookup] using hlook, hv_upd⟩

private theorem activateReserved_comm_borrowShrStep
    {Ω_l Ω_r Ω'_r : State} {h_b : Hole} {ℓ₀ ℓ₁ ℓ : Loan}
    (hlook_b : Ω_l.lookup h_b = some (.borrowShr ℓ₀))
    (hupd_b : Ω_l.update h_b (.borrowShr ℓ₁) = some Ω_r)
    (huniq_b : h_b.UniqueAbsIn Ω_l)
    (hne₀ : ℓ ≠ ℓ₀) (_hne₁ : ℓ ≠ ℓ₁)
    (hstep : IsActivateReservedStepOn ℓ Ω_r Ω'_r) :
    ∃ Ω'_l, IsActivateReservedStepOn ℓ Ω_l Ω'_l ∧
      ∃ h'_b, Ω'_l.lookup h'_b = some (.borrowShr ℓ₀) ∧
        Ω'_l.update h'_b (.borrowShr ℓ₁) = some Ω'_r ∧ h'_b.UniqueAbsIn Ω'_l := by
  obtain ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_borrow, τ, v_r,
    hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
    hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize⟩ := hstep
  have hlook_b_r : Ω_r.lookup h_b = some (.borrowShr ℓ₁) := State.lookup_of_update hupd_b
  have hdisj_bor : h_b.Disjoint h_borrow := by
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_b_r (Val.isAtomic_borrowShr ℓ₁) hbor with
      ⟨vh, rfl⟩ | hdisj
    · exfalso
      rw [State.lookup_append hbor vh] at hlook_b_r
      obtain ⟨rfl, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowRes ℓ) hlook_b_r
      cases heq
    · exact hdisj
  have hdisj_bor_loan := activateReserved_disj_bor_loan hloan hbor hvalid
  have hbor_l : Ω_l.lookup h_borrow = some (.borrowRes ℓ) := by
    rwa [State.lookup_of_update_disjoint hdisj_bor hupd_b] at hbor
  rcases Hole.trichotomy_of_lookup_isAtomic hlook_b_r (Val.isAtomic_borrowShr ℓ₁) hloan with
    ⟨vh, rfl⟩ | hdisj_loan
  · cases hloan_l_opt : Ω_l.lookup h_loan with
    | none => rw [State.lookup_append_none hloan_l_opt] at hlook_b; contradiction
    | some w_l =>
      have hw_look : w_l.lookup vh = some (.borrowShr ℓ₀) := by
        rwa [State.lookup_append hloan_l_opt] at hlook_b
      obtain ⟨w_r, hw_upd, hupd_loan_r⟩ := State.update_append_inv hloan_l_opt vh hupd_b
      have hw_r_eq : w_r = .loanShr ℓ v_r :=
        Option.some.inj ((State.lookup_of_update hupd_loan_r).symm.trans hloan)
      subst hw_r_eq
      obtain ⟨v_l, vh', rfl, rfl, hv_look, hv_upd⟩ :=
        Val.loanShr_of_update_ne_loanShr hw_look hw_upd (by rintro ⟨⟩)
      have hvalid_l : v_l.canEndMutBor = Bool.true :=
        Val.canEndMutBor_of_lookup_update hv_look rfl hv_upd hvalid
      have hsize_l : v_l.sizeof = τ.sizeof := by
        have heq := Val.update_sizeof_eq hv_look hv_upd rfl
        omega
      obtain ⟨Ω₁_l, hclear₁_l, _⟩ := State.update_lookup_self hbor_l .bot
      have hloan_1l : Ω₁_l.lookup h_loan = some (.loanShr ℓ v_l) := by
        rw [State.lookup_of_update_disjoint hdisj_bor_loan hclear₁_l, hloan_l_opt]
      obtain ⟨Ω₂_l, hclear₂_l, hlook_2l⟩ := State.update_lookup_self hloan_1l v_l
      obtain ⟨Ω₁_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj_bor_loan hclear₁_l hupd_loan_r
      rw [hclear₁] at hc₂; injection hc₂ with e1; subst e1
      have hupd_2_to_r : Ω₂_l.update (h_loan.append vh') (.borrowShr ℓ₁) = some Ω₂_r := by
        rw [State.update_append hlook_2l vh' hv_upd]
        exact (State.update_idem hclear₂_l v_r).trans ((State.update_idem hc₁ v_r).symm.trans hclear₂)
      have hlook_2_vh : Ω₂_l.lookup (h_loan.append vh') = some (.borrowShr ℓ₀) := by
        rw [State.lookup_append hlook_2l]; exact hv_look
      have hnotAbs_2_vh : (h_loan.append vh').insideAbs = Bool.false := by
        rw [Hole.insideAbs_append]; exact hloanNotAbs
      have hnoLoan_l : Ω₂_l.FreshLoan ℓ :=
        State.FreshLoan.of_lookup_false_update hlook_2_vh hupd_2_to_r
          (by simp [Val.containsLoan, beq_false_of_ne hne₀])
          (fun _ hc => by rw [Hole.absId?_eq_none_of_not_insideAbs hnotAbs_2_vh] at hc; cases hc) hnoLoan
      obtain ⟨Ω₃_l, hupd₁_l, hlook_3l_bor⟩ := State.update_lookup_self hbor_l (.borrowMut ℓ v_l)
      have hloan_3l : Ω₃_l.lookup h_loan = some (.loanShr ℓ v_l) := by
        rw [State.lookup_of_update_disjoint hdisj_bor_loan hupd₁_l, hloan_l_opt]
      obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_3l (.loanMut ℓ τ)
      have hlook_final_bor : Ω'_l.lookup h_borrow = some (.borrowMut ℓ v_l) := by
        rw [State.lookup_of_update_disjoint hdisj_bor_loan.symm hupd₂_l, hlook_3l_bor]
      have hlook_final_vh : Ω'_l.lookup ((Hole.step h_borrow .borrowMut).append vh') = some (.borrowShr ℓ₀) := by
        have hstep_bor : Ω'_l.lookup (.step h_borrow .borrowMut) = some v_l := by
          simp [State.lookup, hlook_final_bor]
        rw [State.lookup_append hstep_bor]; exact hv_look
      have hupd_final_vh : Ω'_l.update ((Hole.step h_borrow .borrowMut).append vh') (.borrowShr ℓ₁) =
          some Ω'_r := by
        have hbor_upd : (Val.borrowMut ℓ v_l).update (Hole.ValHole.prepend .borrowMut vh') (.borrowShr ℓ₁) =
            some (.borrowMut ℓ v_r) := by
          rw [Val.update_prepend]; simp [hv_upd]
        rw [← Hole.append_prepend, State.update_append hlook_final_bor _ hbor_upd]
        obtain ⟨Ω_vr, h_vr, _⟩ := State.update_lookup_self hbor_l (.borrowMut ℓ v_r)
        obtain ⟨Ω₃_mid, he₁, he₂⟩ := State.update_comm_of_disjoint hdisj_bor_loan.symm hupd_loan_r h_vr
        rw [hupd₁] at he₁; injection he₁ with e3; subst e3
        have h_vr_loan : Ω_vr.update h_loan (.loanMut ℓ τ) = some Ω'_r :=
          (State.update_idem he₂ (.loanMut ℓ τ)).symm.trans hupd₂
        have h3l_bor : Ω₃_l.update h_borrow (.borrowMut ℓ v_r) = some Ω_vr :=
          (State.update_idem hupd₁_l (.borrowMut ℓ v_r)).trans h_vr
        obtain ⟨Ω_end, hf₁, hf₂⟩ := State.update_comm_of_disjoint hdisj_bor_loan.symm hupd₂_l h3l_bor
        rw [h_vr_loan] at hf₂; injection hf₂ with e4; subst e4
        exact hf₁
      exact ⟨Ω'_l,
        ⟨Ω₁_l, Ω₂_l, Ω₃_l, h_loan, h_borrow, τ, v_l,
          hloan_l_opt, hbor_l, hloanNotAbs, hborNotAbs, hvalid_l, hnotInShr,
          hclear₁_l, hclear₂_l, hnoLoan_l, hupd₁_l, hupd₂_l, hsize_l⟩,
        (Hole.step h_borrow .borrowMut).append vh', hlook_final_vh, hupd_final_vh,
        Hole.uniqueAbsIn_of_insideAbs_false (by rw [Hole.insideAbs_append]; exact hborNotAbs)⟩
  · have hloan_l : Ω_l.lookup h_loan = some (.loanShr ℓ v_r) := by
      rwa [State.lookup_of_update_disjoint hdisj_loan hupd_b] at hloan
    obtain ⟨Ω₁_l, hclear₁_l, _⟩ := State.update_lookup_self hbor_l .bot
    have hloan_1l : Ω₁_l.lookup h_loan = some (.loanShr ℓ v_r) := by
      rw [State.lookup_of_update_disjoint hdisj_bor_loan hclear₁_l, hloan_l]
    obtain ⟨Ω₂_l, hclear₂_l, _⟩ := State.update_lookup_self hloan_1l v_r
    obtain ⟨Ω₁_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj_bor hupd_b hclear₁_l
    rw [hclear₁] at hc₁; injection hc₁ with e1; subst e1
    obtain ⟨Ω₂_mid, hd₁, hd₂⟩ := State.update_comm_of_disjoint hdisj_loan hc₂ hclear₂_l
    rw [hclear₂] at hd₁; injection hd₁ with e2; subst e2
    have hlook_2_b : Ω₂_l.lookup h_b = some (.borrowShr ℓ₀) := by
      rw [State.lookup_of_update_disjoint hdisj_loan.symm hclear₂_l,
          State.lookup_of_update_disjoint hdisj_bor.symm hclear₁_l, hlook_b]
    have huniq_2 : ∀ a, h_b.root.absId? = some a → Ω₂_l.abs.countP (fun B => B.absId == a) ≤ 1 :=
      fun a ha => by
        rw [State.countP_absId_eq_of_update a hclear₂_l, State.countP_absId_eq_of_update a hclear₁_l]
        exact Hole.uniqueAbsIn_iff_countP.mp huniq_b a ha
    have hnoLoan_l : Ω₂_l.FreshLoan ℓ :=
      State.FreshLoan.of_lookup_false_update hlook_2_b hd₂
        (by simp [Val.containsLoan, beq_false_of_ne hne₀]) huniq_2 hnoLoan
    obtain ⟨Ω₃_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l (.borrowMut ℓ v_r)
    have hloan_3l : Ω₃_l.lookup h_loan = some (.loanShr ℓ v_r) := by
      rw [State.lookup_of_update_disjoint hdisj_bor_loan hupd₁_l, hloan_l]
    obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_3l (.loanMut ℓ τ)
    obtain ⟨Ω₃_mid, he₁, he₂⟩ := State.update_comm_of_disjoint hdisj_bor hupd_b hupd₁_l
    rw [hupd₁] at he₁; injection he₁ with e3; subst e3
    obtain ⟨Ω'_mid, hf₁, hf₂⟩ := State.update_comm_of_disjoint hdisj_loan he₂ hupd₂_l
    rw [hupd₂] at hf₁; injection hf₁ with e4; subst e4
    have hlook'_b : Ω'_l.lookup h_b = some (.borrowShr ℓ₀) := by
      rw [State.lookup_of_update_disjoint hdisj_loan.symm hupd₂_l,
          State.lookup_of_update_disjoint hdisj_bor.symm hupd₁_l, hlook_b]
    exact ⟨Ω'_l,
      ⟨Ω₁_l, Ω₂_l, Ω₃_l, h_loan, h_borrow, τ, v_r,
        hloan_l, hbor_l, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
        hclear₁_l, hclear₂_l, hnoLoan_l, hupd₁_l, hupd₂_l, hsize⟩,
      h_b, hlook'_b, hf₂, (huniq_b.of_update hupd₁_l).of_update hupd₂_l⟩

private theorem activateReserved_comm_rewriteBorrowShr
    {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ Ω'₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hne₀ : ℓ ≠ ℓ₀) (hne₁ : ℓ ≠ ℓ₁)
    (hstep : IsActivateReservedStepOn ℓ Ω₂ Ω'₂) :
    ∃ Ω'₁, IsActivateReservedStepOn ℓ Ω₁ Ω'₁ ∧ RewriteBorrowShr ℓ₀ ℓ₁ Ω'₁ Ω'₂ := by
  induction hrew generalizing Ω'₂ with
  | refl => exact ⟨Ω'₂, hstep, .refl Ω'₂⟩
  | step _ hlook hupd huniq ih =>
    obtain ⟨Ω'_mid, hstep_mid, h'_b, hlook', hupd', huniq'⟩ :=
      activateReserved_comm_borrowShrStep hlook hupd huniq hne₀ hne₁ hstep
    obtain ⟨Ω'₁, hstep₁, hrew'⟩ := ih hstep_mid
    exact ⟨Ω'₁, hstep₁, .step hrew' hlook' hupd' huniq'⟩

private theorem activateReserved_comm_rewriteBorrowShrRes
    {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ Ω'₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hne₀ : ℓ ≠ ℓ₀) (hne₁ : ℓ ≠ ℓ₁)
    (hstep : IsActivateReservedStepOn ℓ Ω₂ Ω'₂) :
    ∃ Ω'₁, IsActivateReservedStepOn ℓ Ω₁ Ω'₁ ∧ RewriteBorrowShrRes ℓ₀ ℓ₁ Ω'₁ Ω'₂ := by
  induction hrew generalizing Ω'₂ with
  | refl => exact ⟨Ω'₂, hstep, .refl Ω'₂⟩
  | stepShr _ hlook hupd huniq ih =>
    obtain ⟨Ω'_mid, hstep_mid, h'_b, hlook', hupd', huniq'⟩ :=
      activateReserved_comm_borrowShrStep hlook hupd huniq hne₀ hne₁ hstep
    obtain ⟨Ω'₁, hstep₁, hrew'⟩ := ih hstep_mid
    exact ⟨Ω'₁, hstep₁, .stepShr hrew' hlook' hupd' huniq'⟩
  | stepRes _ hlook hupd huniq ih =>
    obtain ⟨Ω'_mid, hstep_mid, h'_b, hlook', hupd', huniq'⟩ :=
      activateReserved_comm_borrowResStep hlook hupd huniq hne₀ hne₁ hstep
    obtain ⟨Ω'₁, hstep₁, hrew'⟩ := ih hstep_mid
    exact ⟨Ω'₁, hstep₁, .stepRes hrew' hlook' hupd' huniq'⟩

private theorem ToAbs.exists_containsLoan {v : Val} {As : List RegionAbs} {ℓ : Loan}
    (hto : ToAbs v As) (hcon : v.containsLoan ℓ = Bool.true) :
    ∃ A ∈ As, A.containsLoan ℓ = Bool.true := by
  induction hto with
  | empty hp => rw [Val.containsLoan_false_of_hasNoLoansOrBorrows hp ℓ] at hcon; cases hcon
  | plain _ _ hp => rw [Val.containsLoan_false_of_isPlainVal hp ℓ] at hcon; cases hcon
  | sumLeft _ ih | sumRight _ ih => exact ih hcon
  | pair _ _ _ ihl ihr =>
    simp only [Val.containsLoan, Bool.or_eq_true] at hcon
    rcases hcon with hl | hr
    · obtain ⟨A, hA, hc⟩ := ihl hl; exact ⟨A, List.mem_append_left _ hA, hc⟩
    · obtain ⟨A, hA, hc⟩ := ihr hr; exact ⟨A, List.mem_append_right _ hA, hc⟩
  | sharedBorrow a r ℓ' =>
    exact ⟨_, List.mem_singleton.mpr rfl, by simp [RegionAbs.containsLoan, hcon]⟩
  | sharedLoan a r ℓ' w =>
    exact ⟨_, List.mem_singleton.mpr rfl, by simp [RegionAbs.containsLoan, hcon]⟩
  | mutLoan a r ℓ' τ' =>
    exact ⟨_, List.mem_singleton.mpr rfl, by simp [RegionAbs.containsLoan, hcon]⟩
  | @mutBorrow ℓ' w As_in a r τ' _ _ _ _ _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_true] at hcon
    rcases hcon with hEq | hw
    · refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
      simp [RegionAbs.containsLoan, Val.containsLoan, hEq]
    · obtain ⟨B, hB, hBc⟩ := ih hw
      simp only [RegionAbs.containsLoan, List.any_eq_true] at hBc
      obtain ⟨z, hz, hzc⟩ := hBc
      refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
      simp only [RegionAbs.containsLoan, List.any_cons, Bool.or_eq_true, List.any_eq_true]
      exact Or.inr ⟨z, List.mem_flatMap.mpr ⟨B, hB, hz⟩, hzc⟩

private theorem MergeAbs.loanShr_mem_right {A₀ A₁ A : RegionAbs} {ℓ : Loan} {w : Val}
    (hm : MergeAbs A₀ A₁ A) (hmem : .loanShr ℓ w ∈ A₀.vals) : .loanShr ℓ w ∈ A.vals := by
  induction hm with
  | union _ _ _ => exact List.mem_append_left _ hmem
  | @mutCancel B₀ _ _ _ _ _ pre₀ suf₀ _ _ hvals₀ _ _ _ ih =>
    apply ih
    rw [hvals₀] at hmem
    simp only [List.mem_append, List.mem_singleton] at hmem ⊢
    rcases hmem with (hpre | hEq) | hsuf
    · exact Or.inl hpre
    · cases hEq
    · exact Or.inr hsuf
  | sharedCancel _ _ _ ih => exact ih hmem

private theorem MergeAbs.containsLoanMut_of_cancelled {A₀ A₁ A : RegionAbs} {ℓ : Loan}
    (hm : MergeAbs A₀ A₁ A)
    (hA : A.containsLoan ℓ = Bool.false)
    (h01 : A₀.containsLoan ℓ = Bool.true ∨ A₁.containsLoan ℓ = Bool.true) :
    A₀.containsLoanMut ℓ = Bool.true := by
  induction hm with
  | union B₀ B₁ _ =>
    simp only [RegionAbs.containsLoan, List.any_append, Bool.or_eq_false_iff] at hA
    rcases h01 with h₀ | h₁
    · unfold RegionAbs.containsLoan at h₀; rw [hA.1] at h₀; cases h₀
    · unfold RegionAbs.containsLoan at h₁; rw [hA.2] at h₁; cases h₁
  | @mutCancel B₀ B₁ B ℓ' τ τ' pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ _ ih =>
    by_cases hEq : ℓ == ℓ'
    · simp only [RegionAbs.containsLoanMut, hvals₀, List.any_eq_true]
      exact ⟨.loanMut ℓ' τ, by simp, by simp [Val.containsLoanMut, hEq]⟩
    · have hc : ({ B₀ with vals := pre₀ ++ suf₀ } : RegionAbs).containsLoan ℓ = Bool.true ∨
          ({ B₁ with vals := pre₁ ++ suf₁ } : RegionAbs).containsLoan ℓ = Bool.true := by
        rcases h01 with h₀ | h₁
        · left
          simp only [RegionAbs.containsLoan, hvals₀, List.any_append, List.any_cons, List.any_nil,
            Val.containsLoan, hEq, Bool.or_false] at h₀ ⊢
          exact h₀
        · right
          simp only [RegionAbs.containsLoan, hvals₁, List.any_append, List.any_cons, List.any_nil,
            Val.containsLoan, hEq, Bool.or_false] at h₁ ⊢
          exact h₁
      have hm₀ := ih hA hc
      simp only [RegionAbs.containsLoanMut, List.any_append] at hm₀
      simp only [RegionAbs.containsLoanMut, hvals₀, List.any_append, List.any_cons, List.any_nil,
        Bool.or_false]
      rcases Bool.or_eq_true_iff.mp hm₀ with hp | hs
      · simp [hp]
      · simp [hs]
  | @sharedCancel B₀ B₁ B ℓ' w pre₁ suf₁ hloan hvals₁ hm' ih =>
    by_cases hEq : ℓ == ℓ'
    · exfalso
      have heq := eq_of_beq hEq; subst heq
      have hmemA := hm'.loanShr_mem_right hloan
      have hcA : B.containsLoan ℓ = Bool.true := by
        simp only [RegionAbs.containsLoan, List.any_eq_true]
        exact ⟨.loanShr ℓ w, hmemA, by simp [Val.containsLoan]⟩
      rw [hA] at hcA; cases hcA
    · apply ih hA
      rcases h01 with h₀ | h₁
      · exact Or.inl h₀
      · right
        simp only [RegionAbs.containsLoan, hvals₁, List.any_append, List.any_cons, List.any_nil,
          Val.containsLoan, hEq, Bool.or_false] at h₁ ⊢
        exact h₁

private theorem Val.canTakeImmBor_of_isPlainVal {w : Val} (hplain : w.isPlainVal = Bool.true) :
    w.canTakeImmBor = Bool.true := by
  induction w <;> simp_all [Val.isPlainVal, Val.canTakeImmBor]

private theorem SharedReborrowVal.canTakeImmBor_all {Ω : State} {v v_k v_f : Val}
    (hp : SharedReborrowVal Ω v v_k v_f) :
    v_k.canTakeImmBor = Bool.true ∧ v_f.canTakeImmBor = Bool.true := by
  induction hp with
  | lit _ | borrowShr _ => exact ⟨rfl, rfl⟩
  | sym hplain _ _ _ => exact ⟨Val.canTakeImmBor_of_isPlainVal hplain, rfl⟩
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih | loanShr_fresh _ ih =>
    simpa [Val.canTakeImmBor] using ih
  | pair _ _ _ ih₁ ih₂ =>
    simp [Val.canTakeImmBor, ih₁.1, ih₁.2, ih₂.1, ih₂.2]

private theorem SharedReborrowVal.containsLoan_eq {Ω : State} {v v_k v_f : Val}
    (hp : SharedReborrowVal Ω v v_k v_f) (ℓ : Loan) :
    v.containsLoan ℓ = (v_k.containsLoan ℓ || v_f.containsLoan ℓ) := by
  induction hp with
  | lit _ => rfl
  | borrowShr ℓ' => simp [Val.containsLoan]
  | @sym w _ _ hplain _ _ _ =>
    simp [Val.containsLoan_false_of_isPlainVal hplain ℓ, Val.containsLoan]
  | left _ _ ih | right _ _ ih => simpa [Val.containsLoan] using ih
  | pair _ _ _ ih₁ ih₂ =>
    simp only [Val.containsLoan, ih₁, ih₂]
    cases v_k₁ : ‹Val›.containsLoan ℓ <;> simp_all [Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
  | loanShr_keep _ ih =>
    simp only [Val.containsLoan, ih, Bool.or_assoc]
  | loanShr_fresh _ ih =>
    simp only [Val.containsLoan, ih]
    ac_rfl

private theorem Val.canTakeImmBor_of_lookup {v u : Val} {vh : ValHole}
    (hv : v.canTakeImmBor = Bool.true) (hlook : v.lookup vh = some u) :
    u.canTakeImmBor = Bool.true := by
  induction vh generalizing u with
  | here => simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hv
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> (split at hlook <;> try contradiction)
    · have hp := ih ‹_›; simp only [Val.canTakeImmBor, Bool.and_eq_true] at hp; cases hlook; exact hp.1
    · have hp := ih ‹_›; simp only [Val.canTakeImmBor, Bool.and_eq_true] at hp; cases hlook; exact hp.2
    · have hp := ih ‹_›; cases hlook; exact hp
    · have hp := ih ‹_›; cases hlook; exact hp
    · have hp := ih ‹_›; cases hlook; exact hp
    · have hp := ih ‹_›; cases hlook; exact hp

private theorem State.exists_loanShr_after_update
    {Ω Ω' : State} {h_u h_l : Hole} {u_val w_val v_l : Val} {ℓ₀ : Loan}
    (hlook_l : Ω.lookup h_l = some (.loanShr ℓ₀ v_l))
    (hlook_u : Ω.lookup h_u = some u_val)
    (hupd_u : Ω.update h_u w_val = some Ω')
    (hno_ls : ∀ vh w, u_val.lookup vh ≠ some (.loanShr ℓ₀ w)) :
    ∃ v'_l, Ω'.lookup h_l = some (.loanShr ℓ₀ v'_l) := by
  by_cases hp : h_l.IsPrefixOf h_u
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Hole.append] at hlook_u
      rw [hlook_l] at hlook_u; injection hlook_u with heq
      exact False.elim (hno_ls .here v_l (by simp [Val.lookup, heq]))
    · obtain ⟨w_l, hw_upd, hupd_hl⟩ := State.update_append_inv hlook_l (Hole.ValHole.prepend δ vh') hupd_u
      have hl := hlook_u
      rw [State.lookup_append hlook_l, Val.lookup_prepend] at hl
      cases δ <;> simp [Val.lookup] at hl
      rw [Val.update_prepend] at hw_upd
      rcases Option.map_eq_some_iff.mp hw_upd with ⟨v'_l, _, rfl⟩
      exact ⟨v'_l, State.lookup_of_update hupd_hl⟩
  · have hdisj : h_u.Disjoint h_l := by
      refine ⟨?_, hp⟩
      intro hp_u
      obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp_u
      rw [State.lookup_append hlook_u vh] at hlook_l
      exact hno_ls vh v_l hlook_l
    exact ⟨v_l, by rw [State.lookup_of_update_disjoint hdisj hupd_u, hlook_l]⟩

private theorem AtMostOneOf.of_relocate_disjoint {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {Ω Ω_mid Ω' : State} {h_src h_dst : Hole} {u_src w_src u_dst w_dst : Val}
    (hamo : AtMostOneOf cnt Ω)
    (hdisj : h_dst.Disjoint h_src)
    (hlook_src : Ω.lookup h_src = some u_src)
    (hlook_dst : Ω.lookup h_dst = some u_dst)
    (hupd₁ : Ω.update h_dst w_dst = some Ω_mid)
    (hupd₂ : Ω_mid.update h_src w_src = some Ω')
    (huniq_src : h_src.UniqueAbsIn Ω)
    (huniq_dst : h_dst.UniqueAbsIn Ω)
    (hw_src : cnt w_src = 0)
    (hu_dst : cnt u_dst = 0)
    (hw_dst : cnt w_dst ≤ cnt u_src) :
    AtMostOneOf cnt Ω' := by
  obtain ⟨Ω_s, hupd_s, _⟩ := State.update_lookup_self hlook_src w_src
  obtain ⟨Ω_end, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj hupd₁ hupd_s
  rw [hupd₂] at hc₁; injection hc₁ with hEq; subst hEq
  have hlook_dst_s : Ω_s.lookup h_dst = some u_dst := by
    rw [State.lookup_of_update_disjoint hdisj.symm hupd_s, hlook_dst]
  have huniq_dst_s : h_dst.UniqueAbsIn Ω_s := huniq_dst.of_update hupd_s
  cases hcu : cnt u_src with
  | zero =>
    have h_s := hamo.of_update_le hadd hlook_src hupd_s huniq_src (by omega)
    exact h_s.of_update_le hadd hlook_dst_s hc₂ huniq_dst_s (by omega)
  | succ n =>
    obtain ⟨hu1, hz_s⟩ := hamo.zero_of_update_pos hadd hlook_src hupd_s huniq_src (by omega) hw_src
    exact AtMostOneOf.of_zero_update hadd hz_s hlook_dst_s hc₂ huniq_dst_s (by omega)

private theorem Val.containsBorrowShrRes_false_of_lookup_not {Ω : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some v) (hno : ¬ Ω.containsBorrowShrRes ℓ) :
    v.containsBorrowShrRes ℓ = Bool.false := by
  induction h generalizing v with
  | id i =>
    cases hc : v.containsBorrowShrRes ℓ with
    | false => rfl
    | true => exact False.elim (hno (Or.inl ⟨i, v, hlook, hc⟩))
  | abs id₀ _ =>
    simp only [State.lookup] at hlook
    cases hfind : Ω.findAbs? id₀ with
    | none => simp [hfind] at hlook
    | some A =>
      simp only [hfind] at hlook
      cases hc : v.containsBorrowShrRes ℓ with
      | false => rfl
      | true =>
        refine False.elim (hno (Or.inr ⟨A, List.mem_of_find?_eq_some hfind, ?_⟩))
        simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true]
        exact ⟨v, List.mem_of_getElem? hlook, hc⟩
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;>
      (split at hlook <;> try contradiction) <;>
      cases hlook <;> have hp := ih ‹_› <;> simp_all [Val.containsBorrowShrRes]

private theorem State.not_containsBorrowShrRes_of_update_any
    {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
    (hupd : Ω.update h w = some Ω') (hno : ¬ Ω.containsBorrowShrRes ℓ)
    (hw : w.containsBorrowShrRes ℓ = Bool.false) :
    ¬ Ω'.containsBorrowShrRes ℓ := by
  induction h generalizing w Ω' with
  | id i =>
    simp [State.update] at hupd; subst hupd
    rintro (⟨id', v', hget, hcon⟩ | hA)
    · simp only [State.set_apply] at hget
      split at hget
      · cases hget; rw [hw] at hcon; cases hcon
      · exact hno (Or.inl ⟨id', v', hget, hcon⟩)
    · exact hno (Or.inr hA)
  | abs id₀ idx =>
    simp only [State.update] at hupd
    cases hfind : Ω.findAbs? id₀ with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      cases hupd
      rintro (hE | ⟨B', hB', hcon⟩)
      · exact hno (Or.inl hE)
      · simp only [State.updateAbsVals, List.mem_map] at hB'
        obtain ⟨B, hB, rfl⟩ := hB'
        by_cases hEq : B.absId == id₀
        · simp only [hEq, ↓reduceIte, RegionAbs.containsBorrowShrRes, List.any_eq_true] at hcon
          obtain ⟨u, hu, hucon⟩ := hcon
          rcases List.mem_or_eq_of_mem_set hu with huA | rfl
          · refine hno (Or.inr ⟨A, List.mem_of_find?_eq_some hfind, ?_⟩)
            simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true]
            exact ⟨u, huA, hucon⟩
          · rw [hw] at hucon; cases hucon
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hcon
          exact hno (Or.inr ⟨B, hB, hcon⟩)
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd
    · split at hupd <;> try contradiction
      have hp := Val.containsBorrowShrRes_false_of_lookup_not ‹_› hno
      simp only [Val.containsBorrowShrRes, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsBorrowShrRes, hw, hp.2])
    · split at hupd <;> try contradiction
      have hp := Val.containsBorrowShrRes_false_of_lookup_not ‹_› hno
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

private structure ValHoleAdditive (cnt : Val → Nat) : Prop where
  pair_add : ∀ v₀ v₁, cnt (.pair v₀ v₁) = cnt v₀ + cnt v₁
  left_eq : ∀ v τ, cnt (.left v τ) = cnt v
  right_eq : ∀ v τ, cnt (.right v τ) = cnt v
  borrowMut_ge : ∀ ℓ v, cnt v ≤ cnt (.borrowMut ℓ v)
  borrowMut_diff : ∀ ℓ v w, cnt (.borrowMut ℓ w) + cnt v = cnt (.borrowMut ℓ v) + cnt w
  loanShr_ge : ∀ ℓ v, cnt v ≤ cnt (.loanShr ℓ v)
  loanShr_diff : ∀ ℓ v w, cnt (.loanShr ℓ w) + cnt v = cnt (.loanShr ℓ v) + cnt w

private theorem ValStepAdditive.toHoleAdditive {cnt : Val → Nat} (h : ValStepAdditive cnt) :
    ValHoleAdditive cnt where
  pair_add := h.pair_add
  left_eq := h.left_eq
  right_eq := h.right_eq
  borrowMut_ge := h.borrowMut_ge
  borrowMut_diff := h.borrowMut_diff
  loanShr_ge ℓ v := by rw [h.loanShr_eq]; exact Nat.le_refl _
  loanShr_diff ℓ v w := by rw [h.loanShr_eq, h.loanShr_eq]; omega

private def Val.countLoanShr (ℓ : Loan) : Val → Nat
  | .loanShr ℓ' v => (if ℓ == ℓ' then 1 else 0) + v.countLoanShr ℓ
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ | .borrowRes _ | .sym _ _ | .ignored _ => 0
  | .left v _ | .right v _ | .borrowMut _ v => v.countLoanShr ℓ
  | .pair v₀ v₁ => v₀.countLoanShr ℓ + v₁.countLoanShr ℓ

private def Val.countBorrowShrRes (ℓ : Loan) : Val → Nat
  | .borrowShr ℓ' | .borrowRes ℓ' => if ℓ == ℓ' then 1 else 0
  | .lit _ | .bot _ | .loanMut _ _ | .sym _ _ | .ignored _ => 0
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.countBorrowShrRes ℓ
  | .pair v₀ v₁ => v₀.countBorrowShrRes ℓ + v₁.countBorrowShrRes ℓ

private theorem valHoleAdditive_countLoanShr (ℓ : Loan) : ValHoleAdditive (Val.countLoanShr ℓ) where
  pair_add _ _ := rfl
  left_eq _ _ := rfl
  right_eq _ _ := rfl
  borrowMut_ge _ _ := Nat.le_refl _
  borrowMut_diff _ _ _ := by simp [Val.countLoanShr]; omega
  loanShr_ge _ _ := by simp [Val.countLoanShr]
  loanShr_diff _ _ _ := by simp [Val.countLoanShr]; omega

private theorem valHoleAdditive_countBorrowShrRes (ℓ : Loan) :
    ValHoleAdditive (Val.countBorrowShrRes ℓ) where
  pair_add _ _ := rfl
  left_eq _ _ := rfl
  right_eq _ _ := rfl
  borrowMut_ge _ _ := Nat.le_refl _
  borrowMut_diff _ _ _ := by simp [Val.countBorrowShrRes]; omega
  loanShr_ge _ _ := Nat.le_refl _
  loanShr_diff _ _ _ := by simp [Val.countBorrowShrRes]; omega

private theorem state_update_hole_balance {cnt : Val → Nat} (hadd : ValHoleAdditive cnt)
    {Ω Ω' : State} {h : Hole} {u w : Val}
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω')
    (huniq : h.UniqueAbsIn Ω) :
    (h.insideAbs = Bool.false →
      ∃ id v₀ v₀', Ω id = some v₀ ∧ Ω' = Ω.set id v₀' ∧
        cnt u ≤ cnt v₀ ∧ cnt v₀' + cnt u = cnt v₀ + cnt w) ∧
    (h.insideAbs = Bool.true →
      Ω'.env = Ω.env ∧ cnt u ≤ absSumCnt cnt Ω.abs ∧
        absSumCnt cnt Ω'.abs + cnt u = absSumCnt cnt Ω.abs + cnt w) := by
  induction h generalizing u w Ω' with
  | id id =>
    simp only [State.lookup, State.update, Option.some.injEq] at hlook hupd
    subst hupd
    refine ⟨fun _ => ⟨id, u, w, hlook, rfl, Nat.le_refl _, by omega⟩,
      fun hc => by simp [Hole.insideAbs] at hc⟩
  | abs absId idx =>
    simp only [State.lookup, State.update] at hlook hupd
    cases hA : Ω.findAbs? absId with
    | none => rw [hA] at hlook; cases hlook
    | some A =>
      rw [hA] at hlook hupd
      have hlt : idx < A.vals.length := (List.getElem?_eq_some_iff.mp hlook).1
      simp only [hlt, ite_true, Option.some.injEq] at hupd
      subst hupd
      obtain ⟨hle_set, heq_set⟩ := listSumCnt_set_eq cnt w hlook
      obtain ⟨hle_abs, heq_abs⟩ := absSumCnt_updateAbsVals_eq cnt (A.vals.set idx w) hA huniq
      refine ⟨fun hc => by simp [Hole.insideAbs] at hc,
        fun _ => ⟨rfl, Nat.le_trans hle_set hle_abs, by simp only [State.updateAbsVals]; omega⟩⟩
  | step h δ ih =>
    have huniq_h : h.UniqueAbsIn Ω := huniq
    cases δ <;> simp only [State.lookup, State.update] at hlook hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; injection hlook with hu; subst hu; rw [hpair] at hupd
      obtain ⟨hf, ht⟩ := ih hpair hupd huniq_h
      have hp := hadd.pair_add v₀ v₁; have hp' := hadd.pair_add w v₁
      exact ⟨fun hn => let ⟨i, z₀, z₀', hz, hΩ', _, _⟩ := hf hn; ⟨i, z₀, z₀', hz, hΩ', by omega, by omega⟩,
        fun hy => let ⟨he, _, _⟩ := ht hy; ⟨he, by omega, by omega⟩⟩
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; injection hlook with hu; subst hu; rw [hpair] at hupd
      obtain ⟨hf, ht⟩ := ih hpair hupd huniq_h
      have hp := hadd.pair_add v₀ v₁; have hp' := hadd.pair_add v₀ w
      exact ⟨fun hn => let ⟨i, z₀, z₀', hz, hΩ', _, _⟩ := hf hn; ⟨i, z₀, z₀', hz, hΩ', by omega, by omega⟩,
        fun hy => let ⟨he, _, _⟩ := ht hy; ⟨he, by omega, by omega⟩⟩
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; injection hlook with hu; subst hu; rw [hleft] at hupd
      obtain ⟨hf, ht⟩ := ih hleft hupd huniq_h
      have hl := hadd.left_eq v₀ τ₁; have hl' := hadd.left_eq w τ₁
      exact ⟨fun hn => let ⟨i, z₀, z₀', hz, hΩ', _, _⟩ := hf hn; ⟨i, z₀, z₀', hz, hΩ', by omega, by omega⟩,
        fun hy => let ⟨he, _, _⟩ := ht hy; ⟨he, by omega, by omega⟩⟩
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; injection hlook with hu; subst hu; rw [hright] at hupd
      obtain ⟨hf, ht⟩ := ih hright hupd huniq_h
      have hr := hadd.right_eq v₀ τ₀; have hr' := hadd.right_eq w τ₀
      exact ⟨fun hn => let ⟨i, z₀, z₀', hz, hΩ', _, _⟩ := hf hn; ⟨i, z₀, z₀', hz, hΩ', by omega, by omega⟩,
        fun hy => let ⟨he, _, _⟩ := ht hy; ⟨he, by omega, by omega⟩⟩
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor; injection hlook with hu; subst hu; rw [hbor] at hupd
      obtain ⟨hf, ht⟩ := ih hbor hupd huniq_h
      have hbge := hadd.borrowMut_ge ℓ v₀; have hbd := hadd.borrowMut_diff ℓ v₀ w
      exact ⟨fun hn => let ⟨i, z₀, z₀', hz, hΩ', _, _⟩ := hf hn; ⟨i, z₀, z₀', hz, hΩ', by omega, by omega⟩,
        fun hy => let ⟨he, _, _⟩ := ht hy; ⟨he, by omega, by omega⟩⟩
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan; injection hlook with hu; subst hu; rw [hloan] at hupd
      obtain ⟨hf, ht⟩ := ih hloan hupd huniq_h
      have hlge := hadd.loanShr_ge ℓ v₀; have hld := hadd.loanShr_diff ℓ v₀ w
      exact ⟨fun hn => let ⟨i, z₀, z₀', hz, hΩ', _, _⟩ := hf hn; ⟨i, z₀, z₀', hz, hΩ', by omega, by omega⟩,
        fun hy => let ⟨he, _, _⟩ := ht hy; ⟨he, by omega, by omega⟩⟩

private theorem IsZeroOf.not_of_lookup_pos {cnt : Val → Nat} (hadd : ValHoleAdditive cnt)
    {Ω : State} {h : Hole} {u : Val}
    (hlook : Ω.lookup h = some u) (huniq : h.UniqueAbsIn Ω) (hpos : 1 ≤ cnt u) :
    ¬ IsZeroOf cnt Ω := by
  obtain ⟨Ω', hupd, _⟩ := State.update_lookup_self hlook u
  obtain ⟨hf, ht⟩ := state_update_hole_balance hadd hlook hupd huniq
  intro hz
  cases hin : h.insideAbs with
  | false =>
    obtain ⟨id, v₀, _, hv₀, _, hle, _⟩ := hf hin
    have := hz.1 id v₀ hv₀; omega
  | true =>
    obtain ⟨_, hle, _⟩ := ht hin
    have := hz.2; omega

private theorem IsZeroOf.iff_of_update_eq {cnt : Val → Nat} (hadd : ValHoleAdditive cnt)
    {Ω Ω' : State} {h : Hole} {u w : Val}
    (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω') (huniq : h.UniqueAbsIn Ω)
    (heq_cnt : cnt w = cnt u) :
    IsZeroOf cnt Ω' ↔ IsZeroOf cnt Ω := by
  obtain ⟨hf, ht⟩ := state_update_hole_balance hadd hlook hupd huniq
  cases hin : h.insideAbs with
  | false =>
    obtain ⟨id₀, v₀, v₀', hv₀, rfl, _, heq⟩ := hf hin
    have hv_eq : cnt v₀' = cnt v₀ := by omega
    constructor
    · rintro ⟨henv', habs'⟩
      refine ⟨fun id' v hg => ?_, habs'⟩
      by_cases hid : id' = id₀
      · subst hid; rw [hv₀] at hg; cases hg; have := henv' id' v₀' (State.set_self Ω id' v₀'); omega
      · exact henv' id' v (by rw [State.set_ne Ω v₀' hid, hg])
    · rintro ⟨henv, habs⟩
      refine ⟨fun id' v hg => ?_, habs⟩
      by_cases hid : id' = id₀
      · subst hid; rw [State.set_self] at hg; cases hg; have := henv id' v₀ hv₀; omega
      · rw [State.set_ne Ω v₀' hid] at hg; exact henv id' v hg
  | true =>
    obtain ⟨henv, _, heq⟩ := ht hin
    have hget : ∀ id, Ω' id = Ω id := fun id => by simp [State.get?, henv]
    have habs_eq : absSumCnt cnt Ω'.abs = absSumCnt cnt Ω.abs := by omega
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨fun id v hg => h1 id v (by rwa [hget]), by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨fun id v hg => h1 id v (by rwa [← hget]), by omega⟩

private theorem IsZeroOf.iff_of_relocate_disjoint {cnt : Val → Nat} (hadd : ValHoleAdditive cnt)
    {Ω Ω_mid Ω' : State} {h_src h_dst : Hole} {u_src w_src u_dst w_dst : Val}
    (hdisj : h_dst.Disjoint h_src)
    (hlook_src : Ω.lookup h_src = some u_src)
    (hlook_dst : Ω.lookup h_dst = some u_dst)
    (hupd₁ : Ω.update h_dst w_dst = some Ω_mid)
    (hupd₂ : Ω_mid.update h_src w_src = some Ω')
    (huniq_src : h_src.UniqueAbsIn Ω)
    (huniq_dst : h_dst.UniqueAbsIn Ω)
    (hw_src : cnt w_src = 0)
    (hu_dst : cnt u_dst = 0)
    (hw_dst : cnt w_dst = cnt u_src) :
    IsZeroOf cnt Ω' ↔ IsZeroOf cnt Ω := by
  obtain ⟨Ω_s, hupd_s, _⟩ := State.update_lookup_self hlook_src w_src
  obtain ⟨Ω_end, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj hupd₁ hupd_s
  rw [hupd₂] at hc₁; injection hc₁ with hEq; subst hEq
  have hlook_dst_s : Ω_s.lookup h_dst = some u_dst := by
    rw [State.lookup_of_update_disjoint hdisj.symm hupd_s, hlook_dst]
  cases hcu : cnt u_src with
  | zero =>
    have h1 := IsZeroOf.iff_of_update_eq hadd hlook_src hupd_s huniq_src (by omega)
    have h2 := IsZeroOf.iff_of_update_eq hadd hlook_dst_s hc₂ (huniq_dst.of_update hupd_s) (by omega)
    exact h2.trans h1
  | succ n =>
    have hno_Ω : ¬ IsZeroOf cnt Ω := IsZeroOf.not_of_lookup_pos hadd hlook_src huniq_src (by omega)
    have hno_Ω' : ¬ IsZeroOf cnt Ω' :=
      IsZeroOf.not_of_lookup_pos hadd (State.lookup_of_update hc₂)
        ((huniq_dst.of_update hupd_s).of_update hc₂) (by omega)
    exact ⟨fun h => False.elim (hno_Ω' h), fun h => False.elim (hno_Ω h)⟩

private theorem Val.containsLoanShr_iff_countLoanShr_pos {v : Val} {ℓ : Loan} :
    v.containsLoanShr ℓ = Bool.true ↔ 1 ≤ v.countLoanShr ℓ := by
  induction v with
  | loanShr ℓ' v ih =>
    simp only [Val.containsLoanShr, Val.countLoanShr, Bool.or_eq_true]
    by_cases hEq : (ℓ == ℓ') = Bool.true
    · simp [hEq]
    · simp only [Bool.not_eq_true] at hEq; simp [hEq, ih]
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
    simp [Val.containsLoanShr, Val.countLoanShr]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih => exact ih
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsLoanShr, Val.countLoanShr, Bool.or_eq_true, ih₀, ih₁]; omega

private theorem Val.containsBorrowShrRes_iff_countBorrowShrRes_pos {v : Val} {ℓ : Loan} :
    v.containsBorrowShrRes ℓ = Bool.true ↔ 1 ≤ v.countBorrowShrRes ℓ := by
  induction v with
  | borrowShr ℓ' | borrowRes ℓ' =>
    simp only [Val.containsBorrowShrRes, Val.countBorrowShrRes]
    cases ℓ == ℓ' <;> simp
  | lit _ | bot _ | loanMut _ _ | sym _ _ | ignored _ =>
    simp [Val.containsBorrowShrRes, Val.countBorrowShrRes]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrRes, Val.countBorrowShrRes, Bool.or_eq_true, ih₀, ih₁]; omega

private theorem isZeroOf_iff_not_exists {cnt : Val → Nat} {pred : Val → Bool}
    (hp : ∀ v, pred v = Bool.true ↔ 1 ≤ cnt v) {Ω : State} :
    IsZeroOf cnt Ω ↔
      ¬ ((∃ id v, Ω id = some v ∧ pred v = Bool.true) ∨
         (∃ A ∈ Ω.abs, A.vals.any pred = Bool.true)) := by
  constructor
  · rintro ⟨henv, habs⟩ (⟨id, v, hg, hv⟩ | ⟨A, hA, hAv⟩)
    · have := henv id v hg; have := (hp v).mp hv; omega
    · simp only [List.any_eq_true] at hAv
      obtain ⟨v, hv, hvp⟩ := hAv
      have hAz : listSumCnt cnt A.vals = 0 :=
        list_sum_eq_zero_iff.mp habs (listSumCnt cnt A.vals) (List.mem_map_of_mem hA)
      have hvz : cnt v = 0 := list_sum_eq_zero_iff.mp hAz (cnt v) (List.mem_map_of_mem hv)
      have := (hp v).mp hvp; omega
  · intro hno
    refine ⟨fun id v hg => ?_, list_sum_eq_zero_iff.mpr fun n hn => ?_⟩
    · cases hc : cnt v with
      | zero => rfl
      | succ _ => exact False.elim (hno (Or.inl ⟨id, v, hg, (hp v).mpr (by omega)⟩))
    · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hn
      refine list_sum_eq_zero_iff.mpr fun m hm => ?_
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
      cases hc : cnt v with
      | zero => rfl
      | succ _ =>
        exact False.elim (hno (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨v, hv, (hp v).mpr (by omega)⟩⟩))

private theorem isZeroOf_countLoanMut_iff {Ω : State} {ℓ : Loan} :
    IsZeroOf (Val.countLoanMut ℓ) Ω ↔ ¬ Ω.containsLoanMut ℓ :=
  isZeroOf_iff_not_exists (fun _ => Val.containsLoanMut_iff_countLoanMut_pos)

private theorem isZeroOf_countBorrowMut_iff {Ω : State} {ℓ : Loan} :
    IsZeroOf (Val.countBorrowMut ℓ) Ω ↔ ¬ Ω.containsBorrowMut ℓ :=
  isZeroOf_iff_not_exists (fun _ => Val.containsBorrowMut_iff_countBorrowMut_pos)

private theorem isZeroOf_countLoanShr_iff {Ω : State} {ℓ : Loan} :
    IsZeroOf (Val.countLoanShr ℓ) Ω ↔ ¬ Ω.containsLoanShr ℓ :=
  isZeroOf_iff_not_exists (fun _ => Val.containsLoanShr_iff_countLoanShr_pos)

private theorem isZeroOf_countBorrowShrRes_iff {Ω : State} {ℓ : Loan} :
    IsZeroOf (Val.countBorrowShrRes ℓ) Ω ↔ ¬ Ω.containsBorrowShrRes ℓ :=
  isZeroOf_iff_not_exists (fun _ => Val.containsBorrowShrRes_iff_countBorrowShrRes_pos)

private theorem State.ValidSubstLoan.of_update_eq
    {Ω Ω' : State} {h : Hole} {u w : Val} {ℓ₀ : Loan}
    (hv : Ω.ValidSubstLoan ℓ₀)
    (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω') (huniq : h.UniqueAbsIn Ω)
    (hlm : w.countLoanMut ℓ₀ = u.countLoanMut ℓ₀)
    (hbm : w.countBorrowMut ℓ₀ = u.countBorrowMut ℓ₀)
    (hls : w.countLoanShr ℓ₀ = u.countLoanShr ℓ₀)
    (hbs : w.countBorrowShrRes ℓ₀ = u.countBorrowShrRes ℓ₀) :
    Ω'.ValidSubstLoan ℓ₀ := by
  have h1 := IsZeroOf.iff_of_update_eq (valStepAdditive_countLoanMut ℓ₀).toHoleAdditive hlook hupd huniq hlm
  have h2 := IsZeroOf.iff_of_update_eq (valStepAdditive_countBorrowMut ℓ₀).toHoleAdditive hlook hupd huniq hbm
  have h3 := IsZeroOf.iff_of_update_eq (valHoleAdditive_countLoanShr ℓ₀) hlook hupd huniq hls
  have h4 := IsZeroOf.iff_of_update_eq (valHoleAdditive_countBorrowShrRes ℓ₀) hlook hupd huniq hbs
  rw [isZeroOf_countLoanMut_iff, isZeroOf_countLoanMut_iff] at h1
  rw [isZeroOf_countBorrowMut_iff, isZeroOf_countBorrowMut_iff] at h2
  rw [isZeroOf_countLoanShr_iff, isZeroOf_countLoanShr_iff] at h3
  rw [isZeroOf_countBorrowShrRes_iff, isZeroOf_countBorrowShrRes_iff] at h4
  rcases hv with ⟨hc_lm, hamo_bm, hn_ls, hn_bs⟩ | ⟨hc_ls, hn_lm, hn_bm⟩
  · refine Or.inl ⟨Classical.byContradiction fun hno => h1.mp hno hc_lm, ?_, h3.mpr hn_ls, h4.mpr hn_bs⟩
    rw [atMostOneBorrowMut_iff] at hamo_bm ⊢
    exact hamo_bm.of_update_le (valStepAdditive_countBorrowMut ℓ₀) hlook hupd huniq (by omega)
  · exact Or.inr ⟨Classical.byContradiction fun hno => h3.mp hno hc_ls, h1.mpr hn_lm, h2.mpr hn_bm⟩

private theorem Val.containsLoan_of_containsBorrowShrRes {v : Val} {ℓ : Loan}
    (h : v.containsBorrowShrRes ℓ = Bool.true) : v.containsLoan ℓ = Bool.true := by
  induction v with
  | borrowShr _ | borrowRes _ => exact h
  | lit _ | bot _ | loanMut _ _ | sym _ _ | ignored _ => cases h
  | left _ _ ih | right _ _ ih => exact ih h
  | borrowMut _ _ ih | loanShr _ _ ih => simp [Val.containsLoan, ih h]
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at h
    simp [Val.containsLoan, h.imp ih₀ ih₁]

private theorem State.ValidSubstLoan.of_relocate_disjoint
    {Ω Ω_mid Ω' : State} {h_src h_dst : Hole} {u_src w_src u_dst w_dst : Val} {ℓ₀ : Loan}
    (hv : Ω.ValidSubstLoan ℓ₀)
    (hdisj : h_dst.Disjoint h_src)
    (hlook_src : Ω.lookup h_src = some u_src) (hlook_dst : Ω.lookup h_dst = some u_dst)
    (hupd₁ : Ω.update h_dst w_dst = some Ω_mid) (hupd₂ : Ω_mid.update h_src w_src = some Ω')
    (huniq_src : h_src.UniqueAbsIn Ω) (huniq_dst : h_dst.UniqueAbsIn Ω)
    (hw_src : w_src.containsLoan ℓ₀ = Bool.false)
    (hu_dst : u_dst.containsLoan ℓ₀ = Bool.false)
    (hlm : w_dst.countLoanMut ℓ₀ = u_src.countLoanMut ℓ₀)
    (hbm : w_dst.countBorrowMut ℓ₀ = u_src.countBorrowMut ℓ₀)
    (hls : w_dst.countLoanShr ℓ₀ = u_src.countLoanShr ℓ₀)
    (hbs : w_dst.countBorrowShrRes ℓ₀ = u_src.countBorrowShrRes ℓ₀) :
    Ω'.ValidSubstLoan ℓ₀ := by
  have hz_cnt : ∀ z : Val, z.containsLoan ℓ₀ = Bool.false →
      z.countLoanMut ℓ₀ = 0 ∧ z.countBorrowMut ℓ₀ = 0 ∧
      z.countLoanShr ℓ₀ = 0 ∧ z.countBorrowShrRes ℓ₀ = 0 := by
    intro z hz
    refine ⟨?_, ?_, ?_, ?_⟩
    · cases hc : z.countLoanMut ℓ₀ with
      | zero => rfl
      | succ n =>
        have hpos : 1 ≤ z.countLoanMut ℓ₀ := by rw [hc]; omega
        have hcon := Val.containsLoan_of_containsLoanMut (Val.containsLoanMut_iff_countLoanMut_pos.mpr hpos)
        rw [hz] at hcon; cases hcon
    · cases hc : z.countBorrowMut ℓ₀ with
      | zero => rfl
      | succ n =>
        have hpos : 1 ≤ z.countBorrowMut ℓ₀ := by rw [hc]; omega
        have hcon := Val.containsLoan_of_containsBorrowMut (Val.containsBorrowMut_iff_countBorrowMut_pos.mpr hpos)
        rw [hz] at hcon; cases hcon
    · cases hc : z.countLoanShr ℓ₀ with
      | zero => rfl
      | succ n =>
        have hpos : 1 ≤ z.countLoanShr ℓ₀ := by rw [hc]; omega
        have hcon := Val.containsLoan_of_containsLoanShr (Val.containsLoanShr_iff_countLoanShr_pos.mpr hpos)
        rw [hz] at hcon; cases hcon
    · cases hc : z.countBorrowShrRes ℓ₀ with
      | zero => rfl
      | succ n =>
        have hpos : 1 ≤ z.countBorrowShrRes ℓ₀ := by rw [hc]; omega
        have hcon := Val.containsLoan_of_containsBorrowShrRes (Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mpr hpos)
        rw [hz] at hcon; cases hcon
  obtain ⟨hws1, hws2, hws3, hws4⟩ := hz_cnt w_src hw_src
  obtain ⟨hud1, hud2, hud3, hud4⟩ := hz_cnt u_dst hu_dst
  have h1 := IsZeroOf.iff_of_relocate_disjoint (valStepAdditive_countLoanMut ℓ₀).toHoleAdditive
    hdisj hlook_src hlook_dst hupd₁ hupd₂ huniq_src huniq_dst hws1 hud1 hlm
  have h2 := IsZeroOf.iff_of_relocate_disjoint (valStepAdditive_countBorrowMut ℓ₀).toHoleAdditive
    hdisj hlook_src hlook_dst hupd₁ hupd₂ huniq_src huniq_dst hws2 hud2 hbm
  have h3 := IsZeroOf.iff_of_relocate_disjoint (valHoleAdditive_countLoanShr ℓ₀)
    hdisj hlook_src hlook_dst hupd₁ hupd₂ huniq_src huniq_dst hws3 hud3 hls
  have h4 := IsZeroOf.iff_of_relocate_disjoint (valHoleAdditive_countBorrowShrRes ℓ₀)
    hdisj hlook_src hlook_dst hupd₁ hupd₂ huniq_src huniq_dst hws4 hud4 hbs
  rw [isZeroOf_countLoanMut_iff, isZeroOf_countLoanMut_iff] at h1
  rw [isZeroOf_countBorrowMut_iff, isZeroOf_countBorrowMut_iff] at h2
  rw [isZeroOf_countLoanShr_iff, isZeroOf_countLoanShr_iff] at h3
  rw [isZeroOf_countBorrowShrRes_iff, isZeroOf_countBorrowShrRes_iff] at h4
  rcases hv with ⟨hc_lm, hamo_bm, hn_ls, hn_bs⟩ | ⟨hc_ls, hn_lm, hn_bm⟩
  · refine Or.inl ⟨Classical.byContradiction fun hno => h1.mp hno hc_lm, ?_, h3.mpr hn_ls, h4.mpr hn_bs⟩
    rw [atMostOneBorrowMut_iff] at hamo_bm ⊢
    exact AtMostOneOf.of_relocate_disjoint (valStepAdditive_countBorrowMut ℓ₀)
      hamo_bm hdisj hlook_src hlook_dst hupd₁ hupd₂ huniq_src huniq_dst hws2 hud2 (by omega)
  · exact Or.inr ⟨Classical.byContradiction fun hno => h3.mp hno hc_ls, h1.mpr hn_lm, h2.mpr hn_bm⟩

private theorem Val.containsLoan_substLoan_new (ℓ_new ℓ_old : Loan) (v : Val)
    (hc : v.containsLoan ℓ_old = Bool.true) :
    (v.substLoan ℓ_new ℓ_old).containsLoan ℓ_new = Bool.true := by
  induction v with
  | lit _ | bot _ | sym _ _ | ignored _ => cases hc
  | loanMut ℓ _ | borrowShr ℓ | borrowRes ℓ =>
    simp only [Val.containsLoan, beq_iff_eq] at hc; subst hc
    simp [Val.substLoan, Val.containsLoan]
  | borrowMut ℓ v ih | loanShr ℓ v ih =>
    simp only [Val.containsLoan, Bool.or_eq_true, beq_iff_eq] at hc
    rcases hc with rfl | hv
    · simp [Val.substLoan, Val.containsLoan]
    · simp [Val.substLoan, Val.containsLoan, ih hv]
  | left v _ ih | right v _ ih => exact ih hc
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_true] at hc
    simp [Val.substLoan, Val.containsLoan, hc.imp ih₀ ih₁]

private theorem Val.containsLoan_substLoan_other {ℓ_new ℓ_old ℓ : Loan}
    (hne_new : ℓ ≠ ℓ_new) (hne_old : ℓ ≠ ℓ_old) (v : Val) :
    (v.substLoan ℓ_new ℓ_old).containsLoan ℓ = v.containsLoan ℓ := by
  induction v with
  | lit _ | bot _ | sym _ _ | ignored _ => rfl
  | loanMut ℓ' _ | borrowShr ℓ' | borrowRes ℓ' =>
    simp only [Val.substLoan, Val.containsLoan]
    split
    · rename_i h; rw [eq_of_beq h]; simp [beq_false_of_ne hne_new, beq_false_of_ne hne_old]
    · rfl
  | borrowMut ℓ' v ih | loanShr ℓ' v ih =>
    simp only [Val.substLoan, Val.containsLoan, ih]
    split
    · rename_i h; rw [eq_of_beq h]; simp [beq_false_of_ne hne_new, beq_false_of_ne hne_old]
    · rfl
  | left _ _ ih | right _ _ ih => exact ih
  | pair _ _ ih₀ ih₁ => simp [Val.substLoan, Val.containsLoan, ih₀, ih₁]

private theorem State.FreshLoan.of_substLoan_new {Ω : State} {ℓ_new ℓ_old : Loan}
    (hf : (Ω.substLoan ℓ_new ℓ_old).FreshLoan ℓ_new) : Ω.FreshLoan ℓ_old := by
  rintro (⟨id, v, hg, hc⟩ | ⟨A, hA, hc⟩)
  · refine hf (Or.inl ⟨id, v.substLoan ℓ_new ℓ_old, by simp [hg], Val.containsLoan_substLoan_new ℓ_new ℓ_old v hc⟩)
  · simp only [RegionAbs.containsLoan, List.any_eq_true] at hc
    obtain ⟨v, hv, hvc⟩ := hc
    refine hf (Or.inr ⟨A.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hA, ?_⟩)
    simp only [RegionAbs.substLoan, RegionAbs.containsLoan, List.any_eq_true, List.mem_map]
    exact ⟨v.substLoan ℓ_new ℓ_old, ⟨v, hv, rfl⟩, Val.containsLoan_substLoan_new ℓ_new ℓ_old v hvc⟩

private theorem State.FreshLoan.of_substLoan_other {Ω : State} {ℓ_new ℓ_old ℓ : Loan}
    (hne_new : ℓ ≠ ℓ_new) (hne_old : ℓ ≠ ℓ_old)
    (hf : (Ω.substLoan ℓ_new ℓ_old).FreshLoan ℓ) : Ω.FreshLoan ℓ := by
  rintro (⟨id, v, hg, hc⟩ | ⟨A, hA, hc⟩)
  · refine hf (Or.inl ⟨id, v.substLoan ℓ_new ℓ_old, by simp [hg], ?_⟩)
    rwa [Val.containsLoan_substLoan_other hne_new hne_old]
  · simp only [RegionAbs.containsLoan, List.any_eq_true] at hc
    obtain ⟨v, hv, hvc⟩ := hc
    refine hf (Or.inr ⟨A.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hA, ?_⟩)
    simp only [RegionAbs.substLoan, RegionAbs.containsLoan, List.any_eq_true, List.mem_map]
    refine ⟨v.substLoan ℓ_new ℓ_old, ⟨v, hv, rfl⟩, ?_⟩
    rwa [Val.containsLoan_substLoan_other hne_new hne_old]

private def BorrowMutTagRel (h_m : Hole) (ℓ₀ ℓ₁ : Loan) (τ_m : Ty) (Ω_l Ω₁ : State) : Prop :=
  h_m.UniqueAbsIn Ω_l ∧
  Ω_l.FreshLoan ℓ₁ ∧
  ∃ v_m,
    Ω_l.lookup h_m = some (.borrowMut ℓ₀ v_m) ∧
    Ω_l.update h_m (.borrowMut ℓ₁ v_m) = some Ω₁ ∧
    v_m.sizeof = τ_m.sizeof

private theorem BorrowMutTagRel.step_pullback
    {h_m h : Hole} {ℓ₀ ℓ₁ : Loan} {τ_m : Ty} {Ω_l Ω₁ Ω'₁ : State} {u_val w_val : Val}
    (hm : BorrowMutTagRel h_m ℓ₀ ℓ₁ τ_m Ω_l Ω₁)
    (hlook : Ω₁.lookup h = some u_val)
    (hupd : Ω₁.update h w_val = some Ω'₁)
    (hnot_pref : ¬ h.IsPrefixOf h_m)
    (hsize_w : w_val.sizeof = u_val.sizeof)
    (hw_noLoan : w_val.containsLoan ℓ₁ = Bool.false) :
    ∃ Ω'_l,
      Ω_l.lookup h = some u_val ∧
      Ω_l.update h w_val = some Ω'_l ∧
      BorrowMutTagRel h_m ℓ₀ ℓ₁ τ_m Ω'_l Ω'₁ := by
  obtain ⟨huniq_m, hfresh₁, v_m, hlook_m, hupd_m, hsize_m⟩ := hm
  have hlook_m₁ : Ω₁.lookup h_m = some (.borrowMut ℓ₁ v_m) := State.lookup_of_update hupd_m
  by_cases hp : h_m.IsPrefixOf h
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · exact False.elim (hnot_pref (Hole.isPrefixOf_refl h_m))
    · have hl := hlook
      rw [State.lookup_append hlook_m₁, Val.lookup_prepend] at hl
      cases δ <;> simp [Val.lookup] at hl
      obtain ⟨w_m, hw_upd, hupd_m'₁⟩ :=
        State.update_append_inv hlook_m₁ (Hole.ValHole.prepend .borrowMut vh') hupd
      rw [Val.update_prepend] at hw_upd
      rcases Option.map_eq_some_iff.mp hw_upd with ⟨v'_m, hv_upd, rfl⟩
      have hlook_l : Ω_l.lookup (h_m.append (Hole.ValHole.prepend .borrowMut vh')) = some u_val := by
        rw [State.lookup_append hlook_m, Val.lookup_prepend]; simpa [Val.lookup] using hl
      obtain ⟨Ω'_l, hupd_m_l, hlook_m'_l⟩ := State.update_lookup_self hlook_m (.borrowMut ℓ₀ v'_m)
      have hbm_upd : (Val.borrowMut ℓ₀ v_m).update (Hole.ValHole.prepend .borrowMut vh') w_val =
          some (.borrowMut ℓ₀ v'_m) := by
        rw [Val.update_prepend]; simp [hv_upd]
      have hupd_l : Ω_l.update (h_m.append (Hole.ValHole.prepend .borrowMut vh')) w_val = some Ω'_l := by
        rw [State.update_append hlook_m _ hbm_upd]; exact hupd_m_l
      have hupd_m_to_1 : Ω'_l.update h_m (.borrowMut ℓ₁ v'_m) = some Ω'₁ :=
        (State.update_idem hupd_m_l _).trans ((State.update_idem hupd_m _).symm.trans hupd_m'₁)
      exact ⟨Ω'_l, hlook_l, hupd_l, huniq_m.of_update hupd_l,
        State.FreshLoan.of_update hfresh₁ hupd_l hw_noLoan, v'_m, hlook_m'_l, hupd_m_to_1,
        by rw [Val.update_sizeof_eq hl hv_upd hsize_w, hsize_m]⟩
  · have hdisj : h_m.Disjoint h := ⟨hp, hnot_pref⟩
    have hlook_l : Ω_l.lookup h = some u_val := by
      rwa [State.lookup_of_update_disjoint hdisj hupd_m] at hlook
    obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l w_val
    obtain ⟨Ω'_end, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj hupd_m hupd_l
    rw [hupd] at hc₁; injection hc₁ with heq; subst heq
    have hlook_m'_l : Ω'_l.lookup h_m = some (.borrowMut ℓ₀ v_m) := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd_l, hlook_m]
    exact ⟨Ω'_l, hlook_l, hupd_l, huniq_m.of_update hupd_l,
      State.FreshLoan.of_update hfresh₁ hupd_l hw_noLoan, v_m, hlook_m'_l, hc₂, hsize_m⟩

private theorem BorrowMutTagRel.freshLoan {h_m : Hole} {ℓ₀ ℓ₁ ℓ : Loan} {τ_m : Ty} {Ω_l Ω₁ : State}
    (hm : BorrowMutTagRel h_m ℓ₀ ℓ₁ τ_m Ω_l Ω₁) (hne₀ : ℓ ≠ ℓ₀) (hf₁ : Ω₁.FreshLoan ℓ) :
    Ω_l.FreshLoan ℓ := by
  obtain ⟨huniq_m, _, v_m, hlook_m, hupd_m, _⟩ := hm
  have hv_m : v_m.containsLoan ℓ = Bool.false := by
    have hlook_step : Ω₁.lookup (.step h_m .borrowMut) = some v_m := by
      simp [State.lookup, State.lookup_of_update hupd_m]
    exact hf₁.containsLoan_false_of_lookup hlook_step
  exact State.FreshLoan.of_lookup_false_update hlook_m hupd_m
    (by simp [Val.containsLoan, beq_false_of_ne hne₀, hv_m])
    (Hole.uniqueAbsIn_iff_countP.mp huniq_m) hf₁

private theorem activateReserved_comm_substLoan
    {Ω_l Ω'_r : State} {ℓ_new ℓ_old : Loan}
    (hfresh_new : Ω_l.FreshLoan ℓ_new)
    (hvalid_old : Ω_l.ValidSubstLoan ℓ_old)
    (hstep : IsActivateReservedStep (Ω_l.substLoan ℓ_new ℓ_old) Ω'_r) :
    ∃ Ω'_l, IsActivateReservedStep Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  obtain ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_borrow, ℓ, τ, v_r,
    hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
    hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize⟩ := hstep
  rw [State.lookup_substLoan, Option.map_eq_some_iff] at hloan hbor
  obtain ⟨u_loan, hloan_l_raw, hu_loan_eq⟩ := hloan
  obtain ⟨u_bor, hbor_l_raw, hu_bor_eq⟩ := hbor
  cases u_loan <;> simp [Val.substLoan] at hu_loan_eq
  rename_i ℓ_l v_l
  rcases hu_loan_eq with ⟨hℓ_l, rfl⟩
  cases u_bor <;> simp [Val.substLoan] at hu_bor_eq
  rename_i ℓ_b
  have hne_l_new : ℓ_l ≠ ℓ_new := fun he => by
    subst he
    have hc := hfresh_new.containsLoan_false_of_lookup hloan_l_raw
    simp [Val.containsLoan] at hc
  have hne_b_new : ℓ_b ≠ ℓ_new := fun he => by
    subst he
    have hc := hfresh_new.containsLoan_false_of_lookup hbor_l_raw
    simp [Val.containsLoan] at hc
  have hℓ_b_eq_l : ℓ_b = ℓ_l := by
    by_cases hl : ℓ_l = ℓ_old <;> by_cases hb : ℓ_b = ℓ_old
    · rw [hl, hb]
    · simp only [hl, ↓reduceIte] at hℓ_l; simp only [hb, ↓reduceIte] at hu_bor_eq
      exact False.elim (hne_b_new (hu_bor_eq.trans hℓ_l.symm))
    · simp only [hl, ↓reduceIte] at hℓ_l; simp only [hb, ↓reduceIte] at hu_bor_eq
      exact False.elim (hne_l_new (hℓ_l.trans hu_bor_eq.symm))
    · simp only [hl, ↓reduceIte] at hℓ_l; simp only [hb, ↓reduceIte] at hu_bor_eq
      exact hu_bor_eq.trans hℓ_l.symm
  cases hℓ_b_eq_l
  have hvalid_l : v_l.canEndMutBor = Bool.true := by
    rwa [Val.canEndMutBor_substLoan] at hvalid
  have hsize_l : v_l.sizeof = τ.sizeof := by
    rwa [Val.sizeof_substLoan] at hsize
  have hdisj_bor_loan := activateReserved_disj_bor_loan hloan_l_raw hbor_l_raw hvalid_l
  obtain ⟨Ω₁_l, hclear₁_l, _⟩ := State.update_lookup_self hbor_l_raw .bot
  have hloan_1l : Ω₁_l.lookup h_loan = some (.loanShr ℓ_l v_l) := by
    rw [State.lookup_of_update_disjoint hdisj_bor_loan hclear₁_l, hloan_l_raw]
  obtain ⟨Ω₂_l, hclear₂_l, hlook_2l_loan⟩ := State.update_lookup_self hloan_1l v_l
  have hc1_eq : Ω₁_r = Ω₁_l.substLoan ℓ_new ℓ_old := by
    have h := State.update_substLoan Ω_l h_borrow .bot ℓ_new ℓ_old
    simp only [Val.substLoan, hclear₁, hclear₁_l, Option.map_some, Option.some.injEq] at h
    exact h
  subst hc1_eq
  have hc2_eq : Ω₂_r = Ω₂_l.substLoan ℓ_new ℓ_old := by
    have h := State.update_substLoan Ω₁_l h_loan v_l ℓ_new ℓ_old
    simp only [hclear₂, hclear₂_l, Option.map_some, Option.some.injEq] at h
    exact h
  subst hc2_eq
  obtain ⟨Ω₃_l, hupd₁_l, hlook_3l_bor⟩ := State.update_lookup_self hbor_l_raw (.borrowMut ℓ_l v_l)
  have hloan_3l : Ω₃_l.lookup h_loan = some (.loanShr ℓ_l v_l) := by
    rw [State.lookup_of_update_disjoint hdisj_bor_loan hupd₁_l, hloan_l_raw]
  obtain ⟨Ω'_l, hupd₂_l, hlook'_loan⟩ := State.update_lookup_self hloan_3l (.loanMut ℓ_l τ)
  have hℓ_l_beq : (if ℓ_l == ℓ_old then ℓ_new else ℓ_l) = ℓ := by
    by_cases h : ℓ_l = ℓ_old <;> simp_all
  have hu1_eq : Ω₃_r = Ω₃_l.substLoan ℓ_new ℓ_old := by
    have h := State.update_substLoan Ω_l h_borrow (.borrowMut ℓ_l v_l) ℓ_new ℓ_old
    simp only [Val.substLoan, hℓ_l_beq, hupd₁, hupd₁_l, Option.map_some, Option.some.injEq] at h
    exact h
  subst hu1_eq
  have hu2_eq : Ω'_r = Ω'_l.substLoan ℓ_new ℓ_old := by
    have h := State.update_substLoan Ω₃_l h_loan (.loanMut ℓ_l τ) ℓ_new ℓ_old
    simp only [Val.substLoan, hℓ_l_beq, hupd₂, hupd₂_l, Option.map_some, Option.some.injEq] at h
    exact h
  subst hu2_eq
  have hvl_no_new : v_l.containsLoan ℓ_new = Bool.false := by
    have hc := hfresh_new.containsLoan_false_of_lookup hloan_l_raw
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc; exact hc.2
  have hfresh_new' : Ω'_l.FreshLoan ℓ_new := by
    have hf₃ := State.FreshLoan.of_update hfresh_new hupd₁_l
      (by simp [Val.containsLoan, hne_l_new.symm, hvl_no_new])
    exact State.FreshLoan.of_update hf₃ hupd₂_l
      (by simp [Val.containsLoan, hne_l_new.symm])
  have huniq_loan : h_loan.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs
  have huniq_bor : h_borrow.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_of_insideAbs_false hborNotAbs
  by_cases hEqOld : ℓ_l = ℓ_old
  · subst hEqOld
    simp only [↓reduceIte] at hℓ_l; subst hℓ_l
    have hnoLoan_l : Ω₂_l.FreshLoan ℓ_l := State.FreshLoan.of_substLoan_new hnoLoan
    have hvl_no_old : v_l.containsLoan ℓ_l = Bool.false :=
      hnoLoan_l.containsLoan_false_of_lookup hlook_2l_loan
    have h13 : Ω₁_l.update h_borrow (.borrowMut ℓ_l v_l) = some Ω₃_l :=
      (State.update_idem hclear₁_l _).trans hupd₁_l
    obtain ⟨Ω_mid, hm₁, hm₂⟩ := State.update_comm_of_disjoint hdisj_bor_loan.symm hclear₂_l h13
    have hm_end : Ω_mid.update h_loan (.loanMut ℓ_l τ) = some Ω'_l :=
      (State.update_idem hm₂ _).trans hupd₂_l
    have hlook_2l_bor : Ω₂_l.lookup h_borrow = some .bot := by
      rw [State.lookup_of_update_disjoint hdisj_bor_loan.symm hclear₂_l]
      exact State.lookup_of_update hclear₁_l
    have hlook_mid_loan : Ω_mid.lookup h_loan = some v_l := by
      rw [State.lookup_of_update_disjoint hdisj_bor_loan hm₁, hlook_2l_loan]
    have hvalid_old' : Ω'_l.ValidSubstLoan ℓ_l := by
      refine Or.inl ⟨?_, ?_, ?_, ?_⟩
      · apply Classical.byContradiction; intro hno
        exact IsZeroOf.not_of_lookup_pos (valStepAdditive_countLoanMut ℓ_l).toHoleAdditive
          hlook'_loan (Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs)
          (by simp [Val.countLoanMut]) (isZeroOf_countLoanMut_iff.mpr hno)
      · rw [atMostOneBorrowMut_iff]
        have hz2 : IsZeroOf (Val.countBorrowMut ℓ_l) Ω₂_l :=
          isZeroOf_countBorrowMut_iff.mpr (fun hc => hnoLoan_l (State.containsLoan_of_containsBorrowMut hc))
        have hvl_bm : v_l.countBorrowMut ℓ_l = 0 := by
          apply Val.countBorrowMut_eq_zero_of_containsBorrowMut_false
          cases hc : v_l.containsBorrowMut ℓ_l with
          | false => rfl
          | true => rw [Val.containsLoan_of_containsBorrowMut hc] at hvl_no_old; cases hvl_no_old
        have hamo_mid := AtMostOneOf.of_zero_update (valStepAdditive_countBorrowMut ℓ_l)
          hz2 hlook_2l_bor hm₁ (Hole.uniqueAbsIn_of_insideAbs_false hborNotAbs)
          (by simp [Val.countBorrowMut, hvl_bm])
        exact hamo_mid.of_update_le (valStepAdditive_countBorrowMut ℓ_l)
          hlook_mid_loan hm_end (Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs)
          (by simp [Val.countBorrowMut])
      · rw [← isZeroOf_countLoanShr_iff]
        have hz2 : IsZeroOf (Val.countLoanShr ℓ_l) Ω₂_l :=
          isZeroOf_countLoanShr_iff.mpr (State.not_containsLoanShr_of_freshLoan hnoLoan_l)
        have hvl_ls : v_l.countLoanShr ℓ_l = 0 := by
          cases hc : v_l.countLoanShr ℓ_l with
          | zero => rfl
          | succ _ =>
            have hcon := Val.containsLoan_of_containsLoanShr
              (Val.containsLoanShr_iff_countLoanShr_pos.mpr (by rw [hc]; omega))
            rw [hvl_no_old] at hcon; cases hcon
        have hz_mid := (IsZeroOf.iff_of_update_eq (valHoleAdditive_countLoanShr ℓ_l)
          hlook_2l_bor hm₁ (Hole.uniqueAbsIn_of_insideAbs_false hborNotAbs)
          (by simp [Val.countLoanShr, hvl_ls])).mpr hz2
        exact (IsZeroOf.iff_of_update_eq (valHoleAdditive_countLoanShr ℓ_l)
          hlook_mid_loan hm_end (Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs)
          (by simp [Val.countLoanShr, hvl_ls])).mpr hz_mid
      · have hn2 : ¬ Ω₂_l.containsBorrowShrRes ℓ_l := fun hc => by
          rcases hc with ⟨i, w, hg, hw⟩ | ⟨A, hA, hAw⟩
          · exact hnoLoan_l (Or.inl ⟨i, w, hg, Val.containsLoan_of_containsBorrowShrRes hw⟩)
          · simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hAw
            obtain ⟨w, hw, hwc⟩ := hAw
            exact hnoLoan_l (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨w, hw, Val.containsLoan_of_containsBorrowShrRes hwc⟩⟩)
        have hvl_bs : v_l.containsBorrowShrRes ℓ_l = Bool.false := by
          cases hc : v_l.containsBorrowShrRes ℓ_l with
          | false => rfl
          | true => rw [Val.containsLoan_of_containsBorrowShrRes hc] at hvl_no_old; cases hvl_no_old
        have hn_mid := State.not_containsBorrowShrRes_of_update_any hm₁ hn2
          (by simp [Val.containsBorrowShrRes, hvl_bs])
        exact State.not_containsBorrowShrRes_of_update_any hm_end hn_mid rfl
    exact ⟨Ω'_l,
      ⟨Ω₁_l, Ω₂_l, Ω₃_l, h_loan, h_borrow, ℓ_l, τ, v_l,
        hloan_l_raw, hbor_l_raw, hloanNotAbs, hborNotAbs, hvalid_l, hnotInShr,
        hclear₁_l, hclear₂_l, hnoLoan_l, hupd₁_l, hupd₂_l, hsize_l⟩,
      StateRel.substLoan hfresh_new' hvalid_old'⟩
  · simp only [hEqOld, ↓reduceIte] at hℓ_l; subst hℓ_l
    have hnoLoan_l : Ω₂_l.FreshLoan ℓ_l :=
      State.FreshLoan.of_substLoan_other hne_l_new hEqOld hnoLoan
    have hneq_sym : (ℓ_old == ℓ_l) = Bool.false := beq_false_of_ne (Ne.symm hEqOld)
    have hvalid_old' : Ω'_l.ValidSubstLoan ℓ_old :=
      hvalid_old.of_relocate_disjoint hdisj_bor_loan hloan_l_raw hbor_l_raw hupd₁_l hupd₂_l
        huniq_loan huniq_bor
        (by simp [Val.containsLoan, Ne.symm hEqOld])
        (by simp [Val.containsLoan, Ne.symm hEqOld])
        (by simp [Val.countLoanMut])
        (by simp [Val.countBorrowMut, hneq_sym])
        (by simp [Val.countLoanShr, hneq_sym])
        (by simp [Val.countBorrowShrRes])
    exact ⟨Ω'_l,
      ⟨Ω₁_l, Ω₂_l, Ω₃_l, h_loan, h_borrow, ℓ_l, τ, v_l,
        hloan_l_raw, hbor_l_raw, hloanNotAbs, hborNotAbs, hvalid_l, hnotInShr,
        hclear₁_l, hclear₂_l, hnoLoan_l, hupd₁_l, hupd₂_l, hsize_l⟩,
      StateRel.substLoan hfresh_new' hvalid_old'⟩

private theorem activateReserved_comm_reborrowMutBorrow
    {Ω_l Ω₁ Ω'_r : State} {h_m : Hole} {ℓ₀ ℓ₁ : Loan} {v_m : Val} {τ_m : Ty} {u : Unnamed}
    (hlook_m : Ω_l.lookup h_m = some (.borrowMut ℓ₀ v_m))
    (hfresh₁ : Ω_l.FreshLoan ℓ₁)
    (hupd_m : Ω_l.update h_m (.borrowMut ℓ₁ v_m) = some Ω₁)
    (hfreshAnon : Ω₁ (.unnamed u) = Option.none)
    (hsize_m : v_m.sizeof = τ_m.sizeof)
    (huniq_m : h_m.UniqueAbsIn Ω_l)
    (hstep : IsActivateReservedStep (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ_m))) Ω'_r) :
    ∃ Ω'_l, IsActivateReservedStep Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  let w_u : Val := .borrowMut ℓ₀ (.loanMut ℓ₁ τ_m)
  obtain ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_borrow, ℓ, τ, v_r,
    hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
    hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize⟩ := hstep
  have hlook_wu : (Ω₁.set (.unnamed u) w_u).lookup (.id (.unnamed u)) = some w_u :=
    State.set_self Ω₁ (.unnamed u) w_u
  have hroot_loan : h_loan.root ≠ .id (.unnamed u) := by
    intro hr
    obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h_loan
    rw [hr, Hole.ofRoot] at h_eq
    have hl := hloan
    rw [h_eq, State.lookup_append hlook_wu] at hl
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup, w_u] at hl
    · rw [Val.lookup_prepend] at hl
      cases δ <;> simp [Val.lookup, w_u] at hl
      rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ', _, rfl⟩
      · simp [Val.lookup] at hl
      · rw [Val.lookup_prepend] at hl; cases δ' <;> simp [Val.lookup] at hl
  have hroot_bor : h_borrow.root ≠ .id (.unnamed u) := by
    intro hr
    obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h_borrow
    rw [hr, Hole.ofRoot] at h_eq
    have hl := hbor
    rw [h_eq, State.lookup_append hlook_wu] at hl
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup, w_u] at hl
    · rw [Val.lookup_prepend] at hl
      cases δ <;> simp [Val.lookup, w_u] at hl
      rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ', _, rfl⟩
      · simp [Val.lookup] at hl
      · rw [Val.lookup_prepend] at hl; cases δ' <;> simp [Val.lookup] at hl
  have hloan_1 : Ω₁.lookup h_loan = some (.loanShr ℓ v_r) := by
    rwa [State.lookup_set_ne_root Ω₁ w_u hroot_loan] at hloan
  have hbor_1 : Ω₁.lookup h_borrow = some (.borrowRes ℓ) := by
    rwa [State.lookup_set_ne_root Ω₁ w_u hroot_bor] at hbor
  rw [State.update_set_ne_root Ω₁ w_u .bot hroot_bor] at hclear₁
  rcases Option.map_eq_some_iff.mp hclear₁ with ⟨Ω₁_1, hclear₁_1, rfl⟩
  rw [State.update_set_ne_root Ω₁_1 w_u v_r hroot_loan] at hclear₂
  rcases Option.map_eq_some_iff.mp hclear₂ with ⟨Ω₂_1, hclear₂_1, rfl⟩
  have hwu_no_ℓ : w_u.containsLoan ℓ = Bool.false :=
    hnoLoan.containsLoan_false_of_lookup (h := .id (.unnamed u)) (State.set_self Ω₂_1 (.unnamed u) w_u)
  have hne₀ : ℓ ≠ ℓ₀ := fun he => by subst he; simp [w_u, Val.containsLoan] at hwu_no_ℓ
  have hne₁ : ℓ ≠ ℓ₁ := fun he => by subst he; simp [w_u, Val.containsLoan] at hwu_no_ℓ
  have hnoLoan_1 : Ω₂_1.FreshLoan ℓ := by
    rintro (⟨id', z, hg, hcon⟩ | hA)
    · by_cases hid : id' = .unnamed u
      · subst hid
        rw [State.update_apply_ne_root hclear₂_1 hroot_loan,
            State.update_apply_ne_root hclear₁_1 hroot_bor, hfreshAnon] at hg
        cases hg
      · exact hnoLoan (Or.inl ⟨id', z, by rw [State.set_ne Ω₂_1 w_u hid, hg], hcon⟩)
    · exact hnoLoan (Or.inr hA)
  rw [State.update_set_ne_root Ω₁ w_u (.borrowMut ℓ v_r) hroot_bor] at hupd₁
  rcases Option.map_eq_some_iff.mp hupd₁ with ⟨Ω₃_1, hupd₁_1, rfl⟩
  rw [State.update_set_ne_root Ω₃_1 w_u (.loanMut ℓ τ) hroot_loan] at hupd₂
  rcases Option.map_eq_some_iff.mp hupd₂ with ⟨Ω'_1, hupd₂_1, rfl⟩
  have hfreshAnon' : Ω'_1 (.unnamed u) = Option.none := by
    rw [State.update_apply_ne_root hupd₂_1 hroot_loan,
        State.update_apply_ne_root hupd₁_1 hroot_bor, hfreshAnon]
  have hlook_m₁ : Ω₁.lookup h_m = some (.borrowMut ℓ₁ v_m) := State.lookup_of_update hupd_m
  have hnot_bor_pref : ¬ h_borrow.IsPrefixOf h_m := by
    intro hp
    obtain ⟨vh, heq⟩ := Hole.isPrefixOf_iff_append.mp hp
    rw [heq, State.lookup_append hbor_1 vh] at hlook_m₁
    obtain ⟨_, hc⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowRes ℓ) hlook_m₁
    cases hc
  have hm : BorrowMutTagRel h_m ℓ₀ ℓ₁ τ_m Ω_l Ω₁ :=
    ⟨huniq_m, hfresh₁, v_m, hlook_m, hupd_m, hsize_m⟩
  by_cases hp_loan : h_loan.IsPrefixOf h_m
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp_loan
    have hdisj_bor_loan := activateReserved_disj_bor_loan hloan_1 hbor_1 hvalid
    have hdisj_m_bor : (h_loan.append vh).Disjoint h_borrow := by
      refine ⟨fun hp => ?_, hnot_bor_pref⟩
      obtain ⟨vh₂, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      rw [Hole.append_assoc] at hdisj_bor_loan
      exact hdisj_bor_loan.2 (Hole.isPrefixOf_append h_loan (vh.append vh₂))
    have hbor_l : Ω_l.lookup h_borrow = some (.borrowRes ℓ) := by
      rwa [State.lookup_of_update_disjoint hdisj_m_bor hupd_m] at hbor_1
    cases hloan_l_opt : Ω_l.lookup h_loan with
    | none => rw [State.lookup_append_none hloan_l_opt] at hlook_m; contradiction
    | some w_l =>
      have hw_look : w_l.lookup vh = some (.borrowMut ℓ₀ v_m) := by
        rwa [State.lookup_append hloan_l_opt] at hlook_m
      obtain ⟨w_r, hw_upd, hupd_loan_1⟩ := State.update_append_inv hloan_l_opt vh hupd_m
      have hw_r_eq : w_r = .loanShr ℓ v_r :=
        Option.some.inj ((State.lookup_of_update hupd_loan_1).symm.trans hloan_1)
      subst hw_r_eq
      obtain ⟨v_l, vh', rfl, rfl, hv_look, hv_upd⟩ :=
        Val.loanShr_of_update_ne_loanShr hw_look hw_upd (by rintro ⟨⟩)
      have hvalid_l : v_l.canEndMutBor = Bool.true := by
        have hvm_can : v_m.canEndMutBor = Bool.true := by
          have hc := Val.canEndMutBor_of_lookup hvalid (Val.lookup_of_update hv_upd)
          simpa [Val.canEndMutBor] using hc
        exact Val.canEndMutBor_of_lookup_update hv_look (by simp [Val.canEndMutBor, hvm_can]) hv_upd hvalid
      have hsize_l : v_l.sizeof = τ.sizeof := by
        have heq := Val.update_sizeof_eq hv_look hv_upd rfl
        omega
      obtain ⟨Ω₁_l, hclear₁_l, _⟩ := State.update_lookup_self hbor_l .bot
      have hloan_1l : Ω₁_l.lookup h_loan = some (.loanShr ℓ v_l) := by
        rw [State.lookup_of_update_disjoint hdisj_bor_loan hclear₁_l, hloan_l_opt]
      obtain ⟨Ω₂_l, hclear₂_l, hlook_2l⟩ := State.update_lookup_self hloan_1l v_l
      obtain ⟨Ω₁_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj_bor_loan hclear₁_l hupd_loan_1
      rw [hclear₁_1] at hc₂; injection hc₂ with e1; subst e1
      have hupd_2_to_1 : Ω₂_l.update (h_loan.append vh') (.borrowMut ℓ₁ v_m) = some Ω₂_1 := by
        rw [State.update_append hlook_2l vh' hv_upd]
        exact (State.update_idem hclear₂_l v_r).trans ((State.update_idem hc₁ v_r).symm.trans hclear₂_1)
      have hlook_2_vh : Ω₂_l.lookup (h_loan.append vh') = some (.borrowMut ℓ₀ v_m) := by
        rw [State.lookup_append hlook_2l]; exact hv_look
      have hvm_no_ℓ : v_m.containsLoan ℓ = Bool.false := by
        have hlook_bm2 : Ω₂_1.lookup (h_loan.append vh') = some (.borrowMut ℓ₁ v_m) :=
          State.lookup_of_update hupd_2_to_1
        have hc := hnoLoan_1.containsLoan_false_of_lookup hlook_bm2
        simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc; exact hc.2
      have hnotAbs_2_vh : (h_loan.append vh').insideAbs = Bool.false := by
        rw [Hole.insideAbs_append]; exact hloanNotAbs
      have hnoLoan_l : Ω₂_l.FreshLoan ℓ :=
        State.FreshLoan.of_lookup_false_update hlook_2_vh hupd_2_to_1
          (by simp [Val.containsLoan, beq_false_of_ne hne₀, hvm_no_ℓ])
          (fun _ hc => by rw [Hole.absId?_eq_none_of_not_insideAbs hnotAbs_2_vh] at hc; cases hc) hnoLoan_1
      obtain ⟨Ω₃_l, hupd₁_l, hlook_3l_bor⟩ := State.update_lookup_self hbor_l (.borrowMut ℓ v_l)
      have hloan_3l : Ω₃_l.lookup h_loan = some (.loanShr ℓ v_l) := by
        rw [State.lookup_of_update_disjoint hdisj_bor_loan hupd₁_l, hloan_l_opt]
      obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_3l (.loanMut ℓ τ)
      have hlook_final_bor : Ω'_l.lookup h_borrow = some (.borrowMut ℓ v_l) := by
        rw [State.lookup_of_update_disjoint hdisj_bor_loan.symm hupd₂_l, hlook_3l_bor]
      have hlook_final_vh : Ω'_l.lookup ((Hole.step h_borrow .borrowMut).append vh') = some (.borrowMut ℓ₀ v_m) := by
        have hstep_bor : Ω'_l.lookup (.step h_borrow .borrowMut) = some v_l := by
          simp [State.lookup, hlook_final_bor]
        rw [State.lookup_append hstep_bor]; exact hv_look
      have hupd_final_vh : Ω'_l.update ((Hole.step h_borrow .borrowMut).append vh') (.borrowMut ℓ₁ v_m) =
          some Ω'_1 := by
        have hbor_upd : (Val.borrowMut ℓ v_l).update (Hole.ValHole.prepend .borrowMut vh') (.borrowMut ℓ₁ v_m) =
            some (.borrowMut ℓ v_r) := by
          rw [Val.update_prepend]; simp [hv_upd]
        rw [← Hole.append_prepend, State.update_append hlook_final_bor _ hbor_upd]
        obtain ⟨Ω_vr, h_vr, _⟩ := State.update_lookup_self hbor_l (.borrowMut ℓ v_r)
        obtain ⟨Ω₃_mid, he₁, he₂⟩ := State.update_comm_of_disjoint hdisj_bor_loan.symm hupd_loan_1 h_vr
        rw [hupd₁_1] at he₁; injection he₁ with e3; subst e3
        have h_vr_loan : Ω_vr.update h_loan (.loanMut ℓ τ) = some Ω'_1 :=
          (State.update_idem he₂ (.loanMut ℓ τ)).symm.trans hupd₂_1
        have h3l_bor : Ω₃_l.update h_borrow (.borrowMut ℓ v_r) = some Ω_vr :=
          (State.update_idem hupd₁_l (.borrowMut ℓ v_r)).trans h_vr
        obtain ⟨Ω_end, hf₁, hf₂⟩ := State.update_comm_of_disjoint hdisj_bor_loan.symm hupd₂_l h3l_bor
        rw [h_vr_loan] at hf₂; injection hf₂ with e4; subst e4
        exact hf₁
      have hvl_no_1 : v_l.containsLoan ℓ₁ = Bool.false := by
        have hc := hfresh₁.containsLoan_false_of_lookup hloan_l_opt
        simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc; exact hc.2
      have hfresh₁' : Ω'_l.FreshLoan ℓ₁ := by
        have hf₃ := State.FreshLoan.of_update hfresh₁ hupd₁_l
          (by simp [Val.containsLoan, hne₁.symm, hvl_no_1])
        exact State.FreshLoan.of_update hf₃ hupd₂_l
          (by simp [Val.containsLoan, hne₁.symm])
      exact ⟨Ω'_l,
        ⟨Ω₁_l, Ω₂_l, Ω₃_l, h_loan, h_borrow, ℓ, τ, v_l,
          hloan_l_opt, hbor_l, hloanNotAbs, hborNotAbs, hvalid_l, hnotInShr,
          hclear₁_l, hclear₂_l, hnoLoan_l, hupd₁_l, hupd₂_l, hsize_l⟩,
        StateRel.reborrowMutBorrow hlook_final_vh hfresh₁' hupd_final_vh hfreshAnon' hsize_m
          (Hole.uniqueAbsIn_of_insideAbs_false (by rw [Hole.insideAbs_append]; exact hborNotAbs))⟩
  · have hdisj_bor_loan := activateReserved_disj_bor_loan hloan_1 hbor_1 hvalid
    have hloan_l_direct : Ω_l.lookup h_loan = some (.loanShr ℓ v_r) := by
      by_cases hp : h_m.IsPrefixOf h_loan
      · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · exact False.elim (hp_loan (Hole.isPrefixOf_refl h_m))
        · have hl := hloan_1
          rw [State.lookup_append hlook_m₁, Val.lookup_prepend] at hl
          cases δ <;> simp [Val.lookup] at hl
          rw [State.lookup_append hlook_m, Val.lookup_prepend]; simpa [Val.lookup] using hl
      · have hdisj : h_m.Disjoint h_loan := ⟨hp, hp_loan⟩
        rwa [State.lookup_of_update_disjoint hdisj hupd_m] at hloan_1
    have hvr_no_1 : v_r.containsLoan ℓ₁ = Bool.false := by
      have hc := hfresh₁.containsLoan_false_of_lookup hloan_l_direct
      simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc; exact hc.2
    obtain ⟨Ω₁_l, hbor_l, hclear₁_l, hm₁⟩ :=
      hm.step_pullback hbor_1 hclear₁_1 hnot_bor_pref rfl rfl
    have hloan_1_1 : Ω₁_1.lookup h_loan = some (.loanShr ℓ v_r) := by
      rw [State.lookup_of_update_disjoint hdisj_bor_loan hclear₁_1, hloan_1]
    obtain ⟨Ω₂_l, _, hclear₂_l, hm₂⟩ :=
      hm₁.step_pullback hloan_1_1 hclear₂_1 hp_loan rfl hvr_no_1
    have hnoLoan_l : Ω₂_l.FreshLoan ℓ := hm₂.freshLoan hne₀ hnoLoan_1
    obtain ⟨Ω₃_l, _, hupd₁_l, hm₃⟩ :=
      hm.step_pullback hbor_1 hupd₁_1 hnot_bor_pref rfl
        (by simp [Val.containsLoan, hne₁.symm, hvr_no_1])
    have hloan_3_1 : Ω₃_1.lookup h_loan = some (.loanShr ℓ v_r) := by
      rw [State.lookup_of_update_disjoint hdisj_bor_loan hupd₁_1, hloan_1]
    obtain ⟨Ω'_l, _, hupd₂_l, hm'⟩ :=
      hm₃.step_pullback hloan_3_1 hupd₂_1 hp_loan hsize.symm
        (by simp [Val.containsLoan, hne₁.symm])
    obtain ⟨huniq'_m, hfresh'₁, v'_m, hlook'_m, hupd'_m, hsize'_m⟩ := hm'
    exact ⟨Ω'_l,
      ⟨Ω₁_l, Ω₂_l, Ω₃_l, h_loan, h_borrow, ℓ, τ, v_r,
        hloan_l_direct, hbor_l, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
        hclear₁_l, hclear₂_l, hnoLoan_l, hupd₁_l, hupd₂_l, hsize⟩,
      StateRel.reborrowMutBorrow hlook'_m hfresh'₁ hupd'_m hfreshAnon' hsize'_m huniq'_m⟩

private theorem activateReserved_comm_wrapLoanShr
    {Ω_l Ω₁ Ω'₁ : State} {h_wrap : Hole} {v_s : Val} {ℓ_s ℓ : Loan}
    (hlook_s : Ω_l.lookup h_wrap = some v_s)
    (hupd_s : Ω_l.update h_wrap (.loanShr ℓ_s v_s) = some Ω₁)
    (huniq_s : h_wrap.UniqueAbsIn Ω_l)
    (hne_s : ℓ ≠ ℓ_s)
    (hstep : IsActivateReservedStepOn ℓ Ω₁ Ω'₁) :
    ∃ Ω'_l Ω₃_l v'_s h_loan h_bor τ v_r,
      IsActivateReservedStepOn ℓ Ω_l Ω'_l ∧
      h_loan.insideAbs = Bool.false ∧ h_bor.insideAbs = Bool.false ∧
      h_bor.Disjoint h_loan ∧
      v_r.canEndMutBor = Bool.true ∧ h_loan.insideSharedValue = Bool.false ∧
      Ω_l.lookup h_loan = some (.loanShr ℓ v_r) ∧
      Ω_l.lookup h_bor = some (.borrowRes ℓ) ∧
      Ω_l.update h_bor (.borrowMut ℓ v_r) = some Ω₃_l ∧
      Ω₃_l.update h_loan (.loanMut ℓ τ) = some Ω'_l ∧
      Ω'_l.lookup h_wrap = some v'_s ∧
      Ω'_l.update h_wrap (.loanShr ℓ_s v'_s) = some Ω'₁ ∧
      h_wrap.UniqueAbsIn Ω'_l ∧
      ((h_wrap.Disjoint h_bor ∧ v'_s = v_s) ∨
        ∃ vh_b, h_bor = h_wrap.append vh_b ∧ v_s.lookup vh_b = some (.borrowRes ℓ) ∧
          v_s.update vh_b (.borrowMut ℓ v_r) = some v'_s ∧ Ω_l.update h_wrap v'_s = some Ω₃_l) := by
  obtain ⟨Ω₁_1, Ω₂_1, Ω₃_1, h_loan, h_borrow, τ, v_r,
    hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
    hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize⟩ := hstep
  have hlook_s₁ : Ω₁.lookup h_wrap = some (.loanShr ℓ_s v_s) := State.lookup_of_update hupd_s
  have hdisj_wrap_loan : h_wrap.Disjoint h_loan := by
    refine ⟨?_, ?_⟩
    · intro hp
      obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp only [Hole.append] at hloan; rw [hloan] at hlook_s₁
        cases hlook_s₁; exact hne_s rfl
      · have hl := hloan
        rw [State.lookup_append hlook_s₁, Val.lookup_prepend] at hl
        cases δ <;> simp [Val.lookup] at hl
        rw [Hole.append_prepend, Hole.insideSharedValue_append, Hole.insideSharedValue, ValStep.isShared] at hnotInShr
        simp at hnotInShr
    · intro hp
      obtain ⟨vh, heq⟩ := Hole.isPrefixOf_iff_append.mp hp
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp only [Hole.append] at heq; subst heq; rw [hloan] at hlook_s₁
        cases hlook_s₁; exact hne_s rfl
      · have hs := hlook_s₁
        rw [heq, State.lookup_append hloan, Val.lookup_prepend] at hs
        cases δ <;> simp [Val.lookup] at hs
        have hc := Val.canEndMutBor_of_lookup hvalid hs
        simp [Val.canEndMutBor] at hc
  have hloan_l : Ω_l.lookup h_loan = some (.loanShr ℓ v_r) := by
    rwa [State.lookup_of_update_disjoint hdisj_wrap_loan hupd_s] at hloan
  rcases Hole.trichotomy_of_lookup_isAtomic hbor (Val.isAtomic_borrowRes ℓ) hlook_s₁ with
    ⟨vh, rfl⟩ | hdisj_bor_wrap
  · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh_b, rfl⟩
    · simp [Hole.append] at hbor; rw [hbor] at hlook_s₁; cases hlook_s₁
    · have hb := hbor
      rw [State.lookup_append hlook_s₁, Val.lookup_prepend] at hb
      cases δ <;> simp [Val.lookup] at hb
      have hbor_l : Ω_l.lookup (h_wrap.append vh_b) = some (.borrowRes ℓ) := by
        rw [State.lookup_append hlook_s]; exact hb
      have hborNotAbs_l : (h_wrap.append vh_b).insideAbs = Bool.false := by
        rw [Hole.insideAbs_append] at hborNotAbs ⊢; exact hborNotAbs
      have hdisj_bor_loan_l : (h_wrap.append vh_b).Disjoint h_loan :=
        activateReserved_disj_bor_loan hloan_l hbor_l hvalid
      obtain ⟨Ω₁_l, hclear₁_l, _⟩ := State.update_lookup_self hbor_l .bot
      obtain ⟨vs_bot, hvs_bot, hupd_w_bot⟩ := State.update_append_inv hlook_s vh_b hclear₁_l
      have hls_bot : (Val.loanShr ℓ_s v_s).update (Hole.ValHole.prepend .loanShr vh_b) .bot =
          some (.loanShr ℓ_s vs_bot) := by rw [Val.update_prepend]; simp [hvs_bot]
      have hclear₁_w : Ω₁.update h_wrap (.loanShr ℓ_s vs_bot) = some Ω₁_1 := by
        rw [← State.update_append hlook_s₁ _ hls_bot]; exact hclear₁
      have h1l_to_11 : Ω₁_l.update h_wrap (.loanShr ℓ_s vs_bot) = some Ω₁_1 :=
        (State.update_idem hupd_w_bot _).trans ((State.update_idem hupd_s _).symm.trans hclear₁_w)
      have hloan_1l : Ω₁_l.lookup h_loan = some (.loanShr ℓ v_r) := by
        rw [State.lookup_of_update_disjoint hdisj_bor_loan_l hclear₁_l, hloan_l]
      obtain ⟨Ω₂_l, hclear₂_l, _⟩ := State.update_lookup_self hloan_1l v_r
      obtain ⟨Ω₂_end, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj_wrap_loan h1l_to_11 hclear₂_l
      rw [hclear₂] at hc₁; injection hc₁ with e1; subst e1
      have hlook_2_w : Ω₂_l.lookup h_wrap = some vs_bot := by
        rw [State.lookup_of_update_disjoint hdisj_wrap_loan.symm hclear₂_l]
        exact State.lookup_of_update hupd_w_bot
      have hvs_bot_no_ℓ : vs_bot.containsLoan ℓ = Bool.false := by
        have hc := hnoLoan.containsLoan_false_of_lookup (State.lookup_of_update hc₂)
        simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc; exact hc.2
      have hnoLoan_l : Ω₂_l.FreshLoan ℓ :=
        State.FreshLoan.of_lookup_false_update hlook_2_w hc₂ hvs_bot_no_ℓ
          (fun _ hc => by
            have hn : h_wrap.insideAbs = Bool.false := by rw [Hole.insideAbs_append] at hborNotAbs; exact hborNotAbs
            rw [Hole.absId?_eq_none_of_not_insideAbs hn] at hc; cases hc) hnoLoan
      obtain ⟨Ω₃_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l (.borrowMut ℓ v_r)
      obtain ⟨v'_s, hv'_s, hupd_w_bm⟩ := State.update_append_inv hlook_s vh_b hupd₁_l
      have hls_bm : (Val.loanShr ℓ_s v_s).update (Hole.ValHole.prepend .loanShr vh_b) (.borrowMut ℓ v_r) =
          some (.loanShr ℓ_s v'_s) := by rw [Val.update_prepend]; simp [hv'_s]
      have hupd₁_w : Ω₁.update h_wrap (.loanShr ℓ_s v'_s) = some Ω₃_1 := by
        rw [← State.update_append hlook_s₁ _ hls_bm]; exact hupd₁
      have h3l_to_31 : Ω₃_l.update h_wrap (.loanShr ℓ_s v'_s) = some Ω₃_1 :=
        (State.update_idem hupd_w_bm _).trans ((State.update_idem hupd_s _).symm.trans hupd₁_w)
      have hloan_3l : Ω₃_l.lookup h_loan = some (.loanShr ℓ v_r) := by
        rw [State.lookup_of_update_disjoint hdisj_bor_loan_l hupd₁_l, hloan_l]
      obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_3l (.loanMut ℓ τ)
      obtain ⟨Ω'_end, hd₁, hd₂⟩ := State.update_comm_of_disjoint hdisj_wrap_loan h3l_to_31 hupd₂_l
      rw [hupd₂] at hd₁; injection hd₁ with e2; subst e2
      have hlook'_w : Ω'_l.lookup h_wrap = some v'_s := by
        rw [State.lookup_of_update_disjoint hdisj_wrap_loan.symm hupd₂_l]
        exact State.lookup_of_update hupd_w_bm
      exact ⟨Ω'_l, Ω₃_l, v'_s, h_loan, h_wrap.append vh_b, τ, v_r,
        ⟨Ω₁_l, Ω₂_l, Ω₃_l, h_loan, h_wrap.append vh_b, τ, v_r,
          hloan_l, hbor_l, hloanNotAbs, hborNotAbs_l, hvalid, hnotInShr,
          hclear₁_l, hclear₂_l, hnoLoan_l, hupd₁_l, hupd₂_l, hsize⟩,
        hloanNotAbs, hborNotAbs_l, hdisj_bor_loan_l, hvalid, hnotInShr,
        hloan_l, hbor_l, hupd₁_l, hupd₂_l,
        hlook'_w, hd₂, (huniq_s.of_update hupd₁_l).of_update hupd₂_l,
        Or.inr ⟨vh_b, rfl, hb, hv'_s, hupd_w_bm⟩⟩
  · have hdisj_wrap_bor : h_wrap.Disjoint h_borrow := hdisj_bor_wrap.symm
    have hdisj_bor_loan := activateReserved_disj_bor_loan hloan hbor hvalid
    have hbor_l : Ω_l.lookup h_borrow = some (.borrowRes ℓ) := by
      rwa [State.lookup_of_update_disjoint hdisj_wrap_bor hupd_s] at hbor
    obtain ⟨Ω₁_l, hclear₁_l, _⟩ := State.update_lookup_self hbor_l .bot
    have hloan_1l : Ω₁_l.lookup h_loan = some (.loanShr ℓ v_r) := by
      rw [State.lookup_of_update_disjoint hdisj_bor_loan hclear₁_l, hloan_l]
    obtain ⟨Ω₂_l, hclear₂_l, _⟩ := State.update_lookup_self hloan_1l v_r
    obtain ⟨Ω₁_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj_wrap_bor hupd_s hclear₁_l
    rw [hclear₁] at hc₁; injection hc₁ with e1; subst e1
    obtain ⟨Ω₂_mid, hd₁, hd₂⟩ := State.update_comm_of_disjoint hdisj_wrap_loan hc₂ hclear₂_l
    rw [hclear₂] at hd₁; injection hd₁ with e2; subst e2
    have hlook_2_w : Ω₂_l.lookup h_wrap = some v_s := by
      rw [State.lookup_of_update_disjoint hdisj_wrap_loan.symm hclear₂_l,
          State.lookup_of_update_disjoint hdisj_wrap_bor.symm hclear₁_l, hlook_s]
    have hvs_no_ℓ : v_s.containsLoan ℓ = Bool.false := by
      have hc := hnoLoan.containsLoan_false_of_lookup (State.lookup_of_update hd₂)
      simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc; exact hc.2
    have huniq_2 : ∀ a, h_wrap.root.absId? = some a → Ω₂_l.abs.countP (fun B => B.absId == a) ≤ 1 :=
      fun a ha => by
        rw [State.countP_absId_eq_of_update a hclear₂_l, State.countP_absId_eq_of_update a hclear₁_l]
        exact Hole.uniqueAbsIn_iff_countP.mp huniq_s a ha
    have hnoLoan_l : Ω₂_l.FreshLoan ℓ :=
      State.FreshLoan.of_lookup_false_update hlook_2_w hd₂ hvs_no_ℓ huniq_2 hnoLoan
    obtain ⟨Ω₃_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l (.borrowMut ℓ v_r)
    have hloan_3l : Ω₃_l.lookup h_loan = some (.loanShr ℓ v_r) := by
      rw [State.lookup_of_update_disjoint hdisj_bor_loan hupd₁_l, hloan_l]
    obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_3l (.loanMut ℓ τ)
    obtain ⟨Ω₃_mid, he₁, he₂⟩ := State.update_comm_of_disjoint hdisj_wrap_bor hupd_s hupd₁_l
    rw [hupd₁] at he₁; injection he₁ with e3; subst e3
    obtain ⟨Ω'_mid, hf₁, hf₂⟩ := State.update_comm_of_disjoint hdisj_wrap_loan he₂ hupd₂_l
    rw [hupd₂] at hf₁; injection hf₁ with e4; subst e4
    have hlook'_w : Ω'_l.lookup h_wrap = some v_s := by
      rw [State.lookup_of_update_disjoint hdisj_wrap_loan.symm hupd₂_l,
          State.lookup_of_update_disjoint hdisj_wrap_bor.symm hupd₁_l, hlook_s]
    exact ⟨Ω'_l, Ω₃_l, v_s, h_loan, h_borrow, τ, v_r,
      ⟨Ω₁_l, Ω₂_l, Ω₃_l, h_loan, h_borrow, τ, v_r,
        hloan_l, hbor_l, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
        hclear₁_l, hclear₂_l, hnoLoan_l, hupd₁_l, hupd₂_l, hsize⟩,
      hloanNotAbs, hborNotAbs, hdisj_bor_loan, hvalid, hnotInShr,
      hloan_l, hbor_l, hupd₁_l, hupd₂_l,
      hlook'_w, hf₂, (huniq_s.of_update hupd₁_l).of_update hupd₂_l, Or.inl ⟨hdisj_wrap_bor, rfl⟩⟩

private theorem activateReserved_comm_disjoint_loanShr
    {Ω_l Ω₁ Ω'₁ : State} {h_s : Hole} {v_s w_s : Val} {ℓ_a ℓ_b ℓ : Loan}
    (hlook_s : Ω_l.lookup h_s = some (.loanShr ℓ_a v_s))
    (hupd_s : Ω_l.update h_s (.loanShr ℓ_b w_s) = some Ω₁)
    (huniq_s : h_s.UniqueAbsIn Ω_l)
    (hws_imm : w_s.canTakeImmBor = Bool.true)
    (hne_a : ℓ ≠ ℓ_a) (hne_b : ℓ ≠ ℓ_b)
    (hvs_no : v_s.containsLoan ℓ = Bool.false)
    (hstep : IsActivateReservedStepOn ℓ Ω₁ Ω'₁) :
    ∃ Ω'_l Ω₃_l h_loan h_borrow τ v_r,
      h_loan.insideAbs = Bool.false ∧ h_borrow.insideAbs = Bool.false ∧
      h_s.Disjoint h_borrow ∧ h_s.Disjoint h_loan ∧
      h_borrow.Disjoint h_loan ∧
      Ω_l.lookup h_loan = some (.loanShr ℓ v_r) ∧
      Ω_l.lookup h_borrow = some (.borrowRes ℓ) ∧
      Ω_l.update h_borrow (.borrowMut ℓ v_r) = some Ω₃_l ∧
      Ω₃_l.update h_loan (.loanMut ℓ τ) = some Ω'_l ∧
      IsActivateReservedStepOn ℓ Ω_l Ω'_l ∧
      Ω'_l.lookup h_s = some (.loanShr ℓ_a v_s) ∧
      Ω'_l.update h_s (.loanShr ℓ_b w_s) = some Ω'₁ ∧
      h_s.UniqueAbsIn Ω'_l := by
  obtain ⟨Ω₁_1, Ω₂_1, Ω₃_1, h_loan, h_borrow, τ, v_r,
    hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
    hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize⟩ := hstep
  have hlook_s₁ : Ω₁.lookup h_s = some (.loanShr ℓ_b w_s) := State.lookup_of_update hupd_s
  have hdisj_s_bor : h_s.Disjoint h_borrow := by
    rcases Hole.trichotomy_of_lookup_isAtomic hbor (Val.isAtomic_borrowRes ℓ) hlook_s₁ with
      ⟨vh, rfl⟩ | hdisj
    · exfalso
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp [Hole.append] at hbor; rw [hbor] at hlook_s₁; cases hlook_s₁
      · rw [State.lookup_append hlook_s₁, Val.lookup_prepend] at hbor
        cases δ <;> simp [Val.lookup] at hbor
        have hc := Val.canTakeImmBor_of_lookup hws_imm hbor
        simp [Val.canTakeImmBor] at hc
    · exact hdisj.symm
  have hdisj_s_loan : h_s.Disjoint h_loan := by
    refine ⟨?_, ?_⟩
    · intro hp
      obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp only [Hole.append] at hloan; rw [hloan] at hlook_s₁
        cases hlook_s₁; exact hne_b rfl
      · rw [State.lookup_append hlook_s₁, Val.lookup_prepend] at hloan
        cases δ <;> simp [Val.lookup] at hloan
        rw [Hole.append_prepend, Hole.insideSharedValue_append, Hole.insideSharedValue, ValStep.isShared] at hnotInShr
        simp at hnotInShr
    · intro hp
      obtain ⟨vh, heq⟩ := Hole.isPrefixOf_iff_append.mp hp
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp only [Hole.append] at heq; subst heq; rw [hloan] at hlook_s₁
        cases hlook_s₁; exact hne_b rfl
      · rw [heq, State.lookup_append hloan, Val.lookup_prepend] at hlook_s₁
        cases δ <;> simp [Val.lookup] at hlook_s₁
        have hc := Val.canEndMutBor_of_lookup hvalid hlook_s₁
        simp [Val.canEndMutBor] at hc
  have hdisj_bor_loan := activateReserved_disj_bor_loan hloan hbor hvalid
  have hbor_l : Ω_l.lookup h_borrow = some (.borrowRes ℓ) := by
    rwa [State.lookup_of_update_disjoint hdisj_s_bor hupd_s] at hbor
  have hloan_l : Ω_l.lookup h_loan = some (.loanShr ℓ v_r) := by
    rwa [State.lookup_of_update_disjoint hdisj_s_loan hupd_s] at hloan
  obtain ⟨Ω₁_l, hclear₁_l, _⟩ := State.update_lookup_self hbor_l .bot
  have hloan_1l : Ω₁_l.lookup h_loan = some (.loanShr ℓ v_r) := by
    rw [State.lookup_of_update_disjoint hdisj_bor_loan hclear₁_l, hloan_l]
  obtain ⟨Ω₂_l, hclear₂_l, _⟩ := State.update_lookup_self hloan_1l v_r
  obtain ⟨Ω₁_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj_s_bor hupd_s hclear₁_l
  rw [hclear₁] at hc₁; injection hc₁ with e1; subst e1
  obtain ⟨Ω₂_mid, hd₁, hd₂⟩ := State.update_comm_of_disjoint hdisj_s_loan hc₂ hclear₂_l
  rw [hclear₂] at hd₁; injection hd₁ with e2; subst e2
  have hlook_2_s : Ω₂_l.lookup h_s = some (.loanShr ℓ_a v_s) := by
    rw [State.lookup_of_update_disjoint hdisj_s_loan.symm hclear₂_l,
        State.lookup_of_update_disjoint hdisj_s_bor.symm hclear₁_l, hlook_s]
  have huniq_2 : ∀ a, h_s.root.absId? = some a → Ω₂_l.abs.countP (fun B => B.absId == a) ≤ 1 :=
    fun a ha => by
      rw [State.countP_absId_eq_of_update a hclear₂_l, State.countP_absId_eq_of_update a hclear₁_l]
      exact Hole.uniqueAbsIn_iff_countP.mp huniq_s a ha
  have hnoLoan_l : Ω₂_l.FreshLoan ℓ :=
    State.FreshLoan.of_lookup_false_update hlook_2_s hd₂
      (by simp [Val.containsLoan, hne_a, hvs_no]) huniq_2 hnoLoan
  obtain ⟨Ω₃_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l (.borrowMut ℓ v_r)
  have hloan_3l : Ω₃_l.lookup h_loan = some (.loanShr ℓ v_r) := by
    rw [State.lookup_of_update_disjoint hdisj_bor_loan hupd₁_l, hloan_l]
  obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_3l (.loanMut ℓ τ)
  obtain ⟨Ω₃_mid, he₁, he₂⟩ := State.update_comm_of_disjoint hdisj_s_bor hupd_s hupd₁_l
  rw [hupd₁] at he₁; injection he₁ with e3; subst e3
  obtain ⟨Ω'_mid, hf₁, hf₂⟩ := State.update_comm_of_disjoint hdisj_s_loan he₂ hupd₂_l
  rw [hupd₂] at hf₁; injection hf₁ with e4; subst e4
  have hlook'_s : Ω'_l.lookup h_s = some (.loanShr ℓ_a v_s) := by
    rw [State.lookup_of_update_disjoint hdisj_s_loan.symm hupd₂_l,
        State.lookup_of_update_disjoint hdisj_s_bor.symm hupd₁_l, hlook_s]
  exact ⟨Ω'_l, Ω₃_l, h_loan, h_borrow, τ, v_r,
    hloanNotAbs, hborNotAbs, hdisj_s_bor, hdisj_s_loan, hdisj_bor_loan,
    hloan_l, hbor_l, hupd₁_l, hupd₂_l,
    ⟨Ω₁_l, Ω₂_l, Ω₃_l, h_loan, h_borrow, τ, v_r,
      hloan_l, hbor_l, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
      hclear₁_l, hclear₂_l, hnoLoan_l, hupd₁_l, hupd₂_l, hsize⟩,
    hlook'_s, hf₂, (huniq_s.of_update hupd₁_l).of_update hupd₂_l⟩

private theorem IsZeroOf.of_update_hole_zero {cnt : Val → Nat} (hadd : ValHoleAdditive cnt)
    {Ω Ω' : State} {h : Hole} {u w : Val}
    (hz : IsZeroOf cnt Ω) (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    (huniq : h.UniqueAbsIn Ω) (hw : cnt w = 0) :
    IsZeroOf cnt Ω' := by
  obtain ⟨hfalse, htrue⟩ := state_update_hole_balance hadd hlook hupd huniq
  cases hin : h.insideAbs with
  | false =>
    obtain ⟨id, v₀, v₀', hv₀, rfl, _, heq⟩ := hfalse hin
    have := hz.1 id v₀ hv₀
    refine ⟨fun id' z hg => ?_, hz.2⟩
    by_cases he : id' = id
    · subst he; rw [State.set_self] at hg; injection hg with hz'; subst hz'; omega
    · rw [State.set_ne _ _ he] at hg; exact hz.1 id' z hg
  | true =>
    obtain ⟨henv, _, heq⟩ := htrue hin
    have := hz.2
    exact ⟨fun id' z hg => hz.1 id' z (by simpa [State.get?, henv] using hg), by omega⟩

private theorem activateReserved_preserves_freshSym {ℓ : Loan} {Ω Ω' : State}
    (hs : IsActivateReservedStepOn ℓ Ω Ω') {σ : SymId} (hf : Ω.FreshSym σ) : Ω'.FreshSym σ := by
  obtain ⟨_, _, Ω₃, h_loan, _, _, v_r, hloan, _, _, _, _, _, _, _, _, hupd₁, hupd₂, _⟩ := hs
  have hvr_no : v_r.containsSym σ = Bool.false :=
    hf.containsSym_false_of_lookup (h := .step h_loan .loanShr) (by simp [State.lookup, hloan])
  exact State.FreshSym.of_update (State.FreshSym.of_update hf hupd₁ hvr_no) hupd₂ rfl

private theorem activateReserved_preserves_freshLoan {ℓ ℓ' : Loan} {Ω Ω' : State}
    (hs : IsActivateReservedStepOn ℓ Ω Ω') (hne : ℓ' ≠ ℓ) (hf : Ω.FreshLoan ℓ') : Ω'.FreshLoan ℓ' := by
  obtain ⟨_, _, Ω₃, h_loan, _, _, v_r, hloan, _, _, _, _, _, _, _, _, hupd₁, hupd₂, _⟩ := hs
  have hvr_no : v_r.containsLoan ℓ' = Bool.false := by
    have hc := hf.containsLoan_false_of_lookup hloan
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc; exact hc.2
  have hf₃ := State.FreshLoan.of_update hf hupd₁ (by simp [Val.containsLoan, hne, hvr_no])
  exact State.FreshLoan.of_update hf₃ hupd₂ (by simp [Val.containsLoan, hne])

private theorem activateReserved_comm_splitSharedLoan
    {Ω_l Ω₁ Ω_r Ω'_r : State} {h_s : Hole} {ℓ₀ ℓ₁ : Loan} {v_s : Val}
    (hinShr : h_s.insideSharedValue = Bool.true)
    (hlook_s : Ω_l.lookup h_s = some (.loanShr ℓ₀ v_s))
    (hfresh₁ : Ω_l.FreshLoan ℓ₁)
    (hupd_s : Ω_l.update h_s (.loanShr ℓ₀ (.loanShr ℓ₁ v_s)) = some Ω₁)
    (hnoInner : v_s.containsLoanShr ℓ₀ = Bool.false ∧ v_s.containsLoanMut ℓ₀ = Bool.false ∧
      v_s.containsBorrowMut ℓ₀ = Bool.false)
    (hnoOuter : ∀ Ω_c, Ω_l.update h_s (.lit .unit) = some Ω_c →
      ¬ Ω_c.containsLoanShr ℓ₀ ∧ ¬ Ω_c.containsLoanMut ℓ₀ ∧ ¬ Ω_c.containsBorrowMut ℓ₀)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω_r)
    (huniq_s : h_s.UniqueAbsIn Ω_l)
    (hstep : IsActivateReservedStep Ω_r Ω'_r) :
    ∃ Ω'_l, IsActivateReservedStep Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hex_r : (∃ w₀, Ω_r.lookup h_s = some (.loanShr ℓ₀ w₀)) ∧
      (∃ w₁, Ω_r.lookup (.step h_s .loanShr) = some (.loanShr ℓ₁ w₁)) := by
    have hbase : (∃ w₀, Ω₁.lookup h_s = some (.loanShr ℓ₀ w₀)) ∧
        (∃ w₁, Ω₁.lookup (.step h_s .loanShr) = some (.loanShr ℓ₁ w₁)) := by
      have hs1 := State.lookup_of_update hupd_s
      exact ⟨⟨_, hs1⟩, ⟨v_s, by simp [State.lookup, hs1]⟩⟩
    clear hstep
    induction hrew with
    | refl => exact hbase
    | step _ hlook_b hupd_b _ ih =>
      obtain ⟨⟨w₀, hw₀⟩, ⟨w₁, hw₁⟩⟩ := ih
      have hno_bs : ∀ (ℓ' : Loan) vh w, (Val.borrowShr ℓ₀).lookup vh ≠ some (.loanShr ℓ' w) := by
        intro ℓ' vh w h
        obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ₀) h; cases heq
      exact ⟨State.exists_loanShr_after_update hw₀ hlook_b hupd_b (hno_bs ℓ₀),
             State.exists_loanShr_after_update hw₁ hlook_b hupd_b (hno_bs ℓ₁)⟩
  obtain ⟨⟨w₀_r, hw₀_r⟩, ⟨w₁_r, hw₁_r⟩⟩ := hex_r
  obtain ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_borrow, ℓ, τ, v_r,
    hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
    hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize⟩ := hstep
  have hstepOn : IsActivateReservedStepOn ℓ Ω_r Ω'_r :=
    ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_borrow, τ, v_r,
      hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
      hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize⟩
  have hno_br : ∀ (ℓ' : Loan) vh w, (Val.borrowRes ℓ).lookup vh ≠ some (.loanShr ℓ' w) := by
    intro ℓ' vh w h
    obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowRes ℓ) h; cases heq
  obtain ⟨w₀_1, hw₀_1⟩ := State.exists_loanShr_after_update hw₀_r hbor hclear₁ (hno_br ℓ₀)
  obtain ⟨w₁_1, hw₁_1⟩ := State.exists_loanShr_after_update hw₁_r hbor hclear₁ (hno_br ℓ₁)
  have hdisj_loan_hs : h_loan.Disjoint h_s := by
    refine ⟨?_, ?_⟩
    · intro hp
      obtain ⟨vh, heq⟩ := Hole.isPrefixOf_iff_append.mp hp
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp [Hole.append] at heq; subst heq; rw [hnotInShr] at hinShr; cases hinShr
      · rw [heq, State.lookup_append hloan, Val.lookup_prepend] at hw₀_r
        cases δ <;> simp [Val.lookup] at hw₀_r
        have hc := Val.canEndMutBor_of_lookup hvalid hw₀_r; simp [Val.canEndMutBor] at hc
    · intro hp
      obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      rw [Hole.insideSharedValue_append, hinShr, Bool.or_true] at hnotInShr; cases hnotInShr
  have hdisj_loan_step : h_loan.Disjoint (.step h_s .loanShr) := by
    refine ⟨?_, ?_⟩
    · intro hp
      obtain ⟨vh, heq⟩ := Hole.isPrefixOf_iff_append.mp hp
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp only [Hole.append] at heq; rw [← heq, Hole.insideSharedValue, ValStep.isShared] at hnotInShr; simp at hnotInShr
      · rw [heq, State.lookup_append hloan, Val.lookup_prepend] at hw₁_r
        cases δ <;> simp [Val.lookup] at hw₁_r
        have hc := Val.canEndMutBor_of_lookup hvalid hw₁_r; simp [Val.canEndMutBor] at hc
    · intro hp
      obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      rw [Hole.insideSharedValue_append, Hole.insideSharedValue, ValStep.isShared] at hnotInShr; simp at hnotInShr
  have hw₀_2 : Ω₂_r.lookup h_s = some (.loanShr ℓ₀ w₀_1) := by
    rw [State.lookup_of_update_disjoint hdisj_loan_hs hclear₂, hw₀_1]
  have hw₁_2 : Ω₂_r.lookup (.step h_s .loanShr) = some (.loanShr ℓ₁ w₁_1) := by
    rw [State.lookup_of_update_disjoint hdisj_loan_step hclear₂, hw₁_1]
  have hne₀ : ℓ ≠ ℓ₀ := fun he => by
    subst he; have hc := hnoLoan.containsLoan_false_of_lookup hw₀_2; simp [Val.containsLoan] at hc
  have hne₁ : ℓ ≠ ℓ₁ := fun he => by
    subst he; have hc := hnoLoan.containsLoan_false_of_lookup hw₁_2; simp [Val.containsLoan] at hc
  obtain ⟨Ω'₁, hstep₁, hrew'⟩ := activateReserved_comm_rewriteBorrowShr hrew hne₀ hne₁ hstepOn
  have hlook_wrap : Ω_l.lookup (.step h_s .loanShr) = some v_s := by simp [State.lookup, hlook_s]
  have hupd_wrap : Ω_l.update (.step h_s .loanShr) (.loanShr ℓ₁ v_s) = some Ω₁ := by
    simp [State.update, hlook_s, hupd_s]
  obtain ⟨Ω'_l, Ω₃_l, v'_s, h'_loan, h'_bor, τ', v'_r,
    hstep_l_copy, h'_loanNotAbs, h'_borNotAbs, hdisj_bor_loan_l, h'_valid, h'_notInShr,
    h'_loan_look, h'_bor_look, h'_upd₁, h'_upd₂,
    hlook'_wrap, hupd'_wrap, huniq'_wrap, hv'_cases⟩ :=
    activateReserved_comm_wrapLoanShr hlook_wrap hupd_wrap huniq_s hne₁ hstep₁
  have hdisj_l_hs : h'_loan.Disjoint h_s := by
    refine ⟨?_, ?_⟩
    · intro hp
      obtain ⟨vh, heq⟩ := Hole.isPrefixOf_iff_append.mp hp
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp [Hole.append] at heq; subst heq; rw [h'_notInShr] at hinShr; cases hinShr
      · rw [heq, State.lookup_append h'_loan_look, Val.lookup_prepend] at hlook_s
        cases δ <;> simp [Val.lookup] at hlook_s
        have hc := Val.canEndMutBor_of_lookup h'_valid hlook_s; simp [Val.canEndMutBor] at hc
    · intro hp
      obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      rw [Hole.insideSharedValue_append, hinShr, Bool.or_true] at h'_notInShr; cases h'_notInShr
  obtain ⟨w_3l, hw_3l⟩ := State.exists_loanShr_after_update hlook_s h'_bor_look h'_upd₁ (hno_br ℓ₀)
  have hw_final : Ω'_l.lookup h_s = some (.loanShr ℓ₀ w_3l) := by
    rw [State.lookup_of_update_disjoint hdisj_l_hs h'_upd₂, hw_3l]
  have hw_3l_eq : w_3l = v'_s := by
    simp only [State.lookup, hw_final, Option.some.injEq] at hlook'_wrap; exact hlook'_wrap
  cases hw_3l_eq
  have hupd'_s : Ω'_l.update h_s (.loanShr ℓ₀ (.loanShr ℓ₁ v'_s)) = some Ω'₁ := by
    simpa [State.update, hw_final] using hupd'_wrap
  have hfresh₁' : Ω'_l.FreshLoan ℓ₁ :=
    activateReserved_preserves_freshLoan hstep_l_copy hne₁.symm hfresh₁
  obtain ⟨Ω_c0, hupd_c0, _⟩ := State.update_lookup_self hlook_s (.lit .unit)
  obtain ⟨hc0_ls, hc0_lm, hc0_bm⟩ := hnoOuter Ω_c0 hupd_c0
  have hv'_r_in_c0 : Ω_c0.lookup h'_loan = some (.loanShr ℓ v'_r) := by
    rw [State.lookup_of_update_disjoint hdisj_l_hs.symm hupd_c0, h'_loan_look]
  have hv'_r_no0 : v'_r.containsLoanShr ℓ₀ = Bool.false ∧ v'_r.containsLoanMut ℓ₀ = Bool.false ∧
      v'_r.containsBorrowMut ℓ₀ = Bool.false := by
    have hstep_c0 : Ω_c0.lookup (.step h'_loan .loanShr) = some v'_r := by simp [State.lookup, hv'_r_in_c0]
    have hls_z := isZeroOf_countLoanShr_iff.mpr hc0_ls
    have hlm_z := isZeroOf_countLoanMut_iff.mpr hc0_lm
    have hbm_z := isZeroOf_countBorrowMut_iff.mpr hc0_bm
    have huniq_l_c0 : (Hole.step h'_loan .loanShr).UniqueAbsIn Ω_c0 :=
      Hole.uniqueAbsIn_of_insideAbs_false h'_loanNotAbs
    refine ⟨?_, ?_, ?_⟩
    · cases hc : v'_r.containsLoanShr ℓ₀ with
      | false => rfl
      | true => exact False.elim (IsZeroOf.not_of_lookup_pos (valHoleAdditive_countLoanShr ℓ₀)
          hstep_c0 huniq_l_c0 (Val.containsLoanShr_iff_countLoanShr_pos.mp hc) hls_z)
    · cases hc : v'_r.containsLoanMut ℓ₀ with
      | false => rfl
      | true => exact False.elim (IsZeroOf.not_of_lookup_pos (valStepAdditive_countLoanMut ℓ₀).toHoleAdditive
          hstep_c0 huniq_l_c0 (Val.containsLoanMut_iff_countLoanMut_pos.mp hc) hlm_z)
    · cases hc : v'_r.containsBorrowMut ℓ₀ with
      | false => rfl
      | true => exact False.elim (IsZeroOf.not_of_lookup_pos (valStepAdditive_countBorrowMut ℓ₀).toHoleAdditive
          hstep_c0 huniq_l_c0 (Val.containsBorrowMut_iff_countBorrowMut_pos.mp hc) hbm_z)
  have hneq0_beq : (ℓ₀ == ℓ) = Bool.false := beq_false_of_ne hne₀.symm
  rcases hv'_cases with ⟨hdisj_wb, rfl⟩ | ⟨vh_b, rfl, hvs_look, hvs_upd, hupd_w_bm⟩
  · have hdisj_hs_bor : h_s.Disjoint h'_bor := by
      refine ⟨?_, ?_⟩
      · intro hp
        obtain ⟨vh, heq⟩ := Hole.isPrefixOf_iff_append.mp hp
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at heq; subst heq; rw [hlook_s] at h'_bor_look; cases h'_bor_look
        · have hb := h'_bor_look
          rw [heq, State.lookup_append hlook_s, Val.lookup_prepend] at hb
          cases δ <;> simp [Val.lookup] at hb
          rw [Hole.append_prepend] at heq
          exact hdisj_wb.1 ( heq ▸ Hole.isPrefixOf_append (.step h_s .loanShr) vh' )
      · intro hp
        exact hdisj_wb.2 (by
          obtain ⟨vh, heq⟩ := Hole.isPrefixOf_iff_append.mp hp
          rw [heq]; exact Hole.isPrefixOf_append h'_bor (vh.step .loanShr))
    have hnoOuter' : ∀ Ω'_c, Ω'_l.update h_s (.lit .unit) = some Ω'_c →
        ¬ Ω'_c.containsLoanShr ℓ₀ ∧ ¬ Ω'_c.containsLoanMut ℓ₀ ∧ ¬ Ω'_c.containsBorrowMut ℓ₀ := by
      intro Ω'_c hupd_c'
      obtain ⟨Ω_c3, hc3_1, hc3_2⟩ := State.update_comm_of_disjoint hdisj_hs_bor hupd_c0 h'_upd₁
      obtain ⟨Ω_ce, hce_1, hce_2⟩ := State.update_comm_of_disjoint hdisj_l_hs.symm hc3_2 h'_upd₂
      rw [hupd_c'] at hce_2; injection hce_2 with e; subst e
      have hbor_c0 : Ω_c0.lookup h'_bor = some (.borrowRes ℓ) := by
        rw [State.lookup_of_update_disjoint hdisj_hs_bor hupd_c0, h'_bor_look]
      have huniq_l0 := Hole.uniqueAbsIn_of_insideAbs_false (Ω := Ω_c0) h'_loanNotAbs
      have huniq_b0 := Hole.uniqueAbsIn_of_insideAbs_false (Ω := Ω_c0) h'_borNotAbs
      have hls_iff := IsZeroOf.iff_of_relocate_disjoint (valHoleAdditive_countLoanShr ℓ₀)
        hdisj_bor_loan_l hv'_r_in_c0 hbor_c0 hc3_1 hce_1 huniq_l0 huniq_b0
        rfl rfl (by simp [Val.countLoanShr, hneq0_beq])
      have hlm_iff := IsZeroOf.iff_of_relocate_disjoint (valStepAdditive_countLoanMut ℓ₀).toHoleAdditive
        hdisj_bor_loan_l hv'_r_in_c0 hbor_c0 hc3_1 hce_1 huniq_l0 huniq_b0
        (by simp [Val.countLoanMut, hneq0_beq]) rfl (by simp [Val.countLoanMut])
      have hbm_iff := IsZeroOf.iff_of_relocate_disjoint (valStepAdditive_countBorrowMut ℓ₀).toHoleAdditive
        hdisj_bor_loan_l hv'_r_in_c0 hbor_c0 hc3_1 hce_1 huniq_l0 huniq_b0
        rfl rfl (by simp [Val.countBorrowMut, hneq0_beq])
      exact ⟨isZeroOf_countLoanShr_iff.mp (hls_iff.mpr (isZeroOf_countLoanShr_iff.mpr hc0_ls)),
             isZeroOf_countLoanMut_iff.mp (hlm_iff.mpr (isZeroOf_countLoanMut_iff.mpr hc0_lm)),
             isZeroOf_countBorrowMut_iff.mp (hbm_iff.mpr (isZeroOf_countBorrowMut_iff.mpr hc0_bm))⟩
    exact ⟨Ω'_l, hstep_l_copy.toStep,
      StateRel.splitSharedLoan hinShr hw_final hfresh₁' hupd'_s hnoInner hnoOuter' hrew' huniq'_wrap⟩
  · have hnoInner' : v'_s.containsLoanShr ℓ₀ = Bool.false ∧ v'_s.containsLoanMut ℓ₀ = Bool.false ∧
        v'_s.containsBorrowMut ℓ₀ = Bool.false := by
      let Ω_vs : State := State.empty.set (.unnamed 0) v_s
      let Ω_vs' : State := State.empty.set (.unnamed 0) v'_s
      have hl_vs : Ω_vs.lookup ((Hole.id (.unnamed 0)).append vh_b) = some (.borrowRes ℓ) := by
        rw [State.lookup_append (h := .id (.unnamed 0)) (State.set_self _ _ _)]; exact hvs_look
      have hu_vs : Ω_vs.update ((Hole.id (.unnamed 0)).append vh_b) (.borrowMut ℓ v'_r) = some Ω_vs' := by
        rw [State.update_append (h := .id (.unnamed 0)) (State.set_self _ _ _) vh_b hvs_upd]; rfl
      have huniq_vs : ((Hole.id (.unnamed 0)).append vh_b).UniqueAbsIn Ω_vs :=
        Hole.uniqueAbsIn_of_insideAbs_false (by rw [Hole.insideAbs_append]; rfl)
      have hmk_z : ∀ (cnt : Val → Nat), cnt v_s = 0 → IsZeroOf cnt Ω_vs := fun cnt hz =>
        ⟨fun id z hg => by
          by_cases h : id = .unnamed 0
          · subst h; rw [State.set_self] at hg; cases hg; exact hz
          · rw [State.set_ne _ _ h] at hg; simp at hg, rfl⟩
      have hls_vs : v_s.countLoanShr ℓ₀ = 0 := by
        cases hc : v_s.countLoanShr ℓ₀ with
        | zero => rfl
        | succ _ => rw [Val.containsLoanShr_iff_countLoanShr_pos.mpr (by rw [hc]; omega)] at hnoInner; cases hnoInner.1
      have hlm_vs : v_s.countLoanMut ℓ₀ = 0 := by
        cases hc : v_s.countLoanMut ℓ₀ with
        | zero => rfl
        | succ _ => rw [Val.containsLoanMut_iff_countLoanMut_pos.mpr (by rw [hc]; omega)] at hnoInner; cases hnoInner.2.1
      have hbm_vs : v_s.countBorrowMut ℓ₀ = 0 :=
        Val.countBorrowMut_eq_zero_of_containsBorrowMut_false hnoInner.2.2
      have hls_vr : v'_r.countLoanShr ℓ₀ = 0 := by
        cases hc : v'_r.countLoanShr ℓ₀ with
        | zero => rfl
        | succ _ => rw [Val.containsLoanShr_iff_countLoanShr_pos.mpr (by rw [hc]; omega)] at hv'_r_no0; cases hv'_r_no0.1
      have hlm_vr : v'_r.countLoanMut ℓ₀ = 0 := by
        cases hc : v'_r.countLoanMut ℓ₀ with
        | zero => rfl
        | succ _ => rw [Val.containsLoanMut_iff_countLoanMut_pos.mpr (by rw [hc]; omega)] at hv'_r_no0; cases hv'_r_no0.2.1
      have hbm_vr : v'_r.countBorrowMut ℓ₀ = 0 :=
        Val.countBorrowMut_eq_zero_of_containsBorrowMut_false hv'_r_no0.2.2
      have hz1 := (hmk_z _ hls_vs).of_update_hole_zero (valHoleAdditive_countLoanShr ℓ₀)
        hl_vs hu_vs huniq_vs (by simp [Val.countLoanShr, hls_vr])
      have hz2 := (hmk_z _ hlm_vs).of_update_hole_zero (valStepAdditive_countLoanMut ℓ₀).toHoleAdditive
        hl_vs hu_vs huniq_vs (by simp [Val.countLoanMut, hlm_vr])
      have hz3 := (hmk_z _ hbm_vs).of_update_hole_zero (valStepAdditive_countBorrowMut ℓ₀).toHoleAdditive
        hl_vs hu_vs huniq_vs (by simp [Val.countBorrowMut, hneq0_beq, hbm_vr])
      have hget' : Ω_vs' (.unnamed 0) = some v'_s := State.set_self _ _ _
      refine ⟨?_, ?_, ?_⟩
      · cases hc : v'_s.containsLoanShr ℓ₀ with
        | false => rfl
        | true => have := hz1.1 _ _ hget'; have := Val.containsLoanShr_iff_countLoanShr_pos.mp hc; omega
      · cases hc : v'_s.containsLoanMut ℓ₀ with
        | false => rfl
        | true => have := hz2.1 _ _ hget'; have := Val.containsLoanMut_iff_countLoanMut_pos.mp hc; omega
      · cases hc : v'_s.containsBorrowMut ℓ₀ with
        | false => rfl
        | true => have := hz3.1 _ _ hget'; have := Val.containsBorrowMut_iff_countBorrowMut_pos.mp hc; omega
    have hnoOuter' : ∀ Ω'_c, Ω'_l.update h_s (.lit .unit) = some Ω'_c →
        ¬ Ω'_c.containsLoanShr ℓ₀ ∧ ¬ Ω'_c.containsLoanMut ℓ₀ ∧ ¬ Ω'_c.containsBorrowMut ℓ₀ := by
      intro Ω'_c hupd_c'
      have hupd_hs_3l : Ω_l.update h_s (.loanShr ℓ₀ v'_s) = some Ω₃_l := by
        simpa [State.update, hlook_s] using hupd_w_bm
      have h3l_c0 : Ω₃_l.update h_s (.lit .unit) = some Ω_c0 :=
        (State.update_idem hupd_hs_3l _).trans hupd_c0
      obtain ⟨Ω_ce, hce_1, hce_2⟩ := State.update_comm_of_disjoint hdisj_l_hs.symm h3l_c0 h'_upd₂
      rw [hupd_c'] at hce_2; injection hce_2 with e; subst e
      have huniq_l0 := Hole.uniqueAbsIn_of_insideAbs_false (Ω := Ω_c0) h'_loanNotAbs
      have hz1 := (isZeroOf_countLoanShr_iff.mpr hc0_ls).of_update_hole_zero
        (valHoleAdditive_countLoanShr ℓ₀) hv'_r_in_c0 hce_1 huniq_l0 rfl
      have hz2 := (isZeroOf_countLoanMut_iff.mpr hc0_lm).of_update_hole_zero
        (valStepAdditive_countLoanMut ℓ₀).toHoleAdditive hv'_r_in_c0 hce_1 huniq_l0
        (by simp [Val.countLoanMut, hneq0_beq])
      have hz3 := (isZeroOf_countBorrowMut_iff.mpr hc0_bm).of_update_hole_zero
        (valStepAdditive_countBorrowMut ℓ₀).toHoleAdditive hv'_r_in_c0 hce_1 huniq_l0 rfl
      exact ⟨isZeroOf_countLoanShr_iff.mp hz1, isZeroOf_countLoanMut_iff.mp hz2,
             isZeroOf_countBorrowMut_iff.mp hz3⟩
    exact ⟨Ω'_l, hstep_l_copy.toStep,
      StateRel.splitSharedLoan hinShr hw_final hfresh₁' hupd'_s hnoInner' hnoOuter' hrew' huniq'_wrap⟩

private theorem activateReserved_pullback_pushAbs {Ω Ω'_r : State} {A : RegionAbs}
    (hstep : IsActivateReservedStep (Ω.pushAbs A) Ω'_r) :
    ∃ ℓ Ω', IsActivateReservedStepOn ℓ Ω Ω' ∧ Ω'_r = Ω'.pushAbs A ∧ A.containsLoan ℓ = Bool.false := by
  obtain ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_borrow, ℓ, τ, v_r,
    hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
    hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize⟩ := hstep
  have hloan_0 : Ω.lookup h_loan = some (.loanShr ℓ v_r) := by
    rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω.pushAbs A) (Ω₂ := Ω) rfl hloanNotAbs, hloan]
  have hbor_0 : Ω.lookup h_borrow = some (.borrowRes ℓ) := by
    rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω.pushAbs A) (Ω₂ := Ω) rfl hborNotAbs, hbor]
  obtain ⟨hclear₁_0, habs_c1⟩ :=
    State.update_of_env_eq_not_insideAbs (Ω₁ := Ω.pushAbs A) (Ω₂ := Ω) rfl hborNotAbs hclear₁
  obtain ⟨hclear₂_0, habs_c2⟩ :=
    State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₁_r) (Ω₂ := { Ω₁_r with abs := Ω.abs }) rfl hloanNotAbs hclear₂
  obtain ⟨hupd₁_0, habs_u1⟩ :=
    State.update_of_env_eq_not_insideAbs (Ω₁ := Ω.pushAbs A) (Ω₂ := Ω) rfl hborNotAbs hupd₁
  obtain ⟨hupd₂_0, habs_u2⟩ :=
    State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₃_r) (Ω₂ := { Ω₃_r with abs := Ω.abs }) rfl hloanNotAbs hupd₂
  have habs₂ : Ω₂_r.abs = Ω.abs ++ [A] := habs_c2.trans habs_c1
  have hnoLoan_0 : ({ Ω₂_r with abs := Ω.abs } : State).FreshLoan ℓ := by
    rintro (⟨id, z, hg, hc⟩ | ⟨B, hB, hc⟩)
    · exact hnoLoan (Or.inl ⟨id, z, hg, hc⟩)
    · exact hnoLoan (Or.inr ⟨B, habs₂ ▸ List.mem_append_left _ hB, hc⟩)
  have hA_no : A.containsLoan ℓ = Bool.false := by
    cases hc : A.containsLoan ℓ with
    | false => rfl
    | true => exact False.elim (hnoLoan (Or.inr ⟨A, habs₂ ▸ List.mem_append_right _ (List.mem_singleton.mpr rfl), hc⟩))
  have hΩ'_eq : Ω'_r = ({ Ω'_r with abs := Ω.abs } : State).pushAbs A := by
    apply State.ext
    · intro _; rfl
    · simp only [State.pushAbs]; exact habs_u2.trans habs_u1
  exact ⟨ℓ, { Ω'_r with abs := Ω.abs },
    ⟨{ Ω₁_r with abs := Ω.abs }, { Ω₂_r with abs := Ω.abs }, { Ω₃_r with abs := Ω.abs },
      h_loan, h_borrow, τ, v_r,
      hloan_0, hbor_0, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
      hclear₁_0, hclear₂_0, hnoLoan_0, hupd₁_0, hupd₂_0, hsize⟩,
    hΩ'_eq, hA_no⟩

private theorem activateReserved_preserve_noLoanShrMut_disjoint
    {Ω_l Ω₃_l Ω'_l : State} {h_s h_loan h_bor : Hole} {u_s v_r : Val} {ℓ ℓ' : Loan} {τ : Ty}
    (hdisj_sb : h_s.Disjoint h_bor) (hdisj_sl : h_s.Disjoint h_loan) (hdisj_bl : h_bor.Disjoint h_loan)
    (hloanNotAbs : h_loan.insideAbs = Bool.false) (hborNotAbs : h_bor.insideAbs = Bool.false)
    (hlook_s : Ω_l.lookup h_s = some u_s)
    (hloan_l : Ω_l.lookup h_loan = some (.loanShr ℓ v_r))
    (hbor_l : Ω_l.lookup h_bor = some (.borrowRes ℓ))
    (hupd₁_l : Ω_l.update h_bor (.borrowMut ℓ v_r) = some Ω₃_l)
    (hupd₂_l : Ω₃_l.update h_loan (.loanMut ℓ τ) = some Ω'_l)
    (hne : ℓ' ≠ ℓ)
    (hno : ∀ Ω_c, Ω_l.update h_s (.lit .unit) = some Ω_c →
      ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ') :
    ∀ Ω'_c, Ω'_l.update h_s (.lit .unit) = some Ω'_c →
      ¬ Ω'_c.containsLoanShr ℓ' ∧ ¬ Ω'_c.containsLoanMut ℓ' ∧ ¬ Ω'_c.containsBorrowMut ℓ' := by
  intro Ω'_c hupd_c'
  obtain ⟨Ω_c0, hupd_c0, _⟩ := State.update_lookup_self hlook_s (.lit .unit)
  obtain ⟨hc0_ls, hc0_lm, hc0_bm⟩ := hno Ω_c0 hupd_c0
  obtain ⟨Ω_c3, hc3_1, hc3_2⟩ := State.update_comm_of_disjoint hdisj_sb hupd_c0 hupd₁_l
  obtain ⟨Ω_ce, hce_1, hce_2⟩ := State.update_comm_of_disjoint hdisj_sl hc3_2 hupd₂_l
  rw [hupd_c'] at hce_2; injection hce_2 with e; subst e
  have hloan_c0 : Ω_c0.lookup h_loan = some (.loanShr ℓ v_r) := by
    rw [State.lookup_of_update_disjoint hdisj_sl hupd_c0, hloan_l]
  have hbor_c0 : Ω_c0.lookup h_bor = some (.borrowRes ℓ) := by
    rw [State.lookup_of_update_disjoint hdisj_sb hupd_c0, hbor_l]
  have huniq_l0 := Hole.uniqueAbsIn_of_insideAbs_false (Ω := Ω_c0) hloanNotAbs
  have huniq_b0 := Hole.uniqueAbsIn_of_insideAbs_false (Ω := Ω_c0) hborNotAbs
  have hneq_beq : (ℓ' == ℓ) = Bool.false := beq_false_of_ne hne
  have hls_iff := IsZeroOf.iff_of_relocate_disjoint (valHoleAdditive_countLoanShr ℓ')
    hdisj_bl hloan_c0 hbor_c0 hc3_1 hce_1 huniq_l0 huniq_b0
    rfl rfl (by simp [Val.countLoanShr, hneq_beq])
  have hlm_iff := IsZeroOf.iff_of_relocate_disjoint (valStepAdditive_countLoanMut ℓ').toHoleAdditive
    hdisj_bl hloan_c0 hbor_c0 hc3_1 hce_1 huniq_l0 huniq_b0
    (by simp [Val.countLoanMut, hneq_beq]) rfl (by simp [Val.countLoanMut])
  have hbm_iff := IsZeroOf.iff_of_relocate_disjoint (valStepAdditive_countBorrowMut ℓ').toHoleAdditive
    hdisj_bl hloan_c0 hbor_c0 hc3_1 hce_1 huniq_l0 huniq_b0
    rfl rfl (by simp [Val.countBorrowMut, hneq_beq])
  exact ⟨isZeroOf_countLoanShr_iff.mp (hls_iff.mpr (isZeroOf_countLoanShr_iff.mpr hc0_ls)),
         isZeroOf_countLoanMut_iff.mp (hlm_iff.mpr (isZeroOf_countLoanMut_iff.mpr hc0_lm)),
         isZeroOf_countBorrowMut_iff.mp (hbm_iff.mpr (isZeroOf_countBorrowMut_iff.mpr hc0_bm))⟩

private theorem activateReserved_loanShr_inner_no_loan
    {Ω₁ Ω'₁ : State} {h_s : Hole} {w_s : Val} {ℓ_b ℓ : Loan}
    (hlook_s₁ : Ω₁.lookup h_s = some (.loanShr ℓ_b w_s))
    (hws_imm : w_s.canTakeImmBor = Bool.true)
    (hne_b : ℓ ≠ ℓ_b)
    (hstep : IsActivateReservedStepOn ℓ Ω₁ Ω'₁) :
    w_s.containsLoan ℓ = Bool.false := by
  obtain ⟨Ω₁_1, Ω₂_1, _, h_loan, h_bor, _, v_r,
    hloan, hbor, _, _, hvalid, hnotInShr, hclear₁, hclear₂, hnoLoan, _, _, _⟩ := hstep
  have hdisj_sb : h_s.Disjoint h_bor := by
    rcases Hole.trichotomy_of_lookup_isAtomic hbor (Val.isAtomic_borrowRes ℓ) hlook_s₁ with
      ⟨vh, rfl⟩ | hdisj
    · exfalso
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp [Hole.append] at hbor; rw [hbor] at hlook_s₁; cases hlook_s₁
      · rw [State.lookup_append hlook_s₁, Val.lookup_prepend] at hbor
        cases δ <;> simp [Val.lookup] at hbor
        have hc := Val.canTakeImmBor_of_lookup hws_imm hbor; simp [Val.canTakeImmBor] at hc
    · exact hdisj.symm
  have hdisj_sl : h_s.Disjoint h_loan := by
    refine ⟨?_, ?_⟩
    · intro hp
      obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp only [Hole.append] at hloan; rw [hloan] at hlook_s₁; cases hlook_s₁; exact hne_b rfl
      · rw [State.lookup_append hlook_s₁, Val.lookup_prepend] at hloan
        cases δ <;> simp [Val.lookup] at hloan
        rw [Hole.append_prepend, Hole.insideSharedValue_append, Hole.insideSharedValue, ValStep.isShared] at hnotInShr
        simp at hnotInShr
    · intro hp
      obtain ⟨vh, heq⟩ := Hole.isPrefixOf_iff_append.mp hp
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp only [Hole.append] at heq; subst heq; rw [hloan] at hlook_s₁; cases hlook_s₁; exact hne_b rfl
      · rw [heq, State.lookup_append hloan, Val.lookup_prepend] at hlook_s₁
        cases δ <;> simp [Val.lookup] at hlook_s₁
        have hc := Val.canEndMutBor_of_lookup hvalid hlook_s₁; simp [Val.canEndMutBor] at hc
  have hlook_2 : Ω₂_1.lookup (.step h_s .loanShr) = some w_s := by
    have hs₂ : Ω₂_1.lookup h_s = some (.loanShr ℓ_b w_s) := by
      rw [State.lookup_of_update_disjoint hdisj_sl.symm hclear₂,
          State.lookup_of_update_disjoint hdisj_sb.symm hclear₁, hlook_s₁]
    simp [State.lookup, hs₂]
  exact hnoLoan.containsLoan_false_of_lookup hlook_2

private theorem activateReserved_isZeroOf_iff {cnt : Val → Nat} (hadd : ValHoleAdditive cnt)
    {ℓ : Loan} {Ω Ω' : State}
    (hstep : IsActivateReservedStepOn ℓ Ω Ω')
    (hbr : cnt (.borrowRes ℓ) = 0)
    (hlm : ∀ τ, cnt (.loanMut ℓ τ) = 0)
    (hrel : ∀ w, cnt (.borrowMut ℓ w) = cnt (.loanShr ℓ w)) :
    IsZeroOf cnt Ω ↔ IsZeroOf cnt Ω' := by
  obtain ⟨_, _, Ω₃, h_loan, h_bor, τ, v_r,
    hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, _, _, _, _, hupd₁, hupd₂, _⟩ := hstep
  exact (IsZeroOf.iff_of_relocate_disjoint hadd
    (activateReserved_disj_bor_loan hloan hbor hvalid)
    hloan hbor hupd₁ hupd₂
    (Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs)
    (Hole.uniqueAbsIn_of_insideAbs_false hborNotAbs)
    (hlm τ) hbr (hrel v_r)).symm

private theorem activateReserved_abs_eq {ℓ : Loan} {Ω Ω' : State}
    (hstep : IsActivateReservedStepOn ℓ Ω Ω') : Ω'.abs = Ω.abs := by
  obtain ⟨_, _, Ω₃, _, _, _, _, _, _, hloanNotAbs, hborNotAbs, _, _, _, _, _, hupd₁, hupd₂, _⟩ := hstep
  obtain ⟨_, habs₁⟩ := State.update_of_env_eq_not_insideAbs (Ω₂ := Ω) rfl hborNotAbs hupd₁
  obtain ⟨_, habs₂⟩ := State.update_of_env_eq_not_insideAbs (Ω₂ := Ω₃) rfl hloanNotAbs hupd₂
  exact habs₂.trans habs₁

private theorem activateReserved_comm_reborrowSharedLoan
    {Ω_l Ω₁ Ω₂ Ω'_r : State} {h_s : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
    {absId : AbsId} {regions : List RegionVar}
    (hlook : Ω_l.lookup h_s = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_s (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_s (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_s.UniqueAbsIn Ω_l)
    (hstep : IsActivateReservedStep
      (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }) Ω'_r) :
    ∃ Ω'_l, IsActivateReservedStep Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  obtain ⟨ℓ, Ω'₂, hstep₂, rfl, hA_no⟩ := activateReserved_pullback_pushAbs hstep
  simp only [RegionAbs.containsLoan, List.any_cons, List.any_nil, Val.containsLoan,
    Bool.or_false, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hA_no
  obtain ⟨hne₁, hne₀, hvk_no⟩ := hA_no
  have hneq₀_beq : (ℓ₀ == ℓ) = Bool.false := beq_false_of_ne hne₀.symm
  have hex₁ : ∃ Ω'₁, IsActivateReservedStepOn ℓ Ω₁ Ω'₁ ∧
      RewriteBorrowShrRes ℓ₀ ℓ₁ Ω'₁ Ω'₂ ∧
      (Ω'₁ = Ω'₂ ∨ (¬ Ω'₂.containsBorrowShrRes ℓ₀ → Ω'₂.FreshLoan ℓ₀)) := by
    rcases hnoMut with rfl | hfresh_imp
    · exact ⟨Ω'₂, hstep₂, .refl Ω'₂, Or.inl rfl⟩
    · obtain ⟨Ω'₁, hstep₁, hrew'⟩ := activateReserved_comm_rewriteBorrowShrRes hrew hne₀ hne₁ hstep₂
      refine ⟨Ω'₁, hstep₁, hrew', Or.inr fun hn' => ?_⟩
      have hbs_iff := activateReserved_isZeroOf_iff (valHoleAdditive_countBorrowShrRes ℓ₀) hstep₂
        (by simp [Val.countBorrowShrRes, hneq₀_beq]) (fun _ => rfl) (fun _ => rfl)
      have hn : ¬ Ω₂.containsBorrowShrRes ℓ₀ :=
        isZeroOf_countBorrowShrRes_iff.mp (hbs_iff.mpr (isZeroOf_countBorrowShrRes_iff.mpr hn'))
      exact activateReserved_preserves_freshLoan hstep₂ hne₀.symm (hfresh_imp hn)
  obtain ⟨Ω'₁, hstep₁, hrew', hnoMut'⟩ := hex₁
  have hnoLoanShr' : ¬ Ω'₁.containsLoanShr ℓ₀ := by
    have hls_iff := activateReserved_isZeroOf_iff (valHoleAdditive_countLoanShr ℓ₀) hstep₁
      rfl (fun _ => rfl) (fun _ => by simp [Val.countLoanShr, hneq₀_beq])
    exact isZeroOf_countLoanShr_iff.mp (hls_iff.mp (isZeroOf_countLoanShr_iff.mpr hnoLoanShr))
  have hvf_imm := (SharedReborrowVal.canTakeImmBor_all hpart).2
  have hvf_no : v_fresh.containsLoan ℓ = Bool.false :=
    activateReserved_loanShr_inner_no_loan (State.lookup_of_update hupd) hvf_imm hne₁ hstep₁
  have hv_no : v.containsLoan ℓ = Bool.false := by
    rw [SharedReborrowVal.containsLoan_eq hpart, hvk_no, hvf_no]; rfl
  obtain ⟨Ω'_l, Ω₃_l, h_loan, h_bor, τ, v_r,
    hloanNotAbs, hborNotAbs, hdisj_sb, hdisj_sl, hdisj_bl,
    hloan_l, hbor_l, hupd₁_l, hupd₂_l, hstep_l, hlook'_s, hupd'_s, huniq'⟩ :=
    activateReserved_comm_disjoint_loanShr hlook hupd huniq hvf_imm hne₀ hne₁ hv_no hstep₁
  have hpart' : SharedReborrowVal Ω'_l v v_keep v_fresh :=
    hpart.mono_freshSym (fun _ hf => activateReserved_preserves_freshSym hstep_l hf)
  have hfreshLoan' : Ω'_l.FreshLoan ℓ₁ :=
    activateReserved_preserves_freshLoan hstep_l hne₁.symm hfreshLoan
  have hfreshAbs' : Ω'_l.FreshAbsId absId := by
    rintro ⟨B, hB, hid⟩
    rw [activateReserved_abs_eq hstep_l] at hB
    exact hfreshAbs ⟨B, hB, hid⟩
  have huniqInner' : ∀ Ω'_c, Ω'_l.update h_s (.lit .unit) = some Ω'_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω'_c.containsLoanShr ℓ' ∧ ¬ Ω'_c.containsLoanMut ℓ' ∧ ¬ Ω'_c.containsBorrowMut ℓ' := by
    intro Ω'_c hupd_c' ℓ' hmem
    have hne' : ℓ' ≠ ℓ := fun heq => by
      subst heq
      have hcon := Val.containsLoan_of_containsLoanShr (Val.mem_allLoansShr_iff.mp hmem)
      rw [hv_no] at hcon; cases hcon
    exact activateReserved_preserve_noLoanShrMut_disjoint
      hdisj_sb hdisj_sl hdisj_bl hloanNotAbs hborNotAbs hlook hloan_l hbor_l hupd₁_l hupd₂_l hne'
      (fun Ω_c hc => huniqInner Ω_c hc ℓ' hmem) Ω'_c hupd_c'
  exact ⟨Ω'_l, hstep_l.toStep,
    StateRel.reborrowSharedLoan hlook'_s hpart' hfreshLoan' hfreshAbs' hupd'_s
      hnoLoanShr' hrew' hnoMut' hnodupInner huniqInner' huniq'⟩

private theorem activateReserved_comm_reborrowSharedBorrow
    {Ω_l Ω₁ Ω₂ Ω'_r : State} {h_s : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
    {absId : AbsId} {regions : List RegionVar}
    (hlook : Ω_l.lookup h_s = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_s (.loanShr ℓ₀ v_keep) = some Ω₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_s (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_s.UniqueAbsIn Ω_l)
    (hstep : IsActivateReservedStep
      (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀, .loanShr ℓ₁ v_fresh] }) Ω'_r) :
    ∃ Ω'_l, IsActivateReservedStep Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  obtain ⟨ℓ, Ω'₂, hstep₂, rfl, hA_no⟩ := activateReserved_pullback_pushAbs hstep
  simp only [RegionAbs.containsLoan, List.any_cons, List.any_nil, Val.containsLoan,
    Bool.or_false, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hA_no
  obtain ⟨hne₀, hne₁, hvf_no⟩ := hA_no
  obtain ⟨Ω'₁, hstep₁, hrew'⟩ := activateReserved_comm_rewriteBorrowShr hrew hne₀ hne₁ hstep₂
  have hvk_imm := (SharedReborrowVal.canTakeImmBor_all hpart).1
  have hvk_no : v_keep.containsLoan ℓ = Bool.false :=
    activateReserved_loanShr_inner_no_loan (State.lookup_of_update hupd) hvk_imm hne₀ hstep₁
  have hv_no : v.containsLoan ℓ = Bool.false := by
    rw [SharedReborrowVal.containsLoan_eq hpart, hvk_no, hvf_no]; rfl
  obtain ⟨Ω'_l, Ω₃_l, h_loan, h_bor, τ, v_r,
    hloanNotAbs, hborNotAbs, hdisj_sb, hdisj_sl, hdisj_bl,
    hloan_l, hbor_l, hupd₁_l, hupd₂_l, hstep_l, hlook'_s, hupd'_s, huniq'⟩ :=
    activateReserved_comm_disjoint_loanShr hlook hupd huniq hvk_imm hne₀ hne₀ hv_no hstep₁
  have hpart' : SharedReborrowVal Ω'_l v v_keep v_fresh :=
    hpart.mono_freshSym (fun _ hf => activateReserved_preserves_freshSym hstep_l hf)
  have hfreshLoan' : Ω'_l.FreshLoan ℓ₁ :=
    activateReserved_preserves_freshLoan hstep_l hne₁.symm hfreshLoan
  have hfreshAbs' : Ω'_l.FreshAbsId absId := by
    rintro ⟨B, hB, hid⟩
    rw [activateReserved_abs_eq hstep_l] at hB
    exact hfreshAbs ⟨B, hB, hid⟩
  have huniqInner' : ∀ Ω'_c, Ω'_l.update h_s (.lit .unit) = some Ω'_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω'_c.containsLoanShr ℓ' ∧ ¬ Ω'_c.containsLoanMut ℓ' ∧ ¬ Ω'_c.containsBorrowMut ℓ' := by
    intro Ω'_c hupd_c' ℓ' hmem
    have hne' : ℓ' ≠ ℓ := fun heq => by
      subst heq
      have hcon := Val.containsLoan_of_containsLoanShr (Val.mem_allLoansShr_iff.mp hmem)
      rw [hv_no] at hcon; cases hcon
    exact activateReserved_preserve_noLoanShrMut_disjoint
      hdisj_sb hdisj_sl hdisj_bl hloanNotAbs hborNotAbs hlook hloan_l hbor_l hupd₁_l hupd₂_l hne'
      (fun Ω_c hc => huniqInner Ω_c hc ℓ' hmem) Ω'_c hupd_c'
  exact ⟨Ω'_l, hstep_l.toStep,
    StateRel.reborrowSharedBorrow hlook'_s hpart' hfreshLoan' hfreshAbs' hupd'_s
      hrew' hnodupInner huniqInner' huniq'⟩

private theorem activateReserved_comm_moveValue
    {h_mv : Hole} {u : Unnamed} {τ_mv : Ty} {Ω_l Ω_r Ω'_r : State}
    (hm : MoveValueRel h_mv u τ_mv Ω_l Ω_r)
    (hstep : IsActivateReservedStep Ω_r Ω'_r) :
    ∃ Ω'_l, IsActivateReservedStep Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  obtain ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_bor, ℓ, τ, v_r,
    hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
    hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize⟩ := hstep
  have hdisj_bl := activateReserved_disj_bor_loan hloan hbor hvalid
  have hbot_bor : ∀ vh, (Val.borrowRes ℓ).lookup vh = some (.bot τ_mv) →
      ∃ δ vh', vh = Hole.ValHole.prepend δ vh' ∧ δ.isBorrowed = Bool.true := by
    intro vh hl; obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowRes ℓ) hl; cases hEq
  have hbot_loan : ∀ vh, (Val.loanShr ℓ v_r).lookup vh = some (.bot τ_mv) →
      ∃ δ vh', vh = Hole.ValHole.prepend δ vh' ∧ δ.isBorrowed = Bool.true := by
    intro vh hl
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · cases hl
    · rw [Val.lookup_prepend] at hl; cases δ <;> simp [Val.lookup] at hl
      exact ⟨.loanShr, vh', rfl, rfl⟩
  obtain ⟨Ω_tmp, htmp, _⟩ := State.update_lookup_self hloan v_r
  obtain ⟨_, hloan_l, _, _⟩ := hm.step_pullback hloan htmp hbot_loan rfl (Or.inr rfl)
  obtain ⟨Ω₁_l, hbor_l, hclear₁_l, hm₁⟩ := hm.step_pullback hbor hclear₁ hbot_bor rfl (Or.inl rfl)
  have hloan_1r : Ω₁_r.lookup h_loan = some (.loanShr ℓ v_r) := by
    rw [State.lookup_of_update_disjoint hdisj_bl hclear₁, hloan]
  obtain ⟨Ω₂_l, _, hclear₂_l, hm₂⟩ := hm₁.step_pullback hloan_1r hclear₂ hbot_loan rfl (Or.inr rfl)
  obtain ⟨Ω₃_l, _, hupd₁_l, hm₃⟩ := hm.step_pullback hbor hupd₁ hbot_bor rfl (Or.inl rfl)
  have hloan_3r : Ω₃_r.lookup h_loan = some (.loanShr ℓ v_r) := by
    rw [State.lookup_of_update_disjoint hdisj_bl hupd₁, hloan]
  obtain ⟨Ω'_l, _, hupd₂_l, hm'⟩ := hm₃.step_pullback hloan_3r hupd₂ hbot_loan hsize.symm (Or.inr rfl)
  exact ⟨Ω'_l,
    ⟨Ω₁_l, Ω₂_l, Ω₃_l, h_loan.replaceIdRoot (.unnamed u) h_mv, h_bor.replaceIdRoot (.unnamed u) h_mv,
      ℓ, τ, v_r, hloan_l, hbor_l,
      by rw [Hole.insideAbs_replaceIdRoot hm.2.1, hloanNotAbs],
      by rw [Hole.insideAbs_replaceIdRoot hm.2.1, hborNotAbs],
      hvalid,
      by rw [Hole.insideSharedValue_replaceIdRoot (Hole.insideSharedValue_of_insideBorrowedValue_false hm.1), hnotInShr],
      hclear₁_l, hclear₂_l, hm₂.freshLoan hnoLoan, hupd₁_l, hupd₂_l, hsize⟩,
    hm'.toStateRel⟩

private theorem activateReserved_comm_freshMutLoan
    {h_m : Hole} {ℓ_m : Loan} {τ_m : Ty} {u : Unnamed} {Ω_l Ω_r Ω'_r : State}
    (hm : FreshMutLoanRel h_m ℓ_m τ_m u Ω_l Ω_r)
    (hstep : IsActivateReservedStep Ω_r Ω'_r) :
    ∃ Ω'_l, IsActivateReservedStep Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  obtain ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_bor, ℓ, τ, v_r,
    hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
    hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize⟩ := hstep
  have hdisj_bl := activateReserved_disj_bor_loan hloan hbor hvalid
  have hne_bor_u : h_bor ≠ .id (.unnamed u) := by
    rintro rfl; obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := hm
    simp [State.lookup] at hbor
  have hne_loan_u : h_loan ≠ .id (.unnamed u) := by
    rintro rfl; obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := hm
    simp [State.lookup] at hloan
  have hlm_bor : ∀ vh, (Val.borrowRes ℓ).lookup vh = some (.loanMut ℓ_m τ_m) →
      vh ≠ .here ∧ ∃ vh', vh = Hole.ValHole.prepend .loanShr vh' := by
    intro vh hl; obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowRes ℓ) hl; cases hEq
  have hlm_loan : ∀ vh, (Val.loanShr ℓ v_r).lookup vh = some (.loanMut ℓ_m τ_m) →
      vh ≠ .here ∧ ∃ vh', vh = Hole.ValHole.prepend .loanShr vh' := by
    intro vh hl
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · cases hl
    · rw [Val.lookup_prepend] at hl; cases δ <;> simp [Val.lookup] at hl
      exact ⟨fun h => by cases vh' <;> simp [Hole.ValHole.prepend] at h, vh', rfl⟩
  obtain ⟨Ω_tmp, htmp, _⟩ := State.update_lookup_self hloan (.bot τ)
  obtain ⟨_, hloan_l, _, _⟩ := hm.step_pullback hloan htmp hne_loan_u hlm_loan hsize.symm rfl
  have hvr_no_m : v_r.containsLoan ℓ_m = Bool.false := by
    have hc := hm.2.2.1.containsLoan_false_of_lookup hloan_l
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc; exact hc.2
  obtain ⟨Ω₁_l, hbor_l, hclear₁_l, hm₁⟩ := hm.step_pullback hbor hclear₁ hne_bor_u hlm_bor rfl rfl
  have hloan_1r : Ω₁_r.lookup h_loan = some (.loanShr ℓ v_r) := by
    rw [State.lookup_of_update_disjoint hdisj_bl hclear₁, hloan]
  obtain ⟨Ω₂_l, _, hclear₂_l, hm₂⟩ := hm₁.step_pullback hloan_1r hclear₂ hne_loan_u hlm_loan rfl hvr_no_m
  have hne_m : ℓ ≠ ℓ_m := by
    obtain ⟨_, _, _, v'₂, Ω₁'₂, _, _, _, _, hΩ₂_eq⟩ := hm₂
    intro heq; subst heq
    have hc := hnoLoan.containsLoan_false_of_lookup (h := .id (.unnamed u)) (by rw [hΩ₂_eq]; exact State.set_self _ _ _)
    simp [Val.containsLoan] at hc
  obtain ⟨Ω₃_l, _, hupd₁_l, hm₃⟩ := hm.step_pullback hbor hupd₁ hne_bor_u hlm_bor rfl
    (by simp [Val.containsLoan, hne_m.symm, hvr_no_m])
  have hloan_3r : Ω₃_r.lookup h_loan = some (.loanShr ℓ v_r) := by
    rw [State.lookup_of_update_disjoint hdisj_bl hupd₁, hloan]
  obtain ⟨Ω'_l, _, hupd₂_l, hm'⟩ := hm₃.step_pullback hloan_3r hupd₂ hne_loan_u hlm_loan hsize.symm
    (by simp [Val.containsLoan, hne_m.symm])
  exact ⟨Ω'_l,
    ⟨Ω₁_l, Ω₂_l, Ω₃_l, h_loan.unwrapIdBorrowMut (.unnamed u) h_m, h_bor.unwrapIdBorrowMut (.unnamed u) h_m,
      ℓ, τ, v_r, hloan_l, hbor_l,
      by rw [Hole.insideAbs_unwrapIdBorrowMut hm.2.1, hloanNotAbs],
      by rw [Hole.insideAbs_unwrapIdBorrowMut hm.2.1, hborNotAbs],
      hvalid,
      Hole.insideSharedValue_unwrapIdBorrowMut_false hm.1 hnotInShr,
      hclear₁_l, hclear₂_l, hm₂.freshLoan hnoLoan, hupd₁_l, hupd₂_l, hsize⟩,
    hm'.toStateRel⟩

private theorem activateReserved_comm_toAbs
    {Ω_l Ω'_r : State} {u : Unnamed} {v_u : Val} {As : List RegionAbs}
    (hlook_u : Ω_l (.unnamed u) = some v_u)
    (htoAbs : ToAbs v_u As)
    (hnodup : (As.map RegionAbs.absId).Nodup)
    (hfreshAbs : ∀ A ∈ As, Ω_l.FreshAbsId A.absId)
    (hstep : IsActivateReservedStep ((Ω_l.erase (.unnamed u)).pushAbsList As) Ω'_r) :
    ∃ Ω'_l, IsActivateReservedStep Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  let Ω_e := Ω_l.erase (.unnamed u)
  obtain ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_bor, ℓ, τ, v_r,
    hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
    hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize⟩ := hstep
  have hloan_e : Ω_e.lookup h_loan = some (.loanShr ℓ v_r) := by
    rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_e.pushAbsList As) (Ω₂ := Ω_e) rfl hloanNotAbs, hloan]
  have hbor_e : Ω_e.lookup h_bor = some (.borrowRes ℓ) := by
    rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_e.pushAbsList As) (Ω₂ := Ω_e) rfl hborNotAbs, hbor]
  obtain ⟨hclear₁_e, habs_c1⟩ :=
    State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_e.pushAbsList As) (Ω₂ := Ω_e) rfl hborNotAbs hclear₁
  obtain ⟨hclear₂_e, habs_c2⟩ :=
    State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₁_r) (Ω₂ := { Ω₁_r with abs := Ω_e.abs }) rfl hloanNotAbs hclear₂
  obtain ⟨hupd₁_e, habs_u1⟩ :=
    State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_e.pushAbsList As) (Ω₂ := Ω_e) rfl hborNotAbs hupd₁
  obtain ⟨hupd₂_e, habs_u2⟩ :=
    State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₃_r) (Ω₂ := { Ω₃_r with abs := Ω_e.abs }) rfl hloanNotAbs hupd₂
  have habs₂ : Ω₂_r.abs = Ω_l.abs ++ As := habs_c2.trans habs_c1
  have hne_loan : h_loan.root ≠ .id (.unnamed u) := by
    intro hr; obtain ⟨vh, heq⟩ := Hole.exists_root_append h_loan
    rw [heq, hr, Hole.ofRoot, State.lookup_append_none (by simp [State.lookup, Ω_e])] at hloan_e
    cases hloan_e
  have hne_bor : h_bor.root ≠ .id (.unnamed u) := by
    intro hr; obtain ⟨vh, heq⟩ := Hole.exists_root_append h_bor
    rw [heq, hr, Hole.ofRoot, State.lookup_append_none (by simp [State.lookup, Ω_e])] at hbor_e
    cases hbor_e
  have hloan_l : Ω_l.lookup h_loan = some (.loanShr ℓ v_r) := by
    rwa [State.lookup_erase_ne_root Ω_l hne_loan] at hloan_e
  have hbor_l : Ω_l.lookup h_bor = some (.borrowRes ℓ) := by
    rwa [State.lookup_erase_ne_root Ω_l hne_bor] at hbor_e
  rw [State.update_erase_ne_root Ω_l .bot hne_bor, Option.map_eq_some_iff] at hclear₁_e
  obtain ⟨Ω₁_l, hclear₁_l, h1_eq⟩ := hclear₁_e; rw [← h1_eq] at hclear₂_e
  rw [State.update_erase_ne_root Ω₁_l v_r hne_loan, Option.map_eq_some_iff] at hclear₂_e
  obtain ⟨Ω₂_l, hclear₂_l, h2_eq⟩ := hclear₂_e
  rw [State.update_erase_ne_root Ω_l (.borrowMut ℓ v_r) hne_bor, Option.map_eq_some_iff] at hupd₁_e
  obtain ⟨Ω₃_l, hupd₁_l, h3_eq⟩ := hupd₁_e; rw [← h3_eq] at hupd₂_e
  rw [State.update_erase_ne_root Ω₃_l (.loanMut ℓ τ) hne_loan, Option.map_eq_some_iff] at hupd₂_e
  obtain ⟨Ω'_l, hupd₂_l, h'_eq⟩ := hupd₂_e
  have hvu_no : v_u.containsLoan ℓ = Bool.false := by
    cases hc : v_u.containsLoan ℓ with
    | false => rfl
    | true =>
      obtain ⟨A, hA, hAc⟩ := htoAbs.exists_containsLoan hc
      exact False.elim (hnoLoan (Or.inr ⟨A, habs₂ ▸ List.mem_append_right _ hA, hAc⟩))
  have hnoLoan_l : Ω₂_l.FreshLoan ℓ := by
    rintro (⟨id, z, hg, hc⟩ | ⟨B, hB, hc⟩)
    · by_cases hid : id = .unnamed u
      · subst hid
        rw [State.update_apply_ne_root hclear₂_l hne_loan,
            State.update_apply_ne_root hclear₁_l hne_bor, hlook_u] at hg
        injection hg with e; subst e; rw [hvu_no] at hc; cases hc
      · have hg_r : Ω₂_r id = some z := by
          have heq_id := congrArg (fun s : State => s id) h2_eq
          simp only [State.erase_ne _ hid] at heq_id
          exact heq_id.symm.trans hg
        exact hnoLoan (Or.inl ⟨id, z, hg_r, hc⟩)
    · obtain ⟨_, hc1_abs⟩ := State.update_of_env_eq_not_insideAbs (Ω₂ := Ω_l) rfl hborNotAbs hclear₁_l
      obtain ⟨_, hc2_abs⟩ := State.update_of_env_eq_not_insideAbs (Ω₂ := Ω₁_l) rfl hloanNotAbs hclear₂_l
      rw [hc2_abs.trans hc1_abs] at hB
      exact hnoLoan (Or.inr ⟨B, habs₂ ▸ List.mem_append_left _ hB, hc⟩)
  have hlook_u' : Ω'_l (.unnamed u) = some v_u := by
    rw [State.update_apply_ne_root hupd₂_l hne_loan, State.update_apply_ne_root hupd₁_l hne_bor, hlook_u]
  obtain ⟨_, hu1_abs⟩ := State.update_of_env_eq_not_insideAbs (Ω₂ := Ω_l) rfl hborNotAbs hupd₁_l
  obtain ⟨_, hu2_abs⟩ := State.update_of_env_eq_not_insideAbs (Ω₂ := Ω₃_l) rfl hloanNotAbs hupd₂_l
  have habs'_l : Ω'_l.abs = Ω_l.abs := hu2_abs.trans hu1_abs
  have hfreshAbs' : ∀ A ∈ As, Ω'_l.FreshAbsId A.absId := fun A hA ⟨B, hB, hid⟩ =>
    hfreshAbs A hA ⟨B, habs'_l ▸ hB, hid⟩
  have hΩ'_r_eq : Ω'_r = (Ω'_l.erase (.unnamed u)).pushAbsList As := by
    apply State.ext
    · intro id
      exact (congrArg (fun s : State => s id) h'_eq).symm
    · simp only [State.pushAbsList, State.erase_abs, habs'_l]; exact habs_u2.trans habs_u1
  rw [hΩ'_r_eq]
  exact ⟨Ω'_l,
    ⟨Ω₁_l, Ω₂_l, Ω₃_l, h_loan, h_bor, ℓ, τ, v_r,
      hloan_l, hbor_l, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
      hclear₁_l, hclear₂_l, hnoLoan_l, hupd₁_l, hupd₂_l, hsize⟩,
    StateRel.toAbs hlook_u' htoAbs hnodup hfreshAbs'⟩

private theorem activateReserved_exists_loanShr_after
    {Ω Ω₃ Ω' : State} {h_l h_loan h_bor : Hole} {v_l v_r : Val} {ℓ₀ ℓ : Loan} {τ : Ty}
    (hlook_l : Ω.lookup h_l = some (.loanShr ℓ₀ v_l))
    (hloan : Ω.lookup h_loan = some (.loanShr ℓ v_r))
    (hbor : Ω.lookup h_bor = some (.borrowRes ℓ))
    (hvalid : v_r.canEndMutBor = Bool.true)
    (hupd₁ : Ω.update h_bor (.borrowMut ℓ v_r) = some Ω₃)
    (hupd₂ : Ω₃.update h_loan (.loanMut ℓ τ) = some Ω')
    (hne : ℓ ≠ ℓ₀) :
    ∃ v'_l, Ω'.lookup h_l = some (.loanShr ℓ₀ v'_l) := by
  have hdisj := activateReserved_disj_bor_loan hloan hbor hvalid
  obtain ⟨v₁, hl₁⟩ := State.exists_loanShr_after_update hlook_l hbor hupd₁
    (fun vh w hl => by obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowRes ℓ) hl; cases hEq)
  have hloan₃ : Ω₃.lookup h_loan = some (.loanShr ℓ v_r) := by
    rw [State.lookup_of_update_disjoint hdisj hupd₁, hloan]
  exact State.exists_loanShr_after_update hl₁ hloan₃ hupd₂
    (fun vh w hl => by
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hl; exact hne hl.1
      · rw [Val.lookup_prepend] at hl; cases δ <;> simp [Val.lookup] at hl
        have hc := Val.canEndMutBor_of_lookup hvalid hl; simp [Val.canEndMutBor] at hc)

private theorem activateReserved_comm_freshSharedLoan
    {Ω_l Ω_r Ω'_r : State} {h_s : Hole} {v_s : Val} {ℓ_s : Loan}
    (hlook_s : Ω_l.lookup h_s = some v_s)
    (hfreshLoan : Ω_l.FreshLoan ℓ_s)
    (hupd_s : Ω_l.update h_s (.loanShr ℓ_s v_s) = some Ω_r)
    (hnotLoanShr : ∀ ℓ₀ w, v_s ≠ .loanShr ℓ₀ w)
    (huniq_s : h_s.UniqueAbsIn Ω_l)
    (hstep : IsActivateReservedStep Ω_r Ω'_r) :
    ∃ Ω'_l, IsActivateReservedStep Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  obtain ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_bor, ℓ, τ, v_r,
    hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
    hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize⟩ := hstep
  have hs_on : IsActivateReservedStepOn ℓ Ω_r Ω'_r :=
    ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_bor, τ, v_r,
      hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
      hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize⟩
  have hne_s : ℓ ≠ ℓ_s := by
    intro heq; subst heq
    have hno_l : ¬ Ω_l.containsBorrowShrRes ℓ := fun hc => by
      rcases hc with ⟨i, w, hg, hw⟩ | ⟨A, hA, hAw⟩
      · exact hfreshLoan (Or.inl ⟨i, w, hg, Val.containsLoan_of_containsBorrowShrRes hw⟩)
      · simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hAw
        obtain ⟨w, hw, hwc⟩ := hAw
        exact hfreshLoan (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨w, hw, Val.containsLoan_of_containsBorrowShrRes hwc⟩⟩)
    have hvs_bs : v_s.containsBorrowShrRes ℓ = Bool.false :=
      Val.containsBorrowShrRes_false_of_lookup_not hlook_s hno_l
    have hno_r := State.not_containsBorrowShrRes_of_update_any hupd_s hno_l
      (by simp [Val.containsBorrowShrRes, hvs_bs])
    have hbr := Val.containsBorrowShrRes_false_of_lookup_not hbor hno_r
    simp [Val.containsBorrowShrRes] at hbr
  obtain ⟨Ω'_l, _, v'_s, _, _, _, v_r, hstep_l, _, _, _, _, _, _, _, _, _, hlook'_s, hupd'_s, huniq', hv_cases⟩ :=
    activateReserved_comm_wrapLoanShr hlook_s hupd_s huniq_s hne_s hs_on
  have hnotLoanShr' : ∀ ℓ₀ w, v'_s ≠ .loanShr ℓ₀ w := by
    rcases hv_cases with ⟨_, rfl⟩ | ⟨vh_b, _, _, hvs_upd, _⟩
    · exact hnotLoanShr
    · intro ℓ₀ w heq
      rcases Hole.ValHole.cases_head vh_b with rfl | ⟨δ, vh', rfl⟩
      · simp only [Val.update, Option.some.injEq] at hvs_upd; rw [← hvs_upd] at heq; cases heq
      · rw [Val.update_prepend] at hvs_upd
        cases δ <;> cases v_s <;> simp at hvs_upd
        · obtain ⟨_, _, rfl⟩ := hvs_upd; cases heq
        · obtain ⟨_, _, rfl⟩ := hvs_upd; cases heq
        · obtain ⟨_, _, rfl⟩ := hvs_upd; cases heq
        · obtain ⟨_, _, rfl⟩ := hvs_upd; cases heq
        · obtain ⟨_, _, rfl⟩ := hvs_upd; cases heq
        · exact hnotLoanShr _ _ rfl
  exact ⟨Ω'_l, hstep_l.toStep,
    StateRel.freshSharedLoan hlook'_s (activateReserved_preserves_freshLoan hstep_l hne_s.symm hfreshLoan)
      hupd'_s hnotLoanShr' huniq'⟩

private theorem activateReserved_comm_freshSharedBorrow
    {Ω_l Ω'_r : State} {h₀ : Hole} {ℓ₀ : Loan} {v₀ : Val} {u : Unnamed}
    (hlook₀ : Ω_l.lookup h₀ = some (.loanShr ℓ₀ v₀))
    (hfreshAnon : Ω_l (.unnamed u) = Option.none)
    (hstep : IsActivateReservedStep (Ω_l.set (.unnamed u) (.borrowShr ℓ₀)) Ω'_r) :
    ∃ Ω'_l, IsActivateReservedStep Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  obtain ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_bor, ℓ, τ, v_r,
    hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
    hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize⟩ := hstep
  have hlook_u : (Ω_l.set (.unnamed u) (.borrowShr ℓ₀)).lookup (.id (.unnamed u)) =
      some (.borrowShr ℓ₀) := State.set_self _ _ _
  have hne_loan : h_loan.root ≠ .id (.unnamed u) := by
    intro hr; obtain ⟨vh, heq⟩ := Hole.exists_root_append h_loan
    rw [heq, hr, Hole.ofRoot, State.lookup_append hlook_u] at hloan
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ₀) hloan; cases hEq
  have hne_bor : h_bor.root ≠ .id (.unnamed u) := by
    intro hr; obtain ⟨vh, heq⟩ := Hole.exists_root_append h_bor
    rw [heq, hr, Hole.ofRoot, State.lookup_append hlook_u] at hbor
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ₀) hbor; cases hEq
  have hloan_l : Ω_l.lookup h_loan = some (.loanShr ℓ v_r) := by
    rwa [State.lookup_set_ne_root Ω_l _ hne_loan] at hloan
  have hbor_l : Ω_l.lookup h_bor = some (.borrowRes ℓ) := by
    rwa [State.lookup_set_ne_root Ω_l _ hne_bor] at hbor
  rw [State.update_set_ne_root Ω_l _ .bot hne_bor, Option.map_eq_some_iff] at hclear₁
  obtain ⟨Ω₁_l, hclear₁_l, rfl⟩ := hclear₁
  rw [State.update_set_ne_root Ω₁_l _ v_r hne_loan, Option.map_eq_some_iff] at hclear₂
  obtain ⟨Ω₂_l, hclear₂_l, rfl⟩ := hclear₂
  have hfresh₂ : Ω₂_l (.unnamed u) = Option.none := by
    rw [State.update_apply_ne_root hclear₂_l hne_loan, State.update_apply_ne_root hclear₁_l hne_bor, hfreshAnon]
  have hne₀ : ℓ ≠ ℓ₀ := by
    intro heq; subst heq
    have hc := hnoLoan.containsLoan_false_of_lookup (h := .id (.unnamed u)) (State.set_self Ω₂_l _ _)
    simp [Val.containsLoan] at hc
  have hnoLoan_l : Ω₂_l.FreshLoan ℓ := by
    rintro (⟨id', w, hg, hc⟩ | hA)
    · by_cases hid : id' = .unnamed u
      · subst hid; rw [hfresh₂] at hg; cases hg
      · exact hnoLoan (Or.inl ⟨id', w, by rw [State.set_ne Ω₂_l _ hid, hg], hc⟩)
    · exact hnoLoan (Or.inr hA)
  rw [State.update_set_ne_root Ω_l _ (.borrowMut ℓ v_r) hne_bor, Option.map_eq_some_iff] at hupd₁
  obtain ⟨Ω₃_l, hupd₁_l, rfl⟩ := hupd₁
  rw [State.update_set_ne_root Ω₃_l _ (.loanMut ℓ τ) hne_loan, Option.map_eq_some_iff] at hupd₂
  obtain ⟨Ω'_l, hupd₂_l, rfl⟩ := hupd₂
  have hfresh' : Ω'_l (.unnamed u) = Option.none := by
    rw [State.update_apply_ne_root hupd₂_l hne_loan, State.update_apply_ne_root hupd₁_l hne_bor, hfreshAnon]
  obtain ⟨v'₀, hlook'₀⟩ := activateReserved_exists_loanShr_after
    hlook₀ hloan_l hbor_l hvalid hupd₁_l hupd₂_l hne₀
  exact ⟨Ω'_l,
    ⟨Ω₁_l, Ω₂_l, Ω₃_l, h_loan, h_bor, ℓ, τ, v_r,
      hloan_l, hbor_l, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
      hclear₁_l, hclear₂_l, hnoLoan_l, hupd₁_l, hupd₂_l, hsize⟩,
    StateRel.freshSharedBorrow hlook'₀ hfresh'⟩

private theorem State.lookup_eq_of_abs_eq_insideAbs {Ω₁ Ω₂ : State} {h : Hole}
    (habs : Ω₁.abs = Ω₂.abs) (hin : h.insideAbs = Bool.true) :
    Ω₁.lookup h = Ω₂.lookup h := by
  induction h with
  | id _ => simp [Hole.insideAbs] at hin
  | abs a idx => simp [State.lookup, State.findAbs?, habs]
  | step h₀ δ ih =>
    have := ih hin
    cases δ <;> simp [State.lookup, this]

private theorem State.update_of_abs_eq_insideAbs {Ω₁ Ω₂ Ω'₁ : State} {h : Hole} {w : Val}
    (habs : Ω₁.abs = Ω₂.abs) (hin : h.insideAbs = Bool.true)
    (hupd : Ω₁.update h w = some Ω'₁) :
    Ω₂.update h w = some { Ω₂ with abs := Ω'₁.abs } ∧ Ω'₁.env = Ω₁.env := by
  induction h generalizing w Ω'₁ with
  | id _ => simp [Hole.insideAbs] at hin
  | abs a idx =>
    simp only [State.update, State.findAbs?] at hupd ⊢
    rw [← habs]
    cases hf : Ω₁.abs.find? (fun A => A.absId == a) with
    | none => simp [hf] at hupd
    | some A =>
      simp only [hf] at hupd ⊢
      by_cases hlt : idx < A.vals.length
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd ⊢
        subst hupd
        exact ⟨by simp [State.updateAbsVals, habs], rfl⟩
      · simp [hlt] at hupd
  | step h₀ δ ih =>
    have hlook_eq := State.lookup_eq_of_abs_eq_insideAbs habs (h := h₀) hin
    cases δ <;> simp only [State.update] at hupd ⊢ <;> rw [← hlook_eq]
    · (split at hupd <;> try contradiction); exact ih hin hupd
    · (split at hupd <;> try contradiction); exact ih hin hupd
    · (split at hupd <;> try contradiction); exact ih hin hupd
    · (split at hupd <;> try contradiction); exact ih hin hupd
    · (split at hupd <;> try contradiction); exact ih hin hupd
    · (split at hupd <;> try contradiction); exact ih hin hupd

private theorem activateReserved_freshLoan_of_updateAbsVals
    {Ω_l Ω₂_r : State} {A : RegionAbs} {vals' : List Val} {ℓ : Loan}
    (hA : Ω_l.findAbs? A.absId = some A)
    (huniq : Ω_l.UniqueAbsAt A.absId)
    (habs₂ : Ω₂_r.abs = (Ω_l.updateAbsVals A.absId vals').abs)
    (hnoLoan : Ω₂_r.FreshLoan ℓ)
    (himp : ∀ z ∈ A.vals, z.containsLoan ℓ = Bool.true → ∃ z' ∈ vals', z'.containsLoan ℓ = Bool.true) :
    ({ Ω₂_r with abs := Ω_l.abs } : State).FreshLoan ℓ := by
  have ⟨hA_mem, hA_id⟩ := State.mem_abs_of_findAbs? hA
  rintro (⟨id, z, hg, hc⟩ | ⟨B, hB, hc⟩)
  · exact hnoLoan (Or.inl ⟨id, z, hg, hc⟩)
  · by_cases hBeq : B.absId = A.absId
    · have hBA : B = A := RegionAbs.eq_of_countP_le_one huniq hA_mem hB hA_id hBeq
      subst hBA
      simp only [RegionAbs.containsLoan, List.any_eq_true] at hc
      obtain ⟨z, hz, hzc⟩ := hc
      obtain ⟨z', hz', hz'c⟩ := himp z hz hzc
      refine hnoLoan (Or.inr ⟨{ B with vals := vals' }, ?_, List.any_eq_true.mpr ⟨z', hz', hz'c⟩⟩)
      rw [habs₂]; simp only [State.updateAbsVals, List.mem_map]
      exact ⟨B, hB, by simp⟩
    · refine hnoLoan (Or.inr ⟨B, ?_, hc⟩)
      rw [habs₂]; simp only [State.updateAbsVals, List.mem_map]
      exact ⟨B, hB, by simp [beq_false_of_ne hBeq]⟩

private theorem activateReserved_comm_absEndSharedLoan
    {Ω_l Ω_r Ω'_r : State} {h_a : Hole} {ℓ₀ : Loan} {v₀ : Val}
    (hinAbs : h_a.insideAbs = Bool.true)
    (hlook_a : Ω_l.lookup h_a = some (.loanShr ℓ₀ v₀))
    (hnoBor_a : ¬ Ω_l.containsBorrowShrRes ℓ₀)
    (hupd_a : Ω_l.update h_a v₀ = some Ω_r)
    (hfresh₀ : Ω_r.FreshLoan ℓ₀)
    (huniq_a : h_a.UniqueAbsIn Ω_l)
    (hstep : IsActivateReservedStep Ω_r Ω'_r) :
    ∃ Ω'_l, IsActivateReservedStep Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  obtain ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_bor, ℓ, τ, v_r,
    hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
    hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize⟩ := hstep
  have hs_on : IsActivateReservedStepOn ℓ Ω_r Ω'_r :=
    ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_bor, τ, v_r,
      hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
      hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize⟩
  obtain ⟨_, henv⟩ := State.update_of_abs_eq_insideAbs (Ω₁ := Ω_l) (Ω₂ := Ω_l) rfl hinAbs hupd_a
  have hne₀ : ℓ ≠ ℓ₀ := fun heq => by
    subst heq; have hc := hfresh₀.containsLoan_false_of_lookup hloan; simp [Val.containsLoan] at hc
  obtain ⟨_, habs_c1⟩ := State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_r) (Ω₂ := Ω_r) rfl hborNotAbs hclear₁
  obtain ⟨_, habs_c2⟩ := State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₁_r) (Ω₂ := Ω₁_r) rfl hloanNotAbs hclear₂
  have habs₂ : Ω₂_r.abs = Ω_r.abs := habs_c2.trans habs_c1
  have hlook_2l : ({ Ω₂_r with abs := Ω_l.abs } : State).lookup h_a = some (.loanShr ℓ₀ v₀) := by
    rw [State.lookup_eq_of_abs_eq_insideAbs (Ω₁ := { Ω₂_r with abs := Ω_l.abs }) (Ω₂ := Ω_l) rfl hinAbs, hlook_a]
  have hupd_2l : ({ Ω₂_r with abs := Ω_l.abs } : State).update h_a v₀ = some Ω₂_r := by
    obtain ⟨hu, _⟩ := State.update_of_abs_eq_insideAbs (Ω₁ := Ω_l) (Ω₂ := { Ω₂_r with abs := Ω_l.abs }) rfl hinAbs hupd_a
    rwa [State.with_abs_eq_self habs₂.symm] at hu
  have hv₀_no : v₀.containsLoan ℓ = Bool.false := by
    have hlook_2r : Ω₂_r.lookup h_a = some v₀ := by
      rw [State.lookup_eq_of_abs_eq_insideAbs habs₂ hinAbs]; exact State.lookup_of_update hupd_a
    exact hnoLoan.containsLoan_false_of_lookup hlook_2r
  have hnoLoan_l : ({ Ω₂_r with abs := Ω_l.abs } : State).FreshLoan ℓ :=
    State.FreshLoan.of_lookup_false_update hlook_2l hupd_2l
      (by simp [Val.containsLoan, hne₀, hv₀_no])
      (Hole.uniqueAbsIn_iff_countP.mp huniq_a) hnoLoan
  have hloan_l : Ω_l.lookup h_loan = some (.loanShr ℓ v_r) := by
    rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hloanNotAbs, hloan]
  have hbor_l : Ω_l.lookup h_bor = some (.borrowRes ℓ) := by
    rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hborNotAbs, hbor]
  obtain ⟨hclear₁_l, _⟩ := State.update_of_env_eq_not_insideAbs henv hborNotAbs hclear₁
  obtain ⟨hclear₂_l, _⟩ :=
    State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₁_r) (Ω₂ := { Ω₁_r with abs := Ω_l.abs }) rfl hloanNotAbs hclear₂
  obtain ⟨hupd₁_l, habs_u1⟩ := State.update_of_env_eq_not_insideAbs henv hborNotAbs hupd₁
  obtain ⟨hupd₂_l, habs_u2⟩ :=
    State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₃_r) (Ω₂ := { Ω₃_r with abs := Ω_l.abs }) rfl hloanNotAbs hupd₂
  have habs'_r : Ω'_r.abs = Ω_r.abs := habs_u2.trans habs_u1
  have hvr_bs : v_r.containsBorrowShrRes ℓ₀ = Bool.false := by
    cases hc : v_r.containsBorrowShrRes ℓ₀ with
    | false => rfl
    | true =>
      have hcon := Val.containsLoan_of_containsBorrowShrRes hc
      have hstep_l : Ω_r.lookup (.step h_loan .loanShr) = some v_r := by simp [State.lookup, hloan]
      have hf := hfresh₀.containsLoan_false_of_lookup hstep_l
      rw [hf] at hcon; cases hcon
  have hnoBor_3l := State.not_containsBorrowShrRes_of_update_any hupd₁_l hnoBor_a
    (by simp [Val.containsBorrowShrRes, hvr_bs])
  have hnoBor'_l := State.not_containsBorrowShrRes_of_update_any hupd₂_l hnoBor_3l rfl
  have hlook'_a : ({ Ω'_r with abs := Ω_l.abs } : State).lookup h_a = some (.loanShr ℓ₀ v₀) := by
    rw [State.lookup_eq_of_abs_eq_insideAbs (Ω₁ := { Ω'_r with abs := Ω_l.abs }) (Ω₂ := Ω_l) rfl hinAbs, hlook_a]
  have hupd'_a : ({ Ω'_r with abs := Ω_l.abs } : State).update h_a v₀ = some Ω'_r := by
    obtain ⟨hu, _⟩ := State.update_of_abs_eq_insideAbs (Ω₁ := Ω_l) (Ω₂ := { Ω'_r with abs := Ω_l.abs }) rfl hinAbs hupd_a
    rwa [State.with_abs_eq_self habs'_r.symm] at hu
  have hfresh'₀ : Ω'_r.FreshLoan ℓ₀ := activateReserved_preserves_freshLoan hs_on hne₀.symm hfresh₀
  exact ⟨{ Ω'_r with abs := Ω_l.abs },
    ⟨{ Ω₁_r with abs := Ω_l.abs }, { Ω₂_r with abs := Ω_l.abs }, { Ω₃_r with abs := Ω_l.abs },
      h_loan, h_bor, ℓ, τ, v_r, hloan_l, hbor_l, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
      hclear₁_l, hclear₂_l, hnoLoan_l, hupd₁_l, hupd₂_l, hsize⟩,
    StateRel.absEndSharedLoan hinAbs hlook'_a hnoBor'_l hupd'_a hfresh'₀ huniq_a⟩

private theorem activateReserved_edge_step {Ω_l Ω_r Ω'_r : State}
    (hrel : StateRel Ω_l Ω_r)
    (hstep : IsActivateReservedStep Ω_r Ω'_r) :
    ∃ Ω'_l, IsActivateReservedStep Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  induction hrel generalizing Ω'_r with
  | refl _ => exact ⟨Ω'_r, hstep, .refl Ω'_r⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨Ω'_mid, hs_mid, hr₂⟩ := ih₂ hstep
    obtain ⟨Ω'_l, hs_l, hr₁⟩ := ih₁ hs_mid
    exact ⟨Ω'_l, hs_l, .trans hr₁ hr₂⟩
  | toSymbolic hlook hplain hfresh hupd hsize hty huniq =>
    obtain ⟨_, _, _, _, _, _, _, _, hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
      hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize_r⟩ := hstep
    exact Reorg.activateReserved_comm_toSymbolic
      hlook hplain hfresh hupd hsize hty (Hole.uniqueAbsIn_iff_countP.mp huniq)
      hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize_r
  | moveValue hlook hnoOuter hnotInBor hnotInAbs hupd hfresh hsize =>
    exact activateReserved_comm_moveValue
      ⟨hnotInBor, hnotInAbs, _, _, hlook, hnoOuter, hupd, hfresh, hsize, rfl⟩ hstep
  | toAbs hlook htoAbs hnodup hfresh =>
    exact activateReserved_comm_toAbs hlook htoAbs hnodup hfresh hstep
  | @mergeAbs Ω_l A₀ A₁ A hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    obtain ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_bor, ℓ, τ, v_r,
      hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
      hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize⟩ := hstep
    obtain ⟨_, hc1⟩ := State.update_of_env_eq_not_insideAbs (Ω₂ := ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) rfl hborNotAbs hclear₁
    obtain ⟨_, hc2⟩ := State.update_of_env_eq_not_insideAbs (Ω₂ := Ω₁_r) rfl hloanNotAbs hclear₂
    have habs₂ : Ω₂_r.abs = ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs ++ [A] := hc2.trans hc1
    have hA_no : A.containsLoan ℓ = Bool.false := by
      cases hc : A.containsLoan ℓ with
      | false => rfl
      | true => exact False.elim (hnoLoan (Or.inr ⟨A, habs₂ ▸ List.mem_append_right _ (List.mem_singleton.mpr rfl), hc⟩))
    have hnoLoan_l : ({ Ω₂_r with abs := Ω_l.abs } : State).FreshLoan ℓ := by
      have ⟨hA₀_mem, hA₀_id⟩ := State.mem_abs_of_findAbs? hA₀
      have ⟨hA₁_mem, hA₁_id⟩ := State.mem_abs_of_findAbs? hA₁
      rintro (⟨id, z, hg, hc⟩ | ⟨B, hB, hc⟩)
      · exact hnoLoan (Or.inl ⟨id, z, hg, hc⟩)
      · by_cases hb0 : B.absId = A₀.absId
        · have hBA : B = A₀ := RegionAbs.eq_of_countP_le_one huniq₀ hA₀_mem hB hA₀_id hb0
          subst hBA
          have hcm := hmerge.containsLoanMut_of_cancelled hA_no (Or.inl hc)
          have hA_lm : A.containsLoanMut ℓ = Bool.false := by
            cases hm : A.containsLoanMut ℓ with
            | false => rfl
            | true => rw [RegionAbs.containsLoan_of_containsLoanMut hm] at hA_no; cases hA_no
          have hf_rem := (hnoDupMut ℓ hcm hA_lm).1
          have hloan_rem : ((Ω_l.removeAbs B.absId).removeAbs A₁.absId).lookup h_loan = some (.loanShr ℓ v_r) := by
            rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := ((Ω_l.removeAbs B.absId).removeAbs A₁.absId).pushAbs A) (Ω₂ := (Ω_l.removeAbs B.absId).removeAbs A₁.absId) rfl hloanNotAbs, hloan]
          have hcon := hf_rem.containsLoan_false_of_lookup hloan_rem
          simp [Val.containsLoan] at hcon
        · by_cases hb1 : B.absId = A₁.absId
          · have hBA : B = A₁ := RegionAbs.eq_of_countP_le_one huniq₁ hA₁_mem hB hA₁_id hb1
            subst hBA
            have hcm := hmerge.containsLoanMut_of_cancelled hA_no (Or.inr hc)
            have hA_lm : A.containsLoanMut ℓ = Bool.false := by
              cases hm : A.containsLoanMut ℓ with
              | false => rfl
              | true => rw [RegionAbs.containsLoan_of_containsLoanMut hm] at hA_no; cases hA_no
            have hf_rem := (hnoDupMut ℓ hcm hA_lm).1
            have hloan_rem : ((Ω_l.removeAbs A₀.absId).removeAbs B.absId).lookup h_loan = some (.loanShr ℓ v_r) := by
              rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := ((Ω_l.removeAbs A₀.absId).removeAbs B.absId).pushAbs A) (Ω₂ := (Ω_l.removeAbs A₀.absId).removeAbs B.absId) rfl hloanNotAbs, hloan]
            have hcon := hf_rem.containsLoan_false_of_lookup hloan_rem
            simp [Val.containsLoan] at hcon
          · refine hnoLoan (Or.inr ⟨B, habs₂ ▸ List.mem_append_left _ ?_, hc⟩)
            simp [State.removeAbs, List.mem_filter, hB, hb0, hb1]
    let Ω_rem := (Ω_l.removeAbs A₀.absId).removeAbs A₁.absId
    have hloan_rem : Ω_rem.lookup h_loan = some (.loanShr ℓ v_r) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_rem.pushAbs A) (Ω₂ := Ω_rem) rfl hloanNotAbs, hloan]
    have hbor_rem : Ω_rem.lookup h_bor = some (.borrowRes ℓ) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_rem.pushAbs A) (Ω₂ := Ω_rem) rfl hborNotAbs, hbor]
    obtain ⟨hc1_rem, _⟩ := State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_rem.pushAbs A) (Ω₂ := Ω_rem) rfl hborNotAbs hclear₁
    obtain ⟨hc2_rem, _⟩ := State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₁_r) (Ω₂ := { Ω₁_r with abs := Ω_rem.abs }) rfl hloanNotAbs hclear₂
    obtain ⟨hu1_rem, _⟩ := State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_rem.pushAbs A) (Ω₂ := Ω_rem) rfl hborNotAbs hupd₁
    obtain ⟨hu2_rem, _⟩ := State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₃_r) (Ω₂ := { Ω₃_r with abs := Ω_rem.abs }) rfl hloanNotAbs hupd₂
    have hnoLoan_rem : ({ Ω₂_r with abs := Ω_rem.abs } : State).FreshLoan ℓ := by
      rintro (⟨id, z, hg, hc⟩ | ⟨B, hB, hc⟩)
      · exact hnoLoan (Or.inl ⟨id, z, hg, hc⟩)
      · exact hnoLoan (Or.inr ⟨B, habs₂ ▸ List.mem_append_left _ hB, hc⟩)
    have hstep_rem : IsActivateReservedStepOn ℓ Ω_rem { Ω'_r with abs := Ω_rem.abs } :=
      ⟨{ Ω₁_r with abs := Ω_rem.abs }, { Ω₂_r with abs := Ω_rem.abs }, { Ω₃_r with abs := Ω_rem.abs },
        h_loan, h_bor, τ, v_r, hloan_rem, hbor_rem, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
        hc1_rem, hc2_rem, hnoLoan_rem, hu1_rem, hu2_rem, hsize⟩
    have hloan_l : Ω_l.lookup h_loan = some (.loanShr ℓ v_r) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_rem.pushAbs A) (Ω₂ := Ω_l) rfl hloanNotAbs, hloan]
    have hbor_l : Ω_l.lookup h_bor = some (.borrowRes ℓ) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_rem.pushAbs A) (Ω₂ := Ω_l) rfl hborNotAbs, hbor]
    obtain ⟨hc1_l, _⟩ := State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_rem.pushAbs A) (Ω₂ := Ω_l) rfl hborNotAbs hclear₁
    obtain ⟨hc2_l, _⟩ := State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₁_r) (Ω₂ := { Ω₁_r with abs := Ω_l.abs }) rfl hloanNotAbs hclear₂
    obtain ⟨hu1_l, habs_u1⟩ := State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_rem.pushAbs A) (Ω₂ := Ω_l) rfl hborNotAbs hupd₁
    obtain ⟨hu2_l, habs_u2⟩ := State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₃_r) (Ω₂ := { Ω₃_r with abs := Ω_l.abs }) rfl hloanNotAbs hupd₂
    have habs'_r : Ω'_r.abs = Ω_rem.abs ++ [A] := habs_u2.trans habs_u1
    have hnoDupShr' : ∀ ℓ' : Loan,
        A₁.containsBorrowShrRes ℓ' = Bool.true → A.containsBorrowShrRes ℓ' = Bool.false →
          ¬ (({ Ω'_r with abs := Ω_l.abs } : State).removeAbs A₀.absId |>.removeAbs A₁.absId).containsLoanShr ℓ' := by
      intro ℓ' h1 h2
      have hno0 := hnoDupShr ℓ' h1 h2
      have hne' : ℓ' ≠ ℓ := fun heq => by
        subst heq
        exact IsZeroOf.not_of_lookup_pos (valHoleAdditive_countLoanShr ℓ') hloan_rem
          (Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs) (by simp [Val.countLoanShr])
          (isZeroOf_countLoanShr_iff.mpr hno0)
      have hls_iff := activateReserved_isZeroOf_iff (valHoleAdditive_countLoanShr ℓ') hstep_rem
        rfl (fun _ => rfl) (fun _ => by simp [Val.countLoanShr, beq_false_of_ne hne'])
      exact isZeroOf_countLoanShr_iff.mp (hls_iff.mp (isZeroOf_countLoanShr_iff.mpr hno0))
    have hnoDupMut' : ∀ ℓ' : Loan,
        A₀.containsLoanMut ℓ' = Bool.true → A.containsLoanMut ℓ' = Bool.false →
          (({ Ω'_r with abs := Ω_l.abs } : State).removeAbs A₀.absId |>.removeAbs A₁.absId).FreshLoan ℓ' ∧
            A.containsLoan ℓ' = Bool.false := by
      intro ℓ' h1 h2
      obtain ⟨hf0, hA_c⟩ := hnoDupMut ℓ' h1 h2
      have hne' : ℓ' ≠ ℓ := fun heq => by
        subst heq; have hc := hf0.containsLoan_false_of_lookup hloan_rem; simp [Val.containsLoan] at hc
      exact ⟨activateReserved_preserves_freshLoan hstep_rem hne' hf0, hA_c⟩
    have hΩ'_eq : Ω'_r = ((({ Ω'_r with abs := Ω_l.abs } : State).removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A := by
      apply State.ext
      · intro _; rfl
      · simp only [State.pushAbs, State.removeAbs]; exact habs'_r
    rw [hΩ'_eq]
    exact ⟨{ Ω'_r with abs := Ω_l.abs },
      ⟨{ Ω₁_r with abs := Ω_l.abs }, { Ω₂_r with abs := Ω_l.abs }, { Ω₃_r with abs := Ω_l.abs },
        h_loan, h_bor, ℓ, τ, v_r, hloan_l, hbor_l, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
        hc1_l, hc2_l, hnoLoan_l, hu1_l, hu2_l, hsize⟩,
      StateRel.mergeAbs (Ω_l := { Ω'_r with abs := Ω_l.abs }) hA₀ hA₁ hne hmerge huniq₀ huniq₁
        hfreshAbs hnoDupShr' hnoDupMut'⟩
  | @clearAbs Ω_l A hA hempty huniq =>
    obtain ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_bor, ℓ, τ, v_r,
      hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
      hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize⟩ := hstep
    obtain ⟨_, hc1⟩ := State.update_of_env_eq_not_insideAbs (Ω₂ := Ω_l.removeAbs A.absId) rfl hborNotAbs hclear₁
    obtain ⟨_, hc2⟩ := State.update_of_env_eq_not_insideAbs (Ω₂ := Ω₁_r) rfl hloanNotAbs hclear₂
    have habs₂ : Ω₂_r.abs = (Ω_l.removeAbs A.absId).abs := hc2.trans hc1
    have hnoLoan_l : ({ Ω₂_r with abs := Ω_l.abs } : State).FreshLoan ℓ := by
      have ⟨hA_mem, hA_id⟩ := State.mem_abs_of_findAbs? hA
      rintro (⟨id, z, hg, hc⟩ | ⟨B, hB, hc⟩)
      · exact hnoLoan (Or.inl ⟨id, z, hg, hc⟩)
      · by_cases hBeq : B.absId = A.absId
        · have hBA : B = A := RegionAbs.eq_of_countP_le_one huniq hA_mem hB hA_id hBeq
          subst hBA; simp [RegionAbs.containsLoan, hempty] at hc
        · exact hnoLoan (Or.inr ⟨B, habs₂ ▸ by simp [State.removeAbs, List.mem_filter, hB, hBeq], hc⟩)
    exact Reorg.activateReserved_comm_abs_only
      hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan_l hupd₁ hupd₂ hsize rfl
      (fun x => StateRel.clearAbs  hA hempty huniq)
  | freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs =>
    exact activateReserved_comm_freshMutLoan
      ⟨hnotInShr, hnotInAbs, hfreshLoan, _, _, hlook, hupd, hfreshAnon, hsize, rfl⟩ hstep
  | freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq =>
    exact activateReserved_comm_freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hstep
  | reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq =>
    exact activateReserved_comm_reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq hstep
  | freshSharedBorrow hlook hfreshAnon =>
    exact activateReserved_comm_freshSharedBorrow hlook hfreshAnon hstep
  | reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq =>
    exact activateReserved_comm_reborrowSharedLoan
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq hstep
  | absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    exact activateReserved_comm_absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq hstep
  | @absEndDupSharedBorrow Ω_l A ℓ₀ pre suf hA hvals hloan₀ huniq =>
    obtain ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_bor, ℓ, τ, v_r,
      hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
      hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize⟩ := hstep
    obtain ⟨_, hc1⟩ := State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ₀] ++ suf)) (Ω₂ := Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ₀] ++ suf)) rfl hborNotAbs hclear₁
    obtain ⟨_, hc2⟩ := State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₁_r) (Ω₂ := Ω₁_r) rfl hloanNotAbs hclear₂
    have habs₂ : Ω₂_r.abs = (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ₀] ++ suf)).abs := hc2.trans hc1
    have hnoLoan_l := activateReserved_freshLoan_of_updateAbsVals hA huniq habs₂ hnoLoan
      (fun z hz hzc => by
        rw [hvals] at hz; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with (hp | (rfl | rfl)) | hs
        · exact ⟨z, by simp [hp], hzc⟩
        · exact ⟨.borrowShr ℓ₀, by simp, hzc⟩
        · exact ⟨.borrowShr ℓ₀, by simp, hzc⟩
        · exact ⟨z, by simp [hs], hzc⟩)
    have hne₀ : ℓ ≠ ℓ₀ := by
      have ⟨hA_mem, _⟩ := State.mem_abs_of_findAbs? hA
      intro heq; subst heq
      refine hnoLoan (Or.inr ⟨{ A with vals := pre ++ [.borrowShr ℓ] ++ suf }, ?_, ?_⟩)
      · rw [habs₂]; simp only [State.updateAbsVals, List.mem_map]
        exact ⟨A, hA_mem, by simp⟩
      · simp [RegionAbs.containsLoan, Val.containsLoan]
    have hloan_l : Ω_l.lookup h_loan = some (.loanShr ℓ v_r) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ₀] ++ suf)) (Ω₂ := Ω_l) rfl hloanNotAbs, hloan]
    have hbor_l : Ω_l.lookup h_bor = some (.borrowRes ℓ) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ₀] ++ suf)) (Ω₂ := Ω_l) rfl hborNotAbs, hbor]
    obtain ⟨hc1_l, _⟩ := State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ₀] ++ suf)) (Ω₂ := Ω_l) rfl hborNotAbs hclear₁
    obtain ⟨hc2_l, _⟩ := State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₁_r) (Ω₂ := { Ω₁_r with abs := Ω_l.abs }) rfl hloanNotAbs hclear₂
    obtain ⟨hu1_l, habs_u1⟩ := State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ₀] ++ suf)) (Ω₂ := Ω_l) rfl hborNotAbs hupd₁
    obtain ⟨hu2_l, habs_u2⟩ := State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₃_r) (Ω₂ := { Ω₃_r with abs := Ω_l.abs }) rfl hloanNotAbs hupd₂
    obtain ⟨h_l0, v_l0, hl0⟩ := hloan₀
    obtain ⟨v'_l0, hl0'⟩ := activateReserved_exists_loanShr_after hl0 hloan_l hbor_l hvalid hu1_l hu2_l hne₀
    have hstep_rel := StateRel.absEndDupSharedBorrow (Ω_l := { Ω'_r with abs := Ω_l.abs }) hA hvals ⟨h_l0, v'_l0, hl0'⟩ huniq
    have hΩ'_eq : ({ Ω'_r with abs := Ω_l.abs } : State).updateAbsVals A.absId (pre ++ [.borrowShr ℓ₀] ++ suf) = Ω'_r := by
      apply State.ext
      · intro _; rfl
      · simp only [State.updateAbsVals]; exact (habs_u2.trans habs_u1).symm
    rw [hΩ'_eq] at hstep_rel
    exact ⟨{ Ω'_r with abs := Ω_l.abs },
      ⟨{ Ω₁_r with abs := Ω_l.abs }, { Ω₂_r with abs := Ω_l.abs }, { Ω₃_r with abs := Ω_l.abs },
        h_loan, h_bor, ℓ, τ, v_r, hloan_l, hbor_l, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
        hc1_l, hc2_l, hnoLoan_l, hu1_l, hu2_l, hsize⟩,
      hstep_rel⟩
  | reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq =>
    exact activateReserved_comm_reborrowSharedBorrow
      hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq hstep
  | splitSharedLoan hinShr hlook hfreshLoan hupd hnoInner hnoOuter hrew huniq =>
    exact activateReserved_comm_splitSharedLoan
      hinShr hlook hfreshLoan hupd hnoInner hnoOuter hrew huniq hstep
  | @absClearValue Ω_l A v pre suf hA hplain hvals huniq =>
    obtain ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_bor, ℓ, τ, v_r,
      hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
      hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize⟩ := hstep
    obtain ⟨_, hc1⟩ := State.update_of_env_eq_not_insideAbs (Ω₂ := Ω_l.updateAbsVals A.absId (pre ++ suf)) rfl hborNotAbs hclear₁
    obtain ⟨_, hc2⟩ := State.update_of_env_eq_not_insideAbs (Ω₂ := Ω₁_r) rfl hloanNotAbs hclear₂
    have hnoLoan_l := activateReserved_freshLoan_of_updateAbsVals hA huniq (hc2.trans hc1) hnoLoan
      (fun z hz hzc => by
        rw [hvals] at hz; simp only [List.mem_append, List.mem_singleton] at hz
        rcases hz with (hp | rfl) | hs
        · exact ⟨z, List.mem_append_left _ hp, hzc⟩
        · rw [Val.containsLoan_false_of_hasNoLoansOrBorrows hplain ℓ] at hzc; cases hzc
        · exact ⟨z, List.mem_append_right _ hs, hzc⟩)
    exact Reorg.activateReserved_comm_abs_only
      hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan_l hupd₁ hupd₂ hsize rfl
      (fun x => StateRel.absClearValue  hA hplain hvals huniq)
  | @absDeconstructPair Ω_l A v₀ v₁ pre suf hA hvals hplain₀ hplain₁ huniq =>
    obtain ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_bor, ℓ, τ, v_r,
      hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
      hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize⟩ := hstep
    obtain ⟨_, hc1⟩ := State.update_of_env_eq_not_insideAbs (Ω₂ := Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)) rfl hborNotAbs hclear₁
    obtain ⟨_, hc2⟩ := State.update_of_env_eq_not_insideAbs (Ω₂ := Ω₁_r) rfl hloanNotAbs hclear₂
    have hnoLoan_l := activateReserved_freshLoan_of_updateAbsVals hA huniq (hc2.trans hc1) hnoLoan
      (fun z hz hzc => by
        rw [hvals] at hz; simp only [List.mem_append, List.mem_singleton] at hz
        rcases hz with (hp | rfl) | hs
        · exact ⟨z, by simp [hp], hzc⟩
        · simp only [Val.containsLoan, Bool.or_eq_true] at hzc
          rcases hzc with h0 | h1
          · exact ⟨v₀, by simp, h0⟩
          · exact ⟨v₁, by simp, h1⟩
        · exact ⟨z, by simp [hs], hzc⟩)
    exact Reorg.activateReserved_comm_abs_only
      hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan_l hupd₁ hupd₂ hsize rfl
      (fun x => StateRel.absDeconstructPair  hA hvals hplain₀ hplain₁ huniq)
  | @absDeconstructSum Ω_l A w v τ_s pre suf hA hw hvals hplain huniq =>
    obtain ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_bor, ℓ, τ, v_r,
      hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
      hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize⟩ := hstep
    obtain ⟨_, hc1⟩ := State.update_of_env_eq_not_insideAbs (Ω₂ := Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf)) rfl hborNotAbs hclear₁
    obtain ⟨_, hc2⟩ := State.update_of_env_eq_not_insideAbs (Ω₂ := Ω₁_r) rfl hloanNotAbs hclear₂
    have hnoLoan_l := activateReserved_freshLoan_of_updateAbsVals hA huniq (hc2.trans hc1) hnoLoan
      (fun z hz hzc => by
        rw [hvals] at hz; simp only [List.mem_append, List.mem_singleton] at hz
        rcases hz with (hp | rfl) | hs
        · exact ⟨z, by simp [hp], hzc⟩
        · rcases hw with rfl | rfl <;> exact ⟨v, by simp, hzc⟩
        · exact ⟨z, by simp [hs], hzc⟩)
    exact Reorg.activateReserved_comm_abs_only
      hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan_l hupd₁ hupd₂ hsize rfl
      (fun x => StateRel.absDeconstructSum  hA hw hvals hplain huniq)
  | @anonValue Ω_l u v_anon hfreshAnon hclear =>
    obtain ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_bor, ℓ, τ, v_r,
      hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
      hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize⟩ := hstep
    have hne_loan := State.root_ne_unnamed_of_lookup_containsLoan hclear ℓ hloan (by simp [Val.containsLoan])
    have hne_bor := State.root_ne_unnamed_of_lookup_containsLoan hclear ℓ hbor (by simp [Val.containsLoan])
    have hloan_l : Ω_l.lookup h_loan = some (.loanShr ℓ v_r) := by
      rwa [State.lookup_set_ne_root Ω_l v_anon hne_loan] at hloan
    have hbor_l : Ω_l.lookup h_bor = some (.borrowRes ℓ) := by
      rwa [State.lookup_set_ne_root Ω_l v_anon hne_bor] at hbor
    rw [State.update_set_ne_root Ω_l v_anon .bot hne_bor, Option.map_eq_some_iff] at hclear₁
    obtain ⟨Ω₁_l, hclear₁_l, rfl⟩ := hclear₁
    rw [State.update_set_ne_root Ω₁_l v_anon v_r hne_loan, Option.map_eq_some_iff] at hclear₂
    obtain ⟨Ω₂_l, hclear₂_l, rfl⟩ := hclear₂
    have hfresh₂_l : Ω₂_l (.unnamed u) = Option.none := by
      rw [State.update_apply_ne_root hclear₂_l hne_loan, State.update_apply_ne_root hclear₁_l hne_bor, hfreshAnon]
    have hnoLoan_l : Ω₂_l.FreshLoan ℓ := by
      rintro (⟨id', w, hg, hc⟩ | hA)
      · by_cases hid : id' = .unnamed u
        · subst hid; rw [hfresh₂_l] at hg; cases hg
        · exact hnoLoan (Or.inl ⟨id', w, by rw [State.set_ne Ω₂_l _ hid, hg], hc⟩)
      · exact hnoLoan (Or.inr hA)
    rw [State.update_set_ne_root Ω_l v_anon (.borrowMut ℓ v_r) hne_bor, Option.map_eq_some_iff] at hupd₁
    obtain ⟨Ω₃_l, hupd₁_l, rfl⟩ := hupd₁
    rw [State.update_set_ne_root Ω₃_l v_anon (.loanMut ℓ τ) hne_loan, Option.map_eq_some_iff] at hupd₂
    obtain ⟨Ω'_l, hupd₂_l, rfl⟩ := hupd₂
    have hfresh'_l : Ω'_l (.unnamed u) = Option.none := by
      rw [State.update_apply_ne_root hupd₂_l hne_loan, State.update_apply_ne_root hupd₁_l hne_bor, hfreshAnon]
    exact ⟨Ω'_l,
      ⟨Ω₁_l, Ω₂_l, Ω₃_l, h_loan, h_bor, ℓ, τ, v_r,
        hloan_l, hbor_l, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
        hclear₁_l, hclear₂_l, hnoLoan_l, hupd₁_l, hupd₂_l, hsize⟩,
      StateRel.anonValue hfresh'_l hclear⟩
  | @absPerm Ω_l A vals' hA hperm huniq =>
    obtain ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_bor, ℓ, τ, v_r,
      hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
      hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize⟩ := hstep
    obtain ⟨_, hc1⟩ := State.update_of_env_eq_not_insideAbs (Ω₂ := Ω_l.updateAbsVals A.absId vals') rfl hborNotAbs hclear₁
    obtain ⟨_, hc2⟩ := State.update_of_env_eq_not_insideAbs (Ω₂ := Ω₁_r) rfl hloanNotAbs hclear₂
    have hnoLoan_l := activateReserved_freshLoan_of_updateAbsVals hA huniq (hc2.trans hc1) hnoLoan
      (fun z hz hzc => ⟨z, hperm.subset hz, hzc⟩)
    exact Reorg.activateReserved_comm_abs_only
      hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan_l hupd₁ hupd₂ hsize rfl
      (fun x => StateRel.absPerm  hA hperm huniq)
  | substLoan hfresh hvalid =>
    exact activateReserved_comm_substLoan hfresh hvalid hstep

/-- Unconditional preservation of `StateRel` across `Reorg.activateReserved`
    (discharging `ReorgEdgeCaseHyp.activateReserved_edge`). -/
theorem Reorg.activateReserved_edge_holds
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
  obtain ⟨Ω'_l, hstep_l, hrel'⟩ := activateReserved_edge_step hrel
    ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_borrow, ℓ, τ, v,
      hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
      hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize⟩
  exact ⟨Ω'_l, hstep_l.toReorg, hrel'⟩







private def IsEndSharedLoanNotAbsOn (ℓ : Loan) (Ω Ω' : State) : Prop :=
  ∃ h v,
    h.insideAbs = Bool.false ∧
    Ω.lookup h = some (.loanShr ℓ v) ∧
    ¬ Ω.containsBorrowShrRes ℓ ∧
    Ω.update h v = some Ω'

private def IsExpandPairStep (Ω Ω' : State) : Prop :=
  ∃ h σ σ₀ σ₁ τ₀ τ₁,
    Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)) ∧
    Ω.FreshSym σ₀ ∧
    Ω.FreshSym σ₁ ∧
    σ₀ ≠ σ₁ ∧
    Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω' ∧
    h.UniqueAbsIn Ω


private def IsEndMutBorrowStep (ℓ : Loan) (Ω Ω' : State) : Prop :=
  ∃ h_loan h_borrow τ v Ω₁,
    Ω.lookup h_loan = some (.loanMut ℓ τ) ∧
    Ω.lookup h_borrow = some (.borrowMut ℓ v) ∧
    h_borrow.insideBorrowedValue = Bool.false ∧
    h_borrow.insideAbs = Bool.false ∧
    v.canEndMutBor = Bool.true ∧
    Ω.update h_borrow .bot = some Ω₁ ∧
    Ω₁.update h_loan v = some Ω' ∧
    v.sizeof = τ.sizeof ∧
    (h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true) ∧
    h_loan.UniqueAbsIn Ω

private theorem not_containsBorrowShrRes_of_updateAbsVals
  {Ω_l : State} {A : RegionAbs} {vals' : List Val} {ℓ : Loan}
  (hA : Ω_l.findAbs? A.absId = some A)
  (huniq : Ω_l.UniqueAbsAt A.absId)
  (hnoBor_r : ¬ (Ω_l.updateAbsVals A.absId vals').containsBorrowShrRes ℓ)
  (hsub : ∀ z ∈ A.vals, z.containsBorrowShrRes ℓ = Bool.true → ∃ w ∈ vals', w.containsBorrowShrRes ℓ = Bool.true) :
  ¬ Ω_l.containsBorrowShrRes ℓ := by
  have ⟨hA_mem, hA_id⟩ := State.mem_abs_of_findAbs? hA
  rintro (⟨id, z, hg, hc⟩ | ⟨B, hB, hc⟩)
  · exact hnoBor_r (Or.inl ⟨id, z, hg, hc⟩)
  · by_cases hBeq : B.absId = A.absId
    · have hBA : B = A := RegionAbs.eq_of_countP_le_one huniq hA_mem hB hA_id hBeq
      subst hBA
      simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hc
      obtain ⟨z, hz, hzc⟩ := hc
      obtain ⟨z', hz', hz'c⟩ := hsub z hz hzc
      refine hnoBor_r (Or.inr ⟨{ B with vals := vals' }, ?_, List.any_eq_true.mpr ⟨z', hz', hz'c⟩⟩)
      simp only [State.updateAbsVals, List.mem_map]
      exact ⟨B, hB, by simp⟩
    · refine hnoBor_r (Or.inr ⟨B, ?_, hc⟩)
      simp only [State.updateAbsVals, List.mem_map]
      exact ⟨B, hB, by simp [hBeq]⟩

private theorem endSharedLoan_not_insideAbs_comm_toAbs
  {Ω_l Ω'_r : State} {u : Unnamed} {v_u : Val} {As : List RegionAbs}
  (hlook_u : Ω_l (.unnamed u) = some v_u)
  (htoAbs : ToAbs v_u As)
  (hnodup : (As.map RegionAbs.absId).Nodup)
  (hfreshAbs : ∀ A ∈ As, Ω_l.FreshAbsId A.absId)
  (hstep : IsZeroOrOneEndSharedLoanNotAbs ((Ω_l.erase (.unnamed u)).pushAbsList As) Ω'_r) :
  ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  let Ω_e := Ω_l.erase (.unnamed u)
  rcases hstep with rfl | ⟨h_s, ℓ_s, v_s, hnotAbs, hlook, hnoBor, hupd⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRel.toAbs hlook_u htoAbs hnodup hfreshAbs⟩
  · have hlook_e : Ω_e.lookup h_s = some (.loanShr ℓ_s v_s) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_e.pushAbsList As) (Ω₂ := Ω_e) rfl hnotAbs, hlook]
    have hne_s : h_s.root ≠ .id (.unnamed u) := by
      intro hr; obtain ⟨vh, heq⟩ := Hole.exists_root_append h_s
      rw [heq, hr, Hole.ofRoot, State.lookup_append_none (by simp [State.lookup, Ω_e])] at hlook_e
      cases hlook_e
    have hlook_l : Ω_l.lookup h_s = some (.loanShr ℓ_s v_s) := by
      rwa [State.lookup_erase_ne_root Ω_l hne_s] at hlook_e
    obtain ⟨hupd_e, habs_u⟩ :=
      State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_e.pushAbsList As) (Ω₂ := Ω_e) rfl hnotAbs hupd
    rw [State.update_erase_ne_root Ω_l v_s hne_s, Option.map_eq_some_iff] at hupd_e
    obtain ⟨Ω'_l, hupd_l, h'_eq⟩ := hupd_e
    have hvu_no : v_u.containsBorrowShrRes ℓ_s = Bool.false := by
      cases hc : v_u.containsBorrowShrRes ℓ_s with
      | false => rfl
      | true =>
        have ⟨A, hA, hAc⟩ := (ToAbs.containsBorrowShrRes_iff htoAbs ℓ_s).mpr hc
        exact False.elim (hnoBor (Or.inr ⟨A, by simp [State.pushAbsList, hA], hAc⟩))
    have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ_s := by
      rintro (⟨id, z, hg, hc⟩ | ⟨B, hB, hc⟩)
      · by_cases hid : id = .unnamed u
        · subst hid
          rw [hg] at hlook_u; injection hlook_u with e; subst e
          rw [hvu_no] at hc; cases hc
        · have hg' : Ω_e.get? id = some z := by
            change (Ω_l.erase (.unnamed u)) id = some z
            rw [State.erase_apply]
            simp [hid, hg]
          exact hnoBor (Or.inl ⟨id, z, hg', hc⟩)
      · exact hnoBor (Or.inr ⟨B, by simp [State.pushAbsList, hB], hc⟩)
    have hlook'_u : Ω'_l (.unnamed u) = some v_u := by
      rw [State.update_apply_ne_root hupd_l hne_s, hlook_u]
    have habs'_l : Ω'_l.abs = Ω_l.abs := (State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_l) (Ω₂ := Ω_l) rfl hnotAbs hupd_l).2
    have hfreshAbs' : ∀ A ∈ As, Ω'_l.FreshAbsId A.absId := fun A hA ⟨B, hB, hid⟩ =>
      hfreshAbs A hA ⟨B, habs'_l ▸ hB, hid⟩
    have hΩ'_r_eq : Ω'_r = (Ω'_l.erase (.unnamed u)).pushAbsList As := by
      apply State.ext
      · intro id
        exact (congrArg (fun s : State => s id) h'_eq).symm
      · simp only [State.pushAbsList, State.erase_abs, habs'_l]; exact habs_u
    rw [hΩ'_r_eq]
    exact ⟨Ω'_l, Or.inr ⟨h_s, ℓ_s, v_s, hnotAbs, hlook_l, hnoBor_l, hupd_l⟩, StateRel.toAbs hlook'_u htoAbs hnodup hfreshAbs'⟩

private theorem endSharedLoan_not_insideAbs_comm_moveValue
  {h_mv : Hole} {u : Unnamed} {τ_mv : Ty} {Ω_l Ω_r Ω'_r : State}
  (hm : MoveValueRel h_mv u τ_mv Ω_l Ω_r)
  (hstep : IsZeroOrOneEndSharedLoanNotAbs Ω_r Ω'_r) :
  ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  rcases hstep with rfl | ⟨h_s, ℓ_s, v_s, hnotAbs, hlook, hnoBor, hupd⟩
  · exact ⟨Ω_l, Or.inl rfl, hm.toStateRel⟩
  · have hbot : ∀ vh, (Val.loanShr ℓ_s v_s).lookup vh = some (.bot τ_mv) →
        ∃ δ vh', vh = Hole.ValHole.prepend δ vh' ∧ δ.isBorrowed = Bool.true := by
      intro vh hl
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · nomatch hl
      · rw [Val.lookup_prepend] at hl
        cases δ <;> simp [Val.lookup] at hl
        exact ⟨.loanShr, vh', rfl, rfl⟩
    obtain ⟨Ω'_l, hlook_l, hupd_l, hm'⟩ := hm.step_pullback hlook hupd hbot rfl (Or.inr rfl)
    have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ_s := hm.not_containsBorrowShrRes hnoBor
    have hnotAbs_l : (h_s.replaceIdRoot (.unnamed u) h_mv).insideAbs = Bool.false := by
      obtain ⟨_, h_notAbs, _⟩ := hm
      rw [Hole.insideAbs_replaceIdRoot h_notAbs, hnotAbs]
    exact ⟨Ω'_l, Or.inr ⟨h_s.replaceIdRoot (.unnamed u) h_mv, ℓ_s, v_s, hnotAbs_l, hlook_l, hnoBor_l, hupd_l⟩, hm'.toStateRel⟩

private theorem endSharedLoan_not_insideAbs_comm_freshMutLoan
  {h_m : Hole} {ℓ_m : Loan} {τ_m : Ty} {u : Unnamed} {Ω_l Ω_r Ω'_r : State}
  (hm : FreshMutLoanRel h_m ℓ_m τ_m u Ω_l Ω_r)
  (hstep : IsZeroOrOneEndSharedLoanNotAbs Ω_r Ω'_r) :
  ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  rcases hstep with rfl | ⟨h_s, ℓ_s, v_s, hnotAbs, hlook, hnoBor, hupd⟩
  · exact ⟨Ω_l, Or.inl rfl, hm.toStateRel⟩
  · have hne_u : h_s ≠ .id (.unnamed u) := by
      intro hEq; subst hEq; obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := hm
      simp [State.lookup] at hlook
    have hlm_guard : ∀ vh, (Val.loanShr ℓ_s v_s).lookup vh = some (.loanMut ℓ_m τ_m) →
        vh ≠ .here ∧ ∃ vh', vh = Hole.ValHole.prepend .loanShr vh' := by
      intro vh hl
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · nomatch hl
      · rw [Val.lookup_prepend] at hl
        cases δ <;> simp [Val.lookup] at hl
        exact And.intro (by cases vh' <;> intro contra <;> injection contra) ⟨vh', rfl⟩
    have hno_lm : v_s.containsLoan ℓ_m = Bool.false := by
      obtain ⟨hnotSV, _, hfreshL, v_m, Ω₁, hlook_m, hupd_m, _, _, hEq⟩ := hm
      by_cases hroot : h_s.root = .id (.unnamed u)
      · obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h_s
        rw [hroot, Hole.ofRoot] at h_eq
        have hl := hlook
        have hset : (Ω₁.set (.unnamed u) (Val.borrowMut ℓ_m v_m)).lookup (.id (.unnamed u)) = some (Val.borrowMut ℓ_m v_m) :=
          State.set_self Ω₁ (.unnamed u) (Val.borrowMut ℓ_m v_m)
        rw [h_eq, hEq, State.lookup_append hset] at hl
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · exact False.elim (hne_u h_eq)
        · rw [Val.lookup_prepend] at hl
          cases δ <;> simp [Val.lookup] at hl
          have hc := hfreshL.containsLoan_false_of_lookup (h := h_m.append vh') (by rw [State.lookup_append hlook_m vh']; exact hl)
          simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc; exact hc.2
      · have hdisj : h_s.Disjoint (.id (.unnamed u)) := Hole.disjoint_of_ne_root hroot
        have hl := hlook
        rw [hEq, State.lookup_set_ne_root Ω₁ (Val.borrowMut ℓ_m v_m) hroot] at hl
        rcases Hole.trichotomy_of_lookup_isAtomic (State.lookup_of_update hupd_m) (Val.isAtomic_loanMut ℓ_m) hl with ⟨vh, heq⟩ | hd
        · exfalso
          have hlook_m' := State.lookup_of_update hupd_m
          have hl' : Ω₁.lookup (h_s.append vh) = (Val.loanShr ℓ_s v_s).lookup vh := State.lookup_append hl vh
          rw [← heq] at hl'
          rw [hlook_m'] at hl'
          have hl'' : (Val.loanShr ℓ_s v_s).lookup vh = some (.loanMut ℓ_m τ_m) := hl'.symm
          obtain ⟨_, ⟨vh', rfl⟩⟩ := hlm_guard vh hl''
          rw [heq, Hole.append_prepend, Hole.insideSharedValue_step_loanShr_append] at hnotSV
          cases hnotSV
        · have hlook_l : Ω_l.lookup h_s = some (.loanShr ℓ_s v_s) := by
            rw [State.lookup_of_update_disjoint hd hupd_m] at hl
            exact hl
          have hc := hfreshL.containsLoan_false_of_lookup hlook_l
          simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc; exact hc.2
    obtain ⟨Ω'_l, hlook_l, hupd_l, hm'⟩ := hm.step_pullback hlook hupd hne_u hlm_guard rfl hno_lm
    have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ_s := hm.not_containsBorrowShrRes hnoBor
    have hnotAbs_l : (h_s.unwrapIdBorrowMut (.unnamed u) h_m).insideAbs = Bool.false := by
      obtain ⟨_, h_notAbs, _⟩ := hm
      rw [Hole.insideAbs_unwrapIdBorrowMut h_notAbs, hnotAbs]
    exact ⟨Ω'_l, Or.inr ⟨h_s.unwrapIdBorrowMut (.unnamed u) h_m, ℓ_s, v_s, hnotAbs_l, hlook_l, hnoBor_l, hupd_l⟩, hm'.toStateRel⟩
private theorem endSharedLoan_not_insideAbs_comm_freshSharedLoan
  {Ω_l Ω_r Ω'_r : State} {h : Hole} {v : Val} {ℓ : Loan}
  (hlook : Ω_l.lookup h = some v)
  (hfreshLoan : Ω_l.FreshLoan ℓ)
  (hupd : Ω_l.update h (.loanShr ℓ v) = some Ω_r)
  (hnotLoanShr : ∀ ℓ₀ w, v ≠ .loanShr ℓ₀ w)
  (huniq : h.UniqueAbsIn Ω_l)
  (hstep : IsZeroOrOneEndSharedLoanNotAbs Ω_r Ω'_r) :
  ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  rcases hstep with rfl | ⟨h_s, ℓ_s, v_s, hnotAbs_s, hlook_s, hnoBor_s, hupd_s⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRel.freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq⟩
  · by_cases heq : h_s = h
    · cases heq
      have hlook_s' := State.lookup_of_update hupd
      rw [hlook_s'] at hlook_s
      injection hlook_s with heq'
      injection heq' with _ hvs_eq
      subst hvs_eq
      have hupd'_s : Ω_r.update h v = some Ω_l := by
        rw [State.update_idem hupd]
        exact State.update_self_of_lookup_uniqueAbsIn huniq hlook
      rw [hupd'_s] at hupd_s; injection hupd_s with heq_O; subst heq_O
      exact ⟨Ω_l, Or.inl rfl, StateRel.refl Ω_l⟩
    · by_cases hp : h_s.IsPrefixOf h
      · obtain ⟨vh, h_eq⟩ := Hole.isPrefixOf_iff_append.mp hp
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at h_eq; exact False.elim (heq h_eq.symm)
        · have hl := State.lookup_of_update hupd
          rw [h_eq, State.lookup_append hlook_s, Val.lookup_prepend] at hl
          cases δ <;> simp [Val.lookup] at hl
          obtain ⟨v'_s, hv_upd, hv_look⟩ := Val.update_lookup_self v_s vh' hl v
          have hw_upd : (Val.loanShr ℓ_s v_s).update (Hole.ValHole.prepend .loanShr vh') v = some (.loanShr ℓ_s v'_s) := by
            rw [Val.update_prepend]
            simp [Val.update, hv_upd]
          have hupd'_l_eq : Ω_r.update h v = Ω_r.update h_s (.loanShr ℓ_s v'_s) := by
            rw [h_eq]
            exact State.update_append hlook_s _ hw_upd
          have hupd'_l : Ω_r.update h v = some Ω_l := by
            rw [State.update_idem hupd]
            exact State.update_self_of_lookup_uniqueAbsIn huniq hlook
          have hupd_l_hs : Ω_r.update h_s (.loanShr ℓ_s v'_s) = some Ω_l := by
            rw [← hupd'_l_eq]; exact hupd'_l
          have hlook_l_hs : Ω_l.lookup h_s = some (.loanShr ℓ_s v'_s) :=
            State.lookup_of_update hupd_l_hs
          obtain ⟨Ω'_l, hupd_l, hlook_l_s⟩ := State.update_lookup_self hlook_l_hs v'_s
          have hupd_l_full : Ω'_l.update (h_s.append vh') (.loanShr ℓ v) = some Ω'_r := by
            have h_eq2 : Ω'_l.update (h_s.append vh') (.loanShr ℓ v) = Ω'_l.update h_s v_s := by
              have hv_upd2 : v'_s.update vh' (.loanShr ℓ v) = some v_s := by
                rw [Val.update_idem hv_upd, Val.update_self_of_lookup hl]
              exact State.update_append hlook_l_s vh' hv_upd2
            rw [h_eq2]
            have h_eq3 : Ω'_l.update h_s v_s = Ω_l.update h_s v_s := State.update_idem hupd_l v_s
            rw [h_eq3]
            have h_eq4 : Ω_l.update h_s v_s = Ω_r.update h_s v_s := State.update_idem hupd_l_hs v_s
            rw [h_eq4]
            exact hupd_s
          have hnotAbs_l : (h_s.append vh').insideAbs = Bool.false := by
            have hc : (h_s.append vh').insideAbs = h_s.insideAbs := by
              clear hupd_l hlook_l_hs hl hlook_s hupd_s hlook h_eq hv_upd hv_look hw_upd hupd_l_full
              induction vh' with
              | here => rfl
              | step vh'' δ ih => exact ih
            rw [hc]
            exact hnotAbs_s
          have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ_s := by
            have hc : (Val.loanShr ℓ v).containsBorrowShrRes ℓ_s = Bool.false :=
              Val.containsBorrowShrRes_false_of_lookup_not (State.lookup_of_update hupd) hnoBor_s
            exact State.not_containsBorrowShrRes_of_update_any hupd'_l hnoBor_s (by simp [Val.containsBorrowShrRes] at hc; exact hc)
          have hlook_l_s' : Ω'_l.lookup (h_s.append vh') = some v := by
            rw [State.lookup_append hlook_l_s vh']
            exact hv_look
          have hfreshLoan' : Ω'_l.FreshLoan ℓ := by
            have hvs_no : v'_s.containsLoan ℓ = Bool.false := by
              have hc := hfreshLoan.containsLoan_false_of_lookup (h := h_s) hlook_l_hs
              simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc; exact hc.2
            exact State.FreshLoan.of_update hfreshLoan hupd_l hvs_no
          have huniq' : (h_s.append vh').UniqueAbsIn Ω'_l := by
            rw [Hole.UniqueAbsIn, Hole.absId?_eq_none_of_insideAbs_false hnotAbs_l]
            exact trivial
          exact ⟨Ω'_l, Or.inr ⟨h_s, ℓ_s, v'_s, hnotAbs_s, hlook_l_hs, hnoBor_l, hupd_l⟩,
            StateRel.freshSharedLoan hlook_l_s' hfreshLoan' hupd_l_full hnotLoanShr huniq'⟩
      · by_cases hp' : h.IsPrefixOf h_s
        · obtain ⟨vh, h_eq⟩ := Hole.isPrefixOf_iff_append.mp hp'
          rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
          · simp [Hole.append] at h_eq; exact False.elim (heq h_eq)
          · have hl_s := hlook_s
            rw [h_eq, State.lookup_append (State.lookup_of_update hupd), Val.lookup_prepend] at hl_s
            cases δ <;> simp [Val.lookup] at hl_s
            obtain ⟨v'_s, hv_upd, hv_look⟩ := Val.update_lookup_self v vh' hl_s v_s
            have hupd_l_eq : Ω_l.update (h.append vh') v_s = Ω_l.update h v'_s :=
              State.update_append hlook vh' hv_upd
            have hupd_r_eq : Ω_r.update h_s v_s = Ω_r.update h (.loanShr ℓ v'_s) := by
              rw [h_eq]
              have hv_upd_r : (Val.loanShr ℓ v).update (Hole.ValHole.prepend .loanShr vh') v_s = some (.loanShr ℓ v'_s) := by
                rw [Val.update_prepend]
                simp [Val.update, hv_upd]
              exact State.update_append (State.lookup_of_update hupd) _ hv_upd_r
            obtain ⟨Ω'_l, hupd_l, hlook_l'⟩ := State.update_lookup_self hlook v'_s
            have hupd_l_full : Ω_l.update (h.append vh') v_s = some Ω'_l := by
              rw [hupd_l_eq, hupd_l]
            have hnotAbs_l : (h.append vh').insideAbs = Bool.false := by
              have hc : ∀ vh, (h.append vh).insideAbs = h.insideAbs := by
                intro vh
                clear hupd_l hlook_l' hl_s hlook_s hupd_s hlook hupd_l_full
                induction vh with
                | here => rfl
                | step vh'' δ' ih => exact ih
              rw [hc, ← hc (Hole.ValHole.prepend ValStep.loanShr vh'), ← h_eq]
              exact hnotAbs_s
            have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ_s := by
              have hupd_inv : Ω_r.update h v = some Ω_l := by
                rw [State.update_idem hupd]
                exact State.update_self_of_lookup_uniqueAbsIn huniq hlook
              have hc : (Val.loanShr ℓ v).containsBorrowShrRes ℓ_s = Bool.false :=
                Val.containsBorrowShrRes_false_of_lookup_not (State.lookup_of_update hupd) hnoBor_s
              have hc' : v.containsBorrowShrRes ℓ_s = Bool.false := by
                simp [Val.containsBorrowShrRes] at hc; exact hc
              exact State.not_containsBorrowShrRes_of_update_any hupd_inv hnoBor_s hc'
            have hlook_l_s' : Ω'_l.lookup (h.append vh') = some v_s := by
              rw [State.lookup_append hlook_l' vh']
              exact hv_look
            have hfreshLoan' : Ω'_l.FreshLoan ℓ := by
              have hvs_no : v_s.containsLoan ℓ = Bool.false := by
                have hl_s' : Ω_l.lookup (h.append vh') = some (Val.loanShr ℓ_s v_s) := by
                  rw [State.lookup_append hlook vh']; exact hl_s
                have hc := hfreshLoan.containsLoan_false_of_lookup hl_s'
                simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc; exact hc.2
              exact State.FreshLoan.of_update hfreshLoan hupd_l_full hvs_no
            have hnotLoanShr' : ∀ ℓ₀ w, v'_s ≠ .loanShr ℓ₀ w := by
              intro ℓ₀ w heq
              rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ_inner, vh'', rfl⟩
              · simp only [Val.update, Option.some.injEq] at hv_upd; subst hv_upd
                simp only [Val.lookup, Option.some.injEq] at hl_s; subst hl_s
                exact hnotLoanShr _ _ rfl
              · rw [Val.update_prepend] at hv_upd
                have map_eq_some : ∀ {α β} {f : α → β} {o : Option α} {y}, Option.map f o = some y → ∃ x, o = some x ∧ f x = y := by
                  intro _ _ _ o _ h
                  cases o
                  · contradiction
                  · exact ⟨_, rfl, Option.some.inj h⟩
                cases δ_inner <;> cases v <;> simp only [Val.update, Option.bind] at hv_upd
                all_goals {
                  try cases hv_upd
                  try obtain ⟨_, ⟨_, _, rfl⟩, rfl⟩ := hv_upd
                  try subst hv_upd
                  try cases heq
                  try {
                    rcases map_eq_some hv_upd with ⟨v₀', h_upd_v, h_upd_eq⟩
                    cases h_upd_eq
                  }
                  try exact hnotLoanShr _ _ rfl
                }
            have hupd'_s : Ω'_l.update h (.loanShr ℓ v'_s) = some Ω'_r := by
              rw [State.update_idem hupd] at hupd_r_eq
              have hc : Ω'_l.update h (.loanShr ℓ v'_s) = Ω_l.update h (.loanShr ℓ v'_s) :=
                State.update_idem hupd_l _
              rw [hc, ← hupd_r_eq, hupd_s]
            have huniq' : h.UniqueAbsIn Ω'_l := huniq.of_update hupd_l_full
            have hlook_l_hs' : Ω_l.lookup (h.append vh') = some (.loanShr ℓ_s v_s) := by
              rw [State.lookup_append hlook vh']; exact hl_s
            exact ⟨Ω'_l, Or.inr ⟨h.append vh', ℓ_s, v_s, hnotAbs_l, hlook_l_hs', hnoBor_l, hupd_l_full⟩,
              StateRel.freshSharedLoan hlook_l' hfreshLoan' hupd'_s hnotLoanShr' huniq'⟩
        · have hdisj : h_s.Disjoint h := ⟨hp, hp'⟩
          have hlook_l : Ω_l.lookup h_s = some (.loanShr ℓ_s v_s) := by
            rwa [State.lookup_of_update_disjoint hdisj.symm hupd] at hlook_s
          obtain ⟨Ω_mid, hupd_s_l, _⟩ := State.update_lookup_self hlook_l v_s
          obtain ⟨Ω'_r_eq, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj.symm hupd hupd_s_l
          have heq : Ω'_r_eq = Ω'_r := by rw [hupd_s] at hc₁; injection hc₁ with h_eq; exact h_eq.symm
          subst heq
          have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ_s := by
            have hupd_inv : Ω_r.update h v = some Ω_l := by
              rw [State.update_idem hupd]
              exact State.update_self_of_lookup_uniqueAbsIn huniq hlook
            have hc : (Val.loanShr ℓ v).containsBorrowShrRes ℓ_s = Bool.false :=
              Val.containsBorrowShrRes_false_of_lookup_not (State.lookup_of_update hupd) hnoBor_s
            have hc' : v.containsBorrowShrRes ℓ_s = Bool.false := by
              simp [Val.containsBorrowShrRes] at hc; exact hc
            exact State.not_containsBorrowShrRes_of_update_any hupd_inv hnoBor_s hc'
          have hfreshLoan_mid : Ω_mid.FreshLoan ℓ := by
            have hvs_bs : v_s.containsLoan ℓ = Bool.false := by
              have hc := hfreshLoan.containsLoan_false_of_lookup hlook_l
              simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc
              exact hc.2
            exact State.FreshLoan.of_update hfreshLoan hupd_s_l hvs_bs
          have hlook_m : Ω_mid.lookup h = some v := by
            rw [State.lookup_of_update_disjoint hdisj hupd_s_l, hlook]
          have huniq_m : h.UniqueAbsIn Ω_mid := huniq.of_update hupd_s_l
          exact ⟨Ω_mid, Or.inr ⟨h_s, ℓ_s, v_s, hnotAbs_s, hlook_l, hnoBor_l, hupd_s_l⟩, StateRel.freshSharedLoan hlook_m hfreshLoan_mid hc₂ hnotLoanShr huniq_m⟩
private theorem endSharedLoan_not_insideAbs_comm_freshSharedBorrow
  {Ω_l Ω'_r : State} {h₀ : Hole} {ℓ₀ : Loan} {v₀ : Val} {u : Unnamed}
  (hlook₀ : Ω_l.lookup h₀ = some (.loanShr ℓ₀ v₀))
  (hfreshAnon : Ω_l (.unnamed u) = Option.none)
  (hstep : IsZeroOrOneEndSharedLoanNotAbs (Ω_l.set (.unnamed u) (.borrowShr ℓ₀)) Ω'_r) :
  ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  let Ω_r := Ω_l.set (.unnamed u) (.borrowShr ℓ₀)
  rcases hstep with rfl | ⟨h_s, ℓ_s, v_s, hnotAbs, hlook, hnoBor, hupd⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRel.freshSharedBorrow hlook₀ hfreshAnon⟩
  · have hne_ℓ : ℓ_s ≠ ℓ₀ := by
      intro heq
      subst heq
      exact hnoBor (Or.inl ⟨.unnamed u, .borrowShr ℓ_s, State.set_self Ω_l (.unnamed u) (.borrowShr ℓ_s), by simp [Val.containsBorrowShrRes]⟩)
    have hne_root : h_s.root ≠ .id (.unnamed u) := by
      intro h_eq
      obtain ⟨vh, heq⟩ := Hole.exists_root_append h_s
      have hset_look : Ω_r.lookup (.id (.unnamed u)) = some (.borrowShr ℓ₀) := State.set_self Ω_l (.unnamed u) (.borrowShr ℓ₀)
      rw [heq, h_eq, Hole.ofRoot, State.lookup_append hset_look] at hlook
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · cases hlook
      · rw [Val.lookup_prepend] at hlook
        cases δ <;> simp [Val.lookup] at hlook
    rw [State.update_set_ne_root Ω_l (.borrowShr ℓ₀) v_s hne_root, Option.map_eq_some_iff] at hupd
    obtain ⟨Ω'_l, hupd_l, h'_eq⟩ := hupd
    have hlook_l : Ω_l.lookup h_s = some (.loanShr ℓ_s v_s) := by
      rwa [State.lookup_set_ne_root _ _ hne_root] at hlook
    have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ_s := by
      rintro (⟨id, w, hg, hc⟩ | ⟨B, hB, hc⟩)
      · by_cases heq : id = .unnamed u
        · subst heq
          rw [hg] at hfreshAnon; cases hfreshAnon
        · exact hnoBor (Or.inl ⟨id, w, by rw [State.set_ne Ω_l (.borrowShr ℓ₀) heq, hg], hc⟩)
      · exact hnoBor (Or.inr ⟨B, hB, hc⟩)
    have hlook'_₀ : ∃ h'₀ v'₀, Ω'_l.lookup h'₀ = some (.loanShr ℓ₀ v'₀) := by
      by_cases hp : h₀.IsPrefixOf h_s
      · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp only [Hole.append] at hlook_l; rw [hlook_l] at hlook₀; injection hlook₀ with heq; injection heq with heq2; cases heq2; cases hne_ℓ rfl
        · obtain ⟨w_l, hw_upd, hupd_hl⟩ := State.update_append_inv hlook₀ (Hole.ValHole.prepend δ vh') hupd_l
          have hl := hlook_l
          rw [State.lookup_append hlook₀, Val.lookup_prepend] at hl
          cases δ <;> simp [Val.lookup] at hl
          rw [Val.update_prepend] at hw_upd
          simp at hw_upd
          rcases hw_upd with ⟨v'₀, _, rfl⟩
          exact ⟨h₀, v'₀, State.lookup_of_update hupd_hl⟩
      · by_cases hp_s : h_s.IsPrefixOf h₀
        · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp_s
          rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
          · simp only [Hole.append] at hlook₀; rw [hlook₀] at hlook_l; injection hlook_l with heq; injection heq with heq2; cases heq2; cases hne_ℓ rfl
          · have hl := hlook₀
            rw [State.lookup_append hlook_l, Val.lookup_prepend] at hl
            cases δ <;> simp [Val.lookup] at hl
            have hlook'_₀ : Ω'_l.lookup (h_s.append vh') = some (.loanShr ℓ₀ v₀) := by
              rw [State.lookup_append (State.lookup_of_update hupd_l)]; exact hl
            exact ⟨h_s.append vh', v₀, hlook'_₀⟩
        · have hdisj : h₀.Disjoint h_s := ⟨hp, hp_s⟩
          exact ⟨h₀, v₀, by rw [State.lookup_of_update_disjoint hdisj.symm hupd_l, hlook₀]⟩
    obtain ⟨h'₀, v'₀, hlook'₀_eq⟩ := hlook'_₀
    exact ⟨Ω'_l, Or.inr ⟨h_s, ℓ_s, v_s, hnotAbs, hlook_l, hnoBor_l, hupd_l⟩, by
      rw [← h'_eq]
      exact StateRel.freshSharedBorrow hlook'₀_eq (by rw [State.update_apply_ne_root hupd_l hne_root, hfreshAnon])⟩
private theorem endSharedLoan_not_insideAbs_comm_anonValue
  {Ω_l Ω'_r : State} {u : Unnamed} {v_anon : Val}
  (hfreshAnon : Ω_l (.unnamed u) = Option.none)
  (hclear : v_anon.isAnonClearable = true)
  (hstep : IsZeroOrOneEndSharedLoanNotAbs (Ω_l.set (.unnamed u) v_anon) Ω'_r) :
  ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  let Ω_r := Ω_l.set (.unnamed u) v_anon
  rcases hstep with rfl | ⟨h_s, ℓ_s, v_s, hnotAbs, hlook, hnoBor, hupd⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRel.anonValue hfreshAnon hclear⟩
  · have hne_root : h_s.root ≠ .id (.unnamed u) :=
      State.root_ne_unnamed_of_lookup_containsLoan hclear ℓ_s hlook (by simp [Val.containsLoan])
    rw [State.update_set_ne_root Ω_l v_anon v_s hne_root, Option.map_eq_some_iff] at hupd
    obtain ⟨Ω'_l, hupd_l, h'_eq⟩ := hupd
    have hlook_l : Ω_l.lookup h_s = some (.loanShr ℓ_s v_s) := by
      rwa [State.lookup_set_ne_root _ _ hne_root] at hlook
    have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ_s := by
      rintro (⟨id, w, hg, hc⟩ | ⟨B, hB, hc⟩)
      · by_cases heq : id = .unnamed u
        · subst heq
          rw [hg] at hfreshAnon; cases hfreshAnon
        · exact hnoBor (Or.inl ⟨id, w, by rw [State.set_ne Ω_l v_anon heq, hg], hc⟩)
      · exact hnoBor (Or.inr ⟨B, hB, hc⟩)
    exact ⟨Ω'_l, Or.inr ⟨h_s, ℓ_s, v_s, hnotAbs, hlook_l, hnoBor_l, hupd_l⟩, by
      rw [← h'_eq]
      exact StateRel.anonValue (by rw [State.update_apply_ne_root hupd_l hne_root, hfreshAnon]) hclear⟩

private theorem endSharedLoan_not_insideAbs_comm_substLoan
    {Ω_l Ω'_r : State} {ℓ_new ℓ_old : Loan}
    (hfresh_new : Ω_l.FreshLoan ℓ_new)
    (hvalid_old : Ω_l.ValidSubstLoan ℓ_old)
    (hstep : IsZeroOrOneEndSharedLoanNotAbs (Ω_l.substLoan ℓ_new ℓ_old) Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  sorry

end LeanDev.LLBCSharp

