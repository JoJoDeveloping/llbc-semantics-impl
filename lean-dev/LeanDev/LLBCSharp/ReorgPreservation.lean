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
    satisfying `StateRel Ω Ω'` (via `StateRel.refl` when `h.insideAbs = false`, and
    `StateRel.absPerm` with `List.Perm.refl` when `h.insideAbs = true`). -/
theorem StateRel.of_update_self {Ω Ω' : State} {h : Hole} {v : Val}
    (hlook : Ω.lookup h = some v) (hupd : Ω.update h v = some Ω') :
    StateRel Ω Ω' := by
  cases hin : h.insideAbs
  · have hEq : Ω.update h v = some Ω := State.update_self_of_lookup_not_insideAbs hin hlook
    rw [hEq] at hupd
    injection hupd with hEq'
    subst hEq'
    exact StateRel.refl Ω
  · obtain ⟨absId, idx, vh, rfl⟩ := Hole.exists_abs_append_of_insideAbs_true hin
    cases hlook₀ : Ω.lookup (.abs absId idx) with
    | none =>
      rw [State.lookup_append_none hlook₀] at hlook
      contradiction
    | some v₀ =>
      rw [State.lookup_append hlook₀] at hlook
      have hv₀ : v₀.update vh v = some v₀ := Val.update_self_of_lookup hlook
      rw [State.update_append hlook₀ vh hv₀] at hupd
      simp only [State.lookup] at hlook₀
      simp only [State.update] at hupd
      cases hA : Ω.findAbs? absId with
      | none => simp [hA] at hlook₀
      | some A =>
        simp only [hA] at hlook₀ hupd
        have hlt : idx < A.vals.length := (List.getElem?_eq_some_iff.mp hlook₀).1
        simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd
        have hset : A.vals.set idx v₀ = A.vals := List.set_eq_self_of_getElem? hlook₀
        rw [hset] at hupd
        subst hupd
        have hId : A.absId = absId := by
          simp only [State.findAbs?] at hA
          exact eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == absId) hA)
        rw [← hId]
        exact StateRel.absPerm (hId ▸ hA) (List.Perm.refl A.vals)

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

theorem FreshAbsId.of_update {Ω Ω' : State} {h : Hole} {w : Val} {absId : AbsId}
    (hfresh : Ω.FreshAbsId absId) (hupd : Ω.update h w = some Ω') :
    Ω'.FreshAbsId absId := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [update, Option.some.injEq] at hupd
    subst hupd; exact hfresh
  | abs absId₀ idx =>
    simp only [update] at hupd
    cases hfind : Ω.findAbs? absId₀ with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      simp only [Option.some.injEq] at hupd
      subst hupd
      exact FreshAbsId.updateAbsVals.mpr hfresh
  | step h δ ih =>
    cases δ <;> simp only [update] at hupd <;> split at hupd <;> try contradiction
    all_goals exact ih hupd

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

theorem ToAbs.canEnd_eq_true {v : Val} {As : List RegionAbs}
    (h : ToAbs v As) {A : RegionAbs} (hA : A ∈ As) :
    A.canEnd = Bool.true := by
  induction h with
  | empty _ => nomatch hA
  | plain _ _ _ | sharedBorrow _ _ _ | sharedLoan _ _ _ _ | mutLoan _ _ _ _ | mutBorrow _ _ _ _ _ _ =>
    simp only [List.mem_singleton] at hA
    subst hA; rfl
  | sumLeft _ ih | sumRight _ ih => exact ih hA
  | pair _ _ _ ih_l ih_r =>
    rcases List.mem_append.mp hA with hl | hr
    · exact ih_l hl
    · exact ih_r hr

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
  | mutBorrow _ _ _ _ _ _ ih =>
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
  | mutBorrow _ _ _ _ _ _ ih =>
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
  | mutBorrow _ _ _ _ _ _ ih =>
    simp only [List.mem_singleton, exists_eq_left, RegionAbs.containsBorrowShrRes,
      List.any_cons, Val.containsBorrowShrRes, Bool.false_or, ← ih]
    simp only [List.any_eq_true, List.mem_flatMap]
    constructor
    · rintro ⟨w, ⟨B, hB, hw⟩, hcon⟩
      exact ⟨B, hB, w, hw, hcon⟩
    · rintro ⟨B, hB, w, hw, hcon_w⟩
      exact ⟨w, ⟨B, hB, hw⟩, hcon_w⟩

theorem MergeAbs.canEnd_and_regions {A₀ A₁ A : RegionAbs}
    (h : MergeAbs A₀ A₁ A) :
    A.canEnd = (A₀.canEnd && A₁.canEnd) ∧ A.regions = A₀.regions ++ A₁.regions := by
  induction h with
  | union _ _ _ => exact ⟨rfl, rfl⟩
  | mutCancel _ _ _ ih | sharedCancel _ _ _ ih => exact ih

theorem MergeAbs.vals_subset {A₀ A₁ A : RegionAbs}
    (h : MergeAbs A₀ A₁ A) {w : Val} (hw : w ∈ A.vals) :
    w ∈ A₀.vals ∨ w ∈ A₁.vals := by
  induction h with
  | union A₀ A₁ _ =>
    exact List.mem_append.mp hw
  | @mutCancel A₀ A₁ A ℓ τ τ' pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ ih =>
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
  | @mutCancel A₀ A₁ A ℓ' τ τ' pre₀ suf₀ pre₁ suf₁ hvals₀ _ _ ih =>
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
  | @mutCancel A₀ A₁ A ℓ' τ τ' pre₀ suf₀ pre₁ suf₁ hvals₀ _ _ ih =>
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
  | @mutCancel A₀ A₁ A ℓ' τ τ' pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ ih =>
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
      (hsize : v'.sizeof = τ.sizeof := by rfl) :
      ReleaseAbsValsMin bound Ω (.borrowMut ℓ v' :: vs) Ω'

theorem ReleaseAbsValsMin.to_releaseAbsVals {bound : Nat} {Ω Ω' : State} {vs : List Val}
    (h : ReleaseAbsValsMin bound Ω vs Ω') :
    ReleaseAbsVals Ω vs Ω' := by
  induction h with
  | nil Ω => exact .nil Ω
  | plain hplain _ ih => exact .plain hplain ih
  | sharedBorrow _ hfresh _ ih => exact .sharedBorrow hfresh ih
  | mutBorrow _ _ hfreshAnon hfreshSym _ hsize ih =>
    exact .mutBorrow hfreshAnon hfreshSym ih hsize

theorem ReleaseAbsValsMin.mono {b₁ b₂ : Nat} (hle : b₁ ≤ b₂) {Ω Ω' : State} {vs : List Val}
    (h : ReleaseAbsValsMin b₂ Ω vs Ω') :
    ReleaseAbsValsMin b₁ Ω vs Ω' := by
  induction h with
  | nil Ω => exact .nil Ω
  | plain hplain _ ih => exact .plain hplain ih
  | sharedBorrow hgt hfresh _ ih =>
    exact .sharedBorrow (Nat.lt_of_le_of_lt hle hgt) hfresh ih
  | mutBorrow hgtAnon hgtSym hfreshAnon hfreshSym _ hsize ih =>
    exact .mutBorrow (Nat.lt_of_le_of_lt hle hgtAnon) (Nat.lt_of_le_of_lt hle hgtSym)
      hfreshAnon hfreshSym ih hsize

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
  | @mutBorrow Ω₀ Ω₁ ℓ v' _ u σ τ hgtAnon _ _ _ _ _ ih =>
    have hne : id ≠ .unnamed u := Ident.ne_unnamed_of_unnamedId_le hid hgtAnon
    rw [ih, State.set_ne Ω₀ _ hne]

theorem ReleaseAbsValsMin.abs_eq {bound : Nat} {Ω Ω' : State} {vs : List Val}
    (h : ReleaseAbsValsMin bound Ω vs Ω') :
    Ω'.abs = Ω.abs := by
  induction h with
  | nil _ => rfl
  | plain _ _ ih => exact ih
  | sharedBorrow _ _ _ ih => exact ih
  | mutBorrow _ _ _ _ _ _ ih => exact ih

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
  | @mutBorrow _ _ ℓ v' _ u σ τ _ hgtSym _ _ _ _ ih =>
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
  | @mutBorrow Ω₀ Ω₁ ℓ v' vs u σ τ hgtAnon hgtSym hfreshAnon hfreshSym _ hsize ih =>
    have hne : Ident.unnamed u ≠ id := (Ident.ne_unnamed_of_unnamedId_le hid hgtAnon).symm
    have hfreshAnon' : (Ω₀.set id v₀) (.unnamed u) = none := by
      rw [State.set_ne Ω₀ v₀ hne, hfreshAnon]
    have hcon_false : v₀.containsSym σ = Bool.false :=
      Val.containsSym_false_of_maxSym_lt (Nat.lt_of_le_of_lt hsym hgtSym)
    have hfreshSym' : (Ω₀.set id v₀).FreshSym σ :=
      State.FreshSym.of_update (h := .id id) hfreshSym rfl hcon_false
    exact .mutBorrow hgtAnon hgtSym hfreshAnon' hfreshSym'
      (by simpa [State.set_set_comm Ω₀ v₀ (.borrowMut ℓ (.sym σ τ)) hne.symm] using ih) hsize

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
  | @mutBorrow Ω₀ Ω₁ ℓ v' vs u σ τ hgtAnon hgtSym hfreshAnon hfreshSym _ hsize ih =>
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
      (by simpa [State.erase_set_ne Ω₀ (.borrowMut ℓ (.sym σ τ)) hne] using ih) hsize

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
  | @mutBorrow Ω₀ _ ℓ v' _ u σ τ hgtAnon _ _ _ _ _ ih =>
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
  | @mutBorrow Ω₀ _ ℓ v' _ u σ τ hgtAnon hgtSym hfreshAnon hfreshSym _ hsize ih =>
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
    exact ⟨Ω'₁, hupd', .mutBorrow hgtAnon hgtSym hfreshAnon' hfreshSym' hrel' hsize⟩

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
  | @mutBorrow Ω₀ _ ℓ v' _ u σ τ hgtAnon hgtSym hfreshAnon hfreshSym _ hsize ih =>
    have hfreshSym' : ({ Ω₀ with abs := abs' } : State).FreshSym σ := by
      rintro (⟨id, w, hlook, hcon⟩ | hA)
      · exact hfreshSym (Or.inl ⟨id, w, hlook, hcon⟩)
      · exact hfreshSym (Or.inr (habs σ hgtSym hA))
    exact .mutBorrow hgtAnon hgtSym hfreshAnon hfreshSym' (ih habs) hsize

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
  | @mutBorrow Ω₀ Ω₁ ℓ v' vs u σ τ hfreshAnon hfreshSym _ hsize ih =>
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
        (hmin_set.mono hbound_le_b₁) hsize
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
    | mutBorrow hfreshAnon hfreshSym hrest' hsize =>
      exact .mutBorrow hfreshAnon hfreshSym (.plain hy hrest') hsize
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
    | @mutBorrow _ _ ℓ₂ v₂ _ u₂ σ₂ τ₂ hfreshAnon₂ hfreshSym₂ hrest' hsize₂ =>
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
      exact .mutBorrow hfreshAnon₂' hfreshSym₂' (.sharedBorrow hfresh₁' hrest') hsize₂
  | @mutBorrow _ _ ℓ₁ v₁ _ u₁ σ₁ τ₁ hfreshAnon₁ hfreshSym₁ hrest hsize₁ =>
    cases hrest with
    | plain hx hrest' =>
      exact .plain hx (.mutBorrow hfreshAnon₁ hfreshSym₁ hrest' hsize₁)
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
      exact .sharedBorrow hfresh₂' (.mutBorrow hfreshAnon₁' hfreshSym₁' hrest' hsize₁)
    | @mutBorrow _ _ ℓ₂ v₂ _ u₂ σ₂ τ₂ hfreshAnon₂ hfreshSym₂ hrest' hsize₂ =>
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
        (.mutBorrow hfreshAnon₁' hfreshSym₁' hrest' hsize₁) hsize₂

theorem ReleaseAbsVals.of_perm {Ω Ω' : State} {vs₁ vs₂ : List Val}
    (hperm : vs₁.Perm vs₂) (hrel : ReleaseAbsVals Ω vs₂ Ω') :
    ReleaseAbsVals Ω vs₁ Ω' := by
  induction hperm generalizing Ω with
  | nil => exact hrel
  | cons x _ ih =>
    cases hrel with
    | plain hplain hrest => exact .plain hplain (ih hrest)
    | sharedBorrow hfresh hrest => exact .sharedBorrow hfresh (ih hrest)
    | mutBorrow hfreshAnon hfreshSym hrest hsize =>
      exact .mutBorrow hfreshAnon hfreshSym (ih hrest) hsize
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
  | mutBorrow _ _ _ _ => exact Or.inr (Or.inr ⟨_, _, rfl⟩)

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
    | mutBorrow _ _ _ _ => simp [Val.hasNoLoansOrBorrows] at hplain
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
      | mutBorrow hfreshAnon hfreshSym hrest hsize =>
        obtain ⟨Ω_mid, h₁, h₂⟩ := ih.mp hrest
        exact ⟨Ω_mid, .mutBorrow hfreshAnon hfreshSym h₁ hsize, h₂⟩
    · rintro ⟨Ω_mid, h₁, h₂⟩
      cases h₁ with
      | plain hplain hrest =>
        exact .plain hplain (ih.mpr ⟨Ω_mid, hrest, h₂⟩)
      | sharedBorrow hfresh hrest =>
        exact .sharedBorrow hfresh (ih.mpr ⟨Ω_mid, hrest, h₂⟩)
      | mutBorrow hfreshAnon hfreshSym hrest hsize =>
        exact .mutBorrow hfreshAnon hfreshSym (ih.mpr ⟨Ω_mid, hrest, h₂⟩) hsize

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
      | mutBorrow hgtAnon hgtSym hfreshAnon hfreshSym hrest hsize =>
        obtain ⟨Ω_mid, h₁, h₂⟩ := ih.mp hrest
        exact ⟨Ω_mid, .mutBorrow hgtAnon hgtSym hfreshAnon hfreshSym h₁ hsize, h₂⟩
    · rintro ⟨Ω_mid, h₁, h₂⟩
      cases h₁ with
      | plain hplain hrest =>
        exact .plain hplain (ih.mpr ⟨Ω_mid, hrest, h₂⟩)
      | sharedBorrow hgt hfresh hrest =>
        exact .sharedBorrow hgt hfresh (ih.mpr ⟨Ω_mid, hrest, h₂⟩)
      | mutBorrow hgtAnon hgtSym hfreshAnon hfreshSym hrest hsize =>
        exact .mutBorrow hgtAnon hgtSym hfreshAnon hfreshSym (ih.mpr ⟨Ω_mid, hrest, h₂⟩) hsize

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
      | @mutBorrow _ _ _ _ _ u σ τ hgtAnon hgtSym hfreshAnon hfreshSym hrest hsize =>
        have hfreshAnon' : Ω (.unnamed u) = none :=
          (Ω.substLoan_eq_none_iff (.unnamed u) ℓ₁ ℓ₀).mp hfreshAnon
        have hfreshSym' : Ω.FreshSym σ :=
          State.FreshSym.substLoan_iff.mp hfreshSym
        have hsize' : v'.sizeof = τ.sizeof := by
          rwa [Val.sizeof_substLoan] at hsize
        have hset_eq : (Ω.substLoan ℓ₁ ℓ₀).set (.unnamed u)
              (.borrowMut (if ℓ == ℓ₀ then ℓ₁ else ℓ) (.sym σ τ)) =
            (Ω.set (.unnamed u) (.borrowMut ℓ (.sym σ τ))).substLoan ℓ₁ ℓ₀ := by
          rw [State.substLoan_set]; rfl
        rw [hset_eq] at hrest
        obtain ⟨Ω₁, hrel₁, hEq⟩ := ih hrest
        exact ⟨Ω₁, .mutBorrow hgtAnon hgtSym hfreshAnon' hfreshSym' hrel₁ hsize', hEq⟩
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
  | @mutBorrow _ _ ℓ v' _ u σ τ _ _ _ _ _ _ ih =>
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
  | @mutBorrow _ _ ℓ v' _ u σ τ _ _ _ _ _ _ ih =>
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
  | @mutBorrow _ _ ℓ v' _ u σ' τ _ hgt _ _ _ _ ih =>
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
  | @mutBorrow Ω₀ _ ℓ v' _ u σ₀ τ hgtAnon hgtSym hfreshAnon hfreshSym _ hsize ih =>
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
    exact ⟨Ω'_l, .mutBorrow hgtAnon hgtSym hfreshAnon_l hfreshSym_l hrel_l hsize, hupd_l⟩

/-- `Reorg.endAbstraction` commutes across `StateRel.toSymbolic` when `h.root.absId? ≠ some A.absId`. -/
theorem Reorg.endAbstraction_comm_toSymbolic_ne {Ω_l Ω_r Ω'_r : State} {h : Hole} {v : Val}
    {σ : SymId} {τ : Ty} {A : RegionAbs}
    (hlook : Ω_l.lookup h = some v)
    (hplain : v.isPlainVal = Bool.true)
    (hfresh : Ω_l.FreshSym σ)
    (hupd : Ω_l.update h (.sym σ τ) = some Ω_r)
    (hsize : v.sizeof = τ.sizeof)
    (hne : h.root.absId? ≠ some A.absId)
    (hA : Ω_r.findAbs? A.absId = some A)
    (hcanEnd : A.canEnd = Bool.true)
    (hrel_vals : ReleaseAbsVals (Ω_r.removeAbs A.absId) A.vals Ω'_r) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hA_l : Ω_l.findAbs? A.absId = some A := by
    rwa [State.findAbs?_of_update_ne_root_absId hne hupd] at hA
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
  refine ⟨Ω'_l, .endAbstraction (Or.inl rfl) hA_l hcanEnd hrel_l_min.to_releaseAbsVals, ?_⟩
  exact StateRel.trans (StateRel.toSymbolic hlook_l' hplain hfresh_l' hupd_l' hsize) hrel_min

/-- `Reorg.endAbstraction` commutes across `StateRel.moveValue`. -/
theorem Reorg.endAbstraction_comm_moveValue {Ω_l Ω₁ Ω'_r : State} {h : Hole} {v : Val}
    {u : Unnamed} {τ : Ty} {A : RegionAbs}
    (hlook : Ω_l.lookup h = some v)
    (hnoOuterLoan : v.hasOuterLoan = Bool.false)
    (hnotInShr : h.insideSharedValue = Bool.false)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hupd : Ω_l.update h (.bot τ) = some Ω₁)
    (hfresh : Ω₁ (.unnamed u) = Option.none)
    (hsize : v.sizeof = τ.sizeof)
    (hA : (Ω₁.set (.unnamed u) v).findAbs? A.absId = some A)
    (hcanEnd : A.canEnd = Bool.true)
    (hrel_vals : ReleaseAbsVals ((Ω₁.set (.unnamed u) v).removeAbs A.absId) A.vals Ω'_r) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hne : h.root.absId? ≠ some A.absId :=
    Hole.root_absId?_ne_some_of_not_insideAbs hnotInAbs A.absId
  have hA₁ : Ω₁.findAbs? A.absId = some A := hA
  have hA_l : Ω_l.findAbs? A.absId = some A := by
    rwa [State.findAbs?_of_update_ne_root_absId hne hupd] at hA₁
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
  refine ⟨Ω'_l, .endAbstraction (Or.inl rfl) hA_l hcanEnd hmin_l.to_releaseAbsVals, ?_⟩
  exact StateRel.trans
    (StateRel.moveValue hlook_l' hnoOuterLoan hnotInShr hnotInAbs hupd_l' hfresh_l' hsize)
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
    (hcanEnd : A.canEnd = Bool.true)
    (hrel_vals : ReleaseAbsVals (((Ω_l.erase (.unnamed u)).pushAbsList As).removeAbs A.absId) A.vals Ω'_r) :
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
  refine ⟨Ω'_l, .endAbstraction (Or.inl rfl) hA_l hcanEnd hmin_set.to_releaseAbsVals, ?_⟩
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
    (hA : (Ω_l.removeAbs A_clear.absId).findAbs? A.absId = some A)
    (hcanEnd : A.canEnd = Bool.true)
    (hrel_vals : ReleaseAbsVals ((Ω_l.removeAbs A_clear.absId).removeAbs A.absId) A.vals Ω'_r) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hne : A.absId ≠ A_clear.absId := by
    intro hEq
    rw [hEq, State.findAbs?_removeAbs_self] at hA
    contradiction
  have hA_l : Ω_l.findAbs? A.absId = some A := by
    rwa [State.findAbs?_removeAbs_ne Ω_l hne] at hA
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
  refine ⟨Ω'_l, .endAbstraction (Or.inl rfl) hA_l hcanEnd hmin_l.to_releaseAbsVals, ?_⟩
  have hstep := StateRel.clearAbs hA_clear' hempty
  rw [hrem_eq] at hstep
  exact StateRel.trans hstep hrel_min

/-- `Reorg.endAbstraction` commutes across `StateRel.anonValue`. -/
theorem Reorg.endAbstraction_comm_anonValue {Ω_l Ω'_r : State} {u : Unnamed} {v : Val}
    {A : RegionAbs}
    (hfreshAnon : Ω_l (.unnamed u) = Option.none)
    (hclear : v.isAnonClearable = Bool.true)
    (hA : (Ω_l.set (.unnamed u) v).findAbs? A.absId = some A)
    (hcanEnd : A.canEnd = Bool.true)
    (hrel_vals : ReleaseAbsVals ((Ω_l.set (.unnamed u) v).removeAbs A.absId) A.vals Ω'_r) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hA_l : Ω_l.findAbs? A.absId = some A := hA
  obtain ⟨Ω'_min, hmin, hrel_min⟩ :=
    ReleaseAbsVals.exists_min_rel hrel_vals u
  rw [State.removeAbs_set] at hmin
  obtain ⟨Ω'_l, hmin_l, rfl⟩ :=
    hmin.pullback_set hfreshAnon (Nat.le_refl u)
  have hfresh'_l : Ω'_l (.unnamed u) = Option.none := by
    rw [hmin_l.apply_le_bound (id := .unnamed u) (Nat.le_refl u)]
    exact hfreshAnon
  refine ⟨Ω'_l, .endAbstraction (Or.inl rfl) hA_l hcanEnd hmin_l.to_releaseAbsVals, ?_⟩
  exact StateRel.trans (StateRel.anonValue hfresh'_l hclear) hrel_min

/-- `Reorg.endAbstraction` commutes across `StateRel.absClearValue`. -/
theorem Reorg.endAbstraction_comm_absClearValue {Ω_l Ω'_r : State} {A_clear A : RegionAbs}
    {v : Val} {pre suf : List Val}
    (hA_clear : Ω_l.findAbs? A_clear.absId = some A_clear)
    (hplain : v.hasNoLoansOrBorrows = Bool.true)
    (hvals : A_clear.vals = pre ++ [v] ++ suf)
    (hA : (Ω_l.updateAbsVals A_clear.absId (pre ++ suf)).findAbs? A.absId = some A)
    (hcanEnd : A.canEnd = Bool.true)
    (hrel_vals : ReleaseAbsVals ((Ω_l.updateAbsVals A_clear.absId (pre ++ suf)).removeAbs A.absId) A.vals Ω'_r) :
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
    have hcanEnd_clear : A_clear.canEnd = Bool.true := by
      rw [hA_eq] at hcanEnd
      exact hcanEnd
    have hrel_vals_l : ReleaseAbsVals (Ω_l.removeAbs A_clear.absId) A_clear.vals Ω'_r := by
      rw [hvals]
      exact (ReleaseAbsVals.insert_plain_iff hplain).mpr hrel_vals
    exact ⟨Ω'_r, .endAbstraction (Or.inl rfl) hA_clear hcanEnd_clear hrel_vals_l, .refl Ω'_r⟩
  · have hA_l : Ω_l.findAbs? A.absId = some A := by
      rwa [State.findAbs?_updateAbsVals_ne Ω_l hEq_id] at hA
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
    refine ⟨Ω'_l, .endAbstraction (Or.inl rfl) hA_l hcanEnd hmin_l.to_releaseAbsVals, ?_⟩
    have hstep := StateRel.absClearValue hA_clear' hplain hvals
    rw [hupd_eq] at hstep
    exact StateRel.trans hstep hrel_min

/-- `Reorg.endAbstraction` commutes across `StateRel.absPerm`. -/
theorem Reorg.endAbstraction_comm_absPerm {Ω_l Ω'_r : State} {A_perm A : RegionAbs}
    {vals' : List Val}
    (hA_perm : Ω_l.findAbs? A_perm.absId = some A_perm)
    (hperm : A_perm.vals.Perm vals')
    (hA : (Ω_l.updateAbsVals A_perm.absId vals').findAbs? A.absId = some A)
    (hcanEnd : A.canEnd = Bool.true)
    (hrel_vals : ReleaseAbsVals ((Ω_l.updateAbsVals A_perm.absId vals').removeAbs A.absId) A.vals Ω'_r) :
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
    have hcanEnd_perm : A_perm.canEnd = Bool.true := by
      rw [hA_eq] at hcanEnd
      exact hcanEnd
    have hrel_vals_l : ReleaseAbsVals (Ω_l.removeAbs A_perm.absId) A_perm.vals Ω'_r :=
      hrel_vals.of_perm hperm
    exact ⟨Ω'_r, .endAbstraction (Or.inl rfl) hA_perm hcanEnd_perm hrel_vals_l, .refl Ω'_r⟩
  · have hA_l : Ω_l.findAbs? A.absId = some A := by
      rwa [State.findAbs?_updateAbsVals_ne Ω_l hEq_id] at hA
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
    refine ⟨Ω'_l, .endAbstraction (Or.inl rfl) hA_l hcanEnd hmin_l.to_releaseAbsVals, ?_⟩
    have hstep := StateRel.absPerm hA_perm' hperm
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
    (hupd : Ω_r.update h v = some Ω'_r) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r :=
  ⟨Ω_l, .none Ω_l, StateRel.trans hrel (StateRel.absEndSharedLoan hinAbs hlook hnoBor hupd)⟩

/-- `Reorg.endSharedLoan` commutes across `StateRel.anonValue`. -/
theorem Reorg.endSharedLoan_comm_anonValue {Ω_l Ω'_r : State} {u : Unnamed} {v_anon : Val}
    {h : Hole} {ℓ : Loan} {v : Val}
    (hfreshAnon : Ω_l (.unnamed u) = Option.none)
    (hclear : v_anon.isAnonClearable = Bool.true)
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
    exact ⟨Ω'_l, .endSharedLoan hlook_l hnoBor_l hupd_l, StateRel.anonValue hfresh'_l hclear⟩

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
    (hplain_abs : h_loan.insideAbs = Bool.true → v.isPlainVal = Bool.true) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hne_loan : h_loan.root ≠ .id (.unnamed u) :=
    State.root_ne_unnamed_of_lookup_containsLoan hclear ℓ hloan (by simp [Val.containsLoan])
  have hne_bor : h_borrow.root ≠ .id (.unnamed u) :=
    State.root_ne_unnamed_of_lookup_containsLoan hclear ℓ hbor (by simp [Val.containsLoan])
  have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
    rwa [State.lookup_set_ne_root Ω_l v_anon hne_loan] at hloan
  have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v) := by
    rwa [State.lookup_set_ne_root Ω_l v_anon hne_bor] at hbor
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
        .endMutBorrow hloan_l hbor_l hnotInBor hnotInAbs hvalid hupd₁_l hupd₂_l hsize hplain_abs,
        StateRel.anonValue hfresh'_l hclear⟩

/-- When `h_loan.insideAbs = Bool.false`, `Reorg.endMutBorrow` commutes across any
    `.abs`-only `StateRel` step (`clearAbs`, `mergeAbs`, `absEndDupSharedBorrow`, `absClearValue`,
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
    (hplain_abs : h_loan.insideAbs = Bool.true → v.isPlainVal = Bool.true)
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
    .endMutBorrow hloan_l hbor_l hnotInBor hnotInAbs hvalid hupd₁_l hupd₂_l hsize hplain_abs,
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
      h.root.absId? = some A.absId →
      Ω_r.findAbs? A.absId = some A →
      A.canEnd = Bool.true →
      ReleaseAbsVals (Ω_r.removeAbs A.absId) A.vals Ω'_r →
      ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r

  endAbstraction_toAbs_mem :
    ∀ {Ω_l Ω'_r : State} {u : Unnamed} {v : Val} {As : List RegionAbs} {A : RegionAbs},
      Ω_l (.unnamed u) = some v →
      ToAbs v As →
      (As.map RegionAbs.absId).Nodup →
      (∀ B ∈ As, Ω_l.FreshAbsId B.absId) →
      (¬ ∀ B ∈ As, B.absId ≠ A.absId) →
      ((Ω_l.erase (.unnamed u)).pushAbsList As).findAbs? A.absId = some A →
      A.canEnd = Bool.true →
      ReleaseAbsVals (((Ω_l.erase (.unnamed u)).pushAbsList As).removeAbs A.absId) A.vals Ω'_r →
      ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r

  endAbstraction_edge :
    ∀ {Ω_l Ω_r Ω'_r : State} {A : RegionAbs},
      StateRel Ω_l Ω_r →
      Ω_r.findAbs? A.absId = some A →
      A.canEnd = Bool.true →
      ReleaseAbsVals (Ω_r.removeAbs A.absId) A.vals Ω'_r →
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
      (h_loan.insideAbs = Bool.true → v.isPlainVal = Bool.true) →
      ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r

  expandPair_edge :
    ∀ {Ω_l Ω_r : State} {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty},
      StateRel Ω_l Ω_r →
      Ω_r.lookup h = some (.sym σ (.pair τ₀ τ₁)) →
      Ω_r.FreshSym σ₀ →
      Ω_r.FreshSym σ₁ →
      σ₀ ≠ σ₁ →
      ∃ Ω'_l,
        Reorg .llbcPlus Ω_l Ω'_l ∧
        StateRel Ω'_l (Ω_r.substSym σ (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)))

/-- Preservation of `StateRel` across `Reorg.endAbstraction`. -/
theorem Reorg.endAbstraction_preserves_rel (hhyp : ReorgEdgeCaseHyp)
    {Ω_l Ω_r Ω'_r : State} {A : RegionAbs}
    (hrel : StateRel Ω_l Ω_r)
    (hA : Ω_r.findAbs? A.absId = some A)
    (hcanEnd : A.canEnd = Bool.true)
    (hrel_vals : ReleaseAbsVals (Ω_r.removeAbs A.absId) A.vals Ω'_r) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hrel₀ := hrel
  cases hrel with
  | refl _ =>
    exact ⟨Ω'_r, .endAbstraction (Or.inl rfl) hA hcanEnd hrel_vals, .refl Ω'_r⟩
  | @toSymbolic _ _ h_sym _ _ _ hlook hplain hfresh hupd hsize =>
    by_cases hne : h_sym.root.absId? = some A.absId
    · exact hhyp.endAbstraction_toSymbolic_in_abs hlook hplain hfresh hupd hsize hne hA hcanEnd hrel_vals
    · exact Reorg.endAbstraction_comm_toSymbolic_ne hlook hplain hfresh hupd hsize hne hA hcanEnd hrel_vals
  | moveValue hlook hnoOuterLoan hnotInShr hnotInAbs hupd hfresh hsize =>
    exact Reorg.endAbstraction_comm_moveValue
      hlook hnoOuterLoan hnotInShr hnotInAbs hupd hfresh hsize hA hcanEnd hrel_vals
  | @toAbs _ _ _ As hlook htoAbs hnodup hfresh =>
    by_cases hne : ∀ B ∈ As, B.absId ≠ A.absId
    · exact Reorg.endAbstraction_comm_toAbs_not_mem hlook htoAbs hnodup hfresh hne hA hcanEnd hrel_vals
    · exact hhyp.endAbstraction_toAbs_mem hlook htoAbs hnodup hfresh hne hA hcanEnd hrel_vals
  | clearAbs hA_clear hempty =>
    exact Reorg.endAbstraction_comm_clearAbs hA_clear hempty hA hcanEnd hrel_vals
  | anonValue hfreshAnon hclear =>
    exact Reorg.endAbstraction_comm_anonValue hfreshAnon hclear hA hcanEnd hrel_vals
  | absClearValue hA_clear hplain hvals =>
    exact Reorg.endAbstraction_comm_absClearValue hA_clear hplain hvals hA hcanEnd hrel_vals
  | absPerm hA_perm hperm =>
    exact Reorg.endAbstraction_comm_absPerm hA_perm hperm hA hcanEnd hrel_vals
  | _ =>
    exact hhyp.endAbstraction_edge hrel₀ hA hcanEnd hrel_vals

/-- Preservation of `StateRel` across `Reorg.endSharedLoan`. -/
theorem Reorg.endSharedLoan_preserves_rel (hhyp : ReorgEdgeCaseHyp)
    {Ω_l Ω_r Ω'_r : State} {h : Hole} {ℓ : Loan} {v : Val}
    (hrel : StateRel Ω_l Ω_r)
    (hlook : Ω_r.lookup h = some (.loanShr ℓ v))
    (hnoBor : ¬ Ω_r.containsBorrowShrRes ℓ)
    (hupd : Ω_r.update h v = some Ω'_r) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  by_cases hinAbs : h.insideAbs = Bool.true
  · exact Reorg.endSharedLoan_of_insideAbs hrel hinAbs hlook hnoBor hupd
  · have hnotAbs : h.insideAbs = Bool.false := Bool.eq_false_iff.mpr hinAbs
    have hrel₀ := hrel
    cases hrel with
    | refl _ =>
      exact ⟨Ω'_r, .endSharedLoan hlook hnoBor hupd, .refl Ω'_r⟩
    | anonValue hfreshAnon hclear =>
      exact Reorg.endSharedLoan_comm_anonValue hfreshAnon hclear hlook hnoBor hupd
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
  | clearAbs hA hempty =>
    by_cases hloanAbs : h_loan.insideAbs = Bool.false
    · exact Reorg.endSharedReservedBorrow_comm_abs_only
        hlook hv hnotInBor hnotInAbs hloanAbs hloan hupd rfl
        (fun x => StateRel.clearAbs (Ω_l := { x with abs := Ω_l.abs }) hA hempty)
    · exact hhyp.endSharedReservedBorrow_edge hrel₀
        hlook hv hnotInBor hnotInAbs hloan hupd
  | mergeAbs hA₀ hA₁ hne hmerge =>
    by_cases hloanAbs : h_loan.insideAbs = Bool.false
    · exact Reorg.endSharedReservedBorrow_comm_abs_only
        hlook hv hnotInBor hnotInAbs hloanAbs hloan hupd rfl
        (fun x => StateRel.mergeAbs (Ω_l := { x with abs := Ω_l.abs }) hA₀ hA₁ hne hmerge)
    · exact hhyp.endSharedReservedBorrow_edge hrel₀
        hlook hv hnotInBor hnotInAbs hloan hupd
  | absEndDupSharedBorrow hA hvals =>
    by_cases hloanAbs : h_loan.insideAbs = Bool.false
    · exact Reorg.endSharedReservedBorrow_comm_abs_only
        hlook hv hnotInBor hnotInAbs hloanAbs hloan hupd rfl
        (fun x => StateRel.absEndDupSharedBorrow (Ω_l := { x with abs := Ω_l.abs }) hA hvals)
    · exact hhyp.endSharedReservedBorrow_edge hrel₀
        hlook hv hnotInBor hnotInAbs hloan hupd
  | absClearValue hA hplain hvals =>
    by_cases hloanAbs : h_loan.insideAbs = Bool.false
    · exact Reorg.endSharedReservedBorrow_comm_abs_only
        hlook hv hnotInBor hnotInAbs hloanAbs hloan hupd rfl
        (fun x => StateRel.absClearValue (Ω_l := { x with abs := Ω_l.abs }) hA hplain hvals)
    · exact hhyp.endSharedReservedBorrow_edge hrel₀
        hlook hv hnotInBor hnotInAbs hloan hupd
  | absDeconstructPair hA hvals =>
    by_cases hloanAbs : h_loan.insideAbs = Bool.false
    · exact Reorg.endSharedReservedBorrow_comm_abs_only
        hlook hv hnotInBor hnotInAbs hloanAbs hloan hupd rfl
        (fun x => StateRel.absDeconstructPair (Ω_l := { x with abs := Ω_l.abs }) hA hvals)
    · exact hhyp.endSharedReservedBorrow_edge hrel₀
        hlook hv hnotInBor hnotInAbs hloan hupd
  | absDeconstructSum hA hw hvals =>
    by_cases hloanAbs : h_loan.insideAbs = Bool.false
    · exact Reorg.endSharedReservedBorrow_comm_abs_only
        hlook hv hnotInBor hnotInAbs hloanAbs hloan hupd rfl
        (fun x => StateRel.absDeconstructSum (Ω_l := { x with abs := Ω_l.abs }) hA hw hvals)
    · exact hhyp.endSharedReservedBorrow_edge hrel₀
        hlook hv hnotInBor hnotInAbs hloan hupd
  | absPerm hA hperm =>
    by_cases hloanAbs : h_loan.insideAbs = Bool.false
    · exact Reorg.endSharedReservedBorrow_comm_abs_only
        hlook hv hnotInBor hnotInAbs hloanAbs hloan hupd rfl
        (fun x => StateRel.absPerm (Ω_l := { x with abs := Ω_l.abs }) hA hperm)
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
    (hplain_abs : h_loan.insideAbs = Bool.true → v.isPlainVal = Bool.true) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hrel₀ := hrel
  cases hrel with
  | refl _ =>
    exact ⟨Ω'_r,
      .endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs,
      .refl Ω'_r⟩
  | anonValue hfreshAnon hclear =>
    exact Reorg.endMutBorrow_comm_anonValue
      hfreshAnon hclear hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs
  | clearAbs hA hempty =>
    by_cases hloanAbs : h_loan.insideAbs = Bool.false
    · exact Reorg.endMutBorrow_comm_abs_only
        hloan hbor hnotInBor hnotInAbs hloanAbs hvalid hupd₁ hupd₂ hsize hplain_abs rfl
        (fun x => StateRel.clearAbs (Ω_l := { x with abs := Ω_l.abs }) hA hempty)
    · exact hhyp.endMutBorrow_edge hrel₀
        hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs
  | mergeAbs hA₀ hA₁ hne hmerge =>
    by_cases hloanAbs : h_loan.insideAbs = Bool.false
    · exact Reorg.endMutBorrow_comm_abs_only
        hloan hbor hnotInBor hnotInAbs hloanAbs hvalid hupd₁ hupd₂ hsize hplain_abs rfl
        (fun x => StateRel.mergeAbs (Ω_l := { x with abs := Ω_l.abs }) hA₀ hA₁ hne hmerge)
    · exact hhyp.endMutBorrow_edge hrel₀
        hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs
  | absEndDupSharedBorrow hA hvals =>
    by_cases hloanAbs : h_loan.insideAbs = Bool.false
    · exact Reorg.endMutBorrow_comm_abs_only
        hloan hbor hnotInBor hnotInAbs hloanAbs hvalid hupd₁ hupd₂ hsize hplain_abs rfl
        (fun x => StateRel.absEndDupSharedBorrow (Ω_l := { x with abs := Ω_l.abs }) hA hvals)
    · exact hhyp.endMutBorrow_edge hrel₀
        hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs
  | absClearValue hA hplain hvals =>
    by_cases hloanAbs : h_loan.insideAbs = Bool.false
    · exact Reorg.endMutBorrow_comm_abs_only
        hloan hbor hnotInBor hnotInAbs hloanAbs hvalid hupd₁ hupd₂ hsize hplain_abs rfl
        (fun x => StateRel.absClearValue (Ω_l := { x with abs := Ω_l.abs }) hA hplain hvals)
    · exact hhyp.endMutBorrow_edge hrel₀
        hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs
  | absDeconstructPair hA hvals =>
    by_cases hloanAbs : h_loan.insideAbs = Bool.false
    · exact Reorg.endMutBorrow_comm_abs_only
        hloan hbor hnotInBor hnotInAbs hloanAbs hvalid hupd₁ hupd₂ hsize hplain_abs rfl
        (fun x => StateRel.absDeconstructPair (Ω_l := { x with abs := Ω_l.abs }) hA hvals)
    · exact hhyp.endMutBorrow_edge hrel₀
        hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs
  | absDeconstructSum hA hw hvals =>
    by_cases hloanAbs : h_loan.insideAbs = Bool.false
    · exact Reorg.endMutBorrow_comm_abs_only
        hloan hbor hnotInBor hnotInAbs hloanAbs hvalid hupd₁ hupd₂ hsize hplain_abs rfl
        (fun x => StateRel.absDeconstructSum (Ω_l := { x with abs := Ω_l.abs }) hA hw hvals)
    · exact hhyp.endMutBorrow_edge hrel₀
        hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs
  | absPerm hA hperm =>
    by_cases hloanAbs : h_loan.insideAbs = Bool.false
    · exact Reorg.endMutBorrow_comm_abs_only
        hloan hbor hnotInBor hnotInAbs hloanAbs hvalid hupd₁ hupd₂ hsize hplain_abs rfl
        (fun x => StateRel.absPerm (Ω_l := { x with abs := Ω_l.abs }) hA hperm)
    · exact hhyp.endMutBorrow_edge hrel₀
        hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs
  | _ =>
    exact hhyp.endMutBorrow_edge hrel₀
      hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs

/-- Preservation of `StateRel` across `Reorg.expandPair`. -/
theorem Reorg.expandPair_preserves_rel (hhyp : ReorgEdgeCaseHyp)
    {Ω_l Ω_r : State} {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    (hrel : StateRel Ω_l Ω_r)
    (hlook : Ω_r.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hfresh₀ : Ω_r.FreshSym σ₀)
    (hfresh₁ : Ω_r.FreshSym σ₁)
    (hne : σ₀ ≠ σ₁) :
    ∃ Ω'_l,
      Reorg .llbcPlus Ω_l Ω'_l ∧
      StateRel Ω'_l (Ω_r.substSym σ (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))) := by
  have hrel₀ := hrel
  cases hrel with
  | refl _ =>
    exact ⟨_, .expandPair (Or.inl rfl) hlook hfresh₀ hfresh₁ hne, .refl _⟩
  | _ =>
    exact hhyp.expandPair_edge hrel₀ hlook hfresh₀ hfresh₁ hne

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
  | endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs =>
    exact Reorg.endMutBorrow_preserves_rel hhyp hrel
      hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs
  | endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd =>
    exact Reorg.endSharedReservedBorrow_preserves_rel hhyp hrel
      hlook hv hnotInBor hnotInAbs hloan hupd
  | endSharedLoan hlook hnoBor hupd =>
    exact Reorg.endSharedLoan_preserves_rel hhyp hrel hlook hnoBor hupd
  | activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr
      hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize =>
    exact Reorg.activateReserved_preserves_rel hhyp hrel
      hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr
      hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize
  | expandPair _ hlook hfresh₀ hfresh₁ hne =>
    exact Reorg.expandPair_preserves_rel hhyp hrel hlook hfresh₀ hfresh₁ hne
  | endAbstraction _ hA hcanEnd hrel_vals =>
    exact Reorg.endAbstraction_preserves_rel hhyp hrel hA hcanEnd hrel_vals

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


end LeanDev.LLBCSharp
