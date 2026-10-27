/-
  Algebraic and Preservation Lemmas for Holes, State Lookup, and State Update.
-/
import LeanDev.LLBC.Semantics

namespace LeanDev.LLBC

namespace State

theorem set_set_self (Ω : State) (id : Ident) (w₁ w₂ : Val) :
    (Ω.set id w₁).set id w₂ = Ω.set id w₂ := by
  ext id'
  simp only [State.set_apply]
  split <;> rfl

theorem set_set_comm (Ω : State) {id₁ id₂ : Ident} (w₁ w₂ : Val) (hne : id₁ ≠ id₂) :
    (Ω.set id₁ w₁).set id₂ w₂ = (Ω.set id₂ w₂).set id₁ w₁ := by
  ext id'
  simp only [State.set_apply]
  by_cases h₁ : id' == id₁ <;> by_cases h₂ : id' == id₂
  · have e₁ : id' = id₁ := LawfulBEq.eq_of_beq h₁
    have e₂ : id' = id₂ := LawfulBEq.eq_of_beq h₂
    exact False.elim (hne (e₁.symm.trans e₂))
  · simp [h₁, h₂]
  · simp [h₁, h₂]
  · simp [h₁, h₂]

theorem set_self_of_eq {Ω : State} {id : Ident} {v : Val} (h : Ω id = some v) :
    Ω.set id v = Ω := by
  apply State.ext; intro id'
  simp only [State.set_apply]
  split
  · rename_i heq
    have e : id' = id := LawfulBEq.eq_of_beq heq
    subst e
    exact h.symm
  · rfl

/-- If `Ω[h ← w] = some Ω'`, then `Ω'(h) = some w`. -/
theorem lookup_of_update {Ω Ω' : State} {h : Hole} {w : Val} (hupd : Ω.update h w = some Ω') :
    Ω'.lookup h = some w := by
  induction h generalizing w Ω' with
  | id i =>
    simp [update] at hupd
    subst hupd
    simp [lookup, set]
  | step h δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      have hlook' := ih hupd
      simp [lookup, hlook']
    · split at hupd <;> try contradiction
      have hlook' := ih hupd
      simp [lookup, hlook']
    · split at hupd <;> try contradiction
      have hlook' := ih hupd
      simp [lookup, hlook']
    · split at hupd <;> try contradiction
      have hlook' := ih hupd
      simp [lookup, hlook']
    · split at hupd <;> try contradiction
      have hlook' := ih hupd
      simp [lookup, hlook']
    · split at hupd <;> try contradiction
      have hlook' := ih hupd
      simp [lookup, hlook']
    · split at hupd <;> try contradiction
      have hlook' := ih hupd
      simp [lookup, hlook']

/-- Updating a hole `h` twice overwrites the first update: if `Ω[h ← w₁] = some Ω₁`,
    then `Ω₁[h ← w₂] = Ω[h ← w₂]`. -/
theorem update_idem {Ω Ω₁ : State} {h : Hole} {w₁ : Val} (hupd : Ω.update h w₁ = some Ω₁) (w₂ : Val) :
    Ω₁.update h w₂ = Ω.update h w₂ := by
  induction h generalizing w₁ w₂ Ω₁ with
  | id i =>
    simp [update] at hupd
    subst hupd
    simp [update, set_set_self]
  | step h δ ih =>
    cases δ <;> simp only [update] at hupd ⊢
    · split at hupd <;> try contradiction
      have hlook₁ := lookup_of_update hupd
      simp [hlook₁, ih hupd]
    · split at hupd <;> try contradiction
      have hlook₁ := lookup_of_update hupd
      simp [hlook₁, ih hupd]
    · split at hupd <;> try contradiction
      have hlook₁ := lookup_of_update hupd
      simp [hlook₁, ih hupd]
    · split at hupd <;> try contradiction
      have hlook₁ := lookup_of_update hupd
      simp [hlook₁, ih hupd]
    · split at hupd <;> try contradiction
      have hlook₁ := lookup_of_update hupd
      simp [hlook₁, ih hupd]
    · split at hupd <;> try contradiction
      have hlook₁ := lookup_of_update hupd
      simp [hlook₁, ih hupd]
    · split at hupd <;> try contradiction
      have hlook₁ := lookup_of_update hupd
      simp [hlook₁, ih hupd]

/-- Updating a hole with the value it already holds leaves the state unchanged. -/
theorem update_self_of_lookup {Ω : State} {h : Hole} {v : Val} (hlook : Ω.lookup h = some v) :
    Ω.update h v = some Ω := by
  induction h generalizing v with
  | id i =>
    simp [lookup] at hlook
    simp [update, set_self_of_eq hlook]
  | step h δ ih =>
    cases δ <;> simp only [lookup] at hlook <;> simp only [update]
    · split at hlook <;> try contradiction
      rename_i hpair; cases hlook; exact ih hpair
    · split at hlook <;> try contradiction
      rename_i hpair; cases hlook; exact ih hpair
    · split at hlook <;> try contradiction
      rename_i hleft; cases hlook; exact ih hleft
    · split at hlook <;> try contradiction
      rename_i hright; cases hlook; exact ih hright
    · split at hlook <;> try contradiction
      rename_i hbor; cases hlook; exact ih hbor
    · split at hlook <;> try contradiction
      rename_i hloan; cases hlook; exact ih hloan
    · split at hlook <;> try contradiction
      rename_i hloc; cases hlook; exact ih hloc

/-- If `Ω(h)` is defined, then `h.base` is in the domain of `Ω`. -/
theorem lookup_base_isSome {Ω : State} {h : Hole} {v : Val} (hlook : Ω.lookup h = some v) :
    ∃ v₀, Ω h.base = some v₀ := by
  induction h generalizing v with
  | id i => exact ⟨v, hlook⟩
  | step h δ ih =>
    cases δ <;> simp only [lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i hpair; exact ih hpair
    · split at hlook <;> try contradiction
      rename_i hpair; exact ih hpair
    · split at hlook <;> try contradiction
      rename_i hleft; exact ih hleft
    · split at hlook <;> try contradiction
      rename_i hright; exact ih hright
    · split at hlook <;> try contradiction
      rename_i hbor; exact ih hbor
    · split at hlook <;> try contradiction
      rename_i hloan; exact ih hloan
    · split at hlook <;> try contradiction
      rename_i hloc; exact ih hloc

/-- Updating `h` does not change bindings at `id ≠ h.base`. -/
theorem update_apply_ne_base {Ω Ω' : State} {h : Hole} {w : Val} {id : Ident}
    (hupd : Ω.update h w = some Ω') (hne : id ≠ h.base) :
    Ω' id = Ω id := by
  induction h generalizing w Ω' with
  | id i =>
    simp [update] at hupd
    subst hupd
    exact set_ne Ω w hne
  | step h δ ih =>
    have hne' : id ≠ h.base := hne
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      exact ih hupd hne'
    · split at hupd <;> try contradiction
      exact ih hupd hne'
    · split at hupd <;> try contradiction
      exact ih hupd hne'
    · split at hupd <;> try contradiction
      exact ih hupd hne'
    · split at hupd <;> try contradiction
      exact ih hupd hne'
    · split at hupd <;> try contradiction
      exact ih hupd hne'
    · split at hupd <;> try contradiction
      exact ih hupd hne'

/-- Updating `h` produces a `some` binding at `h.base`. -/
theorem update_base_isSome {Ω Ω' : State} {h : Hole} {w : Val} (hupd : Ω.update h w = some Ω') :
    ∃ v₀, Ω' h.base = some v₀ := by
  induction h generalizing w Ω' with
  | id i =>
    simp [update] at hupd
    subst hupd
    exact ⟨w, set_self Ω i w⟩
  | step h δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      exact ih hupd
    · split at hupd <;> try contradiction
      exact ih hupd
    · split at hupd <;> try contradiction
      exact ih hupd
    · split at hupd <;> try contradiction
      exact ih hupd
    · split at hupd <;> try contradiction
      exact ih hupd
    · split at hupd <;> try contradiction
      exact ih hupd
    · split at hupd <;> try contradiction
      exact ih hupd

/-- Updating an existing hole `h` in `Ω` preserves which identifiers are `none`. -/
theorem update_eq_none_iff {Ω Ω' : State} {h : Hole} {v w : Val}
    (hlook : Ω.lookup h = some v) (hupd : Ω.update h w = some Ω') (id : Ident) :
    Ω' id = none ↔ Ω id = none := by
  by_cases heq : id = h.base
  · subst heq
    obtain ⟨v₁, hv₁⟩ := lookup_base_isSome hlook
    obtain ⟨v₂, hv₂⟩ := update_base_isSome hupd
    simp [hv₁, hv₂]
  · rw [update_apply_ne_base hupd heq]

/-- Setting an identifier `id ≠ h.base` does not affect `lookup h`. -/
theorem lookup_set_ne_base (Ω : State) {h : Hole} {id : Ident} (v₀ : Val) (hne : h.base ≠ id) :
    (Ω.set id v₀).lookup h = Ω.lookup h := by
  induction h with
  | id i =>
    simp [Hole.base] at hne
    simp [lookup, set_ne _ _ hne]
  | step h δ ih =>
    have hne' : h.base ≠ id := hne
    cases δ <;> simp [lookup, ih hne']

/-- Setting an identifier `id ≠ h.base` commutes with `update h`. -/
theorem update_set_ne_base (Ω : State) {h : Hole} {id : Ident} (v₀ w : Val) (hne : h.base ≠ id) :
    (Ω.set id v₀).update h w = (Ω.update h w).map (fun Ω' => Ω'.set id v₀) := by
  induction h generalizing w with
  | id i =>
    have hne' : id ≠ i := Ne.symm hne
    simp [update, set_set_comm _ _ _ hne']
  | step h δ ih =>
    have hne' : h.base ≠ id := hne
    cases δ <;> simp only [update, lookup_set_ne_base Ω v₀ hne']
    · split <;> simp [ih _ hne']
    · split <;> simp [ih _ hne']
    · split <;> simp [ih _ hne']
    · split <;> simp [ih _ hne']
    · split <;> simp [ih _ hne']
    · split <;> simp [ih _ hne']
    · split <;> simp [ih _ hne']

/-! ## Loan / Borrow Containment and Freshness Preservation -/

theorem lookup_not_containsLoan {Ω : State} {ℓ : Loan} (hfresh : Ω.FreshLoan ℓ)
    {h : Hole} {v : Val} (hlook : Ω.lookup h = some v) :
    v.containsLoan ℓ = Bool.false := by
  induction h generalizing v with
  | id i =>
    cases hcon : v.containsLoan ℓ with
    | false => rfl
    | true => exact False.elim (hfresh ⟨i, v, hlook, hcon⟩)
  | step h δ ih =>
    cases δ <;> simp only [lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have hp := ih hpair; simp [Val.containsLoan] at hp; exact hp.1
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have hp := ih hpair; simp [Val.containsLoan] at hp; exact hp.2
    · split at hlook <;> try contradiction
      rename_i v₀ hleft; cases hlook
      simpa [Val.containsLoan] using ih hleft
    · split at hlook <;> try contradiction
      rename_i v₀ hright; cases hlook
      simpa [Val.containsLoan] using ih hright
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hbor; cases hlook
      have hb := ih hbor; simp [Val.containsLoan] at hb; exact hb.2
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hloan; cases hlook
      have hl := ih hloan; simp [Val.containsLoan] at hl; exact hl.2
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hloc; cases hlook
      have hl := ih hloc; simp [Val.containsLoan] at hl; exact hl.2

theorem set_freshLoan {Ω : State} {ℓ : Loan} (hfresh : Ω.FreshLoan ℓ)
    (id : Ident) {w : Val} (hw : w.containsLoan ℓ = Bool.false) :
    (Ω.set id w).FreshLoan ℓ := by
  rintro ⟨id', v, hset, hv⟩
  simp only [set_apply] at hset
  split at hset
  · cases hset; rw [hw] at hv; contradiction
  · exact hfresh ⟨id', v, hset, hv⟩

theorem update_freshLoan {Ω Ω' : State} {ℓ : Loan} (hfresh : Ω.FreshLoan ℓ)
    {h : Hole} {w : Val} (hw : w.containsLoan ℓ = Bool.false)
    (hupd : Ω.update h w = some Ω') :
    Ω'.FreshLoan ℓ := by
  induction h generalizing w Ω' with
  | id i =>
    simp [update] at hupd
    subst hupd
    exact set_freshLoan hfresh i hw
  | step h δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := lookup_not_containsLoan hfresh hpair
      simp [Val.containsLoan] at hp
      exact ih (by simp [Val.containsLoan, hw, hp.2]) hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := lookup_not_containsLoan hfresh hpair
      simp [Val.containsLoan] at hp
      exact ih (by simp [Val.containsLoan, hp.1, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [Val.containsLoan, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [Val.containsLoan, hw]) hupd
    · split at hupd <;> try contradiction
      rename_i ℓ' v₀ hbor
      have hb := lookup_not_containsLoan hfresh hbor
      simp [Val.containsLoan] at hb
      exact ih (by simp [Val.containsLoan, hb.1, hw]) hupd
    · split at hupd <;> try contradiction
      rename_i ℓ' v₀ hloan
      have hl := lookup_not_containsLoan hfresh hloan
      simp [Val.containsLoan] at hl
      exact ih (by simp [Val.containsLoan, hl.1, hw]) hupd
    · split at hupd <;> try contradiction
      rename_i ℓ' v₀ hloc
      have hl := lookup_not_containsLoan hfresh hloc
      simp [Val.containsLoan] at hl
      exact ih (by simp [Val.containsLoan, hl.1, hw]) hupd

theorem lookup_not_containsBorrowShrRes {Ω : State} {ℓ : Loan}
    (hnoBor : ¬ Ω.containsBorrowShrRes ℓ) {h : Hole} {v : Val}
    (hlook : Ω.lookup h = some v) :
    v.containsBorrowShrRes ℓ = Bool.false := by
  induction h generalizing v with
  | id i =>
    cases hcon : v.containsBorrowShrRes ℓ with
    | false => rfl
    | true => exact False.elim (hnoBor ⟨i, v, hlook, hcon⟩)
  | step h δ ih =>
    cases δ <;> simp only [lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have hp := ih hpair; simp [Val.containsBorrowShrRes] at hp; exact hp.1
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have hp := ih hpair; simp [Val.containsBorrowShrRes] at hp; exact hp.2
    · split at hlook <;> try contradiction
      rename_i v₀ hleft; cases hlook
      simpa [Val.containsBorrowShrRes] using ih hleft
    · split at hlook <;> try contradiction
      rename_i v₀ hright; cases hlook
      simpa [Val.containsBorrowShrRes] using ih hright
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hbor; cases hlook
      simpa [Val.containsBorrowShrRes] using ih hbor
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hloan; cases hlook
      simpa [Val.containsBorrowShrRes] using ih hloan
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hloc; cases hlook
      simpa [Val.containsBorrowShrRes] using ih hloc

theorem set_not_containsBorrowShrRes {Ω : State} {ℓ : Loan}
    (hnoBor : ¬ Ω.containsBorrowShrRes ℓ) (id : Ident) {w : Val}
    (hw : w.containsBorrowShrRes ℓ = Bool.false) :
    ¬ (Ω.set id w).containsBorrowShrRes ℓ := by
  rintro ⟨id', v, hset, hv⟩
  simp only [set_apply] at hset
  split at hset
  · cases hset; rw [hw] at hv; contradiction
  · exact hnoBor ⟨id', v, hset, hv⟩

theorem update_not_containsBorrowShrRes {Ω Ω' : State} {ℓ : Loan}
    (hnoBor : ¬ Ω.containsBorrowShrRes ℓ) {h : Hole} {w : Val}
    (hw : w.containsBorrowShrRes ℓ = Bool.false) (hupd : Ω.update h w = some Ω') :
    ¬ Ω'.containsBorrowShrRes ℓ := by
  induction h generalizing w Ω' with
  | id i =>
    simp [update] at hupd
    subst hupd
    exact set_not_containsBorrowShrRes hnoBor i hw
  | step h δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := lookup_not_containsBorrowShrRes hnoBor hpair
      simp [Val.containsBorrowShrRes] at hp
      exact ih (by simp [Val.containsBorrowShrRes, hw, hp.2]) hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := lookup_not_containsBorrowShrRes hnoBor hpair
      simp [Val.containsBorrowShrRes] at hp
      exact ih (by simp [Val.containsBorrowShrRes, hp.1, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [Val.containsBorrowShrRes, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [Val.containsBorrowShrRes, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [Val.containsBorrowShrRes, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [Val.containsBorrowShrRes, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [Val.containsBorrowShrRes, hw]) hupd

end State

theorem Val.not_containsBorrowShrRes_of_not_containsLoan {v : Val} {ℓ : Loan}
    (h : v.containsLoan ℓ = Bool.false) :
    v.containsBorrowShrRes ℓ = Bool.false := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | ptr _ => rfl
  | borrowShr ℓ' | borrowRes ℓ' =>
    simpa [Val.containsLoan, Val.containsBorrowShrRes] using h
  | left v _ ih | right v _ ih =>
    simp [Val.containsLoan] at h
    simpa [Val.containsBorrowShrRes] using ih h
  | borrowMut _ v ih | loanShr _ v ih | loc _ v ih =>
    simp [Val.containsLoan] at h
    simpa [Val.containsBorrowShrRes] using ih h.2
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.containsLoan] at h
    simp [Val.containsBorrowShrRes, ih₀ h.1, ih₁ h.2]

theorem State.not_containsBorrowShrRes_of_freshLoan {Ω : State} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) : ¬ Ω.containsBorrowShrRes ℓ := by
  rintro ⟨id, v, hlook, hbor⟩
  have hno := Ω.lookup_not_containsLoan hfresh (h := .id id) hlook
  have hbor' := Val.not_containsBorrowShrRes_of_not_containsLoan hno
  rw [hbor'] at hbor
  contradiction

/-! ## Value Holes (`ValHole`), `Hole.append`, and Prefix / Disjointness Algebra -/

/-- A path of `ValStep`s inside a `Val` (`V[·]` in arXiv:2404.02680). -/
inductive ValHole where
  | here : ValHole
  | step (vh : ValHole) (δ : ValStep) : ValHole
  deriving DecidableEq, Repr, Inhabited

namespace Val

/-- Subvalue lookup `v(vh)` along a `ValHole`. -/
def lookup (v : Val) : ValHole → Option Val
  | .here => some v
  | .step vh .fst =>
    match v.lookup vh with
    | some (.pair v₀ _) => some v₀
    | _ => none
  | .step vh .snd =>
    match v.lookup vh with
    | some (.pair _ v₁) => some v₁
    | _ => none
  | .step vh .left =>
    match v.lookup vh with
    | some (.left v₀ _) => some v₀
    | _ => none
  | .step vh .right =>
    match v.lookup vh with
    | some (.right v₀ _) => some v₀
    | _ => none
  | .step vh .borrowMut =>
    match v.lookup vh with
    | some (.borrowMut _ v₀) => some v₀
    | _ => none
  | .step vh .loanShr =>
    match v.lookup vh with
    | some (.loanShr _ v₀) => some v₀
    | _ => none
  | .step vh .loc =>
    match v.lookup vh with
    | some (.loc _ v₀) => some v₀
    | _ => none

/-- Subvalue update `v[vh ← w]` along a `ValHole`. -/
def update (v : Val) : ValHole → Val → Option Val
  | .here, w => some w
  | .step vh .fst, w =>
    match v.lookup vh with
    | some (.pair _ v₁) => v.update vh (.pair w v₁)
    | _ => none
  | .step vh .snd, w =>
    match v.lookup vh with
    | some (.pair v₀ _) => v.update vh (.pair v₀ w)
    | _ => none
  | .step vh .left, w =>
    match v.lookup vh with
    | some (.left _ τ₁) => v.update vh (.left w τ₁)
    | _ => none
  | .step vh .right, w =>
    match v.lookup vh with
    | some (.right _ τ₀) => v.update vh (.right w τ₀)
    | _ => none
  | .step vh .borrowMut, w =>
    match v.lookup vh with
    | some (.borrowMut ℓ _) => v.update vh (.borrowMut ℓ w)
    | _ => none
  | .step vh .loanShr, w =>
    match v.lookup vh with
    | some (.loanShr ℓ _) => v.update vh (.loanShr ℓ w)
    | _ => none
  | .step vh .loc, w =>
    match v.lookup vh with
    | some (.loc ℓ _) => v.update vh (.loc ℓ w)
    | _ => none

theorem update_lookup_self (v : Val) (vh : ValHole) {u : Val} (hlook : v.lookup vh = some u) (w : Val) :
    ∃ v', v.update vh w = some v' ∧ v'.lookup vh = some w := by
  induction vh generalizing u w with
  | here =>
    exact ⟨w, rfl, rfl⟩
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      obtain ⟨v', hupd, hlook'⟩ := ih hpair (.pair w v₁)
      exact ⟨v', by simp [update, hpair, hupd], by simp [lookup, hlook']⟩
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      obtain ⟨v', hupd, hlook'⟩ := ih hpair (.pair v₀ w)
      exact ⟨v', by simp [update, hpair, hupd], by simp [lookup, hlook']⟩
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft
      obtain ⟨v', hupd, hlook'⟩ := ih hleft (.left w τ₁)
      exact ⟨v', by simp [update, hleft, hupd], by simp [lookup, hlook']⟩
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright
      obtain ⟨v', hupd, hlook'⟩ := ih hright (.right w τ₀)
      exact ⟨v', by simp [update, hright, hupd], by simp [lookup, hlook']⟩
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor
      obtain ⟨v', hupd, hlook'⟩ := ih hbor (.borrowMut ℓ w)
      exact ⟨v', by simp [update, hbor, hupd], by simp [lookup, hlook']⟩
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan
      obtain ⟨v', hupd, hlook'⟩ := ih hloan (.loanShr ℓ w)
      exact ⟨v', by simp [update, hloan, hupd], by simp [lookup, hlook']⟩
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloc
      obtain ⟨v', hupd, hlook'⟩ := ih hloc (.loc ℓ w)
      exact ⟨v', by simp [update, hloc, hupd], by simp [lookup, hlook']⟩

theorem lookup_of_update {v v' : Val} {vh : ValHole} {w : Val} (hupd : v.update vh w = some v') :
    v'.lookup vh = some w := by
  induction vh generalizing w v' with
  | here =>
    simp [update] at hupd
    subst hupd
    rfl
  | step vh δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      simp [lookup, ih hupd]
    · split at hupd <;> try contradiction
      simp [lookup, ih hupd]
    · split at hupd <;> try contradiction
      simp [lookup, ih hupd]
    · split at hupd <;> try contradiction
      simp [lookup, ih hupd]
    · split at hupd <;> try contradiction
      simp [lookup, ih hupd]
    · split at hupd <;> try contradiction
      simp [lookup, ih hupd]
    · split at hupd <;> try contradiction
      simp [lookup, ih hupd]

theorem update_idem {v v' : Val} {vh : ValHole} {w₁ : Val}
    (hupd : v.update vh w₁ = some v') (w₂ : Val) :
    v'.update vh w₂ = v.update vh w₂ := by
  induction vh generalizing w₁ w₂ v' with
  | here =>
    simp [update] at hupd ⊢
  | step vh δ ih =>
    cases δ <;> simp only [update] at hupd ⊢
    · split at hupd <;> try contradiction
      have hlook' := lookup_of_update hupd
      simp [hlook', ih hupd]
    · split at hupd <;> try contradiction
      have hlook' := lookup_of_update hupd
      simp [hlook', ih hupd]
    · split at hupd <;> try contradiction
      have hlook' := lookup_of_update hupd
      simp [hlook', ih hupd]
    · split at hupd <;> try contradiction
      have hlook' := lookup_of_update hupd
      simp [hlook', ih hupd]
    · split at hupd <;> try contradiction
      have hlook' := lookup_of_update hupd
      simp [hlook', ih hupd]
    · split at hupd <;> try contradiction
      have hlook' := lookup_of_update hupd
      simp [hlook', ih hupd]
    · split at hupd <;> try contradiction
      have hlook' := lookup_of_update hupd
      simp [hlook', ih hupd]

end Val

namespace Hole

/-- Append a `ValHole` path to a `Hole`. -/
def append (h : Hole) : ValHole → Hole
  | .here => h
  | .step vh δ => .step (h.append vh) δ

@[simp]
theorem append_here (h : Hole) : h.append .here = h := rfl

@[simp]
theorem append_step (h : Hole) (vh : ValHole) (δ : ValStep) :
    h.append (.step vh δ) = .step (h.append vh) δ := rfl

@[simp]
theorem base_append (h : Hole) (vh : ValHole) : (h.append vh).base = h.base := by
  induction vh with
  | here => rfl
  | step vh _ ih => exact ih

/-- Prepend a single `ValStep` at the head of a `ValHole`. -/
def ValHole.prepend (δ₀ : ValStep) : ValHole → ValHole
  | .here => .step .here δ₀
  | .step vh δ => .step (ValHole.prepend δ₀ vh) δ

theorem append_prepend (h : Hole) (δ₀ : ValStep) (vh : ValHole) :
    h.append (ValHole.prepend δ₀ vh) = (h.step δ₀).append vh := by
  induction vh with
  | here => rfl
  | step vh δ ih => simp [ValHole.prepend, ih]

theorem ValHole.cases_head (vh : ValHole) :
    vh = .here ∨ ∃ δ₀ vh', vh = ValHole.prepend δ₀ vh' := by
  induction vh with
  | here => exact Or.inl rfl
  | step vh δ ih =>
    rcases ih with rfl | ⟨δ₀, vh', rfl⟩
    · exact Or.inr ⟨δ, .here, rfl⟩
    · exact Or.inr ⟨δ₀, .step vh' δ, rfl⟩

/-- `h₁.IsPrefixOf h₂` holds iff `h₂ = h₁.append vh` for some `vh : ValHole`. -/
theorem isPrefixOf_iff_append {h₁ h₂ : Hole} :
    h₁.IsPrefixOf h₂ ↔ ∃ vh : ValHole, h₂ = h₁.append vh := by
  induction h₂ with
  | id i =>
    simp only [IsPrefixOf]
    constructor
    · rintro rfl; exact ⟨.here, rfl⟩
    · rintro ⟨vh, heq⟩
      cases vh with
      | here => exact heq.symm
      | step vh δ => cases heq
  | step h₂ δ ih =>
    simp only [IsPrefixOf, ih]
    constructor
    · rintro (rfl | ⟨vh, rfl⟩)
      · exact ⟨.here, rfl⟩
      · exact ⟨.step vh δ, rfl⟩
    · rintro ⟨vh, heq⟩
      cases vh with
      | here => exact Or.inl heq.symm
      | step vh δ' =>
        injection heq with h_eq hδ_eq
        subst hδ_eq
        exact Or.inr ⟨vh, h_eq⟩

theorem isPrefixOf_refl (h : Hole) : h.IsPrefixOf h :=
  isPrefixOf_iff_append.mpr ⟨.here, rfl⟩

theorem isPrefixOf_append (h : Hole) (vh : ValHole) : h.IsPrefixOf (h.append vh) :=
  isPrefixOf_iff_append.mpr ⟨vh, rfl⟩

theorem base_eq_of_isPrefixOf {h₁ h₂ : Hole} (hp : h₁.IsPrefixOf h₂) :
    h₁.base = h₂.base := by
  obtain ⟨vh, rfl⟩ := isPrefixOf_iff_append.mp hp
  exact (base_append h₁ vh).symm

theorem disjoint_symm {h₁ h₂ : Hole} : h₁.Disjoint h₂ ↔ h₂.Disjoint h₁ :=
  ⟨fun ⟨h₁₂, h₂₁⟩ => ⟨h₂₁, h₁₂⟩, fun ⟨h₂₁, h₁₂⟩ => ⟨h₁₂, h₂₁⟩⟩

theorem disjoint_of_ne_base {h₁ h₂ : Hole} (hne : h₁.base ≠ h₂.base) : h₁.Disjoint h₂ := by
  refine ⟨fun hp => hne (base_eq_of_isPrefixOf hp), fun hp => hne (base_eq_of_isPrefixOf hp).symm⟩

/-- Every hole `h` is `(.id h.base).append vh` for some `vh : ValHole`. -/
theorem exists_id_append (h : Hole) : ∃ vh : ValHole, h = (Hole.id h.base).append vh := by
  induction h with
  | id i => exact ⟨.here, rfl⟩
  | step h δ ih =>
    obtain ⟨vh, h_eq⟩ := ih
    refine ⟨.step vh δ, ?_⟩
    simp [Hole.base, ← h_eq]

/-- Structural characterization of `¬ h₁.IsPrefixOf h₂`:
    either `h₁.base ≠ h₂.base`, or `h₂` is a strict prefix of `h₁`, or `h₁` and `h₂` diverge at a common prefix `h₀`. -/
theorem not_isPrefixOf_cases {h₁ h₂ : Hole} (hnot : ¬ h₁.IsPrefixOf h₂) :
    h₁.base ≠ h₂.base ∨
    (∃ δ vh, h₁ = (h₂.step δ).append vh) ∨
    (∃ h₀ δ₁ δ₂ vh₁ vh₂, δ₁ ≠ δ₂ ∧ h₁ = (Hole.step h₀ δ₁).append vh₁ ∧ h₂ = (Hole.step h₀ δ₂).append vh₂) := by
  induction h₂ with
  | id i =>
    by_cases hbase : h₁.base = i
    · right; left
      obtain ⟨vh, h₁_eq⟩ := exists_id_append h₁
      rw [hbase] at h₁_eq
      rcases ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · exact False.elim (hnot (by rw [h₁_eq]; exact isPrefixOf_refl _))
      · exact ⟨δ₀, vh', by rw [h₁_eq, append_prepend]⟩
    · exact Or.inl hbase
  | step h₂ δ₂ ih =>
    have hnot' : ¬ h₁.IsPrefixOf h₂ := fun hp => hnot (Or.inr hp)
    rcases ih hnot' with hbase | ⟨δ₁, vh₁, h₁_eq⟩ | ⟨h₀, δ₁, δ₂', vh₁, vh₂, hne, h₁_eq, h₂_eq⟩
    · exact Or.inl hbase
    · by_cases hδ : δ₁ = δ₂
      · subst hδ
        rcases ValHole.cases_head vh₁ with rfl | ⟨δ₁', vh₁', rfl⟩
        · exact False.elim (hnot (Or.inl h₁_eq))
        · right; left
          exact ⟨δ₁', vh₁', by rw [h₁_eq, append_prepend]⟩
      · right; right
        exact ⟨h₂, δ₁, δ₂, vh₁, ValHole.here, hδ, h₁_eq, rfl⟩
    · right; right
      exact ⟨h₀, δ₁, δ₂', vh₁, ValHole.step vh₂ δ₂, hne, h₁_eq, by rw [h₂_eq]; rfl⟩

/-- Structural characterization of `Hole.Disjoint h₁ h₂`:
    either `h₁.base ≠ h₂.base`, or `h₁` and `h₂` diverge with `δ₁ ≠ δ₂` at a common prefix `h₀`. -/
theorem disjoint_cases {h₁ h₂ : Hole} (hdisj : h₁.Disjoint h₂) :
    h₁.base ≠ h₂.base ∨
    ∃ h₀ δ₁ δ₂ vh₁ vh₂, δ₁ ≠ δ₂ ∧ h₁ = (Hole.step h₀ δ₁).append vh₁ ∧ h₂ = (Hole.step h₀ δ₂).append vh₂ := by
  rcases not_isPrefixOf_cases hdisj.1 with hbase | ⟨δ, vh, h₁_eq⟩ | hdiv
  · exact Or.inl hbase
  · exfalso
    apply hdisj.2
    rw [h₁_eq]
    exact isPrefixOf_iff_append.mpr ⟨ValHole.prepend δ vh, (append_prepend h₂ δ vh).symm⟩
  · exact Or.inr hdiv

end Hole

namespace State

theorem lookup_append {Ω : State} {h : Hole} {v : Val}
    (hlook : Ω.lookup h = some v) (vh : ValHole) :
    Ω.lookup (h.append vh) = v.lookup vh := by
  induction vh with
  | here => exact hlook
  | step vh δ ih =>
    cases δ <;> simp only [Hole.append, lookup, Val.lookup, ih] <;>
      rcases v.lookup vh with _ | ⟨⟩ <;> rfl

theorem lookup_append_none {Ω : State} {h : Hole}
    (hlook : Ω.lookup h = none) (vh : ValHole) :
    Ω.lookup (h.append vh) = none := by
  induction vh with
  | here => exact hlook
  | step vh δ ih =>
    cases δ <;> simp [Hole.append, lookup, ih]

theorem update_append {Ω : State} {h : Hole} {v v' : Val}
    (hlook : Ω.lookup h = some v) (vh : ValHole) {w : Val}
    (hupd : v.update vh w = some v') :
    Ω.update (h.append vh) w = Ω.update h v' := by
  induction vh generalizing w v' with
  | here =>
    simp [Val.update] at hupd
    subst hupd
    rfl
  | step vh δ ih =>
    cases δ <;> simp only [Val.update] at hupd <;> simp only [Hole.append, update, lookup_append hlook vh]
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hmatch; simp [hmatch, ih hupd]
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hmatch; simp [hmatch, ih hupd]
    · split at hupd <;> try contradiction
      rename_i v₀ hmatch; simp [hmatch, ih hupd]
    · split at hupd <;> try contradiction
      rename_i v₀ hmatch; simp [hmatch, ih hupd]
    · split at hupd <;> try contradiction
      rename_i ℓ v₀ hmatch; simp [hmatch, ih hupd]
    · split at hupd <;> try contradiction
      rename_i ℓ v₀ hmatch; simp [hmatch, ih hupd]
    · split at hupd <;> try contradiction
      rename_i ℓ v₀ hmatch; simp [hmatch, ih hupd]

theorem update_append_inv {Ω Ω' : State} {h : Hole} {v : Val}
    (hlook : Ω.lookup h = some v) (vh : ValHole) {w : Val}
    (hupd : Ω.update (h.append vh) w = some Ω') :
    ∃ v', v.update vh w = some v' ∧ Ω.update h v' = some Ω' := by
  induction vh generalizing w Ω' with
  | here =>
    exact ⟨w, rfl, hupd⟩
  | step vh δ ih =>
    cases δ <;> simp only [Hole.append, update, lookup_append hlook vh] at hupd <;> simp only [Val.update]
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hmatch; simp [hmatch]; exact ih hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hmatch; simp [hmatch]; exact ih hupd
    · split at hupd <;> try contradiction
      rename_i v₀ hmatch; simp [hmatch]; exact ih hupd
    · split at hupd <;> try contradiction
      rename_i v₀ hmatch; simp [hmatch]; exact ih hupd
    · split at hupd <;> try contradiction
      rename_i ℓ v₀ hmatch; simp [hmatch]; exact ih hupd
    · split at hupd <;> try contradiction
      rename_i ℓ v₀ hmatch; simp [hmatch]; exact ih hupd
    · split at hupd <;> try contradiction
      rename_i ℓ v₀ hmatch; simp [hmatch]; exact ih hupd

/-- Any successful hole update `Ω.update h w = some Ω'` is a top-level `Ω.set h.base v_root`. -/
theorem update_eq_set_base {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    ∃ v_root, Ω' = Ω.set h.base v_root := by
  induction h generalizing w Ω' with
  | id i =>
    simp [update] at hupd
    exact ⟨w, hupd.symm⟩
  | step h δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      exact ih hupd
    · split at hupd <;> try contradiction
      exact ih hupd
    · split at hupd <;> try contradiction
      exact ih hupd
    · split at hupd <;> try contradiction
      exact ih hupd
    · split at hupd <;> try contradiction
      exact ih hupd
    · split at hupd <;> try contradiction
      exact ih hupd
    · split at hupd <;> try contradiction
      exact ih hupd

/-- If `Ω.update (h.append vh) w = some Ω'` and `h` is a `.step` hole, then `Ω.lookup h` is `some`. -/
theorem lookup_step_isSome_of_update_append {Ω Ω' : State} {h₀ : Hole} {δ : ValStep}
    {vh : ValHole} {w : Val} (hupd : Ω.update ((Hole.step h₀ δ).append vh) w = some Ω') :
    ∃ u, Ω.lookup (Hole.step h₀ δ) = some u := by
  cases hlook : Ω.lookup (Hole.step h₀ δ) with
  | some u => exact ⟨u, rfl⟩
  | none =>
    cases vh with
    | here =>
      cases δ <;> simp only [lookup] at hlook <;> simp only [Hole.append, update] at hupd
      · split at hupd <;> try contradiction
        rename_i hmatch; simp [hmatch] at hlook
      · split at hupd <;> try contradiction
        rename_i hmatch; simp [hmatch] at hlook
      · split at hupd <;> try contradiction
        rename_i hmatch; simp [hmatch] at hlook
      · split at hupd <;> try contradiction
        rename_i hmatch; simp [hmatch] at hlook
      · split at hupd <;> try contradiction
        rename_i hmatch; simp [hmatch] at hlook
      · split at hupd <;> try contradiction
        rename_i hmatch; simp [hmatch] at hlook
      · split at hupd <;> try contradiction
        rename_i hmatch; simp [hmatch] at hlook
    | step vh' δ' =>
      have hnone := lookup_append_none hlook vh'
      cases δ' <;> simp [Hole.append, update, hnone] at hupd

/-- Updating `Hole.step h₀ δ₁` does not affect `lookup (Hole.step h₀ δ₂)` when `δ₁ ≠ δ₂`. -/
theorem lookup_step_of_update_step_ne {Ω Ω₁ : State} {h₀ : Hole} {δ₁ δ₂ : ValStep} {u₁' : Val}
    (hne : δ₁ ≠ δ₂) (hupd : Ω.update (Hole.step h₀ δ₁) u₁' = some Ω₁) :
    Ω₁.lookup (Hole.step h₀ δ₂) = Ω.lookup (Hole.step h₀ δ₂) := by
  cases δ₁ <;> cases δ₂ <;> try (exact False.elim (hne rfl))
  all_goals
    simp only [update] at hupd
    split at hupd <;> try contradiction
    rename_i hmatch
    have hlook₁ := lookup_of_update hupd
    simp [lookup, hmatch, hlook₁]

/-- Updating a hole `h₁` does not affect `lookup h₂` when `h₁` and `h₂` are disjoint. -/
theorem lookup_of_update_disjoint {Ω Ω₁ : State} {h₁ h₂ : Hole} {w₁ : Val}
    (hdisj : h₁.Disjoint h₂) (hupd : Ω.update h₁ w₁ = some Ω₁) :
    Ω₁.lookup h₂ = Ω.lookup h₂ := by
  rcases Hole.disjoint_cases hdisj with hbase | ⟨h₀, δ₁, δ₂, vh₁, vh₂, hne, rfl, rfl⟩
  · obtain ⟨v_root, rfl⟩ := update_eq_set_base hupd
    exact lookup_set_ne_base Ω v_root (Ne.symm hbase)
  · obtain ⟨u₁, hlook₁⟩ := lookup_step_isSome_of_update_append hupd
    obtain ⟨u₁', _, hupd_step⟩ := update_append_inv hlook₁ vh₁ hupd
    have hstep₂ := lookup_step_of_update_step_ne hne hupd_step
    cases hlook₂ : Ω.lookup (Hole.step h₀ δ₂) with
    | some u₂ =>
      have hlook₂' : Ω₁.lookup (Hole.step h₀ δ₂) = some u₂ := by rw [hstep₂, hlook₂]
      rw [lookup_append hlook₂' vh₂, lookup_append hlook₂ vh₂]
    | none =>
      have hlook₂' : Ω₁.lookup (Hole.step h₀ δ₂) = none := by rw [hstep₂, hlook₂]
      rw [lookup_append_none hlook₂' vh₂, lookup_append_none hlook₂ vh₂]

/-- Commutativity of updates at `Hole.step h₀ δ₁` and `Hole.step h₀ δ₂` when `δ₁ ≠ δ₂`. -/
theorem update_step_comm_of_ne {Ω Ω₁ Ω₂ : State} {h₀ : Hole} {δ₁ δ₂ : ValStep} {u₁' u₂' : Val}
    (hne : δ₁ ≠ δ₂)
    (hupd₁ : Ω.update (Hole.step h₀ δ₁) u₁' = some Ω₁)
    (hupd₂ : Ω.update (Hole.step h₀ δ₂) u₂' = some Ω₂) :
    ∃ Ω₁₂, Ω₁.update (Hole.step h₀ δ₂) u₂' = some Ω₁₂ ∧
      Ω₂.update (Hole.step h₀ δ₁) u₁' = some Ω₁₂ := by
  cases δ₁ <;> cases δ₂ <;> try (exact False.elim (hne rfl))
  all_goals
    simp only [update] at hupd₁ hupd₂
    split at hupd₁ <;> try contradiction
    rename_i hmatch₁
    rw [hmatch₁] at hupd₂
    try contradiction
  · obtain ⟨Ω₁₂, h₁₂, _⟩ := update_lookup_self hmatch₁ (.pair u₁' u₂')
    have hlook₁ := lookup_of_update hupd₁
    have hlook₂ := lookup_of_update hupd₂
    refine ⟨Ω₁₂, ?_, ?_⟩
    · simp [update, hlook₁, update_idem hupd₁, h₁₂]
    · simp [update, hlook₂, update_idem hupd₂, h₁₂]
  · obtain ⟨Ω₁₂, h₁₂, _⟩ := update_lookup_self hmatch₁ (.pair u₂' u₁')
    have hlook₁ := lookup_of_update hupd₁
    have hlook₂ := lookup_of_update hupd₂
    refine ⟨Ω₁₂, ?_, ?_⟩
    · simp [update, hlook₁, update_idem hupd₁, h₁₂]
    · simp [update, hlook₂, update_idem hupd₂, h₁₂]

/-- Updates at disjoint holes `h₁` and `h₂` commute. -/
theorem update_comm_of_disjoint {Ω Ω₁ Ω₂ : State} {h₁ h₂ : Hole} {w₁ w₂ : Val}
    (hdisj : h₁.Disjoint h₂)
    (hupd₁ : Ω.update h₁ w₁ = some Ω₁)
    (hupd₂ : Ω.update h₂ w₂ = some Ω₂) :
    ∃ Ω₁₂, Ω₁.update h₂ w₂ = some Ω₁₂ ∧ Ω₂.update h₁ w₁ = some Ω₁₂ := by
  rcases Hole.disjoint_cases hdisj with hbase | ⟨h₀, δ₁, δ₂, vh₁, vh₂, hne, rfl, rfl⟩
  · obtain ⟨v_root₁, hset₁⟩ := update_eq_set_base hupd₁
    obtain ⟨v_root₂, hset₂⟩ := update_eq_set_base hupd₂
    refine ⟨(Ω.set h₁.base v_root₁).set h₂.base v_root₂, ?_, ?_⟩
    · rw [hset₁, update_set_ne_base Ω v_root₁ w₂ (Ne.symm hbase), hupd₂, Option.map, hset₂,
          set_set_comm Ω v_root₂ v_root₁ (Ne.symm hbase)]
    · rw [hset₂, update_set_ne_base Ω v_root₂ w₁ hbase, hupd₁, Option.map, hset₁]
  · obtain ⟨u₁, hlook₁⟩ := lookup_step_isSome_of_update_append hupd₁
    obtain ⟨u₂, hlook₂⟩ := lookup_step_isSome_of_update_append hupd₂
    obtain ⟨u₁', hval₁, hupd_step₁⟩ := update_append_inv hlook₁ vh₁ hupd₁
    obtain ⟨u₂', hval₂, hupd_step₂⟩ := update_append_inv hlook₂ vh₂ hupd₂
    obtain ⟨Ω₁₂, hcomm₁, hcomm₂⟩ := update_step_comm_of_ne hne hupd_step₁ hupd_step₂
    have hlook₁_in_Ω₂ : Ω₂.lookup (Hole.step h₀ δ₁) = some u₁ := by
      rw [lookup_step_of_update_step_ne (Ne.symm hne) hupd_step₂, hlook₁]
    have hlook₂_in_Ω₁ : Ω₁.lookup (Hole.step h₀ δ₂) = some u₂ := by
      rw [lookup_step_of_update_step_ne hne hupd_step₁, hlook₂]
    refine ⟨Ω₁₂, ?_, ?_⟩
    · rw [update_append hlook₂_in_Ω₁ vh₂ hval₂, hcomm₁]
    · rw [update_append hlook₁_in_Ω₂ vh₁ hval₁, hcomm₂]

/-! ## `State.erase` Lemmas -/

@[simp]
theorem erase_self (Ω : State) (id : Ident) : (Ω.erase id) id = none := by
  simp [erase]

theorem erase_ne (Ω : State) {id id' : Ident} (hne : id' ≠ id) :
    (Ω.erase id) id' = Ω id' := by
  have h : (id' == id) = Bool.false := beq_false_of_ne hne
  simp [erase, h]

theorem lookup_erase_ne_base (Ω : State) {h : Hole} {id : Ident} (hne : h.base ≠ id) :
    (Ω.erase id).lookup h = Ω.lookup h := by
  induction h with
  | id i =>
    simp [Hole.base] at hne
    simp [lookup, erase_ne Ω hne]
  | step h δ ih =>
    have hne' : h.base ≠ id := hne
    cases δ <;> simp [lookup, ih hne']

theorem erase_set_ne (Ω : State) {id₁ id₂ : Ident} (w : Val) (hne : id₁ ≠ id₂) :
    (Ω.set id₁ w).erase id₂ = (Ω.erase id₂).set id₁ w := by
  ext id'
  simp only [set_apply, erase_apply]
  by_cases h₁ : id' == id₁ <;> by_cases h₂ : id' == id₂
  · have e₁ : id' = id₁ := LawfulBEq.eq_of_beq h₁
    have e₂ : id' = id₂ := LawfulBEq.eq_of_beq h₂
    exact False.elim (hne (e₁.symm.trans e₂))
  · simp [h₁, h₂]
  · simp [h₁, h₂]
  · simp [h₁, h₂]

theorem erase_set_self (Ω : State) (id : Ident) (w : Val) :
    (Ω.set id w).erase id = Ω.erase id := by
  ext id'
  simp only [set_apply, erase_apply]
  split <;> rfl

theorem erase_set_eq_of_eq_none {Ω : State} {id : Ident} (hnone : Ω id = none) (w : Val) :
    (Ω.set id w).erase id = Ω := by
  apply State.ext; intro id'
  simp only [set_apply, erase_apply]
  split
  · rename_i heq
    have e : id' = id := LawfulBEq.eq_of_beq heq
    subst e
    exact hnone.symm
  · rfl

theorem update_erase_ne_base (Ω : State) {h : Hole} {id : Ident} (w : Val) (hne : h.base ≠ id) :
    (Ω.erase id).update h w = (Ω.update h w).map (fun Ω' => Ω'.erase id) := by
  induction h generalizing w with
  | id i =>
    simp [Hole.base] at hne
    simp [update, erase_set_ne Ω w hne]
  | step h δ ih =>
    have hne' : h.base ≠ id := hne
    cases δ <;> simp only [update, lookup_erase_ne_base Ω hne']
    · split <;> simp [ih _ hne']
    · split <;> simp [ih _ hne']
    · split <;> simp [ih _ hne']
    · split <;> simp [ih _ hne']
    · split <;> simp [ih _ hne']
    · split <;> simp [ih _ hne']
    · split <;> simp [ih _ hne']

theorem erase_update_base {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    Ω'.erase h.base = Ω.erase h.base := by
  obtain ⟨v_root, rfl⟩ := update_eq_set_base hupd
  exact erase_set_self Ω h.base v_root

theorem erase_freshLoan {Ω : State} {ℓ : Loan} (hfresh : Ω.FreshLoan ℓ) (id : Ident) :
    (Ω.erase id).FreshLoan ℓ := by
  rintro ⟨id', v, hlook, hcon⟩
  simp only [erase_apply] at hlook
  split at hlook
  · contradiction
  · exact hfresh ⟨id', v, hlook, hcon⟩

theorem erase_not_containsBorrowShrRes {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsBorrowShrRes ℓ) (id : Ident) :
    ¬ (Ω.erase id).containsBorrowShrRes ℓ := by
  rintro ⟨id', v, hlook, hcon⟩
  simp only [erase_apply] at hlook
  split at hlook
  · contradiction
  · exact hno ⟨id', v, hlook, hcon⟩

theorem erase_not_containsPtr {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsPtr ℓ) (id : Ident) :
    ¬ (Ω.erase id).containsPtr ℓ := by
  rintro ⟨id', v, hlook, hcon⟩
  simp only [erase_apply] at hlook
  split at hlook
  · contradiction
  · exact hno ⟨id', v, hlook, hcon⟩

theorem erase_not_containsNonPtrLoan {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsNonPtrLoan ℓ) (id : Ident) :
    ¬ (Ω.erase id).containsNonPtrLoan ℓ := by
  rintro ⟨id', v, hlook, hcon⟩
  simp only [erase_apply] at hlook
  split at hlook
  · contradiction
  · exact hno ⟨id', v, hlook, hcon⟩

end State

/-! ## `Val.substLoan` and `State.substLoan` Lemmas -/

namespace Val

@[simp]
theorem canTakeMutBor_substLoan (v : Val) (ℓ_new ℓ_old : Loan) :
    (v.substLoan ℓ_new ℓ_old).canTakeMutBor = v.canTakeMutBor := by
  induction v <;> simp_all [substLoan, canTakeMutBor]

@[simp]
theorem canMoveHLPL_substLoan (v : Val) (ℓ_new ℓ_old : Loan) :
    (v.substLoan ℓ_new ℓ_old).canMoveHLPL = v.canMoveHLPL := by
  induction v <;> simp_all [substLoan, canMoveHLPL]

@[simp]
theorem canMoveHLPLPlus_substLoan (v : Val) (ℓ_new ℓ_old : Loan) :
    (v.substLoan ℓ_new ℓ_old).canMoveHLPLPlus = v.canMoveHLPLPlus := by
  induction v <;> simp_all [substLoan, canMoveHLPLPlus]

@[simp]
theorem canMove_substLoan (m : LangMode) (v : Val) (ℓ_new ℓ_old : Loan) :
    (v.substLoan ℓ_new ℓ_old).canMove m = v.canMove m := by
  cases m <;> simp [canMove]

@[simp]
theorem canTakeImmBor_substLoan (v : Val) (ℓ_new ℓ_old : Loan) :
    (v.substLoan ℓ_new ℓ_old).canTakeImmBor = v.canTakeImmBor := by
  induction v <;> simp_all [substLoan, canTakeImmBor]

@[simp]
theorem canEndMutBor_substLoan (v : Val) (ℓ_new ℓ_old : Loan) :
    (v.substLoan ℓ_new ℓ_old).canEndMutBor = v.canEndMutBor := by
  induction v <;> simp_all [substLoan, canEndMutBor]

@[simp]
theorem hasOuterLoan_substLoan (v : Val) (ℓ_new ℓ_old : Loan) :
    (v.substLoan ℓ_new ℓ_old).hasOuterLoan = v.hasOuterLoan := by
  induction v <;> simp_all [substLoan, hasOuterLoan]

@[simp]
theorem containsLoc_substLoan (v : Val) (ℓ_new ℓ_old : Loan) :
    (v.substLoan ℓ_new ℓ_old).containsLoc = v.containsLoc := by
  induction v <;> simp_all [substLoan, containsLoc]

@[simp]
theorem hasOuterLoc_substLoan (v : Val) (ℓ_new ℓ_old : Loan) :
    (v.substLoan ℓ_new ℓ_old).hasOuterLoc = v.hasOuterLoc := by
  induction v <;> simp_all [substLoan, hasOuterLoc]

@[simp]
theorem canOverwriteInAssign_substLoan (m : LangMode) (v : Val) (ℓ_new ℓ_old : Loan) :
    (v.substLoan ℓ_new ℓ_old).canOverwriteInAssign m = v.canOverwriteInAssign m := by
  cases m <;> simp [canOverwriteInAssign]

@[simp]
theorem isHLPL_substLoan (v : Val) (ℓ_new ℓ_old : Loan) :
    (v.substLoan ℓ_new ℓ_old).isHLPL = v.isHLPL := by
  induction v <;> simp_all [substLoan, isHLPL]

@[simp]
theorem stripLoansAndLocs_substLoan (v : Val) (ℓ_new ℓ_old : Loan) :
    (v.substLoan ℓ_new ℓ_old).stripLoansAndLocs = (v.stripLoansAndLocs).substLoan ℓ_new ℓ_old := by
  induction v <;> simp_all [substLoan, stripLoansAndLocs]

theorem substLoan_eq_self_of_not_containsLoan {v : Val} {ℓ_new ℓ_old : Loan}
    (h : v.containsLoan ℓ_old = Bool.false) :
    v.substLoan ℓ_new ℓ_old = v := by
  induction v with
  | lit _ | bot _ => rfl
  | left v _ ih | right v _ ih =>
    simp [containsLoan] at h
    simp [substLoan, ih h]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [containsLoan] at h
    simp [substLoan, ih₀ h.1, ih₁ h.2]
  | loanMut ℓ _ | borrowShr ℓ | borrowRes ℓ | ptr ℓ =>
    simp [containsLoan] at h
    have hne : (ℓ == ℓ_old) = Bool.false := by
      cases hbeq : (ℓ == ℓ_old)
      · rfl
      · have e : ℓ = ℓ_old := LawfulBEq.eq_of_beq hbeq
        exact False.elim (h e.symm)
    simp [substLoan, hne]
  | borrowMut ℓ v ih | loanShr ℓ v ih | loc ℓ v ih =>
    simp [containsLoan] at h
    have hne : (ℓ == ℓ_old) = Bool.false := by
      cases hbeq : (ℓ == ℓ_old)
      · rfl
      · have e : ℓ = ℓ_old := LawfulBEq.eq_of_beq hbeq
        exact False.elim (h.1 e.symm)
    simp [substLoan, hne, ih h.2]

end Val

theorem CopyVal.substLoan {v v' : Val} (h : CopyVal v v') (ℓ_new ℓ_old : Loan) :
    CopyVal (v.substLoan ℓ_new ℓ_old) (v'.substLoan ℓ_new ℓ_old) := by
  induction h with
  | scalar l => exact .scalar l
  | sharedBorrow ℓ => exact .sharedBorrow (if ℓ == ℓ_old then ℓ_new else ℓ)
  | ptr ℓ => exact .ptr (if ℓ == ℓ_old then ℓ_new else ℓ)
  | sharedLoan _ ih => exact .sharedLoan ih
  | loc _ ih => exact .loc ih
  | sumLeft _ ih => exact .sumLeft ih
  | sumRight _ ih => exact .sumRight ih
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁

namespace State

theorem lookup_substLoan (Ω : State) (h : Hole) (ℓ_new ℓ_old : Loan) :
    (Ω.substLoan ℓ_new ℓ_old).lookup h = (Ω.lookup h).map (Val.substLoan ℓ_new ℓ_old) := by
  induction h with
  | id i => simp [lookup]
  | step h δ ih =>
    cases δ <;> simp only [lookup, ih] <;>
      cases Ω.lookup h with
      | none => rfl
      | some v => cases v <;> rfl

theorem set_substLoan (Ω : State) (id : Ident) (w : Val) (ℓ_new ℓ_old : Loan) :
    (Ω.set id w).substLoan ℓ_new ℓ_old = (Ω.substLoan ℓ_new ℓ_old).set id (w.substLoan ℓ_new ℓ_old) := by
  ext id'
  simp only [substLoan_apply, set_apply]
  split <;> rfl

theorem update_substLoan {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') (ℓ_new ℓ_old : Loan) :
    (Ω.substLoan ℓ_new ℓ_old).update h (w.substLoan ℓ_new ℓ_old) =
      some (Ω'.substLoan ℓ_new ℓ_old) := by
  induction h generalizing w Ω' with
  | id i =>
    simp [update] at hupd
    subst hupd
    simp [update, set_substLoan]
  | step h δ ih =>
    cases δ <;> simp only [update] at hupd <;> simp only [update, lookup_substLoan]
    · split at hupd <;> try contradiction
      rename_i hmatch; simp [hmatch]; exact ih hupd
    · split at hupd <;> try contradiction
      rename_i hmatch; simp [hmatch]; exact ih hupd
    · split at hupd <;> try contradiction
      rename_i hmatch; simp [hmatch]; exact ih hupd
    · split at hupd <;> try contradiction
      rename_i hmatch; simp [hmatch]; exact ih hupd
    · split at hupd <;> try contradiction
      rename_i hmatch; simp [hmatch]; exact ih hupd
    · split at hupd <;> try contradiction
      rename_i hmatch; simp [hmatch]; exact ih hupd
    · split at hupd <;> try contradiction
      rename_i hmatch; simp [hmatch]; exact ih hupd

theorem substLoan_eq_self_of_freshLoan {Ω : State} {ℓ_new ℓ_old : Loan}
    (hfresh : Ω.FreshLoan ℓ_old) :
    Ω.substLoan ℓ_new ℓ_old = Ω := by
  apply State.ext; intro id
  simp only [substLoan_apply]
  cases h : Ω id with
  | none => rfl
  | some v =>
    have hno := Ω.lookup_not_containsLoan hfresh (h := .id id) h
    simp [Val.substLoan_eq_self_of_not_containsLoan hno]

@[simp]
theorem inDom_substLoan (Ω : State) (x : Var) (ℓ_new ℓ_old : Loan) :
    (Ω.substLoan ℓ_new ℓ_old).inDom x ↔ Ω.inDom x := by
  simp [inDom]

@[simp]
theorem substLoan_eq_none_iff (Ω : State) (id : Ident) (ℓ_new ℓ_old : Loan) :
    (Ω.substLoan ℓ_new ℓ_old) id = none ↔ Ω id = none := by
  simp

/-! ## Additional Containment Lemmas (`containsPtr`, `containsNonPtrLoan`, `substLoan`) -/

theorem lookup_not_containsPtr {Ω : State} {ℓ : Loan}
    (hnoPtr : ¬ Ω.containsPtr ℓ) {h : Hole} {v : Val}
    (hlook : Ω.lookup h = some v) :
    v.containsPtr ℓ = Bool.false := by
  induction h generalizing v with
  | id i =>
    cases hcon : v.containsPtr ℓ with
    | false => rfl
    | true => exact False.elim (hnoPtr ⟨i, v, hlook, hcon⟩)
  | step h δ ih =>
    cases δ <;> simp only [lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have hp := ih hpair; simp [Val.containsPtr] at hp; exact hp.1
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have hp := ih hpair; simp [Val.containsPtr] at hp; exact hp.2
    · split at hlook <;> try contradiction
      rename_i v₀ hleft; cases hlook
      simpa [Val.containsPtr] using ih hleft
    · split at hlook <;> try contradiction
      rename_i v₀ hright; cases hlook
      simpa [Val.containsPtr] using ih hright
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hbor; cases hlook
      simpa [Val.containsPtr] using ih hbor
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hloan; cases hlook
      simpa [Val.containsPtr] using ih hloan
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hloc; cases hlook
      simpa [Val.containsPtr] using ih hloc

theorem set_not_containsPtr {Ω : State} {ℓ : Loan}
    (hnoPtr : ¬ Ω.containsPtr ℓ) (id : Ident) {w : Val}
    (hw : w.containsPtr ℓ = Bool.false) :
    ¬ (Ω.set id w).containsPtr ℓ := by
  rintro ⟨id', v, hset, hv⟩
  simp only [set_apply] at hset
  split at hset
  · cases hset; rw [hw] at hv; contradiction
  · exact hnoPtr ⟨id', v, hset, hv⟩

theorem update_not_containsPtr {Ω Ω' : State} {ℓ : Loan}
    (hnoPtr : ¬ Ω.containsPtr ℓ) {h : Hole} {w : Val}
    (hw : w.containsPtr ℓ = Bool.false) (hupd : Ω.update h w = some Ω') :
    ¬ Ω'.containsPtr ℓ := by
  induction h generalizing w Ω' with
  | id i =>
    simp [update] at hupd
    subst hupd
    exact set_not_containsPtr hnoPtr i hw
  | step h δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := lookup_not_containsPtr hnoPtr hpair
      simp [Val.containsPtr] at hp
      exact ih (by simp [Val.containsPtr, hw, hp.2]) hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := lookup_not_containsPtr hnoPtr hpair
      simp [Val.containsPtr] at hp
      exact ih (by simp [Val.containsPtr, hp.1, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [Val.containsPtr, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [Val.containsPtr, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [Val.containsPtr, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [Val.containsPtr, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [Val.containsPtr, hw]) hupd

theorem lookup_not_containsNonPtrLoan {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsNonPtrLoan ℓ) {h : Hole} {v : Val}
    (hlook : Ω.lookup h = some v) :
    v.containsNonPtrLoan ℓ = Bool.false := by
  induction h generalizing v with
  | id i =>
    cases hcon : v.containsNonPtrLoan ℓ with
    | false => rfl
    | true => exact False.elim (hno ⟨i, v, hlook, hcon⟩)
  | step h δ ih =>
    cases δ <;> simp only [lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have hp := ih hpair; simp [Val.containsNonPtrLoan] at hp; exact hp.1
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have hp := ih hpair; simp [Val.containsNonPtrLoan] at hp; exact hp.2
    · split at hlook <;> try contradiction
      rename_i v₀ hleft; cases hlook
      simpa [Val.containsNonPtrLoan] using ih hleft
    · split at hlook <;> try contradiction
      rename_i v₀ hright; cases hlook
      simpa [Val.containsNonPtrLoan] using ih hright
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hbor; cases hlook
      have hb := ih hbor; simp [Val.containsNonPtrLoan] at hb; exact hb.2
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hloan; cases hlook
      have hl := ih hloan; simp [Val.containsNonPtrLoan] at hl; exact hl.2
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hloc; cases hlook
      have hl := ih hloc; simp [Val.containsNonPtrLoan] at hl; exact hl.2

theorem set_not_containsNonPtrLoan {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsNonPtrLoan ℓ) (id : Ident) {w : Val}
    (hw : w.containsNonPtrLoan ℓ = Bool.false) :
    ¬ (Ω.set id w).containsNonPtrLoan ℓ := by
  rintro ⟨id', v, hset, hv⟩
  simp only [set_apply] at hset
  split at hset
  · cases hset; rw [hw] at hv; contradiction
  · exact hno ⟨id', v, hset, hv⟩

theorem update_not_containsNonPtrLoan {Ω Ω' : State} {ℓ : Loan}
    (hno : ¬ Ω.containsNonPtrLoan ℓ) {h : Hole} {w : Val}
    (hw : w.containsNonPtrLoan ℓ = Bool.false) (hupd : Ω.update h w = some Ω') :
    ¬ Ω'.containsNonPtrLoan ℓ := by
  induction h generalizing w Ω' with
  | id i =>
    simp [update] at hupd
    subst hupd
    exact set_not_containsNonPtrLoan hno i hw
  | step h δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := lookup_not_containsNonPtrLoan hno hpair
      simp [Val.containsNonPtrLoan] at hp
      exact ih (by simp [Val.containsNonPtrLoan, hw, hp.2]) hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := lookup_not_containsNonPtrLoan hno hpair
      simp [Val.containsNonPtrLoan] at hp
      exact ih (by simp [Val.containsNonPtrLoan, hp.1, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [Val.containsNonPtrLoan, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [Val.containsNonPtrLoan, hw]) hupd
    · split at hupd <;> try contradiction
      rename_i ℓ' v₀ hbor
      have hb := lookup_not_containsNonPtrLoan hno hbor
      simp [Val.containsNonPtrLoan] at hb
      exact ih (by simp [Val.containsNonPtrLoan, hb.1, hw]) hupd
    · split at hupd <;> try contradiction
      rename_i ℓ' v₀ hloan
      have hl := lookup_not_containsNonPtrLoan hno hloan
      simp [Val.containsNonPtrLoan] at hl
      exact ih (by simp [Val.containsNonPtrLoan, hl.1, hw]) hupd
    · split at hupd <;> try contradiction
      rename_i ℓ' v₀ hloc
      have hl := lookup_not_containsNonPtrLoan hno hloc
      simp [Val.containsNonPtrLoan] at hl
      exact ih (by simp [Val.containsNonPtrLoan, hl.1, hw]) hupd

end State

namespace Val

theorem containsLoan_eq_or (v : Val) (ℓ : Loan) :
    v.containsLoan ℓ = (v.containsNonPtrLoan ℓ || v.containsPtr ℓ) := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | ptr _ =>
    simp [containsLoan, containsNonPtrLoan, containsPtr]
  | left v _ ih | right v _ ih =>
    simpa [containsLoan, containsNonPtrLoan, containsPtr] using ih
  | borrowMut ℓ' v ih | loanShr ℓ' v ih | loc ℓ' v ih =>
    simp [containsLoan, containsNonPtrLoan, containsPtr, ih, Bool.or_assoc]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [containsLoan, containsNonPtrLoan, containsPtr, ih₀, ih₁]
    cases v₀.containsNonPtrLoan ℓ <;> cases v₀.containsPtr ℓ <;>
      cases v₁.containsNonPtrLoan ℓ <;> cases v₁.containsPtr ℓ <;> rfl

theorem not_containsPtr_of_not_containsLoan {v : Val} {ℓ : Loan}
    (h : v.containsLoan ℓ = Bool.false) :
    v.containsPtr ℓ = Bool.false := by
  rw [containsLoan_eq_or] at h
  simp at h
  exact h.2

theorem not_containsNonPtrLoan_of_not_containsLoan {v : Val} {ℓ : Loan}
    (h : v.containsLoan ℓ = Bool.false) :
    v.containsNonPtrLoan ℓ = Bool.false := by
  rw [containsLoan_eq_or] at h
  simp at h
  exact h.1

theorem not_containsBorrowShrRes_of_not_containsNonPtrLoan {v : Val} {ℓ : Loan}
    (h : v.containsNonPtrLoan ℓ = Bool.false) :
    v.containsBorrowShrRes ℓ = Bool.false := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | ptr _ => rfl
  | borrowShr _ | borrowRes _ =>
    simpa [containsNonPtrLoan, containsBorrowShrRes] using h
  | left v _ ih | right v _ ih =>
    simp [containsNonPtrLoan] at h
    simpa [containsBorrowShrRes] using ih h
  | borrowMut _ v ih | loanShr _ v ih | loc _ v ih =>
    simp [containsNonPtrLoan] at h
    simpa [containsBorrowShrRes] using ih h.2
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [containsNonPtrLoan] at h
    simp [containsBorrowShrRes, ih₀ h.1, ih₁ h.2]

end Val

namespace State

theorem not_containsPtr_of_freshLoan {Ω : State} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) : ¬ Ω.containsPtr ℓ := by
  rintro ⟨id, v, hlook, hptr⟩
  have hno := Ω.lookup_not_containsLoan hfresh (h := .id id) hlook
  rw [Val.not_containsPtr_of_not_containsLoan hno] at hptr
  contradiction

theorem not_containsNonPtrLoan_of_freshLoan {Ω : State} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) : ¬ Ω.containsNonPtrLoan ℓ := by
  rintro ⟨id, v, hlook, hcon⟩
  have hno := Ω.lookup_not_containsLoan hfresh (h := .id id) hlook
  rw [Val.not_containsNonPtrLoan_of_not_containsLoan hno] at hcon
  contradiction

theorem not_containsBorrowShrRes_of_not_containsNonPtrLoan {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsNonPtrLoan ℓ) : ¬ Ω.containsBorrowShrRes ℓ := by
  rintro ⟨id, v, hlook, hbor⟩
  have hv := Ω.lookup_not_containsNonPtrLoan hno (h := .id id) hlook
  rw [Val.not_containsBorrowShrRes_of_not_containsNonPtrLoan hv] at hbor
  contradiction

theorem freshLoan_of_not_containsNonPtrLoan_of_not_containsPtr {Ω : State} {ℓ : Loan}
    (hnoLoan : ¬ Ω.containsNonPtrLoan ℓ) (hnoPtr : ¬ Ω.containsPtr ℓ) :
    Ω.FreshLoan ℓ := by
  rintro ⟨id, v, hlook, hcon⟩
  rw [Val.containsLoan_eq_or] at hcon
  simp only [Bool.or_eq_true] at hcon
  rcases hcon with h₁ | h₂
  · exact hnoLoan ⟨id, v, hlook, h₁⟩
  · exact hnoPtr ⟨id, v, hlook, h₂⟩

end State

/-! ## Atomic Values and Hole Trichotomy Lemmas -/

namespace Val

/-- An atomic value has no subvalues under any `ValStep`. -/
def IsAtomic (v : Val) : Prop :=
  ∀ δ : ValStep, v.lookup (.step .here δ) = none

theorem isAtomic_lit (l : Lit) : (Val.lit l).IsAtomic := by
  intro δ; cases δ <;> rfl

theorem isAtomic_bot {τ : Ty} : (Val.bot τ).IsAtomic := by
  intro δ; cases δ <;> rfl

theorem isAtomic_loanMut (ℓ : Loan) {τ : Ty} : (Val.loanMut ℓ τ).IsAtomic := by
  intro δ; cases δ <;> rfl

theorem isAtomic_borrowShr (ℓ : Loan) : (Val.borrowShr ℓ).IsAtomic := by
  intro δ; cases δ <;> rfl

theorem isAtomic_borrowRes (ℓ : Loan) : (Val.borrowRes ℓ).IsAtomic := by
  intro δ; cases δ <;> rfl

theorem isAtomic_ptr (ℓ : Loan) : (Val.ptr ℓ).IsAtomic := by
  intro δ; cases δ <;> rfl

theorem lookup_prepend (v : Val) (δ₀ : ValStep) (vh : ValHole) :
    v.lookup (Hole.ValHole.prepend δ₀ vh) =
      (v.lookup (.step .here δ₀)).bind (fun u => u.lookup vh) := by
  induction vh with
  | here =>
    simp [Hole.ValHole.prepend, lookup]
  | step vh δ ih =>
    cases δ <;> simp only [Hole.ValHole.prepend, lookup, ih] <;>
      cases v.lookup (.step .here δ₀) with
      | none => rfl
      | some u => simp [Option.bind]

theorem lookup_eq_of_isAtomic {v u : Val} (hatom : v.IsAtomic) {vh : ValHole}
    (hlook : v.lookup vh = some u) :
    vh = .here ∧ u = v := by
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
  · simp [lookup] at hlook
    exact ⟨rfl, hlook.symm⟩
  · rw [lookup_prepend, hatom δ₀] at hlook
    contradiction

end Val

namespace Hole

/-- If `Ω.lookup h₀ = some v₀` with `v₀.IsAtomic`, then no valid hole `h` in `Ω` can have `h₀`
    as a strict prefix: either `h` is a prefix of `h₀` (`h₀ = h.append vh`) or `h₀.Disjoint h`. -/
theorem trichotomy_of_lookup_isAtomic {Ω : State} {h₀ h : Hole} {v₀ v : Val}
    (hlook₀ : Ω.lookup h₀ = some v₀) (hatom : v₀.IsAtomic)
    (hlook : Ω.lookup h = some v) :
    (∃ vh : ValHole, h₀ = h.append vh) ∨ h₀.Disjoint h := by
  by_cases hp : h.IsPrefixOf h₀
  · exact Or.inl (isPrefixOf_iff_append.mp hp)
  · right
    refine ⟨?_, hp⟩
    intro hp₀
    obtain ⟨vh, rfl⟩ := isPrefixOf_iff_append.mp hp₀
    rw [State.lookup_append hlook₀ vh] at hlook
    obtain ⟨rfl, _⟩ := Val.lookup_eq_of_isAtomic hatom hlook
    exact hp (isPrefixOf_refl h₀)

/-- If `Ω.lookup h₀ = some v₀` where `v₀` only admits step `δ₀` (such as `.borrowMut`, `.loanShr`, `.loc`),
    then for any valid hole `h` in `Ω`:
    either `h` is a prefix of `h₀` (`h₀ = h.append vh`),
    or `h` is strictly inside `h₀` (`h = (h₀.step δ₀).append vh`),
    or `h₀.Disjoint h`. -/
theorem trichotomy_of_lookup_unary {Ω : State} {h₀ h : Hole} {v₀ v : Val} {δ₀ : ValStep}
    (hlook₀ : Ω.lookup h₀ = some v₀)
    (hunary : ∀ δ, δ ≠ δ₀ → v₀.lookup (.step .here δ) = none)
    (hlook : Ω.lookup h = some v) :
    (∃ vh : ValHole, h₀ = h.append vh) ∨
    (∃ vh : ValHole, h = (h₀.step δ₀).append vh) ∨
    h₀.Disjoint h := by
  by_cases hp : h.IsPrefixOf h₀
  · exact Or.inl (isPrefixOf_iff_append.mp hp)
  · by_cases hp₀ : h₀.IsPrefixOf h
    · obtain ⟨vh, rfl⟩ := isPrefixOf_iff_append.mp hp₀
      rcases ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · exact False.elim (hp (isPrefixOf_refl h₀))
      · by_cases hδ : δ = δ₀
        · subst hδ
          exact Or.inr (Or.inl ⟨vh', by rw [append_prepend]⟩)
        · rw [State.lookup_append hlook₀, Val.lookup_prepend, hunary δ hδ] at hlook
          contradiction
    · exact Or.inr (Or.inr ⟨hp₀, hp⟩)

end Hole

/-- Append two `ValHole` paths. -/
def ValHole.append (vh₁ : ValHole) : ValHole → ValHole
  | .here => vh₁
  | .step vh₂ δ => .step (vh₁.append vh₂) δ

/-- Whether a `ValHole` steps inside a borrowed value (`borrow^m` or `loan^s`). -/
def ValHole.insideBorrowedValue : ValHole → Bool
  | .here => Bool.false
  | .step vh δ => δ.isBorrowed || vh.insideBorrowedValue

/-- Whether a `ValHole` steps inside a shared value (`loan^s`). -/
def ValHole.insideSharedValue : ValHole → Bool
  | .here => Bool.false
  | .step vh δ => δ.isShared || vh.insideSharedValue

namespace Hole

@[simp]
theorem append_assoc (h : Hole) (vh₁ vh₂ : ValHole) :
    (h.append vh₁).append vh₂ = h.append (vh₁.append vh₂) := by
  induction vh₂ with
  | here => rfl
  | step vh₂ δ ih => simp [ValHole.append, ih]

@[simp]
theorem insideBorrowedValue_append (h : Hole) (vh : ValHole) :
    (h.append vh).insideBorrowedValue = (vh.insideBorrowedValue || h.insideBorrowedValue) := by
  induction vh with
  | here => simp [ValHole.insideBorrowedValue]
  | step vh δ ih =>
    simp [Hole.insideBorrowedValue, ValHole.insideBorrowedValue, ih, Bool.or_assoc]

@[simp]
theorem insideSharedValue_append (h : Hole) (vh : ValHole) :
    (h.append vh).insideSharedValue = (vh.insideSharedValue || h.insideSharedValue) := by
  induction vh with
  | here => simp [ValHole.insideSharedValue]
  | step vh δ ih =>
    simp [Hole.insideSharedValue, ValHole.insideSharedValue, ih, Bool.or_assoc]

theorem insideBorrowedValue_step_borrowMut_append (h : Hole) (vh : ValHole) :
    ((Hole.step h .borrowMut).append vh).insideBorrowedValue = Bool.true := by
  simp [insideBorrowedValue_append, Hole.insideBorrowedValue, ValStep.isBorrowed]

theorem insideBorrowedValue_step_loanShr_append (h : Hole) (vh : ValHole) :
    ((Hole.step h .loanShr).append vh).insideBorrowedValue = Bool.true := by
  simp [insideBorrowedValue_append, Hole.insideBorrowedValue, ValStep.isBorrowed]

theorem insideSharedValue_step_loanShr_append (h : Hole) (vh : ValHole) :
    ((Hole.step h .loanShr).append vh).insideSharedValue = Bool.true := by
  simp [insideSharedValue_append, Hole.insideSharedValue, ValStep.isShared]

@[simp]
theorem insideBorrowedValue_step_loc_append (h : Hole) (vh : ValHole) :
    ((Hole.step h .loc).append vh).insideBorrowedValue = (h.append vh).insideBorrowedValue := by
  simp [insideBorrowedValue_append, Hole.insideBorrowedValue, ValStep.isBorrowed]

@[simp]
theorem insideSharedValue_step_loc_append (h : Hole) (vh : ValHole) :
    ((Hole.step h .loc).append vh).insideSharedValue = (h.append vh).insideSharedValue := by
  simp [insideSharedValue_append, Hole.insideSharedValue, ValStep.isShared]

end Hole

namespace Val

theorem lookup_append (v : Val) {vh₁ : ValHole} {u : Val}
    (hlook : v.lookup vh₁ = some u) (vh₂ : ValHole) :
    v.lookup (vh₁.append vh₂) = u.lookup vh₂ := by
  induction vh₂ with
  | here => simpa [ValHole.append, lookup] using hlook
  | step vh₂ δ ih =>
    cases δ <;> simp only [ValHole.append, lookup, ih]

theorem update_self_of_lookup {v u : Val} {vh : ValHole} (hlook : v.lookup vh = some u) :
    v.update vh u = some v := by
  induction vh generalizing u with
  | here =>
    simp [lookup] at hlook
    simp [update, hlook]
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook <;> simp only [update]
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook; exact ih hmatch
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook; exact ih hmatch
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook; exact ih hmatch
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook; exact ih hmatch
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook; exact ih hmatch
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook; exact ih hmatch
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook; exact ih hmatch

theorem lookup_canMoveHLPLPlus {v u : Val} (hv : v.canMoveHLPLPlus = Bool.true)
    {vh : ValHole} (hlook : v.lookup vh = some u) :
    u.canMoveHLPLPlus = Bool.true := by
  induction vh generalizing u with
  | here => simp [lookup] at hlook; subst hlook; exact hv
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook; have hp := ih hmatch; simp [canMoveHLPLPlus] at hp; exact hp.1
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook; have hp := ih hmatch; simp [canMoveHLPLPlus] at hp; exact hp.2
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook; simpa [canMoveHLPLPlus] using ih hmatch
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook; simpa [canMoveHLPLPlus] using ih hmatch
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook; simpa [canMoveHLPLPlus] using ih hmatch
    · split at hlook <;> try contradiction
      rename_i hmatch; have hp := ih hmatch; simp [canMoveHLPLPlus] at hp
    · split at hlook <;> try contradiction
      rename_i hmatch; have hp := ih hmatch; simp [canMoveHLPLPlus] at hp

theorem update_canMoveHLPLPlus {v v' w : Val} (hv : v.canMoveHLPLPlus = Bool.true)
    {vh : ValHole} (hw : w.canMoveHLPLPlus = Bool.true) (hupd : v.update vh w = some v') :
    v'.canMoveHLPLPlus = Bool.true := by
  induction vh generalizing w v' with
  | here => simp [update] at hupd; subst hupd; exact hw
  | step vh δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      rename_i hmatch; have hp := lookup_canMoveHLPLPlus hv hmatch; simp [canMoveHLPLPlus] at hp
      exact ih (by simp [canMoveHLPLPlus, hw, hp.2]) hupd
    · split at hupd <;> try contradiction
      rename_i hmatch; have hp := lookup_canMoveHLPLPlus hv hmatch; simp [canMoveHLPLPlus] at hp
      exact ih (by simp [canMoveHLPLPlus, hp.1, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [canMoveHLPLPlus, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [canMoveHLPLPlus, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [canMoveHLPLPlus, hw]) hupd
    · split at hupd <;> try contradiction
      rename_i hmatch; have hp := lookup_canMoveHLPLPlus hv hmatch; simp [canMoveHLPLPlus] at hp
    · split at hupd <;> try contradiction
      rename_i hmatch; have hp := lookup_canMoveHLPLPlus hv hmatch; simp [canMoveHLPLPlus] at hp

theorem lookup_canEndMutBor {v u : Val} (hv : v.canEndMutBor = Bool.true)
    {vh : ValHole} (hlook : v.lookup vh = some u) :
    u.canEndMutBor = Bool.true := by
  induction vh generalizing u with
  | here => simp [lookup] at hlook; subst hlook; exact hv
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook; have hp := ih hmatch; simp [canEndMutBor] at hp; exact hp.1
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook; have hp := ih hmatch; simp [canEndMutBor] at hp; exact hp.2
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook; simpa [canEndMutBor] using ih hmatch
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook; simpa [canEndMutBor] using ih hmatch
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook; simpa [canEndMutBor] using ih hmatch
    · split at hlook <;> try contradiction
      rename_i hmatch; have hp := ih hmatch; simp [canEndMutBor] at hp
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook; simpa [canEndMutBor] using ih hmatch

theorem update_canEndMutBor {v v' w : Val} (hv : v.canEndMutBor = Bool.true)
    {vh : ValHole} (hw : w.canEndMutBor = Bool.true) (hupd : v.update vh w = some v') :
    v'.canEndMutBor = Bool.true := by
  induction vh generalizing w v' with
  | here => simp [update] at hupd; subst hupd; exact hw
  | step vh δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      rename_i hmatch; have hp := lookup_canEndMutBor hv hmatch; simp [canEndMutBor] at hp
      exact ih (by simp [canEndMutBor, hw, hp.2]) hupd
    · split at hupd <;> try contradiction
      rename_i hmatch; have hp := lookup_canEndMutBor hv hmatch; simp [canEndMutBor] at hp
      exact ih (by simp [canEndMutBor, hp.1, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [canEndMutBor, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [canEndMutBor, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [canEndMutBor, hw]) hupd
    · split at hupd <;> try contradiction
      rename_i hmatch; have hp := lookup_canEndMutBor hv hmatch; simp [canEndMutBor] at hp
    · split at hupd <;> try contradiction
      exact ih (by simp [canEndMutBor, hw]) hupd

theorem lookup_containsLoc_false {v u : Val} (hv : v.containsLoc = Bool.false)
    {vh : ValHole} (hlook : v.lookup vh = some u) :
    u.containsLoc = Bool.false := by
  induction vh generalizing u with
  | here => simp [lookup] at hlook; subst hlook; exact hv
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook; have hp := ih hmatch; simp [containsLoc] at hp; exact hp.1
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook; have hp := ih hmatch; simp [containsLoc] at hp; exact hp.2
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook; simpa [containsLoc] using ih hmatch
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook; simpa [containsLoc] using ih hmatch
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook; simpa [containsLoc] using ih hmatch
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook; simpa [containsLoc] using ih hmatch
    · split at hlook <;> try contradiction
      rename_i hmatch; have hp := ih hmatch; simp [containsLoc] at hp

theorem update_containsLoc_false {v v' w : Val} (hv : v.containsLoc = Bool.false)
    {vh : ValHole} (hw : w.containsLoc = Bool.false) (hupd : v.update vh w = some v') :
    v'.containsLoc = Bool.false := by
  induction vh generalizing w v' with
  | here => simp [update] at hupd; subst hupd; exact hw
  | step vh δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      rename_i hmatch; have hp := lookup_containsLoc_false hv hmatch; simp [containsLoc] at hp
      exact ih (by simp [containsLoc, hw, hp.2]) hupd
    · split at hupd <;> try contradiction
      rename_i hmatch; have hp := lookup_containsLoc_false hv hmatch; simp [containsLoc] at hp
      exact ih (by simp [containsLoc, hp.1, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [containsLoc, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [containsLoc, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [containsLoc, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [containsLoc, hw]) hupd
    · split at hupd <;> try contradiction
      rename_i hmatch; have hp := lookup_containsLoc_false hv hmatch; simp [containsLoc] at hp

theorem lookup_isHLPL {v u : Val} (hv : v.isHLPL = Bool.true)
    {vh : ValHole} (hlook : v.lookup vh = some u) :
    u.isHLPL = Bool.true := by
  induction vh generalizing u with
  | here => simp [lookup] at hlook; subst hlook; exact hv
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook; have hp := ih hmatch; simp [isHLPL] at hp; exact hp.1
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook; have hp := ih hmatch; simp [isHLPL] at hp; exact hp.2
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook; simpa [isHLPL] using ih hmatch
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook; simpa [isHLPL] using ih hmatch
    · split at hlook <;> try contradiction
      rename_i hmatch; have hp := ih hmatch; simp [isHLPL] at hp
    · split at hlook <;> try contradiction
      rename_i hmatch; have hp := ih hmatch; simp [isHLPL] at hp
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook; simpa [isHLPL] using ih hmatch

theorem update_isHLPL {v v' w : Val} (hv : v.isHLPL = Bool.true)
    {vh : ValHole} (hw : w.isHLPL = Bool.true) (hupd : v.update vh w = some v') :
    v'.isHLPL = Bool.true := by
  induction vh generalizing w v' with
  | here => simp [update] at hupd; subst hupd; exact hw
  | step vh δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      rename_i hmatch; have hp := lookup_isHLPL hv hmatch; simp [isHLPL] at hp
      exact ih (by simp [isHLPL, hw, hp.2]) hupd
    · split at hupd <;> try contradiction
      rename_i hmatch; have hp := lookup_isHLPL hv hmatch; simp [isHLPL] at hp
      exact ih (by simp [isHLPL, hp.1, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [isHLPL, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [isHLPL, hw]) hupd
    · split at hupd <;> try contradiction
      rename_i hmatch; have hp := lookup_isHLPL hv hmatch; simp [isHLPL] at hp
    · split at hupd <;> try contradiction
      rename_i hmatch; have hp := lookup_isHLPL hv hmatch; simp [isHLPL] at hp
    · split at hupd <;> try contradiction
      exact ih (by simp [isHLPL, hw]) hupd

theorem update_sizeof_eq {v v' u w : Val} {vh : ValHole}
    (hlook : v.lookup vh = some u) (hupd : v.update vh w = some v') (hsize : w.sizeof = u.sizeof) :
    v'.sizeof = v.sizeof := by
  induction vh generalizing u w v' with
  | here =>
    simp [lookup, update] at hlook hupd
    subst hlook hupd
    exact hsize
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook <;> simp only [update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.sizeof, hsize])
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.sizeof, hsize])
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.sizeof, hsize])
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.sizeof, hsize])
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd rfl
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.sizeof, hsize])
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.sizeof, hsize])

theorem hasOuterLoc_eq_containsLoc_of_isHLPL {v : Val} (hv : v.isHLPL = Bool.true) :
    v.hasOuterLoc = v.containsLoc := by
  induction v with
  | lit _ | bot _ | ptr _ | loc _ _ => rfl
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ =>
    simp [isHLPL] at hv
  | left v _ ih | right v _ ih =>
    simp only [isHLPL] at hv
    simp [hasOuterLoc, containsLoc, ih hv]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [isHLPL, Bool.and_eq_true] at hv
    simp [hasOuterLoc, containsLoc, ih₀ hv.1, ih₁ hv.2]

theorem update_canOverwriteInAssign_hlplPlus {v v' u w : Val} {vh : ValHole}
    (hv : v.canOverwriteInAssign .hlplPlus = Bool.true)
    (hlook : v.lookup vh = some u)
    (himp : u.canOverwriteInAssign .hlplPlus = Bool.true →
      w.canOverwriteInAssign .hlplPlus = Bool.true)
    (hupd : v.update vh w = some v') :
    v'.canOverwriteInAssign .hlplPlus = Bool.true := by
  induction vh generalizing u w v' with
  | here =>
    simp [lookup, update] at hlook hupd
    subst hlook hupd
    exact himp hv
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook <;> simp only [update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      refine ih hmatch (fun hp => ?_) hupd
      simp only [canOverwriteInAssign, hasOuterLoan, hasOuterLoc, Bool.not_or, Bool.and_eq_true] at hp ⊢
      have hw := himp (by simp [canOverwriteInAssign, hp.1.1, hp.2.1])
      simp only [canOverwriteInAssign, Bool.and_eq_true] at hw
      exact ⟨⟨hw.1, hp.1.2⟩, ⟨hw.2, hp.2.2⟩⟩
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      refine ih hmatch (fun hp => ?_) hupd
      simp only [canOverwriteInAssign, hasOuterLoan, hasOuterLoc, Bool.not_or, Bool.and_eq_true] at hp ⊢
      have hw := himp (by simp [canOverwriteInAssign, hp.1.2, hp.2.2])
      simp only [canOverwriteInAssign, Bool.and_eq_true] at hw
      exact ⟨⟨hp.1.1, hw.1⟩, ⟨hp.2.1, hw.2⟩⟩
    · split at hlook <;> try contradiction
      rename_i v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch (by simpa [canOverwriteInAssign, hasOuterLoan, hasOuterLoc] using himp) hupd
    · split at hlook <;> try contradiction
      rename_i v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch (by simpa [canOverwriteInAssign, hasOuterLoan, hasOuterLoc] using himp) hupd
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch (fun _ => rfl) hupd
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch (fun hp => by simp [canOverwriteInAssign, hasOuterLoan] at hp) hupd
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch (fun hp => by simp [canOverwriteInAssign, hasOuterLoc] at hp) hupd

end Val

theorem ResolvePlace.llbc_mut_not_insideSharedValue {Ω : State} {p : Place} {h : Hole}
    (hres : ResolvePlace .llbc Ω .mut p h) :
    h.insideSharedValue = Bool.false := by
  refine (@ResolvePlace.rec .llbc Ω
    (fun k _ h _ => k ≠ .imm → h.insideSharedValue = Bool.false)
    (fun k _ h _ => k ≠ .imm → h.insideSharedValue = Bool.false)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ .mut p h hres) (by decide)
  · intro k x τ _ _; rfl
  · intro k p h v₀ v₁ _ _ ih hk
    simp [Hole.insideSharedValue, ValStep.isShared, ih hk]
  · intro k p h v₀ v₁ _ _ _ ih hk
    simp [Hole.insideSharedValue, ValStep.isShared, ih hk]
  · intro k p h v τ₁ _ _ ih hk
    simp [Hole.insideSharedValue, ValStep.isShared, ih hk]
  · intro k p h v τ₀ _ _ ih hk
    simp [Hole.insideSharedValue, ValStep.isShared, ih hk]
  · intro k p h ℓ v _ _ _ _ ih hk
    simp [Hole.insideSharedValue, ValStep.isShared, ih hk]
  · intro p h h_loan ℓ v _ _ _ _ _ hk
    exact False.elim (hk rfl)
  · intro k p h h_loc ℓ v hm; simp at hm
  · intro k p h h_loc ℓ v hm; simp at hm
  · intro p h h_loan ℓ v hm; simp at hm
  · intro k p h _ ih hk; exact ih hk
  · intro p h ℓ v _ _ _ _ hk; exact False.elim (hk rfl)
  · intro p h ℓ v hm; simp at hm

theorem ResolvePlace.substLoan {m : LangMode} {Ω : State} {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlace m Ω k p h) (ℓ_new ℓ_old : Loan) :
    ResolvePlace m (Ω.substLoan ℓ_new ℓ_old) k p h := by
  refine @ResolvePlace.rec m Ω
    (fun k p h _ => ResolvePlace m (Ω.substLoan ℓ_new ℓ_old) k p h)
    (fun k p h _ => ResolvePlaceIn m (Ω.substLoan ℓ_new ℓ_old) k p h)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres
  · intro k x τ hdom
    exact .base ((State.inDom_substLoan Ω x ℓ_new ℓ_old).mpr hdom)
  · intro k p h v₀ v₁ _ hlook ih
    exact .projPairFst ih (by rw [State.lookup_substLoan, hlook]; rfl)
  · intro k p h v₀ v₁ _ hlook hfst ih
    exact .projPairSnd ih (by rw [State.lookup_substLoan, hlook]; rfl) (by simpa using hfst)
  · intro k p h v τ₁ _ hlook ih
    exact .projSumLeft ih (by rw [State.lookup_substLoan, hlook]; rfl)
  · intro k p h v τ₀ _ hlook ih
    exact .projSumRight ih (by rw [State.lookup_substLoan, hlook]; rfl)
  · intro k p h ℓ v hm hk _ hlook ih
    exact .derefMutBorrow hm hk ih (by rw [State.lookup_substLoan, hlook]; rfl)
  · intro p h h_loan ℓ v hm _ hlook hloan ih
    exact .derefSharedBorrow hm ih
      (by rw [State.lookup_substLoan, hlook]; rfl)
      (by rw [State.lookup_substLoan, hloan]; rfl)
  · intro k p h h_loc ℓ v hm hk _ hlook hloc ih
    exact .derefPtrLocVal hm hk ih
      (by rw [State.lookup_substLoan, hlook]; rfl)
      (by rw [State.lookup_substLoan, hloc]; rfl)
  · intro k p h h_loc ℓ v hm hk _ hlook hloc ih
    exact .derefPtrLoc hm hk ih
      (by rw [State.lookup_substLoan, hlook]; rfl)
      (by rw [State.lookup_substLoan, hloc]; rfl)
  · intro p h h_loan ℓ v hm _ hlook hloan ih
    exact .derefPtrSharedLoan hm ih
      (by rw [State.lookup_substLoan, hlook]; rfl)
      (by rw [State.lookup_substLoan, hloan]; rfl)
  · intro k p h _ ih; exact .sub ih
  · intro p h ℓ v hm _ hlook ih
    exact .sharedLoan hm ih (by rw [State.lookup_substLoan, hlook]; rfl)
  · intro p h ℓ v hm _ hlook ih
    exact .loc hm ih (by rw [State.lookup_substLoan, hlook]; rfl)

/-! ## Hole Path Transformations (`replaceStepAt`, `unwrapStepAt`, `moveMutBorAt`) -/

/-- Number of steps in a `ValHole`. -/
def ValHole.depth : ValHole → Nat
  | .here => 0
  | .step vh _ => vh.depth + 1

namespace Hole

/-- Number of steps in a `Hole`. -/
def depth : Hole → Nat
  | .id _ => 0
  | .step h _ => h.depth + 1

@[simp]
theorem depth_append (h : Hole) (vh : ValHole) :
    (h.append vh).depth = h.depth + vh.depth := by
  induction vh with
  | here => simp [ValHole.depth]
  | step vh _ ih =>
    simp [Hole.append, Hole.depth, ValHole.depth, ih, Nat.add_assoc]

theorem step_append_ne_self (h : Hole) (δ : ValStep) (vh : ValHole) :
    (Hole.step h δ).append vh ≠ h := by
  intro heq
  have hdep := congrArg Hole.depth heq
  simp [Hole.depth] at hdep
  omega

theorem not_isPrefixOf_of_depth_gt {h₁ h₂ : Hole} (hgt : h₂.depth < h₁.depth) :
    ¬ h₁.IsPrefixOf h₂ := by
  intro hp
  obtain ⟨vh, rfl⟩ := isPrefixOf_iff_append.mp hp
  simp at hgt
  omega

theorem isPrefixOf_antisymm {h₁ h₂ : Hole}
    (hp₁ : h₁.IsPrefixOf h₂) (hp₂ : h₂.IsPrefixOf h₁) : h₁ = h₂ := by
  obtain ⟨vh₁, rfl⟩ := isPrefixOf_iff_append.mp hp₁
  obtain ⟨vh₂, heq⟩ := isPrefixOf_iff_append.mp hp₂
  have hdep := congrArg Hole.depth heq
  simp only [depth_append] at hdep
  cases vh₁ with
  | here => rfl
  | step vh₁' _ =>
    simp only [ValHole.depth] at hdep
    omega

theorem not_step_isPrefixOf_of_isPrefixOf {h₁ h₂ : Hole} (δ : ValStep)
    (hp : h₁.IsPrefixOf h₂) : ¬ (Hole.step h₂ δ).IsPrefixOf h₁ := by
  obtain ⟨vh, rfl⟩ := isPrefixOf_iff_append.mp hp
  apply not_isPrefixOf_of_depth_gt
  simp [Hole.depth]
  omega

theorem not_step_isPrefixOf_of_disjoint {h₁ h₂ : Hole} (δ : ValStep)
    (hdisj : h₁.Disjoint h₂) : ¬ (Hole.step h₁ δ).IsPrefixOf h₂ := by
  intro hp
  obtain ⟨vh, rfl⟩ := isPrefixOf_iff_append.mp hp
  apply hdisj.1
  exact isPrefixOf_iff_append.mpr ⟨ValHole.prepend δ vh, (append_prepend h₁ δ vh).symm⟩

/-- Replace a specific step `(h_target, δ_old)` with `(h_target, δ_new)` along a hole path. -/
def replaceStepAt : Hole → Hole → ValStep → ValStep → Hole
  | .id i, _, _, _ => .id i
  | .step h δ, h_target, δ_old, δ_new =>
    if h = h_target ∧ δ = δ_old then
      .step h_target δ_new
    else
      .step (replaceStepAt h h_target δ_old δ_new) δ

/-- Collapse a specific step `(h_target, δ_old)` to `h_target` along a hole path. -/
def unwrapStepAt : Hole → Hole → ValStep → Hole
  | .id i, _, _ => .id i
  | .step h δ, h_target, δ_old =>
    if h = h_target ∧ δ = δ_old then
      h_target
    else
      .step (unwrapStepAt h h_target δ_old) δ

/-- Redirect a step `(h_bor, .borrowMut)` to `(h_loan, .loc)` along a hole path. -/
def moveMutBorAt : Hole → Hole → Hole → Hole
  | .id i, _, _ => .id i
  | .step h δ, h_bor, h_loan =>
    if h = h_bor ∧ δ = .borrowMut then
      .step h_loan .loc
    else
      .step (moveMutBorAt h h_bor h_loan) δ

theorem replaceStepAt_eq_self_of_not_step_isPrefixOf
    {h_target h : Hole} {δ_old δ_new : ValStep}
    (hnot : ¬ (Hole.step h_target δ_old).IsPrefixOf h) :
    h.replaceStepAt h_target δ_old δ_new = h := by
  induction h with
  | id i => rfl
  | step h δ ih =>
    simp only [IsPrefixOf, not_or] at hnot
    have hne : ¬ (h = h_target ∧ δ = δ_old) := by
      rintro ⟨rfl, rfl⟩; exact hnot.1 rfl
    simp [replaceStepAt, hne, ih hnot.2]

theorem unwrapStepAt_eq_self_of_not_step_isPrefixOf
    {h_target h : Hole} {δ_old : ValStep}
    (hnot : ¬ (Hole.step h_target δ_old).IsPrefixOf h) :
    h.unwrapStepAt h_target δ_old = h := by
  induction h with
  | id i => rfl
  | step h δ ih =>
    simp only [IsPrefixOf, not_or] at hnot
    have hne : ¬ (h = h_target ∧ δ = δ_old) := by
      rintro ⟨rfl, rfl⟩; exact hnot.1 rfl
    simp [unwrapStepAt, hne, ih hnot.2]

theorem moveMutBorAt_eq_self_of_not_step_isPrefixOf
    {h_bor h_loan h : Hole}
    (hnot : ¬ (Hole.step h_bor .borrowMut).IsPrefixOf h) :
    h.moveMutBorAt h_bor h_loan = h := by
  induction h with
  | id i => rfl
  | step h δ ih =>
    simp only [IsPrefixOf, not_or] at hnot
    have hne : ¬ (h = h_bor ∧ δ = .borrowMut) := by
      rintro ⟨rfl, rfl⟩; exact hnot.1 rfl
    simp [moveMutBorAt, hne, ih hnot.2]

@[simp]
theorem replaceStepAt_step_append (h_target : Hole) (δ_old δ_new : ValStep) (vh : ValHole) :
    ((Hole.step h_target δ_old).append vh).replaceStepAt h_target δ_old δ_new =
      (Hole.step h_target δ_new).append vh := by
  induction vh with
  | here => simp [replaceStepAt]
  | step vh δ ih =>
    have hne : (Hole.step h_target δ_old).append vh ≠ h_target :=
      step_append_ne_self h_target δ_old vh
    simp [Hole.append, replaceStepAt, hne, ih]

@[simp]
theorem unwrapStepAt_step_append (h_target : Hole) (δ_old : ValStep) (vh : ValHole) :
    ((Hole.step h_target δ_old).append vh).unwrapStepAt h_target δ_old =
      h_target.append vh := by
  induction vh with
  | here => simp [unwrapStepAt]
  | step vh δ ih =>
    have hne : (Hole.step h_target δ_old).append vh ≠ h_target :=
      step_append_ne_self h_target δ_old vh
    simp [Hole.append, unwrapStepAt, hne, ih]

@[simp]
theorem moveMutBorAt_step_append (h_bor h_loan : Hole) (vh : ValHole) :
    ((Hole.step h_bor .borrowMut).append vh).moveMutBorAt h_bor h_loan =
      (Hole.step h_loan .loc).append vh := by
  induction vh with
  | here => simp [moveMutBorAt]
  | step vh δ ih =>
    have hne : (Hole.step h_bor .borrowMut).append vh ≠ h_bor :=
      step_append_ne_self h_bor .borrowMut vh
    simp [Hole.append, moveMutBorAt, hne, ih]

@[simp]
theorem insideBorrowedValue_unwrapStepAt_loc (h_target h : Hole) :
    (h.unwrapStepAt h_target .loc).insideBorrowedValue = h.insideBorrowedValue := by
  induction h with
  | id i => rfl
  | step h δ ih =>
    simp only [unwrapStepAt]
    split
    · rename_i hcond
      rcases hcond with ⟨rfl, rfl⟩
      simp [Hole.insideBorrowedValue, ValStep.isBorrowed]
    · simp [Hole.insideBorrowedValue, ih]

@[simp]
theorem insideSharedValue_unwrapStepAt_loc (h_target h : Hole) :
    (h.unwrapStepAt h_target .loc).insideSharedValue = h.insideSharedValue := by
  induction h with
  | id i => rfl
  | step h δ ih =>
    simp only [unwrapStepAt]
    split
    · rename_i hcond
      rcases hcond with ⟨rfl, rfl⟩
      simp [Hole.insideSharedValue, ValStep.isShared]
    · simp [Hole.insideSharedValue, ih]

theorem not_step_borrowMut_isPrefixOf_of_not_insideBorrowedValue
    {h_bor h : Hole} (hnotIn : h.insideBorrowedValue = Bool.false) :
    ¬ (Hole.step h_bor .borrowMut).IsPrefixOf h := by
  intro hp
  obtain ⟨vh, rfl⟩ := isPrefixOf_iff_append.mp hp
  rw [insideBorrowedValue_step_borrowMut_append] at hnotIn
  contradiction

theorem not_step_loanShr_isPrefixOf_of_not_insideBorrowedValue
    {h_loan h : Hole} (hnotIn : h.insideBorrowedValue = Bool.false) :
    ¬ (Hole.step h_loan .loanShr).IsPrefixOf h := by
  intro hp
  obtain ⟨vh, rfl⟩ := isPrefixOf_iff_append.mp hp
  rw [insideBorrowedValue_step_loanShr_append] at hnotIn
  contradiction

theorem not_step_loanShr_isPrefixOf_of_not_insideSharedValue
    {h_loan h : Hole} (hnotIn : h.insideSharedValue = Bool.false) :
    ¬ (Hole.step h_loan .loanShr).IsPrefixOf h := by
  intro hp
  obtain ⟨vh, rfl⟩ := isPrefixOf_iff_append.mp hp
  rw [insideSharedValue_step_loanShr_append] at hnotIn
  contradiction

theorem insideSharedValue_moveMutBorAt_eq_false
    {h_bor h_loan h : Hole}
    (hloan_notIn : h_loan.insideSharedValue = Bool.false)
    (h_notIn : h.insideSharedValue = Bool.false) :
    (h.moveMutBorAt h_bor h_loan).insideSharedValue = Bool.false := by
  induction h with
  | id i => rfl
  | step h δ ih =>
    simp only [Hole.insideSharedValue, Bool.or_eq_false_iff] at h_notIn
    simp only [moveMutBorAt]
    split
    · simp [Hole.insideSharedValue, ValStep.isShared, hloan_notIn]
    · simp [Hole.insideSharedValue, h_notIn.1, ih h_notIn.2]

end Hole

end LeanDev.LLBC
