/-
  Algebraic and Preservation Lemmas for Holes, State Lookup/Update, Freshness, and `StateRel`
  in `LLBC#` / `LLBC+` (`LeanDev.LLBCSharp`).
-/
import LeanDev.LLBCSharp.Refinement
import LeanDev.LLBCSharp.Semantics

namespace LeanDev.LLBCSharp

/-! ## Root of a Hole (`HoleRoot`) and Unconditional `lookup`/`update` Algebra -/

/-- The root of a `Hole`: either an environment identifier `.id i` or a region abstraction slot `.abs absId idx`. -/
inductive HoleRoot where
  | id (id : Ident)
  | abs (absId : AbsId) (idx : Nat)
  deriving DecidableEq, Repr, Inhabited

namespace Hole

/-- Extract the root (`.id i` or `.abs absId idx`) of a `Hole`. -/
def root : Hole → HoleRoot
  | .id i => .id i
  | .abs absId idx => .abs absId idx
  | .step h _ => h.root

/-- Convert a `HoleRoot` into a root `Hole`. -/
def ofRoot : HoleRoot → Hole
  | .id i => .id i
  | .abs absId idx => .abs absId idx

@[simp]
theorem root_ofRoot (r : HoleRoot) : (ofRoot r).root = r := by
  cases r <;> rfl

@[simp]
theorem insideAbs_ofRoot_id (i : Ident) : (ofRoot (.id i)).insideAbs = Bool.false := rfl

@[simp]
theorem insideAbs_ofRoot_abs (absId : AbsId) (idx : Nat) : (ofRoot (.abs absId idx)).insideAbs = Bool.true := rfl

theorem root_eq_id_of_not_insideAbs {h : Hole} (hnot : h.insideAbs = Bool.false) :
    ∃ i : Ident, h.root = .id i := by
  induction h with
  | id i => exact ⟨i, rfl⟩
  | abs _ _ => simp [insideAbs] at hnot
  | step h _ ih => exact ih hnot

theorem insideAbs_eq_false_of_root_id {h : Hole} {i : Ident} (hr : h.root = .id i) :
    h.insideAbs = Bool.false := by
  induction h with
  | id _ => rfl
  | abs _ _ => cases hr
  | step h _ ih => exact ih hr

theorem insideAbs_eq_true_of_root_abs {h : Hole} {absId : AbsId} {idx : Nat}
    (hr : h.root = .abs absId idx) :
    h.insideAbs = Bool.true := by
  induction h with
  | id _ => cases hr
  | abs _ _ => rfl
  | step h _ ih => exact ih hr

end Hole

namespace State

theorem set_set_self (Ω : State) (id : Ident) (w₁ w₂ : Val) :
    (Ω.set id w₁).set id w₂ = Ω.set id w₂ := by
  apply State.ext
  · intro id'
    simp only [State.set_apply]
    split <;> rfl
  · rfl

theorem set_set_comm (Ω : State) {id₁ id₂ : Ident} (w₁ w₂ : Val) (hne : id₁ ≠ id₂) :
    (Ω.set id₁ w₁).set id₂ w₂ = (Ω.set id₂ w₂).set id₁ w₁ := by
  apply State.ext
  · intro id'
    simp only [State.set_apply]
    by_cases h₁ : id' == id₁ <;> by_cases h₂ : id' == id₂
    · have e₁ : id' = id₁ := eq_of_beq h₁
      have e₂ : id' = id₂ := eq_of_beq h₂
      exact False.elim (hne (e₁.symm.trans e₂))
    · simp [h₁, h₂]
    · simp [h₁, h₂]
    · simp [h₁, h₂]
  · rfl

theorem set_self_of_eq {Ω : State} {id : Ident} {v : Val} (h : Ω id = some v) :
    Ω.set id v = Ω := by
  apply State.ext
  · intro id'
    simp only [State.set_apply]
    split
    · rename_i heq
      have e : id' = id := eq_of_beq heq
      subst e
      exact h.symm
    · rfl
  · rfl

/-- If `Ω[h ← w] = some Ω'`, then `Ω'(h) = some w`. -/
theorem lookup_of_update {Ω Ω' : State} {h : Hole} {w : Val} (hupd : Ω.update h w = some Ω') :
    Ω'.lookup h = some w := by
  induction h generalizing w Ω' with
  | id i =>
    simp [update] at hupd
    subst hupd
    simp [lookup]
  | abs absId idx =>
    simp only [update] at hupd
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      rename_i hlt
      simp only [Option.some.injEq] at hupd
      subst hupd
      simp [lookup, findAbs?_updateAbsVals_self hfind, hlt]
  | step h δ ih =>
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

/-- Unconditional `update_lookup_self`: for any hole `h` (both in `env` and in `abs`),
    if `Ω.lookup h = some v`, then `Ω.update h w` succeeds and looks up to `w`. -/
theorem update_lookup_self {Ω : State} {h : Hole} {v : Val}
    (hlook : Ω.lookup h = some v) (w : Val) :
    ∃ Ω', Ω.update h w = some Ω' ∧ Ω'.lookup h = some w := by
  induction h generalizing v w with
  | id i =>
    exact ⟨Ω.set i w, rfl, by simp [lookup]⟩
  | abs absId idx =>
    simp only [lookup] at hlook
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hlook
    | some A =>
      simp only [hfind] at hlook
      have hlt : idx < A.vals.length := (List.getElem?_eq_some_iff.mp hlook).1
      have hupd : Ω.update (.abs absId idx) w = some (Ω.updateAbsVals absId (A.vals.set idx w)) := by
        simp [update, hfind, hlt]
      exact ⟨Ω.updateAbsVals absId (A.vals.set idx w), hupd, lookup_of_update hupd⟩
  | step h δ ih =>
    cases δ <;> simp only [lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      obtain ⟨Ω', hupd, hlook'⟩ := ih hpair (.pair w v₁)
      exact ⟨Ω', by simp [update, hpair, hupd], by simp [lookup, hlook']⟩
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      obtain ⟨Ω', hupd, hlook'⟩ := ih hpair (.pair v₀ w)
      exact ⟨Ω', by simp [update, hpair, hupd], by simp [lookup, hlook']⟩
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft
      obtain ⟨Ω', hupd, hlook'⟩ := ih hleft (.left w τ₁)
      exact ⟨Ω', by simp [update, hleft, hupd], by simp [lookup, hlook']⟩
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright
      obtain ⟨Ω', hupd, hlook'⟩ := ih hright (.right w τ₀)
      exact ⟨Ω', by simp [update, hright, hupd], by simp [lookup, hlook']⟩
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor
      obtain ⟨Ω', hupd, hlook'⟩ := ih hbor (.borrowMut ℓ w)
      exact ⟨Ω', by simp [update, hbor, hupd], by simp [lookup, hlook']⟩
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan
      obtain ⟨Ω', hupd, hlook'⟩ := ih hloan (.loanShr ℓ w)
      exact ⟨Ω', by simp [update, hloan, hupd], by simp [lookup, hlook']⟩

/-- Updating a hole `h` twice overwrites the first update: if `Ω[h ← w₁] = some Ω₁`,
    then `Ω₁[h ← w₂] = Ω[h ← w₂]`. -/
theorem update_idem {Ω Ω₁ : State} {h : Hole} {w₁ : Val}
    (hupd : Ω.update h w₁ = some Ω₁) (w₂ : Val) :
    Ω₁.update h w₂ = Ω.update h w₂ := by
  induction h generalizing w₁ w₂ Ω₁ with
  | id i =>
    simp [update] at hupd
    subst hupd
    simp [update, set_set_self]
  | abs absId idx =>
    simp only [update] at hupd ⊢
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      rename_i hlt
      simp only [Option.some.injEq] at hupd
      subst hupd
      simp [findAbs?_updateAbsVals_self hfind, hlt, updateAbsVals_updateAbsVals]
  | step h δ ih =>
    cases δ <;> simp only [update] at hupd ⊢
    · split at hupd <;> try contradiction
      simp [lookup_of_update hupd, ih hupd]
    · split at hupd <;> try contradiction
      simp [lookup_of_update hupd, ih hupd]
    · split at hupd <;> try contradiction
      simp [lookup_of_update hupd, ih hupd]
    · split at hupd <;> try contradiction
      simp [lookup_of_update hupd, ih hupd]
    · split at hupd <;> try contradiction
      simp [lookup_of_update hupd, ih hupd]
    · split at hupd <;> try contradiction
      simp [lookup_of_update hupd, ih hupd]

/-- Updating a hole outside region abstractions with the value it already holds leaves `Ω` unchanged. -/
theorem update_self_of_lookup_not_insideAbs {Ω : State} {h : Hole} {v : Val}
    (hnotAbs : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some v) :
    Ω.update h v = some Ω := by
  induction h generalizing v with
  | id i =>
    simp [lookup] at hlook
    simp [update, set_self_of_eq hlook]
  | abs _ _ =>
    simp [Hole.insideAbs] at hnotAbs
  | step h δ ih =>
    simp [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [lookup] at hlook <;> simp only [update]
    · split at hlook <;> try contradiction
      rename_i hpair; cases hlook; exact ih hnotAbs hpair
    · split at hlook <;> try contradiction
      rename_i hpair; cases hlook; exact ih hnotAbs hpair
    · split at hlook <;> try contradiction
      rename_i hleft; cases hlook; exact ih hnotAbs hleft
    · split at hlook <;> try contradiction
      rename_i hright; cases hlook; exact ih hnotAbs hright
    · split at hlook <;> try contradiction
      rename_i hbor; cases hlook; exact ih hnotAbs hbor
    · split at hlook <;> try contradiction
      rename_i hloan; cases hlook; exact ih hnotAbs hloan

/-- If `Ω.lookup h = some v`, then `Ω.lookup (Hole.ofRoot h.root)` is `some`. -/
theorem lookup_root_isSome {Ω : State} {h : Hole} {v : Val} (hlook : Ω.lookup h = some v) :
    ∃ v₀, Ω.lookup (Hole.ofRoot h.root) = some v₀ := by
  induction h generalizing v with
  | id i => exact ⟨v, hlook⟩
  | abs absId idx => exact ⟨v, hlook⟩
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

/-- Updating `h` does not change `Ω id` when `h.root ≠ .id id`. -/
theorem update_apply_ne_root {Ω Ω' : State} {h : Hole} {w : Val} {id : Ident}
    (hupd : Ω.update h w = some Ω') (hne : h.root ≠ .id id) :
    Ω' id = Ω id := by
  induction h generalizing w Ω' with
  | id i =>
    simp [Hole.root] at hne
    simp [update] at hupd
    subst hupd
    exact set_ne Ω w (Ne.symm hne)
  | abs absId idx =>
    simp only [update] at hupd
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      simp only [Option.some.injEq] at hupd
      subst hupd
      rfl
  | step h δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      exact ih hupd hne
    · split at hupd <;> try contradiction
      exact ih hupd hne
    · split at hupd <;> try contradiction
      exact ih hupd hne
    · split at hupd <;> try contradiction
      exact ih hupd hne
    · split at hupd <;> try contradiction
      exact ih hupd hne
    · split at hupd <;> try contradiction
      exact ih hupd hne

/-- Updating `h` with `h.root = .id id` produces a `some` binding at `id`. -/
theorem update_root_id_isSome {Ω Ω' : State} {h : Hole} {w : Val} {id : Ident}
    (hupd : Ω.update h w = some Ω') (hr : h.root = .id id) :
    ∃ v₀, Ω' id = some v₀ := by
  induction h generalizing w Ω' with
  | id i =>
    injection hr with hEq
    subst hEq
    simp [update] at hupd
    subst hupd
    exact ⟨w, set_self Ω i w⟩
  | abs _ _ => cases hr
  | step h δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      exact ih hupd hr
    · split at hupd <;> try contradiction
      exact ih hupd hr
    · split at hupd <;> try contradiction
      exact ih hupd hr
    · split at hupd <;> try contradiction
      exact ih hupd hr
    · split at hupd <;> try contradiction
      exact ih hupd hr
    · split at hupd <;> try contradiction
      exact ih hupd hr

/-- Updating an existing hole `h` in `Ω` preserves which environment identifiers are `none`. -/
theorem update_eq_none_iff {Ω Ω' : State} {h : Hole} {v w : Val}
    (hlook : Ω.lookup h = some v) (hupd : Ω.update h w = some Ω') (id : Ident) :
    Ω' id = none ↔ Ω id = none := by
  by_cases hr : h.root = .id id
  · obtain ⟨v₁, hv₁⟩ := lookup_root_isSome hlook
    rw [hr] at hv₁
    simp only [Hole.ofRoot, lookup] at hv₁
    obtain ⟨v₂, hv₂⟩ := update_root_id_isSome hupd hr
    simp [hv₁, hv₂]
  · rw [update_apply_ne_root hupd hr]

/-- Setting an identifier `id` with `h.root ≠ .id id` does not affect `lookup h`. -/
theorem lookup_set_ne_root (Ω : State) {h : Hole} {id : Ident} (v₀ : Val) (hne : h.root ≠ .id id) :
    (Ω.set id v₀).lookup h = Ω.lookup h := by
  induction h with
  | id i =>
    simp [Hole.root] at hne
    simp [lookup, set_ne _ _ hne]
  | abs absId idx =>
    rfl
  | step h δ ih =>
    cases δ <;> simp [lookup, ih hne]

/-- Setting an identifier `id` with `h.root ≠ .id id` commutes with `update h`. -/
theorem update_set_ne_root (Ω : State) {h : Hole} {id : Ident} (v₀ w : Val) (hne : h.root ≠ .id id) :
    (Ω.set id v₀).update h w = (Ω.update h w).map (fun Ω' => Ω'.set id v₀) := by
  induction h generalizing w with
  | id i =>
    simp [Hole.root] at hne
    simp [update, set_set_comm _ _ _ (Ne.symm hne)]
  | abs absId idx =>
    simp only [update, findAbs?_set]
    cases Ω.findAbs? absId with
    | none => rfl
    | some A =>
      split <;> simp [set_updateAbsVals]
  | step h δ ih =>
    have hlook_eq := lookup_set_ne_root Ω (h := h) v₀ hne
    cases δ <;> simp only [update] <;> rw [hlook_eq]
    · split <;> simp [ih _ hne]
    · split <;> simp [ih _ hne]
    · split <;> simp [ih _ hne]
    · split <;> simp [ih _ hne]
    · split <;> simp [ih _ hne]
    · split <;> simp [ih _ hne]

end State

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

theorem isEnvVal_of_lookup {v u : Val} {vh : ValHole}
    (hv : v.isEnvVal = Bool.true) (hlook : v.lookup vh = some u) :
    u.isEnvVal = Bool.true := by
  induction vh generalizing u with
  | here =>
    simp [lookup] at hlook
    subst hlook; exact hv
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have he := ih hpair; simp [isEnvVal] at he; exact he.1
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have he := ih hpair; simp [isEnvVal] at he; exact he.2
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; cases hlook
      have he := ih hleft; simp [isEnvVal] at he; exact he
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; cases hlook
      have he := ih hright; simp [isEnvVal] at he; exact he
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor; cases hlook
      have he := ih hbor; simp [isEnvVal] at he; exact he
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan; cases hlook
      have he := ih hloan; simp [isEnvVal] at he; exact he

theorem isEnvVal_update {v w v' : Val} {vh : ValHole}
    (hv : v.isEnvVal = Bool.true) (hw : w.isEnvVal = Bool.true)
    (hupd : v.update vh w = some v') :
    v'.isEnvVal = Bool.true := by
  induction vh generalizing w v' with
  | here =>
    simp [update] at hupd
    subst hupd; exact hw
  | step vh δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have he := isEnvVal_of_lookup hv hpair
      simp [isEnvVal] at he
      exact ih (by simp [isEnvVal, hw, he.2]) hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have he := isEnvVal_of_lookup hv hpair
      simp [isEnvVal] at he
      exact ih (by simp [isEnvVal, he.1, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [isEnvVal, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [isEnvVal, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [isEnvVal, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [isEnvVal, hw]) hupd

theorem update_idem {v v' : Val} {vh : ValHole} {w₁ : Val}
    (hupd : v.update vh w₁ = some v') (w₂ : Val) :
    v'.update vh w₂ = v.update vh w₂ := by
  induction vh generalizing w₁ w₂ v' with
  | here =>
    simp [update] at hupd ⊢
  | step vh δ ih =>
    cases δ <;> simp only [update] at hupd ⊢
    · split at hupd <;> try contradiction
      simp [lookup_of_update hupd, ih hupd]
    · split at hupd <;> try contradiction
      simp [lookup_of_update hupd, ih hupd]
    · split at hupd <;> try contradiction
      simp [lookup_of_update hupd, ih hupd]
    · split at hupd <;> try contradiction
      simp [lookup_of_update hupd, ih hupd]
    · split at hupd <;> try contradiction
      simp [lookup_of_update hupd, ih hupd]
    · split at hupd <;> try contradiction
      simp [lookup_of_update hupd, ih hupd]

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
theorem root_append (h : Hole) (vh : ValHole) : (h.append vh).root = h.root := by
  induction vh with
  | here => rfl
  | step vh _ ih => exact ih

@[simp]
theorem insideAbs_append (h : Hole) (vh : ValHole) : (h.append vh).insideAbs = h.insideAbs := by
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
  | abs absId idx =>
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

theorem root_eq_of_isPrefixOf {h₁ h₂ : Hole} (hp : h₁.IsPrefixOf h₂) :
    h₁.root = h₂.root := by
  obtain ⟨vh, rfl⟩ := isPrefixOf_iff_append.mp hp
  exact (root_append h₁ vh).symm

theorem disjoint_symm {h₁ h₂ : Hole} : h₁.Disjoint h₂ ↔ h₂.Disjoint h₁ :=
  ⟨fun ⟨h₁₂, h₂₁⟩ => ⟨h₂₁, h₁₂⟩, fun ⟨h₂₁, h₁₂⟩ => ⟨h₁₂, h₂₁⟩⟩

theorem disjoint_of_ne_root {h₁ h₂ : Hole} (hne : h₁.root ≠ h₂.root) : h₁.Disjoint h₂ :=
  ⟨fun hp => hne (root_eq_of_isPrefixOf hp), fun hp => hne (root_eq_of_isPrefixOf hp).symm⟩

/-- Every hole `h` is `(Hole.ofRoot h.root).append vh` for some `vh : ValHole`. -/
theorem exists_root_append (h : Hole) : ∃ vh : ValHole, h = (Hole.ofRoot h.root).append vh := by
  induction h with
  | id i => exact ⟨.here, rfl⟩
  | abs absId idx => exact ⟨.here, rfl⟩
  | step h δ ih =>
    obtain ⟨vh, h_eq⟩ := ih
    refine ⟨.step vh δ, ?_⟩
    simp [Hole.root, ← h_eq]

/-- Structural characterization of `¬ h₁.IsPrefixOf h₂`:
    either `h₁.root ≠ h₂.root`, or `h₂` is a strict prefix of `h₁`, or `h₁` and `h₂` diverge at a common prefix `h₀`. -/
theorem not_isPrefixOf_cases {h₁ h₂ : Hole} (hnot : ¬ h₁.IsPrefixOf h₂) :
    h₁.root ≠ h₂.root ∨
    (∃ δ vh, h₁ = (h₂.step δ).append vh) ∨
    (∃ h₀ δ₁ δ₂ vh₁ vh₂, δ₁ ≠ δ₂ ∧ h₁ = (Hole.step h₀ δ₁).append vh₁ ∧ h₂ = (Hole.step h₀ δ₂).append vh₂) := by
  induction h₂ with
  | id i =>
    by_cases hroot : h₁.root = .id i
    · right; left
      obtain ⟨vh, h₁_eq⟩ := exists_root_append h₁
      rw [hroot] at h₁_eq
      rcases ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · exact False.elim (hnot (by rw [h₁_eq]; exact isPrefixOf_refl _))
      · exact ⟨δ₀, vh', by rw [h₁_eq, Hole.ofRoot, append_prepend]⟩
    · exact Or.inl hroot
  | abs absId idx =>
    by_cases hroot : h₁.root = .abs absId idx
    · right; left
      obtain ⟨vh, h₁_eq⟩ := exists_root_append h₁
      rw [hroot] at h₁_eq
      rcases ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · exact False.elim (hnot (by rw [h₁_eq]; exact isPrefixOf_refl _))
      · exact ⟨δ₀, vh', by rw [h₁_eq, Hole.ofRoot, append_prepend]⟩
    · exact Or.inl hroot
  | step h₂ δ₂ ih =>
    have hnot' : ¬ h₁.IsPrefixOf h₂ := fun hp => hnot (Or.inr hp)
    rcases ih hnot' with hroot | ⟨δ₁, vh₁, h₁_eq⟩ | ⟨h₀, δ₁, δ₂', vh₁, vh₂, hne, h₁_eq, h₂_eq⟩
    · exact Or.inl hroot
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
    either `h₁.root ≠ h₂.root`, or `h₁` and `h₂` diverge with `δ₁ ≠ δ₂` at a common prefix `h₀`. -/
theorem disjoint_cases {h₁ h₂ : Hole} (hdisj : h₁.Disjoint h₂) :
    h₁.root ≠ h₂.root ∨
    ∃ h₀ δ₁ δ₂ vh₁ vh₂, δ₁ ≠ δ₂ ∧ h₁ = (Hole.step h₀ δ₁).append vh₁ ∧ h₂ = (Hole.step h₀ δ₂).append vh₂ := by
  rcases not_isPrefixOf_cases hdisj.1 with hroot | ⟨δ, vh, h₁_eq⟩ | hdiv
  · exact Or.inl hroot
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

/-- Any successful hole update `Ω.update h w = some Ω'` is a root update `Ω.update (Hole.ofRoot h.root) v_root = some Ω'`. -/
theorem update_eq_update_root {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    ∃ v_root, Ω.update (Hole.ofRoot h.root) v_root = some Ω' := by
  induction h generalizing w Ω' with
  | id i => exact ⟨w, hupd⟩
  | abs absId idx => exact ⟨w, hupd⟩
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

/-- Updating a root `r₁` does not affect `lookup` at any hole with root `r₂ ≠ r₁`. -/
theorem lookup_of_update_root_ne {Ω Ω₁ : State} {r₁ : HoleRoot} {h₂ : Hole} {w₁ : Val}
    (hne : r₁ ≠ h₂.root) (hupd : Ω.update (Hole.ofRoot r₁) w₁ = some Ω₁) :
    Ω₁.lookup h₂ = Ω.lookup h₂ := by
  induction h₂ with
  | id i₂ =>
    cases r₁ with
    | id i₁ =>
      have hne_id : i₁ ≠ i₂ := fun h => hne (by subst h; rfl)
      simp only [Hole.ofRoot, update, Option.some.injEq] at hupd
      subst hupd
      exact set_ne Ω w₁ (Ne.symm hne_id)
    | abs absId₁ idx₁ =>
      simp only [Hole.ofRoot, update] at hupd
      cases hfind : Ω.findAbs? absId₁ with
      | none => simp [hfind] at hupd
      | some A =>
        simp only [hfind] at hupd
        split at hupd <;> try contradiction
        simp only [Option.some.injEq] at hupd
        subst hupd
        rfl
  | abs absId₂ idx₂ =>
    cases r₁ with
    | id i₁ =>
      simp only [Hole.ofRoot, update, Option.some.injEq] at hupd
      subst hupd
      rfl
    | abs absId₁ idx₁ =>
      simp only [Hole.ofRoot, update] at hupd
      cases hfind : Ω.findAbs? absId₁ with
      | none => simp [hfind] at hupd
      | some A₁ =>
        simp only [hfind] at hupd
        split at hupd <;> try contradiction
        rename_i hlt₁
        simp only [Option.some.injEq] at hupd
        subst hupd
        by_cases hEq : absId₂ = absId₁
        · subst hEq
          have hne_idx : idx₁ ≠ idx₂ := fun h => hne (by subst h; rfl)
          simp [lookup, findAbs?_updateAbsVals_self hfind, hfind, List.getElem?_set_ne hne_idx]
        · simp [lookup, findAbs?_updateAbsVals_ne Ω hEq]
  | step h₂ δ ih =>
    cases δ <;> simp [lookup, ih hne]

/-- Updating two distinct roots `r₁ ≠ r₂` commutes. -/
theorem update_root_comm_of_ne {Ω Ω₁ Ω₂ : State} {r₁ r₂ : HoleRoot} {w₁ w₂ : Val}
    (hne : r₁ ≠ r₂)
    (hupd₁ : Ω.update (Hole.ofRoot r₁) w₁ = some Ω₁)
    (hupd₂ : Ω.update (Hole.ofRoot r₂) w₂ = some Ω₂) :
    ∃ Ω₁₂, Ω₁.update (Hole.ofRoot r₂) w₂ = some Ω₁₂ ∧
      Ω₂.update (Hole.ofRoot r₁) w₁ = some Ω₁₂ := by
  cases r₁ with
  | id i₁ =>
    simp only [Hole.ofRoot, update, Option.some.injEq] at hupd₁
    subst hupd₁
    cases r₂ with
    | id i₂ =>
      have hne_id : i₁ ≠ i₂ := fun h => hne (by subst h; rfl)
      simp only [Hole.ofRoot, update, Option.some.injEq] at hupd₂
      subst hupd₂
      exact ⟨(Ω.set i₁ w₁).set i₂ w₂, rfl, by simp [Hole.ofRoot, update, set_set_comm Ω w₂ w₁ hne_id.symm]⟩
    | abs absId₂ idx₂ =>
      simp only [Hole.ofRoot, update] at hupd₂
      cases hfind : Ω.findAbs? absId₂ with
      | none => simp [hfind] at hupd₂
      | some A₂ =>
        simp only [hfind] at hupd₂
        split at hupd₂ <;> try contradiction
        rename_i hlt₂
        simp only [Option.some.injEq] at hupd₂
        subst hupd₂
        refine ⟨(Ω.set i₁ w₁).updateAbsVals absId₂ (A₂.vals.set idx₂ w₂), ?_, ?_⟩
        · simp [Hole.ofRoot, update, hfind, hlt₂]
        · simp [Hole.ofRoot, update, set_updateAbsVals]
  | abs absId₁ idx₁ =>
    simp only [Hole.ofRoot, update] at hupd₁
    cases hfind₁ : Ω.findAbs? absId₁ with
    | none => simp [hfind₁] at hupd₁
    | some A₁ =>
      simp only [hfind₁] at hupd₁
      split at hupd₁ <;> try contradiction
      rename_i hlt₁
      simp only [Option.some.injEq] at hupd₁
      subst hupd₁
      cases r₂ with
      | id i₂ =>
        simp only [Hole.ofRoot, update, Option.some.injEq] at hupd₂
        subst hupd₂
        refine ⟨(Ω.updateAbsVals absId₁ (A₁.vals.set idx₁ w₁)).set i₂ w₂, rfl, ?_⟩
        simp [Hole.ofRoot, update, hfind₁, hlt₁, set_updateAbsVals]
      | abs absId₂ idx₂ =>
        simp only [Hole.ofRoot, update] at hupd₂
        cases hfind₂ : Ω.findAbs? absId₂ with
        | none => simp [hfind₂] at hupd₂
        | some A₂ =>
          simp only [hfind₂] at hupd₂
          split at hupd₂ <;> try contradiction
          rename_i hlt₂
          simp only [Option.some.injEq] at hupd₂
          subst hupd₂
          by_cases hEq : absId₁ = absId₂
          · subst hEq
            rw [hfind₁] at hfind₂
            injection hfind₂ with hA_eq
            subst hA_eq
            have hne_idx : idx₁ ≠ idx₂ := fun h => hne (by subst h; rfl)
            refine ⟨Ω.updateAbsVals absId₁ ((A₁.vals.set idx₁ w₁).set idx₂ w₂), ?_, ?_⟩
            · simp [Hole.ofRoot, update, findAbs?_updateAbsVals_self hfind₁, hlt₂, updateAbsVals_updateAbsVals]
            · simp only [Hole.ofRoot, update, findAbs?_updateAbsVals_self hfind₁, List.length_set, hlt₁,
                ↓reduceIte, updateAbsVals_updateAbsVals, Option.some.injEq]
              rw [List.set_comm w₂ w₁ hne_idx.symm]
          · refine ⟨(Ω.updateAbsVals absId₁ (A₁.vals.set idx₁ w₁)).updateAbsVals absId₂ (A₂.vals.set idx₂ w₂), ?_, ?_⟩
            · simp [Hole.ofRoot, update, findAbs?_updateAbsVals_ne Ω (Ne.symm hEq), hfind₂, hlt₂]
            · simp [Hole.ofRoot, update, findAbs?_updateAbsVals_ne Ω hEq, hfind₁, hlt₁,
                updateAbsVals_comm Ω hEq]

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
    | step vh' δ' =>
      have hnone := lookup_append_none hlook vh'
      cases δ' <;> simp [Hole.append, update, hnone] at hupd

/-- If `Ω.update h w = some Ω'`, then `Ω.lookup (Hole.ofRoot h.root)` is `some`. -/
theorem lookup_root_isSome_of_update {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    ∀ {r : HoleRoot} {vh : ValHole}, h = (Hole.ofRoot r).append vh →
      (vh = .here ∨ ∃ v₀, Ω.lookup (Hole.ofRoot r) = some v₀) := by
  intro r vh heq
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
  · exact Or.inl rfl
  · right
    rw [Hole.append_prepend] at heq
    subst heq
    obtain ⟨u, hstep⟩ := lookup_step_isSome_of_update_append hupd
    cases δ₀ <;> simp only [lookup] at hstep <;> split at hstep <;> try contradiction
    all_goals rename_i hmatch; exact ⟨_, hmatch⟩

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
  rcases Hole.disjoint_cases hdisj with hroot | ⟨h₀, δ₁, δ₂, vh₁, vh₂, hne, rfl, rfl⟩
  · obtain ⟨v_root, hupd_root⟩ := update_eq_update_root hupd
    exact lookup_of_update_root_ne hroot hupd_root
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

/-- Updates at a root `r₁` and any hole `h₂` with `r₁ ≠ h₂.root` commute. -/
theorem update_root_comm_of_ne_root {Ω Ω₁ Ω₂ : State} {r₁ : HoleRoot} {h₂ : Hole} {w₁ w₂ : Val}
    (hne : r₁ ≠ h₂.root)
    (hupd₁ : Ω.update (Hole.ofRoot r₁) w₁ = some Ω₁)
    (hupd₂ : Ω.update h₂ w₂ = some Ω₂) :
    ∃ Ω₁₂, Ω₁.update h₂ w₂ = some Ω₁₂ ∧ Ω₂.update (Hole.ofRoot r₁) w₁ = some Ω₁₂ := by
  induction h₂ generalizing w₂ Ω₂ with
  | id i₂ =>
    exact update_root_comm_of_ne hne hupd₁ hupd₂
  | abs absId₂ idx₂ =>
    exact update_root_comm_of_ne hne hupd₁ hupd₂
  | step h₂ δ ih =>
    have hlook₂_eq : Ω₁.lookup h₂ = Ω.lookup h₂ := lookup_of_update_root_ne hne hupd₁
    cases δ <;> simp only [update] at hupd₂ ⊢ <;> rw [hlook₂_eq]
    · split at hupd₂ <;> try contradiction
      exact ih hne hupd₂
    · split at hupd₂ <;> try contradiction
      exact ih hne hupd₂
    · split at hupd₂ <;> try contradiction
      exact ih hne hupd₂
    · split at hupd₂ <;> try contradiction
      exact ih hne hupd₂
    · split at hupd₂ <;> try contradiction
      exact ih hne hupd₂
    · split at hupd₂ <;> try contradiction
      exact ih hne hupd₂

/-- Updates at two holes with distinct roots `h₁.root ≠ h₂.root` commute. -/
theorem update_comm_of_ne_root {Ω Ω₁ Ω₂ : State} {h₁ h₂ : Hole} {w₁ w₂ : Val}
    (hne : h₁.root ≠ h₂.root)
    (hupd₁ : Ω.update h₁ w₁ = some Ω₁)
    (hupd₂ : Ω.update h₂ w₂ = some Ω₂) :
    ∃ Ω₁₂, Ω₁.update h₂ w₂ = some Ω₁₂ ∧ Ω₂.update h₁ w₁ = some Ω₁₂ := by
  induction h₁ generalizing w₁ Ω₁ with
  | id i₁ =>
    exact update_root_comm_of_ne_root hne hupd₁ hupd₂
  | abs absId₁ idx₁ =>
    exact update_root_comm_of_ne_root hne hupd₁ hupd₂
  | step h₁ δ ih =>
    obtain ⟨v_root₂, hupd_root₂⟩ := update_eq_update_root hupd₂
    have hlook₁_eq : Ω₂.lookup h₁ = Ω.lookup h₁ :=
      lookup_of_update_root_ne (Ne.symm hne) hupd_root₂
    cases δ <;> simp only [update] at hupd₁ ⊢ <;> rw [hlook₁_eq]
    · split at hupd₁ <;> try contradiction
      exact ih hne hupd₁
    · split at hupd₁ <;> try contradiction
      exact ih hne hupd₁
    · split at hupd₁ <;> try contradiction
      exact ih hne hupd₁
    · split at hupd₁ <;> try contradiction
      exact ih hne hupd₁
    · split at hupd₁ <;> try contradiction
      exact ih hne hupd₁
    · split at hupd₁ <;> try contradiction
      exact ih hne hupd₁

/-- Updates at disjoint holes `h₁` and `h₂` commute. -/
theorem update_comm_of_disjoint {Ω Ω₁ Ω₂ : State} {h₁ h₂ : Hole} {w₁ w₂ : Val}
    (hdisj : h₁.Disjoint h₂)
    (hupd₁ : Ω.update h₁ w₁ = some Ω₁)
    (hupd₂ : Ω.update h₂ w₂ = some Ω₂) :
    ∃ Ω₁₂, Ω₁.update h₂ w₂ = some Ω₁₂ ∧ Ω₂.update h₁ w₁ = some Ω₁₂ := by
  rcases Hole.disjoint_cases hdisj with hroot | ⟨h₀, δ₁, δ₂, vh₁, vh₂, hne, rfl, rfl⟩
  · exact update_comm_of_ne_root hroot hupd₁ hupd₂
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
  simp

theorem erase_ne (Ω : State) {id id' : Ident} (hne : id' ≠ id) :
    (Ω.erase id) id' = Ω id' := by
  simp [hne]

@[simp]
theorem findAbs?_erase (Ω : State) (id : Ident) (absId : AbsId) :
    (Ω.erase id).findAbs? absId = Ω.findAbs? absId := rfl

@[simp]
theorem erase_updateAbsVals (Ω : State) (id : Ident) (absId : AbsId) (vals' : List Val) :
    (Ω.updateAbsVals absId vals').erase id = (Ω.erase id).updateAbsVals absId vals' := rfl

theorem lookup_erase_ne_root (Ω : State) {h : Hole} {id : Ident} (hne : h.root ≠ .id id) :
    (Ω.erase id).lookup h = Ω.lookup h := by
  induction h with
  | id i =>
    simp [Hole.root] at hne
    simp [lookup, erase_ne Ω hne]
  | abs _ _ => rfl
  | step h δ ih =>
    cases δ <;> simp [lookup, ih hne]

theorem erase_set_ne (Ω : State) {id₁ id₂ : Ident} (w : Val) (hne : id₁ ≠ id₂) :
    (Ω.set id₁ w).erase id₂ = (Ω.erase id₂).set id₁ w := by
  apply State.ext
  · intro id'
    simp only [set_apply, erase_apply]
    by_cases h₁ : id' == id₁ <;> by_cases h₂ : id' == id₂
    · have e₁ : id' = id₁ := eq_of_beq h₁
      have e₂ : id' = id₂ := eq_of_beq h₂
      exact False.elim (hne (e₁.symm.trans e₂))
    · simp [h₁, h₂]
    · simp [h₁, h₂]
    · simp [h₁, h₂]
  · rfl

theorem erase_set_self (Ω : State) (id : Ident) (w : Val) :
    (Ω.set id w).erase id = Ω.erase id := by
  apply State.ext
  · intro id'
    simp only [set_apply, erase_apply]
    split <;> rfl
  · rfl

theorem update_erase_ne_root (Ω : State) {h : Hole} {id : Ident} (w : Val) (hne : h.root ≠ .id id) :
    (Ω.erase id).update h w = (Ω.update h w).map (fun Ω' => Ω'.erase id) := by
  induction h generalizing w with
  | id i =>
    simp [Hole.root] at hne
    simp [update, erase_set_ne Ω w hne]
  | abs absId idx =>
    simp only [update, findAbs?_erase]
    cases Ω.findAbs? absId with
    | none => rfl
    | some A =>
      split <;> simp [erase_updateAbsVals]
  | step h δ ih =>
    have hlook_eq := lookup_erase_ne_root Ω (h := h) hne
    cases δ <;> simp only [update] <;> rw [hlook_eq]
    · split <;> simp [ih _ hne]
    · split <;> simp [ih _ hne]
    · split <;> simp [ih _ hne]
    · split <;> simp [ih _ hne]
    · split <;> simp [ih _ hne]
    · split <;> simp [ih _ hne]

theorem erase_comm (Ω : State) (id₁ id₂ : Ident) :
    (Ω.erase id₁).erase id₂ = (Ω.erase id₂).erase id₁ := by
  apply State.ext
  · intro id'
    simp only [State.erase_apply]
    by_cases h₁ : id' == id₁ <;> by_cases h₂ : id' == id₂ <;> simp [h₁, h₂]
  · rfl

theorem erase_idem (Ω : State) (id : Ident) :
    (Ω.erase id).erase id = Ω.erase id := by
  apply State.ext
  · intro id'
    simp only [State.erase_apply]
    split <;> simp_all
  · rfl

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

theorem isAtomic_sym (σ : SymId) (τ : Ty) : (Val.sym σ τ).IsAtomic := by
  intro δ; cases δ <;> rfl

theorem isAtomic_ignored (τ : Ty) : (Val.ignored τ).IsAtomic := by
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

/-- Number of steps in a `ValHole`. -/
def ValHole.depth : ValHole → Nat
  | .here => 0
  | .step vh _ => vh.depth + 1

namespace Hole

/-- Number of steps in a `Hole`. -/
def depth : Hole → Nat
  | .id _ | .abs _ _ => 0
  | .step h _ => h.depth + 1

@[simp]
theorem depth_append (h : Hole) (vh : ValHole) :
    (h.append vh).depth = h.depth + vh.depth := by
  induction vh with
  | here => simp [ValHole.depth]
  | step vh _ ih =>
    simp [Hole.append, Hole.depth, ValHole.depth, ih, Nat.add_assoc]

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

/-- If `Ω.lookup h₀ = some v₀` where `v₀` only admits step `δ₀` (such as `.borrowMut` or `.loanShr`),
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

/-- Collapse a specific step `(h_target, δ_old)` to `h_target` along a hole path. -/
def unwrapStepAt : Hole → Hole → ValStep → Hole
  | .id i, _, _ => .id i
  | .abs absId idx, _, _ => .abs absId idx
  | .step h δ, h_target, δ_old =>
    if h = h_target ∧ δ = δ_old then
      h_target
    else
      .step (unwrapStepAt h h_target δ_old) δ

theorem unwrapStepAt_eq_self_of_not_step_isPrefixOf
    {h_target h : Hole} {δ_old : ValStep}
    (hnot : ¬ (Hole.step h_target δ_old).IsPrefixOf h) :
    h.unwrapStepAt h_target δ_old = h := by
  induction h with
  | id i => rfl
  | abs _ _ => rfl
  | step h δ ih =>
    simp only [IsPrefixOf, not_or] at hnot
    have hne : ¬ (h = h_target ∧ δ = δ_old) := by
      rintro ⟨rfl, rfl⟩; exact hnot.1 rfl
    simp [unwrapStepAt, hne, ih hnot.2]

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

end Hole

/-! ## Finite-Domain Freshness Existence (`FreshLoan`, `FreshSym`, `FreshAbsId`, `Unnamed`) -/

/-- Maximum loan identifier occurring anywhere in a value `v` (or `0` if none). -/
def Val.maxLoan : Val → Nat
  | .lit _ | .bot _ | .sym _ _ | .ignored _ => 0
  | .left v _ | .right v _ => v.maxLoan
  | .pair v₀ v₁ => max v₀.maxLoan v₁.maxLoan
  | .loanMut ℓ _ | .borrowShr ℓ | .borrowRes ℓ => ℓ
  | .borrowMut ℓ v | .loanShr ℓ v => max ℓ v.maxLoan

theorem Val.containsLoan_false_of_maxLoan_lt {v : Val} {ℓ₀ : Loan}
    (h : v.maxLoan < ℓ₀) :
    v.containsLoan ℓ₀ = Bool.false := by
  induction v with
  | lit _ | bot _ | sym _ _ | ignored _ => rfl
  | left v _ ih | right v _ ih => exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.maxLoan, Nat.max_lt] at h
    simp [Val.containsLoan, ih₀ h.1, ih₁ h.2]
  | loanMut ℓ _ | borrowShr ℓ | borrowRes ℓ =>
    simp only [Val.maxLoan] at h
    exact beq_false_of_ne (Nat.ne_of_gt h)
  | borrowMut ℓ v ih | loanShr ℓ v ih =>
    simp only [Val.maxLoan, Nat.max_lt] at h
    have hne : (ℓ₀ == ℓ) = Bool.false := beq_false_of_ne (Nat.ne_of_gt h.1)
    simp [Val.containsLoan, hne, ih h.2]

theorem Val.le_maxLoan_of_containsLoan {v : Val} {ℓ : Loan}
    (h : v.containsLoan ℓ = Bool.true) :
    ℓ ≤ v.maxLoan := by
  cases hle : Nat.decLe ℓ v.maxLoan with
  | isTrue hle' => exact hle'
  | isFalse hgt =>
    have hlt : v.maxLoan < ℓ := Nat.lt_of_not_le hgt
    rw [Val.containsLoan_false_of_maxLoan_lt hlt] at h
    contradiction

/-- Maximum loan identifier occurring anywhere in `Ω` (or `0` if none). -/
def State.maxLoan (Ω : State) : Nat :=
  max
    ((Iris.Std.FiniteMap.toList (M := StateF) Ω.env).foldr (fun kv acc => max kv.2.maxLoan acc) 0)
    (Ω.abs.foldr (fun A acc => max (A.vals.foldr (fun v acc' => max v.maxLoan acc') 0) acc) 0)

theorem foldr_val_maxLoan_le {vs : List Val} {v : Val} (hv : v ∈ vs) :
    v.maxLoan ≤ vs.foldr (fun v acc => max v.maxLoan acc) 0 := by
  induction vs with
  | nil => nomatch hv
  | cons hd tl ih =>
    rcases List.mem_cons.mp hv with rfl | htl
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

theorem foldr_abs_maxLoan_le {As : List RegionAbs} {A : RegionAbs} {v : Val}
    (hA : A ∈ As) (hv : v ∈ A.vals) :
    v.maxLoan ≤ As.foldr (fun A acc => max (A.vals.foldr (fun v acc' => max v.maxLoan acc') 0) acc) 0 := by
  induction As with
  | nil => nomatch hA
  | cons hd tl ih =>
    rcases List.mem_cons.mp hA with rfl | htl
    · exact Nat.le_trans (foldr_val_maxLoan_le hv) (Nat.le_max_left _ _)
    · exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

theorem foldr_env_maxLoan_le {xs : List (Ident × Val)} {id : Ident} {v : Val}
    (hmem : (id, v) ∈ xs) :
    v.maxLoan ≤ xs.foldr (fun kv acc => max kv.2.maxLoan acc) 0 := by
  induction xs with
  | nil => nomatch hmem
  | cons hd tl ih =>
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

theorem State.le_maxLoan_of_containsLoan {Ω : State} {ℓ : Loan}
    (h : Ω.containsLoan ℓ) :
    ℓ ≤ Ω.maxLoan := by
  rcases h with ⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩
  · have hmem : (id, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mpr hlook
    exact Nat.le_trans (Val.le_maxLoan_of_containsLoan hcon)
      (Nat.le_trans (foldr_env_maxLoan_le hmem) (Nat.le_max_left _ _))
  · simp only [RegionAbs.containsLoan, List.any_eq_true] at hcon
    obtain ⟨v, hv, hcon_v⟩ := hcon
    exact Nat.le_trans (Val.le_maxLoan_of_containsLoan hcon_v)
      (Nat.le_trans (foldr_abs_maxLoan_le hA hv) (Nat.le_max_right _ _))

theorem State.freshLoan_of_maxLoan_lt {Ω : State} {ℓ : Loan}
    (h : Ω.maxLoan < ℓ) :
    Ω.FreshLoan ℓ := by
  intro hcon
  exact Nat.not_lt_of_ge (State.le_maxLoan_of_containsLoan hcon) h

/-- For any `bound : Nat`, there exists a loan `ℓ > bound` that is fresh in `Ω` (both `env` and `abs`). -/
theorem State.exists_fresh_loan_gt (Ω : State) (bound : Nat) :
    ∃ ℓ : Loan, bound < ℓ ∧ Ω.FreshLoan ℓ :=
  ⟨max bound Ω.maxLoan + 1, by omega, State.freshLoan_of_maxLoan_lt (by omega)⟩

/-- Maximum symbolic value ID occurring anywhere in a value `v` (or `0` if none). -/
def Val.maxSym : Val → Nat
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ | .borrowRes _ | .ignored _ => 0
  | .sym σ _ => σ
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.maxSym
  | .pair v₀ v₁ => max v₀.maxSym v₁.maxSym

theorem Val.containsSym_false_of_maxSym_lt {v : Val} {σ₀ : SymId}
    (h : v.maxSym < σ₀) :
    v.containsSym σ₀ = Bool.false := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | ignored _ => rfl
  | sym σ _ =>
    simp only [Val.maxSym] at h
    exact beq_false_of_ne (Nat.ne_of_gt h)
  | left v _ ih | right v _ ih | borrowMut _ v ih | loanShr _ v ih =>
    exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.maxSym, Nat.max_lt] at h
    simp [Val.containsSym, ih₀ h.1, ih₁ h.2]

theorem Val.le_maxSym_of_containsSym {v : Val} {σ : SymId}
    (h : v.containsSym σ = Bool.true) :
    σ ≤ v.maxSym := by
  cases hle : Nat.decLe σ v.maxSym with
  | isTrue hle' => exact hle'
  | isFalse hgt =>
    have hlt : v.maxSym < σ := Nat.lt_of_not_le hgt
    rw [Val.containsSym_false_of_maxSym_lt hlt] at h
    contradiction

/-- Maximum symbolic ID occurring anywhere in `Ω` (or `0` if none). -/
def State.maxSym (Ω : State) : Nat :=
  max
    ((Iris.Std.FiniteMap.toList (M := StateF) Ω.env).foldr (fun kv acc => max kv.2.maxSym acc) 0)
    (Ω.abs.foldr (fun A acc => max (A.vals.foldr (fun v acc' => max v.maxSym acc') 0) acc) 0)

theorem foldr_val_maxSym_le {vs : List Val} {v : Val} (hv : v ∈ vs) :
    v.maxSym ≤ vs.foldr (fun v acc => max v.maxSym acc) 0 := by
  induction vs with
  | nil => nomatch hv
  | cons hd tl ih =>
    rcases List.mem_cons.mp hv with rfl | htl
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

theorem foldr_abs_maxSym_le {As : List RegionAbs} {A : RegionAbs} {v : Val}
    (hA : A ∈ As) (hv : v ∈ A.vals) :
    v.maxSym ≤ As.foldr (fun A acc => max (A.vals.foldr (fun v acc' => max v.maxSym acc') 0) acc) 0 := by
  induction As with
  | nil => nomatch hA
  | cons hd tl ih =>
    rcases List.mem_cons.mp hA with rfl | htl
    · exact Nat.le_trans (foldr_val_maxSym_le hv) (Nat.le_max_left _ _)
    · exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

theorem foldr_env_maxSym_le {xs : List (Ident × Val)} {id : Ident} {v : Val}
    (hmem : (id, v) ∈ xs) :
    v.maxSym ≤ xs.foldr (fun kv acc => max kv.2.maxSym acc) 0 := by
  induction xs with
  | nil => nomatch hmem
  | cons hd tl ih =>
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

theorem State.le_maxSym_of_containsSym {Ω : State} {σ : SymId}
    (h : Ω.containsSym σ) :
    σ ≤ Ω.maxSym := by
  rcases h with ⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩
  · have hmem : (id, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mpr hlook
    exact Nat.le_trans (Val.le_maxSym_of_containsSym hcon)
      (Nat.le_trans (foldr_env_maxSym_le hmem) (Nat.le_max_left _ _))
  · simp only [RegionAbs.containsSym, List.any_eq_true] at hcon
    obtain ⟨v, hv, hcon_v⟩ := hcon
    exact Nat.le_trans (Val.le_maxSym_of_containsSym hcon_v)
      (Nat.le_trans (foldr_abs_maxSym_le hA hv) (Nat.le_max_right _ _))

theorem State.freshSym_of_maxSym_lt {Ω : State} {σ : SymId}
    (h : Ω.maxSym < σ) :
    Ω.FreshSym σ := by
  intro hcon
  exact Nat.not_lt_of_ge (State.le_maxSym_of_containsSym hcon) h

/-- For any `bound : Nat`, there exists a symbolic ID `σ > bound` that is fresh in `Ω`. -/
theorem State.exists_fresh_sym_gt (Ω : State) (bound : Nat) :
    ∃ σ : SymId, bound < σ ∧ Ω.FreshSym σ :=
  ⟨max bound Ω.maxSym + 1, by omega, State.freshSym_of_maxSym_lt (by omega)⟩

/-- Maximum region abstraction ID occurring in `Ω.abs` (or `0` if none). -/
def State.maxAbsId (Ω : State) : Nat :=
  Ω.abs.foldr (fun A acc => max A.absId acc) 0

theorem foldr_abs_maxAbsId_le {As : List RegionAbs} {A : RegionAbs}
    (hA : A ∈ As) :
    A.absId ≤ As.foldr (fun A acc => max A.absId acc) 0 := by
  induction As with
  | nil => nomatch hA
  | cons hd tl ih =>
    rcases List.mem_cons.mp hA with rfl | htl
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

theorem State.le_maxAbsId_of_containsAbsId {Ω : State} {absId : AbsId}
    (h : Ω.containsAbsId absId) :
    absId ≤ Ω.maxAbsId := by
  obtain ⟨A, hA, rfl⟩ := h
  exact foldr_abs_maxAbsId_le hA

theorem State.freshAbsId_of_maxAbsId_lt {Ω : State} {absId : AbsId}
    (h : Ω.maxAbsId < absId) :
    Ω.FreshAbsId absId := by
  intro hcon
  exact Nat.not_lt_of_ge (State.le_maxAbsId_of_containsAbsId hcon) h

/-- For any `bound : Nat`, there exists a region abstraction ID `absId > bound` that is fresh in `Ω`. -/
theorem State.exists_fresh_absId_gt (Ω : State) (bound : Nat) :
    ∃ absId : AbsId, bound < absId ∧ Ω.FreshAbsId absId :=
  ⟨max bound Ω.maxAbsId + 1, by omega, State.freshAbsId_of_maxAbsId_lt (by omega)⟩

private def listMaxUnnamed : List (Ident × Val) → Nat
  | [] => 0
  | (.unnamed u, _) :: xs => max u (listMaxUnnamed xs)
  | (.var _, _) :: xs => listMaxUnnamed xs

private theorem le_listMaxUnnamed {xs : List (Ident × Val)} {u : Unnamed} {v : Val}
    (hmem : (Ident.unnamed u, v) ∈ xs) :
    u ≤ listMaxUnnamed xs := by
  induction xs with
  | nil => nomatch hmem
  | cons hd tl ih =>
    rcases hd with ⟨id, v'⟩
    cases id with
    | unnamed u' =>
      rcases List.mem_cons.mp hmem with hhd | htl
      · cases hhd; exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)
    | var x' =>
      rcases List.mem_cons.mp hmem with hhd | htl
      · nomatch hhd
      · exact ih htl

/-- Maximum anonymous variable index occurring in `Ω.env` (or `0` if none). -/
def State.maxUnnamed (Ω : State) : Nat :=
  listMaxUnnamed (Iris.Std.FiniteMap.toList (M := StateF) Ω.env)

theorem State.unnamed_eq_none_of_maxUnnamed_lt {Ω : State} {u : Unnamed}
    (h : Ω.maxUnnamed < u) :
    Ω (.unnamed u) = none := by
  cases hget : Ω (.unnamed u) with
  | none => rfl
  | some v =>
    have hmem : (Ident.unnamed u, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := .unnamed u) (v := v)).mpr hget
    have hle : u ≤ Ω.maxUnnamed := le_listMaxUnnamed hmem
    exact False.elim (Nat.not_lt_of_ge hle h)

theorem State.le_maxUnnamed_of_isSome {Ω : State} {u : Unnamed}
    (h : (Ω (.unnamed u)).isSome = Bool.true) :
    u ≤ Ω.maxUnnamed := by
  cases hle : Nat.decLe u Ω.maxUnnamed with
  | isTrue hle' => exact hle'
  | isFalse hgt =>
    have hlt : Ω.maxUnnamed < u := Nat.lt_of_not_le hgt
    rw [Ω.unnamed_eq_none_of_maxUnnamed_lt hlt] at h
    contradiction

/-- For any `bound : Nat`, there exists a fresh anonymous variable `u > bound` with `Ω (.unnamed u) = none`. -/
theorem State.exists_fresh_unnamed_gt (Ω : State) (bound : Nat) :
    ∃ u : Unnamed, bound < u ∧ Ω (.unnamed u) = none :=
  ⟨max bound Ω.maxUnnamed + 1, by omega, Ω.unnamed_eq_none_of_maxUnnamed_lt (by omega)⟩

/-- There always exists a fresh anonymous variable `u : Unnamed` with `Ω (.unnamed u) = none`. -/
theorem State.exists_fresh_unnamed (Ω : State) :
    ∃ u : Unnamed, Ω (.unnamed u) = none := by
  obtain ⟨u, _, hu⟩ := Ω.exists_fresh_unnamed_gt 0
  exact ⟨u, hu⟩

/-- Given two states `Ω₁` and `Ω₂`, there exists a fresh `u : Unnamed` unbound in both. -/
theorem State.exists_common_fresh_unnamed (Ω₁ Ω₂ : State) :
    ∃ u : Unnamed, Ω₁ (.unnamed u) = none ∧ Ω₂ (.unnamed u) = none :=
  ⟨max Ω₁.maxUnnamed Ω₂.maxUnnamed + 1,
    Ω₁.unnamed_eq_none_of_maxUnnamed_lt (by omega),
    Ω₂.unnamed_eq_none_of_maxUnnamed_lt (by omega)⟩

/-! ## `StateRel` Variable Domain Invariants -/

@[simp]
theorem State.substLoan_eq_none_iff (Ω : State) (id : Ident) (ℓ_new ℓ_old : Loan) :
    (Ω.substLoan ℓ_new ℓ_old) id = none ↔ Ω id = none := by
  simp

theorem State.update_eq_none_of_eq_none {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') {id : Ident} (hnone : Ω' id = none) :
    Ω id = none := by
  by_cases hr : h.root = .id id
  · obtain ⟨v₀, hv₀⟩ := update_root_id_isSome hupd hr
    rw [hnone] at hv₀
    contradiction
  · rw [← update_apply_ne_root hupd hr, hnone]

theorem State.root_ne_id_of_lookup_of_eq_none {Ω : State} {h : Hole} {v : Val} {id : Ident}
    (hlook : Ω.lookup h = some v) (hnone : Ω id = none) :
    h.root ≠ .id id := by
  intro hr
  obtain ⟨v₀, hv₀⟩ := lookup_root_isSome hlook
  rw [hr] at hv₀
  simp [Hole.ofRoot, lookup, hnone] at hv₀

theorem State.updateAll_eq_none_of_eq_none {Ω Ω' : State} {hs : List Hole} {w : Val}
    (hupds : Ω.updateAll hs w = some Ω') {id : Ident} (hnone : Ω' id = none) :
    Ω id = none := by
  induction hs generalizing Ω with
  | nil =>
    simp [updateAll] at hupds
    subst hupds
    exact hnone
  | cons h hs ih =>
    simp only [updateAll] at hupds
    cases hupd₁ : Ω.update h w with
    | none => simp [hupd₁] at hupds
    | some Ω₁ =>
      simp only [hupd₁] at hupds
      exact update_eq_none_of_eq_none hupd₁ (ih hupds)

theorem State.updateAll_apply_of_forall_root_ne {Ω Ω' : State} {hs : List Hole} {w : Val} {id : Ident}
    (hupds : Ω.updateAll hs w = some Ω') (hne : ∀ h ∈ hs, h.root ≠ .id id) :
    Ω' id = Ω id := by
  induction hs generalizing Ω with
  | nil =>
    simp [updateAll] at hupds
    subst hupds
    rfl
  | cons h hs ih =>
    simp only [updateAll] at hupds
    cases hupd₁ : Ω.update h w with
    | none => simp [hupd₁] at hupds
    | some Ω₁ =>
      simp only [hupd₁] at hupds
      rw [ih hupds (fun h' hh' => hne h' (.tail h hh')),
          update_apply_ne_root hupd₁ (hne h (.head hs))]

theorem State.forall_root_ne_of_lookupAll_of_eq_none {Ω : State} {hs : List Hole} {v : Val} {id : Ident}
    (hlooks : Ω.lookupAll hs v) (hnone : Ω id = none) :
    ∀ h ∈ hs, h.root ≠ .id id := by
  intro h hh
  exact root_ne_id_of_lookup_of_eq_none (hlooks h hh) hnone

/-- `StateRel` preserves named variable domain membership (`Ω_l (.var x) = none ↔ Ω_r (.var x) = none`). -/
theorem RewriteBorrowShr.eq_none_iff {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁) (id : Ident) :
    Ω₀ id = none ↔ Ω₁ id = none := by
  induction hrew with
  | refl => exact Iff.rfl
  | step _ hlook hupd _ ih => exact ih.trans (State.update_eq_none_iff hlook hupd id).symm

theorem RewriteBorrowShrRes.eq_none_iff {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁) (id : Ident) :
    Ω₀ id = none ↔ Ω₁ id = none := by
  induction hrew with
  | refl => exact Iff.rfl
  | stepShr _ hlook hupd _ ih => exact ih.trans (State.update_eq_none_iff hlook hupd id).symm
  | stepRes _ hlook hupd _ ih => exact ih.trans (State.update_eq_none_iff hlook hupd id).symm

theorem RewriteBorrowShrList.eq_none_iff {splits : List (Loan × Loan)} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShrList splits Ω₀ Ω₁) (id : Ident) :
    Ω₀ id = none ↔ Ω₁ id = none := by
  induction hrew with
  | nil _ => exact Iff.rfl
  | cons hstep _ ih => exact (hstep.eq_none_iff id).trans ih

theorem StateRel.var_eq_none_iff {Ω_l Ω_r : State} (hrel : StateRel Ω_l Ω_r) (x : Var) :
    Ω_l (.var x) = none ↔ Ω_r (.var x) = none := by
  induction hrel with
  | refl _ => exact Iff.rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | toSymbolic hlook _ _ hupd _ _ _ =>
    exact (State.update_eq_none_iff hlook hupd (.var x)).symm
  | moveValue hlook _ _ _ hupd _ _ =>
    have h₁ := (State.update_eq_none_iff hlook hupd (.var x)).symm
    simpa using h₁
  | toAbs _ _ _ _ =>
    simp
  | mergeAbs _ _ _ _ _ _ _ _ _ =>
    exact Iff.rfl
  | clearAbs _ _ _ =>
    exact Iff.rfl
  | freshMutLoan hlook _ hupd _ _ _ _ =>
    have h₁ := (State.update_eq_none_iff hlook hupd (.var x)).symm
    simpa using h₁
  | freshSharedLoan hlook _ hupd _ _ _ =>
    exact (State.update_eq_none_iff hlook hupd (.var x)).symm
  | reborrowMutBorrow hlook _ hupd _ _ _ =>
    have h₁ := (State.update_eq_none_iff hlook hupd (.var x)).symm
    simpa using h₁
  | freshSharedBorrow _ _ =>
    simp
  | reborrowSharedLoan hlook _ _ _ hupd _ hrew _ _ _ _ _ _ _ hrewSplits =>
    have h₁ := ((State.update_eq_none_iff hlook hupd (.var x)).symm).trans (hrew.eq_none_iff (.var x))
    have h₂ := h₁.trans (hrewSplits.eq_none_iff (.var x))
    simpa using h₂
  | absEndSharedLoan _ hlook _ hupd _ _ =>
    exact (State.update_eq_none_iff hlook hupd (.var x)).symm
  | absEndDupSharedBorrow _ _ _ _ =>
    exact Iff.rfl
  | reborrowSharedBorrow hloan _ _ _ hupd hrew _ _ _ _ _ _ hrewSplits =>
    have h₁ := ((State.update_eq_none_iff hloan hupd (.var x)).symm).trans (hrew.eq_none_iff (.var x))
    have h₂ := h₁.trans (hrewSplits.eq_none_iff (.var x))
    simpa using h₂
  | absClearValue _ _ _ _ =>
    exact Iff.rfl
  | absDeconstructPair _ _ _ _ _ =>
    exact Iff.rfl
  | absDeconstructSum _ _ _ _ _ =>
    exact Iff.rfl
  | anonValue _ _ =>
    simp
  | absPerm _ _ _ =>
    exact Iff.rfl
  | substLoan _ _ =>
    simp

/-- `StateRel` preserves variable domain membership (`Ω_l.inDom x ↔ Ω_r.inDom x`). -/
theorem StateRel.inDom_iff {Ω_l Ω_r : State} (hrel : StateRel Ω_l Ω_r) (x : Var) :
    Ω_l.inDom x ↔ Ω_r.inDom x := by
  simp only [State.inDom, Option.isSome_iff_ne_none, ne_eq, hrel.var_eq_none_iff x]

/-- `StateRel` preserves `State.freshVarShift` since `Ω_l` and `Ω_r` have the same bound program variables. -/
theorem StateRel.freshVarShift_eq {Ω_l Ω_r : State} (hrel : StateRel Ω_l Ω_r) :
    Ω_l.freshVarShift = Ω_r.freshVarShift := by
  apply State.freshVarShift_eq_of_var_dom_iff
  intro x
  exact hrel.inDom_iff x

/-! ## Canonical Size-Matching Type (`Ty.ofSize`), Fresh Named Variables, and `ValStateRel` -/

/-- Canonical type of a given positive size in memory cells. -/
def Ty.ofSize : Nat → Ty
  | 0 | 1 => .int
  | n + 2 => .pair .int (Ty.ofSize (n + 1))

theorem Ty.sizeof_ofSize {n : Nat} (hn : 1 ≤ n) : (Ty.ofSize n).sizeof = n := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ k =>
      simp only [Ty.ofSize, Ty.sizeof]
      have hk := ih (by omega)
      omega

theorem Val.sizeof_ofSize (v : Val) : v.sizeof = (Ty.ofSize v.sizeof).sizeof :=
  (Ty.sizeof_ofSize v.sizeof_pos).symm

theorem State.fresh_of_freshVarShift_le {Ω : State} {k : Nat} (hle : Ω.freshVarShift ≤ k) (x : Var) :
    Ω (.var (shiftVar k x)) = none := by
  cases h : Ω (.var (shiftVar k x)) with
  | none => rfl
  | some v =>
    have hlen := (Ω.freshVarShift_le_iff k).mp hle (shiftVar k x) (by simp [h])
    rw [shiftVar_length] at hlen
    omega

/-- Given two states `Ω₁`, `Ω₂` and a variable `avoid : Var`, there exists a fresh variable `x ≠ avoid`
    with `Ω₁ (.var x) = none` and `Ω₂ (.var x) = none`. -/
theorem State.exists_fresh_var_ne (Ω₁ Ω₂ : State) (avoid : Var) :
    ∃ x : Var, x ≠ avoid ∧ Ω₁ (.var x) = none ∧ Ω₂ (.var x) = none := by
  let k := max Ω₁.freshVarShift (max Ω₂.freshVarShift (avoid.toList.length + 1))
  refine ⟨shiftVar k "_tmp", ?_, ?_, ?_⟩
  · intro heq
    have hlen := congrArg (fun s : String => s.toList.length) heq
    rw [shiftVar_length] at hlen
    have hk : avoid.toList.length + 1 ≤ k :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    omega
  · exact State.fresh_of_freshVarShift_le (Nat.le_max_left _ _) "_tmp"
  · exact State.fresh_of_freshVarShift_le
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) "_tmp"

theorem State.erase_set_comm (Ω : State) {id₁ id₂ : Ident} (v : Val) (hne : id₁ ≠ id₂) :
    (Ω.set id₁ v).erase id₂ = (Ω.erase id₂).set id₁ v := by
  apply State.ext
  · intro id'
    simp only [State.set_apply, State.erase_apply]
    by_cases h₁ : id' == id₁ <;> by_cases h₂ : id' == id₂
    · have e₁ := eq_of_beq h₁
      have e₂ := eq_of_beq h₂
      exact False.elim (hne (e₁.symm.trans e₂))
    · simp [h₁, h₂]
    · simp [h₁, h₂]
    · simp [h₁, h₂]
  · rfl

/-- Any anonymous variable `.unnamed u` holding a value `v` with no loans or borrows
    (such as `.bot τ`) can be erased via `StateRel.toAbs` with `ToAbs.empty`. -/
theorem StateRel.erase_unnamed_of_hasNoLoansOrBorrows {Ω : State} {u : Unnamed} {v : Val}
    (hlook : Ω (.unnamed u) = some v) (hplain : v.hasNoLoansOrBorrows = Bool.true) :
    StateRel Ω (Ω.erase (.unnamed u)) := by
  have h := StateRel.toAbs hlook (ToAbs.empty hplain) List.nodup_nil (by intro A hA; nomatch hA)
  have heq : (Ω.erase (.unnamed u)).pushAbsList [] = Ω.erase (.unnamed u) := by
    cases Ω; simp [State.pushAbsList, State.erase]
  rwa [heq] at h

/-- Any anonymous binding `_u₁ ↦ v` where `v` has no outer loans (`v.hasOuterLoan = false`)
    can be renamed to any other fresh anonymous binding `_u₂ ↦ v` via `StateRel.moveValue` + `StateRel.toAbs`. -/
theorem StateRel.rename_unnamed {Ω : State} {u₁ u₂ : Unnamed} {v : Val}
    (hu₁ : Ω (.unnamed u₁) = none) (hu₂ : Ω (.unnamed u₂) = none)
    (hnoOuter : v.hasOuterLoan = Bool.false) :
    StateRel (Ω.set (.unnamed u₁) v) (Ω.set (.unnamed u₂) v) := by
  by_cases heq : u₁ = u₂
  · subst heq; exact StateRel.refl _
  · have hne : Ident.unnamed u₁ ≠ .unnamed u₂ := fun h => heq (Ident.unnamed.inj h)
    let τ := Ty.ofSize v.sizeof
    have hlook₁ : (Ω.set (.unnamed u₁) v).lookup (.id (.unnamed u₁)) = some v :=
      Ω.set_self (.unnamed u₁) v
    have hupd₁ : (Ω.set (.unnamed u₁) v).update (.id (.unnamed u₁)) (.bot τ) =
        some (Ω.set (.unnamed u₁) (.bot τ)) := by
      simp [State.update, State.set_set_self]
    have hfresh₂ : (Ω.set (.unnamed u₁) (.bot τ)) (.unnamed u₂) = none := by
      rw [State.set_ne _ _ hne.symm, hu₂]
    have hstep₁ : StateRel (Ω.set (.unnamed u₁) v) ((Ω.set (.unnamed u₁) (.bot τ)).set (.unnamed u₂) v) :=
      StateRel.moveValue hlook₁ hnoOuter rfl rfl hupd₁ hfresh₂ (Val.sizeof_ofSize v)
    have hlook_bot : ((Ω.set (.unnamed u₁) (.bot τ)).set (.unnamed u₂) v) (.unnamed u₁) = some (.bot τ) := by
      rw [State.set_ne _ _ hne, State.set_self]
    have hstep₂ : StateRel ((Ω.set (.unnamed u₁) (.bot τ)).set (.unnamed u₂) v)
        (((Ω.set (.unnamed u₁) (.bot τ)).set (.unnamed u₂) v).erase (.unnamed u₁)) :=
      StateRel.erase_unnamed_of_hasNoLoansOrBorrows hlook_bot rfl
    have herase_eq : (((Ω.set (.unnamed u₁) (.bot τ)).set (.unnamed u₂) v).erase (.unnamed u₁)) =
        Ω.set (.unnamed u₂) v := by
      rw [State.erase_set_comm _ _ hne.symm, State.erase_set_of_none hu₁]
    rw [herase_eq] at hstep₂
    exact StateRel.trans hstep₁ hstep₂

theorem ValStateRel.var_eq_none_iff {v_l : Val} {Ω_l : State} {v_r : Val} {Ω_r : State}
    (hrel : ValStateRel v_l Ω_l v_r Ω_r) (x : Var) :
    Ω_l (.var x) = none ↔ Ω_r (.var x) = none := by
  obtain ⟨x₀, hne, hx₀_l, hx₀_r⟩ := State.exists_fresh_var_ne Ω_l Ω_r x
  have hrel_x₀ := hrel x₀ hx₀_l hx₀_r
  have hiff := hrel_x₀.var_eq_none_iff x
  have hne_id : Ident.var x ≠ .var x₀ := fun h => hne (Ident.var.inj h).symm
  rwa [State.set_ne _ _ hne_id, State.set_ne _ _ hne_id] at hiff

theorem ValStateRel.trans {v₁ : Val} {Ω₁ : State} {v₂ : Val} {Ω₂ : State} {v₃ : Val} {Ω₃ : State}
    (h₁ : ValStateRel v₁ Ω₁ v₂ Ω₂) (h₂ : ValStateRel v₂ Ω₂ v₃ Ω₃) :
    ValStateRel v₁ Ω₁ v₃ Ω₃ := by
  intro x hx₁ hx₃
  have hx₂ : Ω₂ (.var x) = none := (h₁.var_eq_none_iff x).mp hx₁
  exact StateRel.trans (h₁ x hx₁ hx₂) (h₂ x hx₂ hx₃)

/-- The write phase of `E-Assign` after evaluating the rvalue `rv` to `(v, Ω₁)`:
    resolve `p` with `.mut` to hole `h`, check `canOverwriteInAssign`, overwrite `h` with `v`,
    and save the overwritten value `v_p` in a fresh anonymous variable `_u`. -/
def AssignWrite (Ω₁ : State) (p : Place) (v : Val) (Ω₃ : State) : Prop :=
  ∃ h v_p Ω₂ u,
    ResolvePlace Ω₁ .mut p h ∧
    Ω₁.lookup h = some v_p ∧
    v_p.canOverwriteInAssign = Bool.true ∧
    Ω₁.update h v = some Ω₂ ∧
    Ω₂ (.unnamed u) = none ∧
    Ω₃ = Ω₂.set (.unnamed u) v_p ∧
    v_p.sizeof = p.ty.sizeof ∧
    v.sizeof = p.ty.sizeof

/-- Intermediate swapped-assignment relation using a fresh named variable `x` (`x ≠ p.var`):
    `Ω_in = Ω₁[x ↦ v]` (with `x ∉ dom(Ω₁)`), `p` resolves to `h` in `Ω₁` with value `v_p`
    satisfying `canOverwriteInAssign`, `Ω₁[h ← v] = Ω₂`, and `Ω₃ = Ω₂[x ↦ v_p]`. -/
def AssignSwapVar (x : Var) (p : Place) (Ω_in Ω₃ : State) : Prop :=
  ∃ v Ω₁ h v_p Ω₂,
    Ω_in = Ω₁.set (.var x) v ∧
    Ω₁ (.var x) = none ∧
    ResolvePlace Ω₁ .mut p h ∧
    Ω₁.lookup h = some v_p ∧
    v_p.canOverwriteInAssign = Bool.true ∧
    Ω₁.update h v = some Ω₂ ∧
    Ω₃ = Ω₂.set (.var x) v_p ∧
    v_p.sizeof = p.ty.sizeof ∧
    v.sizeof = p.ty.sizeof

/-- Lifting `StateRel` (`≤`) to `StepResult`:
    either both diverge (`.div`), or both terminate with the same outcome `r` and `Ω_l ≤ Ω_r`. -/
inductive StepResultRel : StepResult → StepResult → Prop where
  | div : StepResultRel .div .div
  | done {r : Outcome} {Ω_l Ω_r : State} :
      StateRel Ω_l Ω_r → StepResultRel (.done r Ω_l) (.done r Ω_r)

theorem StepResultRel.refl (res : StepResult) : StepResultRel res res := by
  cases res with
  | div => exact .div
  | done _ Ω => exact .done (StateRel.refl Ω)

theorem StepResultRel.trans {res₀ res₁ res₂ : StepResult}
    (h₁ : StepResultRel res₀ res₁) (h₂ : StepResultRel res₁ res₂) :
    StepResultRel res₀ res₂ := by
  cases h₁ with
  | div => cases h₂; exact .div
  | done hr₁ =>
    cases h₂ with
    | done hr₂ => exact .done (StateRel.trans hr₁ hr₂)

/-! ## Renaming a Fresh Named Variable `x` to a Fresh Anonymous Variable `_u` Across `StateRel` -/

/-- Rename `.var x` to `.unnamed u`, leaving all other identifiers unchanged. -/
def Ident.renameVarToUnnamed (x : Var) (u : Unnamed) : Ident → Ident
  | .var x' => if x' == x then .unnamed u else .var x'
  | .unnamed u' => .unnamed u'

/-- Rename `.id (.var x)` to `.id (.unnamed u)` at the root of a `Hole`. -/
def Hole.renameVarToUnnamed (x : Var) (u : Unnamed) : Hole → Hole
  | .id i => .id (i.renameVarToUnnamed x u)
  | .abs absId idx => .abs absId idx
  | .step h δ => .step (h.renameVarToUnnamed x u) δ

@[simp]
theorem Hole.insideAbs_renameVarToUnnamed (x : Var) (u : Unnamed) (h : Hole) :
    (h.renameVarToUnnamed x u).insideAbs = h.insideAbs := by
  induction h <;> simp [Hole.renameVarToUnnamed, Hole.insideAbs, *]

@[simp]
theorem Hole.insideBorrowedValue_renameVarToUnnamed (x : Var) (u : Unnamed) (h : Hole) :
    (h.renameVarToUnnamed x u).insideBorrowedValue = h.insideBorrowedValue := by
  induction h <;> simp [Hole.renameVarToUnnamed, Hole.insideBorrowedValue, *]

@[simp]
theorem Hole.insideSharedValue_renameVarToUnnamed (x : Var) (u : Unnamed) (h : Hole) :
    (h.renameVarToUnnamed x u).insideSharedValue = h.insideSharedValue := by
  induction h <;> simp [Hole.renameVarToUnnamed, Hole.insideSharedValue, *]

/-- Move any binding at `.var x` in `Ω` to `.unnamed u` (and erase `.var x`). -/
def State.renameVarToUnnamed (x : Var) (u : Unnamed) (Ω : State) : State :=
  { env := match Ω (.var x) with
           | none => Ω.env
           | some v => ((Ω.erase (.var x)).set (.unnamed u) v).env
    abs := Ω.abs }

@[simp]
theorem State.renameVarToUnnamed_abs (x : Var) (u : Unnamed) (Ω : State) :
    (Ω.renameVarToUnnamed x u).abs = Ω.abs := rfl

@[simp]
theorem State.findAbs?_renameVarToUnnamed (x : Var) (u : Unnamed) (Ω : State) (absId : AbsId) :
    (Ω.renameVarToUnnamed x u).findAbs? absId = Ω.findAbs? absId := rfl

@[simp]
theorem State.renameVarToUnnamed_apply (x : Var) (u : Unnamed) (Ω : State) (id : Ident) :
    (Ω.renameVarToUnnamed x u) id =
      match Ω (.var x) with
      | none => Ω id
      | some v => if id == .unnamed u then some v else if id == .var x then none else Ω id := by
  unfold State.renameVarToUnnamed
  cases Ω (.var x) with
  | none => rfl
  | some v =>
    change ((Ω.erase (.var x)).set (.unnamed u) v) id = _
    simp

theorem State.renameVarToUnnamed_set_var_self {Ω : State} {x : Var} {u : Unnamed}
    (hx : Ω (.var x) = none) (v : Val) :
    (Ω.set (.var x) v).renameVarToUnnamed x u = Ω.set (.unnamed u) v := by
  apply State.ext
  · intro id'
    simp only [State.renameVarToUnnamed_apply, State.set_apply, beq_self_eq_true, ↓reduceIte]
    by_cases h₁ : id' == .unnamed u <;> by_cases h₂ : id' == .var x
    · simp [h₁]
    · simp [h₁]
    · have e₂ := eq_of_beq h₂; subst e₂; simp [h₁, hx]
    · simp [h₁, h₂]
  · rfl

theorem State.renameVarToUnnamed_apply_of_ne_unnamed {Ω : State} {x : Var} {u : Unnamed}
    (hu : Ω (.unnamed u) = none) {id : Ident} (hne : id ≠ .unnamed u) :
    (Ω.renameVarToUnnamed x u) (id.renameVarToUnnamed x u) = Ω id := by
  rw [State.renameVarToUnnamed_apply]
  cases hx : Ω (.var x) with
  | none =>
    cases id with
    | var x' =>
      by_cases h : x' == x
      · have heq := eq_of_beq h; subst heq
        simp [Ident.renameVarToUnnamed, hu, hx]
      · simp [Ident.renameVarToUnnamed, h]
    | unnamed u' => rfl
  | some v =>
    cases id with
    | var x' =>
      by_cases h : x' == x
      · have heq := eq_of_beq h; subst heq
        simp [Ident.renameVarToUnnamed, hx]
      · have hne_x : (Ident.var x' == .var x) = Bool.false := by simpa using h
        simp [Ident.renameVarToUnnamed, h, hne_x]
    | unnamed u' =>
      have hne_u : (Ident.unnamed u' == .unnamed u) = Bool.false := beq_false_of_ne hne
      simp [Ident.renameVarToUnnamed, hne_u]

theorem State.renameVarToUnnamed_apply_unnamed_ne {Ω : State} (x : Var) {u u₀ : Unnamed}
    (hne : u₀ ≠ u) :
    (Ω.renameVarToUnnamed x u) (.unnamed u₀) = Ω (.unnamed u₀) := by
  rw [State.renameVarToUnnamed_apply]
  cases Ω (.var x) with
  | none => rfl
  | some v =>
    have hne_u : (Ident.unnamed u₀ == .unnamed u) = Bool.false :=
      beq_false_of_ne (fun h => hne (Ident.unnamed.inj h))
    simp [hne_u]

theorem State.renameVarToUnnamed_set_of_ne_unnamed {Ω : State} {x : Var} {u : Unnamed}
    {id : Ident} (hne : id ≠ .unnamed u) (w : Val) :
    (Ω.set id w).renameVarToUnnamed x u =
      (Ω.renameVarToUnnamed x u).set (id.renameVarToUnnamed x u) w := by
  apply State.ext
  · intro id'
    simp only [State.renameVarToUnnamed_apply, State.set_apply]
    cases id with
    | var x' =>
      by_cases h : x' == x
      · have heq := eq_of_beq h; subst heq
        simp only [Ident.renameVarToUnnamed, beq_self_eq_true, ↓reduceIte]
        cases hx : Ω (.var x') with
        | none =>
          by_cases h₁ : id' == .unnamed u <;> by_cases h₂ : id' == .var x'
          · simp [h₁]
          · simp [h₁]
          · have e₂ := eq_of_beq h₂; subst e₂; simp [h₁, hx]
          · simp [h₁, h₂]
        | some v =>
          by_cases h₁ : id' == .unnamed u <;> by_cases h₂ : id' == .var x'
          · simp [h₁]
          · simp [h₁]
          · simp [h₁, h₂]
          · simp [h₁, h₂]
      · have hne_x : (Ident.var x == .var x') = Bool.false :=
          beq_false_of_ne (fun heq => by cases heq; exact h (beq_self_eq_true x))
        simp only [Ident.renameVarToUnnamed, h, Bool.false_eq_true, ↓reduceIte, hne_x]
        cases Ω (.var x) with
        | none => rfl
        | some v =>
          by_cases h₁ : id' == .var x' <;> by_cases h₂ : id' == .unnamed u
          · have e₁ := eq_of_beq h₁; subst e₁; simp at h₂
          · have e₁ := eq_of_beq h₁; subst e₁
            have hne' : (Ident.var x' == .var x) = Bool.false := by simpa using h
            simp [hne']
          · simp [h₁, h₂]
          · simp [h₁, h₂]
    | unnamed u' =>
      simp only [Ident.renameVarToUnnamed]
      have hne_vx : (Ident.var x == .unnamed u') = Bool.false := rfl
      rw [hne_vx]
      cases Ω (.var x) with
      | none => rfl
      | some v =>
        by_cases h₁ : id' == .unnamed u' <;> by_cases h₂ : id' == .unnamed u
        · have e₁ := eq_of_beq h₁
          have e₂ := eq_of_beq h₂
          exact False.elim (hne (e₁.symm.trans e₂))
        · have e₁ := eq_of_beq h₁; subst e₁; simp [h₂]
        · simp [h₁, h₂]
        · simp [h₁, h₂]
  · rfl

theorem State.renameVarToUnnamed_erase_unnamed_ne {Ω : State} (x : Var) {u u₀ : Unnamed}
    (hne : u₀ ≠ u) :
    (Ω.erase (.unnamed u₀)).renameVarToUnnamed x u =
      (Ω.renameVarToUnnamed x u).erase (.unnamed u₀) := by
  apply State.ext
  · intro id'
    simp only [State.renameVarToUnnamed_apply, State.erase_apply]
    have hne_vx : (Ident.var x == .unnamed u₀) = Bool.false := rfl
    rw [hne_vx]
    cases Ω (.var x) with
    | none => rfl
    | some v =>
      by_cases h₁ : id' == .unnamed u₀ <;> by_cases h₂ : id' == .unnamed u
      · have e₁ := eq_of_beq h₁
        have e₂ := eq_of_beq h₂
        exact False.elim (hne (Ident.unnamed.inj (e₁.symm.trans e₂)))
      · simp [h₁, h₂]
      · simp [h₁, h₂]
      · simp [h₁, h₂]
  · rfl

theorem State.renameVarToUnnamed_pushAbs (x : Var) (u : Unnamed) (Ω : State) (A : RegionAbs) :
    (Ω.pushAbs A).renameVarToUnnamed x u = (Ω.renameVarToUnnamed x u).pushAbs A := rfl

theorem State.renameVarToUnnamed_pushAbsList (x : Var) (u : Unnamed) (Ω : State) (As : List RegionAbs) :
    (Ω.pushAbsList As).renameVarToUnnamed x u = (Ω.renameVarToUnnamed x u).pushAbsList As := rfl

theorem State.renameVarToUnnamed_removeAbs (x : Var) (u : Unnamed) (Ω : State) (absId : AbsId) :
    (Ω.removeAbs absId).renameVarToUnnamed x u = (Ω.renameVarToUnnamed x u).removeAbs absId := rfl

theorem State.renameVarToUnnamed_updateAbsVals (x : Var) (u : Unnamed) (Ω : State) (absId : AbsId) (vals' : List Val) :
    (Ω.updateAbsVals absId vals').renameVarToUnnamed x u = (Ω.renameVarToUnnamed x u).updateAbsVals absId vals' := rfl

theorem State.renameVarToUnnamed_substLoan (x : Var) (u : Unnamed) (Ω : State) (ℓ₁ ℓ₀ : Loan) :
    (Ω.substLoan ℓ₁ ℓ₀).renameVarToUnnamed x u = (Ω.renameVarToUnnamed x u).substLoan ℓ₁ ℓ₀ := by
  apply State.ext
  · intro id'
    simp only [State.renameVarToUnnamed_apply, State.substLoan_apply]
    cases hx : Ω (.var x) with
    | none => rfl
    | some v =>
      by_cases h₁ : id' == .unnamed u <;> by_cases h₂ : id' == .var x
      · simp [h₁]
      · simp [h₁]
      · simp [h₁, h₂]
      · simp [h₁, h₂]
  · rfl

theorem State.lookup_renameVarToUnnamed {Ω : State} {x : Var} {u : Unnamed}
    (hu : Ω (.unnamed u) = none) {h : Hole} (hroot : h.root ≠ .id (.unnamed u)) :
    (Ω.renameVarToUnnamed x u).lookup (h.renameVarToUnnamed x u) = Ω.lookup h := by
  induction h with
  | id id =>
    have hne : id ≠ .unnamed u := fun heq => hroot (by simp [Hole.root, heq])
    exact State.renameVarToUnnamed_apply_of_ne_unnamed hu hne
  | abs absId idx =>
    simp [Hole.renameVarToUnnamed, State.lookup]
  | step h₀ δ ih =>
    have hroot₀ : h₀.root ≠ .id (.unnamed u) := hroot
    cases δ <;> simp [Hole.renameVarToUnnamed, State.lookup, ih hroot₀]

theorem State.update_renameVarToUnnamed {Ω Ω' : State} {x : Var} {u : Unnamed}
    (hu : Ω (.unnamed u) = none) {h : Hole} {w : Val}
    (hroot : h.root ≠ .id (.unnamed u)) (hupd : Ω.update h w = some Ω') :
    (Ω.renameVarToUnnamed x u).update (h.renameVarToUnnamed x u) w =
      some (Ω'.renameVarToUnnamed x u) := by
  induction h generalizing w Ω' with
  | id id =>
    have hne : id ≠ .unnamed u := fun heq => hroot (by simp [Hole.root, heq])
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    simp [Hole.renameVarToUnnamed, State.update, State.renameVarToUnnamed_set_of_ne_unnamed hne w]
  | abs absId idx =>
    simp only [Hole.renameVarToUnnamed, State.update, State.findAbs?_renameVarToUnnamed] at hupd ⊢
    cases hA : Ω.findAbs? absId with
    | none => simp [hA] at hupd
    | some A =>
      simp only [hA] at hupd ⊢
      by_cases hlt : idx < A.vals.length
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd ⊢
        subst hupd
        rw [State.renameVarToUnnamed_updateAbsVals]
      · simp [hlt] at hupd
  | step h₀ δ ih =>
    have hroot₀ : h₀.root ≠ .id (.unnamed u) := hroot
    have hlook_eq := State.lookup_renameVarToUnnamed (x := x) hu hroot₀
    cases δ <;> simp only [Hole.renameVarToUnnamed, State.update] at hupd ⊢ <;> rw [hlook_eq]
    · split at hupd <;> try contradiction
      exact ih hroot₀ hupd
    · split at hupd <;> try contradiction
      exact ih hroot₀ hupd
    · split at hupd <;> try contradiction
      exact ih hroot₀ hupd
    · split at hupd <;> try contradiction
      exact ih hroot₀ hupd
    · split at hupd <;> try contradiction
      exact ih hroot₀ hupd
    · split at hupd <;> try contradiction
      exact ih hroot₀ hupd

theorem State.lookupAll_renameVarToUnnamed {Ω : State} {x : Var} {u : Unnamed}
    (hu : Ω (.unnamed u) = none) {hs : List Hole} {v : Val}
    (hlooks : Ω.lookupAll hs v) :
    (Ω.renameVarToUnnamed x u).lookupAll (hs.map (Hole.renameVarToUnnamed x u)) v := by
  intro h' hh'
  rw [List.mem_map] at hh'
  obtain ⟨h, hh, rfl⟩ := hh'
  have hlook := hlooks h hh
  have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hu
  rw [State.lookup_renameVarToUnnamed hu hroot, hlook]

theorem State.updateAll_renameVarToUnnamed {Ω Ω' : State} {x : Var} {u : Unnamed}
    (hu : Ω (.unnamed u) = none) {hs : List Hole} {w : Val}
    (hroots : ∀ h ∈ hs, h.root ≠ .id (.unnamed u))
    (hupds : Ω.updateAll hs w = some Ω') :
    (Ω.renameVarToUnnamed x u).updateAll (hs.map (Hole.renameVarToUnnamed x u)) w =
      some (Ω'.renameVarToUnnamed x u) := by
  induction hs generalizing Ω with
  | nil =>
    simp [State.updateAll] at hupds ⊢
    subst hupds; rfl
  | cons h hs ih =>
    simp only [List.map_cons, State.updateAll] at hupds ⊢
    cases hupd₁ : Ω.update h w with
    | none => simp [hupd₁] at hupds
    | some Ω₁ =>
      simp only [hupd₁] at hupds
      have hroot_h := hroots h (.head hs)
      rw [State.update_renameVarToUnnamed hu hroot_h hupd₁]
      have hu₁ : Ω₁ (.unnamed u) = none := by
        rw [State.update_apply_ne_root hupd₁ hroot_h, hu]
      exact ih hu₁ (fun h' hh' => hroots h' (.tail h hh')) hupds

theorem State.FreshLoan.renameVarToUnnamed {Ω : State} {x : Var} {u : Unnamed} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) :
    (Ω.renameVarToUnnamed x u).FreshLoan ℓ := by
  rintro (⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · rw [State.renameVarToUnnamed_apply] at hlook
    cases hx : Ω (.var x) with
    | none =>
      rw [hx] at hlook
      exact hfresh (Or.inl ⟨id, v, hlook, hcon⟩)
    | some v_x =>
      rw [hx] at hlook
      by_cases h₁ : id == .unnamed u
      · simp [h₁] at hlook; subst hlook
        exact hfresh (Or.inl ⟨.var x, v_x, hx, hcon⟩)
      · by_cases h₂ : id == .var x
        · simp [h₁, h₂] at hlook
        · simp [h₁, h₂] at hlook
          exact hfresh (Or.inl ⟨id, v, hlook, hcon⟩)
  · exact hfresh (Or.inr ⟨A, hA, hcon⟩)

theorem State.FreshSym.renameVarToUnnamed {Ω : State} {x : Var} {u : Unnamed} {σ : SymId}
    (hfresh : Ω.FreshSym σ) :
    (Ω.renameVarToUnnamed x u).FreshSym σ := by
  rintro (⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · rw [State.renameVarToUnnamed_apply] at hlook
    cases hx : Ω (.var x) with
    | none =>
      rw [hx] at hlook
      exact hfresh (Or.inl ⟨id, v, hlook, hcon⟩)
    | some v_x =>
      rw [hx] at hlook
      by_cases h₁ : id == .unnamed u
      · simp [h₁] at hlook; subst hlook
        exact hfresh (Or.inl ⟨.var x, v_x, hx, hcon⟩)
      · by_cases h₂ : id == .var x
        · simp [h₁, h₂] at hlook
        · simp [h₁, h₂] at hlook
          exact hfresh (Or.inl ⟨id, v, hlook, hcon⟩)
  · exact hfresh (Or.inr ⟨A, hA, hcon⟩)

theorem State.FreshAbsId.renameVarToUnnamed {Ω : State} {x : Var} {u : Unnamed} {absId : AbsId}
    (hfresh : Ω.FreshAbsId absId) :
    (Ω.renameVarToUnnamed x u).FreshAbsId absId :=
  hfresh

theorem State.not_containsBorrowShrRes_renameVarToUnnamed {Ω : State} {x : Var} {u : Unnamed} {ℓ : Loan}
    (hno : ¬ Ω.containsBorrowShrRes ℓ) :
    ¬ (Ω.renameVarToUnnamed x u).containsBorrowShrRes ℓ := by
  rintro (⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · rw [State.renameVarToUnnamed_apply] at hlook
    cases hx : Ω (.var x) with
    | none =>
      rw [hx] at hlook
      exact hno (Or.inl ⟨id, v, hlook, hcon⟩)
    | some v_x =>
      rw [hx] at hlook
      by_cases h₁ : id == .unnamed u
      · simp [h₁] at hlook; subst hlook
        exact hno (Or.inl ⟨.var x, v_x, hx, hcon⟩)
      · by_cases h₂ : id == .var x
        · simp [h₁, h₂] at hlook
        · simp [h₁, h₂] at hlook
          exact hno (Or.inl ⟨id, v, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

theorem State.not_containsLoanShr_renameVarToUnnamed {Ω : State} {x : Var} {u : Unnamed} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanShr ℓ) :
    ¬ (Ω.renameVarToUnnamed x u).containsLoanShr ℓ := by
  rintro (⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · rw [State.renameVarToUnnamed_apply] at hlook
    cases hx : Ω (.var x) with
    | none =>
      rw [hx] at hlook
      exact hno (Or.inl ⟨id, v, hlook, hcon⟩)
    | some v_x =>
      rw [hx] at hlook
      by_cases h₁ : id == .unnamed u
      · simp [h₁] at hlook; subst hlook
        exact hno (Or.inl ⟨.var x, v_x, hx, hcon⟩)
      · by_cases h₂ : id == .var x
        · simp [h₁, h₂] at hlook
        · simp [h₁, h₂] at hlook
          exact hno (Or.inl ⟨id, v, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

@[simp]
theorem Hole.absId?_renameVarToUnnamed (x : Var) (u : Unnamed) (h : Hole) :
    (h.renameVarToUnnamed x u).absId? = h.absId? := by
  induction h <;> simp [Hole.renameVarToUnnamed, Hole.absId?, *]

@[simp]
theorem State.uniqueAbsAt_renameVarToUnnamed (x : Var) (u : Unnamed) (Ω : State) (a : AbsId) :
    (Ω.renameVarToUnnamed x u).UniqueAbsAt a ↔ Ω.UniqueAbsAt a := Iff.rfl

@[simp]
theorem Hole.uniqueAbsIn_renameVarToUnnamed (x : Var) (u : Unnamed) (h : Hole) (Ω : State) :
    (h.renameVarToUnnamed x u).UniqueAbsIn (Ω.renameVarToUnnamed x u) ↔ h.UniqueAbsIn Ω := by
  unfold Hole.UniqueAbsIn
  simp

private theorem State.not_containsLoanMut_renameVarToUnnamed {Ω : State} {x : Var} {u : Unnamed} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanMut ℓ) :
    ¬ (Ω.renameVarToUnnamed x u).containsLoanMut ℓ := by
  rintro (⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · rw [State.renameVarToUnnamed_apply] at hlook
    cases hx : Ω (.var x) with
    | none => rw [hx] at hlook; exact hno (Or.inl ⟨id, v, hlook, hcon⟩)
    | some v_x =>
      rw [hx] at hlook
      by_cases h₁ : id == .unnamed u
      · simp [h₁] at hlook; subst hlook; exact hno (Or.inl ⟨.var x, v_x, hx, hcon⟩)
      · by_cases h₂ : id == .var x <;> simp [h₁, h₂] at hlook
        exact hno (Or.inl ⟨id, v, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

private theorem State.not_containsBorrowMut_renameVarToUnnamed {Ω : State} {x : Var} {u : Unnamed} {ℓ : Loan}
    (hno : ¬ Ω.containsBorrowMut ℓ) :
    ¬ (Ω.renameVarToUnnamed x u).containsBorrowMut ℓ := by
  rintro (⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · rw [State.renameVarToUnnamed_apply] at hlook
    cases hx : Ω (.var x) with
    | none => rw [hx] at hlook; exact hno (Or.inl ⟨id, v, hlook, hcon⟩)
    | some v_x =>
      rw [hx] at hlook
      by_cases h₁ : id == .unnamed u
      · simp [h₁] at hlook; subst hlook; exact hno (Or.inl ⟨.var x, v_x, hx, hcon⟩)
      · by_cases h₂ : id == .var x <;> simp [h₁, h₂] at hlook
        exact hno (Or.inl ⟨id, v, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

private theorem State.containsBorrowShrRes_of_renameVarToUnnamed {Ω : State} {x : Var} {u : Unnamed} {ℓ : Loan}
    (hu : Ω (.unnamed u) = none) (h : Ω.containsBorrowShrRes ℓ) :
    (Ω.renameVarToUnnamed x u).containsBorrowShrRes ℓ := by
  rcases h with ⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩
  · have hne : id ≠ .unnamed u := fun heq => by rw [heq, hu] at hlook; cases hlook
    exact Or.inl ⟨id.renameVarToUnnamed x u, v,
      (State.renameVarToUnnamed_apply_of_ne_unnamed hu hne).trans hlook, hcon⟩
  · exact Or.inr ⟨A, hA, hcon⟩

private theorem State.containsLoanMut_of_renameVarToUnnamed {Ω : State} {x : Var} {u : Unnamed} {ℓ : Loan}
    (hu : Ω (.unnamed u) = none) (h : Ω.containsLoanMut ℓ) :
    (Ω.renameVarToUnnamed x u).containsLoanMut ℓ := by
  rcases h with ⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩
  · have hne : id ≠ .unnamed u := fun heq => by rw [heq, hu] at hlook; cases hlook
    exact Or.inl ⟨id.renameVarToUnnamed x u, v,
      (State.renameVarToUnnamed_apply_of_ne_unnamed hu hne).trans hlook, hcon⟩
  · exact Or.inr ⟨A, hA, hcon⟩

private theorem State.containsLoanShr_of_renameVarToUnnamed {Ω : State} {x : Var} {u : Unnamed} {ℓ : Loan}
    (hu : Ω (.unnamed u) = none) (h : Ω.containsLoanShr ℓ) :
    (Ω.renameVarToUnnamed x u).containsLoanShr ℓ := by
  rcases h with ⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩
  · have hne : id ≠ .unnamed u := fun heq => by rw [heq, hu] at hlook; cases hlook
    exact Or.inl ⟨id.renameVarToUnnamed x u, v,
      (State.renameVarToUnnamed_apply_of_ne_unnamed hu hne).trans hlook, hcon⟩
  · exact Or.inr ⟨A, hA, hcon⟩

private theorem State.AtMostOneBorrowMut.renameVarToUnnamed {Ω : State} {x : Var} {u : Unnamed} {ℓ : Loan}
    (hu : Ω (.unnamed u) = none) (h : Ω.AtMostOneBorrowMut ℓ) :
    (Ω.renameVarToUnnamed x u).AtMostOneBorrowMut ℓ := by
  rcases h with ⟨hcnt, hpair, habs, hcross⟩
  have horig : ∀ id' v, (Ω.renameVarToUnnamed x u) id' = some v →
      Ω (if id' == .unnamed u then .var x else id') = some v := by
    intro id' v hlook
    rw [State.renameVarToUnnamed_apply] at hlook
    cases hx : Ω (.var x) with
    | none =>
      rw [hx] at hlook
      by_cases h₁ : id' == .unnamed u
      · rw [eq_of_beq h₁, hu] at hlook; cases hlook
      · simp [h₁, hlook]
    | some v_x =>
      rw [hx] at hlook
      by_cases h₁ : id' == .unnamed u
      · simp [h₁] at hlook; subst hlook; simp [h₁, hx]
      · by_cases h₂ : id' == .var x <;> simp [h₁, h₂] at hlook
        simp [h₁, hlook]
  have hinj : ∀ id₁ id₂ v₁ v₂, id₁ ≠ id₂ →
      (Ω.renameVarToUnnamed x u) id₁ = some v₁ →
      (Ω.renameVarToUnnamed x u) id₂ = some v₂ →
      (if id₁ == .unnamed u then Ident.var x else id₁) ≠
      (if id₂ == .unnamed u then Ident.var x else id₂) := by
    intro id₁ id₂ v₁ v₂ hne hlook₁ hlook₂
    rw [State.renameVarToUnnamed_apply] at hlook₁ hlook₂
    cases hx : Ω (.var x) with
    | none =>
      rw [hx] at hlook₁ hlook₂
      have h₁ : (id₁ == .unnamed u) = Bool.false :=
        beq_false_of_ne (fun e => by rw [e, hu] at hlook₁; cases hlook₁)
      have h₂ : (id₂ == .unnamed u) = Bool.false :=
        beq_false_of_ne (fun e => by rw [e, hu] at hlook₂; cases hlook₂)
      simp [h₁, h₂, hne]
    | some v_x =>
      rw [hx] at hlook₁ hlook₂
      by_cases h₁ : id₁ == .unnamed u <;> by_cases h₂ : id₂ == .unnamed u
      · exact False.elim (hne ((eq_of_beq h₁).trans (eq_of_beq h₂).symm))
      · have hx₂ : (id₂ == .var x) = Bool.false := by
          cases h₂x : id₂ == .var x
          · rfl
          · simp [h₂, h₂x] at hlook₂
        simp [h₁, h₂]
        exact fun e => by rw [e.symm] at hx₂; simp at hx₂
      · have hx₁ : (id₁ == .var x) = Bool.false := by
          cases h₁x : id₁ == .var x
          · rfl
          · simp [h₁, h₁x] at hlook₁
        simp [h₁, h₂]
        exact fun e => by rw [e] at hx₁; simp at hx₁
      · simp [h₁, h₂, hne]
  refine ⟨?_, ?_, habs, ?_⟩
  · intro id' v hlook
    exact hcnt _ v (horig id' v hlook)
  · intro id₁ id₂ v₁ v₂ hne hlook₁ hlook₂ hcon₁
    exact hpair _ _ v₁ v₂ (hinj id₁ id₂ v₁ v₂ hne hlook₁ hlook₂)
      (horig id₁ v₁ hlook₁) (horig id₂ v₂ hlook₂) hcon₁
  · rintro ⟨⟨id', v, hlook, hcon⟩, habs₁⟩
    exact hcross ⟨⟨_, v, horig id' v hlook, hcon⟩, habs₁⟩

private theorem State.ValidSubstLoan.renameVarToUnnamed {Ω : State} {x : Var} {u : Unnamed} {ℓ : Loan}
    (hu : Ω (.unnamed u) = none) (hvalid : Ω.ValidSubstLoan ℓ) :
    (Ω.renameVarToUnnamed x u).ValidSubstLoan ℓ := by
  rcases hvalid with ⟨hlm, hamo, hnls, hnbr⟩ | ⟨hls, hnlm, hnbm⟩
  · exact Or.inl ⟨State.containsLoanMut_of_renameVarToUnnamed hu hlm,
      hamo.renameVarToUnnamed hu,
      State.not_containsLoanShr_renameVarToUnnamed hnls,
      State.not_containsBorrowShrRes_renameVarToUnnamed hnbr⟩
  · exact Or.inr ⟨State.containsLoanShr_of_renameVarToUnnamed hu hls,
      State.not_containsLoanMut_renameVarToUnnamed hnlm,
      State.not_containsBorrowMut_renameVarToUnnamed hnbm⟩

theorem RewriteBorrowShr.renameVarToUnnamed {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁) (x : Var) {u : Unnamed}
    (hnone : Ω₀ (.unnamed u) = none) :
    RewriteBorrowShr ℓ₀ ℓ₁ (Ω₀.renameVarToUnnamed x u) (Ω₁.renameVarToUnnamed x u) := by
  induction hrew with
  | refl => exact .refl _
  | step hprev hlook hupd huniq ih =>
    rename_i Ω_a Ω_b h
    have hnone₁ : Ω_a (.unnamed u) = none := (hprev.eq_none_iff (.unnamed u)).mp hnone
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hnone₁
    have hlook' : (Ω_a.renameVarToUnnamed x u).lookup (h.renameVarToUnnamed x u) = some (.borrowShr ℓ₀) := by
      rw [State.lookup_renameVarToUnnamed hnone₁ hroot, hlook]
    have hupd' := State.update_renameVarToUnnamed (x := x) hnone₁ hroot hupd
    exact .step ih hlook' hupd' ((Hole.uniqueAbsIn_renameVarToUnnamed x u h Ω_a).mpr huniq)

theorem RewriteBorrowShrRes.renameVarToUnnamed {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁) (x : Var) {u : Unnamed}
    (hnone : Ω₀ (.unnamed u) = none) :
    RewriteBorrowShrRes ℓ₀ ℓ₁ (Ω₀.renameVarToUnnamed x u) (Ω₁.renameVarToUnnamed x u) := by
  induction hrew with
  | refl => exact .refl _
  | stepShr hprev hlook hupd huniq ih =>
    rename_i Ω_a Ω_b h
    have hnone₁ : Ω_a (.unnamed u) = none := (hprev.eq_none_iff (.unnamed u)).mp hnone
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hnone₁
    have hlook' : (Ω_a.renameVarToUnnamed x u).lookup (h.renameVarToUnnamed x u) = some (.borrowShr ℓ₀) := by
      rw [State.lookup_renameVarToUnnamed hnone₁ hroot, hlook]
    have hupd' := State.update_renameVarToUnnamed (x := x) hnone₁ hroot hupd
    exact .stepShr ih hlook' hupd' ((Hole.uniqueAbsIn_renameVarToUnnamed x u h Ω_a).mpr huniq)
  | stepRes hprev hlook hupd huniq ih =>
    rename_i Ω_a Ω_b h
    have hnone₁ : Ω_a (.unnamed u) = none := (hprev.eq_none_iff (.unnamed u)).mp hnone
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hnone₁
    have hlook' : (Ω_a.renameVarToUnnamed x u).lookup (h.renameVarToUnnamed x u) = some (.borrowRes ℓ₀) := by
      rw [State.lookup_renameVarToUnnamed hnone₁ hroot, hlook]
    have hupd' := State.update_renameVarToUnnamed (x := x) hnone₁ hroot hupd
    exact .stepRes ih hlook' hupd' ((Hole.uniqueAbsIn_renameVarToUnnamed x u h Ω_a).mpr huniq)

theorem RewriteBorrowShrList.renameVarToUnnamed {splits : List (Loan × Loan)} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShrList splits Ω₀ Ω₁) (x : Var) {u : Unnamed}
    (hnone : Ω₀ (.unnamed u) = none) :
    RewriteBorrowShrList splits (Ω₀.renameVarToUnnamed x u) (Ω₁.renameVarToUnnamed x u) := by
  induction hrew with
  | nil _ => exact .nil _
  | cons hstep hrest ih =>
    have hnone₁ : _ = none := (hstep.eq_none_iff (.unnamed u)).mp hnone
    exact .cons (hstep.renameVarToUnnamed x hnone) (ih hnone₁)

theorem Hole.renameVarToUnnamed_ne_step_loanShr {x : Var} {u : Unnamed} {h : Hole}
    (hnot : ∀ h', h ≠ .step h' .loanShr) (h' : Hole) :
    h.renameVarToUnnamed x u ≠ .step h' .loanShr := by
  cases h with
  | id i => cases i <;> simp [renameVarToUnnamed]
  | abs _ _ => simp [renameVarToUnnamed]
  | step h₀ δ =>
    cases δ <;> simp [renameVarToUnnamed]
    exact False.elim (hnot h₀ rfl)

/-- Any `StateRel Ω_a Ω_b` derivation remains valid under `State.renameVarToUnnamed x u`
    for all sufficiently large anonymous variable indices `u > bound`. -/
theorem StateRel.exists_bound_renameVarToUnnamed {Ω_a Ω_b : State}
    (hrel : StateRel Ω_a Ω_b) (x : Var) :
    ∃ bound : Nat, ∀ u : Unnamed, bound < u →
      StateRel (Ω_a.renameVarToUnnamed x u) (Ω_b.renameVarToUnnamed x u) := by
  induction hrel with
  | refl Ω =>
    exact ⟨0, fun u _ => StateRel.refl (Ω.renameVarToUnnamed x u)⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨b₁, h₁⟩ := ih₁
    obtain ⟨b₂, h₂⟩ := ih₂
    refine ⟨max b₁ b₂, fun u hu => ?_⟩
    simp only [Nat.max_lt] at hu
    exact StateRel.trans (h₁ u hu.1) (h₂ u hu.2)
  | @toSymbolic Ω_l Ω_r h v σ τ hlook hplain hfresh hupd hsize hty huniq =>
    refine ⟨Ω_l.maxUnnamed, fun u hu => ?_⟩
    have hnone := Ω_l.unnamed_eq_none_of_maxUnnamed_lt hu
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hnone
    have hlook' : (Ω_l.renameVarToUnnamed x u).lookup (h.renameVarToUnnamed x u) = some v := by
      rw [State.lookup_renameVarToUnnamed hnone hroot, hlook]
    have hupd' := State.update_renameVarToUnnamed (x := x) hnone hroot hupd
    exact StateRel.toSymbolic hlook' hplain hfresh.renameVarToUnnamed hupd' hsize hty
      ((Hole.uniqueAbsIn_renameVarToUnnamed x u h Ω_l).mpr huniq)
  | @moveValue Ω_l Ω₁ h v u₀ τ hlook hnoOuter hnotInBor hnotInAbs hupd hfresh hsize =>
    refine ⟨max Ω_l.maxUnnamed u₀, fun u hu => ?_⟩
    simp only [Nat.max_lt] at hu
    have hnone := Ω_l.unnamed_eq_none_of_maxUnnamed_lt hu.1
    have hne : u₀ ≠ u := Nat.ne_of_lt hu.2
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hnone
    have hlook' : (Ω_l.renameVarToUnnamed x u).lookup (h.renameVarToUnnamed x u) = some v := by
      rw [State.lookup_renameVarToUnnamed hnone hroot, hlook]
    have hupd' := State.update_renameVarToUnnamed (x := x) hnone hroot hupd
    have hfresh' : (Ω₁.renameVarToUnnamed x u) (.unnamed u₀) = none := by
      rw [State.renameVarToUnnamed_apply_unnamed_ne x hne, hfresh]
    have hset_eq : (Ω₁.set (.unnamed u₀) v).renameVarToUnnamed x u =
        (Ω₁.renameVarToUnnamed x u).set (.unnamed u₀) v :=
      State.renameVarToUnnamed_set_of_ne_unnamed (fun h => hne (Ident.unnamed.inj h)) v
    rw [hset_eq]
    exact StateRel.moveValue hlook' hnoOuter
      (by simp [hnotInBor]) (by simp [hnotInAbs]) hupd' hfresh' hsize
  | @toAbs Ω_l u₀ v As hlook htoAbs hnodup hfresh =>
    refine ⟨max Ω_l.maxUnnamed u₀, fun u hu => ?_⟩
    simp only [Nat.max_lt] at hu
    have hne : u₀ ≠ u := Nat.ne_of_lt hu.2
    have hlook' : (Ω_l.renameVarToUnnamed x u) (.unnamed u₀) = some v := by
      rw [State.renameVarToUnnamed_apply_unnamed_ne x hne, hlook]
    rw [State.renameVarToUnnamed_pushAbsList, State.renameVarToUnnamed_erase_unnamed_ne x hne]
    exact StateRel.toAbs hlook' htoAbs hnodup (fun A hA => (hfresh A hA).renameVarToUnnamed)
  | @mergeAbs Ω_l A₀ A₁ A hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    refine ⟨0, fun u _ => ?_⟩
    rw [State.renameVarToUnnamed_pushAbs, State.renameVarToUnnamed_removeAbs, State.renameVarToUnnamed_removeAbs]
    refine StateRel.mergeAbs (by simpa using hA₀) (by simpa using hA₁) hne hmerge huniq₀ huniq₁ ?_ ?_ ?_
    · rw [← State.renameVarToUnnamed_removeAbs, ← State.renameVarToUnnamed_removeAbs]
      exact hfreshAbs.renameVarToUnnamed
    · intro ℓ h₁ h₂
      rw [← State.renameVarToUnnamed_removeAbs, ← State.renameVarToUnnamed_removeAbs]
      exact State.not_containsLoanShr_renameVarToUnnamed (hnoDupShr ℓ h₁ h₂)
    · intro ℓ h₁ h₂
      rw [← State.renameVarToUnnamed_removeAbs, ← State.renameVarToUnnamed_removeAbs]
      obtain ⟨hf, hc⟩ := hnoDupMut ℓ h₁ h₂
      exact ⟨hf.renameVarToUnnamed, hc⟩
  | @clearAbs Ω_l A hA hempty huniq =>
    refine ⟨0, fun u _ => ?_⟩
    rw [State.renameVarToUnnamed_removeAbs]
    exact StateRel.clearAbs (by simpa using hA) hempty huniq
  | @freshMutLoan Ω_l Ω₁ h v ℓ τ u₀ hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs =>
    refine ⟨max Ω_l.maxUnnamed u₀, fun u hu => ?_⟩
    simp only [Nat.max_lt] at hu
    have hnone := Ω_l.unnamed_eq_none_of_maxUnnamed_lt hu.1
    have hne : u₀ ≠ u := Nat.ne_of_lt hu.2
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hnone
    have hlook' : (Ω_l.renameVarToUnnamed x u).lookup (h.renameVarToUnnamed x u) = some v := by
      rw [State.lookup_renameVarToUnnamed hnone hroot, hlook]
    have hupd' := State.update_renameVarToUnnamed (x := x) hnone hroot hupd
    have hfresh' : (Ω₁.renameVarToUnnamed x u) (.unnamed u₀) = none := by
      rw [State.renameVarToUnnamed_apply_unnamed_ne x hne, hfreshAnon]
    have hset_eq : (Ω₁.set (.unnamed u₀) (.borrowMut ℓ v)).renameVarToUnnamed x u =
        (Ω₁.renameVarToUnnamed x u).set (.unnamed u₀) (.borrowMut ℓ v) :=
      State.renameVarToUnnamed_set_of_ne_unnamed (fun h => hne (Ident.unnamed.inj h)) _
    rw [hset_eq]
    exact StateRel.freshMutLoan hlook' hfreshLoan.renameVarToUnnamed hupd' hfresh' hsize
      (by simp [hnotInShr]) (by simp [hnotInAbs])
  | @freshSharedLoan Ω_l Ω_r h v ℓ hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr =>
    refine ⟨Ω_l.maxUnnamed, fun u hu => ?_⟩
    have hnone := Ω_l.unnamed_eq_none_of_maxUnnamed_lt hu
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hnone
    have hlook' : (Ω_l.renameVarToUnnamed x u).lookup (h.renameVarToUnnamed x u) = some v := by
      rw [State.lookup_renameVarToUnnamed hnone hroot, hlook]
    have hupd' := State.update_renameVarToUnnamed (x := x) hnone hroot hupd
    exact StateRel.freshSharedLoan hlook' hfreshLoan.renameVarToUnnamed hupd' hnotLoanShr
      ((Hole.uniqueAbsIn_renameVarToUnnamed x u h Ω_l).mpr huniq)
      (Hole.renameVarToUnnamed_ne_step_loanShr hnotStepShr)
  | @reborrowMutBorrow Ω_l Ω₁ h ℓ₀ ℓ₁ v τ u₀ hlook hfreshLoan hupd hfreshAnon hsize huniq =>
    refine ⟨max Ω_l.maxUnnamed u₀, fun u hu => ?_⟩
    simp only [Nat.max_lt] at hu
    have hnone := Ω_l.unnamed_eq_none_of_maxUnnamed_lt hu.1
    have hne : u₀ ≠ u := Nat.ne_of_lt hu.2
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hnone
    have hlook' : (Ω_l.renameVarToUnnamed x u).lookup (h.renameVarToUnnamed x u) = some (.borrowMut ℓ₀ v) := by
      rw [State.lookup_renameVarToUnnamed hnone hroot, hlook]
    have hupd' := State.update_renameVarToUnnamed (x := x) hnone hroot hupd
    have hfresh' : (Ω₁.renameVarToUnnamed x u) (.unnamed u₀) = none := by
      rw [State.renameVarToUnnamed_apply_unnamed_ne x hne, hfreshAnon]
    have hset_eq : (Ω₁.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).renameVarToUnnamed x u =
        (Ω₁.renameVarToUnnamed x u).set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)) :=
      State.renameVarToUnnamed_set_of_ne_unnamed (fun h => hne (Ident.unnamed.inj h)) _
    rw [hset_eq]
    exact StateRel.reborrowMutBorrow hlook' hfreshLoan.renameVarToUnnamed hupd' hfresh' hsize
      ((Hole.uniqueAbsIn_renameVarToUnnamed x u h Ω_l).mpr huniq)
  | @freshSharedBorrow Ω_l h ℓ v u₀ hlook hfreshAnon =>
    refine ⟨max Ω_l.maxUnnamed u₀, fun u hu => ?_⟩
    simp only [Nat.max_lt] at hu
    have hnone := Ω_l.unnamed_eq_none_of_maxUnnamed_lt hu.1
    have hne : u₀ ≠ u := Nat.ne_of_lt hu.2
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hnone
    have hlook' : (Ω_l.renameVarToUnnamed x u).lookup (h.renameVarToUnnamed x u) = some (.loanShr ℓ v) := by
      rw [State.lookup_renameVarToUnnamed hnone hroot, hlook]
    have hfresh' : (Ω_l.renameVarToUnnamed x u) (.unnamed u₀) = none := by
      rw [State.renameVarToUnnamed_apply_unnamed_ne x hne, hfreshAnon]
    have hset_eq : (Ω_l.set (.unnamed u₀) (.borrowShr ℓ)).renameVarToUnnamed x u =
        (Ω_l.renameVarToUnnamed x u).set (.unnamed u₀) (.borrowShr ℓ) :=
      State.renameVarToUnnamed_set_of_ne_unnamed (fun h => hne (Ident.unnamed.inj h)) _
    rw [hset_eq]
    exact StateRel.freshSharedBorrow hlook' hfresh'
  | @reborrowSharedLoan Ω_l Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    refine ⟨Ω_l.maxUnnamed, fun u hu => ?_⟩
    have hnone := Ω_l.unnamed_eq_none_of_maxUnnamed_lt hu
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hnone
    have hlook' : (Ω_l.renameVarToUnnamed x u).lookup (h_loan.renameVarToUnnamed x u) = some (.loanShr ℓ₀ v) := by
      rw [State.lookup_renameVarToUnnamed hnone hroot, hlook]
    have hupd' := State.update_renameVarToUnnamed (x := x) hnone hroot hupd
    have hnone₁ : Ω₁ (.unnamed u) = none :=
      (State.update_eq_none_iff hlook hupd (.unnamed u)).mpr hnone
    have hnone₂ : Ω₂ (.unnamed u) = none :=
      (hrew.eq_none_iff (.unnamed u)).mp hnone₁
    have hnone₃ : Ω₃ (.unnamed u) = none :=
      (hrewSplits.eq_none_iff (.unnamed u)).mp hnone₂
    rw [State.renameVarToUnnamed_pushAbs]
    refine StateRel.reborrowSharedLoan hlook' (hpart.mono_freshSym (fun _ hf => hf.renameVarToUnnamed))
      hfreshLoan.renameVarToUnnamed hfreshAbs.renameVarToUnnamed hupd'
      (State.not_containsLoanShr_renameVarToUnnamed hnoLoanShr)
      (hrew.renameVarToUnnamed x hnone₁) ?_ hnodupInner ?_
      ((Hole.uniqueAbsIn_renameVarToUnnamed x u h_loan Ω_l).mpr huniq)
      (fun p hp => (hfreshSplits p hp).renameVarToUnnamed)
      hneSplits hnodupSplits (hrewSplits.renameVarToUnnamed x hnone₂)
    · rcases hnoMut with rfl | hfn
      · left; rfl
      · right
        intro hnoBor'
        exact (hfn (fun hb => hnoBor' (State.containsBorrowShrRes_of_renameVarToUnnamed hnone₂ hb))).renameVarToUnnamed
    · intro Ω_c' hupd_c' ℓ' hmem'
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
      have hupd_c_ren := State.update_renameVarToUnnamed (x := x) hnone hroot hupd_c
      rw [hupd_c_ren] at hupd_c'
      injection hupd_c' with hEq
      subst hEq
      obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
      exact ⟨State.not_containsLoanShr_renameVarToUnnamed h₁,
        State.not_containsLoanMut_renameVarToUnnamed h₂,
        State.not_containsBorrowMut_renameVarToUnnamed h₃⟩
  | @absEndSharedLoan Ω_l Ω_r h ℓ v hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    refine ⟨Ω_l.maxUnnamed, fun u hu => ?_⟩
    have hnone := Ω_l.unnamed_eq_none_of_maxUnnamed_lt hu
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hnone
    have hlook' : (Ω_l.renameVarToUnnamed x u).lookup (h.renameVarToUnnamed x u) = some (.loanShr ℓ v) := by
      rw [State.lookup_renameVarToUnnamed hnone hroot, hlook]
    have hupd' := State.update_renameVarToUnnamed (x := x) hnone hroot hupd
    exact StateRel.absEndSharedLoan (by simp [hinAbs]) hlook'
      (State.not_containsBorrowShrRes_renameVarToUnnamed hnoBor) hupd'
      hfreshLoan.renameVarToUnnamed
      ((Hole.uniqueAbsIn_renameVarToUnnamed x u h Ω_l).mpr huniq)
  | @absEndDupSharedBorrow Ω_l A ℓ pre suf hA hvals hloan huniq =>
    refine ⟨Ω_l.maxUnnamed, fun u hu => ?_⟩
    have hnone := Ω_l.unnamed_eq_none_of_maxUnnamed_lt hu
    obtain ⟨h_l, v_l, hlook_l⟩ := hloan
    have hroot_l := State.root_ne_id_of_lookup_of_eq_none hlook_l hnone
    have hlook_l' : (Ω_l.renameVarToUnnamed x u).lookup (h_l.renameVarToUnnamed x u) = some (.loanShr ℓ v_l) := by
      rw [State.lookup_renameVarToUnnamed hnone hroot_l, hlook_l]
    rw [State.renameVarToUnnamed_updateAbsVals]
    exact StateRel.absEndDupSharedBorrow (by simpa using hA) hvals ⟨_, v_l, hlook_l'⟩ huniq
  | @reborrowSharedBorrow Ω_l Ω₁ Ω₂ Ω_r h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions
      hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    refine ⟨Ω_l.maxUnnamed, fun u hu => ?_⟩
    have hnone := Ω_l.unnamed_eq_none_of_maxUnnamed_lt hu
    have hroot_loan := State.root_ne_id_of_lookup_of_eq_none hloan hnone
    have hloan' : (Ω_l.renameVarToUnnamed x u).lookup (h_loan.renameVarToUnnamed x u) = some (.loanShr ℓ₀ v) := by
      rw [State.lookup_renameVarToUnnamed hnone hroot_loan, hloan]
    have hupd' := State.update_renameVarToUnnamed (x := x) hnone hroot_loan hupd
    have hnone₁ : Ω₁ (.unnamed u) = none :=
      (State.update_eq_none_iff hloan hupd (.unnamed u)).mpr hnone
    have hnone₂ : Ω₂ (.unnamed u) = none :=
      (hrew.eq_none_iff (.unnamed u)).mp hnone₁
    rw [State.renameVarToUnnamed_pushAbs]
    refine StateRel.reborrowSharedBorrow hloan' (hpart.mono_freshSym (fun _ hf => hf.renameVarToUnnamed))
      hfreshLoan.renameVarToUnnamed hfreshAbs.renameVarToUnnamed hupd'
      (hrew.renameVarToUnnamed x hnone₁) hnodupInner ?_
      ((Hole.uniqueAbsIn_renameVarToUnnamed x u h_loan Ω_l).mpr huniq)
      (fun p hp => (hfreshSplits p hp).renameVarToUnnamed)
      hneSplits hnodupSplits (hrewSplits.renameVarToUnnamed x hnone₂)
    intro Ω_c' hupd_c' ℓ' hmem'
    obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hloan (.lit .unit)
    have hupd_c_ren := State.update_renameVarToUnnamed (x := x) hnone hroot_loan hupd_c
    rw [hupd_c_ren] at hupd_c'
    injection hupd_c' with hEq
    subst hEq
    obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
    exact ⟨State.not_containsLoanShr_renameVarToUnnamed h₁,
      State.not_containsLoanMut_renameVarToUnnamed h₂,
      State.not_containsBorrowMut_renameVarToUnnamed h₃⟩
  | @absClearValue Ω_l A v pre suf hA hplain hvals huniq =>
    refine ⟨0, fun u _ => ?_⟩
    rw [State.renameVarToUnnamed_updateAbsVals]
    exact StateRel.absClearValue (by simpa using hA) hplain hvals huniq
  | @absDeconstructPair Ω_l A v₀ v₁ pre suf hA hvals hplain₀ hplain₁ huniq =>
    refine ⟨0, fun u _ => ?_⟩
    rw [State.renameVarToUnnamed_updateAbsVals]
    exact StateRel.absDeconstructPair (by simpa using hA) hvals hplain₀ hplain₁ huniq
  | @absDeconstructSum Ω_l A w v τ pre suf hA hw hvals hplain huniq =>
    refine ⟨0, fun u _ => ?_⟩
    rw [State.renameVarToUnnamed_updateAbsVals]
    exact StateRel.absDeconstructSum (by simpa using hA) hw hvals hplain huniq
  | @anonValue Ω_l u₀ v hfreshAnon hclear =>
    refine ⟨max Ω_l.maxUnnamed u₀, fun u hu => ?_⟩
    simp only [Nat.max_lt] at hu
    have hne : u₀ ≠ u := Nat.ne_of_lt hu.2
    have hfresh' : (Ω_l.renameVarToUnnamed x u) (.unnamed u₀) = none := by
      rw [State.renameVarToUnnamed_apply_unnamed_ne x hne, hfreshAnon]
    have hset_eq : (Ω_l.set (.unnamed u₀) v).renameVarToUnnamed x u =
        (Ω_l.renameVarToUnnamed x u).set (.unnamed u₀) v :=
      State.renameVarToUnnamed_set_of_ne_unnamed (fun h => hne (Ident.unnamed.inj h)) v
    rw [hset_eq]
    exact StateRel.anonValue hfresh' hclear
  | @absPerm Ω_l A vals' hA hperm huniq =>
    refine ⟨0, fun u _ => ?_⟩
    rw [State.renameVarToUnnamed_updateAbsVals]
    exact StateRel.absPerm (by simpa using hA) hperm huniq
  | @substLoan Ω_l ℓ_new ℓ_old hfresh hvalid =>
    refine ⟨Ω_l.maxUnnamed, fun u hu => ?_⟩
    have hnone := Ω_l.unnamed_eq_none_of_maxUnnamed_lt hu
    rw [State.renameVarToUnnamed_substLoan]
    exact StateRel.substLoan hfresh.renameVarToUnnamed (hvalid.renameVarToUnnamed hnone)

/-- If `StateRel (Ω_l.set (.var x) v_l) (Ω_r.set (.var x) v_r)` holds for a fresh variable `x`
    (`Ω_l (.var x) = none`, `Ω_r (.var x) = none`), then there exists a fresh anonymous variable `u`
    (`Ω_l (.unnamed u) = none`, `Ω_r (.unnamed u) = none`) such that
    `StateRel (Ω_l.set (.unnamed u) v_l) (Ω_r.set (.unnamed u) v_r)`. -/
theorem StateRel.exists_unnamed_of_set_var {Ω_l Ω_r : State} {x : Var} {v_l v_r : Val}
    (hx_l : Ω_l (.var x) = none) (hx_r : Ω_r (.var x) = none)
    (hrel : StateRel (Ω_l.set (.var x) v_l) (Ω_r.set (.var x) v_r)) :
    ∃ u : Unnamed,
      Ω_l (.unnamed u) = none ∧
      Ω_r (.unnamed u) = none ∧
      StateRel (Ω_l.set (.unnamed u) v_l) (Ω_r.set (.unnamed u) v_r) := by
  obtain ⟨bound, hbound⟩ := hrel.exists_bound_renameVarToUnnamed x
  let u : Unnamed := max bound (max Ω_l.maxUnnamed Ω_r.maxUnnamed) + 1
  have hu_bound : bound < u := by omega
  have hu_l : Ω_l (.unnamed u) = none := Ω_l.unnamed_eq_none_of_maxUnnamed_lt (by omega)
  have hu_r : Ω_r (.unnamed u) = none := Ω_r.unnamed_eq_none_of_maxUnnamed_lt (by omega)
  have hrel_u := hbound u hu_bound
  rw [State.renameVarToUnnamed_set_var_self hx_l, State.renameVarToUnnamed_set_var_self hx_r] at hrel_u
  exact ⟨u, hu_l, hu_r, hrel_u⟩

/-! ## `InitVars.preserves_rel` and `DropVars.preserves_rel` -/

theorem Val.containsLoan_false_of_isAnonClearable {v : Val}
    (hv : v.isAnonClearable = Bool.true) (ℓ : Loan) :
    v.containsLoan ℓ = Bool.false := by
  induction v with
  | lit _ | bot _ | ignored _ => rfl
  | left v _ ih | right v _ ih =>
    simp [Val.isAnonClearable] at hv
    exact ih hv
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.isAnonClearable] at hv
    simp [Val.containsLoan, ih₀ hv.1, ih₁ hv.2]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | sym _ _ =>
    simp [Val.isAnonClearable] at hv

theorem Val.containsSym_false_of_isAnonClearable {v : Val}
    (hv : v.isAnonClearable = Bool.true) (σ : SymId) :
    v.containsSym σ = Bool.false := by
  induction v with
  | lit _ | bot _ | ignored _ => rfl
  | left v _ ih | right v _ ih =>
    simp [Val.isAnonClearable] at hv
    exact ih hv
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.isAnonClearable] at hv
    simp [Val.containsSym, ih₀ hv.1, ih₁ hv.2]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | sym _ _ =>
    simp [Val.isAnonClearable] at hv

theorem Val.containsBorrowShrRes_false_of_isAnonClearable {v : Val}
    (hv : v.isAnonClearable = Bool.true) (ℓ : Loan) :
    v.containsBorrowShrRes ℓ = Bool.false := by
  induction v with
  | lit _ | bot _ | ignored _ => rfl
  | left v _ ih | right v _ ih =>
    simp [Val.isAnonClearable] at hv
    exact ih hv
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.isAnonClearable] at hv
    simp [Val.containsBorrowShrRes, ih₀ hv.1, ih₁ hv.2]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | sym _ _ =>
    simp [Val.isAnonClearable] at hv

theorem Val.substLoan_eq_self_of_isAnonClearable {v : Val}
    (hv : v.isAnonClearable = Bool.true) (ℓ₁ ℓ₀ : Loan) :
    v.substLoan ℓ₁ ℓ₀ = v := by
  induction v with
  | lit _ | bot _ | ignored _ => rfl
  | left v _ ih | right v _ ih =>
    simp [Val.isAnonClearable] at hv
    simp [Val.substLoan, ih hv]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.isAnonClearable] at hv
    simp [Val.substLoan, ih₀ hv.1, ih₁ hv.2]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | sym _ _ =>
    simp [Val.isAnonClearable] at hv

theorem State.FreshLoan.set_of_isAnonClearable {Ω : State} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) (id : Ident) {v : Val} (hv : v.isAnonClearable = Bool.true) :
    (Ω.set id v).FreshLoan ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook
      rw [Val.containsLoan_false_of_isAnonClearable hv ℓ] at hcon
      contradiction
    · exact hfresh (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hfresh (Or.inr ⟨A, hA, hcon⟩)

theorem State.FreshSym.set_of_isAnonClearable {Ω : State} {σ : SymId}
    (hfresh : Ω.FreshSym σ) (id : Ident) {v : Val} (hv : v.isAnonClearable = Bool.true) :
    (Ω.set id v).FreshSym σ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook
      rw [Val.containsSym_false_of_isAnonClearable hv σ] at hcon
      contradiction
    · exact hfresh (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hfresh (Or.inr ⟨A, hA, hcon⟩)

theorem State.not_containsBorrowShrRes_set_of_isAnonClearable {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsBorrowShrRes ℓ) (id : Ident) {v : Val} (hv : v.isAnonClearable = Bool.true) :
    ¬ (Ω.set id v).containsBorrowShrRes ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook
      rw [Val.containsBorrowShrRes_false_of_isAnonClearable hv ℓ] at hcon
      contradiction
    · exact hno (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

theorem Val.containsLoanShr_false_of_isAnonClearable {v : Val}
    (hv : v.isAnonClearable = Bool.true) (ℓ : Loan) :
    v.containsLoanShr ℓ = Bool.false := by
  induction v with
  | lit _ | bot _ | ignored _ => rfl
  | left v _ ih | right v _ ih =>
    simp [Val.isAnonClearable] at hv
    exact ih hv
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.isAnonClearable] at hv
    simp [Val.containsLoanShr, ih₀ hv.1, ih₁ hv.2]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | sym _ _ =>
    simp [Val.isAnonClearable] at hv

theorem State.not_containsLoanShr_set_of_isAnonClearable {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanShr ℓ) (id : Ident) {v : Val} (hv : v.isAnonClearable = Bool.true) :
    ¬ (Ω.set id v).containsLoanShr ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook
      rw [Val.containsLoanShr_false_of_isAnonClearable hv ℓ] at hcon
      contradiction
    · exact hno (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

private theorem Val.containsLoanMut_false_of_isAnonClearable {v : Val}
    (hv : v.isAnonClearable = Bool.true) (ℓ : Loan) :
    v.containsLoanMut ℓ = Bool.false := by
  rcases Bool.eq_false_or_eq_true (v.containsLoanMut ℓ) with ht | hf
  · have hc := Val.containsLoan_of_containsLoanMut ht
    rw [Val.containsLoan_false_of_isAnonClearable hv ℓ] at hc; cases hc
  · exact hf

private theorem Val.containsBorrowMut_false_of_isAnonClearable {v : Val}
    (hv : v.isAnonClearable = Bool.true) (ℓ : Loan) :
    v.containsBorrowMut ℓ = Bool.false := by
  rcases Bool.eq_false_or_eq_true (v.containsBorrowMut ℓ) with ht | hf
  · have hc := Val.containsLoan_of_containsBorrowMut ht
    rw [Val.containsLoan_false_of_isAnonClearable hv ℓ] at hc; cases hc
  · exact hf

private theorem State.not_containsLoanMut_set_of_isAnonClearable {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanMut ℓ) (id : Ident) {v : Val} (hv : v.isAnonClearable = Bool.true) :
    ¬ (Ω.set id v).containsLoanMut ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook
      rw [Val.containsLoanMut_false_of_isAnonClearable hv ℓ] at hcon; cases hcon
    · exact hno (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

private theorem State.not_containsBorrowMut_set_of_isAnonClearable {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsBorrowMut ℓ) (id : Ident) {v : Val} (hv : v.isAnonClearable = Bool.true) :
    ¬ (Ω.set id v).containsBorrowMut ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook
      rw [Val.containsBorrowMut_false_of_isAnonClearable hv ℓ] at hcon; cases hcon
    · exact hno (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

private theorem State.containsBorrowShrRes_set_of_none {Ω : State} {id : Ident} {v : Val} {ℓ : Loan}
    (hnone : Ω id = none) (h : Ω.containsBorrowShrRes ℓ) :
    (Ω.set id v).containsBorrowShrRes ℓ := by
  rcases h with ⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩
  · have hne : id' ≠ id := fun e => by rw [e, hnone] at hlook; cases hlook
    exact Or.inl ⟨id', w, (State.set_ne Ω v hne).trans hlook, hcon⟩
  · exact Or.inr ⟨A, hA, hcon⟩

private theorem State.ValidSubstLoan.set_of_isAnonClearable {Ω : State} {id : Ident} {v : Val} {ℓ : Loan}
    (hnone : Ω id = none) (hv : v.isAnonClearable = Bool.true) (hvalid : Ω.ValidSubstLoan ℓ) :
    (Ω.set id v).ValidSubstLoan ℓ := by
  have hv_bm : v.containsBorrowMut ℓ = Bool.false := Val.containsBorrowMut_false_of_isAnonClearable hv ℓ
  have hv_cnt : v.countBorrowMut ℓ = 0 := Val.countBorrowMut_eq_zero_of_containsBorrowMut_false hv_bm
  rcases hvalid with ⟨hlm, ⟨hcnt, hpair, habs, hcross⟩, hnls, hnbr⟩ | ⟨hls, hnlm, hnbm⟩
  · refine Or.inl ⟨?_, ⟨?_, ?_, habs, ?_⟩,
      State.not_containsLoanShr_set_of_isAnonClearable hnls id hv,
      State.not_containsBorrowShrRes_set_of_isAnonClearable hnbr id hv⟩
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
      · cases hlook₁; rw [hv_bm] at hcon₁; cases hcon₁
      · split at hlook₂
        · cases hlook₂; exact hv_bm
        · exact hpair id₁ id₂ v₁ v₂ hne hlook₁ hlook₂ hcon₁
    · rintro ⟨⟨id', w, hlook, hcon⟩, habs₁⟩
      simp only [State.set_apply] at hlook
      split at hlook
      · cases hlook; rw [hv_bm] at hcon; cases hcon
      · exact hcross ⟨⟨id', w, hlook, hcon⟩, habs₁⟩
  · refine Or.inr ⟨?_,
      State.not_containsLoanMut_set_of_isAnonClearable hnlm id hv,
      State.not_containsBorrowMut_set_of_isAnonClearable hnbm id hv⟩
    rcases hls with ⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩
    · have hne : id' ≠ id := fun e => by rw [e, hnone] at hlook; cases hlook
      exact Or.inl ⟨id', w, (State.set_ne Ω v hne).trans hlook, hcon⟩
    · exact Or.inr ⟨A, hA, hcon⟩

theorem RewriteBorrowShr.set_ne_root {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁) {id : Ident} (hnone : Ω₀ id = none) (v : Val) :
    RewriteBorrowShr ℓ₀ ℓ₁ (Ω₀.set id v) (Ω₁.set id v) := by
  induction hrew with
  | refl => exact .refl _
  | step hprev hlook hupd huniq ih =>
    rename_i Ω_a Ω_b h
    have hnone₁ := (hprev.eq_none_iff id).mp hnone
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hnone₁
    have hlook' : (Ω_a.set id v).lookup h = some (.borrowShr ℓ₀) := by
      rw [State.lookup_set_ne_root Ω_a v hne, hlook]
    have hupd' : (Ω_a.set id v).update h (.borrowShr ℓ₁) = some (Ω_b.set id v) := by
      rw [State.update_set_ne_root Ω_a v (.borrowShr ℓ₁) hne, hupd]; rfl
    exact .step ih hlook' hupd' ((Hole.uniqueAbsIn_set h Ω_a id v).mpr huniq)

theorem RewriteBorrowShrRes.set_ne_root {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁) {id : Ident} (hnone : Ω₀ id = none) (v : Val) :
    RewriteBorrowShrRes ℓ₀ ℓ₁ (Ω₀.set id v) (Ω₁.set id v) := by
  induction hrew with
  | refl => exact .refl _
  | stepShr hprev hlook hupd huniq ih =>
    rename_i Ω_a Ω_b h
    have hnone₁ := (hprev.eq_none_iff id).mp hnone
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hnone₁
    have hlook' : (Ω_a.set id v).lookup h = some (.borrowShr ℓ₀) := by
      rw [State.lookup_set_ne_root Ω_a v hne, hlook]
    have hupd' : (Ω_a.set id v).update h (.borrowShr ℓ₁) = some (Ω_b.set id v) := by
      rw [State.update_set_ne_root Ω_a v (.borrowShr ℓ₁) hne, hupd]; rfl
    exact .stepShr ih hlook' hupd' ((Hole.uniqueAbsIn_set h Ω_a id v).mpr huniq)
  | stepRes hprev hlook hupd huniq ih =>
    rename_i Ω_a Ω_b h
    have hnone₁ := (hprev.eq_none_iff id).mp hnone
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hnone₁
    have hlook' : (Ω_a.set id v).lookup h = some (.borrowRes ℓ₀) := by
      rw [State.lookup_set_ne_root Ω_a v hne, hlook]
    have hupd' : (Ω_a.set id v).update h (.borrowRes ℓ₁) = some (Ω_b.set id v) := by
      rw [State.update_set_ne_root Ω_a v (.borrowRes ℓ₁) hne, hupd]; rfl
    exact .stepRes ih hlook' hupd' ((Hole.uniqueAbsIn_set h Ω_a id v).mpr huniq)

theorem RewriteBorrowShrList.set_ne_root {splits : List (Loan × Loan)} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShrList splits Ω₀ Ω₁) {id : Ident} (hnone : Ω₀ id = none) (v : Val) :
    RewriteBorrowShrList splits (Ω₀.set id v) (Ω₁.set id v) := by
  induction hrew with
  | nil _ => exact .nil _
  | cons hstep hrest ih =>
    have hnone₁ := (hstep.eq_none_iff id).mp hnone
    exact .cons (hstep.set_ne_root hnone v) (ih hnone₁)

theorem State.lookupAll_set_ne_root {Ω : State} {hs : List Hole} {v : Val} {id : Ident}
    (hlooks : Ω.lookupAll hs v) (hnone : Ω id = none) (w : Val) :
    (Ω.set id w).lookupAll hs v := by
  intro h hh
  have hlook := hlooks h hh
  have hne := State.root_ne_id_of_lookup_of_eq_none hlook hnone
  rw [State.lookup_set_ne_root Ω w hne, hlook]

theorem State.updateAll_set_ne_root {Ω Ω' : State} {hs : List Hole} {w_upd : Val} {id : Ident}
    (hroots : ∀ h ∈ hs, h.root ≠ .id id)
    (hupds : Ω.updateAll hs w_upd = some Ω') (w : Val) :
    (Ω.set id w).updateAll hs w_upd = some (Ω'.set id w) := by
  induction hs generalizing Ω with
  | nil =>
    simp [State.updateAll] at hupds ⊢
    subst hupds; rfl
  | cons h hs ih =>
    simp only [State.updateAll] at hupds ⊢
    cases hupd₁ : Ω.update h w_upd with
    | none => simp [hupd₁] at hupds
    | some Ω₁ =>
      simp only [hupd₁] at hupds
      have hroot_h := hroots h (.head hs)
      rw [State.update_set_ne_root Ω w w_upd hroot_h, hupd₁]
      exact ih (fun h' hh' => hroots h' (.tail h hh')) hupds

/-- Setting a fresh variable `.var x` to any value `v` with `v.isAnonClearable = true`
    (such as `.lit l` or `.bot τ`) preserves `StateRel`. -/
theorem StateRel.set_var_of_isAnonClearable {Ω_l Ω_r : State}
    (hrel : StateRel Ω_l Ω_r) {x : Var} (hx_l : Ω_l (.var x) = none)
    {v : Val} (hv : v.isAnonClearable = Bool.true) :
    StateRel (Ω_l.set (.var x) v) (Ω_r.set (.var x) v) := by
  have hne_vu : ∀ u₀ : Unnamed, Ident.var x ≠ .unnamed u₀ := fun _ h => Ident.noConfusion h
  have hne_uv : ∀ u₀ : Unnamed, Ident.unnamed u₀ ≠ .var x := fun _ h => Ident.noConfusion h
  induction hrel with
  | refl Ω =>
    exact StateRel.refl (Ω.set (.var x) v)
  | @trans Ω_a Ω_mid Ω_b h₁ _ ih₁ ih₂ =>
    have hx_mid : Ω_mid (.var x) = none := (h₁.var_eq_none_iff x).mp hx_l
    exact StateRel.trans (ih₁ hx_l) (ih₂ hx_mid)
  | @toSymbolic Ω_l Ω_r h w σ τ hlook hplain hfresh hupd hsize hty huniq =>
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    have hlook' : (Ω_l.set (.var x) v).lookup h = some w := by
      rw [State.lookup_set_ne_root Ω_l v hne, hlook]
    have hupd' : (Ω_l.set (.var x) v).update h (.sym σ τ) = some (Ω_r.set (.var x) v) := by
      rw [State.update_set_ne_root Ω_l v (.sym σ τ) hne, hupd]; rfl
    exact StateRel.toSymbolic hlook' hplain (hfresh.set_of_isAnonClearable (.var x) hv) hupd' hsize hty
      ((Hole.uniqueAbsIn_set h Ω_l (.var x) v).mpr huniq)
  | @moveValue Ω_l Ω₁ h w u₀ τ hlook hnoOuter hnotInBor hnotInAbs hupd hfresh hsize =>
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    have hlook' : (Ω_l.set (.var x) v).lookup h = some w := by
      rw [State.lookup_set_ne_root Ω_l v hne, hlook]
    have hupd' : (Ω_l.set (.var x) v).update h (.bot τ) = some (Ω₁.set (.var x) v) := by
      rw [State.update_set_ne_root Ω_l v (.bot τ) hne, hupd]; rfl
    have hfresh' : (Ω₁.set (.var x) v) (.unnamed u₀) = none := by
      rw [State.set_ne _ _ (hne_uv u₀), hfresh]
    rw [State.set_set_comm Ω₁ w v (hne_uv u₀)]
    exact StateRel.moveValue hlook' hnoOuter hnotInBor hnotInAbs hupd' hfresh' hsize
  | @toAbs Ω_l u₀ w As hlook htoAbs hnodup hfresh =>
    have hlook' : (Ω_l.set (.var x) v) (.unnamed u₀) = some w := by
      rw [State.set_ne _ _ (hne_uv u₀), hlook]
    have hcomm : ((Ω_l.erase (.unnamed u₀)).pushAbsList As).set (.var x) v =
        (((Ω_l.set (.var x) v).erase (.unnamed u₀)).pushAbsList As) := by
      apply State.ext
      · intro id'
        simp only [State.set_apply, State.pushAbsList_apply, State.erase_apply]
        by_cases h₁ : id' == .var x <;> by_cases h₂ : id' == .unnamed u₀
        · have e₁ := eq_of_beq h₁; subst e₁; simp at h₂
        · simp [h₁, h₂]
        · simp [h₁, h₂]
        · simp [h₁, h₂]
      · rfl
    rw [hcomm]
    exact StateRel.toAbs hlook' htoAbs hnodup (fun A hA => (hfresh A hA).set (.var x) v)
  | @mergeAbs Ω_l A₀ A₁ A hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    refine StateRel.mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs ?_ ?_
    · intro ℓ h₁ h₂
      exact State.not_containsLoanShr_set_of_isAnonClearable (hnoDupShr ℓ h₁ h₂) (.var x) hv
    · intro ℓ h₁ h₂
      obtain ⟨hf, hc⟩ := hnoDupMut ℓ h₁ h₂
      exact ⟨hf.set_of_isAnonClearable (.var x) hv, hc⟩
  | @clearAbs Ω_l A hA hempty huniq =>
    exact StateRel.clearAbs hA hempty huniq
  | @freshMutLoan Ω_l Ω₁ h w ℓ τ u₀ hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs =>
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    have hlook' : (Ω_l.set (.var x) v).lookup h = some w := by
      rw [State.lookup_set_ne_root Ω_l v hne, hlook]
    have hupd' : (Ω_l.set (.var x) v).update h (.loanMut ℓ τ) = some (Ω₁.set (.var x) v) := by
      rw [State.update_set_ne_root Ω_l v (.loanMut ℓ τ) hne, hupd]; rfl
    have hfresh' : (Ω₁.set (.var x) v) (.unnamed u₀) = none := by
      rw [State.set_ne _ _ (hne_uv u₀), hfreshAnon]
    rw [State.set_set_comm Ω₁ (.borrowMut ℓ w) v (hne_uv u₀)]
    exact StateRel.freshMutLoan hlook' (hfreshLoan.set_of_isAnonClearable (.var x) hv) hupd' hfresh' hsize
      hnotInShr hnotInAbs
  | @freshSharedLoan Ω_l Ω_r h w ℓ hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr =>
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    have hlook' : (Ω_l.set (.var x) v).lookup h = some w := by
      rw [State.lookup_set_ne_root Ω_l v hne, hlook]
    have hupd' : (Ω_l.set (.var x) v).update h (.loanShr ℓ w) = some (Ω_r.set (.var x) v) := by
      rw [State.update_set_ne_root Ω_l v (.loanShr ℓ w) hne, hupd]; rfl
    exact StateRel.freshSharedLoan hlook' (hfreshLoan.set_of_isAnonClearable (.var x) hv) hupd' hnotLoanShr
      ((Hole.uniqueAbsIn_set h Ω_l (.var x) v).mpr huniq) hnotStepShr
  | @reborrowMutBorrow Ω_l Ω₁ h ℓ₀ ℓ₁ w τ u₀ hlook hfreshLoan hupd hfreshAnon hsize huniq =>
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    have hlook' : (Ω_l.set (.var x) v).lookup h = some (.borrowMut ℓ₀ w) := by
      rw [State.lookup_set_ne_root Ω_l v hne, hlook]
    have hupd' : (Ω_l.set (.var x) v).update h (.borrowMut ℓ₁ w) = some (Ω₁.set (.var x) v) := by
      rw [State.update_set_ne_root Ω_l v (.borrowMut ℓ₁ w) hne, hupd]; rfl
    have hfresh' : (Ω₁.set (.var x) v) (.unnamed u₀) = none := by
      rw [State.set_ne _ _ (hne_uv u₀), hfreshAnon]
    rw [State.set_set_comm Ω₁ (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)) v (hne_uv u₀)]
    exact StateRel.reborrowMutBorrow hlook' (hfreshLoan.set_of_isAnonClearable (.var x) hv) hupd' hfresh' hsize
      ((Hole.uniqueAbsIn_set h Ω_l (.var x) v).mpr huniq)
  | @freshSharedBorrow Ω_l h ℓ w u₀ hlook hfreshAnon =>
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    have hlook' : (Ω_l.set (.var x) v).lookup h = some (.loanShr ℓ w) := by
      rw [State.lookup_set_ne_root Ω_l v hne, hlook]
    have hfresh' : (Ω_l.set (.var x) v) (.unnamed u₀) = none := by
      rw [State.set_ne _ _ (hne_uv u₀), hfreshAnon]
    rw [State.set_set_comm Ω_l (.borrowShr ℓ) v (hne_uv u₀)]
    exact StateRel.freshSharedBorrow hlook' hfresh'
  | @reborrowSharedLoan Ω_l Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ w w_keep w_fresh splits absId regions
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    have hlook' : (Ω_l.set (.var x) v).lookup h_loan = some (.loanShr ℓ₀ w) := by
      rw [State.lookup_set_ne_root Ω_l v hne, hlook]
    have hupd' : (Ω_l.set (.var x) v).update h_loan (.loanShr ℓ₁ w_fresh) = some (Ω₁.set (.var x) v) := by
      rw [State.update_set_ne_root Ω_l v (.loanShr ℓ₁ w_fresh) hne, hupd]; rfl
    have hx₁ : Ω₁ (.var x) = none :=
      (State.update_eq_none_iff hlook hupd (.var x)).mpr hx_l
    have hx₂ : Ω₂ (.var x) = none :=
      (hrew.eq_none_iff (.var x)).mp hx₁
    have hx₃ : Ω₃ (.var x) = none :=
      (hrewSplits.eq_none_iff (.var x)).mp hx₂
    refine StateRel.reborrowSharedLoan hlook'
      (hpart.mono_freshSym (fun _ hf => hf.set_of_isAnonClearable (.var x) hv))
      (hfreshLoan.set_of_isAnonClearable (.var x) hv)
      hfreshAbs hupd'
      (State.not_containsLoanShr_set_of_isAnonClearable hnoLoanShr (.var x) hv)
      (hrew.set_ne_root hx₁ v) ?_ hnodupInner ?_
      ((Hole.uniqueAbsIn_set h_loan Ω_l (.var x) v).mpr huniq)
      (fun p hp => (hfreshSplits p hp).set_of_isAnonClearable (.var x) hv)
      hneSplits hnodupSplits (hrewSplits.set_ne_root hx₂ v)
    · rcases hnoMut with rfl | hfn
      · left; rfl
      · right
        intro hnoBor'
        exact (hfn (fun hb => hnoBor' (State.containsBorrowShrRes_set_of_none hx₂ hb))).set_of_isAnonClearable (.var x) hv
    · intro Ω_c' hupd_c' ℓ' hmem'
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
      have hupd_c_set : (Ω_l.set (.var x) v).update h_loan (.lit .unit) = some (Ω_c.set (.var x) v) := by
        rw [State.update_set_ne_root Ω_l v (.lit .unit) hne, hupd_c]; rfl
      rw [hupd_c_set] at hupd_c'
      injection hupd_c' with hEq
      subst hEq
      obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
      exact ⟨State.not_containsLoanShr_set_of_isAnonClearable h₁ (.var x) hv,
        State.not_containsLoanMut_set_of_isAnonClearable h₂ (.var x) hv,
        State.not_containsBorrowMut_set_of_isAnonClearable h₃ (.var x) hv⟩
  | @absEndSharedLoan Ω_l Ω_r h ℓ w hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    have hlook' : (Ω_l.set (.var x) v).lookup h = some (.loanShr ℓ w) := by
      rw [State.lookup_set_ne_root Ω_l v hne, hlook]
    have hupd' : (Ω_l.set (.var x) v).update h w = some (Ω_r.set (.var x) v) := by
      rw [State.update_set_ne_root Ω_l v w hne, hupd]; rfl
    exact StateRel.absEndSharedLoan hinAbs hlook'
      (State.not_containsBorrowShrRes_set_of_isAnonClearable hnoBor (.var x) hv) hupd'
      (hfreshLoan.set_of_isAnonClearable (.var x) hv)
      ((Hole.uniqueAbsIn_set h Ω_l (.var x) v).mpr huniq)
  | @absEndDupSharedBorrow Ω_l A ℓ pre suf hA hvals hloan huniq =>
    obtain ⟨h_l, v_l, hlook_l⟩ := hloan
    have hne_l := State.root_ne_id_of_lookup_of_eq_none hlook_l hx_l
    have hlook_l' : (Ω_l.set (.var x) v).lookup h_l = some (.loanShr ℓ v_l) := by
      rw [State.lookup_set_ne_root Ω_l v hne_l, hlook_l]
    exact StateRel.absEndDupSharedBorrow hA hvals ⟨h_l, v_l, hlook_l'⟩ huniq
  | @reborrowSharedBorrow Ω_l Ω₁ Ω₂ Ω_r h_loan ℓ₀ ℓ₁ w w_keep w_fresh splits absId regions
      hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    have hne_loan := State.root_ne_id_of_lookup_of_eq_none hloan hx_l
    have hloan' : (Ω_l.set (.var x) v).lookup h_loan = some (.loanShr ℓ₀ w) := by
      rw [State.lookup_set_ne_root Ω_l v hne_loan, hloan]
    have hupd' : (Ω_l.set (.var x) v).update h_loan (.loanShr ℓ₀ w_keep) = some (Ω₁.set (.var x) v) := by
      rw [State.update_set_ne_root Ω_l v (.loanShr ℓ₀ w_keep) hne_loan, hupd]; rfl
    have hx₁ : Ω₁ (.var x) = none :=
      (State.update_eq_none_iff hloan hupd (.var x)).mpr hx_l
    have hx₂ : Ω₂ (.var x) = none :=
      (hrew.eq_none_iff (.var x)).mp hx₁
    refine StateRel.reborrowSharedBorrow hloan'
      (hpart.mono_freshSym (fun _ hf => hf.set_of_isAnonClearable (.var x) hv))
      (hfreshLoan.set_of_isAnonClearable (.var x) hv)
      hfreshAbs hupd' (hrew.set_ne_root hx₁ v) hnodupInner ?_
      ((Hole.uniqueAbsIn_set h_loan Ω_l (.var x) v).mpr huniq)
      (fun p hp => (hfreshSplits p hp).set_of_isAnonClearable (.var x) hv)
      hneSplits hnodupSplits (hrewSplits.set_ne_root hx₂ v)
    intro Ω_c' hupd_c' ℓ' hmem'
    obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hloan (.lit .unit)
    have hupd_c_set : (Ω_l.set (.var x) v).update h_loan (.lit .unit) = some (Ω_c.set (.var x) v) := by
      rw [State.update_set_ne_root Ω_l v (.lit .unit) hne_loan, hupd_c]; rfl
    rw [hupd_c_set] at hupd_c'
    injection hupd_c' with hEq
    subst hEq
    obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
    exact ⟨State.not_containsLoanShr_set_of_isAnonClearable h₁ (.var x) hv,
      State.not_containsLoanMut_set_of_isAnonClearable h₂ (.var x) hv,
      State.not_containsBorrowMut_set_of_isAnonClearable h₃ (.var x) hv⟩
  | @absClearValue Ω_l A w pre suf hA hplain hvals huniq =>
    exact StateRel.absClearValue hA hplain hvals huniq
  | @absDeconstructPair Ω_l A v₀ v₁ pre suf hA hvals hplain₀ hplain₁ huniq =>
    exact StateRel.absDeconstructPair hA hvals hplain₀ hplain₁ huniq
  | @absDeconstructSum Ω_l A w v₀ τ pre suf hA hw hvals hplain huniq =>
    exact StateRel.absDeconstructSum hA hw hvals hplain huniq
  | @anonValue Ω_l u₀ w hfreshAnon hclear =>
    have hfresh' : (Ω_l.set (.var x) v) (.unnamed u₀) = none := by
      rw [State.set_ne _ _ (hne_uv u₀), hfreshAnon]
    rw [State.set_set_comm Ω_l w v (hne_uv u₀)]
    exact StateRel.anonValue hfresh' hclear
  | @absPerm Ω_l A vals' hA hperm huniq =>
    exact StateRel.absPerm hA hperm huniq
  | @substLoan Ω_l ℓ_new ℓ_old hfresh hvalid =>
    have hsub_eq : (Ω_l.substLoan ℓ_new ℓ_old).set (.var x) v =
        (Ω_l.set (.var x) v).substLoan ℓ_new ℓ_old := by
      apply State.ext
      · intro id'
        simp only [State.set_apply, State.substLoan_apply]
        by_cases h₁ : id' == .var x
        · simp [h₁, Val.substLoan_eq_self_of_isAnonClearable hv ℓ_new ℓ_old]
        · simp [h₁]
      · rfl
    rw [hsub_eq]
    exact StateRel.substLoan (hfresh.set_of_isAnonClearable (.var x) hv)
      (hvalid.set_of_isAnonClearable hx_l hv)

theorem ValStateRel.of_isAnonClearable {Ω_l Ω_r : State} (hrel : StateRel Ω_l Ω_r)
    {v : Val} (hv : v.isAnonClearable = Bool.true) :
    ValStateRel v Ω_l v Ω_r := by
  intro x hx_l _
  exact hrel.set_var_of_isAnonClearable hx_l hv

theorem InitVars.preserves_rel {Ω_l Ω_r Ω'_r : State} {xs : List (Var × Ty)}
    (hrel : StateRel Ω_l Ω_r)
    (hinit : InitVars Ω_r xs Ω'_r) :
    ∃ Ω'_l, InitVars Ω_l xs Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  induction hinit generalizing Ω_l with
  | nil _ =>
    exact ⟨Ω_l, .nil Ω_l, hrel⟩
  | @cons Ω_r _ x τ _ hfresh _ ih =>
    have hfresh_l : Ω_l (.var x) = none := (hrel.var_eq_none_iff x).mpr hfresh
    have hrel₁ : StateRel (Ω_l.set (.var x) (.bot τ)) (Ω_r.set (.var x) (.bot τ)) :=
      hrel.set_var_of_isAnonClearable hfresh_l rfl
    obtain ⟨Ω'_l, hinit_l, hrel'⟩ := ih hrel₁
    exact ⟨Ω'_l, .cons hfresh_l hinit_l, hrel'⟩

/-! ## Derived Symbolic Shared Reborrow Rules (`reborrowSharedLoanZero`, `reborrowSharedBorrow_sym`) -/

private theorem Val.containsLoanShr_false_of_lookup_not_containsLoanShr {Ω : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some v) (hno : ¬ Ω.containsLoanShr ℓ) :
    v.containsLoanShr ℓ = Bool.false := by
  induction h generalizing v with
  | id i =>
    rcases Bool.eq_false_or_eq_true (v.containsLoanShr ℓ) with ht | hf
    · exfalso; exact hno (Or.inl ⟨i, v, hlook, ht⟩)
    · exact hf
  | abs id₀ idx =>
    simp only [State.lookup] at hlook
    cases hfind : Ω.findAbs? id₀ with
    | none => simp [hfind] at hlook
    | some A =>
      simp only [hfind] at hlook
      rcases Bool.eq_false_or_eq_true (v.containsLoanShr ℓ) with ht | hf
      · exfalso
        refine hno (Or.inr ⟨A, List.mem_of_find?_eq_some hfind, ?_⟩)
        simp only [RegionAbs.containsLoanShr, List.any_eq_true]
        exact ⟨v, List.mem_of_getElem? hlook, ht⟩
      · exact hf
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;>
      (split at hlook <;> try contradiction) <;>
      cases hlook <;> have hp := ih ‹_› <;> simp_all [Val.containsLoanShr]

private theorem State.not_containsLoanShr_of_update_any {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
    (hupd : Ω.update h w = some Ω') (hno : ¬ Ω.containsLoanShr ℓ)
    (hw : w.containsLoanShr ℓ = Bool.false) :
    ¬ Ω'.containsLoanShr ℓ := by
  induction h generalizing w Ω' with
  | id i =>
    simp [State.update] at hupd; subst hupd
    rintro (⟨id', v', hget, hcon⟩ | ⟨A, hA, hcon⟩)
    · simp only [State.set_apply] at hget
      split at hget
      · cases hget; rw [hw] at hcon; contradiction
      · exact hno (Or.inl ⟨id', v', hget, hcon⟩)
    · exact hno (Or.inr ⟨A, hA, hcon⟩)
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
        · simp only [hEq, ↓reduceIte, RegionAbs.containsLoanShr, List.any_eq_true] at hcon
          obtain ⟨u, hu, hucon⟩ := hcon
          rcases List.mem_or_eq_of_mem_set hu with huA | rfl
          · refine hno (Or.inr ⟨A, List.mem_of_find?_eq_some hfind, ?_⟩)
            simp only [RegionAbs.containsLoanShr, List.any_eq_true]
            exact ⟨u, huA, hucon⟩
          · rw [hw] at hucon; contradiction
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hcon
          exact hno (Or.inr ⟨B, hB, hcon⟩)
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsLoanShr_false_of_lookup_not_containsLoanShr hpair hno
      simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsLoanShr, hw, hp.2])
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsLoanShr_false_of_lookup_not_containsLoanShr hpair hno
      simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsLoanShr, hp.1, hw])
    · split at hupd <;> try contradiction
      exact ih hupd hw
    · split at hupd <;> try contradiction
      exact ih hupd hw
    · split at hupd <;> try contradiction
      exact ih hupd hw
    · split at hupd <;> try contradiction
      rename_i ℓ' v₀ hloan
      have hp := Val.containsLoanShr_false_of_lookup_not_containsLoanShr hloan hno
      simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsLoanShr, hp.1, hw])

/-- Derived 0-borrow symbolic `Le-Reborrow-SharedLoan`:
    `Ω[loan^s ℓ₀ v] ≤ Ω[loan^s ℓ₁ (σ : τ)], A { borrow^s ℓ₁, loan^s ℓ₀ v }`. -/
theorem StateRel.reborrowSharedLoanZero {Ω_l Ω₁ : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v : Val}
    {σ : SymId} {τ : Ty} {absId : AbsId} {regions : List RegionVar}
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hplain : v.isPlainVal = Bool.true)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshSym : Ω_l.FreshSym σ)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ (.sym σ τ)) = some Ω₁)
    (hnoLoanShr : ∀ Ω_mid, Ω_l.update h_loan (.loanShr ℓ₁ v) = some Ω_mid → ¬ Ω_mid.containsLoanShr ℓ₀)
    (hsize : v.sizeof = τ.sizeof := by rfl)
    (hty : v.ty = τ := by first | rfl | assumption)
    (huniq : h_loan.UniqueAbsIn Ω_l := by first | trivial | decide) :
    StateRel Ω_l
      (Ω₁.pushAbs
        { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v] }) := by
  obtain ⟨Ω_mid, hupd_mid, hlook_mid⟩ := State.update_lookup_self hlook (.loanShr ℓ₁ v)
  have hupd_step_mid : Ω_mid.update (.step h_loan .loanShr) (.sym σ τ) = some Ω₁ := by
    have happ := State.update_append hlook_mid (.step .here .loanShr) (w := .sym σ τ) (v' := .loanShr ℓ₁ (.sym σ τ)) rfl
    simpa only [Hole.append] using happ.trans ((State.update_idem hupd_mid _).trans hupd)
  have hnoLoanShr₁ : ¬ Ω₁.containsLoanShr ℓ₀ :=
    State.not_containsLoanShr_of_update_any hupd_step_mid (hnoLoanShr Ω_mid hupd_mid) rfl
  exact StateRel.reborrowSharedLoan hlook (.sym hplain hfreshSym hsize hty)
    hfreshLoan hfreshAbs hupd hnoLoanShr₁ (.refl Ω₁) (Or.inl rfl)
    (by simp [Val.allLoansShr_eq_nil_of_isPlainVal hplain])
    (by intro _ _ _ h; simp [Val.allLoansShr_eq_nil_of_isPlainVal hplain] at h)
    huniq

/-- Derived single-hole symbolic `Le-Reborrow-SharedBorrow`:
    `Ω[borrow^s ℓ₀] ≤ Ω[borrow^s ℓ₁], A { borrow^s ℓ₀, loan^s ℓ₁ (σ : τ) }`. -/
theorem StateRel.reborrowSharedBorrow_sym {Ω_l Ω₁ : State} {h_loan h_bor : Hole} {ℓ₀ ℓ₁ : Loan}
    {v : Val} {σ : SymId} {τ : Ty} {absId : AbsId} {regions : List RegionVar}
    (hloan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hplain : v.isPlainVal = Bool.true)
    (hbor : Ω_l.lookup h_bor = some (.borrowShr ℓ₀))
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshSym : Ω_l.FreshSym σ)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_bor (.borrowShr ℓ₁) = some Ω₁)
    (hsize : v.sizeof = τ.sizeof := by rfl)
    (hty : v.ty = τ := by first | rfl | assumption)
    (huniq_loan : h_loan.UniqueAbsIn Ω_l := by first | trivial | decide)
    (huniq_bor : h_bor.UniqueAbsIn Ω_l := by first | trivial | decide) :
    StateRel Ω_l
      (Ω₁.pushAbs
        { absId := absId, regions := regions, vals := [.borrowShr ℓ₀, .loanShr ℓ₁ (.sym σ τ)] }) := by
  have hupd_self : Ω_l.update h_loan (.loanShr ℓ₀ v) = some Ω_l :=
    State.update_self_of_lookup_uniqueAbsIn huniq_loan hloan
  exact StateRel.reborrowSharedBorrow hloan (.sym hplain hfreshSym hsize hty)
    hfreshLoan hfreshAbs hupd_self (.step (.refl Ω_l) hbor hupd huniq_bor)
    (by simp [Val.allLoansShr_eq_nil_of_isPlainVal hplain])
    (by intro _ _ _ h; simp [Val.allLoansShr_eq_nil_of_isPlainVal hplain] at h)
    huniq_loan

end LeanDev.LLBCSharp
