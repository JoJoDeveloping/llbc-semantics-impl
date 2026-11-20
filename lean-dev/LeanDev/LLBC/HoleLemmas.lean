/-
  Algebraic and Preservation Lemmas for `Hole`, `ValHole`, `Val.lookup`, and `Val.update`.
-/
import LeanDev.LLBC.Holes

namespace LeanDev.LLBC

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
  | here => exact ⟨w, rfl, rfl⟩
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals
      rename_i hmatch
      simp only [update, hmatch]
      obtain ⟨v', hupd, hlook'⟩ := ih hmatch _
      exact ⟨v', hupd, by simp [lookup, hlook']⟩

theorem lookup_of_update {v v' : Val} {vh : ValHole} {w : Val} (hupd : v.update vh w = some v') :
    v'.lookup vh = some w := by
  induction vh generalizing w v' with
  | here =>
    simp [update] at hupd; subst hupd; rfl
  | step vh δ ih =>
    cases δ <;> simp only [update] at hupd <;> split at hupd <;> try contradiction
    all_goals simp [lookup, ih hupd]

theorem update_idem {v v' : Val} {vh : ValHole} {w₁ : Val}
    (hupd : v.update vh w₁ = some v') (w₂ : Val) :
    v'.update vh w₂ = v.update vh w₂ := by
  induction vh generalizing w₁ w₂ v' with
  | here => simp [update] at hupd ⊢
  | step vh δ ih =>
    cases δ <;> simp only [update] at hupd ⊢ <;> split at hupd <;> try contradiction
    all_goals simp [lookup_of_update hupd, ih hupd]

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

/-! ## `Val.substLoan` Lemmas -/

namespace Val

end Val

namespace Val

end Val

/-! ## Atomic Values -/

namespace Val

end Val

/-- Append two `ValHole` paths. -/
def ValHole.append (vh₁ : ValHole) : ValHole → ValHole
  | .here => vh₁
  | .step vh₂ δ => .step (vh₁.append vh₂) δ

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

end Hole

namespace Val

theorem lookup_append (v : Val) {vh₁ : ValHole} {u : Val}
    (hlook : v.lookup vh₁ = some u) (vh₂ : ValHole) :
    v.lookup (vh₁.append vh₂) = u.lookup vh₂ := by
  induction vh₂ with
  | here => simpa [ValHole.append, lookup] using hlook
  | step vh₂ δ ih =>
    cases δ <;> simp only [ValHole.append, lookup, ih]

theorem lookup_append_none {v : Val} {vh₁ : ValHole}
    (hlook : v.lookup vh₁ = none) (vh₂ : ValHole) :
    v.lookup (vh₁.append vh₂) = none := by
  induction vh₂ with
  | here => exact hlook
  | step vh₂ δ ih =>
    cases δ <;> simp [ValHole.append, lookup, ih]

theorem update_append {v : Val} {vh₁ : ValHole} {u u' : Val}
    (hlook : v.lookup vh₁ = some u) (vh₂ : ValHole) {w : Val}
    (hupd : u.update vh₂ w = some u') :
    v.update (vh₁.append vh₂) w = v.update vh₁ u' := by
  induction vh₂ generalizing w u' with
  | here =>
    simp [update] at hupd; subst hupd; rfl
  | step vh₂ δ ih =>
    cases δ <;> simp only [update] at hupd <;>
      simp only [ValHole.append, update, lookup_append v hlook vh₂] <;>
      split at hupd <;> try contradiction
    all_goals rename_i hmatch; simp [ih hupd]

theorem update_append_inv {v v' u w : Val} {vh₁ : ValHole}
    (hlook : v.lookup vh₁ = some u) (vh₂ : ValHole)
    (hupd : v.update (vh₁.append vh₂) w = some v') :
    ∃ u', u.update vh₂ w = some u' ∧ v.update vh₁ u' = some v' := by
  induction vh₂ generalizing w v' with
  | here => exact ⟨w, rfl, hupd⟩
  | step vh₂ δ ih =>
    cases δ <;> simp only [ValHole.append, update, lookup_append v hlook vh₂] at hupd <;>
      simp only [update] <;> split at hupd <;> try contradiction
    all_goals
      rename_i hmatch
      obtain ⟨u', hu', hv'⟩ := ih hupd
      exact ⟨u', by simp [hu'], hv'⟩

theorem lookup_step_isSome_of_update_append {v v' : Val} {vh₀ : ValHole} {δ : ValStep}
    {vh : ValHole} {w : Val} (hupd : v.update ((vh₀.step δ).append vh) w = some v') :
    ∃ u, v.lookup (vh₀.step δ) = some u := by
  cases hlook : v.lookup (vh₀.step δ) with
  | some u => exact ⟨u, rfl⟩
  | none =>
    cases vh with
    | here =>
      cases δ <;> simp only [lookup] at hlook <;> simp only [ValHole.append, update] at hupd <;>
        split at hupd <;> try contradiction
      all_goals rename_i hmatch; simp [hmatch] at hlook
    | step vh' δ' =>
      have hnone := lookup_append_none hlook vh'
      cases δ' <;> simp [ValHole.append, update, hnone] at hupd

theorem lookup_step_of_update_step_ne {v v₁ : Val} {vh₀ : ValHole} {δ₁ δ₂ : ValStep} {u₁' : Val}
    (hne : δ₁ ≠ δ₂) (hupd : v.update (vh₀.step δ₁) u₁' = some v₁) :
    v₁.lookup (vh₀.step δ₂) = v.lookup (vh₀.step δ₂) := by
  cases δ₁ <;> cases δ₂ <;> try (exact False.elim (hne rfl))
  all_goals
    simp only [update] at hupd
    split at hupd <;> try contradiction
    rename_i hmatch
    simp [lookup, hmatch, lookup_of_update hupd]

theorem update_step_comm_of_ne {v v₁ v₂ : Val} {vh₀ : ValHole} {δ₁ δ₂ : ValStep} {u₁' u₂' : Val}
    (hne : δ₁ ≠ δ₂)
    (hupd₁ : v.update (vh₀.step δ₁) u₁' = some v₁)
    (hupd₂ : v.update (vh₀.step δ₂) u₂' = some v₂) :
    ∃ v₁₂, v₁.update (vh₀.step δ₂) u₂' = some v₁₂ ∧
      v₂.update (vh₀.step δ₁) u₁' = some v₁₂ := by
  cases δ₁ <;> cases δ₂ <;> try (exact False.elim (hne rfl))
  all_goals
    simp only [update] at hupd₁ hupd₂
    split at hupd₁ <;> try contradiction
    rename_i hmatch₁
    rw [hmatch₁] at hupd₂
    try contradiction
  · obtain ⟨v₁₂, h₁₂, _⟩ := update_lookup_self v vh₀ hmatch₁ (.pair u₁' u₂')
    exact ⟨v₁₂, by simp [update, lookup_of_update hupd₁, update_idem hupd₁, h₁₂],
      by simp [update, lookup_of_update hupd₂, update_idem hupd₂, h₁₂]⟩
  · obtain ⟨v₁₂, h₁₂, _⟩ := update_lookup_self v vh₀ hmatch₁ (.pair u₂' u₁')
    exact ⟨v₁₂, by simp [update, lookup_of_update hupd₁, update_idem hupd₁, h₁₂],
      by simp [update, lookup_of_update hupd₂, update_idem hupd₂, h₁₂]⟩

theorem update_self_of_lookup {v u : Val} {vh : ValHole} (hlook : v.lookup vh = some u) :
    v.update vh u = some v := by
  induction vh generalizing u with
  | here => simp [lookup] at hlook; simp [update, hlook]
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook <;> simp only [update] <;>
      split at hlook <;> try contradiction
    all_goals cases hlook; exact ih ‹_›

theorem update_sizeof_eq {v v' u w : Val} {vh : ValHole}
    (hlook : v.lookup vh = some u) (hupd : v.update vh w = some v') (hsize : w.sizeof = u.sizeof) :
    v'.sizeof = v.sizeof := by
  induction vh generalizing u w v' with
  | here =>
    simp [lookup, update] at hlook hupd; subst hlook hupd; exact hsize
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook <;> simp only [update] at hupd <;>
      split at hlook <;> try contradiction
    all_goals
      rename_i hmatch
      cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.sizeof, hsize])

end Val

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

end Hole

end LeanDev.LLBC
