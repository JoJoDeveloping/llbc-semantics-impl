/-
  Symbolic Branch Instantiation Helpers and `ifSymbolic_preserves`
  (Section 4 & Appendix D of arXiv:2404.02680).
-/
import LeanDev.LLBCSharp.CallFraming.Projections

namespace LeanDev.LLBCSharp

/-! ## 4. Symbolic Branch Instantiation Helpers (`ifSymbolic` and `matchSymbolic`) -/

/-- If `v` contains no occurrences of `σ` (`v.containsSym σ = false`), then no subvalue looked up
    along any hole step path contains `σ`. -/
theorem State.containsSym_false_of_lookup_of_freshSym {Ω : State} {σ : SymId}
    (hfresh : Ω.FreshSym σ) {h : Hole} {v : Val}
    (hlook : Ω.lookup h = some v) :
    v.containsSym σ = Bool.false := by
  induction h generalizing v with
  | id id =>
    simp only [State.lookup] at hlook
    rcases Bool.eq_false_or_eq_true (v.containsSym σ) with htrue | hfalse
    · exfalso; exact hfresh (Or.inl ⟨id, v, hlook, htrue⟩)
    · exact hfalse
  | abs absId idx =>
    simp only [State.lookup] at hlook
    split at hlook <;> try contradiction
    rename_i A hA
    have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
    have hv_mem : v ∈ A.vals := List.mem_of_getElem? hlook
    rcases Bool.eq_false_or_eq_true (v.containsSym σ) with htrue | hfalse
    · exfalso
      apply hfresh (Or.inr ⟨A, hA_mem, ?_⟩)
      simp only [RegionAbs.containsSym, List.any_eq_true]
      exact ⟨v, hv_mem, htrue⟩
    · exact hfalse
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      cases hlook
      have hp := ih hpair
      simp only [Val.containsSym, Bool.or_eq_false_iff] at hp
      exact hp.1
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      cases hlook
      have hp := ih hpair
      simp only [Val.containsSym, Bool.or_eq_false_iff] at hp
      exact hp.2
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft
      cases hlook
      simpa [Val.containsSym] using ih hleft
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright
      cases hlook
      simpa [Val.containsSym] using ih hright
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor
      cases hlook
      simpa [Val.containsSym] using ih hbor
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan
      cases hlook
      simpa [Val.containsSym] using ih hloan

/-- Helper: map `f` commutes with `List.set` when `f` fixes all elements of `xs`. -/
theorem List.map_set_of_forall_eq {α : Type _} (f : α → α) (xs : List α)
    (hfix : ∀ x ∈ xs, f x = x) (idx : Nat) (u y : α) (hu : f u = y) :
    (xs.set idx u).map f = xs.set idx y := by
  induction xs generalizing idx with
  | nil => rfl
  | cons x xs ih =>
    cases idx with
    | zero =>
      simp only [List.set_cons_zero, List.map_cons, hu]
      congr 1
      rw [List.map_congr_left (fun z hz => hfix z (.tail x hz))]
      simp
    | succ i =>
      simp only [List.set_cons_succ, List.map_cons, hfix x (.head xs),
        ih (fun z hz => hfix z (.tail x hz)) i]

/-- General hole-update substitution recovery lemma:
    if `σ` is fresh in `Ω`, `Ω.update h u_sym = some Ω_r`, and `Val.substSym σ w u_sym = u_w`,
    then `Ω.update h u_w = some (Ω_r.substSym σ w)`. -/
theorem State.substSym_of_update_aux {Ω Ω_r : State} {h : Hole} {u_sym u_w w : Val} {σ : SymId}
    (hfresh : Ω.FreshSym σ)
    (hupd : Ω.update h u_sym = some Ω_r)
    (hsub : Val.substSym σ w u_sym = u_w) :
    Ω.update h u_w = some (Ω_r.substSym σ w) := by
  induction h generalizing u_sym u_w Ω_r with
  | id id =>
    simp only [State.update, Option.some.injEq] at hupd ⊢
    subst hupd
    apply State.ext
    · intro id'
      simp only [State.set_apply, State.substSym_apply]
      by_cases h : id' == id
      · simp [h, hsub]
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        cases hget : Ω id' with
        | none => rfl
        | some v' =>
          have hnot : v'.containsSym σ = Bool.false :=
            State.containsSym_false_of_lookup_of_freshSym hfresh (h := .id id') hget
          simp [Val.substSym_of_not_containsSym hnot w]
    · simp only [State.set_abs, State.substSym]
      symm
      apply List.map_substSym_eq_self
      intro A hA
      have hnot : A.containsSym σ = Bool.false := by
        rcases Bool.eq_false_or_eq_true (A.containsSym σ) with htrue | hfalse
        · exfalso; exact hfresh (Or.inr ⟨A, hA, htrue⟩)
        · exact hfalse
      exact RegionAbs.substSym_of_not_containsSym hnot w
  | abs absId idx =>
    simp only [State.update] at hupd ⊢
    split at hupd <;> try contradiction
    rename_i A hA
    split at hupd <;> try contradiction
    rename_i hlt
    simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd ⊢
    subst hupd
    have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
    have hnot_A : ∀ v' ∈ A.vals, Val.substSym σ w v' = v' := by
      intro v' hv'
      have hnot : v'.containsSym σ = Bool.false := by
        rcases Bool.eq_false_or_eq_true (v'.containsSym σ) with htrue | hfalse
        · exfalso
          apply hfresh (Or.inr ⟨A, hA_mem, ?_⟩)
          simp only [RegionAbs.containsSym, List.any_eq_true]
          exact ⟨v', hv', htrue⟩
        · exact hfalse
      exact Val.substSym_of_not_containsSym hnot w
    apply State.ext
    · intro id'
      simp only [State.updateAbsVals_apply, State.substSym_apply]
      cases hget : Ω id' with
      | none => rfl
      | some v' =>
        have hnot : v'.containsSym σ = Bool.false :=
          State.containsSym_false_of_lookup_of_freshSym hfresh (h := .id id') hget
        simp [Val.substSym_of_not_containsSym hnot w]
    · simp only [State.updateAbsVals, State.substSym, List.map_map]
      apply List.map_congr_left
      intro B hB
      simp only [Function.comp_apply]
      by_cases h : B.absId == absId
      · simp only [h, ↓reduceIte, RegionAbs.substSym]
        congr 1
        exact (List.map_set_of_forall_eq (Val.substSym σ w) A.vals hnot_A idx u_sym u_w hsub).symm
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        have hnot_abs : B.containsSym σ = Bool.false := by
          rcases Bool.eq_false_or_eq_true (B.containsSym σ) with htrue | hfalse
          · exfalso; exact hfresh (Or.inr ⟨B, hB, htrue⟩)
          · exact hfalse
        exact (RegionAbs.substSym_of_not_containsSym hnot_abs w).symm
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd ⊢
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hnot₁ : v₁.containsSym σ = Bool.false :=
        State.containsSym_false_of_lookup_of_freshSym hfresh (h := .step h₀ .snd)
          (by simp [State.lookup, hpair])
      exact ih hupd (by simp [Val.substSym, hsub, Val.substSym_of_not_containsSym hnot₁ w])
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hnot₀ : v₀.containsSym σ = Bool.false :=
        State.containsSym_false_of_lookup_of_freshSym hfresh (h := .step h₀ .fst)
          (by simp [State.lookup, hpair])
      exact ih hupd (by simp [Val.substSym, hsub, Val.substSym_of_not_containsSym hnot₀ w])
    · split at hupd <;> try contradiction
      rename_i v₀ τ₁ hleft
      exact ih hupd (by simp [Val.substSym, hsub])
    · split at hupd <;> try contradiction
      rename_i v₀ τ₀ hright
      exact ih hupd (by simp [Val.substSym, hsub])
    · split at hupd <;> try contradiction
      rename_i ℓ v₀ hbor
      exact ih hupd (by simp [Val.substSym, hsub])
    · split at hupd <;> try contradiction
      rename_i ℓ v₀ hloan
      exact ih hupd (by simp [Val.substSym, hsub])

/-- If `σ` is fresh in `Ω`, `Ω.update h (.sym σ τ) = some Ω_r`, and `w.sizeof = τ.sizeof`,
    then `Ω.update h w = some (Ω_r.substSym σ w)`. -/
theorem State.substSym_of_update_sym {Ω Ω_r : State} {h : Hole} {w : Val} {σ : SymId} {τ : Ty}
    (hfresh : Ω.FreshSym σ)
    (hupd : Ω.update h (.sym σ τ) = some Ω_r)
    (hsize : w.sizeof = τ.sizeof) :
    Ω.update h w = some (Ω_r.substSym σ w) := by
  apply State.substSym_of_update_aux hfresh hupd
  simp [Val.substSym, hsize]

/-- **Symbolic `if` Branch Instantiation Lemma (`ifSymbolic`)**:
    If `Ω_l` has boolean literal `.lit (.bool b)` at hole `h` and `Ω_r` is obtained by replacing
    `h` with `.sym σ .bool` (`σ` fresh in `Ω_l`), then `StateRel Ω_l (Ω_r.substSym σ (.lit (.bool b)))`. -/
theorem StateRel.of_substSym_bool {Ω_l Ω_r : State} {h : Hole} {b : Bool} {σ : SymId}
    (hfresh : Ω_l.FreshSym σ)
    (hlook : Ω_l.lookup h = some (.lit (.bool b)))
    (hupd : Ω_l.update h (.sym σ .bool) = some Ω_r)
    (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide) :
    StateRel Ω_l (Ω_r.substSym σ (.lit (.bool b))) :=
  StateRel.of_update_self hlook (State.substSym_of_update_sym hfresh hupd rfl) huniq

/-- **Symbolic `match` Left-Branch Instantiation Lemma (`matchSymbolic`, `Left` case)**:
    If `Ω_l` has `.left v₀ τ₁` at hole `h` (with `v₀` plain and `v₀.sizeof = τ₀.sizeof`),
    `Ω_r` is obtained by replacing `h` with `.sym σ (.sum τ₀ τ₁)` (`σ` fresh in `Ω_l`),
    and `σ₀` is fresh in `Ω_l`, then `StateRel Ω_l (Ω_r.substSym σ (.left (.sym σ₀ τ₀) τ₁))`. -/
theorem StateRel.of_substSym_left {Ω_l Ω_r : State} {h : Hole} {v₀ : Val}
    {σ σ₀ : SymId} {τ₀ τ₁ : Ty}
    (hfresh : Ω_l.FreshSym σ)
    (hfresh₀ : Ω_l.FreshSym σ₀)
    (hlook : Ω_l.lookup h = some (.left v₀ τ₁))
    (hplain₀ : v₀.isPlainVal = Bool.true)
    (hsize₀ : v₀.sizeof = τ₀.sizeof := by rfl)
    (hty₀ : v₀.ty = τ₀ := by first | rfl | assumption)
    (hupd : Ω_l.update h (.sym σ (.sum τ₀ τ₁)) = some Ω_r)
    (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide) :
    StateRel Ω_l (Ω_r.substSym σ (.left (.sym σ₀ τ₀) τ₁)) := by
  have hupd_sub : Ω_l.update (.step h .left) (.sym σ₀ τ₀) =
      some (Ω_r.substSym σ (.left (.sym σ₀ τ₀) τ₁)) := by
    simp only [State.update, hlook]
    exact State.substSym_of_update_sym hfresh hupd rfl
  have hlook_sub : Ω_l.lookup (.step h .left) = some v₀ := by
    simp [State.lookup, hlook]
  exact StateRel.toSymbolic hlook_sub hplain₀ hfresh₀ hupd_sub hsize₀ hty₀ huniq

/-- **Symbolic `match` Right-Branch Instantiation Lemma (`matchSymbolic`, `Right` case)**:
    If `Ω_l` has `.right v₁ τ₀` at hole `h` (with `v₁` plain and `v₁.sizeof = τ₁.sizeof`),
    `Ω_r` is obtained by replacing `h` with `.sym σ (.sum τ₀ τ₁)` (`σ` fresh in `Ω_l`),
    and `σ₁` is fresh in `Ω_l`, then `StateRel Ω_l (Ω_r.substSym σ (.right (.sym σ₁ τ₁) τ₀))`. -/
theorem StateRel.of_substSym_right {Ω_l Ω_r : State} {h : Hole} {v₁ : Val}
    {σ σ₁ : SymId} {τ₀ τ₁ : Ty}
    (hfresh : Ω_l.FreshSym σ)
    (hfresh₁ : Ω_l.FreshSym σ₁)
    (hlook : Ω_l.lookup h = some (.right v₁ τ₀))
    (hplain₁ : v₁.isPlainVal = Bool.true)
    (hsize₁ : v₁.sizeof = τ₁.sizeof := by rfl)
    (hty₁ : v₁.ty = τ₁ := by first | rfl | assumption)
    (hupd : Ω_l.update h (.sym σ (.sum τ₀ τ₁)) = some Ω_r)
    (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide) :
    StateRel Ω_l (Ω_r.substSym σ (.right (.sym σ₁ τ₁) τ₀)) := by
  have hupd_sub : Ω_l.update (.step h .right) (.sym σ₁ τ₁) =
      some (Ω_r.substSym σ (.right (.sym σ₁ τ₁) τ₀)) := by
    simp only [State.update, hlook]
    exact State.substSym_of_update_sym hfresh hupd rfl
  have hlook_sub : Ω_l.lookup (.step h .right) = some v₁ := by
    simp [State.lookup, hlook]
  exact StateRel.toSymbolic hlook_sub hplain₁ hfresh₁ hupd_sub hsize₁ hty₁ huniq

/-! ### 5A. Proof of `ifSymbolic_preserves` -/

def Val.unsharedSymCount (σ : SymId) : Val → Nat
  | .sym σ' _ => if σ == σ' then 1 else 0
  | .left v _ | .right v _ | .borrowMut _ v => v.unsharedSymCount σ
  | .pair v₀ v₁ => v₀.unsharedSymCount σ + v₁.unsharedSymCount σ
  | .loanShr _ _ | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .ignored _ => 0


theorem Val.unsharedSymCount_le_totalSymCount (σ : SymId) (v : Val) :
    v.unsharedSymCount σ ≤ v.countSym σ := by
  induction v <;> simp only [Val.unsharedSymCount, Val.countSym] <;> omega

theorem Val.containsSym_eq_false_iff_totalSymCount_eq_zero (σ : SymId) (v : Val) :
    v.containsSym σ = Bool.false ↔ v.countSym σ = 0 := by
  induction v with
  | sym σ' _ =>
    simp only [Val.containsSym, Val.countSym]
    by_cases h : σ == σ' <;> simp [h]
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.containsSym, Val.countSym]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [Val.containsSym, Val.countSym] using ih
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsSym, Bool.or_eq_false_iff, Val.countSym, ih₀, ih₁]
    omega

theorem Val.totalSymCount_eq_zero_of_isAnonClearable {v : Val}
    (hv : v.isAnonClearable = Bool.true) (σ : SymId) :
    v.countSym σ = 0 :=
  (Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ v).mp
    (Val.containsSym_false_of_isAnonClearable hv σ)

theorem Val.unsharedSymCount_substLoan (σ : SymId) (ℓ₁ ℓ₀ : Loan) (v : Val) :
    (v.substLoan ℓ₁ ℓ₀).unsharedSymCount σ = v.unsharedSymCount σ := by
  induction v <;> simp_all [Val.substLoan, Val.unsharedSymCount]

theorem Val.totalSymCount_substLoan (σ : SymId) (ℓ₁ ℓ₀ : Loan) (v : Val) :
    (v.substLoan ℓ₁ ℓ₀).countSym σ = v.countSym σ := by
  induction v <;> simp_all [Val.substLoan, Val.countSym]

def State.varUnsharedSymCount (Ω : State) (x : Var) (σ : SymId) : Nat :=
  match Ω (.var x) with
  | some v => v.unsharedSymCount σ
  | none => 0

def State.idTotalSymCount (Ω : State) (id : Ident) (σ : SymId) : Nat :=
  match Ω id with
  | some v => v.countSym σ
  | none => 0

theorem State.freshSym_iff_counts_zero (Ω : State) (σ : SymId) :
    Ω.FreshSym σ ↔
      (∀ id : Ident, Ω.idTotalSymCount id σ = 0) ∧
      (∀ A ∈ Ω.abs, A.containsSym σ = Bool.false) := by
  constructor
  · intro hfresh
    refine ⟨fun id => ?_, fun A hA => ?_⟩
    · simp only [State.idTotalSymCount]
      cases hget : Ω id with
      | none => rfl
      | some v =>
        exact (Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ v).mp
          (State.containsSym_false_of_lookup_of_freshSym hfresh (h := .id id) hget)
    · rcases Bool.eq_false_or_eq_true (A.containsSym σ) with htrue | hfalse
      · exfalso; exact hfresh (Or.inr ⟨A, hA, htrue⟩)
      · exact hfalse
  · rintro ⟨hid, habs⟩ (⟨id, v, hget, hcon⟩ | ⟨A, hA, hcon⟩)
    · have hz := hid id
      simp only [State.idTotalSymCount, hget] at hz
      have hfalse := (Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ v).mpr hz
      rw [hfalse] at hcon; contradiction
    · rw [habs A hA] at hcon; contradiction

theorem State.lookup_id_totalSymCount_le {Ω : State} {h : Hole} {id₀ : Ident} {u : Val}
    (hroot : h.root = .id id₀) (hlook : Ω.lookup h = some u) (σ : SymId) :
    u.countSym σ ≤ Ω.idTotalSymCount id₀ σ := by
  induction h generalizing u with
  | id id =>
    injection hroot with hEq; subst hEq
    simp [State.lookup] at hlook
    simp [State.idTotalSymCount, hlook]
  | abs _ _ => cases hroot
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have h := ih hroot hpair; simp only [Val.countSym] at h; omega
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have h := ih hroot hpair; simp only [Val.countSym] at h; omega
    · split at hlook <;> try contradiction
      rename_i v₀ _ hleft; cases hlook
      simpa [Val.countSym] using ih hroot hleft
    · split at hlook <;> try contradiction
      rename_i v₀ _ hright; cases hlook
      simpa [Val.countSym] using ih hroot hright
    · split at hlook <;> try contradiction
      rename_i _ v₀ hbor; cases hlook
      simpa [Val.countSym] using ih hroot hbor
    · split at hlook <;> try contradiction
      rename_i _ v₀ hloan; cases hlook
      simpa [Val.countSym] using ih hroot hloan

theorem State.lookup_var_unshared_add_total_le {Ω : State} {h : Hole} {x₀ : Var} {u : Val}
    (hroot : h.root = .id (.var x₀)) (hlook : Ω.lookup h = some u) (σ : SymId) :
    Ω.varUnsharedSymCount x₀ σ + u.countSym σ ≤
      Ω.idTotalSymCount (.var x₀) σ + u.unsharedSymCount σ := by
  induction h generalizing u with
  | id id =>
    injection hroot with hEq; subst hEq
    simp only [State.lookup] at hlook
    simp only [State.varUnsharedSymCount, State.idTotalSymCount, hlook]
    omega
  | abs _ _ => cases hroot
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have h := ih hroot hpair
      have hle := Val.unsharedSymCount_le_totalSymCount σ v₁
      simp only [Val.countSym, Val.unsharedSymCount] at h
      omega
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have h := ih hroot hpair
      have hle := Val.unsharedSymCount_le_totalSymCount σ v₀
      simp only [Val.countSym, Val.unsharedSymCount] at h
      omega
    · split at hlook <;> try contradiction
      rename_i v₀ _ hleft; cases hlook
      simpa [Val.countSym, Val.unsharedSymCount] using ih hroot hleft
    · split at hlook <;> try contradiction
      rename_i v₀ _ hright; cases hlook
      simpa [Val.countSym, Val.unsharedSymCount] using ih hroot hright
    · split at hlook <;> try contradiction
      rename_i _ v₀ hbor; cases hlook
      simpa [Val.countSym, Val.unsharedSymCount] using ih hroot hbor
    · split at hlook <;> try contradiction
      rename_i _ v₀ hloan; cases hlook
      have h := ih hroot hloan
      simp only [Val.countSym, Val.unsharedSymCount] at h
      omega

theorem State.lookup_var_unshared_le_of_not_insideShared {Ω : State} {h : Hole} {x₀ : Var} {u : Val}
    (hroot : h.root = .id (.var x₀))
    (hnotShr : h.insideSharedValue = Bool.false)
    (hlook : Ω.lookup h = some u) (σ : SymId) :
    u.unsharedSymCount σ ≤ Ω.varUnsharedSymCount x₀ σ := by
  induction h generalizing u with
  | id id =>
    injection hroot with hEq; subst hEq
    simp only [State.lookup] at hlook
    simp [State.varUnsharedSymCount, hlook]
  | abs _ _ => cases hroot
  | step h₀ δ ih =>
    simp only [Hole.insideSharedValue, Bool.or_eq_false_iff] at hnotShr
    cases δ <;> simp only [State.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have h := ih hroot hnotShr.2 hpair
      simp only [Val.unsharedSymCount] at h; omega
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have h := ih hroot hnotShr.2 hpair
      simp only [Val.unsharedSymCount] at h; omega
    · split at hlook <;> try contradiction
      rename_i v₀ _ hleft; cases hlook
      simpa [Val.unsharedSymCount] using ih hroot hnotShr.2 hleft
    · split at hlook <;> try contradiction
      rename_i v₀ _ hright; cases hlook
      simpa [Val.unsharedSymCount] using ih hroot hnotShr.2 hright
    · split at hlook <;> try contradiction
      rename_i _ v₀ hbor; cases hlook
      simpa [Val.unsharedSymCount] using ih hroot hnotShr.2 hbor
    · simp [ValStep.isShared] at hnotShr

theorem State.update_id_symCounts {Ω Ω' : State} {h : Hole} {id₀ : Ident} {u w : Val}
    (hroot : h.root = .id id₀)
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω') (σ : SymId) :
    Ω'.abs = Ω.abs ∧
    (∀ id : Ident, id ≠ id₀ → Ω' id = Ω id) ∧
    Ω'.idTotalSymCount id₀ σ + u.countSym σ = Ω.idTotalSymCount id₀ σ + w.countSym σ ∧
    (∀ x₀ : Var, id₀ = .var x₀ →
      (h.insideSharedValue = Bool.false →
        Ω'.varUnsharedSymCount x₀ σ + u.unsharedSymCount σ =
          Ω.varUnsharedSymCount x₀ σ + w.unsharedSymCount σ) ∧
      (h.insideSharedValue = Bool.true →
        Ω'.varUnsharedSymCount x₀ σ = Ω.varUnsharedSymCount x₀ σ)) := by
  induction h generalizing u w Ω' with
  | id id =>
    injection hroot with hEq; subst hEq
    simp only [State.lookup] at hlook
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    refine ⟨rfl, fun id hne => State.set_ne Ω w hne, ?_, ?_⟩
    · simp [State.idTotalSymCount, hlook, Nat.add_comm]
    · intro x₀ hEq; subst hEq
      simp [Hole.insideSharedValue, State.varUnsharedSymCount, hlook, Nat.add_comm]
  | abs _ _ => cases hroot
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;> simp only [State.update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      rw [hpair] at hupd
      obtain ⟨habs, hne, htot, hunsh⟩ := ih hroot hpair hupd
      refine ⟨habs, hne, ?_, fun x₀ hx₀ => ?_⟩
      · simp only [Val.countSym] at htot; omega
      · obtain ⟨hf, ht⟩ := hunsh x₀ hx₀
        simp only [Hole.insideSharedValue, ValStep.isShared, Bool.false_or]
        refine ⟨fun hns => ?_, ht⟩
        have hf' := hf hns
        simp only [Val.unsharedSymCount] at hf'; omega
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      rw [hpair] at hupd
      obtain ⟨habs, hne, htot, hunsh⟩ := ih hroot hpair hupd
      refine ⟨habs, hne, ?_, fun x₀ hx₀ => ?_⟩
      · simp only [Val.countSym] at htot; omega
      · obtain ⟨hf, ht⟩ := hunsh x₀ hx₀
        simp only [Hole.insideSharedValue, ValStep.isShared, Bool.false_or]
        refine ⟨fun hns => ?_, ht⟩
        have hf' := hf hns
        simp only [Val.unsharedSymCount] at hf'; omega
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; cases hlook
      rw [hleft] at hupd
      obtain ⟨habs, hne, htot, hunsh⟩ := ih hroot hleft hupd
      refine ⟨habs, hne, by simpa [Val.countSym] using htot, fun x₀ hx₀ => ?_⟩
      obtain ⟨hf, ht⟩ := hunsh x₀ hx₀
      simp only [Hole.insideSharedValue, ValStep.isShared, Bool.false_or]
      refine ⟨fun hns => ?_, ht⟩
      have hf' := hf hns
      simp only [Val.unsharedSymCount] at hf'; omega
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; cases hlook
      rw [hright] at hupd
      obtain ⟨habs, hne, htot, hunsh⟩ := ih hroot hright hupd
      refine ⟨habs, hne, by simpa [Val.countSym] using htot, fun x₀ hx₀ => ?_⟩
      obtain ⟨hf, ht⟩ := hunsh x₀ hx₀
      simp only [Hole.insideSharedValue, ValStep.isShared, Bool.false_or]
      refine ⟨fun hns => ?_, ht⟩
      have hf' := hf hns
      simp only [Val.unsharedSymCount] at hf'; omega
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor; cases hlook
      rw [hbor] at hupd
      obtain ⟨habs, hne, htot, hunsh⟩ := ih hroot hbor hupd
      refine ⟨habs, hne, by simpa [Val.countSym] using htot, fun x₀ hx₀ => ?_⟩
      obtain ⟨hf, ht⟩ := hunsh x₀ hx₀
      simp only [Hole.insideSharedValue, ValStep.isShared, Bool.false_or]
      refine ⟨fun hns => ?_, ht⟩
      have hf' := hf hns
      simp only [Val.unsharedSymCount] at hf'; omega
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan; cases hlook
      rw [hloan] at hupd
      obtain ⟨habs, hne, htot, hunsh⟩ := ih hroot hloan hupd
      refine ⟨habs, hne, by simpa [Val.countSym] using htot, fun x₀ hx₀ => ?_⟩
      obtain ⟨hf, ht⟩ := hunsh x₀ hx₀
      simp only [Hole.insideSharedValue, ValStep.isShared, Bool.true_or, Bool.true_eq_false]
      refine ⟨fun h => False.elim (absurd h (by decide)), fun _ => ?_⟩
      cases hns : h₀.insideSharedValue
      · have hf' := hf hns
        simpa [Val.unsharedSymCount] using hf'
      · exact ht hns

theorem State.lookup_abs_containsSym_false {Ω : State} {h : Hole} {absId₀ : AbsId} {idx₀ : Nat}
    {u : Val} {σ : SymId}
    (hroot : h.root = .abs absId₀ idx₀)
    (habs : ∀ A ∈ Ω.abs, A.containsSym σ = Bool.false)
    (hlook : Ω.lookup h = some u) :
    u.containsSym σ = Bool.false := by
  induction h generalizing u with
  | id _ => cases hroot
  | abs absId idx =>
    simp only [State.lookup] at hlook
    split at hlook <;> try contradiction
    rename_i A hA
    have hno := habs A (List.mem_of_find?_eq_some hA)
    simp only [RegionAbs.containsSym, List.any_eq_false, Bool.not_eq_true] at hno
    exact hno u (List.mem_of_getElem? hlook)
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hp; cases hlook
      have hp' := ih hroot hp; simp only [Val.containsSym, Bool.or_eq_false_iff] at hp'; exact hp'.1
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hp; cases hlook
      have hp' := ih hroot hp; simp only [Val.containsSym, Bool.or_eq_false_iff] at hp'; exact hp'.2
    · split at hlook <;> try contradiction
      rename_i v₀ _ hl; cases hlook; simpa [Val.containsSym] using ih hroot hl
    · split at hlook <;> try contradiction
      rename_i v₀ _ hr; cases hlook; simpa [Val.containsSym] using ih hroot hr
    · split at hlook <;> try contradiction
      rename_i _ v₀ hb; cases hlook; simpa [Val.containsSym] using ih hroot hb
    · split at hlook <;> try contradiction
      rename_i _ v₀ hl; cases hlook; simpa [Val.containsSym] using ih hroot hl

theorem State.update_abs_env_and_sym {Ω Ω' : State} {h : Hole} {absId₀ : AbsId} {idx₀ : Nat} {w : Val}
    (hroot : h.root = .abs absId₀ idx₀)
    (hupd : Ω.update h w = some Ω') :
    (∀ id : Ident, Ω' id = Ω id) ∧
    (∀ σ : SymId, (∀ A ∈ Ω.abs, A.containsSym σ = Bool.false) →
      w.containsSym σ = Bool.false →
      ∀ A' ∈ Ω'.abs, A'.containsSym σ = Bool.false) := by
  induction h generalizing w Ω' with
  | id _ => cases hroot
  | abs absId idx =>
    injection hroot with ha hi; subst ha hi
    simp only [State.update] at hupd
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      simp only [Option.some.injEq] at hupd; subst hupd
      refine ⟨fun _ => rfl, fun σ habs hw B' hB' => ?_⟩
      simp only [State.updateAbsVals, List.mem_map] at hB'
      obtain ⟨B, hB, rfl⟩ := hB'
      by_cases hEq : B.absId == absId
      · simp only [hEq, ↓reduceIte, RegionAbs.containsSym, List.any_eq_false, Bool.not_eq_true]
        intro u hu
        rcases List.mem_or_eq_of_mem_set hu with huA | rfl
        · have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hfind
          have hA_no := habs A hA_mem
          simp only [RegionAbs.containsSym, List.any_eq_false, Bool.not_eq_true] at hA_no
          exact hA_no u huA
        · exact hw
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
        exact habs B hB
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      obtain ⟨henv, habs'⟩ := ih hroot hupd
      refine ⟨henv, fun σ habs hw => habs' σ habs ?_⟩
      have hp := State.lookup_abs_containsSym_false (h := h₀) hroot habs hpair
      simp only [Val.containsSym, Bool.or_eq_false_iff] at hp
      simp [Val.containsSym, hw, hp.2]
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      obtain ⟨henv, habs'⟩ := ih hroot hupd
      refine ⟨henv, fun σ habs hw => habs' σ habs ?_⟩
      have hp := State.lookup_abs_containsSym_false (h := h₀) hroot habs hpair
      simp only [Val.containsSym, Bool.or_eq_false_iff] at hp
      simp [Val.containsSym, hp.1, hw]
    · split at hupd <;> try contradiction
      obtain ⟨henv, habs'⟩ := ih hroot hupd
      exact ⟨henv, fun σ habs hw => habs' σ habs (by simpa [Val.containsSym] using hw)⟩
    · split at hupd <;> try contradiction
      obtain ⟨henv, habs'⟩ := ih hroot hupd
      exact ⟨henv, fun σ habs hw => habs' σ habs (by simpa [Val.containsSym] using hw)⟩
    · split at hupd <;> try contradiction
      obtain ⟨henv, habs'⟩ := ih hroot hupd
      exact ⟨henv, fun σ habs hw => habs' σ habs (by simpa [Val.containsSym] using hw)⟩
    · split at hupd <;> try contradiction
      obtain ⟨henv, habs'⟩ := ih hroot hupd
      exact ⟨henv, fun σ habs hw => habs' σ habs (by simpa [Val.containsSym] using hw)⟩

theorem ToAbs.containsSym_false_of_val {v : Val} {As : List RegionAbs}
    (hto : ToAbs v As) {σ : SymId} (hv : v.containsSym σ = Bool.false) :
    ∀ A ∈ As, A.containsSym σ = Bool.false := by
  induction hto with
  | empty _ => intro _ h; nomatch h
  | plain _ _ _ =>
    intro A hA; simp at hA; subst hA
    simp [RegionAbs.containsSym, hv]
  | sumLeft _ ih | sumRight _ ih =>
    exact ih (by simpa [Val.containsSym] using hv)
  | pair _ _ _ ihl ihr =>
    simp only [Val.containsSym, Bool.or_eq_false_iff] at hv
    intro A hA
    rcases List.mem_append.mp hA with hl | hr
    · exact ihl hv.1 A hl
    · exact ihr hv.2 A hr
  | sharedBorrow _ _ _ | mutLoan _ _ _ _ =>
    intro A hA; simp at hA; subst hA
    simp [RegionAbs.containsSym, Val.containsSym]
  | sharedLoan _ _ _ _ =>
    intro A hA; simp at hA; subst hA
    simpa [RegionAbs.containsSym, Val.containsSym] using hv
  | mutBorrow _ _ _ _ _ _ _ ih =>
    simp only [Val.containsSym] at hv
    intro A hA; simp at hA; subst hA
    simp only [RegionAbs.containsSym, List.any_cons, Val.containsSym, Bool.false_or, List.any_eq_false, Bool.not_eq_true]
    intro w hw
    rw [List.mem_flatMap] at hw
    obtain ⟨B, hB, hwB⟩ := hw
    have hB_no := ih hv B hB
    simp only [RegionAbs.containsSym, List.any_eq_false, Bool.not_eq_true] at hB_no
    exact hB_no w hwB

theorem MergeAbs.containsSym_false {A₀ A₁ A : RegionAbs}
    (hmerge : MergeAbs A₀ A₁ A) {σ : SymId}
    (h₀ : A₀.containsSym σ = Bool.false)
    (h₁ : A₁.containsSym σ = Bool.false) :
    A.containsSym σ = Bool.false := by
  induction hmerge with
  | union _ _ _ =>
    simp only [RegionAbs.containsSym, List.any_append, Bool.or_eq_false_iff]
    exact ⟨h₀, h₁⟩
  | mutCancel hvals₀ hvals₁ _ ih =>
    apply ih
    · simp only [RegionAbs.containsSym, List.any_eq_false, Bool.not_eq_true] at h₀ ⊢
      intro u hu
      apply h₀ u; rw [hvals₀]
      rcases List.mem_append.mp hu with hp | hs
      · exact List.mem_append_left _ (List.mem_append_left _ hp)
      · exact List.mem_append_right _ hs
    · simp only [RegionAbs.containsSym, List.any_eq_false, Bool.not_eq_true] at h₁ ⊢
      intro u hu
      apply h₁ u; rw [hvals₁]
      rcases List.mem_append.mp hu with hp | hs
      · exact List.mem_append_left _ (List.mem_append_left _ hp)
      · exact List.mem_append_right _ hs
  | sharedCancel _ hvals₁ _ ih =>
    apply ih h₀
    simp only [RegionAbs.containsSym, List.any_eq_false, Bool.not_eq_true] at h₁ ⊢
    intro u hu
    apply h₁ u; rw [hvals₁]
    rcases List.mem_append.mp hu with hp | hs
    · exact List.mem_append_left _ (List.mem_append_left _ hp)
    · exact List.mem_append_right _ hs

def UnsharedSymUnique (Ω : State) : Prop :=
  ∀ (x : Var) (σ : SymId),
    1 ≤ Ω.varUnsharedSymCount x σ →
      Ω.idTotalSymCount (.var x) σ = 1 ∧
      (∀ id : Ident, id ≠ .var x → Ω.idTotalSymCount id σ = 0) ∧
      (∀ A ∈ Ω.abs, A.containsSym σ = Bool.false)

theorem UnsharedSymUnique.of_isConcrete {Ω : State} (hΩ : Ω.isConcrete) :
    UnsharedSymUnique Ω := by
  intro x σ hpos
  cases hget : Ω (.var x) with
  | none => simp [State.varUnsharedSymCount, hget] at hpos
  | some v =>
    simp only [State.varUnsharedSymCount, hget] at hpos
    have hconc := hΩ.2 (.var x) v hget
    have hz : v.countSym σ = 0 :=
      (Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ v).mp
        (Val.containsSym_eq_false_of_isConcrete hconc σ)
    have hle := Val.unsharedSymCount_le_totalSymCount σ v
    omega

theorem UnsharedSymUnique.of_env_eq_and_abs_sub {Ω₁ Ω₂ : State}
    (hu : UnsharedSymUnique Ω₁)
    (henv : ∀ id : Ident, Ω₂ id = Ω₁ id)
    (habs : ∀ σ : SymId, (∀ A ∈ Ω₁.abs, A.containsSym σ = Bool.false) →
      ∀ A' ∈ Ω₂.abs, A'.containsSym σ = Bool.false) :
    UnsharedSymUnique Ω₂ := by
  intro x σ hpos
  have hunsh_eq : Ω₂.varUnsharedSymCount x σ = Ω₁.varUnsharedSymCount x σ := by
    simp [State.varUnsharedSymCount, henv (.var x)]
  rw [hunsh_eq] at hpos
  obtain ⟨htot, hother, habs₁⟩ := hu x σ hpos
  refine ⟨?_, fun id hne => ?_, habs σ habs₁⟩
  · simpa [State.idTotalSymCount, henv (.var x)] using htot
  · simpa [State.idTotalSymCount, henv id] using hother id hne

theorem UnsharedSymUnique.of_single_update_same_counts {Ω₁ Ω₂ : State} {h : Hole} {u w : Val}
    (hu : UnsharedSymUnique Ω₁)
    (hlook : Ω₁.lookup h = some u)
    (hupd : Ω₁.update h w = some Ω₂)
    (htot_eq : ∀ σ, w.countSym σ = u.countSym σ)
    (hunsh_le : ∀ σ, w.unsharedSymCount σ ≤ u.unsharedSymCount σ)
    (habs_con : ∀ σ, u.containsSym σ = Bool.false → w.containsSym σ = Bool.false) :
    UnsharedSymUnique Ω₂ := by
  rcases hroot_cases : h.root with id₀ | ⟨absId₀, idx₀⟩
  · intro x σ hpos
    obtain ⟨habs_eq, hne_id, htot_id, hunsh_var⟩ := State.update_id_symCounts hroot_cases hlook hupd σ
    have hpos₁ : 1 ≤ Ω₁.varUnsharedSymCount x σ := by
      by_cases hx : id₀ = .var x
      · obtain ⟨hf, ht⟩ := hunsh_var x hx
        cases hns : h.insideSharedValue
        · have hf' := hf hns; have hle := hunsh_le σ; omega
        · have ht' := ht hns; omega
      · have heq := hne_id (.var x) (Ne.symm hx)
        simpa [State.varUnsharedSymCount, heq] using hpos
    obtain ⟨htot₁, hother₁, habs₁⟩ := hu x σ hpos₁
    refine ⟨?_, fun id hne => ?_, by rwa [habs_eq]⟩
    · by_cases hx : id₀ = .var x
      · subst hx; have heq := htot_eq σ; omega
      · simpa [State.idTotalSymCount, hne_id (.var x) (Ne.symm hx)] using htot₁
    · by_cases hid : id = id₀
      · rw [hid] at hne ⊢
        have hz := hother₁ id₀ hne
        have heq := htot_eq σ
        omega
      · simpa [State.idTotalSymCount, hne_id id hid] using hother₁ id hne
  · obtain ⟨henv, habs_upd⟩ := State.update_abs_env_and_sym hroot_cases hupd
    apply UnsharedSymUnique.of_env_eq_and_abs_sub hu henv
    intro σ habs₁
    have hfresh_fake : u.containsSym σ = Bool.false :=
      State.lookup_abs_containsSym_false hroot_cases habs₁ hlook
    exact habs_upd σ habs₁ (habs_con σ hfresh_fake)

theorem RewriteBorrowShr.preserves_unsharedSymUnique {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) (hu : UnsharedSymUnique Ω₁) :
    UnsharedSymUnique Ω₂ := by
  induction hrew with
  | refl => exact hu
  | step _ hlook hupd _ ih =>
    exact UnsharedSymUnique.of_single_update_same_counts ih hlook hupd
      (fun _ => rfl) (fun _ => Nat.le_refl _) (fun _ _ => rfl)

theorem RewriteBorrowShrRes.preserves_unsharedSymUnique {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) (hu : UnsharedSymUnique Ω₁) :
    UnsharedSymUnique Ω₂ := by
  induction hrew with
  | refl => exact hu
  | stepShr _ hlook hupd _ ih =>
    exact UnsharedSymUnique.of_single_update_same_counts ih hlook hupd
      (fun _ => rfl) (fun _ => Nat.le_refl _) (fun _ _ => rfl)
  | stepRes _ hlook hupd _ ih =>
    exact UnsharedSymUnique.of_single_update_same_counts ih hlook hupd
      (fun _ => rfl) (fun _ => Nat.le_refl _) (fun _ _ => rfl)

theorem RewriteBorrowShr.symCounts_eq {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) (σ : SymId) :
    (∀ x : Var, Ω₂.varUnsharedSymCount x σ = Ω₁.varUnsharedSymCount x σ) ∧
    (∀ id : Ident, Ω₂.idTotalSymCount id σ = Ω₁.idTotalSymCount id σ) ∧
    ((∀ A ∈ Ω₁.abs, A.containsSym σ = Bool.false) → ∀ A' ∈ Ω₂.abs, A'.containsSym σ = Bool.false) := by
  induction hrew with
  | refl => exact ⟨fun _ => rfl, fun _ => rfl, fun h => h⟩
  | @step Ω_m Ω_n hr_h _ _ hr_look hr_upd _ ih =>
    obtain ⟨ih_u, ih_t, ih_a⟩ := ih
    rcases hrr : hr_h.root with id₀ | ⟨_, _⟩
    · obtain ⟨habs_eq, hne_id, htot_id, hunsh_v⟩ := State.update_id_symCounts hrr hr_look hr_upd σ
      refine ⟨fun x => ?_, fun id => ?_, fun h => ?_⟩
      · rw [← ih_u x]
        by_cases hx : id₀ = .var x
        · obtain ⟨hf, ht⟩ := hunsh_v x hx
          cases hns : hr_h.insideSharedValue
          · have hf' := hf hns; simp only [Val.unsharedSymCount] at hf'; omega
          · exact ht hns
        · simp [State.varUnsharedSymCount, hne_id (.var x) (Ne.symm hx)]
      · rw [← ih_t id]
        by_cases hid : id = id₀
        · subst hid; simp only [Val.countSym] at htot_id; omega
        · simp [State.idTotalSymCount, hne_id id hid]
      · rw [habs_eq]; exact ih_a h
    · obtain ⟨henv, habs_upd⟩ := State.update_abs_env_and_sym hrr hr_upd
      refine ⟨fun x => ?_, fun id => ?_, fun h => habs_upd σ (ih_a h) rfl⟩
      · rw [← ih_u x]; simp [State.varUnsharedSymCount, henv (.var x)]
      · rw [← ih_t id]; simp [State.idTotalSymCount, henv id]

theorem RewriteBorrowShrRes.symCounts_eq {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) (σ : SymId) :
    (∀ x : Var, Ω₂.varUnsharedSymCount x σ = Ω₁.varUnsharedSymCount x σ) ∧
    (∀ id : Ident, Ω₂.idTotalSymCount id σ = Ω₁.idTotalSymCount id σ) ∧
    ((∀ A ∈ Ω₁.abs, A.containsSym σ = Bool.false) → ∀ A' ∈ Ω₂.abs, A'.containsSym σ = Bool.false) := by
  induction hrew with
  | refl => exact ⟨fun _ => rfl, fun _ => rfl, fun h => h⟩
  | @stepShr Ω_m Ω_n hr_h _ _ hr_look hr_upd _ ih | @stepRes Ω_m Ω_n hr_h _ _ hr_look hr_upd _ ih =>
    obtain ⟨ih_u, ih_t, ih_a⟩ := ih
    rcases hrr : hr_h.root with id₀ | ⟨_, _⟩
    · obtain ⟨habs_eq, hne_id, htot_id, hunsh_v⟩ := State.update_id_symCounts hrr hr_look hr_upd σ
      refine ⟨fun x => ?_, fun id => ?_, fun h => ?_⟩
      · rw [← ih_u x]
        by_cases hx : id₀ = .var x
        · obtain ⟨hf, ht⟩ := hunsh_v x hx
          cases hns : hr_h.insideSharedValue
          · have hf' := hf hns; simp only [Val.unsharedSymCount] at hf'; omega
          · exact ht hns
        · simp [State.varUnsharedSymCount, hne_id (.var x) (Ne.symm hx)]
      · rw [← ih_t id]
        by_cases hid : id = id₀
        · subst hid; simp only [Val.countSym] at htot_id; omega
        · simp [State.idTotalSymCount, hne_id id hid]
      · rw [habs_eq]; exact ih_a h
    · obtain ⟨henv, habs_upd⟩ := State.update_abs_env_and_sym hrr hr_upd
      refine ⟨fun x => ?_, fun id => ?_, fun h => habs_upd σ (ih_a h) rfl⟩
      · rw [← ih_u x]; simp [State.varUnsharedSymCount, henv (.var x)]
      · rw [← ih_t id]; simp [State.idTotalSymCount, henv id]

theorem RewriteBorrowShrList.symCounts_eq {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) (σ : SymId) :
    (∀ x : Var, Ω₂.varUnsharedSymCount x σ = Ω₁.varUnsharedSymCount x σ) ∧
    (∀ id : Ident, Ω₂.idTotalSymCount id σ = Ω₁.idTotalSymCount id σ) ∧
    ((∀ A ∈ Ω₁.abs, A.containsSym σ = Bool.false) → ∀ A' ∈ Ω₂.abs, A'.containsSym σ = Bool.false) := by
  induction hrew with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl, fun h => h⟩
  | cons hhead _ ih =>
    obtain ⟨h₁_u, h₁_t, h₁_a⟩ := hhead.symCounts_eq σ
    obtain ⟨ih_u, ih_t, ih_a⟩ := ih
    exact ⟨fun x => (ih_u x).trans (h₁_u x),
      fun id => (ih_t id).trans (h₁_t id),
      fun h => ih_a (h₁_a h)⟩

theorem SharedReborrowVal.containsSym_false_of_not_freshSym
    {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω v v_k v_f splits)
    {σ : SymId} (hv : v.containsSym σ = Bool.false) (hnf : ¬ Ω.FreshSym σ) :
    v_k.containsSym σ = Bool.false ∧ v_f.containsSym σ = Bool.false := by
  induction h with
  | lit _ | borrowShr _ _ => exact ⟨rfl, rfl⟩
  | @sym _ σ' _ _ hfs _ _ =>
    have hne : σ ≠ σ' := fun hEq => hnf (hEq ▸ hfs)
    exact ⟨hv, by simp [Val.containsSym, beq_false_of_ne hne]⟩
  | left _ _ ih | right _ _ ih =>
    obtain ⟨hk, hf⟩ := ih (by simpa [Val.containsSym] using hv)
    exact ⟨by simpa [Val.containsSym] using hk, by simpa [Val.containsSym] using hf⟩
  | pair _ _ _ ih₁ ih₂ =>
    simp only [Val.containsSym, Bool.or_eq_false_iff] at hv
    obtain ⟨hk₁, hf₁⟩ := ih₁ hv.1
    obtain ⟨hk₂, hf₂⟩ := ih₂ hv.2
    exact ⟨by simp [Val.containsSym, hk₁, hk₂], by simp [Val.containsSym, hf₁, hf₂]⟩
  | loanShr_keep _ ih =>
    obtain ⟨hk, hf⟩ := ih (by simpa [Val.containsSym] using hv)
    exact ⟨by simpa [Val.containsSym] using hk, hf⟩
  | loanShr_fresh _ ih =>
    obtain ⟨hk, hf⟩ := ih (by simpa [Val.containsSym] using hv)
    exact ⟨hk, by simpa [Val.containsSym] using hf⟩
  | loanShr_split_keep _ ih =>
    obtain ⟨hk, hf⟩ := ih (by simpa [Val.containsSym] using hv)
    exact ⟨by simpa [Val.containsSym] using hk, by simpa [Val.containsSym] using hf⟩
  | loanShr_split_fresh _ ih =>
    obtain ⟨hk, hf⟩ := ih (by simpa [Val.containsSym] using hv)
    exact ⟨by simpa [Val.containsSym] using hk, by simpa [Val.containsSym] using hf⟩

theorem State.symCounts_of_update_loanShr {Ω_a Ω₁ : State} {h_loan : Hole}
    {ℓ₀ ℓ' : Loan} {v w : Val}
    (hlook : Ω_a.lookup h_loan = some (.loanShr ℓ₀ v))
    (hupd : Ω_a.update h_loan (.loanShr ℓ' w) = some Ω₁) (σ : SymId) :
    (∀ x : Var, Ω₁.varUnsharedSymCount x σ = Ω_a.varUnsharedSymCount x σ) ∧
    (v.containsSym σ = Bool.false → w.containsSym σ = Bool.false →
      (∀ id : Ident, Ω₁.idTotalSymCount id σ = Ω_a.idTotalSymCount id σ) ∧
      ((∀ A ∈ Ω_a.abs, A.containsSym σ = Bool.false) → ∀ A' ∈ Ω₁.abs, A'.containsSym σ = Bool.false)) := by
  rcases hrl : h_loan.root with id₀ | ⟨_, _⟩
  · obtain ⟨habs_eq, hne_id, htot_id, hunsh_v⟩ := State.update_id_symCounts hrl hlook hupd σ
    refine ⟨fun x => ?_, fun hv_no hw_no => ⟨fun id => ?_, fun h => by rwa [habs_eq]⟩⟩
    · by_cases hx : id₀ = .var x
      · obtain ⟨hf, ht⟩ := hunsh_v x hx
        cases hns : h_loan.insideSharedValue
        · have hf' := hf hns; simp only [Val.unsharedSymCount] at hf'; omega
        · exact ht hns
      · simp [State.varUnsharedSymCount, hne_id (.var x) (Ne.symm hx)]
    · by_cases hid : id = id₀
      · subst hid
        have hvz := (Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ v).mp hv_no
        have hwz := (Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ w).mp hw_no
        simp only [Val.countSym, hvz, hwz] at htot_id
        omega
      · simp [State.idTotalSymCount, hne_id id hid]
  · obtain ⟨henv, habs_upd⟩ := State.update_abs_env_and_sym hrl hupd
    refine ⟨fun x => by simp [State.varUnsharedSymCount, henv (.var x)],
            fun _ hw_no => ⟨fun id => by simp [State.idTotalSymCount, henv id],
              fun h => habs_upd σ h (by simpa [Val.containsSym] using hw_no)⟩⟩

theorem State.lookup_loanShr_containsSym_false_of_unsharedSymUnique
    {Ω : State} (hu : UnsharedSymUnique Ω)
    {x : Var} {σ : SymId} (hpos : 1 ≤ Ω.varUnsharedSymCount x σ)
    {h_loan : Hole} {ℓ₀ : Loan} {v : Val}
    (hloan : Ω.lookup h_loan = some (.loanShr ℓ₀ v)) :
    v.containsSym σ = Bool.false := by
  obtain ⟨htot_x, hother, habs⟩ := hu x σ hpos
  rw [Val.containsSym_eq_false_iff_totalSymCount_eq_zero]
  rcases hroot : h_loan.root with id₀ | ⟨absId₀, idx₀⟩
  · by_cases hx : id₀ = .var x
    · subst hx
      have hle := State.lookup_var_unshared_add_total_le hroot hloan σ
      simp only [Val.countSym, Val.unsharedSymCount] at hle
      omega
    · have hle := State.lookup_id_totalSymCount_le hroot hloan σ
      have hz := hother id₀ hx
      simp only [Val.countSym] at hle
      omega
  · have hno := State.lookup_abs_containsSym_false hroot habs hloan
    simpa [Val.countSym] using
      (Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ (.loanShr ℓ₀ v)).mp hno

theorem UnsharedSymUnique.of_moveLike {Ω_a Ω_mid : State} {h₀ : Hole} {v₀ w_hole w_anon : Val}
    {u : Unnamed}
    (hu : UnsharedSymUnique Ω_a)
    (hlook : Ω_a.lookup h₀ = some v₀)
    (hupd : Ω_a.update h₀ w_hole = some Ω_mid)
    (hw_hole : ∀ σ, w_hole.countSym σ = 0)
    (hw_anon : ∀ σ, w_anon.countSym σ = v₀.countSym σ) :
    UnsharedSymUnique (Ω_mid.set (.unnamed u) w_anon) := by
  intro x σ hpos
  have hx_eq : (Ω_mid.set (.unnamed u) w_anon) (.var x) = Ω_mid (.var x) := by
    simp [State.set_apply]
  have hpos_mid : 1 ≤ Ω_mid.varUnsharedSymCount x σ := by
    simpa [State.varUnsharedSymCount, hx_eq] using hpos
  have hw_unsh : w_hole.unsharedSymCount σ = 0 := by
    have hle := Val.unsharedSymCount_le_totalSymCount σ w_hole
    have hz := hw_hole σ
    omega
  rcases hroot : h₀.root with id₀ | ⟨absId₀, idx₀⟩
  · obtain ⟨habs_eq, hne_id, htot_id, hunsh_var⟩ := State.update_id_symCounts hroot hlook hupd σ
    have hpos_a : 1 ≤ Ω_a.varUnsharedSymCount x σ := by
      by_cases hx : id₀ = .var x
      · obtain ⟨hf, ht⟩ := hunsh_var x hx
        cases hns : h₀.insideSharedValue
        · have hf' := hf hns; omega
        · have ht' := ht hns; omega
      · simpa [State.varUnsharedSymCount, hne_id (.var x) (Ne.symm hx)] using hpos_mid
    obtain ⟨htot_a, hother_a, habs_a⟩ := hu x σ hpos_a
    have hle_mid : Ω_mid.varUnsharedSymCount x σ ≤ Ω_mid.idTotalSymCount (.var x) σ := by
      simp only [State.varUnsharedSymCount, State.idTotalSymCount]
      cases Ω_mid (.var x) with
      | none => exact Nat.zero_le 0
      | some vx => exact Val.unsharedSymCount_le_totalSymCount σ vx
    have hv₀_zero : v₀.countSym σ = 0 ∧ Ω_mid.idTotalSymCount (.var x) σ = 1 := by
      by_cases hx : id₀ = .var x
      · subst hx
        have hwz := hw_hole σ
        omega
      · have hz_id₀ := hother_a id₀ hx
        have hle_v₀ := State.lookup_id_totalSymCount_le hroot hlook σ
        have htot_mid : Ω_mid.idTotalSymCount (.var x) σ = 1 := by
          simpa [State.idTotalSymCount, hne_id (.var x) (Ne.symm hx)] using htot_a
        exact ⟨by omega, htot_mid⟩
    refine ⟨?_, fun id hne => ?_, by simpa [State.set_abs, habs_eq] using habs_a⟩
    · simpa [State.idTotalSymCount, hx_eq] using hv₀_zero.2
    · by_cases hu_eq : id = .unnamed u
      · subst hu_eq
        simp [State.idTotalSymCount, hw_anon σ, hv₀_zero.1]
      · have hset_ne : (Ω_mid.set (.unnamed u) w_anon) id = Ω_mid id := State.set_ne _ _ hu_eq
        rw [State.idTotalSymCount, hset_ne, ← State.idTotalSymCount]
        by_cases hid₀ : id = id₀
        · rw [hid₀] at hne ⊢
          have hz_id₀ := hother_a id₀ hne
          have hwz := hw_hole σ
          omega
        · simpa [State.idTotalSymCount, hne_id id hid₀] using hother_a id hne
  · obtain ⟨henv, habs_upd⟩ := State.update_abs_env_and_sym hroot hupd
    have hpos_a : 1 ≤ Ω_a.varUnsharedSymCount x σ := by
      simpa [State.varUnsharedSymCount, henv (.var x)] using hpos_mid
    obtain ⟨htot_a, hother_a, habs_a⟩ := hu x σ hpos_a
    have hv₀_no := State.lookup_abs_containsSym_false hroot habs_a hlook
    have hv₀_zero : v₀.countSym σ = 0 :=
      (Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ v₀).mp hv₀_no
    have hw_no : w_hole.containsSym σ = Bool.false :=
      (Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ w_hole).mpr (hw_hole σ)
    refine ⟨?_, fun id hne => ?_, by simpa [State.set_abs] using habs_upd σ habs_a hw_no⟩
    · simpa [State.idTotalSymCount, hx_eq, henv (.var x)] using htot_a
    · by_cases hu_eq : id = .unnamed u
      · subst hu_eq
        simp [State.idTotalSymCount, hw_anon σ, hv₀_zero]
      · simpa [State.idTotalSymCount, State.set_ne _ _ hu_eq, henv id] using hother_a id hne

theorem UnsharedSymUnique.set_unnamed {Ω : State} {u : Unnamed} {w : Val}
    (hu : UnsharedSymUnique Ω)
    (hw : ∀ σ, w.countSym σ = 0) :
    UnsharedSymUnique (Ω.set (.unnamed u) w) := by
  intro x σ hpos
  have hx_eq : (Ω.set (.unnamed u) w) (.var x) = Ω (.var x) := by simp [State.set_apply]
  have hpos_a : 1 ≤ Ω.varUnsharedSymCount x σ := by
    simpa [State.varUnsharedSymCount, hx_eq] using hpos
  obtain ⟨htot, hother, habs⟩ := hu x σ hpos_a
  refine ⟨by simpa [State.idTotalSymCount, hx_eq] using htot, fun id hne => ?_, by simpa [State.set_abs] using habs⟩
  by_cases hu_eq : id = .unnamed u
  · subst hu_eq; simp [State.idTotalSymCount, hw σ]
  · simpa [State.idTotalSymCount, State.set_ne _ _ hu_eq] using hother id hne

theorem UnsharedSymUnique.of_stateRel {Ω_l Ω_r : State}
    (hrel : StateRel Ω_l Ω_r) (hu : UnsharedSymUnique Ω_l) :
    UnsharedSymUnique Ω_r := by
  induction hrel with
  | refl => exact hu
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ hu)
  | botCongr hlook hupd _ _ =>
    exact UnsharedSymUnique.of_single_update_same_counts hu hlook hupd
      (fun _ => rfl) (fun _ => Nat.le_refl _) (fun _ _ => rfl)
  | borrowCongr hv hlook hupd _ _ =>
    rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact UnsharedSymUnique.of_single_update_same_counts hu hlook hupd
        (fun _ => rfl) (fun _ => Nat.le_refl _) (fun _ _ => rfl)
  | @toSymbolic Ω_a Ω_b h₀ v₀ σ₀ τ₀ hlook _ hfresh hupd _ _ _ =>
    obtain ⟨hid_zero, habs_zero⟩ := (State.freshSym_iff_counts_zero Ω_a σ₀).mp hfresh
    rcases hroot : h₀.root with id₀ | ⟨absId₀, idx₀⟩
    · intro x σ hpos
      obtain ⟨habs_eq, hne_id, htot_id, hunsh_var⟩ := State.update_id_symCounts hroot hlook hupd σ
      by_cases hσ : σ = σ₀
      · subst hσ
        have hv₀_z : v₀.countSym σ = 0 := by
          have hle := State.lookup_id_totalSymCount_le hroot hlook σ
          have hz := hid_zero id₀; omega
        have hv₀_uz : v₀.unsharedSymCount σ = 0 := by
          have hle := Val.unsharedSymCount_le_totalSymCount σ v₀; omega
        have hx_eq : id₀ = .var x := by
          by_cases hx : id₀ = .var x
          · exact hx
          · have hz := hid_zero (.var x)
            have hle := Val.unsharedSymCount_le_totalSymCount σ
            have heq := hne_id (.var x) (Ne.symm hx)
            simp only [State.varUnsharedSymCount, heq] at hpos
            simp only [State.idTotalSymCount] at hz
            cases hgx : Ω_a (.var x) with
            | none => simp [hgx] at hpos
            | some vx => simp only [hgx] at hpos hz; have := hle vx; omega
        subst hx_eq
        have hz_x := hid_zero (.var x)
        have htot_sym : (Val.sym σ τ₀).countSym σ = 1 := by simp [Val.countSym]
        refine ⟨by omega, fun id hne => ?_, by rwa [habs_eq]⟩
        simpa [State.idTotalSymCount, hne_id id hne] using hid_zero id
      · have hsym_z : (Val.sym σ₀ τ₀).countSym σ = 0 := by
          simp [Val.countSym, beq_false_of_ne hσ]
        have hsym_uz : (Val.sym σ₀ τ₀).unsharedSymCount σ = 0 := by
          simp only [Val.unsharedSymCount]; split <;> rename_i h <;> simp_all
        have hpos_a : 1 ≤ Ω_a.varUnsharedSymCount x σ := by
          by_cases hx : id₀ = .var x
          · obtain ⟨hf, ht⟩ := hunsh_var x hx
            cases hns : h₀.insideSharedValue
            · have hf' := hf hns; omega
            · have ht' := ht hns; omega
          · simpa [State.varUnsharedSymCount, hne_id (.var x) (Ne.symm hx)] using hpos
        obtain ⟨htot_a, hother_a, habs_a⟩ := hu x σ hpos_a
        have hle_b : Ω_b.varUnsharedSymCount x σ ≤ Ω_b.idTotalSymCount (.var x) σ := by
          simp only [State.varUnsharedSymCount, State.idTotalSymCount]
          cases Ω_b (.var x) with
          | none => exact Nat.zero_le 0
          | some vx => exact Val.unsharedSymCount_le_totalSymCount σ vx
        refine ⟨?_, fun id hne => ?_, by rwa [habs_eq]⟩
        · by_cases hx : id₀ = .var x
          · subst hx; omega
          · simpa [State.idTotalSymCount, hne_id (.var x) (Ne.symm hx)] using htot_a
        · by_cases hid₀ : id = id₀
          · rw [hid₀] at hne ⊢; have hz := hother_a id₀ hne; omega
          · simpa [State.idTotalSymCount, hne_id id hid₀] using hother_a id hne
    · obtain ⟨henv, habs_upd⟩ := State.update_abs_env_and_sym hroot hupd
      intro x σ hpos
      have hpos_a : 1 ≤ Ω_a.varUnsharedSymCount x σ := by
        simpa [State.varUnsharedSymCount, henv (.var x)] using hpos
      obtain ⟨htot_a, hother_a, habs_a⟩ := hu x σ hpos_a
      have hne_σ : σ ≠ σ₀ := by
        intro hEq; subst hEq
        have hz := hid_zero (.var x)
        have hle : Ω_a.varUnsharedSymCount x σ ≤ Ω_a.idTotalSymCount (.var x) σ := by
          simp only [State.varUnsharedSymCount, State.idTotalSymCount]
          cases Ω_a (.var x) with
          | none => exact Nat.zero_le 0
          | some vx => exact Val.unsharedSymCount_le_totalSymCount σ vx
        omega
      have hw_no : (Val.sym σ₀ τ₀).containsSym σ = Bool.false := by
        simp [Val.containsSym, beq_false_of_ne hne_σ]
      refine ⟨?_, fun id hne => ?_, habs_upd σ habs_a hw_no⟩
      · simpa [State.idTotalSymCount, henv (.var x)] using htot_a
      · simpa [State.idTotalSymCount, henv id] using hother_a id hne
  | moveValue hlook _ _ _ hupd _ _ =>
    exact UnsharedSymUnique.of_moveLike hu hlook hupd (fun _ => rfl) (fun _ => rfl)
  | @toAbs Ω_a u v As hlook htoAbs _ _ =>
    intro x σ hpos
    have hx_eq : ((Ω_a.erase (.unnamed u)).pushAbsList As) (.var x) = Ω_a (.var x) := by
      simp [State.pushAbsList_apply, State.erase_apply]
    have hpos_a : 1 ≤ Ω_a.varUnsharedSymCount x σ := by
      simpa [State.varUnsharedSymCount, hx_eq] using hpos
    obtain ⟨htot_a, hother_a, habs_a⟩ := hu x σ hpos_a
    have hv_zero : v.countSym σ = 0 := by
      have hz := hother_a (.unnamed u) (by nofun)
      simpa [State.idTotalSymCount, hlook] using hz
    have hv_no : v.containsSym σ = Bool.false :=
      (Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ v).mpr hv_zero
    refine ⟨?_, fun id hne => ?_, ?_⟩
    · simpa [State.idTotalSymCount, hx_eq] using htot_a
    · by_cases hid_u : id = .unnamed u
      · subst hid_u; simp [State.idTotalSymCount, State.pushAbsList_apply, State.erase_apply]
      · simp [State.idTotalSymCount, State.pushAbsList_apply, State.erase_apply, hid_u]
        simpa [State.idTotalSymCount] using hother_a id hne
    · intro A hA
      simp only [State.pushAbsList, State.erase, List.mem_append] at hA
      rcases hA with hA_old | hA_new
      · exact habs_a A hA_old
      · exact htoAbs.containsSym_false_of_val hv_no A hA_new
  | @mergeAbs Ω_a A₀ A₁ A hA₀ hA₁ _ hmerge _ _ _ _ _ =>
    refine UnsharedSymUnique.of_env_eq_and_abs_sub hu (fun _ => rfl) ?_
    intro σ habs B hB
    simp only [State.pushAbs, State.removeAbs, List.mem_append, List.mem_singleton, List.mem_filter] at hB
    rcases hB with ⟨⟨hB_in, _⟩, _⟩ | rfl
    · exact habs B hB_in
    · exact hmerge.containsSym_false
        (habs A₀ (List.mem_of_find?_eq_some hA₀))
        (habs A₁ (List.mem_of_find?_eq_some hA₁))
  | clearAbs _ _ _ =>
    refine UnsharedSymUnique.of_env_eq_and_abs_sub hu (fun _ => rfl) ?_
    intro σ habs B hB
    simp only [State.removeAbs, List.mem_filter] at hB
    exact habs B hB.1
  | freshMutLoan hlook _ hupd _ _ _ _ =>
    exact UnsharedSymUnique.of_moveLike hu hlook hupd (fun _ => rfl) (fun _ => rfl)
  | freshSharedLoan hlook _ hupd _ _ _ =>
    exact UnsharedSymUnique.of_single_update_same_counts hu hlook hupd
      (fun _ => rfl) (fun σ => by simp [Val.unsharedSymCount]) (fun _ h => by simpa [Val.containsSym] using h)
  | reborrowMutBorrow hlook _ hupd _ _ _ =>
    have hu_mid := UnsharedSymUnique.of_single_update_same_counts hu hlook hupd
      (fun _ => rfl) (fun _ => Nat.le_refl _) (fun _ h => by simpa [Val.containsSym] using h)
    exact hu_mid.set_unnamed (fun _ => rfl)
  | freshSharedBorrow _ _ =>
    exact hu.set_unnamed (fun _ => rfl)
  | @reborrowSharedLoan Ω_a Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh _ _ _ hlook hpart _ _ hupd _ hrew _ _ _ _ _ _ _ hrewSplits =>
    intro x σ hpos
    obtain ⟨hrew_u, hrew_t, hrew_a⟩ := hrew.symCounts_eq σ
    obtain ⟨hrewS_u, hrewS_t, hrewS_a⟩ := hrewSplits.symCounts_eq σ
    obtain ⟨hupd_u, hupd_ta⟩ := State.symCounts_of_update_loanShr hlook hupd σ
    have hpos_a : 1 ≤ Ω_a.varUnsharedSymCount x σ := by
      change 1 ≤ Ω₃.varUnsharedSymCount x σ at hpos
      rw [hrewS_u x, hrew_u x, hupd_u x] at hpos
      exact hpos
    obtain ⟨htot_a, hother_a, habs_a⟩ := hu x σ hpos_a
    have hnf : ¬ Ω_a.FreshSym σ := fun hf => by
      have hz := (State.freshSym_iff_counts_zero Ω_a σ).mp hf |>.1 (.var x)
      omega
    have hv_no := State.lookup_loanShr_containsSym_false_of_unsharedSymUnique hu hpos_a hlook
    obtain ⟨hkeep_no, hfresh_no⟩ := hpart.containsSym_false_of_not_freshSym hv_no hnf
    obtain ⟨hupd_t, hupd_a⟩ := hupd_ta hv_no hfresh_no
    refine ⟨?_, fun id hne => ?_, ?_⟩
    · change Ω₃.idTotalSymCount (.var x) σ = 1
      rw [hrewS_t (.var x), hrew_t (.var x), hupd_t (.var x), htot_a]
    · change Ω₃.idTotalSymCount id σ = 0
      rw [hrewS_t id, hrew_t id, hupd_t id, hother_a id hne]
    · intro B hB
      simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB | rfl
      · exact hrewS_a (hrew_a (hupd_a habs_a)) B hB
      · simp [RegionAbs.containsSym, Val.containsSym, hkeep_no]
  | @absEndSharedLoan Ω_a Ω_b h_abs ℓ v hinAbs hlook _ hupd _ _ =>
    rcases hroot : h_abs.root with id₀ | ⟨absId₀, idx₀⟩
    · have hnotAbs : ∀ h₀ : Hole, h₀.root = .id id₀ → h₀.insideAbs = Bool.false := by
        intro h₀ hr
        induction h₀ with
        | id _ => rfl
        | abs _ _ => cases hr
        | step _ _ ih_h => exact ih_h hr
      rw [hnotAbs h_abs hroot] at hinAbs; contradiction
    · obtain ⟨henv, habs_upd⟩ := State.update_abs_env_and_sym hroot hupd
      refine UnsharedSymUnique.of_env_eq_and_abs_sub hu henv ?_
      intro σ habs_a
      have hno := State.lookup_abs_containsSym_false hroot habs_a hlook
      exact habs_upd σ habs_a (by simpa [Val.containsSym] using hno)
  | @absEndDupSharedBorrow Ω_a A ℓ τ₁ τ₂ pre suf hA hvals _ _ =>
    refine UnsharedSymUnique.of_env_eq_and_abs_sub hu (fun _ => rfl) ?_
    intro σ habs B' hB'
    simp only [State.updateAbsVals, List.mem_map] at hB'
    obtain ⟨B, hB, rfl⟩ := hB'
    by_cases hEq : B.absId == A.absId
    · have hA_no := habs A (List.mem_of_find?_eq_some hA)
      simp only [hEq, ↓reduceIte, RegionAbs.containsSym, List.any_eq_false, Bool.not_eq_true] at hA_no ⊢
      intro u hu'
      apply hA_no u; rw [hvals]
      rcases List.mem_append.mp hu' with hp_b | hs
      · rcases List.mem_append.mp hp_b with hp | hb
        · exact List.mem_append_left _ (List.mem_append_left _ hp)
        · simp at hb; subst hb; simp
      · exact List.mem_append_right _ hs
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte]; exact habs B hB
  | @reborrowSharedBorrow Ω_a Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh _ _ _ hloan hpart _ _ hupd hrew _ _ _ _ _ _ hrewSplits =>
    intro x σ hpos
    obtain ⟨hrew_u, hrew_t, hrew_a⟩ := hrew.symCounts_eq σ
    obtain ⟨hrewS_u, hrewS_t, hrewS_a⟩ := hrewSplits.symCounts_eq σ
    obtain ⟨hupd_u, hupd_ta⟩ := State.symCounts_of_update_loanShr hloan hupd σ
    have hpos_a : 1 ≤ Ω_a.varUnsharedSymCount x σ := by
      change 1 ≤ Ω₃.varUnsharedSymCount x σ at hpos
      rw [hrewS_u x, hrew_u x, hupd_u x] at hpos
      exact hpos
    obtain ⟨htot_a, hother_a, habs_a⟩ := hu x σ hpos_a
    have hnf : ¬ Ω_a.FreshSym σ := fun hf => by
      have hz := (State.freshSym_iff_counts_zero Ω_a σ).mp hf |>.1 (.var x)
      omega
    have hv_no := State.lookup_loanShr_containsSym_false_of_unsharedSymUnique hu hpos_a hloan
    obtain ⟨hkeep_no, hfresh_no⟩ := hpart.containsSym_false_of_not_freshSym hv_no hnf
    obtain ⟨hupd_t, hupd_a⟩ := hupd_ta hv_no hkeep_no
    refine ⟨?_, fun id hne => ?_, ?_⟩
    · change Ω₃.idTotalSymCount (.var x) σ = 1
      rw [hrewS_t (.var x), hrew_t (.var x), hupd_t (.var x), htot_a]
    · change Ω₃.idTotalSymCount id σ = 0
      rw [hrewS_t id, hrew_t id, hupd_t id, hother_a id hne]
    · intro B hB
      simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB | rfl
      · exact hrewS_a (hrew_a (hupd_a habs_a)) B hB
      · simp [RegionAbs.containsSym, Val.containsSym, hfresh_no]
  | @absClearValue Ω_a A v pre suf hA _ hvals _ =>
    refine UnsharedSymUnique.of_env_eq_and_abs_sub hu (fun _ => rfl) ?_
    intro σ habs B' hB'
    simp only [State.updateAbsVals, List.mem_map] at hB'
    obtain ⟨B, hB, rfl⟩ := hB'
    by_cases hEq : B.absId == A.absId
    · have hA_no := habs A (List.mem_of_find?_eq_some hA)
      simp only [hEq, ↓reduceIte, RegionAbs.containsSym, List.any_eq_false, Bool.not_eq_true] at hA_no ⊢
      intro u hu'; apply hA_no u; rw [hvals]
      rcases List.mem_append.mp hu' with hp | hs
      · exact List.mem_append_left _ (List.mem_append_left _ hp)
      · exact List.mem_append_right _ hs
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte]; exact habs B hB
  | @absDeconstructPair Ω_a A v₀ v₁ pre suf hA hvals _ _ _ =>
    refine UnsharedSymUnique.of_env_eq_and_abs_sub hu (fun _ => rfl) ?_
    intro σ habs B' hB'
    simp only [State.updateAbsVals, List.mem_map] at hB'
    obtain ⟨B, hB, rfl⟩ := hB'
    by_cases hEq : B.absId == A.absId
    · have hA_no := habs A (List.mem_of_find?_eq_some hA)
      have hp_no : (Val.pair v₀ v₁).containsSym σ = Bool.false := by
        simp only [RegionAbs.containsSym, List.any_eq_false, Bool.not_eq_true] at hA_no
        exact hA_no (.pair v₀ v₁) (by rw [hvals]; simp)
      simp only [Val.containsSym, Bool.or_eq_false_iff] at hp_no
      simp only [hEq, ↓reduceIte, RegionAbs.containsSym, List.any_eq_false, Bool.not_eq_true] at hA_no ⊢
      intro u hu'
      rcases List.mem_append.mp hu' with hp_v | hs
      · rcases List.mem_append.mp hp_v with hp | hv
        · exact hA_no u (by rw [hvals]; exact List.mem_append_left _ (List.mem_append_left _ hp))
        · simp at hv; rcases hv with rfl | rfl; exact hp_no.1; exact hp_no.2
      · exact hA_no u (by rw [hvals]; exact List.mem_append_right _ hs)
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte]; exact habs B hB
  | @absDeconstructSum Ω_a A w v τ pre suf hA hw hvals _ _ =>
    refine UnsharedSymUnique.of_env_eq_and_abs_sub hu (fun _ => rfl) ?_
    intro σ habs B' hB'
    simp only [State.updateAbsVals, List.mem_map] at hB'
    obtain ⟨B, hB, rfl⟩ := hB'
    by_cases hEq : B.absId == A.absId
    · have hA_no := habs A (List.mem_of_find?_eq_some hA)
      have hw_no : w.containsSym σ = Bool.false := by
        simp only [RegionAbs.containsSym, List.any_eq_false, Bool.not_eq_true] at hA_no
        exact hA_no w (by rw [hvals]; simp)
      have hv_no : v.containsSym σ = Bool.false := by
        rcases hw with rfl | rfl <;> simpa [Val.containsSym] using hw_no
      simp only [hEq, ↓reduceIte, RegionAbs.containsSym, List.any_eq_false, Bool.not_eq_true] at hA_no ⊢
      intro u hu'
      rcases List.mem_append.mp hu' with hp_v | hs
      · rcases List.mem_append.mp hp_v with hp | hv
        · exact hA_no u (by rw [hvals]; exact List.mem_append_left _ (List.mem_append_left _ hp))
        · simp at hv; subst hv; exact hv_no
      · exact hA_no u (by rw [hvals]; exact List.mem_append_right _ hs)
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte]; exact habs B hB
  | anonValue _ hclear =>
    exact hu.set_unnamed (Val.totalSymCount_eq_zero_of_isAnonClearable hclear)
  | @absPerm Ω_a A vals' hA hperm _ =>
    refine UnsharedSymUnique.of_env_eq_and_abs_sub hu (fun _ => rfl) ?_
    intro σ habs B' hB'
    simp only [State.updateAbsVals, List.mem_map] at hB'
    obtain ⟨B, hB, rfl⟩ := hB'
    by_cases hEq : B.absId == A.absId
    · have hA_no := habs A (List.mem_of_find?_eq_some hA)
      simp only [hEq, ↓reduceIte, RegionAbs.containsSym, List.any_eq_false, Bool.not_eq_true] at hA_no ⊢
      intro u hu'
      exact hA_no u (hperm.mem_iff.mpr hu')
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte]; exact habs B hB
  | @substLoan Ω_a ℓ_new ℓ_old _ _ =>
    intro x σ hpos
    have hunsh_eq : (Ω_a.substLoan ℓ_new ℓ_old).varUnsharedSymCount x σ = Ω_a.varUnsharedSymCount x σ := by
      simp only [State.varUnsharedSymCount, State.substLoan_apply]
      cases Ω_a (.var x) <;> simp [Val.unsharedSymCount_substLoan]
    rw [hunsh_eq] at hpos
    obtain ⟨htot, hother, habs⟩ := hu x σ hpos
    refine ⟨?_, fun id hne => ?_, ?_⟩
    · simp only [State.idTotalSymCount, State.substLoan_apply] at htot ⊢
      cases hgx : Ω_a (.var x) with
      | none => simp [hgx] at htot
      | some vx => simp only [hgx] at htot ⊢; simpa [Val.totalSymCount_substLoan] using htot
    · simp only [State.idTotalSymCount, State.substLoan_apply]
      have hz := hother id hne
      simp only [State.idTotalSymCount] at hz
      cases hgid : Ω_a id with
      | none => rfl
      | some vid => simp only [hgid] at hz ⊢; simpa [Val.totalSymCount_substLoan] using hz
    · intro B' hB'
      simp only [State.substLoan, List.mem_map] at hB'
      obtain ⟨B, hB, rfl⟩ := hB'
      have hB_no := habs B hB
      simp only [RegionAbs.substLoan, RegionAbs.containsSym, List.any_map, List.any_eq_false, Bool.not_eq_true] at hB_no ⊢
      intro u huB
      simp only [Function.comp_apply, Val.containsSym_eq_false_iff_totalSymCount_eq_zero,
        Val.totalSymCount_substLoan]
      exact (Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ u).mp (hB_no u huB)

theorem CopyVal.eq_sym_and_freshSym_of_stripLoans_sym {m : SymMode} {Ω : State}
    {v v' : Val} {σ : SymId} {τ : Ty}
    (hcopy : CopyVal m Ω v v')
    (hsym : v'.stripLoans = .sym σ τ) :
    v' = .sym σ τ ∧ Ω.FreshSym σ := by
  induction hcopy with
  | scalar l => simp [Val.stripLoans] at hsym
  | sharedBorrow ℓ => simp [Val.stripLoans] at hsym
  | sharedLoan _ ih => exact ih hsym
  | sumLeft _ _ => simp [Val.stripLoans] at hsym
  | sumRight _ _ => simp [Val.stripLoans] at hsym
  | pair _ _ _ _ _ => simp [Val.stripLoans] at hsym
  | sym _ hfresh =>
    simp only [Val.stripLoans, Val.sym.injEq] at hsym
    rcases hsym with ⟨rfl, rfl⟩
    exact ⟨rfl, hfresh⟩

theorem EvalOp.eq_sym_and_freshSym_of_stripLoans_sym {m : SymMode} {Ω Ω' : State}
    {op : Operand} {v : Val} {σ : SymId} {τ : Ty}
    (hu : UnsharedSymUnique Ω)
    (heval : EvalOp m Ω op v Ω')
    (hsym : v.stripLoans = .sym σ τ) :
    v = .sym σ τ ∧ Ω'.FreshSym σ := by
  cases heval with
  | const l => simp [Val.stripLoans] at hsym
  | sumLeft _ => simp [Val.stripLoans] at hsym
  | sumRight _ => simp [Val.stripLoans] at hsym
  | pair _ _ _ => simp [Val.stripLoans] at hsym
  | copy _ hcopy =>
    exact hcopy.eq_sym_and_freshSym_of_stripLoans_sym hsym
  | @move _ _ p h _ hres hlook hvalid hupd _ =>
    have hv_eq : v = .sym σ τ := by
      cases v <;> simp_all [Val.canTakeMutBor, Val.canMove, Val.stripLoans]
    subst hv_eq
    obtain ⟨hroot, _, hnotShr, _, _⟩ := hres.root_and_flags_of_ne_imm (by decide)
    have hpos : 1 ≤ Ω.varUnsharedSymCount p.rootVar σ := by
      have hle := State.lookup_var_unshared_le_of_not_insideShared hroot hnotShr hlook σ
      simpa [Val.unsharedSymCount] using hle
    obtain ⟨htot_x, hother, habs⟩ := hu p.rootVar σ hpos
    obtain ⟨habs_eq, hne_id, htot_upd, _⟩ := State.update_id_symCounts hroot hlook hupd σ
    refine ⟨rfl, (State.freshSym_iff_counts_zero Ω' σ).mpr ⟨fun id => ?_, by rwa [habs_eq]⟩⟩
    by_cases hx : id = .var p.rootVar
    · subst hx
      simp only [Val.countSym, beq_self_eq_true, ↓reduceIte] at htot_upd
      omega
    · simpa [State.idTotalSymCount, hne_id id hx] using hother id hx

theorem ifSymbolic_preserves
    {Ω_l Ω_r Ω'_r : State} {op : Operand} {v : Val} {σ : SymId}
    (hΩ_l : Ω_l.isConcrete)
    (hΩ_wf : Ω_l.WF)
    (hrel : StateRel Ω_l Ω_r)
    (heval : EvalOp .llbcSharp Ω_r op v Ω'_r)
    (hsym : v.stripLoans = .sym σ .bool) :
    ∃ Ω₁_l Ω'_l,
      ReorgStar .llbcPlus Ω_l Ω₁_l ∧
      ((EvalOp .llbcPlus Ω₁_l op .true Ω'_l ∧ StateRel Ω'_l (Ω'_r.substSym σ .true)) ∨
       (EvalOp .llbcPlus Ω₁_l op .false Ω'_l ∧ StateRel Ω'_l (Ω'_r.substSym σ .false))) := by
  have hu_r : UnsharedSymUnique Ω_r :=
    UnsharedSymUnique.of_stateRel hrel (UnsharedSymUnique.of_isConcrete hΩ_l)
  obtain ⟨rfl, hfresh'_r⟩ := heval.eq_sym_and_freshSym_of_stripLoans_sym hu_r hsym
  obtain ⟨v_l, Ω'_l, heval_l, hval_rel⟩ :=
    EvalOp.preserves_rel hΩ_wf hrel (EvalOp.llbcPlus_iff_llbcSharp.mpr heval)
  have hv_conc : v_l.isConcrete = Bool.true :=
    (EvalOp.to_llbc_of_isConcrete hΩ_l heval_l).1
  obtain ⟨b, rfl, hrel'⟩ := ValStateRel.bool_inv_of_sym_bool_of_isConcrete hval_rel hv_conc
  refine ⟨Ω_l, Ω'_l, .refl Ω_l, ?_⟩
  cases b
  · right
    rw [State.substSym_of_freshSym hfresh'_r .false]
    exact ⟨heval_l, hrel'⟩
  · left
    rw [State.substSym_of_freshSym hfresh'_r .true]
    exact ⟨heval_l, hrel'⟩

end LeanDev.LLBCSharp
