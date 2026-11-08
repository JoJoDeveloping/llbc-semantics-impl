/-
  Symbolic Branch Instantiation Helpers and `ifSymbolic_preserves`
  (Section 4 & Appendix D of arXiv:2404.02680).
-/
import LeanDev.LLBCSharp.CallFraming.Projections
import LeanDev.LLBCSharp.SubstAndFrame.SubstPreservation
import LeanDev.LLBCSharp.LLBCPlus.RenameAnon
import LeanDev.LLBCSharp.Basic.Simulation
import LeanDev.LLBCSharp.HLLC.BridgeRefinement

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
    If `S_l` has boolean literal `.lit (.bool b)` at hole `h` and `Ω_r` is obtained by replacing
    `h` with `.sym σ .bool` (`σ` fresh in `S_l`), then
    `StateRelEnv S_l (S_l.stepTo (Ω_r.substSym σ (.lit (.bool b))) S_l.ρ)`. -/
theorem StateRelEnv.of_substSym_bool {S_l : EnvState} {Ω_r : State} {h : Hole} {b : Bool} {σ : SymId}
    (hfresh : S_l.FreshSym σ)
    (hlook : S_l.lookup h = some (.lit (.bool b)))
    (hupd : S_l.Ω.update h (.sym σ .bool) = some Ω_r)
    (huniq : h.UniqueAbsIn S_l.Ω := by first | trivial | decide) :
    StateRelEnv S_l (S_l.stepTo (Ω_r.substSym σ (.lit (.bool b))) S_l.ρ) :=
  StateRelEnv.of_update_self hlook (State.substSym_of_update_sym hfresh hupd rfl) huniq

/-- **Symbolic `match` Left-Branch Instantiation Lemma (`matchSymbolic`, `Left` case)**:
    If `S_l` has `.left v₀ τ₁` at hole `h` (with `v₀` plain, `EvalVal S_l.Ω S_l.ρ v₀ (some hv₀)`,
    and `v₀.sizeof = τ₀.sizeof`), `Ω_r` is obtained by replacing `h` with `.sym σ (.sum τ₀ τ₁)`
    (`σ` fresh in `S_l`), and `σ₀` is fresh in `S_l`, then
    `StateRelEnv S_l (S_l.stepTo (Ω_r.substSym σ (.left (.sym σ₀ τ₀) τ₁)) (S_l.ρ.set (symVar σ₀) hv₀))`. -/
theorem StateRelEnv.of_substSym_left {S_l : EnvState} {Ω_r : State} {h : Hole} {v₀ : Val}
    {hv₀ : HLLC.Val} {σ σ₀ : SymId} {τ₀ τ₁ : Ty}
    (hfresh : S_l.FreshSym σ)
    (hfresh₀ : S_l.FreshSym σ₀)
    (hlook : S_l.lookup h = some (.left v₀ τ₁))
    (hplain₀ : v₀.isPlainVal = Bool.true)
    (heval₀ : EvalVal S_l.Ω S_l.ρ v₀ (some hv₀))
    (hsize₀ : v₀.sizeof = τ₀.sizeof := by rfl)
    (hty₀ : v₀.ty = τ₀ := by first | rfl | assumption)
    (hupd : S_l.Ω.update h (.sym σ (.sum τ₀ τ₁)) = some Ω_r)
    (huniq : h.UniqueAbsIn S_l.Ω := by first | trivial | decide) :
    StateRelEnv S_l (S_l.stepTo (Ω_r.substSym σ (.left (.sym σ₀ τ₀) τ₁)) (S_l.ρ.set (symVar σ₀) hv₀)) := by
  have hupd_sub : S_l.Ω.update (.step h .left) (.sym σ₀ τ₀) =
      some (Ω_r.substSym σ (.left (.sym σ₀ τ₀) τ₁)) := by
    simp only [State.update]; simp only [EnvState.lookup] at hlook; rw [hlook]
    exact State.substSym_of_update_sym hfresh hupd rfl
  have hlook_sub : S_l.lookup (.step h .left) = some v₀ := by
    simp only [EnvState.lookup, State.lookup] at hlook ⊢; simp [hlook]
  exact StateRelEnv.toSymbolic hlook_sub hplain₀ hfresh₀ hupd_sub heval₀ hsize₀ hty₀ huniq

/-- **Symbolic `match` Right-Branch Instantiation Lemma (`matchSymbolic`, `Right` case)**:
    If `S_l` has `.right v₁ τ₀` at hole `h` (with `v₁` plain, `EvalVal S_l.Ω S_l.ρ v₁ (some hv₁)`,
    and `v₁.sizeof = τ₁.sizeof`), `Ω_r` is obtained by replacing `h` with `.sym σ (.sum τ₀ τ₁)`
    (`σ` fresh in `S_l`), and `σ₁` is fresh in `S_l`, then
    `StateRelEnv S_l (S_l.stepTo (Ω_r.substSym σ (.right (.sym σ₁ τ₁) τ₀)) (S_l.ρ.set (symVar σ₁) hv₁))`. -/
theorem StateRelEnv.of_substSym_right {S_l : EnvState} {Ω_r : State} {h : Hole} {v₁ : Val}
    {hv₁ : HLLC.Val} {σ σ₁ : SymId} {τ₀ τ₁ : Ty}
    (hfresh : S_l.FreshSym σ)
    (hfresh₁ : S_l.FreshSym σ₁)
    (hlook : S_l.lookup h = some (.right v₁ τ₀))
    (hplain₁ : v₁.isPlainVal = Bool.true)
    (heval₁ : EvalVal S_l.Ω S_l.ρ v₁ (some hv₁))
    (hsize₁ : v₁.sizeof = τ₁.sizeof := by rfl)
    (hty₁ : v₁.ty = τ₁ := by first | rfl | assumption)
    (hupd : S_l.Ω.update h (.sym σ (.sum τ₀ τ₁)) = some Ω_r)
    (huniq : h.UniqueAbsIn S_l.Ω := by first | trivial | decide) :
    StateRelEnv S_l (S_l.stepTo (Ω_r.substSym σ (.right (.sym σ₁ τ₁) τ₀)) (S_l.ρ.set (symVar σ₁) hv₁)) := by
  have hupd_sub : S_l.Ω.update (.step h .right) (.sym σ₁ τ₁) =
      some (Ω_r.substSym σ (.right (.sym σ₁ τ₁) τ₀)) := by
    simp only [State.update]; simp only [EnvState.lookup] at hlook; rw [hlook]
    exact State.substSym_of_update_sym hfresh hupd rfl
  have hlook_sub : S_l.lookup (.step h .right) = some v₁ := by
    simp only [EnvState.lookup, State.lookup] at hlook ⊢; simp [hlook]
  exact StateRelEnv.toSymbolic hlook_sub hplain₁ hfresh₁ hupd_sub heval₁ hsize₁ hty₁ huniq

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

theorem UnsharedSymUnique.of_stateRelEnv {S_l S_r : EnvState}
    (hrel : StateRelEnv S_l S_r) (hu : UnsharedSymUnique S_l.Ω) :
    UnsharedSymUnique S_r.Ω := by
  induction hrel with
  | refl => exact hu
  | envEquiv _ _ _ _ => exact hu
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ hu)
  | botCongr hlook hupd _ _ =>
    exact UnsharedSymUnique.of_single_update_same_counts hu hlook hupd
      (fun _ => rfl) (fun _ => Nat.le_refl _) (fun _ _ => rfl)
  | borrowCongr hv hlook hupd _ _ =>
    rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact UnsharedSymUnique.of_single_update_same_counts hu hlook hupd
        (fun _ => rfl) (fun _ => Nat.le_refl _) (fun _ _ => rfl)
  | @toSymbolic S_a Ω_b h₀ v₀ σ₀ τ₀ _ hlook _ hfresh hupd _ _ _ _ =>
    obtain ⟨hid_zero, habs_zero⟩ := (State.freshSym_iff_counts_zero S_a.Ω σ₀).mp hfresh
    rcases hroot : h₀.root with id₀ | ⟨absId₀, idx₀⟩
    · intro x σ hpos
      dsimp only [EnvState.stepTo] at hpos ⊢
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
            cases hgx : S_a.Ω (.var x) with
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
        have hpos_a : 1 ≤ S_a.Ω.varUnsharedSymCount x σ := by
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
          · subst hx; simpa [EnvState.stepTo] using (by omega : Ω_b.idTotalSymCount (.var x) σ = 1)
          · simpa [State.idTotalSymCount, EnvState.stepTo, hne_id (.var x) (Ne.symm hx)] using htot_a
        · by_cases hid₀ : id = id₀
          · rw [hid₀] at hne ⊢; have hz := hother_a id₀ hne
            simpa [EnvState.stepTo] using (by omega : Ω_b.idTotalSymCount id₀ σ = 0)
          · simpa [State.idTotalSymCount, EnvState.stepTo, hne_id id hid₀] using hother_a id hne
    · obtain ⟨henv, habs_upd⟩ := State.update_abs_env_and_sym hroot hupd
      intro x σ hpos
      have hpos_a : 1 ≤ S_a.Ω.varUnsharedSymCount x σ := by
        simpa [State.varUnsharedSymCount, EnvState.stepTo, henv (.var x)] using hpos
      obtain ⟨htot_a, hother_a, habs_a⟩ := hu x σ hpos_a
      have hne_σ : σ ≠ σ₀ := by
        intro hEq; subst hEq
        have hz := hid_zero (.var x)
        have hle : S_a.Ω.varUnsharedSymCount x σ ≤ S_a.Ω.idTotalSymCount (.var x) σ := by
          simp only [State.varUnsharedSymCount, State.idTotalSymCount]
          cases S_a.Ω (.var x) with
          | none => exact Nat.zero_le 0
          | some vx => exact Val.unsharedSymCount_le_totalSymCount σ vx
        omega
      have hw_no : (Val.sym σ₀ τ₀).containsSym σ = Bool.false := by
        simp [Val.containsSym, beq_false_of_ne hne_σ]
      refine ⟨?_, fun id hne => ?_, habs_upd σ habs_a hw_no⟩
      · simpa [State.idTotalSymCount, EnvState.stepTo, henv (.var x)] using htot_a
      · simpa [State.idTotalSymCount, EnvState.stepTo, henv id] using hother_a id hne
  | moveValue hlook _ _ _ hupd _ _ _ _ _ _ =>
    exact UnsharedSymUnique.of_moveLike hu hlook hupd (fun _ => rfl) (fun _ => rfl)
  | @toAbs S_a u v As _ _ hlook _ htoAbs _ _ =>
    intro x σ hpos
    have hx_eq : ((S_a.Ω.erase (.unnamed u)).pushAbsList As) (.var x) = S_a.Ω (.var x) := by
      simp [State.pushAbsList_apply, State.erase_apply]
    have hpos_a : 1 ≤ S_a.Ω.varUnsharedSymCount x σ := by
      simpa [State.varUnsharedSymCount, EnvState.stepTo, hx_eq] using hpos
    obtain ⟨htot_a, hother_a, habs_a⟩ := hu x σ hpos_a
    have hv_zero : v.countSym σ = 0 := by
      have hz := hother_a (.unnamed u) (by nofun)
      change S_a.Ω (.unnamed u) = some v at hlook
      simpa [State.idTotalSymCount, hlook] using hz
    have hv_no : v.containsSym σ = Bool.false :=
      (Val.containsSym_eq_false_iff_totalSymCount_eq_zero σ v).mpr hv_zero
    refine ⟨?_, fun id hne => ?_, ?_⟩
    · simpa [State.idTotalSymCount, EnvState.stepTo, hx_eq] using htot_a
    · by_cases hid_u : id = .unnamed u
      · subst hid_u; simp [State.idTotalSymCount, EnvState.stepTo, State.pushAbsList_apply, State.erase_apply]
      · simp [State.idTotalSymCount, EnvState.stepTo, State.pushAbsList_apply, State.erase_apply, hid_u]
        simpa [State.idTotalSymCount] using hother_a id hne
    · intro A hA
      simp only [EnvState.stepTo, State.pushAbsList, State.erase, List.mem_append] at hA
      rcases hA with hA_old | hA_new
      · exact habs_a A hA_old
      · exact htoAbs.toToAbs.containsSym_false_of_val hv_no A hA_new
  | @mergeAbs S_a A₀ A₁ A _ hA₀ hA₁ _ hmerge _ _ _ _ _ =>
    refine UnsharedSymUnique.of_env_eq_and_abs_sub hu (fun _ => rfl) ?_
    intro σ habs B hB
    simp only [EnvState.stepTo, State.pushAbs, State.removeAbs, List.mem_append, List.mem_singleton, List.mem_filter] at hB
    rcases hB with ⟨⟨hB_in, _⟩, _⟩ | rfl
    · exact habs B hB_in
    · exact hmerge.toMergeAbs.containsSym_false
        (habs A₀ (List.mem_of_find?_eq_some hA₀))
        (habs A₁ (List.mem_of_find?_eq_some hA₁))
  | clearAbs _ _ _ =>
    refine UnsharedSymUnique.of_env_eq_and_abs_sub hu (fun _ => rfl) ?_
    intro σ habs B hB
    simp only [EnvState.stepTo, State.removeAbs, List.mem_filter] at hB
    exact habs B hB.1
  | freshMutLoan hlook _ hupd _ _ _ _ _ _ _ =>
    exact UnsharedSymUnique.of_moveLike hu hlook hupd (fun _ => rfl) (fun _ => rfl)
  | freshSharedLoan hlook _ hupd _ _ _ _ =>
    exact UnsharedSymUnique.of_single_update_same_counts hu hlook hupd
      (fun _ => rfl) (fun σ => by simp [Val.unsharedSymCount]) (fun _ h => by simpa [Val.containsSym] using h)
  | reborrowMutBorrow hlook _ hupd _ _ _ _ _ =>
    have hu_mid := UnsharedSymUnique.of_single_update_same_counts hu hlook hupd
      (fun _ => rfl) (fun _ => Nat.le_refl _) (fun _ h => by simpa [Val.containsSym] using h)
    exact hu_mid.set_unnamed (fun _ => rfl)
  | freshSharedBorrow _ _ _ _ =>
    exact hu.set_unnamed (fun _ => rfl)
  | @reborrowSharedLoan S_a Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh _ _ _ _ hlook hpart _ _ hupd _ hrew _ _ _ _ _ _ _ _ hrewSplits =>
    intro x σ hpos
    obtain ⟨hrew_u, hrew_t, hrew_a⟩ := hrew.symCounts_eq σ
    obtain ⟨hrewS_u, hrewS_t, hrewS_a⟩ := hrewSplits.symCounts_eq σ
    obtain ⟨hupd_u, hupd_ta⟩ := State.symCounts_of_update_loanShr hlook hupd σ
    have hpos_a : 1 ≤ S_a.Ω.varUnsharedSymCount x σ := by
      change 1 ≤ Ω₃.varUnsharedSymCount x σ at hpos
      rw [hrewS_u x, hrew_u x, hupd_u x] at hpos
      exact hpos
    obtain ⟨htot_a, hother_a, habs_a⟩ := hu x σ hpos_a
    have hnf : ¬ S_a.Ω.FreshSym σ := fun hf => by
      have hz := (State.freshSym_iff_counts_zero S_a.Ω σ).mp hf |>.1 (.var x)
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
      simp only [EnvState.stepTo, State.pushAbs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB | rfl
      · exact hrewS_a (hrew_a (hupd_a habs_a)) B hB
      · simp [RegionAbs.containsSym, Val.containsSym, hkeep_no]
  | @absEndSharedLoan S_a Ω_b h_abs ℓ v hinAbs hlook _ hupd _ _ =>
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
  | @absEndDupSharedBorrow S_a A ℓ τ₁ τ₂ pre suf hA hvals _ _ =>
    refine UnsharedSymUnique.of_env_eq_and_abs_sub hu (fun _ => rfl) ?_
    intro σ habs B' hB'
    simp only [EnvState.stepTo, State.updateAbsVals, List.mem_map] at hB'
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
  | @reborrowSharedBorrow S_a Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh _ _ _ _ hloan hpart _ _ hupd hrew _ _ _ _ _ _ _ hrewSplits =>
    intro x σ hpos
    obtain ⟨hrew_u, hrew_t, hrew_a⟩ := hrew.symCounts_eq σ
    obtain ⟨hrewS_u, hrewS_t, hrewS_a⟩ := hrewSplits.symCounts_eq σ
    obtain ⟨hupd_u, hupd_ta⟩ := State.symCounts_of_update_loanShr hloan hupd σ
    have hpos_a : 1 ≤ S_a.Ω.varUnsharedSymCount x σ := by
      change 1 ≤ Ω₃.varUnsharedSymCount x σ at hpos
      rw [hrewS_u x, hrew_u x, hupd_u x] at hpos
      exact hpos
    obtain ⟨htot_a, hother_a, habs_a⟩ := hu x σ hpos_a
    have hnf : ¬ S_a.Ω.FreshSym σ := fun hf => by
      have hz := (State.freshSym_iff_counts_zero S_a.Ω σ).mp hf |>.1 (.var x)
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
      simp only [EnvState.stepTo, State.pushAbs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB | rfl
      · exact hrewS_a (hrew_a (hupd_a habs_a)) B hB
      · simp [RegionAbs.containsSym, Val.containsSym, hfresh_no]
  | @absClearValue S_a A v pre suf hA _ hvals _ =>
    refine UnsharedSymUnique.of_env_eq_and_abs_sub hu (fun _ => rfl) ?_
    intro σ habs B' hB'
    simp only [EnvState.stepTo, State.updateAbsVals, List.mem_map] at hB'
    obtain ⟨B, hB, rfl⟩ := hB'
    by_cases hEq : B.absId == A.absId
    · have hA_no := habs A (List.mem_of_find?_eq_some hA)
      simp only [hEq, ↓reduceIte, RegionAbs.containsSym, List.any_eq_false, Bool.not_eq_true] at hA_no ⊢
      intro u hu'; apply hA_no u; rw [hvals]
      rcases List.mem_append.mp hu' with hp | hs
      · exact List.mem_append_left _ (List.mem_append_left _ hp)
      · exact List.mem_append_right _ hs
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte]; exact habs B hB
  | @absDeconstructPair S_a A v₀ v₁ pre suf hA hvals _ _ _ =>
    refine UnsharedSymUnique.of_env_eq_and_abs_sub hu (fun _ => rfl) ?_
    intro σ habs B' hB'
    simp only [EnvState.stepTo, State.updateAbsVals, List.mem_map] at hB'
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
  | @absDeconstructSum S_a A w v τ pre suf hA hw hvals _ _ =>
    refine UnsharedSymUnique.of_env_eq_and_abs_sub hu (fun _ => rfl) ?_
    intro σ habs B' hB'
    simp only [EnvState.stepTo, State.updateAbsVals, List.mem_map] at hB'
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
  | anonValue _ hclear _ =>
    exact hu.set_unnamed (Val.totalSymCount_eq_zero_of_isAnonClearable hclear)
  | @absPerm S_a A vals' hA hperm _ =>
    refine UnsharedSymUnique.of_env_eq_and_abs_sub hu (fun _ => rfl) ?_
    intro σ habs B' hB'
    dsimp only [EnvState.permAbsVals, EnvState.stepTo, State.updateAbsVals] at hB'
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
    by_cases hEq : B.absId == A.absId
    · have hA_no := habs A (List.mem_of_find?_eq_some hA)
      simp only [hEq, ↓reduceIte, RegionAbs.containsSym, List.any_eq_false, Bool.not_eq_true] at hA_no ⊢
      intro u hu'
      exact hA_no u (hperm.mem_iff.mpr hu')
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte]; exact habs B hB
  | @substLoan S_a ℓ_new ℓ_old _ _ =>
    intro x σ hpos
    have hunsh_eq : (S_a.Ω.substLoan ℓ_new ℓ_old).varUnsharedSymCount x σ = S_a.Ω.varUnsharedSymCount x σ := by
      simp only [State.varUnsharedSymCount, State.substLoan_apply]
      cases S_a.Ω (.var x) <;> simp [Val.unsharedSymCount_substLoan]
    change 1 ≤ (S_a.Ω.substLoan ℓ_new ℓ_old).varUnsharedSymCount x σ at hpos
    rw [hunsh_eq] at hpos
    obtain ⟨htot, hother, habs⟩ := hu x σ hpos
    refine ⟨?_, fun id hne => ?_, ?_⟩
    · simp only [State.idTotalSymCount, EnvState.stepTo, State.substLoan_apply] at htot ⊢
      cases hgx : S_a.Ω (.var x) with
      | none => simp [hgx] at htot
      | some vx => simp only [hgx] at htot ⊢; simpa [Val.totalSymCount_substLoan] using htot
    · simp only [State.idTotalSymCount, EnvState.stepTo, State.substLoan_apply]
      have hz := hother id hne
      simp only [State.idTotalSymCount] at hz
      cases hgid : S_a.Ω id with
      | none => rfl
      | some vid => simp only [hgid] at hz ⊢; simpa [Val.totalSymCount_substLoan] using hz
    · intro B' hB'
      simp only [EnvState.stepTo, State.substLoan, List.mem_map] at hB'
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

private theorem Hole.root_eq_id_of_rootIdent? {h : Hole} {id : Ident}
    (hr : h.rootIdent? = some id) : h.root = .id id := by
  induction h with
  | id id₀ => simp [Hole.rootIdent?, Hole.root] at hr ⊢; exact hr
  | abs _ _ => simp [Hole.rootIdent?] at hr
  | step _ _ ih => exact ih hr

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
    have hroot : h.root = .id (.var p.rootVar) :=
      Hole.root_eq_id_of_rootIdent? (hres.rootIdent?_of_ne_imm (by decide)).1
    have hnotShr : h.insideSharedValue = Bool.false :=
      hres.insideSharedValue_false_of_ne_imm (by decide)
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

theorem EvalOpEnv.eq_sym_and_freshSym_of_stripLoans_sym {m : SymMode} {S S' : EnvState}
    {op : Operand} {v : Val} {σ : SymId} {τ : Ty}
    (hu : UnsharedSymUnique S.Ω)
    (heval : EvalOpEnv m S op v S')
    (hsym : v.stripLoans = .sym σ τ) :
    v = .sym σ τ ∧ S'.FreshSym σ :=
  heval.toEvalOp.eq_sym_and_freshSym_of_stripLoans_sym hu hsym

private theorem Val.containsSymWithTy_false_of_isConcrete {v : Val}
    (hc : v.isConcrete = Bool.true) (σ : SymId) (τ : Ty) :
    v.containsSymWithTy σ τ = Bool.false := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl
  | sym _ _ => simp [Val.isConcrete] at hc
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    exact ih (by simpa [Val.isConcrete] using hc)
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isConcrete, Bool.and_eq_true] at hc
    simp [Val.containsSymWithTy, ih₀ hc.1, ih₁ hc.2]

private theorem EnvState.SemWF.of_isConcrete_wf {S : EnvState} (prog : HLLC.Prog)
    (hc : S.isConcrete) (hwf : S.WF) : S.SemWF prog where
  wf := hwf
  sym_wt σ τ hs := by
    rcases hs with ⟨id, v, hg, hcon⟩ | ⟨A, hA, _⟩
    · rw [Val.containsSymWithTy_false_of_isConcrete (hc.2 id v hg) σ τ] at hcon; cases hcon
    · rw [hc.1] at hA; cases hA
  abs_wt A hA := by rw [hc.1] at hA; cases hA

private inductive ImmShrBool (ρ : HLLCEnv) (b : Bool) : Val → Prop where
  | lit : ImmShrBool ρ b (.lit (.bool b))
  | sym {σ : SymId} (hρ : ρ.lookup? (symVar σ) = some (.lit (.bool b))) :
      ImmShrBool ρ b (.sym σ .bool)
  | loanShr {ℓ : Loan} {u : Val} (hu : ImmShrBool ρ b u) :
      ImmShrBool ρ b (.loanShr ℓ u)

private theorem ImmShrBool.of_plain_bool_evalVal {Ω : State} {ρ : HLLCEnv} {v : Val} {b : Bool}
    (hplain : v.isPlainVal = Bool.true) (hty : v.ty = .bool)
    (hev : EvalVal Ω ρ v (some (.lit (.bool b)))) :
    ImmShrBool ρ b v := by
  cases v with
  | lit l =>
    cases l <;> simp [Val.ty] at hty
    generalize hout : (some (HLLC.Val.lit (.bool b)) : Option HLLC.Val) = out at hev
    cases hev with | lit _ =>
      simp [evalLit] at hout; subst hout; exact .lit
  | sym σ τ =>
    simp only [Val.ty] at hty; subst hty
    generalize hout : (some (HLLC.Val.lit (.bool b)) : Option HLLC.Val) = out at hev
    cases hev with | sym _ _ => exact .sym hout.symm
  | pair _ _ | left _ _ | right _ _ => simp [Val.ty] at hty
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isPlainVal] at hplain

private theorem ImmShrBool.copyValEnv_of_isConcrete {S : EnvState} {b : Bool} {v : Val}
    (h : ImmShrBool S.ρ b v) (hc : v.isConcrete = Bool.true) :
    CopyValEnv .llbcPlus S v (.lit (.bool b)) S.ρ := by
  induction h with
  | lit => exact .scalar S (.bool b)
  | sym _ => simp [Val.isConcrete] at hc
  | loanShr _ ih => exact .sharedLoan (ih (by simpa [Val.isConcrete] using hc))

private theorem CopyValEnv.sym_bool_inv {S : EnvState} {p : Place} {v : Val} {σ : SymId} {ρ' : HLLCEnv}
    (hSem : S.SemWF []) (hread : ReadPlace S.Ω .imm p v)
    (hcopy : CopyValEnv .llbcSharp S v (.sym σ .bool) ρ') :
    ∃ b : Bool, S.FreshSym σ ∧ ρ' = S.ρ.set (symVar σ) (.lit (.bool b)) ∧ ImmShrBool S.ρ b v := by
  have haux : ∀ {S₀ : EnvState} {u w : Val} {ρ₀' : HLLCEnv},
      CopyValEnv .llbcSharp S₀ u w ρ₀' → S₀ = S → w = .sym σ .bool →
      (∀ σ₀, u.containsSymWithTy σ₀ .bool = Bool.true → S.Ω.containsSymWithTy σ₀ .bool) →
      ∃ b : Bool, S₀.FreshSym σ ∧ ρ₀' = S₀.ρ.set (symVar σ) (.lit (.bool b)) ∧ ImmShrBool S₀.ρ b u := by
    intro S₀ u w ρ₀' hc hS₀ hw hcon
    induction hc with
    | scalar _ _ | sharedBorrow _ _ _ | sumLeft _ _ | sumRight _ _ | pair _ _ _ _ _ => cases hw
    | sharedLoan _ ih =>
      obtain ⟨b, hf, hρ, hi⟩ := ih hS₀ hw (fun σ₀ hs => hcon σ₀ (by simpa [Val.containsSymWithTy] using hs))
      exact ⟨b, hf, hρ, .loanShr hi⟩
    | @sym _ σ₀ σ' τ hv _ hfresh hlook_ρ =>
      subst hS₀; injection hw with hσ hτ; subst hσ hτ
      obtain ⟨hv', hlook', hvt⟩ := hSem.sym_wt σ₀ .bool (hcon σ₀ (by simp [Val.containsSymWithTy]))
      rw [hlook_ρ] at hlook'; injection hlook' with heq; subst heq
      cases hvt with | litBool b => exact ⟨b, hfresh, rfl, .sym hlook_ρ⟩
  cases hread with | mk _ hlook _ =>
    exact haux hcopy rfl rfl (fun σ₀ hs => State.containsSymWithTy_of_lookup hlook hs)

private inductive ImmValRelEnv (R : Loan → Loan → Prop) (S_a S_b : EnvState) : Val → Val → Prop where
  | lit (l : Lit) : ImmValRelEnv R S_a S_b (.lit l) (.lit l)
  | bot (τ : Ty) (v_a : Val) (hsz : v_a.sizeof = τ.sizeof) :
      ImmValRelEnv R S_a S_b v_a (.bot τ)
  | loanMut (ℓ : Loan) (τ : Ty) (v_a : Val) (hsz : v_a.sizeof = τ.sizeof) :
      ImmValRelEnv R S_a S_b v_a (.loanMut ℓ τ)
  | sym_eq (σ : SymId) (τ : Ty)
      (hρ : S_a.ρ.lookup? (symVar σ) = S_b.ρ.lookup? (symVar σ)) :
      ImmValRelEnv R S_a S_b (.sym σ τ) (.sym σ τ)
  | sym_eval (σ : SymId) (τ : Ty) (v_a : Val) {hv : HLLC.Val}
      (hplain : v_a.isPlainVal = Bool.true)
      (hsz : v_a.sizeof = τ.sizeof)
      (hty : v_a.ty = τ)
      (hρ : S_b.ρ.lookup? (symVar σ) = some hv)
      (heval : EvalVal S_a.Ω S_a.ρ v_a (some hv)) :
      ImmValRelEnv R S_a S_b v_a (.sym σ τ)
  | ignored (τ : Ty) (v_a : Val) (hsz : v_a.sizeof = τ.sizeof) :
      ImmValRelEnv R S_a S_b v_a (.ignored τ)
  | borrowRes (ℓ_a ℓ_b : Loan) {τ_a τ_b : Ty} :
      ImmValRelEnv R S_a S_b (.borrowRes ℓ_a τ_a) (.borrowRes ℓ_b τ_b)
  | pair {v₀_a v₁_a v₀_b v₁_b : Val}
      (h₀ : ImmValRelEnv R S_a S_b v₀_a v₀_b)
      (h₁ : ImmValRelEnv R S_a S_b v₁_a v₁_b) :
      ImmValRelEnv R S_a S_b (.pair v₀_a v₁_a) (.pair v₀_b v₁_b)
  | left {v_a v_b : Val} (τ₁ : Ty) (h : ImmValRelEnv R S_a S_b v_a v_b) :
      ImmValRelEnv R S_a S_b (.left v_a τ₁) (.left v_b τ₁)
  | right {v_a v_b : Val} (τ₀ : Ty) (h : ImmValRelEnv R S_a S_b v_a v_b) :
      ImmValRelEnv R S_a S_b (.right v_a τ₀) (.right v_b τ₀)
  | borrowMut {ℓ_a ℓ_b : Loan} {v_a v_b : Val} (h : ImmValRelEnv R S_a S_b v_a v_b) :
      ImmValRelEnv R S_a S_b (.borrowMut ℓ_a v_a) (.borrowMut ℓ_b v_b)
  | loanShr_l {ℓ_a : Loan} {v_a v_b : Val} (h : ImmValRelEnv R S_a S_b v_a v_b) :
      ImmValRelEnv R S_a S_b (.loanShr ℓ_a v_a) v_b
  | loanShr_r {ℓ_b : Loan} {v_a v_b : Val} (h : ImmValRelEnv R S_a S_b v_a v_b) :
      ImmValRelEnv R S_a S_b v_a (.loanShr ℓ_b v_b)
  | borrowShr {ℓ_a ℓ_b : Loan} {τ_a τ_b : Ty} (hloan : R ℓ_a ℓ_b) :
      ImmValRelEnv R S_a S_b (.borrowShr ℓ_a τ_a) (.borrowShr ℓ_b τ_b)

private theorem ImmValRelEnv.sizeof_eq {R : Loan → Loan → Prop} {S_a S_b : EnvState} {v_a v_b : Val}
    (h : ImmValRelEnv R S_a S_b v_a v_b) : v_a.sizeof = v_b.sizeof := by
  induction h with
  | lit _ | sym_eq _ _ _ | borrowRes _ _ | borrowMut _ _ | borrowShr _ => rfl
  | bot _ _ hsz | loanMut _ _ _ hsz | sym_eval _ _ _ _ hsz _ _ _ | ignored _ _ hsz => exact hsz
  | pair _ _ ih₀ ih₁ => simp [Val.sizeof, ih₀, ih₁]
  | left _ _ ih | right _ _ ih => simp [Val.sizeof, ih]
  | loanShr_l _ ih | loanShr_r _ ih => exact ih

private theorem ImmValRelEnv.immShrBool {R : Loan → Loan → Prop} {S_a S_b : EnvState}
    {v_a v_b : Val} {b : Bool}
    (h : ImmValRelEnv R S_a S_b v_a v_b) (hb : ImmShrBool S_b.ρ b v_b) :
    ImmShrBool S_a.ρ b v_a := by
  induction h with
  | lit _ => cases hb; exact .lit
  | sym_eq _ _ hρ =>
    cases hb with | sym hlk => exact .sym (hρ.trans hlk)
  | sym_eval _ _ _ hplain _ hty hρ heval =>
    cases hb with | sym hlk =>
      rw [hρ] at hlk; injection hlk with heq; subst heq
      exact ImmShrBool.of_plain_bool_evalVal hplain hty heval
  | bot _ _ _ | loanMut _ _ _ _ | ignored _ _ _ | borrowRes _ _
  | pair _ _ _ _ | left _ _ _ | right _ _ _ | borrowMut _ _ | borrowShr _ => cases hb
  | loanShr_l _ ih => exact .loanShr (ih hb)
  | loanShr_r _ ih => cases hb with | loanShr hu => exact ih hu

private theorem ImmValRelEnv.refl_of_borrow_sym {R : Loan → Loan → Prop} {S_a S_b : EnvState} {v : Val}
    (hR : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → R ℓ ℓ)
    (hsym : ∀ σ, v.containsSym σ = Bool.true → S_a.ρ.lookup? (symVar σ) = S_b.ρ.lookup? (symVar σ)) :
    ImmValRelEnv R S_a S_b v v := by
  induction v with
  | lit l => exact .lit l
  | bot τ => exact .bot τ (.bot τ) rfl
  | loanMut ℓ τ => exact .loanMut ℓ τ (.loanMut ℓ τ) rfl
  | sym σ τ => exact .sym_eq σ τ (hsym σ (by simp [Val.containsSym]))
  | ignored τ => exact .ignored τ (.ignored τ) rfl
  | borrowRes ℓ _ => exact .borrowRes ℓ ℓ
  | borrowShr ℓ _ => exact .borrowShr (hR ℓ (by simp [Val.containsBorrowShrRes]))
  | pair v₀ v₁ ih₀ ih₁ =>
    exact .pair
      (ih₀ (fun ℓ h => hR ℓ (by simp [Val.containsBorrowShrRes, h]))
           (fun σ h => hsym σ (by simp [Val.containsSym, h])))
      (ih₁ (fun ℓ h => hR ℓ (by simp [Val.containsBorrowShrRes, h]))
           (fun σ h => hsym σ (by simp [Val.containsSym, h])))
  | left _ τ₁ ih =>
    exact .left τ₁ (ih (fun ℓ h => hR ℓ (by simpa [Val.containsBorrowShrRes] using h))
      (fun σ h => hsym σ (by simpa [Val.containsSym] using h)))
  | right _ τ₀ ih =>
    exact .right τ₀ (ih (fun ℓ h => hR ℓ (by simpa [Val.containsBorrowShrRes] using h))
      (fun σ h => hsym σ (by simpa [Val.containsSym] using h)))
  | borrowMut _ _ ih =>
    exact .borrowMut (ih (fun ℓ h => hR ℓ (by simpa [Val.containsBorrowShrRes] using h))
      (fun σ h => hsym σ (by simpa [Val.containsSym] using h)))
  | loanShr _ _ ih =>
    exact .loanShr_l (.loanShr_r (ih (fun ℓ h => hR ℓ (by simpa [Val.containsBorrowShrRes] using h))
      (fun σ h => hsym σ (by simpa [Val.containsSym] using h))))

private theorem exists_hole_of_findSharedLoan? {Ω : State} {ℓ : Loan} {w : Val}
    {h₀ : Hole} {z : Val} (hlook : Ω.lookup h₀ = some z) (hf : z.findSharedLoan? ℓ = some w) :
    ∃ h, Ω.lookup h = some (.loanShr ℓ w) := by
  induction z generalizing h₀ with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.findSharedLoan?] at hf
  | left _ _ ih =>
    exact ih (h₀ := .step h₀ .left) (by simp [State.lookup, hlook]) (by simpa [Val.findSharedLoan?] using hf)
  | right _ _ ih =>
    exact ih (h₀ := .step h₀ .right) (by simp [State.lookup, hlook]) (by simpa [Val.findSharedLoan?] using hf)
  | borrowMut _ _ ih =>
    exact ih (h₀ := .step h₀ .borrowMut) (by simp [State.lookup, hlook]) (by simpa [Val.findSharedLoan?] using hf)
  | pair a b iha ihb =>
    simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hf
    cases hfa : a.findSharedLoan? ℓ with
    | some _ => rw [hfa] at hf; cases hf; exact iha (h₀ := .step h₀ .fst) (by simp [State.lookup, hlook]) hfa
    | none => rw [hfa] at hf; exact ihb (h₀ := .step h₀ .snd) (by simp [State.lookup, hlook]) hf
  | loanShr ℓ' u ih =>
    simp only [Val.findSharedLoan?] at hf
    by_cases hℓ : ℓ' == ℓ
    · simp only [hℓ, ↓reduceIte, Option.some.injEq] at hf; subst hf
      exact ⟨h₀, eq_of_beq hℓ ▸ hlook⟩
    · simp only [hℓ] at hf
      exact ih (h₀ := .step h₀ .loanShr) (by simp [State.lookup, hlook]) hf

private theorem State.exists_lookup_of_findSharedLoanVal? {Ω : State} {ℓ : Loan} {w : Val}
    (hall : Ω.AllUniqueAbs) (hamo : AtMostOneOf (Val.countLoanShr ℓ) Ω)
    (hfind : Ω.findSharedLoanVal? ℓ = some w) :
    ∃ h, Ω.lookup h = some (.loanShr ℓ w) := by
  rcases (State.findSharedLoanVal?_eq_some_iff hamo).mp hfind with ⟨id, z, hg, hf⟩ | ⟨A, hA, z, hz, hf⟩
  · exact exists_hole_of_findSharedLoan? (h₀ := .id id) hg hf
  · have his : (Ω.findAbs? A.absId).isSome = Bool.true :=
      List.find?_isSome.mpr ⟨A, hA, beq_self_eq_true _⟩
    obtain ⟨B, hB⟩ := Option.isSome_iff_exists.mp his
    have hBA := eq_of_find?_of_countP_le_one hB (hall.uniqueAbsAt A.absId) hA (beq_self_eq_true _)
    subst hBA
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hz
    exact exists_hole_of_findSharedLoan? (h₀ := .abs A.absId idx)
      (by simp [State.lookup, hB, List.getElem?_eq_getElem hidx]) hf

private def StateImmStepEnv (R : Loan → Loan → Prop) (S_a S_b : EnvState) : Prop :=
  (∀ (x : Var) (v_b : Val), S_b.Ω (.var x) = some v_b →
    ∃ v_a : Val, S_a.Ω (.var x) = some v_a ∧ ImmValRelEnv R S_a S_b v_a v_b) ∧
  (∀ {ℓ_a ℓ_b : Loan} {w_b : Val},
    R ℓ_a ℓ_b → S_b.Ω.findSharedLoanVal? ℓ_b = some w_b →
    ∃ w_a : Val, S_a.Ω.findSharedLoanVal? ℓ_a = some w_a ∧ ImmValRelEnv R S_a S_b w_a w_b)

private theorem ResolvePlaceIn.peel_immValRelEnv {R : Loan → Loan → Prop} {S_a S_b : EnvState}
    {p : Place} {h_a : Hole} {w_a w_b : Val}
    (hp_a : ResolvePlaceIn S_a.Ω .imm p h_a) (hlook_a : S_a.Ω.lookup h_a = some w_a)
    (hrel : ImmValRelEnv R S_a S_b w_a w_b) :
    ∃ h_a' w_a', ResolvePlaceIn S_a.Ω .imm p h_a' ∧ S_a.Ω.lookup h_a' = some w_a' ∧
      ImmValRelEnv R S_a S_b w_a' w_b ∧
      (∀ v₀_b v₁_b, w_b = .pair v₀_b v₁_b → ∃ v₀_a v₁_a, w_a' = .pair v₀_a v₁_a ∧
        ImmValRelEnv R S_a S_b v₀_a v₀_b ∧ ImmValRelEnv R S_a S_b v₁_a v₁_b) ∧
      (∀ v₀_b τ₁, w_b = .left v₀_b τ₁ → ∃ v₀_a, w_a' = .left v₀_a τ₁ ∧ ImmValRelEnv R S_a S_b v₀_a v₀_b) ∧
      (∀ v₀_b τ₀, w_b = .right v₀_b τ₀ → ∃ v₀_a, w_a' = .right v₀_a τ₀ ∧ ImmValRelEnv R S_a S_b v₀_a v₀_b) ∧
      (∀ ℓ_b v₀_b, w_b = .borrowMut ℓ_b v₀_b → ∃ ℓ_a v₀_a, w_a' = .borrowMut ℓ_a v₀_a ∧ ImmValRelEnv R S_a S_b v₀_a v₀_b) ∧
      (∀ ℓ_b τ_b, w_b = .borrowShr ℓ_b τ_b → ∃ ℓ_a τ_a, w_a' = .borrowShr ℓ_a τ_a ∧ R ℓ_a ℓ_b) ∧
      (∀ ℓ_b v₀_b, w_b = .loanShr ℓ_b v₀_b → ImmValRelEnv R S_a S_b w_a' v₀_b) := by
  induction hrel generalizing h_a with
  | loanShr_l _ ih => exact ih (.sharedLoan hp_a hlook_a) (by simp [State.lookup, hlook_a])
  | lit l => exact ⟨h_a, _, hp_a, hlook_a, .lit l, by simp, by simp, by simp, by simp, by simp, by simp⟩
  | bot τ v_a hsz => exact ⟨h_a, _, hp_a, hlook_a, .bot τ v_a hsz, by simp, by simp, by simp, by simp, by simp, by simp⟩
  | loanMut ℓ τ v_a hsz => exact ⟨h_a, _, hp_a, hlook_a, .loanMut ℓ τ v_a hsz, by simp, by simp, by simp, by simp, by simp, by simp⟩
  | sym_eq σ τ hρ => exact ⟨h_a, _, hp_a, hlook_a, .sym_eq σ τ hρ, by simp, by simp, by simp, by simp, by simp, by simp⟩
  | sym_eval σ τ v_a hp hs ht hρ he => exact ⟨h_a, _, hp_a, hlook_a, .sym_eval σ τ v_a hp hs ht hρ he, by simp, by simp, by simp, by simp, by simp, by simp⟩
  | ignored τ v_a hsz => exact ⟨h_a, _, hp_a, hlook_a, .ignored τ v_a hsz, by simp, by simp, by simp, by simp, by simp, by simp⟩
  | borrowRes ℓ_a ℓ_b => exact ⟨h_a, _, hp_a, hlook_a, .borrowRes ℓ_a ℓ_b, by simp, by simp, by simp, by simp, by simp, by simp⟩
  | pair h₀ h₁ =>
    refine ⟨h_a, _, hp_a, hlook_a, .pair h₀ h₁, ?_, by simp, by simp, by simp, by simp, by simp⟩
    rintro _ _ ⟨rfl, rfl⟩; exact ⟨_, _, rfl, h₀, h₁⟩
  | left τ₁ h₀ =>
    refine ⟨h_a, _, hp_a, hlook_a, .left τ₁ h₀, by simp, ?_, by simp, by simp, by simp, by simp⟩
    rintro _ _ ⟨rfl, rfl⟩; exact ⟨_, rfl, h₀⟩
  | right τ₀ h₀ =>
    refine ⟨h_a, _, hp_a, hlook_a, .right τ₀ h₀, by simp, by simp, ?_, by simp, by simp, by simp⟩
    rintro _ _ ⟨rfl, rfl⟩; exact ⟨_, rfl, h₀⟩
  | borrowMut h₀ =>
    refine ⟨h_a, _, hp_a, hlook_a, .borrowMut h₀, by simp, by simp, by simp, ?_, by simp, by simp⟩
    rintro _ _ ⟨rfl, rfl⟩; exact ⟨_, _, rfl, h₀⟩
  | borrowShr hloan =>
    refine ⟨h_a, _, hp_a, hlook_a, .borrowShr hloan, by simp, by simp, by simp, by simp, ?_, by simp⟩
    rintro _ _ ⟨rfl, rfl⟩; exact ⟨_, _, rfl, hloan⟩
  | loanShr_r h₀ =>
    refine ⟨h_a, _, hp_a, hlook_a, .loanShr_r h₀, by simp, by simp, by simp, by simp, by simp, ?_⟩
    rintro _ _ ⟨rfl, rfl⟩; exact h₀

private theorem ResolvePlace.of_stateImmStepEnv {R : Loan → Loan → Prop} {S_a S_b : EnvState}
    (hS_a : S_a.WF) (hS_b : S_b.WF)
    (hstep : StateImmStepEnv R S_a S_b)
    {p : Place} {h_b : Hole} {v_b : Val}
    (hres_b : ResolvePlace S_b.Ω .imm p h_b) (hlook_b : S_b.Ω.lookup h_b = some v_b) :
    ∃ h_a v_a, ResolvePlace S_a.Ω .imm p h_a ∧ S_a.Ω.lookup h_a = some v_a ∧
      ImmValRelEnv R S_a S_b v_a v_b := by
  refine @ResolvePlace.rec S_b.Ω
    (fun k p h_b _ => k = .imm → ∀ v_b, S_b.Ω.lookup h_b = some v_b →
      ∃ h_a v_a, ResolvePlace S_a.Ω .imm p h_a ∧ S_a.Ω.lookup h_a = some v_a ∧ ImmValRelEnv R S_a S_b v_a v_b)
    (fun k p h_b _ => k = .imm → ∀ v_b, S_b.Ω.lookup h_b = some v_b →
      ∃ h_a v_a, ResolvePlaceIn S_a.Ω .imm p h_a ∧ S_a.Ω.lookup h_a = some v_a ∧ ImmValRelEnv R S_a S_b v_a v_b)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ .imm p h_b hres_b rfl v_b hlook_b
  · intro _ x _ _ _ v_b hl
    obtain ⟨v_a, hx_a, hrel⟩ := hstep.1 x v_b hl
    exact ⟨.id (.var x), v_a, .base (by simp [State.inDom, hx_a]), hx_a, hrel⟩
  · intro k p₀ h₀_b v₀_b v₁_b _ hl₀ ih hk v_b hl; subst hk
    simp only [State.lookup, hl₀, Option.some.injEq] at hl; subst hl
    obtain ⟨h₀_a, w_a, hp₀_a, hl₀_a, hrel₀⟩ := ih rfl _ hl₀
    obtain ⟨h₀_a', w_a', hp₀_a', hl₀_a', _, hpair, _⟩ := ResolvePlaceIn.peel_immValRelEnv hp₀_a hl₀_a hrel₀
    obtain ⟨v₀_a, v₁_a, rfl, hrel_v₀, _⟩ := hpair v₀_b v₁_b rfl
    exact ⟨.step h₀_a' .fst, v₀_a, .projPairFst hp₀_a' hl₀_a', by simp [State.lookup, hl₀_a'], hrel_v₀⟩
  · intro k p₀ h₀_b v₀_b v₁_b _ hl₀ hfst ih hk v_b hl; subst hk
    simp only [State.lookup, hl₀, Option.some.injEq] at hl; subst hl
    obtain ⟨h₀_a, w_a, hp₀_a, hl₀_a, hrel₀⟩ := ih rfl _ hl₀
    obtain ⟨h₀_a', w_a', hp₀_a', hl₀_a', _, hpair, _⟩ := ResolvePlaceIn.peel_immValRelEnv hp₀_a hl₀_a hrel₀
    obtain ⟨v₀_a, v₁_a, rfl, hrel_v₀, hrel_v₁⟩ := hpair v₀_b v₁_b rfl
    exact ⟨.step h₀_a' .snd, v₁_a, .projPairSnd hp₀_a' hl₀_a' (hrel_v₀.sizeof_eq.trans hfst),
      by simp [State.lookup, hl₀_a'], hrel_v₁⟩
  · intro k p₀ h₀_b v₀_b τ₁ _ hl₀ ih hk v_b hl; subst hk
    simp only [State.lookup, hl₀, Option.some.injEq] at hl; subst hl
    obtain ⟨h₀_a, w_a, hp₀_a, hl₀_a, hrel₀⟩ := ih rfl _ hl₀
    obtain ⟨h₀_a', w_a', hp₀_a', hl₀_a', _, _, hleft, _⟩ := ResolvePlaceIn.peel_immValRelEnv hp₀_a hl₀_a hrel₀
    obtain ⟨v₀_a, rfl, hrel_v₀⟩ := hleft v₀_b τ₁ rfl
    exact ⟨.step h₀_a' .left, v₀_a, .projSumLeft hp₀_a' hl₀_a', by simp [State.lookup, hl₀_a'], hrel_v₀⟩
  · intro k p₀ h₀_b v₀_b τ₀ _ hl₀ ih hk v_b hl; subst hk
    simp only [State.lookup, hl₀, Option.some.injEq] at hl; subst hl
    obtain ⟨h₀_a, w_a, hp₀_a, hl₀_a, hrel₀⟩ := ih rfl _ hl₀
    obtain ⟨h₀_a', w_a', hp₀_a', hl₀_a', _, _, _, hright, _⟩ := ResolvePlaceIn.peel_immValRelEnv hp₀_a hl₀_a hrel₀
    obtain ⟨v₀_a, rfl, hrel_v₀⟩ := hright v₀_b τ₀ rfl
    exact ⟨.step h₀_a' .right, v₀_a, .projSumRight hp₀_a' hl₀_a', by simp [State.lookup, hl₀_a'], hrel_v₀⟩
  · intro k p₀ h₀_b ℓ_b v₀_b _ _ hl₀ ih hk v_b hl; subst hk
    simp only [State.lookup, hl₀, Option.some.injEq] at hl; subst hl
    obtain ⟨h₀_a, w_a, hp₀_a, hl₀_a, hrel₀⟩ := ih rfl _ hl₀
    obtain ⟨h₀_a', w_a', hp₀_a', hl₀_a', _, _, _, _, hbm, _⟩ := ResolvePlaceIn.peel_immValRelEnv hp₀_a hl₀_a hrel₀
    obtain ⟨ℓ_a, v₀_a, rfl, hrel_v₀⟩ := hbm ℓ_b v₀_b rfl
    exact ⟨.step h₀_a' .borrowMut, v₀_a, .derefMutBorrow (.inl rfl) hp₀_a' hl₀_a',
      by simp [State.lookup, hl₀_a'], hrel_v₀⟩
  · intro p₀ h₀_b h_loan_b ℓ_b τ_b w_b _ hl₀ hloan_b ih _ v_b hl
    rw [hloan_b] at hl; injection hl with heq; subst heq
    obtain ⟨h₀_a, w_a, hp₀_a, hl₀_a, hrel₀⟩ := ih rfl _ hl₀
    obtain ⟨h₀_a', w_a', hp₀_a', hl₀_a', _, _, _, _, _, hbs, _⟩ := ResolvePlaceIn.peel_immValRelEnv hp₀_a hl₀_a hrel₀
    obtain ⟨ℓ_a, τ_a, rfl, hR⟩ := hbs ℓ_b τ_b rfl
    have hf_b := State.findSharedLoanVal?_of_lookup_loanShr (hS_b.uniqueLoanShr ℓ_b) hloan_b
      (hS_b.wf_Ω.allUniqueAbs.uniqueAbsIn h_loan_b)
    obtain ⟨u_a, hf_a, hrel_u⟩ := hstep.2 hR hf_b
    obtain ⟨h_loan_a, hloan_a⟩ := State.exists_lookup_of_findSharedLoanVal? hS_a.wf_Ω.allUniqueAbs
      (hS_a.uniqueLoanShr ℓ_a) hf_a
    exact ⟨h_loan_a, .loanShr ℓ_a u_a, .derefSharedBorrow hp₀_a' hl₀_a' hloan_a, hloan_a,
      .loanShr_l (.loanShr_r hrel_u)⟩
  · intro k p₀ h₀_b _ ih hk v_b hl
    obtain ⟨h_a, v_a, hres_a, hl_a, hrel⟩ := ih hk v_b hl
    exact ⟨h_a, v_a, .sub hres_a, hl_a, hrel⟩
  · intro p₀ h₀_b ℓ_b v₀_b _ hl₀ ih _ v_b hl
    simp only [State.lookup, hl₀, Option.some.injEq] at hl; subst hl
    obtain ⟨h₀_a, w_a, hp₀_a, hl₀_a, hrel₀⟩ := ih rfl _ hl₀
    obtain ⟨h₀_a', w_a', hp₀_a', hl₀_a', _, _, _, _, _, _, hls⟩ := ResolvePlaceIn.peel_immValRelEnv hp₀_a hl₀_a hrel₀
    exact ⟨h₀_a', w_a', hp₀_a', hl₀_a', hls ℓ_b v₀_b rfl⟩

private def ImmReadBool (S : EnvState) (p : Place) (b : Bool) : Prop :=
  ∃ v : Val, ReadPlace S.Ω .imm p v ∧ ImmShrBool S.ρ b v

private theorem ImmReadBool.of_stateImmStepEnv {R : Loan → Loan → Prop} {S_a S_b : EnvState}
    {p : Place} {b : Bool} (hS_a : S_a.WF) (hS_b : S_b.WF)
    (hstep : StateImmStepEnv R S_a S_b) (hr : ImmReadBool S_b p b) :
    ImmReadBool S_a p b := by
  obtain ⟨v_b, ⟨hres_b, hlook_b, hsize_b⟩, hb⟩ := hr
  obtain ⟨h_a, v_a, hres_a, hlook_a, hrel⟩ := ResolvePlace.of_stateImmStepEnv hS_a hS_b hstep hres_b hlook_b
  exact ⟨v_a, ⟨hres_a, hlook_a, hrel.sizeof_eq.trans hsize_b⟩, hrel.immShrBool hb⟩

private inductive ValHoleUpd (u_a u_b : Val) : Val → Val → Prop where
  | here : ValHoleUpd u_a u_b u_a u_b
  | pair_l {a₁ a₂ : Val} (b : Val) (h : ValHoleUpd u_a u_b a₁ a₂) :
      ValHoleUpd u_a u_b (.pair a₁ b) (.pair a₂ b)
  | pair_r (a : Val) {b₁ b₂ : Val} (h : ValHoleUpd u_a u_b b₁ b₂) :
      ValHoleUpd u_a u_b (.pair a b₁) (.pair a b₂)
  | left {v₁ v₂ : Val} (τ : Ty) (h : ValHoleUpd u_a u_b v₁ v₂) :
      ValHoleUpd u_a u_b (.left v₁ τ) (.left v₂ τ)
  | right {v₁ v₂ : Val} (τ : Ty) (h : ValHoleUpd u_a u_b v₁ v₂) :
      ValHoleUpd u_a u_b (.right v₁ τ) (.right v₂ τ)
  | borrowMut (ℓ : Loan) {v₁ v₂ : Val} (h : ValHoleUpd u_a u_b v₁ v₂) :
      ValHoleUpd u_a u_b (.borrowMut ℓ v₁) (.borrowMut ℓ v₂)
  | loanShr (ℓ : Loan) {v₁ v₂ : Val} (h : ValHoleUpd u_a u_b v₁ v₂) :
      ValHoleUpd u_a u_b (.loanShr ℓ v₁) (.loanShr ℓ v₂)

private theorem ValHoleUpd.immValRelEnv {R : Loan → Loan → Prop} {S_a S_b : EnvState}
    {u_a u_b r_a r_b : Val}
    (hupd : ValHoleUpd u_a u_b r_a r_b)
    (hu : ImmValRelEnv R S_a S_b u_a u_b)
    (hR : ∀ ℓ, r_a.containsBorrowShrRes ℓ = Bool.true → R ℓ ℓ)
    (hsym : ∀ σ, r_a.containsSym σ = Bool.true → S_a.ρ.lookup? (symVar σ) = S_b.ρ.lookup? (symVar σ)) :
    ImmValRelEnv R S_a S_b r_a r_b := by
  induction hupd with
  | here => exact hu
  | pair_l b _ ih =>
    exact .pair
      (ih (fun ℓ h => hR ℓ (by simp [Val.containsBorrowShrRes, h]))
          (fun σ h => hsym σ (by simp [Val.containsSym, h])))
      (ImmValRelEnv.refl_of_borrow_sym
          (fun ℓ h => hR ℓ (by simp [Val.containsBorrowShrRes, h]))
          (fun σ h => hsym σ (by simp [Val.containsSym, h])))
  | pair_r a _ ih =>
    exact .pair
      (ImmValRelEnv.refl_of_borrow_sym
          (fun ℓ h => hR ℓ (by simp [Val.containsBorrowShrRes, h]))
          (fun σ h => hsym σ (by simp [Val.containsSym, h])))
      (ih (fun ℓ h => hR ℓ (by simp [Val.containsBorrowShrRes, h]))
          (fun σ h => hsym σ (by simp [Val.containsSym, h])))
  | left τ _ ih =>
    exact .left τ (ih (fun ℓ h => hR ℓ (by simpa [Val.containsBorrowShrRes] using h))
      (fun σ h => hsym σ (by simpa [Val.containsSym] using h)))
  | right τ _ ih =>
    exact .right τ (ih (fun ℓ h => hR ℓ (by simpa [Val.containsBorrowShrRes] using h))
      (fun σ h => hsym σ (by simpa [Val.containsSym] using h)))
  | borrowMut _ _ ih =>
    exact .borrowMut (ih (fun ℓ h => hR ℓ (by simpa [Val.containsBorrowShrRes] using h))
      (fun σ h => hsym σ (by simpa [Val.containsSym] using h)))
  | loanShr _ _ ih =>
    exact .loanShr_l (.loanShr_r (ih (fun ℓ h => hR ℓ (by simpa [Val.containsBorrowShrRes] using h))
      (fun σ h => hsym σ (by simpa [Val.containsSym] using h))))

private theorem Val.containsBorrowShrRes_of_findSharedLoan? {v w : Val} {ℓ ℓ' : Loan}
    (hf : v.findSharedLoan? ℓ = some w) (hc : w.containsBorrowShrRes ℓ' = Bool.true) :
    v.containsBorrowShrRes ℓ' = Bool.true := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.findSharedLoan?] at hf
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    simpa [Val.containsBorrowShrRes] using ih (by simpa [Val.findSharedLoan?] using hf)
  | pair a b iha ihb =>
    simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hf
    cases hfa : a.findSharedLoan? ℓ with
    | some _ => rw [hfa] at hf; cases hf; simp [Val.containsBorrowShrRes, iha hfa]
    | none => rw [hfa] at hf; simp [Val.containsBorrowShrRes, ihb hf]
  | loanShr ℓ₀ u ih =>
    simp only [Val.findSharedLoan?] at hf
    by_cases hℓ : ℓ₀ == ℓ
    · simp only [hℓ, ↓reduceIte, Option.some.injEq] at hf; subst hf
      simpa [Val.containsBorrowShrRes] using hc
    · simp only [hℓ] at hf; simpa [Val.containsBorrowShrRes] using ih hf

private theorem ValHoleUpd.findSharedLoan?_pullback {R : Loan → Loan → Prop} {S_a S_b : EnvState}
    {u_a u_b r_a r_b w_b : Val} {ℓ : Loan}
    (hupd : ValHoleUpd u_a u_b r_a r_b)
    (hu : ImmValRelEnv R S_a S_b u_a u_b)
    (hR : ∀ ℓ', r_a.containsBorrowShrRes ℓ' = Bool.true → R ℓ' ℓ')
    (hsym : ∀ σ, r_a.containsSym σ = Bool.true → S_a.ρ.lookup? (symVar σ) = S_b.ρ.lookup? (symVar σ))
    (hle : r_a.countLoanShr ℓ ≤ 1)
    (hleaf : ∀ z_b, u_b.findSharedLoan? ℓ = some z_b →
      ∃ w_a, S_a.Ω.findSharedLoanVal? ℓ = some w_a ∧ ImmValRelEnv R S_a S_b w_a z_b)
    (hfb : r_b.findSharedLoan? ℓ = some w_b) :
    (∃ w_a, r_a.findSharedLoan? ℓ = some w_a ∧ ImmValRelEnv R S_a S_b w_a w_b) ∨
    (∃ w_a, S_a.Ω.findSharedLoanVal? ℓ = some w_a ∧ ImmValRelEnv R S_a S_b w_a w_b) := by
  induction hupd generalizing w_b with
  | here => exact .inr (hleaf w_b hfb)
  | @pair_l a₁ a₂ b h₀ ih =>
    simp only [Val.countLoanShr] at hle
    simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hfb
    cases hfa₂ : a₂.findSharedLoan? ℓ with
    | some z_b =>
      rw [hfa₂] at hfb; injection hfb with he; subst he
      rcases ih (fun ℓ' h => hR ℓ' (by simp [Val.containsBorrowShrRes, h]))
          (fun σ h => hsym σ (by simp [Val.containsSym, h])) (by omega) hfa₂ with
        ⟨w_a, hfa₁, hrel⟩ | hglobal
      · exact .inl ⟨w_a, by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hfa₁], hrel⟩
      · exact .inr hglobal
    | none =>
      rw [hfa₂] at hfb; dsimp only [Option.orElse] at hfb
      have hb_pos := Val.countLoanShr_pos_of_findSharedLoan? hfb
      have hfa₁ := Val.findSharedLoan?_eq_none_iff.mpr (show a₁.countLoanShr ℓ = 0 by omega)
      refine .inl ⟨w_b, by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hfa₁, hfb], ?_⟩
      exact ImmValRelEnv.refl_of_borrow_sym
        (fun ℓ' h => hR ℓ' (by simp [Val.containsBorrowShrRes, Val.containsBorrowShrRes_of_findSharedLoan? hfb h]))
        (fun σ h => hsym σ (by simp [Val.containsSym, Val.containsSym_of_findSharedLoan? hfb h]))
  | @pair_r a b₁ b₂ h₀ ih =>
    simp only [Val.countLoanShr] at hle
    simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hfb
    cases hfa : a.findSharedLoan? ℓ with
    | some z_a =>
      rw [hfa] at hfb; injection hfb with he; subst he
      refine .inl ⟨z_a, by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hfa], ?_⟩
      exact ImmValRelEnv.refl_of_borrow_sym
        (fun ℓ' h => hR ℓ' (by simp [Val.containsBorrowShrRes, Val.containsBorrowShrRes_of_findSharedLoan? hfa h]))
        (fun σ h => hsym σ (by simp [Val.containsSym, Val.containsSym_of_findSharedLoan? hfa h]))
    | none =>
      rw [hfa] at hfb; dsimp only [Option.orElse] at hfb
      rcases ih (fun ℓ' h => hR ℓ' (by simp [Val.containsBorrowShrRes, h]))
          (fun σ h => hsym σ (by simp [Val.containsSym, h])) (by omega) hfb with
        ⟨w_a, hfb₁, hrel⟩ | hglobal
      · exact .inl ⟨w_a, by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hfa, hfb₁], hrel⟩
      · exact .inr hglobal
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    simpa [Val.findSharedLoan?] using ih
      (fun ℓ' h => hR ℓ' (by simpa [Val.containsBorrowShrRes] using h))
      (fun σ h => hsym σ (by simpa [Val.containsSym] using h))
      (by simpa [Val.countLoanShr] using hle)
      (by simpa [Val.findSharedLoan?] using hfb)
  | @loanShr ℓ' v₁ v₂ h₀ ih =>
    simp only [Val.findSharedLoan?] at hfb
    by_cases hℓ : ℓ' == ℓ
    · simp only [hℓ, ↓reduceIte, Option.some.injEq] at hfb; subst hfb
      refine .inl ⟨v₁, by simp [Val.findSharedLoan?, hℓ], ?_⟩
      exact h₀.immValRelEnv hu
        (fun ℓ'' h => hR ℓ'' (by simpa [Val.containsBorrowShrRes] using h))
        (fun σ h => hsym σ (by simpa [Val.containsSym] using h))
    · simp only [hℓ] at hfb
      rcases ih (fun ℓ'' h => hR ℓ'' (by simpa [Val.containsBorrowShrRes] using h))
          (fun σ h => hsym σ (by simpa [Val.containsSym] using h))
          (by simp only [Val.countLoanShr] at hle; omega) hfb with
        ⟨w_a, hfv₁, hrel⟩ | hglobal
      · exact .inl ⟨w_a, by simp [Val.findSharedLoan?, hℓ, hfv₁], hrel⟩
      · exact .inr hglobal

private theorem ValHoleUpd.comp {u_a u_b x_a x_b r_a r_b : Val}
    (h₁ : ValHoleUpd u_a u_b x_a x_b) (h₂ : ValHoleUpd x_a x_b r_a r_b) :
    ValHoleUpd u_a u_b r_a r_b := by
  induction h₂ with
  | here => exact h₁
  | pair_l b _ ih => exact .pair_l b ih
  | pair_r a _ ih => exact .pair_r a ih
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih

private theorem map_lookup_update_valHoleUpd {Ω_a Ω_b : State} {u_a u_b x_a x_b : Val}
    (hinner : ValHoleUpd u_a u_b x_a x_b)
    (res : (∀ id r_b, Ω_b id = some r_b → (Ω_a id = some r_b ∨ ∃ r_a, Ω_a id = some r_a ∧ ValHoleUpd x_a x_b r_a r_b)) ∧
      (∀ B_b ∈ Ω_b.abs, ∀ r_b ∈ B_b.vals,
        (∃ B_a ∈ Ω_a.abs, r_b ∈ B_a.vals) ∨
        (∃ B_a ∈ Ω_a.abs, ∃ r_a ∈ B_a.vals, ValHoleUpd x_a x_b r_a r_b))) :
    (∀ id r_b, Ω_b id = some r_b → (Ω_a id = some r_b ∨ ∃ r_a, Ω_a id = some r_a ∧ ValHoleUpd u_a u_b r_a r_b)) ∧
    (∀ B_b ∈ Ω_b.abs, ∀ r_b ∈ B_b.vals,
      (∃ B_a ∈ Ω_a.abs, r_b ∈ B_a.vals) ∨
      (∃ B_a ∈ Ω_a.abs, ∃ r_a ∈ B_a.vals, ValHoleUpd u_a u_b r_a r_b)) :=
  ⟨fun i r_b hg => (res.1 i r_b hg).imp (fun h => h) fun ⟨r_a, ha, hv⟩ => ⟨r_a, ha, hinner.comp hv⟩,
   fun B hB r hr => (res.2 B hB r hr).imp (fun h => h) fun ⟨B_a, hBa, r_a, hra, hv⟩ => ⟨B_a, hBa, r_a, hra, hinner.comp hv⟩⟩

private theorem State.lookup_update_valHoleUpd {Ω_a Ω_b : State} {h : Hole} {u_a u_b : Val}
    (huniq : h.UniqueAbsIn Ω_a) (hlook : Ω_a.lookup h = some u_a) (hupd : Ω_a.update h u_b = some Ω_b) :
    (∀ id r_b, Ω_b id = some r_b → (Ω_a id = some r_b ∨ ∃ r_a, Ω_a id = some r_a ∧ ValHoleUpd u_a u_b r_a r_b)) ∧
    (∀ B_b ∈ Ω_b.abs, ∀ r_b ∈ B_b.vals,
      (∃ B_a ∈ Ω_a.abs, r_b ∈ B_a.vals) ∨
      (∃ B_a ∈ Ω_a.abs, ∃ r_a ∈ B_a.vals, ValHoleUpd u_a u_b r_a r_b)) := by
  induction h generalizing u_a u_b with
  | id id₀ =>
    simp only [State.lookup, State.update, Option.some.injEq] at hlook hupd; subst hupd
    refine ⟨fun id r_b hg => ?_, fun B hB r hr => .inl ⟨B, hB, hr⟩⟩
    by_cases he : id = id₀
    · subst he; rw [State.set_self] at hg; cases hg; exact .inr ⟨u_a, hlook, .here⟩
    · rw [State.set_ne _ _ he] at hg; exact .inl hg
  | abs absId idx =>
    simp only [State.lookup, State.update] at hlook hupd
    cases hA : Ω_a.findAbs? absId with
    | none => simp [hA] at hlook
    | some A =>
      simp only [hA] at hlook hupd; split at hupd <;> try contradiction
      injection hupd with hΩ; subst hΩ
      refine ⟨fun _ _ hg => .inl hg, fun B_b hB_b r_b hr_b => ?_⟩
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB_b
      by_cases he : (B.absId == absId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one hA huniq hB he; subst hBA
        simp only [he, ↓reduceIte] at hr_b
        rcases List.mem_or_eq_of_mem_set hr_b with hm | rfl
        · exact .inl ⟨B, hB, hm⟩
        · exact .inr ⟨B, hB, u_a, List.mem_of_getElem? hlook, .here⟩
      · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte] at hr_b
        exact .inl ⟨B, hB, hr_b⟩
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup, State.update] at hlook hupd
    · split at hlook <;> try contradiction
      rename_i a b hp; cases hlook; simp only [hp] at hupd
      exact map_lookup_update_valHoleUpd (.pair_l b .here) (ih huniq hp hupd)
    · split at hlook <;> try contradiction
      rename_i a b hp; cases hlook; simp only [hp] at hupd
      exact map_lookup_update_valHoleUpd (.pair_r a .here) (ih huniq hp hupd)
    · split at hlook <;> try contradiction
      rename_i a τ hp; cases hlook; simp only [hp] at hupd
      exact map_lookup_update_valHoleUpd (.left τ .here) (ih huniq hp hupd)
    · split at hlook <;> try contradiction
      rename_i a τ hp; cases hlook; simp only [hp] at hupd
      exact map_lookup_update_valHoleUpd (.right τ .here) (ih huniq hp hupd)
    · split at hlook <;> try contradiction
      rename_i ℓ a hp; cases hlook; simp only [hp] at hupd
      exact map_lookup_update_valHoleUpd (.borrowMut ℓ .here) (ih huniq hp hupd)
    · split at hlook <;> try contradiction
      rename_i ℓ a hp; cases hlook; simp only [hp] at hupd
      exact map_lookup_update_valHoleUpd (.loanShr ℓ .here) (ih huniq hp hupd)

private theorem StateImmStepEnv.of_hole_update {R : Loan → Loan → Prop} {S_a S_b : EnvState}
    {Ω_mid : State} {h : Hole} {u_a u_b : Val}
    (hS_a : S_a.WF) (hS_b : S_b.WF)
    (hlook : S_a.Ω.lookup h = some u_a) (hupd : S_a.Ω.update h u_b = some Ω_mid)
    (hu : ImmValRelEnv R S_a S_b u_a u_b)
    (hR_refl : ∀ ℓ, S_a.Ω.containsBorrowShrRes ℓ → R ℓ ℓ)
    (hR_eq : ∀ {ℓ_a ℓ_b}, R ℓ_a ℓ_b → ℓ_a = ℓ_b)
    (hsym : ∀ σ, ¬ S_a.Ω.FreshSym σ → S_a.ρ.lookup? (symVar σ) = S_b.ρ.lookup? (symVar σ))
    (hvar : ∀ x, S_b.Ω (.var x) = Ω_mid (.var x))
    (hextra : ∀ id r_b, S_b.Ω id = some r_b → Ω_mid id = some r_b ∨
      (∃ r_a, S_a.Ω.lookup h = some r_a ∧ (∀ ℓ z_b, r_b.findSharedLoan? ℓ = some z_b →
        ∃ w_a, S_a.Ω.findSharedLoanVal? ℓ = some w_a ∧ ImmValRelEnv R S_a S_b w_a z_b)))
    (habs_eq : S_b.Ω.abs = Ω_mid.abs)
    (hleaf : ∀ ℓ_a ℓ z_b, R ℓ_a ℓ → u_b.findSharedLoan? ℓ = some z_b →
      ∃ w_a, S_a.Ω.findSharedLoanVal? ℓ = some w_a ∧ ImmValRelEnv R S_a S_b w_a z_b) :
    StateImmStepEnv R S_a S_b := by
  obtain ⟨henv_upd, habs_upd⟩ := State.lookup_update_valHoleUpd (hS_a.wf_Ω.allUniqueAbs.uniqueAbsIn h) hlook hupd
  refine ⟨fun x v_b hvb => ?_, fun {ℓ_a ℓ_b w_b} hR hfind => ?_⟩
  · rw [hvar x] at hvb
    rcases henv_upd (.var x) v_b hvb with hsame | ⟨v_a, hva, hvupd⟩
    · exact ⟨v_b, hsame, ImmValRelEnv.refl_of_borrow_sym
        (fun ℓ hc => hR_refl ℓ (.inl ⟨.var x, v_b, hsame, hc⟩))
        (fun σ hc => hsym σ (fun hf => hf (.inl ⟨.var x, v_b, hsame, hc⟩)))⟩
    · exact ⟨v_a, hva, hvupd.immValRelEnv hu
        (fun ℓ hc => hR_refl ℓ (.inl ⟨.var x, v_a, hva, hc⟩))
        (fun σ hc => hsym σ (fun hf => hf (.inl ⟨.var x, v_a, hva, hc⟩)))⟩
  · have heq_ℓ := hR_eq hR; subst heq_ℓ
    rcases (State.findSharedLoanVal?_eq_some_iff (hS_b.uniqueLoanShr ℓ_a)).mp hfind with
      ⟨id, r_b, hg_b, hf_b⟩ | ⟨B_b, hB_b, r_b, hr_b, hf_b⟩
    · rcases hextra id r_b hg_b with hg_mid | ⟨_, _, hex_f⟩
      · rcases henv_upd id r_b hg_mid with hg_a | ⟨r_a, hg_a, hvupd⟩
        · exact ⟨w_b, (State.findSharedLoanVal?_eq_some_iff (hS_a.uniqueLoanShr ℓ_a)).mpr (.inl ⟨id, r_b, hg_a, hf_b⟩),
            ImmValRelEnv.refl_of_borrow_sym
              (fun ℓ' hc => hR_refl ℓ' (.inl ⟨id, r_b, hg_a, Val.containsBorrowShrRes_of_findSharedLoan? hf_b hc⟩))
              (fun σ hc => hsym σ (fun hf => hf (.inl ⟨id, r_b, hg_a, Val.containsSym_of_findSharedLoan? hf_b hc⟩)))⟩
        · rcases hvupd.findSharedLoan?_pullback hu
            (fun ℓ' hc => hR_refl ℓ' (.inl ⟨id, r_a, hg_a, hc⟩))
            (fun σ hc => hsym σ (fun hf => hf (.inl ⟨id, r_a, hg_a, hc⟩)))
            ((hS_a.uniqueLoanShr ℓ_a).1 id r_a hg_a) (hleaf ℓ_a ℓ_a · hR) hf_b with
            ⟨w_a, hf_a, hrel⟩ | hglob
          · exact ⟨w_a, (State.findSharedLoanVal?_eq_some_iff (hS_a.uniqueLoanShr ℓ_a)).mpr (.inl ⟨id, r_a, hg_a, hf_a⟩), hrel⟩
          · exact hglob
      · exact hex_f ℓ_a w_b hf_b
    · rw [habs_eq] at hB_b
      rcases habs_upd B_b hB_b r_b hr_b with ⟨B_a, hB_a, hr_a⟩ | ⟨B_a, hB_a, r_a, hr_a, hvupd⟩
      · exact ⟨w_b, (State.findSharedLoanVal?_eq_some_iff (hS_a.uniqueLoanShr ℓ_a)).mpr (.inr ⟨B_a, hB_a, r_b, hr_a, hf_b⟩),
          ImmValRelEnv.refl_of_borrow_sym
            (fun ℓ' hc => hR_refl ℓ' (.inr ⟨B_a, hB_a, List.any_eq_true.mpr ⟨r_b, hr_a, Val.containsBorrowShrRes_of_findSharedLoan? hf_b hc⟩⟩))
            (fun σ hc => hsym σ (fun hf => hf (.inr ⟨B_a, hB_a, List.any_eq_true.mpr ⟨r_b, hr_a, Val.containsSym_of_findSharedLoan? hf_b hc⟩⟩)))⟩
      · have hle_a : r_a.countLoanShr ℓ_a ≤ 1 := by
          have h1 := list_le_sum_of_mem (List.mem_map_of_mem (f := fun B => listSumCnt (Val.countLoanShr ℓ_a) B.vals) hB_a)
          have h2 := list_le_sum_of_mem (List.mem_map_of_mem (f := Val.countLoanShr ℓ_a) hr_a)
          have htot := (hS_a.uniqueLoanShr ℓ_a).2.2.1; dsimp [absSumCnt, listSumCnt] at h1 h2 htot; omega
        rcases hvupd.findSharedLoan?_pullback hu
          (fun ℓ' hc => hR_refl ℓ' (.inr ⟨B_a, hB_a, List.any_eq_true.mpr ⟨r_a, hr_a, hc⟩⟩))
          (fun σ hc => hsym σ (fun hf => hf (.inr ⟨B_a, hB_a, List.any_eq_true.mpr ⟨r_a, hr_a, hc⟩⟩)))
          hle_a (hleaf ℓ_a ℓ_a · hR) hf_b with
          ⟨w_a, hf_a, hrel⟩ | hglob
        · exact ⟨w_a, (State.findSharedLoanVal?_eq_some_iff (hS_a.uniqueLoanShr ℓ_a)).mpr (.inr ⟨B_a, hB_a, r_a, hr_a, hf_a⟩), hrel⟩
        · exact hglob

private def ReborrowImmRel (ℓ₀ ℓ₁ : Loan) (splits : List (Loan × Loan)) (ℓ_a ℓ_b : Loan) : Prop :=
  (ℓ_a = ℓ_b ∧ ℓ_b ≠ ℓ₁ ∧ ∀ p ∈ splits, ℓ_b ≠ p.2) ∨
  (ℓ_a = ℓ₀ ∧ ℓ_b = ℓ₁) ∨
  (ℓ_a, ℓ_b) ∈ splits

private inductive ValRew (pairs : List (Loan × Loan)) : Val → Val → Prop where
  | lit (l : Lit) : ValRew pairs (.lit l) (.lit l)
  | sym (σ : SymId) (τ : Ty) : ValRew pairs (.sym σ τ) (.sym σ τ)
  | bot (τ : Ty) : ValRew pairs (.bot τ) (.bot τ)
  | loanMut (ℓ : Loan) (τ : Ty) : ValRew pairs (.loanMut ℓ τ) (.loanMut ℓ τ)
  | ignored (τ : Ty) : ValRew pairs (.ignored τ) (.ignored τ)
  | pair {a₁ b₁ a₂ b₂ : Val} (ha : ValRew pairs a₁ a₂) (hb : ValRew pairs b₁ b₂) :
      ValRew pairs (.pair a₁ b₁) (.pair a₂ b₂)
  | left {v₁ v₂ : Val} (τ : Ty) (hv : ValRew pairs v₁ v₂) : ValRew pairs (.left v₁ τ) (.left v₂ τ)
  | right {v₁ v₂ : Val} (τ : Ty) (hv : ValRew pairs v₁ v₂) : ValRew pairs (.right v₁ τ) (.right v₂ τ)
  | borrowMut (ℓ : Loan) {v₁ v₂ : Val} (hv : ValRew pairs v₁ v₂) :
      ValRew pairs (.borrowMut ℓ v₁) (.borrowMut ℓ v₂)
  | loanShr (ℓ : Loan) {v₁ v₂ : Val} (hv : ValRew pairs v₁ v₂) :
      ValRew pairs (.loanShr ℓ v₁) (.loanShr ℓ v₂)
  | borrowShr_keep (ℓ : Loan) (τ : Ty) : ValRew pairs (.borrowShr ℓ τ) (.borrowShr ℓ τ)
  | borrowRes_keep (ℓ : Loan) (τ : Ty) : ValRew pairs (.borrowRes ℓ τ) (.borrowRes ℓ τ)
  | borrowShr_rew {ℓ_a ℓ_b : Loan} (τ : Ty) (hm : (ℓ_a, ℓ_b) ∈ pairs) :
      ValRew pairs (.borrowShr ℓ_a τ) (.borrowShr ℓ_b τ)
  | borrowRes_rew {ℓ_a ℓ_b : Loan} (τ : Ty) (hm : (ℓ_a, ℓ_b) ∈ pairs) :
      ValRew pairs (.borrowRes ℓ_a τ) (.borrowRes ℓ_b τ)

private theorem ValRew.refl {pairs : List (Loan × Loan)} (v : Val) : ValRew pairs v v := by
  induction v with
  | lit l => exact .lit l
  | sym σ τ => exact .sym σ τ
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ
  | pair _ _ iha ihb => exact .pair iha ihb
  | left _ τ ih => exact .left τ ih
  | right _ τ ih => exact .right τ ih
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih
  | borrowShr ℓ τ => exact .borrowShr_keep ℓ τ
  | borrowRes ℓ τ => exact .borrowRes_keep ℓ τ

private theorem ValRew.trans {pairs : List (Loan × Loan)}
    (hdisj : ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs, p₁.2 ≠ p₂.1)
    {v₁ v₂ v₃ : Val} (h₁₂ : ValRew pairs v₁ v₂) (h₂₃ : ValRew pairs v₂ v₃) :
    ValRew pairs v₁ v₃ := by
  induction h₁₂ generalizing v₃ with
  | lit _ | sym _ _ | bot _ | loanMut _ _ | ignored _ | borrowShr_keep _ _ | borrowRes_keep _ _ => exact h₂₃
  | pair _ _ iha ihb => cases h₂₃ with | pair ga gb => exact .pair (iha ga) (ihb gb)
  | left τ _ ih => cases h₂₃ with | left _ g => exact .left τ (ih g)
  | right τ _ ih => cases h₂₃ with | right _ g => exact .right τ (ih g)
  | borrowMut ℓ _ ih => cases h₂₃ with | borrowMut _ g => exact .borrowMut ℓ (ih g)
  | loanShr ℓ _ ih => cases h₂₃ with | loanShr _ g => exact .loanShr ℓ (ih g)
  | borrowShr_rew τ hm₁ =>
    cases h₂₃ with
    | borrowShr_keep _ _ => exact .borrowShr_rew τ hm₁
    | borrowShr_rew _ hm₂ => exact False.elim (hdisj _ hm₁ _ hm₂ rfl)
  | borrowRes_rew τ hm₁ =>
    cases h₂₃ with
    | borrowRes_keep _ _ => exact .borrowRes_rew τ hm₁
    | borrowRes_rew _ hm₂ => exact False.elim (hdisj _ hm₁ _ hm₂ rfl)

private theorem ImmValRelEnv.of_valRew {ℓ₀ ℓ₁ : Loan} {splits : List (Loan × Loan)}
    {S_a S_b : EnvState} {v_a v_m v_b : Val}
    (h₁ : ImmValRelEnv (fun ℓ_a ℓ_m => ℓ_a = ℓ_m ∧ ℓ_m ≠ ℓ₁ ∧ ∀ p ∈ splits, ℓ_m ≠ p.2) S_a S_b v_a v_m)
    (h₂ : ValRew ((ℓ₀, ℓ₁) :: splits) v_m v_b) :
    ImmValRelEnv (ReborrowImmRel ℓ₀ ℓ₁ splits) S_a S_b v_a v_b := by
  induction h₁ generalizing v_b with
  | lit l => cases h₂; exact .lit l
  | bot τ v_a hsz => cases h₂; exact .bot τ v_a hsz
  | loanMut ℓ τ v_a hsz => cases h₂; exact .loanMut ℓ τ v_a hsz
  | sym_eq σ τ hρ => cases h₂; exact .sym_eq σ τ hρ
  | sym_eval σ τ v_a hp hs ht hρ he => cases h₂; exact .sym_eval σ τ v_a hp hs ht hρ he
  | ignored τ v_a hsz => cases h₂; exact .ignored τ v_a hsz
  | borrowRes _ _ =>
    cases h₂ with
    | borrowRes_keep _ _ => exact .borrowRes _ _
    | borrowRes_rew _ _ => exact .borrowRes _ _
  | pair _ _ ih₀ ih₁ => cases h₂ with | pair ga gb => exact .pair (ih₀ ga) (ih₁ gb)
  | left τ₁ _ ih => cases h₂ with | left _ g => exact .left τ₁ (ih g)
  | right τ₀ _ ih => cases h₂ with | right _ g => exact .right τ₀ (ih g)
  | borrowMut _ ih => cases h₂ with | borrowMut _ g => exact .borrowMut (ih g)
  | loanShr_l _ ih => exact .loanShr_l (ih h₂)
  | loanShr_r _ ih => cases h₂ with | loanShr _ g => exact .loanShr_r (ih g)
  | borrowShr hR =>
    rcases hR with ⟨rfl, hne₁, hne_s⟩
    cases h₂ with
    | borrowShr_keep _ _ => exact .borrowShr (.inl ⟨rfl, hne₁, hne_s⟩)
    | borrowShr_rew _ hm =>
      rcases List.mem_cons.mp hm with heq | hs
      · cases heq; exact .borrowShr (.inr (.inl ⟨rfl, rfl⟩))
      · exact .borrowShr (.inr (.inr hs))

private theorem ValRew.findSharedLoan?_back {pairs : List (Loan × Loan)} {r₁ r₃ : Val}
    (h : ValRew pairs r₁ r₃) (ℓ : Loan) :
    (∀ w₃, r₃.findSharedLoan? ℓ = some w₃ → ∃ w₁, r₁.findSharedLoan? ℓ = some w₁ ∧ ValRew pairs w₁ w₃) ∧
    (r₃.findSharedLoan? ℓ = none → r₁.findSharedLoan? ℓ = none) := by
  induction h with
  | lit _ | sym _ _ | bot _ | loanMut _ _ | ignored _
  | borrowShr_keep _ _ | borrowRes_keep _ _ | borrowShr_rew _ _ | borrowRes_rew _ _ =>
    simp [Val.findSharedLoan?]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih => simpa [Val.findSharedLoan?] using ih
  | loanShr ℓ₀ hv ih =>
    simp only [Val.findSharedLoan?]
    by_cases hℓ : ℓ₀ == ℓ
    · simp [hℓ, hv]
    · simpa [hℓ] using ih
  | @pair a₁ b₁ a₂ b₂ _ _ iha ihb =>
    simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse]
    cases hfa₂ : a₂.findSharedLoan? ℓ with
    | some z₂ =>
      obtain ⟨z₁, hfa₁, hz⟩ := iha.1 z₂ hfa₂
      refine ⟨fun w₃ heq => ?_, fun h => by cases h⟩
      injection heq with he; subst he; exact ⟨z₁, by simp [hfa₁], hz⟩
    | none =>
      rw [iha.2 hfa₂]; exact ihb

private def StateRew (pairs : List (Loan × Loan)) (Ω₁ Ω₂ : State) : Prop :=
  (∀ id w₂, Ω₂ id = some w₂ → ∃ w₁, Ω₁ id = some w₁ ∧ ValRew pairs w₁ w₂) ∧
  (∀ B₂ ∈ Ω₂.abs, ∀ z₂ ∈ B₂.vals, ∃ B₁ ∈ Ω₁.abs, ∃ z₁ ∈ B₁.vals, ValRew pairs z₁ z₂)

private theorem StateRew.refl {pairs : List (Loan × Loan)} (Ω : State) : StateRew pairs Ω Ω :=
  ⟨fun _ w h => ⟨w, h, .refl w⟩, fun B hB z hz => ⟨B, hB, z, hz, .refl z⟩⟩

private theorem StateRew.trans {pairs : List (Loan × Loan)}
    (hdisj : ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs, p₁.2 ≠ p₂.1)
    {Ω₁ Ω₂ Ω₃ : State} (h₁₂ : StateRew pairs Ω₁ Ω₂) (h₂₃ : StateRew pairs Ω₂ Ω₃) :
    StateRew pairs Ω₁ Ω₃ :=
  ⟨fun id w₃ h₃ => let ⟨w₂, h₂, r₂₃⟩ := h₂₃.1 id w₃ h₃; let ⟨w₁, h₁, r₁₂⟩ := h₁₂.1 id w₂ h₂
    ⟨w₁, h₁, r₁₂.trans hdisj r₂₃⟩,
   fun B₃ hB₃ z₃ hz₃ => let ⟨B₂, hB₂, z₂, hz₂, r₂₃⟩ := h₂₃.2 B₃ hB₃ z₃ hz₃
    let ⟨B₁, hB₁, z₁, hz₁, r₁₂⟩ := h₁₂.2 B₂ hB₂ z₂ hz₂
    ⟨B₁, hB₁, z₁, hz₁, r₁₂.trans hdisj r₂₃⟩⟩

private theorem ValHoleUpd.to_valRew {pairs : List (Loan × Loan)} {u₁ u₂ r₁ r₂ : Val}
    (hu : ValRew pairs u₁ u₂) (h : ValHoleUpd u₁ u₂ r₁ r₂) : ValRew pairs r₁ r₂ := by
  induction h with
  | here => exact hu
  | pair_l b _ ih => exact .pair ih (.refl b)
  | pair_r a _ ih => exact .pair (.refl a) ih
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih

private theorem StateRew.of_hole_update {pairs : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    {h : Hole} {u₁ u₂ : Val} (huniq : h.UniqueAbsIn Ω₁)
    (hlook : Ω₁.lookup h = some u₁) (hupd : Ω₁.update h u₂ = some Ω₂) (hu : ValRew pairs u₁ u₂) :
    StateRew pairs Ω₁ Ω₂ := by
  obtain ⟨he, ha⟩ := State.lookup_update_valHoleUpd huniq hlook hupd
  refine ⟨fun id w₂ hg => ?_, fun B₂ hB₂ z₂ hz₂ => ?_⟩
  · rcases he id w₂ hg with hs | ⟨w₁, hw₁, hv⟩
    · exact ⟨w₂, hs, .refl w₂⟩
    · exact ⟨w₁, hw₁, hv.to_valRew hu⟩
  · rcases ha B₂ hB₂ z₂ hz₂ with ⟨B₁, hB₁, hz₁⟩ | ⟨B₁, hB₁, z₁, hz₁, hv⟩
    · exact ⟨B₁, hB₁, z₂, hz₁, .refl z₂⟩
    · exact ⟨B₁, hB₁, z₁, hz₁, hv.to_valRew hu⟩

private theorem StateRew.of_rewriteBorrowShr {pairs : List (Loan × Loan)}
    (hdisj : ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs, p₁.2 ≠ p₂.1)
    {ℓ₀ ℓ₁ : Loan} (hm : (ℓ₀, ℓ₁) ∈ pairs) {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) : StateRew pairs Ω₁ Ω₂ := by
  induction hrew with
  | refl => exact .refl _
  | step _ hlook hupd huniq ih =>
    exact ih.trans hdisj (.of_hole_update huniq hlook hupd (.borrowShr_rew _ hm))

private theorem StateRew.of_rewriteBorrowShrRes {pairs : List (Loan × Loan)}
    (hdisj : ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs, p₁.2 ≠ p₂.1)
    {ℓ₀ ℓ₁ : Loan} (hm : (ℓ₀, ℓ₁) ∈ pairs) {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) : StateRew pairs Ω₁ Ω₂ := by
  induction hrew with
  | refl => exact .refl _
  | stepShr _ hlook hupd huniq ih =>
    exact ih.trans hdisj (.of_hole_update huniq hlook hupd (.borrowShr_rew _ hm))
  | stepRes _ hlook hupd huniq ih =>
    exact ih.trans hdisj (.of_hole_update huniq hlook hupd (.borrowRes_rew _ hm))

private theorem StateRew.of_rewriteBorrowShrList {pairs s : List (Loan × Loan)}
    (hdisj : ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs, p₁.2 ≠ p₂.1)
    (hsub : ∀ p ∈ s, p ∈ pairs) {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList s Ω₁ Ω₂) : StateRew pairs Ω₁ Ω₂ := by
  induction hrew with
  | nil Ω => exact .refl Ω
  | cons hs _ ih =>
    exact (StateRew.of_rewriteBorrowShr hdisj (hsub _ (.head _)) hs).trans hdisj
      (ih (fun p hp => hsub p (.tail _ hp)))

private def SymsEvalToImm (ρ_b : HLLCEnv) : Val → HLLC.Val → Prop
  | .sym σ _, hv => ρ_b.lookup? (symVar σ) = some hv
  | .pair a b, .pair ha hb => SymsEvalToImm ρ_b a ha ∧ SymsEvalToImm ρ_b b hb
  | .left a _, .inl ha => SymsEvalToImm ρ_b a ha
  | .right a _, .inr ha => SymsEvalToImm ρ_b a ha
  | .borrowMut _ a, ha => SymsEvalToImm ρ_b a ha
  | .loanShr _ a, ha => SymsEvalToImm ρ_b a ha
  | _, _ => True

private theorem lookup?_bindValSymsEnv_of_containsSym_false' {v : Val} (hv : HLLC.Val) (ρ : HLLCEnv)
    {σ : SymId} (hc : v.containsSym σ = Bool.false) :
    (bindValSymsEnv v hv ρ).lookup? (symVar σ) = ρ.lookup? (symVar σ) := by
  induction v generalizing hv ρ with
  | sym σ' _ =>
    simp only [Val.containsSym] at hc
    have hne : symVar σ ≠ symVar σ' := mt symVar_inj.mp (fun he => by subst he; simp at hc)
    simp [bindValSymsEnv, hne]
  | pair a b iha ihb =>
    simp only [Val.containsSym, Bool.or_eq_false_iff] at hc
    cases hv <;> simp [bindValSymsEnv, ihb _ _ hc.2, iha _ _ hc.1]
  | left a _ ih | right a _ ih => cases hv <;> exact ih _ _ hc
  | borrowMut _ a ih | loanShr _ a ih => exact ih _ _ hc
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl

private theorem SharedReborrowVal.symsEvalToImm_of_evalVal {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (hpart : SharedReborrowVal Ω v v_k v_f splits)
    {ρ₀ ρ ρ_b : HLLCEnv} {hv : HLLC.Val} (hev : EvalVal Ω ρ₀ v (some hv))
    (hbind : ∀ σ, v_f.containsSym σ = Bool.true →
      ρ_b.lookup? (symVar σ) = (bindValSymsEnv v_f hv ρ).lookup? (symVar σ)) :
    SymsEvalToImm ρ_b v_f hv := by
  induction hpart generalizing ρ hv with
  | lit _ | borrowShr _ _ => trivial
  | @sym _ σ _ _ _ => simpa [SymsEvalToImm, bindValSymsEnv] using hbind σ (by simp [Val.containsSym])
  | left _ _ ih =>
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev with | @left _ _ a? h₀ =>
      cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
      subst hout; exact ih h₀ hbind
  | right _ _ ih =>
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev with | @right _ _ a? h₀ =>
      cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
      subst hout; exact ih h₀ hbind
  | @pair a a_k a_f b b_k b_f _ _ _ _ hdisj iha ihb =>
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev with | @pair _ _ a? b? ha_ev hb_ev =>
      rcases a? with _ | hva <;> rcases b? with _ | hvb <;>
        simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
      subst hout
      refine ⟨iha (ρ := ρ) ha_ev (fun σ hs => ?_), ihb (ρ := bindValSymsEnv a_f hva ρ) hb_ev (fun σ hs => ?_)⟩
      · have hnb : b_f.containsSym σ = Bool.false := (hdisj σ).elim (fun h => by rw [hs] at h; cases h) fun h => h
        exact (hbind σ (by simp [Val.containsSym, hs])).trans (lookup?_bindValSymsEnv_of_containsSym_false' _ _ hnb)
      · exact hbind σ (by simp [Val.containsSym, hs])
  | loanShr_keep _ ih | loanShr_fresh _ ih | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    cases hev with | loanShr _ h₀ => exact ih h₀ hbind

private theorem SharedReborrowVal.immValRelEnv_keep_fresh {R : Loan → Loan → Prop} {S_a S_b : EnvState}
    {v v_k v_f : Val} {splits : List (Loan × Loan)} {hv : HLLC.Val}
    (hpart : SharedReborrowVal S_a.Ω v v_k v_f splits)
    (hev : EvalVal S_a.Ω S_a.ρ v (some hv))
    (hse : SymsEvalToImm S_b.ρ v_f hv)
    (hR : ∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → R ℓ' ℓ')
    (hsym : ∀ σ, v.containsSym σ = Bool.true → S_a.ρ.lookup? (symVar σ) = S_b.ρ.lookup? (symVar σ)) :
    ImmValRelEnv R S_a S_b v v_k ∧ ImmValRelEnv R S_a S_b v v_f := by
  induction hpart generalizing hv with
  | lit l => exact ⟨.lit l, .lit l⟩
  | borrowShr ℓ _ =>
    have hr := hR ℓ (by simp [Val.containsBorrowShrRes])
    exact ⟨.borrowShr hr, .borrowShr hr⟩
  | sym hplain _ hsize hty =>
    exact ⟨ImmValRelEnv.refl_of_borrow_sym hR hsym, .sym_eval _ _ _ hplain hsize hty hse hev⟩
  | left τ _ ih =>
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev with | @left _ _ a? h₀ =>
      cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
      subst hout
      obtain ⟨hk, hf⟩ := ih h₀ hse (fun ℓ' c => hR ℓ' (by simpa [Val.containsBorrowShrRes] using c))
        (fun σ c => hsym σ (by simpa [Val.containsSym] using c))
      exact ⟨.left τ hk, .left τ hf⟩
  | right τ _ ih =>
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev with | @right _ _ a? h₀ =>
      cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
      subst hout
      obtain ⟨hk, hf⟩ := ih h₀ hse (fun ℓ' c => hR ℓ' (by simpa [Val.containsBorrowShrRes] using c))
        (fun σ c => hsym σ (by simpa [Val.containsSym] using c))
      exact ⟨.right τ hk, .right τ hf⟩
  | pair _ _ _ iha ihb =>
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev with | @pair _ _ a? b? ha hb =>
      rcases a? with _ | hva <;> rcases b? with _ | hvb <;>
        simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
      subst hout
      obtain ⟨ak, af⟩ := iha ha hse.1 (fun ℓ' c => hR ℓ' (by simp [Val.containsBorrowShrRes, c]))
        (fun σ c => hsym σ (by simp [Val.containsSym, c]))
      obtain ⟨bk, bf⟩ := ihb hb hse.2 (fun ℓ' c => hR ℓ' (by simp [Val.containsBorrowShrRes, c]))
        (fun σ c => hsym σ (by simp [Val.containsSym, c]))
      exact ⟨.pair ak bk, .pair af bf⟩
  | loanShr_keep _ ih =>
    cases hev with | loanShr _ h₀ =>
      obtain ⟨hk, hf⟩ := ih h₀ hse (fun ℓ' c => hR ℓ' (by simpa [Val.containsBorrowShrRes] using c))
        (fun σ c => hsym σ (by simpa [Val.containsSym] using c))
      exact ⟨.loanShr_l (.loanShr_r hk), .loanShr_l hf⟩
  | loanShr_fresh _ ih =>
    cases hev with | loanShr _ h₀ =>
      obtain ⟨hk, hf⟩ := ih h₀ hse (fun ℓ' c => hR ℓ' (by simpa [Val.containsBorrowShrRes] using c))
        (fun σ c => hsym σ (by simpa [Val.containsSym] using c))
      exact ⟨.loanShr_l hk, .loanShr_l (.loanShr_r hf)⟩
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    cases hev with | loanShr _ h₀ =>
      obtain ⟨hk, hf⟩ := ih h₀ hse (fun ℓ' c => hR ℓ' (by simpa [Val.containsBorrowShrRes] using c))
        (fun σ c => hsym σ (by simpa [Val.containsSym] using c))
      exact ⟨.loanShr_l (.loanShr_r hk), .loanShr_l (.loanShr_r hf)⟩

private theorem findSharedLoan?_eq_none_of_isPlainVal {v : Val}
    (hp : v.isPlainVal = Bool.true) (ℓ : Loan) : v.findSharedLoan? ℓ = none := by
  induction v with
  | lit _ | sym _ _ => rfl
  | left _ _ ih | right _ _ ih => exact ih hp
  | pair a b iha ihb =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hp
    simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, iha hp.1, ihb hp.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isPlainVal] at hp

private theorem SharedReborrowVal.findSharedLoan?_keep_fresh {R : Loan → Loan → Prop} {S_a S_b : EnvState}
    {v v_k v_f : Val} {splits : List (Loan × Loan)} {hv : HLLC.Val} {h_v : Hole}
    (hpart : SharedReborrowVal S_a.Ω v v_k v_f splits)
    (hev : EvalVal S_a.Ω S_a.ρ v (some hv))
    (hse : SymsEvalToImm S_b.ρ v_f hv)
    (hlook_v : S_a.Ω.lookup h_v = some v)
    (hR : ∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → R ℓ' ℓ')
    (hsym : ∀ σ, v.containsSym σ = Bool.true → S_a.ρ.lookup? (symVar σ) = S_b.ρ.lookup? (symVar σ))
    {ℓ_b : Loan} {w_b : Val}
    (hfb : v_k.findSharedLoan? ℓ_b = some w_b ∨ v_f.findSharedLoan? ℓ_b = some w_b) :
    ∃ ℓ_a h_sub w_a, (ℓ_a = ℓ_b ∨ (ℓ_a, ℓ_b) ∈ splits) ∧
      S_a.Ω.lookup h_sub = some (.loanShr ℓ_a w_a) ∧ ImmValRelEnv R S_a S_b w_a w_b := by
  induction hpart generalizing hv h_v with
  | lit _ | borrowShr _ _ => rcases hfb with h | h <;> simp [Val.findSharedLoan?] at h
  | sym hplain _ _ _ =>
    rcases hfb with h | h
    · rw [findSharedLoan?_eq_none_of_isPlainVal hplain] at h; cases h
    · simp [Val.findSharedLoan?] at h
  | left _ _ ih =>
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev with | @left _ _ a? h₀ =>
      cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
      subst hout
      exact ih h₀ hse (h_v := .step h_v .left) (by simp [State.lookup, hlook_v])
        (fun ℓ' c => hR ℓ' (by simpa [Val.containsBorrowShrRes] using c))
        (fun σ c => hsym σ (by simpa [Val.containsSym] using c))
        (by simpa [Val.findSharedLoan?] using hfb)
  | right _ _ ih =>
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev with | @right _ _ a? h₀ =>
      cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
      subst hout
      exact ih h₀ hse (h_v := .step h_v .right) (by simp [State.lookup, hlook_v])
        (fun ℓ' c => hR ℓ' (by simpa [Val.containsBorrowShrRes] using c))
        (fun σ c => hsym σ (by simpa [Val.containsSym] using c))
        (by simpa [Val.findSharedLoan?] using hfb)
  | @pair a a_k a_f b b_k b_f _ _ _ _ _ iha ihb =>
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev with | @pair _ _ a? b? ha hb =>
      rcases a? with _ | hva <;> rcases b? with _ | hvb <;>
        simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
      subst hout
      have run_a := fun h => iha ha hse.1 (h_v := .step h_v .fst) (by simp [State.lookup, hlook_v])
        (fun ℓ' c => hR ℓ' (by simp [Val.containsBorrowShrRes, c]))
        (fun σ c => hsym σ (by simp [Val.containsSym, c])) h
      have run_b := fun h => ihb hb hse.2 (h_v := .step h_v .snd) (by simp [State.lookup, hlook_v])
        (fun ℓ' c => hR ℓ' (by simp [Val.containsBorrowShrRes, c]))
        (fun σ c => hsym σ (by simp [Val.containsSym, c])) h
      rcases hfb with hk | hf
      · simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hk
        cases hfak : a_k.findSharedLoan? ℓ_b with
        | some _ => rw [hfak] at hk; cases hk; obtain ⟨ℓ_a, hs, wa, hm, hl, hr⟩ := run_a (.inl hfak)
                    exact ⟨ℓ_a, hs, wa, hm.imp id (List.mem_append_left _), hl, hr⟩
        | none => rw [hfak] at hk; obtain ⟨ℓ_a, hs, wa, hm, hl, hr⟩ := run_b (.inl hk)
                  exact ⟨ℓ_a, hs, wa, hm.imp id (List.mem_append_right _), hl, hr⟩
      · simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hf
        cases hfaf : a_f.findSharedLoan? ℓ_b with
        | some _ => rw [hfaf] at hf; cases hf; obtain ⟨ℓ_a, hs, wa, hm, hl, hr⟩ := run_a (.inr hfaf)
                    exact ⟨ℓ_a, hs, wa, hm.imp id (List.mem_append_left _), hl, hr⟩
        | none => rw [hfaf] at hf; obtain ⟨ℓ_a, hs, wa, hm, hl, hr⟩ := run_b (.inr hf)
                  exact ⟨ℓ_a, hs, wa, hm.imp id (List.mem_append_right _), hl, hr⟩
  | @loanShr_keep ℓ' u u_k u_f _ hp₀ ih =>
    cases hev with | loanShr _ h₀ =>
      have hR' := fun ℓ'' c => hR ℓ'' (by simpa [Val.containsBorrowShrRes] using c)
      have hs' := fun σ c => hsym σ (by simpa [Val.containsSym] using c)
      rcases hfb with hk | hf
      · simp only [Val.findSharedLoan?] at hk; by_cases hℓ : ℓ' == ℓ_b
        · simp only [hℓ, ↓reduceIte, Option.some.injEq] at hk; subst hk
          exact ⟨ℓ', h_v, u, .inl (eq_of_beq hℓ), hlook_v, (hp₀.immValRelEnv_keep_fresh h₀ hse hR' hs').1⟩
        · simp only [hℓ] at hk; exact ih h₀ hse (h_v := .step h_v .loanShr) (by simp [State.lookup, hlook_v]) hR' hs' (.inl hk)
      · exact ih h₀ hse (h_v := .step h_v .loanShr) (by simp [State.lookup, hlook_v]) hR' hs' (.inr hf)
  | @loanShr_fresh ℓ' u u_k u_f _ hp₀ ih =>
    cases hev with | loanShr _ h₀ =>
      have hR' := fun ℓ'' c => hR ℓ'' (by simpa [Val.containsBorrowShrRes] using c)
      have hs' := fun σ c => hsym σ (by simpa [Val.containsSym] using c)
      rcases hfb with hk | hf
      · exact ih h₀ hse (h_v := .step h_v .loanShr) (by simp [State.lookup, hlook_v]) hR' hs' (.inl hk)
      · simp only [Val.findSharedLoan?] at hf; by_cases hℓ : ℓ' == ℓ_b
        · simp only [hℓ, ↓reduceIte, Option.some.injEq] at hf; subst hf
          exact ⟨ℓ', h_v, u, .inl (eq_of_beq hℓ), hlook_v, (hp₀.immValRelEnv_keep_fresh h₀ hse hR' hs').2⟩
        · simp only [hℓ] at hf; exact ih h₀ hse (h_v := .step h_v .loanShr) (by simp [State.lookup, hlook_v]) hR' hs' (.inr hf)
  | @loanShr_split_keep ℓ_x ℓ_y u u_k u_f _ hp₀ ih =>
    cases hev with | loanShr _ h₀ =>
      have hR' := fun ℓ'' c => hR ℓ'' (by simpa [Val.containsBorrowShrRes] using c)
      have hs' := fun σ c => hsym σ (by simpa [Val.containsSym] using c)
      rcases hfb with hk | hf
      · simp only [Val.findSharedLoan?] at hk; by_cases hℓ : ℓ_x == ℓ_b
        · simp only [hℓ, ↓reduceIte, Option.some.injEq] at hk; subst hk
          exact ⟨ℓ_x, h_v, u, .inl (eq_of_beq hℓ), hlook_v, (hp₀.immValRelEnv_keep_fresh h₀ hse hR' hs').1⟩
        · simp only [hℓ] at hk
          obtain ⟨ℓ_a, hs, wa, hm, hl, hr⟩ := ih h₀ hse (h_v := .step h_v .loanShr) (by simp [State.lookup, hlook_v]) hR' hs' (.inl hk)
          exact ⟨ℓ_a, hs, wa, hm.imp id (List.Mem.tail _), hl, hr⟩
      · simp only [Val.findSharedLoan?] at hf; by_cases hℓ : ℓ_y == ℓ_b
        · simp only [hℓ, ↓reduceIte, Option.some.injEq] at hf; subst hf
          exact ⟨ℓ_x, h_v, u, .inr (eq_of_beq hℓ ▸ .head _), hlook_v, (hp₀.immValRelEnv_keep_fresh h₀ hse hR' hs').2⟩
        · simp only [hℓ] at hf
          obtain ⟨ℓ_a, hs, wa, hm, hl, hr⟩ := ih h₀ hse (h_v := .step h_v .loanShr) (by simp [State.lookup, hlook_v]) hR' hs' (.inr hf)
          exact ⟨ℓ_a, hs, wa, hm.imp id (List.Mem.tail _), hl, hr⟩
  | @loanShr_split_fresh ℓ_x ℓ_y u u_k u_f _ hp₀ ih =>
    cases hev with | loanShr _ h₀ =>
      have hR' := fun ℓ'' c => hR ℓ'' (by simpa [Val.containsBorrowShrRes] using c)
      have hs' := fun σ c => hsym σ (by simpa [Val.containsSym] using c)
      rcases hfb with hk | hf
      · simp only [Val.findSharedLoan?] at hk; by_cases hℓ : ℓ_y == ℓ_b
        · simp only [hℓ, ↓reduceIte, Option.some.injEq] at hk; subst hk
          exact ⟨ℓ_x, h_v, u, .inr (eq_of_beq hℓ ▸ .head _), hlook_v, (hp₀.immValRelEnv_keep_fresh h₀ hse hR' hs').1⟩
        · simp only [hℓ] at hk
          obtain ⟨ℓ_a, hs, wa, hm, hl, hr⟩ := ih h₀ hse (h_v := .step h_v .loanShr) (by simp [State.lookup, hlook_v]) hR' hs' (.inl hk)
          exact ⟨ℓ_a, hs, wa, hm.imp id (List.Mem.tail _), hl, hr⟩
      · simp only [Val.findSharedLoan?] at hf; by_cases hℓ : ℓ_x == ℓ_b
        · simp only [hℓ, ↓reduceIte, Option.some.injEq] at hf; subst hf
          exact ⟨ℓ_x, h_v, u, .inl (eq_of_beq hℓ), hlook_v, (hp₀.immValRelEnv_keep_fresh h₀ hse hR' hs').2⟩
        · simp only [hℓ] at hf
          obtain ⟨ℓ_a, hs, wa, hm, hl, hr⟩ := ih h₀ hse (h_v := .step h_v .loanShr) (by simp [State.lookup, hlook_v]) hR' hs' (.inr hf)
          exact ⟨ℓ_a, hs, wa, hm.imp id (List.Mem.tail _), hl, hr⟩

private theorem SharedReborrowVal.freshSym_of_containsSym_fresh {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω v v_k v_f splits)
    {σ : SymId} (hc : v_f.containsSym σ = Bool.true) : Ω.FreshSym σ := by
  induction h with
  | lit _ | borrowShr _ _ => simp [Val.containsSym] at hc
  | sym _ hf _ _ => simp only [Val.containsSym, beq_iff_eq] at hc; exact hc ▸ hf
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih => exact ih hc
  | pair _ _ _ iha ihb =>
    simp only [Val.containsSym, Bool.or_eq_true] at hc
    exact hc.elim iha ihb

private theorem not_freshLoan_of_lookup {Ω : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some v) (hc : v.containsLoan ℓ = Bool.true) : ¬ Ω.FreshLoan ℓ := by
  induction h generalizing v with
  | id id₀ => exact fun hf => hf (.inl ⟨id₀, v, hlook, hc⟩)
  | abs a i =>
    simp only [State.lookup] at hlook; split at hlook <;> try contradiction
    rename_i A hA
    exact fun hf => hf (.inr ⟨A, List.mem_of_find?_eq_some hA,
      List.any_eq_true.mpr ⟨v, List.mem_of_getElem? hlook, hc⟩⟩)
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals cases hlook; exact ih ‹_› (by simp [Val.containsLoan, hc])

private theorem val_containsLoan_of_containsBorrowShrRes {v : Val} {ℓ : Loan}
    (hc : v.containsBorrowShrRes ℓ = Bool.true) : v.containsLoan ℓ = Bool.true := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | sym _ _ | ignored _ => simp [Val.containsBorrowShrRes] at hc
  | borrowShr _ _ | borrowRes _ _ => simpa [Val.containsBorrowShrRes, Val.containsLoan] using hc
  | left _ _ ih | right _ _ ih => exact ih hc
  | borrowMut _ _ ih | loanShr _ _ ih => simp [Val.containsLoan, ih hc]
  | pair a b iha ihb =>
    simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hc
    exact hc.elim (fun h => by simp [Val.containsLoan, iha h]) (fun h => by simp [Val.containsLoan, ihb h])

private theorem not_freshLoan_of_containsBorrowShrRes {Ω : State} {ℓ : Loan}
    (hc : Ω.containsBorrowShrRes ℓ) : ¬ Ω.FreshLoan ℓ := fun hf => by
  rcases hc with ⟨id, v, hg, hv⟩ | ⟨A, hA, hv⟩
  · exact hf (.inl ⟨id, v, hg, val_containsLoan_of_containsBorrowShrRes hv⟩)
  · obtain ⟨v, hvm, hvc⟩ := List.any_eq_true.mp hv
    exact hf (.inr ⟨A, hA, List.any_eq_true.mpr ⟨v, hvm, val_containsLoan_of_containsBorrowShrRes hvc⟩⟩)

private theorem sharedReborrowVal_splits_disj {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω v v_k v_f splits)
    {h_v : Hole} (hlook : Ω.lookup h_v = some v) {p : Loan × Loan} (hp : p ∈ splits) :
    ¬ Ω.FreshLoan p.1 := by
  induction h generalizing h_v with
  | lit _ | borrowShr _ _ | sym _ _ _ _ => cases hp
  | left _ _ ih => exact ih (h_v := .step h_v .left) (by simp [State.lookup, hlook]) hp
  | right _ _ ih => exact ih (h_v := .step h_v .right) (by simp [State.lookup, hlook]) hp
  | pair _ _ _ iha ihb =>
    rcases List.mem_append.mp hp with ha | hb
    · exact iha (h_v := .step h_v .fst) (by simp [State.lookup, hlook]) ha
    · exact ihb (h_v := .step h_v .snd) (by simp [State.lookup, hlook]) hb
  | loanShr_keep _ ih | loanShr_fresh _ ih =>
    exact ih (h_v := .step h_v .loanShr) (by simp [State.lookup, hlook]) hp
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    rcases List.mem_cons.mp hp with rfl | ht
    · exact not_freshLoan_of_lookup hlook (by simp [Val.containsLoan])
    · exact ih (h_v := .step h_v .loanShr) (by simp [State.lookup, hlook]) ht

private theorem nodup_map_snd_eq {α β : Type _} {l : List (α × β)} (hn : (l.map Prod.snd).Nodup)
    {a₁ a₂ : α} {b : β} (h₁ : (a₁, b) ∈ l) (h₂ : (a₂, b) ∈ l) : a₁ = a₂ := by
  induction l with
  | nil => cases h₁
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp h₁ with rfl | t₁ <;> rcases List.mem_cons.mp h₂ with h_eq | t₂
    · exact (Prod.mk.inj h_eq).1.symm
    · exact False.elim (hn.1 (List.mem_map.mpr ⟨_, t₂, rfl⟩))
    · subst h_eq; exact False.elim (hn.1 (List.mem_map.mpr ⟨_, t₁, rfl⟩))
    · exact ih hn.2 t₁ t₂

private theorem ValHoleUpd.findSharedLoan?_or_hole {R : Loan → Loan → Prop} {S_a S_b : EnvState}
    {u_a u_b r_a r_b w_m : Val} {h₀ : Hole} {ℓ : Loan}
    (hupd : ValHoleUpd u_a u_b r_a r_b) (hlook : S_a.Ω.lookup h₀ = some r_a)
    (hu : ImmValRelEnv R S_a S_b u_a u_b)
    (hR : ∀ ℓ', ¬ S_a.Ω.FreshLoan ℓ' → R ℓ' ℓ')
    (hsym : ∀ σ, ¬ S_a.Ω.FreshSym σ → S_a.ρ.lookup? (symVar σ) = S_b.ρ.lookup? (symVar σ))
    (hfb : r_b.findSharedLoan? ℓ = some w_m) :
    u_b.findSharedLoan? ℓ = some w_m ∨
    ∃ h' w_a, S_a.Ω.lookup h' = some (.loanShr ℓ w_a) ∧ ImmValRelEnv R S_a S_b w_a w_m := by
  induction hupd generalizing h₀ with
  | here => exact .inl hfb
  | @pair_l a₁ a₂ b _ ih =>
    simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hfb
    cases hfa₂ : a₂.findSharedLoan? ℓ with
    | some z => rw [hfa₂] at hfb; cases hfb; exact ih (h₀ := .step h₀ .fst) (by simp [State.lookup, hlook]) hfa₂
    | none =>
      rw [hfa₂] at hfb
      obtain ⟨h', hh'⟩ := exists_hole_of_findSharedLoan? (Ω := S_a.Ω) (h₀ := .step h₀ .snd)
        (by simp [State.lookup, hlook]) hfb
      exact .inr ⟨h', w_m, hh', ImmValRelEnv.refl_of_borrow_sym
        (fun ℓ' hc => hR ℓ' (not_freshLoan_of_lookup hh' (by simp [Val.containsLoan, val_containsLoan_of_containsBorrowShrRes hc])))
        (fun σ hc => hsym σ (fun hf => by have h0 := State.containsSym_false_of_lookup_of_freshSym hf hh'; simp [Val.containsSym, hc] at h0))⟩
  | @pair_r a b₁ b₂ _ ih =>
    simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hfb
    cases hfa : a.findSharedLoan? ℓ with
    | some z =>
      rw [hfa] at hfb; cases hfb
      obtain ⟨h', hh'⟩ := exists_hole_of_findSharedLoan? (Ω := S_a.Ω) (h₀ := .step h₀ .fst)
        (by simp [State.lookup, hlook]) hfa
      exact .inr ⟨h', w_m, hh', ImmValRelEnv.refl_of_borrow_sym
        (fun ℓ' hc => hR ℓ' (not_freshLoan_of_lookup hh' (by simp [Val.containsLoan, val_containsLoan_of_containsBorrowShrRes hc])))
        (fun σ hc => hsym σ (fun hf => by have h0 := State.containsSym_false_of_lookup_of_freshSym hf hh'; simp [Val.containsSym, hc] at h0))⟩
    | none => rw [hfa] at hfb; exact ih (h₀ := .step h₀ .snd) (by simp [State.lookup, hlook]) hfb
  | left _ _ ih => exact ih (h₀ := .step h₀ .left) (by simp [State.lookup, hlook]) (by simpa [Val.findSharedLoan?] using hfb)
  | right _ _ ih => exact ih (h₀ := .step h₀ .right) (by simp [State.lookup, hlook]) (by simpa [Val.findSharedLoan?] using hfb)
  | borrowMut _ _ ih => exact ih (h₀ := .step h₀ .borrowMut) (by simp [State.lookup, hlook]) (by simpa [Val.findSharedLoan?] using hfb)
  | @loanShr ℓ' v₁ v₂ h_sub ih =>
    simp only [Val.findSharedLoan?] at hfb
    by_cases hℓ : ℓ' == ℓ
    · simp only [hℓ, ↓reduceIte, Option.some.injEq] at hfb; subst hfb
      exact .inr ⟨h₀, v₁, eq_of_beq hℓ ▸ hlook, h_sub.immValRelEnv hu
        (fun ℓ'' hc => hR ℓ'' (not_freshLoan_of_lookup hlook (by simp [Val.containsLoan, val_containsLoan_of_containsBorrowShrRes hc])))
        (fun σ hc => hsym σ (fun hf => by have h0 := State.containsSym_false_of_lookup_of_freshSym hf hlook; simp [Val.containsSym, hc] at h0))⟩
    · simp only [hℓ] at hfb; exact ih (h₀ := .step h₀ .loanShr) (by simp [State.lookup, hlook]) hfb

private theorem State.exists_abs_hole_of_mem {Ω : State} (hall : Ω.AllUniqueAbs)
    {B : RegionAbs} (hB : B ∈ Ω.abs) {r : Val} (hr : r ∈ B.vals) :
    ∃ h₀, Ω.lookup h₀ = some r := by
  have his : (Ω.findAbs? B.absId).isSome = Bool.true := List.find?_isSome.mpr ⟨B, hB, beq_self_eq_true _⟩
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp his
  have hCB := eq_of_find?_of_countP_le_one hC (hall.uniqueAbsAt B.absId) hB (beq_self_eq_true _)
  subst hCB
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hr
  exact ⟨.abs B.absId idx, by simp [State.lookup, hC, List.getElem?_eq_getElem hidx]⟩

private theorem reborrow_disj_pairs {Ω : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan}
    {v v_keep v_fresh : Val} {splits : List (Loan × Loan)}
    (hlook : Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω v v_keep v_fresh splits)
    (hfreshLoan : Ω.FreshLoan ℓ₁)
    (hfreshSplits : ∀ p ∈ splits, Ω.FreshLoan p.2) :
    ∀ p₁ ∈ (ℓ₀, ℓ₁) :: splits, ∀ p₂ ∈ (ℓ₀, ℓ₁) :: splits, p₁.2 ≠ p₂.1 := by
  intro p₁ hp₁ p₂ hp₂ heq
  have hf₁ : Ω.FreshLoan p₁.2 := by
    rcases List.mem_cons.mp hp₁ with rfl | hs
    · exact hfreshLoan
    · exact hfreshSplits p₁ hs
  have hnf₂ : ¬ Ω.FreshLoan p₂.1 := by
    rcases List.mem_cons.mp hp₂ with rfl | hs
    · exact not_freshLoan_of_lookup hlook (by simp [Val.containsLoan])
    · exact sharedReborrowVal_splits_disj hpart (h_v := .step h_loan .loanShr)
        (by simp [State.lookup, hlook]) hs
  exact hnf₂ (heq ▸ hf₁)

private theorem reborrow_stateImmStepEnv {S_a : EnvState} {Ω₁ Ω₃ : State}
    {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh u_upd : Val}
    {splits : List (Loan × Loan)} {absId : AbsId} {A_new : RegionAbs} {hv? : Option HLLC.Val}
    (hS_a : S_a.WF)
    (hS_b : (S_a.stepTo (Ω₃.pushAbs A_new)
      ((bindValSymsOptEnv v_fresh hv? S_a.ρ).set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))).WF)
    (hlook : S_a.Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_a.Ω v v_keep v_fresh splits)
    (hfreshLoan : S_a.FreshLoan ℓ₁)
    (hupd : S_a.Ω.update h_loan u_upd = some Ω₁)
    (hu_cases : u_upd = .loanShr ℓ₁ v_fresh ∨ u_upd = .loanShr ℓ₀ v_keep)
    (hA_vals : ∀ r ∈ A_new.vals, (∀ ℓ, r.findSharedLoan? ℓ = none) ∨ r = .loanShr ℓ₀ v_keep ∨ r = .loanShr ℓ₁ v_fresh)
    (heval : EvalHoleOrVal S_a.Ω S_a.ρ h_loan v hv?)
    (hfreshSplits : ∀ p ∈ splits, S_a.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrew₁₃ : StateRew ((ℓ₀, ℓ₁) :: splits) Ω₁ Ω₃) :
    StateImmStepEnv (ReborrowImmRel ℓ₀ ℓ₁ splits) S_a
      (S_a.stepTo (Ω₃.pushAbs A_new)
        ((bindValSymsOptEnv v_fresh hv? S_a.ρ).set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) := by
  let S_b := S_a.stepTo (Ω₃.pushAbs A_new)
    ((bindValSymsOptEnv v_fresh hv? S_a.ρ).set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))
  let R₀ : Loan → Loan → Prop := fun ℓ_x ℓ_y => ℓ_x = ℓ_y ∧ ℓ_y ≠ ℓ₁ ∧ ∀ p ∈ splits, ℓ_y ≠ p.2
  have hf₀ := State.findSharedLoanVal?_of_lookup_loanShr (hS_a.uniqueLoanShr ℓ₀) hlook (hS_a.wf_Ω.allUniqueAbs.uniqueAbsIn h_loan)
  obtain ⟨hv_v, hev_v⟩ := hS_a.evalVal_of_findSharedLoanVal? hf₀
  have hhv_eq := EvalHoleOrVal.of_evalVal_some hev_v heval
  have hR₀ : ∀ ℓ', ¬ S_a.Ω.FreshLoan ℓ' → R₀ ℓ' ℓ' := fun ℓ' hnf =>
    ⟨rfl, fun he => hnf (he ▸ hfreshLoan), fun p hp he => hnf (he ▸ hfreshSplits p hp)⟩
  have hsym_eq : ∀ σ, ¬ S_a.Ω.FreshSym σ → S_a.ρ.lookup? (symVar σ) = S_b.ρ.lookup? (symVar σ) := fun σ hnf => by
    have hnc : v_fresh.containsSym σ = Bool.false :=
      Bool.eq_false_iff.mpr fun hc => hnf (hpart.freshSym_of_containsSym_fresh hc)
    simp [S_b, hhv_eq, bindValSymsOptEnv, symVar_ne_backVar σ absId,
      lookup?_bindValSymsEnv_of_containsSym_false' hv_v S_a.ρ hnc]
  have hse : SymsEvalToImm S_b.ρ v_fresh hv_v :=
    hpart.symsEvalToImm_of_evalVal (ρ := S_a.ρ) hev_v fun σ _ => by
      simp [S_b, hhv_eq, bindValSymsOptEnv, symVar_ne_backVar σ absId]
  have hv_bor : ∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → R₀ ℓ' ℓ' := fun ℓ' hc =>
    hR₀ ℓ' (not_freshLoan_of_lookup hlook (by simp [Val.containsLoan, val_containsLoan_of_containsBorrowShrRes hc]))
  have hv_sym : ∀ σ, v.containsSym σ = Bool.true → S_a.ρ.lookup? (symVar σ) = S_b.ρ.lookup? (symVar σ) := fun σ hc =>
    hsym_eq σ fun hf => by have h0 := State.containsSym_false_of_lookup_of_freshSym hf hlook; simp [Val.containsSym, hc] at h0
  obtain ⟨hrel_k, hrel_f⟩ := hpart.immValRelEnv_keep_fresh (R := R₀) (S_b := S_b) hev_v hse hv_bor hv_sym
  have hu_upd : ImmValRelEnv R₀ S_a S_b (.loanShr ℓ₀ v) u_upd :=
    hu_cases.elim (fun he => he ▸ .loanShr_l (.loanShr_r hrel_f)) (fun he => he ▸ .loanShr_l (.loanShr_r hrel_k))
  obtain ⟨henv_upd, habs_upd⟩ := State.lookup_update_valHoleUpd (hS_a.wf_Ω.allUniqueAbs.uniqueAbsIn h_loan) hlook hupd
  have finish_hole : ∀ {ℓ_a ℓ_b h' w_a w_m w_b}, ReborrowImmRel ℓ₀ ℓ₁ splits ℓ_a ℓ_b →
      S_a.Ω.lookup h' = some (.loanShr ℓ_b w_a) → ImmValRelEnv R₀ S_a S_b w_a w_m →
      ValRew ((ℓ₀, ℓ₁) :: splits) w_m w_b →
      ∃ u_a, S_a.Ω.findSharedLoanVal? ℓ_a = some u_a ∧ ImmValRelEnv (ReborrowImmRel ℓ₀ ℓ₁ splits) S_a S_b u_a w_b := by
    intro ℓ_a ℓ_b h' w_a w_m w_b hR hh' hrel hrew
    have hnf := not_freshLoan_of_lookup (ℓ := ℓ_b) hh' (by simp [Val.containsLoan])
    rcases hR with ⟨rfl, _, _⟩ | ⟨_, rfl⟩ | hs
    · exact ⟨w_a, State.findSharedLoanVal?_of_lookup_loanShr (hS_a.uniqueLoanShr ℓ_a) hh'
        (hS_a.wf_Ω.allUniqueAbs.uniqueAbsIn h'), ImmValRelEnv.of_valRew hrel hrew⟩
    · exact False.elim (hnf hfreshLoan)
    · exact False.elim (hnf (hfreshSplits _ hs))
  have finish_kf : ∀ {ℓ_a ℓ_b w_m w_b}, ReborrowImmRel ℓ₀ ℓ₁ splits ℓ_a ℓ_b →
      ((Val.loanShr ℓ₀ v_keep).findSharedLoan? ℓ_b = some w_m ∨ (Val.loanShr ℓ₁ v_fresh).findSharedLoan? ℓ_b = some w_m) →
      ValRew ((ℓ₀, ℓ₁) :: splits) w_m w_b →
      ∃ u_a, S_a.Ω.findSharedLoanVal? ℓ_a = some u_a ∧ ImmValRelEnv (ReborrowImmRel ℓ₀ ℓ₁ splits) S_a S_b u_a w_b := by
    intro ℓ_a ℓ_b w_m w_b hR hkf hrew
    have hvkf : v_keep.findSharedLoan? ℓ_b = some w_m ∨ v_fresh.findSharedLoan? ℓ_b = some w_m ∨
        (ℓ_b = ℓ₀ ∧ w_m = v_keep) ∨ (ℓ_b = ℓ₁ ∧ w_m = v_fresh) := by
      rcases hkf with hk | hf
      · simp only [Val.findSharedLoan?] at hk
        by_cases hℓ : ℓ₀ == ℓ_b
        · simp only [hℓ, ↓reduceIte, Option.some.injEq] at hk; exact .inr (.inr (.inl ⟨(eq_of_beq hℓ).symm, hk.symm⟩))
        · simp only [hℓ] at hk; exact .inl hk
      · simp only [Val.findSharedLoan?] at hf
        by_cases hℓ : ℓ₁ == ℓ_b
        · simp only [hℓ, ↓reduceIte, Option.some.injEq] at hf; exact .inr (.inr (.inr ⟨(eq_of_beq hℓ).symm, hf.symm⟩))
        · simp only [hℓ] at hf; exact .inr (.inl hf)
    rcases hvkf with hk | hf | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨ℓ_x, hs, wa, hmx, hlx, hrx⟩ := hpart.findSharedLoan?_keep_fresh hev_v hse
        (h_v := .step h_loan .loanShr) (by simp [State.lookup, hlook]) hv_bor hv_sym (.inl hk)
      rcases hmx with rfl | hsp
      · exact finish_hole hR hlx hrx hrew
      · rcases hR with ⟨_, _, hns⟩ | ⟨_, rfl⟩ | hsp'
        · exact False.elim (hns _ hsp rfl)
        · exact False.elim (hneSplits _ hsp rfl)
        · have he := nodup_map_snd_eq hnodupSplits hsp' hsp; subst he
          exact ⟨wa, State.findSharedLoanVal?_of_lookup_loanShr (hS_a.uniqueLoanShr _) hlx
            (hS_a.wf_Ω.allUniqueAbs.uniqueAbsIn hs), ImmValRelEnv.of_valRew hrx hrew⟩
    · obtain ⟨ℓ_x, hs, wa, hmx, hlx, hrx⟩ := hpart.findSharedLoan?_keep_fresh hev_v hse
        (h_v := .step h_loan .loanShr) (by simp [State.lookup, hlook]) hv_bor hv_sym (.inr hf)
      rcases hmx with rfl | hsp
      · exact finish_hole hR hlx hrx hrew
      · rcases hR with ⟨_, _, hns⟩ | ⟨_, rfl⟩ | hsp'
        · exact False.elim (hns _ hsp rfl)
        · exact False.elim (hneSplits _ hsp rfl)
        · have he := nodup_map_snd_eq hnodupSplits hsp' hsp; subst he
          exact ⟨wa, State.findSharedLoanVal?_of_lookup_loanShr (hS_a.uniqueLoanShr _) hlx
            (hS_a.wf_Ω.allUniqueAbs.uniqueAbsIn hs), ImmValRelEnv.of_valRew hrx hrew⟩
    · rcases hR with ⟨rfl, _, _⟩ | ⟨rfl, _⟩ | hsp
      · exact ⟨v, hf₀, ImmValRelEnv.of_valRew hrel_k hrew⟩
      · exact ⟨v, hf₀, ImmValRelEnv.of_valRew hrel_k hrew⟩
      · exact False.elim (not_freshLoan_of_lookup hlook (by simp [Val.containsLoan]) (hfreshSplits _ hsp))
    · rcases hR with ⟨_, hne, _⟩ | ⟨rfl, _⟩ | hsp
      · exact False.elim (hne rfl)
      · exact ⟨v, hf₀, ImmValRelEnv.of_valRew hrel_f hrew⟩
      · exact False.elim (hneSplits _ hsp rfl)
  refine ⟨fun x v_b hvb => ?_, fun {ℓ_a ℓ_b w_b} hR hfind => ?_⟩
  · obtain ⟨v_m, hvm, hrew_v⟩ := hrew₁₃.1 (.var x) v_b hvb
    rcases henv_upd (.var x) v_m hvm with hsame | ⟨v_a, hva, hvupd⟩
    · exact ⟨v_m, hsame, ImmValRelEnv.of_valRew (ImmValRelEnv.refl_of_borrow_sym
        (fun ℓ hc => hR₀ ℓ (not_freshLoan_of_containsBorrowShrRes (.inl ⟨.var x, v_m, hsame, hc⟩)))
        (fun σ hc => hsym_eq σ fun hf => hf (.inl ⟨.var x, v_m, hsame, hc⟩))) hrew_v⟩
    · exact ⟨v_a, hva, ImmValRelEnv.of_valRew (hvupd.immValRelEnv hu_upd
        (fun ℓ hc => hR₀ ℓ (not_freshLoan_of_containsBorrowShrRes (.inl ⟨.var x, v_a, hva, hc⟩)))
        (fun σ hc => hsym_eq σ fun hf => hf (.inl ⟨.var x, v_a, hva, hc⟩))) hrew_v⟩
  · have run_r₁ : ∀ {h₀ r₁ w_m},
        (S_a.Ω.lookup h₀ = some r₁ ∨ ∃ r_a, S_a.Ω.lookup h₀ = some r_a ∧ ValHoleUpd (.loanShr ℓ₀ v) u_upd r_a r₁) →
        r₁.findSharedLoan? ℓ_b = some w_m → ValRew ((ℓ₀, ℓ₁) :: splits) w_m w_b →
        ∃ u_a, S_a.Ω.findSharedLoanVal? ℓ_a = some u_a ∧ ImmValRelEnv (ReborrowImmRel ℓ₀ ℓ₁ splits) S_a S_b u_a w_b := by
      intro h₀ r₁ w_m hor hfm hrew_w
      rcases hor with hsame | ⟨r_a, hra, hvupd⟩
      · obtain ⟨h', hh'⟩ := exists_hole_of_findSharedLoan? (Ω := S_a.Ω) hsame hfm
        exact finish_hole hR hh' (ImmValRelEnv.refl_of_borrow_sym
          (fun ℓ' hc => hR₀ ℓ' (not_freshLoan_of_lookup hh' (by simp [Val.containsLoan, val_containsLoan_of_containsBorrowShrRes hc])))
          (fun σ hc => hsym_eq σ fun hf => by have h0 := State.containsSym_false_of_lookup_of_freshSym hf hh'; simp [Val.containsSym, hc] at h0)) hrew_w
      · rcases hvupd.findSharedLoan?_or_hole hra hu_upd hR₀ hsym_eq hfm with hu_f | ⟨h', wa, hh', hrel⟩
        · exact finish_kf hR (hu_cases.elim (fun he => .inr (he ▸ hu_f)) (fun he => .inl (he ▸ hu_f))) hrew_w
        · exact finish_hole hR hh' hrel hrew_w
    rcases (State.findSharedLoanVal?_eq_some_iff (hS_b.uniqueLoanShr ℓ_b)).mp hfind with
      ⟨id, r₃, hg₃, hf₃⟩ | ⟨B_b, hB_b, r₃, hr₃, hf₃⟩
    · obtain ⟨r₁, hg₁, hrr⟩ := hrew₁₃.1 id r₃ hg₃
      obtain ⟨w_m, hfm, hrew_w⟩ := (hrr.findSharedLoan?_back ℓ_b).1 w_b hf₃
      exact run_r₁ (h₀ := .id id) (henv_upd id r₁ hg₁) hfm hrew_w
    · simp only [EnvState.stepTo, State.pushAbs, List.mem_append, List.mem_singleton] at hB_b
      rcases hB_b with hB₃ | rfl
      · obtain ⟨B₁, hB₁, r₁, hr₁, hrr⟩ := hrew₁₃.2 B_b hB₃ r₃ hr₃
        obtain ⟨w_m, hfm, hrew_w⟩ := (hrr.findSharedLoan?_back ℓ_b).1 w_b hf₃
        rcases habs_upd B₁ hB₁ r₁ hr₁ with ⟨B_a, hB_a, hr_a⟩ | ⟨B_a, hB_a, r_a, hr_a, hvupd⟩
        · obtain ⟨h₀, hh₀⟩ := State.exists_abs_hole_of_mem hS_a.wf_Ω.allUniqueAbs hB_a hr_a
          exact run_r₁ (.inl hh₀) hfm hrew_w
        · obtain ⟨h₀, hh₀⟩ := State.exists_abs_hole_of_mem hS_a.wf_Ω.allUniqueAbs hB_a hr_a
          exact run_r₁ (.inr ⟨r_a, hh₀, hvupd⟩) hfm hrew_w
      · rcases hA_vals r₃ hr₃ with hnone | rfl | rfl
        · rw [hnone ℓ_b] at hf₃; cases hf₃
        · exact finish_kf hR (.inl hf₃) (.refl w_b)
        · exact finish_kf hR (.inr hf₃) (.refl w_b)

private theorem StateImmStepEnv.of_var_and_find_eq {S_a S_b : EnvState} (hS_a : S_a.WF)
    (hvar : ∀ x, S_b.Ω (.var x) = S_a.Ω (.var x))
    (hfind : ∀ ℓ, S_b.Ω.findSharedLoanVal? ℓ = S_a.Ω.findSharedLoanVal? ℓ)
    (hsym : ∀ σ, ¬ S_a.Ω.FreshSym σ → S_a.ρ.lookup? (symVar σ) = S_b.ρ.lookup? (symVar σ)) :
    StateImmStepEnv Eq S_a S_b := by
  refine ⟨fun x v_b hvb => ?_, fun {ℓ_a ℓ_b w_b} hR hfb => ?_⟩
  · rw [hvar x] at hvb
    exact ⟨v_b, hvb, ImmValRelEnv.refl_of_borrow_sym (fun _ _ => rfl)
      (fun σ hc => hsym σ fun hf => hf (.inl ⟨.var x, v_b, hvb, hc⟩))⟩
  · subst hR; rw [hfind ℓ_a] at hfb
    obtain ⟨h₀, hh₀⟩ := State.exists_lookup_of_findSharedLoanVal? hS_a.wf_Ω.allUniqueAbs (hS_a.uniqueLoanShr ℓ_a) hfb
    exact ⟨w_b, hfb, ImmValRelEnv.refl_of_borrow_sym (fun _ _ => rfl)
      (fun σ hc => hsym σ fun hf => by have h0 := State.containsSym_false_of_lookup_of_freshSym hf hh₀; simp [Val.containsSym, hc] at h0)⟩

private theorem immValRelEnv_substLoan {S_a : EnvState} {ℓ_new ℓ_old : Loan} {v : Val}
    (hbor : ∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → ℓ' ≠ ℓ_new) :
    ImmValRelEnv (fun ℓ_x ℓ_y => ℓ_y = (if ℓ_x == ℓ_old then ℓ_new else ℓ_x) ∧ ℓ_x ≠ ℓ_new)
      S_a (S_a.stepTo (S_a.Ω.substLoan ℓ_new ℓ_old) S_a.ρ) v (v.substLoan ℓ_new ℓ_old) := by
  induction v with
  | lit l => exact .lit l
  | bot τ => exact .bot τ (.bot τ) rfl
  | loanMut ℓ τ => exact .loanMut _ τ (.loanMut ℓ τ) rfl
  | sym σ τ => exact .sym_eq σ τ rfl
  | ignored τ => exact .ignored τ (.ignored τ) rfl
  | borrowRes ℓ _ => exact .borrowRes ℓ _
  | borrowShr ℓ _ => exact .borrowShr ⟨rfl, hbor ℓ (by simp [Val.containsBorrowShrRes])⟩
  | pair a b iha ihb =>
    exact .pair (iha fun ℓ' c => hbor ℓ' (by simp [Val.containsBorrowShrRes, c]))
      (ihb fun ℓ' c => hbor ℓ' (by simp [Val.containsBorrowShrRes, c]))
  | left _ τ ih => exact .left τ (ih fun ℓ' c => hbor ℓ' (by simpa [Val.containsBorrowShrRes] using c))
  | right _ τ ih => exact .right τ (ih fun ℓ' c => hbor ℓ' (by simpa [Val.containsBorrowShrRes] using c))
  | borrowMut _ _ ih => exact .borrowMut (ih fun ℓ' c => hbor ℓ' (by simpa [Val.containsBorrowShrRes] using c))
  | loanShr _ _ ih => exact .loanShr_l (.loanShr_r (ih fun ℓ' c => hbor ℓ' (by simpa [Val.containsBorrowShrRes] using c)))

private theorem StateImmStepEnv.of_substLoan {S_a : EnvState} {ℓ_new ℓ_old : Loan}
    (hS_a : S_a.WF) (hS_b : (S_a.stepTo (S_a.Ω.substLoan ℓ_new ℓ_old) S_a.ρ).WF)
    (hfresh : S_a.FreshLoan ℓ_new) :
    StateImmStepEnv (fun ℓ_x ℓ_y => ℓ_y = (if ℓ_x == ℓ_old then ℓ_new else ℓ_x) ∧ ℓ_x ≠ ℓ_new)
      S_a (S_a.stepTo (S_a.Ω.substLoan ℓ_new ℓ_old) S_a.ρ) := by
  have hz := isZeroOf_countLoanShr_of_freshLoan hfresh
  refine ⟨fun x v_b hvb => ?_, fun {ℓ_a ℓ_b w_b} ⟨heq, hne⟩ hfb => ?_⟩
  · dsimp [EnvState.stepTo] at hvb; rw [State.substLoan_apply] at hvb
    obtain ⟨v_a, hva, rfl⟩ := Option.map_eq_some_iff.mp hvb
    exact ⟨v_a, hva, immValRelEnv_substLoan fun ℓ' hc he =>
      not_freshLoan_of_containsBorrowShrRes (.inl ⟨.var x, v_a, hva, hc⟩) (he ▸ hfresh)⟩
  · subst heq
    rcases (State.findSharedLoanVal?_eq_some_iff (hS_b.uniqueLoanShr _)).mp hfb with
      ⟨id, r_b, hg_b, hf_b⟩ | ⟨B_b, hB_b, r_b, hr_b, hf_b⟩
    · dsimp [EnvState.stepTo] at hg_b; rw [State.substLoan_apply] at hg_b
      obtain ⟨r_a, hg_a, rfl⟩ := Option.map_eq_some_iff.mp hg_b
      rw [Val.findSharedLoan?_substLoan (hz.1 id r_a hg_a) hne] at hf_b
      obtain ⟨w_a, hf_a, rfl⟩ := Option.map_eq_some_iff.mp hf_b
      exact ⟨w_a, (State.findSharedLoanVal?_eq_some_iff (hS_a.uniqueLoanShr ℓ_a)).mpr (.inl ⟨id, r_a, hg_a, hf_a⟩),
        immValRelEnv_substLoan fun ℓ' hc he => not_freshLoan_of_containsBorrowShrRes
          (.inl ⟨id, r_a, hg_a, Val.containsBorrowShrRes_of_findSharedLoan? hf_a hc⟩) (he ▸ hfresh)⟩
    · simp only [EnvState.stepTo, State.substLoan, List.mem_map] at hB_b
      obtain ⟨B_a, hB_a, rfl⟩ := hB_b
      simp only [RegionAbs.substLoan, List.mem_map] at hr_b
      obtain ⟨r_a, hr_a, rfl⟩ := hr_b
      have hzz := list_sum_eq_zero_iff.mp (list_sum_eq_zero_iff.mp hz.2 _ (List.mem_map.mpr ⟨B_a, hB_a, rfl⟩))
        _ (List.mem_map.mpr ⟨r_a, hr_a, rfl⟩)
      rw [Val.findSharedLoan?_substLoan hzz hne] at hf_b
      obtain ⟨w_a, hf_a, rfl⟩ := Option.map_eq_some_iff.mp hf_b
      exact ⟨w_a, (State.findSharedLoanVal?_eq_some_iff (hS_a.uniqueLoanShr ℓ_a)).mpr (.inr ⟨B_a, hB_a, r_a, hr_a, hf_a⟩),
        immValRelEnv_substLoan fun ℓ' hc he => not_freshLoan_of_containsBorrowShrRes
          (.inr ⟨B_a, hB_a, List.any_eq_true.mpr ⟨r_a, hr_a, Val.containsBorrowShrRes_of_findSharedLoan? hf_a hc⟩⟩) (he ▸ hfresh)⟩

private theorem ImmReadBool.pullback {S_a S_b : EnvState} {p : Place} {b : Bool}
    (hS_a : S_a.WF) (hrel : StateRelEnv S_a S_b) (hr : ImmReadBool S_b p b) :
    ImmReadBool S_a p b := by
  induction hrel with
  | refl _ => exact hr
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁ hS_a (ih₂ (h₁.preserves_wf hS_a) hr)
  | @envEquiv Ω ρ₀ ρ₁ hsym habs hlive htmp =>
    exact hr.of_stateImmStepEnv hS_a ((StateRelEnv.envEquiv hsym habs hlive htmp).preserves_wf hS_a)
      (StateImmStepEnv.of_var_and_find_eq hS_a (fun _ => rfl) (fun _ => rfl)
        fun σ hnf => let ⟨_, h₀, h₁⟩ := hsym σ hnf; h₀.trans h₁.symm)
  | @toSymbolic S₀ Ω_r h v σ τ hv hlook hplain hfresh hupd heval hsize hty huniq =>
    have hS_b := (StateRelEnv.toSymbolic hlook hplain hfresh hupd heval hsize hty huniq).preserves_wf hS_a
    exact hr.of_stateImmStepEnv hS_a hS_b (StateImmStepEnv.of_hole_update (R := Eq) hS_a hS_b hlook hupd
      (.sym_eval σ τ v hplain hsize hty (by simp) heval) (fun _ _ => rfl) id
      (fun σ' hnf => by
        have hne : symVar σ' ≠ symVar σ := mt symVar_inj.mp fun he => hnf (he ▸ hfresh)
        simp [hne])
      (fun _ => rfl) (fun _ _ hg => .inl hg) rfl (fun _ _ _ _ hf => by simp [Val.findSharedLoan?] at hf))
  | @moveValue S₀ Ω₁ h v u τ hv? ρ' hlook hno hnb hna hupd hfresh heval href hsize hnotBot hty =>
    have hS_b := (StateRelEnv.moveValue hlook hno hnb hna hupd hfresh heval href hsize hnotBot hty).preserves_wf hS_a
    have hsym : ∀ σ, S₀.ρ.lookup? (symVar σ) = ρ'.lookup? (symVar σ) := fun σ =>
      ((href.lookup?_symVar σ).trans (HLLCEnv.lookup?_setOpt_of_ne S₀.ρ (anonVar_ne_symVar u σ).symm hv?)).symm
    refine hr.of_stateImmStepEnv hS_a hS_b (StateImmStepEnv.of_hole_update (R := Eq) hS_a hS_b hlook hupd
      (.bot τ v hsize) (fun _ _ => rfl) id (fun σ _ => hsym σ) (fun x => State.set_ne _ _ nofun)
      (fun id r_b hg => ?_) rfl (fun _ _ _ _ hf => by simp [Val.findSharedLoan?] at hf))
    by_cases he : id = .unnamed u
    · subst he; dsimp [EnvState.stepTo] at hg; rw [State.set_self] at hg; cases hg
      refine .inr ⟨v, hlook, fun ℓ z_b hf => ?_⟩
      obtain ⟨h', hh'⟩ := exists_hole_of_findSharedLoan? (Ω := S₀.Ω) hlook hf
      exact ⟨z_b, State.findSharedLoanVal?_of_lookup_loanShr (hS_a.uniqueLoanShr ℓ) hh'
        (hS_a.wf_Ω.allUniqueAbs.uniqueAbsIn h'), ImmValRelEnv.refl_of_borrow_sym (fun _ _ => rfl) (fun σ _ => hsym σ)⟩
    · exact .inl (by simpa [EnvState.stepTo, State.set_ne _ _ he] using hg)
  | @toAbs S₀ u v As e_src ρ_out hlook hsrc htoAbs hnodup hfresh =>
    have hS_b := (StateRelEnv.toAbs hlook hsrc htoAbs hnodup hfresh).preserves_wf hS_a
    have htsym : ∀ {e₀ v₀ As₀ ρ₀ i ρ₁}, ToAbsEnv e₀ v₀ As₀ ρ₀ i ρ₁ → ∀ σ, ρ₁.lookup? (symVar σ) = ρ₀.lookup? (symVar σ) := by
      intro e₀ v₀ As₀ ρ₀ i ρ₁ ht
      induction ht with
      | empty _ => exact fun _ => rfl
      | sumLeft _ ih | sumRight _ ih => exact ih
      | pair _ _ _ ihl ihr => exact fun σ => (ihr σ).trans (ihl σ)
      | plain a _ _ | sharedBorrow a _ _ _ | mutLoan a _ _ _ => exact fun σ => by simp [symVar_ne_backVar σ a]
      | sharedLoan a _ _ _ => exact fun σ => by dsimp [applyToAbsSharedLoanEnv]; simp [symVar_ne_backVar σ a]
      | mutBorrow a _ _ _ _ _ _ => exact fun σ => by dsimp [applyToAbsMutBorrowEnv]; simp [symVar_ne_backVar σ a]
    exact hr.of_stateImmStepEnv hS_a hS_b (StateImmStepEnv.of_var_and_find_eq hS_a
      (fun _ => by simp [EnvState.stepTo, State.pushAbsList_apply, State.erase_apply])
      (fun ℓ => findSharedLoanVal?_toAbs hS_a.uniqueLoanShr hlook htoAbs.toToAbs ℓ)
      (fun σ _ => ((htsym htoAbs σ).trans (by simp [(anonVar_ne_symVar u σ).symm])).symm))
  | @mergeAbs S₀ A₀ A₁ A ρ_out hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    have hS_b := (StateRelEnv.mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut).preserves_wf hS_a
    cases hmerge with | mk hm =>
      exact hr.of_stateImmStepEnv hS_a hS_b (StateImmStepEnv.of_var_and_find_eq hS_a (fun _ => rfl)
        (fun ℓ => findSharedLoanVal?_mergeAbs hS_a.wf_Ω.allUniqueAbs hS_a.uniqueLoanShr hA₀ hA₁ hne hm ℓ)
        (fun σ _ => by dsimp [EnvState.stepTo, applyMergeAbsHLLC]; simp [symVar_ne_backVar]))
  | @clearAbs S₀ A hA hempty huniq =>
    have hS_b := (StateRelEnv.clearAbs hA hempty huniq).preserves_wf hS_a
    exact hr.of_stateImmStepEnv hS_a hS_b (StateImmStepEnv.of_var_and_find_eq hS_a (fun _ => rfl)
      (fun ℓ => findSharedLoanVal?_clearAbs hS_a.wf_Ω.allUniqueAbs hS_a.uniqueLoanShr hA hempty ℓ)
      (fun σ _ => by dsimp [EnvState.stepTo]; simp [symVar_ne_backVar]))
  | @freshMutLoan S₀ Ω₁ h v ℓ₀ τ u hv? ρ' hlook hfreshLoan hupd hfreshAnon heval href hsize hns hna hty =>
    have hS_b := (StateRelEnv.freshMutLoan hlook hfreshLoan hupd hfreshAnon heval href hsize hns hna hty).preserves_wf hS_a
    have hsym : ∀ σ, S₀.ρ.lookup? (symVar σ) = ρ'.lookup? (symVar σ) := fun σ =>
      ((href.lookup?_symVar σ).trans ((initFreshMutLoanRootEnv_lookup?_symVar h v τ _ σ).trans
        (HLLCEnv.lookup?_setOpt_of_ne S₀.ρ (anonVar_ne_symVar u σ).symm hv?))).symm
    refine hr.of_stateImmStepEnv hS_a hS_b (StateImmStepEnv.of_hole_update (R := Eq) hS_a hS_b hlook hupd
      (.loanMut ℓ₀ τ v hsize) (fun _ _ => rfl) id (fun σ _ => hsym σ) (fun x => State.set_ne _ _ nofun)
      (fun id r_b hg => ?_) rfl (fun _ _ _ _ hf => by simp [Val.findSharedLoan?] at hf))
    by_cases he : id = .unnamed u
    · subst he; dsimp [EnvState.stepTo] at hg; rw [State.set_self] at hg; cases hg
      refine .inr ⟨v, hlook, fun ℓ z_b hf => ?_⟩
      obtain ⟨h', hh'⟩ := exists_hole_of_findSharedLoan? (Ω := S₀.Ω) hlook (by simpa [Val.findSharedLoan?] using hf)
      exact ⟨z_b, State.findSharedLoanVal?_of_lookup_loanShr (hS_a.uniqueLoanShr ℓ) hh'
        (hS_a.wf_Ω.allUniqueAbs.uniqueAbsIn h'), ImmValRelEnv.refl_of_borrow_sym (fun _ _ => rfl) (fun σ _ => hsym σ)⟩
    · exact .inl (by simpa [EnvState.stepTo, State.set_ne _ _ he] using hg)
  | @freshSharedLoan S₀ Ω_r h v ℓ₀ hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan =>
    have hS_b := (StateRelEnv.freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan).preserves_wf hS_a
    let R_fsl : Loan → Loan → Prop := fun a b => a = b ∧ b ≠ ℓ₀
    have hR_all : ∀ ℓ, S₀.Ω.containsBorrowShrRes ℓ → R_fsl ℓ ℓ := fun ℓ hc =>
      ⟨rfl, fun he => not_freshLoan_of_containsBorrowShrRes hc (he ▸ hfreshLoan)⟩
    refine hr.of_stateImmStepEnv hS_a hS_b (StateImmStepEnv.of_hole_update (R := R_fsl) hS_a hS_b hlook hupd
      (.loanShr_r (ImmValRelEnv.refl_of_borrow_sym
        (fun ℓ hc => ⟨rfl, fun he => not_freshLoan_of_lookup hlook (val_containsLoan_of_containsBorrowShrRes hc) (he ▸ hfreshLoan)⟩)
        (fun _ _ => rfl)))
      hR_all And.left (fun _ _ => rfl) (fun _ => rfl) (fun _ _ hg => .inl hg) rfl
      (fun ℓ_a ℓ z_b hR hf => ?_))
    rcases hR with ⟨rfl, hne⟩
    simp only [Val.findSharedLoan?, beq_false_of_ne (Ne.symm hne)] at hf
    obtain ⟨h', hh'⟩ := exists_hole_of_findSharedLoan? (Ω := S₀.Ω) hlook hf
    exact ⟨z_b, State.findSharedLoanVal?_of_lookup_loanShr (hS_a.uniqueLoanShr ℓ_a) hh'
      (hS_a.wf_Ω.allUniqueAbs.uniqueAbsIn h'), ImmValRelEnv.refl_of_borrow_sym
      (fun ℓ' hc => ⟨rfl, fun he => not_freshLoan_of_lookup hh'
        (by simp [Val.containsLoan, val_containsLoan_of_containsBorrowShrRes hc]) (he ▸ hfreshLoan)⟩)
      (fun _ _ => rfl)⟩
  | @reborrowMutBorrow S₀ Ω₁ h ℓ₀ ℓ₁ v τ u hv? hlook hfreshLoan hupd hfreshAnon heval hsize huniq hty =>
    have hS_b := (StateRelEnv.reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon heval hsize huniq hty).preserves_wf hS_a
    have hsym : ∀ σ, S₀.ρ.lookup? (symVar σ) = (S₀.ρ.setOpt (anonVar u) hv?).lookup? (symVar σ) := fun σ =>
      (HLLCEnv.lookup?_setOpt_of_ne S₀.ρ (anonVar_ne_symVar u σ).symm hv?).symm
    change S₀.Ω.lookup h = _ at hlook
    refine hr.of_stateImmStepEnv hS_a hS_b (StateImmStepEnv.of_hole_update (R := Eq) hS_a hS_b hlook hupd
      (.borrowMut (ImmValRelEnv.refl_of_borrow_sym (fun _ _ => rfl) (fun σ _ => hsym σ)))
      (fun _ _ => rfl) id (fun σ _ => hsym σ) (fun x => State.set_ne _ _ nofun)
      (fun id r_b hg => ?_) rfl (fun ℓ_a ℓ z_b hR hf => ?_))
    · by_cases he : id = .unnamed u
      · subst he; dsimp [EnvState.stepTo] at hg; rw [State.set_self] at hg; cases hg
        exact .inr ⟨_, hlook, fun _ _ hf => by simp [Val.findSharedLoan?] at hf⟩
      · exact .inl (by simpa [EnvState.stepTo, State.set_ne _ _ he] using hg)
    · subst hR
      obtain ⟨h', hh'⟩ := exists_hole_of_findSharedLoan? (Ω := S₀.Ω) (h₀ := .step h .borrowMut) (z := v)
        (by simp [State.lookup, hlook]) (by simpa [Val.findSharedLoan?] using hf)
      exact ⟨z_b, State.findSharedLoanVal?_of_lookup_loanShr (hS_a.uniqueLoanShr ℓ_a) hh'
        (hS_a.wf_Ω.allUniqueAbs.uniqueAbsIn h'), ImmValRelEnv.refl_of_borrow_sym (fun _ _ => rfl) (fun σ _ => hsym σ)⟩
  | @freshSharedBorrow S₀ h ℓ₀ v u τ hv? hlook hfreshAnon heval hty =>
    have hS_b := (StateRelEnv.freshSharedBorrow hlook hfreshAnon heval hty).preserves_wf hS_a
    exact hr.of_stateImmStepEnv hS_a hS_b (StateImmStepEnv.of_var_and_find_eq hS_a
      (fun _ => State.set_ne _ _ nofun)
      (fun ℓ => State.findSharedLoanVal?_eq_of_set_no_loanShr (hS_a.uniqueLoanShr ℓ)
        (fun w hw => by rw [show S₀.Ω (.unnamed u) = none from hfreshAnon] at hw; cases hw) rfl)
      (fun σ _ => (HLLCEnv.lookup?_setOpt_of_ne S₀.ρ (anonVar_ne_symVar u σ).symm hv?).symm))
  | @reborrowSharedLoan S₀ Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_k v_f splits absId regions hv?
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut hni hui huniq hfs hnes hns hrewS =>
    have hS_b := (StateRelEnv.reborrowSharedLoan (regions := regions) hlook hpart hfreshLoan hfreshAbs hupd
      hnoLoanShr hrew heval hnoMut hni hui huniq hfs hnes hns hrewS).preserves_wf hS_a
    have hdisj := reborrow_disj_pairs hlook hpart hfreshLoan hfs
    exact hr.of_stateImmStepEnv hS_a hS_b (reborrow_stateImmStepEnv hS_a hS_b hlook hpart hfreshLoan hupd
      (.inl rfl) (fun r hm => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl; exact .inl (fun _ => rfl); exact .inr (.inl rfl))
      heval hfs hnes hns ((StateRew.of_rewriteBorrowShrRes hdisj (.head _) hrew).trans hdisj
        (StateRew.of_rewriteBorrowShrList hdisj (fun _ hp => List.Mem.tail _ hp) hrewS)))
  | @reborrowSharedBorrow S₀ Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_k v_f splits absId regions hv?
      hloan hpart hfreshLoan hfreshAbs hupd hrew heval hni hui huniq hfs hnes hns hrewS =>
    have hS_b := (StateRelEnv.reborrowSharedBorrow (regions := regions) hloan hpart hfreshLoan hfreshAbs hupd
      hrew heval hni hui huniq hfs hnes hns hrewS).preserves_wf hS_a
    have hdisj := reborrow_disj_pairs hloan hpart hfreshLoan hfs
    exact hr.of_stateImmStepEnv hS_a hS_b (reborrow_stateImmStepEnv hS_a hS_b hloan hpart hfreshLoan hupd
      (.inr rfl) (fun r hm => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl; exact .inl (fun _ => rfl); exact .inr (.inr rfl))
      heval hfs hnes hns ((StateRew.of_rewriteBorrowShr hdisj (.head _) hrew).trans hdisj
        (StateRew.of_rewriteBorrowShrList hdisj (fun _ hp => List.Mem.tail _ hp) hrewS)))
  | @absEndSharedLoan S₀ Ω_r h ℓ₀ v hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    have hS_b := (StateRelEnv.absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq).preserves_wf hS_a
    change S₀.Ω.lookup h = _ at hlook
    refine hr.of_stateImmStepEnv hS_a hS_b (StateImmStepEnv.of_hole_update (R := Eq) hS_a hS_b hlook hupd
      (.loanShr_l (ImmValRelEnv.refl_of_borrow_sym (fun _ _ => rfl) (fun _ _ => rfl)))
      (fun _ _ => rfl) id (fun _ _ => rfl) (fun _ => rfl) (fun _ _ hg => .inl hg) rfl (fun ℓ_a ℓ z_b hR hf => ?_))
    subst hR
    obtain ⟨h', hh'⟩ := exists_hole_of_findSharedLoan? (Ω := S₀.Ω) (h₀ := .step h .loanShr) (z := v)
      (by simp [State.lookup, hlook]) hf
    exact ⟨z_b, State.findSharedLoanVal?_of_lookup_loanShr (hS_a.uniqueLoanShr ℓ_a) hh'
      (hS_a.wf_Ω.allUniqueAbs.uniqueAbsIn h'), ImmValRelEnv.refl_of_borrow_sym (fun _ _ => rfl) (fun _ _ => rfl)⟩
  | absEndDupSharedBorrow hA hvals hloan huniq =>
    have hS_b := (StateRelEnv.absEndDupSharedBorrow hA hvals hloan huniq).preserves_wf hS_a
    refine hr.of_stateImmStepEnv hS_a hS_b (StateImmStepEnv.of_var_and_find_eq hS_a (fun _ => rfl)
      (fun ℓ => findSharedLoanVal?_updateAbsVals hS_a.uniqueLoanShr hA huniq
        (by simp [hvals, listSumCnt, Val.countLoanShr]) fun w => ?_) (fun _ _ => rfl))
    simp only [hvals, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨by rintro ⟨z, (hp | rfl) | hs, hf⟩; exact ⟨z, .inl (.inl hp), hf⟩; simp [Val.findSharedLoan?] at hf; exact ⟨z, .inr hs, hf⟩,
      by rintro ⟨z, (hp | rfl | rfl) | hs, hf⟩; exact ⟨z, .inl (.inl hp), hf⟩; simp [Val.findSharedLoan?] at hf; simp [Val.findSharedLoan?] at hf; exact ⟨z, .inr hs, hf⟩⟩
  | @absClearValue _ A v _ _ hA hplain hvals huniq =>
    have hS_b := (StateRelEnv.absClearValue hA hplain hvals huniq).preserves_wf hS_a
    refine hr.of_stateImmStepEnv hS_a hS_b (StateImmStepEnv.of_var_and_find_eq hS_a (fun _ => rfl)
      (fun ℓ => findSharedLoanVal?_updateAbsVals hS_a.uniqueLoanShr hA huniq
        (by simp [hvals, listSumCnt]) fun w => ?_) (fun _ _ => rfl))
    have hnone : ∀ u : Val, u.hasNoLoansOrBorrows = Bool.true → u.findSharedLoan? ℓ = none := by
      intro u hu; induction u with
      | lit _ | sym _ _ | bot _ | ignored _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ => rfl
      | left _ _ ih | right _ _ ih => exact ih hu
      | pair a b iha ihb =>
        simp only [Val.hasNoLoansOrBorrows, Bool.and_eq_true] at hu
        simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, iha hu.1, ihb hu.2]
      | borrowMut _ _ _ | loanShr _ _ _ => simp [Val.hasNoLoansOrBorrows] at hu
    simp only [hvals, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨by rintro ⟨z, hp | hs, hf⟩; exact ⟨z, .inl (.inl hp), hf⟩; exact ⟨z, .inr hs, hf⟩,
      by rintro ⟨z, (hp | rfl) | hs, hf⟩; exact ⟨z, .inl hp, hf⟩; simp [hnone z hplain] at hf; exact ⟨z, .inr hs, hf⟩⟩
  | @absDeconstructPair _ A v₀ v₁ _ _ hA hvals hp₀ hp₁ huniq =>
    have hS_b := (StateRelEnv.absDeconstructPair hA hvals hp₀ hp₁ huniq).preserves_wf hS_a
    refine hr.of_stateImmStepEnv hS_a hS_b (StateImmStepEnv.of_var_and_find_eq hS_a (fun _ => rfl)
      (fun ℓ => findSharedLoanVal?_updateAbsVals hS_a.uniqueLoanShr hA huniq
        (by simp [hvals, listSumCnt, Val.countLoanShr]; omega) fun w => ?_) (fun _ _ => rfl))
    have hle1 : (Val.pair v₀ v₁).countLoanShr ℓ ≤ 1 := by
      have hA_le := list_le_sum_of_mem
        (List.mem_map_of_mem (f := fun B => listSumCnt (Val.countLoanShr ℓ) B.vals) (List.mem_of_find?_eq_some hA))
      have hp_le : (Val.pair v₀ v₁).countLoanShr ℓ ≤ listSumCnt (Val.countLoanShr ℓ) A.vals := by
        rw [hvals]; exact list_le_sum_of_mem (List.mem_map_of_mem (f := Val.countLoanShr ℓ) (by simp))
      have htot := (hS_a.uniqueLoanShr ℓ).2.2.1; dsimp [absSumCnt] at htot; omega
    simp only [Val.countLoanShr] at hle1
    simp only [hvals, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨?_, ?_⟩
    · rintro ⟨z, (hp | rfl | rfl) | hs, hf⟩
      · exact ⟨z, .inl (.inl hp), hf⟩
      · exact ⟨_, .inl (.inr rfl), by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hf]⟩
      · have := Val.countLoanShr_pos_of_findSharedLoan? hf
        have h0 := Val.findSharedLoan?_eq_none_iff.mpr (show v₀.countLoanShr ℓ = 0 by omega)
        exact ⟨_, .inl (.inr rfl), by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, h0, hf]⟩
      · exact ⟨z, .inr hs, hf⟩
    · rintro ⟨z, (hp | rfl) | hs, hf⟩
      · exact ⟨z, .inl (.inl hp), hf⟩
      · simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hf
        cases hf₀ : v₀.findSharedLoan? ℓ with
        | some _ => rw [hf₀] at hf; cases hf; exact ⟨v₀, .inl (.inr (.inl rfl)), hf₀⟩
        | none => rw [hf₀] at hf; exact ⟨v₁, .inl (.inr (.inr rfl)), hf⟩
      · exact ⟨z, .inr hs, hf⟩
  | absDeconstructSum hA hw hvals hp huniq =>
    have hS_b := (StateRelEnv.absDeconstructSum hA hw hvals hp huniq).preserves_wf hS_a
    refine hr.of_stateImmStepEnv hS_a hS_b (StateImmStepEnv.of_var_and_find_eq hS_a (fun _ => rfl)
      (fun ℓ => findSharedLoanVal?_updateAbsVals hS_a.uniqueLoanShr hA huniq
        (by rcases hw with rfl | rfl <;> simp [hvals, listSumCnt, Val.countLoanShr]) fun w => ?_) (fun _ _ => rfl))
    rcases hw with rfl | rfl <;> {
      simp only [hvals, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨by rintro ⟨z, (hp | rfl) | hs, hf⟩; exact ⟨z, .inl (.inl hp), hf⟩; exact ⟨_, .inl (.inr rfl), hf⟩; exact ⟨z, .inr hs, hf⟩,
             by rintro ⟨z, (hp | rfl) | hs, hf⟩; exact ⟨z, .inl (.inl hp), hf⟩; exact ⟨_, .inl (.inr rfl), hf⟩; exact ⟨z, .inr hs, hf⟩⟩ }
  | @anonValue S₀ u v hv? hfreshAnon hclear heval =>
    have hS_b := (StateRelEnv.anonValue hfreshAnon hclear heval).preserves_wf hS_a
    refine hr.of_stateImmStepEnv hS_a hS_b (StateImmStepEnv.of_var_and_find_eq hS_a
      (fun _ => State.set_ne _ _ nofun)
      (fun ℓ => State.findSharedLoanVal?_eq_of_set_no_loanShr (hS_a.uniqueLoanShr ℓ)
        (fun w hw => by rw [show S₀.Ω (.unnamed u) = none from hfreshAnon] at hw; cases hw) ?_)
      (fun σ _ => (HLLCEnv.lookup?_setOpt_of_ne S₀.ρ (anonVar_ne_symVar u σ).symm hv?).symm))
    cases hc : v.containsLoanShr ℓ with
    | false => rfl
    | true => have := Val.containsLoanShr_iff_countLoanShr_pos.mp hc; have := val_countLoanShr_of_isAnonClearable hclear ℓ; omega
  | absPerm hA hperm huniq =>
    have hS_b := (StateRelEnv.absPerm hA hperm huniq).preserves_wf hS_a
    exact hr.of_stateImmStepEnv hS_a hS_b (StateImmStepEnv.of_var_and_find_eq hS_a (fun _ => rfl)
      (fun ℓ => findSharedLoanVal?_updateAbsVals hS_a.uniqueLoanShr hA huniq
        (by simp [listSumCnt, list_perm_sum_eq (hperm.map _)])
        fun w => ⟨fun ⟨z, hz, hf⟩ => ⟨z, hperm.mem_iff.mpr hz, hf⟩, fun ⟨z, hz, hf⟩ => ⟨z, hperm.mem_iff.mp hz, hf⟩⟩)
      (fun σ _ => by dsimp [EnvState.permAbsVals, EnvState.stepTo, applyAbsPermHLLC]; simp [symVar_ne_backVar]))
  | substLoan hfresh hvalid =>
    exact hr.of_stateImmStepEnv hS_a ((StateRelEnv.substLoan hfresh hvalid).preserves_wf hS_a)
      (StateImmStepEnv.of_substLoan hS_a ((StateRelEnv.substLoan hfresh hvalid).preserves_wf hS_a) hfresh)
  | botCongr hlook hupd hty huniq =>
    have hS_b := (StateRelEnv.botCongr hlook hupd hty huniq).preserves_wf hS_a
    exact hr.of_stateImmStepEnv hS_a hS_b (StateImmStepEnv.of_hole_update (R := Eq) hS_a hS_b hlook hupd
      (.bot _ _ (sizeof_eq_of_eqUpToRegions hty)) (fun _ _ => rfl) id (fun _ _ => rfl) (fun _ => rfl) (fun _ _ hg => .inl hg)
      rfl (fun _ _ _ _ hf => by simp [Val.findSharedLoan?] at hf))
  | borrowCongr hv hlook hupd hty huniq =>
    have hS_b := (StateRelEnv.borrowCongr hv hlook hupd hty huniq).preserves_wf hS_a
    refine hr.of_stateImmStepEnv hS_a hS_b (StateImmStepEnv.of_hole_update (R := Eq) hS_a hS_b hlook hupd
      ?_ (fun _ _ => rfl) id (fun _ _ => rfl) (fun _ => rfl) (fun _ _ hg => .inl hg)
      rfl (fun _ _ _ _ hf => by rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [Val.findSharedLoan?] at hf))
    rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .borrowShr rfl
    · exact .borrowRes _ _

private theorem val_isConcrete_of_lookup {Ω : State} {h : Hole} {v : Val}
    (hc : Ω.isConcrete) (hlook : Ω.lookup h = some v) : v.isConcrete = Bool.true := by
  induction h generalizing v with
  | id id₀ => exact hc.2 id₀ v hlook
  | abs a i => simp [State.lookup, State.findAbs?, hc.1] at hlook
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals
      cases hlook
      have hp := ih ‹_›
      try (simp only [Val.isConcrete, Bool.and_eq_true] at hp; first | exact hp.1 | exact hp.2)
      try exact hp

private theorem copy_ifSymbolic_preserves {S_l S_r : EnvState} {p : Place} {v_r : Val}
    {σ : SymId} {ρ'_r : HLLCEnv}
    (hS_l : S_l.isConcrete) (hS_wf : S_l.WF) (hrel : StateRelEnv S_l S_r)
    (hread : ReadPlace S_r.Ω .imm p v_r)
    (hcopy : CopyValEnv .llbcSharp S_r v_r (.sym σ .bool) ρ'_r) :
    ∃ S₁_l S'_l,
      ReorgStarEnv .llbcPlus S_l S₁_l ∧
      (((S_r.stepTo S_r.Ω ρ'_r).ρ.lookup? (symVar σ) = some (.lit (.bool Bool.true)) ∧
        EvalOpEnv .llbcPlus S₁_l (.copy p) .true S'_l ∧
        StateRelEnv S'_l ((S_r.stepTo S_r.Ω ρ'_r).substSymEnv σ .true)) ∨
       ((S_r.stepTo S_r.Ω ρ'_r).ρ.lookup? (symVar σ) = some (.lit (.bool Bool.false)) ∧
        EvalOpEnv .llbcPlus S₁_l (.copy p) .false S'_l ∧
        StateRelEnv S'_l ((S_r.stepTo S_r.Ω ρ'_r).substSymEnv σ .false))) := by
  have hSem_r : S_r.SemWF [] := hrel.preserves_semWF (.of_isConcrete_wf [] hS_l hS_wf)
  obtain ⟨b, hfresh, rfl, himm_r⟩ := CopyValEnv.sym_bool_inv hSem_r hread hcopy
  obtain ⟨v_l, ⟨hres_l, hlook_l, hsize_l⟩, himm_l⟩ := ImmReadBool.pullback hS_wf hrel ⟨v_r, hread, himm_r⟩
  have hev_l : EvalOpEnv .llbcPlus S_l (.copy p) (.lit (.bool b)) (S_l.stepTo S_l.Ω S_l.ρ) :=
    .copy ⟨hres_l, hlook_l, hsize_l⟩ (himm_l.copyValEnv_of_isConcrete (val_isConcrete_of_lookup hS_l hlook_l))
  have hsub_eq : (S_r.stepTo S_r.Ω (S_r.ρ.set (symVar σ) (.lit (.bool b)))).substSymEnv σ (.lit (.bool b)) =
      S_r.substSymEnv σ (.lit (.bool b)) := by
    simp [EnvState.substSymEnv, EnvState.stepTo, HLLCEnv.erase_set_self]
  have hrel_sub : StateRelEnv (S_l.stepTo S_l.Ω S_l.ρ)
      ((S_r.stepTo S_r.Ω (S_r.ρ.set (symVar σ) (.lit (.bool b)))).substSymEnv σ (.lit (.bool b))) := by
    rw [show S_l.stepTo S_l.Ω S_l.ρ = S_l from rfl, hsub_eq]
    exact hrel.trans (StateRelEnv.substSymEnv_of_freshSym (.lit (.bool b)) hSem_r.wf hfresh).1
  refine ⟨S_l, S_l.stepTo S_l.Ω S_l.ρ, .refl _, ?_⟩
  cases b with
  | true => exact .inl ⟨by simp, hev_l, hrel_sub⟩
  | false => exact .inr ⟨by simp, hev_l, hrel_sub⟩

private inductive IsBoolOrSymBool (ρ : HLLCEnv) (b : Bool) : Val → Prop where
  | lit : IsBoolOrSymBool ρ b (.lit (.bool b))
  | sym {σ : SymId} (hρ : ρ.lookup? (symVar σ) = some (.lit (.bool b))) :
      IsBoolOrSymBool ρ b (.sym σ .bool)

private theorem IsBoolOrSymBool.isAtomic {ρ : HLLCEnv} {b : Bool} {v : Val}
    (hv : IsBoolOrSymBool ρ b v) : v.IsAtomic := by
  cases hv <;> intro δ <;> cases δ <;> rfl

private theorem IsBoolOrSymBool.canMove {ρ : HLLCEnv} {b : Bool} {v : Val}
    (hv : IsBoolOrSymBool ρ b v) : v.canMove = Bool.true := by cases hv <;> rfl

private theorem IsBoolOrSymBool.sizeof {ρ : HLLCEnv} {b : Bool} {v : Val}
    (hv : IsBoolOrSymBool ρ b v) : v.sizeof = 1 := by cases hv <;> rfl

private theorem IsBoolOrSymBool.congr_ρ {ρ₁ ρ₂ : HLLCEnv} {b : Bool} {v : Val}
    (hρ : ∀ σ, v.containsSym σ = Bool.true → ρ₁.lookup? (symVar σ) = ρ₂.lookup? (symVar σ))
    (hv : IsBoolOrSymBool ρ₂ b v) : IsBoolOrSymBool ρ₁ b v := by
  cases hv with
  | lit => exact .lit
  | @sym σ h => exact .sym ((hρ σ (by simp [Val.containsSym])).trans h)

private theorem IsBoolOrSymBool.of_plain_bool_evalVal {Ω : State} {ρ : HLLCEnv} {u : Val} {b : Bool}
    (hp : u.isPlainVal = Bool.true) (hty : u.ty = .bool)
    (hev : EvalVal Ω ρ u (some (.lit (.bool b)))) : IsBoolOrSymBool ρ b u := by
  generalize hout : (some (.lit (.bool b)) : Option HLLC.Val) = out at hev
  cases u with
  | lit l => cases l <;> cases hty; cases hev; cases hout; exact .lit
  | sym σ τ => cases τ <;> cases hty; cases hev; exact .sym hout.symm
  | left _ _ | right _ _ | pair _ _ => cases hty
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => cases hp

private def MoveBoolAt (S : EnvState) (p : Place) (h : Hole) (b : Bool) (S' : EnvState) : Prop :=
  ResolvePlace S.Ω .mov p h ∧ ∃ v Ω', S.Ω.lookup h = some v ∧ IsBoolOrSymBool S.ρ b v ∧
    S.Ω.update h (.bot p.ty) = some Ω' ∧ p.ty.sizeof = 1 ∧ S' = S.stepTo Ω' S.ρ

private theorem MoveBoolAt.preserves_wf {S S' : EnvState} {p : Place} {h : Hole} {b : Bool}
    (hS : S.WF) (hm : MoveBoolAt S p h b S') : S'.WF := by
  obtain ⟨hres, v, Ω', hlook, hv, hupd, hsz, rfl⟩ := hm
  exact (EvalOpEnv.move (m := .llbcSharp) hres hlook hv.canMove hupd (hv.sizeof.trans hsz.symm)).preserves_wf hS

private def MoveAtΩ (Ω : State) (p : Place) (h : Hole) (v : Val) (Ω' : State) : Prop :=
  ResolvePlace Ω .mov p h ∧ Ω.lookup h = some v ∧ Ω.update h (.bot p.ty) = some Ω'

private theorem ResolvePlace.mov_insideBorrowed_false {Ω : State} {p : Place} {h : Hole}
    (hr : ResolvePlace Ω .mov p h) : h.insideBorrowedValue = Bool.false := by
  refine @ResolvePlace.rec Ω
    (fun k _ h _ => k = .mov → h.insideBorrowedValue = Bool.false)
    (fun k _ h _ => k = .mov → h.insideBorrowedValue = Bool.false)
    (fun _ _ => rfl)
    (fun _ _ ih hk => by simp [Hole.insideBorrowedValue, ValStep.isBorrowed, ih hk])
    (fun _ _ _ ih hk => by simp [Hole.insideBorrowedValue, ValStep.isBorrowed, ih hk])
    (fun _ _ ih hk => by simp [Hole.insideBorrowedValue, ValStep.isBorrowed, ih hk])
    (fun _ _ ih hk => by simp [Hole.insideBorrowedValue, ValStep.isBorrowed, ih hk])
    (fun hk _ _ _ h => by subst h; rcases hk with h | h <;> cases h)
    (fun _ _ _ _ h => nomatch h) (fun _ ih hk => ih hk) (fun _ _ _ h => nomatch h) .mov p h hr rfl

private def Val.isNonMovTarget : Val → Bool
  | .bot _ | .loanMut _ _ | .borrowMut _ _ | .loanShr _ _ | .borrowShr _ _ | .borrowRes _ _ | .ignored _ => Bool.true
  | _ => Bool.false

private theorem disjoint_of_mov_bool_nonMov {Ω : State} {ρ : HLLCEnv} {p : Place} {h₀ h : Hole}
    {u₀ v : Val} {b : Bool} (hlook₀ : Ω.lookup h₀ = some u₀) (hu₀ : u₀.isNonMovTarget = Bool.true)
    (hr : ResolvePlace Ω .mov p h) (hlook : Ω.lookup h = some v) (hv : IsBoolOrSymBool ρ b v) :
    h₀.Disjoint h := by
  have hne_u : u₀ ≠ v := fun he => by subst he; cases hv <;> cases hu₀
  refine ⟨fun hp₀ => ?_, fun hp => ?_⟩
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp₀
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · rw [Hole.append] at hlook; rw [hlook₀] at hlook; exact hne_u (Option.some.inj hlook)
    · rw [Hole.append_prepend] at hr hlook
      cases hδ : δ with
      | borrowMut => subst hδ; have := hr.mov_insideBorrowed_false; rw [Hole.insideBorrowedValue_step_borrowMut_append] at this; cases this
      | loanShr => subst hδ; have := hr.mov_insideBorrowed_false; rw [Hole.insideBorrowedValue_step_loanShr_append] at this; cases this
      | fst | snd | left | right =>
        have hnone : Ω.lookup (.step h₀ δ) = none := by
          subst hδ; cases u₀ <;> simp [Val.isNonMovTarget] at hu₀ <;> simp [State.lookup, hlook₀]
        rw [State.lookup_append_none hnone] at hlook; cases hlook
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rw [State.lookup_append hlook] at hlook₀
    exact hne_u (Val.lookup_eq_of_isAtomic hv.isAtomic hlook₀).2

private theorem lookup_mov_spine_of_not_isPrefixOf {Ω_a Ω_b : State} {h₀ h₁ : Hole} {u_a u_b w_b : Val}
    (hlook₀ : Ω_a.lookup h₀ = some u_a) (hupd₀ : Ω_a.update h₀ u_b = some Ω_b)
    (hsz : u_a.sizeof = u_b.sizeof) (hnot : ¬ h₀.IsPrefixOf h₁) (hlook₁ : Ω_b.lookup h₁ = some w_b) :
    (∀ x₀ x₁, w_b = .pair x₀ x₁ → ∃ y₀ y₁, Ω_a.lookup h₁ = some (.pair y₀ y₁) ∧ y₀.sizeof = x₀.sizeof) ∧
    (∀ x₀ τ, w_b = .left x₀ τ → ∃ y₀, Ω_a.lookup h₁ = some (.left y₀ τ)) ∧
    (∀ x₀ τ, w_b = .right x₀ τ → ∃ y₀, Ω_a.lookup h₁ = some (.right y₀ τ)) := by
  by_cases hp : h₁.IsPrefixOf h₀
  · obtain ⟨vh₀, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rcases Hole.ValHole.cases_head vh₀ with rfl | ⟨δ, vh, rfl⟩
    · exact False.elim (hnot (Hole.isPrefixOf_refl h₁))
    · rw [Hole.append_prepend] at hlook₀ hupd₀
      obtain ⟨z_a, hstep_a⟩ := State.lookup_step_isSome_of_update_append hupd₀
      obtain ⟨z_b, hz_upd, hupd_step⟩ := State.update_append_inv hstep_a vh hupd₀
      have hz_sz := Val.update_sizeof_eq (by rwa [State.lookup_append hstep_a vh] at hlook₀) hz_upd hsz.symm
      cases δ <;> simp only [State.update] at hupd_step <;> split at hupd_step <;> try contradiction
      all_goals
        rename_i hm_a; simp only [State.lookup, hm_a, Option.some.injEq] at hstep_a
        have hb := State.lookup_of_update hupd_step; rw [hb] at hlook₁; cases hlook₁
      · subst hstep_a; exact ⟨fun _ _ he => by cases he; exact ⟨_, _, hm_a, hz_sz.symm⟩, nofun, nofun⟩
      · subst hstep_a; exact ⟨fun _ _ he => by cases he; exact ⟨_, _, hm_a, rfl⟩, nofun, nofun⟩
      · exact ⟨nofun, fun _ _ he => by cases he; exact ⟨_, hm_a⟩, nofun⟩
      · exact ⟨nofun, nofun, fun _ _ he => by cases he; exact ⟨_, hm_a⟩⟩
      · exact ⟨nofun, nofun, nofun⟩
      · exact ⟨nofun, nofun, nofun⟩
  · rw [State.lookup_of_update_disjoint ⟨hnot, hp⟩ hupd₀] at hlook₁
    exact ⟨fun _ _ he => ⟨_, _, he ▸ hlook₁, rfl⟩, fun _ _ he => ⟨_, he ▸ hlook₁⟩, fun _ _ he => ⟨_, he ▸ hlook₁⟩⟩

private theorem not_isPrefixOf_of_not_strict_step {h₀ h₁ : Hole} {δ : ValStep}
    (hns : h₀ = .step h₁ δ ∨ ¬ h₀.IsPrefixOf (.step h₁ δ)) : ¬ h₀.IsPrefixOf h₁ := by
  intro hp
  rcases hns with rfl | hnot
  · exact Hole.not_step_isPrefixOf_of_isPrefixOf δ hp (Hole.isPrefixOf_refl _)
  · exact hnot (.inr hp)

private theorem ResolvePlace.mov_of_update_not_strict_prefix {Ω_a Ω_b : State} {h₀ h : Hole}
    {u_a u_b : Val} {p : Place} (hlook₀ : Ω_a.lookup h₀ = some u_a) (hupd₀ : Ω_a.update h₀ u_b = some Ω_b)
    (hsz : u_a.sizeof = u_b.sizeof) (hns : h₀ = h ∨ ¬ h₀.IsPrefixOf h)
    (hr : ResolvePlace Ω_b .mov p h) : ResolvePlace Ω_a .mov p h := by
  refine @ResolvePlace.rec Ω_b
    (fun k q h' _ => k = .mov → (h₀ = h' ∨ ¬ h₀.IsPrefixOf h') → ResolvePlace Ω_a .mov q h')
    (fun k q h' _ => k = .mov → (h₀ = h' ∨ ¬ h₀.IsPrefixOf h') → ResolvePlaceIn Ω_a .mov q h')
    (fun {k x τ} hdom _ hns' => ?_)
    (fun hp hl ih hk hns' => let hn := not_isPrefixOf_of_not_strict_step hns'
      let ⟨_, _, hm, _⟩ := (lookup_mov_spine_of_not_isPrefixOf hlook₀ hupd₀ hsz hn hl).1 _ _ rfl
      .projPairFst (ih hk (.inr hn)) hm)
    (fun hp hl hfst ih hk hns' => let hn := not_isPrefixOf_of_not_strict_step hns'
      let ⟨_, _, hm, hs⟩ := (lookup_mov_spine_of_not_isPrefixOf hlook₀ hupd₀ hsz hn hl).1 _ _ rfl
      .projPairSnd (ih hk (.inr hn)) hm (hs.trans hfst))
    (fun hp hl ih hk hns' => let hn := not_isPrefixOf_of_not_strict_step hns'
      let ⟨_, hm⟩ := (lookup_mov_spine_of_not_isPrefixOf hlook₀ hupd₀ hsz hn hl).2.1 _ _ rfl
      .projSumLeft (ih hk (.inr hn)) hm)
    (fun hp hl ih hk hns' => let hn := not_isPrefixOf_of_not_strict_step hns'
      let ⟨_, hm⟩ := (lookup_mov_spine_of_not_isPrefixOf hlook₀ hupd₀ hsz hn hl).2.2 _ _ rfl
      .projSumRight (ih hk (.inr hn)) hm)
    (fun hk _ _ _ h => by subst h; rcases hk with h | h <;> cases h)
    (fun _ _ _ _ h => nomatch h) (fun _ ih hk hns' => .sub (ih hk hns')) (fun _ _ _ h => nomatch h)
    .mov p h hr rfl hns
  rcases hns' with rfl | hnot
  · exact .base (Option.isSome_iff_exists.mpr ⟨u_a, hlook₀⟩)
  · by_cases hp : (Hole.id (.var x)).IsPrefixOf h₀
    · obtain ⟨vh, heq⟩ := Hole.isPrefixOf_iff_append.mp hp
      rcases State.lookup_root_isSome_of_update hupd₀ (r := .id (.var x)) heq with rfl | ⟨v₀, hv₀⟩
      · exact False.elim (hnot (heq ▸ Hole.isPrefixOf_refl _))
      · exact .base (Option.isSome_iff_exists.mpr ⟨v₀, hv₀⟩)
    · have hlook_eq := State.lookup_of_update_disjoint ⟨hnot, hp⟩ hupd₀
      simp only [State.lookup] at hlook_eq
      exact .base (by simpa [State.inDom, hlook_eq] using hdom)

private theorem MoveAtΩ.pullback_nonMov_update {Ω_m Ω_n Ω'_n : State} {ρ : HLLCEnv} {p : Place}
    {h₀ h : Hole} {u_m u_n v : Val} {b : Bool}
    (hlook₀ : Ω_m.lookup h₀ = some u_m) (hupd₀ : Ω_m.update h₀ u_n = some Ω_n)
    (hu_n : u_n.isNonMovTarget = Bool.true) (hsz : u_m.sizeof = u_n.sizeof)
    (hv : IsBoolOrSymBool ρ b v) (hm : MoveAtΩ Ω_n p h v Ω'_n) :
    ∃ Ω'_m, MoveAtΩ Ω_m p h v Ω'_m ∧ Ω'_m.lookup h₀ = some u_m ∧
      Ω'_m.update h₀ u_n = some Ω'_n ∧ h₀.Disjoint h := by
  obtain ⟨hr_n, hlook_n, hupd_n⟩ := hm
  have hdisj := disjoint_of_mov_bool_nonMov (State.lookup_of_update hupd₀) hu_n hr_n hlook_n hv
  have hr_m := ResolvePlace.mov_of_update_not_strict_prefix hlook₀ hupd₀ hsz (.inr hdisj.1) hr_n
  have hlook_m : Ω_m.lookup h = some v := (State.lookup_of_update_disjoint hdisj hupd₀).symm.trans hlook_n
  obtain ⟨Ω'_m, hupd_m, _⟩ := State.update_lookup_self hlook_m (.bot p.ty)
  obtain ⟨Ω₁₂, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj hupd₀ hupd_m
  rw [hupd_n] at hc₁; cases hc₁
  exact ⟨Ω'_m, ⟨hr_m, hlook_m, hupd_m⟩,
    (State.lookup_of_update_disjoint hdisj.symm hupd_m).trans hlook₀, hc₂, hdisj⟩

private theorem State.lookup_eq_of_root_var_eq {Ω_a Ω_b : State} {h : Hole} {x₀ : Var}
    (hr : h.root = .id (.var x₀)) (hx : Ω_b (.var x₀) = Ω_a (.var x₀)) : Ω_b.lookup h = Ω_a.lookup h := by
  induction h with
  | id i => cases hr; exact hx
  | abs _ _ => cases hr
  | step h₀ δ ih => cases δ <;> simp [State.lookup, ih hr]

private theorem MoveAtΩ.pullback_var_eq (Ω_a : State) {Ω_b Ω'_b : State} {p : Place} {h : Hole} {v : Val}
    (hm : MoveAtΩ Ω_b p h v Ω'_b) (hvar : ∀ x, Ω_b (.var x) = Ω_a (.var x)) :
    ∃ Ω'_a vx', MoveAtΩ Ω_a p h v Ω'_a ∧
      Ω'_a = Ω_a.set (.var p.rootVar) vx' ∧ Ω'_b = Ω_b.set (.var p.rootVar) vx' := by
  obtain ⟨hr_b, hlook_b, hupd_b⟩ := hm
  have hroot : h.root = .id (.var p.rootVar) :=
    Hole.root_eq_id_of_rootIdent? (hr_b.rootIdent?_of_ne_imm (by decide)).1
  have hr_a : ResolvePlace Ω_a .mov p h ∧ h.root = .id (.var p.rootVar) := by
    refine @ResolvePlace.rec Ω_b
      (fun k q h' _ => k = .mov → ResolvePlace Ω_a .mov q h' ∧ h'.root = .id (.var q.rootVar))
      (fun k q h' _ => k = .mov → ResolvePlaceIn Ω_a .mov q h' ∧ h'.root = .id (.var q.rootVar))
      (fun {k x τ} hdom _ => ⟨.base (by simpa [State.inDom, hvar x] using hdom), rfl⟩)
      (fun hp hl ih hk => ⟨.projPairFst (ih hk).1 ((State.lookup_eq_of_root_var_eq (ih hk).2 (hvar _)).symm.trans hl), (ih hk).2⟩)
      (fun hp hl hf ih hk => ⟨.projPairSnd (ih hk).1 ((State.lookup_eq_of_root_var_eq (ih hk).2 (hvar _)).symm.trans hl) hf, (ih hk).2⟩)
      (fun hp hl ih hk => ⟨.projSumLeft (ih hk).1 ((State.lookup_eq_of_root_var_eq (ih hk).2 (hvar _)).symm.trans hl), (ih hk).2⟩)
      (fun hp hl ih hk => ⟨.projSumRight (ih hk).1 ((State.lookup_eq_of_root_var_eq (ih hk).2 (hvar _)).symm.trans hl), (ih hk).2⟩)
      (fun hk _ _ _ h => by subst h; rcases hk with h | h <;> cases h)
      (fun _ _ _ _ h => nomatch h) (fun _ ih hk => ⟨.sub (ih hk).1, (ih hk).2⟩) (fun _ _ _ h => nomatch h)
      .mov p h hr_b rfl
  have hupd_pair : ∀ {h₁ w Ω₁}, h₁.root = .id (.var p.rootVar) → Ω_b.update h₁ w = some Ω₁ →
      ∃ vx', Ω_a.update h₁ w = some (Ω_a.set (.var p.rootVar) vx') ∧ Ω₁ = Ω_b.set (.var p.rootVar) vx' := by
    intro h₁; induction h₁ with
    | id i => intro w Ω₁ hr₁ hu; cases hr₁; simp only [State.update, Option.some.injEq] at hu ⊢; exact ⟨w, rfl, hu.symm⟩
    | abs _ _ => intro _ _ hr₁; cases hr₁
    | step h₀ δ ih =>
      intro w Ω₁ hr₁ hu
      have hle := State.lookup_eq_of_root_var_eq (h := h₀) hr₁ (hvar _)
      cases δ <;> simp only [State.update] at hu ⊢ <;> rw [← hle] <;> split at hu <;> try contradiction
      all_goals exact ih hr₁ hu
  obtain ⟨vx', hupd_a, heq_b⟩ := hupd_pair hroot hupd_b
  exact ⟨Ω_a.set (.var p.rootVar) vx', vx',
    ⟨hr_a.1, (State.lookup_eq_of_root_var_eq hroot (hvar _)).symm.trans hlook_b, hupd_a⟩, rfl, heq_b⟩

private theorem MoveAtΩ.abs_eq {Ω Ω' : State} {p : Place} {h : Hole} {v : Val}
    (hm : MoveAtΩ Ω p h v Ω') : Ω'.abs = Ω.abs :=
  (State.update_id_symCounts (Hole.root_eq_id_of_rootIdent? (hm.1.rootIdent?_of_ne_imm (by decide)).1)
    hm.2.1 hm.2.2 0).1

private theorem Hole.uniqueAbsIn_of_abs_eq {h : Hole} {Ω₁ Ω₂ : State} (ha : Ω₁.abs = Ω₂.abs) :
    h.UniqueAbsIn Ω₁ ↔ h.UniqueAbsIn Ω₂ := by
  induction h with
  | id _ => rfl
  | abs a _ => simp [Hole.UniqueAbsIn, State.UniqueAbsAt, ha]
  | step _ _ ih => exact ih

private theorem RewriteBorrowShr.pullback_moveAtΩ {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ Ω'_2 : State}
    {ρ : HLLCEnv} {p : Place} {h : Hole} {v : Val} {b : Bool}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) (hv : IsBoolOrSymBool ρ b v)
    (hm : MoveAtΩ Ω₂ p h v Ω'_2) :
    ∃ Ω'_1, MoveAtΩ Ω₁ p h v Ω'_1 ∧ RewriteBorrowShr ℓ₀ ℓ₁ Ω'_1 Ω'_2 := by
  induction hrew generalizing Ω'_2 with
  | refl => exact ⟨Ω'_2, hm, .refl _⟩
  | step _ hlook hupd huniq ih =>
    obtain ⟨Ω'_m, hm_m, hlook', hupd', _⟩ := MoveAtΩ.pullback_nonMov_update hlook hupd rfl rfl hv hm
    obtain ⟨Ω'_1, hm_1, hrew'⟩ := ih hm_m
    exact ⟨Ω'_1, hm_1, .step hrew' hlook' hupd' ((Hole.uniqueAbsIn_of_abs_eq hm_m.abs_eq).mpr huniq)⟩

private theorem RewriteBorrowShrRes.pullback_moveAtΩ {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ Ω'_2 : State}
    {ρ : HLLCEnv} {p : Place} {h : Hole} {v : Val} {b : Bool}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) (hv : IsBoolOrSymBool ρ b v)
    (hm : MoveAtΩ Ω₂ p h v Ω'_2) :
    ∃ Ω'_1, MoveAtΩ Ω₁ p h v Ω'_1 ∧ RewriteBorrowShrRes ℓ₀ ℓ₁ Ω'_1 Ω'_2 := by
  induction hrew generalizing Ω'_2 with
  | refl => exact ⟨Ω'_2, hm, .refl _⟩
  | stepShr _ hlook hupd huniq ih =>
    obtain ⟨Ω'_m, hm_m, hlook', hupd', _⟩ := MoveAtΩ.pullback_nonMov_update hlook hupd rfl rfl hv hm
    obtain ⟨Ω'_1, hm_1, hrew'⟩ := ih hm_m
    exact ⟨Ω'_1, hm_1, .stepShr hrew' hlook' hupd' ((Hole.uniqueAbsIn_of_abs_eq hm_m.abs_eq).mpr huniq)⟩
  | stepRes _ hlook hupd huniq ih =>
    obtain ⟨Ω'_m, hm_m, hlook', hupd', _⟩ := MoveAtΩ.pullback_nonMov_update hlook hupd rfl rfl hv hm
    obtain ⟨Ω'_1, hm_1, hrew'⟩ := ih hm_m
    exact ⟨Ω'_1, hm_1, .stepRes hrew' hlook' hupd' ((Hole.uniqueAbsIn_of_abs_eq hm_m.abs_eq).mpr huniq)⟩

private theorem RewriteBorrowShrList.pullback_moveAtΩ {splits : List (Loan × Loan)} {Ω₁ Ω₂ Ω'_2 : State}
    {ρ : HLLCEnv} {p : Place} {h : Hole} {v : Val} {b : Bool}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) (hv : IsBoolOrSymBool ρ b v)
    (hm : MoveAtΩ Ω₂ p h v Ω'_2) :
    ∃ Ω'_1, MoveAtΩ Ω₁ p h v Ω'_1 ∧ RewriteBorrowShrList splits Ω'_1 Ω'_2 := by
  induction hrew generalizing Ω'_2 with
  | nil _ => exact ⟨Ω'_2, hm, .nil _⟩
  | cons hstep _ ih =>
    obtain ⟨Ω'_m, hm_m, hrest'⟩ := ih hm
    obtain ⟨Ω'_1, hm_1, hstep'⟩ := hstep.pullback_moveAtΩ hv hm_m
    exact ⟨Ω'_1, hm_1, .cons hstep' hrest'⟩

private theorem State.update_id_same_loan_counts {Ω Ω' : State} {h : Hole} {id₀ : Ident} {u w : Val}
    (hroot : h.root = .id id₀) (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    (huw : ∀ ℓ, w.containsLoanShr ℓ = u.containsLoanShr ℓ ∧ w.containsBorrowShrRes ℓ = u.containsBorrowShrRes ℓ ∧
      w.containsLoanMut ℓ = u.containsLoanMut ℓ ∧ w.containsBorrowMut ℓ = u.containsBorrowMut ℓ ∧
      w.countBorrowMut ℓ = u.countBorrowMut ℓ) :
    Ω'.abs = Ω.abs ∧ (∀ id, id ≠ id₀ → Ω' id = Ω id) ∧
    ∃ z z', Ω id₀ = some z ∧ Ω' id₀ = some z' ∧ ∀ ℓ,
      z'.containsLoanShr ℓ = z.containsLoanShr ℓ ∧ z'.containsBorrowShrRes ℓ = z.containsBorrowShrRes ℓ ∧
      z'.containsLoanMut ℓ = z.containsLoanMut ℓ ∧ z'.containsBorrowMut ℓ = z.containsBorrowMut ℓ ∧
      z'.countBorrowMut ℓ = z.countBorrowMut ℓ := by
  induction h generalizing u w Ω' with
  | id i =>
    cases hroot; simp only [State.lookup] at hlook; simp only [State.update, Option.some.injEq] at hupd; subst hupd
    exact ⟨rfl, fun id hne => State.set_ne Ω w hne, u, w, hlook, State.set_self Ω id₀ w, huw⟩
  | abs _ _ => cases hroot
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;> simp only [State.update] at hupd <;>
      split at hlook <;> try contradiction
    all_goals
      rename_i hm; rw [hm] at hupd; cases hlook
      refine ih hroot hm hupd fun ℓ => ?_
      have e := huw ℓ
      simp [Val.containsLoanShr, Val.containsBorrowShrRes, Val.containsLoanMut,
        Val.containsBorrowMut, Val.countBorrowMut, e.1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2]

private theorem MoveAtΩ.loan_sym_props {Ω Ω' : State} {ρ : HLLCEnv} {p : Place} {h : Hole} {v : Val} {b : Bool}
    (hv : IsBoolOrSymBool ρ b v) (hm : MoveAtΩ Ω p h v Ω') :
    (∀ σ, Ω.FreshSym σ → Ω'.FreshSym σ) ∧
    (∀ ℓ, Ω'.containsLoanShr ℓ ↔ Ω.containsLoanShr ℓ) ∧
    (∀ ℓ, Ω'.containsBorrowShrRes ℓ ↔ Ω.containsBorrowShrRes ℓ) ∧
    (∀ ℓ, Ω'.containsLoanMut ℓ ↔ Ω.containsLoanMut ℓ) ∧
    (∀ ℓ, Ω'.containsBorrowMut ℓ ↔ Ω.containsBorrowMut ℓ) ∧
    (∀ ℓ, Ω'.FreshLoan ℓ ↔ Ω.FreshLoan ℓ) ∧
    (∀ ℓ, Ω'.ValidSubstLoan ℓ ↔ Ω.ValidSubstLoan ℓ) := by
  have hroot := Hole.root_eq_id_of_rootIdent? (hm.1.rootIdent?_of_ne_imm (by decide)).1
  obtain ⟨habs, hne, z, z', hz, hz', hcnt⟩ := State.update_id_same_loan_counts hroot hm.2.1 hm.2.2
    (fun _ => by cases hv <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
  have hmk : ∀ (P : Val → Bool) (PA : RegionAbs → Bool),
      P z' = P z → ((∃ id u, Ω' id = some u ∧ P u = Bool.true) ∨ (∃ A ∈ Ω'.abs, PA A = Bool.true) ↔
        (∃ id u, Ω id = some u ∧ P u = Bool.true) ∨ (∃ A ∈ Ω.abs, PA A = Bool.true)) := by
    intro P PA hP; rw [habs]; apply or_congr_left; constructor <;> rintro ⟨id, u, hg, hu⟩
    · by_cases he : id = .var p.rootVar
      · subst he; rw [hz'] at hg; cases hg; exact ⟨_, z, hz, hP.symm.trans hu⟩
      · exact ⟨id, u, (hne id he).symm.trans hg, hu⟩
    · by_cases he : id = .var p.rootVar
      · subst he; rw [hz] at hg; cases hg; exact ⟨_, z', hz', hP.trans hu⟩
      · exact ⟨id, u, (hne id he).trans hg, hu⟩
  have hls : ∀ ℓ, Ω'.containsLoanShr ℓ ↔ Ω.containsLoanShr ℓ := fun ℓ =>
    hmk (Val.containsLoanShr ℓ) (RegionAbs.containsLoanShr ℓ) (hcnt ℓ).1
  have hbs : ∀ ℓ, Ω'.containsBorrowShrRes ℓ ↔ Ω.containsBorrowShrRes ℓ := fun ℓ =>
    hmk (Val.containsBorrowShrRes ℓ) (RegionAbs.containsBorrowShrRes ℓ) (hcnt ℓ).2.1
  have hlm : ∀ ℓ, Ω'.containsLoanMut ℓ ↔ Ω.containsLoanMut ℓ := fun ℓ =>
    hmk (Val.containsLoanMut ℓ) (RegionAbs.containsLoanMut ℓ) (hcnt ℓ).2.2.1
  have hbm : ∀ ℓ, Ω'.containsBorrowMut ℓ ↔ Ω.containsBorrowMut ℓ := fun ℓ =>
    hmk (Val.containsBorrowMut ℓ) (RegionAbs.containsBorrowMut ℓ) (hcnt ℓ).2.2.2.1
  have hfl : ∀ ℓ, Ω'.FreshLoan ℓ ↔ Ω.FreshLoan ℓ := fun ℓ => not_congr
    ((State.containsLoan_iff_four Ω' ℓ).trans ((or_congr (hls ℓ) (or_congr (hbs ℓ) (or_congr (hlm ℓ) (hbm ℓ)))).trans
      (State.containsLoan_iff_four Ω ℓ).symm))
  refine ⟨fun σ hf => ?_, hls, hbs, hlm, hbm, hfl, fun ℓ => ?_⟩
  · obtain ⟨hid, ha⟩ := (State.freshSym_iff_counts_zero Ω σ).mp hf
    obtain ⟨habs_s, hne_s, htot_s, _⟩ := State.update_id_symCounts hroot hm.2.1 hm.2.2 σ
    refine (State.freshSym_iff_counts_zero Ω' σ).mpr ⟨fun id => ?_, by rwa [habs_s]⟩
    by_cases he : id = .var p.rootVar
    · subst he; have := hid (.var p.rootVar); simp only [Val.countSym] at htot_s; omega
    · simpa [State.idTotalSymCount, hne_s id he] using hid id
  · have hamo : Ω'.AtMostOneBorrowMut ℓ ↔ Ω.AtMostOneBorrowMut ℓ := by
      have hc1 : (∀ id u, Ω' id = some u → u.countBorrowMut ℓ ≤ 1) ↔ (∀ id u, Ω id = some u → u.countBorrowMut ℓ ≤ 1) := by
        constructor <;> intro H id u hg <;> by_cases he : id = .var p.rootVar
        · subst he; rw [hz] at hg; cases hg; rw [← (hcnt ℓ).2.2.2.2]; exact H _ _ hz'
        · exact H id u ((hne id he).trans hg)
        · subst he; rw [hz'] at hg; cases hg; rw [(hcnt ℓ).2.2.2.2]; exact H _ _ hz
        · exact H id u ((hne id he).symm.trans hg)
      have hc2 : (∀ id₁ id₂ v₁ v₂, id₁ ≠ id₂ → Ω' id₁ = some v₁ → Ω' id₂ = some v₂ →
          v₁.containsBorrowMut ℓ = Bool.true → v₂.containsBorrowMut ℓ = Bool.false) ↔
          (∀ id₁ id₂ v₁ v₂, id₁ ≠ id₂ → Ω id₁ = some v₁ → Ω id₂ = some v₂ →
          v₁.containsBorrowMut ℓ = Bool.true → v₂.containsBorrowMut ℓ = Bool.false) := by
        have hcb : ∀ {Ω₁ Ω₂ : State}, (∀ i u, Ω₁ i = some u → ∃ w, Ω₂ i = some w ∧ w.containsBorrowMut ℓ = u.containsBorrowMut ℓ) →
            (∀ id₁ id₂ v₁ v₂, id₁ ≠ id₂ → Ω₂ id₁ = some v₁ → Ω₂ id₂ = some v₂ → v₁.containsBorrowMut ℓ = Bool.true → v₂.containsBorrowMut ℓ = Bool.false) →
            (∀ id₁ id₂ v₁ v₂, id₁ ≠ id₂ → Ω₁ id₁ = some v₁ → Ω₁ id₂ = some v₂ → v₁.containsBorrowMut ℓ = Bool.true → v₂.containsBorrowMut ℓ = Bool.false) :=
          fun hf H i₁ i₂ v₁ v₂ hne₁ hg₁ hg₂ hv₁ =>
            let ⟨w₁, hw₁, e₁⟩ := hf i₁ v₁ hg₁; let ⟨w₂, hw₂, e₂⟩ := hf i₂ v₂ hg₂
            e₂.symm.trans (H i₁ i₂ w₁ w₂ hne₁ hw₁ hw₂ (e₁.trans hv₁))
        refine ⟨hcb fun i u hg => ?_, hcb fun i u hg => ?_⟩
        · by_cases he : i = .var p.rootVar
          · subst he; rw [hz] at hg; cases hg; exact ⟨z', hz', (hcnt ℓ).2.2.2.1⟩
          · exact ⟨u, (hne i he).trans hg, rfl⟩
        · by_cases he : i = .var p.rootVar
          · subst he; rw [hz'] at hg; cases hg; exact ⟨z, hz, (hcnt ℓ).2.2.2.1.symm⟩
          · exact ⟨u, (hne i he).symm.trans hg, rfl⟩
      have hex : (∃ id u, Ω' id = some u ∧ u.containsBorrowMut ℓ = Bool.true) ↔
          (∃ id u, Ω id = some u ∧ u.containsBorrowMut ℓ = Bool.true) := by
        constructor <;> rintro ⟨i, u, hg, hu⟩ <;> by_cases he : i = .var p.rootVar
        · subst he; rw [hz'] at hg; cases hg; exact ⟨_, z, hz, (hcnt ℓ).2.2.2.1.symm.trans hu⟩
        · exact ⟨i, u, (hne i he).symm.trans hg, hu⟩
        · subst he; rw [hz] at hg; cases hg; exact ⟨_, z', hz', (hcnt ℓ).2.2.2.1.trans hu⟩
        · exact ⟨i, u, (hne i he).trans hg, hu⟩
      simp only [State.AtMostOneBorrowMut, State.absCountBorrowMut, habs, hc1, hc2, hex]
    simp only [State.ValidSubstLoan, hlm ℓ, hamo, hls ℓ, hbs ℓ, hbm ℓ]

private theorem StateRelEnv.of_wf_eq_sym_back {S₀ S₁ : EnvState}
    (hΩ : S₀.Ω = S₁.Ω) (hw₀ : S₀.WF) (hw₁ : S₁.WF)
    (hsym : ∀ σ, ¬ S₀.Ω.FreshSym σ → S₀.ρ.lookup? (symVar σ) = S₁.ρ.lookup? (symVar σ))
    (hback : ∀ a, S₀.ρ.lookup? (backVar a) = S₁.ρ.lookup? (backVar a)) :
    StateRelEnv S₀ S₁ :=
  StateRelEnv.of_wf_sym_abs hΩ hw₀ hw₁ hsym fun A _ f₀ f₁ h₀ h₁ => by
    rw [hback A.absId, h₁] at h₀; cases h₀; exact .refl _

private theorem State.lookup_substLoan_id {Ω : State} {h : Hole} {id₀ : Ident} (ℓ₁ ℓ₀ : Loan)
    (hr : h.root = .id id₀) : (Ω.substLoan ℓ₁ ℓ₀).lookup h = (Ω.lookup h).map (Val.substLoan ℓ₁ ℓ₀) := by
  induction h with
  | id i => simp [State.lookup, State.substLoan_apply]
  | abs _ _ => cases hr
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup, ih hr] <;>
      (cases Ω.lookup h₀ with | none => rfl | some z => cases z <;> rfl)

private theorem MoveAtΩ.pullback_substLoan {Ω Ω'_b : State} {ρ : HLLCEnv} {ℓ₁ ℓ₀ : Loan}
    {p : Place} {h : Hole} {v : Val} {b : Bool}
    (hv : IsBoolOrSymBool ρ b v) (hm : MoveAtΩ (Ω.substLoan ℓ₁ ℓ₀) p h v Ω'_b) :
    ∃ Ω'_a, MoveAtΩ Ω p h v Ω'_a ∧ Ω'_b = Ω'_a.substLoan ℓ₁ ℓ₀ := by
  obtain ⟨hr_b, hlook_b, hupd_b⟩ := hm
  have hroot := Hole.root_eq_id_of_rootIdent? (hr_b.rootIdent?_of_ne_imm (by decide)).1
  have hr_a : ResolvePlace Ω .mov p h ∧ h.root = .id (.var p.rootVar) := by
    refine @ResolvePlace.rec (Ω.substLoan ℓ₁ ℓ₀)
      (fun k q h' _ => k = .mov → ResolvePlace Ω .mov q h' ∧ h'.root = .id (.var q.rootVar))
      (fun k q h' _ => k = .mov → ResolvePlaceIn Ω .mov q h' ∧ h'.root = .id (.var q.rootVar))
      (fun {k x τ} hdom _ => ⟨.base (by simpa [State.inDom, State.substLoan_apply] using hdom), rfl⟩)
      (fun hp hl ih hk => by rw [State.lookup_substLoan_id ℓ₁ ℓ₀ (ih hk).2] at hl; obtain ⟨z, hz, he⟩ := Option.map_eq_some_iff.mp hl; cases z <;> cases he; exact ⟨.projPairFst (ih hk).1 hz, (ih hk).2⟩)
      (fun hp hl hf ih hk => by rw [State.lookup_substLoan_id ℓ₁ ℓ₀ (ih hk).2] at hl; obtain ⟨z, hz, he⟩ := Option.map_eq_some_iff.mp hl; cases z <;> cases he; exact ⟨.projPairSnd (ih hk).1 hz ((Val.sizeof_substLoan ℓ₁ ℓ₀ _).symm.trans hf), (ih hk).2⟩)
      (fun hp hl ih hk => by rw [State.lookup_substLoan_id ℓ₁ ℓ₀ (ih hk).2] at hl; obtain ⟨z, hz, he⟩ := Option.map_eq_some_iff.mp hl; cases z <;> cases he; exact ⟨.projSumLeft (ih hk).1 hz, (ih hk).2⟩)
      (fun hp hl ih hk => by rw [State.lookup_substLoan_id ℓ₁ ℓ₀ (ih hk).2] at hl; obtain ⟨z, hz, he⟩ := Option.map_eq_some_iff.mp hl; cases z <;> cases he; exact ⟨.projSumRight (ih hk).1 hz, (ih hk).2⟩)
      (fun hk _ _ _ h => by subst h; rcases hk with h | h <;> cases h)
      (fun _ _ _ _ h => nomatch h) (fun _ ih hk => ⟨.sub (ih hk).1, (ih hk).2⟩) (fun _ _ _ h => nomatch h)
      .mov p h hr_b rfl
  rw [State.lookup_substLoan_id ℓ₁ ℓ₀ hroot] at hlook_b
  obtain ⟨z, hlook_a, hz_eq⟩ := Option.map_eq_some_iff.mp hlook_b
  have hzv : z = v := by cases hv <;> cases z <;> simp only [Val.substLoan] at hz_eq <;> cases hz_eq <;> rfl
  subst hzv
  have hupd_sl : ∀ {h₁ w Ω₁}, h₁.root = .id (.var p.rootVar) → (Ω.substLoan ℓ₁ ℓ₀).update h₁ (w.substLoan ℓ₁ ℓ₀) = some Ω₁ →
      ∃ Ω₀, Ω.update h₁ w = some Ω₀ ∧ Ω₁ = Ω₀.substLoan ℓ₁ ℓ₀ := by
    intro h₁; induction h₁ with
    | id i =>
      intro w Ω₁ hr₁ hu; cases hr₁; simp only [State.update, Option.some.injEq] at hu ⊢
      refine ⟨Ω.set (.var p.rootVar) w, rfl, ?_⟩
      subst hu; apply State.ext
      · intro id'; simp only [State.set_apply, State.substLoan_apply]; split <;> rfl
      · rfl
    | abs _ _ => intro _ _ hr₁; cases hr₁
    | step h₀ δ ih =>
      intro w Ω₁ hr₁ hu
      have hle := State.lookup_substLoan_id (Ω := Ω) ℓ₁ ℓ₀ (h := h₀) hr₁
      cases δ <;> simp only [State.update] at hu ⊢ <;> rw [hle] at hu <;>
        cases hm : Ω.lookup h₀ with
        | none => simp [hm] at hu
        | some q => cases q <;> (simp only [hm, Option.map_some, Val.substLoan] at hu ⊢; first | contradiction | exact ih hr₁ hu)
  obtain ⟨Ω'_a, hupd_a, heq_b⟩ := hupd_sl (w := .bot p.ty) hroot hupd_b
  exact ⟨Ω'_a, ⟨hr_a.1, hlook_a, hupd_a⟩, heq_b⟩

private theorem ToAbsEnv.lookup?_symVar_eq {e₀ : HLLC.Expr} {w₀ : Val} {As₀ : List RegionAbs}
    {ρ₀ : HLLCEnv} {i : Nat} {ρ₁ : HLLCEnv} (ht : ToAbsEnv e₀ w₀ As₀ ρ₀ i ρ₁) (σ : SymId) :
    ρ₁.lookup? (symVar σ) = ρ₀.lookup? (symVar σ) := by
  induction ht with
  | empty _ => rfl
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ihl ihr => exact ihr.trans ihl
  | plain a _ _ | sharedBorrow a _ _ _ | mutLoan a _ _ _ => simp [symVar_ne_backVar σ a]
  | sharedLoan a _ _ _ => dsimp [applyToAbsSharedLoanEnv]; simp [symVar_ne_backVar σ a]
  | mutBorrow a _ _ _ _ _ _ => dsimp [applyToAbsMutBorrowEnv]; simp [symVar_ne_backVar σ a]

private theorem State.erase_unnamed_pushAbsList_set_var (Ω : State) (u : Unnamed)
    (As : List RegionAbs) (x : Var) (vx : Val) :
    ((Ω.erase (.unnamed u)).pushAbsList As).set (.var x) vx =
      ((Ω.set (.var x) vx).erase (.unnamed u)).pushAbsList As :=
  State.ext (fun i => by
    simp only [State.set_apply, State.pushAbsList_apply, State.erase_apply]
    by_cases h1 : i = .var x
    · subst h1; simp
    · by_cases h2 : i = .unnamed u
      · subst h2; simp
      · simp [h1, h2]) rfl

private theorem State.set_unnamed_set_var (Ω : State) (u : Unnamed) (w : Val) (x : Var) (vx : Val) :
    (Ω.set (.unnamed u) w).set (.var x) vx = (Ω.set (.var x) vx).set (.unnamed u) w :=
  State.ext (fun i => by
    simp only [State.set_apply]
    by_cases h1 : i = .var x
    · subst h1; simp
    · by_cases h2 : i = .unnamed u
      · subst h2; simp
      · simp [h1, h2]) rfl

private theorem MoveAtΩ.pullback_upd_set_unnamed {Ω₀ Ω₁ Ω'_b : State} {ρ : HLLCEnv}
    {h₀ h : Hole} {u_m u_n w v : Val} {u : Unnamed} {p : Place} {b : Bool}
    (hlook : Ω₀.lookup h₀ = some u_m) (hupd : Ω₀.update h₀ u_n = some Ω₁)
    (hnm : u_n.isNonMovTarget = Bool.true) (hsz_u : u_m.sizeof = u_n.sizeof)
    (hv : IsBoolOrSymBool ρ b v) (hm : MoveAtΩ (Ω₁.set (.unnamed u) w) p h v Ω'_b) :
    ∃ Ω'_a Ω'_1, MoveAtΩ Ω₀ p h v Ω'_a ∧ Ω'_a.lookup h₀ = some u_m ∧
      Ω'_a.update h₀ u_n = some Ω'_1 ∧ Ω'_1 (.unnamed u) = Ω₁ (.unnamed u) ∧
      Ω'_b = Ω'_1.set (.unnamed u) w := by
  obtain ⟨Ω'_1, vx', hm_1, h1_eq, hb_eq⟩ := MoveAtΩ.pullback_var_eq Ω₁ hm
    (fun _ => State.set_ne (id := .unnamed u) Ω₁ w (fun h => nomatch h))
  obtain ⟨Ω'_a, hm_a, hlook', hupd', _⟩ := MoveAtΩ.pullback_nonMov_update hlook hupd hnm hsz_u hv hm_1
  refine ⟨Ω'_a, Ω'_1, hm_a, hlook', hupd', ?_, ?_⟩
  · rw [h1_eq]; exact State.set_ne (id := .var p.rootVar) (id' := .unnamed u) Ω₁ vx' (fun h => nomatch h)
  · rw [hb_eq, h1_eq]; exact State.set_unnamed_set_var Ω₁ u w p.rootVar vx'

private theorem EvalVal.congr_find {Ω₁ Ω₂ : State} {ρ : HLLCEnv} {w : Val} {out : Option HLLC.Val}
    (hev : EvalVal Ω₁ ρ w out) (hfind : ∀ ℓ, Ω₂.findSharedLoanVal? ℓ = Ω₁.findSharedLoanVal? ℓ) :
    EvalVal Ω₂ ρ w out := by
  induction hev with
  | lit l => exact .lit l
  | sym σ τ => exact .sym σ τ
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih
  | borrowShr τ hf _ ih => exact .borrowShr τ ((hfind _).trans hf) ih
  | borrowRes τ hf _ ih => exact .borrowRes τ ((hfind _).trans hf) ih
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ

private theorem MoveAtΩ.evalHoleOrVal_loanShr {S₀ : EnvState} {Ω'_a : State}
    {p : Place} {h h_loan : Hole} {ℓ₀ : Loan} {v v_m : Val} {b : Bool} {hv? : Option HLLC.Val}
    (hS_a : S₀.WF) (hS'_a : (S₀.stepTo Ω'_a S₀.ρ).WF)
    (hm_a : MoveAtΩ S₀.Ω p h v_m Ω'_a) (hv_a : IsBoolOrSymBool S₀.ρ b v_m)
    (hlook : S₀.Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hlook' : Ω'_a.lookup h_loan = some (.loanShr ℓ₀ v))
    (huniq : h_loan.UniqueAbsIn S₀.Ω)
    (heval : EvalHoleOrVal S₀.Ω S₀.ρ h_loan v hv?) :
    EvalHoleOrVal Ω'_a S₀.ρ h_loan v hv? := by
  have hroot := Hole.root_eq_id_of_rootIdent? (hm_a.1.rootIdent?_of_ne_imm (by decide)).1
  have hbind : ∀ {q : Hole} {u w : Val} {Ω' : State},
      q.root = .id (.var p.rootVar) → q.insideBorrowedValue = Bool.false →
      S₀.Ω.lookup q = some u → S₀.Ω.update q w = some Ω' →
      (∀ ℓ, w.findSharedLoan? ℓ = u.findSharedLoan? ℓ) →
      ∀ id ℓ, (Ω' id).bind (Val.findSharedLoan? ℓ) = (S₀.Ω id).bind (Val.findSharedLoan? ℓ) := by
    intro q; induction q with
    | id i =>
      intro u w Ω' hr _ hl hu huw id ℓ; cases hr
      simp only [State.lookup] at hl; simp only [State.update, Option.some.injEq] at hu; subst hu
      by_cases he : id = .var p.rootVar
      · subst he; simp [hl, huw ℓ]
      · simp [State.set_ne _ _ he]
    | abs _ _ => intro _ _ _ hr; cases hr
    | step q₀ δ ih =>
      intro u w Ω' hr hnb hl hu huw
      cases δ with
      | borrowMut | loanShr => simp [Hole.insideBorrowedValue, ValStep.isBorrowed] at hnb
      | fst | snd | left | right =>
        have hnb₀ : q₀.insideBorrowedValue = Bool.false := by simpa [Hole.insideBorrowedValue, ValStep.isBorrowed] using hnb
        simp only [State.lookup] at hl; simp only [State.update] at hu
        split at hl <;> try contradiction
        rename_i hq₀; rw [hq₀] at hu; cases hl
        exact ih hr hnb₀ hq₀ hu fun ℓ => by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, huw ℓ]
  have hfeq := hbind hroot hm_a.1.mov_insideBorrowed_false hm_a.2.1 hm_a.2.2
    (fun _ => by cases hv_a <;> rfl)
  have hfind_eq : ∀ ℓ, Ω'_a.findSharedLoanVal? ℓ = S₀.Ω.findSharedLoanVal? ℓ := fun ℓ => by
    apply Option.ext; intro q
    rw [State.findSharedLoanVal?_eq_some_iff (Ω := Ω'_a) (hS'_a.uniqueLoanShr ℓ),
        State.findSharedLoanVal?_eq_some_iff (hS_a.uniqueLoanShr ℓ), hm_a.abs_eq]
    apply or_congr_left
    simp only [← Option.bind_eq_some_iff, hfeq _ ℓ]
  have hf₀ := State.findSharedLoanVal?_of_lookup_loanShr (hS_a.uniqueLoanShr ℓ₀) hlook huniq
  obtain ⟨hv_v, hev_v⟩ := hS_a.evalVal_of_findSharedLoanVal? hf₀
  obtain ⟨hv'?, heval'⟩ := EvalHoleOrVal.exists_of_wf hS'_a h_loan
    (fun ℓ' hc => containsBorrowShrRes_of_lookup hlook' (by simpa [Val.containsBorrowShrRes] using hc))
  rw [EvalHoleOrVal.of_evalVal_some hev_v heval, ← EvalHoleOrVal.of_evalVal_some (hev_v.congr_find hfind_eq) heval']
  exact heval'

private theorem MoveAtΩ.uniqInner_pullback {Ω₀ Ω'_a : State} {ρ : HLLCEnv}
    {p : Place} {h h_loan : Hole} {ℓ₀ : Loan} {v v_m : Val} {b : Bool}
    (hlook : Ω₀.lookup h_loan = some (.loanShr ℓ₀ v)) (hdisj : h_loan.Disjoint h)
    (hm_a : MoveAtΩ Ω₀ p h v_m Ω'_a) (hv_a : IsBoolOrSymBool ρ b v_m)
    (hui : ∀ Ω_c, Ω₀.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ') :
    ∀ Ω'_c, Ω'_a.update h_loan (.lit .unit) = some Ω'_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω'_c.containsLoanShr ℓ' ∧ ¬ Ω'_c.containsLoanMut ℓ' ∧ ¬ Ω'_c.containsBorrowMut ℓ' := by
  intro Ω'_c hupd'_c ℓ' hmem
  obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
  obtain ⟨Ω₁₂, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj hupd_c hm_a.2.2
  rw [hupd'_c] at hc₂; cases hc₂
  have hroot := Hole.root_eq_id_of_rootIdent? (hm_a.1.rootIdent?_of_ne_imm (by decide)).1
  have hl_c : Ω_c.lookup h = some v_m := (State.lookup_of_update_disjoint hdisj hupd_c).trans hm_a.2.1
  obtain ⟨habs, hne, z, z', hz, hz', hcnt⟩ := State.update_id_same_loan_counts hroot hl_c hc₁
    (fun _ => by cases hv_a <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
  obtain ⟨ns, nm, nb⟩ := hui Ω_c hupd_c ℓ' hmem
  have tr : ∀ (P : Val → Bool) (PA : RegionAbs → Bool), P z' = P z →
      ¬ ((∃ id u, Ω_c id = some u ∧ P u = Bool.true) ∨ (∃ A ∈ Ω_c.abs, PA A = Bool.true)) →
      ¬ ((∃ id u, Ω'_c id = some u ∧ P u = Bool.true) ∨ (∃ A ∈ Ω'_c.abs, PA A = Bool.true)) := by
    intro P PA hP hn hcon; apply hn; rw [habs] at hcon
    refine hcon.imp_left fun ⟨id, u, hg, hu⟩ => ?_
    by_cases he : id = .var p.rootVar
    · subst he; rw [hz'] at hg; cases hg; exact ⟨_, z, hz, hP.symm.trans hu⟩
    · exact ⟨id, u, (hne id he).symm.trans hg, hu⟩
  exact ⟨tr _ _ (hcnt ℓ').1 ns, tr _ _ (hcnt ℓ').2.2.1 nm, tr _ _ (hcnt ℓ').2.2.2.1 nb⟩

private theorem MoveBoolAt.pullback {S_a S_b S'_b : EnvState} {p : Place} {h : Hole} {b : Bool}
    (hS_a : S_a.WF) (hrel : StateRelEnv S_a S_b) (hm : MoveBoolAt S_b p h b S'_b) :
    ∃ S'_a, MoveBoolAt S_a p h b S'_a ∧ StateRelEnv S'_a S'_b := by
  induction hrel generalizing S'_b with
  | refl _ => exact ⟨S'_b, hm, .refl _⟩
  | trans h₁ h₂ ih₁ ih₂ =>
    obtain ⟨S'_m, hm_m, hr₂⟩ := ih₂ (h₁.preserves_wf hS_a) hm
    obtain ⟨S'_a, hm_a, hr₁⟩ := ih₁ hS_a hm_m
    exact ⟨S'_a, hm_a, hr₁.trans hr₂⟩
  | @envEquiv Ω ρ₀ ρ₁ hsym habs hlive htmp =>
    have hS_b := (StateRelEnv.envEquiv hsym habs hlive htmp).preserves_wf hS_a
    obtain ⟨hr_b, v, Ω', hlook_b, hv_b, hupd_b, hsz, rfl⟩ := hm
    dsimp only [EnvState.stepTo] at hr_b hlook_b hv_b hupd_b ⊢
    have hm_ω : MoveAtΩ Ω p h v Ω' := ⟨hr_b, hlook_b, hupd_b⟩
    have hv_a : IsBoolOrSymBool ρ₀ b v := hv_b.congr_ρ fun σ hc =>
      let ⟨_, h₀, h₁⟩ := hsym σ fun hf => by rw [State.containsSym_false_of_lookup_of_freshSym hf hlook_b] at hc; cases hc
      h₀.trans h₁.symm
    have hm_a : MoveBoolAt { Ω := Ω, ρ := ρ₀ } p h b { Ω := Ω', ρ := ρ₀ } :=
      ⟨hr_b, v, Ω', hlook_b, hv_a, hupd_b, hsz, rfl⟩
    refine ⟨_, hm_a, StateRelEnv.of_wf_sym_abs rfl (hm_a.preserves_wf hS_a)
      (MoveBoolAt.preserves_wf hS_b ⟨hr_b, v, Ω', hlook_b, hv_b, hupd_b, hsz, rfl⟩)
      (fun σ hnf => let ⟨_, h₀, h₁⟩ := hsym σ (mt ((hm_ω.loan_sym_props hv_b).1 σ) hnf); h₀.trans h₁.symm)
      fun A hA f₀ f₁ hf₀ hf₁ => ?_⟩
    rw [hm_ω.abs_eq] at hA; obtain ⟨_, _, _, _, g₀, g₁, hce⟩ := habs A hA
    rw [g₀] at hf₀; rw [g₁] at hf₁; cases hf₀; cases hf₁; exact hce
  | @toSymbolic S₀ Ω_r h₀ v σ τ hv hlook hplain hfresh hupd heval hsize hty huniq =>
    have hS_b := (StateRelEnv.toSymbolic hlook hplain hfresh hupd heval hsize hty huniq).preserves_wf hS_a
    obtain ⟨hr_b, v_m, Ω'_b, hlook_b, hv_b, hupd_b, hsz, rfl⟩ := hm
    dsimp only [EnvState.stepTo] at hr_b hlook_b hv_b hupd_b ⊢
    rcases Hole.trichotomy_of_lookup_isAtomic (State.lookup_of_update hupd) (Val.isAtomic_sym σ τ) hlook_b with ⟨vh, rfl⟩ | hdisj
    · have hl₀ := State.lookup_of_update hupd; rw [State.lookup_append hlook_b] at hl₀
      obtain ⟨rfl, heq_v⟩ := Val.lookup_eq_of_isAtomic hv_b.isAtomic hl₀; rw [Hole.append] at *; subst heq_v
      cases hv_b with | sym hρ =>
      simp only [HLLCEnv.lookup?_set, ↓reduceIte, Option.some.injEq] at hρ; subst hρ
      have hv_a := IsBoolOrSymBool.of_plain_bool_evalVal hplain hty heval
      have hr_a := ResolvePlace.mov_of_update_not_strict_prefix hlook hupd hsize (.inl rfl) hr_b
      have hupd_a : S₀.Ω.update h (.bot p.ty) = some Ω'_b := (State.update_idem hupd _).symm.trans hupd_b
      have hm_a : MoveBoolAt S₀ p h b (S₀.stepTo Ω'_b S₀.ρ) := ⟨hr_a, v, Ω'_b, hlook, hv_a, hupd_a, hsz, rfl⟩
      have hf' := (MoveAtΩ.loan_sym_props hv_a ⟨hr_a, hlook, hupd_a⟩).1 σ hfresh
      exact ⟨_, hm_a, StateRelEnv.of_wf_eq_sym_back rfl (hm_a.preserves_wf hS_a)
        (MoveBoolAt.preserves_wf (b := b) hS_b ⟨hr_b, _, Ω'_b, hlook_b, .sym (by simp), hupd_b, hsz, rfl⟩)
        (fun σ' hnf => by simp [show symVar σ' ≠ symVar σ from mt symVar_inj.mp fun he => hnf (he ▸ hf')])
        (fun a => by simp [(symVar_ne_backVar σ a).symm])⟩
    · have hr_a := ResolvePlace.mov_of_update_not_strict_prefix hlook hupd hsize (.inr hdisj.1) hr_b
      have hlook_a : S₀.Ω.lookup h = some v_m := (State.lookup_of_update_disjoint hdisj hupd).symm.trans hlook_b
      have hv_a : IsBoolOrSymBool S₀.ρ b v_m := hv_b.congr_ρ fun σ' hc => by
        simp [show symVar σ' ≠ symVar σ from mt symVar_inj.mp fun he => by
          rw [State.containsSym_false_of_lookup_of_freshSym (he ▸ hfresh) hlook_a] at hc; cases hc]
      obtain ⟨Ω'_a, hupd_a, _⟩ := State.update_lookup_self hlook_a (.bot p.ty)
      obtain ⟨Ω₁₂, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj hupd hupd_a; rw [hupd_b] at hc₁; cases hc₁
      have hm_ω : MoveAtΩ S₀.Ω p h v_m Ω'_a := ⟨hr_a, hlook_a, hupd_a⟩
      exact ⟨_, ⟨hr_a, v_m, Ω'_a, hlook_a, hv_a, hupd_a, hsz, rfl⟩,
        .toSymbolic ((State.lookup_of_update_disjoint hdisj.symm hupd_a).trans hlook) hplain
          ((hm_ω.loan_sym_props hv_a).1 σ hfresh) hc₂ (heval.of_isPlainVal hplain (fun _ _ => rfl)) hsize hty
          ((Hole.uniqueAbsIn_of_abs_eq hm_ω.abs_eq).mpr huniq)⟩
  | @moveValue S₀ Ω₁ h₀ v₀ u τ hv? ρ' hlook hno hnb hna hupd hfresh heval href hsize hnotBot hty =>
    have hS_b := (StateRelEnv.moveValue hlook hno hnb hna hupd hfresh heval href hsize hnotBot hty).preserves_wf hS_a
    obtain ⟨hr_b, v, Ω'_b, hlook_b, hv_b, hupd_b, hsz, rfl⟩ := hm
    dsimp only [EnvState.stepTo] at hr_b hlook_b hv_b hupd_b ⊢
    have hv_a : IsBoolOrSymBool S₀.ρ b v := hv_b.congr_ρ fun σ _ =>
      ((href.lookup?_symVar σ).trans (HLLCEnv.lookup?_setOpt_of_ne S₀.ρ (anonVar_ne_symVar u σ).symm hv?)).symm
    obtain ⟨Ω'_a, Ω'_1, hm_a, hlook', hupd', hfeq, rfl⟩ :=
      MoveAtΩ.pullback_upd_set_unnamed hlook hupd rfl hsize hv_b ⟨hr_b, hlook_b, hupd_b⟩
    have hm_ba : MoveBoolAt S₀ p h b (S₀.stepTo Ω'_a S₀.ρ) := ⟨hm_a.1, v, Ω'_a, hm_a.2.1, hv_a, hm_a.2.2, hsz, rfl⟩
    have hS'_a := hm_ba.preserves_wf hS_a
    have hS'_b := MoveBoolAt.preserves_wf hS_b ⟨hr_b, v, _, hlook_b, hv_b, hupd_b, hsz, rfl⟩
    obtain ⟨hv'?, heval'⟩ := EvalHoleOrVal.exists_of_wf hS'_a h₀ (fun ℓ' hc => containsBorrowShrRes_of_lookup hlook' hc)
    obtain ⟨ρ'_m, href'⟩ := RefreshHoleRootEnv.exists_of_wf_find hS'_b hS'_b.wf_Ω hS'_b.uniqueLoanShr h₀
      (S₀.ρ.setOpt (anonVar u) hv'?) (fun _ _ => rfl)
    have hmid := StateRelEnv.moveValue (S_l := S₀.stepTo Ω'_a S₀.ρ)
      hlook' hno hnb hna hupd' (hfeq.trans hfresh) heval' href' hsize hnotBot hty
    refine ⟨_, hm_ba, hmid.trans (StateRelEnv.of_wf_eq_sym_back rfl (hmid.preserves_wf hS'_a) hS'_b (fun σ _ => ?_) (fun a => ?_))⟩
    · exact (href'.lookup?_symVar σ).trans ((HLLCEnv.lookup?_setOpt_of_ne S₀.ρ (anonVar_ne_symVar u σ).symm hv'?).trans
        ((HLLCEnv.lookup?_setOpt_of_ne S₀.ρ (anonVar_ne_symVar u σ).symm hv?).symm.trans (href.lookup?_symVar σ).symm))
    · exact (href'.lookup?_backVar a).trans ((HLLCEnv.lookup?_setOpt_of_ne S₀.ρ (anonVar_ne_backVar u a).symm hv'?).trans
        ((HLLCEnv.lookup?_setOpt_of_ne S₀.ρ (anonVar_ne_backVar u a).symm hv?).symm.trans (href.lookup?_backVar a).symm))
  | @toAbs S₀ u v₀ As e_src ρ_out hlook hsrc htoAbs hnodup hfresh =>
    obtain ⟨hr_b, v, Ω'_b, hlook_b, hv_b, hupd_b, hsz, rfl⟩ := hm
    dsimp only [EnvState.stepTo] at hr_b hlook_b hv_b hupd_b ⊢
    obtain ⟨Ω'_a, vx', hm_a, rfl, rfl⟩ := MoveAtΩ.pullback_var_eq S₀.Ω ⟨hr_b, hlook_b, hupd_b⟩
      (fun _ => by simp [State.pushAbsList_apply, State.erase_apply])
    have hv_a : IsBoolOrSymBool S₀.ρ b v := hv_b.congr_ρ fun σ _ =>
      ((htoAbs.lookup?_symVar_eq σ).trans (by simp [(anonVar_ne_symVar u σ).symm])).symm
    have hsrc' : ToAbsSourceExpr (S₀.Ω.set (.var p.rootVar) vx') S₀.ρ u v₀ e_src := by
      cases hsrc with | bound h => exact .bound h | unbound h₁ h₂ => exact .unbound h₁ h₂
    rw [State.erase_unnamed_pushAbsList_set_var]
    exact ⟨_, ⟨hm_a.1, v, _, hm_a.2.1, hv_a, hm_a.2.2, hsz, rfl⟩,
      .toAbs ((State.set_ne (id := .var p.rootVar) (id' := .unnamed u) S₀.Ω vx' (fun h => nomatch h)).trans hlook) hsrc' htoAbs hnodup hfresh⟩
  | @mergeAbs S₀ A₀ A₁ A ρ_out hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    obtain ⟨hr_b, v, Ω'_b, hlook_b, hv_b, hupd_b, hsz, rfl⟩ := hm
    dsimp only [EnvState.stepTo] at hr_b hlook_b hv_b hupd_b ⊢
    obtain ⟨Ω'_a, vx', hm_a, rfl, rfl⟩ := MoveAtΩ.pullback_var_eq S₀.Ω ⟨hr_b, hlook_b, hupd_b⟩ (fun _ => rfl)
    have hv_a : IsBoolOrSymBool S₀.ρ b v := hv_b.congr_ρ fun σ _ => by
      cases hmerge; dsimp [applyMergeAbsHLLC]; simp [symVar_ne_backVar]
    obtain ⟨_, vx'', hm_rem, rfl, heq_r⟩ := MoveAtΩ.pullback_var_eq ((S₀.Ω.removeAbs A₀.absId).removeAbs A₁.absId)
      hm_a (fun _ => rfl)
    have hvx : vx' = vx'' := by
      have h0 := congrFun (congrArg State.get? heq_r) (.var p.rootVar)
      simpa [State.set_self] using h0
    subst hvx
    have hlp := hm_rem.loan_sym_props hv_a
    exact ⟨_, ⟨hm_a.1, v, _, hm_a.2.1, hv_a, hm_a.2.2, hsz, rfl⟩,
      .mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs
        (fun ℓ h1 h2 => mt (hlp.2.1 ℓ).mp (hnoDupShr ℓ h1 h2))
        (fun ℓ h1 h2 => ⟨(hlp.2.2.2.2.2.1 ℓ).mpr (hnoDupMut ℓ h1 h2).1, (hnoDupMut ℓ h1 h2).2⟩)⟩
  | @clearAbs S₀ A hA hempty huniq =>
    obtain ⟨hr_b, v, Ω'_b, hlook_b, hv_b, hupd_b, hsz, rfl⟩ := hm
    dsimp only [EnvState.stepTo] at hr_b hlook_b hv_b hupd_b ⊢
    obtain ⟨Ω'_a, vx', hm_a, rfl, rfl⟩ := MoveAtΩ.pullback_var_eq S₀.Ω ⟨hr_b, hlook_b, hupd_b⟩ (fun _ => rfl)
    have hv_a : IsBoolOrSymBool S₀.ρ b v := hv_b.congr_ρ fun σ _ => by simp [symVar_ne_backVar]
    exact ⟨_, ⟨hm_a.1, v, _, hm_a.2.1, hv_a, hm_a.2.2, hsz, rfl⟩, .clearAbs hA hempty huniq⟩
  | @freshMutLoan S₀ Ω₁ h₀ v₀ ℓ₀ τ u hv? ρ' hlook hfreshLoan hupd hfreshAnon heval href hsize hns hna hty =>
    have hS_b := (StateRelEnv.freshMutLoan hlook hfreshLoan hupd hfreshAnon heval href hsize hns hna hty).preserves_wf hS_a
    obtain ⟨hr_b, v, Ω'_b, hlook_b, hv_b, hupd_b, hsz, rfl⟩ := hm
    dsimp only [EnvState.stepTo] at hr_b hlook_b hv_b hupd_b ⊢
    have hv_a : IsBoolOrSymBool S₀.ρ b v := hv_b.congr_ρ fun σ _ =>
      ((href.lookup?_symVar σ).trans ((initFreshMutLoanRootEnv_lookup?_symVar h₀ v₀ τ _ σ).trans
        (HLLCEnv.lookup?_setOpt_of_ne S₀.ρ (anonVar_ne_symVar u σ).symm hv?))).symm
    obtain ⟨Ω'_a, Ω'_1, hm_a, hlook', hupd', hfeq, rfl⟩ :=
      MoveAtΩ.pullback_upd_set_unnamed hlook hupd rfl hsize hv_b ⟨hr_b, hlook_b, hupd_b⟩
    have hm_ba : MoveBoolAt S₀ p h b (S₀.stepTo Ω'_a S₀.ρ) := ⟨hm_a.1, v, Ω'_a, hm_a.2.1, hv_a, hm_a.2.2, hsz, rfl⟩
    have hS'_a := hm_ba.preserves_wf hS_a
    have hS'_b := MoveBoolAt.preserves_wf hS_b ⟨hr_b, v, _, hlook_b, hv_b, hupd_b, hsz, rfl⟩
    obtain ⟨hv'?, heval'⟩ := EvalHoleOrVal.exists_of_wf hS'_a h₀ (fun ℓ' hc => containsBorrowShrRes_of_lookup hlook' hc)
    obtain ⟨ρ'_m, href'⟩ := RefreshHoleRootEnv.exists_of_wf_find hS'_b hS'_b.wf_Ω hS'_b.uniqueLoanShr h₀
      (initFreshMutLoanRootEnv h₀ v₀ τ (S₀.ρ.setOpt (anonVar u) hv'?)) (fun _ _ => rfl)
    have hmid := StateRelEnv.freshMutLoan (S_l := S₀.stepTo Ω'_a S₀.ρ)
      hlook' (((hm_a.loan_sym_props hv_a).2.2.2.2.2.1 ℓ₀).mpr hfreshLoan) hupd' (hfeq.trans hfreshAnon) heval' href' hsize hns hna hty
    refine ⟨_, hm_ba, hmid.trans (StateRelEnv.of_wf_eq_sym_back rfl (hmid.preserves_wf hS'_a) hS'_b (fun σ _ => ?_) (fun a => ?_))⟩
    · exact (href'.lookup?_symVar σ).trans ((initFreshMutLoanRootEnv_lookup?_symVar h₀ v₀ τ _ σ).trans
        ((HLLCEnv.lookup?_setOpt_of_ne S₀.ρ (anonVar_ne_symVar u σ).symm hv'?).trans
          ((HLLCEnv.lookup?_setOpt_of_ne S₀.ρ (anonVar_ne_symVar u σ).symm hv?).symm.trans
            ((initFreshMutLoanRootEnv_lookup?_symVar h₀ v₀ τ _ σ).symm.trans (href.lookup?_symVar σ).symm))))
    · exact (href'.lookup?_backVar a).trans ((initFreshMutLoanRootEnv_lookup?_backVar h₀ v₀ τ _ a).trans
        ((HLLCEnv.lookup?_setOpt_of_ne S₀.ρ (anonVar_ne_backVar u a).symm hv'?).trans
          ((HLLCEnv.lookup?_setOpt_of_ne S₀.ρ (anonVar_ne_backVar u a).symm hv?).symm.trans
            ((initFreshMutLoanRootEnv_lookup?_backVar h₀ v₀ τ _ a).symm.trans (href.lookup?_backVar a).symm))))
  | @freshSharedLoan S₀ Ω_r h₀ v₀ ℓ₀ hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan =>
    obtain ⟨hr_b, v, Ω'_b, hlook_b, hv_b, hupd_b, hsz, rfl⟩ := hm
    dsimp only [EnvState.stepTo] at hr_b hlook_b hv_b hupd_b ⊢
    obtain ⟨Ω'_a, hm_a, hlook', hupd', _⟩ := MoveAtΩ.pullback_nonMov_update hlook hupd rfl rfl hv_b ⟨hr_b, hlook_b, hupd_b⟩
    exact ⟨_, ⟨hm_a.1, v, Ω'_a, hm_a.2.1, hv_b, hm_a.2.2, hsz, rfl⟩,
      .freshSharedLoan hlook' (((hm_a.loan_sym_props hv_b).2.2.2.2.2.1 ℓ₀).mpr hfreshLoan) hupd'
        hnotLoanShr ((Hole.uniqueAbsIn_of_abs_eq hm_a.abs_eq).mpr huniq) hnotStepShr hcan⟩
  | @reborrowMutBorrow S₀ Ω₁ h₀ ℓ₀ ℓ₁ v₀ τ u hv? hlook hfreshLoan hupd hfreshAnon heval hsize huniq hty =>
    have hS_b := (StateRelEnv.reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon heval hsize huniq hty).preserves_wf hS_a
    obtain ⟨hr_b, v, Ω'_b, hlook_b, hv_b, hupd_b, hsz, rfl⟩ := hm
    dsimp only [EnvState.stepTo] at hr_b hlook_b hv_b hupd_b ⊢
    have hv_a : IsBoolOrSymBool S₀.ρ b v := hv_b.congr_ρ fun σ _ =>
      (HLLCEnv.lookup?_setOpt_of_ne S₀.ρ (anonVar_ne_symVar u σ).symm hv?).symm
    obtain ⟨Ω'_a, Ω'_1, hm_a, hlook', hupd', hfeq, rfl⟩ :=
      MoveAtΩ.pullback_upd_set_unnamed hlook hupd rfl rfl hv_b ⟨hr_b, hlook_b, hupd_b⟩
    have hm_ba : MoveBoolAt S₀ p h b (S₀.stepTo Ω'_a S₀.ρ) := ⟨hm_a.1, v, Ω'_a, hm_a.2.1, hv_a, hm_a.2.2, hsz, rfl⟩
    have hS'_a := hm_ba.preserves_wf hS_a
    have hS'_b := MoveBoolAt.preserves_wf hS_b ⟨hr_b, v, _, hlook_b, hv_b, hupd_b, hsz, rfl⟩
    obtain ⟨hv'?, heval'⟩ := EvalHoleOrVal.exists_of_wf hS'_a h₀
      (fun ℓ' hc => containsBorrowShrRes_of_lookup hlook' (by simpa [Val.containsBorrowShrRes] using hc))
    have hmid := StateRelEnv.reborrowMutBorrow (S_l := S₀.stepTo Ω'_a S₀.ρ)
      hlook' (((hm_a.loan_sym_props hv_a).2.2.2.2.2.1 ℓ₁).mpr hfreshLoan) hupd' (hfeq.trans hfreshAnon) heval' hsize
      ((Hole.uniqueAbsIn_of_abs_eq hm_a.abs_eq).mpr huniq) hty
    refine ⟨_, hm_ba, hmid.trans (StateRelEnv.of_wf_eq_sym_back rfl (hmid.preserves_wf hS'_a) hS'_b (fun σ _ => ?_) (fun a => ?_))⟩
    · exact (HLLCEnv.lookup?_setOpt_of_ne S₀.ρ (anonVar_ne_symVar u σ).symm hv'?).trans
        (HLLCEnv.lookup?_setOpt_of_ne S₀.ρ (anonVar_ne_symVar u σ).symm hv?).symm
    · exact (HLLCEnv.lookup?_setOpt_of_ne S₀.ρ (anonVar_ne_backVar u a).symm hv'?).trans
        (HLLCEnv.lookup?_setOpt_of_ne S₀.ρ (anonVar_ne_backVar u a).symm hv?).symm
  | @freshSharedBorrow S₀ h₀ ℓ₀ v₀ u τ hv? hlook hfreshAnon heval hty =>
    have hS_b := (StateRelEnv.freshSharedBorrow hlook hfreshAnon heval hty).preserves_wf hS_a
    obtain ⟨hr_b, v, Ω'_b, hlook_b, hv_b, hupd_b, hsz, rfl⟩ := hm
    dsimp only [EnvState.stepTo] at hr_b hlook_b hv_b hupd_b ⊢
    have hv_a : IsBoolOrSymBool S₀.ρ b v := hv_b.congr_ρ fun σ _ =>
      (HLLCEnv.lookup?_setOpt_of_ne S₀.ρ (anonVar_ne_symVar u σ).symm hv?).symm
    obtain ⟨Ω'_a, vx', hm_a, ha_eq, rfl⟩ := MoveAtΩ.pullback_var_eq S₀.Ω ⟨hr_b, hlook_b, hupd_b⟩
      (fun _ => State.set_ne (id := .unnamed u) S₀.Ω _ (fun h => nomatch h))
    rw [State.set_unnamed_set_var, ← ha_eq]
    have hdisj := disjoint_of_mov_bool_nonMov hlook rfl hm_a.1 hm_a.2.1 hv_a
    have hlook' : Ω'_a.lookup h₀ = some (.loanShr ℓ₀ v₀) :=
      (State.lookup_of_update_disjoint hdisj.symm hm_a.2.2).trans hlook
    have hm_ba : MoveBoolAt S₀ p h b (S₀.stepTo Ω'_a S₀.ρ) := ⟨hm_a.1, v, Ω'_a, hm_a.2.1, hv_a, hm_a.2.2, hsz, rfl⟩
    have hS'_a := hm_ba.preserves_wf hS_a
    have hS'_b : (S₀.stepTo (Ω'_a.set (.unnamed u) (.borrowShr ℓ₀ τ)) (S₀.ρ.setOpt (anonVar u) hv?)).WF := by
      rw [ha_eq, ← State.set_unnamed_set_var]
      exact MoveBoolAt.preserves_wf hS_b ⟨hr_b, v, _, hlook_b, hv_b, hupd_b, hsz, rfl⟩
    obtain ⟨hv'?, heval'⟩ := EvalHoleOrVal.exists_of_wf hS'_a h₀
      (fun ℓ' hc => containsBorrowShrRes_of_lookup hlook' (by simpa [Val.containsBorrowShrRes] using hc))
    have hfresh' : Ω'_a (.unnamed u) = none := by
      rw [ha_eq]; exact (State.set_ne (id := .var p.rootVar) (id' := .unnamed u) S₀.Ω vx' (fun h => nomatch h)).trans hfreshAnon
    have hmid := StateRelEnv.freshSharedBorrow (S_l := S₀.stepTo Ω'_a S₀.ρ) hlook' hfresh' heval' hty
    refine ⟨_, hm_ba, hmid.trans (StateRelEnv.of_wf_eq_sym_back rfl (hmid.preserves_wf hS'_a) hS'_b (fun σ _ => ?_) (fun a => ?_))⟩
    · exact (HLLCEnv.lookup?_setOpt_of_ne S₀.ρ (anonVar_ne_symVar u σ).symm hv'?).trans
        (HLLCEnv.lookup?_setOpt_of_ne S₀.ρ (anonVar_ne_symVar u σ).symm hv?).symm
    · exact (HLLCEnv.lookup?_setOpt_of_ne S₀.ρ (anonVar_ne_backVar u a).symm hv'?).trans
        (HLLCEnv.lookup?_setOpt_of_ne S₀.ρ (anonVar_ne_backVar u a).symm hv?).symm
  | @reborrowSharedLoan S₀ Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_k v_f splits absId regions hv?
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut hni hui huniq hfs hnes hns hrewS =>
    obtain ⟨hr_b, v_m, Ω'_b, hlook_b, hv_b, hupd_b, hsz, rfl⟩ := hm
    dsimp only [EnvState.stepTo] at hr_b hlook_b hv_b hupd_b ⊢
    obtain ⟨Ω'_3, _, hm_3, rfl, rfl⟩ := MoveAtΩ.pullback_var_eq Ω₃ ⟨hr_b, hlook_b, hupd_b⟩ (fun _ => rfl)
    obtain ⟨Ω'_2, hm_2, hrewS'⟩ := hrewS.pullback_moveAtΩ hv_b hm_3
    obtain ⟨Ω'_1, hm_1, hrew'⟩ := hrew.pullback_moveAtΩ hv_b hm_2
    obtain ⟨Ω'_a, hm_a, hlook', hupd', hdisj⟩ := MoveAtΩ.pullback_nonMov_update hlook hupd rfl
      (by simp only [Val.sizeof, ← Val.sizeof_ty, hpart.ty_eq.2]) hv_b hm_1
    have hv_a : IsBoolOrSymBool S₀.ρ b v_m := hv_b.congr_ρ fun σ hc => by
      have hnc : v_f.containsSym σ = Bool.false := Bool.eq_false_iff.mpr fun hf => by
        rw [State.containsSym_false_of_lookup_of_freshSym (hpart.freshSym_of_containsSym_fresh hf) hm_a.2.1] at hc; cases hc
      simp [bindValSymsOptEnv, symVar_ne_backVar σ absId,
        lookup?_bindValSymsEnv_of_containsSym_false' (hv?.getD (defaultHLLCVal v_f.ty)) S₀.ρ hnc]
    have hm_ba : MoveBoolAt S₀ p h b (S₀.stepTo Ω'_a S₀.ρ) := ⟨hm_a.1, v_m, Ω'_a, hm_a.2.1, hv_a, hm_a.2.2, hsz, rfl⟩
    have hS'_a := hm_ba.preserves_wf hS_a
    have hlp_a := hm_a.loan_sym_props hv_a
    have hlp_2 := hm_2.loan_sym_props hv_b
    have hnoMut' : Ω'_1 = Ω'_2 ∨ (¬ Ω'_2.containsBorrowShrRes ℓ₀ → Ω'_2.FreshLoan ℓ₀) :=
      hnoMut.elim (fun he => .inl (Option.some.inj (hm_1.2.2.symm.trans (he ▸ hm_2.2.2))))
        (fun hn => .inr fun hnb => (hlp_2.2.2.2.2.2.1 ℓ₀).mpr (hn (mt (hlp_2.2.2.1 ℓ₀).mpr hnb)))
    exact ⟨_, hm_ba, StateRelEnv.reborrowSharedLoan (S_l := S₀.stepTo Ω'_a S₀.ρ) (regions := regions)
      hlook' (hpart.mono_freshSym hlp_a.1) ((hlp_a.2.2.2.2.2.1 ℓ₁).mpr hfreshLoan)
      (State.FreshAbsId.of_abs_map_eq (congrArg _ hm_a.abs_eq) hfreshAbs)
      hupd' (mt ((hm_1.loan_sym_props hv_b).2.1 ℓ₀).mp hnoLoanShr) hrew'
      (MoveAtΩ.evalHoleOrVal_loanShr (S₀ := S₀) hS_a hS'_a hm_a hv_a hlook hlook' huniq heval) hnoMut' hni
      (hm_a.uniqInner_pullback hlook hdisj hv_a hui) ((Hole.uniqueAbsIn_of_abs_eq hm_a.abs_eq).mpr huniq)
      (fun q hq => (hlp_a.2.2.2.2.2.1 q.2).mpr (hfs q hq)) hnes hns hrewS'⟩
  | @reborrowSharedBorrow S₀ Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_k v_f splits absId regions hv?
      hloan hpart hfreshLoan hfreshAbs hupd hrew heval hni hui huniq hfs hnes hns hrewS =>
    obtain ⟨hr_b, v_m, Ω'_b, hlook_b, hv_b, hupd_b, hsz, rfl⟩ := hm
    dsimp only [EnvState.stepTo] at hr_b hlook_b hv_b hupd_b ⊢
    obtain ⟨Ω'_3, _, hm_3, rfl, rfl⟩ := MoveAtΩ.pullback_var_eq Ω₃ ⟨hr_b, hlook_b, hupd_b⟩ (fun _ => rfl)
    obtain ⟨Ω'_2, hm_2, hrewS'⟩ := hrewS.pullback_moveAtΩ hv_b hm_3
    obtain ⟨Ω'_1, hm_1, hrew'⟩ := hrew.pullback_moveAtΩ hv_b hm_2
    obtain ⟨Ω'_a, hm_a, hlook', hupd', hdisj⟩ := MoveAtΩ.pullback_nonMov_update hloan hupd rfl
      (by simp only [Val.sizeof, ← Val.sizeof_ty, hpart.ty_eq.1]) hv_b hm_1
    have hv_a : IsBoolOrSymBool S₀.ρ b v_m := hv_b.congr_ρ fun σ hc => by
      have hnc : v_f.containsSym σ = Bool.false := Bool.eq_false_iff.mpr fun hf => by
        rw [State.containsSym_false_of_lookup_of_freshSym (hpart.freshSym_of_containsSym_fresh hf) hm_a.2.1] at hc; cases hc
      simp [bindValSymsOptEnv, symVar_ne_backVar σ absId,
        lookup?_bindValSymsEnv_of_containsSym_false' (hv?.getD (defaultHLLCVal v_f.ty)) S₀.ρ hnc]
    have hm_ba : MoveBoolAt S₀ p h b (S₀.stepTo Ω'_a S₀.ρ) := ⟨hm_a.1, v_m, Ω'_a, hm_a.2.1, hv_a, hm_a.2.2, hsz, rfl⟩
    have hS'_a := hm_ba.preserves_wf hS_a
    have hlp_a := hm_a.loan_sym_props hv_a
    exact ⟨_, hm_ba, StateRelEnv.reborrowSharedBorrow (S_l := S₀.stepTo Ω'_a S₀.ρ) (regions := regions)
      hlook' (hpart.mono_freshSym hlp_a.1) ((hlp_a.2.2.2.2.2.1 ℓ₁).mpr hfreshLoan)
      (State.FreshAbsId.of_abs_map_eq (congrArg _ hm_a.abs_eq) hfreshAbs)
      hupd' hrew' (MoveAtΩ.evalHoleOrVal_loanShr (S₀ := S₀) hS_a hS'_a hm_a hv_a hloan hlook' huniq heval) hni
      (hm_a.uniqInner_pullback hloan hdisj hv_a hui) ((Hole.uniqueAbsIn_of_abs_eq hm_a.abs_eq).mpr huniq)
      (fun q hq => (hlp_a.2.2.2.2.2.1 q.2).mpr (hfs q hq)) hnes hns hrewS'⟩
  | @absEndSharedLoan S₀ Ω_r h₀ ℓ₀ v₀ hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    obtain ⟨hr_b, v, Ω'_b, hlook_b, hv_b, hupd_b, hsz, rfl⟩ := hm
    dsimp only [EnvState.stepTo] at hr_b hlook_b hv_b hupd_b ⊢
    have hdisj : h₀.Disjoint h := Hole.disjoint_of_ne_root fun he => by
      have hr := Hole.root_eq_id_of_rootIdent? (hr_b.rootIdent?_of_ne_imm (by decide)).1
      have hi : ∀ {q : Hole}, q.root = .id (.var p.rootVar) → q.insideAbs = Bool.false := by
        intro q; induction q with
        | id i => intro hq; cases hq; rfl
        | abs _ _ => intro hq; cases hq
        | step _ _ ih => exact ih
      rw [hi (he.trans hr)] at hinAbs; cases hinAbs
    have hr_a := ResolvePlace.mov_of_update_not_strict_prefix hlook hupd rfl (.inr hdisj.1) hr_b
    have hlook_a : S₀.Ω.lookup h = some v := (State.lookup_of_update_disjoint hdisj hupd).symm.trans hlook_b
    obtain ⟨Ω'_a, hupd_a, _⟩ := State.update_lookup_self hlook_a (.bot p.ty)
    obtain ⟨Ω₁₂, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj hupd hupd_a; rw [hupd_b] at hc₁; cases hc₁
    have hm_a : MoveAtΩ S₀.Ω p h v Ω'_a := ⟨hr_a, hlook_a, hupd_a⟩
    have hm_b : MoveAtΩ Ω_r p h v Ω'_b := ⟨hr_b, hlook_b, hupd_b⟩
    exact ⟨_, ⟨hr_a, v, Ω'_a, hlook_a, hv_b, hupd_a, hsz, rfl⟩,
      .absEndSharedLoan hinAbs ((State.lookup_of_update_disjoint hdisj.symm hupd_a).trans hlook)
        (mt ((hm_a.loan_sym_props hv_b).2.2.1 ℓ₀).mp hnoBor) hc₂
        (((hm_b.loan_sym_props hv_b).2.2.2.2.2.1 ℓ₀).mpr hfreshLoan)
        ((Hole.uniqueAbsIn_of_abs_eq hm_a.abs_eq).mpr huniq)⟩
  | @absEndDupSharedBorrow S₀ A ℓ τ₁ τ₂ pre suf hA hvals hloan huniq =>
    obtain ⟨hr_b, v, Ω'_b, hlook_b, hv_b, hupd_b, hsz, rfl⟩ := hm
    dsimp only [EnvState.stepTo] at hr_b hlook_b hv_b hupd_b ⊢
    obtain ⟨Ω'_a, vx', hm_a, ha_eq, rfl⟩ := MoveAtΩ.pullback_var_eq S₀.Ω ⟨hr_b, hlook_b, hupd_b⟩ (fun _ => rfl)
    obtain ⟨h_loan, v_loan, hl⟩ := hloan
    have hdisj := disjoint_of_mov_bool_nonMov hl rfl hm_a.1 hm_a.2.1 hv_b
    have hl' : Ω'_a.lookup h_loan = some (.loanShr ℓ v_loan) :=
      (State.lookup_of_update_disjoint hdisj.symm hm_a.2.2).trans hl
    rw [ha_eq] at hl'
    exact ⟨_, ⟨hm_a.1, v, _, hm_a.2.1, hv_b, ha_eq ▸ hm_a.2.2, hsz, rfl⟩,
      .absEndDupSharedBorrow (S_l := S₀.stepTo (S₀.Ω.set (.var p.rootVar) vx') S₀.ρ) hA hvals ⟨h_loan, v_loan, hl'⟩ huniq⟩
  | @absClearValue S₀ _ _ _ _ hA hplain hvals huniq =>
    obtain ⟨hr_b, v, Ω'_b, hlook_b, hv_b, hupd_b, hsz, rfl⟩ := hm
    dsimp only [EnvState.stepTo] at hr_b hlook_b hv_b hupd_b ⊢
    obtain ⟨_, _, hm_a, rfl, rfl⟩ := MoveAtΩ.pullback_var_eq S₀.Ω ⟨hr_b, hlook_b, hupd_b⟩ (fun _ => rfl)
    exact ⟨_, ⟨hm_a.1, v, _, hm_a.2.1, hv_b, hm_a.2.2, hsz, rfl⟩, .absClearValue hA hplain hvals huniq⟩
  | @absDeconstructPair S₀ _ _ _ _ _ hA hvals hp₀ hp₁ huniq =>
    obtain ⟨hr_b, v, Ω'_b, hlook_b, hv_b, hupd_b, hsz, rfl⟩ := hm
    dsimp only [EnvState.stepTo] at hr_b hlook_b hv_b hupd_b ⊢
    obtain ⟨_, _, hm_a, rfl, rfl⟩ := MoveAtΩ.pullback_var_eq S₀.Ω ⟨hr_b, hlook_b, hupd_b⟩ (fun _ => rfl)
    exact ⟨_, ⟨hm_a.1, v, _, hm_a.2.1, hv_b, hm_a.2.2, hsz, rfl⟩, .absDeconstructPair hA hvals hp₀ hp₁ huniq⟩
  | @absDeconstructSum S₀ _ _ _ _ _ _ hA hw hvals hp huniq =>
    obtain ⟨hr_b, v, Ω'_b, hlook_b, hv_b, hupd_b, hsz, rfl⟩ := hm
    dsimp only [EnvState.stepTo] at hr_b hlook_b hv_b hupd_b ⊢
    obtain ⟨_, _, hm_a, rfl, rfl⟩ := MoveAtΩ.pullback_var_eq S₀.Ω ⟨hr_b, hlook_b, hupd_b⟩ (fun _ => rfl)
    exact ⟨_, ⟨hm_a.1, v, _, hm_a.2.1, hv_b, hm_a.2.2, hsz, rfl⟩, .absDeconstructSum hA hw hvals hp huniq⟩
  | @anonValue S₀ u v₀ hv? hfreshAnon hclear heval =>
    have hS_b := (StateRelEnv.anonValue hfreshAnon hclear heval).preserves_wf hS_a
    obtain ⟨hr_b, v, Ω'_b, hlook_b, hv_b, hupd_b, hsz, rfl⟩ := hm
    dsimp only [EnvState.stepTo] at hr_b hlook_b hv_b hupd_b ⊢
    have hv_a : IsBoolOrSymBool S₀.ρ b v := hv_b.congr_ρ fun σ _ =>
      (HLLCEnv.lookup?_setOpt_of_ne S₀.ρ (anonVar_ne_symVar u σ).symm hv?).symm
    obtain ⟨Ω'_a, vx', hm_a, ha_eq, rfl⟩ := MoveAtΩ.pullback_var_eq S₀.Ω ⟨hr_b, hlook_b, hupd_b⟩
      (fun _ => State.set_ne (id := .unnamed u) S₀.Ω v₀ (fun h => nomatch h))
    rw [State.set_unnamed_set_var, ← ha_eq]
    have hm_ba : MoveBoolAt S₀ p h b (S₀.stepTo Ω'_a S₀.ρ) := ⟨hm_a.1, v, Ω'_a, hm_a.2.1, hv_a, hm_a.2.2, hsz, rfl⟩
    have hS'_a := hm_ba.preserves_wf hS_a
    have hS'_b : (S₀.stepTo (Ω'_a.set (.unnamed u) v₀) (S₀.ρ.setOpt (anonVar u) hv?)).WF := by
      rw [ha_eq, ← State.set_unnamed_set_var]
      exact MoveBoolAt.preserves_wf hS_b ⟨hr_b, v, _, hlook_b, hv_b, hupd_b, hsz, rfl⟩
    obtain ⟨hv'?, heval'⟩ := EvalValDefault.exists_of_isAnonClearable Ω'_a S₀.ρ hclear
    have hfresh' : Ω'_a (.unnamed u) = none := by
      rw [ha_eq]; exact (State.set_ne (id := .var p.rootVar) (id' := .unnamed u) S₀.Ω vx' (fun h => nomatch h)).trans hfreshAnon
    have hmid := StateRelEnv.anonValue (S_l := S₀.stepTo Ω'_a S₀.ρ) hfresh' hclear heval'
    refine ⟨_, hm_ba, hmid.trans (StateRelEnv.of_wf_eq_sym_back rfl (hmid.preserves_wf hS'_a) hS'_b (fun σ _ => ?_) (fun a => ?_))⟩
    · exact (HLLCEnv.lookup?_setOpt_of_ne S₀.ρ (anonVar_ne_symVar u σ).symm hv'?).trans
        (HLLCEnv.lookup?_setOpt_of_ne S₀.ρ (anonVar_ne_symVar u σ).symm hv?).symm
    · exact (HLLCEnv.lookup?_setOpt_of_ne S₀.ρ (anonVar_ne_backVar u a).symm hv'?).trans
        (HLLCEnv.lookup?_setOpt_of_ne S₀.ρ (anonVar_ne_backVar u a).symm hv?).symm
  | @absPerm S₀ A vals' hA hperm huniq =>
    obtain ⟨hr_b, v, Ω'_b, hlook_b, hv_b, hupd_b, hsz, rfl⟩ := hm
    dsimp only [EnvState.permAbsVals, EnvState.stepTo] at hr_b hlook_b hv_b hupd_b ⊢
    obtain ⟨_, _, hm_a, rfl, rfl⟩ := MoveAtΩ.pullback_var_eq S₀.Ω ⟨hr_b, hlook_b, hupd_b⟩ (fun _ => rfl)
    have hv_a : IsBoolOrSymBool S₀.ρ b v := hv_b.congr_ρ fun σ _ => by dsimp [applyAbsPermHLLC]; simp [symVar_ne_backVar]
    exact ⟨_, ⟨hm_a.1, v, _, hm_a.2.1, hv_a, hm_a.2.2, hsz, rfl⟩, .absPerm hA hperm huniq⟩
  | substLoan hfresh hvalid =>
    obtain ⟨hr_b, v, Ω'_b, hlook_b, hv_b, hupd_b, hsz, rfl⟩ := hm
    obtain ⟨Ω'_a, hm_a, rfl⟩ := MoveAtΩ.pullback_substLoan hv_b ⟨hr_b, hlook_b, hupd_b⟩
    have hlp := hm_a.loan_sym_props hv_b
    exact ⟨_, ⟨hm_a.1, v, Ω'_a, hm_a.2.1, hv_b, hm_a.2.2, hsz, rfl⟩,
      .substLoan ((hlp.2.2.2.2.2.1 _).mpr hfresh) ((hlp.2.2.2.2.2.2 _).mpr hvalid)⟩
  | botCongr hlook hupd hty huniq =>
    obtain ⟨hr_b, v, Ω'_b, hlook_b, hv_b, hupd_b, hsz, rfl⟩ := hm
    obtain ⟨Ω'_a, hm_a, hl', hu', _⟩ := MoveAtΩ.pullback_nonMov_update hlook hupd rfl (sizeof_eq_of_eqUpToRegions hty) hv_b ⟨hr_b, hlook_b, hupd_b⟩
    exact ⟨_, ⟨hm_a.1, v, Ω'_a, hm_a.2.1, hv_b, hm_a.2.2, hsz, rfl⟩,
      .botCongr hl' hu' hty ((Hole.uniqueAbsIn_of_abs_eq hm_a.abs_eq).mpr huniq)⟩
  | borrowCongr hv₀ hlook hupd hty huniq =>
    obtain ⟨hr_b, v, Ω'_b, hlook_b, hv_b, hupd_b, hsz, rfl⟩ := hm
    obtain ⟨Ω'_a, hm_a, hl', hu', _⟩ := MoveAtΩ.pullback_nonMov_update hlook hupd
      (by rcases hv₀ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl) (by rcases hv₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl) hv_b ⟨hr_b, hlook_b, hupd_b⟩
    exact ⟨_, ⟨hm_a.1, v, Ω'_a, hm_a.2.1, hv_b, hm_a.2.2, hsz, rfl⟩,
      .borrowCongr hv₀ hl' hu' hty ((Hole.uniqueAbsIn_of_abs_eq hm_a.abs_eq).mpr huniq)⟩

private theorem move_ifSymbolic_preserves
    {S_l S_r : EnvState} {Ω'_r : State} {p : Place} {h : Hole} {v_r : Val} {σ : SymId}
    (hS_l : S_l.isConcrete) (hS_wf : S_l.WF) (hrel : StateRelEnv S_l S_r)
    (hres_r : ResolvePlace S_r.Ω .mov p h)
    (hlook_r : S_r.lookup h = some v_r)
    (hvalid_r : v_r.canMove = Bool.true)
    (hupd_r : S_r.Ω.update h (.bot p.ty) = some Ω'_r)
    (hsize_r : v_r.sizeof = p.ty.sizeof)
    (hsym : v_r.stripLoans = .sym σ .bool) :
    ∃ S₁_l S'_l,
      ReorgStarEnv .llbcPlus S_l S₁_l ∧
      (((S_r.stepTo Ω'_r S_r.ρ).ρ.lookup? (symVar σ) = some (.lit (.bool Bool.true)) ∧
        EvalOpEnv .llbcPlus S₁_l (.move p) .true S'_l ∧
        StateRelEnv S'_l ((S_r.stepTo Ω'_r S_r.ρ).substSymEnv σ .true)) ∨
       ((S_r.stepTo Ω'_r S_r.ρ).ρ.lookup? (symVar σ) = some (.lit (.bool Bool.false)) ∧
        EvalOpEnv .llbcPlus S₁_l (.move p) .false S'_l ∧
        StateRelEnv S'_l ((S_r.stepTo Ω'_r S_r.ρ).substSymEnv σ .false))) := by
  have hSem_r : S_r.SemWF [] := hrel.preserves_semWF (.of_isConcrete_wf [] hS_l hS_wf)
  have hu_r : UnsharedSymUnique S_r.Ω := UnsharedSymUnique.of_stateRelEnv hrel (.of_isConcrete hS_l)
  have hev_r : EvalOpEnv .llbcSharp S_r (.move p) v_r (S_r.stepTo Ω'_r S_r.ρ) :=
    .move hres_r hlook_r hvalid_r hupd_r hsize_r
  obtain ⟨rfl, hfresh'_r⟩ := hev_r.eq_sym_and_freshSym_of_stripLoans_sym hu_r hsym
  obtain ⟨hv, hlook_ρ, hvt⟩ := hSem_r.sym_wt σ .bool
    (State.containsSymWithTy_of_lookup hlook_r (by simp [Val.containsSymWithTy]))
  cases hvt with | litBool b =>
  have hm_r : MoveBoolAt S_r p h b (S_r.stepTo Ω'_r S_r.ρ) :=
    ⟨hres_r, _, Ω'_r, hlook_r, .sym hlook_ρ, hupd_r, hsize_r.symm, rfl⟩
  obtain ⟨S'_l, hm_l, hrel'⟩ := MoveBoolAt.pullback hS_wf hrel hm_r
  have hS'_r_wf : (S_r.stepTo Ω'_r S_r.ρ).WF := hm_r.preserves_wf hSem_r.wf
  obtain ⟨hres_l, v_l, Ω'_l, hlook_l, hv_l, hupd_l, hsz_l, rfl⟩ := hm_l
  have hvl_eq : v_l = .lit (.bool b) := by
    have hc := val_isConcrete_of_lookup hS_l hlook_l
    cases hv_l with | lit => rfl | sym _ => simp [Val.isConcrete] at hc
  subst hvl_eq
  have hev_l : EvalOpEnv .llbcPlus S_l (.move p) (.lit (.bool b)) (S_l.stepTo Ω'_l S_l.ρ) :=
    .move hres_l hlook_l rfl hupd_l hsz_l.symm
  have hrel_sub : StateRelEnv (S_l.stepTo Ω'_l S_l.ρ) ((S_r.stepTo Ω'_r S_r.ρ).substSymEnv σ (.lit (.bool b))) :=
    hrel'.trans (StateRelEnv.substSymEnv_of_freshSym (.lit (.bool b)) hS'_r_wf hfresh'_r).1
  refine ⟨S_l, S_l.stepTo Ω'_l S_l.ρ, .refl _, ?_⟩
  cases b with
  | true => exact .inl ⟨hlook_ρ, hev_l, hrel_sub⟩
  | false => exact .inr ⟨hlook_ρ, hev_l, hrel_sub⟩

theorem ifSymbolic_preserves
    {S_l S_r S'_r : EnvState} {op : Operand} {v : Val} {σ : SymId}
    (hS_l : S_l.isConcrete)
    (hS_wf : S_l.WF)
    (hrel : StateRelEnv S_l S_r)
    (heval : EvalOpEnv .llbcSharp S_r op v S'_r)
    (hsym : v.stripLoans = .sym σ .bool) :
    ∃ S₁_l S'_l,
      ReorgStarEnv .llbcPlus S_l S₁_l ∧
      ((S'_r.ρ.lookup? (symVar σ) = some (.lit (.bool Bool.true)) ∧
        EvalOpEnv .llbcPlus S₁_l op .true S'_l ∧
        StateRelEnv S'_l (S'_r.substSymEnv σ .true)) ∨
       (S'_r.ρ.lookup? (symVar σ) = some (.lit (.bool Bool.false)) ∧
        EvalOpEnv .llbcPlus S₁_l op .false S'_l ∧
        StateRelEnv S'_l (S'_r.substSymEnv σ .false))) := by
  cases heval with
  | const _ | sumLeft _ | sumRight _ | pair _ _ _ => simp [Val.stripLoans] at hsym
  | copy hread hcopy =>
    obtain ⟨rfl, _⟩ := hcopy.toCopyVal.eq_sym_and_freshSym_of_stripLoans_sym hsym
    exact copy_ifSymbolic_preserves hS_l hS_wf hrel hread hcopy
  | move hres hlook hvalid hupd hsize =>
    exact move_ifSymbolic_preserves hS_l hS_wf hrel hres hlook hvalid hupd hsize hsym

end LeanDev.LLBCSharp
