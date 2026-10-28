/-
  Preservation of `StateRel` (`≤`) by `LLBC+` Operations and Statement Evaluation
  (Appendix C of arXiv:2404.02680: Lemmas C.1, C.2, and Theorem C.4).

  Contents:
  1. Exact hole preservation for `ResolvePlace` with `k ≠ .imm` across `StateRel`.
  2. Preservation of `StateRel` by `AssignSwapVar`, `AssignWrite` (Lemma C.2),
     `DropVars`, and `PopReturn`.
  3. Preservation of `StateRel` / `ValStateRel` by `ReadPlace`, `CopyVal`,
     `EvalOp` (Lemma C.1a), and `PassArgs`.
  4. Preservation of `ValStateRel` by `EvalRval` (Lemma C.1b).
  5. Preservation of `StepResultRel` by `StepEvalStmt .llbcPlus` parameterized by
     `Reorg.preserves_rel` (Theorem C.4).
-/
import LeanDev.LLBCSharp.HoleLemmas
import LeanDev.LLBCSharp.ReorgPreservation
import LeanDev.LLBCSharp.Simulation

namespace LeanDev.LLBCSharp

/-! ## 1. Exact Hole Preservation for `ResolvePlace` with `k ≠ .imm` -/

/-- Root program variable of a place `p`. -/
def Place.rootVar : Place → Var
  | .var x _ => x
  | .deref p => p.rootVar
  | .proj p _ => p.rootVar

/-- When `k ≠ .imm`, `ResolvePlaceIn Ω k p h` can only be `.sub` (`P-SharedLoan` requires `k = .imm`). -/
theorem ResolvePlaceIn.to_resolvePlace_of_ne_imm {Ω : State} {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlaceIn Ω k p h) (hk : k ≠ .imm) :
    ResolvePlace Ω k p h := by
  cases hres with
  | sub hp => exact hp
  | sharedLoan _ _ => exact False.elim (hk rfl)

/-- Any hole `h` resolved with capability `k ≠ .imm` is rooted at `.id (.var p.rootVar)`,
    lies outside region abstractions (`h.insideAbs = false`) and shared values
    (`h.insideSharedValue = false`), lies outside borrowed values when `k = .mov`,
    and is a valid hole in `Ω`. -/
theorem ResolvePlace.root_and_flags_of_ne_imm {Ω : State} {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlace Ω k p h) (hk : k ≠ .imm) :
    h.root = .id (.var p.rootVar) ∧
    h.insideAbs = Bool.false ∧
    h.insideSharedValue = Bool.false ∧
    (k = .mov → h.insideBorrowedValue = Bool.false) ∧
    (∃ v, Ω.lookup h = some v) := by
  induction p generalizing h with
  | var x τ =>
    cases hres with
    | base hdom =>
      simp only [State.inDom, Option.isSome_iff_exists] at hdom
      exact ⟨rfl, rfl, rfl, fun _ => rfl, hdom⟩
  | proj p f ih =>
    cases hres with
    | projPairFst hp hlook =>
      obtain ⟨hroot, hnotAbs, hnotShr, hnotBor, _⟩ := ih (hp.to_resolvePlace_of_ne_imm hk)
      exact ⟨hroot, hnotAbs, hnotShr, hnotBor, _, by simp [State.lookup, hlook]; rfl⟩
    | projPairSnd hp hlook _ =>
      obtain ⟨hroot, hnotAbs, hnotShr, hnotBor, _⟩ := ih (hp.to_resolvePlace_of_ne_imm hk)
      exact ⟨hroot, hnotAbs, hnotShr, hnotBor, _, by simp [State.lookup, hlook]; rfl⟩
    | projSumLeft hp hlook =>
      obtain ⟨hroot, hnotAbs, hnotShr, hnotBor, _⟩ := ih (hp.to_resolvePlace_of_ne_imm hk)
      exact ⟨hroot, hnotAbs, hnotShr, hnotBor, _, by simp [State.lookup, hlook]; rfl⟩
    | projSumRight hp hlook =>
      obtain ⟨hroot, hnotAbs, hnotShr, hnotBor, _⟩ := ih (hp.to_resolvePlace_of_ne_imm hk)
      exact ⟨hroot, hnotAbs, hnotShr, hnotBor, _, by simp [State.lookup, hlook]; rfl⟩
  | deref p ih =>
    cases hres with
    | derefMutBorrow hk_mut hp hlook =>
      obtain ⟨hroot, hnotAbs, hnotShr, _, _⟩ := ih (hp.to_resolvePlace_of_ne_imm hk)
      refine ⟨hroot, hnotAbs, hnotShr, ?_, _, by simp [State.lookup, hlook]; rfl⟩
      intro hmov
      rcases hk_mut with rfl | rfl <;> contradiction
    | derefSharedBorrow _ _ _ =>
      exact False.elim (hk rfl)

/-- If two states agree on identifier `id`, they agree on `lookup h` for every hole rooted at `.id id`. -/
theorem State.lookup_congr_of_root_id {Ω₁ Ω₂ : State} {h : Hole} {id : Ident}
    (hroot : h.root = .id id) (heq : Ω₁ id = Ω₂ id) :
    Ω₁.lookup h = Ω₂.lookup h := by
  induction h with
  | id i =>
    injection hroot with hi
    subst hi
    exact heq
  | abs _ _ => cases hroot
  | step h δ ih =>
    cases δ <;> simp [State.lookup, ih hroot]

/-- Structural transfer principle for `ResolvePlace` when `k ≠ .imm`:
    if `Ω₁` and `Ω₂` agree on `inDom p.rootVar` and `Ω₁` preserves `.pair` (with first-component size),
    `.left`, `.right`, and `.borrowMut` at all holes rooted at `.id (.var p.rootVar)` with
    `insideSharedValue = false`, then `ResolvePlace Ω₂ k p h → ResolvePlace Ω₁ k p h`. -/
theorem ResolvePlace.of_structural_ne_imm {Ω₁ Ω₂ : State} {k : Cap} {p : Place} {h : Hole}
    (hk : k ≠ .imm)
    (hdom : Ω₂.inDom p.rootVar → Ω₁.inDom p.rootVar)
    (hpair : ∀ h₀ v₀ v₁, h₀.root = .id (.var p.rootVar) → h₀.insideSharedValue = Bool.false →
      Ω₂.lookup h₀ = some (.pair v₀ v₁) →
      ∃ v₀' v₁', Ω₁.lookup h₀ = some (.pair v₀' v₁') ∧ v₀'.sizeof = v₀.sizeof)
    (hleft : ∀ h₀ v₀ τ₁, h₀.root = .id (.var p.rootVar) → h₀.insideSharedValue = Bool.false →
      Ω₂.lookup h₀ = some (.left v₀ τ₁) →
      ∃ v₀', Ω₁.lookup h₀ = some (.left v₀' τ₁))
    (hright : ∀ h₀ v₀ τ₀, h₀.root = .id (.var p.rootVar) → h₀.insideSharedValue = Bool.false →
      Ω₂.lookup h₀ = some (.right v₀ τ₀) →
      ∃ v₀', Ω₁.lookup h₀ = some (.right v₀' τ₀))
    (hbor : ∀ h₀ ℓ v₀, h₀.root = .id (.var p.rootVar) → h₀.insideSharedValue = Bool.false →
      Ω₂.lookup h₀ = some (.borrowMut ℓ v₀) →
      ∃ ℓ' v₀', Ω₁.lookup h₀ = some (.borrowMut ℓ' v₀'))
    (hres : ResolvePlace Ω₂ k p h) :
    ResolvePlace Ω₁ k p h := by
  induction p generalizing h with
  | var x τ =>
    cases hres with
    | base hd => exact .base (hdom hd)
  | proj p f ih =>
    cases hres with
    | projPairFst hp hlook =>
      have hp₂ := hp.to_resolvePlace_of_ne_imm hk
      obtain ⟨hroot, _, hnotShr, _, _⟩ := hp₂.root_and_flags_of_ne_imm hk
      have hp₁ := ih hdom hpair hleft hright hbor hp₂
      obtain ⟨v₀', v₁', hlook', _⟩ := hpair _ _ _ hroot hnotShr hlook
      exact .projPairFst (.sub hp₁) hlook'
    | projPairSnd hp hlook hfst =>
      have hp₂ := hp.to_resolvePlace_of_ne_imm hk
      obtain ⟨hroot, _, hnotShr, _, _⟩ := hp₂.root_and_flags_of_ne_imm hk
      have hp₁ := ih hdom hpair hleft hright hbor hp₂
      obtain ⟨v₀', v₁', hlook', hsize⟩ := hpair _ _ _ hroot hnotShr hlook
      exact .projPairSnd (.sub hp₁) hlook' (hsize.trans hfst)
    | projSumLeft hp hlook =>
      have hp₂ := hp.to_resolvePlace_of_ne_imm hk
      obtain ⟨hroot, _, hnotShr, _, _⟩ := hp₂.root_and_flags_of_ne_imm hk
      have hp₁ := ih hdom hpair hleft hright hbor hp₂
      obtain ⟨v₀', hlook'⟩ := hleft _ _ _ hroot hnotShr hlook
      exact .projSumLeft (.sub hp₁) hlook'
    | projSumRight hp hlook =>
      have hp₂ := hp.to_resolvePlace_of_ne_imm hk
      obtain ⟨hroot, _, hnotShr, _, _⟩ := hp₂.root_and_flags_of_ne_imm hk
      have hp₁ := ih hdom hpair hleft hright hbor hp₂
      obtain ⟨v₀', hlook'⟩ := hright _ _ _ hroot hnotShr hlook
      exact .projSumRight (.sub hp₁) hlook'
  | deref p ih =>
    cases hres with
    | derefMutBorrow hk_mut hp hlook =>
      have hp₂ := hp.to_resolvePlace_of_ne_imm hk
      obtain ⟨hroot, _, hnotShr, _, _⟩ := hp₂.root_and_flags_of_ne_imm hk
      have hp₁ := ih hdom hpair hleft hright hbor hp₂
      obtain ⟨ℓ', v₀', hlook'⟩ := hbor _ _ _ hroot hnotShr hlook
      exact .derefMutBorrow hk_mut (.sub hp₁) hlook'
    | derefSharedBorrow _ _ _ =>
      exact False.elim (hk rfl)

/-- If `Ω₁ (.var p.rootVar) = Ω₂ (.var p.rootVar)`, then `ResolvePlace Ω₂ k p h → ResolvePlace Ω₁ k p h`
    for `k ≠ .imm`. -/
theorem ResolvePlace.of_var_eq {Ω₁ Ω₂ : State} {k : Cap} {p : Place} {h : Hole}
    (hk : k ≠ .imm) (hres : ResolvePlace Ω₂ k p h)
    (heq : Ω₁ (.var p.rootVar) = Ω₂ (.var p.rootVar)) :
    ResolvePlace Ω₁ k p h := by
  refine ResolvePlace.of_structural_ne_imm hk ?_ ?_ ?_ ?_ ?_ hres
  · simp [State.inDom, heq]
  · intro h₀ v₀ v₁ hroot _ hlook
    rw [← State.lookup_congr_of_root_id hroot heq] at hlook
    exact ⟨v₀, v₁, hlook, rfl⟩
  · intro h₀ v₀ τ₁ hroot _ hlook
    rw [← State.lookup_congr_of_root_id hroot heq] at hlook
    exact ⟨v₀, hlook⟩
  · intro h₀ v₀ τ₀ hroot _ hlook
    rw [← State.lookup_congr_of_root_id hroot heq] at hlook
    exact ⟨v₀, hlook⟩
  · intro h₀ ℓ v₀ hroot _ hlook
    rw [← State.lookup_congr_of_root_id hroot heq] at hlook
    exact ⟨ℓ, v₀, hlook⟩

/-- If `Ω₁ (.var p.rootVar) = Ω₂ (.var p.rootVar)`, then `ResolvePlace` with `k ≠ .imm` is identical
    in `Ω₁` and `Ω₂`. -/
theorem ResolvePlace.congr_of_var_eq {Ω₁ Ω₂ : State} {k : Cap} {p : Place} {h : Hole}
    (hk : k ≠ .imm) (heq : Ω₁ (.var p.rootVar) = Ω₂ (.var p.rootVar)) :
    ResolvePlace Ω₁ k p h ↔ ResolvePlace Ω₂ k p h :=
  ⟨fun h => ResolvePlace.of_var_eq hk h heq.symm, fun h => ResolvePlace.of_var_eq hk h heq⟩

theorem ResolvePlace.of_set_ne_rootVar {Ω : State} {k : Cap} {p : Place} {h : Hole}
    {id : Ident} (hne : id ≠ .var p.rootVar) (w : Val) (hk : k ≠ .imm) :
    ResolvePlace (Ω.set id w) k p h ↔ ResolvePlace Ω k p h :=
  ResolvePlace.congr_of_var_eq hk (State.set_ne Ω w hne.symm)

theorem ResolvePlace.of_erase_ne_rootVar {Ω : State} {k : Cap} {p : Place} {h : Hole}
    {id : Ident} (hne : id ≠ .var p.rootVar) (hk : k ≠ .imm) :
    ResolvePlace (Ω.erase id) k p h ↔ ResolvePlace Ω k p h :=
  ResolvePlace.congr_of_var_eq hk (State.erase_ne Ω hne.symm)

theorem State.lookup_substLoan_of_root_id {Ω : State} {h : Hole} {id : Ident}
    (hroot : h.root = .id id) (ℓ_new ℓ_old : Loan) :
    (Ω.substLoan ℓ_new ℓ_old).lookup h = (Ω.lookup h).map (Val.substLoan ℓ_new ℓ_old) := by
  induction h with
  | id i => simp [State.lookup]
  | abs _ _ => cases hroot
  | step h δ ih =>
    have ih' := ih hroot
    cases δ <;> simp only [State.lookup, ih'] <;>
      cases Ω.lookup h <;> simp
      <;> rename_i v <;> cases v <;> rfl

theorem ResolvePlace.of_substLoan_ne_imm {Ω : State} {k : Cap} {p : Place} {h : Hole}
    (ℓ_new ℓ_old : Loan) (hk : k ≠ .imm) :
    ResolvePlace (Ω.substLoan ℓ_new ℓ_old) k p h ↔ ResolvePlace Ω k p h := by
  constructor
  · intro hres
    refine ResolvePlace.of_structural_ne_imm hk ?_ ?_ ?_ ?_ ?_ hres
    · simp [State.inDom]
    · intro h₀ v₀ v₁ hroot _ hlook
      rw [State.lookup_substLoan_of_root_id hroot] at hlook
      rcases h : Ω.lookup h₀ with _ | w
      · simp [h] at hlook
      · cases w <;> simp [h, Val.substLoan] at hlook
        rcases hlook with ⟨rfl, rfl⟩
        exact ⟨_, _, rfl, (Val.sizeof_substLoan ℓ_new ℓ_old _).symm⟩
    · intro h₀ v₀ τ₁ hroot _ hlook
      rw [State.lookup_substLoan_of_root_id hroot] at hlook
      rcases h : Ω.lookup h₀ with _ | w
      · simp [h] at hlook
      · cases w <;> simp [h, Val.substLoan] at hlook
        rcases hlook with ⟨rfl, rfl⟩
        exact ⟨_, rfl⟩
    · intro h₀ v₀ τ₀ hroot _ hlook
      rw [State.lookup_substLoan_of_root_id hroot] at hlook
      rcases h : Ω.lookup h₀ with _ | w
      · simp [h] at hlook
      · cases w <;> simp [h, Val.substLoan] at hlook
        rcases hlook with ⟨rfl, rfl⟩
        exact ⟨_, rfl⟩
    · intro h₀ ℓ v₀ hroot _ hlook
      rw [State.lookup_substLoan_of_root_id hroot] at hlook
      rcases h : Ω.lookup h₀ with _ | w
      · simp [h] at hlook
      · cases w <;> simp [h, Val.substLoan] at hlook
        rcases hlook with ⟨rfl, rfl⟩
        exact ⟨_, _, rfl⟩
  · intro hres
    refine ResolvePlace.of_structural_ne_imm hk ?_ ?_ ?_ ?_ ?_ hres
    · simp [State.inDom]
    · intro h₀ v₀ v₁ hroot _ hlook
      exact ⟨v₀.substLoan ℓ_new ℓ_old, v₁.substLoan ℓ_new ℓ_old,
        by rw [State.lookup_substLoan_of_root_id hroot, hlook]; rfl,
        Val.sizeof_substLoan ℓ_new ℓ_old v₀⟩
    · intro h₀ v₀ τ₁ hroot _ hlook
      exact ⟨v₀.substLoan ℓ_new ℓ_old,
        by rw [State.lookup_substLoan_of_root_id hroot, hlook]; rfl⟩
    · intro h₀ v₀ τ₀ hroot _ hlook
      exact ⟨v₀.substLoan ℓ_new ℓ_old,
        by rw [State.lookup_substLoan_of_root_id hroot, hlook]; rfl⟩
    · intro h₀ ℓ v₀ hroot _ hlook
      exact ⟨if ℓ == ℓ_old then ℓ_new else ℓ, v₀.substLoan ℓ_new ℓ_old,
        by rw [State.lookup_substLoan_of_root_id hroot, hlook]; rfl⟩

/-- When `¬ h_mod.IsPrefixOf h₀`, updating `h_mod` with a same-size value `v_new` preserves
    `.pair` (with first-component size), `.left`, `.right`, and `.borrowMut` at `h₀`. -/
theorem State.lookup_update_of_not_isPrefixOf {Ω Ω' : State} {h_mod h₀ : Hole} {v_old v_new : Val}
    (hlook_mod : Ω.lookup h_mod = some v_old)
    (hupd_mod : Ω.update h_mod v_new = some Ω')
    (hsize : v_new.sizeof = v_old.sizeof)
    (hnot : ¬ h_mod.IsPrefixOf h₀) :
    (∀ v₀ v₁, Ω'.lookup h₀ = some (.pair v₀ v₁) →
      ∃ v₀' v₁', Ω.lookup h₀ = some (.pair v₀' v₁') ∧ v₀'.sizeof = v₀.sizeof) ∧
    (∀ v₀ τ₁, Ω'.lookup h₀ = some (.left v₀ τ₁) →
      ∃ v₀', Ω.lookup h₀ = some (.left v₀' τ₁)) ∧
    (∀ v₀ τ₀, Ω'.lookup h₀ = some (.right v₀ τ₀) →
      ∃ v₀', Ω.lookup h₀ = some (.right v₀' τ₀)) ∧
    (∀ ℓ v₀, Ω'.lookup h₀ = some (.borrowMut ℓ v₀) →
      ∃ ℓ' v₀', Ω.lookup h₀ = some (.borrowMut ℓ' v₀')) := by
  by_cases hp : h₀.IsPrefixOf h_mod
  · obtain ⟨vh₀, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rcases Hole.ValHole.cases_head vh₀ with rfl | ⟨δ, vh, rfl⟩
    · exact False.elim (hnot (Hole.isPrefixOf_refl h₀))
    · rw [Hole.append_prepend] at hlook_mod hupd_mod
      obtain ⟨u_step, hlook_step⟩ := State.lookup_step_isSome_of_update_append hupd_mod
      obtain ⟨u_step', hval_upd, hupd_step⟩ := State.update_append_inv hlook_step vh hupd_mod
      have hval_look : u_step.lookup vh = some v_old := by
        rw [← State.lookup_append hlook_step vh]
        exact hlook_mod
      have hsize_step : u_step'.sizeof = u_step.sizeof :=
        Val.update_sizeof_eq hval_look hval_upd hsize
      cases δ <;> simp only [State.lookup] at hlook_step <;> simp only [State.update] at hupd_step
      · split at hlook_step <;> try contradiction
        rename_i a₀ a₁ hmatch; cases hlook_step; rw [hmatch] at hupd_step
        have hlook' := State.lookup_of_update hupd_step
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro v₀ v₁ h; rw [hlook'] at h; injection h with h; cases h
          exact ⟨u_step, a₁, hmatch, hsize_step.symm⟩
        · intro v₀ τ₁ h; rw [hlook'] at h; cases h
        · intro v₀ τ₀ h; rw [hlook'] at h; cases h
        · intro ℓ v₀ h; rw [hlook'] at h; cases h
      · split at hlook_step <;> try contradiction
        rename_i a₀ a₁ hmatch; cases hlook_step; rw [hmatch] at hupd_step
        have hlook' := State.lookup_of_update hupd_step
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro v₀ v₁ h; rw [hlook'] at h; injection h with h; cases h
          exact ⟨a₀, u_step, hmatch, rfl⟩
        · intro v₀ τ₁ h; rw [hlook'] at h; cases h
        · intro v₀ τ₀ h; rw [hlook'] at h; cases h
        · intro ℓ v₀ h; rw [hlook'] at h; cases h
      · split at hlook_step <;> try contradiction
        rename_i a₀ τ₁ hmatch; cases hlook_step; rw [hmatch] at hupd_step
        have hlook' := State.lookup_of_update hupd_step
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro v₀ v₁ h; rw [hlook'] at h; cases h
        · intro v₀ τ₁' h; rw [hlook'] at h; injection h with h; cases h
          exact ⟨u_step, hmatch⟩
        · intro v₀ τ₀ h; rw [hlook'] at h; cases h
        · intro ℓ v₀ h; rw [hlook'] at h; cases h
      · split at hlook_step <;> try contradiction
        rename_i a₀ τ₀ hmatch; cases hlook_step; rw [hmatch] at hupd_step
        have hlook' := State.lookup_of_update hupd_step
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro v₀ v₁ h; rw [hlook'] at h; cases h
        · intro v₀ τ₁ h; rw [hlook'] at h; cases h
        · intro v₀ τ₀' h; rw [hlook'] at h; injection h with h; cases h
          exact ⟨u_step, hmatch⟩
        · intro ℓ v₀ h; rw [hlook'] at h; cases h
      · split at hlook_step <;> try contradiction
        rename_i ℓ a₀ hmatch; cases hlook_step; rw [hmatch] at hupd_step
        have hlook' := State.lookup_of_update hupd_step
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro v₀ v₁ h; rw [hlook'] at h; cases h
        · intro v₀ τ₁ h; rw [hlook'] at h; cases h
        · intro v₀ τ₀ h; rw [hlook'] at h; cases h
        · intro ℓ' v₀ h; rw [hlook'] at h; injection h with h; cases h
          exact ⟨ℓ, u_step, hmatch⟩
      · split at hlook_step <;> try contradiction
        rename_i ℓ a₀ hmatch; cases hlook_step; rw [hmatch] at hupd_step
        have hlook' := State.lookup_of_update hupd_step
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro v₀ v₁ h; rw [hlook'] at h; cases h
        · intro v₀ τ₁ h; rw [hlook'] at h; cases h
        · intro v₀ τ₀ h; rw [hlook'] at h; cases h
        · intro ℓ' v₀ h; rw [hlook'] at h; cases h
  · have hdisj : h_mod.Disjoint h₀ := ⟨hnot, hp⟩
    have heq := State.lookup_of_update_disjoint hdisj hupd_mod
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v₀ v₁ h; rw [heq] at h; exact ⟨v₀, v₁, h, rfl⟩
    · intro v₀ τ₁ h; rw [heq] at h; exact ⟨v₀, h⟩
    · intro v₀ τ₀ h; rw [heq] at h; exact ⟨v₀, h⟩
    · intro ℓ v₀ h; rw [heq] at h; exact ⟨ℓ, v₀, h⟩

/-- Updating a hole `h_mod` with an atomic value `v_new` (or `.loanShr ℓ w`) of the same `sizeof`
    preserves `ResolvePlace` for `k ≠ .imm` in the backward direction (`Ω' → Ω`). -/
theorem ResolvePlace.of_update_atomic_or_loanShr_ne_imm {Ω Ω' : State} {k : Cap} {p : Place} {h h_mod : Hole}
    {v_old v_new : Val}
    (hk : k ≠ .imm)
    (hlook_mod : Ω.lookup h_mod = some v_old)
    (hupd_mod : Ω.update h_mod v_new = some Ω')
    (hsize : v_new.sizeof = v_old.sizeof)
    (hv_new : v_new.IsAtomic ∨ ∃ ℓ w, v_new = .loanShr ℓ w)
    (hres : ResolvePlace Ω' k p h) :
    ResolvePlace Ω k p h := by
  have hnot_pref : ∀ h₀ w₀, h₀.insideSharedValue = Bool.false →
      Ω'.lookup h₀ = some w₀ →
      (∀ ℓ u, w₀ ≠ .loanShr ℓ u) →
      ¬ w₀.IsAtomic →
      ¬ h_mod.IsPrefixOf h₀ := by
    intro h₀ w₀ hnotShr hlook₀ hnotLoan hnotAtom hp
    obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    have hlook_new := State.lookup_of_update hupd_mod
    rcases hv_new with hatom | ⟨ℓ, w, rfl⟩
    · rw [State.lookup_append hlook_new vh] at hlook₀
      obtain ⟨_, rfl⟩ := Val.lookup_eq_of_isAtomic hatom hlook₀
      exact hnotAtom hatom
    · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · rw [Hole.append_here, hlook_new] at hlook₀
        injection hlook₀ with hEq
        exact hnotLoan ℓ w hEq.symm
      · rw [Hole.append_prepend] at hlook₀ hnotShr
        cases δ with
        | loanShr =>
          rw [Hole.insideSharedValue_step_loanShr_append] at hnotShr
          contradiction
        | fst | snd | left | right | borrowMut =>
          rw [State.lookup_append_none (by simp [State.lookup, hlook_new]) vh'] at hlook₀
          contradiction
  refine ResolvePlace.of_structural_ne_imm hk ?_ ?_ ?_ ?_ ?_ hres
  · intro hdom
    simp only [State.inDom, Option.isSome_iff_ne_none, ne_eq] at hdom ⊢
    rwa [← State.update_eq_none_iff hlook_mod hupd_mod (.var p.rootVar)]
  · intro h₀ v₀ v₁ _ hnotShr hlook₀
    have hnp : ¬ h_mod.IsPrefixOf h₀ := hnot_pref h₀ (.pair v₀ v₁) hnotShr hlook₀
      (fun _ _ h => by cases h) (fun h => by have := h .fst; simp [Val.lookup] at this)
    exact (State.lookup_update_of_not_isPrefixOf hlook_mod hupd_mod hsize hnp).1 v₀ v₁ hlook₀
  · intro h₀ v₀ τ₁ _ hnotShr hlook₀
    have hnp : ¬ h_mod.IsPrefixOf h₀ := hnot_pref h₀ (.left v₀ τ₁) hnotShr hlook₀
      (fun _ _ h => by cases h) (fun h => by have := h .left; simp [Val.lookup] at this)
    exact (State.lookup_update_of_not_isPrefixOf hlook_mod hupd_mod hsize hnp).2.1 v₀ τ₁ hlook₀
  · intro h₀ v₀ τ₀ _ hnotShr hlook₀
    have hnp : ¬ h_mod.IsPrefixOf h₀ := hnot_pref h₀ (.right v₀ τ₀) hnotShr hlook₀
      (fun _ _ h => by cases h) (fun h => by have := h .right; simp [Val.lookup] at this)
    exact (State.lookup_update_of_not_isPrefixOf hlook_mod hupd_mod hsize hnp).2.2.1 v₀ τ₀ hlook₀
  · intro h₀ ℓ v₀ _ hnotShr hlook₀
    have hnp : ¬ h_mod.IsPrefixOf h₀ := hnot_pref h₀ (.borrowMut ℓ v₀) hnotShr hlook₀
      (fun _ _ h => by cases h) (fun h => by have := h .borrowMut; simp [Val.lookup] at this)
    exact (State.lookup_update_of_not_isPrefixOf hlook_mod hupd_mod hsize hnp).2.2.2 ℓ v₀ hlook₀

/-- Two distinct holes that both contain atomic values in `Ω` are disjoint. -/
theorem Hole.disjoint_of_lookup_isAtomic_ne {Ω : State} {h₁ h₂ : Hole} {v₁ v₂ : Val}
    (hlook₁ : Ω.lookup h₁ = some v₁) (hatom₁ : v₁.IsAtomic)
    (hlook₂ : Ω.lookup h₂ = some v₂) (hatom₂ : v₂.IsAtomic)
    (hne : h₁ ≠ h₂) :
    h₁.Disjoint h₂ := by
  refine ⟨fun hp₁ => ?_, fun hp₂ => ?_⟩
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp₁
    rw [State.lookup_append hlook₁ vh] at hlook₂
    obtain ⟨rfl, _⟩ := Val.lookup_eq_of_isAtomic hatom₁ hlook₂
    exact hne rfl
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp₂
    rw [State.lookup_append hlook₂ vh] at hlook₁
    obtain ⟨rfl, _⟩ := Val.lookup_eq_of_isAtomic hatom₂ hlook₁
    exact hne rfl

theorem ResolvePlace.of_updateAll_borrowShr_ne_imm_aux {Ω Ω' : State} {k : Cap} {p : Place} {h : Hole}
    {hs_bor : List Hole} {ℓ₁ : Loan}
    (hk : k ≠ .imm)
    (hbors : ∀ h' ∈ hs_bor, ∃ ℓ', Ω.lookup h' = some (.borrowShr ℓ'))
    (hupds : Ω.updateAll hs_bor (.borrowShr ℓ₁) = some Ω')
    (hres : ResolvePlace Ω' k p h) :
    ResolvePlace Ω k p h := by
  induction hs_bor generalizing Ω with
  | nil =>
    simp [State.updateAll] at hupds
    subst hupds
    exact hres
  | cons h_b hs ih =>
    simp only [State.updateAll] at hupds
    cases hupd₁ : Ω.update h_b (.borrowShr ℓ₁) with
    | none => simp [hupd₁] at hupds
    | some Ω₁ =>
      simp only [hupd₁] at hupds
      obtain ⟨ℓ_b, hlook_b⟩ := hbors h_b (.head hs)
      have hbors₁ : ∀ h' ∈ hs, ∃ ℓ', Ω₁.lookup h' = some (.borrowShr ℓ') := by
        intro h' hh'
        by_cases heq : h_b = h'
        · subst heq
          exact ⟨ℓ₁, State.lookup_of_update hupd₁⟩
        · obtain ⟨ℓ', hlook'⟩ := hbors h' (.tail h_b hh')
          have hdisj := Hole.disjoint_of_lookup_isAtomic_ne
            hlook_b (Val.isAtomic_borrowShr ℓ_b) hlook' (Val.isAtomic_borrowShr ℓ') heq
          rw [State.lookup_of_update_disjoint hdisj hupd₁]
          exact ⟨ℓ', hlook'⟩
      have hres₁ := ih hbors₁ hupds
      exact ResolvePlace.of_update_atomic_or_loanShr_ne_imm hk hlook_b hupd₁ rfl
        (Or.inl (Val.isAtomic_borrowShr ℓ₁)) hres₁

theorem ResolvePlace.of_updateAll_borrowShr_ne_imm {Ω Ω' : State} {k : Cap} {p : Place} {h : Hole}
    {hs_bor : List Hole} {ℓ₀ ℓ₁ : Loan}
    (hk : k ≠ .imm)
    (hbors : Ω.lookupAll hs_bor (.borrowShr ℓ₀))
    (hupds : Ω.updateAll hs_bor (.borrowShr ℓ₁) = some Ω')
    (hres : ResolvePlace Ω' k p h) :
    ResolvePlace Ω k p h :=
  ResolvePlace.of_updateAll_borrowShr_ne_imm_aux hk (fun h' hh' => ⟨ℓ₀, hbors h' hh'⟩) hupds hres

/-- Updating `.borrowMut ℓ₀ v_inner` to `.borrowMut ℓ₁ v_inner` at `h_mod` preserves `ResolvePlace`
    for `k ≠ .imm` in the backward direction (`Ω' → Ω`). -/
theorem ResolvePlace.of_update_reborrowMutBorrow_ne_imm {Ω Ω' : State} {k : Cap} {p : Place}
    {h h_mod : Hole} {ℓ₀ ℓ₁ : Loan} {v_inner : Val}
    (hk : k ≠ .imm)
    (hlook_mod : Ω.lookup h_mod = some (.borrowMut ℓ₀ v_inner))
    (hupd_mod : Ω.update h_mod (.borrowMut ℓ₁ v_inner) = some Ω')
    (hres : ResolvePlace Ω' k p h) :
    ResolvePlace Ω k p h := by
  have hlook_new := State.lookup_of_update hupd_mod
  have hpref_eq : ∀ {vh : ValHole} {w₀ : Val},
      Ω'.lookup (h_mod.append vh) = some w₀ →
      (vh = .here ∧ w₀ = .borrowMut ℓ₁ v_inner) ∨
      (Ω.lookup (h_mod.append vh) = some w₀) := by
    intro vh w₀ hlook₀
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · rw [Hole.append_here, hlook_new] at hlook₀
      injection hlook₀ with hEq
      exact Or.inl ⟨rfl, hEq.symm⟩
    · rw [Hole.append_prepend] at hlook₀ ⊢
      cases δ with
      | borrowMut =>
        have hstep_new : Ω'.lookup (h_mod.step .borrowMut) = some v_inner := by
          simp [State.lookup, hlook_new]
        have hstep_old : Ω.lookup (h_mod.step .borrowMut) = some v_inner := by
          simp [State.lookup, hlook_mod]
        rw [State.lookup_append hstep_new vh'] at hlook₀
        rw [State.lookup_append hstep_old vh']
        exact Or.inr hlook₀
      | fst | snd | left | right | loanShr =>
        rw [State.lookup_append_none (by simp [State.lookup, hlook_new]) vh'] at hlook₀
        contradiction
  refine ResolvePlace.of_structural_ne_imm hk ?_ ?_ ?_ ?_ ?_ hres
  · intro hdom
    simp only [State.inDom, Option.isSome_iff_ne_none, ne_eq] at hdom ⊢
    rwa [← State.update_eq_none_iff hlook_mod hupd_mod (.var p.rootVar)]
  · intro h₀ v₀ v₁ _ _ hlook₀
    by_cases hp : h_mod.IsPrefixOf h₀
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      rcases hpref_eq hlook₀ with ⟨_, hEq⟩ | hlook_old
      · cases hEq
      · exact ⟨v₀, v₁, hlook_old, rfl⟩
    · exact (State.lookup_update_of_not_isPrefixOf hlook_mod hupd_mod rfl hp).1 v₀ v₁ hlook₀
  · intro h₀ v₀ τ₁ _ _ hlook₀
    by_cases hp : h_mod.IsPrefixOf h₀
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      rcases hpref_eq hlook₀ with ⟨_, hEq⟩ | hlook_old
      · cases hEq
      · exact ⟨v₀, hlook_old⟩
    · exact (State.lookup_update_of_not_isPrefixOf hlook_mod hupd_mod rfl hp).2.1 v₀ τ₁ hlook₀
  · intro h₀ v₀ τ₀ _ _ hlook₀
    by_cases hp : h_mod.IsPrefixOf h₀
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      rcases hpref_eq hlook₀ with ⟨_, hEq⟩ | hlook_old
      · cases hEq
      · exact ⟨v₀, hlook_old⟩
    · exact (State.lookup_update_of_not_isPrefixOf hlook_mod hupd_mod rfl hp).2.2.1 v₀ τ₀ hlook₀
  · intro h₀ ℓ v₀ _ _ hlook₀
    by_cases hp : h_mod.IsPrefixOf h₀
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      rcases hpref_eq hlook₀ with ⟨rfl, hEq⟩ | hlook_old
      · injection hEq with _ hv_eq
        subst hv_eq
        exact ⟨ℓ₀, v₀, hlook_mod⟩
      · exact ⟨ℓ, v₀, hlook_old⟩
    · exact (State.lookup_update_of_not_isPrefixOf hlook_mod hupd_mod rfl hp).2.2.2 ℓ v₀ hlook₀

/-- Any hole containing `.loanShr ℓ₀ v` with `v.isPlainVal = true` is disjoint from any hole
    containing `.borrowShr ℓ'`. -/
theorem Hole.disjoint_of_loanShr_isPlainVal_borrowShr {Ω : State} {h_loan h_bor : Hole}
    {ℓ₀ ℓ' : Loan} {v : Val}
    (hloan : Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hplain : v.isPlainVal = Bool.true)
    (hbor : Ω.lookup h_bor = some (.borrowShr ℓ')) :
    h_loan.Disjoint h_bor := by
  refine ⟨fun hp₁ => ?_, fun hp₂ => ?_⟩
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp₁
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · rw [Hole.append_here, hloan] at hbor
      cases hbor
    · rw [Hole.append_prepend] at hbor
      cases δ with
      | loanShr =>
        have hstep : Ω.lookup (h_loan.step .loanShr) = some v := by simp [State.lookup, hloan]
        rw [State.lookup_append hstep vh'] at hbor
        have hp := Val.isPlainVal_of_lookup hplain hbor
        simp [Val.isPlainVal] at hp
      | fst | snd | left | right | borrowMut =>
        rw [State.lookup_append_none (by simp [State.lookup, hloan]) vh'] at hbor
        contradiction
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp₂
    rw [State.lookup_append hbor vh] at hloan
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ') hloan
    cases hEq

/-- **Exact Hole Preservation for `ResolvePlace` (`k ≠ .imm`) Across `StateRel`**:
    If `Ω_l ≤ Ω_r` and `Ω_r ⊢ p ⇒^k h` with `k ≠ .imm` (i.e. `.mut` or `.mov`),
    then `Ω_l ⊢ p ⇒^k h` at the **exact same hole** `h`. -/
theorem ResolvePlace.of_stateRel_ne_imm {Ω_l Ω_r : State} {k : Cap} {p : Place} {h : Hole}
    (hrel : StateRel Ω_l Ω_r) (hk : k ≠ .imm) (hres : ResolvePlace Ω_r k p h) :
    ResolvePlace Ω_l k p h := by
  induction hrel with
  | refl _ => exact hres
  | trans _ _ ih₁ ih₂ => exact ih₁ (ih₂ hres)
  | toSymbolic hlook _ _ hupd hsize =>
    exact ResolvePlace.of_update_atomic_or_loanShr_ne_imm hk hlook hupd hsize.symm
      (Or.inl (Val.isAtomic_sym _ _)) hres
  | moveValue hlook _ _ _ hupd _ hsize =>
    have hres₁ := (ResolvePlace.of_set_ne_rootVar (fun h => Ident.noConfusion h) _ hk).mp hres
    exact ResolvePlace.of_update_atomic_or_loanShr_ne_imm hk hlook hupd hsize.symm
      (Or.inl Val.isAtomic_bot) hres₁
  | toAbs _ _ _ _ =>
    exact ResolvePlace.of_var_eq hk hres (by simp)
  | mergeAbs _ _ _ _ =>
    exact ResolvePlace.of_var_eq hk hres rfl
  | clearAbs _ _ =>
    exact ResolvePlace.of_var_eq hk hres rfl
  | freshMutLoan hlook _ hupd _ hsize =>
    have hres₁ := (ResolvePlace.of_set_ne_rootVar (fun h => Ident.noConfusion h) _ hk).mp hres
    exact ResolvePlace.of_update_atomic_or_loanShr_ne_imm hk hlook hupd hsize.symm
      (Or.inl (Val.isAtomic_loanMut _)) hres₁
  | freshSharedLoan hlook _ hupd =>
    exact ResolvePlace.of_update_atomic_or_loanShr_ne_imm hk hlook hupd rfl
      (Or.inr ⟨_, _, rfl⟩) hres
  | reborrowMutBorrow hlook _ hupd _ _ =>
    have hres₁ := (ResolvePlace.of_set_ne_rootVar (fun h => Ident.noConfusion h) _ hk).mp hres
    exact ResolvePlace.of_update_reborrowMutBorrow_ne_imm hk hlook hupd hres₁
  | freshSharedBorrow _ _ =>
    exact (ResolvePlace.of_set_ne_rootVar (fun h => Ident.noConfusion h) _ hk).mp hres
  | @reborrowSharedLoan Ω_l Ω₁ h_loan ℓ₀ ℓ₁ v σ τ absId regions hlook _ _ _ _ hupd hsize =>
    have hres₁ : ResolvePlace (Ω₁.substLoan ℓ₁ ℓ₀) k p h :=
      ResolvePlace.of_var_eq hk hres rfl
    have hres₂ : ResolvePlace Ω₁ k p h :=
      (ResolvePlace.of_substLoan_ne_imm ℓ₁ ℓ₀ hk).mp hres₁
    exact ResolvePlace.of_update_atomic_or_loanShr_ne_imm hk hlook hupd hsize.symm
      (Or.inr ⟨_, _, rfl⟩) hres₂
  | @reborrowSharedLoanVec Ω_l Ω₁ Ω₂ h_loan hs_bor ℓ₀ ℓ₁ v σ τ absId regions hlook hplain hbors _ _ _ hupdLoan hupdBors hsize =>
    have hres₂ : ResolvePlace Ω₂ k p h := ResolvePlace.of_var_eq hk hres rfl
    have hbors₁ : Ω₁.lookupAll hs_bor (.borrowShr ℓ₀) := by
      intro h' hh'
      have hbor := hbors h' hh'
      have hdisj := Hole.disjoint_of_loanShr_isPlainVal_borrowShr hlook hplain hbor
      rw [State.lookup_of_update_disjoint hdisj hupdLoan, hbor]
    have hres₁ := ResolvePlace.of_updateAll_borrowShr_ne_imm hk hbors₁ hupdBors hres₂
    exact ResolvePlace.of_update_atomic_or_loanShr_ne_imm hk hlook hupdLoan hsize.symm
      (Or.inr ⟨_, _, rfl⟩) hres₁
  | @absEndSharedLoan Ω_l Ω_r h₀ ℓ v hinAbs _ _ hupd =>
    have hvar : Ω_l (.var p.rootVar) = Ω_r (.var p.rootVar) := by
      have hne : h₀.root ≠ .id (.var p.rootVar) := by
        intro hr
        rw [Hole.insideAbs_eq_false_of_root_id hr] at hinAbs
        contradiction
      exact (State.update_apply_ne_root hupd hne).symm
    exact ResolvePlace.of_var_eq hk hres hvar
  | absEndDupSharedBorrow _ _ =>
    exact ResolvePlace.of_var_eq hk hres rfl
  | @reborrowSharedBorrow Ω_l Ω₁ _ h_bor ℓ₀ ℓ₁ _ _ _ _ _ _ _ hbor _ _ _ hupd _ =>
    have hres₁ : ResolvePlace Ω₁ k p h := ResolvePlace.of_var_eq hk hres rfl
    exact ResolvePlace.of_update_atomic_or_loanShr_ne_imm hk hbor hupd rfl
      (Or.inl (Val.isAtomic_borrowShr _)) hres₁
  | @reborrowSharedBorrowVec Ω_l Ω₁ _ hs_bor ℓ₀ ℓ₁ _ _ _ _ _ _ _ hbors _ _ _ hupd _ =>
    have hres₁ : ResolvePlace Ω₁ k p h := ResolvePlace.of_var_eq hk hres rfl
    exact ResolvePlace.of_updateAll_borrowShr_ne_imm hk hbors hupd hres₁
  | absClearValue _ _ _ =>
    exact ResolvePlace.of_var_eq hk hres rfl
  | absDeconstructPair _ _ =>
    exact ResolvePlace.of_var_eq hk hres rfl
  | absDeconstructSum _ _ _ =>
    exact ResolvePlace.of_var_eq hk hres rfl
  | anonValue _ _ =>
    exact (ResolvePlace.of_set_ne_rootVar (fun h => Ident.noConfusion h) _ hk).mp hres
  | absPerm _ _ =>
    exact ResolvePlace.of_var_eq hk hres rfl

/-! ## Section 2: Hole Value Refinement, `DropVars.preserves_rel`, `AssignSwapVar.preserves_rel`, `AssignWrite.preserves_rel`, and `PopReturn.preserves_rel` -/

/-- Value refinement at a non-shared, non-abstraction hole across `StateRel`:
    preserves `sizeof` and reflects `hasOuterLoan = false`, `canTakeMutBor = true`,
    `canTakeImmBor = true`, and literal equality (`v_r = .lit l → v_l = .lit l`) from `v_r` to `v_l`. -/
def Val.RefinesAtHole (v_l v_r : Val) : Prop :=
  v_l.sizeof = v_r.sizeof ∧
  (v_r.hasOuterLoan = Bool.false → v_l.hasOuterLoan = Bool.false) ∧
  (v_r.canTakeMutBor = Bool.true → v_l.canTakeMutBor = Bool.true) ∧
  (v_r.canTakeImmBor = Bool.true → v_l.canTakeImmBor = Bool.true) ∧
  (∀ l : Lit, v_r = .lit l → v_l = .lit l)

theorem Val.RefinesAtHole.refl (v : Val) : Val.RefinesAtHole v v :=
  ⟨rfl, id, id, id, fun _ => id⟩

theorem Val.RefinesAtHole.trans {v₁ v₂ v₃ : Val}
    (h₁ : Val.RefinesAtHole v₁ v₂) (h₂ : Val.RefinesAtHole v₂ v₃) :
    Val.RefinesAtHole v₁ v₃ :=
  ⟨h₁.1.trans h₂.1, fun h => h₁.2.1 (h₂.2.1 h), fun h => h₁.2.2.1 (h₂.2.2.1 h),
    fun h => h₁.2.2.2.1 (h₂.2.2.2.1 h), fun l h => h₁.2.2.2.2 l (h₂.2.2.2.2 l h)⟩

theorem Val.hasOuterLoan_false_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true) :
    v.hasOuterLoan = Bool.false := by
  induction v with
  | lit _ | sym _ _ => rfl
  | left v _ ih | right v _ ih => exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at h
    simp [Val.hasOuterLoan, ih₀ h.1, ih₁ h.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    simp [Val.isPlainVal] at h

theorem Val.canTakeMutBor_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true) :
    v.canTakeMutBor = Bool.true := by
  induction v with
  | lit _ | sym _ _ => rfl
  | left v _ ih | right v _ ih => exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at h
    simp [Val.canTakeMutBor, ih₀ h.1, ih₁ h.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    simp [Val.isPlainVal] at h

theorem Val.canTakeImmBor_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true) :
    v.canTakeImmBor = Bool.true := by
  induction v with
  | lit _ | sym _ _ => rfl
  | left v _ ih | right v _ ih => exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at h
    simp [Val.canTakeImmBor, ih₀ h.1, ih₁ h.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    simp [Val.isPlainVal] at h

@[simp]
theorem Val.hasOuterLoan_substLoan (ℓ_new ℓ_old : Loan) (v : Val) :
    (v.substLoan ℓ_new ℓ_old).hasOuterLoan = v.hasOuterLoan := by
  induction v <;> simp_all [Val.substLoan, Val.hasOuterLoan]

@[simp]
theorem Val.canTakeMutBor_substLoan (ℓ_new ℓ_old : Loan) (v : Val) :
    (v.substLoan ℓ_new ℓ_old).canTakeMutBor = v.canTakeMutBor := by
  induction v <;> simp_all [Val.substLoan, Val.canTakeMutBor]

@[simp]
theorem Val.canTakeImmBor_substLoan (ℓ_new ℓ_old : Loan) (v : Val) :
    (v.substLoan ℓ_new ℓ_old).canTakeImmBor = v.canTakeImmBor := by
  induction v <;> simp_all [Val.substLoan, Val.canTakeImmBor]

theorem Val.RefinesAtHole.substLoan (ℓ_new ℓ_old : Loan) (v : Val) :
    Val.RefinesAtHole v (v.substLoan ℓ_new ℓ_old) := by
  refine ⟨(Val.sizeof_substLoan ℓ_new ℓ_old v).symm, by simp, by simp, by simp, ?_⟩
  intro l hl
  cases v <;> simp [Val.substLoan] at hl ⊢
  exact hl

theorem Val.RefinesAtHole.pair_left {v₀_l v₀_r : Val} (h : Val.RefinesAtHole v₀_l v₀_r) (v₁ : Val) :
    Val.RefinesAtHole (.pair v₀_l v₁) (.pair v₀_r v₁) := by
  rcases h with ⟨hsz, hout, hmut, himm, _⟩
  refine ⟨by simp [Val.sizeof, hsz], ?_, ?_, ?_, by nofun⟩
  · simp only [Val.hasOuterLoan, Bool.or_eq_false_iff]
    exact fun ⟨h₀, h₁⟩ => ⟨hout h₀, h₁⟩
  · simp only [Val.canTakeMutBor, Bool.and_eq_true]
    exact fun ⟨h₀, h₁⟩ => ⟨hmut h₀, h₁⟩
  · simp only [Val.canTakeImmBor, Bool.and_eq_true]
    exact fun ⟨h₀, h₁⟩ => ⟨himm h₀, h₁⟩

theorem Val.RefinesAtHole.pair_right (v₀ : Val) {v₁_l v₁_r : Val} (h : Val.RefinesAtHole v₁_l v₁_r) :
    Val.RefinesAtHole (.pair v₀ v₁_l) (.pair v₀ v₁_r) := by
  rcases h with ⟨hsz, hout, hmut, himm, _⟩
  refine ⟨by simp [Val.sizeof, hsz], ?_, ?_, ?_, by nofun⟩
  · simp only [Val.hasOuterLoan, Bool.or_eq_false_iff]
    exact fun ⟨h₀, h₁⟩ => ⟨h₀, hout h₁⟩
  · simp only [Val.canTakeMutBor, Bool.and_eq_true]
    exact fun ⟨h₀, h₁⟩ => ⟨h₀, hmut h₁⟩
  · simp only [Val.canTakeImmBor, Bool.and_eq_true]
    exact fun ⟨h₀, h₁⟩ => ⟨h₀, himm h₁⟩

theorem Val.RefinesAtHole.left_congr {v_l v_r : Val} (h : Val.RefinesAtHole v_l v_r) (τ₁ : Ty) :
    Val.RefinesAtHole (.left v_l τ₁) (.left v_r τ₁) := by
  rcases h with ⟨hsz, hout, hmut, himm, _⟩
  exact ⟨by simp [Val.sizeof, hsz], hout, hmut, himm, by nofun⟩

theorem Val.RefinesAtHole.right_congr {v_l v_r : Val} (h : Val.RefinesAtHole v_l v_r) (τ₀ : Ty) :
    Val.RefinesAtHole (.right v_l τ₀) (.right v_r τ₀) := by
  rcases h with ⟨hsz, hout, hmut, himm, _⟩
  exact ⟨by simp [Val.sizeof, hsz], hout, hmut, himm, by nofun⟩

theorem Val.RefinesAtHole.borrowMut_congr (ℓ : Loan) {v_l v_r : Val} (h : Val.RefinesAtHole v_l v_r) :
    Val.RefinesAtHole (.borrowMut ℓ v_l) (.borrowMut ℓ v_r) := by
  rcases h with ⟨_, _, hmut, himm, _⟩
  exact ⟨rfl, fun _ => rfl, hmut, himm, by nofun⟩

theorem Val.RefinesAtHole.loanShr_congr (ℓ : Loan) {v_l v_r : Val} (h : Val.RefinesAtHole v_l v_r) :
    Val.RefinesAtHole (.loanShr ℓ v_l) (.loanShr ℓ v_r) := by
  rcases h with ⟨hsz, _, _, himm, _⟩
  exact ⟨hsz, (fun h => by cases h), (fun h => by cases h), himm, by nofun⟩

theorem Val.RefinesAtHole.of_update {v_l v_r u_l u_r : Val} {vh : ValHole}
    (hlook : v_l.lookup vh = some u_l)
    (hupd : v_l.update vh u_r = some v_r)
    (href : Val.RefinesAtHole u_l u_r) :
    Val.RefinesAtHole v_l v_r := by
  induction vh generalizing u_l u_r v_r with
  | here =>
    simp [Val.lookup, Val.update] at hlook hupd
    subst hlook hupd
    exact href
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> simp only [Val.update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (href.pair_left v₁)
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (href.pair_right v₀)
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (href.left_congr τ₁)
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (href.right_congr τ₀)
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (href.borrowMut_congr ℓ)
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (href.loanShr_congr ℓ)

theorem State.lookup_refinesAtHole_of_update {Ω_l Ω₁ : State} {h₀ h : Hole} {u_l u_r v_r : Val}
    (hnotShr : h.insideSharedValue = Bool.false)
    (hlook₀ : Ω_l.lookup h₀ = some u_l)
    (hupd₀ : Ω_l.update h₀ u_r = some Ω₁)
    (href₀ : Val.RefinesAtHole u_l u_r)
    (hkind : u_r.IsAtomic ∨ ∃ ℓ w, u_r = .loanShr ℓ w)
    (hlook_r : Ω₁.lookup h = some v_r) :
    ∃ v_l, Ω_l.lookup h = some v_l ∧ Val.RefinesAtHole v_l v_r := by
  by_cases hp : h₀.IsPrefixOf h
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    have hlook₀_r : Ω₁.lookup h₀ = some u_r := State.lookup_of_update hupd₀
    rw [State.lookup_append hlook₀_r vh] at hlook_r
    rcases hkind with hatom | ⟨ℓ, w, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Val.lookup_eq_of_isAtomic hatom hlook_r
      exact ⟨u_l, hlook₀, href₀⟩
    · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · simp [Val.lookup] at hlook_r
        subst hlook_r
        exact ⟨u_l, hlook₀, href₀⟩
      · rw [Val.lookup_prepend] at hlook_r
        cases δ₀ <;> simp [Val.lookup] at hlook_r
        rw [Hole.append_prepend, Hole.insideSharedValue_step_loanShr_append] at hnotShr
        contradiction
  · by_cases hp' : h.IsPrefixOf h₀
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp'
      cases hlook_l : Ω_l.lookup h with
      | none =>
        rw [State.lookup_append_none hlook_l vh] at hlook₀
        contradiction
      | some v_l =>
        have hsub : v_l.lookup vh = some u_l := by
          rw [← State.lookup_append hlook_l vh, hlook₀]
        obtain ⟨v_r', hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_l vh hupd₀
        have hlook_r' : Ω₁.lookup h = some v_r' := State.lookup_of_update hΩ_upd
        rw [hlook_r] at hlook_r'
        injection hlook_r' with hEq
        subst hEq
        exact ⟨v_l, rfl, Val.RefinesAtHole.of_update hsub hv_upd href₀⟩
    · have hdisj : h₀.Disjoint h := ⟨hp, hp'⟩
      rw [State.lookup_of_update_disjoint hdisj hupd₀] at hlook_r
      exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩

theorem State.lookup_refinesAtHole_of_updateAll_borrowShr_aux {Ω_l Ω₁ : State} {hs : List Hole}
    {ℓ₁ : Loan} {h : Hole} {v_r : Val}
    (hnotShr : h.insideSharedValue = Bool.false)
    (hbors : ∀ h' ∈ hs, ∃ ℓ', Ω_l.lookup h' = some (.borrowShr ℓ'))
    (hupds : Ω_l.updateAll hs (.borrowShr ℓ₁) = some Ω₁)
    (hlook_r : Ω₁.lookup h = some v_r) :
    ∃ v_l, Ω_l.lookup h = some v_l ∧ Val.RefinesAtHole v_l v_r := by
  induction hs generalizing Ω_l v_r with
  | nil =>
    simp [State.updateAll] at hupds
    subst hupds
    exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩
  | cons h₀ hs ih =>
    simp only [State.updateAll] at hupds
    cases hupd₁ : Ω_l.update h₀ (.borrowShr ℓ₁) with
    | none => simp [hupd₁] at hupds
    | some Ω_mid =>
      simp only [hupd₁] at hupds
      obtain ⟨ℓ₀, hlook₀⟩ := hbors h₀ (.head hs)
      have hbors_mid : ∀ h' ∈ hs, ∃ ℓ', Ω_mid.lookup h' = some (.borrowShr ℓ') := by
        intro h' hh'
        by_cases heq : h₀ = h'
        · subst heq
          exact ⟨ℓ₁, State.lookup_of_update hupd₁⟩
        · obtain ⟨ℓ', hlook'⟩ := hbors h' (.tail h₀ hh')
          have hdisj := Hole.disjoint_of_lookup_isAtomic_ne
            hlook₀ (Val.isAtomic_borrowShr ℓ₀) hlook' (Val.isAtomic_borrowShr ℓ') heq
          rw [State.lookup_of_update_disjoint hdisj hupd₁]
          exact ⟨ℓ', hlook'⟩
      obtain ⟨v_mid, hlook_mid, href_mid⟩ := ih hbors_mid hupds hlook_r
      obtain ⟨v_l, hlook_l, href_l⟩ := State.lookup_refinesAtHole_of_update hnotShr hlook₀ hupd₁
        ⟨rfl, id, id, id, by nofun⟩ (Or.inl (Val.isAtomic_borrowShr ℓ₁)) hlook_mid
      exact ⟨v_l, hlook_l, href_l.trans href_mid⟩

theorem State.lookup_refinesAtHole_of_updateAll_borrowShr {Ω_l Ω₁ : State} {hs : List Hole}
    {ℓ₀ ℓ₁ : Loan} {h : Hole} {v_r : Val}
    (hnotShr : h.insideSharedValue = Bool.false)
    (hbors : Ω_l.lookupAll hs (.borrowShr ℓ₀))
    (hupds : Ω_l.updateAll hs (.borrowShr ℓ₁) = some Ω₁)
    (hlook_r : Ω₁.lookup h = some v_r) :
    ∃ v_l, Ω_l.lookup h = some v_l ∧ Val.RefinesAtHole v_l v_r :=
  State.lookup_refinesAtHole_of_updateAll_borrowShr_aux hnotShr
    (fun h' hh' => ⟨ℓ₀, hbors h' hh'⟩) hupds hlook_r

theorem State.lookup_refinesAtHole_of_update_reborrowMutBorrow {Ω_l Ω₁ : State} {h₀ h : Hole}
    {ℓ₀ ℓ₁ : Loan} {v v_r : Val}
    (hlook₀ : Ω_l.lookup h₀ = some (.borrowMut ℓ₀ v))
    (hupd₀ : Ω_l.update h₀ (.borrowMut ℓ₁ v) = some Ω₁)
    (hlook_r : Ω₁.lookup h = some v_r) :
    ∃ v_l, Ω_l.lookup h = some v_l ∧ Val.RefinesAtHole v_l v_r := by
  have href₀ : Val.RefinesAtHole (.borrowMut ℓ₀ v) (.borrowMut ℓ₁ v) := ⟨rfl, id, id, id, by nofun⟩
  by_cases hp : h₀.IsPrefixOf h
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    have hlook₀_r : Ω₁.lookup h₀ = some (.borrowMut ℓ₁ v) := State.lookup_of_update hupd₀
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · rw [Hole.append_here, hlook₀_r] at hlook_r
      injection hlook_r with hEq
      subst hEq
      exact ⟨.borrowMut ℓ₀ v, hlook₀, href₀⟩
    · rw [State.lookup_append hlook₀_r, Val.lookup_prepend] at hlook_r
      cases δ₀ <;> simp [Val.lookup] at hlook_r
      refine ⟨v_r, ?_, Val.RefinesAtHole.refl v_r⟩
      rw [State.lookup_append hlook₀, Val.lookup_prepend]
      simpa [Val.lookup] using hlook_r
  · by_cases hp' : h.IsPrefixOf h₀
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp'
      cases hlook_l : Ω_l.lookup h with
      | none =>
        rw [State.lookup_append_none hlook_l vh] at hlook₀
        contradiction
      | some v_l =>
        have hsub : v_l.lookup vh = some (.borrowMut ℓ₀ v) := by
          rw [← State.lookup_append hlook_l vh, hlook₀]
        obtain ⟨v_r', hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_l vh hupd₀
        have hlook_r' : Ω₁.lookup h = some v_r' := State.lookup_of_update hΩ_upd
        rw [hlook_r] at hlook_r'
        injection hlook_r' with hEq
        subst hEq
        exact ⟨v_l, rfl, Val.RefinesAtHole.of_update hsub hv_upd href₀⟩
    · have hdisj : h₀.Disjoint h := ⟨hp, hp'⟩
      rw [State.lookup_of_update_disjoint hdisj hupd₀] at hlook_r
      exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩

/-- For any hole `h` rooted at a named variable (`h.root = .id (.var x)`) and not inside a shared
    value (`h.insideSharedValue = Bool.false`), any lookup `Ω_r.lookup h = some v_r` across
    `StateRel Ω_l Ω_r` lifts to a lookup `Ω_l.lookup h = some v_l` with `Val.RefinesAtHole v_l v_r`. -/
theorem StateRel.lookup_refinesAtHole {Ω_l Ω_r : State} (hrel : StateRel Ω_l Ω_r)
    {h : Hole} {x : Var} (hroot : h.root = .id (.var x))
    (hnotShr : h.insideSharedValue = Bool.false)
    {v_r : Val} (hlook_r : Ω_r.lookup h = some v_r) :
    ∃ v_l, Ω_l.lookup h = some v_l ∧ Val.RefinesAtHole v_l v_r := by
  have hne_unnamed : ∀ u : Unnamed, h.root ≠ .id (.unnamed u) := by
    intro u hr; rw [hroot] at hr; exact Ident.noConfusion (HoleRoot.id.inj hr)
  induction hrel generalizing v_r with
  | refl _ =>
    exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨v_mid, hlook_mid, href₂⟩ := ih₂ hlook_r
    obtain ⟨v_l, hlook_l, href₁⟩ := ih₁ hlook_mid
    exact ⟨v_l, hlook_l, href₁.trans href₂⟩
  | toSymbolic hlook₀ hplain _ hupd₀ hsize =>
    exact State.lookup_refinesAtHole_of_update hnotShr hlook₀ hupd₀
      ⟨hsize, fun _ => Val.hasOuterLoan_false_of_isPlainVal hplain,
        fun _ => Val.canTakeMutBor_of_isPlainVal hplain,
        fun _ => Val.canTakeImmBor_of_isPlainVal hplain, by nofun⟩
      (Or.inl (Val.isAtomic_sym _ _)) hlook_r
  | moveValue hlook₀ hnoOuter _ _ hupd₀ _ hsize =>
    rw [State.lookup_set_ne_root _ _ (hne_unnamed _)] at hlook_r
    exact State.lookup_refinesAtHole_of_update hnotShr hlook₀ hupd₀
      ⟨hsize, (fun _ => hnoOuter), (fun h => by cases h), (fun h => by cases h), by nofun⟩
      (Or.inl Val.isAtomic_bot) hlook_r
  | @toAbs Ω_l u _ As _ _ _ _ =>
    have hcongr : ((Ω_l.erase (.unnamed u)).pushAbsList As).lookup h = Ω_l.lookup h :=
      State.lookup_congr_of_root_id hroot (by simp)
    rw [hcongr] at hlook_r
    exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩
  | @mergeAbs Ω_l A₀ A₁ A _ _ _ _ =>
    have hcongr : (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).lookup h = Ω_l.lookup h :=
      State.lookup_congr_of_root_id hroot rfl
    rw [hcongr] at hlook_r
    exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩
  | @clearAbs Ω_l A _ _ =>
    have hcongr : (Ω_l.removeAbs A.absId).lookup h = Ω_l.lookup h :=
      State.lookup_congr_of_root_id hroot rfl
    rw [hcongr] at hlook_r
    exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩
  | freshMutLoan hlook₀ _ hupd₀ _ hsize =>
    rw [State.lookup_set_ne_root _ _ (hne_unnamed _)] at hlook_r
    exact State.lookup_refinesAtHole_of_update hnotShr hlook₀ hupd₀
      ⟨hsize, (fun h => by cases h), (fun h => by cases h), (fun h => by cases h), by nofun⟩
      (Or.inl (Val.isAtomic_loanMut _)) hlook_r
  | freshSharedLoan hlook₀ _ hupd₀ =>
    exact State.lookup_refinesAtHole_of_update hnotShr hlook₀ hupd₀
      ⟨rfl, (fun h => by cases h), (fun h => by cases h), id, by nofun⟩
      (Or.inr ⟨_, _, rfl⟩) hlook_r
  | reborrowMutBorrow hlook₀ _ hupd₀ _ _ =>
    rw [State.lookup_set_ne_root _ _ (hne_unnamed _)] at hlook_r
    exact State.lookup_refinesAtHole_of_update_reborrowMutBorrow hlook₀ hupd₀ hlook_r
  | freshSharedBorrow _ _ =>
    rw [State.lookup_set_ne_root _ _ (hne_unnamed _)] at hlook_r
    exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩
  | @reborrowSharedLoan Ω_l Ω₁ h_loan ℓ₀ ℓ₁ v σ τ absId regions hlook₀ hplain _ _ _ hupd₀ hsize =>
    have hcongr : ((Ω₁.substLoan ℓ₁ ℓ₀).pushAbs
        { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v] }).lookup h =
        (Ω₁.substLoan ℓ₁ ℓ₀).lookup h :=
      State.lookup_congr_of_root_id hroot rfl
    rw [hcongr, State.lookup_substLoan_of_root_id hroot ℓ₁ ℓ₀] at hlook_r
    cases hlook₁ : Ω₁.lookup h with
    | none => simp [hlook₁] at hlook_r
    | some v₁ =>
      simp only [hlook₁, Option.map_some, Option.some.injEq] at hlook_r
      subst hlook_r
      obtain ⟨v_l, hlook_l, href₁⟩ := State.lookup_refinesAtHole_of_update hnotShr hlook₀ hupd₀
        ⟨hsize, (fun h => by cases h), (fun h => by cases h),
          (fun _ => Val.canTakeImmBor_of_isPlainVal (v := v) hplain), by nofun⟩
        (Or.inr ⟨_, _, rfl⟩) hlook₁
      exact ⟨v_l, hlook_l, href₁.trans (Val.RefinesAtHole.substLoan ℓ₁ ℓ₀ v₁)⟩
  | @reborrowSharedLoanVec Ω_l Ω₁ Ω₂ h_loan hs_bor ℓ₀ ℓ₁ v σ τ absId regions hlook₀ hplain hbors _ _ _ hupdLoan hupdBors hsize =>
    have hcongr : (Ω₂.pushAbs
        { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v] }).lookup h =
        Ω₂.lookup h :=
      State.lookup_congr_of_root_id hroot rfl
    rw [hcongr] at hlook_r
    have hbors₁ : Ω₁.lookupAll hs_bor (.borrowShr ℓ₀) := by
      intro h' hh'
      have hbor := hbors h' hh'
      have hdisj := Hole.disjoint_of_loanShr_isPlainVal_borrowShr hlook₀ hplain hbor
      rw [State.lookup_of_update_disjoint hdisj hupdLoan, hbor]
    obtain ⟨v₁, hlook₁, href₂⟩ := State.lookup_refinesAtHole_of_updateAll_borrowShr
      hnotShr hbors₁ hupdBors hlook_r
    obtain ⟨v_l, hlook_l, href₁⟩ := State.lookup_refinesAtHole_of_update hnotShr hlook₀ hupdLoan
      ⟨hsize, (fun h => by cases h), (fun h => by cases h),
        (fun _ => Val.canTakeImmBor_of_isPlainVal (v := v) hplain), by nofun⟩
      (Or.inr ⟨_, _, rfl⟩) hlook₁
    exact ⟨v_l, hlook_l, href₁.trans href₂⟩
  | @absEndSharedLoan Ω_l Ω_r h₀ ℓ v hinAbs _ _ hupd =>
    have hne : h₀.root ≠ .id (.var x) := by
      intro hr
      rw [Hole.insideAbs_eq_false_of_root_id hr] at hinAbs
      contradiction
    have hcongr : Ω_r.lookup h = Ω_l.lookup h :=
      State.lookup_congr_of_root_id hroot (State.update_apply_ne_root hupd hne)
    rw [hcongr] at hlook_r
    exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩
  | @absEndDupSharedBorrow Ω_l A ℓ pre suf _ _ =>
    have hcongr : (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ] ++ suf)).lookup h = Ω_l.lookup h :=
      State.lookup_congr_of_root_id hroot rfl
    rw [hcongr] at hlook_r
    exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩
  | @reborrowSharedBorrow Ω_l Ω₁ _ h_bor ℓ₀ ℓ₁ v σ τ absId regions _ _ hbor _ _ _ hupd _ =>
    have hcongr : (Ω₁.pushAbs
        { absId := absId, regions := regions, vals := [.borrowShr ℓ₀, .loanShr ℓ₁ (.sym σ τ)] }).lookup h =
        Ω₁.lookup h :=
      State.lookup_congr_of_root_id hroot rfl
    rw [hcongr] at hlook_r
    exact State.lookup_refinesAtHole_of_update hnotShr hbor hupd
      ⟨rfl, id, id, id, by nofun⟩ (Or.inl (Val.isAtomic_borrowShr ℓ₁)) hlook_r
  | @reborrowSharedBorrowVec Ω_l Ω₁ _ hs_bor ℓ₀ ℓ₁ v σ τ absId regions _ _ hbors _ _ _ hupd _ =>
    have hcongr : (Ω₁.pushAbs
        { absId := absId, regions := regions, vals := [.borrowShr ℓ₀, .loanShr ℓ₁ (.sym σ τ)] }).lookup h =
        Ω₁.lookup h :=
      State.lookup_congr_of_root_id hroot rfl
    rw [hcongr] at hlook_r
    exact State.lookup_refinesAtHole_of_updateAll_borrowShr hnotShr hbors hupd hlook_r
  | @absClearValue Ω_l A _ pre suf _ _ _ =>
    have hcongr : (Ω_l.updateAbsVals A.absId (pre ++ suf)).lookup h = Ω_l.lookup h :=
      State.lookup_congr_of_root_id hroot rfl
    rw [hcongr] at hlook_r
    exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩
  | @absDeconstructPair Ω_l A v₀ v₁ pre suf _ _ =>
    have hcongr : (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)).lookup h = Ω_l.lookup h :=
      State.lookup_congr_of_root_id hroot rfl
    rw [hcongr] at hlook_r
    exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩
  | @absDeconstructSum Ω_l A _ v τ pre suf _ _ _ =>
    have hcongr : (Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf)).lookup h = Ω_l.lookup h :=
      State.lookup_congr_of_root_id hroot rfl
    rw [hcongr] at hlook_r
    exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩
  | anonValue _ _ =>
    rw [State.lookup_set_ne_root _ _ (hne_unnamed _)] at hlook_r
    exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩
  | @absPerm Ω_l A vals' _ _ =>
    have hcongr : (Ω_l.updateAbsVals A.absId vals').lookup h = Ω_l.lookup h :=
      State.lookup_congr_of_root_id hroot rfl
    rw [hcongr] at hlook_r
    exact ⟨v_r, hlook_r, Val.RefinesAtHole.refl v_r⟩

theorem State.renameVarToUnnamed_eq_erase_set {Ω : State} {x : Var} {u : Unnamed} {v : Val}
    (hx : Ω (.var x) = some v) :
    Ω.renameVarToUnnamed x u = (Ω.erase (.var x)).set (.unnamed u) v := by
  apply State.ext
  · intro id'
    simp [State.renameVarToUnnamed_apply, hx]
  · rfl

/-- `DropVars` preserves `StateRel` in `.llbcPlus`. -/
theorem DropVars.preserves_rel {Ω_l Ω_r Ω'_r : State} {xs : List (Var × Ty)}
    (hrel : StateRel Ω_l Ω_r)
    (hdrop : DropVars .llbcPlus Ω_r xs Ω'_r) :
    ∃ Ω'_l, DropVars .llbcPlus Ω_l xs Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  induction hdrop generalizing Ω_l with
  | nil _ =>
    exact ⟨Ω_l, .nil Ω_l, hrel⟩
  | @cons Ω₀_r Ω₁_r Ω₂_r x τ xs h v_p_r u_r hres_r hlook_r hoverwrite_r hupd_r hfresh_r hrest_r hsize_p_r ih =>
    cases hres_r with
    | base hdom_r =>
      have hres_l : ResolvePlace Ω_l .mut (.var x τ) (.id (.var x)) :=
        .base ((hrel.inDom_iff x).mpr hdom_r)
      obtain ⟨v_p_l, hlook_l, href⟩ :=
        hrel.lookup_refinesAtHole (x := x) rfl rfl hlook_r
      have hx_l : Ω_l (.var x) = some v_p_l := hlook_l
      have hx_r : Ω₀_r (.var x) = some v_p_r := hlook_r
      have hnoOuter_r : v_p_r.hasOuterLoan = Bool.false := by
        simpa [Val.canOverwriteInAssign] using hoverwrite_r
      have hnoOuter_l : v_p_l.hasOuterLoan = Bool.false := href.2.1 hnoOuter_r
      have hoverwrite_l : v_p_l.canOverwriteInAssign = Bool.true := by
        simpa [Val.canOverwriteInAssign] using hnoOuter_l
      have hsize_p_l : v_p_l.sizeof = τ.sizeof := href.1.trans hsize_p_r
      simp only [State.update, Option.some.injEq] at hupd_r
      subst hupd_r
      obtain ⟨bound, hbound⟩ := hrel.exists_bound_renameVarToUnnamed x
      let u_l : Unnamed := max bound (max Ω_l.maxUnnamed Ω₀_r.maxUnnamed) + 1
      have hu_l_fresh : (Ω_l.set (.var x) (.bot τ)) (.unnamed u_l) = none := by
        rw [State.set_ne _ _ (fun h => Ident.noConfusion h)]
        exact Ω_l.unnamed_eq_none_of_maxUnnamed_lt (by omega)
      have hu_l_erase_r : (Ω₀_r.erase (.var x)) (.unnamed u_l) = none := by
        rw [State.erase_ne _ (fun h => Ident.noConfusion h)]
        exact Ω₀_r.unnamed_eq_none_of_maxUnnamed_lt (by omega)
      have hu_r_erase_r : (Ω₀_r.erase (.var x)) (.unnamed u_r) = none := by
        rw [State.erase_ne _ (fun h => Ident.noConfusion h)]
        have hne_ux : Ident.unnamed u_r ≠ .var x := fun h => Ident.noConfusion h
        rw [← State.set_ne Ω₀_r (.bot τ) hne_ux]
        exact hfresh_r
      have hrel_u_l := hbound u_l (by omega)
      rw [State.renameVarToUnnamed_eq_erase_set hx_l,
          State.renameVarToUnnamed_eq_erase_set hx_r] at hrel_u_l
      have hrel_step : StateRel
          (((Ω_l.set (.var x) (.bot τ)).set (.unnamed u_l) v_p_l).erase (.var x))
          (((Ω₀_r.set (.var x) (.bot τ)).set (.unnamed u_r) v_p_r).erase (.var x)) := by
        rw [State.erase_set_comm _ _ (fun h => Ident.noConfusion h), State.erase_set_self,
            State.erase_set_comm _ _ (fun h => Ident.noConfusion h), State.erase_set_self]
        exact StateRel.trans hrel_u_l (StateRel.rename_unnamed hu_l_erase_r hu_r_erase_r hnoOuter_r)
      obtain ⟨Ω₂_l, hdrop_l, hrel₂⟩ := ih hrel_step
      exact ⟨Ω₂_l, .cons hres_l hlook_l hoverwrite_l rfl hu_l_fresh hdrop_l hsize_p_l, hrel₂⟩

/-! ### `Hole.swapVar` and `State.swapVarHole` Algebra for `AssignSwapVar.preserves_rel` -/

/-- Relocate a hole `h₀` when swapping the variable root `.id (.var x)` and hole `h_p`. -/
def Hole.swapVar (x : Var) (h_p : Hole) : Hole → Hole
  | .id i =>
    if .id i = h_p then .id (.var x)
    else if i = .var x then h_p
    else .id i
  | .abs absId idx => .abs absId idx
  | .step h₀ δ =>
    if .step h₀ δ = h_p then .id (.var x)
    else .step (Hole.swapVar x h_p h₀) δ

theorem Hole.swapVar_self (x : Var) {y : Var} {h_p : Hole}
    (hroot_p : h_p.root = .id (.var y)) :
    Hole.swapVar x h_p h_p = .id (.var x) := by
  cases h_p with
  | id i => simp [Hole.swapVar]
  | abs _ _ => cases hroot_p
  | step h₀ δ => simp [Hole.swapVar]

theorem Hole.swapVar_append_self (x : Var) {y : Var} {h_p : Hole}
    (hroot_p : h_p.root = .id (.var y)) (vh : ValHole) :
    Hole.swapVar x h_p (h_p.append vh) = (Hole.id (.var x)).append vh := by
  induction vh with
  | here => exact Hole.swapVar_self x hroot_p
  | step vh δ ih =>
    have hne : Hole.step (h_p.append vh) δ ≠ h_p := by
      intro heq
      have hdep := congrArg Hole.depth heq
      simp [Hole.depth] at hdep
      omega
    simp [Hole.append, Hole.swapVar, hne, ih]

theorem Hole.swapVar_id_var_append {x y : Var} {h_p : Hole}
    (hne_xy : x ≠ y) (hroot_p : h_p.root = .id (.var y)) (vh : ValHole) :
    Hole.swapVar x h_p ((Hole.id (.var x)).append vh) = h_p.append vh := by
  have hne_root : ∀ vh' : ValHole, ((Hole.id (.var x)).append vh') ≠ h_p := by
    intro vh' heq
    have hr := congrArg Hole.root heq
    rw [Hole.root_append, hroot_p] at hr
    exact hne_xy (Ident.var.inj (HoleRoot.id.inj hr))
  induction vh with
  | here =>
    have hne₀ : Hole.id (.var x) ≠ h_p := hne_root .here
    simp [Hole.append, Hole.swapVar, hne₀]
  | step vh δ ih =>
    have hne₁ : Hole.step ((Hole.id (.var x)).append vh) δ ≠ h_p := hne_root (.step vh δ)
    simp [Hole.append, Hole.swapVar, hne₁, ih]

theorem Hole.swapVar_of_not_isPrefixOf {x : Var} {h_p h₀ : Hole}
    (hnot_x : ¬ (Hole.id (.var x)).IsPrefixOf h₀)
    (hnot_p : ¬ h_p.IsPrefixOf h₀) :
    Hole.swapVar x h_p h₀ = h₀ := by
  induction h₀ with
  | id i =>
    have hne_p : Hole.id i ≠ h_p := fun heq => hnot_p (heq ▸ Hole.isPrefixOf_refl _)
    have hne_x : i ≠ .var x := fun heq => hnot_x (heq ▸ Hole.isPrefixOf_refl _)
    simp [Hole.swapVar, hne_p, hne_x]
  | abs _ _ => rfl
  | step h₀ δ ih =>
    simp only [Hole.IsPrefixOf, not_or] at hnot_x hnot_p
    have hne_p : Hole.step h₀ δ ≠ h_p := fun heq => hnot_p.1 heq.symm
    simp [Hole.swapVar, hne_p, ih hnot_x.2 hnot_p.2]

theorem Hole.insideAbs_swapVar (x : Var) {y : Var} {h_p : Hole}
    (hroot_p : h_p.root = .id (.var y)) (h₀ : Hole) :
    (Hole.swapVar x h_p h₀).insideAbs = h₀.insideAbs := by
  have hnotAbs_p : h_p.insideAbs = Bool.false := Hole.insideAbs_eq_false_of_root_id hroot_p
  induction h₀ with
  | id i =>
    simp only [Hole.swapVar]
    split
    · rfl
    · split <;> simp [hnotAbs_p, Hole.insideAbs]
  | abs _ _ => rfl
  | step h₀ δ ih =>
    simp only [Hole.swapVar]
    split
    · rename_i heq
      rw [← heq] at hnotAbs_p
      exact hnotAbs_p.symm
    · simp [Hole.insideAbs, ih]

theorem Hole.insideSharedValue_swapVar (x : Var) {h_p : Hole}
    (hnotShr_p : h_p.insideSharedValue = Bool.false) (h₀ : Hole) :
    (Hole.swapVar x h_p h₀).insideSharedValue = h₀.insideSharedValue := by
  induction h₀ with
  | id i =>
    simp only [Hole.swapVar]
    split
    · rfl
    · split <;> simp [hnotShr_p, Hole.insideSharedValue]
  | abs _ _ => rfl
  | step h₀ δ ih =>
    simp only [Hole.swapVar]
    split
    · rename_i heq
      rw [← heq] at hnotShr_p
      exact hnotShr_p.symm
    · simp [Hole.insideSharedValue, ih]

theorem Hole.eq_of_isPrefixOf_of_atomic_or_loanShr {Ω : State} {h₀ h_p : Hole} {u v_p : Val}
    (hnotShr_p : h_p.insideSharedValue = Bool.false)
    (hlook₀ : Ω.lookup h₀ = some u)
    (hlook_p : Ω.lookup h_p = some v_p)
    (hkind : u.IsAtomic ∨ ∃ ℓ w, u = .loanShr ℓ w)
    (hp : h₀.IsPrefixOf h_p) :
    h₀ = h_p := by
  obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
  rw [State.lookup_append hlook₀ vh] at hlook_p
  rcases hkind with hatom | ⟨ℓ, w, rfl⟩
  · obtain ⟨rfl, _⟩ := Val.lookup_eq_of_isAtomic hatom hlook_p
    rfl
  · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · rfl
    · rw [Val.lookup_prepend] at hlook_p
      cases δ₀ <;> simp [Val.lookup] at hlook_p
      rw [Hole.append_prepend, Hole.insideSharedValue_step_loanShr_append] at hnotShr_p
      contradiction

/-- Swap the value bound at `.var x` with the subvalue at hole `h_p` in `Ω`. -/
def State.swapVarHole (x : Var) (h_p : Hole) (Ω : State) : State :=
  let Ω₀ : State := { env := Ω.env, abs := [] }
  let env' :=
    ((Ω₀ (.var x)).bind fun v =>
     (Ω₀.lookup h_p).bind fun v_p =>
     (Ω₀.update h_p v).map fun Ω_mid =>
     (Ω_mid.set (.var x) v_p).env).getD Ω.env
  { env := env', abs := Ω.abs }

@[simp]
theorem State.swapVarHole_abs (x : Var) (h_p : Hole) (Ω : State) :
    (Ω.swapVarHole x h_p).abs = Ω.abs := rfl

@[simp]
theorem State.findAbs?_swapVarHole (x : Var) (h_p : Hole) (Ω : State) (absId : AbsId) :
    (Ω.swapVarHole x h_p).findAbs? absId = Ω.findAbs? absId := rfl

theorem State.FreshAbsId.swapVarHole {Ω : State} {absId : AbsId}
    (hfresh : Ω.FreshAbsId absId) (x : Var) (h_p : Hole) :
    (Ω.swapVarHole x h_p).FreshAbsId absId :=
  hfresh

theorem State.swapVarHole_pushAbs (x : Var) (h_p : Hole) (Ω : State) (A : RegionAbs) :
    (Ω.pushAbs A).swapVarHole x h_p = (Ω.swapVarHole x h_p).pushAbs A := rfl

theorem State.swapVarHole_pushAbsList (x : Var) (h_p : Hole) (Ω : State) (As : List RegionAbs) :
    (Ω.pushAbsList As).swapVarHole x h_p = (Ω.swapVarHole x h_p).pushAbsList As := rfl

theorem State.swapVarHole_removeAbs (x : Var) (h_p : Hole) (Ω : State) (absId : AbsId) :
    (Ω.removeAbs absId).swapVarHole x h_p = (Ω.swapVarHole x h_p).removeAbs absId := rfl

theorem State.swapVarHole_updateAbsVals (x : Var) (h_p : Hole) (Ω : State) (absId : AbsId) (vals' : List Val) :
    (Ω.updateAbsVals absId vals').swapVarHole x h_p = (Ω.swapVarHole x h_p).updateAbsVals absId vals' := rfl

theorem State.update_withAbsEmpty_of_root_id {Ω : State} {h : Hole} {id : Ident}
    (hroot : h.root = .id id) (v : Val) :
    ({ env := Ω.env, abs := [] } : State).update h v =
      (Ω.update h v).map (fun Ω' => { env := Ω'.env, abs := [] }) := by
  induction h generalizing v with
  | id i => rfl
  | abs _ _ => cases hroot
  | step h₀ δ ih =>
    have hroot₀ : h₀.root = .id id := hroot
    have hlook : ({ env := Ω.env, abs := [] } : State).lookup h₀ = Ω.lookup h₀ :=
      State.lookup_congr_of_root_id hroot₀ rfl
    have ih₀ := ih hroot₀
    cases δ <;> simp only [State.update, hlook] <;> split <;> simp [ih₀]

theorem State.swapVarHole_eq_of_root_id (x : Var) {h_p : Hole} {id_p : Ident}
    (hroot_p : h_p.root = .id id_p) (Ω : State) :
    Ω.swapVarHole x h_p =
      ((Ω (.var x)).bind fun v =>
       (Ω.lookup h_p).bind fun v_p =>
       (Ω.update h_p v).map fun Ω_mid =>
       Ω_mid.set (.var x) v_p).getD Ω := by
  have hlook : ({ env := Ω.env, abs := [] } : State).lookup h_p = Ω.lookup h_p :=
    State.lookup_congr_of_root_id hroot_p rfl
  have hx_eq : ({ env := Ω.env, abs := [] } : State) (.var x) = Ω (.var x) := rfl
  have hupd := State.update_withAbsEmpty_of_root_id (Ω := Ω) hroot_p
  unfold State.swapVarHole
  dsimp only
  rw [hx_eq, hlook]
  cases Ω (.var x) with
  | none => cases Ω; rfl
  | some v =>
    cases Ω.lookup h_p with
    | none => cases Ω; rfl
    | some v_p =>
      simp only [Option.bind_some, hupd v]
      cases h : Ω.update h_p v with
      | none => cases Ω; rfl
      | some Ω_mid =>
        have habs : Ω_mid.abs = Ω.abs :=
          State.update_abs_eq_of_not_insideAbs (Hole.insideAbs_eq_false_of_root_id hroot_p) h
        apply State.ext
        · intro id; rfl
        · exact habs.symm

theorem State.swapVarHole_eq_of_update {Ω Ω_mid : State} {x : Var} {h_p : Hole} {id_p : Ident} {v v_p : Val}
    (hroot_p : h_p.root = .id id_p)
    (hx : Ω (.var x) = some v)
    (hp : Ω.lookup h_p = some v_p)
    (hupd : Ω.update h_p v = some Ω_mid) :
    Ω.swapVarHole x h_p = Ω_mid.set (.var x) v_p := by
  rw [State.swapVarHole_eq_of_root_id x hroot_p Ω, hx, hp]
  simp [hupd]

theorem State.swapVarHole_apply_ne {Ω : State} {x : Var} {h_p : Hole} {id_p id : Ident}
    (hroot_p : h_p.root = .id id_p)
    (hne_x : id ≠ .var x) (hne_p : h_p.root ≠ .id id) :
    (Ω.swapVarHole x h_p) id = Ω id := by
  rw [State.swapVarHole_eq_of_root_id x hroot_p Ω]
  cases Ω (.var x) with
  | none => rfl
  | some v =>
    cases Ω.lookup h_p with
    | none => rfl
    | some v_p =>
      simp only [Option.bind_some]
      cases hupd : Ω.update h_p v with
      | none => rfl
      | some Ω_mid =>
        simp only [Option.map_some, Option.getD_some]
        rw [State.set_ne _ _ hne_x, State.update_apply_ne_root hupd hne_p]

theorem State.swapVarHole_apply_unnamed (x : Var) {y : Var} {h_p : Hole}
    (hroot_p : h_p.root = .id (.var y)) (Ω : State) (u : Unnamed) :
    (Ω.swapVarHole x h_p) (.unnamed u) = Ω (.unnamed u) :=
  State.swapVarHole_apply_ne hroot_p (fun h => Ident.noConfusion h)
    (by rw [hroot_p]; intro h; exact Ident.noConfusion (HoleRoot.id.inj h))

theorem State.swapVarHole_set_unnamed (x : Var) {y : Var} {h_p : Hole}
    (hroot_p : h_p.root = .id (.var y)) (Ω : State) (u : Unnamed) (w : Val) :
    (Ω.set (.unnamed u) w).swapVarHole x h_p = (Ω.swapVarHole x h_p).set (.unnamed u) w := by
  have hne_xu : Ident.var x ≠ .unnamed u := fun h => Ident.noConfusion h
  have hne_pu : h_p.root ≠ .id (.unnamed u) := by
    rw [hroot_p]; intro h; exact Ident.noConfusion (HoleRoot.id.inj h)
  rw [State.swapVarHole_eq_of_root_id x hroot_p (Ω.set (.unnamed u) w),
      State.swapVarHole_eq_of_root_id x hroot_p Ω,
      State.set_ne Ω w hne_xu, State.lookup_set_ne_root Ω w hne_pu]
  cases Ω (.var x) with
  | none => rfl
  | some v =>
    cases Ω.lookup h_p with
    | none => rfl
    | some v_p =>
      simp only [Option.bind_some, State.update_set_ne_root Ω w v hne_pu]
      cases Ω.update h_p v with
      | none => rfl
      | some Ω_mid =>
        simp [State.set_set_comm Ω_mid w v_p hne_xu.symm]

theorem State.swapVarHole_erase_unnamed (x : Var) {y : Var} {h_p : Hole}
    (hroot_p : h_p.root = .id (.var y)) (Ω : State) (u : Unnamed) :
    (Ω.erase (.unnamed u)).swapVarHole x h_p = (Ω.swapVarHole x h_p).erase (.unnamed u) := by
  have hne_xu : Ident.var x ≠ .unnamed u := fun h => Ident.noConfusion h
  have hne_pu : h_p.root ≠ .id (.unnamed u) := by
    rw [hroot_p]; intro h; exact Ident.noConfusion (HoleRoot.id.inj h)
  rw [State.swapVarHole_eq_of_root_id x hroot_p (Ω.erase (.unnamed u)),
      State.swapVarHole_eq_of_root_id x hroot_p Ω,
      State.erase_ne Ω hne_xu, State.lookup_erase_ne_root Ω hne_pu]
  cases Ω (.var x) with
  | none => rfl
  | some v =>
    cases Ω.lookup h_p with
    | none => rfl
    | some v_p =>
      simp only [Option.bind_some, State.update_erase_ne_root Ω v hne_pu]
      cases Ω.update h_p v with
      | none => rfl
      | some Ω_mid =>
        simp [State.erase_set_ne Ω_mid v_p hne_xu]

theorem State.update_substLoan_of_root_id {Ω : State} {h : Hole} {id : Ident}
    (hroot : h.root = .id id) (ℓ_new ℓ_old : Loan) (w : Val) :
    (Ω.substLoan ℓ_new ℓ_old).update h (w.substLoan ℓ_new ℓ_old) =
      (Ω.update h w).map (fun Ω' => Ω'.substLoan ℓ_new ℓ_old) := by
  induction h generalizing w with
  | id i =>
    simp only [State.update, Option.map_some]
    apply congrArg some
    apply State.ext
    · intro id'
      simp only [State.set_apply, State.substLoan_apply]
      split <;> simp
    · rfl
  | abs _ _ => cases hroot
  | step h₀ δ ih =>
    have hroot₀ : h₀.root = .id id := hroot
    have hlook := State.lookup_substLoan_of_root_id (Ω := Ω) hroot₀ ℓ_new ℓ_old
    have ih₀ := ih hroot₀
    cases δ <;> simp only [State.update] <;> rw [hlook] <;>
      cases Ω.lookup h₀ <;> simp
      <;> rename_i v <;> cases v <;> simp [Val.substLoan, ← ih₀]

theorem State.swapVarHole_substLoan (x : Var) {y : Var} {h_p : Hole}
    (hroot_p : h_p.root = .id (.var y)) (Ω : State) (ℓ₁ ℓ₀ : Loan) :
    (Ω.substLoan ℓ₁ ℓ₀).swapVarHole x h_p = (Ω.swapVarHole x h_p).substLoan ℓ₁ ℓ₀ := by
  rw [State.swapVarHole_eq_of_root_id x hroot_p (Ω.substLoan ℓ₁ ℓ₀),
      State.swapVarHole_eq_of_root_id x hroot_p Ω,
      State.substLoan_apply, State.lookup_substLoan_of_root_id hroot_p]
  cases Ω (.var x) with
  | none => rfl
  | some v =>
    cases Ω.lookup h_p with
    | none => rfl
    | some v_p =>
      simp only [Option.map_some, Option.bind_some, State.update_substLoan_of_root_id hroot_p ℓ₁ ℓ₀ v]
      cases Ω.update h_p v with
      | none => rfl
      | some Ω_mid =>
        simp only [Option.map_some, Option.getD_some]
        apply State.ext
        · intro id
          simp only [State.set_apply, State.substLoan_apply]
          split <;> rfl
        · rfl

theorem State.lookup_swapVarHole_append_self {Ω : State} {x y : Var} {h_p : Hole} {v_x v_p : Val}
    (hroot_p : h_p.root = .id (.var y))
    (hx : Ω (.var x) = some v_x)
    (hp : Ω.lookup h_p = some v_p)
    (vh : ValHole) :
    (Ω.swapVarHole x h_p).lookup ((Hole.id (.var x)).append vh) = Ω.lookup (h_p.append vh) := by
  obtain ⟨Ω_mid, hupd_p, _⟩ := State.update_lookup_self hp v_x
  rw [State.swapVarHole_eq_of_update hroot_p hx hp hupd_p]
  have hlook_x : (Ω_mid.set (.var x) v_p).lookup (.id (.var x)) = some v_p :=
    State.set_self Ω_mid (.var x) v_p
  rw [State.lookup_append hlook_x vh, State.lookup_append hp vh]

theorem State.lookup_swapVarHole_id_var_append {Ω : State} {x y : Var} {h_p : Hole} {v_x v_p : Val}
    (hne_xy : x ≠ y)
    (hroot_p : h_p.root = .id (.var y))
    (hx : Ω (.var x) = some v_x)
    (hp : Ω.lookup h_p = some v_p)
    (vh : ValHole) :
    (Ω.swapVarHole x h_p).lookup (h_p.append vh) = Ω.lookup ((Hole.id (.var x)).append vh) := by
  obtain ⟨Ω_mid, hupd_p, hlook_mid⟩ := State.update_lookup_self hp v_x
  rw [State.swapVarHole_eq_of_update hroot_p hx hp hupd_p]
  have hne_root : (h_p.append vh).root ≠ .id (.var x) := by
    rw [Hole.root_append, hroot_p]
    intro h
    exact hne_xy (Ident.var.inj (HoleRoot.id.inj h)).symm
  rw [State.lookup_set_ne_root Ω_mid v_p hne_root, State.lookup_append hlook_mid vh]
  have hlook_x : Ω.lookup (.id (.var x)) = some v_x := hx
  rw [State.lookup_append hlook_x vh]

theorem State.lookup_swapVarHole_disjoint {Ω : State} {x y : Var} {h_p h₀ : Hole} {v_x v_p : Val}
    (hroot_p : h_p.root = .id (.var y))
    (hx : Ω (.var x) = some v_x)
    (hp : Ω.lookup h_p = some v_p)
    (hdisj_p : h_p.Disjoint h₀)
    (hne_x : h₀.root ≠ .id (.var x)) :
    (Ω.swapVarHole x h_p).lookup h₀ = Ω.lookup h₀ := by
  obtain ⟨Ω_mid, hupd_p, _⟩ := State.update_lookup_self hp v_x
  rw [State.swapVarHole_eq_of_update hroot_p hx hp hupd_p,
      State.lookup_set_ne_root Ω_mid v_p hne_x,
      State.lookup_of_update_disjoint hdisj_p hupd_p]

/-- Unified lookup theorem for `State.swapVarHole`: for any hole `h₀` that is not a strict prefix
    of `h_p` (`h₀.IsPrefixOf h_p → h₀ = h_p`), looking up `Hole.swapVar x h_p h₀` in
    `Ω.swapVarHole x h_p` returns `Ω.lookup h₀`. -/
theorem State.lookup_swapVarHole {Ω : State} {x y : Var} {h_p h₀ : Hole} {v_x v_p : Val}
    (hne_xy : x ≠ y)
    (hroot_p : h_p.root = .id (.var y))
    (hx : Ω (.var x) = some v_x)
    (hp : Ω.lookup h_p = some v_p)
    (hnotStrict : h₀.IsPrefixOf h_p → h₀ = h_p) :
    (Ω.swapVarHole x h_p).lookup (Hole.swapVar x h_p h₀) = Ω.lookup h₀ := by
  by_cases hp₀ : h_p.IsPrefixOf h₀
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp₀
    rw [Hole.swapVar_append_self x hroot_p vh]
    exact State.lookup_swapVarHole_append_self hroot_p hx hp vh
  · by_cases hx₀ : (Hole.id (.var x)).IsPrefixOf h₀
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hx₀
      rw [Hole.swapVar_id_var_append hne_xy hroot_p vh]
      exact State.lookup_swapVarHole_id_var_append hne_xy hroot_p hx hp vh
    · rw [Hole.swapVar_of_not_isPrefixOf hx₀ hp₀]
      have hdisj_p : h_p.Disjoint h₀ :=
        ⟨hp₀, fun h => hp₀ (hnotStrict h ▸ Hole.isPrefixOf_refl _)⟩
      have hne_x : h₀.root ≠ .id (.var x) := by
        intro hr
        obtain ⟨vh, h₀_eq⟩ := Hole.exists_root_append h₀
        rw [hr, Hole.ofRoot] at h₀_eq
        exact hx₀ (Hole.isPrefixOf_iff_append.mpr ⟨vh, h₀_eq⟩)
      exact State.lookup_swapVarHole_disjoint hroot_p hx hp hdisj_p hne_x

theorem State.update_swapVarHole_append_self {Ω Ω' : State} {x y : Var} {h_p : Hole}
    {v_x v_p w : Val} {vh : ValHole}
    (hne_xy : x ≠ y)
    (hroot_p : h_p.root = .id (.var y))
    (hx : Ω (.var x) = some v_x)
    (hp : Ω.lookup h_p = some v_p)
    (hupd : Ω.update (h_p.append vh) w = some Ω') :
    (Ω.swapVarHole x h_p).update ((Hole.id (.var x)).append vh) w =
      some (Ω'.swapVarHole x h_p) := by
  obtain ⟨v_p', hval_upd, hupd_p'⟩ := State.update_append_inv hp vh hupd
  obtain ⟨Ω_mid, hupd_p, _⟩ := State.update_lookup_self hp v_x
  have hne_root : h_p.root ≠ .id (.var x) := by
    rw [hroot_p]; intro h; exact hne_xy (Ident.var.inj (HoleRoot.id.inj h)).symm
  have hx' : Ω' (.var x) = some v_x := by
    rw [State.update_apply_ne_root hupd_p' hne_root, hx]
  have hp' : Ω'.lookup h_p = some v_p' := State.lookup_of_update hupd_p'
  have hupd_p_in_Ω' : Ω'.update h_p v_x = some Ω_mid := by
    rw [State.update_idem hupd_p' v_x, hupd_p]
  rw [State.swapVarHole_eq_of_update hroot_p hx hp hupd_p,
      State.swapVarHole_eq_of_update hroot_p hx' hp' hupd_p_in_Ω']
  have hlook_x : (Ω_mid.set (.var x) v_p).lookup (.id (.var x)) = some v_p :=
    State.set_self Ω_mid (.var x) v_p
  rw [State.update_append hlook_x vh hval_upd]
  simp [State.update, State.set_set_self]

theorem State.update_swapVarHole_id_var_append {Ω Ω' : State} {x y : Var} {h_p : Hole}
    {v_x v_p w : Val} {vh : ValHole}
    (hne_xy : x ≠ y)
    (hroot_p : h_p.root = .id (.var y))
    (hx : Ω (.var x) = some v_x)
    (hp : Ω.lookup h_p = some v_p)
    (hupd : Ω.update ((Hole.id (.var x)).append vh) w = some Ω') :
    (Ω.swapVarHole x h_p).update (h_p.append vh) w =
      some (Ω'.swapVarHole x h_p) := by
  have hlook_x : Ω.lookup (.id (.var x)) = some v_x := hx
  obtain ⟨v_x', hval_upd, hupd_x'⟩ := State.update_append_inv hlook_x vh hupd
  simp only [State.update, Option.some.injEq] at hupd_x'
  subst hupd_x'
  obtain ⟨Ω_mid, hupd_p, hlook_mid⟩ := State.update_lookup_self hp v_x
  obtain ⟨Ω_mid', hupd_p', _⟩ := State.update_lookup_self hp v_x'
  have hne_root : h_p.root ≠ .id (.var x) := by
    rw [hroot_p]; intro h; exact hne_xy (Ident.var.inj (HoleRoot.id.inj h)).symm
  have hx' : (Ω.set (.var x) v_x') (.var x) = some v_x' := State.set_self Ω (.var x) v_x'
  have hp' : (Ω.set (.var x) v_x').lookup h_p = some v_p := by
    rw [State.lookup_set_ne_root Ω v_x' hne_root, hp]
  have hupd_p_in_Ω' : (Ω.set (.var x) v_x').update h_p v_x' = some (Ω_mid'.set (.var x) v_x') := by
    rw [State.update_set_ne_root Ω v_x' v_x' hne_root, hupd_p']
    rfl
  rw [State.swapVarHole_eq_of_update hroot_p hx hp hupd_p,
      State.swapVarHole_eq_of_update hroot_p hx' hp' hupd_p_in_Ω',
      State.set_set_self]
  have hne_root_vh : (h_p.append vh).root ≠ .id (.var x) := by
    rw [Hole.root_append]; exact hne_root
  rw [State.update_set_ne_root Ω_mid v_p w hne_root_vh,
      State.update_append hlook_mid vh hval_upd,
      State.update_idem hupd_p v_x', hupd_p']
  rfl

theorem State.update_swapVarHole_disjoint {Ω Ω' : State} {x y : Var} {h_p h₀ : Hole}
    {v_x v_p w : Val}
    (hroot_p : h_p.root = .id (.var y))
    (hx : Ω (.var x) = some v_x)
    (hp : Ω.lookup h_p = some v_p)
    (hdisj_p : h_p.Disjoint h₀)
    (hne_x : h₀.root ≠ .id (.var x))
    (hupd : Ω.update h₀ w = some Ω') :
    (Ω.swapVarHole x h_p).update h₀ w = some (Ω'.swapVarHole x h_p) := by
  obtain ⟨Ω_mid, hupd_p, _⟩ := State.update_lookup_self hp v_x
  obtain ⟨Ω_mid', hupd_mid, hupd_p'⟩ := State.update_comm_of_disjoint hdisj_p hupd_p hupd
  have hx' : Ω' (.var x) = some v_x := by
    rw [State.update_apply_ne_root hupd hne_x, hx]
  have hp' : Ω'.lookup h_p = some v_p := by
    rw [State.lookup_of_update_disjoint (Hole.disjoint_symm.mp hdisj_p) hupd, hp]
  rw [State.swapVarHole_eq_of_update hroot_p hx hp hupd_p,
      State.swapVarHole_eq_of_update hroot_p hx' hp' hupd_p',
      State.update_set_ne_root Ω_mid v_p w hne_x, hupd_mid]
  rfl

/-- Unified update theorem for `State.swapVarHole`: for any hole `h₀` that is not a strict prefix
    of `h_p` (`h₀.IsPrefixOf h_p → h₀ = h_p`), updating `Hole.swapVar x h_p h₀` with `w` in
    `Ω.swapVarHole x h_p` produces `Ω'.swapVarHole x h_p`. -/
theorem State.update_swapVarHole {Ω Ω' : State} {x y : Var} {h_p h₀ : Hole}
    {v_x v_p w : Val}
    (hne_xy : x ≠ y)
    (hroot_p : h_p.root = .id (.var y))
    (hx : Ω (.var x) = some v_x)
    (hp : Ω.lookup h_p = some v_p)
    (hnotStrict : h₀.IsPrefixOf h_p → h₀ = h_p)
    (hupd : Ω.update h₀ w = some Ω') :
    (Ω.swapVarHole x h_p).update (Hole.swapVar x h_p h₀) w =
      some (Ω'.swapVarHole x h_p) := by
  by_cases hp₀ : h_p.IsPrefixOf h₀
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp₀
    rw [Hole.swapVar_append_self x hroot_p vh]
    exact State.update_swapVarHole_append_self hne_xy hroot_p hx hp hupd
  · by_cases hx₀ : (Hole.id (.var x)).IsPrefixOf h₀
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hx₀
      rw [Hole.swapVar_id_var_append hne_xy hroot_p vh]
      exact State.update_swapVarHole_id_var_append hne_xy hroot_p hx hp hupd
    · rw [Hole.swapVar_of_not_isPrefixOf hx₀ hp₀]
      have hdisj_p : h_p.Disjoint h₀ :=
        ⟨hp₀, fun h => hp₀ (hnotStrict h ▸ Hole.isPrefixOf_refl _)⟩
      have hne_x : h₀.root ≠ .id (.var x) := by
        intro hr
        obtain ⟨vh, h₀_eq⟩ := Hole.exists_root_append h₀
        rw [hr, Hole.ofRoot] at h₀_eq
        exact hx₀ (Hole.isPrefixOf_iff_append.mpr ⟨vh, h₀_eq⟩)
      exact State.update_swapVarHole_disjoint hroot_p hx hp hdisj_p hne_x hupd

theorem State.var_and_lookup_isSome_of_update_notStrict {Ω Ω' : State} {x : Var} {h_p h₀ : Hole}
    {v_x v_p w : Val}
    (hx : Ω (.var x) = some v_x)
    (hp : Ω.lookup h_p = some v_p)
    (hnotStrict : h₀.IsPrefixOf h_p → h₀ = h_p)
    (hupd : Ω.update h₀ w = some Ω') :
    (∃ v_x', Ω' (.var x) = some v_x') ∧ (∃ v_p', Ω'.lookup h_p = some v_p') := by
  constructor
  · by_cases hr : h₀.root = .id (.var x)
    · exact State.update_root_id_isSome hupd hr
    · exact ⟨v_x, by rw [State.update_apply_ne_root hupd hr, hx]⟩
  · by_cases hp₀ : h_p.IsPrefixOf h₀
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp₀
      obtain ⟨v_p', _, hupd_p'⟩ := State.update_append_inv hp vh hupd
      exact ⟨v_p', State.lookup_of_update hupd_p'⟩
    · have hdisj_p : h₀.Disjoint h_p :=
        ⟨fun h => hp₀ (hnotStrict h ▸ Hole.isPrefixOf_refl _), hp₀⟩
      exact ⟨v_p, by rw [State.lookup_of_update_disjoint hdisj_p hupd, hp]⟩

theorem State.lookupAll_swapVarHole {Ω : State} {x y : Var} {h_p : Hole} {hs : List Hole}
    {v_x v_p v : Val}
    (hne_xy : x ≠ y)
    (hroot_p : h_p.root = .id (.var y))
    (hx : Ω (.var x) = some v_x)
    (hp : Ω.lookup h_p = some v_p)
    (hnotStrict : ∀ h ∈ hs, h.IsPrefixOf h_p → h = h_p)
    (hlooks : Ω.lookupAll hs v) :
    (Ω.swapVarHole x h_p).lookupAll (hs.map (Hole.swapVar x h_p)) v := by
  intro h' hh'
  rw [List.mem_map] at hh'
  obtain ⟨h, hh, rfl⟩ := hh'
  rw [State.lookup_swapVarHole hne_xy hroot_p hx hp (hnotStrict h hh), hlooks h hh]

theorem State.updateAll_swapVarHole {Ω Ω' : State} {x y : Var} {h_p : Hole} {hs : List Hole}
    {v_x v_p w : Val}
    (hne_xy : x ≠ y)
    (hroot_p : h_p.root = .id (.var y))
    (hx : Ω (.var x) = some v_x)
    (hp : Ω.lookup h_p = some v_p)
    (hnotStrict : ∀ h ∈ hs, h.IsPrefixOf h_p → h = h_p)
    (hupds : Ω.updateAll hs w = some Ω') :
    (Ω.swapVarHole x h_p).updateAll (hs.map (Hole.swapVar x h_p)) w =
      some (Ω'.swapVarHole x h_p) := by
  induction hs generalizing Ω v_x v_p with
  | nil =>
    simp [State.updateAll] at hupds ⊢
    subst hupds; rfl
  | cons h hs ih =>
    simp only [List.map_cons, State.updateAll] at hupds ⊢
    cases hupd₁ : Ω.update h w with
    | none => simp [hupd₁] at hupds
    | some Ω₁ =>
      simp only [hupd₁] at hupds
      have hns_h := hnotStrict h (.head hs)
      rw [State.update_swapVarHole hne_xy hroot_p hx hp hns_h hupd₁]
      obtain ⟨⟨v_x₁, hx₁⟩, ⟨v_p₁, hp₁⟩⟩ :=
        State.var_and_lookup_isSome_of_update_notStrict hx hp hns_h hupd₁
      exact ih hx₁ hp₁ (fun h' hh' => hnotStrict h' (.tail h hh')) hupds

theorem State.reborrowMutBorrow_swapVarHole_of_strictPrefix {Ω Ω₁ : State} {x y : Var}
    {h_p h₀ : Hole} {ℓ₀ ℓ₁ : Loan} {v₀ v_x v_p : Val}
    (hne_xy : x ≠ y)
    (hroot_p : h_p.root = .id (.var y))
    (hx : Ω (.var x) = some v_x)
    (hp : Ω.lookup h_p = some v_p)
    (hsize_xp : v_x.sizeof = v_p.sizeof)
    (hlook₀ : Ω.lookup h₀ = some (.borrowMut ℓ₀ v₀))
    (hupd₀ : Ω.update h₀ (.borrowMut ℓ₁ v₀) = some Ω₁)
    (hp₀ : h₀.IsPrefixOf h_p)
    (hne₀ : h₀ ≠ h_p) :
    ∃ v₀',
      v₀'.sizeof = v₀.sizeof ∧
      (Ω.swapVarHole x h_p).lookup h₀ = some (.borrowMut ℓ₀ v₀') ∧
      (Ω.swapVarHole x h_p).update h₀ (.borrowMut ℓ₁ v₀') = some (Ω₁.swapVarHole x h_p) := by
  obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp₀
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
  · exact False.elim (hne₀ rfl)
  · rw [Hole.append_prepend] at hp hroot_p ⊢
    have hstep_eq : δ = .borrowMut := by
      by_cases hδ : δ = .borrowMut
      · exact hδ
      · have hnone : Ω.lookup (h₀.step δ) = none := by
          cases δ <;> simp_all [State.lookup]
        rw [State.lookup_append_none hnone vh'] at hp
        contradiction
    subst hstep_eq
    have hlook_step : Ω.lookup (h₀.step .borrowMut) = some v₀ := by
      simp [State.lookup, hlook₀]
    have hval_look : v₀.lookup vh' = some v_p := by
      rw [← State.lookup_append hlook_step vh']
      exact hp
    obtain ⟨v₀', hval_upd, _⟩ := Val.update_lookup_self v₀ vh' hval_look v_x
    have hsize_v₀' : v₀'.sizeof = v₀.sizeof :=
      Val.update_sizeof_eq hval_look hval_upd hsize_xp
    obtain ⟨Ω_mid, hupd_mid, hlook_mid⟩ := State.update_lookup_self hlook₀ (.borrowMut ℓ₀ v₀')
    have hupd_p : Ω.update ((h₀.step .borrowMut).append vh') v_x = some Ω_mid := by
      rw [State.update_append hlook_step vh' hval_upd]
      simp [State.update, hlook₀, hupd_mid]
    have hlook₁ : Ω₁.lookup h₀ = some (.borrowMut ℓ₁ v₀) := State.lookup_of_update hupd₀
    have hlook₁_step : Ω₁.lookup (h₀.step .borrowMut) = some v₀ := by
      simp [State.lookup, hlook₁]
    have hp₁ : Ω₁.lookup ((h₀.step .borrowMut).append vh') = some v_p := by
      rw [State.lookup_append hlook₁_step vh', hval_look]
    have hroot₀ : h₀.root = .id (.var y) := by
      simpa [Hole.root] using hroot_p
    have hne_root₀ : h₀.root ≠ .id (.var x) := by
      rw [hroot₀]; intro h; exact hne_xy (Ident.var.inj (HoleRoot.id.inj h)).symm
    have hx₁ : Ω₁ (.var x) = some v_x := by
      rw [State.update_apply_ne_root hupd₀ hne_root₀, hx]
    obtain ⟨Ω₁_mid, hupd₁_mid, _⟩ := State.update_lookup_self hlook₀ (.borrowMut ℓ₁ v₀')
    have hupd₁_p : Ω₁.update ((h₀.step .borrowMut).append vh') v_x = some Ω₁_mid := by
      rw [State.update_append hlook₁_step vh' hval_upd]
      simp [State.update, hlook₁, State.update_idem hupd₀, hupd₁_mid]
    rw [State.swapVarHole_eq_of_update hroot_p hx hp hupd_p,
        State.swapVarHole_eq_of_update hroot_p hx₁ hp₁ hupd₁_p]
    refine ⟨v₀', hsize_v₀', ?_, ?_⟩
    · rw [State.lookup_set_ne_root Ω_mid v_p hne_root₀, hlook_mid]
    · rw [State.update_set_ne_root Ω_mid v_p (.borrowMut ℓ₁ v₀') hne_root₀,
          State.update_idem hupd_mid (.borrowMut ℓ₁ v₀'), hupd₁_mid]
      rfl

theorem State.containsLoan_of_lookup_not_insideAbs {Ω : State} {h : Hole} {u : Val} {ℓ : Loan}
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω.lookup h = some u)
    (hcon : u.containsLoan ℓ = Bool.true) :
    Ω.containsLoan ℓ := by
  induction h generalizing u with
  | id i => exact Or.inl ⟨i, u, hlook, hcon⟩
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h₀ δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [State.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals
      rename_i hmatch; cases hlook
      exact ih hnotAbs hmatch (by simp [Val.containsLoan, hcon])

theorem State.containsLoan_of_update_not_insideAbs {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
    (hnotAbs : h.insideAbs = Bool.false)
    (hupd : Ω.update h w = some Ω')
    (hcon : Ω'.containsLoan ℓ) :
    Ω.containsLoan ℓ ∨ w.containsLoan ℓ = Bool.true := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    rcases hcon with ⟨id', u, hlook, hcon_u⟩ | ⟨A, hA, hcon_A⟩
    · simp only [State.set_apply] at hlook
      split at hlook
      · cases hlook; exact Or.inr hcon_u
      · exact Or.inl (Or.inl ⟨id', u, hlook, hcon_u⟩)
    · exact Or.inl (Or.inr ⟨A, hA, hcon_A⟩)
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h₀ δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    · rename_i v₀ v₁ hmatch
      rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · simp only [Val.containsLoan, Bool.or_eq_true] at hcon_w
        rcases hcon_w with h₁ | h₂
        · exact Or.inr h₁
        · exact Or.inl (State.containsLoan_of_lookup_not_insideAbs hnotAbs hmatch
            (by simp [Val.containsLoan, h₂]))
    · rename_i v₀ v₁ hmatch
      rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · simp only [Val.containsLoan, Bool.or_eq_true] at hcon_w
        rcases hcon_w with h₁ | h₂
        · exact Or.inl (State.containsLoan_of_lookup_not_insideAbs hnotAbs hmatch
            (by simp [Val.containsLoan, h₁]))
        · exact Or.inr h₂
    · rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · exact Or.inr hcon_w
    · rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · exact Or.inr hcon_w
    · rename_i ℓ' v₀ hmatch
      rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · simp only [Val.containsLoan, Bool.or_eq_true] at hcon_w
        rcases hcon_w with h₁ | h₂
        · exact Or.inl (State.containsLoan_of_lookup_not_insideAbs hnotAbs hmatch
            (by simp [Val.containsLoan, h₁]))
        · exact Or.inr h₂
    · rename_i ℓ' v₀ hmatch
      rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · simp only [Val.containsLoan, Bool.or_eq_true] at hcon_w
        rcases hcon_w with h₁ | h₂
        · exact Or.inl (State.containsLoan_of_lookup_not_insideAbs hnotAbs hmatch
            (by simp [Val.containsLoan, h₁]))
        · exact Or.inr h₂

theorem State.FreshLoan.swapVarHole {Ω : State} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) (x : Var) {h_p : Hole} {id_p : Ident}
    (hroot_p : h_p.root = .id id_p) :
    (Ω.swapVarHole x h_p).FreshLoan ℓ := by
  have hnotAbs : h_p.insideAbs = Bool.false := Hole.insideAbs_eq_false_of_root_id hroot_p
  rw [State.swapVarHole_eq_of_root_id x hroot_p Ω]
  cases hx : Ω (.var x) with
  | none => exact hfresh
  | some v =>
    cases hp : Ω.lookup h_p with
    | none => exact hfresh
    | some v_p =>
      simp only [Option.bind_some]
      cases hupd : Ω.update h_p v with
      | none => exact hfresh
      | some Ω_mid =>
        simp only [Option.map_some, Option.getD_some]
        intro hcon
        rcases State.containsLoan_of_update_not_insideAbs (h := .id (.var x)) rfl rfl hcon with hcon_mid | hcon_vp
        · rcases State.containsLoan_of_update_not_insideAbs hnotAbs hupd hcon_mid with hcon_Ω | hcon_v
          · exact hfresh hcon_Ω
          · exact hfresh (Or.inl ⟨.var x, v, hx, hcon_v⟩)
        · exact hfresh (State.containsLoan_of_lookup_not_insideAbs hnotAbs hp hcon_vp)

theorem State.containsSym_of_lookup_not_insideAbs {Ω : State} {h : Hole} {u : Val} {σ : SymId}
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω.lookup h = some u)
    (hcon : u.containsSym σ = Bool.true) :
    Ω.containsSym σ := by
  induction h generalizing u with
  | id i => exact Or.inl ⟨i, u, hlook, hcon⟩
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h₀ δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [State.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals
      rename_i hmatch; cases hlook
      exact ih hnotAbs hmatch (by simp [Val.containsSym, hcon])

theorem State.containsSym_of_update_not_insideAbs {Ω Ω' : State} {h : Hole} {w : Val} {σ : SymId}
    (hnotAbs : h.insideAbs = Bool.false)
    (hupd : Ω.update h w = some Ω')
    (hcon : Ω'.containsSym σ) :
    Ω.containsSym σ ∨ w.containsSym σ = Bool.true := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    rcases hcon with ⟨id', u, hlook, hcon_u⟩ | ⟨A, hA, hcon_A⟩
    · simp only [State.set_apply] at hlook
      split at hlook
      · cases hlook; exact Or.inr hcon_u
      · exact Or.inl (Or.inl ⟨id', u, hlook, hcon_u⟩)
    · exact Or.inl (Or.inr ⟨A, hA, hcon_A⟩)
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h₀ δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    · rename_i v₀ v₁ hmatch
      rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · simp only [Val.containsSym, Bool.or_eq_true] at hcon_w
        rcases hcon_w with h₁ | h₂
        · exact Or.inr h₁
        · exact Or.inl (State.containsSym_of_lookup_not_insideAbs hnotAbs hmatch
            (by simp [Val.containsSym, h₂]))
    · rename_i v₀ v₁ hmatch
      rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · simp only [Val.containsSym, Bool.or_eq_true] at hcon_w
        rcases hcon_w with h₁ | h₂
        · exact Or.inl (State.containsSym_of_lookup_not_insideAbs hnotAbs hmatch
            (by simp [Val.containsSym, h₁]))
        · exact Or.inr h₂
    · rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · exact Or.inr hcon_w
    · rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · exact Or.inr hcon_w
    · rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · exact Or.inr hcon_w
    · rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · exact Or.inr hcon_w

theorem State.FreshSym.swapVarHole {Ω : State} {σ : SymId}
    (hfresh : Ω.FreshSym σ) (x : Var) {h_p : Hole} {id_p : Ident}
    (hroot_p : h_p.root = .id id_p) :
    (Ω.swapVarHole x h_p).FreshSym σ := by
  have hnotAbs : h_p.insideAbs = Bool.false := Hole.insideAbs_eq_false_of_root_id hroot_p
  rw [State.swapVarHole_eq_of_root_id x hroot_p Ω]
  cases hx : Ω (.var x) with
  | none => exact hfresh
  | some v =>
    cases hp : Ω.lookup h_p with
    | none => exact hfresh
    | some v_p =>
      simp only [Option.bind_some]
      cases hupd : Ω.update h_p v with
      | none => exact hfresh
      | some Ω_mid =>
        simp only [Option.map_some, Option.getD_some]
        intro hcon
        rcases State.containsSym_of_update_not_insideAbs (h := .id (.var x)) rfl rfl hcon with hcon_mid | hcon_vp
        · rcases State.containsSym_of_update_not_insideAbs hnotAbs hupd hcon_mid with hcon_Ω | hcon_v
          · exact hfresh hcon_Ω
          · exact hfresh (Or.inl ⟨.var x, v, hx, hcon_v⟩)
        · exact hfresh (State.containsSym_of_lookup_not_insideAbs hnotAbs hp hcon_vp)

theorem State.containsBorrowShrRes_of_lookup_not_insideAbs {Ω : State} {h : Hole} {u : Val} {ℓ : Loan}
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω.lookup h = some u)
    (hcon : u.containsBorrowShrRes ℓ = Bool.true) :
    Ω.containsBorrowShrRes ℓ := by
  induction h generalizing u with
  | id i => exact Or.inl ⟨i, u, hlook, hcon⟩
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h₀ δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [State.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals
      rename_i hmatch; cases hlook
      exact ih hnotAbs hmatch (by simp [Val.containsBorrowShrRes, hcon])

theorem State.containsBorrowShrRes_of_update_not_insideAbs {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
    (hnotAbs : h.insideAbs = Bool.false)
    (hupd : Ω.update h w = some Ω')
    (hcon : Ω'.containsBorrowShrRes ℓ) :
    Ω.containsBorrowShrRes ℓ ∨ w.containsBorrowShrRes ℓ = Bool.true := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    rcases hcon with ⟨id', u, hlook, hcon_u⟩ | ⟨A, hA, hcon_A⟩
    · simp only [State.set_apply] at hlook
      split at hlook
      · cases hlook; exact Or.inr hcon_u
      · exact Or.inl (Or.inl ⟨id', u, hlook, hcon_u⟩)
    · exact Or.inl (Or.inr ⟨A, hA, hcon_A⟩)
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h₀ δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    · rename_i v₀ v₁ hmatch
      rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hcon_w
        rcases hcon_w with h₁ | h₂
        · exact Or.inr h₁
        · exact Or.inl (State.containsBorrowShrRes_of_lookup_not_insideAbs hnotAbs hmatch
            (by simp [Val.containsBorrowShrRes, h₂]))
    · rename_i v₀ v₁ hmatch
      rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hcon_w
        rcases hcon_w with h₁ | h₂
        · exact Or.inl (State.containsBorrowShrRes_of_lookup_not_insideAbs hnotAbs hmatch
            (by simp [Val.containsBorrowShrRes, h₁]))
        · exact Or.inr h₂
    · rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · exact Or.inr hcon_w
    · rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · exact Or.inr hcon_w
    · rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · exact Or.inr hcon_w
    · rcases ih hnotAbs hupd hcon with hcon_Ω | hcon_w
      · exact Or.inl hcon_Ω
      · exact Or.inr hcon_w

theorem State.not_containsBorrowShrRes_swapVarHole {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsBorrowShrRes ℓ) (x : Var) {h_p : Hole} {id_p : Ident}
    (hroot_p : h_p.root = .id id_p) :
    ¬ (Ω.swapVarHole x h_p).containsBorrowShrRes ℓ := by
  have hnotAbs : h_p.insideAbs = Bool.false := Hole.insideAbs_eq_false_of_root_id hroot_p
  rw [State.swapVarHole_eq_of_root_id x hroot_p Ω]
  cases hx : Ω (.var x) with
  | none => exact hno
  | some v =>
    cases hp : Ω.lookup h_p with
    | none => exact hno
    | some v_p =>
      simp only [Option.bind_some]
      cases hupd : Ω.update h_p v with
      | none => exact hno
      | some Ω_mid =>
        simp only [Option.map_some, Option.getD_some]
        intro hcon
        rcases State.containsBorrowShrRes_of_update_not_insideAbs (h := .id (.var x)) rfl rfl hcon with hcon_mid | hcon_vp
        · rcases State.containsBorrowShrRes_of_update_not_insideAbs hnotAbs hupd hcon_mid with hcon_Ω | hcon_v
          · exact hno hcon_Ω
          · exact hno (Or.inl ⟨.var x, v, hx, hcon_v⟩)
        · exact hno (State.containsBorrowShrRes_of_lookup_not_insideAbs hnotAbs hp hcon_vp)

theorem StateRel.var_and_lookup_of_right {Ω_l Ω_r : State} (hrel : StateRel Ω_l Ω_r)
    {x y : Var} {h_p : Hole} {v_x_r v_p_r : Val}
    (hroot_p : h_p.root = .id (.var y))
    (hnotShr_p : h_p.insideSharedValue = Bool.false)
    (hx_r : Ω_r (.var x) = some v_x_r)
    (hp_r : Ω_r.lookup h_p = some v_p_r)
    (hsize_r : v_x_r.sizeof = v_p_r.sizeof) :
    ∃ v_x_l v_p_l,
      Ω_l (.var x) = some v_x_l ∧
      Ω_l.lookup h_p = some v_p_l ∧
      v_x_l.sizeof = v_p_l.sizeof := by
  obtain ⟨v_x_l, hx_l, href_x⟩ :=
    hrel.lookup_refinesAtHole (h := .id (.var x)) (x := x) rfl rfl hx_r
  obtain ⟨v_p_l, hp_l, href_p⟩ :=
    hrel.lookup_refinesAtHole hroot_p hnotShr_p hp_r
  exact ⟨v_x_l, v_p_l, hx_l, hp_l, (href_x.1.trans hsize_r).trans href_p.1.symm⟩

/-- `State.swapVarHole` preserves `StateRel` whenever `x ≠ y`, `h_p.root = .id (.var y)`,
    `h_p.insideSharedValue = Bool.false`, and `.var x` and `h_p` hold equal-sized values in `Ω_r`. -/
theorem StateRel.swapVarHole {Ω_l Ω_r : State} (hrel : StateRel Ω_l Ω_r)
    {x y : Var} {h_p : Hole} {v_x_r v_p_r : Val}
    (hne_xy : x ≠ y)
    (hroot_p : h_p.root = .id (.var y))
    (hnotShr_p : h_p.insideSharedValue = Bool.false)
    (hx_r : Ω_r (.var x) = some v_x_r)
    (hp_r : Ω_r.lookup h_p = some v_p_r)
    (hsize_r : v_x_r.sizeof = v_p_r.sizeof) :
    StateRel (Ω_l.swapVarHole x h_p) (Ω_r.swapVarHole x h_p) := by
  induction hrel generalizing v_x_r v_p_r with
  | refl Ω =>
    exact StateRel.refl (Ω.swapVarHole x h_p)
  | @trans Ω_a Ω_mid Ω_b h₁ h₂ ih₁ ih₂ =>
    obtain ⟨v_x_mid, v_p_mid, hx_mid, hp_mid, hsize_mid⟩ :=
      h₂.var_and_lookup_of_right hroot_p hnotShr_p hx_r hp_r hsize_r
    exact StateRel.trans (ih₁ hx_mid hp_mid hsize_mid) (ih₂ hx_r hp_r hsize_r)
  | @toSymbolic Ω_l Ω_r h₀ v σ τ hlook hplain hfresh hupd hsize =>
    obtain ⟨v_x_l, v_p_l, hx_l, hp_l, _⟩ :=
      (StateRel.toSymbolic hlook hplain hfresh hupd hsize).var_and_lookup_of_right
        hroot_p hnotShr_p hx_r hp_r hsize_r
    have hnotStrict : h₀.IsPrefixOf h_p → h₀ = h_p :=
      Hole.eq_of_isPrefixOf_of_atomic_or_loanShr hnotShr_p
        (State.lookup_of_update hupd) hp_r (Or.inl (Val.isAtomic_sym σ τ))
    have hlook' : (Ω_l.swapVarHole x h_p).lookup (Hole.swapVar x h_p h₀) = some v := by
      rw [State.lookup_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict, hlook]
    have hupd' := State.update_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict hupd
    exact StateRel.toSymbolic hlook' hplain (hfresh.swapVarHole x hroot_p) hupd' hsize
  | @moveValue Ω_l Ω₁ h₀ v u₀ τ hlook hnoOuter hnotInShr hnotInAbs hupd hfresh hsize =>
    obtain ⟨v_x_l, v_p_l, hx_l, hp_l, _⟩ :=
      (StateRel.moveValue hlook hnoOuter hnotInShr hnotInAbs hupd hfresh hsize).var_and_lookup_of_right
        hroot_p hnotShr_p hx_r hp_r hsize_r
    have hp₁ : Ω₁.lookup h_p = some v_p_r := by
      have hne_pu : h_p.root ≠ .id (.unnamed u₀) := by
        rw [hroot_p]; intro h; exact Ident.noConfusion (HoleRoot.id.inj h)
      rw [← State.lookup_set_ne_root Ω₁ v hne_pu, hp_r]
    have hnotStrict : h₀.IsPrefixOf h_p → h₀ = h_p :=
      Hole.eq_of_isPrefixOf_of_atomic_or_loanShr hnotShr_p
        (State.lookup_of_update hupd) hp₁ (Or.inl Val.isAtomic_bot)
    have hlook' : (Ω_l.swapVarHole x h_p).lookup (Hole.swapVar x h_p h₀) = some v := by
      rw [State.lookup_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict, hlook]
    have hupd' := State.update_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict hupd
    have hfresh' : (Ω₁.swapVarHole x h_p) (.unnamed u₀) = none := by
      rw [State.swapVarHole_apply_unnamed x hroot_p Ω₁ u₀, hfresh]
    rw [State.swapVarHole_set_unnamed x hroot_p Ω₁ u₀ v]
    exact StateRel.moveValue hlook' hnoOuter
      (by rw [Hole.insideSharedValue_swapVar x hnotShr_p, hnotInShr])
      (by rw [Hole.insideAbs_swapVar x hroot_p, hnotInAbs])
      hupd' hfresh' hsize
  | @toAbs Ω_l u₀ v As hlook htoAbs hnodup hfresh =>
    have hlook' : (Ω_l.swapVarHole x h_p) (.unnamed u₀) = some v := by
      rw [State.swapVarHole_apply_unnamed x hroot_p Ω_l u₀, hlook]
    rw [State.swapVarHole_pushAbsList, State.swapVarHole_erase_unnamed x hroot_p]
    exact StateRel.toAbs hlook' htoAbs hnodup (fun A hA => (hfresh A hA).swapVarHole x h_p)
  | @mergeAbs Ω_l A₀ A₁ A hA₀ hA₁ hne hmerge =>
    rw [State.swapVarHole_pushAbs, State.swapVarHole_removeAbs, State.swapVarHole_removeAbs]
    exact StateRel.mergeAbs (by simpa using hA₀) (by simpa using hA₁) hne hmerge
  | @clearAbs Ω_l A hA hempty =>
    rw [State.swapVarHole_removeAbs]
    exact StateRel.clearAbs (by simpa using hA) hempty
  | @freshMutLoan Ω_l Ω₁ h₀ v ℓ τ u₀ hlook hfreshLoan hupd hfreshAnon hsize =>
    obtain ⟨v_x_l, v_p_l, hx_l, hp_l, _⟩ :=
      (StateRel.freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize).var_and_lookup_of_right
        hroot_p hnotShr_p hx_r hp_r hsize_r
    have hp₁ : Ω₁.lookup h_p = some v_p_r := by
      have hne_pu : h_p.root ≠ .id (.unnamed u₀) := by
        rw [hroot_p]; intro h; exact Ident.noConfusion (HoleRoot.id.inj h)
      rw [← State.lookup_set_ne_root Ω₁ (.borrowMut ℓ v) hne_pu, hp_r]
    have hnotStrict : h₀.IsPrefixOf h_p → h₀ = h_p :=
      Hole.eq_of_isPrefixOf_of_atomic_or_loanShr hnotShr_p
        (State.lookup_of_update hupd) hp₁ (Or.inl (Val.isAtomic_loanMut ℓ))
    have hlook' : (Ω_l.swapVarHole x h_p).lookup (Hole.swapVar x h_p h₀) = some v := by
      rw [State.lookup_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict, hlook]
    have hupd' := State.update_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict hupd
    have hfresh' : (Ω₁.swapVarHole x h_p) (.unnamed u₀) = none := by
      rw [State.swapVarHole_apply_unnamed x hroot_p Ω₁ u₀, hfreshAnon]
    rw [State.swapVarHole_set_unnamed x hroot_p Ω₁ u₀ (.borrowMut ℓ v)]
    exact StateRel.freshMutLoan hlook' (hfreshLoan.swapVarHole x hroot_p) hupd' hfresh' hsize
  | @freshSharedLoan Ω_l Ω_r h₀ v ℓ hlook hfreshLoan hupd =>
    obtain ⟨v_x_l, v_p_l, hx_l, hp_l, _⟩ :=
      (StateRel.freshSharedLoan hlook hfreshLoan hupd).var_and_lookup_of_right
        hroot_p hnotShr_p hx_r hp_r hsize_r
    have hnotStrict : h₀.IsPrefixOf h_p → h₀ = h_p :=
      Hole.eq_of_isPrefixOf_of_atomic_or_loanShr hnotShr_p
        (State.lookup_of_update hupd) hp_r (Or.inr ⟨ℓ, v, rfl⟩)
    have hlook' : (Ω_l.swapVarHole x h_p).lookup (Hole.swapVar x h_p h₀) = some v := by
      rw [State.lookup_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict, hlook]
    have hupd' := State.update_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict hupd
    exact StateRel.freshSharedLoan hlook' (hfreshLoan.swapVarHole x hroot_p) hupd'
  | @reborrowMutBorrow Ω_l Ω₁ h₀ ℓ₀ ℓ₁ v τ u₀ hlook hfreshLoan hupd hfreshAnon hsize =>
    obtain ⟨v_x_l, v_p_l, hx_l, hp_l, hsize_l⟩ :=
      (StateRel.reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize).var_and_lookup_of_right
        hroot_p hnotShr_p hx_r hp_r hsize_r
    have hfresh' : (Ω₁.swapVarHole x h_p) (.unnamed u₀) = none := by
      rw [State.swapVarHole_apply_unnamed x hroot_p Ω₁ u₀, hfreshAnon]
    rw [State.swapVarHole_set_unnamed x hroot_p Ω₁ u₀ (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))]
    by_cases hstrict : h₀.IsPrefixOf h_p ∧ h₀ ≠ h_p
    · obtain ⟨v', hsize_v', hlook', hupd'⟩ :=
        State.reborrowMutBorrow_swapVarHole_of_strictPrefix
          hne_xy hroot_p hx_l hp_l hsize_l hlook hupd hstrict.1 hstrict.2
      exact StateRel.reborrowMutBorrow hlook' (hfreshLoan.swapVarHole x hroot_p)
        hupd' hfresh' (hsize_v'.trans hsize)
    · have hnotStrict : h₀.IsPrefixOf h_p → h₀ = h_p := by
        intro hp₀
        by_cases hne₀ : h₀ = h_p
        · exact hne₀
        · exact False.elim (hstrict ⟨hp₀, hne₀⟩)
      have hlook' : (Ω_l.swapVarHole x h_p).lookup (Hole.swapVar x h_p h₀) = some (.borrowMut ℓ₀ v) := by
        rw [State.lookup_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict, hlook]
      have hupd' := State.update_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict hupd
      exact StateRel.reborrowMutBorrow hlook' (hfreshLoan.swapVarHole x hroot_p)
        hupd' hfresh' hsize
  | @freshSharedBorrow Ω_l h₀ ℓ v u₀ hlook hfreshAnon =>
    obtain ⟨v_x_l, v_p_l, hx_l, hp_l, _⟩ :=
      (StateRel.freshSharedBorrow hlook hfreshAnon).var_and_lookup_of_right
        hroot_p hnotShr_p hx_r hp_r hsize_r
    have hnotStrict : h₀.IsPrefixOf h_p → h₀ = h_p :=
      Hole.eq_of_isPrefixOf_of_atomic_or_loanShr hnotShr_p
        hlook hp_l (Or.inr ⟨ℓ, v, rfl⟩)
    have hlook' : (Ω_l.swapVarHole x h_p).lookup (Hole.swapVar x h_p h₀) = some (.loanShr ℓ v) := by
      rw [State.lookup_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict, hlook]
    have hfresh' : (Ω_l.swapVarHole x h_p) (.unnamed u₀) = none := by
      rw [State.swapVarHole_apply_unnamed x hroot_p Ω_l u₀, hfreshAnon]
    rw [State.swapVarHole_set_unnamed x hroot_p Ω_l u₀ (.borrowShr ℓ)]
    exact StateRel.freshSharedBorrow hlook' hfresh'
  | @reborrowSharedLoan Ω_l Ω₁ h_loan ℓ₀ ℓ₁ v σ τ absId regions hlook hplain hfreshLoan hfreshSym hfreshAbs hupd hsize =>
    obtain ⟨v_x_l, v_p_l, hx_l, hp_l, _⟩ :=
      (StateRel.reborrowSharedLoan hlook hplain hfreshLoan hfreshSym hfreshAbs hupd hsize).var_and_lookup_of_right
        hroot_p hnotShr_p hx_r hp_r hsize_r
    have hnotStrict : h_loan.IsPrefixOf h_p → h_loan = h_p :=
      Hole.eq_of_isPrefixOf_of_atomic_or_loanShr hnotShr_p
        hlook hp_l (Or.inr ⟨ℓ₀, v, rfl⟩)
    have hlook' : (Ω_l.swapVarHole x h_p).lookup (Hole.swapVar x h_p h_loan) = some (.loanShr ℓ₀ v) := by
      rw [State.lookup_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict, hlook]
    have hupd' := State.update_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict hupd
    rw [State.swapVarHole_pushAbs, State.swapVarHole_substLoan x hroot_p]
    exact StateRel.reborrowSharedLoan hlook' hplain
      (hfreshLoan.swapVarHole x hroot_p)
      (hfreshSym.swapVarHole x hroot_p)
      (hfreshAbs.swapVarHole x h_p)
      hupd' hsize
  | @reborrowSharedLoanVec Ω_l Ω₁ Ω₂ h_loan hs_bor ℓ₀ ℓ₁ v σ τ absId regions hlook hplain hbors hfreshLoan hfreshSym hfreshAbs hupdLoan hupdBors hsize =>
    obtain ⟨v_x_l, v_p_l, hx_l, hp_l, _⟩ :=
      (StateRel.reborrowSharedLoanVec hlook hplain hbors hfreshLoan hfreshSym hfreshAbs hupdLoan hupdBors hsize).var_and_lookup_of_right
        hroot_p hnotShr_p hx_r hp_r hsize_r
    have hnotStrict_loan : h_loan.IsPrefixOf h_p → h_loan = h_p :=
      Hole.eq_of_isPrefixOf_of_atomic_or_loanShr hnotShr_p
        hlook hp_l (Or.inr ⟨ℓ₀, v, rfl⟩)
    have hnotStrict_bors : ∀ h ∈ hs_bor, h.IsPrefixOf h_p → h = h_p := by
      intro h hh
      exact Hole.eq_of_isPrefixOf_of_atomic_or_loanShr hnotShr_p
        (hbors h hh) hp_l (Or.inl (Val.isAtomic_borrowShr ℓ₀))
    have hlook' : (Ω_l.swapVarHole x h_p).lookup (Hole.swapVar x h_p h_loan) = some (.loanShr ℓ₀ v) := by
      rw [State.lookup_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict_loan, hlook]
    have hbors' := State.lookupAll_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict_bors hbors
    have hupdLoan' := State.update_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict_loan hupdLoan
    obtain ⟨⟨v_x₁, hx₁⟩, ⟨v_p₁, hp₁⟩⟩ :=
      State.var_and_lookup_isSome_of_update_notStrict hx_l hp_l hnotStrict_loan hupdLoan
    have hupdBors' := State.updateAll_swapVarHole hne_xy hroot_p hx₁ hp₁ hnotStrict_bors hupdBors
    rw [State.swapVarHole_pushAbs]
    exact StateRel.reborrowSharedLoanVec hlook' hplain hbors'
      (hfreshLoan.swapVarHole x hroot_p)
      (hfreshSym.swapVarHole x hroot_p)
      (hfreshAbs.swapVarHole x h_p)
      hupdLoan' hupdBors' hsize
  | @absEndSharedLoan Ω_l Ω_r h₀ ℓ v hinAbs hlook hnoBor hupd =>
    obtain ⟨v_x_l, v_p_l, hx_l, hp_l, _⟩ :=
      (StateRel.absEndSharedLoan hinAbs hlook hnoBor hupd).var_and_lookup_of_right
        hroot_p hnotShr_p hx_r hp_r hsize_r
    have hnotStrict : h₀.IsPrefixOf h_p → h₀ = h_p :=
      Hole.eq_of_isPrefixOf_of_atomic_or_loanShr hnotShr_p
        hlook hp_l (Or.inr ⟨ℓ, v, rfl⟩)
    have hlook' : (Ω_l.swapVarHole x h_p).lookup (Hole.swapVar x h_p h₀) = some (.loanShr ℓ v) := by
      rw [State.lookup_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict, hlook]
    have hupd' := State.update_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict hupd
    exact StateRel.absEndSharedLoan
      (by rw [Hole.insideAbs_swapVar x hroot_p, hinAbs])
      hlook' (State.not_containsBorrowShrRes_swapVarHole hnoBor x hroot_p) hupd'
  | @absEndDupSharedBorrow Ω_l A ℓ pre suf hA hvals =>
    rw [State.swapVarHole_updateAbsVals]
    exact StateRel.absEndDupSharedBorrow (by simpa using hA) hvals
  | @reborrowSharedBorrow Ω_l Ω₁ h_loan h_bor ℓ₀ ℓ₁ v σ τ absId regions hloan hplain hbor hfreshLoan hfreshSym hfreshAbs hupd hsize =>
    obtain ⟨v_x_l, v_p_l, hx_l, hp_l, _⟩ :=
      (StateRel.reborrowSharedBorrow hloan hplain hbor hfreshLoan hfreshSym hfreshAbs hupd hsize).var_and_lookup_of_right
        hroot_p hnotShr_p hx_r hp_r hsize_r
    have hnotStrict_loan : h_loan.IsPrefixOf h_p → h_loan = h_p :=
      Hole.eq_of_isPrefixOf_of_atomic_or_loanShr hnotShr_p
        hloan hp_l (Or.inr ⟨ℓ₀, v, rfl⟩)
    have hnotStrict_bor : h_bor.IsPrefixOf h_p → h_bor = h_p :=
      Hole.eq_of_isPrefixOf_of_atomic_or_loanShr hnotShr_p
        hbor hp_l (Or.inl (Val.isAtomic_borrowShr ℓ₀))
    have hloan' : (Ω_l.swapVarHole x h_p).lookup (Hole.swapVar x h_p h_loan) = some (.loanShr ℓ₀ v) := by
      rw [State.lookup_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict_loan, hloan]
    have hbor' : (Ω_l.swapVarHole x h_p).lookup (Hole.swapVar x h_p h_bor) = some (.borrowShr ℓ₀) := by
      rw [State.lookup_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict_bor, hbor]
    have hupd' := State.update_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict_bor hupd
    rw [State.swapVarHole_pushAbs]
    exact StateRel.reborrowSharedBorrow hloan' hplain hbor'
      (hfreshLoan.swapVarHole x hroot_p)
      (hfreshSym.swapVarHole x hroot_p)
      (hfreshAbs.swapVarHole x h_p)
      hupd' hsize
  | @reborrowSharedBorrowVec Ω_l Ω₁ h_loan hs_bor ℓ₀ ℓ₁ v σ τ absId regions hloan hplain hbors hfreshLoan hfreshSym hfreshAbs hupd hsize =>
    obtain ⟨v_x_l, v_p_l, hx_l, hp_l, _⟩ :=
      (StateRel.reborrowSharedBorrowVec hloan hplain hbors hfreshLoan hfreshSym hfreshAbs hupd hsize).var_and_lookup_of_right
        hroot_p hnotShr_p hx_r hp_r hsize_r
    have hnotStrict_loan : h_loan.IsPrefixOf h_p → h_loan = h_p :=
      Hole.eq_of_isPrefixOf_of_atomic_or_loanShr hnotShr_p
        hloan hp_l (Or.inr ⟨ℓ₀, v, rfl⟩)
    have hnotStrict_bors : ∀ h ∈ hs_bor, h.IsPrefixOf h_p → h = h_p := by
      intro h hh
      exact Hole.eq_of_isPrefixOf_of_atomic_or_loanShr hnotShr_p
        (hbors h hh) hp_l (Or.inl (Val.isAtomic_borrowShr ℓ₀))
    have hloan' : (Ω_l.swapVarHole x h_p).lookup (Hole.swapVar x h_p h_loan) = some (.loanShr ℓ₀ v) := by
      rw [State.lookup_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict_loan, hloan]
    have hbors' := State.lookupAll_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict_bors hbors
    have hupd' := State.updateAll_swapVarHole hne_xy hroot_p hx_l hp_l hnotStrict_bors hupd
    rw [State.swapVarHole_pushAbs]
    exact StateRel.reborrowSharedBorrowVec hloan' hplain hbors'
      (hfreshLoan.swapVarHole x hroot_p)
      (hfreshSym.swapVarHole x hroot_p)
      (hfreshAbs.swapVarHole x h_p)
      hupd' hsize
  | @absClearValue Ω_l A v pre suf hA hplain hvals =>
    rw [State.swapVarHole_updateAbsVals]
    exact StateRel.absClearValue (by simpa using hA) hplain hvals
  | @absDeconstructPair Ω_l A v₀ v₁ pre suf hA hvals =>
    rw [State.swapVarHole_updateAbsVals]
    exact StateRel.absDeconstructPair (by simpa using hA) hvals
  | @absDeconstructSum Ω_l A w v τ pre suf hA hw hvals =>
    rw [State.swapVarHole_updateAbsVals]
    exact StateRel.absDeconstructSum (by simpa using hA) hw hvals
  | @anonValue Ω_l u₀ v hfreshAnon hclear =>
    have hfresh' : (Ω_l.swapVarHole x h_p) (.unnamed u₀) = none := by
      rw [State.swapVarHole_apply_unnamed x hroot_p Ω_l u₀, hfreshAnon]
    rw [State.swapVarHole_set_unnamed x hroot_p Ω_l u₀ v]
    exact StateRel.anonValue hfresh' hclear
  | @absPerm Ω_l A vals' hA hperm =>
    rw [State.swapVarHole_updateAbsVals]
    exact StateRel.absPerm (by simpa using hA) hperm

theorem State.set_erase_self_of_some {Ω : State} {id : Ident} {v : Val}
    (h : Ω id = some v) :
    (Ω.erase id).set id v = Ω := by
  apply State.ext
  · intro id'
    simp only [State.set_apply, State.erase_apply]
    by_cases heq : id' == id
    · have e := eq_of_beq heq; subst e; simp [h]
    · simp [heq]
  · rfl

/-- Core helper for `AssignSwapVar.preserves_rel`, `AssignWrite.preserves_rel`, and `PopReturn.preserves_rel`:
    given `StateRel Ω_in_l Ω_in_r` where `Ω_in_r = Ω₁_r.set (.var x) v_r` with `Ω₁_r (.var x) = none`,
    `ResolvePlace Ω₁_r .mut p h`, `Ω₁_r.lookup h = some v_p_r`, `v_p_r.canOverwriteInAssign = true`,
    and `Ω₁_r.update h v_r = some Ω₂_r`, constructs the corresponding `v_p_l` and `Ω₂_l` for
    `Ω₁_l := Ω_in_l.erase (.var x)` such that `StateRel (Ω₂_l.set (.var x) v_p_l) (Ω₂_r.set (.var x) v_p_r)`. -/
theorem AssignSwapVar.preserves_rel_aux {Ω_in_l Ω₁_r Ω₂_r : State} {x : Var} {p : Place} {h : Hole}
    {v_r v_p_r : Val}
    (hrel : StateRel Ω_in_l (Ω₁_r.set (.var x) v_r))
    (hx_r : Ω₁_r (.var x) = none)
    (hres_r : ResolvePlace Ω₁_r .mut p h)
    (hlook_r : Ω₁_r.lookup h = some v_p_r)
    (hoverwrite_r : v_p_r.canOverwriteInAssign = Bool.true)
    (hupd_r : Ω₁_r.update h v_r = some Ω₂_r)
    (hsize_p_r : v_p_r.sizeof = p.ty.sizeof)
    (hsize_v_r : v_r.sizeof = p.ty.sizeof) :
    ∃ v_l v_p_l Ω₂_l,
      Ω_in_l (.var x) = some v_l ∧
      Ω_in_l = (Ω_in_l.erase (.var x)).set (.var x) v_l ∧
      (Ω_in_l.erase (.var x)) (.var x) = none ∧
      ResolvePlace (Ω_in_l.erase (.var x)) .mut p h ∧
      (Ω_in_l.erase (.var x)).lookup h = some v_p_l ∧
      v_p_l.canOverwriteInAssign = Bool.true ∧
      (Ω_in_l.erase (.var x)).update h v_l = some Ω₂_l ∧
      Ω₂_l (.var x) = none ∧
      Ω₂_r (.var x) = none ∧
      v_p_l.sizeof = p.ty.sizeof ∧
      v_l.sizeof = p.ty.sizeof ∧
      v_p_r.hasOuterLoan = Bool.false ∧
      StateRel (Ω₂_l.set (.var x) v_p_l) (Ω₂_r.set (.var x) v_p_r) := by
  have hk : (Cap.mut : Cap) ≠ .imm := by decide
  obtain ⟨hroot_p, _, hnotShr_p, _, _⟩ := ResolvePlace.root_and_flags_of_ne_imm hres_r hk
  have hne_xp : x ≠ p.rootVar := by
    intro heq
    subst heq
    obtain ⟨v₀, hv₀⟩ := State.lookup_root_isSome hlook_r
    rw [hroot_p] at hv₀
    simp [Hole.ofRoot, State.lookup, hx_r] at hv₀
  have hne_id_xp : Ident.var x ≠ .var p.rootVar := fun h => hne_xp (Ident.var.inj h)
  have hne_root_xp : h.root ≠ .id (.var x) := by
    rw [hroot_p]; intro h; exact hne_xp (Ident.var.inj (HoleRoot.id.inj h)).symm
  have hx_in_r : (Ω₁_r.set (.var x) v_r) (.var x) = some v_r :=
    State.set_self Ω₁_r (.var x) v_r
  have hp_in_r : (Ω₁_r.set (.var x) v_r).lookup h = some v_p_r := by
    rw [State.lookup_set_ne_root Ω₁_r v_r hne_root_xp, hlook_r]
  have hres_in_r : ResolvePlace (Ω₁_r.set (.var x) v_r) .mut p h :=
    (ResolvePlace.of_set_ne_rootVar hne_id_xp v_r hk).mpr hres_r
  have hres_in_l : ResolvePlace Ω_in_l .mut p h :=
    ResolvePlace.of_stateRel_ne_imm hrel hk hres_in_r
  have hres_l : ResolvePlace (Ω_in_l.erase (.var x)) .mut p h :=
    (ResolvePlace.of_erase_ne_rootVar hne_id_xp hk).mpr hres_in_l
  obtain ⟨v_l, hx_in_l, href_v⟩ :=
    hrel.lookup_refinesAtHole (h := .id (.var x)) (x := x) rfl rfl hx_in_r
  obtain ⟨v_p_l, hp_in_l, href_p⟩ :=
    hrel.lookup_refinesAtHole hroot_p hnotShr_p hp_in_r
  have hlook_l : (Ω_in_l.erase (.var x)).lookup h = some v_p_l := by
    rw [State.lookup_erase_ne_root Ω_in_l hne_root_xp, hp_in_l]
  have hnoOuter_r : v_p_r.hasOuterLoan = Bool.false := by
    simpa [Val.canOverwriteInAssign] using hoverwrite_r
  have hnoOuter_l : v_p_l.hasOuterLoan = Bool.false := href_p.2.1 hnoOuter_r
  have hoverwrite_l : v_p_l.canOverwriteInAssign = Bool.true := by
    simpa [Val.canOverwriteInAssign] using hnoOuter_l
  have hsize_p_l : v_p_l.sizeof = p.ty.sizeof := href_p.1.trans hsize_p_r
  have hsize_v_l : v_l.sizeof = p.ty.sizeof := href_v.1.trans hsize_v_r
  obtain ⟨Ω₂_l, hupd_l, _⟩ := State.update_lookup_self hlook_l v_l
  have hx₂_l : Ω₂_l (.var x) = none := by
    rw [State.update_apply_ne_root hupd_l hne_root_xp, State.erase_self]
  have hx₂_r : Ω₂_r (.var x) = none := by
    rw [State.update_apply_ne_root hupd_r hne_root_xp, hx_r]
  have hupd_in_r : (Ω₁_r.set (.var x) v_r).update h v_r = some (Ω₂_r.set (.var x) v_r) := by
    rw [State.update_set_ne_root Ω₁_r v_r v_r hne_root_xp, hupd_r]; rfl
  have hswap_r : (Ω₁_r.set (.var x) v_r).swapVarHole x h = Ω₂_r.set (.var x) v_p_r := by
    rw [State.swapVarHole_eq_of_update hroot_p hx_in_r hp_in_r hupd_in_r, State.set_set_self]
  have hupd_in_l : Ω_in_l.update h v_l = some (Ω₂_l.set (.var x) v_l) := by
    have heq_in_l := (State.set_erase_self_of_some hx_in_l).symm
    conv => lhs; rw [heq_in_l]
    rw [State.update_set_ne_root (Ω_in_l.erase (.var x)) v_l v_l hne_root_xp, hupd_l]
    rfl
  have hswap_l : Ω_in_l.swapVarHole x h = Ω₂_l.set (.var x) v_p_l := by
    rw [State.swapVarHole_eq_of_update hroot_p hx_in_l hp_in_l hupd_in_l, State.set_set_self]
  have hrel_swap :=
    hrel.swapVarHole hne_xp hroot_p hnotShr_p hx_in_r hp_in_r (hsize_v_r.trans hsize_p_r.symm)
  rw [hswap_l, hswap_r] at hrel_swap
  exact ⟨v_l, v_p_l, Ω₂_l, hx_in_l, (State.set_erase_self_of_some hx_in_l).symm,
    State.erase_self Ω_in_l (.var x), hres_l, hlook_l, hoverwrite_l, hupd_l,
    hx₂_l, hx₂_r, hsize_p_l, hsize_v_l, hnoOuter_r, hrel_swap⟩

/-- `AssignSwapVar` preserves `StateRel` (key step of Lemma C.2 of arXiv:2404.02680). -/
theorem AssignSwapVar.preserves_rel {x : Var} {p : Place} {Ω_in_l Ω_in_r Ω₃_r : State}
    (hrel : StateRel Ω_in_l Ω_in_r)
    (hswap : AssignSwapVar x p Ω_in_r Ω₃_r) :
    ∃ Ω₃_l, AssignSwapVar x p Ω_in_l Ω₃_l ∧ StateRel Ω₃_l Ω₃_r := by
  rcases hswap with ⟨v_r, Ω₁_r, h, v_p_r, Ω₂_r, rfl, hx_r, hres_r, hlook_r, hoverwrite_r, hupd_r, rfl, hsize_p_r, hsize_v_r⟩
  obtain ⟨v_l, v_p_l, Ω₂_l, _, heq_in_l, hx₁_l, hres_l, hlook_l, hoverwrite_l, hupd_l, _, _, hsize_p_l, hsize_v_l, _, hrel_out⟩ :=
    AssignSwapVar.preserves_rel_aux hrel hx_r hres_r hlook_r hoverwrite_r hupd_r hsize_p_r hsize_v_r
  exact ⟨Ω₂_l.set (.var x) v_p_l,
    ⟨v_l, Ω_in_l.erase (.var x), h, v_p_l, Ω₂_l, heq_in_l, hx₁_l, hres_l, hlook_l, hoverwrite_l, hupd_l, rfl, hsize_p_l, hsize_v_l⟩,
    hrel_out⟩

/-- **Lemma C.2 (`AssignWrite.preserves_rel`, arXiv:2404.02680)**:
    If `(v_l, Ω₁_l) ≤ (v_r, Ω₁_r)` (`ValStateRel v_l Ω₁_l v_r Ω₁_r`) and `AssignWrite Ω₁_r p v_r Ω₃_r`,
    then there exists `Ω₃_l` such that `AssignWrite Ω₁_l p v_l Ω₃_l` and `StateRel Ω₃_l Ω₃_r`. -/
theorem AssignWrite.preserves_rel {Ω₁_l Ω₁_r Ω₃_r : State} {p : Place} {v_l v_r : Val}
    (hval : ValStateRel v_l Ω₁_l v_r Ω₁_r)
    (hwrite : AssignWrite Ω₁_r p v_r Ω₃_r) :
    ∃ Ω₃_l, AssignWrite Ω₁_l p v_l Ω₃_l ∧ StateRel Ω₃_l Ω₃_r := by
  rcases hwrite with ⟨h, v_p_r, Ω₂_r, u_r, hres_r, hlook_r, hoverwrite_r, hupd_r, hfresh_r, rfl, hsize_p_r, hsize_v_r⟩
  obtain ⟨x, _, hx_l, hx_r⟩ := State.exists_fresh_var_ne Ω₁_l Ω₁_r p.rootVar
  have hrel_in : StateRel (Ω₁_l.set (.var x) v_l) (Ω₁_r.set (.var x) v_r) := hval x hx_l hx_r
  obtain ⟨v_l', v_p_l, Ω₂_l, hx_in_l, _, _, hres_l, hlook_l, hoverwrite_l, hupd_l, hx₂_l, hx₂_r, hsize_p_l, hsize_v_l, hnoOuter_r, hrel_swap⟩ :=
    AssignSwapVar.preserves_rel_aux hrel_in hx_r hres_r hlook_r hoverwrite_r hupd_r hsize_p_r hsize_v_r
  have hv_eq : v_l' = v_l := by
    rw [State.set_self] at hx_in_l
    exact Option.some.inj hx_in_l.symm
  subst hv_eq
  rw [State.erase_set_of_none hx_l] at hres_l hlook_l hupd_l
  obtain ⟨u_l, hu_l, hu_r, hrel_u⟩ :=
    StateRel.exists_unnamed_of_set_var hx₂_l hx₂_r hrel_swap
  have hrel_final : StateRel (Ω₂_l.set (.unnamed u_l) v_p_l) (Ω₂_r.set (.unnamed u_r) v_p_r) :=
    StateRel.trans hrel_u (StateRel.rename_unnamed hu_r hfresh_r hnoOuter_r)
  exact ⟨Ω₂_l.set (.unnamed u_l) v_p_l,
    ⟨h, v_p_l, Ω₂_l, u_l, hres_l, hlook_l, hoverwrite_l, hupd_l, hu_l, rfl, hsize_p_l, hsize_v_l⟩,
    hrel_final⟩

/-- `PopReturn` preserves `StateRel` in `.llbcPlus`. -/
theorem PopReturn.preserves_rel {Ω₀_l Ω₀_r Ω'_r : State} {retVar : Var} {retTy : Ty} {dest : Place}
    (hrel : StateRel Ω₀_l Ω₀_r)
    (hpop : PopReturn .llbcPlus Ω₀_r retVar retTy dest Ω'_r) :
    ∃ Ω'_l, PopReturn .llbcPlus Ω₀_l retVar retTy dest Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  cases hpop with
  | mk hmove_r hres_r hlook_r hoverwrite_r hupd_r hfresh_r hsize_p_r hsize_v_r =>
    rename_i Ω₁_r Ω₂_r h v_ret_r v_p_r u_r
    cases hmove_r with
    | move hres_ret_r hlook_ret_r hvalid_ret_r hupd_ret_r hsize_ret_r =>
      cases hres_ret_r with
      | base hdom_ret_r =>
        simp only [State.lookup] at hlook_ret_r
        simp only [State.update, Option.some.injEq] at hupd_ret_r
        subst hupd_ret_r
        rw [State.erase_set_self] at hres_r hlook_r hupd_r
        have heq_r : Ω₀_r = (Ω₀_r.erase (.var retVar)).set (.var retVar) v_ret_r :=
          (State.set_erase_self_of_some hlook_ret_r).symm
        have hrel_r : StateRel Ω₀_l ((Ω₀_r.erase (.var retVar)).set (.var retVar) v_ret_r) :=
          heq_r ▸ hrel
        obtain ⟨v_ret_l, v_p_l, Ω₂_l, hx_l, _, _, hres_l, hlook_l, hoverwrite_l, hupd_l, hx₂_l, hx₂_r, hsize_p_l, hsize_v_l, hnoOuter_r, hrel_swap⟩ :=
          AssignSwapVar.preserves_rel_aux hrel_r (State.erase_self Ω₀_r (.var retVar))
            hres_r hlook_r hoverwrite_r hupd_r hsize_p_r hsize_v_r
        obtain ⟨v_ret_l', hx_l', href_ret⟩ :=
          hrel.lookup_refinesAtHole (h := .id (.var retVar)) (x := retVar) rfl rfl hlook_ret_r
        simp only [State.lookup] at hx_l'
        rw [hx_l] at hx_l'
        injection hx_l' with hv_eq
        subst hv_eq
        have hvalid_ret_l : v_ret_l.canMove = Bool.true := href_ret.2.2.1 hvalid_ret_r
        have hsize_ret_l : v_ret_l.sizeof = retTy.sizeof := href_ret.1.trans hsize_ret_r
        have hdom_ret_l : Ω₀_l.inDom retVar := by simp [State.inDom, hx_l]
        have hmove_l : EvalOp .llbcPlus Ω₀_l (.move (.var retVar retTy)) v_ret_l
            (Ω₀_l.set (.var retVar) (.bot retTy)) :=
          EvalOp.move (ResolvePlace.base hdom_ret_l) hx_l hvalid_ret_l rfl hsize_ret_l
        rw [← State.erase_set_self Ω₀_l (.var retVar) (.bot retTy)] at hres_l hlook_l hupd_l
        obtain ⟨u_l, hu_l, hu_r, hrel_u⟩ :=
          StateRel.exists_unnamed_of_set_var hx₂_l hx₂_r hrel_swap
        have hrel_final : StateRel (Ω₂_l.set (.unnamed u_l) v_p_l) (Ω₂_r.set (.unnamed u_r) v_p_r) :=
          StateRel.trans hrel_u (StateRel.rename_unnamed hu_r hfresh_r hnoOuter_r)
        exact ⟨Ω₂_l.set (.unnamed u_l) v_p_l,
          PopReturn.mk hmove_l hres_l hlook_l hoverwrite_l hupd_l hu_l hsize_p_l hsize_v_l,
          hrel_final⟩

/-! ## Section 3: `ValStateRel` Combinators, `ReadPlace` / `CopyVal`, and `EvalOp` Preservation (Lemma C.1a) -/

/-- Replace every leaf of `v` with an anonymous-clearable value of the exact same `sizeof`. -/
def Val.toClearable : Val → Val
  | .lit _ | .borrowMut _ _ | .borrowShr _ | .borrowRes _ => .lit .unit
  | .bot τ | .loanMut _ τ | .sym _ τ | .ignored τ => .bot τ
  | .pair v₀ v₁ => .pair v₀.toClearable v₁.toClearable
  | .left v τ₁ => .left v.toClearable τ₁
  | .right v τ₀ => .right v.toClearable τ₀
  | .loanShr _ v => v.toClearable

@[simp]
theorem Val.sizeof_toClearable (v : Val) : v.toClearable.sizeof = v.sizeof := by
  induction v <;> simp_all [Val.toClearable, Val.sizeof]

@[simp]
theorem Val.isAnonClearable_toClearable (v : Val) :
    v.toClearable.isAnonClearable = Bool.true := by
  induction v <;> simp_all [Val.toClearable, Val.isAnonClearable]

theorem Val.hasNoLoansOrBorrows_of_isAnonClearable {v : Val}
    (h : v.isAnonClearable = Bool.true) :
    v.hasNoLoansOrBorrows = Bool.true := by
  induction v with
  | lit _ | bot _ | ignored _ => rfl
  | left v _ ih | right v _ ih =>
    simp only [Val.isAnonClearable] at h
    exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isAnonClearable, Bool.and_eq_true] at h
    simp only [Val.hasNoLoansOrBorrows, ih₀ h.1, ih₁ h.2, Bool.and_self]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | sym _ _ =>
    simp [Val.isAnonClearable] at h

/-- Erasing a freshly bound variable `x` holding an `isAnonClearable` value `v` preserves `StateRel`. -/
theorem StateRel.of_set_var_isAnonClearable {Ω_l Ω_r : State} {x : Var} {v : Val}
    (hx_l : Ω_l (.var x) = none) (hx_r : Ω_r (.var x) = none)
    (hclear : v.isAnonClearable = Bool.true)
    (hrel : StateRel (Ω_l.set (.var x) v) (Ω_r.set (.var x) v)) :
    StateRel Ω_l Ω_r := by
  obtain ⟨u, hu_l, hu_r, hrel_u⟩ := StateRel.exists_unnamed_of_set_var hx_l hx_r hrel
  have h₁ : StateRel Ω_l (Ω_l.set (.unnamed u) v) :=
    StateRel.anonValue hu_l hclear
  have h₂ : StateRel (Ω_r.set (.unnamed u) v) Ω_r := by
    have hstep := StateRel.toAbs (State.set_self Ω_r (.unnamed u) v)
      (ToAbs.empty (Val.hasNoLoansOrBorrows_of_isAnonClearable hclear)) (by simp) (by simp)
    simpa [State.erase_set_of_none hu_r, State.pushAbsList] using hstep
  exact StateRel.trans h₁ (StateRel.trans hrel_u h₂)

/-- Extract `Val.RefinesAtHole v_l v_r` from `ValStateRel v_l Ω_l v_r Ω_r`. -/
theorem ValStateRel.refinesAtHole {v_l v_r : Val} {Ω_l Ω_r : State}
    (hval : ValStateRel v_l Ω_l v_r Ω_r) :
    Val.RefinesAtHole v_l v_r := by
  obtain ⟨x, _, hx_l, hx_r⟩ := State.exists_fresh_var_ne Ω_l Ω_r ""
  have hrel := hval x hx_l hx_r
  have hlook_r : (Ω_r.set (.var x) v_r).lookup (.id (.var x)) = some v_r := by
    simp [State.lookup]
  obtain ⟨v_l', hlook_l, href⟩ :=
    hrel.lookup_refinesAtHole (h := .id (.var x)) (x := x) rfl rfl hlook_r
  simp only [State.lookup, State.set_self, Option.some.injEq] at hlook_l
  subst hlook_l
  exact href

theorem ValStateRel.sizeof_eq {v_l v_r : Val} {Ω_l Ω_r : State}
    (hval : ValStateRel v_l Ω_l v_r Ω_r) :
    v_l.sizeof = v_r.sizeof :=
  hval.refinesAtHole.1

/-- Inversion for literal values under `ValStateRel`:
    if `ValStateRel v_l Ω_l (.lit l) Ω_r`, then `v_l = .lit l` and `StateRel Ω_l Ω_r`. -/
theorem ValStateRel.lit_inv {v_l : Val} {l : Lit} {Ω_l Ω_r : State}
    (hval : ValStateRel v_l Ω_l (.lit l) Ω_r) :
    v_l = .lit l ∧ StateRel Ω_l Ω_r := by
  have hv_eq : v_l = .lit l := hval.refinesAtHole.2.2.2.2 l rfl
  subst hv_eq
  obtain ⟨x, _, hx_l, hx_r⟩ := State.exists_fresh_var_ne Ω_l Ω_r ""
  exact ⟨rfl, StateRel.of_set_var_isAnonClearable hx_l hx_r rfl (hval x hx_l hx_r)⟩

/-- `ValStateRel` is preserved under `Val.left · τ₁`. -/
theorem ValStateRel.sumLeft {v_l v_r : Val} {Ω_l Ω_r : State} (τ₁ : Ty)
    (hval : ValStateRel v_l Ω_l v_r Ω_r) :
    ValStateRel (.left v_l τ₁) Ω_l (.left v_r τ₁) Ω_r := by
  intro x hx_l hx_r
  obtain ⟨y, hne_yx, hy_l, hy_r⟩ := State.exists_fresh_var_ne Ω_l Ω_r x
  have hrel_y : StateRel (Ω_l.set (.var y) v_l) (Ω_r.set (.var y) v_r) :=
    hval y hy_l hy_r
  let c := v_r.toClearable
  have hc_clear : (Val.left c τ₁).isAnonClearable = Bool.true := by
    simp [Val.isAnonClearable, c]
  have hx_y_l : (Ω_l.set (.var y) v_l) (.var x) = none := by
    rw [State.set_ne _ _ (fun h => hne_yx (Ident.var.inj h).symm), hx_l]
  have hrel_xy : StateRel
      ((Ω_l.set (.var y) v_l).set (.var x) (.left c τ₁))
      ((Ω_r.set (.var y) v_r).set (.var x) (.left c τ₁)) :=
    hrel_y.set_var_of_isAnonClearable hx_y_l hc_clear
  let h_p : Hole := .step (.id (.var x)) .left
  have hy_in_r : ((Ω_r.set (.var y) v_r).set (.var x) (.left c τ₁)) (.var y) = some v_r := by
    rw [State.set_ne _ _ (fun h => hne_yx (Ident.var.inj h)), State.set_self]
  have hp_in_r : ((Ω_r.set (.var y) v_r).set (.var x) (.left c τ₁)).lookup h_p = some c := by
    simp [h_p, State.lookup]
  have hy_in_l : ((Ω_l.set (.var y) v_l).set (.var x) (.left c τ₁)) (.var y) = some v_l := by
    rw [State.set_ne _ _ (fun h => hne_yx (Ident.var.inj h)), State.set_self]
  have hp_in_l : ((Ω_l.set (.var y) v_l).set (.var x) (.left c τ₁)).lookup h_p = some c := by
    simp [h_p, State.lookup]
  have hupd_l : ((Ω_l.set (.var y) v_l).set (.var x) (.left c τ₁)).update h_p v_l =
      some ((Ω_l.set (.var y) v_l).set (.var x) (.left v_l τ₁)) := by
    simp [h_p, State.update, State.lookup, State.set_set_self]
  have hupd_r : ((Ω_r.set (.var y) v_r).set (.var x) (.left c τ₁)).update h_p v_r =
      some ((Ω_r.set (.var y) v_r).set (.var x) (.left v_r τ₁)) := by
    simp [h_p, State.update, State.lookup, State.set_set_self]
  have hswap := hrel_xy.swapVarHole hne_yx (x := y) (y := x) (h_p := h_p)
    rfl rfl hy_in_r hp_in_r (by simp [c])
  rw [State.swapVarHole_eq_of_update (id_p := .var x) rfl hy_in_l hp_in_l hupd_l,
      State.swapVarHole_eq_of_update (id_p := .var x) rfl hy_in_r hp_in_r hupd_r,
      State.set_set_comm _ _ _ (fun h => hne_yx (Ident.var.inj h)), State.set_set_self,
      State.set_set_comm _ _ _ (fun h => hne_yx (Ident.var.inj h)), State.set_set_self] at hswap
  have hy_x_l : (Ω_l.set (.var x) (.left v_l τ₁)) (.var y) = none := by
    rw [State.set_ne _ _ (fun h => hne_yx (Ident.var.inj h)), hy_l]
  have hy_x_r : (Ω_r.set (.var x) (.left v_r τ₁)) (.var y) = none := by
    rw [State.set_ne _ _ (fun h => hne_yx (Ident.var.inj h)), hy_r]
  exact StateRel.of_set_var_isAnonClearable hy_x_l hy_x_r (Val.isAnonClearable_toClearable v_r) hswap

/-- `ValStateRel` is preserved under `Val.right · τ₀`. -/
theorem ValStateRel.sumRight {v_l v_r : Val} {Ω_l Ω_r : State} (τ₀ : Ty)
    (hval : ValStateRel v_l Ω_l v_r Ω_r) :
    ValStateRel (.right v_l τ₀) Ω_l (.right v_r τ₀) Ω_r := by
  intro x hx_l hx_r
  obtain ⟨y, hne_yx, hy_l, hy_r⟩ := State.exists_fresh_var_ne Ω_l Ω_r x
  have hrel_y : StateRel (Ω_l.set (.var y) v_l) (Ω_r.set (.var y) v_r) :=
    hval y hy_l hy_r
  let c := v_r.toClearable
  have hc_clear : (Val.right c τ₀).isAnonClearable = Bool.true := by
    simp [Val.isAnonClearable, c]
  have hx_y_l : (Ω_l.set (.var y) v_l) (.var x) = none := by
    rw [State.set_ne _ _ (fun h => hne_yx (Ident.var.inj h).symm), hx_l]
  have hrel_xy : StateRel
      ((Ω_l.set (.var y) v_l).set (.var x) (.right c τ₀))
      ((Ω_r.set (.var y) v_r).set (.var x) (.right c τ₀)) :=
    hrel_y.set_var_of_isAnonClearable hx_y_l hc_clear
  let h_p : Hole := .step (.id (.var x)) .right
  have hy_in_r : ((Ω_r.set (.var y) v_r).set (.var x) (.right c τ₀)) (.var y) = some v_r := by
    rw [State.set_ne _ _ (fun h => hne_yx (Ident.var.inj h)), State.set_self]
  have hp_in_r : ((Ω_r.set (.var y) v_r).set (.var x) (.right c τ₀)).lookup h_p = some c := by
    simp [h_p, State.lookup]
  have hy_in_l : ((Ω_l.set (.var y) v_l).set (.var x) (.right c τ₀)) (.var y) = some v_l := by
    rw [State.set_ne _ _ (fun h => hne_yx (Ident.var.inj h)), State.set_self]
  have hp_in_l : ((Ω_l.set (.var y) v_l).set (.var x) (.right c τ₀)).lookup h_p = some c := by
    simp [h_p, State.lookup]
  have hupd_l : ((Ω_l.set (.var y) v_l).set (.var x) (.right c τ₀)).update h_p v_l =
      some ((Ω_l.set (.var y) v_l).set (.var x) (.right v_l τ₀)) := by
    simp [h_p, State.update, State.lookup, State.set_set_self]
  have hupd_r : ((Ω_r.set (.var y) v_r).set (.var x) (.right c τ₀)).update h_p v_r =
      some ((Ω_r.set (.var y) v_r).set (.var x) (.right v_r τ₀)) := by
    simp [h_p, State.update, State.lookup, State.set_set_self]
  have hswap := hrel_xy.swapVarHole hne_yx (x := y) (y := x) (h_p := h_p)
    rfl rfl hy_in_r hp_in_r (by simp [c])
  rw [State.swapVarHole_eq_of_update (id_p := .var x) rfl hy_in_l hp_in_l hupd_l,
      State.swapVarHole_eq_of_update (id_p := .var x) rfl hy_in_r hp_in_r hupd_r,
      State.set_set_comm _ _ _ (fun h => hne_yx (Ident.var.inj h)), State.set_set_self,
      State.set_set_comm _ _ _ (fun h => hne_yx (Ident.var.inj h)), State.set_set_self] at hswap
  have hy_x_l : (Ω_l.set (.var x) (.right v_l τ₀)) (.var y) = none := by
    rw [State.set_ne _ _ (fun h => hne_yx (Ident.var.inj h)), hy_l]
  have hy_x_r : (Ω_r.set (.var x) (.right v_r τ₀)) (.var y) = none := by
    rw [State.set_ne _ _ (fun h => hne_yx (Ident.var.inj h)), hy_r]
  exact StateRel.of_set_var_isAnonClearable hy_x_l hy_x_r (Val.isAnonClearable_toClearable v_r) hswap

/-- `EvalOp.move` preserves `StateRel` and produces `ValStateRel`-related output value and state. -/
theorem EvalOp.move_preserves_rel {Ω_l Ω_r Ω'_r : State} {p : Place} {h : Hole} {v_r : Val}
    (hrel : StateRel Ω_l Ω_r)
    (hres_r : ResolvePlace Ω_r .mov p h)
    (hlook_r : Ω_r.lookup h = some v_r)
    (hvalid_r : v_r.canMove = Bool.true)
    (hupd_r : Ω_r.update h (.bot p.ty) = some Ω'_r)
    (hsize_r : v_r.sizeof = p.ty.sizeof) :
    ∃ v_l Ω'_l, EvalOp .llbcPlus Ω_l (.move p) v_l Ω'_l ∧ ValStateRel v_l Ω'_l v_r Ω'_r := by
  have hk : (Cap.mov : Cap) ≠ .imm := by decide
  have hres_l : ResolvePlace Ω_l .mov p h := hres_r.of_stateRel_ne_imm hrel hk
  obtain ⟨hroot, _, hnotShr, _, _⟩ := hres_r.root_and_flags_of_ne_imm hk
  obtain ⟨v_l, hlook_l, href⟩ := hrel.lookup_refinesAtHole hroot hnotShr hlook_r
  have hvalid_l : v_l.canMove = Bool.true := href.2.2.1 hvalid_r
  have hsize_l : v_l.sizeof = p.ty.sizeof := href.1.trans hsize_r
  obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l (.bot p.ty)
  refine ⟨v_l, Ω'_l, EvalOp.move hres_l hlook_l hvalid_l hupd_l hsize_l, ?_⟩
  intro x hx'_l hx'_r
  have hlook'_r : Ω'_r.lookup h = some (.bot p.ty) := State.lookup_of_update hupd_r
  have hne_root : h.root ≠ .id (.var x) :=
    State.root_ne_id_of_lookup_of_eq_none hlook'_r hx'_r
  have hne_xp : x ≠ p.rootVar := by
    intro heq
    subst heq
    exact hne_root hroot
  have hx_l : Ω_l (.var x) = none := by
    rw [← State.update_apply_ne_root hupd_l hne_root, hx'_l]
  have hrel_set : StateRel (Ω_l.set (.var x) (.bot p.ty)) (Ω_r.set (.var x) (.bot p.ty)) :=
    hrel.set_var_of_isAnonClearable hx_l rfl
  have hx_in_l : (Ω_l.set (.var x) (.bot p.ty)) (.var x) = some (.bot p.ty) :=
    State.set_self _ _ _
  have hx_in_r : (Ω_r.set (.var x) (.bot p.ty)) (.var x) = some (.bot p.ty) :=
    State.set_self _ _ _
  have hp_in_l : (Ω_l.set (.var x) (.bot p.ty)).lookup h = some v_l := by
    rw [State.lookup_set_ne_root _ _ hne_root, hlook_l]
  have hp_in_r : (Ω_r.set (.var x) (.bot p.ty)).lookup h = some v_r := by
    rw [State.lookup_set_ne_root _ _ hne_root, hlook_r]
  have hupd_in_l : (Ω_l.set (.var x) (.bot p.ty)).update h (.bot p.ty) =
      some (Ω'_l.set (.var x) (.bot p.ty)) := by
    rw [State.update_set_ne_root Ω_l (.bot p.ty) (.bot p.ty) hne_root, hupd_l]; rfl
  have hupd_in_r : (Ω_r.set (.var x) (.bot p.ty)).update h (.bot p.ty) =
      some (Ω'_r.set (.var x) (.bot p.ty)) := by
    rw [State.update_set_ne_root Ω_r (.bot p.ty) (.bot p.ty) hne_root, hupd_r]; rfl
  have hswap := hrel_set.swapVarHole hne_xp hroot hnotShr hx_in_r hp_in_r hsize_r.symm
  rw [State.swapVarHole_eq_of_update hroot hx_in_l hp_in_l hupd_in_l, State.set_set_self,
      State.swapVarHole_eq_of_update hroot hx_in_r hp_in_r hupd_in_r, State.set_set_self] at hswap
  exact hswap

/-! ### Immutable Place Resolution & `MatchBranch` Structural Refinement -/

/-- Structural value relation for immutable reads (`k = .imm`), parameterized by a loan
    correspondence `R : Loan → Loan → Prop`. -/
inductive Val.ImmValRel (R : Loan → Loan → Prop) : Val → Val → Prop where
  | lit (l : Lit) :
      Val.ImmValRel R (.lit l) (.lit l)
  | bot (τ : Ty) (v_l : Val) (hsz : v_l.sizeof = τ.sizeof) :
      Val.ImmValRel R v_l (.bot τ)
  | loanMut (ℓ : Loan) (τ : Ty) (v_l : Val) (hsz : v_l.sizeof = τ.sizeof) :
      Val.ImmValRel R v_l (.loanMut ℓ τ)
  | sym (σ : SymId) (τ : Ty) (v_l : Val)
      (hplain : v_l.isPlainVal = Bool.true)
      (hsz : v_l.sizeof = τ.sizeof) :
      Val.ImmValRel R v_l (.sym σ τ)
  | ignored (τ : Ty) (v_l : Val) (hsz : v_l.sizeof = τ.sizeof) :
      Val.ImmValRel R v_l (.ignored τ)
  | borrowRes (ℓ_l ℓ_r : Loan) :
      Val.ImmValRel R (.borrowRes ℓ_l) (.borrowRes ℓ_r)
  | pair {v₀_l v₁_l v₀_r v₁_r : Val}
      (h₀ : Val.ImmValRel R v₀_l v₀_r)
      (h₁ : Val.ImmValRel R v₁_l v₁_r) :
      Val.ImmValRel R (.pair v₀_l v₁_l) (.pair v₀_r v₁_r)
  | left {v_l v_r : Val} (τ₁ : Ty)
      (h : Val.ImmValRel R v_l v_r) :
      Val.ImmValRel R (.left v_l τ₁) (.left v_r τ₁)
  | right {v_l v_r : Val} (τ₀ : Ty)
      (h : Val.ImmValRel R v_l v_r) :
      Val.ImmValRel R (.right v_l τ₀) (.right v_r τ₀)
  | borrowMut {ℓ_l ℓ_r : Loan} {v_l v_r : Val}
      (h : Val.ImmValRel R v_l v_r) :
      Val.ImmValRel R (.borrowMut ℓ_l v_l) (.borrowMut ℓ_r v_r)
  | loanShr_l {ℓ_l : Loan} {v_l v_r : Val}
      (h : Val.ImmValRel R v_l v_r) :
      Val.ImmValRel R (.loanShr ℓ_l v_l) v_r
  | loanShr_r {ℓ_r : Loan} {v_l v_r : Val}
      (h : Val.ImmValRel R v_l v_r) :
      Val.ImmValRel R v_l (.loanShr ℓ_r v_r)
  | borrowShr {ℓ_l ℓ_r : Loan}
      (hloan : R ℓ_l ℓ_r) :
      Val.ImmValRel R (.borrowShr ℓ_l) (.borrowShr ℓ_r)

theorem Val.ImmValRel.sizeof_eq {R : Loan → Loan → Prop} {v_l v_r : Val}
    (h : Val.ImmValRel R v_l v_r) : v_l.sizeof = v_r.sizeof := by
  induction h with
  | lit _ | borrowRes _ _ | borrowMut _ _ | borrowShr _ => rfl
  | bot _ _ hsz | loanMut _ _ _ hsz | sym _ _ _ _ hsz | ignored _ _ hsz => exact hsz
  | pair _ _ ih₀ ih₁ => simp [Val.sizeof, ih₀, ih₁]
  | left _ _ ih | right _ _ ih => simp [Val.sizeof, ih]
  | loanShr_l _ ih | loanShr_r _ ih => exact ih

theorem Val.ImmValRel.matchBranch {R : Loan → Loan → Prop} {v_l v_r : Val} {s₀ s₁ s : Stmt}
    (h : Val.ImmValRel R v_l v_r)
    (hbranch : MatchBranch v_r s₀ s₁ s) :
    MatchBranch v_l s₀ s₁ s := by
  induction h with
  | lit _ | bot _ _ _ | loanMut _ _ _ _ | sym _ _ _ _ _ | ignored _ _ _
  | borrowRes _ _ | pair _ _ _ _ | borrowMut _ _ | borrowShr _ =>
    rcases hbranch with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> simp [Val.stripLoans] at h
  | left τ₁ _ _ =>
    rcases hbranch with ⟨_, _, h, rfl⟩ | ⟨_, _, h, _⟩
    · simp only [Val.stripLoans, Val.left.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact Or.inl ⟨_, τ₁, rfl, rfl⟩
    · simp [Val.stripLoans] at h
  | right τ₀ _ _ =>
    rcases hbranch with ⟨_, _, h, _⟩ | ⟨_, _, h, rfl⟩
    · simp [Val.stripLoans] at h
    · simp only [Val.stripLoans, Val.right.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact Or.inr ⟨_, τ₀, rfl, rfl⟩
  | loanShr_l _ ih =>
    rcases ih hbranch with ⟨v', τ₁, h, hs⟩ | ⟨v', τ₀, h, hs⟩
    · exact Or.inl ⟨v', τ₁, by simpa [Val.stripLoans] using h, hs⟩
    · exact Or.inr ⟨v', τ₀, by simpa [Val.stripLoans] using h, hs⟩
  | loanShr_r _ ih =>
    apply ih
    rcases hbranch with ⟨v', τ₁, h, hs⟩ | ⟨v', τ₀, h, hs⟩
    · exact Or.inl ⟨v', τ₁, by simpa [Val.stripLoans] using h, hs⟩
    · exact Or.inr ⟨v', τ₀, by simpa [Val.stripLoans] using h, hs⟩

/-- State-level immutable-read correspondence between `Ω_l` and `Ω_r` under loan relation `R`. -/
def State.ImmStepRel (R : Loan → Loan → Prop) (Ω_l Ω_r : State) : Prop :=
  (∀ (x : Var) (v_r : Val), Ω_r (.var x) = some v_r →
    ∃ v_l : Val, Ω_l (.var x) = some v_l ∧ Val.ImmValRel R v_l v_r) ∧
  (∀ {ℓ_l ℓ_r : Loan} {h_loan_r : Hole} {w_r : Val},
    R ℓ_l ℓ_r → Ω_r.lookup h_loan_r = some (.loanShr ℓ_r w_r) →
    ∃ h_loan_l w_l,
      Ω_l.lookup h_loan_l = some (.loanShr ℓ_l w_l) ∧
      Val.ImmValRel R w_l w_r)

private theorem ResolvePlaceIn.strip_pair_of_immValRel {R : Loan → Loan → Prop} {Ω_l : State}
    {p : Place} {h_l : Hole} {w_l w_r v₀_r v₁_r : Val}
    (hp_l : ResolvePlaceIn Ω_l .imm p h_l)
    (hlook_l : Ω_l.lookup h_l = some w_l)
    (hrel : Val.ImmValRel R w_l w_r)
    (heq_r : w_r = .pair v₀_r v₁_r) :
    ∃ h_l' v₀_l v₁_l,
      ResolvePlaceIn Ω_l .imm p h_l' ∧
      Ω_l.lookup h_l' = some (.pair v₀_l v₁_l) ∧
      Val.ImmValRel R v₀_l v₀_r ∧
      Val.ImmValRel R v₁_l v₁_r := by
  induction hrel generalizing h_l with
  | pair h₀ h₁ =>
    cases heq_r
    exact ⟨h_l, _, _, hp_l, hlook_l, h₀, h₁⟩
  | loanShr_l _ ih =>
    exact ih (ResolvePlaceIn.sharedLoan hp_l hlook_l) (by simp [State.lookup, hlook_l]) heq_r
  | _ => cases heq_r

private theorem ResolvePlaceIn.strip_left_of_immValRel {R : Loan → Loan → Prop} {Ω_l : State}
    {p : Place} {h_l : Hole} {w_l w_r v₀_r : Val} {τ₁ : Ty}
    (hp_l : ResolvePlaceIn Ω_l .imm p h_l)
    (hlook_l : Ω_l.lookup h_l = some w_l)
    (hrel : Val.ImmValRel R w_l w_r)
    (heq_r : w_r = .left v₀_r τ₁) :
    ∃ h_l' v₀_l,
      ResolvePlaceIn Ω_l .imm p h_l' ∧
      Ω_l.lookup h_l' = some (.left v₀_l τ₁) ∧
      Val.ImmValRel R v₀_l v₀_r := by
  induction hrel generalizing h_l with
  | left _ h₀ =>
    cases heq_r
    exact ⟨h_l, _, hp_l, hlook_l, h₀⟩
  | loanShr_l _ ih =>
    exact ih (ResolvePlaceIn.sharedLoan hp_l hlook_l) (by simp [State.lookup, hlook_l]) heq_r
  | _ => cases heq_r

private theorem ResolvePlaceIn.strip_right_of_immValRel {R : Loan → Loan → Prop} {Ω_l : State}
    {p : Place} {h_l : Hole} {w_l w_r v₀_r : Val} {τ₀ : Ty}
    (hp_l : ResolvePlaceIn Ω_l .imm p h_l)
    (hlook_l : Ω_l.lookup h_l = some w_l)
    (hrel : Val.ImmValRel R w_l w_r)
    (heq_r : w_r = .right v₀_r τ₀) :
    ∃ h_l' v₀_l,
      ResolvePlaceIn Ω_l .imm p h_l' ∧
      Ω_l.lookup h_l' = some (.right v₀_l τ₀) ∧
      Val.ImmValRel R v₀_l v₀_r := by
  induction hrel generalizing h_l with
  | right _ h₀ =>
    cases heq_r
    exact ⟨h_l, _, hp_l, hlook_l, h₀⟩
  | loanShr_l _ ih =>
    exact ih (ResolvePlaceIn.sharedLoan hp_l hlook_l) (by simp [State.lookup, hlook_l]) heq_r
  | _ => cases heq_r

private theorem ResolvePlaceIn.strip_borrowMut_of_immValRel {R : Loan → Loan → Prop} {Ω_l : State}
    {p : Place} {h_l : Hole} {w_l w_r v₀_r : Val} {ℓ_r : Loan}
    (hp_l : ResolvePlaceIn Ω_l .imm p h_l)
    (hlook_l : Ω_l.lookup h_l = some w_l)
    (hrel : Val.ImmValRel R w_l w_r)
    (heq_r : w_r = .borrowMut ℓ_r v₀_r) :
    ∃ h_l' ℓ_l v₀_l,
      ResolvePlaceIn Ω_l .imm p h_l' ∧
      Ω_l.lookup h_l' = some (.borrowMut ℓ_l v₀_l) ∧
      Val.ImmValRel R v₀_l v₀_r := by
  induction hrel generalizing h_l with
  | borrowMut h₀ =>
    cases heq_r
    exact ⟨h_l, _, _, hp_l, hlook_l, h₀⟩
  | loanShr_l _ ih =>
    exact ih (ResolvePlaceIn.sharedLoan hp_l hlook_l) (by simp [State.lookup, hlook_l]) heq_r
  | _ => cases heq_r

private theorem ResolvePlaceIn.strip_borrowShr_of_immValRel {R : Loan → Loan → Prop} {Ω_l : State}
    {p : Place} {h_l : Hole} {w_l w_r : Val} {ℓ_r : Loan}
    (hp_l : ResolvePlaceIn Ω_l .imm p h_l)
    (hlook_l : Ω_l.lookup h_l = some w_l)
    (hrel : Val.ImmValRel R w_l w_r)
    (heq_r : w_r = .borrowShr ℓ_r) :
    ∃ h_l' ℓ_l,
      ResolvePlaceIn Ω_l .imm p h_l' ∧
      Ω_l.lookup h_l' = some (.borrowShr ℓ_l) ∧
      R ℓ_l ℓ_r := by
  induction hrel generalizing h_l with
  | borrowShr hloan =>
    cases heq_r
    exact ⟨h_l, _, hp_l, hlook_l, hloan⟩
  | loanShr_l _ ih =>
    exact ih (ResolvePlaceIn.sharedLoan hp_l hlook_l) (by simp [State.lookup, hlook_l]) heq_r
  | _ => cases heq_r

private theorem ResolvePlaceIn.strip_loanShr_of_immValRel {R : Loan → Loan → Prop} {Ω_l : State}
    {p : Place} {h_l : Hole} {w_l w_r v₀_r : Val} {ℓ_r : Loan}
    (hp_l : ResolvePlaceIn Ω_l .imm p h_l)
    (hlook_l : Ω_l.lookup h_l = some w_l)
    (hrel : Val.ImmValRel R w_l w_r)
    (heq_r : w_r = .loanShr ℓ_r v₀_r) :
    ∃ h_l' v₀_l,
      ResolvePlaceIn Ω_l .imm p h_l' ∧
      Ω_l.lookup h_l' = some v₀_l ∧
      Val.ImmValRel R v₀_l v₀_r := by
  induction hrel generalizing h_l with
  | loanShr_r h₀ =>
    cases heq_r
    exact ⟨h_l, _, hp_l, hlook_l, h₀⟩
  | loanShr_l _ ih =>
    exact ih (ResolvePlaceIn.sharedLoan hp_l hlook_l) (by simp [State.lookup, hlook_l]) heq_r
  | _ => cases heq_r

/-- Under `State.ImmStepRel R Ω_l Ω_r`, any immutable place resolution `ResolvePlace Ω_r .imm p h_r`
    with `Ω_r.lookup h_r = some v_r` lifts to `ResolvePlace Ω_l .imm p h_l` with
    `Ω_l.lookup h_l = some v_l` and `Val.ImmValRel R v_l v_r`. -/
theorem ResolvePlace.of_immStepRel {R : Loan → Loan → Prop} {Ω_l Ω_r : State}
    (hstep : State.ImmStepRel R Ω_l Ω_r)
    {p : Place} {h_r : Hole} {v_r : Val}
    (hres_r : ResolvePlace Ω_r .imm p h_r)
    (hlook_r : Ω_r.lookup h_r = some v_r) :
    ∃ h_l v_l,
      ResolvePlace Ω_l .imm p h_l ∧
      Ω_l.lookup h_l = some v_l ∧
      Val.ImmValRel R v_l v_r := by
  have hmain := @ResolvePlace.rec Ω_r
    (fun k p h_r _ => k = .imm → ∀ v_r, Ω_r.lookup h_r = some v_r →
      ∃ h_l v_l, ResolvePlace Ω_l .imm p h_l ∧ Ω_l.lookup h_l = some v_l ∧ Val.ImmValRel R v_l v_r)
    (fun k p h_r _ => k = .imm → ∀ v_r, Ω_r.lookup h_r = some v_r →
      ∃ h_l v_l, ResolvePlaceIn Ω_l .imm p h_l ∧ Ω_l.lookup h_l = some v_l ∧ Val.ImmValRel R v_l v_r)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    .imm p h_r hres_r rfl v_r hlook_r
  exact hmain
  · -- base
    intro k x τ _ _ v_r hlook_r
    simp only [State.lookup] at hlook_r
    obtain ⟨v_l, hx_l, hrel_v⟩ := hstep.1 x v_r hlook_r
    have hdom_l : Ω_l.inDom x := by simp [State.inDom, hx_l]
    exact ⟨.id (.var x), v_l, .base hdom_l, hx_l, hrel_v⟩
  · -- projPairFst
    intro k p₀ h₀_r v₀_r v₁_r _ hlook₀_r ih hk v_r hlook_r
    subst hk
    simp only [State.lookup, hlook₀_r, Option.some.injEq] at hlook_r
    subst hlook_r
    obtain ⟨h₀_l, w_l, hp₀_l, hlook₀_l, hrel₀⟩ := ih rfl (.pair v₀_r v₁_r) hlook₀_r
    obtain ⟨h₀_l', v₀_l, v₁_l, hp₀_l', hlook₀_l', hrel_v₀, _⟩ :=
      ResolvePlaceIn.strip_pair_of_immValRel hp₀_l hlook₀_l hrel₀ rfl
    exact ⟨.step h₀_l' .fst, v₀_l, .projPairFst hp₀_l' hlook₀_l',
      by simp [State.lookup, hlook₀_l'], hrel_v₀⟩
  · -- projPairSnd
    intro k p₀ h₀_r v₀_r v₁_r _ hlook₀_r hfst ih hk v_r hlook_r
    subst hk
    simp only [State.lookup, hlook₀_r, Option.some.injEq] at hlook_r
    subst hlook_r
    obtain ⟨h₀_l, w_l, hp₀_l, hlook₀_l, hrel₀⟩ := ih rfl (.pair v₀_r v₁_r) hlook₀_r
    obtain ⟨h₀_l', v₀_l, v₁_l, hp₀_l', hlook₀_l', hrel_v₀, hrel_v₁⟩ :=
      ResolvePlaceIn.strip_pair_of_immValRel hp₀_l hlook₀_l hrel₀ rfl
    have hfst_l : v₀_l.sizeof = p₀.ty.fstSize := hrel_v₀.sizeof_eq.trans hfst
    exact ⟨.step h₀_l' .snd, v₁_l, .projPairSnd hp₀_l' hlook₀_l' hfst_l,
      by simp [State.lookup, hlook₀_l'], hrel_v₁⟩
  · -- projSumLeft
    intro k p₀ h₀_r v₀_r τ₁ _ hlook₀_r ih hk v_r hlook_r
    subst hk
    simp only [State.lookup, hlook₀_r, Option.some.injEq] at hlook_r
    subst hlook_r
    obtain ⟨h₀_l, w_l, hp₀_l, hlook₀_l, hrel₀⟩ := ih rfl (.left v₀_r τ₁) hlook₀_r
    obtain ⟨h₀_l', v₀_l, hp₀_l', hlook₀_l', hrel_v₀⟩ :=
      ResolvePlaceIn.strip_left_of_immValRel hp₀_l hlook₀_l hrel₀ rfl
    exact ⟨.step h₀_l' .left, v₀_l, .projSumLeft hp₀_l' hlook₀_l',
      by simp [State.lookup, hlook₀_l'], hrel_v₀⟩
  · -- projSumRight
    intro k p₀ h₀_r v₀_r τ₀ _ hlook₀_r ih hk v_r hlook_r
    subst hk
    simp only [State.lookup, hlook₀_r, Option.some.injEq] at hlook_r
    subst hlook_r
    obtain ⟨h₀_l, w_l, hp₀_l, hlook₀_l, hrel₀⟩ := ih rfl (.right v₀_r τ₀) hlook₀_r
    obtain ⟨h₀_l', v₀_l, hp₀_l', hlook₀_l', hrel_v₀⟩ :=
      ResolvePlaceIn.strip_right_of_immValRel hp₀_l hlook₀_l hrel₀ rfl
    exact ⟨.step h₀_l' .right, v₀_l, .projSumRight hp₀_l' hlook₀_l',
      by simp [State.lookup, hlook₀_l'], hrel_v₀⟩
  · -- derefMutBorrow
    intro k p₀ h₀_r ℓ_r v₀_r _ _ hlook₀_r ih hk v_r hlook_r
    subst hk
    simp only [State.lookup, hlook₀_r, Option.some.injEq] at hlook_r
    subst hlook_r
    obtain ⟨h₀_l, w_l, hp₀_l, hlook₀_l, hrel₀⟩ := ih rfl (.borrowMut ℓ_r v₀_r) hlook₀_r
    obtain ⟨h₀_l', ℓ_l, v₀_l, hp₀_l', hlook₀_l', hrel_v₀⟩ :=
      ResolvePlaceIn.strip_borrowMut_of_immValRel hp₀_l hlook₀_l hrel₀ rfl
    exact ⟨.step h₀_l' .borrowMut, v₀_l, .derefMutBorrow (Or.inl rfl) hp₀_l' hlook₀_l',
      by simp [State.lookup, hlook₀_l'], hrel_v₀⟩
  · -- derefSharedBorrow
    intro p₀ h₀_r h_loan_r ℓ_r w_r _ hlook₀_r hloan_r ih _ v_r hlook_r
    rw [hloan_r] at hlook_r
    injection hlook_r with hEq
    subst hEq
    obtain ⟨h₀_l, u_l, hp₀_l, hlook₀_l, hrel₀⟩ := ih rfl (.borrowShr ℓ_r) hlook₀_r
    obtain ⟨h₀_l', ℓ_l, hp₀_l', hlook₀_l', hR⟩ :=
      ResolvePlaceIn.strip_borrowShr_of_immValRel hp₀_l hlook₀_l hrel₀ rfl
    obtain ⟨h_loan_l, w_l, hloan_l, hrel_w⟩ := hstep.2 hR hloan_r
    exact ⟨h_loan_l, .loanShr ℓ_l w_l, .derefSharedBorrow hp₀_l' hlook₀_l' hloan_l,
      hloan_l, .loanShr_l (.loanShr_r hrel_w)⟩
  · -- sub
    intro k p₀ h₀_r _ ih hk v_r hlook_r
    obtain ⟨h₀_l, v_l, hres_l, hlook_l, hrel_v⟩ := ih hk v_r hlook_r
    exact ⟨h₀_l, v_l, .sub hres_l, hlook_l, hrel_v⟩
  · -- sharedLoan
    intro p₀ h₀_r ℓ_r v₀_r _ hlook₀_r ih _ v_r hlook_r
    simp only [State.lookup, hlook₀_r, Option.some.injEq] at hlook_r
    subst hlook_r
    obtain ⟨h₀_l, w_l, hp₀_l, hlook₀_l, hrel₀⟩ := ih rfl (.loanShr ℓ_r v₀_r) hlook₀_r
    exact ResolvePlaceIn.strip_loanShr_of_immValRel hp₀_l hlook₀_l hrel₀ rfl

/-- Under `State.ImmStepRel R Ω_l Ω_r`, any `ReadPlace Ω_r .imm p v_r` with `MatchBranch v_r s₀ s₁ s`
    lifts to `ReadPlace Ω_l .imm p v_l` with `MatchBranch v_l s₀ s₁ s`. -/
theorem ReadPlace.matchBranch_of_immStepRel {R : Loan → Loan → Prop} {Ω_l Ω_r : State}
    (hstep : State.ImmStepRel R Ω_l Ω_r)
    {p : Place} {v_r : Val} {s₀ s₁ s : Stmt}
    (hread_r : ReadPlace Ω_r .imm p v_r)
    (hbranch_r : MatchBranch v_r s₀ s₁ s) :
    ∃ v_l, ReadPlace Ω_l .imm p v_l ∧ MatchBranch v_l s₀ s₁ s := by
  cases hread_r with
  | mk hres_r hlook_r hsize_r =>
    obtain ⟨h_l, v_l, hres_l, hlook_l, hrel_v⟩ := hres_r.of_immStepRel hstep hlook_r
    exact ⟨v_l, .mk hres_l hlook_l (hrel_v.sizeof_eq.trans hsize_r), hrel_v.matchBranch hbranch_r⟩

/-! ### `EvalOpPlus`, `EvalOp.preserves_rel`, and `PassArgs.preserves_rel` (Lemma C.1a) -/

/-- `LLBC+` operand evaluation closed under `StateRel` refinement compatibility
    (Appendix C Lemma C.1a of arXiv:2404.02680). -/
inductive EvalOpPlus : State → Operand → Val → State → Prop where
  | of_llbcPlus {Ω Ω' : State} {op : Operand} {v : Val}
      (h : EvalOp .llbcPlus Ω op v Ω') :
      EvalOpPlus Ω op v Ω'
  | sumLeft {Ω Ω' : State} {op : Operand} {v : Val} (τ₁ : Ty)
      (h : EvalOpPlus Ω op v Ω') :
      EvalOpPlus Ω (.left op τ₁) (.left v τ₁) Ω'
  | sumRight {Ω Ω' : State} {op : Operand} {v : Val} (τ₀ : Ty)
      (h : EvalOpPlus Ω op v Ω') :
      EvalOpPlus Ω (.right op τ₀) (.right v τ₀) Ω'
  | pair {Ω₀ Ω₁ Ω₂ : State} {op₀ op₁ : Operand} {v₀ v₁ : Val}
      (h₀ : EvalOpPlus Ω₀ op₀ v₀ Ω₁)
      (h₁ : EvalOpPlus Ω₁ op₁ v₁ Ω₂) :
      EvalOpPlus Ω₀ (.pair op₀ op₁) (.pair v₀ v₁) Ω₂
  | of_stateRel {Ω_l Ω_r Ω'_r : State} {op : Operand} {v_r : Val}
      (hrel : StateRel Ω_l Ω_r)
      (heval : EvalOp .llbcPlus Ω_r op v_r Ω'_r) :
      EvalOpPlus Ω_l op v_r Ω'_r

/-- `LLBC+` argument passing using `EvalOpPlus`. -/
inductive PassArgsPlus : State → List (Var × Ty) → List Operand → State → Prop where
  | nil (Ω : State) : PassArgsPlus Ω [] [] Ω
  | cons {Ω₀ Ω₁ Ω₂ : State} {x : Var} {τ : Ty} {xs : List (Var × Ty)}
      {op : Operand} {ops : List Operand} {v : Val}
      (hop : EvalOpPlus Ω₀ op v Ω₁)
      (hfresh : Ω₁ (.var x) = none)
      (hrest : PassArgsPlus (Ω₁.set (.var x) v) xs ops Ω₂)
      (hsize : v.sizeof = τ.sizeof := by rfl) :
      PassArgsPlus Ω₀ ((x, τ) :: xs) (op :: ops) Ω₂

/-- **Lemma C.1a (`EvalOp.preserves_rel`, arXiv:2404.02680)**:
    If `StateRel Ω_l Ω_r` and `EvalOp .llbcPlus Ω_r op v_r Ω'_r`, then there exist `v_l, Ω'_l`
    such that `EvalOpPlus Ω_l op v_l Ω'_l` and `ValStateRel v_l Ω'_l v_r Ω'_r`. -/
theorem EvalOp.preserves_rel
    {Ω_l Ω_r Ω'_r : State} {op : Operand} {v_r : Val}
    (hrel : StateRel Ω_l Ω_r)
    (heval : EvalOp .llbcPlus Ω_r op v_r Ω'_r) :
    ∃ v_l Ω'_l, EvalOpPlus Ω_l op v_l Ω'_l ∧ ValStateRel v_l Ω'_l v_r Ω'_r := by
  induction heval generalizing Ω_l with
  | move hres_r hlook_r hvalid_r hupd_r hsize_r =>
    obtain ⟨v_l, Ω'_l, heval_l, hval_rel⟩ :=
      EvalOp.move_preserves_rel hrel hres_r hlook_r hvalid_r hupd_r hsize_r
    exact ⟨v_l, Ω'_l, .of_llbcPlus heval_l, hval_rel⟩
  | copy hread_r hcopy_r =>
    exact ⟨_, _, .of_stateRel hrel (.copy hread_r hcopy_r), ValStateRel.refl _ _⟩
  | const l =>
    exact ⟨.lit l, Ω_l, .of_llbcPlus (.const l), ValStateRel.of_isAnonClearable hrel rfl⟩
  | @sumLeft _ _ _ τ₁ _ _ ih =>
    obtain ⟨v_l, Ω'_l, heval_l, hval_rel⟩ := ih hrel
    exact ⟨.left v_l τ₁, Ω'_l, .sumLeft τ₁ heval_l, hval_rel.sumLeft τ₁⟩
  | @sumRight _ _ _ τ₀ _ _ ih =>
    obtain ⟨v_l, Ω'_l, heval_l, hval_rel⟩ := ih hrel
    exact ⟨.right v_l τ₀, Ω'_l, .sumRight τ₀ heval_l, hval_rel.sumRight τ₀⟩
  | pair heval₀ heval₁ _ _ =>
    exact ⟨_, _, .of_stateRel hrel (.pair heval₀ heval₁), ValStateRel.refl _ _⟩

/-- `PassArgs` preserves `StateRel` in `.llbcPlus`. -/
theorem PassArgs.preserves_rel
    {Ω_l Ω_r Ω'_r : State} {params : List (Var × Ty)} {args : List Operand}
    (hrel : StateRel Ω_l Ω_r)
    (hpass : PassArgs .llbcPlus Ω_r params args Ω'_r) :
    ∃ Ω'_l, PassArgsPlus Ω_l params args Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  induction hpass generalizing Ω_l with
  | nil _ =>
    exact ⟨Ω_l, .nil Ω_l, hrel⟩
  | @cons Ω₀_r Ω₁_r Ω₂_r x τ xs op ops v_r hop_r hfresh_r _ hsize_r ih =>
    obtain ⟨v_l, Ω₁_l, hop_l, hval_rel⟩ := EvalOp.preserves_rel hrel hop_r
    have hsize_l : v_l.sizeof = τ.sizeof := hval_rel.sizeof_eq.trans hsize_r
    have hfresh_l : Ω₁_l (.var x) = none := by
      cases hx_l : Ω₁_l (.var x) with
      | none => rfl
      | some w_l =>
        obtain ⟨y, _, hy_l, hy_r⟩ := State.exists_fresh_var_ne Ω₁_l Ω₁_r x
        have hrel_y := hval_rel y hy_l hy_r
        have hne_xy : Ident.var x ≠ .var y := by
          intro h; exact absurd (Ident.var.inj h).symm ‹y ≠ x›
        have hsome_l : ((Ω₁_l.set (.var y) v_l) (.var x)).isSome := by
          rw [State.set_ne _ _ hne_xy, hx_l]; rfl
        have hsome_r : ((Ω₁_r.set (.var y) v_r) (.var x)).isSome :=
          (hrel_y.inDom_iff x).mp hsome_l
        rw [State.set_ne _ _ hne_xy, hfresh_r] at hsome_r
        cases hsome_r
    have hrel₁ : StateRel (Ω₁_l.set (.var x) v_l) (Ω₁_r.set (.var x) v_r) :=
      hval_rel x hfresh_l hfresh_r
    obtain ⟨Ω₂_l, hrest_l, hrel₂⟩ := ih hrel₁
    exact ⟨Ω₂_l, .cons hop_l hfresh_l hrest_l hsize_l, hrel₂⟩

/-! ## Section 4: `EvalRvalPlus` and `EvalRval.preserves_rel` (Lemma C.1b of arXiv:2404.02680) -/

/-- `LLBC+` rvalue evaluation closed under `StateRel` refinement compatibility
    (Appendix C Lemma C.1b of arXiv:2404.02680). -/
inductive EvalRvalPlus : State → Rval → Val → State → Prop where
  | of_llbcPlus {Ω Ω' : State} {rv : Rval} {v : Val}
      (h : EvalRval .llbcPlus Ω rv v Ω') :
      EvalRvalPlus Ω rv v Ω'
  | op {Ω Ω' : State} {o : Operand} {v : Val}
      (hop : EvalOpPlus Ω o v Ω') :
      EvalRvalPlus Ω (.op o) v Ω'
  | unOpNeg {Ω Ω' : State} {o : Operand} {n : Int}
      (hop : EvalOpPlus Ω o (.int n) Ω') :
      EvalRvalPlus Ω (.unop .neg o) (.int (-n)) Ω'
  | unOpNot {Ω Ω' : State} {o : Operand} {b : Bool}
      (hop : EvalOpPlus Ω o (.lit (.bool b)) Ω') :
      EvalRvalPlus Ω (.unop .not o) (.lit (.bool (!b))) Ω'
  | binOpAdd {Ω₀ Ω₁ Ω₂ : State} {o₀ o₁ : Operand} {n₀ n₁ : Int}
      (heval₀ : EvalOpPlus Ω₀ o₀ (.int n₀) Ω₁)
      (heval₁ : EvalOpPlus Ω₁ o₁ (.int n₁) Ω₂) :
      EvalRvalPlus Ω₀ (.binop .add o₀ o₁) (.int (n₀ + n₁)) Ω₂
  | binOpSub {Ω₀ Ω₁ Ω₂ : State} {o₀ o₁ : Operand} {n₀ n₁ : Int}
      (heval₀ : EvalOpPlus Ω₀ o₀ (.int n₀) Ω₁)
      (heval₁ : EvalOpPlus Ω₁ o₁ (.int n₁) Ω₂) :
      EvalRvalPlus Ω₀ (.binop .sub o₀ o₁) (.int (n₀ - n₁)) Ω₂
  | binOpMul {Ω₀ Ω₁ Ω₂ : State} {o₀ o₁ : Operand} {n₀ n₁ : Int}
      (heval₀ : EvalOpPlus Ω₀ o₀ (.int n₀) Ω₁)
      (heval₁ : EvalOpPlus Ω₁ o₁ (.int n₁) Ω₂) :
      EvalRvalPlus Ω₀ (.binop .mul o₀ o₁) (.int (n₀ * n₁)) Ω₂
  | binOpLe {Ω₀ Ω₁ Ω₂ : State} {o₀ o₁ : Operand} {n₀ n₁ : Int}
      (heval₀ : EvalOpPlus Ω₀ o₀ (.int n₀) Ω₁)
      (heval₁ : EvalOpPlus Ω₁ o₁ (.int n₁) Ω₂) :
      EvalRvalPlus Ω₀ (.binop .le o₀ o₁) (.lit (.bool (decide (n₀ ≤ n₁)))) Ω₂
  | binOpEq {Ω₀ Ω₁ Ω₂ : State} {o₀ o₁ : Operand} {n₀ n₁ : Int}
      (heval₀ : EvalOpPlus Ω₀ o₀ (.int n₀) Ω₁)
      (heval₁ : EvalOpPlus Ω₁ o₁ (.int n₁) Ω₂) :
      EvalRvalPlus Ω₀ (.binop .eq o₀ o₁) (.lit (.bool (n₀ == n₁))) Ω₂
  | of_stateRel {Ω_l Ω_r Ω'_r : State} {rv : Rval} {v_r : Val}
      (hrel : StateRel Ω_l Ω_r)
      (heval : EvalRval .llbcPlus Ω_r rv v_r Ω'_r) :
      EvalRvalPlus Ω_l rv v_r Ω'_r

/-- **Lemma C.1b (`EvalRval.preserves_rel`, arXiv:2404.02680)**:
    If `StateRel Ω_l Ω_r` and `EvalRval .llbcPlus Ω_r rv v_r Ω'_r`, then there exist `v_l, Ω'_l`
    such that `EvalRvalPlus Ω_l rv v_l Ω'_l` and `ValStateRel v_l Ω'_l v_r Ω'_r`. -/
theorem EvalRval.preserves_rel
    {Ω_l Ω_r Ω'_r : State} {rv : Rval} {v_r : Val}
    (hrel : StateRel Ω_l Ω_r)
    (heval : EvalRval .llbcPlus Ω_r rv v_r Ω'_r) :
    ∃ v_l Ω'_l, EvalRvalPlus Ω_l rv v_l Ω'_l ∧ ValStateRel v_l Ω'_l v_r Ω'_r := by
  cases heval with
  | op hop_r =>
    obtain ⟨v_l, Ω'_l, hop_l, hval_rel⟩ := EvalOp.preserves_rel hrel hop_r
    exact ⟨v_l, Ω'_l, .op hop_l, hval_rel⟩
  | mutBorrow hres_r hlook_r hvalid_r hfresh_r hupd_r hsize_r =>
    exact ⟨_, _, .of_stateRel hrel (.mutBorrow hres_r hlook_r hvalid_r hfresh_r hupd_r hsize_r),
      ValStateRel.refl _ _⟩
  | sharedBorrow hres_r hlook_r hvalid_r hloan_r hupd_r =>
    exact ⟨_, _, .of_stateRel hrel (.sharedBorrow hres_r hlook_r hvalid_r hloan_r hupd_r),
      ValStateRel.refl _ _⟩
  | reservedBorrow hres_r hlook_r hvalid_r hloan_r hupd_r =>
    exact ⟨_, _, .of_stateRel hrel (.reservedBorrow hres_r hlook_r hvalid_r hloan_r hupd_r),
      ValStateRel.refl _ _⟩
  | unOpNeg hop_r =>
    obtain ⟨v_l, Ω'_l, hop_l, hval_rel⟩ := EvalOp.preserves_rel hrel hop_r
    obtain ⟨rfl, hrel'⟩ := hval_rel.lit_inv
    exact ⟨.int _, Ω'_l, .unOpNeg hop_l, ValStateRel.of_isAnonClearable hrel' rfl⟩
  | unOpNot hop_r =>
    obtain ⟨v_l, Ω'_l, hop_l, hval_rel⟩ := EvalOp.preserves_rel hrel hop_r
    obtain ⟨rfl, hrel'⟩ := hval_rel.lit_inv
    exact ⟨.lit (.bool _), Ω'_l, .unOpNot hop_l, ValStateRel.of_isAnonClearable hrel' rfl⟩
  | binOpAdd heval₀_r heval₁_r =>
    obtain ⟨v₀_l, Ω₁_l, heval₀_l, hval₀⟩ := EvalOp.preserves_rel hrel heval₀_r
    obtain ⟨rfl, hrel₁⟩ := hval₀.lit_inv
    obtain ⟨v₁_l, Ω₂_l, heval₁_l, hval₁⟩ := EvalOp.preserves_rel hrel₁ heval₁_r
    obtain ⟨rfl, hrel₂⟩ := hval₁.lit_inv
    exact ⟨.int _, Ω₂_l, .binOpAdd heval₀_l heval₁_l, ValStateRel.of_isAnonClearable hrel₂ rfl⟩
  | binOpSub heval₀_r heval₁_r =>
    obtain ⟨v₀_l, Ω₁_l, heval₀_l, hval₀⟩ := EvalOp.preserves_rel hrel heval₀_r
    obtain ⟨rfl, hrel₁⟩ := hval₀.lit_inv
    obtain ⟨v₁_l, Ω₂_l, heval₁_l, hval₁⟩ := EvalOp.preserves_rel hrel₁ heval₁_r
    obtain ⟨rfl, hrel₂⟩ := hval₁.lit_inv
    exact ⟨.int _, Ω₂_l, .binOpSub heval₀_l heval₁_l, ValStateRel.of_isAnonClearable hrel₂ rfl⟩
  | binOpMul heval₀_r heval₁_r =>
    obtain ⟨v₀_l, Ω₁_l, heval₀_l, hval₀⟩ := EvalOp.preserves_rel hrel heval₀_r
    obtain ⟨rfl, hrel₁⟩ := hval₀.lit_inv
    obtain ⟨v₁_l, Ω₂_l, heval₁_l, hval₁⟩ := EvalOp.preserves_rel hrel₁ heval₁_r
    obtain ⟨rfl, hrel₂⟩ := hval₁.lit_inv
    exact ⟨.int _, Ω₂_l, .binOpMul heval₀_l heval₁_l, ValStateRel.of_isAnonClearable hrel₂ rfl⟩
  | binOpLe heval₀_r heval₁_r =>
    obtain ⟨v₀_l, Ω₁_l, heval₀_l, hval₀⟩ := EvalOp.preserves_rel hrel heval₀_r
    obtain ⟨rfl, hrel₁⟩ := hval₀.lit_inv
    obtain ⟨v₁_l, Ω₂_l, heval₁_l, hval₁⟩ := EvalOp.preserves_rel hrel₁ heval₁_r
    obtain ⟨rfl, hrel₂⟩ := hval₁.lit_inv
    exact ⟨.lit (.bool _), Ω₂_l, .binOpLe heval₀_l heval₁_l, ValStateRel.of_isAnonClearable hrel₂ rfl⟩
  | binOpEq heval₀_r heval₁_r =>
    obtain ⟨v₀_l, Ω₁_l, heval₀_l, hval₀⟩ := EvalOp.preserves_rel hrel heval₀_r
    obtain ⟨rfl, hrel₁⟩ := hval₀.lit_inv
    obtain ⟨v₁_l, Ω₂_l, heval₁_l, hval₁⟩ := EvalOp.preserves_rel hrel₁ heval₁_r
    obtain ⟨rfl, hrel₂⟩ := hval₁.lit_inv
    exact ⟨.lit (.bool _), Ω₂_l, .binOpEq heval₀_l heval₁_l, ValStateRel.of_isAnonClearable hrel₂ rfl⟩
  | unOpNegSym hm hop_r hfresh_r =>
    exact ⟨_, _, .of_stateRel hrel (.unOpNegSym hm hop_r hfresh_r), ValStateRel.refl _ _⟩
  | unOpNotSym hm hop_r hfresh_r =>
    exact ⟨_, _, .of_stateRel hrel (.unOpNotSym hm hop_r hfresh_r), ValStateRel.refl _ _⟩
  | binOpArithSym hm hbop heval₀_r heval₁_r hv₀ hv₁ hsym hfresh_r =>
    exact ⟨_, _, .of_stateRel hrel (.binOpArithSym hm hbop heval₀_r heval₁_r hv₀ hv₁ hsym hfresh_r),
      ValStateRel.refl _ _⟩
  | binOpCmpSym hm hbop heval₀_r heval₁_r hv₀ hv₁ hsym hfresh_r =>
    exact ⟨_, _, .of_stateRel hrel (.binOpCmpSym hm hbop heval₀_r heval₁_r hv₀ hv₁ hsym hfresh_r),
      ValStateRel.refl _ _⟩

/-! ## Section 5: `StepEvalStmtPlus` and `StepEvalStmt.preserves_rel` (Theorem C.4 of arXiv:2404.02680) -/

/-- `LLBC+` step-indexed statement evaluation closed under `ReorgPlus`, `EvalOpPlus`,
    `EvalRvalPlus`, and `StateRel` refinement compatibility (Appendix C Theorem C.4 of arXiv:2404.02680). -/
inductive StepEvalStmtPlus (prog : Prog) : Nat → State → Stmt → StepResult → Prop where
  | of_llbcPlus {n : Nat} {Ω : State} {s : Stmt} {res : StepResult}
      (h : StepEvalStmt .llbcPlus prog n Ω s res) :
      StepEvalStmtPlus prog n Ω s res
  | zero (Ω : State) (s : Stmt) :
      StepEvalStmtPlus prog 0 Ω s .div
  | reorg {n : Nat} {Ω₀ Ω₁ : State} {s : Stmt} {res : StepResult}
      (hreorg : ReorgPlus Ω₀ Ω₁)
      (heval : StepEvalStmtPlus prog (n + 1) Ω₁ s res) :
      StepEvalStmtPlus prog (n + 1) Ω₀ s res
  | skip (n : Nat) (Ω : State) :
      StepEvalStmtPlus prog (n + 1) Ω .skip (.done .unit Ω)
  | seqUnit {n : Nat} {Ω₀ Ω₁ : State} {s₀ s₁ : Stmt} {res : StepResult}
      (heval₀ : StepEvalStmtPlus prog (n + 1) Ω₀ s₀ (.done .unit Ω₁))
      (heval₁ : StepEvalStmtPlus prog (n + 1) Ω₁ s₁ res) :
      StepEvalStmtPlus prog (n + 1) Ω₀ (.seq s₀ s₁) res
  | seqPropagate {n : Nat} {Ω₀ Ω₁ : State} {s₀ s₁ : Stmt} {r : Outcome}
      (hr : r ≠ .unit)
      (heval₀ : StepEvalStmtPlus prog (n + 1) Ω₀ s₀ (.done r Ω₁)) :
      StepEvalStmtPlus prog (n + 1) Ω₀ (.seq s₀ s₁) (.done r Ω₁)
  | seqDiv {n : Nat} {Ω₀ : State} {s₀ s₁ : Stmt}
      (heval₀ : StepEvalStmtPlus prog (n + 1) Ω₀ s₀ .div) :
      StepEvalStmtPlus prog (n + 1) Ω₀ (.seq s₀ s₁) .div
  | ifTrue {n : Nat} {Ω Ω' : State} {op : Operand} {s₀ s₁ : Stmt} {res : StepResult}
      (hcond : EvalOpPlus Ω op .true Ω')
      (heval : StepEvalStmtPlus prog (n + 1) Ω' s₀ res) :
      StepEvalStmtPlus prog (n + 1) Ω (.ite op s₀ s₁) res
  | ifFalse {n : Nat} {Ω Ω' : State} {op : Operand} {s₀ s₁ : Stmt} {res : StepResult}
      (hcond : EvalOpPlus Ω op .false Ω')
      (heval : StepEvalStmtPlus prog (n + 1) Ω' s₁ res) :
      StepEvalStmtPlus prog (n + 1) Ω (.ite op s₀ s₁) res
  | matchSum {n : Nat} {Ω : State} {p : Place} {s₀ s₁ s : Stmt} {v : Val} {res : StepResult}
      (hread : ReadPlace Ω .imm p v)
      (hbranch : MatchBranch v s₀ s₁ s)
      (heval : StepEvalStmtPlus prog (n + 1) Ω s res) :
      StepEvalStmtPlus prog (n + 1) Ω (.matchSum p s₀ s₁) res
  | output {n : Nat} {Ω : State} {p : Place} {v v' : Val}
      (hread : ReadPlace Ω .imm p v)
      (hcopy : CopyVal .llbcPlus Ω v v') :
      StepEvalStmtPlus prog (n + 1) Ω (.output p) (.done .unit Ω)
  | assign {n : Nat} {Ω Ω' Ω'' : State} {p : Place} {rv : Rval} {h : Hole}
      {v v_p : Val} {u : Unnamed}
      (hrv : EvalRvalPlus Ω rv v Ω')
      (hres : ResolvePlace Ω' .mut p h)
      (hlook : Ω'.lookup h = some v_p)
      (hoverwrite : v_p.canOverwriteInAssign = Bool.true)
      (hupd : Ω'.update h v = some Ω'')
      (hfresh : Ω'' (.unnamed u) = none)
      (hsize_p : v_p.sizeof = p.ty.sizeof)
      (hsize_v : v.sizeof = p.ty.sizeof) :
      StepEvalStmtPlus prog (n + 1) Ω (.assign p rv) (.done .unit (Ω''.set (.unnamed u) v_p))
  | ret (n : Nat) (Ω : State) :
      StepEvalStmtPlus prog (n + 1) Ω .ret (.done .ret Ω)
  | panic (n : Nat) (Ω : State) :
      StepEvalStmtPlus prog (n + 1) Ω .panic (.done .panic Ω)
  | brk (n : Nat) (Ω : State) (i : Nat) :
      StepEvalStmtPlus prog (n + 1) Ω (.brk i) (.done (.brk i) Ω)
  | cont (n : Nat) (Ω : State) (i : Nat) :
      StepEvalStmtPlus prog (n + 1) Ω (.cont i) (.done (.cont i) Ω)
  | loopBreakInner {n : Nat} {Ω Ω' : State} {s : Stmt}
      (heval : StepEvalStmtPlus prog (n + 1) Ω s (.done (.brk 0) Ω')) :
      StepEvalStmtPlus prog (n + 1) Ω (.loop s) (.done .unit Ω')
  | loopBreakOuter {n : Nat} {Ω Ω' : State} {s : Stmt} {i : Nat}
      (heval : StepEvalStmtPlus prog (n + 1) Ω s (.done (.brk (i + 1)) Ω')) :
      StepEvalStmtPlus prog (n + 1) Ω (.loop s) (.done (.brk i) Ω')
  | loopContinueInner {n : Nat} {Ω₀ Ω₁ : State} {s : Stmt} {res : StepResult}
      (heval₁ : StepEvalStmtPlus prog (n + 1) Ω₀ s (.done (.cont 0) Ω₁))
      (heval₂ : StepEvalStmtPlus prog n Ω₁ (.loop s) res) :
      StepEvalStmtPlus prog (n + 1) Ω₀ (.loop s) res
  | loopContinueOuter {n : Nat} {Ω Ω' : State} {s : Stmt} {i : Nat}
      (heval : StepEvalStmtPlus prog (n + 1) Ω s (.done (.cont (i + 1)) Ω')) :
      StepEvalStmtPlus prog (n + 1) Ω (.loop s) (.done (.cont i) Ω')
  | loopPanic {n : Nat} {Ω Ω' : State} {s : Stmt}
      (heval : StepEvalStmtPlus prog (n + 1) Ω s (.done .panic Ω')) :
      StepEvalStmtPlus prog (n + 1) Ω (.loop s) (.done .panic Ω')
  | loopReturn {n : Nat} {Ω Ω' : State} {s : Stmt}
      (heval : StepEvalStmtPlus prog (n + 1) Ω s (.done .ret Ω')) :
      StepEvalStmtPlus prog (n + 1) Ω (.loop s) (.done .ret Ω')
  | loopDiv {n : Nat} {Ω : State} {s : Stmt}
      (heval : StepEvalStmtPlus prog (n + 1) Ω s .div) :
      StepEvalStmtPlus prog (n + 1) Ω (.loop s) .div
  | callRet {n : Nat} {Ω₀ Ω₁ Ω₂ Ω₃ Ω₄ Ω₅ : State}
      {dest : Place} {fnName : FunName} {args : List Operand} {fd : FunDecl}
      (hfd : prog.findFun? fnName = some fd)
      (hargs : PassArgsPlus Ω₀ (fd.shiftVars Ω₀.freshVarShift).params args Ω₁)
      (hinit : InitVars Ω₁ (((fd.shiftVars Ω₀.freshVarShift).retVar, (fd.shiftVars Ω₀.freshVarShift).retTy) ::
        (fd.shiftVars Ω₀.freshVarShift).locals) Ω₂)
      (hbody : StepEvalStmtPlus prog n Ω₂ (fd.shiftVars Ω₀.freshVarShift).body (.done .ret Ω₃))
      (hdrop : DropVars .llbcPlus Ω₃ ((fd.shiftVars Ω₀.freshVarShift).params ++ (fd.shiftVars Ω₀.freshVarShift).locals) Ω₄)
      (hpop : PopReturn .llbcPlus Ω₄ (fd.shiftVars Ω₀.freshVarShift).retVar (fd.shiftVars Ω₀.freshVarShift).retTy dest Ω₅) :
      StepEvalStmtPlus prog (n + 1) Ω₀ (.call dest fnName args) (.done .unit Ω₅)
  | callPanic {n : Nat} {Ω₀ Ω₁ Ω₂ Ω₃ : State}
      {dest : Place} {fnName : FunName} {args : List Operand} {fd : FunDecl}
      (hfd : prog.findFun? fnName = some fd)
      (hargs : PassArgsPlus Ω₀ (fd.shiftVars Ω₀.freshVarShift).params args Ω₁)
      (hinit : InitVars Ω₁ (((fd.shiftVars Ω₀.freshVarShift).retVar, (fd.shiftVars Ω₀.freshVarShift).retTy) ::
        (fd.shiftVars Ω₀.freshVarShift).locals) Ω₂)
      (hbody : StepEvalStmtPlus prog n Ω₂ (fd.shiftVars Ω₀.freshVarShift).body (.done .panic Ω₃)) :
      StepEvalStmtPlus prog (n + 1) Ω₀ (.call dest fnName args) (.done .panic Ω₃)
  | callDiv {n : Nat} {Ω₀ Ω₁ Ω₂ : State}
      {dest : Place} {fnName : FunName} {args : List Operand} {fd : FunDecl}
      (hfd : prog.findFun? fnName = some fd)
      (hargs : PassArgsPlus Ω₀ (fd.shiftVars Ω₀.freshVarShift).params args Ω₁)
      (hinit : InitVars Ω₁ (((fd.shiftVars Ω₀.freshVarShift).retVar, (fd.shiftVars Ω₀.freshVarShift).retTy) ::
        (fd.shiftVars Ω₀.freshVarShift).locals) Ω₂)
      (hbody : StepEvalStmtPlus prog n Ω₂ (fd.shiftVars Ω₀.freshVarShift).body .div) :
      StepEvalStmtPlus prog (n + 1) Ω₀ (.call dest fnName args) .div
  | of_stateRel {n : Nat} {Ω_l Ω_r : State} {s : Stmt} {res_r : StepResult}
      (hrel : StateRel Ω_l Ω_r)
      (heval : StepEvalStmtPlus prog n Ω_r s res_r) :
      StepEvalStmtPlus prog n Ω_l s res_r
  | ifSymTrue {n : Nat} {Ω Ω' : State} {op : Operand} {v : Val} {σ : SymId}
      {s₀ s₁ : Stmt} {res : StepResult}
      (hcond : EvalOp .llbcSharp Ω op v Ω')
      (hsym : v.stripLoans = .sym σ .bool)
      (heval : StepEvalStmtPlus prog (n + 1) (Ω'.substSym σ .true) s₀ res) :
      StepEvalStmtPlus prog (n + 1) Ω (.ite op s₀ s₁) res
  | matchSymLeft {n : Nat} {Ω : State} {p : Place} {v : Val} {σ σ₀ : SymId} {τ₀ τ₁ : Ty}
      {s₀ s₁ : Stmt} {res : StepResult}
      (hread : ReadPlace Ω .imm p v)
      (hsym : v.stripLoans = .sym σ (.sum τ₀ τ₁))
      (hfresh₀ : Ω.FreshSym σ₀)
      (heval : StepEvalStmtPlus prog (n + 1) (Ω.substSym σ (.left (.sym σ₀ τ₀) τ₁)) s₀ res) :
      StepEvalStmtPlus prog (n + 1) Ω (.matchSum p s₀ s₁) res
  | callSymRet {n : Nat} {Ω₀ Ω_n Ω_abs Ω' Ω_init Ω_ret : State}
      {dest : Place} {fnName : FunName} {args : List Operand} {fd : FunDecl}
      {argVals : List Val} {As : List RegionAbs} {v_out v_p : Val} {h : Hole} {u : Unnamed}
      (hfd : prog.findFun? fnName = some fd)
      (hargs : EvalArgs .llbcSharp Ω₀ args argVals Ω_n)
      (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As v_out)
      (habs : Ω_abs = Ω_n.pushAbsList As)
      (hres : ResolvePlace Ω_abs .mut dest h)
      (hlook : Ω_abs.lookup h = some v_p)
      (hoverwrite : v_p.canOverwriteInAssign = Bool.true)
      (hupd : Ω_abs.update h v_out = some Ω')
      (hfresh : Ω' (.unnamed u) = none)
      (hbody : StepEvalStmtPlus prog n Ω_init fd.body (.done .ret Ω_ret)) :
      StepEvalStmtPlus prog (n + 1) Ω₀ (.call dest fnName args) (.done .unit (Ω'.set (.unnamed u) v_p))
  | callSymPanic {n : Nat} {Ω₀ Ω_init Ω_panic : State}
      {dest : Place} {fnName : FunName} {args : List Operand} {fd : FunDecl}
      (hfd : prog.findFun? fnName = some fd)
      (hbody : StepEvalStmtPlus prog n Ω_init fd.body (.done .panic Ω_panic)) :
      StepEvalStmtPlus prog (n + 1) Ω₀ (.call dest fnName args) (.done .panic Ω_panic)
  | callSymDiv {n : Nat} {Ω₀ Ω_init : State}
      {dest : Place} {fnName : FunName} {args : List Operand} {fd : FunDecl}
      (hfd : prog.findFun? fnName = some fd)
      (hbody : StepEvalStmtPlus prog n Ω_init fd.body .div) :
      StepEvalStmtPlus prog (n + 1) Ω₀ (.call dest fnName args) .div

/-- **Theorem C.4 (`StepEvalStmt.preserves_rel`, Appendix C of arXiv:2404.02680)**:
    Combining Lemma C.1 (`EvalOp.preserves_rel`, `EvalRval.preserves_rel`),
    Lemma C.2 (`AssignSwapVar.preserves_rel`, `AssignWrite.preserves_rel`),
    and Lemma C.3 (`Reorg.preserves_rel`), step-indexed statement evaluation
    `StepEvalStmt .llbcPlus` preserves `StateRel`. -/
theorem StepEvalStmt.preserves_rel
    {prog : Prog} {n : Nat} {Ω_l Ω_r : State} {s : Stmt} {res_r : StepResult}
    (hrel : StateRel Ω_l Ω_r)
    (heval : StepEvalStmt .llbcPlus prog n Ω_r s res_r) :
    ∃ res_l, StepEvalStmtPlus prog n Ω_l s res_l ∧ StepResultRel res_l res_r := by
  induction heval generalizing Ω_l with
  | zero _ s₀ =>
    exact ⟨.div, .zero Ω_l s₀, .div⟩
  | reorg hreorg _ ih =>
    obtain ⟨Ω₁_l, hreorg_l, hrel₁⟩ := Reorg.preserves_rel hrel hreorg
    obtain ⟨res_l, heval_l, hres_rel⟩ := ih hrel₁
    exact ⟨res_l, .reorg hreorg_l heval_l, hres_rel⟩
  | skip n₀ _ =>
    exact ⟨.done .unit Ω_l, .skip n₀ Ω_l, .done hrel⟩
  | seqUnit _ _ ih₀ ih₁ =>
    obtain ⟨res₀_l, hs₀_l, hrel₀⟩ := ih₀ hrel
    cases hrel₀ with
    | done hrel₁ =>
      obtain ⟨res₁_l, hs₁_l, hrel₁'⟩ := ih₁ hrel₁
      exact ⟨res₁_l, .seqUnit hs₀_l hs₁_l, hrel₁'⟩
  | seqPropagate hr _ ih₀ =>
    obtain ⟨res₀_l, hs₀_l, hrel₀⟩ := ih₀ hrel
    cases hrel₀ with
    | done hrel₁ =>
      exact ⟨_, .seqPropagate hr hs₀_l, .done hrel₁⟩
  | seqDiv _ ih₀ =>
    obtain ⟨res₀_l, hs₀_l, hrel₀⟩ := ih₀ hrel
    cases hrel₀ with
    | div =>
      exact ⟨.div, .seqDiv hs₀_l, .div⟩
  | ifTrue hcond _ ih =>
    obtain ⟨v_l, Ω'_l, hcond_l, hval_rel⟩ := EvalOp.preserves_rel hrel hcond
    obtain ⟨rfl, hrel'⟩ := hval_rel.lit_inv
    obtain ⟨res_l, hs_l, hres_rel⟩ := ih hrel'
    exact ⟨res_l, .ifTrue hcond_l hs_l, hres_rel⟩
  | ifFalse hcond _ ih =>
    obtain ⟨v_l, Ω'_l, hcond_l, hval_rel⟩ := EvalOp.preserves_rel hrel hcond
    obtain ⟨rfl, hrel'⟩ := hval_rel.lit_inv
    obtain ⟨res_l, hs_l, hres_rel⟩ := ih hrel'
    exact ⟨res_l, .ifFalse hcond_l hs_l, hres_rel⟩
  | matchSum hread hbranch heval_b _ =>
    exact ⟨_, .of_stateRel hrel (.of_llbcPlus (.matchSum hread hbranch heval_b)), StepResultRel.refl _⟩
  | output hread hcopy =>
    exact ⟨_, .of_stateRel hrel (.of_llbcPlus (.output hread hcopy)), StepResultRel.refl _⟩
  | assign hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    obtain ⟨v_l, Ω'_l, hrv_l, hval_rel⟩ := EvalRval.preserves_rel hrel hrv
    have hwrite_r : AssignWrite _ _ _ _ :=
      ⟨_, _, _, _, hres, hlook, hoverwrite, hupd, hfresh, rfl, hsize_p, hsize_v⟩
    obtain ⟨_, ⟨h_l, v_p_l, Ω''_l, u_l, hres_l, hlook_l, hover_l, hupd_l, hfresh_l, rfl, hsize_p_l, hsize_v_l⟩, hrel_out⟩ :=
      AssignWrite.preserves_rel hval_rel hwrite_r
    exact ⟨_, .assign hrv_l hres_l hlook_l hover_l hupd_l hfresh_l hsize_p_l hsize_v_l, .done hrel_out⟩
  | ret n₀ _ =>
    exact ⟨.done .ret Ω_l, .ret n₀ Ω_l, .done hrel⟩
  | panic n₀ _ =>
    exact ⟨.done .panic Ω_l, .panic n₀ Ω_l, .done hrel⟩
  | brk n₀ _ i =>
    exact ⟨.done (.brk i) Ω_l, .brk n₀ Ω_l i, .done hrel⟩
  | cont n₀ _ i =>
    exact ⟨.done (.cont i) Ω_l, .cont n₀ Ω_l i, .done hrel⟩
  | loopBreakInner _ ih =>
    obtain ⟨res_l, hs_l, hres_rel⟩ := ih hrel
    cases hres_rel with
    | done hrel' =>
      exact ⟨_, .loopBreakInner hs_l, .done hrel'⟩
  | loopBreakOuter _ ih =>
    obtain ⟨res_l, hs_l, hres_rel⟩ := ih hrel
    cases hres_rel with
    | done hrel' =>
      exact ⟨_, .loopBreakOuter hs_l, .done hrel'⟩
  | loopContinueInner _ _ ih₁ ih₂ =>
    obtain ⟨res₁_l, hs₁_l, hrel₁⟩ := ih₁ hrel
    cases hrel₁ with
    | done hrel₁' =>
      obtain ⟨res₂_l, hs₂_l, hrel₂⟩ := ih₂ hrel₁'
      exact ⟨res₂_l, .loopContinueInner hs₁_l hs₂_l, hrel₂⟩
  | loopContinueOuter _ ih =>
    obtain ⟨res_l, hs_l, hres_rel⟩ := ih hrel
    cases hres_rel with
    | done hrel' =>
      exact ⟨_, .loopContinueOuter hs_l, .done hrel'⟩
  | loopPanic _ ih =>
    obtain ⟨res_l, hs_l, hres_rel⟩ := ih hrel
    cases hres_rel with
    | done hrel' =>
      exact ⟨_, .loopPanic hs_l, .done hrel'⟩
  | loopReturn _ ih =>
    obtain ⟨res_l, hs_l, hres_rel⟩ := ih hrel
    cases hres_rel with
    | done hrel' =>
      exact ⟨_, .loopReturn hs_l, .done hrel'⟩
  | loopDiv _ ih =>
    obtain ⟨res_l, hs_l, hres_rel⟩ := ih hrel
    cases hres_rel with
    | div =>
      exact ⟨.div, .loopDiv hs_l, .div⟩
  | callRet hfd hargs hinit _ hdrop hpop ih =>
    obtain ⟨Ω₁_l, hargs_l, hrel₁⟩ := PassArgs.preserves_rel hrel hargs
    obtain ⟨Ω₂_l, hinit_l, hrel₂⟩ := hinit.preserves_rel hrel₁
    obtain ⟨res₃_l, hbody_l, hrel₃⟩ := ih hrel₂
    cases hrel₃ with
    | done hrel₃' =>
      obtain ⟨Ω₄_l, hdrop_l, hrel₄⟩ := hdrop.preserves_rel hrel₃'
      obtain ⟨Ω₅_l, hpop_l, hrel₅⟩ := hpop.preserves_rel hrel₄
      rw [← hrel.freshVarShift_eq] at hargs_l hinit_l hbody_l hdrop_l hpop_l
      exact ⟨_, .callRet hfd hargs_l hinit_l hbody_l hdrop_l hpop_l, .done hrel₅⟩
  | callPanic hfd hargs hinit _ ih =>
    obtain ⟨Ω₁_l, hargs_l, hrel₁⟩ := PassArgs.preserves_rel hrel hargs
    obtain ⟨Ω₂_l, hinit_l, hrel₂⟩ := hinit.preserves_rel hrel₁
    obtain ⟨res₃_l, hbody_l, hrel₃⟩ := ih hrel₂
    cases hrel₃ with
    | done hrel₃' =>
      rw [← hrel.freshVarShift_eq] at hargs_l hinit_l hbody_l
      exact ⟨_, .callPanic hfd hargs_l hinit_l hbody_l, .done hrel₃'⟩
  | callDiv hfd hargs hinit _ ih =>
    obtain ⟨Ω₁_l, hargs_l, hrel₁⟩ := PassArgs.preserves_rel hrel hargs
    obtain ⟨Ω₂_l, hinit_l, hrel₂⟩ := hinit.preserves_rel hrel₁
    obtain ⟨res₃_l, hbody_l, hrel₃⟩ := ih hrel₂
    cases hrel₃ with
    | div =>
      rw [← hrel.freshVarShift_eq] at hargs_l hinit_l hbody_l
      exact ⟨.div, .callDiv hfd hargs_l hinit_l hbody_l, .div⟩

theorem StepEvalStmtPlus.preserves_rel
    {prog : Prog} {n : Nat} {Ω_l Ω_r : State} {s : Stmt} {res_r : StepResult}
    (hrel : StateRel Ω_l Ω_r)
    (heval : StepEvalStmtPlus prog n Ω_r s res_r) :
    ∃ res_l, StepEvalStmtPlus prog n Ω_l s res_l ∧ StepResultRel res_l res_r :=
  ⟨res_r, .of_stateRel hrel heval, StepResultRel.refl res_r⟩

/-- Divergence in `StepEvalStmtPlus`. -/
def DivergesPlus (prog : Prog) (Ω : State) (s : Stmt) : Prop :=
  ∀ n : Nat, StepEvalStmtPlus prog n Ω s .div

/-- **Divergence Preservation (`Diverges.preserves_rel`, Appendix C of arXiv:2404.02680)**:
    If `StateRel Ω_l Ω_r` and `s` diverges from `Ω_r` in `LLBC+`, then `s` diverges from `Ω_l` in `LLBC+`. -/
theorem Diverges.preserves_rel
    {prog : Prog} {Ω_l Ω_r : State} {s : Stmt}
    (hrel : StateRel Ω_l Ω_r)
    (hdiv : Diverges .llbcPlus prog Ω_r s) :
    DivergesPlus prog Ω_l s := by
  intro n
  obtain ⟨res_l, heval_l, hres_rel⟩ := StepEvalStmt.preserves_rel hrel (hdiv n)
  cases hres_rel with
  | div => exact heval_l

end LeanDev.LLBCSharp
