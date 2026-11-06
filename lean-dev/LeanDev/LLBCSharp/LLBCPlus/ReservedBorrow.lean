import LeanDev.LLBCSharp.LLBCPlus.Copy
import LeanDev.LLBCSharp.LLBCPlus.MutBorrow
import LeanDev.LLBCSharp.Reborrow.SBInsideStep

namespace LeanDev.LLBCSharp

/-! ### Part 4B: Shared Fresh-Loan Combinator and `Hole` Wrapping Algebra -/

theorem State.substLoan_set_comm (Ω : State) (id : Ident) (w : Val) (ℓ_new ℓ_old : Loan) :
    (Ω.set id w).substLoan ℓ_new ℓ_old = (Ω.substLoan ℓ_new ℓ_old).set id (w.substLoan ℓ_new ℓ_old) := by
  apply State.ext
  · intro id'
    simp only [State.substLoan_apply, State.set_apply]
    split <;> rfl
  · rfl

private theorem State.findAbs?_substLoan (Ω : State) (absId : AbsId) (ℓ_new ℓ_old : Loan) :
    (Ω.substLoan ℓ_new ℓ_old).findAbs? absId = (Ω.findAbs? absId).map (RegionAbs.substLoan ℓ_new ℓ_old) := by
  simp only [State.findAbs?, State.substLoan]
  generalize Ω.abs = As
  induction As with
  | nil => rfl
  | cons A As ih =>
    simp only [List.map, List.find?]
    have hid : (A.substLoan ℓ_new ℓ_old).absId = A.absId := rfl
    rw [hid]
    split
    · rfl
    · exact ih

theorem State.substLoan_updateAbsVals_comm (Ω : State) (absId : AbsId) (vals' : List Val)
    (ℓ_new ℓ_old : Loan) :
    (Ω.updateAbsVals absId vals').substLoan ℓ_new ℓ_old =
      (Ω.substLoan ℓ_new ℓ_old).updateAbsVals absId (vals'.map (Val.substLoan ℓ_new ℓ_old)) := by
  apply State.ext
  · intro _; rfl
  · simp only [State.substLoan, State.updateAbsVals]
    generalize Ω.abs = As
    induction As with
    | nil => rfl
    | cons A As ih =>
      simp only [List.map_cons]
      have hid : (A.substLoan ℓ_new ℓ_old).absId = A.absId := rfl
      rw [hid, ih]
      split <;> rfl

theorem State.lookup_substLoan_eq (Ω : State) (h : Hole) (ℓ_new ℓ_old : Loan) :
    (Ω.substLoan ℓ_new ℓ_old).lookup h = (Ω.lookup h).map (Val.substLoan ℓ_new ℓ_old) := by
  induction h with
  | id i => simp [State.lookup]
  | abs absId idx =>
    simp only [State.lookup, State.findAbs?_substLoan]
    cases Ω.findAbs? absId with
    | none => rfl
    | some A => simp [RegionAbs.substLoan]
  | step h δ ih =>
    cases δ <;> simp only [State.lookup, ih]
    all_goals
      cases Ω.lookup h with
      | none => rfl
      | some u => cases u <;> rfl

theorem State.update_substLoan_comm {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') (ℓ_new ℓ_old : Loan) :
    (Ω.substLoan ℓ_new ℓ_old).update h (w.substLoan ℓ_new ℓ_old) = some (Ω'.substLoan ℓ_new ℓ_old) := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    simp [State.update, State.substLoan_set_comm]
  | abs absId idx =>
    simp only [State.update] at hupd ⊢
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      rename_i hlt
      simp only [Option.some.injEq] at hupd
      subst hupd
      rw [State.findAbs?_substLoan, hfind]
      simp only [Option.map, RegionAbs.substLoan, List.length_map, hlt, ↓reduceIte,
        State.substLoan_updateAbsVals_comm, List.map_set]
  | step h δ ih =>
    cases δ <;> simp only [State.update] at hupd ⊢
    all_goals
      split at hupd <;> try contradiction
      rename_i hmatch
      rw [State.lookup_substLoan_eq, hmatch]
      exact ih hupd


theorem Val.not_containsLoan_of_lookup_freshLoan {Ω : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) (hlook : Ω.lookup h = some v) :
    v.containsLoan ℓ = Bool.false := by
  cases hc : v.containsLoan ℓ with
  | false => rfl
  | true =>
    exfalso
    apply hfresh
    exact (State.containsLoan_iff_anyValTree Ω ℓ).mpr
      (State.AnyValTree.of_lookup hlook ((Val.containsLoan_iff_treeSum_fLoanAny v ℓ).mp hc))

theorem State.substLoan_of_update_loanShr_fresh {Ω Ω_ℓ Ω_r' : State} {h : Hole} {v : Val}
    {ℓ ℓ_r : Loan}
    (hfresh : Ω.FreshLoan ℓ)
    (hlook : Ω.lookup h = some v)
    (hupd_ℓ : Ω.update h (.loanShr ℓ v) = some Ω_ℓ)
    (hupd_r : Ω.update h (.loanShr ℓ_r v) = some Ω_r') :
    Ω_ℓ.substLoan ℓ_r ℓ = Ω_r' := by
  have hv_no : v.containsLoan ℓ = Bool.false := Val.not_containsLoan_of_lookup_freshLoan hfresh hlook
  have hcomm := State.update_substLoan_comm hupd_ℓ ℓ_r ℓ
  rw [State.substLoan_eq_self_of_freshLoan' hfresh ℓ_r] at hcomm
  simp only [Val.substLoan, beq_self_eq_true, ↓reduceIte,
    Val.substLoan_eq_self_of_containsLoan_false' hv_no ℓ_r] at hcomm
  rw [hupd_r] at hcomm
  exact Option.some.inj hcomm.symm

theorem State.freshLoan_of_update_loanShr_ne {Ω Ω' : State} {h : Hole} {v : Val}
    {ℓ ℓ' : Loan}
    (hfresh : Ω.FreshLoan ℓ')
    (hlook : Ω.lookup h = some v)
    (hne : ℓ' ≠ ℓ)
    (hupd : Ω.update h (.loanShr ℓ v) = some Ω') :
    Ω'.FreshLoan ℓ' := by
  intro hcon
  apply hfresh
  rw [State.containsLoan_iff_anyValTree] at hcon ⊢
  have hbeq : (ℓ' == ℓ) = Bool.false := beq_false_of_ne hne
  rcases State.AnyValTree.of_update hupd hcon with hΩ | hw
  · exact hΩ
  · simp only [Val.treeSum, fLoanAny, hbeq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hw
    exact State.AnyValTree.of_lookup hlook hw

theorem finish_sharedLoan_fresh
    {mkBor : Loan → Val}
    (hmk_subst : ∀ ℓ ℓ', (mkBor ℓ).substLoan ℓ' ℓ = mkBor ℓ')
    (hmk_loan_ne : ∀ ℓ ℓ', ℓ' ≠ ℓ → (mkBor ℓ).containsLoan ℓ' = Bool.false)
    (hmk_no_lm : ∀ ℓ ℓ', (mkBor ℓ).containsLoanMut ℓ' = Bool.false)
    (hmk_no_bm : ∀ ℓ ℓ', (mkBor ℓ).containsBorrowMut ℓ' = Bool.false)
    {Ω_l Ω_r Ω'_r : State} {h_l h_r : Hole} {v_l v_r : Val} {ℓ_r : Loan}
    (hlook_l : Ω_l.lookup h_l = some v_l)
    (hnot_l : ∀ ℓ₀ w, v_l ≠ .loanShr ℓ₀ w)
    (hlook_r : Ω_r.lookup h_r = some v_r)
    (hfresh_r : Ω_r.FreshLoan ℓ_r)
    (hupd_r : Ω_r.update h_r (.loanShr ℓ_r v_r) = some Ω'_r)
    (bound : Nat)
    (hstep : ∀ ℓ : Loan, Ω_l.FreshLoan ℓ → Ω_r.FreshLoan ℓ → bound ≤ ℓ →
      ∀ Ω'_l Ω'_r_ℓ,
        Ω_l.update h_l (.loanShr ℓ v_l) = some Ω'_l →
        Ω_r.update h_r (.loanShr ℓ v_r) = some Ω'_r_ℓ →
        ∀ x : Var, Ω_l (.var x) = none → Ω_r (.var x) = none →
          StateRel (Ω'_l.set (.var x) (mkBor ℓ)) (Ω'_r_ℓ.set (.var x) (mkBor ℓ))) :
    ∃ v'_l ℓ_l Ω'_l,
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update h_l v'_l = some Ω'_l ∧
      ValStateRel (mkBor ℓ_l) Ω'_l (mkBor ℓ_r) Ω'_r := by
  let ℓ : Loan := max (Ω_l.maxLoan + 1) (max (Ω_r.maxLoan + 1) (max (ℓ_r + 1) bound))
  have hlt_l : Ω_l.maxLoan < ℓ := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
  have hmr : max (Ω_r.maxLoan + 1) (max (ℓ_r + 1) bound) ≤ ℓ := Nat.le_max_right _ _
  have hlt_r : Ω_r.maxLoan < ℓ := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_max_left _ _) hmr)
  have hmr2 : max (ℓ_r + 1) bound ≤ ℓ := Nat.le_trans (Nat.le_max_right _ _) hmr
  have hlt_ℓr : ℓ_r < ℓ := Nat.lt_of_lt_of_le (Nat.lt_succ_self ℓ_r) (Nat.le_trans (Nat.le_max_left _ _) hmr2)
  have hle_b : bound ≤ ℓ := Nat.le_trans (Nat.le_max_right _ _) hmr2
  have hne_r_ℓ : ℓ_r ≠ ℓ := Nat.ne_of_lt hlt_ℓr
  have hfresh_ℓ_l : Ω_l.FreshLoan ℓ := State.freshLoan_of_maxLoan_lt hlt_l
  have hfresh_ℓ_r : Ω_r.FreshLoan ℓ := State.freshLoan_of_maxLoan_lt hlt_r
  obtain ⟨Ω'_l, hupd_ℓ_l, _⟩ := State.update_lookup_self hlook_l (.loanShr ℓ v_l)
  obtain ⟨Ω'_r_ℓ, hupd_ℓ_r, hlook_ℓ_r⟩ := State.update_lookup_self hlook_r (.loanShr ℓ v_r)
  let shift : Nat := max Ω_l.freshVarShift (max Ω_r.freshVarShift (max Ω'_l.freshVarShift Ω'_r.freshVarShift))
  let x₀ : Var := shiftVar shift default
  have hx₀_l : Ω_l (.var x₀) = none := State.fresh_of_freshVarShift_le (Nat.le_max_left _ _) default
  have hxmr1 : max Ω_r.freshVarShift (max Ω'_l.freshVarShift Ω'_r.freshVarShift) ≤ shift := Nat.le_max_right _ _
  have hx₀_r : Ω_r (.var x₀) = none := State.fresh_of_freshVarShift_le (Nat.le_trans (Nat.le_max_left _ _) hxmr1) default
  have hxmr2 : max Ω'_l.freshVarShift Ω'_r.freshVarShift ≤ shift := Nat.le_trans (Nat.le_max_right _ _) hxmr1
  have hx₀_l' : Ω'_l (.var x₀) = none := State.fresh_of_freshVarShift_le (Nat.le_trans (Nat.le_max_left _ _) hxmr2) default
  have hx₀_r' : Ω'_r (.var x₀) = none := State.fresh_of_freshVarShift_le (Nat.le_trans (Nat.le_max_right _ _) hxmr2) default
  have hrel_ℓ := hstep ℓ hfresh_ℓ_l hfresh_ℓ_r hle_b Ω'_l Ω'_r_ℓ hupd_ℓ_l hupd_ℓ_r x₀ hx₀_l hx₀_r
  have hfresh_set_r : (Ω'_r_ℓ.set (.var x₀) (mkBor ℓ)).FreshLoan ℓ_r :=
    State.FreshLoan.set_of_false
      (State.freshLoan_of_update_loanShr_ne hfresh_r hlook_r hne_r_ℓ hupd_ℓ_r)
      (.var x₀) (hmk_loan_ne ℓ ℓ_r hne_r_ℓ)
  have hne_root_r : h_r.root ≠ .id (.var x₀) := State.root_ne_id_of_lookup_of_eq_none hlook_r hx₀_r
  have hlook_set_r : (Ω'_r_ℓ.set (.var x₀) (mkBor ℓ)).lookup h_r = some (.loanShr ℓ v_r) := by
    rw [State.lookup_set_ne_root _ _ hne_root_r, hlook_ℓ_r]
  have hshr_set : (Ω'_r_ℓ.set (.var x₀) (mkBor ℓ)).containsLoanShr ℓ :=
    (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
      (State.AnyValTree.of_lookup hlook_set_r (by simp [Val.treeSum, fLoanShr]))
  have hno_lm_r : ¬ Ω'_r_ℓ.containsLoanMut ℓ := by
    intro hlm
    apply hfresh_ℓ_r; apply State.containsLoan_of_containsLoanMut
    rw [State.containsLoanMut_iff_anyValTree] at hlm ⊢
    rcases State.AnyValTree.of_update hupd_ℓ_r hlm with hΩ | hw
    · exact hΩ
    · simp only [Val.treeSum, fLoanMut, Nat.zero_add] at hw
      exact State.AnyValTree.of_lookup hlook_r hw
  have hno_bm_r : ¬ Ω'_r_ℓ.containsBorrowMut ℓ := by
    intro hbm
    apply hfresh_ℓ_r; apply State.containsLoan_of_containsBorrowMut
    rw [State.containsBorrowMut_iff_anyValTree] at hbm ⊢
    rcases State.AnyValTree.of_update hupd_ℓ_r hbm with hΩ | hw
    · exact hΩ
    · simp only [Val.treeSum, fBorMut, Nat.zero_add] at hw
      exact State.AnyValTree.of_lookup hlook_r hw
  have hvalid : (Ω'_r_ℓ.set (.var x₀) (mkBor ℓ)).ValidSubstLoan ℓ :=
    Or.inr ⟨hshr_set,
      State.not_containsLoanMut_set_of_false hno_lm_r (.var x₀) (hmk_no_lm ℓ ℓ),
      State.not_containsBorrowMut_set_of_false hno_bm_r (.var x₀) (hmk_no_bm ℓ ℓ)⟩
  have hsubst_eq : (Ω'_r_ℓ.set (.var x₀) (mkBor ℓ)).substLoan ℓ_r ℓ = Ω'_r.set (.var x₀) (mkBor ℓ_r) := by
    rw [State.substLoan_set_comm, State.substLoan_of_update_loanShr_fresh hfresh_ℓ_r hlook_r hupd_ℓ_r hupd_r,
        hmk_subst ℓ ℓ_r]
  have hrel_final : StateRel (Ω'_l.set (.var x₀) (mkBor ℓ)) (Ω'_r.set (.var x₀) (mkBor ℓ_r)) := by
    have hs := hrel_ℓ.trans (StateRel.substLoan hfresh_set_r hvalid)
    rwa [hsubst_eq] at hs
  exact ⟨.loanShr ℓ v_l, ℓ, Ω'_l, Or.inr ⟨hnot_l, hfresh_ℓ_l, rfl⟩, hupd_ℓ_l,
    ValStateRel.of_set_fresh_var hx₀_l' hx₀_r' hrel_final⟩

/-- When `h_t` in `Ω` (holding `v_t`) is wrapped into `.loanShr ℓ v_t` (giving `Ω_w`), any hole
    `h₀ = h_t.append vh` (including `vh = .here`) relocates to `(h_t.step .loanShr).append vh`
    with identical lookup and commuting update. -/
theorem State.wrapLoanShr_prefix_lookup_update
    {Ω Ω_w Ω₁ : State} {h_t : Hole} {vh : ValHole} {v_t w₀ : Val} (ℓ : Loan)
    (hlook_t : Ω.lookup h_t = some v_t)
    (hupd_w : Ω.update h_t (.loanShr ℓ v_t) = some Ω_w)
    (hupd₀ : Ω.update (h_t.append vh) w₀ = some Ω₁) :
    ∃ v_t' Ω₁_w,
      v_t.update vh w₀ = some v_t' ∧
      Ω₁.lookup h_t = some v_t' ∧
      Ω_w.lookup ((h_t.step .loanShr).append vh) = Ω.lookup (h_t.append vh) ∧
      Ω₁.update h_t (.loanShr ℓ v_t') = some Ω₁_w ∧
      Ω_w.update ((h_t.step .loanShr).append vh) w₀ = some Ω₁_w := by
  obtain ⟨v_t', hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_t vh hupd₀
  have hlook₁_t : Ω₁.lookup h_t = some v_t' := State.lookup_of_update hΩ_upd
  have hlook_w_t : Ω_w.lookup h_t = some (.loanShr ℓ v_t) := State.lookup_of_update hupd_w
  have hlook_w_step : Ω_w.lookup (h_t.step .loanShr) = some v_t := by
    simp [State.lookup, hlook_w_t]
  have hlook_eq : Ω_w.lookup ((h_t.step .loanShr).append vh) = Ω.lookup (h_t.append vh) := by
    rw [State.lookup_append hlook_w_step vh, State.lookup_append hlook_t vh]
  obtain ⟨Ω₁_w, hupd₁_w, _⟩ := State.update_lookup_self hlook₁_t (.loanShr ℓ v_t')
  have hupd_w_step : Ω_w.update (h_t.step .loanShr) v_t' = some Ω₁_w := by
    simp only [State.update, hlook_w_t, State.update_idem hupd_w, ← State.update_idem hΩ_upd, hupd₁_w]
  have hupd_w_app : Ω_w.update ((h_t.step .loanShr).append vh) w₀ = some Ω₁_w := by
    rw [State.update_append hlook_w_step vh hv_upd]
    exact hupd_w_step
  exact ⟨v_t', Ω₁_w, hv_upd, hlook₁_t, hlook_eq, hupd₁_w, hupd_w_app⟩

/-- When `h₀` is disjoint from `h_t`, wrapping `h_t` in `.loanShr ℓ v_t` commutes with updating `h₀`. -/
theorem State.wrapLoanShr_disjoint_lookup_update
    {Ω Ω_w Ω₁ : State} {h_t h₀ : Hole} {v_t w₀ : Val} (ℓ : Loan)
    (hdisj : h₀.Disjoint h_t)
    (hlook_t : Ω.lookup h_t = some v_t)
    (hupd_w : Ω.update h_t (.loanShr ℓ v_t) = some Ω_w)
    (hupd₀ : Ω.update h₀ w₀ = some Ω₁) :
    ∃ Ω₁_w,
      Ω₁.lookup h_t = some v_t ∧
      Ω_w.lookup h₀ = Ω.lookup h₀ ∧
      Ω₁.update h_t (.loanShr ℓ v_t) = some Ω₁_w ∧
      Ω_w.update h₀ w₀ = some Ω₁_w := by
  have hlook₁_t : Ω₁.lookup h_t = some v_t := by
    rw [State.lookup_of_update_disjoint hdisj hupd₀, hlook_t]
  have hlook_w₀ : Ω_w.lookup h₀ = Ω.lookup h₀ :=
    State.lookup_of_update_disjoint (Hole.disjoint_symm.mp hdisj) hupd_w
  obtain ⟨Ω₁_w, h₁, h₂⟩ := State.update_comm_of_disjoint (Hole.disjoint_symm.mp hdisj) hupd_w hupd₀
  exact ⟨Ω₁_w, hlook₁_t, hlook_w₀, h₂, h₁⟩

/-- Any hole `h₀` holding an atomic value in `Ω` (while `Ω.lookup h_t = some v_t`) is either inside `h_t`
    (`h₀ = h_t.append vh`) or disjoint from `h_t`. -/
theorem Hole.prefix_or_disjoint_of_lookup_isAtomic
    {Ω : State} {h_t h₀ : Hole} {v_t u₀ : Val}
    (hlook_t : Ω.lookup h_t = some v_t)
    (hlook₀ : Ω.lookup h₀ = some u₀)
    (hatom : u₀.IsAtomic) :
    (∃ vh : ValHole, h₀ = h_t.append vh) ∨ h₀.Disjoint h_t := by
  by_cases hp : h_t.IsPrefixOf h₀
  · exact Or.inl (Hole.isPrefixOf_iff_append.mp hp)
  · right
    refine ⟨fun hp₀ => ?_, hp⟩
    obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp₀
    rw [State.lookup_append hlook₀ vh] at hlook_t
    obtain ⟨rfl, _⟩ := Val.lookup_eq_of_isAtomic hatom hlook_t
    exact hp (Hole.isPrefixOf_refl h₀)

theorem Hole.absId?_append' (h : Hole) (vh : ValHole) :
    (h.append vh).absId? = h.absId? := by
  induction vh with
  | here => rfl
  | step _ _ ih => exact ih

/-- Any hole `h₀` holding `.bot` or `.loanMut` in `Ω` is disjoint from any hole `h` holding a value
    with `canTakeImmBor = true`. -/
theorem Hole.disjoint_of_canTakeImmBor_bad_atomic
    {Ω : State} {h₀ h : Hole} {u₀ v : Val}
    (hlook₀ : Ω.lookup h₀ = some u₀)
    (hatom₀ : u₀.IsAtomic)
    (hbad₀ : u₀.canTakeImmBor = Bool.false)
    (hlook_h : Ω.lookup h = some v)
    (himm : v.canTakeImmBor = Bool.true) :
    h₀.Disjoint h := by
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rw [State.lookup_append hlook₀ vh] at hlook_h
    obtain ⟨_, rfl⟩ := Val.lookup_eq_of_isAtomic hatom₀ hlook_h
    rw [himm] at hbad₀; cases hbad₀
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rw [State.lookup_append hlook_h vh] at hlook₀
    have hu := Val.canTakeImmBor_of_lookup_priv himm hlook₀
    rw [hu] at hbad₀; cases hbad₀

/-- Any hole `h₀ ≠ h` holding `.loanShr` is disjoint from `h` when `h.insideSharedValue = false`
    UNLESS `h` is a strict prefix of `h₀` (`h₀ = h.append vh`). In particular, `h₀` is never a
    strict prefix of `h`. -/
theorem Hole.not_strict_prefix_of_loanShr_not_insideSharedValue
    {Ω : State} {h₀ h : Hole} {ℓ₀ : Loan} {w₀ v : Val}
    (hlook₀ : Ω.lookup h₀ = some (.loanShr ℓ₀ w₀))
    (hlook_h : Ω.lookup h = some v)
    (hnotShr : h.insideSharedValue = Bool.false)
    (hp : h₀.IsPrefixOf h) :
    h₀ = h := by
  obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
  · rfl
  · rw [State.lookup_append hlook₀, Val.lookup_prepend] at hlook_h
    cases δ₀ <;> simp [Val.lookup] at hlook_h
    rw [Hole.append_prepend, Hole.insideSharedValue_step_loanShr_append] at hnotShr
    cases hnotShr

theorem State.noMixedLoans_of_update_loanShr_fresh
    {Ω Ω' : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hno : Ω.NoMixedLoans)
    (hfresh : Ω.FreshLoan ℓ)
    (hlook : Ω.lookup h = some v)
    (hupd : Ω.update h (.loanShr ℓ v) = some Ω') :
    Ω'.NoMixedLoans := by
  intro ℓ' hshr
  have hlm_imp : Ω'.containsLoanMut ℓ' → Ω.containsLoanMut ℓ' := by
    intro hlm
    rw [State.containsLoanMut_iff_anyValTree] at hlm ⊢
    rcases State.AnyValTree.of_update hupd hlm with hΩ | hw
    · exact hΩ
    · simp only [Val.treeSum, fLoanMut, Nat.zero_add] at hw
      exact State.AnyValTree.of_lookup hlook hw
  have hbm_imp : Ω'.containsBorrowMut ℓ' → Ω.containsBorrowMut ℓ' := by
    intro hbm
    rw [State.containsBorrowMut_iff_anyValTree] at hbm ⊢
    rcases State.AnyValTree.of_update hupd hbm with hΩ | hw
    · exact hΩ
    · simp only [Val.treeSum, fBorMut, Nat.zero_add] at hw
      exact State.AnyValTree.of_lookup hlook hw
  by_cases heq : ℓ' = ℓ
  · subst heq
    exact ⟨fun hlm => hfresh (State.containsLoan_of_containsLoanMut (hlm_imp hlm)),
      fun hbm => hfresh (State.containsLoan_of_containsBorrowMut (hbm_imp hbm))⟩
  · have hbeq : (ℓ' == ℓ) = Bool.false := beq_false_of_ne heq
    have hshr_Ω : Ω.containsLoanShr ℓ' := by
      rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
      rcases State.AnyValTree.of_update hupd hshr with hΩ | hw
      · exact hΩ
      · simp only [Val.treeSum, fLoanShr, hbeq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hw
        exact State.AnyValTree.of_lookup hlook hw
    exact ⟨fun hlm => (hno ℓ' hshr_Ω).1 (hlm_imp hlm),
      fun hbm => (hno ℓ' hshr_Ω).2 (hbm_imp hbm)⟩

/-- Unified combiner for `reservedBorrow_aux` whenever `h` (`h.insideAbs = false`) is disjoint from
    the `StateRel` step (`Ω_r.lookup h = Ω_l.lookup h`): reduces BOTH the Existing and Fresh branches
    of `SharedLoanStep` to a single obligation on `(Ω'_l, Ω'_r)` where both states already contain
    `.loanShr ℓ w` at `h`! -/
abbrev mkBor (isShr : Bool) (ℓ : Loan) (τ : Ty) : Val :=
  match isShr with
  | true => .borrowShr ℓ τ
  | false => .borrowRes ℓ τ

@[simp] theorem mkBor_substLoan (isShr : Bool) (ℓ_new ℓ_old ℓ : Loan) (τ : Ty) :
  (mkBor isShr ℓ τ).substLoan ℓ_new ℓ_old = mkBor isShr (if ℓ == ℓ_old then ℓ_new else ℓ) τ := by cases isShr <;> rfl

@[simp] theorem mkBor_containsLoan (isShr : Bool) (ℓ ℓ' : Loan) (τ : Ty) (hne : ℓ' ≠ ℓ) :
  (mkBor isShr ℓ τ).containsLoan ℓ' = Bool.false := by cases isShr <;> simp [Val.containsLoan, hne]

@[simp] theorem mkBor_containsLoanMut (isShr : Bool) (ℓ ℓ' : Loan) (τ : Ty) :
  (mkBor isShr ℓ τ).containsLoanMut ℓ' = Bool.false := by cases isShr <;> rfl

@[simp] theorem mkBor_containsBorrowMut (isShr : Bool) (ℓ ℓ' : Loan) (τ : Ty) :
  (mkBor isShr ℓ τ).containsBorrowMut ℓ' = Bool.false := by cases isShr <;> rfl

@[simp] theorem mkBor_containsSym (isShr : Bool) (ℓ : Loan) (τ : Ty) (σ : SymId) :
  (mkBor isShr ℓ τ).containsSym σ = Bool.false := by cases isShr <;> rfl

@[simp] theorem mkBor_containsLoanShr (isShr : Bool) (ℓ ℓ' : Loan) (τ : Ty) :
  (mkBor isShr ℓ τ).containsLoanShr ℓ' = Bool.false := by cases isShr <;> rfl

@[simp] theorem mkBor_containsBorrowShrRes (isShr : Bool) (ℓ ℓ' : Loan) (τ : Ty) (hne : ℓ' ≠ ℓ) :
  (mkBor isShr ℓ τ).containsBorrowShrRes ℓ' = Bool.false := by cases isShr <;> simp [Val.containsBorrowShrRes, hne]

theorem isAtomic_mkBor (isShr : Bool) (ℓ : Loan) (τ : Ty) :
  (mkBor isShr ℓ τ).IsAtomic := by cases isShr <;> intro δ <;> cases δ <;> rfl

theorem RewriteBorrowShrRes.step_mkBor (isShr : Bool) {ℓ₀ ℓ₁ : Loan} {τ : Ty} {Ω₀ Ω₁ Ω₂ : State} {h : Hole}
    (hprev : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁)
    (hlook : Ω₁.lookup h = some (mkBor isShr ℓ₀ τ))
    (hupd : Ω₁.update h (mkBor isShr ℓ₁ τ) = some Ω₂)
    (huniq : h.UniqueAbsIn Ω₁ := by trivial) :
    RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₂ := by
  cases isShr
  · exact RewriteBorrowShrRes.stepRes hprev hlook hupd huniq
  · exact RewriteBorrowShrRes.stepShr hprev hlook hupd huniq

theorem ValStateRel.mkBor_congr (isShr : Bool) {ℓ_l ℓ_r : Loan} {τ_l τ_r : Ty} {Ω_l Ω_r : State}
    (hrel : ValStateRel (mkBor isShr ℓ_l τ_l) Ω_l (mkBor isShr ℓ_r τ_l) Ω_r)
    (hty : EqUpToRegions τ_l τ_r) :
    ValStateRel (mkBor isShr ℓ_l τ_l) Ω_l (mkBor isShr ℓ_r τ_r) Ω_r := by
  intro x hx_l hx_r
  refine (hrel x hx_l hx_r).trans ?_
  have hlook : (Ω_r.set (.var x) (mkBor isShr ℓ_r τ_l)).lookup (.id (.var x)) =
      some (mkBor isShr ℓ_r τ_l) := by simp [State.lookup]
  have hupd : (Ω_r.set (.var x) (mkBor isShr ℓ_r τ_l)).update (.id (.var x)) (mkBor isShr ℓ_r τ_r) =
      some (Ω_r.set (.var x) (mkBor isShr ℓ_r τ_r)) := by simp [State.update, State.set_set_self]
  cases isShr
  · exact StateRel.borrowCongr (Or.inr ⟨rfl, rfl⟩) hlook hupd hty trivial
  · exact StateRel.borrowCongr (Or.inl ⟨rfl, rfl⟩) hlook hupd hty trivial

theorem finish_shrResBorrow_disjoint
    (isShr : Bool) {τ_bor : Ty}
    {Ω_l Ω_r Ω'_r : State} {h : Hole} {v_l v_r v'_r : Val} {ℓ_r : Loan}
    (hnotAbs : h.insideAbs = Bool.false)
    (hnoMixed : Ω_l.NoMixedLoans)
    (hlook_l : Ω_l.lookup h = some v_l)
    (hlook_r : Ω_r.lookup h = some v_r)
    (hlook_eq : Ω_r.lookup h = Ω_l.lookup h)
    (hloan_r : SharedLoanStep Ω_r v_r v'_r ℓ_r)
    (hupd_r : Ω_r.update h v'_r = some Ω'_r)
    (bound : Nat)
    (hlift : ∀ {ℓ : Loan} {w : Val} {Ω_a Ω_b : State} (x : Var),
      Ω_l.update h (.loanShr ℓ w) = some Ω_a →
      Ω_r.update h (.loanShr ℓ w) = some Ω_b →
      Ω_a.lookup h = some (.loanShr ℓ w) →
      Ω_b.lookup h = some (.loanShr ℓ w) →
      Ω_a.NoMixedLoans →
      Ω_a (.var x) = none →
      Ω_b (.var x) = none →
      (Ω_a = Ω_l ∧ Ω_b = Ω_r ∨ w = v_l ∧ bound ≤ ℓ ∧ Ω_l.FreshLoan ℓ ∧ Ω_r.FreshLoan ℓ) →
      StateRel (Ω_a.set (.var x) (mkBor isShr ℓ τ_bor)) (Ω_b.set (.var x) (mkBor isShr ℓ τ_bor))) :
    ∃ v'_l ℓ_l Ω'_l,
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update h v'_l = some Ω'_l ∧
      ValStateRel (mkBor isShr ℓ_l τ_bor) Ω'_l (mkBor isShr ℓ_r τ_bor) Ω'_r := by
  have hv_eq : v_l = v_r := by
    rw [hlook_l] at hlook_eq; rw [hlook_eq] at hlook_r; exact Option.some.inj hlook_r
  subst hv_eq
  rcases hloan_r with ⟨w, rfl, rfl⟩ | ⟨hnot_r, hfresh_r, rfl⟩
  · have hupd_self_r := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_r
    rw [hupd_self_r] at hupd_r
    injection hupd_r with hEq; subst hEq
    have hupd_self_l := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_l
    refine ⟨.loanShr ℓ_r w, ℓ_r, Ω_l, Or.inl ⟨w, rfl, rfl⟩, hupd_self_l, fun x hx_l hx_r => ?_⟩
    exact hlift x hupd_self_l hupd_self_r hlook_l hlook_r hnoMixed hx_l hx_r (Or.inl ⟨rfl, rfl⟩)
  · refine finish_sharedLoan_fresh (mkBor := fun ℓ => mkBor isShr ℓ τ_bor)
      (fun ℓ ℓ' => by cases isShr <;> simp [Val.substLoan])
      (fun ℓ ℓ' hne => by cases isShr <;> simp [Val.containsLoan, hne])
      (fun _ _ => by cases isShr <;> rfl) (fun _ _ => by cases isShr <;> rfl)
      hlook_l hnot_r hlook_r hfresh_r hupd_r bound ?_
    intro ℓ hfl_l hfl_r hle Ω_a Ω_b hupd_a hupd_b x hx_l hx_r
    have hx_a : Ω_a (.var x) = none := (State.update_eq_none_iff hlook_l hupd_a (.var x)).mpr hx_l
    have hx_b : Ω_b (.var x) = none := (State.update_eq_none_iff hlook_r hupd_b (.var x)).mpr hx_r
    exact hlift x hupd_a hupd_b (State.lookup_of_update hupd_a) (State.lookup_of_update hupd_b)
      (State.noMixedLoans_of_update_loanShr_fresh hnoMixed hfl_l hlook_l hupd_a)
      hx_a hx_b (Or.inr ⟨rfl, hle, hfl_l, hfl_r⟩)

theorem State.not_containsBorrowShrRes_of_update_loanShr {Ω Ω' : State} {h : Hole} {v : Val} {ℓ ℓ' : Loan}
    (hno : ¬ Ω.containsBorrowShrRes ℓ') (hlook : Ω.lookup h = some v)
    (hupd : Ω.update h (.loanShr ℓ v) = some Ω') :
    ¬ Ω'.containsBorrowShrRes ℓ' := by
  intro hcon
  apply hno
  rw [State.containsBorrowShrRes_iff_anyValTree] at hcon ⊢
  rcases State.AnyValTree.of_update hupd hcon with hΩ | hw
  · exact hΩ
  · simp only [Val.treeSum, fBorShrRes, Nat.zero_add] at hw
    exact State.AnyValTree.of_lookup hlook hw

theorem State.not_containsLoanMut_of_update_loanShr {Ω Ω' : State} {h : Hole} {v : Val} {ℓ ℓ' : Loan}
    (hno : ¬ Ω.containsLoanMut ℓ') (hlook : Ω.lookup h = some v)
    (hupd : Ω.update h (.loanShr ℓ v) = some Ω') :
    ¬ Ω'.containsLoanMut ℓ' := by
  intro hcon
  apply hno
  rw [State.containsLoanMut_iff_anyValTree] at hcon ⊢
  rcases State.AnyValTree.of_update hupd hcon with hΩ | hw
  · exact hΩ
  · simp only [Val.treeSum, fLoanMut, Nat.zero_add] at hw
    exact State.AnyValTree.of_lookup hlook hw

theorem State.not_containsBorrowMut_of_update_loanShr {Ω Ω' : State} {h : Hole} {v : Val} {ℓ ℓ' : Loan}
    (hno : ¬ Ω.containsBorrowMut ℓ') (hlook : Ω.lookup h = some v)
    (hupd : Ω.update h (.loanShr ℓ v) = some Ω') :
    ¬ Ω'.containsBorrowMut ℓ' := by
  intro hcon
  apply hno
  rw [State.containsBorrowMut_iff_anyValTree] at hcon ⊢
  rcases State.AnyValTree.of_update hupd hcon with hΩ | hw
  · exact hΩ
  · simp only [Val.treeSum, fBorMut, Nat.zero_add] at hw
    exact State.AnyValTree.of_lookup hlook hw

theorem State.FreshAbsId.of_update_priv {Ω Ω' : State} {h : Hole} {w : Val} {absId : AbsId}
    (hfresh : Ω.FreshAbsId absId) (hupd : Ω.update h w = some Ω') :
    Ω'.FreshAbsId absId := by
  rintro ⟨A, hA, heq⟩
  have hmem : A.absId ∈ Ω'.abs.map RegionAbs.absId := List.mem_map_of_mem hA
  rw [State.abs_map_absId_update hupd, heq] at hmem
  obtain ⟨B, hB, hBeq⟩ := List.mem_map.mp hmem
  exact hfresh ⟨B, hB, hBeq⟩

theorem Val.not_loanShr_of_update_non_here
    {v u u' v' : Val} {vh : ValHole}
    (hlook : v.lookup vh = some u)
    (hupd : v.update vh u' = some v')
    (hnot_u : ∀ ℓ₀ w, u ≠ .loanShr ℓ₀ w)
    (hnot_v' : ∀ ℓ₀ w, v' ≠ .loanShr ℓ₀ w) :
    ∀ ℓ₀ w, v ≠ .loanShr ℓ₀ w := by
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
  · simp [Val.lookup] at hlook; subst hlook; exact hnot_u
  · rintro ℓ₀ w rfl
    have heq := Val.outerLoanShr?_of_update_prepend hupd
    cases v' with
    | loanShr ℓ' w' => exact hnot_v' ℓ' w' rfl
    | _ => simp [Val.outerLoanShr?] at heq

theorem Val.loanShr_of_update_eq_loanShr'
    {v v' : Val} {vh : ValHole} {u' w' : Val} {ℓ_r : Loan}
    (hupd : v.update vh u' = some v')
    (hv' : v' = .loanShr ℓ_r w')
    (hnot_u' : ∀ ℓ₀ w, u' ≠ .loanShr ℓ₀ w) :
    ∃ w, v = .loanShr ℓ_r w := by
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
  · simp [Val.update] at hupd; subst hupd; exact False.elim (hnot_u' ℓ_r w' hv')
  · have heq := Val.outerLoanShr?_of_update_prepend hupd
    rw [hv'] at heq
    cases v with
    | loanShr ℓ₀ w =>
      simp [Val.outerLoanShr?] at heq
      exact ⟨w, by subst heq; rfl⟩
    | _ => simp [Val.outerLoanShr?] at heq

theorem shrResBorrow_toSymbolic
    (isShr : Bool) {τ_bor : Ty}
    {Ω_l Ω_r Ω'_r : State} {h h₀ : Hole} {u v_l v_r v'_r : Val} {σ₀ : SymId} {τ : Ty} {ℓ_r : Loan}
    (hnotAbs : h.insideAbs = Bool.false)
    (hnoMixed : Ω_l.NoMixedLoans)
    (hlook : Ω_l.lookup h₀ = some u)
    (hplain : u.isPlainVal = Bool.true)
    (hfreshSym : Ω_l.FreshSym σ₀)
    (hupd : Ω_l.update h₀ (.sym σ₀ τ) = some Ω_r)
    (hsize : u.sizeof = τ.sizeof)
    (hty : u.ty = τ)
    (huniq : h₀.UniqueAbsIn Ω_l)
    (hlook_l : Ω_l.lookup h = some v_l)
    (hlook_r : Ω_r.lookup h = some v_r)
    (hloan_r : SharedLoanStep Ω_r v_r v'_r ℓ_r)
    (hupd_r : Ω_r.update h v'_r = some Ω'_r) :
    ∃ v'_l ℓ_l Ω'_l,
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update h v'_l = some Ω'_l ∧
      ValStateRel (mkBor isShr ℓ_l τ_bor) Ω'_l (mkBor isShr ℓ_r τ_bor) Ω'_r := by
  have hlook_sym_r : Ω_r.lookup h₀ = some (.sym σ₀ τ) := State.lookup_of_update hupd
  rcases Hole.prefix_or_disjoint_of_lookup_isAtomic hlook_r hlook_sym_r (Val.isAtomic_sym σ₀ τ) with
    ⟨vh, rfl⟩ | hdisj
  · obtain ⟨v_r', hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_l vh hupd
    have hlook_r' : Ω_r.lookup h = some v_r' := State.lookup_of_update hΩ_upd
    rw [hlook_r'] at hlook_r; injection hlook_r with hveq; subst hveq
    rcases hloan_r with ⟨w_r, rfl, rfl⟩ | ⟨hnot_r, hfresh_r, rfl⟩
    · obtain ⟨w_l, rfl⟩ := Val.loanShr_of_update_eq_loanShr' (u' := .sym σ₀ τ) hv_upd rfl (by rintro _ _ ⟨⟩)
      have hupd_self_r := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_r'
      rw [hupd_self_r] at hupd_r; injection hupd_r with hEq; subst hEq
      have hupd_self_l := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_l
      refine ⟨.loanShr ℓ_r w_l, ℓ_r, Ω_l, Or.inl ⟨w_l, rfl, rfl⟩, hupd_self_l, fun x hx_l _ => ?_⟩
      have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
      exact StateRel.toSymbolic
        (by rw [State.lookup_set_ne_root _ _ hne, hlook])
        hplain
        (State.FreshSym.set_of_false hfreshSym (.var x) (by cases isShr <;> rfl))
        (by rw [State.update_set_ne_root _ _ _ hne, hupd]; rfl)
        hsize hty ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq)
    · have hnot_u : ∀ ℓ₀ w, u ≠ .loanShr ℓ₀ w := by
        rintro ℓ₀ w rfl; simp [Val.isPlainVal] at hplain
      have hlook_vh : v_l.lookup vh = some u := by
        rw [← State.lookup_append hlook_l vh]; exact hlook
      have hnot_l := Val.not_loanShr_of_update_non_here hlook_vh hv_upd hnot_u hnot_r
      refine finish_sharedLoan_fresh (mkBor := fun ℓ => mkBor isShr ℓ τ_bor)
        (fun ℓ ℓ' => by cases isShr <;> simp [Val.substLoan])
        (fun ℓ ℓ' hne => by cases isShr <;> simp [Val.containsLoan, hne])
        (fun _ _ => by cases isShr <;> rfl) (fun _ _ => by cases isShr <;> rfl)
        hlook_l hnot_l hlook_r' hfresh_r hupd_r 0 ?_
      intro ℓ _ _ _ Ω'_l Ω'_r_ℓ hupd_ℓ_l hupd_ℓ_r x hx_l _
      obtain ⟨v_r'', Ω_r_w, hv_upd', _, hlook_w, hupd_rw, hupd_w_step⟩ :=
        State.wrapLoanShr_prefix_lookup_update ℓ hlook_l hupd_ℓ_l hupd
      rw [hv_upd] at hv_upd'; injection hv_upd' with hEq_v; subst hEq_v
      rw [hupd_ℓ_r] at hupd_rw; injection hupd_rw with hEq_Ω; subst hEq_Ω
      rw [hlook] at hlook_w
      have hx'_l : Ω'_l (.var x) = none := (State.update_eq_none_iff hlook_l hupd_ℓ_l (.var x)).mpr hx_l
      have hne_w := State.root_ne_id_of_lookup_of_eq_none hlook_w hx'_l
      have huniq_w : ((h.step .loanShr).append vh).UniqueAbsIn Ω'_l :=
        (huniq.of_update hupd_ℓ_l).of_absId?_eq (by simp only [Hole.absId?_append']; rfl)
      exact StateRel.toSymbolic
        (by rw [State.lookup_set_ne_root _ _ hne_w, hlook_w])
        hplain
        (State.FreshSym.set_of_false (hfreshSym.of_update_loanShr hlook_l hupd_ℓ_l) (.var x) (by cases isShr <;> rfl))
        (by rw [State.update_set_ne_root _ _ _ hne_w, hupd_w_step]; rfl)
        hsize hty ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq_w)
  · have hlook_eq : Ω_r.lookup h = Ω_l.lookup h := State.lookup_of_update_disjoint hdisj hupd
    refine finish_shrResBorrow_disjoint isShr hnotAbs hnoMixed hlook_l hlook_r hlook_eq hloan_r hupd_r 0 ?_
    intro ℓ w Ω_a Ω_b x hupd_a hupd_b _ _ _ hx_a _ hcases
    have hlook_a_h₀ : Ω_a.lookup h₀ = some u := by
      rw [State.lookup_of_update_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a, hlook]
    obtain ⟨Ω_ab, h₁, h₂⟩ := State.update_comm_of_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a hupd
    rw [hupd_b] at h₂; injection h₂ with hEq; subst hEq
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook_a_h₀ hx_a
    have hfs_a : Ω_a.FreshSym σ₀ := by
      rcases hcases with ⟨rfl, _⟩ | ⟨rfl, _, _, _⟩
      · exact hfreshSym
      · exact hfreshSym.of_update_loanShr hlook_l hupd_a
    exact StateRel.toSymbolic
      (by rw [State.lookup_set_ne_root _ _ hne, hlook_a_h₀])
      hplain
      (State.FreshSym.set_of_false hfs_a (.var x) (by cases isShr <;> rfl))
      (by rw [State.update_set_ne_root _ _ _ hne, h₁]; rfl)
      hsize hty ((Hole.uniqueAbsIn_set _ _ _ _).mpr (huniq.of_update hupd_a))

theorem shrResBorrow_borrowCongr
    (isShr : Bool) {τ_bor : Ty}
    {Ω_l Ω_r Ω'_r : State} {h h₀ : Hole} {v₁ v₂ v_l v_r v'_r : Val} {ℓ₀ ℓ_r : Loan} {τ₁ τ₂ : Ty}
    (hnotAbs : h.insideAbs = Bool.false)
    (hnoMixed : Ω_l.NoMixedLoans)
    (hvars : (v₁ = .borrowShr ℓ₀ τ₁ ∧ v₂ = .borrowShr ℓ₀ τ₂) ∨
             (v₁ = .borrowRes ℓ₀ τ₁ ∧ v₂ = .borrowRes ℓ₀ τ₂))
    (hlook : Ω_l.lookup h₀ = some v₁)
    (hupd : Ω_l.update h₀ v₂ = some Ω_r)
    (hty : EqUpToRegions τ₁ τ₂)
    (huniq : h₀.UniqueAbsIn Ω_l)
    (hlook_l : Ω_l.lookup h = some v_l)
    (hlook_r : Ω_r.lookup h = some v_r)
    (hloan_r : SharedLoanStep Ω_r v_r v'_r ℓ_r)
    (hupd_r : Ω_r.update h v'_r = some Ω'_r) :
    ∃ v'_l ℓ_l Ω'_l,
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update h v'_l = some Ω'_l ∧
      ValStateRel (mkBor isShr ℓ_l τ_bor) Ω'_l (mkBor isShr ℓ_r τ_bor) Ω'_r := by
  have hatom_v₂ : v₂.IsAtomic := by
    rcases hvars with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Val.isAtomic_borrowShr ℓ₀
    · exact Val.isAtomic_borrowRes ℓ₀
  have hnot_v₁ : ∀ ℓ' w, v₁ ≠ .loanShr ℓ' w := by
    rcases hvars with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rintro _ _ ⟨⟩
  have hnot_v₂ : ∀ ℓ' w, v₂ ≠ .loanShr ℓ' w := by
    rcases hvars with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rintro _ _ ⟨⟩
  have hlook_v₂_r : Ω_r.lookup h₀ = some v₂ := State.lookup_of_update hupd
  rcases Hole.prefix_or_disjoint_of_lookup_isAtomic hlook_r hlook_v₂_r hatom_v₂ with
    ⟨vh, rfl⟩ | hdisj
  · obtain ⟨v_r', hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_l vh hupd
    have hlook_r' : Ω_r.lookup h = some v_r' := State.lookup_of_update hΩ_upd
    rw [hlook_r'] at hlook_r; injection hlook_r with hveq; subst hveq
    rcases hloan_r with ⟨w_r, rfl, rfl⟩ | ⟨hnot_r, hfresh_r, rfl⟩
    · obtain ⟨w_l, rfl⟩ := Val.loanShr_of_update_eq_loanShr' hv_upd rfl hnot_v₂
      have hupd_self_r := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_r'
      rw [hupd_self_r] at hupd_r; injection hupd_r with hEq; subst hEq
      have hupd_self_l := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_l
      refine ⟨.loanShr ℓ_r w_l, ℓ_r, Ω_l, Or.inl ⟨w_l, rfl, rfl⟩, hupd_self_l, fun x hx_l _ => ?_⟩
      have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
      exact StateRel.borrowCongr hvars
        (by rw [State.lookup_set_ne_root _ _ hne, hlook])
        (by rw [State.update_set_ne_root _ _ _ hne, hupd]; rfl)
        hty ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq)
    · have hlook_vh : v_l.lookup vh = some v₁ := by
        rw [← State.lookup_append hlook_l vh]; exact hlook
      have hnot_l := Val.not_loanShr_of_update_non_here hlook_vh hv_upd hnot_v₁ hnot_r
      refine finish_sharedLoan_fresh (mkBor := fun ℓ => mkBor isShr ℓ τ_bor)
        (fun ℓ ℓ' => by cases isShr <;> simp [Val.substLoan])
        (fun ℓ ℓ' hne => by cases isShr <;> simp [Val.containsLoan, hne])
        (fun _ _ => by cases isShr <;> rfl) (fun _ _ => by cases isShr <;> rfl)
        hlook_l hnot_l hlook_r' hfresh_r hupd_r 0 ?_
      intro ℓ _ _ _ Ω'_l Ω'_r_ℓ hupd_ℓ_l hupd_ℓ_r x hx_l _
      obtain ⟨v_r'', Ω_r_w, hv_upd', _, hlook_w, hupd_rw, hupd_w_step⟩ :=
        State.wrapLoanShr_prefix_lookup_update ℓ hlook_l hupd_ℓ_l hupd
      rw [hv_upd] at hv_upd'; injection hv_upd' with hEq_v; subst hEq_v
      rw [hupd_ℓ_r] at hupd_rw; injection hupd_rw with hEq_Ω; subst hEq_Ω
      rw [hlook] at hlook_w
      have hx'_l : Ω'_l (.var x) = none := (State.update_eq_none_iff hlook_l hupd_ℓ_l (.var x)).mpr hx_l
      have hne_w := State.root_ne_id_of_lookup_of_eq_none hlook_w hx'_l
      have huniq_w : ((h.step .loanShr).append vh).UniqueAbsIn Ω'_l :=
        (huniq.of_update hupd_ℓ_l).of_absId?_eq (by simp only [Hole.absId?_append']; rfl)
      exact StateRel.borrowCongr hvars
        (by rw [State.lookup_set_ne_root _ _ hne_w, hlook_w])
        (by rw [State.update_set_ne_root _ _ _ hne_w, hupd_w_step]; rfl)
        hty ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq_w)
  · have hlook_eq : Ω_r.lookup h = Ω_l.lookup h := State.lookup_of_update_disjoint hdisj hupd
    refine finish_shrResBorrow_disjoint isShr hnotAbs hnoMixed hlook_l hlook_r hlook_eq hloan_r hupd_r 0 ?_
    intro ℓ w Ω_a Ω_b x hupd_a hupd_b _ _ _ hx_a _ _
    have hlook_a_h₀ : Ω_a.lookup h₀ = some v₁ := by
      rw [State.lookup_of_update_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a, hlook]
    obtain ⟨Ω_ab, h₁, h₂⟩ := State.update_comm_of_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a hupd
    rw [hupd_b] at h₂; injection h₂ with hEq; subst hEq
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook_a_h₀ hx_a
    exact StateRel.borrowCongr hvars
      (by rw [State.lookup_set_ne_root _ _ hne, hlook_a_h₀])
      (by rw [State.update_set_ne_root _ _ _ hne, h₁]; rfl)
      hty ((Hole.uniqueAbsIn_set _ _ _ _).mpr (huniq.of_update hupd_a))

theorem Hole.append_prepend_ne_step_loanShr {h : Hole} {δ₀ : ValStep} {vh : ValHole}
    (hnot : ∀ h', h.append (ValHole.prepend δ₀ vh) ≠ .step h' .loanShr) (h' : Hole) :
    ∀ h'', (h'.step .loanShr).append (ValHole.prepend δ₀ vh) ≠ .step h'' .loanShr := by
  intro h'' heq
  cases vh with
  | here =>
    simp only [ValHole.prepend, append_step, append_here] at heq ⊢
    injection heq with _ hδ
    subst hδ
    exact hnot (h.append .here) rfl
  | step vh_prev δ =>
    simp only [ValHole.prepend, append_step] at heq ⊢
    injection heq with _ hδ
    subst hδ
    exact hnot (h.append (ValHole.prepend δ₀ vh_prev)) rfl

theorem shrResBorrow_freshSharedLoan
    (isShr : Bool) {τ_bor : Ty}
    {Ω_l Ω_r Ω'_r : State} {h h₀ : Hole} {u v_l v_r v'_r : Val} {ℓ₀ ℓ_r : Loan}
    (hnotAbs : h.insideAbs = Bool.false)
    (hnotShr : h.insideSharedValue = Bool.false)
    (hnoMixed : Ω_l.NoMixedLoans)
    (hlook : Ω_l.lookup h₀ = some u)
    (hfreshLoan : Ω_l.FreshLoan ℓ₀)
    (hupd : Ω_l.update h₀ (.loanShr ℓ₀ u) = some Ω_r)
    (hnotLoanShr : ∀ ℓ' w, u ≠ .loanShr ℓ' w)
    (huniq : h₀.UniqueAbsIn Ω_l)
    (hnotStepShr : ∀ h', h₀ ≠ .step h' .loanShr)
    (hcan : u.canTakeImmBor = Bool.true)
    (hlook_l : Ω_l.lookup h = some v_l)
    (hlook_r : Ω_r.lookup h = some v_r)
    (hloan_r : SharedLoanStep Ω_r v_r v'_r ℓ_r)
    (hupd_r : Ω_r.update h v'_r = some Ω'_r) :
    ∃ v'_l ℓ_l Ω'_l,
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update h v'_l = some Ω'_l ∧
      ValStateRel (mkBor isShr ℓ_l τ_bor) Ω'_l (mkBor isShr ℓ_r τ_bor) Ω'_r := by
  by_cases hp₀ : h₀.IsPrefixOf h
  · have heq := Hole.not_strict_prefix_of_loanShr_not_insideSharedValue
      (State.lookup_of_update hupd) hlook_r hnotShr hp₀
    subst heq
    rw [hlook] at hlook_l; injection hlook_l with hveq; subst hveq
    have hlook_r' := State.lookup_of_update hupd
    rw [hlook_r'] at hlook_r; injection hlook_r with hveq; subst hveq
    rcases hloan_r with ⟨w_r, heq_r, rfl⟩ | ⟨hnot_r, _, _⟩
    · injection heq_r with hℓ_eq _
      subst hℓ_eq
      rw [State.update_self_of_lookup_not_insideAbs hnotAbs hlook_r'] at hupd_r
      injection hupd_r with hEq; subst hEq
      exact ⟨.loanShr ℓ₀ u, ℓ₀, Ω_r, Or.inr ⟨hnotLoanShr, hfreshLoan, rfl⟩, hupd, ValStateRel.refl _ _⟩
    · exact False.elim (hnot_r ℓ₀ u rfl)
  · by_cases hp : h.IsPrefixOf h₀
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      have hvh_ne : vh ≠ .here := fun e => hp₀ (by subst e; exact Hole.isPrefixOf_refl _)
      obtain ⟨δ₀, vh', rfl⟩ : ∃ δ₀ vh', vh = Hole.ValHole.prepend δ₀ vh' := by
        rcases Hole.ValHole.cases_head vh with rfl | h
        · exact False.elim (hvh_ne rfl)
        · exact h
      obtain ⟨v_r', hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_l (Hole.ValHole.prepend δ₀ vh') hupd
      have hlook_r' : Ω_r.lookup h = some v_r' := State.lookup_of_update hΩ_upd
      rw [hlook_r'] at hlook_r; injection hlook_r with hveq; subst hveq
      have houter := Val.outerLoanShr?_of_update_prepend hv_upd
      rcases hloan_r with ⟨w_r, rfl, rfl⟩ | ⟨hnot_r, hfresh_r, rfl⟩
      · cases v_l with
        | loanShr ℓ_l w_l =>
          simp only [Val.outerLoanShr?, Option.some.injEq] at houter; subst houter
          have hupd_self_r := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_r'
          rw [hupd_self_r] at hupd_r; injection hupd_r with hEq; subst hEq
          have hupd_self_l := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_l
          have hne_0r : ℓ₀ ≠ ℓ_r := fun e => by
            subst e
            have hc := Val.not_containsLoan_of_lookup_freshLoan hfreshLoan hlook_l
            simp [Val.containsLoan] at hc
          refine ⟨.loanShr ℓ_r w_l, ℓ_r, Ω_l, Or.inl ⟨w_l, rfl, rfl⟩, hupd_self_l, fun x hx_l _ => ?_⟩
          have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
          exact StateRel.freshSharedLoan
            (by rw [State.lookup_set_ne_root _ _ hne, hlook])
            (State.FreshLoan.set_of_false hfreshLoan (.var x) (by simp [hne_0r]))
            (by rw [State.update_set_ne_root _ _ _ hne, hupd]; rfl)
            hnotLoanShr ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq) hnotStepShr hcan
        | _ => simp [Val.outerLoanShr?] at houter
      · have hnot_l : ∀ ℓ' w, v_l ≠ .loanShr ℓ' w := by
          rintro ℓ' w rfl
          cases v_r' with
          | loanShr ℓ'' w'' => exact hnot_r ℓ'' w'' rfl
          | _ => simp [Val.outerLoanShr?] at houter
        refine finish_sharedLoan_fresh (mkBor := fun ℓ => mkBor isShr ℓ τ_bor)
          (fun ℓ ℓ' => by cases isShr <;> simp [Val.substLoan])
          (fun ℓ ℓ' hne => by cases isShr <;> simp [Val.containsLoan, hne])
          (fun _ _ => by cases isShr <;> rfl) (fun _ _ => by cases isShr <;> rfl)
          hlook_l hnot_l hlook_r' hfresh_r hupd_r (ℓ₀ + 1) ?_
        intro ℓ _ _ hle Ω'_l Ω'_r_ℓ hupd_ℓ_l hupd_ℓ_r x hx_l _
        have hne_0ℓ : ℓ₀ ≠ ℓ := Nat.ne_of_lt hle
        obtain ⟨v_r'', Ω_r_w, hv_upd', _, hlook_w, hupd_rw, hupd_w_step⟩ :=
          State.wrapLoanShr_prefix_lookup_update ℓ hlook_l hupd_ℓ_l hupd
        rw [hv_upd] at hv_upd'; injection hv_upd' with hEq_v; subst hEq_v
        rw [hupd_ℓ_r] at hupd_rw; injection hupd_rw with hEq_Ω; subst hEq_Ω
        rw [hlook] at hlook_w
        have hx'_l : Ω'_l (.var x) = none := (State.update_eq_none_iff hlook_l hupd_ℓ_l (.var x)).mpr hx_l
        have hne_w := State.root_ne_id_of_lookup_of_eq_none hlook_w hx'_l
        have huniq_w : ((h.step .loanShr).append (Hole.ValHole.prepend δ₀ vh')).UniqueAbsIn Ω'_l :=
          (huniq.of_update hupd_ℓ_l).of_absId?_eq (by simp only [Hole.absId?_append']; rfl)
        exact StateRel.freshSharedLoan
          (by rw [State.lookup_set_ne_root _ _ hne_w, hlook_w])
          (State.FreshLoan.set_of_false
            (State.freshLoan_of_update_loanShr_ne hfreshLoan hlook_l hne_0ℓ hupd_ℓ_l)
            (.var x) (by simp [hne_0ℓ]))
          (by rw [State.update_set_ne_root _ _ _ hne_w, hupd_w_step]; rfl)
          hnotLoanShr ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq_w)
          (Hole.append_prepend_ne_step_loanShr hnotStepShr h) hcan
    · have hdisj : h₀.Disjoint h := ⟨hp₀, hp⟩
      have hlook_eq : Ω_r.lookup h = Ω_l.lookup h := State.lookup_of_update_disjoint hdisj hupd
      refine finish_shrResBorrow_disjoint isShr hnotAbs hnoMixed hlook_l hlook_r hlook_eq hloan_r hupd_r (ℓ₀ + 1) ?_
      intro ℓ w Ω_a Ω_b x hupd_a hupd_b hlook_a _ _ hx_a _ hcases
      have hlook_a_h₀ : Ω_a.lookup h₀ = some u := by
        rw [State.lookup_of_update_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a, hlook]
      obtain ⟨Ω_ab, h₁, h₂⟩ := State.update_comm_of_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a hupd
      rw [hupd_b] at h₂; injection h₂ with hEq; subst hEq
      have hfl_a : Ω_a.FreshLoan ℓ₀ := by
        rcases hcases with ⟨rfl, _⟩ | ⟨rfl, hle, _, _⟩
        · exact hfreshLoan
        · exact State.freshLoan_of_update_loanShr_ne hfreshLoan hlook_l (Nat.ne_of_lt hle) hupd_a
      have hne_0ℓ : ℓ₀ ≠ ℓ := fun e => by
        subst e
        have hc := Val.not_containsLoan_of_lookup_freshLoan hfl_a hlook_a
        simp [Val.containsLoan] at hc
      have hne := State.root_ne_id_of_lookup_of_eq_none hlook_a_h₀ hx_a
      exact StateRel.freshSharedLoan
        (by rw [State.lookup_set_ne_root _ _ hne, hlook_a_h₀])
        (State.FreshLoan.set_of_false hfl_a (.var x) (by simp [hne_0ℓ]))
        (by rw [State.update_set_ne_root _ _ _ hne, h₁]; rfl)
        hnotLoanShr ((Hole.uniqueAbsIn_set _ _ _ _).mpr (huniq.of_update hupd_a)) hnotStepShr hcan

theorem shrResBorrow_reborrowMutBorrow
    (isShr : Bool) {τ_bor : Ty}
    {Ω_l Ω₁ Ω'_r : State} {x_p : Var} {h h₀ : Hole} {ℓ₀ ℓ₁ ℓ_r : Loan} {u v_l v_r v'_r : Val}
    {τ : Ty} {u₀ : Unnamed}
    (hroot : h.root = .id (.var x_p))
    (hnotAbs : h.insideAbs = Bool.false)
    (hnoMixed : Ω_l.NoMixedLoans)
    (hlook : Ω_l.lookup h₀ = some (.borrowMut ℓ₀ u))
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hupd : Ω_l.update h₀ (.borrowMut ℓ₁ u) = some Ω₁)
    (hfreshAnon : Ω₁ (.unnamed u₀) = none)
    (hsize : u.sizeof = τ.sizeof)
    (huniq : h₀.UniqueAbsIn Ω_l)
    (hty : EqUpToRegions (stateValTy Ω_l u) τ)
    (hlook_l : Ω_l.lookup h = some v_l)
    (hlook_r : (Ω₁.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).lookup h = some v_r)
    (hloan_r : SharedLoanStep (Ω₁.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) v_r v'_r ℓ_r)
    (hupd_r : (Ω₁.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).update h v'_r = some Ω'_r) :
    ∃ v'_l ℓ_l Ω'_l,
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update h v'_l = some Ω'_l ∧
      ValStateRel (mkBor isShr ℓ_l τ_bor) Ω'_l (mkBor isShr ℓ_r τ_bor) Ω'_r := by
  have hne_hu : h.root ≠ .id (.unnamed u₀) := by rw [hroot]; intro e; cases e
  have hne_uv : ∀ x : Var, Ident.unnamed u₀ ≠ Ident.var x := fun _ e => by cases e
  have hlook₁ : Ω₁.lookup h = some v_r := by
    rwa [State.lookup_set_ne_root _ _ hne_hu] at hlook_r
  by_cases hp : h.IsPrefixOf h₀
  · -- `h₀ = h.append vh` (including `h₀ = h`)
    obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    obtain ⟨v_r', hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_l vh hupd
    have hlook₁' : Ω₁.lookup h = some v_r' := State.lookup_of_update hΩ_upd
    rw [hlook₁'] at hlook₁; injection hlook₁ with hveq; subst hveq
    rcases hloan_r with ⟨w_r, rfl, rfl⟩ | ⟨hnot_r, hfresh_r, rfl⟩
    · obtain ⟨w_l, rfl⟩ := Val.loanShr_of_update_eq_loanShr' (u' := .borrowMut ℓ₁ u) hv_upd rfl (by rintro _ _ ⟨⟩)
      have hupd_self_r := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_r
      rw [hupd_self_r] at hupd_r; injection hupd_r with hEq; subst hEq
      have hupd_self_l := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_l
      have hne_1r : ℓ₁ ≠ ℓ_r := fun e => by
        subst e
        have hc := Val.not_containsLoan_of_lookup_freshLoan hfreshLoan hlook_l
        simp [Val.containsLoan] at hc
      refine ⟨.loanShr ℓ_r w_l, ℓ_r, Ω_l, Or.inl ⟨w_l, rfl, rfl⟩, hupd_self_l, fun x hx_l _ => ?_⟩
      have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
      rw [State.set_set_comm Ω₁ _ _ (hne_uv x)]
      exact StateRel.reborrowMutBorrow
        (by rw [State.lookup_set_ne_root _ _ hne, hlook])
        (State.FreshLoan.set_of_false hfreshLoan (.var x) (by simp [hne_1r]))
        (by rw [State.update_set_ne_root _ _ _ hne, hupd]; rfl)
        (by rw [State.set_ne _ _ (hne_uv x), hfreshAnon])
        hsize ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq) hty
    · have hlook_vh : v_l.lookup vh = some (.borrowMut ℓ₀ u) := by
        rw [← State.lookup_append hlook_l vh]; exact hlook
      have hnot_l := Val.not_loanShr_of_update_non_here hlook_vh hv_upd (by rintro _ _ ⟨⟩) hnot_r
      refine finish_sharedLoan_fresh (mkBor := fun ℓ => mkBor isShr ℓ τ_bor)
        (fun ℓ ℓ' => by cases isShr <;> simp [Val.substLoan])
        (fun ℓ ℓ' hne => by cases isShr <;> simp [Val.containsLoan, hne])
        (fun _ _ => by cases isShr <;> rfl) (fun _ _ => by cases isShr <;> rfl)
        hlook_l hnot_l hlook_r hfresh_r hupd_r (ℓ₁ + 1) ?_
      intro ℓ _ _ hle Ω'_l Ω'_r_ℓ hupd_ℓ_l hupd_ℓ_r x hx_l _
      have hne_1ℓ : ℓ₁ ≠ ℓ := Nat.ne_of_lt hle
      obtain ⟨Ω₁_ℓ, hupd₁_ℓ, _⟩ := State.update_lookup_self hlook₁' (.loanShr ℓ v_r')
      have hupd_set_r : (Ω₁.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).update h (.loanShr ℓ v_r') =
          some (Ω₁_ℓ.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) := by
        rw [State.update_set_ne_root _ _ _ hne_hu, hupd₁_ℓ]; rfl
      rw [hupd_set_r] at hupd_ℓ_r; injection hupd_ℓ_r with hEq_r; subst hEq_r
      obtain ⟨v_r'', Ω₁_w, hv_upd', _, hlook_w, hupd_1w, hupd_w_step⟩ :=
        State.wrapLoanShr_prefix_lookup_update ℓ hlook_l hupd_ℓ_l hupd
      rw [hv_upd] at hv_upd'; injection hv_upd' with hEq_v; subst hEq_v
      rw [hupd₁_ℓ] at hupd_1w; injection hupd_1w with hEq_Ω; subst hEq_Ω
      rw [hlook] at hlook_w
      have hx'_l : Ω'_l (.var x) = none := (State.update_eq_none_iff hlook_l hupd_ℓ_l (.var x)).mpr hx_l
      have hne_w := State.root_ne_id_of_lookup_of_eq_none hlook_w hx'_l
      have huniq_w : ((h.step .loanShr).append vh).UniqueAbsIn Ω'_l :=
        (huniq.of_update hupd_ℓ_l).of_absId?_eq (by simp only [Hole.absId?_append']; rfl)
      have hfreshAnon_w : Ω₁_ℓ (.unnamed u₀) = none := by
        rw [State.update_apply_ne_root hupd₁_ℓ hne_hu, hfreshAnon]
      rw [State.set_set_comm Ω₁_ℓ _ _ (hne_uv x)]
      exact StateRel.reborrowMutBorrow
        (by rw [State.lookup_set_ne_root _ _ hne_w, hlook_w])
        (State.FreshLoan.set_of_false
          (State.freshLoan_of_update_loanShr_ne hfreshLoan hlook_l hne_1ℓ hupd_ℓ_l)
          (.var x) (by simp [hne_1ℓ]))
        (by rw [State.update_set_ne_root _ _ _ hne_w, hupd_w_step]; rfl)
        (by rw [State.set_ne _ _ (hne_uv x), hfreshAnon_w])
        hsize ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq_w) hty
  · by_cases hp₀ : h₀.IsPrefixOf h
    · -- `h₀` is a strict prefix of `h`: `h = (h₀.step .borrowMut).append vh'`, so `v_l = v_r`!
      obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp₀
      have hvh_ne : vh ≠ .here := fun e => hp (by subst e; exact Hole.isPrefixOf_refl _)
      obtain ⟨δ₀, vh', rfl⟩ : ∃ δ₀ vh', vh = Hole.ValHole.prepend δ₀ vh' := by
        rcases Hole.ValHole.cases_head vh with rfl | hh
        · exact False.elim (hvh_ne rfl)
        · exact hh
      have hlook_l_vh : (Val.borrowMut ℓ₀ u).lookup (Hole.ValHole.prepend δ₀ vh') = some v_l := by
        rw [← State.lookup_append hlook]; exact hlook_l
      rw [Val.lookup_prepend] at hlook_l_vh
      cases δ₀ <;> simp [Val.lookup] at hlook_l_vh
      have hlook₁_h₀ : Ω₁.lookup h₀ = some (.borrowMut ℓ₁ u) := State.lookup_of_update hupd
      have hlook₁_vh : (Val.borrowMut ℓ₁ u).lookup (Hole.ValHole.prepend .borrowMut vh') = some v_r := by
        rw [← State.lookup_append hlook₁_h₀]; exact hlook₁
      rw [Val.lookup_prepend] at hlook₁_vh
      simp [Val.lookup] at hlook₁_vh
      have hv_eq : v_l = v_r := by rw [hlook_l_vh] at hlook₁_vh; exact Option.some.inj hlook₁_vh
      subst hv_eq
      rcases hloan_r with ⟨w_r, rfl, rfl⟩ | ⟨hnot_r, hfresh_r, rfl⟩
      · have hupd_self_r := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_r
        rw [hupd_self_r] at hupd_r; injection hupd_r with hEq; subst hEq
        have hupd_self_l := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_l
        have hne_1r : ℓ₁ ≠ ℓ_r := fun e => by
          subst e
          have hc := Val.not_containsLoan_of_lookup_freshLoan hfreshLoan hlook_l
          simp [Val.containsLoan] at hc
        refine ⟨.loanShr ℓ_r w_r, ℓ_r, Ω_l, Or.inl ⟨w_r, rfl, rfl⟩, hupd_self_l, fun x hx_l _ => ?_⟩
        have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
        rw [State.set_set_comm Ω₁ _ _ (hne_uv x)]
        exact StateRel.reborrowMutBorrow
          (by rw [State.lookup_set_ne_root _ _ hne, hlook])
          (State.FreshLoan.set_of_false hfreshLoan (.var x) (by simp [hne_1r]))
          (by rw [State.update_set_ne_root _ _ _ hne, hupd]; rfl)
          (by rw [State.set_ne _ _ (hne_uv x), hfreshAnon])
          hsize ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq) hty
      · refine finish_sharedLoan_fresh (mkBor := fun ℓ => mkBor isShr ℓ τ_bor)
          (fun ℓ ℓ' => by cases isShr <;> simp [Val.substLoan])
          (fun ℓ ℓ' hne => by cases isShr <;> simp [Val.containsLoan, hne])
          (fun _ _ => by cases isShr <;> rfl) (fun _ _ => by cases isShr <;> rfl)
          hlook_l hnot_r hlook_r hfresh_r hupd_r (ℓ₁ + 1) ?_
        intro ℓ _ _ hle Ω'_l Ω'_r_ℓ hupd_ℓ_l hupd_ℓ_r x hx_l _
        have hne_1ℓ : ℓ₁ ≠ ℓ := Nat.ne_of_lt hle
        obtain ⟨u', hu'_upd, _⟩ := Val.update_lookup_self u vh' hlook_l_vh (.loanShr ℓ v_l)
        have hu'_sz : u'.sizeof = τ.sizeof :=
          (Val.update_sizeof_eq hlook_l_vh hu'_upd rfl).trans hsize
        have hu'_ty : EqUpToRegions (stateValTy Ω'_l u') τ :=
          eqUpToRegions_stateValTy_iff.mpr
            ((Val.update_ty_eqUpToRegions hlook_l_vh hu'_upd (.refl _)).trans
              (eqUpToRegions_stateValTy_iff.mp hty))
        have hlook_step_l : Ω_l.lookup (h₀.step .borrowMut) = some u := by simp [State.lookup, hlook]
        have hlook_step₁ : Ω₁.lookup (h₀.step .borrowMut) = some u := by simp [State.lookup, hlook₁_h₀]
        have hupd_l_eq : Ω_l.update h₀ (.borrowMut ℓ₀ u') = some Ω'_l := by
          rw [Hole.append_prepend, State.update_append hlook_step_l vh' hu'_upd] at hupd_ℓ_l
          simpa [State.update, hlook] using hupd_ℓ_l
        obtain ⟨Ω₁_ℓ, hupd₁_ℓ, _⟩ := State.update_lookup_self hlook₁ (.loanShr ℓ v_l)
        have hupd_set_r : (Ω₁.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).update
            (h₀.append (Hole.ValHole.prepend .borrowMut vh')) (.loanShr ℓ v_l) =
            some (Ω₁_ℓ.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) := by
          rw [State.update_set_ne_root _ _ _ hne_hu, hupd₁_ℓ]; rfl
        rw [hupd_set_r] at hupd_ℓ_r; injection hupd_ℓ_r with hEq_r; subst hEq_r
        have hupd₁_eq : Ω'_l.update h₀ (.borrowMut ℓ₁ u') = some Ω₁_ℓ := by
          rw [Hole.append_prepend, State.update_append hlook_step₁ vh' hu'_upd] at hupd₁_ℓ
          simp only [State.update, hlook₁_h₀] at hupd₁_ℓ
          rw [State.update_idem hupd_l_eq, ← State.update_idem hupd]
          exact hupd₁_ℓ
        have hx'_l : Ω'_l (.var x) = none := (State.update_eq_none_iff hlook_l hupd_ℓ_l (.var x)).mpr hx_l
        have hlook'_h₀ : Ω'_l.lookup h₀ = some (.borrowMut ℓ₀ u') := State.lookup_of_update hupd_l_eq
        have hne_h₀ := State.root_ne_id_of_lookup_of_eq_none hlook'_h₀ hx'_l
        have hfreshAnon_ℓ : Ω₁_ℓ (.unnamed u₀) = none := by
          rw [State.update_apply_ne_root hupd₁_ℓ hne_hu, hfreshAnon]
        rw [State.set_set_comm Ω₁_ℓ _ _ (hne_uv x)]
        exact StateRel.reborrowMutBorrow
          (by rw [State.lookup_set_ne_root _ _ hne_h₀, hlook'_h₀])
          (State.FreshLoan.set_of_false
            (State.freshLoan_of_update_loanShr_ne hfreshLoan hlook_l hne_1ℓ hupd_ℓ_l)
            (.var x) (by simp [hne_1ℓ]))
          (by rw [State.update_set_ne_root _ _ _ hne_h₀, hupd₁_eq]; rfl)
          (by rw [State.set_ne _ _ (hne_uv x), hfreshAnon_ℓ])
          hu'_sz ((Hole.uniqueAbsIn_set _ _ _ _).mpr (huniq.of_update hupd_ℓ_l)) hu'_ty
    · have hdisj : h₀.Disjoint h := ⟨hp₀, hp⟩
      have hlook_eq : (Ω₁.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).lookup h = Ω_l.lookup h := by
        rw [State.lookup_set_ne_root _ _ hne_hu, State.lookup_of_update_disjoint hdisj hupd]
      refine finish_shrResBorrow_disjoint isShr hnotAbs hnoMixed hlook_l hlook_r hlook_eq hloan_r hupd_r (ℓ₁ + 1) ?_
      intro ℓ w Ω_a Ω_b x hupd_a hupd_b hlook_a _ _ hx_a _ hcases
      obtain ⟨Ω₁_b, hupd₁_b, _⟩ := State.update_lookup_self hlook₁ (.loanShr ℓ w)
      have hupd_set_b : (Ω₁.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).update h (.loanShr ℓ w) =
          some (Ω₁_b.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) := by
        rw [State.update_set_ne_root _ _ _ hne_hu, hupd₁_b]; rfl
      rw [hupd_set_b] at hupd_b; injection hupd_b with hEq_b; subst hEq_b
      have hlook_a_h₀ : Ω_a.lookup h₀ = some (.borrowMut ℓ₀ u) := by
        rw [State.lookup_of_update_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a, hlook]
      obtain ⟨Ω_ab, h₁, h₂⟩ := State.update_comm_of_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a hupd
      rw [hupd₁_b] at h₂; injection h₂ with hEq; subst hEq
      have hfl_a : Ω_a.FreshLoan ℓ₁ := by
        rcases hcases with ⟨rfl, _⟩ | ⟨rfl, hle, _, _⟩
        · exact hfreshLoan
        · exact State.freshLoan_of_update_loanShr_ne hfreshLoan hlook_l (Nat.ne_of_lt hle) hupd_a
      have hne_1ℓ : ℓ₁ ≠ ℓ := fun e => by
        subst e
        have hc := Val.not_containsLoan_of_lookup_freshLoan hfl_a hlook_a
        simp [Val.containsLoan] at hc
      have hne := State.root_ne_id_of_lookup_of_eq_none hlook_a_h₀ hx_a
      have hfreshAnon_b : Ω₁_b (.unnamed u₀) = none := by
        rw [State.update_apply_ne_root hupd₁_b hne_hu, hfreshAnon]
      rw [State.set_set_comm Ω₁_b _ _ (hne_uv x)]
      exact StateRel.reborrowMutBorrow
        (by rw [State.lookup_set_ne_root _ _ hne, hlook_a_h₀])
        (State.FreshLoan.set_of_false hfl_a (.var x) (by simp [hne_1ℓ]))
        (by rw [State.update_set_ne_root _ _ _ hne, h₁]; rfl)
        (by rw [State.set_ne _ _ (hne_uv x), hfreshAnon_b])
        hsize ((Hole.uniqueAbsIn_set _ _ _ _).mpr (huniq.of_update hupd_a)) hty

theorem RewriteBorrowShr.lookup_outerLoanShr?_eq
    {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State} {h : Hole} {v₁ : Val}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hlook₁ : Ω₁.lookup h = some v₁) :
    ∃ v₂, Ω₂.lookup h = some v₂ ∧ v₂.outerLoanShr? = v₁.outerLoanShr? := by
  induction hrew with
  | refl => exact ⟨v₁, hlook₁, rfl⟩
  | @step Ω_a Ω_b h_b τ_b _ hlook_b hupd_b _ ih =>
    obtain ⟨v_a, hlook_a, heq_a⟩ := ih
    rcases Hole.prefix_or_disjoint_of_lookup_isAtomic hlook_a hlook_b (Val.isAtomic_borrowShr ℓ₀) with
      ⟨vh, rfl⟩ | hdisj
    · obtain ⟨v_b, hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_a vh hupd_b
      have hlook_vh : v_a.lookup vh = some (.borrowShr ℓ₀ τ_b) := by
        rw [← State.lookup_append hlook_a vh]; exact hlook_b
      exact ⟨v_b, State.lookup_of_update hΩ_upd,
        (Val.outerLoanShr?_of_update_nonLoanShr hlook_vh hv_upd rfl rfl).trans heq_a⟩
    · exact ⟨v_a, by rw [State.lookup_of_update_disjoint hdisj hupd_b, hlook_a], heq_a⟩

theorem RewriteBorrowShrRes.lookup_outerLoanShr?_eq
    {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State} {h : Hole} {v₁ : Val}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hlook₁ : Ω₁.lookup h = some v₁) :
    ∃ v₂, Ω₂.lookup h = some v₂ ∧ v₂.outerLoanShr? = v₁.outerLoanShr? := by
  induction hrew with
  | refl => exact ⟨v₁, hlook₁, rfl⟩
  | @stepShr Ω_a Ω_b h_b τ_b _ hlook_b hupd_b _ ih =>
    obtain ⟨v_a, hlook_a, heq_a⟩ := ih
    rcases Hole.prefix_or_disjoint_of_lookup_isAtomic hlook_a hlook_b (Val.isAtomic_borrowShr ℓ₀) with
      ⟨vh, rfl⟩ | hdisj
    · obtain ⟨v_b, hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_a vh hupd_b
      have hlook_vh : v_a.lookup vh = some (.borrowShr ℓ₀ τ_b) := by
        rw [← State.lookup_append hlook_a vh]; exact hlook_b
      exact ⟨v_b, State.lookup_of_update hΩ_upd,
        (Val.outerLoanShr?_of_update_nonLoanShr hlook_vh hv_upd rfl rfl).trans heq_a⟩
    · exact ⟨v_a, by rw [State.lookup_of_update_disjoint hdisj hupd_b, hlook_a], heq_a⟩
  | @stepRes Ω_a Ω_b h_b τ_b _ hlook_b hupd_b _ ih =>
    obtain ⟨v_a, hlook_a, heq_a⟩ := ih
    rcases Hole.prefix_or_disjoint_of_lookup_isAtomic hlook_a hlook_b (Val.isAtomic_borrowRes ℓ₀) with
      ⟨vh, rfl⟩ | hdisj
    · obtain ⟨v_b, hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_a vh hupd_b
      have hlook_vh : v_a.lookup vh = some (.borrowRes ℓ₀ τ_b) := by
        rw [← State.lookup_append hlook_a vh]; exact hlook_b
      exact ⟨v_b, State.lookup_of_update hΩ_upd,
        (Val.outerLoanShr?_of_update_nonLoanShr hlook_vh hv_upd rfl rfl).trans heq_a⟩
    · exact ⟨v_a, by rw [State.lookup_of_update_disjoint hdisj hupd_b, hlook_a], heq_a⟩

theorem RewriteBorrowShrList.lookup_outerLoanShr?_eq
    {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State} {h : Hole} {v₁ : Val}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂)
    (hlook₁ : Ω₁.lookup h = some v₁) :
    ∃ v₂, Ω₂.lookup h = some v₂ ∧ v₂.outerLoanShr? = v₁.outerLoanShr? := by
  induction hrew generalizing v₁ with
  | nil _ => exact ⟨v₁, hlook₁, rfl⟩
  | cons hstep _ ih =>
    obtain ⟨v_mid, hlook_mid, heq_mid⟩ := hstep.lookup_outerLoanShr?_eq hlook₁
    obtain ⟨v₂, hlook₂, heq₂⟩ := ih hlook_mid
    exact ⟨v₂, hlook₂, heq₂.trans heq_mid⟩

theorem Hole.insideSharedValue_mono_append {h : Hole} (vh : ValHole)
    (hin : h.insideSharedValue = Bool.true) :
    (h.append vh).insideSharedValue = Bool.true := by
  induction vh with
  | here => exact hin
  | step _ δ ih =>
    cases δ <;> simp [Hole.append, Hole.insideSharedValue, ih]

theorem List.map_set_eq_of_getElem?_priv {α β : Type _} (xs : List α) (idx : Nat)
    {u₀ : α} (w₀ : α) (g : α → β)
    (hget : xs[idx]? = some u₀) (hgeq : g w₀ = g u₀) :
    (xs.set idx w₀).map g = xs.map g := by
  induction xs generalizing idx with
  | nil => simp at hget
  | cons x xs ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp [hgeq]
    | succ i =>
      simp only [List.getElem?_cons_succ] at hget
      simp [ih i hget]

theorem State.UniqueAbsAt.eq_of_findAbs?_priv {Ω : State} {absId : AbsId} {A : RegionAbs}
    (huniq : Ω.UniqueAbsAt absId) (hf : Ω.findAbs? absId = some A) :
    ∀ B ∈ Ω.abs, (B.absId == absId) = Bool.true → B = A := by
  simp only [State.UniqueAbsAt, State.findAbs?] at huniq hf
  generalize Ω.abs = As at huniq hf
  induction As with
  | nil => simp at hf
  | cons C As ih =>
    simp only [List.find?] at hf
    cases hc : C.absId == absId
    · rw [hc] at hf
      have huniq' : As.countP (fun B => B.absId == absId) ≤ 1 := by
        simpa [List.countP_cons, hc] using huniq
      intro B hB hBeq
      rcases List.mem_cons.mp hB with rfl | hB_tl
      · rw [hc] at hBeq; cases hBeq
      · exact ih huniq' hf B hB_tl hBeq
    · rw [hc] at hf; simp only [Option.some.injEq] at hf; subst hf
      have hzero : As.countP (fun B => B.absId == absId) = 0 := by
        simp only [List.countP_cons, hc, ↓reduceIte] at huniq; omega
      intro B hB hBeq
      rcases List.mem_cons.mp hB with rfl | hB_tl
      · rfl
      · exfalso
        have hnone := List.countP_eq_zero.mp hzero B hB_tl
        exact hnone hBeq

theorem State.map_countBorrowMut_of_update_same_count
    {Ω₀ Ω₁ : State} {h₀ : Hole} {u₀ w₀ : Val} (ℓ_old : Loan)
    (huniq : h₀.UniqueAbsIn Ω₀)
    (hl₀ : Ω₀.lookup h₀ = some u₀)
    (hu₀ : Ω₀.update h₀ w₀ = some Ω₁)
    (hcnt_eq : w₀.countBorrowMut ℓ_old = u₀.countBorrowMut ℓ_old)
    (hcon_eq : w₀.containsBorrowMut ℓ_old = u₀.containsBorrowMut ℓ_old)
    (hlm_eq : w₀.containsLoanMut ℓ_old = u₀.containsLoanMut ℓ_old)
    (hls_eq : w₀.containsLoanShr ℓ_old = u₀.containsLoanShr ℓ_old) :
    (∀ id, (Ω₁ id).map (Val.countBorrowMut ℓ_old) = (Ω₀ id).map (Val.countBorrowMut ℓ_old)) ∧
    (∀ id, (Ω₁ id).map (fun v => v.containsBorrowMut ℓ_old) = (Ω₀ id).map (fun v => v.containsBorrowMut ℓ_old)) ∧
    (Ω₁.containsLoanMut ℓ_old ↔ Ω₀.containsLoanMut ℓ_old) ∧
    (Ω₁.containsLoanShr ℓ_old ↔ Ω₀.containsLoanShr ℓ_old) ∧
    (Ω₁.absCountBorrowMut ℓ_old = Ω₀.absCountBorrowMut ℓ_old) ∧
    (Ω₁.abs.map (fun A => A.containsBorrowMut ℓ_old) = Ω₀.abs.map (fun A => A.containsBorrowMut ℓ_old)) := by
  induction h₀ generalizing u₀ w₀ Ω₁ with
  | id i =>
    simp only [State.lookup] at hl₀
    simp only [State.update, Option.some.injEq] at hu₀
    subst hu₀
    refine ⟨fun id => ?_, fun id => ?_, ?_, ?_, rfl, rfl⟩
    · simp only [State.set_apply]; split
      · rename_i heq; rw [eq_of_beq heq, hl₀]; simp [hcnt_eq]
      · rfl
    · simp only [State.set_apply]; split
      · rename_i heq; rw [eq_of_beq heq, hl₀]; simp [hcon_eq]
      · rfl
    · simp only [State.containsLoanMut, State.set_apply]; constructor <;>
        rintro (⟨id, v, hid, hv⟩ | hA)
      · split at hid
        · cases hid; exact Or.inl ⟨i, u₀, hl₀, by rwa [← hlm_eq]⟩
        · exact Or.inl ⟨id, v, hid, hv⟩
      · exact Or.inr hA
      · by_cases heq : id == i
        · rw [eq_of_beq heq] at hid; rw [hl₀] at hid; cases hid
          exact Or.inl ⟨i, w₀, by simp, by rwa [hlm_eq]⟩
        · exact Or.inl ⟨id, v, by simp [heq, hid], hv⟩
      · exact Or.inr hA
    · simp only [State.containsLoanShr, State.set_apply]; constructor <;>
        rintro (⟨id, v, hid, hv⟩ | hA)
      · split at hid
        · cases hid; exact Or.inl ⟨i, u₀, hl₀, by rwa [← hls_eq]⟩
        · exact Or.inl ⟨id, v, hid, hv⟩
      · exact Or.inr hA
      · by_cases heq : id == i
        · rw [eq_of_beq heq] at hid; rw [hl₀] at hid; cases hid
          exact Or.inl ⟨i, w₀, by simp, by rwa [hls_eq]⟩
        · exact Or.inl ⟨id, v, by simp [heq, hid], hv⟩
      · exact Or.inr hA
  | abs absId idx =>
    simp only [State.lookup] at hl₀
    simp only [State.update] at hu₀
    cases hf : Ω₀.findAbs? absId with
    | none => simp [hf] at hl₀
    | some A =>
      simp only [hf] at hl₀ hu₀
      split at hu₀ <;> try contradiction
      simp only [Option.some.injEq] at hu₀
      subst hu₀
      have hAe := State.UniqueAbsAt.eq_of_findAbs?_priv huniq hf
      let A' : RegionAbs := { absId := A.absId, regions := A.regions, vals := A.vals.set idx w₀ }
      have hany_eq : ∀ (g : Val → Bool),
          g w₀ = g u₀ → (A.vals.set idx w₀).any g = A.vals.any g := by
        intro g hgeq
        have hm := List.map_set_eq_of_getElem?_priv A.vals idx w₀ g hl₀ hgeq
        have hany_map : ∀ (xs : List Val), xs.any g = (xs.map g).any id := by
          intro xs; induction xs with
          | nil => rfl
          | cons _ _ ih => simp only [List.any_cons, List.map_cons, id]; rw [ih]
        rw [hany_map, hm, ← hany_map]
      have hlm_A : A'.containsLoanMut ℓ_old = A.containsLoanMut ℓ_old :=
        hany_eq (fun v => v.containsLoanMut ℓ_old) hlm_eq
      have hls_A : A'.containsLoanShr ℓ_old = A.containsLoanShr ℓ_old :=
        hany_eq (fun v => v.containsLoanShr ℓ_old) hls_eq
      have hbm_A : A'.containsBorrowMut ℓ_old = A.containsBorrowMut ℓ_old :=
        hany_eq (fun v => v.containsBorrowMut ℓ_old) hcon_eq
      have hcnt_A : A'.countBorrowMut ℓ_old = A.countBorrowMut ℓ_old := by
        simp only [A', RegionAbs.countBorrowMut,
          List.map_set_eq_of_getElem?_priv A.vals idx w₀ (Val.countBorrowMut ℓ_old) hl₀ hcnt_eq]
      refine ⟨fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_⟩
      · simp only [State.containsLoanMut, State.updateAbsVals, List.mem_map]; constructor
        · rintro (hE | ⟨B', ⟨B, hB, rfl⟩, hc⟩)
          · exact Or.inl hE
          · split at hc
            · rename_i heq; have hBA := hAe B hB heq; subst hBA; exact Or.inr ⟨B, hB, hlm_A ▸ hc⟩
            · exact Or.inr ⟨B, hB, hc⟩
        · rintro (hE | ⟨B, hB, hc⟩)
          · exact Or.inl hE
          · refine Or.inr ⟨_, ⟨B, hB, rfl⟩, ?_⟩
            split
            · rename_i heq; have hBA := hAe B hB heq; subst hBA; exact hlm_A.symm ▸ hc
            · exact hc
      · simp only [State.containsLoanShr, State.updateAbsVals, List.mem_map]; constructor
        · rintro (hE | ⟨B', ⟨B, hB, rfl⟩, hc⟩)
          · exact Or.inl hE
          · split at hc
            · rename_i heq; have hBA := hAe B hB heq; subst hBA; exact Or.inr ⟨B, hB, hls_A ▸ hc⟩
            · exact Or.inr ⟨B, hB, hc⟩
        · rintro (hE | ⟨B, hB, hc⟩)
          · exact Or.inl hE
          · refine Or.inr ⟨_, ⟨B, hB, rfl⟩, ?_⟩
            split
            · rename_i heq; have hBA := hAe B hB heq; subst hBA; exact hls_A.symm ▸ hc
            · exact hc
      · simp only [State.absCountBorrowMut, State.updateAbsVals]
        congr 1
        rw [List.map_map]
        exact List.map_congr_left fun B hB => by
          simp only [Function.comp]
          split
          · rename_i heq; have hBA := hAe B hB heq; subst hBA; exact hcnt_A
          · rfl
      · simp only [State.updateAbsVals, List.map_map]
        exact List.map_congr_left fun B hB => by
          simp only [Function.comp]
          split
          · rename_i heq; have hBA := hAe B hB heq; subst hBA; exact hbm_A
          · rfl
  | step h₀' δ ih =>
    cases δ <;> simp only [State.lookup] at hl₀ <;> simp only [State.update] at hu₀ <;>
      split at hl₀ <;> try contradiction
    all_goals
      rename_i hm; cases hl₀; rw [hm] at hu₀
      exact ih huniq hm hu₀
        (by simp [Val.countBorrowMut, hcnt_eq])
        (by simp [Val.containsBorrowMut, hcon_eq])
        (by simp [Val.containsLoanMut, hlm_eq])
        (by simp [Val.containsLoanShr, hls_eq])

theorem State.validSubstLoan_of_update_loanShr_ne
    {Ω₀ Ω₁ : State} {h₀ : Hole} {u₀ : Val} {ℓ ℓ_old : Loan}
    (huniq : h₀.UniqueAbsIn Ω₀)
    (hl₀ : Ω₀.lookup h₀ = some u₀)
    (hne : ℓ_old ≠ ℓ)
    (hu₀ : Ω₀.update h₀ (.loanShr ℓ u₀) = some Ω₁)
    (hvalid : Ω₀.ValidSubstLoan ℓ_old) :
    Ω₁.ValidSubstLoan ℓ_old := by
  have hbeq : (ℓ_old == ℓ) = Bool.false := beq_false_of_ne hne
  obtain ⟨hcnt_env, hbm_env, hlm_iff, hls_iff, habs_cnt, _⟩ :=
    State.map_countBorrowMut_of_update_same_count ℓ_old huniq hl₀ hu₀ rfl rfl rfl
      (by simp [Val.containsLoanShr, hbeq])
  rcases hvalid with ⟨hlm, ⟨hcnt, hpair, habs_ub, hcross⟩, hnls, hnbr⟩ | ⟨hls, hnlm, hnbm⟩
  · refine Or.inl ⟨hlm_iff.mpr hlm, ⟨?_, ?_, by rw [habs_cnt]; exact habs_ub, ?_⟩,
      fun h => hnls (hls_iff.mp h),
      State.not_containsBorrowShrRes_of_update_loanShr hnbr hl₀ hu₀⟩
    · intro id v hv
      have hm := hcnt_env id; rw [hv] at hm
      cases h₀_id : Ω₀ id with
      | none => rw [h₀_id] at hm; cases hm
      | some v₀ => rw [h₀_id] at hm; simp only [Option.map, Option.some.injEq] at hm; rw [hm]; exact hcnt id v₀ h₀_id
    · intro id₁ id₂ v₁ v₂ hne_id hv₁ hv₂ hc₁
      have hm₁ := hbm_env id₁; rw [hv₁] at hm₁
      have hm₂ := hbm_env id₂; rw [hv₂] at hm₂
      cases h₀_1 : Ω₀ id₁ <;> rw [h₀_1] at hm₁ <;> try cases hm₁
      cases h₀_2 : Ω₀ id₂ <;> rw [h₀_2] at hm₂ <;> try cases hm₂
      rename_i w₁ w₂
      simp only [Option.map, Option.some.injEq] at hm₁ hm₂
      rw [hm₂]
      exact hpair id₁ id₂ w₁ w₂ hne_id h₀_1 h₀_2 (hm₁ ▸ hc₁)
    · rintro ⟨⟨id, v, hv, hc⟩, habs₁⟩
      have hm := hbm_env id; rw [hv] at hm
      cases h₀_id : Ω₀ id <;> rw [h₀_id] at hm <;> try cases hm
      rename_i v₀; simp only [Option.map, Option.some.injEq] at hm
      exact hcross ⟨⟨id, v₀, h₀_id, hm ▸ hc⟩, habs_cnt ▸ habs₁⟩
  · exact Or.inr ⟨hls_iff.mpr hls,
      State.not_containsLoanMut_of_update_loanShr hnlm hl₀ hu₀,
      State.not_containsBorrowMut_of_update_loanShr hnbm hl₀ hu₀⟩

theorem shrResBorrow_substLoan
    (isShr : Bool) {τ_bor : Ty}
    {Ω_l Ω'_r : State} {h : Hole} {v_l v_r v'_r : Val} {ℓ_new ℓ_old ℓ_r : Loan}
    (huniq_l : h.UniqueAbsIn Ω_l)
    (huniq_r : h.UniqueAbsIn (Ω_l.substLoan ℓ_new ℓ_old))
    (hnoMixed : Ω_l.NoMixedLoans)
    (hfresh : Ω_l.FreshLoan ℓ_new)
    (hvalid : Ω_l.ValidSubstLoan ℓ_old)
    (hlook_l : Ω_l.lookup h = some v_l)
    (hlook_r : (Ω_l.substLoan ℓ_new ℓ_old).lookup h = some v_r)
    (hloan_r : SharedLoanStep (Ω_l.substLoan ℓ_new ℓ_old) v_r v'_r ℓ_r)
    (hupd_r : (Ω_l.substLoan ℓ_new ℓ_old).update h v'_r = some Ω'_r) :
    ∃ v'_l ℓ_l Ω'_l,
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update h v'_l = some Ω'_l ∧
      ValStateRel (mkBor isShr ℓ_l τ_bor) Ω'_l (mkBor isShr ℓ_r τ_bor) Ω'_r := by
  have hlook_sub : (Ω_l.substLoan ℓ_new ℓ_old).lookup h = some (v_l.substLoan ℓ_new ℓ_old) := by
    rw [State.lookup_substLoan_eq, hlook_l]; rfl
  rw [hlook_sub] at hlook_r; injection hlook_r with hveq; subst hveq
  rcases hloan_r with ⟨w_r, heq_r, rfl⟩ | ⟨hnot_r, hfresh_r, rfl⟩
  · cases v_l with
    | loanShr ℓ_l w_l =>
      simp only [Val.substLoan, Val.loanShr.injEq] at heq_r
      obtain ⟨hℓ_map, _⟩ := heq_r
      subst hℓ_map
      have hupd_self_r := State.update_self_of_lookup_uniqueAbsIn huniq_r hlook_sub
      rw [hupd_self_r] at hupd_r; injection hupd_r with hEq; subst hEq
      have hupd_self_l := State.update_self_of_lookup_uniqueAbsIn huniq_l hlook_l
      have hne_ln : ℓ_l ≠ ℓ_new := fun e => by
        subst e
        have hc := Val.not_containsLoan_of_lookup_freshLoan hfresh hlook_l
        simp [Val.containsLoan] at hc
      refine ⟨.loanShr ℓ_l w_l, ℓ_l, Ω_l, Or.inl ⟨w_l, rfl, rfl⟩, hupd_self_l, fun x hx_l _ => ?_⟩
      have hvalid_set : (Ω_l.set (.var x) (mkBor isShr ℓ_l τ_bor)).ValidSubstLoan ℓ_old := by
        by_cases heq_old : ℓ_l = ℓ_old
        · subst heq_old
          have hshr_l : Ω_l.containsLoanShr ℓ_l :=
            (State.containsLoanShr_iff_anyValTree _ ℓ_l).mpr
              (State.AnyValTree.of_lookup hlook_l (by simp [Val.treeSum, fLoanShr]))
          obtain ⟨hnlm, hnbm⟩ := hnoMixed ℓ_l hshr_l
          have hne_hx := State.root_ne_id_of_lookup_of_eq_none hlook_l hx_l
          have hlook_set : (Ω_l.set (.var x) (mkBor isShr ℓ_l τ_bor)).lookup h = some (.loanShr ℓ_l w_l) := by
            rw [State.lookup_set_ne_root _ _ hne_hx, hlook_l]
          exact Or.inr ⟨(State.containsLoanShr_iff_anyValTree _ ℓ_l).mpr
              (State.AnyValTree.of_lookup hlook_set (by simp [Val.treeSum, fLoanShr])),
            State.not_containsLoanMut_set_of_false hnlm (.var x) (by cases isShr <;> rfl),
            State.not_containsBorrowMut_set_of_false hnbm (.var x) (by cases isShr <;> rfl)⟩
        · exact State.ValidSubstLoan.set_of_copyVal hx_l (by cases isShr <;> rfl) (by cases isShr <;> rfl) (by cases isShr <;> rfl)
            (fun _ => by simp [Ne.symm heq_old]) hvalid
      have hstep := StateRel.substLoan (ℓ_new := ℓ_new) (ℓ_old := ℓ_old)
        (State.FreshLoan.set_of_false hfresh (.var x) (by simp [hne_ln.symm]))
        hvalid_set
      rw [State.substLoan_set_comm] at hstep
      simpa [Val.substLoan] using hstep
    | _ => simp [Val.substLoan] at heq_r
  · have hnot_l : ∀ ℓ' w, v_l ≠ .loanShr ℓ' w := by
      rintro ℓ' w rfl
      exact hnot_r (if ℓ' == ℓ_old then ℓ_new else ℓ') (w.substLoan ℓ_new ℓ_old) rfl
    refine finish_sharedLoan_fresh (mkBor := fun ℓ => mkBor isShr ℓ τ_bor)
      (fun ℓ ℓ' => by cases isShr <;> simp [Val.substLoan])
      (fun ℓ ℓ' hne => by cases isShr <;> simp [Val.containsLoan, hne])
      (fun _ _ => by cases isShr <;> rfl) (fun _ _ => by cases isShr <;> rfl)
      hlook_l hnot_l hlook_sub hfresh_r hupd_r (max (ℓ_new + 1) (ℓ_old + 1)) ?_
    intro ℓ _ _ hle Ω'_l Ω'_r_ℓ hupd_ℓ_l hupd_ℓ_r x hx_l _
    have hne_new : ℓ_new ≠ ℓ := Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (Nat.le_trans (Nat.le_max_left _ _) hle))
    have hne_old : ℓ_old ≠ ℓ := Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (Nat.le_trans (Nat.le_max_right _ _) hle))
    have hcomm := State.update_substLoan_comm hupd_ℓ_l ℓ_new ℓ_old
    have hbeq : (ℓ == ℓ_old) = Bool.false := beq_false_of_ne hne_old.symm
    simp only [Val.substLoan, hbeq, Bool.false_eq_true, ↓reduceIte] at hcomm
    rw [hupd_ℓ_r] at hcomm; injection hcomm with hEq; subst hEq
    have hx'_l : Ω'_l (.var x) = none := (State.update_eq_none_iff hlook_l hupd_ℓ_l (.var x)).mpr hx_l
    have hvalid' : Ω'_l.ValidSubstLoan ℓ_old :=
      State.validSubstLoan_of_update_loanShr_ne huniq_l hlook_l hne_old hupd_ℓ_l hvalid
    have hvalid_set : (Ω'_l.set (.var x) (mkBor isShr ℓ τ_bor)).ValidSubstLoan ℓ_old :=
      State.ValidSubstLoan.set_of_copyVal hx'_l (by cases isShr <;> rfl) (by cases isShr <;> rfl) (by cases isShr <;> rfl)
        (fun _ => by simp [hne_old]) hvalid'
    have hfresh' : Ω'_l.FreshLoan ℓ_new :=
      State.freshLoan_of_update_loanShr_ne hfresh hlook_l hne_new hupd_ℓ_l
    have hstep := StateRel.substLoan (ℓ_new := ℓ_new) (ℓ_old := ℓ_old)
      (State.FreshLoan.set_of_false hfresh' (.var x) (by simp [hne_new]))
      hvalid_set
    rw [State.substLoan_set_comm] at hstep
    simpa [Val.substLoan, hbeq] using hstep

private theorem State.lookup_pushAbs_of_not_insideAbs
    (Ω : State) (A : RegionAbs) {h : Hole} (hnotAbs : h.insideAbs = Bool.false) :
    (Ω.pushAbs A).lookup h = Ω.lookup h := by
  induction h with
  | id _ => rfl
  | abs _ _ => cases hnotAbs
  | step _ δ ih => cases δ <;> simp [State.lookup, ih hnotAbs]

private theorem State.update_pushAbs_of_not_insideAbs
    (Ω : State) (A : RegionAbs) {h : Hole} (w : Val) (hnotAbs : h.insideAbs = Bool.false) :
    (Ω.pushAbs A).update h w = (Ω.update h w).map (fun Ω' => Ω'.pushAbs A) := by
  induction h generalizing w with
  | id _ => rfl
  | abs _ _ => cases hnotAbs
  | step h' δ ih =>
    have hlook_eq := State.lookup_pushAbs_of_not_insideAbs Ω A (h := h') hnotAbs
    cases δ <;> simp only [State.update] <;> rw [hlook_eq]
    all_goals split <;> simp [ih _ hnotAbs]


theorem State.set_pushAbs_comm (Ω : State) (id : Ident) (w : Val) (A : RegionAbs) :
    (Ω.pushAbs A).set id w = (Ω.set id w).pushAbs A :=
  State.ext (fun _ => rfl) rfl

theorem shrResBorrow_reborrowSharedBorrow_pos_priv
    (isShr : Bool) {τ_bor : Ty}
    {Ω_l Ω₁ Ω₂ Ω₃ Ω'_r : State} {h h_loan : Hole} {ℓ₀ ℓ₁ ℓ_r : Loan}
    {w v_keep v_fresh v_l v_r v'_r : Val} {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    (hpos : h_loan.Disjoint h ∨ (h.IsPrefixOf h_loan ∧ h ≠ h_loan))
    (hnotNew : h.absId? ≠ some absId)
    (huniq_l : h.UniqueAbsIn Ω_l)
    (huniq_r : h.UniqueAbsIn (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }))
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ w))
    (hpart : SharedReborrowVal Ω_l w v_keep v_fresh splits)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnodupInner : w.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ w.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃)
    (hlook_l : Ω_l.lookup h = some v_l)
    (hlook_r : (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }).lookup h = some v_r)
    (hloan_r : SharedLoanStep (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }) v_r v'_r ℓ_r)
    (hupd_r : (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }).update h v'_r = some Ω'_r) :
    ∃ v'_l ℓ_l Ω'_l,
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update h v'_l = some Ω'_l ∧
      ValStateRel (mkBor isShr ℓ_l τ_bor) Ω'_l (mkBor isShr ℓ_r τ_bor) Ω'_r := by
  let A_new : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }
  have hne_abs : h.absId? ≠ some A_new.absId := by simpa [A_new] using hnotNew
  have hlook₃_h : Ω₃.lookup h = some v_r := by
    rwa [State.lookup_pushAbs_of_absId?_ne hne_abs] at hlook_r
  have h1_info : ∃ v₁, Ω₁.lookup h = some v₁ ∧ v₁.outerLoanShr? = v_l.outerLoanShr? := by
    rcases hpos with hdisj | ⟨hp, hne⟩
    · exact ⟨v_l, by rw [State.lookup_of_update_disjoint hdisj hupd, hlook_l], rfl⟩
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · exact False.elim (hne rfl)
      · obtain ⟨v₁, hv₁, hΩ₁⟩ := State.update_append_inv hlook_l (Hole.ValHole.prepend δ₀ vh') hupd
        exact ⟨v₁, State.lookup_of_update hΩ₁, Val.outerLoanShr?_of_update_prepend hv₁⟩
  obtain ⟨v₁, hlook₁, hout₁⟩ := h1_info
  obtain ⟨v₂, hlook₂', hout₂⟩ := hrew.lookup_outerLoanShr?_eq hlook₁
  obtain ⟨v₃, hlook₃', hout₃⟩ := hrewSplits.lookup_outerLoanShr?_eq hlook₂'
  rw [hlook₃'] at hlook₃_h; injection hlook₃_h with hveq; subst hveq
  have hout : v₃.outerLoanShr? = v_l.outerLoanShr? := hout₃.trans (hout₂.trans hout₁)
  rcases hloan_r with ⟨w_r, rfl, rfl⟩ | ⟨hnot_r, hfresh_r, rfl⟩
  · cases v_l with
    | loanShr ℓ_l w_l =>
      simp only [Val.outerLoanShr?, Option.some.injEq] at hout; subst hout
      have hupd_self_r := State.update_self_of_lookup_uniqueAbsIn huniq_r hlook_r
      rw [hupd_self_r] at hupd_r; injection hupd_r with hEq; subst hEq
      have hupd_self_l := State.update_self_of_lookup_uniqueAbsIn huniq_l hlook_l
      have hne_1r : ℓ₁ ≠ ℓ_r := fun e => by
        subst e
        have hc := Val.not_containsLoan_of_lookup_freshLoan hfreshLoan hlook_l
        simp [Val.containsLoan] at hc
      refine ⟨.loanShr ℓ_r w_l, ℓ_r, Ω_l, Or.inl ⟨w_l, rfl, rfl⟩, hupd_self_l, fun x hx_l _ => ?_⟩
      have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
      have hx₁ : Ω₁ (.var x) = none := (State.update_eq_none_iff hlook hupd (.var x)).mpr hx_l
      have hx₂ : Ω₂ (.var x) = none := (hrew.eq_none_iff (.var x)).mp hx₁
      rw [State.set_pushAbs_comm]
      refine StateRel.reborrowSharedBorrow (regions := regions)
        (by rw [State.lookup_set_ne_root _ _ hne, hlook])
        (hpart.set_of_not_containsSym_fresh (.var x) fun _ _ => by cases isShr <;> rfl)
        (State.FreshLoan.set_of_false hfreshLoan (.var x) (by simp [hne_1r]))
        hfreshAbs
        (by rw [State.update_set_ne_root _ _ _ hne, hupd]; rfl)
        (hrew.set_ne_root hx₁ (mkBor isShr ℓ_r τ_bor))
        hnodupInner ?_
        ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq)
        (fun p hp => State.FreshLoan.set_of_false (hfreshSplits p hp) (.var x)
          (mkBor_containsLoan isShr ℓ_r p.snd τ_bor (fun e => by
            subst e
            have hc := Val.not_containsLoan_of_lookup_freshLoan (hfreshSplits p hp) hlook_l
            simp [Val.containsLoan] at hc)))
        hneSplits
        hnodupSplits
        (hrewSplits.set_ne_root hx₂ (mkBor isShr ℓ_r τ_bor))
      intro Ω_c' hupd_c' ℓ' hmem'
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
      rw [State.update_set_ne_root _ _ _ hne, hupd_c] at hupd_c'
      injection hupd_c' with hEq; subst hEq
      obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
      exact ⟨State.not_containsLoanShr_set_of_false h₁ (.var x) (by cases isShr <;> rfl),
        State.not_containsLoanMut_set_of_false h₂ (.var x) (by cases isShr <;> rfl),
        State.not_containsBorrowMut_set_of_false h₃ (.var x) (by cases isShr <;> rfl)⟩
    | _ => simp [Val.outerLoanShr?] at hout
  · have hnot_l : ∀ ℓ' y, v_l ≠ .loanShr ℓ' y := by
      rintro ℓ' y rfl
      cases v₃ with
      | loanShr ℓ'' y'' => exact hnot_r ℓ'' y'' rfl
      | _ => simp [Val.outerLoanShr?] at hout
    refine finish_sharedLoan_fresh (mkBor := fun ℓ => mkBor isShr ℓ τ_bor)
      (fun ℓ ℓ' => by cases isShr <;> simp [Val.substLoan])
      (fun ℓ ℓ' hne => by cases isShr <;> simp [Val.containsLoan, hne])
      (fun _ _ => by cases isShr <;> rfl) (fun _ _ => by cases isShr <;> rfl)
      hlook_l hnot_l hlook_r hfresh_r hupd_r (max (ℓ₁ + 1) (List.maxSnd splits)) ?_
    intro ℓ hfl_l _ hle Ω'_l Ω'_r_ℓ hupd_ℓ_l hupd_ℓ_r x hx_l _
    have hne_1ℓ : ℓ₁ ≠ ℓ := Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_max_left _ _) hle))
    have hmax_splits : List.maxSnd splits ≤ ℓ := Nat.le_trans (Nat.le_max_right _ _) hle
    have hne_mem : ∀ ℓ' ∈ w.allLoansShr, ℓ' ≠ ℓ := by
      intro ℓ' hmem heq; subst heq
      have hc := Val.not_containsLoan_of_lookup_freshLoan hfl_l hlook
      simp [Val.containsLoan, Val.containsLoan_true_of_mem_allLoansShr hmem] at hc
    have hx'_l : Ω'_l (.var x) = none := (State.update_eq_none_iff hlook_l hupd_ℓ_l (.var x)).mpr hx_l
    have hreloc : ∃ h_loan' Ω₁_w,
        h_loan'.UniqueAbsIn Ω'_l ∧
        Ω'_l.lookup h_loan' = some (.loanShr ℓ₀ w) ∧
        Ω'_l.update h_loan' (.loanShr ℓ₀ v_keep) = some Ω₁_w ∧
        Ω₁.update h (.loanShr ℓ v₁) = some Ω₁_w ∧
        (∀ Ω_c', Ω'_l.update h_loan' (.lit .unit) = some Ω_c' →
          ∀ ℓ' ∈ w.allLoansShr, ¬ Ω_c'.containsLoanShr ℓ' ∧ ¬ Ω_c'.containsLoanMut ℓ' ∧ ¬ Ω_c'.containsBorrowMut ℓ') := by
      rcases hpos with hdisj | ⟨hp, hne⟩
      · obtain ⟨Ω₁_w, _, hlook_w, hupd_1w, hupd_w_step⟩ :=
          State.wrapLoanShr_disjoint_lookup_update ℓ hdisj hlook_l hupd_ℓ_l hupd
        rw [hlook] at hlook_w
        obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
        obtain ⟨Ω_c_w, hlook_ct, _, hupd_cw, hupd_wc⟩ :=
          State.wrapLoanShr_disjoint_lookup_update ℓ hdisj hlook_l hupd_ℓ_l hupd_c
        refine ⟨h_loan, Ω₁_w, huniq.of_update hupd_ℓ_l, hlook_w, hupd_w_step, ?_, ?_⟩
        · have hv_eq : v₁ = v_l := by
            rw [State.lookup_of_update_disjoint hdisj hupd, hlook_l] at hlook₁
            exact (Option.some.inj hlook₁).symm
          rwa [hv_eq]
        · intro Ω_c' hc' ℓ' hmem'
          rw [hupd_wc] at hc'; injection hc' with hEq; subst hEq
          obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
          exact ⟨State.not_containsLoanShr_of_update_loanShr_ne h₁ hlook_ct (hne_mem ℓ' hmem') hupd_cw,
            State.not_containsLoanMut_of_update_loanShr h₂ hlook_ct hupd_cw,
            State.not_containsBorrowMut_of_update_loanShr h₃ hlook_ct hupd_cw⟩
      · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
        obtain ⟨v₁', Ω₁_w, _, hlook₁', hlook_w, hupd_1w, hupd_w_step⟩ :=
          State.wrapLoanShr_prefix_lookup_update ℓ hlook_l hupd_ℓ_l hupd
        rw [hlook₁] at hlook₁'; injection hlook₁' with heqv; subst heqv
        rw [hlook] at hlook_w
        obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
        obtain ⟨v_c, Ω_c_w, _, hlook_ct, _, hupd_cw, hupd_wc⟩ :=
          State.wrapLoanShr_prefix_lookup_update ℓ hlook_l hupd_ℓ_l hupd_c
        refine ⟨(h.step .loanShr).append vh, Ω₁_w,
          (huniq.of_update hupd_ℓ_l).of_absId?_eq (by simp only [Hole.absId?_append']; rfl),
          hlook_w, hupd_w_step, hupd_1w, ?_⟩
        intro Ω_c' hc' ℓ' hmem'
        rw [hupd_wc] at hc'; injection hc' with hEq; subst hEq
        obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
        exact ⟨State.not_containsLoanShr_of_update_loanShr_ne h₁ hlook_ct (hne_mem ℓ' hmem') hupd_cw,
          State.not_containsLoanMut_of_update_loanShr h₂ hlook_ct hupd_cw,
          State.not_containsBorrowMut_of_update_loanShr h₃ hlook_ct hupd_cw⟩
    obtain ⟨h_loan', Ω₁_w, huniq', hlook_w, hupd_w_step, hupd_1w, huniqInner'⟩ := hreloc
    obtain ⟨v₂', Ω₂_w, hlook₂'', hupd_2w, hrew_w⟩ := hrew.of_wrapLoanShr hlook₁ hupd_1w
    rw [hlook₂'] at hlook₂''; injection hlook₂'' with heqv; subst heqv
    obtain ⟨v₃', Ω₃_w, hlook₃'', hupd_3w, hrewSplits_w⟩ := hrewSplits.of_wrapLoanShr hlook₂' hupd_2w
    rw [hlook₃'] at hlook₃''; injection hlook₃'' with heqv; subst heqv
    rw [State.update_pushAbs_of_absId?_ne Ω₃ A_new _ hne_abs, hupd_3w] at hupd_ℓ_r
    dsimp only [Option.map] at hupd_ℓ_r
    injection hupd_ℓ_r with heqΩ; subst heqΩ
    have hne_w := State.root_ne_id_of_lookup_of_eq_none hlook_w hx'_l
    have hx₁_w : Ω₁_w (.var x) = none := (State.update_eq_none_iff hlook_w hupd_w_step (.var x)).mpr hx'_l
    have hx₂_w : Ω₂_w (.var x) = none := (hrew_w.eq_none_iff (.var x)).mp hx₁_w
    rw [State.set_pushAbs_comm]
    refine StateRel.reborrowSharedBorrow (regions := regions)
      (by rw [State.lookup_set_ne_root _ _ hne_w, hlook_w])
      ((hpart.of_update_loanShr hlook_l hupd_ℓ_l).set_of_not_containsSym_fresh (.var x) fun _ _ => by cases isShr <;> rfl)
      (State.FreshLoan.set_of_false
        (State.freshLoan_of_update_loanShr_ne hfreshLoan hlook_l hne_1ℓ hupd_ℓ_l)
        (.var x) (by simp [hne_1ℓ]))
      ((hfreshAbs.of_update_priv hupd_ℓ_l).set (.var x) (mkBor isShr ℓ τ_bor))
      (by rw [State.update_set_ne_root _ _ _ hne_w, hupd_w_step]; rfl)
      (hrew_w.set_ne_root hx₁_w (mkBor isShr ℓ τ_bor))
      hnodupInner ?_
      ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq')
      (fun p hp => State.FreshLoan.set_of_false
        (State.freshLoan_of_update_loanShr_ne (hfreshSplits p hp) hlook_l
          (Nat.ne_of_lt (Nat.lt_of_lt_of_le (List.lt_maxSnd hp) hmax_splits)) hupd_ℓ_l)
        (.var x) (mkBor_containsLoan isShr ℓ p.snd τ_bor (Nat.ne_of_lt (Nat.lt_of_lt_of_le (List.lt_maxSnd hp) hmax_splits))))
      hneSplits
      hnodupSplits
      (hrewSplits_w.set_ne_root hx₂_w (mkBor isShr ℓ τ_bor))
    intro Ω_c' hupd_c' ℓ' hmem'
    obtain ⟨Ω_c_w, hupd_cw, _⟩ := State.update_lookup_self hlook_w (.lit .unit)
    rw [State.update_set_ne_root _ _ _ hne_w, hupd_cw] at hupd_c'
    injection hupd_c' with hEq; subst hEq
    obtain ⟨h₁, h₂, h₃⟩ := huniqInner' Ω_c_w hupd_cw ℓ' hmem'
    exact ⟨State.not_containsLoanShr_set_of_false h₁ (.var x) (by cases isShr <;> rfl),
      State.not_containsLoanMut_set_of_false h₂ (.var x) (by cases isShr <;> rfl),
      State.not_containsBorrowMut_set_of_false h₃ (.var x) (by cases isShr <;> rfl)⟩

theorem shrResBorrow_reborrowSharedBorrow
    (isShr : Bool) {τ_bor : Ty}
    {Ω_l Ω₁ Ω₂ Ω₃ Ω'_r : State} {h h_loan : Hole} {ℓ₀ ℓ₁ ℓ_r : Loan}
    {w v_keep v_fresh v_l v_r v'_r : Val} {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    (hnotAbs : h.insideAbs = Bool.false)
    (hnotShr : h.insideSharedValue = Bool.false)
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ w))
    (hpart : SharedReborrowVal Ω_l w v_keep v_fresh splits)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnodupInner : w.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ w.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃)
    (hlook_l : Ω_l.lookup h = some v_l)
    (hlook_r : (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }).lookup h = some v_r)
    (hloan_r : SharedLoanStep (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }) v_r v'_r ℓ_r)
    (hupd_r : (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }).update h v'_r = some Ω'_r) :
    ∃ v'_l ℓ_l Ω'_l,
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update h v'_l = some Ω'_l ∧
      ValStateRel (mkBor isShr ℓ_l τ_bor) Ω'_l (mkBor isShr ℓ_r τ_bor) Ω'_r := by
  by_cases hp₀ : h_loan.IsPrefixOf h
  · have heq := Hole.not_strict_prefix_of_loanShr_not_insideSharedValue hlook hlook_l hnotShr hp₀
    subst heq
    rw [hlook] at hlook_l; injection hlook_l with hveq; subst hveq
    let A_new : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }
    have hlook₃_h : Ω₃.lookup h_loan = some v_r := by
      rwa [State.lookup_pushAbs_of_not_insideAbs Ω₃ A_new hnotAbs] at hlook_r
    have hlook₁_h : Ω₁.lookup h_loan = some (.loanShr ℓ₀ v_keep) := State.lookup_of_update hupd
    obtain ⟨v_mid, hlook_mid, hout_mid⟩ := hrew.lookup_outerLoanShr?_eq hlook₁_h
    obtain ⟨v₃, hlook₃', hout₃⟩ := hrewSplits.lookup_outerLoanShr?_eq hlook_mid
    rw [hlook₃'] at hlook₃_h; injection hlook₃_h with hveq; subst hveq
    have hout₂ : v₃.outerLoanShr? = (Val.loanShr ℓ₀ v_keep).outerLoanShr? := hout₃.trans hout_mid
    rcases hloan_r with ⟨w_r, rfl, rfl⟩ | ⟨hnot_r, _, _⟩
    · simp only [Val.outerLoanShr?, Option.some.injEq] at hout₂; subst hout₂
      have hupd_self_r := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_r
      rw [hupd_self_r] at hupd_r; injection hupd_r with hEq; subst hEq
      have hupd_self_l := State.update_self_of_lookup_not_insideAbs hnotAbs hlook
      have hne_10 : ℓ₁ ≠ ℓ_r := fun e => by
        subst e
        have hc := Val.not_containsLoan_of_lookup_freshLoan hfreshLoan hlook
        simp [Val.containsLoan] at hc
      refine ⟨.loanShr ℓ_r w, ℓ_r, Ω_l, Or.inl ⟨w, rfl, rfl⟩, hupd_self_l, fun x hx_l _ => ?_⟩
      have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
      have hx₁ : Ω₁ (.var x) = none := (State.update_eq_none_iff hlook hupd (.var x)).mpr hx_l
      have hx₂ : Ω₂ (.var x) = none := (hrew.eq_none_iff (.var x)).mp hx₁
      rw [State.set_pushAbs_comm]
      refine StateRel.reborrowSharedBorrow (regions := regions)
        (by rw [State.lookup_set_ne_root _ _ hne, hlook])
        (hpart.set_of_not_containsSym_fresh (.var x) fun _ _ => by cases isShr <;> rfl)
        (State.FreshLoan.set_of_false hfreshLoan (.var x) (by simp [hne_10]))
        hfreshAbs
        (by rw [State.update_set_ne_root _ _ _ hne, hupd]; rfl)
        (hrew.set_ne_root hx₁ (mkBor isShr ℓ_r τ_bor))
        hnodupInner ?_
        ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq)
        (fun p hp => State.FreshLoan.set_of_false (hfreshSplits p hp) (.var x)
          (mkBor_containsLoan isShr ℓ_r p.snd τ_bor (fun e => by
            subst e
            have hc := Val.not_containsLoan_of_lookup_freshLoan (hfreshSplits p hp) hlook
            simp [Val.containsLoan] at hc)))
        hneSplits
        hnodupSplits
        (hrewSplits.set_ne_root hx₂ (mkBor isShr ℓ_r τ_bor))
      intro Ω_c' hupd_c' ℓ' hmem'
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
      rw [State.update_set_ne_root _ _ _ hne, hupd_c] at hupd_c'
      injection hupd_c' with hEq; subst hEq
      obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
      exact ⟨State.not_containsLoanShr_set_of_false h₁ (.var x) (by cases isShr <;> rfl),
        State.not_containsLoanMut_set_of_false h₂ (.var x) (by cases isShr <;> rfl),
        State.not_containsBorrowMut_set_of_false h₃ (.var x) (by cases isShr <;> rfl)⟩
    · cases v₃ with
      | loanShr ℓ' y' => exact False.elim (hnot_r ℓ' y' rfl)
      | _ => simp [Val.outerLoanShr?] at hout₂
  · have hpos : h_loan.Disjoint h ∨ (h.IsPrefixOf h_loan ∧ h ≠ h_loan) := by
      by_cases hp : h.IsPrefixOf h_loan
      · by_cases heq : h = h_loan
        · subst heq
          exact False.elim (hp₀ (Hole.isPrefixOf_refl _))
        · exact Or.inr ⟨hp, heq⟩
      · exact Or.inl ⟨hp₀, hp⟩
    have hnotNew : h.absId? ≠ some absId := by
      intro e
      have hin := Hole.absId?_eq_none_of_insideAbs_false hnotAbs
      rw [hin] at e; cases e
    exact shrResBorrow_reborrowSharedBorrow_pos_priv isShr hpos hnotNew
      (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs)
      (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs)
      hlook hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits hlook_l hlook_r hloan_r hupd_r

theorem shrResBorrow_reborrowSharedLoan_pos_priv
    (isShr : Bool) {τ_bor : Ty}
    {Ω_l Ω₁ Ω₂ Ω₃ Ω'_r : State} {h h_loan : Hole} {ℓ₀ ℓ₁ ℓ_r : Loan}
    {w v_keep v_fresh v_l v_r v'_r : Val} {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    (hpos : h_loan.Disjoint h ∨ (h.IsPrefixOf h_loan ∧ h ≠ h_loan))
    (hnotNew : h.absId? ≠ some absId)
    (huniq_l : h.UniqueAbsIn Ω_l)
    (huniq_r : h.UniqueAbsIn (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }))
    (hnoMixed : Ω_l.NoMixedLoans)
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ w))
    (hpart : SharedReborrowVal Ω_l w v_keep v_fresh splits)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnodupInner : w.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ w.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃)
    (hlook_l : Ω_l.lookup h = some v_l)
    (hlook_r : (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).lookup h = some v_r)
    (hloan_r : SharedLoanStep (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) v_r v'_r ℓ_r)
    (hupd_r : (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).update h v'_r = some Ω'_r) :
    ∃ v'_l ℓ_l Ω'_l,
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update h v'_l = some Ω'_l ∧
      ValStateRel (mkBor isShr ℓ_l τ_bor) Ω'_l (mkBor isShr ℓ_r τ_bor) Ω'_r := by
  let A_new : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }
  have hne_abs : h.absId? ≠ some A_new.absId := by simpa [A_new] using hnotNew
  have hlook₃_h : Ω₃.lookup h = some v_r := by
    rwa [State.lookup_pushAbs_of_absId?_ne hne_abs] at hlook_r
  have h1_info : ∃ v₁, Ω₁.lookup h = some v₁ ∧ v₁.outerLoanShr? = v_l.outerLoanShr? := by
    rcases hpos with hdisj | ⟨hp, hne⟩
    · exact ⟨v_l, by rw [State.lookup_of_update_disjoint hdisj hupd, hlook_l], rfl⟩
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · exact False.elim (hne rfl)
      · obtain ⟨v₁, hv₁, hΩ₁⟩ := State.update_append_inv hlook_l (Hole.ValHole.prepend δ₀ vh') hupd
        exact ⟨v₁, State.lookup_of_update hΩ₁, Val.outerLoanShr?_of_update_prepend hv₁⟩
  obtain ⟨v₁, hlook₁, hout₁⟩ := h1_info
  obtain ⟨v₂, hlook₂', hout₂⟩ := hrew.lookup_outerLoanShr?_eq hlook₁
  obtain ⟨v₃, hlook₃', hout₃⟩ := hrewSplits.lookup_outerLoanShr?_eq hlook₂'
  rw [hlook₃'] at hlook₃_h; injection hlook₃_h with hveq; subst hveq
  have hout : v₃.outerLoanShr? = v_l.outerLoanShr? := hout₃.trans (hout₂.trans hout₁)
  rcases hloan_r with ⟨w_r, rfl, rfl⟩ | ⟨hnot_r, hfresh_r, rfl⟩
  · cases v_l with
    | loanShr ℓ_l w_l =>
      simp only [Val.outerLoanShr?, Option.some.injEq] at hout; subst hout
      have hupd_self_r := State.update_self_of_lookup_uniqueAbsIn huniq_r hlook_r
      rw [hupd_self_r] at hupd_r; injection hupd_r with hEq; subst hEq
      have hupd_self_l := State.update_self_of_lookup_uniqueAbsIn huniq_l hlook_l
      have hne_1r : ℓ₁ ≠ ℓ_r := fun e => by
        subst e
        have hc := Val.not_containsLoan_of_lookup_freshLoan hfreshLoan hlook_l
        simp [Val.containsLoan] at hc
      refine ⟨.loanShr ℓ_r w_l, ℓ_r, Ω_l, Or.inl ⟨w_l, rfl, rfl⟩, hupd_self_l, fun x hx_l _ => ?_⟩
      have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
      have hx₁ : Ω₁ (.var x) = none := (State.update_eq_none_iff hlook hupd (.var x)).mpr hx_l
      have hx₂ : Ω₂ (.var x) = none := (hrew.eq_none_iff (.var x)).mp hx₁
      have hlook_set : (Ω_l.set (.var x) (mkBor isShr ℓ_r τ_bor)).lookup h_loan = some (.loanShr ℓ₀ w) := by
        rw [State.lookup_set_ne_root _ _ hne, hlook]
      have hpart_set : SharedReborrowVal (Ω_l.set (.var x) (mkBor isShr ℓ_r τ_bor)) w v_keep v_fresh splits :=
        hpart.set_of_not_containsSym_fresh (.var x) fun _ _ => by cases isShr <;> rfl
      have hupd_set : (Ω_l.set (.var x) (mkBor isShr ℓ_r τ_bor)).update h_loan (.loanShr ℓ₁ v_fresh) =
          some (Ω₁.set (.var x) (mkBor isShr ℓ_r τ_bor)) := by
        rw [State.update_set_ne_root _ _ _ hne, hupd]; rfl
      have hnoLS_set : ¬ (Ω₁.set (.var x) (mkBor isShr ℓ_r τ_bor)).containsLoanShr ℓ₀ :=
        State.not_containsLoanShr_set_of_false hnoLoanShr (.var x) (by cases isShr <;> rfl)
      have hrew_set := hrew.set_ne_root hx₁ (mkBor isShr ℓ_r τ_bor)
      have hnoMixed_set : (Ω_l.set (.var x) (mkBor isShr ℓ_r τ_bor)).NoMixedLoans :=
        hnoMixed.set_of_no_loans (.var x) (fun _ => by cases isShr <;> rfl) (fun _ => by cases isShr <;> rfl) (fun _ => by cases isShr <;> rfl)
      rw [State.set_pushAbs_comm]
      refine StateRel.reborrowSharedLoan (regions := regions)
        hlook_set hpart_set
        (State.FreshLoan.set_of_false hfreshLoan (.var x) (by simp [hne_1r]))
        (hfreshAbs.set (.var x) (mkBor isShr ℓ_r τ_bor))
        hupd_set hnoLS_set hrew_set
        (Or.inr (StateRel.reborrowSharedLoan_freshLoan_of_noMixedLoans hnoMixed_set
          hlook_set hpart_set hupd_set hnoLS_set hrew_set))
        hnodupInner ?_
        ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq)
        (fun p hp => State.FreshLoan.set_of_false (hfreshSplits p hp) (.var x)
          (mkBor_containsLoan isShr ℓ_r p.snd τ_bor (fun e => by
            subst e
            have hc := Val.not_containsLoan_of_lookup_freshLoan (hfreshSplits p hp) hlook_l
            simp [Val.containsLoan] at hc)))
        hneSplits
        hnodupSplits
        (hrewSplits.set_ne_root hx₂ (mkBor isShr ℓ_r τ_bor))
      intro Ω_c' hupd_c' ℓ' hmem'
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
      rw [State.update_set_ne_root _ _ _ hne, hupd_c] at hupd_c'
      injection hupd_c' with hEq; subst hEq
      obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
      exact ⟨State.not_containsLoanShr_set_of_false h₁ (.var x) (by cases isShr <;> rfl),
        State.not_containsLoanMut_set_of_false h₂ (.var x) (by cases isShr <;> rfl),
        State.not_containsBorrowMut_set_of_false h₃ (.var x) (by cases isShr <;> rfl)⟩
    | _ => simp [Val.outerLoanShr?] at hout
  · have hnot_l : ∀ ℓ' y, v_l ≠ .loanShr ℓ' y := by
      rintro ℓ' y rfl
      cases v₃ with
      | loanShr ℓ'' y'' => exact hnot_r ℓ'' y'' rfl
      | _ => simp [Val.outerLoanShr?] at hout
    refine finish_sharedLoan_fresh (mkBor := fun ℓ => mkBor isShr ℓ τ_bor)
      (fun ℓ ℓ' => by cases isShr <;> simp [Val.substLoan])
      (fun ℓ ℓ' hne => by cases isShr <;> simp [Val.containsLoan, hne])
      (fun _ _ => by cases isShr <;> rfl) (fun _ _ => by cases isShr <;> rfl)
      hlook_l hnot_l hlook_r hfresh_r hupd_r (max (max (ℓ₀ + 1) (ℓ₁ + 1)) (List.maxSnd splits)) ?_
    intro ℓ hfl_l _ hle Ω'_l Ω'_r_ℓ hupd_ℓ_l hupd_ℓ_r x hx_l _
    have hne_0ℓ : ℓ₀ ≠ ℓ := Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) hle)))
    have hne_1ℓ : ℓ₁ ≠ ℓ := Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) hle)))
    have hmax_splits : List.maxSnd splits ≤ ℓ := Nat.le_trans (Nat.le_max_right _ _) hle
    have hne_mem : ∀ ℓ' ∈ w.allLoansShr, ℓ' ≠ ℓ := by
      intro ℓ' hmem heq; subst heq
      have hc := Val.not_containsLoan_of_lookup_freshLoan hfl_l hlook
      simp [Val.containsLoan, Val.containsLoan_true_of_mem_allLoansShr hmem] at hc
    have hx'_l : Ω'_l (.var x) = none := (State.update_eq_none_iff hlook_l hupd_ℓ_l (.var x)).mpr hx_l
    have hreloc : ∃ h_loan' Ω₁_w,
        h_loan'.UniqueAbsIn Ω'_l ∧
        Ω'_l.lookup h_loan' = some (.loanShr ℓ₀ w) ∧
        Ω'_l.update h_loan' (.loanShr ℓ₁ v_fresh) = some Ω₁_w ∧
        Ω₁.update h (.loanShr ℓ v₁) = some Ω₁_w ∧
        (∀ Ω_c', Ω'_l.update h_loan' (.lit .unit) = some Ω_c' →
          ∀ ℓ' ∈ w.allLoansShr, ¬ Ω_c'.containsLoanShr ℓ' ∧ ¬ Ω_c'.containsLoanMut ℓ' ∧ ¬ Ω_c'.containsBorrowMut ℓ') := by
      rcases hpos with hdisj | ⟨hp, hne⟩
      · obtain ⟨Ω₁_w, _, hlook_w, hupd_1w, hupd_w_step⟩ :=
          State.wrapLoanShr_disjoint_lookup_update ℓ hdisj hlook_l hupd_ℓ_l hupd
        rw [hlook] at hlook_w
        obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
        obtain ⟨Ω_c_w, hlook_ct, _, hupd_cw, hupd_wc⟩ :=
          State.wrapLoanShr_disjoint_lookup_update ℓ hdisj hlook_l hupd_ℓ_l hupd_c
        refine ⟨h_loan, Ω₁_w, huniq.of_update hupd_ℓ_l, hlook_w, hupd_w_step, ?_, ?_⟩
        · have hv_eq : v₁ = v_l := by
            rw [State.lookup_of_update_disjoint hdisj hupd, hlook_l] at hlook₁
            exact (Option.some.inj hlook₁).symm
          rwa [hv_eq]
        · intro Ω_c' hc' ℓ' hmem'
          rw [hupd_wc] at hc'; injection hc' with hEq; subst hEq
          obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
          exact ⟨State.not_containsLoanShr_of_update_loanShr_ne h₁ hlook_ct (hne_mem ℓ' hmem') hupd_cw,
            State.not_containsLoanMut_of_update_loanShr h₂ hlook_ct hupd_cw,
            State.not_containsBorrowMut_of_update_loanShr h₃ hlook_ct hupd_cw⟩
      · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
        obtain ⟨v₁', Ω₁_w, _, hlook₁', hlook_w, hupd_1w, hupd_w_step⟩ :=
          State.wrapLoanShr_prefix_lookup_update ℓ hlook_l hupd_ℓ_l hupd
        rw [hlook₁] at hlook₁'; injection hlook₁' with heqv; subst heqv
        rw [hlook] at hlook_w
        obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
        obtain ⟨v_c, Ω_c_w, _, hlook_ct, _, hupd_cw, hupd_wc⟩ :=
          State.wrapLoanShr_prefix_lookup_update ℓ hlook_l hupd_ℓ_l hupd_c
        refine ⟨(h.step .loanShr).append vh, Ω₁_w,
          (huniq.of_update hupd_ℓ_l).of_absId?_eq (by simp only [Hole.absId?_append']; rfl),
          hlook_w, hupd_w_step, hupd_1w, ?_⟩
        intro Ω_c' hc' ℓ' hmem'
        rw [hupd_wc] at hc'; injection hc' with hEq; subst hEq
        obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
        exact ⟨State.not_containsLoanShr_of_update_loanShr_ne h₁ hlook_ct (hne_mem ℓ' hmem') hupd_cw,
          State.not_containsLoanMut_of_update_loanShr h₂ hlook_ct hupd_cw,
          State.not_containsBorrowMut_of_update_loanShr h₃ hlook_ct hupd_cw⟩
    obtain ⟨h_loan', Ω₁_w, huniq', hlook_w, hupd_w_step, hupd_1w, huniqInner'⟩ := hreloc
    obtain ⟨v₂', Ω₂_w, hlook₂'', hupd_2w, hrew_w⟩ := hrew.of_wrapLoanShr hlook₁ hupd_1w
    rw [hlook₂'] at hlook₂''; injection hlook₂'' with heqv; subst heqv
    obtain ⟨v₃', Ω₃_w, hlook₃'', hupd_3w, hrewSplits_w⟩ := hrewSplits.of_wrapLoanShr hlook₂' hupd_2w
    rw [hlook₃'] at hlook₃''; injection hlook₃'' with heqv; subst heqv
    rw [State.update_pushAbs_of_absId?_ne Ω₃ A_new _ hne_abs, hupd_3w] at hupd_ℓ_r
    dsimp only [Option.map] at hupd_ℓ_r
    injection hupd_ℓ_r with heqΩ; subst heqΩ
    have hne_w := State.root_ne_id_of_lookup_of_eq_none hlook_w hx'_l
    have hx₁_w : Ω₁_w (.var x) = none := (State.update_eq_none_iff hlook_w hupd_w_step (.var x)).mpr hx'_l
    have hx₂_w : Ω₂_w (.var x) = none := (hrew_w.eq_none_iff (.var x)).mp hx₁_w
    have hlook_set : (Ω'_l.set (.var x) (mkBor isShr ℓ τ_bor)).lookup h_loan' = some (.loanShr ℓ₀ w) := by
      rw [State.lookup_set_ne_root _ _ hne_w, hlook_w]
    have hpart_set : SharedReborrowVal (Ω'_l.set (.var x) (mkBor isShr ℓ τ_bor)) w v_keep v_fresh splits :=
      (hpart.of_update_loanShr hlook_l hupd_ℓ_l).set_of_not_containsSym_fresh (.var x) fun _ _ => by cases isShr <;> rfl
    have hupd_set : (Ω'_l.set (.var x) (mkBor isShr ℓ τ_bor)).update h_loan' (.loanShr ℓ₁ v_fresh) =
        some (Ω₁_w.set (.var x) (mkBor isShr ℓ τ_bor)) := by
      rw [State.update_set_ne_root _ _ _ hne_w, hupd_w_step]; rfl
    have hnoLS_set : ¬ (Ω₁_w.set (.var x) (mkBor isShr ℓ τ_bor)).containsLoanShr ℓ₀ :=
      State.not_containsLoanShr_set_of_false
        (State.not_containsLoanShr_of_update_loanShr_ne hnoLoanShr hlook₁ hne_0ℓ hupd_1w)
        (.var x) (by cases isShr <;> rfl)
    have hrew_set := hrew_w.set_ne_root hx₁_w (mkBor isShr ℓ τ_bor)
    have hnoMixed_set : (Ω'_l.set (.var x) (mkBor isShr ℓ τ_bor)).NoMixedLoans :=
      (State.noMixedLoans_of_update_loanShr_fresh hnoMixed hfl_l hlook_l hupd_ℓ_l).set_of_no_loans
        (.var x) (fun _ => by cases isShr <;> rfl) (fun _ => by cases isShr <;> rfl) (fun _ => by cases isShr <;> rfl)
    rw [State.set_pushAbs_comm]
    refine StateRel.reborrowSharedLoan (regions := regions)
      hlook_set hpart_set
      (State.FreshLoan.set_of_false
        (State.freshLoan_of_update_loanShr_ne hfreshLoan hlook_l hne_1ℓ hupd_ℓ_l)
        (.var x) (by simp [hne_1ℓ]))
      ((hfreshAbs.of_update_priv hupd_ℓ_l).set (.var x) (mkBor isShr ℓ τ_bor))
      hupd_set hnoLS_set hrew_set
      (Or.inr (StateRel.reborrowSharedLoan_freshLoan_of_noMixedLoans hnoMixed_set
        hlook_set hpart_set hupd_set hnoLS_set hrew_set))
      hnodupInner ?_
      ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq')
      (fun p hp => State.FreshLoan.set_of_false
        (State.freshLoan_of_update_loanShr_ne (hfreshSplits p hp) hlook_l
          (Nat.ne_of_lt (Nat.lt_of_lt_of_le (List.lt_maxSnd hp) hmax_splits)) hupd_ℓ_l)
        (.var x) (mkBor_containsLoan isShr ℓ p.snd τ_bor (Nat.ne_of_lt (Nat.lt_of_lt_of_le (List.lt_maxSnd hp) hmax_splits))))
      hneSplits
      hnodupSplits
      (hrewSplits_w.set_ne_root hx₂_w (mkBor isShr ℓ τ_bor))
    intro Ω_c' hupd_c' ℓ' hmem'
    obtain ⟨Ω_c_w, hupd_cw, _⟩ := State.update_lookup_self hlook_w (.lit .unit)
    rw [State.update_set_ne_root _ _ _ hne_w, hupd_cw] at hupd_c'
    injection hupd_c' with hEq; subst hEq
    obtain ⟨h₁, h₂, h₃⟩ := huniqInner' Ω_c_w hupd_cw ℓ' hmem'
    exact ⟨State.not_containsLoanShr_set_of_false h₁ (.var x) (by cases isShr <;> rfl),
      State.not_containsLoanMut_set_of_false h₂ (.var x) (by cases isShr <;> rfl),
      State.not_containsBorrowMut_set_of_false h₃ (.var x) (by cases isShr <;> rfl)⟩

theorem shrResBorrow_reborrowSharedLoan
    (isShr : Bool) {τ_bor : Ty}
    {Ω_l Ω₁ Ω₂ Ω₃ Ω'_r : State} {h h_loan : Hole} {ℓ₀ ℓ₁ ℓ_r : Loan}
    {w v_keep v_fresh v_l v_r v'_r : Val} {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    (hnotAbs : h.insideAbs = Bool.false)
    (hnotShr : h.insideSharedValue = Bool.false)
    (hnoMixed : Ω_l.NoMixedLoans)
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ w))
    (hpart : SharedReborrowVal Ω_l w v_keep v_fresh splits)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnodupInner : w.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ w.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃)
    (hlook_l : Ω_l.lookup h = some v_l)
    (hlook_r : (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).lookup h = some v_r)
    (hloan_r : SharedLoanStep (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) v_r v'_r ℓ_r)
    (hupd_r : (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).update h v'_r = some Ω'_r) :
    ∃ v'_l ℓ_l Ω'_l,
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update h v'_l = some Ω'_l ∧
      ValStateRel (mkBor isShr ℓ_l τ_bor) Ω'_l (mkBor isShr ℓ_r τ_bor) Ω'_r := by
  by_cases hp₀ : h_loan.IsPrefixOf h
  · have heq := Hole.not_strict_prefix_of_loanShr_not_insideSharedValue hlook hlook_l hnotShr hp₀
    subst heq
    rw [hlook] at hlook_l; injection hlook_l with hveq; subst hveq
    let A_new : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }
    have hlook₃_h : Ω₃.lookup h_loan = some v_r := by
      rwa [State.lookup_pushAbs_of_not_insideAbs Ω₃ A_new hnotAbs] at hlook_r
    have hlook₁_h : Ω₁.lookup h_loan = some (.loanShr ℓ₁ v_fresh) := State.lookup_of_update hupd
    obtain ⟨v_mid, hlook_mid, hout_mid⟩ := hrew.lookup_outerLoanShr?_eq hlook₁_h
    obtain ⟨v₃, hlook₃', hout₃⟩ := hrewSplits.lookup_outerLoanShr?_eq hlook_mid
    rw [hlook₃'] at hlook₃_h; injection hlook₃_h with hveq; subst hveq
    have hout₂ : v₃.outerLoanShr? = (Val.loanShr ℓ₁ v_fresh).outerLoanShr? := hout₃.trans hout_mid
    rcases hloan_r with ⟨w_r, rfl, rfl⟩ | ⟨hnot_r, _, _⟩
    · simp only [Val.outerLoanShr?, Option.some.injEq] at hout₂; subst hout₂
      have hupd_self_r := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_r
      rw [hupd_self_r] at hupd_r; injection hupd_r with hEq; subst hEq
      have hupd_self_l := State.update_self_of_lookup_not_insideAbs hnotAbs hlook
      have hne_r0 : ℓ_r ≠ ℓ₀ := fun e => by
        subst e
        have hc := Val.not_containsLoan_of_lookup_freshLoan hfreshLoan hlook
        simp [Val.containsLoan] at hc
      refine ⟨.loanShr ℓ₀ w, ℓ₀, Ω_l, Or.inl ⟨w, rfl, rfl⟩, hupd_self_l, fun x hx_l _ => ?_⟩
      have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
      have hx₁ : Ω₁ (.var x) = none := (State.update_eq_none_iff hlook hupd (.var x)).mpr hx_l
      have hx₂ : Ω₂ (.var x) = none := (hrew.eq_none_iff (.var x)).mp hx₁
      have hrew₁ := hrew.set_ne_root hx₁ (mkBor isShr ℓ₀ τ_bor)
      have hrew_full : RewriteBorrowShrRes ℓ₀ ℓ_r (Ω₁.set (.var x) (mkBor isShr ℓ₀ τ_bor)) (Ω₂.set (.var x) (mkBor isShr ℓ_r τ_bor)) :=
        .step_mkBor isShr hrew₁ (h := .id (.var x))
          (State.set_self Ω₂ (.var x) (mkBor isShr ℓ₀ τ_bor))
          (by simp [State.update, State.set_set_self])
          trivial
      have hlook_set : (Ω_l.set (.var x) (mkBor isShr ℓ₀ τ_bor)).lookup h_loan = some (.loanShr ℓ₀ w) := by
        rw [State.lookup_set_ne_root _ _ hne, hlook]
      have hpart_set : SharedReborrowVal (Ω_l.set (.var x) (mkBor isShr ℓ₀ τ_bor)) w v_keep v_fresh splits :=
        hpart.set_of_not_containsSym_fresh (.var x) fun _ _ => by cases isShr <;> rfl
      have hupd_set : (Ω_l.set (.var x) (mkBor isShr ℓ₀ τ_bor)).update h_loan (.loanShr ℓ_r v_fresh) =
          some (Ω₁.set (.var x) (mkBor isShr ℓ₀ τ_bor)) := by
        rw [State.update_set_ne_root _ _ _ hne, hupd]; rfl
      have hnoLS_set : ¬ (Ω₁.set (.var x) (mkBor isShr ℓ₀ τ_bor)).containsLoanShr ℓ₀ :=
        State.not_containsLoanShr_set_of_false hnoLoanShr (.var x) (by cases isShr <;> rfl)
      have hnoMixed_set : (Ω_l.set (.var x) (mkBor isShr ℓ₀ τ_bor)).NoMixedLoans :=
        hnoMixed.set_of_no_loans (.var x) (fun _ => by cases isShr <;> rfl) (fun _ => by cases isShr <;> rfl) (fun _ => by cases isShr <;> rfl)
      rw [State.set_pushAbs_comm]
      refine StateRel.reborrowSharedLoan (regions := regions)
        hlook_set hpart_set
        (State.FreshLoan.set_of_false hfreshLoan (.var x) (by simp [hne_r0]))
        (hfreshAbs.set (.var x) (mkBor isShr ℓ₀ τ_bor))
        hupd_set hnoLS_set hrew_full
        (Or.inr (StateRel.reborrowSharedLoan_freshLoan_of_noMixedLoans hnoMixed_set
          hlook_set hpart_set hupd_set hnoLS_set hrew_full))
        hnodupInner ?_
        ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq)
        (fun p hp => State.FreshLoan.set_of_false (hfreshSplits p hp) (.var x)
          (mkBor_containsLoan isShr ℓ₀ p.snd τ_bor (fun e => by
            subst e
            have hc := Val.not_containsLoan_of_lookup_freshLoan (hfreshSplits p hp) hlook
            simp [Val.containsLoan] at hc)))
        hneSplits
        hnodupSplits
        (hrewSplits.set_ne_root hx₂ (mkBor isShr ℓ_r τ_bor))
      intro Ω_c' hupd_c' ℓ' hmem'
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
      rw [State.update_set_ne_root _ _ _ hne, hupd_c] at hupd_c'
      injection hupd_c' with hEq; subst hEq
      obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
      exact ⟨State.not_containsLoanShr_set_of_false h₁ (.var x) (by cases isShr <;> rfl),
        State.not_containsLoanMut_set_of_false h₂ (.var x) (by cases isShr <;> rfl),
        State.not_containsBorrowMut_set_of_false h₃ (.var x) (by cases isShr <;> rfl)⟩
    · cases v₃ with
      | loanShr ℓ' y' => exact False.elim (hnot_r ℓ' y' rfl)
      | _ => simp [Val.outerLoanShr?] at hout₂
  · have hpos : h_loan.Disjoint h ∨ (h.IsPrefixOf h_loan ∧ h ≠ h_loan) := by
      by_cases hp : h.IsPrefixOf h_loan
      · by_cases heq : h = h_loan
        · subst heq
          exact False.elim (hp₀ (Hole.isPrefixOf_refl _))
        · exact Or.inr ⟨hp, heq⟩
      · exact Or.inl ⟨hp₀, hp⟩
    have hnotNew : h.absId? ≠ some absId := by
      intro e
      have hin := Hole.absId?_eq_none_of_insideAbs_false hnotAbs
      rw [hin] at e; cases e
    exact shrResBorrow_reborrowSharedLoan_pos_priv isShr hpos hnotNew
      (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs)
      (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs)
      hnoMixed hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew
      hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
      hlook_l hlook_r hloan_r hupd_r

theorem State.exists_lookup_loanShr_ty_of_update_loanShr'
    {Ω Ω' : State} {h_l h_t : Hole} {ℓ₀ ℓ : Loan} {u₀ v_t : Val}
    (hlook_l0 : Ω.lookup h_l = some (.loanShr ℓ₀ u₀))
    (hlook_t : Ω.lookup h_t = some v_t)
    (hupd : Ω.update h_t (.loanShr ℓ v_t) = some Ω') :
    ∃ h_l' u₀', Ω'.lookup h_l' = some (.loanShr ℓ₀ u₀') ∧ EqUpToRegions u₀'.ty u₀.ty := by
  by_cases hp : h_t.IsPrefixOf h_l
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    have hstep : Ω'.lookup (h_t.step .loanShr) = some v_t := by
      simp [State.lookup, State.lookup_of_update hupd]
    refine ⟨(h_t.step .loanShr).append vh, u₀, ?_, .refl _⟩
    rw [State.lookup_append hstep vh, ← State.lookup_append hlook_t vh, hlook_l0]
  · by_cases hp' : h_l.IsPrefixOf h_t
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp'
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · exact False.elim (hp (Hole.isPrefixOf_refl _))
      · have hlook_vh : (Val.loanShr ℓ₀ u₀).lookup (Hole.ValHole.prepend δ₀ vh') = some v_t := by
          rw [← State.lookup_append hlook_l0]; exact hlook_t
        obtain ⟨z, hz_upd, hΩ_upd⟩ := State.update_append_inv hlook_l0 (Hole.ValHole.prepend δ₀ vh') hupd
        have hzty := Val.update_ty_eqUpToRegions hlook_vh hz_upd (.refl _)
        have hout := Val.outerLoanShr?_of_update_prepend hz_upd
        cases z with
        | loanShr ℓ' u' =>
          simp only [Val.outerLoanShr?, Option.some.injEq] at hout; subst hout
          exact ⟨h_l, u', State.lookup_of_update hΩ_upd, hzty⟩
        | _ => simp [Val.outerLoanShr?] at hout
    · have hdisj : h_t.Disjoint h_l := ⟨hp, hp'⟩
      exact ⟨h_l, u₀, by rw [State.lookup_of_update_disjoint hdisj hupd, hlook_l0], .refl _⟩

theorem State.exists_lookup_loanShr_of_update_loanShr'
    {Ω Ω' : State} {h_l h_t : Hole} {ℓ₀ ℓ : Loan} {u₀ v_t : Val}
    (hlook_l0 : Ω.lookup h_l = some (.loanShr ℓ₀ u₀))
    (hlook_t : Ω.lookup h_t = some v_t)
    (hupd : Ω.update h_t (.loanShr ℓ v_t) = some Ω') :
    ∃ h_l' u₀', Ω'.lookup h_l' = some (.loanShr ℓ₀ u₀') := by
  by_cases hp : h_t.IsPrefixOf h_l
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    have hstep : Ω'.lookup (h_t.step .loanShr) = some v_t := by
      simp [State.lookup, State.lookup_of_update hupd]
    refine ⟨(h_t.step .loanShr).append vh, u₀, ?_⟩
    rw [State.lookup_append hstep vh, ← State.lookup_append hlook_t vh, hlook_l0]
  · by_cases hp' : h_l.IsPrefixOf h_t
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp'
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · exact False.elim (hp (Hole.isPrefixOf_refl _))
      · obtain ⟨z, hz_upd, hΩ_upd⟩ := State.update_append_inv hlook_l0 (Hole.ValHole.prepend δ₀ vh') hupd
        have hout := Val.outerLoanShr?_of_update_prepend hz_upd
        cases z with
        | loanShr ℓ' u' =>
          simp only [Val.outerLoanShr?, Option.some.injEq] at hout; subst hout
          exact ⟨h_l, u', State.lookup_of_update hΩ_upd⟩
        | _ => simp [Val.outerLoanShr?] at hout
    · have hdisj : h_t.Disjoint h_l := ⟨hp, hp'⟩
      exact ⟨h_l, u₀, by rw [State.lookup_of_update_disjoint hdisj hupd, hlook_l0]⟩

theorem State.lookup_removeAbs_of_not_insideAbs
    (Ω : State) (absId : AbsId) {h : Hole} (hnotAbs : h.insideAbs = Bool.false) :
    (Ω.removeAbs absId).lookup h = Ω.lookup h := by
  induction h with
  | id _ => rfl
  | abs _ _ => cases hnotAbs
  | step _ δ ih => cases δ <;> simp [State.lookup, ih hnotAbs]

theorem State.update_removeAbs_of_not_insideAbs
    (Ω : State) (absId : AbsId) {h : Hole} (w : Val) (hnotAbs : h.insideAbs = Bool.false) :
    (Ω.removeAbs absId).update h w = (Ω.update h w).map (fun Ω' => Ω'.removeAbs absId) := by
  induction h generalizing w with
  | id _ => rfl
  | abs _ _ => cases hnotAbs
  | step h' δ ih =>
    have hlook_eq := State.lookup_removeAbs_of_not_insideAbs Ω absId (h := h') hnotAbs
    cases δ <;> simp only [State.update] <;> rw [hlook_eq]
    all_goals split <;> simp [ih _ hnotAbs]

theorem Hole.insideAbs_append_eq (h : Hole) (vh : ValHole) :
    (h.append vh).insideAbs = h.insideAbs := by
  induction vh with
  | here => rfl
  | step _ _ ih => exact ih

theorem State.lookup_updateAbsVals_not_insideAbs_priv
    (Ω : State) (absId : AbsId) (vals' : List Val) {h : Hole} (hnotAbs : h.insideAbs = Bool.false) :
    (Ω.updateAbsVals absId vals').lookup h = Ω.lookup h := by
  induction h with
  | id _ => rfl
  | abs _ _ => cases hnotAbs
  | step _ δ ih => cases δ <;> simp [State.lookup, ih hnotAbs]

theorem State.update_updateAbsVals_not_insideAbs_priv
    (Ω : State) (absId : AbsId) (vals' : List Val) {h : Hole} (w : Val) (hnotAbs : h.insideAbs = Bool.false) :
    (Ω.updateAbsVals absId vals').update h w = (Ω.update h w).map (fun Ω' => Ω'.updateAbsVals absId vals') := by
  induction h generalizing w with
  | id _ => rfl
  | abs _ _ => cases hnotAbs
  | step h' δ ih =>
    have hlook_eq := State.lookup_updateAbsVals_not_insideAbs_priv Ω absId vals' (h := h') hnotAbs
    cases δ <;> simp only [State.update] <;> rw [hlook_eq]
    all_goals split <;> simp [ih _ hnotAbs]

private theorem State.lookup_pushAbsList_of_not_insideAbs
    (Ω : State) (As : List RegionAbs) {h : Hole} (hnotAbs : h.insideAbs = Bool.false) :
    (Ω.pushAbsList As).lookup h = Ω.lookup h := by
  induction h with
  | id _ => rfl
  | abs _ _ => cases hnotAbs
  | step _ δ ih => cases δ <;> simp [State.lookup, ih hnotAbs]

private theorem State.update_pushAbsList_of_not_insideAbs
    (Ω : State) (As : List RegionAbs) {h : Hole} (w : Val) (hnotAbs : h.insideAbs = Bool.false) :
    (Ω.pushAbsList As).update h w = (Ω.update h w).map (fun Ω' => Ω'.pushAbsList As) := by
  induction h generalizing w with
  | id _ => rfl
  | abs _ _ => cases hnotAbs
  | step h' δ ih =>
    have hlook_eq := State.lookup_pushAbsList_of_not_insideAbs Ω As (h := h') hnotAbs
    cases δ <;> simp only [State.update] <;> rw [hlook_eq]
    all_goals split <;> simp [ih _ hnotAbs]

theorem State.lookup_erase_ne_root_priv
    (Ω : State) {i : Ident} {h : Hole} (hne : h.root ≠ .id i) :
    (Ω.erase i).lookup h = Ω.lookup h := by
  induction h with
  | id j =>
    have hji : j ≠ i := fun e => hne (by rw [e]; rfl)
    simp [State.lookup, State.erase_apply, beq_false_of_ne hji]
  | abs _ _ => rfl
  | step _ δ ih => cases δ <;> simp [State.lookup, ih hne]

theorem State.update_erase_ne_root_priv
    (Ω : State) {i : Ident} {h : Hole} (w : Val) (hne : h.root ≠ .id i) :
    (Ω.erase i).update h w = (Ω.update h w).map (fun Ω' => Ω'.erase i) := by
  induction h generalizing w with
  | id j =>
    have hji : j ≠ i := fun e => hne (by rw [e]; rfl)
    simp only [State.update, Option.map]
    apply congrArg some
    apply State.ext
    · intro k
      simp only [State.set_apply, State.erase_apply]
      by_cases hk₁ : k == j <;> by_cases hk₂ : k == i
      · exfalso; exact hji ((eq_of_beq hk₁).symm.trans (eq_of_beq hk₂))
      · simp [hk₁, hk₂]
      · simp [hk₁, hk₂]
      · simp [hk₁, hk₂]
    · rfl
  | abs absId idx =>
    simp only [State.update]
    have hf : (Ω.erase i).findAbs? absId = Ω.findAbs? absId := rfl
    rw [hf]
    cases Ω.findAbs? absId with
    | none => rfl
    | some A =>
      simp only []
      split <;> rfl
  | step h' δ ih =>
    have hlook_eq := State.lookup_erase_ne_root_priv Ω (h := h') hne
    cases δ <;> simp only [State.update] <;> rw [hlook_eq]
    all_goals split <;> simp [ih _ hne]

/-- Core `StateRel`-induction engine for `shrResBorrow_preserves_holds`. -/
theorem shrResBorrow_aux
    (isShr : Bool) {τ_bor : Ty}
    {Ω_l Ω_r : State} (hrel : StateRel Ω_l Ω_r)
    {x_p : Var} {h : Hole}
    (hroot : h.root = .id (.var x_p))
    (hnotAbs : h.insideAbs = Bool.false)
    (hnotShr : h.insideSharedValue = Bool.false)
    (hnoMixed : Ω_l.NoMixedLoans)
    {v_l v_r v'_r : Val} {ℓ_r : Loan} {Ω'_r : State}
    (hlook_l : Ω_l.lookup h = some v_l)
    (hlook_r : Ω_r.lookup h = some v_r)
    (himm_r : v_r.canTakeImmBor = Bool.true)
    (hloan_r : SharedLoanStep Ω_r v_r v'_r ℓ_r)
    (hupd_r : Ω_r.update h v'_r = some Ω'_r) :
    ∃ v'_l ℓ_l Ω'_l,
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update h v'_l = some Ω'_l ∧
      ValStateRel (mkBor isShr ℓ_l τ_bor) Ω'_l (mkBor isShr ℓ_r τ_bor) Ω'_r := by
  have hne_uv : ∀ (u₀ : Unnamed) (x : Var), Ident.unnamed u₀ ≠ Ident.var x := fun _ _ e => by cases e
  induction hrel generalizing v_l v_r v'_r ℓ_r Ω'_r with
  | refl Ω =>
    rw [hlook_l] at hlook_r; injection hlook_r with hveq; subst hveq
    exact ⟨v'_r, ℓ_r, Ω'_r, hloan_r, hupd_r, ValStateRel.refl _ _⟩
  | @trans Ω₀ Ω_mid Ω₂ h₁ h₂ ih₁ ih₂ =>
    obtain ⟨v_mid, hlook_mid, href_mid⟩ := h₂.lookup_refinesAtHole hroot hnotShr hlook_r
    have himm_mid : v_mid.canTakeImmBor = Bool.true := href_mid.2.2.2.1 himm_r
    have hnoMixed_mid : Ω_mid.NoMixedLoans := h₁.preserves_noMixedLoans hnoMixed
    obtain ⟨v'_mid, ℓ_mid, Ω'_mid, hloan_mid, hupd_mid, hval₂⟩ :=
      ih₂ hnoMixed_mid hlook_mid hlook_r himm_r hloan_r hupd_r
    obtain ⟨v'_l, ℓ_l, Ω'_l, hloan_l, hupd_l, hval₁⟩ :=
      ih₁ hnoMixed hlook_l hlook_mid himm_mid hloan_mid hupd_mid
    exact ⟨v'_l, ℓ_l, Ω'_l, hloan_l, hupd_l, ValStateRel.trans hval₁ hval₂⟩
  | @toSymbolic Ω_l Ω_r h₀ u σ₀ τ hlook hplain hfreshSym hupd hsize hty huniq =>
    exact shrResBorrow_toSymbolic isShr hnotAbs hnoMixed hlook hplain hfreshSym hupd hsize hty huniq
      hlook_l hlook_r hloan_r hupd_r
  | @moveValue Ω_l Ω₁ h₀ u u₀ τ hlook hnoOuter hnotInBor hnotInAbs hupd hfreshAnon hsize hnotBot hty =>
    have hne_hu : h.root ≠ .id (.unnamed u₀) := by rw [hroot]; intro e; cases e
    have hlook₁ : Ω₁.lookup h = some v_r := by
      rwa [State.lookup_set_ne_root _ _ hne_hu] at hlook_r
    have hdisj : h₀.Disjoint h :=
      Hole.disjoint_of_canTakeImmBor_bad_atomic (State.lookup_of_update hupd)
        Val.isAtomic_bot rfl hlook₁ himm_r
    have hlook_eq : (Ω₁.set (.unnamed u₀) u).lookup h = Ω_l.lookup h := by
      rw [State.lookup_set_ne_root _ _ hne_hu, State.lookup_of_update_disjoint hdisj hupd]
    refine finish_shrResBorrow_disjoint isShr hnotAbs hnoMixed hlook_l hlook_r hlook_eq hloan_r hupd_r 0 ?_
    intro ℓ w Ω_a Ω_b x hupd_a hupd_b _ _ _ hx_a _ _
    obtain ⟨Ω₁_b, hupd₁_b, _⟩ := State.update_lookup_self hlook₁ (.loanShr ℓ w)
    rw [State.update_set_ne_root _ _ _ hne_hu, hupd₁_b] at hupd_b
    injection hupd_b with hEq_b; subst hEq_b
    have hlook_a_h₀ : Ω_a.lookup h₀ = some u := by
      rw [State.lookup_of_update_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a, hlook]
    obtain ⟨Ω_ab, h₁, h₂⟩ := State.update_comm_of_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a hupd
    rw [hupd₁_b] at h₂; injection h₂ with hEq; subst hEq
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook_a_h₀ hx_a
    have hfreshAnon_b : Ω₁_b (.unnamed u₀) = none := by
      rw [State.update_apply_ne_root hupd₁_b hne_hu, hfreshAnon]
    rw [State.set_set_comm Ω₁_b u _ (hne_uv u₀ x)]
    exact StateRel.moveValue
      (by rw [State.lookup_set_ne_root _ _ hne, hlook_a_h₀])
      hnoOuter hnotInBor hnotInAbs
      (by rw [State.update_set_ne_root _ _ _ hne, h₁]; rfl)
      (by rw [State.set_ne _ _ (hne_uv u₀ x), hfreshAnon_b])
      hsize hnotBot hty
  | @toAbs Ω_l u₀ u As hu hto hnodup hfresh =>
    have hne_hu : h.root ≠ .id (.unnamed u₀) := by rw [hroot]; intro e; cases e
    have hlook_eq : ((Ω_l.erase (.unnamed u₀)).pushAbsList As).lookup h = Ω_l.lookup h := by
      rw [State.lookup_pushAbsList_of_not_insideAbs _ _ hnotAbs, State.lookup_erase_ne_root_priv _ hne_hu]
    refine finish_shrResBorrow_disjoint isShr hnotAbs hnoMixed hlook_l hlook_r hlook_eq hloan_r hupd_r 0 ?_
    intro ℓ w Ω_a Ω_b x hupd_a hupd_b _ _ _ _ _ _
    rw [State.update_pushAbsList_of_not_insideAbs _ _ _ hnotAbs,
        State.update_erase_ne_root_priv _ _ hne_hu, hupd_a] at hupd_b
    injection hupd_b with hEq; subst hEq
    have hcomm : ((Ω_a.erase (.unnamed u₀)).pushAbsList As).set (.var x) (mkBor isShr ℓ τ_bor) =
        (((Ω_a.set (.var x) (mkBor isShr ℓ τ_bor)).erase (.unnamed u₀)).pushAbsList As) := by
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
    have hu_a : Ω_a (.unnamed u₀) = some u := by
      rw [State.update_apply_ne_root hupd_a hne_hu, hu]
    exact StateRel.toAbs
      (by rw [State.set_ne _ _ (hne_uv u₀ x), hu_a])
      hto hnodup (fun A hA => ((hfresh A hA).of_update_priv hupd_a).set (.var x) (mkBor isShr ℓ τ_bor))
  | @mergeAbs Ω_l A₀ A₁ A hA₀ hA₁ hne_abs hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    have hlook_eq : (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).lookup h = Ω_l.lookup h := by
      rw [State.lookup_pushAbs_of_not_insideAbs _ _ hnotAbs,
          State.lookup_removeAbs_of_not_insideAbs _ _ hnotAbs,
          State.lookup_removeAbs_of_not_insideAbs _ _ hnotAbs]
    refine finish_shrResBorrow_disjoint isShr hnotAbs hnoMixed hlook_l hlook_r hlook_eq hloan_r hupd_r 0 ?_
    intro ℓ w Ω_a Ω_b x hupd_a hupd_b hlook_a _ hnoMixed_a _ _ hcases
    rw [State.update_pushAbs_of_not_insideAbs _ _ _ hnotAbs,
        State.update_removeAbs_of_not_insideAbs _ _ _ hnotAbs,
        State.update_removeAbs_of_not_insideAbs _ _ _ hnotAbs, hupd_a] at hupd_b
    injection hupd_b with hEq; subst hEq
    have habs_a : Ω_a.abs = Ω_l.abs := State.update_abs_eq_of_not_insideAbs hnotAbs hupd_a
    have hA₀_a : Ω_a.findAbs? A₀.absId = some A₀ := by simp [State.findAbs?, habs_a] at hA₀ ⊢; exact hA₀
    have hA₁_a : Ω_a.findAbs? A₁.absId = some A₁ := by simp [State.findAbs?, habs_a] at hA₁ ⊢; exact hA₁
    have huniq₀_a : Ω_a.UniqueAbsAt A₀.absId := huniq₀.of_update hupd_a
    have huniq₁_a : Ω_a.UniqueAbsAt A₁.absId := huniq₁.of_update hupd_a
    have hfreshAbs_a : ((Ω_a.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId := by
      simpa [State.FreshAbsId, State.containsAbsId, State.removeAbs, habs_a] using hfreshAbs
    refine StateRel.mergeAbs hA₀_a hA₁_a hne_abs hmerge
      ((State.uniqueAbsAt_set _ _ _ _).mpr huniq₀_a)
      ((State.uniqueAbsAt_set _ _ _ _).mpr huniq₁_a)
      hfreshAbs_a ?_ ?_
    · intro ℓ' h₁ h₂
      have hno_rem : ¬ ((Ω_a.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ' := by
        rcases hcases with ⟨rfl, _⟩ | ⟨hw_eq, _, hfl_l, _⟩
        · exact hnoDupShr ℓ' h₁ h₂
        · subst hw_eq
          have hne_ℓ : ℓ' ≠ ℓ := fun e => by
            subst e
            exact hfl_l (State.containsLoan_of_containsBorrowShrRes_priv
              (Or.inr ⟨A₁, List.mem_of_find?_eq_some hA₁, h₁⟩))
          have hupd_rem : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).update h (.loanShr ℓ w) =
              some ((Ω_a.removeAbs A₀.absId).removeAbs A₁.absId) := by
            rw [State.update_removeAbs_of_not_insideAbs _ _ _ hnotAbs,
                State.update_removeAbs_of_not_insideAbs _ _ _ hnotAbs, hupd_a]; rfl
          have hlook_rem : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).lookup h = some w := by
            rw [State.lookup_removeAbs_of_not_insideAbs _ _ hnotAbs,
                State.lookup_removeAbs_of_not_insideAbs _ _ hnotAbs, hlook_l]
          exact State.not_containsLoanShr_of_update_loanShr_ne (hnoDupShr ℓ' h₁ h₂) hlook_rem hne_ℓ hupd_rem
      exact State.not_containsLoanShr_set_of_false hno_rem (.var x) (by cases isShr <;> rfl)
    · intro ℓ' h₁ h₂
      obtain ⟨hfl_rem, hA_no⟩ := hnoDupMut ℓ' h₁ h₂
      have hshr_a : Ω_a.containsLoanShr ℓ :=
        (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
          (State.AnyValTree.of_lookup hlook_a (by simp [Val.treeSum, fLoanShr]))
      have hlm_a : Ω_a.containsLoanMut ℓ' :=
        Or.inr ⟨A₀, List.mem_of_find?_eq_some hA₀_a, h₁⟩
      have hne_ℓ : ℓ' ≠ ℓ := fun e => (hnoMixed_a ℓ hshr_a).1 (e ▸ hlm_a)
      have hfl_rem_a : ((Ω_a.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ' := by
        rcases hcases with ⟨rfl, _⟩ | ⟨hw_eq, _, _, _⟩
        · exact hfl_rem
        · subst hw_eq
          have hupd_rem : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).update h (.loanShr ℓ w) =
              some ((Ω_a.removeAbs A₀.absId).removeAbs A₁.absId) := by
            rw [State.update_removeAbs_of_not_insideAbs _ _ _ hnotAbs,
                State.update_removeAbs_of_not_insideAbs _ _ _ hnotAbs, hupd_a]; rfl
          have hlook_rem : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).lookup h = some w := by
            rw [State.lookup_removeAbs_of_not_insideAbs _ _ hnotAbs,
                State.lookup_removeAbs_of_not_insideAbs _ _ hnotAbs, hlook_l]
          exact State.freshLoan_of_update_loanShr_ne hfl_rem hlook_rem hne_ℓ hupd_rem
      exact ⟨State.FreshLoan.set_of_false hfl_rem_a (.var x) (by simp [hne_ℓ]), hA_no⟩
  | @clearAbs Ω_l A hA hempty huniq =>
    have hlook_eq : (Ω_l.removeAbs A.absId).lookup h = Ω_l.lookup h :=
      State.lookup_removeAbs_of_not_insideAbs _ _ hnotAbs
    refine finish_shrResBorrow_disjoint isShr hnotAbs hnoMixed hlook_l hlook_r hlook_eq hloan_r hupd_r 0 ?_
    intro ℓ w Ω_a Ω_b x hupd_a hupd_b _ _ _ _ _ _
    rw [State.update_removeAbs_of_not_insideAbs _ _ _ hnotAbs, hupd_a] at hupd_b
    injection hupd_b with hEq; subst hEq
    have habs_a : Ω_a.abs = Ω_l.abs := State.update_abs_eq_of_not_insideAbs hnotAbs hupd_a
    have hA_a : Ω_a.findAbs? A.absId = some A := by simp [State.findAbs?, habs_a] at hA ⊢; exact hA
    exact StateRel.clearAbs hA_a hempty ((State.uniqueAbsAt_set _ _ _ _).mpr (huniq.of_update hupd_a))
  | @freshMutLoan Ω_l Ω₁ h₀ u ℓ₀ τ u₀ hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs hty =>
    have hne_hu : h.root ≠ .id (.unnamed u₀) := by rw [hroot]; intro e; cases e
    have hlook₁ : Ω₁.lookup h = some v_r := by
      rwa [State.lookup_set_ne_root _ _ hne_hu] at hlook_r
    have hdisj : h₀.Disjoint h :=
      Hole.disjoint_of_canTakeImmBor_bad_atomic (State.lookup_of_update hupd)
        (Val.isAtomic_loanMut ℓ₀) rfl hlook₁ himm_r
    have hlook_eq : (Ω₁.set (.unnamed u₀) (.borrowMut ℓ₀ u)).lookup h = Ω_l.lookup h := by
      rw [State.lookup_set_ne_root _ _ hne_hu, State.lookup_of_update_disjoint hdisj hupd]
    refine finish_shrResBorrow_disjoint isShr hnotAbs hnoMixed hlook_l hlook_r hlook_eq hloan_r hupd_r (ℓ₀ + 1) ?_
    intro ℓ w Ω_a Ω_b x hupd_a hupd_b hlook_a _ _ hx_a _ hcases
    obtain ⟨Ω₁_b, hupd₁_b, _⟩ := State.update_lookup_self hlook₁ (.loanShr ℓ w)
    rw [State.update_set_ne_root _ _ _ hne_hu, hupd₁_b] at hupd_b
    injection hupd_b with hEq_b; subst hEq_b
    have hlook_a_h₀ : Ω_a.lookup h₀ = some u := by
      rw [State.lookup_of_update_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a, hlook]
    obtain ⟨Ω_ab, h₁, h₂⟩ := State.update_comm_of_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a hupd
    rw [hupd₁_b] at h₂; injection h₂ with hEq; subst hEq
    have hfl_a : Ω_a.FreshLoan ℓ₀ := by
      rcases hcases with ⟨rfl, _⟩ | ⟨hw_eq, hle, _, _⟩
      · exact hfreshLoan
      · subst hw_eq
        exact State.freshLoan_of_update_loanShr_ne hfreshLoan hlook_l (Nat.ne_of_lt hle) hupd_a
    have hne_0ℓ : ℓ₀ ≠ ℓ := fun e => by
      subst e
      have hc := Val.not_containsLoan_of_lookup_freshLoan hfl_a hlook_a
      simp [Val.containsLoan] at hc
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook_a_h₀ hx_a
    have hfreshAnon_b : Ω₁_b (.unnamed u₀) = none := by
      rw [State.update_apply_ne_root hupd₁_b hne_hu, hfreshAnon]
    rw [State.set_set_comm Ω₁_b _ _ (hne_uv u₀ x)]
    exact StateRel.freshMutLoan
      (by rw [State.lookup_set_ne_root _ _ hne, hlook_a_h₀])
      (State.FreshLoan.set_of_false hfl_a (.var x) (by simp [hne_0ℓ]))
      (by rw [State.update_set_ne_root _ _ _ hne, h₁]; rfl)
      (by rw [State.set_ne _ _ (hne_uv u₀ x), hfreshAnon_b])
      hsize hnotInShr hnotInAbs hty
  | @freshSharedLoan Ω_l Ω_r h₀ u ℓ₀ hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan =>
    exact shrResBorrow_freshSharedLoan isShr hnotAbs hnotShr hnoMixed hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan
      hlook_l hlook_r hloan_r hupd_r
  | @reborrowMutBorrow Ω_l Ω₁ h₀ ℓ₀ ℓ₁ u τ u₀ hlook hfreshLoan hupd hfreshAnon hsize huniq hty =>
    exact shrResBorrow_reborrowMutBorrow isShr hroot hnotAbs hnoMixed hlook hfreshLoan hupd hfreshAnon hsize huniq hty
      hlook_l hlook_r hloan_r hupd_r
  | @freshSharedBorrow Ω_l h₀ ℓ₀ u u₀ τ₀ hlook hfreshAnon hty =>
    have hne_hu : h.root ≠ .id (.unnamed u₀) := by rw [hroot]; intro e; cases e
    have hlook_eq : (Ω_l.set (.unnamed u₀) (.borrowShr ℓ₀ τ₀)).lookup h = Ω_l.lookup h :=
      State.lookup_set_ne_root _ _ hne_hu
    refine finish_shrResBorrow_disjoint isShr hnotAbs hnoMixed hlook_l hlook_r hlook_eq hloan_r hupd_r 0 ?_
    intro ℓ w Ω_a Ω_b x hupd_a hupd_b _ _ _ hx_a _ hcases
    rw [State.update_set_ne_root _ _ _ hne_hu, hupd_a] at hupd_b
    injection hupd_b with hEq; subst hEq
    have hloan_a : ∃ h₀' u', Ω_a.lookup h₀' = some (.loanShr ℓ₀ u') ∧ EqUpToRegions u'.ty u.ty := by
      rcases hcases with ⟨rfl, _⟩ | ⟨hw_eq, _, _, _⟩
      · exact ⟨h₀, u, hlook, .refl _⟩
      · subst hw_eq
        exact State.exists_lookup_loanShr_ty_of_update_loanShr' hlook hlook_l hupd_a
    obtain ⟨h₀', u', hlook_a₀, hu'_ty⟩ := hloan_a
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook_a₀ hx_a
    have hfreshAnon_a : Ω_a (.unnamed u₀) = none := by
      rw [State.update_apply_ne_root hupd_a hne_hu, hfreshAnon]
    rw [State.set_set_comm Ω_a _ _ (hne_uv u₀ x)]
    exact StateRel.freshSharedBorrow
      (by rw [State.lookup_set_ne_root _ _ hne, hlook_a₀])
      (by rw [State.set_ne _ _ (hne_uv u₀ x), hfreshAnon_a])
      (hu'_ty.trans hty)
  | @reborrowSharedLoan Ω_l Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ w v_keep v_fresh splits absId regions
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew _ hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact shrResBorrow_reborrowSharedLoan isShr hnotAbs hnotShr hnoMixed hlook hpart hfreshLoan hfreshAbs
      hupd hnoLoanShr hrew hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
      hlook_l hlook_r hloan_r hupd_r
  | @absEndSharedLoan Ω_l Ω_r h₀ ℓ₀ u hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    have hdisj : h₀.Disjoint h := by
      refine ⟨fun hp => ?_, fun hp => ?_⟩
      · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
        have hin := Hole.insideAbs_append_eq h₀ vh
        rw [hinAbs, hnotAbs] at hin; cases hin
      · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
        have hout := Hole.insideAbs_append_eq h vh
        rw [hnotAbs, hinAbs] at hout; cases hout
    have hlook_eq : Ω_r.lookup h = Ω_l.lookup h := State.lookup_of_update_disjoint hdisj hupd
    refine finish_shrResBorrow_disjoint isShr hnotAbs hnoMixed hlook_l hlook_r hlook_eq hloan_r hupd_r (ℓ₀ + 1) ?_
    intro ℓ w Ω_a Ω_b x hupd_a hupd_b _ hlook_b _ hx_a _ hcases
    have hlook_a_h₀ : Ω_a.lookup h₀ = some (.loanShr ℓ₀ u) := by
      rw [State.lookup_of_update_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a, hlook]
    obtain ⟨Ω_ab, h₁, h₂⟩ := State.update_comm_of_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a hupd
    rw [hupd_b] at h₂; injection h₂ with hEq; subst hEq
    have hfl_b : Ω_b.FreshLoan ℓ₀ := by
      rcases hcases with ⟨rfl, rfl⟩ | ⟨hw_eq, hle, _, _⟩
      · exact hfreshLoan
      · subst hw_eq
        have hlook_rw : Ω_r.lookup h = some w := hlook_eq.trans hlook_l
        exact State.freshLoan_of_update_loanShr_ne hfreshLoan hlook_rw (Nat.ne_of_lt hle) hupd_b
    have hne_0ℓ : ℓ₀ ≠ ℓ := fun e => by
      subst e
      have hc := Val.not_containsLoan_of_lookup_freshLoan hfl_b hlook_b
      simp [Val.containsLoan] at hc
    have hnoBor_a : ¬ Ω_a.containsBorrowShrRes ℓ₀ := by
      rcases hcases with ⟨rfl, _⟩ | ⟨hw_eq, _, _, _⟩
      · exact hnoBor
      · subst hw_eq
        exact State.not_containsBorrowShrRes_of_update_loanShr hnoBor hlook_l hupd_a
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook_a_h₀ hx_a
    exact StateRel.absEndSharedLoan hinAbs
      (by rw [State.lookup_set_ne_root _ _ hne, hlook_a_h₀])
      (State.not_containsBorrowShrRes_set_of_false hnoBor_a (.var x) (by simp [hne_0ℓ]))
      (by rw [State.update_set_ne_root _ _ _ hne, h₁]; rfl)
      (State.FreshLoan.set_of_false hfl_b (.var x) (by simp [hne_0ℓ]))
      ((Hole.uniqueAbsIn_set _ _ _ _).mpr (huniq.of_update hupd_a))
  | @absEndDupSharedBorrow Ω_l A ℓ₀ τ₁ τ₂ pre suf hA hvals hloan_ex huniq =>
    have hlook_eq : (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ₀ τ₁] ++ suf)).lookup h = Ω_l.lookup h :=
      State.lookup_updateAbsVals_not_insideAbs_priv _ _ _ hnotAbs
    refine finish_shrResBorrow_disjoint isShr hnotAbs hnoMixed hlook_l hlook_r hlook_eq hloan_r hupd_r 0 ?_
    intro ℓ w Ω_a Ω_b x hupd_a hupd_b _ _ _ hx_a _ hcases
    rw [State.update_updateAbsVals_not_insideAbs_priv _ _ _ _ hnotAbs, hupd_a] at hupd_b
    injection hupd_b with hEq; subst hEq
    have habs_a : Ω_a.abs = Ω_l.abs := State.update_abs_eq_of_not_insideAbs hnotAbs hupd_a
    have hA_a : Ω_a.findAbs? A.absId = some A := by simp [State.findAbs?, habs_a] at hA ⊢; exact hA
    obtain ⟨h_l0, u₀, hlook_l0⟩ := hloan_ex
    have hloan_a : ∃ h_l' u₀', Ω_a.lookup h_l' = some (.loanShr ℓ₀ u₀') := by
      rcases hcases with ⟨rfl, _⟩ | ⟨hw_eq, _, _, _⟩
      · exact ⟨h_l0, u₀, hlook_l0⟩
      · subst hw_eq
        exact State.exists_lookup_loanShr_of_update_loanShr' hlook_l0 hlook_l hupd_a
    obtain ⟨h_l', u₀', hlook_a₀⟩ := hloan_a
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook_a₀ hx_a
    exact StateRel.absEndDupSharedBorrow hA_a hvals
      ⟨h_l', u₀', by rw [State.lookup_set_ne_root _ _ hne, hlook_a₀]⟩
      ((State.uniqueAbsAt_set _ _ _ _).mpr (huniq.of_update hupd_a))
  | @reborrowSharedBorrow Ω_l Ω₁ Ω₂ Ω_r h_loan ℓ₀ ℓ₁ w v_keep v_fresh splits absId regions
      hlook hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact shrResBorrow_reborrowSharedBorrow isShr hnotAbs hnotShr hlook hpart hfreshLoan hfreshAbs
      hupd hrew hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
      hlook_l hlook_r hloan_r hupd_r
  | @absClearValue Ω_l A u pre suf hA hplain hvals huniq =>
    have hlook_eq : (Ω_l.updateAbsVals A.absId (pre ++ suf)).lookup h = Ω_l.lookup h :=
      State.lookup_updateAbsVals_not_insideAbs_priv _ _ _ hnotAbs
    refine finish_shrResBorrow_disjoint isShr hnotAbs hnoMixed hlook_l hlook_r hlook_eq hloan_r hupd_r 0 ?_
    intro ℓ w Ω_a Ω_b x hupd_a hupd_b _ _ _ _ _ _
    rw [State.update_updateAbsVals_not_insideAbs_priv _ _ _ _ hnotAbs, hupd_a] at hupd_b
    injection hupd_b with hEq; subst hEq
    have habs_a : Ω_a.abs = Ω_l.abs := State.update_abs_eq_of_not_insideAbs hnotAbs hupd_a
    have hA_a : Ω_a.findAbs? A.absId = some A := by simp [State.findAbs?, habs_a] at hA ⊢; exact hA
    exact StateRel.absClearValue hA_a hplain hvals ((State.uniqueAbsAt_set _ _ _ _).mpr (huniq.of_update hupd_a))
  | @absDeconstructPair Ω_l A v₀ v₁ pre suf hA hvals hplain₀ hplain₁ huniq =>
    have hlook_eq : (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)).lookup h = Ω_l.lookup h :=
      State.lookup_updateAbsVals_not_insideAbs_priv _ _ _ hnotAbs
    refine finish_shrResBorrow_disjoint isShr hnotAbs hnoMixed hlook_l hlook_r hlook_eq hloan_r hupd_r 0 ?_
    intro ℓ w Ω_a Ω_b x hupd_a hupd_b _ _ _ _ _ _
    rw [State.update_updateAbsVals_not_insideAbs_priv _ _ _ _ hnotAbs, hupd_a] at hupd_b
    injection hupd_b with hEq; subst hEq
    have habs_a : Ω_a.abs = Ω_l.abs := State.update_abs_eq_of_not_insideAbs hnotAbs hupd_a
    have hA_a : Ω_a.findAbs? A.absId = some A := by simp [State.findAbs?, habs_a] at hA ⊢; exact hA
    exact StateRel.absDeconstructPair hA_a hvals hplain₀ hplain₁
      ((State.uniqueAbsAt_set _ _ _ _).mpr (huniq.of_update hupd_a))
  | @absDeconstructSum Ω_l A u v₀ τ pre suf hA hw hvals hplain huniq =>
    have hlook_eq : (Ω_l.updateAbsVals A.absId (pre ++ [v₀] ++ suf)).lookup h = Ω_l.lookup h :=
      State.lookup_updateAbsVals_not_insideAbs_priv _ _ _ hnotAbs
    refine finish_shrResBorrow_disjoint isShr hnotAbs hnoMixed hlook_l hlook_r hlook_eq hloan_r hupd_r 0 ?_
    intro ℓ w Ω_a Ω_b x hupd_a hupd_b _ _ _ _ _ _
    rw [State.update_updateAbsVals_not_insideAbs_priv _ _ _ _ hnotAbs, hupd_a] at hupd_b
    injection hupd_b with hEq; subst hEq
    have habs_a : Ω_a.abs = Ω_l.abs := State.update_abs_eq_of_not_insideAbs hnotAbs hupd_a
    have hA_a : Ω_a.findAbs? A.absId = some A := by simp [State.findAbs?, habs_a] at hA ⊢; exact hA
    exact StateRel.absDeconstructSum hA_a hw hvals hplain
      ((State.uniqueAbsAt_set _ _ _ _).mpr (huniq.of_update hupd_a))
  | @anonValue Ω_l u₀ u hfreshAnon hclear =>
    have hne_hu : h.root ≠ .id (.unnamed u₀) := by rw [hroot]; intro e; cases e
    have hlook_eq : (Ω_l.set (.unnamed u₀) u).lookup h = Ω_l.lookup h :=
      State.lookup_set_ne_root _ _ hne_hu
    refine finish_shrResBorrow_disjoint isShr hnotAbs hnoMixed hlook_l hlook_r hlook_eq hloan_r hupd_r 0 ?_
    intro ℓ w Ω_a Ω_b x hupd_a hupd_b _ _ _ _ _ _
    rw [State.update_set_ne_root _ _ _ hne_hu, hupd_a] at hupd_b
    injection hupd_b with hEq; subst hEq
    have hfreshAnon_a : Ω_a (.unnamed u₀) = none := by
      rw [State.update_apply_ne_root hupd_a hne_hu, hfreshAnon]
    rw [State.set_set_comm Ω_a u _ (hne_uv u₀ x)]
    exact StateRel.anonValue (by rw [State.set_ne _ _ (hne_uv u₀ x), hfreshAnon_a]) hclear
  | @absPerm Ω_l A vals' hA hperm huniq =>
    have hlook_eq : (Ω_l.updateAbsVals A.absId vals').lookup h = Ω_l.lookup h :=
      State.lookup_updateAbsVals_not_insideAbs_priv _ _ _ hnotAbs
    refine finish_shrResBorrow_disjoint isShr hnotAbs hnoMixed hlook_l hlook_r hlook_eq hloan_r hupd_r 0 ?_
    intro ℓ w Ω_a Ω_b x hupd_a hupd_b _ _ _ _ _ _
    rw [State.update_updateAbsVals_not_insideAbs_priv _ _ _ _ hnotAbs, hupd_a] at hupd_b
    injection hupd_b with hEq; subst hEq
    have habs_a : Ω_a.abs = Ω_l.abs := State.update_abs_eq_of_not_insideAbs hnotAbs hupd_a
    have hA_a : Ω_a.findAbs? A.absId = some A := by simp [State.findAbs?, habs_a] at hA ⊢; exact hA
    exact StateRel.absPerm hA_a hperm ((State.uniqueAbsAt_set _ _ _ _).mpr (huniq.of_update hupd_a))
  | @substLoan Ω_l ℓ_new ℓ_old hfresh hvalid =>
    exact shrResBorrow_substLoan isShr
      (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs)
      (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs)
      hnoMixed hfresh hvalid hlook_l hlook_r hloan_r hupd_r
  | @botCongr Ω_l Ω_r h₀ τ₁ τ₂ hlook hupd hty huniq =>
    have hdisj : h₀.Disjoint h :=
      Hole.disjoint_of_canTakeImmBor_bad_atomic (State.lookup_of_update hupd)
        Val.isAtomic_bot rfl hlook_r himm_r
    have hlook_eq : Ω_r.lookup h = Ω_l.lookup h := State.lookup_of_update_disjoint hdisj hupd
    refine finish_shrResBorrow_disjoint isShr hnotAbs hnoMixed hlook_l hlook_r hlook_eq hloan_r hupd_r 0 ?_
    intro ℓ w Ω_a Ω_b x hupd_a hupd_b _ _ _ hx_a _ _
    have hlook_a_h₀ : Ω_a.lookup h₀ = some (.bot τ₁) := by
      rw [State.lookup_of_update_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a, hlook]
    obtain ⟨Ω_ab, h₁, h₂⟩ := State.update_comm_of_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a hupd
    rw [hupd_b] at h₂; injection h₂ with hEq; subst hEq
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook_a_h₀ hx_a
    exact StateRel.botCongr
      (by rw [State.lookup_set_ne_root _ _ hne, hlook_a_h₀])
      (by rw [State.update_set_ne_root _ _ _ hne, h₁]; rfl)
      hty ((Hole.uniqueAbsIn_set _ _ _ _).mpr (huniq.of_update hupd_a))
  | @borrowCongr Ω_l Ω_r h₀ ℓ₀ τ₁ τ₂ v₁ v₂ hv hlook hupd hty huniq =>
    exact shrResBorrow_borrowCongr isShr hnotAbs hnoMixed hv hlook hupd hty huniq
      hlook_l hlook_r hloan_r hupd_r

/-- Preserves `StateRel` across shared/reserved borrow evaluation (`mkBor isShr`) at a `.mut`-resolved
    place under the preserved state invariant `Ω_l.NoMixedLoans`. -/
theorem shrResBorrow_preserves_holds
    (isShr : Bool)
    {Ω_l Ω_r Ω'_r : State} {p : Place} {h : Hole}
    {v_l v_r v'_r : Val} {ℓ_r : Loan}
    (hnoMixed : Ω_l.NoMixedLoans)
    (hrel : StateRel Ω_l Ω_r)
    (hres_l : ResolvePlace Ω_l .mut p h)
    (hlook_l : Ω_l.lookup h = some v_l)
    (himm_l : v_l.canTakeImmBor = Bool.true)
    (hres_r : ResolvePlace Ω_r .mut p h)
    (hlook_r : Ω_r.lookup h = some v_r)
    (himm_r : v_r.canTakeImmBor = Bool.true)
    (hloan_r : SharedLoanStep Ω_r v_r v'_r ℓ_r)
    (hupd_r : Ω_r.update h v'_r = some Ω'_r) :
    ∃ v'_l ℓ_l Ω'_l,
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update h v'_l = some Ω'_l ∧
      ValStateRel (mkBor isShr ℓ_l v_l.ty) Ω'_l (mkBor isShr ℓ_r v_r.ty) Ω'_r := by
  have _ := himm_l
  have _ := hres_r
  obtain ⟨hroot, hnotAbs, hnotShr, _, _⟩ := ResolvePlace.root_and_flags_of_ne_imm hres_l (by decide)
  obtain ⟨v_l', hlook_l', href⟩ := hrel.lookup_refinesAtHole hroot hnotShr hlook_r
  rw [hlook_l] at hlook_l'; injection hlook_l' with hveq; subst hveq
  obtain ⟨v'_l, ℓ_l, Ω'_l, hloan_l, hupd_l, hval⟩ :=
    shrResBorrow_aux isShr (τ_bor := v_l.ty) hrel hroot hnotAbs hnotShr hnoMixed hlook_l hlook_r himm_r hloan_r hupd_r
  exact ⟨v'_l, ℓ_l, Ω'_l, hloan_l, hupd_l, ValStateRel.mkBor_congr isShr hval href.eqUpToRegions⟩

theorem reservedBorrow_preserves_holds
    {Ω_l Ω_r Ω'_r : State} {p : Place} {h : Hole}
    {v_l v_r v'_r : Val} {ℓ_r : Loan}
    (hΩ_l : Ω_l.WF)
    (hrel : StateRel Ω_l Ω_r)
    (hres_l : ResolvePlace Ω_l .mut p h)
    (hres_r : ResolvePlace Ω_r .mut p h)
    (hlook_l : Ω_l.lookup h = some v_l)
    (hlook_r : Ω_r.lookup h = some v_r)
    (himm_l : v_l.canTakeImmBor = Bool.true)
    (himm_r : v_r.canTakeImmBor = Bool.true)
    (hloan_r : SharedLoanStep Ω_r v_r v'_r ℓ_r)
    (hupd_r : Ω_r.update h v'_r = some Ω'_r) :
    ∃ v'_l ℓ_l Ω'_l,
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update h v'_l = some Ω'_l ∧
      ValStateRel (.borrowRes ℓ_l v_l.ty) Ω'_l (.borrowRes ℓ_r v_r.ty) Ω'_r := by
  exact shrResBorrow_preserves_holds false hΩ_l.noMixedLoans hrel hres_l hlook_l himm_l hres_r hlook_r himm_r hloan_r hupd_r

end LeanDev.LLBCSharp
