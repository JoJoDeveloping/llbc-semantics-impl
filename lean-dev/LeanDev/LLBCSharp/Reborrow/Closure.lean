import LeanDev.LLBCSharp.Reborrow.Split

namespace LeanDev.LLBCSharp

/-! ## §4.3 Closure of `SharedReborrowVal` Under Fresh-Loan Wrapping and Moved-Loan Splitting

This module provides the closure and bookkeeping lemmas for `SharedReborrowVal` required by
Milestone M4 (§4.3 of `AI/reborrow_shared_sorries_plan.md`):
1. **Fresh-wrapping closure**: `SharedReborrowVal.wrap_fresh` and `SharedReborrowVal.wrap_keep`
   (together with direct lookup-driven existence theorems `SharedReborrowVal.exists_wrap_fresh_of_lookup`
   and `SharedReborrowVal.exists_wrap_keep_of_lookup`).
2. **Moved-loan splitting closure (Fix C)**: `SharedReborrowVal.split_kept` and
   `SharedReborrowVal.split_fresh` (together with combined lookup-to-wrap/split theorems
   `SharedReborrowVal.wrap_or_split_kept_of_lookup_fresh` and
   `SharedReborrowVal.wrap_or_split_fresh_of_lookup_keep`).
3. **Bookkeeping & invariant transfer lemmas**:
   - `Val.allLoansShr_update_loanShr_perm`, `Val.nodup_allLoansShr_of_wrap`, `State.huniqInner_of_wrap`
   - `SharedReborrowVal.fst_mem_allLoansShr`, `SharedReborrowVal.not_mem_splits_fst_of_kept`,
     `SharedReborrowVal.not_mem_splits_fst_of_fresh`
   - `RewriteBorrowShr.comm_of_ne`, `RewriteBorrowShrList.insert_of_step_after`,
     `RewriteBorrowShrList.insert_of_step_before`, and permutation transfers for `splits'`.
-/

namespace Val

/-! ### `Val.lookup` and `Val.update` Prepend Lemmas -/

theorem lookup_prepend_eq (v : Val) (δ₀ : ValStep) (vh : ValHole) :
    v.lookup (Hole.ValHole.prepend δ₀ vh) =
      match δ₀, v with
      | .fst, .pair v₀ _ => v₀.lookup vh
      | .snd, .pair _ v₁ => v₁.lookup vh
      | .left, .left v₀ _ => v₀.lookup vh
      | .right, .right v₀ _ => v₀.lookup vh
      | .borrowMut, .borrowMut _ v₀ => v₀.lookup vh
      | .loanShr, .loanShr _ v₀ => v₀.lookup vh
      | _, _ => none := by
  rw [Val.lookup_prepend]
  cases δ₀ <;> cases v <;> rfl

theorem update_prepend_eq (v : Val) (δ₀ : ValStep) (vh : ValHole) (w : Val) :
    v.update (Hole.ValHole.prepend δ₀ vh) w =
      match δ₀, v with
      | .fst, .pair v₀ v₁ => (v₀.update vh w).map (fun v₀' => .pair v₀' v₁)
      | .snd, .pair v₀ v₁ => (v₁.update vh w).map (fun v₁' => .pair v₀ v₁')
      | .left, .left v₀ τ => (v₀.update vh w).map (fun v₀' => .left v₀' τ)
      | .right, .right v₀ τ => (v₀.update vh w).map (fun v₀' => .right v₀' τ)
      | .borrowMut, .borrowMut ℓ v₀ => (v₀.update vh w).map (fun v₀' => .borrowMut ℓ v₀')
      | .loanShr, .loanShr ℓ v₀ => (v₀.update vh w).map (fun v₀' => .loanShr ℓ v₀')
      | _, _ => none := by
  induction vh generalizing w with
  | here =>
    cases δ₀ <;> cases v <;> rfl
  | step vh δ ih =>
    cases δ <;> simp only [Hole.ValHole.prepend, Val.update, Val.lookup_prepend_eq]
    all_goals
      cases δ₀ <;> cases v <;> simp only [Option.map]
      all_goals
        cases hlook : Val.lookup _ vh with
        | none => simp
        | some u =>
          cases u <;> simp [ih, Option.map]

theorem update_prepend_fst {a b a' w : Val} {vh : ValHole}
    (hupd : a.update vh w = some a') :
    (Val.pair a b).update (Hole.ValHole.prepend .fst vh) w = some (.pair a' b) := by
  rw [update_prepend_eq]; simp [hupd]

theorem update_prepend_snd {a b b' w : Val} {vh : ValHole}
    (hupd : b.update vh w = some b') :
    (Val.pair a b).update (Hole.ValHole.prepend .snd vh) w = some (.pair a b') := by
  rw [update_prepend_eq]; simp [hupd]

theorem update_prepend_left {v v' w : Val} {τ : Ty} {vh : ValHole}
    (hupd : v.update vh w = some v') :
    (Val.left v τ).update (Hole.ValHole.prepend .left vh) w = some (.left v' τ) := by
  rw [update_prepend_eq]; simp [hupd]

theorem update_prepend_right {v v' w : Val} {τ : Ty} {vh : ValHole}
    (hupd : v.update vh w = some v') :
    (Val.right v τ).update (Hole.ValHole.prepend .right vh) w = some (.right v' τ) := by
  rw [update_prepend_eq]; simp [hupd]

theorem update_prepend_borrowMut {v v' w : Val} {ℓ : Loan} {vh : ValHole}
    (hupd : v.update vh w = some v') :
    (Val.borrowMut ℓ v).update (Hole.ValHole.prepend .borrowMut vh) w = some (.borrowMut ℓ v') := by
  rw [update_prepend_eq]; simp [hupd]

theorem update_prepend_loanShr {v v' w : Val} {ℓ : Loan} {vh : ValHole}
    (hupd : v.update vh w = some v') :
    (Val.loanShr ℓ v).update (Hole.ValHole.prepend .loanShr vh) w = some (.loanShr ℓ v') := by
  rw [update_prepend_eq]; simp [hupd]

/-! ### `containsSym` Preservation Under `.loanShr` Wrapping -/

theorem containsSym_update_loanShr {v v' u : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u)
    (hupd : v.update vh (.loanShr ℓ u) = some v') (σ : SymId) :
    v'.containsSym σ = v.containsSym σ := by
  induction v generalizing vh v' with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook
      simp only [Val.update, Option.some.injEq] at hupd; subst hupd
      rfl
    · cases δ₀ <;> simp [Val.lookup_prepend_eq] at hlook
  | left v₀ τ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook
      simp only [Val.update, Option.some.injEq] at hupd; subst hupd
      rfl
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook
      rw [update_prepend_eq] at hupd
      simp only [Option.map_eq_some_iff] at hupd
      obtain ⟨v₀', hupd₀, rfl⟩ := hupd
      simpa [Val.containsSym] using ih hlook hupd₀
  | right v₀ τ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook
      simp only [Val.update, Option.some.injEq] at hupd; subst hupd
      rfl
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook
      rw [update_prepend_eq] at hupd
      simp only [Option.map_eq_some_iff] at hupd
      obtain ⟨v₀', hupd₀, rfl⟩ := hupd
      simpa [Val.containsSym] using ih hlook hupd₀
  | borrowMut ℓ₀ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook
      simp only [Val.update, Option.some.injEq] at hupd; subst hupd
      rfl
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook
      rw [update_prepend_eq] at hupd
      simp only [Option.map_eq_some_iff] at hupd
      obtain ⟨v₀', hupd₀, rfl⟩ := hupd
      simpa [Val.containsSym] using ih hlook hupd₀
  | loanShr ℓ₀ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook
      simp only [Val.update, Option.some.injEq] at hupd; subst hupd
      rfl
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook
      rw [update_prepend_eq] at hupd
      simp only [Option.map_eq_some_iff] at hupd
      obtain ⟨v₀', hupd₀, rfl⟩ := hupd
      simpa [Val.containsSym] using ih hlook hupd₀
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook
      simp only [Val.update, Option.some.injEq] at hupd; subst hupd
      rfl
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook
      · rw [update_prepend_eq] at hupd
        simp only [Option.map_eq_some_iff] at hupd
        obtain ⟨a', hupda, rfl⟩ := hupd
        simp only [Val.containsSym, iha hlook hupda]
      · rw [update_prepend_eq] at hupd
        simp only [Option.map_eq_some_iff] at hupd
        obtain ⟨b', hupdb, rfl⟩ := hupd
        simp only [Val.containsSym, ihb hlook hupdb]

/-! ### `allLoansShr` Permutation Under `.loanShr` Wrapping -/

/-- Wrapping a subvalue `u` at `vh` in `.loanShr ℓ u` inserts `ℓ` into `v.allLoansShr` up to permutation. -/
theorem allLoansShr_update_loanShr_perm {v v' u : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u)
    (hupd : v.update vh (.loanShr ℓ u) = some v') :
    v'.allLoansShr.Perm (ℓ :: v.allLoansShr) := by
  induction v generalizing vh v' with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook
      simp only [Val.update, Option.some.injEq] at hupd; subst hupd
      exact List.Perm.refl _
    · cases δ₀ <;> simp [Val.lookup_prepend_eq] at hlook
  | left v₀ τ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook
      simp only [Val.update, Option.some.injEq] at hupd; subst hupd
      exact List.Perm.refl _
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook
      rw [update_prepend_eq] at hupd
      simp only [Option.map_eq_some_iff] at hupd
      obtain ⟨v₀', hupd₀, rfl⟩ := hupd
      simpa [Val.allLoansShr] using ih hlook hupd₀
  | right v₀ τ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook
      simp only [Val.update, Option.some.injEq] at hupd; subst hupd
      exact List.Perm.refl _
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook
      rw [update_prepend_eq] at hupd
      simp only [Option.map_eq_some_iff] at hupd
      obtain ⟨v₀', hupd₀, rfl⟩ := hupd
      simpa [Val.allLoansShr] using ih hlook hupd₀
  | borrowMut ℓ₀ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook
      simp only [Val.update, Option.some.injEq] at hupd; subst hupd
      exact List.Perm.refl _
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook
      rw [update_prepend_eq] at hupd
      simp only [Option.map_eq_some_iff] at hupd
      obtain ⟨v₀', hupd₀, rfl⟩ := hupd
      simpa [Val.allLoansShr] using ih hlook hupd₀
  | loanShr ℓ₀ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook
      simp only [Val.update, Option.some.injEq] at hupd; subst hupd
      exact List.Perm.refl _
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook
      rw [update_prepend_eq] at hupd
      simp only [Option.map_eq_some_iff] at hupd
      obtain ⟨v₀', hupd₀, rfl⟩ := hupd
      simp only [Val.allLoansShr]
      exact (List.Perm.cons ℓ₀ (ih hlook hupd₀)).trans (List.Perm.swap ℓ ℓ₀ v₀.allLoansShr)
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook
      simp only [Val.update, Option.some.injEq] at hupd; subst hupd
      exact List.Perm.refl _
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook
      · rw [update_prepend_eq] at hupd
        simp only [Option.map_eq_some_iff] at hupd
        obtain ⟨a', hupda, rfl⟩ := hupd
        simp only [Val.allLoansShr]
        exact (iha hlook hupda).append_right b.allLoansShr
      · rw [update_prepend_eq] at hupd
        simp only [Option.map_eq_some_iff] at hupd
        obtain ⟨b', hupdb, rfl⟩ := hupd
        simp only [Val.allLoansShr]
        have hperm₁ : (a.allLoansShr ++ b'.allLoansShr).Perm (a.allLoansShr ++ (ℓ :: b.allLoansShr)) :=
          List.Perm.append_left a.allLoansShr (ihb hlook hupdb)
        exact hperm₁.trans List.perm_middle

theorem containsLoan_true_of_mem_allLoansShr {v : Val} {ℓ : Loan}
    (hmem : ℓ ∈ v.allLoansShr) :
    v.containsLoan ℓ = Bool.true :=
  Val.containsLoan_of_containsLoanShr (Val.mem_allLoansShr_iff.mp hmem)

theorem nodup_allLoansShr_of_wrap {v v' u : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u)
    (hupd : v.update vh (.loanShr ℓ u) = some v')
    (hnodup : v.allLoansShr.Nodup)
    (hnotMem : ℓ ∉ v.allLoansShr) :
    v'.allLoansShr.Nodup :=
  (allLoansShr_update_loanShr_perm hlook hupd).nodup_iff.mpr (List.nodup_cons.mpr ⟨hnotMem, hnodup⟩)

end Val

/-! ## Focus Relations and Closure Theorems for `SharedReborrowVal` -/

/-- Synchronized path `(vh_l, vh_f)` inside `SharedReborrowVal Ω v v_k v_f splits`
    leading to a sub-judgment `SharedReborrowVal Ω u_l u_k u_f splits_u` where
    `v.lookup vh_l = some u_l` and `v_f.lookup vh_f = some u_f`. -/
inductive SharedReborrowFocusFresh (Ω : State) :
    ValHole → ValHole → Val → Val → Val → List (Loan × Loan) →
    Val → Val → Val → List (Loan × Loan) → Prop where
  | here {u_l u_k u_f : Val} {splits : List (Loan × Loan)}
      (hpart : SharedReborrowVal Ω u_l u_k u_f splits) :
      SharedReborrowFocusFresh Ω .here .here u_l u_k u_f splits u_l u_k u_f splits
  | left {vh_l vh_f : ValHole} {v v_k v_f u_l u_k u_f : Val}
      {splits splits_u : List (Loan × Loan)} (τ : Ty)
      (hfocus : SharedReborrowFocusFresh Ω vh_l vh_f v v_k v_f splits u_l u_k u_f splits_u) :
      SharedReborrowFocusFresh Ω
        (Hole.ValHole.prepend .left vh_l) (Hole.ValHole.prepend .left vh_f)
        (.left v τ) (.left v_k τ) (.left v_f τ) splits u_l u_k u_f splits_u
  | right {vh_l vh_f : ValHole} {v v_k v_f u_l u_k u_f : Val}
      {splits splits_u : List (Loan × Loan)} (τ : Ty)
      (hfocus : SharedReborrowFocusFresh Ω vh_l vh_f v v_k v_f splits u_l u_k u_f splits_u) :
      SharedReborrowFocusFresh Ω
        (Hole.ValHole.prepend .right vh_l) (Hole.ValHole.prepend .right vh_f)
        (.right v τ) (.right v_k τ) (.right v_f τ) splits u_l u_k u_f splits_u
  | fst {vh_l vh_f : ValHole} {a a_k a_f b b_k b_f u_l u_k u_f : Val}
      {splits_a splits_b splits_u : List (Loan × Loan)}
      (hfocus : SharedReborrowFocusFresh Ω vh_l vh_f a a_k a_f splits_a u_l u_k u_f splits_u)
      (hb : SharedReborrowVal Ω b b_k b_f splits_b)
      (hdisj : ∀ σ : SymId, a_f.containsSym σ = Bool.false ∨ b_f.containsSym σ = Bool.false) :
      SharedReborrowFocusFresh Ω
        (Hole.ValHole.prepend .fst vh_l) (Hole.ValHole.prepend .fst vh_f)
        (.pair a b) (.pair a_k b_k) (.pair a_f b_f) (splits_a ++ splits_b) u_l u_k u_f splits_u
  | snd {vh_l vh_f : ValHole} {a a_k a_f b b_k b_f u_l u_k u_f : Val}
      {splits_a splits_b splits_u : List (Loan × Loan)}
      (ha : SharedReborrowVal Ω a a_k a_f splits_a)
      (hfocus : SharedReborrowFocusFresh Ω vh_l vh_f b b_k b_f splits_b u_l u_k u_f splits_u)
      (hdisj : ∀ σ : SymId, a_f.containsSym σ = Bool.false ∨ b_f.containsSym σ = Bool.false) :
      SharedReborrowFocusFresh Ω
        (Hole.ValHole.prepend .snd vh_l) (Hole.ValHole.prepend .snd vh_f)
        (.pair a b) (.pair a_k b_k) (.pair a_f b_f) (splits_a ++ splits_b) u_l u_k u_f splits_u
  | loanShr_keep {vh_l vh_f : ValHole} {ℓ : Loan} {v v_k v_f u_l u_k u_f : Val}
      {splits splits_u : List (Loan × Loan)}
      (hfocus : SharedReborrowFocusFresh Ω vh_l vh_f v v_k v_f splits u_l u_k u_f splits_u) :
      SharedReborrowFocusFresh Ω
        (Hole.ValHole.prepend .loanShr vh_l) vh_f
        (.loanShr ℓ v) (.loanShr ℓ v_k) v_f splits u_l u_k u_f splits_u
  | loanShr_fresh {vh_l vh_f : ValHole} {ℓ : Loan} {v v_k v_f u_l u_k u_f : Val}
      {splits splits_u : List (Loan × Loan)}
      (hfocus : SharedReborrowFocusFresh Ω vh_l vh_f v v_k v_f splits u_l u_k u_f splits_u) :
      SharedReborrowFocusFresh Ω
        (Hole.ValHole.prepend .loanShr vh_l) (Hole.ValHole.prepend .loanShr vh_f)
        (.loanShr ℓ v) v_k (.loanShr ℓ v_f) splits u_l u_k u_f splits_u
  | loanShr_split_keep {vh_l vh_f : ValHole} {ℓ_a ℓ_r : Loan} {v v_k v_f u_l u_k u_f : Val}
      {splits splits_u : List (Loan × Loan)}
      (hfocus : SharedReborrowFocusFresh Ω vh_l vh_f v v_k v_f splits u_l u_k u_f splits_u) :
      SharedReborrowFocusFresh Ω
        (Hole.ValHole.prepend .loanShr vh_l) (Hole.ValHole.prepend .loanShr vh_f)
        (.loanShr ℓ_a v) (.loanShr ℓ_a v_k) (.loanShr ℓ_r v_f) ((ℓ_a, ℓ_r) :: splits)
        u_l u_k u_f splits_u
  | loanShr_split_fresh {vh_l vh_f : ValHole} {ℓ_a ℓ_r : Loan} {v v_k v_f u_l u_k u_f : Val}
      {splits splits_u : List (Loan × Loan)}
      (hfocus : SharedReborrowFocusFresh Ω vh_l vh_f v v_k v_f splits u_l u_k u_f splits_u) :
      SharedReborrowFocusFresh Ω
        (Hole.ValHole.prepend .loanShr vh_l) (Hole.ValHole.prepend .loanShr vh_f)
        (.loanShr ℓ_a v) (.loanShr ℓ_r v_k) (.loanShr ℓ_a v_f) ((ℓ_a, ℓ_r) :: splits)
        u_l u_k u_f splits_u

/-- Synchronized path `(vh_l, vh_k)` inside `SharedReborrowVal Ω v v_k v_f splits`
    leading to a sub-judgment `SharedReborrowVal Ω u_l u_k u_f splits_u` where
    `v.lookup vh_l = some u_l` and `v_k.lookup vh_k = some u_k`. -/
inductive SharedReborrowFocusKeep (Ω : State) :
    ValHole → ValHole → Val → Val → Val → List (Loan × Loan) →
    Val → Val → Val → List (Loan × Loan) → Prop where
  | here {u_l u_k u_f : Val} {splits : List (Loan × Loan)}
      (hpart : SharedReborrowVal Ω u_l u_k u_f splits) :
      SharedReborrowFocusKeep Ω .here .here u_l u_k u_f splits u_l u_k u_f splits
  | left {vh_l vh_k : ValHole} {v v_k v_f u_l u_k u_f : Val}
      {splits splits_u : List (Loan × Loan)} (τ : Ty)
      (hfocus : SharedReborrowFocusKeep Ω vh_l vh_k v v_k v_f splits u_l u_k u_f splits_u) :
      SharedReborrowFocusKeep Ω
        (Hole.ValHole.prepend .left vh_l) (Hole.ValHole.prepend .left vh_k)
        (.left v τ) (.left v_k τ) (.left v_f τ) splits u_l u_k u_f splits_u
  | right {vh_l vh_k : ValHole} {v v_k v_f u_l u_k u_f : Val}
      {splits splits_u : List (Loan × Loan)} (τ : Ty)
      (hfocus : SharedReborrowFocusKeep Ω vh_l vh_k v v_k v_f splits u_l u_k u_f splits_u) :
      SharedReborrowFocusKeep Ω
        (Hole.ValHole.prepend .right vh_l) (Hole.ValHole.prepend .right vh_k)
        (.right v τ) (.right v_k τ) (.right v_f τ) splits u_l u_k u_f splits_u
  | fst {vh_l vh_k : ValHole} {a a_k a_f b b_k b_f u_l u_k u_f : Val}
      {splits_a splits_b splits_u : List (Loan × Loan)}
      (hfocus : SharedReborrowFocusKeep Ω vh_l vh_k a a_k a_f splits_a u_l u_k u_f splits_u)
      (hb : SharedReborrowVal Ω b b_k b_f splits_b)
      (hdisj : ∀ σ : SymId, a_f.containsSym σ = Bool.false ∨ b_f.containsSym σ = Bool.false) :
      SharedReborrowFocusKeep Ω
        (Hole.ValHole.prepend .fst vh_l) (Hole.ValHole.prepend .fst vh_k)
        (.pair a b) (.pair a_k b_k) (.pair a_f b_f) (splits_a ++ splits_b) u_l u_k u_f splits_u
  | snd {vh_l vh_k : ValHole} {a a_k a_f b b_k b_f u_l u_k u_f : Val}
      {splits_a splits_b splits_u : List (Loan × Loan)}
      (ha : SharedReborrowVal Ω a a_k a_f splits_a)
      (hfocus : SharedReborrowFocusKeep Ω vh_l vh_k b b_k b_f splits_b u_l u_k u_f splits_u)
      (hdisj : ∀ σ : SymId, a_f.containsSym σ = Bool.false ∨ b_f.containsSym σ = Bool.false) :
      SharedReborrowFocusKeep Ω
        (Hole.ValHole.prepend .snd vh_l) (Hole.ValHole.prepend .snd vh_k)
        (.pair a b) (.pair a_k b_k) (.pair a_f b_f) (splits_a ++ splits_b) u_l u_k u_f splits_u
  | loanShr_keep {vh_l vh_k : ValHole} {ℓ : Loan} {v v_k v_f u_l u_k u_f : Val}
      {splits splits_u : List (Loan × Loan)}
      (hfocus : SharedReborrowFocusKeep Ω vh_l vh_k v v_k v_f splits u_l u_k u_f splits_u) :
      SharedReborrowFocusKeep Ω
        (Hole.ValHole.prepend .loanShr vh_l) (Hole.ValHole.prepend .loanShr vh_k)
        (.loanShr ℓ v) (.loanShr ℓ v_k) v_f splits u_l u_k u_f splits_u
  | loanShr_fresh {vh_l vh_k : ValHole} {ℓ : Loan} {v v_k v_f u_l u_k u_f : Val}
      {splits splits_u : List (Loan × Loan)}
      (hfocus : SharedReborrowFocusKeep Ω vh_l vh_k v v_k v_f splits u_l u_k u_f splits_u) :
      SharedReborrowFocusKeep Ω
        (Hole.ValHole.prepend .loanShr vh_l) vh_k
        (.loanShr ℓ v) v_k (.loanShr ℓ v_f) splits u_l u_k u_f splits_u
  | loanShr_split_keep {vh_l vh_k : ValHole} {ℓ_a ℓ_r : Loan} {v v_k v_f u_l u_k u_f : Val}
      {splits splits_u : List (Loan × Loan)}
      (hfocus : SharedReborrowFocusKeep Ω vh_l vh_k v v_k v_f splits u_l u_k u_f splits_u) :
      SharedReborrowFocusKeep Ω
        (Hole.ValHole.prepend .loanShr vh_l) (Hole.ValHole.prepend .loanShr vh_k)
        (.loanShr ℓ_a v) (.loanShr ℓ_a v_k) (.loanShr ℓ_r v_f) ((ℓ_a, ℓ_r) :: splits)
        u_l u_k u_f splits_u
  | loanShr_split_fresh {vh_l vh_k : ValHole} {ℓ_a ℓ_r : Loan} {v v_k v_f u_l u_k u_f : Val}
      {splits splits_u : List (Loan × Loan)}
      (hfocus : SharedReborrowFocusKeep Ω vh_l vh_k v v_k v_f splits u_l u_k u_f splits_u) :
      SharedReborrowFocusKeep Ω
        (Hole.ValHole.prepend .loanShr vh_l) (Hole.ValHole.prepend .loanShr vh_k)
        (.loanShr ℓ_a v) (.loanShr ℓ_r v_k) (.loanShr ℓ_a v_f) ((ℓ_a, ℓ_r) :: splits)
        u_l u_k u_f splits_u

theorem SharedReborrowFocusFresh.lookup_left {Ω : State}
    {vh_l vh_f : ValHole} {v v_k v_f u_l u_k u_f : Val} {splits splits_u : List (Loan × Loan)}
    (hfocus : SharedReborrowFocusFresh Ω vh_l vh_f v v_k v_f splits u_l u_k u_f splits_u) :
    v.lookup vh_l = some u_l := by
  induction hfocus with
  | here _ => rfl
  | left _ _ ih | right _ _ ih | fst _ _ _ ih | snd _ _ _ ih
  | loanShr_keep _ ih | loanShr_fresh _ ih | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    simpa [Val.lookup_prepend_eq] using ih

theorem SharedReborrowFocusFresh.lookup_fresh {Ω : State}
    {vh_l vh_f : ValHole} {v v_k v_f u_l u_k u_f : Val} {splits splits_u : List (Loan × Loan)}
    (hfocus : SharedReborrowFocusFresh Ω vh_l vh_f v v_k v_f splits u_l u_k u_f splits_u) :
    v_f.lookup vh_f = some u_f := by
  induction hfocus with
  | here _ => rfl
  | loanShr_keep _ ih => exact ih
  | left _ _ ih | right _ _ ih | fst _ _ _ ih | snd _ _ _ ih
  | loanShr_fresh _ ih | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    simpa [Val.lookup_prepend_eq] using ih

theorem SharedReborrowFocusFresh.to_sharedReborrowVal {Ω : State}
    {vh_l vh_f : ValHole} {v v_k v_f u_l u_k u_f : Val} {splits splits_u : List (Loan × Loan)}
    (hfocus : SharedReborrowFocusFresh Ω vh_l vh_f v v_k v_f splits u_l u_k u_f splits_u) :
    SharedReborrowVal Ω v v_k v_f splits := by
  induction hfocus with
  | here hpart => exact hpart
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | fst _ hb hdisj ih => exact .pair ih hb hdisj
  | snd ha _ hdisj ih => exact .pair ha ih hdisj
  | loanShr_keep _ ih => exact .loanShr_keep ih
  | loanShr_fresh _ ih => exact .loanShr_fresh ih
  | loanShr_split_keep _ ih => exact .loanShr_split_keep ih
  | loanShr_split_fresh _ ih => exact .loanShr_split_fresh ih

theorem SharedReborrowFocusFresh.sub {Ω : State}
    {vh_l vh_f : ValHole} {v v_k v_f u_l u_k u_f : Val} {splits splits_u : List (Loan × Loan)}
    (hfocus : SharedReborrowFocusFresh Ω vh_l vh_f v v_k v_f splits u_l u_k u_f splits_u) :
    SharedReborrowVal Ω u_l u_k u_f splits_u := by
  induction hfocus with
  | here hpart => exact hpart
  | left _ _ ih | right _ _ ih | fst _ _ _ ih | snd _ _ _ ih
  | loanShr_keep _ ih | loanShr_fresh _ ih | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    exact ih

theorem SharedReborrowFocusKeep.lookup_left {Ω : State}
    {vh_l vh_k : ValHole} {v v_k v_f u_l u_k u_f : Val} {splits splits_u : List (Loan × Loan)}
    (hfocus : SharedReborrowFocusKeep Ω vh_l vh_k v v_k v_f splits u_l u_k u_f splits_u) :
    v.lookup vh_l = some u_l := by
  induction hfocus with
  | here _ => rfl
  | left _ _ ih | right _ _ ih | fst _ _ _ ih | snd _ _ _ ih
  | loanShr_keep _ ih | loanShr_fresh _ ih | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    simpa [Val.lookup_prepend_eq] using ih

theorem SharedReborrowFocusKeep.lookup_keep {Ω : State}
    {vh_l vh_k : ValHole} {v v_k v_f u_l u_k u_f : Val} {splits splits_u : List (Loan × Loan)}
    (hfocus : SharedReborrowFocusKeep Ω vh_l vh_k v v_k v_f splits u_l u_k u_f splits_u) :
    v_k.lookup vh_k = some u_k := by
  induction hfocus with
  | here _ => rfl
  | loanShr_fresh _ ih => exact ih
  | left _ _ ih | right _ _ ih | fst _ _ _ ih | snd _ _ _ ih
  | loanShr_keep _ ih | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    simpa [Val.lookup_prepend_eq] using ih

theorem SharedReborrowFocusKeep.to_sharedReborrowVal {Ω : State}
    {vh_l vh_k : ValHole} {v v_k v_f u_l u_k u_f : Val} {splits splits_u : List (Loan × Loan)}
    (hfocus : SharedReborrowFocusKeep Ω vh_l vh_k v v_k v_f splits u_l u_k u_f splits_u) :
    SharedReborrowVal Ω v v_k v_f splits := by
  induction hfocus with
  | here hpart => exact hpart
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | fst _ hb hdisj ih => exact .pair ih hb hdisj
  | snd ha _ hdisj ih => exact .pair ha ih hdisj
  | loanShr_keep _ ih => exact .loanShr_keep ih
  | loanShr_fresh _ ih => exact .loanShr_fresh ih
  | loanShr_split_keep _ ih => exact .loanShr_split_keep ih
  | loanShr_split_fresh _ ih => exact .loanShr_split_fresh ih

theorem SharedReborrowFocusKeep.sub {Ω : State}
    {vh_l vh_k : ValHole} {v v_k v_f u_l u_k u_f : Val} {splits splits_u : List (Loan × Loan)}
    (hfocus : SharedReborrowFocusKeep Ω vh_l vh_k v v_k v_f splits u_l u_k u_f splits_u) :
    SharedReborrowVal Ω u_l u_k u_f splits_u := by
  induction hfocus with
  | here hpart => exact hpart
  | left _ _ ih | right _ _ ih | fst _ _ _ ih | snd _ _ _ ih
  | loanShr_keep _ ih | loanShr_fresh _ ih | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    exact ih

/-! ### 1. Fresh-Wrapping Closure (`wrap_fresh` and `wrap_keep`) -/

/-- **Fresh-wrapping closure (`SharedReborrowVal.wrap_fresh`)**:
    Given a synchronized focus `(vh_l, vh_f)` inside `SharedReborrowVal Ω v v_k v_f splits`,
    wrapping `u_l` at `vh_l` in `v` with `.loanShr ℓ u_l` and `u_f` at `vh_f` in `v_f` with
    `.loanShr ℓ u_f` yields `SharedReborrowVal Ω v' v_k v'_f splits`. -/
theorem SharedReborrowVal.wrap_fresh {Ω : State}
    {vh_l vh_f : ValHole} {v v_k v_f u_l u_k u_f v' v'_f : Val}
    {splits splits_u : List (Loan × Loan)} {ℓ : Loan}
    (hfocus : SharedReborrowFocusFresh Ω vh_l vh_f v v_k v_f splits u_l u_k u_f splits_u)
    (hupd_l : v.update vh_l (.loanShr ℓ u_l) = some v')
    (hupd_f : v_f.update vh_f (.loanShr ℓ u_f) = some v'_f) :
    SharedReborrowVal Ω v' v_k v'_f splits := by
  induction hfocus generalizing v' v'_f with
  | here hpart =>
    simp only [Val.update, Option.some.injEq] at hupd_l hupd_f
    subst hupd_l; subst hupd_f
    exact .loanShr_fresh hpart
  | left τ _ ih =>
    rw [Val.update_prepend_eq] at hupd_l hupd_f
    simp only [Option.map_eq_some_iff] at hupd_l hupd_f
    obtain ⟨v₀', hupd_l₀, rfl⟩ := hupd_l
    obtain ⟨v_f₀', hupd_f₀, rfl⟩ := hupd_f
    exact .left τ (ih hupd_l₀ hupd_f₀)
  | right τ _ ih =>
    rw [Val.update_prepend_eq] at hupd_l hupd_f
    simp only [Option.map_eq_some_iff] at hupd_l hupd_f
    obtain ⟨v₀', hupd_l₀, rfl⟩ := hupd_l
    obtain ⟨v_f₀', hupd_f₀, rfl⟩ := hupd_f
    exact .right τ (ih hupd_l₀ hupd_f₀)
  | fst hfocus_a hb hdisj ih =>
    rw [Val.update_prepend_eq] at hupd_l hupd_f
    simp only [Option.map_eq_some_iff] at hupd_l hupd_f
    obtain ⟨a', hupd_la, rfl⟩ := hupd_l
    obtain ⟨a_f', hupd_fa, rfl⟩ := hupd_f
    refine .pair (ih hupd_la hupd_fa) hb ?_
    intro σ
    rw [Val.containsSym_update_loanShr hfocus_a.lookup_fresh hupd_fa σ]
    exact hdisj σ
  | snd ha hfocus_b hdisj ih =>
    rw [Val.update_prepend_eq] at hupd_l hupd_f
    simp only [Option.map_eq_some_iff] at hupd_l hupd_f
    obtain ⟨b', hupd_lb, rfl⟩ := hupd_l
    obtain ⟨b_f', hupd_fb, rfl⟩ := hupd_f
    refine .pair ha (ih hupd_lb hupd_fb) ?_
    intro σ
    rw [Val.containsSym_update_loanShr hfocus_b.lookup_fresh hupd_fb σ]
    exact hdisj σ
  | loanShr_keep _ ih =>
    rw [Val.update_prepend_eq] at hupd_l
    simp only [Option.map_eq_some_iff] at hupd_l
    obtain ⟨v₀', hupd_l₀, rfl⟩ := hupd_l
    exact .loanShr_keep (ih hupd_l₀ hupd_f)
  | loanShr_fresh _ ih =>
    rw [Val.update_prepend_eq] at hupd_l hupd_f
    simp only [Option.map_eq_some_iff] at hupd_l hupd_f
    obtain ⟨v₀', hupd_l₀, rfl⟩ := hupd_l
    obtain ⟨v_f₀', hupd_f₀, rfl⟩ := hupd_f
    exact .loanShr_fresh (ih hupd_l₀ hupd_f₀)
  | loanShr_split_keep _ ih =>
    rw [Val.update_prepend_eq] at hupd_l hupd_f
    simp only [Option.map_eq_some_iff] at hupd_l hupd_f
    obtain ⟨v₀', hupd_l₀, rfl⟩ := hupd_l
    obtain ⟨v_f₀', hupd_f₀, rfl⟩ := hupd_f
    exact .loanShr_split_keep (ih hupd_l₀ hupd_f₀)
  | loanShr_split_fresh _ ih =>
    rw [Val.update_prepend_eq] at hupd_l hupd_f
    simp only [Option.map_eq_some_iff] at hupd_l hupd_f
    obtain ⟨v₀', hupd_l₀, rfl⟩ := hupd_l
    obtain ⟨v_f₀', hupd_f₀, rfl⟩ := hupd_f
    exact .loanShr_split_fresh (ih hupd_l₀ hupd_f₀)

/-- **Keep-wrapping closure (`SharedReborrowVal.wrap_keep`)**:
    Given a synchronized focus `(vh_l, vh_k)` inside `SharedReborrowVal Ω v v_k v_f splits`,
    wrapping `u_l` at `vh_l` in `v` with `.loanShr ℓ u_l` and `u_k` at `vh_k` in `v_k` with
    `.loanShr ℓ u_k` yields `SharedReborrowVal Ω v' v'_k v_f splits`. -/
theorem SharedReborrowVal.wrap_keep {Ω : State}
    {vh_l vh_k : ValHole} {v v_k v_f u_l u_k u_f v' v'_k : Val}
    {splits splits_u : List (Loan × Loan)} {ℓ : Loan}
    (hfocus : SharedReborrowFocusKeep Ω vh_l vh_k v v_k v_f splits u_l u_k u_f splits_u)
    (hupd_l : v.update vh_l (.loanShr ℓ u_l) = some v')
    (hupd_k : v_k.update vh_k (.loanShr ℓ u_k) = some v'_k) :
    SharedReborrowVal Ω v' v'_k v_f splits := by
  induction hfocus generalizing v' v'_k with
  | here hpart =>
    simp only [Val.update, Option.some.injEq] at hupd_l hupd_k
    subst hupd_l; subst hupd_k
    exact .loanShr_keep hpart
  | left τ _ ih =>
    rw [Val.update_prepend_eq] at hupd_l hupd_k
    simp only [Option.map_eq_some_iff] at hupd_l hupd_k
    obtain ⟨v₀', hupd_l₀, rfl⟩ := hupd_l
    obtain ⟨v_k₀', hupd_k₀, rfl⟩ := hupd_k
    exact .left τ (ih hupd_l₀ hupd_k₀)
  | right τ _ ih =>
    rw [Val.update_prepend_eq] at hupd_l hupd_k
    simp only [Option.map_eq_some_iff] at hupd_l hupd_k
    obtain ⟨v₀', hupd_l₀, rfl⟩ := hupd_l
    obtain ⟨v_k₀', hupd_k₀, rfl⟩ := hupd_k
    exact .right τ (ih hupd_l₀ hupd_k₀)
  | fst _ hb hdisj ih =>
    rw [Val.update_prepend_eq] at hupd_l hupd_k
    simp only [Option.map_eq_some_iff] at hupd_l hupd_k
    obtain ⟨a', hupd_la, rfl⟩ := hupd_l
    obtain ⟨a_k', hupd_ka, rfl⟩ := hupd_k
    exact .pair (ih hupd_la hupd_ka) hb hdisj
  | snd ha _ hdisj ih =>
    rw [Val.update_prepend_eq] at hupd_l hupd_k
    simp only [Option.map_eq_some_iff] at hupd_l hupd_k
    obtain ⟨b', hupd_lb, rfl⟩ := hupd_l
    obtain ⟨b_k', hupd_kb, rfl⟩ := hupd_k
    exact .pair ha (ih hupd_lb hupd_kb) hdisj
  | loanShr_keep _ ih =>
    rw [Val.update_prepend_eq] at hupd_l hupd_k
    simp only [Option.map_eq_some_iff] at hupd_l hupd_k
    obtain ⟨v₀', hupd_l₀, rfl⟩ := hupd_l
    obtain ⟨v_k₀', hupd_k₀, rfl⟩ := hupd_k
    exact .loanShr_keep (ih hupd_l₀ hupd_k₀)
  | loanShr_fresh _ ih =>
    rw [Val.update_prepend_eq] at hupd_l
    simp only [Option.map_eq_some_iff] at hupd_l
    obtain ⟨v₀', hupd_l₀, rfl⟩ := hupd_l
    exact .loanShr_fresh (ih hupd_l₀ hupd_k)
  | loanShr_split_keep _ ih =>
    rw [Val.update_prepend_eq] at hupd_l hupd_k
    simp only [Option.map_eq_some_iff] at hupd_l hupd_k
    obtain ⟨v₀', hupd_l₀, rfl⟩ := hupd_l
    obtain ⟨v_k₀', hupd_k₀, rfl⟩ := hupd_k
    exact .loanShr_split_keep (ih hupd_l₀ hupd_k₀)
  | loanShr_split_fresh _ ih =>
    rw [Val.update_prepend_eq] at hupd_l hupd_k
    simp only [Option.map_eq_some_iff] at hupd_l hupd_k
    obtain ⟨v₀', hupd_l₀, rfl⟩ := hupd_l
    obtain ⟨v_k₀', hupd_k₀, rfl⟩ := hupd_k
    exact .loanShr_split_fresh (ih hupd_l₀ hupd_k₀)

/-! ### 2. Fix C Moved-Loan Splitting Closure (`split_kept` and `split_fresh`) -/

/-- Synchronized position `(vh_l, vh_f)` inside `SharedReborrowVal Ω v v_k v_f splits`
    at which a shared loan `ℓ_a` was kept (`loanShr_keep`), so `v.lookup vh_l = some (.loanShr ℓ_a u_l)`
    and `v_f.lookup vh_f = some u_f`. -/
inductive SharedReborrowKeptLoanAt (Ω : State) (ℓ_a : Loan) :
    ValHole → ValHole → Val → Val → Val → List (Loan × Loan) →
    Val → Val → Val → List (Loan × Loan) → List (Loan × Loan) → List (Loan × Loan) → Prop where
  | here {u_l u_k u_f : Val} {splits : List (Loan × Loan)}
      (hinner : SharedReborrowVal Ω u_l u_k u_f splits) :
      SharedReborrowKeptLoanAt Ω ℓ_a .here .here
        (.loanShr ℓ_a u_l) (.loanShr ℓ_a u_k) u_f splits
        u_l u_k u_f splits [] splits
  | left {vh_l vh_f : ValHole} {v v_k v_f u_l u_k u_f : Val}
      {splits splits_u pre suf : List (Loan × Loan)} (τ : Ty)
      (hfocus : SharedReborrowKeptLoanAt Ω ℓ_a vh_l vh_f v v_k v_f splits u_l u_k u_f splits_u pre suf) :
      SharedReborrowKeptLoanAt Ω ℓ_a
        (Hole.ValHole.prepend .left vh_l) (Hole.ValHole.prepend .left vh_f)
        (.left v τ) (.left v_k τ) (.left v_f τ) splits u_l u_k u_f splits_u pre suf
  | right {vh_l vh_f : ValHole} {v v_k v_f u_l u_k u_f : Val}
      {splits splits_u pre suf : List (Loan × Loan)} (τ : Ty)
      (hfocus : SharedReborrowKeptLoanAt Ω ℓ_a vh_l vh_f v v_k v_f splits u_l u_k u_f splits_u pre suf) :
      SharedReborrowKeptLoanAt Ω ℓ_a
        (Hole.ValHole.prepend .right vh_l) (Hole.ValHole.prepend .right vh_f)
        (.right v τ) (.right v_k τ) (.right v_f τ) splits u_l u_k u_f splits_u pre suf
  | fst {vh_l vh_f : ValHole} {a a_k a_f b b_k b_f u_l u_k u_f : Val}
      {splits_a splits_b splits_u pre suf : List (Loan × Loan)}
      (hfocus : SharedReborrowKeptLoanAt Ω ℓ_a vh_l vh_f a a_k a_f splits_a u_l u_k u_f splits_u pre suf)
      (hb : SharedReborrowVal Ω b b_k b_f splits_b)
      (hdisj : ∀ σ : SymId, a_f.containsSym σ = Bool.false ∨ b_f.containsSym σ = Bool.false) :
      SharedReborrowKeptLoanAt Ω ℓ_a
        (Hole.ValHole.prepend .fst vh_l) (Hole.ValHole.prepend .fst vh_f)
        (.pair a b) (.pair a_k b_k) (.pair a_f b_f) (splits_a ++ splits_b)
        u_l u_k u_f splits_u pre (suf ++ splits_b)
  | snd {vh_l vh_f : ValHole} {a a_k a_f b b_k b_f u_l u_k u_f : Val}
      {splits_a splits_b splits_u pre suf : List (Loan × Loan)}
      (ha : SharedReborrowVal Ω a a_k a_f splits_a)
      (hfocus : SharedReborrowKeptLoanAt Ω ℓ_a vh_l vh_f b b_k b_f splits_b u_l u_k u_f splits_u pre suf)
      (hdisj : ∀ σ : SymId, a_f.containsSym σ = Bool.false ∨ b_f.containsSym σ = Bool.false) :
      SharedReborrowKeptLoanAt Ω ℓ_a
        (Hole.ValHole.prepend .snd vh_l) (Hole.ValHole.prepend .snd vh_f)
        (.pair a b) (.pair a_k b_k) (.pair a_f b_f) (splits_a ++ splits_b)
        u_l u_k u_f splits_u (splits_a ++ pre) suf
  | loanShr_keep {vh_l vh_f : ValHole} {ℓ : Loan} {v v_k v_f u_l u_k u_f : Val}
      {splits splits_u pre suf : List (Loan × Loan)}
      (hfocus : SharedReborrowKeptLoanAt Ω ℓ_a vh_l vh_f v v_k v_f splits u_l u_k u_f splits_u pre suf) :
      SharedReborrowKeptLoanAt Ω ℓ_a
        (Hole.ValHole.prepend .loanShr vh_l) vh_f
        (.loanShr ℓ v) (.loanShr ℓ v_k) v_f splits u_l u_k u_f splits_u pre suf
  | loanShr_fresh {vh_l vh_f : ValHole} {ℓ : Loan} {v v_k v_f u_l u_k u_f : Val}
      {splits splits_u pre suf : List (Loan × Loan)}
      (hfocus : SharedReborrowKeptLoanAt Ω ℓ_a vh_l vh_f v v_k v_f splits u_l u_k u_f splits_u pre suf) :
      SharedReborrowKeptLoanAt Ω ℓ_a
        (Hole.ValHole.prepend .loanShr vh_l) (Hole.ValHole.prepend .loanShr vh_f)
        (.loanShr ℓ v) v_k (.loanShr ℓ v_f) splits u_l u_k u_f splits_u pre suf
  | loanShr_split_keep {vh_l vh_f : ValHole} {ℓ_a' ℓ_r' : Loan} {v v_k v_f u_l u_k u_f : Val}
      {splits splits_u pre suf : List (Loan × Loan)}
      (hfocus : SharedReborrowKeptLoanAt Ω ℓ_a vh_l vh_f v v_k v_f splits u_l u_k u_f splits_u pre suf) :
      SharedReborrowKeptLoanAt Ω ℓ_a
        (Hole.ValHole.prepend .loanShr vh_l) (Hole.ValHole.prepend .loanShr vh_f)
        (.loanShr ℓ_a' v) (.loanShr ℓ_a' v_k) (.loanShr ℓ_r' v_f) ((ℓ_a', ℓ_r') :: splits)
        u_l u_k u_f splits_u ((ℓ_a', ℓ_r') :: pre) suf
  | loanShr_split_fresh {vh_l vh_f : ValHole} {ℓ_a' ℓ_r' : Loan} {v v_k v_f u_l u_k u_f : Val}
      {splits splits_u pre suf : List (Loan × Loan)}
      (hfocus : SharedReborrowKeptLoanAt Ω ℓ_a vh_l vh_f v v_k v_f splits u_l u_k u_f splits_u pre suf) :
      SharedReborrowKeptLoanAt Ω ℓ_a
        (Hole.ValHole.prepend .loanShr vh_l) (Hole.ValHole.prepend .loanShr vh_f)
        (.loanShr ℓ_a' v) (.loanShr ℓ_r' v_k) (.loanShr ℓ_a' v_f) ((ℓ_a', ℓ_r') :: splits)
        u_l u_k u_f splits_u ((ℓ_a', ℓ_r') :: pre) suf

/-- Synchronized position `(vh_l, vh_k)` inside `SharedReborrowVal Ω v v_k v_f splits`
    at which a shared loan `ℓ_a` was moved to `v_f` (`loanShr_fresh`), so
    `v.lookup vh_l = some (.loanShr ℓ_a u_l)` and `v_k.lookup vh_k = some u_k`. -/
inductive SharedReborrowFreshLoanAt (Ω : State) (ℓ_a : Loan) :
    ValHole → ValHole → Val → Val → Val → List (Loan × Loan) →
    Val → Val → Val → List (Loan × Loan) → List (Loan × Loan) → List (Loan × Loan) → Prop where
  | here {u_l u_k u_f : Val} {splits : List (Loan × Loan)}
      (hinner : SharedReborrowVal Ω u_l u_k u_f splits) :
      SharedReborrowFreshLoanAt Ω ℓ_a .here .here
        (.loanShr ℓ_a u_l) u_k (.loanShr ℓ_a u_f) splits
        u_l u_k u_f splits [] splits
  | left {vh_l vh_k : ValHole} {v v_k v_f u_l u_k u_f : Val}
      {splits splits_u pre suf : List (Loan × Loan)} (τ : Ty)
      (hfocus : SharedReborrowFreshLoanAt Ω ℓ_a vh_l vh_k v v_k v_f splits u_l u_k u_f splits_u pre suf) :
      SharedReborrowFreshLoanAt Ω ℓ_a
        (Hole.ValHole.prepend .left vh_l) (Hole.ValHole.prepend .left vh_k)
        (.left v τ) (.left v_k τ) (.left v_f τ) splits u_l u_k u_f splits_u pre suf
  | right {vh_l vh_k : ValHole} {v v_k v_f u_l u_k u_f : Val}
      {splits splits_u pre suf : List (Loan × Loan)} (τ : Ty)
      (hfocus : SharedReborrowFreshLoanAt Ω ℓ_a vh_l vh_k v v_k v_f splits u_l u_k u_f splits_u pre suf) :
      SharedReborrowFreshLoanAt Ω ℓ_a
        (Hole.ValHole.prepend .right vh_l) (Hole.ValHole.prepend .right vh_k)
        (.right v τ) (.right v_k τ) (.right v_f τ) splits u_l u_k u_f splits_u pre suf
  | fst {vh_l vh_k : ValHole} {a a_k a_f b b_k b_f u_l u_k u_f : Val}
      {splits_a splits_b splits_u pre suf : List (Loan × Loan)}
      (hfocus : SharedReborrowFreshLoanAt Ω ℓ_a vh_l vh_k a a_k a_f splits_a u_l u_k u_f splits_u pre suf)
      (hb : SharedReborrowVal Ω b b_k b_f splits_b)
      (hdisj : ∀ σ : SymId, a_f.containsSym σ = Bool.false ∨ b_f.containsSym σ = Bool.false) :
      SharedReborrowFreshLoanAt Ω ℓ_a
        (Hole.ValHole.prepend .fst vh_l) (Hole.ValHole.prepend .fst vh_k)
        (.pair a b) (.pair a_k b_k) (.pair a_f b_f) (splits_a ++ splits_b)
        u_l u_k u_f splits_u pre (suf ++ splits_b)
  | snd {vh_l vh_k : ValHole} {a a_k a_f b b_k b_f u_l u_k u_f : Val}
      {splits_a splits_b splits_u pre suf : List (Loan × Loan)}
      (ha : SharedReborrowVal Ω a a_k a_f splits_a)
      (hfocus : SharedReborrowFreshLoanAt Ω ℓ_a vh_l vh_k b b_k b_f splits_b u_l u_k u_f splits_u pre suf)
      (hdisj : ∀ σ : SymId, a_f.containsSym σ = Bool.false ∨ b_f.containsSym σ = Bool.false) :
      SharedReborrowFreshLoanAt Ω ℓ_a
        (Hole.ValHole.prepend .snd vh_l) (Hole.ValHole.prepend .snd vh_k)
        (.pair a b) (.pair a_k b_k) (.pair a_f b_f) (splits_a ++ splits_b)
        u_l u_k u_f splits_u (splits_a ++ pre) suf
  | loanShr_keep {vh_l vh_k : ValHole} {ℓ : Loan} {v v_k v_f u_l u_k u_f : Val}
      {splits splits_u pre suf : List (Loan × Loan)}
      (hfocus : SharedReborrowFreshLoanAt Ω ℓ_a vh_l vh_k v v_k v_f splits u_l u_k u_f splits_u pre suf) :
      SharedReborrowFreshLoanAt Ω ℓ_a
        (Hole.ValHole.prepend .loanShr vh_l) (Hole.ValHole.prepend .loanShr vh_k)
        (.loanShr ℓ v) (.loanShr ℓ v_k) v_f splits u_l u_k u_f splits_u pre suf
  | loanShr_fresh {vh_l vh_k : ValHole} {ℓ : Loan} {v v_k v_f u_l u_k u_f : Val}
      {splits splits_u pre suf : List (Loan × Loan)}
      (hfocus : SharedReborrowFreshLoanAt Ω ℓ_a vh_l vh_k v v_k v_f splits u_l u_k u_f splits_u pre suf) :
      SharedReborrowFreshLoanAt Ω ℓ_a
        (Hole.ValHole.prepend .loanShr vh_l) vh_k
        (.loanShr ℓ v) v_k (.loanShr ℓ v_f) splits u_l u_k u_f splits_u pre suf
  | loanShr_split_keep {vh_l vh_k : ValHole} {ℓ_a' ℓ_r' : Loan} {v v_k v_f u_l u_k u_f : Val}
      {splits splits_u pre suf : List (Loan × Loan)}
      (hfocus : SharedReborrowFreshLoanAt Ω ℓ_a vh_l vh_k v v_k v_f splits u_l u_k u_f splits_u pre suf) :
      SharedReborrowFreshLoanAt Ω ℓ_a
        (Hole.ValHole.prepend .loanShr vh_l) (Hole.ValHole.prepend .loanShr vh_k)
        (.loanShr ℓ_a' v) (.loanShr ℓ_a' v_k) (.loanShr ℓ_r' v_f) ((ℓ_a', ℓ_r') :: splits)
        u_l u_k u_f splits_u ((ℓ_a', ℓ_r') :: pre) suf
  | loanShr_split_fresh {vh_l vh_k : ValHole} {ℓ_a' ℓ_r' : Loan} {v v_k v_f u_l u_k u_f : Val}
      {splits splits_u pre suf : List (Loan × Loan)}
      (hfocus : SharedReborrowFreshLoanAt Ω ℓ_a vh_l vh_k v v_k v_f splits u_l u_k u_f splits_u pre suf) :
      SharedReborrowFreshLoanAt Ω ℓ_a
        (Hole.ValHole.prepend .loanShr vh_l) (Hole.ValHole.prepend .loanShr vh_k)
        (.loanShr ℓ_a' v) (.loanShr ℓ_r' v_k) (.loanShr ℓ_a' v_f) ((ℓ_a', ℓ_r') :: splits)
        u_l u_k u_f splits_u ((ℓ_a', ℓ_r') :: pre) suf

theorem SharedReborrowKeptLoanAt.lookup_left {Ω : State} {ℓ_a : Loan}
    {vh_l vh_f : ValHole} {v v_k v_f u_l u_k u_f : Val}
    {splits splits_u pre suf : List (Loan × Loan)}
    (hfocus : SharedReborrowKeptLoanAt Ω ℓ_a vh_l vh_f v v_k v_f splits u_l u_k u_f splits_u pre suf) :
    v.lookup vh_l = some (.loanShr ℓ_a u_l) := by
  induction hfocus with
  | here _ => rfl
  | left _ _ ih | right _ _ ih | fst _ _ _ ih | snd _ _ _ ih
  | loanShr_keep _ ih | loanShr_fresh _ ih | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    simpa [Val.lookup_prepend_eq] using ih

theorem SharedReborrowKeptLoanAt.lookup_fresh {Ω : State} {ℓ_a : Loan}
    {vh_l vh_f : ValHole} {v v_k v_f u_l u_k u_f : Val}
    {splits splits_u pre suf : List (Loan × Loan)}
    (hfocus : SharedReborrowKeptLoanAt Ω ℓ_a vh_l vh_f v v_k v_f splits u_l u_k u_f splits_u pre suf) :
    v_f.lookup vh_f = some u_f := by
  induction hfocus with
  | here _ => rfl
  | loanShr_keep _ ih => exact ih
  | left _ _ ih | right _ _ ih | fst _ _ _ ih | snd _ _ _ ih
  | loanShr_fresh _ ih | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    simpa [Val.lookup_prepend_eq] using ih

theorem SharedReborrowKeptLoanAt.splits_eq {Ω : State} {ℓ_a : Loan}
    {vh_l vh_f : ValHole} {v v_k v_f u_l u_k u_f : Val}
    {splits splits_u pre suf : List (Loan × Loan)}
    (hfocus : SharedReborrowKeptLoanAt Ω ℓ_a vh_l vh_f v v_k v_f splits u_l u_k u_f splits_u pre suf) :
    splits = pre ++ suf := by
  induction hfocus with
  | here _ => rfl
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih | loanShr_fresh _ ih => exact ih
  | fst _ _ _ ih => simp [ih, List.append_assoc]
  | snd _ _ _ ih => simp [ih, List.append_assoc]
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih => simp [ih]

theorem SharedReborrowKeptLoanAt.to_sharedReborrowVal {Ω : State} {ℓ_a : Loan}
    {vh_l vh_f : ValHole} {v v_k v_f u_l u_k u_f : Val}
    {splits splits_u pre suf : List (Loan × Loan)}
    (hfocus : SharedReborrowKeptLoanAt Ω ℓ_a vh_l vh_f v v_k v_f splits u_l u_k u_f splits_u pre suf) :
    SharedReborrowVal Ω v v_k v_f splits := by
  induction hfocus with
  | here hinner => exact .loanShr_keep hinner
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | fst _ hb hdisj ih => exact .pair ih hb hdisj
  | snd ha _ hdisj ih => exact .pair ha ih hdisj
  | loanShr_keep _ ih => exact .loanShr_keep ih
  | loanShr_fresh _ ih => exact .loanShr_fresh ih
  | loanShr_split_keep _ ih => exact .loanShr_split_keep ih
  | loanShr_split_fresh _ ih => exact .loanShr_split_fresh ih

theorem SharedReborrowFreshLoanAt.lookup_left {Ω : State} {ℓ_a : Loan}
    {vh_l vh_k : ValHole} {v v_k v_f u_l u_k u_f : Val}
    {splits splits_u pre suf : List (Loan × Loan)}
    (hfocus : SharedReborrowFreshLoanAt Ω ℓ_a vh_l vh_k v v_k v_f splits u_l u_k u_f splits_u pre suf) :
    v.lookup vh_l = some (.loanShr ℓ_a u_l) := by
  induction hfocus with
  | here _ => rfl
  | left _ _ ih | right _ _ ih | fst _ _ _ ih | snd _ _ _ ih
  | loanShr_keep _ ih | loanShr_fresh _ ih | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    simpa [Val.lookup_prepend_eq] using ih

theorem SharedReborrowFreshLoanAt.lookup_keep {Ω : State} {ℓ_a : Loan}
    {vh_l vh_k : ValHole} {v v_k v_f u_l u_k u_f : Val}
    {splits splits_u pre suf : List (Loan × Loan)}
    (hfocus : SharedReborrowFreshLoanAt Ω ℓ_a vh_l vh_k v v_k v_f splits u_l u_k u_f splits_u pre suf) :
    v_k.lookup vh_k = some u_k := by
  induction hfocus with
  | here _ => rfl
  | loanShr_fresh _ ih => exact ih
  | left _ _ ih | right _ _ ih | fst _ _ _ ih | snd _ _ _ ih
  | loanShr_keep _ ih | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    simpa [Val.lookup_prepend_eq] using ih

theorem SharedReborrowFreshLoanAt.splits_eq {Ω : State} {ℓ_a : Loan}
    {vh_l vh_k : ValHole} {v v_k v_f u_l u_k u_f : Val}
    {splits splits_u pre suf : List (Loan × Loan)}
    (hfocus : SharedReborrowFreshLoanAt Ω ℓ_a vh_l vh_k v v_k v_f splits u_l u_k u_f splits_u pre suf) :
    splits = pre ++ suf := by
  induction hfocus with
  | here _ => rfl
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih | loanShr_fresh _ ih => exact ih
  | fst _ _ _ ih => simp [ih, List.append_assoc]
  | snd _ _ _ ih => simp [ih, List.append_assoc]
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih => simp [ih]

theorem SharedReborrowFreshLoanAt.to_sharedReborrowVal {Ω : State} {ℓ_a : Loan}
    {vh_l vh_k : ValHole} {v v_k v_f u_l u_k u_f : Val}
    {splits splits_u pre suf : List (Loan × Loan)}
    (hfocus : SharedReborrowFreshLoanAt Ω ℓ_a vh_l vh_k v v_k v_f splits u_l u_k u_f splits_u pre suf) :
    SharedReborrowVal Ω v v_k v_f splits := by
  induction hfocus with
  | here hinner => exact .loanShr_fresh hinner
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | fst _ hb hdisj ih => exact .pair ih hb hdisj
  | snd ha _ hdisj ih => exact .pair ha ih hdisj
  | loanShr_keep _ ih => exact .loanShr_keep ih
  | loanShr_fresh _ ih => exact .loanShr_fresh ih
  | loanShr_split_keep _ ih => exact .loanShr_split_keep ih
  | loanShr_split_fresh _ ih => exact .loanShr_split_fresh ih

/-- **Fix C Moved-loan splitting closure (`SharedReborrowVal.split_kept`)**:
    When a kept loan `ℓ_a` (`loanShr_keep` at `(vh_l, vh_f)`) is wrapped in `.loanShr ℓ_r u_f`
    on the `v_f` side while `v` and `v_k` remain **unchanged**, replacing `loanShr_keep` with
    `loanShr_split_keep` yields `SharedReborrowVal Ω v v_k v'_f (pre ++ (ℓ_a, ℓ_r) :: suf)`. -/
theorem SharedReborrowVal.split_kept {Ω : State} {ℓ_a ℓ_r : Loan}
    {vh_l vh_f : ValHole} {v v_k v_f u_l u_k u_f v'_f : Val}
    {splits splits_u pre suf : List (Loan × Loan)}
    (hfocus : SharedReborrowKeptLoanAt Ω ℓ_a vh_l vh_f v v_k v_f splits u_l u_k u_f splits_u pre suf)
    (hupd_f : v_f.update vh_f (.loanShr ℓ_r u_f) = some v'_f) :
    SharedReborrowVal Ω v v_k v'_f (pre ++ (ℓ_a, ℓ_r) :: suf) := by
  induction hfocus generalizing v'_f with
  | here hinner =>
    simp only [Val.update, Option.some.injEq] at hupd_f
    subst hupd_f
    exact .loanShr_split_keep hinner
  | left τ _ ih =>
    rw [Val.update_prepend_eq] at hupd_f
    simp only [Option.map_eq_some_iff] at hupd_f
    obtain ⟨v_f₀', hupd_f₀, rfl⟩ := hupd_f
    exact .left τ (ih hupd_f₀)
  | right τ _ ih =>
    rw [Val.update_prepend_eq] at hupd_f
    simp only [Option.map_eq_some_iff] at hupd_f
    obtain ⟨v_f₀', hupd_f₀, rfl⟩ := hupd_f
    exact .right τ (ih hupd_f₀)
  | fst hfocus_a hb hdisj ih =>
    rw [Val.update_prepend_eq] at hupd_f
    simp only [Option.map_eq_some_iff] at hupd_f
    obtain ⟨a_f', hupd_fa, rfl⟩ := hupd_f
    have hpair := SharedReborrowVal.pair (ih hupd_fa) hb (by
      intro σ
      rw [Val.containsSym_update_loanShr hfocus_a.lookup_fresh hupd_fa σ]
      exact hdisj σ)
    simpa [List.append_assoc] using hpair
  | snd ha hfocus_b hdisj ih =>
    rw [Val.update_prepend_eq] at hupd_f
    simp only [Option.map_eq_some_iff] at hupd_f
    obtain ⟨b_f', hupd_fb, rfl⟩ := hupd_f
    have hpair := SharedReborrowVal.pair ha (ih hupd_fb) (by
      intro σ
      rw [Val.containsSym_update_loanShr hfocus_b.lookup_fresh hupd_fb σ]
      exact hdisj σ)
    simpa [List.append_assoc] using hpair
  | loanShr_keep _ ih =>
    exact .loanShr_keep (ih hupd_f)
  | loanShr_fresh _ ih =>
    rw [Val.update_prepend_eq] at hupd_f
    simp only [Option.map_eq_some_iff] at hupd_f
    obtain ⟨v_f₀', hupd_f₀, rfl⟩ := hupd_f
    exact .loanShr_fresh (ih hupd_f₀)
  | loanShr_split_keep _ ih =>
    rw [Val.update_prepend_eq] at hupd_f
    simp only [Option.map_eq_some_iff] at hupd_f
    obtain ⟨v_f₀', hupd_f₀, rfl⟩ := hupd_f
    exact .loanShr_split_keep (ih hupd_f₀)
  | loanShr_split_fresh _ ih =>
    rw [Val.update_prepend_eq] at hupd_f
    simp only [Option.map_eq_some_iff] at hupd_f
    obtain ⟨v_f₀', hupd_f₀, rfl⟩ := hupd_f
    exact .loanShr_split_fresh (ih hupd_f₀)

/-- **Fix C Moved-loan splitting closure (`SharedReborrowVal.split_fresh`)**:
    When a moved loan `ℓ_a` (`loanShr_fresh` at `(vh_l, vh_k)`) is wrapped in `.loanShr ℓ_r u_k`
    on the `v_k` side while `v` and `v_f` remain **unchanged**, replacing `loanShr_fresh` with
    `loanShr_split_fresh` yields `SharedReborrowVal Ω v v'_k v_f (pre ++ (ℓ_a, ℓ_r) :: suf)`. -/
theorem SharedReborrowVal.split_fresh {Ω : State} {ℓ_a ℓ_r : Loan}
    {vh_l vh_k : ValHole} {v v_k v_f u_l u_k u_f v'_k : Val}
    {splits splits_u pre suf : List (Loan × Loan)}
    (hfocus : SharedReborrowFreshLoanAt Ω ℓ_a vh_l vh_k v v_k v_f splits u_l u_k u_f splits_u pre suf)
    (hupd_k : v_k.update vh_k (.loanShr ℓ_r u_k) = some v'_k) :
    SharedReborrowVal Ω v v'_k v_f (pre ++ (ℓ_a, ℓ_r) :: suf) := by
  induction hfocus generalizing v'_k with
  | here hinner =>
    simp only [Val.update, Option.some.injEq] at hupd_k
    subst hupd_k
    exact .loanShr_split_fresh hinner
  | left τ _ ih =>
    rw [Val.update_prepend_eq] at hupd_k
    simp only [Option.map_eq_some_iff] at hupd_k
    obtain ⟨v_k₀', hupd_k₀, rfl⟩ := hupd_k
    exact .left τ (ih hupd_k₀)
  | right τ _ ih =>
    rw [Val.update_prepend_eq] at hupd_k
    simp only [Option.map_eq_some_iff] at hupd_k
    obtain ⟨v_k₀', hupd_k₀, rfl⟩ := hupd_k
    exact .right τ (ih hupd_k₀)
  | fst _ hb hdisj ih =>
    rw [Val.update_prepend_eq] at hupd_k
    simp only [Option.map_eq_some_iff] at hupd_k
    obtain ⟨a_k', hupd_ka, rfl⟩ := hupd_k
    have hpair := SharedReborrowVal.pair (ih hupd_ka) hb hdisj
    simpa [List.append_assoc] using hpair
  | snd ha _ hdisj ih =>
    rw [Val.update_prepend_eq] at hupd_k
    simp only [Option.map_eq_some_iff] at hupd_k
    obtain ⟨b_k', hupd_kb, rfl⟩ := hupd_k
    have hpair := SharedReborrowVal.pair ha (ih hupd_kb) hdisj
    simpa [List.append_assoc] using hpair
  | loanShr_keep _ ih =>
    rw [Val.update_prepend_eq] at hupd_k
    simp only [Option.map_eq_some_iff] at hupd_k
    obtain ⟨v_k₀', hupd_k₀, rfl⟩ := hupd_k
    exact .loanShr_keep (ih hupd_k₀)
  | loanShr_fresh _ ih =>
    exact .loanShr_fresh (ih hupd_k)
  | loanShr_split_keep _ ih =>
    rw [Val.update_prepend_eq] at hupd_k
    simp only [Option.map_eq_some_iff] at hupd_k
    obtain ⟨v_k₀', hupd_k₀, rfl⟩ := hupd_k
    exact .loanShr_split_keep (ih hupd_k₀)
  | loanShr_split_fresh _ ih =>
    rw [Val.update_prepend_eq] at hupd_k
    simp only [Option.map_eq_some_iff] at hupd_k
    obtain ⟨v_k₀', hupd_k₀, rfl⟩ := hupd_k
    exact .loanShr_split_fresh (ih hupd_k₀)

/-! ### Lookup-Driven Focus Existence and Combined Wrap/Split Theorems -/

/-- Any lookup `v_f.lookup vh_f = some u_f` in `SharedReborrowVal Ω v v_k v_f splits`
    corresponds to a `SharedReborrowFocusFresh` focus `(vh_l, vh_f)` that steps through all
    `loanShr_keep` wrappers at `vh_f` so that `u_l` is not an outer `loanShr` whenever `u_f` is not. -/
theorem SharedReborrowFocusFresh.exists_of_lookup_fresh {Ω : State}
    {v v_k v_f u_f : Val} {splits : List (Loan × Loan)} {vh_f : ValHole}
    (hpart : SharedReborrowVal Ω v v_k v_f splits)
    (hlook_f : v_f.lookup vh_f = some u_f) :
    ∃ vh_l u_l u_k splits_u,
      SharedReborrowFocusFresh Ω vh_l vh_f v v_k v_f splits u_l u_k u_f splits_u ∧
      ((∀ ℓ w, u_f ≠ .loanShr ℓ w) → ∀ ℓ w, u_l ≠ .loanShr ℓ w) := by
  induction hpart generalizing vh_f with
  | lit l =>
    obtain ⟨rfl, _⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_lit l) hlook_f
    simp only [Val.lookup, Option.some.injEq] at hlook_f; subst hlook_f
    exact ⟨.here, .lit l, .lit l, [], .here (.lit l), fun _ _ _ h => by cases h⟩
  | borrowShr ℓ τ =>
    obtain ⟨rfl, _⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ) hlook_f
    simp only [Val.lookup, Option.some.injEq] at hlook_f; subst hlook_f
    exact ⟨.here, .borrowShr ℓ τ, .borrowShr ℓ τ, [], .here (.borrowShr ℓ τ), fun _ _ _ h => by cases h⟩
  | sym hplain hfresh hsize hty =>
    obtain ⟨rfl, _⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_sym _ _) hlook_f
    simp only [Val.lookup, Option.some.injEq] at hlook_f; subst hlook_f
    refine ⟨.here, _, _, [], .here (.sym hplain hfresh hsize hty), ?_⟩
    intro _ ℓ w hEq
    subst hEq
    simp [Val.isPlainVal] at hplain
  | left τ hinner ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook_f; subst hlook_f
      exact ⟨.here, _, _, _, .here (.left τ hinner), fun _ _ _ h => by cases h⟩
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_f
      obtain ⟨vh_l', u_l, u_k, splits_u, hfocus, hnot⟩ := ih hlook_f
      exact ⟨Hole.ValHole.prepend .left vh_l', u_l, u_k, splits_u, .left τ hfocus, hnot⟩
  | right τ hinner ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook_f; subst hlook_f
      exact ⟨.here, _, _, _, .here (.right τ hinner), fun _ _ _ h => by cases h⟩
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_f
      obtain ⟨vh_l', u_l, u_k, splits_u, hfocus, hnot⟩ := ih hlook_f
      exact ⟨Hole.ValHole.prepend .right vh_l', u_l, u_k, splits_u, .right τ hfocus, hnot⟩
  | pair ha hb hdisj iha ihb =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook_f; subst hlook_f
      exact ⟨.here, _, _, _, .here (.pair ha hb hdisj), fun _ _ _ h => by cases h⟩
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_f
      · obtain ⟨vh_l', u_l, u_k, splits_u, hfocus, hnot⟩ := iha hlook_f
        exact ⟨Hole.ValHole.prepend .fst vh_l', u_l, u_k, splits_u, .fst hfocus hb hdisj, hnot⟩
      · obtain ⟨vh_l', u_l, u_k, splits_u, hfocus, hnot⟩ := ihb hlook_f
        exact ⟨Hole.ValHole.prepend .snd vh_l', u_l, u_k, splits_u, .snd ha hfocus hdisj, hnot⟩
  | loanShr_keep hinner ih =>
    obtain ⟨vh_l', u_l, u_k, splits_u, hfocus, hnot⟩ := ih hlook_f
    exact ⟨Hole.ValHole.prepend .loanShr vh_l', u_l, u_k, splits_u, .loanShr_keep hfocus, hnot⟩
  | loanShr_fresh hinner ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook_f; subst hlook_f
      exact ⟨.here, _, _, _, .here (.loanShr_fresh hinner), fun h => False.elim (h _ _ rfl)⟩
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_f
      obtain ⟨vh_l', u_l, u_k, splits_u, hfocus, hnot⟩ := ih hlook_f
      exact ⟨Hole.ValHole.prepend .loanShr vh_l', u_l, u_k, splits_u, .loanShr_fresh hfocus, hnot⟩
  | loanShr_split_keep hinner ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook_f; subst hlook_f
      exact ⟨.here, _, _, _, .here (.loanShr_split_keep hinner), fun h => False.elim (h _ _ rfl)⟩
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_f
      obtain ⟨vh_l', u_l, u_k, splits_u, hfocus, hnot⟩ := ih hlook_f
      exact ⟨Hole.ValHole.prepend .loanShr vh_l', u_l, u_k, splits_u, .loanShr_split_keep hfocus, hnot⟩
  | loanShr_split_fresh hinner ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook_f; subst hlook_f
      exact ⟨.here, _, _, _, .here (.loanShr_split_fresh hinner), fun h => False.elim (h _ _ rfl)⟩
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_f
      obtain ⟨vh_l', u_l, u_k, splits_u, hfocus, hnot⟩ := ih hlook_f
      exact ⟨Hole.ValHole.prepend .loanShr vh_l', u_l, u_k, splits_u, .loanShr_split_fresh hfocus, hnot⟩

/-- Direct lookup-driven fresh-wrapping closure: given `SharedReborrowVal Ω v v_k v_f splits`
    and `v_f.lookup vh_f = some u_f` with `v_f.update vh_f (.loanShr ℓ u_f) = some v'_f`,
    there exist `vh_l`, `u_l`, `v'` such that `v.lookup vh_l = some u_l`,
    `v.update vh_l (.loanShr ℓ u_l) = some v'`, and `SharedReborrowVal Ω v' v_k v'_f splits`. -/
theorem SharedReborrowVal.exists_wrap_fresh_of_lookup {Ω : State}
    {v v_k v_f u_f v'_f : Val} {splits : List (Loan × Loan)} {vh_f : ValHole} {ℓ : Loan}
    (hpart : SharedReborrowVal Ω v v_k v_f splits)
    (hlook_f : v_f.lookup vh_f = some u_f)
    (hupd_f : v_f.update vh_f (.loanShr ℓ u_f) = some v'_f) :
    ∃ vh_l u_l v',
      v.lookup vh_l = some u_l ∧
      v.update vh_l (.loanShr ℓ u_l) = some v' ∧
      ((∀ ℓ' w, u_f ≠ .loanShr ℓ' w) → ∀ ℓ' w, u_l ≠ .loanShr ℓ' w) ∧
      SharedReborrowVal Ω v' v_k v'_f splits := by
  obtain ⟨vh_l, u_l, u_k, splits_u, hfocus, hnot⟩ :=
    SharedReborrowFocusFresh.exists_of_lookup_fresh hpart hlook_f
  have hlook_l := hfocus.lookup_left
  obtain ⟨v', hupd_l, _⟩ := Val.update_lookup_self v vh_l hlook_l (.loanShr ℓ u_l)
  exact ⟨vh_l, u_l, v', hlook_l, hupd_l, hnot, SharedReborrowVal.wrap_fresh hfocus hupd_l hupd_f⟩

/-- Helper: whether a `ValHole` ends with `.loanShr` (`∃ vh', vh = .step vh' .loanShr`). -/
def Hole.ValHole.EndsWithLoanShr (vh : ValHole) : Prop :=
  ∃ vh', vh = .step vh' .loanShr

theorem Hole.ValHole.not_endsWithLoanShr_here : ¬ Hole.ValHole.EndsWithLoanShr .here := by
  rintro ⟨_, ⟨⟩⟩

theorem Hole.ValHole.prepend_ne_here (δ₀ : ValStep) (vh : ValHole) :
    Hole.ValHole.prepend δ₀ vh ≠ .here := by
  cases vh <;> simp [Hole.ValHole.prepend]

theorem Hole.ValHole.endsWithLoanShr_prepend (δ₀ : ValStep) {vh : ValHole}
    (h : Hole.ValHole.EndsWithLoanShr vh) :
    Hole.ValHole.EndsWithLoanShr (Hole.ValHole.prepend δ₀ vh) := by
  obtain ⟨vh₀, rfl⟩ := h
  exact ⟨Hole.ValHole.prepend δ₀ vh₀, rfl⟩

theorem Hole.ValHole.not_endsWithLoanShr_prepend_of_ne {δ₀ : ValStep} {vh : ValHole}
    (h : ¬ Hole.ValHole.EndsWithLoanShr vh) (hne : δ₀ ≠ .loanShr) :
    ¬ Hole.ValHole.EndsWithLoanShr (Hole.ValHole.prepend δ₀ vh) := by
  cases vh with
  | here =>
    rintro ⟨vh₀, hEq⟩
    simp only [Hole.ValHole.prepend, ValHole.step.injEq] at hEq
    exact hne hEq.2
  | step vh₁ δ₂ =>
    rintro ⟨vh₀, hEq⟩
    simp only [Hole.ValHole.prepend, ValHole.step.injEq] at hEq
    exact h ⟨vh₁, by rw [hEq.2]⟩

theorem Hole.ValHole.not_endsWithLoanShr_prepend_loanShr_of_ne_here {vh : ValHole}
    (h : ¬ Hole.ValHole.EndsWithLoanShr vh) (hne : vh ≠ .here) :
    ¬ Hole.ValHole.EndsWithLoanShr (Hole.ValHole.prepend .loanShr vh) := by
  cases vh with
  | here => exact False.elim (hne rfl)
  | step vh₁ δ₂ =>
    rintro ⟨vh₀, hEq⟩
    simp only [Hole.ValHole.prepend, ValHole.step.injEq] at hEq
    exact h ⟨vh₁, by rw [hEq.2]⟩

/-- **Combined Wrap-or-Split Closure on `v_f` (`SharedReborrowVal.wrap_or_split_kept_of_lookup_fresh`)**:
    Given `SharedReborrowVal Ω v v_k v_f splits` and a lookup `v_f.lookup vh_f = some u_f` where
    `u_f` is not a `.loanShr` and `vh_f` does not end with `.loanShr`, updating `v_f` at `vh_f`
    with `.loanShr ℓ_r u_f` (`v_f.update vh_f (.loanShr ℓ_r u_f) = some v'_f`) satisfies ONE of:
    1. **Wrap case**: There exist `vh_l`, `u_l`, `v'` such that `v.lookup vh_l = some u_l`,
       `u_l` is not a `.loanShr`, `vh_l` does not end with `.loanShr`,
       `v.update vh_l (.loanShr ℓ_r u_l) = some v'`, and `SharedReborrowVal Ω v' v_k v'_f splits`.
    2. **Split-kept case (Fix C)**: There exist `vh_l`, `ℓ_a`, `u_l`, `u_k`, `splits_u`, `pre`, `suf`
       such that `SharedReborrowKeptLoanAt Ω ℓ_a vh_l vh_f v v_k v_f splits u_l u_k u_f splits_u pre suf`
       (so `v.lookup vh_l = some (.loanShr ℓ_a u_l)` and `splits = pre ++ suf`) and
       `SharedReborrowVal Ω v v_k v'_f (pre ++ (ℓ_a, ℓ_r) :: suf)` with `v` and `v_k` **unchanged**. -/
theorem SharedReborrowVal.wrap_or_split_kept_of_lookup_fresh {Ω : State}
    {v v_k v_f u_f v'_f : Val} {splits : List (Loan × Loan)} {vh_f : ValHole} {ℓ_r : Loan}
    (hpart : SharedReborrowVal Ω v v_k v_f splits)
    (hlook_f : v_f.lookup vh_f = some u_f)
    (hnotLoan_f : ∀ ℓ w, u_f ≠ .loanShr ℓ w)
    (hnotStep_f : ¬ Hole.ValHole.EndsWithLoanShr vh_f)
    (hupd_f : v_f.update vh_f (.loanShr ℓ_r u_f) = some v'_f) :
    (∃ vh_l u_l v',
      v.lookup vh_l = some u_l ∧
      (∀ ℓ w, u_l ≠ .loanShr ℓ w) ∧
      ¬ Hole.ValHole.EndsWithLoanShr vh_l ∧
      (vh_f ≠ .here → vh_l ≠ .here) ∧
      v.update vh_l (.loanShr ℓ_r u_l) = some v' ∧
      SharedReborrowVal Ω v' v_k v'_f splits) ∨
    (∃ vh_l ℓ_a u_l u_k splits_u pre suf,
      SharedReborrowKeptLoanAt Ω ℓ_a vh_l vh_f v v_k v_f splits u_l u_k u_f splits_u pre suf ∧
      SharedReborrowVal Ω v v_k v'_f (pre ++ (ℓ_a, ℓ_r) :: suf)) := by
  induction hpart generalizing vh_f v'_f with
  | lit l =>
    obtain ⟨rfl, _⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_lit l) hlook_f
    simp only [Val.lookup, Option.some.injEq] at hlook_f; subst hlook_f
    simp only [Val.update, Option.some.injEq] at hupd_f; subst hupd_f
    left
    exact ⟨.here, .lit l, .loanShr ℓ_r (.lit l), rfl, (fun _ _ h => nomatch h),
      Hole.ValHole.not_endsWithLoanShr_here, (fun h => False.elim (h rfl)), rfl, .loanShr_fresh (.lit l)⟩
  | borrowShr ℓ τ =>
    obtain ⟨rfl, _⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ) hlook_f
    simp only [Val.lookup, Option.some.injEq] at hlook_f; subst hlook_f
    simp only [Val.update, Option.some.injEq] at hupd_f; subst hupd_f
    left
    exact ⟨.here, .borrowShr ℓ τ, .loanShr ℓ_r (.borrowShr ℓ τ), rfl, (fun _ _ h => nomatch h),
      Hole.ValHole.not_endsWithLoanShr_here, (fun h => False.elim (h rfl)), rfl, .loanShr_fresh (.borrowShr ℓ τ)⟩
  | sym hplain hfresh hsize hty =>
    obtain ⟨rfl, _⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_sym _ _) hlook_f
    simp only [Val.lookup, Option.some.injEq] at hlook_f; subst hlook_f
    simp only [Val.update, Option.some.injEq] at hupd_f; subst hupd_f
    left
    refine ⟨.here, _, .loanShr ℓ_r _, rfl, ?_, Hole.ValHole.not_endsWithLoanShr_here,
      (fun h => False.elim (h rfl)), rfl, .loanShr_fresh (.sym hplain hfresh hsize hty)⟩
    intro ℓ w hEq; subst hEq; simp [Val.isPlainVal] at hplain
  | left τ hinner ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook_f; subst hlook_f
      simp only [Val.update, Option.some.injEq] at hupd_f; subst hupd_f
      left
      exact ⟨.here, _, _, rfl, (fun _ _ h => nomatch h),
        Hole.ValHole.not_endsWithLoanShr_here, (fun h => False.elim (h rfl)), rfl,
        .loanShr_fresh (.left τ hinner)⟩
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_f
      rw [Val.update_prepend_eq] at hupd_f
      simp only [Option.map_eq_some_iff] at hupd_f
      obtain ⟨v_f₀', hupd_f₀, rfl⟩ := hupd_f
      have hnotStep_f' : ¬ Hole.ValHole.EndsWithLoanShr vh_f' :=
        fun h => hnotStep_f (Hole.ValHole.endsWithLoanShr_prepend .left h)
      rcases ih hlook_f hnotStep_f' hupd_f₀ with
        ⟨vh_l', u_l, v₀', hlook_l', hnotLoan_l, hnotStep_l', _, hupd_l', hpart'⟩ |
        ⟨vh_l', ℓ_a, u_l, u_k, splits_u, pre, suf, hkept, hpart'⟩
      · left
        refine ⟨Hole.ValHole.prepend .left vh_l', u_l, .left v₀' τ,
          by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
          Hole.ValHole.not_endsWithLoanShr_prepend_of_ne hnotStep_l' (by decide),
          fun _ => Hole.ValHole.prepend_ne_here .left vh_l',
          Val.update_prepend_left hupd_l', .left τ hpart'⟩
      · right
        exact ⟨Hole.ValHole.prepend .left vh_l', ℓ_a, u_l, u_k, splits_u, pre, suf,
          .left τ hkept, .left τ hpart'⟩
  | right τ hinner ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook_f; subst hlook_f
      simp only [Val.update, Option.some.injEq] at hupd_f; subst hupd_f
      left
      exact ⟨.here, _, _, rfl, (fun _ _ h => nomatch h),
        Hole.ValHole.not_endsWithLoanShr_here, (fun h => False.elim (h rfl)), rfl,
        .loanShr_fresh (.right τ hinner)⟩
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_f
      rw [Val.update_prepend_eq] at hupd_f
      simp only [Option.map_eq_some_iff] at hupd_f
      obtain ⟨v_f₀', hupd_f₀, rfl⟩ := hupd_f
      have hnotStep_f' : ¬ Hole.ValHole.EndsWithLoanShr vh_f' :=
        fun h => hnotStep_f (Hole.ValHole.endsWithLoanShr_prepend .right h)
      rcases ih hlook_f hnotStep_f' hupd_f₀ with
        ⟨vh_l', u_l, v₀', hlook_l', hnotLoan_l, hnotStep_l', _, hupd_l', hpart'⟩ |
        ⟨vh_l', ℓ_a, u_l, u_k, splits_u, pre, suf, hkept, hpart'⟩
      · left
        refine ⟨Hole.ValHole.prepend .right vh_l', u_l, .right v₀' τ,
          by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
          Hole.ValHole.not_endsWithLoanShr_prepend_of_ne hnotStep_l' (by decide),
          fun _ => Hole.ValHole.prepend_ne_here .right vh_l',
          Val.update_prepend_right hupd_l', .right τ hpart'⟩
      · right
        exact ⟨Hole.ValHole.prepend .right vh_l', ℓ_a, u_l, u_k, splits_u, pre, suf,
          .right τ hkept, .right τ hpart'⟩
  | pair ha hb hdisj iha ihb =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook_f; subst hlook_f
      simp only [Val.update, Option.some.injEq] at hupd_f; subst hupd_f
      left
      exact ⟨.here, _, _, rfl, (fun _ _ h => nomatch h),
        Hole.ValHole.not_endsWithLoanShr_here, (fun h => False.elim (h rfl)), rfl,
        .loanShr_fresh (.pair ha hb hdisj)⟩
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_f
      · rw [Val.update_prepend_eq] at hupd_f
        simp only [Option.map_eq_some_iff] at hupd_f
        obtain ⟨a_f', hupd_fa, rfl⟩ := hupd_f
        have hnotStep_f' : ¬ Hole.ValHole.EndsWithLoanShr vh_f' :=
          fun h => hnotStep_f (Hole.ValHole.endsWithLoanShr_prepend .fst h)
        rcases iha hlook_f hnotStep_f' hupd_fa with
          ⟨vh_l', u_l, a', hlook_l', hnotLoan_l, hnotStep_l', _, hupd_l', hpart_a'⟩ |
          ⟨vh_l', ℓ_a, u_l, u_k, splits_u, pre, suf, hkept, hpart_a'⟩
        · left
          refine ⟨Hole.ValHole.prepend .fst vh_l', u_l, .pair a' _,
            by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
            Hole.ValHole.not_endsWithLoanShr_prepend_of_ne hnotStep_l' (by decide),
            fun _ => Hole.ValHole.prepend_ne_here .fst vh_l',
            Val.update_prepend_fst hupd_l',
            .pair hpart_a' hb (by
              intro σ
              rw [Val.containsSym_update_loanShr hlook_f hupd_fa σ]
              exact hdisj σ)⟩
        · right
          refine ⟨Hole.ValHole.prepend .fst vh_l', ℓ_a, u_l, u_k, splits_u, pre, suf ++ _,
            .fst hkept hb hdisj, ?_⟩
          simpa [List.append_assoc] using SharedReborrowVal.pair hpart_a' hb (by
            intro σ
            rw [Val.containsSym_update_loanShr hlook_f hupd_fa σ]
            exact hdisj σ)
      · rw [Val.update_prepend_eq] at hupd_f
        simp only [Option.map_eq_some_iff] at hupd_f
        obtain ⟨b_f', hupd_fb, rfl⟩ := hupd_f
        have hnotStep_f' : ¬ Hole.ValHole.EndsWithLoanShr vh_f' :=
          fun h => hnotStep_f (Hole.ValHole.endsWithLoanShr_prepend .snd h)
        rcases ihb hlook_f hnotStep_f' hupd_fb with
          ⟨vh_l', u_l, b', hlook_l', hnotLoan_l, hnotStep_l', _, hupd_l', hpart_b'⟩ |
          ⟨vh_l', ℓ_a, u_l, u_k, splits_u, pre, suf, hkept, hpart_b'⟩
        · left
          refine ⟨Hole.ValHole.prepend .snd vh_l', u_l, .pair _ b',
            by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
            Hole.ValHole.not_endsWithLoanShr_prepend_of_ne hnotStep_l' (by decide),
            fun _ => Hole.ValHole.prepend_ne_here .snd vh_l',
            Val.update_prepend_snd hupd_l',
            .pair ha hpart_b' (by
              intro σ
              rw [Val.containsSym_update_loanShr hlook_f hupd_fb σ]
              exact hdisj σ)⟩
        · right
          refine ⟨Hole.ValHole.prepend .snd vh_l', ℓ_a, u_l, u_k, splits_u, _ ++ pre, suf,
            .snd ha hkept hdisj, ?_⟩
          simpa [List.append_assoc] using SharedReborrowVal.pair ha hpart_b' (by
            intro σ
            rw [Val.containsSym_update_loanShr hlook_f hupd_fb σ]
            exact hdisj σ)
  | loanShr_keep hinner ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook_f; subst hlook_f
      simp only [Val.update, Option.some.injEq] at hupd_f; subst hupd_f
      right
      exact ⟨.here, _, _, _, _, [], _, .here hinner, .loanShr_split_keep hinner⟩
    · rcases ih hlook_f hnotStep_f hupd_f with
        ⟨vh_l', u_l, v₀', hlook_l', hnotLoan_l, hnotStep_l', hne_here_l', hupd_l', hpart'⟩ |
        ⟨vh_l', ℓ_a, u_l, u_k, splits_u, pre, suf, hkept, hpart'⟩
      · have hne_l' : vh_l' ≠ .here := hne_here_l' (Hole.ValHole.prepend_ne_here δ₀ vh_f')
        left
        refine ⟨Hole.ValHole.prepend .loanShr vh_l', u_l, .loanShr _ v₀',
          by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
          Hole.ValHole.not_endsWithLoanShr_prepend_loanShr_of_ne_here hnotStep_l' hne_l',
          fun _ => Hole.ValHole.prepend_ne_here .loanShr vh_l',
          Val.update_prepend_loanShr hupd_l', .loanShr_keep hpart'⟩
      · right
        exact ⟨Hole.ValHole.prepend .loanShr vh_l', ℓ_a, u_l, u_k, splits_u, pre, suf,
          .loanShr_keep hkept, .loanShr_keep hpart'⟩
  | loanShr_fresh hinner ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook_f
      exact False.elim (hnotLoan_f _ _ hlook_f.symm)
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_f
      rw [Val.update_prepend_eq] at hupd_f
      simp only [Option.map_eq_some_iff] at hupd_f
      obtain ⟨v_f₀', hupd_f₀, rfl⟩ := hupd_f
      have hne_here_f : vh_f' ≠ .here := fun hEq => by
        subst hEq; exact hnotStep_f ⟨.here, rfl⟩
      have hnotStep_f' : ¬ Hole.ValHole.EndsWithLoanShr vh_f' :=
        fun h => hnotStep_f (Hole.ValHole.endsWithLoanShr_prepend .loanShr h)
      rcases ih hlook_f hnotStep_f' hupd_f₀ with
        ⟨vh_l', u_l, v₀', hlook_l', hnotLoan_l, hnotStep_l', hne_here_l', hupd_l', hpart'⟩ |
        ⟨vh_l', ℓ_a, u_l, u_k, splits_u, pre, suf, hkept, hpart'⟩
      · left
        refine ⟨Hole.ValHole.prepend .loanShr vh_l', u_l, .loanShr _ v₀',
          by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
          Hole.ValHole.not_endsWithLoanShr_prepend_loanShr_of_ne_here hnotStep_l' (hne_here_l' hne_here_f),
          fun _ => Hole.ValHole.prepend_ne_here .loanShr vh_l',
          Val.update_prepend_loanShr hupd_l', .loanShr_fresh hpart'⟩
      · right
        exact ⟨Hole.ValHole.prepend .loanShr vh_l', ℓ_a, u_l, u_k, splits_u, pre, suf,
          .loanShr_fresh hkept, .loanShr_fresh hpart'⟩
  | loanShr_split_keep hinner ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook_f
      exact False.elim (hnotLoan_f _ _ hlook_f.symm)
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_f
      rw [Val.update_prepend_eq] at hupd_f
      simp only [Option.map_eq_some_iff] at hupd_f
      obtain ⟨v_f₀', hupd_f₀, rfl⟩ := hupd_f
      have hne_here_f : vh_f' ≠ .here := fun hEq => by
        subst hEq; exact hnotStep_f ⟨.here, rfl⟩
      have hnotStep_f' : ¬ Hole.ValHole.EndsWithLoanShr vh_f' :=
        fun h => hnotStep_f (Hole.ValHole.endsWithLoanShr_prepend .loanShr h)
      rcases ih hlook_f hnotStep_f' hupd_f₀ with
        ⟨vh_l', u_l, v₀', hlook_l', hnotLoan_l, hnotStep_l', hne_here_l', hupd_l', hpart'⟩ |
        ⟨vh_l', ℓ_a, u_l, u_k, splits_u, pre, suf, hkept, hpart'⟩
      · left
        refine ⟨Hole.ValHole.prepend .loanShr vh_l', u_l, .loanShr _ v₀',
          by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
          Hole.ValHole.not_endsWithLoanShr_prepend_loanShr_of_ne_here hnotStep_l' (hne_here_l' hne_here_f),
          fun _ => Hole.ValHole.prepend_ne_here .loanShr vh_l',
          Val.update_prepend_loanShr hupd_l', .loanShr_split_keep hpart'⟩
      · right
        exact ⟨Hole.ValHole.prepend .loanShr vh_l', ℓ_a, u_l, u_k, splits_u,
          (_, _) :: pre, suf, .loanShr_split_keep hkept, .loanShr_split_keep hpart'⟩
  | loanShr_split_fresh hinner ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh_f', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook_f
      exact False.elim (hnotLoan_f _ _ hlook_f.symm)
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook_f
      rw [Val.update_prepend_eq] at hupd_f
      simp only [Option.map_eq_some_iff] at hupd_f
      obtain ⟨v_f₀', hupd_f₀, rfl⟩ := hupd_f
      have hne_here_f : vh_f' ≠ .here := fun hEq => by
        subst hEq; exact hnotStep_f ⟨.here, rfl⟩
      have hnotStep_f' : ¬ Hole.ValHole.EndsWithLoanShr vh_f' :=
        fun h => hnotStep_f (Hole.ValHole.endsWithLoanShr_prepend .loanShr h)
      rcases ih hlook_f hnotStep_f' hupd_f₀ with
        ⟨vh_l', u_l, v₀', hlook_l', hnotLoan_l, hnotStep_l', hne_here_l', hupd_l', hpart'⟩ |
        ⟨vh_l', ℓ_a, u_l, u_k, splits_u, pre, suf, hkept, hpart'⟩
      · left
        refine ⟨Hole.ValHole.prepend .loanShr vh_l', u_l, .loanShr _ v₀',
          by simpa [Val.lookup_prepend_eq] using hlook_l', hnotLoan_l,
          Hole.ValHole.not_endsWithLoanShr_prepend_loanShr_of_ne_here hnotStep_l' (hne_here_l' hne_here_f),
          fun _ => Hole.ValHole.prepend_ne_here .loanShr vh_l',
          Val.update_prepend_loanShr hupd_l', .loanShr_split_fresh hpart'⟩
      · right
        exact ⟨Hole.ValHole.prepend .loanShr vh_l', ℓ_a, u_l, u_k, splits_u,
          (_, _) :: pre, suf, .loanShr_split_fresh hkept, .loanShr_split_fresh hpart'⟩

/-! ## 3. Bookkeeping & Invariant Transfer Lemmas -/

/-! ### `splits` Membership and Disjointness from `allLoansShr` -/

/-- Every split pair `(ℓ_a, ℓ_r) ∈ splits` in `SharedReborrowVal Ω v v_k v_f splits`
    has `ℓ_a ∈ v.allLoansShr`. -/
theorem SharedReborrowVal.fst_mem_allLoansShr {Ω : State}
    {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω v v_k v_f splits)
    {p : Loan × Loan} (hp : p ∈ splits) :
    p.1 ∈ v.allLoansShr := by
  induction hpart with
  | lit _ | borrowShr _ | sym _ _ _ _ => cases hp
  | left _ _ ih | right _ _ ih => exact ih hp
  | pair _ _ _ iha ihb =>
    simp only [Val.allLoansShr, List.mem_append]
    rcases List.mem_append.mp hp with hpa | hpb
    · exact Or.inl (iha hpa)
    · exact Or.inr (ihb hpb)
  | loanShr_keep _ ih | loanShr_fresh _ ih =>
    exact List.mem_cons_of_mem _ (ih hp)
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    rcases List.mem_cons.mp hp with rfl | hrest
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hrest)

/-- At a `SharedReborrowKeptLoanAt` focus, `ℓ_a` is not in `splits.map Prod.fst` when `v.allLoansShr.Nodup`
    (because `ℓ_a` is consumed by `loanShr_keep` rather than `loanShr_split_*`). -/
theorem SharedReborrowKeptLoanAt.not_mem_splits_fst {Ω : State} {ℓ_a : Loan}
    {vh_l vh_f : ValHole} {v v_k v_f u_l u_k u_f : Val}
    {splits splits_u pre suf : List (Loan × Loan)}
    (hfocus : SharedReborrowKeptLoanAt Ω ℓ_a vh_l vh_f v v_k v_f splits u_l u_k u_f splits_u pre suf)
    (hnodup : v.allLoansShr.Nodup) :
    ℓ_a ∉ splits.map Prod.fst ∧ ℓ_a ∈ v.allLoansShr := by
  induction hfocus with
  | here hinner =>
    simp only [Val.allLoansShr, List.nodup_cons] at hnodup
    refine ⟨?_, List.mem_cons_self⟩
    intro hmem
    obtain ⟨p, hp, hfst⟩ := List.mem_map.mp hmem
    subst hfst
    exact hnodup.1 (hinner.fst_mem_allLoansShr hp)
  | left _ _ ih | right _ _ ih =>
    exact ih hnodup
  | fst hfocus_a hb _ ih =>
    simp only [Val.allLoansShr, List.nodup_append] at hnodup
    obtain ⟨hnot_a, hmem_a⟩ := ih hnodup.1
    refine ⟨?_, List.mem_append_left _ hmem_a⟩
    simp only [List.map_append, List.mem_append, not_or]
    refine ⟨hnot_a, ?_⟩
    intro hmem_b
    obtain ⟨p, hp, hfst⟩ := List.mem_map.mp hmem_b
    subst hfst
    exact hnodup.2.2 p.1 hmem_a p.1 (hb.fst_mem_allLoansShr hp) rfl
  | snd ha hfocus_b _ ih =>
    simp only [Val.allLoansShr, List.nodup_append] at hnodup
    obtain ⟨hnot_b, hmem_b⟩ := ih hnodup.2.1
    refine ⟨?_, List.mem_append_right _ hmem_b⟩
    simp only [List.map_append, List.mem_append, not_or]
    refine ⟨?_, hnot_b⟩
    intro hmem_a
    obtain ⟨p, hp, hfst⟩ := List.mem_map.mp hmem_a
    subst hfst
    exact hnodup.2.2 p.1 (ha.fst_mem_allLoansShr hp) p.1 hmem_b rfl
  | loanShr_keep _ ih | loanShr_fresh _ ih =>
    simp only [Val.allLoansShr, List.nodup_cons] at hnodup
    obtain ⟨hnot, hmem⟩ := ih hnodup.2
    exact ⟨hnot, List.mem_cons_of_mem _ hmem⟩
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    simp only [Val.allLoansShr, List.nodup_cons] at hnodup
    obtain ⟨hnot, hmem⟩ := ih hnodup.2
    refine ⟨?_, List.mem_cons_of_mem _ hmem⟩
    simp only [List.map_cons, List.mem_cons, not_or]
    exact ⟨fun hEq => hnodup.1 (hEq ▸ hmem), hnot⟩

/-- At a `SharedReborrowFreshLoanAt` focus, `ℓ_a` is not in `splits.map Prod.fst` when `v.allLoansShr.Nodup`
    (because `ℓ_a` is consumed by `loanShr_fresh` rather than `loanShr_split_*`). -/
theorem SharedReborrowFreshLoanAt.not_mem_splits_fst {Ω : State} {ℓ_a : Loan}
    {vh_l vh_k : ValHole} {v v_k v_f u_l u_k u_f : Val}
    {splits splits_u pre suf : List (Loan × Loan)}
    (hfocus : SharedReborrowFreshLoanAt Ω ℓ_a vh_l vh_k v v_k v_f splits u_l u_k u_f splits_u pre suf)
    (hnodup : v.allLoansShr.Nodup) :
    ℓ_a ∉ splits.map Prod.fst ∧ ℓ_a ∈ v.allLoansShr := by
  induction hfocus with
  | here hinner =>
    simp only [Val.allLoansShr, List.nodup_cons] at hnodup
    refine ⟨?_, List.mem_cons_self⟩
    intro hmem
    obtain ⟨p, hp, hfst⟩ := List.mem_map.mp hmem
    subst hfst
    exact hnodup.1 (hinner.fst_mem_allLoansShr hp)
  | left _ _ ih | right _ _ ih =>
    exact ih hnodup
  | fst hfocus_a hb _ ih =>
    simp only [Val.allLoansShr, List.nodup_append] at hnodup
    obtain ⟨hnot_a, hmem_a⟩ := ih hnodup.1
    refine ⟨?_, List.mem_append_left _ hmem_a⟩
    simp only [List.map_append, List.mem_append, not_or]
    refine ⟨hnot_a, ?_⟩
    intro hmem_b
    obtain ⟨p, hp, hfst⟩ := List.mem_map.mp hmem_b
    subst hfst
    exact hnodup.2.2 p.1 hmem_a p.1 (hb.fst_mem_allLoansShr hp) rfl
  | snd ha hfocus_b _ ih =>
    simp only [Val.allLoansShr, List.nodup_append] at hnodup
    obtain ⟨hnot_b, hmem_b⟩ := ih hnodup.2.1
    refine ⟨?_, List.mem_append_right _ hmem_b⟩
    simp only [List.map_append, List.mem_append, not_or]
    refine ⟨?_, hnot_b⟩
    intro hmem_a
    obtain ⟨p, hp, hfst⟩ := List.mem_map.mp hmem_a
    subst hfst
    exact hnodup.2.2 p.1 (ha.fst_mem_allLoansShr hp) p.1 hmem_b rfl
  | loanShr_keep _ ih | loanShr_fresh _ ih =>
    simp only [Val.allLoansShr, List.nodup_cons] at hnodup
    obtain ⟨hnot, hmem⟩ := ih hnodup.2
    exact ⟨hnot, List.mem_cons_of_mem _ hmem⟩
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    simp only [Val.allLoansShr, List.nodup_cons] at hnodup
    obtain ⟨hnot, hmem⟩ := ih hnodup.2
    refine ⟨?_, List.mem_cons_of_mem _ hmem⟩
    simp only [List.map_cons, List.mem_cons, not_or]
    exact ⟨fun hEq => hnodup.1 (hEq ▸ hmem), hnot⟩

/-! ### `huniqInner` Preservation Under Fresh-Loan Wrapping -/

theorem Val.containsLoan_false_of_lookup_freshLoan {Ω : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some v) (hfresh : Ω.FreshLoan ℓ) :
    v.containsLoan ℓ = Bool.false := by
  induction h generalizing v with
  | id i =>
    rcases Bool.eq_false_or_eq_true (v.containsLoan ℓ) with ht | hf
    · exfalso; exact hfresh (Or.inl ⟨i, v, hlook, ht⟩)
    · exact hf
  | abs id₀ idx =>
    simp only [State.lookup] at hlook
    cases hfind : Ω.findAbs? id₀ with
    | none => simp [hfind] at hlook
    | some A =>
      simp only [hfind] at hlook
      rcases Bool.eq_false_or_eq_true (v.containsLoan ℓ) with ht | hf
      · exfalso
        refine hfresh (Or.inr ⟨A, List.mem_of_find?_eq_some hfind, ?_⟩)
        simp only [RegionAbs.containsLoan, List.any_eq_true]
        exact ⟨v, List.mem_of_getElem? hlook, ht⟩
      · exact hf
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;>
      (split at hlook <;> try contradiction) <;>
      cases hlook <;> have hp := ih ‹_› <;> simp_all [Val.containsLoan]

/-- Updating any hole `h` in `Ω` with a value `w` that does not contain `ℓ` preserves `FreshLoan ℓ`. -/
theorem State.FreshLoan.of_update {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) (hupd : Ω.update h w = some Ω')
    (hw : w.containsLoan ℓ = Bool.false) :
    Ω'.FreshLoan ℓ := by
  induction h generalizing w Ω' with
  | id i =>
    simp [State.update] at hupd; subst hupd
    rintro (⟨id', v', hget, hcon⟩ | ⟨A, hA, hcon⟩)
    · simp only [State.set_apply] at hget
      split at hget
      · cases hget; rw [hw] at hcon; contradiction
      · exact hfresh (Or.inl ⟨id', v', hget, hcon⟩)
    · exact hfresh (Or.inr ⟨A, hA, hcon⟩)
  | abs id₀ idx =>
    simp only [State.update] at hupd
    cases hfind : Ω.findAbs? id₀ with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      cases hupd
      rintro (⟨id', v', hget, hcon⟩ | ⟨B', hB', hcon⟩)
      · exact hfresh (Or.inl ⟨id', v', hget, hcon⟩)
      · simp only [State.updateAbsVals, List.mem_map] at hB'
        obtain ⟨B, hB, rfl⟩ := hB'
        by_cases hEq : B.absId == id₀
        · simp only [hEq, ↓reduceIte, RegionAbs.containsLoan, List.any_eq_true] at hcon
          obtain ⟨u, hu, hucon⟩ := hcon
          rcases List.mem_or_eq_of_mem_set hu with huA | rfl
          · refine hfresh (Or.inr ⟨A, List.mem_of_find?_eq_some hfind, ?_⟩)
            simp only [RegionAbs.containsLoan, List.any_eq_true]
            exact ⟨u, huA, hucon⟩
          · rw [hw] at hucon; contradiction
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hcon
          exact hfresh (Or.inr ⟨B, hB, hcon⟩)
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsLoan_false_of_lookup_freshLoan hpair hfresh
      simp only [Val.containsLoan, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsLoan, hw, hp.2])
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsLoan_false_of_lookup_freshLoan hpair hfresh
      simp only [Val.containsLoan, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsLoan, hp.1, hw])
    · split at hupd <;> try contradiction
      exact ih hupd hw
    · split at hupd <;> try contradiction
      exact ih hupd hw
    · split at hupd <;> try contradiction
      rename_i ℓ' v₀ hbor
      have hp := Val.containsLoan_false_of_lookup_freshLoan hbor hfresh
      simp only [Val.containsLoan, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsLoan, hp.1, hw])
    · split at hupd <;> try contradiction
      rename_i ℓ' v₀ hloan
      have hp := Val.containsLoan_false_of_lookup_freshLoan hloan hfresh
      simp only [Val.containsLoan, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsLoan, hp.1, hw])

theorem State.FreshLoan.not_containsLoanShr {Ω : State} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) : ¬ Ω.containsLoanShr ℓ := by
  rintro (⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · exact hfresh (Or.inl ⟨id, v, hlook, Val.containsLoan_of_containsLoanShr hcon⟩)
  · simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hcon
    obtain ⟨v, hv, hcon_v⟩ := hcon
    refine hfresh (Or.inr ⟨A, hA, ?_⟩)
    simp only [RegionAbs.containsLoan, List.any_eq_true]
    exact ⟨v, hv, Val.containsLoan_of_containsLoanShr hcon_v⟩

theorem State.FreshLoan.not_containsLoanMut {Ω : State} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) : ¬ Ω.containsLoanMut ℓ := by
  rintro (⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · exact hfresh (Or.inl ⟨id, v, hlook, Val.containsLoan_of_containsLoanMut hcon⟩)
  · simp only [RegionAbs.containsLoanMut, List.any_eq_true] at hcon
    obtain ⟨v, hv, hcon_v⟩ := hcon
    refine hfresh (Or.inr ⟨A, hA, ?_⟩)
    simp only [RegionAbs.containsLoan, List.any_eq_true]
    exact ⟨v, hv, Val.containsLoan_of_containsLoanMut hcon_v⟩

theorem State.FreshLoan.not_containsBorrowMut {Ω : State} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) : ¬ Ω.containsBorrowMut ℓ := by
  rintro (⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · exact hfresh (Or.inl ⟨id, v, hlook, Val.containsLoan_of_containsBorrowMut hcon⟩)
  · simp only [RegionAbs.containsBorrowMut, List.any_eq_true] at hcon
    obtain ⟨v, hv, hcon_v⟩ := hcon
    refine hfresh (Or.inr ⟨A, hA, ?_⟩)
    simp only [RegionAbs.containsLoan, List.any_eq_true]
    exact ⟨v, hv, Val.containsLoan_of_containsBorrowMut hcon_v⟩

/-- Bookkeeping lemma: `huniqInner` transfers when `v` at `h_loan` is updated by wrapping a subvalue
    `u_l` at `vh_l` in `.loanShr ℓ u_l` for a loan `ℓ` fresh in `Ω_l`. -/
theorem State.huniqInner_of_wrap {Ω_l Ω_l' : State} {h_loan : Hole} {ℓ₀ ℓ : Loan}
    {v v' u_l : Val} {vh_l : ValHole}
    (hlook_v : v.lookup vh_l = some u_l)
    (hupd_v : v.update vh_l (.loanShr ℓ u_l) = some v')
    (hupd_loan : Ω_l.update h_loan (.loanShr ℓ₀ v') = some Ω_l')
    (hfresh : Ω_l.FreshLoan ℓ)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ') :
    ∀ Ω_c, Ω_l'.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v'.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ' := by
  intro Ω_c hupd_c' ℓ' hmem'
  have hupd_c : Ω_l.update h_loan (.lit .unit) = some Ω_c := by
    rwa [State.update_idem hupd_loan] at hupd_c'
  have hmem : ℓ' ∈ ℓ :: v.allLoansShr :=
    (Val.allLoansShr_update_loanShr_perm hlook_v hupd_v).subset hmem'
  rcases List.mem_cons.mp hmem with rfl | hmem_v
  · have hfresh_c := hfresh.of_update hupd_c rfl
    exact ⟨hfresh_c.not_containsLoanShr, hfresh_c.not_containsLoanMut, hfresh_c.not_containsBorrowMut⟩
  · exact huniqInner Ω_c hupd_c ℓ' hmem_v

/-- Any loan `ℓ` with `Ω_l.FreshLoan ℓ` is not in `v.allLoansShr` when `Ω_l.lookup h_loan = some (.loanShr ℓ₀ v)`. -/
theorem State.FreshLoan.not_mem_allLoansShr_of_lookup {Ω_l : State} {h_loan : Hole} {ℓ₀ ℓ : Loan} {v : Val}
    (hfresh : Ω_l.FreshLoan ℓ) (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v)) :
    ℓ ∉ v.allLoansShr := by
  intro hmem
  have hcon_v : v.containsLoan ℓ = Bool.true := Val.containsLoan_true_of_mem_allLoansShr hmem
  have hcon_loan : (Val.loanShr ℓ₀ v).containsLoan ℓ = Bool.true := by
    simp [Val.containsLoan, hcon_v]
  have hfalse := Val.containsLoan_false_of_lookup_freshLoan hlook hfresh
  rw [hfalse] at hcon_loan
  cases hcon_loan

/-! ### `splits'` Permutation and `RewriteBorrowShrList` Insertion Lemmas -/

theorem splits_insert_perm {pre suf : List (Loan × Loan)} (p : Loan × Loan) :
    (pre ++ p :: suf).Perm (p :: (pre ++ suf)) :=
  List.perm_middle

theorem hfreshSplits_of_insert {Ω_l : State} {splits pre suf : List (Loan × Loan)} {ℓ_a ℓ_r : Loan}
    (heq : splits = pre ++ suf)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hfresh_r : Ω_l.FreshLoan ℓ_r) :
    ∀ p ∈ pre ++ (ℓ_a, ℓ_r) :: suf, Ω_l.FreshLoan p.2 := by
  intro p hp
  have hp' : p ∈ (ℓ_a, ℓ_r) :: splits := by
    rw [heq]
    exact (splits_insert_perm (ℓ_a, ℓ_r)).subset hp
  rcases List.mem_cons.mp hp' with rfl | hmem
  · exact hfresh_r
  · exact hfreshSplits p hmem

theorem hneSplits_of_insert {splits pre suf : List (Loan × Loan)} {ℓ_a ℓ_r ℓ₁ : Loan}
    (heq : splits = pre ++ suf)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hne_r : ℓ_r ≠ ℓ₁) :
    ∀ p ∈ pre ++ (ℓ_a, ℓ_r) :: suf, p.2 ≠ ℓ₁ := by
  intro p hp
  have hp' : p ∈ (ℓ_a, ℓ_r) :: splits := by
    rw [heq]
    exact (splits_insert_perm (ℓ_a, ℓ_r)).subset hp
  rcases List.mem_cons.mp hp' with rfl | hmem
  · exact hne_r
  · exact hneSplits p hmem

theorem hnodupSplits_of_insert {splits pre suf : List (Loan × Loan)} {ℓ_a ℓ_r : Loan}
    (heq : splits = pre ++ suf)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hnotMem : ℓ_r ∉ splits.map Prod.snd) :
    ((pre ++ (ℓ_a, ℓ_r) :: suf).map Prod.snd).Nodup := by
  have hperm : ((pre ++ (ℓ_a, ℓ_r) :: suf).map Prod.snd).Perm (ℓ_r :: splits.map Prod.snd) := by
    rw [heq]
    exact (splits_insert_perm (ℓ_a, ℓ_r)).map Prod.snd
  exact hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hnotMem, hnodupSplits⟩)

theorem State.uniqueAbsAt_iff_of_update {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') (a : AbsId) :
    Ω.UniqueAbsAt a ↔ Ω'.UniqueAbsAt a := by
  induction h generalizing Ω w Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd; subst hupd; exact Iff.rfl
  | abs absId idx =>
    simp only [State.update] at hupd
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd <;> simp only [Option.some.injEq, reduceCtorEq] at hupd
      subst hupd
      exact (State.uniqueAbsAt_updateAbsVals Ω absId _ a).symm
  | step h δ ih =>
    cases δ <;> simp only [State.update] at hupd
    all_goals
      split at hupd <;> try contradiction
      exact ih hupd

/-- Two single-step shared-borrow rewrites `h₁ : borrow^s ℓ₀ ↦ borrow^s ℓ₁` and
    `h₂ : borrow^s ℓ₂ ↦ borrow^s ℓ₃` commute when `ℓ₁ ≠ ℓ₂` and `ℓ₀ ≠ ℓ₃`. -/
theorem RewriteBorrowShr.step_comm_of_ne {ℓ₀ ℓ₁ ℓ₂ ℓ₃ : Loan} {Ω₀ Ω₁ Ω₂ : State} {h₁ h₂ : Hole}
    {τ₁ τ₂ : Ty}
    (hne₁₂ : ℓ₁ ≠ ℓ₂) (_hne₀₃ : ℓ₀ ≠ ℓ₃)
    (hlook₁ : Ω₀.lookup h₁ = some (.borrowShr ℓ₀ τ₁))
    (hupd₁ : Ω₀.update h₁ (.borrowShr ℓ₁ τ₁) = some Ω₁)
    (huniq₁ : h₁.UniqueAbsIn Ω₀)
    (hlook₂ : Ω₁.lookup h₂ = some (.borrowShr ℓ₂ τ₂))
    (hupd₂ : Ω₁.update h₂ (.borrowShr ℓ₃ τ₂) = some Ω₂)
    (huniq₂ : h₂.UniqueAbsIn Ω₁) :
    ∃ Ω₁',
      Ω₀.lookup h₂ = some (.borrowShr ℓ₂ τ₂) ∧
      Ω₀.update h₂ (.borrowShr ℓ₃ τ₂) = some Ω₁' ∧
      h₂.UniqueAbsIn Ω₀ ∧
      Ω₁'.lookup h₁ = some (.borrowShr ℓ₀ τ₁) ∧
      Ω₁'.update h₁ (.borrowShr ℓ₁ τ₁) = some Ω₂ ∧
      h₁.UniqueAbsIn Ω₁' := by
  have hlook₁' : Ω₁.lookup h₁ = some (.borrowShr ℓ₁ τ₁) := State.lookup_of_update hupd₁
  have hdisj : h₁.Disjoint h₂ := by
    rcases Hole.trichotomy_of_lookup_isAtomic hlook₁' (Val.isAtomic_borrowShr ℓ₁) hlook₂ with ⟨vh, rfl⟩ | hdisj
    · rcases Hole.trichotomy_of_lookup_isAtomic hlook₂ (Val.isAtomic_borrowShr ℓ₂) hlook₁' with ⟨vh', hEq⟩ | hdisj'
      · have hEq_holes : h₂ = h₂.append vh := by
          apply Hole.isPrefixOf_antisymm
          · exact Hole.isPrefixOf_iff_append.mpr ⟨vh, rfl⟩
          · exact Hole.isPrefixOf_iff_append.mpr ⟨vh', hEq⟩
        rw [← hEq_holes, hlook₂] at hlook₁'
        injection hlook₁' with hVal
        injection hVal with hLoan _
        exact False.elim (hne₁₂ hLoan.symm)
      · exact hdisj'.symm
    · exact hdisj
  have hlook₂_0 : Ω₀.lookup h₂ = some (.borrowShr ℓ₂ τ₂) := by
    rw [← State.lookup_of_update_disjoint hdisj hupd₁, hlook₂]
  obtain ⟨Ω₁', hupd₂_0, _⟩ := State.update_lookup_self hlook₂_0 (.borrowShr ℓ₃ τ₂)
  obtain ⟨Ω₂', hupd₂_1, hupd₁_1'⟩ := State.update_comm_of_disjoint hdisj hupd₁ hupd₂_0
  rw [hupd₂] at hupd₂_1
  injection hupd₂_1 with hEqΩ
  subst hEqΩ
  have hlook₁_1' : Ω₁'.lookup h₁ = some (.borrowShr ℓ₀ τ₁) := by
    rw [State.lookup_of_update_disjoint hdisj.symm hupd₂_0, hlook₁]
  have huniq₂_0 : h₂.UniqueAbsIn Ω₀ := by
    unfold Hole.UniqueAbsIn at huniq₂ ⊢
    cases habs : h₂.absId? with
    | none => trivial
    | some a =>
      rw [habs] at huniq₂
      exact (State.uniqueAbsAt_iff_of_update hupd₁ a).mpr huniq₂
  exact ⟨Ω₁', hlook₂_0, hupd₂_0, huniq₂_0, hlook₁_1', hupd₁_1', huniq₁.of_update hupd₂_0⟩

/-- Commuting a single rewrite step past an arbitrary `RewriteBorrowShr` when loan IDs are distinct. -/
theorem RewriteBorrowShr.comm_single_step {ℓ₀ ℓ₁ ℓ₂ ℓ₃ : Loan} {Ω₀ Ω₁ Ω₂ : State} {h₁ : Hole}
    {τ₁ : Ty}
    (hne₁₂ : ℓ₁ ≠ ℓ₂) (hne₀₃ : ℓ₀ ≠ ℓ₃)
    (hlook₁ : Ω₀.lookup h₁ = some (.borrowShr ℓ₀ τ₁))
    (hupd₁ : Ω₀.update h₁ (.borrowShr ℓ₁ τ₁) = some Ω₁)
    (huniq₁ : h₁.UniqueAbsIn Ω₀)
    (hrew₂ : RewriteBorrowShr ℓ₂ ℓ₃ Ω₁ Ω₂) :
    ∃ Ω₁',
      RewriteBorrowShr ℓ₂ ℓ₃ Ω₀ Ω₁' ∧
      Ω₁'.lookup h₁ = some (.borrowShr ℓ₀ τ₁) ∧
      Ω₁'.update h₁ (.borrowShr ℓ₁ τ₁) = some Ω₂ ∧
      h₁.UniqueAbsIn Ω₁' := by
  induction hrew₂ with
  | refl =>
    exact ⟨Ω₀, .refl Ω₀, hlook₁, hupd₁, huniq₁⟩
  | step _ hlook₂ hupd₂ huniq₂ ih =>
    obtain ⟨Ω_mid, hrew_mid, hlook₁_mid, hupd₁_mid, huniq₁_mid⟩ := ih
    obtain ⟨Ω₁', hlook₂_mid, hupd₂_mid, huniq₂_mid, hlook₁', hupd₁', huniq₁'⟩ :=
      RewriteBorrowShr.step_comm_of_ne hne₁₂ hne₀₃ hlook₁_mid hupd₁_mid huniq₁_mid hlook₂ hupd₂ huniq₂
    exact ⟨Ω₁', .step hrew_mid hlook₂_mid hupd₂_mid huniq₂_mid, hlook₁', hupd₁', huniq₁'⟩

/-- Two `RewriteBorrowShr` chains `RewriteBorrowShr ℓ₀ ℓ₁` and `RewriteBorrowShr ℓ₂ ℓ₃` commute
    whenever `ℓ₁ ≠ ℓ₂` and `ℓ₀ ≠ ℓ₃`. -/
theorem RewriteBorrowShr.comm_of_ne {ℓ₀ ℓ₁ ℓ₂ ℓ₃ : Loan} {Ω₀ Ω₁ Ω₂ : State}
    (hne₁₂ : ℓ₁ ≠ ℓ₂) (hne₀₃ : ℓ₀ ≠ ℓ₃)
    (hrew₁ : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁)
    (hrew₂ : RewriteBorrowShr ℓ₂ ℓ₃ Ω₁ Ω₂) :
    ∃ Ω₁',
      RewriteBorrowShr ℓ₂ ℓ₃ Ω₀ Ω₁' ∧
      RewriteBorrowShr ℓ₀ ℓ₁ Ω₁' Ω₂ := by
  induction hrew₁ generalizing Ω₂ with
  | refl =>
    exact ⟨Ω₂, hrew₂, .refl Ω₂⟩
  | step _ hlook₁ hupd₁ huniq₁ ih =>
    obtain ⟨Ω_mid, hrew₂_mid, hlook₁_mid, hupd₁_mid, huniq₁_mid⟩ :=
      RewriteBorrowShr.comm_single_step hne₁₂ hne₀₃ hlook₁ hupd₁ huniq₁ hrew₂
    obtain ⟨Ω₁', hrew₂_0, hrew₁_mid⟩ := ih hrew₂_mid
    exact ⟨Ω₁', hrew₂_0, .step hrew₁_mid hlook₁_mid hupd₁_mid huniq₁_mid⟩

/-- Commuting a `RewriteBorrowShr ℓ_a ℓ_r` performed *before* `RewriteBorrowShrList pre` to the
    position right after `pre` (giving `RewriteBorrowShrList (pre ++ (ℓ_a, ℓ_r) :: suf)`). -/
theorem RewriteBorrowShrList.insert_of_step_before {pre suf : List (Loan × Loan)} {ℓ_a ℓ_r : Loan}
    {Ω₀ Ω₁ Ω₂ : State}
    (hstep : RewriteBorrowShr ℓ_a ℓ_r Ω₀ Ω₁)
    (hlist : RewriteBorrowShrList (pre ++ suf) Ω₁ Ω₂)
    (hne₁ : ∀ p ∈ pre, ℓ_r ≠ p.1)
    (hne₂ : ∀ p ∈ pre, ℓ_a ≠ p.2) :
    RewriteBorrowShrList (pre ++ (ℓ_a, ℓ_r) :: suf) Ω₀ Ω₂ := by
  induction pre generalizing Ω₀ Ω₁ with
  | nil =>
    exact .cons hstep hlist
  | cons p pre ih =>
    rcases p with ⟨ℓ₀, ℓ₁⟩
    cases hlist with
    | cons hp hrest =>
      obtain ⟨Ω₁', hp', hstep'⟩ :=
        RewriteBorrowShr.comm_of_ne (hne₁ (ℓ₀, ℓ₁) List.mem_cons_self) (hne₂ (ℓ₀, ℓ₁) List.mem_cons_self) hstep hp
      exact .cons hp' (ih hstep' hrest
        (fun q hq => hne₁ q (List.mem_cons_of_mem (ℓ₀, ℓ₁) hq))
        (fun q hq => hne₂ q (List.mem_cons_of_mem (ℓ₀, ℓ₁) hq)))

/-- Commuting a `RewriteBorrowShr ℓ_a ℓ_r` performed *after* `RewriteBorrowShrList (pre ++ suf)` to the
    position between `pre` and `suf` (giving `RewriteBorrowShrList (pre ++ (ℓ_a, ℓ_r) :: suf)`). -/
theorem RewriteBorrowShrList.insert_of_step_after {pre suf : List (Loan × Loan)} {ℓ_a ℓ_r : Loan}
    {Ω₀ Ω₁ Ω₂ : State}
    (hlist : RewriteBorrowShrList (pre ++ suf) Ω₀ Ω₁)
    (hstep : RewriteBorrowShr ℓ_a ℓ_r Ω₁ Ω₂)
    (hne₁ : ∀ p ∈ suf, p.2 ≠ ℓ_a)
    (hne₂ : ∀ p ∈ suf, p.1 ≠ ℓ_r) :
    RewriteBorrowShrList (pre ++ (ℓ_a, ℓ_r) :: suf) Ω₀ Ω₂ := by
  induction pre generalizing Ω₀ with
  | nil =>
    simp only [List.nil_append] at hlist ⊢
    induction suf generalizing Ω₀ with
    | nil =>
      cases hlist with
      | nil _ => exact .cons hstep (.nil Ω₂)
    | cons p suf ih_suf =>
      rcases p with ⟨ℓ₀, ℓ₁⟩
      cases hlist with
      | cons hp hrest =>
        have hrest' := ih_suf
          (fun q hq => hne₁ q (List.mem_cons_of_mem (ℓ₀, ℓ₁) hq))
          (fun q hq => hne₂ q (List.mem_cons_of_mem (ℓ₀, ℓ₁) hq))
          hrest
        cases hrest' with
        | cons hstep_mid hrest_suf =>
          obtain ⟨Ω_mid', hstep_first, hp'⟩ :=
            RewriteBorrowShr.comm_of_ne
              (hne₁ (ℓ₀, ℓ₁) List.mem_cons_self)
              (hne₂ (ℓ₀, ℓ₁) List.mem_cons_self)
              hp hstep_mid
          exact .cons hstep_first (.cons hp' hrest_suf)
  | cons p pre ih =>
    rcases p with ⟨ℓ₀, ℓ₁⟩
    cases hlist with
    | cons hp hrest =>
      exact .cons hp (ih hrest)

end LeanDev.LLBCSharp
