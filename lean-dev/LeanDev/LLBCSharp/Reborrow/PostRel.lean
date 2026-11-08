import LeanDev.LLBCSharp.Reborrow.Sync

namespace LeanDev.LLBCSharp

/-!
# Reborrow Post-Relation Helpers

Combines `SharedReborrowVal.wrap_or_split_kept_of_lookup_fresh` and the symmetric
`SharedReborrowVal.wrap_or_split_fresh_of_lookup_keep` with `StateRel.reborrowSharedBorrow`
and `StateRel.reborrowSharedLoan` (and `StateRel.toSymbolic` in the inner-symbolic keep-wrap case)
to establish the post-state relations for inside-fresh and inside-keep shared borrows.
-/

/-! ## 1. Plain-Value Reflection & `SharedReborrowVal.wrap_or_split_fresh_of_lookup_keep` -/

private theorem SharedReborrowVal.keep_wrap_of_isPlainVal_here {Ω : State} {v u v' : Val}
    {ℓ_r : Loan} (base : Nat)
    (hbase : Ω.maxSym < base)
    (hv : v.isPlainVal = Bool.true)
    (hlook : v.lookup .here = some u)
    (hupd : v.update .here (.loanShr ℓ_r u) = some v') :
    ∃ w_f_mid : Val,
      SharedReborrowVal Ω v' v' w_f_mid [] ∧
      w_f_mid.isPlainVal = Bool.true ∧
      w_f_mid.sizeof = v.sizeof ∧
      w_f_mid.ty = v.ty ∧
      (∀ σ : SymId, σ < base → w_f_mid.containsSym σ = Bool.false) := by
  simp only [Val.lookup, Option.some.injEq] at hlook
  simp only [Val.update, Option.some.injEq] at hupd
  subst hlook; subst hupd
  refine ⟨.sym base v.ty,
    .loanShr_keep (.sym hv (State.freshSym_of_maxSym_lt hbase) v.sizeof_ty.symm rfl),
    rfl, v.sizeof_ty, rfl, ?_⟩
  intro σ hlt; exact beq_false_of_ne (Nat.ne_of_lt hlt)

theorem SharedReborrowVal.keep_wrap_of_isPlainVal {Ω : State} {v u v' : Val}
    {vh : ValHole} {ℓ_r : Loan} (base : Nat)
    (hbase : Ω.maxSym < base)
    (hv : v.isPlainVal = Bool.true)
    (hlook : v.lookup vh = some u)
    (hupd : v.update vh (.loanShr ℓ_r u) = some v') :
    ∃ w_f_mid : Val,
      SharedReborrowVal Ω v' v' w_f_mid [] ∧
      w_f_mid.isPlainVal = Bool.true ∧
      w_f_mid.sizeof = v.sizeof ∧
      w_f_mid.ty = v.ty ∧
      (∀ σ : SymId, σ < base → w_f_mid.containsSym σ = Bool.false) := by
  induction v generalizing vh v' base with
  | lit l =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · exact SharedReborrowVal.keep_wrap_of_isPlainVal_here base hbase hv hlook hupd
    · cases δ₀ <;> simp [Val.lookup_prepend_eq] at hlook
  | sym σ₀ τ₀ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · exact SharedReborrowVal.keep_wrap_of_isPlainVal_here base hbase hv hlook hupd
    · cases δ₀ <;> simp [Val.lookup_prepend_eq] at hlook
  | left v₀ τ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · exact SharedReborrowVal.keep_wrap_of_isPlainVal_here base hbase hv hlook hupd
    · simp only [Val.isPlainVal] at hv
      cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook
      rw [Val.update_prepend_eq] at hupd
      simp only [Option.map_eq_some_iff] at hupd
      obtain ⟨v₀', hupd₀, rfl⟩ := hupd
      obtain ⟨w₀, hpart₀, hplain₀, hsz₀, hty₀, hno₀⟩ := ih base hbase hv hlook hupd₀
      exact ⟨.left w₀ τ, .left τ hpart₀, hplain₀,
        by simp [Val.sizeof, hsz₀], by simp [Val.ty, hty₀], hno₀⟩
  | right v₀ τ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · exact SharedReborrowVal.keep_wrap_of_isPlainVal_here base hbase hv hlook hupd
    · simp only [Val.isPlainVal] at hv
      cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook
      rw [Val.update_prepend_eq] at hupd
      simp only [Option.map_eq_some_iff] at hupd
      obtain ⟨v₀', hupd₀, rfl⟩ := hupd
      obtain ⟨w₀, hpart₀, hplain₀, hsz₀, hty₀, hno₀⟩ := ih base hbase hv hlook hupd₀
      exact ⟨.right w₀ τ, .right τ hpart₀, hplain₀,
        by simp [Val.sizeof, hsz₀], by simp [Val.ty, hty₀], hno₀⟩
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · exact SharedReborrowVal.keep_wrap_of_isPlainVal_here base hbase hv hlook hupd
    · simp only [Val.isPlainVal, Bool.and_eq_true] at hv
      cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook
      · rw [Val.update_prepend_eq] at hupd
        simp only [Option.map_eq_some_iff] at hupd
        obtain ⟨a', hupd_a, rfl⟩ := hupd
        obtain ⟨w_a, hpart_a, hplain_a, hsz_a, hty_a, hno_a⟩ :=
          iha (base + 1) (Nat.lt_succ_of_lt hbase) hv.1 hlook hupd_a
        have hb_part : SharedReborrowVal Ω b b (.sym base b.ty) [] :=
          .sym hv.2 (State.freshSym_of_maxSym_lt hbase) b.sizeof_ty.symm rfl
        refine ⟨.pair w_a (.sym base b.ty), .pair hpart_a hb_part ?_, ?_, ?_, ?_, ?_⟩
        · intro σ
          by_cases hEq : σ = base
          · rw [hEq]; exact Or.inl (hno_a base (Nat.lt_succ_self base))
          · exact Or.inr (beq_false_of_ne hEq)
        · simp [Val.isPlainVal, hplain_a]
        · simp [Val.sizeof, hsz_a, b.sizeof_ty]
        · simp [Val.ty, hty_a]
        · intro σ hlt
          simp [Val.containsSym, hno_a σ (Nat.lt_succ_of_lt hlt), beq_false_of_ne (Nat.ne_of_lt hlt)]
      · rw [Val.update_prepend_eq] at hupd
        simp only [Option.map_eq_some_iff] at hupd
        obtain ⟨b', hupd_b, rfl⟩ := hupd
        obtain ⟨w_b, hpart_b, hplain_b, hsz_b, hty_b, hno_b⟩ :=
          ihb (base + 1) (Nat.lt_succ_of_lt hbase) hv.2 hlook hupd_b
        have ha_part : SharedReborrowVal Ω a a (.sym base a.ty) [] :=
          .sym hv.1 (State.freshSym_of_maxSym_lt hbase) a.sizeof_ty.symm rfl
        refine ⟨.pair (.sym base a.ty) w_b, .pair ha_part hpart_b ?_, ?_, ?_, ?_, ?_⟩
        · intro σ
          by_cases hEq : σ = base
          · rw [hEq]; exact Or.inr (hno_b base (Nat.lt_succ_self base))
          · exact Or.inl (beq_false_of_ne hEq)
        · simp [Val.isPlainVal, hplain_b]
        · simp [Val.sizeof, hsz_b, a.sizeof_ty]
        · simp [Val.ty, hty_b]
        · intro σ hlt
          simp [Val.containsSym, hno_b σ (Nat.lt_succ_of_lt hlt), beq_false_of_ne (Nat.ne_of_lt hlt)]
  | bot _ | borrowShr _ | borrowMut _ _ | borrowRes _
  | loanShr _ _ | loanMut _ _ | ignored _ =>
    simp [Val.isPlainVal] at hv

theorem Val.containsSym_false_of_update_sym {u w_sym u' : Val} {vh : ValHole} {σ₀ σ : SymId} {τ : Ty}
    (hlook : u.lookup vh = some w_sym)
    (hupd : u.update vh (.sym σ₀ τ) = some u')
    (hw : w_sym.containsSym σ = Bool.false)
    (hfalse : u'.containsSym σ = Bool.false) :
    u.containsSym σ = Bool.false := by
  induction u generalizing vh u' with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hw
    · cases δ₀ <;> simp [Val.lookup_prepend_eq] at hlook
  | left v₀ τ₁ ih | right v₀ τ₁ ih | borrowMut _ v₀ ih | loanShr _ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hw
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook
      rw [Val.update_prepend_eq] at hupd
      obtain ⟨v₀', hv₀', rfl⟩ := Option.map_eq_some_iff.mp hupd
      exact ih hlook hv₀' hfalse
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hw
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook
      · rw [Val.update_prepend_eq] at hupd
        obtain ⟨a', ha', rfl⟩ := Option.map_eq_some_iff.mp hupd
        simp only [Val.containsSym, Bool.or_eq_false_iff] at hfalse ⊢
        exact ⟨iha hlook ha' hfalse.1, hfalse.2⟩
      · rw [Val.update_prepend_eq] at hupd
        obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hupd
        simp only [Val.containsSym, Bool.or_eq_false_iff] at hfalse ⊢
        exact ⟨hfalse.1, ihb hlook hb' hfalse.2⟩

theorem Val.containsSym_true_of_update_sym {u w_sym u' : Val} {vh : ValHole} {σ₀ : SymId} {τ : Ty}
    (hlook : u.lookup vh = some w_sym)
    (hupd : u.update vh (.sym σ₀ τ) = some u') :
    u'.containsSym σ₀ = Bool.true := by
  induction u generalizing vh u' with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd
      simp [Val.containsSym]
    · cases δ₀ <;> simp [Val.lookup_prepend_eq] at hlook
  | left v₀ τ₁ ih | right v₀ τ₁ ih | borrowMut _ v₀ ih | loanShr _ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd
      simp [Val.containsSym]
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook
      rw [Val.update_prepend_eq] at hupd
      obtain ⟨v₀', hv₀', rfl⟩ := Option.map_eq_some_iff.mp hupd
      simpa [Val.containsSym] using ih hlook hv₀'
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hupd; subst hupd
      simp [Val.containsSym]
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook
      · rw [Val.update_prepend_eq] at hupd
        obtain ⟨a', ha', rfl⟩ := Option.map_eq_some_iff.mp hupd
        simp [Val.containsSym, iha hlook ha']
      · rw [Val.update_prepend_eq] at hupd
        obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hupd
        simp [Val.containsSym, ihb hlook hb']

/-- **Combined Wrap-or-Split Closure on `v_k` (`SharedReborrowVal.wrap_or_split_fresh_of_lookup_keep`)**:
    Given `SharedReborrowVal Ω v v_k v_f splits` and a lookup `v_k.lookup vh_k = some u_k` where
    `u_k` is not a `.loanShr` and `vh_k` does not end with `.loanShr`, updating `v_k` at `vh_k`
    with `.loanShr ℓ_r u_k` (`v_k.update vh_k (.loanShr ℓ_r u_k) = some v'_k`) satisfies ONE of:
    1. **Direct Wrap case**: There exist `vh_l`, `u_l`, `v'` such that `v.lookup vh_l = some u_l`,
       `u_l` is not a `.loanShr`, `vh_l` does not end with `.loanShr`,
       `v.update vh_l (.loanShr ℓ_r u_l) = some v'`, and `SharedReborrowVal Ω v' v'_k v_f splits`.
    2. **Sym Wrap case**: `vh_k` stepped strictly inside a plain value that was coarsened to
       `.sym σ τ` at `vh_f_sym` in `v_f`; wrapping `u_l` at `vh_l` in `v` gives `v'` and an
       intermediate `v_f_mid` (with plain `w_sym` at `vh_f_sym`) satisfying
       `SharedReborrowVal Ω v' v'_k v_f_mid splits` and `v_f_mid.update vh_f_sym (.sym σ τ) = some v_f`.
    3. **Split-fresh case**: There exist `vh_l`, `ℓ_a`, `u_l`, `u_f`, `splits_u`, `pre`, `suf`
       such that `SharedReborrowFreshLoanAt Ω ℓ_a vh_l vh_k v v_k v_f splits u_l u_k u_f splits_u pre suf`
       and `SharedReborrowVal Ω v v'_k v_f (pre ++ (ℓ_a, ℓ_r) :: suf)` with `v` and `v_f` **unchanged**. -/
theorem SharedReborrowVal.wrap_or_split_fresh_of_lookup_keep {Ω : State}
    {v v_k v_f u_k v'_k : Val} {splits : List (Loan × Loan)} {vh_k : ValHole} {ℓ_r : Loan}
    (hpart : SharedReborrowVal Ω v v_k v_f splits)
    (hlook_k : v_k.lookup vh_k = some u_k)
    (hnotLoan_k : ∀ ℓ w, u_k ≠ .loanShr ℓ w)
    (hnotStep_k : ¬ Hole.ValHole.EndsWithLoanShr vh_k)
    (hupd_k : v_k.update vh_k (.loanShr ℓ_r u_k) = some v'_k) :
    (∃ vh_l u_l v',
      v.lookup vh_l = some u_l ∧
      (∀ ℓ w, u_l ≠ .loanShr ℓ w) ∧
      ¬ Hole.ValHole.EndsWithLoanShr vh_l ∧
      (vh_k ≠ .here → vh_l ≠ .here) ∧
      v.update vh_l (.loanShr ℓ_r u_l) = some v' ∧
      SharedReborrowVal Ω v' v'_k v_f splits) ∨
    (∃ vh_l u_l v' vh_f_sym w_sym σ τ v_f_mid,
      v.lookup vh_l = some u_l ∧
      (∀ ℓ w, u_l ≠ .loanShr ℓ w) ∧
      ¬ Hole.ValHole.EndsWithLoanShr vh_l ∧
      (vh_k ≠ .here → vh_l ≠ .here) ∧
      v.update vh_l (.loanShr ℓ_r u_l) = some v' ∧
      SharedReborrowVal Ω v' v'_k v_f_mid splits ∧
      v_f_mid.lookup vh_f_sym = some w_sym ∧
      v_f_mid.update vh_f_sym (.sym σ τ) = some v_f ∧
      v_f_mid.containsSym σ = Bool.false ∧
      w_sym.isPlainVal = Bool.true ∧
      Ω.FreshSym σ ∧
      w_sym.sizeof = τ.sizeof ∧
      w_sym.ty = τ) ∨
    (∃ vh_l ℓ_a u_l u_f splits_u pre suf,
      SharedReborrowFreshLoanAt Ω ℓ_a vh_l vh_k v v_k v_f splits u_l u_k u_f splits_u pre suf ∧
      SharedReborrowVal Ω v v'_k v_f (pre ++ (ℓ_a, ℓ_r) :: suf)) := by
  rcases hpart.sync_wrap_or_split_fresh_of_lookup_keep hlook_k hnotLoan_k hnotStep_k hupd_k with
    ⟨vh_l, u_l, v', _, hl, hnotL, hnotS, hne, hupd, hp⟩ |
    ⟨vh_l, u_l, v', vh_f_sym, w_sym, σ, τ, v_f_mid,
      _, hl, hnotL, hnotS, hne, hupd, hp, hlook_s, hupd_s, hno_s, hpl, hfr, hsz, hty⟩ |
    ⟨vh_l, ℓ_a, u_l, u_f, splits_u, pre, suf, _, hfresh_at, hp⟩
  · exact Or.inl ⟨vh_l, u_l, v', hl, hnotL, hnotS, hne, hupd, hp⟩
  · exact Or.inr (Or.inl ⟨vh_l, u_l, v', vh_f_sym, w_sym, σ, τ, v_f_mid,
      hl, hnotL, hnotS, hne, hupd, hp, hlook_s, hupd_s, hno_s, hpl, hfr, hsz, hty⟩)
  · exact Or.inr (Or.inr ⟨vh_l, ℓ_a, u_l, u_f, splits_u, pre, suf, hfresh_at, hp⟩)

/-! ## 2. Rewrite Commutation, Split-Step Insertion, and State Invariant Helpers -/

/-- Insert a split-borrow rewrite step `(ℓ_a, ℓ_r)` at `.var x` into the middle of
    `RewriteBorrowShrList (pre ++ suf) Ω₀ Ω₁`. -/
theorem RewriteBorrowShrList.insert_split_step {pre suf : List (Loan × Loan)} {ℓ_a ℓ_r : Loan}
    {τ : Ty} {Ω₀ Ω₁ : State} {x : Var}
    (hrew : RewriteBorrowShrList (pre ++ suf) Ω₀ Ω₁)
    (hx₀ : Ω₀ (.var x) = none) :
    RewriteBorrowShrList (pre ++ (ℓ_a, ℓ_r) :: suf)
      (Ω₀.set (.var x) (.borrowShr ℓ_a τ))
      (Ω₁.set (.var x) (.borrowShr ℓ_r τ)) := by
  induction pre generalizing Ω₀ with
  | nil =>
    exact RewriteBorrowShrList.cons_split_step hrew hx₀
  | cons p pre ih =>
    rcases p with ⟨ℓ₀, ℓ₁⟩
    cases hrew with
    | cons hstep hrest =>
      have hx_mid : _ = none := (hstep.eq_none_iff (.var x)).mp hx₀
      exact .cons (hstep.set_ne_root hx₀ (.borrowShr ℓ_a τ)) (ih hrest hx_mid)

/-- When `h_t` in `Ω` (holding `v_t`) is wrapped into `.loanShr ℓ v_t` (giving `Ω_w`), any hole
    `h₀ = h_t.append vh` (including `vh = .here`) relocates to `(h_t.step .loanShr).append vh`
    with identical lookup and commuting update. -/
private theorem State.wrapLoanShr_prefix_lookup_update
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
private theorem State.wrapLoanShr_disjoint_lookup_update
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
private theorem Hole.prefix_or_disjoint_of_lookup_isAtomic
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

@[simp]
private theorem Hole.absId?_append (h : Hole) (vh : ValHole) :
    (h.append vh).absId? = h.absId? := by
  induction vh with
  | here => rfl
  | step _ _ ih => exact ih

/-- Wrapping `h_t` in `.loanShr ℓ _` commutes with an entire `RewriteBorrowShr` chain. -/
theorem RewriteBorrowShr.of_wrapLoanShr
    {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ Ω₁_w : State} {h_t : Hole} {v₁ : Val}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hlook₁ : Ω₁.lookup h_t = some v₁)
    (hupd₁_w : Ω₁.update h_t (.loanShr ℓ v₁) = some Ω₁_w) :
    ∃ v₂ Ω₂_w,
      Ω₂.lookup h_t = some v₂ ∧
      Ω₂.update h_t (.loanShr ℓ v₂) = some Ω₂_w ∧
      RewriteBorrowShr ℓ₀ ℓ₁ Ω₁_w Ω₂_w := by
  induction hrew with
  | refl => exact ⟨v₁, Ω₁_w, hlook₁, hupd₁_w, .refl _⟩
  | @step Ω_a Ω_b h_b _ _ hlook_b hupd_b huniq_b ih =>
    obtain ⟨v_a, Ω_a_w, hlook_at, hupd_aw, hrew_1a⟩ := ih
    rcases Hole.prefix_or_disjoint_of_lookup_isAtomic hlook_at hlook_b (Val.isAtomic_borrowShr ℓ₀) with ⟨vh, rfl⟩ | hdisj
    · obtain ⟨v_b, Ω_b_w, _, hlook_bt, hlook_wb, hupd_bw, hupd_wb⟩ :=
        State.wrapLoanShr_prefix_lookup_update ℓ hlook_at hupd_aw hupd_b
      rw [hlook_b] at hlook_wb
      have huniq_wb : ((h_t.step .loanShr).append vh).UniqueAbsIn Ω_a_w :=
        (huniq_b.of_update hupd_aw).of_absId?_eq (by simp only [Hole.absId?_append]; rfl)
      exact ⟨v_b, Ω_b_w, hlook_bt, hupd_bw, .step hrew_1a hlook_wb hupd_wb huniq_wb⟩
    · obtain ⟨Ω_b_w, hlook_bt, hlook_wb, hupd_bw, hupd_wb⟩ :=
        State.wrapLoanShr_disjoint_lookup_update ℓ hdisj hlook_at hupd_aw hupd_b
      rw [hlook_b] at hlook_wb
      exact ⟨v_a, Ω_b_w, hlook_bt, hupd_bw, .step hrew_1a hlook_wb hupd_wb (huniq_b.of_update hupd_aw)⟩

/-- Wrapping `h_t` in `.loanShr ℓ _` commutes with an entire `RewriteBorrowShrRes` chain. -/
theorem RewriteBorrowShrRes.of_wrapLoanShr
    {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ Ω₁_w : State} {h_t : Hole} {v₁ : Val}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hlook₁ : Ω₁.lookup h_t = some v₁)
    (hupd₁_w : Ω₁.update h_t (.loanShr ℓ v₁) = some Ω₁_w) :
    ∃ v₂ Ω₂_w,
      Ω₂.lookup h_t = some v₂ ∧
      Ω₂.update h_t (.loanShr ℓ v₂) = some Ω₂_w ∧
      RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁_w Ω₂_w := by
  induction hrew with
  | refl => exact ⟨v₁, Ω₁_w, hlook₁, hupd₁_w, .refl _⟩
  | @stepShr Ω_a Ω_b h_b _ _ hlook_b hupd_b huniq_b ih =>
    obtain ⟨v_a, Ω_a_w, hlook_at, hupd_aw, hrew_1a⟩ := ih
    rcases Hole.prefix_or_disjoint_of_lookup_isAtomic hlook_at hlook_b (Val.isAtomic_borrowShr ℓ₀) with ⟨vh, rfl⟩ | hdisj
    · obtain ⟨v_b, Ω_b_w, _, hlook_bt, hlook_wb, hupd_bw, hupd_wb⟩ :=
        State.wrapLoanShr_prefix_lookup_update ℓ hlook_at hupd_aw hupd_b
      rw [hlook_b] at hlook_wb
      have huniq_wb : ((h_t.step .loanShr).append vh).UniqueAbsIn Ω_a_w :=
        (huniq_b.of_update hupd_aw).of_absId?_eq (by simp only [Hole.absId?_append]; rfl)
      exact ⟨v_b, Ω_b_w, hlook_bt, hupd_bw, .stepShr hrew_1a hlook_wb hupd_wb huniq_wb⟩
    · obtain ⟨Ω_b_w, hlook_bt, hlook_wb, hupd_bw, hupd_wb⟩ :=
        State.wrapLoanShr_disjoint_lookup_update ℓ hdisj hlook_at hupd_aw hupd_b
      rw [hlook_b] at hlook_wb
      exact ⟨v_a, Ω_b_w, hlook_bt, hupd_bw, .stepShr hrew_1a hlook_wb hupd_wb (huniq_b.of_update hupd_aw)⟩
  | @stepRes Ω_a Ω_b h_b _ _ hlook_b hupd_b huniq_b ih =>
    obtain ⟨v_a, Ω_a_w, hlook_at, hupd_aw, hrew_1a⟩ := ih
    rcases Hole.prefix_or_disjoint_of_lookup_isAtomic hlook_at hlook_b (Val.isAtomic_borrowRes ℓ₀) with ⟨vh, rfl⟩ | hdisj
    · obtain ⟨v_b, Ω_b_w, _, hlook_bt, hlook_wb, hupd_bw, hupd_wb⟩ :=
        State.wrapLoanShr_prefix_lookup_update ℓ hlook_at hupd_aw hupd_b
      rw [hlook_b] at hlook_wb
      have huniq_wb : ((h_t.step .loanShr).append vh).UniqueAbsIn Ω_a_w :=
        (huniq_b.of_update hupd_aw).of_absId?_eq (by simp only [Hole.absId?_append]; rfl)
      exact ⟨v_b, Ω_b_w, hlook_bt, hupd_bw, .stepRes hrew_1a hlook_wb hupd_wb huniq_wb⟩
    · obtain ⟨Ω_b_w, hlook_bt, hlook_wb, hupd_bw, hupd_wb⟩ :=
        State.wrapLoanShr_disjoint_lookup_update ℓ hdisj hlook_at hupd_aw hupd_b
      rw [hlook_b] at hlook_wb
      exact ⟨v_a, Ω_b_w, hlook_bt, hupd_bw, .stepRes hrew_1a hlook_wb hupd_wb (huniq_b.of_update hupd_aw)⟩

/-- Wrapping `h_t` in `.loanShr ℓ _` commutes with an entire `RewriteBorrowShrList` chain. -/
theorem RewriteBorrowShrList.of_wrapLoanShr
    {splits : List (Loan × Loan)} {ℓ : Loan} {Ω₁ Ω₂ Ω₁_w : State} {h_t : Hole} {v₁ : Val}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂)
    (hlook₁ : Ω₁.lookup h_t = some v₁)
    (hupd₁_w : Ω₁.update h_t (.loanShr ℓ v₁) = some Ω₁_w) :
    ∃ v₂ Ω₂_w,
      Ω₂.lookup h_t = some v₂ ∧
      Ω₂.update h_t (.loanShr ℓ v₂) = some Ω₂_w ∧
      RewriteBorrowShrList splits Ω₁_w Ω₂_w := by
  induction hrew generalizing v₁ Ω₁_w with
  | nil _ => exact ⟨v₁, Ω₁_w, hlook₁, hupd₁_w, .nil _⟩
  | cons hstep _ ih =>
    obtain ⟨v_mid, Ω_mid_w, hlook_mid, hupd_mid, hstep_w⟩ := hstep.of_wrapLoanShr hlook₁ hupd₁_w
    obtain ⟨v₂, Ω₂_w, hlook₂, hupd₂, hrest_w⟩ := ih hlook_mid hupd_mid
    exact ⟨v₂, Ω₂_w, hlook₂, hupd₂, .cons hstep_w hrest_w⟩

/-- Single-step commutation of a borrow rewrite at `h_b` with replacing `w_sym` by `.sym σ τ` at `h_sym`. -/
private theorem State.unreplace_sym_step
    {Ω_a_mid Ω_a Ω_b : State} {h_sym h_b : Hole} {w_sym u_b w_b : Val} {σ : SymId} {τ : Ty}
    (hlook_mid : Ω_a_mid.lookup h_sym = some w_sym)
    (hupd_a : Ω_a_mid.update h_sym (.sym σ τ) = some Ω_a)
    (hlook_b : Ω_a.lookup h_b = some u_b)
    (hatom_b : u_b.IsAtomic)
    (hne_b : u_b ≠ .sym σ τ)
    (hupd_b : Ω_a.update h_b w_b = some Ω_b)
    (huniq_b : h_b.UniqueAbsIn Ω_a) :
    ∃ Ω_b_mid,
      Ω_a_mid.lookup h_b = some u_b ∧
      Ω_a_mid.update h_b w_b = some Ω_b_mid ∧
      h_b.UniqueAbsIn Ω_a_mid ∧
      Ω_b_mid.lookup h_sym = some w_sym ∧
      Ω_b_mid.update h_sym (.sym σ τ) = some Ω_b := by
  have hlook_a_sym : Ω_a.lookup h_sym = some (.sym σ τ) := State.lookup_of_update hupd_a
  have hdisj : h_b.Disjoint h_sym := by
    rcases Hole.prefix_or_disjoint_of_lookup_isAtomic hlook_a_sym hlook_b hatom_b with ⟨vh, rfl⟩ | hdisj
    · rw [State.lookup_append hlook_a_sym vh] at hlook_b
      obtain ⟨rfl, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_sym σ τ) hlook_b
      simp only [Val.lookup, Option.some.injEq] at hlook_b
      exact False.elim (hne_b hlook_b.symm)
    · exact hdisj
  have hlook_mid_b : Ω_a_mid.lookup h_b = some u_b := by
    rw [← State.lookup_of_update_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a, hlook_b]
  obtain ⟨Ω_b_mid, hupd_mid_b, _⟩ := State.update_lookup_self hlook_mid_b w_b
  have hlook_b_mid_sym : Ω_b_mid.lookup h_sym = some w_sym := by
    rw [State.lookup_of_update_disjoint hdisj hupd_mid_b, hlook_mid]
  obtain ⟨Ω_b', h₁, h₂⟩ := State.update_comm_of_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a hupd_mid_b
  rw [hupd_b] at h₁
  injection h₁ with hEqΩ
  subst hEqΩ
  have huniq_mid_b : h_b.UniqueAbsIn Ω_a_mid := by
    unfold Hole.UniqueAbsIn at huniq_b ⊢
    cases habs : h_b.absId? with
    | none => trivial
    | some a =>
      rw [habs] at huniq_b
      exact (State.uniqueAbsAt_iff_of_update hupd_a a).mpr huniq_b
  exact ⟨Ω_b_mid, hlook_mid_b, hupd_mid_b, huniq_mid_b, hlook_b_mid_sym, h₂⟩

/-- Unreplacing `.sym σ τ` with `w_sym` at `h_sym` commutes with `RewriteBorrowShr`. -/
theorem RewriteBorrowShr.of_unreplace_sym
    {ℓ₀ ℓ₁ : Loan} {Ω₁_mid Ω₁ Ω₂ : State} {h_sym : Hole} {w_sym : Val} {σ : SymId} {τ : Ty}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hlook₁ : Ω₁_mid.lookup h_sym = some w_sym)
    (hupd₁ : Ω₁_mid.update h_sym (.sym σ τ) = some Ω₁) :
    ∃ Ω₂_mid,
      Ω₂_mid.lookup h_sym = some w_sym ∧
      Ω₂_mid.update h_sym (.sym σ τ) = some Ω₂ ∧
      RewriteBorrowShr ℓ₀ ℓ₁ Ω₁_mid Ω₂_mid := by
  induction hrew with
  | refl => exact ⟨Ω₁_mid, hlook₁, hupd₁, .refl _⟩
  | @step Ω_a Ω_b h_b _ _ hlook_b hupd_b huniq_b ih =>
    obtain ⟨Ω_a_mid, hlook_a_mid, hupd_a, hrew_mid⟩ := ih
    obtain ⟨Ω_b_mid, hlook_mid_b, hupd_mid_b, huniq_mid_b, hlook_b_mid, hupd_b_sym⟩ :=
      State.unreplace_sym_step hlook_a_mid hupd_a hlook_b (Val.isAtomic_borrowShr ℓ₀)
        (fun h => nomatch h) hupd_b huniq_b
    exact ⟨Ω_b_mid, hlook_b_mid, hupd_b_sym, .step hrew_mid hlook_mid_b hupd_mid_b huniq_mid_b⟩

/-- Unreplacing `.sym σ τ` with `w_sym` at `h_sym` commutes with `RewriteBorrowShrRes`. -/
theorem RewriteBorrowShrRes.of_unreplace_sym
    {ℓ₀ ℓ₁ : Loan} {Ω₁_mid Ω₁ Ω₂ : State} {h_sym : Hole} {w_sym : Val} {σ : SymId} {τ : Ty}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hlook₁ : Ω₁_mid.lookup h_sym = some w_sym)
    (hupd₁ : Ω₁_mid.update h_sym (.sym σ τ) = some Ω₁) :
    ∃ Ω₂_mid,
      Ω₂_mid.lookup h_sym = some w_sym ∧
      Ω₂_mid.update h_sym (.sym σ τ) = some Ω₂ ∧
      RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁_mid Ω₂_mid := by
  induction hrew with
  | refl => exact ⟨Ω₁_mid, hlook₁, hupd₁, .refl _⟩
  | @stepShr Ω_a Ω_b h_b _ _ hlook_b hupd_b huniq_b ih =>
    obtain ⟨Ω_a_mid, hlook_a_mid, hupd_a, hrew_mid⟩ := ih
    obtain ⟨Ω_b_mid, hlook_mid_b, hupd_mid_b, huniq_mid_b, hlook_b_mid, hupd_b_sym⟩ :=
      State.unreplace_sym_step hlook_a_mid hupd_a hlook_b (Val.isAtomic_borrowShr ℓ₀)
        (fun h => nomatch h) hupd_b huniq_b
    exact ⟨Ω_b_mid, hlook_b_mid, hupd_b_sym, .stepShr hrew_mid hlook_mid_b hupd_mid_b huniq_mid_b⟩
  | @stepRes Ω_a Ω_b h_b _ _ hlook_b hupd_b huniq_b ih =>
    obtain ⟨Ω_a_mid, hlook_a_mid, hupd_a, hrew_mid⟩ := ih
    obtain ⟨Ω_b_mid, hlook_mid_b, hupd_mid_b, huniq_mid_b, hlook_b_mid, hupd_b_sym⟩ :=
      State.unreplace_sym_step hlook_a_mid hupd_a hlook_b (Val.isAtomic_borrowRes ℓ₀)
        (fun h => nomatch h) hupd_b huniq_b
    exact ⟨Ω_b_mid, hlook_b_mid, hupd_b_sym, .stepRes hrew_mid hlook_mid_b hupd_mid_b huniq_mid_b⟩

/-- Unreplacing `.sym σ τ` with `w_sym` at `h_sym` commutes with `RewriteBorrowShrList`. -/
theorem RewriteBorrowShrList.of_unreplace_sym
    {splits : List (Loan × Loan)} {Ω₁_mid Ω₁ Ω₂ : State} {h_sym : Hole} {w_sym : Val} {σ : SymId} {τ : Ty}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂)
    (hlook₁ : Ω₁_mid.lookup h_sym = some w_sym)
    (hupd₁ : Ω₁_mid.update h_sym (.sym σ τ) = some Ω₁) :
    ∃ Ω₂_mid,
      Ω₂_mid.lookup h_sym = some w_sym ∧
      Ω₂_mid.update h_sym (.sym σ τ) = some Ω₂ ∧
      RewriteBorrowShrList splits Ω₁_mid Ω₂_mid := by
  induction hrew generalizing Ω₁_mid with
  | nil _ => exact ⟨Ω₁_mid, hlook₁, hupd₁, .nil _⟩
  | cons hstep _ ih =>
    obtain ⟨Ω_mid, hlook_mid, hupd_mid, hstep_mid⟩ := hstep.of_unreplace_sym hlook₁ hupd₁
    obtain ⟨Ω₂_mid, hlook₂, hupd₂, hrest_mid⟩ := ih hlook_mid hupd_mid
    exact ⟨Ω₂_mid, hlook₂, hupd₂, .cons hstep_mid hrest_mid⟩

/-! ### Additional State & Freshness Preservation Helpers -/

theorem SharedReborrowVal.containsSym_keep_eq
    {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) (σ : SymId) :
    v_k.containsSym σ = v.containsSym σ := by
  induction h with
  | lit _ | sym _ _ _ | borrowShr _ => rfl
  | loanShr_keep _ ih => exact ih
  | loanShr_fresh _ ih => exact ih
  | loanShr_split_keep _ ih => exact ih
  | loanShr_split_fresh _ ih => exact ih
  | pair _ _ _ iha ihb => simp [Val.containsSym, iha, ihb]
  | left _ _ ih | right _ _ ih => simp [Val.containsSym, ih]

theorem Val.containsSym_false_of_lookup_freshSym {Ω : State} {h : Hole} {v : Val} {σ : SymId}
    (hlook : Ω.lookup h = some v) (hfresh : Ω.FreshSym σ) :
    v.containsSym σ = Bool.false := by
  induction h generalizing v with
  | id i =>
    rcases Bool.eq_false_or_eq_true (v.containsSym σ) with ht | hf
    · exfalso; exact hfresh (Or.inl ⟨i, v, hlook, ht⟩)
    · exact hf
  | abs id₀ idx =>
    simp only [State.lookup] at hlook
    cases hfind : Ω.findAbs? id₀ with
    | none => simp [hfind] at hlook
    | some A =>
      simp only [hfind] at hlook
      rcases Bool.eq_false_or_eq_true (v.containsSym σ) with ht | hf
      · exfalso
        refine hfresh (Or.inr ⟨A, List.mem_of_find?_eq_some hfind, ?_⟩)
        simp only [RegionAbs.containsSym, List.any_eq_true]
        exact ⟨v, List.mem_of_getElem? hlook, ht⟩
      · exact hf
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;>
      (split at hlook <;> try contradiction) <;>
      cases hlook <;> have hp := ih ‹_› <;> simp_all [Val.containsSym]

private theorem State.FreshSym.set_of_false {Ω : State} {σ : SymId}
    (hfresh : Ω.FreshSym σ) (id : Ident) {v : Val} (hv : v.containsSym σ = Bool.false) :
    (Ω.set id v).FreshSym σ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook; rw [hv] at hcon; contradiction
    · exact hfresh (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hfresh (Or.inr ⟨A, hA, hcon⟩)

theorem State.FreshSym.of_update_any {Ω Ω' : State} {h : Hole} {w : Val} {σ : SymId}
    (hfresh : Ω.FreshSym σ) (hupd : Ω.update h w = some Ω')
    (hw : w.containsSym σ = Bool.false) :
    Ω'.FreshSym σ := by
  induction h generalizing w Ω' with
  | id i =>
    simp [State.update] at hupd; subst hupd
    exact hfresh.set_of_false i hw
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
        · simp only [hEq, ↓reduceIte, RegionAbs.containsSym, List.any_eq_true] at hcon
          obtain ⟨u, hu, hucon⟩ := hcon
          rcases List.mem_or_eq_of_mem_set hu with huA | rfl
          · refine hfresh (Or.inr ⟨A, List.mem_of_find?_eq_some hfind, ?_⟩)
            simp only [RegionAbs.containsSym, List.any_eq_true]
            exact ⟨u, huA, hucon⟩
          · rw [hw] at hucon; contradiction
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hcon
          exact hfresh (Or.inr ⟨B, hB, hcon⟩)
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsSym_false_of_lookup_freshSym hpair hfresh
      simp only [Val.containsSym, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsSym, hw, hp.2])
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsSym_false_of_lookup_freshSym hpair hfresh
      simp only [Val.containsSym, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsSym, hp.1, hw])
    · split at hupd <;> try contradiction
      exact ih hupd hw
    · split at hupd <;> try contradiction
      exact ih hupd hw
    · split at hupd <;> try contradiction
      exact ih hupd hw
    · split at hupd <;> try contradiction
      exact ih hupd hw

theorem State.FreshSym.of_update_loanShr {Ω Ω' : State} {h : Hole} {u : Val} {ℓ : Loan} {σ : SymId}
    (hfresh : Ω.FreshSym σ) (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h (.loanShr ℓ u) = some Ω') :
    Ω'.FreshSym σ :=
  hfresh.of_update_any hupd (by simpa [Val.containsSym] using Val.containsSym_false_of_lookup_freshSym hlook hfresh)

theorem SharedReborrowVal.of_update_loanShr {Ω Ω' : State} {h : Hole} {u : Val} {ℓ : Loan}
    {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω v v_k v_f splits)
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h (.loanShr ℓ u) = some Ω') :
    SharedReborrowVal Ω' v v_k v_f splits :=
  hpart.mono_freshSym (fun _ hf => hf.of_update_loanShr hlook hupd)

theorem SharedReborrowVal.set_borrowShr {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω v v_k v_f splits) (id : Ident) (ℓ : Loan) (τ : Ty) :
    SharedReborrowVal (Ω.set id (.borrowShr ℓ τ)) v v_k v_f splits :=
  hpart.mono_freshSym (fun _ hf => hf.set_of_false id rfl)

theorem State.FreshSym.of_rewriteBorrowShr {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State} {σ : SymId}
    (hfresh : Ω₀.FreshSym σ) (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁) :
    Ω₁.FreshSym σ := by
  induction hrew with
  | refl => exact hfresh
  | step _ _ hupd _ ih => exact ih.of_update_any hupd rfl

theorem State.FreshSym.of_rewriteBorrowShrRes {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State} {σ : SymId}
    (hfresh : Ω₀.FreshSym σ) (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁) :
    Ω₁.FreshSym σ := by
  induction hrew with
  | refl => exact hfresh
  | stepShr _ _ hupd _ ih => exact ih.of_update_any hupd rfl
  | stepRes _ _ hupd _ ih => exact ih.of_update_any hupd rfl

theorem State.FreshSym.of_rewriteBorrowShrList {splits : List (Loan × Loan)} {Ω₀ Ω₁ : State} {σ : SymId}
    (hfresh : Ω₀.FreshSym σ) (hrew : RewriteBorrowShrList splits Ω₀ Ω₁) :
    Ω₁.FreshSym σ := by
  induction hrew with
  | nil _ => exact hfresh
  | cons hstep _ ih => exact ih (hfresh.of_rewriteBorrowShr hstep)

theorem State.FreshSym.pushAbs_of_false {Ω : State} {A : RegionAbs} {σ : SymId}
    (hfresh : Ω.FreshSym σ) (hA : A.containsSym σ = Bool.false) :
    (Ω.pushAbs A).FreshSym σ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨B, hB, hcon⟩)
  · exact hfresh (Or.inl ⟨id', w, hlook, hcon⟩)
  · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
    rcases hB with hB | rfl
    · exact hfresh (Or.inr ⟨B, hB, hcon⟩)
    · rw [hA] at hcon; cases hcon

theorem State.FreshAbsId.of_update {Ω Ω' : State} {absId : AbsId} {h : Hole} {w : Val}
    (hfresh : Ω.FreshAbsId absId) (hupd : Ω.update h w = some Ω') :
    Ω'.FreshAbsId absId := by
  induction h generalizing w Ω' with
  | id i =>
    simp [State.update] at hupd; subst hupd; exact hfresh
  | abs id₀ idx =>
    simp only [State.update] at hupd
    cases hfind : Ω.findAbs? id₀ with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      cases hupd
      rintro ⟨B', hB', hId⟩
      simp only [State.updateAbsVals, List.mem_map] at hB'
      obtain ⟨B, hB, rfl⟩ := hB'
      by_cases hEq : B.absId == id₀
      · simp only [hEq, ↓reduceIte] at hId
        exact hfresh ⟨B, hB, hId⟩
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hId
        exact hfresh ⟨B, hB, hId⟩
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd <;>
      (split at hupd <;> try contradiction) <;>
      exact ih hupd

theorem State.FreshAbsId.of_rewriteBorrowShr {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State} {absId : AbsId}
    (hfresh : Ω₀.FreshAbsId absId) (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁) :
    Ω₁.FreshAbsId absId := by
  induction hrew with
  | refl => exact hfresh
  | step _ _ hupd _ ih => exact State.FreshAbsId.of_update ih hupd

theorem State.FreshAbsId.of_rewriteBorrowShrRes {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State} {absId : AbsId}
    (hfresh : Ω₀.FreshAbsId absId) (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁) :
    Ω₁.FreshAbsId absId := by
  induction hrew with
  | refl => exact hfresh
  | stepShr _ _ hupd _ ih => exact State.FreshAbsId.of_update ih hupd
  | stepRes _ _ hupd _ ih => exact State.FreshAbsId.of_update ih hupd

theorem State.FreshAbsId.of_rewriteBorrowShrList {splits : List (Loan × Loan)} {Ω₀ Ω₁ : State} {absId : AbsId}
    (hfresh : Ω₀.FreshAbsId absId) (hrew : RewriteBorrowShrList splits Ω₀ Ω₁) :
    Ω₁.FreshAbsId absId := by
  induction hrew with
  | nil _ => exact hfresh
  | cons hstep _ ih => exact ih (State.FreshAbsId.of_rewriteBorrowShr hfresh hstep)

private theorem State.FreshLoan.set_of_false {Ω : State} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) (id : Ident) {v : Val} (hv : v.containsLoan ℓ = Bool.false) :
    (Ω.set id v).FreshLoan ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook; rw [hv] at hcon; contradiction
    · exact hfresh (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hfresh (Or.inr ⟨A, hA, hcon⟩)

theorem State.FreshLoan.set_borrowShr_of_ne {Ω : State} {ℓ ℓ' : Loan} {τ : Ty}
    (hfresh : Ω.FreshLoan ℓ) (id : Ident) (hne : ℓ ≠ ℓ') :
    (Ω.set id (.borrowShr ℓ' τ)).FreshLoan ℓ :=
  hfresh.set_of_false id (beq_false_of_ne hne)

private theorem State.not_containsLoanShr_set_of_false {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanShr ℓ) (id : Ident) {v : Val} (hv : v.containsLoanShr ℓ = Bool.false) :
    ¬ (Ω.set id v).containsLoanShr ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook; rw [hv] at hcon; contradiction
    · exact hno (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

private theorem State.not_containsLoanMut_set_of_false {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanMut ℓ) (id : Ident) {v : Val} (hv : v.containsLoanMut ℓ = Bool.false) :
    ¬ (Ω.set id v).containsLoanMut ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook; rw [hv] at hcon; contradiction
    · exact hno (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

private theorem State.not_containsBorrowMut_set_of_false {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsBorrowMut ℓ) (id : Ident) {v : Val} (hv : v.containsBorrowMut ℓ = Bool.false) :
    ¬ (Ω.set id v).containsBorrowMut ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook; rw [hv] at hcon; contradiction
    · exact hno (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

theorem State.not_containsLoanShr_of_update_loanShr_ne {Ω Ω' : State} {h : Hole} {u : Val} {ℓ ℓ_r : Loan}
    (hno : ¬ Ω.containsLoanShr ℓ) (hlook : Ω.lookup h = some u)
    (hne : ℓ ≠ ℓ_r) (hupd : Ω.update h (.loanShr ℓ_r u) = some Ω') :
    ¬ Ω'.containsLoanShr ℓ := by
  have hu : u.containsLoanShr ℓ = Bool.false :=
    Val.containsLoanShr_false_of_lookup_not_containsLoanShr hlook hno
  exact State.not_containsLoanShr_of_update_any hupd hno
    (by simp [Val.containsLoanShr, beq_false_of_ne hne, hu])

private theorem Val.containsLoan_false_of_lookup_freshLoan_priv {Ω : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some v) (hfresh : Ω.FreshLoan ℓ) :
    v.containsLoan ℓ = Bool.false :=
  Val.containsLoan_false_of_lookup_freshLoan hlook hfresh

theorem State.FreshLoan.of_update_loanShr_ne {Ω Ω' : State} {h : Hole} {u : Val} {ℓ ℓ_r : Loan}
    (hfresh : Ω.FreshLoan ℓ) (hlook : Ω.lookup h = some u)
    (hne : ℓ ≠ ℓ_r) (hupd : Ω.update h (.loanShr ℓ_r u) = some Ω') :
    Ω'.FreshLoan ℓ := by
  have hu : u.containsLoan ℓ = Bool.false :=
    Val.containsLoan_false_of_lookup_freshLoan_priv hlook hfresh
  exact hfresh.of_update hupd (by simp [Val.containsLoan, beq_false_of_ne hne, hu])

private theorem State.not_containsBorrowShrRes_set_of_false {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsBorrowShrRes ℓ) (id : Ident) {v : Val} (hv : v.containsBorrowShrRes ℓ = Bool.false) :
    ¬ (Ω.set id v).containsBorrowShrRes ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook; rw [hv] at hcon; contradiction
    · exact hno (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

private theorem Val.containsBorrowShrRes_false_of_lookup_not_containsBorrowShrRes
    {Ω : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some v) (hno : ¬ Ω.containsBorrowShrRes ℓ) :
    v.containsBorrowShrRes ℓ = Bool.false := by
  induction h generalizing v with
  | id i =>
    rcases Bool.eq_false_or_eq_true (v.containsBorrowShrRes ℓ) with ht | hf
    · exfalso; exact hno (Or.inl ⟨i, v, hlook, ht⟩)
    · exact hf
  | abs id₀ idx =>
    simp only [State.lookup] at hlook
    cases hfind : Ω.findAbs? id₀ with
    | none => simp [hfind] at hlook
    | some A =>
      simp only [hfind] at hlook
      rcases Bool.eq_false_or_eq_true (v.containsBorrowShrRes ℓ) with ht | hf
      · exfalso
        refine hno (Or.inr ⟨A, List.mem_of_find?_eq_some hfind, ?_⟩)
        simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true]
        exact ⟨v, List.mem_of_getElem? hlook, ht⟩
      · exact hf
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;>
      (split at hlook <;> try contradiction) <;>
      cases hlook <;> have hp := ih ‹_› <;> simp_all [Val.containsBorrowShrRes]

private theorem State.not_containsBorrowShrRes_of_update_any {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
    (hno : ¬ Ω.containsBorrowShrRes ℓ) (hupd : Ω.update h w = some Ω')
    (hw : w.containsBorrowShrRes ℓ = Bool.false) :
    ¬ Ω'.containsBorrowShrRes ℓ := by
  induction h generalizing w Ω' with
  | id i =>
    simp [State.update] at hupd; subst hupd
    exact State.not_containsBorrowShrRes_set_of_false hno i hw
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
        · simp only [hEq, ↓reduceIte, RegionAbs.containsBorrowShrRes, List.any_eq_true] at hcon
          obtain ⟨u, hu, hucon⟩ := hcon
          rcases List.mem_or_eq_of_mem_set hu with huA | rfl
          · refine hno (Or.inr ⟨A, List.mem_of_find?_eq_some hfind, ?_⟩)
            simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true]
            exact ⟨u, huA, hucon⟩
          · rw [hw] at hucon; contradiction
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hcon
          exact hno (Or.inr ⟨B, hB, hcon⟩)
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsBorrowShrRes_false_of_lookup_not_containsBorrowShrRes hpair hno
      simp only [Val.containsBorrowShrRes, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsBorrowShrRes, hw, hp.2])
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsBorrowShrRes_false_of_lookup_not_containsBorrowShrRes hpair hno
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

private theorem Val.containsLoanShr_false_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true) (ℓ : Loan) :
    v.containsLoanShr ℓ = Bool.false := by
  induction v with
  | lit _ | sym _ _ => rfl
  | left _ _ ih | right _ _ ih =>
    simp only [Val.isPlainVal] at h; exact ih h
  | pair _ _ iha ihb =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at h
    simp [Val.containsLoanShr, iha h.1, ihb h.2]
  | bot _ | borrowShr _ | borrowMut _ _ | borrowRes _ | loanShr _ _ | loanMut _ _ | ignored _ =>
    simp [Val.isPlainVal] at h

/-- If `Ω.lookup h = some u` and `Ω.update h w = some Ω'` with `h.UniqueAbsIn Ω`,
    then `Ω'.update h u = some Ω`. -/
theorem State.update_inv_of_uniqueAbsIn {Ω Ω' : State} {h : Hole} {u w : Val}
    (huniq : h.UniqueAbsIn Ω)
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω') :
    Ω'.update h u = some Ω := by
  rw [State.update_idem hupd u]
  exact State.update_self_of_lookup_uniqueAbsIn huniq hlook

theorem State.updateAbsVals_pushAbs_of_freshAbsId {Ω : State} {absId : AbsId}
    {regions : List RegionVar} {vals vals' : List Val}
    (hfresh : Ω.FreshAbsId absId) :
    (Ω.pushAbs { absId := absId, regions := regions, vals := vals }).updateAbsVals absId vals' =
      Ω.pushAbs { absId := absId, regions := regions, vals := vals' } := by
  cases Ω with
  | mk env abs =>
    simp only [State.updateAbsVals, State.pushAbs, List.map_append, List.map_cons, List.map_nil,
      beq_self_eq_true, ↓reduceIte, State.mk.injEq, true_and]
    congr 1
    induction abs with
    | nil => rfl
    | cons B bs ih =>
      have hne : (B.absId == absId) = Bool.false :=
        beq_false_of_ne fun hEq => hfresh ⟨B, List.mem_cons_self .., hEq⟩
      have hfresh' : (State.mk env bs).FreshAbsId absId :=
        fun ⟨B', hB', hEq⟩ => hfresh ⟨B', List.mem_cons_of_mem B hB', hEq⟩
      simp only [List.map_cons, hne, Bool.false_eq_true, ↓reduceIte, ih hfresh']

theorem State.uniqueAbsAt_pushAbs_of_freshAbsId {Ω : State} {A : RegionAbs}
    (hfresh : Ω.FreshAbsId A.absId) :
    (Ω.pushAbs A).UniqueAbsAt A.absId := by
  simp only [State.UniqueAbsAt, State.pushAbs, List.countP_append, List.countP_cons, List.countP_nil,
    beq_self_eq_true, ↓reduceIte]
  have hzero : Ω.abs.countP (fun B => B.absId == A.absId) = 0 := by
    rw [List.countP_eq_zero]
    intro B hB hEq
    exact hfresh ⟨B, hB, eq_of_beq hEq⟩
  omega

/-- Lookup and update at `((Hole.abs absId 1).step .loanShr).append vh` in
    `Ω.pushAbs { absId := absId, regions := regions, vals := [v₀, .loanShr ℓ₁ v₁] }`. -/
theorem State.lookup_pushAbs_slot1_loanShr_append
    {Ω : State} {absId : AbsId} {regions : List RegionVar} {v₀ v₁ : Val} {ℓ₁ : Loan}
    (hfreshAbs : Ω.FreshAbsId absId) (vh : ValHole) :
    (Ω.pushAbs { absId := absId, regions := regions, vals := [v₀, .loanShr ℓ₁ v₁] }).lookup
      (((Hole.abs absId 1).step .loanShr).append vh) = v₁.lookup vh := by
  let A : RegionAbs := { absId := absId, regions := regions, vals := [v₀, .loanShr ℓ₁ v₁] }
  have hfind : (Ω.pushAbs A).findAbs? absId = some A :=
    State.findAbs?_pushAbs_of_freshAbsId hfreshAbs
  have hstep : (Ω.pushAbs A).lookup ((Hole.abs absId 1).step .loanShr) = some v₁ := by
    simp [State.lookup, hfind, A]
  exact State.lookup_append hstep vh

theorem State.update_pushAbs_slot1_loanShr_append
    {Ω : State} {absId : AbsId} {regions : List RegionVar} {v₀ v₁ v₁' w : Val} {ℓ₁ : Loan}
    (hfreshAbs : Ω.FreshAbsId absId) {vh : ValHole}
    (hupd_v : v₁.update vh w = some v₁') :
    (Ω.pushAbs { absId := absId, regions := regions, vals := [v₀, .loanShr ℓ₁ v₁] }).update
      (((Hole.abs absId 1).step .loanShr).append vh) w =
      some (Ω.pushAbs { absId := absId, regions := regions, vals := [v₀, .loanShr ℓ₁ v₁'] }) := by
  let A : RegionAbs := { absId := absId, regions := regions, vals := [v₀, .loanShr ℓ₁ v₁] }
  have hfind : (Ω.pushAbs A).findAbs? absId = some A :=
    State.findAbs?_pushAbs_of_freshAbsId hfreshAbs
  have hstep : (Ω.pushAbs A).lookup ((Hole.abs absId 1).step .loanShr) = some v₁ := by
    simp [State.lookup, hfind, A]
  rw [State.update_append hstep vh hupd_v]
  simp [State.update, State.lookup, hfind, A, State.updateAbsVals_pushAbs_of_freshAbsId hfreshAbs]

theorem Hole.uniqueAbsIn_pushAbs_slot1_loanShr_append
    {Ω : State} {absId : AbsId} {regions : List RegionVar} {vals : List Val}
    (hfreshAbs : Ω.FreshAbsId absId) (vh : ValHole) :
    (((Hole.abs absId 1).step .loanShr).append vh).UniqueAbsIn
      (Ω.pushAbs { absId := absId, regions := regions, vals := vals }) := by
  unfold Hole.UniqueAbsIn
  rw [Hole.absId?_append]
  exact State.uniqueAbsAt_pushAbs_of_freshAbsId hfreshAbs

/-! ## Section 3: State-Level Post-Relation Lemmas for `reborrowSharedBorrow` and `reborrowSharedLoan` -/

private theorem Val.containsLoan_of_containsLoanShr_priv {v : Val} {ℓ : Loan}
    (h : v.containsLoanShr ℓ = Bool.true) : v.containsLoan ℓ = Bool.true := by
  induction v with
  | lit _ | bot _ | borrowShr _ | borrowRes _ | loanMut _ _ | sym _ _ | ignored _ =>
    simp [Val.containsLoanShr] at h
  | left _ _ ih | right _ _ ih => exact ih h
  | borrowMut _ _ ih =>
    simp only [Val.containsLoanShr] at h
    simp [Val.containsLoan, ih h]
  | pair _ _ iha ihb =>
    simp only [Val.containsLoanShr, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [Val.containsLoan, iha h]
    · simp [Val.containsLoan, ihb h]
  | loanShr ℓ' _ ih =>
    simp only [Val.containsLoanShr, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [Val.containsLoan, h]
    · simp [Val.containsLoan, ih h]

private theorem Val.containsLoan_of_containsLoanMut_priv {v : Val} {ℓ : Loan}
    (h : v.containsLoanMut ℓ = Bool.true) : v.containsLoan ℓ = Bool.true := by
  induction v with
  | lit _ | bot _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
    simp [Val.containsLoanMut] at h
  | left _ _ ih | right _ _ ih => exact ih h
  | borrowMut _ _ ih | loanShr _ _ ih =>
    simp only [Val.containsLoanMut] at h
    simp [Val.containsLoan, ih h]
  | pair _ _ iha ihb =>
    simp only [Val.containsLoanMut, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [Val.containsLoan, iha h]
    · simp [Val.containsLoan, ihb h]
  | loanMut ℓ' _ =>
    simpa [Val.containsLoan, Val.containsLoanMut] using h

private theorem Val.containsLoan_of_containsBorrowMut_priv {v : Val} {ℓ : Loan}
    (h : v.containsBorrowMut ℓ = Bool.true) : v.containsLoan ℓ = Bool.true := by
  induction v with
  | lit _ | bot _ | borrowShr _ | borrowRes _ | loanMut _ _ | sym _ _ | ignored _ =>
    simp [Val.containsBorrowMut] at h
  | left _ _ ih | right _ _ ih => exact ih h
  | loanShr _ _ ih =>
    simp only [Val.containsBorrowMut] at h
    simp [Val.containsLoan, ih h]
  | pair _ _ iha ihb =>
    simp only [Val.containsBorrowMut, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [Val.containsLoan, iha h]
    · simp [Val.containsLoan, ihb h]
  | borrowMut ℓ' _ ih =>
    simp only [Val.containsBorrowMut, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [Val.containsLoan, h]
    · simp [Val.containsLoan, ih h]

theorem State.FreshLoan.not_loans_and_mutBor {Ω : State} {ℓ : Loan} (hfresh : Ω.FreshLoan ℓ) :
    ¬ Ω.containsLoanShr ℓ ∧ ¬ Ω.containsLoanMut ℓ ∧ ¬ Ω.containsBorrowMut ℓ := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
    · exact hfresh (Or.inl ⟨id, v, hlook, Val.containsLoan_of_containsLoanShr_priv hcon⟩)
    · simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hcon
      obtain ⟨v, hv, hcon⟩ := hcon
      refine hfresh (Or.inr ⟨A, hA, ?_⟩)
      simp only [RegionAbs.containsLoan, List.any_eq_true]
      exact ⟨v, hv, Val.containsLoan_of_containsLoanShr_priv hcon⟩
  · rintro (⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
    · exact hfresh (Or.inl ⟨id, v, hlook, Val.containsLoan_of_containsLoanMut_priv hcon⟩)
    · simp only [RegionAbs.containsLoanMut, List.any_eq_true] at hcon
      obtain ⟨v, hv, hcon⟩ := hcon
      refine hfresh (Or.inr ⟨A, hA, ?_⟩)
      simp only [RegionAbs.containsLoan, List.any_eq_true]
      exact ⟨v, hv, Val.containsLoan_of_containsLoanMut_priv hcon⟩
  · rintro (⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
    · exact hfresh (Or.inl ⟨id, v, hlook, Val.containsLoan_of_containsBorrowMut_priv hcon⟩)
    · simp only [RegionAbs.containsBorrowMut, List.any_eq_true] at hcon
      obtain ⟨v, hv, hcon⟩ := hcon
      refine hfresh (Or.inr ⟨A, hA, ?_⟩)
      simp only [RegionAbs.containsLoan, List.any_eq_true]
      exact ⟨v, hv, Val.containsLoan_of_containsBorrowMut_priv hcon⟩

theorem State.update_loanShr_sub_props
    {Ω_l : State} {h_loan : Hole} {ℓ₀ ℓ_r : Loan} {v v'_l w_l : Val} {vh_l : ValHole}
    (hloan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hlook_vl : v.lookup vh_l = some w_l)
    (hupd_vl : v.update vh_l (.loanShr ℓ_r w_l) = some v'_l)
    (hfresh_r : Ω_l.FreshLoan ℓ_r)
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ') :
    ∃ Ω'_l,
      Ω_l.lookup ((h_loan.step .loanShr).append vh_l) = some w_l ∧
      Ω_l.update ((h_loan.step .loanShr).append vh_l) (.loanShr ℓ_r w_l) = some Ω'_l ∧
      Ω_l.update h_loan (.loanShr ℓ₀ v'_l) = some Ω'_l ∧
      Ω'_l.lookup h_loan = some (.loanShr ℓ₀ v'_l) ∧
      (∀ w, Ω'_l.update h_loan w = Ω_l.update h_loan w) ∧
      v'_l.allLoansShr.Nodup ∧
      (∀ Ω_c, Ω'_l.update h_loan (.lit .unit) = some Ω_c →
        ∀ ℓ' ∈ v'_l.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ') := by
  have hstep : Ω_l.lookup (h_loan.step .loanShr) = some v := by
    simp [State.lookup, hloan]
  have hlook_full : Ω_l.lookup ((h_loan.step .loanShr).append vh_l) = some w_l := by
    rw [State.lookup_append hstep vh_l, hlook_vl]
  obtain ⟨Ω'_l, hupd_hloan, hlook_hloan'⟩ := State.update_lookup_self hloan (.loanShr ℓ₀ v'_l)
  have hupd_full : Ω_l.update ((h_loan.step .loanShr).append vh_l) (.loanShr ℓ_r w_l) = some Ω'_l := by
    rw [State.update_append hstep vh_l hupd_vl]
    simpa [State.update, hloan] using hupd_hloan
  have hnot_mem : ℓ_r ∉ v.allLoansShr :=
    hfresh_r.not_mem_allLoansShr_of_lookup hloan
  have hnodup' : v'_l.allLoansShr.Nodup :=
    Val.nodup_allLoansShr_of_wrap hlook_vl hupd_vl hnodupInner hnot_mem
  exact ⟨Ω'_l, hlook_full, hupd_full, hupd_hloan, hlook_hloan',
    fun w => State.update_idem hupd_hloan w, hnodup',
    State.huniqInner_of_wrap hlook_vl hupd_vl hupd_hloan hfresh_r huniqInner⟩

theorem List.nodup_map_snd_insert {pre suf : List (Loan × Loan)} {ℓ_a ℓ_r : Loan}
    (hnodup : ((pre ++ suf).map Prod.snd).Nodup)
    (hne : ∀ p ∈ pre ++ suf, ℓ_r ≠ p.2) :
    ((pre ++ (ℓ_a, ℓ_r) :: suf).map Prod.snd).Nodup := by
  rw [List.map_append] at hnodup ⊢
  simp only [List.map_cons]
  rw [List.nodup_append] at hnodup ⊢
  rcases hnodup with ⟨hpre, hsuf, hdisj⟩
  refine ⟨hpre, List.nodup_cons.mpr ⟨?_, hsuf⟩, ?_⟩
  · intro hmem
    obtain ⟨p, hp, hEq⟩ := List.mem_map.mp hmem
    exact hne p (List.mem_append_right _ hp) hEq.symm
  · intro x hx y hy hEq
    subst hEq
    rcases List.mem_cons.mp hy with rfl | hy'
    · obtain ⟨p, hp, hEq⟩ := List.mem_map.mp hx
      exact hne p (List.mem_append_left _ hp) hEq.symm
    · exact hdisj x hx x hy' rfl

theorem RewriteBorrowShrList.insert_split_refl
    {pre suf : List (Loan × Loan)} {Ω₂ Ω_r : State} (ℓ_a ℓ_r : Loan)
    (hrew : RewriteBorrowShrList (pre ++ suf) Ω₂ Ω_r) :
    RewriteBorrowShrList (pre ++ (ℓ_a, ℓ_r) :: suf) Ω₂ Ω_r := by
  induction pre generalizing Ω₂ with
  | nil => exact .cons (.refl Ω₂) hrew
  | cons _ _ ih =>
    cases hrew with
    | cons hstep hrest => exact .cons hstep (ih hrest)

/-- Base `ValStateRelEnv` wrapper for `StateRelEnv.reborrowSharedBorrow` when the borrow loan `ℓ`
    is identical on both sides. -/
theorem reborrowSharedBorrow_valStateRel
    {S_l : EnvState} {Ω₁ Ω₂ Ω_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ : Loan} {τ_bor : Ty}
    {v v_keep v_fresh : Val} {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    {hv? : Option HLLC.Val}
    (hS_l : S_l.WF)
    (hloan : S_l.Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
    (hfreshLoan : S_l.Ω.FreshLoan ℓ₁)
    (hfreshAbs : S_l.Ω.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ splits, S_l.Ω.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hne_1 : ℓ₁ ≠ ℓ)
    (hne_splits : ∀ p ∈ splits, p.2 ≠ ℓ) :
    ValStateRelEnv (.borrowShr ℓ τ_bor) S_l (.borrowShr ℓ τ_bor)
      (S_l.stepTo
        (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] })
        ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set
          (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) := by
  refine valStateRelEnv_borrowShr_of_step τ_bor hS_l
    (StateRelEnv.reborrowSharedBorrow (regions := regions) hloan hpart hfreshLoan hfreshAbs hupd hrew heval
      hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits)
    (fun x τ hv₀? hx_l => ?_)
  have hne := State.root_ne_id_of_lookup_of_eq_none hloan hx_l
  have hx₁ : Ω₁ (.var x) = none := (State.update_eq_none_iff hloan hupd (.var x)).mpr hx_l
  have hx₂ : Ω₂ (.var x) = none := (hrew.eq_none_iff (.var x)).mp hx₁
  refine ⟨_, StateRelEnv.reborrowSharedBorrow
    (S_l := S_l.stepTo (S_l.Ω.set (.var x) (.borrowShr ℓ τ)) (S_l.ρ.setOpt (progVar x) hv₀?))
    (regions := regions)
    (by change (S_l.Ω.set (.var x) (.borrowShr ℓ τ)).lookup h_loan = _; rw [State.lookup_set_ne_root _ _ hne, hloan])
    (hpart.set_borrowShr (.var x) ℓ τ)
    (hfreshLoan.set_borrowShr_of_ne (.var x) hne_1)
    hfreshAbs
    (by change (S_l.Ω.set (.var x) (.borrowShr ℓ τ)).update h_loan _ = _; rw [State.update_set_ne_root _ _ _ hne, hupd]; rfl)
    (hrew.set_ne_root hx₁ (.borrowShr ℓ τ))
    (EvalHoleOrVal.set_fresh_borrowShr τ hS_l hloan huniq heval hx_l)
    hnodupInner ?_
    ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq)
    (fun p hp => (hfreshSplits p hp).set_borrowShr_of_ne (.var x) (hne_splits p hp))
    hneSplits
    hnodupSplits
    (hrewSplits.set_ne_root hx₂ (.borrowShr ℓ τ)),
    lookup?_reborrow_setOpt_progVar v_fresh hv? S_l.ρ absId _ x hv₀?⟩
  intro Ω_c' hupd_c' ℓ' hmem'
  dsimp only [EnvState.stepTo] at hupd_c'
  obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hloan (.lit .unit)
  rw [State.update_set_ne_root _ _ _ hne, hupd_c] at hupd_c'
  injection hupd_c' with hEq; subst hEq
  obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
  exact ⟨State.not_containsLoanShr_set_of_false h₁ (.var x) rfl,
    State.not_containsLoanMut_set_of_false h₂ (.var x) rfl,
    State.not_containsBorrowMut_set_of_false h₃ (.var x) rfl⟩

/-- `ValStateRelEnv` wrapper for `StateRelEnv.reborrowSharedBorrow` when a new split `(ℓ_a, ℓ_r)`
    is inserted into `splits = pre ++ suf`. -/
theorem reborrowSharedBorrow_valStateRel_insert_split
    {S_l : EnvState} {Ω₁ Ω₂ Ω_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ_a ℓ_r : Loan} {τ_bor : Ty}
    {v v_keep v'_f : Val} {pre suf : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    {hv? : Option HLLC.Val}
    (hS_l : S_l.WF)
    (hloan : S_l.Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v'_f (pre ++ (ℓ_a, ℓ_r) :: suf))
    (hfreshLoan : S_l.Ω.FreshLoan ℓ₁)
    (hfresh_r : S_l.Ω.FreshLoan ℓ_r)
    (hne_r1 : ℓ_r ≠ ℓ₁)
    (hne_r_splits : ∀ p ∈ pre ++ suf, ℓ_r ≠ p.2)
    (hfreshAbs : S_l.Ω.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ pre ++ suf, S_l.Ω.FreshLoan p.2)
    (hneSplits : ∀ p ∈ pre ++ suf, p.2 ≠ ℓ₁)
    (hnodupSplits : ((pre ++ suf).map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList (pre ++ suf) Ω₂ Ω_r)
    (hne_1a : ℓ₁ ≠ ℓ_a)
    (hne_ra : ℓ_r ≠ ℓ_a)
    (hne_splits_a : ∀ p ∈ pre ++ suf, p.2 ≠ ℓ_a) :
    ValStateRelEnv (.borrowShr ℓ_a τ_bor) S_l (.borrowShr ℓ_r τ_bor)
      (S_l.stepTo
        (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v'_f] })
        ((bindValSymsOptEnv v'_f hv? S_l.ρ).set
          (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) :=
  reborrowSharedBorrow_valStateRel_mem_split hS_l hloan hpart hfreshLoan hfreshAbs hupd hrew heval
    hnodupInner huniqInner huniq
    (fun p hp => by
      rcases List.mem_append.mp hp with hpre | hcons
      · exact hfreshSplits p (List.mem_append_left _ hpre)
      · rcases List.mem_cons.mp hcons with rfl | hsuf
        · exact hfresh_r
        · exact hfreshSplits p (List.mem_append_right _ hsuf))
    (fun p hp => by
      rcases List.mem_append.mp hp with hpre | hcons
      · exact hneSplits p (List.mem_append_left _ hpre)
      · rcases List.mem_cons.mp hcons with rfl | hsuf
        · exact hne_r1
        · exact hneSplits p (List.mem_append_right _ hsuf))
    (List.nodup_map_snd_insert hnodupSplits hne_r_splits)
    (RewriteBorrowShrList.insert_split_refl ℓ_a ℓ_r hrewSplits)
    (List.mem_append_right pre (.head suf))
    hne_1a
    (fun p hp => by
      rcases List.mem_append.mp hp with hpre | hcons
      · exact hne_splits_a p (List.mem_append_left _ hpre)
      · rcases List.mem_cons.mp hcons with rfl | hsuf
        · exact hne_ra
        · exact hne_splits_a p (List.mem_append_right _ hsuf))

private theorem State.containsBorrowShrRes_set_of_none {Ω : State} {id : Ident} {w : Val} {ℓ : Loan}
    (hnone : Ω id = none) (h : Ω.containsBorrowShrRes ℓ) :
    (Ω.set id w).containsBorrowShrRes ℓ := by
  rcases h with ⟨id', u, hid, hc⟩ | hA
  · have hne : id' ≠ id := fun hEq => by rw [hEq, hnone] at hid; cases hid
    exact Or.inl ⟨id', u, by rw [State.set_ne _ _ hne, hid], hc⟩
  · exact Or.inr hA

/-- Base `ValStateRelEnv` wrapper for `StateRelEnv.reborrowSharedLoan` when the borrow loan `ℓ`
    is identical on both sides. -/
theorem reborrowSharedLoan_valStateRel
    {S_l : EnvState} {Ω₁ Ω₂ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ : Loan} {τ_bor : Ty}
    {v v_keep v_fresh : Val} {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    {hv? : Option HLLC.Val}
    (hS_l : S_l.WF)
    (hlook : S_l.Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
    (hfreshLoan : S_l.Ω.FreshLoan ℓ₁)
    (hfreshAbs : S_l.Ω.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ splits, S_l.Ω.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃)
    (hne_1 : ℓ₁ ≠ ℓ)
    (hne_splits : ∀ p ∈ splits, p.2 ≠ ℓ) :
    ValStateRelEnv (.borrowShr ℓ τ_bor) S_l (.borrowShr ℓ τ_bor)
      (S_l.stepTo
        (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] })
        ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set
          (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) := by
  refine valStateRelEnv_borrowShr_of_step τ_bor hS_l
    (StateRelEnv.reborrowSharedLoan (regions := regions) hlook hpart hfreshLoan hfreshAbs hupd
      hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits)
    (fun x τ hv₀? hx_l => ?_)
  have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
  have hx₁ : Ω₁ (.var x) = none := (State.update_eq_none_iff hlook hupd (.var x)).mpr hx_l
  have hx₂ : Ω₂ (.var x) = none := (hrew.eq_none_iff (.var x)).mp hx₁
  have hnoMut_set :
      Ω₁.set (.var x) (.borrowShr ℓ τ) = Ω₂.set (.var x) (.borrowShr ℓ τ) ∨
      (¬ (Ω₂.set (.var x) (.borrowShr ℓ τ)).containsBorrowShrRes ℓ₀ →
        (Ω₂.set (.var x) (.borrowShr ℓ τ)).FreshLoan ℓ₀) := by
    rcases hnoMut with rfl | hfn
    · exact Or.inl rfl
    · refine Or.inr (fun hno_set => ?_)
      have hne_0 : ℓ₀ ≠ ℓ := fun hEq => by
        subst hEq
        exact hno_set (Or.inl ⟨.var x, .borrowShr ℓ₀ τ, State.set_self Ω₂ (.var x) (.borrowShr ℓ₀ τ),
          by simp [Val.containsBorrowShrRes]⟩)
      have hno₂ : ¬ Ω₂.containsBorrowShrRes ℓ₀ :=
        fun h => hno_set (State.containsBorrowShrRes_set_of_none hx₂ h)
      exact (hfn hno₂).set_borrowShr_of_ne (.var x) hne_0
  refine ⟨_, StateRelEnv.reborrowSharedLoan
    (S_l := S_l.stepTo (S_l.Ω.set (.var x) (.borrowShr ℓ τ)) (S_l.ρ.setOpt (progVar x) hv₀?))
    (regions := regions)
    (by change (S_l.Ω.set (.var x) (.borrowShr ℓ τ)).lookup h_loan = _; rw [State.lookup_set_ne_root _ _ hne, hlook])
    (hpart.set_borrowShr (.var x) ℓ τ)
    (hfreshLoan.set_borrowShr_of_ne (.var x) hne_1)
    hfreshAbs
    (by change (S_l.Ω.set (.var x) (.borrowShr ℓ τ)).update h_loan _ = _; rw [State.update_set_ne_root _ _ _ hne, hupd]; rfl)
    (State.not_containsLoanShr_set_of_false hnoLoanShr (.var x) rfl)
    (hrew.set_ne_root hx₁ (.borrowShr ℓ τ))
    (EvalHoleOrVal.set_fresh_borrowShr τ hS_l hlook huniq heval hx_l)
    hnoMut_set
    hnodupInner ?_
    ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq)
    (fun p hp => (hfreshSplits p hp).set_borrowShr_of_ne (.var x) (hne_splits p hp))
    hneSplits
    hnodupSplits
    (hrewSplits.set_ne_root hx₂ (.borrowShr ℓ τ)),
    lookup?_reborrow_setOpt_progVar v_fresh hv? S_l.ρ absId _ x hv₀?⟩
  intro Ω_c' hupd_c' ℓ' hmem'
  dsimp only [EnvState.stepTo] at hupd_c'
  obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
  rw [State.update_set_ne_root _ _ _ hne, hupd_c] at hupd_c'
  injection hupd_c' with hEq; subst hEq
  obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
  exact ⟨State.not_containsLoanShr_set_of_false h₁ (.var x) rfl,
    State.not_containsLoanMut_set_of_false h₂ (.var x) rfl,
    State.not_containsBorrowMut_set_of_false h₃ (.var x) rfl⟩

theorem reborrowSharedLoan_valStateRel_mem_split
    {S_l : EnvState} {Ω₁ Ω₂ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ_a ℓ_r : Loan} {τ_bor : Ty}
    {v v_keep v_fresh : Val} {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    {hv? : Option HLLC.Val}
    (hS_l : S_l.WF)
    (hlook : S_l.Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
    (hfreshLoan : S_l.Ω.FreshLoan ℓ₁)
    (hfreshAbs : S_l.Ω.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ splits, S_l.Ω.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃)
    (hmem : (ℓ_a, ℓ_r) ∈ splits)
    (hne_1a : ℓ₁ ≠ ℓ_a)
    (hne_splits_a : ∀ p ∈ splits, p.2 ≠ ℓ_a) :
    ValStateRelEnv (.borrowShr ℓ_a τ_bor) S_l (.borrowShr ℓ_r τ_bor)
      (S_l.stepTo
        (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] })
        ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set
          (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) := by
  refine valStateRelEnv_borrowShr_of_step τ_bor hS_l
    (StateRelEnv.reborrowSharedLoan (regions := regions) hlook hpart hfreshLoan hfreshAbs hupd
      hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits)
    (fun x τ hv₀? hx_l => ?_)
  have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
  have hx₁ : Ω₁ (.var x) = none := (State.update_eq_none_iff hlook hupd (.var x)).mpr hx_l
  have hx₂ : Ω₂ (.var x) = none := (hrew.eq_none_iff (.var x)).mp hx₁
  have hnoMut_set :
      Ω₁.set (.var x) (.borrowShr ℓ_a τ) = Ω₂.set (.var x) (.borrowShr ℓ_a τ) ∨
      (¬ (Ω₂.set (.var x) (.borrowShr ℓ_a τ)).containsBorrowShrRes ℓ₀ →
        (Ω₂.set (.var x) (.borrowShr ℓ_a τ)).FreshLoan ℓ₀) := by
    rcases hnoMut with rfl | hfn
    · exact Or.inl rfl
    · refine Or.inr (fun hno_set => ?_)
      have hne_0 : ℓ₀ ≠ ℓ_a := fun hEq => by
        subst hEq
        exact hno_set (Or.inl ⟨.var x, .borrowShr ℓ₀ τ, State.set_self Ω₂ (.var x) (.borrowShr ℓ₀ τ),
          by simp [Val.containsBorrowShrRes]⟩)
      have hno₂ : ¬ Ω₂.containsBorrowShrRes ℓ₀ :=
        fun h => hno_set (State.containsBorrowShrRes_set_of_none hx₂ h)
      exact (hfn hno₂).set_borrowShr_of_ne (.var x) hne_0
  refine ⟨_, StateRelEnv.reborrowSharedLoan
    (S_l := S_l.stepTo (S_l.Ω.set (.var x) (.borrowShr ℓ_a τ)) (S_l.ρ.setOpt (progVar x) hv₀?))
    (regions := regions)
    (by change (S_l.Ω.set (.var x) (.borrowShr ℓ_a τ)).lookup h_loan = _; rw [State.lookup_set_ne_root _ _ hne, hlook])
    (hpart.set_borrowShr (.var x) ℓ_a τ)
    (hfreshLoan.set_borrowShr_of_ne (.var x) hne_1a)
    hfreshAbs
    (by change (S_l.Ω.set (.var x) (.borrowShr ℓ_a τ)).update h_loan _ = _; rw [State.update_set_ne_root _ _ _ hne, hupd]; rfl)
    (State.not_containsLoanShr_set_of_false hnoLoanShr (.var x) rfl)
    (hrew.set_ne_root hx₁ (.borrowShr ℓ_a τ))
    (EvalHoleOrVal.set_fresh_borrowShr τ hS_l hlook huniq heval hx_l)
    hnoMut_set
    hnodupInner ?_
    ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq)
    (fun p hp => (hfreshSplits p hp).set_borrowShr_of_ne (.var x) (hne_splits_a p hp))
    hneSplits
    hnodupSplits
    (RewriteBorrowShrList.mem_split_step hmem hrewSplits hx₂),
    lookup?_reborrow_setOpt_progVar v_fresh hv? S_l.ρ absId _ x hv₀?⟩
  intro Ω_c' hupd_c' ℓ' hmem'
  dsimp only [EnvState.stepTo] at hupd_c'
  obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
  rw [State.update_set_ne_root _ _ _ hne, hupd_c] at hupd_c'
  injection hupd_c' with hEq; subst hEq
  obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
  exact ⟨State.not_containsLoanShr_set_of_false h₁ (.var x) rfl,
    State.not_containsLoanMut_set_of_false h₂ (.var x) rfl,
    State.not_containsBorrowMut_set_of_false h₃ (.var x) rfl⟩

/-- `ValStateRelEnv` wrapper for `StateRelEnv.reborrowSharedLoan` when a new split `(ℓ_a, ℓ_r)`
    is inserted into `splits = pre ++ suf`. -/
theorem reborrowSharedLoan_valStateRel_insert_split
    {S_l : EnvState} {Ω₁ Ω₂ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ_a ℓ_r : Loan} {τ_bor : Ty}
    {v v'_k v_fresh : Val} {pre suf : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    {hv? : Option HLLC.Val}
    (hS_l : S_l.WF)
    (hlook : S_l.Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v'_k v_fresh (pre ++ (ℓ_a, ℓ_r) :: suf))
    (hfreshLoan : S_l.Ω.FreshLoan ℓ₁)
    (hfresh_r : S_l.Ω.FreshLoan ℓ_r)
    (hne_r1 : ℓ_r ≠ ℓ₁)
    (hne_r_splits : ∀ p ∈ pre ++ suf, ℓ_r ≠ p.2)
    (hfreshAbs : S_l.Ω.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ pre ++ suf, S_l.Ω.FreshLoan p.2)
    (hneSplits : ∀ p ∈ pre ++ suf, p.2 ≠ ℓ₁)
    (hnodupSplits : ((pre ++ suf).map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList (pre ++ suf) Ω₂ Ω₃)
    (hne_1a : ℓ₁ ≠ ℓ_a)
    (hne_ra : ℓ_r ≠ ℓ_a)
    (hne_splits_a : ∀ p ∈ pre ++ suf, p.2 ≠ ℓ_a) :
    ValStateRelEnv (.borrowShr ℓ_a τ_bor) S_l (.borrowShr ℓ_r τ_bor)
      (S_l.stepTo
        (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v'_k] })
        ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set
          (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) :=
  reborrowSharedLoan_valStateRel_mem_split hS_l hlook hpart hfreshLoan hfreshAbs hupd
    hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq
    (fun p hp => by
      rcases List.mem_append.mp hp with hpre | hcons
      · exact hfreshSplits p (List.mem_append_left _ hpre)
      · rcases List.mem_cons.mp hcons with rfl | hsuf
        · exact hfresh_r
        · exact hfreshSplits p (List.mem_append_right _ hsuf))
    (fun p hp => by
      rcases List.mem_append.mp hp with hpre | hcons
      · exact hneSplits p (List.mem_append_left _ hpre)
      · rcases List.mem_cons.mp hcons with rfl | hsuf
        · exact hne_r1
        · exact hneSplits p (List.mem_append_right _ hsuf))
    (List.nodup_map_snd_insert hnodupSplits hne_r_splits)
    (RewriteBorrowShrList.insert_split_refl ℓ_a ℓ_r hrewSplits)
    (List.mem_append_right pre (.head suf))
    hne_1a
    (fun p hp => by
      rcases List.mem_append.mp hp with hpre | hcons
      · exact hne_splits_a p (List.mem_append_left _ hpre)
      · rcases List.mem_cons.mp hcons with rfl | hsuf
        · exact hne_ra
        · exact hne_splits_a p (List.mem_append_right _ hsuf))

/-! ### Part 3B: `FreshLoan` Pullback, `toSymbolic` Composition, and Post-Relation Lemmas -/

theorem State.not_containsLoanShr_of_update
    {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanShr ℓ) (hupd : Ω.update h w = some Ω')
    (hw : w.containsLoanShr ℓ = Bool.false) :
    ¬ Ω'.containsLoanShr ℓ := by
  induction h generalizing w Ω' with
  | id i =>
    simp [State.update] at hupd; subst hupd
    exact State.not_containsLoanShr_set_of_false hno i hw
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

theorem RewriteBorrowShr.not_containsLoanShr {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) (hno : ¬ Ω₂.containsLoanShr ℓ) :
    ¬ Ω₁.containsLoanShr ℓ := by
  induction hrew with
  | refl => exact hno
  | step _ hlook_b hupd_b huniq_b ih =>
    exact ih (State.not_containsLoanShr_of_update hno
      (State.update_inv_of_uniqueAbsIn huniq_b hlook_b hupd_b) rfl)

theorem RewriteBorrowShrRes.not_containsLoanShr {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) (hno : ¬ Ω₂.containsLoanShr ℓ) :
    ¬ Ω₁.containsLoanShr ℓ := by
  induction hrew with
  | refl => exact hno
  | stepShr _ hlook_b hupd_b huniq_b ih =>
    exact ih (State.not_containsLoanShr_of_update hno
      (State.update_inv_of_uniqueAbsIn huniq_b hlook_b hupd_b) rfl)
  | stepRes _ hlook_b hupd_b huniq_b ih =>
    exact ih (State.not_containsLoanShr_of_update hno
      (State.update_inv_of_uniqueAbsIn huniq_b hlook_b hupd_b) rfl)

theorem RewriteBorrowShrList.not_containsLoanShr {splits : List (Loan × Loan)} {ℓ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) (hno : ¬ Ω₂.containsLoanShr ℓ) :
    ¬ Ω₁.containsLoanShr ℓ := by
  induction hrew with
  | nil _ => exact hno
  | cons hstep _ ih => exact hstep.not_containsLoanShr (ih hno)

theorem RewriteBorrowShr.freshLoan_of_ne {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) (hfresh : Ω₂.FreshLoan ℓ) (hne : ℓ ≠ ℓ₀) :
    Ω₁.FreshLoan ℓ := by
  induction hrew with
  | refl => exact hfresh
  | step _ hlook_b hupd_b huniq_b ih =>
    exact ih (hfresh.of_update (State.update_inv_of_uniqueAbsIn huniq_b hlook_b hupd_b)
      (by simp [Val.containsLoan, hne]))

theorem RewriteBorrowShrRes.freshLoan_of_ne {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) (hfresh : Ω₂.FreshLoan ℓ) (hne : ℓ ≠ ℓ₀) :
    Ω₁.FreshLoan ℓ := by
  induction hrew with
  | refl => exact hfresh
  | stepShr _ hlook_b hupd_b huniq_b ih =>
    exact ih (hfresh.of_update (State.update_inv_of_uniqueAbsIn huniq_b hlook_b hupd_b)
      (by simp [Val.containsLoan, hne]))
  | stepRes _ hlook_b hupd_b huniq_b ih =>
    exact ih (hfresh.of_update (State.update_inv_of_uniqueAbsIn huniq_b hlook_b hupd_b)
      (by simp [Val.containsLoan, hne]))

theorem RewriteBorrowShrList.freshLoan_of_ne {splits : List (Loan × Loan)} {ℓ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) (hfresh : Ω₂.FreshLoan ℓ)
    (hne : ∀ p ∈ splits, ℓ ≠ p.1) :
    Ω₁.FreshLoan ℓ := by
  induction hrew with
  | nil _ => exact hfresh
  | cons hstep _ ih =>
    exact hstep.freshLoan_of_ne
      (ih hfresh (fun q hq => hne q (List.mem_cons_of_mem _ hq)))
      (hne _ List.mem_cons_self)

private theorem Val.containsLoan_false_of_isPlainVal_priv {v : Val} (hplain : v.isPlainVal = Bool.true) (ℓ : Loan) :
    v.containsLoan ℓ = Bool.false := by
  induction v with
  | lit _ | sym _ _ => rfl
  | bot _ | borrowShr _ | borrowRes _ | borrowMut _ _ | loanShr _ _ | loanMut _ _ | ignored _ =>
    simp [Val.isPlainVal] at hplain
  | left _ _ ih | right _ _ ih => exact ih hplain
  | pair a b iha ihb =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hplain
    simp [Val.containsLoan, iha hplain.1, ihb hplain.2]

theorem SharedReborrowVal.mem_allLoansShr_sub {Ω : State}
    {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω v v_k v_f splits)
    {ℓ : Loan} (hmem : ℓ ∈ v.allLoansShr) :
    ℓ ∈ v_k.allLoansShr ∨ ℓ ∈ v_f.allLoansShr := by
  induction hpart with
  | lit _ | borrowShr _ => cases hmem
  | sym hplain _ _ _ =>
    have hcon := Val.containsLoan_true_of_mem_allLoansShr hmem
    rw [Val.containsLoan_false_of_isPlainVal_priv hplain] at hcon
    cases hcon
  | left _ _ ih | right _ _ ih => exact ih hmem
  | pair _ _ _ iha ihb =>
    simp only [Val.allLoansShr, List.mem_append] at hmem ⊢
    rcases hmem with ha | hb
    · rcases iha ha with hka | hfa
      · exact Or.inl (Or.inl hka)
      · exact Or.inr (Or.inl hfa)
    · rcases ihb hb with hkb | hfb
      · exact Or.inl (Or.inr hkb)
      · exact Or.inr (Or.inr hfb)
  | loanShr_keep _ ih =>
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact Or.inl List.mem_cons_self
    · rcases ih hrest with hk | hf
      · exact Or.inl (List.mem_cons_of_mem _ hk)
      · exact Or.inr hf
  | loanShr_fresh _ ih =>
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact Or.inr List.mem_cons_self
    · rcases ih hrest with hk | hf
      · exact Or.inl hk
      · exact Or.inr (List.mem_cons_of_mem _ hf)
  | loanShr_split_keep _ ih =>
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact Or.inl List.mem_cons_self
    · rcases ih hrest with hk | hf
      · exact Or.inl (List.mem_cons_of_mem _ hk)
      · exact Or.inr (List.mem_cons_of_mem _ hf)
  | loanShr_split_fresh _ ih =>
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact Or.inr List.mem_cons_self
    · rcases ih hrest with hk | hf
      · exact Or.inl (List.mem_cons_of_mem _ hk)
      · exact Or.inr (List.mem_cons_of_mem _ hf)

theorem SharedReborrowVal.snd_mem_allLoansShr {Ω : State}
    {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω v v_k v_f splits)
    {p : Loan × Loan} (hp : p ∈ splits) :
    p.2 ∈ v_k.allLoansShr ∨ p.2 ∈ v_f.allLoansShr := by
  induction hpart with
  | lit _ | borrowShr _ | sym _ _ _ _ => cases hp
  | left _ _ ih | right _ _ ih => exact ih hp
  | pair _ _ _ iha ihb =>
    simp only [Val.allLoansShr, List.mem_append]
    rcases List.mem_append.mp hp with hpa | hpb
    · rcases iha hpa with hk | hf
      · exact Or.inl (Or.inl hk)
      · exact Or.inr (Or.inl hf)
    · rcases ihb hpb with hk | hf
      · exact Or.inl (Or.inr hk)
      · exact Or.inr (Or.inr hf)
  | loanShr_keep _ ih =>
    rcases ih hp with hk | hf
    · exact Or.inl (List.mem_cons_of_mem _ hk)
    · exact Or.inr hf
  | loanShr_fresh _ ih =>
    rcases ih hp with hk | hf
    · exact Or.inl hk
    · exact Or.inr (List.mem_cons_of_mem _ hf)
  | loanShr_split_keep _ ih =>
    rcases List.mem_cons.mp hp with rfl | hrest
    · exact Or.inr List.mem_cons_self
    · rcases ih hrest with hk | hf
      · exact Or.inl (List.mem_cons_of_mem _ hk)
      · exact Or.inr (List.mem_cons_of_mem _ hf)
  | loanShr_split_fresh _ ih =>
    rcases List.mem_cons.mp hp with rfl | hrest
    · exact Or.inl List.mem_cons_self
    · rcases ih hrest with hk | hf
      · exact Or.inl (List.mem_cons_of_mem _ hk)
      · exact Or.inr (List.mem_cons_of_mem _ hf)

theorem SharedReborrowVal.containsLoan_false_of_keep_of_fresh {Ω : State}
    {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω v v_k v_f splits) {ℓ : Loan}
    (hk : v_k.containsLoan ℓ = Bool.false)
    (hf : v_f.containsLoan ℓ = Bool.false) :
    v.containsLoan ℓ = Bool.false := by
  induction hpart with
  | lit _ | borrowShr _ => exact hk
  | sym hplain _ _ _ => exact Val.containsLoan_false_of_isPlainVal_priv hplain ℓ
  | left _ _ ih | right _ _ ih => exact ih hk hf
  | pair _ _ _ iha ihb =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hk hf ⊢
    exact ⟨iha hk.1 hf.1, ihb hk.2 hf.2⟩
  | loanShr_keep _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hk ⊢
    exact ⟨hk.1, ih hk.2 hf⟩
  | loanShr_fresh _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hf ⊢
    exact ⟨hf.1, ih hk hf.2⟩
  | loanShr_split_keep _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hk hf ⊢
    exact ⟨hk.1, ih hk.2 hf.2⟩
  | loanShr_split_fresh _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hk hf ⊢
    exact ⟨hf.1, ih hk.2 hf.2⟩

theorem State.FreshLoan.of_pushAbs {Ω : State} {A : RegionAbs} {ℓ : Loan}
    (hfresh : (Ω.pushAbs A).FreshLoan ℓ) :
    Ω.FreshLoan ℓ ∧ A.containsLoan ℓ = Bool.false := by
  refine ⟨?_, ?_⟩
  · rintro (⟨id, v, hlook, hcon⟩ | ⟨B, hB, hcon⟩)
    · exact hfresh (Or.inl ⟨id, v, hlook, hcon⟩)
    · exact hfresh (Or.inr ⟨B, List.mem_append_left _ hB, hcon⟩)
  · rcases Bool.eq_false_or_eq_true (A.containsLoan ℓ) with ht | hf
    · exfalso
      exact hfresh (Or.inr ⟨A, List.mem_append_right _ List.mem_cons_self, ht⟩)
    · exact hf

theorem reborrowSharedBorrow_freshLoan_of_pushAbs
    {Ω_l Ω₁ Ω₂ Ω_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ_r : Loan} {τ₀ : Ty}
    {v v_keep v_fresh : Val} {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    (hloan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hfresh_push : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ τ₀, .loanShr ℓ₁ v_fresh] }).FreshLoan ℓ_r) :
    Ω_l.FreshLoan ℓ_r ∧ ℓ_r ≠ ℓ₀ ∧ ℓ_r ≠ ℓ₁ ∧ (∀ p ∈ splits, ℓ_r ≠ p.1) ∧ (∀ p ∈ splits, ℓ_r ≠ p.2) := by
  obtain ⟨hfresh_r, hA_no⟩ := hfresh_push.of_pushAbs
  simp only [RegionAbs.containsLoan, List.any_cons, List.any_nil, Bool.or_false,
    Val.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hA_no
  obtain ⟨hne_0, hne_1, hvf_no⟩ := hA_no
  have hlook₁ : Ω₁.lookup h_loan = some (.loanShr ℓ₀ v_keep) := State.lookup_of_update hupd
  have hno_shr₁ : ¬ Ω₁.containsLoanShr ℓ_r :=
    hrew.not_containsLoanShr (hrewSplits.not_containsLoanShr hfresh_r.not_containsLoanShr)
  have hvk_no_shr : v_keep.containsLoanShr ℓ_r = Bool.false := by
    have h := Val.containsLoanShr_false_of_lookup_not_containsLoanShr hlook₁ hno_shr₁
    simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at h
    exact h.2
  have hnot_vk : ℓ_r ∉ v_keep.allLoansShr := by
    intro hm
    have hc := Val.mem_allLoansShr_iff.mp hm
    rw [hvk_no_shr] at hc; cases hc
  have hnot_vf : ℓ_r ∉ v_fresh.allLoansShr := by
    intro hm
    have hc := Val.containsLoan_true_of_mem_allLoansShr hm
    rw [hvf_no] at hc; cases hc
  have hne_fst : ∀ p ∈ splits, ℓ_r ≠ p.1 := by
    intro p hp hEq
    subst hEq
    rcases hpart.mem_allLoansShr_sub (hpart.fst_mem_allLoansShr hp) with hk | hf
    · exact hnot_vk hk
    · exact hnot_vf hf
  have hne_snd : ∀ p ∈ splits, ℓ_r ≠ p.2 := by
    intro p hp hEq
    subst hEq
    rcases hpart.snd_mem_allLoansShr hp with hk | hf
    · exact hnot_vk hk
    · exact hnot_vf hf
  have hfresh₁ : Ω₁.FreshLoan ℓ_r :=
    hrew.freshLoan_of_ne (hrewSplits.freshLoan_of_ne hfresh_r hne_fst) hne_0
  have hvk_no : v_keep.containsLoan ℓ_r = Bool.false := by
    have h := Val.containsLoan_false_of_lookup_freshLoan_priv hlook₁ hfresh₁
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at h
    exact h.2
  have hv_no : v.containsLoan ℓ_r = Bool.false :=
    hpart.containsLoan_false_of_keep_of_fresh hvk_no hvf_no
  have hfresh_l : Ω_l.FreshLoan ℓ_r :=
    hfresh₁.of_update (State.update_inv_of_uniqueAbsIn huniq hloan hupd)
      (by simp [Val.containsLoan, hne_0, hv_no])
  exact ⟨hfresh_l, hne_0, hne_1, hne_fst, hne_snd⟩

theorem reborrowSharedLoan_freshLoan_of_pushAbs
    {Ω_l Ω₁ Ω₂ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ_r : Loan} {τ₁ : Ty}
    {v v_keep v_fresh : Val} {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃)
    (hfresh_push : (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ τ₁, .loanShr ℓ₀ v_keep] }).FreshLoan ℓ_r) :
    Ω_l.FreshLoan ℓ_r ∧ ℓ_r ≠ ℓ₀ ∧ ℓ_r ≠ ℓ₁ ∧ (∀ p ∈ splits, ℓ_r ≠ p.1) ∧ (∀ p ∈ splits, ℓ_r ≠ p.2) := by
  obtain ⟨hfresh₃, hA_no⟩ := hfresh_push.of_pushAbs
  simp only [RegionAbs.containsLoan, List.any_cons, List.any_nil, Bool.or_false,
    Val.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hA_no
  obtain ⟨hne_1, hne_0, hvk_no⟩ := hA_no
  have hlook₁ : Ω₁.lookup h_loan = some (.loanShr ℓ₁ v_fresh) := State.lookup_of_update hupd
  have hno_shr₁ : ¬ Ω₁.containsLoanShr ℓ_r :=
    hrew.not_containsLoanShr (hrewSplits.not_containsLoanShr hfresh₃.not_containsLoanShr)
  have hvf_no_shr : v_fresh.containsLoanShr ℓ_r = Bool.false := by
    have h := Val.containsLoanShr_false_of_lookup_not_containsLoanShr hlook₁ hno_shr₁
    simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at h
    exact h.2
  have hnot_vf : ℓ_r ∉ v_fresh.allLoansShr := by
    intro hm
    have hc := Val.mem_allLoansShr_iff.mp hm
    rw [hvf_no_shr] at hc; cases hc
  have hnot_vk : ℓ_r ∉ v_keep.allLoansShr := by
    intro hm
    have hc := Val.containsLoan_true_of_mem_allLoansShr hm
    rw [hvk_no] at hc; cases hc
  have hne_fst : ∀ p ∈ splits, ℓ_r ≠ p.1 := by
    intro p hp hEq
    subst hEq
    rcases hpart.mem_allLoansShr_sub (hpart.fst_mem_allLoansShr hp) with hk | hf
    · exact hnot_vk hk
    · exact hnot_vf hf
  have hne_snd : ∀ p ∈ splits, ℓ_r ≠ p.2 := by
    intro p hp hEq
    subst hEq
    rcases hpart.snd_mem_allLoansShr hp with hk | hf
    · exact hnot_vk hk
    · exact hnot_vf hf
  have hfresh₁ : Ω₁.FreshLoan ℓ_r :=
    hrew.freshLoan_of_ne (hrewSplits.freshLoan_of_ne hfresh₃ hne_fst) hne_0
  have hvf_no : v_fresh.containsLoan ℓ_r = Bool.false := by
    have h := Val.containsLoan_false_of_lookup_freshLoan_priv hlook₁ hfresh₁
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at h
    exact h.2
  have hv_no : v.containsLoan ℓ_r = Bool.false :=
    hpart.containsLoan_false_of_keep_of_fresh hvk_no hvf_no
  have hfresh_l : Ω_l.FreshLoan ℓ_r :=
    hfresh₁.of_update (State.update_inv_of_uniqueAbsIn huniq hlook hupd)
      (by simp [Val.containsLoan, hne_0, hv_no])
  exact ⟨hfresh_l, hne_0, hne_1, hne_fst, hne_snd⟩

theorem Hole.append_ne_step_loanShr {h₀ : Hole} {vh : ValHole}
    (hne : vh ≠ .here) (hnotEnd : ¬ Hole.ValHole.EndsWithLoanShr vh) :
    ∀ (h' : Hole), h₀.append vh ≠ h'.step .loanShr := by
  cases vh with
  | here => exact False.elim (hne rfl)
  | step vh₀ δ =>
    intro h' hEq
    rw [Hole.append_step] at hEq
    injection hEq with _ hδ
    exact hnotEnd ⟨vh₀, hδ ▸ rfl⟩

theorem bindValSymsEnv_of_wrap_loanShr {v v' u : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hupd : v.update vh (.loanShr ℓ u) = some v')
    (hv : HLLC.Val) (ρ : HLLCEnv) :
    bindValSymsEnv v' hv ρ = bindValSymsEnv v hv ρ := by
  induction v generalizing vh v' hv ρ with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd
      subst hlook; subst hupd; rfl
    · cases δ₀ <;> simp [Val.lookup_prepend_eq] at hlook
  | left v₀ τ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd
      subst hlook; subst hupd; rfl
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook
      rw [Val.update_prepend_eq] at hupd; simp only [Option.map_eq_some_iff] at hupd
      obtain ⟨v₀', hupd₀, rfl⟩ := hupd
      cases hv <;> simp [bindValSymsEnv, ih hlook hupd₀, Val.ty_of_update hlook hupd₀ rfl]
  | right v₀ τ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd
      subst hlook; subst hupd; rfl
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook
      rw [Val.update_prepend_eq] at hupd; simp only [Option.map_eq_some_iff] at hupd
      obtain ⟨v₀', hupd₀, rfl⟩ := hupd
      cases hv <;> simp [bindValSymsEnv, ih hlook hupd₀, Val.ty_of_update hlook hupd₀ rfl]
  | borrowMut ℓ₀ v₀ ih | loanShr ℓ₀ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd
      subst hlook; subst hupd; rfl
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook
      rw [Val.update_prepend_eq] at hupd; simp only [Option.map_eq_some_iff] at hupd
      obtain ⟨v₀', hupd₀, rfl⟩ := hupd
      exact ih hlook hupd₀ hv ρ
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd
      subst hlook; subst hupd; rfl
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook
      · rw [Val.update_prepend_eq] at hupd; simp only [Option.map_eq_some_iff] at hupd
        obtain ⟨a', hupda, rfl⟩ := hupd
        cases hv <;> simp [bindValSymsEnv, iha hlook hupda, Val.ty_of_update hlook hupda rfl]
      · rw [Val.update_prepend_eq] at hupd; simp only [Option.map_eq_some_iff] at hupd
        obtain ⟨b', hupdb, rfl⟩ := hupd
        cases hv <;> simp [bindValSymsEnv, ihb hlook hupdb, Val.ty_of_update hlook hupdb rfl]

theorem bindValSymsOptEnv_of_wrap_loanShr {v v' u : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hupd : v.update vh (.loanShr ℓ u) = some v')
    (hv? : Option HLLC.Val) (ρ : HLLCEnv) :
    bindValSymsOptEnv v' hv? ρ = bindValSymsOptEnv v hv? ρ := by
  unfold bindValSymsOptEnv
  rw [Val.ty_of_update hlook hupd rfl]
  exact bindValSymsEnv_of_wrap_loanShr hlook hupd _ ρ

theorem EvalVal.of_wrap_loanShr {Ω : State} {ρ : HLLCEnv} {v v' u : Val} {vh : ValHole}
    {ℓ : Loan} {out : Option HLLC.Val}
    (hlook : v.lookup vh = some u) (hupd : v.update vh (.loanShr ℓ u) = some v')
    (hev : EvalVal Ω ρ v out) : EvalVal Ω ρ v' out := by
  induction v generalizing vh v' out with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd
      subst hlook; subst hupd; exact .loanShr ℓ hev
    · cases δ₀ <;> simp [Val.lookup_prepend_eq] at hlook
  | left v₀ τ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd
      subst hlook; subst hupd; exact .loanShr ℓ hev
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook
      rw [Val.update_prepend_eq] at hupd; simp only [Option.map_eq_some_iff] at hupd
      obtain ⟨v₀', hupd₀, rfl⟩ := hupd
      cases hev with | left _ h₀ => exact .left τ (ih hlook hupd₀ h₀)
  | right v₀ τ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd
      subst hlook; subst hupd; exact .loanShr ℓ hev
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook
      rw [Val.update_prepend_eq] at hupd; simp only [Option.map_eq_some_iff] at hupd
      obtain ⟨v₀', hupd₀, rfl⟩ := hupd
      cases hev with | right _ h₀ => exact .right τ (ih hlook hupd₀ h₀)
  | borrowMut ℓ₀ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd
      subst hlook; subst hupd; exact .loanShr ℓ hev
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook
      rw [Val.update_prepend_eq] at hupd; simp only [Option.map_eq_some_iff] at hupd
      obtain ⟨v₀', hupd₀, rfl⟩ := hupd
      cases hev with | borrowMut _ h₀ => exact .borrowMut ℓ₀ (ih hlook hupd₀ h₀)
  | loanShr ℓ₀ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd
      subst hlook; subst hupd; exact .loanShr ℓ hev
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook
      rw [Val.update_prepend_eq] at hupd; simp only [Option.map_eq_some_iff] at hupd
      obtain ⟨v₀', hupd₀, rfl⟩ := hupd
      cases hev with | loanShr _ h₀ => exact .loanShr ℓ₀ (ih hlook hupd₀ h₀)
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd
      subst hlook; subst hupd; exact .loanShr ℓ hev
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook
      · rw [Val.update_prepend_eq] at hupd; simp only [Option.map_eq_some_iff] at hupd
        obtain ⟨a', hupda, rfl⟩ := hupd
        cases hev with | pair ha hb => exact .pair (iha hlook hupda ha) hb
      · rw [Val.update_prepend_eq] at hupd; simp only [Option.map_eq_some_iff] at hupd
        obtain ⟨b', hupdb, rfl⟩ := hupd
        cases hev with | pair ha hb => exact .pair ha (ihb hlook hupdb hb)

theorem wf_and_evalHoleOrVal_of_wrap_sub_loanShr
    {S_l : EnvState} {Ω'_l : State} {h_loan : Hole} {ℓ₀ ℓ_r : Loan}
    {v v_keep v_fresh v'_l w_l : Val} {vh_l : ValHole}
    {splits : List (Loan × Loan)} {hv? : Option HLLC.Val}
    (hS_l : S_l.WF)
    (hloan : S_l.Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hlook_l : v.lookup vh_l = some w_l)
    (hupd_l : v.update vh_l (.loanShr ℓ_r w_l) = some v'_l)
    (hlook_full : S_l.Ω.lookup ((h_loan.step .loanShr).append vh_l) = some w_l)
    (hupd_full : S_l.Ω.update ((h_loan.step .loanShr).append vh_l) (.loanShr ℓ_r w_l) = some Ω'_l)
    (hfresh_r : S_l.Ω.FreshLoan ℓ_r)
    (hnotLoan_l : ∀ ℓ w, w_l ≠ .loanShr ℓ w)
    (hnotStep_l : ∀ (h' : Hole), (h_loan.step .loanShr).append vh_l ≠ h'.step .loanShr) :
    (S_l.stepTo Ω'_l S_l.ρ).WF ∧
      ∃ hv_v, hv? = some hv_v ∧
        EvalVal Ω'_l S_l.ρ v'_l (some hv_v) ∧
        EvalHoleOrVal Ω'_l S_l.ρ h_loan v'_l hv? := by
  have huniq_sub : ((h_loan.step .loanShr).append vh_l).UniqueAbsIn S_l.Ω :=
    huniq.of_absId?_eq (by simp)
  have hcan_l : w_l.canTakeImmBor = Bool.true :=
    Val.canTakeImmBor_of_lookup_priv hpart.canTakeImmBor_left_priv hlook_l
  have hS'_l : (S_l.stepTo Ω'_l S_l.ρ).WF :=
    (StateRelEnv.freshSharedLoan hlook_full hfresh_r hupd_full hnotLoan_l huniq_sub hnotStep_l hcan_l).preserves_wf hS_l
  have hf₀ := State.findSharedLoanVal?_of_lookup_loanShr (hS_l.uniqueLoanShr ℓ₀) hloan huniq
  obtain ⟨hv_v, hev_v⟩ := hS_l.evalVal_of_findSharedLoanVal? hf₀
  cases EvalHoleOrVal.of_evalVal_some hev_v heval
  have hpres : SharedLoansEvalPreserved S_l (S_l.stepTo Ω'_l S_l.ρ) :=
    SharedLoansEvalPreserved.of_hole_update_sub hS_l hS'_l.uniqueLoanShr hlook_full hupd_full huniq_sub
      (fun _ _ => rfl)
      (fun ℓ _ hbor hfu => by
        have hne : ℓ_r ≠ ℓ := fun he => hfresh_r.not_loans_and_mutBor.1 (he ▸ hS_l.wf_Ω.borrowShrResHasLoan ℓ hbor)
        simp [Val.findSharedLoan?, beq_false_of_ne hne, hfu])
      (.inr fun _ _ hev_u => .loanShr ℓ_r hev_u)
  have hev_v'_l : EvalVal Ω'_l S_l.ρ v'_l (some hv_v) :=
    EvalVal.of_wrap_loanShr hlook_l hupd_l
      (hev_v.frame (S₂ := S_l.stepTo Ω'_l S_l.ρ) (fun _ _ => rfl)
        (fun ℓ' hb => containsBorrowShrRes_of_findSharedLoanVal? hf₀ hb) hpres)
  exact ⟨hS'_l, hv_v, rfl, hev_v'_l, EvalHoleOrVal.of_evalVal_some_val Ω'_l S_l.ρ h_loan hev_v'_l⟩

theorem valStateRelEnv_borrowShr_of_live_step
    {S_l S_r : EnvState} {ℓ_l ℓ_r : Loan} (τ_bor : Ty)
    (hS_l : S_l.WF)
    (hrel_base : ∃ ρ_b,
      StateRelEnv S_l (S_r.stepTo S_r.Ω ρ_b) ∧
      ∀ y, (∀ σ', y = symVar σ' → ¬ S_r.Ω.FreshSym σ') → ρ_b.lookup? y = S_r.ρ.lookup? y)
    (hstep : ∀ (x : Var) (τ : Ty) (hv₀? : Option HLLC.Val),
      S_l (.var x) = none →
      ∃ ρ_mid,
        StateRelEnv
          (S_l.stepTo (S_l.Ω.set (.var x) (.borrowShr ℓ_l τ)) (S_l.ρ.setOpt (progVar x) hv₀?))
          (S_r.stepTo (S_r.Ω.set (.var x) (.borrowShr ℓ_r τ)) ρ_mid) ∧
        ∀ y, (∀ σ', y = symVar σ' → ¬ S_r.Ω.FreshSym σ') →
          ρ_mid.lookup? y = (S_r.ρ.setOpt (progVar x) hv₀?).lookup? y) :
    ValStateRelEnv (.borrowShr ℓ_l τ_bor) S_l (.borrowShr ℓ_r τ_bor) S_r := by
  obtain ⟨ρ_b, hrel_b, hlook_b⟩ := hrel_base
  have hS_rb : (S_r.stepTo S_r.Ω ρ_b).WF := hrel_b.preserves_wf hS_l
  have hS_r : S_r.WF := by
    refine (StateRelEnv.envEquiv (Ω := S_r.Ω) (ρ₀ := ρ_b) (ρ₁ := S_r.ρ)
      (fun σ hnot => ?_) (fun A hA => ?_) (fun id w hid hnb => ?_)
      (fun idx => hlook_b (tmpVar idx) (fun σ' h => False.elim (symVar_ne_tmpVar σ' idx h.symm)))).preserves_wf hS_rb
    · obtain ⟨hv_s, hs_b⟩ := hS_rb.toRhoWF.sym_bound σ hnot
      exact ⟨hv_s, hs_b, (hlook_b (symVar σ) (fun _ h => symVar_inj.mp h ▸ hnot)).symm.trans hs_b⟩
    · obtain ⟨x₀, b₀, hb_b⟩ := hS_rb.toRhoWF.abs_bound A hA
      exact ⟨x₀, b₀, x₀, b₀, hb_b,
        (hlook_b (backVar A.absId) (fun σ' h => False.elim (symVar_ne_backVar σ' A.absId h.symm))).symm.trans hb_b,
        .refl _⟩
    · obtain ⟨hv_id, hid_b, hev_id⟩ := hS_rb.val_coherent id w hid hnb
      exact ⟨hv_id, hv_id, hid_b,
        (hlook_b (identToHLLC id) (fun σ' h => False.elim (identToHLLC_ne_symVar id σ' h))).symm.trans hid_b,
        ValLiveAgree.of_evalValWithPrev hev_id⟩
  intro x hv₀? hv₁? hx_l hx_r hev₀ hev₁
  cases hev₀ with
  | @borrowShr _ _ w₀ _ hfind₀ hw₀ =>
    obtain ⟨hv₀, hw₀'⟩ := hS_l.evalVal_of_findSharedLoanVal? hfind₀
    cases hw₀.det hw₀'
    have hS_lx : (S_l.stepTo (S_l.Ω.set (.var x) (.borrowShr ℓ_l w₀.ty)) (S_l.ρ.set (progVar x) hv₀)).WF :=
      hS_l.set_fresh_borrowShr hx_l hfind₀ hw₀'
    obtain ⟨ρ_mid_w, hrel_w, hlook_w⟩ := hstep x w₀.ty (some hv₀) hx_l
    have hS_rw : (S_r.stepTo (S_r.Ω.set (.var x) (.borrowShr ℓ_r w₀.ty)) ρ_mid_w).WF :=
      hrel_w.preserves_wf hS_lx
    obtain ⟨hv_x, hlook_x, hev_x⟩ :=
      hS_rw.val_coherent (.var x) (.borrowShr ℓ_r w₀.ty) (State.set_self ..) rfl
    have hhv_x : hv_x = hv₀ := by
      have h1 := (hlook_w (progVar x) (fun σ' h => False.elim (progVar_ne_symVar x σ' h))).symm.trans hlook_x
      simp only [HLLCEnv.setOpt, HLLCEnv.lookup?_set_self, Option.some.injEq] at h1
      exact h1.symm
    subst hhv_x
    cases hev_x with
    | @borrowShr _ _ _ w₁ _ hfind_rx hw_rx =>
      have hf_r_eq : ∀ ℓ', (S_r.Ω.set (.var x) (.borrowShr ℓ_r w₀.ty)).findSharedLoanVal? ℓ' =
          S_r.Ω.findSharedLoanVal? ℓ' :=
        fun ℓ' => State.findSharedLoanVal?_eq_of_set_no_loanShr (hS_r.uniqueLoanShr ℓ')
          (fun _ hw => by cases hx_r.symm.trans hw) rfl
      have hfind_r : S_r.Ω.findSharedLoanVal? ℓ_r = some w₁ := (hf_r_eq ℓ_r).symm.trans hfind_rx
      have hw₁_r : EvalVal S_r.Ω S_r.ρ w₁ (some hv_x) :=
        (hw_rx.congr_findSharedLoanVal?_eq (fun ℓ' => (hf_r_eq ℓ').symm)).congr_sym
          (fun _ h hf => hf (EnvState.containsSym_of_findSharedLoanVal? hfind_r h))
          (fun σ hnot => (hlook_w (symVar σ) (fun _ h => symVar_inj.mp h ▸ hnot)).trans
            (HLLCEnv.lookup?_set_ne S_r.ρ (progVar_ne_symVar x σ).symm hv_x))
      have hev₁' : EvalVal S_r.Ω S_r.ρ (.borrowShr ℓ_r τ_bor) (some hv_x) :=
        .borrowShr τ_bor hfind_r hw₁_r
      cases hev₁.det hev₁'
      obtain ⟨ρ_mid, hrel_t, hlook_t⟩ := hstep x τ_bor (some hv_x) hx_l
      refine hrel_t.trans (StateRelEnv.envEquiv (fun σ hnot => ?_) (fun A hA => ?_)
        (fun id w hid hnb => ?_)
        (fun idx => hlook_t (tmpVar idx) (fun σ' h => False.elim (symVar_ne_tmpVar σ' idx h.symm))))
      · rcases EnvState.containsSym_set (Classical.not_not.mp hnot) with hc | hΩ_r
        · cases hc
        · have hnot_r : ¬ S_r.Ω.FreshSym σ := fun hf => hf hΩ_r
          obtain ⟨hv_s, hs_r⟩ := hS_r.toRhoWF.sym_bound σ hnot_r
          have hs₁ : (S_r.ρ.set (progVar x) hv_x).lookup? (symVar σ) = some hv_s :=
            (HLLCEnv.lookup?_set_ne S_r.ρ (progVar_ne_symVar x σ).symm hv_x).trans hs_r
          exact ⟨hv_s, (hlook_t (symVar σ) (fun _ h => symVar_inj.mp h ▸ hnot_r)).trans hs₁, hs₁⟩
      · obtain ⟨x₀, b₀, hb_r⟩ := hS_r.toRhoWF.abs_bound A hA
        have hb₁ : (S_r.ρ.set (progVar x) hv_x).lookup? (backVar A.absId) = some (.lam x₀ b₀) :=
          (HLLCEnv.lookup?_set_ne S_r.ρ (progVar_ne_backVar x A.absId).symm hv_x).trans hb_r
        exact ⟨x₀, b₀, x₀, b₀,
          (hlook_t (backVar A.absId) (fun σ' h => False.elim (symVar_ne_backVar σ' A.absId h.symm))).trans hb₁,
          hb₁, .refl _⟩
      · by_cases he : id = .var x
        · subst he; rw [State.set_self] at hid; injection hid with hw; subst hw
          have hx₁ : (S_r.ρ.set (progVar x) hv_x).lookup? (progVar x) = some hv_x :=
            HLLCEnv.lookup?_set_self S_r.ρ (progVar x) hv_x
          exact ⟨hv_x, hv_x,
            (hlook_t (progVar x) (fun σ' h => False.elim (progVar_ne_symVar x σ' h))).trans hx₁,
            hx₁, .borrowShr ℓ_r τ_bor hv_x⟩
        · rw [State.set_ne _ _ he] at hid
          obtain ⟨hv_id, hid_r, hev_id⟩ := hS_r.val_coherent id w hid hnb
          have hid₁ : (S_r.ρ.set (progVar x) hv_x).lookup? (identToHLLC id) = some hv_id :=
            (HLLCEnv.lookup?_set_ne S_r.ρ (mt identToHLLC_inj.mp he) hv_x).trans hid_r
          exact ⟨hv_id, hv_id,
            (hlook_t (identToHLLC id) (fun σ' h => False.elim (identToHLLC_ne_symVar id σ' h))).trans hid₁,
            hid₁, ValLiveAgree.of_evalValWithPrev hev_id⟩

private theorem lookup?_bindValSymsEnv_of_containsSym_false_priv {v : Val} (hv : HLLC.Val) (ρ : HLLCEnv)
    {σ : SymId} (hc : v.containsSym σ = Bool.false) :
    (bindValSymsEnv v hv ρ).lookup? (symVar σ) = ρ.lookup? (symVar σ) := by
  induction v generalizing hv ρ with
  | sym σ' _ =>
    simp only [Val.containsSym] at hc
    have hne : symVar σ ≠ symVar σ' := mt symVar_inj.mp (fun he => by subst he; simp at hc)
    simp [bindValSymsEnv, HLLCEnv.lookup?_set, hne]
  | pair a b iha ihb =>
    simp only [Val.containsSym, Bool.or_eq_false_iff] at hc
    cases hv <;> simp [bindValSymsEnv, ihb _ _ hc.2, iha _ _ hc.1]
  | left a _ ih | right a _ ih => cases hv <;> exact ih _ _ hc
  | borrowMut _ a ih | loanShr _ a ih => exact ih _ _ hc
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl

private theorem SharedReborrowVal.freshSym_of_containsSym_fresh_priv {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (hpart : SharedReborrowVal Ω v v_k v_f splits)
    {σ : SymId} (hc : v_f.containsSym σ = Bool.true) : Ω.FreshSym σ := by
  induction hpart with
  | lit _ | borrowShr _ _ => simp [Val.containsSym] at hc
  | sym _ hfresh => simp only [Val.containsSym, beq_iff_eq] at hc; subst hc; exact hfresh
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih => exact ih hc
  | pair _ _ _ iha ihb =>
    simp only [Val.containsSym, Bool.or_eq_true] at hc
    rcases hc with ha | hb; exact iha ha; exact ihb hb

private def ValNoDupSyms : Val → Prop
  | .pair a b => (∀ σ, a.containsSym σ = Bool.false ∨ b.containsSym σ = Bool.false) ∧
      ValNoDupSyms a ∧ ValNoDupSyms b
  | .left a _ | .right a _ | .borrowMut _ a | .loanShr _ a => ValNoDupSyms a
  | _ => True

private def ValMatchesHLLC (ρ : HLLCEnv) : Val → HLLC.Val → Prop
  | .lit l, hv => hv = .lit (evalLit l)
  | .sym σ _, hv => ρ.lookup? (symVar σ) = some hv
  | .pair a b, hv => ∃ ha hb, hv = .pair ha hb ∧ ValMatchesHLLC ρ a ha ∧ ValMatchesHLLC ρ b hb
  | .left a _, hv => ∃ ha, hv = .inl ha ∧ ValMatchesHLLC ρ a ha
  | .right a _, hv => ∃ ha, hv = .inr ha ∧ ValMatchesHLLC ρ a ha
  | .borrowMut _ a, hv => ValMatchesHLLC ρ a hv
  | .loanShr _ a, hv => ValMatchesHLLC ρ a hv
  | _, _ => True

private theorem ValMatchesHLLC.congr {ρ₁ ρ₂ : HLLCEnv} {w : Val} {hv : HLLC.Val}
    (hm : ValMatchesHLLC ρ₁ w hv)
    (hsym : ∀ σ, w.containsSym σ = Bool.true → ρ₁.lookup? (symVar σ) = ρ₂.lookup? (symVar σ)) :
    ValMatchesHLLC ρ₂ w hv := by
  induction w generalizing hv with
  | lit _ => exact hm
  | sym σ _ => exact (hsym σ (by simp [Val.containsSym])).symm.trans hm
  | pair a b iha ihb =>
    obtain ⟨ha, hb, rfl, hma, hmb⟩ := hm
    exact ⟨ha, hb, rfl,
      iha hma (fun σ h => hsym σ (by simp [Val.containsSym, h])),
      ihb hmb (fun σ h => hsym σ (by simp [Val.containsSym, h]))⟩
  | left a _ ih =>
    obtain ⟨ha, rfl, hma⟩ := hm
    exact ⟨ha, rfl, ih hma (fun σ h => hsym σ (by simpa [Val.containsSym] using h))⟩
  | right a _ ih =>
    obtain ⟨ha, rfl, hma⟩ := hm
    exact ⟨ha, rfl, ih hma (fun σ h => hsym σ (by simpa [Val.containsSym] using h))⟩
  | borrowMut _ a ih | loanShr _ a ih =>
    exact ih hm (fun σ h => hsym σ (by simpa [Val.containsSym] using h))
  | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => trivial

private theorem ValMatchesHLLC.evalVal_of_isPlainVal {ρ : HLLCEnv} {w : Val} {hv : HLLC.Val}
    (hm : ValMatchesHLLC ρ w hv) (hplain : w.isPlainVal = Bool.true) (Ω : State) :
    EvalVal Ω ρ w (some hv) := by
  induction w generalizing hv with
  | lit l => subst hm; exact .lit l
  | sym σ τ => exact hm ▸ .sym σ τ
  | pair a b iha ihb =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hplain
    obtain ⟨ha, hb, rfl, hma, hmb⟩ := hm
    exact .pair (iha hma hplain.1) (ihb hmb hplain.2)
  | left a τ ih =>
    obtain ⟨ha, rfl, hma⟩ := hm
    exact .left τ (ih hma hplain)
  | right a τ ih =>
    obtain ⟨ha, rfl, hma⟩ := hm
    exact .right τ (ih hma hplain)
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isPlainVal] at hplain

private theorem SharedReborrowVal.noDupSyms_and_matches {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (hpart : SharedReborrowVal Ω v v_k v_f splits)
    {ρ₀ ρ ρ_r : HLLCEnv} {hv : HLLC.Val} (hev : EvalVal Ω ρ₀ v (some hv))
    (hbind : ∀ σ, v_f.containsSym σ = Bool.true →
      ρ_r.lookup? (symVar σ) = (bindValSymsEnv v_f hv ρ).lookup? (symVar σ)) :
    ValNoDupSyms v_f ∧ ValMatchesHLLC ρ_r v_f hv := by
  induction hpart generalizing ρ hv with
  | lit l =>
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev; injection hout with hEq; exact ⟨trivial, hEq⟩
  | borrowShr _ _ => exact ⟨trivial, trivial⟩
  | @sym _ σ _ _ _ _ _ =>
    have hb := hbind σ (by simp [Val.containsSym])
    exact ⟨trivial, by simpa [ValMatchesHLLC, bindValSymsEnv, HLLCEnv.lookup?_set] using hb⟩
  | left _ _ ih =>
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev with | @left _ _ a? h₀ =>
      cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
      subst hout; obtain ⟨hnd, hm⟩ := ih h₀ (fun σ hs => hbind σ hs)
      exact ⟨hnd, _, rfl, hm⟩
  | right _ _ ih =>
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev with | @right _ _ a? h₀ =>
      cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
      subst hout; obtain ⟨hnd, hm⟩ := ih h₀ (fun σ hs => hbind σ hs)
      exact ⟨hnd, _, rfl, hm⟩
  | @pair a a_k a_f b b_k b_f _ _ _ _ hdisj iha ihb =>
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev with | @pair _ _ a? b? ha_ev hb_ev =>
      rcases a? with _ | hva <;> rcases b? with _ | hvb <;>
        simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
      subst hout
      obtain ⟨nda, hma⟩ := iha (ρ := ρ) ha_ev (fun σ hs => by
        have hnb : b_f.containsSym σ = Bool.false :=
          (hdisj σ).elim (fun h => by rw [hs] at h; cases h) id
        exact (hbind σ (by simp [Val.containsSym, hs])).trans
          (lookup?_bindValSymsEnv_of_containsSym_false_priv _ _ hnb))
      obtain ⟨ndb, hmb⟩ := ihb (ρ := bindValSymsEnv a_f hva ρ) hb_ev
        (fun σ hs => hbind σ (by simp [Val.containsSym, hs]))
      exact ⟨⟨hdisj, nda, ndb⟩, hva, hvb, rfl, hma, hmb⟩
  | loanShr_keep _ ih =>
    cases hev with | loanShr _ h₀ => exact ih h₀ hbind
  | loanShr_fresh _ ih | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    cases hev with | loanShr _ h₀ => exact ih h₀ (fun σ hs => hbind σ hs)

private theorem bindValSymsEnv_update_sym_here
    {ρ_m : HLLCEnv} {u u' w_sym : Val} {σ : SymId} {τ : Ty} {hv : HLLC.Val}
    (hm : ValMatchesHLLC ρ_m u hv)
    (hlook : u.lookup .here = some w_sym)
    (hupd : u.update .here (.sym σ τ) = some u')
    (hnot_σ : u.containsSym σ = Bool.false) :
    ∃ hv_w,
      ValMatchesHLLC ρ_m w_sym hv_w ∧
      (∀ ρ₀, (bindValSymsEnv u' hv ρ₀).lookup? (symVar σ) = some hv_w) ∧
      (∀ ρ₀ σ', σ' ≠ σ → w_sym.containsSym σ' = Bool.false →
        (bindValSymsEnv u' hv ρ₀).lookup? (symVar σ') = (bindValSymsEnv u hv ρ₀).lookup? (symVar σ')) ∧
      (∀ σ', w_sym.containsSym σ' = Bool.true → u.containsSym σ' = Bool.true ∧ u'.containsSym σ' = Bool.false) := by
  simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd
  subst hlook; subst hupd
  refine ⟨hv, hm, fun ρ₀ => by simp [bindValSymsEnv, HLLCEnv.lookup?_set],
    fun ρ₀ σ' hne hc => ?_, fun σ' hc => ⟨hc, ?_⟩⟩
  · simp only [bindValSymsEnv, HLLCEnv.lookup?_set_ne _ (mt symVar_inj.mp hne),
      lookup?_bindValSymsEnv_of_containsSym_false_priv hv ρ₀ hc]
  · simp only [Val.containsSym, beq_eq_false_iff_ne]
    rintro rfl; rw [hc] at hnot_σ; cases hnot_σ

private theorem bindValSymsEnv_update_sym_of_matches
    {ρ_m : HLLCEnv} {u u' w_sym : Val} {vh : ValHole} {σ : SymId} {τ : Ty} {hv : HLLC.Val}
    (hnd : ValNoDupSyms u)
    (hm : ValMatchesHLLC ρ_m u hv)
    (hlook : u.lookup vh = some w_sym)
    (hupd : u.update vh (.sym σ τ) = some u')
    (hnot_σ : u.containsSym σ = Bool.false) :
    ∃ hv_w,
      ValMatchesHLLC ρ_m w_sym hv_w ∧
      (∀ ρ₀, (bindValSymsEnv u' hv ρ₀).lookup? (symVar σ) = some hv_w) ∧
      (∀ ρ₀ σ', σ' ≠ σ → w_sym.containsSym σ' = Bool.false →
        (bindValSymsEnv u' hv ρ₀).lookup? (symVar σ') = (bindValSymsEnv u hv ρ₀).lookup? (symVar σ')) ∧
      (∀ σ', w_sym.containsSym σ' = Bool.true → u.containsSym σ' = Bool.true ∧ u'.containsSym σ' = Bool.false) := by
  induction u generalizing vh u' hv with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · exact bindValSymsEnv_update_sym_here hm hlook hupd hnot_σ
    · cases δ₀ <;> simp [Val.lookup_prepend_eq] at hlook
  | left a τ₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · exact bindValSymsEnv_update_sym_here hm hlook hupd hnot_σ
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook
      rw [Val.update_prepend_eq] at hupd; simp only [Option.map_eq_some_iff] at hupd
      obtain ⟨a', hupda, rfl⟩ := hupd
      obtain ⟨ha, rfl, hma⟩ := hm
      exact ih hnd hma hlook hupda hnot_σ
  | right a τ₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · exact bindValSymsEnv_update_sym_here hm hlook hupd hnot_σ
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook
      rw [Val.update_prepend_eq] at hupd; simp only [Option.map_eq_some_iff] at hupd
      obtain ⟨a', hupda, rfl⟩ := hupd
      obtain ⟨ha, rfl, hma⟩ := hm
      exact ih hnd hma hlook hupda hnot_σ
  | borrowMut ℓ₀ a ih | loanShr ℓ₀ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · exact bindValSymsEnv_update_sym_here hm hlook hupd hnot_σ
    · cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook
      rw [Val.update_prepend_eq] at hupd; simp only [Option.map_eq_some_iff] at hupd
      obtain ⟨a', hupda, rfl⟩ := hupd
      exact ih (u' := a') hnd hm hlook hupda hnot_σ
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · exact bindValSymsEnv_update_sym_here hm hlook hupd hnot_σ
    · obtain ⟨hdisj, nda, ndb⟩ := hnd
      obtain ⟨ha, hb, rfl, hma, hmb⟩ := hm
      simp only [Val.containsSym, Bool.or_eq_false_iff] at hnot_σ
      cases δ₀ <;> simp only [Val.lookup_prepend_eq, reduceCtorEq] at hlook
      · rw [Val.update_prepend_eq] at hupd; simp only [Option.map_eq_some_iff] at hupd
        obtain ⟨a', hupda, rfl⟩ := hupd
        obtain ⟨hv_w, hmw, hb_σ, hb_o, hd⟩ := iha nda hma hlook hupda hnot_σ.1
        refine ⟨hv_w, hmw, fun ρ₀ => (lookup?_bindValSymsEnv_of_containsSym_false_priv hb _ hnot_σ.2).trans (hb_σ ρ₀),
          fun ρ₀ σ' hne hc => lookup?_bindValSymsEnv_congr b hb (hb_o ρ₀ σ' hne hc),
          fun σ' hc => ?_⟩
        obtain ⟨ha_t, ha'_f⟩ := hd σ' hc
        have hb_f : b.containsSym σ' = Bool.false := (hdisj σ').elim (fun h => by rw [ha_t] at h; cases h) id
        exact ⟨by simp [Val.containsSym, ha_t], by simp [Val.containsSym, ha'_f, hb_f]⟩
      · rw [Val.update_prepend_eq] at hupd; simp only [Option.map_eq_some_iff] at hupd
        obtain ⟨b', hupdb, rfl⟩ := hupd
        obtain ⟨hv_w, hmw, hb_σ, hb_o, hd⟩ := ihb ndb hmb hlook hupdb hnot_σ.2
        refine ⟨hv_w, hmw, fun ρ₀ => hb_σ (bindValSymsEnv a ha ρ₀),
          fun ρ₀ σ' hne hc => hb_o (bindValSymsEnv a ha ρ₀) σ' hne hc,
          fun σ' hc => ?_⟩
        obtain ⟨hb_t, hb'_f⟩ := hd σ' hc
        have ha_f : a.containsSym σ' = Bool.false := (hdisj σ').elim id (fun h => by rw [hb_t] at h; cases h)
        exact ⟨by simp [Val.containsSym, hb_t], by simp [Val.containsSym, ha_f, hb'_f]⟩

private theorem reborrow_sym_wrap_lookup?_eq
    {Ω'_l Ω_target : State} {ρ_l : HLLCEnv}
    {v'_l v'_k v_f_mid v_fresh w_sym : Val} {vh_f_sym : ValHole}
    {splits : List (Loan × Loan)} {σ : SymId} {τ : Ty}
    {hv_v : HLLC.Val} {absId : AbsId} (cl : HLLC.Val)
    (hpart_upd : SharedReborrowVal Ω'_l v'_l v'_k v_f_mid splits)
    (hev_v'_l : EvalVal Ω'_l ρ_l v'_l (some hv_v))
    (hlook_sym : v_f_mid.lookup vh_f_sym = some w_sym)
    (hupd_sym : v_f_mid.update vh_f_sym (.sym σ τ) = some v_fresh)
    (hplain : w_sym.isPlainVal = Bool.true)
    (hnot_sym_mid : v_f_mid.containsSym σ = Bool.false)
    (hnot_fresh_target : ∀ σ', Ω'_l.FreshSym σ' → v_fresh.containsSym σ' = Bool.false → Ω_target.FreshSym σ') :
    ∃ hv_w,
      (∀ (Ω : State) (ρ₀ : HLLCEnv),
        (∀ σ', ρ₀.lookup? (symVar σ') = ρ_l.lookup? (symVar σ')) →
        EvalVal Ω ((bindValSymsEnv v_f_mid hv_v ρ₀).set (backVar absId) cl) w_sym (some hv_w)) ∧
      (∀ (ρ₀ : HLLCEnv) (y : Var),
        (∀ σ', y = symVar σ' → ¬ Ω_target.FreshSym σ') →
        (((bindValSymsEnv v_f_mid hv_v ρ₀).set (backVar absId) cl).set (symVar σ) hv_w).lookup? y =
          ((bindValSymsEnv v_fresh hv_v ρ₀).set (backVar absId) cl).lookup? y) := by
  obtain ⟨hnd, hm₀⟩ := hpart_upd.noDupSyms_and_matches (ρ := ρ_l)
    (ρ_r := (bindValSymsEnv v_f_mid hv_v ρ_l).set (backVar absId) cl) hev_v'_l
    (fun σ' _ => HLLCEnv.lookup?_set_ne _ (symVar_ne_backVar σ' absId) cl)
  obtain ⟨hv_w, hmw, hb_σ, hb_o, hd⟩ :=
    bindValSymsEnv_update_sym_of_matches hnd hm₀ hlook_sym hupd_sym hnot_sym_mid
  refine ⟨hv_w, fun Ω ρ₀ hρ => ?_, fun ρ₀ y hy => ?_⟩
  · refine (hmw.congr (fun σ' _ => ?_)).evalVal_of_isPlainVal hplain Ω
    simp only [HLLCEnv.lookup?_set_ne _ (symVar_ne_backVar σ' absId) cl]
    exact lookup?_bindValSymsEnv_congr v_f_mid hv_v (hρ σ').symm
  · by_cases hsym : ∃ σ', y = symVar σ'
    · obtain ⟨σ', rfl⟩ := hsym
      by_cases hEq : σ' = σ
      · subst hEq
        simp [HLLCEnv.lookup?_set_ne _ (symVar_ne_backVar σ' absId) cl, hb_σ ρ₀]
      · simp only [HLLCEnv.lookup?_set_ne _ (mt symVar_inj.mp hEq) hv_w,
          HLLCEnv.lookup?_set_ne _ (symVar_ne_backVar σ' absId) cl]
        cases hc : w_sym.containsSym σ' with
        | false => exact (hb_o ρ₀ σ' hEq hc).symm
        | true =>
          obtain ⟨hmid_t, hvf_f⟩ := hd σ' hc
          exact False.elim (hy σ' rfl
            (hnot_fresh_target σ' (hpart_upd.freshSym_of_containsSym_fresh_priv hmid_t) hvf_f))
    · have hne_sym : ∀ σ', y ≠ symVar σ' := fun σ' h => hsym ⟨σ', h⟩
      rw [HLLCEnv.lookup?_set_ne _ (hne_sym σ) hv_w]
      by_cases hb : y = backVar absId
      · subst hb; simp
      · simp only [HLLCEnv.lookup?_set_ne _ hb cl,
          lookup?_bindValSymsEnv_of_ne_symVar _ hv_v ρ₀ hne_sym]

/-! ### Part 3C: `pushAbs` Disjoint-Hole Helpers and the 4 Families of Post-Relation Lemmas -/

theorem Hole.absId?_ne_of_lookup_of_freshAbsId {Ω : State} {h : Hole} {v : Val} {absId : AbsId}
    (hlook : Ω.lookup h = some v) (hfresh : Ω.FreshAbsId absId) :
    h.absId? ≠ some absId := by
  induction h generalizing v with
  | id _ => intro hc; cases hc
  | abs id₀ idx =>
    intro hEq
    injection hEq with hEq
    subst hEq
    simp only [State.lookup] at hlook
    cases hfind : Ω.findAbs? id₀ with
    | none => simp [hfind] at hlook
    | some A =>
      have hId := List.find?_some (p := fun B : RegionAbs => B.absId == id₀) hfind
      exact hfresh ⟨A, List.mem_of_find?_eq_some hfind, eq_of_beq hId⟩
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;>
      (split at hlook <;> try contradiction) <;>
      exact ih ‹_›

/-! #### Family 1: `reborrowSharedBorrow` inside `v_fresh` (in slot 1 of `A_new`) -/

/-- Direct-Wrap branch for `reborrowSharedBorrow` when `SharedLoanStep.fresh` updates `v_fresh`
    to `v'_f` at `vh_f` and `v` is directly wrapped at `vh_l` into `v'_l`. -/
theorem reborrowSharedBorrow_post_rel_fresh_wrap
    {S_l : EnvState} {Ω₁ Ω₂ Ω_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ_r : Loan} {τ_bor : Ty}
    {v v_keep v_fresh v'_f v'_l w_l : Val} {vh_l : ValHole}
    {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    {hv? : Option HLLC.Val}
    (hS_l : S_l.WF)
    (hloan : S_l.Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
    (hfreshLoan : S_l.Ω.FreshLoan ℓ₁)
    (hfreshAbs : S_l.Ω.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ splits, S_l.Ω.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hfresh_push : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }).FreshLoan ℓ_r)
    (hlook_l : v.lookup vh_l = some w_l)
    (hnotLoan_l : ∀ ℓ w, w_l ≠ .loanShr ℓ w)
    (hnotStep_l : ∀ (h' : Hole), (h_loan.step .loanShr).append vh_l ≠ h'.step .loanShr)
    (hupd_l : v.update vh_l (.loanShr ℓ_r w_l) = some v'_l)
    (hpart' : SharedReborrowVal S_l.Ω v'_l v_keep v'_f splits) :
    ∃ Ω'_l,
      S_l.Ω.lookup ((h_loan.step .loanShr).append vh_l) = some w_l ∧
      S_l.Ω.update ((h_loan.step .loanShr).append vh_l) (.loanShr ℓ_r w_l) = some Ω'_l ∧
      ValStateRelEnv (.borrowShr ℓ_r τ_bor) (S_l.stepTo Ω'_l S_l.ρ) (.borrowShr ℓ_r τ_bor)
        (S_l.stepTo
          (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v'_f] })
          ((bindValSymsOptEnv v'_f hv? S_l.ρ).set
            (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) := by
  obtain ⟨hfresh_r, _, hne_r1, _, hne_r_snd⟩ :=
    reborrowSharedBorrow_freshLoan_of_pushAbs hloan hpart hupd hrew huniq hrewSplits hfresh_push
  obtain ⟨Ω'_l, hlook_full, hupd_full, _, hlook_hloan', hupd_eq, hnodup', huniqInner'⟩ :=
    State.update_loanShr_sub_props hloan hlook_l hupd_l hfresh_r hnodupInner huniqInner
  obtain ⟨hS'_l, _, _, _, heval'⟩ :=
    wf_and_evalHoleOrVal_of_wrap_sub_loanShr hS_l hloan hpart huniq heval
      hlook_l hupd_l hlook_full hupd_full hfresh_r hnotLoan_l hnotStep_l
  refine ⟨Ω'_l, hlook_full, hupd_full, ?_⟩
  exact reborrowSharedBorrow_valStateRel hS'_l
    hlook_hloan'
    (hpart'.of_update_loanShr hlook_full hupd_full)
    (hfreshLoan.of_update_loanShr_ne hlook_full hne_r1.symm hupd_full)
    (hfreshAbs.of_update hupd_full)
    ((hupd_eq _).trans hupd)
    hrew heval' hnodup' huniqInner'
    (huniq.of_update hupd_full)
    (fun p hp => (hfreshSplits p hp).of_update_loanShr_ne hlook_full (hne_r_snd p hp).symm hupd_full)
    hneSplits hnodupSplits hrewSplits
    hne_r1.symm
    (fun p hp => (hne_r_snd p hp).symm)

/-- Split-Kept branch for `reborrowSharedBorrow` when `SharedLoanStep.fresh` updates `v_fresh`
    to `v'_f` at `vh_f` and `v.lookup vh_l = some (.loanShr ℓ_a w_l)` is reused on the left via a new split `(ℓ_a, ℓ_r)`. -/
theorem reborrowSharedBorrow_post_rel_fresh_split
    {S_l : EnvState} {Ω₁ Ω₂ Ω_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ_a ℓ_r : Loan} {τ_bor : Ty}
    {v v_keep v_fresh v'_f w_l : Val} {vh_l : ValHole}
    {splits pre suf : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    {hv? : Option HLLC.Val}
    (hS_l : S_l.WF)
    (hloan : S_l.Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
    (hfreshLoan : S_l.Ω.FreshLoan ℓ₁)
    (hfreshAbs : S_l.Ω.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ splits, S_l.Ω.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hfresh_push : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }).FreshLoan ℓ_r)
    (hlook_l : v.lookup vh_l = some (.loanShr ℓ_a w_l))
    (hsplit_eq : splits = pre ++ suf)
    (hpart' : SharedReborrowVal S_l.Ω v v_keep v'_f (pre ++ (ℓ_a, ℓ_r) :: suf)) :
    S_l.Ω.lookup ((h_loan.step .loanShr).append vh_l) = some (.loanShr ℓ_a w_l) ∧
    ValStateRelEnv (.borrowShr ℓ_a τ_bor) S_l (.borrowShr ℓ_r τ_bor)
      (S_l.stepTo
        (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v'_f] })
        ((bindValSymsOptEnv v'_f hv? S_l.ρ).set
          (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) := by
  obtain ⟨hfresh_r, _, hne_r1, _, hne_r_snd⟩ :=
    reborrowSharedBorrow_freshLoan_of_pushAbs hloan hpart hupd hrew huniq hrewSplits hfresh_push
  have hstep : S_l.Ω.lookup (h_loan.step .loanShr) = some v := by simp [State.lookup, hloan]
  have hlook_full : S_l.Ω.lookup ((h_loan.step .loanShr).append vh_l) = some (.loanShr ℓ_a w_l) :=
    (State.lookup_append hstep vh_l).trans hlook_l
  have hne_1a : ℓ₁ ≠ ℓ_a := State.ne_of_lookup_loanShr_of_freshLoan hlook_full hfreshLoan
  have hne_ra : ℓ_r ≠ ℓ_a := State.ne_of_lookup_loanShr_of_freshLoan hlook_full hfresh_r
  have hne_splits_a : ∀ p ∈ pre ++ suf, p.2 ≠ ℓ_a :=
    fun p hp => State.ne_of_lookup_loanShr_of_freshLoan hlook_full (hfreshSplits p (hsplit_eq ▸ hp))
  exact ⟨hlook_full,
    reborrowSharedBorrow_valStateRel_insert_split hS_l
      hloan hpart' hfreshLoan hfresh_r hne_r1
      (fun p hp => hne_r_snd p (hsplit_eq ▸ hp))
      hfreshAbs hupd hrew heval hnodupInner huniqInner huniq
      (fun p hp => hfreshSplits p (hsplit_eq ▸ hp))
      (fun p hp => hneSplits p (hsplit_eq ▸ hp))
      (hsplit_eq ▸ hnodupSplits)
      (hsplit_eq ▸ hrewSplits)
      hne_1a hne_ra hne_splits_a⟩

/-! #### Family 2: `reborrowSharedBorrow` inside `v_keep` (at `h_loan`) -/

/-- Direct-Wrap branch for `reborrowSharedBorrow` when `SharedLoanStep.fresh` updates `v_keep`
    to `v'_k` at `vh_k` (so `h_r = (h_loan.step .loanShr).append vh_k`) and `v` is directly wrapped at `vh_l`. -/
theorem reborrowSharedBorrow_post_rel_keep_wrap
    {S_l : EnvState} {Ω₁ Ω₂ Ω_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ_r : Loan} {τ_bor : Ty}
    {v v_keep v_fresh v'_k v'_l u_k w_l : Val} {vh_k vh_l : ValHole}
    {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    {hv? : Option HLLC.Val}
    (hS_l : S_l.WF)
    (hloan : S_l.Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
    (hfreshLoan : S_l.Ω.FreshLoan ℓ₁)
    (hfreshAbs : S_l.Ω.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ splits, S_l.Ω.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hfresh_push : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }).FreshLoan ℓ_r)
    (hlook_k : v_keep.lookup vh_k = some u_k)
    (hupd_k : v_keep.update vh_k (.loanShr ℓ_r u_k) = some v'_k)
    (hlook_l : v.lookup vh_l = some w_l)
    (hnotLoan_l : ∀ ℓ w, w_l ≠ .loanShr ℓ w)
    (hnotStep_l : ∀ (h' : Hole), (h_loan.step .loanShr).append vh_l ≠ h'.step .loanShr)
    (hupd_l : v.update vh_l (.loanShr ℓ_r w_l) = some v'_l)
    (hpart' : SharedReborrowVal S_l.Ω v'_l v'_k v_fresh splits) :
    ∃ Ω'_l u_r Ω'_r,
      S_l.Ω.lookup ((h_loan.step .loanShr).append vh_l) = some w_l ∧
      S_l.Ω.update ((h_loan.step .loanShr).append vh_l) (.loanShr ℓ_r w_l) = some Ω'_l ∧
      Ω_r.lookup ((h_loan.step .loanShr).append vh_k) = some u_r ∧
      Ω_r.update ((h_loan.step .loanShr).append vh_k) (.loanShr ℓ_r u_r) = some Ω'_r ∧
      ValStateRelEnv (.borrowShr ℓ_r τ_bor) (S_l.stepTo Ω'_l S_l.ρ) (.borrowShr ℓ_r τ_bor)
        (S_l.stepTo
          (Ω'_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] })
          ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set
            (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) := by
  obtain ⟨hfresh_r, _, hne_r1, _, hne_r_snd⟩ :=
    reborrowSharedBorrow_freshLoan_of_pushAbs hloan hpart hupd hrew huniq hrewSplits hfresh_push
  obtain ⟨Ω'_l, hlook_full, hupd_full, _, hlook_hloan', hupd_eq, hnodup', huniqInner'⟩ :=
    State.update_loanShr_sub_props hloan hlook_l hupd_l hfresh_r hnodupInner huniqInner
  obtain ⟨hS'_l, _, _, _, heval'⟩ :=
    wf_and_evalHoleOrVal_of_wrap_sub_loanShr hS_l hloan hpart huniq heval
      hlook_l hupd_l hlook_full hupd_full hfresh_r hnotLoan_l hnotStep_l
  have hlook₁ : Ω₁.lookup h_loan = some (.loanShr ℓ₀ v_keep) := State.lookup_of_update hupd
  have hstep₁ : Ω₁.lookup (h_loan.step .loanShr) = some v_keep := by simp [State.lookup, hlook₁]
  have hlook₁_k : Ω₁.lookup ((h_loan.step .loanShr).append vh_k) = some u_k :=
    (State.lookup_append hstep₁ vh_k).trans hlook_k
  obtain ⟨Ω'_1, hupd'_1, _⟩ := State.update_lookup_self hlook₁ (.loanShr ℓ₀ v'_k)
  have hupd₁_k : Ω₁.update ((h_loan.step .loanShr).append vh_k) (.loanShr ℓ_r u_k) = some Ω'_1 := by
    rw [State.update_append hstep₁ vh_k hupd_k]
    simpa [State.update, hlook₁] using hupd'_1
  have hupd'_hloan : Ω'_l.update h_loan (.loanShr ℓ₀ v'_k) = some Ω'_1 := by
    rw [hupd_eq, ← State.update_idem hupd (.loanShr ℓ₀ v'_k)]
    exact hupd'_1
  obtain ⟨u₂, Ω'_2, hlook₂_k, hupd₂_k, hrew'⟩ := hrew.of_wrapLoanShr hlook₁_k hupd₁_k
  obtain ⟨u_r, Ω'_r, hlook_rk, hupd_rk, hrewSplits'⟩ := hrewSplits.of_wrapLoanShr hlook₂_k hupd₂_k
  refine ⟨Ω'_l, u_r, Ω'_r, hlook_full, hupd_full, hlook_rk, hupd_rk, ?_⟩
  rw [← Val.ty_of_update hlook_k hupd_k rfl]
  exact reborrowSharedBorrow_valStateRel hS'_l
    hlook_hloan'
    (hpart'.of_update_loanShr hlook_full hupd_full)
    (hfreshLoan.of_update_loanShr_ne hlook_full hne_r1.symm hupd_full)
    (hfreshAbs.of_update hupd_full)
    hupd'_hloan
    hrew' heval' hnodup' huniqInner'
    (huniq.of_update hupd_full)
    (fun p hp => (hfreshSplits p hp).of_update_loanShr_ne hlook_full (hne_r_snd p hp).symm hupd_full)
    hneSplits hnodupSplits hrewSplits'
    hne_r1.symm
    (fun p hp => (hne_r_snd p hp).symm)

/-- Sym-Wrap branch for `reborrowSharedBorrow` when `SharedLoanStep.fresh` updates `v_keep`
    inside a `.sym σ τ`-coarsened subvalue of `v_fresh`. -/
theorem reborrowSharedBorrow_post_rel_keep_sym_wrap
    {S_l : EnvState} {Ω₁ Ω₂ Ω_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ_r : Loan} {τ_bor : Ty}
    {v v_keep v_fresh v'_k v'_l v_f_mid u_k w_l w_sym : Val} {vh_k vh_l vh_f_sym : ValHole}
    {σ : SymId} {τ : Ty} {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    {hv? : Option HLLC.Val} (hS_l : S_l.WF)
    (hloan : S_l.Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
    (hfreshLoan : S_l.Ω.FreshLoan ℓ₁) (hfreshAbs : S_l.Ω.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ splits, S_l.Ω.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁) (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hfresh_push : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }).FreshLoan ℓ_r)
    (hlook_k : v_keep.lookup vh_k = some u_k) (hupd_k : v_keep.update vh_k (.loanShr ℓ_r u_k) = some v'_k)
    (hlook_l : v.lookup vh_l = some w_l) (hnotLoan_l : ∀ ℓ w, w_l ≠ .loanShr ℓ w)
    (hnotStep_l : ∀ (h' : Hole), (h_loan.step .loanShr).append vh_l ≠ h'.step .loanShr)
    (hupd_l : v.update vh_l (.loanShr ℓ_r w_l) = some v'_l)
    (hpart_mid : SharedReborrowVal S_l.Ω v'_l v'_k v_f_mid splits)
    (hlook_sym : v_f_mid.lookup vh_f_sym = some w_sym)
    (hupd_sym : v_f_mid.update vh_f_sym (.sym σ τ) = some v_fresh)
    (hplain : w_sym.isPlainVal = Bool.true) (hfreshSym : S_l.Ω.FreshSym σ)
    (hsize : w_sym.sizeof = τ.sizeof) (hty : w_sym.ty = τ)
    (hnot_sym_mid : v_f_mid.containsSym σ = Bool.false) :
    ∃ Ω'_l u_r Ω'_r,
      S_l.Ω.lookup ((h_loan.step .loanShr).append vh_l) = some w_l ∧
      S_l.Ω.update ((h_loan.step .loanShr).append vh_l) (.loanShr ℓ_r w_l) = some Ω'_l ∧
      Ω_r.lookup ((h_loan.step .loanShr).append vh_k) = some u_r ∧
      Ω_r.update ((h_loan.step .loanShr).append vh_k) (.loanShr ℓ_r u_r) = some Ω'_r ∧
      ValStateRelEnv (.borrowShr ℓ_r τ_bor) (S_l.stepTo Ω'_l S_l.ρ) (.borrowShr ℓ_r τ_bor)
        (S_l.stepTo
          (Ω'_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] })
          ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set
            (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) := by
  obtain ⟨hfresh_r, _, hne_r1, _, hne_r_snd⟩ :=
    reborrowSharedBorrow_freshLoan_of_pushAbs hloan hpart hupd hrew huniq hrewSplits hfresh_push
  obtain ⟨Ω'_l, hlook_full, hupd_full, _, hlook_hloan', hupd_eq, hnodup', huniqInner'⟩ :=
    State.update_loanShr_sub_props hloan hlook_l hupd_l hfresh_r hnodupInner huniqInner
  obtain ⟨hS'_l, hv_v, rfl, hev_v'_l, heval'⟩ :=
    wf_and_evalHoleOrVal_of_wrap_sub_loanShr hS_l hloan hpart huniq heval
      hlook_l hupd_l hlook_full hupd_full hfresh_r hnotLoan_l hnotStep_l
  have hlook₁ : Ω₁.lookup h_loan = some (.loanShr ℓ₀ v_keep) := State.lookup_of_update hupd
  have hstep₁ : Ω₁.lookup (h_loan.step .loanShr) = some v_keep := by simp [State.lookup, hlook₁]
  have hlook₁_k : Ω₁.lookup ((h_loan.step .loanShr).append vh_k) = some u_k :=
    (State.lookup_append hstep₁ vh_k).trans hlook_k
  obtain ⟨Ω'_1, hupd'_1, _⟩ := State.update_lookup_self hlook₁ (.loanShr ℓ₀ v'_k)
  have hupd₁_k : Ω₁.update ((h_loan.step .loanShr).append vh_k) (.loanShr ℓ_r u_k) = some Ω'_1 := by
    rw [State.update_append hstep₁ vh_k hupd_k]; simpa [State.update, hlook₁] using hupd'_1
  have hupd'_hloan : Ω'_l.update h_loan (.loanShr ℓ₀ v'_k) = some Ω'_1 := by
    rw [hupd_eq, ← State.update_idem hupd (.loanShr ℓ₀ v'_k)]; exact hupd'_1
  obtain ⟨u₂, Ω'_2, hlook₂_k, hupd₂_k, hrew'⟩ := hrew.of_wrapLoanShr hlook₁_k hupd₁_k
  obtain ⟨u_r, Ω'_r, hlook_rk, hupd_rk, hrewSplits'⟩ := hrewSplits.of_wrapLoanShr hlook₂_k hupd₂_k
  refine ⟨Ω'_l, u_r, Ω'_r, hlook_full, hupd_full, hlook_rk, hupd_rk, ?_⟩
  rw [← Val.ty_of_update hlook_k hupd_k rfl]
  have hpart_upd := hpart_mid.of_update_loanShr hlook_full hupd_full
  have hfreshAbs_r : Ω'_r.FreshAbsId absId :=
    State.FreshAbsId.of_rewriteBorrowShrList
      (State.FreshAbsId.of_rewriteBorrowShr
        (State.FreshAbsId.of_update (State.FreshAbsId.of_update hfreshAbs hupd) hupd₁_k) hrew') hrewSplits'
  have hfreshSym_r'_of : ∀ σ', Ω'_l.FreshSym σ' → Ω'_r.FreshSym σ' := fun σ' hf => by
    have hvk'_no : v'_k.containsSym σ' = Bool.false := by
      rw [hpart_upd.containsSym_keep_eq σ']
      simpa [Val.containsSym] using Val.containsSym_false_of_lookup_freshSym hlook_hloan' hf
    exact ((hf.of_update_any hupd'_hloan (by simpa [Val.containsSym] using hvk'_no)).of_rewriteBorrowShr
      hrew').of_rewriteBorrowShrList hrewSplits'
  have hfreshSym_mid :
      (Ω'_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v'_k.ty, .loanShr ℓ₁ v_f_mid] }).FreshSym σ :=
    (hfreshSym_r'_of σ (hfreshSym.of_update_loanShr hlook_full hupd_full)).pushAbs_of_false
      (by simp [RegionAbs.containsSym, Val.containsSym, hnot_sym_mid])
  obtain ⟨hv_w, hev_w_fn, hlook_fn⟩ :=
    reborrow_sym_wrap_lookup?_eq
      (Ω_target := Ω'_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v'_k.ty, .loanShr ℓ₁ v_fresh] })
      (.lam (tmpVar 0) (.val (.lit .unit))) hpart_upd hev_v'_l
      hlook_sym hupd_sym hplain hnot_sym_mid
      (fun σ' hf hvf_f => (hfreshSym_r'_of σ' hf).pushAbs_of_false (by simp [RegionAbs.containsSym, Val.containsSym, hvf_f]))
  have hfreshAbs' : Ω'_l.FreshAbsId absId := hfreshAbs.of_update hupd_full
  refine valStateRelEnv_borrowShr_of_live_step τ_bor hS'_l ⟨_, (StateRelEnv.reborrowSharedBorrow
    (S_l := S_l.stepTo Ω'_l S_l.ρ) (regions := regions) hlook_hloan' hpart_upd
    (hfreshLoan.of_update_loanShr_ne hlook_full hne_r1.symm hupd_full) hfreshAbs'
    hupd'_hloan hrew' heval' hnodup' huniqInner' (huniq.of_update hupd_full)
    (fun p hp => (hfreshSplits p hp).of_update_loanShr_ne hlook_full (hne_r_snd p hp).symm hupd_full)
    hneSplits hnodupSplits hrewSplits').trans (StateRelEnv.toSymbolic
      ((State.lookup_pushAbs_slot1_loanShr_append hfreshAbs_r vh_f_sym).trans hlook_sym)
      hplain hfreshSym_mid (State.update_pushAbs_slot1_loanShr_append hfreshAbs_r hupd_sym)
      (hev_w_fn _ S_l.ρ (fun _ => rfl)) hsize hty
      (Hole.uniqueAbsIn_pushAbs_slot1_loanShr_append hfreshAbs_r vh_f_sym)), hlook_fn S_l.ρ⟩
    (fun x τ₀ hv₀? hx'_l => ?_)
  have hne := State.root_ne_id_of_lookup_of_eq_none hlook_hloan' hx'_l
  have hx₁' : Ω'_1 (.var x) = none := (State.update_eq_none_iff hlook_hloan' hupd'_hloan (.var x)).mpr hx'_l
  have hx₂' : Ω'_2 (.var x) = none := (hrew'.eq_none_iff (.var x)).mp hx₁'
  have hfreshAbs_rx : (Ω'_r.set (.var x) (.borrowShr ℓ_r τ₀)).FreshAbsId absId := hfreshAbs_r
  refine ⟨_, (StateRelEnv.reborrowSharedBorrow
    (S_l := S_l.stepTo (Ω'_l.set (.var x) (.borrowShr ℓ_r τ₀)) (S_l.ρ.setOpt (progVar x) hv₀?))
    (regions := regions)
    (by change (Ω'_l.set (.var x) (.borrowShr ℓ_r τ₀)).lookup h_loan = _; rw [State.lookup_set_ne_root _ _ hne, hlook_hloan'])
    (hpart_upd.set_borrowShr (.var x) ℓ_r τ₀)
    ((hfreshLoan.of_update_loanShr_ne hlook_full hne_r1.symm hupd_full).set_borrowShr_of_ne (.var x) hne_r1.symm)
    hfreshAbs'
    (by change (Ω'_l.set (.var x) (.borrowShr ℓ_r τ₀)).update h_loan _ = _; rw [State.update_set_ne_root _ _ _ hne, hupd'_hloan]; rfl)
    (hrew'.set_ne_root hx₁' (.borrowShr ℓ_r τ₀))
    (EvalHoleOrVal.set_fresh_borrowShr τ₀ hS'_l hlook_hloan' (huniq.of_update hupd_full) heval' hx'_l)
    hnodup' ?_ ((Hole.uniqueAbsIn_set _ _ _ _).mpr (huniq.of_update hupd_full))
    (fun p hp => ((hfreshSplits p hp).of_update_loanShr_ne hlook_full (hne_r_snd p hp).symm hupd_full).set_borrowShr_of_ne (.var x) (hne_r_snd p hp).symm)
    hneSplits hnodupSplits (hrewSplits'.set_ne_root hx₂' (.borrowShr ℓ_r τ₀))).trans (StateRelEnv.toSymbolic
      ((State.lookup_pushAbs_slot1_loanShr_append hfreshAbs_rx vh_f_sym).trans hlook_sym)
      hplain (hfreshSym_mid.set_of_false (.var x) rfl)
      (State.update_pushAbs_slot1_loanShr_append hfreshAbs_rx hupd_sym)
      (hev_w_fn _ (S_l.ρ.setOpt (progVar x) hv₀?) (fun σ' => HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (progVar_ne_symVar x σ').symm hv₀?))
      hsize hty (Hole.uniqueAbsIn_pushAbs_slot1_loanShr_append hfreshAbs_rx vh_f_sym)),
    fun y hy => (hlook_fn (S_l.ρ.setOpt (progVar x) hv₀?) y hy).trans
      (lookup?_reborrow_setOpt_progVar v_fresh (some hv_v) S_l.ρ absId _ x hv₀? y)⟩
  intro Ω_c' hupd_c' ℓ' hmem'
  dsimp only [EnvState.stepTo] at hupd_c'
  obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook_hloan' (.lit .unit)
  rw [State.update_set_ne_root _ _ _ hne, hupd_c] at hupd_c'
  injection hupd_c' with hEq; subst hEq
  obtain ⟨h₁, h₂, h₃⟩ := huniqInner' Ω_c hupd_c ℓ' hmem'
  exact ⟨State.not_containsLoanShr_set_of_false h₁ (.var x) rfl,
    State.not_containsLoanMut_set_of_false h₂ (.var x) rfl,
    State.not_containsBorrowMut_set_of_false h₃ (.var x) rfl⟩

/-- Split-Fresh branch for `reborrowSharedBorrow` when `SharedLoanStep.fresh` updates `v_keep`
    to `v'_k` at `vh_k` and `v.lookup vh_l = some (.loanShr ℓ_a w_l)` is reused on the left via a new split `(ℓ_a, ℓ_r)`. -/
theorem reborrowSharedBorrow_post_rel_keep_split
    {S_l : EnvState} {Ω₁ Ω₂ Ω_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ_a ℓ_r : Loan} {τ_bor : Ty}
    {v v_keep v_fresh v'_k u_k w_l : Val} {vh_k vh_l : ValHole}
    {splits pre suf : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    {hv? : Option HLLC.Val}
    (hS_l : S_l.WF)
    (hloan : S_l.Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
    (hfreshLoan : S_l.Ω.FreshLoan ℓ₁)
    (hfreshAbs : S_l.Ω.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ splits, S_l.Ω.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hfresh_push : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }).FreshLoan ℓ_r)
    (hlook_k : v_keep.lookup vh_k = some u_k)
    (hupd_k : v_keep.update vh_k (.loanShr ℓ_r u_k) = some v'_k)
    (hlook_l : v.lookup vh_l = some (.loanShr ℓ_a w_l))
    (hsplit_eq : splits = pre ++ suf)
    (hpart' : SharedReborrowVal S_l.Ω v v'_k v_fresh (pre ++ (ℓ_a, ℓ_r) :: suf)) :
    ∃ u_r Ω'_r,
      S_l.Ω.lookup ((h_loan.step .loanShr).append vh_l) = some (.loanShr ℓ_a w_l) ∧
      Ω_r.lookup ((h_loan.step .loanShr).append vh_k) = some u_r ∧
      Ω_r.update ((h_loan.step .loanShr).append vh_k) (.loanShr ℓ_r u_r) = some Ω'_r ∧
      ValStateRelEnv (.borrowShr ℓ_a τ_bor) S_l (.borrowShr ℓ_r τ_bor)
        (S_l.stepTo
          (Ω'_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] })
          ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set
            (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) := by
  obtain ⟨hfresh_r, _, hne_r1, _, hne_r_snd⟩ :=
    reborrowSharedBorrow_freshLoan_of_pushAbs hloan hpart hupd hrew huniq hrewSplits hfresh_push
  have hstep : S_l.Ω.lookup (h_loan.step .loanShr) = some v := by simp [State.lookup, hloan]
  have hlook_full : S_l.Ω.lookup ((h_loan.step .loanShr).append vh_l) = some (.loanShr ℓ_a w_l) :=
    (State.lookup_append hstep vh_l).trans hlook_l
  have hlook₁ : Ω₁.lookup h_loan = some (.loanShr ℓ₀ v_keep) := State.lookup_of_update hupd
  have hstep₁ : Ω₁.lookup (h_loan.step .loanShr) = some v_keep := by simp [State.lookup, hlook₁]
  have hlook₁_k : Ω₁.lookup ((h_loan.step .loanShr).append vh_k) = some u_k :=
    (State.lookup_append hstep₁ vh_k).trans hlook_k
  obtain ⟨Ω'_1, hupd'_1, _⟩ := State.update_lookup_self hlook₁ (.loanShr ℓ₀ v'_k)
  have hupd₁_k : Ω₁.update ((h_loan.step .loanShr).append vh_k) (.loanShr ℓ_r u_k) = some Ω'_1 := by
    rw [State.update_append hstep₁ vh_k hupd_k]
    simpa [State.update, hlook₁] using hupd'_1
  have hupd'_hloan : S_l.Ω.update h_loan (.loanShr ℓ₀ v'_k) = some Ω'_1 := by
    rw [← State.update_idem hupd (.loanShr ℓ₀ v'_k)]
    exact hupd'_1
  obtain ⟨u₂, Ω'_2, hlook₂_k, hupd₂_k, hrew'⟩ := hrew.of_wrapLoanShr hlook₁_k hupd₁_k
  obtain ⟨u_r, Ω'_r, hlook_rk, hupd_rk, hrewSplits'⟩ := (hsplit_eq ▸ hrewSplits).of_wrapLoanShr hlook₂_k hupd₂_k
  have hne_1a : ℓ₁ ≠ ℓ_a := State.ne_of_lookup_loanShr_of_freshLoan hlook_full hfreshLoan
  have hne_ra : ℓ_r ≠ ℓ_a := State.ne_of_lookup_loanShr_of_freshLoan hlook_full hfresh_r
  have hne_splits_a : ∀ p ∈ pre ++ suf, p.2 ≠ ℓ_a :=
    fun p hp => State.ne_of_lookup_loanShr_of_freshLoan hlook_full (hfreshSplits p (hsplit_eq ▸ hp))
  refine ⟨u_r, Ω'_r, hlook_full, hlook_rk, hupd_rk, ?_⟩
  rw [← Val.ty_of_update hlook_k hupd_k rfl]
  exact reborrowSharedBorrow_valStateRel_insert_split hS_l
    hloan hpart' hfreshLoan hfresh_r hne_r1
    (fun p hp => hne_r_snd p (hsplit_eq ▸ hp))
    hfreshAbs hupd'_hloan hrew' heval hnodupInner huniqInner huniq
    (fun p hp => hfreshSplits p (hsplit_eq ▸ hp))
    (fun p hp => hneSplits p (hsplit_eq ▸ hp))
    (hsplit_eq ▸ hnodupSplits)
    hrewSplits'
    hne_1a hne_ra hne_splits_a

/-! ## Section 4: `reborrowSharedLoan` Post-Relation Lemmas -/

private theorem Hole.UniqueAbsIn.of_rewriteBorrowShr_priv {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State} {h : Hole}
    (huniq : h.UniqueAbsIn Ω₁) (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) : h.UniqueAbsIn Ω₂ := by
  induction hrew with
  | refl => exact huniq
  | step _ _ hupd _ ih => exact ih.of_update hupd

private theorem Hole.UniqueAbsIn.of_rewriteBorrowShrRes_priv {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State} {h : Hole}
    (huniq : h.UniqueAbsIn Ω₁) (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) : h.UniqueAbsIn Ω₂ := by
  induction hrew with
  | refl => exact huniq
  | stepShr _ _ hupd _ ih => exact ih.of_update hupd
  | stepRes _ _ hupd _ ih => exact ih.of_update hupd

private theorem Hole.UniqueAbsIn.of_rewriteBorrowShrList_priv {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State} {h : Hole}
    (huniq : h.UniqueAbsIn Ω₁) (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) : h.UniqueAbsIn Ω₂ := by
  induction hrew with
  | nil _ => exact huniq
  | cons hstep _ ih => exact ih (huniq.of_rewriteBorrowShr_priv hstep)

/-- Base `ValStateRelEnv` wrapper for `StateRelEnv.reborrowSharedLoan` when the borrow loan `ℓ`
    is identical on both sides (`ℓ ≠ ℓ₁` and `∀ p ∈ splits, p.2 ≠ ℓ`). -/
theorem reborrowSL_valStateRel_same
    {S_l : EnvState} {Ω₁ Ω₂ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ : Loan} {τ_bor : Ty}
    {v v_keep v_fresh : Val} {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    {hv? : Option HLLC.Val}
    (hS_l : S_l.WF)
    (hlook : S_l.Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
    (hfreshLoan : S_l.Ω.FreshLoan ℓ₁)
    (hfreshAbs : S_l.Ω.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ splits, S_l.Ω.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃)
    (hne_1 : ℓ₁ ≠ ℓ)
    (hne_splits : ∀ p ∈ splits, p.2 ≠ ℓ) :
    ValStateRelEnv (.borrowShr ℓ τ_bor) S_l (.borrowShr ℓ τ_bor)
      (S_l.stepTo
        (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] })
        ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set
          (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) :=
  reborrowSharedLoan_valStateRel hS_l hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut
    hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits hne_1 hne_splits

/-- `ValStateRelEnv` wrapper for `StateRelEnv.reborrowSharedLoan` when `(ℓ_a, ℓ_r) ∈ splits`
    is an existing split pair. -/
theorem reborrowSL_valStateRel_mem_split
    {S_l : EnvState} {Ω₁ Ω₂ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ_a ℓ_r : Loan} {τ_bor : Ty}
    {v v_keep v_fresh : Val} {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    {hv? : Option HLLC.Val}
    (hS_l : S_l.WF)
    (hlook : S_l.Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
    (hfreshLoan : S_l.Ω.FreshLoan ℓ₁)
    (hfreshAbs : S_l.Ω.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ splits, S_l.Ω.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃)
    (hmem : (ℓ_a, ℓ_r) ∈ splits)
    (hne_1a : ℓ₁ ≠ ℓ_a)
    (hne_splits_a : ∀ p ∈ splits, p.2 ≠ ℓ_a) :
    ValStateRelEnv (.borrowShr ℓ_a τ_bor) S_l (.borrowShr ℓ_r τ_bor)
      (S_l.stepTo
        (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] })
        ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set
          (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) :=
  reborrowSharedLoan_valStateRel_mem_split hS_l hlook hpart hfreshLoan hfreshAbs hupd
    hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq
    hfreshSplits hneSplits hnodupSplits hrewSplits hmem hne_1a hne_splits_a

private theorem State.NoMixedLoans.set_of_no_loans_priv {Ω : State} (hno : Ω.NoMixedLoans)
    (id : Ident) {w : Val}
    (hls : ∀ ℓ, w.containsLoanShr ℓ = Bool.false)
    (hlm : ∀ ℓ, w.containsLoanMut ℓ = Bool.false)
    (hbm : ∀ ℓ, w.containsBorrowMut ℓ = Bool.false) :
    (Ω.set id w).NoMixedLoans := by
  intro ℓ hshr
  have hshr_Ω : Ω.containsLoanShr ℓ := by
    rcases hshr with ⟨id', u, hid, hc⟩ | hA
    · simp only [State.set_apply] at hid
      split at hid
      · cases hid; rw [hls ℓ] at hc; cases hc
      · exact Or.inl ⟨id', u, hid, hc⟩
    · exact Or.inr hA
  exact ⟨State.not_containsLoanMut_set_of_false (hno ℓ hshr_Ω).1 id (hlm ℓ),
    State.not_containsBorrowMut_set_of_false (hno ℓ hshr_Ω).2 id (hbm ℓ)⟩

private theorem reborrowSL_freshLoan_of_noMixedLoans_priv
    {Ω_l Ω₁ Ω₂ : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
    {splits : List (Loan × Loan)}
    (hnoMixed : Ω_l.NoMixedLoans)
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnoBor : ¬ Ω₂.containsBorrowShrRes ℓ₀) :
    Ω₂.FreshLoan ℓ₀ := by
  intro hcon
  have hshr_l : Ω_l.containsLoanShr ℓ₀ :=
    (State.containsLoanShr_iff_anyValTree _ ℓ₀).mpr
      (State.AnyValTree.of_lookup hlook (by simp [Val.treeSum, fLoanShr]))
  obtain ⟨hno_lm, hno_bm⟩ := hnoMixed ℓ₀ hshr_l
  rcases (State.containsLoan_iff_four Ω₂ ℓ₀).mp hcon with hls | hbs | hlm | hbm
  · apply hnoLoanShr
    rw [State.containsLoanShr_iff_anyValTree] at hls ⊢
    exact hrew.anyValTree_imp (fun _ _ => rfl) (fun _ _ => rfl) hls
  · exact hnoBor hbs
  · apply hno_lm
    rw [State.containsLoanMut_iff_anyValTree] at hlm ⊢
    rcases State.AnyValTree.of_update hupd
        (hrew.anyValTree_imp (fun _ _ => rfl) (fun _ _ => rfl) hlm) with hΩ | hvf
    · exact hΩ
    · simp only [Val.treeSum, fLoanMut, Nat.zero_add] at hvf
      exact State.AnyValTree.of_lookup hlook (by
        simp only [Val.treeSum, fLoanMut, Nat.zero_add]
        exact hpart.treeSum_pos_imp (fun _ _ => rfl) (Or.inr hvf))
  · apply hno_bm
    rw [State.containsBorrowMut_iff_anyValTree] at hbm ⊢
    rcases State.AnyValTree.of_update hupd
        (hrew.anyValTree_imp (fun _ _ => rfl) (fun _ _ => rfl) hbm) with hΩ | hvf
    · exact hΩ
    · simp only [Val.treeSum, fBorMut, Nat.zero_add] at hvf
      exact State.AnyValTree.of_lookup hlook (by
        simp only [Val.treeSum, fBorMut, Nat.zero_add]
        exact hpart.treeSum_pos_imp (fun _ _ => rfl) (Or.inr hvf))

/-- `ValStateRelEnv` wrapper for `StateRelEnv.reborrowSharedLoan` when `h_r = h_loan`
    (so `.borrowShr ℓ₀ τ_bor` on the left is rewritten to `.borrowShr ℓ₁ τ_bor` on the right). -/
theorem reborrowSL_valStateRel_01
    {S_l : EnvState} {Ω₁ Ω₂ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {τ_bor : Ty}
    {v v_keep v_fresh : Val} {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    {hv? : Option HLLC.Val}
    (hS_l : S_l.WF)
    (hlook : S_l.Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
    (hfreshLoan : S_l.Ω.FreshLoan ℓ₁)
    (hfreshAbs : S_l.Ω.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ splits, S_l.Ω.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃) :
    ValStateRelEnv (.borrowShr ℓ₀ τ_bor) S_l (.borrowShr ℓ₁ τ_bor)
      (S_l.stepTo
        (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] })
        ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set
          (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) := by
  refine valStateRelEnv_borrowShr_of_step τ_bor hS_l
    (StateRelEnv.reborrowSharedLoan (regions := regions) hlook hpart hfreshLoan hfreshAbs hupd
      hnoLoanShr hrew heval
      (Or.inr (reborrowSL_freshLoan_of_noMixedLoans_priv hS_l.wf_Ω.noMixedLoans hlook hpart hupd hnoLoanShr hrew))
      hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits)
    (fun x τ hv₀? hx_l => ?_)
  have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
  have hx₁ : Ω₁ (.var x) = none := (State.update_eq_none_iff hlook hupd (.var x)).mpr hx_l
  have hx₂ : Ω₂ (.var x) = none := (hrew.eq_none_iff (.var x)).mp hx₁
  have hne_10 : ℓ₁ ≠ ℓ₀ := State.ne_of_lookup_loanShr_of_freshLoan hlook hfreshLoan
  have hne_splits_0 : ∀ p ∈ splits, p.2 ≠ ℓ₀ :=
    fun p hp => State.ne_of_lookup_loanShr_of_freshLoan hlook (hfreshSplits p hp)
  have hrew_full : RewriteBorrowShrRes ℓ₀ ℓ₁ (Ω₁.set (.var x) (.borrowShr ℓ₀ τ)) (Ω₂.set (.var x) (.borrowShr ℓ₁ τ)) :=
    RewriteBorrowShrRes.stepShr_set_var hrew hx₁
  have hlook_set : (S_l.Ω.set (.var x) (.borrowShr ℓ₀ τ)).lookup h_loan = some (.loanShr ℓ₀ v) := by
    rw [State.lookup_set_ne_root _ _ hne, hlook]
  have hpart_set : SharedReborrowVal (S_l.Ω.set (.var x) (.borrowShr ℓ₀ τ)) v v_keep v_fresh splits :=
    hpart.set_borrowShr (.var x) ℓ₀ τ
  have hupd_set : (S_l.Ω.set (.var x) (.borrowShr ℓ₀ τ)).update h_loan (.loanShr ℓ₁ v_fresh) =
      some (Ω₁.set (.var x) (.borrowShr ℓ₀ τ)) := by
    rw [State.update_set_ne_root _ _ _ hne, hupd]; rfl
  have hnoLS_set : ¬ (Ω₁.set (.var x) (.borrowShr ℓ₀ τ)).containsLoanShr ℓ₀ :=
    State.not_containsLoanShr_set_of_false hnoLoanShr (.var x) rfl
  have hnoMixed_set : (S_l.Ω.set (.var x) (.borrowShr ℓ₀ τ)).NoMixedLoans :=
    hS_l.wf_Ω.noMixedLoans.set_of_no_loans_priv (.var x) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  refine ⟨_, StateRelEnv.reborrowSharedLoan
    (S_l := S_l.stepTo (S_l.Ω.set (.var x) (.borrowShr ℓ₀ τ)) (S_l.ρ.setOpt (progVar x) hv₀?))
    (regions := regions)
    hlook_set hpart_set
    (hfreshLoan.set_borrowShr_of_ne (.var x) hne_10)
    hfreshAbs
    hupd_set hnoLS_set hrew_full
    (EvalHoleOrVal.set_fresh_borrowShr τ hS_l hlook huniq heval hx_l)
    (Or.inr (reborrowSL_freshLoan_of_noMixedLoans_priv hnoMixed_set
      hlook_set hpart_set hupd_set hnoLS_set hrew_full))
    hnodupInner ?_
    ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq)
    (fun p hp => (hfreshSplits p hp).set_borrowShr_of_ne (.var x) (hne_splits_0 p hp))
    hneSplits
    hnodupSplits
    (hrewSplits.set_ne_root hx₂ (.borrowShr ℓ₁ τ)),
    lookup?_reborrow_setOpt_progVar v_fresh hv? S_l.ρ absId _ x hv₀?⟩
  intro Ω_c' hupd_c' ℓ' hmem'
  dsimp only [EnvState.stepTo] at hupd_c'
  obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
  rw [State.update_set_ne_root _ _ _ hne, hupd_c] at hupd_c'
  injection hupd_c' with hEq; subst hEq
  obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
  exact ⟨State.not_containsLoanShr_set_of_false h₁ (.var x) rfl,
    State.not_containsLoanMut_set_of_false h₂ (.var x) rfl,
    State.not_containsBorrowMut_set_of_false h₃ (.var x) rfl⟩

/-- `ValStateRelEnv` wrapper for `StateRelEnv.reborrowSharedLoan` when a new split `(ℓ_a, ℓ_r)`
    is inserted into `splits = pre ++ suf`. -/
theorem reborrowSL_valStateRel_insert_split
    {S_l : EnvState} {Ω₁ Ω₂ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ_a ℓ_r : Loan} {τ_bor : Ty}
    {v v'_k v_fresh : Val} {pre suf : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    {hv? : Option HLLC.Val}
    (hS_l : S_l.WF)
    (hlook : S_l.Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v'_k v_fresh (pre ++ (ℓ_a, ℓ_r) :: suf))
    (hfreshLoan : S_l.Ω.FreshLoan ℓ₁)
    (hfresh_r : S_l.Ω.FreshLoan ℓ_r)
    (hne_r1 : ℓ_r ≠ ℓ₁)
    (hne_r_splits : ∀ p ∈ pre ++ suf, ℓ_r ≠ p.2)
    (hfreshAbs : S_l.Ω.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ pre ++ suf, S_l.Ω.FreshLoan p.2)
    (hneSplits : ∀ p ∈ pre ++ suf, p.2 ≠ ℓ₁)
    (hnodupSplits : ((pre ++ suf).map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList (pre ++ suf) Ω₂ Ω₃)
    (hne_1a : ℓ₁ ≠ ℓ_a)
    (hne_ra : ℓ_r ≠ ℓ_a)
    (hne_splits_a : ∀ p ∈ pre ++ suf, p.2 ≠ ℓ_a) :
    ValStateRelEnv (.borrowShr ℓ_a τ_bor) S_l (.borrowShr ℓ_r τ_bor)
      (S_l.stepTo
        (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v'_k] })
        ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set
          (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) :=
  reborrowSharedLoan_valStateRel_insert_split hS_l
    hlook hpart hfreshLoan hfresh_r hne_r1 hne_r_splits hfreshAbs hupd hnoLoanShr hrew heval hnoMut
    hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
    hne_1a hne_ra hne_splits_a

/-- Direct-Wrap branch for `reborrowSharedLoan` when `SharedLoanStep.fresh` updates `v_fresh`
    to `v'_f` at `vh_f` (so `h_r = (h_loan.step .loanShr).append vh_f`) and `v` is directly wrapped at `vh_l`. -/
theorem reborrowSL_post_rel_fresh_wrap
    {S_l : EnvState} {Ω₁ Ω₂ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ_r : Loan} {τ_bor : Ty}
    {v v_keep v_fresh v'_f v'_l u_f w_l : Val} {vh_f vh_l : ValHole}
    {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    {hv? : Option HLLC.Val} (hS_l : S_l.WF)
    (hlook : S_l.Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
    (hfreshLoan : S_l.Ω.FreshLoan ℓ₁) (hfreshAbs : S_l.Ω.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ splits, S_l.Ω.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁) (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃)
    (hfresh_push : (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).FreshLoan ℓ_r)
    (hlook_f : v_fresh.lookup vh_f = some u_f)
    (hupd_f : v_fresh.update vh_f (.loanShr ℓ_r u_f) = some v'_f)
    (hlook_l : v.lookup vh_l = some w_l) (hnotLoan_l : ∀ ℓ w, w_l ≠ .loanShr ℓ w)
    (hnotStep_l : ∀ (h' : Hole), (h_loan.step .loanShr).append vh_l ≠ h'.step .loanShr)
    (hupd_l : v.update vh_l (.loanShr ℓ_r w_l) = some v'_l)
    (hpart' : SharedReborrowVal S_l.Ω v'_l v_keep v'_f splits) :
    ∃ Ω'_l u_r Ω'_3,
      S_l.Ω.lookup ((h_loan.step .loanShr).append vh_l) = some w_l ∧
      S_l.Ω.update ((h_loan.step .loanShr).append vh_l) (.loanShr ℓ_r w_l) = some Ω'_l ∧
      Ω₃.lookup ((h_loan.step .loanShr).append vh_f) = some u_r ∧
      Ω₃.update ((h_loan.step .loanShr).append vh_f) (.loanShr ℓ_r u_r) = some Ω'_3 ∧
      ValStateRelEnv (.borrowShr ℓ_r τ_bor) (S_l.stepTo Ω'_l S_l.ρ) (.borrowShr ℓ_r τ_bor)
        (S_l.stepTo
          (Ω'_3.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] })
          ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set
            (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) := by
  obtain ⟨hfresh_r, hne_r0, hne_r1, hne_r_splits⟩ :=
    reborrowSL_freshLoan_back hlook hpart hupd hrew hrewSplits hfresh_push
  have hne_r_snd : ∀ p ∈ splits, ℓ_r ≠ p.2 := fun p hp => (hne_r_splits p hp).2
  obtain ⟨Ω'_l, hlook_full, hupd_full, _, hlook_hloan', hupd_eq, hnodup', huniqInner'⟩ :=
    State.update_loanShr_sub_props hlook hlook_l hupd_l hfresh_r hnodupInner huniqInner
  obtain ⟨hS'_l, _, _, _, heval'⟩ :=
    wf_and_evalHoleOrVal_of_wrap_sub_loanShr hS_l hlook hpart huniq heval
      hlook_l hupd_l hlook_full hupd_full hfresh_r hnotLoan_l hnotStep_l
  have hlook₁ : Ω₁.lookup h_loan = some (.loanShr ℓ₁ v_fresh) := State.lookup_of_update hupd
  have hstep₁ : Ω₁.lookup (h_loan.step .loanShr) = some v_fresh := by simp [State.lookup, hlook₁]
  have hlook₁_f : Ω₁.lookup ((h_loan.step .loanShr).append vh_f) = some u_f :=
    (State.lookup_append hstep₁ vh_f).trans hlook_f
  obtain ⟨Ω'_1, hupd'_1, _⟩ := State.update_lookup_self hlook₁ (.loanShr ℓ₁ v'_f)
  have hupd₁_f : Ω₁.update ((h_loan.step .loanShr).append vh_f) (.loanShr ℓ_r u_f) = some Ω'_1 := by
    rw [State.update_append hstep₁ vh_f hupd_f]; simpa [State.update, hlook₁] using hupd'_1
  have hupd'_hloan : Ω'_l.update h_loan (.loanShr ℓ₁ v'_f) = some Ω'_1 := by
    rw [hupd_eq, ← State.update_idem hupd (.loanShr ℓ₁ v'_f)]; exact hupd'_1
  obtain ⟨u₂, Ω'_2, hlook₂_f, hupd₂_f, hrew'⟩ := hrew.of_wrapLoanShr hlook₁_f hupd₁_f
  obtain ⟨u_r, Ω'_3, hlook_3f, hupd_3f, hrewSplits'⟩ := hrewSplits.of_wrapLoanShr hlook₂_f hupd₂_f
  have hnoLoanShr' : ¬ Ω'_1.containsLoanShr ℓ₀ :=
    State.not_containsLoanShr_of_update_loanShr_ne hnoLoanShr hlook₁_f hne_r0.symm hupd₁_f
  have hnoMut' : Ω'_1 = Ω'_2 ∨ (¬ Ω'_2.containsBorrowShrRes ℓ₀ → Ω'_2.FreshLoan ℓ₀) := by
    rcases hnoMut with rfl | hfn
    · left
      rw [hlook₁_f] at hlook₂_f; injection hlook₂_f with hEq_u; subst hEq_u
      rw [hupd₁_f] at hupd₂_f; injection hupd₂_f with hEq_2
    · right
      intro hno'_2
      have huniq_2 : ((h_loan.step .loanShr).append vh_f).UniqueAbsIn Ω₂ :=
        (((huniq.of_update hupd).of_absId?_eq (by simp)).of_rewriteBorrowShrRes_priv hrew)
      have hinv_2 : Ω'_2.update ((h_loan.step .loanShr).append vh_f) u₂ = some Ω₂ :=
        State.update_inv_of_uniqueAbsIn huniq_2 hlook₂_f hupd₂_f
      have hu₂_no : u₂.containsBorrowShrRes ℓ₀ = Bool.false := by
        have h := Val.containsBorrowShrRes_false_of_lookup_not_containsBorrowShrRes
          (State.lookup_of_update hupd₂_f) hno'_2
        simpa [Val.containsBorrowShrRes] using h
      have hno_2 : ¬ Ω₂.containsBorrowShrRes ℓ₀ :=
        State.not_containsBorrowShrRes_of_update_any hno'_2 hinv_2 hu₂_no
      exact (hfn hno_2).of_update_loanShr_ne hlook₂_f hne_r0.symm hupd₂_f
  refine ⟨Ω'_l, u_r, Ω'_3, hlook_full, hupd_full, hlook_3f, hupd_3f, ?_⟩
  rw [← Val.ty_of_update hlook_f hupd_f rfl, ← bindValSymsOptEnv_of_wrap_loanShr hlook_f hupd_f]
  exact reborrowSL_valStateRel_same hS'_l
    hlook_hloan' (hpart'.of_update_loanShr hlook_full hupd_full)
    (hfreshLoan.of_update_loanShr_ne hlook_full hne_r1.symm hupd_full)
    (hfreshAbs.of_update hupd_full) hupd'_hloan hnoLoanShr' hrew' heval' hnoMut' hnodup' huniqInner'
    (huniq.of_update hupd_full)
    (fun p hp => (hfreshSplits p hp).of_update_loanShr_ne hlook_full (hne_r_snd p hp).symm hupd_full)
    hneSplits hnodupSplits hrewSplits' hne_r1.symm (fun p hp => (hne_r_snd p hp).symm)

/-- Split-Kept branch for `reborrowSharedLoan` when `SharedLoanStep.fresh` updates `v_fresh`
    to `v'_f` at `vh_f` and `v.lookup vh_l = some (.loanShr ℓ_a w_l)` is reused on the left via a new split `(ℓ_a, ℓ_r)`. -/
theorem reborrowSL_post_rel_fresh_split
    {S_l : EnvState} {Ω₁ Ω₂ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ_a ℓ_r : Loan} {τ_bor : Ty}
    {v v_keep v_fresh v'_f u_f w_l : Val} {vh_f vh_l : ValHole}
    {splits pre suf : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    {hv? : Option HLLC.Val} (hS_l : S_l.WF)
    (hlook : S_l.Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
    (hfreshLoan : S_l.Ω.FreshLoan ℓ₁) (hfreshAbs : S_l.Ω.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ splits, S_l.Ω.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁) (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃)
    (hfresh_push : (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).FreshLoan ℓ_r)
    (hlook_f : v_fresh.lookup vh_f = some u_f)
    (hupd_f : v_fresh.update vh_f (.loanShr ℓ_r u_f) = some v'_f)
    (hlook_l : v.lookup vh_l = some (.loanShr ℓ_a w_l))
    (hsplit_eq : splits = pre ++ suf)
    (hpart' : SharedReborrowVal S_l.Ω v v_keep v'_f (pre ++ (ℓ_a, ℓ_r) :: suf)) :
    ∃ u_r Ω'_3,
      S_l.Ω.lookup ((h_loan.step .loanShr).append vh_l) = some (.loanShr ℓ_a w_l) ∧
      Ω₃.lookup ((h_loan.step .loanShr).append vh_f) = some u_r ∧
      Ω₃.update ((h_loan.step .loanShr).append vh_f) (.loanShr ℓ_r u_r) = some Ω'_3 ∧
      ValStateRelEnv (.borrowShr ℓ_a τ_bor) S_l (.borrowShr ℓ_r τ_bor)
        (S_l.stepTo
          (Ω'_3.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] })
          ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set
            (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) := by
  obtain ⟨hfresh_r, hne_r0, hne_r1, hne_r_splits⟩ :=
    reborrowSL_freshLoan_back hlook hpart hupd hrew hrewSplits hfresh_push
  have hne_r_snd : ∀ p ∈ splits, ℓ_r ≠ p.2 := fun p hp => (hne_r_splits p hp).2
  have hstep : S_l.Ω.lookup (h_loan.step .loanShr) = some v := by simp [State.lookup, hlook]
  have hlook_full : S_l.Ω.lookup ((h_loan.step .loanShr).append vh_l) = some (.loanShr ℓ_a w_l) :=
    (State.lookup_append hstep vh_l).trans hlook_l
  have hlook₁ : Ω₁.lookup h_loan = some (.loanShr ℓ₁ v_fresh) := State.lookup_of_update hupd
  have hstep₁ : Ω₁.lookup (h_loan.step .loanShr) = some v_fresh := by simp [State.lookup, hlook₁]
  have hlook₁_f : Ω₁.lookup ((h_loan.step .loanShr).append vh_f) = some u_f :=
    (State.lookup_append hstep₁ vh_f).trans hlook_f
  obtain ⟨Ω'_1, hupd'_1, _⟩ := State.update_lookup_self hlook₁ (.loanShr ℓ₁ v'_f)
  have hupd₁_f : Ω₁.update ((h_loan.step .loanShr).append vh_f) (.loanShr ℓ_r u_f) = some Ω'_1 := by
    rw [State.update_append hstep₁ vh_f hupd_f]; simpa [State.update, hlook₁] using hupd'_1
  have hupd'_hloan : S_l.Ω.update h_loan (.loanShr ℓ₁ v'_f) = some Ω'_1 := by
    rw [← State.update_idem hupd (.loanShr ℓ₁ v'_f)]; exact hupd'_1
  obtain ⟨u₂, Ω'_2, hlook₂_f, hupd₂_f, hrew'⟩ := hrew.of_wrapLoanShr hlook₁_f hupd₁_f
  obtain ⟨u_r, Ω'_3, hlook_3f, hupd_3f, hrewSplits'⟩ := (hsplit_eq ▸ hrewSplits).of_wrapLoanShr hlook₂_f hupd₂_f
  have hnoLoanShr' : ¬ Ω'_1.containsLoanShr ℓ₀ :=
    State.not_containsLoanShr_of_update_loanShr_ne hnoLoanShr hlook₁_f hne_r0.symm hupd₁_f
  have hnoMut' : Ω'_1 = Ω'_2 ∨ (¬ Ω'_2.containsBorrowShrRes ℓ₀ → Ω'_2.FreshLoan ℓ₀) := by
    rcases hnoMut with rfl | hfn
    · left
      rw [hlook₁_f] at hlook₂_f; injection hlook₂_f with hEq_u; subst hEq_u
      rw [hupd₁_f] at hupd₂_f; injection hupd₂_f with hEq_2
    · right
      intro hno'_2
      have huniq_2 : ((h_loan.step .loanShr).append vh_f).UniqueAbsIn Ω₂ :=
        (((huniq.of_update hupd).of_absId?_eq (by simp)).of_rewriteBorrowShrRes_priv hrew)
      have hinv_2 : Ω'_2.update ((h_loan.step .loanShr).append vh_f) u₂ = some Ω₂ :=
        State.update_inv_of_uniqueAbsIn huniq_2 hlook₂_f hupd₂_f
      have hu₂_no : u₂.containsBorrowShrRes ℓ₀ = Bool.false := by
        have h := Val.containsBorrowShrRes_false_of_lookup_not_containsBorrowShrRes
          (State.lookup_of_update hupd₂_f) hno'_2
        simpa [Val.containsBorrowShrRes] using h
      have hno_2 : ¬ Ω₂.containsBorrowShrRes ℓ₀ :=
        State.not_containsBorrowShrRes_of_update_any hno'_2 hinv_2 hu₂_no
      exact (hfn hno_2).of_update_loanShr_ne hlook₂_f hne_r0.symm hupd₂_f
  have hne_1a : ℓ₁ ≠ ℓ_a := State.ne_of_lookup_loanShr_of_freshLoan hlook_full hfreshLoan
  have hne_ra : ℓ_r ≠ ℓ_a := State.ne_of_lookup_loanShr_of_freshLoan hlook_full hfresh_r
  have hne_splits_a : ∀ p ∈ pre ++ suf, p.2 ≠ ℓ_a :=
    fun p hp => State.ne_of_lookup_loanShr_of_freshLoan hlook_full (hfreshSplits p (hsplit_eq ▸ hp))
  refine ⟨u_r, Ω'_3, hlook_full, hlook_3f, hupd_3f, ?_⟩
  rw [← Val.ty_of_update hlook_f hupd_f rfl, ← bindValSymsOptEnv_of_wrap_loanShr hlook_f hupd_f]
  exact reborrowSL_valStateRel_insert_split hS_l
    hlook hpart' hfreshLoan hfresh_r hne_r1 (fun p hp => hne_r_snd p (hsplit_eq ▸ hp))
    hfreshAbs hupd'_hloan hnoLoanShr' hrew' heval hnoMut' hnodupInner huniqInner huniq
    (fun p hp => hfreshSplits p (hsplit_eq ▸ hp)) (fun p hp => hneSplits p (hsplit_eq ▸ hp))
    (hsplit_eq ▸ hnodupSplits) hrewSplits' hne_1a hne_ra hne_splits_a

/-- Direct-Wrap branch for `reborrowSharedLoan` when `SharedLoanStep.fresh` updates `v_keep`
    to `v'_k` at `vh_k` in `A_new` and `v` is directly wrapped at `vh_l` into `v'_l`. -/
theorem reborrowSL_post_rel_keep_wrap
    {S_l : EnvState} {Ω₁ Ω₂ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ_r : Loan} {τ_bor : Ty}
    {v v_keep v_fresh v'_k v'_l w_l : Val} {vh_l : ValHole}
    {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    {hv? : Option HLLC.Val} (hS_l : S_l.WF)
    (hlook : S_l.Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
    (hfreshLoan : S_l.Ω.FreshLoan ℓ₁) (hfreshAbs : S_l.Ω.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ splits, S_l.Ω.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁) (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃)
    (hfresh_push : (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).FreshLoan ℓ_r)
    (hlook_l : v.lookup vh_l = some w_l) (hnotLoan_l : ∀ ℓ w, w_l ≠ .loanShr ℓ w)
    (hnotStep_l : ∀ (h' : Hole), (h_loan.step .loanShr).append vh_l ≠ h'.step .loanShr)
    (hupd_l : v.update vh_l (.loanShr ℓ_r w_l) = some v'_l)
    (hpart' : SharedReborrowVal S_l.Ω v'_l v'_k v_fresh splits) :
    ∃ Ω'_l,
      S_l.Ω.lookup ((h_loan.step .loanShr).append vh_l) = some w_l ∧
      S_l.Ω.update ((h_loan.step .loanShr).append vh_l) (.loanShr ℓ_r w_l) = some Ω'_l ∧
      ValStateRelEnv (.borrowShr ℓ_r τ_bor) (S_l.stepTo Ω'_l S_l.ρ) (.borrowShr ℓ_r τ_bor)
        (S_l.stepTo
          (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v'_k] })
          ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set
            (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) := by
  obtain ⟨hfresh_r, _, hne_r1, hne_r_splits⟩ :=
    reborrowSL_freshLoan_back hlook hpart hupd hrew hrewSplits hfresh_push
  have hne_r_snd : ∀ p ∈ splits, ℓ_r ≠ p.2 := fun p hp => (hne_r_splits p hp).2
  obtain ⟨Ω'_l, hlook_full, hupd_full, _, hlook_hloan', hupd_eq, hnodup', huniqInner'⟩ :=
    State.update_loanShr_sub_props hlook hlook_l hupd_l hfresh_r hnodupInner huniqInner
  obtain ⟨hS'_l, _, _, _, heval'⟩ :=
    wf_and_evalHoleOrVal_of_wrap_sub_loanShr hS_l hlook hpart huniq heval
      hlook_l hupd_l hlook_full hupd_full hfresh_r hnotLoan_l hnotStep_l
  refine ⟨Ω'_l, hlook_full, hupd_full, ?_⟩
  exact reborrowSL_valStateRel_same hS'_l
    hlook_hloan'
    (hpart'.of_update_loanShr hlook_full hupd_full)
    (hfreshLoan.of_update_loanShr_ne hlook_full hne_r1.symm hupd_full)
    (hfreshAbs.of_update hupd_full)
    ((hupd_eq _).trans hupd)
    hnoLoanShr hrew heval' hnoMut hnodup' huniqInner'
    (huniq.of_update hupd_full)
    (fun p hp => (hfreshSplits p hp).of_update_loanShr_ne hlook_full (hne_r_snd p hp).symm hupd_full)
    hneSplits hnodupSplits hrewSplits
    hne_r1.symm
    (fun p hp => (hne_r_snd p hp).symm)

/-- Sym-Wrap branch for `reborrowSharedLoan` when `SharedLoanStep.fresh` updates `v_keep`
    inside a `.sym σ τ`-coarsened subvalue of `v_fresh`. -/
theorem reborrowSL_post_rel_keep_sym_wrap
    {S_l : EnvState} {Ω₁ Ω₂ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ_r : Loan} {τ_bor : Ty}
    {v v_keep v_fresh v'_k v'_l v_f_mid w_l w_sym : Val} {vh_l vh_f_sym : ValHole}
    {σ : SymId} {τ : Ty} {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    {hv? : Option HLLC.Val} (hS_l : S_l.WF)
    (hlook : S_l.Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
    (hfreshLoan : S_l.Ω.FreshLoan ℓ₁) (hfreshAbs : S_l.Ω.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ splits, S_l.Ω.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁) (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃)
    (hfresh_push : (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).FreshLoan ℓ_r)
    (hlook_l : v.lookup vh_l = some w_l) (hnotLoan_l : ∀ ℓ w, w_l ≠ .loanShr ℓ w)
    (hnotStep_l : ∀ (h' : Hole), (h_loan.step .loanShr).append vh_l ≠ h'.step .loanShr)
    (hupd_l : v.update vh_l (.loanShr ℓ_r w_l) = some v'_l)
    (hpart_mid : SharedReborrowVal S_l.Ω v'_l v'_k v_f_mid splits)
    (hlook_sym : v_f_mid.lookup vh_f_sym = some w_sym)
    (hupd_sym : v_f_mid.update vh_f_sym (.sym σ τ) = some v_fresh)
    (hplain : w_sym.isPlainVal = Bool.true) (hfreshSym : S_l.Ω.FreshSym σ)
    (hsize : w_sym.sizeof = τ.sizeof) (hty : w_sym.ty = τ)
    (hnot_sym_mid : v_f_mid.containsSym σ = Bool.false) :
    ∃ Ω'_l,
      S_l.Ω.lookup ((h_loan.step .loanShr).append vh_l) = some w_l ∧
      S_l.Ω.update ((h_loan.step .loanShr).append vh_l) (.loanShr ℓ_r w_l) = some Ω'_l ∧
      ValStateRelEnv (.borrowShr ℓ_r τ_bor) (S_l.stepTo Ω'_l S_l.ρ) (.borrowShr ℓ_r τ_bor)
        (S_l.stepTo
          (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v'_k] })
          ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set
            (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) := by
  obtain ⟨hfresh_r, _, hne_r1, hne_r_splits⟩ :=
    reborrowSL_freshLoan_back hlook hpart hupd hrew hrewSplits hfresh_push
  have hne_r_snd : ∀ p ∈ splits, ℓ_r ≠ p.2 := fun p hp => (hne_r_splits p hp).2
  obtain ⟨Ω'_l, hlook_full, hupd_full, _, hlook_hloan', hupd_eq, hnodup', huniqInner'⟩ :=
    State.update_loanShr_sub_props hlook hlook_l hupd_l hfresh_r hnodupInner huniqInner
  obtain ⟨hS'_l, hv_v, rfl, hev_v'_l, heval'⟩ :=
    wf_and_evalHoleOrVal_of_wrap_sub_loanShr hS_l hlook hpart huniq heval
      hlook_l hupd_l hlook_full hupd_full hfresh_r hnotLoan_l hnotStep_l
  obtain ⟨Ω₁_mid, hupd₁_mid, hlook₁_mid⟩ := State.update_lookup_self hlook_hloan' (.loanShr ℓ₁ v_f_mid)
  have hstep₁_mid : Ω₁_mid.lookup (h_loan.step .loanShr) = some v_f_mid := by
    simp [State.lookup, hlook₁_mid]
  let h_sym : Hole := (h_loan.step .loanShr).append vh_f_sym
  have hlook₁_sym : Ω₁_mid.lookup h_sym = some w_sym :=
    (State.lookup_append hstep₁_mid vh_f_sym).trans hlook_sym
  have hupd₁_sym : Ω₁_mid.update h_sym (.sym σ τ) = some Ω₁ := by
    rw [State.update_append hstep₁_mid vh_f_sym hupd_sym]
    simp only [State.update, hlook₁_mid]
    rw [State.update_idem hupd₁_mid, hupd_eq]
    exact hupd
  obtain ⟨Ω₂_mid, hlook₂_sym, hupd₂_sym, hrew_mid⟩ :=
    hrew.of_unreplace_sym hlook₁_sym hupd₁_sym
  obtain ⟨Ω₃_mid, hlook₃_sym, hupd₃_sym, hrewSplits_mid⟩ :=
    hrewSplits.of_unreplace_sym hlook₂_sym hupd₂_sym
  have huniq_1_mid : h_sym.UniqueAbsIn Ω₁_mid :=
    ((huniq.of_update hupd_full).of_update hupd₁_mid).of_absId?_eq (by simp [h_sym])
  have hinv_1 : Ω₁.update h_sym w_sym = some Ω₁_mid :=
    State.update_inv_of_uniqueAbsIn huniq_1_mid hlook₁_sym hupd₁_sym
  have hnoLoanShr_mid : ¬ Ω₁_mid.containsLoanShr ℓ₀ :=
    State.not_containsLoanShr_of_update hnoLoanShr hinv_1 (Val.containsLoanShr_false_of_isPlainVal hplain ℓ₀)
  have huniq_2_mid : h_sym.UniqueAbsIn Ω₂_mid := huniq_1_mid.of_rewriteBorrowShrRes_priv hrew_mid
  have hinv_2 : Ω₂.update h_sym w_sym = some Ω₂_mid :=
    State.update_inv_of_uniqueAbsIn huniq_2_mid hlook₂_sym hupd₂_sym
  have hnoMut_mid : Ω₁_mid = Ω₂_mid ∨ (¬ Ω₂_mid.containsBorrowShrRes ℓ₀ → Ω₂_mid.FreshLoan ℓ₀) := by
    rcases hnoMut with rfl | hfn
    · left
      rw [hinv_1] at hinv_2; injection hinv_2 with hEq
    · right
      intro hno_mid
      have hno_2 : ¬ Ω₂.containsBorrowShrRes ℓ₀ :=
        State.not_containsBorrowShrRes_of_update_any hno_mid hupd₂_sym rfl
      exact (hfn hno_2).of_update hinv_2 (Val.containsLoan_false_of_isPlainVal_priv hplain ℓ₀)
  refine ⟨Ω'_l, hlook_full, hupd_full, ?_⟩
  rw [Val.ty_of_update hlook_sym hupd_sym hty.symm]
  let A_k : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_f_mid.ty, .loanShr ℓ₀ v'_k] }
  have hpart_upd := hpart_mid.of_update_loanShr hlook_full hupd_full
  have hne_abs : h_sym.absId? ≠ some absId := by
    simpa [h_sym] using Hole.absId?_ne_of_lookup_of_freshAbsId hlook hfreshAbs
  have hlook_push_sym : (Ω₃_mid.pushAbs A_k).lookup h_sym = some w_sym :=
    (State.lookup_pushAbs_of_absId?_ne_priv hne_abs).trans hlook₃_sym
  have hupd_push_sym : (Ω₃_mid.pushAbs A_k).update h_sym (.sym σ τ) = some (Ω₃.pushAbs A_k) := by
    rw [State.update_pushAbs_of_absId?_ne_priv hne_abs, hupd₃_sym]; rfl
  have hfreshSym_l' : Ω'_l.FreshSym σ := hfreshSym.of_update_loanShr hlook_full hupd_full
  have hvk'_no_of : ∀ σ', Ω'_l.FreshSym σ' → v'_k.containsSym σ' = Bool.false := fun σ' hf => by
    rw [hpart_upd.containsSym_keep_eq σ']
    simpa [Val.containsSym] using Val.containsSym_false_of_lookup_freshSym hlook_hloan' hf
  have hfreshSym_push_mid : (Ω₃_mid.pushAbs A_k).FreshSym σ :=
    (((hfreshSym_l'.of_update_any hupd₁_mid (by simpa [Val.containsSym] using hnot_sym_mid)).of_rewriteBorrowShrRes
      hrew_mid).of_rewriteBorrowShrList hrewSplits_mid).pushAbs_of_false
      (by simp [A_k, RegionAbs.containsSym, List.any_cons, List.any_nil, Val.containsSym, hvk'_no_of σ hfreshSym_l'])
  have huniq_3_mid : h_sym.UniqueAbsIn Ω₃_mid := huniq_2_mid.of_rewriteBorrowShrList_priv hrewSplits_mid
  have huniq_push_mid : h_sym.UniqueAbsIn (Ω₃_mid.pushAbs A_k) := by
    unfold Hole.UniqueAbsIn at huniq_3_mid ⊢
    cases habs : h_sym.absId? with
    | none => trivial
    | some a =>
      rw [habs] at huniq_3_mid
      have hne_a : a ≠ absId := fun e => hne_abs (habs.trans (congrArg some e))
      simp only [State.UniqueAbsAt, State.pushAbs, List.countP_append, List.countP_cons, List.countP_nil]
      rw [beq_false_of_ne hne_a.symm]; exact huniq_3_mid
  obtain ⟨hv_w, hev_w_fn, hlook_fn⟩ :=
    reborrow_sym_wrap_lookup?_eq (Ω_target := Ω₃.pushAbs A_k)
      (.lam (tmpVar 0) (.val (.lit .unit))) hpart_upd hev_v'_l
      hlook_sym hupd_sym hplain hnot_sym_mid (fun σ' hf hvf_f =>
        (((hf.of_update_any ((hupd_eq _).trans hupd) (by simpa [Val.containsSym] using hvf_f)).of_rewriteBorrowShrRes
          hrew).of_rewriteBorrowShrList hrewSplits).pushAbs_of_false
          (by simp [A_k, RegionAbs.containsSym, List.any_cons, List.any_nil, Val.containsSym, hvk'_no_of σ' hf]))
  have hfreshAbs' : Ω'_l.FreshAbsId absId := hfreshAbs.of_update hupd_full
  refine valStateRelEnv_borrowShr_of_live_step τ_bor hS'_l ⟨_, (StateRelEnv.reborrowSharedLoan
    (S_l := S_l.stepTo Ω'_l S_l.ρ) (regions := regions) hlook_hloan' hpart_upd
    (hfreshLoan.of_update_loanShr_ne hlook_full hne_r1.symm hupd_full) hfreshAbs'
    hupd₁_mid hnoLoanShr_mid hrew_mid heval' hnoMut_mid hnodup' huniqInner' (huniq.of_update hupd_full)
    (fun p hp => (hfreshSplits p hp).of_update_loanShr_ne hlook_full (hne_r_snd p hp).symm hupd_full)
    hneSplits hnodupSplits hrewSplits_mid).trans (StateRelEnv.toSymbolic
      hlook_push_sym hplain hfreshSym_push_mid hupd_push_sym
      (hev_w_fn _ S_l.ρ (fun _ => rfl)) hsize hty huniq_push_mid), hlook_fn S_l.ρ⟩
    (fun x τ₀ hv₀? hx'_l => ?_)
  have hne := State.root_ne_id_of_lookup_of_eq_none hlook_hloan' hx'_l
  have hx₁_mid : Ω₁_mid (.var x) = none := (State.update_eq_none_iff hlook_hloan' hupd₁_mid (.var x)).mpr hx'_l
  have hne_sym := State.root_ne_id_of_lookup_of_eq_none hlook₁_sym hx₁_mid
  have hx₂_mid : Ω₂_mid (.var x) = none := (hrew_mid.eq_none_iff (.var x)).mp hx₁_mid
  have hnoMut_mid_set :
      Ω₁_mid.set (.var x) (.borrowShr ℓ_r τ₀) = Ω₂_mid.set (.var x) (.borrowShr ℓ_r τ₀) ∨
      (¬ (Ω₂_mid.set (.var x) (.borrowShr ℓ_r τ₀)).containsBorrowShrRes ℓ₀ →
        (Ω₂_mid.set (.var x) (.borrowShr ℓ_r τ₀)).FreshLoan ℓ₀) := by
    rcases hnoMut_mid with rfl | hfn
    · exact Or.inl rfl
    · refine Or.inr (fun hno_set => ?_)
      have hne_0 : ℓ₀ ≠ ℓ_r := fun hEq => by
        subst hEq
        exact hno_set (Or.inl ⟨.var x, .borrowShr ℓ₀ τ₀, State.set_self Ω₂_mid (.var x) _, by simp [Val.containsBorrowShrRes]⟩)
      exact (hfn (fun h => hno_set (State.containsBorrowShrRes_set_of_none hx₂_mid h))).set_borrowShr_of_ne (.var x) hne_0
  refine ⟨_, (StateRelEnv.reborrowSharedLoan
    (S_l := S_l.stepTo (Ω'_l.set (.var x) (.borrowShr ℓ_r τ₀)) (S_l.ρ.setOpt (progVar x) hv₀?))
    (regions := regions)
    (by change (Ω'_l.set (.var x) (.borrowShr ℓ_r τ₀)).lookup h_loan = _; rw [State.lookup_set_ne_root _ _ hne, hlook_hloan'])
    (hpart_upd.set_borrowShr (.var x) ℓ_r τ₀)
    ((hfreshLoan.of_update_loanShr_ne hlook_full hne_r1.symm hupd_full).set_borrowShr_of_ne (.var x) hne_r1.symm)
    hfreshAbs'
    (by change (Ω'_l.set (.var x) (.borrowShr ℓ_r τ₀)).update h_loan _ = _; rw [State.update_set_ne_root _ _ _ hne, hupd₁_mid]; rfl)
    (State.not_containsLoanShr_set_of_false hnoLoanShr_mid (.var x) rfl)
    (hrew_mid.set_ne_root hx₁_mid (.borrowShr ℓ_r τ₀))
    (EvalHoleOrVal.set_fresh_borrowShr τ₀ hS'_l hlook_hloan' (huniq.of_update hupd_full) heval' hx'_l)
    hnoMut_mid_set hnodup' ?_ ((Hole.uniqueAbsIn_set _ _ _ _).mpr (huniq.of_update hupd_full))
    (fun p hp => ((hfreshSplits p hp).of_update_loanShr_ne hlook_full (hne_r_snd p hp).symm hupd_full).set_borrowShr_of_ne (.var x) (hne_r_snd p hp).symm)
    hneSplits hnodupSplits (hrewSplits_mid.set_ne_root hx₂_mid (.borrowShr ℓ_r τ₀))).trans (StateRelEnv.toSymbolic
      (by change ((Ω₃_mid.pushAbs A_k).set (.var x) (.borrowShr ℓ_r τ₀)).lookup h_sym = _; rw [State.lookup_set_ne_root _ _ hne_sym, hlook_push_sym])
      hplain (hfreshSym_push_mid.set_of_false (.var x) rfl)
      (by change ((Ω₃_mid.pushAbs A_k).set (.var x) (.borrowShr ℓ_r τ₀)).update h_sym _ = _; rw [State.update_set_ne_root _ _ _ hne_sym, hupd_push_sym]; rfl)
      (hev_w_fn _ (S_l.ρ.setOpt (progVar x) hv₀?) (fun σ' => HLLCEnv.lookup?_setOpt_of_ne S_l.ρ (progVar_ne_symVar x σ').symm hv₀?))
      hsize hty ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq_push_mid)),
    fun y hy => (hlook_fn (S_l.ρ.setOpt (progVar x) hv₀?) y hy).trans
      (lookup?_reborrow_setOpt_progVar v_fresh (some hv_v) S_l.ρ absId _ x hv₀? y)⟩
  intro Ω_c' hupd_c' ℓ' hmem'
  dsimp only [EnvState.stepTo] at hupd_c'
  obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook_hloan' (.lit .unit)
  rw [State.update_set_ne_root _ _ _ hne, hupd_c] at hupd_c'
  injection hupd_c' with hEq; subst hEq
  obtain ⟨h₁, h₂, h₃⟩ := huniqInner' Ω_c hupd_c ℓ' hmem'
  exact ⟨State.not_containsLoanShr_set_of_false h₁ (.var x) rfl,
    State.not_containsLoanMut_set_of_false h₂ (.var x) rfl,
    State.not_containsBorrowMut_set_of_false h₃ (.var x) rfl⟩

/-- Split-Fresh branch for `reborrowSharedLoan` when `SharedLoanStep.fresh` updates `v_keep`
    to `v'_k` at `vh_k` in `A_new` and `v.lookup vh_l = some (.loanShr ℓ_a w_l)` is reused on the left via a new split `(ℓ_a, ℓ_r)`. -/
theorem reborrowSL_post_rel_keep_split
    {S_l : EnvState} {Ω₁ Ω₂ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ_a ℓ_r : Loan} {τ_bor : Ty}
    {v v_keep v_fresh v'_k w_l : Val} {vh_l : ValHole}
    {splits pre suf : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    {hv? : Option HLLC.Val} (hS_l : S_l.WF)
    (hlook : S_l.Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
    (hfreshLoan : S_l.Ω.FreshLoan ℓ₁) (hfreshAbs : S_l.Ω.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ splits, S_l.Ω.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁) (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃)
    (hfresh_push : (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).FreshLoan ℓ_r)
    (hlook_l : v.lookup vh_l = some (.loanShr ℓ_a w_l))
    (hsplit_eq : splits = pre ++ suf)
    (hpart' : SharedReborrowVal S_l.Ω v v'_k v_fresh (pre ++ (ℓ_a, ℓ_r) :: suf)) :
    S_l.Ω.lookup ((h_loan.step .loanShr).append vh_l) = some (.loanShr ℓ_a w_l) ∧
    ValStateRelEnv (.borrowShr ℓ_a τ_bor) S_l (.borrowShr ℓ_r τ_bor)
      (S_l.stepTo
        (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v'_k] })
        ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set
          (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) := by
  obtain ⟨hfresh_r, _, hne_r1, hne_r_splits⟩ :=
    reborrowSL_freshLoan_back hlook hpart hupd hrew hrewSplits hfresh_push
  have hne_r_snd : ∀ p ∈ splits, ℓ_r ≠ p.2 := fun p hp => (hne_r_splits p hp).2
  have hstep : S_l.Ω.lookup (h_loan.step .loanShr) = some v := by simp [State.lookup, hlook]
  have hlook_full : S_l.Ω.lookup ((h_loan.step .loanShr).append vh_l) = some (.loanShr ℓ_a w_l) :=
    (State.lookup_append hstep vh_l).trans hlook_l
  have hne_1a : ℓ₁ ≠ ℓ_a := State.ne_of_lookup_loanShr_of_freshLoan hlook_full hfreshLoan
  have hne_ra : ℓ_r ≠ ℓ_a := State.ne_of_lookup_loanShr_of_freshLoan hlook_full hfresh_r
  have hne_splits_a : ∀ p ∈ pre ++ suf, p.2 ≠ ℓ_a :=
    fun p hp => State.ne_of_lookup_loanShr_of_freshLoan hlook_full (hfreshSplits p (hsplit_eq ▸ hp))
  exact ⟨hlook_full,
    reborrowSL_valStateRel_insert_split hS_l
      hlook hpart' hfreshLoan hfresh_r hne_r1
      (fun p hp => hne_r_snd p (hsplit_eq ▸ hp))
      hfreshAbs hupd hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq
      (fun p hp => hfreshSplits p (hsplit_eq ▸ hp))
      (fun p hp => hneSplits p (hsplit_eq ▸ hp))
      (hsplit_eq ▸ hnodupSplits)
      (hsplit_eq ▸ hrewSplits)
      hne_1a hne_ra hne_splits_a⟩

/-- Direct-Wrap branch for `reborrowSharedLoan` when `SharedLoanStep.fresh` updates `v_fresh`
    to `v'_f` at `vh_f` (so `h_r = (h_loan.step .loanShr).append vh_f`) and `v` is directly wrapped at `vh_l`. -/
theorem reborrowSharedLoan_post_rel_fresh_wrap
    {S_l : EnvState} {Ω₁ Ω₂ Ω_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ_r : Loan} {τ_bor : Ty}
    {v v_keep v_fresh v'_f v'_l u_f w_l : Val} {vh_f vh_l : ValHole}
    {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    {hv? : Option HLLC.Val} (hS_l : S_l.WF)
    (hlook : S_l.Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
    (hfreshLoan : S_l.Ω.FreshLoan ℓ₁) (hfreshAbs : S_l.Ω.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ splits, S_l.Ω.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁) (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hfresh_push : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).FreshLoan ℓ_r)
    (hlook_f : v_fresh.lookup vh_f = some u_f)
    (hupd_f : v_fresh.update vh_f (.loanShr ℓ_r u_f) = some v'_f)
    (hlook_l : v.lookup vh_l = some w_l) (hnotLoan_l : ∀ ℓ w, w_l ≠ .loanShr ℓ w)
    (hnotStep_l : ∀ (h' : Hole), (h_loan.step .loanShr).append vh_l ≠ h'.step .loanShr)
    (hupd_l : v.update vh_l (.loanShr ℓ_r w_l) = some v'_l)
    (hpart' : SharedReborrowVal S_l.Ω v'_l v_keep v'_f splits) :
    ∃ Ω'_l u_r Ω'_r,
      S_l.Ω.lookup ((h_loan.step .loanShr).append vh_l) = some w_l ∧
      S_l.Ω.update ((h_loan.step .loanShr).append vh_l) (.loanShr ℓ_r w_l) = some Ω'_l ∧
      Ω_r.lookup ((h_loan.step .loanShr).append vh_f) = some u_r ∧
      Ω_r.update ((h_loan.step .loanShr).append vh_f) (.loanShr ℓ_r u_r) = some Ω'_r ∧
      ValStateRelEnv (.borrowShr ℓ_r τ_bor) (S_l.stepTo Ω'_l S_l.ρ) (.borrowShr ℓ_r τ_bor)
        (S_l.stepTo
          (Ω'_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] })
          ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set
            (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) :=
  reborrowSL_post_rel_fresh_wrap hS_l
    hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut
    hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
    hfresh_push hlook_f hupd_f hlook_l hnotLoan_l hnotStep_l hupd_l hpart'

/-- Split-Kept branch for `reborrowSharedLoan` when `SharedLoanStep.fresh` updates `v_fresh`
    to `v'_f` at `vh_f` and `v.lookup vh_l = some (.loanShr ℓ_a w_l)` is reused on the left via a new split `(ℓ_a, ℓ_r)`. -/
theorem reborrowSharedLoan_post_rel_fresh_split
    {S_l : EnvState} {Ω₁ Ω₂ Ω_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ_a ℓ_r : Loan} {τ_bor : Ty}
    {v v_keep v_fresh v'_f u_f w_l : Val} {vh_f vh_l : ValHole}
    {splits pre suf : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    {hv? : Option HLLC.Val} (hS_l : S_l.WF)
    (hlook : S_l.Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
    (hfreshLoan : S_l.Ω.FreshLoan ℓ₁) (hfreshAbs : S_l.Ω.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ splits, S_l.Ω.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁) (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hfresh_push : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).FreshLoan ℓ_r)
    (hlook_f : v_fresh.lookup vh_f = some u_f)
    (hupd_f : v_fresh.update vh_f (.loanShr ℓ_r u_f) = some v'_f)
    (hlook_l : v.lookup vh_l = some (.loanShr ℓ_a w_l))
    (hsplit_eq : splits = pre ++ suf)
    (hpart' : SharedReborrowVal S_l.Ω v v_keep v'_f (pre ++ (ℓ_a, ℓ_r) :: suf)) :
    ∃ u_r Ω'_r,
      S_l.Ω.lookup ((h_loan.step .loanShr).append vh_l) = some (.loanShr ℓ_a w_l) ∧
      Ω_r.lookup ((h_loan.step .loanShr).append vh_f) = some u_r ∧
      Ω_r.update ((h_loan.step .loanShr).append vh_f) (.loanShr ℓ_r u_r) = some Ω'_r ∧
      ValStateRelEnv (.borrowShr ℓ_a τ_bor) S_l (.borrowShr ℓ_r τ_bor)
        (S_l.stepTo
          (Ω'_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] })
          ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set
            (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) :=
  reborrowSL_post_rel_fresh_split hS_l
    hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut
    hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
    hfresh_push hlook_f hupd_f hlook_l hsplit_eq hpart'

/-- Direct-Wrap branch for `reborrowSharedLoan` when `SharedLoanStep.fresh` updates `v_keep`
    to `v'_k` at `vh_k` in `A_new` and `v` is directly wrapped at `vh_l` into `v'_l`. -/
theorem reborrowSharedLoan_post_rel_keep_wrap
    {S_l : EnvState} {Ω₁ Ω₂ Ω_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ_r : Loan} {τ_bor : Ty}
    {v v_keep v_fresh v'_k v'_l w_l : Val} {vh_l : ValHole}
    {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    {hv? : Option HLLC.Val} (hS_l : S_l.WF)
    (hlook : S_l.Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
    (hfreshLoan : S_l.Ω.FreshLoan ℓ₁) (hfreshAbs : S_l.Ω.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ splits, S_l.Ω.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁) (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hfresh_push : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).FreshLoan ℓ_r)
    (hlook_l : v.lookup vh_l = some w_l) (hnotLoan_l : ∀ ℓ w, w_l ≠ .loanShr ℓ w)
    (hnotStep_l : ∀ (h' : Hole), (h_loan.step .loanShr).append vh_l ≠ h'.step .loanShr)
    (hupd_l : v.update vh_l (.loanShr ℓ_r w_l) = some v'_l)
    (hpart' : SharedReborrowVal S_l.Ω v'_l v'_k v_fresh splits) :
    ∃ Ω'_l,
      S_l.Ω.lookup ((h_loan.step .loanShr).append vh_l) = some w_l ∧
      S_l.Ω.update ((h_loan.step .loanShr).append vh_l) (.loanShr ℓ_r w_l) = some Ω'_l ∧
      ValStateRelEnv (.borrowShr ℓ_r τ_bor) (S_l.stepTo Ω'_l S_l.ρ) (.borrowShr ℓ_r τ_bor)
        (S_l.stepTo
          (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v'_k] })
          ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set
            (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) :=
  reborrowSL_post_rel_keep_wrap hS_l
    hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut
    hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
    hfresh_push hlook_l hnotLoan_l hnotStep_l hupd_l hpart'

/-- Sym-Wrap branch for `reborrowSharedLoan` when `SharedLoanStep.fresh` updates `v_keep`
    inside a `.sym σ τ`-coarsened subvalue of `v_fresh`. -/
theorem reborrowSharedLoan_post_rel_keep_sym_wrap
    {S_l : EnvState} {Ω₁ Ω₂ Ω_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ_r : Loan} {τ_bor : Ty}
    {v v_keep v_fresh v'_k v'_l v_f_mid w_l w_sym : Val} {vh_l vh_f_sym : ValHole}
    {σ : SymId} {τ : Ty} {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    {hv? : Option HLLC.Val} (hS_l : S_l.WF)
    (hlook : S_l.Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
    (hfreshLoan : S_l.Ω.FreshLoan ℓ₁) (hfreshAbs : S_l.Ω.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ splits, S_l.Ω.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁) (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hfresh_push : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).FreshLoan ℓ_r)
    (hlook_l : v.lookup vh_l = some w_l) (hnotLoan_l : ∀ ℓ w, w_l ≠ .loanShr ℓ w)
    (hnotStep_l : ∀ (h' : Hole), (h_loan.step .loanShr).append vh_l ≠ h'.step .loanShr)
    (hupd_l : v.update vh_l (.loanShr ℓ_r w_l) = some v'_l)
    (hpart_mid : SharedReborrowVal S_l.Ω v'_l v'_k v_f_mid splits)
    (hlook_sym : v_f_mid.lookup vh_f_sym = some w_sym)
    (hupd_sym : v_f_mid.update vh_f_sym (.sym σ τ) = some v_fresh)
    (hplain : w_sym.isPlainVal = Bool.true) (hfreshSym : S_l.Ω.FreshSym σ)
    (hsize : w_sym.sizeof = τ.sizeof) (hty : w_sym.ty = τ)
    (hnot_sym_mid : v_f_mid.containsSym σ = Bool.false) :
    ∃ Ω'_l,
      S_l.Ω.lookup ((h_loan.step .loanShr).append vh_l) = some w_l ∧
      S_l.Ω.update ((h_loan.step .loanShr).append vh_l) (.loanShr ℓ_r w_l) = some Ω'_l ∧
      ValStateRelEnv (.borrowShr ℓ_r τ_bor) (S_l.stepTo Ω'_l S_l.ρ) (.borrowShr ℓ_r τ_bor)
        (S_l.stepTo
          (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v'_k] })
          ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set
            (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) :=
  reborrowSL_post_rel_keep_sym_wrap hS_l
    hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut
    hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
    hfresh_push hlook_l hnotLoan_l hnotStep_l hupd_l hpart_mid hlook_sym hupd_sym
    hplain hfreshSym hsize hty hnot_sym_mid

/-- Split-Fresh branch for `reborrowSharedLoan` when `SharedLoanStep.fresh` updates `v_keep`
    to `v'_k` at `vh_k` in `A_new` and `v.lookup vh_l = some (.loanShr ℓ_a w_l)` is reused on the left via a new split `(ℓ_a, ℓ_r)`. -/
theorem reborrowSharedLoan_post_rel_keep_split
    {S_l : EnvState} {Ω₁ Ω₂ Ω_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ_a ℓ_r : Loan} {τ_bor : Ty}
    {v v_keep v_fresh v'_k w_l : Val} {vh_l : ValHole}
    {splits pre suf : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    {hv? : Option HLLC.Val} (hS_l : S_l.WF)
    (hlook : S_l.Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
    (hfreshLoan : S_l.Ω.FreshLoan ℓ₁) (hfreshAbs : S_l.Ω.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ splits, S_l.Ω.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁) (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hfresh_push : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).FreshLoan ℓ_r)
    (hlook_l : v.lookup vh_l = some (.loanShr ℓ_a w_l))
    (hsplit_eq : splits = pre ++ suf)
    (hpart' : SharedReborrowVal S_l.Ω v v'_k v_fresh (pre ++ (ℓ_a, ℓ_r) :: suf)) :
    S_l.Ω.lookup ((h_loan.step .loanShr).append vh_l) = some (.loanShr ℓ_a w_l) ∧
    ValStateRelEnv (.borrowShr ℓ_a τ_bor) S_l (.borrowShr ℓ_r τ_bor)
      (S_l.stepTo
        (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v'_k] })
        ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set
          (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) :=
  reborrowSL_post_rel_keep_split hS_l
    hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut
    hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
    hfresh_push hlook_l hsplit_eq hpart'

end LeanDev.LLBCSharp
