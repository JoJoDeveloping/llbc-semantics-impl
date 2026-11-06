import LeanDev.LLBCSharp.LLBCPlus.ResolveAndAssign

namespace LeanDev.LLBCSharp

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
      (hsz : v_l.sizeof = τ.sizeof)
      (hty : v_l.ty = τ) :
      Val.ImmValRel R v_l (.sym σ τ)
  | ignored (τ : Ty) (v_l : Val) (hsz : v_l.sizeof = τ.sizeof) :
      Val.ImmValRel R v_l (.ignored τ)
  | borrowRes (ℓ_l ℓ_r : Loan) {τ_l τ_r : Ty}
      (hty : EqUpToRegions τ_l τ_r := by exact .refl _) :
      Val.ImmValRel R (.borrowRes ℓ_l τ_l) (.borrowRes ℓ_r τ_r)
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
  | borrowShr {ℓ_l ℓ_r : Loan} {τ_l τ_r : Ty}
      (hloan : R ℓ_l ℓ_r)
      (hty : EqUpToRegions τ_l τ_r := by exact .refl _) :
      Val.ImmValRel R (.borrowShr ℓ_l τ_l) (.borrowShr ℓ_r τ_r)

theorem Val.ImmValRel.sizeof_eq {R : Loan → Loan → Prop} {v_l v_r : Val}
    (h : Val.ImmValRel R v_l v_r) : v_l.sizeof = v_r.sizeof := by
  induction h with
  | lit _ | borrowRes _ _ _ | borrowMut _ _ | borrowShr _ _ => rfl
  | bot _ _ hsz | loanMut _ _ _ hsz | sym _ _ _ _ hsz _ | ignored _ _ hsz => exact hsz
  | pair _ _ ih₀ ih₁ => simp [Val.sizeof, ih₀, ih₁]
  | left _ _ ih | right _ _ ih => simp [Val.sizeof, ih]
  | loanShr_l _ ih | loanShr_r _ ih => exact ih

theorem Val.ImmValRel.eqUpToRegions_of_canTakeImmBor {R : Loan → Loan → Prop} {v_l v_r : Val}
    (h : Val.ImmValRel R v_l v_r) (himm : v_r.canTakeImmBor = Bool.true) :
    EqUpToRegions v_l.ty v_r.ty := by
  induction h with
  | lit _ => exact .refl _
  | bot _ _ _ | loanMut _ _ _ _ | ignored _ _ _ | borrowRes _ _ _ =>
    simp [Val.canTakeImmBor] at himm
  | sym _ _ _ _ _ hty =>
    rw [← hty]
    exact .refl _
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.canTakeImmBor, Bool.and_eq_true] at himm
    exact .pair (ih₀ himm.1) (ih₁ himm.2)
  | left _ _ ih =>
    simp only [Val.canTakeImmBor] at himm
    exact .sum (ih himm) (.refl _)
  | right _ _ ih =>
    simp only [Val.canTakeImmBor] at himm
    exact .sum (.refl _) (ih himm)
  | borrowMut _ ih =>
    simp only [Val.canTakeImmBor] at himm
    exact .refMut 0 0 (ih himm)
  | loanShr_l _ ih =>
    exact ih himm
  | loanShr_r _ ih =>
    simp only [Val.canTakeImmBor] at himm
    exact ih himm
  | borrowShr _ hty =>
    rw [eqUpToRegions_iff_eraseRegions_eq] at hty ⊢
    simp [Val.ty, Ty.eraseRegions, hty]

theorem Val.ImmValRel.matchBranch {R : Loan → Loan → Prop} {v_l v_r : Val} {s₀ s₁ s : Stmt}
    (h : Val.ImmValRel R v_l v_r)
    (hbranch : MatchBranch v_r s₀ s₁ s) :
    MatchBranch v_l s₀ s₁ s := by
  induction h with
  | lit _ | bot _ _ _ | loanMut _ _ _ _ | sym _ _ _ _ _ _ | ignored _ _ _
  | borrowRes _ _ _ | pair _ _ _ _ | borrowMut _ _ | borrowShr _ _ =>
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

theorem ResolvePlaceIn.strip_pair_of_immValRel {R : Loan → Loan → Prop} {Ω_l : State}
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

theorem ResolvePlaceIn.strip_left_of_immValRel {R : Loan → Loan → Prop} {Ω_l : State}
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

theorem ResolvePlaceIn.strip_right_of_immValRel {R : Loan → Loan → Prop} {Ω_l : State}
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

theorem ResolvePlaceIn.strip_borrowMut_of_immValRel {R : Loan → Loan → Prop} {Ω_l : State}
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

theorem ResolvePlaceIn.strip_borrowShr_of_immValRel {R : Loan → Loan → Prop} {Ω_l : State}
    {p : Place} {h_l : Hole} {w_l w_r : Val} {ℓ_r : Loan} {τ_r : Ty}
    (hp_l : ResolvePlaceIn Ω_l .imm p h_l)
    (hlook_l : Ω_l.lookup h_l = some w_l)
    (hrel : Val.ImmValRel R w_l w_r)
    (heq_r : w_r = .borrowShr ℓ_r τ_r) :
    ∃ h_l' ℓ_l τ_l,
      ResolvePlaceIn Ω_l .imm p h_l' ∧
      Ω_l.lookup h_l' = some (.borrowShr ℓ_l τ_l) ∧
      R ℓ_l ℓ_r ∧
      EqUpToRegions τ_l τ_r := by
  induction hrel generalizing h_l with
  | borrowShr hloan hty =>
    cases heq_r
    exact ⟨h_l, _, _, hp_l, hlook_l, hloan, hty⟩
  | loanShr_l _ ih =>
    exact ih (ResolvePlaceIn.sharedLoan hp_l hlook_l) (by simp [State.lookup, hlook_l]) heq_r
  | _ => cases heq_r

theorem ResolvePlaceIn.strip_loanShr_of_immValRel {R : Loan → Loan → Prop} {Ω_l : State}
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
    intro p₀ h₀_r h_loan_r ℓ_r τ_r w_r _ hlook₀_r hloan_r ih _ v_r hlook_r
    rw [hloan_r] at hlook_r
    injection hlook_r with hEq
    subst hEq
    obtain ⟨h₀_l, u_l, hp₀_l, hlook₀_l, hrel₀⟩ := ih rfl (.borrowShr ℓ_r τ_r) hlook₀_r
    obtain ⟨h₀_l', ℓ_l, _, hp₀_l', hlook₀_l', hR, _⟩ :=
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

theorem ValStateRel.pair_left {v₀_l v₀_r : Val} {Ω_l Ω_r : State} (c₁ : Val)
    (hc₁ : c₁.isAnonClearable = Bool.true)
    (hval : ValStateRel v₀_l Ω_l v₀_r Ω_r) :
    ValStateRel (.pair v₀_l c₁) Ω_l (.pair v₀_r c₁) Ω_r := by
  intro x hx_l hx_r
  obtain ⟨y, hne_yx, hy_l, hy_r⟩ := State.exists_fresh_var_ne Ω_l Ω_r x
  have hrel_y : StateRel (Ω_l.set (.var y) v₀_l) (Ω_r.set (.var y) v₀_r) :=
    hval y hy_l hy_r
  let c := v₀_r.toClearable
  have hc_clear : (Val.pair c c₁).isAnonClearable = Bool.true := by
    simp [Val.isAnonClearable, c, hc₁]
  have hx_y_l : (Ω_l.set (.var y) v₀_l) (.var x) = none := by
    rw [State.set_ne _ _ (fun h => hne_yx (Ident.var.inj h).symm), hx_l]
  have hrel_xy : StateRel
      ((Ω_l.set (.var y) v₀_l).set (.var x) (.pair c c₁))
      ((Ω_r.set (.var y) v₀_r).set (.var x) (.pair c c₁)) :=
    hrel_y.set_var_of_isAnonClearable hx_y_l hc_clear
  let h_p : Hole := .step (.id (.var x)) .fst
  have hy_in_r : ((Ω_r.set (.var y) v₀_r).set (.var x) (.pair c c₁)) (.var y) = some v₀_r := by
    rw [State.set_ne _ _ (fun h => hne_yx (Ident.var.inj h)), State.set_self]
  have hp_in_r : ((Ω_r.set (.var y) v₀_r).set (.var x) (.pair c c₁)).lookup h_p = some c := by
    simp [h_p, State.lookup]
  have hy_in_l : ((Ω_l.set (.var y) v₀_l).set (.var x) (.pair c c₁)) (.var y) = some v₀_l := by
    rw [State.set_ne _ _ (fun h => hne_yx (Ident.var.inj h)), State.set_self]
  have hp_in_l : ((Ω_l.set (.var y) v₀_l).set (.var x) (.pair c c₁)).lookup h_p = some c := by
    simp [h_p, State.lookup]
  have hupd_l : ((Ω_l.set (.var y) v₀_l).set (.var x) (.pair c c₁)).update h_p v₀_l =
      some ((Ω_l.set (.var y) v₀_l).set (.var x) (.pair v₀_l c₁)) := by
    simp [h_p, State.update, State.lookup, State.set_set_self]
  have hupd_r : ((Ω_r.set (.var y) v₀_r).set (.var x) (.pair c c₁)).update h_p v₀_r =
      some ((Ω_r.set (.var y) v₀_r).set (.var x) (.pair v₀_r c₁)) := by
    simp [h_p, State.update, State.lookup, State.set_set_self]
  have hswap := hrel_xy.swapVarHole hne_yx (x := y) (y := x) (h_p := h_p)
    rfl rfl (Or.inl rfl) hy_in_r hp_in_r (by simp [c])
  rw [State.swapVarHole_eq_of_update (id_p := .var x) rfl hy_in_l hp_in_l hupd_l,
      State.swapVarHole_eq_of_update (id_p := .var x) rfl hy_in_r hp_in_r hupd_r,
      State.set_set_comm _ _ _ (fun h => hne_yx (Ident.var.inj h)), State.set_set_self,
      State.set_set_comm _ _ _ (fun h => hne_yx (Ident.var.inj h)), State.set_set_self] at hswap
  have hy_x_l : (Ω_l.set (.var x) (.pair v₀_l c₁)) (.var y) = none := by
    rw [State.set_ne _ _ (fun h => hne_yx (Ident.var.inj h)), hy_l]
  have hy_x_r : (Ω_r.set (.var x) (.pair v₀_r c₁)) (.var y) = none := by
    rw [State.set_ne _ _ (fun h => hne_yx (Ident.var.inj h)), hy_r]
  exact StateRel.of_set_var_isAnonClearable hy_x_l hy_x_r (Val.isAnonClearable_toClearable v₀_r) hswap

theorem ValStateRel.pair_right (c₀ : Val) (hc₀ : c₀.isAnonClearable = Bool.true)
    {v₁_l v₁_r : Val} {Ω_l Ω_r : State}
    (hval : ValStateRel v₁_l Ω_l v₁_r Ω_r) :
    ValStateRel (.pair c₀ v₁_l) Ω_l (.pair c₀ v₁_r) Ω_r := by
  intro x hx_l hx_r
  obtain ⟨y, hne_yx, hy_l, hy_r⟩ := State.exists_fresh_var_ne Ω_l Ω_r x
  have hrel_y : StateRel (Ω_l.set (.var y) v₁_l) (Ω_r.set (.var y) v₁_r) :=
    hval y hy_l hy_r
  let c := v₁_r.toClearable
  have hc_clear : (Val.pair c₀ c).isAnonClearable = Bool.true := by
    simp [Val.isAnonClearable, c, hc₀]
  have hx_y_l : (Ω_l.set (.var y) v₁_l) (.var x) = none := by
    rw [State.set_ne _ _ (fun h => hne_yx (Ident.var.inj h).symm), hx_l]
  have hrel_xy : StateRel
      ((Ω_l.set (.var y) v₁_l).set (.var x) (.pair c₀ c))
      ((Ω_r.set (.var y) v₁_r).set (.var x) (.pair c₀ c)) :=
    hrel_y.set_var_of_isAnonClearable hx_y_l hc_clear
  let h_p : Hole := .step (.id (.var x)) .snd
  have hy_in_r : ((Ω_r.set (.var y) v₁_r).set (.var x) (.pair c₀ c)) (.var y) = some v₁_r := by
    rw [State.set_ne _ _ (fun h => hne_yx (Ident.var.inj h)), State.set_self]
  have hp_in_r : ((Ω_r.set (.var y) v₁_r).set (.var x) (.pair c₀ c)).lookup h_p = some c := by
    simp [h_p, State.lookup]
  have hy_in_l : ((Ω_l.set (.var y) v₁_l).set (.var x) (.pair c₀ c)) (.var y) = some v₁_l := by
    rw [State.set_ne _ _ (fun h => hne_yx (Ident.var.inj h)), State.set_self]
  have hp_in_l : ((Ω_l.set (.var y) v₁_l).set (.var x) (.pair c₀ c)).lookup h_p = some c := by
    simp [h_p, State.lookup]
  have hupd_l : ((Ω_l.set (.var y) v₁_l).set (.var x) (.pair c₀ c)).update h_p v₁_l =
      some ((Ω_l.set (.var y) v₁_l).set (.var x) (.pair c₀ v₁_l)) := by
    simp [h_p, State.update, State.lookup, State.set_set_self]
  have hupd_r : ((Ω_r.set (.var y) v₁_r).set (.var x) (.pair c₀ c)).update h_p v₁_r =
      some ((Ω_r.set (.var y) v₁_r).set (.var x) (.pair c₀ v₁_r)) := by
    simp [h_p, State.update, State.lookup, State.set_set_self]
  have hswap := hrel_xy.swapVarHole hne_yx (x := y) (y := x) (h_p := h_p)
    rfl rfl (Or.inl rfl) hy_in_r hp_in_r (by simp [c])
  rw [State.swapVarHole_eq_of_update (id_p := .var x) rfl hy_in_l hp_in_l hupd_l,
      State.swapVarHole_eq_of_update (id_p := .var x) rfl hy_in_r hp_in_r hupd_r,
      State.set_set_comm _ _ _ (fun h => hne_yx (Ident.var.inj h)), State.set_set_self,
      State.set_set_comm _ _ _ (fun h => hne_yx (Ident.var.inj h)), State.set_set_self] at hswap
  have hy_x_l : (Ω_l.set (.var x) (.pair c₀ v₁_l)) (.var y) = none := by
    rw [State.set_ne _ _ (fun h => hne_yx (Ident.var.inj h)), hy_l]
  have hy_x_r : (Ω_r.set (.var x) (.pair c₀ v₁_r)) (.var y) = none := by
    rw [State.set_ne _ _ (fun h => hne_yx (Ident.var.inj h)), hy_r]
  exact StateRel.of_set_var_isAnonClearable hy_x_l hy_x_r (Val.isAnonClearable_toClearable v₁_r) hswap

theorem state_simp_test (Ω : State) (x y₀ y₁ : Var) (v₀ v₁ c₀ c₁ p : Val) :
    ((((((Ω.set (.var y₀) v₀).set (.var y₁) v₁).set (.var x) p).set (.var y₀) c₀)).set (.var y₁) c₁) =
    (((Ω.set (.var x) p).set (.var y₀) c₀).set (.var y₁) c₁) := by
  apply State.ext
  · intro id
    simp only [State.set_apply]
    by_cases h₁ : id == .var y₁
    · simp [h₁]
    · by_cases h₀ : id == .var y₀
      · simp [h₁, h₀]
      · by_cases hx : id == .var x
        · simp [h₁, h₀, hx]
        · simp [h₁, h₀, hx]
  · rfl

theorem StateRel.double_swap {v₀_l v₁_l v₀_r v₁_r : Val} {Ω_l Ω_r : State}
    {x y₀ y₁ : Var} (hne_y₀x : y₀ ≠ x) (hne_y₁x : y₁ ≠ x) (hne_y₁y₀ : y₁ ≠ y₀)
    (hx_l : Ω_l (.var x) = none) (_hx_r : Ω_r (.var x) = none)
    (hy₀_l : Ω_l (.var y₀) = none) (_hy₀_r : Ω_r (.var y₀) = none)
    (hy₁_l : Ω_l (.var y₁) = none) (_hy₁_r : Ω_r (.var y₁) = none)
    (hrel : StateRel
      ((Ω_l.set (.var y₀) v₀_l).set (.var y₁) v₁_l)
      ((Ω_r.set (.var y₀) v₀_r).set (.var y₁) v₁_r)) :
    StateRel
      (Ω_l.set (.var x) (.pair v₀_l v₁_l))
      (Ω_r.set (.var x) (.pair v₀_r v₁_r)) := by
  let c₀ := v₀_r.toClearable
  let c₁ := v₁_r.toClearable
  have hc_clear : (Val.pair c₀ c₁).isAnonClearable = Bool.true := by
    simp [Val.isAnonClearable, c₀, c₁]
  have hx_set_l : ((Ω_l.set (.var y₀) v₀_l).set (.var y₁) v₁_l) (.var x) = none := by
    rw [State.set_ne _ _ (fun h => hne_y₁x (Ident.var.inj h).symm),
        State.set_ne _ _ (fun h => hne_y₀x (Ident.var.inj h).symm), hx_l]
  have hrel_x := hrel.set_var_of_isAnonClearable hx_set_l hc_clear
  let h_p₀ : Hole := .step (.id (.var x)) .fst
  have hy₀_in_r : (((Ω_r.set (.var y₀) v₀_r).set (.var y₁) v₁_r).set (.var x) (.pair c₀ c₁)) (.var y₀) = some v₀_r := by
    rw [State.set_ne _ _ (fun h => hne_y₀x (Ident.var.inj h)),
        State.set_ne _ _ (fun h => hne_y₁y₀ (Ident.var.inj h).symm), State.set_self]
  have hp₀_in_r : (((Ω_r.set (.var y₀) v₀_r).set (.var y₁) v₁_r).set (.var x) (.pair c₀ c₁)).lookup h_p₀ = some c₀ := by
    simp [h_p₀, State.lookup]
  have hy₀_in_l : (((Ω_l.set (.var y₀) v₀_l).set (.var y₁) v₁_l).set (.var x) (.pair c₀ c₁)) (.var y₀) = some v₀_l := by
    rw [State.set_ne _ _ (fun h => hne_y₀x (Ident.var.inj h)),
        State.set_ne _ _ (fun h => hne_y₁y₀ (Ident.var.inj h).symm), State.set_self]
  have hp₀_in_l : (((Ω_l.set (.var y₀) v₀_l).set (.var y₁) v₁_l).set (.var x) (.pair c₀ c₁)).lookup h_p₀ = some c₀ := by
    simp [h_p₀, State.lookup]
  have hupd₀_l : (((Ω_l.set (.var y₀) v₀_l).set (.var y₁) v₁_l).set (.var x) (.pair c₀ c₁)).update h_p₀ v₀_l =
      some (((Ω_l.set (.var y₀) v₀_l).set (.var y₁) v₁_l).set (.var x) (.pair v₀_l c₁)) := by
    simp [h_p₀, State.update, State.lookup, State.set_set_self]
  have hupd₀_r : (((Ω_r.set (.var y₀) v₀_r).set (.var y₁) v₁_r).set (.var x) (.pair c₀ c₁)).update h_p₀ v₀_r =
      some (((Ω_r.set (.var y₀) v₀_r).set (.var y₁) v₁_r).set (.var x) (.pair v₀_r c₁)) := by
    simp [h_p₀, State.update, State.lookup, State.set_set_self]
  have hswap₀ := hrel_x.swapVarHole hne_y₀x (x := y₀) (y := x) (h_p := h_p₀)
    rfl rfl (Or.inl rfl) hy₀_in_r hp₀_in_r (by simp [c₀])
  rw [State.swapVarHole_eq_of_update (id_p := .var x) rfl hy₀_in_l hp₀_in_l hupd₀_l,
      State.swapVarHole_eq_of_update (id_p := .var x) rfl hy₀_in_r hp₀_in_r hupd₀_r] at hswap₀
  let h_p₁ : Hole := .step (.id (.var x)) .snd
  have hne_root : h_p₁.root ≠ .id (.var y₀) := fun h => hne_y₀x (Ident.var.inj (HoleRoot.id.inj h)).symm
  have hy₁_in_r : ((((Ω_r.set (.var y₀) v₀_r).set (.var y₁) v₁_r).set (.var x) (.pair v₀_r c₁)).set (.var y₀) c₀) (.var y₁) = some v₁_r := by
    rw [State.set_ne _ _ (fun h => hne_y₁y₀ (Ident.var.inj h)),
        State.set_ne _ _ (fun h => hne_y₁x (Ident.var.inj h)), State.set_self]
  have hp₁_in_r : ((((Ω_r.set (.var y₀) v₀_r).set (.var y₁) v₁_r).set (.var x) (.pair v₀_r c₁)).set (.var y₀) c₀).lookup h_p₁ = some c₁ := by
    simp [h_p₁, State.lookup, hne_y₀x.symm]
  have hy₁_in_l : ((((Ω_l.set (.var y₀) v₀_l).set (.var y₁) v₁_l).set (.var x) (.pair v₀_l c₁)).set (.var y₀) c₀) (.var y₁) = some v₁_l := by
    rw [State.set_ne _ _ (fun h => hne_y₁y₀ (Ident.var.inj h)),
        State.set_ne _ _ (fun h => hne_y₁x (Ident.var.inj h)), State.set_self]
  have hp₁_in_l : ((((Ω_l.set (.var y₀) v₀_l).set (.var y₁) v₁_l).set (.var x) (.pair v₀_l c₁)).set (.var y₀) c₀).lookup h_p₁ = some c₁ := by
    simp [h_p₁, State.lookup, hne_y₀x.symm]
  have hupd₁_l : ((((Ω_l.set (.var y₀) v₀_l).set (.var y₁) v₁_l).set (.var x) (.pair v₀_l c₁)).set (.var y₀) c₀).update h_p₁ v₁_l =
      some (((((Ω_l.set (.var y₀) v₀_l).set (.var y₁) v₁_l).set (.var x) (.pair v₀_l v₁_l)).set (.var y₀) c₀)) := by
    rw [State.update_set_ne_root _ _ _ hne_root]
    simp [h_p₁, State.update, State.lookup, State.set_set_self]
  have hupd₁_r : ((((Ω_r.set (.var y₀) v₀_r).set (.var y₁) v₁_r).set (.var x) (.pair v₀_r c₁)).set (.var y₀) c₀).update h_p₁ v₁_r =
      some (((((Ω_r.set (.var y₀) v₀_r).set (.var y₁) v₁_r).set (.var x) (.pair v₀_r v₁_r)).set (.var y₀) c₀)) := by
    rw [State.update_set_ne_root _ _ _ hne_root]
    simp [h_p₁, State.update, State.lookup, State.set_set_self]
  have hswap₁ := hswap₀.swapVarHole hne_y₁x (x := y₁) (y := x) (h_p := h_p₁)
    rfl rfl (Or.inl rfl) hy₁_in_r hp₁_in_r (by simp [c₁])
  rw [State.swapVarHole_eq_of_update (id_p := .var x) rfl hy₁_in_l hp₁_in_l hupd₁_l,
      State.swapVarHole_eq_of_update (id_p := .var x) rfl hy₁_in_r hp₁_in_r hupd₁_r] at hswap₁
  rw [state_simp_test Ω_l x y₀ y₁ v₀_l v₁_l c₀ c₁ (.pair v₀_l v₁_l),
      state_simp_test Ω_r x y₀ y₁ v₀_r v₁_r c₀ c₁ (.pair v₀_r v₁_r)] at hswap₁
  have hy₁_set_l : ((Ω_l.set (.var x) (.pair v₀_l v₁_l)).set (.var y₀) c₀) (.var y₁) = none := by
    rw [State.set_ne _ _ (fun h => hne_y₁y₀ (Ident.var.inj h)),
        State.set_ne _ _ (fun h => hne_y₁x (Ident.var.inj h)), hy₁_l]
  have hy₁_set_r : ((Ω_r.set (.var x) (.pair v₀_r v₁_r)).set (.var y₀) c₀) (.var y₁) = none := by
    rw [State.set_ne _ _ (fun h => hne_y₁y₀ (Ident.var.inj h)),
        State.set_ne _ _ (fun h => hne_y₁x (Ident.var.inj h)), _hy₁_r]
  have hrel_y₀ := StateRel.of_set_var_isAnonClearable hy₁_set_l hy₁_set_r
    (Val.isAnonClearable_toClearable v₁_r) hswap₁
  have hy₀_set_l : (Ω_l.set (.var x) (.pair v₀_l v₁_l)) (.var y₀) = none := by
    rw [State.set_ne _ _ (fun h => hne_y₀x (Ident.var.inj h)), hy₀_l]
  have hy₀_set_r : (Ω_r.set (.var x) (.pair v₀_r v₁_r)) (.var y₀) = none := by
    rw [State.set_ne _ _ (fun h => hne_y₀x (Ident.var.inj h)), _hy₀_r]
  exact StateRel.of_set_var_isAnonClearable hy₀_set_l hy₀_set_r
    (Val.isAnonClearable_toClearable v₀_r) hrel_y₀

theorem State.FreshSym.set_sym {Ω : State} {σ σ' : SymId} {τ : Ty} {id : Ident}
    (hfresh : Ω.FreshSym σ') (hne : σ ≠ σ') :
    (Ω.set id (.sym σ τ)).FreshSym σ' := by
  intro hcon
  rcases hcon with ⟨id', v, hset, hsym⟩ | ⟨A, hA, hsym⟩
  · by_cases heq : id' = id
    · subst heq
      rw [State.set_self] at hset
      cases hset
      simp only [Val.containsSym, beq_iff_eq] at hsym
      exact hne hsym.symm
    · rw [State.set_ne _ _ heq] at hset
      exact hfresh (Or.inl ⟨id', v, hset, hsym⟩)
  · exact hfresh (Or.inr ⟨A, hA, hsym⟩)

theorem ValStateRel.toSymbolic_of_sym {Ω_l Ω_r : State} {σ_l σ_r σ' : SymId} {τ : Ty}
    (hval : ValStateRel (.sym σ_l τ) Ω_l (.sym σ_r τ) Ω_r)
    (hfresh : Ω_r.FreshSym σ') :
    ValStateRel (.sym σ_l τ) Ω_l (.sym σ' τ) Ω_r := by
  by_cases heq : σ_r = σ'
  · subst heq; exact hval
  · intro x hx_l hx_r
    have hrel_x := hval x hx_l hx_r
    have hlook : (Ω_r.set (.var x) (.sym σ_r τ)).lookup (.id (.var x)) = some (.sym σ_r τ) := by
      simp [State.lookup]
    have hplain : (Val.sym σ_r τ).isPlainVal = Bool.true := rfl
    have hfresh_set : (Ω_r.set (.var x) (.sym σ_r τ)).FreshSym σ' :=
      State.FreshSym.set_sym hfresh heq
    have hupd : (Ω_r.set (.var x) (.sym σ_r τ)).update (.id (.var x)) (.sym σ' τ) =
        some (Ω_r.set (.var x) (.sym σ' τ)) := by
      simp [State.update, State.set_set_self]
    have hstep : StateRel (Ω_r.set (.var x) (.sym σ_r τ)) (Ω_r.set (.var x) (.sym σ' τ)) :=
      StateRel.toSymbolic hlook hplain hfresh_set hupd rfl rfl
    exact StateRel.trans hrel_x hstep

theorem StateRel.erase_anon_sym {Ω : State} {u : Unnamed} {σ : SymId} {τ : Ty}
    (hu : Ω (.unnamed u) = none) :
    StateRel (Ω.set (.unnamed u) (.sym σ τ)) Ω := by
  have hnoLoans : (Val.sym σ τ).hasNoLoansOrBorrows = Bool.true := by
    cases τ <;> rfl
  have hstep := StateRel.toAbs (State.set_self Ω (.unnamed u) (.sym σ τ))
    (ToAbs.empty hnoLoans) (by simp) (by simp)
  simpa [State.erase_set_of_none hu, State.pushAbsList] using hstep

theorem StateRel.of_valStateRel_int_sym {Ω_l Ω_r : State} {n : Int} {σ : SymId}
    (hval : ValStateRel (.int n) Ω_l (.sym σ .int) Ω_r) :
    StateRel Ω_l Ω_r := by
  obtain ⟨x, _, hx_l, hx_r⟩ := State.exists_fresh_var_ne Ω_l Ω_r ""
  have hrel_x := hval x hx_l hx_r
  obtain ⟨u, hu_l, hu_r, hrel_u⟩ := StateRel.exists_unnamed_of_set_var hx_l hx_r hrel_x
  have h₁ : StateRel Ω_l (Ω_l.set (.unnamed u) (.int n)) := StateRel.anonValue hu_l rfl
  have h₂ : StateRel (Ω_r.set (.unnamed u) (.sym σ .int)) Ω_r := StateRel.erase_anon_sym hu_r
  exact StateRel.trans h₁ (StateRel.trans hrel_u h₂)

theorem StateRel.of_valStateRel_bool_sym {Ω_l Ω_r : State} {b : Bool} {σ : SymId}
    (hval : ValStateRel (.lit (.bool b)) Ω_l (.sym σ .bool) Ω_r) :
    StateRel Ω_l Ω_r := by
  obtain ⟨x, _, hx_l, hx_r⟩ := State.exists_fresh_var_ne Ω_l Ω_r ""
  have hrel_x := hval x hx_l hx_r
  obtain ⟨u, hu_l, hu_r, hrel_u⟩ := StateRel.exists_unnamed_of_set_var hx_l hx_r hrel_x
  have h₁ : StateRel Ω_l (Ω_l.set (.unnamed u) (.lit (.bool b))) := StateRel.anonValue hu_l rfl
  have h₂ : StateRel (Ω_r.set (.unnamed u) (.sym σ .bool)) Ω_r := StateRel.erase_anon_sym hu_r
  exact StateRel.trans h₁ (StateRel.trans hrel_u h₂)

theorem test_binop_arith_concrete
    {Ω₀_l Ω₁_l Ω₂_l Ω₂_r : State} {bop : BinOp} {o₀ o₁ : Operand}
    {n₀ n₁ : Int} {σ' : SymId}
    (hbop : bop = .add ∨ bop = .sub ∨ bop = .mul)
    (heval₀_l : EvalOp .llbcPlus Ω₀_l o₀ (.int n₀) Ω₁_l)
    (heval₁_l : EvalOp .llbcPlus Ω₁_l o₁ (.int n₁) Ω₂_l)
    (hrel₂ : StateRel Ω₂_l Ω₂_r)
    (hfresh : Ω₂_r.FreshSym σ') :
    ∃ w_l Ω₂_l',
      EvalRval .llbcPlus Ω₀_l (.binop bop o₀ o₁) w_l Ω₂_l' ∧
      ValStateRel w_l Ω₂_l' (.sym σ' .int) Ω₂_r := by
  rcases hbop with rfl | rfl | rfl
  · refine ⟨.int (n₀ + n₁), Ω₂_l, .binOpAdd heval₀_l heval₁_l, ?_⟩
    exact ValStateRel.toSymbolic hrel₂ rfl hfresh rfl rfl rfl
  · refine ⟨.int (n₀ - n₁), Ω₂_l, .binOpSub heval₀_l heval₁_l, ?_⟩
    exact ValStateRel.toSymbolic hrel₂ rfl hfresh rfl rfl rfl
  · refine ⟨.int (n₀ * n₁), Ω₂_l, .binOpMul heval₀_l heval₁_l, ?_⟩
    exact ValStateRel.toSymbolic hrel₂ rfl hfresh rfl rfl rfl

theorem test_binop_cmp_concrete
    {Ω₀_l Ω₁_l Ω₂_l Ω₂_r : State} {bop : BinOp} {o₀ o₁ : Operand}
    {n₀ n₁ : Int} {σ' : SymId}
    (hbop : bop = .le ∨ bop = .eq)
    (heval₀_l : EvalOp .llbcPlus Ω₀_l o₀ (.int n₀) Ω₁_l)
    (heval₁_l : EvalOp .llbcPlus Ω₁_l o₁ (.int n₁) Ω₂_l)
    (hrel₂ : StateRel Ω₂_l Ω₂_r)
    (hfresh : Ω₂_r.FreshSym σ') :
    ∃ w_l Ω₂_l',
      EvalRval .llbcPlus Ω₀_l (.binop bop o₀ o₁) w_l Ω₂_l' ∧
      ValStateRel w_l Ω₂_l' (.sym σ' .bool) Ω₂_r := by
  rcases hbop with rfl | rfl
  · refine ⟨.lit (.bool (decide (n₀ ≤ n₁))), Ω₂_l, .binOpLe heval₀_l heval₁_l, ?_⟩
    exact ValStateRel.toSymbolic hrel₂ rfl hfresh rfl rfl rfl
  · refine ⟨.lit (.bool (decide (n₀ = n₁))), Ω₂_l, .binOpEq heval₀_l heval₁_l, ?_⟩
    exact ValStateRel.toSymbolic hrel₂ rfl hfresh rfl rfl rfl

theorem ValStateRel.int_inv_of_sym_int_of_isConcrete
    {v_l : Val} {Ω_l Ω_r : State} {σ : SymId}
    (hval : ValStateRel v_l Ω_l (.sym σ .int) Ω_r)
    (hconc : v_l.isConcrete = Bool.true) :
    ∃ n : Int, v_l = .int n ∧ StateRel Ω_l Ω_r := by
  have href := hval.refinesAtHole
  have hplain_r : (Val.sym σ .int).isPlainVal = Bool.true := rfl
  obtain ⟨hplain_l, hty_l⟩ := href.2.2.2.2.2.1 hplain_r
  simp only [Val.ty] at hty_l
  rcases Val.eq_int_or_sym_of_isPlainVal_int hplain_l hty_l with ⟨n, rfl⟩ | ⟨σ_l, rfl⟩
  · exact ⟨n, rfl, StateRel.of_valStateRel_int_sym hval⟩
  · simp [Val.isConcrete] at hconc

theorem ValStateRel.bool_inv_of_sym_bool_of_isConcrete
    {v_l : Val} {Ω_l Ω_r : State} {σ : SymId}
    (hval : ValStateRel v_l Ω_l (.sym σ .bool) Ω_r)
    (hconc : v_l.isConcrete = Bool.true) :
    ∃ b : Bool, v_l = .lit (.bool b) ∧ StateRel Ω_l Ω_r := by
  have href := hval.refinesAtHole
  have hplain_r : (Val.sym σ .bool).isPlainVal = Bool.true := rfl
  obtain ⟨hplain_l, hty_l⟩ := href.2.2.2.2.2.1 hplain_r
  simp only [Val.ty] at hty_l
  rcases Val.eq_bool_or_sym_of_isPlainVal_bool hplain_l hty_l with ⟨b, rfl⟩ | ⟨σ_l, rfl⟩
  · exact ⟨b, rfl, StateRel.of_valStateRel_bool_sym hval⟩
  · simp [Val.isConcrete] at hconc

theorem ValStateRel.int_inv_of_isIntOrSymInt_of_isConcrete
    {v_l v_r : Val} {Ω_l Ω_r : State}
    (hval : ValStateRel v_l Ω_l v_r Ω_r)
    (hv_r : v_r.isIntOrSymInt = Bool.true)
    (hconc : v_l.isConcrete = Bool.true) :
    ∃ n : Int, v_l = .int n ∧ StateRel Ω_l Ω_r := by
  cases v_r with
  | lit l =>
    cases l with
    | int n =>
      obtain ⟨rfl, hrel⟩ := hval.lit_inv
      exact ⟨n, rfl, hrel⟩
    | bool _ | unit => simp [Val.isIntOrSymInt] at hv_r
  | sym σ τ =>
    have hty : τ = .int := by
      cases τ <;> first | rfl | simp [Val.isIntOrSymInt] at hv_r
    subst hty
    exact ValStateRel.int_inv_of_sym_int_of_isConcrete hval hconc
  | left _ _ | right _ _ | pair _ _ | bot _ | loanMut _ _ | borrowMut _ _
  | loanShr _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    simp [Val.isIntOrSymInt] at hv_r

/-! ## Section 6: Preservation of `StateRel` across `matchBranch`, `copy`, and `mutBorrow` -/

/-! ### Part 1: Single-Step `State.ImmStepRel` Infrastructure and `matchBranch_preserves_holds` -/

theorem Val.hasNoLoansOrBorrows_of_isPlainVal_priv {v : Val}
    (h : v.isPlainVal = Bool.true) :
    v.hasNoLoansOrBorrows = Bool.true := by
  induction v with
  | lit _ | sym _ _ => rfl
  | left v _ ih | right v _ ih =>
    exact ih (by simpa [Val.isPlainVal] using h)
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at h
    simp [Val.hasNoLoansOrBorrows, ih₀ h.1, ih₁ h.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    simp [Val.isPlainVal] at h

theorem Val.containsBorrowShrRes_false_of_hasNoLoansOrBorrows_priv {v : Val}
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

theorem State.containsLoan_of_lookup_any {Ω : State} {h : Hole} {u : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some u)
    (hcon : u.containsLoan ℓ = Bool.true) :
    Ω.containsLoan ℓ := by
  induction h generalizing u with
  | id i => exact Or.inl ⟨i, u, hlook, hcon⟩
  | abs absId idx =>
    simp only [State.lookup] at hlook
    cases hA : Ω.findAbs? absId with
    | none => simp [hA] at hlook
    | some A =>
      simp only [hA] at hlook
      exact Or.inr ⟨A, List.mem_of_find?_eq_some hA,
        List.any_eq_true.mpr ⟨u, List.mem_of_getElem? hlook, hcon⟩⟩
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals
      rename_i hmatch; cases hlook
      exact ih hmatch (by simp [Val.containsLoan, hcon])

theorem State.containsBorrowShrRes_of_lookup_any {Ω : State} {h : Hole} {u : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some u)
    (hcon : u.containsBorrowShrRes ℓ = Bool.true) :
    Ω.containsBorrowShrRes ℓ := by
  induction h generalizing u with
  | id i => exact Or.inl ⟨i, u, hlook, hcon⟩
  | abs absId idx =>
    simp only [State.lookup] at hlook
    cases hA : Ω.findAbs? absId with
    | none => simp [hA] at hlook
    | some A =>
      simp only [hA] at hlook
      exact Or.inr ⟨A, List.mem_of_find?_eq_some hA,
        List.any_eq_true.mpr ⟨u, List.mem_of_getElem? hlook, hcon⟩⟩
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals
      rename_i hmatch; cases hlook
      exact ih hmatch (by simp [Val.containsBorrowShrRes, hcon])

theorem State.containsSym_of_lookup_any {Ω : State} {h : Hole} {u : Val} {σ : SymId}
    (hlook : Ω.lookup h = some u)
    (hcon : u.containsSym σ = Bool.true) :
    Ω.containsSym σ := by
  induction h generalizing u with
  | id i => exact Or.inl ⟨i, u, hlook, hcon⟩
  | abs absId idx =>
    simp only [State.lookup] at hlook
    cases hA : Ω.findAbs? absId with
    | none => simp [hA] at hlook
    | some A =>
      simp only [hA] at hlook
      exact Or.inr ⟨A, List.mem_of_find?_eq_some hA,
        List.any_eq_true.mpr ⟨u, List.mem_of_getElem? hlook, hcon⟩⟩
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals
      rename_i hmatch; cases hlook
      exact ih hmatch (by simp [Val.containsSym, hcon])

theorem State.findAbs?_substLoan_priv (Ω : State) (ℓ₁ ℓ₀ : Loan) (absId : AbsId) :
    (Ω.substLoan ℓ₁ ℓ₀).findAbs? absId = (Ω.findAbs? absId).map (RegionAbs.substLoan ℓ₁ ℓ₀) := by
  cases Ω with
  | mk env abs =>
    simp only [State.substLoan, State.findAbs?]
    induction abs with
    | nil => rfl
    | cons B Bs ih =>
      have habs : (B.substLoan ℓ₁ ℓ₀).absId = B.absId := rfl
      simp only [List.map_cons, List.find?_cons, habs]
      cases B.absId == absId <;> simp [ih]

theorem Val.ImmValRel.refl_of_borrowShr {R : Loan → Loan → Prop} {v : Val}
    (hR : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → R ℓ ℓ) :
    Val.ImmValRel R v v := by
  induction v with
  | lit l => exact .lit l
  | bot τ => exact .bot τ (.bot τ) rfl
  | loanMut ℓ τ => exact .loanMut ℓ τ (.loanMut ℓ τ) rfl
  | sym σ τ => exact .sym σ τ (.sym σ τ) rfl rfl rfl
  | ignored τ => exact .ignored τ (.ignored τ) rfl
  | borrowRes ℓ τ => exact .borrowRes ℓ ℓ
  | borrowShr ℓ τ =>
    exact .borrowShr (hR ℓ (by simp [Val.containsBorrowShrRes]))
  | pair v₀ v₁ ih₀ ih₁ =>
    exact .pair
      (ih₀ (fun ℓ h => hR ℓ (by simp [Val.containsBorrowShrRes, h])))
      (ih₁ (fun ℓ h => hR ℓ (by simp [Val.containsBorrowShrRes, h])))
  | left v τ₁ ih =>
    exact .left τ₁ (ih (fun ℓ h => hR ℓ (by simpa [Val.containsBorrowShrRes] using h)))
  | right v τ₀ ih =>
    exact .right τ₀ (ih (fun ℓ h => hR ℓ (by simpa [Val.containsBorrowShrRes] using h)))
  | borrowMut ℓ v ih =>
    exact .borrowMut (ih (fun ℓ' h => hR ℓ' (by simpa [Val.containsBorrowShrRes] using h)))
  | loanShr ℓ v ih =>
    exact .loanShr_l (.loanShr_r (ih (fun ℓ' h => hR ℓ' (by simpa [Val.containsBorrowShrRes] using h))))

theorem Val.ImmValRel.refl_eq (v : Val) : Val.ImmValRel Eq v v :=
  Val.ImmValRel.refl_of_borrowShr (fun _ _ => rfl)

theorem State.FreshLoan.ne_of_containsBorrowShrRes {Ω : State} {ℓ ℓ' : Loan}
    (hfresh : Ω.FreshLoan ℓ) (hcon : Ω.containsBorrowShrRes ℓ') :
    ℓ' ≠ ℓ := by
  intro heq
  subst heq
  rcases hcon with ⟨id, u, hid, hc⟩ | ⟨A, hA, hc⟩
  · exact hfresh (Or.inl ⟨id, u, hid, Val.containsBorrowShrRes_imp_containsLoan hc⟩)
  · simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hc
    obtain ⟨u, hu, hc_u⟩ := hc
    exact hfresh (Or.inr ⟨A, hA, List.any_eq_true.mpr
      ⟨u, hu, Val.containsBorrowShrRes_imp_containsLoan hc_u⟩⟩)

theorem SharedReborrowVal.immValRel_keep {R : Loan → Loan → Prop} {Ω : State}
    {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω v v_k v_f splits)
    (hR : ∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → R ℓ' ℓ') :
    Val.ImmValRel R v v_k := by
  induction hpart with
  | lit l => exact .lit l
  | borrowShr ℓ τ => exact .borrowShr (hR ℓ (by simp [Val.containsBorrowShrRes]))
  | sym _ _ _ _ => exact Val.ImmValRel.refl_of_borrowShr hR
  | left τ _ ih =>
    exact .left τ (ih fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc))
  | right τ _ ih =>
    exact .right τ (ih fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc))
  | pair _ _ _ iha ihb =>
    exact .pair
      (iha fun ℓ' hc => hR ℓ' (by simp [Val.containsBorrowShrRes, hc]))
      (ihb fun ℓ' hc => hR ℓ' (by simp [Val.containsBorrowShrRes, hc]))
  | loanShr_keep _ ih =>
    exact .loanShr_l (.loanShr_r (ih fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc)))
  | loanShr_fresh _ ih =>
    exact .loanShr_l (ih fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc))
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    exact .loanShr_l (.loanShr_r (ih fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc)))

theorem SharedReborrowVal.immValRel_fresh {R : Loan → Loan → Prop} {Ω : State}
    {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω v v_k v_f splits)
    (hR : ∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → R ℓ' ℓ') :
    Val.ImmValRel R v v_f := by
  induction hpart with
  | lit l => exact .lit l
  | borrowShr ℓ τ => exact .borrowShr (hR ℓ (by simp [Val.containsBorrowShrRes]))
  | sym hplain _ hsize hty => exact .sym _ _ _ hplain hsize hty
  | left τ _ ih =>
    exact .left τ (ih fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc))
  | right τ _ ih =>
    exact .right τ (ih fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc))
  | pair _ _ _ iha ihb =>
    exact .pair
      (iha fun ℓ' hc => hR ℓ' (by simp [Val.containsBorrowShrRes, hc]))
      (ihb fun ℓ' hc => hR ℓ' (by simp [Val.containsBorrowShrRes, hc]))
  | loanShr_keep _ ih =>
    exact .loanShr_l (ih fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc))
  | loanShr_fresh _ ih =>
    exact .loanShr_l (.loanShr_r (ih fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc)))
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    exact .loanShr_l (.loanShr_r (ih fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc)))

theorem SharedReborrowVal.exists_lookup_loanShr_keep {R : Loan → Loan → Prop} {Ω : State}
    {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω v v_k v_f splits)
    (hR : ∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → R ℓ' ℓ')
    {vh : ValHole} {ℓ_r : Loan} {w_r : Val}
    (hsub : v_k.lookup vh = some (.loanShr ℓ_r w_r)) :
    ∃ ℓ_l vh_l w_l, (ℓ_l = ℓ_r ∨ (ℓ_l, ℓ_r) ∈ splits) ∧ v.lookup vh_l = some (.loanShr ℓ_l w_l) ∧ Val.ImmValRel R w_l w_r := by
  induction hpart generalizing vh with
  | lit l =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_lit l) hsub
    cases hEq
  | borrowShr ℓ τ =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ) hsub
    cases hEq
  | sym hplain _ _ _ =>
    have hp := Val.isPlainVal_of_lookup' hplain hsub
    simp [Val.isPlainVal] at hp
  | left τ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hsub
    · rw [Val.lookup_prepend] at hsub
      cases δ₀ <;> simp [Val.lookup] at hsub
      obtain ⟨ℓ_l, vh_l, w_l, hrel, hlook_l, hw_rel⟩ :=
        ih (fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc)) hsub
      exact ⟨ℓ_l, Hole.ValHole.prepend .left vh_l, w_l, hrel,
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_l, hw_rel⟩
  | right τ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hsub
    · rw [Val.lookup_prepend] at hsub
      cases δ₀ <;> simp [Val.lookup] at hsub
      obtain ⟨ℓ_l, vh_l, w_l, hrel, hlook_l, hw_rel⟩ :=
        ih (fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc)) hsub
      exact ⟨ℓ_l, Hole.ValHole.prepend .right vh_l, w_l, hrel,
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_l, hw_rel⟩
  | @pair _ _ _ _ _ _ splits_a splits_b _ _ _ iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hsub
    · rw [Val.lookup_prepend] at hsub
      cases δ₀ <;> simp [Val.lookup] at hsub
      · obtain ⟨ℓ_l, vh_l, w_l, hrel, hlook_l, hw_rel⟩ :=
          iha (fun ℓ' hc => hR ℓ' (by simp [Val.containsBorrowShrRes, hc])) hsub
        have hrel' : ℓ_l = ℓ_r ∨ (ℓ_l, ℓ_r) ∈ splits_a ++ splits_b := by
          rcases hrel with rfl | hmem
          · exact Or.inl rfl
          · exact Or.inr (List.mem_append_left _ hmem)
        exact ⟨ℓ_l, Hole.ValHole.prepend .fst vh_l, w_l, hrel',
          by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_l, hw_rel⟩
      · obtain ⟨ℓ_l, vh_l, w_l, hrel, hlook_l, hw_rel⟩ :=
          ihb (fun ℓ' hc => hR ℓ' (by simp [Val.containsBorrowShrRes, hc])) hsub
        have hrel' : ℓ_l = ℓ_r ∨ (ℓ_l, ℓ_r) ∈ splits_a ++ splits_b := by
          rcases hrel with rfl | hmem
          · exact Or.inl rfl
          · exact Or.inr (List.mem_append_right _ hmem)
        exact ⟨ℓ_l, Hole.ValHole.prepend .snd vh_l, w_l, hrel',
          by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_l, hw_rel⟩
  | @loanShr_keep ℓ v₀ v₀_k _ _ hinner ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hsub
      rcases hsub with ⟨rfl, rfl⟩
      exact ⟨ℓ, .here, v₀, Or.inl rfl, rfl, hinner.immValRel_keep
        (fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc))⟩
    · rw [Val.lookup_prepend] at hsub
      cases δ₀ <;> simp [Val.lookup] at hsub
      obtain ⟨ℓ_l, vh_l, w_l, hrel, hlook_l, hw_rel⟩ :=
        ih (fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc)) hsub
      exact ⟨ℓ_l, Hole.ValHole.prepend .loanShr vh_l, w_l, hrel,
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_l, hw_rel⟩
  | loanShr_fresh _ ih =>
    obtain ⟨ℓ_l, vh_l, w_l, hrel, hlook_l, hw_rel⟩ :=
      ih (fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc)) hsub
    exact ⟨ℓ_l, Hole.ValHole.prepend .loanShr vh_l, w_l, hrel,
      by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_l, hw_rel⟩
  | @loanShr_split_keep ℓ_a ℓ_b v₀ v₀_k v₀_f splits_rest hinner ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hsub
      rcases hsub with ⟨rfl, rfl⟩
      exact ⟨ℓ_a, .here, v₀, Or.inl rfl, rfl, hinner.immValRel_keep
        (fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc))⟩
    · rw [Val.lookup_prepend] at hsub
      cases δ₀ <;> simp [Val.lookup] at hsub
      obtain ⟨ℓ_l, vh_l, w_l, hrel, hlook_l, hw_rel⟩ :=
        ih (fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc)) hsub
      have hrel' : ℓ_l = ℓ_r ∨ (ℓ_l, ℓ_r) ∈ (ℓ_a, ℓ_b) :: splits_rest := by
        rcases hrel with rfl | hmem
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ hmem)
      exact ⟨ℓ_l, Hole.ValHole.prepend .loanShr vh_l, w_l, hrel',
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_l, hw_rel⟩

  | @loanShr_split_fresh ℓ_a ℓ_b v₀ v₀_k v₀_f splits_rest hinner ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hsub
      rcases hsub with ⟨rfl, rfl⟩
      exact ⟨ℓ_a, .here, v₀, Or.inr List.mem_cons_self, rfl, hinner.immValRel_keep
        (fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc))⟩
    · rw [Val.lookup_prepend] at hsub
      cases δ₀ <;> simp [Val.lookup] at hsub
      obtain ⟨ℓ_l, vh_l, w_l, hrel, hlook_l, hw_rel⟩ :=
        ih (fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc)) hsub
      have hrel' : ℓ_l = ℓ_r ∨ (ℓ_l, ℓ_r) ∈ (ℓ_a, ℓ_b) :: splits_rest := by
        rcases hrel with rfl | hmem
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ hmem)
      exact ⟨ℓ_l, Hole.ValHole.prepend .loanShr vh_l, w_l, hrel',
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_l, hw_rel⟩


theorem SharedReborrowVal.exists_lookup_loanShr_fresh {R : Loan → Loan → Prop} {Ω : State}
    {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω v v_k v_f splits)
    (hR : ∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → R ℓ' ℓ')
    {vh : ValHole} {ℓ_r : Loan} {w_r : Val}
    (hsub : v_f.lookup vh = some (.loanShr ℓ_r w_r)) :
    ∃ ℓ_l vh_l w_l, (ℓ_l = ℓ_r ∨ (ℓ_l, ℓ_r) ∈ splits) ∧ v.lookup vh_l = some (.loanShr ℓ_l w_l) ∧ Val.ImmValRel R w_l w_r := by
  induction hpart generalizing vh with
  | lit l =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_lit l) hsub
    cases hEq
  | borrowShr ℓ τ =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ) hsub
    cases hEq
  | @sym _ σ τ _ _ _ _ =>
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_sym σ τ) hsub
    cases hEq
  | left τ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hsub
    · rw [Val.lookup_prepend] at hsub
      cases δ₀ <;> simp [Val.lookup] at hsub
      obtain ⟨ℓ_l, vh_l, w_l, hrel, hlook_l, hw_rel⟩ :=
        ih (fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc)) hsub
      exact ⟨ℓ_l, Hole.ValHole.prepend .left vh_l, w_l, hrel,
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_l, hw_rel⟩
  | right τ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hsub
    · rw [Val.lookup_prepend] at hsub
      cases δ₀ <;> simp [Val.lookup] at hsub
      obtain ⟨ℓ_l, vh_l, w_l, hrel, hlook_l, hw_rel⟩ :=
        ih (fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc)) hsub
      exact ⟨ℓ_l, Hole.ValHole.prepend .right vh_l, w_l, hrel,
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_l, hw_rel⟩
  | @pair _ _ _ _ _ _ splits_a splits_b _ _ _ iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hsub
    · rw [Val.lookup_prepend] at hsub
      cases δ₀ <;> simp [Val.lookup] at hsub
      · obtain ⟨ℓ_l, vh_l, w_l, hrel, hlook_l, hw_rel⟩ :=
          iha (fun ℓ' hc => hR ℓ' (by simp [Val.containsBorrowShrRes, hc])) hsub
        have hrel' : ℓ_l = ℓ_r ∨ (ℓ_l, ℓ_r) ∈ splits_a ++ splits_b := by
          rcases hrel with rfl | hmem
          · exact Or.inl rfl
          · exact Or.inr (List.mem_append_left _ hmem)
        exact ⟨ℓ_l, Hole.ValHole.prepend .fst vh_l, w_l, hrel',
          by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_l, hw_rel⟩
      · obtain ⟨ℓ_l, vh_l, w_l, hrel, hlook_l, hw_rel⟩ :=
          ihb (fun ℓ' hc => hR ℓ' (by simp [Val.containsBorrowShrRes, hc])) hsub
        have hrel' : ℓ_l = ℓ_r ∨ (ℓ_l, ℓ_r) ∈ splits_a ++ splits_b := by
          rcases hrel with rfl | hmem
          · exact Or.inl rfl
          · exact Or.inr (List.mem_append_right _ hmem)
        exact ⟨ℓ_l, Hole.ValHole.prepend .snd vh_l, w_l, hrel',
          by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_l, hw_rel⟩
  | loanShr_keep _ ih =>
    obtain ⟨ℓ_l, vh_l, w_l, hrel, hlook_l, hw_rel⟩ :=
      ih (fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc)) hsub
    exact ⟨ℓ_l, Hole.ValHole.prepend .loanShr vh_l, w_l, hrel,
      by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_l, hw_rel⟩
  | @loanShr_fresh ℓ v₀ _ v₀_f _ hinner ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hsub
      rcases hsub with ⟨rfl, rfl⟩
      exact ⟨ℓ, .here, v₀, Or.inl rfl, rfl, hinner.immValRel_fresh
        (fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc))⟩
    · rw [Val.lookup_prepend] at hsub
      cases δ₀ <;> simp [Val.lookup] at hsub
      obtain ⟨ℓ_l, vh_l, w_l, hrel, hlook_l, hw_rel⟩ :=
        ih (fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc)) hsub
      exact ⟨ℓ_l, Hole.ValHole.prepend .loanShr vh_l, w_l, hrel,
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_l, hw_rel⟩
  | @loanShr_split_keep ℓ_a ℓ_b v₀ v₀_k v₀_f splits_rest hinner ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hsub
      rcases hsub with ⟨rfl, rfl⟩
      exact ⟨ℓ_a, .here, v₀, Or.inr List.mem_cons_self, rfl, hinner.immValRel_fresh
        (fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc))⟩
    · rw [Val.lookup_prepend] at hsub
      cases δ₀ <;> simp [Val.lookup] at hsub
      obtain ⟨ℓ_l, vh_l, w_l, hrel, hlook_l, hw_rel⟩ :=
        ih (fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc)) hsub
      have hrel' : ℓ_l = ℓ_r ∨ (ℓ_l, ℓ_r) ∈ (ℓ_a, ℓ_b) :: splits_rest := by
        rcases hrel with rfl | hmem
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ hmem)
      exact ⟨ℓ_l, Hole.ValHole.prepend .loanShr vh_l, w_l, hrel',
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_l, hw_rel⟩

  | @loanShr_split_fresh ℓ_a ℓ_b v₀ v₀_k v₀_f splits_rest hinner ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hsub
      rcases hsub with ⟨rfl, rfl⟩
      exact ⟨ℓ_a, .here, v₀, Or.inl rfl, rfl, hinner.immValRel_fresh
        (fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc))⟩
    · rw [Val.lookup_prepend] at hsub
      cases δ₀ <;> simp [Val.lookup] at hsub
      obtain ⟨ℓ_l, vh_l, w_l, hrel, hlook_l, hw_rel⟩ :=
        ih (fun ℓ' hc => hR ℓ' (by simpa [Val.containsBorrowShrRes] using hc)) hsub
      have hrel' : ℓ_l = ℓ_r ∨ (ℓ_l, ℓ_r) ∈ (ℓ_a, ℓ_b) :: splits_rest := by
        rcases hrel with rfl | hmem
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ hmem)
      exact ⟨ℓ_l, Hole.ValHole.prepend .loanShr vh_l, w_l, hrel',
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_l, hw_rel⟩

def ReborrowLoanRel (ℓ₀ ℓ₁ : Loan) (splits : List (Loan × Loan)) (ℓ_l ℓ_r : Loan) : Prop :=
  ℓ_l ≠ ℓ₁ ∧ (∀ p ∈ splits, ℓ_l ≠ p.2) ∧
  ((ℓ_r = ℓ₁ ∧ ℓ_l = ℓ₀) ∨ (∃ p ∈ splits, ℓ_l = p.1 ∧ ℓ_r = p.2) ∨
   (ℓ_r ≠ ℓ₁ ∧ (∀ p ∈ splits, ℓ_r ≠ p.2) ∧ ℓ_l = ℓ_r))

theorem List.nodup_map_snd_inj {α β : Type} {splits : List (α × β)}
    (hnodup : (splits.map Prod.snd).Nodup) {p q : α × β}
    (hp : p ∈ splits) (hq : q ∈ splits) (heq : p.2 = q.2) : p = q := by
  induction splits with
  | nil => cases hp
  | cons head rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    cases hp with
    | head =>
      cases hq with
      | head => rfl
      | tail _ hq =>
        exfalso
        rw [heq] at hnodup
        exact hnodup.1 (List.mem_map_of_mem hq)
    | tail _ hp =>
      cases hq with
      | head =>
        exfalso
        rw [← heq] at hnodup
        exact hnodup.1 (List.mem_map_of_mem hp)
      | tail _ hq =>
        exact ih hnodup.2 hp hq

theorem ReborrowLoanRel.eq_of_step {ℓ₀ ℓ₁ : Loan} {splits : List (Loan × Loan)}
    (hnodup : (splits.map Prod.snd).Nodup)
    (hne_fresh : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    {ℓ_l ℓ_r ℓ_l' : Loan}
    (hmem : ℓ_l = ℓ_r ∨ (ℓ_l, ℓ_r) ∈ splits)
    (hnot_fresh : ℓ_l ≠ ℓ₁)
    (hnot_splits : ∀ p ∈ splits, ℓ_l ≠ p.2)
    (hR : ReborrowLoanRel ℓ₀ ℓ₁ splits ℓ_l' ℓ_r) :
    ℓ_l' = ℓ_l := by
  rcases hmem with rfl | hp
  · rcases hR.2.2 with ⟨rfl, _⟩ | ⟨q, hq, _, heq⟩ | ⟨_, _, rfl⟩
    · exact False.elim (hnot_fresh rfl)
    · exact False.elim (hnot_splits q hq heq)
    · rfl
  · have hne_ℓ₁ : ℓ_r ≠ ℓ₁ := hne_fresh (ℓ_l, ℓ_r) hp
    have hnot_all : ¬ (∀ p ∈ splits, ℓ_r ≠ p.2) := fun h => h (ℓ_l, ℓ_r) hp rfl
    rcases hR.2.2 with ⟨hbad, _⟩ | ⟨q, hq, rfl, heq⟩ | ⟨_, hbad, _⟩
    · exact False.elim (hne_ℓ₁ hbad)
    · have heq_pair := List.nodup_map_snd_inj hnodup hp hq heq
      subst heq_pair
      rfl
    · exact False.elim (hnot_all hbad)

theorem Val.ImmValRel.of_val_update {R : Loan → Loan → Prop} {v_l v_r u_l u_r : Val} {vh : ValHole}
    (hR : ∀ ℓ, v_l.containsBorrowShrRes ℓ = Bool.true → R ℓ ℓ)
    (hlook : v_l.lookup vh = some u_l)
    (hupd : v_l.update vh u_r = some v_r)
    (hu : Val.ImmValRel R u_l u_r) :
    Val.ImmValRel R v_l v_r := by
  induction vh generalizing u_l u_r v_r with
  | here =>
    simp [Val.lookup, Val.update] at hlook hupd
    subst hlook hupd
    exact hu
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> simp only [Val.update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      have hv₁ : Val.ImmValRel R v₁ v₁ := Val.ImmValRel.refl_of_borrowShr fun ℓ hcon =>
        hR ℓ (Val.containsBorrowShrRes_of_lookup hmatch (by simp [Val.containsBorrowShrRes, hcon]))
      exact ih hmatch hupd (.pair hu hv₁)
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      have hv₀ : Val.ImmValRel R v₀ v₀ := Val.ImmValRel.refl_of_borrowShr fun ℓ hcon =>
        hR ℓ (Val.containsBorrowShrRes_of_lookup hmatch (by simp [Val.containsBorrowShrRes, hcon]))
      exact ih hmatch hupd (.pair hv₀ hu)
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.left τ₁ hu)
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.right τ₀ hu)
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.borrowMut hu)
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.loanShr_l (.loanShr_r hu))

theorem Val.ImmValRel.update_right_borrowShr {R : Loan → Loan → Prop}
    {w_l w₁ w₂ : Val} {vh : ValHole} {ℓ₀ ℓ₁ : Loan} {τ : Ty}
    (himp : ∀ ℓ_l, R ℓ_l ℓ₀ → R ℓ_l ℓ₁)
    (hrel : Val.ImmValRel R w_l w₁)
    (hlook : w₁.lookup vh = some (.borrowShr ℓ₀ τ))
    (hupd : w₁.update vh (.borrowShr ℓ₁ τ) = some w₂) :
    Val.ImmValRel R w_l w₂ := by
  induction hrel generalizing vh w₂ with
  | loanShr_l _ ih =>
    exact .loanShr_l (ih hlook hupd)
  | lit l =>
    obtain ⟨rfl, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_lit l) hlook
    cases hEq
  | bot _ _ _ =>
    obtain ⟨rfl, hEq⟩ := Val.lookup_eq_of_isAtomic Val.isAtomic_bot hlook
    cases hEq
  | loanMut ℓ _ _ _ =>
    obtain ⟨rfl, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_loanMut ℓ) hlook
    cases hEq
  | sym σ τ' _ _ _ _ =>
    obtain ⟨rfl, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_sym σ τ') hlook
    cases hEq
  | ignored τ' _ _ =>
    obtain ⟨rfl, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_ignored τ') hlook
    cases hEq
  | borrowRes _ ℓ_r _ =>
    obtain ⟨rfl, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowRes ℓ_r) hlook
    cases hEq
  | @borrowShr ℓ_l ℓ_r τ_l τ_r hR hty =>
    obtain ⟨rfl, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ_r) hlook
    injection hEq with hEq_ℓ hEq_τ
    subst hEq_ℓ hEq_τ
    simp only [Val.update, Option.some.injEq] at hupd
    subst hupd
    exact .borrowShr (himp ℓ_l hR) hty
  | pair h₀ h₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook
      rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp [Val.lookup] at hlook hupd
      · obtain ⟨u', hu', rfl⟩ := hupd
        exact .pair (ih₀ hlook hu') h₁
      · obtain ⟨u', hu', rfl⟩ := hupd
        exact .pair h₀ (ih₁ hlook hu')
  | left τ₁ h₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook
      rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp [Val.lookup] at hlook hupd
      obtain ⟨u', hu', rfl⟩ := hupd
      exact .left τ₁ (ih hlook hu')
  | right τ₀ h₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook
      rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp [Val.lookup] at hlook hupd
      obtain ⟨u', hu', rfl⟩ := hupd
      exact .right τ₀ (ih hlook hu')
  | borrowMut h₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook
      rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp [Val.lookup] at hlook hupd
      obtain ⟨u', hu', rfl⟩ := hupd
      exact .borrowMut (ih hlook hu')
  | loanShr_r h₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook
      rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp [Val.lookup] at hlook hupd
      obtain ⟨u', hu', rfl⟩ := hupd
      exact .loanShr_r (ih hlook hu')

theorem Val.ImmValRel.update_right_borrowRes {R : Loan → Loan → Prop}
    {w_l w₁ w₂ : Val} {vh : ValHole} {ℓ₀ ℓ₁ : Loan} {τ : Ty}
    (hrel : Val.ImmValRel R w_l w₁)
    (hlook : w₁.lookup vh = some (.borrowRes ℓ₀ τ))
    (hupd : w₁.update vh (.borrowRes ℓ₁ τ) = some w₂) :
    Val.ImmValRel R w_l w₂ := by
  induction hrel generalizing vh w₂ with
  | loanShr_l _ ih =>
    exact .loanShr_l (ih hlook hupd)
  | lit l =>
    obtain ⟨rfl, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_lit l) hlook
    cases hEq
  | bot _ _ _ =>
    obtain ⟨rfl, hEq⟩ := Val.lookup_eq_of_isAtomic Val.isAtomic_bot hlook
    cases hEq
  | loanMut ℓ _ _ _ =>
    obtain ⟨rfl, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_loanMut ℓ) hlook
    cases hEq
  | sym σ τ' _ _ _ _ =>
    obtain ⟨rfl, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_sym σ τ') hlook
    cases hEq
  | ignored τ' _ _ =>
    obtain ⟨rfl, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_ignored τ') hlook
    cases hEq
  | borrowShr _ _ =>
    obtain ⟨rfl, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr _) hlook
    cases hEq
  | @borrowRes ℓ_l ℓ_r τ_l τ_r hty =>
    obtain ⟨rfl, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowRes ℓ_r) hlook
    injection hEq with _ hEq_τ
    subst hEq_τ
    simp only [Val.update, Option.some.injEq] at hupd
    subst hupd
    exact .borrowRes ℓ_l ℓ₁ hty
  | pair h₀ h₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook
      rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp [Val.lookup] at hlook hupd
      · obtain ⟨u', hu', rfl⟩ := hupd
        exact .pair (ih₀ hlook hu') h₁
      · obtain ⟨u', hu', rfl⟩ := hupd
        exact .pair h₀ (ih₁ hlook hu')
  | left τ₁ h₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook
      rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp [Val.lookup] at hlook hupd
      obtain ⟨u', hu', rfl⟩ := hupd
      exact .left τ₁ (ih hlook hu')
  | right τ₀ h₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook
      rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp [Val.lookup] at hlook hupd
      obtain ⟨u', hu', rfl⟩ := hupd
      exact .right τ₀ (ih hlook hu')
  | borrowMut h₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook
      rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp [Val.lookup] at hlook hupd
      obtain ⟨u', hu', rfl⟩ := hupd
      exact .borrowMut (ih hlook hu')
  | loanShr_r h₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook
      rw [Val.update_prepend] at hupd
      cases δ₀ <;> simp [Val.lookup] at hlook hupd
      obtain ⟨u', hu', rfl⟩ := hupd
      exact .loanShr_r (ih hlook hu')

theorem State.loanShr_strict_prefix_update_inv {Ω Ω' : State} {h_loan h₀ : Hole}
    {u w w' : Val} {ℓ : Loan}
    (hnot : ¬ h₀.IsPrefixOf h_loan)
    (hp : h_loan.IsPrefixOf h₀)
    (hlook₀ : Ω.lookup h₀ = some u)
    (hupd₀ : Ω.update h₀ w = some Ω')
    (hloan' : Ω'.lookup h_loan = some (.loanShr ℓ w')) :
    ∃ vh w₀,
      h₀ = (h_loan.step .loanShr).append vh ∧
      Ω.lookup h_loan = some (.loanShr ℓ w₀) ∧
      w₀.lookup vh = some u ∧
      w₀.update vh w = some w' := by
  obtain ⟨vh₀, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
  rcases Hole.ValHole.cases_head vh₀ with rfl | ⟨δ₀, vh, rfl⟩
  · exact False.elim (hnot (Hole.isPrefixOf_refl _))
  · cases hloan : Ω.lookup h_loan with
    | none =>
      rw [State.lookup_append_none hloan] at hlook₀
      cases hlook₀
    | some v_loan =>
      obtain ⟨v_loan', hv_upd, hΩ_upd⟩ :=
        State.update_append_inv hloan (Hole.ValHole.prepend δ₀ vh) hupd₀
      have hEq : v_loan' = .loanShr ℓ w' :=
        Option.some.inj ((State.lookup_of_update hΩ_upd).symm.trans hloan')
      subst hEq
      cases v_loan with
      | loanShr ℓ₀ w₀ =>
        cases δ₀ with
        | loanShr =>
          simp [Val.update_prepend] at hv_upd
          obtain ⟨hw_upd, rfl⟩ := hv_upd
          have hstep : Ω.lookup (h_loan.step .loanShr) = some w₀ := by
            simp [State.lookup, hloan]
          have hsub : w₀.lookup vh = some u := by
            rw [Hole.append_prepend, State.lookup_append hstep vh] at hlook₀
            exact hlook₀
          exact ⟨vh, w₀, Hole.append_prepend h_loan .loanShr vh, rfl, hsub, hw_upd⟩
        | _ => simp [Val.update_prepend] at hv_upd
      | _ =>
        cases δ₀ <;> simp [Val.update_prepend] at hv_upd

theorem State.var_immValRel_of_update {R : Loan → Loan → Prop} {Ω_l Ω₁ : State}
    {h₀ : Hole} {u_l u_r : Val}
    (hΩ_R : ∀ ℓ, Ω_l.containsBorrowShrRes ℓ → R ℓ ℓ)
    (hlook₀ : Ω_l.lookup h₀ = some u_l)
    (hupd₀ : Ω_l.update h₀ u_r = some Ω₁)
    (hu : Val.ImmValRel R u_l u_r) :
    ∀ (x : Var) (v_r : Val), Ω₁ (.var x) = some v_r →
      ∃ v_l : Val, Ω_l (.var x) = some v_l ∧ Val.ImmValRel R v_l v_r := by
  intro x v_r hx_r
  by_cases hp : (Hole.id (.var x)).IsPrefixOf h₀
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    cases hx_l : Ω_l (.var x) with
    | none =>
      have hx_none : Ω_l.lookup (.id (.var x)) = none := hx_l
      rw [State.lookup_append_none hx_none vh] at hlook₀
      cases hlook₀
    | some v_l =>
      have hlook_x : Ω_l.lookup (.id (.var x)) = some v_l := hx_l
      have hsub : v_l.lookup vh = some u_l := by
        rw [← State.lookup_append hlook_x vh, hlook₀]
      obtain ⟨v_r', hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_x vh hupd₀
      simp only [State.update, Option.some.injEq] at hΩ_upd
      subst hΩ_upd
      rw [State.set_self] at hx_r
      injection hx_r with hEq
      subst hEq
      exact ⟨v_l, rfl, Val.ImmValRel.of_val_update
        (fun ℓ hcon => hΩ_R ℓ (Or.inl ⟨.var x, v_l, hx_l, hcon⟩)) hsub hv_upd hu⟩
  · have hne : h₀.root ≠ .id (.var x) := by
      intro hr
      obtain ⟨vh, heq⟩ := Hole.exists_root_append h₀
      rw [hr, Hole.ofRoot] at heq
      exact hp (Hole.isPrefixOf_iff_append.mpr ⟨vh, heq⟩)
    have hx_l : Ω_l (.var x) = some v_r := by
      rw [← State.update_apply_ne_root hupd₀ hne, hx_r]
    exact ⟨v_r, hx_l, Val.ImmValRel.refl_of_borrowShr
      (fun ℓ hcon => hΩ_R ℓ (Or.inl ⟨.var x, v_r, hx_l, hcon⟩))⟩

theorem State.loanShr_immValRel_of_update_atomic {R : Loan → Loan → Prop} {Ω_l Ω₁ : State}
    {h₀ h_loan_r : Hole} {u_l u_r w_r : Val} {ℓ : Loan}
    (hΩ_R : ∀ ℓ', Ω_l.containsBorrowShrRes ℓ' → R ℓ' ℓ')
    (hlook₀ : Ω_l.lookup h₀ = some u_l)
    (hupd₀ : Ω_l.update h₀ u_r = some Ω₁)
    (hatom : u_r.IsAtomic)
    (hu : Val.ImmValRel R u_l u_r)
    (hloan_r : Ω₁.lookup h_loan_r = some (.loanShr ℓ w_r)) :
    ∃ w_l, Ω_l.lookup h_loan_r = some (.loanShr ℓ w_l) ∧ Val.ImmValRel R w_l w_r := by
  by_cases hp : h₀.IsPrefixOf h_loan_r
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    have hlook₀_r := State.lookup_of_update hupd₀
    rw [State.lookup_append hlook₀_r vh] at hloan_r
    obtain ⟨rfl, hEq⟩ := Val.lookup_eq_of_isAtomic hatom hloan_r
    subst hEq
    have hbad := hatom .loanShr
    simp [Val.lookup] at hbad
  · by_cases hp' : h_loan_r.IsPrefixOf h₀
    · obtain ⟨vh, w₀, _, hloan_l, hsub, hw_upd⟩ :=
        State.loanShr_strict_prefix_update_inv hp hp' hlook₀ hupd₀ hloan_r
      refine ⟨w₀, hloan_l, Val.ImmValRel.of_val_update ?_ hsub hw_upd hu⟩
      intro ℓ' hcon
      exact hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hloan_l
        (by simpa [Val.containsBorrowShrRes] using hcon))
    · have hdisj : h₀.Disjoint h_loan_r := ⟨hp, hp'⟩
      rw [State.lookup_of_update_disjoint hdisj hupd₀] at hloan_r
      refine ⟨w_r, hloan_r, Val.ImmValRel.refl_of_borrowShr fun ℓ' hcon => ?_⟩
      exact hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hloan_r
        (by simpa [Val.containsBorrowShrRes] using hcon))

private theorem State.exists_lookup_of_mem_abs_priv {Ω : State} {A : RegionAbs} {v₀ u : Val} {vh : ValHole}
    (hA : Ω.findAbs? A.absId = some A)
    (hmem : v₀ ∈ A.vals)
    (hsub : v₀.lookup vh = some u) :
    ∃ h_l, Ω.lookup h_l = some u := by
  obtain ⟨idx, hlt, hget⟩ := List.mem_iff_getElem.mp hmem
  have hget? : A.vals[idx]? = some v₀ := by simp [hlt, hget]
  have hroot : Ω.lookup (.abs A.absId idx) = some v₀ := by
    simp [State.lookup, hA, hget?]
  exact ⟨(Hole.abs A.absId idx).append vh, by rw [State.lookup_append hroot vh, hsub]⟩

private theorem ToAbs.exists_lookup_loanShr_priv {v : Val} {As : List RegionAbs}
    (hto : ToAbs v As) {A : RegionAbs} {u₀ : Val} {vh : ValHole} {ℓ : Loan} {w : Val}
    (hA : A ∈ As) (hu₀ : u₀ ∈ A.vals)
    (hsub : u₀.lookup vh = some (.loanShr ℓ w)) :
    ∃ vh', v.lookup vh' = some (.loanShr ℓ w) := by
  induction hto generalizing A u₀ vh with
  | empty _ =>
    nomatch hA
  | plain _ _ hplain =>
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_singleton] at hu₀; subst hu₀
    have hcon := Val.containsLoan_of_lookup hsub (by simp [Val.containsLoan] : (Val.loanShr ℓ w).containsLoan ℓ = Bool.true)
    rw [Val.containsLoan_false_of_hasNoLoansOrBorrows (Val.hasNoLoansOrBorrows_of_isPlainVal_priv hplain) ℓ] at hcon
    cases hcon
  | sumLeft _ ih =>
    obtain ⟨vh', hvh'⟩ := ih hA hu₀ hsub
    exact ⟨Hole.ValHole.prepend .left vh', by rw [Val.lookup_prepend]; simpa [Val.lookup] using hvh'⟩
  | sumRight _ ih =>
    obtain ⟨vh', hvh'⟩ := ih hA hu₀ hsub
    exact ⟨Hole.ValHole.prepend .right vh', by rw [Val.lookup_prepend]; simpa [Val.lookup] using hvh'⟩
  | pair _ _ _ ihl ihr =>
    rcases List.mem_append.mp hA with hAl | hAr
    · obtain ⟨vh', hvh'⟩ := ihl hAl hu₀ hsub
      exact ⟨Hole.ValHole.prepend .fst vh', by rw [Val.lookup_prepend]; simpa [Val.lookup] using hvh'⟩
    · obtain ⟨vh', hvh'⟩ := ihr hAr hu₀ hsub
      exact ⟨Hole.ValHole.prepend .snd vh', by rw [Val.lookup_prepend]; simpa [Val.lookup] using hvh'⟩
  | sharedBorrow _ _ ℓ' =>
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_singleton] at hu₀; subst hu₀
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ') hsub
    cases hEq
  | sharedLoan _ _ _ _ =>
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_singleton] at hu₀; subst hu₀
    exact ⟨vh, hsub⟩
  | mutLoan _ _ ℓ' _ =>
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_singleton] at hu₀; subst hu₀
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_loanMut ℓ') hsub
    cases hEq
  | @mutBorrow ℓ' v_in As_in _ _ τ _ _ _ _ _ ih =>
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_cons, List.mem_flatMap] at hu₀
    rcases hu₀ with rfl | ⟨A_in, hA_in, hu_in⟩
    · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · simp [Val.lookup] at hsub
      · rw [Val.lookup_prepend] at hsub
        cases δ₀ <;> simp [Val.lookup] at hsub
        obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_ignored τ) hsub
        cases hEq
    · obtain ⟨vh', hvh'⟩ := ih hA_in hu_in hsub
      exact ⟨Hole.ValHole.prepend .borrowMut vh', by rw [Val.lookup_prepend]; simpa [Val.lookup] using hvh'⟩

theorem State.ImmStepRel.of_var_eq_and_loanShr (Ω_l Ω_r : State)
    (hvar : ∀ x : Var, Ω_r (.var x) = Ω_l (.var x))
    (hloan : ∀ {h_r : Hole} {ℓ : Loan} {w : Val},
      Ω_r.lookup h_r = some (.loanShr ℓ w) →
      ∃ h_l, Ω_l.lookup h_l = some (.loanShr ℓ w)) :
    State.ImmStepRel (fun ℓ_l ℓ_r => ℓ_l = ℓ_r ∧ Ω_r.containsBorrowShrRes ℓ_r) Ω_l Ω_r := by
  refine ⟨?_, ?_⟩
  · intro x v_r hx_r
    have hx_l : Ω_l (.var x) = some v_r := (hvar x).symm.trans hx_r
    exact ⟨v_r, hx_l, Val.ImmValRel.refl_of_borrowShr
      (fun ℓ hc => ⟨rfl, Or.inl ⟨.var x, v_r, hx_r, hc⟩⟩)⟩
  · intro ℓ_l ℓ_r h_loan_r w_r ⟨hEq, _⟩ hlook_r
    subst hEq
    obtain ⟨h_loan_l, hlook_l⟩ := hloan hlook_r
    exact ⟨h_loan_l, w_r, hlook_l, Val.ImmValRel.refl_of_borrowShr
      (fun ℓ hc => ⟨rfl, State.containsBorrowShrRes_of_lookup_any hlook_r
        (by simpa [Val.containsBorrowShrRes] using hc)⟩)⟩

private theorem State.findAbs?_removeAbs_imp_priv {Ω : State} {remId absId : AbsId} {A : RegionAbs}
    (hfind : (Ω.removeAbs remId).findAbs? absId = some A) :
    Ω.findAbs? absId = some A := by
  by_cases heq : absId = remId
  · subst heq
    rw [State.findAbs?_removeAbs_self] at hfind
    cases hfind
  · rwa [State.findAbs?_removeAbs_ne Ω heq] at hfind

theorem Val.ImmValRel.substLoan (Ω_l : State) (ℓ_new ℓ_old : Loan) {v : Val}
    (hR : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → Ω_l.containsBorrowShrRes ℓ ∧ ℓ ≠ ℓ_new) :
    Val.ImmValRel
      (fun ℓ_l ℓ_r => Ω_l.containsBorrowShrRes ℓ_l ∧ ℓ_l ≠ ℓ_new ∧ (if ℓ_l == ℓ_old then ℓ_new else ℓ_l) = ℓ_r)
      v (v.substLoan ℓ_new ℓ_old) := by
  induction v with
  | lit l => exact .lit l
  | bot τ => exact .bot τ (.bot τ) rfl
  | loanMut ℓ τ => exact .loanMut _ τ (.loanMut ℓ τ) rfl
  | sym σ τ => exact .sym σ τ (.sym σ τ) rfl rfl rfl
  | ignored τ => exact .ignored τ (.ignored τ) rfl
  | borrowRes ℓ τ => exact .borrowRes ℓ _
  | borrowShr ℓ τ =>
    obtain ⟨hcon, hne⟩ := hR ℓ (by simp [Val.containsBorrowShrRes])
    exact .borrowShr ⟨hcon, hne, rfl⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    exact .pair
      (ih₀ (fun ℓ h => hR ℓ (by simp [Val.containsBorrowShrRes, h])))
      (ih₁ (fun ℓ h => hR ℓ (by simp [Val.containsBorrowShrRes, h])))
  | left v τ₁ ih =>
    exact .left τ₁ (ih (fun ℓ h => hR ℓ (by simpa [Val.containsBorrowShrRes] using h)))
  | right v τ₀ ih =>
    exact .right τ₀ (ih (fun ℓ h => hR ℓ (by simpa [Val.containsBorrowShrRes] using h)))
  | borrowMut ℓ v ih =>
    exact .borrowMut (ih (fun ℓ' h => hR ℓ' (by simpa [Val.containsBorrowShrRes] using h)))
  | loanShr ℓ v ih =>
    exact .loanShr_l (.loanShr_r (ih (fun ℓ' h => hR ℓ' (by simpa [Val.containsBorrowShrRes] using h))))

private theorem State.lookup_substLoan_priv (Ω : State) (h : Hole) (ℓ_new ℓ_old : Loan) :
    (Ω.substLoan ℓ_new ℓ_old).lookup h = (Ω.lookup h).map (Val.substLoan ℓ_new ℓ_old) := by
  induction h with
  | id i => simp [State.lookup]
  | abs absId idx =>
    simp only [State.lookup, State.findAbs?_substLoan_priv]
    cases Ω.findAbs? absId with
    | none => rfl
    | some A => simp [RegionAbs.substLoan]
  | step h δ ih =>
    cases δ <;> simp only [State.lookup, ih] <;>
      cases Ω.lookup h <;> simp <;>
      rename_i v <;> cases v <;> rfl

theorem RewriteBorrowShr.immStep_preserve {R : Loan → Loan → Prop} {ℓ₀ ℓ₁ : Loan}
    {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (himp : ∀ ℓ_l, R ℓ_l ℓ₀ → R ℓ_l ℓ₁) :
    (∀ (x : Var) (v₂ : Val), Ω₂ (.var x) = some v₂ →
      ∃ v₁, Ω₁ (.var x) = some v₁ ∧
        (∀ v_l, Val.ImmValRel R v_l v₁ → Val.ImmValRel R v_l v₂)) ∧
    (∀ {h_r : Hole} {ℓ : Loan} {w₂ : Val},
      Ω₂.lookup h_r = some (.loanShr ℓ w₂) →
      ∃ w₁, Ω₁.lookup h_r = some (.loanShr ℓ w₁) ∧
        (∀ w_l, Val.ImmValRel R w_l w₁ → Val.ImmValRel R w_l w₂)) := by
  induction hrew with
  | refl =>
    exact ⟨fun _ _ hx => ⟨_, hx, fun _ h => h⟩, fun hlook => ⟨_, hlook, fun _ h => h⟩⟩
  | @step Ω_mid Ω_end h_b τ _ hlook_b hupd_b _ ih =>
    obtain ⟨ih_var, ih_loan⟩ := ih
    refine ⟨?_, ?_⟩
    · intro x v₂ hx₂
      by_cases hp : (Hole.id (.var x)).IsPrefixOf h_b
      · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
        cases hx_mid : Ω_mid (.var x) with
        | none =>
          have hx_none : Ω_mid.lookup (.id (.var x)) = none := hx_mid
          rw [State.lookup_append_none hx_none vh] at hlook_b
          cases hlook_b
        | some v_mid =>
          have hlook_x : Ω_mid.lookup (.id (.var x)) = some v_mid := hx_mid
          have hsub : v_mid.lookup vh = some (.borrowShr ℓ₀ τ) := by
            rw [← State.lookup_append hlook_x vh, hlook_b]
          obtain ⟨v₂', hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_x vh hupd_b
          simp only [State.update, Option.some.injEq] at hΩ_upd
          subst hΩ_upd
          rw [State.set_self] at hx₂
          injection hx₂ with hEq; subst hEq
          obtain ⟨v₁, hx₁, htrans⟩ := ih_var x v_mid hx_mid
          exact ⟨v₁, hx₁, fun v_l hv =>
            Val.ImmValRel.update_right_borrowShr himp (htrans v_l hv) hsub hv_upd⟩
      · have hne : h_b.root ≠ .id (.var x) := by
          intro hr
          obtain ⟨vh, heq⟩ := Hole.exists_root_append h_b
          rw [hr, Hole.ofRoot] at heq
          exact hp (Hole.isPrefixOf_iff_append.mpr ⟨vh, heq⟩)
        rw [State.update_apply_ne_root hupd_b hne] at hx₂
        exact ih_var x v₂ hx₂
    · intro h_r ℓ w₂ hloan_end
      by_cases hp : h_b.IsPrefixOf h_r
      · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
        have hlook_end := State.lookup_of_update hupd_b
        rw [State.lookup_append hlook_end vh] at hloan_end
        obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ₁) hloan_end
        cases hEq
      · by_cases hp' : h_r.IsPrefixOf h_b
        · obtain ⟨vh, w_mid, _, hloan_mid, hsub, hw_upd⟩ :=
            State.loanShr_strict_prefix_update_inv hp hp' hlook_b hupd_b hloan_end
          obtain ⟨w₁, hloan₁, htrans⟩ := ih_loan hloan_mid
          exact ⟨w₁, hloan₁, fun w_l hw =>
            Val.ImmValRel.update_right_borrowShr himp (htrans w_l hw) hsub hw_upd⟩
        · have hdisj : h_b.Disjoint h_r := ⟨hp, hp'⟩
          rw [State.lookup_of_update_disjoint hdisj hupd_b] at hloan_end
          exact ih_loan hloan_end

theorem RewriteBorrowShrRes.immStep_preserve {R : Loan → Loan → Prop} {ℓ₀ ℓ₁ : Loan}
    {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (himp : ∀ ℓ_l, R ℓ_l ℓ₀ → R ℓ_l ℓ₁) :
    (∀ (x : Var) (v₂ : Val), Ω₂ (.var x) = some v₂ →
      ∃ v₁, Ω₁ (.var x) = some v₁ ∧
        (∀ v_l, Val.ImmValRel R v_l v₁ → Val.ImmValRel R v_l v₂)) ∧
    (∀ {h_r : Hole} {ℓ : Loan} {w₂ : Val},
      Ω₂.lookup h_r = some (.loanShr ℓ w₂) →
      ∃ w₁, Ω₁.lookup h_r = some (.loanShr ℓ w₁) ∧
        (∀ w_l, Val.ImmValRel R w_l w₁ → Val.ImmValRel R w_l w₂)) := by
  induction hrew with
  | refl =>
    exact ⟨fun _ _ hx => ⟨_, hx, fun _ h => h⟩, fun hlook => ⟨_, hlook, fun _ h => h⟩⟩
  | @stepShr Ω_mid Ω_end h_b τ _ hlook_b hupd_b _ ih =>
    obtain ⟨ih_var, ih_loan⟩ := ih
    refine ⟨?_, ?_⟩
    · intro x v₂ hx₂
      by_cases hp : (Hole.id (.var x)).IsPrefixOf h_b
      · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
        cases hx_mid : Ω_mid (.var x) with
        | none =>
          have hx_none : Ω_mid.lookup (.id (.var x)) = none := hx_mid
          rw [State.lookup_append_none hx_none vh] at hlook_b
          cases hlook_b
        | some v_mid =>
          have hlook_x : Ω_mid.lookup (.id (.var x)) = some v_mid := hx_mid
          have hsub : v_mid.lookup vh = some (.borrowShr ℓ₀ τ) := by
            rw [← State.lookup_append hlook_x vh, hlook_b]
          obtain ⟨v₂', hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_x vh hupd_b
          simp only [State.update, Option.some.injEq] at hΩ_upd
          subst hΩ_upd
          rw [State.set_self] at hx₂
          injection hx₂ with hEq; subst hEq
          obtain ⟨v₁, hx₁, htrans⟩ := ih_var x v_mid hx_mid
          exact ⟨v₁, hx₁, fun v_l hv =>
            Val.ImmValRel.update_right_borrowShr himp (htrans v_l hv) hsub hv_upd⟩
      · have hne : h_b.root ≠ .id (.var x) := by
          intro hr
          obtain ⟨vh, heq⟩ := Hole.exists_root_append h_b
          rw [hr, Hole.ofRoot] at heq
          exact hp (Hole.isPrefixOf_iff_append.mpr ⟨vh, heq⟩)
        rw [State.update_apply_ne_root hupd_b hne] at hx₂
        exact ih_var x v₂ hx₂
    · intro h_r ℓ w₂ hloan_end
      by_cases hp : h_b.IsPrefixOf h_r
      · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
        have hlook_end := State.lookup_of_update hupd_b
        rw [State.lookup_append hlook_end vh] at hloan_end
        obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ₁) hloan_end
        cases hEq
      · by_cases hp' : h_r.IsPrefixOf h_b
        · obtain ⟨vh, w_mid, _, hloan_mid, hsub, hw_upd⟩ :=
            State.loanShr_strict_prefix_update_inv hp hp' hlook_b hupd_b hloan_end
          obtain ⟨w₁, hloan₁, htrans⟩ := ih_loan hloan_mid
          exact ⟨w₁, hloan₁, fun w_l hw =>
            Val.ImmValRel.update_right_borrowShr himp (htrans w_l hw) hsub hw_upd⟩
        · have hdisj : h_b.Disjoint h_r := ⟨hp, hp'⟩
          rw [State.lookup_of_update_disjoint hdisj hupd_b] at hloan_end
          exact ih_loan hloan_end
  | @stepRes Ω_mid Ω_end h_b τ _ hlook_b hupd_b _ ih =>
    obtain ⟨ih_var, ih_loan⟩ := ih
    refine ⟨?_, ?_⟩
    · intro x v₂ hx₂
      by_cases hp : (Hole.id (.var x)).IsPrefixOf h_b
      · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
        cases hx_mid : Ω_mid (.var x) with
        | none =>
          have hx_none : Ω_mid.lookup (.id (.var x)) = none := hx_mid
          rw [State.lookup_append_none hx_none vh] at hlook_b
          cases hlook_b
        | some v_mid =>
          have hlook_x : Ω_mid.lookup (.id (.var x)) = some v_mid := hx_mid
          have hsub : v_mid.lookup vh = some (.borrowRes ℓ₀ τ) := by
            rw [← State.lookup_append hlook_x vh, hlook_b]
          obtain ⟨v₂', hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_x vh hupd_b
          simp only [State.update, Option.some.injEq] at hΩ_upd
          subst hΩ_upd
          rw [State.set_self] at hx₂
          injection hx₂ with hEq; subst hEq
          obtain ⟨v₁, hx₁, htrans⟩ := ih_var x v_mid hx_mid
          exact ⟨v₁, hx₁, fun v_l hv =>
            Val.ImmValRel.update_right_borrowRes (htrans v_l hv) hsub hv_upd⟩
      · have hne : h_b.root ≠ .id (.var x) := by
          intro hr
          obtain ⟨vh, heq⟩ := Hole.exists_root_append h_b
          rw [hr, Hole.ofRoot] at heq
          exact hp (Hole.isPrefixOf_iff_append.mpr ⟨vh, heq⟩)
        rw [State.update_apply_ne_root hupd_b hne] at hx₂
        exact ih_var x v₂ hx₂
    · intro h_r ℓ w₂ hloan_end
      by_cases hp : h_b.IsPrefixOf h_r
      · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
        have hlook_end := State.lookup_of_update hupd_b
        rw [State.lookup_append hlook_end vh] at hloan_end
        obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowRes ℓ₁) hloan_end
        cases hEq
      · by_cases hp' : h_r.IsPrefixOf h_b
        · obtain ⟨vh, w_mid, _, hloan_mid, hsub, hw_upd⟩ :=
            State.loanShr_strict_prefix_update_inv hp hp' hlook_b hupd_b hloan_end
          obtain ⟨w₁, hloan₁, htrans⟩ := ih_loan hloan_mid
          exact ⟨w₁, hloan₁, fun w_l hw =>
            Val.ImmValRel.update_right_borrowRes (htrans w_l hw) hsub hw_upd⟩
        · have hdisj : h_b.Disjoint h_r := ⟨hp, hp'⟩
          rw [State.lookup_of_update_disjoint hdisj hupd_b] at hloan_end
          exact ih_loan hloan_end

theorem RewriteBorrowShrList.immStep_preserve {R : Loan → Loan → Prop} {splits : List (Loan × Loan)}
    {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂)
    (himp : ∀ p ∈ splits, ∀ ℓ_l, R ℓ_l p.1 → R ℓ_l p.2) :
    (∀ (x : Var) (v₂ : Val), Ω₂ (.var x) = some v₂ →
      ∃ v₁, Ω₁ (.var x) = some v₁ ∧
        (∀ v_l, Val.ImmValRel R v_l v₁ → Val.ImmValRel R v_l v₂)) ∧
    (∀ {h_r : Hole} {ℓ : Loan} {w₂ : Val},
      Ω₂.lookup h_r = some (.loanShr ℓ w₂) →
      ∃ w₁, Ω₁.lookup h_r = some (.loanShr ℓ w₁) ∧
        (∀ w_l, Val.ImmValRel R w_l w₁ → Val.ImmValRel R w_l w₂)) := by
  induction hrew with
  | nil =>
    exact ⟨fun _ _ hx => ⟨_, hx, fun _ h => h⟩, fun hlook => ⟨_, hlook, fun _ h => h⟩⟩
  | cons hstep hrest ih =>
    have himp_step := himp _ List.mem_cons_self
    have himp_rest := fun p hp => himp p (List.mem_cons_of_mem _ hp)
    obtain ⟨hstep_var, hstep_loan⟩ := hstep.immStep_preserve himp_step
    obtain ⟨hrest_var, hrest_loan⟩ := ih himp_rest
    refine ⟨?_, ?_⟩
    · intro x v₂ hx₂
      obtain ⟨v_mid, hx_mid, htrans_rest⟩ := hrest_var x v₂ hx₂
      obtain ⟨v₁, hx₁, htrans_step⟩ := hstep_var x v_mid hx_mid
      exact ⟨v₁, hx₁, fun v_l hv => htrans_rest v_l (htrans_step v_l hv)⟩
    · intro h_r ℓ w₂ hloan₂
      obtain ⟨w_mid, hloan_mid, htrans_rest⟩ := hrest_loan hloan₂
      obtain ⟨w₁, hloan₁, htrans_step⟩ := hstep_loan hloan_mid
      exact ⟨w₁, hloan₁, fun w_l hw => htrans_rest w_l (htrans_step w_l hw)⟩

theorem immStepRel_toSymbolic {Ω_l Ω_r : State} {h₀ : Hole} {v : Val} {σ : SymId} {τ : Ty}
    (hlook : Ω_l.lookup h₀ = some v) (hplain : v.isPlainVal = Bool.true)
    (hupd : Ω_l.update h₀ (.sym σ τ) = some Ω_r)
    (hsize : v.sizeof = τ.sizeof) (hty : v.ty = τ) :
    State.ImmStepRel Eq Ω_l Ω_r := by
  refine ⟨State.var_immValRel_of_update (fun _ _ => rfl) hlook hupd (.sym σ τ v hplain hsize hty), ?_⟩
  intro ℓ_l ℓ_r h_loan_r w_r hEq hloan_r
  subst hEq
  obtain ⟨w_l, hloan_l, hw⟩ := State.loanShr_immValRel_of_update_atomic
    (fun _ _ => rfl) hlook hupd (Val.isAtomic_sym σ τ) (.sym σ τ v hplain hsize hty) hloan_r
  exact ⟨h_loan_r, w_l, hloan_l, hw⟩

theorem immStepRel_moveValue {Ω_l Ω₁ : State} {h₀ : Hole} {v : Val} {u : Unnamed} {τ : Ty}
    (hlook : Ω_l.lookup h₀ = some v) (hupd : Ω_l.update h₀ (.bot τ) = some Ω₁)
    (hsize : v.sizeof = τ.sizeof) :
    State.ImmStepRel Eq Ω_l (Ω₁.set (.unnamed u) v) := by
  refine ⟨?_, ?_⟩
  · intro x v_r hx_r
    rw [State.set_ne Ω₁ v (fun h => Ident.noConfusion h)] at hx_r
    exact State.var_immValRel_of_update (fun _ _ => rfl) hlook hupd (.bot τ v hsize) x v_r hx_r
  · intro ℓ_l ℓ_r h_loan_r w_r hEq hloan_r
    subst hEq
    by_cases hr : h_loan_r.root = .id (.unnamed u)
    · obtain ⟨vh, heq⟩ := Hole.exists_root_append h_loan_r
      rw [hr, Hole.ofRoot] at heq
      rw [heq] at hloan_r
      have hroot_u : (Ω₁.set (.unnamed u) v).lookup (.id (.unnamed u)) = some v :=
        State.set_self Ω₁ (.unnamed u) v
      rw [State.lookup_append hroot_u vh] at hloan_r
      exact ⟨h₀.append vh, w_r, by rw [State.lookup_append hlook vh, hloan_r],
        Val.ImmValRel.refl_eq w_r⟩
    · rw [State.lookup_set_ne_root Ω₁ v hr] at hloan_r
      obtain ⟨w_l, hloan_l, hw⟩ := State.loanShr_immValRel_of_update_atomic
        (fun _ _ => rfl) hlook hupd Val.isAtomic_bot (.bot τ v hsize) hloan_r
      exact ⟨h_loan_r, w_l, hloan_l, hw⟩

theorem immStepRel_toAbs {Ω_l : State} {u : Unnamed} {v : Val} {As : List RegionAbs}
    (hu : Ω_l (.unnamed u) = some v) (hto : ToAbs v As) :
    State.ImmStepRel
      (fun ℓ_l ℓ_r => ℓ_l = ℓ_r ∧ ((Ω_l.erase (.unnamed u)).pushAbsList As).containsBorrowShrRes ℓ_r)
      Ω_l ((Ω_l.erase (.unnamed u)).pushAbsList As) := by
  refine State.ImmStepRel.of_var_eq_and_loanShr Ω_l _ (fun x => by simp) ?_
  intro h_r ℓ w hloan_r
  rcases State.decompose_lookup hloan_r with ⟨id, v₀, vh, rfl, hid, hsub⟩ | ⟨absId, idx, A, v₀, vh, rfl, hfind, hget, hsub⟩
  · simp only [State.pushAbsList_apply] at hid
    by_cases heq : id = .unnamed u
    · subst heq; rw [State.erase_self] at hid; cases hid
    · rw [State.erase_ne Ω_l heq] at hid
      have hroot : Ω_l.lookup (.id id) = some v₀ := hid
      exact ⟨(Hole.id id).append vh, by rw [State.lookup_append hroot vh, hsub]⟩
  · rcases State.findAbs?_pushAbsList_mem_or_old hfind with hA_mem | hA_old
    · obtain ⟨vh', hvh'⟩ := hto.exists_lookup_loanShr_priv hA_mem (List.mem_of_getElem? hget) hsub
      have hroot : Ω_l.lookup (.id (.unnamed u)) = some v := hu
      exact ⟨(Hole.id (.unnamed u)).append vh', by rw [State.lookup_append hroot vh', hvh']⟩
    · have hA_old' : Ω_l.findAbs? absId = some A := hA_old
      have hroot : Ω_l.lookup (.abs absId idx) = some v₀ := by simp [State.lookup, hA_old', hget]
      exact ⟨(Hole.abs absId idx).append vh, by rw [State.lookup_append hroot vh, hsub]⟩

theorem immStepRel_mergeAbs {Ω_l : State} {A₀ A₁ A : RegionAbs}
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀) (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (hmerge : MergeAbs A₀ A₁ A) :
    State.ImmStepRel
      (fun ℓ_l ℓ_r => ℓ_l = ℓ_r ∧ (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).containsBorrowShrRes ℓ_r)
      Ω_l (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) := by
  refine State.ImmStepRel.of_var_eq_and_loanShr Ω_l _ (fun _ => rfl) ?_
  intro h_r ℓ w hloan_r
  rcases State.decompose_lookup hloan_r with ⟨id, v₀, vh, rfl, hid, hsub⟩ | ⟨absId, idx, A', v₀, vh, rfl, hfind, hget, hsub⟩
  · have hroot : Ω_l.lookup (.id id) = some v₀ := hid
    exact ⟨(Hole.id id).append vh, by rw [State.lookup_append hroot vh, hsub]⟩
  · rcases State.findAbs?_pushAbs_eq_or_old hfind with rfl | hfind_old
    · rcases MergeAbs.vals_subset hmerge (List.mem_of_getElem? hget) with hmem₀ | hmem₁
      · exact State.exists_lookup_of_mem_abs_priv hA₀ hmem₀ hsub
      · exact State.exists_lookup_of_mem_abs_priv hA₁ hmem₁ hsub
    · have hfind_l := State.findAbs?_removeAbs_imp_priv (State.findAbs?_removeAbs_imp_priv hfind_old)
      have hroot : Ω_l.lookup (.abs absId idx) = some v₀ := by simp [State.lookup, hfind_l, hget]
      exact ⟨(Hole.abs absId idx).append vh, by rw [State.lookup_append hroot vh, hsub]⟩

theorem immStepRel_clearAbs (Ω_l : State) (absId₀ : AbsId) :
    State.ImmStepRel
      (fun ℓ_l ℓ_r => ℓ_l = ℓ_r ∧ (Ω_l.removeAbs absId₀).containsBorrowShrRes ℓ_r)
      Ω_l (Ω_l.removeAbs absId₀) := by
  refine State.ImmStepRel.of_var_eq_and_loanShr Ω_l _ (fun _ => rfl) ?_
  intro h_r ℓ w hloan_r
  rcases State.decompose_lookup hloan_r with ⟨id, v₀, vh, rfl, hid, hsub⟩ | ⟨absId, idx, A', v₀, vh, rfl, hfind, hget, hsub⟩
  · have hroot : Ω_l.lookup (.id id) = some v₀ := hid
    exact ⟨(Hole.id id).append vh, by rw [State.lookup_append hroot vh, hsub]⟩
  · have hfind_old := State.findAbs?_removeAbs_imp_priv hfind
    have hroot : Ω_l.lookup (.abs absId idx) = some v₀ := by simp [State.lookup, hfind_old, hget]
    exact ⟨(Hole.abs absId idx).append vh, by rw [State.lookup_append hroot vh, hsub]⟩

theorem immStepRel_freshMutLoan {Ω_l Ω₁ : State} {h₀ : Hole} {v : Val} {ℓ : Loan} {τ : Ty} {u : Unnamed}
    (hlook : Ω_l.lookup h₀ = some v) (hfreshLoan : Ω_l.FreshLoan ℓ)
    (hupd : Ω_l.update h₀ (.loanMut ℓ τ) = some Ω₁) (hsize : v.sizeof = τ.sizeof) :
    State.ImmStepRel (fun ℓ_l ℓ_r => ℓ_l = ℓ_r ∧ ℓ_l ≠ ℓ) Ω_l (Ω₁.set (.unnamed u) (.borrowMut ℓ v)) := by
  have hΩ_R : ∀ ℓ', Ω_l.containsBorrowShrRes ℓ' → ℓ' = ℓ' ∧ ℓ' ≠ ℓ :=
    fun _ hcon => ⟨rfl, State.FreshLoan.ne_of_containsBorrowShrRes hfreshLoan hcon⟩
  refine ⟨?_, ?_⟩
  · intro x v_r hx_r
    rw [State.set_ne Ω₁ (.borrowMut ℓ v) (fun h => Ident.noConfusion h)] at hx_r
    exact State.var_immValRel_of_update hΩ_R hlook hupd (.loanMut ℓ τ v hsize) x v_r hx_r
  · intro ℓ_l ℓ_r h_loan_r w_r ⟨hEq, _⟩ hloan_r
    subst hEq
    by_cases hr : h_loan_r.root = .id (.unnamed u)
    · obtain ⟨vh, heq⟩ := Hole.exists_root_append h_loan_r
      rw [hr, Hole.ofRoot] at heq
      rw [heq] at hloan_r
      have hroot_u : (Ω₁.set (.unnamed u) (.borrowMut ℓ v)).lookup (.id (.unnamed u)) =
          some (.borrowMut ℓ v) := State.set_self Ω₁ (.unnamed u) (.borrowMut ℓ v)
      rw [State.lookup_append hroot_u vh] at hloan_r
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · simp [Val.lookup] at hloan_r
      · rw [Val.lookup_prepend] at hloan_r
        cases δ₀ <;> simp [Val.lookup] at hloan_r
        have hloan_l : Ω_l.lookup (h₀.append vh') = some (.loanShr ℓ_l w_r) := by
          rw [State.lookup_append hlook vh', hloan_r]
        exact ⟨h₀.append vh', w_r, hloan_l, Val.ImmValRel.refl_of_borrowShr fun ℓ' hc =>
          hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hloan_l (by simpa [Val.containsBorrowShrRes] using hc))⟩
    · rw [State.lookup_set_ne_root Ω₁ (.borrowMut ℓ v) hr] at hloan_r
      obtain ⟨w_l, hloan_l, hw⟩ := State.loanShr_immValRel_of_update_atomic
        (R := fun ℓ_l ℓ_r => ℓ_l = ℓ_r ∧ ℓ_l ≠ ℓ)
        hΩ_R hlook hupd (Val.isAtomic_loanMut ℓ) (.loanMut ℓ τ v hsize) hloan_r
      exact ⟨h_loan_r, w_l, hloan_l, hw⟩

theorem immStepRel_freshSharedLoan {Ω_l Ω_r : State} {h₀ : Hole} {v : Val} {ℓ₀ : Loan}
    (hlook : Ω_l.lookup h₀ = some v) (hfreshLoan : Ω_l.FreshLoan ℓ₀)
    (hupd : Ω_l.update h₀ (.loanShr ℓ₀ v) = some Ω_r) :
    State.ImmStepRel (fun ℓ_l ℓ_r => ℓ_l = ℓ_r ∧ ℓ_l ≠ ℓ₀) Ω_l Ω_r := by
  have hΩ_R : ∀ ℓ', Ω_l.containsBorrowShrRes ℓ' → ℓ' = ℓ' ∧ ℓ' ≠ ℓ₀ :=
    fun _ hcon => ⟨rfl, State.FreshLoan.ne_of_containsBorrowShrRes hfreshLoan hcon⟩
  have hv_rel : Val.ImmValRel (fun ℓ_l ℓ_r => ℓ_l = ℓ_r ∧ ℓ_l ≠ ℓ₀) v (.loanShr ℓ₀ v) :=
    .loanShr_r (Val.ImmValRel.refl_of_borrowShr fun ℓ' hc =>
      hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hlook hc))
  refine ⟨State.var_immValRel_of_update hΩ_R hlook hupd hv_rel, ?_⟩
  intro ℓ_l ℓ_r h_loan_r w_r ⟨hEq, hne⟩ hloan_r
  subst hEq
  by_cases hp : h₀.IsPrefixOf h_loan_r
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    have hlook_r := State.lookup_of_update hupd
    rw [State.lookup_append hlook_r vh] at hloan_r
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hloan_r
      exact False.elim (hne hloan_r.1.symm)
    · rw [Val.lookup_prepend] at hloan_r
      cases δ₀ <;> simp [Val.lookup] at hloan_r
      have hloan_l : Ω_l.lookup (h₀.append vh') = some (.loanShr ℓ_l w_r) := by
        rw [State.lookup_append hlook vh', hloan_r]
      exact ⟨h₀.append vh', w_r, hloan_l, Val.ImmValRel.refl_of_borrowShr fun ℓ' hc =>
        hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hloan_l (by simpa [Val.containsBorrowShrRes] using hc))⟩
  · by_cases hp' : h_loan_r.IsPrefixOf h₀
    · obtain ⟨vh, w₀, _, hloan_l, hsub, hw_upd⟩ :=
        State.loanShr_strict_prefix_update_inv hp hp' hlook hupd hloan_r
      refine ⟨h_loan_r, w₀, hloan_l, Val.ImmValRel.of_val_update ?_ hsub hw_upd hv_rel⟩
      intro ℓ' hc
      exact hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hloan_l
        (by simpa [Val.containsBorrowShrRes] using hc))
    · have hdisj : h₀.Disjoint h_loan_r := ⟨hp, hp'⟩
      rw [State.lookup_of_update_disjoint hdisj hupd] at hloan_r
      refine ⟨h_loan_r, w_r, hloan_r, Val.ImmValRel.refl_of_borrowShr fun ℓ' hc => ?_⟩
      exact hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hloan_r
        (by simpa [Val.containsBorrowShrRes] using hc))

theorem immStepRel_reborrowMutBorrow {Ω_l Ω₁ : State} {h₀ : Hole} {ℓ₀ ℓ₁ : Loan} {v : Val} {τ : Ty} {u : Unnamed}
    (hlook : Ω_l.lookup h₀ = some (.borrowMut ℓ₀ v)) (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hupd : Ω_l.update h₀ (.borrowMut ℓ₁ v) = some Ω₁) :
    State.ImmStepRel (fun ℓ_l ℓ_r => ℓ_l = ℓ_r ∧ ℓ_l ≠ ℓ₁) Ω_l
      (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) := by
  have hΩ_R : ∀ ℓ', Ω_l.containsBorrowShrRes ℓ' → ℓ' = ℓ' ∧ ℓ' ≠ ℓ₁ :=
    fun _ hcon => ⟨rfl, State.FreshLoan.ne_of_containsBorrowShrRes hfreshLoan hcon⟩
  have hv_rel : Val.ImmValRel (fun ℓ_l ℓ_r => ℓ_l = ℓ_r ∧ ℓ_l ≠ ℓ₁) (.borrowMut ℓ₀ v) (.borrowMut ℓ₁ v) :=
    .borrowMut (Val.ImmValRel.refl_of_borrowShr fun ℓ' hc =>
      hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hlook (by simpa [Val.containsBorrowShrRes] using hc)))
  refine ⟨?_, ?_⟩
  · intro x v_r hx_r
    rw [State.set_ne Ω₁ (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)) (fun h => Ident.noConfusion h)] at hx_r
    exact State.var_immValRel_of_update hΩ_R hlook hupd hv_rel x v_r hx_r
  · intro ℓ_l ℓ_r h_loan_r w_r ⟨hEq, _⟩ hloan_r
    subst hEq
    by_cases hr : h_loan_r.root = .id (.unnamed u)
    · obtain ⟨vh, heq⟩ := Hole.exists_root_append h_loan_r
      rw [hr, Hole.ofRoot] at heq
      rw [heq] at hloan_r
      have hroot_u : (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).lookup (.id (.unnamed u)) =
          some (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)) := State.set_self _ _ _
      rw [State.lookup_append hroot_u vh] at hloan_r
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · simp [Val.lookup] at hloan_r
      · rw [Val.lookup_prepend] at hloan_r
        cases δ₀ <;> simp [Val.lookup] at hloan_r
        obtain ⟨_, hEq'⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_loanMut ℓ₁) hloan_r
        cases hEq'
    · rw [State.lookup_set_ne_root Ω₁ _ hr] at hloan_r
      by_cases hp : h₀.IsPrefixOf h_loan_r
      · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
        have hlook₁ := State.lookup_of_update hupd
        rw [State.lookup_append hlook₁ vh] at hloan_r
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
        · simp [Val.lookup] at hloan_r
        · rw [Val.lookup_prepend] at hloan_r
          cases δ₀ <;> simp [Val.lookup] at hloan_r
          have hstep_l : Ω_l.lookup (h₀.step .borrowMut) = some v := by simp [State.lookup, hlook]
          have hloan_l : Ω_l.lookup ((h₀.step .borrowMut).append vh') = some (.loanShr ℓ_l w_r) := by
            rw [State.lookup_append hstep_l vh', hloan_r]
          exact ⟨(h₀.step .borrowMut).append vh', w_r, hloan_l, Val.ImmValRel.refl_of_borrowShr fun ℓ' hc =>
            hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hloan_l (by simpa [Val.containsBorrowShrRes] using hc))⟩
      · by_cases hp' : h_loan_r.IsPrefixOf h₀
        · obtain ⟨vh, w₀, _, hloan_l, hsub, hw_upd⟩ :=
            State.loanShr_strict_prefix_update_inv hp hp' hlook hupd hloan_r
          refine ⟨h_loan_r, w₀, hloan_l, Val.ImmValRel.of_val_update ?_ hsub hw_upd hv_rel⟩
          intro ℓ' hc
          exact hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hloan_l
            (by simpa [Val.containsBorrowShrRes] using hc))
        · have hdisj : h₀.Disjoint h_loan_r := ⟨hp, hp'⟩
          rw [State.lookup_of_update_disjoint hdisj hupd] at hloan_r
          refine ⟨h_loan_r, w_r, hloan_r, Val.ImmValRel.refl_of_borrowShr fun ℓ' hc => ?_⟩
          exact hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hloan_r
            (by simpa [Val.containsBorrowShrRes] using hc))

theorem immStepRel_freshSharedBorrow (Ω_l : State) (ℓ : Loan) (τ : Ty) (u : Unnamed) :
    State.ImmStepRel
      (fun ℓ_l ℓ_r => ℓ_l = ℓ_r ∧ (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)).containsBorrowShrRes ℓ_r)
      Ω_l (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)) := by
  refine State.ImmStepRel.of_var_eq_and_loanShr Ω_l _
    (fun x => State.set_ne Ω_l (.borrowShr ℓ τ) (fun h => Ident.noConfusion h)) ?_
  intro h_r ℓ' w hloan_r
  by_cases hr : h_r.root = .id (.unnamed u)
  · obtain ⟨vh, heq⟩ := Hole.exists_root_append h_r
    rw [hr, Hole.ofRoot] at heq
    rw [heq] at hloan_r
    have hroot_u : (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)).lookup (.id (.unnamed u)) =
        some (.borrowShr ℓ τ) := State.set_self _ _ _
    rw [State.lookup_append hroot_u vh] at hloan_r
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ) hloan_r
    cases hEq
  · rw [State.lookup_set_ne_root Ω_l (.borrowShr ℓ τ) hr] at hloan_r
    exact ⟨h_r, hloan_r⟩

theorem immStepRel_reborrowSharedLoan {Ω_l Ω₁ Ω₂ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan}
    {v v_keep v_fresh : Val} {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃) :
    State.ImmStepRel
      (ReborrowLoanRel ℓ₀ ℓ₁ splits)
      Ω_l (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) := by
  let R : Loan → Loan → Prop := ReborrowLoanRel ℓ₀ ℓ₁ splits
  have hℓ₀_ne : ℓ₀ ≠ ℓ₁ := by
    intro heq; subst heq
    exact hfreshLoan (State.containsLoan_of_lookup_any hlook (by simp [Val.containsLoan]))
  have hℓ₀_not_splits : ∀ p ∈ splits, ℓ₀ ≠ p.2 := by
    intro p hp heq; subst heq
    exact (hfreshSplits p hp) (State.containsLoan_of_lookup_any hlook (by simp [Val.containsLoan]))
  have himp : ∀ ℓ_l, R ℓ_l ℓ₀ → R ℓ_l ℓ₁ := by
    intro ℓ_l ⟨hne, hsplits, hcases⟩
    rcases hcases with ⟨hbad, _⟩ | ⟨p, hp, _, heq⟩ | ⟨_, _, heq⟩
    · exact False.elim (hℓ₀_ne hbad)
    · exact False.elim (hℓ₀_not_splits p hp heq)
    · exact ⟨hne, hsplits, Or.inl ⟨rfl, heq⟩⟩
  have himp_splits : ∀ p ∈ splits, ∀ ℓ_l, R ℓ_l p.1 → R ℓ_l p.2 := by
    intro p hp ℓ_l ⟨hne, hsplits, hcases⟩
    have hp1_in_Ω : Ω_l.containsLoan p.1 := by
      have hp1_in_v := (Val.mem_allLoansShr_iff.mp (hpart.fst_mem_allLoansShr hp))
      have hp1_loan : (.loanShr ℓ₀ v : Val).containsLoan p.1 := by
        simp [Val.containsLoan, Val.containsLoan_of_containsLoanShr hp1_in_v]
      exact State.containsLoan_of_lookup_any hlook hp1_loan
    have hp1_ne_ℓ₁ : p.1 ≠ ℓ₁ := fun heq => hfreshLoan (heq ▸ hp1_in_Ω)
    have hp1_not_splits : ∀ q ∈ splits, p.1 ≠ q.2 := fun q hq heq => (hfreshSplits q hq) (heq ▸ hp1_in_Ω)
    rcases hcases with ⟨hbad, _⟩ | ⟨q, hq, _, heq⟩ | ⟨_, _, heq⟩
    · exact False.elim (hp1_ne_ℓ₁ hbad)
    · exact False.elim (hp1_not_splits q hq heq)
    · exact ⟨hne, hsplits, Or.inr (Or.inl ⟨p, hp, heq, rfl⟩)⟩
  have hΩ_R : ∀ ℓ', Ω_l.containsBorrowShrRes ℓ' → R ℓ' ℓ' := by
    intro ℓ' hcon
    have hne := State.FreshLoan.ne_of_containsBorrowShrRes hfreshLoan hcon
    have hnot_splits : ∀ p ∈ splits, ℓ' ≠ p.2 := fun p hp =>
      State.FreshLoan.ne_of_containsBorrowShrRes (hfreshSplits p hp) hcon
    exact ⟨hne, hnot_splits, Or.inr (Or.inr ⟨hne, hnot_splits, rfl⟩)⟩
  have hv_R : ∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → R ℓ' ℓ' :=
    fun ℓ' hc => hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hlook
      (by simpa [Val.containsBorrowShrRes] using hc))
  have hloan_upd_rel : Val.ImmValRel R (.loanShr ℓ₀ v) (.loanShr ℓ₁ v_fresh) :=
    .loanShr_l (.loanShr_r (hpart.immValRel_fresh hv_R))
  have hvar₁ := State.var_immValRel_of_update hΩ_R hlook hupd hloan_upd_rel
  obtain ⟨hrew_var, hrew_loan⟩ := hrew.immStep_preserve (R := R) himp
  obtain ⟨hrewSplits_var, hrewSplits_loan⟩ := hrewSplits.immStep_preserve (R := R) himp_splits
  have hstep_l : Ω_l.lookup (h_loan.step .loanShr) = some v := by
    simp [State.lookup, hlook]
  refine ⟨?_, ?_⟩
  · intro x v_r hx_r
    obtain ⟨v₂, hx₂, htrans_splits⟩ := hrewSplits_var x v_r hx_r
    obtain ⟨v₁, hx₁, htrans_rew⟩ := hrew_var x v₂ hx₂
    obtain ⟨v_l, hx_l, hv_l⟩ := hvar₁ x v₁ hx₁
    exact ⟨v_l, hx_l, htrans_splits v_l (htrans_rew v_l hv_l)⟩
  · intro ℓ_l ℓ_r h_loan_r w_r hR hloan_r
    have hcheck_Ω₃ : ∀ {h_r : Hole}, Ω₃.lookup h_r = some (.loanShr ℓ_r w_r) →
        ∃ h_loan_l w_l, Ω_l.lookup h_loan_l = some (.loanShr ℓ_l w_l) ∧ Val.ImmValRel R w_l w_r := by
      intro h_r hloan₃
      obtain ⟨w₂, hloan₂, htrans_splits⟩ := hrewSplits_loan hloan₃
      obtain ⟨w₁, hloan₁, htrans_rew⟩ := hrew_loan hloan₂
      have htrans := fun w_l hw => htrans_splits w_l (htrans_rew w_l hw)
      by_cases hp : h_loan.IsPrefixOf h_r
      · obtain ⟨vh_p, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
        have hlook₁ := State.lookup_of_update hupd
        rw [State.lookup_append hlook₁ vh_p] at hloan₁
        rcases Hole.ValHole.cases_head vh_p with rfl | ⟨δ₀, vh', rfl⟩
        · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hloan₁
          rcases hloan₁ with ⟨hℓ₁_eq, hw₁_eq⟩
          subst hℓ₁_eq hw₁_eq
          have hℓ_eq : ℓ_l = ℓ₀ := by
            rcases hR.2.2 with ⟨_, heq⟩ | ⟨p, hp, _, heq⟩ | ⟨hbad, _, _⟩
            · exact heq
            · exact False.elim (hneSplits p hp heq.symm)
            · exact False.elim (hbad rfl)
          subst hℓ_eq
          exact ⟨h_loan, v, hlook, htrans v (hpart.immValRel_fresh hv_R)⟩
        · rw [Val.lookup_prepend] at hloan₁
          cases δ₀ <;> simp [Val.lookup] at hloan₁
          obtain ⟨ℓ_l', vh_l, w_l, hrel, hlook_vl, hw_rel⟩ := hpart.exists_lookup_loanShr_fresh hv_R hloan₁
          have hloan_l : Ω_l.lookup ((h_loan.step .loanShr).append vh_l) = some (.loanShr ℓ_l' w_l) := by
            rw [State.lookup_append hstep_l vh_l, hlook_vl]
          have hnot_fresh : ℓ_l' ≠ ℓ₁ := fun heq => hfreshLoan
            (heq ▸ State.containsLoan_of_lookup_any hloan_l (by simp [Val.containsLoan]))
          have hnot_splits : ∀ p ∈ splits, ℓ_l' ≠ p.2 := fun p hp heq => (hfreshSplits p hp)
            (heq ▸ State.containsLoan_of_lookup_any hloan_l (by simp [Val.containsLoan]))
          have hℓ_eq := ReborrowLoanRel.eq_of_step hnodupSplits hneSplits hrel hnot_fresh hnot_splits hR
          subst hℓ_eq
          exact ⟨_, w_l, hloan_l, htrans w_l hw_rel⟩
      · by_cases hp' : h_r.IsPrefixOf h_loan
        · obtain ⟨vh_s, w₀, _, hloan_l, hsub_s, hw_upd⟩ :=
            State.loanShr_strict_prefix_update_inv hp hp' hlook hupd hloan₁
          have hnot_fresh : ℓ_r ≠ ℓ₁ := fun heq => hfreshLoan
            (heq ▸ State.containsLoan_of_lookup_any hloan_l (by simp [Val.containsLoan]))
          have hnot_splits : ∀ p ∈ splits, ℓ_r ≠ p.2 := fun p hp heq => (hfreshSplits p hp)
            (heq ▸ State.containsLoan_of_lookup_any hloan_l (by simp [Val.containsLoan]))
          have hℓ_eq := ReborrowLoanRel.eq_of_step hnodupSplits hneSplits (Or.inl rfl) hnot_fresh hnot_splits hR
          subst hℓ_eq
          refine ⟨_, w₀, hloan_l, htrans w₀ (Val.ImmValRel.of_val_update ?_ hsub_s hw_upd hloan_upd_rel)⟩
          intro ℓ' hc
          exact hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hloan_l
            (by simpa [Val.containsBorrowShrRes] using hc))
        · have hdisj : h_loan.Disjoint h_r := ⟨hp, hp'⟩
          rw [State.lookup_of_update_disjoint hdisj hupd] at hloan₁
          have hnot_fresh : ℓ_r ≠ ℓ₁ := fun heq => hfreshLoan
            (heq ▸ State.containsLoan_of_lookup_any hloan₁ (by simp [Val.containsLoan]))
          have hnot_splits : ∀ p ∈ splits, ℓ_r ≠ p.2 := fun p hp heq => (hfreshSplits p hp)
            (heq ▸ State.containsLoan_of_lookup_any hloan₁ (by simp [Val.containsLoan]))
          have hℓ_eq := ReborrowLoanRel.eq_of_step hnodupSplits hneSplits (Or.inl rfl) hnot_fresh hnot_splits hR
          subst hℓ_eq
          refine ⟨_, w₁, hloan₁, htrans w₁ (Val.ImmValRel.refl_of_borrowShr fun ℓ' hc => ?_)⟩
          exact hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hloan₁
            (by simpa [Val.containsBorrowShrRes] using hc))
    rcases State.decompose_lookup hloan_r with ⟨id, v₀, vh, rfl, hid, hsub⟩ | ⟨aId, idx, A', v₀, vh, rfl, hfind, hget, hsub⟩
    · have hroot : Ω₃.lookup (.id id) = some v₀ := hid
      exact hcheck_Ω₃ (by rw [State.lookup_append hroot vh, hsub])
    · rcases State.findAbs?_pushAbs_eq_or_old hfind with rfl | hfind_old
      · have hmem : v₀ ∈ ([.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] : List Val) := List.mem_of_getElem? hget
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
        rcases hmem with rfl | rfl
        · obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ₁) hsub
          cases hEq
        · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
          · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hsub
            rcases hsub with ⟨rfl, rfl⟩
            have hℓ_eq : ℓ_l = ℓ₀ := by
              rcases hR.2.2 with ⟨hbad, _⟩ | ⟨p, hp, _, heq⟩ | ⟨_, _, heq⟩
              · exact False.elim (hℓ₀_ne hbad)
              · exact False.elim (hℓ₀_not_splits p hp heq)
              · exact heq
            subst hℓ_eq
            exact ⟨h_loan, v, hlook, hpart.immValRel_keep hv_R⟩
          · rw [Val.lookup_prepend] at hsub
            cases δ₀ <;> simp [Val.lookup] at hsub
            obtain ⟨ℓ_l', vh_l, w_l, hrel, hlook_vl, hw_rel⟩ := hpart.exists_lookup_loanShr_keep hv_R hsub
            have hloan_l : Ω_l.lookup ((h_loan.step .loanShr).append vh_l) = some (.loanShr ℓ_l' w_l) := by
              rw [State.lookup_append hstep_l vh_l, hlook_vl]
            have hnot_fresh : ℓ_l' ≠ ℓ₁ := fun heq => hfreshLoan
              (heq ▸ State.containsLoan_of_lookup_any hloan_l (by simp [Val.containsLoan]))
            have hnot_splits : ∀ p ∈ splits, ℓ_l' ≠ p.2 := fun p hp heq => (hfreshSplits p hp)
              (heq ▸ State.containsLoan_of_lookup_any hloan_l (by simp [Val.containsLoan]))
            have hℓ_eq := ReborrowLoanRel.eq_of_step hnodupSplits hneSplits hrel hnot_fresh hnot_splits hR
            subst hℓ_eq
            exact ⟨_, w_l, hloan_l, hw_rel⟩
      · have hroot : Ω₃.lookup (.abs aId idx) = some v₀ := by simp [State.lookup, hfind_old, hget]
        exact hcheck_Ω₃ (by rw [State.lookup_append hroot vh, hsub])

theorem immStepRel_reborrowSharedLoan_refl {Ω_l Ω₁ : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan}
    {v v_keep v_fresh : Val} {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hsplits : splits = [] := by rfl) :
    State.ImmStepRel
      (fun ℓ_l ℓ_r => ℓ_l = ℓ_r ∧ ℓ_l ≠ ℓ₁)
      Ω_l (Ω₁.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) := by
  let R₀ : Loan → Loan → Prop := fun ℓ_l ℓ_r => ℓ_l = ℓ_r ∧ ℓ_l ≠ ℓ₁
  have hΩ_R : ∀ ℓ', Ω_l.containsBorrowShrRes ℓ' → R₀ ℓ' ℓ' :=
    fun _ hcon => ⟨rfl, State.FreshLoan.ne_of_containsBorrowShrRes hfreshLoan hcon⟩
  have hv_R : ∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → R₀ ℓ' ℓ' :=
    fun ℓ' hc => hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hlook
      (by simpa [Val.containsBorrowShrRes] using hc))
  have hloan_upd_rel : Val.ImmValRel R₀ (.loanShr ℓ₀ v) (.loanShr ℓ₁ v_fresh) :=
    .loanShr_l (.loanShr_r (hpart.immValRel_fresh hv_R))
  have hstep_l : Ω_l.lookup (h_loan.step .loanShr) = some v := by
    simp [State.lookup, hlook]
  refine ⟨fun x => by rw [State.pushAbs_apply]; exact State.var_immValRel_of_update hΩ_R hlook hupd hloan_upd_rel x, ?_⟩
  intro ℓ_l ℓ_r h_loan_r w_r ⟨hEq, hne₁⟩ hloan_r
  subst hEq
  have hcheck_Ω₁ : ∀ {h_r : Hole}, Ω₁.lookup h_r = some (.loanShr ℓ_l w_r) →
      ∃ h_loan_l w_l, Ω_l.lookup h_loan_l = some (.loanShr ℓ_l w_l) ∧ Val.ImmValRel R₀ w_l w_r := by
    intro h_r hloan₁
    by_cases hp : h_loan.IsPrefixOf h_r
    · obtain ⟨vh_p, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      have hlook₁ := State.lookup_of_update hupd
      rw [State.lookup_append hlook₁ vh_p] at hloan₁
      rcases Hole.ValHole.cases_head vh_p with rfl | ⟨δ₀, vh', rfl⟩
      · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hloan₁
        exact False.elim (hne₁ hloan₁.1.symm)
      · rw [Val.lookup_prepend] at hloan₁
        cases δ₀ <;> simp [Val.lookup] at hloan₁
        obtain ⟨ℓ_l', vh_l, w_l, hrel, hlook_vl, hw_rel⟩ := hpart.exists_lookup_loanShr_fresh hv_R hloan₁
        rcases hrel with rfl | hbad
        · exact ⟨(h_loan.step .loanShr).append vh_l, w_l,
            by rw [State.lookup_append hstep_l vh_l, hlook_vl], hw_rel⟩
        · subst hsplits; cases hbad
    · by_cases hp' : h_r.IsPrefixOf h_loan
      · obtain ⟨vh_s, w₀, _, hloan_l, hsub_s, hw_upd⟩ :=
          State.loanShr_strict_prefix_update_inv hp hp' hlook hupd hloan₁
        refine ⟨h_r, w₀, hloan_l, Val.ImmValRel.of_val_update ?_ hsub_s hw_upd hloan_upd_rel⟩
        intro ℓ' hc
        exact hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hloan_l
          (by simpa [Val.containsBorrowShrRes] using hc))
      · have hdisj : h_loan.Disjoint h_r := ⟨hp, hp'⟩
        rw [State.lookup_of_update_disjoint hdisj hupd] at hloan₁
        refine ⟨h_r, w_r, hloan₁, Val.ImmValRel.refl_of_borrowShr fun ℓ' hc => ?_⟩
        exact hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hloan₁
          (by simpa [Val.containsBorrowShrRes] using hc))
  rcases State.decompose_lookup hloan_r with ⟨id, v₀, vh, rfl, hid, hsub⟩ | ⟨aId, idx, A', v₀, vh, rfl, hfind, hget, hsub⟩
  · have hroot : Ω₁.lookup (.id id) = some v₀ := hid
    exact hcheck_Ω₁ (by rw [State.lookup_append hroot vh, hsub])
  · rcases State.findAbs?_pushAbs_eq_or_old hfind with rfl | hfind_old
    · have hmem : v₀ ∈ ([.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] : List Val) := List.mem_of_getElem? hget
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
      rcases hmem with rfl | rfl
      · obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ₁) hsub
        cases hEq
      · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
        · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hsub
          rcases hsub with ⟨rfl, rfl⟩
          exact ⟨h_loan, v, hlook, hpart.immValRel_keep hv_R⟩
        · rw [Val.lookup_prepend] at hsub
          cases δ₀ <;> simp [Val.lookup] at hsub
          obtain ⟨ℓ_l', vh_l, w_l, hrel, hlook_vl, hw_rel⟩ := hpart.exists_lookup_loanShr_keep hv_R hsub
          rcases hrel with rfl | hbad
          · exact ⟨(h_loan.step .loanShr).append vh_l, w_l,
              by rw [State.lookup_append hstep_l vh_l, hlook_vl], hw_rel⟩
          · subst hsplits; cases hbad
    · have hroot : Ω₁.lookup (.abs aId idx) = some v₀ := by simp [State.lookup, hfind_old, hget]
      exact hcheck_Ω₁ (by rw [State.lookup_append hroot vh, hsub])

theorem immStepRel_absEndSharedLoan {Ω_l Ω_r : State} {h₀ : Hole} {ℓ : Loan} {v : Val}
    (hinAbs : h₀.insideAbs = Bool.true)
    (hlook : Ω_l.lookup h₀ = some (.loanShr ℓ v))
    (hnoBor : ¬ Ω_l.containsBorrowShrRes ℓ)
    (hupd : Ω_l.update h₀ v = some Ω_r) :
    State.ImmStepRel (fun ℓ_l ℓ_r => ℓ_l = ℓ_r ∧ ℓ_l ≠ ℓ) Ω_l Ω_r := by
  have hΩ_R : ∀ ℓ', Ω_l.containsBorrowShrRes ℓ' → ℓ' = ℓ' ∧ ℓ' ≠ ℓ :=
    fun _ hcon => ⟨rfl, fun heq => hnoBor (heq ▸ hcon)⟩
  refine ⟨?_, ?_⟩
  · intro x v_r hx_r
    have hne : h₀.root ≠ .id (.var x) := by
      intro hr; rw [Hole.insideAbs_eq_false_of_root_id hr] at hinAbs; cases hinAbs
    rw [State.update_apply_ne_root hupd hne] at hx_r
    exact ⟨v_r, hx_r, Val.ImmValRel.refl_of_borrowShr fun ℓ' hc =>
      hΩ_R ℓ' (Or.inl ⟨.var x, v_r, hx_r, hc⟩)⟩
  · intro ℓ_l ℓ_r h_loan_r w_r ⟨hEq, _⟩ hloan_r
    subst hEq
    by_cases hp : h₀.IsPrefixOf h_loan_r
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      have hlook_r := State.lookup_of_update hupd
      rw [State.lookup_append hlook_r vh] at hloan_r
      have hstep_l : Ω_l.lookup (h₀.step .loanShr) = some v := by simp [State.lookup, hlook]
      have hloan_l : Ω_l.lookup ((h₀.step .loanShr).append vh) = some (.loanShr ℓ_l w_r) := by
        rw [State.lookup_append hstep_l vh, hloan_r]
      exact ⟨(h₀.step .loanShr).append vh, w_r, hloan_l, Val.ImmValRel.refl_of_borrowShr fun ℓ' hc =>
        hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hloan_l (by simpa [Val.containsBorrowShrRes] using hc))⟩
    · by_cases hp' : h_loan_r.IsPrefixOf h₀
      · obtain ⟨vh, w₀, _, hloan_l, hsub, hw_upd⟩ :=
          State.loanShr_strict_prefix_update_inv hp hp' hlook hupd hloan_r
        have hv_rel : Val.ImmValRel (fun ℓ_l ℓ_r => ℓ_l = ℓ_r ∧ ℓ_l ≠ ℓ) (.loanShr ℓ v) v :=
          .loanShr_l (Val.ImmValRel.refl_of_borrowShr fun ℓ' hc =>
            hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hlook (by simpa [Val.containsBorrowShrRes] using hc)))
        refine ⟨h_loan_r, w₀, hloan_l, Val.ImmValRel.of_val_update ?_ hsub hw_upd hv_rel⟩
        intro ℓ' hc
        exact hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hloan_l
          (by simpa [Val.containsBorrowShrRes] using hc))
      · have hdisj : h₀.Disjoint h_loan_r := ⟨hp, hp'⟩
        rw [State.lookup_of_update_disjoint hdisj hupd] at hloan_r
        refine ⟨h_loan_r, w_r, hloan_r, Val.ImmValRel.refl_of_borrowShr fun ℓ' hc => ?_⟩
        exact hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hloan_r
          (by simpa [Val.containsBorrowShrRes] using hc))

theorem immStepRel_absEndDupSharedBorrow {Ω_l : State} {A : RegionAbs} {ℓ : Loan} {τ₁ τ₂ : Ty} {pre suf : List Val}
    (hA : Ω_l.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ [.borrowShr ℓ τ₁, .borrowShr ℓ τ₂] ++ suf) :
    State.ImmStepRel
      (fun ℓ_l ℓ_r => ℓ_l = ℓ_r ∧ (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)).containsBorrowShrRes ℓ_r)
      Ω_l (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)) := by
  refine State.ImmStepRel.of_var_eq_and_loanShr Ω_l _ (fun _ => rfl) ?_
  intro h_r ℓ' w hloan_r
  rcases State.decompose_lookup hloan_r with ⟨id, v₀, vh, rfl, hid, hsub⟩ | ⟨absId, idx, A', v₀, vh, rfl, hfind, hget, hsub⟩
  · have hroot : Ω_l.lookup (.id id) = some v₀ := hid
    exact ⟨(Hole.id id).append vh, by rw [State.lookup_append hroot vh, hsub]⟩
  · by_cases heq : absId = A.absId
    · subst heq
      rw [State.findAbs?_updateAbsVals_self hA] at hfind
      injection hfind with hEq; subst hEq
      have hmem' : v₀ ∈ pre ++ [.borrowShr ℓ τ₁] ++ suf := List.mem_of_getElem? hget
      have hmem : v₀ ∈ A.vals := by
        rw [hvals]
        simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hmem' ⊢
        rcases hmem' with (h | rfl) | h <;> simp [*]
      exact State.exists_lookup_of_mem_abs_priv hA hmem hsub
    · rw [State.findAbs?_updateAbsVals_ne Ω_l heq] at hfind
      have hroot : Ω_l.lookup (.abs absId idx) = some v₀ := by simp [State.lookup, hfind, hget]
      exact ⟨(Hole.abs absId idx).append vh, by rw [State.lookup_append hroot vh, hsub]⟩

theorem immStepRel_reborrowSharedBorrow {Ω_l Ω₁ Ω₂ Ω_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan}
    {v v_keep v_fresh : Val} {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    (hloan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r) :
    State.ImmStepRel
      (ReborrowLoanRel ℓ₀ ℓ₁ splits)
      Ω_l (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }) := by
  let R : Loan → Loan → Prop := ReborrowLoanRel ℓ₀ ℓ₁ splits
  have hℓ₀_ne : ℓ₀ ≠ ℓ₁ := by
    intro heq; subst heq
    exact hfreshLoan (State.containsLoan_of_lookup_any hloan (by simp [Val.containsLoan]))
  have hℓ₀_not_splits : ∀ p ∈ splits, ℓ₀ ≠ p.2 := by
    intro p hp heq; subst heq
    exact (hfreshSplits p hp) (State.containsLoan_of_lookup_any hloan (by simp [Val.containsLoan]))
  have himp : ∀ ℓ_l, R ℓ_l ℓ₀ → R ℓ_l ℓ₁ := by
    intro ℓ_l ⟨hne, hsplits, hcases⟩
    rcases hcases with ⟨hbad, _⟩ | ⟨p, hp, _, heq⟩ | ⟨_, _, heq⟩
    · exact False.elim (hℓ₀_ne hbad)
    · exact False.elim (hℓ₀_not_splits p hp heq)
    · exact ⟨hne, hsplits, Or.inl ⟨rfl, heq⟩⟩
  have himp_splits : ∀ p ∈ splits, ∀ ℓ_l, R ℓ_l p.1 → R ℓ_l p.2 := by
    intro p hp ℓ_l ⟨hne, hsplits, hcases⟩
    have hp1_in_Ω : Ω_l.containsLoan p.1 := by
      have hp1_in_v := (Val.mem_allLoansShr_iff.mp (hpart.fst_mem_allLoansShr hp))
      have hp1_loan : (.loanShr ℓ₀ v : Val).containsLoan p.1 := by
        simp [Val.containsLoan, Val.containsLoan_of_containsLoanShr hp1_in_v]
      exact State.containsLoan_of_lookup_any hloan hp1_loan
    have hp1_ne_ℓ₁ : p.1 ≠ ℓ₁ := fun heq => hfreshLoan (heq ▸ hp1_in_Ω)
    have hp1_not_splits : ∀ q ∈ splits, p.1 ≠ q.2 := fun q hq heq => (hfreshSplits q hq) (heq ▸ hp1_in_Ω)
    rcases hcases with ⟨hbad, _⟩ | ⟨q, hq, _, heq⟩ | ⟨_, _, heq⟩
    · exact False.elim (hp1_ne_ℓ₁ hbad)
    · exact False.elim (hp1_not_splits q hq heq)
    · exact ⟨hne, hsplits, Or.inr (Or.inl ⟨p, hp, heq, rfl⟩)⟩
  have hΩ_R : ∀ ℓ', Ω_l.containsBorrowShrRes ℓ' → R ℓ' ℓ' := by
    intro ℓ' hcon
    have hne := State.FreshLoan.ne_of_containsBorrowShrRes hfreshLoan hcon
    have hnot_splits : ∀ p ∈ splits, ℓ' ≠ p.2 := fun p hp =>
      State.FreshLoan.ne_of_containsBorrowShrRes (hfreshSplits p hp) hcon
    exact ⟨hne, hnot_splits, Or.inr (Or.inr ⟨hne, hnot_splits, rfl⟩)⟩
  have hv_R : ∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → R ℓ' ℓ' :=
    fun ℓ' hc => hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hloan
      (by simpa [Val.containsBorrowShrRes] using hc))
  have hloan_upd_rel : Val.ImmValRel R (.loanShr ℓ₀ v) (.loanShr ℓ₀ v_keep) :=
    .loanShr_l (.loanShr_r (hpart.immValRel_keep hv_R))
  have hvar₁ := State.var_immValRel_of_update hΩ_R hloan hupd hloan_upd_rel
  obtain ⟨hrew_var, hrew_loan⟩ := hrew.immStep_preserve (R := R) himp
  obtain ⟨hrewSplits_var, hrewSplits_loan⟩ := hrewSplits.immStep_preserve (R := R) himp_splits
  have hstep_l : Ω_l.lookup (h_loan.step .loanShr) = some v := by
    simp [State.lookup, hloan]
  refine ⟨?_, ?_⟩
  · intro x v_r hx_r
    obtain ⟨v₂, hx₂, htrans_splits⟩ := hrewSplits_var x v_r hx_r
    obtain ⟨v₁, hx₁, htrans_rew⟩ := hrew_var x v₂ hx₂
    obtain ⟨v_l, hx_l, hv_l⟩ := hvar₁ x v₁ hx₁
    exact ⟨v_l, hx_l, htrans_splits v_l (htrans_rew v_l hv_l)⟩
  · intro ℓ_l ℓ_r h_loan_r w_r hR hloan_r
    have hcheck_Ω_r : ∀ {h_r : Hole}, Ω_r.lookup h_r = some (.loanShr ℓ_r w_r) →
        ∃ h_loan_l w_l, Ω_l.lookup h_loan_l = some (.loanShr ℓ_l w_l) ∧ Val.ImmValRel R w_l w_r := by
      intro h_r hloan_r'
      obtain ⟨w₂, hloan₂, htrans_splits⟩ := hrewSplits_loan hloan_r'
      obtain ⟨w₁, hloan₁, htrans_rew⟩ := hrew_loan hloan₂
      have htrans := fun w_l hw => htrans_splits w_l (htrans_rew w_l hw)
      by_cases hp : h_loan.IsPrefixOf h_r
      · obtain ⟨vh_p, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
        have hlook₁ := State.lookup_of_update hupd
        rw [State.lookup_append hlook₁ vh_p] at hloan₁
        rcases Hole.ValHole.cases_head vh_p with rfl | ⟨δ₀, vh', rfl⟩
        · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hloan₁
          rcases hloan₁ with ⟨hℓ₀_eq, hw₁_eq⟩
          subst hℓ₀_eq hw₁_eq
          have hℓ_eq : ℓ_l = ℓ₀ := by
            rcases hR.2.2 with ⟨hbad, _⟩ | ⟨p, hp, _, heq⟩ | ⟨_, _, heq⟩
            · exact False.elim (hℓ₀_ne hbad)
            · exact False.elim (hℓ₀_not_splits p hp heq)
            · exact heq
          subst hℓ_eq
          exact ⟨h_loan, v, hloan, htrans v (hpart.immValRel_keep hv_R)⟩
        · rw [Val.lookup_prepend] at hloan₁
          cases δ₀ <;> simp [Val.lookup] at hloan₁
          obtain ⟨ℓ_l', vh_l, w_l, hrel, hlook_vl, hw_rel⟩ := hpart.exists_lookup_loanShr_keep hv_R hloan₁
          have hloan_l : Ω_l.lookup ((h_loan.step .loanShr).append vh_l) = some (.loanShr ℓ_l' w_l) := by
            rw [State.lookup_append hstep_l vh_l, hlook_vl]
          have hnot_fresh : ℓ_l' ≠ ℓ₁ := fun heq => hfreshLoan
            (heq ▸ State.containsLoan_of_lookup_any hloan_l (by simp [Val.containsLoan]))
          have hnot_splits : ∀ p ∈ splits, ℓ_l' ≠ p.2 := fun p hp heq => (hfreshSplits p hp)
            (heq ▸ State.containsLoan_of_lookup_any hloan_l (by simp [Val.containsLoan]))
          have hℓ_eq := ReborrowLoanRel.eq_of_step hnodupSplits hneSplits hrel hnot_fresh hnot_splits hR
          subst hℓ_eq
          exact ⟨_, w_l, hloan_l, htrans w_l hw_rel⟩
      · by_cases hp' : h_r.IsPrefixOf h_loan
        · obtain ⟨vh_s, w₀, _, hloan_l, hsub_s, hw_upd⟩ :=
            State.loanShr_strict_prefix_update_inv hp hp' hloan hupd hloan₁
          have hnot_fresh : ℓ_r ≠ ℓ₁ := fun heq => hfreshLoan
            (heq ▸ State.containsLoan_of_lookup_any hloan_l (by simp [Val.containsLoan]))
          have hnot_splits : ∀ p ∈ splits, ℓ_r ≠ p.2 := fun p hp heq => (hfreshSplits p hp)
            (heq ▸ State.containsLoan_of_lookup_any hloan_l (by simp [Val.containsLoan]))
          have hℓ_eq := ReborrowLoanRel.eq_of_step hnodupSplits hneSplits (Or.inl rfl) hnot_fresh hnot_splits hR
          subst hℓ_eq
          refine ⟨_, w₀, hloan_l, htrans w₀ (Val.ImmValRel.of_val_update ?_ hsub_s hw_upd hloan_upd_rel)⟩
          intro ℓ' hc
          exact hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hloan_l
            (by simpa [Val.containsBorrowShrRes] using hc))
        · have hdisj : h_loan.Disjoint h_r := ⟨hp, hp'⟩
          rw [State.lookup_of_update_disjoint hdisj hupd] at hloan₁
          have hnot_fresh : ℓ_r ≠ ℓ₁ := fun heq => hfreshLoan
            (heq ▸ State.containsLoan_of_lookup_any hloan₁ (by simp [Val.containsLoan]))
          have hnot_splits : ∀ p ∈ splits, ℓ_r ≠ p.2 := fun p hp heq => (hfreshSplits p hp)
            (heq ▸ State.containsLoan_of_lookup_any hloan₁ (by simp [Val.containsLoan]))
          have hℓ_eq := ReborrowLoanRel.eq_of_step hnodupSplits hneSplits (Or.inl rfl) hnot_fresh hnot_splits hR
          subst hℓ_eq
          refine ⟨_, w₁, hloan₁, htrans w₁ (Val.ImmValRel.refl_of_borrowShr fun ℓ' hc => ?_)⟩
          exact hΩ_R ℓ' (State.containsBorrowShrRes_of_lookup_any hloan₁
            (by simpa [Val.containsBorrowShrRes] using hc))
    rcases State.decompose_lookup hloan_r with ⟨id, v₀, vh, rfl, hid, hsub⟩ | ⟨aId, idx, A', v₀, vh, rfl, hfind, hget, hsub⟩
    · have hroot : Ω_r.lookup (.id id) = some v₀ := hid
      exact hcheck_Ω_r (by rw [State.lookup_append hroot vh, hsub])
    · rcases State.findAbs?_pushAbs_eq_or_old hfind with rfl | hfind_old
      · have hmem : v₀ ∈ ([.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] : List Val) := List.mem_of_getElem? hget
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
        rcases hmem with rfl | rfl
        · obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ₀) hsub
          cases hEq
        · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
          · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hsub
            rcases hsub with ⟨rfl, rfl⟩
            have hℓ_eq : ℓ_l = ℓ₀ := by
              rcases hR.2.2 with ⟨_, heq⟩ | ⟨p, hp, _, heq⟩ | ⟨hbad, _, _⟩
              · exact heq
              · exact False.elim (hneSplits p hp heq.symm)
              · exact False.elim (hbad rfl)
            subst hℓ_eq
            exact ⟨h_loan, v, hloan, hpart.immValRel_fresh hv_R⟩
          · rw [Val.lookup_prepend] at hsub
            cases δ₀ <;> simp [Val.lookup] at hsub
            obtain ⟨ℓ_l', vh_l, w_l, hrel, hlook_vl, hw_rel⟩ := hpart.exists_lookup_loanShr_fresh hv_R hsub
            have hloan_l : Ω_l.lookup ((h_loan.step .loanShr).append vh_l) = some (.loanShr ℓ_l' w_l) := by
              rw [State.lookup_append hstep_l vh_l, hlook_vl]
            have hnot_fresh : ℓ_l' ≠ ℓ₁ := fun heq => hfreshLoan
              (heq ▸ State.containsLoan_of_lookup_any hloan_l (by simp [Val.containsLoan]))
            have hnot_splits : ∀ p ∈ splits, ℓ_l' ≠ p.2 := fun p hp heq => (hfreshSplits p hp)
              (heq ▸ State.containsLoan_of_lookup_any hloan_l (by simp [Val.containsLoan]))
            have hℓ_eq := ReborrowLoanRel.eq_of_step hnodupSplits hneSplits hrel hnot_fresh hnot_splits hR
            subst hℓ_eq
            exact ⟨_, w_l, hloan_l, hw_rel⟩
      · have hroot : Ω_r.lookup (.abs aId idx) = some v₀ := by simp [State.lookup, hfind_old, hget]
        exact hcheck_Ω_r (by rw [State.lookup_append hroot vh, hsub])


theorem immStepRel_absClearValue {Ω_l : State} {A : RegionAbs} {v : Val} {pre suf : List Val}
    (hA : Ω_l.findAbs? A.absId = some A) (hvals : A.vals = pre ++ [v] ++ suf) :
    State.ImmStepRel
      (fun ℓ_l ℓ_r => ℓ_l = ℓ_r ∧ (Ω_l.updateAbsVals A.absId (pre ++ suf)).containsBorrowShrRes ℓ_r)
      Ω_l (Ω_l.updateAbsVals A.absId (pre ++ suf)) := by
  refine State.ImmStepRel.of_var_eq_and_loanShr Ω_l _ (fun _ => rfl) ?_
  intro h_r ℓ' w hloan_r
  rcases State.decompose_lookup hloan_r with ⟨id, v₀, vh, rfl, hid, hsub⟩ | ⟨absId, idx, A', v₀, vh, rfl, hfind, hget, hsub⟩
  · have hroot : Ω_l.lookup (.id id) = some v₀ := hid
    exact ⟨(Hole.id id).append vh, by rw [State.lookup_append hroot vh, hsub]⟩
  · by_cases heq : absId = A.absId
    · subst heq
      rw [State.findAbs?_updateAbsVals_self hA] at hfind
      injection hfind with hEq; subst hEq
      have hmem' : v₀ ∈ pre ++ suf := List.mem_of_getElem? hget
      have hmem : v₀ ∈ A.vals := by
        rw [hvals]
        simp only [List.mem_append] at hmem' ⊢
        rcases hmem' with h | h <;> simp [h]
      exact State.exists_lookup_of_mem_abs_priv hA hmem hsub
    · rw [State.findAbs?_updateAbsVals_ne Ω_l heq] at hfind
      have hroot : Ω_l.lookup (.abs absId idx) = some v₀ := by simp [State.lookup, hfind, hget]
      exact ⟨(Hole.abs absId idx).append vh, by rw [State.lookup_append hroot vh, hsub]⟩

theorem immStepRel_absDeconstructPair {Ω_l : State} {A : RegionAbs} {a₀ a₁ : Val} {pre suf : List Val}
    (hA : Ω_l.findAbs? A.absId = some A) (hvals : A.vals = pre ++ [.pair a₀ a₁] ++ suf) :
    State.ImmStepRel
      (fun ℓ_l ℓ_r => ℓ_l = ℓ_r ∧ (Ω_l.updateAbsVals A.absId (pre ++ [a₀, a₁] ++ suf)).containsBorrowShrRes ℓ_r)
      Ω_l (Ω_l.updateAbsVals A.absId (pre ++ [a₀, a₁] ++ suf)) := by
  refine State.ImmStepRel.of_var_eq_and_loanShr Ω_l _ (fun _ => rfl) ?_
  intro h_r ℓ' w hloan_r
  rcases State.decompose_lookup hloan_r with ⟨id, v₀, vh, rfl, hid, hsub⟩ | ⟨absId, idx, A', v₀, vh, rfl, hfind, hget, hsub⟩
  · have hroot : Ω_l.lookup (.id id) = some v₀ := hid
    exact ⟨(Hole.id id).append vh, by rw [State.lookup_append hroot vh, hsub]⟩
  · by_cases heq : absId = A.absId
    · subst heq
      rw [State.findAbs?_updateAbsVals_self hA] at hfind
      injection hfind with hEq; subst hEq
      have hmem' : v₀ ∈ pre ++ [a₀, a₁] ++ suf := List.mem_of_getElem? hget
      have hpair_mem : Val.pair a₀ a₁ ∈ A.vals := by rw [hvals]; simp
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hmem'
      rcases hmem' with (hpre | rfl | rfl) | hsuf
      · exact State.exists_lookup_of_mem_abs_priv hA (by rw [hvals]; simp [hpre]) hsub
      · exact State.exists_lookup_of_mem_abs_priv hA hpair_mem
          (vh := Hole.ValHole.prepend .fst vh) (by rw [Val.lookup_prepend]; simpa [Val.lookup] using hsub)
      · exact State.exists_lookup_of_mem_abs_priv hA hpair_mem
          (vh := Hole.ValHole.prepend .snd vh) (by rw [Val.lookup_prepend]; simpa [Val.lookup] using hsub)
      · exact State.exists_lookup_of_mem_abs_priv hA (by rw [hvals]; simp [hsuf]) hsub
    · rw [State.findAbs?_updateAbsVals_ne Ω_l heq] at hfind
      have hroot : Ω_l.lookup (.abs absId idx) = some v₀ := by simp [State.lookup, hfind, hget]
      exact ⟨(Hole.abs absId idx).append vh, by rw [State.lookup_append hroot vh, hsub]⟩

theorem immStepRel_absDeconstructSum {Ω_l : State} {A : RegionAbs} {w_sum v_in : Val} {τ : Ty} {pre suf : List Val}
    (hA : Ω_l.findAbs? A.absId = some A)
    (hw : w_sum = .left v_in τ ∨ w_sum = .right v_in τ)
    (hvals : A.vals = pre ++ [w_sum] ++ suf) :
    State.ImmStepRel
      (fun ℓ_l ℓ_r => ℓ_l = ℓ_r ∧ (Ω_l.updateAbsVals A.absId (pre ++ [v_in] ++ suf)).containsBorrowShrRes ℓ_r)
      Ω_l (Ω_l.updateAbsVals A.absId (pre ++ [v_in] ++ suf)) := by
  refine State.ImmStepRel.of_var_eq_and_loanShr Ω_l _ (fun _ => rfl) ?_
  intro h_r ℓ' w hloan_r
  rcases State.decompose_lookup hloan_r with ⟨id, v₀, vh, rfl, hid, hsub⟩ | ⟨absId, idx, A', v₀, vh, rfl, hfind, hget, hsub⟩
  · have hroot : Ω_l.lookup (.id id) = some v₀ := hid
    exact ⟨(Hole.id id).append vh, by rw [State.lookup_append hroot vh, hsub]⟩
  · by_cases heq : absId = A.absId
    · subst heq
      rw [State.findAbs?_updateAbsVals_self hA] at hfind
      injection hfind with hEq; subst hEq
      have hmem' : v₀ ∈ pre ++ [v_in] ++ suf := List.mem_of_getElem? hget
      have hsum_mem : w_sum ∈ A.vals := by rw [hvals]; simp
      simp only [List.mem_append, List.mem_singleton] at hmem'
      rcases hmem' with (hpre | rfl) | hsuf
      · exact State.exists_lookup_of_mem_abs_priv hA (by rw [hvals]; simp [hpre]) hsub
      · rcases hw with rfl | rfl
        · exact State.exists_lookup_of_mem_abs_priv hA hsum_mem
            (vh := Hole.ValHole.prepend .left vh) (by rw [Val.lookup_prepend]; simpa [Val.lookup] using hsub)
        · exact State.exists_lookup_of_mem_abs_priv hA hsum_mem
            (vh := Hole.ValHole.prepend .right vh) (by rw [Val.lookup_prepend]; simpa [Val.lookup] using hsub)
      · exact State.exists_lookup_of_mem_abs_priv hA (by rw [hvals]; simp [hsuf]) hsub
    · rw [State.findAbs?_updateAbsVals_ne Ω_l heq] at hfind
      have hroot : Ω_l.lookup (.abs absId idx) = some v₀ := by simp [State.lookup, hfind, hget]
      exact ⟨(Hole.abs absId idx).append vh, by rw [State.lookup_append hroot vh, hsub]⟩

theorem immStepRel_anonValue {Ω_l : State} {u : Unnamed} {v : Val}
    (hclear : v.isAnonClearable = Bool.true) :
    State.ImmStepRel
      (fun ℓ_l ℓ_r => ℓ_l = ℓ_r ∧ (Ω_l.set (.unnamed u) v).containsBorrowShrRes ℓ_r)
      Ω_l (Ω_l.set (.unnamed u) v) := by
  refine State.ImmStepRel.of_var_eq_and_loanShr Ω_l _
    (fun x => State.set_ne Ω_l v (fun h => Ident.noConfusion h)) ?_
  intro h_r ℓ' w hloan_r
  by_cases hr : h_r.root = .id (.unnamed u)
  · obtain ⟨vh, heq⟩ := Hole.exists_root_append h_r
    rw [hr, Hole.ofRoot] at heq
    rw [heq] at hloan_r
    have hroot_u : (Ω_l.set (.unnamed u) v).lookup (.id (.unnamed u)) = some v :=
      State.set_self _ _ _
    rw [State.lookup_append hroot_u vh] at hloan_r
    have hcon := Val.containsLoan_of_lookup hloan_r (by simp [Val.containsLoan] : (Val.loanShr ℓ' w).containsLoan ℓ' = Bool.true)
    rw [Val.containsLoan_false_of_isAnonClearable hclear ℓ'] at hcon
    cases hcon
  · rw [State.lookup_set_ne_root Ω_l v hr] at hloan_r
    exact ⟨h_r, hloan_r⟩

theorem immStepRel_absPerm {Ω_l : State} {A : RegionAbs} {vals' : List Val}
    (hA : Ω_l.findAbs? A.absId = some A) (hperm : A.vals.Perm vals') :
    State.ImmStepRel
      (fun ℓ_l ℓ_r => ℓ_l = ℓ_r ∧ (Ω_l.updateAbsVals A.absId vals').containsBorrowShrRes ℓ_r)
      Ω_l (Ω_l.updateAbsVals A.absId vals') := by
  refine State.ImmStepRel.of_var_eq_and_loanShr Ω_l _ (fun _ => rfl) ?_
  intro h_r ℓ' w hloan_r
  rcases State.decompose_lookup hloan_r with ⟨id, v₀, vh, rfl, hid, hsub⟩ | ⟨absId, idx, A', v₀, vh, rfl, hfind, hget, hsub⟩
  · have hroot : Ω_l.lookup (.id id) = some v₀ := hid
    exact ⟨(Hole.id id).append vh, by rw [State.lookup_append hroot vh, hsub]⟩
  · by_cases heq : absId = A.absId
    · subst heq
      rw [State.findAbs?_updateAbsVals_self hA] at hfind
      injection hfind with hEq; subst hEq
      exact State.exists_lookup_of_mem_abs_priv hA (hperm.mem_iff.mpr (List.mem_of_getElem? hget)) hsub
    · rw [State.findAbs?_updateAbsVals_ne Ω_l heq] at hfind
      have hroot : Ω_l.lookup (.abs absId idx) = some v₀ := by simp [State.lookup, hfind, hget]
      exact ⟨(Hole.abs absId idx).append vh, by rw [State.lookup_append hroot vh, hsub]⟩

theorem immStepRel_substLoan {Ω_l : State} {ℓ_new ℓ_old : Loan}
    (hfresh : Ω_l.FreshLoan ℓ_new) :
    State.ImmStepRel
      (fun ℓ_l ℓ_r => Ω_l.containsBorrowShrRes ℓ_l ∧ ℓ_l ≠ ℓ_new ∧ (if ℓ_l == ℓ_old then ℓ_new else ℓ_l) = ℓ_r)
      Ω_l (Ω_l.substLoan ℓ_new ℓ_old) := by
  have hΩ_R : ∀ {h' : Hole} {u : Val}, Ω_l.lookup h' = some u →
      ∀ ℓ, u.containsBorrowShrRes ℓ = Bool.true → Ω_l.containsBorrowShrRes ℓ ∧ ℓ ≠ ℓ_new := by
    intro h' u hlook' ℓ hc
    have hcon := State.containsBorrowShrRes_of_lookup_any hlook' hc
    exact ⟨hcon, State.FreshLoan.ne_of_containsBorrowShrRes hfresh hcon⟩
  refine ⟨?_, ?_⟩
  · intro x v_r hx_r
    simp only [State.substLoan_apply] at hx_r
    cases hx_l : Ω_l (.var x) with
    | none => simp [hx_l] at hx_r
    | some v_l =>
      simp only [hx_l, Option.map_some, Option.some.injEq] at hx_r
      subst hx_r
      exact ⟨v_l, rfl, Val.ImmValRel.substLoan Ω_l ℓ_new ℓ_old (hΩ_R (h' := .id (.var x)) hx_l)⟩
  · intro ℓ_l ℓ_r h_loan_r w_r ⟨_, hne_l, hmap_l⟩ hloan_r
    rw [State.lookup_substLoan_priv] at hloan_r
    cases hloan_l : Ω_l.lookup h_loan_r with
    | none => simp [hloan_l] at hloan_r
    | some u_l =>
      simp only [hloan_l, Option.map_some, Option.some.injEq] at hloan_r
      cases u_l <;> simp [Val.substLoan] at hloan_r
      rename_i ℓ' w_l
      rcases hloan_r with ⟨hmap', rfl⟩
      have hne' : ℓ' ≠ ℓ_new := by
        intro heq; subst heq
        exact hfresh (State.containsLoan_of_lookup_any hloan_l (by simp [Val.containsLoan]))
      have hEq_loan : ℓ' = ℓ_l := by
        split at hmap_l <;> split at hmap'
        · rename_i h₁ h₂
          exact h₂.trans (eq_of_beq h₁).symm
        · exact False.elim (hne' (hmap'.trans hmap_l.symm))
        · exact False.elim (hne_l (hmap_l.trans hmap'.symm))
        · exact hmap'.trans hmap_l.symm
      subst hEq_loan
      exact ⟨h_loan_r, w_l, hloan_l, Val.ImmValRel.substLoan Ω_l ℓ_new ℓ_old fun ℓ'' hc =>
        hΩ_R hloan_l ℓ'' (by simpa [Val.containsBorrowShrRes] using hc)⟩

theorem immStepRel_botCongr {Ω_l Ω_r : State} {h₀ : Hole} {τ₁ τ₂ : Ty}
    (hlook : Ω_l.lookup h₀ = some (.bot τ₁))
    (hupd : Ω_l.update h₀ (.bot τ₂) = some Ω_r)
    (hty : EqUpToRegions τ₁ τ₂) :
    State.ImmStepRel Eq Ω_l Ω_r := by
  have hv_rel : Val.ImmValRel Eq (.bot τ₁) (.bot τ₂) :=
    .bot τ₂ (.bot τ₁) (sizeof_eq_of_eqUpToRegions hty)
  refine ⟨State.var_immValRel_of_update (fun _ _ => rfl) hlook hupd hv_rel, ?_⟩
  intro ℓ_l ℓ_r h_loan_r w_r hEq hloan_r
  subst hEq
  obtain ⟨w_l, hloan_l, hw⟩ := State.loanShr_immValRel_of_update_atomic
    (fun _ _ => rfl) hlook hupd Val.isAtomic_bot hv_rel hloan_r
  exact ⟨h_loan_r, w_l, hloan_l, hw⟩

theorem immStepRel_borrowCongr {Ω_l Ω_r : State} {h₀ : Hole} {v₁ v₂ : Val} {ℓ : Loan} {τ₁ τ₂ : Ty}
    (hv : (v₁ = .borrowShr ℓ τ₁ ∧ v₂ = .borrowShr ℓ τ₂) ∨
          (v₁ = .borrowRes ℓ τ₁ ∧ v₂ = .borrowRes ℓ τ₂))
    (hlook : Ω_l.lookup h₀ = some v₁)
    (hupd : Ω_l.update h₀ v₂ = some Ω_r)
    (hty : EqUpToRegions τ₁ τ₂) :
    State.ImmStepRel Eq Ω_l Ω_r := by
  rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hv_rel : Val.ImmValRel Eq (.borrowShr ℓ τ₁) (.borrowShr ℓ τ₂) :=
      .borrowShr rfl hty
    refine ⟨State.var_immValRel_of_update (fun _ _ => rfl) hlook hupd hv_rel, ?_⟩
    intro ℓ_l ℓ_r h_loan_r w_r hEq hloan_r
    subst hEq
    obtain ⟨w_l, hloan_l, hw⟩ := State.loanShr_immValRel_of_update_atomic
      (fun _ _ => rfl) hlook hupd (Val.isAtomic_borrowShr ℓ) hv_rel hloan_r
    exact ⟨h_loan_r, w_l, hloan_l, hw⟩
  · have hv_rel : Val.ImmValRel Eq (.borrowRes ℓ τ₁) (.borrowRes ℓ τ₂) :=
      .borrowRes ℓ ℓ hty
    refine ⟨State.var_immValRel_of_update (fun _ _ => rfl) hlook hupd hv_rel, ?_⟩
    intro ℓ_l ℓ_r h_loan_r w_r hEq hloan_r
    subst hEq
    obtain ⟨w_l, hloan_l, hw⟩ := State.loanShr_immValRel_of_update_atomic
      (fun _ _ => rfl) hlook hupd (Val.isAtomic_borrowRes ℓ) hv_rel hloan_r
    exact ⟨h_loan_r, w_l, hloan_l, hw⟩

/-- Preservation of `StateRel` across `matchBranch` across all `StateRel` constructors. -/
theorem matchBranch_preserves_holds {Ω_l Ω_r : State} {p : Place} {v_r : Val} {s₀ s₁ s : Stmt}
    (hrel : StateRel Ω_l Ω_r)
    (hread_r : ReadPlace Ω_r .imm p v_r)
    (hbranch_r : MatchBranch v_r s₀ s₁ s) :
    ∃ v_l, ReadPlace Ω_l .imm p v_l ∧ MatchBranch v_l s₀ s₁ s := by
  induction hrel generalizing v_r with
  | refl _ =>
    exact ⟨v_r, hread_r, hbranch_r⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨v_mid, hread_mid, hbranch_mid⟩ := ih₂ hread_r hbranch_r
    exact ih₁ hread_mid hbranch_mid
  | toSymbolic hlook hplain _ hupd hsize hty _ =>
    exact ReadPlace.matchBranch_of_immStepRel (immStepRel_toSymbolic hlook hplain hupd hsize hty) hread_r hbranch_r
  | moveValue hlook _ _ _ hupd _ hsize _ _ =>
    exact ReadPlace.matchBranch_of_immStepRel (immStepRel_moveValue hlook hupd hsize) hread_r hbranch_r
  | toAbs hu hto _ _ =>
    exact ReadPlace.matchBranch_of_immStepRel (immStepRel_toAbs hu hto) hread_r hbranch_r
  | mergeAbs hA₀ hA₁ _ hmerge _ _ _ _ _ =>
    exact ReadPlace.matchBranch_of_immStepRel (immStepRel_mergeAbs hA₀ hA₁ hmerge) hread_r hbranch_r
  | clearAbs _ _ _ =>
    exact ReadPlace.matchBranch_of_immStepRel (immStepRel_clearAbs _ _) hread_r hbranch_r
  | freshMutLoan hlook hfresh hupd _ hsize _ _ _ =>
    exact ReadPlace.matchBranch_of_immStepRel (immStepRel_freshMutLoan hlook hfresh hupd hsize) hread_r hbranch_r
  | freshSharedLoan hlook hfresh hupd _ _ _ _ =>
    exact ReadPlace.matchBranch_of_immStepRel (immStepRel_freshSharedLoan hlook hfresh hupd) hread_r hbranch_r
  | reborrowMutBorrow hlook hfresh hupd _ _ _ _ =>
    exact ReadPlace.matchBranch_of_immStepRel (immStepRel_reborrowMutBorrow hlook hfresh hupd) hread_r hbranch_r
  | freshSharedBorrow _ _ _ =>
    exact ReadPlace.matchBranch_of_immStepRel (immStepRel_freshSharedBorrow _ _ _ _) hread_r hbranch_r
  | reborrowSharedLoan hlook hpart hfresh _ hupd _ hrew _ _ _ _ hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact ReadPlace.matchBranch_of_immStepRel (immStepRel_reborrowSharedLoan hlook hpart hfresh hfreshSplits hneSplits hnodupSplits hupd hrew hrewSplits) hread_r hbranch_r
  | absEndSharedLoan hinAbs hlook hnoBor hupd _ _ =>
    exact ReadPlace.matchBranch_of_immStepRel (immStepRel_absEndSharedLoan hinAbs hlook hnoBor hupd) hread_r hbranch_r
  | absEndDupSharedBorrow hA hvals _ _ =>
    exact ReadPlace.matchBranch_of_immStepRel (immStepRel_absEndDupSharedBorrow hA hvals) hread_r hbranch_r
  | reborrowSharedBorrow hloan hpart hfresh _ hupd hrew _ _ _ hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact ReadPlace.matchBranch_of_immStepRel (immStepRel_reborrowSharedBorrow hloan hpart hfresh hfreshSplits hneSplits hnodupSplits hupd hrew hrewSplits) hread_r hbranch_r
  | absClearValue hA _ hvals _ =>
    exact ReadPlace.matchBranch_of_immStepRel (immStepRel_absClearValue hA hvals) hread_r hbranch_r
  | absDeconstructPair hA hvals _ _ _ =>
    exact ReadPlace.matchBranch_of_immStepRel (immStepRel_absDeconstructPair hA hvals) hread_r hbranch_r
  | absDeconstructSum hA hw hvals _ _ =>
    exact ReadPlace.matchBranch_of_immStepRel (immStepRel_absDeconstructSum hA hw hvals) hread_r hbranch_r
  | anonValue _ hclear =>
    exact ReadPlace.matchBranch_of_immStepRel (immStepRel_anonValue hclear) hread_r hbranch_r
  | absPerm hA hperm _ =>
    exact ReadPlace.matchBranch_of_immStepRel (immStepRel_absPerm hA hperm) hread_r hbranch_r
  | substLoan hfresh _ =>
    exact ReadPlace.matchBranch_of_immStepRel (immStepRel_substLoan hfresh) hread_r hbranch_r
  | botCongr hlook hupd hty _ =>
    exact ReadPlace.matchBranch_of_immStepRel (immStepRel_botCongr hlook hupd hty) hread_r hbranch_r
  | borrowCongr hv hlook hupd hty _ =>
    exact ReadPlace.matchBranch_of_immStepRel (immStepRel_borrowCongr hv hlook hupd hty) hread_r hbranch_r

end LeanDev.LLBCSharp
