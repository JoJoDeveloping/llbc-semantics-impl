import LeanDev.LLBCSharp.SubstAndFrame.Union
import LeanDev.LLBCSharp.SubstAndFrame.ExtBorrowInv

namespace LeanDev.LLBCSharp

/-- Frame condition `LeFramable Ω_l Ω_r Ω_f` for framing a state `Ω_f` across `StateRel Ω_l Ω_r`
    (Lemma D.3 of arXiv:2404.02680):
    1. `Ω_f.Disjoint Ω_l` and `Ω_f.Disjoint Ω_r` (disjoint domains and region abstraction IDs);
    2. `Framable Ω_f Ω_l` and `Framable Ω_f Ω_r` (`¬ Ω_f.containsAnyBorrow` and disjoint loans);
    3. `∀ σ, Ω_l.containsSym σ → Ω_f.FreshSym σ` and `∀ σ, Ω_r.containsSym σ → Ω_f.FreshSym σ`. -/
structure LeFramable (Ω_l Ω_r Ω_f : State) : Prop where
  disj_left : Ω_f.Disjoint Ω_l
  disj_right : Ω_f.Disjoint Ω_r
  framable_left : Framable Ω_f Ω_l
  framable_right : Framable Ω_f Ω_r
  freshSym_left : ∀ σ : SymId, Ω_l.containsSym σ → Ω_f.FreshSym σ
  freshSym_right : ∀ σ : SymId, Ω_r.containsSym σ → Ω_f.FreshSym σ

/-- Invariant satisfied by a collision-avoiding substitution `sub` with respect to `Ω_l` and `Ω_f`. -/
structure SubstAvoidsFrame (sub : IdSubst) (Ω_l Ω_f : State) : Prop where
  inj : sub.Injective
  var_eq : sub.var = id
  freshLoan : ∀ ℓ : Loan, Ω_f.FreshLoan (sub.loan ℓ)
  freshSym : ∀ σ : SymId, Ω_f.FreshSym (sub.sym σ)
  freshAbsId : ∀ absId : AbsId, Ω_f.FreshAbsId (sub.absId absId)
  freshUnnamed : ∀ u : Unnamed, Ω_f (.unnamed (sub.unnamed u)) = none
  disj_var : ∀ x : Var, Ω_f (.var x) = none ∨ Ω_l (.var x) = none
  noBorrow : ¬ Ω_f.containsAnyBorrow

theorem SubstAvoidsFrame.of_leFramable {Ω_l Ω_r Ω_f : State}
    (hframe : LeFramable Ω_l Ω_r Ω_f) :
    SubstAvoidsFrame (IdSubst.avoiding Ω_l Ω_r Ω_f) Ω_l Ω_f where
  inj := IdSubst.Injective.avoiding Ω_l Ω_r Ω_f
  var_eq := rfl
  freshLoan := by
    intro ℓ
    unfold IdSubst.avoiding; simp only
    apply shiftDisjoint_forall
    · intro ℓ' h
      simp only [Bool.or_eq_true, State.hasLoanB_eq_true_iff] at h
      rcases h with h₁ | h₂
      · exact fun hcon_f => hframe.framable_left.2 ℓ' hcon_f h₁
      · exact fun hcon_f => hframe.framable_right.2 ℓ' hcon_f h₂
    · intro ℓ' hge
      exact State.freshLoan_of_maxLoan_lt (lt_of_max3_succ_le_third hge)
  freshSym := by
    intro σ
    unfold IdSubst.avoiding; simp only
    apply shiftDisjoint_forall
    · intro σ' h
      simp only [Bool.or_eq_true, State.hasSymB_eq_true_iff] at h
      rcases h with h₁ | h₂
      · exact hframe.freshSym_left σ' h₁
      · exact hframe.freshSym_right σ' h₂
    · intro σ' hge
      exact State.freshSym_of_maxSym_lt (lt_of_max3_succ_le_third hge)
  freshAbsId := by
    intro a
    unfold IdSubst.avoiding; simp only
    apply shiftDisjoint_forall
    · intro a' h
      simp only [Bool.or_eq_true, State.hasAbsIdB_eq_true_iff] at h
      rcases h with h₁ | h₂
      · rcases hframe.disj_left.2 a' with hf | hl
        · exact hf
        · exact False.elim (hl h₁)
      · rcases hframe.disj_right.2 a' with hf | hr
        · exact hf
        · exact False.elim (hr h₂)
    · intro a' hge
      exact State.freshAbsId_of_maxAbsId_lt (lt_of_max3_succ_le_third hge)
  freshUnnamed := by
    intro u
    unfold IdSubst.avoiding; simp only
    apply shiftDisjoint_forall (P := fun u' => Ω_f (.unnamed u') = none)
    · intro u' h
      simp only [Bool.or_eq_true, State.hasUnnamedB, Option.isSome_iff_ne_none] at h
      rcases h with h₁ | h₂
      · rcases hframe.disj_left.1 (.unnamed u') with hf | hl
        · exact hf
        · exact False.elim (h₁ hl)
      · rcases hframe.disj_right.1 (.unnamed u') with hf | hr
        · exact hf
        · exact False.elim (h₂ hr)
    · intro u' hge
      exact Ω_f.unnamed_eq_none_of_maxUnnamed_lt (lt_of_max3_succ_le_third hge)
  disj_var := fun x => hframe.disj_left.1 (.var x)
  noBorrow := hframe.framable_left.1

theorem SubstAvoidsFrame.disjoint {sub : IdSubst} {Ω_l Ω_f Ω₁ : State}
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f)
    (hdom : ∀ x : Var, Ω₁ (.var x) = none ↔ Ω_l (.var x) = none) :
    Ω_f.Disjoint (Ω₁.applySubst sub) := by
  refine ⟨fun id' => ?_, fun absId' => ?_⟩
  · cases id' with
    | var x =>
      rcases havoid.disj_var x with hf | hl
      · exact Or.inl hf
      · right
        have h₁ : Ω₁ (.var x) = none := (hdom x).mpr hl
        have h := Ω₁.applySubst_apply havoid.inj (.var x)
        simp only [IdSubst.applyIdent, havoid.var_eq, id_eq, h₁, Option.map_none] at h
        exact h
    | unnamed u' =>
      cases hget : (Ω₁.applySubst sub) (.unnamed u') with
      | none => exact Or.inr rfl
      | some w =>
        obtain ⟨i₀, _, hi₀, _, _⟩ := State.applySubst_apply_of_some havoid.inj hget
        cases i₀ with
        | var x₀ => simp [IdSubst.applyIdent] at hi₀
        | unnamed u₀ =>
          simp only [IdSubst.applyIdent, Ident.unnamed.injEq] at hi₀
          subst hi₀
          exact Or.inl (havoid.freshUnnamed u₀)
  · by_cases hex : ∃ A ∈ Ω₁.abs, sub.absId A.absId = absId'
    · obtain ⟨A, _, rfl⟩ := hex
      exact Or.inl (havoid.freshAbsId A.absId)
    · right
      rintro ⟨A', hA', hEq⟩
      simp only [State.applySubst_abs, List.mem_map] at hA'
      obtain ⟨A, hA, rfl⟩ := hA'
      exact hex ⟨A, hA, hEq⟩

theorem State.not_containsLoanShr_union {Ω₁ Ω₂ : State} {ℓ : Loan}
    (h₁ : ¬ Ω₁.containsLoanShr ℓ) (h₂ : ¬ Ω₂.containsLoanShr ℓ) :
    ¬ (Ω₁.union Ω₂).containsLoanShr ℓ := by
  rintro (⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.union_apply] at hlook
    cases hget₂ : Ω₂ id with
    | some v₂ =>
      rw [hget₂, Option.some_or, Option.some.injEq] at hlook
      subst hlook
      exact h₂ (Or.inl ⟨id, v₂, hget₂, hcon⟩)
    | none =>
      rw [hget₂, Option.none_or] at hlook
      exact h₁ (Or.inl ⟨id, v, hlook, hcon⟩)
  · simp only [State.union_abs, List.mem_append] at hA
    rcases hA with hA₁ | hA₂
    · exact h₁ (Or.inr ⟨A, hA₁, hcon⟩)
    · exact h₂ (Or.inr ⟨A, hA₂, hcon⟩)

theorem State.not_containsLoanMut_union {Ω₁ Ω₂ : State} {ℓ : Loan}
    (h₁ : ¬ Ω₁.containsLoanMut ℓ) (h₂ : ¬ Ω₂.containsLoanMut ℓ) :
    ¬ (Ω₁.union Ω₂).containsLoanMut ℓ := by
  rintro (⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.union_apply] at hlook
    cases hget₂ : Ω₂ id with
    | some v₂ =>
      rw [hget₂, Option.some_or, Option.some.injEq] at hlook
      subst hlook
      exact h₂ (Or.inl ⟨id, v₂, hget₂, hcon⟩)
    | none =>
      rw [hget₂, Option.none_or] at hlook
      exact h₁ (Or.inl ⟨id, v, hlook, hcon⟩)
  · simp only [State.union_abs, List.mem_append] at hA
    rcases hA with hA₁ | hA₂
    · exact h₁ (Or.inr ⟨A, hA₁, hcon⟩)
    · exact h₂ (Or.inr ⟨A, hA₂, hcon⟩)

theorem State.not_containsBorrowMut_union {Ω₁ Ω₂ : State} {ℓ : Loan}
    (h₁ : ¬ Ω₁.containsBorrowMut ℓ) (h₂ : ¬ Ω₂.containsBorrowMut ℓ) :
    ¬ (Ω₁.union Ω₂).containsBorrowMut ℓ := by
  rintro (⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.union_apply] at hlook
    cases hget₂ : Ω₂ id with
    | some v₂ =>
      rw [hget₂, Option.some_or, Option.some.injEq] at hlook
      subst hlook
      exact h₂ (Or.inl ⟨id, v₂, hget₂, hcon⟩)
    | none =>
      rw [hget₂, Option.none_or] at hlook
      exact h₁ (Or.inl ⟨id, v, hlook, hcon⟩)
  · simp only [State.union_abs, List.mem_append] at hA
    rcases hA with hA₁ | hA₂
    · exact h₁ (Or.inr ⟨A, hA₁, hcon⟩)
    · exact h₂ (Or.inr ⟨A, hA₂, hcon⟩)

theorem State.not_containsLoanMut_of_freshLoan {Ω : State} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) : ¬ Ω.containsLoanMut ℓ :=
  fun h => hfresh (State.containsLoan_of_containsLoanMut h)

theorem State.not_containsBorrowMut_of_freshLoan {Ω : State} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) : ¬ Ω.containsBorrowMut ℓ :=
  fun h => hfresh (State.containsLoan_of_containsBorrowMut h)

theorem State.containsLoanShr_union_right {Ω₁ Ω₂ : State} {ℓ : Loan}
    (h : Ω₂.containsLoanShr ℓ) : (Ω₁.union Ω₂).containsLoanShr ℓ := by
  rcases h with ⟨id, v, hid, hv⟩ | ⟨A, hA, hAls⟩
  · exact Or.inl ⟨id, v, State.union_apply_of_right_some hid, hv⟩
  · exact Or.inr ⟨A, List.mem_append_right _ hA, hAls⟩

theorem State.containsLoanMut_union_right {Ω₁ Ω₂ : State} {ℓ : Loan}
    (h : Ω₂.containsLoanMut ℓ) : (Ω₁.union Ω₂).containsLoanMut ℓ := by
  rcases h with ⟨id, v, hid, hv⟩ | ⟨A, hA, hAlm⟩
  · exact Or.inl ⟨id, v, State.union_apply_of_right_some hid, hv⟩
  · exact Or.inr ⟨A, List.mem_append_right _ hA, hAlm⟩

theorem RegionAbs.containsLoan_of_containsBorrowShrRes {A : RegionAbs} {ℓ : Loan}
    (h : A.containsBorrowShrRes ℓ = Bool.true) : A.containsLoan ℓ = Bool.true := by
  simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at h
  obtain ⟨v, hv, hb⟩ := h
  simp only [RegionAbs.containsLoan, List.any_eq_true]
  exact ⟨v, hv, Val.containsLoan_of_containsBorrowShrRes hb⟩

theorem State.not_containsBorrowShrRes_of_freshLoan {Ω : State} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) : ¬ Ω.containsBorrowShrRes ℓ := by
  rintro (⟨id, v, hid, hv⟩ | ⟨A, hA, hAb⟩)
  · exact hfresh (Or.inl ⟨id, v, hid, Val.containsLoan_of_containsBorrowShrRes hv⟩)
  · exact hfresh (Or.inr ⟨A, hA, RegionAbs.containsLoan_of_containsBorrowShrRes hAb⟩)

theorem State.absCountBorrowMut_eq_zero_of_freshLoan {Ω : State} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) : Ω.absCountBorrowMut ℓ = 0 := by
  simp only [State.absCountBorrowMut]
  have hall : ∀ A ∈ Ω.abs, A.countBorrowMut ℓ = 0 := by
    intro A hA
    apply Classical.byContradiction
    intro hne
    have hpos : 1 ≤ A.countBorrowMut ℓ := Nat.pos_of_ne_zero hne
    have hbm := RegionAbs.containsBorrowMut_iff_countBorrowMut_pos.mpr hpos
    exact hfresh (State.containsLoan_of_containsBorrowMut (Or.inr ⟨A, hA, hbm⟩))
  suffices hsum : ∀ L : List RegionAbs, (∀ A ∈ L, A.countBorrowMut ℓ = 0) →
      (L.map (RegionAbs.countBorrowMut ℓ)).sum = 0 from hsum Ω.abs hall
  intro L hL
  induction L with
  | nil => rfl
  | cons A As ih =>
    simp [hL A (List.mem_cons_self ..), ih (fun B hB => hL B (List.mem_cons_of_mem _ hB))]

theorem State.AtMostOneBorrowMut.union_of_freshLoan {Ω₁ Ω₂ : State} {ℓ : Loan}
    (hfresh : Ω₁.FreshLoan ℓ) (hamo : Ω₂.AtMostOneBorrowMut ℓ) :
    (Ω₁.union Ω₂).AtMostOneBorrowMut ℓ := by
  have habs : (Ω₁.union Ω₂).absCountBorrowMut ℓ = Ω₂.absCountBorrowMut ℓ := by
    simp only [State.absCountBorrowMut, State.union_abs, List.map_append, List.sum_append]
    have hz := State.absCountBorrowMut_eq_zero_of_freshLoan hfresh
    simp only [State.absCountBorrowMut] at hz
    omega
  have hno₁ : ∀ id v, Ω₁ id = some v → v.containsBorrowMut ℓ = Bool.false := by
    intro id v hid
    cases hb : v.containsBorrowMut ℓ
    · rfl
    · exact False.elim (hfresh (State.containsLoan_of_containsBorrowMut (Or.inl ⟨id, v, hid, hb⟩)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro id v hlook
    simp only [State.union_apply] at hlook
    cases hget₂ : Ω₂ id with
    | some v₂ =>
      rw [hget₂, Option.some_or, Option.some.injEq] at hlook
      subst hlook
      exact hamo.1 id v₂ hget₂
    | none =>
      rw [hget₂, Option.none_or] at hlook
      rw [Val.countBorrowMut_eq_zero_of_containsBorrowMut_false (hno₁ id v hlook)]
      omega
  · intro id₁ id₂ v₁ v₂ hne h₁ h₂ hb₁
    simp only [State.union_apply] at h₁ h₂
    cases hget₁ : Ω₂ id₁ with
    | none =>
      rw [hget₁, Option.none_or] at h₁
      rw [hno₁ id₁ v₁ h₁] at hb₁; cases hb₁
    | some w₁ =>
      rw [hget₁, Option.some_or, Option.some.injEq] at h₁
      subst h₁
      cases hget₂ : Ω₂ id₂ with
      | none =>
        rw [hget₂, Option.none_or] at h₂
        exact hno₁ id₂ v₂ h₂
      | some w₂ =>
        rw [hget₂, Option.some_or, Option.some.injEq] at h₂
        subst h₂
        exact hamo.2.1 id₁ id₂ w₁ w₂ hne hget₁ hget₂ hb₁
  · rw [habs]; exact hamo.2.2.1
  · rintro ⟨⟨id, v, hlook, hb⟩, hcnt⟩
    rw [habs] at hcnt
    simp only [State.union_apply] at hlook
    cases hget₂ : Ω₂ id with
    | none =>
      rw [hget₂, Option.none_or] at hlook
      rw [hno₁ id v hlook] at hb; cases hb
    | some v₂ =>
      rw [hget₂, Option.some_or, Option.some.injEq] at hlook
      subst hlook
      exact hamo.2.2.2 ⟨⟨id, v₂, hget₂, hb⟩, hcnt⟩

theorem State.ValidSubstLoan.union_of_freshLoan {Ω₁ Ω₂ : State} {ℓ : Loan}
    (hfresh : Ω₁.FreshLoan ℓ) (hval : Ω₂.ValidSubstLoan ℓ) :
    (Ω₁.union Ω₂).ValidSubstLoan ℓ := by
  rcases hval with ⟨hlm, hamo, hnls, hnbr⟩ | ⟨hls, hnlm, hnbm⟩
  · exact Or.inl ⟨State.containsLoanMut_union_right hlm,
      hamo.union_of_freshLoan hfresh,
      State.not_containsLoanShr_union (State.not_containsLoanShr_of_freshLoan hfresh) hnls,
      State.not_containsBorrowShrRes_union (State.not_containsBorrowShrRes_of_freshLoan hfresh) hnbr⟩
  · exact Or.inr ⟨State.containsLoanShr_union_right hls,
      State.not_containsLoanMut_union (State.not_containsLoanMut_of_freshLoan hfresh) hnlm,
      State.not_containsBorrowMut_union (State.not_containsBorrowMut_of_freshLoan hfresh) hnbm⟩

theorem State.uniqueAbsAt_union_right {Ω₁ Ω₂ : State} {absId : AbsId}
    (hfresh : Ω₁.FreshAbsId absId) :
    (Ω₁.union Ω₂).UniqueAbsAt absId ↔ Ω₂.UniqueAbsAt absId := by
  simp only [State.UniqueAbsAt, State.union_abs, List.countP_append]
  have hzero : Ω₁.abs.countP (fun B => B.absId == absId) = 0 := by
    rw [List.countP_eq_zero]
    intro B hB
    simp only [beq_iff_eq]
    intro hEq
    exact hfresh ⟨B, hB, hEq⟩
  omega

theorem State.containsAbsId_of_lookup_absId? {Ω : State} {h : Hole} {v : Val} {a : AbsId}
    (hlook : Ω.lookup h = some v) (ha : h.absId? = some a) :
    Ω.containsAbsId a := by
  induction h generalizing v with
  | id _ => simp [Hole.absId?] at ha
  | abs a' idx =>
    simp only [Hole.absId?, Option.some.injEq] at ha
    subst ha
    simp only [State.lookup] at hlook
    cases hfind : Ω.findAbs? a' with
    | none => simp [hfind] at hlook
    | some A =>
      simp only [State.findAbs?] at hfind
      obtain ⟨hprop, _⟩ := List.find?_eq_some_iff_append.mp hfind
      exact ⟨A, List.mem_of_find?_eq_some hfind, beq_iff_eq.mp hprop⟩
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i u₀ u₁ hp; exact ih hp ha
    · split at hlook <;> try contradiction
      rename_i u₀ u₁ hp; exact ih hp ha
    · split at hlook <;> try contradiction
      rename_i u₀ τ₁ hp; exact ih hp ha
    · split at hlook <;> try contradiction
      rename_i u₀ τ₀ hp; exact ih hp ha
    · split at hlook <;> try contradiction
      rename_i ℓ u₀ hp; exact ih hp ha
    · split at hlook <;> try contradiction
      rename_i ℓ u₀ hp; exact ih hp ha

theorem Hole.uniqueAbsIn_union_right {Ω₁ Ω₂ : State} (hdisj : Ω₁.Disjoint Ω₂)
    {h : Hole} {v : Val} (hlook : Ω₂.lookup h = some v) :
    h.UniqueAbsIn (Ω₁.union Ω₂) ↔ h.UniqueAbsIn Ω₂ := by
  unfold Hole.UniqueAbsIn
  cases ha : h.absId? with
  | none => exact Iff.rfl
  | some a =>
    rcases hdisj.2 a with hf | h₂
    · exact State.uniqueAbsAt_union_right hf
    · exact False.elim (h₂ (State.containsAbsId_of_lookup_absId? hlook ha))

/-! ## Part 4B: Frame Rules for Place Resolution, Expression Evaluation, Reorganization, and Statements (Lemma D.4) -/

theorem State.inDom_union_right {Ω₁ Ω₂ : State} {x : Var} (h : Ω₂.inDom x) :
    (Ω₁.union Ω₂).inDom x := by
  simp only [State.inDom, Option.isSome_iff_exists] at h ⊢
  obtain ⟨v, hv⟩ := h
  exact ⟨v, by simp [hv]⟩

theorem State.inDom_union_left {Ω₁ Ω₂ : State} (hdisj : Ω₁.Disjoint Ω₂) {x : Var}
    (h : Ω₁.inDom x) :
    (Ω₁.union Ω₂).inDom x := by
  simp only [State.inDom, Option.isSome_iff_exists] at h ⊢
  obtain ⟨v, hv⟩ := h
  rcases hdisj.1 (.var x) with h₁ | h₂
  · rw [hv] at h₁; contradiction
  · exact ⟨v, by simp [hv, h₂]⟩

/-- **Lemma D.4 (Frame Rule for `ResolvePlace`, left-union form)**:
    If `Ω_f.Disjoint Ω` and `ResolvePlace Ω k p h`, then `ResolvePlace (Ω_f.union Ω) k p h`. -/
theorem ResolvePlace.frame_left {Ω Ω_f : State} (hdisj : Ω_f.Disjoint Ω)
    {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlace Ω k p h) :
    ResolvePlace (Ω_f.union Ω) k p h := by
  refine @ResolvePlace.rec Ω
    (fun k p h _ => ResolvePlace (Ω_f.union Ω) k p h)
    (fun k p h _ => ResolvePlaceIn (Ω_f.union Ω) k p h)
    ?base ?projPairFst ?projPairSnd ?projSumLeft ?projSumRight ?derefMutBorrow ?derefSharedBorrow
    ?sub ?sharedLoan k p h hres
  case base =>
    intro k x τ hdom
    exact ResolvePlace.base (State.inDom_union_right hdom)
  case projPairFst =>
    intro k p h v₀ v₁ _ hlook ih
    exact ResolvePlace.projPairFst ih (State.lookup_union_right hdisj hlook)
  case projPairSnd =>
    intro k p h v₀ v₁ _ hlook hfst ih
    exact ResolvePlace.projPairSnd ih (State.lookup_union_right hdisj hlook) hfst
  case projSumLeft =>
    intro k p h v τ _ hlook ih
    exact ResolvePlace.projSumLeft ih (State.lookup_union_right hdisj hlook)
  case projSumRight =>
    intro k p h v τ _ hlook ih
    exact ResolvePlace.projSumRight ih (State.lookup_union_right hdisj hlook)
  case derefMutBorrow =>
    intro k p h ℓ v hk _ hlook ih
    exact ResolvePlace.derefMutBorrow hk ih (State.lookup_union_right hdisj hlook)
  case derefSharedBorrow =>
    intro p h h_loan ℓ τ_b v _ hlook hloan ih
    exact ResolvePlace.derefSharedBorrow ih
      (State.lookup_union_right hdisj hlook) (State.lookup_union_right hdisj hloan)
  case sub =>
    intro k p h _ ih
    exact ResolvePlaceIn.sub ih
  case sharedLoan =>
    intro p h ℓ v _ hlook ih
    exact ResolvePlaceIn.sharedLoan ih (State.lookup_union_right hdisj hlook)

/-- **Lemma D.4 (Frame Rule for `ResolvePlaceIn`, left-union form)**:
    If `Ω_f.Disjoint Ω` and `ResolvePlaceIn Ω k p h`, then `ResolvePlaceIn (Ω_f.union Ω) k p h`. -/
theorem ResolvePlaceIn.frame_left {Ω Ω_f : State} (hdisj : Ω_f.Disjoint Ω)
    {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlaceIn Ω k p h) :
    ResolvePlaceIn (Ω_f.union Ω) k p h := by
  refine @ResolvePlaceIn.rec Ω
    (fun k p h _ => ResolvePlace (Ω_f.union Ω) k p h)
    (fun k p h _ => ResolvePlaceIn (Ω_f.union Ω) k p h)
    ?base ?projPairFst ?projPairSnd ?projSumLeft ?projSumRight ?derefMutBorrow ?derefSharedBorrow
    ?sub ?sharedLoan k p h hres
  case base =>
    intro k x τ hdom
    exact ResolvePlace.base (State.inDom_union_right hdom)
  case projPairFst =>
    intro k p h v₀ v₁ _ hlook ih
    exact ResolvePlace.projPairFst ih (State.lookup_union_right hdisj hlook)
  case projPairSnd =>
    intro k p h v₀ v₁ _ hlook hfst ih
    exact ResolvePlace.projPairSnd ih (State.lookup_union_right hdisj hlook) hfst
  case projSumLeft =>
    intro k p h v τ _ hlook ih
    exact ResolvePlace.projSumLeft ih (State.lookup_union_right hdisj hlook)
  case projSumRight =>
    intro k p h v τ _ hlook ih
    exact ResolvePlace.projSumRight ih (State.lookup_union_right hdisj hlook)
  case derefMutBorrow =>
    intro k p h ℓ v hk _ hlook ih
    exact ResolvePlace.derefMutBorrow hk ih (State.lookup_union_right hdisj hlook)
  case derefSharedBorrow =>
    intro p h h_loan ℓ τ_b v _ hlook hloan ih
    exact ResolvePlace.derefSharedBorrow ih
      (State.lookup_union_right hdisj hlook) (State.lookup_union_right hdisj hloan)
  case sub =>
    intro k p h _ ih
    exact ResolvePlaceIn.sub ih
  case sharedLoan =>
    intro p h ℓ v _ hlook ih
    exact ResolvePlaceIn.sharedLoan ih (State.lookup_union_right hdisj hlook)

/-- **Lemma D.4 (Frame Rule for `ResolvePlace`, right-union form)**:
    If `Ω_f.Disjoint Ω` and `ResolvePlace Ω k p h`, then `ResolvePlace (Ω.union Ω_f) k p h`. -/
theorem ResolvePlace.frame {Ω Ω_f : State} (hdisj : Ω_f.Disjoint Ω)
    {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlace Ω k p h) :
    ResolvePlace (Ω.union Ω_f) k p h := by
  have hdisj' := hdisj.symm
  refine @ResolvePlace.rec Ω
    (fun k p h _ => ResolvePlace (Ω.union Ω_f) k p h)
    (fun k p h _ => ResolvePlaceIn (Ω.union Ω_f) k p h)
    ?base ?projPairFst ?projPairSnd ?projSumLeft ?projSumRight ?derefMutBorrow ?derefSharedBorrow
    ?sub ?sharedLoan k p h hres
  case base =>
    intro k x τ hdom
    exact ResolvePlace.base (State.inDom_union_left hdisj' hdom)
  case projPairFst =>
    intro k p h v₀ v₁ _ hlook ih
    exact ResolvePlace.projPairFst ih (State.lookup_union_left hdisj' hlook)
  case projPairSnd =>
    intro k p h v₀ v₁ _ hlook hfst ih
    exact ResolvePlace.projPairSnd ih (State.lookup_union_left hdisj' hlook) hfst
  case projSumLeft =>
    intro k p h v τ _ hlook ih
    exact ResolvePlace.projSumLeft ih (State.lookup_union_left hdisj' hlook)
  case projSumRight =>
    intro k p h v τ _ hlook ih
    exact ResolvePlace.projSumRight ih (State.lookup_union_left hdisj' hlook)
  case derefMutBorrow =>
    intro k p h ℓ v hk _ hlook ih
    exact ResolvePlace.derefMutBorrow hk ih (State.lookup_union_left hdisj' hlook)
  case derefSharedBorrow =>
    intro p h h_loan ℓ τ_b v _ hlook hloan ih
    exact ResolvePlace.derefSharedBorrow ih
      (State.lookup_union_left hdisj' hlook) (State.lookup_union_left hdisj' hloan)
  case sub =>
    intro k p h _ ih
    exact ResolvePlaceIn.sub ih
  case sharedLoan =>
    intro p h ℓ v _ hlook ih
    exact ResolvePlaceIn.sharedLoan ih (State.lookup_union_left hdisj' hlook)

/-- **Lemma D.4 (Frame Rule for `ResolvePlaceIn`, right-union form)**:
    If `Ω_f.Disjoint Ω` and `ResolvePlaceIn Ω k p h`, then `ResolvePlaceIn (Ω.union Ω_f) k p h`. -/
theorem ResolvePlaceIn.frame {Ω Ω_f : State} (hdisj : Ω_f.Disjoint Ω)
    {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlaceIn Ω k p h) :
    ResolvePlaceIn (Ω.union Ω_f) k p h := by
  have hdisj' := hdisj.symm
  refine @ResolvePlaceIn.rec Ω
    (fun k p h _ => ResolvePlace (Ω.union Ω_f) k p h)
    (fun k p h _ => ResolvePlaceIn (Ω.union Ω_f) k p h)
    ?base ?projPairFst ?projPairSnd ?projSumLeft ?projSumRight ?derefMutBorrow ?derefSharedBorrow
    ?sub ?sharedLoan k p h hres
  case base =>
    intro k x τ hdom
    exact ResolvePlace.base (State.inDom_union_left hdisj' hdom)
  case projPairFst =>
    intro k p h v₀ v₁ _ hlook ih
    exact ResolvePlace.projPairFst ih (State.lookup_union_left hdisj' hlook)
  case projPairSnd =>
    intro k p h v₀ v₁ _ hlook hfst ih
    exact ResolvePlace.projPairSnd ih (State.lookup_union_left hdisj' hlook) hfst
  case projSumLeft =>
    intro k p h v τ _ hlook ih
    exact ResolvePlace.projSumLeft ih (State.lookup_union_left hdisj' hlook)
  case projSumRight =>
    intro k p h v τ _ hlook ih
    exact ResolvePlace.projSumRight ih (State.lookup_union_left hdisj' hlook)
  case derefMutBorrow =>
    intro k p h ℓ v hk _ hlook ih
    exact ResolvePlace.derefMutBorrow hk ih (State.lookup_union_left hdisj' hlook)
  case derefSharedBorrow =>
    intro p h h_loan ℓ τ_b v _ hlook hloan ih
    exact ResolvePlace.derefSharedBorrow ih
      (State.lookup_union_left hdisj' hlook) (State.lookup_union_left hdisj' hloan)
  case sub =>
    intro k p h _ ih
    exact ResolvePlaceIn.sub ih
  case sharedLoan =>
    intro p h ℓ v _ hlook ih
    exact ResolvePlaceIn.sharedLoan ih (State.lookup_union_left hdisj' hlook)

/-- **Lemma D.4 (Frame Rule for `ReadPlace`, left-union form)**:
    If `Ω_f.Disjoint Ω` and `ReadPlace Ω k p v`, then `ReadPlace (Ω_f.union Ω) k p v`. -/
theorem ReadPlace.frame_left {Ω Ω_f : State} (hdisj : Ω_f.Disjoint Ω)
    {k : Cap} {p : Place} {v : Val}
    (hread : ReadPlace Ω k p v) :
    ReadPlace (Ω_f.union Ω) k p v := by
  rcases hread with ⟨hres, hlook, hsize⟩
  exact ReadPlace.mk (hres.frame_left hdisj) (State.lookup_union_right hdisj hlook) hsize

/-- **Lemma D.4 (Frame Rule for `ReadPlace`, right-union form)**:
    If `Ω_f.Disjoint Ω` and `ReadPlace Ω k p v`, then `ReadPlace (Ω.union Ω_f) k p v`. -/
theorem ReadPlace.frame {Ω Ω_f : State} (hdisj : Ω_f.Disjoint Ω)
    {k : Cap} {p : Place} {v : Val}
    (hread : ReadPlace Ω k p v) :
    ReadPlace (Ω.union Ω_f) k p v := by
  rcases hread with ⟨hres, hlook, hsize⟩
  exact ReadPlace.mk (hres.frame hdisj) (State.lookup_union_left hdisj.symm hlook) hsize

/-- **Lemma D.4 (Frame Rule for `CopyVal`, left-union form)**:
    If `CopyVal m Ω v v'` and all symbolic values in `v'` are fresh in `Ω_f`, then
    `CopyVal m (Ω_f.union Ω) v v'`. -/
theorem CopyVal.frame_left {m : SymMode} {Ω Ω_f : State} {v v' : Val}
    (hcopy : CopyVal m Ω v v')
    (hfresh : ∀ σ : SymId, v'.containsSym σ = Bool.true → Ω_f.FreshSym σ) :
    CopyVal m (Ω_f.union Ω) v v' := by
  induction hcopy with
  | scalar l => exact CopyVal.scalar l
  | sharedBorrow ℓ τ => exact CopyVal.sharedBorrow ℓ τ
  | sharedLoan _ ih => exact CopyVal.sharedLoan (ih hfresh)
  | sumLeft _ ih =>
    exact CopyVal.sumLeft (ih (fun σ h => hfresh σ (by simp [Val.containsSym, h])))
  | sumRight _ ih =>
    exact CopyVal.sumRight (ih (fun σ h => hfresh σ (by simp [Val.containsSym, h])))
  | pair _ _ hdisj ih₀ ih₁ =>
    exact CopyVal.pair
      (ih₀ (fun σ h => hfresh σ (by simp [Val.containsSym, h])))
      (ih₁ (fun σ h => hfresh σ (by simp [Val.containsSym, h])))
      hdisj
  | @sym σ σ' τ hm hfreshΩ =>
    exact CopyVal.sym hm (State.FreshSym.union (hfresh σ' (by simp [Val.containsSym])) hfreshΩ)

/-- **Lemma D.4 (Frame Rule for `CopyVal`, right-union form)**:
    If `CopyVal m Ω v v'` and all symbolic values in `v'` are fresh in `Ω_f`, then
    `CopyVal m (Ω.union Ω_f) v v'`. -/
theorem CopyVal.frame {m : SymMode} {Ω Ω_f : State} {v v' : Val}
    (hcopy : CopyVal m Ω v v')
    (hfresh : ∀ σ : SymId, v'.containsSym σ = Bool.true → Ω_f.FreshSym σ) :
    CopyVal m (Ω.union Ω_f) v v' := by
  induction hcopy with
  | scalar l => exact CopyVal.scalar l
  | sharedBorrow ℓ τ => exact CopyVal.sharedBorrow ℓ τ
  | sharedLoan _ ih => exact CopyVal.sharedLoan (ih hfresh)
  | sumLeft _ ih =>
    exact CopyVal.sumLeft (ih (fun σ h => hfresh σ (by simp [Val.containsSym, h])))
  | sumRight _ ih =>
    exact CopyVal.sumRight (ih (fun σ h => hfresh σ (by simp [Val.containsSym, h])))
  | pair _ _ hdisj ih₀ ih₁ =>
    exact CopyVal.pair
      (ih₀ (fun σ h => hfresh σ (by simp [Val.containsSym, h])))
      (ih₁ (fun σ h => hfresh σ (by simp [Val.containsSym, h])))
      hdisj
  | @sym σ σ' τ hm hfreshΩ =>
    exact CopyVal.sym hm (State.FreshSym.union hfreshΩ (hfresh σ' (by simp [Val.containsSym])))

theorem State.update_eq_none_iff_of_lookup_root {Ω₀ Ω₁ Ω₂ : State} {h : Hole} {v₀ w : Val}
    (hlook₀ : Ω₀.lookup h = some v₀)
    (hdom₁ : ∀ id : Ident, Ω₁ id = none ↔ Ω₀ id = none)
    (hupd : Ω₁.update h w = some Ω₂) (id : Ident) :
    Ω₂ id = none ↔ Ω₀ id = none := by
  have h1 : Ω₂ id = none ↔ Ω₁ id = none := by
    induction h generalizing v₀ w Ω₂ with
    | id i =>
      simp only [State.lookup] at hlook₀
      simp only [State.update, Option.some.injEq] at hupd
      subst hupd
      by_cases heq : id = i
      · subst heq
        have hnot₀ : Ω₀ id ≠ none := by simp [hlook₀]
        have hnot₁ : Ω₁ id ≠ none := mt (hdom₁ id).mp hnot₀
        simp [hnot₁]
      · have hbeq : (id == i) = Bool.false := beq_false_of_ne heq
        simp [State.set_apply, hbeq]
    | abs a idx =>
      simp only [State.update] at hupd
      cases hfind : Ω₁.findAbs? a with
      | none => simp [hfind] at hupd
      | some A =>
        simp only [hfind] at hupd
        split at hupd <;> try contradiction
        simp only [Option.some.injEq] at hupd
        subst hupd; rfl
    | step h δ ih =>
      cases δ <;> simp only [State.lookup] at hlook₀ <;> simp only [State.update] at hupd
      · split at hlook₀ <;> try contradiction
        rename_i u₀ u₁ hp₀; split at hupd <;> try contradiction
        exact ih hp₀ hupd
      · split at hlook₀ <;> try contradiction
        rename_i u₀ u₁ hp₀; split at hupd <;> try contradiction
        exact ih hp₀ hupd
      · split at hlook₀ <;> try contradiction
        rename_i u₀ τ₁ hp₀; split at hupd <;> try contradiction
        exact ih hp₀ hupd
      · split at hlook₀ <;> try contradiction
        rename_i u₀ τ₀ hp₀; split at hupd <;> try contradiction
        exact ih hp₀ hupd
      · split at hlook₀ <;> try contradiction
        rename_i ℓ u₀ hp₀; split at hupd <;> try contradiction
        exact ih hp₀ hupd
      · split at hlook₀ <;> try contradiction
        rename_i ℓ u₀ hp₀; split at hupd <;> try contradiction
        exact ih hp₀ hupd
  exact h1.trans (hdom₁ id)

theorem EvalOp.var_none_iff {m : SymMode} {Ω₀ Ω₁ : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω₀ op v Ω₁) (x : Var) :
    Ω₁ (.var x) = none ↔ Ω₀ (.var x) = none := by
  induction heval with
  | move _ hlook _ hupd _ => exact State.update_eq_none_iff hlook hupd (.var x)
  | copy _ _ | const _ => exact Iff.rfl
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ => exact ih₁.trans ih₀

theorem EvalOp.disjoint_right {m : SymMode} {Ω₀ Ω₁ Ω_f : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω₀ op v Ω₁) (hdisj : Ω_f.Disjoint Ω₀) :
    Ω_f.Disjoint Ω₁ := by
  induction heval with
  | move _ hlook _ hupd _ => exact hdisj.update_right hlook hupd
  | copy _ _ | const _ => exact hdisj
  | sumLeft _ ih | sumRight _ ih => exact ih hdisj
  | pair _ _ _ ih₀ ih₁ => exact ih₁ (ih₀ hdisj)

/-- **Lemma D.4 (Frame Rule for `EvalOp`, left-union form)**:
    If `EvalOp m Ω₀ op v Ω₁`, `Ω_f.Disjoint Ω₀`, and all symbolic values in `v` are fresh in `Ω_f`,
    then `EvalOp m (Ω_f.union Ω₀) op v (Ω_f.union Ω₁)`. -/
theorem EvalOp.frame_left {m : SymMode} {Ω₀ Ω₁ Ω_f : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω₀ op v Ω₁)
    (hdisj : Ω_f.Disjoint Ω₀)
    (hfresh : ∀ σ : SymId, v.containsSym σ = Bool.true → Ω_f.FreshSym σ) :
    EvalOp m (Ω_f.union Ω₀) op v (Ω_f.union Ω₁) := by
  induction heval with
  | move hres hlook hvalid hupd hsize =>
    exact EvalOp.move (hres.frame_left hdisj) (State.lookup_union_right hdisj hlook)
      hvalid (State.update_union_right hdisj hlook hupd) hsize
  | copy hread hcopy =>
    exact EvalOp.copy (hread.frame_left hdisj) (hcopy.frame_left hfresh)
  | const l =>
    exact EvalOp.const l
  | sumLeft _ ih =>
    exact EvalOp.sumLeft (ih hdisj (fun σ h => hfresh σ (by simp [Val.containsSym, h])))
  | sumRight _ ih =>
    exact EvalOp.sumRight (ih hdisj (fun σ h => hfresh σ (by simp [Val.containsSym, h])))
  | pair heval₀ _ hdisj_sym ih₀ ih₁ =>
    refine EvalOp.pair
      (ih₀ hdisj (fun σ h => hfresh σ (by simp [Val.containsSym, h])))
      (ih₁ (heval₀.disjoint_right hdisj) (fun σ h => hfresh σ (by simp [Val.containsSym, h]))) ?_
    intro σ hv₀ hno
    exact hdisj_sym σ hv₀ (fun id w hid => hno id w (State.union_apply_of_right_some hid))

/-- **Lemma D.4 (Frame Rule for `EvalOp`, right-union form)**:
    If `EvalOp m Ω₀ op v Ω₁`, `Ω_f.Disjoint Ω₀`, and all symbolic values in `v` are fresh in `Ω_f`,
    then `EvalOp m (Ω₀.union Ω_f) op v (Ω₁.union Ω_f)`. -/
theorem EvalOp.frame {m : SymMode} {Ω₀ Ω₁ Ω_f : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω₀ op v Ω₁)
    (hdisj : Ω_f.Disjoint Ω₀)
    (hfresh : ∀ σ : SymId, v.containsSym σ = Bool.true → Ω_f.FreshSym σ) :
    EvalOp m (Ω₀.union Ω_f) op v (Ω₁.union Ω_f) := by
  induction heval with
  | move hres hlook hvalid hupd hsize =>
    exact EvalOp.move (hres.frame hdisj) (State.lookup_union_left hdisj.symm hlook)
      hvalid (State.update_union_left hdisj.symm hlook hupd) hsize
  | copy hread hcopy =>
    exact EvalOp.copy (hread.frame hdisj) (hcopy.frame hfresh)
  | const l =>
    exact EvalOp.const l
  | sumLeft _ ih =>
    exact EvalOp.sumLeft (ih hdisj (fun σ h => hfresh σ (by simp [Val.containsSym, h])))
  | sumRight _ ih =>
    exact EvalOp.sumRight (ih hdisj (fun σ h => hfresh σ (by simp [Val.containsSym, h])))
  | pair heval₀ _ hdisj_sym ih₀ ih₁ =>
    have hdisj₁ := heval₀.disjoint_right hdisj
    refine EvalOp.pair
      (ih₀ hdisj (fun σ h => hfresh σ (by simp [Val.containsSym, h])))
      (ih₁ hdisj₁ (fun σ h => hfresh σ (by simp [Val.containsSym, h]))) ?_
    intro σ hv₀ hno
    exact hdisj_sym σ hv₀ (fun id w hid => hno id w (State.union_apply_of_left_some (hdisj₁.1 id).symm hid))

theorem EvalRval.var_none_iff {m : SymMode} {Ω₀ Ω₁ : State} {rv : Rval} {v : Val}
    (heval : EvalRval m Ω₀ rv v Ω₁) (x : Var) :
    Ω₁ (.var x) = none ↔ Ω₀ (.var x) = none := by
  cases heval with
  | op h | unOpNeg h | unOpNot h | unOpNegSym _ h _ | unOpNotSym _ h _ =>
    exact h.var_none_iff x
  | mutBorrow _ hlook _ _ hupd _ | sharedBorrow _ hlook _ _ hupd _ | reservedBorrow _ hlook _ _ hupd =>
    exact State.update_eq_none_iff hlook hupd (.var x)
  | binOpAdd h₀ h₁ | binOpSub h₀ h₁ | binOpMul h₀ h₁ | binOpLe h₀ h₁ | binOpEq h₀ h₁
  | binOpArithSym _ _ h₀ h₁ _ _ _ _ | binOpCmpSym _ _ h₀ h₁ _ _ _ _ =>
    exact (h₁.var_none_iff x).trans (h₀.var_none_iff x)

theorem EvalArgs.var_none_iff {m : SymMode} {Ω₀ Ω₁ : State} {ops : List Operand} {vs : List Val}
    (hargs : EvalArgs m Ω₀ ops vs Ω₁) (x : Var) :
    Ω₁ (.var x) = none ↔ Ω₀ (.var x) = none := by
  induction hargs with
  | nil _ => exact Iff.rfl
  | cons hhead _ ih => exact ih.trans (hhead.var_none_iff x)

theorem EvalArgs.frame_left {m : SymMode} {Ω₀ Ω₁ Ω_f : State} {ops : List Operand} {vs : List Val}
    (hargs : EvalArgs m Ω₀ ops vs Ω₁)
    (hdisj : Ω_f.Disjoint Ω₀)
    (hfresh : ∀ v ∈ vs, ∀ σ : SymId, v.containsSym σ = Bool.true → Ω_f.FreshSym σ) :
    EvalArgs m (Ω_f.union Ω₀) ops vs (Ω_f.union Ω₁) := by
  induction hargs with
  | nil Ω => exact EvalArgs.nil (Ω_f.union Ω)
  | cons hhead _ ih =>
    exact EvalArgs.cons
      (hhead.frame_left hdisj (fun σ h => hfresh _ List.mem_cons_self σ h))
      (ih (hhead.disjoint_right hdisj) (fun v hv σ h => hfresh v (List.mem_cons_of_mem _ hv) σ h))

theorem EvalArgs.frame {m : SymMode} {Ω₀ Ω₁ Ω_f : State} {ops : List Operand} {vs : List Val}
    (hargs : EvalArgs m Ω₀ ops vs Ω₁)
    (hdisj : Ω_f.Disjoint Ω₀)
    (hfresh : ∀ v ∈ vs, ∀ σ : SymId, v.containsSym σ = Bool.true → Ω_f.FreshSym σ) :
    EvalArgs m (Ω₀.union Ω_f) ops vs (Ω₁.union Ω_f) := by
  induction hargs with
  | nil Ω => exact EvalArgs.nil (Ω.union Ω_f)
  | cons hhead _ ih =>
    exact EvalArgs.cons
      (hhead.frame hdisj (fun σ h => hfresh _ List.mem_cons_self σ h))
      (ih (hhead.disjoint_right hdisj) (fun v hv σ h => hfresh v (List.mem_cons_of_mem _ hv) σ h))

theorem ReleaseAbsVals.var_none_iff {Ω₀ Ω₁ : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω₀ vs Ω₁) (x : Var) :
    Ω₁ (.var x) = none ↔ Ω₀ (.var x) = none := by
  induction hrel with
  | nil _ => exact Iff.rfl
  | plain _ _ ih => exact ih
  | sharedBorrow _ _ ih =>
    simpa [State.set_apply] using ih
  | mutBorrow _ _ _ _ _ _ ih =>
    simpa [State.set_apply] using ih

theorem Reorg.var_none_iff {m : SymMode} {Ω₀ Ω₁ : State}
    (hreorg : Reorg m Ω₀ Ω₁) (x : Var) :
    Ω₁ (.var x) = Option.none ↔ Ω₀ (.var x) = Option.none := by
  induction hreorg with
  | endMutBorrow hloan hbor _ _ _ hupd₁ hupd₂ _ _ _ =>
    exact State.update_eq_none_iff_of_lookup_root hloan
      (fun id => State.update_eq_none_iff hbor hupd₁ id) hupd₂ (.var x)
  | endSharedReservedBorrow hlook _ _ _ _ hupd =>
    exact State.update_eq_none_iff hlook hupd (.var x)
  | endSharedLoan hlook _ hupd _ _ =>
    exact State.update_eq_none_iff hlook hupd (.var x)
  | activateReserved hloan hbor _ _ _ _ _ _ _ hupd₁ hupd₂ _ =>
    exact State.update_eq_none_iff_of_lookup_root hloan
      (fun id => State.update_eq_none_iff hbor hupd₁ id) hupd₂ (.var x)
  | expandPair _ hlook _ _ _ hupd _ =>
    exact State.update_eq_none_iff hlook hupd (.var x)
  | endAbstraction _ _ hrel _ =>
    exact hrel.var_none_iff x
  | seq _ _ ih₁ ih₂ =>
    exact ih₂.trans ih₁
  | none _ =>
    exact Iff.rfl

/-! ### Framing `WellTypedArg`, `ProjOutput`, `InstSig`, and `SymEvalStmt` -/

@[simp]
theorem State.substSym_apply_eq_none_iff (Ω : State) (σ : SymId) (w : Val) (i : Ident) :
    (Ω.substSym σ w) i = none ↔ Ω i = none := by
  simp [State.substSym_apply]

theorem WellTypedArg.frame_left {Ω Ω_f : State} {regions : List RegionVar} {v : Val} {τ : Ty}
    (htyped : WellTypedArg Ω regions v τ) (hdisj : Ω_f.Disjoint Ω) :
    WellTypedArg (Ω_f.union Ω) regions v τ := by
  induction htyped with
  | symbolic hnoBor hplain hsize hty =>
    exact WellTypedArg.symbolic hnoBor hplain hsize hty
  | pair _ _ ih₀ ih₁ =>
    exact WellTypedArg.pair ih₀ ih₁
  | shared hmem hnoBor hloan hplain hsize hty =>
    exact WellTypedArg.shared hmem hnoBor (State.lookup_union_right hdisj hloan) hplain hsize hty
  | «mut» hmem hnoBor hplain hsize hty =>
    exact WellTypedArg.mut hmem hnoBor hplain hsize hty

theorem SymEvalStmt.var_none_iff {prog : Prog} {Ω : State} {s : Stmt} {S : List (Outcome × State)}
    (heval : SymEvalStmt prog Ω s S) :
    ∀ {r : Outcome} {Ω' : State}, (r, Ω') ∈ S → ∀ x : Var, Ω' (.var x) = none ↔ Ω (.var x) = none := by
  refine @SymEvalStmt.rec prog
    (fun Ω s S _ =>
      ∀ {r : Outcome} {Ω' : State}, (r, Ω') ∈ S → ∀ x : Var, Ω' (.var x) = none ↔ Ω (.var x) = none)
    (fun S₀ s₁ S _ =>
      ∀ {r : Outcome} {Ω' : State}, (r, Ω') ∈ S →
        ∃ r₀ Ω₀, (r₀, Ω₀) ∈ S₀ ∧ (∀ x : Var, Ω' (.var x) = none ↔ Ω₀ (.var x) = none))
    (fun S_body s S _ =>
      ∀ {r : Outcome} {Ω' : State}, (r, Ω') ∈ S →
        ∃ r₀ Ω₀, (r₀, Ω₀) ∈ S_body ∧ (∀ x : Var, Ω' (.var x) = none ↔ Ω₀ (.var x) = none))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
    Ω s S heval
  · -- reorg
    intro Ω₀ Ω₁ s S hreorg _ ih r Ω' hmem x
    exact (ih hmem x).trans (hreorg.var_none_iff x)
  · -- skip
    intro Ω r Ω' hmem x
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩; exact Iff.rfl
  · -- seq
    intro Ω s₀ s₁ S₀ S _ _ ih₀ ih_cont r Ω' hmem x
    obtain ⟨r₀, Ω₀, hmem₀, hdom'⟩ := ih_cont hmem
    exact (hdom' x).trans (ih₀ hmem₀ x)
  · -- ifTrue
    intro Ω Ω₁ op s₀ s₁ S hcond _ _ ih r Ω' hmem x
    exact (ih hmem x).trans (hcond.var_none_iff x)
  · -- ifFalse
    intro Ω Ω₁ op s₀ s₁ S hcond _ _ ih r Ω' hmem x
    exact (ih hmem x).trans (hcond.var_none_iff x)
  · -- ifSymbolic
    intro Ω Ω₁ op v σ s₀ s₁ S₀ S₁ hcond _ _ _ _ ih₀ ih₁ r Ω' hmem x
    rw [List.mem_append] at hmem
    rcases hmem with hmem₀ | hmem₁
    · exact (ih₀ hmem₀ x).trans ((State.substSym_apply_eq_none_iff Ω₁ σ .true (.var x)).trans (hcond.var_none_iff x))
    · exact (ih₁ hmem₁ x).trans ((State.substSym_apply_eq_none_iff Ω₁ σ .false (.var x)).trans (hcond.var_none_iff x))
  · -- matchSum
    intro Ω p s₀ s₁ s v S _ _ _ ih r Ω' hmem x
    exact ih hmem x
  · -- matchSymbolic
    intro Ω p v σ σ₀ σ₁ τ₀ τ₁ s₀ s₁ S₀ S₁ _ _ _ _ _ _ ih₀ ih₁ r Ω' hmem x
    rw [List.mem_append] at hmem
    rcases hmem with hmem₀ | hmem₁
    · exact (ih₀ hmem₀ x).trans (State.substSym_apply_eq_none_iff Ω σ (.left (.sym σ₀ τ₀) τ₁) (.var x))
    · exact (ih₁ hmem₁ x).trans (State.substSym_apply_eq_none_iff Ω σ (.right (.sym σ₁ τ₁) τ₀) (.var x))
  · -- output
    intro Ω p v v' _ _ r Ω' hmem x
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩; exact Iff.rfl
  · -- assign
    intro Ω Ω₁ Ω₂ p rv h v v_p u hrv _ hlook _ hupd _ _ _ _ _ _ _ r Ω' hmem x
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩
    have hset : (Ω₂.set (.unnamed u) v_p) (.var x) = Ω₂ (.var x) := by
      simp [State.set_apply]
    rw [hset]
    exact (State.update_eq_none_iff hlook hupd (.var x)).trans (hrv.var_none_iff x)
  · -- ret
    intro Ω r Ω' hmem x
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩; exact Iff.rfl
  · -- panic
    intro Ω r Ω' hmem x
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩; exact Iff.rfl
  · -- brk
    intro Ω i r Ω' hmem x
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩; exact Iff.rfl
  · -- cont
    intro Ω i r Ω' hmem x
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩; exact Iff.rfl
  · -- loop
    intro Ω s S_body S _ _ ih_body ih_cont r Ω' hmem x
    obtain ⟨r₀, Ω₀, hmem₀, hdom'⟩ := ih_cont hmem
    exact (hdom' x).trans (ih_body hmem₀ x)
  · -- callSymbolic
    intro Ω₀ Ω_n Ω_abs Ω₁ dest fnName args fd argVals As v_out v_p h u
      _ hargs _ habs _ hlook _ hupd _ _ _ _ _ _ _ _ _ r Ω' hmem x
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩
    have hset : (Ω₁.set (.unnamed u) v_p) (.var x) = Ω₁ (.var x) := by
      simp [State.set_apply]
    rw [hset]
    have hupd_dom := State.update_eq_none_iff hlook hupd (.var x)
    rw [habs, State.pushAbsList_apply] at hupd_dom
    exact hupd_dom.trans (hargs.var_none_iff x)
  · -- join
    intro Ω s S₀ S _ _ hback ih r Ω' hmem x
    obtain ⟨Ω₀, hmem₀, hrel⟩ := hback r Ω' hmem
    exact (hrel.var_eq_none_iff x).symm.trans (ih hmem₀ x)
  · -- loopFixpoint
    intro Ω₀ Ω_inv s S_body S_exit S hinit _ _ hexit _ ih_body ih_cont r Ω' hmem x
    obtain ⟨r₀, Ω₁, hmem_e, hdom₁⟩ := ih_cont hmem
    exact (hdom₁ x).trans ((ih_body (hexit r₀ Ω₁ hmem_e) x).trans (hinit.var_eq_none_iff x).symm)
  · -- postReorg
    intro Ω s S₀ S _ _ hback ih r Ω' hmem x
    obtain ⟨Ω₀, hmem₀, hreorg⟩ := hback r Ω' hmem
    exact (hreorg.var_none_iff x).trans (ih hmem₀ x)
  · -- SymEvalCont.nil
    intro s₁ r Ω' hmem; simp at hmem
  · -- SymEvalCont.consUnit
    intro Ω rest S₁ S_rest s₁ _ _ ih₁ ih_rest r Ω' hmem
    rw [List.mem_append] at hmem
    rcases hmem with hmem₁ | hmem_rest
    · exact ⟨.unit, Ω, List.mem_cons_self .., ih₁ hmem₁⟩
    · obtain ⟨r₀, Ω₀, hmem₀, hdom⟩ := ih_rest hmem_rest
      exact ⟨r₀, Ω₀, List.mem_cons_of_mem _ hmem₀, hdom⟩
  · -- SymEvalCont.consNonUnit
    intro r₁ Ω rest S_rest s₁ _ _ ih_rest r Ω' hmem
    rw [List.mem_cons] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | htail
    · exact ⟨r₁, Ω, List.mem_cons_self .., fun _ => Iff.rfl⟩
    · obtain ⟨r₀, Ω₀, hmem₀, hdom⟩ := ih_rest htail
      exact ⟨r₀, Ω₀, List.mem_cons_of_mem _ hmem₀, hdom⟩
  · -- SymEvalLoopCont.nil
    intro s r Ω' hmem; simp at hmem
  · -- SymEvalLoopCont.consBreakInner
    intro Ω rest S_rest s _ ih_rest r Ω' hmem
    rw [List.mem_cons] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | htail
    · exact ⟨.brk 0, Ω, List.mem_cons_self .., fun _ => Iff.rfl⟩
    · obtain ⟨r₀, Ω₀, hmem₀, hdom⟩ := ih_rest htail
      exact ⟨r₀, Ω₀, List.mem_cons_of_mem _ hmem₀, hdom⟩
  · -- SymEvalLoopCont.consBreakOuter
    intro i Ω rest S_rest s _ ih_rest r Ω' hmem
    rw [List.mem_cons] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | htail
    · exact ⟨.brk (i + 1), Ω, List.mem_cons_self .., fun _ => Iff.rfl⟩
    · obtain ⟨r₀, Ω₀, hmem₀, hdom⟩ := ih_rest htail
      exact ⟨r₀, Ω₀, List.mem_cons_of_mem _ hmem₀, hdom⟩
  · -- SymEvalLoopCont.consContinueInner
    intro Ω rest S_loop S_rest s _ _ ih_loop ih_rest r Ω' hmem
    rw [List.mem_append] at hmem
    rcases hmem with hmem_loop | hmem_rest
    · exact ⟨.cont 0, Ω, List.mem_cons_self .., ih_loop hmem_loop⟩
    · obtain ⟨r₀, Ω₀, hmem₀, hdom⟩ := ih_rest hmem_rest
      exact ⟨r₀, Ω₀, List.mem_cons_of_mem _ hmem₀, hdom⟩
  · -- SymEvalLoopCont.consContinueOuter
    intro i Ω rest S_rest s _ ih_rest r Ω' hmem
    rw [List.mem_cons] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | htail
    · exact ⟨.cont (i + 1), Ω, List.mem_cons_self .., fun _ => Iff.rfl⟩
    · obtain ⟨r₀, Ω₀, hmem₀, hdom⟩ := ih_rest htail
      exact ⟨r₀, Ω₀, List.mem_cons_of_mem _ hmem₀, hdom⟩
  · -- SymEvalLoopCont.consPanic
    intro Ω rest S_rest s _ ih_rest r Ω' hmem
    rw [List.mem_cons] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | htail
    · exact ⟨.panic, Ω, List.mem_cons_self .., fun _ => Iff.rfl⟩
    · obtain ⟨r₀, Ω₀, hmem₀, hdom⟩ := ih_rest htail
      exact ⟨r₀, Ω₀, List.mem_cons_of_mem _ hmem₀, hdom⟩
  · -- SymEvalLoopCont.consReturn
    intro Ω rest S_rest s _ ih_rest r Ω' hmem
    rw [List.mem_cons] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | htail
    · exact ⟨.ret, Ω, List.mem_cons_self .., fun _ => Iff.rfl⟩
    · obtain ⟨r₀, Ω₀, hmem₀, hdom⟩ := ih_rest htail
      exact ⟨r₀, Ω₀, List.mem_cons_of_mem _ hmem₀, hdom⟩

theorem MergeAbs.containsLoanShr_of_cancelled_shared {A₀ A₁ A : RegionAbs} {ℓ : Loan}
    (hm : MergeAbs A₀ A₁ A)
    (h1 : A₁.containsBorrowShrRes ℓ = Bool.true)
    (hA : A.containsBorrowShrRes ℓ = Bool.false) :
    A₀.containsLoanShr ℓ = Bool.true := by
  induction hm with
  | union B₀ B₁ _ =>
    simp only [RegionAbs.containsBorrowShrRes, List.any_append, Bool.or_eq_false_iff] at hA
    unfold RegionAbs.containsBorrowShrRes at h1; rw [hA.2] at h1; cases h1
  | @mutCancel B₀ B₁ B ℓ' τ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ ih =>
    have hc : ({ B₁ with vals := pre₁ ++ suf₁ } : RegionAbs).containsBorrowShrRes ℓ = true := by
      simp only [RegionAbs.containsBorrowShrRes, hvals₁, List.any_append, List.any_cons, List.any_nil,
        Val.containsBorrowShrRes, Bool.or_false] at h1 ⊢
      exact h1
    have h₀ := ih hc hA
    simp only [RegionAbs.containsLoanShr, hvals₀, List.any_append, List.any_cons, List.any_nil,
      Val.containsLoanShr, Bool.or_false] at h₀ ⊢
    exact h₀
  | @sharedCancel B₀ B₁ B ℓ' τ v pre₁ suf₁ hloan hvals₁ _ ih =>
    by_cases hEq : ℓ == ℓ'
    · simp only [RegionAbs.containsLoanShr, List.any_eq_true]
      exact ⟨.loanShr ℓ' v, hloan, by simp [Val.containsLoanShr, hEq]⟩
    · have hc : ({ B₁ with vals := pre₁ ++ suf₁ } : RegionAbs).containsBorrowShrRes ℓ = true := by
        simp only [RegionAbs.containsBorrowShrRes, hvals₁, List.any_append, List.any_cons, List.any_nil,
          Val.containsBorrowShrRes, hEq, Bool.or_false] at h1 ⊢
        exact h1
      exact ih hc hA

structure CallFrameSubst (sub : IdSubst) (Ω_init Ω_f : State) : Prop where
  inj : sub.Injective
  var_eq : sub.var = id
  freshSym : ∀ σ : SymId, Ω_f.FreshSym (sub.sym σ)
  freshAbsId : ∀ absId : AbsId, Ω_f.FreshAbsId (sub.absId absId)
  freshUnnamed : ∀ u : Unnamed, Ω_f (.unnamed (sub.unnamed u)) = none
  disj_var : ∀ x : Var, Ω_f (.var x) = none ∨ Ω_init (.var x) = none
  extBorrow : ∀ ℓ : Loan, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω_init
  noLoanShr_f_of_borrowMut : ∀ ℓ : Loan, Ω_init.containsBorrowMut ℓ = true → ¬ Ω_f.containsLoanShr (sub.loan ℓ)
  noLoanMut_f_of_borrowShrRes : ∀ ℓ : Loan, Ω_init.containsBorrowShrRes ℓ = true → ¬ Ω_f.containsLoanMut (sub.loan ℓ)
  noBorrowMut_f : ∀ ℓ : Loan, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ¬ Ω_f.containsBorrowMut (sub.loan ℓ)
  noBorrowShrRes_f_of_borrowMut : ∀ ℓ : Loan, Ω_init.containsBorrowMut ℓ = true → ¬ Ω_f.containsBorrowShrRes (sub.loan ℓ)

theorem CallFrameSubst.disjoint {sub : IdSubst} {Ω_init Ω_f Ω₁ : State}
    (hcall : CallFrameSubst sub Ω_init Ω_f)
    (hdom : ∀ x : Var, Ω₁ (.var x) = none ↔ Ω_init (.var x) = none) :
    Ω_f.Disjoint (Ω₁.applySubst sub) := by
  refine ⟨fun id' => ?_, fun absId' => ?_⟩
  · cases id' with
    | var x =>
      rcases hcall.disj_var x with hf | hl
      · exact Or.inl hf
      · right
        have h₁ : Ω₁ (.var x) = none := (hdom x).mpr hl
        have h := Ω₁.applySubst_apply hcall.inj (.var x)
        simp only [IdSubst.applyIdent, hcall.var_eq, id_eq, h₁, Option.map_none] at h
        exact h
    | unnamed u' =>
      cases hget : (Ω₁.applySubst sub) (.unnamed u') with
      | none => exact Or.inr rfl
      | some w =>
        obtain ⟨i₀, _, hi₀, _, _⟩ := State.applySubst_apply_of_some hcall.inj hget
        cases i₀ with
        | var x₀ => simp [IdSubst.applyIdent] at hi₀
        | unnamed u₀ =>
          simp only [IdSubst.applyIdent, Ident.unnamed.injEq] at hi₀
          subst hi₀
          exact Or.inl (hcall.freshUnnamed u₀)
  · by_cases hex : ∃ A ∈ Ω₁.abs, sub.absId A.absId = absId'
    · obtain ⟨A, _, rfl⟩ := hex
      exact Or.inl (hcall.freshAbsId A.absId)
    · right
      rintro ⟨A', hA', hEq⟩
      simp only [State.applySubst_abs, List.mem_map] at hA'
      obtain ⟨A, hA, rfl⟩ := hA'
      exact hex ⟨A, hA, hEq⟩
theorem CallFrameSubst.freshLoan_of_fresh {sub : IdSubst} {Ω_init Ω_f Ω : State}
    (_hcall : CallFrameSubst sub Ω_init Ω_f)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω)
    {ℓ : Loan} (hf : Ω.FreshLoan ℓ) : Ω_f.FreshLoan (sub.loan ℓ) := by
  by_cases hnot : Ω_f.FreshLoan (sub.loan ℓ)
  · exact hnot
  · exact False.elim (ExtBorrowInv.not_freshLoan (hinv ℓ hnot) hf)

theorem CallFrameSubst.freshLoan_of_loanMut {sub : IdSubst} {Ω_init Ω_f Ω : State}
    (_hcall : CallFrameSubst sub Ω_init Ω_f)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω)
    {ℓ : Loan} (hf : Ω.containsLoanMut ℓ = true) : Ω_f.FreshLoan (sub.loan ℓ) := by
  by_cases hnot : Ω_f.FreshLoan (sub.loan ℓ)
  · exact hnot
  · have hf_false := (hinv ℓ hnot).2.1
    rw [hf] at hf_false
    contradiction

theorem CallFrameSubst.not_containsLoanShr_f_of_loanShr {sub : IdSubst} {Ω_init Ω_f Ω : State}
    (_hcall : CallFrameSubst sub Ω_init Ω_f)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω)
    {ℓ : Loan} (hf : Ω.containsLoanShr ℓ = true) : ¬ Ω_f.containsLoanShr (sub.loan ℓ) := by
  by_cases hnot : Ω_f.FreshLoan (sub.loan ℓ)
  · exact State.not_containsLoanShr_of_freshLoan hnot
  · have hf_false := (hinv ℓ hnot).2.2.1
    rw [hf] at hf_false
    contradiction

theorem CallFrameSubst.not_containsLoanMut_f_of_loanShr {sub : IdSubst} {Ω_init Ω_f Ω : State}
    (_hcall : CallFrameSubst sub Ω_init Ω_f)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω)
    {ℓ : Loan} (hf : Ω.containsLoanShr ℓ = true) : ¬ Ω_f.containsLoanMut (sub.loan ℓ) := by
  by_cases hnot : Ω_f.FreshLoan (sub.loan ℓ)
  · exact State.not_containsLoanMut_of_freshLoan hnot
  · have hf_false := (hinv ℓ hnot).2.2.1
    rw [hf] at hf_false
    contradiction

theorem CallFrameSubst.not_containsBorrowMut_f_of_loanShr {sub : IdSubst} {Ω_init Ω_f Ω : State}
    (_hcall : CallFrameSubst sub Ω_init Ω_f)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω)
    {ℓ : Loan} (hf : Ω.containsLoanShr ℓ = true) : ¬ Ω_f.containsBorrowMut (sub.loan ℓ) := by
  by_cases hnot : Ω_f.FreshLoan (sub.loan ℓ)
  · exact State.not_containsBorrowMut_of_freshLoan hnot
  · have hf_false := (hinv ℓ hnot).2.2.1
    rw [hf] at hf_false
    contradiction

theorem CallFrameSubst.not_containsBorrowShrRes_f_of_loanShr {sub : IdSubst} {Ω_init Ω_f Ω : State}
    (_hcall : CallFrameSubst sub Ω_init Ω_f)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω)
    {ℓ : Loan} (hf : Ω.containsLoanShr ℓ = true) : ¬ Ω_f.containsBorrowShrRes (sub.loan ℓ) := by
  by_cases hnot : Ω_f.FreshLoan (sub.loan ℓ)
  · exact State.not_containsBorrowShrRes_of_freshLoan hnot
  · have hf_false := (hinv ℓ hnot).2.2.1
    rw [hf] at hf_false
    contradiction

theorem CallFrameSubst.not_containsLoanShr_f_of_borrowMut {sub : IdSubst} {Ω_init Ω_f : State}
    (hcall : CallFrameSubst sub Ω_init Ω_f) {ℓ : Loan} (h : Ω_init.containsBorrowMut ℓ = true) :
    ¬ Ω_f.containsLoanShr (sub.loan ℓ) := by
  exact hcall.noLoanShr_f_of_borrowMut ℓ h

theorem CallFrameSubst.not_containsLoanMut_f_of_borrowShrRes {sub : IdSubst} {Ω_init Ω_f : State}
    (hcall : CallFrameSubst sub Ω_init Ω_f) {ℓ : Loan} (h : Ω_init.containsBorrowShrRes ℓ = true) :
    ¬ Ω_f.containsLoanMut (sub.loan ℓ) := by
  exact hcall.noLoanMut_f_of_borrowShrRes ℓ h

theorem CallFrameSubst.not_containsBorrowMut_f {sub : IdSubst} {Ω_init Ω_f : State}
    (hcall : CallFrameSubst sub Ω_init Ω_f) (ℓ : Loan) :
    ¬ Ω_f.containsBorrowMut (sub.loan ℓ) := by
  by_cases h : Ω_f.FreshLoan (sub.loan ℓ)
  · exact State.not_containsBorrowMut_of_freshLoan h
  · exact hcall.noBorrowMut_f ℓ h

theorem CallFrameSubst.not_containsBorrowShrRes_f_of_borrowMut {sub : IdSubst} {Ω_init Ω_f : State}
    (hcall : CallFrameSubst sub Ω_init Ω_f) (ℓ : Loan) (h_mut : Ω_init.containsBorrowMut ℓ = true) :
    ¬ Ω_f.containsBorrowShrRes (sub.loan ℓ) := by
  by_cases hfresh : Ω_f.FreshLoan (sub.loan ℓ)
  · exact State.not_containsBorrowShrRes_of_freshLoan hfresh
  · exact hcall.noBorrowShrRes_f_of_borrowMut ℓ h_mut

theorem CallFrameSubst.freshLoan_of_abs_loanMut {sub : IdSubst} {Ω_init Ω_f Ω : State}
    (_hcall : CallFrameSubst sub Ω_init Ω_f)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω)
    {ℓ : Loan} {A : RegionAbs} (hA : Ω.findAbs? A.absId = some A) (hf : A.containsLoanMut ℓ = true) :
    Ω_f.FreshLoan (sub.loan ℓ) := by
  by_cases hnot : Ω_f.FreshLoan (sub.loan ℓ)
  · exact hnot
  · exact False.elim ((hinv ℓ hnot).2.1 (Or.inr ⟨A, List.mem_of_find?_eq_some hA, hf⟩))

theorem CallFrameSubst.freshLoan_of_abs_loanShr {sub : IdSubst} {Ω_init Ω_f Ω : State}
    (_hcall : CallFrameSubst sub Ω_init Ω_f)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω)
    {ℓ : Loan} {A : RegionAbs} (hA : Ω.findAbs? A.absId = some A) (hf : A.containsLoanShr ℓ = true) :
    Ω_f.FreshLoan (sub.loan ℓ) := by
  by_cases hnot : Ω_f.FreshLoan (sub.loan ℓ)
  · exact hnot
  · exact False.elim ((hinv ℓ hnot).2.2.1 (Or.inr ⟨A, List.mem_of_find?_eq_some hA, hf⟩))

theorem CallFrameSubst.freshLoan_of_env_loanMut {sub : IdSubst} {Ω_init Ω_f Ω : State}
    (_hcall : CallFrameSubst sub Ω_init Ω_f)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω)
    {ℓ : Loan} {id : Ident} {v : Val} (hid : Ω id = some v) (hf : v.containsLoanMut ℓ = true) :
    Ω_f.FreshLoan (sub.loan ℓ) := by
  by_cases hnot : Ω_f.FreshLoan (sub.loan ℓ)
  · exact hnot
  · exact False.elim ((hinv ℓ hnot).2.1 (Or.inl ⟨id, v, hid, hf⟩))

theorem CallFrameSubst.freshLoan_of_env_loanShr {sub : IdSubst} {Ω_init Ω_f Ω : State}
    (_hcall : CallFrameSubst sub Ω_init Ω_f)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω)
    {ℓ : Loan} {id : Ident} {v : Val} (hid : Ω id = some v) (hf : v.containsLoanShr ℓ = true) :
    Ω_f.FreshLoan (sub.loan ℓ) := by
  by_cases hnot : Ω_f.FreshLoan (sub.loan ℓ)
  · exact hnot
  · exact False.elim ((hinv ℓ hnot).2.2.1 (Or.inl ⟨id, v, hid, hf⟩))

theorem CallFrameSubst.freshLoan_of_lookup_loanMut {sub : IdSubst} {Ω_init Ω_f Ω : State}
    (_hcall : CallFrameSubst sub Ω_init Ω_f)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω)
    {ℓ : Loan} {h : Hole} {v : Val} (hlook : Ω.lookup h = some v) (hf : v.containsLoanMut ℓ = true) :
    Ω_f.FreshLoan (sub.loan ℓ) := by
  by_cases hnot : Ω_f.FreshLoan (sub.loan ℓ)
  · exact hnot
  · exact False.elim ((hinv ℓ hnot).2.1 (State.containsLoanMut_of_lookup_val hlook hf))

theorem CallFrameSubst.freshLoan_of_lookup_loanShr {sub : IdSubst} {Ω_init Ω_f Ω : State}
    (_hcall : CallFrameSubst sub Ω_init Ω_f)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω)
    {ℓ : Loan} {h : Hole} {v : Val} (hlook : Ω.lookup h = some v) (hf : v.containsLoanShr ℓ = true) :
    Ω_f.FreshLoan (sub.loan ℓ) := by
  by_cases hnot : Ω_f.FreshLoan (sub.loan ℓ)
  · exact hnot
  · exact False.elim ((hinv ℓ hnot).2.2.1 (State.containsLoanShr_of_lookup_val hlook hf))

theorem CallFrameSubst.freshLoan_of_lookup_loanMut_exact {sub : IdSubst} {Ω_init Ω_f Ω : State}
    (hcall : CallFrameSubst sub Ω_init Ω_f)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω)
    {ℓ : Loan} {h : Hole} {τ : Ty} (hlook : Ω.lookup h = some (.loanMut ℓ τ)) :
    Ω_f.FreshLoan (sub.loan ℓ) := by
  apply hcall.freshLoan_of_lookup_loanMut hinv hlook
  simp [Val.containsLoanMut]

theorem CallFrameSubst.freshLoan_of_lookup_loanShr_exact {sub : IdSubst} {Ω_init Ω_f Ω : State}
    (hcall : CallFrameSubst sub Ω_init Ω_f)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω)
    {ℓ : Loan} {h : Hole} {v : Val} (hlook : Ω.lookup h = some (.loanShr ℓ v)) :
    Ω_f.FreshLoan (sub.loan ℓ) := by
  apply hcall.freshLoan_of_lookup_loanShr hinv hlook
  simp [Val.containsLoanShr]

theorem CallFrameSubst.freshLoan_of_applySubst {sub : IdSubst} {Ω_init Ω_f Ω : State}
    (hcall : CallFrameSubst sub Ω_init Ω_f)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω)
    {ℓ : Loan} (hfresh : (Ω.applySubst sub).FreshLoan (sub.loan ℓ)) :
    Ω_f.FreshLoan (sub.loan ℓ) := by
  have hf : Ω.FreshLoan ℓ := mt (State.containsLoan_applySubst_iff hcall.inj Ω ℓ).mpr hfresh
  exact hcall.freshLoan_of_fresh hinv hf

theorem CallFrameSubst.freshLoan_of_validSubstLoan {sub : IdSubst} {Ω_init Ω_f Ω : State}
    (_hcall : CallFrameSubst sub Ω_init Ω_f)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω)
    {ℓ : Loan} (hvalid : Ω.ValidSubstLoan ℓ) :
    Ω_f.FreshLoan (sub.loan ℓ) := by
  by_cases hnot : Ω_f.FreshLoan (sub.loan ℓ)
  · exact hnot
  · have hc := hinv ℓ hnot
    rcases hvalid with ⟨hlm, _⟩ | ⟨hls, _⟩
    · exact False.elim (hc.2.1 hlm)
    · exact False.elim (hc.2.2.1 hls)

macro "solve_borrow_f" : tactic => `(tactic| (
  first
  | apply CallFrameSubst.freshLoan_of_fresh <;> solve_by_elim
  | apply CallFrameSubst.freshLoan_of_loanMut <;> solve_by_elim
  | apply CallFrameSubst.freshLoan_of_abs_loanMut <;> solve_by_elim
  | apply CallFrameSubst.freshLoan_of_abs_loanShr <;> solve_by_elim
  | apply CallFrameSubst.freshLoan_of_env_loanMut <;> solve_by_elim
  | apply CallFrameSubst.freshLoan_of_env_loanShr <;> solve_by_elim
  | apply CallFrameSubst.freshLoan_of_lookup_loanMut_exact <;> solve_by_elim
  | apply CallFrameSubst.freshLoan_of_lookup_loanShr_exact <;> solve_by_elim
  | apply CallFrameSubst.freshLoan_of_applySubst <;> solve_by_elim
  | apply CallFrameSubst.freshLoan_of_validSubstLoan <;> solve_by_elim
  | apply CallFrameSubst.not_containsLoanShr_f_of_loanShr <;> solve_by_elim
  | apply CallFrameSubst.not_containsLoanMut_f_of_loanShr <;> solve_by_elim
  | apply CallFrameSubst.not_containsBorrowMut_f_of_loanShr <;> solve_by_elim
  | apply CallFrameSubst.not_containsBorrowShrRes_f_of_loanShr <;> solve_by_elim
  | apply CallFrameSubst.not_containsLoanShr_f_of_borrowMut <;> solve_by_elim
  | apply CallFrameSubst.not_containsLoanMut_f_of_borrowShrRes <;> solve_by_elim
  | apply CallFrameSubst.not_containsBorrowMut_f <;> solve_by_elim
  | apply CallFrameSubst.not_containsBorrowShrRes_f <;> solve_by_elim
))

-- FIXME: Adapted from Hole.uniqueAbsIn_frame_applySubst_of_callFrame. CallFrameSubst should later be unified with CallFrameSubst.
theorem Hole.uniqueAbsIn_frame_applySubst_of_callFrame {sub : IdSubst} {Ω_l Ω_f Ω_a : State}
    (havoid : CallFrameSubst sub Ω_l Ω_f) {h : Hole} (huniq : h.UniqueAbsIn Ω_a) :
    (h.applySubst sub).UniqueAbsIn (Ω_f.union (Ω_a.applySubst sub)) := by
  unfold Hole.UniqueAbsIn at huniq ⊢
  rw [Hole.absId?_applySubst]
  cases ha : h.absId? with
  | none => trivial
  | some a =>
    rw [ha] at huniq
    simp only [Option.map_some]
    rw [State.uniqueAbsAt_union_right (havoid.freshAbsId a)]
    exact (State.uniqueAbsAt_applySubst havoid.inj Ω_a a).mpr huniq

-- FIXME: Adapted from SharedReborrowVal.frame_applySubst_of_callFrame. CallFrameSubst should later be unified with CallFrameSubst.
theorem SharedReborrowVal.frame_applySubst_of_callFrame {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : CallFrameSubst sub Ω_l Ω_f)
    {Ω_a : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω_a v v_k v_f splits) :
    SharedReborrowVal (Ω_f.union (Ω_a.applySubst sub))
      (v.applySubst sub) (v_k.applySubst sub) (v_f.applySubst sub)
      (splits.map (fun p => (sub.loan p.1, sub.loan p.2))) := by
  have hinj := havoid.inj
  induction h with
  | lit l => exact .lit l
  | borrowShr ℓ τ => exact .borrowShr (sub.loan ℓ) τ
  | sym hplain hfresh hsize hty =>
    exact .sym (by simpa using hplain)
      (State.FreshSym.union (havoid.freshSym _) (hfresh.applySubst hinj))
      (by simpa using hsize) (by simp [hty])
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | @pair a a_k a_f b b_k b_f _ _ _ _ hdisj ih₁ ih₂ =>
    rw [List.map_append]
    refine .pair ih₁ ih₂ (fun σ' => ?_)
    by_cases hcon : (a_f.applySubst sub).containsSym σ' = Bool.true
    · obtain ⟨σ, rfl, hσ⟩ := Val.containsSym_of_applySubst hcon
      rcases hdisj σ with h₁ | h₂
      · rw [h₁] at hσ; cases hσ
      · right; rwa [Val.containsSym_applySubst hinj.sym]
    · left; exact Bool.not_eq_true _ |>.mp hcon
  | loanShr_keep _ ih => exact .loanShr_keep ih
  | loanShr_fresh _ ih => exact .loanShr_fresh ih
  | loanShr_split_keep _ ih => exact .loanShr_split_keep ih
  | loanShr_split_fresh _ ih => exact .loanShr_split_fresh ih

-- FIXME: Adapted from RewriteBorrowShr.frame_applySubst_of_callFrame. CallFrameSubst should later be unified with CallFrameSubst.
theorem RewriteBorrowShr.frame_applySubst_of_callFrame {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : CallFrameSubst sub Ω_l Ω_f)
    {ℓ₀ ℓ₁ : Loan} {Ω_a Ω_b : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω_a Ω_b)
    (hdom : ∀ x : Var, Ω_a (.var x) = none ↔ Ω_l (.var x) = none) :
    RewriteBorrowShr (sub.loan ℓ₀) (sub.loan ℓ₁)
      (Ω_f.union (Ω_a.applySubst sub)) (Ω_f.union (Ω_b.applySubst sub)) := by
  have hinj := havoid.inj
  induction hrew with
  | refl => exact .refl _
  | @step Ω_mid Ω_next h τ hprev hlook hupd huniq ih =>
    have hdom_mid : ∀ x : Var, Ω_mid (.var x) = none ↔ Ω_l (.var x) = none :=
      fun x => (hprev.eq_none_iff (.var x)).symm.trans (hdom x)
    have hdisj := havoid.disjoint hdom_mid
    have hlook_sub : (Ω_mid.applySubst sub).lookup (h.applySubst sub) =
        some (.borrowShr (sub.loan ℓ₀) τ) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd_sub := State.update_applySubst hinj hupd
    exact .step ih (State.lookup_union_right hdisj hlook_sub)
      (State.update_union_right hdisj hlook_sub hupd_sub)
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)

-- FIXME: Adapted from RewriteBorrowShrRes.frame_applySubst_of_callFrame. CallFrameSubst should later be unified with CallFrameSubst.
theorem RewriteBorrowShrRes.frame_applySubst_of_callFrame {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : CallFrameSubst sub Ω_l Ω_f)
    {ℓ₀ ℓ₁ : Loan} {Ω_a Ω_b : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω_a Ω_b)
    (hdom : ∀ x : Var, Ω_a (.var x) = none ↔ Ω_l (.var x) = none) :
    RewriteBorrowShrRes (sub.loan ℓ₀) (sub.loan ℓ₁)
      (Ω_f.union (Ω_a.applySubst sub)) (Ω_f.union (Ω_b.applySubst sub)) := by
  have hinj := havoid.inj
  induction hrew with
  | refl => exact .refl _
  | @stepShr Ω_mid Ω_next h τ hprev hlook hupd huniq ih =>
    have hdom_mid : ∀ x : Var, Ω_mid (.var x) = none ↔ Ω_l (.var x) = none :=
      fun x => (hprev.eq_none_iff (.var x)).symm.trans (hdom x)
    have hdisj := havoid.disjoint hdom_mid
    have hlook_sub : (Ω_mid.applySubst sub).lookup (h.applySubst sub) =
        some (.borrowShr (sub.loan ℓ₀) τ) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd_sub := State.update_applySubst hinj hupd
    exact .stepShr ih (State.lookup_union_right hdisj hlook_sub)
      (State.update_union_right hdisj hlook_sub hupd_sub)
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)
  | @stepRes Ω_mid Ω_next h τ hprev hlook hupd huniq ih =>
    have hdom_mid : ∀ x : Var, Ω_mid (.var x) = none ↔ Ω_l (.var x) = none :=
      fun x => (hprev.eq_none_iff (.var x)).symm.trans (hdom x)
    have hdisj := havoid.disjoint hdom_mid
    have hlook_sub : (Ω_mid.applySubst sub).lookup (h.applySubst sub) =
        some (.borrowRes (sub.loan ℓ₀) τ) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd_sub := State.update_applySubst hinj hupd
    exact .stepRes ih (State.lookup_union_right hdisj hlook_sub)
      (State.update_union_right hdisj hlook_sub hupd_sub)
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)

theorem RewriteBorrowShrList.frame_applySubst_of_callFrame {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : CallFrameSubst sub Ω_l Ω_f)
    {splits : List (Loan × Loan)} {Ω_a Ω_b : State}
    (hrew : RewriteBorrowShrList splits Ω_a Ω_b)
    (hdom : ∀ x : Var, Ω_a (.var x) = none ↔ Ω_l (.var x) = none) :
    RewriteBorrowShrList (splits.map (fun p => (sub.loan p.1, sub.loan p.2)))
      (Ω_f.union (Ω_a.applySubst sub)) (Ω_f.union (Ω_b.applySubst sub)) := by
  induction hrew with
  | nil => exact .nil _
  | cons hhead _ ih =>
    exact .cons (hhead.frame_applySubst_of_callFrame havoid hdom)
      (ih (fun x => (hhead.eq_none_iff (.var x)).symm.trans (hdom x)))

-- FIXME: Adapted from StateRel.frame_applySubst_of_callFrame. CallFrameSubst should later be unified with CallFrameSubst.
theorem StateRel.frame_applySubst_of_callFrame {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : CallFrameSubst sub Ω_l Ω_f)
    {Ω₁ Ω₂ : State} (hrel : StateRel Ω₁ Ω₂)
    (hdom : ∀ x : Var, Ω₁ (.var x) = none ↔ Ω_l (.var x) = none)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω₁) :
    StateRel (Ω_f.union (Ω₁.applySubst sub)) (Ω_f.union (Ω₂.applySubst sub)) := by
  have hinj := havoid.inj
  induction hrel with
  | refl Ω =>
    exact StateRel.refl _
  | @trans Ω_a Ω_mid Ω_b h₁ _ ih₁ ih₂ =>
    have hdom_mid : ∀ x : Var, Ω_mid (.var x) = none ↔ Ω_l (.var x) = none :=
      fun x => (h₁.var_eq_none_iff x).symm.trans (hdom x)
    exact StateRel.trans (ih₁ hdom hinv) (ih₂ hdom_mid (fun ℓ hnot => ExtBorrowInv.of_stateRel h₁ (hinv ℓ hnot)))
  | @toSymbolic Ω_a Ω_b h v σ τ hlook hplain hfresh hupd hsize hty huniq =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub : (Ω_a.applySubst sub).lookup (h.applySubst sub) = some (v.applySubst sub) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd_sub : (Ω_a.applySubst sub).update (h.applySubst sub) (.sym (sub.sym σ) τ) =
        some (Ω_b.applySubst sub) :=
      State.update_applySubst hinj hupd
    have hlook_u := State.lookup_union_right hdisj hlook_sub
    have hupd_u := State.update_union_right hdisj hlook_sub hupd_sub
    have hfresh_u := State.FreshSym.union (havoid.freshSym σ) (hfresh.applySubst hinj)
    exact StateRel.toSymbolic hlook_u (by simp [hplain]) hfresh_u hupd_u (by simp [hsize]) (by simp [hty])
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)
  | @moveValue Ω_a Ω_mid h v u τ hlook hnoOuter hnotInBor hnotInAbs hupd hfresh hsize hnotBot hty =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub : (Ω_a.applySubst sub).lookup (h.applySubst sub) = some (v.applySubst sub) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd_sub : (Ω_a.applySubst sub).update (h.applySubst sub) (.bot τ) =
        some (Ω_mid.applySubst sub) :=
      State.update_applySubst hinj hupd
    have hlook_u := State.lookup_union_right hdisj hlook_sub
    have hupd_u := State.update_union_right hdisj hlook_sub hupd_sub
    have hfresh_sub : (Ω_mid.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      simpa [IdSubst.applyIdent, hfresh] using Ω_mid.applySubst_apply hinj (.unnamed u)
    have hfresh_u : (Ω_f.union (Ω_mid.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      simp [hfresh_sub, havoid.freshUnnamed u]
    rw [State.applySubst_set hinj, IdSubst.applyIdent, State.union_set_right]
    exact StateRel.moveValue hlook_u (by simp [hnoOuter]) (by simp [hnotInBor]) (by simp [hnotInAbs])
      hupd_u hfresh_u (by simp [hsize]) (by simpa using hnotBot) (by simpa [Val.applySubst_ty] using hty)
  | @toAbs Ω_a u v As hlook htoAbs hnodup hfresh =>
    have hlook_sub : (Ω_a.applySubst sub) (.unnamed (sub.unnamed u)) = some (v.applySubst sub) := by
      simpa [IdSubst.applyIdent, hlook] using Ω_a.applySubst_apply hinj (.unnamed u)
    have hlook_u : (Ω_f.union (Ω_a.applySubst sub)) (.unnamed (sub.unnamed u)) = some (v.applySubst sub) :=
      State.union_apply_of_right_some hlook_sub
    rw [State.applySubst_pushAbsList, State.applySubst_erase hinj, IdSubst.applyIdent,
      State.union_pushAbsList_right, State.union_erase_right (havoid.freshUnnamed u)]
    refine StateRel.toAbs hlook_u (htoAbs.applySubst hinj) ?_ ?_
    · have hcomp : RegionAbs.absId ∘ RegionAbs.applySubst sub = sub.absId ∘ RegionAbs.absId := rfl
      rw [List.map_map, hcomp, ← List.map_map]
      exact nodup_map_of_injective hinj.absId hnodup
    · intro A' hA'
      rw [List.mem_map] at hA'
      obtain ⟨A, hA, rfl⟩ := hA'
      exact State.FreshAbsId.union (havoid.freshAbsId A.absId) ((hfresh A hA).applySubst hinj)
  | @mergeAbs Ω_a A₀ A₁ A hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    have hA₀_sub : (Ω_a.applySubst sub).findAbs? (sub.absId A₀.absId) = some (A₀.applySubst sub) := by
      rw [State.findAbs?_applySubst hinj.absId, hA₀]; rfl
    have hA₁_sub : (Ω_a.applySubst sub).findAbs? (sub.absId A₁.absId) = some (A₁.applySubst sub) := by
      rw [State.findAbs?_applySubst hinj.absId, hA₁]; rfl
    have hA₀_u : (Ω_f.union (Ω_a.applySubst sub)).findAbs? (A₀.applySubst sub).absId = some (A₀.applySubst sub) := by
      rw [RegionAbs.applySubst_absId, State.findAbs?_union_right (havoid.freshAbsId A₀.absId)]
      exact hA₀_sub
    have hA₁_u : (Ω_f.union (Ω_a.applySubst sub)).findAbs? (A₁.applySubst sub).absId = some (A₁.applySubst sub) := by
      rw [RegionAbs.applySubst_absId, State.findAbs?_union_right (havoid.freshAbsId A₁.absId)]
      exact hA₁_sub
    have huniq₀_u : (Ω_f.union (Ω_a.applySubst sub)).UniqueAbsAt (A₀.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId, State.uniqueAbsAt_union_right (havoid.freshAbsId A₀.absId)]
      exact (State.uniqueAbsAt_applySubst hinj Ω_a A₀.absId).mpr huniq₀
    have huniq₁_u : (Ω_f.union (Ω_a.applySubst sub)).UniqueAbsAt (A₁.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId, State.uniqueAbsAt_union_right (havoid.freshAbsId A₁.absId)]
      exact (State.uniqueAbsAt_applySubst hinj Ω_a A₁.absId).mpr huniq₁
    have hrem_eq :
        (((Ω_f.union (Ω_a.applySubst sub)).removeAbs (A₀.applySubst sub).absId).removeAbs (A₁.applySubst sub).absId) =
          Ω_f.union (((Ω_a.removeAbs A₀.absId).removeAbs A₁.absId).applySubst sub) := by
      rw [RegionAbs.applySubst_absId, RegionAbs.applySubst_absId,
        State.union_removeAbs_right (havoid.freshAbsId A₀.absId),
        State.union_removeAbs_right (havoid.freshAbsId A₁.absId),
        State.applySubst_removeAbs hinj.absId, State.applySubst_removeAbs hinj.absId]
    have hfreshAbs_u :
        (((Ω_f.union (Ω_a.applySubst sub)).removeAbs (A₀.applySubst sub).absId).removeAbs (A₁.applySubst sub).absId).FreshAbsId
          (A.applySubst sub).absId := by
      rw [hrem_eq, RegionAbs.applySubst_absId]
      exact State.FreshAbsId.union (havoid.freshAbsId A.absId) (hfreshAbs.applySubst hinj)
    have hnoDupShr_u : ∀ ℓ' : Loan,
        (A₁.applySubst sub).containsBorrowShrRes ℓ' = Bool.true →
        (A.applySubst sub).containsBorrowShrRes ℓ' = Bool.false →
          ¬ (((Ω_f.union (Ω_a.applySubst sub)).removeAbs (A₀.applySubst sub).absId).removeAbs (A₁.applySubst sub).absId).containsLoanShr ℓ' := by
      intro ℓ' h₁ h₂
      obtain ⟨ℓ, rfl, hb₁⟩ := RegionAbs.containsBorrowShrRes_of_applySubst h₁
      rw [RegionAbs.containsBorrowShrRes_applySubst hinj.loan] at h₂
      rw [hrem_eq]
      have hA₀_ls : A₀.containsLoanShr ℓ = true := MergeAbs.containsLoanShr_of_cancelled_shared hmerge hb₁ h₂
      have hfresh_l : Ω_f.FreshLoan (sub.loan ℓ) := CallFrameSubst.freshLoan_of_abs_loanShr havoid hinv hA₀ hA₀_ls
      exact State.not_containsLoanShr_union
        (State.not_containsLoanShr_of_freshLoan hfresh_l)
        (State.not_containsLoanShr_applySubst hinj (hnoDupShr ℓ hb₁ h₂))
    have hnoDupMut_u : ∀ ℓ' : Loan,
        (A₀.applySubst sub).containsLoanMut ℓ' = Bool.true →
        (A.applySubst sub).containsLoanMut ℓ' = Bool.false →
          (((Ω_f.union (Ω_a.applySubst sub)).removeAbs (A₀.applySubst sub).absId).removeAbs (A₁.applySubst sub).absId).FreshLoan ℓ' ∧
          (A.applySubst sub).containsLoan ℓ' = Bool.false := by
      intro ℓ' h₁ h₂
      obtain ⟨ℓ, rfl, hlm₀⟩ := RegionAbs.containsLoanMut_of_applySubst h₁
      rw [RegionAbs.containsLoanMut_applySubst hinj.loan] at h₂
      obtain ⟨hf, hA⟩ := hnoDupMut ℓ hlm₀ h₂
      rw [hrem_eq]
      exact ⟨State.FreshLoan.union (by solve_borrow_f) (hf.applySubst hinj),
        by rwa [RegionAbs.containsLoan_applySubst hinj.loan]⟩
    rw [State.applySubst_pushAbs, State.applySubst_removeAbs hinj.absId, State.applySubst_removeAbs hinj.absId,
      State.union_pushAbs_right,
      ← State.union_removeAbs_right (havoid.freshAbsId A₁.absId),
      ← State.union_removeAbs_right (havoid.freshAbsId A₀.absId)]
    exact StateRel.mergeAbs hA₀_u hA₁_u (fun h => hne (hinj.absId h)) (hmerge.applySubst sub)
      huniq₀_u huniq₁_u hfreshAbs_u hnoDupShr_u hnoDupMut_u
  | @clearAbs Ω_a A hA hempty huniq =>
    have hA_sub : (Ω_a.applySubst sub).findAbs? (sub.absId A.absId) = some (A.applySubst sub) := by
      rw [State.findAbs?_applySubst hinj.absId, hA]; rfl
    have hA_u : (Ω_f.union (Ω_a.applySubst sub)).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      rw [RegionAbs.applySubst_absId, State.findAbs?_union_right (havoid.freshAbsId A.absId)]
      exact hA_sub
    have huniq_u : (Ω_f.union (Ω_a.applySubst sub)).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId, State.uniqueAbsAt_union_right (havoid.freshAbsId A.absId)]
      exact (State.uniqueAbsAt_applySubst hinj Ω_a A.absId).mpr huniq
    rw [State.applySubst_removeAbs hinj.absId, ← State.union_removeAbs_right (havoid.freshAbsId A.absId)]
    exact StateRel.clearAbs hA_u (by simp [RegionAbs.applySubst, hempty]) huniq_u
  | @freshMutLoan Ω_a Ω_mid h v ℓ τ u hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs hty =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub : (Ω_a.applySubst sub).lookup (h.applySubst sub) = some (v.applySubst sub) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd_sub : (Ω_a.applySubst sub).update (h.applySubst sub) (.loanMut (sub.loan ℓ) τ) =
        some (Ω_mid.applySubst sub) :=
      State.update_applySubst hinj hupd
    have hlook_u := State.lookup_union_right hdisj hlook_sub
    have hupd_u := State.update_union_right hdisj hlook_sub hupd_sub
    have hfreshLoan_u := State.FreshLoan.union (by solve_borrow_f) (hfreshLoan.applySubst hinj)
    have hfreshAnon_sub : (Ω_mid.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      simpa [IdSubst.applyIdent, hfreshAnon] using Ω_mid.applySubst_apply hinj (.unnamed u)
    have hfreshAnon_u : (Ω_f.union (Ω_mid.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      simp [hfreshAnon_sub, havoid.freshUnnamed u]
    rw [State.applySubst_set hinj, IdSubst.applyIdent, State.union_set_right]
    exact StateRel.freshMutLoan hlook_u hfreshLoan_u hupd_u hfreshAnon_u (by simp [hsize])
      (by simp [hnotInShr]) (by simp [hnotInAbs]) (by simpa [Val.applySubst_ty] using hty)
  | @freshSharedLoan Ω_a Ω_b h v ℓ hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub : (Ω_a.applySubst sub).lookup (h.applySubst sub) = some (v.applySubst sub) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd_sub : (Ω_a.applySubst sub).update (h.applySubst sub) (.loanShr (sub.loan ℓ) (v.applySubst sub)) =
        some (Ω_b.applySubst sub) :=
      State.update_applySubst hinj hupd
    have hlook_u := State.lookup_union_right hdisj hlook_sub
    have hupd_u := State.update_union_right hdisj hlook_sub hupd_sub
    have hfreshLoan_u := State.FreshLoan.union (by solve_borrow_f) (hfreshLoan.applySubst hinj)
    have hnotLoanShr_u : ∀ ℓ₀ w, v.applySubst sub ≠ .loanShr ℓ₀ w := by
      intro ℓ₀ w heq; cases v <;> simp [Val.applySubst] at heq; exact hnotLoanShr _ _ rfl
    have hnotStepShr_u : ∀ h', h.applySubst sub ≠ .step h' .loanShr := by
      intro h' heq
      cases h with
      | id _ | abs _ _ => simp [Hole.applySubst] at heq
      | step h₀ δ =>
        simp only [Hole.applySubst, Hole.step.injEq] at heq
        exact hnotStepShr h₀ (heq.2 ▸ rfl)
    exact StateRel.freshSharedLoan hlook_u hfreshLoan_u hupd_u hnotLoanShr_u
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq) hnotStepShr_u (by simpa using hcan)
  | @reborrowMutBorrow Ω_a Ω_mid h ℓ₀ ℓ₁ v τ u hlook hfreshLoan hupd hfreshAnon hsize huniq hty =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub : (Ω_a.applySubst sub).lookup (h.applySubst sub) =
        some (.borrowMut (sub.loan ℓ₀) (v.applySubst sub)) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd_sub : (Ω_a.applySubst sub).update (h.applySubst sub) (.borrowMut (sub.loan ℓ₁) (v.applySubst sub)) =
        some (Ω_mid.applySubst sub) :=
      State.update_applySubst hinj hupd
    have hlook_u := State.lookup_union_right hdisj hlook_sub
    have hupd_u := State.update_union_right hdisj hlook_sub hupd_sub
    have hfreshLoan_u := State.FreshLoan.union (by solve_borrow_f) (hfreshLoan.applySubst hinj)
    have hfreshAnon_sub : (Ω_mid.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      simpa [IdSubst.applyIdent, hfreshAnon] using Ω_mid.applySubst_apply hinj (.unnamed u)
    have hfreshAnon_u : (Ω_f.union (Ω_mid.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      simp [hfreshAnon_sub, havoid.freshUnnamed u]
    rw [State.applySubst_set hinj, IdSubst.applyIdent, State.union_set_right]
    exact StateRel.reborrowMutBorrow hlook_u hfreshLoan_u hupd_u hfreshAnon_u (by simp [hsize])
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)
      (by simpa [Val.applySubst_ty] using hty)
  | @freshSharedBorrow Ω_a h ℓ v u τ hlook hfreshAnon hty =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub : (Ω_a.applySubst sub).lookup (h.applySubst sub) =
        some (.loanShr (sub.loan ℓ) (v.applySubst sub)) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hlook_u := State.lookup_union_right hdisj hlook_sub
    have hfreshAnon_sub : (Ω_a.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      simpa [IdSubst.applyIdent, hfreshAnon] using Ω_a.applySubst_apply hinj (.unnamed u)
    have hfreshAnon_u : (Ω_f.union (Ω_a.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      simp [hfreshAnon_sub, havoid.freshUnnamed u]
    rw [State.applySubst_set hinj, IdSubst.applyIdent, State.union_set_right]
    exact StateRel.freshSharedBorrow hlook_u hfreshAnon_u (by simpa [Val.applySubst_ty] using hty)
  | @reborrowSharedLoan Ω_a Ω_mid Ω₂ Ω_end h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub : (Ω_a.applySubst sub).lookup (h_loan.applySubst sub) =
        some (.loanShr (sub.loan ℓ₀) (v.applySubst sub)) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd_sub : (Ω_a.applySubst sub).update (h_loan.applySubst sub)
        (.loanShr (sub.loan ℓ₁) (v_fresh.applySubst sub)) =
        some (Ω_mid.applySubst sub) :=
      State.update_applySubst hinj hupd
    have hlook_u := State.lookup_union_right hdisj hlook_sub
    have hupd_u := State.update_union_right hdisj hlook_sub hupd_sub
    have hfreshLoan_u := State.FreshLoan.union (by solve_borrow_f) (hfreshLoan.applySubst hinj)
    have hfreshAbs_u := State.FreshAbsId.union (havoid.freshAbsId absId) (hfreshAbs.applySubst hinj)
    have hnoLoanShr_u := State.not_containsLoanShr_union
      (State.not_containsLoanShr_of_freshLoan (CallFrameSubst.freshLoan_of_lookup_loanShr_exact havoid hinv hlook))
      (State.not_containsLoanShr_applySubst hinj hnoLoanShr)
    have hdom_mid : ∀ x : Var, Ω_mid (.var x) = none ↔ Ω_l (.var x) = none :=
      fun x => (State.update_eq_none_iff hlook hupd (.var x)).trans (hdom x)
    have hrew_u := hrew.frame_applySubst_of_callFrame havoid hdom_mid
    have hdom₂ : ∀ x : Var, Ω₂ (.var x) = none ↔ Ω_l (.var x) = none :=
      fun x => (hrew.eq_none_iff (.var x)).symm.trans (hdom_mid x)
    have hrewSplits_u := hrewSplits.frame_applySubst_of_callFrame havoid hdom₂
    have hnoMut_u : Ω_f.union (Ω_mid.applySubst sub) = Ω_f.union (Ω₂.applySubst sub) ∨
        (¬ (Ω_f.union (Ω₂.applySubst sub)).containsBorrowShrRes (sub.loan ℓ₀) →
          (Ω_f.union (Ω₂.applySubst sub)).FreshLoan (sub.loan ℓ₀)) := by
      rcases hnoMut with rfl | hfn
      · left; rfl
      · right
        intro hnoBor_u
        have hnoBor_end : ¬ Ω₂.containsBorrowShrRes ℓ₀ := by
          intro hb
          have hb_sub : (Ω₂.applySubst sub).containsBorrowShrRes (sub.loan ℓ₀) :=
            (Ω₂.containsBorrowShrRes_applySubst_iff hinj ℓ₀).mpr hb
          apply hnoBor_u
          rcases hb_sub with ⟨id, w, hid, hw⟩ | ⟨B, hB, hBw⟩
          · exact Or.inl ⟨id, w, State.union_apply_of_right_some hid, hw⟩
          · exact Or.inr ⟨B, List.mem_append_right _ hB, hBw⟩
        have hfresh_end : Ω₂.FreshLoan ℓ₀ := hfn hnoBor_end
        exact State.FreshLoan.union (by solve_borrow_f) (hfresh_end.applySubst hinj)
    have hnodupInner_u : (v.applySubst sub).allLoansShr.Nodup := by
      rw [Val.allLoansShr_applySubst]
      exact nodup_map_of_injective hinj.loan hnodupInner
    have huniqInner_u : ∀ Ω_c', (Ω_f.union (Ω_a.applySubst sub)).update (h_loan.applySubst sub) (.lit .unit) = some Ω_c' →
        ∀ ℓ' ∈ (v.applySubst sub).allLoansShr,
          ¬ Ω_c'.containsLoanShr ℓ' ∧ ¬ Ω_c'.containsLoanMut ℓ' ∧ ¬ Ω_c'.containsBorrowMut ℓ' := by
      intro Ω_c' hupd_c' ℓ' hmem'
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
      have hupd_c_sub := State.update_applySubst hinj hupd_c
      simp only [Val.applySubst] at hupd_c_sub
      have hupd_c_u := State.update_union_right hdisj hlook_sub hupd_c_sub
      rw [hupd_c_u] at hupd_c'
      injection hupd_c' with hEq
      subst hEq
      rw [Val.allLoansShr_applySubst, List.mem_map] at hmem'
      obtain ⟨ℓ_in, hmem_in, rfl⟩ := hmem'
      obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ_in hmem_in
      have h_contains : v.containsLoanShr ℓ_in = true := (Val.mem_allLoansShr_iff (v := v) (ℓ := ℓ_in)).mp hmem_in
      have h_look_contains : (.loanShr ℓ₀ v : Val).containsLoanShr ℓ_in = true := by
        simp only [Val.containsLoanShr, h_contains, Bool.or_true]
      have hfresh_l : Ω_f.FreshLoan (sub.loan ℓ_in) := CallFrameSubst.freshLoan_of_lookup_loanShr havoid hinv hlook h_look_contains
      exact ⟨State.not_containsLoanShr_union
          (State.not_containsLoanShr_of_freshLoan hfresh_l)
          (State.not_containsLoanShr_applySubst hinj h₁),
        State.not_containsLoanMut_union
          (State.not_containsLoanMut_of_freshLoan hfresh_l)
          (State.not_containsLoanMut_applySubst hinj h₂),
        State.not_containsBorrowMut_union
          (State.not_containsBorrowMut_of_freshLoan hfresh_l)
          (State.not_containsBorrowMut_applySubst hinj h₃)⟩
    have hfreshSplits_u : ∀ p ∈ splits.map (fun p => (sub.loan p.1, sub.loan p.2)),
        (Ω_f.union (Ω_a.applySubst sub)).FreshLoan p.2 := by
      intro p hp
      rw [List.mem_map] at hp
      obtain ⟨p₀, hp₀, rfl⟩ := hp
      have hfresh₀ : Ω_a.FreshLoan p₀.2 := hfreshSplits p₀ hp₀
      exact State.FreshLoan.union (by solve_borrow_f) (hfresh₀.applySubst hinj)
    have hneSplits_u : ∀ p ∈ splits.map (fun p => (sub.loan p.1, sub.loan p.2)),
        p.2 ≠ sub.loan ℓ₁ := by
      intro p hp hEq
      rw [List.mem_map] at hp
      obtain ⟨p₀, hp₀, rfl⟩ := hp
      exact hneSplits p₀ hp₀ (hinj.loan hEq)
    have hnodupSplits_u : ((splits.map (fun p => (sub.loan p.1, sub.loan p.2))).map Prod.snd).Nodup := by
      have hcomp : Prod.snd ∘ (fun p : Loan × Loan => (sub.loan p.1, sub.loan p.2)) = sub.loan ∘ Prod.snd := rfl
      rw [List.map_map, hcomp, ← List.map_map]
      exact nodup_map_of_injective hinj.loan hnodupSplits
    rw [State.applySubst_pushAbs, State.union_pushAbs_right]
    have hstep := StateRel.reborrowSharedLoan (absId := sub.absId absId) (regions := regions)
      hlook_u (hpart.frame_applySubst_of_callFrame havoid)
      hfreshLoan_u hfreshAbs_u hupd_u hnoLoanShr_u hrew_u
      hnoMut_u hnodupInner_u huniqInner_u
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)
      hfreshSplits_u hneSplits_u hnodupSplits_u hrewSplits_u
    simpa [RegionAbs.applySubst, Val.applySubst, Val.applySubst_ty] using hstep
  | @absEndSharedLoan Ω_a Ω_b h ℓ v hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub : (Ω_a.applySubst sub).lookup (h.applySubst sub) =
        some (.loanShr (sub.loan ℓ) (v.applySubst sub)) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd_sub : (Ω_a.applySubst sub).update (h.applySubst sub) (v.applySubst sub) =
        some (Ω_b.applySubst sub) :=
      State.update_applySubst hinj hupd
    have hlook_u := State.lookup_union_right hdisj hlook_sub
    have hupd_u := State.update_union_right hdisj hlook_sub hupd_sub
    have hnoBor_u := State.not_containsBorrowShrRes_union
      (State.not_containsBorrowShrRes_of_freshLoan (CallFrameSubst.freshLoan_of_lookup_loanShr_exact havoid hinv hlook))
      (State.not_containsBorrowShrRes_applySubst hinj hnoBor)
    have hfreshLoan_u := State.FreshLoan.union (by solve_borrow_f) (hfreshLoan.applySubst hinj)
    exact StateRel.absEndSharedLoan (by simp [hinAbs]) hlook_u hnoBor_u hupd_u hfreshLoan_u
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)
  | @absEndDupSharedBorrow Ω_a A ℓ τ₁ τ₂ pre suf hA hvals hloan huniq =>
    have hdisj := havoid.disjoint hdom
    have hA_sub : (Ω_a.applySubst sub).findAbs? (sub.absId A.absId) = some (A.applySubst sub) := by
      rw [State.findAbs?_applySubst hinj.absId, hA]; rfl
    have hA_u : (Ω_f.union (Ω_a.applySubst sub)).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      rw [RegionAbs.applySubst_absId, State.findAbs?_union_right (havoid.freshAbsId A.absId)]
      exact hA_sub
    have hvals' : (A.applySubst sub).vals =
        pre.map (Val.applySubst sub) ++ [.borrowShr (sub.loan ℓ) τ₁, .borrowShr (sub.loan ℓ) τ₂] ++
        suf.map (Val.applySubst sub) := by
      simp [RegionAbs.applySubst, hvals, Val.applySubst]
    obtain ⟨h_l, v_l, hlook_l⟩ := hloan
    have hloan_u : ∃ h_l' v_l', (Ω_f.union (Ω_a.applySubst sub)).lookup h_l' = some (.loanShr (sub.loan ℓ) v_l') :=
      ⟨h_l.applySubst sub, v_l.applySubst sub,
        State.lookup_union_right hdisj (State.lookup_applySubst_of_eq hinj hlook_l)⟩
    have huniq_u : (Ω_f.union (Ω_a.applySubst sub)).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId, State.uniqueAbsAt_union_right (havoid.freshAbsId A.absId)]
      exact (State.uniqueAbsAt_applySubst hinj Ω_a A.absId).mpr huniq
    rw [State.applySubst_updateAbsVals hinj.absId, ← State.union_updateAbsVals_right (havoid.freshAbsId A.absId)]
    have hstep := StateRel.absEndDupSharedBorrow hA_u hvals' hloan_u huniq_u
    simpa [RegionAbs.applySubst, Val.applySubst, List.map_append] using hstep
  | @reborrowSharedBorrow Ω_a Ω_mid Ω₂ Ω_end h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions
      hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    have hdisj := havoid.disjoint hdom
    have hloan_sub : (Ω_a.applySubst sub).lookup (h_loan.applySubst sub) =
        some (.loanShr (sub.loan ℓ₀) (v.applySubst sub)) := by
      rw [State.lookup_applySubst hinj, hloan]; rfl
    have hupd_sub : (Ω_a.applySubst sub).update (h_loan.applySubst sub)
        (.loanShr (sub.loan ℓ₀) (v_keep.applySubst sub)) =
        some (Ω_mid.applySubst sub) :=
      State.update_applySubst hinj hupd
    have hloan_u := State.lookup_union_right hdisj hloan_sub
    have hupd_u := State.update_union_right hdisj hloan_sub hupd_sub
    have hfreshLoan_u := State.FreshLoan.union (by solve_borrow_f) (hfreshLoan.applySubst hinj)
    have hfreshAbs_u := State.FreshAbsId.union (havoid.freshAbsId absId) (hfreshAbs.applySubst hinj)
    have hdom_mid : ∀ x : Var, Ω_mid (.var x) = none ↔ Ω_l (.var x) = none :=
      fun x => (State.update_eq_none_iff hloan hupd (.var x)).trans (hdom x)
    have hrew_u := hrew.frame_applySubst_of_callFrame havoid hdom_mid
    have hdom₂ : ∀ x : Var, Ω₂ (.var x) = none ↔ Ω_l (.var x) = none :=
      fun x => (hrew.eq_none_iff (.var x)).symm.trans (hdom_mid x)
    have hrewSplits_u := hrewSplits.frame_applySubst_of_callFrame havoid hdom₂
    have hnodupInner_u : (v.applySubst sub).allLoansShr.Nodup := by
      rw [Val.allLoansShr_applySubst]
      exact nodup_map_of_injective hinj.loan hnodupInner
    have huniqInner_u : ∀ Ω_c', (Ω_f.union (Ω_a.applySubst sub)).update (h_loan.applySubst sub) (.lit .unit) = some Ω_c' →
        ∀ ℓ' ∈ (v.applySubst sub).allLoansShr,
          ¬ Ω_c'.containsLoanShr ℓ' ∧ ¬ Ω_c'.containsLoanMut ℓ' ∧ ¬ Ω_c'.containsBorrowMut ℓ' := by
      intro Ω_c' hupd_c' ℓ' hmem'
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hloan (.lit .unit)
      have hupd_c_sub := State.update_applySubst hinj hupd_c
      simp only [Val.applySubst] at hupd_c_sub
      have hupd_c_u := State.update_union_right hdisj hloan_sub hupd_c_sub
      rw [hupd_c_u] at hupd_c'
      injection hupd_c' with hEq
      subst hEq
      rw [Val.allLoansShr_applySubst, List.mem_map] at hmem'
      obtain ⟨ℓ_in, hmem_in, rfl⟩ := hmem'
      obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ_in hmem_in
      have h_contains : v.containsLoanShr ℓ_in = true := (Val.mem_allLoansShr_iff (v := v) (ℓ := ℓ_in)).mp hmem_in
      have h_look_contains : (.loanShr ℓ₀ v : Val).containsLoanShr ℓ_in = true := by
        simp only [Val.containsLoanShr, h_contains, Bool.or_true]
      have hfresh_l : Ω_f.FreshLoan (sub.loan ℓ_in) := CallFrameSubst.freshLoan_of_lookup_loanShr havoid hinv hloan h_look_contains
      exact ⟨State.not_containsLoanShr_union
          (State.not_containsLoanShr_of_freshLoan hfresh_l)
          (State.not_containsLoanShr_applySubst hinj h₁),
        State.not_containsLoanMut_union
          (State.not_containsLoanMut_of_freshLoan hfresh_l)
          (State.not_containsLoanMut_applySubst hinj h₂),
        State.not_containsBorrowMut_union
          (State.not_containsBorrowMut_of_freshLoan hfresh_l)
          (State.not_containsBorrowMut_applySubst hinj h₃)⟩
    have hfreshSplits_u : ∀ p ∈ splits.map (fun p => (sub.loan p.1, sub.loan p.2)),
        (Ω_f.union (Ω_a.applySubst sub)).FreshLoan p.2 := by
      intro p hp
      rw [List.mem_map] at hp
      obtain ⟨p₀, hp₀, rfl⟩ := hp
      have hfresh₀ : Ω_a.FreshLoan p₀.2 := hfreshSplits p₀ hp₀
      exact State.FreshLoan.union (by solve_borrow_f) (hfresh₀.applySubst hinj)
    have hneSplits_u : ∀ p ∈ splits.map (fun p => (sub.loan p.1, sub.loan p.2)),
        p.2 ≠ sub.loan ℓ₁ := by
      intro p hp hEq
      rw [List.mem_map] at hp
      obtain ⟨p₀, hp₀, rfl⟩ := hp
      exact hneSplits p₀ hp₀ (hinj.loan hEq)
    have hnodupSplits_u : ((splits.map (fun p => (sub.loan p.1, sub.loan p.2))).map Prod.snd).Nodup := by
      have hcomp : Prod.snd ∘ (fun p : Loan × Loan => (sub.loan p.1, sub.loan p.2)) = sub.loan ∘ Prod.snd := rfl
      rw [List.map_map, hcomp, ← List.map_map]
      exact nodup_map_of_injective hinj.loan hnodupSplits
    rw [State.applySubst_pushAbs, State.union_pushAbs_right]
    have hstep := StateRel.reborrowSharedBorrow (absId := sub.absId absId) (regions := regions)
      hloan_u (hpart.frame_applySubst_of_callFrame havoid)
      hfreshLoan_u hfreshAbs_u hupd_u hrew_u hnodupInner_u huniqInner_u
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)
      hfreshSplits_u hneSplits_u hnodupSplits_u hrewSplits_u
    simpa [RegionAbs.applySubst, Val.applySubst, Val.applySubst_ty] using hstep
  | @absClearValue Ω_a A v pre suf hA hplain hvals huniq =>
    have hA_sub : (Ω_a.applySubst sub).findAbs? (sub.absId A.absId) = some (A.applySubst sub) := by
      rw [State.findAbs?_applySubst hinj.absId, hA]; rfl
    have hA_u : (Ω_f.union (Ω_a.applySubst sub)).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      rw [RegionAbs.applySubst_absId, State.findAbs?_union_right (havoid.freshAbsId A.absId)]
      exact hA_sub
    have hvals' : (A.applySubst sub).vals =
        pre.map (Val.applySubst sub) ++ [v.applySubst sub] ++ suf.map (Val.applySubst sub) := by
      simp [RegionAbs.applySubst, hvals]
    have huniq_u : (Ω_f.union (Ω_a.applySubst sub)).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId, State.uniqueAbsAt_union_right (havoid.freshAbsId A.absId)]
      exact (State.uniqueAbsAt_applySubst hinj Ω_a A.absId).mpr huniq
    rw [State.applySubst_updateAbsVals hinj.absId, ← State.union_updateAbsVals_right (havoid.freshAbsId A.absId)]
    have hstep := StateRel.absClearValue hA_u (by simp [hplain]) hvals' huniq_u
    simpa [RegionAbs.applySubst, List.map_append] using hstep
  | @absDeconstructPair Ω_a A v₀ v₁ pre suf hA hvals hplain₀ hplain₁ huniq =>
    have hA_sub : (Ω_a.applySubst sub).findAbs? (sub.absId A.absId) = some (A.applySubst sub) := by
      rw [State.findAbs?_applySubst hinj.absId, hA]; rfl
    have hA_u : (Ω_f.union (Ω_a.applySubst sub)).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      rw [RegionAbs.applySubst_absId, State.findAbs?_union_right (havoid.freshAbsId A.absId)]
      exact hA_sub
    have hvals' : (A.applySubst sub).vals =
        pre.map (Val.applySubst sub) ++ [.pair (v₀.applySubst sub) (v₁.applySubst sub)] ++
        suf.map (Val.applySubst sub) := by
      simp [RegionAbs.applySubst, hvals, Val.applySubst]
    have huniq_u : (Ω_f.union (Ω_a.applySubst sub)).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId, State.uniqueAbsAt_union_right (havoid.freshAbsId A.absId)]
      exact (State.uniqueAbsAt_applySubst hinj Ω_a A.absId).mpr huniq
    rw [State.applySubst_updateAbsVals hinj.absId, ← State.union_updateAbsVals_right (havoid.freshAbsId A.absId)]
    have hstep := StateRel.absDeconstructPair hA_u hvals' (by simp [hplain₀]) (by simp [hplain₁]) huniq_u
    simpa [RegionAbs.applySubst, List.map_append] using hstep
  | @absDeconstructSum Ω_a A w v τ pre suf hA hw hvals hplain huniq =>
    have hA_sub : (Ω_a.applySubst sub).findAbs? (sub.absId A.absId) = some (A.applySubst sub) := by
      rw [State.findAbs?_applySubst hinj.absId, hA]; rfl
    have hA_u : (Ω_f.union (Ω_a.applySubst sub)).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      rw [RegionAbs.applySubst_absId, State.findAbs?_union_right (havoid.freshAbsId A.absId)]
      exact hA_sub
    have hw' : w.applySubst sub = .left (v.applySubst sub) τ ∨
        w.applySubst sub = .right (v.applySubst sub) τ := by
      rcases hw with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hvals' : (A.applySubst sub).vals =
        pre.map (Val.applySubst sub) ++ [w.applySubst sub] ++ suf.map (Val.applySubst sub) := by
      simp [RegionAbs.applySubst, hvals]
    have huniq_u : (Ω_f.union (Ω_a.applySubst sub)).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId, State.uniqueAbsAt_union_right (havoid.freshAbsId A.absId)]
      exact (State.uniqueAbsAt_applySubst hinj Ω_a A.absId).mpr huniq
    rw [State.applySubst_updateAbsVals hinj.absId, ← State.union_updateAbsVals_right (havoid.freshAbsId A.absId)]
    have hstep := StateRel.absDeconstructSum hA_u hw' hvals' (by simp [hplain]) huniq_u
    simpa [RegionAbs.applySubst, List.map_append] using hstep
  | @anonValue Ω_a u v hfreshAnon hclear =>
    have hfreshAnon_sub : (Ω_a.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      simpa [IdSubst.applyIdent, hfreshAnon] using Ω_a.applySubst_apply hinj (.unnamed u)
    have hfreshAnon_u : (Ω_f.union (Ω_a.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      simp [hfreshAnon_sub, havoid.freshUnnamed u]
    rw [State.applySubst_set hinj, IdSubst.applyIdent, State.union_set_right]
    exact StateRel.anonValue hfreshAnon_u (by simp [hclear])
  | @absPerm Ω_a A vals' hA hperm huniq =>
    have hA_sub : (Ω_a.applySubst sub).findAbs? (sub.absId A.absId) = some (A.applySubst sub) := by
      rw [State.findAbs?_applySubst hinj.absId, hA]; rfl
    have hA_u : (Ω_f.union (Ω_a.applySubst sub)).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      rw [RegionAbs.applySubst_absId, State.findAbs?_union_right (havoid.freshAbsId A.absId)]
      exact hA_sub
    have huniq_u : (Ω_f.union (Ω_a.applySubst sub)).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId, State.uniqueAbsAt_union_right (havoid.freshAbsId A.absId)]
      exact (State.uniqueAbsAt_applySubst hinj Ω_a A.absId).mpr huniq
    rw [State.applySubst_updateAbsVals hinj.absId, ← State.union_updateAbsVals_right (havoid.freshAbsId A.absId)]
    exact StateRel.absPerm hA_u (hperm.map (Val.applySubst sub)) huniq_u
  | @substLoan Ω_a ℓ_new ℓ_old hfresh hvalid =>
    rw [← State.substLoan_applySubst hinj, ← State.union_substLoan_right (by solve_borrow_f)]
    exact StateRel.substLoan
      (State.FreshLoan.union (by solve_borrow_f) (hfresh.applySubst hinj))
      ((hvalid.applySubst hinj).union_of_freshLoan (by solve_borrow_f))
  | @botCongr Ω_a Ω_b h τ₁ τ₂ hlook hupd hty huniq =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hupd_sub := State.update_applySubst hinj hupd
    exact StateRel.botCongr (State.lookup_union_right hdisj hlook_sub)
      (State.update_union_right hdisj hlook_sub hupd_sub) hty
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)
  | @borrowCongr Ω_a Ω_b h ℓ τ₁ τ₂ v₁ v₂ hv hlook hupd hty huniq =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hupd_sub := State.update_applySubst hinj hupd
    have hv' : (v₁.applySubst sub = .borrowShr (sub.loan ℓ) τ₁ ∧
          v₂.applySubst sub = .borrowShr (sub.loan ℓ) τ₂) ∨
        (v₁.applySubst sub = .borrowRes (sub.loan ℓ) τ₁ ∧
          v₂.applySubst sub = .borrowRes (sub.loan ℓ) τ₂) := by
      rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    exact StateRel.borrowCongr hv' (State.lookup_union_right hdisj hlook_sub)
      (State.update_union_right hdisj hlook_sub hupd_sub) hty
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)

-- FIXME: Adapted from CopyVal.frame_applySubst_of_callFrame. CallFrameSubst should later be unified with CallFrameSubst.
theorem CopyVal.frame_applySubst_of_callFrame {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : CallFrameSubst sub Ω_l Ω_f)
    {m : SymMode} {Ω : State} {v v' : Val}
    (hcopy : CopyVal m Ω v v') :
    CopyVal m (Ω_f.union (Ω.applySubst sub)) (v.applySubst sub) (v'.applySubst sub) := by
  induction hcopy with
  | scalar l => exact CopyVal.scalar l
  | sharedBorrow ℓ τ => exact CopyVal.sharedBorrow (sub.loan ℓ) τ
  | sharedLoan _ ih => exact CopyVal.sharedLoan ih
  | sumLeft _ ih => exact CopyVal.sumLeft ih
  | sumRight _ ih => exact CopyVal.sumRight ih
  | pair _ _ hdisj ih₀ ih₁ =>
    refine CopyVal.pair ih₀ ih₁ (fun σ' hv₀' => ?_)
    obtain ⟨σ, rfl, hv₀⟩ := Val.containsSym_of_applySubst hv₀'
    rw [Val.containsSym_applySubst havoid.inj.sym]
    exact hdisj σ hv₀
  | @sym σ σ' τ hm hfresh =>
    exact CopyVal.sym hm (State.FreshSym.union (havoid.freshSym σ') (hfresh.applySubst havoid.inj))

-- FIXME: Adapted from EvalOp.frame_applySubst_of_callFrame. CallFrameSubst should later be unified with CallFrameSubst.
theorem EvalOp.frame_applySubst_of_callFrame {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : CallFrameSubst sub Ω_l Ω_f)
    {m : SymMode} {Ω₀ Ω₁ : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω₀ op v Ω₁)
    (hdom : ∀ x : Var, Ω₀ (.var x) = none ↔ Ω_l (.var x) = none)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω₀) :
    EvalOp m (Ω_f.union (Ω₀.applySubst sub)) op (v.applySubst sub) (Ω_f.union (Ω₁.applySubst sub)) := by
  induction heval with
  | move hres hlook hvalid hupd hsize =>
    have hdisj := havoid.disjoint hdom
    have hres_sub := hres.applySubst_idVar havoid.inj havoid.var_eq
    have hlook_sub := State.lookup_applySubst_of_eq havoid.inj hlook
    have hupd_sub := State.update_applySubst havoid.inj hupd
    simp only [Val.applySubst] at hupd_sub
    exact EvalOp.move (hres_sub.frame_left hdisj) (State.lookup_union_right hdisj hlook_sub)
      (by simpa using hvalid) (State.update_union_right hdisj hlook_sub hupd_sub)
      (by simpa using hsize)
  | copy hread hcopy =>
    have hdisj := havoid.disjoint hdom
    have hread_sub := hread.applySubst_idVar havoid.inj havoid.var_eq
    exact EvalOp.copy (hread_sub.frame_left hdisj) (hcopy.frame_applySubst_of_callFrame havoid)
  | const l =>
    exact EvalOp.const l
  | sumLeft _ ih =>
    exact EvalOp.sumLeft (ih hdom hinv)
  | sumRight _ ih =>
    exact EvalOp.sumRight (ih hdom hinv)
  | @pair Ω₀ Ω₁ Ω₂ op₀ op₁ v₀ v₁ heval₀ _ hdisj_sym ih₀ ih₁ =>
    refine EvalOp.pair (ih₀ hdom hinv) (ih₁ (fun x => (heval₀.var_none_iff x).trans (hdom x)) (fun ℓ hnot => ExtBorrowInv.of_evalOp heval₀ (hinv ℓ hnot))) ?_
    intro σ' hv₀' hno'
    obtain ⟨σ, rfl, hv₀⟩ := Val.containsSym_of_applySubst hv₀'
    have hno : ∀ id w, Ω₁ id = some w → w.containsSym σ = Bool.false := by
      intro id w hid
      have happ : (Ω₁.applySubst sub) (sub.applyIdent id) = some (w.applySubst sub) := by
        simp [State.applySubst_apply havoid.inj, hid]
      rw [← Val.containsSym_applySubst havoid.inj.sym]
      exact hno' (sub.applyIdent id) (w.applySubst sub) (State.union_apply_of_right_some happ)
    rw [Val.containsSym_applySubst havoid.inj.sym]
    exact hdisj_sym σ hv₀ hno

-- FIXME: Adapted from SharedLoanStep.frame_applySubst_of_callFrame. CallFrameSubst should later be unified with CallFrameSubst.
theorem SharedLoanStep.frame_applySubst_of_callFrame {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : CallFrameSubst sub Ω_l Ω_f)
    {Ω : State} {v v' : Val} {ℓ : Loan}
    (hstep : SharedLoanStep Ω v v' ℓ)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω) :
    SharedLoanStep (Ω_f.union (Ω.applySubst sub)) (v.applySubst sub) (v'.applySubst sub) (sub.loan ℓ) := by
  rcases hstep with ⟨v'', rfl, rfl⟩ | ⟨hne, hfresh, rfl⟩
  · exact Or.inl ⟨v''.applySubst sub, rfl, rfl⟩
  · refine Or.inr ⟨?_, State.FreshLoan.union (by solve_borrow_f) (hfresh.applySubst havoid.inj), rfl⟩
    intro ℓ₀ v'' heq
    cases v <;> simp [Val.applySubst] at heq
    rename_i ℓ₁ w
    exact hne ℓ₁ w rfl

-- FIXME: Adapted from EvalRval.frame_applySubst_of_callFrame. CallFrameSubst should later be unified with CallFrameSubst.
theorem EvalRval.frame_applySubst_of_callFrame {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : CallFrameSubst sub Ω_l Ω_f)
    {m : SymMode} {Ω₀ Ω₁ : State} {rv : Rval} {v : Val}
    (heval : EvalRval m Ω₀ rv v Ω₁)
    (hdom : ∀ x : Var, Ω₀ (.var x) = none ↔ Ω_l (.var x) = none)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω₀) :
    EvalRval m (Ω_f.union (Ω₀.applySubst sub)) rv (v.applySubst sub) (Ω_f.union (Ω₁.applySubst sub)) := by
  induction heval with
  | op heval =>
    exact EvalRval.op (heval.frame_applySubst_of_callFrame havoid hdom hinv)
  | mutBorrow hres hlook hvalid hfresh hupd hsize hty =>
    have hdisj := havoid.disjoint hdom
    have hres_sub := hres.applySubst_idVar havoid.inj havoid.var_eq
    have hlook_sub := State.lookup_applySubst_of_eq havoid.inj hlook
    have hupd_sub := State.update_applySubst havoid.inj hupd
    simp only [Val.applySubst] at hupd_sub
    exact EvalRval.mutBorrow (hres_sub.frame_left hdisj) (State.lookup_union_right hdisj hlook_sub)
      (by simpa using hvalid)
      (State.FreshLoan.union (by solve_borrow_f) (hfresh.applySubst havoid.inj))
      (State.update_union_right hdisj hlook_sub hupd_sub) (by simpa using hsize)
      (by rw [Val.applySubst_ty]; exact hty)
  | sharedBorrow hres hlook hvalid hloan hupd huniq =>
    have hdisj := havoid.disjoint hdom
    have hres_sub := hres.applySubst_idVar havoid.inj havoid.var_eq
    have hlook_sub := State.lookup_applySubst_of_eq havoid.inj hlook
    have hupd_sub := State.update_applySubst havoid.inj hupd
    have hstep := EvalRval.sharedBorrow (m := m) (hres_sub.frame_left hdisj)
      (State.lookup_union_right hdisj hlook_sub)
      (by simpa using hvalid) (hloan.frame_applySubst_of_callFrame havoid hinv)
      (State.update_union_right hdisj hlook_sub hupd_sub)
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)
    simpa [Val.applySubst, Val.applySubst_ty] using hstep
  | reservedBorrow hres hlook hvalid hloan hupd =>
    have hdisj := havoid.disjoint hdom
    have hres_sub := hres.applySubst_idVar havoid.inj havoid.var_eq
    have hlook_sub := State.lookup_applySubst_of_eq havoid.inj hlook
    have hupd_sub := State.update_applySubst havoid.inj hupd
    have hstep := EvalRval.reservedBorrow (m := m) (hres_sub.frame_left hdisj)
      (State.lookup_union_right hdisj hlook_sub)
      (by simpa using hvalid) (hloan.frame_applySubst_of_callFrame havoid hinv)
      (State.update_union_right hdisj hlook_sub hupd_sub)
    simpa [Val.applySubst, Val.applySubst_ty] using hstep
  | unOpNeg heval =>
    exact EvalRval.unOpNeg (heval.frame_applySubst_of_callFrame havoid hdom hinv)
  | unOpNot heval =>
    exact EvalRval.unOpNot (heval.frame_applySubst_of_callFrame havoid hdom hinv)
  | binOpAdd heval₀ heval₁ =>
    exact EvalRval.binOpAdd (heval₀.frame_applySubst_of_callFrame havoid hdom hinv)
      (heval₁.frame_applySubst_of_callFrame havoid (fun x => (heval₀.var_none_iff x).trans (hdom x)) (fun ℓ hnot => ExtBorrowInv.of_evalOp heval₀ (hinv ℓ hnot)))
  | binOpSub heval₀ heval₁ =>
    exact EvalRval.binOpSub (heval₀.frame_applySubst_of_callFrame havoid hdom hinv)
      (heval₁.frame_applySubst_of_callFrame havoid (fun x => (heval₀.var_none_iff x).trans (hdom x)) (fun ℓ hnot => ExtBorrowInv.of_evalOp heval₀ (hinv ℓ hnot)))
  | binOpMul heval₀ heval₁ =>
    exact EvalRval.binOpMul (heval₀.frame_applySubst_of_callFrame havoid hdom hinv)
      (heval₁.frame_applySubst_of_callFrame havoid (fun x => (heval₀.var_none_iff x).trans (hdom x)) (fun ℓ hnot => ExtBorrowInv.of_evalOp heval₀ (hinv ℓ hnot)))
  | binOpLe heval₀ heval₁ =>
    exact EvalRval.binOpLe (heval₀.frame_applySubst_of_callFrame havoid hdom hinv)
      (heval₁.frame_applySubst_of_callFrame havoid (fun x => (heval₀.var_none_iff x).trans (hdom x)) (fun ℓ hnot => ExtBorrowInv.of_evalOp heval₀ (hinv ℓ hnot)))
  | binOpEq heval₀ heval₁ =>
    exact EvalRval.binOpEq (heval₀.frame_applySubst_of_callFrame havoid hdom hinv)
      (heval₁.frame_applySubst_of_callFrame havoid (fun x => (heval₀.var_none_iff x).trans (hdom x)) (fun ℓ hnot => ExtBorrowInv.of_evalOp heval₀ (hinv ℓ hnot)))
  | unOpNegSym hm heval hfresh =>
    exact EvalRval.unOpNegSym hm (heval.frame_applySubst_of_callFrame havoid hdom hinv)
      (State.FreshSym.union (havoid.freshSym _) (hfresh.applySubst havoid.inj))
  | unOpNotSym hm heval hfresh =>
    exact EvalRval.unOpNotSym hm (heval.frame_applySubst_of_callFrame havoid hdom hinv)
      (State.FreshSym.union (havoid.freshSym _) (hfresh.applySubst havoid.inj))
  | binOpArithSym hm hbop heval₀ heval₁ hv₀ hv₁ hsym hfresh =>
    exact EvalRval.binOpArithSym hm hbop
      (heval₀.frame_applySubst_of_callFrame havoid hdom hinv)
      (heval₁.frame_applySubst_of_callFrame havoid (fun x => (heval₀.var_none_iff x).trans (hdom x)) (fun ℓ hnot => ExtBorrowInv.of_evalOp heval₀ (hinv ℓ hnot)))
      (by simpa using hv₀) (by simpa using hv₁) (by simpa using hsym)
      (State.FreshSym.union (havoid.freshSym _) (hfresh.applySubst havoid.inj))
  | binOpCmpSym hm hbop heval₀ heval₁ hv₀ hv₁ hsym hfresh =>
    exact EvalRval.binOpCmpSym hm hbop
      (heval₀.frame_applySubst_of_callFrame havoid hdom hinv)
      (heval₁.frame_applySubst_of_callFrame havoid (fun x => (heval₀.var_none_iff x).trans (hdom x)) (fun ℓ hnot => ExtBorrowInv.of_evalOp heval₀ (hinv ℓ hnot)))
      (by simpa using hv₀) (by simpa using hv₁) (by simpa using hsym)
      (State.FreshSym.union (havoid.freshSym _) (hfresh.applySubst havoid.inj))

-- FIXME: Adapted from EvalArgs.frame_applySubst_of_callFrame. CallFrameSubst should later be unified with CallFrameSubst.
theorem EvalArgs.frame_applySubst_of_callFrame {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : CallFrameSubst sub Ω_l Ω_f)
    {m : SymMode} {Ω₀ Ω₁ : State} {ops : List Operand} {vs : List Val}
    (hargs : EvalArgs m Ω₀ ops vs Ω₁)
    (hdom : ∀ x : Var, Ω₀ (.var x) = none ↔ Ω_l (.var x) = none)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω₀) :
    EvalArgs m (Ω_f.union (Ω₀.applySubst sub)) ops (vs.map (Val.applySubst sub)) (Ω_f.union (Ω₁.applySubst sub)) := by
  induction hargs with
  | nil Ω =>
    exact EvalArgs.nil (Ω_f.union (Ω.applySubst sub))
  | cons hhead _ ih =>
    exact EvalArgs.cons (hhead.frame_applySubst_of_callFrame havoid hdom hinv)
      (ih (fun x => (hhead.var_none_iff x).trans (hdom x)) (fun ℓ hnot => ExtBorrowInv.of_evalOp hhead (hinv ℓ hnot)))

-- FIXME: Adapted from ReleaseAbsVals.frame_applySubst_of_callFrame. CallFrameSubst should later be unified with CallFrameSubst.
theorem ReleaseAbsVals.frame_applySubst_of_callFrame {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : CallFrameSubst sub Ω_l Ω_f)
    {Ω₀ Ω₁ : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω₀ vs Ω₁) :
    ReleaseAbsVals (Ω_f.union (Ω₀.applySubst sub)) (vs.map (Val.applySubst sub)) (Ω_f.union (Ω₁.applySubst sub)) := by
  induction hrel with
  | nil Ω =>
    exact ReleaseAbsVals.nil (Ω_f.union (Ω.applySubst sub))
  | plain hplain _ ih =>
    exact ReleaseAbsVals.plain (by simpa using hplain) ih
  | @sharedBorrow Ω Ω' ℓ τ vs u hfresh _ ih =>
    have hfresh_sub : (Ω.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      simpa [IdSubst.applyIdent, hfresh] using Ω.applySubst_apply havoid.inj (.unnamed u)
    have hfresh_u : (Ω_f.union (Ω.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      simp [hfresh_sub, havoid.freshUnnamed u]
    rw [State.applySubst_set havoid.inj, IdSubst.applyIdent, State.union_set_right] at ih
    exact ReleaseAbsVals.sharedBorrow hfresh_u ih
  | @mutBorrow Ω Ω' ℓ v' vs u σ τ hfreshAnon hfreshSym _ hsize hty hv' ih =>
    have hfreshAnon_sub : (Ω.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      simpa [IdSubst.applyIdent, hfreshAnon] using Ω.applySubst_apply havoid.inj (.unnamed u)
    have hfreshAnon_u : (Ω_f.union (Ω.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      simp [hfreshAnon_sub, havoid.freshUnnamed u]
    have hfreshSym_u := State.FreshSym.union (havoid.freshSym σ) (hfreshSym.applySubst havoid.inj)
    rw [State.applySubst_set havoid.inj, IdSubst.applyIdent, State.union_set_right] at ih
    exact ReleaseAbsVals.mutBorrow hfreshAnon_u hfreshSym_u ih
      (by simpa using hsize) (by simp [hty]) (by simpa using hv')

-- FIXME: Adapted from Reorg.frame_applySubst_of_callFrame. CallFrameSubst should later be unified with CallFrameSubst.
theorem Reorg.frame_applySubst_of_callFrame {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : CallFrameSubst sub Ω_l Ω_f)
    {m : SymMode} {Ω₀ Ω₁ : State}
    (hreorg : Reorg m Ω₀ Ω₁)
    (hdom : ∀ x : Var, Ω₀ (.var x) = Option.none ↔ Ω_l (.var x) = Option.none)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω₀) :
    Reorg m (Ω_f.union (Ω₀.applySubst sub)) (Ω_f.union (Ω₁.applySubst sub)) := by
  have hinj := havoid.inj
  induction hreorg with
  | @endMutBorrow Ω Ω_mid Ω' h_loan h_borrow ℓ τ v hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq hty =>
    have hdisj := havoid.disjoint hdom
    have hloan_sub := State.lookup_applySubst_of_eq hinj hloan
    have hbor_sub := State.lookup_applySubst_of_eq hinj hbor
    have hupd₁_sub := State.update_applySubst hinj hupd₁
    have hupd₂_sub := State.update_applySubst hinj hupd₂
    have hdisj_loan := Hole.DisjointFrom.of_lookup_right hdisj hloan_sub
    exact Reorg.endMutBorrow (State.lookup_union_right hdisj hloan_sub)
      (State.lookup_union_right hdisj hbor_sub) (by simpa using hnotInBor)
      (by simpa using hnotInAbs) (by simpa using hvalid)
      (by simpa [Val.applySubst, Val.applySubst_ty] using State.update_union_right hdisj hbor_sub hupd₁_sub)
      (State.update_union_right_of_disjointFrom hdisj_loan hupd₂_sub)
      (by simpa using hsize) (by simpa using hplain_abs)
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)
      (by simpa [Val.applySubst_ty] using hty)
  | @endSharedReservedBorrow Ω Ω' h h_loan ℓ v v' hlook hv hnotInBor hnotInAbs hloan hupd =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hloan_sub := State.lookup_applySubst_of_eq hinj hloan
    have hupd_sub := State.update_applySubst hinj hupd
    have hv' : ∃ τ_b, v.applySubst sub = .borrowShr (sub.loan ℓ) τ_b ∨
        v.applySubst sub = .borrowRes (sub.loan ℓ) τ_b := by
      obtain ⟨τ_b, rfl | rfl⟩ := hv
      · exact ⟨τ_b, Or.inl rfl⟩
      · exact ⟨τ_b, Or.inr rfl⟩
    exact Reorg.endSharedReservedBorrow (State.lookup_union_right hdisj hlook_sub) hv'
      (by simpa using hnotInBor) (by simpa using hnotInAbs)
      (State.lookup_union_right hdisj hloan_sub)
      (by simpa [Val.applySubst, Val.applySubst_ty] using State.update_union_right hdisj hlook_sub hupd_sub)
  | @endSharedLoan Ω Ω' h ℓ v hlook hnoBor hupd hfres_abs huniq =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hupd_sub := State.update_applySubst hinj hupd
    have hnoBor_u : ¬ (Ω_f.union (Ω.applySubst sub)).containsBorrowShrRes (sub.loan ℓ) :=
      State.not_containsBorrowShrRes_union
        (State.not_containsBorrowShrRes_of_freshLoan (CallFrameSubst.freshLoan_of_lookup_loanShr_exact havoid hinv hlook))
        (State.not_containsBorrowShrRes_applySubst hinj hnoBor)
    exact Reorg.endSharedLoan (State.lookup_union_right hdisj hlook_sub) hnoBor_u
      (State.update_union_right hdisj hlook_sub hupd_sub)
      (fun hin => State.FreshLoan.union (by solve_borrow_f) ((hfres_abs (by simpa using hin)).applySubst hinj))
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)
  | @activateReserved Ω Ω₁ Ω₂ Ω₃ Ω' h_loan h_borrow ℓ τ τ_b v hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty =>
    have hdisj := havoid.disjoint hdom
    have hloan_sub := State.lookup_applySubst_of_eq hinj hloan
    have hbor_sub := State.lookup_applySubst_of_eq hinj hbor
    have hclear₁_sub := State.update_applySubst hinj hclear₁
    have hclear₂_sub := State.update_applySubst hinj hclear₂
    have hupd₁_sub := State.update_applySubst hinj hupd₁
    have hupd₂_sub := State.update_applySubst hinj hupd₂
    have hdisj_loan := Hole.DisjointFrom.of_lookup_right hdisj hloan_sub
    exact Reorg.activateReserved (State.lookup_union_right hdisj hloan_sub)
      (State.lookup_union_right hdisj hbor_sub) (by simpa using hloanNotAbs)
      (by simpa using hborNotAbs) (by simpa using hvalid) (by simpa using hnotInShr)
      (State.update_union_right hdisj hbor_sub hclear₁_sub)
      (State.update_union_right_of_disjointFrom hdisj_loan hclear₂_sub)
      (State.FreshLoan.union (by solve_borrow_f) (hnoLoan.applySubst hinj))
      (State.update_union_right hdisj hbor_sub hupd₁_sub)
      (State.update_union_right_of_disjointFrom hdisj_loan hupd₂_sub)
      (by simpa using hsize) (by simpa [Val.applySubst_ty] using hty)
  | @expandPair Ω Ω' h σ σ₀ σ₁ τ₀ τ₁ hm hlook hfresh₀ hfresh₁ hne hupd huniq =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hupd_sub := State.update_applySubst hinj hupd
    have hfresh₀_u := State.FreshSym.union (havoid.freshSym σ₀) (hfresh₀.applySubst hinj)
    have hfresh₁_u := State.FreshSym.union (havoid.freshSym σ₁) (hfresh₁.applySubst hinj)
    have hne' : sub.sym σ₀ ≠ sub.sym σ₁ := fun heq => hne (hinj.sym heq)
    exact Reorg.expandPair hm (State.lookup_union_right hdisj hlook_sub) hfresh₀_u hfresh₁_u hne'
      (State.update_union_right hdisj hlook_sub hupd_sub)
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)
  | @endAbstraction Ω Ω' A hm hA hrel huniq =>
    have hA_sub : (Ω.applySubst sub).findAbs? (sub.absId A.absId) = some (A.applySubst sub) := by
      rw [State.findAbs?_applySubst hinj.absId, hA]; rfl
    have hA_u : (Ω_f.union (Ω.applySubst sub)).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      rw [RegionAbs.applySubst_absId, State.findAbs?_union_right (havoid.freshAbsId A.absId)]
      exact hA_sub
    have hrel_u := hrel.frame_applySubst_of_callFrame havoid
    have huniq_u : (Ω_f.union (Ω.applySubst sub)).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId, State.uniqueAbsAt_union_right (havoid.freshAbsId A.absId)]
      exact (State.uniqueAbsAt_applySubst hinj Ω A.absId).mpr huniq
    rw [State.applySubst_removeAbs hinj.absId, ← State.union_removeAbs_right (havoid.freshAbsId A.absId)] at hrel_u
    exact Reorg.endAbstraction hm hA_u hrel_u huniq_u
  | seq h₁ _ ih₁ ih₂ =>
    exact Reorg.seq (ih₁ hdom hinv) (ih₂ (fun x => (h₁.var_none_iff x).trans (hdom x)) (fun ℓ hnot => ExtBorrowInv.of_reorg h₁ (hinv ℓ hnot)))
  | none Ω =>
    exact Reorg.none (Ω_f.union (Ω.applySubst sub))

-- FIXME: Adapted from ProjOutput.frame_applySubst_of_callFrame. CallFrameSubst should later be unified with CallFrameSubst.
theorem ProjOutput.frame_applySubst_of_callFrame {sub : IdSubst} {Ω_l Ω_f Ω : State}
    {τ : Ty} {v : Val} {A : RegionVar → List Val}
    (hproj : ProjOutput Ω τ v A)
    (havoid : CallFrameSubst sub Ω_l Ω_f)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω) :
    ProjOutput (Ω_f.union (Ω.applySubst sub)) τ (v.applySubst sub)
      (fun ρ => (A ρ).map (Val.applySubst sub)) := by
  have hinj := havoid.inj
  induction hproj with
  | @symbolic τ σ hnoBor hfresh =>
    exact ProjOutput.symbolic hnoBor
      (State.FreshSym.union (havoid.freshSym σ) (hfresh.applySubst hinj))
  | pair h₀ _ hdisj ih₀ ih₁ =>
    have hp := ProjOutput.pair ih₀ ih₁ (hdisj.applySubst hinj h₀)
    simpa [Val.applySubst, List.map_append] using hp
  | @shared ρ τ σ ℓ hnoBor hfreshSym hfreshLoan =>
    have hfn : (fun ρ_1 => List.map (Val.applySubst sub)
        (if (ρ_1 == ρ) = Bool.true then [Val.loanShr ℓ (Val.sym σ τ)] else [])) =
      (fun ρ' => if (ρ' == ρ) = Bool.true then [Val.loanShr (sub.loan ℓ) (Val.sym (sub.sym σ) τ)] else []) := by
      funext ρ'
      by_cases hρ : ρ' == ρ <;> simp [hρ, Val.applySubst]
    rw [hfn]
    exact ProjOutput.shared hnoBor
      (State.FreshSym.union (havoid.freshSym σ) (hfreshSym.applySubst hinj))
      (State.FreshLoan.union (by solve_borrow_f) (hfreshLoan.applySubst hinj))
  | @«mut» ρ τ σ ℓ hnoBor hfreshSym hfreshLoan =>
    have hfn : (fun ρ_1 => List.map (Val.applySubst sub)
        (if (ρ_1 == ρ) = Bool.true then [Val.loanMut ℓ τ] else [])) =
      (fun ρ' => if (ρ' == ρ) = Bool.true then [Val.loanMut (sub.loan ℓ) τ] else []) := by
      funext ρ'
      by_cases hρ : ρ' == ρ <;> simp [hρ, Val.applySubst]
    rw [hfn]
    exact ProjOutput.mut hnoBor
      (State.FreshSym.union (havoid.freshSym σ) (hfreshSym.applySubst hinj))
      (State.FreshLoan.union (by solve_borrow_f) (hfreshLoan.applySubst hinj))

-- FIXME: Adapted from InstSig.frame_applySubst_of_callFrame. CallFrameSubst should later be unified with CallFrameSubst.
theorem InstSig.frame_applySubst_of_callFrame {sub : IdSubst} {Ω_l Ω_f Ω : State}
    {regions : List RegionVar} {paramTys : List Ty}
    {argVals : List Val} {retTy : Ty} {As : List RegionAbs} {v_out : Val}
    (hinst : InstSig Ω regions paramTys argVals retTy As v_out)
    (havoid : CallFrameSubst sub Ω_l Ω_f)
    (hdom : ∀ x : Var, Ω (.var x) = none ↔ Ω_l (.var x) = none)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω) :
    InstSig (Ω_f.union (Ω.applySubst sub)) regions paramTys (argVals.map (Val.applySubst sub))
      retTy (As.map (RegionAbs.applySubst sub)) (v_out.applySubst sub) := by
  have hinj := havoid.inj
  have hdisj := havoid.disjoint hdom
  cases hinst with
  | @mk A_in A_out absIds v_out hlen hnodupAbs hfreshAbs htyped hin hout hshrValid hdisjOut =>
    have hlen' : (absIds.map sub.absId).length = regions.length := by simp [hlen]
    have hnodup' : (absIds.map sub.absId).Nodup := nodup_map_of_injective hinj.absId hnodupAbs
    have hfreshAbs' : ∀ a ∈ absIds.map sub.absId, (Ω_f.union (Ω.applySubst sub)).FreshAbsId a := by
      intro a ha
      obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
      exact State.FreshAbsId.union (havoid.freshAbsId a₀) ((hfreshAbs a₀ ha₀).applySubst hinj)
    have htyped' : List.Forall₂ (WellTypedArg (Ω_f.union (Ω.applySubst sub)) regions)
        (argVals.map (Val.applySubst sub)) paramTys := by
      clear hin hshrValid hdisjOut
      induction htyped with
      | nil => exact List.Forall₂.nil
      | cons hhead _ ih =>
        exact List.Forall₂.cons ((hhead.applySubst hinj).frame_left hdisj) ih
    have hin' : ∀ ρ ∈ regions, ProjInputs ρ (argVals.map (Val.applySubst sub)) paramTys
        ((A_in ρ).map (Val.applySubst sub)) :=
      fun ρ hρ => (hin ρ hρ).applySubst sub
    have hout' := hout.frame_applySubst_of_callFrame havoid hinv
    have hshrValid' : ∀ v' ∈ argVals.map (Val.applySubst sub), ∀ ℓ',
        v'.containsBorrowShrRes ℓ' = Bool.true →
        ∃ h' v_shr', (Ω_f.union (Ω.applySubst sub)).lookup h' = some (.loanShr ℓ' v_shr') := by
      intro v' hv' ℓ' hbor'
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv'
      obtain ⟨ℓ, rfl⟩ := containsBorrowShrRes_image_loan sub v hbor'
      have hbor : v.containsBorrowShrRes ℓ = Bool.true := by
        rwa [← Val.containsBorrowShrRes_applySubst hinj.loan v ℓ]
      obtain ⟨h, v_shr, hlook⟩ := hshrValid v hv ℓ hbor
      exact ⟨h.applySubst sub, v_shr.applySubst sub,
        State.lookup_union_right hdisj (State.lookup_applySubst_of_eq hinj hlook)⟩
    have hmk := InstSig.mk hlen' hnodup' hfreshAbs' htyped' hin' hout' hshrValid'
      (InstSig.disjOut_applySubst hinj.loan hdisjOut)
    have hvals : ∀ ρ, ((A_in ρ).map (Val.applySubst sub)).flatMap Val.flattenProjInput ++
        (A_out ρ).map (Val.applySubst sub) =
        ((A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ).map (Val.applySubst sub) := by
      intro ρ
      rw [flatMap_flattenProjInput_applySubst, List.map_append]
    have hmap_eq : (((absIds.map sub.absId).zip regions).map (fun (a, ρ) =>
        { absId := a
          regions := [ρ]
          vals := ((A_in ρ).map (Val.applySubst sub)).flatMap Val.flattenProjInput ++
            (A_out ρ).map (Val.applySubst sub) : RegionAbs })) =
      ((absIds.zip regions).map (fun (a, ρ) =>
        { absId := a
          regions := [ρ]
          vals := (A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ : RegionAbs })).map
        (RegionAbs.applySubst sub) := by
      simp only [hvals]
      exact zip_map_abs_applySubst sub absIds regions
        (fun ρ => (A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ)
    rwa [hmap_eq] at hmk

theorem State.envTypesPreserved_union_right {Ω_f Ω₁ Ω₂ : State}
    (hdisj₁ : Ω_f.Disjoint Ω₁) (hdisj₂ : Ω_f.Disjoint Ω₂)
    (htys : Ω₁.envTypesPreserved Ω₂ = Bool.true) :
    (Ω_f.union Ω₁).envTypesPreserved (Ω_f.union Ω₂) = Bool.true := by
  simp only [State.envTypesPreserved, List.all_eq_true]
  intro ⟨id, w⟩ hmem
  have hget : (Ω_f.union Ω₁) id = some w :=
    (Iris.Std.LawfulFiniteMap.toList_get (M := StateF)
      (m := (Ω_f.union Ω₁).env) (k := id) (v := w)).mp hmem
  rw [State.union_apply] at hget
  cases h₁ : Ω₁ id with
  | some w₁ =>
    rw [h₁, Option.some_or, Option.some.injEq] at hget
    subst hget
    rcases hdisj₁.1 id with hf | hnone₁
    · rw [State.union_apply, hf, Option.or_none]
      cases h₂ : Ω₂ id with
      | none => rfl
      | some w₂ =>
        have hrel := State.eqUpToRegions_of_envTypesPreserved htys h₁ h₂
        simpa [stateValTy_eq] using hrel
    · rw [h₁] at hnone₁; contradiction
  | none =>
    rw [h₁, Option.none_or] at hget
    rcases hdisj₂.1 id with hf | hnone₂
    · rw [hget] at hf; contradiction
    · simp [State.union_apply, hnone₂, hget, EqUpToRegions.refl]

-- FIXME: Adapted from SymEvalStmt.frame_applySubst_of_callFrame. CallFrameSubst should later be unified with CallFrameSubst.
theorem SymEvalStmt.frame_applySubst_of_callFrame {sub : IdSubst} {prog : Prog} {Ω_l Ω_f Ω : State}
    {s : Stmt} {S : List (Outcome × State)}
    (heval : SymEvalStmt prog Ω s S)
    (havoid : CallFrameSubst sub Ω_l Ω_f)
    (hdom : ∀ x : Var, Ω (.var x) = none ↔ Ω_l (.var x) = none)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω) :
    SymEvalStmt prog (Ω_f.union (Ω.applySubst sub)) s
      (S.map (fun (r, Ω') => (r, Ω_f.union (Ω'.applySubst sub)))) := by
  have hinj := havoid.inj
  have hvar := havoid.var_eq
  refine @SymEvalStmt.rec prog
    (fun Ω s S _ =>
      (∀ x : Var, Ω (.var x) = none ↔ Ω_l (.var x) = none) →
      (∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω) →
      SymEvalStmt prog (Ω_f.union (Ω.applySubst sub)) s
        (S.map (fun (r, Ω') => (r, Ω_f.union (Ω'.applySubst sub)))))
    (fun S₀ s₁ S _ =>
      (∀ {r : Outcome} {Ω' : State}, (r, Ω') ∈ S₀ → ∀ x : Var, Ω' (.var x) = none ↔ Ω_l (.var x) = none) →
      (∀ {r : Outcome} {Ω' : State}, (r, Ω') ∈ S₀ → ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω') →
      SymEvalCont prog (S₀.map (fun (r, Ω') => (r, Ω_f.union (Ω'.applySubst sub)))) s₁
        (S.map (fun (r, Ω') => (r, Ω_f.union (Ω'.applySubst sub)))))
    (fun S_body s S _ =>
      (∀ {r : Outcome} {Ω' : State}, (r, Ω') ∈ S_body → ∀ x : Var, Ω' (.var x) = none ↔ Ω_l (.var x) = none) →
      (∀ {r : Outcome} {Ω' : State}, (r, Ω') ∈ S_body → ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω') →
      SymEvalLoopCont prog (S_body.map (fun (r, Ω') => (r, Ω_f.union (Ω'.applySubst sub)))) s
        (S.map (fun (r, Ω') => (r, Ω_f.union (Ω'.applySubst sub)))))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
    Ω s S heval hdom hinv
  · -- reorg
    intro Ω₀ Ω₁ s S hreorg _ ih hdom₀ hinv₀
    exact SymEvalStmt.reorg (hreorg.frame_applySubst_of_callFrame havoid hdom₀ hinv₀)
      (ih (fun x => (hreorg.var_none_iff x).trans (hdom₀ x)) (fun ℓ hnot => ExtBorrowInv.of_reorg hreorg (hinv₀ ℓ hnot)))
  · -- skip
    intro Ω hdom hinv
    exact SymEvalStmt.skip (Ω_f.union (Ω.applySubst sub))
  · -- seq
    intro Ω s₀ s₁ S₀ S heval₀ _ ih₀ ih_cont hdom₀ hinv₀
    exact SymEvalStmt.seq (ih₀ hdom₀ hinv₀)
      (ih_cont (fun hmem x => (heval₀.var_none_iff hmem x).trans (hdom₀ x)) (fun hmem ℓ hnot => ExtBorrowInv.of_symEvalStmt heval₀ (hinv₀ ℓ hnot) hmem))
  · -- ifTrue
    intro Ω Ω' op s₀ s₁ S hcond _ htys ih hdom₀ hinv₀
    have hdom' : ∀ x : Var, Ω' (.var x) = none ↔ Ω_l (.var x) = none :=
      fun x => (hcond.var_none_iff x).trans (hdom₀ x)
    exact SymEvalStmt.ifTrue (hcond.frame_applySubst_of_callFrame havoid hdom₀ hinv₀)
      (ih hdom' (fun ℓ hnot => (hinv₀ ℓ hnot).of_evalOp hcond))
      (State.envTypesPreserved_union_right (havoid.disjoint hdom₀) (havoid.disjoint hdom')
        (State.envTypesPreserved_applySubst hinj htys))
  · -- ifFalse
    intro Ω Ω' op s₀ s₁ S hcond _ htys ih hdom₀ hinv₀
    have hdom' : ∀ x : Var, Ω' (.var x) = none ↔ Ω_l (.var x) = none :=
      fun x => (hcond.var_none_iff x).trans (hdom₀ x)
    exact SymEvalStmt.ifFalse (hcond.frame_applySubst_of_callFrame havoid hdom₀ hinv₀)
      (ih hdom' (fun ℓ hnot => (hinv₀ ℓ hnot).of_evalOp hcond))
      (State.envTypesPreserved_union_right (havoid.disjoint hdom₀) (havoid.disjoint hdom')
        (State.envTypesPreserved_applySubst hinj htys))
  · -- ifSymbolic
    intro Ω Ω' op v σ s₀ s₁ S₀ S₁ hcond hsym _ _ htys ih₀ ih₁ hdom₀ hinv₀
    have hsym' : (v.applySubst sub).stripLoans = .sym (sub.sym σ) .bool := by
      rw [Val.stripLoans_applySubst, hsym]; rfl
    have hdom' : ∀ x : Var, Ω' (.var x) = none ↔ Ω_l (.var x) = none :=
      fun x => (hcond.var_none_iff x).trans (hdom₀ x)
    have hinv' : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω' := fun ℓ hnot => (hinv₀ ℓ hnot).of_evalOp hcond
    have ih₀' := ih₀ (fun x => (State.substSym_apply_eq_none_iff Ω' σ .true (.var x)).trans (hdom' x)) (fun ℓ hnot => ExtBorrowInv.of_substSym (by rfl) (hinv' ℓ hnot))
    have ih₁' := ih₁ (fun x => (State.substSym_apply_eq_none_iff Ω' σ .false (.var x)).trans (hdom' x)) (fun ℓ hnot => ExtBorrowInv.of_substSym (by rfl) (hinv' ℓ hnot))
    have heq₀ : Ω_f.union ((Ω'.substSym σ .true).applySubst sub) =
        (Ω_f.union (Ω'.applySubst sub)).substSym (sub.sym σ) .true := by
      rw [← State.substSym_applySubst hinj, ← State.union_substSym_right (havoid.freshSym σ)]
      rfl
    have heq₁ : Ω_f.union ((Ω'.substSym σ .false).applySubst sub) =
        (Ω_f.union (Ω'.applySubst sub)).substSym (sub.sym σ) .false := by
      rw [← State.substSym_applySubst hinj, ← State.union_substSym_right (havoid.freshSym σ)]
      rfl
    rw [heq₀] at ih₀'
    rw [heq₁] at ih₁'
    rw [List.map_append]
    exact SymEvalStmt.ifSymbolic (hcond.frame_applySubst_of_callFrame havoid hdom₀ hinv₀) hsym' ih₀' ih₁'
      (State.envTypesPreserved_union_right (havoid.disjoint hdom₀) (havoid.disjoint hdom')
        (State.envTypesPreserved_applySubst hinj htys))
  · -- matchSum
    intro Ω p s₀ s₁ s v S hread hbranch _ ih hdom₀ hinv₀
    have hdisj := havoid.disjoint hdom₀
    exact SymEvalStmt.matchSum
      ((hread.applySubst_idVar hinj hvar).frame_left hdisj)
      (hbranch.applySubst_idVar sub)
      (ih hdom₀ hinv₀)
  · -- matchSymbolic
    intro Ω p v σ σ₀ σ₁ τ₀ τ₁ s₀ s₁ S₀ S₁ hread hsym hfresh₀ hfresh₁ _ _ ih₀ ih₁ hdom₀ hinv₀
    have hdisj := havoid.disjoint hdom₀
    have hsym' : (v.applySubst sub).stripLoans = .sym (sub.sym σ) (.sum τ₀ τ₁) := by
      rw [Val.stripLoans_applySubst, hsym]; rfl
    have ih₀' := ih₀ (fun x => (State.substSym_apply_eq_none_iff Ω σ (.left (.sym σ₀ τ₀) τ₁) (.var x)).trans (hdom₀ x)) (fun ℓ hnot => ExtBorrowInv.of_substSym (by rfl) (hinv₀ ℓ hnot))
    have ih₁' := ih₁ (fun x => (State.substSym_apply_eq_none_iff Ω σ (.right (.sym σ₁ τ₁) τ₀) (.var x)).trans (hdom₀ x)) (fun ℓ hnot => ExtBorrowInv.of_substSym (by rfl) (hinv₀ ℓ hnot))
    have heq₀ : Ω_f.union ((Ω.substSym σ (.left (.sym σ₀ τ₀) τ₁)).applySubst sub) =
        (Ω_f.union (Ω.applySubst sub)).substSym (sub.sym σ) (.left (.sym (sub.sym σ₀) τ₀) τ₁) := by
      rw [← State.substSym_applySubst hinj, ← State.union_substSym_right (havoid.freshSym σ)]
      rfl
    have heq₁ : Ω_f.union ((Ω.substSym σ (.right (.sym σ₁ τ₁) τ₀)).applySubst sub) =
        (Ω_f.union (Ω.applySubst sub)).substSym (sub.sym σ) (.right (.sym (sub.sym σ₁) τ₁) τ₀) := by
      rw [← State.substSym_applySubst hinj, ← State.union_substSym_right (havoid.freshSym σ)]
      rfl
    rw [heq₀] at ih₀'
    rw [heq₁] at ih₁'
    rw [List.map_append]
    exact SymEvalStmt.matchSymbolic
      ((hread.applySubst_idVar hinj hvar).frame_left hdisj)
      hsym'
      (State.FreshSym.union (havoid.freshSym σ₀) (hfresh₀.applySubst hinj))
      (State.FreshSym.union (havoid.freshSym σ₁) (hfresh₁.applySubst hinj))
      ih₀' ih₁'
  · -- output
    intro Ω p v v' hread hcopy hdom₀ hinv₀
    have hdisj := havoid.disjoint hdom₀
    exact SymEvalStmt.output
      ((hread.applySubst_idVar hinj hvar).frame_left hdisj)
      (hcopy.frame_applySubst_of_callFrame havoid)
  · -- assign
    intro Ω Ω' Ω'' p rv h v v_p u hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v
      htys_rv hty_v hty_p hty_bor hdom₀ hinv₀
    have hrv_u := hrv.frame_applySubst_of_callFrame havoid hdom₀ hinv₀
    have hdom' : ∀ x : Var, Ω' (.var x) = none ↔ Ω_l (.var x) = none :=
      fun x => (hrv.var_none_iff x).trans (hdom₀ x)
    have hdisj' := havoid.disjoint hdom'
    have hres_u := (hres.applySubst_idVar hinj hvar).frame_left hdisj'
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hupd_sub := State.update_applySubst hinj hupd
    have hfresh_sub : (Ω''.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      have happ := Ω''.applySubst_apply hinj (.unnamed u)
      simpa [hfresh] using happ
    have hfresh_u : (Ω_f.union (Ω''.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      simp [State.union_apply, havoid.freshUnnamed u, hfresh_sub]
    simp only [List.map, State.applySubst_set hinj, IdSubst.applyIdent_unnamed]
    rw [State.union_set_right]
    exact SymEvalStmt.assign hrv_u hres_u
      (State.lookup_union_right hdisj' hlook_sub) (by simpa using hoverwrite)
      (State.update_union_right hdisj' hlook_sub hupd_sub) hfresh_u
      (by simpa using hsize_p) (by simpa using hsize_v)
      (State.envTypesPreserved_union_right (havoid.disjoint hdom₀) hdisj'
        (State.envTypesPreserved_applySubst hinj htys_rv))
      (by simpa [Val.applySubst_ty] using hty_v)
      (by
        intro hp
        have hp' : v_p.isBot = Bool.false ∨ ∀ id, h ≠ .id id :=
          hp.elim (fun hb => Or.inl (by simpa using hb))
            (fun hne => Or.inr (Hole.ne_id_of_applySubst_ne_id hne))
        simpa [Val.applySubst_ty] using hty_p hp')
      (by simpa [Val.applySubst_ty] using hty_bor)
  · -- ret
    intro Ω _ _
    exact SymEvalStmt.ret (Ω_f.union (Ω.applySubst sub))
  · -- panic
    intro Ω _ _
    exact SymEvalStmt.panic (Ω_f.union (Ω.applySubst sub))
  · -- brk
    intro Ω i _ _
    exact SymEvalStmt.brk (Ω_f.union (Ω.applySubst sub)) i
  · -- cont
    intro Ω i _ _
    exact SymEvalStmt.cont (Ω_f.union (Ω.applySubst sub)) i
  · -- loop
    intro Ω s S_body S hbody _ ih_body ih_cont hdom₀ hinv₀
    exact SymEvalStmt.loop (ih_body hdom₀ hinv₀)
      (ih_cont (fun hmem x => (hbody.var_none_iff hmem x).trans (hdom₀ x)) (fun hmem ℓ hnot => ExtBorrowInv.of_symEvalStmt hbody (hinv₀ ℓ hnot) hmem))
  · -- callSymbolic
    intro Ω₀ Ω_n Ω_abs Ω' dest fnName args fd argVals As v_out v_p h u
      hfd hargs hinst habs hres hlook hoverwrite hupd hfresh hsize_p hsize_v
      htys_args hret_regs hret_noMut hty_out hty_p hty_bor hdom₀ hinv₀
    have hargs_u := hargs.frame_applySubst_of_callFrame havoid hdom₀ hinv₀
    have hdom_n : ∀ x : Var, Ω_n (.var x) = none ↔ Ω_l (.var x) = none :=
      fun x => (hargs.var_none_iff x).trans (hdom₀ x)
    have hinv_n : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω_n :=
      fun ℓ hnot => ExtBorrowInv.of_evalArgs hargs (hinv₀ ℓ hnot)
    have hinst_u := hinst.frame_applySubst_of_callFrame havoid hdom_n hinv_n
    have habs_u : Ω_f.union (Ω_abs.applySubst sub) =
        (Ω_f.union (Ω_n.applySubst sub)).pushAbsList (As.map (RegionAbs.applySubst sub)) := by
      rw [habs, State.applySubst_pushAbsList, State.union_pushAbsList_right]
    have hdom_abs : ∀ x : Var, Ω_abs (.var x) = none ↔ Ω_l (.var x) = none := by
      intro x; rw [habs, State.pushAbsList_apply]; exact hdom_n x
    have hdisj_abs := havoid.disjoint hdom_abs
    have hres_u := (hres.applySubst_idVar hinj hvar).frame_left hdisj_abs
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hupd_sub := State.update_applySubst hinj hupd
    have hfresh_sub : (Ω'.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      have happ := Ω'.applySubst_apply hinj (.unnamed u)
      simpa [hfresh] using happ
    have hfresh_u : (Ω_f.union (Ω'.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      simp [State.union_apply, havoid.freshUnnamed u, hfresh_sub]
    simp only [List.map, State.applySubst_set hinj, IdSubst.applyIdent_unnamed]
    rw [State.union_set_right]
    exact SymEvalStmt.callSymbolic hfd hargs_u hinst_u habs_u hres_u
      (State.lookup_union_right hdisj_abs hlook_sub) (by simpa using hoverwrite)
      (State.update_union_right hdisj_abs hlook_sub hupd_sub) hfresh_u
      (by simpa using hsize_p) (by simpa using hsize_v)
      (State.envTypesPreserved_union_right (havoid.disjoint hdom₀) (havoid.disjoint hdom_n)
        (State.envTypesPreserved_applySubst hinj htys_args))
      hret_regs hret_noMut
      (by simpa [Val.applySubst_ty] using hty_out)
      (by
        intro hp
        have hp' : v_p.isBot = Bool.false ∨ ∀ id, h ≠ .id id :=
          hp.elim (fun hb => Or.inl (by simpa using hb))
            (fun hne => Or.inr (Hole.ne_id_of_applySubst_ne_id hne))
        simpa [Val.applySubst_ty] using hty_p hp')
      (by simpa [Val.applySubst_ty] using hty_bor)
  · -- join
    intro Ω s S₀ S heval₀ hjoin hback ih hdom₀ hinv₀
    refine SymEvalStmt.join (ih hdom₀ hinv₀) ?_ ?_
    · intro r Ω₀' hmem₀
      obtain ⟨⟨r', Ω₀⟩, hmem₀_orig, hEq⟩ := List.mem_map.mp hmem₀
      cases hEq
      obtain ⟨Ω₁, hmem₁, hrel⟩ := hjoin r Ω₀ hmem₀_orig
      have hdom_b : ∀ x : Var, Ω₀ (.var x) = none ↔ Ω_l (.var x) = none :=
        fun x => (heval₀.var_none_iff hmem₀_orig x).trans (hdom₀ x)
      exact ⟨Ω_f.union (Ω₁.applySubst sub),
        List.mem_map_of_mem (f := fun (r, Ω') => (r, Ω_f.union (Ω'.applySubst sub))) hmem₁,
        hrel.frame_applySubst_of_callFrame havoid hdom_b (fun ℓ hnot => ExtBorrowInv.of_symEvalStmt heval₀ (hinv₀ ℓ hnot) hmem₀_orig)⟩
    · intro r Ω₁' hmem₁
      obtain ⟨⟨r', Ω₁⟩, hmem₁_orig, hEq⟩ := List.mem_map.mp hmem₁
      cases hEq
      obtain ⟨Ω₀, hmem₀, hrel⟩ := hback r Ω₁ hmem₁_orig
      have hdom_b : ∀ x : Var, Ω₀ (.var x) = none ↔ Ω_l (.var x) = none :=
        fun x => (heval₀.var_none_iff hmem₀ x).trans (hdom₀ x)
      exact ⟨Ω_f.union (Ω₀.applySubst sub),
        List.mem_map_of_mem (f := fun (r, Ω') => (r, Ω_f.union (Ω'.applySubst sub))) hmem₀,
        hrel.frame_applySubst_of_callFrame havoid hdom_b (fun ℓ hnot => ExtBorrowInv.of_symEvalStmt heval₀ (hinv₀ ℓ hnot) hmem₀)⟩
  · -- loopFixpoint
    intro Ω₀ Ω_inv s S_body S_exit S hinit hbody hinv_loop hexit _ ih_body ih_cont hdom₀ hinv₀
    have hdom_inv : ∀ x : Var, Ω_inv (.var x) = none ↔ Ω_l (.var x) = none :=
      fun x => (hinit.var_eq_none_iff x).symm.trans (hdom₀ x)
    refine SymEvalStmt.loopFixpoint
      (hinit.frame_applySubst_of_callFrame havoid hdom₀ hinv₀)
      (ih_body hdom_inv (fun ℓ hnot => ExtBorrowInv.of_stateRel hinit (hinv₀ ℓ hnot))) ?_ ?_
      (ih_cont (fun hmem x => (hbody.var_none_iff (hexit _ _ hmem) x).trans (hdom_inv x)) (fun hmem ℓ hnot => ExtBorrowInv.of_symEvalStmt hbody (ExtBorrowInv.of_stateRel hinit (hinv₀ ℓ hnot)) (hexit _ _ hmem)))
    · intro r Ω' hmem
      obtain ⟨⟨r', Ω_b⟩, hmem_b, hEq⟩ := List.mem_map.mp hmem
      cases hEq
      rcases hinv_loop r Ω_b hmem_b with ⟨rfl, hrel⟩ | hex
      · have hdom_b : ∀ x : Var, Ω_b (.var x) = none ↔ Ω_l (.var x) = none :=
          fun x => (hbody.var_none_iff hmem_b x).trans (hdom_inv x)
        exact Or.inl ⟨rfl, hrel.frame_applySubst_of_callFrame havoid hdom_b (fun ℓ hnot => ExtBorrowInv.of_symEvalStmt hbody (ExtBorrowInv.of_stateRel hinit (hinv₀ ℓ hnot)) hmem_b)⟩
      · exact Or.inr (List.mem_map_of_mem (f := fun (r, Ω') => (r, Ω_f.union (Ω'.applySubst sub))) hex)
    · intro r Ω' hmem
      obtain ⟨⟨r', Ω_e⟩, hmem_e, hEq⟩ := List.mem_map.mp hmem
      cases hEq
      exact List.mem_map_of_mem (f := fun (r, Ω') => (r, Ω_f.union (Ω'.applySubst sub))) (hexit r Ω_e hmem_e)
  · -- postReorg
    intro Ω s S₀ S heval₀ hreorg hback ih hdom₀ hinv₀
    refine SymEvalStmt.postReorg (ih hdom₀ hinv₀) ?_ ?_
    · intro r Ω₀' hmem₀
      obtain ⟨⟨r', Ω₀⟩, hmem₀_orig, hEq⟩ := List.mem_map.mp hmem₀
      cases hEq
      obtain ⟨Ω₁, hmem₁, hrg⟩ := hreorg r Ω₀ hmem₀_orig
      have hdom_b : ∀ x : Var, Ω₀ (.var x) = none ↔ Ω_l (.var x) = none :=
        fun x => (heval₀.var_none_iff hmem₀_orig x).trans (hdom₀ x)
      exact ⟨Ω_f.union (Ω₁.applySubst sub),
        List.mem_map_of_mem (f := fun (r, Ω') => (r, Ω_f.union (Ω'.applySubst sub))) hmem₁,
        hrg.frame_applySubst_of_callFrame havoid hdom_b (fun ℓ hnot => ExtBorrowInv.of_symEvalStmt heval₀ (hinv₀ ℓ hnot) hmem₀_orig)⟩
    · intro r Ω₁' hmem₁
      obtain ⟨⟨r', Ω₁⟩, hmem₁_orig, hEq⟩ := List.mem_map.mp hmem₁
      cases hEq
      obtain ⟨Ω₀, hmem₀, hrg⟩ := hback r Ω₁ hmem₁_orig
      have hdom_b : ∀ x : Var, Ω₀ (.var x) = none ↔ Ω_l (.var x) = none :=
        fun x => (heval₀.var_none_iff hmem₀ x).trans (hdom₀ x)
      exact ⟨Ω_f.union (Ω₀.applySubst sub),
        List.mem_map_of_mem (f := fun (r, Ω') => (r, Ω_f.union (Ω'.applySubst sub))) hmem₀,
        hrg.frame_applySubst_of_callFrame havoid hdom_b (fun ℓ hnot => ExtBorrowInv.of_symEvalStmt heval₀ (hinv₀ ℓ hnot) hmem₀)⟩
  · -- SymEvalCont.nil
    intro s₁ _ _
    exact SymEvalCont.nil s₁
  · -- SymEvalCont.consUnit
    intro Ω rest S₁ S_rest s₁ _ _ ih₁ ih_rest hdom_list hinv_list
    rw [List.map_append]
    exact SymEvalCont.consUnit
      (ih₁ (hdom_list (List.mem_cons_self ..)) (hinv_list (List.mem_cons_self ..)))
      (ih_rest (fun hmem => hdom_list (List.mem_cons_of_mem _ hmem)) (fun hmem => hinv_list (List.mem_cons_of_mem _ hmem)))
  · -- SymEvalCont.consNonUnit
    intro r Ω rest S_rest s₁ hr _ ih_rest hdom_list hinv_list
    exact SymEvalCont.consNonUnit hr
      (ih_rest (fun hmem => hdom_list (List.mem_cons_of_mem _ hmem)) (fun hmem => hinv_list (List.mem_cons_of_mem _ hmem)))
  · -- SymEvalLoopCont.nil
    intro s _ _
    exact SymEvalLoopCont.nil s
  · -- SymEvalLoopCont.consBreakInner
    intro Ω rest S_rest s _ ih_rest hdom_list hinv_list
    exact SymEvalLoopCont.consBreakInner
      (ih_rest (fun hmem => hdom_list (List.mem_cons_of_mem _ hmem)) (fun hmem => hinv_list (List.mem_cons_of_mem _ hmem)))
  · -- SymEvalLoopCont.consBreakOuter
    intro i Ω rest S_rest s _ ih_rest hdom_list hinv_list
    exact SymEvalLoopCont.consBreakOuter
      (ih_rest (fun hmem => hdom_list (List.mem_cons_of_mem _ hmem)) (fun hmem => hinv_list (List.mem_cons_of_mem _ hmem)))
  · -- SymEvalLoopCont.consContinueInner
    intro Ω rest S_loop S_rest s _ _ ih_loop ih_rest hdom_list hinv_list
    rw [List.map_append]
    exact SymEvalLoopCont.consContinueInner
      (ih_loop (hdom_list (List.mem_cons_self ..)) (hinv_list (List.mem_cons_self ..)))
      (ih_rest (fun hmem => hdom_list (List.mem_cons_of_mem _ hmem)) (fun hmem => hinv_list (List.mem_cons_of_mem _ hmem)))
  · -- SymEvalLoopCont.consContinueOuter
    intro i Ω rest S_rest s _ ih_rest hdom_list hinv_list
    exact SymEvalLoopCont.consContinueOuter
      (ih_rest (fun hmem => hdom_list (List.mem_cons_of_mem _ hmem)) (fun hmem => hinv_list (List.mem_cons_of_mem _ hmem)))
  · -- SymEvalLoopCont.consPanic
    intro Ω rest S_rest s _ ih_rest hdom_list hinv_list
    exact SymEvalLoopCont.consPanic
      (ih_rest (fun hmem => hdom_list (List.mem_cons_of_mem _ hmem)) (fun hmem => hinv_list (List.mem_cons_of_mem _ hmem)))
  · -- SymEvalLoopCont.consReturn
    intro Ω rest S_rest s _ ih_rest hdom_list hinv_list
    exact SymEvalLoopCont.consReturn
      (ih_rest (fun hmem => hdom_list (List.mem_cons_of_mem _ hmem)) (fun hmem => hinv_list (List.mem_cons_of_mem _ hmem)))

theorem SubstAvoidsFrame.toCallFrameSubst {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f) :
    CallFrameSubst sub Ω_l Ω_f where
  inj := havoid.inj
  var_eq := havoid.var_eq
  freshSym := havoid.freshSym
  freshAbsId := havoid.freshAbsId
  freshUnnamed := havoid.freshUnnamed
  disj_var := havoid.disj_var
  extBorrow := fun ℓ hnot => False.elim (hnot (havoid.freshLoan ℓ))
  noLoanShr_f_of_borrowMut := fun ℓ _ => State.not_containsLoanShr_of_freshLoan (havoid.freshLoan ℓ)
  noLoanMut_f_of_borrowShrRes := fun ℓ _ => State.not_containsLoanMut_of_freshLoan (havoid.freshLoan ℓ)
  noBorrowMut_f := fun ℓ hnot => False.elim (hnot (havoid.freshLoan ℓ))
  noBorrowShrRes_f_of_borrowMut := fun ℓ _ => State.not_containsBorrowShrRes_of_freshLoan (havoid.freshLoan ℓ)

theorem SubstAvoidsFrame.extBorrowInv {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f) (Ω : State) :
    ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω :=
  fun ℓ hnot => False.elim (hnot (havoid.freshLoan ℓ))

theorem Hole.uniqueAbsIn_frame_applySubst_of_avoids {sub : IdSubst} {Ω_l Ω_f Ω_a : State}
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f) {h : Hole} (huniq : h.UniqueAbsIn Ω_a) :
    (h.applySubst sub).UniqueAbsIn (Ω_f.union (Ω_a.applySubst sub)) :=
  Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid.toCallFrameSubst huniq

theorem SharedReborrowVal.frame_applySubst_of_avoids {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f)
    {Ω_a : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω_a v v_k v_f splits) :
    SharedReborrowVal (Ω_f.union (Ω_a.applySubst sub))
      (v.applySubst sub) (v_k.applySubst sub) (v_f.applySubst sub)
      (splits.map (fun p => (sub.loan p.1, sub.loan p.2))) :=
  h.frame_applySubst_of_callFrame havoid.toCallFrameSubst

theorem RewriteBorrowShr.frame_applySubst_of_avoids {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f)
    {ℓ₀ ℓ₁ : Loan} {Ω_a Ω_b : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω_a Ω_b)
    (hdom : ∀ x : Var, Ω_a (.var x) = none ↔ Ω_l (.var x) = none) :
    RewriteBorrowShr (sub.loan ℓ₀) (sub.loan ℓ₁)
      (Ω_f.union (Ω_a.applySubst sub)) (Ω_f.union (Ω_b.applySubst sub)) :=
  hrew.frame_applySubst_of_callFrame havoid.toCallFrameSubst hdom

theorem RewriteBorrowShrRes.frame_applySubst_of_avoids {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f)
    {ℓ₀ ℓ₁ : Loan} {Ω_a Ω_b : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω_a Ω_b)
    (hdom : ∀ x : Var, Ω_a (.var x) = none ↔ Ω_l (.var x) = none) :
    RewriteBorrowShrRes (sub.loan ℓ₀) (sub.loan ℓ₁)
      (Ω_f.union (Ω_a.applySubst sub)) (Ω_f.union (Ω_b.applySubst sub)) :=
  hrew.frame_applySubst_of_callFrame havoid.toCallFrameSubst hdom

theorem RewriteBorrowShrList.frame_applySubst_of_avoids {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f)
    {splits : List (Loan × Loan)} {Ω_a Ω_b : State}
    (hrew : RewriteBorrowShrList splits Ω_a Ω_b)
    (hdom : ∀ x : Var, Ω_a (.var x) = none ↔ Ω_l (.var x) = none) :
    RewriteBorrowShrList (splits.map (fun p => (sub.loan p.1, sub.loan p.2)))
      (Ω_f.union (Ω_a.applySubst sub)) (Ω_f.union (Ω_b.applySubst sub)) :=
  hrew.frame_applySubst_of_callFrame havoid.toCallFrameSubst hdom

theorem StateRel.frame_applySubst_of_avoids {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f)
    {Ω₁ Ω₂ : State} (hrel : StateRel Ω₁ Ω₂)
    (hdom : ∀ x : Var, Ω₁ (.var x) = none ↔ Ω_l (.var x) = none) :
    StateRel (Ω_f.union (Ω₁.applySubst sub)) (Ω_f.union (Ω₂.applySubst sub)) :=
  hrel.frame_applySubst_of_callFrame havoid.toCallFrameSubst hdom (havoid.extBorrowInv Ω₁)

/-- **Lemma D.3 (Frame Rule for `StateRel`, left-union form)**:
    If `StateRel Ω_l Ω_r` and `LeFramable Ω_l Ω_r Ω_f`, then
    `StateRel (Ω_f.union Ω_l) (Ω_f.union Ω_r)`. -/
theorem StateRel.frame_left {Ω_l Ω_r Ω_f : State}
    (hrel : StateRel Ω_l Ω_r) (hframe : LeFramable Ω_l Ω_r Ω_f) :
    StateRel (Ω_f.union Ω_l) (Ω_f.union Ω_r) := by
  have havoid := SubstAvoidsFrame.of_leFramable hframe
  have h := StateRel.frame_applySubst_of_avoids havoid hrel (fun _ => Iff.rfl)
  simpa using h

/-- **Lemma D.3 (Frame Rule for `StateRel`, right-union form when `Ω_f.abs = []`)**:
    If `StateRel Ω_l Ω_r`, `LeFramable Ω_l Ω_r Ω_f`, and `Ω_f.abs = []`, then
    `StateRel (Ω_l.union Ω_f) (Ω_r.union Ω_f)`. -/
theorem StateRel.frame {Ω_l Ω_r Ω_f : State}
    (hrel : StateRel Ω_l Ω_r) (hframe : LeFramable Ω_l Ω_r Ω_f) (habs : Ω_f.abs = []) :
    StateRel (Ω_l.union Ω_f) (Ω_r.union Ω_f) := by
  rw [State.union_comm_of_disjoint_of_abs_nil (fun id => (hframe.disj_left.1 id).symm) (Or.inr habs),
      State.union_comm_of_disjoint_of_abs_nil (fun id => (hframe.disj_right.1 id).symm) (Or.inr habs)]
  exact StateRel.frame_left hrel hframe

theorem CopyVal.frame_applySubst_of_avoids {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f)
    {m : SymMode} {Ω : State} {v v' : Val}
    (hcopy : CopyVal m Ω v v') :
    CopyVal m (Ω_f.union (Ω.applySubst sub)) (v.applySubst sub) (v'.applySubst sub) :=
  hcopy.frame_applySubst_of_callFrame havoid.toCallFrameSubst

theorem EvalOp.frame_applySubst_of_avoids {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f)
    {m : SymMode} {Ω₀ Ω₁ : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω₀ op v Ω₁)
    (hdom : ∀ x : Var, Ω₀ (.var x) = none ↔ Ω_l (.var x) = none) :
    EvalOp m (Ω_f.union (Ω₀.applySubst sub)) op (v.applySubst sub) (Ω_f.union (Ω₁.applySubst sub)) :=
  heval.frame_applySubst_of_callFrame havoid.toCallFrameSubst hdom (havoid.extBorrowInv Ω₀)

theorem SharedLoanStep.frame_applySubst_of_avoids {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f)
    {Ω : State} {v v' : Val} {ℓ : Loan}
    (hstep : SharedLoanStep Ω v v' ℓ) :
    SharedLoanStep (Ω_f.union (Ω.applySubst sub)) (v.applySubst sub) (v'.applySubst sub) (sub.loan ℓ) :=
  hstep.frame_applySubst_of_callFrame havoid.toCallFrameSubst (havoid.extBorrowInv Ω)

theorem EvalRval.frame_applySubst_of_avoids {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f)
    {m : SymMode} {Ω₀ Ω₁ : State} {rv : Rval} {v : Val}
    (heval : EvalRval m Ω₀ rv v Ω₁)
    (hdom : ∀ x : Var, Ω₀ (.var x) = none ↔ Ω_l (.var x) = none) :
    EvalRval m (Ω_f.union (Ω₀.applySubst sub)) rv (v.applySubst sub) (Ω_f.union (Ω₁.applySubst sub)) :=
  heval.frame_applySubst_of_callFrame havoid.toCallFrameSubst hdom (havoid.extBorrowInv Ω₀)

/-- **Lemma D.4 (Frame Rule for `EvalRval`, left-union form)**:
    If `EvalRval m Ω_l rv v Ω_r`, `LeFramable Ω_l Ω_r Ω_f`, and all loan and symbolic identifiers
    in `v` are fresh in `Ω_f`, then `EvalRval m (Ω_f.union Ω_l) rv v (Ω_f.union Ω_r)`. -/
theorem EvalRval.frame_left {m : SymMode} {Ω_l Ω_r Ω_f : State} {rv : Rval} {v : Val}
    (heval : EvalRval m Ω_l rv v Ω_r)
    (hframe : LeFramable Ω_l Ω_r Ω_f)
    (hv_loan : ∀ ℓ : Loan, v.containsLoan ℓ = Bool.true → Ω_f.FreshLoan ℓ)
    (hv_sym : ∀ σ : SymId, v.containsSym σ = Bool.true → Ω_f.FreshSym σ) :
    EvalRval m (Ω_f.union Ω_l) rv v (Ω_f.union Ω_r) := by
  have havoid := SubstAvoidsFrame.of_leFramable hframe
  cases heval with
  | op heval =>
    exact EvalRval.op (heval.frame_left hframe.disj_left hv_sym)
  | mutBorrow hres hlook hvalid hfresh hupd hsize hty =>
    rename_i p h v₀ ℓ τ
    have hdisj := hframe.disj_left
    have hfresh_f : Ω_f.FreshLoan ℓ := hv_loan ℓ (by simp [Val.containsLoan])
    exact EvalRval.mutBorrow (hres.frame_left hdisj) (State.lookup_union_right hdisj hlook)
      hvalid (State.FreshLoan.union hfresh_f hfresh)
      (State.update_union_right hdisj hlook hupd) hsize hty
  | sharedBorrow hres hlook hvalid hloan hupd huniq =>
    rename_i p h v₀ v' ℓ
    have hdisj := hframe.disj_left
    have hfresh_f : Ω_f.FreshLoan ℓ := hv_loan ℓ (by simp [Val.containsLoan])
    have hloan' : SharedLoanStep (Ω_f.union Ω_l) v₀ v' ℓ := by
      rcases hloan with ⟨v'', h₁, h₂⟩ | ⟨hne, hfresh, h₂⟩
      · exact Or.inl ⟨v'', h₁, h₂⟩
      · exact Or.inr ⟨hne, State.FreshLoan.union hfresh_f hfresh, h₂⟩
    exact EvalRval.sharedBorrow (hres.frame_left hdisj) (State.lookup_union_right hdisj hlook)
      hvalid hloan' (State.update_union_right hdisj hlook hupd)
      ((Hole.uniqueAbsIn_union_right hdisj hlook).mpr huniq)
  | reservedBorrow hres hlook hvalid hloan hupd =>
    rename_i p h v₀ v' ℓ
    have hdisj := hframe.disj_left
    have hfresh_f : Ω_f.FreshLoan ℓ := hv_loan ℓ (by simp [Val.containsLoan])
    have hloan' : SharedLoanStep (Ω_f.union Ω_l) v₀ v' ℓ := by
      rcases hloan with ⟨v'', h₁, h₂⟩ | ⟨hne, hfresh, h₂⟩
      · exact Or.inl ⟨v'', h₁, h₂⟩
      · exact Or.inr ⟨hne, State.FreshLoan.union hfresh_f hfresh, h₂⟩
    exact EvalRval.reservedBorrow (hres.frame_left hdisj) (State.lookup_union_right hdisj hlook)
      hvalid hloan' (State.update_union_right hdisj hlook hupd)
  | unOpNeg heval =>
    exact EvalRval.unOpNeg (heval.frame_left hframe.disj_left (by intro σ h; simp [Val.containsSym] at h))
  | unOpNot heval =>
    exact EvalRval.unOpNot (heval.frame_left hframe.disj_left (by intro σ h; simp [Val.containsSym] at h))
  | binOpAdd heval₀ heval₁ =>
    exact EvalRval.binOpAdd
      (heval₀.frame_left hframe.disj_left (by intro σ h; simp [Val.containsSym] at h))
      (heval₁.frame_left (heval₀.disjoint_right hframe.disj_left) (by intro σ h; simp [Val.containsSym] at h))
  | binOpSub heval₀ heval₁ =>
    exact EvalRval.binOpSub
      (heval₀.frame_left hframe.disj_left (by intro σ h; simp [Val.containsSym] at h))
      (heval₁.frame_left (heval₀.disjoint_right hframe.disj_left) (by intro σ h; simp [Val.containsSym] at h))
  | binOpMul heval₀ heval₁ =>
    exact EvalRval.binOpMul
      (heval₀.frame_left hframe.disj_left (by intro σ h; simp [Val.containsSym] at h))
      (heval₁.frame_left (heval₀.disjoint_right hframe.disj_left) (by intro σ h; simp [Val.containsSym] at h))
  | binOpLe heval₀ heval₁ =>
    exact EvalRval.binOpLe
      (heval₀.frame_left hframe.disj_left (by intro σ h; simp [Val.containsSym] at h))
      (heval₁.frame_left (heval₀.disjoint_right hframe.disj_left) (by intro σ h; simp [Val.containsSym] at h))
  | binOpEq heval₀ heval₁ =>
    exact EvalRval.binOpEq
      (heval₀.frame_left hframe.disj_left (by intro σ h; simp [Val.containsSym] at h))
      (heval₁.frame_left (heval₀.disjoint_right hframe.disj_left) (by intro σ h; simp [Val.containsSym] at h))
  | unOpNegSym hm heval hfresh =>
    rename_i o σ σ'
    have heval' := heval.frame_applySubst_of_avoids havoid (fun _ => Iff.rfl)
    simp only [State.applySubst_avoiding_left, State.applySubst_avoiding_right, Val.applySubst] at heval'
    exact EvalRval.unOpNegSym hm heval'
      (State.FreshSym.union (hv_sym σ' (by simp [Val.containsSym])) hfresh)
  | unOpNotSym hm heval hfresh =>
    rename_i o σ σ'
    have heval' := heval.frame_applySubst_of_avoids havoid (fun _ => Iff.rfl)
    simp only [State.applySubst_avoiding_left, State.applySubst_avoiding_right, Val.applySubst] at heval'
    exact EvalRval.unOpNotSym hm heval'
      (State.FreshSym.union (hv_sym σ' (by simp [Val.containsSym])) hfresh)
  | binOpArithSym hm hbop heval₀ heval₁ hv₀ hv₁ hsym hfresh =>
    rename_i Ω₁ bop o₀ o₁ v₀ v₁ σ'
    have heval₀' := heval₀.frame_applySubst_of_avoids havoid (fun _ => Iff.rfl)
    have heval₁' := heval₁.frame_applySubst_of_avoids havoid (fun x => heval₀.var_none_iff x)
    simp only [State.applySubst_avoiding_left] at heval₀'
    simp only [State.applySubst_avoiding_right] at heval₁'
    exact EvalRval.binOpArithSym hm hbop heval₀' heval₁'
      (by simpa using hv₀) (by simpa using hv₁) (by simpa using hsym)
      (State.FreshSym.union (hv_sym σ' (by simp [Val.containsSym])) hfresh)
  | binOpCmpSym hm hbop heval₀ heval₁ hv₀ hv₁ hsym hfresh =>
    rename_i Ω₁ bop o₀ o₁ v₀ v₁ σ'
    have heval₀' := heval₀.frame_applySubst_of_avoids havoid (fun _ => Iff.rfl)
    have heval₁' := heval₁.frame_applySubst_of_avoids havoid (fun x => heval₀.var_none_iff x)
    simp only [State.applySubst_avoiding_left] at heval₀'
    simp only [State.applySubst_avoiding_right] at heval₁'
    exact EvalRval.binOpCmpSym hm hbop heval₀' heval₁'
      (by simpa using hv₀) (by simpa using hv₁) (by simpa using hsym)
      (State.FreshSym.union (hv_sym σ' (by simp [Val.containsSym])) hfresh)

/-- **Lemma D.4 (Frame Rule for `EvalRval`, right-union form when `Ω_f.abs = []`)**:
    If `EvalRval m Ω_l rv v Ω_r`, `LeFramable Ω_l Ω_r Ω_f`, `Ω_f.abs = []`, and all loan and
    symbolic identifiers in `v` are fresh in `Ω_f`, then `EvalRval m (Ω_l.union Ω_f) rv v (Ω_r.union Ω_f)`. -/
theorem EvalRval.frame {m : SymMode} {Ω_l Ω_r Ω_f : State} {rv : Rval} {v : Val}
    (heval : EvalRval m Ω_l rv v Ω_r)
    (hframe : LeFramable Ω_l Ω_r Ω_f)
    (habs : Ω_f.abs = [])
    (hv_loan : ∀ ℓ : Loan, v.containsLoan ℓ = Bool.true → Ω_f.FreshLoan ℓ)
    (hv_sym : ∀ σ : SymId, v.containsSym σ = Bool.true → Ω_f.FreshSym σ) :
    EvalRval m (Ω_l.union Ω_f) rv v (Ω_r.union Ω_f) := by
  rw [State.union_comm_of_disjoint_of_abs_nil (fun id => (hframe.disj_left.1 id).symm) (Or.inr habs),
      State.union_comm_of_disjoint_of_abs_nil (fun id => (hframe.disj_right.1 id).symm) (Or.inr habs)]
  exact heval.frame_left hframe hv_loan hv_sym

theorem EvalArgs.frame_applySubst_of_avoids {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f)
    {m : SymMode} {Ω₀ Ω₁ : State} {ops : List Operand} {vs : List Val}
    (hargs : EvalArgs m Ω₀ ops vs Ω₁)
    (hdom : ∀ x : Var, Ω₀ (.var x) = none ↔ Ω_l (.var x) = none) :
    EvalArgs m (Ω_f.union (Ω₀.applySubst sub)) ops (vs.map (Val.applySubst sub)) (Ω_f.union (Ω₁.applySubst sub)) :=
  hargs.frame_applySubst_of_callFrame havoid.toCallFrameSubst hdom (havoid.extBorrowInv Ω₀)

theorem ReleaseAbsVals.frame_applySubst_of_avoids {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f)
    {Ω₀ Ω₁ : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω₀ vs Ω₁) :
    ReleaseAbsVals (Ω_f.union (Ω₀.applySubst sub)) (vs.map (Val.applySubst sub)) (Ω_f.union (Ω₁.applySubst sub)) :=
  hrel.frame_applySubst_of_callFrame havoid.toCallFrameSubst

theorem Reorg.frame_applySubst_of_avoids {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f)
    {m : SymMode} {Ω₀ Ω₁ : State}
    (hreorg : Reorg m Ω₀ Ω₁)
    (hdom : ∀ x : Var, Ω₀ (.var x) = Option.none ↔ Ω_l (.var x) = Option.none) :
    Reorg m (Ω_f.union (Ω₀.applySubst sub)) (Ω_f.union (Ω₁.applySubst sub)) :=
  hreorg.frame_applySubst_of_callFrame havoid.toCallFrameSubst hdom (havoid.extBorrowInv Ω₀)

/-- **Lemma D.4 (Frame Rule for `Reorg`, left-union form)**:
    If `Reorg m Ω_l Ω_r` and `LeFramable Ω_l Ω_r Ω_f`, then
    `Reorg m (Ω_f.union Ω_l) (Ω_f.union Ω_r)`. -/
theorem Reorg.frame_left {m : SymMode} {Ω_l Ω_r Ω_f : State}
    (hreorg : Reorg m Ω_l Ω_r) (hframe : LeFramable Ω_l Ω_r Ω_f) :
    Reorg m (Ω_f.union Ω_l) (Ω_f.union Ω_r) := by
  have havoid := SubstAvoidsFrame.of_leFramable hframe
  have h := hreorg.frame_applySubst_of_avoids havoid (fun _ => Iff.rfl)
  simpa using h

/-- **Lemma D.4 (Frame Rule for `Reorg`, right-union form when `Ω_f.abs = []`)**:
    If `Reorg m Ω_l Ω_r`, `LeFramable Ω_l Ω_r Ω_f`, and `Ω_f.abs = []`, then
    `Reorg m (Ω_l.union Ω_f) (Ω_r.union Ω_f)`. -/
theorem Reorg.frame {m : SymMode} {Ω_l Ω_r Ω_f : State}
    (hreorg : Reorg m Ω_l Ω_r) (hframe : LeFramable Ω_l Ω_r Ω_f) (habs : Ω_f.abs = []) :
    Reorg m (Ω_l.union Ω_f) (Ω_r.union Ω_f) := by
  rw [State.union_comm_of_disjoint_of_abs_nil (fun id => (hframe.disj_left.1 id).symm) (Or.inr habs),
      State.union_comm_of_disjoint_of_abs_nil (fun id => (hframe.disj_right.1 id).symm) (Or.inr habs)]
  exact hreorg.frame_left hframe

theorem ProjOutput.frame_applySubst_of_avoids {sub : IdSubst} {Ω_l Ω_f Ω : State}
    {τ : Ty} {v : Val} {A : RegionVar → List Val}
    (hproj : ProjOutput Ω τ v A)
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f) :
    ProjOutput (Ω_f.union (Ω.applySubst sub)) τ (v.applySubst sub)
      (fun ρ => (A ρ).map (Val.applySubst sub)) :=
  hproj.frame_applySubst_of_callFrame havoid.toCallFrameSubst (havoid.extBorrowInv Ω)

theorem InstSig.frame_applySubst_of_avoids {sub : IdSubst} {Ω_l Ω_f Ω : State}
    {regions : List RegionVar} {paramTys : List Ty}
    {argVals : List Val} {retTy : Ty} {As : List RegionAbs} {v_out : Val}
    (hinst : InstSig Ω regions paramTys argVals retTy As v_out)
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f)
    (hdom : ∀ x : Var, Ω (.var x) = none ↔ Ω_l (.var x) = none) :
    InstSig (Ω_f.union (Ω.applySubst sub)) regions paramTys (argVals.map (Val.applySubst sub))
      retTy (As.map (RegionAbs.applySubst sub)) (v_out.applySubst sub) :=
  hinst.frame_applySubst_of_callFrame havoid.toCallFrameSubst hdom (havoid.extBorrowInv Ω)

/-- **Lemma D.4 (Frame Rule for `SymEvalStmt` under collision-avoiding substitution)**:
    If `SymEvalStmt prog Ω s S`, `SubstAvoidsFrame sub Ω_l Ω_f`, and `Ω` has the same
    variable domain as `Ω_l`, then
    `SymEvalStmt prog (Ω_f.union (Ω.applySubst sub)) s (S.map (fun (r, Ω') => (r, Ω_f.union (Ω'.applySubst sub))))`. -/
theorem SymEvalStmt.frame_applySubst_of_avoids {sub : IdSubst} {prog : Prog} {Ω_l Ω_f Ω : State}
    {s : Stmt} {S : List (Outcome × State)}
    (heval : SymEvalStmt prog Ω s S)
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f)
    (hdom : ∀ x : Var, Ω (.var x) = none ↔ Ω_l (.var x) = none) :
    SymEvalStmt prog (Ω_f.union (Ω.applySubst sub)) s
      (S.map (fun (r, Ω') => (r, Ω_f.union (Ω'.applySubst sub)))) :=
  heval.frame_applySubst_of_callFrame havoid.toCallFrameSubst hdom (havoid.extBorrowInv Ω)

theorem Val.containsLoan_applySubst_image {sub : IdSubst} {v : Val} {ℓ' : Loan}
    (h : (v.applySubst sub).containsLoan ℓ' = Bool.true) :
    ∃ ℓ, sub.loan ℓ = ℓ' := by
  induction v with
  | lit _ | bot _ | sym _ _ | ignored _ => simp [Val.applySubst, Val.containsLoan] at h
  | left v _ ih | right v _ ih => exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.applySubst, Val.containsLoan, Bool.or_eq_true] at h
    exact h.elim ih₀ ih₁
  | loanMut ℓ _ | borrowShr ℓ _ | borrowRes ℓ _ =>
    simp only [Val.applySubst, Val.containsLoan, beq_iff_eq] at h
    exact ⟨ℓ, h.symm⟩
  | borrowMut ℓ v ih | loanShr ℓ v ih =>
    simp only [Val.applySubst, Val.containsLoan, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | hv
    · exact ⟨ℓ, rfl⟩
    · exact ih hv

theorem Val.containsSym_applySubst_image {sub : IdSubst} {v : Val} {σ' : SymId}
    (h : (v.applySubst sub).containsSym σ' = Bool.true) :
    ∃ σ, sub.sym σ = σ' := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.applySubst, Val.containsSym] at h
  | left v _ ih | right v _ ih | borrowMut _ v ih | loanShr _ v ih => exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.applySubst, Val.containsSym, Bool.or_eq_true] at h
    exact h.elim ih₀ ih₁
  | sym σ _ =>
    simp only [Val.applySubst, Val.containsSym, beq_iff_eq] at h
    exact ⟨σ, h.symm⟩

theorem SubstAvoidsFrame.freshLoan_of_containsLoan {sub : IdSubst} {Ω_l Ω_f Ω : State}
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f) {ℓ' : Loan}
    (hcon : (Ω.applySubst sub).containsLoan ℓ') :
    Ω_f.FreshLoan ℓ' := by
  rcases hcon with ⟨id', w, hget, hw⟩ | ⟨A', hA', hconA⟩
  · obtain ⟨_, _, _, _, rfl⟩ := State.applySubst_apply_of_some havoid.inj hget
    obtain ⟨ℓ, rfl⟩ := Val.containsLoan_applySubst_image hw
    exact havoid.freshLoan ℓ
  · simp only [State.applySubst_abs, List.mem_map] at hA'
    obtain ⟨A, _, rfl⟩ := hA'
    simp only [RegionAbs.applySubst, RegionAbs.containsLoan, List.any_map, List.any_eq_true,
      Function.comp_apply] at hconA
    obtain ⟨v, _, hv⟩ := hconA
    obtain ⟨ℓ, rfl⟩ := Val.containsLoan_applySubst_image hv
    exact havoid.freshLoan ℓ

theorem SubstAvoidsFrame.freshSym_of_containsSym {sub : IdSubst} {Ω_l Ω_f Ω : State}
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f) {σ' : SymId}
    (hcon : (Ω.applySubst sub).containsSym σ') :
    Ω_f.FreshSym σ' := by
  rcases hcon with ⟨id', w, hget, hw⟩ | ⟨A', hA', hconA⟩
  · obtain ⟨_, _, _, _, rfl⟩ := State.applySubst_apply_of_some havoid.inj hget
    obtain ⟨σ, rfl⟩ := Val.containsSym_applySubst_image hw
    exact havoid.freshSym σ
  · simp only [State.applySubst_abs, List.mem_map] at hA'
    obtain ⟨A, _, rfl⟩ := hA'
    simp only [RegionAbs.applySubst, RegionAbs.containsSym, List.any_map, List.any_eq_true,
      Function.comp_apply] at hconA
    obtain ⟨v, _, hv⟩ := hconA
    obtain ⟨σ, rfl⟩ := Val.containsSym_applySubst_image hv
    exact havoid.freshSym σ

/-- Any two states renamed by `sub` satisfying `SubstAvoidsFrame sub Ω_l Ω_f` and sharing
    the variable domain of `Ω_l` are automatically `LeFramable` with `Ω_f`. -/
theorem SubstAvoidsFrame.leFramable {sub : IdSubst} {Ω_l Ω_f Ω₁ Ω₂ : State}
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f)
    (hdom₁ : ∀ x : Var, Ω₁ (.var x) = none ↔ Ω_l (.var x) = none)
    (hdom₂ : ∀ x : Var, Ω₂ (.var x) = none ↔ Ω_l (.var x) = none) :
    LeFramable (Ω₁.applySubst sub) (Ω₂.applySubst sub) Ω_f where
  disj_left := havoid.disjoint hdom₁
  disj_right := havoid.disjoint hdom₂
  framable_left := ⟨havoid.noBorrow, fun _ hf h₁ => havoid.freshLoan_of_containsLoan h₁ hf⟩
  framable_right := ⟨havoid.noBorrow, fun _ hf h₂ => havoid.freshLoan_of_containsLoan h₂ hf⟩
  freshSym_left := fun _ h₁ => havoid.freshSym_of_containsSym h₁
  freshSym_right := fun _ h₂ => havoid.freshSym_of_containsSym h₂

/-- **Lemma D.4 (Frame Rule for `SymEvalStmt`, multi-branch form)**:
    If `SymEvalStmt prog Ω_l s S` and `LeFramable Ω_l Ω_r Ω_f`, then for
    `sub := IdSubst.avoiding Ω_l Ω_r Ω_f`, `SymEvalStmt prog (Ω_f.union Ω_l) s` evaluates to
    `S.map (fun (r, Ω') => (r, Ω_f.union (Ω'.applySubst sub)))`. -/
theorem SymEvalStmt.frame_left {prog : Prog} {Ω_l Ω_r Ω_f : State}
    {s : Stmt} {S : List (Outcome × State)}
    (heval : SymEvalStmt prog Ω_l s S)
    (hframe : LeFramable Ω_l Ω_r Ω_f) :
    SymEvalStmt prog (Ω_f.union Ω_l) s
      (S.map (fun (r, Ω') => (r, Ω_f.union (Ω'.applySubst (IdSubst.avoiding Ω_l Ω_r Ω_f))))) := by
  have havoid := SubstAvoidsFrame.of_leFramable hframe
  have h := heval.frame_applySubst_of_avoids havoid (fun _ => Iff.rfl)
  simpa using h

/-- **Lemma D.4 (Frame Rule for single-branch `SymEvalStmt`, left-union form)**:
    If `SymEvalStmt prog Ω_l s [(r, Ω_r)]` and `LeFramable Ω_l Ω_r Ω_f`, then
    `SymEvalStmt prog (Ω_f.union Ω_l) s [(r, Ω_f.union Ω_r)]`. -/
theorem SymEvalStmt.frame_left_single {prog : Prog} {Ω_l Ω_r Ω_f : State}
    {s : Stmt} {r : Outcome}
    (heval : SymEvalStmt prog Ω_l s [(r, Ω_r)])
    (hframe : LeFramable Ω_l Ω_r Ω_f) :
    SymEvalStmt prog (Ω_f.union Ω_l) s [(r, Ω_f.union Ω_r)] := by
  have h := heval.frame_left hframe
  simpa using h

/-- **Lemma D.4 (Frame Rule for single-branch `SymEvalStmt`, right-union form when `Ω_f.abs = []`)**:
    If `SymEvalStmt prog Ω_l s [(r, Ω_r)]`, `LeFramable Ω_l Ω_r Ω_f`, and `Ω_f.abs = []`, then
    `SymEvalStmt prog (Ω_l.union Ω_f) s [(r, Ω_r.union Ω_f)]`. -/
theorem SymEvalStmt.frame_single {prog : Prog} {Ω_l Ω_r Ω_f : State}
    {s : Stmt} {r : Outcome}
    (heval : SymEvalStmt prog Ω_l s [(r, Ω_r)])
    (hframe : LeFramable Ω_l Ω_r Ω_f) (habs : Ω_f.abs = []) :
    SymEvalStmt prog (Ω_l.union Ω_f) s [(r, Ω_r.union Ω_f)] := by
  rw [State.union_comm_of_disjoint_of_abs_nil (fun id => (hframe.disj_left.1 id).symm) (Or.inr habs),
      State.union_comm_of_disjoint_of_abs_nil (fun id => (hframe.disj_right.1 id).symm) (Or.inr habs)]
  exact heval.frame_left_single hframe

/-! ### Framing `StepEvalStmt` (`LLBC` and `LLBC+`) -/

/-- Union a frame state `Ω_f` on the left of a `StepResult`. -/
def StepResult.unionLeft (Ω_f : State) : StepResult → StepResult
  | .done r Ω => .done r (Ω_f.union Ω)
  | .div => .div

/-- Union a frame state `Ω_f` on the right of a `StepResult`. -/
def StepResult.unionRight (Ω_f : State) : StepResult → StepResult
  | .done r Ω => .done r (Ω.union Ω_f)
  | .div => .div

@[simp]
theorem StepResult.unionLeft_done (Ω_f : State) (r : Outcome) (Ω : State) :
    (StepResult.done r Ω).unionLeft Ω_f = .done r (Ω_f.union Ω) := rfl

@[simp]
theorem StepResult.unionLeft_div (Ω_f : State) :
    StepResult.div.unionLeft Ω_f = .div := rfl

@[simp]
theorem StepResult.unionRight_done (Ω_f : State) (r : Outcome) (Ω : State) :
    (StepResult.done r Ω).unionRight Ω_f = .done r (Ω.union Ω_f) := rfl

@[simp]
theorem StepResult.unionRight_div (Ω_f : State) :
    StepResult.div.unionRight Ω_f = .div := rfl

theorem SubstAvoidsFrame.of_noVar {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f)
    (hnoVar : ∀ x : Var, Ω_f (.var x) = none) (Ω : State) :
    SubstAvoidsFrame sub Ω Ω_f :=
  { havoid with disj_var := fun x => Or.inl (hnoVar x) }

theorem State.freshVarShift_union_right_of_noVar {Ω_f Ω : State}
    (hnoVar : ∀ x : Var, Ω_f (.var x) = none) :
    (Ω_f.union Ω).freshVarShift = Ω.freshVarShift := by
  apply State.freshVarShift_eq_of_var_dom_iff
  intro x
  simp [State.union_apply, hnoVar x]

theorem InitVars.frame_applySubst_of_noVar {sub : IdSubst} {Ω_l Ω_f Ω Ω' : State}
    {xs : List (Var × Ty)}
    (hinit : InitVars Ω xs Ω')
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f)
    (hnoVar : ∀ x : Var, Ω_f (.var x) = none) :
    InitVars (Ω_f.union (Ω.applySubst sub)) xs (Ω_f.union (Ω'.applySubst sub)) := by
  have hinj := havoid.inj
  have hvar := havoid.var_eq
  induction hinit with
  | nil Ω =>
    exact InitVars.nil (Ω_f.union (Ω.applySubst sub))
  | @cons Ω Ω' x τ xs hfresh _ ih =>
    have hfresh_sub : (Ω.applySubst sub) (.var x) = none := by
      have happ := Ω.applySubst_apply hinj (.var x)
      simpa [IdSubst.applyIdent, hvar, hfresh] using happ
    have hfresh_u : (Ω_f.union (Ω.applySubst sub)) (.var x) = none := by
      simp [State.union_apply, hnoVar x, hfresh_sub]
    have hset : (Ω_f.union (Ω.applySubst sub)).set (.var x) (.bot τ) =
        Ω_f.union ((Ω.set (.var x) (.bot τ)).applySubst sub) := by
      rw [State.applySubst_set hinj, IdSubst.applyIdent_var, hvar, id_eq, State.union_set_right]
      rfl
    rw [← hset] at ih
    exact InitVars.cons hfresh_u ih

theorem PassArgs.frame_applySubst_of_noVar {sub : IdSubst} {m : SymMode} {Ω_l Ω_f Ω Ω' : State}
    {xs : List (Var × Ty)} {ops : List Operand}
    (hpass : PassArgs m Ω xs ops Ω')
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f)
    (hnoVar : ∀ x : Var, Ω_f (.var x) = none) :
    PassArgs m (Ω_f.union (Ω.applySubst sub)) xs ops (Ω_f.union (Ω'.applySubst sub)) := by
  have hinj := havoid.inj
  have hvar := havoid.var_eq
  induction hpass with
  | nil Ω =>
    exact PassArgs.nil (Ω_f.union (Ω.applySubst sub))
  | @cons Ω₀ Ω₁ Ω₂ x τ xs op ops v hop hfresh _ hsize hdisj ih =>
    have hop_u := hop.frame_applySubst_of_avoids (havoid.of_noVar hnoVar Ω₀) (fun _ => Iff.rfl)
    have hfresh_sub : (Ω₁.applySubst sub) (.var x) = none := by
      have happ := Ω₁.applySubst_apply hinj (.var x)
      simpa [IdSubst.applyIdent, hvar, hfresh] using happ
    have hfresh_u : (Ω_f.union (Ω₁.applySubst sub)) (.var x) = none := by
      simp [State.union_apply, hnoVar x, hfresh_sub]
    have hset : (Ω_f.union (Ω₁.applySubst sub)).set (.var x) (v.applySubst sub) =
        Ω_f.union ((Ω₁.set (.var x) v).applySubst sub) := by
      rw [State.applySubst_set hinj, IdSubst.applyIdent_var, hvar, id_eq, State.union_set_right]
    rw [← hset] at ih
    exact PassArgs.cons hop_u hfresh_u ih (by simpa using hsize) hdisj

theorem DropVars.frame_applySubst_of_noVar {sub : IdSubst} {m : SymMode} {Ω_l Ω_f Ω Ω' : State}
    {xs : List (Var × Ty)}
    (hdrop : DropVars m Ω xs Ω')
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f)
    (hnoVar : ∀ x : Var, Ω_f (.var x) = none) :
    DropVars m (Ω_f.union (Ω.applySubst sub)) xs (Ω_f.union (Ω'.applySubst sub)) := by
  have hinj := havoid.inj
  have hvar := havoid.var_eq
  induction hdrop with
  | nil Ω =>
    exact DropVars.nil (Ω_f.union (Ω.applySubst sub))
  | @cons Ω₀ Ω₁ Ω₂ x τ xs h v_p u hres hlook hoverwrite hupd hfresh _ hsize_p ih =>
    have hdisj₀ := (havoid.of_noVar hnoVar Ω₀).disjoint (fun _ => Iff.rfl)
    have hres_u := (hres.applySubst_idVar hinj hvar).frame_left hdisj₀
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hupd_sub := State.update_applySubst hinj hupd
    have hfresh_sub : (Ω₁.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      have happ := Ω₁.applySubst_apply hinj (.unnamed u)
      simpa [hfresh] using happ
    have hfresh_u : (Ω_f.union (Ω₁.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      simp [State.union_apply, havoid.freshUnnamed u, hfresh_sub]
    have heq : ((Ω_f.union (Ω₁.applySubst sub)).set (.unnamed (sub.unnamed u)) (v_p.applySubst sub)).erase (.var x) =
        Ω_f.union (((Ω₁.set (.unnamed u) v_p).erase (.var x)).applySubst sub) := by
      rw [State.applySubst_erase hinj, State.applySubst_set hinj, IdSubst.applyIdent_var,
        IdSubst.applyIdent_unnamed, hvar, id_eq, State.union_erase_right (hnoVar x), State.union_set_right]
    rw [← heq] at ih
    exact DropVars.cons hres_u (State.lookup_union_right hdisj₀ hlook_sub)
      (by simpa using hoverwrite) (State.update_union_right hdisj₀ hlook_sub hupd_sub)
      hfresh_u ih (by simpa using hsize_p)

theorem PopReturn.frame_applySubst_of_noVar {sub : IdSubst} {m : SymMode} {Ω_l Ω_f Ω Ω' : State}
    {retVar : Var} {retTy : Ty} {dest : Place}
    (hpop : PopReturn m Ω retVar retTy dest Ω')
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f)
    (hnoVar : ∀ x : Var, Ω_f (.var x) = none) :
    PopReturn m (Ω_f.union (Ω.applySubst sub)) retVar retTy dest (Ω_f.union (Ω'.applySubst sub)) := by
  have hinj := havoid.inj
  have hvar := havoid.var_eq
  cases hpop with
  | mk hmove hres hlook hoverwrite hupd hfresh hsize_p hsize_v hty_bor =>
    rename_i Ω₁ Ω₂ h v_ret v_p u
    have hmove_u := hmove.frame_applySubst_of_avoids (havoid.of_noVar hnoVar Ω) (fun _ => Iff.rfl)
    have herase : (Ω_f.union (Ω₁.applySubst sub)).erase (.var retVar) =
        Ω_f.union ((Ω₁.erase (.var retVar)).applySubst sub) := by
      rw [State.applySubst_erase hinj, IdSubst.applyIdent_var, hvar, id_eq, State.union_erase_right (hnoVar retVar)]
    have hdisj₁ := (havoid.of_noVar hnoVar (Ω₁.erase (.var retVar))).disjoint (fun _ => Iff.rfl)
    have hres_u : ResolvePlace ((Ω_f.union (Ω₁.applySubst sub)).erase (.var retVar)) .mut dest (h.applySubst sub) := by
      rw [herase]
      exact (hres.applySubst_idVar hinj hvar).frame_left hdisj₁
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hupd_sub := State.update_applySubst hinj hupd
    have hlook_u : ((Ω_f.union (Ω₁.applySubst sub)).erase (.var retVar)).lookup (h.applySubst sub) =
        some (v_p.applySubst sub) := by
      rw [herase]
      exact State.lookup_union_right hdisj₁ hlook_sub
    have hupd_u : ((Ω_f.union (Ω₁.applySubst sub)).erase (.var retVar)).update (h.applySubst sub) (v_ret.applySubst sub) =
        some (Ω_f.union (Ω₂.applySubst sub)) := by
      rw [herase]
      exact State.update_union_right hdisj₁ hlook_sub hupd_sub
    have hfresh_sub : (Ω₂.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      have happ := Ω₂.applySubst_apply hinj (.unnamed u)
      simpa [hfresh] using happ
    have hfresh_u : (Ω_f.union (Ω₂.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      simp [State.union_apply, havoid.freshUnnamed u, hfresh_sub]
    rw [State.applySubst_set hinj, IdSubst.applyIdent_unnamed, State.union_set_right]
    exact PopReturn.mk hmove_u hres_u hlook_u (by simpa using hoverwrite) hupd_u hfresh_u
      (by simpa using hsize_p) (by simpa using hsize_v)
      (by simpa [Val.applySubst_ty] using hty_bor)

/-- **Lemma D.4 (Frame Rule for `StepEvalStmt` under collision-avoiding substitution)**:
    If `StepEvalStmt m prog n Ω s res`, `SubstAvoidsFrame sub Ω_l Ω_f`, and `Ω_f` contains
    no named variables (`∀ x : Var, Ω_f (.var x) = none`), then
    `StepEvalStmt m prog n (Ω_f.union (Ω.applySubst sub)) s ((res.applySubst sub).unionLeft Ω_f)`. -/
theorem StepEvalStmt.frame_applySubst_of_noVar {sub : IdSubst} {m : SymMode} {prog : Prog} {n : Nat}
    {Ω_l Ω_f Ω : State} {s : Stmt} {res : StepResult}
    (heval : StepEvalStmt m prog n Ω s res)
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f)
    (hnoVar : ∀ x : Var, Ω_f (.var x) = none) :
    StepEvalStmt m prog n (Ω_f.union (Ω.applySubst sub)) s ((res.applySubst sub).unionLeft Ω_f) := by
  have hinj := havoid.inj
  have hvar := havoid.var_eq
  induction heval with
  | zero Ω s =>
    exact StepEvalStmt.zero (Ω_f.union (Ω.applySubst sub)) s
  | @reorg _ Ω₀ _ _ _ hreorg _ ih =>
    exact StepEvalStmt.reorg
      (hreorg.frame_applySubst_of_avoids (havoid.of_noVar hnoVar Ω₀) (fun _ => Iff.rfl)) ih
  | @postReorg _ _ Ω₁ _ _ _ _ hreorg ih =>
    exact StepEvalStmt.postReorg ih
      (hreorg.frame_applySubst_of_avoids (havoid.of_noVar hnoVar Ω₁) (fun _ => Iff.rfl))
  | skip n Ω =>
    exact StepEvalStmt.skip n (Ω_f.union (Ω.applySubst sub))
  | seqUnit _ _ ih₀ ih₁ =>
    exact StepEvalStmt.seqUnit ih₀ ih₁
  | seqPropagate hr _ ih₀ =>
    exact StepEvalStmt.seqPropagate hr ih₀
  | seqDiv _ ih₀ =>
    exact StepEvalStmt.seqDiv ih₀
  | @ifTrue _ Ω _ _ _ _ _ hcond _ ih =>
    exact StepEvalStmt.ifTrue
      (hcond.frame_applySubst_of_avoids (havoid.of_noVar hnoVar Ω) (fun _ => Iff.rfl)) ih
  | @ifFalse _ Ω _ _ _ _ _ hcond _ ih =>
    exact StepEvalStmt.ifFalse
      (hcond.frame_applySubst_of_avoids (havoid.of_noVar hnoVar Ω) (fun _ => Iff.rfl)) ih
  | @matchSum _ Ω _ _ _ _ _ _ hread hbranch _ ih =>
    have hdisj := (havoid.of_noVar hnoVar Ω).disjoint (fun _ => Iff.rfl)
    exact StepEvalStmt.matchSum
      ((hread.applySubst_idVar hinj hvar).frame_left hdisj)
      (hbranch.applySubst_idVar sub) ih
  | @output _ Ω _ _ _ hread hcopy =>
    have hdisj := (havoid.of_noVar hnoVar Ω).disjoint (fun _ => Iff.rfl)
    exact StepEvalStmt.output
      ((hread.applySubst_idVar hinj hvar).frame_left hdisj)
      (hcopy.frame_applySubst_of_avoids havoid)
  | @assign n Ω Ω' Ω'' p rv h v v_p u hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v hty_bor =>
    have hrv_u := hrv.frame_applySubst_of_avoids (havoid.of_noVar hnoVar Ω) (fun _ => Iff.rfl)
    have hdisj' := (havoid.of_noVar hnoVar Ω').disjoint (fun _ => Iff.rfl)
    have hres_u := (hres.applySubst_idVar hinj hvar).frame_left hdisj'
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hupd_sub := State.update_applySubst hinj hupd
    have hfresh_sub : (Ω''.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      have happ := Ω''.applySubst_apply hinj (.unnamed u)
      simpa [hfresh] using happ
    have hfresh_u : (Ω_f.union (Ω''.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      simp [State.union_apply, havoid.freshUnnamed u, hfresh_sub]
    simp only [StepResult.applySubst_done, StepResult.unionLeft_done,
      State.applySubst_set hinj, IdSubst.applyIdent_unnamed]
    rw [State.union_set_right]
    exact StepEvalStmt.assign hrv_u hres_u
      (State.lookup_union_right hdisj' hlook_sub) (by simpa using hoverwrite)
      (State.update_union_right hdisj' hlook_sub hupd_sub) hfresh_u
      (by simpa using hsize_p) (by simpa using hsize_v)
      (by simpa [Val.applySubst_ty] using hty_bor)
  | ret n Ω =>
    exact StepEvalStmt.ret n (Ω_f.union (Ω.applySubst sub))
  | panic n Ω =>
    exact StepEvalStmt.panic n (Ω_f.union (Ω.applySubst sub))
  | brk n Ω i =>
    exact StepEvalStmt.brk n (Ω_f.union (Ω.applySubst sub)) i
  | cont n Ω i =>
    exact StepEvalStmt.cont n (Ω_f.union (Ω.applySubst sub)) i
  | loopBreakInner _ ih =>
    exact StepEvalStmt.loopBreakInner ih
  | loopBreakOuter _ ih =>
    exact StepEvalStmt.loopBreakOuter ih
  | loopContinueInner _ _ ih₁ ih₂ =>
    exact StepEvalStmt.loopContinueInner ih₁ ih₂
  | loopContinueOuter _ ih =>
    exact StepEvalStmt.loopContinueOuter ih
  | loopPanic _ ih =>
    exact StepEvalStmt.loopPanic ih
  | loopReturn _ ih =>
    exact StepEvalStmt.loopReturn ih
  | loopDiv _ ih =>
    exact StepEvalStmt.loopDiv ih
  | @callRet n Ω₀ Ω₁ Ω₂ Ω₃ Ω₄ Ω₅ dest fnName args fd hfd hargs hinit hbody hdrop hpop ih =>
    have hshift : (Ω_f.union (Ω₀.applySubst sub)).freshVarShift = Ω₀.freshVarShift := by
      rw [State.freshVarShift_union_right_of_noVar hnoVar,
          State.freshVarShift_applySubst_of_var_id hinj hvar]
    have hargs' := hargs.frame_applySubst_of_noVar havoid hnoVar
    have hinit' := hinit.frame_applySubst_of_noVar havoid hnoVar
    have hdrop' := hdrop.frame_applySubst_of_noVar havoid hnoVar
    have hpop' := hpop.frame_applySubst_of_noVar havoid hnoVar
    rw [← hshift] at hargs' hinit' ih hdrop' hpop'
    exact StepEvalStmt.callRet hfd hargs' hinit' ih hdrop' hpop'
  | @callPanic n Ω₀ Ω₁ Ω₂ Ω₃ dest fnName args fd hfd hargs hinit hbody ih =>
    have hshift : (Ω_f.union (Ω₀.applySubst sub)).freshVarShift = Ω₀.freshVarShift := by
      rw [State.freshVarShift_union_right_of_noVar hnoVar,
          State.freshVarShift_applySubst_of_var_id hinj hvar]
    have hargs' := hargs.frame_applySubst_of_noVar havoid hnoVar
    have hinit' := hinit.frame_applySubst_of_noVar havoid hnoVar
    rw [← hshift] at hargs' hinit' ih
    exact StepEvalStmt.callPanic hfd hargs' hinit' ih
  | @callDiv n Ω₀ Ω₁ Ω₂ dest fnName args fd hfd hargs hinit hbody ih =>
    have hshift : (Ω_f.union (Ω₀.applySubst sub)).freshVarShift = Ω₀.freshVarShift := by
      rw [State.freshVarShift_union_right_of_noVar hnoVar,
          State.freshVarShift_applySubst_of_var_id hinj hvar]
    have hargs' := hargs.frame_applySubst_of_noVar havoid hnoVar
    have hinit' := hinit.frame_applySubst_of_noVar havoid hnoVar
    rw [← hshift] at hargs' hinit' ih
    exact StepEvalStmt.callDiv hfd hargs' hinit' ih

/-- **Lemma D.4 (Frame Rule for terminating `StepEvalStmt`, left-union form)**:
    If `StepEvalStmt m prog n Ω_l s (.done r Ω_r)`, `LeFramable Ω_l Ω_r Ω_f`, and
    `∀ x : Var, Ω_f (.var x) = none`, then
    `StepEvalStmt m prog n (Ω_f.union Ω_l) s (.done r (Ω_f.union Ω_r))`. -/
theorem StepEvalStmt.frame_left_done {m : SymMode} {prog : Prog} {n : Nat}
    {Ω_l Ω_r Ω_f : State} {s : Stmt} {r : Outcome}
    (heval : StepEvalStmt m prog n Ω_l s (.done r Ω_r))
    (hframe : LeFramable Ω_l Ω_r Ω_f)
    (hnoVar : ∀ x : Var, Ω_f (.var x) = none) :
    StepEvalStmt m prog n (Ω_f.union Ω_l) s (.done r (Ω_f.union Ω_r)) := by
  have havoid := SubstAvoidsFrame.of_leFramable hframe
  have h := heval.frame_applySubst_of_noVar havoid hnoVar
  simpa using h

/-- **Lemma D.4 (Frame Rule for terminating `StepEvalStmt`, right-union form when `Ω_f.abs = []`)**:
    If `StepEvalStmt m prog n Ω_l s (.done r Ω_r)`, `LeFramable Ω_l Ω_r Ω_f`,
    `∀ x : Var, Ω_f (.var x) = none`, and `Ω_f.abs = []`, then
    `StepEvalStmt m prog n (Ω_l.union Ω_f) s (.done r (Ω_r.union Ω_f))`. -/
theorem StepEvalStmt.frame_done {m : SymMode} {prog : Prog} {n : Nat}
    {Ω_l Ω_r Ω_f : State} {s : Stmt} {r : Outcome}
    (heval : StepEvalStmt m prog n Ω_l s (.done r Ω_r))
    (hframe : LeFramable Ω_l Ω_r Ω_f)
    (hnoVar : ∀ x : Var, Ω_f (.var x) = none)
    (habs : Ω_f.abs = []) :
    StepEvalStmt m prog n (Ω_l.union Ω_f) s (.done r (Ω_r.union Ω_f)) := by
  rw [State.union_comm_of_disjoint_of_abs_nil (fun id => (hframe.disj_left.1 id).symm) (Or.inr habs),
      State.union_comm_of_disjoint_of_abs_nil (fun id => (hframe.disj_right.1 id).symm) (Or.inr habs)]
  exact heval.frame_left_done hframe hnoVar

/-- **Lemma D.4 (Frame Rule for diverging `StepEvalStmt`, left-union form)**:
    If `StepEvalStmt m prog n Ω_l s .div`, `LeFramable Ω_l Ω_l Ω_f`, and
    `∀ x : Var, Ω_f (.var x) = none`, then
    `StepEvalStmt m prog n (Ω_f.union Ω_l) s .div`. -/
theorem StepEvalStmt.frame_left_div {m : SymMode} {prog : Prog} {n : Nat}
    {Ω_l Ω_f : State} {s : Stmt}
    (heval : StepEvalStmt m prog n Ω_l s .div)
    (hframe : LeFramable Ω_l Ω_l Ω_f)
    (hnoVar : ∀ x : Var, Ω_f (.var x) = none) :
    StepEvalStmt m prog n (Ω_f.union Ω_l) s .div := by
  have havoid := SubstAvoidsFrame.of_leFramable hframe
  have h := heval.frame_applySubst_of_noVar havoid hnoVar
  simpa using h

/-- **Lemma D.4 (Frame Rule for `Diverges`)**:
    If `Diverges m prog Ω_l s`, `LeFramable Ω_l Ω_l Ω_f`, and
    `∀ x : Var, Ω_f (.var x) = none`, then `Diverges m prog (Ω_f.union Ω_l) s`. -/
theorem Diverges.frame_left {m : SymMode} {prog : Prog} {Ω_l Ω_f : State} {s : Stmt}
    (hdiv : Diverges m prog Ω_l s)
    (hframe : LeFramable Ω_l Ω_l Ω_f)
    (hnoVar : ∀ x : Var, Ω_f (.var x) = none) :
    Diverges m prog (Ω_f.union Ω_l) s :=
  fun n => (hdiv n).frame_left_div hframe hnoVar

end LeanDev.LLBCSharp
