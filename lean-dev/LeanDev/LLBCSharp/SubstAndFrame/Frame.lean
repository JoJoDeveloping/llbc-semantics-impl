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
  simp only [RegionAbs.containsLoan, RegionAbs.containsBorrowShrRes, List.any_eq_true] at *
  obtain ⟨v, hv, hb⟩ := h
  exact ⟨v, hv, Val.containsBorrowShrRes_imp_containsLoan hb⟩

theorem State.not_containsBorrowShrRes_of_freshLoan {Ω : State} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) : ¬ Ω.containsBorrowShrRes ℓ := by
  rintro (⟨id, v, hid, hv⟩ | ⟨A, hA, hAb⟩)
  · exact hfresh (Or.inl ⟨id, v, hid, Val.containsBorrowShrRes_imp_containsLoan hv⟩)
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

theorem ReleaseAbsValsHLLC.var_none_iff {Ω₀ Ω₁ : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω₀ vs Ω₁ pairs shrPairs) (x : Var) :
    Ω₁ (.var x) = none ↔ Ω₀ (.var x) = none := by
  induction hrel with
  | nil _ => exact Iff.rfl
  | plain _ _ ih => exact ih
  | sharedBorrow _ _ ih => simpa [State.set_apply] using ih
  | mutBorrow _ _ _ _ _ _ ih => simpa [State.set_apply] using ih

theorem ReorgHLLCM.var_none_iff {m : SymMode} {Ω₀ Ω₁ : State} {k e : HLLC.Expr}
    (hreorg : ReorgHLLCM m Ω₀ Ω₁ k e) (x : Var) :
    Ω₁ (.var x) = Option.none ↔ Ω₀ (.var x) = Option.none := by
  induction hreorg with
  | endMutBorrow hloan hbor _ _ _ hupd₁ hupd₂ _ _ _ _ =>
    exact State.update_eq_none_iff_of_lookup_root hloan
      (fun id => State.update_eq_none_iff hbor hupd₁ id) hupd₂ (.var x)
  | endSharedReservedBorrow hlook _ _ _ _ hupd =>
    exact State.update_eq_none_iff hlook hupd (.var x)
  | endSharedLoan hlook _ hupd _ _ =>
    exact State.update_eq_none_iff hlook hupd (.var x)
  | activateReserved hloan hbor _ _ _ _ _ _ _ hupd₁ hupd₂ _ _ =>
    exact State.update_eq_none_iff_of_lookup_root hloan
      (fun id => State.update_eq_none_iff hbor hupd₁ id) hupd₂ (.var x)
  | expandPair _ hlook _ _ _ hupd _ =>
    exact State.update_eq_none_iff hlook hupd (.var x)
  | endAbstraction _ _ hrel _ _ =>
    simpa [State.removeAbs_apply] using hrel.var_none_iff x
  | seq _ _ ih₁ ih₂ => exact ih₂.trans ih₁
  | none => exact Iff.rfl

theorem ReorgHLLC.var_none_iff {Ω₀ Ω₁ : State} {k e : HLLC.Expr}
    (hreorg : ReorgHLLC Ω₀ Ω₁ k e) (x : Var) :
    Ω₁ (.var x) = Option.none ↔ Ω₀ (.var x) = Option.none :=
  ReorgHLLCM.var_none_iff hreorg x

theorem ReorgEnv.var_none_iff {m : SymMode} {S₀ S₁ : EnvState}
    (hreorg : ReorgEnv m S₀ S₁) (x : Var) :
    S₁ (.var x) = Option.none ↔ S₀ (.var x) = Option.none := by
  induction hreorg with
  | endMutBorrow hloan hbor _ _ _ hupd₁ hupd₂ _ _ _ _ _ =>
    exact State.update_eq_none_iff_of_lookup_root hloan
      (fun id => State.update_eq_none_iff hbor hupd₁ id) hupd₂ (.var x)
  | endSharedReservedBorrow hlook _ _ _ _ hupd =>
    exact State.update_eq_none_iff hlook hupd (.var x)
  | endSharedLoan hlook _ hupd _ _ =>
    exact State.update_eq_none_iff hlook hupd (.var x)
  | activateReserved hloan hbor _ _ _ _ _ _ _ hupd₁ hupd₂ _ _ _ =>
    exact State.update_eq_none_iff_of_lookup_root hloan
      (fun id => State.update_eq_none_iff hbor hupd₁ id) hupd₂ (.var x)
  | expandPair _ hlook _ _ _ _ hupd _ =>
    exact State.update_eq_none_iff hlook hupd (.var x)
  | endAbstraction _ _ hrel _ _ =>
    simpa [State.removeAbs_apply] using hrel.var_none_iff x
  | seq _ _ ih₁ ih₂ => exact ih₂.trans ih₁
  | none => exact Iff.rfl

theorem ReorgStarEnv.var_none_iff {m : SymMode} {S₀ S₁ : EnvState}
    (h : ReorgStarEnv m S₀ S₁) (x : Var) :
    S₁ (.var x) = Option.none ↔ S₀ (.var x) = Option.none := by
  induction h with
  | refl _ => exact Iff.rfl
  | step hhead _ ih => exact ih.trans (hhead.var_none_iff x)

theorem StateRelHLLC.var_eq_none_iff {Ω₀ Ω₁ : State} {k e : HLLC.Expr}
    (h : StateRelHLLC Ω₀ Ω₁ k e) (x : Var) :
    Ω₀ (.var x) = none ↔ Ω₁ (.var x) = none := by
  induction h with
  | refl _ _ => exact Iff.rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | toSymbolic hlook _ _ hupd _ _ _ _ => exact (State.update_eq_none_iff hlook hupd (.var x)).symm
  | moveValue hlook _ _ _ hupd _ _ _ _ _ => simpa [State.set_apply] using (State.update_eq_none_iff hlook hupd (.var x)).symm
  | toAbs _ _ _ _ | anonValue _ _ _ | substLoan _ _ => simp
  | mergeAbs _ _ _ _ _ _ _ _ _ | clearAbs _ _ _ | absEndDupSharedBorrow _ _ _ _
  | absClearValue _ _ _ _ | absDeconstructPair _ _ _ _ _ | absDeconstructSum _ _ _ _ _
  | absPerm _ _ _ => simp
  | freshMutLoan hlook _ hupd _ _ _ _ _ _ | reborrowMutBorrow hlook _ hupd _ _ _ _ =>
    simpa [State.set_apply] using (State.update_eq_none_iff hlook hupd (.var x)).symm
  | freshSharedLoan hlook _ hupd _ _ _ => exact (State.update_eq_none_iff hlook hupd (.var x)).symm
  | freshSharedBorrow _ _ _ _ => simp
  | reborrowSharedLoan hlook _ _ _ hupd _ hrew _ _ _ _ _ _ _ _ hrewSplits =>
    simpa using (((State.update_eq_none_iff hlook hupd (.var x)).symm).trans (hrew.eq_none_iff (.var x))).trans (hrewSplits.eq_none_iff (.var x))
  | absEndSharedLoan _ hlook _ hupd _ _ | botCongr hlook hupd _ _ | borrowCongr _ hlook hupd _ _ =>
    exact (State.update_eq_none_iff hlook hupd (.var x)).symm
  | reborrowSharedBorrow hloan _ _ _ hupd hrew _ _ _ _ _ _ _ hrewSplits =>
    simpa using (((State.update_eq_none_iff hloan hupd (.var x)).symm).trans (hrew.eq_none_iff (.var x))).trans (hrewSplits.eq_none_iff (.var x))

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

mutual

theorem SymEvalStmtHLLC.var_none_iff {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω : State} {s : Stmt} {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
    (heval : SymEvalStmtHLLC prog prog_hllc Ω s S K e) {r : Outcome} {Ω' : State} :
    (r, Ω') ∈ S → ∀ x : Var, Ω' (.var x) = none ↔ Ω (.var x) = none :=
  match heval with
  | .reorg hreorg heval' => fun hmem x => (heval'.var_none_iff hmem x).trans (hreorg.var_none_iff x)
  | .skip _ _ | .output _ _ | .ret _ _ | .panic _ _ | .brk _ _ _ | .cont _ _ _ => by
    intro hmem x
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩; exact Iff.rfl
  | .seq heval₀ hcont => fun hmem x =>
    let ⟨_, _, hmem₀, hdom'⟩ := SymEvalContHLLC.var_none_iff hcont hmem
    (hdom' x).trans (heval₀.var_none_iff hmem₀ x)
  | .ifTrue hcond heval' _ | .ifFalse hcond heval' _ => fun hmem x =>
    (heval'.var_none_iff hmem x).trans (hcond.var_none_iff x)
  | .ifSymbolic hcond _ heval₀ heval₁ _ => by
    intro hmem x
    rcases List.mem_append.mp hmem with hmem₀ | hmem₁
    · exact (heval₀.var_none_iff hmem₀ x).trans ((State.substSym_apply_eq_none_iff _ _ _ _).trans (hcond.var_none_iff x))
    · exact (heval₁.var_none_iff hmem₁ x).trans ((State.substSym_apply_eq_none_iff _ _ _ _).trans (hcond.var_none_iff x))
  | .matchSum _ _ heval' => fun hmem x => heval'.var_none_iff hmem x
  | .matchSymbolic _ _ _ _ heval₀ heval₁ => by
    intro hmem x
    rcases List.mem_append.mp hmem with hmem₀ | hmem₁
    · exact (heval₀.var_none_iff hmem₀ x).trans (State.substSym_apply_eq_none_iff _ _ _ _)
    · exact (heval₁.var_none_iff hmem₁ x).trans (State.substSym_apply_eq_none_iff _ _ _ _)
  | .assign hrv _ hlook _ hupd _ _ _ _ _ _ _ => by
    intro hmem x
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩
    simpa [State.set_apply] using (State.update_eq_none_iff hlook hupd (.var x)).trans (hrv.var_none_iff x)
  | .loop hbody hcont => fun hmem x =>
    let ⟨_, _, hmem₀, hdom'⟩ := SymEvalLoopContHLLC.var_none_iff hcont hmem
    (hdom' x).trans (hbody.var_none_iff hmem₀ x)
  | .callSymbolic _ hargs _ habs _ hlook _ hupd _ _ _ _ _ _ _ _ _ => by
    intro hmem x
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩
    have hupd_dom := State.update_eq_none_iff hlook hupd (.var x)
    rw [habs, State.pushAbsList_apply] at hupd_dom
    simpa [State.set_apply] using hupd_dom.trans (hargs.var_none_iff x)
  | .join heval' _ _ _ hback => fun hmem x =>
    let ⟨_, _, _, hmem₀, hrel⟩ := hback r Ω' hmem
    (hrel.var_eq_none_iff x).symm.trans (heval'.var_none_iff hmem₀ x)
  | .loopFixpoint hinit hbody _ _ hexit hcont => fun hmem x =>
    let ⟨r₀, Ω₁, hmem_e, hdom₁⟩ := SymEvalLoopContHLLC.var_none_iff hcont hmem
    (hdom₁ x).trans ((hbody.var_none_iff (hexit r₀ Ω₁ hmem_e) x).trans (hinit.var_eq_none_iff x).symm)
  | .postReorg heval' _ _ _ hback => fun hmem x =>
    let ⟨_, _, _, hmem₀, hreorg⟩ := hback r Ω' hmem
    (hreorg.var_none_iff x).trans (heval'.var_none_iff hmem₀ x)

theorem SymEvalContHLLC.var_none_iff {prog : Prog} {prog_hllc : HLLC.Prog}
    {S₀ S : List (Outcome × State)} {s₁ : Stmt} {K K₀ : List HLLC.Expr}
    (hcont : SymEvalContHLLC prog prog_hllc S₀ s₁ S K K₀) {r : Outcome} {Ω' : State} :
    (r, Ω') ∈ S →
      ∃ r₀ Ω₀, (r₀, Ω₀) ∈ S₀ ∧ (∀ x : Var, Ω' (.var x) = none ↔ Ω₀ (.var x) = none) :=
  match hcont with
  | .nil _ => by intro hmem; simp at hmem
  | .consUnit heval₁ hrest => by
    intro hmem
    rcases List.mem_append.mp hmem with hmem₁ | hmem_rest
    · exact ⟨.unit, _, List.mem_cons_self .., heval₁.var_none_iff hmem₁⟩
    · obtain ⟨r₀, Ω₀, hmem₀, hdom⟩ := SymEvalContHLLC.var_none_iff hrest hmem_rest
      exact ⟨r₀, Ω₀, List.mem_cons_of_mem _ hmem₀, hdom⟩
  | .consNonUnit _ hrest => by
    intro hmem
    rcases List.mem_cons.mp hmem with ⟨rfl, rfl⟩ | htail
    · exact ⟨_, _, List.mem_cons_self .., fun _ => Iff.rfl⟩
    · obtain ⟨r₀, Ω₀, hmem₀, hdom⟩ := SymEvalContHLLC.var_none_iff hrest htail
      exact ⟨r₀, Ω₀, List.mem_cons_of_mem _ hmem₀, hdom⟩

theorem SymEvalLoopContHLLC.var_none_iff {prog : Prog} {prog_hllc : HLLC.Prog}
    {S_body S : List (Outcome × State)} {s : Stmt} {K K_exit : List HLLC.Expr}
    (hcont : SymEvalLoopContHLLC prog prog_hllc S_body s S K K_exit) {r : Outcome} {Ω' : State} :
    (r, Ω') ∈ S →
      ∃ r₀ Ω₀, (r₀, Ω₀) ∈ S_body ∧ (∀ x : Var, Ω' (.var x) = none ↔ Ω₀ (.var x) = none) :=
  match hcont with
  | .nil _ => by intro hmem; simp at hmem
  | .consBreakInner hrest | .consBreakOuter hrest | .consContinueOuter hrest
  | .consPanic hrest | .consReturn hrest => by
    intro hmem
    rcases List.mem_cons.mp hmem with ⟨rfl, rfl⟩ | htail
    · exact ⟨_, _, List.mem_cons_self .., fun _ => Iff.rfl⟩
    · obtain ⟨r₀, Ω₀, hmem₀, hdom⟩ := SymEvalLoopContHLLC.var_none_iff hrest htail
      exact ⟨r₀, Ω₀, List.mem_cons_of_mem _ hmem₀, hdom⟩
  | .consContinueInner hloop hrest => by
    intro hmem
    rcases List.mem_append.mp hmem with hmem_loop | hmem_rest
    · exact ⟨.cont 0, _, List.mem_cons_self .., hloop.var_none_iff hmem_loop⟩
    · obtain ⟨r₀, Ω₀, hmem₀, hdom⟩ := SymEvalLoopContHLLC.var_none_iff hrest hmem_rest
      exact ⟨r₀, Ω₀, List.mem_cons_of_mem _ hmem₀, hdom⟩

end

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

structure CallFrameSubstEnv (sub : IdSubst) (S_init S_f : EnvState) : Prop
    extends CallFrameSubst sub S_init.Ω S_f.Ω where
  freshSym_ρ : ∀ σ : SymId, S_f.ρ.lookup? (symVar (sub.sym σ)) = none
  freshAbsId_ρ : ∀ absId : AbsId, S_f.ρ.lookup? (backVar (sub.absId absId)) = none
  freshUnnamed_ρ : ∀ u : Unnamed, S_f.ρ.lookup? (anonVar (sub.unnamed u)) = none
  disj_progVar_f : ∀ x : Var, S_init (.var x) ≠ none → S_f.ρ.lookup? (progVar x) = none
  noTmp_f : S_f.ρ.NoTmpVars

theorem Val.containsLoanShr_of_applySubst {sub : IdSubst} {v : Val} {ℓ' : Loan}
    (h : (v.applySubst sub).containsLoanShr ℓ' = Bool.true) :
    ∃ ℓ : Loan, sub.loan ℓ = ℓ' ∧ v.containsLoanShr ℓ = Bool.true := by
  induction v with
  | lit _ | bot _ | sym _ _ | ignored _ | borrowShr _ _ | borrowRes _ _ | loanMut _ _ =>
    simp [Val.applySubst, Val.containsLoanShr] at h
  | borrowMut _ _ ih | left _ _ ih | right _ _ ih =>
    exact ih (by simpa [Val.applySubst, Val.containsLoanShr] using h)
  | pair a b iha ihb =>
    simp only [Val.applySubst, Val.containsLoanShr, Bool.or_eq_true] at h
    rcases h with ha | hb
    · obtain ⟨ℓ, rfl, hℓ⟩ := iha ha; exact ⟨ℓ, rfl, by simp [Val.containsLoanShr, hℓ]⟩
    · obtain ⟨ℓ, rfl, hℓ⟩ := ihb hb; exact ⟨ℓ, rfl, by simp [Val.containsLoanShr, hℓ]⟩
  | loanShr ℓ w ih =>
    simp only [Val.applySubst, Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | hw
    · exact ⟨ℓ, rfl, by simp [Val.containsLoanShr]⟩
    · obtain ⟨ℓ₀, rfl, hℓ⟩ := ih hw; exact ⟨ℓ₀, rfl, by simp [Val.containsLoanShr, hℓ]⟩

theorem State.containsLoanShr_of_applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {ℓ' : Loan} (h : (Ω.applySubst sub).containsLoanShr ℓ') :
    ∃ ℓ : Loan, sub.loan ℓ = ℓ' ∧ Ω.containsLoanShr ℓ := by
  rcases h with ⟨id', v', hid', hv'⟩ | ⟨A', hA', hAls⟩
  · obtain ⟨id, v, rfl, hid, rfl⟩ := State.applySubst_apply_of_some hinj hid'
    obtain ⟨ℓ, rfl, hℓ⟩ := Val.containsLoanShr_of_applySubst hv'
    exact ⟨ℓ, rfl, Or.inl ⟨id, v, hid, hℓ⟩⟩
  · rw [State.applySubst_abs, List.mem_map] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    simp only [RegionAbs.applySubst, RegionAbs.containsLoanShr, List.any_map, List.any_eq_true] at hAls
    obtain ⟨v, hv_mem, hv'⟩ := hAls
    obtain ⟨ℓ, rfl, hℓ⟩ := Val.containsLoanShr_of_applySubst hv'
    exact ⟨ℓ, rfl, Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨v, hv_mem, hℓ⟩⟩⟩

theorem CallFrameSubst.findSharedLoanVal?_union_right {sub : IdSubst} {Ω_l Ω_f Ω : State}
    (hcall : CallFrameSubst sub Ω_l Ω_f)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω)
    (huniq : Ω.UniqueLoanShr) {ℓ' : Loan} {w : Val}
    (hf : (Ω.applySubst sub).findSharedLoanVal? ℓ' = some w) :
    (Ω_f.union (Ω.applySubst sub)).findSharedLoanVal? ℓ' = some w := by
  obtain ⟨ℓ, rfl, hls⟩ := State.containsLoanShr_of_applySubst hcall.inj
    (State.containsLoanShr_of_findSharedLoanVal? hf)
  rw [State.findSharedLoanVal?_union_right
    (hcall.not_containsLoanShr_f_of_loanShr hinv (by simp [hls]))
    ((huniq ℓ).applySubst_countLoanShr hcall.inj)]
  exact hf

theorem State.apply_isSome_of_lookup_rootIdent? {Ω : State} {h : Hole} {v : Val} {id : Ident}
    (hlook : Ω.lookup h = some v) (hroot : h.rootIdent? = some id) :
    ∃ w, Ω id = some w := by
  induction h generalizing v with
  | id i => simp [Hole.rootIdent?] at hroot; subst hroot; exact ⟨v, hlook⟩
  | abs _ _ => simp [Hole.rootIdent?] at hroot
  | step h δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;> (split at hlook <;> try contradiction) <;>
      exact ih ‹_› hroot

theorem CallFrameSubstEnv.lookup?_ident_f_none {sub : IdSubst} {S_l S_f S_a : EnvState}
    (hcall : CallFrameSubstEnv sub S_l S_f)
    (hdom : ∀ x : Var, S_a (.var x) = none ↔ S_l (.var x) = none)
    {id' : Ident} {w : Val} (hget : (S_a.Ω.applySubst sub) id' = some w) :
    S_f.Ω id' = none ∧ S_f.ρ.lookup? (identToHLLC id') = none := by
  have hdisj := hcall.disjoint hdom
  have hΩ_none : S_f.Ω id' = none := by rcases hdisj.1 id' with h | h <;> simp_all
  refine ⟨hΩ_none, ?_⟩
  obtain ⟨id₀, _, rfl, hid₀, rfl⟩ := State.applySubst_apply_of_some hcall.inj hget
  cases id₀ with
  | var x =>
    simp only [IdSubst.applyIdent, hcall.var_eq, id_eq, identToHLLC]
    exact hcall.disj_progVar_f x (mt (hdom x).mpr (by simp [hid₀]))
  | unnamed u => exact hcall.freshUnnamed_ρ u

theorem CallFrameSubstEnv.lookup?_root_f_none {sub : IdSubst} {S_l S_f S_a : EnvState}
    (hcall : CallFrameSubstEnv sub S_l S_f)
    (hdom : ∀ x : Var, S_a (.var x) = none ↔ S_l (.var x) = none)
    {h' : Hole} {v' : Val} (hlook : (S_a.Ω.applySubst sub).lookup h' = some v') :
    ∀ id', h'.rootIdent? = some id' → S_f.Ω id' = none ∧ S_f.ρ.lookup? (identToHLLC id') = none := by
  intro id' hroot
  obtain ⟨w, hget⟩ := State.apply_isSome_of_lookup_rootIdent? hlook hroot
  exact hcall.lookup?_ident_f_none hdom hget

theorem State.containsSym_of_applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {σ' : SymId} (h : (Ω.applySubst sub).containsSym σ') :
    ∃ σ : SymId, sub.sym σ = σ' ∧ Ω.containsSym σ := by
  rcases h with ⟨id', v', hid', hv'⟩ | ⟨A', hA', hAs⟩
  · obtain ⟨id, v, rfl, hid, rfl⟩ := State.applySubst_apply_of_some hinj hid'
    obtain ⟨σ, rfl, hσ⟩ := Val.containsSym_of_applySubst hv'
    exact ⟨σ, rfl, Or.inl ⟨id, v, hid, hσ⟩⟩
  · rw [State.applySubst_abs, List.mem_map] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    simp only [RegionAbs.applySubst, RegionAbs.containsSym, List.any_map, List.any_eq_true] at hAs
    obtain ⟨v, hv_mem, hv'⟩ := hAs
    obtain ⟨σ, rfl, hσ⟩ := Val.containsSym_of_applySubst hv'
    exact ⟨σ, rfl, Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨v, hv_mem, hσ⟩⟩⟩

theorem CallFrameSubstEnv.sym_f_none_of_applySubst {sub : IdSubst} {S_l S_f : EnvState}
    (hcall : CallFrameSubstEnv sub S_l S_f) {Ω : State} {v : Val} {σ' : SymId}
    (h : (v.applySubst sub).containsSym σ' = Bool.true ∨ (Ω.applySubst sub).containsSym σ') :
    S_f.ρ.lookup? (symVar σ') = none := by
  rcases h with hv | hΩ
  · obtain ⟨σ, rfl, _⟩ := Val.containsSym_of_applySubst hv; exact hcall.freshSym_ρ σ
  · obtain ⟨σ, rfl, _⟩ := State.containsSym_of_applySubst hcall.inj hΩ; exact hcall.freshSym_ρ σ

@[simp]
theorem HLLCEnv.lookup?_append (ρ₁ ρ₂ : HLLCEnv) (k : Var) :
    (ρ₁ ++ ρ₂).lookup? k = (ρ₁.lookup? k).or (ρ₂.lookup? k) :=
  HLLCEnv.lookup?_union ρ₂ ρ₁ k

theorem HLLCEnv.lookup?_append_of_none {ρ₁ : HLLCEnv} (ρ₂ : HLLCEnv) {k : Var}
    (h : ρ₁.lookup? k = none) : (ρ₁ ++ ρ₂).lookup? k = ρ₂.lookup? k := by
  simp [h]

theorem HLLCEnv.lookup?_append_of_some {ρ₁ : HLLCEnv} (ρ₂ : HLLCEnv) {k : Var} {v : HLLC.Val}
    (h : ρ₁.lookup? k = some v) : (ρ₁ ++ ρ₂).lookup? k = some v := by
  simp [h]

theorem HLLCEnv.lookup?_append_set_of_none {ρ₁ : HLLCEnv} (ρ₂ : HLLCEnv) {k : Var} (v : HLLC.Val)
    (h : ρ₁.lookup? k = none) (y : Var) :
    ((ρ₁ ++ ρ₂).set k v).lookup? y = (ρ₁ ++ ρ₂.set k v).lookup? y := by
  by_cases hy : y = k
  · subst hy; simp [h]
  · simp [hy]

theorem HLLCEnv.lookup?_append_setOpt_of_none {ρ₁ : HLLCEnv} (ρ₂ : HLLCEnv) {k : Var}
    (hv? : Option HLLC.Val) (h : ρ₁.lookup? k = none) (y : Var) :
    ((ρ₁ ++ ρ₂).setOpt k hv?).lookup? y = (ρ₁ ++ ρ₂.setOpt k hv?).lookup? y := by
  cases hv? with
  | none => rfl
  | some v => exact HLLCEnv.lookup?_append_set_of_none ρ₂ v h y

theorem HLLCEnv.lookup?_append_erase_of_none {ρ₁ : HLLCEnv} (ρ₂ : HLLCEnv) {k : Var}
    (h : ρ₁.lookup? k = none) (y : Var) :
    ((ρ₁ ++ ρ₂).erase k).lookup? y = (ρ₁ ++ ρ₂.erase k).lookup? y := by
  by_cases hy : y = k
  · subst hy; simp [h]
  · simp [hy]

theorem HLLC.Expr.substMany_append_eq_right (e : HLLC.Expr) (ρ₁ ρ₂ : HLLCEnv)
    (h : ∀ x, e.hasFreeExprVar x = Bool.true → ρ₁.lookup? x = none) :
    e.substMany (ρ₁ ++ ρ₂) = e.substMany ρ₂ := by
  change e.substMany (ρ₂.union ρ₁) = e.substMany ρ₂
  rw [HLLC.Expr.substMany_union]
  have hself : e.substMany ρ₁ = e := by
    apply HLLC.Expr.substMany_eq_self_of_forall_hasFreeExprVar
    intro k v hmem
    cases hf : e.hasFreeExprVar k with
    | false => rfl
    | true => exact False.elim ((HLLCEnv.lookup?_eq_none_iff ρ₁ k).mp (h k hf) v hmem)
  rw [hself]

theorem StateRelEnv.envEquiv_union_of_lookup?_eq {sub : IdSubst} {S_l S_f S_b : EnvState}
    (hcall : CallFrameSubstEnv sub S_l S_f) (hS_f : S_f.WF) (hS_b : S_b.WF)
    (hdom : ∀ x : Var, S_b (.var x) = none ↔ S_l (.var x) = none)
    {ρ_mid : HLLCEnv} (hρ : ∀ k : Var, ρ_mid.lookup? k = (S_f.ρ ++ (S_b.applySubst sub).ρ).lookup? k) :
    StateRelEnv { Ω := S_f.Ω.union (S_b.applySubst sub).Ω, ρ := ρ_mid }
      (S_f.union (S_b.applySubst sub)) := by
  have hinj := hcall.inj
  refine StateRelEnv.envEquiv (fun σ' hnot => ?_) (fun A' hA' => ?_)
    (fun id' w hget hnb => ?_) (fun idx => hρ (tmpVar idx))
  · by_cases hf : S_f.Ω.FreshSym σ'
    · have hnot_b : ¬ (S_b.Ω.applySubst sub).FreshSym σ' :=
        fun hb => hnot (State.FreshSym.union hf hb)
      obtain ⟨σ, rfl, hc⟩ := State.containsSym_of_applySubst hinj (Classical.not_not.mp hnot_b)
      obtain ⟨hv, hlook_b⟩ := hS_b.toRhoWF.sym_bound σ (fun hfr => hfr hc)
      have hlook_sub : (S_b.applySubst sub).ρ.lookup? (symVar (sub.sym σ)) = some (hv.applySubst sub) := by
        simpa [hlook_b] using HLLCEnv.lookup?_applySubst hinj S_b.ρ (symVar σ)
      have hu : (S_f.ρ ++ (S_b.applySubst sub).ρ).lookup? (symVar (sub.sym σ)) = some (hv.applySubst sub) := by
        rw [HLLCEnv.lookup?_append_of_none _ (hcall.freshSym_ρ σ), hlook_sub]
      exact ⟨hv.applySubst sub, (hρ _).trans hu, hu⟩
    · obtain ⟨hv, hlook_f⟩ := hS_f.toRhoWF.sym_bound σ' hf
      have hu := HLLCEnv.lookup?_append_of_some (S_b.applySubst sub).ρ hlook_f
      exact ⟨hv, (hρ _).trans hu, hu⟩
  · rw [State.union_abs, List.mem_append] at hA'
    rcases hA' with hAf | hAb
    · obtain ⟨x, b, hlook_f⟩ := hS_f.toRhoWF.abs_bound A' hAf
      have hu := HLLCEnv.lookup?_append_of_some (S_b.applySubst sub).ρ hlook_f
      exact ⟨x, b, x, b, (hρ _).trans hu, hu, ClosureEquiv.refl _⟩
    · simp only [EnvState.applySubst, State.applySubst_abs, List.mem_map] at hAb
      obtain ⟨A, hA, rfl⟩ := hAb
      obtain ⟨x, b, hlook_b⟩ := hS_b.toRhoWF.abs_bound A hA
      have hlook_sub : (S_b.applySubst sub).ρ.lookup? (backVar (sub.absId A.absId)) =
          some (.lam (sub.applyHLLCVar x) (b.applySubst sub)) := by
        simpa [hlook_b] using HLLCEnv.lookup?_applySubst hinj S_b.ρ (backVar A.absId)
      have hu : (S_f.ρ ++ (S_b.applySubst sub).ρ).lookup? (backVar (A.applySubst sub).absId) =
          some (.lam (sub.applyHLLCVar x) (b.applySubst sub)) := by
        rw [RegionAbs.applySubst_absId, HLLCEnv.lookup?_append_of_none _ (hcall.freshAbsId_ρ A.absId), hlook_sub]
      exact ⟨_, _, _, _, (hρ _).trans hu, hu, ClosureEquiv.refl _⟩
  · cases hget_b : (S_b.Ω.applySubst sub) id' with
    | some w_b =>
      have hw_eq : w_b = w := by
        have := State.union_apply_of_right_some (Ω₁ := S_f.Ω) hget_b
        change (S_f.Ω.union (S_b.applySubst sub).Ω) id' = some w_b at this
        rw [hget] at this; injection this with h'; exact h'.symm
      subst hw_eq
      obtain ⟨id₀, w₀, rfl, hid₀, rfl⟩ := State.applySubst_apply_of_some hinj hget_b
      have hnb₀ : w₀.isBot = Bool.false := by simpa using hnb
      obtain ⟨hv, hlook_b, hev⟩ := hS_b.val_coherent id₀ w₀ hid₀ hnb₀
      have hev_sub := hev.applySubst hinj (State.SharedLoansPreserved.of_wf hinj hS_b)
      have hlook_sub : (S_b.applySubst sub).ρ.lookup? (identToHLLC (sub.applyIdent id₀)) =
          some (hv.applySubst sub) := by
        simpa [IdSubst.applyHLLCVar_identToHLLC, hlook_b] using
          HLLCEnv.lookup?_applySubst hinj S_b.ρ (identToHLLC id₀)
      have hnone_f := (hcall.lookup?_ident_f_none hdom hget_b).2
      have hu : (S_f.ρ ++ (S_b.applySubst sub).ρ).lookup? (identToHLLC (sub.applyIdent id₀)) =
          some (hv.applySubst sub) := by
        rw [HLLCEnv.lookup?_append_of_none _ hnone_f, hlook_sub]
      exact ⟨hv.applySubst sub, hv.applySubst sub, (hρ _).trans hu, hu,
        ValLiveAgree.of_evalValWithPrev hev_sub⟩
    | none =>
      have hget_f : S_f.Ω id' = some w := by
        simpa [State.union_apply, hget_b] using hget
      obtain ⟨hv, hlook_f, hev⟩ := hS_f.val_coherent id' w hget_f hnb
      have hu := HLLCEnv.lookup?_append_of_some (S_b.applySubst sub).ρ hlook_f
      exact ⟨hv, hv, (hρ _).trans hu, hu, ValLiveAgree.of_evalValWithPrev hev⟩

theorem StateRelEnv.trans_envEquiv_union {sub : IdSubst} {S_l S_f S_a S_mid S_b : EnvState}
    (hs₁ : StateRelEnv (S_f.union (S_a.applySubst sub)) S_mid)
    (hcall : CallFrameSubstEnv sub S_l S_f) (hS_f : S_f.WF) (hS_b : S_b.WF)
    (hdom : ∀ x : Var, S_b (.var x) = none ↔ S_l (.var x) = none)
    (hΩ : S_mid.Ω = S_f.Ω.union (S_b.applySubst sub).Ω)
    (hρ : ∀ k : Var, S_mid.ρ.lookup? k = (S_f.ρ ++ (S_b.applySubst sub).ρ).lookup? k) :
    StateRelEnv (S_f.union (S_a.applySubst sub)) (S_f.union (S_b.applySubst sub)) := by
  refine hs₁.trans ?_
  rcases S_mid with ⟨Ω_mid, ρ_mid⟩
  dsimp at hΩ hρ; subst hΩ
  exact StateRelEnv.envEquiv_union_of_lookup?_eq hcall hS_f hS_b hdom hρ

theorem evalHolePrev?_append_of_none (ρ₁ ρ₂ : HLLCEnv) (h : Hole)
    (hroot : ∀ id, h.rootIdent? = some id → ρ₁.lookup? (identToHLLC id) = none) :
    evalHolePrev? (ρ₁ ++ ρ₂) h = evalHolePrev? ρ₂ h := by
  induction h with
  | id i => simp [evalHolePrev?, HLLCEnv.lookup?_append_of_none _ (hroot i rfl)]
  | abs _ _ => rfl
  | step h δ ih =>
    cases δ <;> simp [evalHolePrev?, ih (fun id hr => hroot id (by simpa [Hole.rootIdent?] using hr))]

theorem EvalVal.append_left {Ω₁ Ω₂ : State} (ρ₁ : HLLCEnv) {ρ₂ : HLLCEnv} {v : Val}
    {hv? : Option HLLC.Val} (hev : EvalVal Ω₂ ρ₂ v hv?)
    (hsh : ∀ ℓ w, Ω₂.findSharedLoanVal? ℓ = some w → (Ω₁.union Ω₂).findSharedLoanVal? ℓ = some w)
    (hsym : ∀ σ, (v.containsSym σ = Bool.true ∨ Ω₂.containsSym σ) → ρ₁.lookup? (symVar σ) = none) :
    EvalVal (Ω₁.union Ω₂) (ρ₁ ++ ρ₂) v hv? := by
  induction hev with
  | lit l => exact .lit l
  | sym σ τ => rw [← HLLCEnv.lookup?_append_of_none _ (hsym σ (.inl (by simp [Val.containsSym])))]; exact .sym σ τ
  | pair _ _ ih₀ ih₁ =>
    exact .pair (ih₀ (fun σ h => hsym σ (h.imp_left (by simp [Val.containsSym, ·]))))
      (ih₁ (fun σ h => hsym σ (h.imp_left (by simp [Val.containsSym, ·]))))
  | left τ _ ih => exact .left τ (ih hsym)
  | right τ _ ih => exact .right τ (ih hsym)
  | borrowMut ℓ _ ih => exact .borrowMut ℓ (ih hsym)
  | loanShr ℓ _ ih => exact .loanShr ℓ (ih hsym)
  | borrowShr τ hf _ ih =>
    exact .borrowShr τ (hsh _ _ hf) (ih (fun σ h => hsym σ (.inr (h.elim (EnvState.containsSym_of_findSharedLoanVal? hf) id))))
  | borrowRes τ hf _ ih =>
    exact .borrowRes τ (hsh _ _ hf) (ih (fun σ h => hsym σ (.inr (h.elim (EnvState.containsSym_of_findSharedLoanVal? hf) id))))
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ

theorem EvalValWithPrev.append_left {Ω₁ Ω₂ : State} (ρ₁ : HLLCEnv) {ρ₂ : HLLCEnv} {v : Val}
    {prev? hv? : Option HLLC.Val} (hev : EvalValWithPrev Ω₂ ρ₂ v prev? hv?)
    (hsh : ∀ ℓ w, Ω₂.findSharedLoanVal? ℓ = some w → (Ω₁.union Ω₂).findSharedLoanVal? ℓ = some w)
    (hsym : ∀ σ, (v.containsSym σ = Bool.true ∨ Ω₂.containsSym σ) → ρ₁.lookup? (symVar σ) = none) :
    EvalValWithPrev (Ω₁.union Ω₂) (ρ₁ ++ ρ₂) v prev? hv? := by
  induction hev with
  | lit l p => exact .lit l p
  | sym σ τ p => rw [← HLLCEnv.lookup?_append_of_none _ (hsym σ (.inl (by simp [Val.containsSym])))]; exact .sym σ τ p
  | pair _ _ ih₀ ih₁ =>
    exact .pair (ih₀ (fun σ h => hsym σ (h.imp_left (by simp [Val.containsSym, ·]))))
      (ih₁ (fun σ h => hsym σ (h.imp_left (by simp [Val.containsSym, ·]))))
  | left τ _ ih => exact .left τ (ih hsym)
  | right τ _ ih => exact .right τ (ih hsym)
  | borrowMut ℓ _ ih => exact .borrowMut ℓ (ih hsym)
  | loanShr ℓ _ ih => exact .loanShr ℓ (ih hsym)
  | borrowShr τ p hf hw =>
    exact .borrowShr τ p (hsh _ _ hf) (hw.append_left ρ₁ hsh (fun σ h => hsym σ (.inr (h.elim (EnvState.containsSym_of_findSharedLoanVal? hf) id))))
  | borrowRes τ p hf hw =>
    exact .borrowRes τ p (hsh _ _ hf) (hw.append_left ρ₁ hsh (fun σ h => hsym σ (.inr (h.elim (EnvState.containsSym_of_findSharedLoanVal? hf) id))))
  | bot τ p => exact .bot τ p
  | loanMut ℓ τ p => exact .loanMut ℓ τ p
  | ignored τ p => exact .ignored τ p

theorem EvalValDefault.append_left {Ω₁ Ω₂ : State} (ρ₁ : HLLCEnv) {ρ₂ : HLLCEnv} {v : Val}
    {hv? : Option HLLC.Val} (hev : EvalValDefault Ω₂ ρ₂ v hv?)
    (hsh : ∀ ℓ w, Ω₂.findSharedLoanVal? ℓ = some w → (Ω₁.union Ω₂).findSharedLoanVal? ℓ = some w)
    (hsym : ∀ σ, (v.containsSym σ = Bool.true ∨ Ω₂.containsSym σ) → ρ₁.lookup? (symVar σ) = none) :
    EvalValDefault (Ω₁.union Ω₂) (ρ₁ ++ ρ₂) v hv? := by
  induction hev with
  | lit l => exact .lit l
  | sym σ τ => rw [← HLLCEnv.lookup?_append_of_none _ (hsym σ (.inl (by simp [Val.containsSym])))]; exact .sym σ τ
  | pair _ _ ih₀ ih₁ =>
    exact .pair (ih₀ (fun σ h => hsym σ (h.imp_left (by simp [Val.containsSym, ·]))))
      (ih₁ (fun σ h => hsym σ (h.imp_left (by simp [Val.containsSym, ·]))))
  | left τ _ ih => exact .left τ (ih hsym)
  | right τ _ ih => exact .right τ (ih hsym)
  | borrowMut ℓ _ ih => exact .borrowMut ℓ (ih hsym)
  | loanShr ℓ _ ih => exact .loanShr ℓ (ih hsym)
  | borrowShr τ hf _ ih =>
    exact .borrowShr τ (hsh _ _ hf) (ih (fun σ h => hsym σ (.inr (h.elim (EnvState.containsSym_of_findSharedLoanVal? hf) id))))
  | borrowRes τ hf _ ih =>
    exact .borrowRes τ (hsh _ _ hf) (ih (fun σ h => hsym σ (.inr (h.elim (EnvState.containsSym_of_findSharedLoanVal? hf) id))))
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ

theorem EvalHoleOrVal.append_left {Ω₁ Ω₂ : State} (ρ₁ : HLLCEnv) {ρ₂ : HLLCEnv} {h : Hole} {v : Val}
    {hv? : Option HLLC.Val} (hev : EvalHoleOrVal Ω₂ ρ₂ h v hv?)
    (hlook : (Ω₁.union Ω₂).lookup h = Ω₂.lookup h)
    (hroot : ∀ id, h.rootIdent? = some id → ρ₁.lookup? (identToHLLC id) = none)
    (hsh : ∀ ℓ w, Ω₂.findSharedLoanVal? ℓ = some w → (Ω₁.union Ω₂).findSharedLoanVal? ℓ = some w)
    (hsym : ∀ σ, (v.containsSym σ = Bool.true ∨ Ω₂.containsSym σ) → ρ₁.lookup? (symVar σ) = none) :
    EvalHoleOrVal (Ω₁.union Ω₂) (ρ₁ ++ ρ₂) h v hv? := by
  cases hev with
  | someHole hs hew =>
    exact .someHole ((holeToExprStateHLLC_union_right hlook).trans hs)
      (evalHolePrev?_append_of_none ρ₁ ρ₂ h hroot ▸ hew.append_left ρ₁ hsh hsym)
  | noneHole hn hed =>
    exact .noneHole ((holeToExprStateHLLC_union_right hlook).trans hn) (hed.append_left ρ₁ hsh hsym)

private theorem EvalVal.congr_env {Ω : State} {ρ_a ρ_b : HLLCEnv} {w : Val} {hv? : Option HLLC.Val}
    (hev : EvalVal Ω ρ_a w hv?) (h : ∀ y, ρ_b.lookup? y = ρ_a.lookup? y) :
    EvalVal Ω ρ_b w hv? := by
  induction hev with
  | lit l => exact .lit l
  | sym σ τ => rw [← h (symVar σ)]; exact .sym σ τ
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih
  | borrowShr τ hf _ ih => exact .borrowShr τ hf ih
  | borrowRes τ hf _ ih => exact .borrowRes τ hf ih
  | bot τ => exact .bot τ | loanMut ℓ τ => exact .loanMut ℓ τ | ignored τ => exact .ignored τ

private theorem EvalValWithPrev.congr_env {Ω : State} {ρ_a ρ_b : HLLCEnv} {w : Val} {prev? hv? : Option HLLC.Val}
    (hev : EvalValWithPrev Ω ρ_a w prev? hv?) (h : ∀ y, ρ_b.lookup? y = ρ_a.lookup? y) :
    EvalValWithPrev Ω ρ_b w prev? hv? := by
  induction hev with
  | lit l p => exact .lit l p
  | sym σ τ p => rw [← h (symVar σ)]; exact .sym σ τ p
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih
  | borrowShr τ p hf hw => exact .borrowShr τ p hf (hw.congr_env h)
  | borrowRes τ p hf hw => exact .borrowRes τ p hf (hw.congr_env h)
  | bot τ p => exact .bot τ p | loanMut ℓ τ p => exact .loanMut ℓ τ p | ignored τ p => exact .ignored τ p

theorem RefreshIdentEnv.append_left {Ω₁ Ω₂ : State} {id : Ident} {ρ₁ ρ₂ ρ₂' ρ_cur : HLLCEnv}
    (href : RefreshIdentEnv Ω₂ id ρ₂ ρ₂')
    (hρ : ∀ y, ρ_cur.lookup? y = (ρ₁ ++ ρ₂).lookup? y)
    (hdom₁ : Ω₁ id = none) (hρ₁ : ρ₁.lookup? (identToHLLC id) = none)
    (hsh : ∀ ℓ w, Ω₂.findSharedLoanVal? ℓ = some w → (Ω₁.union Ω₂).findSharedLoanVal? ℓ = some w)
    (hsym : ∀ σ, Ω₂.containsSym σ → ρ₁.lookup? (symVar σ) = none) :
    ∃ ρ_mid, RefreshIdentEnv (Ω₁.union Ω₂) id ρ_cur ρ_mid ∧
      ∀ y, ρ_mid.lookup? y = (ρ₁ ++ ρ₂').lookup? y := by
  cases href with
  | @active w hv? hlook hnb heval =>
    have hprev : ρ_cur.lookup? (identToHLLC id) = ρ₂.lookup? (identToHLLC id) :=
      (hρ _).trans (HLLCEnv.lookup?_append_of_none _ hρ₁)
    have hev₁ : EvalValWithPrev (Ω₁.union Ω₂) (ρ₁ ++ ρ₂) w (ρ₂.lookup? (identToHLLC id)) hv? :=
      heval.append_left ρ₁ hsh (fun σ hs => hsym σ (hs.elim (fun hc => .inl ⟨id, w, hlook, hc⟩) _root_.id))
    have hev_cur : EvalValWithPrev (Ω₁.union Ω₂) ρ_cur w (ρ_cur.lookup? (identToHLLC id)) hv? := by
      rw [hprev]; exact hev₁.congr_env hρ
    refine ⟨ρ_cur.setOpt (identToHLLC id) hv?, .active (State.union_apply_of_right_some hlook) hnb hev_cur, fun y => ?_⟩
    cases hv? with
    | none => exact hρ y
    | some hv =>
      by_cases hy : y = identToHLLC id
      · subst hy; simp [hρ₁]
      · simp [hy, hρ y]
  | inactive hinact =>
    refine ⟨ρ_cur, .inactive ?_, hρ⟩
    rcases hinact with hn | ⟨w, hl, hb⟩
    · exact .inl (by simp [hn, hdom₁])
    · exact .inr ⟨w, State.union_apply_of_right_some hl, hb⟩

theorem RefreshHoleRootEnv.append_left {Ω₁ Ω₂ : State} {h : Hole} {ρ₁ ρ₂ ρ₂' ρ_cur : HLLCEnv}
    (href : RefreshHoleRootEnv Ω₂ h ρ₂ ρ₂')
    (hρ : ∀ y, ρ_cur.lookup? y = (ρ₁ ++ ρ₂).lookup? y)
    (hdom₁ : ∀ id, h.rootIdent? = some id → Ω₁ id = none ∧ ρ₁.lookup? (identToHLLC id) = none)
    (hsh : ∀ ℓ w, Ω₂.findSharedLoanVal? ℓ = some w → (Ω₁.union Ω₂).findSharedLoanVal? ℓ = some w)
    (hsym : ∀ σ, Ω₂.containsSym σ → ρ₁.lookup? (symVar σ) = none) :
    ∃ ρ_mid, RefreshHoleRootEnv (Ω₁.union Ω₂) h ρ_cur ρ_mid ∧
      ∀ y, ρ_mid.lookup? y = (ρ₁ ++ ρ₂').lookup? y := by
  cases href with
  | someRoot hr hi =>
    obtain ⟨ρ_mid, hi', hρ'⟩ := hi.append_left hρ (hdom₁ _ hr).1 (hdom₁ _ hr).2 hsh hsym
    exact ⟨ρ_mid, .someRoot hr hi', hρ'⟩
  | noneRoot hr => exact ⟨ρ_cur, .noneRoot hr, hρ⟩

theorem ToAbsSourceExpr.append_left {Ω₁ Ω₂ : State} (ρ₁ : HLLCEnv) {ρ₂ : HLLCEnv}
    {u : Unnamed} {v : Val} {e_src : HLLC.Expr}
    (hsrc : ToAbsSourceExpr Ω₂ ρ₂ u v e_src) (hu : ρ₁.lookup? (anonVar u) = none) :
    ToAbsSourceExpr (Ω₁.union Ω₂) (ρ₁ ++ ρ₂) u v e_src ∧ ∀ x, e_src.hasFreeExprVar x = Bool.false := by
  cases hsrc with
  | bound hlook =>
    exact ⟨.bound (by rw [HLLCEnv.lookup?_append_of_none _ hu, hlook]), fun _ => rfl⟩
  | unbound hbot hlook =>
    exact ⟨.unbound hbot (by rw [HLLCEnv.lookup?_append_of_none _ hu, hlook]), fun _ => rfl⟩

private theorem hasFreeExprVar_projectSumLeftExpr {e : HLLC.Expr} {idx : Nat} {x : Var}
    (he : e.hasFreeExprVar x = Bool.false) : (projectSumLeftExpr e idx).hasFreeExprVar x = Bool.false := by
  unfold projectSumLeftExpr
  split
  · rfl
  · exact he
  · simp only [HLLC.Expr.hasFreeExprVar, he, Bool.false_or]
    cases tmpVar (idx + 1) == x <;> simp_all

private theorem hasFreeExprVar_projectSumRightExpr {e : HLLC.Expr} {idx : Nat} {x : Var}
    (he : e.hasFreeExprVar x = Bool.false) : (projectSumRightExpr e idx).hasFreeExprVar x = Bool.false := by
  unfold projectSumRightExpr
  split
  · rfl
  · exact he
  · simp only [HLLC.Expr.hasFreeExprVar, he, Bool.false_or]
    cases tmpVar (idx + 1) == x <;> simp_all

private theorem hasFreeExprVar_projectFstExpr {e : HLLC.Expr} {x : Var}
    (he : e.hasFreeExprVar x = Bool.false) : (projectFstExpr e).hasFreeExprVar x = Bool.false := by
  unfold projectFstExpr
  split
  · rfl
  · simp only [HLLC.Expr.hasFreeExprVar, Bool.or_eq_false_iff] at he; exact he.1
  · exact he

private theorem hasFreeExprVar_projectSndExpr {e : HLLC.Expr} {x : Var}
    (he : e.hasFreeExprVar x = Bool.false) : (projectSndExpr e).hasFreeExprVar x = Bool.false := by
  unfold projectSndExpr
  split
  · rfl
  · simp only [HLLC.Expr.hasFreeExprVar, Bool.or_eq_false_iff] at he; exact he.2
  · exact he

theorem ToAbsEnv.append_left_of_closed {e_u : HLLC.Expr} {v : Val} {As : List RegionAbs}
    {ρ₁ ρ₂ ρ_out ρ_cur : HLLCEnv} {idx : Nat}
    (hto : ToAbsEnv e_u v As ρ₂ idx ρ_out)
    (hclosed : ∀ x, e_u.hasFreeExprVar x = Bool.false)
    (hρ : ∀ y, ρ_cur.lookup? y = (ρ₁ ++ ρ₂).lookup? y)
    (habs : ∀ A ∈ As, ρ₁.lookup? (backVar A.absId) = none) :
    ∃ ρ_mid, ToAbsEnv e_u v As ρ_cur idx ρ_mid ∧ ∀ y, ρ_mid.lookup? y = (ρ₁ ++ ρ_out).lookup? y := by
  induction hto generalizing ρ_cur with
  | empty hplain => exact ⟨ρ_cur, .empty hplain, hρ⟩
  | plain absId regions hplain =>
    refine ⟨_, .plain absId regions hplain, fun y => ?_⟩
    by_cases hy : y = backVar absId
    · subst hy; simp [habs _ (.head _)]
    · simp [hy, hρ y]
  | sumLeft _ ih =>
    obtain ⟨ρ_mid, h', hρ'⟩ := ih (fun x => hasFreeExprVar_projectSumLeftExpr (hclosed x)) hρ habs
    exact ⟨ρ_mid, .sumLeft h', hρ'⟩
  | sumRight _ ih =>
    obtain ⟨ρ_mid, h', hρ'⟩ := ih (fun x => hasFreeExprVar_projectSumRightExpr (hclosed x)) hρ habs
    exact ⟨ρ_mid, .sumRight h', hρ'⟩
  | pair _ _ _ ihl ihr =>
    obtain ⟨ρ_m₁, hl', hρ₁'⟩ := ihl (fun x => hasFreeExprVar_projectFstExpr (hclosed x)) hρ
      (fun A hA => habs A (List.mem_append_left _ hA))
    obtain ⟨ρ_m₂, hr', hρ₂'⟩ := ihr (fun x => hasFreeExprVar_projectSndExpr (hclosed x)) hρ₁'
      (fun A hA => habs A (List.mem_append_right _ hA))
    exact ⟨ρ_m₂, .pair hl' hr' ‹_›, hρ₂'⟩
  | sharedBorrow absId regions ℓ τ =>
    refine ⟨_, .sharedBorrow absId regions ℓ τ, fun y => ?_⟩
    by_cases hy : y = backVar absId
    · subst hy; simp [habs _ (.head _)]
    · simp [hy, hρ y]
  | mutLoan absId regions ℓ τ =>
    refine ⟨_, .mutLoan absId regions ℓ τ, fun y => ?_⟩
    by_cases hy : y = backVar absId
    · subst hy; simp [habs _ (.head _)]
    · simp [hy, hρ y]
  | @sharedLoan e_u absId regions ℓ v ρ₂ idx =>
    refine ⟨_, .sharedLoan absId regions ℓ v, fun y => ?_⟩
    dsimp only [applyToAbsSharedLoanEnv]
    rw [HLLC.Expr.substMany_eq_self_of_forall_hasFreeExprVar e_u ρ_cur (fun k _ _ => hclosed k),
        HLLC.Expr.substMany_eq_self_of_forall_hasFreeExprVar e_u ρ₂ (fun k _ _ => hclosed k)]
    by_cases hy : y = backVar absId
    · subst hy; simp [habs _ (.head _)]
    · simp [hy, hρ y]
  | @mutBorrow e_u ℓ v As_in absId regions τ ρ₂ idx hnoBor hinner hnotMem hsize hty =>
    refine ⟨_, .mutBorrow absId regions hnoBor hinner hnotMem hsize hty, fun y => ?_⟩
    dsimp only [applyToAbsMutBorrowEnv]
    rw [HLLC.Expr.substMany_eq_self_of_forall_hasFreeExprVar e_u ρ_cur (fun k _ _ => hclosed k),
        HLLC.Expr.substMany_eq_self_of_forall_hasFreeExprVar e_u ρ₂ (fun k _ _ => hclosed k)]
    by_cases hy : y = backVar absId
    · subst hy; simp [habs _ (.head _)]
    · simp [hy, hρ y]

private theorem hasFreeExprVar_lookupLoanVarExpr {table : List ((Loan × HLLC.Ty) × Var)}
    {p : Loan × HLLC.Ty} {x : Var}
    (h : (lookupLoanVarExpr table p).hasFreeExprVar x = Bool.true) :
    ∃ q, (q, x) ∈ table := by
  unfold lookupLoanVarExpr lookupLoanExpr at h
  induction table with
  | nil => simp [HLLC.Expr.hasFreeExprVar] at h
  | cons qy rest ih =>
    rcases qy with ⟨q, y⟩
    simp only [List.map_cons, List.findSome?_cons] at h
    by_cases hqp : q == p
    · simp only [hqp, ↓reduceIte, HLLC.Expr.hasFreeExprVar, beq_iff_eq] at h
      subst h; exact ⟨q, .head _⟩
    · simp only [hqp, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨q', hq'⟩ := ih h
      exact ⟨q', .tail _ hq'⟩

private theorem mem_snd_zip_map_tmpVar {α : Type} {xs : List α} {n : Nat} {f : Nat → Nat}
    {q : α} {x : Var} (h : (q, x) ∈ xs.zip ((List.range n).map (fun i => tmpVar (f i)))) :
    ∃ idx, x = tmpVar idx := by
  have hm := List.of_mem_zip h
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hm.2
  exact ⟨f i, hi.symm⟩

private theorem hasFreeExprVar_mkTupleExpr {es : List HLLC.Expr} {x : Var}
    (h : (mkTupleExpr es).hasFreeExprVar x = Bool.true) :
    ∃ e ∈ es, e.hasFreeExprVar x = Bool.true := by
  induction es with
  | nil => simp [mkTupleExpr, HLLC.Expr.hasFreeExprVar] at h
  | cons e rest ih =>
    cases rest with
    | nil => exact ⟨e, .head _, h⟩
    | cons e₂ rest₂ =>
      simp only [mkTupleExpr, HLLC.Expr.hasFreeExprVar, Bool.or_eq_true] at h
      rcases h with he | hr
      · exact ⟨e, .head _, he⟩
      · obtain ⟨e', hm, he'⟩ := ih hr; exact ⟨e', .tail _ hm, he'⟩

private theorem hasFreeExprVar_letTuple {xs : List Var} {e_tup body : HLLC.Expr} {tb : Nat} {x : Var}
    (h : (letTuple xs e_tup body tb).hasFreeExprVar x = Bool.true) :
    e_tup.hasFreeExprVar x = Bool.true ∨ body.hasFreeExprVar x = Bool.true := by
  induction xs generalizing e_tup tb with
  | nil =>
    simp only [letTuple, HLLC.Expr.hasFreeExprVar, Bool.or_eq_true] at h
    exact h.imp_right (fun hb => by split at hb <;> simp_all)
  | cons y rest ih =>
    cases rest with
    | nil =>
      simp only [letTuple, HLLC.Expr.hasFreeExprVar, Bool.or_eq_true] at h
      exact h.imp_right (fun hb => by split at hb <;> simp_all)
    | cons z rest' =>
      simp only [letTuple, HLLC.Expr.hasFreeExprVar, Bool.or_eq_true] at h
      rcases h with he | hrest
      · exact .inl he
      · by_cases htx : tmpVar tb == x
        · simp [htx] at hrest
        · simp only [htx, Bool.false_eq_true, ↓reduceIte, Bool.false_or] at hrest
          split at hrest
          · simp at hrest
          · rcases ih hrest with hts | hb
            · simp [HLLC.Expr.hasFreeExprVar, htx] at hts
            · exact .inr hb

theorem applyMergeAbsHLLC_lookup?_append {A₀ A₁ A : RegionAbs} {ρ₁ : HLLCEnv} (ρ₂ : HLLCEnv)
    (hnoTmp : ρ₁.NoTmpVars) (hA₀ : ρ₁.lookup? (backVar A₀.absId) = none)
    (hA₁ : ρ₁.lookup? (backVar A₁.absId) = none) (hA : ρ₁.lookup? (backVar A.absId) = none) (y : Var) :
    (applyMergeAbsHLLC A₀ A₁ A (ρ₁ ++ ρ₂)).lookup? y = (ρ₁ ++ applyMergeAbsHLLC A₀ A₁ A ρ₂).lookup? y := by
  dsimp only [applyMergeAbsHLLC]
  have hbody : ∀ x,
      (letTuple ((List.range A.numLoansMut).map (fun i => tmpVar (1 + i))) (.var (tmpVar 0))
        (letTuple ((List.range A₁.numBorrowsMut).map (fun i => tmpVar (1 + A.numLoansMut + i)))
          (.app (.var (backVar A₁.absId)) (mkTupleExpr (A₁.loansMutTyped.map (lookupLoanVarExpr
            (A.loansMutTyped.zip ((List.range A.numLoansMut).map (fun i => tmpVar (1 + i))))))))
          (letTuple ((List.range A₀.numBorrowsMut).map (fun i => tmpVar (1 + A.numLoansMut + A₁.numBorrowsMut + i)))
            (.app (.var (backVar A₀.absId)) (mkTupleExpr (A₀.loansMutTyped.map (lookupLoanVarExpr
              (A₁.borrowsMutTyped.zip ((List.range A₁.numBorrowsMut).map (fun i => tmpVar (1 + A.numLoansMut + i))) ++
               A.loansMutTyped.zip ((List.range A.numLoansMut).map (fun i => tmpVar (1 + i))))))))
            (mkTupleExpr (A.borrowsMutTyped.map (lookupLoanVarExpr
              (A₀.borrowsMutTyped.zip ((List.range A₀.numBorrowsMut).map (fun i => tmpVar (1 + A.numLoansMut + A₁.numBorrowsMut + i))) ++
               A₁.borrowsMutTyped.zip ((List.range A₁.numBorrowsMut).map (fun i => tmpVar (1 + A.numLoansMut + i)))))))
            (1 + A.numLoansMut + A₁.numLoansMut + A₁.numBorrowsMut + A₀.numBorrowsMut + 1 +
              ((List.range A.numLoansMut).map (fun i => tmpVar (1 + i))).length +
              ((List.range A₁.numBorrowsMut).map (fun i => tmpVar (1 + A.numLoansMut + i))).length))
          (1 + A.numLoansMut + A₁.numLoansMut + A₁.numBorrowsMut + A₀.numBorrowsMut + 1 +
            ((List.range A.numLoansMut).map (fun i => tmpVar (1 + i))).length))
        (1 + A.numLoansMut + A₁.numLoansMut + A₁.numBorrowsMut + A₀.numBorrowsMut + 1)).hasFreeExprVar x = Bool.true →
      ρ₁.lookup? x = none := by
    intro x hx
    rcases hasFreeExprVar_letTuple hx with h0 | h1
    · simp only [HLLC.Expr.hasFreeExprVar, beq_iff_eq] at h0; exact h0 ▸ hnoTmp 0
    · rcases hasFreeExprVar_letTuple h1 with hc1 | h2
      · simp only [HLLC.Expr.hasFreeExprVar, Bool.or_eq_true, beq_iff_eq] at hc1
        rcases hc1 with rfl | hm
        · exact hA₁
        · obtain ⟨e, he, hfe⟩ := hasFreeExprVar_mkTupleExpr hm
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
          obtain ⟨q, hq⟩ := hasFreeExprVar_lookupLoanVarExpr hfe
          obtain ⟨idx, rfl⟩ := mem_snd_zip_map_tmpVar hq; exact hnoTmp idx
      · rcases hasFreeExprVar_letTuple h2 with hc0 | hout
        · simp only [HLLC.Expr.hasFreeExprVar, Bool.or_eq_true, beq_iff_eq] at hc0
          rcases hc0 with rfl | hm
          · exact hA₀
          · obtain ⟨e, he, hfe⟩ := hasFreeExprVar_mkTupleExpr hm
            obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
            obtain ⟨q, hq⟩ := hasFreeExprVar_lookupLoanVarExpr hfe
            rcases List.mem_append.mp hq with hq₁ | hq₂ <;>
              (obtain ⟨idx, rfl⟩ := mem_snd_zip_map_tmpVar ‹_›; exact hnoTmp idx)
        · obtain ⟨e, he, hfe⟩ := hasFreeExprVar_mkTupleExpr hout
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
          obtain ⟨q, hq⟩ := hasFreeExprVar_lookupLoanVarExpr hfe
          rcases List.mem_append.mp hq with hq₁ | hq₂ <;>
            (obtain ⟨idx, rfl⟩ := mem_snd_zip_map_tmpVar ‹_›; exact hnoTmp idx)
  rw [HLLC.Expr.substMany_append_eq_right _ ρ₁ ρ₂ hbody]
  by_cases hy : y = backVar A.absId
  · subst hy; simp [hA]
  · by_cases hy₁ : y = backVar A₁.absId
    · subst hy₁; simp [hy, hA₁]
    · by_cases hy₀ : y = backVar A₀.absId
      · subst hy₀; simp [hy, hy₁, hA₀]
      · simp [hy, hy₁, hy₀]

theorem applyAbsPermHLLC_lookup?_append {A : RegionAbs} {vals' : List Val} {ρ₁ : HLLCEnv} (ρ₂ : HLLCEnv)
    (hnoTmp : ρ₁.NoTmpVars) (hA : ρ₁.lookup? (backVar A.absId) = none) (y : Var) :
    (applyAbsPermHLLC A vals' (ρ₁ ++ ρ₂)).lookup? y = (ρ₁ ++ applyAbsPermHLLC A vals' ρ₂).lookup? y := by
  dsimp only [applyAbsPermHLLC]
  have hbody : ∀ x,
      (letTuple ((List.range ({ A with vals := vals' } : RegionAbs).loansMutTyped.length).map (fun i => tmpVar (1 + i)))
        (.var (tmpVar 0))
        (letTuple ((List.range A.borrowsMutTyped.length).map (fun i => tmpVar (1 + ({ A with vals := vals' } : RegionAbs).loansMutTyped.length + i)))
          (.app (.var (backVar A.absId)) (mkTupleExpr (A.loansMutTyped.map (lookupLoanVarExpr
            (({ A with vals := vals' } : RegionAbs).loansMutTyped.zip
              ((List.range ({ A with vals := vals' } : RegionAbs).loansMutTyped.length).map (fun i => tmpVar (1 + i))))))))
          (mkTupleExpr (({ A with vals := vals' } : RegionAbs).borrowsMutTyped.map (lookupLoanVarExpr
            (A.borrowsMutTyped.zip ((List.range A.borrowsMutTyped.length).map
              (fun i => tmpVar (1 + ({ A with vals := vals' } : RegionAbs).loansMutTyped.length + i)))))))
          (1 + ({ A with vals := vals' } : RegionAbs).loansMutTyped.length + A.borrowsMutTyped.length + 1 +
            ((List.range ({ A with vals := vals' } : RegionAbs).loansMutTyped.length).map (fun i => tmpVar (1 + i))).length))
        (1 + ({ A with vals := vals' } : RegionAbs).loansMutTyped.length + A.borrowsMutTyped.length + 1)).hasFreeExprVar x = Bool.true →
      ρ₁.lookup? x = none := by
    intro x hx
    rcases hasFreeExprVar_letTuple hx with h0 | h1
    · simp only [HLLC.Expr.hasFreeExprVar, beq_iff_eq] at h0; exact h0 ▸ hnoTmp 0
    · rcases hasFreeExprVar_letTuple h1 with hc | hout
      · simp only [HLLC.Expr.hasFreeExprVar, Bool.or_eq_true, beq_iff_eq] at hc
        rcases hc with rfl | hm
        · exact hA
        · obtain ⟨e, he, hfe⟩ := hasFreeExprVar_mkTupleExpr hm
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
          obtain ⟨q, hq⟩ := hasFreeExprVar_lookupLoanVarExpr hfe
          obtain ⟨idx, rfl⟩ := mem_snd_zip_map_tmpVar hq; exact hnoTmp idx
      · obtain ⟨e, he, hfe⟩ := hasFreeExprVar_mkTupleExpr hout
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
        obtain ⟨q, hq⟩ := hasFreeExprVar_lookupLoanVarExpr hfe
        obtain ⟨idx, rfl⟩ := mem_snd_zip_map_tmpVar hq; exact hnoTmp idx
  rw [HLLC.Expr.substMany_append_eq_right _ ρ₁ ρ₂ hbody]
  exact HLLCEnv.lookup?_append_set_of_none ρ₂ _ hA y

theorem bindValSymsOptEnv_lookup?_append {ρ₁ : HLLCEnv} (ρ₂ : HLLCEnv) {v : Val} (hv? : Option HLLC.Val)
    (hnone : ∀ σ ∈ v.allSyms, ρ₁.lookup? (symVar σ) = none) (y : Var) :
    (bindValSymsOptEnv v hv? (ρ₁ ++ ρ₂)).lookup? y = (ρ₁ ++ bindValSymsOptEnv v hv? ρ₂).lookup? y := by
  have helper : ∀ (w : Val) (hw : HLLC.Val) (ρ ρ_cur : HLLCEnv),
      (∀ z, ρ_cur.lookup? z = (ρ₁ ++ ρ).lookup? z) →
      (∀ σ ∈ w.allSyms, ρ₁.lookup? (symVar σ) = none) →
      ∀ z, (bindValSymsEnv w hw ρ_cur).lookup? z = (ρ₁ ++ bindValSymsEnv w hw ρ).lookup? z := by
    intro w
    induction w with
    | sym σ _ =>
      intro hw ρ ρ_cur hρ hn z
      by_cases hz : z = symVar σ
      · subst hz; simp [bindValSymsEnv, HLLCEnv.lookup?_append_of_none _ (hn σ (by simp [Val.allSyms]))]
      · simp [bindValSymsEnv, hz, hρ z]
    | pair w₀ w₁ ih₀ ih₁ =>
      intro hw ρ ρ_cur hρ hn
      have h₀ : ∀ σ ∈ w₀.allSyms, ρ₁.lookup? (symVar σ) = none := fun σ h => hn σ (List.mem_append_left _ h)
      have h₁ : ∀ σ ∈ w₁.allSyms, ρ₁.lookup? (symVar σ) = none := fun σ h => hn σ (List.mem_append_right _ h)
      cases hw <;> exact ih₁ _ _ _ (ih₀ _ ρ ρ_cur hρ h₀) h₁
    | left w _ ih =>
      intro hw ρ ρ_cur hρ hn; cases hw <;> exact ih _ ρ ρ_cur hρ hn
    | right w _ ih =>
      intro hw ρ ρ_cur hρ hn; cases hw <;> exact ih _ ρ ρ_cur hρ hn
    | borrowMut _ w ih | loanShr _ w ih =>
      intro hw ρ ρ_cur hρ hn; exact ih hw ρ ρ_cur hρ hn
    | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
      intro _ _ _ hρ _; exact hρ
  unfold bindValSymsOptEnv
  cases hv? <;> exact helper v _ ρ₂ (ρ₁ ++ ρ₂) (fun _ => rfl) hnone y

theorem initFreshMutLoanRootEnv_lookup?_append (h : Hole) (v : Val) (τ : Ty)
    {ρ₁ ρ₂ ρ_cur : HLLCEnv} (hρ : ∀ y, ρ_cur.lookup? y = (ρ₁ ++ ρ₂).lookup? y)
    (hroot : ∀ id, h.rootIdent? = some id → ρ₁.lookup? (identToHLLC id) = none) (y : Var) :
    (initFreshMutLoanRootEnv h v τ ρ_cur).lookup? y =
      (ρ₁ ++ initFreshMutLoanRootEnv h v τ ρ₂).lookup? y := by
  cases h with
  | id id_root =>
    simp only [initFreshMutLoanRootEnv]
    split
    · by_cases hy : y = identToHLLC id_root
      · subst hy; simp [HLLCEnv.lookup?_append_of_none _ (hroot id_root rfl)]
      · simp [hy, hρ y]
    · exact hρ y
  | _ => exact hρ y

theorem StateRelEnv.frame_applySubst_of_callFrame {sub : IdSubst} {S_l S_f : EnvState}
    (hcall : CallFrameSubstEnv sub S_l S_f) (hS_f : S_f.WF)
    {S₁ S₂ : EnvState} (hrel : StateRelEnv S₁ S₂) (hS₁ : S₁.WF)
    (hdom : ∀ x : Var, S₁ (.var x) = none ↔ S_l (.var x) = none)
    (hinv : ∀ ℓ, ¬ S_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ S₁.Ω) :
    StateRelEnv (S_f.union (S₁.applySubst sub)) (S_f.union (S₂.applySubst sub)) := by
  have havoid := hcall.toCallFrameSubst
  have hinj := hcall.inj
  induction hrel with
  | refl S =>
    exact StateRelEnv.refl _
  | @envEquiv Ω ρ₀ ρ₁ hsym habs hlive htmp =>
    refine StateRelEnv.envEquiv (fun σ' hnot => ?_) (fun A' hA' => ?_)
      (fun id' w hget hnb => ?_) (fun idx => ?_)
    · by_cases hf : S_f.Ω.FreshSym σ'
      · have hnot_b : ¬ (Ω.applySubst sub).FreshSym σ' := fun hb => hnot (State.FreshSym.union hf hb)
        obtain ⟨σ, rfl, hc⟩ := State.containsSym_of_applySubst hinj (Classical.not_not.mp hnot_b)
        obtain ⟨hv, h₀, h₁⟩ := hsym σ (fun hfr => hfr hc)
        exact ⟨hv.applySubst sub,
          by rw [HLLCEnv.lookup?_append_of_none _ (hcall.freshSym_ρ σ)]; simpa [h₀] using HLLCEnv.lookup?_applySubst hinj ρ₀ (symVar σ),
          by rw [HLLCEnv.lookup?_append_of_none _ (hcall.freshSym_ρ σ)]; simpa [h₁] using HLLCEnv.lookup?_applySubst hinj ρ₁ (symVar σ)⟩
      · obtain ⟨hv, hlook_f⟩ := hS_f.toRhoWF.sym_bound σ' hf
        exact ⟨hv, HLLCEnv.lookup?_append_of_some _ hlook_f, HLLCEnv.lookup?_append_of_some _ hlook_f⟩
    · rw [State.union_abs, List.mem_append] at hA'
      rcases hA' with hAf | hAb
      · obtain ⟨x, b, hlook_f⟩ := hS_f.toRhoWF.abs_bound A' hAf
        exact ⟨x, b, x, b, HLLCEnv.lookup?_append_of_some _ hlook_f,
          HLLCEnv.lookup?_append_of_some _ hlook_f, ClosureEquiv.refl _⟩
      · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hAb
        obtain ⟨x₀, b₀, x₁, b₁, h₀, h₁, hcl⟩ := habs A hA
        exact ⟨sub.applyHLLCVar x₀, b₀.applySubst sub, sub.applyHLLCVar x₁, b₁.applySubst sub,
          by rw [RegionAbs.applySubst_absId, HLLCEnv.lookup?_append_of_none _ (hcall.freshAbsId_ρ A.absId)]; simpa [h₀] using HLLCEnv.lookup?_applySubst hinj ρ₀ (backVar A.absId),
          by rw [RegionAbs.applySubst_absId, HLLCEnv.lookup?_append_of_none _ (hcall.freshAbsId_ρ A.absId)]; simpa [h₁] using HLLCEnv.lookup?_applySubst hinj ρ₁ (backVar A.absId),
          (ClosureEquiv.renameVars_iff hinj.applyHLLCVar (.lam x₀ b₀) (.lam x₁ b₁)).mpr hcl⟩
    · cases hget_b : (Ω.applySubst sub) id' with
      | some w_b =>
        have hw_eq : w_b = w := by
          have := State.union_apply_of_right_some (Ω₁ := S_f.Ω) hget_b
          change (S_f.Ω.union (Ω.applySubst sub)) id' = some w at hget
          rw [hget] at this; injection this with h'; exact h'.symm
        subst hw_eq
        obtain ⟨id₀, w₀, rfl, hid₀, rfl⟩ := State.applySubst_apply_of_some hinj hget_b
        obtain ⟨hv₀, hv₁, h₀, h₁, hag⟩ := hlive id₀ w₀ hid₀ (by simpa using hnb)
        have hnone_f := (hcall.lookup?_ident_f_none (S_a := ⟨Ω, ρ₀⟩) hdom hget_b).2
        exact ⟨hv₀.applySubst sub, hv₁.applySubst sub,
          by rw [HLLCEnv.lookup?_append_of_none _ hnone_f]; simpa [IdSubst.applyHLLCVar_identToHLLC, h₀] using HLLCEnv.lookup?_applySubst hinj ρ₀ (identToHLLC id₀),
          by rw [HLLCEnv.lookup?_append_of_none _ hnone_f]; simpa [IdSubst.applyHLLCVar_identToHLLC, h₁] using HLLCEnv.lookup?_applySubst hinj ρ₁ (identToHLLC id₀),
          ValLiveAgree.renameVars_applySubst sub.applyHLLCVar sub hag⟩
      | none =>
        have hget_f : S_f.Ω id' = some w := by simpa [State.union_apply, hget_b] using hget
        obtain ⟨hv, hlook_f, hev⟩ := hS_f.val_coherent id' w hget_f hnb
        exact ⟨hv, hv, HLLCEnv.lookup?_append_of_some _ hlook_f,
          HLLCEnv.lookup?_append_of_some _ hlook_f, ValLiveAgree.of_evalValWithPrev hev⟩
    · rw [HLLCEnv.lookup?_append_of_none _ (hcall.noTmp_f idx),
        HLLCEnv.lookup?_append_of_none _ (hcall.noTmp_f idx)]
      have h₀ := HLLCEnv.lookup?_applySubst hinj ρ₀ (tmpVar idx)
      have h₁ := HLLCEnv.lookup?_applySubst hinj ρ₁ (tmpVar idx)
      simp only [IdSubst.applyHLLCVar_tmpVar] at h₀ h₁
      rw [EnvState.applySubst_ρ, EnvState.applySubst_ρ, h₀, h₁, htmp idx]
  | @trans S_a S_mid S_b h₁ _ ih₁ ih₂ =>
    have hdom_mid : ∀ x : Var, S_mid (.var x) = none ↔ S_l (.var x) = none :=
      fun x => (h₁.var_eq_none_iff x).symm.trans (hdom x)
    exact StateRelEnv.trans (ih₁ hS₁ hdom hinv)
      (ih₂ (h₁.preserves_wf hS₁) hdom_mid (fun ℓ hnot => ExtBorrowInv.of_stateRelEnv h₁ (hinv ℓ hnot)))
  | @toSymbolic S_a Ω_b h v σ τ hv hlook hplain hfresh hupd heval hsize hty huniq =>
    have hstep₀ := StateRelEnv.toSymbolic hlook hplain hfresh hupd heval hsize hty huniq
    have hdisj := havoid.disjoint hdom
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hupd_sub : (S_a.Ω.applySubst sub).update (h.applySubst sub) (.sym (sub.sym σ) τ) =
        some (Ω_b.applySubst sub) := State.update_applySubst hinj hupd
    have hlook_u := State.lookup_union_right hdisj hlook_sub
    have hupd_u := State.update_union_right hdisj hlook_sub hupd_sub
    have hfresh_u := State.FreshSym.union (havoid.freshSym σ) (hfresh.applySubst hinj)
    have heval_u := (heval.applySubst hinj (State.SharedLoansPreserved.of_wf hinj hS₁)).append_left S_f.ρ
      (fun _ _ hf => havoid.findSharedLoanVal?_union_right hinv hS₁.uniqueLoanShr hf)
      (fun _ hs => hcall.sym_f_none_of_applySubst hs)
    have hs₁ := StateRelEnv.toSymbolic (S_l := S_f.union (S_a.applySubst sub))
      hlook_u (by simp [hplain]) hfresh_u hupd_u heval_u (by simp [hsize]) (by simp [hty])
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)
    have hdom_b : ∀ x : Var, (S_a.stepTo Ω_b (S_a.ρ.set (symVar σ) hv)) (.var x) = none ↔ S_l (.var x) = none :=
      fun x => (hstep₀.var_eq_none_iff x).symm.trans (hdom x)
    refine StateRelEnv.trans hs₁ (StateRelEnv.envEquiv_union_of_lookup?_eq hcall hS_f (hstep₀.preserves_wf hS₁) hdom_b (fun k => ?_))
    simp only [EnvState.stepTo_applySubst, ← HLLCEnv.set_applySubst hinj, IdSubst.applyHLLCVar_symVar]
    exact HLLCEnv.lookup?_append_set_of_none _ _ (hcall.freshSym_ρ σ) k
  | @moveValue S_a Ω_mid h v u τ hv? ρ' hlook hnoOuter hnotInBor hnotInAbs hupd hfresh heval href hsize hnotBot hty =>
    have hstep₀ := StateRelEnv.moveValue hlook hnoOuter hnotInBor hnotInAbs hupd hfresh heval href hsize hnotBot hty
    have hS_b := hstep₀.preserves_wf hS₁
    have hdom_b : ∀ x : Var, (S_a.stepTo (Ω_mid.set (.unnamed u) v) ρ') (.var x) = none ↔ S_l (.var x) = none :=
      fun x => (hstep₀.var_eq_none_iff x).symm.trans (hdom x)
    have hinv_b : ∀ ℓ, ¬ S_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ (Ω_mid.set (.unnamed u) v) :=
      fun ℓ hnot => ExtBorrowInv.of_stateRelEnv hstep₀ (hinv ℓ hnot)
    have hdisj := havoid.disjoint hdom
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hupd_sub : (S_a.Ω.applySubst sub).update (h.applySubst sub) (.bot τ) =
        some (Ω_mid.applySubst sub) := State.update_applySubst hinj hupd
    have hlook_u := State.lookup_union_right hdisj hlook_sub
    have hupd_u := State.update_union_right hdisj hlook_sub hupd_sub
    have hfresh_u : (S_f.Ω.union (Ω_mid.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      have hfs : (Ω_mid.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
        simpa [IdSubst.applyIdent, hfresh] using Ω_mid.applySubst_apply hinj (.unnamed u)
      simp [hfs, havoid.freshUnnamed u]
    have heval_u := (heval.applySubst hinj (State.SharedLoansPreserved.of_wf hinj hS₁)).append_left S_f.ρ
      (State.lookup_union_right_of_disjointFrom (Hole.DisjointFrom.of_lookup_right hdisj hlook_sub))
      (fun id hr => (hcall.lookup?_root_f_none hdom hlook_sub id hr).2)
      (fun _ _ hf => havoid.findSharedLoanVal?_union_right hinv hS₁.uniqueLoanShr hf)
      (fun _ hs => hcall.sym_f_none_of_applySubst hs)
    have href_sub := href.applySubst hinj (State.SharedLoansPreserved.of_wf hinj hS_b)
    simp only [EnvState.stepTo, ← HLLCEnv.setOpt_applySubst hinj, IdSubst.applyHLLCVar_anonVar] at href_sub
    obtain ⟨ρ_mid, href_u, hρ_mid⟩ := href_sub.append_left
      (ρ_cur := (S_f.union (S_a.applySubst sub)).ρ.setOpt (anonVar (sub.unnamed u)) (hv?.map (HLLC.Val.applySubst sub)))
      (fun y => HLLCEnv.lookup?_append_setOpt_of_none _ _ (hcall.freshUnnamed_ρ u) y)
      (hcall.lookup?_root_f_none hdom hlook_sub)
      (fun _ _ hf => havoid.findSharedLoanVal?_union_right hinv_b hS_b.uniqueLoanShr hf)
      (fun _ hs => hcall.sym_f_none_of_applySubst (v := .lit .unit) (.inr hs))
    rw [State.applySubst_set hinj, IdSubst.applyIdent_unnamed, State.union_set_right] at href_u
    have hs₁ := StateRelEnv.moveValue (S_l := S_f.union (S_a.applySubst sub))
      hlook_u (by simp [hnoOuter]) (by simp [hnotInBor]) (by simp [hnotInAbs])
      hupd_u hfresh_u heval_u href_u (by simp [hsize]) (by simpa using hnotBot)
      (by simpa [Val.applySubst_ty] using hty)
    have hΩ_eq : (S_f.Ω.union (Ω_mid.applySubst sub)).set (.unnamed (sub.unnamed u)) (v.applySubst sub) =
        S_f.Ω.union ((S_a.stepTo (Ω_mid.set (.unnamed u) v) ρ').applySubst sub).Ω := by
      simp [EnvState.stepTo_applySubst, State.applySubst_set hinj, IdSubst.applyIdent_unnamed, State.union_set_right]
    refine StateRelEnv.trans ?_ (StateRelEnv.envEquiv_union_of_lookup?_eq hcall hS_f hS_b hdom_b hρ_mid)
    simpa [EnvState.stepTo, hΩ_eq] using hs₁
  | @toAbs S_a u v As e_src ρ_out hlook hsrc htoAbs hnodup hfresh =>
    have hstep₀ := StateRelEnv.toAbs hlook hsrc htoAbs hnodup hfresh
    have hS_b := hstep₀.preserves_wf hS₁
    have hdom_b : ∀ x : Var, (S_a.stepTo ((S_a.Ω.erase (.unnamed u)).pushAbsList As) ρ_out) (.var x) = none ↔ S_l (.var x) = none :=
      fun x => (hstep₀.var_eq_none_iff x).symm.trans (hdom x)
    have hlook_sub : (S_a.Ω.applySubst sub) (.unnamed (sub.unnamed u)) = some (v.applySubst sub) := by
      simpa [IdSubst.applyIdent, hlook] using S_a.Ω.applySubst_apply hinj (.unnamed u)
    have hlook_u : (S_f.union (S_a.applySubst sub)) (.unnamed (sub.unnamed u)) = some (v.applySubst sub) :=
      State.union_apply_of_right_some hlook_sub
    obtain ⟨hsrc_u, hclosed⟩ := (hsrc.applySubst hinj).append_left (Ω₁ := S_f.Ω) S_f.ρ (hcall.freshUnnamed_ρ u)
    have htoAbs_sub := htoAbs.applySubst hinj
    simp only [← HLLCEnv.erase_applySubst hinj, IdSubst.applyHLLCVar_anonVar] at htoAbs_sub
    obtain ⟨ρ_mid, htoAbs_u, hρ_mid⟩ := htoAbs_sub.append_left_of_closed hclosed
      (ρ_cur := (S_f.union (S_a.applySubst sub)).ρ.erase (anonVar (sub.unnamed u)))
      (fun y => HLLCEnv.lookup?_append_erase_of_none _ (hcall.freshUnnamed_ρ u) y)
      (fun A' hA' => by obtain ⟨A, _, rfl⟩ := List.mem_map.mp hA'; exact hcall.freshAbsId_ρ A.absId)
    have hnodup_u : ((As.map (RegionAbs.applySubst sub)).map RegionAbs.absId).Nodup := by
      have hcomp : RegionAbs.absId ∘ RegionAbs.applySubst sub = sub.absId ∘ RegionAbs.absId := rfl
      rw [List.map_map, hcomp, ← List.map_map]
      exact nodup_map_of_injective hinj.absId hnodup
    have hfresh_u : ∀ A' ∈ As.map (RegionAbs.applySubst sub), (S_f.union (S_a.applySubst sub)).FreshAbsId A'.absId := by
      intro A' hA'; obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
      exact State.FreshAbsId.union (havoid.freshAbsId A.absId) ((hfresh A hA).applySubst hinj)
    have hs₁ := StateRelEnv.toAbs (S_l := S_f.union (S_a.applySubst sub)) hlook_u hsrc_u htoAbs_u hnodup_u hfresh_u
    have hΩ_eq : ((S_f.Ω.union (S_a.Ω.applySubst sub)).erase (.unnamed (sub.unnamed u))).pushAbsList (As.map (RegionAbs.applySubst sub)) =
        S_f.Ω.union ((S_a.stepTo ((S_a.Ω.erase (.unnamed u)).pushAbsList As) ρ_out).applySubst sub).Ω := by
      simp [EnvState.stepTo_applySubst, State.applySubst_pushAbsList, State.applySubst_erase hinj,
        IdSubst.applyIdent_unnamed, State.union_pushAbsList_right, State.union_erase_right (havoid.freshUnnamed u)]
    refine StateRelEnv.trans ?_ (StateRelEnv.envEquiv_union_of_lookup?_eq hcall hS_f hS_b hdom_b hρ_mid)
    simpa [EnvState.stepTo, hΩ_eq] using hs₁
  | @mergeAbs S_a A₀ A₁ A ρ_out hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    have hstep₀ := StateRelEnv.mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut
    have hS_b := hstep₀.preserves_wf hS₁
    have hdom_b : ∀ x : Var, (S_a.stepTo (((S_a.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) ρ_out) (.var x) = none ↔ S_l (.var x) = none :=
      fun x => (hstep₀.var_eq_none_iff x).symm.trans (hdom x)
    cases hmerge with
    | mk hmerge₀ =>
      change S_a.Ω.findAbs? _ = _ at hA₀ hA₁
      have hA₀_sub : (S_a.Ω.applySubst sub).findAbs? (sub.absId A₀.absId) = some (A₀.applySubst sub) := by
        rw [State.findAbs?_applySubst hinj.absId, hA₀]; rfl
      have hA₁_sub : (S_a.Ω.applySubst sub).findAbs? (sub.absId A₁.absId) = some (A₁.applySubst sub) := by
        rw [State.findAbs?_applySubst hinj.absId, hA₁]; rfl
      have hA₀_u : (S_f.union (S_a.applySubst sub)).findAbs? (A₀.applySubst sub).absId = some (A₀.applySubst sub) := by
        rw [EnvState.findAbs?, EnvState.union_Ω, RegionAbs.applySubst_absId, State.findAbs?_union_right (havoid.freshAbsId A₀.absId)]
        exact hA₀_sub
      have hA₁_u : (S_f.union (S_a.applySubst sub)).findAbs? (A₁.applySubst sub).absId = some (A₁.applySubst sub) := by
        rw [EnvState.findAbs?, EnvState.union_Ω, RegionAbs.applySubst_absId, State.findAbs?_union_right (havoid.freshAbsId A₁.absId)]
        exact hA₁_sub
      have huniq₀_u : (S_f.union (S_a.applySubst sub)).UniqueAbsAt (A₀.applySubst sub).absId := by
        rw [EnvState.UniqueAbsAt, EnvState.union_Ω, RegionAbs.applySubst_absId, State.uniqueAbsAt_union_right (havoid.freshAbsId A₀.absId)]
        exact (State.uniqueAbsAt_applySubst hinj S_a.Ω A₀.absId).mpr huniq₀
      have huniq₁_u : (S_f.union (S_a.applySubst sub)).UniqueAbsAt (A₁.applySubst sub).absId := by
        rw [EnvState.UniqueAbsAt, EnvState.union_Ω, RegionAbs.applySubst_absId, State.uniqueAbsAt_union_right (havoid.freshAbsId A₁.absId)]
        exact (State.uniqueAbsAt_applySubst hinj S_a.Ω A₁.absId).mpr huniq₁
      have hrem_eq :
          (((S_f.Ω.union (S_a.Ω.applySubst sub)).removeAbs (A₀.applySubst sub).absId).removeAbs (A₁.applySubst sub).absId) =
            S_f.Ω.union (((S_a.Ω.removeAbs A₀.absId).removeAbs A₁.absId).applySubst sub) := by
        rw [RegionAbs.applySubst_absId, RegionAbs.applySubst_absId,
          State.union_removeAbs_right (havoid.freshAbsId A₀.absId),
          State.union_removeAbs_right (havoid.freshAbsId A₁.absId),
          State.applySubst_removeAbs hinj.absId, State.applySubst_removeAbs hinj.absId]
      have hfreshAbs_u :
          (((S_f.Ω.union (S_a.Ω.applySubst sub)).removeAbs (A₀.applySubst sub).absId).removeAbs (A₁.applySubst sub).absId).FreshAbsId
            (A.applySubst sub).absId := by
        rw [hrem_eq, RegionAbs.applySubst_absId]
        exact State.FreshAbsId.union (havoid.freshAbsId A.absId) (hfreshAbs.applySubst hinj)
      have hnoDupShr_u : ∀ ℓ' : Loan,
          (A₁.applySubst sub).containsBorrowShrRes ℓ' = Bool.true →
          (A.applySubst sub).containsBorrowShrRes ℓ' = Bool.false →
            ¬ (((S_f.Ω.union (S_a.Ω.applySubst sub)).removeAbs (A₀.applySubst sub).absId).removeAbs (A₁.applySubst sub).absId).containsLoanShr ℓ' := by
        intro ℓ' h₁ h₂
        obtain ⟨ℓ, rfl, hb₁⟩ := RegionAbs.containsBorrowShrRes_of_applySubst h₁
        rw [RegionAbs.containsBorrowShrRes_applySubst hinj.loan] at h₂
        rw [hrem_eq]
        have hA₀_ls : A₀.containsLoanShr ℓ = true := MergeAbs.containsLoanShr_of_cancelled_shared hmerge₀ hb₁ h₂
        have hfresh_l : S_f.Ω.FreshLoan (sub.loan ℓ) := CallFrameSubst.freshLoan_of_abs_loanShr havoid hinv hA₀ hA₀_ls
        exact State.not_containsLoanShr_union
          (State.not_containsLoanShr_of_freshLoan hfresh_l)
          (State.not_containsLoanShr_applySubst hinj (hnoDupShr ℓ hb₁ h₂))
      have hnoDupMut_u : ∀ ℓ' : Loan,
          (A₀.applySubst sub).containsLoanMut ℓ' = Bool.true →
          (A.applySubst sub).containsLoanMut ℓ' = Bool.false →
            (((S_f.Ω.union (S_a.Ω.applySubst sub)).removeAbs (A₀.applySubst sub).absId).removeAbs (A₁.applySubst sub).absId).FreshLoan ℓ' ∧
            (A.applySubst sub).containsLoan ℓ' = Bool.false := by
        intro ℓ' h₁ h₂
        obtain ⟨ℓ, rfl, hlm₀⟩ := RegionAbs.containsLoanMut_of_applySubst h₁
        rw [RegionAbs.containsLoanMut_applySubst hinj.loan] at h₂
        obtain ⟨hf, hA⟩ := hnoDupMut ℓ hlm₀ h₂
        rw [hrem_eq]
        exact ⟨State.FreshLoan.union (by solve_borrow_f) (hf.applySubst hinj),
          by rwa [RegionAbs.containsLoan_applySubst hinj.loan]⟩
      have hs₁ := StateRelEnv.mergeAbs (S_l := S_f.union (S_a.applySubst sub))
        hA₀_u hA₁_u (fun h => hne (hinj.absId h)) (MergeAbsEnv.mk (hmerge₀.applySubst sub))
        huniq₀_u huniq₁_u hfreshAbs_u hnoDupShr_u hnoDupMut_u
      have hΩ_eq : (((S_f.Ω.union (S_a.Ω.applySubst sub)).removeAbs (A₀.applySubst sub).absId).removeAbs (A₁.applySubst sub).absId).pushAbs (A.applySubst sub) =
          S_f.Ω.union ((S_a.stepTo (((S_a.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) (applyMergeAbsHLLC A₀ A₁ A S_a.ρ)).applySubst sub).Ω := by
        rw [hrem_eq]; simp [EnvState.stepTo_applySubst, State.applySubst_pushAbs, State.union_pushAbs_right]
      refine hs₁.trans_envEquiv_union hcall hS_f hS_b hdom_b ?_ (fun k => ?_)
      · simp only [EnvState.stepTo, EnvState.union_Ω]; exact hΩ_eq
      · simp only [EnvState.stepTo, applyMergeAbsHLLC_applySubst hinj, EnvState.union_ρ, EnvState.applySubst_ρ]
        exact applyMergeAbsHLLC_lookup?_append _ hcall.noTmp_f
          (by simpa using hcall.freshAbsId_ρ A₀.absId)
          (by simpa using hcall.freshAbsId_ρ A₁.absId)
          (by simpa using hcall.freshAbsId_ρ A.absId) k
  | @clearAbs S_a A hA hempty huniq =>
    have hstep₀ := StateRelEnv.clearAbs hA hempty huniq
    have hS_b := hstep₀.preserves_wf hS₁
    have hdom_b : ∀ x : Var, (S_a.stepTo (S_a.Ω.removeAbs A.absId) (S_a.ρ.erase (backVar A.absId))) (.var x) = none ↔ S_l (.var x) = none :=
      fun x => (hstep₀.var_eq_none_iff x).symm.trans (hdom x)
    change S_a.Ω.findAbs? _ = _ at hA
    have hA_u : (S_f.union (S_a.applySubst sub)).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      rw [EnvState.findAbs?, EnvState.union_Ω, EnvState.applySubst_Ω, RegionAbs.applySubst_absId,
        State.findAbs?_union_right (havoid.freshAbsId A.absId), State.findAbs?_applySubst hinj.absId, hA]; rfl
    have huniq_u : (S_f.union (S_a.applySubst sub)).UniqueAbsAt (A.applySubst sub).absId := by
      rw [EnvState.UniqueAbsAt, EnvState.union_Ω, RegionAbs.applySubst_absId, State.uniqueAbsAt_union_right (havoid.freshAbsId A.absId)]
      exact (State.uniqueAbsAt_applySubst hinj S_a.Ω A.absId).mpr huniq
    have hs₁ := StateRelEnv.clearAbs (S_l := S_f.union (S_a.applySubst sub)) hA_u (by simp [RegionAbs.applySubst, hempty]) huniq_u
    have hΩ_eq : (S_f.Ω.union (S_a.Ω.applySubst sub)).removeAbs (A.applySubst sub).absId =
        S_f.Ω.union ((S_a.stepTo (S_a.Ω.removeAbs A.absId) (S_a.ρ.erase (backVar A.absId))).applySubst sub).Ω := by
      simp [EnvState.stepTo_applySubst, RegionAbs.applySubst_absId, State.union_removeAbs_right (havoid.freshAbsId A.absId),
        State.applySubst_removeAbs hinj.absId]
    refine hs₁.trans_envEquiv_union hcall hS_f hS_b hdom_b ?_ (fun k => ?_)
    · simp only [EnvState.stepTo, EnvState.union_Ω]; exact hΩ_eq
    · simp only [EnvState.stepTo, RegionAbs.applySubst_absId, ← HLLCEnv.erase_applySubst hinj,
        IdSubst.applyHLLCVar_backVar, EnvState.union_ρ, EnvState.applySubst_ρ]
      exact HLLCEnv.lookup?_append_erase_of_none _ (hcall.freshAbsId_ρ A.absId) k
  | @freshMutLoan S_a Ω_mid h v ℓ τ u hv? ρ' hlook hfreshLoan hupd hfreshAnon heval href hsize hnotInShr hnotInAbs hty =>
    have hstep₀ := StateRelEnv.freshMutLoan hlook hfreshLoan hupd hfreshAnon heval href hsize hnotInShr hnotInAbs hty
    have hS_b := hstep₀.preserves_wf hS₁
    have hdom_b : ∀ x : Var, (S_a.stepTo (Ω_mid.set (.unnamed u) (.borrowMut ℓ v)) ρ') (.var x) = none ↔ S_l (.var x) = none :=
      fun x => (hstep₀.var_eq_none_iff x).symm.trans (hdom x)
    have hinv_b : ∀ ℓ', ¬ S_f.FreshLoan (sub.loan ℓ') → ExtBorrowInv ℓ' (Ω_mid.set (.unnamed u) (.borrowMut ℓ v)) :=
      fun ℓ' hnot => ExtBorrowInv.of_stateRelEnv hstep₀ (hinv ℓ' hnot)
    have hdisj := havoid.disjoint hdom
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hupd_sub : (S_a.Ω.applySubst sub).update (h.applySubst sub) (.loanMut (sub.loan ℓ) τ) =
        some (Ω_mid.applySubst sub) := State.update_applySubst hinj hupd
    have hlook_u := State.lookup_union_right hdisj hlook_sub
    have hupd_u := State.update_union_right hdisj hlook_sub hupd_sub
    have hfreshLoan_u := State.FreshLoan.union (by solve_borrow_f) (hfreshLoan.applySubst hinj)
    have hfreshAnon_u : (S_f.Ω.union (Ω_mid.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      have hfs : (Ω_mid.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
        simpa [IdSubst.applyIdent, hfreshAnon] using Ω_mid.applySubst_apply hinj (.unnamed u)
      simp [hfs, havoid.freshUnnamed u]
    have heval_u := (heval.applySubst hinj (State.SharedLoansPreserved.of_wf hinj hS₁)).append_left S_f.ρ
      (State.lookup_union_right_of_disjointFrom (Hole.DisjointFrom.of_lookup_right hdisj hlook_sub))
      (fun id hr => (hcall.lookup?_root_f_none hdom hlook_sub id hr).2)
      (fun _ _ hf => havoid.findSharedLoanVal?_union_right hinv hS₁.uniqueLoanShr hf)
      (fun _ hs => hcall.sym_f_none_of_applySubst hs)
    have href_sub := href.applySubst hinj (State.SharedLoansPreserved.of_wf hinj hS_b)
    simp only [EnvState.stepTo, initFreshMutLoanRootEnv_applySubst hinj,
      ← HLLCEnv.setOpt_applySubst hinj, IdSubst.applyHLLCVar_anonVar] at href_sub
    obtain ⟨ρ_mid, href_u, hρ_mid⟩ := href_sub.append_left
      (ρ_cur := initFreshMutLoanRootEnv (h.applySubst sub) (v.applySubst sub) τ
        ((S_f.union (S_a.applySubst sub)).ρ.setOpt (anonVar (sub.unnamed u)) (hv?.map (HLLC.Val.applySubst sub))))
      (fun y => initFreshMutLoanRootEnv_lookup?_append (h.applySubst sub) (v.applySubst sub) τ
        (fun z => HLLCEnv.lookup?_append_setOpt_of_none _ _ (hcall.freshUnnamed_ρ u) z)
        (fun id hr => (hcall.lookup?_root_f_none hdom hlook_sub id hr).2) y)
      (hcall.lookup?_root_f_none hdom hlook_sub)
      (fun _ _ hf => havoid.findSharedLoanVal?_union_right hinv_b hS_b.uniqueLoanShr hf)
      (fun _ hs => hcall.sym_f_none_of_applySubst (v := .lit .unit) (.inr hs))
    rw [State.applySubst_set hinj, IdSubst.applyIdent_unnamed, Val.applySubst, State.union_set_right] at href_u
    have hs₁ := StateRelEnv.freshMutLoan (S_l := S_f.union (S_a.applySubst sub))
      hlook_u hfreshLoan_u hupd_u hfreshAnon_u heval_u href_u (by simp [hsize])
      (by simp [hnotInShr]) (by simp [hnotInAbs]) (by simpa [Val.applySubst_ty] using hty)
    have hΩ_eq : (S_f.Ω.union (Ω_mid.applySubst sub)).set (.unnamed (sub.unnamed u)) (.borrowMut (sub.loan ℓ) (v.applySubst sub)) =
        S_f.Ω.union ((S_a.stepTo (Ω_mid.set (.unnamed u) (.borrowMut ℓ v)) ρ').applySubst sub).Ω := by
      simp [EnvState.stepTo_applySubst, State.applySubst_set hinj, IdSubst.applyIdent_unnamed, Val.applySubst, State.union_set_right]
    refine StateRelEnv.trans ?_ (StateRelEnv.envEquiv_union_of_lookup?_eq hcall hS_f hS_b hdom_b hρ_mid)
    simpa [EnvState.stepTo, hΩ_eq] using hs₁
  | @freshSharedLoan S_a Ω_b h v ℓ hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hupd_sub : (S_a.Ω.applySubst sub).update (h.applySubst sub) (.loanShr (sub.loan ℓ) (v.applySubst sub)) =
        some (Ω_b.applySubst sub) := State.update_applySubst hinj hupd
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
    exact StateRelEnv.freshSharedLoan (S_l := S_f.union (S_a.applySubst sub))
      hlook_u hfreshLoan_u hupd_u hnotLoanShr_u
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq) hnotStepShr_u (by simpa using hcan)
  | @reborrowMutBorrow S_a Ω_mid h ℓ₀ ℓ₁ v τ u hv? hlook hfreshLoan hupd hfreshAnon heval hsize huniq hty =>
    have hstep₀ := StateRelEnv.reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon heval hsize huniq hty
    have hS_b := hstep₀.preserves_wf hS₁
    have hdom_b : ∀ x : Var, (S_a.stepTo (Ω_mid.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) (S_a.ρ.setOpt (anonVar u) hv?)) (.var x) = none ↔ S_l (.var x) = none :=
      fun x => (hstep₀.var_eq_none_iff x).symm.trans (hdom x)
    have hdisj := havoid.disjoint hdom
    have hlook_sub : (S_a.Ω.applySubst sub).lookup (h.applySubst sub) =
        some (.borrowMut (sub.loan ℓ₀) (v.applySubst sub)) :=
      State.lookup_applySubst_of_eq hinj hlook
    have hupd_sub : (S_a.Ω.applySubst sub).update (h.applySubst sub) (.borrowMut (sub.loan ℓ₁) (v.applySubst sub)) =
        some (Ω_mid.applySubst sub) := State.update_applySubst hinj hupd
    have hlook_u := State.lookup_union_right hdisj hlook_sub
    have hupd_u := State.update_union_right hdisj hlook_sub hupd_sub
    have hfreshLoan_u := State.FreshLoan.union (by solve_borrow_f) (hfreshLoan.applySubst hinj)
    have hfreshAnon_u : (S_f.Ω.union (Ω_mid.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      have hfs : (Ω_mid.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
        simpa [IdSubst.applyIdent, hfreshAnon] using Ω_mid.applySubst_apply hinj (.unnamed u)
      simp [hfs, havoid.freshUnnamed u]
    have heval_u := (heval.applySubst hinj (State.SharedLoansPreserved.of_wf hinj hS₁)).append_left S_f.ρ
      (State.lookup_union_right_of_disjointFrom (Hole.DisjointFrom.of_lookup_right hdisj hlook_sub))
      (fun id hr => (hcall.lookup?_root_f_none hdom hlook_sub id hr).2)
      (fun _ _ hf => havoid.findSharedLoanVal?_union_right hinv hS₁.uniqueLoanShr hf)
      (fun _ hs => hcall.sym_f_none_of_applySubst hs)
    have hs₁ := StateRelEnv.reborrowMutBorrow (S_l := S_f.union (S_a.applySubst sub)) (τ := τ)
      hlook_u hfreshLoan_u hupd_u hfreshAnon_u heval_u (by simp [hsize])
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)
      (by simpa [Val.applySubst_ty] using hty)
    have hΩ_eq : (S_f.Ω.union (Ω_mid.applySubst sub)).set (.unnamed (sub.unnamed u)) (.borrowMut (sub.loan ℓ₀) (.loanMut (sub.loan ℓ₁) τ)) =
        S_f.Ω.union ((S_a.stepTo (Ω_mid.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) (S_a.ρ.setOpt (anonVar u) hv?)).applySubst sub).Ω := by
      simp [EnvState.stepTo_applySubst, State.applySubst_set hinj, IdSubst.applyIdent_unnamed, Val.applySubst, State.union_set_right]
    refine hs₁.trans_envEquiv_union hcall hS_f hS_b hdom_b ?_ (fun k => ?_)
    · simp only [EnvState.stepTo]; exact hΩ_eq
    · simp only [EnvState.stepTo, ← HLLCEnv.setOpt_applySubst hinj, IdSubst.applyHLLCVar_anonVar, EnvState.union_ρ, EnvState.applySubst_ρ]
      exact HLLCEnv.lookup?_append_setOpt_of_none _ _ (hcall.freshUnnamed_ρ u) k
  | @freshSharedBorrow S_a h ℓ v u τ hv? hlook hfreshAnon heval hty =>
    have hstep₀ := StateRelEnv.freshSharedBorrow hlook hfreshAnon heval hty
    have hS_b := hstep₀.preserves_wf hS₁
    have hdom_b : ∀ x : Var, (S_a.stepTo (S_a.Ω.set (.unnamed u) (.borrowShr ℓ τ)) (S_a.ρ.setOpt (anonVar u) hv?)) (.var x) = none ↔ S_l (.var x) = none :=
      fun x => (hstep₀.var_eq_none_iff x).symm.trans (hdom x)
    have hdisj := havoid.disjoint hdom
    have hlook_sub : (S_a.Ω.applySubst sub).lookup (h.applySubst sub) =
        some (.loanShr (sub.loan ℓ) (v.applySubst sub)) :=
      State.lookup_applySubst_of_eq hinj hlook
    have hlook_u := State.lookup_union_right hdisj hlook_sub
    have hfreshAnon_u : (S_f.union (S_a.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      have hfs : (S_a.Ω.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
        simpa [IdSubst.applyIdent, hfreshAnon] using S_a.Ω.applySubst_apply hinj (.unnamed u)
      simp [hfs, havoid.freshUnnamed u]
    have heval_u := (heval.applySubst hinj (State.SharedLoansPreserved.of_wf hinj hS₁)).append_left S_f.ρ
      (State.lookup_union_right_of_disjointFrom (Hole.DisjointFrom.of_lookup_right hdisj hlook_sub))
      (fun id hr => (hcall.lookup?_root_f_none hdom hlook_sub id hr).2)
      (fun _ _ hf => havoid.findSharedLoanVal?_union_right hinv hS₁.uniqueLoanShr hf)
      (fun _ hs => hcall.sym_f_none_of_applySubst hs)
    have hs₁ := StateRelEnv.freshSharedBorrow (S_l := S_f.union (S_a.applySubst sub))
      hlook_u hfreshAnon_u heval_u (by simpa [Val.applySubst_ty] using hty)
    have hΩ_eq : (S_f.Ω.union (S_a.Ω.applySubst sub)).set (.unnamed (sub.unnamed u)) (.borrowShr (sub.loan ℓ) τ) =
        S_f.Ω.union ((S_a.stepTo (S_a.Ω.set (.unnamed u) (.borrowShr ℓ τ)) (S_a.ρ.setOpt (anonVar u) hv?)).applySubst sub).Ω := by
      simp [EnvState.stepTo_applySubst, State.applySubst_set hinj, IdSubst.applyIdent_unnamed, Val.applySubst, State.union_set_right]
    refine hs₁.trans_envEquiv_union hcall hS_f hS_b hdom_b ?_ (fun k => ?_)
    · simp only [EnvState.stepTo, EnvState.union_Ω]; exact hΩ_eq
    · simp only [EnvState.stepTo, ← HLLCEnv.setOpt_applySubst hinj, IdSubst.applyHLLCVar_anonVar, EnvState.union_ρ, EnvState.applySubst_ρ]
      exact HLLCEnv.lookup?_append_setOpt_of_none _ _ (hcall.freshUnnamed_ρ u) k
  | @reborrowSharedLoan S_a Ω_mid Ω₂ Ω_end h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions hv?
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    have hstep₀ := StateRelEnv.reborrowSharedLoan (absId := absId) (regions := regions)
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits
    have hS_b := hstep₀.preserves_wf hS₁
    have hdom_b : ∀ x : Var, (S_a.stepTo (Ω_end.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) ((bindValSymsOptEnv v_fresh hv? S_a.ρ).set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) (.var x) = none ↔ S_l (.var x) = none :=
      fun x => (hstep₀.var_eq_none_iff x).symm.trans (hdom x)
    have hdisj := havoid.disjoint hdom
    have hlook_sub : (S_a.Ω.applySubst sub).lookup (h_loan.applySubst sub) =
        some (.loanShr (sub.loan ℓ₀) (v.applySubst sub)) :=
      State.lookup_applySubst_of_eq hinj hlook
    have hupd_sub : (S_a.Ω.applySubst sub).update (h_loan.applySubst sub)
        (.loanShr (sub.loan ℓ₁) (v_fresh.applySubst sub)) =
        some (Ω_mid.applySubst sub) := State.update_applySubst hinj hupd
    have hlook_u := State.lookup_union_right hdisj hlook_sub
    have hupd_u := State.update_union_right hdisj hlook_sub hupd_sub
    have hfreshLoan_u := State.FreshLoan.union (by solve_borrow_f) (hfreshLoan.applySubst hinj)
    have hfreshAbs_u := State.FreshAbsId.union (havoid.freshAbsId absId) (hfreshAbs.applySubst hinj)
    have hnoLoanShr_u := State.not_containsLoanShr_union
      (State.not_containsLoanShr_of_freshLoan (CallFrameSubst.freshLoan_of_lookup_loanShr_exact havoid hinv hlook))
      (State.not_containsLoanShr_applySubst hinj hnoLoanShr)
    have hdom_mid : ∀ x : Var, Ω_mid (.var x) = none ↔ S_l.Ω (.var x) = none :=
      fun x => (State.update_eq_none_iff hlook hupd (.var x)).trans (hdom x)
    have hrew_u := hrew.frame_applySubst_of_callFrame havoid hdom_mid
    have hdom₂ : ∀ x : Var, Ω₂ (.var x) = none ↔ S_l.Ω (.var x) = none :=
      fun x => (hrew.eq_none_iff (.var x)).symm.trans (hdom_mid x)
    have hrewSplits_u := hrewSplits.frame_applySubst_of_callFrame havoid hdom₂
    have heval_u := (heval.applySubst hinj (State.SharedLoansPreserved.of_wf hinj hS₁)).append_left S_f.ρ
      (State.lookup_union_right_of_disjointFrom (Hole.DisjointFrom.of_lookup_right hdisj hlook_sub))
      (fun id hr => (hcall.lookup?_root_f_none hdom hlook_sub id hr).2)
      (fun _ _ hf => havoid.findSharedLoanVal?_union_right hinv hS₁.uniqueLoanShr hf)
      (fun _ hs => hcall.sym_f_none_of_applySubst hs)
    have hnoMut_u : S_f.Ω.union (Ω_mid.applySubst sub) = S_f.Ω.union (Ω₂.applySubst sub) ∨
        (¬ (S_f.Ω.union (Ω₂.applySubst sub)).containsBorrowShrRes (sub.loan ℓ₀) →
          (S_f.Ω.union (Ω₂.applySubst sub)).FreshLoan (sub.loan ℓ₀)) := by
      rcases hnoMut with rfl | hfn
      · left; rfl
      · right; intro hnoBor_u
        have hnoBor_end : ¬ Ω₂.containsBorrowShrRes ℓ₀ := fun hb => by
          rcases (Ω₂.containsBorrowShrRes_applySubst_iff hinj ℓ₀).mpr hb with ⟨id, w, hid, hw⟩ | ⟨B, hB, hBw⟩
          · exact hnoBor_u (.inl ⟨id, w, State.union_apply_of_right_some hid, hw⟩)
          · exact hnoBor_u (.inr ⟨B, List.mem_append_right _ hB, hBw⟩)
        exact State.FreshLoan.union (by solve_borrow_f) ((hfn hnoBor_end).applySubst hinj)
    have hnodupInner_u : (v.applySubst sub).allLoansShr.Nodup := by
      rw [Val.allLoansShr_applySubst]; exact nodup_map_of_injective hinj.loan hnodupInner
    have huniqInner_u : ∀ Ω_c', (S_f.Ω.union (S_a.Ω.applySubst sub)).update (h_loan.applySubst sub) (.lit .unit) = some Ω_c' →
        ∀ ℓ' ∈ (v.applySubst sub).allLoansShr,
          ¬ Ω_c'.containsLoanShr ℓ' ∧ ¬ Ω_c'.containsLoanMut ℓ' ∧ ¬ Ω_c'.containsBorrowMut ℓ' := by
      intro Ω_c' hupd_c' ℓ' hmem'
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
      have hupd_c_sub := State.update_applySubst hinj hupd_c
      simp only [Val.applySubst] at hupd_c_sub
      rw [State.update_union_right hdisj hlook_sub hupd_c_sub] at hupd_c'
      injection hupd_c' with hEq; subst hEq
      obtain ⟨ℓ_in, hmem_in, rfl⟩ := List.mem_map.mp (Val.allLoansShr_applySubst sub v ▸ hmem')
      obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ_in hmem_in
      have hfresh_l : S_f.Ω.FreshLoan (sub.loan ℓ_in) := CallFrameSubst.freshLoan_of_lookup_loanShr havoid hinv hlook
        (by simp [Val.containsLoanShr, (Val.mem_allLoansShr_iff (v := v) (ℓ := ℓ_in)).mp hmem_in])
      exact ⟨State.not_containsLoanShr_union (State.not_containsLoanShr_of_freshLoan hfresh_l) (State.not_containsLoanShr_applySubst hinj h₁),
        State.not_containsLoanMut_union (State.not_containsLoanMut_of_freshLoan hfresh_l) (State.not_containsLoanMut_applySubst hinj h₂),
        State.not_containsBorrowMut_union (State.not_containsBorrowMut_of_freshLoan hfresh_l) (State.not_containsBorrowMut_applySubst hinj h₃)⟩
    have hfreshSplits_u : ∀ p ∈ splits.map (fun p => (sub.loan p.1, sub.loan p.2)),
        (S_f.union (S_a.applySubst sub)).FreshLoan p.2 := by
      intro p hp; obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
      exact State.FreshLoan.union (by solve_borrow_f) ((hfreshSplits p₀ hp₀).applySubst hinj)
    have hneSplits_u : ∀ p ∈ splits.map (fun p => (sub.loan p.1, sub.loan p.2)), p.2 ≠ sub.loan ℓ₁ := by
      intro p hp hEq; obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp; exact hneSplits p₀ hp₀ (hinj.loan hEq)
    have hnodupSplits_u : ((splits.map (fun p => (sub.loan p.1, sub.loan p.2))).map Prod.snd).Nodup := by
      have hcomp : Prod.snd ∘ (fun p : Loan × Loan => (sub.loan p.1, sub.loan p.2)) = sub.loan ∘ Prod.snd := rfl
      rw [List.map_map, hcomp, ← List.map_map]; exact nodup_map_of_injective hinj.loan hnodupSplits
    have hs₁ := StateRelEnv.reborrowSharedLoan (S_l := S_f.union (S_a.applySubst sub)) (absId := sub.absId absId) (regions := regions)
      hlook_u (hpart.frame_applySubst_of_callFrame havoid) hfreshLoan_u hfreshAbs_u hupd_u hnoLoanShr_u hrew_u heval_u
      hnoMut_u hnodupInner_u huniqInner_u (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)
      hfreshSplits_u hneSplits_u hnodupSplits_u hrewSplits_u
    refine hs₁.trans_envEquiv_union hcall hS_f hS_b hdom_b ?_ (fun k => ?_)
    · simp [EnvState.stepTo, State.applySubst_pushAbs, State.union_pushAbs_right,
        RegionAbs.applySubst, Val.applySubst, Val.applySubst_ty]
    · simp only [EnvState.stepTo, ← HLLCEnv.set_applySubst hinj, bindValSymsOptEnv_applySubst hinj,
        IdSubst.applyHLLCVar_backVar, EnvState.union_ρ, EnvState.applySubst_ρ]
      rw [← HLLCEnv.lookup?_append_set_of_none _ _ (hcall.freshAbsId_ρ absId) k]
      by_cases hk : k = backVar (sub.absId absId)
      · subst hk; simp
      · simp only [HLLCEnv.lookup?_set, hk, ↓reduceIte]
        exact bindValSymsOptEnv_lookup?_append _ _
          (fun σ' hm => by obtain ⟨σ, _, rfl⟩ := List.mem_map.mp (Val.allSyms_applySubst sub v_fresh ▸ hm); exact hcall.freshSym_ρ σ) k
  | @absEndSharedLoan S_a Ω_b h ℓ v hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub : (S_a.Ω.applySubst sub).lookup (h.applySubst sub) =
        some (.loanShr (sub.loan ℓ) (v.applySubst sub)) :=
      State.lookup_applySubst_of_eq hinj hlook
    have hupd_sub : (S_a.Ω.applySubst sub).update (h.applySubst sub) (v.applySubst sub) =
        some (Ω_b.applySubst sub) := State.update_applySubst hinj hupd
    have hnoBor_u := State.not_containsBorrowShrRes_union
      (State.not_containsBorrowShrRes_of_freshLoan (CallFrameSubst.freshLoan_of_lookup_loanShr_exact havoid hinv hlook))
      (State.not_containsBorrowShrRes_applySubst hinj hnoBor)
    exact StateRelEnv.absEndSharedLoan (S_l := S_f.union (S_a.applySubst sub))
      (by simp [hinAbs]) (State.lookup_union_right hdisj hlook_sub) hnoBor_u
      (State.update_union_right hdisj hlook_sub hupd_sub)
      (State.FreshLoan.union (by solve_borrow_f) (hfreshLoan.applySubst hinj))
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)
  | @absEndDupSharedBorrow S_a A ℓ τ₁ τ₂ pre suf hA hvals hloan huniq =>
    have hdisj := havoid.disjoint hdom
    change S_a.Ω.findAbs? _ = _ at hA
    have hA_u : (S_f.union (S_a.applySubst sub)).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      rw [EnvState.findAbs?, EnvState.union_Ω, EnvState.applySubst_Ω, RegionAbs.applySubst_absId,
        State.findAbs?_union_right (havoid.freshAbsId A.absId), State.findAbs?_applySubst hinj.absId, hA]; rfl
    have hvals' : (A.applySubst sub).vals =
        pre.map (Val.applySubst sub) ++ [.borrowShr (sub.loan ℓ) τ₁, .borrowShr (sub.loan ℓ) τ₂] ++
        suf.map (Val.applySubst sub) := by simp [RegionAbs.applySubst, hvals, Val.applySubst]
    obtain ⟨h_l, v_l, hlook_l⟩ := hloan
    have hloan_u : ∃ h_l' v_l', (S_f.union (S_a.applySubst sub)).lookup h_l' = some (.loanShr (sub.loan ℓ) v_l') :=
      ⟨h_l.applySubst sub, v_l.applySubst sub,
        State.lookup_union_right hdisj (State.lookup_applySubst_of_eq hinj hlook_l)⟩
    have huniq_u : (S_f.union (S_a.applySubst sub)).UniqueAbsAt (A.applySubst sub).absId := by
      rw [EnvState.UniqueAbsAt, EnvState.union_Ω, RegionAbs.applySubst_absId, State.uniqueAbsAt_union_right (havoid.freshAbsId A.absId)]
      exact (State.uniqueAbsAt_applySubst hinj S_a.Ω A.absId).mpr huniq
    have hstep := StateRelEnv.absEndDupSharedBorrow (S_l := S_f.union (S_a.applySubst sub)) hA_u hvals' hloan_u huniq_u
    simpa [EnvState.union, EnvState.applySubst, EnvState.stepTo, EnvState.stepTo_applySubst,
      State.applySubst_updateAbsVals hinj.absId, ← State.union_updateAbsVals_right (havoid.freshAbsId A.absId),
      RegionAbs.applySubst, Val.applySubst, List.map_append] using hstep
  | @reborrowSharedBorrow S_a Ω_mid Ω₂ Ω_end h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions hv?
      hloan hpart hfreshLoan hfreshAbs hupd hrew heval hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    have hstep₀ := StateRelEnv.reborrowSharedBorrow (absId := absId) (regions := regions)
      hloan hpart hfreshLoan hfreshAbs hupd hrew heval hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits
    have hS_b := hstep₀.preserves_wf hS₁
    have hdom_b : ∀ x : Var, (S_a.stepTo (Ω_end.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }) ((bindValSymsOptEnv v_fresh hv? S_a.ρ).set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) (.var x) = none ↔ S_l (.var x) = none :=
      fun x => (hstep₀.var_eq_none_iff x).symm.trans (hdom x)
    have hdisj := havoid.disjoint hdom
    have hloan_sub : (S_a.Ω.applySubst sub).lookup (h_loan.applySubst sub) =
        some (.loanShr (sub.loan ℓ₀) (v.applySubst sub)) :=
      State.lookup_applySubst_of_eq hinj hloan
    have hupd_sub : (S_a.Ω.applySubst sub).update (h_loan.applySubst sub)
        (.loanShr (sub.loan ℓ₀) (v_keep.applySubst sub)) =
        some (Ω_mid.applySubst sub) := State.update_applySubst hinj hupd
    have hloan_u := State.lookup_union_right hdisj hloan_sub
    have hupd_u := State.update_union_right hdisj hloan_sub hupd_sub
    have hfreshLoan_u := State.FreshLoan.union (by solve_borrow_f) (hfreshLoan.applySubst hinj)
    have hfreshAbs_u := State.FreshAbsId.union (havoid.freshAbsId absId) (hfreshAbs.applySubst hinj)
    have hdom_mid : ∀ x : Var, Ω_mid (.var x) = none ↔ S_l.Ω (.var x) = none :=
      fun x => (State.update_eq_none_iff hloan hupd (.var x)).trans (hdom x)
    have hrew_u := hrew.frame_applySubst_of_callFrame havoid hdom_mid
    have hdom₂ : ∀ x : Var, Ω₂ (.var x) = none ↔ S_l.Ω (.var x) = none :=
      fun x => (hrew.eq_none_iff (.var x)).symm.trans (hdom_mid x)
    have hrewSplits_u := hrewSplits.frame_applySubst_of_callFrame havoid hdom₂
    have heval_u := (heval.applySubst hinj (State.SharedLoansPreserved.of_wf hinj hS₁)).append_left S_f.ρ
      (State.lookup_union_right_of_disjointFrom (Hole.DisjointFrom.of_lookup_right hdisj hloan_sub))
      (fun id hr => (hcall.lookup?_root_f_none hdom hloan_sub id hr).2)
      (fun _ _ hf => havoid.findSharedLoanVal?_union_right hinv hS₁.uniqueLoanShr hf)
      (fun _ hs => hcall.sym_f_none_of_applySubst hs)
    have hnodupInner_u : (v.applySubst sub).allLoansShr.Nodup := by
      rw [Val.allLoansShr_applySubst]; exact nodup_map_of_injective hinj.loan hnodupInner
    have huniqInner_u : ∀ Ω_c', (S_f.Ω.union (S_a.Ω.applySubst sub)).update (h_loan.applySubst sub) (.lit .unit) = some Ω_c' →
        ∀ ℓ' ∈ (v.applySubst sub).allLoansShr,
          ¬ Ω_c'.containsLoanShr ℓ' ∧ ¬ Ω_c'.containsLoanMut ℓ' ∧ ¬ Ω_c'.containsBorrowMut ℓ' := by
      intro Ω_c' hupd_c' ℓ' hmem'
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hloan (.lit .unit)
      have hupd_c_sub := State.update_applySubst hinj hupd_c
      simp only [Val.applySubst] at hupd_c_sub
      rw [State.update_union_right hdisj hloan_sub hupd_c_sub] at hupd_c'
      injection hupd_c' with hEq; subst hEq
      obtain ⟨ℓ_in, hmem_in, rfl⟩ := List.mem_map.mp (Val.allLoansShr_applySubst sub v ▸ hmem')
      obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ_in hmem_in
      have hfresh_l : S_f.Ω.FreshLoan (sub.loan ℓ_in) := CallFrameSubst.freshLoan_of_lookup_loanShr havoid hinv hloan
        (by simp [Val.containsLoanShr, (Val.mem_allLoansShr_iff (v := v) (ℓ := ℓ_in)).mp hmem_in])
      exact ⟨State.not_containsLoanShr_union (State.not_containsLoanShr_of_freshLoan hfresh_l) (State.not_containsLoanShr_applySubst hinj h₁),
        State.not_containsLoanMut_union (State.not_containsLoanMut_of_freshLoan hfresh_l) (State.not_containsLoanMut_applySubst hinj h₂),
        State.not_containsBorrowMut_union (State.not_containsBorrowMut_of_freshLoan hfresh_l) (State.not_containsBorrowMut_applySubst hinj h₃)⟩
    have hfreshSplits_u : ∀ p ∈ splits.map (fun p => (sub.loan p.1, sub.loan p.2)),
        (S_f.union (S_a.applySubst sub)).FreshLoan p.2 := by
      intro p hp; obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
      exact State.FreshLoan.union (by solve_borrow_f) ((hfreshSplits p₀ hp₀).applySubst hinj)
    have hneSplits_u : ∀ p ∈ splits.map (fun p => (sub.loan p.1, sub.loan p.2)), p.2 ≠ sub.loan ℓ₁ := by
      intro p hp hEq; obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp; exact hneSplits p₀ hp₀ (hinj.loan hEq)
    have hnodupSplits_u : ((splits.map (fun p => (sub.loan p.1, sub.loan p.2))).map Prod.snd).Nodup := by
      have hcomp : Prod.snd ∘ (fun p : Loan × Loan => (sub.loan p.1, sub.loan p.2)) = sub.loan ∘ Prod.snd := rfl
      rw [List.map_map, hcomp, ← List.map_map]; exact nodup_map_of_injective hinj.loan hnodupSplits
    have hs₁ := StateRelEnv.reborrowSharedBorrow (S_l := S_f.union (S_a.applySubst sub)) (absId := sub.absId absId) (regions := regions)
      hloan_u (hpart.frame_applySubst_of_callFrame havoid) hfreshLoan_u hfreshAbs_u hupd_u hrew_u heval_u
      hnodupInner_u huniqInner_u (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)
      hfreshSplits_u hneSplits_u hnodupSplits_u hrewSplits_u
    refine hs₁.trans_envEquiv_union hcall hS_f hS_b hdom_b ?_ (fun k => ?_)
    · simp [EnvState.stepTo, State.applySubst_pushAbs, State.union_pushAbs_right,
        RegionAbs.applySubst, Val.applySubst, Val.applySubst_ty]
    · simp only [EnvState.stepTo, ← HLLCEnv.set_applySubst hinj, bindValSymsOptEnv_applySubst hinj,
        IdSubst.applyHLLCVar_backVar, EnvState.union_ρ, EnvState.applySubst_ρ]
      rw [← HLLCEnv.lookup?_append_set_of_none _ _ (hcall.freshAbsId_ρ absId) k]
      by_cases hk : k = backVar (sub.absId absId)
      · subst hk; simp
      · simp only [HLLCEnv.lookup?_set, hk, ↓reduceIte]
        exact bindValSymsOptEnv_lookup?_append _ _
          (fun σ' hm => by obtain ⟨σ, _, rfl⟩ := List.mem_map.mp (Val.allSyms_applySubst sub v_fresh ▸ hm); exact hcall.freshSym_ρ σ) k
  | @absClearValue S_a A v pre suf hA hplain hvals huniq =>
    change S_a.Ω.findAbs? _ = _ at hA
    have hA_u : (S_f.union (S_a.applySubst sub)).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      rw [EnvState.findAbs?, EnvState.union_Ω, EnvState.applySubst_Ω, RegionAbs.applySubst_absId,
        State.findAbs?_union_right (havoid.freshAbsId A.absId), State.findAbs?_applySubst hinj.absId, hA]; rfl
    have hvals' : (A.applySubst sub).vals =
        pre.map (Val.applySubst sub) ++ [v.applySubst sub] ++ suf.map (Val.applySubst sub) := by simp [RegionAbs.applySubst, hvals]
    have huniq_u : (S_f.union (S_a.applySubst sub)).UniqueAbsAt (A.applySubst sub).absId := by
      rw [EnvState.UniqueAbsAt, EnvState.union_Ω, RegionAbs.applySubst_absId, State.uniqueAbsAt_union_right (havoid.freshAbsId A.absId)]
      exact (State.uniqueAbsAt_applySubst hinj S_a.Ω A.absId).mpr huniq
    have hstep := StateRelEnv.absClearValue (S_l := S_f.union (S_a.applySubst sub)) hA_u (by simp [hplain]) hvals' huniq_u
    simpa [EnvState.union, EnvState.applySubst, EnvState.stepTo, EnvState.stepTo_applySubst,
      State.applySubst_updateAbsVals hinj.absId, ← State.union_updateAbsVals_right (havoid.freshAbsId A.absId),
      RegionAbs.applySubst, List.map_append] using hstep
  | @absDeconstructPair S_a A v₀ v₁ pre suf hA hvals hplain₀ hplain₁ huniq =>
    change S_a.Ω.findAbs? _ = _ at hA
    have hA_u : (S_f.union (S_a.applySubst sub)).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      rw [EnvState.findAbs?, EnvState.union_Ω, EnvState.applySubst_Ω, RegionAbs.applySubst_absId,
        State.findAbs?_union_right (havoid.freshAbsId A.absId), State.findAbs?_applySubst hinj.absId, hA]; rfl
    have hvals' : (A.applySubst sub).vals =
        pre.map (Val.applySubst sub) ++ [.pair (v₀.applySubst sub) (v₁.applySubst sub)] ++
        suf.map (Val.applySubst sub) := by simp [RegionAbs.applySubst, hvals, Val.applySubst]
    have huniq_u : (S_f.union (S_a.applySubst sub)).UniqueAbsAt (A.applySubst sub).absId := by
      rw [EnvState.UniqueAbsAt, EnvState.union_Ω, RegionAbs.applySubst_absId, State.uniqueAbsAt_union_right (havoid.freshAbsId A.absId)]
      exact (State.uniqueAbsAt_applySubst hinj S_a.Ω A.absId).mpr huniq
    have hstep := StateRelEnv.absDeconstructPair (S_l := S_f.union (S_a.applySubst sub)) hA_u hvals' (by simp [hplain₀]) (by simp [hplain₁]) huniq_u
    simpa [EnvState.union, EnvState.applySubst, EnvState.stepTo, EnvState.stepTo_applySubst,
      State.applySubst_updateAbsVals hinj.absId, ← State.union_updateAbsVals_right (havoid.freshAbsId A.absId),
      RegionAbs.applySubst, List.map_append] using hstep
  | @absDeconstructSum S_a A w v τ pre suf hA hw hvals hplain huniq =>
    change S_a.Ω.findAbs? _ = _ at hA
    have hA_u : (S_f.union (S_a.applySubst sub)).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      rw [EnvState.findAbs?, EnvState.union_Ω, EnvState.applySubst_Ω, RegionAbs.applySubst_absId,
        State.findAbs?_union_right (havoid.freshAbsId A.absId), State.findAbs?_applySubst hinj.absId, hA]; rfl
    have hw' : w.applySubst sub = .left (v.applySubst sub) τ ∨ w.applySubst sub = .right (v.applySubst sub) τ := by
      rcases hw with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    have hvals' : (A.applySubst sub).vals =
        pre.map (Val.applySubst sub) ++ [w.applySubst sub] ++ suf.map (Val.applySubst sub) := by simp [RegionAbs.applySubst, hvals]
    have huniq_u : (S_f.union (S_a.applySubst sub)).UniqueAbsAt (A.applySubst sub).absId := by
      rw [EnvState.UniqueAbsAt, EnvState.union_Ω, RegionAbs.applySubst_absId, State.uniqueAbsAt_union_right (havoid.freshAbsId A.absId)]
      exact (State.uniqueAbsAt_applySubst hinj S_a.Ω A.absId).mpr huniq
    have hstep := StateRelEnv.absDeconstructSum (S_l := S_f.union (S_a.applySubst sub)) hA_u hw' hvals' (by simp [hplain]) huniq_u
    simpa [EnvState.union, EnvState.applySubst, EnvState.stepTo, EnvState.stepTo_applySubst,
      State.applySubst_updateAbsVals hinj.absId, ← State.union_updateAbsVals_right (havoid.freshAbsId A.absId),
      RegionAbs.applySubst, List.map_append] using hstep
  | @anonValue S_a u v hv? hfreshAnon hclear heval =>
    have hstep₀ := StateRelEnv.anonValue hfreshAnon hclear heval
    have hS_b := hstep₀.preserves_wf hS₁
    have hdom_b : ∀ x : Var, (S_a.stepTo (S_a.Ω.set (.unnamed u) v) (S_a.ρ.setOpt (anonVar u) hv?)) (.var x) = none ↔ S_l (.var x) = none :=
      fun x => (hstep₀.var_eq_none_iff x).symm.trans (hdom x)
    have hfreshAnon_u : (S_f.union (S_a.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      have hfs : (S_a.Ω.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
        simpa [IdSubst.applyIdent, hfreshAnon] using S_a.Ω.applySubst_apply hinj (.unnamed u)
      simp [hfs, havoid.freshUnnamed u]
    have heval_u := (heval.applySubst hinj (State.SharedLoansPreserved.of_wf hinj hS₁)).append_left S_f.ρ
      (fun _ _ hf => havoid.findSharedLoanVal?_union_right hinv hS₁.uniqueLoanShr hf)
      (fun _ hs => hcall.sym_f_none_of_applySubst hs)
    have hs₁ := StateRelEnv.anonValue (S_l := S_f.union (S_a.applySubst sub)) hfreshAnon_u (by simp [hclear]) heval_u
    refine hs₁.trans_envEquiv_union hcall hS_f hS_b hdom_b ?_ (fun k => ?_)
    · simp [EnvState.stepTo, State.applySubst_set hinj, IdSubst.applyIdent_unnamed, State.union_set_right]
    · simp only [EnvState.stepTo, ← HLLCEnv.setOpt_applySubst hinj, IdSubst.applyHLLCVar_anonVar, EnvState.union_ρ, EnvState.applySubst_ρ]
      exact HLLCEnv.lookup?_append_setOpt_of_none _ _ (hcall.freshUnnamed_ρ u) k
  | @absPerm S_a A vals' hA hperm huniq =>
    have hstep₀ := StateRelEnv.absPerm hA hperm huniq
    have hS_b := hstep₀.preserves_wf hS₁
    have hdom_b : ∀ x : Var, (S_a.permAbsVals A vals') (.var x) = none ↔ S_l (.var x) = none :=
      fun x => (hstep₀.var_eq_none_iff x).symm.trans (hdom x)
    change S_a.Ω.findAbs? _ = _ at hA
    have hA_u : (S_f.union (S_a.applySubst sub)).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      rw [EnvState.findAbs?, EnvState.union_Ω, EnvState.applySubst_Ω, RegionAbs.applySubst_absId,
        State.findAbs?_union_right (havoid.freshAbsId A.absId), State.findAbs?_applySubst hinj.absId, hA]; rfl
    have huniq_u : (S_f.union (S_a.applySubst sub)).UniqueAbsAt (A.applySubst sub).absId := by
      rw [EnvState.UniqueAbsAt, EnvState.union_Ω, RegionAbs.applySubst_absId, State.uniqueAbsAt_union_right (havoid.freshAbsId A.absId)]
      exact (State.uniqueAbsAt_applySubst hinj S_a.Ω A.absId).mpr huniq
    have hs₁ := StateRelEnv.absPerm (S_l := S_f.union (S_a.applySubst sub)) hA_u (hperm.map (Val.applySubst sub)) huniq_u
    refine hs₁.trans_envEquiv_union hcall hS_f hS_b hdom_b ?_ (fun k => ?_)
    · rw [EnvState.permAbsVals_applySubst hinj]
      simp [EnvState.permAbsVals, EnvState.stepTo, RegionAbs.applySubst_absId,
        ← State.union_updateAbsVals_right (havoid.freshAbsId A.absId)]
    · rw [EnvState.permAbsVals_applySubst hinj]
      simp only [EnvState.permAbsVals, EnvState.stepTo, EnvState.union_ρ, EnvState.applySubst_ρ]
      exact applyAbsPermHLLC_lookup?_append _ hcall.noTmp_f (by simpa using hcall.freshAbsId_ρ A.absId) k
  | @substLoan S_a ℓ_new ℓ_old hfresh hvalid =>
    have hs₁ := StateRelEnv.substLoan (S_l := S_f.union (S_a.applySubst sub))
      (State.FreshLoan.union (by solve_borrow_f) (hfresh.applySubst hinj))
      ((hvalid.applySubst hinj).union_of_freshLoan (by solve_borrow_f))
    simpa [EnvState.union, EnvState.applySubst, EnvState.stepTo, EnvState.stepTo_applySubst,
      ← State.substLoan_applySubst hinj,
      State.union_substLoan_right (ℓ_old := sub.loan ℓ_old) (by solve_borrow_f)] using hs₁
  | @botCongr S_a Ω_b h τ₁ τ₂ hlook hupd hty huniq =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    exact StateRelEnv.botCongr (S_l := S_f.union (S_a.applySubst sub))
      (State.lookup_union_right hdisj hlook_sub)
      (State.update_union_right hdisj hlook_sub (State.update_applySubst hinj hupd)) hty
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)
  | @borrowCongr S_a Ω_b h ℓ τ₁ τ₂ v₁ v₂ hv hlook hupd hty huniq =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hv' : (v₁.applySubst sub = .borrowShr (sub.loan ℓ) τ₁ ∧ v₂.applySubst sub = .borrowShr (sub.loan ℓ) τ₂) ∨
        (v₁.applySubst sub = .borrowRes (sub.loan ℓ) τ₁ ∧ v₂.applySubst sub = .borrowRes (sub.loan ℓ) τ₂) := by
      rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨rfl, rfl⟩
    exact StateRelEnv.borrowCongr (S_l := S_f.union (S_a.applySubst sub)) hv'
      (State.lookup_union_right hdisj hlook_sub)
      (State.update_union_right hdisj hlook_sub (State.update_applySubst hinj hupd)) hty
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

theorem EvalOpEnv.var_none_iff {m : SymMode} {S₀ S₁ : EnvState} {op : Operand} {v : Val}
    (heval : EvalOpEnv m S₀ op v S₁) (x : Var) :
    S₁ (.var x) = none ↔ S₀ (.var x) = none :=
  heval.toEvalOp.var_none_iff x

theorem EvalRvalEnv.var_none_iff {m : SymMode} {S₀ S₁ : EnvState} {rv : Rval} {v : Val}
    (heval : EvalRvalEnv m S₀ rv v S₁) (x : Var) :
    S₁ (.var x) = none ↔ S₀ (.var x) = none :=
  heval.toEvalRval.var_none_iff x

theorem EvalArgsEnv.var_none_iff {m : SymMode} {S₀ S₁ : EnvState} {ops : List Operand} {vs : List Val}
    (hargs : EvalArgsEnv m S₀ ops vs S₁) (x : Var) :
    S₁ (.var x) = none ↔ S₀ (.var x) = none :=
  hargs.toEvalArgs.var_none_iff x

theorem CopyValEnv.frame_applySubst_of_callFrame {sub : IdSubst} {S_l S_f : EnvState}
    (hcall : CallFrameSubstEnv sub S_l S_f)
    {m : SymMode} {S : EnvState} {v v' : Val} {ρ' : HLLCEnv}
    (hcopy : CopyValEnv m S v v' ρ') :
    CopyValEnv m (S_f.unionLocal (S.applySubst sub))
      (v.applySubst sub) (v'.applySubst sub) (S_f.ρ.union (ρ'.applySubst sub)) := by
  have hinj := hcall.inj
  induction hcopy with
  | scalar S l =>
    exact CopyValEnv.scalar (S_f.unionLocal (S.applySubst sub)) l
  | sharedBorrow S ℓ τ =>
    exact CopyValEnv.sharedBorrow (S_f.unionLocal (S.applySubst sub)) (sub.loan ℓ) τ
  | sharedLoan _ ih => exact CopyValEnv.sharedLoan ih
  | sumLeft _ ih => exact CopyValEnv.sumLeft ih
  | sumRight _ ih => exact CopyValEnv.sumRight ih
  | pair _ _ hdisj ih₀ ih₁ =>
    refine CopyValEnv.pair ih₀ ih₁ (fun σ' h₀ => ?_)
    obtain ⟨σ, rfl, hσ₀⟩ := Val.containsSym_of_applySubst h₀
    rw [Val.containsSym_applySubst hinj.sym]
    exact hdisj σ hσ₀
  | @sym S σ σ' τ hv hm hfresh hlook_ρ =>
    have hlook_sub : (S.ρ.applySubst sub).lookup? (symVar (sub.sym σ)) = some (hv.applySubst sub) := by
      simpa [hlook_ρ] using HLLCEnv.lookup?_applySubst hinj S.ρ (symVar σ)
    have hlook_u : (S_f.unionLocal (S.applySubst sub)).ρ.lookup? (symVar (sub.sym σ)) =
        some (hv.applySubst sub) := by
      simp [EnvState.unionLocal_ρ, HLLCEnv.lookup?_union, hlook_sub]
    simp only [Val.applySubst, ← HLLCEnv.set_applySubst hinj, IdSubst.applyHLLCVar_symVar,
      HLLCEnv.union_set_right _ _ (hcall.freshSym_ρ σ')]
    exact CopyValEnv.sym hm (State.FreshSym.union (hcall.freshSym σ') (hfresh.applySubst hinj)) hlook_u

theorem EvalOpEnv.frame_applySubst_of_callFrame {sub : IdSubst} {S_l S_f : EnvState}
    (hcall : CallFrameSubstEnv sub S_l S_f)
    {m : SymMode} {S₀ S₁ : EnvState} {op : Operand} {v : Val}
    (heval : EvalOpEnv m S₀ op v S₁)
    (hdom : ∀ x : Var, S₀ (.var x) = none ↔ S_l (.var x) = none)
    (hinv : ∀ ℓ, ¬ S_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ S₀.Ω) :
    EvalOpEnv m (S_f.unionLocal (S₀.applySubst sub)) op (v.applySubst sub)
      (S_f.unionLocal (S₁.applySubst sub)) := by
  have havoid := hcall.toCallFrameSubst
  have hinj := hcall.inj
  have hvar := hcall.var_eq
  induction heval with
  | @move S Ω' p h v hres hlook hvalid hupd hsize =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hupd_sub := State.update_applySubst hinj hupd
    exact EvalOpEnv.move ((hres.applySubst_idVar hinj hvar).frame_left hdisj)
      (State.lookup_union_right hdisj hlook_sub) (by simpa using hvalid)
      (State.update_union_right hdisj hlook_sub hupd_sub) (by simpa using hsize)
  | @copy S p v v' ρ' hread hcopy =>
    have hdisj := havoid.disjoint hdom
    exact EvalOpEnv.copy ((hread.applySubst_idVar hinj hvar).frame_left hdisj)
      (hcopy.frame_applySubst_of_callFrame hcall)
  | const l => exact EvalOpEnv.const l
  | sumLeft _ ih => exact EvalOpEnv.sumLeft (ih hdom hinv)
  | sumRight _ ih => exact EvalOpEnv.sumRight (ih hdom hinv)
  | @pair S₀ S₁ S₂ op₀ op₁ v₀ v₁ heval₀ _ hdisj_sym ih₀ ih₁ =>
    have hdom₁ : ∀ x : Var, S₁ (.var x) = none ↔ S_l (.var x) = none :=
      fun x => (heval₀.var_none_iff x).trans (hdom x)
    refine EvalOpEnv.pair (ih₀ hdom hinv)
      (ih₁ hdom₁ (fun ℓ hnot => ExtBorrowInv.of_evalOpEnv heval₀ (hinv ℓ hnot))) (fun σ' hv₀ henv => ?_)
    obtain ⟨σ, rfl, hσ₀⟩ := Val.containsSym_of_applySubst hv₀
    rw [Val.containsSym_applySubst hinj.sym]
    refine hdisj_sym σ hσ₀ (fun id w hid => ?_)
    have happ := S₁.Ω.applySubst_apply hinj id
    rw [hid, Option.map_some] at happ
    simpa [Val.containsSym_applySubst hinj.sym] using henv _ _ (State.union_apply_of_right_some happ)

theorem SharedLoanStepEnv.frame_applySubst_of_callFrame {sub : IdSubst} {S_l S_f : EnvState}
    (hcall : CallFrameSubstEnv sub S_l S_f)
    {S : EnvState} {v v' : Val} {ℓ : Loan}
    (hstep : SharedLoanStepEnv S v v' ℓ)
    (hinv : ∀ ℓ, ¬ S_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ S.Ω) :
    SharedLoanStepEnv (S_f.unionLocal (S.applySubst sub)) (v.applySubst sub) (v'.applySubst sub) (sub.loan ℓ) :=
  SharedLoanStep.frame_applySubst_of_callFrame hcall.toCallFrameSubst hstep hinv

private theorem EvalVal.union_right_of_isIntOrSymInt {Ω₁ Ω₂ : State} {ρ₁ ρ₂ : HLLCEnv}
    {v : Val} {hv? : Option HLLC.Val} (hv : v.isIntOrSymInt = Bool.true)
    (hsym : ∀ σ, v.containsSym σ = Bool.true → ρ₁.lookup? (symVar σ) = none)
    (hev : EvalVal Ω₂ ρ₂ v hv?) :
    EvalVal (Ω₁.union Ω₂) (ρ₁.union ρ₂) v hv? := by
  cases v <;> simp [Val.isIntOrSymInt] at hv
  case lit l => cases hev; exact .lit l
  case sym σ τ =>
    cases hev
    have hlk : (ρ₁.union ρ₂).lookup? (symVar σ) = ρ₂.lookup? (symVar σ) := by
      simp [HLLCEnv.lookup?_union, hsym σ (by simp [Val.containsSym])]
    rw [← hlk]; exact .sym σ τ

theorem EvalRvalEnv.frame_applySubst_of_callFrame {sub : IdSubst} {S_l S_f : EnvState}
    (hcall : CallFrameSubstEnv sub S_l S_f)
    {m : SymMode} {S₀ S₁ : EnvState} {rv : Rval} {v : Val}
    (heval : EvalRvalEnv m S₀ rv v S₁)
    (hdom : ∀ x : Var, S₀ (.var x) = none ↔ S_l (.var x) = none)
    (hinv : ∀ ℓ, ¬ S_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ S₀.Ω) :
    EvalRvalEnv m (S_f.unionLocal (S₀.applySubst sub)) rv (v.applySubst sub)
      (S_f.unionLocal (S₁.applySubst sub)) := by
  have havoid := hcall.toCallFrameSubst
  have hinj := hcall.inj
  have hvar := hcall.var_eq
  cases heval with
  | op hop => exact EvalRvalEnv.op (hop.frame_applySubst_of_callFrame hcall hdom hinv)
  | mutBorrow hres hlook hvalid hfresh hupd hsize hty =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    exact EvalRvalEnv.mutBorrow ((hres.applySubst_idVar hinj hvar).frame_left hdisj)
      (State.lookup_union_right hdisj hlook_sub) (by simpa using hvalid)
      (State.FreshLoan.union (by solve_borrow_f) (hfresh.applySubst hinj))
      (State.update_union_right hdisj hlook_sub (State.update_applySubst hinj hupd))
      (by simpa using hsize) (by simpa using hty)
  | sharedBorrow hres hlook hvalid hloan hupd huniq =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    simpa [EnvState.stepTo, EnvState.unionLocal, Val.applySubst, Val.applySubst_ty] using
      EvalRvalEnv.sharedBorrow (S := S_f.unionLocal (S₀.applySubst sub))
        ((hres.applySubst_idVar hinj hvar).frame_left hdisj)
        (State.lookup_union_right hdisj hlook_sub) (by simpa using hvalid)
        (hloan.frame_applySubst_of_callFrame hcall hinv)
        (State.update_union_right hdisj hlook_sub (State.update_applySubst hinj hupd))
        (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)
  | reservedBorrow hres hlook hvalid hloan hupd =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    simpa [EnvState.stepTo, EnvState.unionLocal, Val.applySubst, Val.applySubst_ty] using
      EvalRvalEnv.reservedBorrow (S := S_f.unionLocal (S₀.applySubst sub))
        ((hres.applySubst_idVar hinj hvar).frame_left hdisj)
        (State.lookup_union_right hdisj hlook_sub) (by simpa using hvalid)
        (hloan.frame_applySubst_of_callFrame hcall hinv)
        (State.update_union_right hdisj hlook_sub (State.update_applySubst hinj hupd))
  | unOpNeg hop => exact EvalRvalEnv.unOpNeg (hop.frame_applySubst_of_callFrame hcall hdom hinv)
  | unOpNot hop => exact EvalRvalEnv.unOpNot (hop.frame_applySubst_of_callFrame hcall hdom hinv)
  | binOpAdd h₀ h₁ =>
    exact EvalRvalEnv.binOpAdd (h₀.frame_applySubst_of_callFrame hcall hdom hinv)
      (h₁.frame_applySubst_of_callFrame hcall (fun x => (h₀.var_none_iff x).trans (hdom x))
        (fun ℓ hnot => ExtBorrowInv.of_evalOpEnv h₀ (hinv ℓ hnot)))
  | binOpSub h₀ h₁ =>
    exact EvalRvalEnv.binOpSub (h₀.frame_applySubst_of_callFrame hcall hdom hinv)
      (h₁.frame_applySubst_of_callFrame hcall (fun x => (h₀.var_none_iff x).trans (hdom x))
        (fun ℓ hnot => ExtBorrowInv.of_evalOpEnv h₀ (hinv ℓ hnot)))
  | binOpMul h₀ h₁ =>
    exact EvalRvalEnv.binOpMul (h₀.frame_applySubst_of_callFrame hcall hdom hinv)
      (h₁.frame_applySubst_of_callFrame hcall (fun x => (h₀.var_none_iff x).trans (hdom x))
        (fun ℓ hnot => ExtBorrowInv.of_evalOpEnv h₀ (hinv ℓ hnot)))
  | binOpLe h₀ h₁ =>
    exact EvalRvalEnv.binOpLe (h₀.frame_applySubst_of_callFrame hcall hdom hinv)
      (h₁.frame_applySubst_of_callFrame hcall (fun x => (h₀.var_none_iff x).trans (hdom x))
        (fun ℓ hnot => ExtBorrowInv.of_evalOpEnv h₀ (hinv ℓ hnot)))
  | binOpEq h₀ h₁ =>
    exact EvalRvalEnv.binOpEq (h₀.frame_applySubst_of_callFrame hcall hdom hinv)
      (h₁.frame_applySubst_of_callFrame hcall (fun x => (h₀.var_none_iff x).trans (hdom x))
        (fun ℓ hnot => ExtBorrowInv.of_evalOpEnv h₀ (hinv ℓ hnot)))
  | @unOpNegSym S' o σ σ' hm hop hfresh =>
    have hop_u := hop.frame_applySubst_of_callFrame hcall hdom hinv
    have hfresh_u := State.FreshSym.union (hcall.freshSym σ') (hfresh.applySubst hinj)
    have hlook : (S_f.unionLocal (S'.applySubst sub)).ρ.lookup? (symVar (sub.sym σ)) =
        (S'.ρ.lookup? (symVar σ)).map (HLLC.Val.applySubst sub) := by
      rw [EnvState.unionLocal_ρ, HLLCEnv.lookup?_union, hcall.freshSym_ρ σ, Option.or_none,
        EnvState.applySubst_ρ, ← IdSubst.applyHLLCVar_symVar]
      exact HLLCEnv.lookup?_applySubst hinj S'.ρ (symVar σ)
    have hstep := EvalRvalEnv.unOpNegSym hm hop_u hfresh_u
    rw [hlook] at hstep
    simp only [Val.applySubst, EnvState.stepTo_applySubst, EnvState.unionLocal_stepTo_right,
      ← HLLCEnv.set_applySubst hinj, IdSubst.applyHLLCVar_symVar,
      HLLCEnv.union_set_right _ _ (hcall.freshSym_ρ σ')]
    cases h_lk : S'.ρ.lookup? (symVar σ) with
    | none => rw [h_lk] at hstep; simpa [EnvState.stepTo, defaultHLLCVal_applySubst] using hstep
    | some w =>
      rw [h_lk] at hstep; simp only [Option.map_some, HLLC.Val.applySubst, HLLC.evalUnOp_renameVars] at hstep ⊢
      cases h_op : HLLC.evalUnOp .neg w <;> simpa [EnvState.stepTo, h_op, HLLC.Val.applySubst, defaultHLLCVal_applySubst] using hstep
  | @unOpNotSym S' o σ σ' hm hop hfresh =>
    have hop_u := hop.frame_applySubst_of_callFrame hcall hdom hinv
    have hfresh_u := State.FreshSym.union (hcall.freshSym σ') (hfresh.applySubst hinj)
    have hlook : (S_f.unionLocal (S'.applySubst sub)).ρ.lookup? (symVar (sub.sym σ)) =
        (S'.ρ.lookup? (symVar σ)).map (HLLC.Val.applySubst sub) := by
      rw [EnvState.unionLocal_ρ, HLLCEnv.lookup?_union, hcall.freshSym_ρ σ, Option.or_none,
        EnvState.applySubst_ρ, ← IdSubst.applyHLLCVar_symVar]
      exact HLLCEnv.lookup?_applySubst hinj S'.ρ (symVar σ)
    have hstep := EvalRvalEnv.unOpNotSym hm hop_u hfresh_u
    rw [hlook] at hstep
    simp only [Val.applySubst, EnvState.stepTo_applySubst, EnvState.unionLocal_stepTo_right,
      ← HLLCEnv.set_applySubst hinj, IdSubst.applyHLLCVar_symVar,
      HLLCEnv.union_set_right _ _ (hcall.freshSym_ρ σ')]
    cases h_lk : S'.ρ.lookup? (symVar σ) with
    | none => rw [h_lk] at hstep; simpa [EnvState.stepTo, defaultHLLCVal_applySubst] using hstep
    | some w =>
      rw [h_lk] at hstep; simp only [Option.map_some, HLLC.Val.applySubst, HLLC.evalUnOp_renameVars] at hstep ⊢
      cases h_op : HLLC.evalUnOp .not w <;> simpa [EnvState.stepTo, h_op, HLLC.Val.applySubst, defaultHLLCVal_applySubst] using hstep
  | @binOpArithSym S₁ S₂ bop o₀ o₁ v₀ v₁ σ' hv₀? hv₁? hm hbop h₀ h₁ hv₀ hv₁ hsym hfresh hev₀ hev₁ =>
    have h₀_u := h₀.frame_applySubst_of_callFrame hcall hdom hinv
    have h₁_u := h₁.frame_applySubst_of_callFrame hcall (fun x => (h₀.var_none_iff x).trans (hdom x))
      (fun ℓ hnot => ExtBorrowInv.of_evalOpEnv h₀ (hinv ℓ hnot))
    have hev₀_u := EvalVal.union_right_of_isIntOrSymInt (Ω₁ := S_f.Ω) (by simpa using hv₀)
      (fun σ' hc => by obtain ⟨σ, rfl, _⟩ := Val.containsSym_of_applySubst hc; exact hcall.freshSym_ρ σ)
      (hev₀.applySubst_of_isIntOrSymInt hinj hv₀)
    have hev₁_u := EvalVal.union_right_of_isIntOrSymInt (Ω₁ := S_f.Ω) (by simpa using hv₁)
      (fun σ' hc => by obtain ⟨σ, rfl, _⟩ := Val.containsSym_of_applySubst hc; exact hcall.freshSym_ρ σ)
      (hev₁.applySubst_of_isIntOrSymInt hinj hv₁)
    have hstep := EvalRvalEnv.binOpArithSym hm hbop h₀_u h₁_u
      (by simpa using hv₀) (by simpa using hv₁) (by simpa using hsym)
      (State.FreshSym.union (hcall.freshSym σ') (hfresh.applySubst hinj)) hev₀_u hev₁_u
    simp only [Val.applySubst, EnvState.stepTo_applySubst, EnvState.unionLocal_stepTo_right,
      ← HLLCEnv.set_applySubst hinj, IdSubst.applyHLLCVar_symVar,
      HLLCEnv.union_set_right _ _ (hcall.freshSym_ρ σ')]
    cases hv₀? <;> cases hv₁? <;> try (simpa [EnvState.stepTo, defaultHLLCVal_applySubst] using hstep)
    rename_i w₀ w₁
    simp only [Option.map_some, HLLC.Val.applySubst, HLLC.evalBinOp_renameVars] at hstep ⊢
    cases h_op : HLLC.evalBinOp (translateBinOp bop) w₀ w₁ <;>
      simpa [EnvState.stepTo, h_op, HLLC.Val.applySubst, defaultHLLCVal_applySubst] using hstep
  | @binOpCmpSym S₁ S₂ bop o₀ o₁ v₀ v₁ σ' hv₀? hv₁? hm hbop h₀ h₁ hv₀ hv₁ hsym hfresh hev₀ hev₁ =>
    have h₀_u := h₀.frame_applySubst_of_callFrame hcall hdom hinv
    have h₁_u := h₁.frame_applySubst_of_callFrame hcall (fun x => (h₀.var_none_iff x).trans (hdom x))
      (fun ℓ hnot => ExtBorrowInv.of_evalOpEnv h₀ (hinv ℓ hnot))
    have hev₀_u := EvalVal.union_right_of_isIntOrSymInt (Ω₁ := S_f.Ω) (by simpa using hv₀)
      (fun σ' hc => by obtain ⟨σ, rfl, _⟩ := Val.containsSym_of_applySubst hc; exact hcall.freshSym_ρ σ)
      (hev₀.applySubst_of_isIntOrSymInt hinj hv₀)
    have hev₁_u := EvalVal.union_right_of_isIntOrSymInt (Ω₁ := S_f.Ω) (by simpa using hv₁)
      (fun σ' hc => by obtain ⟨σ, rfl, _⟩ := Val.containsSym_of_applySubst hc; exact hcall.freshSym_ρ σ)
      (hev₁.applySubst_of_isIntOrSymInt hinj hv₁)
    have hstep := EvalRvalEnv.binOpCmpSym hm hbop h₀_u h₁_u
      (by simpa using hv₀) (by simpa using hv₁) (by simpa using hsym)
      (State.FreshSym.union (hcall.freshSym σ') (hfresh.applySubst hinj)) hev₀_u hev₁_u
    simp only [Val.applySubst, EnvState.stepTo_applySubst, EnvState.unionLocal_stepTo_right,
      ← HLLCEnv.set_applySubst hinj, IdSubst.applyHLLCVar_symVar,
      HLLCEnv.union_set_right _ _ (hcall.freshSym_ρ σ')]
    cases hv₀? <;> cases hv₁? <;> try (simpa [EnvState.stepTo, defaultHLLCVal_applySubst] using hstep)
    rename_i w₀ w₁
    simp only [Option.map_some, HLLC.Val.applySubst, HLLC.evalBinOp_renameVars] at hstep ⊢
    cases h_op : HLLC.evalBinOp (translateBinOp bop) w₀ w₁ <;>
      simpa [EnvState.stepTo, h_op, HLLC.Val.applySubst, defaultHLLCVal_applySubst] using hstep

theorem EvalArgsEnv.frame_applySubst_of_callFrame {sub : IdSubst} {S_l S_f : EnvState}
    (hcall : CallFrameSubstEnv sub S_l S_f) {m : SymMode} {S S' : EnvState}
    {ops : List Operand} {vs : List Val}
    (hargs : EvalArgsEnv m S ops vs S')
    (hdom : ∀ x : Var, S (.var x) = none ↔ S_l (.var x) = none)
    (hinv : ∀ ℓ, ¬ S_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ S.Ω) :
    EvalArgsEnv m (S_f.unionLocal (S.applySubst sub)) ops (vs.map (Val.applySubst sub))
      (S_f.unionLocal (S'.applySubst sub)) := by
  induction hargs with
  | nil S => exact EvalArgsEnv.nil _
  | cons hhead _ ih =>
    exact EvalArgsEnv.cons (hhead.frame_applySubst_of_callFrame hcall hdom hinv)
      (ih (fun x => (hhead.var_none_iff x).trans (hdom x))
        (fun ℓ hnot => ExtBorrowInv.of_evalOpEnv hhead (hinv ℓ hnot)))

theorem ReleaseAbsValsHLLC.frame_applySubst_of_callFrame {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : CallFrameSubst sub Ω_l Ω_f)
    {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) :
    ReleaseAbsValsHLLC (Ω_f.union (Ω.applySubst sub)) (vs.map (Val.applySubst sub))
      (Ω_f.union (Ω'.applySubst sub))
      (pairs.map (fun (u, σ, τ) => (sub.unnamed u, sub.sym σ, τ)))
      (shrPairs.map (fun (u, ℓ, τ) => (sub.unnamed u, sub.loan ℓ, τ))) := by
  have hinj := havoid.inj
  induction hrel with
  | nil Ω => exact ReleaseAbsValsHLLC.nil _
  | plain hplain _ ih => exact ReleaseAbsValsHLLC.plain (by simpa using hplain) ih
  | @sharedBorrow Ω Ω' ℓ τ vs u pairs shrPairs hfresh _ ih =>
    have hfresh_u : (Ω_f.union (Ω.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      rw [State.union_apply, havoid.freshUnnamed u]
      simpa [IdSubst.applyIdent, hfresh] using Ω.applySubst_apply hinj (.unnamed u)
    rw [State.applySubst_set hinj, IdSubst.applyIdent_unnamed, State.union_set_right] at ih
    exact ReleaseAbsValsHLLC.sharedBorrow hfresh_u ih
  | @mutBorrow Ω Ω' ℓ v' vs u σ τ pairs shrPairs hfreshAnon hfreshSym _ hsize hty hv' ih =>
    have hfreshAnon_u : (Ω_f.union (Ω.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      rw [State.union_apply, havoid.freshUnnamed u]
      simpa [IdSubst.applyIdent, hfreshAnon] using Ω.applySubst_apply hinj (.unnamed u)
    have hfreshSym_u := State.FreshSym.union (havoid.freshSym σ) (hfreshSym.applySubst hinj)
    rw [State.applySubst_set hinj, IdSubst.applyIdent_unnamed, State.union_set_right] at ih
    exact ReleaseAbsValsHLLC.mutBorrow hfreshAnon_u hfreshSym_u ih
      (by simpa using hsize) (by simpa [Val.applySubst_ty] using hty) (by simpa using hv')

private theorem holeToExprHLLC_hasFreeExprVar {h : Hole} {e : HLLC.Expr} {z : Var}
    (he : holeToExprHLLC h = some e) (hf : e.hasFreeExprVar z = Bool.true) :
    ∃ id, h.rootIdent? = some id ∧ z = identToHLLC id := by
  induction h generalizing e with
  | id id =>
    simp only [holeToExprHLLC, Option.some.injEq] at he; subst he
    simp only [HLLC.Expr.hasFreeExprVar, beq_iff_eq] at hf
    exact ⟨id, rfl, hf.symm⟩
  | abs _ _ => simp [holeToExprHLLC] at he
  | step h δ ih =>
    cases δ with
    | fst | snd =>
      simp only [holeToExprHLLC, Option.map_eq_some_iff] at he
      obtain ⟨e₀, he₀, rfl⟩ := he; exact ih he₀ hf
    | borrowMut | loanShr => exact ih he hf
    | left | right =>
      simp only [holeToExprHLLC, Option.map_eq_some_iff] at he
      obtain ⟨e₀, he₀, rfl⟩ := he
      by_cases hz : z = tmpVar 0
      · subst hz; exact ih he₀ (by simpa [HLLC.Expr.hasFreeExprVar] using hf)
      · exact ih he₀ (by simpa [HLLC.Expr.hasFreeExprVar, hz, Ne.symm hz] using hf)

private theorem Val.containsSym_stripLoans (w : Val) (σ : SymId) :
    w.stripLoans.containsSym σ = w.containsSym σ := by
  induction w with
  | loanShr _ _ ih => exact ih
  | _ => rfl

private theorem holeToExprStateHLLC_hasFreeExprVar {Ω : State} {h : Hole} {e : HLLC.Expr} {z : Var}
    (he : holeToExprStateHLLC Ω h = some e) (hf : e.hasFreeExprVar z = Bool.true) :
    (∃ id, h.rootIdent? = some id ∧ z = identToHLLC id) ∨ (∃ σ, Ω.containsSym σ ∧ z = symVar σ) := by
  unfold holeToExprStateHLLC at he
  cases hlook : Ω.lookup h with
  | none => rw [hlook] at he; simp at he
  | some w =>
    rw [hlook, Option.map_some] at he
    generalize hstrip : w.stripLoans = u at he
    have hsym_case : ∀ σ, u.containsSym σ = Bool.true → e = .var (symVar σ) →
        (∃ id, h.rootIdent? = some id ∧ z = identToHLLC id) ∨ (∃ σ, Ω.containsSym σ ∧ z = symVar σ) := by
      intro σ huc rfl
      simp only [HLLC.Expr.hasFreeExprVar, beq_iff_eq] at hf
      exact .inr ⟨σ, EnvState.containsSym_of_lookup hlook
        (by rwa [← Val.containsSym_stripLoans, hstrip]), hf.symm⟩
    cases u with
    | sym σ _ => cases he; exact hsym_case σ (by simp [Val.containsSym]) rfl
    | borrowMut _ inner =>
      cases inner with
      | sym σ _ => cases he; exact hsym_case σ (by simp [Val.containsSym]) rfl
      | _ => exact .inl (holeToExprHLLC_hasFreeExprVar he hf)
    | bot _ | loanMut _ _ => simp at he
    | _ => exact .inl (holeToExprHLLC_hasFreeExprVar he hf)

private theorem TranslateValHLLC.hasFreeExprVar {Ω : State} {v : Val} {e : HLLC.Expr} {z : Var}
    (htr : TranslateValHLLC Ω v e) (hf : e.hasFreeExprVar z = Bool.true) :
    ∃ σ, (v.containsSym σ = Bool.true ∨ Ω.containsSym σ) ∧ z = symVar σ := by
  induction htr with
  | lit _ | bot _ | loanMut _ _ | ignored _ => simp [HLLC.Expr.hasFreeExprVar] at hf
  | sym σ _ =>
    simp only [HLLC.Expr.hasFreeExprVar, beq_iff_eq] at hf
    exact ⟨σ, .inl (by simp [Val.containsSym]), hf.symm⟩
  | pair _ _ ih₀ ih₁ =>
    simp only [HLLC.Expr.hasFreeExprVar, Bool.or_eq_true] at hf
    rcases hf with h₀ | h₁
    · obtain ⟨σ, hc, rfl⟩ := ih₀ h₀; exact ⟨σ, hc.imp_left (by simp [Val.containsSym, ·]), rfl⟩
    · obtain ⟨σ, hc, rfl⟩ := ih₁ h₁; exact ⟨σ, hc.imp_left (by simp [Val.containsSym, ·]), rfl⟩
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih hf
  | borrowShr _ hfind _ ih | borrowRes _ hfind _ ih =>
    obtain ⟨σ, hc, rfl⟩ := ih hf
    exact ⟨σ, .inr (hc.elim (EnvState.containsSym_of_findSharedLoanVal? hfind) id), rfl⟩

private theorem HoleOrValToExprHLLC.hasFreeExprVar {Ω : State} {h : Hole} {v : Val} {e : HLLC.Expr} {z : Var}
    (hhv : HoleOrValToExprHLLC Ω h v e) (hf : e.hasFreeExprVar z = Bool.true) :
    (∃ id, h.rootIdent? = some id ∧ z = identToHLLC id) ∨
    (∃ σ, (v.containsSym σ = Bool.true ∨ Ω.containsSym σ) ∧ z = symVar σ) := by
  cases hhv with
  | someHole hs =>
    exact (holeToExprStateHLLC_hasFreeExprVar hs hf).imp_right
      (fun ⟨σ, hc, hz⟩ => ⟨σ, .inr hc, hz⟩)
  | noneHole _ htr => exact .inr (htr.hasFreeExprVar hf)

private theorem mkTupleExpr_hasFreeExprVar {es : List HLLC.Expr} {z : Var}
    (hf : (mkTupleExpr es).hasFreeExprVar z = Bool.true) :
    ∃ e ∈ es, e.hasFreeExprVar z = Bool.true := by
  induction es with
  | nil => simp [mkTupleExpr, HLLC.Expr.hasFreeExprVar] at hf
  | cons e rest ih =>
    cases rest with
    | nil => exact ⟨e, .head _, hf⟩
    | cons _ _ =>
      simp only [mkTupleExpr, HLLC.Expr.hasFreeExprVar, Bool.or_eq_true] at hf
      rcases hf with he | hr
      · exact ⟨e, .head _, he⟩
      · obtain ⟨e', hm, he'⟩ := ih hr; exact ⟨e', .tail _ hm, he'⟩

private theorem letIn_hasFreeExprVar {b z : Var} {e₁ e₂ : HLLC.Expr}
    (hf : (HLLC.Expr.letIn b e₁ e₂).hasFreeExprVar z = Bool.true) :
    e₁.hasFreeExprVar z = Bool.true ∨ (z ≠ b ∧ e₂.hasFreeExprVar z = Bool.true) := by
  by_cases hzb : z = b
  · subst hzb; exact .inl (by simpa [HLLC.Expr.hasFreeExprVar] using hf)
  · simp only [HLLC.Expr.hasFreeExprVar, Ne.symm hzb, beq_iff_eq, ↓reduceIte, Bool.or_eq_true] at hf
    exact hf.imp_right (⟨hzb, ·⟩)

private theorem letTuple_hasFreeExprVar {xs : List Var} {e_tup body : HLLC.Expr} {tmpBase : Nat} {z : Var}
    (hf : (letTuple xs e_tup body tmpBase).hasFreeExprVar z = Bool.true) :
    e_tup.hasFreeExprVar z = Bool.true ∨ body.hasFreeExprVar z = Bool.true := by
  induction xs generalizing e_tup tmpBase with
  | nil => exact (letIn_hasFreeExprVar hf).imp_right And.right
  | cons x rest ih =>
    cases rest with
    | nil => exact (letIn_hasFreeExprVar hf).imp_right And.right
    | cons y ys =>
      rcases letIn_hasFreeExprVar hf with he | ⟨hzt, h2⟩
      · exact .inl he
      · rcases letIn_hasFreeExprVar h2 with hfst | ⟨_, h3⟩
        · simp only [HLLC.Expr.hasFreeExprVar, beq_iff_eq] at hfst; exact absurd hfst.symm hzt
        · rcases ih h3 with hsnd | hbody
          · simp only [HLLC.Expr.hasFreeExprVar, beq_iff_eq] at hsnd; exact absurd hsnd.symm hzt
          · exact .inr hbody

private theorem lookupLoanExpr_hasFreeExprVar {table : List ((Loan × HLLC.Ty) × HLLC.Expr)}
    {p : Loan × HLLC.Ty} {z : Var}
    (hf : (lookupLoanExpr table p).hasFreeExprVar z = Bool.true) :
    ∃ q e, (q, e) ∈ table ∧ e.hasFreeExprVar z = Bool.true := by
  induction table with
  | nil => simp [lookupLoanExpr, HLLC.Expr.hasFreeExprVar] at hf
  | cons hd tl ih =>
    rcases hd with ⟨q, e⟩
    unfold lookupLoanExpr at hf; simp only [List.findSome?] at hf
    by_cases hqp : q == p
    · simp only [hqp, ↓reduceIte] at hf; exact ⟨q, e, .head _, hf⟩
    · simp only [hqp, Bool.false_eq_true, ↓reduceIte] at hf
      obtain ⟨q', e', hm, he'⟩ := ih hf; exact ⟨q', e', .tail _ hm, he'⟩

private theorem mkReorgEndMutClosureBody_hasFreeExprVar {absId : AbsId} {A A' : RegionAbs}
    {ℓ : Loan} {τ : Ty} {e_v : HLLC.Expr} {z : Var}
    (hf : (mkReorgEndMutClosureBody absId A A' ℓ τ e_v).hasFreeExprVar z = Bool.true) :
    z = backVar absId ∨ (∃ idx, z = tmpVar idx) ∨ e_v.hasFreeExprVar z = Bool.true := by
  rcases letTuple_hasFreeExprVar hf with hscrut | happ
  · simp only [HLLC.Expr.hasFreeExprVar, beq_iff_eq] at hscrut; exact .inr (.inl ⟨0, hscrut.symm⟩)
  · simp only [HLLC.Expr.hasFreeExprVar, Bool.or_eq_true, beq_iff_eq] at happ
    rcases happ with hback | hargs
    · exact .inl hback.symm
    · obtain ⟨e_arg, hmem_arg, hf_arg⟩ := mkTupleExpr_hasFreeExprVar hargs
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hmem_arg
      obtain ⟨q, e_t, hmem_t, hf_t⟩ := lookupLoanExpr_hasFreeExprVar hf_arg
      rcases List.mem_cons.mp hmem_t with hhead | htail
      · cases hhead; exact .inr (.inr hf_t)
      · obtain ⟨⟨_, x⟩, hzip, hEq⟩ := List.mem_map.mp htail
        cases hEq
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp (List.of_mem_zip hzip).2
        simp only [HLLC.Expr.hasFreeExprVar, beq_iff_eq] at hf_t
        exact .inr (.inl ⟨1 + j, hf_t.symm⟩)

private theorem ApplyReorgEndMutEnv.union_right {Ω₁ Ω₂ Ω₂' : State} {h_loan h_borrow : Hole}
    {ℓ : Loan} {τ : Ty} {v : Val} {ρ₁ ρ₂ ρ₂' : HLLCEnv}
    (happ : ApplyReorgEndMutEnv Ω₂ Ω₂' h_loan h_borrow ℓ τ v ρ₂ ρ₂')
    (hfreshAbs : ∀ absId idx, h_loan.root = .abs absId idx →
      Ω₁.FreshAbsId absId ∧ ρ₁.lookup? (backVar absId) = none)
    (hnoTmp₁ : ρ₁.NoTmpVars)
    (hlook_bor : (Ω₁.union Ω₂).lookup h_borrow = Ω₂.lookup h_borrow)
    (hroot_loan : ∀ id, h_loan.rootIdent? = some id → ρ₁.lookup? (identToHLLC id) = none)
    (hroot_bor : ∀ id, h_borrow.rootIdent? = some id → ρ₁.lookup? (identToHLLC id) = none)
    (hsh : ∀ ℓ₀ w, Ω₂.findSharedLoanVal? ℓ₀ = some w → (Ω₁.union Ω₂).findSharedLoanVal? ℓ₀ = some w)
    (hsym : ∀ σ, (v.containsSym σ = Bool.true ∨ Ω₂.containsSym σ) → ρ₁.lookup? (symVar σ) = none) :
    ApplyReorgEndMutEnv (Ω₁.union Ω₂) (Ω₁.union Ω₂') h_loan h_borrow ℓ τ v
      (ρ₁.union ρ₂) (ρ₁.union ρ₂') := by
  have heval_sym : ∀ σ, (v.containsSym σ = Bool.true ∨ Ω₂.containsSym σ) →
      (ρ₁.union ρ₂).lookup? (symVar σ) = ρ₂.lookup? (symVar σ) :=
    fun σ hc => by simp [hsym σ hc]
  cases happ with
  | @absSome absId idx A A' hv? e_tr hroot hA hA' heval htr =>
    obtain ⟨hfr_Ω, hfr_ρ⟩ := hfreshAbs absId idx hroot
    have htr_none : ∀ z, e_tr.hasFreeExprVar z = Bool.true → ρ₁.lookup? z = none := fun z hz => by
      rcases htr.hasFreeExprVar hz with ⟨id, hr, rfl⟩ | ⟨σ, hc, rfl⟩
      · exact hroot_bor id hr
      · exact hsym σ hc
    have hstep := ApplyReorgEndMutEnv.absSome hroot
      (by rwa [State.findAbs?_union_right hfr_Ω]) (by rwa [State.findAbs?_union_right hfr_Ω])
      (heval.union_right hlook_bor (fun id hr => .inr (hroot_bor id hr)) hsh heval_sym)
      (htr.union_right hlook_bor hsh) (ℓ := ℓ) (τ := τ)
    cases hv? with
    | some hv =>
      have hbody_eq : (mkReorgEndMutClosureBody absId A A' ℓ τ (.val hv)).substMany (ρ₁.union ρ₂) =
          (mkReorgEndMutClosureBody absId A A' ℓ τ (.val hv)).substMany ρ₂ := by
        apply HLLC.Expr.substMany_union_eq_right
        intro z hz; right
        rcases mkReorgEndMutClosureBody_hasFreeExprVar hz with rfl | ⟨j, rfl⟩ | hev
        · exact hfr_ρ
        · exact hnoTmp₁ j
        · simp [HLLC.Expr.hasFreeExprVar] at hev
      simpa [hbody_eq, HLLCEnv.union_set_right _ _ hfr_ρ] using hstep
    | none =>
      have he_tr_eq : e_tr.substMany (ρ₁.union ρ₂) = e_tr.substMany ρ₂ :=
        HLLC.Expr.substMany_union_eq_right e_tr ρ₁ ρ₂ (fun z hz => .inr (htr_none z hz))
      have hbody_eq : (mkReorgEndMutClosureBody absId A A' ℓ τ (e_tr.substMany ρ₂)).substMany (ρ₁.union ρ₂) =
          (mkReorgEndMutClosureBody absId A A' ℓ τ (e_tr.substMany ρ₂)).substMany ρ₂ := by
        apply HLLC.Expr.substMany_union_eq_right
        intro z hz; right
        rcases mkReorgEndMutClosureBody_hasFreeExprVar hz with rfl | ⟨j, rfl⟩ | hev
        · exact hfr_ρ
        · exact hnoTmp₁ j
        · rw [HLLC.Expr.hasFreeExprVar_substMany] at hev
          simp at hev
          exact htr_none z hev.2
      simpa [he_tr_eq, hbody_eq, HLLCEnv.union_set_right _ _ hfr_ρ] using hstep
  | @absNone absId idx hroot hnone =>
    obtain ⟨hfr_Ω, _⟩ := hfreshAbs absId idx hroot
    exact .absNone hroot (hnone.imp
      (fun h => by rwa [State.findAbs?_union_right hfr_Ω])
      (fun h => by rwa [State.findAbs?_union_right hfr_Ω]))
  | envRoot hnotAbs heval =>
    rw [applyHoleUpdateEnv_union_right ρ₁ ρ₂ h_loan _ hroot_loan]
    exact .envRoot hnotAbs
      (heval.union_right hlook_bor (fun id hr => .inr (hroot_bor id hr)) hsh heval_sym)

private theorem bindReleaseTupleEnv_union_right (ρ₁ ρ₂ : HLLCEnv)
    (pairs : List (Unnamed × SymId × Ty)) (hv? : Option HLLC.Val)
    (hfresh : ∀ u σ τ, (u, σ, τ) ∈ pairs → ρ₁.lookup? (symVar σ) = none ∧ ρ₁.lookup? (anonVar u) = none) :
    ρ₁.union (bindReleaseTupleEnv ρ₂ pairs hv?) = bindReleaseTupleEnv (ρ₁.union ρ₂) pairs hv? := by
  induction pairs generalizing ρ₂ hv? with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨u, σ, τ⟩
    obtain ⟨hσ, hu⟩ := hfresh u σ τ (.head _)
    have hstep (w : HLLC.Val) :
        ρ₁.union ((ρ₂.set (symVar σ) w).set (anonVar u) w) =
          ((ρ₁.union ρ₂).set (symVar σ) w).set (anonVar u) w := by
      rw [HLLCEnv.union_set_right _ _ hu, HLLCEnv.union_set_right _ _ hσ]
    have hrest := fun u' σ' τ' hm => hfresh u' σ' τ' (.tail _ hm)
    cases rest with
    | nil => exact hstep _
    | cons _ _ =>
      cases hv? with
      | some hv =>
        cases hv with
        | pair v₀ v_rest => simp only [bindReleaseTupleEnv, ih _ _ hrest, hstep]
        | _ => simp only [bindReleaseTupleEnv, ih _ _ hrest, hstep]
      | none => simp only [bindReleaseTupleEnv, ih _ _ hrest, hstep]

private theorem BindShrReleasesEnv.union_right {Ω₁ Ω₂ : State}
    {shrPairs : List (Unnamed × Loan × Ty)} {ρ₁ ρ₂ ρ₂' : HLLCEnv}
    (hshr : BindShrReleasesEnv Ω₂ shrPairs ρ₂ ρ₂')
    (hsh : ∀ ℓ w, Ω₂.findSharedLoanVal? ℓ = some w → (Ω₁.union Ω₂).findSharedLoanVal? ℓ = some w)
    (hsym : ∀ σ, Ω₂.containsSym σ → ρ₁.lookup? (symVar σ) = none)
    (hanon : ∀ u ℓ τ, (u, ℓ, τ) ∈ shrPairs → ρ₁.lookup? (anonVar u) = none) :
    BindShrReleasesEnv (Ω₁.union Ω₂) shrPairs (ρ₁.union ρ₂) (ρ₁.union ρ₂') := by
  induction hshr with
  | nil _ => exact .nil _
  | @cons u ℓ τ rest ρ_cur _ hv? heval _ ih =>
    have heval_u := heval.union_right (Ω₁ := Ω₁) (ρ₁ := ρ₁) hsh (fun σ hc => by
      rcases hc with hb | hΩ
      · simp [Val.containsSym] at hb
      · simp [hsym σ hΩ])
    have ih' := ih (fun u' ℓ' τ' hm => hanon u' ℓ' τ' (.tail _ hm))
    rw [HLLCEnv.union_setOpt_right _ _ (hanon u ℓ τ (.head _))] at ih'
    exact .cons heval_u ih'

private theorem ApplyReleaseAbsValsEnv.union_right {Ω₁ Ω₂ : State} {absId : AbsId}
    {ρ₁ ρ₂ ρ₂' : HLLCEnv} {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (happ : ApplyReleaseAbsValsEnv Ω₂ absId ρ₂ pairs shrPairs ρ₂')
    (hback : ρ₁.lookup? (backVar absId) = none)
    (hpairs : ∀ u σ τ, (u, σ, τ) ∈ pairs → ρ₁.lookup? (symVar σ) = none ∧ ρ₁.lookup? (anonVar u) = none)
    (hsh : ∀ ℓ w, Ω₂.findSharedLoanVal? ℓ = some w → (Ω₁.union Ω₂).findSharedLoanVal? ℓ = some w)
    (hsym : ∀ σ, Ω₂.containsSym σ → ρ₁.lookup? (symVar σ) = none)
    (hanon : ∀ u ℓ τ, (u, ℓ, τ) ∈ shrPairs → ρ₁.lookup? (anonVar u) = none) :
    ApplyReleaseAbsValsEnv (Ω₁.union Ω₂) absId (ρ₁.union ρ₂) pairs shrPairs (ρ₁.union ρ₂') := by
  cases happ with
  | mk heval hshr =>
    have hcall_eq : (HLLC.Expr.app (.var (backVar absId)) (.val (.lit .unit))).substMany (ρ₁.union ρ₂) =
        (HLLC.Expr.app (.var (backVar absId)) (.val (.lit .unit))).substMany ρ₂ := by
      apply HLLC.Expr.substMany_union_eq_right
      intro z hz; right
      simp only [HLLC.Expr.hasFreeExprVar, Bool.or_false, beq_iff_eq] at hz
      subst hz; exact hback
    have hshr_u := hshr.union_right hsh hsym hanon
    rw [bindReleaseTupleEnv_union_right ρ₁ _ _ _ hpairs, HLLCEnv.union_erase_right _ hback] at hshr_u
    exact .mk (hcall_eq ▸ heval) hshr_u

private theorem Hole.abs_of_applySubst_root {sub : IdSubst} {h : Hole} {absId' : AbsId} {idx : Nat}
    (hr : (h.applySubst sub).root = .abs absId' idx) : ∃ a, sub.absId a = absId' := by
  induction h with
  | id _ => simp [Hole.applySubst, Hole.root] at hr
  | abs a _ => simp only [Hole.applySubst, Hole.root, HoleRoot.abs.injEq] at hr; exact ⟨a, hr.1⟩
  | step h _ ih => exact ih hr

theorem ReorgEnv.frame_applySubst_of_callFrame {sub : IdSubst} {S_l S_f : EnvState}
    (hcall : CallFrameSubstEnv sub S_l S_f) {m : SymMode} {S₀ S₁ : EnvState}
    (hreorg : ReorgEnv m S₀ S₁) (hS₀ : S₀.WF)
    (hdom : ∀ x : Var, S₀ (.var x) = Option.none ↔ S_l (.var x) = Option.none)
    (hinv : ∀ ℓ, ¬ S_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ S₀.Ω) :
    ReorgEnv m (S_f.unionLocal (S₀.applySubst sub)) (S_f.unionLocal (S₁.applySubst sub)) := by
  have havoid : CallFrameSubst sub S_l.Ω S_f.Ω := hcall.toCallFrameSubst
  have hinj := havoid.inj
  induction hreorg with
  | @endMutBorrow S Ω_mid Ω' h_loan h_borrow ℓ τ v ρ' hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly hsize hplain_abs huniq hty =>
    have hdisj := havoid.disjoint hdom
    have hloan_sub := State.lookup_applySubst_of_eq hinj hloan
    have hbor_sub := State.lookup_applySubst_of_eq hinj hbor
    have happ_u := (happly.applySubst hinj
      (State.SharedLoansPreserved.of_uniqueLoanShr hinj hS₀.uniqueLoanShr)).union_right
      (fun absId' idx hr => by
        obtain ⟨a, rfl⟩ := Hole.abs_of_applySubst_root hr
        exact ⟨havoid.freshAbsId a, hcall.freshAbsId_ρ a⟩)
      hcall.noTmp_f
      (by rw [State.lookup_union_right hdisj hbor_sub, hbor_sub])
      (fun id' hr => (hcall.lookup?_root_f_none hdom hloan_sub id' hr).2)
      (fun id' hr => (hcall.lookup?_root_f_none hdom hbor_sub id' hr).2)
      (fun ℓ' w hf => havoid.findSharedLoanVal?_union_right hinv hS₀.uniqueLoanShr hf)
      (fun σ' hc => hcall.sym_f_none_of_applySubst hc)
    rw [EnvState.stepTo_applySubst, EnvState.unionLocal_stepTo_right]
    exact ReorgEnv.endMutBorrow (State.lookup_union_right hdisj hloan_sub)
      (State.lookup_union_right hdisj hbor_sub) (by simpa using hnotInBor) (by simpa using hnotInAbs)
      (by simpa using hvalid)
      (by simpa [Val.applySubst, Val.applySubst_ty] using State.update_union_right hdisj hbor_sub (State.update_applySubst hinj hupd₁))
      (State.update_union_right_of_disjointFrom (Hole.DisjointFrom.of_lookup_right hdisj hloan_sub) (State.update_applySubst hinj hupd₂))
      happ_u (by simpa using hsize) (by simpa using hplain_abs)
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)
      (by simpa [stateValTy_eq, Val.applySubst_ty] using hty)
  | @endSharedReservedBorrow S Ω' h h_loan ℓ v v' hlook hv hnotInBor hnotInAbs hloan hupd =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hv' : ∃ τ_b, v.applySubst sub = .borrowShr (sub.loan ℓ) τ_b ∨
        v.applySubst sub = .borrowRes (sub.loan ℓ) τ_b := by
      obtain ⟨τ_b, rfl | rfl⟩ := hv
      · exact ⟨τ_b, .inl rfl⟩
      · exact ⟨τ_b, .inr rfl⟩
    rw [EnvState.stepTo_applySubst, EnvState.unionLocal_stepTo_right]
    exact ReorgEnv.endSharedReservedBorrow (State.lookup_union_right hdisj hlook_sub) hv'
      (by simpa using hnotInBor) (by simpa using hnotInAbs)
      (State.lookup_union_right hdisj (State.lookup_applySubst_of_eq hinj hloan))
      (by simpa [Val.applySubst, Val.applySubst_ty] using State.update_union_right hdisj hlook_sub (State.update_applySubst hinj hupd))
  | @endSharedLoan S Ω' h ℓ v hlook hnoBor hupd hfres_abs huniq =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hnoBor_u := State.not_containsBorrowShrRes_union
      (State.not_containsBorrowShrRes_of_freshLoan (CallFrameSubst.freshLoan_of_lookup_loanShr_exact havoid hinv hlook))
      (State.not_containsBorrowShrRes_applySubst hinj hnoBor)
    rw [EnvState.stepTo_applySubst, EnvState.unionLocal_stepTo_right]
    exact ReorgEnv.endSharedLoan (State.lookup_union_right hdisj hlook_sub) hnoBor_u
      (State.update_union_right hdisj hlook_sub (State.update_applySubst hinj hupd))
      (fun hin => State.FreshLoan.union (by solve_borrow_f) ((hfres_abs (by simpa using hin)).applySubst hinj))
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)
  | @activateReserved S Ω₁ Ω₂ Ω₃ Ω' h_loan h_borrow ℓ τ τ_b v ρ' hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ href hsize hty =>
    have hdisj := havoid.disjoint hdom
    have hloan_sub := State.lookup_applySubst_of_eq hinj hloan
    have hbor_sub := State.lookup_applySubst_of_eq hinj hbor
    have hdisj_loan := Hole.DisjointFrom.of_lookup_right hdisj hloan_sub
    have hstep₀ := ReorgEnv.activateReserved (m := m) hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr
      hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ href hsize hty
    have hS_out := hstep₀.preserves_wf hS₀
    have hinv_out : ∀ ℓ₀, ¬ S_f.FreshLoan (sub.loan ℓ₀) → ExtBorrowInv ℓ₀ Ω' :=
      fun ℓ₀ hnot => ExtBorrowInv.of_reorgEnv hstep₀ (hinv ℓ₀ hnot)
    have href_u := (href.applySubst hinj
      (State.SharedLoansPreserved.of_uniqueLoanShr hinj hS_out.uniqueLoanShr)).union_right
      (hcall.lookup?_root_f_none hdom hbor_sub)
      (fun ℓ' w hf => havoid.findSharedLoanVal?_union_right hinv_out hS_out.uniqueLoanShr hf)
      (fun σ' hc => by simp [hcall.sym_f_none_of_applySubst (v := .lit .unit) (.inr hc)])
    rw [EnvState.stepTo_applySubst, EnvState.unionLocal_stepTo_right]
    exact ReorgEnv.activateReserved (State.lookup_union_right hdisj hloan_sub)
      (State.lookup_union_right hdisj hbor_sub) (by simpa using hloanNotAbs) (by simpa using hborNotAbs)
      (by simpa using hvalid) (by simpa using hnotInShr)
      (State.update_union_right hdisj hbor_sub (State.update_applySubst hinj hclear₁))
      (State.update_union_right_of_disjointFrom hdisj_loan (State.update_applySubst hinj hclear₂))
      (State.FreshLoan.union (by solve_borrow_f) (hnoLoan.applySubst hinj))
      (State.update_union_right hdisj hbor_sub (State.update_applySubst hinj hupd₁))
      (State.update_union_right_of_disjointFrom hdisj_loan (State.update_applySubst hinj hupd₂))
      href_u (by simpa using hsize) (by simpa [stateValTy_eq, Val.applySubst_ty] using hty)
  | @expandPair S Ω' h σ σ₀ σ₁ τ₀ τ₁ hv₀ hv₁ hm hlook hlook_ρ hfresh₀ hfresh₁ hne hupd huniq =>
    have hdisj := havoid.disjoint hdom
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hlook_ρ' : (S.ρ.applySubst sub).lookup? (symVar (sub.sym σ)) =
        some (.pair (hv₀.applySubst sub) (hv₁.applySubst sub)) := by
      simpa [hlook_ρ] using HLLCEnv.lookup?_applySubst hinj S.ρ (symVar σ)
    simp only [EnvState.stepTo_applySubst, EnvState.unionLocal_stepTo_right,
      ← HLLCEnv.set_applySubst hinj, IdSubst.applyHLLCVar_symVar,
      HLLCEnv.union_set_right _ _ (hcall.freshSym_ρ σ₁), HLLCEnv.union_set_right _ _ (hcall.freshSym_ρ σ₀)]
    exact ReorgEnv.expandPair hm (State.lookup_union_right hdisj hlook_sub)
      (by simp [EnvState.unionLocal, HLLCEnv.lookup?_union, hlook_ρ'])
      (State.FreshSym.union (havoid.freshSym σ₀) (hfresh₀.applySubst hinj))
      (State.FreshSym.union (havoid.freshSym σ₁) (hfresh₁.applySubst hinj))
      (fun heq => hne (hinj.sym heq))
      (State.update_union_right hdisj hlook_sub (State.update_applySubst hinj hupd))
      (Hole.uniqueAbsIn_frame_applySubst_of_callFrame havoid huniq)
  | @endAbstraction S Ω' A pairs shrPairs ρ' hm hA hrel happly huniq =>
    change S.Ω.findAbs? _ = _ at hA
    have hA_u : (S_f.unionLocal (S.applySubst sub)).findAbs? (A.applySubst sub).absId =
        some (A.applySubst sub) := by
      simp [EnvState.findAbs?, EnvState.unionLocal, RegionAbs.applySubst_absId,
        State.findAbs?_union_right (havoid.freshAbsId A.absId), State.findAbs?_applySubst hinj.absId, hA]
    have hrel_u := hrel.frame_applySubst_of_callFrame havoid
    have huniq_rem : (S.Ω.removeAbs A.absId).UniqueLoanShr := fun ℓ₀ => (hS₀.uniqueLoanShr ℓ₀).of_removeAbs A.absId
    have happ_sub := happly.applySubst hinj (State.SharedLoansPreserved.of_uniqueLoanShr hinj huniq_rem)
    have happ_u := happ_sub.union_right (Ω₁ := S_f.Ω) (ρ₁ := S_f.ρ) (hcall.freshAbsId_ρ A.absId)
      (fun u' σ' _ hm' => by
        obtain ⟨⟨u, σ, _⟩, _, hEq⟩ := List.mem_map.mp hm'
        cases hEq; exact ⟨hcall.freshSym_ρ σ, hcall.freshUnnamed_ρ u⟩)
      (fun ℓ' w hf => by
        obtain ⟨ℓ₀, rfl, hls_rem⟩ := State.containsLoanShr_of_applySubst hinj
          (State.containsLoanShr_of_findSharedLoanVal? hf)
        have hls : S.Ω.containsLoanShr ℓ₀ :=
          hls_rem.imp_right (fun ⟨B, hB, hb⟩ => ⟨B, (List.mem_filter.mp hB).1, hb⟩)
        rw [State.findSharedLoanVal?_union_right
          (havoid.not_containsLoanShr_f_of_loanShr hinv (by simp [hls]))
          ((huniq_rem ℓ₀).applySubst_countLoanShr hinj)]
        exact hf)
      (fun σ' hc => hcall.sym_f_none_of_applySubst (v := .lit .unit) (.inr hc))
      (fun u' _ _ hm' => by
        obtain ⟨⟨u, _, _⟩, _, hEq⟩ := List.mem_map.mp hm'
        cases hEq; exact hcall.freshUnnamed_ρ u)
    have huniq_u : (S_f.unionLocal (S.applySubst sub)).UniqueAbsAt (A.applySubst sub).absId := by
      simpa [EnvState.UniqueAbsAt, EnvState.unionLocal, RegionAbs.applySubst_absId,
        State.uniqueAbsAt_union_right (havoid.freshAbsId A.absId)] using
        (State.uniqueAbsAt_applySubst hinj S.Ω A.absId).mpr huniq
    rw [State.applySubst_removeAbs hinj.absId, ← State.union_removeAbs_right (havoid.freshAbsId A.absId)]
      at hrel_u happ_u
    rw [EnvState.stepTo_applySubst, EnvState.unionLocal_stepTo_right]
    simpa [EnvState.unionLocal, EnvState.stepTo, RegionAbs.applySubst_absId] using
      ReorgEnv.endAbstraction hm hA_u hrel_u happ_u huniq_u
  | seq h₁ _ ih₁ ih₂ =>
    exact ReorgEnv.seq (ih₁ hS₀ hdom hinv)
      (ih₂ (h₁.preserves_wf hS₀) (fun x => (h₁.var_none_iff x).trans (hdom x))
        (fun ℓ hnot => ExtBorrowInv.of_reorgEnv h₁ (hinv ℓ hnot)))
  | none => exact ReorgEnv.none

theorem ReorgStarEnv.frame_applySubst_of_callFrame {sub : IdSubst} {S_l S_f : EnvState}
    (hcall : CallFrameSubstEnv sub S_l S_f) {m : SymMode} {S₀ S₁ : EnvState}
    (hreorg : ReorgStarEnv m S₀ S₁) (hS₀ : S₀.WF)
    (hdom : ∀ x : Var, S₀ (.var x) = none ↔ S_l (.var x) = none)
    (hinv : ∀ ℓ, ¬ S_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ S₀.Ω) :
    ReorgStarEnv m (S_f.unionLocal (S₀.applySubst sub)) (S_f.unionLocal (S₁.applySubst sub)) := by
  induction hreorg with
  | refl _ => exact .refl _
  | step hhead _ ih =>
    exact .step (hhead.frame_applySubst_of_callFrame hcall hS₀ hdom hinv)
      (ih (hhead.preserves_wf hS₀) (fun x => (hhead.var_none_iff x).trans (hdom x))
        (fun ℓ hnot => ExtBorrowInv.of_reorgEnv hhead (hinv ℓ hnot)))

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

structure LeFramableEnv (S_l S_r S_f : EnvState) : Prop
    extends LeFramable S_l.Ω S_r.Ω S_f.Ω where
  disj_sym : ∀ σ : SymId, (S_l.hasSymEnvB σ || S_r.hasSymEnvB σ) = Bool.true →
    S_f.Ω.FreshSym σ ∧ S_f.ρ.lookup? (symVar σ) = none
  disj_absId : ∀ a : AbsId, (S_l.hasAbsIdEnvB a || S_r.hasAbsIdEnvB a) = Bool.true →
    S_f.Ω.FreshAbsId a ∧ S_f.ρ.lookup? (backVar a) = none
  disj_unnamed : ∀ u : Unnamed, (S_l.hasUnnamedEnvB u || S_r.hasUnnamedEnvB u) = Bool.true →
    S_f.Ω (.unnamed u) = none ∧ S_f.ρ.lookup? (anonVar u) = none
  disj_progVar_f : ∀ x : Var, S_l (.var x) ≠ none → S_f.ρ.lookup? (progVar x) = none
  noTmp_f : S_f.ρ.NoTmpVars

structure SubstAvoidsFrameEnv (sub : IdSubst) (S_l S_f : EnvState) : Prop
    extends SubstAvoidsFrame sub S_l.Ω S_f.Ω where
  freshSym_ρ : ∀ σ : SymId, S_f.ρ.lookup? (symVar (sub.sym σ)) = none
  freshAbsId_ρ : ∀ absId : AbsId, S_f.ρ.lookup? (backVar (sub.absId absId)) = none
  freshUnnamed_ρ : ∀ u : Unnamed, S_f.ρ.lookup? (anonVar (sub.unnamed u)) = none
  disj_progVar_f : ∀ x : Var, S_l (.var x) ≠ none → S_f.ρ.lookup? (progVar x) = none
  noTmp_f : S_f.ρ.NoTmpVars

theorem SubstAvoidsFrameEnv.of_leFramable {S_l S_r S_f : EnvState}
    (hframe : LeFramableEnv S_l S_r S_f) :
    SubstAvoidsFrameEnv (IdSubst.avoidingEnv S_l S_r S_f) S_l S_f := by
  have hsym_both : ∀ σ : SymId,
      S_f.Ω.FreshSym ((IdSubst.avoidingEnv S_l S_r S_f).sym σ) ∧
      S_f.ρ.lookup? (symVar ((IdSubst.avoidingEnv S_l S_r S_f).sym σ)) = none := by
    intro σ; unfold IdSubst.avoidingEnv; simp only
    refine shiftDisjoint_forall (fun σ' h => hframe.disj_sym σ' h) (fun σ' hge => ?_) σ
    have hlt := lt_of_max3_succ_le_third hge
    exact ⟨State.freshSym_of_maxSym_lt (Nat.lt_of_le_of_lt (Nat.le_max_left ..) hlt),
      HLLCEnv.lookup?_symVar_eq_none_of_gt_maxIdBound (Nat.lt_of_le_of_lt (Nat.le_max_right ..) hlt)⟩
  have habs_both : ∀ a : AbsId,
      S_f.Ω.FreshAbsId ((IdSubst.avoidingEnv S_l S_r S_f).absId a) ∧
      S_f.ρ.lookup? (backVar ((IdSubst.avoidingEnv S_l S_r S_f).absId a)) = none := by
    intro a; unfold IdSubst.avoidingEnv; simp only
    refine shiftDisjoint_forall (fun a' h => hframe.disj_absId a' h) (fun a' hge => ?_) a
    have hlt := lt_of_max3_succ_le_third hge
    exact ⟨State.freshAbsId_of_maxAbsId_lt (Nat.lt_of_le_of_lt (Nat.le_max_left ..) hlt),
      HLLCEnv.lookup?_backVar_eq_none_of_gt_maxIdBound (Nat.lt_of_le_of_lt (Nat.le_max_right ..) hlt)⟩
  have hunn_both : ∀ u : Unnamed,
      S_f.Ω (.unnamed ((IdSubst.avoidingEnv S_l S_r S_f).unnamed u)) = none ∧
      S_f.ρ.lookup? (anonVar ((IdSubst.avoidingEnv S_l S_r S_f).unnamed u)) = none := by
    intro u; unfold IdSubst.avoidingEnv; simp only
    refine shiftDisjoint_forall (P := fun u' => S_f.Ω (.unnamed u') = none ∧ S_f.ρ.lookup? (anonVar u') = none)
      (fun u' h => hframe.disj_unnamed u' h) (fun u' hge => ?_) u
    have hlt := lt_of_max3_succ_le_third hge
    exact ⟨S_f.Ω.unnamed_eq_none_of_maxUnnamed_lt (Nat.lt_of_le_of_lt (Nat.le_max_left ..) hlt),
      HLLCEnv.lookup?_anonVar_eq_none_of_gt_maxIdBound (Nat.lt_of_le_of_lt (Nat.le_max_right ..) hlt)⟩
  exact
    { inj := IdSubst.Injective.avoidingEnv S_l S_r S_f
      var_eq := rfl
      freshLoan := (SubstAvoidsFrame.of_leFramable hframe.toLeFramable).freshLoan
      freshSym := fun σ => (hsym_both σ).1
      freshAbsId := fun a => (habs_both a).1
      freshUnnamed := fun u => (hunn_both u).1
      disj_var := fun x => hframe.disj_left.1 (.var x)
      noBorrow := hframe.framable_left.1
      freshSym_ρ := fun σ => (hsym_both σ).2
      freshAbsId_ρ := fun a => (habs_both a).2
      freshUnnamed_ρ := fun u => (hunn_both u).2
      disj_progVar_f := hframe.disj_progVar_f
      noTmp_f := hframe.noTmp_f }

theorem SubstAvoidsFrameEnv.toCallFrameSubstEnv {sub : IdSubst} {S_l S_f : EnvState}
    (havoid : SubstAvoidsFrameEnv sub S_l S_f) :
    CallFrameSubstEnv sub S_l S_f where
  toCallFrameSubst := havoid.toSubstAvoidsFrame.toCallFrameSubst
  freshSym_ρ := havoid.freshSym_ρ
  freshAbsId_ρ := havoid.freshAbsId_ρ
  freshUnnamed_ρ := havoid.freshUnnamed_ρ
  disj_progVar_f := havoid.disj_progVar_f
  noTmp_f := havoid.noTmp_f

theorem StateRelEnv.frame_applySubst_of_avoids {sub : IdSubst} {S_l S_f : EnvState}
    (havoid : SubstAvoidsFrameEnv sub S_l S_f) (hS_f : S_f.WF)
    {S₁ S₂ : EnvState} (hrel : StateRelEnv S₁ S₂) (hS₁ : S₁.WF)
    (hdom : ∀ x : Var, S₁ (.var x) = none ↔ S_l (.var x) = none) :
    StateRelEnv (S_f.union (S₁.applySubst sub)) (S_f.union (S₂.applySubst sub)) :=
  hrel.frame_applySubst_of_callFrame havoid.toCallFrameSubstEnv hS_f hS₁ hdom (havoid.extBorrowInv S₁.Ω)

theorem StateRelEnv.frame_left {S_l S_r S_f : EnvState}
    (hrel : StateRelEnv S_l S_r) (hS_f : S_f.WF) (hS_l : S_l.WF)
    (hframe : LeFramableEnv S_l S_r S_f) :
    StateRelEnv (S_f.union S_l) (S_f.union S_r) := by
  have havoid := SubstAvoidsFrameEnv.of_leFramable hframe
  simpa using StateRelEnv.frame_applySubst_of_avoids havoid hS_f hrel hS_l (fun _ => Iff.rfl)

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

theorem CopyValEnv.frame_applySubst_of_avoids {sub : IdSubst} {S_l S_f : EnvState}
    (havoid : SubstAvoidsFrameEnv sub S_l S_f)
    {m : SymMode} {S : EnvState} {v v' : Val} {ρ' : HLLCEnv}
    (hcopy : CopyValEnv m S v v' ρ') :
    CopyValEnv m (S_f.unionLocal (S.applySubst sub))
      (v.applySubst sub) (v'.applySubst sub) (S_f.ρ.union (ρ'.applySubst sub)) :=
  hcopy.frame_applySubst_of_callFrame havoid.toCallFrameSubstEnv

theorem EvalOpEnv.frame_applySubst_of_avoids {sub : IdSubst} {S_l S_f : EnvState}
    (havoid : SubstAvoidsFrameEnv sub S_l S_f)
    {m : SymMode} {S₀ S₁ : EnvState} {op : Operand} {v : Val}
    (heval : EvalOpEnv m S₀ op v S₁)
    (hdom : ∀ x : Var, S₀ (.var x) = none ↔ S_l (.var x) = none) :
    EvalOpEnv m (S_f.unionLocal (S₀.applySubst sub)) op (v.applySubst sub)
      (S_f.unionLocal (S₁.applySubst sub)) :=
  heval.frame_applySubst_of_callFrame havoid.toCallFrameSubstEnv hdom (havoid.extBorrowInv S₀.Ω)

theorem EvalRvalEnv.frame_applySubst_of_avoids {sub : IdSubst} {S_l S_f : EnvState}
    (havoid : SubstAvoidsFrameEnv sub S_l S_f)
    {m : SymMode} {S₀ S₁ : EnvState} {rv : Rval} {v : Val}
    (heval : EvalRvalEnv m S₀ rv v S₁)
    (hdom : ∀ x : Var, S₀ (.var x) = none ↔ S_l (.var x) = none) :
    EvalRvalEnv m (S_f.unionLocal (S₀.applySubst sub)) rv (v.applySubst sub)
      (S_f.unionLocal (S₁.applySubst sub)) :=
  heval.frame_applySubst_of_callFrame havoid.toCallFrameSubstEnv hdom (havoid.extBorrowInv S₀.Ω)

theorem EvalArgsEnv.frame_applySubst_of_avoids {sub : IdSubst} {S_l S_f : EnvState}
    (havoid : SubstAvoidsFrameEnv sub S_l S_f)
    {m : SymMode} {S₀ S₁ : EnvState} {ops : List Operand} {vs : List Val}
    (hargs : EvalArgsEnv m S₀ ops vs S₁)
    (hdom : ∀ x : Var, S₀ (.var x) = none ↔ S_l (.var x) = none) :
    EvalArgsEnv m (S_f.unionLocal (S₀.applySubst sub)) ops (vs.map (Val.applySubst sub))
      (S_f.unionLocal (S₁.applySubst sub)) :=
  hargs.frame_applySubst_of_callFrame havoid.toCallFrameSubstEnv hdom (havoid.extBorrowInv S₀.Ω)

theorem ReleaseAbsValsHLLC.frame_applySubst_of_avoids {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f)
    {Ω₀ Ω₁ : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω₀ vs Ω₁ pairs shrPairs) :
    ReleaseAbsValsHLLC (Ω_f.union (Ω₀.applySubst sub)) (vs.map (Val.applySubst sub))
      (Ω_f.union (Ω₁.applySubst sub))
      (pairs.map (fun (u, σ, τ) => (sub.unnamed u, sub.sym σ, τ)))
      (shrPairs.map (fun (u, ℓ, τ) => (sub.unnamed u, sub.loan ℓ, τ))) :=
  hrel.frame_applySubst_of_callFrame havoid.toCallFrameSubst

theorem ReorgEnv.frame_applySubst_of_avoids {sub : IdSubst} {S_l S_f : EnvState}
    (havoid : SubstAvoidsFrameEnv sub S_l S_f)
    {m : SymMode} {S₀ S₁ : EnvState}
    (hreorg : ReorgEnv m S₀ S₁) (hS₀ : S₀.WF)
    (hdom : ∀ x : Var, S₀ (.var x) = Option.none ↔ S_l (.var x) = Option.none) :
    ReorgEnv m (S_f.unionLocal (S₀.applySubst sub)) (S_f.unionLocal (S₁.applySubst sub)) :=
  hreorg.frame_applySubst_of_callFrame havoid.toCallFrameSubstEnv hS₀ hdom (havoid.extBorrowInv S₀.Ω)

theorem ReorgStarEnv.frame_applySubst_of_avoids {sub : IdSubst} {S_l S_f : EnvState}
    (havoid : SubstAvoidsFrameEnv sub S_l S_f)
    {m : SymMode} {S₀ S₁ : EnvState}
    (hreorg : ReorgStarEnv m S₀ S₁) (hS₀ : S₀.WF)
    (hdom : ∀ x : Var, S₀ (.var x) = none ↔ S_l (.var x) = none) :
    ReorgStarEnv m (S_f.unionLocal (S₀.applySubst sub)) (S_f.unionLocal (S₁.applySubst sub)) :=
  hreorg.frame_applySubst_of_callFrame havoid.toCallFrameSubstEnv hS₀ hdom (havoid.extBorrowInv S₀.Ω)

theorem ReorgEnv.frame_left {m : SymMode} {S_l S_r S_f : EnvState}
    (hreorg : ReorgEnv m S_l S_r) (hS_l : S_l.WF) (hframe : LeFramableEnv S_l S_r S_f) :
    ReorgEnv m (S_f.unionLocal S_l) (S_f.unionLocal S_r) := by
  have havoid := SubstAvoidsFrameEnv.of_leFramable hframe
  simpa using hreorg.frame_applySubst_of_avoids havoid hS_l (fun _ => Iff.rfl)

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

/-! ### Framing `StepEvalStmtEnv` (`LLBC` and `LLBC+` on bundled `EnvState`) -/

/-- Union a frame `EnvState` `S_f` on the left of a `StepResultEnv` using `unionLocal`. -/
def StepResultEnv.unionLocalLeft (S_f : EnvState) : StepResultEnv → StepResultEnv
  | .done r S => .done r (S_f.unionLocal S)
  | .div => .div

@[simp]
theorem StepResultEnv.unionLocalLeft_done (S_f : EnvState) (r : Outcome) (S : EnvState) :
    (StepResultEnv.done r S).unionLocalLeft S_f = .done r (S_f.unionLocal S) := rfl

@[simp]
theorem StepResultEnv.unionLocalLeft_div (S_f : EnvState) :
    StepResultEnv.div.unionLocalLeft S_f = .div := rfl

theorem SubstAvoidsFrame.of_noVar {sub : IdSubst} {Ω_l Ω_f : State}
    (havoid : SubstAvoidsFrame sub Ω_l Ω_f)
    (hnoVar : ∀ x : Var, Ω_f (.var x) = none) (Ω : State) :
    SubstAvoidsFrame sub Ω Ω_f :=
  { havoid with disj_var := fun x => Or.inl (hnoVar x) }

theorem SubstAvoidsFrameEnv.of_noVar {sub : IdSubst} {S_l S_f : EnvState}
    (havoid : SubstAvoidsFrameEnv sub S_l S_f)
    (hnoVar : ∀ x : Var, S_f (.var x) = none)
    (hnoProgVar : ∀ x : Var, S_f.ρ.lookup? (progVar x) = none) (S : EnvState) :
    SubstAvoidsFrameEnv sub S S_f :=
  { havoid with
    disj_var := fun x => Or.inl (hnoVar x)
    disj_progVar_f := fun x _ => hnoProgVar x }

theorem SubstAvoidsFrameEnv.findSharedLoanVal?_union_right {sub : IdSubst} {S_l S_f : EnvState}
    (havoid : SubstAvoidsFrameEnv sub S_l S_f) {Ω : State} (huniq : Ω.UniqueLoanShr)
    {ℓ' : Loan} {w : Val} (hf : (Ω.applySubst sub).findSharedLoanVal? ℓ' = some w) :
    (S_f.Ω.union (Ω.applySubst sub)).findSharedLoanVal? ℓ' = some w :=
  havoid.toCallFrameSubst.findSharedLoanVal?_union_right (havoid.extBorrowInv Ω) huniq hf

theorem SubstAvoidsFrameEnv.sym_union_right {sub : IdSubst} {S_l S_f : EnvState}
    (havoid : SubstAvoidsFrameEnv sub S_l S_f) {Ω : State} (ρ : HLLCEnv) {v : Val} {σ' : SymId}
    (hc : (v.applySubst sub).containsSym σ' = Bool.true ∨ (Ω.applySubst sub).containsSym σ') :
    (S_f.ρ.union (ρ.applySubst sub)).lookup? (symVar σ') = (ρ.applySubst sub).lookup? (symVar σ') := by
  simp [havoid.toCallFrameSubstEnv.sym_f_none_of_applySubst hc]

theorem State.freshVarShift_union_right_of_noVar {Ω_f Ω : State}
    (hnoVar : ∀ x : Var, Ω_f (.var x) = none) :
    (Ω_f.union Ω).freshVarShift = Ω.freshVarShift := by
  apply State.freshVarShift_eq_of_var_dom_iff
  intro x
  simp [State.union_apply, hnoVar x]

theorem EnvState.freshVarShift_unionLocal_right_of_noVar {S_f S : EnvState}
    (hnoVar : ∀ x : Var, S_f (.var x) = none) :
    (S_f.unionLocal S).freshVarShift = S.freshVarShift :=
  State.freshVarShift_union_right_of_noVar hnoVar

theorem InitVarsEnv.frame_applySubst_of_noVar {sub : IdSubst} {S_l S_f S S' : EnvState}
    {xs : List (Var × Ty)}
    (hinit : InitVarsEnv S xs S')
    (havoid : SubstAvoidsFrameEnv sub S_l S_f)
    (hnoVar : ∀ x : Var, S_f (.var x) = none) :
    InitVarsEnv (S_f.unionLocal (S.applySubst sub)) xs (S_f.unionLocal (S'.applySubst sub)) := by
  have hinj := havoid.inj
  have hvar := havoid.var_eq
  induction hinit with
  | nil S =>
    exact InitVarsEnv.nil (S_f.unionLocal (S.applySubst sub))
  | @cons S S' x τ xs hfresh _ ih =>
    have hfresh_sub : (S.Ω.applySubst sub) (.var x) = none := by
      simpa [IdSubst.applyIdent, hvar, hfresh] using S.Ω.applySubst_apply hinj (.var x)
    have hfresh_u : (S_f.unionLocal (S.applySubst sub)) (.var x) = none := by
      change (S_f.Ω.union (S.Ω.applySubst sub)) (.var x) = none
      simp [State.union_apply, hnoVar x, hfresh_sub]
    have hset : (S_f.unionLocal (S.applySubst sub)).set (.var x) (.bot τ) =
        S_f.unionLocal ((S.set (.var x) (.bot τ)).applySubst sub) := by
      rw [EnvState.applySubst_set hinj, IdSubst.applyIdent_var, hvar, id_eq, EnvState.unionLocal_set_right]
      rfl
    rw [← hset] at ih
    exact InitVarsEnv.cons hfresh_u ih

theorem SubstAvoidsFrameEnv.evalHoleOrVal_union_right {sub : IdSubst} {S_l S_f : EnvState}
    (havoid : SubstAvoidsFrameEnv sub S_l S_f)
    (hnoVar : ∀ x : Var, S_f (.var x) = none)
    (hnoProgVar : ∀ x : Var, S_f.ρ.lookup? (progVar x) = none)
    {Ω : State} {ρ : HLLCEnv} {h : Hole} {v_p : Val} {hv_p? : Option HLLC.Val}
    (huniq : Ω.UniqueLoanShr) (hlook : Ω.lookup h = some v_p)
    (heval : EvalHoleOrVal Ω ρ h v_p hv_p?) :
    EvalHoleOrVal (S_f.Ω.union (Ω.applySubst sub)) (S_f.ρ.union (ρ.applySubst sub))
      (h.applySubst sub) (v_p.applySubst sub) (hv_p?.map (HLLC.Val.applySubst sub)) := by
  have hinj := havoid.inj
  have hcall := (havoid.of_noVar hnoVar hnoProgVar ⟨Ω, ρ⟩).toCallFrameSubstEnv
  have hdisj := hcall.disjoint (fun _ => Iff.rfl)
  have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
  exact (heval.applySubst hinj (State.SharedLoansPreserved.of_uniqueLoanShr hinj huniq)).union_right
    (State.lookup_union_right_of_disjointFrom (Hole.DisjointFrom.of_lookup_right hdisj hlook_sub))
    (fun id hr => .inr (hcall.lookup?_root_f_none (fun _ => Iff.rfl) hlook_sub id hr).2)
    (fun _ _ hf => havoid.findSharedLoanVal?_union_right huniq hf)
    (fun _ hc => havoid.sym_union_right ρ hc)

theorem PassArgsEnv.frame_applySubst_of_noVar {sub : IdSubst} {m : SymMode} {S_l S_f S S' : EnvState}
    {xs : List (Var × Ty)} {ops : List Operand}
    (hpass : PassArgsEnv m S xs ops S') (hwf : S.WF)
    (havoid : SubstAvoidsFrameEnv sub S_l S_f)
    (hnoVar : ∀ x : Var, S_f (.var x) = none)
    (hnoProgVar : ∀ x : Var, S_f.ρ.lookup? (progVar x) = none) :
    PassArgsEnv m (S_f.unionLocal (S.applySubst sub)) xs ops (S_f.unionLocal (S'.applySubst sub)) := by
  have hinj := havoid.inj
  have hvar := havoid.var_eq
  induction hpass with
  | nil S =>
    exact PassArgsEnv.nil (S_f.unionLocal (S.applySubst sub))
  | @cons S₀ S₁ S₂ x τ xs op ops v hv? hop heval hfresh _ hsize hdisj ih =>
    have hS₁ : S₁.WF := (hop.evalVal_some hwf).1
    have hone : PassArgsEnv m S₀ [(x, τ)] [op]
        (S₁.stepTo (S₁.Ω.set (.var x) v) (S₁.ρ.setOpt (progVar x) hv?)) :=
      .cons hop heval hfresh (.nil _) hsize (fun _ hm => by cases hm)
    have hnext := ih (hone.preserves_wf hwf)
    have hop_u := hop.frame_applySubst_of_avoids (havoid.of_noVar hnoVar hnoProgVar S₀) (fun _ => Iff.rfl)
    have heval_u := (heval.applySubst hinj (State.SharedLoansPreserved.of_uniqueLoanShr hinj hS₁.uniqueLoanShr)).union_right
      (fun _ _ hf => havoid.findSharedLoanVal?_union_right hS₁.uniqueLoanShr hf)
      (fun _ hc => havoid.sym_union_right S₁.ρ hc)
    have hfresh_sub : (S₁.Ω.applySubst sub) (.var x) = none := by
      simpa [IdSubst.applyIdent, hvar, hfresh] using S₁.Ω.applySubst_apply hinj (.var x)
    have hfresh_u : (S_f.unionLocal (S₁.applySubst sub)) (.var x) = none := by
      change (S_f.Ω.union (S₁.Ω.applySubst sub)) (.var x) = none
      simp [State.union_apply, hnoVar x, hfresh_sub]
    simp only [EnvState.stepTo_applySubst, State.applySubst_set hinj, IdSubst.applyIdent_var,
      ← HLLCEnv.setOpt_applySubst hinj, IdSubst.applyHLLCVar_progVar, hvar, id_eq,
      EnvState.unionLocal_stepTo_right, State.union_set_right,
      HLLCEnv.union_setOpt_right _ _ (hnoProgVar x)] at hnext
    exact PassArgsEnv.cons hop_u heval_u hfresh_u hnext (by simpa using hsize) hdisj

theorem DropVarsEnv.frame_applySubst_of_noVar {sub : IdSubst} {m : SymMode} {S_l S_f S S' : EnvState}
    {xs : List (Var × Ty)}
    (hdrop : DropVarsEnv m S xs S') (hwf : S.WF)
    (havoid : SubstAvoidsFrameEnv sub S_l S_f)
    (hnoVar : ∀ x : Var, S_f (.var x) = none)
    (hnoProgVar : ∀ x : Var, S_f.ρ.lookup? (progVar x) = none) :
    DropVarsEnv m (S_f.unionLocal (S.applySubst sub)) xs (S_f.unionLocal (S'.applySubst sub)) := by
  have hinj := havoid.inj
  have hvar := havoid.var_eq
  induction hdrop with
  | nil S =>
    exact DropVarsEnv.nil (S_f.unionLocal (S.applySubst sub))
  | @cons S₀ S₂ Ω₁ x τ xs h v_p u hv_p? hres hlook hoverwrite hupd hfresh heval _ hsize_p ih =>
    have hone : DropVarsEnv m S₀ [(x, τ)]
        (S₀.stepTo ((Ω₁.set (.unnamed u) v_p).erase (.var x))
          ((S₀.ρ.setOpt (anonVar u) hv_p?).erase (progVar x))) :=
      .cons hres hlook hoverwrite hupd hfresh heval (.nil _) hsize_p
    have hnext := ih (hone.preserves_wf hwf)
    have hdisj₀ := (havoid.of_noVar hnoVar hnoProgVar S₀).disjoint (fun _ => Iff.rfl)
    have hres_u := (hres.applySubst_idVar hinj hvar).frame_left hdisj₀
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hupd_sub := State.update_applySubst hinj hupd
    have heval_u := havoid.evalHoleOrVal_union_right hnoVar hnoProgVar hwf.uniqueLoanShr hlook heval
    have hfresh_sub : (Ω₁.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      simpa [hfresh] using Ω₁.applySubst_apply hinj (.unnamed u)
    have hfresh_u : (S_f.Ω.union (Ω₁.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      simp [State.union_apply, havoid.freshUnnamed u, hfresh_sub]
    simp only [EnvState.stepTo_applySubst, State.applySubst_erase hinj, State.applySubst_set hinj,
      IdSubst.applyIdent_var, IdSubst.applyIdent_unnamed, ← HLLCEnv.erase_applySubst hinj,
      ← HLLCEnv.setOpt_applySubst hinj, IdSubst.applyHLLCVar_progVar, IdSubst.applyHLLCVar_anonVar,
      hvar, id_eq, EnvState.unionLocal_stepTo_right, State.union_erase_right (hnoVar x),
      State.union_set_right, HLLCEnv.union_erase_right _ (hnoProgVar x),
      HLLCEnv.union_setOpt_right _ _ (havoid.freshUnnamed_ρ u)] at hnext
    exact DropVarsEnv.cons hres_u (State.lookup_union_right hdisj₀ hlook_sub)
      (by simpa using hoverwrite) (State.update_union_right hdisj₀ hlook_sub hupd_sub)
      hfresh_u heval_u hnext (by simpa using hsize_p)

theorem ApplyAssignWriteEnv.frame_applySubst_of_noVar {sub : IdSubst} {S_l S_f : EnvState}
    (havoid : SubstAvoidsFrameEnv sub S_l S_f)
    (hnoVar : ∀ x : Var, S_f (.var x) = none)
    (hnoProgVar : ∀ x : Var, S_f.ρ.lookup? (progVar x) = none)
    {Ω_prev Ω_upd : State} {p : Place} {h : Hole} {v_p : Val} {u : Unnamed} {ρ ρ' : HLLCEnv}
    (huniq_prev : Ω_prev.UniqueLoanShr)
    (huniq_set : (Ω_upd.set (.unnamed u) v_p).UniqueLoanShr)
    (hlook : Ω_prev.lookup h = some v_p)
    (hw : ApplyAssignWriteEnv Ω_prev Ω_upd p h v_p u ρ ρ') :
    ApplyAssignWriteEnv (S_f.Ω.union (Ω_prev.applySubst sub)) (S_f.Ω.union (Ω_upd.applySubst sub))
      p (h.applySubst sub) (v_p.applySubst sub) (sub.unnamed u)
      (S_f.ρ.union (ρ.applySubst sub)) (S_f.ρ.union (ρ'.applySubst sub)) := by
  have hinj := havoid.inj
  have hvar := havoid.var_eq
  cases hw with
  | isBot hbot href =>
    have href_sub := href.applySubst hinj (State.SharedLoansPreserved.of_uniqueLoanShr hinj huniq_set)
    simp only [IdSubst.applyIdent_var, hvar, id_eq] at href_sub
    have href_u := href_sub.union_right (hnoVar p.rootVar) (hnoProgVar p.rootVar)
      (fun _ _ hf => havoid.findSharedLoanVal?_union_right huniq_set hf)
      (fun _ hs => havoid.sym_union_right (v := .lit .unit) ρ (.inr hs))
    rw [State.applySubst_set hinj, IdSubst.applyIdent_unnamed, State.union_set_right] at href_u
    exact .isBot (by simpa using hbot) href_u
  | @notBot hv_p? _ hnotBot heval href =>
    have heval_u := havoid.evalHoleOrVal_union_right hnoVar hnoProgVar huniq_prev hlook heval
    have href_sub := href.applySubst hinj (State.SharedLoansPreserved.of_uniqueLoanShr hinj huniq_set)
    simp only [IdSubst.applyIdent_var, hvar, id_eq] at href_sub
    have href_u := href_sub.union_right (hnoVar p.rootVar) (hnoProgVar p.rootVar)
      (fun _ _ hf => havoid.findSharedLoanVal?_union_right huniq_set hf)
      (fun _ hs => havoid.sym_union_right (v := .lit .unit) (ρ.setOpt (anonVar u) hv_p?) (.inr hs))
    simp only [State.applySubst_set hinj, IdSubst.applyIdent_unnamed, State.union_set_right,
      ← HLLCEnv.setOpt_applySubst hinj, IdSubst.applyHLLCVar_anonVar,
      HLLCEnv.union_setOpt_right _ _ (havoid.freshUnnamed_ρ u)] at href_u
    exact .notBot (by simpa using hnotBot) heval_u href_u

theorem PopReturnEnv.frame_applySubst_of_noVar {sub : IdSubst} {m : SymMode} {S_l S_f S₀ S' : EnvState}
    {retVar : Var} {retTy : Ty} {dest : Place}
    (hpop : PopReturnEnv m S₀ retVar retTy dest S') (hwf : S₀.WF)
    (havoid : SubstAvoidsFrameEnv sub S_l S_f)
    (hnoVar : ∀ x : Var, S_f (.var x) = none)
    (hnoProgVar : ∀ x : Var, S_f.ρ.lookup? (progVar x) = none) :
    PopReturnEnv m (S_f.unionLocal (S₀.applySubst sub)) retVar retTy dest
      (S_f.unionLocal (S'.applySubst sub)) := by
  have hinj := havoid.inj
  have hvar := havoid.var_eq
  have hS_out := hpop.preserves_wf hwf
  cases hpop with
  | mk hmove hres hlook hoverwrite hupd hfresh hwrite hsize_p hsize_v hty_bor =>
    rename_i S₁ Ω₂ h v_ret v_p u ρ'
    have hS₁ := hmove.preserves_wf hwf
    have hu_out := hS_out.uniqueLoanShr
    rw [EnvState.Ω_stepTo] at hu_out
    have hmove_u := hmove.frame_applySubst_of_avoids (havoid.of_noVar hnoVar hnoProgVar S₀) (fun _ => Iff.rfl)
    have herase : (S_f.Ω.union (S₁.Ω.applySubst sub)).erase (.var retVar) =
        S_f.Ω.union ((S₁.Ω.erase (.var retVar)).applySubst sub) := by
      rw [State.applySubst_erase hinj, IdSubst.applyIdent_var, hvar, id_eq, State.union_erase_right (hnoVar retVar)]
    have herase_ρ : (S_f.ρ.union (S₁.ρ.applySubst sub)).erase (progVar retVar) =
        S_f.ρ.union ((S₁.ρ.erase (progVar retVar)).applySubst sub) := by
      rw [← HLLCEnv.erase_applySubst hinj, IdSubst.applyHLLCVar_progVar, hvar, id_eq,
        HLLCEnv.union_erase_right _ (hnoProgVar retVar)]
    have hdisj₁ := (havoid.of_noVar hnoVar hnoProgVar (S₁.erase (.var retVar))).disjoint (fun _ => Iff.rfl)
    have hres_u : ResolvePlace ((S_f.unionLocal (S₁.applySubst sub)).Ω.erase (.var retVar)) .mut dest (h.applySubst sub) := by
      change ResolvePlace ((S_f.Ω.union (S₁.Ω.applySubst sub)).erase (.var retVar)) .mut dest (h.applySubst sub)
      rw [herase]; exact (hres.applySubst_idVar hinj hvar).frame_left hdisj₁
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hupd_sub := State.update_applySubst hinj hupd
    have hlook_u : ((S_f.unionLocal (S₁.applySubst sub)).Ω.erase (.var retVar)).lookup (h.applySubst sub) =
        some (v_p.applySubst sub) := by
      change ((S_f.Ω.union (S₁.Ω.applySubst sub)).erase (.var retVar)).lookup (h.applySubst sub) = _
      rw [herase]; exact State.lookup_union_right hdisj₁ hlook_sub
    have hupd_u : ((S_f.unionLocal (S₁.applySubst sub)).Ω.erase (.var retVar)).update (h.applySubst sub) (v_ret.applySubst sub) =
        some (S_f.Ω.union (Ω₂.applySubst sub)) := by
      change ((S_f.Ω.union (S₁.Ω.applySubst sub)).erase (.var retVar)).update _ _ = _
      rw [herase]; exact State.update_union_right hdisj₁ hlook_sub hupd_sub
    have hfresh_u : (S_f.Ω.union (Ω₂.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      have hfs : (Ω₂.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
        simpa [hfresh] using Ω₂.applySubst_apply hinj (.unnamed u)
      simp [State.union_apply, havoid.freshUnnamed u, hfs]
    have hwrite_u : ApplyAssignWriteEnv ((S_f.unionLocal (S₁.applySubst sub)).Ω.erase (.var retVar))
        (S_f.Ω.union (Ω₂.applySubst sub)) dest (h.applySubst sub) (v_p.applySubst sub) (sub.unnamed u)
        ((S_f.unionLocal (S₁.applySubst sub)).ρ.erase (progVar retVar)) (S_f.ρ.union (ρ'.applySubst sub)) := by
      change ApplyAssignWriteEnv ((S_f.Ω.union (S₁.Ω.applySubst sub)).erase (.var retVar)) _ _ _ _ _
        ((S_f.ρ.union (S₁.ρ.applySubst sub)).erase (progVar retVar)) _
      rw [herase, herase_ρ]
      exact hwrite.frame_applySubst_of_noVar havoid hnoVar hnoProgVar
        (fun ℓ => (hS₁.uniqueLoanShr ℓ).of_erase (.var retVar)) hu_out hlook
    simp only [EnvState.stepTo_applySubst, State.applySubst_set hinj, IdSubst.applyIdent_unnamed,
      EnvState.unionLocal_stepTo_right, State.union_set_right]
    exact PopReturnEnv.mk hmove_u hres_u hlook_u (by simpa using hoverwrite) hupd_u hfresh_u hwrite_u
      (by simpa using hsize_p) (by simpa using hsize_v) (by simpa [Val.applySubst_ty] using hty_bor)

/-- **Lemma D.4 (Frame Rule for `StepEvalStmtEnv` under collision-avoiding substitution)**:
    If `StepEvalStmtEnv m prog n S s res`, `S.WF`, `SubstAvoidsFrameEnv sub S_l S_f`, and `S_f`
    contains no named variables (`∀ x : Var, S_f (.var x) = none` and
    `∀ x : Var, S_f.ρ.lookup? (progVar x) = none`), then
    `StepEvalStmtEnv m prog n (S_f.unionLocal (S.applySubst sub)) s ((res.applySubst sub).unionLocalLeft S_f)`. -/
theorem StepEvalStmtEnv.frame_applySubst_of_noVar {sub : IdSubst} {m : SymMode} {prog : Prog} {n : Nat}
    {S_l S_f S : EnvState} {s : Stmt} {res : StepResultEnv}
    (heval : StepEvalStmtEnv m prog n S s res) (hwf : S.WF)
    (havoid : SubstAvoidsFrameEnv sub S_l S_f)
    (hnoVar : ∀ x : Var, S_f (.var x) = none)
    (hnoProgVar : ∀ x : Var, S_f.ρ.lookup? (progVar x) = none) :
    StepEvalStmtEnv m prog n (S_f.unionLocal (S.applySubst sub)) s ((res.applySubst sub).unionLocalLeft S_f) := by
  have hinj := havoid.inj
  have hvar := havoid.var_eq
  induction heval with
  | zero S s =>
    exact StepEvalStmtEnv.zero (S_f.unionLocal (S.applySubst sub)) s
  | @reorg _ S₀ _ _ _ hreorg _ ih =>
    exact StepEvalStmtEnv.reorg
      (hreorg.frame_applySubst_of_avoids (havoid.of_noVar hnoVar hnoProgVar S₀) hwf (fun _ => Iff.rfl))
      (ih (hreorg.preserves_wf hwf))
  | @postReorg _ _ S₁ _ _ _ heval₀ hreorg ih =>
    exact StepEvalStmtEnv.postReorg (ih hwf)
      (hreorg.frame_applySubst_of_avoids (havoid.of_noVar hnoVar hnoProgVar S₁)
        (StepEvalStmtEnv.preserves_wf hwf heval₀) (fun _ => Iff.rfl))
  | skip n S =>
    exact StepEvalStmtEnv.skip n (S_f.unionLocal (S.applySubst sub))
  | seqUnit heval₀ _ ih₀ ih₁ =>
    exact StepEvalStmtEnv.seqUnit (ih₀ hwf) (ih₁ (StepEvalStmtEnv.preserves_wf hwf heval₀))
  | seqPropagate hr _ ih₀ =>
    exact StepEvalStmtEnv.seqPropagate hr (ih₀ hwf)
  | seqDiv _ ih₀ =>
    exact StepEvalStmtEnv.seqDiv (ih₀ hwf)
  | @ifTrue _ S _ _ _ _ _ hcond _ ih =>
    exact StepEvalStmtEnv.ifTrue
      (hcond.frame_applySubst_of_avoids (havoid.of_noVar hnoVar hnoProgVar S) (fun _ => Iff.rfl))
      (ih (hcond.preserves_wf hwf))
  | @ifFalse _ S _ _ _ _ _ hcond _ ih =>
    exact StepEvalStmtEnv.ifFalse
      (hcond.frame_applySubst_of_avoids (havoid.of_noVar hnoVar hnoProgVar S) (fun _ => Iff.rfl))
      (ih (hcond.preserves_wf hwf))
  | @matchSum _ S _ _ _ _ _ _ hread hbranch _ ih =>
    have hdisj := (havoid.of_noVar hnoVar hnoProgVar S).disjoint (fun _ => Iff.rfl)
    exact StepEvalStmtEnv.matchSum
      ((hread.applySubst_idVar hinj hvar).frame_left hdisj)
      (hbranch.applySubst_idVar sub) (ih hwf)
  | @output _ S _ _ _ _ hread hcopy =>
    have hdisj := (havoid.of_noVar hnoVar hnoProgVar S).disjoint (fun _ => Iff.rfl)
    exact StepEvalStmtEnv.output
      ((hread.applySubst_idVar hinj hvar).frame_left hdisj)
      (hcopy.frame_applySubst_of_avoids havoid)
  | @assign n S S' Ω'' p rv h v v_p u ρ' hrv hres hlook hoverwrite hupd hfresh hwrite hsize_p hsize_v hty_bor =>
    have hS' := (hrv.evalVal_some hwf).1
    have hS_out := StepEvalStmtEnv.preserves_wf hwf
      (StepEvalStmtEnv.assign (prog := prog) (n := n) hrv hres hlook hoverwrite hupd hfresh hwrite hsize_p hsize_v hty_bor)
    have hu_out := hS_out.uniqueLoanShr
    rw [EnvState.Ω_stepTo] at hu_out
    have hrv_u := hrv.frame_applySubst_of_avoids (havoid.of_noVar hnoVar hnoProgVar S) (fun _ => Iff.rfl)
    have hdisj' := (havoid.of_noVar hnoVar hnoProgVar S').disjoint (fun _ => Iff.rfl)
    have hres_u := (hres.applySubst_idVar hinj hvar).frame_left hdisj'
    have hlook_sub := State.lookup_applySubst_of_eq hinj hlook
    have hupd_sub := State.update_applySubst hinj hupd
    have hfresh_u : (S_f.Ω.union (Ω''.applySubst sub)) (.unnamed (sub.unnamed u)) = none := by
      have hfs : (Ω''.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
        simpa [hfresh] using Ω''.applySubst_apply hinj (.unnamed u)
      simp [State.union_apply, havoid.freshUnnamed u, hfs]
    have hwrite_u := hwrite.frame_applySubst_of_noVar havoid hnoVar hnoProgVar
      hS'.uniqueLoanShr hu_out hlook
    simp only [StepResultEnv.applySubst_done, StepResultEnv.unionLocalLeft_done,
      EnvState.stepTo_applySubst, State.applySubst_set hinj, IdSubst.applyIdent_unnamed,
      EnvState.unionLocal_stepTo_right, State.union_set_right]
    exact StepEvalStmtEnv.assign hrv_u hres_u
      (State.lookup_union_right hdisj' hlook_sub) (by simpa using hoverwrite)
      (State.update_union_right hdisj' hlook_sub hupd_sub) hfresh_u hwrite_u
      (by simpa using hsize_p) (by simpa using hsize_v)
      (by simpa [Val.applySubst_ty] using hty_bor)
  | ret n S => exact StepEvalStmtEnv.ret n (S_f.unionLocal (S.applySubst sub))
  | panic n S => exact StepEvalStmtEnv.panic n (S_f.unionLocal (S.applySubst sub))
  | brk n S i => exact StepEvalStmtEnv.brk n (S_f.unionLocal (S.applySubst sub)) i
  | cont n S i => exact StepEvalStmtEnv.cont n (S_f.unionLocal (S.applySubst sub)) i
  | loopBreakInner _ ih => exact StepEvalStmtEnv.loopBreakInner (ih hwf)
  | loopBreakOuter _ ih => exact StepEvalStmtEnv.loopBreakOuter (ih hwf)
  | loopContinueInner heval₁ _ ih₁ ih₂ =>
    exact StepEvalStmtEnv.loopContinueInner (ih₁ hwf) (ih₂ (StepEvalStmtEnv.preserves_wf hwf heval₁))
  | loopContinueOuter _ ih => exact StepEvalStmtEnv.loopContinueOuter (ih hwf)
  | loopPanic _ ih => exact StepEvalStmtEnv.loopPanic (ih hwf)
  | loopReturn _ ih => exact StepEvalStmtEnv.loopReturn (ih hwf)
  | loopDiv _ ih => exact StepEvalStmtEnv.loopDiv (ih hwf)
  | @callRet n S₀ S₁ S₂ S₃ S₄ S₅ dest fnName args fd hfd hargs hinit hbody hdrop hpop ih =>
    have hS₁ := hargs.preserves_wf hwf
    have hS₂ := hinit.preserves_wf hS₁
    have hS₃ := StepEvalStmtEnv.preserves_wf hS₂ hbody
    have hS₄ := hdrop.preserves_wf hS₃
    have hshift : (S_f.unionLocal (S₀.applySubst sub)).freshVarShift = S₀.freshVarShift := by
      rw [EnvState.freshVarShift_unionLocal_right_of_noVar hnoVar,
          EnvState.freshVarShift_applySubst_of_var_id hinj hvar]
    have hargs' := hargs.frame_applySubst_of_noVar hwf havoid hnoVar hnoProgVar
    have hinit' := hinit.frame_applySubst_of_noVar havoid hnoVar
    have hbody' := ih hS₂
    have hdrop' := hdrop.frame_applySubst_of_noVar hS₃ havoid hnoVar hnoProgVar
    have hpop' := hpop.frame_applySubst_of_noVar hS₄ havoid hnoVar hnoProgVar
    rw [← hshift] at hargs' hinit' hbody' hdrop' hpop'
    exact StepEvalStmtEnv.callRet hfd hargs' hinit' hbody' hdrop' hpop'
  | @callPanic n S₀ S₁ S₂ S₃ dest fnName args fd hfd hargs hinit _ ih =>
    have hS₂ := hinit.preserves_wf (hargs.preserves_wf hwf)
    have hshift : (S_f.unionLocal (S₀.applySubst sub)).freshVarShift = S₀.freshVarShift := by
      rw [EnvState.freshVarShift_unionLocal_right_of_noVar hnoVar,
          EnvState.freshVarShift_applySubst_of_var_id hinj hvar]
    have hargs' := hargs.frame_applySubst_of_noVar hwf havoid hnoVar hnoProgVar
    have hinit' := hinit.frame_applySubst_of_noVar havoid hnoVar
    have hbody' := ih hS₂
    rw [← hshift] at hargs' hinit' hbody'
    exact StepEvalStmtEnv.callPanic hfd hargs' hinit' hbody'
  | @callDiv n S₀ S₁ S₂ dest fnName args fd hfd hargs hinit _ ih =>
    have hS₂ := hinit.preserves_wf (hargs.preserves_wf hwf)
    have hshift : (S_f.unionLocal (S₀.applySubst sub)).freshVarShift = S₀.freshVarShift := by
      rw [EnvState.freshVarShift_unionLocal_right_of_noVar hnoVar,
          EnvState.freshVarShift_applySubst_of_var_id hinj hvar]
    have hargs' := hargs.frame_applySubst_of_noVar hwf havoid hnoVar hnoProgVar
    have hinit' := hinit.frame_applySubst_of_noVar havoid hnoVar
    have hbody' := ih hS₂
    rw [← hshift] at hargs' hinit' hbody'
    exact StepEvalStmtEnv.callDiv hfd hargs' hinit' hbody'

/-- **Lemma D.4 (Frame Rule for terminating `StepEvalStmtEnv`, left-union form)**:
    If `StepEvalStmtEnv m prog n S_l s (.done r S_r)`, `S_l.WF`, `LeFramableEnv S_l S_r S_f`,
    `∀ x : Var, S_f (.var x) = none`, and `∀ x : Var, S_f.ρ.lookup? (progVar x) = none`, then
    `StepEvalStmtEnv m prog n (S_f.unionLocal S_l) s (.done r (S_f.unionLocal S_r))`. -/
theorem StepEvalStmtEnv.frame_left_done {m : SymMode} {prog : Prog} {n : Nat}
    {S_l S_r S_f : EnvState} {s : Stmt} {r : Outcome}
    (heval : StepEvalStmtEnv m prog n S_l s (.done r S_r)) (hwf : S_l.WF)
    (hframe : LeFramableEnv S_l S_r S_f)
    (hnoVar : ∀ x : Var, S_f (.var x) = none)
    (hnoProgVar : ∀ x : Var, S_f.ρ.lookup? (progVar x) = none) :
    StepEvalStmtEnv m prog n (S_f.unionLocal S_l) s (.done r (S_f.unionLocal S_r)) := by
  have havoid := SubstAvoidsFrameEnv.of_leFramable hframe
  simpa using heval.frame_applySubst_of_noVar hwf havoid hnoVar hnoProgVar

/-- **Lemma D.4 (Frame Rule for diverging `StepEvalStmtEnv`, left-union form)**:
    If `StepEvalStmtEnv m prog n S_l s .div`, `S_l.WF`, `LeFramableEnv S_l S_l S_f`,
    `∀ x : Var, S_f (.var x) = none`, and `∀ x : Var, S_f.ρ.lookup? (progVar x) = none`, then
    `StepEvalStmtEnv m prog n (S_f.unionLocal S_l) s .div`. -/
theorem StepEvalStmtEnv.frame_left_div {m : SymMode} {prog : Prog} {n : Nat}
    {S_l S_f : EnvState} {s : Stmt}
    (heval : StepEvalStmtEnv m prog n S_l s .div) (hwf : S_l.WF)
    (hframe : LeFramableEnv S_l S_l S_f)
    (hnoVar : ∀ x : Var, S_f (.var x) = none)
    (hnoProgVar : ∀ x : Var, S_f.ρ.lookup? (progVar x) = none) :
    StepEvalStmtEnv m prog n (S_f.unionLocal S_l) s .div := by
  have havoid := SubstAvoidsFrameEnv.of_leFramable hframe
  simpa using heval.frame_applySubst_of_noVar hwf havoid hnoVar hnoProgVar

/-- **Lemma D.4 (Frame Rule for `DivergesEnv`)**:
    If `DivergesEnv m prog S_l s`, `S_l.WF`, `LeFramableEnv S_l S_l S_f`,
    `∀ x : Var, S_f (.var x) = none`, and `∀ x : Var, S_f.ρ.lookup? (progVar x) = none`, then
    `DivergesEnv m prog (S_f.unionLocal S_l) s`. -/
theorem DivergesEnv.frame_left {m : SymMode} {prog : Prog} {S_l S_f : EnvState} {s : Stmt}
    (hdiv : DivergesEnv m prog S_l s) (hwf : S_l.WF)
    (hframe : LeFramableEnv S_l S_l S_f)
    (hnoVar : ∀ x : Var, S_f (.var x) = none)
    (hnoProgVar : ∀ x : Var, S_f.ρ.lookup? (progVar x) = none) :
    DivergesEnv m prog (S_f.unionLocal S_l) s :=
  fun n => (hdiv n).frame_left_div hwf hframe hnoVar hnoProgVar

end LeanDev.LLBCSharp
