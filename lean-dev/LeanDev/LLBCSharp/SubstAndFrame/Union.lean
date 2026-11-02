import LeanDev.LLBCSharp.SubstAndFrame.SubstPreservation

/-!
# `State.union` and `State.Disjoint` Algebra, Commutation, and Collision-Avoiding `IdSubst`
-/

namespace LeanDev.LLBCSharp

/-! ## Part 3: `State.union` and `State.Disjoint` Algebra, Commutation, and Framing -/

theorem State.applySubst_comp {sub₂ sub₁ : IdSubst}
    (hinj₂ : sub₂.Injective) (hinj₁ : sub₁.Injective) (Ω : State) :
    Ω.applySubst (sub₂.comp sub₁) = (Ω.applySubst sub₁).applySubst sub₂ := by
  have hinj_comp : (sub₂.comp sub₁).Injective := hinj₂.comp hinj₁
  apply State.ext
  · intro id''
    by_cases hex₂ : ∃ id', sub₂.applyIdent id' = id''
    · obtain ⟨id', rfl⟩ := hex₂
      rw [State.applySubst_apply hinj₂]
      by_cases hex₁ : ∃ i, sub₁.applyIdent i = id'
      · obtain ⟨i, rfl⟩ := hex₁
        have hcomp_id : sub₂.applyIdent (sub₁.applyIdent i) = (sub₂.comp sub₁).applyIdent i :=
          (IdSubst.applyIdent_comp sub₂ sub₁ i).symm
        rw [hcomp_id, State.applySubst_apply hinj_comp, State.applySubst_apply hinj₁,
          Option.map_map]
        cases Ω i <;> simp [Val.applySubst_comp]
      · cases h₁ : (Ω.applySubst sub₁) id' with
        | none =>
          simp only [Option.map_none]
          cases h₂ : (Ω.applySubst (sub₂.comp sub₁)) (sub₂.applyIdent id') with
          | none => rfl
          | some w =>
            obtain ⟨i, _, hi, _, _⟩ := State.applySubst_apply_of_some hinj_comp h₂
            rw [IdSubst.applyIdent_comp] at hi
            exact False.elim (hex₁ ⟨i, hinj₂.applyIdent hi⟩)
        | some w =>
          obtain ⟨i, _, hi, _, _⟩ := State.applySubst_apply_of_some hinj₁ h₁
          exact False.elim (hex₁ ⟨i, hi⟩)
    · cases h₁ : ((Ω.applySubst sub₁).applySubst sub₂) id'' with
      | none =>
        cases h₂ : (Ω.applySubst (sub₂.comp sub₁)) id'' with
        | none => rfl
        | some w =>
          obtain ⟨i, _, hi, _, _⟩ := State.applySubst_apply_of_some hinj_comp h₂
          rw [IdSubst.applyIdent_comp] at hi
          exact False.elim (hex₂ ⟨sub₁.applyIdent i, hi⟩)
      | some w =>
        obtain ⟨id', _, hid', _, _⟩ := State.applySubst_apply_of_some hinj₂ h₁
        exact False.elim (hex₂ ⟨id', hid'⟩)
  · simp [List.map_map, Function.comp_def, RegionAbs.applySubst_comp]

theorem State.Disjoint.symm {Ω₁ Ω₂ : State} (h : Ω₁.Disjoint Ω₂) : Ω₂.Disjoint Ω₁ :=
  ⟨fun id => (h.1 id).symm, fun absId => (h.2 absId).symm⟩

@[simp]
theorem State.union_abs (Ω₁ Ω₂ : State) :
    (Ω₁.union Ω₂).abs = Ω₁.abs ++ Ω₂.abs := rfl

theorem foldr_set_apply_of_not_mem (xs : List (Ident × Val)) (Ω₁ : State) (i : Ident)
    (hnot : ∀ v, (i, v) ∉ xs) :
    (xs.foldr (fun (id, v) acc => acc.set id v) Ω₁) i = Ω₁ i := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, w⟩
    simp only [List.foldr_cons, State.set_apply]
    have hne : i ≠ k := fun heq => by
      subst heq
      exact hnot w (.head tl)
    rw [beq_false_of_ne hne]
    exact ih (fun v hv => hnot v (.tail (k, w) hv))

theorem foldr_set_apply_of_mem (xs : List (Ident × Val)) (Ω₁ : State) (i : Ident) (v : Val)
    (hmem : (i, v) ∈ xs)
    (huniq : ∀ w₁ w₂, (i, w₁) ∈ xs → (i, w₂) ∈ xs → w₁ = w₂) :
    (xs.foldr (fun (id, v) acc => acc.set id v) Ω₁) i = some v := by
  induction xs with
  | nil => nomatch hmem
  | cons hd tl ih =>
    rcases hd with ⟨k, w⟩
    simp only [List.foldr_cons, State.set_apply]
    by_cases heq : i = k
    · subst heq
      have hvw : v = w := huniq v w hmem (.head tl)
      simp [hvw]
    · rw [beq_false_of_ne heq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hmem with hhd | htl
      · cases hhd; exact False.elim (heq rfl)
      · exact ih htl (fun w₁ w₂ h₁ h₂ => huniq w₁ w₂ (.tail (k, w) h₁) (.tail (k, w) h₂))

@[simp]
theorem State.union_apply (Ω₁ Ω₂ : State) (i : Ident) :
    (Ω₁.union Ω₂) i = (Ω₂ i).or (Ω₁ i) := by
  change ((Iris.Std.FiniteMap.toList (M := StateF) Ω₂.env).foldr
    (fun (id, v) acc => acc.set id v) Ω₁) i = (Ω₂ i).or (Ω₁ i)
  cases h₂ : Ω₂ i with
  | none =>
    simp only [Option.none_or]
    apply foldr_set_apply_of_not_mem
    intro v hmem
    have hget : Ω₂ i = some v :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω₂.env) (k := i) (v := v)).mp hmem
    rw [h₂] at hget
    contradiction
  | some v =>
    simp only [Option.some_or]
    apply foldr_set_apply_of_mem _ _ _ v
    · exact (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω₂.env) (k := i) (v := v)).mpr h₂
    · intro w₁ w₂ h₁ h₂
      have hg₁ : Ω₂ i = some w₁ :=
        (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω₂.env) (k := i) (v := w₁)).mp h₁
      have hg₂ : Ω₂ i = some w₂ :=
        (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω₂.env) (k := i) (v := w₂)).mp h₂
      rw [hg₁] at hg₂
      exact Option.some.inj hg₂

theorem State.union_apply_of_right_some {Ω₁ Ω₂ : State} {i : Ident} {v : Val}
    (h : Ω₂ i = some v) : (Ω₁.union Ω₂) i = some v := by
  simp [h]

theorem State.union_apply_of_right_none {Ω₁ Ω₂ : State} {i : Ident}
    (h : Ω₂ i = none) : (Ω₁.union Ω₂) i = Ω₁ i := by
  simp [h]

theorem State.union_apply_of_left_some {Ω₁ Ω₂ : State} {i : Ident} {v : Val}
    (hdisj : Ω₁ i = none ∨ Ω₂ i = none) (h : Ω₁ i = some v) :
    (Ω₁.union Ω₂) i = some v := by
  rcases hdisj with h₁ | h₂
  · rw [h] at h₁; contradiction
  · simp [h, h₂]

theorem State.union_apply_of_left_none {Ω₁ Ω₂ : State} {i : Ident}
    (h : Ω₁ i = none) : (Ω₁.union Ω₂) i = Ω₂ i := by
  cases h₂ : Ω₂ i <;> simp [h, h₂]

theorem State.union_env_comm_of_disjoint {Ω₁ Ω₂ : State}
    (hdisj : ∀ id : Ident, Ω₁ id = none ∨ Ω₂ id = none) (i : Ident) :
    (Ω₁.union Ω₂) i = (Ω₂.union Ω₁) i := by
  rcases hdisj i with h₁ | h₂
  · simp [h₁]
  · simp [h₂]

theorem State.union_comm_of_disjoint_of_abs_nil {Ω₁ Ω₂ : State}
    (hdisj : ∀ id : Ident, Ω₁ id = none ∨ Ω₂ id = none)
    (habs : Ω₁.abs = [] ∨ Ω₂.abs = []) :
    Ω₁.union Ω₂ = Ω₂.union Ω₁ := by
  apply State.ext
  · exact State.union_env_comm_of_disjoint hdisj
  · rcases habs with h₁ | h₂
    · simp [h₁]
    · simp [h₂]

theorem State.union_set_right (Ω₁ Ω₂ : State) (id : Ident) (v : Val) :
    Ω₁.union (Ω₂.set id v) = (Ω₁.union Ω₂).set id v := by
  apply State.ext
  · intro i
    simp only [State.union_apply, State.set_apply]
    split <;> rfl
  · rfl

theorem State.union_set_left {Ω₁ Ω₂ : State} {id : Ident} (hnone : Ω₂ id = none) (v : Val) :
    (Ω₁.set id v).union Ω₂ = (Ω₁.union Ω₂).set id v := by
  apply State.ext
  · intro i
    simp only [State.union_apply, State.set_apply]
    by_cases h : i == id
    · have heq := eq_of_beq h; subst heq
      simp [hnone]
    · simp [h]
  · rfl

theorem State.union_erase_ (Ω₁ Ω₂ : State) (id : Ident) :
    (Ω₁.erase id).union (Ω₂.erase id) = (Ω₁.union Ω₂).erase id := by
  apply State.ext
  · intro i
    simp only [State.union_apply, State.erase_apply]
    split <;> rfl
  · rfl

theorem State.union_erase_right {Ω₁ Ω₂ : State} {id : Ident} (hnone : Ω₁ id = none) :
    Ω₁.union (Ω₂.erase id) = (Ω₁.union Ω₂).erase id := by
  apply State.ext
  · intro i
    simp only [State.union_apply, State.erase_apply]
    by_cases h : i == id
    · have heq := eq_of_beq h; subst heq
      simp [hnone]
    · simp [h]
  · rfl

theorem State.union_erase_left {Ω₁ Ω₂ : State} {id : Ident} (hnone : Ω₂ id = none) :
    (Ω₁.erase id).union Ω₂ = (Ω₁.union Ω₂).erase id := by
  apply State.ext
  · intro i
    simp only [State.union_apply, State.erase_apply]
    by_cases h : i == id
    · have heq := eq_of_beq h; subst heq
      simp [hnone]
    · simp [h]
  · rfl

theorem State.union_pushAbs_right (Ω₁ Ω₂ : State) (A : RegionAbs) :
    Ω₁.union (Ω₂.pushAbs A) = (Ω₁.union Ω₂).pushAbs A := by
  apply State.ext
  · intro i; simp
  · simp [State.pushAbs, List.append_assoc]

theorem State.union_pushAbsList_right (Ω₁ Ω₂ : State) (As : List RegionAbs) :
    Ω₁.union (Ω₂.pushAbsList As) = (Ω₁.union Ω₂).pushAbsList As := by
  apply State.ext
  · intro i; simp
  · simp [State.pushAbsList, List.append_assoc]

theorem State.union_pushAbs_left_of_abs_nil {Ω₁ Ω₂ : State} (habs : Ω₂.abs = []) (A : RegionAbs) :
    (Ω₁.pushAbs A).union Ω₂ = (Ω₁.union Ω₂).pushAbs A := by
  apply State.ext
  · intro i; simp
  · simp [State.pushAbs, habs]

theorem State.union_pushAbsList_left_of_abs_nil {Ω₁ Ω₂ : State} (habs : Ω₂.abs = []) (As : List RegionAbs) :
    (Ω₁.pushAbsList As).union Ω₂ = (Ω₁.union Ω₂).pushAbsList As := by
  apply State.ext
  · intro i; simp
  · simp [State.pushAbsList, habs]

@[simp]
theorem State.findAbs?_union (Ω₁ Ω₂ : State) (absId : AbsId) :
    (Ω₁.union Ω₂).findAbs? absId = (Ω₁.findAbs? absId).or (Ω₂.findAbs? absId) := by
  simp [State.findAbs?, List.find?_append]

theorem State.not_freshAbsId_of_findAbs?_some {Ω : State} {absId : AbsId} {A : RegionAbs}
    (hfind : Ω.findAbs? absId = some A) :
    ¬ Ω.FreshAbsId absId := by
  simp only [State.findAbs?] at hfind
  have hmem := List.mem_of_find?_eq_some hfind
  have hbeq := List.find?_some hfind
  exact fun hfresh => hfresh ⟨A, hmem, eq_of_beq hbeq⟩

private theorem State.findAbs?_eq_none_of_freshAbsId {Ω : State} {absId : AbsId}
    (hfresh : Ω.FreshAbsId absId) :
    Ω.findAbs? absId = none := by
  cases h : Ω.findAbs? absId with
  | none => rfl
  | some A => exact False.elim (State.not_freshAbsId_of_findAbs?_some h hfresh)

theorem State.findAbs?_union_right {Ω₁ Ω₂ : State} {absId : AbsId}
    (hfresh₁ : Ω₁.FreshAbsId absId) :
    (Ω₁.union Ω₂).findAbs? absId = Ω₂.findAbs? absId := by
  simp [State.findAbs?_eq_none_of_freshAbsId hfresh₁]

theorem State.findAbs?_union_left {Ω₁ Ω₂ : State} {absId : AbsId} {A : RegionAbs}
    (hfind₁ : Ω₁.findAbs? absId = some A) :
    (Ω₁.union Ω₂).findAbs? absId = some A := by
  simp [hfind₁]

theorem State.updateAbsVals_of_freshAbsId {Ω : State} {absId : AbsId}
    (hfresh : Ω.FreshAbsId absId) (vals' : List Val) :
    Ω.updateAbsVals absId vals' = Ω := by
  apply State.ext
  · intro _; rfl
  · simp only [State.updateAbsVals]
    apply list_map_eq_self
    intro A hA
    have hne : A.absId ≠ absId := fun heq => hfresh ⟨A, hA, heq⟩
    simp [beq_false_of_ne hne]

theorem State.removeAbs_of_freshAbsId {Ω : State} {absId : AbsId}
    (hfresh : Ω.FreshAbsId absId) :
    Ω.removeAbs absId = Ω := by
  apply State.ext
  · intro _; rfl
  · simp only [State.removeAbs, List.filter_eq_self]
    intro A hA
    have hne : A.absId ≠ absId := fun heq => hfresh ⟨A, hA, heq⟩
    simp [hne]

theorem State.union_updateAbsVals (Ω₁ Ω₂ : State) (absId : AbsId) (vals' : List Val) :
    (Ω₁.union Ω₂).updateAbsVals absId vals' =
      (Ω₁.updateAbsVals absId vals').union (Ω₂.updateAbsVals absId vals') := by
  apply State.ext
  · intro i; simp
  · simp [State.updateAbsVals, List.map_append]

theorem State.union_updateAbsVals_right {Ω₁ Ω₂ : State} {absId : AbsId}
    (hfresh₁ : Ω₁.FreshAbsId absId) (vals' : List Val) :
    (Ω₁.union Ω₂).updateAbsVals absId vals' =
      Ω₁.union (Ω₂.updateAbsVals absId vals') := by
  rw [State.union_updateAbsVals, State.updateAbsVals_of_freshAbsId hfresh₁]

theorem State.union_updateAbsVals_left {Ω₁ Ω₂ : State} {absId : AbsId}
    (hfresh₂ : Ω₂.FreshAbsId absId) (vals' : List Val) :
    (Ω₁.union Ω₂).updateAbsVals absId vals' =
      (Ω₁.updateAbsVals absId vals').union Ω₂ := by
  rw [State.union_updateAbsVals, State.updateAbsVals_of_freshAbsId hfresh₂]

theorem State.union_removeAbs (Ω₁ Ω₂ : State) (absId : AbsId) :
    (Ω₁.union Ω₂).removeAbs absId =
      (Ω₁.removeAbs absId).union (Ω₂.removeAbs absId) := by
  apply State.ext
  · intro i; simp
  · simp [State.removeAbs, List.filter_append]

theorem State.union_removeAbs_right {Ω₁ Ω₂ : State} {absId : AbsId}
    (hfresh₁ : Ω₁.FreshAbsId absId) :
    (Ω₁.union Ω₂).removeAbs absId = Ω₁.union (Ω₂.removeAbs absId) := by
  rw [State.union_removeAbs, State.removeAbs_of_freshAbsId hfresh₁]

theorem State.union_removeAbs_left {Ω₁ Ω₂ : State} {absId : AbsId}
    (hfresh₂ : Ω₂.FreshAbsId absId) :
    (Ω₁.union Ω₂).removeAbs absId = (Ω₁.removeAbs absId).union Ω₂ := by
  rw [State.union_removeAbs, State.removeAbs_of_freshAbsId hfresh₂]

private theorem Val.substLoan_eq_self_of_containsLoan_false_priv {v : Val} {ℓ_new ℓ_old : Loan}
    (hnot : v.containsLoan ℓ_old = Bool.false) :
    v.substLoan ℓ_new ℓ_old = v := by
  induction v with
  | lit _ | bot _ | sym _ _ | ignored _ => rfl
  | left v _ ih | right v _ ih =>
    simp [Val.containsLoan] at hnot
    simp [Val.substLoan, ih hnot]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.containsLoan, Bool.or_eq_false_iff] at hnot
    simp [Val.substLoan, ih₀ hnot.1, ih₁ hnot.2]
  | loanMut ℓ _ | borrowShr ℓ | borrowRes ℓ =>
    simp only [Val.containsLoan] at hnot
    have hne : (ℓ == ℓ_old) = Bool.false := by
      rw [BEq.comm]; exact hnot
    simp [Val.substLoan, hne]
  | borrowMut ℓ v ih | loanShr ℓ v ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hnot
    have hne : (ℓ == ℓ_old) = Bool.false := by
      rw [BEq.comm]; exact hnot.1
    simp [Val.substLoan, hne, ih hnot.2]

theorem State.substLoan_of_freshLoan {Ω : State} {ℓ_new ℓ_old : Loan}
    (hfresh : Ω.FreshLoan ℓ_old) :
    Ω.substLoan ℓ_new ℓ_old = Ω := by
  apply State.ext
  · intro i
    simp only [State.substLoan_apply]
    cases h : Ω i with
    | none => rfl
    | some v =>
      simp only [Option.map_some, Option.some.injEq]
      apply Val.substLoan_eq_self_of_containsLoan_false_priv
      cases hcon : v.containsLoan ℓ_old with
      | false => rfl
      | true => exact False.elim (hfresh (Or.inl ⟨i, v, h, hcon⟩))
  · simp only [State.substLoan]
    apply list_map_eq_self
    intro A hA
    cases A
    simp only [RegionAbs.substLoan, RegionAbs.mk.injEq, true_and]
    apply list_map_eq_self
    intro v hv
    apply Val.substLoan_eq_self_of_containsLoan_false_priv
    cases hcon : v.containsLoan ℓ_old with
    | false => rfl
    | true =>
      refine False.elim (hfresh (Or.inr ⟨_, hA, ?_⟩))
      simp only [RegionAbs.containsLoan, List.any_eq_true]
      exact ⟨v, hv, hcon⟩

theorem State.union_substLoan (Ω₁ Ω₂ : State) (ℓ_new ℓ_old : Loan) :
    (Ω₁.union Ω₂).substLoan ℓ_new ℓ_old =
      (Ω₁.substLoan ℓ_new ℓ_old).union (Ω₂.substLoan ℓ_new ℓ_old) := by
  apply State.ext
  · intro i
    simp only [State.substLoan_apply, State.union_apply]
    cases Ω₂ i <;> cases Ω₁ i <;> rfl
  · simp [State.substLoan, List.map_append]

theorem State.union_substLoan_right {Ω₁ Ω₂ : State} {ℓ_new ℓ_old : Loan}
    (hfresh₁ : Ω₁.FreshLoan ℓ_old) :
    (Ω₁.union Ω₂).substLoan ℓ_new ℓ_old =
      Ω₁.union (Ω₂.substLoan ℓ_new ℓ_old) := by
  rw [State.union_substLoan, State.substLoan_of_freshLoan hfresh₁]

theorem State.union_substLoan_left {Ω₁ Ω₂ : State} {ℓ_new ℓ_old : Loan}
    (hfresh₂ : Ω₂.FreshLoan ℓ_old) :
    (Ω₁.union Ω₂).substLoan ℓ_new ℓ_old =
      (Ω₁.substLoan ℓ_new ℓ_old).union Ω₂ := by
  rw [State.union_substLoan, State.substLoan_of_freshLoan hfresh₂]

theorem State.union_substSym (Ω₁ Ω₂ : State) (σ : SymId) (w : Val) :
    (Ω₁.union Ω₂).substSym σ w =
      (Ω₁.substSym σ w).union (Ω₂.substSym σ w) := by
  apply State.ext
  · intro i
    simp only [State.substSym_apply, State.union_apply]
    cases Ω₂ i <;> cases Ω₁ i <;> rfl
  · simp [State.substSym, List.map_append]

theorem State.union_substSym_right {Ω₁ Ω₂ : State} {σ : SymId} (hfresh₁ : Ω₁.FreshSym σ) (w : Val) :
    (Ω₁.union Ω₂).substSym σ w = Ω₁.union (Ω₂.substSym σ w) := by
  rw [State.union_substSym, State.substSym_of_freshSym hfresh₁ w]

theorem State.union_substSym_left {Ω₁ Ω₂ : State} {σ : SymId} (hfresh₂ : Ω₂.FreshSym σ) (w : Val) :
    (Ω₁.union Ω₂).substSym σ w = (Ω₁.substSym σ w).union Ω₂ := by
  rw [State.union_substSym, State.substSym_of_freshSym hfresh₂ w]

/-- A hole `h` is disjoint from a frame state `Ω_f` if its root identifier or region abstraction ID
    is absent from `Ω_f`. -/
def Hole.DisjointFrom (h : Hole) (Ω_f : State) : Prop :=
  match h.root with
  | .id i => Ω_f i = none
  | .abs absId _ => Ω_f.FreshAbsId absId

@[simp]
theorem Hole.DisjointFrom_id (i : Ident) (Ω_f : State) :
    (Hole.id i).DisjointFrom Ω_f ↔ Ω_f i = none := Iff.rfl

@[simp]
theorem Hole.DisjointFrom_abs (absId : AbsId) (idx : Nat) (Ω_f : State) :
    (Hole.abs absId idx).DisjointFrom Ω_f ↔ Ω_f.FreshAbsId absId := Iff.rfl

@[simp]
theorem Hole.DisjointFrom_step (h : Hole) (δ : ValStep) (Ω_f : State) :
    (Hole.step h δ).DisjointFrom Ω_f ↔ h.DisjointFrom Ω_f := Iff.rfl

theorem Hole.DisjointFrom.of_lookup_right {Ω₁ Ω₂ : State} {h : Hole} {v : Val}
    (hdisj : Ω₁.Disjoint Ω₂) (hlook : Ω₂.lookup h = some v) :
    h.DisjointFrom Ω₁ := by
  obtain ⟨v₀, hv₀⟩ := State.lookup_root_isSome hlook
  unfold Hole.DisjointFrom
  cases hr : h.root with
  | id i =>
    rw [hr] at hv₀
    simp only [Hole.ofRoot, State.lookup] at hv₀
    rcases hdisj.1 i with h₁ | h₂
    · exact h₁
    · rw [h₂] at hv₀; contradiction
  | abs absId idx =>
    rw [hr] at hv₀
    simp only [Hole.ofRoot, State.lookup] at hv₀
    cases hfind : Ω₂.findAbs? absId with
    | none => simp [hfind] at hv₀
    | some A =>
      rcases hdisj.2 absId with h₁ | h₂
      · exact h₁
      · exact False.elim (State.not_freshAbsId_of_findAbs?_some hfind h₂)

theorem Hole.DisjointFrom.of_lookup_left {Ω₁ Ω₂ : State} {h : Hole} {v : Val}
    (hdisj : Ω₁.Disjoint Ω₂) (hlook : Ω₁.lookup h = some v) :
    h.DisjointFrom Ω₂ :=
  Hole.DisjointFrom.of_lookup_right hdisj.symm hlook

theorem State.lookup_union_right_of_disjointFrom {Ω₁ Ω₂ : State} {h : Hole}
    (hdisj : h.DisjointFrom Ω₁) :
    (Ω₁.union Ω₂).lookup h = Ω₂.lookup h := by
  induction h with
  | id i =>
    simp only [Hole.DisjointFrom_id] at hdisj
    simp [State.lookup, State.union_apply_of_left_none hdisj]
  | abs absId idx =>
    simp only [Hole.DisjointFrom_abs] at hdisj
    simp [State.lookup, State.findAbs?_union_right hdisj]
  | step h δ ih =>
    have hlook := ih hdisj
    cases δ <;> simp [State.lookup, hlook]

theorem State.lookup_union_left_of_disjointFrom {Ω₁ Ω₂ : State} {h : Hole}
    (hdisj : h.DisjointFrom Ω₂) :
    (Ω₁.union Ω₂).lookup h = Ω₁.lookup h := by
  induction h with
  | id i =>
    simp only [Hole.DisjointFrom_id] at hdisj
    simp [State.lookup, State.union_apply_of_right_none hdisj]
  | abs absId idx =>
    simp only [Hole.DisjointFrom_abs] at hdisj
    simp [State.lookup, State.findAbs?_eq_none_of_freshAbsId hdisj]
  | step h δ ih =>
    have hlook := ih hdisj
    cases δ <;> simp [State.lookup, hlook]

theorem State.lookup_union_right {Ω₁ Ω₂ : State} {h : Hole} {v : Val}
    (hdisj : Ω₁.Disjoint Ω₂) (hlook : Ω₂.lookup h = some v) :
    (Ω₁.union Ω₂).lookup h = some v := by
  rw [State.lookup_union_right_of_disjointFrom (Hole.DisjointFrom.of_lookup_right hdisj hlook), hlook]

theorem State.lookup_union_left {Ω₁ Ω₂ : State} {h : Hole} {v : Val}
    (hdisj : Ω₁.Disjoint Ω₂) (hlook : Ω₁.lookup h = some v) :
    (Ω₁.union Ω₂).lookup h = some v := by
  rw [State.lookup_union_left_of_disjointFrom (Hole.DisjointFrom.of_lookup_left hdisj hlook), hlook]

theorem State.update_union_right_of_disjointFrom {Ω₁ Ω₂ Ω₂' : State} {h : Hole} {w : Val}
    (hdisj : h.DisjointFrom Ω₁) (hupd : Ω₂.update h w = some Ω₂') :
    (Ω₁.union Ω₂).update h w = some (Ω₁.union Ω₂') := by
  induction h generalizing w Ω₂' with
  | id i =>
    simp only [ State.update, Option.some.injEq] at hupd ⊢
    subst hupd
    exact (State.union_set_right Ω₁ Ω₂ i w).symm
  | abs absId idx =>
    simp only [Hole.DisjointFrom_abs] at hdisj
    simp only [State.update, State.findAbs?_union_right hdisj] at hupd ⊢
    cases hfind : Ω₂.findAbs? absId with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd ⊢
      split at hupd <;> try contradiction
      rename_i hlt
      simp only [Option.some.injEq] at hupd
      subst hupd
      simp [hlt, State.union_updateAbsVals_right hdisj]
  | step h δ ih =>
    have hlook_eq := State.lookup_union_right_of_disjointFrom (h := h) (Ω₂ := Ω₂) hdisj
    cases δ <;> simp only [State.update] at hupd ⊢ <;> rw [hlook_eq]
    · split at hupd <;> try contradiction
      exact ih hdisj hupd
    · split at hupd <;> try contradiction
      exact ih hdisj hupd
    · split at hupd <;> try contradiction
      exact ih hdisj hupd
    · split at hupd <;> try contradiction
      exact ih hdisj hupd
    · split at hupd <;> try contradiction
      exact ih hdisj hupd
    · split at hupd <;> try contradiction
      exact ih hdisj hupd

theorem State.update_union_left_of_disjointFrom {Ω₁ Ω₁' Ω₂ : State} {h : Hole} {w : Val}
    (hdisj : h.DisjointFrom Ω₂) (hupd : Ω₁.update h w = some Ω₁') :
    (Ω₁.union Ω₂).update h w = some (Ω₁'.union Ω₂) := by
  induction h generalizing w Ω₁' with
  | id i =>
    simp only [Hole.DisjointFrom_id] at hdisj
    simp only [State.update, Option.some.injEq] at hupd ⊢
    subst hupd
    exact (State.union_set_left hdisj w).symm
  | abs absId idx =>
    simp only [Hole.DisjointFrom_abs] at hdisj
    have hnone₂ : Ω₂.findAbs? absId = none := State.findAbs?_eq_none_of_freshAbsId hdisj
    simp only [State.update, State.findAbs?_union, hnone₂, Option.or_none] at hupd ⊢
    cases hfind : Ω₁.findAbs? absId with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd ⊢
      split at hupd <;> try contradiction
      rename_i hlt
      simp only [Option.some.injEq] at hupd
      subst hupd
      simp [hlt, State.union_updateAbsVals_left hdisj]
  | step h δ ih =>
    have hlook_eq := State.lookup_union_left_of_disjointFrom (h := h) (Ω₁ := Ω₁) hdisj
    cases δ <;> simp only [State.update] at hupd ⊢ <;> rw [hlook_eq]
    · split at hupd <;> try contradiction
      exact ih hdisj hupd
    · split at hupd <;> try contradiction
      exact ih hdisj hupd
    · split at hupd <;> try contradiction
      exact ih hdisj hupd
    · split at hupd <;> try contradiction
      exact ih hdisj hupd
    · split at hupd <;> try contradiction
      exact ih hdisj hupd
    · split at hupd <;> try contradiction
      exact ih hdisj hupd

theorem State.update_union_right {Ω₁ Ω₂ Ω₂' : State} {h : Hole} {v w : Val}
    (hdisj : Ω₁.Disjoint Ω₂) (hlook : Ω₂.lookup h = some v) (hupd : Ω₂.update h w = some Ω₂') :
    (Ω₁.union Ω₂).update h w = some (Ω₁.union Ω₂') :=
  State.update_union_right_of_disjointFrom (Hole.DisjointFrom.of_lookup_right hdisj hlook) hupd

theorem State.update_union_left {Ω₁ Ω₁' Ω₂ : State} {h : Hole} {v w : Val}
    (hdisj : Ω₁.Disjoint Ω₂) (hlook : Ω₁.lookup h = some v) (hupd : Ω₁.update h w = some Ω₁') :
    (Ω₁.union Ω₂).update h w = some (Ω₁'.union Ω₂) :=
  State.update_union_left_of_disjointFrom (Hole.DisjointFrom.of_lookup_left hdisj hlook) hupd

theorem State.FreshAbsId.update_iff {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') (absId : AbsId) :
    Ω'.FreshAbsId absId ↔ Ω.FreshAbsId absId := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    exact Iff.rfl
  | abs a idx =>
    simp only [State.update] at hupd
    cases hfind : Ω.findAbs? a with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      simp only [Option.some.injEq] at hupd
      subst hupd
      constructor
      · intro hfresh ⟨B, hB, hEq⟩
        refine hfresh ⟨if B.absId == a then { B with vals := A.vals.set idx w } else B, ?_, ?_⟩
        · simp only [State.updateAbsVals, List.mem_map]
          exact ⟨B, hB, rfl⟩
        · split <;> exact hEq
      · intro hfresh ⟨B', hB', hEq⟩
        simp only [State.updateAbsVals, List.mem_map] at hB'
        obtain ⟨B, hB, rfl⟩ := hB'
        refine hfresh ⟨B, hB, ?_⟩
        split at hEq <;> exact hEq
  | step h δ ih =>
    cases δ <;> simp only [State.update] at hupd
    · split at hupd <;> try contradiction
      exact ih hupd
    · split at hupd <;> try contradiction
      exact ih hupd
    · split at hupd <;> try contradiction
      exact ih hupd
    · split at hupd <;> try contradiction
      exact ih hupd
    · split at hupd <;> try contradiction
      exact ih hupd
    · split at hupd <;> try contradiction
      exact ih hupd

theorem State.Disjoint.update_right {Ω₁ Ω₂ Ω₂' : State} {h : Hole} {v w : Val}
    (hdisj : Ω₁.Disjoint Ω₂) (hlook : Ω₂.lookup h = some v) (hupd : Ω₂.update h w = some Ω₂') :
    Ω₁.Disjoint Ω₂' := by
  refine ⟨fun id => ?_, fun absId => ?_⟩
  · rw [State.update_eq_none_iff hlook hupd id]
    exact hdisj.1 id
  · rw [State.FreshAbsId.update_iff hupd absId]
    exact hdisj.2 absId

theorem State.Disjoint.update_left {Ω₁ Ω₁' Ω₂ : State} {h : Hole} {v w : Val}
    (hdisj : Ω₁.Disjoint Ω₂) (hlook : Ω₁.lookup h = some v) (hupd : Ω₁.update h w = some Ω₁') :
    Ω₁'.Disjoint Ω₂ :=
  (hdisj.symm.update_right hlook hupd).symm

theorem State.lookupAll_union_right {Ω₁ Ω₂ : State} {hs : List Hole} {v : Val}
    (hdisj : Ω₁.Disjoint Ω₂) (hlooks : Ω₂.lookupAll hs v) :
    (Ω₁.union Ω₂).lookupAll hs v := by
  intro h hh
  exact State.lookup_union_right hdisj (hlooks h hh)

theorem State.lookupAll_union_left {Ω₁ Ω₂ : State} {hs : List Hole} {v : Val}
    (hdisj : Ω₁.Disjoint Ω₂) (hlooks : Ω₁.lookupAll hs v) :
    (Ω₁.union Ω₂).lookupAll hs v := by
  intro h hh
  exact State.lookup_union_left hdisj (hlooks h hh)

theorem State.updateAll_union_right_of_disjointFrom {Ω₁ Ω₂ Ω₂' : State} {hs : List Hole} {w : Val}
    (hdisj : ∀ h ∈ hs, h.DisjointFrom Ω₁) (hupds : Ω₂.updateAll hs w = some Ω₂') :
    (Ω₁.union Ω₂).updateAll hs w = some (Ω₁.union Ω₂') := by
  induction hs generalizing Ω₂ with
  | nil =>
    simp [State.updateAll] at hupds ⊢
    subst hupds; rfl
  | cons h hs ih =>
    simp only [State.updateAll] at hupds ⊢
    cases hupd₁ : Ω₂.update h w with
    | none => simp [hupd₁] at hupds
    | some Ω₂_mid =>
      simp only [hupd₁] at hupds
      rw [State.update_union_right_of_disjointFrom (hdisj h (.head hs)) hupd₁]
      exact ih (fun h' hh' => hdisj h' (.tail h hh')) hupds

theorem State.updateAll_union_left_of_disjointFrom {Ω₁ Ω₁' Ω₂ : State} {hs : List Hole} {w : Val}
    (hdisj : ∀ h ∈ hs, h.DisjointFrom Ω₂) (hupds : Ω₁.updateAll hs w = some Ω₁') :
    (Ω₁.union Ω₂).updateAll hs w = some (Ω₁'.union Ω₂) := by
  induction hs generalizing Ω₁ with
  | nil =>
    simp [State.updateAll] at hupds ⊢
    subst hupds; rfl
  | cons h hs ih =>
    simp only [State.updateAll] at hupds ⊢
    cases hupd₁ : Ω₁.update h w with
    | none => simp [hupd₁] at hupds
    | some Ω₁_mid =>
      simp only [hupd₁] at hupds
      rw [State.update_union_left_of_disjointFrom (hdisj h (.head hs)) hupd₁]
      exact ih (fun h' hh' => hdisj h' (.tail h hh')) hupds

theorem State.updateAll_union_right {Ω₁ Ω₂ Ω₂' : State} {hs : List Hole} {v w : Val}
    (hdisj : Ω₁.Disjoint Ω₂) (hlooks : Ω₂.lookupAll hs v) (hupds : Ω₂.updateAll hs w = some Ω₂') :
    (Ω₁.union Ω₂).updateAll hs w = some (Ω₁.union Ω₂') :=
  State.updateAll_union_right_of_disjointFrom
    (fun h hh => Hole.DisjointFrom.of_lookup_right hdisj (hlooks h hh)) hupds

theorem State.updateAll_union_left {Ω₁ Ω₁' Ω₂ : State} {hs : List Hole} {v w : Val}
    (hdisj : Ω₁.Disjoint Ω₂) (hlooks : Ω₁.lookupAll hs v) (hupds : Ω₁.updateAll hs w = some Ω₁') :
    (Ω₁.union Ω₂).updateAll hs w = some (Ω₁'.union Ω₂) :=
  State.updateAll_union_left_of_disjointFrom
    (fun h hh => Hole.DisjointFrom.of_lookup_left hdisj (hlooks h hh)) hupds

theorem State.FreshLoan.union {Ω₁ Ω₂ : State} {ℓ : Loan}
    (h₁ : Ω₁.FreshLoan ℓ) (h₂ : Ω₂.FreshLoan ℓ) :
    (Ω₁.union Ω₂).FreshLoan ℓ := by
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

theorem State.FreshSym.union {Ω₁ Ω₂ : State} {σ : SymId}
    (h₁ : Ω₁.FreshSym σ) (h₂ : Ω₂.FreshSym σ) :
    (Ω₁.union Ω₂).FreshSym σ := by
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

theorem State.FreshAbsId.union {Ω₁ Ω₂ : State} {absId : AbsId}
    (h₁ : Ω₁.FreshAbsId absId) (h₂ : Ω₂.FreshAbsId absId) :
    (Ω₁.union Ω₂).FreshAbsId absId := by
  rintro ⟨A, hA, hEq⟩
  simp only [State.union_abs, List.mem_append] at hA
  rcases hA with hA₁ | hA₂
  · exact h₁ ⟨A, hA₁, hEq⟩
  · exact h₂ ⟨A, hA₂, hEq⟩

theorem State.not_containsBorrowShrRes_union {Ω₁ Ω₂ : State} {ℓ : Loan}
    (h₁ : ¬ Ω₁.containsBorrowShrRes ℓ) (h₂ : ¬ Ω₂.containsBorrowShrRes ℓ) :
    ¬ (Ω₁.union Ω₂).containsBorrowShrRes ℓ := by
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

private theorem Val.containsBorrowShrRes_false_of_hasNoBorrows_priv {v : Val}
    (hno : v.hasNoBorrows = Bool.true) (ℓ : Loan) :
    v.containsBorrowShrRes ℓ = Bool.false := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | sym _ _ | ignored _ => rfl
  | left v _ ih | right v _ ih | loanShr _ v ih =>
    simp [Val.hasNoBorrows] at hno
    exact ih hno
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.hasNoBorrows] at hno
    simp [Val.containsBorrowShrRes, ih₀ hno.1, ih₁ hno.2]
  | borrowMut _ _ | borrowShr _ | borrowRes _ =>
    simp [Val.hasNoBorrows] at hno

theorem State.not_containsBorrowShrRes_of_not_containsAnyBorrow {Ω : State}
    (hno : ¬ Ω.containsAnyBorrow) (ℓ : Loan) :
    ¬ Ω.containsBorrowShrRes ℓ := by
  rintro (⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · refine hno (Or.inl ⟨id, v, hlook, ?_⟩)
    cases hbor : v.hasNoBorrows with
    | false => rfl
    | true =>
      rw [Val.containsBorrowShrRes_false_of_hasNoBorrows_priv hbor ℓ] at hcon
      contradiction
  · simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hcon
    obtain ⟨v, hv, hcon_v⟩ := hcon
    refine hno (Or.inr ⟨A, hA, v, hv, ?_⟩)
    cases hbor : v.hasNoBorrows with
    | false => rfl
    | true =>
      rw [Val.containsBorrowShrRes_false_of_hasNoBorrows_priv hbor ℓ] at hcon_v
      contradiction

/-! ## Part 4A: Collision-Avoiding `IdSubst` and Lemma D.3 (`StateRel.frame`) -/

/-- Decidable check for whether loan `ℓ` occurs in `Ω`. -/
def State.hasLoanB (Ω : State) (ℓ : Loan) : Bool :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).any (fun kv => kv.2.containsLoan ℓ) ||
  Ω.abs.any (fun A => A.containsLoan ℓ)

theorem State.hasLoanB_eq_true_iff (Ω : State) (ℓ : Loan) :
    Ω.hasLoanB ℓ = Bool.true ↔ Ω.containsLoan ℓ := by
  simp only [State.hasLoanB, State.containsLoan, Bool.or_eq_true, List.any_eq_true, Prod.exists]
  constructor
  · rintro (⟨id, v, hmem, hcon⟩ | ⟨A, hA, hcon⟩)
    · have hlook : Ω id = some v :=
        (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mp hmem
      exact Or.inl ⟨id, v, hlook, hcon⟩
    · exact Or.inr ⟨A, hA, hcon⟩
  · rintro (⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
    · have hmem : (id, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env :=
        (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mpr hlook
      exact Or.inl ⟨id, v, hmem, hcon⟩
    · exact Or.inr ⟨A, hA, hcon⟩

theorem State.hasLoanB_eq_false_iff (Ω : State) (ℓ : Loan) :
    Ω.hasLoanB ℓ = Bool.false ↔ Ω.FreshLoan ℓ := by
  rw [← Bool.not_eq_true, State.hasLoanB_eq_true_iff]
  rfl

/-- Decidable check for whether symbolic value `σ` occurs in `Ω`. -/
def State.hasSymB (Ω : State) (σ : SymId) : Bool :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).any (fun kv => kv.2.containsSym σ) ||
  Ω.abs.any (fun A => A.containsSym σ)

theorem State.hasSymB_eq_true_iff (Ω : State) (σ : SymId) :
    Ω.hasSymB σ = Bool.true ↔ Ω.containsSym σ := by
  simp only [State.hasSymB, State.containsSym, Bool.or_eq_true, List.any_eq_true, Prod.exists]
  constructor
  · rintro (⟨id, v, hmem, hcon⟩ | ⟨A, hA, hcon⟩)
    · have hlook : Ω id = some v :=
        (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mp hmem
      exact Or.inl ⟨id, v, hlook, hcon⟩
    · exact Or.inr ⟨A, hA, hcon⟩
  · rintro (⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
    · have hmem : (id, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env :=
        (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mpr hlook
      exact Or.inl ⟨id, v, hmem, hcon⟩
    · exact Or.inr ⟨A, hA, hcon⟩

theorem State.hasSymB_eq_false_iff (Ω : State) (σ : SymId) :
    Ω.hasSymB σ = Bool.false ↔ Ω.FreshSym σ := by
  rw [← Bool.not_eq_true, State.hasSymB_eq_true_iff]
  rfl

/-- Decidable check for whether region abstraction ID `absId` occurs in `Ω.abs`. -/
def State.hasAbsIdB (Ω : State) (absId : AbsId) : Bool :=
  Ω.abs.any (fun A => A.absId == absId)

theorem State.hasAbsIdB_eq_true_iff (Ω : State) (absId : AbsId) :
    Ω.hasAbsIdB absId = Bool.true ↔ Ω.containsAbsId absId := by
  simp [State.hasAbsIdB, State.containsAbsId]

theorem State.hasAbsIdB_eq_false_iff (Ω : State) (absId : AbsId) :
    Ω.hasAbsIdB absId = Bool.false ↔ Ω.FreshAbsId absId := by
  rw [← Bool.not_eq_true, State.hasAbsIdB_eq_true_iff]
  rfl

/-- Decidable check for whether anonymous variable `.unnamed u` is bound in `Ω`. -/
def State.hasUnnamedB (Ω : State) (u : Unnamed) : Bool :=
  (Ω (.unnamed u)).isSome


/-- Generic injective shift that fixes `x` when `keep x = true` and shifts `x` by `+ B` otherwise. -/
def shiftDisjoint (keep : Nat → Bool) (B : Nat) (x : Nat) : Nat :=
  if keep x then x else x + B

theorem shiftDisjoint_injective {keep : Nat → Bool} {B : Nat}
    (hbound : ∀ x, keep x = Bool.true → x < B) :
    Function.Injective (shiftDisjoint keep B) := by
  intro x y hxy
  unfold shiftDisjoint at hxy
  by_cases hx : keep x = Bool.true <;> by_cases hy : keep y = Bool.true
  · simp [hx, hy] at hxy; exact hxy
  · simp [hx, hy] at hxy
    have hlt : x < B := hbound x hx
    omega
  · simp [hx, hy] at hxy
    have hlt : y < B := hbound y hy
    omega
  · simp [hx, hy] at hxy; omega

theorem shiftDisjoint_eq_self {keep : Nat → Bool} (B : Nat) {x : Nat}
    (hx : keep x = Bool.true) :
    shiftDisjoint keep B x = x := by
  simp [shiftDisjoint, hx]

theorem shiftDisjoint_forall {keep : Nat → Bool} {B : Nat} {P : Nat → Prop}
    (hkeep : ∀ x, keep x = Bool.true → P x)
    (hgt : ∀ x, B ≤ x → P x) (x : Nat) :
    P (shiftDisjoint keep B x) := by
  unfold shiftDisjoint
  by_cases hx : keep x = Bool.true
  · simp [hx]; exact hkeep x hx
  · simp [hx]; exact hgt (x + B) (by omega)

/-- Collision-avoiding substitution `IdSubst.avoiding Ω_l Ω_r Ω_f` that fixes all identifiers
    occurring in `Ω_l` or `Ω_r` and shifts all other loan, symbolic, abstraction, and unnamed
    identifiers above `Ω_l`, `Ω_r`, and `Ω_f`. -/
def IdSubst.avoiding (Ω_l Ω_r Ω_f : State) : IdSubst where
  loan := shiftDisjoint (fun ℓ => Ω_l.hasLoanB ℓ || Ω_r.hasLoanB ℓ)
    (max Ω_l.maxLoan (max Ω_r.maxLoan Ω_f.maxLoan) + 1)
  sym := shiftDisjoint (fun σ => Ω_l.hasSymB σ || Ω_r.hasSymB σ)
    (max Ω_l.maxSym (max Ω_r.maxSym Ω_f.maxSym) + 1)
  absId := shiftDisjoint (fun a => Ω_l.hasAbsIdB a || Ω_r.hasAbsIdB a)
    (max Ω_l.maxAbsId (max Ω_r.maxAbsId Ω_f.maxAbsId) + 1)
  unnamed := shiftDisjoint (fun u => Ω_l.hasUnnamedB u || Ω_r.hasUnnamedB u)
    (max Ω_l.maxUnnamed (max Ω_r.maxUnnamed Ω_f.maxUnnamed) + 1)
  var := id

theorem lt_max3_succ_of_le_first {x a b c : Nat} (h : x ≤ a) :
    x < max a (max b c) + 1 :=
  Nat.lt_succ_of_le (Nat.le_trans h (Nat.le_max_left a (max b c)))

theorem lt_max3_succ_of_le_second {x a b c : Nat} (h : x ≤ b) :
    x < max a (max b c) + 1 :=
  Nat.lt_succ_of_le (Nat.le_trans h (Nat.le_trans (Nat.le_max_left b c) (Nat.le_max_right a (max b c))))

theorem lt_of_max3_succ_le_third {x a b c : Nat} (h : max a (max b c) + 1 ≤ x) :
    c < x :=
  Nat.lt_of_lt_of_le
    (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_right b c) (Nat.le_max_right a (max b c))))
    h

theorem IdSubst.Injective.avoiding (Ω_l Ω_r Ω_f : State) :
    (IdSubst.avoiding Ω_l Ω_r Ω_f).Injective where
  loan := by
    apply shiftDisjoint_injective
    intro ℓ h
    simp only [Bool.or_eq_true, State.hasLoanB_eq_true_iff] at h
    rcases h with h₁ | h₂
    · exact lt_max3_succ_of_le_first (State.le_maxLoan_of_containsLoan h₁)
    · exact lt_max3_succ_of_le_second (State.le_maxLoan_of_containsLoan h₂)
  sym := by
    apply shiftDisjoint_injective
    intro σ h
    simp only [Bool.or_eq_true, State.hasSymB_eq_true_iff] at h
    rcases h with h₁ | h₂
    · exact lt_max3_succ_of_le_first (State.le_maxSym_of_containsSym h₁)
    · exact lt_max3_succ_of_le_second (State.le_maxSym_of_containsSym h₂)
  absId := by
    apply shiftDisjoint_injective
    intro a h
    simp only [Bool.or_eq_true, State.hasAbsIdB_eq_true_iff] at h
    rcases h with h₁ | h₂
    · exact lt_max3_succ_of_le_first (State.le_maxAbsId_of_containsAbsId h₁)
    · exact lt_max3_succ_of_le_second (State.le_maxAbsId_of_containsAbsId h₂)
  unnamed := by
    apply shiftDisjoint_injective
    intro u h
    simp only [Bool.or_eq_true, State.hasUnnamedB] at h
    rcases h with h₁ | h₂
    · exact lt_max3_succ_of_le_first (State.le_maxUnnamed_of_isSome h₁)
    · exact lt_max3_succ_of_le_second (State.le_maxUnnamed_of_isSome h₂)
  var := Function.injective_id

theorem Val.applySubst_eq_self {sub : IdSubst} {v : Val}
    (hloan : ∀ ℓ, v.containsLoan ℓ = Bool.true → sub.loan ℓ = ℓ)
    (hsym : ∀ σ, v.containsSym σ = Bool.true → sub.sym σ = σ) :
    v.applySubst sub = v := by
  induction v with
  | lit _ | bot _ | ignored _ => rfl
  | left v _ ih | right v _ ih =>
    simp [Val.applySubst, ih hloan hsym]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.applySubst,
      ih₀ (fun ℓ h => hloan ℓ (by simp [Val.containsLoan, h]))
          (fun σ h => hsym σ (by simp [Val.containsSym, h])),
      ih₁ (fun ℓ h => hloan ℓ (by simp [Val.containsLoan, h]))
          (fun σ h => hsym σ (by simp [Val.containsSym, h]))]
  | loanMut ℓ _ | borrowShr ℓ | borrowRes ℓ =>
    simp [Val.applySubst, hloan ℓ (by simp [Val.containsLoan])]
  | borrowMut ℓ v ih | loanShr ℓ v ih =>
    simp [Val.applySubst,
      hloan ℓ (by simp [Val.containsLoan]),
      ih (fun ℓ' h => hloan ℓ' (by simp [Val.containsLoan, h])) hsym]
  | sym σ _ =>
    simp [Val.applySubst, hsym σ (by simp [Val.containsSym])]

theorem State.applySubst_eq_self {sub : IdSubst} {Ω : State}
    (hinj : sub.Injective)
    (hvar : sub.var = id)
    (hunnamed : ∀ u : Unnamed, (Ω (.unnamed u)).isSome = Bool.true → sub.unnamed u = u)
    (habs : ∀ A ∈ Ω.abs, sub.absId A.absId = A.absId)
    (hloan : ∀ ℓ : Loan, Ω.containsLoan ℓ → sub.loan ℓ = ℓ)
    (hsym : ∀ σ : SymId, Ω.containsSym σ → sub.sym σ = σ) :
    Ω.applySubst sub = Ω := by
  have hid : ∀ i : Ident, (Ω i).isSome = Bool.true → sub.applyIdent i = i := by
    intro i hi
    cases i with
    | var x => simp [IdSubst.applyIdent, hvar]
    | unnamed u => simp [IdSubst.applyIdent, hunnamed u hi]
  apply State.ext
  · intro i
    cases hget : Ω i with
    | some v =>
      have hi_eq : sub.applyIdent i = i := hid i (by simp [hget])
      have hv_eq : v.applySubst sub = v :=
        Val.applySubst_eq_self
          (fun ℓ h => hloan ℓ (Or.inl ⟨i, v, hget, h⟩))
          (fun σ h => hsym σ (Or.inl ⟨i, v, hget, h⟩))
      have h := Ω.applySubst_apply hinj i
      rw [hi_eq, hget, Option.map_some, hv_eq] at h
      exact h
    | none =>
      cases hget' : (Ω.applySubst sub) i with
      | none => rfl
      | some w =>
        obtain ⟨i₀, v₀, hi₀, hget₀, _⟩ := State.applySubst_apply_of_some hinj hget'
        have hi₀_eq : sub.applyIdent i₀ = i₀ := hid i₀ (by simp [hget₀])
        rw [hi₀_eq] at hi₀
        subst hi₀
        rw [hget] at hget₀
        contradiction
  · simp only [State.applySubst_abs]
    apply list_map_eq_self
    intro A hA
    cases A with
    | mk absId regions vals =>
      simp only [RegionAbs.applySubst, RegionAbs.mk.injEq, habs _ hA, true_and]
      apply list_map_eq_self
      intro v hv
      exact Val.applySubst_eq_self
        (fun ℓ h => hloan ℓ (Or.inr ⟨_, hA, by simp [RegionAbs.containsLoan, List.any_eq_true]; exact ⟨v, hv, h⟩⟩))
        (fun σ h => hsym σ (Or.inr ⟨_, hA, by simp [RegionAbs.containsSym, List.any_eq_true]; exact ⟨v, hv, h⟩⟩))

@[simp]
theorem State.applySubst_avoiding_left (Ω_l Ω_r Ω_f : State) :
    Ω_l.applySubst (IdSubst.avoiding Ω_l Ω_r Ω_f) = Ω_l := by
  apply State.applySubst_eq_self (IdSubst.Injective.avoiding Ω_l Ω_r Ω_f) rfl
  · intro u hu
    unfold IdSubst.avoiding; simp only
    exact shiftDisjoint_eq_self _ (by simp [State.hasUnnamedB, hu])
  · intro A hA
    unfold IdSubst.avoiding; simp only
    refine shiftDisjoint_eq_self _ ?_
    simp only [Bool.or_eq_true, State.hasAbsIdB_eq_true_iff]
    exact Or.inl ⟨A, hA, rfl⟩
  · intro ℓ hℓ
    unfold IdSubst.avoiding; simp only
    refine shiftDisjoint_eq_self _ ?_
    simp only [Bool.or_eq_true, State.hasLoanB_eq_true_iff]
    exact Or.inl hℓ
  · intro σ hσ
    unfold IdSubst.avoiding; simp only
    refine shiftDisjoint_eq_self _ ?_
    simp only [Bool.or_eq_true, State.hasSymB_eq_true_iff]
    exact Or.inl hσ

@[simp]
theorem State.applySubst_avoiding_right (Ω_l Ω_r Ω_f : State) :
    Ω_r.applySubst (IdSubst.avoiding Ω_l Ω_r Ω_f) = Ω_r := by
  apply State.applySubst_eq_self (IdSubst.Injective.avoiding Ω_l Ω_r Ω_f) rfl
  · intro u hu
    unfold IdSubst.avoiding; simp only
    exact shiftDisjoint_eq_self _ (by simp [State.hasUnnamedB, hu])
  · intro A hA
    unfold IdSubst.avoiding; simp only
    refine shiftDisjoint_eq_self _ ?_
    simp only [Bool.or_eq_true, State.hasAbsIdB_eq_true_iff]
    exact Or.inr ⟨A, hA, rfl⟩
  · intro ℓ hℓ
    unfold IdSubst.avoiding; simp only
    refine shiftDisjoint_eq_self _ ?_
    simp only [Bool.or_eq_true, State.hasLoanB_eq_true_iff]
    exact Or.inr hℓ
  · intro σ hσ
    unfold IdSubst.avoiding; simp only
    refine shiftDisjoint_eq_self _ ?_
    simp only [Bool.or_eq_true, State.hasSymB_eq_true_iff]
    exact Or.inr hσ

end LeanDev.LLBCSharp
