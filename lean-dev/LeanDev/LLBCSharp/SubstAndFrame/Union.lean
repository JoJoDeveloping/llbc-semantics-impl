import LeanDev.LLBCSharp.SubstAndFrame.SubstPreservation

/-!
# `State.union` and `State.Disjoint` Algebra, Commutation, and Collision-Avoiding `IdSubst`
-/

namespace LeanDev.LLBCSharp

/-! ## Part 3: `State.union` and `State.Disjoint` Algebra, Commutation, and Framing -/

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

/-! ## Part 4: `HLLCEnv.union`, `EnvState.union`, `EnvState.Disjoint`, and `IdSubst.avoidingEnv` -/

theorem HLLCEnv.lookup?_eq_none_iff (ρ : HLLCEnv) (x : Var) :
    ρ.lookup? x = none ↔ ∀ v, (x, v) ∉ ρ := by
  induction ρ with
  | nil => simp [HLLCEnv.lookup?]
  | cons p rest ih =>
    rcases p with ⟨k, w⟩
    by_cases hk : k = x
    · subst hk
      exact ⟨fun h => by simp [HLLCEnv.lookup?] at h, fun h => False.elim (h w (.head _))⟩
    · simp only [HLLCEnv.lookup?, hk, ↓reduceIte, ih, List.mem_cons, Prod.mk.injEq]
      exact ⟨fun h v hm => hm.elim (fun he => hk he.1.symm) (h v), fun h v hm => h v (.inr hm)⟩

theorem HLLCEnv.isSome_lookup?_of_mem {ρ : HLLCEnv} {x : Var} {v : HLLC.Val}
    (h : (x, v) ∈ ρ) : (ρ.lookup? x).isSome = Bool.true := by
  cases hl : ρ.lookup? x with
  | some _ => rfl
  | none => exact False.elim ((HLLCEnv.lookup?_eq_none_iff ρ x).mp hl v h)

/-- Two HLLC runtime environments have disjoint bound keys. -/
def HLLCEnv.Disjoint (ρ₁ ρ₂ : HLLCEnv) : Prop :=
  ∀ x : Var, ρ₁.lookup? x = none ∨ ρ₂.lookup? x = none

theorem HLLCEnv.Disjoint.symm {ρ₁ ρ₂ : HLLCEnv} (h : ρ₁.Disjoint ρ₂) : ρ₂.Disjoint ρ₁ :=
  fun x => (h x).symm

/-- Union of two `HLLCEnv`s where `ρ₂` (local) takes precedence over `ρ₁` (frame), matching `State.union`. -/
def HLLCEnv.union (ρ₁ ρ₂ : HLLCEnv) : HLLCEnv := ρ₂ ++ ρ₁

@[simp]
theorem HLLCEnv.lookup?_union (ρ₁ ρ₂ : HLLCEnv) (x : Var) :
    (ρ₁.union ρ₂).lookup? x = (ρ₂.lookup? x).or (ρ₁.lookup? x) := by
  unfold HLLCEnv.union
  induction ρ₂ with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [List.cons_append, HLLCEnv.lookup?]
    split <;> simp [ih]

theorem HLLCEnv.lookup?_union_of_right_some {ρ₁ ρ₂ : HLLCEnv} {x : Var} {v : HLLC.Val}
    (h : ρ₂.lookup? x = some v) : (ρ₁.union ρ₂).lookup? x = some v := by
  simp [h]

theorem HLLCEnv.lookup?_union_of_right_none (ρ₁ : HLLCEnv) {ρ₂ : HLLCEnv} {x : Var}
    (h : ρ₂.lookup? x = none) : (ρ₁.union ρ₂).lookup? x = ρ₁.lookup? x := by
  simp [h]

theorem HLLCEnv.lookup?_union_of_left_some {ρ₁ ρ₂ : HLLCEnv} (hdisj : ρ₁.Disjoint ρ₂)
    {x : Var} {v : HLLC.Val} (h : ρ₁.lookup? x = some v) :
    (ρ₁.union ρ₂).lookup? x = some v := by
  rcases hdisj x with h₁ | h₂
  · rw [h] at h₁; cases h₁
  · simp [h, h₂]

theorem HLLCEnv.erase_eq_self_of_lookup?_none {ρ : HLLCEnv} {x : Var}
    (h : ρ.lookup? x = none) : ρ.erase x = ρ := by
  induction ρ with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [HLLCEnv.lookup?] at h
    by_cases hk : k = x
    · simp [hk] at h
    · simp only [hk, ↓reduceIte] at h
      simp [HLLCEnv.erase, hk, ih h]

theorem HLLCEnv.erase_union (ρ₁ ρ₂ : HLLCEnv) (x : Var) :
    (ρ₁.union ρ₂).erase x = (ρ₁.erase x).union (ρ₂.erase x) := by
  unfold HLLCEnv.union
  induction ρ₂ with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [List.cons_append, HLLCEnv.erase]
    split <;> simp [ih]

theorem HLLCEnv.union_erase_right {ρ₁ : HLLCEnv} (ρ₂ : HLLCEnv) {x : Var}
    (h₁ : ρ₁.lookup? x = none) : ρ₁.union (ρ₂.erase x) = (ρ₁.union ρ₂).erase x := by
  rw [HLLCEnv.erase_union, HLLCEnv.erase_eq_self_of_lookup?_none h₁]

theorem HLLCEnv.union_set_right {ρ₁ : HLLCEnv} (ρ₂ : HLLCEnv) {x : Var} (v : HLLC.Val)
    (h₁ : ρ₁.lookup? x = none) : ρ₁.union (ρ₂.set x v) = (ρ₁.union ρ₂).set x v := by
  show (x, v) :: (ρ₁.union (ρ₂.erase x)) = (x, v) :: (ρ₁.union ρ₂).erase x
  rw [HLLCEnv.union_erase_right ρ₂ h₁]

theorem HLLCEnv.union_setOpt_right {ρ₁ : HLLCEnv} (ρ₂ : HLLCEnv) {x : Var}
    (hv? : Option HLLC.Val) (h₁ : ρ₁.lookup? x = none) :
    ρ₁.union (ρ₂.setOpt x hv?) = (ρ₁.union ρ₂).setOpt x hv? := by
  cases hv? with
  | none => rfl
  | some hv => exact HLLCEnv.union_set_right ρ₂ hv h₁

theorem HLLCEnv.noTmpVars_union {ρ₁ ρ₂ : HLLCEnv}
    (h₁ : ρ₁.NoTmpVars) (h₂ : ρ₂.NoTmpVars) : (ρ₁.union ρ₂).NoTmpVars := by
  intro idx; simp [h₁ idx, h₂ idx]

@[simp]
theorem HLLCEnv.applySubst_union (sub : IdSubst) (ρ₁ ρ₂ : HLLCEnv) :
    (ρ₁.union ρ₂).applySubst sub = (ρ₁.applySubst sub).union (ρ₂.applySubst sub) :=
  List.map_append ..

theorem bindValSymsEnv_union_right {ρ₁ : HLLCEnv} (ρ₂ : HLLCEnv) {v : Val} (hv : HLLC.Val)
    (hnone : ∀ σ ∈ v.allSyms, ρ₁.lookup? (symVar σ) = none) :
    ρ₁.union (bindValSymsEnv v hv ρ₂) = bindValSymsEnv v hv (ρ₁.union ρ₂) := by
  induction v generalizing ρ₂ hv with
  | sym σ _ =>
    exact HLLCEnv.union_set_right ρ₂ hv (hnone σ (by simp [Val.allSyms]))
  | pair v₀ v₁ ih₀ ih₁ =>
    have h₀ : ∀ σ ∈ v₀.allSyms, ρ₁.lookup? (symVar σ) = none :=
      fun σ h => hnone σ (List.mem_append_left _ h)
    have h₁ : ∀ σ ∈ v₁.allSyms, ρ₁.lookup? (symVar σ) = none :=
      fun σ h => hnone σ (List.mem_append_right _ h)
    cases hv with
    | pair a b => simpa [bindValSymsEnv] using (ih₁ _ b h₁).trans (congrArg (bindValSymsEnv v₁ b) (ih₀ ρ₂ a h₀))
    | lit _ | inl _ | inr _ | lam _ _ =>
      simpa [bindValSymsEnv] using (ih₁ _ _ h₁).trans (congrArg (bindValSymsEnv v₁ _) (ih₀ ρ₂ _ h₀))
  | left v _ ih =>
    cases hv with
    | inl a => exact ih ρ₂ a hnone
    | lit _ | pair _ _ | inr _ | lam _ _ => exact ih ρ₂ _ hnone
  | right v _ ih =>
    cases hv with
    | inr a => exact ih ρ₂ a hnone
    | lit _ | pair _ _ | inl _ | lam _ _ => exact ih ρ₂ _ hnone
  | borrowMut _ v ih | loanShr _ v ih => exact ih ρ₂ hv hnone
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl

theorem bindValSymsOptEnv_union_right {ρ₁ : HLLCEnv} (ρ₂ : HLLCEnv) {v : Val} (hv? : Option HLLC.Val)
    (hnone : ∀ σ ∈ v.allSyms, ρ₁.lookup? (symVar σ) = none) :
    ρ₁.union (bindValSymsOptEnv v hv? ρ₂) = bindValSymsOptEnv v hv? (ρ₁.union ρ₂) := by
  unfold bindValSymsOptEnv
  cases hv? <;> exact bindValSymsEnv_union_right ρ₂ _ hnone

mutual
  /-- Whether variable `x` occurs free as an `Expr.var x` outside `Expr.val` in `e`. -/
  def _root_.LeanDev.HLLC.Expr.hasFreeExprVar (x : Var) : HLLC.Expr → Bool
    | .val _ | .panic => Bool.false
    | .var y => y == x
    | .unop _ e | .fst e | .snd e | .inl e | .inr e => e.hasFreeExprVar x
    | .binop _ e₀ e₁ | .pair e₀ e₁ | .app e₀ e₁ => e₀.hasFreeExprVar x || e₁.hasFreeExprVar x
    | .ite ec et ee => ec.hasFreeExprVar x || et.hasFreeExprVar x || ee.hasFreeExprVar x
    | .matchSum e x₀ e₀ x₁ e₁ =>
      e.hasFreeExprVar x || (if x₀ == x then Bool.false else e₀.hasFreeExprVar x) ||
        (if x₁ == x then Bool.false else e₁.hasFreeExprVar x)
    | .letIn y e₁ e₂ | .loop e₁ y e₂ =>
      e₁.hasFreeExprVar x || (if y == x then Bool.false else e₂.hasFreeExprVar x)
    | .lam y body => if y == x then Bool.false else body.hasFreeExprVar x
    | .call _ args => HLLC.Expr.hasFreeExprVarList x args

  def _root_.LeanDev.HLLC.Expr.hasFreeExprVarList (x : Var) : List HLLC.Expr → Bool
    | [] => Bool.false
    | e :: es => e.hasFreeExprVar x || HLLC.Expr.hasFreeExprVarList x es
end

mutual
  theorem HLLC.Expr.subst_eq_self_of_hasFreeExprVar_false {y : Var} (v : HLLC.Val) :
      ∀ {e : HLLC.Expr}, e.hasFreeExprVar y = Bool.false → e.subst y v = e
    | .val _, _ | .panic, _ => rfl
    | .var z, h => by simp [HLLC.Expr.hasFreeExprVar] at h; simp [HLLC.Expr.subst, beq_eq_false_iff_ne.mpr h]
    | .unop op e, h => congrArg (HLLC.Expr.unop op) (HLLC.Expr.subst_eq_self_of_hasFreeExprVar_false v h)
    | .fst e, h => congrArg HLLC.Expr.fst (HLLC.Expr.subst_eq_self_of_hasFreeExprVar_false v h)
    | .snd e, h => congrArg HLLC.Expr.snd (HLLC.Expr.subst_eq_self_of_hasFreeExprVar_false v h)
    | .inl e, h => congrArg HLLC.Expr.inl (HLLC.Expr.subst_eq_self_of_hasFreeExprVar_false v h)
    | .inr e, h => congrArg HLLC.Expr.inr (HLLC.Expr.subst_eq_self_of_hasFreeExprVar_false v h)
    | .binop op e₀ e₁, h => by
      simp only [HLLC.Expr.hasFreeExprVar, Bool.or_eq_false_iff] at h
      simp [HLLC.Expr.subst, HLLC.Expr.subst_eq_self_of_hasFreeExprVar_false v h.1,
        HLLC.Expr.subst_eq_self_of_hasFreeExprVar_false v h.2]
    | .pair e₀ e₁, h => by
      simp only [HLLC.Expr.hasFreeExprVar, Bool.or_eq_false_iff] at h
      simp [HLLC.Expr.subst, HLLC.Expr.subst_eq_self_of_hasFreeExprVar_false v h.1,
        HLLC.Expr.subst_eq_self_of_hasFreeExprVar_false v h.2]
    | .app e₀ e₁, h => by
      simp only [HLLC.Expr.hasFreeExprVar, Bool.or_eq_false_iff] at h
      simp [HLLC.Expr.subst, HLLC.Expr.subst_eq_self_of_hasFreeExprVar_false v h.1,
        HLLC.Expr.subst_eq_self_of_hasFreeExprVar_false v h.2]
    | .ite ec et ee, h => by
      simp only [HLLC.Expr.hasFreeExprVar, Bool.or_eq_false_iff] at h
      simp [HLLC.Expr.subst, HLLC.Expr.subst_eq_self_of_hasFreeExprVar_false v h.1.1,
        HLLC.Expr.subst_eq_self_of_hasFreeExprVar_false v h.1.2,
        HLLC.Expr.subst_eq_self_of_hasFreeExprVar_false v h.2]
    | .matchSum e x₀ e₀ x₁ e₁, h => by
      simp only [HLLC.Expr.hasFreeExprVar, Bool.or_eq_false_iff] at h
      simp only [HLLC.Expr.subst, HLLC.Expr.subst_eq_self_of_hasFreeExprVar_false v h.1.1]
      rcases h with ⟨⟨_, h₀⟩, h₁⟩
      cases hx₀ : x₀ == y <;> cases hx₁ : x₁ == y <;> simp_all [HLLC.Expr.subst_eq_self_of_hasFreeExprVar_false]
    | .letIn b e₁ e₂, h => by
      simp only [HLLC.Expr.hasFreeExprVar, Bool.or_eq_false_iff] at h
      simp only [HLLC.Expr.subst, HLLC.Expr.subst_eq_self_of_hasFreeExprVar_false v h.1]
      rcases h with ⟨_, h₂⟩; cases hb : b == y <;> simp_all [HLLC.Expr.subst_eq_self_of_hasFreeExprVar_false]
    | .loop e₁ b e₂, h => by
      simp only [HLLC.Expr.hasFreeExprVar, Bool.or_eq_false_iff] at h
      simp only [HLLC.Expr.subst, HLLC.Expr.subst_eq_self_of_hasFreeExprVar_false v h.1]
      rcases h with ⟨_, h₂⟩; cases hb : b == y <;> simp_all [HLLC.Expr.subst_eq_self_of_hasFreeExprVar_false]
    | .lam b body, h => by
      simp only [HLLC.Expr.hasFreeExprVar, HLLC.Expr.subst] at h ⊢
      cases hb : b == y <;> simp_all [HLLC.Expr.subst_eq_self_of_hasFreeExprVar_false]
    | .call fn args, h =>
      congrArg (HLLC.Expr.call fn) (HLLC.Expr.substList_eq_self_of_hasFreeExprVar_false v h)

  theorem HLLC.Expr.substList_eq_self_of_hasFreeExprVar_false {y : Var} (v : HLLC.Val) :
      ∀ {es : List HLLC.Expr}, HLLC.Expr.hasFreeExprVarList y es = Bool.false →
        HLLC.Expr.substList y v es = es
    | [], _ => rfl
    | e :: es, h => by
      simp only [HLLC.Expr.hasFreeExprVarList, Bool.or_eq_false_iff] at h
      simp [HLLC.Expr.substList, HLLC.Expr.subst_eq_self_of_hasFreeExprVar_false v h.1,
        HLLC.Expr.substList_eq_self_of_hasFreeExprVar_false v h.2]
end

mutual
  theorem HLLC.Expr.hasFreeExprVar_subst (x y : Var) (v : HLLC.Val) :
      ∀ (e : HLLC.Expr), (e.subst y v).hasFreeExprVar x =
        (if x == y then Bool.false else e.hasFreeExprVar x)
    | .val _ | .panic => by simp [HLLC.Expr.subst, HLLC.Expr.hasFreeExprVar]
    | .var z => by
      simp only [HLLC.Expr.subst, HLLC.Expr.hasFreeExprVar]
      by_cases hzy : z = y
      · subst hzy
        by_cases hxy : x = z
        · subst hxy; simp [HLLC.Expr.hasFreeExprVar]
        · simp [hxy, Ne.symm hxy, HLLC.Expr.hasFreeExprVar]
      · by_cases hxy : x = y
        · subst hxy; simp [beq_eq_false_iff_ne.mpr hzy, HLLC.Expr.hasFreeExprVar]
        · simp [beq_eq_false_iff_ne.mpr hzy, beq_eq_false_iff_ne.mpr hxy, HLLC.Expr.hasFreeExprVar]
    | .unop _ e | .fst e | .snd e | .inl e | .inr e => HLLC.Expr.hasFreeExprVar_subst x y v e
    | .binop _ e₀ e₁ | .pair e₀ e₁ | .app e₀ e₁ => by
      simp only [HLLC.Expr.subst, HLLC.Expr.hasFreeExprVar,
        HLLC.Expr.hasFreeExprVar_subst x y v e₀, HLLC.Expr.hasFreeExprVar_subst x y v e₁]
      cases x == y <;> rfl
    | .ite ec et ee => by
      simp only [HLLC.Expr.subst, HLLC.Expr.hasFreeExprVar,
        HLLC.Expr.hasFreeExprVar_subst x y v ec, HLLC.Expr.hasFreeExprVar_subst x y v et,
        HLLC.Expr.hasFreeExprVar_subst x y v ee]
      cases x == y <;> rfl
    | .matchSum e x₀ e₀ x₁ e₁ => by
      simp only [HLLC.Expr.subst, HLLC.Expr.hasFreeExprVar, HLLC.Expr.hasFreeExprVar_subst x y v e]
      by_cases hxy : x = y
      · subst hxy
        cases hx₀ : x₀ == x <;> cases hx₁ : x₁ == x <;> simp [HLLC.Expr.hasFreeExprVar_subst]
      · simp only [beq_eq_false_iff_ne.mpr hxy]
        cases hx₀ : x₀ == y <;> cases hx₁ : x₁ == y <;>
          simp [HLLC.Expr.hasFreeExprVar_subst, beq_eq_false_iff_ne.mpr hxy]
    | .letIn b e₁ e₂ | .loop e₁ b e₂ => by
      simp only [HLLC.Expr.subst, HLLC.Expr.hasFreeExprVar, HLLC.Expr.hasFreeExprVar_subst x y v e₁]
      by_cases hxy : x = y
      · subst hxy; cases hb : b == x <;> simp [HLLC.Expr.hasFreeExprVar_subst]
      · simp only [beq_eq_false_iff_ne.mpr hxy]
        cases hb : b == y <;> simp [HLLC.Expr.hasFreeExprVar_subst, beq_eq_false_iff_ne.mpr hxy]
    | .lam b body => by
      simp only [HLLC.Expr.subst, HLLC.Expr.hasFreeExprVar]
      by_cases hxy : x = y
      · subst hxy; cases hb : b == x <;> simp [HLLC.Expr.hasFreeExprVar_subst]
      · simp only [beq_eq_false_iff_ne.mpr hxy]
        cases hb : b == y <;> simp [HLLC.Expr.hasFreeExprVar_subst, beq_eq_false_iff_ne.mpr hxy]
    | .call _ args => HLLC.Expr.hasFreeExprVarList_subst x y v args

  theorem HLLC.Expr.hasFreeExprVarList_subst (x y : Var) (v : HLLC.Val) :
      ∀ (es : List HLLC.Expr), HLLC.Expr.hasFreeExprVarList x (HLLC.Expr.substList y v es) =
        (if x == y then Bool.false else HLLC.Expr.hasFreeExprVarList x es)
    | [] => by simp [HLLC.Expr.substList, HLLC.Expr.hasFreeExprVarList]
    | e :: es => by
      simp only [HLLC.Expr.substList, HLLC.Expr.hasFreeExprVarList,
        HLLC.Expr.hasFreeExprVar_subst x y v e, HLLC.Expr.hasFreeExprVarList_subst x y v es]
      cases x == y <;> rfl
end

theorem HLLC.Expr.substMany_union (e : HLLC.Expr) (ρ₁ ρ₂ : HLLCEnv) :
    e.substMany (ρ₁.union ρ₂) = (e.substMany ρ₂).substMany ρ₁ :=
  List.foldl_append

theorem HLLC.Expr.hasFreeExprVar_substMany (x : Var) (e : HLLC.Expr) (ρ : HLLCEnv) :
    (e.substMany ρ).hasFreeExprVar x = (if (ρ.lookup? x).isSome then Bool.false else e.hasFreeExprVar x) := by
  induction ρ generalizing e with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨y, v⟩
    simp only [HLLC.Expr.substMany, List.foldl_cons, HLLCEnv.lookup?] at ih ⊢
    rw [ih, HLLC.Expr.hasFreeExprVar_subst]
    by_cases hyx : y = x
    · subst hyx; simp
    · simp [hyx, beq_eq_false_iff_ne.mpr (Ne.symm hyx)]

theorem HLLC.Expr.substMany_eq_self_of_forall_hasFreeExprVar (e : HLLC.Expr) (ρ : HLLCEnv)
    (h : ∀ k v, (k, v) ∈ ρ → e.hasFreeExprVar k = Bool.false) :
    e.substMany ρ = e := by
  induction ρ generalizing e with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [HLLC.Expr.substMany, List.foldl_cons] at ih ⊢
    rw [HLLC.Expr.subst_eq_self_of_hasFreeExprVar_false v (h k v (.head _))]
    exact ih e (fun k' v' hm => h k' v' (.tail _ hm))

theorem HLLC.Expr.substMany_union_eq_right (e : HLLC.Expr) (ρ₁ ρ₂ : HLLCEnv)
    (h : ∀ x, e.hasFreeExprVar x = Bool.true → (ρ₂.lookup? x).isSome = Bool.true ∨ ρ₁.lookup? x = none) :
    e.substMany (ρ₁.union ρ₂) = e.substMany ρ₂ := by
  rw [HLLC.Expr.substMany_union]
  apply HLLC.Expr.substMany_eq_self_of_forall_hasFreeExprVar
  intro k v hmem
  rw [HLLC.Expr.hasFreeExprVar_substMany]
  cases h₂ : (ρ₂.lookup? k).isSome with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hf : e.hasFreeExprVar k with
    | false => rfl
    | true =>
      rcases h k hf with hs | hn
      · rw [h₂] at hs; cases hs
      · exact False.elim ((HLLCEnv.lookup?_eq_none_iff ρ₁ k).mp hn v hmem)

theorem evalHolePrev?_union_right (ρ₁ ρ₂ : HLLCEnv) (h : Hole)
    (hroot : ∀ id, h.rootIdent? = some id →
      (ρ₂.lookup? (identToHLLC id)).isSome = Bool.true ∨ ρ₁.lookup? (identToHLLC id) = none) :
    evalHolePrev? (ρ₁.union ρ₂) h = evalHolePrev? ρ₂ h := by
  induction h with
  | id x =>
    simp only [evalHolePrev?, HLLCEnv.lookup?_union]
    rcases hroot x rfl with hs | hn
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs; simp [hv]
    · simp [hn]
  | abs _ _ => rfl
  | step h δ ih =>
    cases δ <;> simp [evalHolePrev?, ih (fun id hr => hroot id (by simpa [Hole.rootIdent?] using hr))]

theorem holeUpdateVal?_union_right (ρ₁ ρ₂ : HLLCEnv) (h : Hole) (rhs : HLLC.Val)
    (hroot : ∀ id, h.rootIdent? = some id →
      (ρ₂.lookup? (identToHLLC id)).isSome = Bool.true ∨ ρ₁.lookup? (identToHLLC id) = none) :
    holeUpdateVal? (ρ₁.union ρ₂) h rhs = holeUpdateVal? ρ₂ h rhs := by
  induction h generalizing rhs with
  | id _ | abs _ _ => rfl
  | step h δ ih =>
    have hroot' : ∀ id, h.rootIdent? = some id →
        (ρ₂.lookup? (identToHLLC id)).isSome = Bool.true ∨ ρ₁.lookup? (identToHLLC id) = none :=
      fun id hr => hroot id (by simpa [Hole.rootIdent?] using hr)
    cases δ with
    | borrowMut | loanShr | left | right => exact ih _ hroot'
    | fst =>
      simp only [holeUpdateVal?, evalHolePrev?_union_right ρ₁ ρ₂ h hroot']
      split <;> first | exact ih _ hroot' | rfl
    | snd =>
      simp only [holeUpdateVal?, evalHolePrev?_union_right ρ₁ ρ₂ h hroot']
      split <;> first | exact ih _ hroot' | rfl

theorem applyHoleUpdateEnv_union_right (ρ₁ ρ₂ : HLLCEnv) (h : Hole) (hv? : Option HLLC.Val)
    (hroot : ∀ id, h.rootIdent? = some id → ρ₁.lookup? (identToHLLC id) = none) :
    ρ₁.union (applyHoleUpdateEnv ρ₂ h hv?) = applyHoleUpdateEnv (ρ₁.union ρ₂) h hv? := by
  unfold applyHoleUpdateEnv
  cases hv? with
  | none => rfl
  | some rhs =>
    simp only [Option.bind_some, holeUpdateVal?_union_right ρ₁ ρ₂ h rhs (fun id hr => .inr (hroot id hr))]
    cases hu : holeUpdateVal? ρ₂ h rhs with
    | none => rfl
    | some p => exact HLLCEnv.union_set_right ρ₂ p.2 (hroot p.1 (holeUpdateVal?_rootIdent? hu))

theorem isZeroOf_countLoanShr_of_not_containsLoanShr {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanShr ℓ) : IsZeroOf (Val.countLoanShr ℓ) Ω := by
  refine ⟨fun id v hv => ?_, ?_⟩
  · apply Val.countLoanShr_eq_zero_of_containsLoanShr_false
    cases hc : v.containsLoanShr ℓ with
    | false => rfl
    | true => exact False.elim (hno (.inl ⟨id, v, hv, hc⟩))
  · simp only [absSumCnt]; rw [list_sum_eq_zero_iff]
    intro x hx; obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hx
    simp only [listSumCnt]; rw [list_sum_eq_zero_iff]
    intro y hy; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    apply Val.countLoanShr_eq_zero_of_containsLoanShr_false
    cases hc : v.containsLoanShr ℓ with
    | false => rfl
    | true => exact False.elim (hno (.inr ⟨A, hA, List.any_eq_true.mpr ⟨v, hv, hc⟩⟩))

theorem State.atMostOneOf_countLoanShr_union_right {Ω₁ Ω₂ : State} {ℓ : Loan}
    (hno₁ : ¬ Ω₁.containsLoanShr ℓ) (hamo₂ : AtMostOneOf (Val.countLoanShr ℓ) Ω₂) :
    AtMostOneOf (Val.countLoanShr ℓ) (Ω₁.union Ω₂) := by
  have hz₁ := isZeroOf_countLoanShr_of_not_containsLoanShr hno₁
  rcases hamo₂ with ⟨hcnt, hpair, habs, hcross⟩
  refine ⟨fun id v hg => ?_, fun id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁ => ?_,
    by simp only [State.union_abs, absSumCnt_append, hz₁.2]; omega,
    fun ⟨⟨id, v, hg, hp⟩, ha⟩ => ?_⟩
  · rw [State.union_apply] at hg
    cases hg₂ : Ω₂ id with
    | some z => rw [hg₂] at hg; cases hg; exact hcnt id v hg₂
    | none => rw [hg₂] at hg; simp at hg; have := hz₁.1 id v hg; omega
  · rw [State.union_apply] at h₁ h₂
    cases hg₁ : Ω₂ id₁ with
    | none => rw [hg₁] at h₁; simp at h₁; have := hz₁.1 id₁ v₁ h₁; omega
    | some z₁ =>
      rw [hg₁] at h₁; cases h₁
      cases hg₂ : Ω₂ id₂ with
      | none => rw [hg₂] at h₂; simp at h₂; exact hz₁.1 id₂ v₂ h₂
      | some z₂ => rw [hg₂] at h₂; cases h₂; exact hpair id₁ id₂ v₁ v₂ hne hg₁ hg₂ hp₁
  · rw [State.union_apply] at hg
    simp only [State.union_abs, absSumCnt_append, hz₁.2, Nat.zero_add] at ha
    cases hg₂ : Ω₂ id with
    | none => rw [hg₂] at hg; simp at hg; have := hz₁.1 id v hg; omega
    | some z => rw [hg₂] at hg; cases hg; exact hcross ⟨⟨id, v, hg₂, hp⟩, ha⟩

theorem State.findSharedLoanVal?_union_right {Ω₁ Ω₂ : State} {ℓ : Loan}
    (hno₁ : ¬ Ω₁.containsLoanShr ℓ) (hamo₂ : AtMostOneOf (Val.countLoanShr ℓ) Ω₂) :
    (Ω₁.union Ω₂).findSharedLoanVal? ℓ = Ω₂.findSharedLoanVal? ℓ := by
  have hz₁ := isZeroOf_countLoanShr_of_not_containsLoanShr hno₁
  have hamo := State.atMostOneOf_countLoanShr_union_right hno₁ hamo₂
  apply Option.ext; intro w
  rw [State.findSharedLoanVal?_eq_some_iff hamo, State.findSharedLoanVal?_eq_some_iff hamo₂]
  constructor
  · rintro (⟨id, z, hg, hf⟩ | ⟨B, hB, z, hz, hf⟩)
    · rw [State.union_apply] at hg
      cases hg₂ : Ω₂ id with
      | some u => rw [hg₂] at hg; cases hg; exact .inl ⟨id, z, hg₂, hf⟩
      | none =>
        rw [hg₂] at hg; simp at hg
        rw [Val.findSharedLoan?_eq_none_iff.mpr (hz₁.1 id z hg)] at hf; cases hf
    · simp only [State.union_abs, List.mem_append] at hB
      rcases hB with hB₁ | hB₂
      · have hAz : listSumCnt (Val.countLoanShr ℓ) B.vals = 0 :=
          list_sum_eq_zero_iff.mp hz₁.2 _ (List.mem_map_of_mem hB₁)
        rw [Val.findSharedLoan?_eq_none_iff.mpr (list_sum_eq_zero_iff.mp hAz _ (List.mem_map_of_mem hz))] at hf
        cases hf
      · exact .inr ⟨B, hB₂, z, hz, hf⟩
  · rintro (⟨id, z, hg, hf⟩ | ⟨B, hB, z, hz, hf⟩)
    · exact .inl ⟨id, z, by simp [hg], hf⟩
    · exact .inr ⟨B, List.mem_append_right _ hB, z, hz, hf⟩

private theorem exists_mem_of_findSome?_aux {α β : Type} {xs : List α} {f : α → Option β} {b : β}
    (h : xs.findSome? f = some b) : ∃ a ∈ xs, f a = some b := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.findSome?] at h
    cases hx : f x with
    | some b' => rw [hx] at h; cases h; exact ⟨x, .head _, hx⟩
    | none => rw [hx] at h; obtain ⟨a, ha, hfa⟩ := ih h; exact ⟨a, .tail _ ha, hfa⟩

theorem State.containsLoanShr_of_findSharedLoanVal? {Ω : State} {ℓ : Loan} {w : Val}
    (h : Ω.findSharedLoanVal? ℓ = some w) : Ω.containsLoanShr ℓ := by
  unfold State.findSharedLoanVal? at h
  cases henv : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun (_, v) => v.findSharedLoan? ℓ) with
  | some w₀ =>
    obtain ⟨⟨id, v⟩, hm, hv⟩ := exists_mem_of_findSome?_aux henv
    exact .inl ⟨id, v, (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mp hm,
      Val.mem_allLoansShr_iff.mp (Val.mem_allLoansShr_of_findSharedLoan? hv)⟩
  | none =>
    rw [henv] at h
    change Ω.abs.findSome? (fun A => A.vals.findSome? (fun v => v.findSharedLoan? ℓ)) = some w at h
    obtain ⟨A, hA, hvals⟩ := exists_mem_of_findSome?_aux h
    obtain ⟨v, hv_m, hv⟩ := exists_mem_of_findSome?_aux hvals
    exact .inr ⟨A, hA, List.any_eq_true.mpr ⟨v, hv_m,
      Val.mem_allLoansShr_iff.mp (Val.mem_allLoansShr_of_findSharedLoan? hv)⟩⟩

theorem holeToExprStateHLLC_union_right {Ω₁ Ω₂ : State} {h : Hole}
    (hlook : (Ω₁.union Ω₂).lookup h = Ω₂.lookup h) :
    holeToExprStateHLLC (Ω₁.union Ω₂) h = holeToExprStateHLLC Ω₂ h := by
  unfold holeToExprStateHLLC; rw [hlook]

theorem TranslateValHLLC.union_right {Ω₁ Ω₂ : State} {v : Val} {e : HLLC.Expr}
    (htr : TranslateValHLLC Ω₂ v e)
    (hsh : ∀ ℓ w, Ω₂.findSharedLoanVal? ℓ = some w → (Ω₁.union Ω₂).findSharedLoanVal? ℓ = some w) :
    TranslateValHLLC (Ω₁.union Ω₂) v e := by
  induction htr with
  | lit l => exact .lit l
  | sym σ τ => exact .sym σ τ
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih
  | borrowShr τ hf _ ih => exact .borrowShr τ (hsh _ _ hf) ih
  | borrowRes τ hf _ ih => exact .borrowRes τ (hsh _ _ hf) ih
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ

theorem HoleOrValToExprHLLC.union_right {Ω₁ Ω₂ : State} {h : Hole} {v : Val} {e : HLLC.Expr}
    (hhv : HoleOrValToExprHLLC Ω₂ h v e)
    (hlook : (Ω₁.union Ω₂).lookup h = Ω₂.lookup h)
    (hsh : ∀ ℓ w, Ω₂.findSharedLoanVal? ℓ = some w → (Ω₁.union Ω₂).findSharedLoanVal? ℓ = some w) :
    HoleOrValToExprHLLC (Ω₁.union Ω₂) h v e := by
  cases hhv with
  | someHole hs => exact .someHole ((holeToExprStateHLLC_union_right hlook).trans hs)
  | noneHole hn htr => exact .noneHole ((holeToExprStateHLLC_union_right hlook).trans hn) (htr.union_right hsh)

theorem EvalVal.union_right {Ω₁ Ω₂ : State} {ρ₁ ρ₂ : HLLCEnv} {v : Val} {hv? : Option HLLC.Val}
    (hev : EvalVal Ω₂ ρ₂ v hv?)
    (hsh : ∀ ℓ w, Ω₂.findSharedLoanVal? ℓ = some w → (Ω₁.union Ω₂).findSharedLoanVal? ℓ = some w)
    (hsym : ∀ σ, (v.containsSym σ = Bool.true ∨ Ω₂.containsSym σ) →
      (ρ₁.union ρ₂).lookup? (symVar σ) = ρ₂.lookup? (symVar σ)) :
    EvalVal (Ω₁.union Ω₂) (ρ₁.union ρ₂) v hv? := by
  induction hev with
  | lit l => exact .lit l
  | sym σ τ => rw [← hsym σ (.inl (by simp [Val.containsSym]))]; exact .sym σ τ
  | pair _ _ ih₀ ih₁ =>
    exact .pair (ih₀ (fun σ h => hsym σ (h.imp_left (by simp [Val.containsSym, ·]))))
      (ih₁ (fun σ h => hsym σ (h.imp_left (by simp [Val.containsSym, ·]))))
  | left τ _ ih => exact .left τ (ih hsym)
  | right τ _ ih => exact .right τ (ih hsym)
  | borrowMut ℓ _ ih => exact .borrowMut ℓ (ih hsym)
  | loanShr ℓ _ ih => exact .loanShr ℓ (ih hsym)
  | borrowShr τ hf _ ih =>
    exact .borrowShr τ (hsh _ _ hf)
      (ih (fun σ h => hsym σ (.inr (h.elim (EnvState.containsSym_of_findSharedLoanVal? hf) id))))
  | borrowRes τ hf _ ih =>
    exact .borrowRes τ (hsh _ _ hf)
      (ih (fun σ h => hsym σ (.inr (h.elim (EnvState.containsSym_of_findSharedLoanVal? hf) id))))
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ

theorem EvalValWithPrev.union_right {Ω₁ Ω₂ : State} {ρ₁ ρ₂ : HLLCEnv} {v : Val}
    {prev? hv? : Option HLLC.Val} (hev : EvalValWithPrev Ω₂ ρ₂ v prev? hv?)
    (hsh : ∀ ℓ w, Ω₂.findSharedLoanVal? ℓ = some w → (Ω₁.union Ω₂).findSharedLoanVal? ℓ = some w)
    (hsym : ∀ σ, (v.containsSym σ = Bool.true ∨ Ω₂.containsSym σ) →
      (ρ₁.union ρ₂).lookup? (symVar σ) = ρ₂.lookup? (symVar σ)) :
    EvalValWithPrev (Ω₁.union Ω₂) (ρ₁.union ρ₂) v prev? hv? := by
  induction hev with
  | lit l p => exact .lit l p
  | sym σ τ p => rw [← hsym σ (.inl (by simp [Val.containsSym]))]; exact .sym σ τ p
  | pair _ _ ih₀ ih₁ =>
    exact .pair (ih₀ (fun σ h => hsym σ (h.imp_left (by simp [Val.containsSym, ·]))))
      (ih₁ (fun σ h => hsym σ (h.imp_left (by simp [Val.containsSym, ·]))))
  | left τ _ ih => exact .left τ (ih hsym)
  | right τ _ ih => exact .right τ (ih hsym)
  | borrowMut ℓ _ ih => exact .borrowMut ℓ (ih hsym)
  | loanShr ℓ _ ih => exact .loanShr ℓ (ih hsym)
  | borrowShr τ p hf hw =>
    exact .borrowShr τ p (hsh _ _ hf)
      (hw.union_right hsh (fun σ h => hsym σ (.inr (h.elim (EnvState.containsSym_of_findSharedLoanVal? hf) id))))
  | borrowRes τ p hf hw =>
    exact .borrowRes τ p (hsh _ _ hf)
      (hw.union_right hsh (fun σ h => hsym σ (.inr (h.elim (EnvState.containsSym_of_findSharedLoanVal? hf) id))))
  | bot τ p => exact .bot τ p
  | loanMut ℓ τ p => exact .loanMut ℓ τ p
  | ignored τ p => exact .ignored τ p

theorem EvalValDefault.union_right {Ω₁ Ω₂ : State} {ρ₁ ρ₂ : HLLCEnv} {v : Val} {hv? : Option HLLC.Val}
    (hev : EvalValDefault Ω₂ ρ₂ v hv?)
    (hsh : ∀ ℓ w, Ω₂.findSharedLoanVal? ℓ = some w → (Ω₁.union Ω₂).findSharedLoanVal? ℓ = some w)
    (hsym : ∀ σ, (v.containsSym σ = Bool.true ∨ Ω₂.containsSym σ) →
      (ρ₁.union ρ₂).lookup? (symVar σ) = ρ₂.lookup? (symVar σ)) :
    EvalValDefault (Ω₁.union Ω₂) (ρ₁.union ρ₂) v hv? := by
  induction hev with
  | lit l => exact .lit l
  | sym σ τ => rw [← hsym σ (.inl (by simp [Val.containsSym]))]; exact .sym σ τ
  | pair _ _ ih₀ ih₁ =>
    exact .pair (ih₀ (fun σ h => hsym σ (h.imp_left (by simp [Val.containsSym, ·]))))
      (ih₁ (fun σ h => hsym σ (h.imp_left (by simp [Val.containsSym, ·]))))
  | left τ _ ih => exact .left τ (ih hsym)
  | right τ _ ih => exact .right τ (ih hsym)
  | borrowMut ℓ _ ih => exact .borrowMut ℓ (ih hsym)
  | loanShr ℓ _ ih => exact .loanShr ℓ (ih hsym)
  | borrowShr τ hf _ ih =>
    exact .borrowShr τ (hsh _ _ hf)
      (ih (fun σ h => hsym σ (.inr (h.elim (EnvState.containsSym_of_findSharedLoanVal? hf) id))))
  | borrowRes τ hf _ ih =>
    exact .borrowRes τ (hsh _ _ hf)
      (ih (fun σ h => hsym σ (.inr (h.elim (EnvState.containsSym_of_findSharedLoanVal? hf) id))))
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ

theorem EvalHoleOrVal.union_right {Ω₁ Ω₂ : State} {ρ₁ ρ₂ : HLLCEnv} {h : Hole} {v : Val}
    {hv? : Option HLLC.Val} (hev : EvalHoleOrVal Ω₂ ρ₂ h v hv?)
    (hlook : (Ω₁.union Ω₂).lookup h = Ω₂.lookup h)
    (hroot : ∀ id, h.rootIdent? = some id →
      (ρ₂.lookup? (identToHLLC id)).isSome = Bool.true ∨ ρ₁.lookup? (identToHLLC id) = none)
    (hsh : ∀ ℓ w, Ω₂.findSharedLoanVal? ℓ = some w → (Ω₁.union Ω₂).findSharedLoanVal? ℓ = some w)
    (hsym : ∀ σ, (v.containsSym σ = Bool.true ∨ Ω₂.containsSym σ) →
      (ρ₁.union ρ₂).lookup? (symVar σ) = ρ₂.lookup? (symVar σ)) :
    EvalHoleOrVal (Ω₁.union Ω₂) (ρ₁.union ρ₂) h v hv? := by
  cases hev with
  | someHole hs hew =>
    exact .someHole ((holeToExprStateHLLC_union_right hlook).trans hs)
      (evalHolePrev?_union_right ρ₁ ρ₂ h hroot ▸ hew.union_right hsh hsym)
  | noneHole hn hed =>
    exact .noneHole ((holeToExprStateHLLC_union_right hlook).trans hn) (hed.union_right hsh hsym)

theorem RefreshIdentEnv.union_right {Ω₁ Ω₂ : State} {id : Ident} {ρ₁ ρ₂ ρ₂' : HLLCEnv}
    (href : RefreshIdentEnv Ω₂ id ρ₂ ρ₂')
    (hdom₁ : Ω₁ id = none) (hρ₁ : ρ₁.lookup? (identToHLLC id) = none)
    (hsh : ∀ ℓ w, Ω₂.findSharedLoanVal? ℓ = some w → (Ω₁.union Ω₂).findSharedLoanVal? ℓ = some w)
    (hsym : ∀ σ, Ω₂.containsSym σ → (ρ₁.union ρ₂).lookup? (symVar σ) = ρ₂.lookup? (symVar σ)) :
    RefreshIdentEnv (Ω₁.union Ω₂) id (ρ₁.union ρ₂) (ρ₁.union ρ₂') := by
  cases href with
  | active hlook hnb heval =>
    rw [HLLCEnv.union_setOpt_right ρ₂ _ hρ₁]
    have hprev : (ρ₁.union ρ₂).lookup? (identToHLLC id) = ρ₂.lookup? (identToHLLC id) := by simp [hρ₁]
    exact .active (State.union_apply_of_right_some hlook) hnb
      (hprev ▸ heval.union_right hsh (fun σ h => hsym σ (h.elim (fun hc => .inl ⟨id, _, hlook, hc⟩) _root_.id)))
  | inactive hinact =>
    refine .inactive ?_
    rcases hinact with hn | ⟨w, hl, hb⟩
    · exact .inl (by simp [hn, hdom₁])
    · exact .inr ⟨w, State.union_apply_of_right_some hl, hb⟩

theorem RefreshHoleRootEnv.union_right {Ω₁ Ω₂ : State} {h : Hole} {ρ₁ ρ₂ ρ₂' : HLLCEnv}
    (href : RefreshHoleRootEnv Ω₂ h ρ₂ ρ₂')
    (hdom₁ : ∀ id, h.rootIdent? = some id → Ω₁ id = none ∧ ρ₁.lookup? (identToHLLC id) = none)
    (hsh : ∀ ℓ w, Ω₂.findSharedLoanVal? ℓ = some w → (Ω₁.union Ω₂).findSharedLoanVal? ℓ = some w)
    (hsym : ∀ σ, Ω₂.containsSym σ → (ρ₁.union ρ₂).lookup? (symVar σ) = ρ₂.lookup? (symVar σ)) :
    RefreshHoleRootEnv (Ω₁.union Ω₂) h (ρ₁.union ρ₂) (ρ₁.union ρ₂') := by
  cases href with
  | someRoot hr hi => exact .someRoot hr (hi.union_right (hdom₁ _ hr).1 (hdom₁ _ hr).2 hsh hsym)
  | noneRoot hr => exact .noneRoot hr

/-- Full disjointness of both LLBC# states and HLLC environments. -/
def EnvState.DisjointFull (S₁ S₂ : EnvState) : Prop :=
  S₁.Ω.Disjoint S₂.Ω ∧ S₁.ρ.Disjoint S₂.ρ

theorem EnvState.Disjoint.symm {S₁ S₂ : EnvState} (h : S₁.Disjoint S₂) : S₂.Disjoint S₁ :=
  State.Disjoint.symm h

theorem EnvState.DisjointFull.symm {S₁ S₂ : EnvState} (h : S₁.DisjointFull S₂) : S₂.DisjointFull S₁ :=
  ⟨State.Disjoint.symm h.1, h.2.symm⟩

/-- Right-prioritized union of two `EnvState`s (`S₂` local over `S₁` frame in both `Ω` and `ρ`),
matching `State.union` and `HLLCEnv.union` with exact syntactic right-update commutativity. -/
def EnvState.unionLocal (S₁ S₂ : EnvState) : EnvState where
  Ω := S₁.Ω.union S₂.Ω
  ρ := S₁.ρ.union S₂.ρ

theorem State.applySubst_union {sub : IdSubst} (hinj : sub.Injective) (Ω₁ Ω₂ : State) :
    (Ω₁.union Ω₂).applySubst sub = (Ω₁.applySubst sub).union (Ω₂.applySubst sub) := by
  apply State.ext
  · intro i
    simp only [State.union_apply]
    by_cases himg : ∃ i₀, sub.applyIdent i₀ = i
    · obtain ⟨i₀, rfl⟩ := himg
      simp only [State.applySubst_apply hinj, State.union_apply]
      cases Ω₂ i₀ <;> cases Ω₁ i₀ <;> rfl
    · have hnone : ∀ Ω : State, (Ω.applySubst sub) i = none := fun Ω => by
        cases hg : (Ω.applySubst sub) i with
        | none => rfl
        | some _ =>
          obtain ⟨i₀, _, hi₀, _, _⟩ := State.applySubst_apply_of_some hinj hg
          exact False.elim (himg ⟨i₀, hi₀⟩)
      simp [hnone]
  · simp [State.applySubst_abs, List.map_append]

private theorem EnvState.ext_mk {Ω₁ Ω₂ : State} {ρ₁ ρ₂ : HLLCEnv}
    (hΩ : Ω₁ = Ω₂) (hρ : ρ₁ = ρ₂) : EnvState.mk Ω₁ ρ₁ = EnvState.mk Ω₂ ρ₂ :=
  hΩ ▸ hρ ▸ rfl

@[simp] theorem EnvState.union_Ω (S₁ S₂ : EnvState) : (S₁.union S₂).Ω = S₁.Ω.union S₂.Ω := rfl
@[simp] theorem EnvState.union_ρ (S₁ S₂ : EnvState) : (S₁.union S₂).ρ = S₁.ρ ++ S₂.ρ := rfl
@[simp] theorem EnvState.union_apply (S₁ S₂ : EnvState) (id : Ident) :
    (S₁.union S₂) id = (S₂ id).or (S₁ id) := State.union_apply S₁.Ω S₂.Ω id
theorem EnvState.applySubst_union {sub : IdSubst} (hinj : sub.Injective) (S₁ S₂ : EnvState) :
    (S₁.union S₂).applySubst sub = (S₁.applySubst sub).union (S₂.applySubst sub) :=
  EnvState.ext_mk (State.applySubst_union hinj S₁.Ω S₂.Ω) (List.map_append ..)

@[simp] theorem EnvState.unionLocal_Ω (S₁ S₂ : EnvState) : (S₁.unionLocal S₂).Ω = S₁.Ω.union S₂.Ω := rfl
@[simp] theorem EnvState.unionLocal_ρ (S₁ S₂ : EnvState) : (S₁.unionLocal S₂).ρ = S₁.ρ.union S₂.ρ := rfl
@[simp] theorem EnvState.unionLocal_apply (S₁ S₂ : EnvState) (id : Ident) :
    (S₁.unionLocal S₂) id = (S₂ id).or (S₁ id) := State.union_apply S₁.Ω S₂.Ω id
@[simp] theorem EnvState.unionLocal_stepTo_right (S₁ S₂ : EnvState) (Ω' : State) (ρ' : HLLCEnv) :
    S₁.unionLocal (S₂.stepTo Ω' ρ') = { Ω := S₁.Ω.union Ω', ρ := S₁.ρ.union ρ' } := rfl
theorem EnvState.applySubst_unionLocal {sub : IdSubst} (hinj : sub.Injective) (S₁ S₂ : EnvState) :
    (S₁.unionLocal S₂).applySubst sub = (S₁.applySubst sub).unionLocal (S₂.applySubst sub) :=
  EnvState.ext_mk (State.applySubst_union hinj S₁.Ω S₂.Ω) (HLLCEnv.applySubst_union sub S₁.ρ S₂.ρ)

theorem EnvState.lookup?_union_eq_unionLocal {S₁ S₂ : EnvState} (hdisj : S₁.ρ.Disjoint S₂.ρ) (x : Var) :
    (S₁.union S₂).ρ.lookup? x = (S₁.unionLocal S₂).ρ.lookup? x := by
  change (S₂.ρ.union S₁.ρ).lookup? x = (S₁.ρ.union S₂.ρ).lookup? x
  simp only [HLLCEnv.lookup?_union]
  rcases hdisj x with h₁ | h₂
  · simp [h₁]
  · simp [h₂]

theorem StateRelEnv.union_iff_unionLocal {S₁ S₂ : EnvState}
    (hwf : (S₁.unionLocal S₂).WF) (hdisj : S₁.ρ.Disjoint S₂.ρ) :
    StateRelEnv (S₁.unionLocal S₂) (S₁.union S₂) ∧ StateRelEnv (S₁.union S₂) (S₁.unionLocal S₂) :=
  StateRelEnv.of_lookup?_eq_on_wf hwf
    (fun _ _ => EnvState.lookup?_union_eq_unionLocal hdisj _)
    (fun _ _ => EnvState.lookup?_union_eq_unionLocal hdisj _)
    (fun _ _ _ _ => EnvState.lookup?_union_eq_unionLocal hdisj _)
    (fun _ => EnvState.lookup?_union_eq_unionLocal hdisj _)

@[simp] theorem EnvState.unionLocal_set_right (S₁ S₂ : EnvState) (id : Ident) (w : Val) :
    S₁.unionLocal (S₂.set id w) = (S₁.unionLocal S₂).set id w :=
  EnvState.ext_mk (State.union_set_right S₁.Ω S₂.Ω id w) rfl

theorem EnvState.unionLocal_setRho_right {S₁ : EnvState} (S₂ : EnvState) {x : Var} (hv : HLLC.Val)
    (hρ : S₁.ρ.lookup? x = none) : S₁.unionLocal (S₂.setRho x hv) = (S₁.unionLocal S₂).setRho x hv :=
  EnvState.ext_mk rfl (HLLCEnv.union_set_right S₂.ρ hv hρ)

theorem EnvState.unionLocal_eraseRho_right {S₁ : EnvState} (S₂ : EnvState) {x : Var}
    (hρ : S₁.ρ.lookup? x = none) : S₁.unionLocal (S₂.eraseRho x) = (S₁.unionLocal S₂).eraseRho x :=
  EnvState.ext_mk rfl (HLLCEnv.union_erase_right S₂.ρ hρ)

theorem EnvState.unionLocal_setWithHLLC_right {S₁ : EnvState} (S₂ : EnvState) {id : Ident} (w : Val) (hv : HLLC.Val)
    (hρ : S₁.ρ.lookup? (identToHLLC id) = none) :
    S₁.unionLocal (S₂.setWithHLLC id w hv) = (S₁.unionLocal S₂).setWithHLLC id w hv :=
  EnvState.ext_mk (State.union_set_right S₁.Ω S₂.Ω id w) (HLLCEnv.union_set_right S₂.ρ hv hρ)

theorem EnvState.unionLocal_erase_right {S₁ S₂ : EnvState} {id : Ident} (h₁ : S₁ id = none) :
    S₁.unionLocal (S₂.erase id) = (S₁.unionLocal S₂).erase id :=
  EnvState.ext_mk (State.union_erase_right h₁) rfl

theorem EnvState.unionLocal_eraseWithHLLC_right {S₁ S₂ : EnvState} {id : Ident}
    (h₁ : S₁ id = none) (hρ : S₁.ρ.lookup? (identToHLLC id) = none) :
    S₁.unionLocal (S₂.eraseWithHLLC id) = (S₁.unionLocal S₂).eraseWithHLLC id :=
  EnvState.ext_mk (State.union_erase_right h₁) (HLLCEnv.union_erase_right S₂.ρ hρ)

@[simp] theorem EnvState.unionLocal_pushAbs_right (S₁ S₂ : EnvState) (A : RegionAbs) :
    S₁.unionLocal (S₂.pushAbs A) = (S₁.unionLocal S₂).pushAbs A :=
  EnvState.ext_mk (State.union_pushAbs_right S₁.Ω S₂.Ω A) rfl

theorem EnvState.unionLocal_pushAbsWithClosure_right {S₁ : EnvState} (S₂ : EnvState) (A : RegionAbs) (f : HLLC.Val)
    (hρ : S₁.ρ.lookup? (backVar A.absId) = none) :
    S₁.unionLocal (S₂.pushAbsWithClosure A f) = (S₁.unionLocal S₂).pushAbsWithClosure A f :=
  EnvState.ext_mk (State.union_pushAbs_right S₁.Ω S₂.Ω A) (HLLCEnv.union_set_right S₂.ρ f hρ)

@[simp] theorem EnvState.unionLocal_pushAbsList_right (S₁ S₂ : EnvState) (As : List RegionAbs) :
    S₁.unionLocal (S₂.pushAbsList As) = (S₁.unionLocal S₂).pushAbsList As :=
  EnvState.ext_mk (State.union_pushAbsList_right S₁.Ω S₂.Ω As) rfl

theorem EnvState.unionLocal_removeAbs_right {S₁ S₂ : EnvState} {absId : AbsId} (hf : S₁.FreshAbsId absId) :
    S₁.unionLocal (S₂.removeAbs absId) = (S₁.unionLocal S₂).removeAbs absId :=
  EnvState.ext_mk (State.union_removeAbs_right hf).symm rfl

theorem EnvState.unionLocal_removeAbsWithHLLC_right {S₁ S₂ : EnvState} {absId : AbsId}
    (hf : S₁.FreshAbsId absId) (hρ : S₁.ρ.lookup? (backVar absId) = none) :
    S₁.unionLocal (S₂.removeAbsWithHLLC absId) = (S₁.unionLocal S₂).removeAbsWithHLLC absId :=
  EnvState.ext_mk (State.union_removeAbs_right hf).symm (HLLCEnv.union_erase_right S₂.ρ hρ)

theorem EnvState.unionLocal_updateAbsVals_right {S₁ S₂ : EnvState} {absId : AbsId} {vals' : List Val}
    (hf : S₁.FreshAbsId absId) :
    S₁.unionLocal (S₂.updateAbsVals absId vals') = (S₁.unionLocal S₂).updateAbsVals absId vals' :=
  EnvState.ext_mk (State.union_updateAbsVals_right hf vals').symm rfl

theorem EnvState.unionLocal_substLoan_right {S₁ S₂ : EnvState} {ℓ_new ℓ_old : Loan} (hf : S₁.FreshLoan ℓ_old) :
    S₁.unionLocal (S₂.substLoan ℓ_new ℓ_old) = (S₁.unionLocal S₂).substLoan ℓ_new ℓ_old :=
  EnvState.ext_mk (State.union_substLoan_right hf).symm rfl

theorem EnvState.unionLocal_substSymEnv_right {S₁ S₂ : EnvState} {σ : SymId} {w : Val}
    (hf : S₁.FreshSym σ) (hρ : S₁.ρ.lookup? (symVar σ) = none) :
    S₁.unionLocal (S₂.substSymEnv σ w) = (S₁.unionLocal S₂).substSymEnv σ w :=
  EnvState.ext_mk (State.union_substSym_right hf w).symm (HLLCEnv.union_erase_right S₂.ρ hρ)

theorem EnvState.unionLocal_substSymBindEnv_right {S₁ S₂ : EnvState} {σ : SymId} {w : Val}
    {σ_new : SymId} {hv_new : HLLC.Val} (hf : S₁.FreshSym σ)
    (hρ : S₁.ρ.lookup? (symVar σ) = none) (hρ_new : S₁.ρ.lookup? (symVar σ_new) = none) :
    S₁.unionLocal (S₂.substSymBindEnv σ w σ_new hv_new) = (S₁.unionLocal S₂).substSymBindEnv σ w σ_new hv_new :=
  EnvState.ext_mk (State.union_substSym_right hf w).symm
    ((HLLCEnv.union_set_right _ hv_new hρ_new).trans
      (congrArg (fun r : HLLCEnv => r.set (symVar σ_new) hv_new) (HLLCEnv.union_erase_right S₂.ρ hρ)))

/-- All HLLC variables occurring as bound keys or inside bound `HLLC.Val`s in `ρ`. -/
def HLLCEnv.allVars (ρ : HLLCEnv) : List Var :=
  ρ.flatMap (fun (k, v) => k :: v.allVars)

/-- Upper bound on `.toList.length` of any variable occurring in `ρ.allVars`. -/
def HLLCEnv.maxIdBound (ρ : HLLCEnv) : Nat :=
  (ρ.allVars.map (fun s => s.toList.length)).foldr max 0

private theorem le_foldr_max_of_mem {x : Nat} {xs : List Nat} (h : x ∈ xs) :
    x ≤ xs.foldr max 0 := by
  induction xs with
  | nil => nomatch h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · exact Nat.le_max_left x _
    · exact Nat.le_trans (ih hm) (Nat.le_max_right a _)

theorem HLLCEnv.length_le_maxIdBound_of_mem_allVars {ρ : HLLCEnv} {s : Var}
    (h : s ∈ ρ.allVars) : s.toList.length ≤ ρ.maxIdBound :=
  le_foldr_max_of_mem (List.mem_map_of_mem h)

theorem HLLCEnv.le_maxIdBound_of_anonVar_mem {ρ : HLLCEnv} {u : Unnamed}
    (h : anonVar u ∈ ρ.allVars) : u ≤ ρ.maxIdBound :=
  Nat.le_trans (by simp [anonVar]; omega) (HLLCEnv.length_le_maxIdBound_of_mem_allVars h)

theorem HLLCEnv.le_maxIdBound_of_symVar_mem {ρ : HLLCEnv} {σ : SymId}
    (h : symVar σ ∈ ρ.allVars) : σ ≤ ρ.maxIdBound :=
  Nat.le_trans (by simp [symVar]; omega) (HLLCEnv.length_le_maxIdBound_of_mem_allVars h)

theorem HLLCEnv.le_maxIdBound_of_backVar_mem {ρ : HLLCEnv} {a : AbsId}
    (h : backVar a ∈ ρ.allVars) : a ≤ ρ.maxIdBound :=
  Nat.le_trans (by simp [backVar]; omega) (HLLCEnv.length_le_maxIdBound_of_mem_allVars h)

theorem HLLCEnv.lookup?_eq_none_of_not_mem_allVars {ρ : HLLCEnv} {x : Var}
    (h : x ∉ ρ.allVars) : ρ.lookup? x = none :=
  (HLLCEnv.lookup?_eq_none_iff ρ x).mpr fun v hv =>
    h (List.mem_flatMap.mpr ⟨(x, v), hv, .head _⟩)

theorem HLLCEnv.lookup?_anonVar_eq_none_of_gt_maxIdBound {ρ : HLLCEnv} {u : Unnamed}
    (h : ρ.maxIdBound < u) : ρ.lookup? (anonVar u) = none :=
  HLLCEnv.lookup?_eq_none_of_not_mem_allVars fun hm =>
    Nat.not_le_of_gt h (HLLCEnv.le_maxIdBound_of_anonVar_mem hm)

theorem HLLCEnv.lookup?_symVar_eq_none_of_gt_maxIdBound {ρ : HLLCEnv} {σ : SymId}
    (h : ρ.maxIdBound < σ) : ρ.lookup? (symVar σ) = none :=
  HLLCEnv.lookup?_eq_none_of_not_mem_allVars fun hm =>
    Nat.not_le_of_gt h (HLLCEnv.le_maxIdBound_of_symVar_mem hm)

theorem HLLCEnv.lookup?_backVar_eq_none_of_gt_maxIdBound {ρ : HLLCEnv} {a : AbsId}
    (h : ρ.maxIdBound < a) : ρ.lookup? (backVar a) = none :=
  HLLCEnv.lookup?_eq_none_of_not_mem_allVars fun hm =>
    Nat.not_le_of_gt h (HLLCEnv.le_maxIdBound_of_backVar_mem hm)

theorem IdSubst.applyHLLCVar_eq_self {sub : IdSubst} {s : Var}
    (hvar : sub.var = id)
    (hunnamed : ∀ u, s = anonVar u → sub.unnamed u = u)
    (hsym : ∀ σ, s = symVar σ → sub.sym σ = σ)
    (habs : ∀ a, s = backVar a → sub.absId a = a) :
    sub.applyHLLCVar s = s := by
  have hid := IdSubst.applyHLLCVar_idSubst s
  unfold IdSubst.applyHLLCVar at hid ⊢
  simp only [IdSubst.idSubst, id_eq] at hid ⊢
  split
  · rename_i hc; simp only [hc, ↓reduceIte] at hid; simpa [hvar] using hid
  · rename_i hc₁; simp only [hc₁] at hid
    split
    · rename_i hc₂; simp only [hc₂, ↓reduceIte] at hid; rw [hunnamed _ hid.symm]; exact hid
    · rename_i hc₂; simp only [hc₂] at hid
      split
      · rename_i hc₃; simp only [hc₃, ↓reduceIte] at hid; rw [hsym _ hid.symm]; exact hid
      · rename_i hc₃; simp only [hc₃] at hid
        split
        · rename_i hc₄; simp only [hc₄, ↓reduceIte] at hid; rw [habs _ hid.symm]; exact hid
        · rfl

theorem HLLCEnv.applySubst_eq_self {sub : IdSubst} {ρ : HLLCEnv}
    (hvar : sub.var = id)
    (hunnamed : ∀ u, anonVar u ∈ ρ.allVars → sub.unnamed u = u)
    (hsym : ∀ σ, symVar σ ∈ ρ.allVars → sub.sym σ = σ)
    (habs : ∀ a, backVar a ∈ ρ.allVars → sub.absId a = a) :
    ρ.applySubst sub = ρ := by
  have hall : ∀ s ∈ ρ.allVars, sub.applyHLLCVar s = s := fun s hs =>
    IdSubst.applyHLLCVar_eq_self hvar
      (fun u hu => hunnamed u (hu ▸ hs))
      (fun σ hσ => hsym σ (hσ ▸ hs))
      (fun a ha => habs a (ha ▸ hs))
  apply list_map_eq_self
  rintro ⟨k, v⟩ hkv
  have hk : sub.applyHLLCVar k = k :=
    hall k (List.mem_flatMap.mpr ⟨(k, v), hkv, .head _⟩)
  have hv : v.renameVars sub.applyHLLCVar = v :=
    (HLLC.Val.renameVars_congr v fun x hx =>
      hall x (List.mem_flatMap.mpr ⟨(k, v), hkv, .tail _ hx⟩)).trans (HLLC.Val.renameVars_id v)
  exact Prod.ext hk hv

/-- Combined upper bounds on `SymId`, `AbsId`, and `Unnamed` across both `S.Ω` and `S.ρ`. -/
def EnvState.maxSymBound (S : EnvState) : Nat := max S.Ω.maxSym S.ρ.maxIdBound
def EnvState.maxAbsIdBound (S : EnvState) : Nat := max S.Ω.maxAbsId S.ρ.maxIdBound
def EnvState.maxUnnamedBound (S : EnvState) : Nat := max S.Ω.maxUnnamed S.ρ.maxIdBound

def EnvState.hasSymEnvB (S : EnvState) (σ : SymId) : Bool :=
  S.Ω.hasSymB σ || decide (symVar σ ∈ S.ρ.allVars)
def EnvState.hasAbsIdEnvB (S : EnvState) (a : AbsId) : Bool :=
  S.Ω.hasAbsIdB a || decide (backVar a ∈ S.ρ.allVars)
def EnvState.hasUnnamedEnvB (S : EnvState) (u : Unnamed) : Bool :=
  S.Ω.hasUnnamedB u || decide (anonVar u ∈ S.ρ.allVars)

/-- Collision-avoiding substitution `IdSubst.avoidingEnv S_l S_r S_f` fixing all IDs in `S_l` or
    `S_r` (both `Ω` and `ρ`) and shifting all other IDs above `S_l`, `S_r`, and `S_f`. -/
def IdSubst.avoidingEnv (S_l S_r S_f : EnvState) : IdSubst where
  loan := shiftDisjoint (fun ℓ => S_l.Ω.hasLoanB ℓ || S_r.Ω.hasLoanB ℓ)
    (max S_l.Ω.maxLoan (max S_r.Ω.maxLoan S_f.Ω.maxLoan) + 1)
  sym := shiftDisjoint (fun σ => S_l.hasSymEnvB σ || S_r.hasSymEnvB σ)
    (max S_l.maxSymBound (max S_r.maxSymBound S_f.maxSymBound) + 1)
  absId := shiftDisjoint (fun a => S_l.hasAbsIdEnvB a || S_r.hasAbsIdEnvB a)
    (max S_l.maxAbsIdBound (max S_r.maxAbsIdBound S_f.maxAbsIdBound) + 1)
  unnamed := shiftDisjoint (fun u => S_l.hasUnnamedEnvB u || S_r.hasUnnamedEnvB u)
    (max S_l.maxUnnamedBound (max S_r.maxUnnamedBound S_f.maxUnnamedBound) + 1)
  var := id

theorem IdSubst.Injective.avoidingEnv (S_l S_r S_f : EnvState) :
    (IdSubst.avoidingEnv S_l S_r S_f).Injective where
  loan := (IdSubst.Injective.avoiding S_l.Ω S_r.Ω S_f.Ω).loan
  sym := shiftDisjoint_injective fun σ h => by
    simp only [Bool.or_eq_true, EnvState.hasSymEnvB, State.hasSymB_eq_true_iff, decide_eq_true_eq] at h
    rcases h with (h₁ | h₁) | (h₂ | h₂)
    · exact lt_max3_succ_of_le_first (Nat.le_trans (State.le_maxSym_of_containsSym h₁) (Nat.le_max_left ..))
    · exact lt_max3_succ_of_le_first (Nat.le_trans (HLLCEnv.le_maxIdBound_of_symVar_mem h₁) (Nat.le_max_right ..))
    · exact lt_max3_succ_of_le_second (Nat.le_trans (State.le_maxSym_of_containsSym h₂) (Nat.le_max_left ..))
    · exact lt_max3_succ_of_le_second (Nat.le_trans (HLLCEnv.le_maxIdBound_of_symVar_mem h₂) (Nat.le_max_right ..))
  absId := shiftDisjoint_injective fun a h => by
    simp only [Bool.or_eq_true, EnvState.hasAbsIdEnvB, State.hasAbsIdB_eq_true_iff, decide_eq_true_eq] at h
    rcases h with (h₁ | h₁) | (h₂ | h₂)
    · exact lt_max3_succ_of_le_first (Nat.le_trans (State.le_maxAbsId_of_containsAbsId h₁) (Nat.le_max_left ..))
    · exact lt_max3_succ_of_le_first (Nat.le_trans (HLLCEnv.le_maxIdBound_of_backVar_mem h₁) (Nat.le_max_right ..))
    · exact lt_max3_succ_of_le_second (Nat.le_trans (State.le_maxAbsId_of_containsAbsId h₂) (Nat.le_max_left ..))
    · exact lt_max3_succ_of_le_second (Nat.le_trans (HLLCEnv.le_maxIdBound_of_backVar_mem h₂) (Nat.le_max_right ..))
  unnamed := shiftDisjoint_injective fun u h => by
    simp only [Bool.or_eq_true, EnvState.hasUnnamedEnvB, State.hasUnnamedB, decide_eq_true_eq] at h
    rcases h with (h₁ | h₁) | (h₂ | h₂)
    · exact lt_max3_succ_of_le_first (Nat.le_trans (State.le_maxUnnamed_of_isSome h₁) (Nat.le_max_left ..))
    · exact lt_max3_succ_of_le_first (Nat.le_trans (HLLCEnv.le_maxIdBound_of_anonVar_mem h₁) (Nat.le_max_right ..))
    · exact lt_max3_succ_of_le_second (Nat.le_trans (State.le_maxUnnamed_of_isSome h₂) (Nat.le_max_left ..))
    · exact lt_max3_succ_of_le_second (Nat.le_trans (HLLCEnv.le_maxIdBound_of_anonVar_mem h₂) (Nat.le_max_right ..))
  var := Function.injective_id

@[simp]
theorem EnvState.applySubst_avoidingEnv_left (S_l S_r S_f : EnvState) :
    S_l.applySubst (IdSubst.avoidingEnv S_l S_r S_f) = S_l := by
  apply EnvState.ext_mk
  · apply State.applySubst_eq_self (IdSubst.Injective.avoidingEnv S_l S_r S_f) rfl
    · intro u hu; unfold IdSubst.avoidingEnv; simp only
      exact shiftDisjoint_eq_self _ (by simp [EnvState.hasUnnamedEnvB, State.hasUnnamedB, hu])
    · intro A hA; unfold IdSubst.avoidingEnv; simp only
      refine shiftDisjoint_eq_self _ ?_; simp [EnvState.hasAbsIdEnvB, State.hasAbsIdB_eq_true_iff]
      exact Or.inl (Or.inl ⟨A, hA, rfl⟩)
    · intro ℓ hℓ; unfold IdSubst.avoidingEnv; simp only
      refine shiftDisjoint_eq_self _ ?_; simp [State.hasLoanB_eq_true_iff]; exact Or.inl hℓ
    · intro σ hσ; unfold IdSubst.avoidingEnv; simp only
      refine shiftDisjoint_eq_self _ ?_; simp [EnvState.hasSymEnvB, State.hasSymB_eq_true_iff]
      exact Or.inl (Or.inl hσ)
  · apply HLLCEnv.applySubst_eq_self rfl
    · intro u hu; unfold IdSubst.avoidingEnv; simp only
      exact shiftDisjoint_eq_self _ (by simp [EnvState.hasUnnamedEnvB, hu])
    · intro σ hσ; unfold IdSubst.avoidingEnv; simp only
      exact shiftDisjoint_eq_self _ (by simp [EnvState.hasSymEnvB, hσ])
    · intro a ha; unfold IdSubst.avoidingEnv; simp only
      exact shiftDisjoint_eq_self _ (by simp [EnvState.hasAbsIdEnvB, ha])

@[simp]
theorem EnvState.applySubst_avoidingEnv_right (S_l S_r S_f : EnvState) :
    S_r.applySubst (IdSubst.avoidingEnv S_l S_r S_f) = S_r := by
  apply EnvState.ext_mk
  · apply State.applySubst_eq_self (IdSubst.Injective.avoidingEnv S_l S_r S_f) rfl
    · intro u hu; unfold IdSubst.avoidingEnv; simp only
      exact shiftDisjoint_eq_self _ (by simp [EnvState.hasUnnamedEnvB, State.hasUnnamedB, hu])
    · intro A hA; unfold IdSubst.avoidingEnv; simp only
      refine shiftDisjoint_eq_self _ ?_; simp [EnvState.hasAbsIdEnvB, State.hasAbsIdB_eq_true_iff]
      exact Or.inr (Or.inl ⟨A, hA, rfl⟩)
    · intro ℓ hℓ; unfold IdSubst.avoidingEnv; simp only
      refine shiftDisjoint_eq_self _ ?_; simp [State.hasLoanB_eq_true_iff]; exact Or.inr hℓ
    · intro σ hσ; unfold IdSubst.avoidingEnv; simp only
      refine shiftDisjoint_eq_self _ ?_; simp [EnvState.hasSymEnvB, State.hasSymB_eq_true_iff]
      exact Or.inr (Or.inl hσ)
  · apply HLLCEnv.applySubst_eq_self rfl
    · intro u hu; unfold IdSubst.avoidingEnv; simp only
      exact shiftDisjoint_eq_self _ (by simp [EnvState.hasUnnamedEnvB, hu])
    · intro σ hσ; unfold IdSubst.avoidingEnv; simp only
      exact shiftDisjoint_eq_self _ (by simp [EnvState.hasSymEnvB, hσ])
    · intro a ha; unfold IdSubst.avoidingEnv; simp only
      exact shiftDisjoint_eq_self _ (by simp [EnvState.hasAbsIdEnvB, ha])

end LeanDev.LLBCSharp
