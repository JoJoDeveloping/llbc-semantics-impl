/-
  Section 5 and Appendix E of "Sound Borrow-Checking for Rust via Symbolic Semantics"
  (arXiv:2404.02680):
  - Marked Values, Marked Region Abstractions, and Marked States (`JoinSide`, `MarkedVal`,
    `MarkedRegionAbs`, `MarkedState`, `projMarked`, `hasNoMarks`, `toState`)
  - Auxiliary Predicates (`SLoansIncl`, `WFJoinHole`)
  - Value Join (`JoinVal`, Figures 45 & 47) and Lemma E.1 (`JoinVal.preserves_rel`, `join_values_le`)
  - Environment/State Join (`JoinState`, Figure 46) and Lemma E.2 (`JoinState.preserves_rel`, `join_states_le`)
  - Marked Region Abstraction Merge (`MergeMarkedAbs`), State Collapse (`Collapse`, `CollapseStar`, Figure 48),
    Lemma E.3 (`MergeMarkedAbs.projMarked`, `collapse_merge_abs_le`), and Lemma E.4 (`Collapse.preserves_rel`, `collapse_le`)
  - Theorem 5.1 (`join_collapse_le`)
-/
import LeanDev.LLBCSharp.HoleLemmas

namespace LeanDev.LLBCSharp

/-! ## 1. Helper Lemmas on `State`, `ToAbs`, and Derived `StateRel` Rules for Join -/

namespace State

@[simp]
theorem pushAbsList_nil (Ω : State) : Ω.pushAbsList [] = Ω := by
  cases Ω; simp [pushAbsList]

@[simp]
theorem pushAbsList_singleton (Ω : State) (A : RegionAbs) :
    Ω.pushAbsList [A] = Ω.pushAbs A := rfl

@[simp]
theorem pushAbsList_cons (Ω : State) (A : RegionAbs) (As : List RegionAbs) :
    Ω.pushAbsList (A :: As) = (Ω.pushAbs A).pushAbsList As := by
  cases Ω; simp [pushAbsList, pushAbs, List.append_assoc]

@[simp]
theorem pushAbsList_append (Ω : State) (As₀ As₁ : List RegionAbs) :
    Ω.pushAbsList (As₀ ++ As₁) = (Ω.pushAbsList As₀).pushAbsList As₁ := by
  cases Ω; simp [pushAbsList, List.append_assoc]

@[simp]
theorem pushAbs_abs (Ω : State) (A : RegionAbs) : (Ω.pushAbs A).abs = Ω.abs ++ [A] := rfl

@[simp]
theorem pushAbsList_abs (Ω : State) (As : List RegionAbs) : (Ω.pushAbsList As).abs = Ω.abs ++ As := rfl

theorem findAbs?_eq_none_of_freshAbsId {Ω : State} {absId : AbsId}
    (hfresh : Ω.FreshAbsId absId) :
    Ω.findAbs? absId = none := by
  simp only [findAbs?]
  rw [List.find?_eq_none]
  intro A hA
  simp only [beq_iff_eq]
  intro hEq
  exact hfresh ⟨A, hA, hEq⟩

theorem findAbs?_pushAbs_self {Ω : State} (A : RegionAbs)
    (hfresh : Ω.FreshAbsId A.absId) :
    (Ω.pushAbs A).findAbs? A.absId = some A := by
  simp only [findAbs?, pushAbs_abs, List.find?_append, List.find?_cons, beq_self_eq_true]
  have hnone := findAbs?_eq_none_of_freshAbsId hfresh
  simp only [findAbs?] at hnone
  rw [hnone]
  rfl

theorem findAbs?_pushAbs_of_some {Ω : State} {absId : AbsId} {B : RegionAbs}
    (hfind : Ω.findAbs? absId = some B) (A : RegionAbs) :
    (Ω.pushAbs A).findAbs? absId = some B := by
  simp only [findAbs?] at hfind
  simp only [findAbs?, pushAbs_abs, List.find?_append, hfind, Option.or]

theorem lookup_pushAbs_of_lookup {Ω : State} {h : Hole} {u : Val}
    (hlook : Ω.lookup h = some u) (A : RegionAbs) :
    (Ω.pushAbs A).lookup h = some u := by
  induction h generalizing u with
  | id i => exact hlook
  | abs absId idx =>
    simp only [lookup] at hlook ⊢
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hlook
    | some B =>
      rw [hfind] at hlook
      rw [findAbs?_pushAbs_of_some hfind A]
      exact hlook
  | step h δ ih =>
    cases δ <;> simp only [lookup] at hlook ⊢
    · split at hlook <;> try contradiction
      rename_i hmatch; rw [ih hmatch]; exact hlook
    · split at hlook <;> try contradiction
      rename_i hmatch; rw [ih hmatch]; exact hlook
    · split at hlook <;> try contradiction
      rename_i hmatch; rw [ih hmatch]; exact hlook
    · split at hlook <;> try contradiction
      rename_i hmatch; rw [ih hmatch]; exact hlook
    · split at hlook <;> try contradiction
      rename_i hmatch; rw [ih hmatch]; exact hlook
    · split at hlook <;> try contradiction
      rename_i hmatch; rw [ih hmatch]; exact hlook

theorem updateAbsVals_pushAbs_self {Ω : State} (A : RegionAbs) (vals' : List Val)
    (hfresh : Ω.FreshAbsId A.absId) :
    (Ω.pushAbs A).updateAbsVals A.absId vals' = Ω.pushAbs { A with vals := vals' } := by
  cases Ω with
  | mk env abs =>
    simp only [pushAbs, updateAbsVals, List.map_append, List.map_cons, List.map_nil,
      beq_self_eq_true, ↓reduceIte, mk.injEq, true_and, List.append_cancel_right_eq]
    induction abs with
    | nil => rfl
    | cons B Bs ih =>
      have hne : (B.absId == A.absId) = Bool.false :=
        beq_false_of_ne (fun hEq => hfresh ⟨B, List.mem_cons_self, hEq⟩)
      have hfresh' : (State.mk env Bs).FreshAbsId A.absId :=
        fun ⟨C, hC, hEq⟩ => hfresh ⟨C, List.mem_cons_of_mem B hC, hEq⟩
      simp only [List.map_cons, hne, Bool.false_eq_true, ↓reduceIte, ih hfresh']

theorem FreshAbsId.pushAbs {Ω : State} {absId : AbsId} {A : RegionAbs}
    (hfresh : Ω.FreshAbsId absId) (hne : A.absId ≠ absId) :
    (Ω.pushAbs A).FreshAbsId absId := by
  rintro ⟨B, hB, hEq⟩
  simp only [pushAbs_abs, List.mem_append, List.mem_singleton] at hB
  rcases hB with hB | rfl
  · exact hfresh ⟨B, hB, hEq⟩
  · exact hne hEq

theorem lookup_pushAbs_of_not_insideAbs {Ω : State} {h : Hole}
    (hnotAbs : h.insideAbs = Bool.false) (A : RegionAbs) :
    (Ω.pushAbs A).lookup h = Ω.lookup h := by
  induction h with
  | id i => rfl
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [lookup, ih hnotAbs]

theorem lookup_pushAbsList_of_not_insideAbs {Ω : State} {h : Hole}
    (hnotAbs : h.insideAbs = Bool.false) (As : List RegionAbs) :
    (Ω.pushAbsList As).lookup h = Ω.lookup h := by
  induction As generalizing Ω with
  | nil => simp
  | cons A As ih =>
    rw [pushAbsList_cons, ih, lookup_pushAbs_of_not_insideAbs hnotAbs]

theorem update_pushAbs_of_not_insideAbs {Ω Ω' : State} {h : Hole} {w : Val}
    (hnotAbs : h.insideAbs = Bool.false) (hupd : Ω.update h w = some Ω') (A : RegionAbs) :
    (Ω.pushAbs A).update h w = some (Ω'.pushAbs A) := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [update, Option.some.injEq] at hupd
    subst hupd
    rfl
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [update, lookup_pushAbs_of_not_insideAbs hnotAbs] at hupd ⊢
    · split at hupd <;> try contradiction
      exact ih hnotAbs hupd
    · split at hupd <;> try contradiction
      exact ih hnotAbs hupd
    · split at hupd <;> try contradiction
      exact ih hnotAbs hupd
    · split at hupd <;> try contradiction
      exact ih hnotAbs hupd
    · split at hupd <;> try contradiction
      exact ih hnotAbs hupd
    · split at hupd <;> try contradiction
      exact ih hnotAbs hupd

theorem update_pushAbsList_of_not_insideAbs {Ω Ω' : State} {h : Hole} {w : Val}
    (hnotAbs : h.insideAbs = Bool.false) (hupd : Ω.update h w = some Ω') (As : List RegionAbs) :
    (Ω.pushAbsList As).update h w = some (Ω'.pushAbsList As) := by
  induction As generalizing Ω Ω' with
  | nil => simp [hupd]
  | cons A As ih =>
    rw [pushAbsList_cons, pushAbsList_cons]
    exact ih (update_pushAbs_of_not_insideAbs hnotAbs hupd A)

end State

/-- Every region abstraction produced by `ToAbs` has `canEnd = Bool.true`. -/
theorem ToAbs.canEnd_eq_true {v : Val} {As : List RegionAbs} (h : ToAbs v As) :
    ∀ A ∈ As, A.canEnd = Bool.true := by
  induction h with
  | empty => intro A hA; nomatch hA
  | plain | sharedBorrow | sharedLoan | mutLoan | mutBorrow =>
    intro A hA; simp at hA; subst hA; rfl
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih_l ih_r =>
    intro A hA
    rcases List.mem_append.mp hA with hA | hA
    · exact ih_l A hA
    · exact ih_r A hA

/-- Shifting all `absId`s in `ToAbs` by a constant offset `k` preserves `ToAbs` and `vals`. -/
def RegionAbs.shiftAbsId (k : Nat) (A : RegionAbs) : RegionAbs :=
  { A with absId := A.absId + k }

@[simp]
theorem RegionAbs.vals_shiftAbsId (k : Nat) (A : RegionAbs) :
    (A.shiftAbsId k).vals = A.vals := rfl

@[simp]
theorem RegionAbs.absId_shiftAbsId (k : Nat) (A : RegionAbs) :
    (A.shiftAbsId k).absId = A.absId + k := rfl

theorem RegionAbs.flatMap_vals_map_shiftAbsId (k : Nat) (As : List RegionAbs) :
    (As.map (RegionAbs.shiftAbsId k)).flatMap RegionAbs.vals = As.flatMap RegionAbs.vals := by
  induction As with
  | nil => rfl
  | cons A As ih => simp [ih]

theorem ToAbs.map_shiftAbsId {v : Val} {As : List RegionAbs} (h : ToAbs v As) (k : Nat) :
    ToAbs v (As.map (RegionAbs.shiftAbsId k)) := by
  induction h with
  | empty hplain => exact .empty hplain
  | plain absId regions hplain => exact .plain (absId + k) regions hplain
  | sumLeft _ ih => exact .sumLeft ih
  | sumRight _ ih => exact .sumRight ih
  | pair _ _ hdisj ih_l ih_r =>
    rw [List.map_append]
    refine .pair ih_l ih_r ?_
    intro id hid_l hid_r
    simp only [List.mem_map] at hid_l hid_r
    rcases hid_l with ⟨A_l, ⟨B_l, hB_l, rfl⟩, rfl⟩
    rcases hid_r with ⟨A_r, ⟨B_r, hB_r, rfl⟩, hEq⟩
    have hId : B_l.absId = B_r.absId := Nat.add_right_cancel hEq.symm
    exact hdisj B_l.absId (List.mem_map_of_mem hB_l) (hId ▸ List.mem_map_of_mem hB_r)
  | sharedBorrow absId regions ℓ => exact .sharedBorrow (absId + k) regions ℓ
  | sharedLoan absId regions ℓ v => exact .sharedLoan (absId + k) regions ℓ v
  | mutLoan absId regions ℓ τ => exact .mutLoan (absId + k) regions ℓ τ
  | @mutBorrow ℓ v As absId regions τ hnoBorBot _ hnotMem hsize ih =>
    simp only [List.map_cons, List.map_nil]
    have hnotMem' : absId + k ∉ (As.map (RegionAbs.shiftAbsId k)).map RegionAbs.absId := by
      intro hmem
      simp only [List.mem_map] at hmem
      rcases hmem with ⟨A', ⟨B, hB, rfl⟩, hEq⟩
      have hId : B.absId = absId := Nat.add_right_cancel hEq
      exact hnotMem (hId ▸ List.mem_map_of_mem hB)
    have hmb := ToAbs.mutBorrow (ℓ := ℓ) (absId + k) regions hnoBorBot ih hnotMem' hsize
    rwa [RegionAbs.flatMap_vals_map_shiftAbsId] at hmb

theorem ToAbs.not_mem_map_shiftAbsId (As : List RegionAbs) (absId : AbsId) :
    absId ∉ (As.map (RegionAbs.shiftAbsId (absId + 1))).map RegionAbs.absId := by
  intro hmem
  simp only [List.mem_map] at hmem
  rcases hmem with ⟨A', ⟨B, _, rfl⟩, hEq⟩
  simp only [RegionAbs.absId_shiftAbsId] at hEq
  have hlt : absId < B.absId + (absId + 1) :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self absId) (Nat.le_add_left (absId + 1) B.absId)
  exact Nat.ne_of_gt hlt hEq

/-- Derived Rule `StateRel.le_intro_empty_abs`:
    Any state `Ω` can introduce a fresh empty region abstraction `A { vals := [] }`
    via `Le-AnonValue` (`_u ↦ ()`) + `Le-ToAbs` (`ToAbs-Plain`) + `Le-Abs-ClearValue`. -/
theorem StateRel.le_intro_empty_abs {Ω : State} {absId : AbsId} {regions : List RegionVar}
    (hfresh : Ω.FreshAbsId absId) :
    StateRel Ω (Ω.pushAbs { absId := absId, regions := regions, vals := [] }) := by
  obtain ⟨u, hfreshAnon⟩ := Ω.exists_fresh_unnamed
  have hstep₁ : StateRel Ω (Ω.set (.unnamed u) .unit) :=
    StateRel.anonValue hfreshAnon (v := .unit) rfl
  let A₁ : RegionAbs := { absId := absId, regions := regions, vals := [.unit] }
  have htoAbs : ToAbs .unit [A₁] := ToAbs.plain absId regions rfl
  have hstep₂ :=
    StateRel.toAbs (Ω_l := Ω.set (.unnamed u) .unit) (u := u)
      (State.set_self Ω (.unnamed u) .unit) htoAbs (by simp)
      (by intro A hA; simp at hA; subst hA; exact hfresh)
  rw [State.erase_set_of_none hfreshAnon, State.pushAbsList_singleton] at hstep₂
  have hfind : (Ω.pushAbs A₁).findAbs? A₁.absId = some A₁ :=
    State.findAbs?_pushAbs_self A₁ hfresh
  have hstep₃ :=
    StateRel.absClearValue (Ω_l := Ω.pushAbs A₁) (A := A₁) (v := .unit) (pre := []) (suf := [])
      hfind rfl rfl
  rw [List.append_nil, State.updateAbsVals_pushAbs_self A₁ [] hfresh] at hstep₃
  exact StateRel.trans hstep₁ (StateRel.trans hstep₂ hstep₃)

/-- Derived Rule `StateRel.le_intro_empty_absList`:
    Any state `Ω` can introduce a list of fresh empty region abstractions `As` with
    pairwise distinct `absId`s. -/
theorem StateRel.le_intro_empty_absList {Ω : State} {As : List RegionAbs}
    (hempty : ∀ A ∈ As, A.vals = [] ∧ A.canEnd = Bool.true)
    (hnodup : (As.map RegionAbs.absId).Nodup)
    (hfresh : ∀ A ∈ As, Ω.FreshAbsId A.absId) :
    StateRel Ω (Ω.pushAbsList As) := by
  induction As generalizing Ω with
  | nil =>
    rw [State.pushAbsList_nil]
    exact StateRel.refl Ω
  | cons A As ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    obtain ⟨hA_vals, hA_canEnd⟩ := hempty A List.mem_cons_self
    have hA_eq : { absId := A.absId, regions := A.regions, vals := [] } = A := by
      cases A; simp_all
    have hstep₁ : StateRel Ω (Ω.pushAbs A) := by
      rw [← hA_eq]
      exact StateRel.le_intro_empty_abs (hfresh A List.mem_cons_self)
    have hstep₂ : StateRel (Ω.pushAbs A) ((Ω.pushAbs A).pushAbsList As) := by
      apply ih (fun B hB => hempty B (List.mem_cons_of_mem A hB)) hnodup.2
      intro B hB
      apply State.FreshAbsId.pushAbs (hfresh B (List.mem_cons_of_mem A hB))
      intro hEq
      exact hnodup.1 (hEq ▸ List.mem_map_of_mem hB)
    rw [State.pushAbsList_cons]
    exact StateRel.trans hstep₁ hstep₂

/-- Derived Rule `StateRel.le_moveValue_toAbs`:
    Combines `Le-MoveValue` (`Ω_l[v] ≤ Ω₁[⊥], _u ↦ v`) and `Le-ToAbs` (`⊢ v ≺_{to-abs} As`)
    into `Ω_l[v] ≤ Ω₁[⊥], As`. -/
theorem StateRel.le_moveValue_toAbs {Ω_l Ω₁ : State} {h : Hole} {v : Val} {τ : Ty}
    {As : List RegionAbs}
    (hlook : Ω_l.lookup h = some v)
    (hnoOuterLoan : v.hasOuterLoan = Bool.false)
    (hnotInShr : h.insideSharedValue = Bool.false)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hupd : Ω_l.update h (.bot τ) = some Ω₁)
    (htoAbs : ToAbs v As)
    (hfresh : ∀ A ∈ As, Ω_l.FreshAbsId A.absId)
    (hsize : v.sizeof = τ.sizeof := by rfl) :
    StateRel Ω_l (Ω₁.pushAbsList As) := by
  obtain ⟨u, hfreshAnon⟩ := Ω₁.exists_fresh_unnamed
  have hstep₁ : StateRel Ω_l (Ω₁.set (.unnamed u) v) :=
    StateRel.moveValue hlook hnoOuterLoan hnotInShr hnotInAbs hupd hfreshAnon hsize
  have habs_eq : Ω₁.abs = Ω_l.abs := State.update_abs_eq_of_not_insideAbs hnotInAbs hupd
  have hfresh' : ∀ A ∈ As, (Ω₁.set (.unnamed u) v).FreshAbsId A.absId := by
    intro A hA ⟨B, hB, hEq⟩
    simp only [State.set_abs, habs_eq] at hB
    exact hfresh A hA ⟨B, hB, hEq⟩
  have hstep₂ :=
    StateRel.toAbs (Ω_l := Ω₁.set (.unnamed u) v) (u := u)
      (State.set_self Ω₁ (.unnamed u) v) htoAbs htoAbs.nodup_absId hfresh'
  rw [State.erase_set_of_none hfreshAnon] at hstep₂
  exact StateRel.trans hstep₁ hstep₂

/-- Derived Rule `StateRel.le_fresh_mutLoan_toAbs`:
    Combines `Le-Fresh-MutLoan` (`Ω_l[v] ≤ Ω₁[loan^m ℓ], _u ↦ borrow^m ℓ v`) and `Le-ToAbs`
    (`ToAbs-MutBorrow` with `⊢ v ≺_{to-abs} As`) into
    `Ω_l[v] ≤ Ω₁[loan^m ℓ], A { borrow^m ℓ _, (∪ As) }`. -/
theorem StateRel.le_fresh_mutLoan_toAbs {Ω_l Ω₁ : State} {h : Hole} {v : Val} {ℓ : Loan}
    {τ : Ty} {As : List RegionAbs} {absId : AbsId} {regions : List RegionVar}
    (hlook : Ω_l.lookup h = some v)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hnoBorBot : v.hasNoBorrowsOrBot = Bool.true)
    (htoAbs : ToAbs v As)
    (hfreshLoan : Ω_l.FreshLoan ℓ)
    (hupd : Ω_l.update h (.loanMut ℓ τ) = some Ω₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hsize : v.sizeof = τ.sizeof := by rfl) :
    StateRel Ω_l
      (Ω₁.pushAbs
        { absId := absId
          regions := regions
          vals := .borrowMut ℓ (.ignored τ) :: As.flatMap RegionAbs.vals }) := by
  obtain ⟨u, hfreshAnon⟩ := Ω₁.exists_fresh_unnamed
  have hstep₁ : StateRel Ω_l (Ω₁.set (.unnamed u) (.borrowMut ℓ v)) :=
    StateRel.freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize
  have htoAbs_shifted : ToAbs v (As.map (RegionAbs.shiftAbsId (absId + 1))) :=
    htoAbs.map_shiftAbsId (absId + 1)
  have hnotMem := ToAbs.not_mem_map_shiftAbsId As absId
  have htoAbs_bor := ToAbs.mutBorrow (ℓ := ℓ) absId regions hnoBorBot htoAbs_shifted hnotMem hsize
  rw [RegionAbs.flatMap_vals_map_shiftAbsId] at htoAbs_bor
  have habs_eq : Ω₁.abs = Ω_l.abs := State.update_abs_eq_of_not_insideAbs hnotInAbs hupd
  let A_bor : RegionAbs :=
    { absId := absId
      regions := regions
      vals := .borrowMut ℓ (.ignored τ) :: As.flatMap RegionAbs.vals }
  have hfresh' : ∀ A ∈ [A_bor], (Ω₁.set (.unnamed u) (.borrowMut ℓ v)).FreshAbsId A.absId := by
    intro A hA ⟨B, hB, hEq⟩
    simp only [List.mem_singleton] at hA
    subst hA
    simp only [State.set_abs, habs_eq] at hB
    exact hfreshAbs ⟨B, hB, hEq⟩
  have hstep₂ :=
    StateRel.toAbs (Ω_l := Ω₁.set (.unnamed u) (.borrowMut ℓ v)) (u := u)
      (State.set_self Ω₁ (.unnamed u) (.borrowMut ℓ v)) htoAbs_bor htoAbs_bor.nodup_absId hfresh'
  rw [State.erase_set_of_none hfreshAnon, State.pushAbsList_singleton] at hstep₂
  exact StateRel.trans hstep₁ hstep₂

/-- Derived Rule `StateRel.le_fresh_sharedBorrow_abs`:
    Combines `Le-Fresh-SharedBorrow` (`Ω_l[loan^s ℓ v] ≤ Ω_l[loan^s ℓ v], _u ↦ borrow^s ℓ`)
    and `Le-ToAbs` (`ToAbs-SharedBorrow`) into `Ω_l ≤ Ω_l, A { borrow^s ℓ }`. -/
theorem StateRel.le_fresh_sharedBorrow_abs {Ω_l : State} {h : Hole} {ℓ : Loan} {v : Val}
    {absId : AbsId} {regions : List RegionVar}
    (hlook : Ω_l.lookup h = some (.loanShr ℓ v))
    (hfreshAbs : Ω_l.FreshAbsId absId) :
    StateRel Ω_l (Ω_l.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ] }) := by
  obtain ⟨u, hfreshAnon⟩ := Ω_l.exists_fresh_unnamed
  have hstep₁ : StateRel Ω_l (Ω_l.set (.unnamed u) (.borrowShr ℓ)) :=
    StateRel.freshSharedBorrow hlook hfreshAnon
  have htoAbs : ToAbs (.borrowShr ℓ) [{ absId := absId, regions := regions, vals := [.borrowShr ℓ] }] :=
    ToAbs.sharedBorrow absId regions ℓ
  have hstep₂ :=
    StateRel.toAbs (Ω_l := Ω_l.set (.unnamed u) (.borrowShr ℓ)) (u := u)
      (State.set_self Ω_l (.unnamed u) (.borrowShr ℓ)) htoAbs (by simp)
      (by intro A hA; simp at hA; subst hA; exact hfreshAbs)
  rw [State.erase_set_of_none hfreshAnon, State.pushAbsList_singleton] at hstep₂
  exact StateRel.trans hstep₁ hstep₂

/-! ## 2. Marked Values, Marked Region Abstractions, and Marked States (Section 5 & Appendix E.1) -/

/-- Branch marker `m ∈ {l, r}` for marked values inside region abstractions (Section 5.1, page 23). -/
inductive JoinSide where
  | left
  | right
  deriving DecidableEq, Repr, Inhabited

namespace JoinSide

/-- The opposite branch marker (`l ↔ r`). -/
def other : JoinSide → JoinSide
  | .left => .right
  | .right => .left

@[simp] theorem other_left : JoinSide.left.other = .right := rfl
@[simp] theorem other_right : JoinSide.right.other = .left := rfl
@[simp] theorem other_other (m : JoinSide) : m.other.other = m := by cases m <;> rfl

end JoinSide

/-- A value inside a region abstraction during join/collapse, optionally carrying a branch marker
    `mark : Option JoinSide` (`none` = unmarked, `some .left` = solid box `l`, `some .right` = dashed box `r`). -/
structure MarkedVal where
  mark : Option JoinSide := none
  val : Val
  deriving DecidableEq, Repr, Inhabited

namespace MarkedVal

/-- Unmarked value `v`. -/
def unmarked (v : Val) : MarkedVal := { mark := none, val := v }

/-- Left-marked value `\boxed{v}^l`. -/
def left (v : Val) : MarkedVal := { mark := some .left, val := v }

/-- Right-marked value `\dashbox{v}^r`. -/
def right (v : Val) : MarkedVal := { mark := some .right, val := v }

/-- Whether a `MarkedVal` has no branch marker (`mark = none`). -/
def isUnmarked (mv : MarkedVal) : Bool :=
  mv.mark.isNone

/-- Project a `MarkedVal` onto branch `m ∈ {l, r}` (`proj_marked` on page 80 of arXiv:2404.02680):
    retains unmarked values and values marked with `m`, dropping values marked with `m.other`. -/
def projMarked (m : JoinSide) (mv : MarkedVal) : Option Val :=
  match mv.mark with
  | none => some mv.val
  | some m' => if m' == m then some mv.val else none

@[simp]
theorem projMarked_unmarked (m : JoinSide) (v : Val) :
    (unmarked v).projMarked m = some v := rfl

@[simp]
theorem projMarked_left_left (v : Val) :
    (left v).projMarked .left = some v := rfl

@[simp]
theorem projMarked_left_right (v : Val) :
    (left v).projMarked .right = none := rfl

@[simp]
theorem projMarked_right_left (v : Val) :
    (right v).projMarked .left = none := rfl

@[simp]
theorem projMarked_right_right (v : Val) :
    (right v).projMarked .right = some v := rfl

theorem projMarked_eq_some_of_isUnmarked {mv : MarkedVal}
    (hu : mv.isUnmarked = Bool.true) (m : JoinSide) :
    mv.projMarked m = some mv.val := by
  cases mv with
  | mk mark val =>
    cases mark with
    | none => rfl
    | some _ => simp [isUnmarked] at hu

end MarkedVal

/-- A region abstraction whose values may carry `.left` or `.right` markers (Section 5.1 & Appendix E.1). -/
structure MarkedRegionAbs where
  absId : AbsId
  regions : List RegionVar := []
  vals : List MarkedVal
  deriving DecidableEq, Repr, Inhabited

namespace MarkedRegionAbs

/-- Lift a standard `RegionAbs` with unmarked values. -/
def unmarked (A : RegionAbs) : MarkedRegionAbs :=
  { absId := A.absId
    regions := A.regions
    vals := A.vals.map MarkedVal.unmarked }

/-- Mark all values in `A` with `.left` (`\boxed{A}^l`). -/
def markLeft (A : RegionAbs) : MarkedRegionAbs :=
  { absId := A.absId
    regions := A.regions
    vals := A.vals.map MarkedVal.left }

/-- Mark all values in `A` with `.right` (`\dashbox{A}^r`). -/
def markRight (A : RegionAbs) : MarkedRegionAbs :=
  { absId := A.absId
    regions := A.regions
    vals := A.vals.map MarkedVal.right }

/-- Whether `A` contains no marked values. -/
def hasNoMarks (A : MarkedRegionAbs) : Bool :=
  A.vals.all MarkedVal.isUnmarked

/-- Project a `MarkedRegionAbs` onto side `m ∈ {l, r}` (`proj_marked` on page 80 of arXiv:2404.02680). -/
def projMarked (m : JoinSide) (A : MarkedRegionAbs) : RegionAbs :=
  { absId := A.absId
    regions := A.regions
    vals := A.vals.filterMap (MarkedVal.projMarked m) }

/-- Convert an unmarked `MarkedRegionAbs` into a standard `RegionAbs`. -/
def toRegionAbs (A : MarkedRegionAbs) : RegionAbs :=
  { absId := A.absId
    regions := A.regions
    vals := A.vals.map MarkedVal.val }

@[simp]
theorem projMarked_absId (m : JoinSide) (A : MarkedRegionAbs) :
    (A.projMarked m).absId = A.absId := rfl

@[simp]
theorem projMarked_regions (m : JoinSide) (A : MarkedRegionAbs) :
    (A.projMarked m).regions = A.regions := rfl

@[simp]
theorem projMarked_canEnd (m : JoinSide) (A : MarkedRegionAbs) :
    (A.projMarked m).canEnd = Bool.true := rfl

@[simp]
theorem projMarked_vals (m : JoinSide) (A : MarkedRegionAbs) :
    (A.projMarked m).vals = A.vals.filterMap (MarkedVal.projMarked m) := rfl

@[simp]
theorem filterMap_projMarked_map_unmarked (m : JoinSide) (vs : List Val) :
    (vs.map MarkedVal.unmarked).filterMap (MarkedVal.projMarked m) = vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [ih]

@[simp]
theorem filterMap_projMarked_left_map_left (vs : List Val) :
    (vs.map MarkedVal.left).filterMap (MarkedVal.projMarked .left) = vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [ih]

@[simp]
theorem filterMap_projMarked_right_map_left (vs : List Val) :
    (vs.map MarkedVal.left).filterMap (MarkedVal.projMarked .right) = [] := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons, List.filterMap_cons, MarkedVal.projMarked_left_right, ih]

@[simp]
theorem filterMap_projMarked_left_map_right (vs : List Val) :
    (vs.map MarkedVal.right).filterMap (MarkedVal.projMarked .left) = [] := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons, List.filterMap_cons, MarkedVal.projMarked_right_left, ih]

@[simp]
theorem filterMap_projMarked_right_map_right (vs : List Val) :
    (vs.map MarkedVal.right).filterMap (MarkedVal.projMarked .right) = vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [ih]

theorem projMarked_unmarked {A : RegionAbs} (hcanEnd : A.canEnd = Bool.true) (m : JoinSide) :
    (unmarked A).projMarked m = A := by
  cases A with
  | mk absId regions canEnd vals =>
    simp only [unmarked, projMarked, RegionAbs.mk.injEq, true_and]
    exact ⟨hcanEnd.symm, filterMap_projMarked_map_unmarked m vals⟩

theorem projMarked_left_markLeft {A : RegionAbs} (hcanEnd : A.canEnd = Bool.true) :
    (markLeft A).projMarked .left = A := by
  cases A with
  | mk absId regions canEnd vals =>
    simp only [markLeft, projMarked, RegionAbs.mk.injEq, true_and]
    exact ⟨hcanEnd.symm, filterMap_projMarked_left_map_left vals⟩

@[simp]
theorem projMarked_right_markLeft (A : RegionAbs) :
    (markLeft A).projMarked .right = { absId := A.absId, regions := A.regions, vals := [] } := by
  simp only [markLeft, projMarked, RegionAbs.mk.injEq, true_and]
  exact filterMap_projMarked_right_map_left A.vals

@[simp]
theorem projMarked_left_markRight (A : RegionAbs) :
    (markRight A).projMarked .left = { absId := A.absId, regions := A.regions, vals := [] } := by
  simp only [markRight, projMarked, RegionAbs.mk.injEq, true_and]
  exact filterMap_projMarked_left_map_right A.vals

theorem projMarked_right_markRight {A : RegionAbs} (hcanEnd : A.canEnd = Bool.true) :
    (markRight A).projMarked .right = A := by
  cases A with
  | mk absId regions canEnd vals =>
    simp only [markRight, projMarked, RegionAbs.mk.injEq, true_and]
    exact ⟨hcanEnd.symm, filterMap_projMarked_right_map_right vals⟩

theorem map_projMarked_left_map_markLeft {As : List RegionAbs}
    (hcanEnd : ∀ A ∈ As, A.canEnd = Bool.true) :
    (As.map markLeft).map (projMarked .left) = As := by
  induction As with
  | nil => rfl
  | cons A As ih =>
    simp [projMarked_left_markLeft (hcanEnd A List.mem_cons_self),
      ih (fun B hB => hcanEnd B (List.mem_cons_of_mem A hB))]

theorem map_projMarked_right_map_markRight {As : List RegionAbs}
    (hcanEnd : ∀ A ∈ As, A.canEnd = Bool.true) :
    (As.map markRight).map (projMarked .right) = As := by
  induction As with
  | nil => rfl
  | cons A As ih =>
    simp [projMarked_right_markRight (hcanEnd A List.mem_cons_self),
      ih (fun B hB => hcanEnd B (List.mem_cons_of_mem A hB))]

@[simp]
theorem map_absId_map_projMarked (m : JoinSide) (As : List MarkedRegionAbs) :
    (As.map (projMarked m)).map RegionAbs.absId = As.map MarkedRegionAbs.absId := by
  induction As with
  | nil => rfl
  | cons A As ih => simp [ih]

@[simp]
theorem map_absId_map_markLeft (As : List RegionAbs) :
    (As.map markLeft).map MarkedRegionAbs.absId = As.map RegionAbs.absId := by
  induction As with
  | nil => rfl
  | cons A As ih => simp [markLeft, ih]

@[simp]
theorem map_absId_map_markRight (As : List RegionAbs) :
    (As.map markRight).map MarkedRegionAbs.absId = As.map RegionAbs.absId := by
  induction As with
  | nil => rfl
  | cons A As ih => simp [markRight, ih]

theorem projMarked_eq_toRegionAbs_of_hasNoMarks {A : MarkedRegionAbs}
    (hu : A.hasNoMarks = Bool.true) (m : JoinSide) :
    A.projMarked m = A.toRegionAbs := by
  simp only [projMarked, toRegionAbs, RegionAbs.mk.injEq, true_and]
  simp only [hasNoMarks, List.all_eq_true] at hu
  revert hu
  generalize A.vals = mvs
  intro hu
  induction mvs with
  | nil => rfl
  | cons mv mvs ih =>
    have hhd := MarkedVal.projMarked_eq_some_of_isUnmarked (hu mv List.mem_cons_self) m
    have htl := ih (fun x hx => hu x (List.mem_cons_of_mem mv hx))
    simp [hhd, htl]

end MarkedRegionAbs

/-- A state whose region abstractions may contain marked values (Section 5 & Appendix E.1).
    Variable and anonymous environment bindings in `env` are always unmarked (markers only appear
    inside region abstractions). -/
structure MarkedState where
  env : Env
  abs : List MarkedRegionAbs := []

namespace MarkedState

/-- Empty marked state. -/
def empty : MarkedState :=
  { env := Iris.Std.PartialMap.empty (M := StateF), abs := [] }

/-- Update environment binding `Ω[id ↦ w]` in a `MarkedState`. -/
def set (Ω : MarkedState) (id : Ident) (w : Val) : MarkedState :=
  { Ω with env := Iris.Std.PartialMap.insert (M := StateF) Ω.env id w }

/-- Append a marked region abstraction `A` to `Ω.abs`. -/
def pushAbs (Ω : MarkedState) (A : MarkedRegionAbs) : MarkedState :=
  { Ω with abs := Ω.abs ++ [A] }

/-- Append a list of marked region abstractions `As` to `Ω.abs`. -/
def pushAbsList (Ω : MarkedState) (As : List MarkedRegionAbs) : MarkedState :=
  { Ω with abs := Ω.abs ++ As }

/-- Look up a marked region abstraction by `absId` in `Ω.abs`. -/
def findAbs? (Ω : MarkedState) (absId : AbsId) : Option MarkedRegionAbs :=
  Ω.abs.find? (fun A => A.absId == absId)

/-- Remove marked region abstraction `absId` from `Ω.abs`. -/
def removeAbs (Ω : MarkedState) (absId : AbsId) : MarkedState :=
  { Ω with abs := Ω.abs.filter (fun A => A.absId != absId) }

/-- Replace the marked value list of region abstraction `absId` with `vals'`. -/
def updateAbsVals (Ω : MarkedState) (absId : AbsId) (vals' : List MarkedVal) : MarkedState :=
  { Ω with abs := Ω.abs.map (fun A => if A.absId == absId then { A with vals := vals' } else A) }

/-- Project a `MarkedState` onto branch `m ∈ {l, r}` (`proj_marked m Ω` on page 80 of arXiv:2404.02680). -/
def projMarked (m : JoinSide) (Ω : MarkedState) : State :=
  { env := Ω.env
    abs := Ω.abs.map (MarkedRegionAbs.projMarked m) }

/-- Whether `Ω` contains no marked values in any of its region abstractions (`no marked value in Ω_c`
    in Theorem 5.1, page 25 & page 85 of arXiv:2404.02680). -/
def hasNoMarks (Ω : MarkedState) : Bool :=
  Ω.abs.all MarkedRegionAbs.hasNoMarks

/-- Convert an unmarked `MarkedState` into a standard `LLBC#` `State`. -/
def toState (Ω : MarkedState) : State :=
  { env := Ω.env
    abs := Ω.abs.map MarkedRegionAbs.toRegionAbs }

@[simp]
theorem projMarked_empty (m : JoinSide) :
    empty.projMarked m = State.empty := rfl

@[simp]
theorem projMarked_set (m : JoinSide) (Ω : MarkedState) (id : Ident) (w : Val) :
    (Ω.set id w).projMarked m = (Ω.projMarked m).set id w := rfl

@[simp]
theorem projMarked_pushAbs (m : JoinSide) (Ω : MarkedState) (A : MarkedRegionAbs) :
    (Ω.pushAbs A).projMarked m = (Ω.projMarked m).pushAbs (A.projMarked m) := by
  simp [projMarked, pushAbs, State.pushAbs]

@[simp]
theorem projMarked_pushAbsList (m : JoinSide) (Ω : MarkedState) (As : List MarkedRegionAbs) :
    (Ω.pushAbsList As).projMarked m =
      (Ω.projMarked m).pushAbsList (As.map (MarkedRegionAbs.projMarked m)) := by
  simp [projMarked, pushAbsList, State.pushAbsList]

theorem findAbs?_projMarked (m : JoinSide) (Ω : MarkedState) (absId : AbsId) :
    (Ω.projMarked m).findAbs? absId = (Ω.findAbs? absId).map (MarkedRegionAbs.projMarked m) := by
  simp only [projMarked, State.findAbs?, findAbs?]
  induction Ω.abs with
  | nil => rfl
  | cons A As ih =>
    simp only [List.map_cons, List.find?_cons, MarkedRegionAbs.projMarked_absId]
    split <;> simp [ih]

theorem projMarked_removeAbs (m : JoinSide) (Ω : MarkedState) (absId : AbsId) :
    (Ω.removeAbs absId).projMarked m = (Ω.projMarked m).removeAbs absId := by
  simp only [projMarked, removeAbs, State.removeAbs, State.mk.injEq, true_and]
  induction Ω.abs with
  | nil => rfl
  | cons A As ih =>
    simp only [List.filter_cons, List.map_cons, MarkedRegionAbs.projMarked_absId]
    by_cases h : (A.absId != absId) = Bool.true <;> simp [h, ih]

theorem projMarked_updateAbsVals (m : JoinSide) (Ω : MarkedState) (absId : AbsId)
    (vals' : List MarkedVal) :
    (Ω.updateAbsVals absId vals').projMarked m =
      (Ω.projMarked m).updateAbsVals absId (vals'.filterMap (MarkedVal.projMarked m)) := by
  simp only [projMarked, updateAbsVals, State.updateAbsVals, State.mk.injEq, true_and]
  induction Ω.abs with
  | nil => rfl
  | cons A As ih =>
    simp only [List.map_cons, MarkedRegionAbs.projMarked_absId, List.cons.injEq]
    refine ⟨?_, ih⟩
    by_cases h : A.absId == absId <;> simp [h, MarkedRegionAbs.projMarked]

/-- When `Ω` has no marked values (`Ω.hasNoMarks = Bool.true`), both left and right projections
    coincide with `Ω.toState`. -/
theorem projMarked_eq_toState_of_hasNoMarks {Ω : MarkedState}
    (hu : Ω.hasNoMarks = Bool.true) (m : JoinSide) :
    Ω.projMarked m = Ω.toState := by
  simp only [projMarked, toState, State.mk.injEq, true_and]
  simp only [hasNoMarks, List.all_eq_true] at hu
  revert hu
  generalize Ω.abs = As
  intro hu
  induction As with
  | nil => rfl
  | cons A As ih =>
    have hhd := MarkedRegionAbs.projMarked_eq_toRegionAbs_of_hasNoMarks (hu A List.mem_cons_self) m
    have htl := ih (fun B hB => hu B (List.mem_cons_of_mem A hB))
    simp [hhd, htl]

end MarkedState

/-! ## 3. Auxiliary Predicates (`SLoansIncl` and `WFJoinHole`, Appendix E.1, page 80) -/

/-- Shared loans inclusion (`sloans_incl Ω Ω'` in Appendix E.1, page 80 of arXiv:2404.02680):
    every shared loan `loan^s ℓ v` in `Ω` has a corresponding shared loan `loan^s ℓ v'` in `Ω'`
    with the same loan identifier `ℓ`, preserving plainness (`v.isPlainVal = true → v'.isPlainVal = true`)
    and value size (`v'.sizeof = v.sizeof`). -/
def SLoansIncl (Ω Ω' : State) : Prop :=
  ∀ (h : Hole) (ℓ : Loan) (v : Val),
    Ω.lookup h = some (.loanShr ℓ v) →
    ∃ (h' : Hole) (v' : Val),
      Ω'.lookup h' = some (.loanShr ℓ v') ∧
      (v.isPlainVal = Bool.true → v'.isPlainVal = Bool.true) ∧
      v'.sizeof = v.sizeof

namespace SLoansIncl

theorem refl (Ω : State) : SLoansIncl Ω Ω :=
  fun h _ v hlook => ⟨h, v, hlook, id, rfl⟩

theorem trans {Ω₀ Ω₁ Ω₂ : State} (h₀₁ : SLoansIncl Ω₀ Ω₁) (h₁₂ : SLoansIncl Ω₁ Ω₂) :
    SLoansIncl Ω₀ Ω₂ := by
  intro h ℓ v hlook
  obtain ⟨h₁, v₁, hlook₁, hplain₁, hsize₁⟩ := h₀₁ h ℓ v hlook
  obtain ⟨h₂, v₂, hlook₂, hplain₂, hsize₂⟩ := h₁₂ h₁ ℓ v₁ hlook₁
  exact ⟨h₂, v₂, hlook₂, fun hp => hplain₂ (hplain₁ hp), hsize₂.trans hsize₁⟩

end SLoansIncl

/-- Whether a value `v` contains `.bot` anywhere inside it (`⊥ ∈ v` on page 80 of arXiv:2404.02680). -/
def Val.containsBot : Val → Bool
  | .bot _ => Bool.true
  | .lit _ | .loanMut _ _ | .borrowShr _ | .borrowRes _ | .sym _ _ | .ignored _ => Bool.false
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.containsBot
  | .pair v₀ v₁ => v₀.containsBot || v₁.containsBot

/-- Well-formedness of a join hole context (`wf_join_hole Ω[.] v` in Appendix E.1, page 80):
    1. Joining operates outside region abstractions (`h.insideAbs = Bool.false`);
    2. If `h` is inside a shared loan (`h.insideSharedValue = Bool.true`), then `v` contains no `⊥`
       (`v.containsBot = Bool.false`). -/
def WFJoinHole (h : Hole) (v : Val) : Prop :=
  h.insideAbs = Bool.false ∧
  (h.insideSharedValue = Bool.true → v.containsBot = Bool.false)

/-! ## 4. Value Join (`JoinVal`, Figures 45 & 47) and Lemma E.1 (`join_values_le`, page 83) -/

/-- Value join judgment `Ω_l, Ω_r, h ⊢ v₀ ⊔ v₁ ⇝ (v₂, As)` (Figures 45 and 47 of arXiv:2404.02680).
    Joins value `v₀` (at hole `h` in left state `Ω_l`) and value `v₁` (at hole `h` in right state `Ω_r`)
    into a joined value `v₂` and a list of marked region abstractions `As : List MarkedRegionAbs`. -/
inductive JoinVal : State → State → Hole → Val → Val → Val → List MarkedRegionAbs → Prop where
  /-- `Join-Same` (Figure 45):
      `⊥, loan^{s,m}, borrow^{s,r,m} ∉ v` implies `Ω₀, Ω₁, Ω[.] ⊢ v ⊔ v ⇝ (v, ∅)`. -/
  | same (Ω_l Ω_r : State) (h : Hole) (v : Val)
      (hplain : v.isPlainVal = Bool.true) :
      JoinVal Ω_l Ω_r h v v v []

  /-- `Join-Symbolic` (Figure 45):
      `⊥, loan^{s,m}, borrow^{s,r,m} ∉ v₀, v₁` and `σ` fresh implies
      `Ω₀, Ω₁, Ω[.] ⊢ v₀ ⊔ v₁ ⇝ (σ : τ, ∅)`. -/
  | symbolic {Ω_l Ω_r : State} (h : Hole) {v₀ v₁ : Val} (σ : SymId) (τ : Ty)
      (hplain₀ : v₀.isPlainVal = Bool.true)
      (hplain₁ : v₁.isPlainVal = Bool.true)
      (hfresh_l : Ω_l.FreshSym σ)
      (hfresh_r : Ω_r.FreshSym σ)
      (hsize₀ : v₀.sizeof = τ.sizeof := by rfl)
      (hsize₁ : v₁.sizeof = τ.sizeof := by rfl) :
      JoinVal Ω_l Ω_r h v₀ v₁ (.sym σ τ) []

  /-- `Join-Bottom-Other` (Figure 45):
      `no outer loan ∈ v`, `⊢ v ≺_{to-abs} As`, and `h` not inside a shared value implies
      `Ω₀, Ω₁, Ω[.] ⊢ ⊥ ⊔ v ⇝ (⊥, As^r)`. -/
  | botLeft {Ω_l Ω_r : State} {h : Hole} (τ : Ty) {v : Val} {As : List RegionAbs}
      (hnotInShr : h.insideSharedValue = Bool.false)
      (hnoOuter : v.hasOuterLoan = Bool.false)
      (htoAbs : ToAbs v As)
      (hfresh_l : ∀ A ∈ As, Ω_l.FreshAbsId A.absId)
      (hfresh_r : ∀ A ∈ As, Ω_r.FreshAbsId A.absId)
      (hsize : v.sizeof = τ.sizeof := by rfl) :
      JoinVal Ω_l Ω_r h (.bot τ) v (.bot τ) (As.map MarkedRegionAbs.markRight)

  /-- `Join-Other-Bottom` (Figure 45):
      `no outer loan ∈ v`, `⊢ v ≺_{to-abs} As`, and `h` not inside a shared value implies
      `Ω₀, Ω₁, Ω[.] ⊢ v ⊔ ⊥ ⇝ (⊥, As^l)`. -/
  | botRight {Ω_l Ω_r : State} {h : Hole} {v : Val} (τ : Ty) {As : List RegionAbs}
      (hnotInShr : h.insideSharedValue = Bool.false)
      (hnoOuter : v.hasOuterLoan = Bool.false)
      (htoAbs : ToAbs v As)
      (hfresh_l : ∀ A ∈ As, Ω_l.FreshAbsId A.absId)
      (hfresh_r : ∀ A ∈ As, Ω_r.FreshAbsId A.absId)
      (hsize : v.sizeof = τ.sizeof := by rfl) :
      JoinVal Ω_l Ω_r h v (.bot τ) (.bot τ) (As.map MarkedRegionAbs.markLeft)

  /-- `Join-MutBorrows` (Figure 45):
      `borrow^r, loan^{s,m}, ⊥ ∉ v₀, v₁`, `v₀ ⊔ v₁ ⇝ (v₂, As)` at `h.step .borrowMut`, and `ℓ₂, A'` fresh
      implies `(borrow^m ℓ₀ v₀) ⊔ (borrow^m ℓ₁ v₁) ⇝ (borrow^m ℓ₂ v₂, As ++ [A' { (borrow^m ℓ₀ _)^l, (borrow^m ℓ₁ _)^r, loan^m ℓ₂ }])`. -/
  | mutBorrows {Ω_l Ω_r Ω'_l₀ Ω'_r₀ : State} {h : Hole} {ℓ₀ ℓ₁ : Loan} (ℓ₂ : Loan)
      {v₀ v₁ v₂ : Val} (τ : Ty) (absId : AbsId) (regions : List RegionVar)
      {As : List MarkedRegionAbs}
      (hcan₀ : v₀.canTakeMutBor = Bool.true)
      (hcan₁ : v₁.canTakeMutBor = Bool.true)
      (hinner : JoinVal Ω_l Ω_r (h.step .borrowMut) v₀ v₁ v₂ As)
      (hupd_l₀ : Ω_l.update (h.step .borrowMut) v₂ = some Ω'_l₀)
      (hupd_r₀ : Ω_r.update (h.step .borrowMut) v₂ = some Ω'_r₀)
      (hfreshLoan_l : (Ω'_l₀.pushAbsList (As.map (MarkedRegionAbs.projMarked .left))).FreshLoan ℓ₂)
      (hfreshLoan_r : (Ω'_r₀.pushAbsList (As.map (MarkedRegionAbs.projMarked .right))).FreshLoan ℓ₂)
      (hfreshAbs_l : (Ω'_l₀.pushAbsList (As.map (MarkedRegionAbs.projMarked .left))).FreshAbsId absId)
      (hfreshAbs_r : (Ω'_r₀.pushAbsList (As.map (MarkedRegionAbs.projMarked .right))).FreshAbsId absId)
      (hsize : v₂.sizeof = τ.sizeof := by rfl) :
      JoinVal Ω_l Ω_r h (.borrowMut ℓ₀ v₀) (.borrowMut ℓ₁ v₁) (.borrowMut ℓ₂ v₂)
        (As ++
          [{ absId := absId
             regions := regions
             vals :=
               [MarkedVal.left (.borrowMut ℓ₀ (.ignored τ)),
                MarkedVal.right (.borrowMut ℓ₁ (.ignored τ)),
                MarkedVal.unmarked (.loanMut ℓ₂ τ)] }])

  /-- `Join-SharedBorrows` (Figure 45):
      `loan^s ℓ₀ v₀ ∈ Ω_l`, `loan^s ℓ₁ v₁ ∈ Ω_r`, `⊥, loan^m, borrow^{s,r,m} ∉ v₀, v₁`, and
      `ℓ₂, σ₀, σ₁, A₀, A₁` fresh implies
      `(borrow^s ℓ₀) ⊔ (borrow^s ℓ₁) ⇝ (borrow^s ℓ₂, A₀^l { borrow^s ℓ₀, loan^s ℓ₂ σ₀ } ∪ A₁^r { borrow^s ℓ₁, loan^s ℓ₂ σ₁ })`. -/
  | sharedBorrows {Ω_l Ω_r : State} {h h_loan₀ h_loan₁ : Hole} {ℓ₀ ℓ₁ : Loan} (ℓ₂ : Loan)
      {v₀ v₁ : Val} (σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty)
      (absId₀ absId₁ : AbsId) (regions₀ regions₁ : List RegionVar)
      (hloan₀ : Ω_l.lookup h_loan₀ = some (.loanShr ℓ₀ v₀))
      (hloan₁ : Ω_r.lookup h_loan₁ = some (.loanShr ℓ₁ v₁))
      (hplain₀ : v₀.isPlainVal = Bool.true)
      (hplain₁ : v₁.isPlainVal = Bool.true)
      (hfreshLoan_l : Ω_l.FreshLoan ℓ₂)
      (hfreshLoan_r : Ω_r.FreshLoan ℓ₂)
      (hfreshSym₀ : Ω_l.FreshSym σ₀)
      (hfreshSym₁ : Ω_r.FreshSym σ₁)
      (hfreshAbs₀_l : Ω_l.FreshAbsId absId₀)
      (hfreshAbs₀_r : Ω_r.FreshAbsId absId₀)
      (hfreshAbs₁_l : Ω_l.FreshAbsId absId₁)
      (hfreshAbs₁_r : Ω_r.FreshAbsId absId₁)
      (hneAbs : absId₀ ≠ absId₁)
      (hsize₀ : v₀.sizeof = τ₀.sizeof := by rfl)
      (hsize₁ : v₁.sizeof = τ₁.sizeof := by rfl) :
      JoinVal Ω_l Ω_r h (.borrowShr ℓ₀) (.borrowShr ℓ₁) (.borrowShr ℓ₂)
        [{ absId := absId₀
           regions := regions₀
           vals := [MarkedVal.left (.borrowShr ℓ₀), MarkedVal.left (.loanShr ℓ₂ (.sym σ₀ τ₀))] },
         { absId := absId₁
           regions := regions₁
           vals := [MarkedVal.right (.borrowShr ℓ₁), MarkedVal.right (.loanShr ℓ₂ (.sym σ₁ τ₁))] }]

  /-- `Join-MutLoans` (Figure 45):
      `ℓ₂, A` fresh implies `(loan^m ℓ₀) ⊔ (loan^m ℓ₁) ⇝ (loan^m ℓ₂, A { borrow^m ℓ₂ _, (loan^m ℓ₀)^l, (loan^m ℓ₁)^r })`. -/
  | mutLoans {Ω_l Ω_r : State} (h : Hole) (ℓ₀ ℓ₁ ℓ₂ : Loan) (τ : Ty)
      (absId : AbsId) (regions : List RegionVar)
      (hfreshLoan_l : Ω_l.FreshLoan ℓ₂)
      (hfreshLoan_r : Ω_r.FreshLoan ℓ₂)
      (hfreshAbs_l : Ω_l.FreshAbsId absId)
      (hfreshAbs_r : Ω_r.FreshAbsId absId) :
      JoinVal Ω_l Ω_r h (.loanMut ℓ₀ τ) (.loanMut ℓ₁ τ) (.loanMut ℓ₂ τ)
        [{ absId := absId
           regions := regions
           vals :=
             [MarkedVal.unmarked (.borrowMut ℓ₂ (.ignored τ)),
              MarkedVal.left (.loanMut ℓ₀ τ),
              MarkedVal.right (.loanMut ℓ₁ τ)] }]

  /-- `Join-SharedLoans` (Figure 45):
      `⊥, loan^m, borrow^{s,r,m} ∉ v₀, v₁` and `ℓ₂, σ, A` fresh implies
      `(loan^s ℓ₀ v₀) ⊔ (loan^s ℓ₁ v₁) ⇝ (loan^s ℓ₂ σ, A { borrow^s ℓ₂, (loan^s ℓ₀ v₀)^l, (loan^s ℓ₁ v₁)^r })`. -/
  | sharedLoans {Ω_l Ω_r : State} (h : Hole) (ℓ₀ ℓ₁ ℓ₂ : Loan) {v₀ v₁ : Val}
      (σ : SymId) (τ : Ty) (absId : AbsId) (regions : List RegionVar)
      (hplain₀ : v₀.isPlainVal = Bool.true)
      (hplain₁ : v₁.isPlainVal = Bool.true)
      (hfreshLoan_l : Ω_l.FreshLoan ℓ₂)
      (hfreshLoan_r : Ω_r.FreshLoan ℓ₂)
      (hfreshSym_l : Ω_l.FreshSym σ)
      (hfreshSym_r : Ω_r.FreshSym σ)
      (hfreshAbs_l : Ω_l.FreshAbsId absId)
      (hfreshAbs_r : Ω_r.FreshAbsId absId)
      (hsize₀ : v₀.sizeof = τ.sizeof := by rfl)
      (hsize₁ : v₁.sizeof = τ.sizeof := by rfl) :
      JoinVal Ω_l Ω_r h (.loanShr ℓ₀ v₀) (.loanShr ℓ₁ v₁) (.loanShr ℓ₂ (.sym σ τ))
        [{ absId := absId
           regions := regions
           vals :=
             [MarkedVal.unmarked (.borrowShr ℓ₂),
              MarkedVal.left (.loanShr ℓ₀ v₀),
              MarkedVal.right (.loanShr ℓ₁ v₁)] }]

  /-- `Join-MutLoan-Other` (Figure 45):
      `no borrows, ⊥ ∈ v`, `⊢ v ≺_{to-abs} As`, and `ℓ₁, A₀, A₁` fresh implies
      `(loan^m ℓ₀) ⊔ v ⇝ (loan^m ℓ₁, A₀^l { borrow^m ℓ₁ _, loan^m ℓ₀ } ∪ A₁^r { borrow^m ℓ₁ _, (∪ As) })`. -/
  | mutLoanLeft {Ω_l Ω_r : State} (h : Hole) (ℓ₀ ℓ₁ : Loan) (τ : Ty) {v : Val}
      {As : List RegionAbs} (absId₀ absId₁ : AbsId) (regions₀ regions₁ : List RegionVar)
      (hnoBorBot : v.hasNoBorrowsOrBot = Bool.true)
      (htoAbs : ToAbs v As)
      (hfreshLoan_l : Ω_l.FreshLoan ℓ₁)
      (hfreshLoan_r : Ω_r.FreshLoan ℓ₁)
      (hfreshAbs₀_l : Ω_l.FreshAbsId absId₀)
      (hfreshAbs₀_r : Ω_r.FreshAbsId absId₀)
      (hfreshAbs₁_l : Ω_l.FreshAbsId absId₁)
      (hfreshAbs₁_r : Ω_r.FreshAbsId absId₁)
      (hneAbs : absId₀ ≠ absId₁)
      (hsize : v.sizeof = τ.sizeof := by rfl) :
      JoinVal Ω_l Ω_r h (.loanMut ℓ₀ τ) v (.loanMut ℓ₁ τ)
        [{ absId := absId₀
           regions := regions₀
           vals := [MarkedVal.left (.borrowMut ℓ₁ (.ignored τ)), MarkedVal.left (.loanMut ℓ₀ τ)] },
         { absId := absId₁
           regions := regions₁
           vals := MarkedVal.right (.borrowMut ℓ₁ (.ignored τ)) ::
             (As.flatMap RegionAbs.vals).map MarkedVal.right }]

  /-- `Join-Other-MutLoan` (Figure 45):
      `no borrows, ⊥ ∈ v`, `⊢ v ≺_{to-abs} As`, and `ℓ₁, A₀, A₁` fresh implies
      `v ⊔ (loan^m ℓ₀) ⇝ (loan^m ℓ₁, A₀^l { borrow^m ℓ₁ _, (∪ As) } ∪ A₁^r { borrow^m ℓ₁ _, loan^m ℓ₀ })`. -/
  | mutLoanRight {Ω_l Ω_r : State} (h : Hole) {v : Val} (ℓ₀ ℓ₁ : Loan) (τ : Ty)
      {As : List RegionAbs} (absId₀ absId₁ : AbsId) (regions₀ regions₁ : List RegionVar)
      (hnoBorBot : v.hasNoBorrowsOrBot = Bool.true)
      (htoAbs : ToAbs v As)
      (hfreshLoan_l : Ω_l.FreshLoan ℓ₁)
      (hfreshLoan_r : Ω_r.FreshLoan ℓ₁)
      (hfreshAbs₀_l : Ω_l.FreshAbsId absId₀)
      (hfreshAbs₀_r : Ω_r.FreshAbsId absId₀)
      (hfreshAbs₁_l : Ω_l.FreshAbsId absId₁)
      (hfreshAbs₁_r : Ω_r.FreshAbsId absId₁)
      (hneAbs : absId₀ ≠ absId₁)
      (hsize : v.sizeof = τ.sizeof := by rfl) :
      JoinVal Ω_l Ω_r h v (.loanMut ℓ₀ τ) (.loanMut ℓ₁ τ)
        [{ absId := absId₀
           regions := regions₀
           vals := MarkedVal.left (.borrowMut ℓ₁ (.ignored τ)) ::
             (As.flatMap RegionAbs.vals).map MarkedVal.left },
         { absId := absId₁
           regions := regions₁
           vals := [MarkedVal.right (.borrowMut ℓ₁ (.ignored τ)), MarkedVal.right (.loanMut ℓ₀ τ)] }]

  /-- `Join-SharedLoan-Other` (Figure 45):
      `ℓ'` fresh on the right and `(loan^s ℓ v₀) ⊔ (loan^s ℓ' v₁) ⇝ (v₂, As)` in `Ω_l, Ω_r[loan^s ℓ' v₁]`
      implies `(loan^s ℓ v₀) ⊔ v₁ ⇝ (v₂, As)`. -/
  | sharedLoanLeft {Ω_l Ω_r Ω_r₀ : State} {h : Hole} (ℓ ℓ' : Loan)
      {v₀ v₁ v₂ : Val} {As : List MarkedRegionAbs}
      (hcan₀ : v₀.canTakeImmBor = Bool.true)
      (hcan₁ : v₁.canTakeImmBor = Bool.true)
      (hfreshLoan_r : Ω_r.FreshLoan ℓ')
      (hupd_r_init : Ω_r.update h (.loanShr ℓ' v₁) = some Ω_r₀)
      (hinner : JoinVal Ω_l Ω_r₀ h (.loanShr ℓ v₀) (.loanShr ℓ' v₁) v₂ As) :
      JoinVal Ω_l Ω_r h (.loanShr ℓ v₀) v₁ v₂ As

  /-- `Join-Other-SharedLoan` (Figure 45):
      `ℓ'` fresh on the left and `(loan^s ℓ' v₀) ⊔ (loan^s ℓ v₁) ⇝ (v₂, As)` in `Ω_l[loan^s ℓ' v₀], Ω_r`
      implies `v₀ ⊔ (loan^s ℓ v₁) ⇝ (v₂, As)`. -/
  | sharedLoanRight {Ω_l Ω_r Ω_l₀ : State} {h : Hole} (ℓ ℓ' : Loan)
      {v₀ v₁ v₂ : Val} {As : List MarkedRegionAbs}
      (hcan₀ : v₀.canTakeImmBor = Bool.true)
      (hcan₁ : v₁.canTakeImmBor = Bool.true)
      (hfreshLoan_l : Ω_l.FreshLoan ℓ')
      (hupd_l_init : Ω_l.update h (.loanShr ℓ' v₀) = some Ω_l₀)
      (hinner : JoinVal Ω_l₀ Ω_r h (.loanShr ℓ' v₀) (.loanShr ℓ v₁) v₂ As) :
      JoinVal Ω_l Ω_r h v₀ (.loanShr ℓ v₁) v₂ As

  /-- `Join-Tuple` (Figure 45):
      Joins `(v₀, w₀)` and `(v₁, w₁)` by first joining `v₀ ⊔ v₁ ⇝ (v₂, As₀)` at `h.step .fst`
      and then joining `w₀ ⊔ w₁ ⇝ (w₂, As₁)` at `h.step .snd` in the resulting states. -/
  | pair {Ω_l Ω_r Ω'_l₀ Ω'_r₀ : State} {h : Hole} {v₀ v₁ v₂ w₀ w₁ w₂ : Val}
      {As₀ As₁ : List MarkedRegionAbs}
      (hfst : JoinVal Ω_l Ω_r (h.step .fst) v₀ v₁ v₂ As₀)
      (hupd_l₀ : Ω_l.update (h.step .fst) v₂ = some Ω'_l₀)
      (hupd_r₀ : Ω_r.update (h.step .fst) v₂ = some Ω'_r₀)
      (hsnd : JoinVal
        (Ω'_l₀.pushAbsList (As₀.map (MarkedRegionAbs.projMarked .left)))
        (Ω'_r₀.pushAbsList (As₀.map (MarkedRegionAbs.projMarked .right)))
        (h.step .snd) w₀ w₁ w₂ As₁) :
      JoinVal Ω_l Ω_r h (.pair v₀ w₀) (.pair v₁ w₁) (.pair v₂ w₂) (As₀ ++ As₁)

  /-- `Join-Sum` (`Left` case, Figure 45):
      `v₀ ⊔ v₁ ⇝ (v₂, As)` at `h.step .left` implies `(Left v₀) ⊔ (Left v₁) ⇝ (Left v₂, As)`. -/
  | sumLeft {Ω_l Ω_r : State} {h : Hole} {v₀ v₁ v₂ : Val} (τ₁ : Ty)
      {As : List MarkedRegionAbs}
      (hinner : JoinVal Ω_l Ω_r (h.step .left) v₀ v₁ v₂ As) :
      JoinVal Ω_l Ω_r h (.left v₀ τ₁) (.left v₁ τ₁) (.left v₂ τ₁) As

  /-- `Join-Sum` (`Right` case, Figure 45):
      `v₀ ⊔ v₁ ⇝ (v₂, As)` at `h.step .right` implies `(Right v₀) ⊔ (Right v₁) ⇝ (Right v₂, As)`. -/
  | sumRight {Ω_l Ω_r : State} {h : Hole} {v₀ v₁ v₂ : Val} (τ₀ : Ty)
      {As : List MarkedRegionAbs}
      (hinner : JoinVal Ω_l Ω_r (h.step .right) v₀ v₁ v₂ As) :
      JoinVal Ω_l Ω_r h (.right v₀ τ₀) (.right v₁ τ₀) (.right v₂ τ₀) As

  /-- `Join-Same-MutBorrow` (Figure 47):
      `borrow^r, loan^{s,m}, ⊥ ∉ v₀, v₁` and `v₀ ⊔ v₁ ⇝ (v₂, As)` at `h.step .borrowMut` implies
      `(borrow^m ℓ v₀) ⊔ (borrow^m ℓ v₁) ⇝ (borrow^m ℓ v₂, As)`. -/
  | sameMutBorrow {Ω_l Ω_r : State} {h : Hole} (ℓ : Loan) {v₀ v₁ v₂ : Val}
      {As : List MarkedRegionAbs}
      (hcan₀ : v₀.canTakeMutBor = Bool.true)
      (hcan₁ : v₁.canTakeMutBor = Bool.true)
      (hinner : JoinVal Ω_l Ω_r (h.step .borrowMut) v₀ v₁ v₂ As) :
      JoinVal Ω_l Ω_r h (.borrowMut ℓ v₀) (.borrowMut ℓ v₁) (.borrowMut ℓ v₂) As

  /-- `Join-Same-SharedLoan` (Figure 47):
      `borrow^r, loan^m, ⊥ ∉ v₀, v₁` and `v₀ ⊔ v₁ ⇝ (v₂, As)` at `h.step .loanShr` implies
      `(loan^s ℓ v₀) ⊔ (loan^s ℓ v₁) ⇝ (loan^s ℓ v₂, As)`. -/
  | sameSharedLoan {Ω_l Ω_r : State} {h : Hole} (ℓ : Loan) {v₀ v₁ v₂ : Val}
      {As : List MarkedRegionAbs}
      (hcan₀ : v₀.canTakeImmBor = Bool.true)
      (hcan₁ : v₁.canTakeImmBor = Bool.true)
      (hinner : JoinVal Ω_l Ω_r (h.step .loanShr) v₀ v₁ v₂ As) :
      JoinVal Ω_l Ω_r h (.loanShr ℓ v₀) (.loanShr ℓ v₁) (.loanShr ℓ v₂) As

  /-- `Join-MutBorrows-Precise` (Figure 47):
      Two-step reborrow of mutable borrows producing `A₀` and `A₁` so that merging `A₀` and `A₁`
      cancels the intermediate loans `ℓ₂, ℓ₃`. -/
  | mutBorrowsPrecise {Ω_l Ω_r Ω'_l₀ Ω'_r₀ : State} {h : Hole} {ℓ₀ ℓ₁ : Loan} (ℓ₂ ℓ₃ ℓ₄ : Loan)
      {v₀ v₁ v₂ : Val} (τ : Ty) (absId₀ absId₁ : AbsId) (regions₀ regions₁ : List RegionVar)
      {As : List MarkedRegionAbs}
      (hcan₀ : v₀.canTakeMutBor = Bool.true)
      (hcan₁ : v₁.canTakeMutBor = Bool.true)
      (hinner : JoinVal Ω_l Ω_r (h.step .borrowMut) v₀ v₁ v₂ As)
      (hupd_l₀ : Ω_l.update (h.step .borrowMut) v₂ = some Ω'_l₀)
      (hupd_r₀ : Ω_r.update (h.step .borrowMut) v₂ = some Ω'_r₀)
      (hfreshLoan₂_l : (Ω'_l₀.pushAbsList (As.map (MarkedRegionAbs.projMarked .left))).FreshLoan ℓ₂)
      (hfreshLoan₃_r : (Ω'_r₀.pushAbsList (As.map (MarkedRegionAbs.projMarked .right))).FreshLoan ℓ₃)
      (hfreshLoan₄_l : (Ω'_l₀.pushAbsList (As.map (MarkedRegionAbs.projMarked .left))).FreshLoan ℓ₄)
      (hfreshLoan₄_r : (Ω'_r₀.pushAbsList (As.map (MarkedRegionAbs.projMarked .right))).FreshLoan ℓ₄)
      (hneLoan_l : ℓ₂ ≠ ℓ₄)
      (hneLoan_r : ℓ₃ ≠ ℓ₄)
      (hfreshAbs₀_l : (Ω'_l₀.pushAbsList (As.map (MarkedRegionAbs.projMarked .left))).FreshAbsId absId₀)
      (hfreshAbs₀_r : (Ω'_r₀.pushAbsList (As.map (MarkedRegionAbs.projMarked .right))).FreshAbsId absId₀)
      (hfreshAbs₁_l : (Ω'_l₀.pushAbsList (As.map (MarkedRegionAbs.projMarked .left))).FreshAbsId absId₁)
      (hfreshAbs₁_r : (Ω'_r₀.pushAbsList (As.map (MarkedRegionAbs.projMarked .right))).FreshAbsId absId₁)
      (hneAbs : absId₀ ≠ absId₁)
      (hsize : v₂.sizeof = τ.sizeof := by rfl) :
      JoinVal Ω_l Ω_r h (.borrowMut ℓ₀ v₀) (.borrowMut ℓ₁ v₁) (.borrowMut ℓ₄ v₂)
        (As ++
          [{ absId := absId₀
             regions := regions₀
             vals :=
               [MarkedVal.left (.borrowMut ℓ₀ (.ignored τ)),
                MarkedVal.right (.borrowMut ℓ₁ (.ignored τ)),
                MarkedVal.left (.loanMut ℓ₂ τ),
                MarkedVal.right (.loanMut ℓ₃ τ)] },
           { absId := absId₁
             regions := regions₁
             vals :=
               [MarkedVal.left (.borrowMut ℓ₂ (.ignored τ)),
                MarkedVal.right (.borrowMut ℓ₃ (.ignored τ)),
                MarkedVal.unmarked (.loanMut ℓ₄ τ)] }])

  /-- `Join-SharedBorrows-Precise` (Figure 47):
      Precise join of shared borrows producing `A₀` and `A₁` so that merging `A₀` and `A₁`
      and collapsing duplicate shared borrows leaves an abstraction with no marked values. -/
  | sharedBorrowsPrecise {Ω_l Ω_r : State} {h h_loan₀_l h_loan₁_l h_loan₀_r h_loan₁_r : Hole}
      {ℓ₀ ℓ₁ : Loan} (ℓ₂ : Loan) {v₀_l v₁_l v₀_r v₁_r : Val} (σ : SymId) (τ : Ty)
      (absId₀ absId₁ : AbsId) (regions₀ regions₁ : List RegionVar)
      (hloan₀_l : Ω_l.lookup h_loan₀_l = some (.loanShr ℓ₀ v₀_l))
      (hloan₁_l : Ω_l.lookup h_loan₁_l = some (.loanShr ℓ₁ v₁_l))
      (hloan₀_r : Ω_r.lookup h_loan₀_r = some (.loanShr ℓ₀ v₀_r))
      (hloan₁_r : Ω_r.lookup h_loan₁_r = some (.loanShr ℓ₁ v₁_r))
      (hplain₀ : v₀_l.isPlainVal = Bool.true)
      (hplain₁ : v₁_r.isPlainVal = Bool.true)
      (hfreshLoan_l : Ω_l.FreshLoan ℓ₂)
      (hfreshLoan_r : Ω_r.FreshLoan ℓ₂)
      (hfreshSym_l : Ω_l.FreshSym σ)
      (hfreshSym_r : Ω_r.FreshSym σ)
      (hfreshAbs₀_l : Ω_l.FreshAbsId absId₀)
      (hfreshAbs₀_r : Ω_r.FreshAbsId absId₀)
      (hfreshAbs₁_l : Ω_l.FreshAbsId absId₁)
      (hfreshAbs₁_r : Ω_r.FreshAbsId absId₁)
      (hneAbs : absId₀ ≠ absId₁)
      (hsize₀ : v₀_l.sizeof = τ.sizeof := by rfl)
      (hsize₁ : v₁_r.sizeof = τ.sizeof := by rfl) :
      JoinVal Ω_l Ω_r h (.borrowShr ℓ₀) (.borrowShr ℓ₁) (.borrowShr ℓ₂)
        [{ absId := absId₀
           regions := regions₀
           vals :=
             [MarkedVal.left (.borrowShr ℓ₀),
              MarkedVal.right (.borrowShr ℓ₁),
              MarkedVal.unmarked (.loanShr ℓ₂ (.sym σ τ))] },
         { absId := absId₁
           regions := regions₁
           vals :=
             [MarkedVal.right (.borrowShr ℓ₀),
              MarkedVal.left (.borrowShr ℓ₁)] }]

/-! ### Helper Lemmas for Lemma E.1 (`JoinVal.preserves_rel`) -/

private theorem State.FreshAbsId.of_update {Ω Ω' : State} {h : Hole} {w : Val} {absId : AbsId}
    (hnotAbs : h.insideAbs = Bool.false) (hupd : Ω.update h w = some Ω')
    (hfresh : Ω.FreshAbsId absId) :
    Ω'.FreshAbsId absId := by
  have habs := State.update_abs_eq_of_not_insideAbs hnotAbs hupd
  rintro ⟨A, hA, hEq⟩
  rw [habs] at hA
  exact hfresh ⟨A, hA, hEq⟩

private theorem State.exists_root_containsLoan_of_lookup {Ω : State} {h : Hole} {u : Val} {ℓ : Loan}
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω.lookup h = some u)
    (hcon : u.containsLoan ℓ = Bool.true) :
    ∃ id v_root, Ω id = some v_root ∧ v_root.containsLoan ℓ = Bool.true := by
  induction h generalizing u with
  | id i => exact ⟨i, u, hlook, hcon⟩
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [State.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook
      exact ih hnotAbs hmatch (by simp [Val.containsLoan, hcon])
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook
      exact ih hnotAbs hmatch (by simp [Val.containsLoan, hcon])
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook
      exact ih hnotAbs hmatch (by simp [Val.containsLoan, hcon])
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook
      exact ih hnotAbs hmatch (by simp [Val.containsLoan, hcon])
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook
      exact ih hnotAbs hmatch (by simp [Val.containsLoan, hcon])
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook
      exact ih hnotAbs hmatch (by simp [Val.containsLoan, hcon])

private theorem State.not_containsLoan_of_lookup {Ω : State} {h : Hole} {u : Val} {ℓ : Loan}
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω.lookup h = some u)
    (hfresh : Ω.FreshLoan ℓ) :
    u.containsLoan ℓ = Bool.false := by
  cases hcon : u.containsLoan ℓ with
  | false => rfl
  | true =>
    obtain ⟨id, v_root, hroot, hcon_root⟩ :=
      State.exists_root_containsLoan_of_lookup hnotAbs hlook hcon
    exact False.elim (hfresh (Or.inl ⟨id, v_root, hroot, hcon_root⟩))

private theorem State.FreshLoan.of_update_val {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
    (hnotAbs : h.insideAbs = Bool.false)
    (hupd : Ω.update h w = some Ω')
    (hfresh : Ω.FreshLoan ℓ)
    (hw : w.containsLoan ℓ = Bool.false) :
    Ω'.FreshLoan ℓ := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    rintro (⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
    · simp only [State.set_apply] at hlook
      split at hlook
      · cases hlook
        rw [hw] at hcon
        contradiction
      · exact hfresh (Or.inl ⟨id, v, hlook, hcon⟩)
    · exact hfresh (Or.inr ⟨A, hA, hcon⟩)
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [State.update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hmatch
      have hpair := State.not_containsLoan_of_lookup hnotAbs hmatch hfresh
      simp only [Val.containsLoan, Bool.or_eq_false_iff] at hpair
      exact ih hnotAbs hupd (by simp [Val.containsLoan, hw, hpair.2])
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hmatch
      have hpair := State.not_containsLoan_of_lookup hnotAbs hmatch hfresh
      simp only [Val.containsLoan, Bool.or_eq_false_iff] at hpair
      exact ih hnotAbs hupd (by simp [Val.containsLoan, hpair.1, hw])
    · split at hupd <;> try contradiction
      exact ih hnotAbs hupd (by simp [Val.containsLoan, hw])
    · split at hupd <;> try contradiction
      exact ih hnotAbs hupd (by simp [Val.containsLoan, hw])
    · split at hupd <;> try contradiction
      rename_i ℓ' v₀ hmatch
      have hbor := State.not_containsLoan_of_lookup hnotAbs hmatch hfresh
      simp only [Val.containsLoan, Bool.or_eq_false_iff] at hbor
      exact ih hnotAbs hupd (by simp [Val.containsLoan, hbor.1, hw])
    · split at hupd <;> try contradiction
      rename_i ℓ' v₀ hmatch
      have hloan := State.not_containsLoan_of_lookup hnotAbs hmatch hfresh
      simp only [Val.containsLoan, Bool.or_eq_false_iff] at hloan
      exact ih hnotAbs hupd (by simp [Val.containsLoan, hloan.1, hw])

private theorem Val.lookup_borrowShr_prepend_eq_none (ℓ : Loan) (δ : ValStep) (vh : ValHole) :
    (Val.borrowShr ℓ).lookup (Hole.ValHole.prepend δ vh) = none := by
  induction vh with
  | here => cases δ <;> rfl
  | step vh δ' ih => cases δ' <;> simp [Hole.ValHole.prepend, Val.lookup, ih]

private theorem Val.update_loanShr_prepend {ℓ : Loan} {v w u : Val} {δ : ValStep} {vh : ValHole}
    (hupd : (Val.loanShr ℓ v).update (Hole.ValHole.prepend δ vh) w = some u) :
    ∃ v', u = .loanShr ℓ v' := by
  induction vh generalizing w u with
  | here =>
    cases δ <;> simp [Hole.ValHole.prepend, Val.update, Val.lookup] at hupd
    exact ⟨w, hupd.symm⟩
  | step vh δ' ih =>
    cases δ' <;> simp only [Hole.ValHole.prepend, Val.update] at hupd <;>
      split at hupd <;> try contradiction
    all_goals exact ih hupd

private theorem State.lookup_loanShr_of_update_borrowShr {Ω Ω' : State} {h h_loan : Hole}
    {ℓ₀ ℓ₂ ℓ₁ : Loan} {v : Val}
    (hbor : Ω.lookup h = some (.borrowShr ℓ₀))
    (hupd : Ω.update h (.borrowShr ℓ₂) = some Ω')
    (hloan : Ω.lookup h_loan = some (.loanShr ℓ₁ v)) :
    ∃ v', Ω'.lookup h_loan = some (.loanShr ℓ₁ v') := by
  have hnot_pref : ¬ h.IsPrefixOf h_loan := by
    intro hp
    obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    have hlook_eq := State.lookup_append hbor vh
    rw [hloan] at hlook_eq
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hlook_eq
    · rw [Val.lookup_borrowShr_prepend_eq_none] at hlook_eq
      contradiction
  by_cases hpref : h_loan.IsPrefixOf h
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hpref
    obtain ⟨u', hval_upd, hstate_upd⟩ := State.update_append_inv hloan vh hupd
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · exact False.elim (hnot_pref (Hole.isPrefixOf_refl _))
    · obtain ⟨v', rfl⟩ := Val.update_loanShr_prepend hval_upd
      exact ⟨v', State.lookup_of_update hstate_upd⟩
  · have hdisj : h.Disjoint h_loan := ⟨hnot_pref, hpref⟩
    exact ⟨v, (State.lookup_of_update_disjoint hdisj hupd).trans hloan⟩

/-- **Lemma E.1 (`JoinVal.preserves_rel` / `join_values_le`, Appendix E.2, page 83 of arXiv:2404.02680)**:
    If `h.insideAbs = Bool.false`, `Ω_l.lookup h = some v₀`, `Ω_r.lookup h = some v₁`,
    and `JoinVal Ω_l Ω_r h v₀ v₁ v₂ As`, then for the updated states
    `Ω_l.update h v₂ = some Ω'_l` and `Ω_r.update h v₂ = some Ω'_r`, we have:
    - `StateRel Ω_l (Ω'_l.pushAbsList (As.map (MarkedRegionAbs.projMarked .left)))`
    - `StateRel Ω_r (Ω'_r.pushAbsList (As.map (MarkedRegionAbs.projMarked .right)))`. -/
theorem JoinVal.preserves_rel {Ω_l Ω_r Ω'_l Ω'_r : State} {h : Hole}
    {v₀ v₁ v₂ : Val} {As : List MarkedRegionAbs}
    (hjoin : JoinVal Ω_l Ω_r h v₀ v₁ v₂ As)
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook_l : Ω_l.lookup h = some v₀)
    (hlook_r : Ω_r.lookup h = some v₁)
    (hupd_l : Ω_l.update h v₂ = some Ω'_l)
    (hupd_r : Ω_r.update h v₂ = some Ω'_r) :
    StateRel Ω_l (Ω'_l.pushAbsList (As.map (MarkedRegionAbs.projMarked .left))) ∧
    StateRel Ω_r (Ω'_r.pushAbsList (As.map (MarkedRegionAbs.projMarked .right))) := by
  induction hjoin generalizing Ω'_l Ω'_r with
  | same Ω_l Ω_r h v _ =>
    have hEq_l : Ω'_l = Ω_l := by
      have hself := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_l
      rw [hself] at hupd_l
      exact Option.some.inj hupd_l.symm
    have hEq_r : Ω'_r = Ω_r := by
      have hself := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_r
      rw [hself] at hupd_r
      exact Option.some.inj hupd_r.symm
    subst hEq_l; subst hEq_r
    simp only [List.map_nil, State.pushAbsList_nil]
    exact ⟨StateRel.refl _, StateRel.refl _⟩

  | symbolic h σ τ hplain₀ hplain₁ hfresh_l hfresh_r hsize₀ hsize₁ =>
    simp only [List.map_nil, State.pushAbsList_nil]
    exact ⟨StateRel.toSymbolic hlook_l hplain₀ hfresh_l hupd_l hsize₀,
           StateRel.toSymbolic hlook_r hplain₁ hfresh_r hupd_r hsize₁⟩

  | @botLeft Ω_l Ω_r h τ v As hnotInShr hnoOuter htoAbs hfresh_l hfresh_r hsize =>
    have hEq_l : Ω'_l = Ω_l := by
      have hself := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_l
      rw [hself] at hupd_l
      exact Option.some.inj hupd_l.symm
    subst hEq_l
    rw [MarkedRegionAbs.map_projMarked_right_map_markRight htoAbs.canEnd_eq_true]
    refine ⟨?_, StateRel.le_moveValue_toAbs hlook_r hnoOuter hnotInShr hnotAbs hupd_r htoAbs hfresh_r hsize⟩
    apply StateRel.le_intro_empty_absList
    · intro A hA
      simp only [List.mem_map] at hA
      rcases hA with ⟨A₀, ⟨B, _, rfl⟩, rfl⟩
      exact ⟨by simp, rfl⟩
    · rw [MarkedRegionAbs.map_absId_map_projMarked, MarkedRegionAbs.map_absId_map_markRight]
      exact htoAbs.nodup_absId
    · intro A hA
      simp only [List.mem_map] at hA
      rcases hA with ⟨A₀, ⟨B, hB, rfl⟩, rfl⟩
      exact hfresh_l B hB

  | @botRight Ω_l Ω_r h v τ As hnotInShr hnoOuter htoAbs hfresh_l hfresh_r hsize =>
    have hEq_r : Ω'_r = Ω_r := by
      have hself := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_r
      rw [hself] at hupd_r
      exact Option.some.inj hupd_r.symm
    subst hEq_r
    rw [MarkedRegionAbs.map_projMarked_left_map_markLeft htoAbs.canEnd_eq_true]
    refine ⟨StateRel.le_moveValue_toAbs hlook_l hnoOuter hnotInShr hnotAbs hupd_l htoAbs hfresh_l hsize, ?_⟩
    apply StateRel.le_intro_empty_absList
    · intro A hA
      simp only [List.mem_map] at hA
      rcases hA with ⟨A₀, ⟨B, _, rfl⟩, rfl⟩
      exact ⟨by simp, rfl⟩
    · rw [MarkedRegionAbs.map_absId_map_projMarked, MarkedRegionAbs.map_absId_map_markLeft]
      exact htoAbs.nodup_absId
    · intro A hA
      simp only [List.mem_map] at hA
      rcases hA with ⟨A₀, ⟨B, hB, rfl⟩, rfl⟩
      exact hfresh_r B hB

  | @mutBorrows Ω_l Ω_r Ω'_l₀ Ω'_r₀ h ℓ₀ ℓ₁ ℓ₂ v₀ v₁ v₂ τ absId regions As
      _ _ _ hupd_l₀ hupd_r₀ hfreshLoan_l hfreshLoan_r hfreshAbs_l hfreshAbs_r hsize ih =>
    have hlook_step_l : Ω_l.lookup (h.step .borrowMut) = some v₀ := by simp [State.lookup, hlook_l]
    have hlook_step_r : Ω_r.lookup (h.step .borrowMut) = some v₁ := by simp [State.lookup, hlook_r]
    obtain ⟨ih_l, ih_r⟩ := ih hnotAbs hlook_step_l hlook_step_r hupd_l₀ hupd_r₀
    have hupd_l₀_eq : Ω_l.update h (.borrowMut ℓ₀ v₂) = some Ω'_l₀ := by
      simpa [State.update, hlook_l] using hupd_l₀
    have hupd_r₀_eq : Ω_r.update h (.borrowMut ℓ₁ v₂) = some Ω'_r₀ := by
      simpa [State.update, hlook_r] using hupd_r₀
    let As_l := As.map (MarkedRegionAbs.projMarked .left)
    let As_r := As.map (MarkedRegionAbs.projMarked .right)
    let Ω_l₁ := Ω'_l₀.pushAbsList As_l
    let Ω_r₁ := Ω'_r₀.pushAbsList As_r
    have hlook_l₁ : Ω_l₁.lookup h = some (.borrowMut ℓ₀ v₂) := by
      rw [State.lookup_pushAbsList_of_not_insideAbs hnotAbs, State.lookup_of_update hupd_l₀_eq]
    have hlook_r₁ : Ω_r₁.lookup h = some (.borrowMut ℓ₁ v₂) := by
      rw [State.lookup_pushAbsList_of_not_insideAbs hnotAbs, State.lookup_of_update hupd_r₀_eq]
    have hupd_l₁ : Ω_l₁.update h (.borrowMut ℓ₂ v₂) = some (Ω'_l.pushAbsList As_l) := by
      apply State.update_pushAbsList_of_not_insideAbs hnotAbs _ As_l
      rw [State.update_idem hupd_l₀_eq]
      exact hupd_l
    have hupd_r₁ : Ω_r₁.update h (.borrowMut ℓ₂ v₂) = some (Ω'_r.pushAbsList As_r) := by
      apply State.update_pushAbsList_of_not_insideAbs hnotAbs _ As_r
      rw [State.update_idem hupd_r₀_eq]
      exact hupd_r
    obtain ⟨u_l, hfreshAnon_l⟩ := (Ω'_l.pushAbsList As_l).exists_fresh_unnamed
    obtain ⟨u_r, hfreshAnon_r⟩ := (Ω'_r.pushAbsList As_r).exists_fresh_unnamed
    have hfreshAbs_l' : (Ω'_l.pushAbsList As_l).FreshAbsId absId :=
      State.FreshAbsId.of_update hnotAbs hupd_l₁ hfreshAbs_l
    have hfreshAbs_r' : (Ω'_r.pushAbsList As_r).FreshAbsId absId :=
      State.FreshAbsId.of_update hnotAbs hupd_r₁ hfreshAbs_r
    have hreb_l := StateRel.le_reborrow_mutBorrow_abs (regions := regions)
      hlook_l₁ hfreshLoan_l hupd_l₁ hfreshAnon_l hfreshAbs_l' hsize
    have hreb_r := StateRel.le_reborrow_mutBorrow_abs (regions := regions)
      hlook_r₁ hfreshLoan_r hupd_r₁ hfreshAnon_r hfreshAbs_r' hsize
    simp only [List.map_append, List.map_cons, List.map_nil, State.pushAbsList_append,
      State.pushAbsList_singleton, MarkedRegionAbs.projMarked, List.filterMap_cons,
      List.filterMap_nil, MarkedVal.projMarked_left_left, MarkedVal.projMarked_right_left,
      MarkedVal.projMarked_left_right, MarkedVal.projMarked_right_right,
      MarkedVal.projMarked_unmarked]
    exact ⟨StateRel.trans ih_l hreb_l, StateRel.trans ih_r hreb_r⟩

  | @sharedBorrows Ω_l Ω_r h h_loan₀ h_loan₁ ℓ₀ ℓ₁ ℓ₂ v₀ v₁ σ₀ σ₁ τ₀ τ₁
      absId₀ absId₁ regions₀ regions₁
      hloan₀ hloan₁ hplain₀ hplain₁ hfreshLoan_l hfreshLoan_r hfreshSym₀ hfreshSym₁
      hfreshAbs₀_l hfreshAbs₀_r hfreshAbs₁_l hfreshAbs₁_r hneAbs hsize₀ hsize₁ =>
    simp only [List.map_cons, List.map_nil, State.pushAbsList_cons, State.pushAbsList_nil,
      MarkedRegionAbs.projMarked, List.filterMap_cons, List.filterMap_nil,
      MarkedVal.projMarked_left_left, MarkedVal.projMarked_right_left,
      MarkedVal.projMarked_left_right, MarkedVal.projMarked_right_right]
    -- Left side: reborrowSharedBorrow for absId₀, then le_intro_empty_abs for absId₁
    have hstep_l₁ := StateRel.reborrowSharedBorrow (absId := absId₀) (regions := regions₀)
      hloan₀ hplain₀ hlook_l hfreshLoan_l hfreshSym₀ hfreshAbs₀_l hupd_l hsize₀
    have hfreshAbs₁_l' :
        (Ω'_l.pushAbs { absId := absId₀, regions := regions₀, vals := [.borrowShr ℓ₀, .loanShr ℓ₂ (.sym σ₀ τ₀)] }).FreshAbsId absId₁ :=
      State.FreshAbsId.pushAbs (State.FreshAbsId.of_update hnotAbs hupd_l hfreshAbs₁_l) hneAbs
    have hstep_l₂ := StateRel.le_intro_empty_abs (regions := regions₁) hfreshAbs₁_l'
    -- Right side: le_intro_empty_abs for absId₀ on Ω_r, then reborrowSharedBorrow for absId₁
    let A₀_empty : RegionAbs := { absId := absId₀, regions := regions₀, vals := [] }
    have hstep_r₁ : StateRel Ω_r (Ω_r.pushAbs A₀_empty) :=
      StateRel.le_intro_empty_abs hfreshAbs₀_r
    have hloan₁' : (Ω_r.pushAbs A₀_empty).lookup h_loan₁ = some (.loanShr ℓ₁ v₁) :=
      State.lookup_pushAbs_of_lookup hloan₁ A₀_empty
    have hlook_r' : (Ω_r.pushAbs A₀_empty).lookup h = some (.borrowShr ℓ₁) :=
      (State.lookup_pushAbs_of_not_insideAbs hnotAbs A₀_empty).trans hlook_r
    have hupd_r' : (Ω_r.pushAbs A₀_empty).update h (.borrowShr ℓ₂) = some (Ω'_r.pushAbs A₀_empty) :=
      State.update_pushAbs_of_not_insideAbs hnotAbs hupd_r A₀_empty
    have hfreshLoan_r' : (Ω_r.pushAbs A₀_empty).FreshLoan ℓ₂ := by
      rintro (⟨id, v, hlook, hcon⟩ | ⟨B, hB, hcon⟩)
      · exact hfreshLoan_r (Or.inl ⟨id, v, hlook, hcon⟩)
      · simp only [State.pushAbs_abs, List.mem_append, List.mem_singleton] at hB
        rcases hB with hB | rfl
        · exact hfreshLoan_r (Or.inr ⟨B, hB, hcon⟩)
        · simp [A₀_empty, RegionAbs.containsLoan] at hcon
    have hfreshSym₁' : (Ω_r.pushAbs A₀_empty).FreshSym σ₁ := by
      rintro (⟨id, v, hlook, hcon⟩ | ⟨B, hB, hcon⟩)
      · exact hfreshSym₁ (Or.inl ⟨id, v, hlook, hcon⟩)
      · simp only [State.pushAbs_abs, List.mem_append, List.mem_singleton] at hB
        rcases hB with hB | rfl
        · exact hfreshSym₁ (Or.inr ⟨B, hB, hcon⟩)
        · simp [A₀_empty, RegionAbs.containsSym] at hcon
    have hfreshAbs₁_r' : (Ω_r.pushAbs A₀_empty).FreshAbsId absId₁ :=
      State.FreshAbsId.pushAbs hfreshAbs₁_r hneAbs
    have hstep_r₂ := StateRel.reborrowSharedBorrow (absId := absId₁) (regions := regions₁)
      hloan₁' hplain₁ hlook_r' hfreshLoan_r' hfreshSym₁' hfreshAbs₁_r' hupd_r' hsize₁
    exact ⟨StateRel.trans hstep_l₁ hstep_l₂, StateRel.trans hstep_r₁ hstep_r₂⟩

  | mutLoans h ℓ₀ ℓ₁ ℓ₂ τ absId regions hfreshLoan_l hfreshLoan_r hfreshAbs_l hfreshAbs_r =>
    simp only [List.map_cons, List.map_nil, State.pushAbsList_singleton,
      MarkedRegionAbs.projMarked, List.filterMap_cons, List.filterMap_nil,
      MarkedVal.projMarked_unmarked, MarkedVal.projMarked_left_left,
      MarkedVal.projMarked_right_left, MarkedVal.projMarked_left_right,
      MarkedVal.projMarked_right_right]
    obtain ⟨u_l, hfreshAnon_l⟩ := Ω'_l.exists_fresh_unnamed
    obtain ⟨u_r, hfreshAnon_r⟩ := Ω'_r.exists_fresh_unnamed
    have hfreshAbs_l' := State.FreshAbsId.of_update hnotAbs hupd_l hfreshAbs_l
    have hfreshAbs_r' := State.FreshAbsId.of_update hnotAbs hupd_r hfreshAbs_r
    exact ⟨StateRel.le_reborrow_mutLoan_abs hlook_l hfreshLoan_l hupd_l hfreshAnon_l hfreshAbs_l',
           StateRel.le_reborrow_mutLoan_abs hlook_r hfreshLoan_r hupd_r hfreshAnon_r hfreshAbs_r'⟩

  | @sharedLoans Ω_l Ω_r h ℓ₀ ℓ₁ ℓ₂ v₀ v₁ σ τ absId regions hplain₀ hplain₁
      hfreshLoan_l hfreshLoan_r hfreshSym_l hfreshSym_r hfreshAbs_l hfreshAbs_r hsize₀ hsize₁ =>
    simp only [List.map_cons, List.map_nil, State.pushAbsList_singleton,
      MarkedRegionAbs.projMarked, List.filterMap_cons, List.filterMap_nil,
      MarkedVal.projMarked_unmarked, MarkedVal.projMarked_left_left,
      MarkedVal.projMarked_right_left, MarkedVal.projMarked_left_right,
      MarkedVal.projMarked_right_right]
    have hb_l : Ω_l.lookupAll [] (.borrowShr ℓ₀) := fun _ hmem => nomatch hmem
    have hb_r : Ω_r.lookupAll [] (.borrowShr ℓ₁) := fun _ hmem => nomatch hmem
    exact ⟨StateRel.reborrowSharedLoanVec hlook_l hplain₀ hb_l hfreshLoan_l hfreshSym_l hfreshAbs_l
             hupd_l rfl hsize₀,
           StateRel.reborrowSharedLoanVec hlook_r hplain₁ hb_r hfreshLoan_r hfreshSym_r hfreshAbs_r
             hupd_r rfl hsize₁⟩

  | @mutLoanLeft Ω_l Ω_r h ℓ₀ ℓ₁ τ v As absId₀ absId₁ regions₀ regions₁
      hnoBorBot htoAbs hfreshLoan_l hfreshLoan_r hfreshAbs₀_l hfreshAbs₀_r
      hfreshAbs₁_l hfreshAbs₁_r hneAbs hsize =>
    have hfilter_l := MarkedRegionAbs.filterMap_projMarked_left_map_right (As.flatMap RegionAbs.vals)
    have hfilter_r := MarkedRegionAbs.filterMap_projMarked_right_map_right (As.flatMap RegionAbs.vals)
    simp only [List.map_cons, List.map_nil, State.pushAbsList_cons, State.pushAbsList_nil,
      MarkedRegionAbs.projMarked, List.filterMap_cons, List.filterMap_nil,
      MarkedVal.projMarked_left_left, MarkedVal.projMarked_right_left,
      MarkedVal.projMarked_left_right, MarkedVal.projMarked_right_right,
      hfilter_l, hfilter_r]
    -- Left: le_reborrow_mutLoan_abs for absId₀, then le_intro_empty_abs for absId₁
    obtain ⟨u_l, hfreshAnon_l⟩ := Ω'_l.exists_fresh_unnamed
    have hfreshAbs₀_l' := State.FreshAbsId.of_update hnotAbs hupd_l hfreshAbs₀_l
    have hstep_l₁ := StateRel.le_reborrow_mutLoan_abs (regions := regions₀)
      hlook_l hfreshLoan_l hupd_l hfreshAnon_l hfreshAbs₀_l'
    have hfreshAbs₁_l' :
        (Ω'_l.pushAbs { absId := absId₀, regions := regions₀, vals := [.borrowMut ℓ₁ (.ignored τ), .loanMut ℓ₀ τ] }).FreshAbsId absId₁ :=
      State.FreshAbsId.pushAbs (State.FreshAbsId.of_update hnotAbs hupd_l hfreshAbs₁_l) hneAbs
    have hstep_l₂ := StateRel.le_intro_empty_abs (regions := regions₁) hfreshAbs₁_l'
    -- Right: le_intro_empty_abs for absId₀ on Ω_r, then le_fresh_mutLoan_toAbs for absId₁
    let A₀_empty : RegionAbs := { absId := absId₀, regions := regions₀, vals := [] }
    have hstep_r₁ : StateRel Ω_r (Ω_r.pushAbs A₀_empty) :=
      StateRel.le_intro_empty_abs hfreshAbs₀_r
    have hlook_r' : (Ω_r.pushAbs A₀_empty).lookup h = some v :=
      (State.lookup_pushAbs_of_not_insideAbs hnotAbs A₀_empty).trans hlook_r
    have hupd_r' : (Ω_r.pushAbs A₀_empty).update h (.loanMut ℓ₁ τ) = some (Ω'_r.pushAbs A₀_empty) :=
      State.update_pushAbs_of_not_insideAbs hnotAbs hupd_r A₀_empty
    have hfreshLoan_r' : (Ω_r.pushAbs A₀_empty).FreshLoan ℓ₁ := by
      rintro (⟨id, w, hlook, hcon⟩ | ⟨B, hB, hcon⟩)
      · exact hfreshLoan_r (Or.inl ⟨id, w, hlook, hcon⟩)
      · simp only [State.pushAbs_abs, List.mem_append, List.mem_singleton] at hB
        rcases hB with hB | rfl
        · exact hfreshLoan_r (Or.inr ⟨B, hB, hcon⟩)
        · simp [A₀_empty, RegionAbs.containsLoan] at hcon
    have hfreshAbs₁_r' : (Ω_r.pushAbs A₀_empty).FreshAbsId absId₁ :=
      State.FreshAbsId.pushAbs hfreshAbs₁_r hneAbs
    have hstep_r₂ := StateRel.le_fresh_mutLoan_toAbs (regions := regions₁)
      hlook_r' hnotAbs hnoBorBot htoAbs hfreshLoan_r' hupd_r' hfreshAbs₁_r' hsize
    exact ⟨StateRel.trans hstep_l₁ hstep_l₂, StateRel.trans hstep_r₁ hstep_r₂⟩

  | @mutLoanRight Ω_l Ω_r h v ℓ₀ ℓ₁ τ As absId₀ absId₁ regions₀ regions₁
      hnoBorBot htoAbs hfreshLoan_l hfreshLoan_r hfreshAbs₀_l hfreshAbs₀_r
      hfreshAbs₁_l hfreshAbs₁_r hneAbs hsize =>
    have hfilter_l := MarkedRegionAbs.filterMap_projMarked_left_map_left (As.flatMap RegionAbs.vals)
    have hfilter_r := MarkedRegionAbs.filterMap_projMarked_right_map_left (As.flatMap RegionAbs.vals)
    simp only [List.map_cons, List.map_nil, State.pushAbsList_cons, State.pushAbsList_nil,
      MarkedRegionAbs.projMarked, List.filterMap_cons, List.filterMap_nil,
      MarkedVal.projMarked_left_left, MarkedVal.projMarked_right_left,
      MarkedVal.projMarked_left_right, MarkedVal.projMarked_right_right,
      hfilter_l, hfilter_r]
    -- Left: le_fresh_mutLoan_toAbs for absId₀, then le_intro_empty_abs for absId₁
    have hstep_l₁ := StateRel.le_fresh_mutLoan_toAbs (regions := regions₀)
      hlook_l hnotAbs hnoBorBot htoAbs hfreshLoan_l hupd_l hfreshAbs₀_l hsize
    have hfreshAbs₁_l' :
        (Ω'_l.pushAbs
          { absId := absId₀
            regions := regions₀
            vals := .borrowMut ℓ₁ (.ignored τ) :: As.flatMap RegionAbs.vals }).FreshAbsId absId₁ :=
      State.FreshAbsId.pushAbs (State.FreshAbsId.of_update hnotAbs hupd_l hfreshAbs₁_l) hneAbs
    have hstep_l₂ := StateRel.le_intro_empty_abs (regions := regions₁) hfreshAbs₁_l'
    -- Right: le_intro_empty_abs for absId₀ on Ω_r, then le_reborrow_mutLoan_abs for absId₁
    let A₀_empty : RegionAbs := { absId := absId₀, regions := regions₀, vals := [] }
    have hstep_r₁ : StateRel Ω_r (Ω_r.pushAbs A₀_empty) :=
      StateRel.le_intro_empty_abs hfreshAbs₀_r
    have hlook_r' : (Ω_r.pushAbs A₀_empty).lookup h = some (.loanMut ℓ₀ τ) :=
      (State.lookup_pushAbs_of_not_insideAbs hnotAbs A₀_empty).trans hlook_r
    have hupd_r' : (Ω_r.pushAbs A₀_empty).update h (.loanMut ℓ₁ τ) = some (Ω'_r.pushAbs A₀_empty) :=
      State.update_pushAbs_of_not_insideAbs hnotAbs hupd_r A₀_empty
    have hfreshLoan_r' : (Ω_r.pushAbs A₀_empty).FreshLoan ℓ₁ := by
      rintro (⟨id, w, hlook, hcon⟩ | ⟨B, hB, hcon⟩)
      · exact hfreshLoan_r (Or.inl ⟨id, w, hlook, hcon⟩)
      · simp only [State.pushAbs_abs, List.mem_append, List.mem_singleton] at hB
        rcases hB with hB | rfl
        · exact hfreshLoan_r (Or.inr ⟨B, hB, hcon⟩)
        · simp [A₀_empty, RegionAbs.containsLoan] at hcon
    obtain ⟨u_r, hfreshAnon_r⟩ := (Ω'_r.pushAbs A₀_empty).exists_fresh_unnamed
    have hfreshAbs₁_r' : (Ω'_r.pushAbs A₀_empty).FreshAbsId absId₁ :=
      State.FreshAbsId.pushAbs (State.FreshAbsId.of_update hnotAbs hupd_r hfreshAbs₁_r) hneAbs
    have hstep_r₂ := StateRel.le_reborrow_mutLoan_abs (regions := regions₁)
      hlook_r' hfreshLoan_r' hupd_r' hfreshAnon_r hfreshAbs₁_r'
    exact ⟨StateRel.trans hstep_l₁ hstep_l₂, StateRel.trans hstep_r₁ hstep_r₂⟩

  | @sharedLoanLeft Ω_l Ω_r Ω_r₀ h ℓ ℓ' v₀ v₁ v₂ As _ _ hfreshLoan_r hupd_r_init _ ih =>
    have hstep_r₀ : StateRel Ω_r Ω_r₀ :=
      StateRel.freshSharedLoan hlook_r hfreshLoan_r hupd_r_init
    have hlook_r₀ := State.lookup_of_update hupd_r_init
    have hupd_r₀ : Ω_r₀.update h v₂ = some Ω'_r := by
      rw [State.update_idem hupd_r_init]
      exact hupd_r
    obtain ⟨ih_l, ih_r⟩ := ih hnotAbs hlook_l hlook_r₀ hupd_l hupd_r₀
    exact ⟨ih_l, StateRel.trans hstep_r₀ ih_r⟩

  | @sharedLoanRight Ω_l Ω_r Ω_l₀ h ℓ ℓ' v₀ v₁ v₂ As _ _ hfreshLoan_l hupd_l_init _ ih =>
    have hstep_l₀ : StateRel Ω_l Ω_l₀ :=
      StateRel.freshSharedLoan hlook_l hfreshLoan_l hupd_l_init
    have hlook_l₀ := State.lookup_of_update hupd_l_init
    have hupd_l₀ : Ω_l₀.update h v₂ = some Ω'_l := by
      rw [State.update_idem hupd_l_init]
      exact hupd_l
    obtain ⟨ih_l, ih_r⟩ := ih hnotAbs hlook_l₀ hlook_r hupd_l₀ hupd_r
    exact ⟨StateRel.trans hstep_l₀ ih_l, ih_r⟩

  | @pair Ω_l Ω_r Ω'_l₀ Ω'_r₀ h v₀ v₁ v₂ w₀ w₁ w₂ As₀ As₁
      _ hupd_l₀ hupd_r₀ _ ih_fst ih_snd =>
    have hlook_fst_l : Ω_l.lookup (h.step .fst) = some v₀ := by simp [State.lookup, hlook_l]
    have hlook_fst_r : Ω_r.lookup (h.step .fst) = some v₁ := by simp [State.lookup, hlook_r]
    obtain ⟨hstep_l₁, hstep_r₁⟩ := ih_fst hnotAbs hlook_fst_l hlook_fst_r hupd_l₀ hupd_r₀
    have hupd_l₀_eq : Ω_l.update h (.pair v₂ w₀) = some Ω'_l₀ := by
      simpa [State.update, hlook_l] using hupd_l₀
    have hupd_r₀_eq : Ω_r.update h (.pair v₂ w₁) = some Ω'_r₀ := by
      simpa [State.update, hlook_r] using hupd_r₀
    let As₀_l := As₀.map (MarkedRegionAbs.projMarked .left)
    let As₀_r := As₀.map (MarkedRegionAbs.projMarked .right)
    have hlook_l₀ : (Ω'_l₀.pushAbsList As₀_l).lookup h = some (.pair v₂ w₀) := by
      rw [State.lookup_pushAbsList_of_not_insideAbs hnotAbs, State.lookup_of_update hupd_l₀_eq]
    have hlook_r₀ : (Ω'_r₀.pushAbsList As₀_r).lookup h = some (.pair v₂ w₁) := by
      rw [State.lookup_pushAbsList_of_not_insideAbs hnotAbs, State.lookup_of_update hupd_r₀_eq]
    have hlook_snd_l : (Ω'_l₀.pushAbsList As₀_l).lookup (h.step .snd) = some w₀ := by
      simp [State.lookup, hlook_l₀]
    have hlook_snd_r : (Ω'_r₀.pushAbsList As₀_r).lookup (h.step .snd) = some w₁ := by
      simp [State.lookup, hlook_r₀]
    have hupd_snd_l : (Ω'_l₀.pushAbsList As₀_l).update (h.step .snd) w₂ = some (Ω'_l.pushAbsList As₀_l) := by
      simp only [State.update, hlook_l₀]
      apply State.update_pushAbsList_of_not_insideAbs hnotAbs _ As₀_l
      rw [State.update_idem hupd_l₀_eq]
      exact hupd_l
    have hupd_snd_r : (Ω'_r₀.pushAbsList As₀_r).update (h.step .snd) w₂ = some (Ω'_r.pushAbsList As₀_r) := by
      simp only [State.update, hlook_r₀]
      apply State.update_pushAbsList_of_not_insideAbs hnotAbs _ As₀_r
      rw [State.update_idem hupd_r₀_eq]
      exact hupd_r
    obtain ⟨hstep_l₂, hstep_r₂⟩ := ih_snd hnotAbs hlook_snd_l hlook_snd_r hupd_snd_l hupd_snd_r
    simp only [List.map_append, State.pushAbsList_append]
    exact ⟨StateRel.trans hstep_l₁ hstep_l₂, StateRel.trans hstep_r₁ hstep_r₂⟩

  | @sumLeft Ω_l Ω_r h v₀ v₁ v₂ τ₁ As _ ih =>
    have hlook_l' : Ω_l.lookup (h.step .left) = some v₀ := by simp [State.lookup, hlook_l]
    have hlook_r' : Ω_r.lookup (h.step .left) = some v₁ := by simp [State.lookup, hlook_r]
    have hupd_l' : Ω_l.update (h.step .left) v₂ = some Ω'_l := by simpa [State.update, hlook_l] using hupd_l
    have hupd_r' : Ω_r.update (h.step .left) v₂ = some Ω'_r := by simpa [State.update, hlook_r] using hupd_r
    exact ih hnotAbs hlook_l' hlook_r' hupd_l' hupd_r'

  | @sumRight Ω_l Ω_r h v₀ v₁ v₂ τ₀ As _ ih =>
    have hlook_l' : Ω_l.lookup (h.step .right) = some v₀ := by simp [State.lookup, hlook_l]
    have hlook_r' : Ω_r.lookup (h.step .right) = some v₁ := by simp [State.lookup, hlook_r]
    have hupd_l' : Ω_l.update (h.step .right) v₂ = some Ω'_l := by simpa [State.update, hlook_l] using hupd_l
    have hupd_r' : Ω_r.update (h.step .right) v₂ = some Ω'_r := by simpa [State.update, hlook_r] using hupd_r
    exact ih hnotAbs hlook_l' hlook_r' hupd_l' hupd_r'

  | @sameMutBorrow Ω_l Ω_r h ℓ v₀ v₁ v₂ As _ _ _ ih =>
    have hlook_l' : Ω_l.lookup (h.step .borrowMut) = some v₀ := by simp [State.lookup, hlook_l]
    have hlook_r' : Ω_r.lookup (h.step .borrowMut) = some v₁ := by simp [State.lookup, hlook_r]
    have hupd_l' : Ω_l.update (h.step .borrowMut) v₂ = some Ω'_l := by simpa [State.update, hlook_l] using hupd_l
    have hupd_r' : Ω_r.update (h.step .borrowMut) v₂ = some Ω'_r := by simpa [State.update, hlook_r] using hupd_r
    exact ih hnotAbs hlook_l' hlook_r' hupd_l' hupd_r'

  | @sameSharedLoan Ω_l Ω_r h ℓ v₀ v₁ v₂ As _ _ _ ih =>
    have hlook_l' : Ω_l.lookup (h.step .loanShr) = some v₀ := by simp [State.lookup, hlook_l]
    have hlook_r' : Ω_r.lookup (h.step .loanShr) = some v₁ := by simp [State.lookup, hlook_r]
    have hupd_l' : Ω_l.update (h.step .loanShr) v₂ = some Ω'_l := by simpa [State.update, hlook_l] using hupd_l
    have hupd_r' : Ω_r.update (h.step .loanShr) v₂ = some Ω'_r := by simpa [State.update, hlook_r] using hupd_r
    exact ih hnotAbs hlook_l' hlook_r' hupd_l' hupd_r'

  | @mutBorrowsPrecise Ω_l Ω_r Ω'_l₀ Ω'_r₀ h ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ v₀ v₁ v₂ τ absId₀ absId₁ regions₀ regions₁ As
      _ _ _ hupd_l₀ hupd_r₀ hfreshLoan₂_l hfreshLoan₃_r hfreshLoan₄_l hfreshLoan₄_r
      hneLoan_l hneLoan_r hfreshAbs₀_l hfreshAbs₀_r hfreshAbs₁_l hfreshAbs₁_r hneAbs hsize ih =>
    have hlook_step_l : Ω_l.lookup (h.step .borrowMut) = some v₀ := by simp [State.lookup, hlook_l]
    have hlook_step_r : Ω_r.lookup (h.step .borrowMut) = some v₁ := by simp [State.lookup, hlook_r]
    obtain ⟨ih_l, ih_r⟩ := ih hnotAbs hlook_step_l hlook_step_r hupd_l₀ hupd_r₀
    have hupd_l₀_eq : Ω_l.update h (.borrowMut ℓ₀ v₂) = some Ω'_l₀ := by
      simpa [State.update, hlook_l] using hupd_l₀
    have hupd_r₀_eq : Ω_r.update h (.borrowMut ℓ₁ v₂) = some Ω'_r₀ := by
      simpa [State.update, hlook_r] using hupd_r₀
    let As_l := As.map (MarkedRegionAbs.projMarked .left)
    let As_r := As.map (MarkedRegionAbs.projMarked .right)
    let Ω_l₁ := Ω'_l₀.pushAbsList As_l
    let Ω_r₁ := Ω'_r₀.pushAbsList As_r
    have hlook_l₁ : Ω_l₁.lookup h = some (.borrowMut ℓ₀ v₂) := by
      rw [State.lookup_pushAbsList_of_not_insideAbs hnotAbs, State.lookup_of_update hupd_l₀_eq]
    have hlook_r₁ : Ω_r₁.lookup h = some (.borrowMut ℓ₁ v₂) := by
      rw [State.lookup_pushAbsList_of_not_insideAbs hnotAbs, State.lookup_of_update hupd_r₀_eq]
    -- Intermediate update on left: h ← .borrowMut ℓ₂ v₂
    obtain ⟨Ω_l_mid₀, hupd_l_mid₀, _⟩ := State.update_lookup_self hlook_l (.borrowMut ℓ₂ v₂)
    have hupd_l_mid₁ : Ω_l₁.update h (.borrowMut ℓ₂ v₂) = some (Ω_l_mid₀.pushAbsList As_l) := by
      apply State.update_pushAbsList_of_not_insideAbs hnotAbs _ As_l
      rw [State.update_idem hupd_l₀_eq]
      exact hupd_l_mid₀
    obtain ⟨u_l₁, hfreshAnon_l₁⟩ := (Ω_l_mid₀.pushAbsList As_l).exists_fresh_unnamed
    have hfreshAbs₀_l' : (Ω_l_mid₀.pushAbsList As_l).FreshAbsId absId₀ :=
      State.FreshAbsId.of_update hnotAbs hupd_l_mid₁ hfreshAbs₀_l
    have hreb_l₁ := StateRel.le_reborrow_mutBorrow_abs (regions := regions₀)
      hlook_l₁ hfreshLoan₂_l hupd_l_mid₁ hfreshAnon_l₁ hfreshAbs₀_l' hsize
    -- Second reborrow on left: h ← .borrowMut ℓ₄ v₂
    let A₀_l : RegionAbs := { absId := absId₀, regions := regions₀, vals := [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ₂ τ] }
    let Ω_l₂ := (Ω_l_mid₀.pushAbsList As_l).pushAbs A₀_l
    have hlook_l₂ : Ω_l₂.lookup h = some (.borrowMut ℓ₂ v₂) := by
      rw [State.lookup_pushAbs_of_not_insideAbs hnotAbs, State.lookup_of_update hupd_l_mid₁]
    have hupd_l₂ : Ω_l₂.update h (.borrowMut ℓ₄ v₂) = some ((Ω'_l.pushAbsList As_l).pushAbs A₀_l) := by
      apply State.update_pushAbs_of_not_insideAbs hnotAbs _ A₀_l
      apply State.update_pushAbsList_of_not_insideAbs hnotAbs _ As_l
      rw [State.update_idem hupd_l_mid₀]
      exact hupd_l
    have hnotCon_l₁ := State.not_containsLoan_of_lookup hnotAbs hlook_l₁ hfreshLoan₄_l
    simp only [Val.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnotCon_l₁
    have hfreshLoan₄_l' : Ω_l₂.FreshLoan ℓ₄ := by
      have hmid : (Ω_l_mid₀.pushAbsList As_l).FreshLoan ℓ₄ :=
        State.FreshLoan.of_update_val hnotAbs hupd_l_mid₁ hfreshLoan₄_l
          (by simp [Val.containsLoan, beq_false_of_ne hneLoan_l.symm, hnotCon_l₁.2])
      rintro (⟨id, w, hlook, hcon⟩ | ⟨B, hB, hcon⟩)
      · exact hmid (Or.inl ⟨id, w, hlook, hcon⟩)
      · simp only [Ω_l₂, State.pushAbs_abs, List.mem_append, List.mem_singleton] at hB
        rcases hB with hB | rfl
        · exact hmid (Or.inr ⟨B, hB, hcon⟩)
        · simp [A₀_l, RegionAbs.containsLoan, Val.containsLoan,
            beq_false_of_ne hnotCon_l₁.1, beq_false_of_ne hneLoan_l.symm] at hcon
    obtain ⟨u_l₂, hfreshAnon_l₂⟩ := ((Ω'_l.pushAbsList As_l).pushAbs A₀_l).exists_fresh_unnamed
    have hfreshAbs₁_l' : ((Ω'_l.pushAbsList As_l).pushAbs A₀_l).FreshAbsId absId₁ := by
      apply State.FreshAbsId.pushAbs _ hneAbs
      have hupd_final : Ω_l₁.update h (.borrowMut ℓ₄ v₂) = some (Ω'_l.pushAbsList As_l) := by
        apply State.update_pushAbsList_of_not_insideAbs hnotAbs _ As_l
        rw [State.update_idem hupd_l₀_eq]
        exact hupd_l
      exact State.FreshAbsId.of_update hnotAbs hupd_final hfreshAbs₁_l
    have hreb_l₂ := StateRel.le_reborrow_mutBorrow_abs (regions := regions₁)
      hlook_l₂ hfreshLoan₄_l' hupd_l₂ hfreshAnon_l₂ hfreshAbs₁_l' hsize
    -- Intermediate update on right: h ← .borrowMut ℓ₃ v₂
    obtain ⟨Ω_r_mid₀, hupd_r_mid₀, _⟩ := State.update_lookup_self hlook_r (.borrowMut ℓ₃ v₂)
    have hupd_r_mid₁ : Ω_r₁.update h (.borrowMut ℓ₃ v₂) = some (Ω_r_mid₀.pushAbsList As_r) := by
      apply State.update_pushAbsList_of_not_insideAbs hnotAbs _ As_r
      rw [State.update_idem hupd_r₀_eq]
      exact hupd_r_mid₀
    obtain ⟨u_r₁, hfreshAnon_r₁⟩ := (Ω_r_mid₀.pushAbsList As_r).exists_fresh_unnamed
    have hfreshAbs₀_r' : (Ω_r_mid₀.pushAbsList As_r).FreshAbsId absId₀ :=
      State.FreshAbsId.of_update hnotAbs hupd_r_mid₁ hfreshAbs₀_r
    have hreb_r₁ := StateRel.le_reborrow_mutBorrow_abs (regions := regions₀)
      hlook_r₁ hfreshLoan₃_r hupd_r_mid₁ hfreshAnon_r₁ hfreshAbs₀_r' hsize
    -- Second reborrow on right: h ← .borrowMut ℓ₄ v₂
    let A₀_r : RegionAbs := { absId := absId₀, regions := regions₀, vals := [.borrowMut ℓ₁ (.ignored τ), .loanMut ℓ₃ τ] }
    let Ω_r₂ := (Ω_r_mid₀.pushAbsList As_r).pushAbs A₀_r
    have hlook_r₂ : Ω_r₂.lookup h = some (.borrowMut ℓ₃ v₂) := by
      rw [State.lookup_pushAbs_of_not_insideAbs hnotAbs, State.lookup_of_update hupd_r_mid₁]
    have hupd_r₂ : Ω_r₂.update h (.borrowMut ℓ₄ v₂) = some ((Ω'_r.pushAbsList As_r).pushAbs A₀_r) := by
      apply State.update_pushAbs_of_not_insideAbs hnotAbs _ A₀_r
      apply State.update_pushAbsList_of_not_insideAbs hnotAbs _ As_r
      rw [State.update_idem hupd_r_mid₀]
      exact hupd_r
    have hnotCon_r₁ := State.not_containsLoan_of_lookup hnotAbs hlook_r₁ hfreshLoan₄_r
    simp only [Val.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnotCon_r₁
    have hfreshLoan₄_r' : Ω_r₂.FreshLoan ℓ₄ := by
      have hmid : (Ω_r_mid₀.pushAbsList As_r).FreshLoan ℓ₄ :=
        State.FreshLoan.of_update_val hnotAbs hupd_r_mid₁ hfreshLoan₄_r
          (by simp [Val.containsLoan, beq_false_of_ne hneLoan_r.symm, hnotCon_r₁.2])
      rintro (⟨id, w, hlook, hcon⟩ | ⟨B, hB, hcon⟩)
      · exact hmid (Or.inl ⟨id, w, hlook, hcon⟩)
      · simp only [Ω_r₂, State.pushAbs_abs, List.mem_append, List.mem_singleton] at hB
        rcases hB with hB | rfl
        · exact hmid (Or.inr ⟨B, hB, hcon⟩)
        · simp [A₀_r, RegionAbs.containsLoan, Val.containsLoan,
            beq_false_of_ne hnotCon_r₁.1, beq_false_of_ne hneLoan_r.symm] at hcon
    obtain ⟨u_r₂, hfreshAnon_r₂⟩ := ((Ω'_r.pushAbsList As_r).pushAbs A₀_r).exists_fresh_unnamed
    have hfreshAbs₁_r' : ((Ω'_r.pushAbsList As_r).pushAbs A₀_r).FreshAbsId absId₁ := by
      apply State.FreshAbsId.pushAbs _ hneAbs
      have hupd_final : Ω_r₁.update h (.borrowMut ℓ₄ v₂) = some (Ω'_r.pushAbsList As_r) := by
        apply State.update_pushAbsList_of_not_insideAbs hnotAbs _ As_r
        rw [State.update_idem hupd_r₀_eq]
        exact hupd_r
      exact State.FreshAbsId.of_update hnotAbs hupd_final hfreshAbs₁_r
    have hreb_r₂ := StateRel.le_reborrow_mutBorrow_abs (regions := regions₁)
      hlook_r₂ hfreshLoan₄_r' hupd_r₂ hfreshAnon_r₂ hfreshAbs₁_r' hsize
    simp only [List.map_append, List.map_cons, List.map_nil, State.pushAbsList_append,
      State.pushAbsList_cons, State.pushAbsList_nil, MarkedRegionAbs.projMarked,
      List.filterMap_cons, List.filterMap_nil, MarkedVal.projMarked_left_left,
      MarkedVal.projMarked_right_left, MarkedVal.projMarked_left_right,
      MarkedVal.projMarked_right_right, MarkedVal.projMarked_unmarked]
    exact ⟨StateRel.trans ih_l (StateRel.trans hreb_l₁ hreb_l₂),
           StateRel.trans ih_r (StateRel.trans hreb_r₁ hreb_r₂)⟩

  | @sharedBorrowsPrecise Ω_l Ω_r h h_loan₀_l h_loan₁_l h_loan₀_r h_loan₁_r ℓ₀ ℓ₁ ℓ₂
      v₀_l v₁_l v₀_r v₁_r σ τ absId₀ absId₁ regions₀ regions₁
      hloan₀_l hloan₁_l hloan₀_r hloan₁_r hplain₀ hplain₁
      hfreshLoan_l hfreshLoan_r hfreshSym_l hfreshSym_r
      hfreshAbs₀_l hfreshAbs₀_r hfreshAbs₁_l hfreshAbs₁_r hneAbs hsize₀ hsize₁ =>
    simp only [List.map_cons, List.map_nil, State.pushAbsList_cons, State.pushAbsList_nil,
      MarkedRegionAbs.projMarked, List.filterMap_cons, List.filterMap_nil,
      MarkedVal.projMarked_left_left, MarkedVal.projMarked_right_left,
      MarkedVal.projMarked_left_right, MarkedVal.projMarked_right_right,
      MarkedVal.projMarked_unmarked]
    -- Left: reborrowSharedBorrow for absId₀, then le_fresh_sharedBorrow_abs for absId₁
    let A₀_l : RegionAbs := { absId := absId₀, regions := regions₀, vals := [.borrowShr ℓ₀, .loanShr ℓ₂ (.sym σ τ)] }
    have hstep_l₁ := StateRel.reborrowSharedBorrow (absId := absId₀) (regions := regions₀)
      hloan₀_l hplain₀ hlook_l hfreshLoan_l hfreshSym_l hfreshAbs₀_l hupd_l hsize₀
    obtain ⟨v₁'_l, hloan₁'_l⟩ := State.lookup_loanShr_of_update_borrowShr hlook_l hupd_l hloan₁_l
    have hloan₁''_l : (Ω'_l.pushAbs A₀_l).lookup h_loan₁_l = some (.loanShr ℓ₁ v₁'_l) :=
      State.lookup_pushAbs_of_lookup hloan₁'_l A₀_l
    have hfreshAbs₁_l' : (Ω'_l.pushAbs A₀_l).FreshAbsId absId₁ :=
      State.FreshAbsId.pushAbs (State.FreshAbsId.of_update hnotAbs hupd_l hfreshAbs₁_l) hneAbs
    have hstep_l₂ := StateRel.le_fresh_sharedBorrow_abs (absId := absId₁) (regions := regions₁)
      hloan₁''_l hfreshAbs₁_l'
    -- Right: reborrowSharedBorrow for absId₀, then le_fresh_sharedBorrow_abs for absId₁
    let A₀_r : RegionAbs := { absId := absId₀, regions := regions₀, vals := [.borrowShr ℓ₁, .loanShr ℓ₂ (.sym σ τ)] }
    have hstep_r₁ := StateRel.reborrowSharedBorrow (absId := absId₀) (regions := regions₀)
      hloan₁_r hplain₁ hlook_r hfreshLoan_r hfreshSym_r hfreshAbs₀_r hupd_r hsize₁
    obtain ⟨v₀'_r, hloan₀'_r⟩ := State.lookup_loanShr_of_update_borrowShr hlook_r hupd_r hloan₀_r
    have hloan₀''_r : (Ω'_r.pushAbs A₀_r).lookup h_loan₀_r = some (.loanShr ℓ₀ v₀'_r) :=
      State.lookup_pushAbs_of_lookup hloan₀'_r A₀_r
    have hfreshAbs₁_r' : (Ω'_r.pushAbs A₀_r).FreshAbsId absId₁ :=
      State.FreshAbsId.pushAbs (State.FreshAbsId.of_update hnotAbs hupd_r hfreshAbs₁_r) hneAbs
    have hstep_r₂ := StateRel.le_fresh_sharedBorrow_abs (absId := absId₁) (regions := regions₁)
      hloan₀''_r hfreshAbs₁_r'
    exact ⟨StateRel.trans hstep_l₁ hstep_l₂, StateRel.trans hstep_r₁ hstep_r₂⟩

alias join_values_le := JoinVal.preserves_rel

/-! ## 5. Environment/State Join (`JoinState`, Figure 46) and Lemma E.2 (`join_states_le`, page 84) -/

/-- Environment/state join judgment `⊢ Ω_l ⊔ Ω_r ⇝ Ω_j` (Figure 46, page 81 of arXiv:2404.02680).
    Joins two `LLBC#` states `Ω_l` and `Ω_r` into a marked state `Ω_j : MarkedState` by
    iteratively joining matching environment bindings and lifting unilateral region abstractions. -/
inductive JoinState : State → State → MarkedState → Prop where
  /-- Base case: `Ω_l` and `Ω_r` match the left and right projections of `Ω_j`. -/
  | refl (Ω_l Ω_r : State) (Ω_j : MarkedState)
      (h_l : Ω_j.projMarked .left = Ω_l)
      (h_r : Ω_j.projMarked .right = Ω_r) :
      JoinState Ω_l Ω_r Ω_j

  /-- `Join-Env` (Figure 46):
      `Ω_l(id) = v₀`, `Ω_r(id) = v₁`, `JoinVal Ω_l Ω_r (.id id) v₀ v₁ v₂ As`, and
      `JoinState ((Ω_l[id ↦ v₂]).pushAbsList As_l) ((Ω_r[id ↦ v₂]).pushAbsList As_r) Ω_j`
      implies `JoinState Ω_l Ω_r Ω_j`. -/
  | joinEnv {Ω_l Ω_r : State} {Ω_j : MarkedState} (id : Ident) {v₀ v₁ v₂ : Val}
      {As : List MarkedRegionAbs}
      (hlook_l : Ω_l id = some v₀)
      (hlook_r : Ω_r id = some v₁)
      (hjoin : JoinVal Ω_l Ω_r (.id id) v₀ v₁ v₂ As)
      (hrest : JoinState
        ((Ω_l.set id v₂).pushAbsList (As.map (MarkedRegionAbs.projMarked .left)))
        ((Ω_r.set id v₂).pushAbsList (As.map (MarkedRegionAbs.projMarked .right)))
        Ω_j) :
      JoinState Ω_l Ω_r Ω_j

  /-- Introduce a fresh empty region abstraction on the right to match an abstraction on the left. -/
  | introAbsRight {Ω_l Ω_r : State} {Ω_j : MarkedState} (absId : AbsId) (regions : List RegionVar)
      (hfresh_r : Ω_r.FreshAbsId absId)
      (hrest : JoinState Ω_l (Ω_r.pushAbs { absId := absId, regions := regions, vals := [] }) Ω_j) :
      JoinState Ω_l Ω_r Ω_j

  /-- Introduce a fresh empty region abstraction on the left to match an abstraction on the right. -/
  | introAbsLeft {Ω_l Ω_r : State} {Ω_j : MarkedState} (absId : AbsId) (regions : List RegionVar)
      (hfresh_l : Ω_l.FreshAbsId absId)
      (hrest : JoinState (Ω_l.pushAbs { absId := absId, regions := regions, vals := [] }) Ω_r Ω_j) :
      JoinState Ω_l Ω_r Ω_j

/-- **Lemma E.2 (`JoinState.preserves_rel` / `join_states_le`, Appendix E.2, page 84 of arXiv:2404.02680)**:
    If `⊢ Ω_l ⊔ Ω_r ⇝ Ω_j` (`JoinState Ω_l Ω_r Ω_j`), then:
    - `StateRel Ω_l (Ω_j.projMarked .left)` (`Ω_l ≤ proj_marked l Ω_j`)
    - `StateRel Ω_r (Ω_j.projMarked .right)` (`Ω_r ≤ proj_marked r Ω_j`). -/
theorem JoinState.preserves_rel {Ω_l Ω_r : State} {Ω_j : MarkedState}
    (hjoin : JoinState Ω_l Ω_r Ω_j) :
    StateRel Ω_l (Ω_j.projMarked .left) ∧ StateRel Ω_r (Ω_j.projMarked .right) := by
  induction hjoin with
  | refl Ω_l Ω_r Ω_j h_l h_r =>
    rw [h_l, h_r]
    exact ⟨StateRel.refl Ω_l, StateRel.refl Ω_r⟩
  | joinEnv id hlook_l hlook_r hval _ ih =>
    have hstep := hval.preserves_rel rfl hlook_l hlook_r rfl rfl
    exact ⟨StateRel.trans hstep.1 ih.1, StateRel.trans hstep.2 ih.2⟩
  | introAbsRight absId regions hfresh_r _ ih =>
    exact ⟨ih.1, StateRel.trans (StateRel.le_intro_empty_abs hfresh_r) ih.2⟩
  | introAbsLeft absId regions hfresh_l _ ih =>
    exact ⟨StateRel.trans (StateRel.le_intro_empty_abs hfresh_l) ih.1, ih.2⟩

alias join_states_le := JoinState.preserves_rel

/-! ## 6. Marked Region Abstraction Merge (`MergeMarkedAbs`) and Lemma E.3 (`collapse_merge_abs_le`, page 84) -/

/-- Directional merge of marked region abstractions `⊢ A₀ ⋈ A₁ = A` (Appendix E.2, Lemma E.3, page 84):
    extends `MergeAbs` to marked region abstractions where a loan and borrow with the same
    optional marker `mark : Option JoinSide` (both unmarked, both `.left`, or both `.right`) cancel. -/
inductive MergeMarkedAbs : MarkedRegionAbs → MarkedRegionAbs → MarkedRegionAbs → Prop where
  /-- `MergeMarkedAbs-Union`: `⊢ A₀ ⋈ A₁ = A₀ ∪ A₁`. -/
  | union (A₀ A₁ : MarkedRegionAbs) (absId : AbsId) :
      MergeMarkedAbs A₀ A₁
        { absId := absId
          regions := A₀.regions ++ A₁.regions
          vals := A₀.vals ++ A₁.vals }

  /-- `MergeMarkedAbs-Mut`: cancels `{ mark := mark, val := loan^m ℓ }` in `A₀` with
      `{ mark := mark, val := borrow^m ℓ _ }` in `A₁` carrying the same marker `mark`. -/
  | mutCancel {A₀ A₁ A : MarkedRegionAbs} (mark : Option JoinSide)
      {ℓ : Loan} {τ τ' : Ty} {pre₀ suf₀ pre₁ suf₁ : List MarkedVal}
      (hvals₀ : A₀.vals = pre₀ ++ [{ mark := mark, val := .loanMut ℓ τ }] ++ suf₀)
      (hvals₁ : A₁.vals = pre₁ ++ [{ mark := mark, val := .borrowMut ℓ (.ignored τ') }] ++ suf₁)
      (hmerge : MergeMarkedAbs { A₀ with vals := pre₀ ++ suf₀ } { A₁ with vals := pre₁ ++ suf₁ } A) :
      MergeMarkedAbs A₀ A₁ A

  /-- `MergeMarkedAbs-Shared`: cancels `{ mark := mark, val := borrow^s ℓ }` in `A₁` against
      `{ mark := mark, val := loan^s ℓ v }` in `A₀` carrying the same marker `mark`. -/
  | sharedCancel {A₀ A₁ A : MarkedRegionAbs} (mark : Option JoinSide)
      {ℓ : Loan} {v : Val} {pre₁ suf₁ : List MarkedVal}
      (hloan : ({ mark := mark, val := .loanShr ℓ v } : MarkedVal) ∈ A₀.vals)
      (hvals₁ : A₁.vals = pre₁ ++ [{ mark := mark, val := .borrowShr ℓ }] ++ suf₁)
      (hmerge : MergeMarkedAbs A₀ { A₁ with vals := pre₁ ++ suf₁ } A) :
      MergeMarkedAbs A₀ A₁ A

/-- Whether branch `m` retains a value carrying optional marker `mark`. -/
def JoinSide.keepsMark (m : JoinSide) : Option JoinSide → Bool
  | none => Bool.true
  | some m' => m' == m

private theorem MarkedVal.projMarked_eq_if_keepsMark (m : JoinSide) (mark : Option JoinSide) (v : Val) :
    (MarkedVal.mk mark v).projMarked m = if m.keepsMark mark then some v else none := by
  cases mark <;> rfl

/-- **Lemma E.3 (`MergeMarkedAbs.projMarked` / `collapse_merge_abs_le`, Appendix E.2, page 84 of arXiv:2404.02680)**:
    If `⊢ A₀ ⋈ A₁ = A₂` (`MergeMarkedAbs A₀ A₁ A₂`), then for both projections `m ∈ {.left, .right}`,
    `⊢ proj_marked m A₀ ⋈ proj_marked m A₁ = proj_marked m A₂`
    (`MergeAbs (A₀.projMarked m) (A₁.projMarked m) (A₂.projMarked m)`). -/
theorem MergeMarkedAbs.projMarked {A₀ A₁ A₂ : MarkedRegionAbs}
    (hmerge : MergeMarkedAbs A₀ A₁ A₂) (m : JoinSide) :
    MergeAbs (A₀.projMarked m) (A₁.projMarked m) (A₂.projMarked m) := by
  induction hmerge with
  | union A₀ A₁ absId =>
    have h := MergeAbs.union (A₀.projMarked m) (A₁.projMarked m) absId
    simpa [MarkedRegionAbs.projMarked, List.filterMap_append] using h
  | @mutCancel A₀ A₁ A mark ℓ τ τ' pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ ih =>
    cases hkeep : m.keepsMark mark with
    | false =>
      have h₀ : A₀.projMarked m = ({ A₀ with vals := pre₀ ++ suf₀ }).projMarked m := by
        simp [MarkedRegionAbs.projMarked, hvals₀, List.filterMap_append,
          MarkedVal.projMarked_eq_if_keepsMark, hkeep]
      have h₁ : A₁.projMarked m = ({ A₁ with vals := pre₁ ++ suf₁ }).projMarked m := by
        simp [MarkedRegionAbs.projMarked, hvals₁, List.filterMap_append,
          MarkedVal.projMarked_eq_if_keepsMark, hkeep]
      rw [h₀, h₁]
      exact ih
    | true =>
      have h₀ : (A₀.projMarked m).vals =
          pre₀.filterMap (MarkedVal.projMarked m) ++ [.loanMut ℓ τ] ++
          suf₀.filterMap (MarkedVal.projMarked m) := by
        simp [MarkedRegionAbs.projMarked, hvals₀, List.filterMap_append,
          MarkedVal.projMarked_eq_if_keepsMark, hkeep]
      have h₁ : (A₁.projMarked m).vals =
          pre₁.filterMap (MarkedVal.projMarked m) ++ [.borrowMut ℓ (.ignored τ')] ++
          suf₁.filterMap (MarkedVal.projMarked m) := by
        simp [MarkedRegionAbs.projMarked, hvals₁, List.filterMap_append,
          MarkedVal.projMarked_eq_if_keepsMark, hkeep]
      apply MergeAbs.mutCancel h₀ h₁
      simpa [MarkedRegionAbs.projMarked, List.filterMap_append] using ih
  | @sharedCancel A₀ A₁ A mark ℓ v pre₁ suf₁ hloan hvals₁ _ ih =>
    cases hkeep : m.keepsMark mark with
    | false =>
      have h₁ : A₁.projMarked m = ({ A₁ with vals := pre₁ ++ suf₁ }).projMarked m := by
        simp [MarkedRegionAbs.projMarked, hvals₁, List.filterMap_append,
          MarkedVal.projMarked_eq_if_keepsMark, hkeep]
      rw [h₁]
      exact ih
    | true =>
      have hloan' : .loanShr ℓ v ∈ (A₀.projMarked m).vals := by
        simp only [MarkedRegionAbs.projMarked_vals, List.mem_filterMap]
        exact ⟨{ mark := mark, val := .loanShr ℓ v }, hloan, by
          simp [MarkedVal.projMarked_eq_if_keepsMark, hkeep]⟩
      have h₁ : (A₁.projMarked m).vals =
          pre₁.filterMap (MarkedVal.projMarked m) ++ [.borrowShr ℓ] ++
          suf₁.filterMap (MarkedVal.projMarked m) := by
        simp [MarkedRegionAbs.projMarked, hvals₁, List.filterMap_append,
          MarkedVal.projMarked_eq_if_keepsMark, hkeep]
      apply MergeAbs.sharedCancel hloan' h₁
      simpa [MarkedRegionAbs.projMarked, List.filterMap_append] using ih

alias collapse_merge_abs_le := MergeMarkedAbs.projMarked

/-! ## 7. State Collapse (`Collapse`, `CollapseStar`, Figure 48) and Lemma E.4 (`collapse_le`, page 85) -/

/-- Single collapse step `Ω ⇝ Ω'` on a `MarkedState` (Figure 48, page 25 & page 82 of arXiv:2404.02680). -/
inductive Collapse : MarkedState → MarkedState → Prop where
  /-- `Collapse-DupMutBorrow` (Figure 48):
      `A (borrow^m ℓ _)^l (borrow^m ℓ _)^r ⇝ A (borrow^m ℓ _)`. -/
  | dupMutBorrow {Ω : MarkedState} {A : MarkedRegionAbs} {ℓ : Loan} {τ : Ty}
      {mv₀ mv₁ : MarkedVal} {pre mid suf : List MarkedVal}
      (hA : Ω.findAbs? A.absId = some A)
      (hmarks :
        (mv₀ = MarkedVal.left (.borrowMut ℓ (.ignored τ)) ∧
         mv₁ = MarkedVal.right (.borrowMut ℓ (.ignored τ))) ∨
        (mv₀ = MarkedVal.right (.borrowMut ℓ (.ignored τ)) ∧
         mv₁ = MarkedVal.left (.borrowMut ℓ (.ignored τ))))
      (hvals : A.vals = pre ++ [mv₀] ++ mid ++ [mv₁] ++ suf) :
      Collapse Ω
        (Ω.updateAbsVals A.absId
          (pre ++ [MarkedVal.unmarked (.borrowMut ℓ (.ignored τ))] ++ mid ++ suf))

  /-- `Collapse-DupMutLoan` (Figure 48):
      `A (loan^m ℓ)^l (loan^m ℓ)^r ⇝ A (loan^m ℓ)`. -/
  | dupMutLoan {Ω : MarkedState} {A : MarkedRegionAbs} {ℓ : Loan} {τ : Ty}
      {mv₀ mv₁ : MarkedVal} {pre mid suf : List MarkedVal}
      (hA : Ω.findAbs? A.absId = some A)
      (hmarks :
        (mv₀ = MarkedVal.left (.loanMut ℓ τ) ∧ mv₁ = MarkedVal.right (.loanMut ℓ τ)) ∨
        (mv₀ = MarkedVal.right (.loanMut ℓ τ) ∧ mv₁ = MarkedVal.left (.loanMut ℓ τ)))
      (hvals : A.vals = pre ++ [mv₀] ++ mid ++ [mv₁] ++ suf) :
      Collapse Ω
        (Ω.updateAbsVals A.absId
          (pre ++ [MarkedVal.unmarked (.loanMut ℓ τ)] ++ mid ++ suf))

  /-- `Collapse-DupSharedBorrow` (Figure 48):
      `A (borrow^s ℓ)^l (borrow^s ℓ)^r ⇝ A (borrow^s ℓ)`. -/
  | dupSharedBorrow {Ω : MarkedState} {A : MarkedRegionAbs} {ℓ : Loan}
      {mv₀ mv₁ : MarkedVal} {pre mid suf : List MarkedVal}
      (hA : Ω.findAbs? A.absId = some A)
      (hmarks :
        (mv₀ = MarkedVal.left (.borrowShr ℓ) ∧ mv₁ = MarkedVal.right (.borrowShr ℓ)) ∨
        (mv₀ = MarkedVal.right (.borrowShr ℓ) ∧ mv₁ = MarkedVal.left (.borrowShr ℓ)))
      (hvals : A.vals = pre ++ [mv₀] ++ mid ++ [mv₁] ++ suf) :
      Collapse Ω
        (Ω.updateAbsVals A.absId
          (pre ++ [MarkedVal.unmarked (.borrowShr ℓ)] ++ mid ++ suf))

  /-- `Collapse-DupSharedLoan-Same`:
      `A (loan^s ℓ v)^l (loan^s ℓ v)^r ⇝ A (loan^s ℓ v)` when both branches have the same shared value `v`. -/
  | dupSharedLoanSame {Ω : MarkedState} {A : MarkedRegionAbs} {ℓ : Loan} {v : Val}
      {mv₀ mv₁ : MarkedVal} {pre mid suf : List MarkedVal}
      (hA : Ω.findAbs? A.absId = some A)
      (hmarks :
        (mv₀ = MarkedVal.left (.loanShr ℓ v) ∧ mv₁ = MarkedVal.right (.loanShr ℓ v)) ∨
        (mv₀ = MarkedVal.right (.loanShr ℓ v) ∧ mv₁ = MarkedVal.left (.loanShr ℓ v)))
      (hvals : A.vals = pre ++ [mv₀] ++ mid ++ [mv₁] ++ suf) :
      Collapse Ω
        (Ω.updateAbsVals A.absId
          (pre ++ [MarkedVal.unmarked (.loanShr ℓ v)] ++ mid ++ suf))

  /-- `Collapse-DupSharedLoan` (Figure 48):
      `A (loan^s ℓ v₀)^l (loan^s ℓ v₁)^r ⇝ A (loan^s ℓ σ)` when `v₀, v₁` are plain and `σ` is fresh. -/
  | dupSharedLoanSym {Ω : MarkedState} {A : MarkedRegionAbs} {ℓ : Loan} {v₀ v₁ : Val}
      (σ : SymId) (τ : Ty) {pre suf : List MarkedVal}
      (hA : Ω.findAbs? A.absId = some A)
      (hvals : A.vals = pre ++ [MarkedVal.left (.loanShr ℓ v₀), MarkedVal.right (.loanShr ℓ v₁)] ++ suf)
      (hplain₀ : v₀.isPlainVal = Bool.true)
      (hplain₁ : v₁.isPlainVal = Bool.true)
      (hfresh_l : (Ω.projMarked .left).FreshSym σ)
      (hfresh_r : (Ω.projMarked .right).FreshSym σ)
      (hsize₀ : v₀.sizeof = τ.sizeof := by rfl)
      (hsize₁ : v₁.sizeof = τ.sizeof := by rfl) :
      Collapse Ω
        (Ω.updateAbsVals A.absId
          (pre ++ [MarkedVal.unmarked (.loanShr ℓ (.sym σ τ))] ++ suf))

  /-- `Collapse-MergeAbs` (Figure 48):
      `A₀, A₁ ⇝ A` when `⊢ A₀ ⋈ A₁ = A`. -/
  | mergeAbs {Ω : MarkedState} {A₀ A₁ A : MarkedRegionAbs}
      (hA₀ : Ω.findAbs? A₀.absId = some A₀)
      (hA₁ : Ω.findAbs? A₁.absId = some A₁)
      (hne : A₀.absId ≠ A₁.absId)
      (hmerge : MergeMarkedAbs A₀ A₁ A) :
      Collapse Ω (((Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A)

  /-- `Collapse-ClearEmptyAbs`: removes an empty region abstraction `A {}` (`A.vals = []`). -/
  | clearEmptyAbs {Ω : MarkedState} {A : MarkedRegionAbs}
      (hA : Ω.findAbs? A.absId = some A)
      (hempty : A.vals = []) :
      Collapse Ω (Ω.removeAbs A.absId)

/-- Reflexive-transitive closure `Ω ⇝* Ω'` of `Collapse` (Section 5, Theorem 5.1). -/
inductive CollapseStar : MarkedState → MarkedState → Prop where
  | refl (Ω : MarkedState) : CollapseStar Ω Ω
  | step {Ω₀ Ω₁ Ω₂ : MarkedState} (h₁ : Collapse Ω₀ Ω₁) (h₂ : CollapseStar Ω₁ Ω₂) :
      CollapseStar Ω₀ Ω₂

namespace CollapseStar

theorem single {Ω₀ Ω₁ : MarkedState} (h : Collapse Ω₀ Ω₁) : CollapseStar Ω₀ Ω₁ :=
  .step h (.refl Ω₁)

theorem trans {Ω₀ Ω₁ Ω₂ : MarkedState} (h₁ : CollapseStar Ω₀ Ω₁) (h₂ : CollapseStar Ω₁ Ω₂) :
    CollapseStar Ω₀ Ω₂ := by
  induction h₁ with
  | refl _ => exact h₂
  | step s _ ih => exact .step s (ih h₂)

end CollapseStar

/-! ### Helper Lemmas for Lemma E.4 (`Collapse.preserves_rel`) -/

private theorem perm_append_singleton (v : Val) (xs : List Val) :
    (xs ++ [v]).Perm (v :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl [v]
  | cons x xs ih => exact (ih.cons x).trans (List.Perm.swap v x xs)

private theorem collapse_dup_preserves_rel {Ω : MarkedState} {A : MarkedRegionAbs} {v : Val}
    {mv₀ mv₁ : MarkedVal} {pre mid suf : List MarkedVal}
    (hA : Ω.findAbs? A.absId = some A)
    (hmarks :
      (mv₀ = MarkedVal.left v ∧ mv₁ = MarkedVal.right v) ∨
      (mv₀ = MarkedVal.right v ∧ mv₁ = MarkedVal.left v))
    (hvals : A.vals = pre ++ [mv₀] ++ mid ++ [mv₁] ++ suf)
    (m : JoinSide) :
    StateRel (Ω.projMarked m)
      ((Ω.updateAbsVals A.absId (pre ++ [MarkedVal.unmarked v] ++ mid ++ suf)).projMarked m) := by
  rw [MarkedState.projMarked_updateAbsVals]
  have hfind_m : (Ω.projMarked m).findAbs? (A.projMarked m).absId = some (A.projMarked m) := by
    simp [MarkedState.findAbs?_projMarked, hA]
  apply StateRel.absPerm hfind_m
  let pre_m := pre.filterMap (MarkedVal.projMarked m)
  let mid_m := mid.filterMap (MarkedVal.projMarked m)
  let suf_m := suf.filterMap (MarkedVal.projMarked m)
  rcases hmarks with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases m with
    | left =>
      have h₁ : (A.projMarked .left).vals = pre_m ++ (v :: mid_m) ++ suf_m := by
        simp [MarkedRegionAbs.projMarked, hvals, List.filterMap_append, pre_m, mid_m, suf_m]
      have h₂ : (pre ++ [MarkedVal.unmarked v] ++ mid ++ suf).filterMap (MarkedVal.projMarked .left) =
          pre_m ++ (v :: mid_m) ++ suf_m := by
        simp [List.filterMap_append, pre_m, mid_m, suf_m]
      rw [h₁, h₂]
    | right =>
      have h₁ : (A.projMarked .right).vals = pre_m ++ (mid_m ++ [v]) ++ suf_m := by
        simp [MarkedRegionAbs.projMarked, hvals, List.filterMap_append, pre_m, mid_m, suf_m]
      have h₂ : (pre ++ [MarkedVal.unmarked v] ++ mid ++ suf).filterMap (MarkedVal.projMarked .right) =
          pre_m ++ (v :: mid_m) ++ suf_m := by
        simp [List.filterMap_append, pre_m, mid_m, suf_m]
      rw [h₁, h₂]
      exact ((perm_append_singleton v mid_m).append_left pre_m).append_right suf_m
  · cases m with
    | left =>
      have h₁ : (A.projMarked .left).vals = pre_m ++ (mid_m ++ [v]) ++ suf_m := by
        simp [MarkedRegionAbs.projMarked, hvals, List.filterMap_append, pre_m, mid_m, suf_m]
      have h₂ : (pre ++ [MarkedVal.unmarked v] ++ mid ++ suf).filterMap (MarkedVal.projMarked .left) =
          pre_m ++ (v :: mid_m) ++ suf_m := by
        simp [List.filterMap_append, pre_m, mid_m, suf_m]
      rw [h₁, h₂]
      exact ((perm_append_singleton v mid_m).append_left pre_m).append_right suf_m
    | right =>
      have h₁ : (A.projMarked .right).vals = pre_m ++ (v :: mid_m) ++ suf_m := by
        simp [MarkedRegionAbs.projMarked, hvals, List.filterMap_append, pre_m, mid_m, suf_m]
      have h₂ : (pre ++ [MarkedVal.unmarked v] ++ mid ++ suf).filterMap (MarkedVal.projMarked .right) =
          pre_m ++ (v :: mid_m) ++ suf_m := by
        simp [List.filterMap_append, pre_m, mid_m, suf_m]
      rw [h₁, h₂]

private theorem getElem?_append_singleton_append (pre suf : List Val) (x : Val) :
    (pre ++ [x] ++ suf)[pre.length]? = some x := by
  induction pre with
  | nil => rfl
  | cons hd tl ih => simp [List.cons_append, ih]

private theorem set_append_singleton_append (pre suf : List Val) (x y : Val) :
    (pre ++ [x] ++ suf).set pre.length y = pre ++ [y] ++ suf := by
  induction pre with
  | nil => rfl
  | cons hd tl ih => simp [List.cons_append, List.set, ih]

private theorem length_lt_append_singleton_append (pre suf : List Val) (x : Val) :
    pre.length < (pre ++ [x] ++ suf).length := by
  simp; omega

/-- **Lemma E.4 (`Collapse.preserves_rel` / `collapse_le`, Appendix E.2, page 85 of arXiv:2404.02680)**:
    If `Ω ⇝ Ω'` (`Collapse Ω Ω'`), then for both projections `m ∈ {.left, .right}`,
    `StateRel (Ω.projMarked m) (Ω'.projMarked m)` (`proj_marked m Ω ≤ proj_marked m Ω'`). -/
theorem Collapse.preserves_rel {Ω Ω' : MarkedState} (hcol : Collapse Ω Ω') (m : JoinSide) :
    StateRel (Ω.projMarked m) (Ω'.projMarked m) := by
  cases hcol with
  | dupMutBorrow hA hmarks hvals =>
    exact collapse_dup_preserves_rel hA hmarks hvals m
  | dupMutLoan hA hmarks hvals =>
    exact collapse_dup_preserves_rel hA hmarks hvals m
  | dupSharedBorrow hA hmarks hvals =>
    exact collapse_dup_preserves_rel hA hmarks hvals m
  | dupSharedLoanSame hA hmarks hvals =>
    exact collapse_dup_preserves_rel hA hmarks hvals m
  | @dupSharedLoanSym Ω A ℓ v₀ v₁ σ τ pre suf hA hvals hplain₀ hplain₁ hfresh_l hfresh_r hsize₀ hsize₁ =>
    rw [MarkedState.projMarked_updateAbsVals]
    have hfind_m : (Ω.projMarked m).findAbs? A.absId = some (A.projMarked m) := by
      simp [MarkedState.findAbs?_projMarked, hA]
    let pre_m := pre.filterMap (MarkedVal.projMarked m)
    let suf_m := suf.filterMap (MarkedVal.projMarked m)
    cases m with
    | left =>
      have hvals_l : (A.projMarked .left).vals = pre_m ++ [.loanShr ℓ v₀] ++ suf_m := by
        simp [MarkedRegionAbs.projMarked, hvals, List.filterMap_append, pre_m, suf_m]
      have hvals'_l : (pre ++ [MarkedVal.unmarked (.loanShr ℓ (.sym σ τ))] ++ suf).filterMap (MarkedVal.projMarked .left) =
          pre_m ++ [.loanShr ℓ (.sym σ τ)] ++ suf_m := by
        simp [List.filterMap_append, pre_m, suf_m]
      rw [hvals'_l]
      have hlook : (Ω.projMarked .left).lookup (.step (.abs A.absId pre_m.length) .loanShr) = some v₀ := by
        simp [State.lookup, hfind_m, hvals_l, getElem?_append_singleton_append]
      have hupd : (Ω.projMarked .left).update (.step (.abs A.absId pre_m.length) .loanShr) (.sym σ τ) =
          some ((Ω.projMarked .left).updateAbsVals A.absId (pre_m ++ [.loanShr ℓ (.sym σ τ)] ++ suf_m)) := by
        simp [State.update, State.lookup, hfind_m, hvals_l,
          getElem?_append_singleton_append, length_lt_append_singleton_append,
          set_append_singleton_append]
      exact StateRel.toSymbolic hlook hplain₀ hfresh_l hupd hsize₀
    | right =>
      have hvals_r : (A.projMarked .right).vals = pre_m ++ [.loanShr ℓ v₁] ++ suf_m := by
        simp [MarkedRegionAbs.projMarked, hvals, List.filterMap_append, pre_m, suf_m]
      have hvals'_r : (pre ++ [MarkedVal.unmarked (.loanShr ℓ (.sym σ τ))] ++ suf).filterMap (MarkedVal.projMarked .right) =
          pre_m ++ [.loanShr ℓ (.sym σ τ)] ++ suf_m := by
        simp [List.filterMap_append, pre_m, suf_m]
      rw [hvals'_r]
      have hlook : (Ω.projMarked .right).lookup (.step (.abs A.absId pre_m.length) .loanShr) = some v₁ := by
        simp [State.lookup, hfind_m, hvals_r, getElem?_append_singleton_append]
      have hupd : (Ω.projMarked .right).update (.step (.abs A.absId pre_m.length) .loanShr) (.sym σ τ) =
          some ((Ω.projMarked .right).updateAbsVals A.absId (pre_m ++ [.loanShr ℓ (.sym σ τ)] ++ suf_m)) := by
        simp [State.update, State.lookup, hfind_m, hvals_r,
          getElem?_append_singleton_append, length_lt_append_singleton_append,
          set_append_singleton_append]
      exact StateRel.toSymbolic hlook hplain₁ hfresh_r hupd hsize₁
  | mergeAbs hA₀ hA₁ hne hmerge =>
    rw [MarkedState.projMarked_pushAbs, MarkedState.projMarked_removeAbs, MarkedState.projMarked_removeAbs]
    have hA₀' : (Ω.projMarked m).findAbs? (A₀.projMarked m).absId = some (A₀.projMarked m) := by
      simp [MarkedState.findAbs?_projMarked, hA₀]
    have hA₁' : (Ω.projMarked m).findAbs? (A₁.projMarked m).absId = some (A₁.projMarked m) := by
      simp [MarkedState.findAbs?_projMarked, hA₁]
    exact StateRel.mergeAbs hA₀' hA₁' hne (hmerge.projMarked m)
  | clearEmptyAbs hA hempty =>
    rw [MarkedState.projMarked_removeAbs]
    have hA' : (Ω.projMarked m).findAbs? (A.projMarked m).absId = some (A.projMarked m) := by
      simp [MarkedState.findAbs?_projMarked, hA]
    have hempty' : (A.projMarked m).vals = [] := by
      simp [MarkedRegionAbs.projMarked, hempty]
    exact StateRel.clearAbs hA' hempty'

alias collapse_le := Collapse.preserves_rel

/-- Multi-step collapse `Ω ⇝* Ω'` preserves `StateRel` on both projections `m ∈ {.left, .right}`. -/
theorem CollapseStar.preserves_rel {Ω Ω' : MarkedState} (hcol : CollapseStar Ω Ω') (m : JoinSide) :
    StateRel (Ω.projMarked m) (Ω'.projMarked m) := by
  induction hcol with
  | refl Ω => exact StateRel.refl (Ω.projMarked m)
  | step h₁ _ ih => exact StateRel.trans (h₁.preserves_rel m) ih

/-! ## 8. Theorem 5.1 (`join_collapse_le`, Section 5, page 25 & Appendix E.2, page 85) -/

/-- **Theorem 5.1 (`join_collapse_le`, Section 5, page 25 & Appendix E.2, page 85 of arXiv:2404.02680)**:
    If `⊢ Ω_l ⊔ Ω_r ⇝ Ω_j` (`JoinState Ω_l Ω_r Ω_j`), `Ω_j ⇝* Ω_c` (`CollapseStar Ω_j Ω_c`),
    and there is no marked value remaining in `Ω_c` (`Ω_c.hasNoMarks = Bool.true`), then
    `Ω_l ≤ Ω_c.toState` and `Ω_r ≤ Ω_c.toState` (`StateRel Ω_l Ω_c.toState ∧ StateRel Ω_r Ω_c.toState`). -/
theorem join_collapse_le {Ω_l Ω_r : State} {Ω_j Ω_c : MarkedState}
    (hjoin : JoinState Ω_l Ω_r Ω_j)
    (hcol : CollapseStar Ω_j Ω_c)
    (hnoMarks : Ω_c.hasNoMarks = Bool.true) :
    StateRel Ω_l Ω_c.toState ∧ StateRel Ω_r Ω_c.toState := by
  obtain ⟨hjoin_l, hjoin_r⟩ := hjoin.preserves_rel
  have hcol_l := hcol.preserves_rel .left
  have hcol_r := hcol.preserves_rel .right
  rw [MarkedState.projMarked_eq_toState_of_hasNoMarks hnoMarks .left] at hcol_l
  rw [MarkedState.projMarked_eq_toState_of_hasNoMarks hnoMarks .right] at hcol_r
  exact ⟨StateRel.trans hjoin_l hcol_l, StateRel.trans hjoin_r hcol_r⟩

end LeanDev.LLBCSharp
