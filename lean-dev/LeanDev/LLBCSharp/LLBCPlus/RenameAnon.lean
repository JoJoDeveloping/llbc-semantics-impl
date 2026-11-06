import LeanDev.LLBCSharp.Basic.Semantics

namespace LeanDev.LLBCSharp

/-! ## Canonical Size-Matching Type (`Ty.ofSize`), Fresh Named Variables, and `ValStateRel` -/

/-- Canonical type of a given positive size in memory cells. -/
def Ty.ofSize : Nat → Ty
  | 0 | 1 => .int
  | n + 2 => .pair .int (Ty.ofSize (n + 1))

theorem Ty.sizeof_ofSize {n : Nat} (hn : 1 ≤ n) : (Ty.ofSize n).sizeof = n := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ k =>
      simp only [Ty.ofSize, Ty.sizeof]
      have hk := ih (by omega)
      omega

theorem Val.sizeof_ofSize (v : Val) : v.sizeof = (Ty.ofSize v.sizeof).sizeof :=
  (Ty.sizeof_ofSize v.sizeof_pos).symm

theorem State.fresh_of_freshVarShift_le {Ω : State} {k : Nat} (hle : Ω.freshVarShift ≤ k) (x : Var) :
    Ω (.var (shiftVar k x)) = none := by
  cases h : Ω (.var (shiftVar k x)) with
  | none => rfl
  | some v =>
    have hlen := (Ω.freshVarShift_le_iff k).mp hle (shiftVar k x) (by simp [h])
    rw [shiftVar_length] at hlen
    omega

/-- Given two states `Ω₁`, `Ω₂` and a variable `avoid : Var`, there exists a fresh variable `x ≠ avoid`
    with `Ω₁ (.var x) = none` and `Ω₂ (.var x) = none`. -/
theorem State.exists_fresh_var_ne (Ω₁ Ω₂ : State) (avoid : Var) :
    ∃ x : Var, x ≠ avoid ∧ Ω₁ (.var x) = none ∧ Ω₂ (.var x) = none := by
  let k := max Ω₁.freshVarShift (max Ω₂.freshVarShift (avoid.toList.length + 1))
  refine ⟨shiftVar k "_tmp", ?_, ?_, ?_⟩
  · intro heq
    have hlen := congrArg (fun s : String => s.toList.length) heq
    rw [shiftVar_length] at hlen
    have hk : avoid.toList.length + 1 ≤ k :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    omega
  · exact State.fresh_of_freshVarShift_le (Nat.le_max_left _ _) "_tmp"
  · exact State.fresh_of_freshVarShift_le
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) "_tmp"

theorem State.erase_set_comm (Ω : State) {id₁ id₂ : Ident} (v : Val) (hne : id₁ ≠ id₂) :
    (Ω.set id₁ v).erase id₂ = (Ω.erase id₂).set id₁ v := by
  apply State.ext
  · intro id'
    simp only [State.set_apply, State.erase_apply]
    by_cases h₁ : id' == id₁ <;> by_cases h₂ : id' == id₂
    · have e₁ := eq_of_beq h₁
      have e₂ := eq_of_beq h₂
      exact False.elim (hne (e₁.symm.trans e₂))
    · simp [h₁, h₂]
    · simp [h₁, h₂]
    · simp [h₁, h₂]
  · rfl

/-- Any anonymous variable `.unnamed u` holding a value `v` with no loans or borrows
    (such as `.bot τ`) can be erased via `StateRel.toAbs` with `ToAbs.empty`. -/
theorem StateRel.erase_unnamed_of_hasNoLoansOrBorrows {Ω : State} {u : Unnamed} {v : Val}
    (hlook : Ω (.unnamed u) = some v) (hplain : v.hasNoLoansOrBorrows = Bool.true) :
    StateRel Ω (Ω.erase (.unnamed u)) := by
  have h := StateRel.toAbs hlook (ToAbs.empty hplain) List.nodup_nil (by intro A hA; nomatch hA)
  have heq : (Ω.erase (.unnamed u)).pushAbsList [] = Ω.erase (.unnamed u) := by
    cases Ω; simp [State.pushAbsList, State.erase]
  rwa [heq] at h

/-- Any anonymous binding `_u₁ ↦ v` where `v` has no outer loans (`v.hasOuterLoan = false`)
    can be renamed to any other fresh anonymous binding `_u₂ ↦ v` via `StateRel.moveValue` + `StateRel.toAbs`. -/
theorem StateRel.rename_unnamed {Ω : State} {u₁ u₂ : Unnamed} {v : Val}
    (hu₁ : Ω (.unnamed u₁) = none) (hu₂ : Ω (.unnamed u₂) = none)
    (hnoOuter : v.hasOuterLoan = Bool.false) :
    StateRel (Ω.set (.unnamed u₁) v) (Ω.set (.unnamed u₂) v) := by
  by_cases heq : u₁ = u₂
  · subst heq; exact StateRel.refl _
  · have hne : Ident.unnamed u₁ ≠ .unnamed u₂ := fun h => heq (Ident.unnamed.inj h)
    cases hbot : v.isBot with
    | true =>
      obtain ⟨τ₀, rfl⟩ : ∃ τ₀, v = .bot τ₀ := by
        cases v <;> simp [Val.isBot] at hbot; exact ⟨_, rfl⟩
      have hlook₁ : (Ω.set (.unnamed u₁) (.bot τ₀)) (.unnamed u₁) = some (.bot τ₀) :=
        Ω.set_self (.unnamed u₁) (.bot τ₀)
      have hstep₁ := StateRel.erase_unnamed_of_hasNoLoansOrBorrows hlook₁ rfl
      rw [State.erase_set_of_none hu₁] at hstep₁
      exact StateRel.trans hstep₁ (StateRel.anonValue hu₂ rfl)
    | false =>
      let τ := v.ty
      have hlook₁ : (Ω.set (.unnamed u₁) v).lookup (.id (.unnamed u₁)) = some v :=
        Ω.set_self (.unnamed u₁) v
      have hupd₁ : (Ω.set (.unnamed u₁) v).update (.id (.unnamed u₁)) (.bot τ) =
          some (Ω.set (.unnamed u₁) (.bot τ)) := by
        simp [State.update, State.set_set_self]
      have hfresh₂ : (Ω.set (.unnamed u₁) (.bot τ)) (.unnamed u₂) = none := by
        rw [State.set_ne _ _ hne.symm, hu₂]
      have hstep₁ : StateRel (Ω.set (.unnamed u₁) v) ((Ω.set (.unnamed u₁) (.bot τ)).set (.unnamed u₂) v) :=
        StateRel.moveValue hlook₁ hnoOuter rfl rfl hupd₁ hfresh₂ v.sizeof_ty.symm hbot
          (eqUpToRegions_stateValTy_of_ty_eq _ rfl)
      have hlook_bot : ((Ω.set (.unnamed u₁) (.bot τ)).set (.unnamed u₂) v) (.unnamed u₁) = some (.bot τ) := by
        rw [State.set_ne _ _ hne, State.set_self]
      have hstep₂ : StateRel ((Ω.set (.unnamed u₁) (.bot τ)).set (.unnamed u₂) v)
          (((Ω.set (.unnamed u₁) (.bot τ)).set (.unnamed u₂) v).erase (.unnamed u₁)) :=
        StateRel.erase_unnamed_of_hasNoLoansOrBorrows hlook_bot rfl
      have herase_eq : (((Ω.set (.unnamed u₁) (.bot τ)).set (.unnamed u₂) v).erase (.unnamed u₁)) =
          Ω.set (.unnamed u₂) v := by
        rw [State.erase_set_comm _ _ hne.symm, State.erase_set_of_none hu₁]
      rw [herase_eq] at hstep₂
      exact StateRel.trans hstep₁ hstep₂

theorem ValStateRel.var_eq_none_iff {v_l : Val} {Ω_l : State} {v_r : Val} {Ω_r : State}
    (hrel : ValStateRel v_l Ω_l v_r Ω_r) (x : Var) :
    Ω_l (.var x) = none ↔ Ω_r (.var x) = none := by
  obtain ⟨x₀, hne, hx₀_l, hx₀_r⟩ := State.exists_fresh_var_ne Ω_l Ω_r x
  have hrel_x₀ := hrel x₀ hx₀_l hx₀_r
  have hiff := hrel_x₀.var_eq_none_iff x
  have hne_id : Ident.var x ≠ .var x₀ := fun h => hne (Ident.var.inj h).symm
  rwa [State.set_ne _ _ hne_id, State.set_ne _ _ hne_id] at hiff

theorem ValStateRel.trans {v₁ : Val} {Ω₁ : State} {v₂ : Val} {Ω₂ : State} {v₃ : Val} {Ω₃ : State}
    (h₁ : ValStateRel v₁ Ω₁ v₂ Ω₂) (h₂ : ValStateRel v₂ Ω₂ v₃ Ω₃) :
    ValStateRel v₁ Ω₁ v₃ Ω₃ := by
  intro x hx₁ hx₃
  have hx₂ : Ω₂ (.var x) = none := (h₁.var_eq_none_iff x).mp hx₁
  exact StateRel.trans (h₁ x hx₁ hx₂) (h₂ x hx₂ hx₃)

/-! ## Renaming a Fresh Named Variable `x` to a Fresh Anonymous Variable `_u` Across `StateRel` -/

/-- Rename `.var x` to `.unnamed u`, leaving all other identifiers unchanged. -/
def Ident.renameVarToUnnamed (x : Var) (u : Unnamed) : Ident → Ident
  | .var x' => if x' == x then .unnamed u else .var x'
  | .unnamed u' => .unnamed u'

/-- Rename `.id (.var x)` to `.id (.unnamed u)` at the root of a `Hole`. -/
def Hole.renameVarToUnnamed (x : Var) (u : Unnamed) : Hole → Hole
  | .id i => .id (i.renameVarToUnnamed x u)
  | .abs absId idx => .abs absId idx
  | .step h δ => .step (h.renameVarToUnnamed x u) δ

@[simp]
theorem Hole.insideAbs_renameVarToUnnamed (x : Var) (u : Unnamed) (h : Hole) :
    (h.renameVarToUnnamed x u).insideAbs = h.insideAbs := by
  induction h <;> simp [Hole.renameVarToUnnamed, Hole.insideAbs, *]

@[simp]
theorem Hole.insideBorrowedValue_renameVarToUnnamed (x : Var) (u : Unnamed) (h : Hole) :
    (h.renameVarToUnnamed x u).insideBorrowedValue = h.insideBorrowedValue := by
  induction h <;> simp [Hole.renameVarToUnnamed, Hole.insideBorrowedValue, *]

@[simp]
theorem Hole.insideSharedValue_renameVarToUnnamed (x : Var) (u : Unnamed) (h : Hole) :
    (h.renameVarToUnnamed x u).insideSharedValue = h.insideSharedValue := by
  induction h <;> simp [Hole.renameVarToUnnamed, Hole.insideSharedValue, *]

/-- Move any binding at `.var x` in `Ω` to `.unnamed u` (and erase `.var x`). -/
def State.renameVarToUnnamed (x : Var) (u : Unnamed) (Ω : State) : State :=
  { env := match Ω (.var x) with
           | none => Ω.env
           | some v => ((Ω.erase (.var x)).set (.unnamed u) v).env
    abs := Ω.abs }

@[simp]
theorem State.renameVarToUnnamed_abs (x : Var) (u : Unnamed) (Ω : State) :
    (Ω.renameVarToUnnamed x u).abs = Ω.abs := rfl

@[simp]
theorem State.findAbs?_renameVarToUnnamed (x : Var) (u : Unnamed) (Ω : State) (absId : AbsId) :
    (Ω.renameVarToUnnamed x u).findAbs? absId = Ω.findAbs? absId := rfl

@[simp]
theorem State.renameVarToUnnamed_apply (x : Var) (u : Unnamed) (Ω : State) (id : Ident) :
    (Ω.renameVarToUnnamed x u) id =
      match Ω (.var x) with
      | none => Ω id
      | some v => if id == .unnamed u then some v else if id == .var x then none else Ω id := by
  unfold State.renameVarToUnnamed
  cases Ω (.var x) with
  | none => rfl
  | some v =>
    change ((Ω.erase (.var x)).set (.unnamed u) v) id = _
    simp

theorem State.renameVarToUnnamed_set_var_self {Ω : State} {x : Var} {u : Unnamed}
    (hx : Ω (.var x) = none) (v : Val) :
    (Ω.set (.var x) v).renameVarToUnnamed x u = Ω.set (.unnamed u) v := by
  apply State.ext
  · intro id'
    simp only [State.renameVarToUnnamed_apply, State.set_apply, beq_self_eq_true, ↓reduceIte]
    by_cases h₁ : id' == .unnamed u <;> by_cases h₂ : id' == .var x
    · simp [h₁]
    · simp [h₁]
    · have e₂ := eq_of_beq h₂; subst e₂; simp [h₁, hx]
    · simp [h₁, h₂]
  · rfl

theorem State.renameVarToUnnamed_apply_of_ne_unnamed {Ω : State} {x : Var} {u : Unnamed}
    (hu : Ω (.unnamed u) = none) {id : Ident} (hne : id ≠ .unnamed u) :
    (Ω.renameVarToUnnamed x u) (id.renameVarToUnnamed x u) = Ω id := by
  rw [State.renameVarToUnnamed_apply]
  cases hx : Ω (.var x) with
  | none =>
    cases id with
    | var x' =>
      by_cases h : x' == x
      · have heq := eq_of_beq h; subst heq
        simp [Ident.renameVarToUnnamed, hu, hx]
      · simp [Ident.renameVarToUnnamed, h]
    | unnamed u' => rfl
  | some v =>
    cases id with
    | var x' =>
      by_cases h : x' == x
      · have heq := eq_of_beq h; subst heq
        simp [Ident.renameVarToUnnamed, hx]
      · have hne_x : (Ident.var x' == .var x) = Bool.false := by simpa using h
        simp [Ident.renameVarToUnnamed, h, hne_x]
    | unnamed u' =>
      have hne_u : (Ident.unnamed u' == .unnamed u) = Bool.false := beq_false_of_ne hne
      simp [Ident.renameVarToUnnamed, hne_u]

theorem State.renameVarToUnnamed_apply_unnamed_ne {Ω : State} (x : Var) {u u₀ : Unnamed}
    (hne : u₀ ≠ u) :
    (Ω.renameVarToUnnamed x u) (.unnamed u₀) = Ω (.unnamed u₀) := by
  rw [State.renameVarToUnnamed_apply]
  cases Ω (.var x) with
  | none => rfl
  | some v =>
    have hne_u : (Ident.unnamed u₀ == .unnamed u) = Bool.false :=
      beq_false_of_ne (fun h => hne (Ident.unnamed.inj h))
    simp [hne_u]

theorem State.renameVarToUnnamed_set_of_ne_unnamed {Ω : State} {x : Var} {u : Unnamed}
    {id : Ident} (hne : id ≠ .unnamed u) (w : Val) :
    (Ω.set id w).renameVarToUnnamed x u =
      (Ω.renameVarToUnnamed x u).set (id.renameVarToUnnamed x u) w := by
  apply State.ext
  · intro id'
    simp only [State.renameVarToUnnamed_apply, State.set_apply]
    cases id with
    | var x' =>
      by_cases h : x' == x
      · have heq := eq_of_beq h; subst heq
        simp only [Ident.renameVarToUnnamed, beq_self_eq_true, ↓reduceIte]
        cases hx : Ω (.var x') with
        | none =>
          by_cases h₁ : id' == .unnamed u <;> by_cases h₂ : id' == .var x'
          · simp [h₁]
          · simp [h₁]
          · have e₂ := eq_of_beq h₂; subst e₂; simp [h₁, hx]
          · simp [h₁, h₂]
        | some v =>
          by_cases h₁ : id' == .unnamed u <;> by_cases h₂ : id' == .var x'
          · simp [h₁]
          · simp [h₁]
          · simp [h₁, h₂]
          · simp [h₁, h₂]
      · have hne_x : (Ident.var x == .var x') = Bool.false :=
          beq_false_of_ne (fun heq => by cases heq; exact h (beq_self_eq_true x))
        simp only [Ident.renameVarToUnnamed, h, Bool.false_eq_true, ↓reduceIte, hne_x]
        cases Ω (.var x) with
        | none => rfl
        | some v =>
          by_cases h₁ : id' == .var x' <;> by_cases h₂ : id' == .unnamed u
          · have e₁ := eq_of_beq h₁; subst e₁; simp at h₂
          · have e₁ := eq_of_beq h₁; subst e₁
            have hne' : (Ident.var x' == .var x) = Bool.false := by simpa using h
            simp [hne']
          · simp [h₁, h₂]
          · simp [h₁, h₂]
    | unnamed u' =>
      simp only [Ident.renameVarToUnnamed]
      have hne_vx : (Ident.var x == .unnamed u') = Bool.false := rfl
      rw [hne_vx]
      cases Ω (.var x) with
      | none => rfl
      | some v =>
        by_cases h₁ : id' == .unnamed u' <;> by_cases h₂ : id' == .unnamed u
        · have e₁ := eq_of_beq h₁
          have e₂ := eq_of_beq h₂
          exact False.elim (hne (e₁.symm.trans e₂))
        · have e₁ := eq_of_beq h₁; subst e₁; simp [h₂]
        · simp [h₁, h₂]
        · simp [h₁, h₂]
  · rfl

theorem State.renameVarToUnnamed_erase_unnamed_ne {Ω : State} (x : Var) {u u₀ : Unnamed}
    (hne : u₀ ≠ u) :
    (Ω.erase (.unnamed u₀)).renameVarToUnnamed x u =
      (Ω.renameVarToUnnamed x u).erase (.unnamed u₀) := by
  apply State.ext
  · intro id'
    simp only [State.renameVarToUnnamed_apply, State.erase_apply]
    have hne_vx : (Ident.var x == .unnamed u₀) = Bool.false := rfl
    rw [hne_vx]
    cases Ω (.var x) with
    | none => rfl
    | some v =>
      by_cases h₁ : id' == .unnamed u₀ <;> by_cases h₂ : id' == .unnamed u
      · have e₁ := eq_of_beq h₁
        have e₂ := eq_of_beq h₂
        exact False.elim (hne (Ident.unnamed.inj (e₁.symm.trans e₂)))
      · simp [h₁, h₂]
      · simp [h₁, h₂]
      · simp [h₁, h₂]
  · rfl

theorem State.renameVarToUnnamed_pushAbs (x : Var) (u : Unnamed) (Ω : State) (A : RegionAbs) :
    (Ω.pushAbs A).renameVarToUnnamed x u = (Ω.renameVarToUnnamed x u).pushAbs A := rfl

theorem State.renameVarToUnnamed_pushAbsList (x : Var) (u : Unnamed) (Ω : State) (As : List RegionAbs) :
    (Ω.pushAbsList As).renameVarToUnnamed x u = (Ω.renameVarToUnnamed x u).pushAbsList As := rfl

theorem State.renameVarToUnnamed_removeAbs (x : Var) (u : Unnamed) (Ω : State) (absId : AbsId) :
    (Ω.removeAbs absId).renameVarToUnnamed x u = (Ω.renameVarToUnnamed x u).removeAbs absId := rfl

theorem State.renameVarToUnnamed_updateAbsVals (x : Var) (u : Unnamed) (Ω : State) (absId : AbsId) (vals' : List Val) :
    (Ω.updateAbsVals absId vals').renameVarToUnnamed x u = (Ω.renameVarToUnnamed x u).updateAbsVals absId vals' := rfl

theorem State.renameVarToUnnamed_substLoan (x : Var) (u : Unnamed) (Ω : State) (ℓ₁ ℓ₀ : Loan) :
    (Ω.substLoan ℓ₁ ℓ₀).renameVarToUnnamed x u = (Ω.renameVarToUnnamed x u).substLoan ℓ₁ ℓ₀ := by
  apply State.ext
  · intro id'
    simp only [State.renameVarToUnnamed_apply, State.substLoan_apply]
    cases hx : Ω (.var x) with
    | none => rfl
    | some v =>
      by_cases h₁ : id' == .unnamed u <;> by_cases h₂ : id' == .var x
      · simp [h₁]
      · simp [h₁]
      · simp [h₁, h₂]
      · simp [h₁, h₂]
  · rfl

theorem State.lookup_renameVarToUnnamed {Ω : State} {x : Var} {u : Unnamed}
    (hu : Ω (.unnamed u) = none) {h : Hole} (hroot : h.root ≠ .id (.unnamed u)) :
    (Ω.renameVarToUnnamed x u).lookup (h.renameVarToUnnamed x u) = Ω.lookup h := by
  induction h with
  | id id =>
    have hne : id ≠ .unnamed u := fun heq => hroot (by simp [Hole.root, heq])
    exact State.renameVarToUnnamed_apply_of_ne_unnamed hu hne
  | abs absId idx =>
    simp [Hole.renameVarToUnnamed, State.lookup]
  | step h₀ δ ih =>
    have hroot₀ : h₀.root ≠ .id (.unnamed u) := hroot
    cases δ <;> simp [Hole.renameVarToUnnamed, State.lookup, ih hroot₀]

theorem State.update_renameVarToUnnamed {Ω Ω' : State} {x : Var} {u : Unnamed}
    (hu : Ω (.unnamed u) = none) {h : Hole} {w : Val}
    (hroot : h.root ≠ .id (.unnamed u)) (hupd : Ω.update h w = some Ω') :
    (Ω.renameVarToUnnamed x u).update (h.renameVarToUnnamed x u) w =
      some (Ω'.renameVarToUnnamed x u) := by
  induction h generalizing w Ω' with
  | id id =>
    have hne : id ≠ .unnamed u := fun heq => hroot (by simp [Hole.root, heq])
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    simp [Hole.renameVarToUnnamed, State.update, State.renameVarToUnnamed_set_of_ne_unnamed hne w]
  | abs absId idx =>
    simp only [Hole.renameVarToUnnamed, State.update, State.findAbs?_renameVarToUnnamed] at hupd ⊢
    cases hA : Ω.findAbs? absId with
    | none => simp [hA] at hupd
    | some A =>
      simp only [hA] at hupd ⊢
      by_cases hlt : idx < A.vals.length
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd ⊢
        subst hupd
        rw [State.renameVarToUnnamed_updateAbsVals]
      · simp [hlt] at hupd
  | step h₀ δ ih =>
    have hroot₀ : h₀.root ≠ .id (.unnamed u) := hroot
    have hlook_eq := State.lookup_renameVarToUnnamed (x := x) hu hroot₀
    cases δ <;> simp only [Hole.renameVarToUnnamed, State.update] at hupd ⊢ <;> rw [hlook_eq]
    · split at hupd <;> try contradiction
      exact ih hroot₀ hupd
    · split at hupd <;> try contradiction
      exact ih hroot₀ hupd
    · split at hupd <;> try contradiction
      exact ih hroot₀ hupd
    · split at hupd <;> try contradiction
      exact ih hroot₀ hupd
    · split at hupd <;> try contradiction
      exact ih hroot₀ hupd
    · split at hupd <;> try contradiction
      exact ih hroot₀ hupd

theorem State.lookupAll_renameVarToUnnamed {Ω : State} {x : Var} {u : Unnamed}
    (hu : Ω (.unnamed u) = none) {hs : List Hole} {v : Val}
    (hlooks : Ω.lookupAll hs v) :
    (Ω.renameVarToUnnamed x u).lookupAll (hs.map (Hole.renameVarToUnnamed x u)) v := by
  intro h' hh'
  rw [List.mem_map] at hh'
  obtain ⟨h, hh, rfl⟩ := hh'
  have hlook := hlooks h hh
  have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hu
  rw [State.lookup_renameVarToUnnamed hu hroot, hlook]

theorem State.updateAll_renameVarToUnnamed {Ω Ω' : State} {x : Var} {u : Unnamed}
    (hu : Ω (.unnamed u) = none) {hs : List Hole} {w : Val}
    (hroots : ∀ h ∈ hs, h.root ≠ .id (.unnamed u))
    (hupds : Ω.updateAll hs w = some Ω') :
    (Ω.renameVarToUnnamed x u).updateAll (hs.map (Hole.renameVarToUnnamed x u)) w =
      some (Ω'.renameVarToUnnamed x u) := by
  induction hs generalizing Ω with
  | nil =>
    simp [State.updateAll] at hupds ⊢
    subst hupds; rfl
  | cons h hs ih =>
    simp only [List.map_cons, State.updateAll] at hupds ⊢
    cases hupd₁ : Ω.update h w with
    | none => simp [hupd₁] at hupds
    | some Ω₁ =>
      simp only [hupd₁] at hupds
      have hroot_h := hroots h (.head hs)
      rw [State.update_renameVarToUnnamed hu hroot_h hupd₁]
      have hu₁ : Ω₁ (.unnamed u) = none := by
        rw [State.update_apply_ne_root hupd₁ hroot_h, hu]
      exact ih hu₁ (fun h' hh' => hroots h' (.tail h hh')) hupds

theorem State.FreshLoan.renameVarToUnnamed {Ω : State} {x : Var} {u : Unnamed} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) :
    (Ω.renameVarToUnnamed x u).FreshLoan ℓ := by
  rintro (⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · rw [State.renameVarToUnnamed_apply] at hlook
    cases hx : Ω (.var x) with
    | none =>
      rw [hx] at hlook
      exact hfresh (Or.inl ⟨id, v, hlook, hcon⟩)
    | some v_x =>
      rw [hx] at hlook
      by_cases h₁ : id == .unnamed u
      · simp [h₁] at hlook; subst hlook
        exact hfresh (Or.inl ⟨.var x, v_x, hx, hcon⟩)
      · by_cases h₂ : id == .var x
        · simp [h₁, h₂] at hlook
        · simp [h₁, h₂] at hlook
          exact hfresh (Or.inl ⟨id, v, hlook, hcon⟩)
  · exact hfresh (Or.inr ⟨A, hA, hcon⟩)

theorem State.FreshSym.renameVarToUnnamed {Ω : State} {x : Var} {u : Unnamed} {σ : SymId}
    (hfresh : Ω.FreshSym σ) :
    (Ω.renameVarToUnnamed x u).FreshSym σ := by
  rintro (⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · rw [State.renameVarToUnnamed_apply] at hlook
    cases hx : Ω (.var x) with
    | none =>
      rw [hx] at hlook
      exact hfresh (Or.inl ⟨id, v, hlook, hcon⟩)
    | some v_x =>
      rw [hx] at hlook
      by_cases h₁ : id == .unnamed u
      · simp [h₁] at hlook; subst hlook
        exact hfresh (Or.inl ⟨.var x, v_x, hx, hcon⟩)
      · by_cases h₂ : id == .var x
        · simp [h₁, h₂] at hlook
        · simp [h₁, h₂] at hlook
          exact hfresh (Or.inl ⟨id, v, hlook, hcon⟩)
  · exact hfresh (Or.inr ⟨A, hA, hcon⟩)

theorem State.FreshAbsId.renameVarToUnnamed {Ω : State} {x : Var} {u : Unnamed} {absId : AbsId}
    (hfresh : Ω.FreshAbsId absId) :
    (Ω.renameVarToUnnamed x u).FreshAbsId absId :=
  hfresh

theorem State.not_containsBorrowShrRes_renameVarToUnnamed {Ω : State} {x : Var} {u : Unnamed} {ℓ : Loan}
    (hno : ¬ Ω.containsBorrowShrRes ℓ) :
    ¬ (Ω.renameVarToUnnamed x u).containsBorrowShrRes ℓ := by
  rintro (⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · rw [State.renameVarToUnnamed_apply] at hlook
    cases hx : Ω (.var x) with
    | none =>
      rw [hx] at hlook
      exact hno (Or.inl ⟨id, v, hlook, hcon⟩)
    | some v_x =>
      rw [hx] at hlook
      by_cases h₁ : id == .unnamed u
      · simp [h₁] at hlook; subst hlook
        exact hno (Or.inl ⟨.var x, v_x, hx, hcon⟩)
      · by_cases h₂ : id == .var x
        · simp [h₁, h₂] at hlook
        · simp [h₁, h₂] at hlook
          exact hno (Or.inl ⟨id, v, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

theorem State.not_containsLoanShr_renameVarToUnnamed {Ω : State} {x : Var} {u : Unnamed} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanShr ℓ) :
    ¬ (Ω.renameVarToUnnamed x u).containsLoanShr ℓ := by
  rintro (⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · rw [State.renameVarToUnnamed_apply] at hlook
    cases hx : Ω (.var x) with
    | none =>
      rw [hx] at hlook
      exact hno (Or.inl ⟨id, v, hlook, hcon⟩)
    | some v_x =>
      rw [hx] at hlook
      by_cases h₁ : id == .unnamed u
      · simp [h₁] at hlook; subst hlook
        exact hno (Or.inl ⟨.var x, v_x, hx, hcon⟩)
      · by_cases h₂ : id == .var x
        · simp [h₁, h₂] at hlook
        · simp [h₁, h₂] at hlook
          exact hno (Or.inl ⟨id, v, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

@[simp]
theorem Hole.absId?_renameVarToUnnamed (x : Var) (u : Unnamed) (h : Hole) :
    (h.renameVarToUnnamed x u).absId? = h.absId? := by
  induction h <;> simp [Hole.renameVarToUnnamed, Hole.absId?, *]

@[simp]
theorem State.uniqueAbsAt_renameVarToUnnamed (x : Var) (u : Unnamed) (Ω : State) (a : AbsId) :
    (Ω.renameVarToUnnamed x u).UniqueAbsAt a ↔ Ω.UniqueAbsAt a := Iff.rfl

@[simp]
theorem Hole.uniqueAbsIn_renameVarToUnnamed (x : Var) (u : Unnamed) (h : Hole) (Ω : State) :
    (h.renameVarToUnnamed x u).UniqueAbsIn (Ω.renameVarToUnnamed x u) ↔ h.UniqueAbsIn Ω := by
  unfold Hole.UniqueAbsIn
  simp

theorem State.not_containsLoanMut_renameVarToUnnamed {Ω : State} {x : Var} {u : Unnamed} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanMut ℓ) :
    ¬ (Ω.renameVarToUnnamed x u).containsLoanMut ℓ := by
  rintro (⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · rw [State.renameVarToUnnamed_apply] at hlook
    cases hx : Ω (.var x) with
    | none => rw [hx] at hlook; exact hno (Or.inl ⟨id, v, hlook, hcon⟩)
    | some v_x =>
      rw [hx] at hlook
      by_cases h₁ : id == .unnamed u
      · simp [h₁] at hlook; subst hlook; exact hno (Or.inl ⟨.var x, v_x, hx, hcon⟩)
      · by_cases h₂ : id == .var x <;> simp [h₁, h₂] at hlook
        exact hno (Or.inl ⟨id, v, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

theorem State.not_containsBorrowMut_renameVarToUnnamed {Ω : State} {x : Var} {u : Unnamed} {ℓ : Loan}
    (hno : ¬ Ω.containsBorrowMut ℓ) :
    ¬ (Ω.renameVarToUnnamed x u).containsBorrowMut ℓ := by
  rintro (⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · rw [State.renameVarToUnnamed_apply] at hlook
    cases hx : Ω (.var x) with
    | none => rw [hx] at hlook; exact hno (Or.inl ⟨id, v, hlook, hcon⟩)
    | some v_x =>
      rw [hx] at hlook
      by_cases h₁ : id == .unnamed u
      · simp [h₁] at hlook; subst hlook; exact hno (Or.inl ⟨.var x, v_x, hx, hcon⟩)
      · by_cases h₂ : id == .var x <;> simp [h₁, h₂] at hlook
        exact hno (Or.inl ⟨id, v, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

theorem State.containsBorrowShrRes_of_renameVarToUnnamed {Ω : State} {x : Var} {u : Unnamed} {ℓ : Loan}
    (hu : Ω (.unnamed u) = none) (h : Ω.containsBorrowShrRes ℓ) :
    (Ω.renameVarToUnnamed x u).containsBorrowShrRes ℓ := by
  rcases h with ⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩
  · have hne : id ≠ .unnamed u := fun heq => by rw [heq, hu] at hlook; cases hlook
    exact Or.inl ⟨id.renameVarToUnnamed x u, v,
      (State.renameVarToUnnamed_apply_of_ne_unnamed hu hne).trans hlook, hcon⟩
  · exact Or.inr ⟨A, hA, hcon⟩

theorem State.containsLoanMut_of_renameVarToUnnamed {Ω : State} {x : Var} {u : Unnamed} {ℓ : Loan}
    (hu : Ω (.unnamed u) = none) (h : Ω.containsLoanMut ℓ) :
    (Ω.renameVarToUnnamed x u).containsLoanMut ℓ := by
  rcases h with ⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩
  · have hne : id ≠ .unnamed u := fun heq => by rw [heq, hu] at hlook; cases hlook
    exact Or.inl ⟨id.renameVarToUnnamed x u, v,
      (State.renameVarToUnnamed_apply_of_ne_unnamed hu hne).trans hlook, hcon⟩
  · exact Or.inr ⟨A, hA, hcon⟩

theorem State.containsLoanShr_of_renameVarToUnnamed {Ω : State} {x : Var} {u : Unnamed} {ℓ : Loan}
    (hu : Ω (.unnamed u) = none) (h : Ω.containsLoanShr ℓ) :
    (Ω.renameVarToUnnamed x u).containsLoanShr ℓ := by
  rcases h with ⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩
  · have hne : id ≠ .unnamed u := fun heq => by rw [heq, hu] at hlook; cases hlook
    exact Or.inl ⟨id.renameVarToUnnamed x u, v,
      (State.renameVarToUnnamed_apply_of_ne_unnamed hu hne).trans hlook, hcon⟩
  · exact Or.inr ⟨A, hA, hcon⟩

theorem State.AtMostOneBorrowMut.renameVarToUnnamed {Ω : State} {x : Var} {u : Unnamed} {ℓ : Loan}
    (hu : Ω (.unnamed u) = none) (h : Ω.AtMostOneBorrowMut ℓ) :
    (Ω.renameVarToUnnamed x u).AtMostOneBorrowMut ℓ := by
  rcases h with ⟨hcnt, hpair, habs, hcross⟩
  have horig : ∀ id' v, (Ω.renameVarToUnnamed x u) id' = some v →
      Ω (if id' == .unnamed u then .var x else id') = some v := by
    intro id' v hlook
    rw [State.renameVarToUnnamed_apply] at hlook
    cases hx : Ω (.var x) with
    | none =>
      rw [hx] at hlook
      by_cases h₁ : id' == .unnamed u
      · rw [eq_of_beq h₁, hu] at hlook; cases hlook
      · simp [h₁, hlook]
    | some v_x =>
      rw [hx] at hlook
      by_cases h₁ : id' == .unnamed u
      · simp [h₁] at hlook; subst hlook; simp [h₁, hx]
      · by_cases h₂ : id' == .var x <;> simp [h₁, h₂] at hlook
        simp [h₁, hlook]
  have hinj : ∀ id₁ id₂ v₁ v₂, id₁ ≠ id₂ →
      (Ω.renameVarToUnnamed x u) id₁ = some v₁ →
      (Ω.renameVarToUnnamed x u) id₂ = some v₂ →
      (if id₁ == .unnamed u then Ident.var x else id₁) ≠
      (if id₂ == .unnamed u then Ident.var x else id₂) := by
    intro id₁ id₂ v₁ v₂ hne hlook₁ hlook₂
    rw [State.renameVarToUnnamed_apply] at hlook₁ hlook₂
    cases hx : Ω (.var x) with
    | none =>
      rw [hx] at hlook₁ hlook₂
      have h₁ : (id₁ == .unnamed u) = Bool.false :=
        beq_false_of_ne (fun e => by rw [e, hu] at hlook₁; cases hlook₁)
      have h₂ : (id₂ == .unnamed u) = Bool.false :=
        beq_false_of_ne (fun e => by rw [e, hu] at hlook₂; cases hlook₂)
      simp [h₁, h₂, hne]
    | some v_x =>
      rw [hx] at hlook₁ hlook₂
      by_cases h₁ : id₁ == .unnamed u <;> by_cases h₂ : id₂ == .unnamed u
      · exact False.elim (hne ((eq_of_beq h₁).trans (eq_of_beq h₂).symm))
      · have hx₂ : (id₂ == .var x) = Bool.false := by
          cases h₂x : id₂ == .var x
          · rfl
          · simp [h₂, h₂x] at hlook₂
        simp [h₁, h₂]
        exact fun e => by rw [e.symm] at hx₂; simp at hx₂
      · have hx₁ : (id₁ == .var x) = Bool.false := by
          cases h₁x : id₁ == .var x
          · rfl
          · simp [h₁, h₁x] at hlook₁
        simp [h₁, h₂]
        exact fun e => by rw [e] at hx₁; simp at hx₁
      · simp [h₁, h₂, hne]
  refine ⟨?_, ?_, habs, ?_⟩
  · intro id' v hlook
    exact hcnt _ v (horig id' v hlook)
  · intro id₁ id₂ v₁ v₂ hne hlook₁ hlook₂ hcon₁
    exact hpair _ _ v₁ v₂ (hinj id₁ id₂ v₁ v₂ hne hlook₁ hlook₂)
      (horig id₁ v₁ hlook₁) (horig id₂ v₂ hlook₂) hcon₁
  · rintro ⟨⟨id', v, hlook, hcon⟩, habs₁⟩
    exact hcross ⟨⟨_, v, horig id' v hlook, hcon⟩, habs₁⟩

theorem State.ValidSubstLoan.renameVarToUnnamed {Ω : State} {x : Var} {u : Unnamed} {ℓ : Loan}
    (hu : Ω (.unnamed u) = none) (hvalid : Ω.ValidSubstLoan ℓ) :
    (Ω.renameVarToUnnamed x u).ValidSubstLoan ℓ := by
  rcases hvalid with ⟨hlm, hamo, hnls, hnbr⟩ | ⟨hls, hnlm, hnbm⟩
  · exact Or.inl ⟨State.containsLoanMut_of_renameVarToUnnamed hu hlm,
      hamo.renameVarToUnnamed hu,
      State.not_containsLoanShr_renameVarToUnnamed hnls,
      State.not_containsBorrowShrRes_renameVarToUnnamed hnbr⟩
  · exact Or.inr ⟨State.containsLoanShr_of_renameVarToUnnamed hu hls,
      State.not_containsLoanMut_renameVarToUnnamed hnlm,
      State.not_containsBorrowMut_renameVarToUnnamed hnbm⟩

theorem RewriteBorrowShr.renameVarToUnnamed {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁) (x : Var) {u : Unnamed}
    (hnone : Ω₀ (.unnamed u) = none) :
    RewriteBorrowShr ℓ₀ ℓ₁ (Ω₀.renameVarToUnnamed x u) (Ω₁.renameVarToUnnamed x u) := by
  induction hrew with
  | refl => exact .refl _
  | step hprev hlook hupd huniq ih =>
    rename_i Ω_a Ω_b h τ
    have hnone₁ : Ω_a (.unnamed u) = none := (hprev.eq_none_iff (.unnamed u)).mp hnone
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hnone₁
    have hlook' : (Ω_a.renameVarToUnnamed x u).lookup (h.renameVarToUnnamed x u) = some (.borrowShr ℓ₀ τ) := by
      rw [State.lookup_renameVarToUnnamed hnone₁ hroot, hlook]
    have hupd' := State.update_renameVarToUnnamed (x := x) hnone₁ hroot hupd
    exact .step ih hlook' hupd' ((Hole.uniqueAbsIn_renameVarToUnnamed x u h Ω_a).mpr huniq)

theorem RewriteBorrowShrRes.renameVarToUnnamed {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁) (x : Var) {u : Unnamed}
    (hnone : Ω₀ (.unnamed u) = none) :
    RewriteBorrowShrRes ℓ₀ ℓ₁ (Ω₀.renameVarToUnnamed x u) (Ω₁.renameVarToUnnamed x u) := by
  induction hrew with
  | refl => exact .refl _
  | stepShr hprev hlook hupd huniq ih =>
    rename_i Ω_a Ω_b h τ
    have hnone₁ : Ω_a (.unnamed u) = none := (hprev.eq_none_iff (.unnamed u)).mp hnone
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hnone₁
    have hlook' : (Ω_a.renameVarToUnnamed x u).lookup (h.renameVarToUnnamed x u) = some (.borrowShr ℓ₀ τ) := by
      rw [State.lookup_renameVarToUnnamed hnone₁ hroot, hlook]
    have hupd' := State.update_renameVarToUnnamed (x := x) hnone₁ hroot hupd
    exact .stepShr ih hlook' hupd' ((Hole.uniqueAbsIn_renameVarToUnnamed x u h Ω_a).mpr huniq)
  | stepRes hprev hlook hupd huniq ih =>
    rename_i Ω_a Ω_b h τ
    have hnone₁ : Ω_a (.unnamed u) = none := (hprev.eq_none_iff (.unnamed u)).mp hnone
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hnone₁
    have hlook' : (Ω_a.renameVarToUnnamed x u).lookup (h.renameVarToUnnamed x u) = some (.borrowRes ℓ₀ τ) := by
      rw [State.lookup_renameVarToUnnamed hnone₁ hroot, hlook]
    have hupd' := State.update_renameVarToUnnamed (x := x) hnone₁ hroot hupd
    exact .stepRes ih hlook' hupd' ((Hole.uniqueAbsIn_renameVarToUnnamed x u h Ω_a).mpr huniq)

theorem RewriteBorrowShrList.renameVarToUnnamed {splits : List (Loan × Loan)} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShrList splits Ω₀ Ω₁) (x : Var) {u : Unnamed}
    (hnone : Ω₀ (.unnamed u) = none) :
    RewriteBorrowShrList splits (Ω₀.renameVarToUnnamed x u) (Ω₁.renameVarToUnnamed x u) := by
  induction hrew with
  | nil _ => exact .nil _
  | cons hstep hrest ih =>
    have hnone₁ : _ = none := (hstep.eq_none_iff (.unnamed u)).mp hnone
    exact .cons (hstep.renameVarToUnnamed x hnone) (ih hnone₁)

theorem Hole.renameVarToUnnamed_ne_step_loanShr {x : Var} {u : Unnamed} {h : Hole}
    (hnot : ∀ h', h ≠ .step h' .loanShr) (h' : Hole) :
    h.renameVarToUnnamed x u ≠ .step h' .loanShr := by
  cases h with
  | id i => cases i <;> simp [renameVarToUnnamed]
  | abs _ _ => simp [renameVarToUnnamed]
  | step h₀ δ =>
    cases δ <;> simp [renameVarToUnnamed]
    exact False.elim (hnot h₀ rfl)

/-- Any `StateRel Ω_a Ω_b` derivation remains valid under `State.renameVarToUnnamed x u`
    for all sufficiently large anonymous variable indices `u > bound`. -/
theorem StateRel.exists_bound_renameVarToUnnamed {Ω_a Ω_b : State}
    (hrel : StateRel Ω_a Ω_b) (x : Var) :
    ∃ bound : Nat, ∀ u : Unnamed, bound < u →
      StateRel (Ω_a.renameVarToUnnamed x u) (Ω_b.renameVarToUnnamed x u) := by
  induction hrel with
  | refl Ω =>
    exact ⟨0, fun u _ => StateRel.refl (Ω.renameVarToUnnamed x u)⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨b₁, h₁⟩ := ih₁
    obtain ⟨b₂, h₂⟩ := ih₂
    refine ⟨max b₁ b₂, fun u hu => ?_⟩
    simp only [Nat.max_lt] at hu
    exact StateRel.trans (h₁ u hu.1) (h₂ u hu.2)
  | @toSymbolic Ω_l Ω_r h v σ τ hlook hplain hfresh hupd hsize hty huniq =>
    refine ⟨Ω_l.maxUnnamed, fun u hu => ?_⟩
    have hnone := Ω_l.unnamed_eq_none_of_maxUnnamed_lt hu
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hnone
    have hlook' : (Ω_l.renameVarToUnnamed x u).lookup (h.renameVarToUnnamed x u) = some v := by
      rw [State.lookup_renameVarToUnnamed hnone hroot, hlook]
    have hupd' := State.update_renameVarToUnnamed (x := x) hnone hroot hupd
    exact StateRel.toSymbolic hlook' hplain hfresh.renameVarToUnnamed hupd' hsize hty
      ((Hole.uniqueAbsIn_renameVarToUnnamed x u h Ω_l).mpr huniq)
  | @moveValue Ω_l Ω₁ h v u₀ τ hlook hnoOuter hnotInBor hnotInAbs hupd hfresh hsize hnotBot hty =>
    refine ⟨max Ω_l.maxUnnamed u₀, fun u hu => ?_⟩
    simp only [Nat.max_lt] at hu
    have hnone := Ω_l.unnamed_eq_none_of_maxUnnamed_lt hu.1
    have hne : u₀ ≠ u := Nat.ne_of_lt hu.2
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hnone
    have hlook' : (Ω_l.renameVarToUnnamed x u).lookup (h.renameVarToUnnamed x u) = some v := by
      rw [State.lookup_renameVarToUnnamed hnone hroot, hlook]
    have hupd' := State.update_renameVarToUnnamed (x := x) hnone hroot hupd
    have hfresh' : (Ω₁.renameVarToUnnamed x u) (.unnamed u₀) = none := by
      rw [State.renameVarToUnnamed_apply_unnamed_ne x hne, hfresh]
    have hset_eq : (Ω₁.set (.unnamed u₀) v).renameVarToUnnamed x u =
        (Ω₁.renameVarToUnnamed x u).set (.unnamed u₀) v :=
      State.renameVarToUnnamed_set_of_ne_unnamed (fun h => hne (Ident.unnamed.inj h)) v
    rw [hset_eq]
    exact StateRel.moveValue hlook' hnoOuter
      (by simp [hnotInBor]) (by simp [hnotInAbs]) hupd' hfresh' hsize hnotBot hty
  | @toAbs Ω_l u₀ v As hlook htoAbs hnodup hfresh =>
    refine ⟨max Ω_l.maxUnnamed u₀, fun u hu => ?_⟩
    simp only [Nat.max_lt] at hu
    have hne : u₀ ≠ u := Nat.ne_of_lt hu.2
    have hlook' : (Ω_l.renameVarToUnnamed x u) (.unnamed u₀) = some v := by
      rw [State.renameVarToUnnamed_apply_unnamed_ne x hne, hlook]
    rw [State.renameVarToUnnamed_pushAbsList, State.renameVarToUnnamed_erase_unnamed_ne x hne]
    exact StateRel.toAbs hlook' htoAbs hnodup (fun A hA => (hfresh A hA).renameVarToUnnamed)
  | @mergeAbs Ω_l A₀ A₁ A hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    refine ⟨0, fun u _ => ?_⟩
    rw [State.renameVarToUnnamed_pushAbs, State.renameVarToUnnamed_removeAbs, State.renameVarToUnnamed_removeAbs]
    refine StateRel.mergeAbs (by simpa using hA₀) (by simpa using hA₁) hne hmerge huniq₀ huniq₁ ?_ ?_ ?_
    · rw [← State.renameVarToUnnamed_removeAbs, ← State.renameVarToUnnamed_removeAbs]
      exact hfreshAbs.renameVarToUnnamed
    · intro ℓ h₁ h₂
      rw [← State.renameVarToUnnamed_removeAbs, ← State.renameVarToUnnamed_removeAbs]
      exact State.not_containsLoanShr_renameVarToUnnamed (hnoDupShr ℓ h₁ h₂)
    · intro ℓ h₁ h₂
      rw [← State.renameVarToUnnamed_removeAbs, ← State.renameVarToUnnamed_removeAbs]
      obtain ⟨hf, hc⟩ := hnoDupMut ℓ h₁ h₂
      exact ⟨hf.renameVarToUnnamed, hc⟩
  | @clearAbs Ω_l A hA hempty huniq =>
    refine ⟨0, fun u _ => ?_⟩
    rw [State.renameVarToUnnamed_removeAbs]
    exact StateRel.clearAbs (by simpa using hA) hempty huniq
  | @freshMutLoan Ω_l Ω₁ h v ℓ τ u₀ hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs hty =>
    refine ⟨max Ω_l.maxUnnamed u₀, fun u hu => ?_⟩
    simp only [Nat.max_lt] at hu
    have hnone := Ω_l.unnamed_eq_none_of_maxUnnamed_lt hu.1
    have hne : u₀ ≠ u := Nat.ne_of_lt hu.2
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hnone
    have hlook' : (Ω_l.renameVarToUnnamed x u).lookup (h.renameVarToUnnamed x u) = some v := by
      rw [State.lookup_renameVarToUnnamed hnone hroot, hlook]
    have hupd' := State.update_renameVarToUnnamed (x := x) hnone hroot hupd
    have hfresh' : (Ω₁.renameVarToUnnamed x u) (.unnamed u₀) = none := by
      rw [State.renameVarToUnnamed_apply_unnamed_ne x hne, hfreshAnon]
    have hset_eq : (Ω₁.set (.unnamed u₀) (.borrowMut ℓ v)).renameVarToUnnamed x u =
        (Ω₁.renameVarToUnnamed x u).set (.unnamed u₀) (.borrowMut ℓ v) :=
      State.renameVarToUnnamed_set_of_ne_unnamed (fun h => hne (Ident.unnamed.inj h)) _
    rw [hset_eq]
    exact StateRel.freshMutLoan hlook' hfreshLoan.renameVarToUnnamed hupd' hfresh' hsize
      (by simp [hnotInShr]) (by simp [hnotInAbs]) hty
  | @freshSharedLoan Ω_l Ω_r h v ℓ hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan =>
    refine ⟨Ω_l.maxUnnamed, fun u hu => ?_⟩
    have hnone := Ω_l.unnamed_eq_none_of_maxUnnamed_lt hu
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hnone
    have hlook' : (Ω_l.renameVarToUnnamed x u).lookup (h.renameVarToUnnamed x u) = some v := by
      rw [State.lookup_renameVarToUnnamed hnone hroot, hlook]
    have hupd' := State.update_renameVarToUnnamed (x := x) hnone hroot hupd
    exact StateRel.freshSharedLoan hlook' hfreshLoan.renameVarToUnnamed hupd' hnotLoanShr
      ((Hole.uniqueAbsIn_renameVarToUnnamed x u h Ω_l).mpr huniq)
      (Hole.renameVarToUnnamed_ne_step_loanShr hnotStepShr) hcan
  | @reborrowMutBorrow Ω_l Ω₁ h ℓ₀ ℓ₁ v τ u₀ hlook hfreshLoan hupd hfreshAnon hsize huniq hty =>
    refine ⟨max Ω_l.maxUnnamed u₀, fun u hu => ?_⟩
    simp only [Nat.max_lt] at hu
    have hnone := Ω_l.unnamed_eq_none_of_maxUnnamed_lt hu.1
    have hne : u₀ ≠ u := Nat.ne_of_lt hu.2
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hnone
    have hlook' : (Ω_l.renameVarToUnnamed x u).lookup (h.renameVarToUnnamed x u) = some (.borrowMut ℓ₀ v) := by
      rw [State.lookup_renameVarToUnnamed hnone hroot, hlook]
    have hupd' := State.update_renameVarToUnnamed (x := x) hnone hroot hupd
    have hfresh' : (Ω₁.renameVarToUnnamed x u) (.unnamed u₀) = none := by
      rw [State.renameVarToUnnamed_apply_unnamed_ne x hne, hfreshAnon]
    have hset_eq : (Ω₁.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).renameVarToUnnamed x u =
        (Ω₁.renameVarToUnnamed x u).set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)) :=
      State.renameVarToUnnamed_set_of_ne_unnamed (fun h => hne (Ident.unnamed.inj h)) _
    rw [hset_eq]
    exact StateRel.reborrowMutBorrow hlook' hfreshLoan.renameVarToUnnamed hupd' hfresh' hsize
      ((Hole.uniqueAbsIn_renameVarToUnnamed x u h Ω_l).mpr huniq) hty
  | @freshSharedBorrow Ω_l h ℓ v u₀ τ hlook hfreshAnon hty =>
    refine ⟨max Ω_l.maxUnnamed u₀, fun u hu => ?_⟩
    simp only [Nat.max_lt] at hu
    have hnone := Ω_l.unnamed_eq_none_of_maxUnnamed_lt hu.1
    have hne : u₀ ≠ u := Nat.ne_of_lt hu.2
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hnone
    have hlook' : (Ω_l.renameVarToUnnamed x u).lookup (h.renameVarToUnnamed x u) = some (.loanShr ℓ v) := by
      rw [State.lookup_renameVarToUnnamed hnone hroot, hlook]
    have hfresh' : (Ω_l.renameVarToUnnamed x u) (.unnamed u₀) = none := by
      rw [State.renameVarToUnnamed_apply_unnamed_ne x hne, hfreshAnon]
    have hset_eq : (Ω_l.set (.unnamed u₀) (.borrowShr ℓ τ)).renameVarToUnnamed x u =
        (Ω_l.renameVarToUnnamed x u).set (.unnamed u₀) (.borrowShr ℓ τ) :=
      State.renameVarToUnnamed_set_of_ne_unnamed (fun h => hne (Ident.unnamed.inj h)) _
    rw [hset_eq]
    exact StateRel.freshSharedBorrow hlook' hfresh' hty
  | @reborrowSharedLoan Ω_l Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    refine ⟨Ω_l.maxUnnamed, fun u hu => ?_⟩
    have hnone := Ω_l.unnamed_eq_none_of_maxUnnamed_lt hu
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hnone
    have hlook' : (Ω_l.renameVarToUnnamed x u).lookup (h_loan.renameVarToUnnamed x u) = some (.loanShr ℓ₀ v) := by
      rw [State.lookup_renameVarToUnnamed hnone hroot, hlook]
    have hupd' := State.update_renameVarToUnnamed (x := x) hnone hroot hupd
    have hnone₁ : Ω₁ (.unnamed u) = none :=
      (State.update_eq_none_iff hlook hupd (.unnamed u)).mpr hnone
    have hnone₂ : Ω₂ (.unnamed u) = none :=
      (hrew.eq_none_iff (.unnamed u)).mp hnone₁
    have hnone₃ : Ω₃ (.unnamed u) = none :=
      (hrewSplits.eq_none_iff (.unnamed u)).mp hnone₂
    rw [State.renameVarToUnnamed_pushAbs]
    refine StateRel.reborrowSharedLoan hlook' (hpart.mono_freshSym (fun _ hf => hf.renameVarToUnnamed))
      hfreshLoan.renameVarToUnnamed hfreshAbs.renameVarToUnnamed hupd'
      (State.not_containsLoanShr_renameVarToUnnamed hnoLoanShr)
      (hrew.renameVarToUnnamed x hnone₁) ?_ hnodupInner ?_
      ((Hole.uniqueAbsIn_renameVarToUnnamed x u h_loan Ω_l).mpr huniq)
      (fun p hp => (hfreshSplits p hp).renameVarToUnnamed)
      hneSplits hnodupSplits (hrewSplits.renameVarToUnnamed x hnone₂)
    · rcases hnoMut with rfl | hfn
      · left; rfl
      · right
        intro hnoBor'
        exact (hfn (fun hb => hnoBor' (State.containsBorrowShrRes_of_renameVarToUnnamed hnone₂ hb))).renameVarToUnnamed
    · intro Ω_c' hupd_c' ℓ' hmem'
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
      have hupd_c_ren := State.update_renameVarToUnnamed (x := x) hnone hroot hupd_c
      rw [hupd_c_ren] at hupd_c'
      injection hupd_c' with hEq
      subst hEq
      obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
      exact ⟨State.not_containsLoanShr_renameVarToUnnamed h₁,
        State.not_containsLoanMut_renameVarToUnnamed h₂,
        State.not_containsBorrowMut_renameVarToUnnamed h₃⟩
  | @absEndSharedLoan Ω_l Ω_r h ℓ v hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    refine ⟨Ω_l.maxUnnamed, fun u hu => ?_⟩
    have hnone := Ω_l.unnamed_eq_none_of_maxUnnamed_lt hu
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hnone
    have hlook' : (Ω_l.renameVarToUnnamed x u).lookup (h.renameVarToUnnamed x u) = some (.loanShr ℓ v) := by
      rw [State.lookup_renameVarToUnnamed hnone hroot, hlook]
    have hupd' := State.update_renameVarToUnnamed (x := x) hnone hroot hupd
    exact StateRel.absEndSharedLoan (by simp [hinAbs]) hlook'
      (State.not_containsBorrowShrRes_renameVarToUnnamed hnoBor) hupd'
      hfreshLoan.renameVarToUnnamed
      ((Hole.uniqueAbsIn_renameVarToUnnamed x u h Ω_l).mpr huniq)
  | @absEndDupSharedBorrow Ω_l A ℓ τ₁ τ₂ pre suf hA hvals hloan huniq =>
    refine ⟨Ω_l.maxUnnamed, fun u hu => ?_⟩
    have hnone := Ω_l.unnamed_eq_none_of_maxUnnamed_lt hu
    obtain ⟨h_l, v_l, hlook_l⟩ := hloan
    have hroot_l := State.root_ne_id_of_lookup_of_eq_none hlook_l hnone
    have hlook_l' : (Ω_l.renameVarToUnnamed x u).lookup (h_l.renameVarToUnnamed x u) = some (.loanShr ℓ v_l) := by
      rw [State.lookup_renameVarToUnnamed hnone hroot_l, hlook_l]
    rw [State.renameVarToUnnamed_updateAbsVals]
    exact StateRel.absEndDupSharedBorrow (by simpa using hA) hvals ⟨_, v_l, hlook_l'⟩ huniq
  | @reborrowSharedBorrow Ω_l Ω₁ Ω₂ Ω_r h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions
      hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    refine ⟨Ω_l.maxUnnamed, fun u hu => ?_⟩
    have hnone := Ω_l.unnamed_eq_none_of_maxUnnamed_lt hu
    have hroot_loan := State.root_ne_id_of_lookup_of_eq_none hloan hnone
    have hloan' : (Ω_l.renameVarToUnnamed x u).lookup (h_loan.renameVarToUnnamed x u) = some (.loanShr ℓ₀ v) := by
      rw [State.lookup_renameVarToUnnamed hnone hroot_loan, hloan]
    have hupd' := State.update_renameVarToUnnamed (x := x) hnone hroot_loan hupd
    have hnone₁ : Ω₁ (.unnamed u) = none :=
      (State.update_eq_none_iff hloan hupd (.unnamed u)).mpr hnone
    have hnone₂ : Ω₂ (.unnamed u) = none :=
      (hrew.eq_none_iff (.unnamed u)).mp hnone₁
    rw [State.renameVarToUnnamed_pushAbs]
    refine StateRel.reborrowSharedBorrow hloan' (hpart.mono_freshSym (fun _ hf => hf.renameVarToUnnamed))
      hfreshLoan.renameVarToUnnamed hfreshAbs.renameVarToUnnamed hupd'
      (hrew.renameVarToUnnamed x hnone₁) hnodupInner ?_
      ((Hole.uniqueAbsIn_renameVarToUnnamed x u h_loan Ω_l).mpr huniq)
      (fun p hp => (hfreshSplits p hp).renameVarToUnnamed)
      hneSplits hnodupSplits (hrewSplits.renameVarToUnnamed x hnone₂)
    intro Ω_c' hupd_c' ℓ' hmem'
    obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hloan (.lit .unit)
    have hupd_c_ren := State.update_renameVarToUnnamed (x := x) hnone hroot_loan hupd_c
    rw [hupd_c_ren] at hupd_c'
    injection hupd_c' with hEq
    subst hEq
    obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
    exact ⟨State.not_containsLoanShr_renameVarToUnnamed h₁,
      State.not_containsLoanMut_renameVarToUnnamed h₂,
      State.not_containsBorrowMut_renameVarToUnnamed h₃⟩
  | @absClearValue Ω_l A v pre suf hA hplain hvals huniq =>
    refine ⟨0, fun u _ => ?_⟩
    rw [State.renameVarToUnnamed_updateAbsVals]
    exact StateRel.absClearValue (by simpa using hA) hplain hvals huniq
  | @absDeconstructPair Ω_l A v₀ v₁ pre suf hA hvals hplain₀ hplain₁ huniq =>
    refine ⟨0, fun u _ => ?_⟩
    rw [State.renameVarToUnnamed_updateAbsVals]
    exact StateRel.absDeconstructPair (by simpa using hA) hvals hplain₀ hplain₁ huniq
  | @absDeconstructSum Ω_l A w v τ pre suf hA hw hvals hplain huniq =>
    refine ⟨0, fun u _ => ?_⟩
    rw [State.renameVarToUnnamed_updateAbsVals]
    exact StateRel.absDeconstructSum (by simpa using hA) hw hvals hplain huniq
  | @anonValue Ω_l u₀ v hfreshAnon hclear =>
    refine ⟨max Ω_l.maxUnnamed u₀, fun u hu => ?_⟩
    simp only [Nat.max_lt] at hu
    have hne : u₀ ≠ u := Nat.ne_of_lt hu.2
    have hfresh' : (Ω_l.renameVarToUnnamed x u) (.unnamed u₀) = none := by
      rw [State.renameVarToUnnamed_apply_unnamed_ne x hne, hfreshAnon]
    have hset_eq : (Ω_l.set (.unnamed u₀) v).renameVarToUnnamed x u =
        (Ω_l.renameVarToUnnamed x u).set (.unnamed u₀) v :=
      State.renameVarToUnnamed_set_of_ne_unnamed (fun h => hne (Ident.unnamed.inj h)) v
    rw [hset_eq]
    exact StateRel.anonValue hfresh' hclear
  | @absPerm Ω_l A vals' hA hperm huniq =>
    refine ⟨0, fun u _ => ?_⟩
    rw [State.renameVarToUnnamed_updateAbsVals]
    exact StateRel.absPerm (by simpa using hA) hperm huniq
  | @substLoan Ω_l ℓ_new ℓ_old hfresh hvalid =>
    refine ⟨Ω_l.maxUnnamed, fun u hu => ?_⟩
    have hnone := Ω_l.unnamed_eq_none_of_maxUnnamed_lt hu
    rw [State.renameVarToUnnamed_substLoan]
    exact StateRel.substLoan hfresh.renameVarToUnnamed (hvalid.renameVarToUnnamed hnone)
  | @botCongr Ω_l Ω_r h τ₁ τ₂ hlook hupd hty huniq =>
    refine ⟨Ω_l.maxUnnamed, fun u hu => ?_⟩
    have hnone := Ω_l.unnamed_eq_none_of_maxUnnamed_lt hu
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hnone
    have hlook' : (Ω_l.renameVarToUnnamed x u).lookup (h.renameVarToUnnamed x u) = some (.bot τ₁) := by
      rw [State.lookup_renameVarToUnnamed hnone hroot, hlook]
    have hupd' := State.update_renameVarToUnnamed (x := x) hnone hroot hupd
    exact StateRel.botCongr hlook' hupd' hty
      ((Hole.uniqueAbsIn_renameVarToUnnamed x u h Ω_l).mpr huniq)
  | @borrowCongr Ω_l Ω_r h ℓ τ₁ τ₂ v₁ v₂ hv hlook hupd hty huniq =>
    refine ⟨Ω_l.maxUnnamed, fun u hu => ?_⟩
    have hnone := Ω_l.unnamed_eq_none_of_maxUnnamed_lt hu
    have hroot := State.root_ne_id_of_lookup_of_eq_none hlook hnone
    have hlook' : (Ω_l.renameVarToUnnamed x u).lookup (h.renameVarToUnnamed x u) = some v₁ := by
      rw [State.lookup_renameVarToUnnamed hnone hroot, hlook]
    have hupd' := State.update_renameVarToUnnamed (x := x) hnone hroot hupd
    exact StateRel.borrowCongr hv hlook' hupd' hty
      ((Hole.uniqueAbsIn_renameVarToUnnamed x u h Ω_l).mpr huniq)

/-- If `StateRel (Ω_l.set (.var x) v_l) (Ω_r.set (.var x) v_r)` holds for a fresh variable `x`
    (`Ω_l (.var x) = none`, `Ω_r (.var x) = none`), then there exists a fresh anonymous variable `u`
    (`Ω_l (.unnamed u) = none`, `Ω_r (.unnamed u) = none`) such that
    `StateRel (Ω_l.set (.unnamed u) v_l) (Ω_r.set (.unnamed u) v_r)`. -/
theorem StateRel.exists_unnamed_of_set_var {Ω_l Ω_r : State} {x : Var} {v_l v_r : Val}
    (hx_l : Ω_l (.var x) = none) (hx_r : Ω_r (.var x) = none)
    (hrel : StateRel (Ω_l.set (.var x) v_l) (Ω_r.set (.var x) v_r)) :
    ∃ u : Unnamed,
      Ω_l (.unnamed u) = none ∧
      Ω_r (.unnamed u) = none ∧
      StateRel (Ω_l.set (.unnamed u) v_l) (Ω_r.set (.unnamed u) v_r) := by
  obtain ⟨bound, hbound⟩ := hrel.exists_bound_renameVarToUnnamed x
  let u : Unnamed := max bound (max Ω_l.maxUnnamed Ω_r.maxUnnamed) + 1
  have hu_bound : bound < u := by omega
  have hu_l : Ω_l (.unnamed u) = none := Ω_l.unnamed_eq_none_of_maxUnnamed_lt (by omega)
  have hu_r : Ω_r (.unnamed u) = none := Ω_r.unnamed_eq_none_of_maxUnnamed_lt (by omega)
  have hrel_u := hbound u hu_bound
  rw [State.renameVarToUnnamed_set_var_self hx_l, State.renameVarToUnnamed_set_var_self hx_r] at hrel_u
  exact ⟨u, hu_l, hu_r, hrel_u⟩

/-! ## `InitVars.preserves_rel` and `DropVars.preserves_rel` -/

theorem Val.containsLoan_false_of_isAnonClearable {v : Val}
    (hv : v.isAnonClearable = Bool.true) (ℓ : Loan) :
    v.containsLoan ℓ = Bool.false := by
  induction v with
  | lit _ | bot _ => rfl
  | left v _ ih | right v _ ih =>
    simp [Val.isAnonClearable] at hv
    exact ih hv
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.isAnonClearable] at hv
    simp [Val.containsLoan, ih₀ hv.1, ih₁ hv.2]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.isAnonClearable] at hv

theorem Val.containsSym_false_of_isAnonClearable {v : Val}
    (hv : v.isAnonClearable = Bool.true) (σ : SymId) :
    v.containsSym σ = Bool.false := by
  induction v with
  | lit _ | bot _ => rfl
  | left v _ ih | right v _ ih =>
    simp [Val.isAnonClearable] at hv
    exact ih hv
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.isAnonClearable] at hv
    simp [Val.containsSym, ih₀ hv.1, ih₁ hv.2]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.isAnonClearable] at hv

theorem Val.containsBorrowShrRes_false_of_isAnonClearable {v : Val}
    (hv : v.isAnonClearable = Bool.true) (ℓ : Loan) :
    v.containsBorrowShrRes ℓ = Bool.false := by
  induction v with
  | lit _ | bot _ => rfl
  | left v _ ih | right v _ ih =>
    simp [Val.isAnonClearable] at hv
    exact ih hv
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.isAnonClearable] at hv
    simp [Val.containsBorrowShrRes, ih₀ hv.1, ih₁ hv.2]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.isAnonClearable] at hv

theorem Val.substLoan_eq_self_of_isAnonClearable {v : Val}
    (hv : v.isAnonClearable = Bool.true) (ℓ₁ ℓ₀ : Loan) :
    v.substLoan ℓ₁ ℓ₀ = v := by
  induction v with
  | lit _ | bot _ => rfl
  | left v _ ih | right v _ ih =>
    simp [Val.isAnonClearable] at hv
    simp [Val.substLoan, ih hv]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.isAnonClearable] at hv
    simp [Val.substLoan, ih₀ hv.1, ih₁ hv.2]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.isAnonClearable] at hv

theorem State.FreshLoan.set_of_isAnonClearable {Ω : State} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) (id : Ident) {v : Val} (hv : v.isAnonClearable = Bool.true) :
    (Ω.set id v).FreshLoan ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook
      rw [Val.containsLoan_false_of_isAnonClearable hv ℓ] at hcon
      contradiction
    · exact hfresh (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hfresh (Or.inr ⟨A, hA, hcon⟩)

theorem State.FreshSym.set_of_isAnonClearable {Ω : State} {σ : SymId}
    (hfresh : Ω.FreshSym σ) (id : Ident) {v : Val} (hv : v.isAnonClearable = Bool.true) :
    (Ω.set id v).FreshSym σ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook
      rw [Val.containsSym_false_of_isAnonClearable hv σ] at hcon
      contradiction
    · exact hfresh (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hfresh (Or.inr ⟨A, hA, hcon⟩)

theorem State.not_containsBorrowShrRes_set_of_isAnonClearable {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsBorrowShrRes ℓ) (id : Ident) {v : Val} (hv : v.isAnonClearable = Bool.true) :
    ¬ (Ω.set id v).containsBorrowShrRes ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook
      rw [Val.containsBorrowShrRes_false_of_isAnonClearable hv ℓ] at hcon
      contradiction
    · exact hno (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

theorem Val.containsLoanShr_false_of_isAnonClearable {v : Val}
    (hv : v.isAnonClearable = Bool.true) (ℓ : Loan) :
    v.containsLoanShr ℓ = Bool.false := by
  induction v with
  | lit _ | bot _ => rfl
  | left v _ ih | right v _ ih =>
    simp [Val.isAnonClearable] at hv
    exact ih hv
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.isAnonClearable] at hv
    simp [Val.containsLoanShr, ih₀ hv.1, ih₁ hv.2]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.isAnonClearable] at hv

theorem State.not_containsLoanShr_set_of_isAnonClearable {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanShr ℓ) (id : Ident) {v : Val} (hv : v.isAnonClearable = Bool.true) :
    ¬ (Ω.set id v).containsLoanShr ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook
      rw [Val.containsLoanShr_false_of_isAnonClearable hv ℓ] at hcon
      contradiction
    · exact hno (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

theorem Val.containsLoanMut_false_of_isAnonClearable {v : Val}
    (hv : v.isAnonClearable = Bool.true) (ℓ : Loan) :
    v.containsLoanMut ℓ = Bool.false := by
  rcases Bool.eq_false_or_eq_true (v.containsLoanMut ℓ) with ht | hf
  · have hc := Val.containsLoan_of_containsLoanMut ht
    rw [Val.containsLoan_false_of_isAnonClearable hv ℓ] at hc; cases hc
  · exact hf

theorem Val.containsBorrowMut_false_of_isAnonClearable {v : Val}
    (hv : v.isAnonClearable = Bool.true) (ℓ : Loan) :
    v.containsBorrowMut ℓ = Bool.false := by
  rcases Bool.eq_false_or_eq_true (v.containsBorrowMut ℓ) with ht | hf
  · have hc := Val.containsLoan_of_containsBorrowMut ht
    rw [Val.containsLoan_false_of_isAnonClearable hv ℓ] at hc; cases hc
  · exact hf

theorem State.not_containsLoanMut_set_of_isAnonClearable {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsLoanMut ℓ) (id : Ident) {v : Val} (hv : v.isAnonClearable = Bool.true) :
    ¬ (Ω.set id v).containsLoanMut ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook
      rw [Val.containsLoanMut_false_of_isAnonClearable hv ℓ] at hcon; cases hcon
    · exact hno (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

theorem State.not_containsBorrowMut_set_of_isAnonClearable {Ω : State} {ℓ : Loan}
    (hno : ¬ Ω.containsBorrowMut ℓ) (id : Ident) {v : Val} (hv : v.isAnonClearable = Bool.true) :
    ¬ (Ω.set id v).containsBorrowMut ℓ := by
  rintro (⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩)
  · simp only [State.set_apply] at hlook
    split at hlook
    · cases hlook
      rw [Val.containsBorrowMut_false_of_isAnonClearable hv ℓ] at hcon; cases hcon
    · exact hno (Or.inl ⟨id', w, hlook, hcon⟩)
  · exact hno (Or.inr ⟨A, hA, hcon⟩)

theorem State.containsBorrowShrRes_set_of_none {Ω : State} {id : Ident} {v : Val} {ℓ : Loan}
    (hnone : Ω id = none) (h : Ω.containsBorrowShrRes ℓ) :
    (Ω.set id v).containsBorrowShrRes ℓ := by
  rcases h with ⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩
  · have hne : id' ≠ id := fun e => by rw [e, hnone] at hlook; cases hlook
    exact Or.inl ⟨id', w, (State.set_ne Ω v hne).trans hlook, hcon⟩
  · exact Or.inr ⟨A, hA, hcon⟩

theorem State.ValidSubstLoan.set_of_isAnonClearable {Ω : State} {id : Ident} {v : Val} {ℓ : Loan}
    (hnone : Ω id = none) (hv : v.isAnonClearable = Bool.true) (hvalid : Ω.ValidSubstLoan ℓ) :
    (Ω.set id v).ValidSubstLoan ℓ := by
  have hv_bm : v.containsBorrowMut ℓ = Bool.false := Val.containsBorrowMut_false_of_isAnonClearable hv ℓ
  have hv_cnt : v.countBorrowMut ℓ = 0 := Val.countBorrowMut_eq_zero_of_containsBorrowMut_false hv_bm
  rcases hvalid with ⟨hlm, ⟨hcnt, hpair, habs, hcross⟩, hnls, hnbr⟩ | ⟨hls, hnlm, hnbm⟩
  · refine Or.inl ⟨?_, ⟨?_, ?_, habs, ?_⟩,
      State.not_containsLoanShr_set_of_isAnonClearable hnls id hv,
      State.not_containsBorrowShrRes_set_of_isAnonClearable hnbr id hv⟩
    · rcases hlm with ⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩
      · have hne : id' ≠ id := fun e => by rw [e, hnone] at hlook; cases hlook
        exact Or.inl ⟨id', w, (State.set_ne Ω v hne).trans hlook, hcon⟩
      · exact Or.inr ⟨A, hA, hcon⟩
    · intro id' w hlook
      simp only [State.set_apply] at hlook
      split at hlook
      · cases hlook; omega
      · exact hcnt id' w hlook
    · intro id₁ id₂ v₁ v₂ hne hlook₁ hlook₂ hcon₁
      simp only [State.set_apply] at hlook₁ hlook₂
      split at hlook₁
      · cases hlook₁; rw [hv_bm] at hcon₁; cases hcon₁
      · split at hlook₂
        · cases hlook₂; exact hv_bm
        · exact hpair id₁ id₂ v₁ v₂ hne hlook₁ hlook₂ hcon₁
    · rintro ⟨⟨id', w, hlook, hcon⟩, habs₁⟩
      simp only [State.set_apply] at hlook
      split at hlook
      · cases hlook; rw [hv_bm] at hcon; cases hcon
      · exact hcross ⟨⟨id', w, hlook, hcon⟩, habs₁⟩
  · refine Or.inr ⟨?_,
      State.not_containsLoanMut_set_of_isAnonClearable hnlm id hv,
      State.not_containsBorrowMut_set_of_isAnonClearable hnbm id hv⟩
    rcases hls with ⟨id', w, hlook, hcon⟩ | ⟨A, hA, hcon⟩
    · have hne : id' ≠ id := fun e => by rw [e, hnone] at hlook; cases hlook
      exact Or.inl ⟨id', w, (State.set_ne Ω v hne).trans hlook, hcon⟩
    · exact Or.inr ⟨A, hA, hcon⟩

theorem RewriteBorrowShr.set_ne_root {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁) {id : Ident} (hnone : Ω₀ id = none) (v : Val) :
    RewriteBorrowShr ℓ₀ ℓ₁ (Ω₀.set id v) (Ω₁.set id v) := by
  induction hrew with
  | refl => exact .refl _
  | step hprev hlook hupd huniq ih =>
    rename_i Ω_a Ω_b h τ
    have hnone₁ := (hprev.eq_none_iff id).mp hnone
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hnone₁
    have hlook' : (Ω_a.set id v).lookup h = some (.borrowShr ℓ₀ τ) := by
      rw [State.lookup_set_ne_root Ω_a v hne, hlook]
    have hupd' : (Ω_a.set id v).update h (.borrowShr ℓ₁ τ) = some (Ω_b.set id v) := by
      rw [State.update_set_ne_root Ω_a v (.borrowShr ℓ₁ τ) hne, hupd]; rfl
    exact .step ih hlook' hupd' ((Hole.uniqueAbsIn_set h Ω_a id v).mpr huniq)

theorem RewriteBorrowShrRes.set_ne_root {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁) {id : Ident} (hnone : Ω₀ id = none) (v : Val) :
    RewriteBorrowShrRes ℓ₀ ℓ₁ (Ω₀.set id v) (Ω₁.set id v) := by
  induction hrew with
  | refl => exact .refl _
  | stepShr hprev hlook hupd huniq ih =>
    rename_i Ω_a Ω_b h τ
    have hnone₁ := (hprev.eq_none_iff id).mp hnone
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hnone₁
    have hlook' : (Ω_a.set id v).lookup h = some (.borrowShr ℓ₀ τ) := by
      rw [State.lookup_set_ne_root Ω_a v hne, hlook]
    have hupd' : (Ω_a.set id v).update h (.borrowShr ℓ₁ τ) = some (Ω_b.set id v) := by
      rw [State.update_set_ne_root Ω_a v (.borrowShr ℓ₁ τ) hne, hupd]; rfl
    exact .stepShr ih hlook' hupd' ((Hole.uniqueAbsIn_set h Ω_a id v).mpr huniq)
  | stepRes hprev hlook hupd huniq ih =>
    rename_i Ω_a Ω_b h τ
    have hnone₁ := (hprev.eq_none_iff id).mp hnone
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hnone₁
    have hlook' : (Ω_a.set id v).lookup h = some (.borrowRes ℓ₀ τ) := by
      rw [State.lookup_set_ne_root Ω_a v hne, hlook]
    have hupd' : (Ω_a.set id v).update h (.borrowRes ℓ₁ τ) = some (Ω_b.set id v) := by
      rw [State.update_set_ne_root Ω_a v (.borrowRes ℓ₁ τ) hne, hupd]; rfl
    exact .stepRes ih hlook' hupd' ((Hole.uniqueAbsIn_set h Ω_a id v).mpr huniq)

theorem RewriteBorrowShrList.set_ne_root {splits : List (Loan × Loan)} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShrList splits Ω₀ Ω₁) {id : Ident} (hnone : Ω₀ id = none) (v : Val) :
    RewriteBorrowShrList splits (Ω₀.set id v) (Ω₁.set id v) := by
  induction hrew with
  | nil _ => exact .nil _
  | cons hstep hrest ih =>
    have hnone₁ := (hstep.eq_none_iff id).mp hnone
    exact .cons (hstep.set_ne_root hnone v) (ih hnone₁)

theorem State.lookupAll_set_ne_root {Ω : State} {hs : List Hole} {v : Val} {id : Ident}
    (hlooks : Ω.lookupAll hs v) (hnone : Ω id = none) (w : Val) :
    (Ω.set id w).lookupAll hs v := by
  intro h hh
  have hlook := hlooks h hh
  have hne := State.root_ne_id_of_lookup_of_eq_none hlook hnone
  rw [State.lookup_set_ne_root Ω w hne, hlook]

theorem State.updateAll_set_ne_root {Ω Ω' : State} {hs : List Hole} {w_upd : Val} {id : Ident}
    (hroots : ∀ h ∈ hs, h.root ≠ .id id)
    (hupds : Ω.updateAll hs w_upd = some Ω') (w : Val) :
    (Ω.set id w).updateAll hs w_upd = some (Ω'.set id w) := by
  induction hs generalizing Ω with
  | nil =>
    simp [State.updateAll] at hupds ⊢
    subst hupds; rfl
  | cons h hs ih =>
    simp only [State.updateAll] at hupds ⊢
    cases hupd₁ : Ω.update h w_upd with
    | none => simp [hupd₁] at hupds
    | some Ω₁ =>
      simp only [hupd₁] at hupds
      have hroot_h := hroots h (.head hs)
      rw [State.update_set_ne_root Ω w w_upd hroot_h, hupd₁]
      exact ih (fun h' hh' => hroots h' (.tail h hh')) hupds

/-- Setting a fresh variable `.var x` to any value `v` with `v.isAnonClearable = true`
    (such as `.lit l` or `.bot τ`) preserves `StateRel`. -/
theorem StateRel.set_var_of_isAnonClearable {Ω_l Ω_r : State}
    (hrel : StateRel Ω_l Ω_r) {x : Var} (hx_l : Ω_l (.var x) = none)
    {v : Val} (hv : v.isAnonClearable = Bool.true) :
    StateRel (Ω_l.set (.var x) v) (Ω_r.set (.var x) v) := by
  have hne_vu : ∀ u₀ : Unnamed, Ident.var x ≠ .unnamed u₀ := fun _ h => Ident.noConfusion h
  have hne_uv : ∀ u₀ : Unnamed, Ident.unnamed u₀ ≠ .var x := fun _ h => Ident.noConfusion h
  induction hrel with
  | refl Ω =>
    exact StateRel.refl (Ω.set (.var x) v)
  | @trans Ω_a Ω_mid Ω_b h₁ _ ih₁ ih₂ =>
    have hx_mid : Ω_mid (.var x) = none := (h₁.var_eq_none_iff x).mp hx_l
    exact StateRel.trans (ih₁ hx_l) (ih₂ hx_mid)
  | @toSymbolic Ω_l Ω_r h w σ τ hlook hplain hfresh hupd hsize hty huniq =>
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    have hlook' : (Ω_l.set (.var x) v).lookup h = some w := by
      rw [State.lookup_set_ne_root Ω_l v hne, hlook]
    have hupd' : (Ω_l.set (.var x) v).update h (.sym σ τ) = some (Ω_r.set (.var x) v) := by
      rw [State.update_set_ne_root Ω_l v (.sym σ τ) hne, hupd]; rfl
    exact StateRel.toSymbolic hlook' hplain (hfresh.set_of_isAnonClearable (.var x) hv) hupd' hsize hty
      ((Hole.uniqueAbsIn_set h Ω_l (.var x) v).mpr huniq)
  | @moveValue Ω_l Ω₁ h w u₀ τ hlook hnoOuter hnotInBor hnotInAbs hupd hfresh hsize hnotBot hty =>
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    have hlook' : (Ω_l.set (.var x) v).lookup h = some w := by
      rw [State.lookup_set_ne_root Ω_l v hne, hlook]
    have hupd' : (Ω_l.set (.var x) v).update h (.bot τ) = some (Ω₁.set (.var x) v) := by
      rw [State.update_set_ne_root Ω_l v (.bot τ) hne, hupd]; rfl
    have hfresh' : (Ω₁.set (.var x) v) (.unnamed u₀) = none := by
      rw [State.set_ne _ _ (hne_uv u₀), hfresh]
    rw [State.set_set_comm Ω₁ w v (hne_uv u₀)]
    exact StateRel.moveValue hlook' hnoOuter hnotInBor hnotInAbs hupd' hfresh' hsize hnotBot hty
  | @toAbs Ω_l u₀ w As hlook htoAbs hnodup hfresh =>
    have hlook' : (Ω_l.set (.var x) v) (.unnamed u₀) = some w := by
      rw [State.set_ne _ _ (hne_uv u₀), hlook]
    have hcomm : ((Ω_l.erase (.unnamed u₀)).pushAbsList As).set (.var x) v =
        (((Ω_l.set (.var x) v).erase (.unnamed u₀)).pushAbsList As) := by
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
    exact StateRel.toAbs hlook' htoAbs hnodup (fun A hA => (hfresh A hA).set (.var x) v)
  | @mergeAbs Ω_l A₀ A₁ A hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    refine StateRel.mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs ?_ ?_
    · intro ℓ h₁ h₂
      exact State.not_containsLoanShr_set_of_isAnonClearable (hnoDupShr ℓ h₁ h₂) (.var x) hv
    · intro ℓ h₁ h₂
      obtain ⟨hf, hc⟩ := hnoDupMut ℓ h₁ h₂
      exact ⟨hf.set_of_isAnonClearable (.var x) hv, hc⟩
  | @clearAbs Ω_l A hA hempty huniq =>
    exact StateRel.clearAbs hA hempty huniq
  | @freshMutLoan Ω_l Ω₁ h w ℓ τ u₀ hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs hty =>
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    have hlook' : (Ω_l.set (.var x) v).lookup h = some w := by
      rw [State.lookup_set_ne_root Ω_l v hne, hlook]
    have hupd' : (Ω_l.set (.var x) v).update h (.loanMut ℓ τ) = some (Ω₁.set (.var x) v) := by
      rw [State.update_set_ne_root Ω_l v (.loanMut ℓ τ) hne, hupd]; rfl
    have hfresh' : (Ω₁.set (.var x) v) (.unnamed u₀) = none := by
      rw [State.set_ne _ _ (hne_uv u₀), hfreshAnon]
    rw [State.set_set_comm Ω₁ (.borrowMut ℓ w) v (hne_uv u₀)]
    exact StateRel.freshMutLoan hlook' (hfreshLoan.set_of_isAnonClearable (.var x) hv) hupd' hfresh' hsize
      hnotInShr hnotInAbs hty
  | @freshSharedLoan Ω_l Ω_r h w ℓ hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan =>
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    have hlook' : (Ω_l.set (.var x) v).lookup h = some w := by
      rw [State.lookup_set_ne_root Ω_l v hne, hlook]
    have hupd' : (Ω_l.set (.var x) v).update h (.loanShr ℓ w) = some (Ω_r.set (.var x) v) := by
      rw [State.update_set_ne_root Ω_l v (.loanShr ℓ w) hne, hupd]; rfl
    exact StateRel.freshSharedLoan hlook' (hfreshLoan.set_of_isAnonClearable (.var x) hv) hupd' hnotLoanShr
      ((Hole.uniqueAbsIn_set h Ω_l (.var x) v).mpr huniq) hnotStepShr hcan
  | @reborrowMutBorrow Ω_l Ω₁ h ℓ₀ ℓ₁ w τ u₀ hlook hfreshLoan hupd hfreshAnon hsize huniq hty =>
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    have hlook' : (Ω_l.set (.var x) v).lookup h = some (.borrowMut ℓ₀ w) := by
      rw [State.lookup_set_ne_root Ω_l v hne, hlook]
    have hupd' : (Ω_l.set (.var x) v).update h (.borrowMut ℓ₁ w) = some (Ω₁.set (.var x) v) := by
      rw [State.update_set_ne_root Ω_l v (.borrowMut ℓ₁ w) hne, hupd]; rfl
    have hfresh' : (Ω₁.set (.var x) v) (.unnamed u₀) = none := by
      rw [State.set_ne _ _ (hne_uv u₀), hfreshAnon]
    rw [State.set_set_comm Ω₁ (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)) v (hne_uv u₀)]
    exact StateRel.reborrowMutBorrow hlook' (hfreshLoan.set_of_isAnonClearable (.var x) hv) hupd' hfresh' hsize
      ((Hole.uniqueAbsIn_set h Ω_l (.var x) v).mpr huniq) hty
  | @freshSharedBorrow Ω_l h ℓ w u₀ τ hlook hfreshAnon hty =>
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    have hlook' : (Ω_l.set (.var x) v).lookup h = some (.loanShr ℓ w) := by
      rw [State.lookup_set_ne_root Ω_l v hne, hlook]
    have hfresh' : (Ω_l.set (.var x) v) (.unnamed u₀) = none := by
      rw [State.set_ne _ _ (hne_uv u₀), hfreshAnon]
    rw [State.set_set_comm Ω_l (.borrowShr ℓ τ) v (hne_uv u₀)]
    exact StateRel.freshSharedBorrow hlook' hfresh' hty
  | @reborrowSharedLoan Ω_l Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ w w_keep w_fresh splits absId regions
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    have hlook' : (Ω_l.set (.var x) v).lookup h_loan = some (.loanShr ℓ₀ w) := by
      rw [State.lookup_set_ne_root Ω_l v hne, hlook]
    have hupd' : (Ω_l.set (.var x) v).update h_loan (.loanShr ℓ₁ w_fresh) = some (Ω₁.set (.var x) v) := by
      rw [State.update_set_ne_root Ω_l v (.loanShr ℓ₁ w_fresh) hne, hupd]; rfl
    have hx₁ : Ω₁ (.var x) = none :=
      (State.update_eq_none_iff hlook hupd (.var x)).mpr hx_l
    have hx₂ : Ω₂ (.var x) = none :=
      (hrew.eq_none_iff (.var x)).mp hx₁
    have hx₃ : Ω₃ (.var x) = none :=
      (hrewSplits.eq_none_iff (.var x)).mp hx₂
    refine StateRel.reborrowSharedLoan hlook'
      (hpart.mono_freshSym (fun _ hf => hf.set_of_isAnonClearable (.var x) hv))
      (hfreshLoan.set_of_isAnonClearable (.var x) hv)
      hfreshAbs hupd'
      (State.not_containsLoanShr_set_of_isAnonClearable hnoLoanShr (.var x) hv)
      (hrew.set_ne_root hx₁ v) ?_ hnodupInner ?_
      ((Hole.uniqueAbsIn_set h_loan Ω_l (.var x) v).mpr huniq)
      (fun p hp => (hfreshSplits p hp).set_of_isAnonClearable (.var x) hv)
      hneSplits hnodupSplits (hrewSplits.set_ne_root hx₂ v)
    · rcases hnoMut with rfl | hfn
      · left; rfl
      · right
        intro hnoBor'
        exact (hfn (fun hb => hnoBor' (State.containsBorrowShrRes_set_of_none hx₂ hb))).set_of_isAnonClearable (.var x) hv
    · intro Ω_c' hupd_c' ℓ' hmem'
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
      have hupd_c_set : (Ω_l.set (.var x) v).update h_loan (.lit .unit) = some (Ω_c.set (.var x) v) := by
        rw [State.update_set_ne_root Ω_l v (.lit .unit) hne, hupd_c]; rfl
      rw [hupd_c_set] at hupd_c'
      injection hupd_c' with hEq
      subst hEq
      obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
      exact ⟨State.not_containsLoanShr_set_of_isAnonClearable h₁ (.var x) hv,
        State.not_containsLoanMut_set_of_isAnonClearable h₂ (.var x) hv,
        State.not_containsBorrowMut_set_of_isAnonClearable h₃ (.var x) hv⟩
  | @absEndSharedLoan Ω_l Ω_r h ℓ w hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    have hlook' : (Ω_l.set (.var x) v).lookup h = some (.loanShr ℓ w) := by
      rw [State.lookup_set_ne_root Ω_l v hne, hlook]
    have hupd' : (Ω_l.set (.var x) v).update h w = some (Ω_r.set (.var x) v) := by
      rw [State.update_set_ne_root Ω_l v w hne, hupd]; rfl
    exact StateRel.absEndSharedLoan hinAbs hlook'
      (State.not_containsBorrowShrRes_set_of_isAnonClearable hnoBor (.var x) hv) hupd'
      (hfreshLoan.set_of_isAnonClearable (.var x) hv)
      ((Hole.uniqueAbsIn_set h Ω_l (.var x) v).mpr huniq)
  | @absEndDupSharedBorrow Ω_l A ℓ τ₁ τ₂ pre suf hA hvals hloan huniq =>
    obtain ⟨h_l, v_l, hlook_l⟩ := hloan
    have hne_l := State.root_ne_id_of_lookup_of_eq_none hlook_l hx_l
    have hlook_l' : (Ω_l.set (.var x) v).lookup h_l = some (.loanShr ℓ v_l) := by
      rw [State.lookup_set_ne_root Ω_l v hne_l, hlook_l]
    exact StateRel.absEndDupSharedBorrow hA hvals ⟨h_l, v_l, hlook_l'⟩ huniq
  | @reborrowSharedBorrow Ω_l Ω₁ Ω₂ Ω_r h_loan ℓ₀ ℓ₁ w w_keep w_fresh splits absId regions
      hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    have hne_loan := State.root_ne_id_of_lookup_of_eq_none hloan hx_l
    have hloan' : (Ω_l.set (.var x) v).lookup h_loan = some (.loanShr ℓ₀ w) := by
      rw [State.lookup_set_ne_root Ω_l v hne_loan, hloan]
    have hupd' : (Ω_l.set (.var x) v).update h_loan (.loanShr ℓ₀ w_keep) = some (Ω₁.set (.var x) v) := by
      rw [State.update_set_ne_root Ω_l v (.loanShr ℓ₀ w_keep) hne_loan, hupd]; rfl
    have hx₁ : Ω₁ (.var x) = none :=
      (State.update_eq_none_iff hloan hupd (.var x)).mpr hx_l
    have hx₂ : Ω₂ (.var x) = none :=
      (hrew.eq_none_iff (.var x)).mp hx₁
    refine StateRel.reborrowSharedBorrow hloan'
      (hpart.mono_freshSym (fun _ hf => hf.set_of_isAnonClearable (.var x) hv))
      (hfreshLoan.set_of_isAnonClearable (.var x) hv)
      hfreshAbs hupd' (hrew.set_ne_root hx₁ v) hnodupInner ?_
      ((Hole.uniqueAbsIn_set h_loan Ω_l (.var x) v).mpr huniq)
      (fun p hp => (hfreshSplits p hp).set_of_isAnonClearable (.var x) hv)
      hneSplits hnodupSplits (hrewSplits.set_ne_root hx₂ v)
    intro Ω_c' hupd_c' ℓ' hmem'
    obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hloan (.lit .unit)
    have hupd_c_set : (Ω_l.set (.var x) v).update h_loan (.lit .unit) = some (Ω_c.set (.var x) v) := by
      rw [State.update_set_ne_root Ω_l v (.lit .unit) hne_loan, hupd_c]; rfl
    rw [hupd_c_set] at hupd_c'
    injection hupd_c' with hEq
    subst hEq
    obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
    exact ⟨State.not_containsLoanShr_set_of_isAnonClearable h₁ (.var x) hv,
      State.not_containsLoanMut_set_of_isAnonClearable h₂ (.var x) hv,
      State.not_containsBorrowMut_set_of_isAnonClearable h₃ (.var x) hv⟩
  | @absClearValue Ω_l A w pre suf hA hplain hvals huniq =>
    exact StateRel.absClearValue hA hplain hvals huniq
  | @absDeconstructPair Ω_l A v₀ v₁ pre suf hA hvals hplain₀ hplain₁ huniq =>
    exact StateRel.absDeconstructPair hA hvals hplain₀ hplain₁ huniq
  | @absDeconstructSum Ω_l A w v₀ τ pre suf hA hw hvals hplain huniq =>
    exact StateRel.absDeconstructSum hA hw hvals hplain huniq
  | @anonValue Ω_l u₀ w hfreshAnon hclear =>
    have hfresh' : (Ω_l.set (.var x) v) (.unnamed u₀) = none := by
      rw [State.set_ne _ _ (hne_uv u₀), hfreshAnon]
    rw [State.set_set_comm Ω_l w v (hne_uv u₀)]
    exact StateRel.anonValue hfresh' hclear
  | @absPerm Ω_l A vals' hA hperm huniq =>
    exact StateRel.absPerm hA hperm huniq
  | @substLoan Ω_l ℓ_new ℓ_old hfresh hvalid =>
    have hsub_eq : (Ω_l.substLoan ℓ_new ℓ_old).set (.var x) v =
        (Ω_l.set (.var x) v).substLoan ℓ_new ℓ_old := by
      apply State.ext
      · intro id'
        simp only [State.set_apply, State.substLoan_apply]
        by_cases h₁ : id' == .var x
        · simp [h₁, Val.substLoan_eq_self_of_isAnonClearable hv ℓ_new ℓ_old]
        · simp [h₁]
      · rfl
    rw [hsub_eq]
    exact StateRel.substLoan (hfresh.set_of_isAnonClearable (.var x) hv)
      (hvalid.set_of_isAnonClearable hx_l hv)
  | @botCongr Ω_l Ω_r h τ₁ τ₂ hlook hupd hty huniq =>
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    have hlook' : (Ω_l.set (.var x) v).lookup h = some (.bot τ₁) := by
      rw [State.lookup_set_ne_root Ω_l v hne, hlook]
    have hupd' : (Ω_l.set (.var x) v).update h (.bot τ₂) = some (Ω_r.set (.var x) v) := by
      rw [State.update_set_ne_root Ω_l v (.bot τ₂) hne, hupd]; rfl
    exact StateRel.botCongr hlook' hupd' hty
      ((Hole.uniqueAbsIn_set h Ω_l (.var x) v).mpr huniq)
  | @borrowCongr Ω_l Ω_r h ℓ τ₁ τ₂ v₁ v₂ hv hlook hupd hty huniq =>
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    have hlook' : (Ω_l.set (.var x) v).lookup h = some v₁ := by
      rw [State.lookup_set_ne_root Ω_l v hne, hlook]
    have hupd' : (Ω_l.set (.var x) v).update h v₂ = some (Ω_r.set (.var x) v) := by
      rw [State.update_set_ne_root Ω_l v v₂ hne, hupd]; rfl
    exact StateRel.borrowCongr hv hlook' hupd' hty
      ((Hole.uniqueAbsIn_set h Ω_l (.var x) v).mpr huniq)

theorem ValStateRel.of_isAnonClearable {Ω_l Ω_r : State} (hrel : StateRel Ω_l Ω_r)
    {v : Val} (hv : v.isAnonClearable = Bool.true) :
    ValStateRel v Ω_l v Ω_r := by
  intro x hx_l _
  exact hrel.set_var_of_isAnonClearable hx_l hv

theorem InitVars.preserves_rel {Ω_l Ω_r Ω'_r : State} {xs : List (Var × Ty)}
    (hrel : StateRel Ω_l Ω_r)
    (hinit : InitVars Ω_r xs Ω'_r) :
    ∃ Ω'_l, InitVars Ω_l xs Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  induction hinit generalizing Ω_l with
  | nil _ =>
    exact ⟨Ω_l, .nil Ω_l, hrel⟩
  | @cons Ω_r _ x τ _ hfresh _ ih =>
    have hfresh_l : Ω_l (.var x) = none := (hrel.var_eq_none_iff x).mpr hfresh
    have hrel₁ : StateRel (Ω_l.set (.var x) (.bot τ)) (Ω_r.set (.var x) (.bot τ)) :=
      hrel.set_var_of_isAnonClearable hfresh_l rfl
    obtain ⟨Ω'_l, hinit_l, hrel'⟩ := ih hrel₁
    exact ⟨Ω'_l, .cons hfresh_l hinit_l, hrel'⟩

end LeanDev.LLBCSharp
