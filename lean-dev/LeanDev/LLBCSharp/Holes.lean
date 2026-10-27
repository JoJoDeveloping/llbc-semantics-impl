/-
  Holes, Place Resolution, and Read Rules for LLBC, LLBC+, and LLBC#
  (Figure 2 of `pdf/rules.pdf` and Figures 35–37 of arXiv:2404.02680 in explicit-hole style).
-/
import LeanDev.LLBCSharp.Syntax

namespace LeanDev.LLBCSharp

/-- Value steps (`δ ::= fst | snd | left | right | borrow^m | loan^s`). -/
inductive ValStep where
  | fst
  | snd
  | left
  | right
  | borrowMut
  | loanShr
  deriving DecidableEq, Repr, Inhabited

namespace ValStep

/-- Whether this step goes inside a borrowed value (`borrow^m` or `loan^s`). -/
def isBorrowed : ValStep → Bool
  | .borrowMut | .loanShr => Bool.true
  | .fst | .snd | .left | .right => Bool.false

/-- Whether this step goes inside a shared value (`loan^s`). -/
def isShared : ValStep → Bool
  | .loanShr => Bool.true
  | .fst | .snd | .left | .right | .borrowMut => Bool.false

end ValStep

/-- Holes (`h ::= id | (A_id, idx) | h.δ`) addressing positions in either the variable
    environment `Ω.env` or a region abstraction in `Ω.abs`. -/
inductive Hole where
  | id (id : Ident)
  | abs (absId : AbsId) (idx : Nat)
  | step (h : Hole) (δ : ValStep)
  deriving DecidableEq, Repr, Inhabited

namespace Hole

/-- Whether a hole is rooted inside a region abstraction (`A_id`). -/
def insideAbs : Hole → Bool
  | .id _ => Bool.false
  | .abs _ _ => Bool.true
  | .step h _ => h.insideAbs

/-- Whether a hole is inside a borrowed value (`borrow^m` or `loan^s`). -/
def insideBorrowedValue : Hole → Bool
  | .id _ | .abs _ _ => Bool.false
  | .step h δ => δ.isBorrowed || h.insideBorrowedValue

/-- Whether a hole is inside a shared value (`loan^s`). -/
def insideSharedValue : Hole → Bool
  | .id _ | .abs _ _ => Bool.false
  | .step h δ => δ.isShared || h.insideSharedValue

/-- Whether `h₁` is a prefix of `h₂` (i.e. `h₂` is inside or equal to `h₁`). -/
def IsPrefixOf (h₁ : Hole) : Hole → Prop
  | .id i => h₁ = .id i
  | .abs absId idx => h₁ = .abs absId idx
  | .step h₂ δ => h₁ = .step h₂ δ ∨ IsPrefixOf h₁ h₂

/-- Two holes are disjoint if neither is a prefix of the other. -/
def Disjoint (h₁ h₂ : Hole) : Prop :=
  ¬ h₁.IsPrefixOf h₂ ∧ ¬ h₂.IsPrefixOf h₁

end Hole

namespace State

/-- Hole lookup `Ω(h)` (Figure 2, extended with region abstraction entries). -/
def lookup (Ω : State) : Hole → Option Val
  | .id i => Ω i
  | .abs absId idx =>
    match Ω.findAbs? absId with
    | some A => A.vals[idx]?
    | none => none
  | .step h .fst =>
    match Ω.lookup h with
    | some (.pair v₀ _) => some v₀
    | _ => none
  | .step h .snd =>
    match Ω.lookup h with
    | some (.pair _ v₁) => some v₁
    | _ => none
  | .step h .left =>
    match Ω.lookup h with
    | some (.left v _) => some v
    | _ => none
  | .step h .right =>
    match Ω.lookup h with
    | some (.right v _) => some v
    | _ => none
  | .step h .borrowMut =>
    match Ω.lookup h with
    | some (.borrowMut _ v) => some v
    | _ => none
  | .step h .loanShr =>
    match Ω.lookup h with
    | some (.loanShr _ v) => some v
    | _ => none

/-- Hole update `Ω[h ← w]` (Figure 2, extended with region abstraction entries). -/
def update (Ω : State) : Hole → Val → Option State
  | .id i, w => some (Ω.set i w)
  | .abs absId idx, w =>
    match Ω.findAbs? absId with
    | some A =>
      if idx < A.vals.length then
        some (Ω.updateAbsVals absId (A.vals.set idx w))
      else
        none
    | none => none
  | .step h .fst, w =>
    match Ω.lookup h with
    | some (.pair _ v₁) => Ω.update h (.pair w v₁)
    | _ => none
  | .step h .snd, w =>
    match Ω.lookup h with
    | some (.pair v₀ _) => Ω.update h (.pair v₀ w)
    | _ => none
  | .step h .left, w =>
    match Ω.lookup h with
    | some (.left _ τ₁) => Ω.update h (.left w τ₁)
    | _ => none
  | .step h .right, w =>
    match Ω.lookup h with
    | some (.right _ τ₀) => Ω.update h (.right w τ₀)
    | _ => none
  | .step h .borrowMut, w =>
    match Ω.lookup h with
    | some (.borrowMut ℓ _) => Ω.update h (.borrowMut ℓ w)
    | _ => none
  | .step h .loanShr, w =>
    match Ω.lookup h with
    | some (.loanShr ℓ _) => Ω.update h (.loanShr ℓ w)
    | _ => none

theorem set_self (Ω : State) (id : Ident) (w : Val) :
    (Ω.set id w) id = some w := by
  simp

theorem set_ne (Ω : State) {id id' : Ident} (w : Val) (hne : id' ≠ id) :
    (Ω.set id w) id' = Ω id' := by
  simp [hne]

/-- If `Ω.abs = []`, any hole with `Ω.lookup h = some v` cannot be rooted in a region abstraction. -/
theorem lookup_insideAbs_false_of_abs_nil {Ω : State} (habs : Ω.abs = []) {h : Hole} {v : Val}
    (hlook : Ω.lookup h = some v) : h.insideAbs = Bool.false := by
  induction h generalizing v with
  | id _ => rfl
  | abs absId idx =>
    simp [lookup, findAbs?, habs] at hlook
  | step h δ ih =>
    cases δ <;> simp only [lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; exact ih hpair
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; exact ih hpair
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; exact ih hleft
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; exact ih hright
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor; exact ih hbor
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan; exact ih hloan

/-- Updating a hole outside region abstractions preserves `Ω.abs`. -/
theorem update_abs_eq_of_not_insideAbs {Ω Ω' : State} {h : Hole} {w : Val}
    (hnotAbs : h.insideAbs = Bool.false) (hupd : Ω.update h w = some Ω') :
    Ω'.abs = Ω.abs := by
  induction h generalizing w Ω' with
  | id i =>
    simp [update] at hupd
    subst hupd; rfl
  | abs _ _ =>
    simp [Hole.insideAbs] at hnotAbs
  | step h δ ih =>
    simp [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [update] at hupd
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

/-- If `Ω.abs = []`, updating any hole preserves `Ω'.abs = []`. -/
theorem update_abs_nil {Ω Ω' : State} (habs : Ω.abs = []) {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') : Ω'.abs = [] := by
  induction h generalizing w Ω' with
  | id i =>
    simp [update] at hupd
    subst hupd; exact habs
  | abs absId idx =>
    simp [update, findAbs?, habs] at hupd
  | step h δ ih =>
    cases δ <;> simp only [update] at hupd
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

/-- For a hole outside region abstractions (`h.insideAbs = false`), if `Ω(h)` is defined,
    updating `Ω[h ← w]` succeeds and looking up `h` yields `w`. -/
theorem update_lookup_self_of_not_insideAbs {Ω : State} {h : Hole} {v : Val}
    (hnotAbs : h.insideAbs = Bool.false)
    (hlookup : Ω.lookup h = some v) (w : Val) :
    ∃ Ω', Ω.update h w = some Ω' ∧ Ω'.lookup h = some w := by
  induction h generalizing v w with
  | id i =>
    refine ⟨Ω.set i w, rfl, ?_⟩
    simp [lookup]
  | abs _ _ =>
    simp [Hole.insideAbs] at hnotAbs
  | step h δ ih =>
    simp [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [lookup] at hlookup
    · split at hlookup <;> try contradiction
      rename_i v₀ v₁ hpair
      obtain ⟨Ω', hupd, hlook'⟩ := ih hnotAbs hpair (.pair w v₁)
      exact ⟨Ω', by simp [update, hpair, hupd], by simp [lookup, hlook']⟩
    · split at hlookup <;> try contradiction
      rename_i v₀ v₁ hpair
      obtain ⟨Ω', hupd, hlook'⟩ := ih hnotAbs hpair (.pair v₀ w)
      exact ⟨Ω', by simp [update, hpair, hupd], by simp [lookup, hlook']⟩
    · split at hlookup <;> try contradiction
      rename_i v₀ τ₁ hleft
      obtain ⟨Ω', hupd, hlook'⟩ := ih hnotAbs hleft (.left w τ₁)
      exact ⟨Ω', by simp [update, hleft, hupd], by simp [lookup, hlook']⟩
    · split at hlookup <;> try contradiction
      rename_i v₀ τ₀ hright
      obtain ⟨Ω', hupd, hlook'⟩ := ih hnotAbs hright (.right w τ₀)
      exact ⟨Ω', by simp [update, hright, hupd], by simp [lookup, hlook']⟩
    · split at hlookup <;> try contradiction
      rename_i ℓ v₀ hbor
      obtain ⟨Ω', hupd, hlook'⟩ := ih hnotAbs hbor (.borrowMut ℓ w)
      exact ⟨Ω', by simp [update, hbor, hupd], by simp [lookup, hlook']⟩
    · split at hlookup <;> try contradiction
      rename_i ℓ v₀ hloan
      obtain ⟨Ω', hupd, hlook'⟩ := ih hnotAbs hloan (.loanShr ℓ w)
      exact ⟨Ω', by simp [update, hloan, hupd], by simp [lookup, hlook']⟩

/-- Any valid index `idx` in `l₁` has a corresponding index `idx'` in any permutation `l₂`
    with `l₂[idx']? = some v` and preserving permutation under `List.set`. -/
theorem perm_exists_index_of_getElem? {α : Type _} {l₁ l₂ : List α} (hperm : l₁.Perm l₂) :
    ∀ {idx : Nat} {v : α}, l₁[idx]? = some v →
      ∃ idx' : Nat, l₂[idx']? = some v ∧ ∀ w : α, (l₁.set idx w).Perm (l₂.set idx' w) := by
  induction hperm with
  | nil =>
    intro idx v h
    simp at h
  | cons x hperm ih =>
    intro idx v h
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨0, rfl, fun w => .cons w hperm⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      obtain ⟨i', hi', hset⟩ := ih h
      exact ⟨i' + 1, hi', fun w => .cons x (hset w)⟩
  | swap x y l =>
    intro idx v h
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨1, rfl, fun w => .swap x w l⟩
    | succ i =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        exact ⟨0, rfl, fun w => .swap w y l⟩
      | succ j =>
        simp only [List.getElem?_cons_succ] at h
        exact ⟨j + 2, h, fun w => .swap x y (l.set j w)⟩
  | trans _ _ ih₁ ih₂ =>
    intro idx v h
    obtain ⟨idx₁, h₁, hset₁⟩ := ih₁ h
    obtain ⟨idx₂, h₂, hset₂⟩ := ih₂ h₁
    exact ⟨idx₂, h₂, fun w => (hset₁ w).trans (hset₂ w)⟩

@[simp]
theorem findAbs?_set (Ω : State) (id : Ident) (w : Val) (absId : AbsId) :
    (Ω.set id w).findAbs? absId = Ω.findAbs? absId := rfl

@[simp]
theorem set_updateAbsVals (Ω : State) (id : Ident) (w : Val) (absId : AbsId) (vals' : List Val) :
    (Ω.updateAbsVals absId vals').set id w = (Ω.set id w).updateAbsVals absId vals' := rfl

theorem updateAbsVals_updateAbsVals (Ω : State) (absId : AbsId) (vals₁ vals₂ : List Val) :
    (Ω.updateAbsVals absId vals₁).updateAbsVals absId vals₂ = Ω.updateAbsVals absId vals₂ := by
  cases Ω with
  | mk env abs =>
    simp only [updateAbsVals, mk.injEq, true_and]
    induction abs with
    | nil => rfl
    | cons A As ih =>
      simp only [List.map_cons, List.cons.injEq]
      refine ⟨?_, ih⟩
      by_cases h : A.absId == absId <;> simp [h]

theorem updateAbsVals_comm (Ω : State) {absId₁ absId₂ : AbsId} (hne : absId₁ ≠ absId₂)
    (vals₁ vals₂ : List Val) :
    (Ω.updateAbsVals absId₁ vals₁).updateAbsVals absId₂ vals₂ =
      (Ω.updateAbsVals absId₂ vals₂).updateAbsVals absId₁ vals₁ := by
  cases Ω with
  | mk env abs =>
    simp only [updateAbsVals, mk.injEq, true_and]
    induction abs with
    | nil => rfl
    | cons A As ih =>
      simp only [List.map_cons, List.cons.injEq]
      refine ⟨?_, ih⟩
      by_cases h₁ : A.absId == absId₁
      · have hEq₁ : A.absId = absId₁ := eq_of_beq h₁
        have h₂ : (A.absId == absId₂) = Bool.false := beq_false_of_ne (hEq₁ ▸ hne)
        simp [h₁, h₂]
      · by_cases h₂ : A.absId == absId₂ <;> simp [h₁, h₂]

theorem findAbs?_updateAbsVals_self {Ω : State} {absId : AbsId} {A : RegionAbs}
    (hA : Ω.findAbs? absId = some A) (vals' : List Val) :
    (Ω.updateAbsVals absId vals').findAbs? absId = some { A with vals := vals' } := by
  cases Ω with
  | mk env abs =>
    simp only [findAbs?, updateAbsVals] at hA ⊢
    induction abs with
    | nil => simp at hA
    | cons B Bs ih =>
      simp only [List.find?_cons, List.map_cons] at hA ⊢
      cases h : B.absId == absId
      · simp only [h, Bool.false_eq_true, ↓reduceIte] at hA ⊢
        exact ih hA
      · simp only [h, ↓reduceIte, Option.some.injEq] at hA ⊢
        subst hA
        simp

theorem findAbs?_updateAbsVals_ne (Ω : State) {absId absId' : AbsId}
    (hne : absId' ≠ absId) (vals' : List Val) :
    (Ω.updateAbsVals absId vals').findAbs? absId' = Ω.findAbs? absId' := by
  cases Ω with
  | mk env abs =>
    simp only [findAbs?, updateAbsVals]
    induction abs with
    | nil => rfl
    | cons B Bs ih =>
      simp only [List.map_cons, List.find?_cons]
      cases h : B.absId == absId
      · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      · have hEq : B.absId = absId := eq_of_beq h
        have h' : (B.absId == absId') = Bool.false := beq_false_of_ne (hEq ▸ Ne.symm hne)
        simp only [↓reduceIte, h', ih]

theorem lookup_updateAbsVals_of_not_insideAbs {Ω : State} {h : Hole}
    (hnotAbs : h.insideAbs = Bool.false) (absId : AbsId) (vals' : List Val) :
    (Ω.updateAbsVals absId vals').lookup h = Ω.lookup h := by
  induction h with
  | id i => rfl
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [lookup, ih hnotAbs]

/-- Hole relocation under a permutation of a region abstraction's values (`A.vals.Perm vals'`):
    any valid hole `h` in `Ω` (with `Ω.lookup h = some v`) corresponds to a hole `h'` in
    `Ω.updateAbsVals A.absId vals'` with the same flags, same lookup value `v`, and such that
    any update at `h` in `Ω` corresponds to an update at `h'` in `Ω.updateAbsVals A.absId vals'`
    whose resulting state is again a value-list permutation on `A.absId`. -/
theorem lookup_update_of_perm_absVals {Ω : State} {A : RegionAbs} {vals' : List Val}
    (hA : Ω.findAbs? A.absId = some A) (hperm : A.vals.Perm vals')
    {h : Hole} {v : Val} (hlook : Ω.lookup h = some v) :
    ∃ h' : Hole,
      h'.insideAbs = h.insideAbs ∧
      h'.insideBorrowedValue = h.insideBorrowedValue ∧
      h'.insideSharedValue = h.insideSharedValue ∧
      (h.insideAbs = Bool.false → h' = h) ∧
      (Ω.updateAbsVals A.absId vals').lookup h' = some v ∧
      ∀ (w : Val) (Ω₁ : State), Ω.update h w = some Ω₁ →
        ∃ (A₁ : RegionAbs) (vals₁' : List Val),
          Ω₁.findAbs? A.absId = some A₁ ∧
          A₁.vals.Perm vals₁' ∧
          (Ω.updateAbsVals A.absId vals').update h' w =
            some (Ω₁.updateAbsVals A.absId vals₁') := by
  induction h generalizing v with
  | id i =>
    refine ⟨.id i, rfl, rfl, rfl, fun _ => rfl, hlook, ?_⟩
    intro w Ω₁ hupd
    simp only [update, Option.some.injEq] at hupd
    subst hupd
    exact ⟨A, vals', hA, hperm, rfl⟩
  | abs absId₂ idx =>
    simp only [lookup] at hlook
    cases hfind₂ : Ω.findAbs? absId₂ with
    | none => simp [hfind₂] at hlook
    | some A₂ =>
      simp only [hfind₂] at hlook
      by_cases hEq : absId₂ = A.absId
      · subst hEq
        rw [hA] at hfind₂
        injection hfind₂ with hA_eq
        subst hA_eq
        obtain ⟨idx', hidx', hset⟩ := perm_exists_index_of_getElem? hperm hlook
        refine ⟨.abs A.absId idx', rfl, rfl, rfl, (by intro h; simp [Hole.insideAbs] at h), ?_, ?_⟩
        · simp [lookup, findAbs?_updateAbsVals_self hA, hidx']
        · intro w Ω₁ hupd
          have hlen : idx < A.vals.length := (List.getElem?_eq_some_iff.mp hlook).1
          have hlen' : idx' < vals'.length := (List.getElem?_eq_some_iff.mp hidx').1
          simp only [update, hA, hlen, ↓reduceIte, Option.some.injEq] at hupd
          subst hupd
          refine ⟨{ A with vals := A.vals.set idx w }, vals'.set idx' w,
            findAbs?_updateAbsVals_self hA (A.vals.set idx w), hset w, ?_⟩
          simp [update, findAbs?_updateAbsVals_self hA, hlen', updateAbsVals_updateAbsVals]
      · refine ⟨.abs absId₂ idx, rfl, rfl, rfl, (by intro h; simp [Hole.insideAbs] at h), ?_, ?_⟩
        · simp [lookup, findAbs?_updateAbsVals_ne Ω hEq vals', hfind₂, hlook]
        · intro w Ω₁ hupd
          have hlen : idx < A₂.vals.length := (List.getElem?_eq_some_iff.mp hlook).1
          simp only [update, hfind₂, hlen, ↓reduceIte, Option.some.injEq] at hupd
          subst hupd
          refine ⟨A, vals', ?_, hperm, ?_⟩
          · rw [findAbs?_updateAbsVals_ne Ω (Ne.symm hEq)]
            exact hA
          · simp [update, findAbs?_updateAbsVals_ne Ω hEq vals', hfind₂, hlen,
              updateAbsVals_comm Ω (Ne.symm hEq)]
  | step h₀ δ ih =>
    cases δ <;> simp only [lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      cases hlook
      obtain ⟨h₀', hinsAbs, hinsBor, hinsShr, hnotAbs, hlook₀', hupd₀⟩ := ih hpair
      refine ⟨.step h₀' .fst, hinsAbs,
        by simp [Hole.insideBorrowedValue, hinsBor],
        by simp [Hole.insideSharedValue, hinsShr],
        fun h => by simp [Hole.insideAbs] at h; rw [hnotAbs h],
        by simp [lookup, hlook₀'], ?_⟩
      intro w Ω₁ hupd
      simp only [update, hpair, hlook₀'] at hupd ⊢
      exact hupd₀ (.pair w v₁) Ω₁ hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      cases hlook
      obtain ⟨h₀', hinsAbs, hinsBor, hinsShr, hnotAbs, hlook₀', hupd₀⟩ := ih hpair
      refine ⟨.step h₀' .snd, hinsAbs,
        by simp [Hole.insideBorrowedValue, hinsBor],
        by simp [Hole.insideSharedValue, hinsShr],
        fun h => by simp [Hole.insideAbs] at h; rw [hnotAbs h],
        by simp [lookup, hlook₀'], ?_⟩
      intro w Ω₁ hupd
      simp only [update, hpair, hlook₀'] at hupd ⊢
      exact hupd₀ (.pair v₀ w) Ω₁ hupd
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft
      cases hlook
      obtain ⟨h₀', hinsAbs, hinsBor, hinsShr, hnotAbs, hlook₀', hupd₀⟩ := ih hleft
      refine ⟨.step h₀' .left, hinsAbs,
        by simp [Hole.insideBorrowedValue, hinsBor],
        by simp [Hole.insideSharedValue, hinsShr],
        fun h => by simp [Hole.insideAbs] at h; rw [hnotAbs h],
        by simp [lookup, hlook₀'], ?_⟩
      intro w Ω₁ hupd
      simp only [update, hleft, hlook₀'] at hupd ⊢
      exact hupd₀ (.left w τ₁) Ω₁ hupd
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright
      cases hlook
      obtain ⟨h₀', hinsAbs, hinsBor, hinsShr, hnotAbs, hlook₀', hupd₀⟩ := ih hright
      refine ⟨.step h₀' .right, hinsAbs,
        by simp [Hole.insideBorrowedValue, hinsBor],
        by simp [Hole.insideSharedValue, hinsShr],
        fun h => by simp [Hole.insideAbs] at h; rw [hnotAbs h],
        by simp [lookup, hlook₀'], ?_⟩
      intro w Ω₁ hupd
      simp only [update, hright, hlook₀'] at hupd ⊢
      exact hupd₀ (.right w τ₀) Ω₁ hupd
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor
      cases hlook
      obtain ⟨h₀', hinsAbs, hinsBor, hinsShr, hnotAbs, hlook₀', hupd₀⟩ := ih hbor
      refine ⟨.step h₀' .borrowMut, hinsAbs,
        by simp [Hole.insideBorrowedValue, hinsBor],
        by simp [Hole.insideSharedValue, hinsShr],
        fun h => by simp [Hole.insideAbs] at h; rw [hnotAbs h],
        by simp [lookup, hlook₀'], ?_⟩
      intro w Ω₁ hupd
      simp only [update, hbor, hlook₀'] at hupd ⊢
      exact hupd₀ (.borrowMut ℓ w) Ω₁ hupd
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan
      cases hlook
      obtain ⟨h₀', hinsAbs, hinsBor, hinsShr, hnotAbs, hlook₀', hupd₀⟩ := ih hloan
      refine ⟨.step h₀' .loanShr, hinsAbs,
        by simp [Hole.insideBorrowedValue, hinsBor],
        by simp [Hole.insideSharedValue, hinsShr],
        fun h => by simp [Hole.insideAbs] at h; rw [hnotAbs h],
        by simp [lookup, hlook₀'], ?_⟩
      intro w Ω₁ hupd
      simp only [update, hloan, hlook₀'] at hupd ⊢
      exact hupd₀ (.loanShr ℓ w) Ω₁ hupd

end State

/-- Access capability (`k ∈ {imm, mut, mov}`). -/
inductive Cap where
  | imm
  | mut
  | mov
  deriving DecidableEq, Repr, Inhabited

mutual

/-- Place-to-hole resolution `Ω ⊢ p ⇒^k h` (Figure 2 of `pdf/rules.pdf`). -/
inductive ResolvePlace (Ω : State) : Cap → Place → Hole → Prop where
  /-- `P-Base`: `x ∈ dom(Ω)` implies `Ω ⊢ (x : τ) ⇒^k x`. -/
  | base {k : Cap} {x : Var} {τ : Ty} (hdom : Ω.inDom x) :
      ResolvePlace Ω k (.var x τ) (.id (.var x))

  /-- `P-ProjPair-Fst`: `Ω ⊢ p →^k h` and `Ω(h) = (v₀, v₁)` implies `Ω ⊢ p.fst ⇒^k h.fst`. -/
  | projPairFst {k : Cap} {p : Place} {h : Hole} {v₀ v₁ : Val}
      (hp : ResolvePlaceIn Ω k p h)
      (hlook : Ω.lookup h = some (.pair v₀ v₁)) :
      ResolvePlace Ω k (.proj p .fst) (.step h .fst)

  /-- `P-ProjPair-Snd`: `Ω ⊢ p →^k h`, `Ω(h) = (v₀, v₁)`, and `v₀.sizeof = p.ty.fstSize`
      implies `Ω ⊢ p.snd ⇒^k h.snd`. -/
  | projPairSnd {k : Cap} {p : Place} {h : Hole} {v₀ v₁ : Val}
      (hp : ResolvePlaceIn Ω k p h)
      (hlook : Ω.lookup h = some (.pair v₀ v₁))
      (hfst : v₀.sizeof = p.ty.fstSize := by rfl) :
      ResolvePlace Ω k (.proj p .snd) (.step h .snd)

  /-- `P-ProjSum-Left`: `Ω ⊢ p →^k h` and `Ω(h) = Left v` implies `Ω ⊢ p.left ⇒^k h.left`. -/
  | projSumLeft {k : Cap} {p : Place} {h : Hole} {v : Val} {τ₁ : Ty}
      (hp : ResolvePlaceIn Ω k p h)
      (hlook : Ω.lookup h = some (.left v τ₁)) :
      ResolvePlace Ω k (.proj p .left) (.step h .left)

  /-- `P-ProjSum-Right`: `Ω ⊢ p →^k h` and `Ω(h) = Right v` implies `Ω ⊢ p.right ⇒^k h.right`. -/
  | projSumRight {k : Cap} {p : Place} {h : Hole} {v : Val} {τ₀ : Ty}
      (hp : ResolvePlaceIn Ω k p h)
      (hlook : Ω.lookup h = some (.right v τ₀)) :
      ResolvePlace Ω k (.proj p .right) (.step h .right)

  /-- `P-Deref-MutBorrow`: for `k ∈ {imm, mut}`, `Ω ⊢ p →^k h` and
      `Ω(h) = borrow^m ℓ v` implies `Ω ⊢ *p ⇒^k h.borrow^m`. -/
  | derefMutBorrow {k : Cap} {p : Place} {h : Hole} {ℓ : Loan} {v : Val}
      (hk : k = .imm ∨ k = .mut)
      (hp : ResolvePlaceIn Ω k p h)
      (hlook : Ω.lookup h = some (.borrowMut ℓ v)) :
      ResolvePlace Ω k (.deref p) (.step h .borrowMut)

  /-- `P-Deref-SharedBorrow`: `Ω ⊢ p →^imm h`, `Ω(h) = borrow^s ℓ`,
      and `Ω(h_loan) = loan^s ℓ v` implies `Ω ⊢ *p ⇒^imm h_loan`. -/
  | derefSharedBorrow {p : Place} {h h_loan : Hole} {ℓ : Loan} {v : Val}
      (hp : ResolvePlaceIn Ω .imm p h)
      (hlook : Ω.lookup h = some (.borrowShr ℓ))
      (hloan : Ω.lookup h_loan = some (.loanShr ℓ v)) :
      ResolvePlace Ω .imm (.deref p) h_loan

/-- Inner place-to-hole resolution `Ω ⊢ p →^k h` (Figure 2 of `pdf/rules.pdf`). -/
inductive ResolvePlaceIn (Ω : State) : Cap → Place → Hole → Prop where
  /-- `P-Sub`: `Ω ⊢ p ⇒^k h` implies `Ω ⊢ p →^k h`. -/
  | sub {k : Cap} {p : Place} {h : Hole}
      (hp : ResolvePlace Ω k p h) :
      ResolvePlaceIn Ω k p h

  /-- `P-SharedLoan`: `Ω ⊢ p →^imm h` and `Ω(h) = loan^s ℓ v`
      implies `Ω ⊢ p →^imm h.loan^s`. -/
  | sharedLoan {p : Place} {h : Hole} {ℓ : Loan} {v : Val}
      (hp : ResolvePlaceIn Ω .imm p h)
      (hlook : Ω.lookup h = some (.loanShr ℓ v)) :
      ResolvePlaceIn Ω .imm p (.step h .loanShr)

end

/-- Read judgment `⊢ Ω(p) ⇒^k v` (Figure 2 of `pdf/rules.pdf`). -/
inductive ReadPlace (Ω : State) (k : Cap) (p : Place) (v : Val) : Prop where
  /-- `Read`: `Ω ⊢ p ⇒^k h`, `Ω(h) = v`, and `v.sizeof = p.ty.sizeof` implies `⊢ Ω(p) ⇒^k v`. -/
  | mk {h : Hole}
      (hres : ResolvePlace Ω k p h)
      (hlook : Ω.lookup h = some v)
      (hsize : v.sizeof = p.ty.sizeof := by rfl) :
      ReadPlace Ω k p v

/-- Any place resolved with capability `k ≠ .imm` (i.e. `.mut` or `.mov`) never jumps into a
    region abstraction (`h.insideAbs = false`), because only `P-Deref-SharedBorrow` (`k = .imm`)
    can target a hole outside the starting variable's tree. -/
theorem ResolvePlace.insideAbs_false_of_ne_imm {Ω : State} {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlace Ω k p h) (hk : k ≠ .imm) : h.insideAbs = Bool.false := by
  refine @ResolvePlace.rec Ω
    (fun k p h _ => k ≠ .imm → h.insideAbs = Bool.false)
    (fun k p h _ => k ≠ .imm → h.insideAbs = Bool.false)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres hk
  · intro _ _ _ _ _; rfl
  · intro _ _ _ _ _ _ _ ih hk'; exact ih hk'
  · intro _ _ _ _ _ _ _ _ ih hk'; exact ih hk'
  · intro _ _ _ _ _ _ _ ih hk'; exact ih hk'
  · intro _ _ _ _ _ _ _ ih hk'; exact ih hk'
  · intro _ _ _ _ _ _ _ _ ih hk'; exact ih hk'
  · intro _ _ _ _ _ _ _ _ _ hk'; exact False.elim (hk' rfl)
  · intro _ _ _ _ ih hk'; exact ih hk'
  · intro _ _ _ _ _ _ _ hk'; exact False.elim (hk' rfl)

/-- Place resolution (`ResolvePlace`) is preserved under permuting the values of any region
    abstraction `A` (`A.vals.Perm vals'`), relocating the resolved hole `h` to `h'` with
    identical flags, lookup value, and update behavior. -/
theorem ResolvePlace.of_perm_absVals {Ω : State} {A : RegionAbs} {vals' : List Val}
    (hA : Ω.findAbs? A.absId = some A) (hperm : A.vals.Perm vals')
    {k : Cap} {p : Place} {h : Hole} (hres : ResolvePlace Ω k p h) :
    ∃ h' : Hole,
      ResolvePlace (Ω.updateAbsVals A.absId vals') k p h' ∧
      h'.insideAbs = h.insideAbs ∧
      h'.insideBorrowedValue = h.insideBorrowedValue ∧
      h'.insideSharedValue = h.insideSharedValue ∧
      (h.insideAbs = Bool.false → h' = h) ∧
      ∀ v : Val, Ω.lookup h = some v →
        (Ω.updateAbsVals A.absId vals').lookup h' = some v ∧
        ∀ (w : Val) (Ω₁ : State), Ω.update h w = some Ω₁ →
          ∃ (A₁ : RegionAbs) (vals₁' : List Val),
            Ω₁.findAbs? A.absId = some A₁ ∧
            A₁.vals.Perm vals₁' ∧
            (Ω.updateAbsVals A.absId vals').update h' w =
              some (Ω₁.updateAbsVals A.absId vals₁') := by
  let Ω' := Ω.updateAbsVals A.absId vals'
  refine @ResolvePlace.rec Ω
    (fun k p h _ =>
      ∃ h' : Hole,
        ResolvePlace Ω' k p h' ∧
        h'.insideAbs = h.insideAbs ∧
        h'.insideBorrowedValue = h.insideBorrowedValue ∧
        h'.insideSharedValue = h.insideSharedValue ∧
        (h.insideAbs = Bool.false → h' = h) ∧
        ∀ v : Val, Ω.lookup h = some v →
          Ω'.lookup h' = some v ∧
          ∀ (w : Val) (Ω₁ : State), Ω.update h w = some Ω₁ →
            ∃ (A₁ : RegionAbs) (vals₁' : List Val),
              Ω₁.findAbs? A.absId = some A₁ ∧
              A₁.vals.Perm vals₁' ∧
              Ω'.update h' w = some (Ω₁.updateAbsVals A.absId vals₁'))
    (fun k p h _ =>
      ∃ h' : Hole,
        ResolvePlaceIn Ω' k p h' ∧
        h'.insideAbs = h.insideAbs ∧
        h'.insideBorrowedValue = h.insideBorrowedValue ∧
        h'.insideSharedValue = h.insideSharedValue ∧
        (h.insideAbs = Bool.false → h' = h) ∧
        ∀ v : Val, Ω.lookup h = some v →
          Ω'.lookup h' = some v ∧
          ∀ (w : Val) (Ω₁ : State), Ω.update h w = some Ω₁ →
            ∃ (A₁ : RegionAbs) (vals₁' : List Val),
              Ω₁.findAbs? A.absId = some A₁ ∧
              A₁.vals.Perm vals₁' ∧
              Ω'.update h' w = some (Ω₁.updateAbsVals A.absId vals₁'))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres
  · -- base
    intro k x τ hdom
    refine ⟨.id (.var x), .base hdom, rfl, rfl, rfl, fun _ => rfl, ?_⟩
    intro v hlook
    refine ⟨hlook, ?_⟩
    intro w Ω₁ hupd
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    exact ⟨A, vals', hA, hperm, rfl⟩
  · -- projPairFst
    intro k p h₀ v₀ v₁ _ hlook ih
    obtain ⟨h₀', hp', hinsAbs, hinsBor, hinsShr, hnotAbs, hprop⟩ := ih
    obtain ⟨hlook₀', hupd₀⟩ := hprop (.pair v₀ v₁) hlook
    refine ⟨.step h₀' .fst, .projPairFst hp' hlook₀', hinsAbs,
      by simp [Hole.insideBorrowedValue, hinsBor],
      by simp [Hole.insideSharedValue, hinsShr],
      fun h => by simp [Hole.insideAbs] at h; rw [hnotAbs h], ?_⟩
    intro v hv
    simp only [State.lookup, hlook, Option.some.injEq] at hv
    subst hv
    refine ⟨by simp [State.lookup, hlook₀'], ?_⟩
    intro w Ω₁ hupd
    simp only [State.update, hlook, hlook₀'] at hupd ⊢
    exact hupd₀ (.pair w v₁) Ω₁ hupd
  · -- projPairSnd
    intro k p h₀ v₀ v₁ _ hlook hfst ih
    obtain ⟨h₀', hp', hinsAbs, hinsBor, hinsShr, hnotAbs, hprop⟩ := ih
    obtain ⟨hlook₀', hupd₀⟩ := hprop (.pair v₀ v₁) hlook
    refine ⟨.step h₀' .snd, .projPairSnd hp' hlook₀' hfst, hinsAbs,
      by simp [Hole.insideBorrowedValue, hinsBor],
      by simp [Hole.insideSharedValue, hinsShr],
      fun h => by simp [Hole.insideAbs] at h; rw [hnotAbs h], ?_⟩
    intro v hv
    simp only [State.lookup, hlook, Option.some.injEq] at hv
    subst hv
    refine ⟨by simp [State.lookup, hlook₀'], ?_⟩
    intro w Ω₁ hupd
    simp only [State.update, hlook, hlook₀'] at hupd ⊢
    exact hupd₀ (.pair v₀ w) Ω₁ hupd
  · -- projSumLeft
    intro k p h₀ v₀ τ₁ _ hlook ih
    obtain ⟨h₀', hp', hinsAbs, hinsBor, hinsShr, hnotAbs, hprop⟩ := ih
    obtain ⟨hlook₀', hupd₀⟩ := hprop (.left v₀ τ₁) hlook
    refine ⟨.step h₀' .left, .projSumLeft hp' hlook₀', hinsAbs,
      by simp [Hole.insideBorrowedValue, hinsBor],
      by simp [Hole.insideSharedValue, hinsShr],
      fun h => by simp [Hole.insideAbs] at h; rw [hnotAbs h], ?_⟩
    intro v hv
    simp only [State.lookup, hlook, Option.some.injEq] at hv
    subst hv
    refine ⟨by simp [State.lookup, hlook₀'], ?_⟩
    intro w Ω₁ hupd
    simp only [State.update, hlook, hlook₀'] at hupd ⊢
    exact hupd₀ (.left w τ₁) Ω₁ hupd
  · -- projSumRight
    intro k p h₀ v₀ τ₀ _ hlook ih
    obtain ⟨h₀', hp', hinsAbs, hinsBor, hinsShr, hnotAbs, hprop⟩ := ih
    obtain ⟨hlook₀', hupd₀⟩ := hprop (.right v₀ τ₀) hlook
    refine ⟨.step h₀' .right, .projSumRight hp' hlook₀', hinsAbs,
      by simp [Hole.insideBorrowedValue, hinsBor],
      by simp [Hole.insideSharedValue, hinsShr],
      fun h => by simp [Hole.insideAbs] at h; rw [hnotAbs h], ?_⟩
    intro v hv
    simp only [State.lookup, hlook, Option.some.injEq] at hv
    subst hv
    refine ⟨by simp [State.lookup, hlook₀'], ?_⟩
    intro w Ω₁ hupd
    simp only [State.update, hlook, hlook₀'] at hupd ⊢
    exact hupd₀ (.right w τ₀) Ω₁ hupd
  · -- derefMutBorrow
    intro k p h₀ ℓ v₀ hk _ hlook ih
    obtain ⟨h₀', hp', hinsAbs, hinsBor, hinsShr, hnotAbs, hprop⟩ := ih
    obtain ⟨hlook₀', hupd₀⟩ := hprop (.borrowMut ℓ v₀) hlook
    refine ⟨.step h₀' .borrowMut, .derefMutBorrow hk hp' hlook₀', hinsAbs,
      by simp [Hole.insideBorrowedValue, hinsBor],
      by simp [Hole.insideSharedValue, hinsShr],
      fun h => by simp [Hole.insideAbs] at h; rw [hnotAbs h], ?_⟩
    intro v hv
    simp only [State.lookup, hlook, Option.some.injEq] at hv
    subst hv
    refine ⟨by simp [State.lookup, hlook₀'], ?_⟩
    intro w Ω₁ hupd
    simp only [State.update, hlook, hlook₀'] at hupd ⊢
    exact hupd₀ (.borrowMut ℓ w) Ω₁ hupd
  · -- derefSharedBorrow
    intro p h₀ h_loan ℓ v₀ _ hlook hloan ih
    obtain ⟨h₀', hp', _, _, _, _, hprop⟩ := ih
    obtain ⟨hlook₀', _⟩ := hprop (.borrowShr ℓ) hlook
    obtain ⟨h_loan', hinsAbs, hinsBor, hinsShr, hnotAbs, hloan', hupd_loan⟩ :=
      State.lookup_update_of_perm_absVals hA hperm hloan
    refine ⟨h_loan', .derefSharedBorrow hp' hlook₀' hloan', hinsAbs, hinsBor, hinsShr, hnotAbs, ?_⟩
    intro v hv
    rw [hloan] at hv
    injection hv with hv_eq
    subst hv_eq
    exact ⟨hloan', hupd_loan⟩
  · -- sub
    intro k p h₀ _ ih
    obtain ⟨h₀', hp', hinsAbs, hinsBor, hinsShr, hnotAbs, hprop⟩ := ih
    exact ⟨h₀', .sub hp', hinsAbs, hinsBor, hinsShr, hnotAbs, hprop⟩
  · -- sharedLoan
    intro p h₀ ℓ v₀ _ hlook ih
    obtain ⟨h₀', hp', hinsAbs, hinsBor, hinsShr, hnotAbs, hprop⟩ := ih
    obtain ⟨hlook₀', hupd₀⟩ := hprop (.loanShr ℓ v₀) hlook
    refine ⟨.step h₀' .loanShr, .sharedLoan hp' hlook₀', hinsAbs,
      by simp [Hole.insideBorrowedValue, hinsBor],
      by simp [Hole.insideSharedValue, hinsShr],
      fun h => by simp [Hole.insideAbs] at h; rw [hnotAbs h], ?_⟩
    intro v hv
    simp only [State.lookup, hlook, Option.some.injEq] at hv
    subst hv
    refine ⟨by simp [State.lookup, hlook₀'], ?_⟩
    intro w Ω₁ hupd
    simp only [State.update, hlook, hlook₀'] at hupd ⊢
    exact hupd₀ (.loanShr ℓ w) Ω₁ hupd

/-- Reading a place (`ReadPlace`) is preserved under permuting the values of any region
    abstraction `A` (`A.vals.Perm vals'`). -/
theorem ReadPlace.of_perm_absVals {Ω : State} {A : RegionAbs} {vals' : List Val}
    (hA : Ω.findAbs? A.absId = some A) (hperm : A.vals.Perm vals')
    {k : Cap} {p : Place} {v : Val} (hread : ReadPlace Ω k p v) :
    ReadPlace (Ω.updateAbsVals A.absId vals') k p v := by
  cases hread with
  | mk hres hlook hsize =>
    obtain ⟨h', hres', _, _, _, _, hprop⟩ := hres.of_perm_absVals hA hperm
    exact .mk hres' (hprop v hlook).1 hsize

end LeanDev.LLBCSharp
