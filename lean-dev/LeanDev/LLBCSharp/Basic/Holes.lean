/-
  Holes, Place Resolution, and Read Rules for LLBC, LLBC+, and LLBC#
  (Figure 2 of `pdf/rules.pdf` and Figures 35–37 of arXiv:2404.02680 in explicit-hole style).
-/
import LeanDev.LLBCSharp.Basic.State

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

/-- Optional region abstraction identifier at the root of `h` (`some absId` if `h` is rooted in
    `Ω.abs`, `none` if `h` is rooted in `Ω.env`). -/
def absId? : Hole → Option AbsId
  | .id _ => none
  | .abs absId _ => some absId
  | .step h _ => h.absId?

/-- Local abstraction-ID uniqueness for hole `h` in state `Ω`:
    if `h` is rooted at `.abs absId _`, then `Ω.UniqueAbsAt absId` holds; otherwise `True`. -/
def UniqueAbsIn (h : Hole) (Ω : State) : Prop :=
  match h.absId? with
  | some a => Ω.UniqueAbsAt a
  | none => True

instance instDecidableUniqueAbsIn (h : Hole) (Ω : State) : Decidable (h.UniqueAbsIn Ω) := by
  unfold UniqueAbsIn
  cases h.absId? <;> infer_instance

theorem absId?_eq_none_of_insideAbs_false {h : Hole} (hnotAbs : h.insideAbs = Bool.false) :
    h.absId? = none := by
  induction h with
  | id _ => rfl
  | abs _ _ => simp [insideAbs] at hnotAbs
  | step h _ ih => exact ih hnotAbs

theorem uniqueAbsIn_of_insideAbs_false {h : Hole} {Ω : State}
    (hnotAbs : h.insideAbs = Bool.false) : h.UniqueAbsIn Ω := by
  simp [UniqueAbsIn, absId?_eq_none_of_insideAbs_false hnotAbs]

theorem uniqueAbsIn_of_abs_nil {h : Hole} {Ω : State} (hnil : Ω.abs = []) :
    h.UniqueAbsIn Ω := by
  unfold UniqueAbsIn
  cases h.absId? with
  | none => trivial
  | some a => exact State.uniqueAbsAt_of_abs_nil hnil a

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
      h'.absId? = h.absId? ∧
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
    refine ⟨.id i, rfl, rfl, rfl, rfl, fun _ => rfl, hlook, ?_⟩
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
        refine ⟨.abs A.absId idx', rfl, rfl, rfl, rfl, (by intro h; simp [Hole.insideAbs] at h), ?_, ?_⟩
        · simp [lookup, findAbs?_updateAbsVals_self hA, hidx']
        · intro w Ω₁ hupd
          have hlen : idx < A.vals.length := (List.getElem?_eq_some_iff.mp hlook).1
          have hlen' : idx' < vals'.length := (List.getElem?_eq_some_iff.mp hidx').1
          simp only [update, hA, hlen, ↓reduceIte, Option.some.injEq] at hupd
          subst hupd
          refine ⟨{ A with vals := A.vals.set idx w }, vals'.set idx' w,
            findAbs?_updateAbsVals_self hA (A.vals.set idx w), hset w, ?_⟩
          simp [update, findAbs?_updateAbsVals_self hA, hlen', updateAbsVals_updateAbsVals]
      · refine ⟨.abs absId₂ idx, rfl, rfl, rfl, rfl, (by intro h; simp [Hole.insideAbs] at h), ?_, ?_⟩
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
      obtain ⟨h₀', habsId, hinsAbs, hinsBor, hinsShr, hnotAbs, hlook₀', hupd₀⟩ := ih hpair
      refine ⟨.step h₀' .fst, habsId, hinsAbs,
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
      obtain ⟨h₀', habsId, hinsAbs, hinsBor, hinsShr, hnotAbs, hlook₀', hupd₀⟩ := ih hpair
      refine ⟨.step h₀' .snd, habsId, hinsAbs,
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
      obtain ⟨h₀', habsId, hinsAbs, hinsBor, hinsShr, hnotAbs, hlook₀', hupd₀⟩ := ih hleft
      refine ⟨.step h₀' .left, habsId, hinsAbs,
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
      obtain ⟨h₀', habsId, hinsAbs, hinsBor, hinsShr, hnotAbs, hlook₀', hupd₀⟩ := ih hright
      refine ⟨.step h₀' .right, habsId, hinsAbs,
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
      obtain ⟨h₀', habsId, hinsAbs, hinsBor, hinsShr, hnotAbs, hlook₀', hupd₀⟩ := ih hbor
      refine ⟨.step h₀' .borrowMut, habsId, hinsAbs,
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
      obtain ⟨h₀', habsId, hinsAbs, hinsBor, hinsShr, hnotAbs, hlook₀', hupd₀⟩ := ih hloan
      refine ⟨.step h₀' .loanShr, habsId, hinsAbs,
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

  /-- `P-Deref-SharedBorrow`: `Ω ⊢ p →^imm h`, `Ω(h) = borrow^s ℓ τ_b`,
      and `Ω(h_loan) = loan^s ℓ v` implies `Ω ⊢ *p ⇒^imm h_loan`. -/
  | derefSharedBorrow {p : Place} {h h_loan : Hole} {ℓ : Loan} {τ_b : Ty} {v : Val}
      (hp : ResolvePlaceIn Ω .imm p h)
      (hlook : Ω.lookup h = some (.borrowShr ℓ τ_b))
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

/-- `ResolvePlace` can never resolve to `.step h₀ .loanShr` when the value at that hole is not a `.loanShr`. -/
theorem ResolvePlace.ne_step_loanShr_of_not_loanShr {Ω : State} {k : Cap} {p : Place} {h₀ : Hole}
    (hres : ResolvePlace Ω k p (.step h₀ .loanShr)) {u : Val}
    (hlook : Ω.lookup (.step h₀ .loanShr) = some u)
    (hnot : ∀ ℓ w, u ≠ .loanShr ℓ w) : False := by
  cases hres with
  | derefSharedBorrow _ _ hloan =>
    rw [hloan] at hlook
    cases hlook
    exact hnot _ _ rfl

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
  · intro _ _ _ _ _ _ _ _ _ _ hk'; exact False.elim (hk' rfl)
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
      h'.absId? = h.absId? ∧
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
        h'.absId? = h.absId? ∧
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
        h'.absId? = h.absId? ∧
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
    refine ⟨.id (.var x), .base hdom, rfl, rfl, rfl, rfl, fun _ => rfl, ?_⟩
    intro v hlook
    refine ⟨hlook, ?_⟩
    intro w Ω₁ hupd
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    exact ⟨A, vals', hA, hperm, rfl⟩
  · -- projPairFst
    intro k p h₀ v₀ v₁ _ hlook ih
    obtain ⟨h₀', hp', habsId, hinsAbs, hinsBor, hinsShr, hnotAbs, hprop⟩ := ih
    obtain ⟨hlook₀', hupd₀⟩ := hprop (.pair v₀ v₁) hlook
    refine ⟨.step h₀' .fst, .projPairFst hp' hlook₀', habsId, hinsAbs,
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
    obtain ⟨h₀', hp', habsId, hinsAbs, hinsBor, hinsShr, hnotAbs, hprop⟩ := ih
    obtain ⟨hlook₀', hupd₀⟩ := hprop (.pair v₀ v₁) hlook
    refine ⟨.step h₀' .snd, .projPairSnd hp' hlook₀' hfst, habsId, hinsAbs,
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
    obtain ⟨h₀', hp', habsId, hinsAbs, hinsBor, hinsShr, hnotAbs, hprop⟩ := ih
    obtain ⟨hlook₀', hupd₀⟩ := hprop (.left v₀ τ₁) hlook
    refine ⟨.step h₀' .left, .projSumLeft hp' hlook₀', habsId, hinsAbs,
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
    obtain ⟨h₀', hp', habsId, hinsAbs, hinsBor, hinsShr, hnotAbs, hprop⟩ := ih
    obtain ⟨hlook₀', hupd₀⟩ := hprop (.right v₀ τ₀) hlook
    refine ⟨.step h₀' .right, .projSumRight hp' hlook₀', habsId, hinsAbs,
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
    obtain ⟨h₀', hp', habsId, hinsAbs, hinsBor, hinsShr, hnotAbs, hprop⟩ := ih
    obtain ⟨hlook₀', hupd₀⟩ := hprop (.borrowMut ℓ v₀) hlook
    refine ⟨.step h₀' .borrowMut, .derefMutBorrow hk hp' hlook₀', habsId, hinsAbs,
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
    intro p h₀ h_loan ℓ τ_b v₀ _ hlook hloan ih
    obtain ⟨h₀', hp', _, _, _, _, _, hprop⟩ := ih
    obtain ⟨hlook₀', _⟩ := hprop (.borrowShr ℓ τ_b) hlook
    obtain ⟨h_loan', habsId, hinsAbs, hinsBor, hinsShr, hnotAbs, hloan', hupd_loan⟩ :=
      State.lookup_update_of_perm_absVals hA hperm hloan
    refine ⟨h_loan', .derefSharedBorrow hp' hlook₀' hloan', habsId, hinsAbs, hinsBor, hinsShr, hnotAbs, ?_⟩
    intro v hv
    rw [hloan] at hv
    injection hv with hv_eq
    subst hv_eq
    exact ⟨hloan', hupd_loan⟩
  · -- sub
    intro k p h₀ _ ih
    obtain ⟨h₀', hp', habsId, hinsAbs, hinsBor, hinsShr, hnotAbs, hprop⟩ := ih
    exact ⟨h₀', .sub hp', habsId, hinsAbs, hinsBor, hinsShr, hnotAbs, hprop⟩
  · -- sharedLoan
    intro p h₀ ℓ v₀ _ hlook ih
    obtain ⟨h₀', hp', habsId, hinsAbs, hinsBor, hinsShr, hnotAbs, hprop⟩ := ih
    obtain ⟨hlook₀', hupd₀⟩ := hprop (.loanShr ℓ v₀) hlook
    refine ⟨.step h₀' .loanShr, .sharedLoan hp' hlook₀', habsId, hinsAbs,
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
    obtain ⟨h', hres', _, _, _, _, _, hprop⟩ := hres.of_perm_absVals hA hperm
    exact .mk hres' (hprop v hlook).1 hsize

@[simp]
theorem State.uniqueAbsAt_set (Ω : State) (id : Ident) (w : Val) (a : AbsId) :
    (Ω.set id w).UniqueAbsAt a ↔ Ω.UniqueAbsAt a := Iff.rfl

@[simp]
theorem State.uniqueAbsAt_erase (Ω : State) (id : Ident) (a : AbsId) :
    (Ω.erase id).UniqueAbsAt a ↔ Ω.UniqueAbsAt a := Iff.rfl

@[simp]
theorem State.uniqueAbsAt_updateAbsVals (Ω : State) (absId : AbsId) (vals' : List Val) (a : AbsId) :
    (Ω.updateAbsVals absId vals').UniqueAbsAt a ↔ Ω.UniqueAbsAt a := by
  simp only [State.UniqueAbsAt, State.updateAbsVals]
  have hEq : (Ω.abs.map (fun A => if A.absId == absId then { A with vals := vals' } else A)).countP
      (fun B => B.absId == a) = Ω.abs.countP (fun B => B.absId == a) := by
    rw [List.countP_map]
    congr 1
    funext A
    simp only [Function.comp_def]
    by_cases h : A.absId == absId <;> simp [h]
  rw [hEq]

private theorem countP_filter_le {α : Type _} (p q : α → Bool) (xs : List α) :
    (xs.filter q).countP p ≤ xs.countP p := by
  induction xs with
  | nil => simp
  | cons hd tl ih =>
    cases hq : q hd <;> cases hp : p hd <;> simp [hq, hp] <;> omega

theorem State.UniqueAbsAt.removeAbs {Ω : State} {a : AbsId}
    (huniq : Ω.UniqueAbsAt a) (absId : AbsId) :
    (Ω.removeAbs absId).UniqueAbsAt a := by
  simp only [State.UniqueAbsAt, State.removeAbs] at huniq ⊢
  exact Nat.le_trans (countP_filter_le _ _ _) huniq

theorem State.UniqueAbsAt.of_update {Ω Ω' : State} {h : Hole} {w : Val} {a : AbsId}
    (huniq : Ω.UniqueAbsAt a) (hupd : Ω.update h w = some Ω') :
    Ω'.UniqueAbsAt a := by
  induction h generalizing Ω w Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd; exact huniq
  | abs absId idx =>
    simp only [State.update] at hupd
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd <;> simp only [Option.some.injEq, reduceCtorEq] at hupd
      subst hupd
      exact (State.uniqueAbsAt_updateAbsVals Ω absId _ a).mpr huniq
  | step h δ ih =>
    cases δ <;> simp only [State.update] at hupd
    all_goals
      split at hupd <;> try contradiction
      exact ih huniq hupd

theorem Hole.UniqueAbsIn.of_update {Ω Ω' : State} {h h' : Hole} {w : Val}
    (huniq : h'.UniqueAbsIn Ω) (hupd : Ω.update h w = some Ω') :
    h'.UniqueAbsIn Ω' := by
  unfold Hole.UniqueAbsIn at huniq ⊢
  cases habs : h'.absId? with
  | none => trivial
  | some a =>
    rw [habs] at huniq
    exact huniq.of_update hupd

@[simp]
theorem Hole.uniqueAbsIn_set (h : Hole) (Ω : State) (id : Ident) (w : Val) :
    h.UniqueAbsIn (Ω.set id w) ↔ h.UniqueAbsIn Ω := by
  unfold Hole.UniqueAbsIn
  cases h.absId? <;> simp

@[simp]
theorem Hole.uniqueAbsIn_erase (h : Hole) (Ω : State) (id : Ident) :
    h.UniqueAbsIn (Ω.erase id) ↔ h.UniqueAbsIn Ω := by
  unfold Hole.UniqueAbsIn
  cases h.absId? <;> simp

@[simp]
theorem Hole.uniqueAbsIn_updateAbsVals (h : Hole) (Ω : State) (absId : AbsId) (vals' : List Val) :
    h.UniqueAbsIn (Ω.updateAbsVals absId vals') ↔ h.UniqueAbsIn Ω := by
  unfold Hole.UniqueAbsIn
  cases h.absId? <;> simp

@[simp]
theorem Hole.uniqueAbsIn_step (h : Hole) (δ : ValStep) (Ω : State) :
    (Hole.step h δ).UniqueAbsIn Ω ↔ h.UniqueAbsIn Ω := Iff.rfl

theorem Hole.UniqueAbsIn.of_absId?_eq {h h' : Hole} {Ω : State}
    (heq : h'.absId? = h.absId?) (huniq : h.UniqueAbsIn Ω) :
    h'.UniqueAbsIn Ω := by
  unfold Hole.UniqueAbsIn at huniq ⊢
  rw [heq]
  exact huniq

theorem Hole.UniqueAbsIn.removeAbs {h : Hole} {Ω : State}
    (huniq : h.UniqueAbsIn Ω) (absId : AbsId) :
    h.UniqueAbsIn (Ω.removeAbs absId) := by
  unfold Hole.UniqueAbsIn at huniq ⊢
  cases habs : h.absId? with
  | none => trivial
  | some a =>
    rw [habs] at huniq
    exact huniq.removeAbs absId

theorem State.UniqueAbsAt.pushAbs_of_ne {Ω : State} {A : RegionAbs} {a : AbsId}
    (huniq : Ω.UniqueAbsAt a) (hne : A.absId ≠ a) :
    (Ω.pushAbs A).UniqueAbsAt a := by
  simp only [State.UniqueAbsAt, State.pushAbs, List.countP_append, List.countP_cons,
    List.countP_nil, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  exact huniq

theorem State.UniqueAbsAt.pushAbs_of_freshAbsId {Ω : State} {A : RegionAbs}
    (hfresh : Ω.FreshAbsId A.absId) :
    (Ω.pushAbs A).UniqueAbsAt A.absId := by
  simp only [State.UniqueAbsAt, State.pushAbs, List.countP_append, List.countP_cons,
    List.countP_nil, beq_self_eq_true, ↓reduceIte]
  have hzero : Ω.abs.countP (fun B => B.absId == A.absId) = 0 := by
    rw [List.countP_eq_zero]
    intro B hB
    simp only [beq_iff_eq]
    intro hEq
    exact hfresh ⟨B, hB, hEq⟩
  omega

theorem Hole.findAbs?_isSome_of_lookup_absId? {Ω : State} {h : Hole} {v : Val} {a : AbsId}
    (hlook : Ω.lookup h = some v) (habs : h.absId? = some a) :
    (Ω.findAbs? a).isSome = Bool.true := by
  induction h generalizing v with
  | id _ => simp [Hole.absId?] at habs
  | abs absId idx =>
    simp only [Hole.absId?, Option.some.injEq] at habs
    subst habs
    simp only [State.lookup] at hlook
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hlook
    | some _ => rfl
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;>
      (split at hlook <;> try contradiction) <;>
      exact ih ‹_› habs

theorem Hole.UniqueAbsIn.pushAbs_of_lookup_freshAbsId {h : Hole} {Ω : State} {v : Val} {A : RegionAbs}
    (huniq : h.UniqueAbsIn Ω) (hlook : Ω.lookup h = some v) (hfresh : Ω.FreshAbsId A.absId) :
    h.UniqueAbsIn (Ω.pushAbs A) := by
  unfold Hole.UniqueAbsIn at huniq ⊢
  cases habs : h.absId? with
  | none => trivial
  | some a =>
    rw [habs] at huniq
    have hsome := Hole.findAbs?_isSome_of_lookup_absId? hlook habs
    cases hfind : Ω.findAbs? a with
    | none => simp [hfind] at hsome
    | some B =>
      have hBId : B.absId = a := eq_of_beq (List.find?_some (p := fun (C : RegionAbs) => C.absId == a) hfind)
      have hne : A.absId ≠ a := fun hEq => hfresh ⟨B, List.mem_of_find?_eq_some hfind, hBId.trans hEq.symm⟩
      exact huniq.pushAbs_of_ne hne

/-- Updating any hole `h` (in `env` or `abs`) with the value it already holds leaves `Ω` unchanged
    whenever `h.UniqueAbsIn Ω` holds. -/
theorem State.update_self_of_lookup_uniqueAbsIn {Ω : State} {h : Hole} {v : Val}
    (huniq : h.UniqueAbsIn Ω) (hlook : Ω.lookup h = some v) :
    Ω.update h v = some Ω := by
  induction h generalizing v with
  | id i =>
    simp only [State.lookup] at hlook
    simp only [State.update, Option.some.injEq]
    apply State.ext
    · intro id'
      simp only [State.set_apply]
      by_cases hEq : id' == i
      · rw [eq_of_beq hEq]; simp [hlook]
      · simp [hEq]
    · rfl
  | abs absId idx =>
    simp only [Hole.UniqueAbsIn, Hole.absId?, State.UniqueAbsAt] at huniq
    simp only [State.lookup, State.update] at hlook ⊢
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hlook
    | some A =>
      simp only [hfind] at hlook ⊢
      have hlt : idx < A.vals.length := by
        obtain ⟨h, _⟩ := List.getElem?_eq_some_iff.mp hlook
        exact h
      have hset : A.vals.set idx v = A.vals := by
        obtain ⟨_, hv⟩ := List.getElem?_eq_some_iff.mp hlook
        subst hv
        exact List.set_getElem_self hlt
      simp only [hlt, ↓reduceIte, hset, Option.some.injEq]
      apply State.ext
      · intro id'; rfl
      · simp only [State.updateAbsVals]
        have hfind' : Ω.abs.find? (fun B => B.absId == absId) = some A := hfind
        have hmemA : A ∈ Ω.abs := List.mem_of_find?_eq_some hfind'
        have hIdA : (A.absId == absId) = Bool.true :=
          List.find?_some (p := fun (B : RegionAbs) => B.absId == absId) hfind'
        have honlyA : ∀ B ∈ Ω.abs, (B.absId == absId) = Bool.true → B = A := by
          clear hlook hlt hset hfind hfind'
          revert hmemA huniq
          generalize Ω.abs = xs
          intro huniq hmemA
          induction xs with
          | nil => intro _ h; nomatch h
          | cons hd tl ih =>
            rcases List.mem_cons.mp hmemA with rfl | hmem_tl
            · simp [hIdA] at huniq
              intro B hB hBId
              rcases List.mem_cons.mp hB with rfl | hB_tl
              · rfl
              · exact False.elim (huniq B hB_tl (eq_of_beq hBId))
            · by_cases hhd : (hd.absId == absId) = Bool.true
              · simp [hhd] at huniq
                exact False.elim (huniq A hmem_tl (eq_of_beq hIdA))
              · simp only [Bool.not_eq_true] at hhd
                simp [hhd] at huniq
                intro B hB hBId
                rcases List.mem_cons.mp hB with rfl | hB_tl
                · rw [hhd] at hBId; cases hBId
                · exact ih huniq hmem_tl B hB_tl hBId
        calc
          Ω.abs.map (fun B => if B.absId == absId then { B with vals := A.vals } else B)
            = Ω.abs.map id := by
              apply List.map_congr_left
              intro B hB
              by_cases hBId : (B.absId == absId) = Bool.true
              · have hBA := honlyA B hB hBId
                simp [hBA]
              · simp only [Bool.not_eq_true] at hBId
                simp [hBId]
          _ = Ω.abs := List.map_id Ω.abs
  | step h δ ih =>
    have huniq₀ : h.UniqueAbsIn Ω := huniq
    cases δ <;> simp only [State.lookup] at hlook <;> simp only [State.update]
    · split at hlook <;> try contradiction
      rename_i hpair; cases hlook; exact ih huniq₀ hpair
    · split at hlook <;> try contradiction
      rename_i hpair; cases hlook; exact ih huniq₀ hpair
    · split at hlook <;> try contradiction
      rename_i hleft; cases hlook; exact ih huniq₀ hleft
    · split at hlook <;> try contradiction
      rename_i hright; cases hlook; exact ih huniq₀ hright
    · split at hlook <;> try contradiction
      rename_i hbor; cases hlook; exact ih huniq₀ hbor
    · split at hlook <;> try contradiction
      rename_i hloan; cases hlook; exact ih huniq₀ hloan

/-! ## Root of a Hole (`HoleRoot`) and Unconditional `lookup`/`update` Algebra -/

/-- The root of a `Hole`: either an environment identifier `.id i` or a region abstraction slot `.abs absId idx`. -/
inductive HoleRoot where
  | id (id : Ident)
  | abs (absId : AbsId) (idx : Nat)
  deriving DecidableEq, Repr, Inhabited

namespace Hole

/-- Extract the root (`.id i` or `.abs absId idx`) of a `Hole`. -/
def root : Hole → HoleRoot
  | .id i => .id i
  | .abs absId idx => .abs absId idx
  | .step h _ => h.root

/-- Convert a `HoleRoot` into a root `Hole`. -/
def ofRoot : HoleRoot → Hole
  | .id i => .id i
  | .abs absId idx => .abs absId idx

@[simp]
theorem root_ofRoot (r : HoleRoot) : (ofRoot r).root = r := by
  cases r <;> rfl

@[simp]
theorem insideAbs_ofRoot_id (i : Ident) : (ofRoot (.id i)).insideAbs = Bool.false := rfl

@[simp]
theorem insideAbs_ofRoot_abs (absId : AbsId) (idx : Nat) : (ofRoot (.abs absId idx)).insideAbs = Bool.true := rfl

theorem root_eq_id_of_not_insideAbs {h : Hole} (hnot : h.insideAbs = Bool.false) :
    ∃ i : Ident, h.root = .id i := by
  induction h with
  | id i => exact ⟨i, rfl⟩
  | abs _ _ => simp [insideAbs] at hnot
  | step h _ ih => exact ih hnot

theorem insideAbs_eq_false_of_root_id {h : Hole} {i : Ident} (hr : h.root = .id i) :
    h.insideAbs = Bool.false := by
  induction h with
  | id _ => rfl
  | abs _ _ => cases hr
  | step h _ ih => exact ih hr

theorem insideAbs_eq_true_of_root_abs {h : Hole} {absId : AbsId} {idx : Nat}
    (hr : h.root = .abs absId idx) :
    h.insideAbs = Bool.true := by
  induction h with
  | id _ => cases hr
  | abs _ _ => rfl
  | step h _ ih => exact ih hr

end Hole

namespace State

theorem set_set_self (Ω : State) (id : Ident) (w₁ w₂ : Val) :
    (Ω.set id w₁).set id w₂ = Ω.set id w₂ := by
  apply State.ext
  · intro id'
    simp only [State.set_apply]
    split <;> rfl
  · rfl

theorem set_set_comm (Ω : State) {id₁ id₂ : Ident} (w₁ w₂ : Val) (hne : id₁ ≠ id₂) :
    (Ω.set id₁ w₁).set id₂ w₂ = (Ω.set id₂ w₂).set id₁ w₁ := by
  apply State.ext
  · intro id'
    simp only [State.set_apply]
    by_cases h₁ : id' == id₁ <;> by_cases h₂ : id' == id₂
    · have e₁ : id' = id₁ := eq_of_beq h₁
      have e₂ : id' = id₂ := eq_of_beq h₂
      exact False.elim (hne (e₁.symm.trans e₂))
    · simp [h₁, h₂]
    · simp [h₁, h₂]
    · simp [h₁, h₂]
  · rfl

theorem set_self_of_eq {Ω : State} {id : Ident} {v : Val} (h : Ω id = some v) :
    Ω.set id v = Ω := by
  apply State.ext
  · intro id'
    simp only [State.set_apply]
    split
    · rename_i heq
      have e : id' = id := eq_of_beq heq
      subst e
      exact h.symm
    · rfl
  · rfl

/-- If `Ω[h ← w] = some Ω'`, then `Ω'(h) = some w`. -/
theorem lookup_of_update {Ω Ω' : State} {h : Hole} {w : Val} (hupd : Ω.update h w = some Ω') :
    Ω'.lookup h = some w := by
  induction h generalizing w Ω' with
  | id i =>
    simp [update] at hupd
    subst hupd
    simp [lookup]
  | abs absId idx =>
    simp only [update] at hupd
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      rename_i hlt
      simp only [Option.some.injEq] at hupd
      subst hupd
      simp [lookup, findAbs?_updateAbsVals_self hfind, hlt]
  | step h δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      simp [lookup, ih hupd]
    · split at hupd <;> try contradiction
      simp [lookup, ih hupd]
    · split at hupd <;> try contradiction
      simp [lookup, ih hupd]
    · split at hupd <;> try contradiction
      simp [lookup, ih hupd]
    · split at hupd <;> try contradiction
      simp [lookup, ih hupd]
    · split at hupd <;> try contradiction
      simp [lookup, ih hupd]

/-- Unconditional `update_lookup_self`: for any hole `h` (both in `env` and in `abs`),
    if `Ω.lookup h = some v`, then `Ω.update h w` succeeds and looks up to `w`. -/
theorem update_lookup_self {Ω : State} {h : Hole} {v : Val}
    (hlook : Ω.lookup h = some v) (w : Val) :
    ∃ Ω', Ω.update h w = some Ω' ∧ Ω'.lookup h = some w := by
  induction h generalizing v w with
  | id i =>
    exact ⟨Ω.set i w, rfl, by simp [lookup]⟩
  | abs absId idx =>
    simp only [lookup] at hlook
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hlook
    | some A =>
      simp only [hfind] at hlook
      have hlt : idx < A.vals.length := (List.getElem?_eq_some_iff.mp hlook).1
      have hupd : Ω.update (.abs absId idx) w = some (Ω.updateAbsVals absId (A.vals.set idx w)) := by
        simp [update, hfind, hlt]
      exact ⟨Ω.updateAbsVals absId (A.vals.set idx w), hupd, lookup_of_update hupd⟩
  | step h δ ih =>
    cases δ <;> simp only [lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      obtain ⟨Ω', hupd, hlook'⟩ := ih hpair (.pair w v₁)
      exact ⟨Ω', by simp [update, hpair, hupd], by simp [lookup, hlook']⟩
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      obtain ⟨Ω', hupd, hlook'⟩ := ih hpair (.pair v₀ w)
      exact ⟨Ω', by simp [update, hpair, hupd], by simp [lookup, hlook']⟩
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft
      obtain ⟨Ω', hupd, hlook'⟩ := ih hleft (.left w τ₁)
      exact ⟨Ω', by simp [update, hleft, hupd], by simp [lookup, hlook']⟩
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright
      obtain ⟨Ω', hupd, hlook'⟩ := ih hright (.right w τ₀)
      exact ⟨Ω', by simp [update, hright, hupd], by simp [lookup, hlook']⟩
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor
      obtain ⟨Ω', hupd, hlook'⟩ := ih hbor (.borrowMut ℓ w)
      exact ⟨Ω', by simp [update, hbor, hupd], by simp [lookup, hlook']⟩
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan
      obtain ⟨Ω', hupd, hlook'⟩ := ih hloan (.loanShr ℓ w)
      exact ⟨Ω', by simp [update, hloan, hupd], by simp [lookup, hlook']⟩

/-- Updating a hole `h` twice overwrites the first update: if `Ω[h ← w₁] = some Ω₁`,
    then `Ω₁[h ← w₂] = Ω[h ← w₂]`. -/
theorem update_idem {Ω Ω₁ : State} {h : Hole} {w₁ : Val}
    (hupd : Ω.update h w₁ = some Ω₁) (w₂ : Val) :
    Ω₁.update h w₂ = Ω.update h w₂ := by
  induction h generalizing w₁ w₂ Ω₁ with
  | id i =>
    simp [update] at hupd
    subst hupd
    simp [update, set_set_self]
  | abs absId idx =>
    simp only [update] at hupd ⊢
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      rename_i hlt
      simp only [Option.some.injEq] at hupd
      subst hupd
      simp [findAbs?_updateAbsVals_self hfind, hlt, updateAbsVals_updateAbsVals]
  | step h δ ih =>
    cases δ <;> simp only [update] at hupd ⊢
    · split at hupd <;> try contradiction
      simp [lookup_of_update hupd, ih hupd]
    · split at hupd <;> try contradiction
      simp [lookup_of_update hupd, ih hupd]
    · split at hupd <;> try contradiction
      simp [lookup_of_update hupd, ih hupd]
    · split at hupd <;> try contradiction
      simp [lookup_of_update hupd, ih hupd]
    · split at hupd <;> try contradiction
      simp [lookup_of_update hupd, ih hupd]
    · split at hupd <;> try contradiction
      simp [lookup_of_update hupd, ih hupd]

/-- Updating a hole outside region abstractions with the value it already holds leaves `Ω` unchanged. -/
theorem update_self_of_lookup_not_insideAbs {Ω : State} {h : Hole} {v : Val}
    (hnotAbs : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some v) :
    Ω.update h v = some Ω := by
  induction h generalizing v with
  | id i =>
    simp [lookup] at hlook
    simp [update, set_self_of_eq hlook]
  | abs _ _ =>
    simp [Hole.insideAbs] at hnotAbs
  | step h δ ih =>
    simp [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [lookup] at hlook <;> simp only [update]
    · split at hlook <;> try contradiction
      rename_i hpair; cases hlook; exact ih hnotAbs hpair
    · split at hlook <;> try contradiction
      rename_i hpair; cases hlook; exact ih hnotAbs hpair
    · split at hlook <;> try contradiction
      rename_i hleft; cases hlook; exact ih hnotAbs hleft
    · split at hlook <;> try contradiction
      rename_i hright; cases hlook; exact ih hnotAbs hright
    · split at hlook <;> try contradiction
      rename_i hbor; cases hlook; exact ih hnotAbs hbor
    · split at hlook <;> try contradiction
      rename_i hloan; cases hlook; exact ih hnotAbs hloan

/-- If `Ω.lookup h = some v`, then `Ω.lookup (Hole.ofRoot h.root)` is `some`. -/
theorem lookup_root_isSome {Ω : State} {h : Hole} {v : Val} (hlook : Ω.lookup h = some v) :
    ∃ v₀, Ω.lookup (Hole.ofRoot h.root) = some v₀ := by
  induction h generalizing v with
  | id i => exact ⟨v, hlook⟩
  | abs absId idx => exact ⟨v, hlook⟩
  | step h δ ih =>
    cases δ <;> simp only [lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i hpair; exact ih hpair
    · split at hlook <;> try contradiction
      rename_i hpair; exact ih hpair
    · split at hlook <;> try contradiction
      rename_i hleft; exact ih hleft
    · split at hlook <;> try contradiction
      rename_i hright; exact ih hright
    · split at hlook <;> try contradiction
      rename_i hbor; exact ih hbor
    · split at hlook <;> try contradiction
      rename_i hloan; exact ih hloan

/-- Updating `h` does not change `Ω id` when `h.root ≠ .id id`. -/
theorem update_apply_ne_root {Ω Ω' : State} {h : Hole} {w : Val} {id : Ident}
    (hupd : Ω.update h w = some Ω') (hne : h.root ≠ .id id) :
    Ω' id = Ω id := by
  induction h generalizing w Ω' with
  | id i =>
    simp [Hole.root] at hne
    simp [update] at hupd
    subst hupd
    exact set_ne Ω w (Ne.symm hne)
  | abs absId idx =>
    simp only [update] at hupd
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      simp only [Option.some.injEq] at hupd
      subst hupd
      rfl
  | step h δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      exact ih hupd hne
    · split at hupd <;> try contradiction
      exact ih hupd hne
    · split at hupd <;> try contradiction
      exact ih hupd hne
    · split at hupd <;> try contradiction
      exact ih hupd hne
    · split at hupd <;> try contradiction
      exact ih hupd hne
    · split at hupd <;> try contradiction
      exact ih hupd hne

/-- Updating `h` with `h.root = .id id` produces a `some` binding at `id`. -/
theorem update_root_id_isSome {Ω Ω' : State} {h : Hole} {w : Val} {id : Ident}
    (hupd : Ω.update h w = some Ω') (hr : h.root = .id id) :
    ∃ v₀, Ω' id = some v₀ := by
  induction h generalizing w Ω' with
  | id i =>
    injection hr with hEq
    subst hEq
    simp [update] at hupd
    subst hupd
    exact ⟨w, set_self Ω i w⟩
  | abs _ _ => cases hr
  | step h δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      exact ih hupd hr
    · split at hupd <;> try contradiction
      exact ih hupd hr
    · split at hupd <;> try contradiction
      exact ih hupd hr
    · split at hupd <;> try contradiction
      exact ih hupd hr
    · split at hupd <;> try contradiction
      exact ih hupd hr
    · split at hupd <;> try contradiction
      exact ih hupd hr

/-- Updating an existing hole `h` in `Ω` preserves which environment identifiers are `none`. -/
theorem update_eq_none_iff {Ω Ω' : State} {h : Hole} {v w : Val}
    (hlook : Ω.lookup h = some v) (hupd : Ω.update h w = some Ω') (id : Ident) :
    Ω' id = none ↔ Ω id = none := by
  by_cases hr : h.root = .id id
  · obtain ⟨v₁, hv₁⟩ := lookup_root_isSome hlook
    rw [hr] at hv₁
    simp only [Hole.ofRoot, lookup] at hv₁
    obtain ⟨v₂, hv₂⟩ := update_root_id_isSome hupd hr
    simp [hv₁, hv₂]
  · rw [update_apply_ne_root hupd hr]

/-- Setting an identifier `id` with `h.root ≠ .id id` does not affect `lookup h`. -/
theorem lookup_set_ne_root (Ω : State) {h : Hole} {id : Ident} (v₀ : Val) (hne : h.root ≠ .id id) :
    (Ω.set id v₀).lookup h = Ω.lookup h := by
  induction h with
  | id i =>
    simp [Hole.root] at hne
    simp [lookup, set_ne _ _ hne]
  | abs absId idx =>
    rfl
  | step h δ ih =>
    cases δ <;> simp [lookup, ih hne]

/-- Setting an identifier `id` with `h.root ≠ .id id` commutes with `update h`. -/
theorem update_set_ne_root (Ω : State) {h : Hole} {id : Ident} (v₀ w : Val) (hne : h.root ≠ .id id) :
    (Ω.set id v₀).update h w = (Ω.update h w).map (fun Ω' => Ω'.set id v₀) := by
  induction h generalizing w with
  | id i =>
    simp [Hole.root] at hne
    simp [update, set_set_comm _ _ _ (Ne.symm hne)]
  | abs absId idx =>
    simp only [update, findAbs?_set]
    cases Ω.findAbs? absId with
    | none => rfl
    | some A =>
      split <;> simp [set_updateAbsVals]
  | step h δ ih =>
    have hlook_eq := lookup_set_ne_root Ω (h := h) v₀ hne
    cases δ <;> simp only [update] <;> rw [hlook_eq]
    · split <;> simp [ih _ hne]
    · split <;> simp [ih _ hne]
    · split <;> simp [ih _ hne]
    · split <;> simp [ih _ hne]
    · split <;> simp [ih _ hne]
    · split <;> simp [ih _ hne]

end State

/-! ## Value Holes (`ValHole`), `Hole.append`, and Prefix / Disjointness Algebra -/

/-- A path of `ValStep`s inside a `Val` (`V[·]` in arXiv:2404.02680). -/
inductive ValHole where
  | here : ValHole
  | step (vh : ValHole) (δ : ValStep) : ValHole
  deriving DecidableEq, Repr, Inhabited

namespace Val

/-- Subvalue lookup `v(vh)` along a `ValHole`. -/
def lookup (v : Val) : ValHole → Option Val
  | .here => some v
  | .step vh .fst =>
    match v.lookup vh with
    | some (.pair v₀ _) => some v₀
    | _ => none
  | .step vh .snd =>
    match v.lookup vh with
    | some (.pair _ v₁) => some v₁
    | _ => none
  | .step vh .left =>
    match v.lookup vh with
    | some (.left v₀ _) => some v₀
    | _ => none
  | .step vh .right =>
    match v.lookup vh with
    | some (.right v₀ _) => some v₀
    | _ => none
  | .step vh .borrowMut =>
    match v.lookup vh with
    | some (.borrowMut _ v₀) => some v₀
    | _ => none
  | .step vh .loanShr =>
    match v.lookup vh with
    | some (.loanShr _ v₀) => some v₀
    | _ => none

/-- Subvalue update `v[vh ← w]` along a `ValHole`. -/
def update (v : Val) : ValHole → Val → Option Val
  | .here, w => some w
  | .step vh .fst, w =>
    match v.lookup vh with
    | some (.pair _ v₁) => v.update vh (.pair w v₁)
    | _ => none
  | .step vh .snd, w =>
    match v.lookup vh with
    | some (.pair v₀ _) => v.update vh (.pair v₀ w)
    | _ => none
  | .step vh .left, w =>
    match v.lookup vh with
    | some (.left _ τ₁) => v.update vh (.left w τ₁)
    | _ => none
  | .step vh .right, w =>
    match v.lookup vh with
    | some (.right _ τ₀) => v.update vh (.right w τ₀)
    | _ => none
  | .step vh .borrowMut, w =>
    match v.lookup vh with
    | some (.borrowMut ℓ _) => v.update vh (.borrowMut ℓ w)
    | _ => none
  | .step vh .loanShr, w =>
    match v.lookup vh with
    | some (.loanShr ℓ _) => v.update vh (.loanShr ℓ w)
    | _ => none

theorem update_lookup_self (v : Val) (vh : ValHole) {u : Val} (hlook : v.lookup vh = some u) (w : Val) :
    ∃ v', v.update vh w = some v' ∧ v'.lookup vh = some w := by
  induction vh generalizing u w with
  | here =>
    exact ⟨w, rfl, rfl⟩
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      obtain ⟨v', hupd, hlook'⟩ := ih hpair (.pair w v₁)
      exact ⟨v', by simp [update, hpair, hupd], by simp [lookup, hlook']⟩
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      obtain ⟨v', hupd, hlook'⟩ := ih hpair (.pair v₀ w)
      exact ⟨v', by simp [update, hpair, hupd], by simp [lookup, hlook']⟩
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft
      obtain ⟨v', hupd, hlook'⟩ := ih hleft (.left w τ₁)
      exact ⟨v', by simp [update, hleft, hupd], by simp [lookup, hlook']⟩
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright
      obtain ⟨v', hupd, hlook'⟩ := ih hright (.right w τ₀)
      exact ⟨v', by simp [update, hright, hupd], by simp [lookup, hlook']⟩
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor
      obtain ⟨v', hupd, hlook'⟩ := ih hbor (.borrowMut ℓ w)
      exact ⟨v', by simp [update, hbor, hupd], by simp [lookup, hlook']⟩
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan
      obtain ⟨v', hupd, hlook'⟩ := ih hloan (.loanShr ℓ w)
      exact ⟨v', by simp [update, hloan, hupd], by simp [lookup, hlook']⟩

theorem lookup_of_update {v v' : Val} {vh : ValHole} {w : Val} (hupd : v.update vh w = some v') :
    v'.lookup vh = some w := by
  induction vh generalizing w v' with
  | here =>
    simp [update] at hupd
    subst hupd
    rfl
  | step vh δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      simp [lookup, ih hupd]
    · split at hupd <;> try contradiction
      simp [lookup, ih hupd]
    · split at hupd <;> try contradiction
      simp [lookup, ih hupd]
    · split at hupd <;> try contradiction
      simp [lookup, ih hupd]
    · split at hupd <;> try contradiction
      simp [lookup, ih hupd]
    · split at hupd <;> try contradiction
      simp [lookup, ih hupd]

theorem isEnvVal_of_lookup {v u : Val} {vh : ValHole}
    (hv : v.isEnvVal = Bool.true) (hlook : v.lookup vh = some u) :
    u.isEnvVal = Bool.true := by
  induction vh generalizing u with
  | here =>
    simp [lookup] at hlook
    subst hlook; exact hv
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have he := ih hpair; simp [isEnvVal] at he; exact he.1
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have he := ih hpair; simp [isEnvVal] at he; exact he.2
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; cases hlook
      have he := ih hleft; simp [isEnvVal] at he; exact he
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; cases hlook
      have he := ih hright; simp [isEnvVal] at he; exact he
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor; cases hlook
      have he := ih hbor; simp [isEnvVal] at he; exact he
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan; cases hlook
      have he := ih hloan; simp [isEnvVal] at he; exact he

theorem isEnvVal_update {v w v' : Val} {vh : ValHole}
    (hv : v.isEnvVal = Bool.true) (hw : w.isEnvVal = Bool.true)
    (hupd : v.update vh w = some v') :
    v'.isEnvVal = Bool.true := by
  induction vh generalizing w v' with
  | here =>
    simp [update] at hupd
    subst hupd; exact hw
  | step vh δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have he := isEnvVal_of_lookup hv hpair
      simp [isEnvVal] at he
      exact ih (by simp [isEnvVal, hw, he.2]) hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have he := isEnvVal_of_lookup hv hpair
      simp [isEnvVal] at he
      exact ih (by simp [isEnvVal, he.1, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [isEnvVal, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [isEnvVal, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [isEnvVal, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [isEnvVal, hw]) hupd

theorem update_idem {v v' : Val} {vh : ValHole} {w₁ : Val}
    (hupd : v.update vh w₁ = some v') (w₂ : Val) :
    v'.update vh w₂ = v.update vh w₂ := by
  induction vh generalizing w₁ w₂ v' with
  | here =>
    simp [update] at hupd ⊢
  | step vh δ ih =>
    cases δ <;> simp only [update] at hupd ⊢
    · split at hupd <;> try contradiction
      simp [lookup_of_update hupd, ih hupd]
    · split at hupd <;> try contradiction
      simp [lookup_of_update hupd, ih hupd]
    · split at hupd <;> try contradiction
      simp [lookup_of_update hupd, ih hupd]
    · split at hupd <;> try contradiction
      simp [lookup_of_update hupd, ih hupd]
    · split at hupd <;> try contradiction
      simp [lookup_of_update hupd, ih hupd]
    · split at hupd <;> try contradiction
      simp [lookup_of_update hupd, ih hupd]

theorem update_self_of_lookup {v u : Val} {vh : ValHole} (hlook : v.lookup vh = some u) :
    v.update vh u = some v := by
  induction vh generalizing u with
  | here =>
    simp [lookup] at hlook
    simp [update, hlook]
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook <;> simp only [update]
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook; exact ih hmatch
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook; exact ih hmatch
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook; exact ih hmatch
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook; exact ih hmatch
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook; exact ih hmatch
    · split at hlook <;> try contradiction
      rename_i hmatch; cases hlook; exact ih hmatch

theorem update_sizeof_eq {v v' u w : Val} {vh : ValHole}
    (hlook : v.lookup vh = some u) (hupd : v.update vh w = some v') (hsize : w.sizeof = u.sizeof) :
    v'.sizeof = v.sizeof := by
  induction vh generalizing u w v' with
  | here =>
    simp [lookup, update] at hlook hupd
    subst hlook hupd
    exact hsize
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook <;> simp only [update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.sizeof, hsize])
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.sizeof, hsize])
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.sizeof, hsize])
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.sizeof, hsize])
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd rfl
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.sizeof, hsize])

end Val

namespace Hole

/-- Append a `ValHole` path to a `Hole`. -/
def append (h : Hole) : ValHole → Hole
  | .here => h
  | .step vh δ => .step (h.append vh) δ

@[simp]
theorem append_here (h : Hole) : h.append .here = h := rfl

@[simp]
theorem append_step (h : Hole) (vh : ValHole) (δ : ValStep) :
    h.append (.step vh δ) = .step (h.append vh) δ := rfl

@[simp]
theorem root_append (h : Hole) (vh : ValHole) : (h.append vh).root = h.root := by
  induction vh with
  | here => rfl
  | step vh _ ih => exact ih

@[simp]
theorem insideAbs_append (h : Hole) (vh : ValHole) : (h.append vh).insideAbs = h.insideAbs := by
  induction vh with
  | here => rfl
  | step vh _ ih => exact ih

/-- Prepend a single `ValStep` at the head of a `ValHole`. -/
def ValHole.prepend (δ₀ : ValStep) : ValHole → ValHole
  | .here => .step .here δ₀
  | .step vh δ => .step (ValHole.prepend δ₀ vh) δ

theorem append_prepend (h : Hole) (δ₀ : ValStep) (vh : ValHole) :
    h.append (ValHole.prepend δ₀ vh) = (h.step δ₀).append vh := by
  induction vh with
  | here => rfl
  | step vh δ ih => simp [ValHole.prepend, ih]

theorem ValHole.cases_head (vh : ValHole) :
    vh = .here ∨ ∃ δ₀ vh', vh = ValHole.prepend δ₀ vh' := by
  induction vh with
  | here => exact Or.inl rfl
  | step vh δ ih =>
    rcases ih with rfl | ⟨δ₀, vh', rfl⟩
    · exact Or.inr ⟨δ, .here, rfl⟩
    · exact Or.inr ⟨δ₀, .step vh' δ, rfl⟩

/-- `h₁.IsPrefixOf h₂` holds iff `h₂ = h₁.append vh` for some `vh : ValHole`. -/
theorem isPrefixOf_iff_append {h₁ h₂ : Hole} :
    h₁.IsPrefixOf h₂ ↔ ∃ vh : ValHole, h₂ = h₁.append vh := by
  induction h₂ with
  | id i =>
    simp only [IsPrefixOf]
    constructor
    · rintro rfl; exact ⟨.here, rfl⟩
    · rintro ⟨vh, heq⟩
      cases vh with
      | here => exact heq.symm
      | step vh δ => cases heq
  | abs absId idx =>
    simp only [IsPrefixOf]
    constructor
    · rintro rfl; exact ⟨.here, rfl⟩
    · rintro ⟨vh, heq⟩
      cases vh with
      | here => exact heq.symm
      | step vh δ => cases heq
  | step h₂ δ ih =>
    simp only [IsPrefixOf, ih]
    constructor
    · rintro (rfl | ⟨vh, rfl⟩)
      · exact ⟨.here, rfl⟩
      · exact ⟨.step vh δ, rfl⟩
    · rintro ⟨vh, heq⟩
      cases vh with
      | here => exact Or.inl heq.symm
      | step vh δ' =>
        injection heq with h_eq hδ_eq
        subst hδ_eq
        exact Or.inr ⟨vh, h_eq⟩

theorem isPrefixOf_refl (h : Hole) : h.IsPrefixOf h :=
  isPrefixOf_iff_append.mpr ⟨.here, rfl⟩

theorem isPrefixOf_append (h : Hole) (vh : ValHole) : h.IsPrefixOf (h.append vh) :=
  isPrefixOf_iff_append.mpr ⟨vh, rfl⟩

theorem root_eq_of_isPrefixOf {h₁ h₂ : Hole} (hp : h₁.IsPrefixOf h₂) :
    h₁.root = h₂.root := by
  obtain ⟨vh, rfl⟩ := isPrefixOf_iff_append.mp hp
  exact (root_append h₁ vh).symm

theorem disjoint_symm {h₁ h₂ : Hole} : h₁.Disjoint h₂ ↔ h₂.Disjoint h₁ :=
  ⟨fun ⟨h₁₂, h₂₁⟩ => ⟨h₂₁, h₁₂⟩, fun ⟨h₂₁, h₁₂⟩ => ⟨h₁₂, h₂₁⟩⟩

theorem disjoint_of_ne_root {h₁ h₂ : Hole} (hne : h₁.root ≠ h₂.root) : h₁.Disjoint h₂ :=
  ⟨fun hp => hne (root_eq_of_isPrefixOf hp), fun hp => hne (root_eq_of_isPrefixOf hp).symm⟩

/-- Every hole `h` is `(Hole.ofRoot h.root).append vh` for some `vh : ValHole`. -/
theorem exists_root_append (h : Hole) : ∃ vh : ValHole, h = (Hole.ofRoot h.root).append vh := by
  induction h with
  | id i => exact ⟨.here, rfl⟩
  | abs absId idx => exact ⟨.here, rfl⟩
  | step h δ ih =>
    obtain ⟨vh, h_eq⟩ := ih
    refine ⟨.step vh δ, ?_⟩
    simp [Hole.root, ← h_eq]

/-- Structural characterization of `¬ h₁.IsPrefixOf h₂`:
    either `h₁.root ≠ h₂.root`, or `h₂` is a strict prefix of `h₁`, or `h₁` and `h₂` diverge at a common prefix `h₀`. -/
theorem not_isPrefixOf_cases {h₁ h₂ : Hole} (hnot : ¬ h₁.IsPrefixOf h₂) :
    h₁.root ≠ h₂.root ∨
    (∃ δ vh, h₁ = (h₂.step δ).append vh) ∨
    (∃ h₀ δ₁ δ₂ vh₁ vh₂, δ₁ ≠ δ₂ ∧ h₁ = (Hole.step h₀ δ₁).append vh₁ ∧ h₂ = (Hole.step h₀ δ₂).append vh₂) := by
  induction h₂ with
  | id i =>
    by_cases hroot : h₁.root = .id i
    · right; left
      obtain ⟨vh, h₁_eq⟩ := exists_root_append h₁
      rw [hroot] at h₁_eq
      rcases ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · exact False.elim (hnot (by rw [h₁_eq]; exact isPrefixOf_refl _))
      · exact ⟨δ₀, vh', by rw [h₁_eq, Hole.ofRoot, append_prepend]⟩
    · exact Or.inl hroot
  | abs absId idx =>
    by_cases hroot : h₁.root = .abs absId idx
    · right; left
      obtain ⟨vh, h₁_eq⟩ := exists_root_append h₁
      rw [hroot] at h₁_eq
      rcases ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · exact False.elim (hnot (by rw [h₁_eq]; exact isPrefixOf_refl _))
      · exact ⟨δ₀, vh', by rw [h₁_eq, Hole.ofRoot, append_prepend]⟩
    · exact Or.inl hroot
  | step h₂ δ₂ ih =>
    have hnot' : ¬ h₁.IsPrefixOf h₂ := fun hp => hnot (Or.inr hp)
    rcases ih hnot' with hroot | ⟨δ₁, vh₁, h₁_eq⟩ | ⟨h₀, δ₁, δ₂', vh₁, vh₂, hne, h₁_eq, h₂_eq⟩
    · exact Or.inl hroot
    · by_cases hδ : δ₁ = δ₂
      · subst hδ
        rcases ValHole.cases_head vh₁ with rfl | ⟨δ₁', vh₁', rfl⟩
        · exact False.elim (hnot (Or.inl h₁_eq))
        · right; left
          exact ⟨δ₁', vh₁', by rw [h₁_eq, append_prepend]⟩
      · right; right
        exact ⟨h₂, δ₁, δ₂, vh₁, ValHole.here, hδ, h₁_eq, rfl⟩
    · right; right
      exact ⟨h₀, δ₁, δ₂', vh₁, ValHole.step vh₂ δ₂, hne, h₁_eq, by rw [h₂_eq]; rfl⟩

/-- Structural characterization of `Hole.Disjoint h₁ h₂`:
    either `h₁.root ≠ h₂.root`, or `h₁` and `h₂` diverge with `δ₁ ≠ δ₂` at a common prefix `h₀`. -/
theorem disjoint_cases {h₁ h₂ : Hole} (hdisj : h₁.Disjoint h₂) :
    h₁.root ≠ h₂.root ∨
    ∃ h₀ δ₁ δ₂ vh₁ vh₂, δ₁ ≠ δ₂ ∧ h₁ = (Hole.step h₀ δ₁).append vh₁ ∧ h₂ = (Hole.step h₀ δ₂).append vh₂ := by
  rcases not_isPrefixOf_cases hdisj.1 with hroot | ⟨δ, vh, h₁_eq⟩ | hdiv
  · exact Or.inl hroot
  · exfalso
    apply hdisj.2
    rw [h₁_eq]
    exact isPrefixOf_iff_append.mpr ⟨ValHole.prepend δ vh, (append_prepend h₂ δ vh).symm⟩
  · exact Or.inr hdiv

end Hole

namespace State

theorem lookup_append {Ω : State} {h : Hole} {v : Val}
    (hlook : Ω.lookup h = some v) (vh : ValHole) :
    Ω.lookup (h.append vh) = v.lookup vh := by
  induction vh with
  | here => exact hlook
  | step vh δ ih =>
    cases δ <;> simp only [Hole.append, lookup, Val.lookup, ih] <;>
      rcases v.lookup vh with _ | ⟨⟩ <;> rfl

theorem lookup_append_none {Ω : State} {h : Hole}
    (hlook : Ω.lookup h = none) (vh : ValHole) :
    Ω.lookup (h.append vh) = none := by
  induction vh with
  | here => exact hlook
  | step vh δ ih =>
    cases δ <;> simp [Hole.append, lookup, ih]

theorem update_append {Ω : State} {h : Hole} {v v' : Val}
    (hlook : Ω.lookup h = some v) (vh : ValHole) {w : Val}
    (hupd : v.update vh w = some v') :
    Ω.update (h.append vh) w = Ω.update h v' := by
  induction vh generalizing w v' with
  | here =>
    simp [Val.update] at hupd
    subst hupd
    rfl
  | step vh δ ih =>
    cases δ <;> simp only [Val.update] at hupd <;> simp only [Hole.append, update, lookup_append hlook vh]
    · split at hupd <;> try contradiction
      simp [ih hupd]
    · split at hupd <;> try contradiction
      simp [ih hupd]
    · split at hupd <;> try contradiction
      simp [ih hupd]
    · split at hupd <;> try contradiction
      simp [ih hupd]
    · split at hupd <;> try contradiction
      simp [ih hupd]
    · split at hupd <;> try contradiction
      simp [ih hupd]

theorem update_append_inv {Ω Ω' : State} {h : Hole} {v : Val}
    (hlook : Ω.lookup h = some v) (vh : ValHole) {w : Val}
    (hupd : Ω.update (h.append vh) w = some Ω') :
    ∃ v', v.update vh w = some v' ∧ Ω.update h v' = some Ω' := by
  induction vh generalizing w Ω' with
  | here =>
    exact ⟨w, rfl, hupd⟩
  | step vh δ ih =>
    cases δ <;> simp only [Hole.append, update, lookup_append hlook vh] at hupd <;> simp only [Val.update]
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

/-- Any successful hole update `Ω.update h w = some Ω'` is a root update `Ω.update (Hole.ofRoot h.root) v_root = some Ω'`. -/
theorem update_eq_update_root {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    ∃ v_root, Ω.update (Hole.ofRoot h.root) v_root = some Ω' := by
  induction h generalizing w Ω' with
  | id i => exact ⟨w, hupd⟩
  | abs absId idx => exact ⟨w, hupd⟩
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

/-- Updating a root `r₁` does not affect `lookup` at any hole with root `r₂ ≠ r₁`. -/
theorem lookup_of_update_root_ne {Ω Ω₁ : State} {r₁ : HoleRoot} {h₂ : Hole} {w₁ : Val}
    (hne : r₁ ≠ h₂.root) (hupd : Ω.update (Hole.ofRoot r₁) w₁ = some Ω₁) :
    Ω₁.lookup h₂ = Ω.lookup h₂ := by
  induction h₂ with
  | id i₂ =>
    cases r₁ with
    | id i₁ =>
      have hne_id : i₁ ≠ i₂ := fun h => hne (by subst h; rfl)
      simp only [Hole.ofRoot, update, Option.some.injEq] at hupd
      subst hupd
      exact set_ne Ω w₁ (Ne.symm hne_id)
    | abs absId₁ idx₁ =>
      simp only [Hole.ofRoot, update] at hupd
      cases hfind : Ω.findAbs? absId₁ with
      | none => simp [hfind] at hupd
      | some A =>
        simp only [hfind] at hupd
        split at hupd <;> try contradiction
        simp only [Option.some.injEq] at hupd
        subst hupd
        rfl
  | abs absId₂ idx₂ =>
    cases r₁ with
    | id i₁ =>
      simp only [Hole.ofRoot, update, Option.some.injEq] at hupd
      subst hupd
      rfl
    | abs absId₁ idx₁ =>
      simp only [Hole.ofRoot, update] at hupd
      cases hfind : Ω.findAbs? absId₁ with
      | none => simp [hfind] at hupd
      | some A₁ =>
        simp only [hfind] at hupd
        split at hupd <;> try contradiction
        rename_i hlt₁
        simp only [Option.some.injEq] at hupd
        subst hupd
        by_cases hEq : absId₂ = absId₁
        · subst hEq
          have hne_idx : idx₁ ≠ idx₂ := fun h => hne (by subst h; rfl)
          simp [lookup, findAbs?_updateAbsVals_self hfind, hfind, List.getElem?_set_ne hne_idx]
        · simp [lookup, findAbs?_updateAbsVals_ne Ω hEq]
  | step h₂ δ ih =>
    cases δ <;> simp [lookup, ih hne]

/-- Updating two distinct roots `r₁ ≠ r₂` commutes. -/
theorem update_root_comm_of_ne {Ω Ω₁ Ω₂ : State} {r₁ r₂ : HoleRoot} {w₁ w₂ : Val}
    (hne : r₁ ≠ r₂)
    (hupd₁ : Ω.update (Hole.ofRoot r₁) w₁ = some Ω₁)
    (hupd₂ : Ω.update (Hole.ofRoot r₂) w₂ = some Ω₂) :
    ∃ Ω₁₂, Ω₁.update (Hole.ofRoot r₂) w₂ = some Ω₁₂ ∧
      Ω₂.update (Hole.ofRoot r₁) w₁ = some Ω₁₂ := by
  cases r₁ with
  | id i₁ =>
    simp only [Hole.ofRoot, update, Option.some.injEq] at hupd₁
    subst hupd₁
    cases r₂ with
    | id i₂ =>
      have hne_id : i₁ ≠ i₂ := fun h => hne (by subst h; rfl)
      simp only [Hole.ofRoot, update, Option.some.injEq] at hupd₂
      subst hupd₂
      exact ⟨(Ω.set i₁ w₁).set i₂ w₂, rfl, by simp [Hole.ofRoot, update, set_set_comm Ω w₂ w₁ hne_id.symm]⟩
    | abs absId₂ idx₂ =>
      simp only [Hole.ofRoot, update] at hupd₂
      cases hfind : Ω.findAbs? absId₂ with
      | none => simp [hfind] at hupd₂
      | some A₂ =>
        simp only [hfind] at hupd₂
        split at hupd₂ <;> try contradiction
        rename_i hlt₂
        simp only [Option.some.injEq] at hupd₂
        subst hupd₂
        refine ⟨(Ω.set i₁ w₁).updateAbsVals absId₂ (A₂.vals.set idx₂ w₂), ?_, ?_⟩
        · simp [Hole.ofRoot, update, hfind, hlt₂]
        · simp [Hole.ofRoot, update, set_updateAbsVals]
  | abs absId₁ idx₁ =>
    simp only [Hole.ofRoot, update] at hupd₁
    cases hfind₁ : Ω.findAbs? absId₁ with
    | none => simp [hfind₁] at hupd₁
    | some A₁ =>
      simp only [hfind₁] at hupd₁
      split at hupd₁ <;> try contradiction
      rename_i hlt₁
      simp only [Option.some.injEq] at hupd₁
      subst hupd₁
      cases r₂ with
      | id i₂ =>
        simp only [Hole.ofRoot, update, Option.some.injEq] at hupd₂
        subst hupd₂
        refine ⟨(Ω.updateAbsVals absId₁ (A₁.vals.set idx₁ w₁)).set i₂ w₂, rfl, ?_⟩
        simp [Hole.ofRoot, update, hfind₁, hlt₁, set_updateAbsVals]
      | abs absId₂ idx₂ =>
        simp only [Hole.ofRoot, update] at hupd₂
        cases hfind₂ : Ω.findAbs? absId₂ with
        | none => simp [hfind₂] at hupd₂
        | some A₂ =>
          simp only [hfind₂] at hupd₂
          split at hupd₂ <;> try contradiction
          rename_i hlt₂
          simp only [Option.some.injEq] at hupd₂
          subst hupd₂
          by_cases hEq : absId₁ = absId₂
          · subst hEq
            rw [hfind₁] at hfind₂
            injection hfind₂ with hA_eq
            subst hA_eq
            have hne_idx : idx₁ ≠ idx₂ := fun h => hne (by subst h; rfl)
            refine ⟨Ω.updateAbsVals absId₁ ((A₁.vals.set idx₁ w₁).set idx₂ w₂), ?_, ?_⟩
            · simp [Hole.ofRoot, update, findAbs?_updateAbsVals_self hfind₁, hlt₂, updateAbsVals_updateAbsVals]
            · simp only [Hole.ofRoot, update, findAbs?_updateAbsVals_self hfind₁, List.length_set, hlt₁,
                ↓reduceIte, updateAbsVals_updateAbsVals, Option.some.injEq]
              rw [List.set_comm w₂ w₁ hne_idx.symm]
          · refine ⟨(Ω.updateAbsVals absId₁ (A₁.vals.set idx₁ w₁)).updateAbsVals absId₂ (A₂.vals.set idx₂ w₂), ?_, ?_⟩
            · simp [Hole.ofRoot, update, findAbs?_updateAbsVals_ne Ω (Ne.symm hEq), hfind₂, hlt₂]
            · simp [Hole.ofRoot, update, findAbs?_updateAbsVals_ne Ω hEq, hfind₁, hlt₁,
                updateAbsVals_comm Ω hEq]

/-- If `Ω.update (h.append vh) w = some Ω'` and `h` is a `.step` hole, then `Ω.lookup h` is `some`. -/
theorem lookup_step_isSome_of_update_append {Ω Ω' : State} {h₀ : Hole} {δ : ValStep}
    {vh : ValHole} {w : Val} (hupd : Ω.update ((Hole.step h₀ δ).append vh) w = some Ω') :
    ∃ u, Ω.lookup (Hole.step h₀ δ) = some u := by
  cases hlook : Ω.lookup (Hole.step h₀ δ) with
  | some u => exact ⟨u, rfl⟩
  | none =>
    cases vh with
    | here =>
      cases δ <;> simp only [lookup] at hlook <;> simp only [Hole.append, update] at hupd
      · split at hupd <;> try contradiction
        rename_i hmatch; simp [hmatch] at hlook
      · split at hupd <;> try contradiction
        rename_i hmatch; simp [hmatch] at hlook
      · split at hupd <;> try contradiction
        rename_i hmatch; simp [hmatch] at hlook
      · split at hupd <;> try contradiction
        rename_i hmatch; simp [hmatch] at hlook
      · split at hupd <;> try contradiction
        rename_i hmatch; simp [hmatch] at hlook
      · split at hupd <;> try contradiction
        rename_i hmatch; simp [hmatch] at hlook
    | step vh' δ' =>
      have hnone := lookup_append_none hlook vh'
      cases δ' <;> simp [Hole.append, update, hnone] at hupd

/-- If `Ω.update h w = some Ω'`, then `Ω.lookup (Hole.ofRoot h.root)` is `some`. -/
theorem lookup_root_isSome_of_update {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    ∀ {r : HoleRoot} {vh : ValHole}, h = (Hole.ofRoot r).append vh →
      (vh = .here ∨ ∃ v₀, Ω.lookup (Hole.ofRoot r) = some v₀) := by
  intro r vh heq
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
  · exact Or.inl rfl
  · right
    rw [Hole.append_prepend] at heq
    subst heq
    obtain ⟨u, hstep⟩ := lookup_step_isSome_of_update_append hupd
    cases δ₀ <;> simp only [lookup] at hstep <;> split at hstep <;> try contradiction
    all_goals rename_i hmatch; exact ⟨_, hmatch⟩

/-- Updating `Hole.step h₀ δ₁` does not affect `lookup (Hole.step h₀ δ₂)` when `δ₁ ≠ δ₂`. -/
theorem lookup_step_of_update_step_ne {Ω Ω₁ : State} {h₀ : Hole} {δ₁ δ₂ : ValStep} {u₁' : Val}
    (hne : δ₁ ≠ δ₂) (hupd : Ω.update (Hole.step h₀ δ₁) u₁' = some Ω₁) :
    Ω₁.lookup (Hole.step h₀ δ₂) = Ω.lookup (Hole.step h₀ δ₂) := by
  cases δ₁ <;> cases δ₂ <;> try (exact False.elim (hne rfl))
  all_goals
    simp only [update] at hupd
    split at hupd <;> try contradiction
    rename_i hmatch
    have hlook₁ := lookup_of_update hupd
    simp [lookup, hmatch, hlook₁]

/-- Updating a hole `h₁` does not affect `lookup h₂` when `h₁` and `h₂` are disjoint. -/
theorem lookup_of_update_disjoint {Ω Ω₁ : State} {h₁ h₂ : Hole} {w₁ : Val}
    (hdisj : h₁.Disjoint h₂) (hupd : Ω.update h₁ w₁ = some Ω₁) :
    Ω₁.lookup h₂ = Ω.lookup h₂ := by
  rcases Hole.disjoint_cases hdisj with hroot | ⟨h₀, δ₁, δ₂, vh₁, vh₂, hne, rfl, rfl⟩
  · obtain ⟨v_root, hupd_root⟩ := update_eq_update_root hupd
    exact lookup_of_update_root_ne hroot hupd_root
  · obtain ⟨u₁, hlook₁⟩ := lookup_step_isSome_of_update_append hupd
    obtain ⟨u₁', _, hupd_step⟩ := update_append_inv hlook₁ vh₁ hupd
    have hstep₂ := lookup_step_of_update_step_ne hne hupd_step
    cases hlook₂ : Ω.lookup (Hole.step h₀ δ₂) with
    | some u₂ =>
      have hlook₂' : Ω₁.lookup (Hole.step h₀ δ₂) = some u₂ := by rw [hstep₂, hlook₂]
      rw [lookup_append hlook₂' vh₂, lookup_append hlook₂ vh₂]
    | none =>
      have hlook₂' : Ω₁.lookup (Hole.step h₀ δ₂) = none := by rw [hstep₂, hlook₂]
      rw [lookup_append_none hlook₂' vh₂, lookup_append_none hlook₂ vh₂]

/-- Commutativity of updates at `Hole.step h₀ δ₁` and `Hole.step h₀ δ₂` when `δ₁ ≠ δ₂`. -/
theorem update_step_comm_of_ne {Ω Ω₁ Ω₂ : State} {h₀ : Hole} {δ₁ δ₂ : ValStep} {u₁' u₂' : Val}
    (hne : δ₁ ≠ δ₂)
    (hupd₁ : Ω.update (Hole.step h₀ δ₁) u₁' = some Ω₁)
    (hupd₂ : Ω.update (Hole.step h₀ δ₂) u₂' = some Ω₂) :
    ∃ Ω₁₂, Ω₁.update (Hole.step h₀ δ₂) u₂' = some Ω₁₂ ∧
      Ω₂.update (Hole.step h₀ δ₁) u₁' = some Ω₁₂ := by
  cases δ₁ <;> cases δ₂ <;> try (exact False.elim (hne rfl))
  all_goals
    simp only [update] at hupd₁ hupd₂
    split at hupd₁ <;> try contradiction
    rename_i hmatch₁
    rw [hmatch₁] at hupd₂
    try contradiction
  · obtain ⟨Ω₁₂, h₁₂, _⟩ := update_lookup_self hmatch₁ (.pair u₁' u₂')
    have hlook₁ := lookup_of_update hupd₁
    have hlook₂ := lookup_of_update hupd₂
    refine ⟨Ω₁₂, ?_, ?_⟩
    · simp [update, hlook₁, update_idem hupd₁, h₁₂]
    · simp [update, hlook₂, update_idem hupd₂, h₁₂]
  · obtain ⟨Ω₁₂, h₁₂, _⟩ := update_lookup_self hmatch₁ (.pair u₂' u₁')
    have hlook₁ := lookup_of_update hupd₁
    have hlook₂ := lookup_of_update hupd₂
    refine ⟨Ω₁₂, ?_, ?_⟩
    · simp [update, hlook₁, update_idem hupd₁, h₁₂]
    · simp [update, hlook₂, update_idem hupd₂, h₁₂]

/-- Updates at a root `r₁` and any hole `h₂` with `r₁ ≠ h₂.root` commute. -/
theorem update_root_comm_of_ne_root {Ω Ω₁ Ω₂ : State} {r₁ : HoleRoot} {h₂ : Hole} {w₁ w₂ : Val}
    (hne : r₁ ≠ h₂.root)
    (hupd₁ : Ω.update (Hole.ofRoot r₁) w₁ = some Ω₁)
    (hupd₂ : Ω.update h₂ w₂ = some Ω₂) :
    ∃ Ω₁₂, Ω₁.update h₂ w₂ = some Ω₁₂ ∧ Ω₂.update (Hole.ofRoot r₁) w₁ = some Ω₁₂ := by
  induction h₂ generalizing w₂ Ω₂ with
  | id i₂ =>
    exact update_root_comm_of_ne hne hupd₁ hupd₂
  | abs absId₂ idx₂ =>
    exact update_root_comm_of_ne hne hupd₁ hupd₂
  | step h₂ δ ih =>
    have hlook₂_eq : Ω₁.lookup h₂ = Ω.lookup h₂ := lookup_of_update_root_ne hne hupd₁
    cases δ <;> simp only [update] at hupd₂ ⊢ <;> rw [hlook₂_eq]
    · split at hupd₂ <;> try contradiction
      exact ih hne hupd₂
    · split at hupd₂ <;> try contradiction
      exact ih hne hupd₂
    · split at hupd₂ <;> try contradiction
      exact ih hne hupd₂
    · split at hupd₂ <;> try contradiction
      exact ih hne hupd₂
    · split at hupd₂ <;> try contradiction
      exact ih hne hupd₂
    · split at hupd₂ <;> try contradiction
      exact ih hne hupd₂

/-- Updates at two holes with distinct roots `h₁.root ≠ h₂.root` commute. -/
theorem update_comm_of_ne_root {Ω Ω₁ Ω₂ : State} {h₁ h₂ : Hole} {w₁ w₂ : Val}
    (hne : h₁.root ≠ h₂.root)
    (hupd₁ : Ω.update h₁ w₁ = some Ω₁)
    (hupd₂ : Ω.update h₂ w₂ = some Ω₂) :
    ∃ Ω₁₂, Ω₁.update h₂ w₂ = some Ω₁₂ ∧ Ω₂.update h₁ w₁ = some Ω₁₂ := by
  induction h₁ generalizing w₁ Ω₁ with
  | id i₁ =>
    exact update_root_comm_of_ne_root hne hupd₁ hupd₂
  | abs absId₁ idx₁ =>
    exact update_root_comm_of_ne_root hne hupd₁ hupd₂
  | step h₁ δ ih =>
    obtain ⟨v_root₂, hupd_root₂⟩ := update_eq_update_root hupd₂
    have hlook₁_eq : Ω₂.lookup h₁ = Ω.lookup h₁ :=
      lookup_of_update_root_ne (Ne.symm hne) hupd_root₂
    cases δ <;> simp only [update] at hupd₁ ⊢ <;> rw [hlook₁_eq]
    · split at hupd₁ <;> try contradiction
      exact ih hne hupd₁
    · split at hupd₁ <;> try contradiction
      exact ih hne hupd₁
    · split at hupd₁ <;> try contradiction
      exact ih hne hupd₁
    · split at hupd₁ <;> try contradiction
      exact ih hne hupd₁
    · split at hupd₁ <;> try contradiction
      exact ih hne hupd₁
    · split at hupd₁ <;> try contradiction
      exact ih hne hupd₁

/-- Updates at disjoint holes `h₁` and `h₂` commute. -/
theorem update_comm_of_disjoint {Ω Ω₁ Ω₂ : State} {h₁ h₂ : Hole} {w₁ w₂ : Val}
    (hdisj : h₁.Disjoint h₂)
    (hupd₁ : Ω.update h₁ w₁ = some Ω₁)
    (hupd₂ : Ω.update h₂ w₂ = some Ω₂) :
    ∃ Ω₁₂, Ω₁.update h₂ w₂ = some Ω₁₂ ∧ Ω₂.update h₁ w₁ = some Ω₁₂ := by
  rcases Hole.disjoint_cases hdisj with hroot | ⟨h₀, δ₁, δ₂, vh₁, vh₂, hne, rfl, rfl⟩
  · exact update_comm_of_ne_root hroot hupd₁ hupd₂
  · obtain ⟨u₁, hlook₁⟩ := lookup_step_isSome_of_update_append hupd₁
    obtain ⟨u₂, hlook₂⟩ := lookup_step_isSome_of_update_append hupd₂
    obtain ⟨u₁', hval₁, hupd_step₁⟩ := update_append_inv hlook₁ vh₁ hupd₁
    obtain ⟨u₂', hval₂, hupd_step₂⟩ := update_append_inv hlook₂ vh₂ hupd₂
    obtain ⟨Ω₁₂, hcomm₁, hcomm₂⟩ := update_step_comm_of_ne hne hupd_step₁ hupd_step₂
    have hlook₁_in_Ω₂ : Ω₂.lookup (Hole.step h₀ δ₁) = some u₁ := by
      rw [lookup_step_of_update_step_ne (Ne.symm hne) hupd_step₂, hlook₁]
    have hlook₂_in_Ω₁ : Ω₁.lookup (Hole.step h₀ δ₂) = some u₂ := by
      rw [lookup_step_of_update_step_ne hne hupd_step₁, hlook₂]
    refine ⟨Ω₁₂, ?_, ?_⟩
    · rw [update_append hlook₂_in_Ω₁ vh₂ hval₂, hcomm₁]
    · rw [update_append hlook₁_in_Ω₂ vh₁ hval₁, hcomm₂]

/-! ## `State.erase` Lemmas -/

@[simp]
theorem erase_self (Ω : State) (id : Ident) : (Ω.erase id) id = none := by
  simp

theorem erase_ne (Ω : State) {id id' : Ident} (hne : id' ≠ id) :
    (Ω.erase id) id' = Ω id' := by
  simp [hne]

@[simp]
theorem findAbs?_erase (Ω : State) (id : Ident) (absId : AbsId) :
    (Ω.erase id).findAbs? absId = Ω.findAbs? absId := rfl

@[simp]
theorem erase_updateAbsVals (Ω : State) (id : Ident) (absId : AbsId) (vals' : List Val) :
    (Ω.updateAbsVals absId vals').erase id = (Ω.erase id).updateAbsVals absId vals' := rfl

theorem lookup_erase_ne_root (Ω : State) {h : Hole} {id : Ident} (hne : h.root ≠ .id id) :
    (Ω.erase id).lookup h = Ω.lookup h := by
  induction h with
  | id i =>
    simp [Hole.root] at hne
    simp [lookup, erase_ne Ω hne]
  | abs _ _ => rfl
  | step h δ ih =>
    cases δ <;> simp [lookup, ih hne]

theorem erase_set_ne (Ω : State) {id₁ id₂ : Ident} (w : Val) (hne : id₁ ≠ id₂) :
    (Ω.set id₁ w).erase id₂ = (Ω.erase id₂).set id₁ w := by
  apply State.ext
  · intro id'
    simp only [set_apply, erase_apply]
    by_cases h₁ : id' == id₁ <;> by_cases h₂ : id' == id₂
    · have e₁ : id' = id₁ := eq_of_beq h₁
      have e₂ : id' = id₂ := eq_of_beq h₂
      exact False.elim (hne (e₁.symm.trans e₂))
    · simp [h₁, h₂]
    · simp [h₁, h₂]
    · simp [h₁, h₂]
  · rfl

theorem erase_set_self (Ω : State) (id : Ident) (w : Val) :
    (Ω.set id w).erase id = Ω.erase id := by
  apply State.ext
  · intro id'
    simp only [set_apply, erase_apply]
    split <;> rfl
  · rfl

theorem update_erase_ne_root (Ω : State) {h : Hole} {id : Ident} (w : Val) (hne : h.root ≠ .id id) :
    (Ω.erase id).update h w = (Ω.update h w).map (fun Ω' => Ω'.erase id) := by
  induction h generalizing w with
  | id i =>
    simp [Hole.root] at hne
    simp [update, erase_set_ne Ω w hne]
  | abs absId idx =>
    simp only [update, findAbs?_erase]
    cases Ω.findAbs? absId with
    | none => rfl
    | some A =>
      split <;> simp [erase_updateAbsVals]
  | step h δ ih =>
    have hlook_eq := lookup_erase_ne_root Ω (h := h) hne
    cases δ <;> simp only [update] <;> rw [hlook_eq]
    · split <;> simp [ih _ hne]
    · split <;> simp [ih _ hne]
    · split <;> simp [ih _ hne]
    · split <;> simp [ih _ hne]
    · split <;> simp [ih _ hne]
    · split <;> simp [ih _ hne]

theorem erase_comm (Ω : State) (id₁ id₂ : Ident) :
    (Ω.erase id₁).erase id₂ = (Ω.erase id₂).erase id₁ := by
  apply State.ext
  · intro id'
    simp only [State.erase_apply]
    by_cases h₁ : id' == id₁ <;> by_cases h₂ : id' == id₂ <;> simp [h₁, h₂]
  · rfl

theorem erase_idem (Ω : State) (id : Ident) :
    (Ω.erase id).erase id = Ω.erase id := by
  apply State.ext
  · intro id'
    simp only [State.erase_apply]
    split <;> simp_all
  · rfl

end State

/-! ## Atomic Values and Hole Trichotomy Lemmas -/

namespace Val

/-- An atomic value has no subvalues under any `ValStep`. -/
def IsAtomic (v : Val) : Prop :=
  ∀ δ : ValStep, v.lookup (.step .here δ) = none

theorem isAtomic_lit (l : Lit) : (Val.lit l).IsAtomic := by
  intro δ; cases δ <;> rfl

theorem isAtomic_bot {τ : Ty} : (Val.bot τ).IsAtomic := by
  intro δ; cases δ <;> rfl

theorem isAtomic_loanMut (ℓ : Loan) {τ : Ty} : (Val.loanMut ℓ τ).IsAtomic := by
  intro δ; cases δ <;> rfl

theorem isAtomic_borrowShr (ℓ : Loan) {τ : Ty} : (Val.borrowShr ℓ τ).IsAtomic := by
  intro δ; cases δ <;> rfl

theorem isAtomic_borrowRes (ℓ : Loan) {τ : Ty} : (Val.borrowRes ℓ τ).IsAtomic := by
  intro δ; cases δ <;> rfl

theorem isAtomic_sym (σ : SymId) (τ : Ty) : (Val.sym σ τ).IsAtomic := by
  intro δ; cases δ <;> rfl

theorem isAtomic_ignored (τ : Ty) : (Val.ignored τ).IsAtomic := by
  intro δ; cases δ <;> rfl

theorem lookup_prepend (v : Val) (δ₀ : ValStep) (vh : ValHole) :
    v.lookup (Hole.ValHole.prepend δ₀ vh) =
      (v.lookup (.step .here δ₀)).bind (fun u => u.lookup vh) := by
  induction vh with
  | here =>
    simp [Hole.ValHole.prepend, lookup]
  | step vh δ ih =>
    cases δ <;> simp only [Hole.ValHole.prepend, lookup, ih] <;>
      cases v.lookup (.step .here δ₀) with
      | none => rfl
      | some u => simp [Option.bind]

theorem lookup_eq_of_isAtomic {v u : Val} (hatom : v.IsAtomic) {vh : ValHole}
    (hlook : v.lookup vh = some u) :
    vh = .here ∧ u = v := by
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
  · simp [lookup] at hlook
    exact ⟨rfl, hlook.symm⟩
  · rw [lookup_prepend, hatom δ₀] at hlook
    contradiction

end Val

/-- Append two `ValHole` paths. -/
def ValHole.append (vh₁ : ValHole) : ValHole → ValHole
  | .here => vh₁
  | .step vh₂ δ => .step (vh₁.append vh₂) δ

/-- Whether a `ValHole` steps inside a borrowed value (`borrow^m` or `loan^s`). -/
def ValHole.insideBorrowedValue : ValHole → Bool
  | .here => Bool.false
  | .step vh δ => δ.isBorrowed || vh.insideBorrowedValue

/-- Whether a `ValHole` steps inside a shared value (`loan^s`). -/
def ValHole.insideSharedValue : ValHole → Bool
  | .here => Bool.false
  | .step vh δ => δ.isShared || vh.insideSharedValue

/-- Number of steps in a `ValHole`. -/
def ValHole.depth : ValHole → Nat
  | .here => 0
  | .step vh _ => vh.depth + 1

namespace Hole

/-- Number of steps in a `Hole`. -/
def depth : Hole → Nat
  | .id _ | .abs _ _ => 0
  | .step h _ => h.depth + 1

@[simp]
theorem depth_append (h : Hole) (vh : ValHole) :
    (h.append vh).depth = h.depth + vh.depth := by
  induction vh with
  | here => simp [ValHole.depth]
  | step vh _ ih =>
    simp [Hole.append, Hole.depth, ValHole.depth, ih, Nat.add_assoc]

@[simp]
theorem append_assoc (h : Hole) (vh₁ vh₂ : ValHole) :
    (h.append vh₁).append vh₂ = h.append (vh₁.append vh₂) := by
  induction vh₂ with
  | here => rfl
  | step vh₂ δ ih => simp [ValHole.append, ih]

@[simp]
theorem insideBorrowedValue_append (h : Hole) (vh : ValHole) :
    (h.append vh).insideBorrowedValue = (vh.insideBorrowedValue || h.insideBorrowedValue) := by
  induction vh with
  | here => simp [ValHole.insideBorrowedValue]
  | step vh δ ih =>
    simp [Hole.insideBorrowedValue, ValHole.insideBorrowedValue, ih, Bool.or_assoc]

@[simp]
theorem insideSharedValue_append (h : Hole) (vh : ValHole) :
    (h.append vh).insideSharedValue = (vh.insideSharedValue || h.insideSharedValue) := by
  induction vh with
  | here => simp [ValHole.insideSharedValue]
  | step vh δ ih =>
    simp [Hole.insideSharedValue, ValHole.insideSharedValue, ih, Bool.or_assoc]

theorem insideBorrowedValue_step_borrowMut_append (h : Hole) (vh : ValHole) :
    ((Hole.step h .borrowMut).append vh).insideBorrowedValue = Bool.true := by
  simp [insideBorrowedValue_append, Hole.insideBorrowedValue, ValStep.isBorrowed]

theorem insideBorrowedValue_step_loanShr_append (h : Hole) (vh : ValHole) :
    ((Hole.step h .loanShr).append vh).insideBorrowedValue = Bool.true := by
  simp [insideBorrowedValue_append, Hole.insideBorrowedValue, ValStep.isBorrowed]

theorem insideSharedValue_step_loanShr_append (h : Hole) (vh : ValHole) :
    ((Hole.step h .loanShr).append vh).insideSharedValue = Bool.true := by
  simp [insideSharedValue_append, Hole.insideSharedValue, ValStep.isShared]

/-- If `Ω.lookup h₀ = some v₀` with `v₀.IsAtomic`, then no valid hole `h` in `Ω` can have `h₀`
    as a strict prefix: either `h` is a prefix of `h₀` (`h₀ = h.append vh`) or `h₀.Disjoint h`. -/
theorem trichotomy_of_lookup_isAtomic {Ω : State} {h₀ h : Hole} {v₀ v : Val}
    (hlook₀ : Ω.lookup h₀ = some v₀) (hatom : v₀.IsAtomic)
    (hlook : Ω.lookup h = some v) :
    (∃ vh : ValHole, h₀ = h.append vh) ∨ h₀.Disjoint h := by
  by_cases hp : h.IsPrefixOf h₀
  · exact Or.inl (isPrefixOf_iff_append.mp hp)
  · right
    refine ⟨?_, hp⟩
    intro hp₀
    obtain ⟨vh, rfl⟩ := isPrefixOf_iff_append.mp hp₀
    rw [State.lookup_append hlook₀ vh] at hlook
    obtain ⟨rfl, _⟩ := Val.lookup_eq_of_isAtomic hatom hlook
    exact hp (isPrefixOf_refl h₀)

/-- If `Ω.lookup h₀ = some v₀` where `v₀` only admits step `δ₀` (such as `.borrowMut` or `.loanShr`),
    then for any valid hole `h` in `Ω`:
    either `h` is a prefix of `h₀` (`h₀ = h.append vh`),
    or `h` is strictly inside `h₀` (`h = (h₀.step δ₀).append vh`),
    or `h₀.Disjoint h`. -/
theorem trichotomy_of_lookup_unary {Ω : State} {h₀ h : Hole} {v₀ v : Val} {δ₀ : ValStep}
    (hlook₀ : Ω.lookup h₀ = some v₀)
    (hunary : ∀ δ, δ ≠ δ₀ → v₀.lookup (.step .here δ) = none)
    (hlook : Ω.lookup h = some v) :
    (∃ vh : ValHole, h₀ = h.append vh) ∨
    (∃ vh : ValHole, h = (h₀.step δ₀).append vh) ∨
    h₀.Disjoint h := by
  by_cases hp : h.IsPrefixOf h₀
  · exact Or.inl (isPrefixOf_iff_append.mp hp)
  · by_cases hp₀ : h₀.IsPrefixOf h
    · obtain ⟨vh, rfl⟩ := isPrefixOf_iff_append.mp hp₀
      rcases ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · exact False.elim (hp (isPrefixOf_refl h₀))
      · by_cases hδ : δ = δ₀
        · subst hδ
          exact Or.inr (Or.inl ⟨vh', by rw [append_prepend]⟩)
        · rw [State.lookup_append hlook₀, Val.lookup_prepend, hunary δ hδ] at hlook
          contradiction
    · exact Or.inr (Or.inr ⟨hp₀, hp⟩)

theorem step_append_ne_self (h : Hole) (δ : ValStep) (vh : ValHole) :
    (Hole.step h δ).append vh ≠ h := by
  intro heq
  have hdep := congrArg Hole.depth heq
  simp [Hole.depth] at hdep
  omega

theorem not_isPrefixOf_of_depth_gt {h₁ h₂ : Hole} (hgt : h₂.depth < h₁.depth) :
    ¬ h₁.IsPrefixOf h₂ := by
  intro hp
  obtain ⟨vh, rfl⟩ := isPrefixOf_iff_append.mp hp
  simp at hgt
  omega

theorem isPrefixOf_antisymm {h₁ h₂ : Hole}
    (hp₁ : h₁.IsPrefixOf h₂) (hp₂ : h₂.IsPrefixOf h₁) : h₁ = h₂ := by
  obtain ⟨vh₁, rfl⟩ := isPrefixOf_iff_append.mp hp₁
  obtain ⟨vh₂, heq⟩ := isPrefixOf_iff_append.mp hp₂
  have hdep := congrArg Hole.depth heq
  simp only [depth_append] at hdep
  cases vh₁ with
  | here => rfl
  | step vh₁' _ =>
    simp only [ValHole.depth] at hdep
    omega

theorem not_step_isPrefixOf_of_isPrefixOf {h₁ h₂ : Hole} (δ : ValStep)
    (hp : h₁.IsPrefixOf h₂) : ¬ (Hole.step h₂ δ).IsPrefixOf h₁ := by
  obtain ⟨vh, rfl⟩ := isPrefixOf_iff_append.mp hp
  apply not_isPrefixOf_of_depth_gt
  simp [Hole.depth]
  omega

theorem not_step_isPrefixOf_of_disjoint {h₁ h₂ : Hole} (δ : ValStep)
    (hdisj : h₁.Disjoint h₂) : ¬ (Hole.step h₁ δ).IsPrefixOf h₂ := by
  intro hp
  obtain ⟨vh, rfl⟩ := isPrefixOf_iff_append.mp hp
  apply hdisj.1
  exact isPrefixOf_iff_append.mpr ⟨ValHole.prepend δ vh, (append_prepend h₁ δ vh).symm⟩

/-- Collapse a specific step `(h_target, δ_old)` to `h_target` along a hole path. -/
def unwrapStepAt : Hole → Hole → ValStep → Hole
  | .id i, _, _ => .id i
  | .abs absId idx, _, _ => .abs absId idx
  | .step h δ, h_target, δ_old =>
    if h = h_target ∧ δ = δ_old then
      h_target
    else
      .step (unwrapStepAt h h_target δ_old) δ

theorem unwrapStepAt_eq_self_of_not_step_isPrefixOf
    {h_target h : Hole} {δ_old : ValStep}
    (hnot : ¬ (Hole.step h_target δ_old).IsPrefixOf h) :
    h.unwrapStepAt h_target δ_old = h := by
  induction h with
  | id i => rfl
  | abs _ _ => rfl
  | step h δ ih =>
    simp only [IsPrefixOf, not_or] at hnot
    have hne : ¬ (h = h_target ∧ δ = δ_old) := by
      rintro ⟨rfl, rfl⟩; exact hnot.1 rfl
    simp [unwrapStepAt, hne, ih hnot.2]

@[simp]
theorem unwrapStepAt_step_append (h_target : Hole) (δ_old : ValStep) (vh : ValHole) :
    ((Hole.step h_target δ_old).append vh).unwrapStepAt h_target δ_old =
      h_target.append vh := by
  induction vh with
  | here => simp [unwrapStepAt]
  | step vh δ ih =>
    have hne : (Hole.step h_target δ_old).append vh ≠ h_target :=
      step_append_ne_self h_target δ_old vh
    simp [Hole.append, unwrapStepAt, hne, ih]

end Hole

theorem State.abs_map_absId_update {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    Ω'.abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    rfl
  | abs absId idx =>
    simp only [State.update] at hupd
    split at hupd <;> try contradiction
    split at hupd <;> try contradiction
    simp only [Option.some.injEq] at hupd
    subst hupd
    exact State.abs_map_absId_updateAbsVals Ω absId _
  | step h δ ih =>
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    all_goals exact ih hupd

theorem Val.canEndMutBor_of_lookup {v u : Val} {vh : ValHole}
    (hv : v.canEndMutBor = Bool.true) (hlook : v.lookup vh = some u) :
    u.canEndMutBor = Bool.true := by
  induction vh generalizing u with
  | here =>
    simp only [Val.lookup, Option.some.injEq] at hlook
    subst hlook; exact hv
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have hp := ih hpair; simp [Val.canEndMutBor] at hp; exact hp.1
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have hp := ih hpair; simp [Val.canEndMutBor] at hp; exact hp.2
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; cases hlook
      have hp := ih hleft; simp [Val.canEndMutBor] at hp; exact hp
    · split at hlook <;> try contradiction
      rename_i v₁ τ₀ hright; cases hlook
      have hp := ih hright; simp [Val.canEndMutBor] at hp; exact hp
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbm; cases hlook
      have hp := ih hbm; simp [Val.canEndMutBor] at hp; exact hp
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hs; cases hlook
      have hp := ih hs; simp [Val.canEndMutBor] at hp

theorem Val.containsLoan_of_lookup {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hcon : u.containsLoan ℓ = Bool.true) :
    v.containsLoan ℓ = Bool.true := by
  induction vh generalizing u with
  | here =>
    simp only [Val.lookup, Option.some.injEq] at hlook
    subst hlook; exact hcon
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      exact ih hpair (by simp [Val.containsLoan, hcon])
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      exact ih hpair (by simp [Val.containsLoan, hcon])
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; cases hlook
      exact ih hleft hcon
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; cases hlook
      exact ih hright hcon
    · split at hlook <;> try contradiction
      rename_i ℓ₀ v₀ hbor; cases hlook
      exact ih hbor (by simp [Val.containsLoan, hcon])
    · split at hlook <;> try contradiction
      rename_i ℓ₀ v₀ hs; cases hlook
      exact ih hs (by simp [Val.containsLoan, hcon])

theorem State.containsLoan_of_lookup {Ω : State} {h : Hole} {u : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some u) (hcon : u.containsLoan ℓ = Bool.true) :
    Ω.containsLoan ℓ := by
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  rw [h_eq] at hlook
  cases hlook₀ : Ω.lookup (Hole.ofRoot h.root) with
  | none =>
    rw [lookup_append_none hlook₀] at hlook
    contradiction
  | some v₀ =>
    rw [lookup_append hlook₀] at hlook
    have hcon₀ := Val.containsLoan_of_lookup hlook hcon
    cases hr : h.root with
    | id id =>
      rw [hr] at hlook₀
      exact Or.inl ⟨id, v₀, hlook₀, hcon₀⟩
    | abs absId idx =>
      rw [hr] at hlook₀
      simp only [Hole.ofRoot, State.lookup] at hlook₀
      cases hf : Ω.findAbs? absId with
      | none => simp [hf] at hlook₀
      | some A =>
        simp only [hf] at hlook₀
        have hA : A ∈ Ω.abs := List.mem_of_find?_eq_some hf
        have hu : v₀ ∈ A.vals := List.mem_of_getElem? hlook₀
        exact Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨v₀, hu, hcon₀⟩⟩

theorem State.FreshLoan.containsLoan_false_of_lookup {Ω : State} {h : Hole} {u : Val} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) (hlook : Ω.lookup h = some u) :
    u.containsLoan ℓ = Bool.false := by
  cases hcon : u.containsLoan ℓ with
  | false => rfl
  | true =>
    exfalso
    exact hfresh (State.containsLoan_of_lookup hlook hcon)

theorem not_lookup_sym_of_borrowShr {ℓ : Loan} {τ_b : Ty} {σ : SymId} {τ : Ty} {vh : ValHole}
    (hl : (Val.borrowShr ℓ τ_b).lookup vh = some (.sym σ τ)) : False := by
  obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ) hl
  cases heq

theorem Val.update_prepend (v : Val) (δ₀ : ValStep) (vh : ValHole) (w : Val) :
    v.update (Hole.ValHole.prepend δ₀ vh) w =
      match δ₀, v with
      | .fst, .pair v₀ v₁ => (v₀.update vh w).map (fun v₀' => .pair v₀' v₁)
      | .snd, .pair v₀ v₁ => (v₁.update vh w).map (fun v₁' => .pair v₀ v₁')
      | .left, .left v₀ τ₁ => (v₀.update vh w).map (fun v₀' => .left v₀' τ₁)
      | .right, .right v₀ τ₀ => (v₀.update vh w).map (fun v₀' => .right v₀' τ₀)
      | .borrowMut, .borrowMut ℓ v₀ => (v₀.update vh w).map (fun v₀' => .borrowMut ℓ v₀')
      | .loanShr, .loanShr ℓ v₀ => (v₀.update vh w).map (fun v₀' => .loanShr ℓ v₀')
      | _, _ => none := by
  induction vh generalizing w with
  | here =>
    cases δ₀ <;> cases v <;> rfl
  | step vh δ ih =>
    cases δ <;> simp only [Hole.ValHole.prepend, update, lookup_prepend] <;>
      cases δ₀ <;> cases v <;> simp only [lookup, Option.bind] <;>
      (try rfl) <;>
      (split <;> simp [ih])

alias update_prepend := Val.update_prepend

theorem Val.borrowMut_of_update_ne_borrowMut {w_l u w v_r : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : w_l.lookup vh = some u)
    (hupd : w_l.update vh w = some (.borrowMut ℓ v_r))
    (hne : w ≠ .borrowMut ℓ v_r) :
    ∃ v_l vh', w_l = .borrowMut ℓ v_l ∧ vh = Hole.ValHole.prepend .borrowMut vh' ∧
      v_l.lookup vh' = some u ∧ v_l.update vh' w = some v_r := by
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
  · simp only [Val.update, Option.some.injEq] at hupd
    exact False.elim (hne hupd)
  · cases w_l <;> rw [Val.update_prepend] at hupd <;> cases δ <;> simp at hupd
    rename_i ℓ' v_l
    rcases hupd with ⟨hv_upd, rfl⟩
    rw [Val.lookup_prepend] at hlook
    exact ⟨v_l, vh', rfl, rfl, by simpa [Val.lookup] using hlook, hv_upd⟩

theorem borrowMut_eq_of_lookup_update_freshLoan
    {Ω_l Ω₁ : State} {h_m h_b : Hole} {ℓ₀ ℓ₁ : Loan} {v_m v_r : Val}
    (hlook_m : Ω_l.lookup h_m = some (.borrowMut ℓ₀ v_m))
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hupd_m : Ω_l.update h_m (.borrowMut ℓ₁ v_m) = some Ω₁)
    (hlook_b : Ω₁.lookup h_b = some (.borrowMut ℓ₁ v_r))
    (hnotInBor : h_b.insideBorrowedValue = Bool.false) :
    h_b = h_m ∧ v_r = v_m := by
  have hlook₁_m : Ω₁.lookup h_m = some (.borrowMut ℓ₁ v_m) := State.lookup_of_update hupd_m
  have hunary : ∀ δ, δ ≠ ValStep.borrowMut → (Val.borrowMut ℓ₁ v_m : Val).lookup (ValHole.step .here δ) = none := by
    rintro (_ | _ | _ | _ | _ | _) h <;> first | contradiction | rfl
  rcases Hole.trichotomy_of_lookup_unary hlook₁_m hunary hlook_b with ⟨vh, heq_m⟩ | ⟨vh, heq_b⟩ | hdisj
  · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Hole.append_here] at heq_m
      subst heq_m
      have heq_val : some (Val.borrowMut ℓ₁ v_r) = some (Val.borrowMut ℓ₁ v_m) := hlook_b.symm.trans hlook₁_m
      injection heq_val with heq_val'
      injection heq_val' with _ heq_v
      exact ⟨rfl, heq_v⟩
    · cases hlook_bl_opt : Ω_l.lookup h_b with
      | none =>
        rw [heq_m, State.lookup_append_none hlook_bl_opt] at hlook_m
        cases hlook_m
      | some w_l =>
        have hupd_app : Ω_l.update (h_b.append (Hole.ValHole.prepend δ vh')) (.borrowMut ℓ₁ v_m) = some Ω₁ := by
          rwa [← heq_m]
        obtain ⟨w_1, hw_upd, hupd_b_1⟩ := State.update_append_inv hlook_bl_opt (Hole.ValHole.prepend δ vh') hupd_app
        have hw_1_eq : w_1 = .borrowMut ℓ₁ v_r :=
          Option.some.inj ((State.lookup_of_update hupd_b_1).symm.trans hlook_b)
        subst hw_1_eq
        rw [Val.update_prepend] at hw_upd
        cases δ <;> cases w_l <;> simp at hw_upd
        rename_i ℓ' v_l
        obtain ⟨_, rfl⟩ := hw_upd
        have hc := hfreshLoan.containsLoan_false_of_lookup hlook_bl_opt
        simp [Val.containsLoan] at hc
  · have hins := Hole.insideBorrowedValue_step_borrowMut_append h_m vh
    rw [← heq_b, hnotInBor] at hins
    cases hins
  · have hlook_bl : Ω_l.lookup h_b = some (.borrowMut ℓ₁ v_r) := by
      rw [← State.lookup_of_update_disjoint hdisj hupd_m, hlook_b]
    have hc := hfreshLoan.containsLoan_false_of_lookup hlook_bl
    simp [Val.containsLoan] at hc

theorem Val.containsLoanMut_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true) (ℓ : Loan) :
    v.containsLoanMut ℓ = Bool.false := by
  induction v <;> simp_all [Val.isPlainVal, Val.containsLoanMut]

theorem Val.containsLoanShr_false_of_lookup {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hno : v.containsLoanShr ℓ = Bool.false) :
    u.containsLoanShr ℓ = Bool.false := by
  induction vh generalizing v u with
  | here =>
    simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hno
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := ih hpair hno
      simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at hp
      cases hlook; exact hp.1
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := ih hpair hno
      simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at hp
      cases hlook; exact hp.2
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft
      have hp := ih hleft hno
      simp only [Val.containsLoanShr] at hp
      cases hlook; exact hp
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright
      have hp := ih hright hno
      simp only [Val.containsLoanShr] at hp
      cases hlook; exact hp
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hbor
      have hp := ih hbor hno
      simp only [Val.containsLoanShr] at hp
      cases hlook; exact hp
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hloan
      have hp := ih hloan hno
      simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at hp
      cases hlook; exact hp.2

theorem Val.not_containsLoanShr_of_update {v w v' : Val} {vh : ValHole} {ℓ : Loan}
    (hno : v.containsLoanShr ℓ = Bool.false)
    (hupd : v.update vh w = some v')
    (hw : w.containsLoanShr ℓ = Bool.false) :
    v'.containsLoanShr ℓ = Bool.false := by
  induction vh generalizing w v' with
  | here =>
    simp [Val.update] at hupd; subst hupd; exact hw
  | step vh δ ih =>
    cases δ <;> simp only [Val.update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsLoanShr_false_of_lookup hpair hno
      simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsLoanShr, hw, hp.2])
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsLoanShr_false_of_lookup hpair hno
      simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsLoanShr, hp.1, hw])
    · split at hupd <;> try contradiction
      exact ih hupd (by simp [Val.containsLoanShr, hw])
    · split at hupd <;> try contradiction
      exact ih hupd (by simp [Val.containsLoanShr, hw])
    · split at hupd <;> try contradiction
      exact ih hupd (by simp [Val.containsLoanShr, hw])
    · split at hupd <;> try contradiction
      rename_i ℓ' v₀ hloan
      have hp := Val.containsLoanShr_false_of_lookup hloan hno
      simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsLoanShr, hp.1, hw])

theorem Val.containsLoanMut_false_of_lookup {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hno : v.containsLoanMut ℓ = Bool.false) :
    u.containsLoanMut ℓ = Bool.false := by
  induction vh generalizing v u with
  | here =>
    simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hno
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := ih hpair hno
      simp only [Val.containsLoanMut, Bool.or_eq_false_iff] at hp
      cases hlook; exact hp.1
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := ih hpair hno
      simp only [Val.containsLoanMut, Bool.or_eq_false_iff] at hp
      cases hlook; exact hp.2
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft
      have hp := ih hleft hno
      simp only [Val.containsLoanMut] at hp
      cases hlook; exact hp
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright
      have hp := ih hright hno
      simp only [Val.containsLoanMut] at hp
      cases hlook; exact hp
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hbor
      have hp := ih hbor hno
      simp only [Val.containsLoanMut] at hp
      cases hlook; exact hp
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hloan
      have hp := ih hloan hno
      simp only [Val.containsLoanMut] at hp
      cases hlook; exact hp

theorem Val.not_containsLoanMut_of_update {v w v' : Val} {vh : ValHole} {ℓ : Loan}
    (hno : v.containsLoanMut ℓ = Bool.false)
    (hupd : v.update vh w = some v')
    (hw : w.containsLoanMut ℓ = Bool.false) :
    v'.containsLoanMut ℓ = Bool.false := by
  induction vh generalizing w v' with
  | here =>
    simp [Val.update] at hupd; subst hupd; exact hw
  | step vh δ ih =>
    cases δ <;> simp only [Val.update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsLoanMut_false_of_lookup hpair hno
      simp only [Val.containsLoanMut, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsLoanMut, hw, hp.2])
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsLoanMut_false_of_lookup hpair hno
      simp only [Val.containsLoanMut, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsLoanMut, hp.1, hw])
    · split at hupd <;> try contradiction
      exact ih hupd (by simp [Val.containsLoanMut, hw])
    · split at hupd <;> try contradiction
      exact ih hupd (by simp [Val.containsLoanMut, hw])
    · split at hupd <;> try contradiction
      exact ih hupd (by simp [Val.containsLoanMut, hw])
    · split at hupd <;> try contradiction
      exact ih hupd (by simp [Val.containsLoanMut, hw])

theorem Val.containsBorrowMut_false_of_lookup {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hno : v.containsBorrowMut ℓ = Bool.false) :
    u.containsBorrowMut ℓ = Bool.false := by
  induction vh generalizing v u with
  | here =>
    simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hno
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := ih hpair hno
      simp only [Val.containsBorrowMut, Bool.or_eq_false_iff] at hp
      cases hlook; exact hp.1
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := ih hpair hno
      simp only [Val.containsBorrowMut, Bool.or_eq_false_iff] at hp
      cases hlook; exact hp.2
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft
      have hp := ih hleft hno
      simp only [Val.containsBorrowMut] at hp
      cases hlook; exact hp
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright
      have hp := ih hright hno
      simp only [Val.containsBorrowMut] at hp
      cases hlook; exact hp
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hbor
      have hp := ih hbor hno
      simp only [Val.containsBorrowMut, Bool.or_eq_false_iff] at hp
      cases hlook; exact hp.2
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hloan
      have hp := ih hloan hno
      simp only [Val.containsBorrowMut] at hp
      cases hlook; exact hp

theorem Val.not_containsBorrowMut_of_update {v w v' : Val} {vh : ValHole} {ℓ : Loan}
    (hno : v.containsBorrowMut ℓ = Bool.false)
    (hupd : v.update vh w = some v')
    (hw : w.containsBorrowMut ℓ = Bool.false) :
    v'.containsBorrowMut ℓ = Bool.false := by
  induction vh generalizing w v' with
  | here =>
    simp [Val.update] at hupd; subst hupd; exact hw
  | step vh δ ih =>
    cases δ <;> simp only [Val.update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsBorrowMut_false_of_lookup hpair hno
      simp only [Val.containsBorrowMut, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsBorrowMut, hw, hp.2])
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsBorrowMut_false_of_lookup hpair hno
      simp only [Val.containsBorrowMut, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsBorrowMut, hp.1, hw])
    · split at hupd <;> try contradiction
      exact ih hupd (by simp [Val.containsBorrowMut, hw])
    · split at hupd <;> try contradiction
      exact ih hupd (by simp [Val.containsBorrowMut, hw])
    · split at hupd <;> try contradiction
      rename_i ℓ' v₀ hbor
      have hp := Val.containsBorrowMut_false_of_lookup hbor hno
      simp only [Val.containsBorrowMut, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsBorrowMut, hp.1, hw])
    · split at hupd <;> try contradiction
      exact ih hupd (by simp [Val.containsBorrowMut, hw])

theorem Val.containsLoanShr_of_canEndMutBor {v : Val} (h : v.canEndMutBor = Bool.true) (ℓ : Loan) :
    v.containsLoanShr ℓ = Bool.false := by
  induction v <;> simp_all [Val.canEndMutBor, Val.containsLoanShr]

theorem Val.containsLoanMut_of_canEndMutBor {v : Val} (h : v.canEndMutBor = Bool.true) (ℓ : Loan) :
    v.containsLoanMut ℓ = Bool.false := by
  induction v <;> simp_all [Val.canEndMutBor, Val.containsLoanMut]

theorem Val.hasNoBorrows_of_lookup {v u : Val} {vh : ValHole}
    (hv : v.hasNoBorrows = Bool.true) (hlook : v.lookup vh = some u) :
    u.hasNoBorrows = Bool.true := by
  induction vh generalizing u with
  | here =>
    simp only [Val.lookup, Option.some.injEq] at hlook
    subst hlook; exact hv
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have hp := ih hpair; simp [Val.hasNoBorrows] at hp; exact hp.1
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have hp := ih hpair; simp [Val.hasNoBorrows] at hp; exact hp.2
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; cases hlook
      have hp := ih hleft; simp [Val.hasNoBorrows] at hp; exact hp
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; cases hlook
      have hp := ih hright; simp [Val.hasNoBorrows] at hp; exact hp
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor; cases hlook
      have hp := ih hbor; simp [Val.hasNoBorrows] at hp
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan; cases hlook
      have hp := ih hloan; simp [Val.hasNoBorrows] at hp; exact hp

theorem Val.hasNoBorrows_of_update {v w v' : Val} {vh : ValHole}
    (hv : v.hasNoBorrows = Bool.true) (hw : w.hasNoBorrows = Bool.true)
    (hupd : v.update vh w = some v') :
    v'.hasNoBorrows = Bool.true := by
  induction vh generalizing w v' with
  | here =>
    simp only [Val.update, Option.some.injEq] at hupd
    subst hupd; exact hw
  | step vh δ ih =>
    cases δ <;> simp only [Val.update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.hasNoBorrows_of_lookup hv hpair
      simp only [Val.hasNoBorrows, Bool.and_eq_true] at hp
      exact ih (by simp only [Val.hasNoBorrows, Bool.and_eq_true, hw, hp.2, and_true]) hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.hasNoBorrows_of_lookup hv hpair
      simp only [Val.hasNoBorrows, Bool.and_eq_true] at hp
      exact ih (by simp only [Val.hasNoBorrows, Bool.and_eq_true, hp.1, hw, true_and]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp only [Val.hasNoBorrows, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp only [Val.hasNoBorrows, hw]) hupd
    · split at hupd <;> try contradiction
      rename_i ℓ v₀ hbor
      have hp := Val.hasNoBorrows_of_lookup hv hbor
      cases hp
    · split at hupd <;> try contradiction
      rename_i ℓ v₀ hloan
      exact ih (by simp only [Val.hasNoBorrows, hw]) hupd

alias Val.hasNoBorrows_update := Val.hasNoBorrows_of_update

theorem Val.hasNoBorrowsOrBot_of_lookup {v u : Val} {vh : ValHole}
    (hv : v.hasNoBorrowsOrBot = Bool.true) (hlook : v.lookup vh = some u) :
    u.hasNoBorrowsOrBot = Bool.true := by
  induction vh generalizing u with
  | here =>
    simp only [Val.lookup, Option.some.injEq] at hlook
    subst hlook; exact hv
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have hp := ih hpair; simp [Val.hasNoBorrowsOrBot] at hp; exact hp.1
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have hp := ih hpair; simp [Val.hasNoBorrowsOrBot] at hp; exact hp.2
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; cases hlook
      have hp := ih hleft; simp [Val.hasNoBorrowsOrBot] at hp; exact hp
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; cases hlook
      have hp := ih hright; simp [Val.hasNoBorrowsOrBot] at hp; exact hp
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor; cases hlook
      have hp := ih hbor; simp [Val.hasNoBorrowsOrBot] at hp
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan; cases hlook
      have hp := ih hloan; simp [Val.hasNoBorrowsOrBot] at hp; exact hp

theorem Val.hasNoBorrowsOrBot_of_update {v w v' : Val} {vh : ValHole}
    (hv : v.hasNoBorrowsOrBot = Bool.true) (hw : w.hasNoBorrowsOrBot = Bool.true)
    (hupd : v.update vh w = some v') :
    v'.hasNoBorrowsOrBot = Bool.true := by
  induction vh generalizing w v' with
  | here =>
    simp only [Val.update, Option.some.injEq] at hupd
    subst hupd; exact hw
  | step vh δ ih =>
    cases δ <;> simp only [Val.update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.hasNoBorrowsOrBot_of_lookup hv hpair
      simp only [Val.hasNoBorrowsOrBot, Bool.and_eq_true] at hp
      exact ih (by simp only [Val.hasNoBorrowsOrBot, Bool.and_eq_true, hw, hp.2, and_true]) hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.hasNoBorrowsOrBot_of_lookup hv hpair
      simp only [Val.hasNoBorrowsOrBot, Bool.and_eq_true] at hp
      exact ih (by simp only [Val.hasNoBorrowsOrBot, Bool.and_eq_true, hp.1, hw, true_and]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp only [Val.hasNoBorrowsOrBot, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp only [Val.hasNoBorrowsOrBot, hw]) hupd
    · split at hupd <;> try contradiction
      rename_i ℓ v₀ hbor
      have hp := Val.hasNoBorrowsOrBot_of_lookup hv hbor
      cases hp
    · split at hupd <;> try contradiction
      rename_i ℓ v₀ hloan
      exact ih (by simp only [Val.hasNoBorrowsOrBot, hw]) hupd

alias Val.hasNoBorrowsOrBot_update := Val.hasNoBorrowsOrBot_of_update

theorem Val.containsBorrowMut_of_lookup_any {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hcon : u.containsBorrowMut ℓ = Bool.true) :
    v.containsLoan ℓ = Bool.true := by
  exact Val.containsLoan_of_lookup hlook (Val.containsLoan_of_containsBorrowMut hcon)

theorem Val.not_lookup_borrowMut_of_hasNoLoansOrBorrows {v w : Val} {vh : ValHole} {ℓ : Loan}
    (hplain : v.hasNoLoansOrBorrows = Bool.true)
    (hlook : v.lookup vh = some (.borrowMut ℓ w)) : False := by
  have hcon : v.containsLoan ℓ = Bool.true :=
    Val.containsLoan_of_lookup hlook (by simp [Val.containsLoan])
  rw [Val.containsLoan_false_of_hasNoLoansOrBorrows hplain ℓ] at hcon
  cases hcon

theorem Val.exists_lookup_of_containsLoanShr {v : Val} {ℓ : Loan}
    (hc : v.containsLoanShr ℓ = Bool.true) :
    ∃ vh u, v.lookup vh = some (.loanShr ℓ u) := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
    simp [Val.containsLoanShr] at hc
  | left v τ ih =>
    obtain ⟨vh, u, hl⟩ := ih hc
    exact ⟨Hole.ValHole.prepend .left vh, u, by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl⟩
  | right v τ ih =>
    obtain ⟨vh, u, hl⟩ := ih hc
    exact ⟨Hole.ValHole.prepend .right vh, u, by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl⟩
  | borrowMut ℓ₀ v ih =>
    obtain ⟨vh, u, hl⟩ := ih hc
    exact ⟨Hole.ValHole.prepend .borrowMut vh, u, by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl⟩
  | loanShr ℓ₀ v ih =>
    simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hc
    rcases hc with rfl | hc'
    · exact ⟨.here, v, rfl⟩
    · obtain ⟨vh, u, hl⟩ := ih hc'
      exact ⟨Hole.ValHole.prepend .loanShr vh, u, by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsLoanShr, Bool.or_eq_true] at hc
    rcases hc with hc₀ | hc₁
    · obtain ⟨vh, u, hl⟩ := ih₀ hc₀
      exact ⟨Hole.ValHole.prepend .fst vh, u, by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl⟩
    · obtain ⟨vh, u, hl⟩ := ih₁ hc₁
      exact ⟨Hole.ValHole.prepend .snd vh, u, by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl⟩

alias Val.exists_lookup_loanShr_of_containsLoanShr := Val.exists_lookup_of_containsLoanShr

theorem Hole.insideSharedValue_of_append {h : Hole} {vh : ValHole} (h_in : h.insideSharedValue = Bool.true) :
    (h.append vh).insideSharedValue = Bool.true := by
  induction vh with
  | here => exact h_in
  | step vh' δ ih =>
    cases δ <;> simp [Hole.append, Hole.insideSharedValue, ih]

theorem Hole.Disjoint.step_right {h₁ h₂ : Hole} (δ : ValStep) (hd : h₁.Disjoint h₂) :
    h₁.Disjoint (Hole.step h₂ δ) := by
  refine ⟨?_, not_step_isPrefixOf_of_disjoint δ hd.symm⟩
  intro hp
  rcases hp with rfl | hp'
  · exact hd.2 (Or.inr (Hole.isPrefixOf_refl h₂))
  · exact hd.1 hp'

theorem Hole.Disjoint.step_left {h₁ h₂ : Hole} (δ : ValStep) (hd : h₁.Disjoint h₂) :
    (Hole.step h₁ δ).Disjoint h₂ :=
  (Hole.Disjoint.step_right δ hd.symm).symm

/-- Extract the region abstraction ID of a `HoleRoot` (`none` for environment identifiers). -/
def HoleRoot.absId? : HoleRoot → Option AbsId
  | .id _ => none
  | .abs absId _ => some absId

theorem Hole.absId?_eq_root_absId? (h : Hole) :
    h.absId? = h.root.absId? := by
  induction h with
  | id _ | abs _ _ => rfl
  | step _ _ ih => exact ih

theorem Hole.root_absId?_ne_of_lookup_removeAbs {Ω : State} {h : Hole} {w : Val} {absId : AbsId}
    (hl : (Ω.removeAbs absId).lookup h = some w) :
    h.root.absId? ≠ some absId := by
  intro heq
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  cases hr : h.root with
  | id i => rw [hr] at heq; simp [HoleRoot.absId?] at heq
  | abs a idx =>
    rw [hr] at heq h_eq
    simp only [HoleRoot.absId?, Option.some.injEq] at heq
    subst heq
    rw [h_eq, Hole.ofRoot] at hl
    cases hlook₀ : (Ω.removeAbs a).lookup (.abs a idx) with
    | none => rw [State.lookup_append_none hlook₀] at hl; cases hl
    | some w₀ =>
      simp only [State.lookup, State.findAbs?_removeAbs_self] at hlook₀
      cases hlook₀

theorem State.lookup_pushAbs_of_absId?_ne {Ω : State} {A : RegionAbs} {h : Hole}
    (hne : h.absId? ≠ some A.absId) :
    (Ω.pushAbs A).lookup h = Ω.lookup h := by
  induction h with
  | id _ => rfl
  | abs a idx =>
    have hne_a : a ≠ A.absId := fun e => hne (congrArg some e)
    simp only [State.lookup, State.findAbs?_pushAbs_ne Ω hne_a]
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup, ih hne]

theorem State.update_pushAbs_of_absId?_ne (Ω : State) (A : RegionAbs) {h : Hole} (w : Val)
    (hne : h.absId? ≠ some A.absId) :
    (Ω.pushAbs A).update h w = (Ω.update h w).map (fun Ω' => Ω'.pushAbs A) := by
  induction h generalizing w with
  | id _ => rfl
  | abs a idx =>
    have hne_a : a ≠ A.absId := fun e => hne (congrArg some e)
    simp only [State.update]
    rw [State.findAbs?_pushAbs_ne Ω hne_a]
    cases Ω.findAbs? a with
    | none => rfl
    | some B =>
      dsimp only [Option.map]
      split
      · rw [State.updateAbsVals_pushAbs_ne Ω A a _ hne_a]
      · rfl
  | step h' δ ih =>
    have hlook_eq := State.lookup_pushAbs_of_absId?_ne (Ω := Ω) (A := A) (h := h') hne
    cases δ <;> simp only [State.update] <;> rw [hlook_eq]
    all_goals split <;> simp [ih _ hne]

theorem Hole.uniqueAbsIn_of_pushAbs {Ω : State} {A : RegionAbs} {h : Hole}
    (huniq : h.UniqueAbsIn (Ω.pushAbs A)) : h.UniqueAbsIn Ω := by
  unfold Hole.UniqueAbsIn at huniq ⊢
  cases heq : h.absId? with
  | none => trivial
  | some a =>
    rw [heq] at huniq
    exact State.uniqueAbsAt_of_pushAbs huniq

theorem State.decompose_lookup {Ω : State} {h : Hole} {u : Val}
    (hlook : Ω.lookup h = some u) :
    (∃ id v₀ vh, h = (Hole.id id).append vh ∧ Ω id = some v₀ ∧ v₀.lookup vh = some u) ∨
    (∃ absId idx A v₀ vh, h = (Hole.abs absId idx).append vh ∧
      Ω.findAbs? absId = some A ∧ A.vals[idx]? = some v₀ ∧ v₀.lookup vh = some u) := by
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  obtain ⟨v₀, hv₀⟩ := State.lookup_root_isSome hlook
  have hsub : v₀.lookup vh = some u := by
    rw [← State.lookup_append hv₀ vh, ← h_eq, hlook]
  cases hr : h.root with
  | id id =>
    rw [hr, Hole.ofRoot] at h_eq hv₀
    exact Or.inl ⟨id, v₀, vh, h_eq, hv₀, hsub⟩
  | abs absId idx =>
    rw [hr, Hole.ofRoot] at h_eq hv₀
    simp only [State.lookup] at hv₀
    cases hA : Ω.findAbs? absId with
    | none => simp [hA] at hv₀
    | some A =>
      simp only [hA] at hv₀
      exact Or.inr ⟨absId, idx, A, v₀, vh, h_eq, hA, hv₀, hsub⟩

theorem lookup_loanMut_pushAbs_ne {Ω : State} {A : RegionAbs} {h : Hole} {ℓ : Loan} {τ : Ty}
    (hlook : (Ω.pushAbs A).lookup h = some (.loanMut ℓ τ))
    (hfreshA : Ω.FreshAbsId A.absId)
    (hnoA : ∀ (idx : Nat) (v₀ : Val), A.vals[idx]? = some v₀ → v₀.containsLoanMut ℓ = Bool.false) :
    h.absId? ≠ some A.absId := by
  intro heq
  rcases State.decompose_lookup hlook with
    ⟨id, v₀, vh, rfl, hid, hsub⟩ | ⟨absId', idx, A', v₀, vh, rfl, hfind, hget, hsub⟩
  · rw [Hole.absId?_eq_root_absId?, Hole.root_append] at heq
    cases heq
  · rw [Hole.absId?_eq_root_absId?, Hole.root_append] at heq
    simp only [Hole.root, HoleRoot.absId?, Option.some.injEq] at heq
    subst heq
    rcases State.findAbs?_pushAbs_eq_or_old hfind with rfl | hold
    · have hno := hnoA idx v₀ hget
      have hcon := Val.containsLoanMut_false_of_lookup hsub hno
      simp only [Val.containsLoanMut, beq_self_eq_true] at hcon
      cases hcon
    · have ⟨hmem, hid⟩ := State.mem_abs_of_findAbs? hold
      exact hfreshA ⟨A', hmem, hid⟩

theorem State.lookup_pushAbsList_of_ne_absId {Ω : State} {As : List RegionAbs} {h : Hole}
    (hne : ∀ B ∈ As, h.absId? ≠ some B.absId) :
    (Ω.pushAbsList As).lookup h = Ω.lookup h := by
  induction h with
  | id _ => rfl
  | abs absId idx =>
    have hne_id : ∀ B ∈ As, absId ≠ B.absId := fun B hB e => hne B hB (congrArg some e)
    simp only [State.lookup, State.findAbs?_pushAbsList_of_ne hne_id]
  | step h' δ ih =>
    have hne' : ∀ B ∈ As, h'.absId? ≠ some B.absId := fun B hB => hne B hB
    cases δ <;> simp only [State.lookup, ih hne']

theorem State.update_pushAbsList_of_ne_absId {Ω : State} {As : List RegionAbs} {h : Hole} {w : Val}
    (hne : ∀ B ∈ As, h.absId? ≠ some B.absId) :
    (Ω.pushAbsList As).update h w = (Ω.update h w).map (fun Ω' => Ω'.pushAbsList As) := by
  induction h generalizing w with
  | id _ => rfl
  | abs absId idx =>
    have hne_id : ∀ B ∈ As, absId ≠ B.absId := fun B hB e => hne B hB (congrArg some e)
    simp only [State.update, State.findAbs?_pushAbsList_of_ne hne_id]
    cases Ω.findAbs? absId with
    | none => rfl
    | some A =>
      by_cases hidx : idx < A.vals.length
      · simp only [hidx, ↓reduceIte, Option.map_some, State.updateAbsVals_pushAbsList_of_ne hne_id]
      · simp only [hidx, ↓reduceIte, Option.map_none]
  | step h' δ ih =>
    have hne' : ∀ B ∈ As, h'.absId? ≠ some B.absId := fun B hB => hne B hB
    have hlook := State.lookup_pushAbsList_of_ne_absId (Ω := Ω) (As := As) (h := h') hne'
    cases δ <;> simp only [State.update, hlook]
    all_goals split <;> simp [ih hne']

theorem State.lookup_updateAbsVals_append {Ω : State} {A : RegionAbs} {L : List Val} {v : Val}
    (hA : Ω.findAbs? A.absId = some A)
    {h : Hole} {w : Val}
    (hlook : (Ω.updateAbsVals A.absId L).lookup h = some w) :
    (Ω.updateAbsVals A.absId (L ++ [v])).lookup h = some w := by
  induction h generalizing w with
  | id i =>
    simp only [State.lookup, State.updateAbsVals] at hlook ⊢
    exact hlook
  | abs absId' idx =>
    simp only [State.lookup] at hlook ⊢
    by_cases heq : absId' = A.absId
    · subst heq
      have hfind_L := State.findAbs?_updateAbsVals_self hA L
      have hfind_Lv := State.findAbs?_updateAbsVals_self hA (L ++ [v])
      rw [hfind_L] at hlook
      rw [hfind_Lv]
      dsimp only at hlook ⊢
      have hlen : idx < L.length := (List.getElem?_eq_some_iff.mp hlook).1
      have hget : (L ++ [v])[idx]? = L[idx]? := List.getElem?_append_left hlen
      rw [hget, hlook]
    · rw [State.findAbs?_updateAbsVals_ne _ heq] at hlook ⊢
      exact hlook
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook ⊢
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      cases hlook
      have ih' := ih hpair
      rw [ih']
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      cases hlook
      have ih' := ih hpair
      rw [ih']
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft
      cases hlook
      have ih' := ih hleft
      rw [ih']
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright
      cases hlook
      have ih' := ih hright
      rw [ih']
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor
      cases hlook
      have ih' := ih hbor
      rw [ih']
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan
      cases hlook
      have ih' := ih hloan
      rw [ih']

theorem State.update_updateAbsVals_append {Ω : State} {A : RegionAbs} {L : List Val} {v : Val}
    (hA : Ω.findAbs? A.absId = some A)
    {h : Hole} {w : Val} {Ω'_r : State}
    (hupd : (Ω.updateAbsVals A.absId L).update h w = some Ω'_r) :
    ∃ A' : RegionAbs, Ω'_r.findAbs? A.absId = some A' ∧
      (Ω.updateAbsVals A.absId (L ++ [v])).update h w =
        some (Ω'_r.updateAbsVals A.absId (A'.vals ++ [v])) := by
  induction h generalizing w Ω'_r with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    have hfind := State.findAbs?_updateAbsVals_self hA L
    refine ⟨{ A with vals := L }, hfind, ?_⟩
    simp only [State.update, State.set_updateAbsVals, Option.some.injEq]
    rw [State.updateAbsVals_updateAbsVals]
  | abs absId' idx =>
    simp only [State.update] at hupd ⊢
    by_cases heq : absId' = A.absId
    · subst heq
      have hfind_L := State.findAbs?_updateAbsVals_self hA L
      have hfind_Lv := State.findAbs?_updateAbsVals_self hA (L ++ [v])
      rw [hfind_L] at hupd
      rw [hfind_Lv]
      dsimp only at hupd ⊢
      split at hupd <;> try contradiction
      rename_i hlen
      injection hupd with heq_r
      subst heq_r
      have hlen_v : idx < (L ++ [v]).length := Nat.lt_trans hlen (by simp)
      simp only [hlen_v, ↓reduceIte, Option.some.injEq]
      have hfind_upd : ((Ω.updateAbsVals A.absId L).updateAbsVals A.absId (L.set idx w)).findAbs? A.absId = some { A with vals := L.set idx w } := by
        rw [State.updateAbsVals_updateAbsVals]
        exact State.findAbs?_updateAbsVals_self hA (L.set idx w)
      refine ⟨{ A with vals := L.set idx w }, hfind_upd, ?_⟩
      dsimp only
      rw [List.set_append_left idx w hlen, State.updateAbsVals_updateAbsVals, State.updateAbsVals_updateAbsVals, State.updateAbsVals_updateAbsVals]
    · have hfind_ne := State.findAbs?_updateAbsVals_ne Ω heq L
      have hfind_ne_v := State.findAbs?_updateAbsVals_ne Ω heq (L ++ [v])
      rw [hfind_ne] at hupd
      rw [hfind_ne_v]
      cases hfind : Ω.findAbs? absId' with
      | none => rw [hfind] at hupd; contradiction
      | some B =>
        rw [hfind] at hupd
        dsimp only at hupd ⊢
        split at hupd <;> try contradiction
        rename_i hlen
        injection hupd with heq_r
        subst heq_r
        simp only [hlen, ↓reduceIte, Option.some.injEq]
        have hfind_upd : ((Ω.updateAbsVals A.absId L).updateAbsVals absId' (B.vals.set idx w)).findAbs? A.absId = some { A with vals := L } := by
          rw [State.findAbs?_updateAbsVals_ne (Ω.updateAbsVals A.absId L) (Ne.symm heq) (B.vals.set idx w), State.findAbs?_updateAbsVals_self hA L]
        refine ⟨{ A with vals := L }, hfind_upd, ?_⟩
        have hcomm := State.updateAbsVals_comm Ω (Ne.symm heq) (L ++ [v]) (B.vals.set idx w)
        rw [hcomm]
        have hcomm_r := State.updateAbsVals_comm Ω (Ne.symm heq) L (B.vals.set idx w)
        dsimp only
        rw [hcomm_r, State.updateAbsVals_updateAbsVals]
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd ⊢
    all_goals
      cases hlook : (Ω.updateAbsVals A.absId L).lookup h₀ with
      | none => rw [hlook] at hupd; contradiction
      | some v_h =>
        rw [hlook] at hupd
        have hlook_v := State.lookup_updateAbsVals_append hA hlook (v := v)
        rw [hlook_v]
        cases v_h <;> try contradiction
        first | rename_i v₁ v₂ | rename_i v₁ τ | rename_i ℓ v₁
        exact ih hupd

theorem State.lookup_updateAbsVals_ne_absId {Ω : State} {absId : AbsId} {vals' : List Val}
    {h : Hole} (hne : h.absId? ≠ some absId) :
    (Ω.updateAbsVals absId vals').lookup h = Ω.lookup h := by
  induction h with
  | id i => rfl
  | abs absId' idx =>
    simp only [State.lookup, Hole.absId?] at hne ⊢
    have hne' : absId' ≠ absId := fun heq => hne (congrArg some heq)
    rw [State.findAbs?_updateAbsVals_ne Ω hne']
  | step h₀ δ ih =>
    have hne₀ : h₀.absId? ≠ some absId := hne
    cases δ <;> simp only [State.lookup, ih hne₀]

theorem State.update_updateAbsVals_ne_absId {Ω Ω' : State} {absId : AbsId} {vals' : List Val}
    {h : Hole} {w : Val} (hne : h.absId? ≠ some absId) (hupd : Ω.update h w = some Ω') :
    (Ω.updateAbsVals absId vals').update h w = some (Ω'.updateAbsVals absId vals') := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    rfl
  | abs absId' idx =>
    simp only [Hole.absId?] at hne
    have hne' : absId' ≠ absId := fun heq => hne (congrArg some heq)
    simp only [State.update] at hupd ⊢
    rw [State.findAbs?_updateAbsVals_ne Ω hne']
    split at hupd <;> try contradiction
    rename_i A hfind
    split at hupd <;> try contradiction
    rename_i hlen
    injection hupd with heq; subst heq
    simp only [hlen, ↓reduceIte, Option.some.injEq]
    exact State.updateAbsVals_comm Ω (Ne.symm hne') vals' (A.vals.set idx w)
  | step h₀ δ ih =>
    have hne₀ : h₀.absId? ≠ some absId := hne
    have hlook_eq := State.lookup_updateAbsVals_ne_absId (Ω := Ω) (absId := absId) (vals' := vals') hne₀
    cases δ <;> simp only [State.update] at hupd ⊢ <;> rw [hlook_eq]
    all_goals split at hupd <;> try contradiction
    all_goals rename_i heq_look; exact ih hne₀ hupd

alias root_absId?_ne_of_lookup_removeAbs := Hole.root_absId?_ne_of_lookup_removeAbs

theorem Val.containsLoanMut_false_of_hasNoLoansOrBorrows {v : Val}
    (h : v.hasNoLoansOrBorrows = Bool.true) (ℓ : Loan) :
    v.containsLoanMut ℓ = Bool.false := by
  induction v <;> simp_all [Val.hasNoLoansOrBorrows, Val.containsLoanMut]

theorem disjoint_loan_bor_of_endMutBorrow
    {Ω : State} {h_l h_b : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
    (hloan : Ω.lookup h_l = some (.loanMut ℓ τ))
    (hbor : Ω.lookup h_b = some (.borrowMut ℓ v))
    (hvalid : v.canEndMutBor = Bool.true) :
    h_l.Disjoint h_b := by
  have hatom : (Val.loanMut ℓ τ).IsAtomic := Val.isAtomic_loanMut ℓ
  rcases Hole.trichotomy_of_lookup_isAtomic hloan hatom hbor with ⟨vh, rfl⟩ | hdisj
  · exfalso
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Hole.append] at hloan; rw [hloan] at hbor; cases hbor
    · have hln := hloan
      rw [State.lookup_append hbor, Val.lookup_prepend] at hln
      cases δ <;> try (simp [Val.lookup] at hln)
      have hv_look : v.lookup vh' = some (.loanMut ℓ τ) := by simpa [Val.lookup] using hln
      have hc := Val.canEndMutBor_of_lookup hvalid hv_look
      simp [Val.canEndMutBor] at hc
  · exact hdisj

end LeanDev.LLBCSharp
