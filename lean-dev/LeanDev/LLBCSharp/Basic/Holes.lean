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

/-- Whether `h` is rooted inside a `'static` region abstraction (`A.isStatic = true`) in `Ω`. -/
def insideStaticAbs (Ω : State) (h : Hole) : Bool :=
  match h.absId?.bind Ω.findAbs? with
  | some A => A.isStatic
  | none => Bool.false

@[simp]
theorem insideStaticAbs_of_insideAbs_false {Ω : State} {h : Hole}
    (hnotAbs : h.insideAbs = Bool.false) : h.insideStaticAbs Ω = Bool.false := by
  simp [insideStaticAbs, absId?_eq_none_of_insideAbs_false hnotAbs]

/-- Whether `h` addresses a location backed by a concrete LLBC memory cell/address
    (a program variable root or inside a `.borrowMut` outside region abstractions). -/
def hasLLBCAddr : Hole → Bool
  | .id (.var _) => Bool.true
  | .id (.unnamed _) | .abs _ _ => Bool.false
  | .step h .borrowMut => !h.insideAbs
  | .step h _ => h.hasLLBCAddr

theorem insideAbs_false_of_hasLLBCAddr {h : Hole} (ha : h.hasLLBCAddr = Bool.true) :
    h.insideAbs = Bool.false := by
  induction h with
  | id id => cases id <;> rfl
  | abs _ _ => cases ha
  | step h δ ih =>
    cases δ <;> simp only [hasLLBCAddr, insideAbs] at ha ⊢
    · exact ih ha
    · exact ih ha
    · exact ih ha
    · exact ih ha
    · simp at ha; exact ha
    · exact ih ha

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

@[simp]
theorem State.uniqueAbsAt_updateAbsProjs (Ω : State) (absId : AbsId) (projs' : List AbsProj) (a : AbsId) :
    (Ω.updateAbsProjs absId projs').UniqueAbsAt a ↔ Ω.UniqueAbsAt a := by
  simp only [State.UniqueAbsAt, State.updateAbsProjs]
  have hEq : (Ω.abs.map (fun A => if A.absId == absId then { A with projs := projs' } else A)).countP
      (fun B => B.absId == a) = Ω.abs.countP (fun B => B.absId == a) := by
    rw [List.countP_map]
    congr 1
    funext A
    simp only [Function.comp_def]
    by_cases h : A.absId == absId <;> simp [h]
  rw [hEq]

@[simp]
theorem State.uniqueAbsAt_updateAbs (Ω : State) (absId : AbsId)
    (vals' : List Val) (projs' : List AbsProj) (a : AbsId) :
    (Ω.updateAbs absId vals' projs').UniqueAbsAt a ↔ Ω.UniqueAbsAt a := by
  simp only [State.UniqueAbsAt, State.updateAbs]
  have hEq : (Ω.abs.map (fun A => if A.absId == absId then { A with vals := vals', projs := projs' } else A)).countP
      (fun B => B.absId == a) = Ω.abs.countP (fun B => B.absId == a) := by
    rw [List.countP_map]
    congr 1
    funext A
    simp only [Function.comp_def]
    by_cases h : A.absId == absId <;> simp [h]
  rw [hEq]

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
theorem Hole.uniqueAbsIn_updateAbsProjs (h : Hole) (Ω : State) (absId : AbsId) (projs' : List AbsProj) :
    h.UniqueAbsIn (Ω.updateAbsProjs absId projs') ↔ h.UniqueAbsIn Ω := by
  unfold Hole.UniqueAbsIn
  cases h.absId? <;> simp

@[simp]
theorem Hole.uniqueAbsIn_updateAbs (h : Hole) (Ω : State) (absId : AbsId)
    (vals' : List Val) (projs' : List AbsProj) :
    h.UniqueAbsIn (Ω.updateAbs absId vals' projs') ↔ h.UniqueAbsIn Ω := by
  unfold Hole.UniqueAbsIn
  cases h.absId? <;> simp

@[simp]
theorem Hole.uniqueAbsIn_step (h : Hole) (δ : ValStep) (Ω : State) :
    (Hole.step h δ).UniqueAbsIn Ω ↔ h.UniqueAbsIn Ω := Iff.rfl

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

@[simp]
theorem findAbs?_erase (Ω : State) (id : Ident) (absId : AbsId) :
    (Ω.erase id).findAbs? absId = Ω.findAbs? absId := rfl

@[simp]
theorem erase_updateAbsVals (Ω : State) (id : Ident) (absId : AbsId) (vals' : List Val) :
    (Ω.updateAbsVals absId vals').erase id = (Ω.erase id).updateAbsVals absId vals' := rfl

end State

/-! ## Atomic Values and Hole Trichotomy Lemmas -/

namespace Val

/-- An atomic value has no subvalues under any `ValStep`. -/
def IsAtomic (v : Val) : Prop :=
  ∀ δ : ValStep, v.lookup (.step .here δ) = none

theorem isAtomic_loanMut (ℓ : Loan) {τ : Ty} : (Val.loanMut ℓ τ).IsAtomic := by
  intro δ; cases δ <;> rfl

theorem isAtomic_borrowRes (ℓ : Loan) {τ : Ty} : (Val.borrowRes ℓ τ).IsAtomic := by
  intro δ; cases δ <;> rfl

theorem isAtomic_sym (σ : SymId) {τ : Ty} : (Val.sym σ τ).IsAtomic := by
  intro δ; cases δ <;> rfl

theorem isAtomic_symB (σ : SymId) {τ : Ty} : (Val.symB σ τ).IsAtomic := by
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
        exact Or.inr ⟨A, hA, by
          simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true,
            List.any_eq_true]
          exact Or.inl ⟨v₀, hu, hcon₀⟩⟩

theorem State.FreshLoan.containsLoan_false_of_lookup {Ω : State} {h : Hole} {u : Val} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) (hlook : Ω.lookup h = some u) :
    u.containsLoan ℓ = Bool.false := by
  cases hcon : u.containsLoan ℓ with
  | false => rfl
  | true =>
    exfalso
    exact hfresh (State.containsLoan_of_lookup hlook hcon)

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

theorem Val.containsLoanShr_of_canEndMutBor {v : Val} (h : v.canEndMutBor = Bool.true) (ℓ : Loan) :
    v.containsLoanShr ℓ = Bool.false := by
  induction v <;> simp_all [Val.canEndMutBor, Val.containsLoanShr]

/-- Extract the region abstraction ID of a `HoleRoot` (`none` for environment identifiers). -/
def HoleRoot.absId? : HoleRoot → Option AbsId
  | .id _ => none
  | .abs absId _ => some absId

theorem Hole.absId?_eq_root_absId? (h : Hole) :
    h.absId? = h.root.absId? := by
  induction h with
  | id _ | abs _ _ => rfl
  | step _ _ ih => exact ih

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
