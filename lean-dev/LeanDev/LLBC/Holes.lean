/-
  Holes, Place Resolution, and Read Rules for LLBC, HLPL, and HLPL+
  (Figure 2 of `pdf/rules.pdf` and Figures 13, 22 of arXiv:2404.02680 in explicit-hole style).
-/
import LeanDev.LLBC.Syntax

namespace LeanDev.LLBC

/-- Value steps (`δ ::= fst | snd | left | right | borrow^m | loan^s | loc`). -/
inductive ValStep where
  | fst
  | snd
  | left
  | right
  | borrowMut
  | loanShr
  | loc
  deriving DecidableEq, Repr, Inhabited

namespace ValStep

/-- Whether this step goes inside a borrowed value (`borrow^m` or `loan^s`). -/
def isBorrowed : ValStep → Bool
  | .borrowMut | .loanShr => Bool.true
  | .fst | .snd | .left | .right | .loc => Bool.false

/-- Whether this step goes inside a shared value (`loan^s`). -/
def isShared : ValStep → Bool
  | .loanShr => Bool.true
  | .fst | .snd | .left | .right | .borrowMut | .loc => Bool.false

end ValStep

/-- Holes (`h ::= id | h.δ`). -/
inductive Hole where
  | id (id : Ident)
  | step (h : Hole) (δ : ValStep)
  deriving DecidableEq, Repr, Inhabited

namespace Hole

/-- Base identifier of a hole. -/
def base : Hole → Ident
  | .id i => i
  | .step h _ => h.base

/-- Whether a hole is inside a borrowed value (`borrow^m` or `loan^s`). -/
def insideBorrowedValue : Hole → Bool
  | .id _ => Bool.false
  | .step h δ => δ.isBorrowed || h.insideBorrowedValue

/-- Whether a hole is inside a shared value (`loan^s`). -/
def insideSharedValue : Hole → Bool
  | .id _ => Bool.false
  | .step h δ => δ.isShared || h.insideSharedValue

/-- Whether `h₁` is a prefix of `h₂` (i.e. `h₂` is inside or equal to `h₁`). -/
def IsPrefixOf (h₁ : Hole) : Hole → Prop
  | .id i => h₁ = .id i
  | .step h₂ δ => h₁ = .step h₂ δ ∨ IsPrefixOf h₁ h₂

/-- Two holes are disjoint if neither is a prefix of the other. -/
def Disjoint (h₁ h₂ : Hole) : Prop :=
  ¬ h₁.IsPrefixOf h₂ ∧ ¬ h₂.IsPrefixOf h₁

end Hole

namespace State

/-- Hole lookup `Ω(h)` (Figure 2, extended with `.loc` for HLPL / HLPL+). -/
def lookup (Ω : State) : Hole → Option Val
  | .id i => Ω i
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
    | some (.left v) => some v
    | _ => none
  | .step h .right =>
    match Ω.lookup h with
    | some (.right v) => some v
    | _ => none
  | .step h .borrowMut =>
    match Ω.lookup h with
    | some (.borrowMut _ v) => some v
    | _ => none
  | .step h .loanShr =>
    match Ω.lookup h with
    | some (.loanShr _ v) => some v
    | _ => none
  | .step h .loc =>
    match Ω.lookup h with
    | some (.loc _ v) => some v
    | _ => none

/-- Hole update `Ω[h ← w]` (Figure 2, extended with `.loc` for HLPL / HLPL+). -/
def update (Ω : State) : Hole → Val → Option State
  | .id i, w => some (Ω.set i w)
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
    | some (.left _) => Ω.update h (.left w)
    | _ => none
  | .step h .right, w =>
    match Ω.lookup h with
    | some (.right _) => Ω.update h (.right w)
    | _ => none
  | .step h .borrowMut, w =>
    match Ω.lookup h with
    | some (.borrowMut ℓ _) => Ω.update h (.borrowMut ℓ w)
    | _ => none
  | .step h .loanShr, w =>
    match Ω.lookup h with
    | some (.loanShr ℓ _) => Ω.update h (.loanShr ℓ w)
    | _ => none
  | .step h .loc, w =>
    match Ω.lookup h with
    | some (.loc ℓ _) => Ω.update h (.loc ℓ w)
    | _ => none

theorem set_self (Ω : State) (id : Ident) (w : Val) :
    (Ω.set id w) id = some w := by
  simp [State.set]

theorem set_ne (Ω : State) {id id' : Ident} (w : Val) (hne : id' ≠ id) :
    (Ω.set id w) id' = Ω id' := by
  simp [State.set, hne]

/-- If `Ω(h)` is defined, updating `Ω[h ← w]` succeeds and looking up `h` yields `w`. -/
theorem update_lookup_self {Ω : State} {h : Hole} {v : Val} (hlookup : Ω.lookup h = some v) (w : Val) :
    ∃ Ω', Ω.update h w = some Ω' ∧ Ω'.lookup h = some w := by
  induction h generalizing v w with
  | id i =>
    refine ⟨Ω.set i w, rfl, ?_⟩
    simp [lookup, set]
  | step h δ ih =>
    cases δ <;> simp only [lookup] at hlookup
    · split at hlookup <;> try contradiction
      rename_i v₀ v₁ hpair
      obtain ⟨Ω', hupd, hlook'⟩ := ih hpair (.pair w v₁)
      exact ⟨Ω', by simp [update, hpair, hupd], by simp [lookup, hlook']⟩
    · split at hlookup <;> try contradiction
      rename_i v₀ v₁ hpair
      obtain ⟨Ω', hupd, hlook'⟩ := ih hpair (.pair v₀ w)
      exact ⟨Ω', by simp [update, hpair, hupd], by simp [lookup, hlook']⟩
    · split at hlookup <;> try contradiction
      rename_i v₀ hleft
      obtain ⟨Ω', hupd, hlook'⟩ := ih hleft (.left w)
      exact ⟨Ω', by simp [update, hleft, hupd], by simp [lookup, hlook']⟩
    · split at hlookup <;> try contradiction
      rename_i v₀ hright
      obtain ⟨Ω', hupd, hlook'⟩ := ih hright (.right w)
      exact ⟨Ω', by simp [update, hright, hupd], by simp [lookup, hlook']⟩
    · split at hlookup <;> try contradiction
      rename_i ℓ v₀ hbor
      obtain ⟨Ω', hupd, hlook'⟩ := ih hbor (.borrowMut ℓ w)
      exact ⟨Ω', by simp [update, hbor, hupd], by simp [lookup, hlook']⟩
    · split at hlookup <;> try contradiction
      rename_i ℓ v₀ hloan
      obtain ⟨Ω', hupd, hlook'⟩ := ih hloan (.loanShr ℓ w)
      exact ⟨Ω', by simp [update, hloan, hupd], by simp [lookup, hlook']⟩
    · split at hlookup <;> try contradiction
      rename_i ℓ v₀ hloc
      obtain ⟨Ω', hupd, hlook'⟩ := ih hloc (.loc ℓ w)
      exact ⟨Ω', by simp [update, hloc, hupd], by simp [lookup, hlook']⟩

end State

/-- Access capability (`k ∈ {imm, mut, mov}`). -/
inductive Cap where
  | imm
  | mut
  | mov
  deriving DecidableEq, Repr, Inhabited

mutual

/-- Mode-indexed place-to-hole resolution `Ω ⊢_m p ⇒^k h`
    (Figure 2 of `pdf/rules.pdf` and Figures 13, 22 of arXiv:2404.02680). -/
inductive ResolvePlace (m : LangMode) (Ω : State) : Cap → Place → Hole → Prop where
  /-- `P-Base`: `x ∈ dom(Ω)` implies `Ω ⊢_m x ⇒^k x`. -/
  | base {k : Cap} {x : Var} (hdom : Ω.inDom x) :
      ResolvePlace m Ω k (.var x) (.id (.var x))

  /-- `P-ProjPair-Fst`: `Ω ⊢_m p →^k h` and `Ω(h) = (v₀, v₁)` implies `Ω ⊢_m p.fst ⇒^k h.fst`. -/
  | projPairFst {k : Cap} {p : Place} {h : Hole} {v₀ v₁ : Val}
      (hp : ResolvePlaceIn m Ω k p h)
      (hlook : Ω.lookup h = some (.pair v₀ v₁)) :
      ResolvePlace m Ω k (.proj p .fst) (.step h .fst)

  /-- `P-ProjPair-Snd`: `Ω ⊢_m p →^k h` and `Ω(h) = (v₀, v₁)` implies `Ω ⊢_m p.snd ⇒^k h.snd`. -/
  | projPairSnd {k : Cap} {p : Place} {h : Hole} {v₀ v₁ : Val}
      (hp : ResolvePlaceIn m Ω k p h)
      (hlook : Ω.lookup h = some (.pair v₀ v₁)) :
      ResolvePlace m Ω k (.proj p .snd) (.step h .snd)

  /-- `P-ProjSum-Left`: `Ω ⊢_m p →^k h` and `Ω(h) = Left v` implies `Ω ⊢_m p.left ⇒^k h.left`. -/
  | projSumLeft {k : Cap} {p : Place} {h : Hole} {v : Val}
      (hp : ResolvePlaceIn m Ω k p h)
      (hlook : Ω.lookup h = some (.left v)) :
      ResolvePlace m Ω k (.proj p .left) (.step h .left)

  /-- `P-ProjSum-Right`: `Ω ⊢_m p →^k h` and `Ω(h) = Right v` implies `Ω ⊢_m p.right ⇒^k h.right`. -/
  | projSumRight {k : Cap} {p : Place} {h : Hole} {v : Val}
      (hp : ResolvePlaceIn m Ω k p h)
      (hlook : Ω.lookup h = some (.right v)) :
      ResolvePlace m Ω k (.proj p .right) (.step h .right)

  /-- `P-Deref-MutBorrow` (LLBC / HLPL+): for `k ∈ {imm, mut}`, `Ω ⊢_m p →^k h` and
      `Ω(h) = borrow^m ℓ v` implies `Ω ⊢_m *p ⇒^k h.borrow^m`. -/
  | derefMutBorrow {k : Cap} {p : Place} {h : Hole} {ℓ : Loan} {v : Val}
      (hm : m = .llbc ∨ m = .hlplPlus)
      (hk : k = .imm ∨ k = .mut)
      (hp : ResolvePlaceIn m Ω k p h)
      (hlook : Ω.lookup h = some (.borrowMut ℓ v)) :
      ResolvePlace m Ω k (.deref p) (.step h .borrowMut)

  /-- `P-Deref-SharedBorrow` (LLBC / HLPL+): `Ω ⊢_m p →^imm h`, `Ω(h) = borrow^s ℓ`,
      and `Ω(h_loan) = loan^s ℓ v` implies `Ω ⊢_m *p ⇒^imm h_loan`. -/
  | derefSharedBorrow {p : Place} {h h_loan : Hole} {ℓ : Loan} {v : Val}
      (hm : m = .llbc ∨ m = .hlplPlus)
      (hp : ResolvePlaceIn m Ω .imm p h)
      (hlook : Ω.lookup h = some (.borrowShr ℓ))
      (hloan : Ω.lookup h_loan = some (.loanShr ℓ v)) :
      ResolvePlace m Ω .imm (.deref p) h_loan

  /-- `P-Deref-Ptr-Loc-Val` (HLPL / HLPL+): for `k ∈ {imm, mut}`, `Ω ⊢_m p →^k h`,
      `Ω(h) = ptr ℓ`, and `Ω(h_loc) = loc ℓ v` implies `Ω ⊢_m *p ⇒^k h_loc.loc`
      (steps into the value inside `loc ℓ v`, enabling writes/projections through `*p`). -/
  | derefPtrLocVal {k : Cap} {p : Place} {h h_loc : Hole} {ℓ : Loan} {v : Val}
      (hm : m = .hlpl ∨ m = .hlplPlus)
      (hk : k = .imm ∨ k = .mut)
      (hp : ResolvePlaceIn m Ω k p h)
      (hlook : Ω.lookup h = some (.ptr ℓ))
      (hloc : Ω.lookup h_loc = some (.loc ℓ v)) :
      ResolvePlace m Ω k (.deref p) (.step h_loc .loc)

  /-- `P-Deref-Ptr-Loc` (HLPL / HLPL+): for `k ∈ {imm, mut}`, `Ω ⊢_m p →^k h`,
      `Ω(h) = ptr ℓ`, and `Ω(h_loc) = loc ℓ v` implies `Ω ⊢_m *p ⇒^k h_loc`
      (targets the `loc ℓ v` node itself so `&(*p)` / `&mut (*p)` can reuse `ℓ`). -/
  | derefPtrLoc {k : Cap} {p : Place} {h h_loc : Hole} {ℓ : Loan} {v : Val}
      (hm : m = .hlpl ∨ m = .hlplPlus)
      (hk : k = .imm ∨ k = .mut)
      (hp : ResolvePlaceIn m Ω k p h)
      (hlook : Ω.lookup h = some (.ptr ℓ))
      (hloc : Ω.lookup h_loc = some (.loc ℓ v)) :
      ResolvePlace m Ω k (.deref p) h_loc

  /-- `P-Deref-Ptr-SharedLoan` (HLPL+): `Ω ⊢_hlplPlus p →^imm h`, `Ω(h) = ptr ℓ`,
      and `Ω(h_loan) = loan^s ℓ v` implies `Ω ⊢_hlplPlus *p ⇒^imm h_loan`
      (allows dereferencing a pointer targeting a shared loan in `HLPL+`). -/
  | derefPtrSharedLoan {p : Place} {h h_loan : Hole} {ℓ : Loan} {v : Val}
      (hm : m = .hlplPlus)
      (hp : ResolvePlaceIn m Ω .imm p h)
      (hlook : Ω.lookup h = some (.ptr ℓ))
      (hloan : Ω.lookup h_loan = some (.loanShr ℓ v)) :
      ResolvePlace m Ω .imm (.deref p) h_loan

/-- Mode-indexed inner place-to-hole resolution `Ω ⊢_m p →^k h`. -/
inductive ResolvePlaceIn (m : LangMode) (Ω : State) : Cap → Place → Hole → Prop where
  /-- `P-Sub`: `Ω ⊢_m p ⇒^k h` implies `Ω ⊢_m p →^k h`. -/
  | sub {k : Cap} {p : Place} {h : Hole}
      (hp : ResolvePlace m Ω k p h) :
      ResolvePlaceIn m Ω k p h

  /-- `P-SharedLoan` (LLBC / HLPL+): `Ω ⊢_m p →^imm h` and `Ω(h) = loan^s ℓ v`
      implies `Ω ⊢_m p →^imm h.loan^s`. -/
  -- FIXME: In `.llbc` mode, both `ResolvePlaceIn.sharedLoan` (`P-SharedLoan`) and
  -- `Val.stripLoansAndLocs` (`E-Match` in `Syntax.lean`) unwrap arbitrarily many nested `loan^s`
  -- wrappers, whereas Figure 2 / Figure 5 of `pdf/rules.pdf` and `src/llbc/interp/places.rs` /
  -- `src/llbc/interp/mod.rs` (`strip_one_loan`) unwrap at most one `loan^s`. For `.llbc`, this
  -- premise should use `ResolvePlace` (and `E-Match` should strip at most one `loan^s`), or a
  -- state invariant should establish that directly nested `loan^s` values are unreachable.
  | sharedLoan {p : Place} {h : Hole} {ℓ : Loan} {v : Val}
      (hm : m = .llbc ∨ m = .hlplPlus)
      (hp : ResolvePlaceIn m Ω .imm p h)
      (hlook : Ω.lookup h = some (.loanShr ℓ v)) :
      ResolvePlaceIn m Ω .imm p (.step h .loanShr)

  /-- `P-Loc` (HLPL / HLPL+): `Ω ⊢_m p →^imm h` and `Ω(h) = loc ℓ v`
      implies `Ω ⊢_m p →^imm h.loc` (only immutable access `imm` may step through `loc` directly). -/
  | loc {p : Place} {h : Hole} {ℓ : Loan} {v : Val}
      (hm : m = .hlpl ∨ m = .hlplPlus)
      (hp : ResolvePlaceIn m Ω .imm p h)
      (hlook : Ω.lookup h = some (.loc ℓ v)) :
      ResolvePlaceIn m Ω .imm p (.step h .loc)

end

/-- Mode-indexed read judgment `⊢_m Ω(p) ⇒^k v` (Figure 2). -/
inductive ReadPlace (m : LangMode) (Ω : State) (k : Cap) (p : Place) (v : Val) : Prop where
  /-- `Read`: `Ω ⊢_m p ⇒^k h` and `Ω(h) = v` implies `⊢_m Ω(p) ⇒^k v`. -/
  | mk {h : Hole}
      (hres : ResolvePlace m Ω k p h)
      (hlook : Ω.lookup h = some v) :
      ReadPlace m Ω k p v

end LeanDev.LLBC
