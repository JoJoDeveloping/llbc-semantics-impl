/-
  Refinement and Forward Simulation from `HLPL` (`LeanDev.LLBC` in `.hlpl` mode)
  to the Pointer Language `PL` (`LeanDev.PL`)
  (Section 3.3–3.4 and Appendix B, Figures 31–34, Definition B.1, Lemmas B.3–B.7,
   Theorem B.2, and Theorem 3.4 of arXiv:2404.02680).
-/
import LeanDev.LLBC.Semantics
import LeanDev.Simulations.HoleLemmas
import LeanDev.PL.Semantics
import LeanDev.PL.Compilation

namespace LeanDev.PL

/-!
================================================================================
## Section 1: Value Concretization, Location Compatibility, and `PLHLPLRel`
================================================================================
-/

/-- Concrete cell offset within a memory block corresponding to an `LLBC.Hole` in state `Ω`. -/
def holeToOffset (Ω : LLBC.State) : LLBC.Hole → Offset
  | .id _ => 0
  | .step h .fst => holeToOffset Ω h
  | .step h .snd =>
    match Ω.lookup h with
    | some (.pair v₀ _) => holeToOffset Ω h + v₀.sizeof
    | _ => holeToOffset Ω h
  | .step h .left => holeToOffset Ω h + 1
  | .step h .right => holeToOffset Ω h + 1
  | .step h .loc | .step h .borrowMut | .step h .loanShr => holeToOffset Ω h

/-- Concrete `PL` address corresponding to an `LLBC.Hole` under `blockof` in state `Ω`. -/
def holeToAddr? (Ω : LLBC.State) (blockof : ScopedVar → Option BlockId) (h : LLBC.Hole) : Option Addr :=
  match h.base with
  | .scoped sv => (blockof sv).map (fun bi => ⟨bi, holeToOffset Ω h⟩)
  | .unnamed _ => none

/-- Concretization of an `HLPL` value into a `PL` flat cell array (`C_v` in Figure 31 of arXiv:2404.02680).
    - Strips `.loc ℓ v` wrappers (`Concrete-Loc`).
    - Maps `.ptr ℓ` to `[.ptr addr]` via `addrof` (`Concrete-Ptr-Location`).
    - Maps `.bot τ` (and `.loanMut _ τ`) to `List.replicate τ.sizeof .bot` (`Concrete-Bot`).
    - Prepends `.false` / `.true` and pads sum branches with `.bot` (`Concrete-Sum-Left/Right`). -/
def concretizeVal (addrof : LLBC.Loan → Option Addr) : LLBC.Val → PLVal
  | .lit l => [.lit (compileLit l)]
  | .left v τ₁ =>
    let cv := concretizeVal addrof v
    .false :: (cv ++ sumPad cv τ₁.sizeof)
  | .right v τ₀ =>
    let cv := concretizeVal addrof v
    .true :: (cv ++ sumPad cv τ₀.sizeof)
  | .pair v₀ v₁ => concretizeVal addrof v₀ ++ concretizeVal addrof v₁
  | .loc _ v | .loanShr _ v => concretizeVal addrof v
  | .ptr ℓ | .borrowMut ℓ _ | .borrowShr ℓ | .borrowRes ℓ => [.ptr ((addrof ℓ).getD ⟨0, 0⟩)]
  | .loanMut _ τ | .bot τ => List.replicate τ.sizeof .bot

@[simp]
theorem concretizeVal_length (addrof : LLBC.Loan → Option Addr) (v : LLBC.Val) :
    (concretizeVal addrof v).length = v.sizeof := by
  induction v <;> simp [concretizeVal, LLBC.Val.sizeof, *] <;> omega

/-- Update `addrof` with a mapping `ℓ ↦ some addr`. -/
def updateAddrof (addrof : LLBC.Loan → Option Addr) (ℓ : LLBC.Loan) (addr : Addr) :
    LLBC.Loan → Option Addr :=
  fun ℓ' => if ℓ' == ℓ then some addr else addrof ℓ'

/-- Update `blockof` with a mapping `sv ↦ some bi`. -/
def updateBlockof (blockof : ScopedVar → Option BlockId) (sv : ScopedVar) (bi : BlockId) :
    ScopedVar → Option BlockId :=
  fun sv' => if sv' == sv then some bi else blockof sv'

/-- Remove variable `sv` from `blockof` (`sv ↦ none`). -/
def eraseBlockof (blockof : ScopedVar → Option BlockId) (sv : ScopedVar) :
    ScopedVar → Option BlockId :=
  fun sv' => if sv' == sv then none else blockof sv'

/-- Recursive location-address compatibility on an `HLPL` value at block `bi` and cell offset `off`:
    every `loc ℓ v` occurring at sub-offset `off'` has `addrof ℓ = some ⟨bi, off'⟩` (Figure 33),
    and no `LLBC`-only `.borrowMut` nodes occur. -/
def ValLocCompat (addrof : LLBC.Loan → Option Addr) (bi : BlockId) (off : Offset) : LLBC.Val → Prop
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ | .borrowRes _ | .ptr _ => True
  | .borrowMut _ _ => False
  | .left v _ => ValLocCompat addrof bi (off + 1) v
  | .right v _ => ValLocCompat addrof bi (off + 1) v
  | .pair v₀ v₁ =>
      ValLocCompat addrof bi off v₀ ∧
      ValLocCompat addrof bi (off + v₀.sizeof) v₁
  | .loc ℓ v =>
      addrof ℓ = some ⟨bi, off⟩ ∧ ValLocCompat addrof bi off v
  | .loanShr _ v =>
      ValLocCompat addrof bi off v

/-- A value is location-and-`borrowMut`-free if `ValLocCompat` holds at every `(addrof, bi, off)`. -/
def ValLocFree (v : LLBC.Val) : Prop :=
  ∀ addrof bi off, ValLocCompat addrof bi off v

/-- Compatibility predicate `Compatible blockof addrof Ω_hlpl` (Figure 33 of arXiv:2404.02680):
    1. `dom_iff`: `blockof` is defined on the exact set of named variables in `Ω_hlpl`.
    2. `blockof_inj`: `blockof` is injective on variables.
    3. `loc_compat`: every `loc ℓ v` in a variable `x` with `blockof x = some bi` at offset `off`
       has `addrof ℓ = some ⟨bi, off⟩`.
    4. `unnamed_noLoc`: anonymous ghost variables `_u` contain no `loc` values. -/
structure Compatible
    (blockof : ScopedVar → Option BlockId)
    (addrof : LLBC.Loan → Option Addr)
    (Ω_hlpl : LLBC.State) : Prop where
  dom_iff : ∀ sv : ScopedVar, (blockof sv).isSome ↔ (Ω_hlpl (.scoped sv)).isSome
  blockof_inj : ∀ sv₁ sv₂ : ScopedVar, ∀ bi : BlockId,
    blockof sv₁ = some bi → blockof sv₂ = some bi → sv₁ = sv₂
  loc_compat : ∀ (sv : ScopedVar) (bi : BlockId) (v : LLBC.Val),
    blockof sv = some bi → Ω_hlpl (.scoped sv) = some v → ValLocCompat addrof bi 0 v
  unnamed_noLoc : ∀ (u : LLBC.Unnamed) (v : LLBC.Val),
    Ω_hlpl (.unnamed u) = some v → v.containsLoc = Bool.false

/-- Strict compatibility predicate `CompatibleStrict blockof addrof Ω_hlpl`
    including the 4th premise of Figure 33 (arXiv:2404.02680):
    every `ptr ℓ` in `Ω_hlpl` has `ℓ ∈ dom(addrof)` pointing to an active `loc ℓ v`. -/
structure CompatibleStrict
    (blockof : ScopedVar → Option BlockId)
    (addrof : LLBC.Loan → Option Addr)
    (Ω_hlpl : LLBC.State) : Prop extends Compatible blockof addrof Ω_hlpl where
  ptr_has_loc : ∀ ℓ : LLBC.Loan, Ω_hlpl.containsPtr ℓ →
    ∃ sv bi h_loc v,
      h_loc.base = .scoped sv ∧
      blockof sv = some bi ∧
      addrof ℓ = some ⟨bi, holeToOffset Ω_hlpl h_loc⟩ ∧
      Ω_hlpl.lookup h_loc = some (.loc ℓ v)

theorem CompatibleStrict.empty :
    CompatibleStrict (fun _ => none) (fun _ => none) LLBC.State.empty :=
  ⟨⟨by simp, by nofun, by nofun, by simp⟩, fun _ ⟨_, _, h, _⟩ => by simp at h⟩

/-- State concretization and refinement `Ω_pl ≤ C_Ω blockof addrof Ω_hlpl`
    (Figures 31 & 34 of arXiv:2404.02680). -/
structure StateConcretizesLe
    (blockof : ScopedVar → Option BlockId)
    (addrof : LLBC.Loan → Option Addr)
    (Ω_pl : PL.State)
    (Ω_hlpl : LLBC.State) : Prop where
  env_eq : ∀ sv : ScopedVar, Ω_pl.getScopedEnv? sv = blockof sv
  mem_dom : ∀ bi : BlockId, (Ω_pl.getMem? bi).isSome ↔ ∃ sv, blockof sv = some bi
  mem_le : ∀ (sv : ScopedVar) (bi : BlockId) (v_hlpl : LLBC.Val),
    blockof sv = some bi →
    Ω_hlpl (.scoped sv) = some v_hlpl →
    ∃ v_pl, Ω_pl.getMem? bi = some v_pl ∧ PLVal.le v_pl (concretizeVal addrof v_hlpl)

/-- Refinement relation `Ω_pl ≤ Ω_hlpl` (`PLHLPLRel Ω_pl Ω_hlpl`, Definition B.1 of arXiv:2404.02680):
    there exist `blockof` and `addrof` such that `Compatible blockof addrof Ω_hlpl`
    and `Ω_pl ≤ C_Ω blockof addrof Ω_hlpl`. -/
def PLHLPLRel (Ω_pl : PL.State) (Ω_hlpl : LLBC.State) : Prop :=
  ∃ (blockof : ScopedVar → Option BlockId) (addrof : LLBC.Loan → Option Addr),
    Compatible blockof addrof Ω_hlpl ∧
    StateConcretizesLe blockof addrof Ω_pl Ω_hlpl

/-- Empty states in `PL` and `HLPL` are related by `PLHLPLRel`. -/
theorem PLHLPLRel.empty : PLHLPLRel PL.State.empty LLBC.State.empty :=
  ⟨_, _, CompatibleStrict.empty.toCompatible, ⟨by simp, by simp, by nofun⟩⟩

/-- `PLHLPLRel Ω_pl Ω_hlpl` implies that `Ω_pl` and `Ω_hlpl` have the exact same bound program variables. -/
theorem PLHLPLRel.dom_iff {Ω_pl : PL.State} {Ω_hlpl : LLBC.State}
    (hrel : PLHLPLRel Ω_pl Ω_hlpl) (sv : ScopedVar) :
    (Ω_pl.getScopedEnv? sv).isSome ↔ (Ω_hlpl (.scoped sv)).isSome := by
  obtain ⟨blockof, _, hcompat, hconc⟩ := hrel
  rw [hconc.env_eq sv]
  exact hcompat.dom_iff sv

theorem PLHLPLRel.dom_iff_var {Ω_pl : PL.State} {Ω_hlpl : LLBC.State}
    (hrel : PLHLPLRel Ω_pl Ω_hlpl) (x : Var) :
    (Ω_pl.getEnv? x).isSome ↔ (Ω_hlpl (.var x)).isSome :=
  hrel.dom_iff ⟨0, x⟩

/-- `State.le` on `PL` states composes on the left with `StateConcretizesLe`. -/
theorem StateConcretizesLe.of_le {blockof : ScopedVar → Option BlockId} {addrof : LLBC.Loan → Option Addr}
    {Ω₁ Ω₂ : PL.State} {Ω_hlpl : LLBC.State}
    (hle : Ω₁.le Ω₂) (hconc : StateConcretizesLe blockof addrof Ω₂ Ω_hlpl) :
    StateConcretizesLe blockof addrof Ω₁ Ω_hlpl where
  env_eq sv := (hle.env_eq sv).trans (hconc.env_eq sv)
  mem_dom bi := (hle.mem_dom bi).trans (hconc.mem_dom bi)
  mem_le sv bi v_hlpl hbi hv := by
    obtain ⟨v₂, hmem₂, hle₂⟩ := hconc.mem_le sv bi v_hlpl hbi hv
    obtain ⟨v₁, hmem₁, hle₁⟩ := hle.mem_le bi v₂ hmem₂
    exact ⟨v₁, hmem₁, hle₁.trans hle₂⟩

/-- Shift `blockof` frame indices by `δ`. -/
def shiftBlockof (δ : Int) (blockof : ScopedVar → Option BlockId) : ScopedVar → Option BlockId :=
  fun sv => blockof (LLBC.ScopedVar.shiftFrame (-δ) sv)

/-- `Compatible` is preserved under stack frame shifting. -/
theorem Compatible.shiftFrame (δ : Int) {blockof : ScopedVar → Option BlockId}
    {addrof : LLBC.Loan → Option Addr} {Ω_hlpl : LLBC.State}
    (hcompat : Compatible blockof addrof Ω_hlpl) :
    Compatible (shiftBlockof δ blockof) addrof (Ω_hlpl.shiftFrame δ) where
  dom_iff sv := by
    simp only [shiftBlockof]
    rw [LLBC.State.shiftFrame_apply]
    exact hcompat.dom_iff (LLBC.ScopedVar.shiftFrame (-δ) sv)
  blockof_inj sv₁ sv₂ bi h₁ h₂ := by
    dsimp [shiftBlockof] at h₁ h₂
    have h_eq := hcompat.blockof_inj _ _ bi h₁ h₂
    exact (LLBC.ScopedVar.shiftFrame_inj (-δ)).mp h_eq
  loc_compat sv bi v hbi hv := by
    dsimp [shiftBlockof] at hbi
    rw [LLBC.State.shiftFrame_apply] at hv
    exact hcompat.loc_compat _ bi v hbi hv
  unnamed_noLoc u v hv := by
    rw [LLBC.State.shiftFrame_apply] at hv
    exact hcompat.unnamed_noLoc u v hv

/-- `StateConcretizesLe` is preserved under stack frame shifting. -/
theorem StateConcretizesLe.shiftFrame (δ : Int) {blockof : ScopedVar → Option BlockId}
    {addrof : LLBC.Loan → Option Addr} {Ω_pl : State} {Ω_hlpl : LLBC.State}
    (hconc : StateConcretizesLe blockof addrof Ω_pl Ω_hlpl) :
    StateConcretizesLe (shiftBlockof δ blockof) addrof (Ω_pl.shiftFrame δ) (Ω_hlpl.shiftFrame δ) where
  env_eq sv := by
    simp only [State.shiftFrame_apply, shiftBlockof]
    exact hconc.env_eq (LLBC.ScopedVar.shiftFrame (-δ) sv)
  mem_dom bi := by
    simp only [State.getMem?_shiftFrame]
    rw [hconc.mem_dom bi]
    constructor
    · rintro ⟨sv, hsv⟩
      exact ⟨LLBC.ScopedVar.shiftFrame δ sv, by
        dsimp [shiftBlockof]
        rw [LLBC.ScopedVar.shiftFrame_neg_cancel]
        exact hsv⟩
    · rintro ⟨sv, hsv⟩
      dsimp [shiftBlockof] at hsv
      exact ⟨_, hsv⟩
  mem_le sv bi v_hlpl hbi hv := by
    dsimp [shiftBlockof] at hbi
    rw [LLBC.State.shiftFrame_apply] at hv
    have := hconc.mem_le (LLBC.ScopedVar.shiftFrame (-δ) sv) bi v_hlpl hbi hv
    simp only [State.getMem?_shiftFrame]
    exact this

theorem PLHLPLRel.shiftFrame (δ : Int) {Ω_pl : State} {Ω_hlpl : LLBC.State}
    (hrel : PLHLPLRel Ω_pl Ω_hlpl) :
    PLHLPLRel (Ω_pl.shiftFrame δ) (Ω_hlpl.shiftFrame δ) := by
  obtain ⟨blockof, addrof, hcompat, hconc⟩ := hrel
  exact ⟨shiftBlockof δ blockof, addrof, hcompat.shiftFrame δ, hconc.shiftFrame δ⟩

theorem PLHLPLRel.pushFrame {Ω_pl : State} {Ω_hlpl : LLBC.State}
    (hrel : PLHLPLRel Ω_pl Ω_hlpl) :
    PLHLPLRel Ω_pl.pushFrame Ω_hlpl.pushFrame :=
  hrel.shiftFrame 1

theorem PLHLPLRel.popFrame {Ω_pl : State} {Ω_hlpl : LLBC.State}
    (hrel : PLHLPLRel Ω_pl Ω_hlpl) :
    PLHLPLRel Ω_pl.popFrame Ω_hlpl.popFrame :=
  hrel.shiftFrame (-1)

/-!
================================================================================
## Section 2: Lemma B.3 (`HLPL-Rvalue-NoLoc`)
================================================================================
-/

/-- Copying a value in `LLBC`/`HLPL` removes all `loc` wrappers (`Copy-Loc`). -/
theorem copyVal_containsLoc_false {v v' : LLBC.Val} (hcopy : LLBC.CopyVal v v') :
    v'.containsLoc = Bool.false := by
  induction hcopy <;> simp [LLBC.Val.containsLoc, *]

/-- A value that satisfies `canMoveHLPL` (`⊥, loc ∉ v`) contains no `loc`. -/
theorem containsLoc_false_of_canMoveHLPL {v : LLBC.Val} (h : v.canMoveHLPL = Bool.true) :
    v.containsLoc = Bool.false := by
  induction v <;> simp_all [LLBC.Val.canMoveHLPL, LLBC.Val.containsLoc]

/-- Evaluating an operand in `HLPL` produces a value containing no `loc` subvalues. -/
theorem evalOp_hlpl_containsLoc_false {Ω Ω' : LLBC.State} {op : LLBC.Operand} {v : LLBC.Val}
    (heval : LLBC.EvalOp .hlpl Ω op v Ω') :
    v.containsLoc = Bool.false := by
  induction heval with
  | move _ _ hvalid _ => exact containsLoc_false_of_canMoveHLPL hvalid
  | copy _ hcopy => exact copyVal_containsLoc_false hcopy
  | _ => simp_all [LLBC.Val.containsLoc]

/-- **Lemma B.3 (`HLPL-Rvalue-NoLoc`)**:
    For all `Ω_hlpl`, `rv`, `v`, and `Ω'_hlpl` such that `Ω_hlpl ⊢_hlpl rv ⇓ (v, Ω'_hlpl)`,
    there are no `loc` values in `v` (`v.containsLoc = Bool.false`). -/
theorem hlpl_rvalue_noLoc {Ω Ω' : LLBC.State} {rv : LLBC.Rval} {v : LLBC.Val}
    (heval : LLBC.EvalRval .hlpl Ω rv v Ω') :
    v.containsLoc = Bool.false := by
  cases heval with
  | op hop => exact evalOp_hlpl_containsLoc_false hop
  | mutBorrow hm | sharedBorrow hm | reservedBorrow hm => cases hm
  | _ => rfl

/-!
================================================================================
## Section 3: Algebraic Lemmas for Slices, Holes, `concretizeVal`, and `ValLocCompat`
================================================================================
-/

/-- Nested slice read lemma: reading `(off₂, sz₂)` from a slice `(off₁, sz₁)` of `xs`
    equals reading `(off₁ + off₂, sz₂)` directly from `xs`. -/
theorem PLVal.getSlice_getSlice {xs u v : List Cell} {off₁ sz₁ off₂ sz₂ : Nat}
    (h₁ : PLVal.getSlice xs off₁ sz₁ = some u)
    (h₂ : PLVal.getSlice u off₂ sz₂ = some v) :
    PLVal.getSlice xs (off₁ + off₂) sz₂ = some v := by
  induction off₁ generalizing xs with
  | zero =>
    simp only [Nat.zero_add, PLVal.getSlice_zero] at h₁ ⊢
    induction off₂ generalizing xs sz₁ u with
    | zero =>
      simp only [PLVal.getSlice_zero] at h₂ ⊢
      induction sz₂ generalizing xs sz₁ u v with
      | zero =>
        cases h₂
        rfl
      | succ sz₂ ih_sz =>
        cases u with
        | nil => cases h₂
        | cons x us =>
          cases sz₁ with
          | zero => cases h₁
          | succ sz₁ =>
            cases xs with
            | nil => cases h₁
            | cons x' xss =>
              simp only [PLVal.takeExact, Option.map_eq_some_iff, List.cons.injEq] at h₁ h₂
              obtain ⟨us', h₁', rfl, rfl⟩ := h₁
              obtain ⟨v', h₂', rfl⟩ := h₂
              simp [PLVal.takeExact, ih_sz h₂' h₁']
    | succ off₂ ih_off₂ =>
      cases u with
      | nil => cases h₂
      | cons x us =>
        cases sz₁ with
        | zero => cases h₁
        | succ sz₁ =>
          cases xs with
          | nil => cases h₁
          | cons x' xss =>
            simp only [PLVal.takeExact, Option.map_eq_some_iff, List.cons.injEq] at h₁
            obtain ⟨us', h₁', rfl, rfl⟩ := h₁
            exact ih_off₂ h₂ h₁'
  | succ off₁ ih_off₁ =>
    cases xs with
    | nil => cases h₁
    | cons x xss =>
      rw [Nat.succ_add]
      exact ih_off₁ h₁

private theorem PLVal.replacePrefix_eq_self_of_takeExact {xs u : List Cell} {sz : Nat}
    (htake : PLVal.takeExact xs sz = some u) :
    PLVal.replacePrefix xs u = some xs := by
  induction sz generalizing xs u with
  | zero =>
    cases htake
    rfl
  | succ sz ih =>
    cases xs with
    | nil => cases htake
    | cons x xss =>
      simp only [PLVal.takeExact, Option.map_eq_some_iff] at htake
      obtain ⟨us, htake', rfl⟩ := htake
      simp [PLVal.replacePrefix, ih htake']

private theorem PLVal.replacePrefix_replacePrefix_of_takeExact {xs u w u' xs' : List Cell} {sz₁ : Nat}
    (htake : PLVal.takeExact xs sz₁ = some u)
    (hrep₁ : PLVal.replacePrefix u w = some u')
    (hrep₂ : PLVal.replacePrefix xs u' = some xs') :
    PLVal.replacePrefix xs w = some xs' := by
  induction w generalizing xs sz₁ u u' xs' with
  | nil =>
    cases hrep₁
    have hself := PLVal.replacePrefix_eq_self_of_takeExact htake
    exact hself.symm.trans hrep₂
  | cons c ws ih =>
    cases u with
    | nil => cases hrep₁
    | cons x us =>
      cases sz₁ with
      | zero => cases htake
      | succ sz₁ =>
        cases xs with
        | nil => cases htake
        | cons x' xss =>
          simp only [PLVal.takeExact, Option.map_eq_some_iff, List.cons.injEq] at htake
          obtain ⟨us', htake', rfl, rfl⟩ := htake
          simp only [PLVal.replacePrefix, Option.map_eq_some_iff] at hrep₁
          obtain ⟨u'', hrep₁', rfl⟩ := hrep₁
          simp only [PLVal.replacePrefix, Option.map_eq_some_iff] at hrep₂
          obtain ⟨xss', hrep₂', rfl⟩ := hrep₂
          simp [PLVal.replacePrefix, ih htake' hrep₁' hrep₂']

private theorem PLVal.setSlice_replacePrefix_of_takeExact {xs u w u' xs' : List Cell} {sz₁ off₂ : Nat}
    (htake : PLVal.takeExact xs sz₁ = some u)
    (hset₁ : PLVal.setSlice u off₂ w = some u')
    (hrep₂ : PLVal.replacePrefix xs u' = some xs') :
    PLVal.setSlice xs off₂ w = some xs' := by
  induction off₂ generalizing xs sz₁ u u' xs' with
  | zero =>
    exact PLVal.replacePrefix_replacePrefix_of_takeExact htake hset₁ hrep₂
  | succ off₂ ih =>
    cases u with
    | nil => cases hset₁
    | cons x us =>
      cases sz₁ with
      | zero => cases htake
      | succ sz₁ =>
        cases xs with
        | nil => cases htake
        | cons x' xss =>
          simp only [PLVal.takeExact, Option.map_eq_some_iff, List.cons.injEq] at htake
          obtain ⟨us', htake', rfl, rfl⟩ := htake
          simp only [PLVal.setSlice, Option.map_eq_some_iff] at hset₁
          obtain ⟨u'', hset₁', rfl⟩ := hset₁
          simp only [PLVal.replacePrefix, Option.map_eq_some_iff] at hrep₂
          obtain ⟨xss', hrep₂', rfl⟩ := hrep₂
          simp [PLVal.setSlice, ih htake' hset₁' hrep₂']

/-- Nested slice write lemma: updating `off₂` with `w` inside slice `(off₁, sz₁)` of `xs`
    and writing the updated slice back at `off₁` equals writing `w` at `off₁ + off₂` in `xs`. -/
theorem PLVal.setSlice_setSlice {xs u w u' xs' : List Cell} {off₁ sz₁ off₂ : Nat}
    (hget : PLVal.getSlice xs off₁ sz₁ = some u)
    (hset₁ : PLVal.setSlice u off₂ w = some u')
    (hset₂ : PLVal.setSlice xs off₁ u' = some xs') :
    PLVal.setSlice xs (off₁ + off₂) w = some xs' := by
  induction off₁ generalizing xs xs' with
  | zero =>
    simp only [Nat.zero_add]
    exact PLVal.setSlice_replacePrefix_of_takeExact hget hset₁ hset₂
  | succ off₁ ih =>
    cases xs with
    | nil => cases hget
    | cons x xss =>
      simp only [PLVal.setSlice, Option.map_eq_some_iff] at hset₂
      obtain ⟨xss', hset₂', rfl⟩ := hset₂
      rw [Nat.succ_add]
      simp [PLVal.setSlice, ih hget hset₂']

/-- `PLVal.le` is preserved under `.left` sum construction with `.bot` padding. -/
theorem PLVal.le_sumLeft {v₁ v₂ : PLVal} (hle : PLVal.le v₁ v₂) (sz : Nat) :
    PLVal.le (.false :: (v₁ ++ sumPad v₁ sz)) (.false :: (v₂ ++ sumPad v₂ sz)) := by
  have hpad : sumPad v₁ sz = sumPad v₂ sz := by simp [sumPad, hle.length_eq]
  rw [hpad]; exact .cons (.refl _) (hle.append (.refl _))

/-- `PLVal.le` is preserved under `.right` sum construction with `.bot` padding. -/
theorem PLVal.le_sumRight {v₁ v₂ : PLVal} (hle : PLVal.le v₁ v₂) (sz : Nat) :
    PLVal.le (.true :: (v₁ ++ sumPad v₁ sz)) (.true :: (v₂ ++ sumPad v₂ sz)) := by
  have hpad : sumPad v₁ sz = sumPad v₂ sz := by simp [sumPad, hle.length_eq]
  rw [hpad]; exact .cons (.refl _) (hle.append (.refl _))

/-- Evaluating an operand in `PL` under state refinement `Ω₁ ≤ Ω₂` produces a refined value `v₁ ≤ v₂`. -/
theorem EvalOp.of_le {Ω₁ Ω₂ Ω₂' : PL.State} {op : PL.Operand} {v₂ : PLVal}
    (hle : Ω₁.le Ω₂) (heval : PL.EvalOp Ω₂ op v₂ Ω₂') :
    ∃ v₁, PL.EvalOp Ω₁ op v₁ Ω₁ ∧ PLVal.le v₁ v₂ := by
  induction heval with
  | copy hread =>
    obtain ⟨v₁, hread₁, hv⟩ := ReadPlace.of_le hle hread
    exact ⟨v₁, .copy hread₁, hv⟩
  | const l => exact ⟨[.lit l], .const l, .refl _⟩
  | sumLeft _ ih =>
    obtain ⟨v₁, heval₁, hv⟩ := ih hle
    exact ⟨_, .sumLeft heval₁, PLVal.le_sumLeft hv _⟩
  | sumRight _ ih =>
    obtain ⟨v₁, heval₁, hv⟩ := ih hle
    exact ⟨_, .sumRight heval₁, PLVal.le_sumRight hv _⟩
  | pair heval₀ _ ih₀ ih₁ =>
    cases heval₀.state_eq
    obtain ⟨v₁₀, heval₁₀, hv₀⟩ := ih₀ hle
    obtain ⟨v₁₁, heval₁₁, hv₁⟩ := ih₁ hle
    exact ⟨v₁₀ ++ v₁₁, .pair heval₁₀ heval₁₁, hv₀.append hv₁⟩

/-- Evaluating an rvalue in `PL` under state refinement `Ω₁ ≤ Ω₂` produces a refined value `v₁ ≤ v₂`. -/
theorem EvalRval.of_le {Ω₁ Ω₂ Ω₂' : PL.State} {rv : PL.Rval} {v₂ : PLVal}
    (hle : Ω₁.le Ω₂) (heval : PL.EvalRval Ω₂ rv v₂ Ω₂') :
    ∃ v₁, PL.EvalRval Ω₁ rv v₁ Ω₁ ∧ PLVal.le v₁ v₂ := by
  cases heval with
  | op hop =>
    obtain ⟨v₁, hop₁, hv⟩ := EvalOp.of_le hle hop
    exact ⟨v₁, .op hop₁, hv⟩
  | pointer hres =>
    exact ⟨_, .pointer (ResolveAddr.of_le hle hres), .refl _⟩
  | unOpNeg hop | unOpNot hop =>
    obtain ⟨v₁, hop₁, hv⟩ := EvalOp.of_le hle hop
    rw [PLVal.le_singleton_of_ne_bot hv (by nofun)] at hop₁
    exact ⟨_, by first | exact .unOpNeg hop₁ | exact .unOpNot hop₁, .refl _⟩
  | binOpAdd hop₀ hop₁ | binOpSub hop₀ hop₁ | binOpMul hop₀ hop₁
  | binOpLe hop₀ hop₁ | binOpEq hop₀ hop₁ =>
    cases hop₀.state_eq
    obtain ⟨v₁₀, hop₁₀, hv₀⟩ := EvalOp.of_le hle hop₀
    obtain ⟨v₁₁, hop₁₁, hv₁⟩ := EvalOp.of_le hle hop₁
    rw [PLVal.le_singleton_of_ne_bot hv₀ (by nofun)] at hop₁₀
    rw [PLVal.le_singleton_of_ne_bot hv₁ (by nofun)] at hop₁₁
    refine ⟨_, ?_, .refl _⟩
    first | exact .binOpAdd hop₁₀ hop₁₁ | exact .binOpSub hop₁₀ hop₁₁
          | exact .binOpMul hop₁₀ hop₁₁ | exact .binOpLe hop₁₀ hop₁₁
          | exact .binOpEq hop₁₀ hop₁₁

/-- Copying a value in `LLBC`/`HLPL` preserves `concretizeVal`. -/
theorem copyVal_concretizeVal (addrof : LLBC.Loan → Option Addr) {v v' : LLBC.Val}
    (hcopy : LLBC.CopyVal v v') :
    concretizeVal addrof v' = concretizeVal addrof v := by
  induction hcopy <;> simp [concretizeVal, *]

/-- Copying a value in `LLBC`/`HLPL` produces a `ValLocFree` value. -/
theorem copyVal_valLocFree {v v' : LLBC.Val} (hcopy : LLBC.CopyVal v v') :
    ValLocFree v' := by
  induction hcopy with
  | scalar _ | sharedBorrow _ | ptr _ => intro _ _ _; trivial
  | sharedLoan _ ih | loc _ ih => exact ih
  | sumLeft _ ih | sumRight _ ih => intro addrof bi off; exact ih addrof bi (off + 1)
  | pair _ _ ih₀ ih₁ => intro addrof bi off; exact ⟨ih₀ addrof bi off, ih₁ addrof bi (off + _)⟩

/-- A value satisfying `ValLocCompat` at some `(addrof, bi, off)` and `containsLoc = false`
    satisfies `ValLocFree`. -/
theorem ValLocFree.of_compat_of_containsLoc_false
    {addrof : LLBC.Loan → Option Addr} {bi : BlockId} {off : Offset} {v : LLBC.Val}
    (hcompat : ValLocCompat addrof bi off v)
    (hno : v.containsLoc = Bool.false) :
    ValLocFree v := by
  induction v generalizing off with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | ptr _ => intro _ _ _; trivial
  | borrowMut _ _ => exact False.elim hcompat
  | loc _ _ => simp [LLBC.Val.containsLoc] at hno
  | left v _ ih | right v _ ih =>
    simp [LLBC.Val.containsLoc] at hno
    exact fun addrof' bi' off' => ih hcompat hno addrof' bi' (off' + 1)
  | loanShr _ v ih =>
    simp [LLBC.Val.containsLoc] at hno
    exact fun addrof' bi' off' => ih hcompat hno addrof' bi' off'
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [LLBC.Val.containsLoc] at hno
    exact fun addrof' bi' off' => ⟨ih₀ hcompat.1 hno.1 addrof' bi' off', ih₁ hcompat.2 hno.2 addrof' bi' (off' + v₀.sizeof)⟩

@[simp]
theorem concretizeVal_stripLoansAndLocs (addrof : LLBC.Loan → Option Addr) (v : LLBC.Val) :
    concretizeVal addrof v.stripLoansAndLocs = concretizeVal addrof v := by
  induction v with
  | loanShr _ v ih | loc _ v ih => simpa [LLBC.Val.stripLoansAndLocs, concretizeVal] using ih
  | _ => rfl

/-- Updating `addrof` at a loan `ℓ` that does not occur in `v` leaves `concretizeVal` unchanged. -/
theorem concretizeVal_updateAddrof_of_not_containsLoan
    (addrof : LLBC.Loan → Option Addr) {ℓ : LLBC.Loan} (addr : Addr) {v : LLBC.Val}
    (hno : v.containsLoan ℓ = Bool.false) :
    concretizeVal (updateAddrof addrof ℓ addr) v = concretizeVal addrof v := by
  induction v with
  | lit _ | bot _ | loanMut _ _ => rfl
  | left v _ ih | right v _ ih =>
    simp only [LLBC.Val.containsLoan] at hno
    simp [concretizeVal, ih hno]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [LLBC.Val.containsLoan, Bool.or_eq_false_iff] at hno
    simp [concretizeVal, ih₀ hno.1, ih₁ hno.2]
  | loanShr _ v ih | loc _ v ih =>
    simp only [LLBC.Val.containsLoan, Bool.or_eq_false_iff] at hno
    exact ih hno.2
  | borrowMut ℓ' _ =>
    simp [LLBC.Val.containsLoan] at hno
    simp [concretizeVal, updateAddrof, Ne.symm hno.1]
  | borrowShr ℓ' | borrowRes ℓ' | ptr ℓ' =>
    simp [LLBC.Val.containsLoan] at hno
    simp [concretizeVal, updateAddrof, Ne.symm hno]

/-- Updating `addrof` at a loan `ℓ` that does not occur in `v` preserves `ValLocCompat`. -/
theorem ValLocCompat.updateAddrof_of_not_containsLoan
    {addrof : LLBC.Loan → Option Addr} {ℓ : LLBC.Loan} {addr : Addr}
    {bi : BlockId} {off : Offset} {v : LLBC.Val}
    (hcompat : ValLocCompat addrof bi off v)
    (hno : v.containsLoan ℓ = Bool.false) :
    ValLocCompat (updateAddrof addrof ℓ addr) bi off v := by
  induction v generalizing off with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | ptr _ => trivial
  | borrowMut _ _ => exact False.elim hcompat
  | left v _ ih | right v _ ih =>
    simp only [LLBC.Val.containsLoan] at hno; exact ih hcompat hno
  | loanShr _ v ih =>
    simp only [LLBC.Val.containsLoan, Bool.or_eq_false_iff] at hno; exact ih hcompat hno.2
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [LLBC.Val.containsLoan, Bool.or_eq_false_iff] at hno
    exact ⟨ih₀ hcompat.1 hno.1, ih₁ hcompat.2 hno.2⟩
  | loc ℓ' v ih =>
    simp [LLBC.Val.containsLoan] at hno
    exact ⟨by simp [updateAddrof, Ne.symm hno.1, hcompat.1], ih hcompat.2 hno.2⟩

/-- Looking up a hole `h` in a root value satisfying `ValLocCompat` yields a subvalue
    satisfying `ValLocCompat` at `holeToOffset Ω h`. -/
theorem ValLocCompat.of_lookup
    {addrof : LLBC.Loan → Option Addr} {bi : BlockId} {Ω : LLBC.State}
    {h : LLBC.Hole} {v_root v : LLBC.Val}
    (hroot : Ω h.base = some v_root)
    (hcompat : ValLocCompat addrof bi 0 v_root)
    (hlook : Ω.lookup h = some v) :
    ValLocCompat addrof bi (holeToOffset Ω h) v := by
  induction h generalizing v with
  | id i =>
    simp only [LLBC.Hole.base] at hroot
    simp only [LLBC.State.lookup, hroot, Option.some.injEq] at hlook
    exact hlook ▸ hcompat
  | step h₀ δ ih =>
    have hroot₀ : Ω h₀.base = some v_root := hroot
    cases δ <;> simp only [LLBC.State.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals rename_i hprev; cases hlook
    · exact (ih hroot₀ hprev).1
    · simpa [holeToOffset, hprev] using (ih hroot₀ hprev).2
    · exact ih hroot₀ hprev
    · exact ih hroot₀ hprev
    · exact False.elim (ih hroot₀ hprev)
    · simpa [holeToOffset, ValLocCompat] using ih hroot₀ hprev
    · simpa [holeToOffset, ValLocCompat] using (ih hroot₀ hprev).2

/-- Looking up a hole `h` in `Ω` corresponds to `getSlice (holeToOffset Ω h) v.sizeof`
    on the concretized root value. -/
theorem concretizeVal_getSlice_of_lookup
    (addrof : LLBC.Loan → Option Addr) {bi : BlockId} {Ω : LLBC.State} {h : LLBC.Hole} {v_root v : LLBC.Val}
    (hroot : Ω h.base = some v_root)
    (hcompat : ValLocCompat addrof bi 0 v_root)
    (hlook : Ω.lookup h = some v) :
    PLVal.getSlice (concretizeVal addrof v_root) (holeToOffset Ω h) v.sizeof =
      some (concretizeVal addrof v) := by
  induction h generalizing v with
  | id i =>
    simp only [LLBC.Hole.base] at hroot
    simp only [LLBC.State.lookup, hroot, Option.some.injEq] at hlook
    cases hlook
    rw [← concretizeVal_length addrof v_root]
    exact PLVal.getSlice_zero_self _
  | step h₀ δ ih =>
    have hroot₀ : Ω h₀.base = some v_root := hroot
    cases δ <;> simp only [LLBC.State.lookup] at hlook <;> split at hlook <;> try contradiction
    · rename_i v₀ v₁ hprev; cases hlook
      have hsub : PLVal.getSlice (concretizeVal addrof v ++ concretizeVal addrof v₁) 0 v.sizeof =
          some (concretizeVal addrof v) := by
        rw [PLVal.getSlice_append_left (by simp), ← concretizeVal_length addrof v]
        exact PLVal.getSlice_zero_self _
      simpa [holeToOffset] using PLVal.getSlice_getSlice (ih hroot₀ hprev) hsub
    · rename_i v₀ v₁ hprev; cases hlook
      have hsub : PLVal.getSlice (concretizeVal addrof v₀ ++ concretizeVal addrof v) v₀.sizeof v.sizeof =
          some (concretizeVal addrof v) := by
        rw [← concretizeVal_length addrof v₀, ← Nat.add_zero (concretizeVal addrof v₀).length,
          PLVal.getSlice_append_right, ← concretizeVal_length addrof v]
        exact PLVal.getSlice_zero_self _
      simpa [holeToOffset, hprev] using PLVal.getSlice_getSlice (ih hroot₀ hprev) hsub
    · rename_i v₀ τ₁ hprev; cases hlook
      have hsub : PLVal.getSlice (concretizeVal addrof (.left v τ₁)) 1 v.sizeof =
          some (concretizeVal addrof v) := by
        simp only [concretizeVal, PLVal.getSlice_cons_succ]
        rw [PLVal.getSlice_append_left (by simp), ← concretizeVal_length addrof v]
        exact PLVal.getSlice_zero_self _
      simpa [holeToOffset] using PLVal.getSlice_getSlice (ih hroot₀ hprev) hsub
    · rename_i v₁ τ₀ hprev; cases hlook
      have hsub : PLVal.getSlice (concretizeVal addrof (.right v τ₀)) 1 v.sizeof =
          some (concretizeVal addrof v) := by
        simp only [concretizeVal, PLVal.getSlice_cons_succ]
        rw [PLVal.getSlice_append_left (by simp), ← concretizeVal_length addrof v]
        exact PLVal.getSlice_zero_self _
      simpa [holeToOffset] using PLVal.getSlice_getSlice (ih hroot₀ hprev) hsub
    · rename_i hprev; exact False.elim (ValLocCompat.of_lookup hroot₀ hcompat hprev)
    · rename_i hprev; cases hlook; simpa [holeToOffset, concretizeVal, LLBC.Val.sizeof] using ih hroot₀ hprev
    · rename_i hprev; cases hlook; simpa [holeToOffset, concretizeVal, LLBC.Val.sizeof] using ih hroot₀ hprev

/-- Updating a hole `h` with a value `w` of the same cell size `w.sizeof = v.sizeof`
    that satisfies `ValLocCompat` at `holeToOffset Ω h` preserves `ValLocCompat` at the root. -/
theorem ValLocCompat.of_update
    {addrof : LLBC.Loan → Option Addr} {bi : BlockId} {Ω Ω' : LLBC.State}
    {h : LLBC.Hole} {v_root v w v'_root : LLBC.Val}
    (hroot : Ω h.base = some v_root)
    (hcompat : ValLocCompat addrof bi 0 v_root)
    (hlook : Ω.lookup h = some v)
    (hupd : Ω.update h w = some Ω')
    (hsize : w.sizeof = v.sizeof)
    (hw : ValLocCompat addrof bi (holeToOffset Ω h) w)
    (hroot' : Ω' h.base = some v'_root) :
    ValLocCompat addrof bi 0 v'_root := by
  induction h generalizing v w Ω' v'_root with
  | id i =>
    simp only [LLBC.State.update, Option.some.injEq] at hupd; subst hupd
    simp only [LLBC.Hole.base, LLBC.State.set_self, Option.some.injEq] at hroot'
    exact hroot' ▸ hw
  | step h₀ δ ih =>
    have hroot₀ : Ω h₀.base = some v_root := hroot
    cases δ <;> simp only [LLBC.State.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals
      rename_i hprev; cases hlook
      simp only [LLBC.State.update, hprev] at hupd
      have hprev_compat := ValLocCompat.of_lookup hroot₀ hcompat hprev
    · exact ih hroot₀ hprev hupd (by simp [LLBC.Val.sizeof, hsize]) ⟨hw, hsize ▸ hprev_compat.2⟩ hroot'
    · simp only [holeToOffset, hprev] at hw
      exact ih hroot₀ hprev hupd (by simp [LLBC.Val.sizeof, hsize]) ⟨hprev_compat.1, hw⟩ hroot'
    · exact ih hroot₀ hprev hupd (by simp [LLBC.Val.sizeof, hsize]) hw hroot'
    · exact ih hroot₀ hprev hupd (by simp [LLBC.Val.sizeof, hsize]) hw hroot'
    · exact False.elim hprev_compat
    · exact ih hroot₀ hprev hupd (by simp [LLBC.Val.sizeof, hsize]) hw hroot'
    · exact ih hroot₀ hprev hupd (by simp [LLBC.Val.sizeof, hsize]) ⟨hprev_compat.1, hw⟩ hroot'

/-- If the root value of `h` has `containsLoc = false`, any subvalue looked up at `h` has `containsLoc = false`. -/
theorem lookup_containsLoc_false_of_root
    {Ω : LLBC.State} {h : LLBC.Hole} {v_root v : LLBC.Val}
    (hroot : Ω h.base = some v_root)
    (hnoLoc : v_root.containsLoc = Bool.false)
    (hlook : Ω.lookup h = some v) :
    v.containsLoc = Bool.false := by
  induction h generalizing v with
  | id i =>
    simp only [LLBC.Hole.base] at hroot
    simp only [LLBC.State.lookup, hroot, Option.some.injEq] at hlook
    exact hlook ▸ hnoLoc
  | step h₀ δ ih =>
    have hroot₀ : Ω h₀.base = some v_root := hroot
    cases δ <;> simp only [LLBC.State.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals
      rename_i hprev; cases hlook
      have hp := ih hroot₀ hprev
      simp [LLBC.Val.containsLoc] at hp
    · exact hp.1
    · exact hp.2
    all_goals exact hp

/-- Updating a hole `h` in a location-free root value with a location-free value `w` keeps the root location-free. -/
theorem update_containsLoc_false_of_root
    {Ω Ω' : LLBC.State} {h : LLBC.Hole} {v_root w v'_root : LLBC.Val}
    (hroot : Ω h.base = some v_root)
    (hnoLoc : v_root.containsLoc = Bool.false)
    (hw : w.containsLoc = Bool.false)
    (hupd : Ω.update h w = some Ω')
    (hroot' : Ω' h.base = some v'_root) :
    v'_root.containsLoc = Bool.false := by
  induction h generalizing w Ω' v'_root with
  | id i =>
    simp only [LLBC.State.update, Option.some.injEq] at hupd; subst hupd
    simp only [LLBC.Hole.base, LLBC.State.set_self, Option.some.injEq] at hroot'
    exact hroot' ▸ hw
  | step h₀ δ ih =>
    have hroot₀ : Ω h₀.base = some v_root := hroot
    cases δ <;> simp only [LLBC.State.update] at hupd <;> split at hupd <;> try contradiction
    all_goals
      rename_i hprev
      have hp := lookup_containsLoc_false_of_root hroot₀ hnoLoc hprev
      simp [LLBC.Val.containsLoc] at hp
    · exact ih hroot₀ (by simp [LLBC.Val.containsLoc, hw, hp.2]) hupd hroot'
    · exact ih hroot₀ (by simp [LLBC.Val.containsLoc, hp.1, hw]) hupd hroot'
    all_goals exact ih hroot₀ (by simp [LLBC.Val.containsLoc, hw]) hupd hroot'

/-- In a `Compatible` state, any hole `h_loc` holding `loc ℓ v` must be rooted at a named variable `sv`
    with `blockof sv = some bi` and `addrof ℓ = some ⟨bi, holeToOffset Ω h_loc⟩`. -/
theorem Compatible.hole_of_lookup_loc
    {blockof : ScopedVar → Option BlockId} {addrof : LLBC.Loan → Option Addr} {Ω : LLBC.State}
    (hcompat : Compatible blockof addrof Ω)
    {h_loc : LLBC.Hole} {ℓ : LLBC.Loan} {v : LLBC.Val}
    (hlook : Ω.lookup h_loc = some (.loc ℓ v)) :
    ∃ sv bi, h_loc.base = .scoped sv ∧ blockof sv = some bi ∧ addrof ℓ = some ⟨bi, holeToOffset Ω h_loc⟩ := by
  obtain ⟨v_root, hroot⟩ := LLBC.State.lookup_base_isSome hlook
  cases hbase : h_loc.base with
  | unnamed u =>
    have hnoLoc := hcompat.unnamed_noLoc u v_root (hbase ▸ hroot)
    have hcon := lookup_containsLoc_false_of_root hroot hnoLoc hlook
    simp [LLBC.Val.containsLoc] at hcon
  | «scoped» sv =>
    have hroot_sv : Ω (.scoped sv) = some v_root := hbase ▸ hroot
    obtain ⟨bi, hbi⟩ := Option.isSome_iff_exists.mp ((hcompat.dom_iff sv).mpr (by simp [hroot_sv]))
    have hloc_compat := ValLocCompat.of_lookup hroot (hcompat.loc_compat sv bi v_root hbi hroot_sv) hlook
    exact ⟨sv, bi, rfl, hbi, hloc_compat.1⟩

/-- Updating a hole `h` in `Ω` with a value `w` such that `PLVal.le (concretizeVal addrof v) (concretizeVal addrof w)`
    produces a root value whose concretization is ≥ the original root's concretization. -/
theorem update_concretizeVal_le
    (addrof : LLBC.Loan → Option Addr) {bi : BlockId} {Ω Ω' : LLBC.State}
    {h : LLBC.Hole} {v_root v w v'_root : LLBC.Val}
    (hroot : Ω h.base = some v_root)
    (hcompat : ValLocCompat addrof bi 0 v_root)
    (hlook : Ω.lookup h = some v)
    (hupd : Ω.update h w = some Ω')
    (hroot' : Ω' h.base = some v'_root)
    (hle : PLVal.le (concretizeVal addrof v) (concretizeVal addrof w)) :
    PLVal.le (concretizeVal addrof v_root) (concretizeVal addrof v'_root) := by
  induction h generalizing v w Ω' v'_root with
  | id i =>
    simp only [LLBC.Hole.base] at hroot hroot'
    simp only [LLBC.State.lookup, hroot, Option.some.injEq] at hlook
    simp only [LLBC.State.update, Option.some.injEq] at hupd; subst hupd
    simp only [LLBC.State.set_self, Option.some.injEq] at hroot'
    cases hlook; cases hroot'; exact hle
  | step h₀ δ ih =>
    have hroot₀ : Ω h₀.base = some v_root := hroot
    cases δ <;> simp only [LLBC.State.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals
      rename_i hprev; cases hlook
      simp only [LLBC.State.update, hprev] at hupd
    · exact ih hroot₀ hprev hupd hroot' (hle.append (.refl _))
    · exact ih hroot₀ hprev hupd hroot' ((PLVal.le.refl _).append hle)
    · exact ih hroot₀ hprev hupd hroot' (PLVal.le_sumLeft hle _)
    · exact ih hroot₀ hprev hupd hroot' (PLVal.le_sumRight hle _)
    · exact False.elim (ValLocCompat.of_lookup hroot₀ hcompat hprev)
    · exact ih hroot₀ hprev hupd hroot' hle
    · exact ih hroot₀ hprev hupd hroot' hle

/-- Updating a hole `h` in `Ω` with a value `w` of the same cell size `w.sizeof = v.sizeof`
    corresponds on `concretizeVal addrof v_root` to `setSlice (holeToOffset Ω h) (concretizeVal addrof w)`. -/
theorem concretizeVal_setSlice_of_update
    (addrof : LLBC.Loan → Option Addr) {bi : BlockId} {Ω Ω' : LLBC.State}
    {h : LLBC.Hole} {v_root v w v'_root : LLBC.Val}
    (hroot : Ω h.base = some v_root)
    (hcompat : ValLocCompat addrof bi 0 v_root)
    (hlook : Ω.lookup h = some v)
    (hupd : Ω.update h w = some Ω')
    (hroot' : Ω' h.base = some v'_root)
    (hsize : w.sizeof = v.sizeof) :
    PLVal.setSlice (concretizeVal addrof v_root) (holeToOffset Ω h) (concretizeVal addrof w) =
      some (concretizeVal addrof v'_root) := by
  induction h generalizing v w Ω' v'_root with
  | id i =>
    simp only [LLBC.Hole.base] at hroot hroot'
    simp only [LLBC.State.lookup, hroot, Option.some.injEq] at hlook
    simp only [LLBC.State.update, Option.some.injEq] at hupd; subst hupd
    simp only [LLBC.State.set_self, Option.some.injEq] at hroot'
    cases hlook; cases hroot'
    exact PLVal.setSlice_zero_self _ _ (by simp [hsize])
  | step h₀ δ ih =>
    have hroot₀ : Ω h₀.base = some v_root := hroot
    cases δ <;> simp only [LLBC.State.lookup] at hlook <;> split at hlook <;> try contradiction
    · rename_i v₀ v₁ hprev; cases hlook
      simp only [LLBC.State.update, hprev] at hupd
      have hget₀ := concretizeVal_getSlice_of_lookup addrof hroot₀ hcompat hprev
      have hset₂ := ih hroot₀ hprev hupd hroot' (by simp [LLBC.Val.sizeof, hsize])
      have hset₁ : PLVal.setSlice (concretizeVal addrof v ++ concretizeVal addrof v₁) 0 (concretizeVal addrof w) =
          some (concretizeVal addrof w ++ concretizeVal addrof v₁) := by
        rw [PLVal.setSlice_append_left (by simp [hsize]), PLVal.setSlice_zero_self _ _ (by simp [hsize])]; rfl
      simpa [holeToOffset] using PLVal.setSlice_setSlice hget₀ hset₁ hset₂
    · rename_i v₀ v₁ hprev; cases hlook
      simp only [LLBC.State.update, hprev] at hupd
      have hget₀ := concretizeVal_getSlice_of_lookup addrof hroot₀ hcompat hprev
      have hset₂ := ih hroot₀ hprev hupd hroot' (by simp [LLBC.Val.sizeof, hsize])
      have hset₁ : PLVal.setSlice (concretizeVal addrof v₀ ++ concretizeVal addrof v) v₀.sizeof (concretizeVal addrof w) =
          some (concretizeVal addrof v₀ ++ concretizeVal addrof w) := by
        rw [← concretizeVal_length addrof v₀, ← Nat.add_zero (concretizeVal addrof v₀).length,
          PLVal.setSlice_append_right, PLVal.setSlice_zero_self _ _ (by simp [hsize])]; rfl
      simpa [holeToOffset, hprev] using PLVal.setSlice_setSlice hget₀ hset₁ hset₂
    · rename_i v₀ τ₁ hprev; cases hlook
      simp only [LLBC.State.update, hprev] at hupd
      have hget₀ := concretizeVal_getSlice_of_lookup addrof hroot₀ hcompat hprev
      have hset₂ := ih hroot₀ hprev hupd hroot' (by simp [LLBC.Val.sizeof, hsize])
      have hset₁ : PLVal.setSlice (concretizeVal addrof (.left v τ₁)) 1 (concretizeVal addrof w) =
          some (concretizeVal addrof (.left w τ₁)) := by
        have hpad : sumPad (concretizeVal addrof w) τ₁.sizeof = sumPad (concretizeVal addrof v) τ₁.sizeof := by
          simp [sumPad, hsize]
        simp only [concretizeVal, PLVal.setSlice_cons_succ, hpad]
        rw [PLVal.setSlice_append_left (by simp [hsize]), PLVal.setSlice_zero_self _ _ (by simp [hsize])]; rfl
      simpa [holeToOffset] using PLVal.setSlice_setSlice hget₀ hset₁ hset₂
    · rename_i v₁ τ₀ hprev; cases hlook
      simp only [LLBC.State.update, hprev] at hupd
      have hget₀ := concretizeVal_getSlice_of_lookup addrof hroot₀ hcompat hprev
      have hset₂ := ih hroot₀ hprev hupd hroot' (by simp [LLBC.Val.sizeof, hsize])
      have hset₁ : PLVal.setSlice (concretizeVal addrof (.right v τ₀)) 1 (concretizeVal addrof w) =
          some (concretizeVal addrof (.right w τ₀)) := by
        have hpad : sumPad (concretizeVal addrof w) τ₀.sizeof = sumPad (concretizeVal addrof v) τ₀.sizeof := by
          simp [sumPad, hsize]
        simp only [concretizeVal, PLVal.setSlice_cons_succ, hpad]
        rw [PLVal.setSlice_append_left (by simp [hsize]), PLVal.setSlice_zero_self _ _ (by simp [hsize])]; rfl
      simpa [holeToOffset] using PLVal.setSlice_setSlice hget₀ hset₁ hset₂
    · rename_i hprev; exact False.elim (ValLocCompat.of_lookup hroot₀ hcompat hprev)
    · rename_i hprev; cases hlook; simp only [LLBC.State.update, hprev] at hupd
      simpa [holeToOffset, concretizeVal] using ih hroot₀ hprev hupd hroot' (by simp [LLBC.Val.sizeof, hsize])
    · rename_i hprev; cases hlook; simp only [LLBC.State.update, hprev] at hupd
      simpa [holeToOffset, concretizeVal] using ih hroot₀ hprev hupd hroot' (by simp [LLBC.Val.sizeof, hsize])

/-- Simultaneous slice update lemma: if `v_pl ≤ concretizeVal addrof v_root` and `w_pl ≤ concretizeVal addrof w`,
    and `Ω.update h w = some Ω'` with `w.sizeof = v.sizeof`, then `PLVal.setSlice v_pl (holeToOffset Ω h) w_pl`
    succeeds and is `≤` the concretized updated root. -/
theorem setSlice_concretizeVal_le_of_update
    (addrof : LLBC.Loan → Option Addr) {bi : BlockId} {Ω Ω' : LLBC.State}
    {h : LLBC.Hole} {v_root v w v'_root : LLBC.Val} {v_pl w_pl : PLVal}
    (hroot : Ω h.base = some v_root)
    (hcompat : ValLocCompat addrof bi 0 v_root)
    (hlook : Ω.lookup h = some v)
    (hupd : Ω.update h w = some Ω')
    (hroot' : Ω' h.base = some v'_root)
    (hroot_le : PLVal.le v_pl (concretizeVal addrof v_root))
    (hw_le : PLVal.le w_pl (concretizeVal addrof w))
    (hsize : w.sizeof = v.sizeof) :
    ∃ v'_pl, PLVal.setSlice v_pl (holeToOffset Ω h) w_pl = some v'_pl ∧
      PLVal.le v'_pl (concretizeVal addrof v'_root) :=
  PLVal.le_setSlice hroot_le hw_le
    (concretizeVal_setSlice_of_update addrof hroot hcompat hlook hupd hroot' hsize)

/-- General in-place `HLPL` update preservation lemma:
    when `Ω.update h w = some Ω'` with `w.sizeof = v.sizeof`,
    `PLVal.le (concretizeVal addrof v) (concretizeVal addrof w)`, and `ValLocCompat` holds at `h`,
    `Compatible` and `StateConcretizesLe` are preserved with the **same** `Ω_pl`, `blockof`, and `addrof`. -/
theorem inplace_update_preserves_compat_and_conc
    {blockof : ScopedVar → Option BlockId} {addrof : LLBC.Loan → Option Addr}
    {Ω_pl : PL.State} {Ω Ω' : LLBC.State} {h : LLBC.Hole} {v w : LLBC.Val}
    (hcompat : Compatible blockof addrof Ω)
    (hconc : StateConcretizesLe blockof addrof Ω_pl Ω)
    (hlook : Ω.lookup h = some v)
    (hupd : Ω.update h w = some Ω')
    (hsize : w.sizeof = v.sizeof)
    (hle : PLVal.le (concretizeVal addrof v) (concretizeVal addrof w))
    (hw_compat : ∀ sv bi v_root, h.base = .scoped sv → blockof sv = some bi → Ω (.scoped sv) = some v_root →
      ValLocCompat addrof bi (holeToOffset Ω h) w)
    (hw_unnamed : ∀ u v_root, h.base = .unnamed u → Ω (.unnamed u) = some v_root →
      w.containsLoc = Bool.false) :
    Compatible blockof addrof Ω' ∧ StateConcretizesLe blockof addrof Ω_pl Ω' := by
  have hdom_eq : ∀ id, (Ω' id).isSome ↔ (Ω id).isSome := by
    intro id
    have hnone := LLBC.State.update_eq_none_iff hlook hupd id
    cases h₁ : Ω' id <;> cases h₂ : Ω id <;> simp_all
  refine ⟨⟨?_, hcompat.blockof_inj, ?_, ?_⟩, ⟨hconc.env_eq, hconc.mem_dom, ?_⟩⟩
  · intro sv
    exact (hcompat.dom_iff sv).trans (hdom_eq (.scoped sv)).symm
  · intro sv bi v'_root hbi hroot'
    by_cases heq : LLBC.Ident.scoped sv = h.base
    · obtain ⟨v_root, hroot⟩ := LLBC.State.lookup_base_isSome hlook
      have hroot_sv : Ω (.scoped sv) = some v_root := by rwa [heq]
      have hcompat_root := hcompat.loc_compat sv bi v_root hbi hroot_sv
      have hw_c := hw_compat sv bi v_root heq.symm hbi hroot_sv
      exact ValLocCompat.of_update hroot hcompat_root hlook hupd hsize hw_c (by rwa [← heq])
    · rw [LLBC.State.update_apply_ne_base hupd heq] at hroot'
      exact hcompat.loc_compat sv bi v'_root hbi hroot'
  · intro u v'_root hroot'
    by_cases heq : LLBC.Ident.unnamed u = h.base
    · obtain ⟨v_root, hroot⟩ := LLBC.State.lookup_base_isSome hlook
      have hroot_u : Ω (.unnamed u) = some v_root := by rwa [heq]
      have hnoLoc_root := hcompat.unnamed_noLoc u v_root hroot_u
      have hw_noLoc := hw_unnamed u v_root heq.symm hroot_u
      exact update_containsLoc_false_of_root hroot hnoLoc_root hw_noLoc hupd (by rwa [← heq])
    · rw [LLBC.State.update_apply_ne_base hupd heq] at hroot'
      exact hcompat.unnamed_noLoc u v'_root hroot'
  · intro sv bi v'_root hbi hroot'
    by_cases heq : LLBC.Ident.scoped sv = h.base
    · obtain ⟨v_root, hroot⟩ := LLBC.State.lookup_base_isSome hlook
      have hroot_sv : Ω (.scoped sv) = some v_root := by rwa [heq]
      have hcompat_root := hcompat.loc_compat sv bi v_root hbi hroot_sv
      obtain ⟨v_pl, hmem, hle_root⟩ := hconc.mem_le sv bi v_root hbi hroot_sv
      have hle_upd := update_concretizeVal_le addrof hroot hcompat_root hlook hupd (by rwa [← heq]) hle
      exact ⟨v_pl, hmem, hle_root.trans hle_upd⟩
    · rw [LLBC.State.update_apply_ne_base hupd heq] at hroot'
      exact hconc.mem_le sv bi v'_root hbi hroot'

/-!
================================================================================
## Section 4: Lemma B.7 (`Reorg-Preserves-PL-HLPL-Rel`)
================================================================================
-/

/-- Reorganization in `HLPL` preserves `Compatible` and `StateConcretizesLe` with the **same**
    `Ω_pl`, `blockof`, and `addrof`. -/
theorem reorg_preserves_compat_and_conc
    {blockof : ScopedVar → Option BlockId} {addrof : LLBC.Loan → Option Addr}
    {Ω_pl : PL.State} {Ω Ω' : LLBC.State}
    (hcompat : Compatible blockof addrof Ω)
    (hconc : StateConcretizesLe blockof addrof Ω_pl Ω)
    (hreorg : LLBC.Reorg .hlpl Ω Ω') :
    Compatible blockof addrof Ω' ∧ StateConcretizesLe blockof addrof Ω_pl Ω' := by
  induction hreorg with
  | endMutBorrow hm | endSharedReservedBorrow hm | endSharedLoan hm
  | activateReserved hm | sharedLoanToLoc hm =>
    simp at hm
  | endPointer _ hlook hupd =>
    exact inplace_update_preserves_compat_and_conc hcompat hconc hlook hupd
      rfl
      (PLVal.le_replicate_bot rfl)
      (fun _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ => rfl)
  | endLoc _ hlook _ _ hupd =>
    exact inplace_update_preserves_compat_and_conc hcompat hconc hlook hupd
      rfl
      (.refl _)
      (fun sv bi v_root hbase hbi hroot_sv => by
        have hroot_compat := hcompat.loc_compat sv bi v_root hbi hroot_sv
        have hloc_compat := ValLocCompat.of_lookup (by rw [hbase]; exact hroot_sv) hroot_compat hlook
        exact hloc_compat.2)
      (fun u v_root hbase hroot_u => by
        have hnoLoc := hcompat.unnamed_noLoc u v_root hroot_u
        have hcon := lookup_containsLoc_false_of_root (by rw [hbase]; exact hroot_u) hnoLoc hlook
        simp [LLBC.Val.containsLoc] at hcon)
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨hc₁, hs₁⟩ := ih₁ hcompat hconc
    exact ih₂ hc₁ hs₁
  | none _ =>
    exact ⟨hcompat, hconc⟩

/-- **Lemma B.7 (`Reorg-Preserves-PL-HLPL-Rel`)**:
    For all `Ω_pl` and `Ω_hlpl`, if `PLHLPLRel Ω_pl Ω_hlpl` and `Ω_hlpl ↪_hlpl Ω'_hlpl`,
    then `PLHLPLRel Ω_pl Ω'_hlpl`. -/
theorem reorg_preserves_pl_hlpl_rel {Ω_pl : PL.State} {Ω_hlpl Ω'_hlpl : LLBC.State}
    (hrel : PLHLPLRel Ω_pl Ω_hlpl)
    (hreorg : LLBC.Reorg .hlpl Ω_hlpl Ω'_hlpl) :
    PLHLPLRel Ω_pl Ω'_hlpl := by
  obtain ⟨blockof, addrof, hcompat, hconc⟩ := hrel
  obtain ⟨hcompat', hconc'⟩ := reorg_preserves_compat_and_conc hcompat hconc hreorg
  exact ⟨blockof, addrof, hcompat', hconc'⟩

/-!
================================================================================
## Section 5: Lemma B.4 (`HLPL-PL-Read`)
================================================================================
-/

private theorem hlpl_pl_resolve_derefPtr
    {blockof : ScopedVar → Option BlockId} {addrof : LLBC.Loan → Option Addr}
    {Ω_pl : PL.State} {Ω_hlpl : LLBC.State}
    (hcompat : Compatible blockof addrof Ω_hlpl)
    (hconc : StateConcretizesLe blockof addrof Ω_pl Ω_hlpl)
    {p₀ : LLBC.Place} {h₀ h_loc : LLBC.Hole} {ℓ : LLBC.Loan} {v : LLBC.Val}
    (hlook : Ω_hlpl.lookup h₀ = some (.ptr ℓ))
    (hloc : Ω_hlpl.lookup h_loc = some (.loc ℓ v))
    {sv : ScopedVar} {bi : BlockId}
    (hbase : h₀.base = .scoped sv) (hbi : blockof sv = some bi)
    (hres_pl : PL.ResolveAddr Ω_pl (compilePlace p₀) ⟨bi, holeToOffset Ω_hlpl h₀⟩) :
    ∃ sv_loc bi_loc, h_loc.base = .scoped sv_loc ∧ blockof sv_loc = some bi_loc ∧
      PL.ResolveAddr Ω_pl (compilePlace (.deref p₀)) ⟨bi_loc, holeToOffset Ω_hlpl h_loc⟩ := by
  obtain ⟨v_root, hroot⟩ := LLBC.State.lookup_base_isSome hlook
  have hroot_sv : Ω_hlpl (.scoped sv) = some v_root := hbase ▸ hroot
  obtain ⟨v_pl, hmem_pl, hle_root⟩ := hconc.mem_le sv bi v_root hbi hroot_sv
  have hget_conc := concretizeVal_getSlice_of_lookup addrof hroot (hcompat.loc_compat sv bi v_root hbi hroot_sv) hlook
  obtain ⟨u_pl, hget_pl, hu_le⟩ := PLVal.le_getSlice hle_root hget_conc
  obtain ⟨sv_loc, bi_loc, hbase_loc, hbi_loc, haddr_ℓ⟩ := hcompat.hole_of_lookup_loc hloc
  simp only [concretizeVal, haddr_ℓ, Option.getD] at hu_le
  rw [PLVal.le_singleton_of_ne_bot hu_le (by nofun)] at hget_pl
  have hread : Ω_pl.readSlice ⟨bi, holeToOffset Ω_hlpl h₀⟩ 1 =
      some [.ptr ⟨bi_loc, holeToOffset Ω_hlpl h_loc⟩] := by
    simpa [State.readSlice, hmem_pl, LLBC.Val.sizeof] using hget_pl
  exact ⟨sv_loc, bi_loc, hbase_loc, hbi_loc, .deref hres_pl hread⟩

/-- Place resolution simulation (`ResolvePlace` / `ResolvePlaceIn` in `HLPL` → `ResolveAddr` in `PL`):
    if `Ω_hlpl ⊢_hlpl p ⇒^k h`, then `h` is rooted at some variable `sv` with `blockof sv = some bi`
    and `⊢ &Ω_pl(compilePlace p) ⇒ ⟨bi, holeToOffset Ω_hlpl h⟩`. -/
theorem hlpl_pl_resolve
    {blockof : ScopedVar → Option BlockId} {addrof : LLBC.Loan → Option Addr}
    {Ω_pl : PL.State} {Ω_hlpl : LLBC.State}
    (hcompat : Compatible blockof addrof Ω_hlpl)
    (hconc : StateConcretizesLe blockof addrof Ω_pl Ω_hlpl)
    {k : LLBC.Cap} {p : LLBC.Place} {h : LLBC.Hole}
    (hres : LLBC.ResolvePlace .hlpl Ω_hlpl k p h) :
    ∃ sv bi, h.base = .scoped sv ∧ blockof sv = some bi ∧
      PL.ResolveAddr Ω_pl (compilePlace p) ⟨bi, holeToOffset Ω_hlpl h⟩ := by
  refine @LLBC.ResolvePlace.rec .hlpl Ω_hlpl
    (fun k p h _ =>
      ∃ sv bi, h.base = .scoped sv ∧ blockof sv = some bi ∧
        PL.ResolveAddr Ω_pl (compilePlace p) ⟨bi, holeToOffset Ω_hlpl h⟩)
    (fun k p h _ =>
      ∃ sv bi, h.base = .scoped sv ∧ blockof sv = some bi ∧
        PL.ResolveAddr Ω_pl (compilePlace p) ⟨bi, holeToOffset Ω_hlpl h⟩)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres
  · intro _ x _ hdom
    obtain ⟨bi, hbi⟩ := Option.isSome_iff_exists.mp ((hcompat.dom_iff ⟨0, x⟩).mpr hdom)
    have henv : Ω_pl.getEnv? x = some bi := (hconc.env_eq ⟨0, x⟩).trans hbi
    exact ⟨⟨0, x⟩, bi, rfl, hbi, .base henv⟩
  · intro _ p₀ h₀ _ _ _ _ ⟨sv, bi, hbase, hbi, hres_pl⟩
    have hproj := PL.ResolveAddr.proj (off := 0) hres_pl
    exact ⟨sv, bi, hbase, hbi, by simpa [compilePlace, compileFieldOffset, holeToOffset, Addr.shift] using hproj⟩
  · intro _ p₀ h₀ _ _ _ hlook hfst ⟨sv, bi, hbase, hbi, hres_pl⟩
    have hproj := PL.ResolveAddr.proj (off := p₀.ty.fstSize) hres_pl
    exact ⟨sv, bi, hbase, hbi, by simpa [compilePlace, compileFieldOffset, holeToOffset, hlook, hfst, Addr.shift] using hproj⟩
  · intro _ p₀ h₀ _ _ _ _ ⟨sv, bi, hbase, hbi, hres_pl⟩
    exact ⟨sv, bi, hbase, hbi, PL.ResolveAddr.proj (off := 1) hres_pl⟩
  · intro _ p₀ h₀ _ _ _ _ ⟨sv, bi, hbase, hbi, hres_pl⟩
    exact ⟨sv, bi, hbase, hbi, PL.ResolveAddr.proj (off := 1) hres_pl⟩
  · intro _ _ _ _ _ hm; simp at hm
  · intro _ _ _ _ _ hm; simp at hm
  · intro _ _ _ _ _ _ _ _ _ hlook hloc ⟨sv, bi, hbase, hbi, hres_pl⟩
    simpa [holeToOffset, LLBC.Hole.base] using hlpl_pl_resolve_derefPtr hcompat hconc hlook hloc hbase hbi hres_pl
  · intro _ _ _ _ _ _ _ _ _ hlook hloc ⟨sv, bi, hbase, hbi, hres_pl⟩
    exact hlpl_pl_resolve_derefPtr hcompat hconc hlook hloc hbase hbi hres_pl
  · intro _ _ _ _ _ hm; simp at hm
  · intro _ _ _ _ ih; exact ih
  · intro _ _ _ _ hm; simp at hm
  · intro _ _ _ _ _ _ _ ⟨sv, bi, hbase, hbi, hres_pl⟩
    exact ⟨sv, bi, hbase, hbi, by simpa [holeToOffset] using hres_pl⟩

/-- **Lemma B.4 (`HLPL-PL-Read`)**:
    If `Compatible blockof addrof Ω_hlpl`, `StateConcretizesLe blockof addrof Ω_pl Ω_hlpl`,
    and `⊢_hlpl Ω_hlpl(p) ⇒^k v`, then there exists `v_pl` such that
    `⊢ Ω_pl(compilePlace p : p.ty.sizeof) ⇒ v_pl` and `PLVal.le v_pl (concretizeVal addrof v)`. -/
theorem hlpl_pl_read
    {blockof : ScopedVar → Option BlockId} {addrof : LLBC.Loan → Option Addr}
    {Ω_pl : PL.State} {Ω_hlpl : LLBC.State}
    (hcompat : Compatible blockof addrof Ω_hlpl)
    (hconc : StateConcretizesLe blockof addrof Ω_pl Ω_hlpl)
    {k : LLBC.Cap} {p : LLBC.Place} {v : LLBC.Val}
    (hread : LLBC.ReadPlace .hlpl Ω_hlpl k p v) :
    ∃ v_pl, PL.ReadPlace Ω_pl (compilePlace p) p.ty.sizeof v_pl ∧ PLVal.le v_pl (concretizeVal addrof v) := by
  rcases hread with ⟨hres, hlook, hsize⟩
  obtain ⟨sv, bi, hbase, hbi, hres_pl⟩ := hlpl_pl_resolve hcompat hconc hres
  obtain ⟨v_root, hroot⟩ := LLBC.State.lookup_base_isSome hlook
  have hroot_sv : Ω_hlpl (.scoped sv) = some v_root := hbase ▸ hroot
  obtain ⟨v_root_pl, hmem_pl, hle_root⟩ := hconc.mem_le sv bi v_root hbi hroot_sv
  have hget_conc := concretizeVal_getSlice_of_lookup addrof hroot (hcompat.loc_compat sv bi v_root hbi hroot_sv) hlook
  obtain ⟨v_pl, hget_pl, hle⟩ := PLVal.le_getSlice hle_root hget_conc
  exact ⟨v_pl, ⟨hres_pl, by simp [State.readSlice, hmem_pl, ← hsize, hget_pl]⟩, hle⟩

/-!
================================================================================
## Section 6: Lemma B.5 (`Rvalue-Preserves-PL-HLPL-Rel`)
================================================================================
-/

/-- Operand evaluation simulation (`HLPL` → `PL`):
    evaluating `op` in `HLPL` evaluates `compileOperand op` in `PL` to `v_pl ≤ concretizeVal addrof v`
    while preserving `Compatible` and `StateConcretizesLe` with the same `Ω_pl`, `blockof`, `addrof`. -/
theorem evalOp_preserves_pl_hlpl_rel
    {blockof : ScopedVar → Option BlockId} {addrof : LLBC.Loan → Option Addr}
    {Ω_pl : PL.State} {Ω_hlpl Ω'_hlpl : LLBC.State} {op : LLBC.Operand} {v : LLBC.Val}
    (hcompat : Compatible blockof addrof Ω_hlpl)
    (hconc : StateConcretizesLe blockof addrof Ω_pl Ω_hlpl)
    (heval : LLBC.EvalOp .hlpl Ω_hlpl op v Ω'_hlpl) :
    ∃ v_pl,
      PL.EvalOp Ω_pl (compileOperand op) v_pl Ω_pl ∧
      PLVal.le v_pl (concretizeVal addrof v) ∧
      ValLocFree v ∧
      Compatible blockof addrof Ω'_hlpl ∧
      StateConcretizesLe blockof addrof Ω_pl Ω'_hlpl := by
  induction heval with
  | move hres hlook hvalid hupd hsize =>
    obtain ⟨v_pl, hread_pl, hle⟩ := hlpl_pl_read hcompat hconc ⟨hres, hlook, hsize⟩
    obtain ⟨sv, bi, hbase, hbi, _⟩ := hlpl_pl_resolve hcompat hconc hres
    obtain ⟨v_root, hroot⟩ := LLBC.State.lookup_base_isSome hlook
    have hv_compat := ValLocCompat.of_lookup hroot (hcompat.loc_compat sv bi v_root hbi (hbase ▸ hroot)) hlook
    have hv_free := ValLocFree.of_compat_of_containsLoc_false hv_compat (containsLoc_false_of_canMoveHLPL hvalid)
    obtain ⟨hcompat', hconc'⟩ := inplace_update_preserves_compat_and_conc hcompat hconc hlook hupd
      hsize.symm (PLVal.le_replicate_bot (by simp [hsize])) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ => rfl)
    exact ⟨v_pl, .copy hread_pl, hle, hv_free, hcompat', hconc'⟩
  | copy hread hcopy =>
    obtain ⟨v_pl, hread_pl, hle⟩ := hlpl_pl_read hcompat hconc hread
    rw [← copyVal_concretizeVal addrof hcopy] at hle
    exact ⟨v_pl, .copy hread_pl, hle, copyVal_valLocFree hcopy, hcompat, hconc⟩
  | const l =>
    exact ⟨[.lit (compileLit l)], .const (compileLit l), .refl _, fun _ _ _ => trivial, hcompat, hconc⟩
  | sumLeft _ ih =>
    obtain ⟨v_pl, heval_pl, hle, hv_free, hcompat', hconc'⟩ := ih hcompat hconc
    refine ⟨_, .sumLeft heval_pl, ?_, fun addrof' bi' off' => hv_free addrof' bi' (off' + 1), hcompat', hconc'⟩
    simpa [concretizeVal] using PLVal.le_sumLeft hle _
  | sumRight _ ih =>
    obtain ⟨v_pl, heval_pl, hle, hv_free, hcompat', hconc'⟩ := ih hcompat hconc
    refine ⟨_, .sumRight heval_pl, ?_, fun addrof' bi' off' => hv_free addrof' bi' (off' + 1), hcompat', hconc'⟩
    simpa [concretizeVal] using PLVal.le_sumRight hle _
  | pair _ _ ih₀ ih₁ =>
    obtain ⟨v₀_pl, heval₀_pl, hle₀, hv₀_free, hcompat₁, hconc₁⟩ := ih₀ hcompat hconc
    obtain ⟨v₁_pl, heval₁_pl, hle₁, hv₁_free, hcompat₂, hconc₂⟩ := ih₁ hcompat₁ hconc₁
    exact ⟨v₀_pl ++ v₁_pl, .pair heval₀_pl heval₁_pl, hle₀.append hle₁,
      fun addrof' bi' off' => ⟨hv₀_free addrof' bi' off', hv₁_free addrof' bi' (off' + _)⟩,
      hcompat₂, hconc₂⟩

/-- **Lemma B.5 (`Rvalue-Preserves-PL-HLPL-Rel`)**:
    For all `Ω_pl`, `Ω_hlpl`, `blockof`, `addrof`, if `Compatible blockof addrof Ω_hlpl`,
    `StateConcretizesLe blockof addrof Ω_pl Ω_hlpl`, and `Ω_hlpl ⊢_hlpl rv ⇓ (v, Ω'_hlpl)`,
    then there exist `addrof'` and `v_pl` such that `Ω_pl ⊢_pl compileRval rv ⇓ (v_pl, Ω_pl)`,
    `PLVal.le v_pl (concretizeVal addrof' v)`, `Compatible blockof addrof' Ω'_hlpl`,
    and `StateConcretizesLe blockof addrof' Ω_pl Ω'_hlpl`. -/
theorem rvalue_preserves_pl_hlpl_rel
    {blockof : ScopedVar → Option BlockId} {addrof : LLBC.Loan → Option Addr}
    {Ω_pl : PL.State} {Ω_hlpl Ω'_hlpl : LLBC.State} {rv : LLBC.Rval} {v : LLBC.Val}
    (hcompat : Compatible blockof addrof Ω_hlpl)
    (hconc : StateConcretizesLe blockof addrof Ω_pl Ω_hlpl)
    (heval : LLBC.EvalRval .hlpl Ω_hlpl rv v Ω'_hlpl) :
    ∃ addrof' v_pl,
      PL.EvalRval Ω_pl (compileRval rv) v_pl Ω_pl ∧
      PLVal.le v_pl (concretizeVal addrof' v) ∧
      ValLocFree v ∧
      Compatible blockof addrof' Ω'_hlpl ∧
      StateConcretizesLe blockof addrof' Ω_pl Ω'_hlpl := by
  cases heval with
  | op hop =>
    obtain ⟨v_pl, hop_pl, hle, hv_free, hcompat', hconc'⟩ := evalOp_preserves_pl_hlpl_rel hcompat hconc hop
    exact ⟨addrof, v_pl, .op hop_pl, hle, hv_free, hcompat', hconc'⟩
  | mutBorrow hm | sharedBorrow hm | reservedBorrow hm =>
    cases hm
  | @pointer _ p _ h v₀ v' ℓ _ _ hres hlook hstep hupd =>
    obtain ⟨sv, bi, hbase, hbi, hres_pl⟩ := hlpl_pl_resolve hcompat hconc hres
    rcases hstep with ⟨v'', rfl, rfl⟩ | ⟨_, hfresh, rfl⟩
    · cases Option.some.inj ((LLBC.State.update_self_of_lookup hlook).symm.trans hupd)
      obtain ⟨sv_loc, bi_loc, hbase_loc, hbi_loc, haddr_ℓ⟩ := hcompat.hole_of_lookup_loc hlook
      cases LLBC.Ident.scoped.inj (hbase.symm.trans hbase_loc)
      cases Option.some.inj (hbi.symm.trans hbi_loc)
      refine ⟨addrof, [.ptr ⟨bi, holeToOffset Ω_hlpl h⟩], .pointer hres_pl, ?_, fun _ _ _ => trivial, hcompat, hconc⟩
      simp [concretizeVal, haddr_ℓ]; exact .refl _
    · let addr : Addr := ⟨bi, holeToOffset Ω_hlpl h⟩
      let addrof' := updateAddrof addrof ℓ addr
      have hcompat_ext : Compatible blockof addrof' Ω_hlpl := by
        refine ⟨hcompat.dom_iff, hcompat.blockof_inj, fun y bi_y v_y hbi_y hroot_y => ?_, hcompat.unnamed_noLoc⟩
        exact ValLocCompat.updateAddrof_of_not_containsLoan (hcompat.loc_compat y bi_y v_y hbi_y hroot_y)
          (LLBC.State.lookup_not_containsLoan hfresh (h := .id (.scoped y)) hroot_y)
      have hconc_ext : StateConcretizesLe blockof addrof' Ω_pl Ω_hlpl := by
        refine ⟨hconc.env_eq, hconc.mem_dom, fun y bi_y v_y hbi_y hroot_y => ?_⟩
        rw [concretizeVal_updateAddrof_of_not_containsLoan addrof addr
          (LLBC.State.lookup_not_containsLoan hfresh (h := .id (.scoped y)) hroot_y)]
        exact hconc.mem_le y bi_y v_y hbi_y hroot_y
      obtain ⟨hcompat', hconc'⟩ := inplace_update_preserves_compat_and_conc hcompat_ext hconc_ext hlook hupd
        rfl (.refl _)
        (fun y bi_y v_root hbase_y hbi_y hroot_y => by
          cases LLBC.Ident.scoped.inj (hbase_y.symm.trans hbase)
          cases Option.some.inj (hbi_y.symm.trans hbi)
          exact ⟨by simp [addrof', updateAddrof, addr],
            ValLocCompat.of_lookup (hbase ▸ hroot_y) (hcompat_ext.loc_compat sv bi v_root hbi hroot_y) hlook⟩)
        (fun u _ hbase_u _ => by rw [hbase] at hbase_u; cases hbase_u)
      refine ⟨addrof', [.ptr addr], .pointer hres_pl, ?_, fun _ _ _ => trivial, hcompat', hconc'⟩
      simp [concretizeVal, addrof', updateAddrof]; exact .refl _
  | unOpNeg hop =>
    obtain ⟨v_pl, hop_pl, hle, _, hcompat', hconc'⟩ := evalOp_preserves_pl_hlpl_rel hcompat hconc hop
    rw [PLVal.le_singleton_of_ne_bot hle (by nofun)] at hop_pl
    refine ⟨addrof, _, .unOpNeg hop_pl, .refl _, fun _ _ _ => trivial, hcompat', hconc'⟩
  | unOpNot hop =>
    obtain ⟨v_pl, hop_pl, hle, hv_free, hcompat', hconc'⟩ := evalOp_preserves_pl_hlpl_rel hcompat hconc hop
    rw [PLVal.le_singleton_of_ne_bot hle (by nofun)] at hop_pl
    refine ⟨addrof, _, .unOpNot hop_pl, ?_, fun _ _ _ => trivial, hcompat', hconc'⟩
    rename_i b
    cases b <;> exact .refl _
  | binOpAdd hop₀ hop₁ =>
    obtain ⟨v₀_pl, hop₀_pl, hle₀, _, hcompat₁, hconc₁⟩ := evalOp_preserves_pl_hlpl_rel hcompat hconc hop₀
    obtain ⟨v₁_pl, hop₁_pl, hle₁, _, hcompat₂, hconc₂⟩ := evalOp_preserves_pl_hlpl_rel hcompat₁ hconc₁ hop₁
    rw [PLVal.le_singleton_of_ne_bot hle₀ (by nofun)] at hop₀_pl
    rw [PLVal.le_singleton_of_ne_bot hle₁ (by nofun)] at hop₁_pl
    exact ⟨addrof, _, .binOpAdd hop₀_pl hop₁_pl, .refl _, fun _ _ _ => trivial, hcompat₂, hconc₂⟩
  | binOpSub hop₀ hop₁ =>
    obtain ⟨v₀_pl, hop₀_pl, hle₀, _, hcompat₁, hconc₁⟩ := evalOp_preserves_pl_hlpl_rel hcompat hconc hop₀
    obtain ⟨v₁_pl, hop₁_pl, hle₁, _, hcompat₂, hconc₂⟩ := evalOp_preserves_pl_hlpl_rel hcompat₁ hconc₁ hop₁
    rw [PLVal.le_singleton_of_ne_bot hle₀ (by nofun)] at hop₀_pl
    rw [PLVal.le_singleton_of_ne_bot hle₁ (by nofun)] at hop₁_pl
    exact ⟨addrof, _, .binOpSub hop₀_pl hop₁_pl, .refl _, fun _ _ _ => trivial, hcompat₂, hconc₂⟩
  | binOpMul hop₀ hop₁ =>
    obtain ⟨v₀_pl, hop₀_pl, hle₀, _, hcompat₁, hconc₁⟩ := evalOp_preserves_pl_hlpl_rel hcompat hconc hop₀
    obtain ⟨v₁_pl, hop₁_pl, hle₁, _, hcompat₂, hconc₂⟩ := evalOp_preserves_pl_hlpl_rel hcompat₁ hconc₁ hop₁
    rw [PLVal.le_singleton_of_ne_bot hle₀ (by nofun)] at hop₀_pl
    rw [PLVal.le_singleton_of_ne_bot hle₁ (by nofun)] at hop₁_pl
    exact ⟨addrof, _, .binOpMul hop₀_pl hop₁_pl, .refl _, fun _ _ _ => trivial, hcompat₂, hconc₂⟩
  | binOpLe hop₀ hop₁ =>
    obtain ⟨v₀_pl, hop₀_pl, hle₀, _, hcompat₁, hconc₁⟩ := evalOp_preserves_pl_hlpl_rel hcompat hconc hop₀
    obtain ⟨v₁_pl, hop₁_pl, hle₁, _, hcompat₂, hconc₂⟩ := evalOp_preserves_pl_hlpl_rel hcompat₁ hconc₁ hop₁
    rw [PLVal.le_singleton_of_ne_bot hle₀ (by nofun)] at hop₀_pl
    rw [PLVal.le_singleton_of_ne_bot hle₁ (by nofun)] at hop₁_pl
    refine ⟨addrof, _, .binOpLe hop₀_pl hop₁_pl, ?_, fun _ _ _ => trivial, hcompat₂, hconc₂⟩
    simp only [concretizeVal, compileLit, decide_eq_true_iff]; exact .refl _
  | binOpEq hop₀ hop₁ =>
    obtain ⟨v₀_pl, hop₀_pl, hle₀, _, hcompat₁, hconc₁⟩ := evalOp_preserves_pl_hlpl_rel hcompat hconc hop₀
    obtain ⟨v₁_pl, hop₁_pl, hle₁, _, hcompat₂, hconc₂⟩ := evalOp_preserves_pl_hlpl_rel hcompat₁ hconc₁ hop₁
    rw [PLVal.le_singleton_of_ne_bot hle₀ (by nofun)] at hop₀_pl
    rw [PLVal.le_singleton_of_ne_bot hle₁ (by nofun)] at hop₁_pl
    refine ⟨addrof, _, .binOpEq hop₀_pl hop₁_pl, ?_, fun _ _ _ => trivial, hcompat₂, hconc₂⟩
    simp only [concretizeVal, compileLit, decide_eq_true_iff]; exact .refl _

/-!
================================================================================
## Section 7: Lemma B.6 (`Assign-Preserves-PL-HLPL-Rel`) and Call Frame Helpers
================================================================================
-/

/-- Setting an anonymous variable `.unnamed u` to a location-free value preserves `Compatible` and `StateConcretizesLe`. -/
theorem set_unnamed_preserves_compat_and_conc
    {blockof : ScopedVar → Option BlockId} {addrof : LLBC.Loan → Option Addr}
    {Ω_pl : PL.State} {Ω : LLBC.State} {u : LLBC.Unnamed} {v_p : LLBC.Val}
    (hcompat : Compatible blockof addrof Ω)
    (hconc : StateConcretizesLe blockof addrof Ω_pl Ω)
    (hvp_noLoc : v_p.containsLoc = Bool.false) :
    Compatible blockof addrof (Ω.set (.unnamed u) v_p) ∧
    StateConcretizesLe blockof addrof Ω_pl (Ω.set (.unnamed u) v_p) := by
  refine ⟨⟨fun y => ?_, hcompat.blockof_inj, fun y bi_y v_y hbi_y hroot_y => ?_, fun u' v_u hroot_u => ?_⟩,
    ⟨hconc.env_eq, hconc.mem_dom, fun y bi_y v_y hbi_y hroot_y => ?_⟩⟩
  · rw [LLBC.State.set_ne _ _ (by intro h; cases h)]; exact hcompat.dom_iff y
  · rw [LLBC.State.set_ne _ _ (by intro h; cases h)] at hroot_y; exact hcompat.loc_compat y bi_y v_y hbi_y hroot_y
  · simp only [LLBC.State.set_apply] at hroot_u
    split at hroot_u
    · cases hroot_u; exact hvp_noLoc
    · exact hcompat.unnamed_noLoc u' v_u hroot_u
  · rw [LLBC.State.set_ne _ _ (by intro h; cases h)] at hroot_y; exact hconc.mem_le y bi_y v_y hbi_y hroot_y

/-- General place-write simulation helper (shared by `assign` and `PopReturn`):
    writing a location-free value `w` (`PLVal.le w_pl (concretizeVal addrof w)`, `w.sizeof = v_p.sizeof`)
    to place `p` in `HLPL` and saving the overwritten value `v_p` to `.unnamed u` corresponds in `PL`
    to resolving `compilePlace p` to `addr` and updating `Ω_pl.writeSlice addr w_pl = some Ω'_pl`. -/
theorem writePlace_preserves_compat_and_conc
    {blockof : ScopedVar → Option BlockId} {addrof : LLBC.Loan → Option Addr}
    {Ω_pl : PL.State} {Ω Ω' : LLBC.State}
    {p : LLBC.Place} {h : LLBC.Hole} {v_p w : LLBC.Val} {w_pl : PLVal} {u : LLBC.Unnamed}
    (hcompat : Compatible blockof addrof Ω)
    (hconc : StateConcretizesLe blockof addrof Ω_pl Ω)
    (hres : LLBC.ResolvePlace .hlpl Ω .mut p h)
    (hlook : Ω.lookup h = some v_p)
    (hoverwrite : v_p.canOverwriteInAssign .hlpl = Bool.true)
    (hupd : Ω.update h w = some Ω')
    (hsize : w.sizeof = v_p.sizeof)
    (hw_free : ValLocFree w)
    (hw_le : PLVal.le w_pl (concretizeVal addrof w)) :
    ∃ addr Ω'_pl,
      PL.ResolveAddr Ω_pl (compilePlace p) addr ∧
      Ω_pl.writeSlice addr w_pl = some Ω'_pl ∧
      Compatible blockof addrof (Ω'.set (.unnamed u) v_p) ∧
      StateConcretizesLe blockof addrof Ω'_pl (Ω'.set (.unnamed u) v_p) := by
  obtain ⟨sv, bi, hbase, hbi, hres_pl⟩ := hlpl_pl_resolve hcompat hconc hres
  obtain ⟨v_root, hroot⟩ := LLBC.State.lookup_base_isSome hlook
  have hroot_sv : Ω (.scoped sv) = some v_root := hbase ▸ hroot
  have hcompat_root := hcompat.loc_compat sv bi v_root hbi hroot_sv
  obtain ⟨v'_root, hroot'⟩ := LLBC.State.update_base_isSome hupd
  have hroot'_sv : Ω' (.scoped sv) = some v'_root := hbase ▸ hroot'
  obtain ⟨v_root_pl, hmem_pl, hle_root⟩ := hconc.mem_le sv bi v_root hbi hroot_sv
  obtain ⟨v'_root_pl, hset_pl, hle_root'⟩ :=
    setSlice_concretizeVal_le_of_update addrof hroot hcompat_root hlook hupd hroot' hle_root hw_le hsize
  let addr : Addr := ⟨bi, holeToOffset Ω h⟩
  let Ω'_pl : PL.State := Ω_pl.setMem bi v'_root_pl
  have hwrite_pl : Ω_pl.writeSlice addr w_pl = some Ω'_pl := by
    simp [State.writeSlice, addr, hmem_pl, hset_pl, Ω'_pl]
  have hcompat' : Compatible blockof addrof Ω' := by
    refine ⟨fun y => ?_, hcompat.blockof_inj, fun y bi_y v_y hbi_y hroot_y => ?_, fun u' v_u hroot_u => ?_⟩
    · have hnone := LLBC.State.update_eq_none_iff hlook hupd (.scoped y)
      exact (hcompat.dom_iff y).trans (by cases h₁ : Ω' (.scoped y) <;> cases h₂ : Ω (.scoped y) <;> simp_all)
    · rcases Classical.em (LLBC.Ident.scoped y = h.base) with heq | hne
      · cases LLBC.Ident.scoped.inj (heq.trans hbase)
        cases Option.some.inj (hbi_y.symm.trans hbi)
        cases Option.some.inj (hroot_y.symm.trans hroot'_sv)
        exact ValLocCompat.of_update hroot hcompat_root hlook hupd hsize (hw_free addrof _ _) hroot'
      · rw [LLBC.State.update_apply_ne_base hupd hne] at hroot_y
        exact hcompat.loc_compat y bi_y v_y hbi_y hroot_y
    · rw [LLBC.State.update_apply_ne_base hupd (by rw [hbase]; intro h; cases h)] at hroot_u
      exact hcompat.unnamed_noLoc u' v_u hroot_u
  have hconc' : StateConcretizesLe blockof addrof Ω'_pl Ω' := by
    refine ⟨fun y => by simp [Ω'_pl, hconc.env_eq], fun bi' => ?_, fun y bi_y v_y hbi_y hroot_y => ?_⟩
    · simp only [Ω'_pl, State.getMem?_setMem]
      rcases Classical.em (bi' = bi) with rfl | hne
      · simp; exact ⟨sv, hbi⟩
      · simp [hne, hconc.mem_dom bi']
    · simp only [Ω'_pl, State.getMem?_setMem]
      rcases Classical.em (bi_y = bi) with rfl | hne
      · cases hcompat.blockof_inj y sv bi_y hbi_y hbi
        cases Option.some.inj (hroot_y.symm.trans hroot'_sv)
        simp [hle_root']
      · have hne_base : LLBC.Ident.scoped y ≠ h.base := by
          intro heq; cases LLBC.Ident.scoped.inj (heq.trans hbase)
          exact hne (Option.some.inj (hbi_y.symm.trans hbi))
        rw [LLBC.State.update_apply_ne_base hupd hne_base] at hroot_y
        simp [hne, hconc.mem_le y bi_y v_y hbi_y hroot_y]
  have hvp_noLoc : v_p.containsLoc = Bool.false := by simpa [LLBC.Val.canOverwriteInAssign] using hoverwrite
  obtain ⟨hc_set, hs_set⟩ := set_unnamed_preserves_compat_and_conc hcompat' hconc' (u := u) hvp_noLoc
  exact ⟨addr, Ω'_pl, hres_pl, hwrite_pl, hc_set, hs_set⟩

/-- **Lemma B.6 (`Assign-Preserves-PL-HLPL-Rel`)**:
    If `PLHLPLRel Ω_pl Ω_hlpl`, `Ω_hlpl ⊢_hlpl rv ⇓ (v, Ω'_hlpl)`,
    `Ω'_hlpl ⊢_hlpl p ⇒^mut h`, `Ω'_hlpl(h) = some v_p`, `v_p.canOverwriteInAssign .hlpl = true`,
    `Ω'_hlpl[h ← v] = some Ω''_hlpl`, `v_p.sizeof = p.ty.sizeof`, and `v.sizeof = p.ty.sizeof`,
    then `PL` evaluates `compilePlace p := compileRval rv` to `Ω'_pl` with `PLHLPLRel Ω'_pl (Ω''_hlpl[_u ↦ v_p])`. -/
theorem assign_preserves_pl_hlpl_rel
    {prog : PL.Prog} {n : Nat} {Ω_pl : PL.State} {Ω_hlpl Ω'_hlpl Ω''_hlpl : LLBC.State}
    {p : LLBC.Place} {rv : LLBC.Rval} {h : LLBC.Hole} {v v_p : LLBC.Val} {u : LLBC.Unnamed}
    (hrel : PLHLPLRel Ω_pl Ω_hlpl)
    (hrv : LLBC.EvalRval .hlpl Ω_hlpl rv v Ω'_hlpl)
    (hres : LLBC.ResolvePlace .hlpl Ω'_hlpl .mut p h)
    (hlook : Ω'_hlpl.lookup h = some v_p)
    (hoverwrite : v_p.canOverwriteInAssign .hlpl = Bool.true)
    (hupd : Ω'_hlpl.update h v = some Ω''_hlpl)
    (hsize_p : v_p.sizeof = p.ty.sizeof)
    (hsize_v : v.sizeof = p.ty.sizeof) :
    ∃ Ω'_pl,
      PL.StepEvalStmt prog (n + 1) Ω_pl (.assign (compilePlace p) (compileRval rv)) (.done .unit Ω'_pl) ∧
      PLHLPLRel Ω'_pl (Ω''_hlpl.set (.unnamed u) v_p) := by
  obtain ⟨blockof, addrof, hcompat, hconc⟩ := hrel
  obtain ⟨addrof', v_pl, hrv_pl, hle, hv_free, hcompat₁, hconc₁⟩ := rvalue_preserves_pl_hlpl_rel hcompat hconc hrv
  obtain ⟨addr, Ω'_pl, hres_pl, hwrite_pl, hcompat₂, hconc₂⟩ :=
    writePlace_preserves_compat_and_conc hcompat₁ hconc₁ hres hlook hoverwrite hupd
      (hsize_v.trans hsize_p.symm) hv_free hle
  exact ⟨Ω'_pl, .assign hrv_pl hres_pl hwrite_pl, ⟨blockof, addrof', hcompat₂, hconc₂⟩⟩

/-- Allocating a single fresh scoped variable `sv` initialized to a location-free value `v`
    (`PLVal.le v_pl (concretizeVal addrof v)`) preserves `Compatible` and `StateConcretizesLe`. -/
theorem allocScopedVar_preserves_compat_and_conc
    {blockof : ScopedVar → Option BlockId} {addrof : LLBC.Loan → Option Addr}
    {Ω_pl : PL.State} {Ω_hlpl : LLBC.State} {sv : ScopedVar} {v : LLBC.Val} {v_pl : PLVal}
    (hcompat : Compatible blockof addrof Ω_hlpl)
    (hconc : StateConcretizesLe blockof addrof Ω_pl Ω_hlpl)
    (hfresh : Ω_hlpl (.scoped sv) = none)
    (hv_free : ValLocFree v)
    (hle : PLVal.le v_pl (concretizeVal addrof v)) :
    Ω_pl.getScopedEnv? sv = none ∧
    Compatible (updateBlockof blockof sv Ω_pl.freshBlock) addrof (Ω_hlpl.set (.scoped sv) v) ∧
    StateConcretizesLe (updateBlockof blockof sv Ω_pl.freshBlock) addrof (Ω_pl.allocScopedVar sv v_pl) (Ω_hlpl.set (.scoped sv) v) := by
  have hbx_none : blockof sv = none := by
    cases h : blockof sv with
    | none => rfl
    | some bi =>
      have hisSome := (hcompat.dom_iff sv).mp (by simp [h])
      simp [hfresh] at hisSome
  have henv_none : Ω_pl.getScopedEnv? sv = none := by rw [hconc.env_eq, hbx_none]
  have hbi_fresh : ∀ y, blockof y ≠ some Ω_pl.freshBlock := by
    intro y hy
    have hisSome := (hconc.mem_dom Ω_pl.freshBlock).mpr ⟨y, hy⟩
    simp [Ω_pl.getMem?_freshBlock] at hisSome
  refine ⟨henv_none, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro y
    by_cases hy : y = sv
    · subst hy
      simp [updateBlockof, LLBC.State.set_apply]
    · simp [updateBlockof, LLBC.State.set_apply, hy, beq_false_of_ne hy, hcompat.dom_iff y]
  · intro y₁ y₂ bi' h₁ h₂
    by_cases hy₁ : y₁ = sv <;> by_cases hy₂ : y₂ = sv <;> simp [updateBlockof, *] at h₁ h₂
    · exact hy₁.trans hy₂.symm
    · subst h₁; exact False.elim (hbi_fresh y₂ h₂)
    · subst h₂; exact False.elim (hbi_fresh y₁ h₁)
    · exact hcompat.blockof_inj y₁ y₂ bi' h₁ h₂
  · intro y bi_y v_y hbi_y hroot_y
    by_cases hy : y = sv
    · subst hy
      simp [updateBlockof, LLBC.State.set_apply] at hbi_y hroot_y
      subst hbi_y hroot_y
      exact hv_free addrof _ 0
    · simp [updateBlockof, LLBC.State.set_apply, hy, beq_false_of_ne hy] at hbi_y hroot_y
      exact hcompat.loc_compat y bi_y v_y hbi_y hroot_y
  · intro u v_u hroot_u
    rw [LLBC.State.set_ne _ _ (by intro h; cases h)] at hroot_u
    exact hcompat.unnamed_noLoc u v_u hroot_u
  · intro y
    simp [State.allocScopedVar, updateBlockof, hconc.env_eq]
  · intro bi'
    rw [State.getMem?_allocScopedVar]
    rcases Classical.em (bi' = Ω_pl.freshBlock) with rfl | hne
    · simp; exact ⟨sv, by simp [updateBlockof]⟩
    · simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte, hconc.mem_dom bi']
      refine ⟨fun ⟨y, hy⟩ => ⟨y, ?_⟩, fun ⟨y, hy⟩ => ⟨y, ?_⟩⟩
      · by_cases hy_sv : y = sv
        · subst hy_sv; rw [hbx_none] at hy; contradiction
        · simp [updateBlockof, beq_false_of_ne hy_sv, hy]
      · by_cases hy_sv : y = sv
        · subst hy_sv; simp [updateBlockof] at hy; subst hy; contradiction
        · simp [updateBlockof, beq_false_of_ne hy_sv] at hy; exact hy
  · intro y bi_y v_y hbi_y hroot_y
    rw [State.getMem?_allocScopedVar]
    by_cases hy : y = sv
    · subst hy
      simp [updateBlockof, LLBC.State.set_apply] at hbi_y hroot_y
      subst hbi_y hroot_y
      exact ⟨v_pl, by simp, hle⟩
    · simp [updateBlockof, LLBC.State.set_apply, hy, beq_false_of_ne hy] at hbi_y hroot_y
      have hne_bi : bi_y ≠ Ω_pl.freshBlock := fun e => hbi_fresh y (e ▸ hbi_y)
      simp [hne_bi, hconc.mem_le y bi_y v_y hbi_y hroot_y]

/-- Allocating a single fresh variable `x` initialized to a location-free value `v`
    (`PLVal.le v_pl (concretizeVal addrof v)`) preserves `Compatible` and `StateConcretizesLe`. -/
theorem allocVar_preserves_compat_and_conc
    {blockof : ScopedVar → Option BlockId} {addrof : LLBC.Loan → Option Addr}
    {Ω_pl : PL.State} {Ω_hlpl : LLBC.State} {x : Var} {v : LLBC.Val} {v_pl : PLVal}
    (hcompat : Compatible blockof addrof Ω_hlpl)
    (hconc : StateConcretizesLe blockof addrof Ω_pl Ω_hlpl)
    (hfresh : Ω_hlpl (.var x) = none)
    (hv_free : ValLocFree v)
    (hle : PLVal.le v_pl (concretizeVal addrof v)) :
    Ω_pl.getEnv? x = none ∧
    Compatible (updateBlockof blockof ⟨0, x⟩ Ω_pl.freshBlock) addrof (Ω_hlpl.set (.var x) v) ∧
    StateConcretizesLe (updateBlockof blockof ⟨0, x⟩ Ω_pl.freshBlock) addrof (Ω_pl.allocVar x v_pl) (Ω_hlpl.set (.var x) v) :=
  allocScopedVar_preserves_compat_and_conc hcompat hconc hfresh hv_free hle

/-- Allocating a single fresh callee variable `x` initialized to a location-free value `v`
    (`PLVal.le v_pl (concretizeVal addrof v)`) preserves `Compatible` and `StateConcretizesLe`. -/
theorem allocCalleeVar_preserves_compat_and_conc
    {blockof : ScopedVar → Option BlockId} {addrof : LLBC.Loan → Option Addr}
    {Ω_pl : PL.State} {Ω_hlpl : LLBC.State} {x : Var} {v : LLBC.Val} {v_pl : PLVal}
    (hcompat : Compatible blockof addrof Ω_hlpl)
    (hconc : StateConcretizesLe blockof addrof Ω_pl Ω_hlpl)
    (hfresh : Ω_hlpl (.calleeVar x) = none)
    (hv_free : ValLocFree v)
    (hle : PLVal.le v_pl (concretizeVal addrof v)) :
    Ω_pl.getCalleeEnv? x = none ∧
    Compatible (updateBlockof blockof ⟨-1, x⟩ Ω_pl.freshBlock) addrof (Ω_hlpl.set (.calleeVar x) v) ∧
    StateConcretizesLe (updateBlockof blockof ⟨-1, x⟩ Ω_pl.freshBlock) addrof (Ω_pl.allocCalleeVar x v_pl) (Ω_hlpl.set (.calleeVar x) v) :=
  allocScopedVar_preserves_compat_and_conc hcompat hconc hfresh hv_free hle

/-- Allocating a single fresh variable `(x, τ)` initialized to `.bot τ` preserves `PLHLPLRel`. -/
theorem allocVar_preserves_pl_hlpl_rel
    {Ω_pl : PL.State} {Ω_hlpl : LLBC.State} {x : Var} {τ : LLBC.Ty}
    (hrel : PLHLPLRel Ω_pl Ω_hlpl)
    (hfresh : Ω_hlpl (.var x) = none) :
    Ω_pl.getEnv? x = none ∧
    PLHLPLRel (Ω_pl.allocVar x (List.replicate τ.sizeof .bot)) (Ω_hlpl.set (.var x) (.bot τ)) := by
  obtain ⟨blockof, addrof, hcompat, hconc⟩ := hrel
  obtain ⟨henv_none, hcompat', hconc'⟩ :=
    allocVar_preserves_compat_and_conc (v := .bot τ) (v_pl := List.replicate τ.sizeof .bot)
      hcompat hconc hfresh (fun _ _ _ => trivial) (by simp [concretizeVal]; exact .refl _)
  exact ⟨henv_none, _, addrof, hcompat', hconc'⟩

/-- `InitVars` simulation (`HLPL` → `PL`). -/
theorem initVars_preserves_pl_hlpl_rel
    {Ω_pl : PL.State} {Ω_hlpl Ω'_hlpl : LLBC.State} {xs : List (Var × LLBC.Ty)}
    (hrel : PLHLPLRel Ω_pl Ω_hlpl)
    (hinit : LLBC.InitVars Ω_hlpl xs Ω'_hlpl) :
    ∃ Ω'_pl, PL.InitVars Ω_pl (xs.map compileVarDecl) Ω'_pl ∧ PLHLPLRel Ω'_pl Ω'_hlpl := by
  induction hinit generalizing Ω_pl with
  | nil _ => exact ⟨Ω_pl, .nil Ω_pl, hrel⟩
  | cons hfresh _ ih =>
    obtain ⟨henv_none, hrel₁⟩ := allocVar_preserves_pl_hlpl_rel hrel hfresh
    obtain ⟨Ω'_pl, hinit_pl, hrel'⟩ := ih hrel₁
    exact ⟨Ω'_pl, .cons henv_none hinit_pl, hrel'⟩

/-- Relation between the initial caller state `Ω_eval` and an intermediate `PassArgs` state `Ω_pl`
    in which some callee parameters have been allocated at frame `-1`. -/
structure CalleeStageRel (blockof : ScopedVar → Option BlockId) (Ω_hlpl : LLBC.State)
    (Ω_eval Ω_pl : PL.State) : Prop where
  env_eq : ∀ x : Var, Ω_eval.getEnv? x = Ω_pl.getEnv? x
  mem_sub : ∀ bi : BlockId, (Ω_eval.getMem? bi).isSome = Bool.true → Ω_eval.getMem? bi = Ω_pl.getMem? bi
  active_in_eval : ∀ sv bi v, blockof sv = some bi → Ω_hlpl (.scoped sv) = some v →
    (sv.frame = 0 ∨ v.containsLoc = Bool.true) → (Ω_eval.getMem? bi).isSome = Bool.true

theorem CalleeStageRel.refl {blockof : ScopedVar → Option BlockId} {addrof : LLBC.Loan → Option Addr}
    {Ω_pl : PL.State} {Ω_hlpl : LLBC.State}
    (hconc : StateConcretizesLe blockof addrof Ω_pl Ω_hlpl) :
    CalleeStageRel blockof Ω_hlpl Ω_pl Ω_pl where
  env_eq _ := rfl
  mem_sub _ _ := rfl
  active_in_eval sv bi _ hbi _ _ := (hconc.mem_dom bi).mpr ⟨sv, hbi⟩

theorem CalleeStageRel.mem_eq_of_active {blockof : ScopedVar → Option BlockId} {Ω_hlpl : LLBC.State}
    {Ω_eval Ω_pl : PL.State} (hstage : CalleeStageRel blockof Ω_hlpl Ω_eval Ω_pl)
    {sv : ScopedVar} {bi : BlockId} {v : LLBC.Val}
    (hbi : blockof sv = some bi) (hv : Ω_hlpl (.scoped sv) = some v)
    (hact : sv.frame = 0 ∨ v.containsLoc = Bool.true) :
    Ω_eval.getMem? bi = Ω_pl.getMem? bi :=
  hstage.mem_sub bi (hstage.active_in_eval sv bi v hbi hv hact)

theorem CalleeStageRel.of_update_bot
    {blockof : ScopedVar → Option BlockId} {Ω Ω' : LLBC.State}
    {Ω_eval Ω_pl : PL.State} {h : LLBC.Hole} {v : LLBC.Val} {τ : LLBC.Ty}
    (hstage : CalleeStageRel blockof Ω Ω_eval Ω_pl)
    (hlook : Ω.lookup h = some v)
    (hupd : Ω.update h (.bot τ) = some Ω') :
    CalleeStageRel blockof Ω' Ω_eval Ω_pl where
  env_eq := hstage.env_eq
  mem_sub := hstage.mem_sub
  active_in_eval sv bi v'_root hbi hroot' hact := by
    have hnone := LLBC.State.update_eq_none_iff hlook hupd (.scoped sv)
    cases hroot : Ω (.scoped sv) with
    | none => simp [hroot] at hnone; rw [hnone] at hroot'; contradiction
    | some v_root =>
      rcases hact with hframe | hloc
      · exact hstage.active_in_eval sv bi v_root hbi hroot (Or.inl hframe)
      · refine hstage.active_in_eval sv bi v_root hbi hroot (Or.inr ?_)
        cases hcon : v_root.containsLoc with
        | true => rfl
        | false =>
          by_cases heq : LLBC.Ident.scoped sv = h.base
          · have hfalse := update_containsLoc_false_of_root (heq ▸ hroot) hcon rfl hupd (heq ▸ hroot')
            rw [hfalse] at hloc; contradiction
          · rw [LLBC.State.update_apply_ne_base hupd heq] at hroot'
            cases Option.some.inj (hroot.symm.trans hroot')
            rw [hcon] at hloc; contradiction

theorem CalleeStageRel.of_allocCalleeVar
    {blockof : ScopedVar → Option BlockId}
    {Ω_hlpl : LLBC.State} {Ω_eval Ω_pl : PL.State} (x : Var) {v : LLBC.Val} (v_pl : PLVal)
    (hstage : CalleeStageRel blockof Ω_hlpl Ω_eval Ω_pl)
    (hnoLoc : v.containsLoc = Bool.false) :
    CalleeStageRel (updateBlockof blockof ⟨-1, x⟩ Ω_pl.freshBlock)
      (Ω_hlpl.set (.calleeVar x) v) Ω_eval (Ω_pl.allocCalleeVar x v_pl) where
  env_eq y := (hstage.env_eq y).trans (State.getEnv?_allocCalleeVar Ω_pl x y v_pl).symm
  mem_sub bi hbi := by
    have hmem_pl : (Ω_pl.getMem? bi).isSome = Bool.true := by
      rw [← hstage.mem_sub bi hbi]; exact hbi
    have hne : bi ≠ Ω_pl.freshBlock := by
      rintro rfl; simp [Ω_pl.getMem?_freshBlock] at hmem_pl
    rw [State.getMem?_allocCalleeVar, beq_false_of_ne hne]
    exact hstage.mem_sub bi hbi
  active_in_eval sv bi w hbi hw hact := by
    by_cases hsv : sv = ⟨-1, x⟩
    · subst hsv
      simp [LLBC.Ident.calleeVar, LLBC.State.set_apply] at hw
      subst hw
      rcases hact with hframe | hloc
      · contradiction
      · rw [hnoLoc] at hloc; contradiction
    · simp [updateBlockof, LLBC.Ident.calleeVar, LLBC.State.set_apply, hsv, beq_false_of_ne hsv] at hbi hw
      exact hstage.active_in_eval sv bi w hbi hw hact

theorem hlpl_pl_resolve_stage
    {blockof : ScopedVar → Option BlockId} {addrof : LLBC.Loan → Option Addr}
    {Ω_eval Ω_pl : PL.State} {Ω_hlpl : LLBC.State}
    (hcompat : Compatible blockof addrof Ω_hlpl)
    (hconc : StateConcretizesLe blockof addrof Ω_pl Ω_hlpl)
    (hstage : CalleeStageRel blockof Ω_hlpl Ω_eval Ω_pl)
    {k : LLBC.Cap} {p : LLBC.Place} {h : LLBC.Hole}
    (hres : LLBC.ResolvePlace .hlpl Ω_hlpl k p h) :
    ∃ sv bi v_root, h.base = .scoped sv ∧ blockof sv = some bi ∧
      Ω_hlpl (.scoped sv) = some v_root ∧
      (sv.frame = 0 ∨ v_root.containsLoc = Bool.true) ∧
      PL.ResolveAddr Ω_eval (compilePlace p) ⟨bi, holeToOffset Ω_hlpl h⟩ := by
  have hderef_helper : ∀ {p₀ : LLBC.Place} {h₀ h_loc : LLBC.Hole} {ℓ : LLBC.Loan} {v : LLBC.Val}
      (hlook : Ω_hlpl.lookup h₀ = some (.ptr ℓ))
      (hloc : Ω_hlpl.lookup h_loc = some (.loc ℓ v))
      {sv : ScopedVar} {bi : BlockId} {v_root : LLBC.Val}
      (hbase : h₀.base = .scoped sv) (hbi : blockof sv = some bi)
      (hroot_sv : Ω_hlpl (.scoped sv) = some v_root)
      (hact : sv.frame = 0 ∨ v_root.containsLoc = Bool.true)
      (hres_pl : PL.ResolveAddr Ω_eval (compilePlace p₀) ⟨bi, holeToOffset Ω_hlpl h₀⟩),
      ∃ sv_loc bi_loc v_root_loc, h_loc.base = .scoped sv_loc ∧ blockof sv_loc = some bi_loc ∧
        Ω_hlpl (.scoped sv_loc) = some v_root_loc ∧
        (sv_loc.frame = 0 ∨ v_root_loc.containsLoc = Bool.true) ∧
        PL.ResolveAddr Ω_eval (compilePlace (.deref p₀)) ⟨bi_loc, holeToOffset Ω_hlpl h_loc⟩ := by
    intro p₀ h₀ h_loc ℓ v hlook hloc sv bi v_root hbase hbi hroot_sv hact hres_pl
    obtain ⟨v_pl, hmem_pl, hle_root⟩ := hconc.mem_le sv bi v_root hbi hroot_sv
    have hmem_eval : Ω_eval.getMem? bi = some v_pl :=
      (hstage.mem_eq_of_active hbi hroot_sv hact).trans hmem_pl
    have hget_conc := concretizeVal_getSlice_of_lookup addrof (hbase ▸ hroot_sv) (hcompat.loc_compat sv bi v_root hbi hroot_sv) hlook
    obtain ⟨u_pl, hget_pl, hu_le⟩ := PLVal.le_getSlice hle_root hget_conc
    obtain ⟨sv_loc, bi_loc, hbase_loc, hbi_loc, haddr_ℓ⟩ := hcompat.hole_of_lookup_loc hloc
    simp only [concretizeVal, haddr_ℓ, Option.getD] at hu_le
    rw [PLVal.le_singleton_of_ne_bot hu_le (by nofun)] at hget_pl
    have hread : Ω_eval.readSlice ⟨bi, holeToOffset Ω_hlpl h₀⟩ 1 =
        some [.ptr ⟨bi_loc, holeToOffset Ω_hlpl h_loc⟩] := by
      simpa [State.readSlice, hmem_eval, LLBC.Val.sizeof] using hget_pl
    obtain ⟨v_root_loc, hroot_loc⟩ := LLBC.State.lookup_base_isSome hloc
    have hroot_loc_sv : Ω_hlpl (.scoped sv_loc) = some v_root_loc := hbase_loc ▸ hroot_loc
    have hloc_true : v_root_loc.containsLoc = Bool.true := by
      cases hcon : v_root_loc.containsLoc with
      | true => rfl
      | false =>
        have := lookup_containsLoc_false_of_root hroot_loc hcon hloc
        simp [LLBC.Val.containsLoc] at this
    exact ⟨sv_loc, bi_loc, v_root_loc, hbase_loc, hbi_loc, hroot_loc_sv, Or.inr hloc_true, .deref hres_pl hread⟩
  refine @LLBC.ResolvePlace.rec .hlpl Ω_hlpl
    (fun k p h _ =>
      ∃ sv bi v_root, h.base = .scoped sv ∧ blockof sv = some bi ∧
        Ω_hlpl (.scoped sv) = some v_root ∧
        (sv.frame = 0 ∨ v_root.containsLoc = Bool.true) ∧
        PL.ResolveAddr Ω_eval (compilePlace p) ⟨bi, holeToOffset Ω_hlpl h⟩)
    (fun k p h _ =>
      ∃ sv bi v_root, h.base = .scoped sv ∧ blockof sv = some bi ∧
        Ω_hlpl (.scoped sv) = some v_root ∧
        (sv.frame = 0 ∨ v_root.containsLoc = Bool.true) ∧
        PL.ResolveAddr Ω_eval (compilePlace p) ⟨bi, holeToOffset Ω_hlpl h⟩)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres
  · intro _ x _ hdom
    obtain ⟨bi, hbi⟩ := Option.isSome_iff_exists.mp ((hcompat.dom_iff ⟨0, x⟩).mpr hdom)
    obtain ⟨v_root, hroot⟩ := Option.isSome_iff_exists.mp hdom
    have henv : Ω_eval.getEnv? x = some bi := (hstage.env_eq x).trans ((hconc.env_eq ⟨0, x⟩).trans hbi)
    exact ⟨⟨0, x⟩, bi, v_root, rfl, hbi, hroot, Or.inl rfl, .base henv⟩
  · intro _ p₀ h₀ _ _ _ _ ⟨sv, bi, v_root, hbase, hbi, hroot, hact, hres_pl⟩
    have hproj := PL.ResolveAddr.proj (off := 0) hres_pl
    exact ⟨sv, bi, v_root, hbase, hbi, hroot, hact, by simpa [compilePlace, compileFieldOffset, holeToOffset, Addr.shift] using hproj⟩
  · intro _ p₀ h₀ _ _ _ hlook hfst ⟨sv, bi, v_root, hbase, hbi, hroot, hact, hres_pl⟩
    have hproj := PL.ResolveAddr.proj (off := p₀.ty.fstSize) hres_pl
    exact ⟨sv, bi, v_root, hbase, hbi, hroot, hact, by simpa [compilePlace, compileFieldOffset, holeToOffset, hlook, hfst, Addr.shift] using hproj⟩
  · intro _ p₀ h₀ _ _ _ _ ⟨sv, bi, v_root, hbase, hbi, hroot, hact, hres_pl⟩
    exact ⟨sv, bi, v_root, hbase, hbi, hroot, hact, PL.ResolveAddr.proj (off := 1) hres_pl⟩
  · intro _ p₀ h₀ _ _ _ _ ⟨sv, bi, v_root, hbase, hbi, hroot, hact, hres_pl⟩
    exact ⟨sv, bi, v_root, hbase, hbi, hroot, hact, PL.ResolveAddr.proj (off := 1) hres_pl⟩
  · intro _ _ _ _ _ hm; simp at hm
  · intro _ _ _ _ _ hm; simp at hm
  · intro _ _ _ _ _ _ _ _ _ hlook hloc ⟨sv, bi, v_root, hbase, hbi, hroot, hact, hres_pl⟩
    simpa [holeToOffset, LLBC.Hole.base] using hderef_helper hlook hloc hbase hbi hroot hact hres_pl
  · intro _ _ _ _ _ _ _ _ _ hlook hloc ⟨sv, bi, v_root, hbase, hbi, hroot, hact, hres_pl⟩
    exact hderef_helper hlook hloc hbase hbi hroot hact hres_pl
  · intro _ _ _ _ _ hm; simp at hm
  · intro _ _ _ _ ih; exact ih
  · intro _ _ _ _ hm; simp at hm
  · intro _ _ _ _ _ _ _ ⟨sv, bi, v_root, hbase, hbi, hroot, hact, hres_pl⟩
    exact ⟨sv, bi, v_root, hbase, hbi, hroot, hact, by simpa [holeToOffset] using hres_pl⟩

theorem hlpl_pl_read_stage
    {blockof : ScopedVar → Option BlockId} {addrof : LLBC.Loan → Option Addr}
    {Ω_eval Ω_pl : PL.State} {Ω_hlpl : LLBC.State}
    (hcompat : Compatible blockof addrof Ω_hlpl)
    (hconc : StateConcretizesLe blockof addrof Ω_pl Ω_hlpl)
    (hstage : CalleeStageRel blockof Ω_hlpl Ω_eval Ω_pl)
    {k : LLBC.Cap} {p : LLBC.Place} {v : LLBC.Val}
    (hread : LLBC.ReadPlace .hlpl Ω_hlpl k p v) :
    ∃ v_pl, PL.ReadPlace Ω_eval (compilePlace p) p.ty.sizeof v_pl ∧ PLVal.le v_pl (concretizeVal addrof v) := by
  rcases hread with ⟨hres, hlook, hsize⟩
  obtain ⟨sv, bi, v_root, hbase, hbi, hroot_sv, hact, hres_pl⟩ := hlpl_pl_resolve_stage hcompat hconc hstage hres
  obtain ⟨v_root_pl, hmem_pl, hle_root⟩ := hconc.mem_le sv bi v_root hbi hroot_sv
  have hmem_eval : Ω_eval.getMem? bi = some v_root_pl :=
    (hstage.mem_eq_of_active hbi hroot_sv hact).trans hmem_pl
  have hget_conc := concretizeVal_getSlice_of_lookup addrof (hbase ▸ hroot_sv) (hcompat.loc_compat sv bi v_root hbi hroot_sv) hlook
  obtain ⟨v_pl, hget_pl, hle⟩ := PLVal.le_getSlice hle_root hget_conc
  exact ⟨v_pl, ⟨hres_pl, by simp [State.readSlice, hmem_eval, ← hsize, hget_pl]⟩, hle⟩

theorem evalOp_preserves_pl_hlpl_rel_stage
    {blockof : ScopedVar → Option BlockId} {addrof : LLBC.Loan → Option Addr}
    {Ω_eval Ω_pl : PL.State} {Ω_hlpl Ω'_hlpl : LLBC.State} {op : LLBC.Operand} {v : LLBC.Val}
    (hcompat : Compatible blockof addrof Ω_hlpl)
    (hconc : StateConcretizesLe blockof addrof Ω_pl Ω_hlpl)
    (hstage : CalleeStageRel blockof Ω_hlpl Ω_eval Ω_pl)
    (heval : LLBC.EvalOp .hlpl Ω_hlpl op v Ω'_hlpl) :
    ∃ v_pl,
      PL.EvalOp Ω_eval (compileOperand op) v_pl Ω_eval ∧
      PLVal.le v_pl (concretizeVal addrof v) ∧
      ValLocFree v ∧
      Compatible blockof addrof Ω'_hlpl ∧
      StateConcretizesLe blockof addrof Ω_pl Ω'_hlpl ∧
      CalleeStageRel blockof Ω'_hlpl Ω_eval Ω_pl := by
  induction heval with
  | move hres hlook hvalid hupd hsize =>
    obtain ⟨v_pl, hread_pl, hle⟩ := hlpl_pl_read_stage hcompat hconc hstage ⟨hres, hlook, hsize⟩
    obtain ⟨sv, bi, hbase, hbi, _⟩ := hlpl_pl_resolve hcompat hconc hres
    obtain ⟨v_root, hroot⟩ := LLBC.State.lookup_base_isSome hlook
    have hv_compat := ValLocCompat.of_lookup hroot (hcompat.loc_compat sv bi v_root hbi (hbase ▸ hroot)) hlook
    have hv_free := ValLocFree.of_compat_of_containsLoc_false hv_compat (containsLoc_false_of_canMoveHLPL hvalid)
    obtain ⟨hcompat', hconc'⟩ := inplace_update_preserves_compat_and_conc hcompat hconc hlook hupd
      hsize.symm (PLVal.le_replicate_bot (by simp [hsize])) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ => rfl)
    exact ⟨v_pl, .copy hread_pl, hle, hv_free, hcompat', hconc', hstage.of_update_bot hlook hupd⟩
  | copy hread hcopy =>
    obtain ⟨v_pl, hread_pl, hle⟩ := hlpl_pl_read_stage hcompat hconc hstage hread
    rw [← copyVal_concretizeVal addrof hcopy] at hle
    exact ⟨v_pl, .copy hread_pl, hle, copyVal_valLocFree hcopy, hcompat, hconc, hstage⟩
  | const l =>
    exact ⟨[.lit (compileLit l)], .const (compileLit l), .refl _, fun _ _ _ => trivial, hcompat, hconc, hstage⟩
  | sumLeft _ ih =>
    obtain ⟨v_pl, heval_pl, hle, hv_free, hcompat', hconc', hstage'⟩ := ih hcompat hconc hstage
    refine ⟨_, .sumLeft heval_pl, ?_, fun addrof' bi' off' => hv_free addrof' bi' (off' + 1), hcompat', hconc', hstage'⟩
    simpa [concretizeVal] using PLVal.le_sumLeft hle _
  | sumRight _ ih =>
    obtain ⟨v_pl, heval_pl, hle, hv_free, hcompat', hconc', hstage'⟩ := ih hcompat hconc hstage
    refine ⟨_, .sumRight heval_pl, ?_, fun addrof' bi' off' => hv_free addrof' bi' (off' + 1), hcompat', hconc', hstage'⟩
    simpa [concretizeVal] using PLVal.le_sumRight hle _
  | pair _ _ ih₀ ih₁ =>
    obtain ⟨v₀_pl, heval₀_pl, hle₀, hv₀_free, hcompat₁, hconc₁, hstage₁⟩ := ih₀ hcompat hconc hstage
    obtain ⟨v₁_pl, heval₁_pl, hle₁, hv₁_free, hcompat₂, hconc₂, hstage₂⟩ := ih₁ hcompat₁ hconc₁ hstage₁
    exact ⟨v₀_pl ++ v₁_pl, .pair heval₀_pl heval₁_pl, hle₀.append hle₁,
      fun addrof' bi' off' => ⟨hv₀_free addrof' bi' off', hv₁_free addrof' bi' (off' + _)⟩,
      hcompat₂, hconc₂, hstage₂⟩

theorem passArgsAux_preserves_pl_hlpl_rel
    {blockof : ScopedVar → Option BlockId} {addrof : LLBC.Loan → Option Addr}
    {Ω_eval Ω_pl : PL.State} {Ω_hlpl Ω'_hlpl : LLBC.State}
    {xs : List (Var × LLBC.Ty)} {ops : List LLBC.Operand}
    (hcompat : Compatible blockof addrof Ω_hlpl)
    (hconc : StateConcretizesLe blockof addrof Ω_pl Ω_hlpl)
    (hstage : CalleeStageRel blockof Ω_hlpl Ω_eval Ω_pl)
    (hargs : LLBC.PassArgs .hlpl Ω_hlpl xs ops Ω'_hlpl) :
    ∃ Ω'_pl, PL.PassArgsAux Ω_eval Ω_pl (xs.map Prod.fst) (ops.map compileOperand) Ω'_pl ∧
      PLHLPLRel Ω'_pl Ω'_hlpl := by
  induction hargs generalizing blockof Ω_pl with
  | nil _ => exact ⟨Ω_pl, .nil Ω_pl, ⟨blockof, addrof, hcompat, hconc⟩⟩
  | @cons _ _ _ x _ _ _ _ _ hop hfresh _ _ ih =>
    obtain ⟨v_pl, hop_pl, hle, hv_free, hcompat₁, hconc₁, hstage₁⟩ :=
      evalOp_preserves_pl_hlpl_rel_stage hcompat hconc hstage hop
    obtain ⟨hcallee_none, hcompat₂, hconc₂⟩ :=
      allocCalleeVar_preserves_compat_and_conc hcompat₁ hconc₁ hfresh hv_free hle
    have hstage₂ := hstage₁.of_allocCalleeVar x v_pl (evalOp_hlpl_containsLoc_false hop)
    obtain ⟨Ω₂_pl, hrest_pl, hrel₂⟩ := ih hcompat₂ hconc₂ hstage₂
    exact ⟨Ω₂_pl, .cons hop_pl hcallee_none hrest_pl, hrel₂⟩

/-- `PassArgs` simulation (`HLPL` → `PL`). -/
theorem passArgs_preserves_pl_hlpl_rel
    {Ω_pl : PL.State} {Ω_hlpl Ω'_hlpl : LLBC.State} {xs : List (Var × LLBC.Ty)} {ops : List LLBC.Operand}
    (hrel : PLHLPLRel Ω_pl Ω_hlpl)
    (hargs : LLBC.PassArgs .hlpl Ω_hlpl xs ops Ω'_hlpl) :
    ∃ Ω'_pl, PL.PassArgs Ω_pl (xs.map Prod.fst) (ops.map compileOperand) Ω'_pl ∧ PLHLPLRel Ω'_pl Ω'_hlpl := by
  obtain ⟨blockof, addrof, hcompat, hconc⟩ := hrel
  exact passArgsAux_preserves_pl_hlpl_rel hcompat hconc (CalleeStageRel.refl hconc) hargs

/-- Resolving a variable place `.var x τ` in `HLPL` produces a hole rooted at `.var x`. -/
theorem hlpl_resolve_var_base
    {blockof : ScopedVar → Option BlockId} {addrof : LLBC.Loan → Option Addr}
    {Ω_pl : PL.State} {Ω_hlpl : LLBC.State} {k : LLBC.Cap} {x : Var} {τ : LLBC.Ty} {h : LLBC.Hole}
    (_hcompat : Compatible blockof addrof Ω_hlpl)
    (_hconc : StateConcretizesLe blockof addrof Ω_pl Ω_hlpl)
    (hres : LLBC.ResolvePlace .hlpl Ω_hlpl k (.var x τ) h) :
    h.base = .var x := by
  cases hres
  rfl

/-- Deallocating a variable `x` (`Ω.erase (.var x)` in `HLPL`, `Ω_pl.deallocVar x bi` in `PL`)
    preserves `Compatible` and `StateConcretizesLe` under `eraseBlockof blockof ⟨0, x⟩`. -/
theorem deallocVar_preserves_compat_and_conc
    {blockof : ScopedVar → Option BlockId} {addrof : LLBC.Loan → Option Addr}
    {Ω_pl : PL.State} {Ω_hlpl : LLBC.State} {x : Var} {v_x : LLBC.Val}
    (hcompat : Compatible blockof addrof Ω_hlpl)
    (hconc : StateConcretizesLe blockof addrof Ω_pl Ω_hlpl)
    (hx : Ω_hlpl (.var x) = some v_x) :
    ∃ bi v_pl,
      Ω_pl.getEnv? x = some bi ∧
      Ω_pl.getMem? bi = some v_pl ∧
      Compatible (eraseBlockof blockof ⟨0, x⟩) addrof (Ω_hlpl.erase (.var x)) ∧
      StateConcretizesLe (eraseBlockof blockof ⟨0, x⟩) addrof (Ω_pl.deallocVar x bi) (Ω_hlpl.erase (.var x)) := by
  obtain ⟨bi, hbi⟩ := Option.isSome_iff_exists.mp ((hcompat.dom_iff ⟨0, x⟩).mpr (by simp [hx]))
  have henv : Ω_pl.getEnv? x = some bi := by
    change Ω_pl.getScopedEnv? ⟨0, x⟩ = some bi
    rw [hconc.env_eq ⟨0, x⟩, hbi]
  obtain ⟨v_pl, hmem, _⟩ := hconc.mem_le ⟨0, x⟩ bi v_x hbi hx
  refine ⟨bi, v_pl, henv, hmem, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro y
    by_cases hy : y = ⟨0, x⟩
    · subst hy
      simp [eraseBlockof, LLBC.State.erase_apply]
    · simp [eraseBlockof, LLBC.State.erase_apply, hy, beq_false_of_ne hy, hcompat.dom_iff y]
  · intro y₁ y₂ bi' h₁ h₂
    by_cases hy₁ : y₁ = ⟨0, x⟩ <;> by_cases hy₂ : y₂ = ⟨0, x⟩ <;> simp [eraseBlockof, *] at h₁ h₂
    exact hcompat.blockof_inj y₁ y₂ bi' h₁ h₂
  · intro y bi_y v_y hbi_y hroot_y
    by_cases hy : y = ⟨0, x⟩
    · subst hy; simp [eraseBlockof] at hbi_y
    · simp [eraseBlockof, LLBC.State.erase_apply, hy, beq_false_of_ne hy] at hbi_y hroot_y
      exact hcompat.loc_compat y bi_y v_y hbi_y hroot_y
  · intro u v_u hroot_u
    have hne_id : (LLBC.Ident.unnamed u == LLBC.Ident.var x) = Bool.false := rfl
    simp only [LLBC.State.erase_apply, hne_id, Bool.false_eq_true, ↓reduceIte] at hroot_u
    exact hcompat.unnamed_noLoc u v_u hroot_u
  · intro y
    change (Ω_pl.eraseScopedEnv ⟨0, x⟩).getScopedEnv? y = eraseBlockof blockof ⟨0, x⟩ y
    simp only [State.getScopedEnv?_eraseScopedEnv, eraseBlockof]
    by_cases hy : y = ⟨0, x⟩
    · subst hy; simp
    · simp [beq_false_of_ne hy, hconc.env_eq]
  · intro bi'
    simp only [State.getMem?_deallocVar]
    rcases Classical.em (bi' = bi) with rfl | hne
    · simp only [beq_self_eq_true, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff, not_exists]
      intro y hy
      by_cases hy_x : y = ⟨0, x⟩ <;> simp [eraseBlockof, *] at hy
      exact hy_x (hcompat.blockof_inj y ⟨0, x⟩ bi' hy hbi)
    · simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte, hconc.mem_dom bi']
      refine ⟨fun ⟨y, hy⟩ => ⟨y, ?_⟩, fun ⟨y, hy⟩ => ⟨y, ?_⟩⟩
      · by_cases hy_x : y = ⟨0, x⟩
        · subst hy_x; exact False.elim (hne (Option.some.inj (hy.symm.trans hbi)))
        · simp [eraseBlockof, beq_false_of_ne hy_x, hy]
      · by_cases hy_x : y = ⟨0, x⟩ <;> simp [eraseBlockof, *] at hy
        exact hy
  · intro y bi_y v_y hbi_y hroot_y
    by_cases hy : y = ⟨0, x⟩
    · subst hy; simp [eraseBlockof] at hbi_y
    · simp [eraseBlockof, LLBC.State.erase_apply, hy, beq_false_of_ne hy] at hbi_y hroot_y
      have hne_bi : bi_y ≠ bi := fun e => hy (hcompat.blockof_inj y ⟨0, x⟩ bi_y hbi_y (e ▸ hbi))
      simp [State.getMem?_deallocVar, hne_bi]
      exact hconc.mem_le y bi_y v_y hbi_y hroot_y

/-- `DropVars` simulation (`HLPL` → `PL`). -/
theorem dropVars_preserves_pl_hlpl_rel
    {Ω_pl : PL.State} {Ω_hlpl Ω'_hlpl : LLBC.State} {xs : List (Var × LLBC.Ty)}
    (hrel : PLHLPLRel Ω_pl Ω_hlpl)
    (hdrop : LLBC.DropVars .hlpl Ω_hlpl xs Ω'_hlpl) :
    ∃ Ω'_pl, PL.DropVars Ω_pl (xs.map Prod.fst) Ω'_pl ∧ PLHLPLRel Ω'_pl Ω'_hlpl := by
  induction hdrop generalizing Ω_pl with
  | nil _ => exact ⟨Ω_pl, .nil Ω_pl, hrel⟩
  | @cons Ω₀ Ω₁ _ x τ _ h v_p u hres hlook hoverwrite hupd _ _ _ ih =>
    obtain ⟨blockof, addrof, hcompat, hconc⟩ := hrel
    have hbase_x := hlpl_resolve_var_base hcompat hconc hres
    obtain ⟨v_root, hroot⟩ := LLBC.State.lookup_base_isSome hlook
    obtain ⟨bi, v_pl, henv, hmem, hcompat₁, hconc₁⟩ :=
      deallocVar_preserves_compat_and_conc hcompat hconc (hbase_x ▸ hroot)
    have hvp_noLoc : v_p.containsLoc = Bool.false := by
      simpa [LLBC.Val.canOverwriteInAssign] using hoverwrite
    obtain ⟨hcompat₂, hconc₂⟩ :=
      set_unnamed_preserves_compat_and_conc hcompat₁ hconc₁ (u := u) hvp_noLoc
    have hstate_eq : (Ω₁.set (.unnamed u) v_p).erase (.var x) = (Ω₀.erase (.var x)).set (.unnamed u) v_p := by
      apply LLBC.State.ext; intro id
      rcases Classical.em (id = .var x) with rfl | hid_x
      · have hne_xu : (LLBC.Ident.var x == LLBC.Ident.unnamed u) = Bool.false := rfl
        simp [LLBC.State.erase_apply, LLBC.State.set_apply, hne_xu]
      · rcases Classical.em (id = .unnamed u) with rfl | hid_u <;>
          simp [LLBC.State.erase_apply, LLBC.State.set_apply, *]
        exact LLBC.State.update_apply_ne_base hupd (hbase_x ▸ hid_x)
    have hrel_next : PLHLPLRel (Ω_pl.deallocVar x bi) ((Ω₁.set (.unnamed u) v_p).erase (.var x)) := by
      rw [hstate_eq]; exact ⟨eraseBlockof blockof ⟨0, x⟩, addrof, hcompat₂, hconc₂⟩
    obtain ⟨Ω₂_pl, hrest_pl, hrel₂⟩ := ih hrel_next
    exact ⟨Ω₂_pl, .cons henv hmem hrest_pl, hrel₂⟩

/-- `PopReturn` simulation (`HLPL` → `PL`). -/
theorem popReturn_preserves_pl_hlpl_rel
    {Ω_pl : PL.State} {Ω_hlpl Ω'_hlpl : LLBC.State} {retVar : Var} {retTy : LLBC.Ty} {dest : LLBC.Place}
    (hrel : PLHLPLRel Ω_pl Ω_hlpl)
    (hpop : LLBC.PopReturn .hlpl Ω_hlpl retVar retTy dest Ω'_hlpl) :
    ∃ Ω'_pl, PL.PopReturn Ω_pl retVar retTy.sizeof (compilePlace dest) Ω'_pl ∧ PLHLPLRel Ω'_pl Ω'_hlpl := by
  rcases hpop with ⟨hmove, hres, hlook, hoverwrite, hupd, _, hsize_p, hsize_v⟩
  obtain ⟨blockof, addrof, hcompat, hconc⟩ := hrel
  obtain ⟨v_ret_pl, hmove_pl, hle_ret, hv_free, hcompat₁, hconc₁⟩ := evalOp_preserves_pl_hlpl_rel hcompat hconc hmove
  cases hmove with
  | move hres_ret _ _ hupd_ret =>
    have hbase_ret := hlpl_resolve_var_base hcompat hconc hres_ret
    obtain ⟨v_root_ret, hroot_ret⟩ := LLBC.State.update_base_isSome hupd_ret
    obtain ⟨bi_ret, _, henv_ret, _, hcompat₂, hconc₂⟩ :=
      deallocVar_preserves_compat_and_conc hcompat₁ hconc₁ (hbase_ret ▸ hroot_ret)
    have hcompat_pop := hcompat₂.shiftFrame (-1)
    have hconc_pop := hconc₂.shiftFrame (-1)
    obtain ⟨addr, Ω₂_pl, hres_pl, hwrite_pl, hcompat₃, hconc₃⟩ :=
      writePlace_preserves_compat_and_conc hcompat_pop hconc_pop hres hlook hoverwrite hupd
        (hsize_v.trans hsize_p.symm) hv_free hle_ret
    exact ⟨Ω₂_pl, ⟨hmove_pl, henv_ret, hres_pl, hwrite_pl⟩, ⟨_, addrof, hcompat₃, hconc₃⟩⟩

/-!
================================================================================
## Section 8: Theorem B.2 & Theorem 3.4 (`HLPL → PL` Forward Simulation & Divergence)
================================================================================
-/

/-- Relation between `PL.StepResult` and `LLBC.StepResult` lifting `PLHLPLRel`. -/
inductive StepResultRel : PL.StepResult → LLBC.StepResult → Prop where
  | done (r : LLBC.Outcome) {Ω_pl : PL.State} {Ω_hlpl : LLBC.State}
      (hrel : PLHLPLRel Ω_pl Ω_hlpl) :
      StepResultRel (.done (compileOutcome r) Ω_pl) (.done r Ω_hlpl)
  | div :
      StepResultRel .div .div

private theorem call_frame_hlpl_to_pl
    {prog : LLBC.Prog} {Ω_pl : PL.State} {Ω₀ Ω₁ Ω₂ : LLBC.State}
    {fnName : FunName} {args : List LLBC.Operand} {fd : LLBC.FunDecl}
    (hrel : PLHLPLRel Ω_pl Ω₀)
    (hfd : prog.findFun? fnName = some fd)
    (hargs : LLBC.PassArgs .hlpl Ω₀ fd.params args Ω₁)
    (hinit : LLBC.InitVars Ω₁.pushFrame (((fd.retVar, fd.retTy) :: fd.locals)) Ω₂) :
    (compileProg prog).findFun? fnName = some (compileFunDecl fd) ∧
    ∃ Ω₁_pl Ω₂_pl,
      PL.PassArgs Ω_pl (compileFunDecl fd).params (args.map compileOperand) Ω₁_pl ∧
      PL.InitVars Ω₁_pl.pushFrame (((compileFunDecl fd).retVar, (compileFunDecl fd).retSz) :: (compileFunDecl fd).locals) Ω₂_pl ∧
      PLHLPLRel Ω₂_pl Ω₂ := by
  have hfd_pl := (compileProg_findFun? prog _).trans (congrArg (Option.map compileFunDecl) hfd)
  obtain ⟨Ω₁_pl, hargs_pl, hrel₁⟩ := passArgs_preserves_pl_hlpl_rel hrel hargs
  obtain ⟨Ω₂_pl, hinit_pl, hrel₂⟩ := initVars_preserves_pl_hlpl_rel hrel₁.pushFrame hinit
  exact ⟨hfd_pl, Ω₁_pl, Ω₂_pl, hargs_pl, hinit_pl, hrel₂⟩

/-- Master step-indexed forward simulation from `HLPL` to `PL` covering both terminating
    and diverging step-indexed evaluations. -/
theorem stepEvalStmt_hlpl_to_pl
    {prog : LLBC.Prog} {n : Nat} {Ω_pl : PL.State} {Ω_hlpl : LLBC.State}
    {s : LLBC.Stmt} {res_hlpl : LLBC.StepResult}
    (hrel : PLHLPLRel Ω_pl Ω_hlpl)
    (heval : LLBC.StepEvalStmt .hlpl prog n Ω_hlpl s res_hlpl) :
    ∃ res_pl, PL.StepEvalStmt (compileProg prog) n Ω_pl (compileStmt s) res_pl ∧ StepResultRel res_pl res_hlpl := by
  induction heval generalizing Ω_pl with
  | zero _ _ => exact ⟨.div, .zero Ω_pl _, .div⟩
  | reorg hreorg _ ih => exact ih (reorg_preserves_pl_hlpl_rel hrel hreorg)
  | postReorg _ hreorg ih =>
    obtain ⟨_, hs_pl, hrel₀⟩ := ih hrel; cases hrel₀ with | done _ hrel₁ =>
    exact ⟨_, hs_pl, .done _ (reorg_preserves_pl_hlpl_rel hrel₁ hreorg)⟩
  | skip k _ => exact ⟨.done .unit Ω_pl, .skip k Ω_pl, .done .unit hrel⟩
  | seqUnit _ _ ih₀ ih₁ =>
    obtain ⟨_, hs₀_pl, hrel₀⟩ := ih₀ hrel; cases hrel₀ with | done _ hrel₁ =>
    obtain ⟨res₁_pl, hs₁_pl, hrel₂⟩ := ih₁ hrel₁
    exact ⟨res₁_pl, .seqUnit hs₀_pl hs₁_pl, hrel₂⟩
  | seqPropagate hr _ ih₀ =>
    obtain ⟨_, hs₀_pl, hrel₀⟩ := ih₀ hrel; cases hrel₀ with | done _ hrel₁ =>
    exact ⟨_, .seqPropagate (compileOutcome_ne_unit_iff.mpr hr) hs₀_pl, .done _ hrel₁⟩
  | seqDiv _ ih₀ =>
    obtain ⟨_, hs₀_pl, hrel₀⟩ := ih₀ hrel; cases hrel₀ with | div =>
    exact ⟨.div, .seqDiv hs₀_pl, .div⟩
  | ifTrue hcond _ ih | ifFalse hcond _ ih =>
    obtain ⟨blockof, addrof, hcompat, hconc⟩ := hrel
    obtain ⟨v_pl, hcond_pl, hle, _, hcompat', hconc'⟩ := evalOp_preserves_pl_hlpl_rel hcompat hconc hcond
    rw [PLVal.le_singleton_of_ne_bot hle (by decide)] at hcond_pl
    obtain ⟨res_pl, hs_pl, hrel'⟩ := ih ⟨blockof, addrof, hcompat', hconc'⟩
    exact ⟨res_pl, by first | exact .ifTrue hcond_pl (by decide) hs_pl | exact .ifFalse hcond_pl hs_pl, hrel'⟩
  | matchSum hread hbranch _ ih =>
    obtain ⟨blockof, addrof, hcompat, hconc⟩ := hrel
    obtain ⟨v_pl, hread_pl, hle⟩ := hlpl_pl_read hcompat hconc hread
    obtain ⟨res_pl, hs_pl, hrel'⟩ := ih ⟨blockof, addrof, hcompat, hconc⟩
    rcases hbranch with ⟨v', τ₁, hstrip, rfl⟩ | ⟨v', τ₀, hstrip, rfl⟩ <;>
      rw [← concretizeVal_stripLoansAndLocs addrof, hstrip] at hle <;>
      obtain ⟨_, rfl, _⟩ := PLVal.le_cons_of_ne_bot hle (by decide)
    · exact ⟨res_pl, .ifFalse (.copy hread_pl.head_one) hs_pl, hrel'⟩
    · exact ⟨res_pl, .ifTrue (.copy hread_pl.head_one) (by decide) hs_pl, hrel'⟩
  | output hread _ =>
    obtain ⟨blockof, addrof, hcompat, hconc⟩ := hrel
    obtain ⟨_, hread_pl, _⟩ := hlpl_pl_read hcompat hconc hread
    exact ⟨.done .unit Ω_pl, .output hread_pl, .done .unit ⟨blockof, addrof, hcompat, hconc⟩⟩
  | assign hrv hres hlook hoverwrite hupd _ hsize_p hsize_v =>
    obtain ⟨Ω'_pl, hassign_pl, hrel'⟩ :=
      assign_preserves_pl_hlpl_rel hrel hrv hres hlook hoverwrite hupd hsize_p hsize_v
    exact ⟨.done .unit Ω'_pl, hassign_pl, .done .unit hrel'⟩
  | ret k _ => exact ⟨.done .ret Ω_pl, .ret k Ω_pl, .done .ret hrel⟩
  | panic k _ => exact ⟨.done .panic Ω_pl, .panic k Ω_pl, .done .panic hrel⟩
  | brk k _ i => exact ⟨.done (.brk i) Ω_pl, .brk k Ω_pl i, .done (.brk i) hrel⟩
  | cont k _ i => exact ⟨.done (.cont i) Ω_pl, .cont k Ω_pl i, .done (.cont i) hrel⟩
  | loopBreakInner _ ih =>
    obtain ⟨_, hs_pl, hrel₀⟩ := ih hrel; cases hrel₀ with | done _ hrel₁ =>
    exact ⟨_, .loopBreakInner hs_pl, .done .unit hrel₁⟩
  | loopBreakOuter _ ih =>
    obtain ⟨_, hs_pl, hrel₀⟩ := ih hrel; cases hrel₀ with | done _ hrel₁ =>
    exact ⟨_, .loopBreakOuter hs_pl, .done (.brk _) hrel₁⟩
  | loopContinueInner _ _ ih₁ ih₂ =>
    obtain ⟨_, hs₁_pl, hrel₀⟩ := ih₁ hrel; cases hrel₀ with | done _ hrel₁' =>
    obtain ⟨res₂_pl, hs₂_pl, hrel₂⟩ := ih₂ hrel₁'
    exact ⟨res₂_pl, .loopContinueInner hs₁_pl hs₂_pl, hrel₂⟩
  | loopContinueOuter _ ih =>
    obtain ⟨_, hs_pl, hrel₀⟩ := ih hrel; cases hrel₀ with | done _ hrel₁ =>
    exact ⟨_, .loopContinueOuter hs_pl, .done (.cont _) hrel₁⟩
  | loopPanic _ ih =>
    obtain ⟨_, hs_pl, hrel₀⟩ := ih hrel; cases hrel₀ with | done _ hrel₁ =>
    exact ⟨_, .loopPanic hs_pl, .done .panic hrel₁⟩
  | loopReturn _ ih =>
    obtain ⟨_, hs_pl, hrel₀⟩ := ih hrel; cases hrel₀ with | done _ hrel₁ =>
    exact ⟨_, .loopReturn hs_pl, .done .ret hrel₁⟩
  | loopDiv _ ih =>
    obtain ⟨_, hs_pl, hrel₀⟩ := ih hrel; cases hrel₀ with | div =>
    exact ⟨.div, .loopDiv hs_pl, .div⟩
  | @callRet _ Ω₀ _ _ _ _ _ dest fnName args fd hfd hargs hinit _ hdrop hpop ih =>
    obtain ⟨hfd_pl, Ω₁_pl, Ω₂_pl, hargs_pl, hinit_pl, hrel₂⟩ :=
      call_frame_hlpl_to_pl hrel hfd hargs hinit
    obtain ⟨_, hbody_pl, hrel₃⟩ := ih hrel₂; cases hrel₃ with | done _ hrel₃' =>
    obtain ⟨Ω₄_pl, hdrop_pl, hrel₄⟩ := dropVars_preserves_pl_hlpl_rel hrel₃' hdrop
    rw [List.map_append] at hdrop_pl
    obtain ⟨Ω₅_pl, hpop_pl, hrel₅⟩ := popReturn_preserves_pl_hlpl_rel hrel₄ hpop
    have hlocals_fst : (fd.locals.map Prod.fst) =
        ((compileFunDecl fd).locals.map Prod.fst) := by
      simp [compileFunDecl, compileVarDecl, List.map_map, Function.comp_def]
    rw [hlocals_fst] at hdrop_pl
    change PL.StepEvalStmt _ _ Ω₂_pl (compileFunDecl fd).body _ at hbody_pl
    change PL.DropVars _ ((compileFunDecl fd).params ++
      (compileFunDecl fd).locals.map Prod.fst) _ at hdrop_pl
    change PL.PopReturn _ (compileFunDecl fd).retVar
      (compileFunDecl fd).retSz _ _ at hpop_pl
    exact ⟨.done .unit Ω₅_pl, .callRet hfd_pl hargs_pl hinit_pl hbody_pl hdrop_pl hpop_pl, .done .unit hrel₅⟩
  | @callPanic _ Ω₀ _ _ _ dest fnName args fd hfd hargs hinit _ ih =>
    obtain ⟨hfd_pl, Ω₁_pl, Ω₂_pl, hargs_pl, hinit_pl, hrel₂⟩ :=
      call_frame_hlpl_to_pl hrel hfd hargs hinit
    obtain ⟨_, hbody_pl, hrel₃⟩ := ih hrel₂; cases hrel₃ with | done _ hrel₃' =>
    change PL.StepEvalStmt _ _ Ω₂_pl (compileFunDecl fd).body _ at hbody_pl
    exact ⟨_, .callPanic hfd_pl hargs_pl hinit_pl hbody_pl, .done .panic hrel₃'⟩
  | @callDiv _ Ω₀ _ _ dest fnName args fd hfd hargs hinit _ ih =>
    obtain ⟨hfd_pl, Ω₁_pl, Ω₂_pl, hargs_pl, hinit_pl, hrel₂⟩ :=
      call_frame_hlpl_to_pl hrel hfd hargs hinit
    obtain ⟨_, hbody_pl, hrel₃⟩ := ih hrel₂; cases hrel₃ with | div =>
    change PL.StepEvalStmt _ _ Ω₂_pl (compileFunDecl fd).body _ at hbody_pl
    exact ⟨.div, .callDiv hfd_pl hargs_pl hinit_pl hbody_pl, .div⟩

/-- **Theorem B.2 (`Forward Simulation From HLPL to PL`)**:
    For all `PL` states `Ω_pl` and `HLPL` states `Ω_hlpl`, if `PLHLPLRel Ω_pl Ω_hlpl`
    and `prog, Ω_hlpl ⊢_hlpl s ⇝^n (r, Ω'_hlpl)`, then there exists `Ω'_pl` such that
    `compileProg prog, Ω_pl ⊢_pl compileStmt s ⇝^n (compileOutcome r, Ω'_pl)` and `PLHLPLRel Ω'_pl Ω'_hlpl`. -/
theorem forward_simulation_hlpl_to_pl
    {prog : LLBC.Prog} {n : Nat} {Ω_pl : PL.State} {Ω_hlpl Ω'_hlpl : LLBC.State}
    {s : LLBC.Stmt} {r : LLBC.Outcome}
    (hrel : PLHLPLRel Ω_pl Ω_hlpl)
    (heval : LLBC.StepEvalStmt .hlpl prog n Ω_hlpl s (.done r Ω'_hlpl)) :
    ∃ Ω'_pl,
      PL.StepEvalStmt (compileProg prog) n Ω_pl (compileStmt s) (.done (compileOutcome r) Ω'_pl) ∧
      PLHLPLRel Ω'_pl Ω'_hlpl := by
  obtain ⟨res_pl, heval_pl, hres_rel⟩ := stepEvalStmt_hlpl_to_pl hrel heval
  cases hres_rel with
  | done _ hrel' => exact ⟨_, heval_pl, hrel'⟩

/-- **Theorem 3.4 (`Divergence Preservation From HLPL to PL`)**:
    For all `PL` states `Ω_pl` and `HLPL` states `Ω_hlpl`, if `PLHLPLRel Ω_pl Ω_hlpl`
    and `s` diverges from `Ω_hlpl` in `HLPL` (`∀ n, prog, Ω_hlpl ⊢_hlpl s ⇝^n ∞`),
    then `compileStmt s` diverges from `Ω_pl` in `PL` (`∀ n, compileProg prog, Ω_pl ⊢_pl compileStmt s ⇝^n ∞`). -/
theorem diverges_hlpl_to_pl
    {prog : LLBC.Prog} {Ω_pl : PL.State} {Ω_hlpl : LLBC.State} {s : LLBC.Stmt}
    (hrel : PLHLPLRel Ω_pl Ω_hlpl)
    (hdiv : LLBC.Diverges .hlpl prog Ω_hlpl s) :
    PL.Diverges (compileProg prog) Ω_pl (compileStmt s) := by
  intro n
  obtain ⟨res_pl, heval_pl, hres_rel⟩ := stepEvalStmt_hlpl_to_pl hrel (hdiv n)
  cases hres_rel with
  | div => exact heval_pl

/-- **Corollary (`Unique Non-Stuck PL Execution from HLPL Certificate`)**:
    Combining `stepEvalStmt_hlpl_to_pl` with `PL.StepEvalStmt.deterministic`,
    if `PLHLPLRel Ω_pl Ω_hlpl` and `HLPL` has a valid step-indexed execution for fuel `n`,
    then `PL` has a **unique**, non-stuck step-indexed execution for fuel `n`. -/
theorem unique_pl_exec_of_hlpl
    {prog : LLBC.Prog} {n : Nat} {Ω_pl : PL.State} {Ω_hlpl : LLBC.State}
    {s : LLBC.Stmt} {res_hlpl : LLBC.StepResult}
    (hrel : PLHLPLRel Ω_pl Ω_hlpl)
    (heval : LLBC.StepEvalStmt .hlpl prog n Ω_hlpl s res_hlpl) :
    ∃ res_pl,
      PL.StepEvalStmt (compileProg prog) n Ω_pl (compileStmt s) res_pl ∧
      StepResultRel res_pl res_hlpl ∧
      ∀ res_pl', PL.StepEvalStmt (compileProg prog) n Ω_pl (compileStmt s) res_pl' → res_pl' = res_pl := by
  obtain ⟨res_pl, heval_pl, hres_rel⟩ := stepEvalStmt_hlpl_to_pl hrel heval
  exact ⟨res_pl, heval_pl, hres_rel, fun _ h' => PL.StepEvalStmt.deterministic h' heval_pl⟩

/-- **Backward Simulation (`PL → HLPL`)**:
    Because `PL.StepEvalStmt` is deterministic, for any `HLPL` execution `prog, Ω_hlpl ⊢_hlpl s ⇝^n res_hlpl`,
    any `PL` execution `compileProg prog, Ω_pl ⊢_pl compileStmt s ⇝^n res_pl` from a related state `PLHLPLRel Ω_pl Ω_hlpl`
    must be related to `res_hlpl` via `StepResultRel res_pl res_hlpl`. -/
theorem backward_simulation_pl_to_hlpl
    {prog : LLBC.Prog} {n : Nat} {Ω_pl : PL.State} {Ω_hlpl : LLBC.State}
    {s : LLBC.Stmt} {res_hlpl : LLBC.StepResult} {res_pl : PL.StepResult}
    (hrel : PLHLPLRel Ω_pl Ω_hlpl)
    (heval_hlpl : LLBC.StepEvalStmt .hlpl prog n Ω_hlpl s res_hlpl)
    (heval_pl : PL.StepEvalStmt (compileProg prog) n Ω_pl (compileStmt s) res_pl) :
    StepResultRel res_pl res_hlpl := by
  obtain ⟨res_pl₀, heval_pl₀, hres_rel, huniq⟩ := unique_pl_exec_of_hlpl hrel heval_hlpl
  rw [huniq res_pl heval_pl]
  exact hres_rel

/-- **Step-Indexed Bisimulation (`HLPL ↔ PL`)**:
    Given `PLHLPLRel Ω_pl Ω_hlpl` and an `HLPL` execution `prog, Ω_hlpl ⊢_hlpl s ⇝^n res_hlpl`,
    `compileStmt s` both steps in `PL` to a related result (forward simulation) and every `PL`
    step of `compileStmt s` is related to `res_hlpl` (backward simulation). -/
theorem bisimulation_hlpl_pl
    {prog : LLBC.Prog} {n : Nat} {Ω_pl : PL.State} {Ω_hlpl : LLBC.State}
    {s : LLBC.Stmt} {res_hlpl : LLBC.StepResult}
    (hrel : PLHLPLRel Ω_pl Ω_hlpl)
    (heval_hlpl : LLBC.StepEvalStmt .hlpl prog n Ω_hlpl s res_hlpl) :
    (∃ res_pl, PL.StepEvalStmt (compileProg prog) n Ω_pl (compileStmt s) res_pl ∧ StepResultRel res_pl res_hlpl) ∧
    (∀ res_pl, PL.StepEvalStmt (compileProg prog) n Ω_pl (compileStmt s) res_pl → StepResultRel res_pl res_hlpl) :=
  ⟨stepEvalStmt_hlpl_to_pl hrel heval_hlpl,
    fun _ heval_pl => backward_simulation_pl_to_hlpl hrel heval_hlpl heval_pl⟩

/-- **Divergence Bisimulation (`HLPL ↔ PL`)**:
    If `PLHLPLRel Ω_pl Ω_hlpl` and `(Ω_hlpl, s)` is safe (non-stuck) at every fuel `n`,
    then `compileStmt s` diverges in `PL` if and only if `s` diverges in `HLPL`. -/
theorem diverges_bisim_hlpl_pl
    {prog : LLBC.Prog} {Ω_pl : PL.State} {Ω_hlpl : LLBC.State} {s : LLBC.Stmt}
    (hrel : PLHLPLRel Ω_pl Ω_hlpl)
    (hsafe : ∀ n, ∃ res_hlpl, LLBC.StepEvalStmt .hlpl prog n Ω_hlpl s res_hlpl) :
    PL.Diverges (compileProg prog) Ω_pl (compileStmt s) ↔ LLBC.Diverges .hlpl prog Ω_hlpl s := by
  refine ⟨fun hdiv_pl n => ?_, diverges_hlpl_to_pl hrel⟩
  obtain ⟨res_hlpl, heval_hlpl⟩ := hsafe n
  have hres := backward_simulation_pl_to_hlpl hrel heval_hlpl (hdiv_pl n)
  cases hres with
  | div => exact heval_hlpl

end LeanDev.PL
