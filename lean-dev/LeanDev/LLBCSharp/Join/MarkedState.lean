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
import LeanDev.LLBCSharp.Basic.Semantics
import LeanDev.LLBCSharp.StateWF.Refinement

namespace LeanDev.LLBCSharp

/-! ## 1. Helper Lemmas on `State`, `ToAbs`, and Derived `StateRelEnv` Rules for Join -/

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

theorem findAbs?_pushAbs_self_join {Ω : State} (A : RegionAbs)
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
    cases δ <;> simp only [lookup] at hlook ⊢ <;> split at hlook <;> try contradiction
    all_goals rename_i hmatch; rw [ih hmatch]; exact hlook

theorem FreshAbsId.pushAbs {Ω : State} {absId : AbsId} {A : RegionAbs}
    (hfresh : Ω.FreshAbsId absId) (hne : A.absId ≠ absId) :
    (Ω.pushAbs A).FreshAbsId absId := by
  rintro ⟨B, hB, hEq⟩
  simp only [pushAbs_abs, List.mem_append, List.mem_singleton] at hB
  rcases hB with hB | rfl
  · exact hfresh ⟨B, hB, hEq⟩
  · exact hne hEq

theorem FreshAbsId.of_update_not_insideAbs {Ω Ω' : State} {h : Hole} {w : Val} {absId : AbsId}
    (hnotAbs : h.insideAbs = Bool.false) (hupd : Ω.update h w = some Ω')
    (hfresh : Ω.FreshAbsId absId) :
    Ω'.FreshAbsId absId := by
  have habs := update_abs_eq_of_not_insideAbs hnotAbs hupd
  rintro ⟨A, hA, hEq⟩
  rw [habs] at hA
  exact hfresh ⟨A, hA, hEq⟩

theorem lookup_pushAbs_of_not_insideAbs {Ω : State} {h : Hole}
    (hnotAbs : h.insideAbs = Bool.false) (A : RegionAbs) :
    (Ω.pushAbs A).lookup h = Ω.lookup h := by
  induction h with
  | id i => rfl
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [lookup, ih hnotAbs]

end State

/-- Shifting all `absId`s in `ToAbs` by a constant offset `k` preserves `ToAbs` and `vals`. -/
def RegionAbs.shiftAbsId (k : Nat) (A : RegionAbs) : RegionAbs :=
  { A with absId := A.absId + k }

@[simp]
theorem RegionAbs.vals_shiftAbsId (k : Nat) (A : RegionAbs) :
    (A.shiftAbsId k).vals = A.vals := rfl

@[simp]
theorem RegionAbs.absId_shiftAbsId (k : Nat) (A : RegionAbs) :
    (A.shiftAbsId k).absId = A.absId + k := rfl

/-- Derived Rule `StateRelEnv.le_intro_empty_abs`:
    Any bundled state `S` can introduce a fresh empty region abstraction `A { vals := [] }`
    via `Le-AnonValue` (`_u ↦ ()`) + `Le-ToAbs` (`ToAbs-Plain`) + `Le-Abs-ClearValue`. -/
theorem StateRelEnv.le_intro_empty_abs {S : EnvState} {absId : AbsId} {regions : List RegionVar}
    (hfresh : S.FreshAbsId absId) :
    ∃ ρ', StateRelEnv S (S.stepTo (S.Ω.pushAbs { absId := absId, regions := regions, vals := [] }) ρ') := by
  obtain ⟨u, hfreshAnon⟩ := S.Ω.exists_fresh_unnamed
  let S₁ := S.stepTo (S.Ω.set (.unnamed u) .unit) (S.ρ.set (anonVar u) (.lit .unit))
  have hstep₁ : StateRelEnv S S₁ :=
    StateRelEnv.anonValue (S_l := S) (u := u) (v := .unit) (hv? := some (.lit .unit)) hfreshAnon rfl (.lit .unit)
  let A₁ : RegionAbs := { absId := absId, regions := regions, vals := [.unit] }
  have hsrc : ToAbsSourceExpr S₁.Ω S₁.ρ u .unit (.val (.lit .unit)) :=
    .bound (by simp [S₁])
  have htoAbs : ToAbsEnv (.val (.lit .unit)) .unit [A₁] (S₁.ρ.erase (anonVar u)) 0 _ :=
    ToAbsEnv.plain absId regions rfl
  have hstep₂ :=
    StateRelEnv.toAbs (S_l := S₁) (u := u)
      (State.set_self S.Ω (.unnamed u) .unit) hsrc htoAbs (by simp)
      (by intro A hA; simp at hA; subst hA; exact hfresh.set (.unnamed u) .unit)
  dsimp only [S₁, EnvState.stepTo] at hstep₂
  rw [State.erase_set_of_none hfreshAnon, State.pushAbsList_singleton] at hstep₂
  let ρ₂ := ((S.ρ.set (anonVar u) (.lit .unit)).erase (anonVar u)).set
    (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit)))
  have hstep₃ :=
    StateRelEnv.absClearValue (S_l := { Ω := S.Ω.pushAbs A₁, ρ := ρ₂ })
      (A := A₁) (v := .unit) (pre := []) (suf := [])
      (State.findAbs?_pushAbs_self_join A₁ hfresh) rfl rfl
      (State.UniqueAbsAt.pushAbs_of_freshAbsId hfresh)
  dsimp only [EnvState.stepTo] at hstep₃
  rw [List.append_nil, State.updateAbsVals_pushAbs_self A₁ [] hfresh] at hstep₃
  exact ⟨ρ₂, StateRelEnv.trans hstep₁ (StateRelEnv.trans hstep₂ hstep₃)⟩

/-- Derived Rule `StateRelEnv.le_intro_empty_absList`:
    Any bundled state `S` can introduce a list of fresh empty region abstractions `As` with
    pairwise distinct `absId`s. -/
theorem StateRelEnv.le_intro_empty_absList {S : EnvState} {As : List RegionAbs}
    (hempty : ∀ A ∈ As, A.vals = [])
    (hnodup : (As.map RegionAbs.absId).Nodup)
    (hfresh : ∀ A ∈ As, S.FreshAbsId A.absId) :
    ∃ ρ', StateRelEnv S (S.stepTo (S.Ω.pushAbsList As) ρ') := by
  induction As generalizing S with
  | nil =>
    rw [State.pushAbsList_nil]
    refine ⟨S.ρ, ?_⟩
    cases S; exact StateRelEnv.refl _
  | cons A As ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    have hA_vals := hempty A List.mem_cons_self
    have hA_eq : ({ absId := A.absId, regions := A.regions, vals := [] } : RegionAbs) = A := by
      cases A; simp_all
    obtain ⟨ρ₁, hstep₁⟩ :=
      StateRelEnv.le_intro_empty_abs (S := S) (regions := A.regions) (hfresh A List.mem_cons_self)
    rw [hA_eq] at hstep₁
    obtain ⟨ρ₂, hstep₂⟩ :=
      ih (S := S.stepTo (S.Ω.pushAbs A) ρ₁)
        (fun B hB => hempty B (List.mem_cons_of_mem A hB)) hnodup.2
        (fun B hB => State.FreshAbsId.pushAbs (hfresh B (List.mem_cons_of_mem A hB))
          (fun hEq => hnodup.1 (hEq ▸ List.mem_map_of_mem hB)))
    rw [State.pushAbsList_cons]
    exact ⟨ρ₂, StateRelEnv.trans hstep₁ hstep₂⟩

private theorem evalVal_of_findSharedLoanVal?_all_eq {Ω₁ Ω₂ : State} {ρ₁ ρ₂ : HLLCEnv}
    (hfind : ∀ ℓ, Ω₂.findSharedLoanVal? ℓ = Ω₁.findSharedLoanVal? ℓ)
    (hsym : ∀ σ, ρ₂.lookup? (symVar σ) = ρ₁.lookup? (symVar σ))
    {z : Val} {out : Option HLLC.Val} (hev : EvalVal Ω₁ ρ₁ z out) :
    EvalVal Ω₂ ρ₂ z out := by
  induction hev with
  | lit l => exact .lit l
  | rawPtr bi off τ => exact .rawPtr bi off τ
  | sym σ τ => rw [← hsym σ]; exact .sym σ τ
  | pair _ _ iha ihb => exact .pair iha ihb
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih
  | borrowShr τ hf _ ih => exact .borrowShr τ ((hfind _).trans hf) ih
  | borrowRes τ hf _ ih => exact .borrowRes τ ((hfind _).trans hf) ih
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ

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
theorem projMarked_vals (m : JoinSide) (A : MarkedRegionAbs) :
    (A.projMarked m).vals = A.vals.filterMap (MarkedVal.projMarked m) := rfl

@[simp]
theorem filterMap_projMarked_map_unmarked (m : JoinSide) (vs : List Val) :
    (vs.map MarkedVal.unmarked).filterMap (MarkedVal.projMarked m) = vs := by
  induction vs <;> simp [*]

@[simp]
theorem filterMap_projMarked_left_map_left (vs : List Val) :
    (vs.map MarkedVal.left).filterMap (MarkedVal.projMarked .left) = vs := by
  induction vs <;> simp [*]

@[simp]
theorem filterMap_projMarked_right_map_left (vs : List Val) :
    (vs.map MarkedVal.left).filterMap (MarkedVal.projMarked .right) = [] := by
  induction vs <;> simp [*]

@[simp]
theorem filterMap_projMarked_left_map_right (vs : List Val) :
    (vs.map MarkedVal.right).filterMap (MarkedVal.projMarked .left) = [] := by
  induction vs <;> simp [*]

@[simp]
theorem filterMap_projMarked_right_map_right (vs : List Val) :
    (vs.map MarkedVal.right).filterMap (MarkedVal.projMarked .right) = vs := by
  induction vs <;> simp [*]

@[simp]
theorem projMarked_right_markLeft (A : RegionAbs) :
    (markLeft A).projMarked .right = { absId := A.absId, regions := A.regions, vals := [] } := by
  simp only [markLeft, projMarked, filterMap_projMarked_right_map_left]

@[simp]
theorem projMarked_left_markRight (A : RegionAbs) :
    (markRight A).projMarked .left = { absId := A.absId, regions := A.regions, vals := [] } := by
  simp only [markRight, projMarked, filterMap_projMarked_left_map_right]

@[simp]
theorem map_absId_map_projMarked (m : JoinSide) (As : List MarkedRegionAbs) :
    (As.map (projMarked m)).map RegionAbs.absId = As.map MarkedRegionAbs.absId := by
  induction As <;> simp [*]

@[simp]
theorem map_absId_map_markLeft (As : List RegionAbs) :
    (As.map markLeft).map MarkedRegionAbs.absId = As.map RegionAbs.absId := by
  induction As <;> simp [markLeft, *]

@[simp]
theorem map_absId_map_markRight (As : List RegionAbs) :
    (As.map markRight).map MarkedRegionAbs.absId = As.map RegionAbs.absId := by
  induction As <;> simp [markRight, *]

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

/-- At most one marked region abstraction in `Ω.abs` has identifier `absId`. -/
def UniqueAbsAt (Ω : MarkedState) (absId : AbsId) : Prop :=
  Ω.abs.countP (fun A => A.absId == absId) ≤ 1

instance (Ω : MarkedState) (absId : AbsId) : Decidable (Ω.UniqueAbsAt absId) :=
  inferInstanceAs (Decidable (_ ≤ 1))

/-- Freshness of an abstraction identifier `absId` in a `MarkedState`. -/
def FreshAbsId (Ω : MarkedState) (absId : AbsId) : Prop :=
  ∀ A ∈ Ω.abs, A.absId ≠ absId

instance (Ω : MarkedState) (absId : AbsId) : Decidable (Ω.FreshAbsId absId) :=
  inferInstanceAs (Decidable (∀ A ∈ Ω.abs, A.absId ≠ absId))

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
  | .lit _ | .rawPtr _ _ _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .ignored _ => Bool.false
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.containsBot
  | .pair v₀ v₁ => v₀.containsBot || v₁.containsBot

/-- Well-formedness of a join hole context (`wf_join_hole Ω[.] v` in Appendix E.1, page 80):
    1. Joining operates outside region abstractions (`h.insideAbs = Bool.false`);
    2. If `h` is inside a shared loan (`h.insideSharedValue = Bool.true`), then `v` contains no `⊥`
       (`v.containsBot = Bool.false`). -/
def WFJoinHole (h : Hole) (v : Val) : Prop :=
  h.insideAbs = Bool.false ∧
  (h.insideSharedValue = Bool.true → v.containsBot = Bool.false)

end LeanDev.LLBCSharp
