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

end State

/-! ## 2. Marked Values, Marked Region Abstractions, and Marked States (Section 5 & Appendix E.1) -/

/-- Branch marker `m ∈ {l, r}` for marked values inside region abstractions (Section 5.1, page 23). -/
inductive JoinSide where
  | left
  | right
  deriving DecidableEq, Repr, Inhabited

namespace JoinSide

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

end MarkedRegionAbs

/-- A state whose region abstractions may contain marked values (Section 5 & Appendix E.1).
    Variable and anonymous environment bindings in `env` are always unmarked (markers only appear
    inside region abstractions). -/
structure MarkedState where
  env : Env
  abs : List MarkedRegionAbs := []

namespace MarkedState

/-- Append a marked region abstraction `A` to `Ω.abs`. -/
def pushAbs (Ω : MarkedState) (A : MarkedRegionAbs) : MarkedState :=
  { Ω with abs := Ω.abs ++ [A] }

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

namespace SLoansIncl

end SLoansIncl

end LeanDev.LLBCSharp
