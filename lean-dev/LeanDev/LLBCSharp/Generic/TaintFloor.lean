import LeanDev.LLBCSharp.Basic.Semantics
import LeanDev.LLBCSharp.Basic.SemanticsDag

/-!
# `noPureShr` Taint-Floor Transport (`Generic/TaintFloor.lean`)

Provides `taintAbsIds ids b Ω` (setting `noPureShr := true` when `b = true` on all
abstractions with `A.absId ∈ ids`) and `taintAllNoPureShr b Ω` (matching `InitSymDag` /
`FinalSymDag` when `ids = Ω.abs.map RegionAbs.absId`), together with structural,
operational, `ReorgCoreI`, `ReorgITreeM`, `StateRelITree`, and `SymEvalStmtITree`
transport lemmas.
-/

namespace LeanDev.LLBCSharp.Generic

open LeanDev.LLBCSharp
open LeanDev.ITree

/-! ## Section 1: Definitions & State Mutator / Predicate Preservation -/

/-- Lift `A.noPureShr` to `A.noPureShr || b` on non-`'static` abstractions, leaving `A`
    unchanged when `A.isStatic` (or `A.regions.contains staticRegion`). -/
def taintAbsNoPureShr (b : Bool) (A : RegionAbs) : RegionAbs :=
  { A with noPureShr := A.noPureShr || (b && !A.regions.contains staticRegion) }

/-- Lift `A.noPureShr` to `true` when `b = true` and `ids.contains A.absId`. -/
def taintAbsOf (ids : List AbsId) (b : Bool) (A : RegionAbs) : RegionAbs :=
  if b && ids.contains A.absId then taintAbsNoPureShr true A else A

/-- Taint `noPureShr := true` on all abstractions whose `absId ∈ ids` when `b = true`. -/
def taintAbsIds (ids : List AbsId) (b : Bool) (Ω : State) : State :=
  if b then { Ω with abs := Ω.abs.map (taintAbsOf ids true) } else Ω

/-- Taint `noPureShr := true` on every abstraction in `Ω.abs` when `b = true`. -/
def taintAllNoPureShr (b : Bool) (Ω : State) : State :=
  if b then { Ω with abs := Ω.abs.map (taintAbsNoPureShr true) } else Ω

@[simp] theorem taintAbsNoPureShr_false (A : RegionAbs) : taintAbsNoPureShr false A = A := by
  cases A; simp [taintAbsNoPureShr]

@[simp] theorem taintAbsOf_false (ids : List AbsId) (A : RegionAbs) : taintAbsOf ids false A = A := rfl

@[simp] theorem taintAbsIds_false (ids : List AbsId) (Ω : State) : taintAbsIds ids false Ω = Ω := rfl

theorem taintAbsIds_true (ids : List AbsId) (Ω : State) :
    taintAbsIds ids true Ω = { Ω with abs := Ω.abs.map (taintAbsOf ids true) } := rfl

@[simp] theorem taintAllNoPureShr_false (Ω : State) : taintAllNoPureShr false Ω = Ω := rfl

theorem taintAllNoPureShr_true (Ω : State) :
    taintAllNoPureShr true Ω = { Ω with abs := Ω.abs.map (taintAbsNoPureShr true) } := rfl

@[simp] theorem taintAbsOf_absId (ids : List AbsId) (b : Bool) (A : RegionAbs) :
    (taintAbsOf ids b A).absId = A.absId := by
  dsimp only [taintAbsOf, taintAbsNoPureShr]; split <;> rfl

@[simp] theorem taintAbsOf_regions (ids : List AbsId) (b : Bool) (A : RegionAbs) :
    (taintAbsOf ids b A).regions = A.regions := by
  dsimp only [taintAbsOf, taintAbsNoPureShr]; split <;> rfl

@[simp] theorem taintAbsOf_vals (ids : List AbsId) (b : Bool) (A : RegionAbs) :
    (taintAbsOf ids b A).vals = A.vals := by
  dsimp only [taintAbsOf, taintAbsNoPureShr]; split <;> rfl

@[simp] theorem taintAbsOf_projs (ids : List AbsId) (b : Bool) (A : RegionAbs) :
    (taintAbsOf ids b A).projs = A.projs := by
  dsimp only [taintAbsOf, taintAbsNoPureShr]; split <;> rfl

@[simp] theorem taintAbsOf_waitsOn (ids : List AbsId) (b : Bool) (A : RegionAbs) :
    (taintAbsOf ids b A).waitsOn = A.waitsOn := by
  dsimp only [taintAbsOf, taintAbsNoPureShr]; split <;> rfl

@[simp] theorem taintAbsOf_edgeOutTys (ids : List AbsId) (b : Bool) (A : RegionAbs) :
    (taintAbsOf ids b A).edgeOutTys = A.edgeOutTys := by
  dsimp only [taintAbsOf, taintAbsNoPureShr]; split <;> rfl

@[simp] theorem taintAbsOf_noPureShr (ids : List AbsId) (b : Bool) (A : RegionAbs) :
    (taintAbsOf ids b A).noPureShr =
      (A.noPureShr || (b && !A.regions.contains staticRegion && ids.contains A.absId)) := by
  dsimp only [taintAbsOf, taintAbsNoPureShr]
  cases b <;> cases A.regions.contains staticRegion <;> cases ids.contains A.absId <;> simp

@[simp] theorem taintAbsNoPureShr_isStatic (b : Bool) (A : RegionAbs) :
    (taintAbsNoPureShr b A).isStatic = A.isStatic := rfl

@[simp] theorem taintAbsOf_isStatic (ids : List AbsId) (b : Bool) (A : RegionAbs) :
    (taintAbsOf ids b A).isStatic = A.isStatic := by
  dsimp only [taintAbsOf, taintAbsNoPureShr]; split <;> rfl

theorem taintAbsNoPureShr_of_containsStatic (b : Bool) {A : RegionAbs}
    (h : A.regions.contains staticRegion = Bool.true) :
    taintAbsNoPureShr b A = A := by
  dsimp only [taintAbsNoPureShr]
  rw [h]
  cases A; simp

@[simp] theorem taintAbsNoPureShr_of_isStatic (b : Bool) {A : RegionAbs}
    (h : A.isStatic = Bool.true) :
    taintAbsNoPureShr b A = A := by
  apply taintAbsNoPureShr_of_containsStatic
  rw [(RegionAbs.isStatic_iff A).mp h]; simp

@[simp] theorem taintAbsOf_of_isStatic (ids : List AbsId) (b : Bool) {A : RegionAbs}
    (h : A.isStatic = Bool.true) :
    taintAbsOf ids b A = A := by
  dsimp only [taintAbsOf]
  split
  · exact taintAbsNoPureShr_of_isStatic true h
  · rfl

@[simp] theorem map_taintAbsNoPureShr_mkStaticOutAbs (b : Bool) (id : AbsId) (vals : List Val) :
    (mkStaticOutAbs id vals).map (taintAbsNoPureShr b) = mkStaticOutAbs id vals := by
  cases vals <;> simp [mkStaticOutAbs, taintAbsNoPureShr]

theorem taintAbsOf_not_mem {ids : List AbsId} (b : Bool) {A : RegionAbs} (h : A.absId ∉ ids) :
    taintAbsOf ids b A = A := by
  have hc : ids.contains A.absId = false := Bool.eq_false_iff.mpr (by simpa using h)
  dsimp only [taintAbsOf]; rw [hc, Bool.and_false]; rfl

theorem taintAbsOf_mem_true {ids : List AbsId} {A : RegionAbs} (h : A.absId ∈ ids) :
    taintAbsOf ids true A = taintAbsNoPureShr true A := by
  have hc : ids.contains A.absId = true := List.contains_iff_mem.mpr h
  dsimp only [taintAbsOf]; rw [hc]; rfl

theorem taintAbsIds_eq_taintAllNoPureShr_of_subset {ids : List AbsId} (b : Bool) {Ω : State}
    (hsub : ∀ A ∈ Ω.abs, A.absId ∈ ids) :
    taintAbsIds ids b Ω = taintAllNoPureShr b Ω := by
  cases b
  · rfl
  · rcases Ω with ⟨env, abs⟩
    dsimp only [taintAbsIds_true, taintAllNoPureShr_true]
    congr 1
    exact List.map_congr_left fun A hA => taintAbsOf_mem_true (hsub A hA)

theorem taintAbsIds_eq_taintAllNoPureShr_of_nonStatic_subset {ids : List AbsId} (b : Bool) {Ω : State}
    (hsub : ∀ A ∈ Ω.abs, A.isStatic = Bool.false → A.absId ∈ ids) :
    taintAbsIds ids b Ω = taintAllNoPureShr b Ω := by
  cases b
  · rfl
  · rcases Ω with ⟨env, abs⟩
    dsimp only [taintAbsIds_true, taintAllNoPureShr_true]
    congr 1
    refine List.map_congr_left fun A hA => ?_
    cases hs : A.isStatic with
    | false => exact taintAbsOf_mem_true (hsub A hA hs)
    | true => rw [taintAbsOf_of_isStatic _ _ hs, taintAbsNoPureShr_of_isStatic _ hs]

@[simp] theorem taintAbsIds_env (ids : List AbsId) (b : Bool) (Ω : State) :
    (taintAbsIds ids b Ω).env = Ω.env := by
  cases b <;> rfl

@[simp] theorem taintAbsIds_apply (ids : List AbsId) (b : Bool) (Ω : State) (id : Ident) :
    (taintAbsIds ids b Ω) id = Ω id := by
  cases b <;> rfl

@[simp] theorem taintAbsIds_get? (ids : List AbsId) (b : Bool) (Ω : State) (id : Ident) :
    (taintAbsIds ids b Ω).get? id = Ω.get? id := by
  cases b <;> rfl

@[simp] theorem taintAbsIds_abs_map_absId (ids : List AbsId) (b : Bool) (Ω : State) :
    (taintAbsIds ids b Ω).abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
  cases b
  · rfl
  · simp [taintAbsIds_true, List.map_map, Function.comp_def]

theorem taintAbsIds_abs (ids : List AbsId) (b : Bool) (Ω : State) :
    (taintAbsIds ids b Ω).abs = Ω.abs.map (taintAbsOf ids b) := by
  cases b
  · have h : taintAbsOf ids false = id := funext fun _ => rfl
    rw [h, List.map_id]; rfl
  · rfl

theorem taintAbsIds_set (ids : List AbsId) (b : Bool) (Ω : State) (id : Ident) (v : Val) :
    taintAbsIds ids b (Ω.set id v) = (taintAbsIds ids b Ω).set id v := by
  cases b <;> rfl

theorem taintAbsIds_erase (ids : List AbsId) (b : Bool) (Ω : State) (id : Ident) :
    taintAbsIds ids b (Ω.erase id) = (taintAbsIds ids b Ω).erase id := by
  cases b <;> rfl

theorem taintAbsIds_findAbs? (ids : List AbsId) (b : Bool) (Ω : State) (aid : AbsId) :
    (taintAbsIds ids b Ω).findAbs? aid = (Ω.findAbs? aid).map (taintAbsOf ids b) := by
  cases b
  · have h : taintAbsOf ids false = id := funext fun _ => rfl
    rw [h, Option.map_id]; rfl
  · dsimp only [taintAbsIds_true, State.findAbs?]
    induction Ω.abs with
    | nil => rfl
    | cons B Bs ih =>
      simp only [List.map_cons, List.find?_cons, taintAbsOf_absId]
      cases B.absId == aid <;> simp [ih]

theorem taintAbsIds_uniqueAbsAt (ids : List AbsId) (b : Bool) (Ω : State) (aid : AbsId) :
    (taintAbsIds ids b Ω).UniqueAbsAt aid ↔ Ω.UniqueAbsAt aid := by
  cases b
  · rfl
  · simp [State.UniqueAbsAt, taintAbsIds_true, List.countP_map, Function.comp_def]

theorem taintAbsIds_lookup (ids : List AbsId) (b : Bool) (Ω : State) (h : Hole) :
    (taintAbsIds ids b Ω).lookup h = Ω.lookup h := by
  cases b
  · rfl
  · induction h with
    | id _ => rfl
    | abs aid idx =>
      simp only [State.lookup, taintAbsIds_findAbs?]
      cases Ω.findAbs? aid <;> simp
    | step h s ih =>
      cases s <;> simp only [State.lookup, ih]

theorem taintAbsIds_update_abs (ids : List AbsId) (b : Bool) (Ω : State) (aid : AbsId) (idx : Nat) (w : Val) :
    (taintAbsIds ids b Ω).update (.abs aid idx) w =
      (Ω.update (.abs aid idx) w).map (taintAbsIds ids b) := by
  cases b
  · have h : taintAbsIds ids false = id := funext fun _ => rfl
    rw [h, Option.map_id]; rfl
  · simp only [State.update, taintAbsIds_findAbs?]
    cases hf : Ω.findAbs? aid with
    | none => rfl
    | some A =>
      have hlen : (taintAbsOf ids true A).vals.length = A.vals.length := by simp
      dsimp only [Option.map_some]
      rw [hlen]
      split
      · simp only [Option.map_some, taintAbsIds_true, State.updateAbsVals, taintAbsOf_vals]
        rcases Ω with ⟨env, abs⟩
        simp only [List.map_map, Function.comp_def]
        congr 2
        apply List.map_congr_left
        intro B _
        by_cases heq : B.absId = aid
        · by_cases hc : aid ∈ ids <;>
            simp [taintAbsOf, taintAbsNoPureShr, heq, hc]
        · simp [heq]
      · rfl

theorem taintAbsIds_update (ids : List AbsId) (b : Bool) (Ω : State) (h : Hole) (w : Val) :
    (taintAbsIds ids b Ω).update h w = (Ω.update h w).map (taintAbsIds ids b) := by
  cases b
  · have h : taintAbsIds ids false = id := funext fun _ => rfl
    rw [h, Option.map_id]; rfl
  · induction h generalizing w with
    | id id' => rfl
    | abs aid idx => exact taintAbsIds_update_abs ids true Ω aid idx w
    | step h' s ih =>
      cases s <;> simp only [State.update, taintAbsIds_lookup] <;>
        cases Ω.lookup h' <;> simp [ih] <;> rename_i v <;> cases v <;> simp

theorem taintAbsIds_uniqueAbsIn (ids : List AbsId) (b : Bool) (Ω : State) (h : Hole) :
    h.UniqueAbsIn (taintAbsIds ids b Ω) ↔ h.UniqueAbsIn Ω := by
  dsimp only [Hole.UniqueAbsIn]
  cases h.absId?
  · rfl
  · exact taintAbsIds_uniqueAbsAt ids b Ω _

theorem taintAbsIds_freshSym (ids : List AbsId) (b : Bool) (Ω : State) (σ : SymId) :
    (taintAbsIds ids b Ω).FreshSym σ ↔ Ω.FreshSym σ := by
  cases b
  · rfl
  · have h1 : ∀ A : RegionAbs, (taintAbsOf ids true A).containsSym σ = A.containsSym σ := fun A => by
      dsimp only [RegionAbs.containsSym, RegionAbs.containsValsSym, RegionAbs.containsProjsSym]
      rw [taintAbsOf_vals, taintAbsOf_projs]
    simp only [State.FreshSym, State.containsSym, taintAbsIds_true]
    constructor <;> intro h hsym <;> apply h <;> rcases hsym with ⟨id, v, hv⟩ | ⟨A, hA, hsymA⟩
    · exact Or.inl ⟨id, v, hv⟩
    · exact Or.inr ⟨taintAbsOf ids true A, List.mem_map.mpr ⟨A, hA, rfl⟩, (h1 A).symm ▸ hsymA⟩
    · exact Or.inl ⟨id, v, hv⟩
    · rcases List.mem_map.mp hA with ⟨A₀, hA₀, rfl⟩
      exact Or.inr ⟨A₀, hA₀, (h1 A₀) ▸ hsymA⟩

theorem taintAbsIds_freshLoan (ids : List AbsId) (b : Bool) (Ω : State) (ℓ : LLBC.Loan) :
    (taintAbsIds ids b Ω).FreshLoan ℓ ↔ Ω.FreshLoan ℓ := by
  cases b
  · rfl
  · have h1 : ∀ A : RegionAbs, (taintAbsOf ids true A).containsLoan ℓ = A.containsLoan ℓ := fun A => by
      dsimp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, RegionAbs.containsProjsLoan]
      rw [taintAbsOf_vals, taintAbsOf_projs]
    simp only [State.FreshLoan, State.containsLoan, taintAbsIds_true]
    constructor <;> intro h hln <;> apply h <;> rcases hln with ⟨id, v, hv⟩ | ⟨A, hA, hlnA⟩
    · exact Or.inl ⟨id, v, hv⟩
    · exact Or.inr ⟨taintAbsOf ids true A, List.mem_map.mpr ⟨A, hA, rfl⟩, (h1 A).symm ▸ hlnA⟩
    · exact Or.inl ⟨id, v, hv⟩
    · rcases List.mem_map.mp hA with ⟨A₀, hA₀, rfl⟩
      exact Or.inr ⟨A₀, hA₀, (h1 A₀) ▸ hlnA⟩

theorem taintAbsIds_freshAbsId (ids : List AbsId) (b : Bool) (Ω : State) (aid : AbsId) :
    (taintAbsIds ids b Ω).FreshAbsId aid ↔ Ω.FreshAbsId aid := by
  cases b
  · rfl
  · simp only [State.FreshAbsId, State.containsAbsId, taintAbsIds_true]
    constructor <;> intro h hm <;> apply h <;> rcases hm with ⟨A, hA, hEq⟩
    · exact ⟨taintAbsOf ids true A, List.mem_map.mpr ⟨A, hA, rfl⟩, by simpa using hEq⟩
    · rcases List.mem_map.mp hA with ⟨A₀, hA₀, rfl⟩
      exact ⟨A₀, hA₀, by simpa using hEq⟩

theorem taintAbsIds_containsBorrowShrRes (ids : List AbsId) (b : Bool) (Ω : State) (ℓ : LLBC.Loan) :
    (taintAbsIds ids b Ω).containsBorrowShrRes ℓ ↔ Ω.containsBorrowShrRes ℓ := by
  cases b
  · rfl
  · simp only [State.containsBorrowShrRes, taintAbsIds_true]
    constructor <;> rintro (⟨id, v, hv, hb⟩ | ⟨A, hA, hb⟩)
    · exact Or.inl ⟨id, v, hv, hb⟩
    · rcases List.mem_map.mp hA with ⟨A₀, hA₀, rfl⟩
      exact Or.inr ⟨A₀, hA₀, by simpa [RegionAbs.containsBorrowShrRes] using hb⟩
    · exact Or.inl ⟨id, v, hv, hb⟩
    · exact Or.inr ⟨taintAbsOf ids true A, List.mem_map.mpr ⟨A, hA, rfl⟩,
        by simpa [RegionAbs.containsBorrowShrRes] using hb⟩

theorem taintAbsIds_containsBorrowRes (ids : List AbsId) (b : Bool) (Ω : State) (ℓ : LLBC.Loan) :
    (taintAbsIds ids b Ω).containsBorrowRes ℓ ↔ Ω.containsBorrowRes ℓ := by
  cases b
  · rfl
  · simp only [State.containsBorrowRes, taintAbsIds_true]
    constructor <;> rintro (⟨id, v, hv, hb⟩ | ⟨A, hA, hb⟩)
    · exact Or.inl ⟨id, v, hv, hb⟩
    · rcases List.mem_map.mp hA with ⟨A₀, hA₀, rfl⟩
      exact Or.inr ⟨A₀, hA₀, by simpa [RegionAbs.containsBorrowRes] using hb⟩
    · exact Or.inl ⟨id, v, hv, hb⟩
    · exact Or.inr ⟨taintAbsOf ids true A, List.mem_map.mpr ⟨A, hA, rfl⟩,
        by simpa [RegionAbs.containsBorrowRes] using hb⟩

@[simp] theorem taintAbsIds_insideStaticAbs (ids : List AbsId) (b : Bool) (Ω : State) (h : Hole) :
    h.insideStaticAbs (taintAbsIds ids b Ω) = h.insideStaticAbs Ω := by
  dsimp only [Hole.insideStaticAbs]
  cases h.absId? with
  | none => rfl
  | some aid =>
    simp only [Option.bind_some, taintAbsIds_findAbs?]
    cases Ω.findAbs? aid <;> simp

theorem taintAbsIds_containsLoanShr (ids : List AbsId) (b : Bool) (Ω : State) (ℓ : LLBC.Loan) :
    (taintAbsIds ids b Ω).containsLoanShr ℓ ↔ Ω.containsLoanShr ℓ := by
  cases b
  · rfl
  · simp only [State.containsLoanShr, taintAbsIds_true]
    constructor <;> rintro (⟨id, v, hv, hb⟩ | ⟨A, hA, hb⟩)
    · exact Or.inl ⟨id, v, hv, hb⟩
    · rcases List.mem_map.mp hA with ⟨A₀, hA₀, rfl⟩
      exact Or.inr ⟨A₀, hA₀, by simpa [RegionAbs.containsLoanShr] using hb⟩
    · exact Or.inl ⟨id, v, hv, hb⟩
    · exact Or.inr ⟨taintAbsOf ids true A, List.mem_map.mpr ⟨A, hA, rfl⟩,
        by simpa [RegionAbs.containsLoanShr] using hb⟩

theorem taintAbsIds_containsLoanMut (ids : List AbsId) (b : Bool) (Ω : State) (ℓ : LLBC.Loan) :
    (taintAbsIds ids b Ω).containsLoanMut ℓ ↔ Ω.containsLoanMut ℓ := by
  cases b
  · rfl
  · simp only [State.containsLoanMut, taintAbsIds_true]
    constructor <;> rintro (⟨id, v, hv, hb⟩ | ⟨A, hA, hb⟩)
    · exact Or.inl ⟨id, v, hv, hb⟩
    · rcases List.mem_map.mp hA with ⟨A₀, hA₀, rfl⟩
      exact Or.inr ⟨A₀, hA₀, by simpa [RegionAbs.containsLoanMut] using hb⟩
    · exact Or.inl ⟨id, v, hv, hb⟩
    · exact Or.inr ⟨taintAbsOf ids true A, List.mem_map.mpr ⟨A, hA, rfl⟩,
        by simpa [RegionAbs.containsLoanMut] using hb⟩

theorem taintAbsIds_containsBorrowMut (ids : List AbsId) (b : Bool) (Ω : State) (ℓ : LLBC.Loan) :
    (taintAbsIds ids b Ω).containsBorrowMut ℓ ↔ Ω.containsBorrowMut ℓ := by
  cases b
  · rfl
  · simp only [State.containsBorrowMut, taintAbsIds_true]
    constructor <;> rintro (⟨id, v, hv, hb⟩ | ⟨A, hA, hb⟩)
    · exact Or.inl ⟨id, v, hv, hb⟩
    · rcases List.mem_map.mp hA with ⟨A₀, hA₀, rfl⟩
      exact Or.inr ⟨A₀, hA₀, by simpa [RegionAbs.containsBorrowMut] using hb⟩
    · exact Or.inl ⟨id, v, hv, hb⟩
    · exact Or.inr ⟨taintAbsOf ids true A, List.mem_map.mpr ⟨A, hA, rfl⟩,
        by simpa [RegionAbs.containsBorrowMut] using hb⟩

theorem taintAbsIds_containsSymBInVals (ids : List AbsId) (b : Bool) (Ω : State) (σ : SymId) :
    (taintAbsIds ids b Ω).containsSymBInVals σ ↔ Ω.containsSymBInVals σ := by
  cases b
  · rfl
  · simp only [State.containsSymBInVals, taintAbsIds_true]
    constructor <;> rintro (⟨id, v, hv, hb⟩ | ⟨A, hA, hb⟩)
    · exact Or.inl ⟨id, v, hv, hb⟩
    · rcases List.mem_map.mp hA with ⟨A₀, hA₀, rfl⟩
      exact Or.inr ⟨A₀, hA₀, by simpa [RegionAbs.containsBorrowShrRes] using hb⟩
    · exact Or.inl ⟨id, v, hv, hb⟩
    · exact Or.inr ⟨taintAbsOf ids true A, List.mem_map.mpr ⟨A, hA, rfl⟩,
        by simpa [RegionAbs.containsBorrowShrRes] using hb⟩

theorem taintAbsIds_hasValsSym (ids : List AbsId) (b : Bool) (Ω : State) (σ : SymId) :
    (taintAbsIds ids b Ω).hasValsSym σ = Ω.hasValsSym σ := by
  cases b
  · rfl
  · dsimp only [State.hasValsSym, taintAbsIds_true]
    congr 1
    induction Ω.abs with
    | nil => rfl
    | cons A As ih =>
      simp only [List.map_cons, List.any_cons]
      have hA : RegionAbs.containsValsSym σ (taintAbsOf ids true A) =
          RegionAbs.containsValsSym σ A := by
        dsimp only [RegionAbs.containsValsSym]; rw [taintAbsOf_vals]
      rw [hA, ih]

theorem taintAbsIds_containsSym (ids : List AbsId) (b : Bool) (Ω : State) (σ : SymId) :
    (taintAbsIds ids b Ω).containsSym σ ↔ Ω.containsSym σ := by
  have h := taintAbsIds_freshSym ids b Ω σ
  simp only [State.FreshSym] at h
  by_cases h1 : (taintAbsIds ids b Ω).containsSym σ <;>
    by_cases h2 : Ω.containsSym σ <;> simp_all

theorem taintAbsIds_atMostOneBorrowMut (ids : List AbsId) (b : Bool) (Ω : State) (ℓ : LLBC.Loan) :
    (taintAbsIds ids b Ω).AtMostOneBorrowMut ℓ ↔ Ω.AtMostOneBorrowMut ℓ := by
  cases b
  · rfl
  · have hcnt : (taintAbsIds ids true Ω).absCountBorrowMut ℓ = Ω.absCountBorrowMut ℓ := by
      dsimp only [State.absCountBorrowMut, taintAbsIds_true]
      induction Ω.abs with
      | nil => rfl
      | cons A As ih =>
        simp only [List.map_cons, List.sum_cons]
        have hA : (taintAbsOf ids true A).countBorrowMut ℓ = A.countBorrowMut ℓ := by
          dsimp only [RegionAbs.countBorrowMut]; rw [taintAbsOf_vals]
        rw [hA, ih]
    simp only [State.AtMostOneBorrowMut, taintAbsIds_get?, hcnt]

theorem taintAbsIds_validSubstLoan (ids : List AbsId) (b : Bool) (Ω : State) (ℓ : LLBC.Loan) :
    (taintAbsIds ids b Ω).ValidSubstLoan ℓ ↔ Ω.ValidSubstLoan ℓ := by
  simp only [State.ValidSubstLoan, taintAbsIds_containsLoanMut, taintAbsIds_atMostOneBorrowMut,
    taintAbsIds_containsLoanShr, taintAbsIds_containsBorrowShrRes, taintAbsIds_containsBorrowMut]

theorem taintAbsIds_envTypesPreserved (ids : List AbsId) (b : Bool) (Ω₁ Ω₂ : State) :
    (taintAbsIds ids b Ω₁).envTypesPreserved (taintAbsIds ids b Ω₂) = Ω₁.envTypesPreserved Ω₂ := by
  cases b <;> rfl

theorem taintAbsIds_pushAbs (ids : List AbsId) (b : Bool) (Ω : State) {A : RegionAbs}
    (hnin : A.absId ∉ ids) :
    taintAbsIds ids b (Ω.pushAbs A) = (taintAbsIds ids b Ω).pushAbs A := by
  cases b
  · rfl
  · rcases Ω with ⟨env, abs⟩
    simp [taintAbsIds_true, State.pushAbs, taintAbsOf_not_mem true hnin]

theorem taintAbsIds_pushAbsList (ids : List AbsId) (b : Bool) (Ω : State) {As : List RegionAbs}
    (hnin : ∀ A ∈ As, A.absId ∉ ids) :
    taintAbsIds ids b (Ω.pushAbsList As) = (taintAbsIds ids b Ω).pushAbsList As := by
  cases b
  · rfl
  · rcases Ω with ⟨env, abs⟩
    simp only [taintAbsIds_true, State.pushAbsList, List.map_append, State.mk.injEq, true_and]
    congr 1
    exact (List.map_congr_left fun A hA => taintAbsOf_not_mem true (hnin A hA)).trans (List.map_id' As)

theorem taintAbsIds_removeAbs (ids : List AbsId) (b : Bool) (Ω : State) (aid : AbsId) :
    taintAbsIds ids b (Ω.removeAbs aid) = (taintAbsIds ids b Ω).removeAbs aid := by
  cases b
  · rfl
  · rcases Ω with ⟨env, abs⟩
    simp only [taintAbsIds_true, State.removeAbs, State.mk.injEq, true_and]
    induction abs with
    | nil => rfl
    | cons B Bs ih =>
      simp only [List.filter_cons, List.map_cons, taintAbsOf_absId]
      cases B.absId != aid <;> simp [ih]

theorem taintAbsIds_removeWaitsOnAll (ids : List AbsId) (b : Bool) (Ω : State) (aid : AbsId) :
    taintAbsIds ids b (Ω.removeWaitsOnAll aid) = (taintAbsIds ids b Ω).removeWaitsOnAll aid := by
  cases b
  · rfl
  · rcases Ω with ⟨env, abs⟩
    dsimp only [taintAbsIds_true, State.removeWaitsOnAll]
    simp only [State.mk.injEq, true_and, List.map_map, Function.comp_def]
    apply List.map_congr_left; intro A _
    dsimp only [RegionAbs.removeWaitsOn]
    by_cases hc : A.absId ∈ ids <;> simp [taintAbsOf, taintAbsNoPureShr, hc]

theorem taintAbsIds_rewriteWaitsOnAll (ids : List AbsId) (b : Bool) (Ω : State) (a_new a_old : AbsId) :
    taintAbsIds ids b (Ω.rewriteWaitsOnAll a_new a_old) =
      (taintAbsIds ids b Ω).rewriteWaitsOnAll a_new a_old := by
  cases b
  · rfl
  · rcases Ω with ⟨env, abs⟩
    dsimp only [taintAbsIds_true, State.rewriteWaitsOnAll]
    simp only [State.mk.injEq, true_and, List.map_map, Function.comp_def]
    apply List.map_congr_left; intro A _
    dsimp only [RegionAbs.rewriteWaitsOn]
    by_cases hc : A.absId ∈ ids <;> simp [taintAbsOf, taintAbsNoPureShr, hc]

theorem taintAbsIds_updateAbs (ids : List AbsId) (b : Bool) (Ω : State) (aid : AbsId)
    (vals' : List Val) (projs' : List AbsProj) :
    taintAbsIds ids b (Ω.updateAbs aid vals' projs') =
      (taintAbsIds ids b Ω).updateAbs aid vals' projs' := by
  cases b
  · rfl
  · rcases Ω with ⟨env, abs⟩
    dsimp only [taintAbsIds_true, State.updateAbs]
    simp only [State.mk.injEq, true_and, List.map_map, Function.comp_def]
    apply List.map_congr_left; intro A _
    by_cases heq : A.absId = aid
    · by_cases hc : aid ∈ ids <;>
        simp [taintAbsOf, taintAbsNoPureShr, heq, hc]
    · simp [heq]

theorem taintAbsIds_updateAbsVals (ids : List AbsId) (b : Bool) (Ω : State) (aid : AbsId)
    (vals' : List Val) :
    taintAbsIds ids b (Ω.updateAbsVals aid vals') =
      (taintAbsIds ids b Ω).updateAbsVals aid vals' := by
  cases b
  · rfl
  · rcases Ω with ⟨env, abs⟩
    dsimp only [taintAbsIds_true, State.updateAbsVals]
    simp only [State.mk.injEq, true_and, List.map_map, Function.comp_def]
    apply List.map_congr_left; intro A _
    by_cases heq : A.absId = aid
    · by_cases hc : aid ∈ ids <;>
        simp [taintAbsOf, taintAbsNoPureShr, heq, hc]
    · simp [heq]

theorem taintAbsIds_updateAbsProjs (ids : List AbsId) (b : Bool) (Ω : State) (aid : AbsId)
    (projs' : List AbsProj) :
    taintAbsIds ids b (Ω.updateAbsProjs aid projs') =
      (taintAbsIds ids b Ω).updateAbsProjs aid projs' := by
  cases b
  · rfl
  · rcases Ω with ⟨env, abs⟩
    dsimp only [taintAbsIds_true, State.updateAbsProjs]
    simp only [State.mk.injEq, true_and, List.map_map, Function.comp_def]
    apply List.map_congr_left; intro A _
    by_cases heq : A.absId = aid
    · by_cases hc : aid ∈ ids <;>
        simp [taintAbsOf, taintAbsNoPureShr, heq, hc]
    · simp [heq]

private theorem eq_of_findAbs?_of_uniqueAbsAt {Ω : State} {aid : AbsId} {A B : RegionAbs}
    (hfind : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hB : B ∈ Ω.abs) (hid : B.absId = aid) : B = A := by
  rcases Ω with ⟨_, abs⟩
  dsimp only [State.findAbs?, State.UniqueAbsAt] at hfind huniq hB
  induction abs with
  | nil => simp at hfind
  | cons C Cs ih =>
    simp only [List.find?_cons, List.countP_cons] at hfind huniq
    by_cases hC : C.absId == aid
    · simp only [hC, ↓reduceIte, Option.some.injEq] at hfind huniq
      subst hfind
      rcases List.mem_cons.mp hB with rfl | hB_tl
      · rfl
      · have hcnt : List.countP (fun X => X.absId == aid) Cs = 0 := by omega
        have hf : (B.absId == aid) = Bool.false :=
          (List.countP_eq_zero.mp hcnt) B hB_tl |> Bool.eq_false_iff.mpr
        simp [hid] at hf
    · simp only [hC, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hfind huniq
      rcases List.mem_cons.mp hB with rfl | hB_tl
      · simp [hid] at hC
      · exact ih hfind huniq hB_tl

theorem taintAbsIds_updateAbsNoPureShr_mem_true {ids : List AbsId} (Ω : State) {aid : AbsId}
    (hm : aid ∈ ids) (nps : Bool)
    (hnoStatic : ∀ A ∈ Ω.abs, A.absId = aid → A.regions.contains staticRegion = Bool.false) :
    taintAbsIds ids true (Ω.updateAbsNoPureShr aid nps) = taintAbsIds ids true Ω := by
  rcases Ω with ⟨env, abs⟩
  dsimp only [taintAbsIds_true, State.updateAbsNoPureShr]
  simp only [State.mk.injEq, true_and, List.map_map, Function.comp_def]
  apply List.map_congr_left; intro A hA
  by_cases heq : A.absId = aid
  · have hns : staticRegion ∉ A.regions := by
      have hf := hnoStatic A hA heq
      simpa using hf
    simp [taintAbsOf, taintAbsNoPureShr, heq, hm, hns]
  · simp [heq]

theorem taintAbsIds_updateAbsNoPureShr_not_mem (ids : List AbsId) (b : Bool) (Ω : State) {aid : AbsId}
    (hnin : aid ∉ ids) (nps : Bool) :
    taintAbsIds ids b (Ω.updateAbsNoPureShr aid nps) =
      (taintAbsIds ids b Ω).updateAbsNoPureShr aid nps := by
  cases b
  · rfl
  · rcases Ω with ⟨env, abs⟩
    dsimp only [taintAbsIds_true, State.updateAbsNoPureShr]
    simp only [State.mk.injEq, true_and, List.map_map, Function.comp_def]
    apply List.map_congr_left; intro A _
    by_cases heq : A.absId = aid
    · simp [taintAbsOf, heq, hnin]
    · simp [heq]

theorem taintAbsIds_updateAbsNoPureShr_splitPending (ids : List AbsId) (b : Bool) (Ω : State)
    {aid : AbsId} {A_pipe : RegionAbs} (hfind : Ω.findAbs? aid = some A_pipe)
    (huniq : Ω.UniqueAbsAt aid)
    (R_reg : List RegionVar) (v_gb : Val) :
    taintAbsIds ids b (Ω.updateAbsNoPureShr aid (A_pipe.noPureShr || !noShrPipeSymB R_reg v_gb)) =
      (taintAbsIds ids b Ω).updateAbsNoPureShr aid
        ((taintAbsOf ids b A_pipe).noPureShr || !noShrPipeSymB R_reg v_gb) := by
  cases b
  · rfl
  · have huniq' := huniq
    rcases Ω with ⟨env, abs⟩
    dsimp only [taintAbsIds_true, State.updateAbsNoPureShr]
    simp only [State.mk.injEq, true_and, List.map_map, Function.comp_def]
    apply List.map_congr_left; intro A hA
    by_cases heq : A.absId = aid
    · have hEqA := eq_of_findAbs?_of_uniqueAbsAt hfind huniq' hA heq
      subst hEqA; subst heq
      by_cases hm : A.absId ∈ ids <;>
        by_cases hs : staticRegion ∈ A.regions <;>
        cases hn : A.noPureShr <;>
        simp [taintAbsOf, taintAbsNoPureShr, hm, hs, hn]
    · simp [heq]

theorem taintAbsIds_updateAbsListMulti (ids : List AbsId) (b : Bool) (Ω : State)
    (targets : List SplitPendingTarget) (v_gb : Val) (τ_in : Ty) :
    taintAbsIds ids b (updateAbsListMulti Ω targets v_gb τ_in) =
      updateAbsListMulti (taintAbsIds ids b Ω) targets v_gb τ_in := by
  cases b
  · rfl
  · rcases Ω with ⟨env, abs⟩
    dsimp only [taintAbsIds_true, updateAbsListMulti]
    simp only [State.mk.injEq, true_and, List.map_map, Function.comp_def]
    apply List.map_congr_left; intro B _
    simp only [taintAbsOf_absId, taintAbsOf_vals, taintAbsOf_regions,
      taintAbsOf_waitsOn, taintAbsOf_edgeOutTys]
    cases targets.find? (fun t => t.pipeId == B.absId) with
    | none => rfl
    | some t =>
      by_cases hc : B.absId ∈ ids <;>
        by_cases hs : staticRegion ∈ B.regions <;>
        cases hn : B.noPureShr <;>
        simp [taintAbsOf, taintAbsNoPureShr, hc, hs, hn]

/-! ## Section 1b: Additional `State`, `RegionAbs`, and ITree Helper Commutation -/

section ExtraMutators

@[simp] theorem taintAbsOf_inSlotData (ids : List AbsId) (b : Bool) (A : RegionAbs) :
    (taintAbsOf ids b A).inSlotData = A.inSlotData := by
  dsimp only [taintAbsOf, taintAbsNoPureShr]; split <;> rfl

@[simp] theorem taintAbsOf_outSlotData (ids : List AbsId) (b : Bool) (A : RegionAbs) :
    (taintAbsOf ids b A).outSlotData = A.outSlotData := by
  dsimp only [taintAbsOf, taintAbsNoPureShr]; split <;> rfl

@[simp] theorem taintAbsOf_pendingProjLoansData (ids : List AbsId) (b : Bool) (A : RegionAbs) :
    (taintAbsOf ids b A).pendingProjLoansData = A.pendingProjLoansData := by
  dsimp only [taintAbsOf, taintAbsNoPureShr]; split <;> rfl

@[simp] theorem taintAbsOf_pendingProjBorrowsData (ids : List AbsId) (b : Bool) (A : RegionAbs) :
    (taintAbsOf ids b A).pendingProjBorrowsData = A.pendingProjBorrowsData := by
  dsimp only [taintAbsOf, taintAbsNoPureShr]; split <;> rfl

@[simp] theorem taintAbsOf_edgeOutTysFor (ids : List AbsId) (b : Bool) (A : RegionAbs) (cid : AbsId) :
    (taintAbsOf ids b A).edgeOutTysFor cid = A.edgeOutTysFor cid := by
  dsimp only [taintAbsOf, taintAbsNoPureShr]; split <;> rfl

@[simp] theorem taintAbsOf_childOutSlotData (ids : List AbsId) (b : Bool) (A : RegionAbs)
    (edgeChildTys : AbsId → AbsId → List DataTy) :
    (taintAbsOf ids b A).childOutSlotData edgeChildTys = A.childOutSlotData edgeChildTys := by
  dsimp only [taintAbsOf, taintAbsNoPureShr]; split <;> rfl

@[simp] theorem taintAbsOf_allInSlotData (ids : List AbsId) (b : Bool) (A : RegionAbs)
    (edgeChildTys : AbsId → AbsId → List DataTy) :
    (taintAbsOf ids b A).allInSlotData edgeChildTys = A.allInSlotData edgeChildTys := by
  dsimp only [taintAbsOf, taintAbsNoPureShr]; split <;> rfl

@[simp] theorem taintAbsOf_allOutSlotData (ids : List AbsId) (b : Bool) (A : RegionAbs) :
    (taintAbsOf ids b A).allOutSlotData = A.allOutSlotData := by
  dsimp only [taintAbsOf, taintAbsNoPureShr]; split <;> rfl

@[simp] theorem taintAbsOf_borrowMutDataTys (ids : List AbsId) (b : Bool) (A : RegionAbs) :
    (taintAbsOf ids b A).borrowMutDataTys = A.borrowMutDataTys := by
  dsimp only [taintAbsOf, taintAbsNoPureShr]; split <;> rfl

@[simp] theorem taintAbsOf_allSymsI (ids : List AbsId) (b : Bool) (A : RegionAbs) :
    (taintAbsOf ids b A).allSymsI = A.allSymsI := by
  dsimp only [taintAbsOf, taintAbsNoPureShr]; split <;> rfl

@[simp] theorem taintAbsOf_childOutTys (ids : List AbsId) (b : Bool) (A : RegionAbs) :
    (taintAbsOf ids b A).childOutTys = A.childOutTys := by
  dsimp only [taintAbsOf, taintAbsNoPureShr]; split <;> rfl

@[simp] theorem taintAbsOf_hasNoActiveLoans (ids : List AbsId) (b : Bool) (A : RegionAbs) :
    (taintAbsOf ids b A).hasNoActiveLoans = A.hasNoActiveLoans := by
  dsimp only [taintAbsOf, taintAbsNoPureShr]; split <;> rfl

@[simp] theorem taintAbsIds_findSharedLoanVal? (ids : List AbsId) (b : Bool) (Ω : State) (ℓ : Loan) :
    (taintAbsIds ids b Ω).findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ := by
  cases b
  · rfl
  · rcases Ω with ⟨env, abs⟩
    dsimp only [State.findSharedLoanVal?, taintAbsIds_true]
    congr 1
    induction abs with
    | nil => rfl
    | cons A As ih => simp only [List.map_cons, List.findSome?_cons, taintAbsOf_vals, ih]

@[simp] theorem taintAbsIds_edgeChildTysOf (ids : List AbsId) (b : Bool) (Ω : State) :
    (taintAbsIds ids b Ω).edgeChildTysOf = Ω.edgeChildTysOf := by
  cases b
  · rfl
  · funext pid cid
    dsimp only [State.edgeChildTysOf]
    rw [taintAbsIds_findAbs?]
    cases Ω.findAbs? pid <;> simp

@[simp] theorem taintAbsIds_allSymsI (ids : List AbsId) (b : Bool) (Ω : State) :
    (taintAbsIds ids b Ω).allSymsI = Ω.allSymsI := by
  cases b
  · rfl
  · rcases Ω with ⟨env, abs⟩
    dsimp only [State.allSymsI, taintAbsIds_true]
    congr 1
    induction abs with
    | nil => rfl
    | cons A As ih => simp only [List.map_cons, List.flatMap_cons, taintAbsOf_allSymsI, ih]

@[simp] theorem taintAbsIds_restrictToState {E : Effect} (ids : List AbsId) (b : Bool)
    (Ω : State) (ρ : SemEnv E) :
    ρ.restrictToState (taintAbsIds ids b Ω) = ρ.restrictToState Ω := by
  cases b
  · rfl
  · have hst : ∀ absId,
        ((taintAbsIds ids true Ω).findAbs? absId).any RegionAbs.isStatic =
          (Ω.findAbs? absId).any RegionAbs.isStatic := by
      intro absId
      rw [taintAbsIds_findAbs?]
      cases Ω.findAbs? absId <;> simp
    simp only [SemEnv.restrictToState, SemEnv.restrictDataVars, SemEnv.restrictBacks,
      taintAbsIds_env, taintAbsIds_allSymsI, taintAbsIds_abs_map_absId, hst]

@[simp] theorem taintAbsIds_waitsReachable (ids : List AbsId) (b : Bool) (Ω : State)
    (src dst : AbsId) :
    (taintAbsIds ids b Ω).waitsReachable src dst = Ω.waitsReachable src dst := by
  cases b
  · rfl
  · dsimp only [State.waitsReachable, taintAbsIds_true]
    have hlen : (Ω.abs.map (taintAbsOf ids true)).length = Ω.abs.length := List.length_map _
    rw [hlen]
    suffices h : ∀ (fuel : Nat) (src : AbsId),
        State.waitsReachableAux (Ω.abs.map (taintAbsOf ids true)) fuel src dst =
          State.waitsReachableAux Ω.abs fuel src dst from h Ω.abs.length src
    intro fuel
    induction fuel with
    | zero => intro _; rfl
    | succ fuel ih =>
      intro src
      simp only [State.waitsReachableAux, List.find?_map, Function.comp_def, taintAbsOf_absId]
      have hfind : List.find? (fun x => x.absId == src) Ω.abs = Ω.findAbs? src := rfl
      cases List.find? (fun x => x.absId == src) Ω.abs with
      | none => rfl
      | some C =>
        simp only [Option.map_some, taintAbsOf_waitsOn]
        congr 1
        induction C.waitsOn with
        | nil => rfl
        | cons w ws ihw => simp only [List.any_cons, ih w, ihw]

theorem taintAbsIds_resolvePendingLoanProjs (ids : List AbsId) (b : Bool) (Ω : State)
    (ℓ : Loan) (σ_new : SymId) :
    taintAbsIds ids b (Ω.resolvePendingLoanProjs ℓ σ_new) =
      (taintAbsIds ids b Ω).resolvePendingLoanProjs ℓ σ_new := by
  cases b
  · rfl
  · rcases Ω with ⟨env, abs⟩
    dsimp only [taintAbsIds_true, State.resolvePendingLoanProjs]
    simp only [State.mk.injEq, true_and, List.map_map, Function.comp_def]
    apply List.map_congr_left; intro A _
    by_cases hc : A.absId ∈ ids <;> simp [taintAbsOf, taintAbsNoPureShr, hc]

theorem taintAbsIds_expandSymPairProjs (ids : List AbsId) (b : Bool) (Ω : State)
    (σ σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty) :
    taintAbsIds ids b (Ω.expandSymPairProjs σ σ₀ σ₁ τ₀ τ₁) =
      (taintAbsIds ids b Ω).expandSymPairProjs σ σ₀ σ₁ τ₀ τ₁ := by
  cases b
  · rfl
  · rcases Ω with ⟨env, abs⟩
    dsimp only [taintAbsIds_true, State.expandSymPairProjs]
    simp only [State.mk.injEq, true_and, List.map_map, Function.comp_def]
    apply List.map_congr_left; intro A _
    by_cases hc : A.absId ∈ ids <;>
      simp [taintAbsOf, taintAbsNoPureShr, RegionAbs.expandSymPair, hc]

theorem taintAbsIds_expandSymRefProjs (ids : List AbsId) (b : Bool) (Ω : State)
    (ownerId : AbsId) (ℓ : Loan) (σ σ₀ : SymId) (r : RegionVar) (τ₀ : Ty) :
    taintAbsIds ids b (Ω.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀) =
      (taintAbsIds ids b Ω).expandSymRefProjs ownerId ℓ σ σ₀ r τ₀ := by
  cases b
  · rfl
  · rcases Ω with ⟨env, abs⟩
    dsimp only [taintAbsIds_true, State.expandSymRefProjs]
    simp only [State.mk.injEq, true_and, List.map_map, Function.comp_def]
    apply List.map_congr_left; intro A _
    by_cases heq : A.absId = ownerId
    · by_cases hc : ownerId ∈ ids <;>
        simp [taintAbsOf, taintAbsNoPureShr, RegionAbs.expandSymRef, heq, hc]
    · by_cases hc : A.absId ∈ ids <;>
        simp [taintAbsOf, taintAbsNoPureShr, RegionAbs.expandSymRef, heq, hc]

theorem taintAbsIds_expandSymRefMutNestedProjs (ids : List AbsId) (b : Bool) (Ω : State)
    (ownerId : AbsId) (ℓ : Loan) (σ σ₀ : SymId) (r : RegionVar) (τ₀ : Ty) :
    taintAbsIds ids b (Ω.expandSymRefMutNestedProjs ownerId ℓ σ σ₀ r τ₀) =
      (taintAbsIds ids b Ω).expandSymRefMutNestedProjs ownerId ℓ σ σ₀ r τ₀ := by
  cases b
  · rfl
  · rcases Ω with ⟨env, abs⟩
    dsimp only [taintAbsIds_true, State.expandSymRefMutNestedProjs]
    simp only [State.mk.injEq, true_and, List.map_map, Function.comp_def]
    apply List.map_congr_left; intro A _
    by_cases heq : A.absId = ownerId
    · by_cases hc : ownerId ∈ ids <;>
        simp [taintAbsOf, taintAbsNoPureShr, heq, hc]
    · by_cases hc : A.absId ∈ ids <;>
        simp [taintAbsOf, taintAbsNoPureShr, heq, hc]

theorem taintAbsIds_expandSymSumLeftProjs (ids : List AbsId) (b : Bool) (Ω : State)
    (σ σ₀ : SymId) (τ₀ : Ty) :
    taintAbsIds ids b (Ω.expandSymSumLeftProjs σ σ₀ τ₀) =
      (taintAbsIds ids b Ω).expandSymSumLeftProjs σ σ₀ τ₀ := by
  cases b
  · rfl
  · rcases Ω with ⟨env, abs⟩
    dsimp only [taintAbsIds_true, State.expandSymSumLeftProjs]
    simp only [State.mk.injEq, true_and, List.map_map, Function.comp_def]
    apply List.map_congr_left; intro A _
    by_cases hc : A.absId ∈ ids <;>
      simp [taintAbsOf, taintAbsNoPureShr, RegionAbs.expandSymSumLeft, hc]

theorem taintAbsIds_expandSymSumRightProjs (ids : List AbsId) (b : Bool) (Ω : State)
    (σ σ₁ : SymId) (τ₁ : Ty) :
    taintAbsIds ids b (Ω.expandSymSumRightProjs σ σ₁ τ₁) =
      (taintAbsIds ids b Ω).expandSymSumRightProjs σ σ₁ τ₁ := by
  cases b
  · rfl
  · rcases Ω with ⟨env, abs⟩
    dsimp only [taintAbsIds_true, State.expandSymSumRightProjs]
    simp only [State.mk.injEq, true_and, List.map_map, Function.comp_def]
    apply List.map_congr_left; intro A _
    by_cases hc : A.absId ∈ ids <;>
      simp [taintAbsOf, taintAbsNoPureShr, RegionAbs.expandSymSumRight, hc]

theorem taintAbsIds_substLoan (ids : List AbsId) (b : Bool) (Ω : State) (ℓ_new ℓ_old : Loan) :
    taintAbsIds ids b (Ω.substLoan ℓ_new ℓ_old) =
      (taintAbsIds ids b Ω).substLoan ℓ_new ℓ_old := by
  cases b
  · rfl
  · rcases Ω with ⟨env, abs⟩
    dsimp only [taintAbsIds_true, State.substLoan]
    simp only [State.mk.injEq, true_and, List.map_map, Function.comp_def]
    apply List.map_congr_left; intro A _
    by_cases hc : A.absId ∈ ids <;>
      simp [taintAbsOf, taintAbsNoPureShr, RegionAbs.substLoan, hc]

theorem taintAbsIds_substSym (ids : List AbsId) (b : Bool) (Ω : State) (σ : SymId) (w : Val) :
    taintAbsIds ids b (Ω.substSym σ w) = (taintAbsIds ids b Ω).substSym σ w := by
  cases b
  · rfl
  · rcases Ω with ⟨env, abs⟩
    dsimp only [taintAbsIds_true, State.substSym]
    simp only [State.mk.injEq, true_and, List.map_map, Function.comp_def]
    apply List.map_congr_left; intro A _
    by_cases hc : A.absId ∈ ids <;>
      simp [taintAbsOf, taintAbsNoPureShr, RegionAbs.substSym, hc]

theorem taintAbsIds_substSymB (ids : List AbsId) (b : Bool) (Ω : State) (σ_new σ_old : SymId) :
    taintAbsIds ids b (Ω.substSymB σ_new σ_old) =
      (taintAbsIds ids b Ω).substSymB σ_new σ_old := by
  cases b
  · rfl
  · rcases Ω with ⟨env, abs⟩
    dsimp only [taintAbsIds_true, State.substSymB]
    simp only [State.mk.injEq, true_and, List.map_map, Function.comp_def]
    apply List.map_congr_left; intro A _
    by_cases hc : A.absId ∈ ids <;>
      simp [taintAbsOf, taintAbsNoPureShr, RegionAbs.substSymB, hc]

@[simp] theorem taintAbsIds_holeToITreeState {E : Effect} (ids : List AbsId) (b : Bool)
    (Ω : State) (h : Hole) :
    holeToITreeState (E := E) (taintAbsIds ids b Ω) h = holeToITreeState (E := E) Ω h := by
  simp only [holeToITreeState, taintAbsIds_lookup]

@[simp] theorem taintAbsIds_allHoles (ids : List AbsId) (b : Bool) (Ω : State) :
    (taintAbsIds ids b Ω).allHoles = Ω.allHoles := by
  cases b
  · rfl
  · rcases Ω with ⟨env, abs⟩
    dsimp only [State.allHoles, taintAbsIds_true]
    congr 1
    induction abs with
    | nil => rfl
    | cons A As ih => simp only [List.map_cons, List.flatMap_cons, taintAbsOf_absId, taintAbsOf_vals, ih]

@[simp] theorem taintAbsIds_findSharedLoanHole? (ids : List AbsId) (b : Bool) (Ω : State) (ℓ : Loan) :
    (taintAbsIds ids b Ω).findSharedLoanHole? ℓ = Ω.findSharedLoanHole? ℓ := by
  simp only [State.findSharedLoanHole?, taintAbsIds_allHoles, taintAbsIds_lookup]

@[simp] theorem taintAbsIds_stripSharedLoans (ids : List AbsId) (b : Bool) (Ω : State)
    (k : Cap) (h : Hole) (v : Val) :
    stripSharedLoans (taintAbsIds ids b Ω) k h v = stripSharedLoans Ω k h v := by
  induction v generalizing h with
  | loanShr _ v ih => simp only [stripSharedLoans, ih]
  | _ => rfl

@[simp] theorem taintAbsIds_resolvePlace? (ids : List AbsId) (b : Bool) (Ω : State)
    (k : Cap) (p : Place) :
    resolvePlace? (taintAbsIds ids b Ω) k p = resolvePlace? Ω k p := by
  cases b
  · rfl
  · induction p with
    | var x _ => simp only [resolvePlace?, taintAbsIds_apply]
    | deref p ih =>
      simp only [resolvePlace?, ih, taintAbsIds_lookup, taintAbsIds_findSharedLoanHole?,
        taintAbsIds_stripSharedLoans]
    | proj p f ih =>
      simp only [resolvePlace?, ih, taintAbsIds_lookup, taintAbsIds_stripSharedLoans]

@[simp] theorem taintAbsIds_readPlace? (ids : List AbsId) (b : Bool) (Ω : State)
    (k : Cap) (p : Place) :
    readPlace? (taintAbsIds ids b Ω) k p = readPlace? Ω k p := by
  simp only [readPlace?, taintAbsIds_resolvePlace?, taintAbsIds_lookup]

@[simp] theorem taintAbsIds_translatePlaceITree {E : Effect} (ids : List AbsId) (b : Bool)
    (Ω : State) (p : Place) :
    translatePlaceITree (E := E) (taintAbsIds ids b Ω) p = translatePlaceITree (E := E) Ω p := by
  cases b
  · rfl
  · induction p with
    | var _ _ => rfl
    | deref p ih => exact ih
    | proj p f ih => cases f <;> simp only [translatePlaceITree, taintAbsIds_readPlace?, ih]

@[simp] theorem taintAbsIds_translatePlaceUpdateITree {E : Effect} (ids : List AbsId) (b : Bool)
    (Ω : State) (p : Place) (m_v : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal) :
    translatePlaceUpdateITree (E := E) (taintAbsIds ids b Ω) p m_v =
      translatePlaceUpdateITree (E := E) Ω p m_v := by
  induction p generalizing m_v with
  | var _ _ => rfl
  | deref p ih => exact ih m_v
  | proj p f ih =>
    cases f <;> simp only [translatePlaceUpdateITree, taintAbsIds_translatePlaceITree] <;>
      exact ih _

@[simp] theorem taintAbsIds_translateOperandITree {E : Effect} (ids : List AbsId) (b : Bool)
    (Ω : State) (op : Operand) :
    translateOperandITree (E := E) (taintAbsIds ids b Ω) op = translateOperandITree (E := E) Ω op := by
  induction op with
  | move p => exact taintAbsIds_translatePlaceITree ids b Ω p
  | copy p => exact taintAbsIds_translatePlaceITree ids b Ω p
  | lit _ => rfl
  | left op _ ih => simp only [translateOperandITree, ih]
  | right op _ ih => simp only [translateOperandITree, ih]
  | pair op₀ op₁ ih₀ ih₁ => simp only [translateOperandITree, ih₀, ih₁]

@[simp] theorem taintAbsIds_translateRvalITree {E : Effect} (ids : List AbsId) (b : Bool)
    (Ω : State) (rv : Rval) :
    translateRvalITree (E := E) (taintAbsIds ids b Ω) rv = translateRvalITree (E := E) Ω rv := by
  cases rv <;>
    simp only [translateRvalITree, taintAbsIds_translateOperandITree, taintAbsIds_translatePlaceITree]

@[simp] theorem taintAbsIds_applyAssignITree {E : Effect} {R : Type} (ids : List AbsId) (b : Bool)
    (Ω : State) (p : Place) (rv : Rval) (v v_p : Val) (u : Unnamed) (k : ContITree E R) :
    applyAssignITree (taintAbsIds ids b Ω) p rv v v_p u k = applyAssignITree Ω p rv v v_p u k := by
  simp only [applyAssignITree, taintAbsIds_translateRvalITree,
    taintAbsIds_translatePlaceUpdateITree, taintAbsIds_translatePlaceITree]

@[simp] theorem taintAbsIds_EvalArgsListITree {E : Effect} (ids : List AbsId) (b : Bool)
    (Ω : State) (ops : List Operand) :
    EvalArgsListITree (E := E) (taintAbsIds ids b Ω) ops = EvalArgsListITree (E := E) Ω ops := by
  induction ops with
  | nil => rfl
  | cons op ops ih => simp only [EvalArgsListITree, taintAbsIds_translateOperandITree, ih]

@[simp] theorem taintAbsIds_runCallOkBranch {E : Effect} {R : Type}
    (ids : List AbsId) (b : Bool) (Ω₀ : State) (dest : Place) (fd : FunDecl)
    (As : List RegionAbs) (v_out : Val) (dv_ret : DataVal) (backs : List (BackClosure E))
    (k : ContITree E R) (ρ : SemEnv E) :
    runCallOkBranch (taintAbsIds ids b Ω₀) dest fd As v_out dv_ret backs k ρ =
      runCallOkBranch Ω₀ dest fd As v_out dv_ret backs k ρ := by
  simp only [runCallOkBranch, taintAbsIds_translatePlaceUpdateITree]

@[simp] theorem taintAbsIds_runCallDagOkBranch {E : Effect} {R : Type}
    (ids : List AbsId) (b : Bool) (Ω₀ : State) (dest : Place) (fd : FunDecl)
    (As : List RegionAbs) (v_out : Val) (dv_ret : DataVal) (backs : List (BackClosure E))
    (k : ContITree E R) (ρ : SemEnv E) :
    runCallDagOkBranch (taintAbsIds ids b Ω₀) dest fd As v_out dv_ret backs k ρ =
      runCallDagOkBranch Ω₀ dest fd As v_out dv_ret backs k ρ := by
  simp only [runCallDagOkBranch, taintAbsIds_translatePlaceUpdateITree]

@[simp] theorem taintAbsIds_applyCallSymbolicITree {E : Effect} {R : Type}
    (ids : List AbsId) (b : Bool) (fnEnv : FnEnv E) (Ω₀ : State)
    (dest : Place) (fnName : FunName) (args : List Operand) (fd : FunDecl)
    (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed) (k : ContITree E R) :
    applyCallSymbolicITree fnEnv (taintAbsIds ids b Ω₀) dest fnName args fd As v_out v_p u k =
      applyCallSymbolicITree fnEnv Ω₀ dest fnName args fd As v_out v_p u k := by
  simp only [applyCallSymbolicITree, taintAbsIds_EvalArgsListITree,
    taintAbsIds_runCallOkBranch, taintAbsIds_translatePlaceITree]

@[simp] theorem taintAbsIds_applyCallSymbolicDagITree {E : Effect} {R : Type}
    (ids : List AbsId) (b : Bool) (fnEnv : FnEnv E) (Ω₀ : State)
    (dest : Place) (fnName : FunName) (args : List Operand) (fd : FunDecl)
    (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed) (k : ContITree E R) :
    applyCallSymbolicDagITree fnEnv (taintAbsIds ids b Ω₀) dest fnName args fd As v_out v_p u k =
      applyCallSymbolicDagITree fnEnv Ω₀ dest fnName args fd As v_out v_p u k := by
  simp only [applyCallSymbolicDagITree, taintAbsIds_EvalArgsListITree,
    taintAbsIds_runCallDagOkBranch, taintAbsIds_translatePlaceITree]

@[simp] theorem taintAbsIds_applyCallSymbolicWithPanicITree {E : Effect} {R : Type}
    (ids : List AbsId) (b : Bool) (fnEnv : FnEnv E) (Ω₀ : State)
    (dest : Place) (fnName : FunName) (args : List Operand) (fd : FunDecl)
    (As_ok As_panic : List RegionAbs) (v_out v_p : Val) (u : Unnamed)
    (k_ok k_unw : ContITree E R) :
    applyCallSymbolicWithPanicITree fnEnv (taintAbsIds ids b Ω₀) dest fnName args fd
        As_ok As_panic v_out v_p u k_ok k_unw =
      applyCallSymbolicWithPanicITree fnEnv Ω₀ dest fnName args fd
        As_ok As_panic v_out v_p u k_ok k_unw := by
  funext ρ
  dsimp only [applyCallSymbolicWithPanicITree]
  rw [taintAbsIds_EvalArgsListITree]
  congr 1; funext argVals
  cases fnEnv fnName with
  | none => rfl
  | some f_sem =>
    dsimp only
    congr 1; funext out
    cases out with
    | inl pair =>
      rcases pair with ⟨dv_ret, okBacks⟩
      simp only [taintAbsIds_runCallOkBranch, taintAbsIds_translatePlaceITree]
    | inr _ => rfl

@[simp] theorem taintAbsIds_applyCallSymbolicDagWithPanicITree {E : Effect} {R : Type}
    (ids : List AbsId) (b : Bool) (fnEnv : FnEnv E) (Ω₀ : State)
    (dest : Place) (fnName : FunName) (args : List Operand) (fd : FunDecl)
    (As_ok As_panic : List RegionAbs) (v_out v_p : Val) (u : Unnamed)
    (k_ok k_unw : ContITree E R) :
    applyCallSymbolicDagWithPanicITree fnEnv (taintAbsIds ids b Ω₀) dest fnName args fd
        As_ok As_panic v_out v_p u k_ok k_unw =
      applyCallSymbolicDagWithPanicITree fnEnv Ω₀ dest fnName args fd
        As_ok As_panic v_out v_p u k_ok k_unw := by
  funext ρ
  dsimp only [applyCallSymbolicDagWithPanicITree]
  rw [taintAbsIds_EvalArgsListITree]
  congr 1; funext argVals
  cases fnEnv fnName with
  | none => rfl
  | some f_sem =>
    dsimp only
    congr 1; funext out
    cases out with
    | inl pair =>
      rcases pair with ⟨dv_ret, okBacks⟩
      simp only [taintAbsIds_runCallDagOkBranch, taintAbsIds_translatePlaceITree]
    | inr _ => rfl

theorem applyAbsBackWrap?_map_taintAbsOf {E : Effect} (ids : List AbsId) (b : Bool) (σ : SymId)
    (wrapA : RegionAbs → BackClosure E → BackClosure E)
    (hwrap : ∀ A backA, wrapA (taintAbsOf ids b A) backA = wrapA A backA)
    (abs : List RegionAbs) (ρ : SemEnv E) :
    applyAbsBackWrap? σ wrapA (abs.map (taintAbsOf ids b)) ρ = applyAbsBackWrap? σ wrapA abs ρ := by
  induction abs generalizing ρ with
  | nil => rfl
  | cons A As ih =>
    simp only [List.map_cons, applyAbsBackWrap?, taintAbsOf_projs, taintAbsOf_absId, hwrap]
    split
    · cases ρ.getBack A.absId with
      | none => rfl
      | some backA => exact ih _
    · exact ih ρ

@[simp] theorem taintAbsIds_applyExpandSymSumITree {E : Effect} {R : Type} (ids : List AbsId)
    (b : Bool) (Ω : State) (h : Hole) (σ σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty) (k₀ k₁ : ContITree E R) :
    applyExpandSymSumITree (taintAbsIds ids b Ω) h σ σ₀ σ₁ τ₀ τ₁ k₀ k₁ =
      applyExpandSymSumITree Ω h σ σ₀ σ₁ τ₀ τ₁ k₀ k₁ := by
  cases b
  · rfl
  · funext ρ
    simp only [applyExpandSymSumITree, taintAbsIds_holeToITreeState, taintAbsIds_abs]
    congr 1; funext dv
    cases dv with
    | inl dv₀ =>
      dsimp only
      rw [applyAbsBackWrap?_map_taintAbsOf (E := E) ids true σ (wrapBackExpandSumLeft σ σ₀ τ₀ τ₁) (fun A backA => by
        by_cases hc : A.absId ∈ ids
        · simp [wrapBackExpandSumLeft, taintAbsOf_mem_true hc, taintAbsNoPureShr]; rfl
        · simp [taintAbsOf_not_mem true hc])]
    | inr dv₁ =>
      dsimp only
      rw [applyAbsBackWrap?_map_taintAbsOf (E := E) ids true σ (wrapBackExpandSumRight σ σ₁ τ₀ τ₁) (fun A backA => by
        by_cases hc : A.absId ∈ ids
        · simp [wrapBackExpandSumRight, taintAbsOf_mem_true hc, taintAbsNoPureShr]; rfl
        · simp [taintAbsOf_not_mem true hc])]
    | _ => rfl

@[simp] theorem taintAbsIds_applyReorgEndMutITree {E : Effect} {R : Type} (ids : List AbsId)
    (b : Bool) (Ω : State) (h_loan h_borrow : Hole) (k : ContITree E R) :
    applyReorgEndMutITree (taintAbsIds ids b Ω) h_loan h_borrow k =
      applyReorgEndMutITree Ω h_loan h_borrow k := by
  cases b
  · rfl
  · dsimp only [applyReorgEndMutITree]
    rw [taintAbsIds_holeToITreeState]
    cases holeToITreeState Ω h_borrow with
    | none => rfl
    | some m_v =>
      cases h_loan.root with
      | id _ => rfl
      | abs absId _ =>
        simp only [taintAbsIds_findAbs?, taintAbsIds_lookup]
        cases Ω.findAbs? absId with
        | none => rfl
        | some A =>
          simp only [Option.map_some]
          cases Ω.lookup h_loan with
          | none => rfl
          | some vl =>
            cases vl with
            | loanMut ℓ_l τ_l =>
              cases Ω.lookup h_borrow with
              | none => rfl
              | some vb =>
                cases vb with
                | borrowMut ℓ_b v_b =>
                  dsimp only
                  simp only [taintAbsIds_update]
                  cases Ω.update h_borrow (Val.bot (Ty.refMut 0 v_b.ty)) with
                  | none => rfl
                  | some Ω₁ =>
                    simp only [Option.map_some, taintAbsIds_update]
                    cases Ω₁.update h_loan v_b with
                    | none => rfl
                    | some Ω' =>
                      simp only [Option.map_some, taintAbsIds_findAbs?]
                      cases Ω'.findAbs? absId with
                      | none => rfl
                      | some A' =>
                        simp only [Option.map_some, taintAbsOf_inSlotData]
                | _ => rfl
            | _ => rfl

@[simp] theorem taintAbsIds_applyReorgExpandPairITree {E : Effect} {R : Type} (ids : List AbsId)
    (b : Bool) (Ω : State) (h : Hole) (σ₀ σ₁ : SymId) (k : ContITree E R) :
    applyReorgExpandPairITree (taintAbsIds ids b Ω) h σ₀ σ₁ k =
      applyReorgExpandPairITree Ω h σ₀ σ₁ k := by
  simp only [applyReorgExpandPairITree, taintAbsIds_holeToITreeState]

@[simp] theorem taintAbsIds_applyReorgExpandSymPairITree {E : Effect} {R : Type} (ids : List AbsId)
    (b : Bool) (Ω : State) (h : Hole) (σ σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty) (k : ContITree E R) :
    applyReorgExpandSymPairITree (taintAbsIds ids b Ω) h σ σ₀ σ₁ τ₀ τ₁ k =
      applyReorgExpandSymPairITree Ω h σ σ₀ σ₁ τ₀ τ₁ k := by
  cases b
  · rfl
  · funext ρ
    simp only [applyReorgExpandSymPairITree, taintAbsIds_holeToITreeState, taintAbsIds_abs]
    congr 1; funext dv
    cases dv with
    | pair dv₀ dv₁ =>
      dsimp only
      rw [applyAbsBackWrap?_map_taintAbsOf (E := E) ids true σ (wrapBackExpandPair σ σ₀ σ₁ τ₀ τ₁) (fun A backA => by
        by_cases hc : A.absId ∈ ids
        · simp [wrapBackExpandPair, taintAbsOf_mem_true hc, taintAbsNoPureShr]; rfl
        · simp [taintAbsOf_not_mem true hc])]
    | _ => rfl

@[simp] theorem taintAbsIds_applyReorgExpandSymRefMutITree {E : Effect} {R_eff : Type}
    (ids : List AbsId) (b : Bool) (Ω : State) (h : Hole) (ownerId : AbsId) (ℓ : Loan)
    (σ σ₀ : SymId) (R_reg : List RegionVar) (τ₀ : Ty) (k : ContITree E R_eff) :
    applyReorgExpandSymRefMutITree (taintAbsIds ids b Ω) h ownerId ℓ σ σ₀ R_reg τ₀ k =
      applyReorgExpandSymRefMutITree Ω h ownerId ℓ σ σ₀ R_reg τ₀ k := by
  cases b
  · rfl
  · funext ρ
    simp only [applyReorgExpandSymRefMutITree, taintAbsIds_holeToITreeState, taintAbsIds_findAbs?]
    congr 1; funext dv
    cases Ω.findAbs? ownerId with
    | none => rfl
    | some A =>
      cases ρ.getBack ownerId with
      | none => rfl
      | some backA =>
        dsimp only [Option.map_some]
        by_cases hc : A.absId ∈ ids
        · simp [taintAbsOf_mem_true hc, taintAbsNoPureShr]; rfl
        · simp [taintAbsOf_not_mem true hc]

@[simp] theorem taintAbsIds_applyReorgExpandSymRefMutNestedITree {E : Effect} {R_eff : Type}
    (ids : List AbsId) (b : Bool) (Ω : State) (h : Hole) (ownerId : AbsId) (ℓ : Loan)
    (σ σ₀ : SymId) (r : RegionVar) (τ₀ : Ty) (k : ContITree E R_eff) :
    applyReorgExpandSymRefMutNestedITree (taintAbsIds ids b Ω) h ownerId ℓ σ σ₀ r τ₀ k =
      applyReorgExpandSymRefMutNestedITree Ω h ownerId ℓ σ σ₀ r τ₀ k := by
  cases b
  · rfl
  · funext ρ
    simp only [applyReorgExpandSymRefMutNestedITree, taintAbsIds_edgeChildTysOf,
      taintAbsIds_holeToITreeState, taintAbsIds_abs]
    congr 1; funext dv
    rw [applyAbsBackWrap?_map_taintAbsOf ids true σ _ (fun A backA => by
      by_cases hc : A.absId ∈ ids
      · rw [taintAbsOf_mem_true hc]; dsimp only [taintAbsNoPureShr]
        by_cases heq : (A.absId == ownerId) = true
        · simp [heq, RegionAbs.expandSymRefMutNested, wrapBackExpandRefMutNested]; rfl
        · simp [heq, RegionAbs.expandSymRefMutNested, wrapBackExpandRefMutNested]; rfl
      · simp [taintAbsOf_not_mem true hc])]

@[simp] theorem taintAbsIds_applyReorgExpandSymRefITree {E : Effect} {R : Type} (ids : List AbsId)
    (b : Bool) (Ω : State) (h : Hole) (σ σ₀ : SymId) (r : RegionVar) (τ₀ : Ty) (k : ContITree E R) :
    applyReorgExpandSymRefITree (taintAbsIds ids b Ω) h σ σ₀ r τ₀ k =
      applyReorgExpandSymRefITree Ω h σ σ₀ r τ₀ k := by
  cases b
  · rfl
  · funext ρ
    simp only [applyReorgExpandSymRefITree, taintAbsIds_holeToITreeState, taintAbsIds_abs]
    congr 1; funext dv
    rw [applyAbsBackWrap?_map_taintAbsOf ids true σ (wrapBackExpandRef σ σ₀ r τ₀) (fun A backA => by
      by_cases hc : A.absId ∈ ids
      · simp [taintAbsOf_mem_true hc, taintAbsNoPureShr, wrapBackExpandRef, RegionAbs.expandSymRef]; rfl
      · simp [taintAbsOf_not_mem true hc])]

@[simp] theorem taintAbsOf_applyReorgEndAbsITree {E : Effect} {R : Type} (ids : List AbsId)
    (b : Bool) (A : RegionAbs) (links : List ProjReleaseLink) (pairs : List (Unnamed × SymId × Ty))
    (k_shr : ContITree E R) :
    applyReorgEndAbsITree (taintAbsOf ids b A) links pairs k_shr =
      applyReorgEndAbsITree A links pairs k_shr := by
  funext ρ
  simp only [applyReorgEndAbsITree, taintAbsOf_absId, taintAbsOf_outSlotData]

@[simp] theorem taintAbsIds_applyPendingLoanWrapsITree {E : Effect} (ids : List AbsId) (b : Bool)
    (edgeChildTys : AbsId → AbsId → List DataTy) (absList : List RegionAbs)
    (nestedPairs : List (Unnamed × Loan × SymId × Ty)) (ρ : SemEnv E) :
    applyPendingLoanWrapsITree edgeChildTys (absList.map (taintAbsOf ids b)) nestedPairs ρ =
      applyPendingLoanWrapsITree edgeChildTys absList nestedPairs ρ := by
  induction nestedPairs generalizing absList ρ with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨u, ℓ, σ_new, τ⟩
    dsimp only [applyPendingLoanWrapsITree]
    have hfold : ∀ (l : List RegionAbs) (ρ₀ : SemEnv E),
        (l.map (taintAbsOf ids b)).foldl (fun acc B =>
          if B.projs.any (fun p => p.isPendingProjLoans && p.containsLoan ℓ) then
            match acc.getBack B.absId with
            | some backB => acc.setBack B.absId (wrapBackResolvePendingLoan ℓ σ_new B edgeChildTys backB)
            | none => acc
          else acc) ρ₀ =
        l.foldl (fun acc B =>
          if B.projs.any (fun p => p.isPendingProjLoans && p.containsLoan ℓ) then
            match acc.getBack B.absId with
            | some backB => acc.setBack B.absId (wrapBackResolvePendingLoan ℓ σ_new B edgeChildTys backB)
            | none => acc
          else acc) ρ₀ := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons B Bs ihB =>
        intro ρ₀
        simp only [List.map_cons, List.foldl_cons, taintAbsOf_projs, taintAbsOf_absId]
        have hwrap : ∀ (backB : BackClosure E),
            wrapBackResolvePendingLoan ℓ σ_new (taintAbsOf ids b B) edgeChildTys backB =
            wrapBackResolvePendingLoan ℓ σ_new B edgeChildTys backB := by
          intro backB
          cases b
          · rfl
          · by_cases hc : B.absId ∈ ids
            · simp [taintAbsOf_mem_true hc, taintAbsNoPureShr, wrapBackResolvePendingLoan]; rfl
            · simp [taintAbsOf_not_mem true hc]
        simp only [hwrap]
        exact ihB _
    have hmap : List.map (fun B => { B with projs := B.projs.map (AbsProj.resolvePendingLoan ℓ σ_new) })
          (absList.map (taintAbsOf ids b)) =
        (absList.map (fun B => { B with projs := B.projs.map (AbsProj.resolvePendingLoan ℓ σ_new) })).map
          (taintAbsOf ids b) := by
      simp only [List.map_map, Function.comp_def]
      apply List.map_congr_left; intro B _
      cases b
      · rfl
      · by_cases hc : B.absId ∈ ids <;> simp [taintAbsOf, taintAbsNoPureShr, hc]
    have hcongr : ∀ {l₁ l₂ : List RegionAbs} {r₁ r₂ : SemEnv E}, l₁ = l₂ → r₁ = r₂ →
        applyPendingLoanWrapsITree edgeChildTys l₁ rest r₁ =
          applyPendingLoanWrapsITree edgeChildTys l₂ rest r₂ := by
      rintro _ _ _ _ rfl rfl; rfl
    exact (hcongr hmap (hfold absList ρ)).trans (ih _ _)

@[simp] theorem taintAbsIds_applyProjLinksNestedITree {E : Effect} (ids : List AbsId) (b : Bool)
    (edgeChildTys : AbsId → AbsId → List DataTy) (absList : List RegionAbs)
    (outTable : List ((SlotKey × DataTy) × DataVal)) (links : List ProjReleaseLink) (ρ : SemEnv E) :
    applyProjLinksNestedITree edgeChildTys (absList.map (taintAbsOf ids b)) outTable links ρ =
      applyProjLinksNestedITree edgeChildTys absList outTable links ρ := by
  induction links generalizing ρ with
  | nil => rfl
  | cons link rest ih =>
    dsimp only [applyProjLinksNestedITree]
    cases ρ.getBack link.ancId with
    | none => rfl
    | some backAnc =>
      simp only [List.find?_map, Function.comp_def, taintAbsOf_absId]
      cases absList.find? (fun B => B.absId == link.ancId) with
      | none => simp only [Option.map_none]; exact ih _
      | some B =>
        simp only [Option.map_some, taintAbsOf_pendingProjLoansData, taintAbsOf_childOutSlotData]
        exact ih _

@[simp] theorem taintAbsIds_applyChildOutsITree {E : Effect} (ids : List AbsId) (b : Bool)
    (prodId : AbsId) (edgeSlices : AbsId → List DataVal)
    (edgeChildTys : AbsId → AbsId → List DataTy) (absList : List RegionAbs) (ρ : SemEnv E) :
    applyChildOutsITree prodId edgeSlices edgeChildTys (absList.map (taintAbsOf ids b)) ρ =
      applyChildOutsITree prodId edgeSlices edgeChildTys absList ρ := by
  induction absList generalizing ρ with
  | nil => rfl
  | cons C rest ih =>
    simp only [List.map_cons, applyChildOutsITree, taintAbsOf_waitsOn, taintAbsOf_absId,
      taintAbsOf_allInSlotData]
    split
    · have hC : ((taintAbsOf ids b C).removeWaitsOn prodId).allInSlotData edgeChildTys =
          (C.removeWaitsOn prodId).allInSlotData edgeChildTys := by
        cases b
        · rfl
        · by_cases hc : C.absId ∈ ids
          · simp [taintAbsOf_mem_true hc, taintAbsNoPureShr, RegionAbs.removeWaitsOn]; rfl
          · simp [taintAbsOf_not_mem true hc]
      rw [hC]; cases ρ.getBack C.absId <;> exact ih _
    · exact ih ρ

@[simp] theorem taintAbsIds_applyReorgEndAbsNestedITree {E : Effect} {R : Type}
    (ids : List AbsId) (b : Bool) (A : RegionAbs) (absPreResolve : List RegionAbs)
    (Ω_rem_afterProjs : State) (links : List ProjReleaseLink)
    (pairs : List (Unnamed × SymId × Ty))
    (nestedPairs : List (Unnamed × Loan × SymId × Ty)) (k_shr : ContITree E R) :
    applyReorgEndAbsNestedITree (taintAbsOf ids b A) (absPreResolve.map (taintAbsOf ids b))
      (taintAbsIds ids b Ω_rem_afterProjs) links pairs nestedPairs k_shr =
      applyReorgEndAbsNestedITree A absPreResolve Ω_rem_afterProjs links pairs nestedPairs k_shr := by
  cases b
  · have h1 : taintAbsOf ids false A = A := rfl
    have h2 : absPreResolve.map (taintAbsOf ids false) = absPreResolve := by
      have hf : taintAbsOf ids false = id := funext fun _ => rfl
      rw [hf, List.map_id]
    rw [h1, h2]; rfl
  · funext ρ
    simp only [applyReorgEndAbsNestedITree, taintAbsOf_absId, taintAbsOf_edgeOutTysFor,
      taintAbsIds_edgeChildTysOf, taintAbsOf_allOutSlotData, taintAbsOf_edgeOutTys,
      taintAbsIds_applyPendingLoanWrapsITree, taintAbsIds_abs,
      taintAbsIds_applyProjLinksNestedITree, taintAbsIds_applyChildOutsITree]

@[simp] theorem taintAbsIds_applyReorgSplitPendingMutITree {E : Effect} {R_eff : Type}
    (ids : List AbsId) (b : Bool) (Ω : State) (h_loan h_borrow : Hole) (pipeId : AbsId)
    (ℓ : Loan) (τ_in : Ty) (R_reg : List RegionVar) (pre_p suf_p : List AbsProj)
    (k : ContITree E R_eff) :
    applyReorgSplitPendingMutITree (taintAbsIds ids b Ω) h_loan h_borrow pipeId ℓ τ_in R_reg pre_p suf_p k =
      applyReorgSplitPendingMutITree Ω h_loan h_borrow pipeId ℓ τ_in R_reg pre_p suf_p k := by
  cases b
  · rfl
  · dsimp only [applyReorgSplitPendingMutITree]
    simp only [taintAbsIds_edgeChildTysOf, taintAbsIds_holeToITreeState, taintAbsIds_lookup,
      taintAbsIds_findAbs?]
    cases holeToITreeState Ω h_borrow with
    | none => rfl
    | some m_v =>
      cases h_loan.root with
      | id _ => rfl
      | abs absId _ =>
        cases Ω.lookup h_borrow <;> try rfl
        rename_i vb; cases vb with
        | borrowMut _ v_gb =>
          cases Ω.findAbs? pipeId with
          | none => rfl
          | some A_pipe =>
            simp only [Option.map_some]
            cases Ω.findAbs? absId with
            | none => rfl
            | some A_outer =>
              simp only [Option.map_some, taintAbsIds_update]
              cases Ω.update h_borrow _ with
              | none => rfl
              | some Ω₁ =>
                simp only [Option.map_some, taintAbsIds_update]
                cases Ω₁.update h_loan _ with
                | none => rfl
                | some Ω₂ =>
                  simp only [Option.map_some, taintAbsIds_findAbs?]
                  cases Ω₂.findAbs? absId with
                  | none => rfl
                  | some A_outer' =>
                    simp only [Option.map_some, taintAbsOf_allOutSlotData, taintAbsOf_allInSlotData,
                      taintAbsOf_vals, taintAbsOf_absId, taintAbsOf_regions, taintAbsOf_waitsOn,
                      taintAbsOf_edgeOutTys]
                    have hEq : ({ absId := A_pipe.absId, regions := A_pipe.regions,
                                  vals := A_pipe.vals ++ (splitPendingByTy R_reg v_gb τ_in).2.1,
                                  projs := pre_p ++ suf_p ++ (splitPendingByTy R_reg v_gb τ_in).2.2,
                                  waitsOn := A_pipe.waitsOn, edgeOutTys := A_pipe.edgeOutTys,
                                  noPureShr := (taintAbsOf ids true A_pipe).noPureShr || !noShrPipeSymB R_reg v_gb } : RegionAbs).allOutSlotData =
                               ({ absId := A_pipe.absId, regions := A_pipe.regions,
                                  vals := A_pipe.vals ++ (splitPendingByTy R_reg v_gb τ_in).2.1,
                                  projs := pre_p ++ suf_p ++ (splitPendingByTy R_reg v_gb τ_in).2.2,
                                  waitsOn := A_pipe.waitsOn, edgeOutTys := A_pipe.edgeOutTys,
                                  noPureShr := A_pipe.noPureShr || !noShrPipeSymB R_reg v_gb } : RegionAbs).allOutSlotData := rfl
                    rw [hEq]
        | _ => rfl

@[simp] theorem taintAbsIds_applyReorgSplitPendingMultiITree {E : Effect} {R_eff : Type}
    (ids : List AbsId) (b : Bool) (Ω : State) (h_loan h_borrow : Hole)
    (ℓ : Loan) (τ_in : Ty) (targets : List SplitPendingTarget) (k : ContITree E R_eff) :
    applyReorgSplitPendingMultiITree (taintAbsIds ids b Ω) h_loan h_borrow ℓ τ_in targets k =
      applyReorgSplitPendingMultiITree Ω h_loan h_borrow ℓ τ_in targets k := by
  cases b
  · rfl
  · dsimp only [applyReorgSplitPendingMultiITree]
    simp only [taintAbsIds_edgeChildTysOf, taintAbsIds_holeToITreeState, taintAbsIds_lookup,
      taintAbsIds_findAbs?]
    cases holeToITreeState Ω h_borrow with
    | none => rfl
    | some m_v =>
      cases h_loan.root with
      | id _ => rfl
      | abs absId _ =>
        cases Ω.lookup h_borrow <;> try rfl
        rename_i vb; cases vb with
        | borrowMut _ v_gb =>
          dsimp only
          cases Ω.findAbs? absId with
          | none => simp only [Option.map_none]
          | some A_outer =>
            simp only [Option.map_some, taintAbsIds_update]
            cases Ω.update h_borrow _ with
            | none => simp only [Option.map_none]
            | some Ω₁ =>
              simp only [Option.map_some, taintAbsIds_update]
              cases Ω₁.update h_loan _ with
              | none => simp only [Option.map_none]
              | some Ω₂ =>
                simp only [Option.map_some, taintAbsIds_findAbs?]
                cases Ω₂.findAbs? absId with
                | none => simp only [Option.map_none]
                | some A_outer' =>
                  simp only [Option.map_some, taintAbsOf_allInSlotData]
                  funext ρ
                  have hfold : ∀ (ts : List SplitPendingTarget) (ρ₀ : SemEnv E),
                      ts.foldlM (fun ρ_acc t =>
                        match Option.map (taintAbsOf ids true) (Ω₂.findAbs? t.pipeId), ρ_acc.getBack t.pipeId with
                        | some A_pipe, some backPipe =>
                          some (ρ_acc.setBack t.pipeId fun pipeInVals =>
                            ITree.bind (backPipe pipeInVals) fun pipeOutVals =>
                              .ret (({ absId := A_pipe.absId, regions := A_pipe.regions,
                                       vals := A_pipe.vals ++ (splitPendingByTyDag t.R_reg v_gb τ_in).2.1,
                                       projs := t.pre_p ++ t.suf_p ++ (splitPendingByTyDag t.R_reg v_gb τ_in).2.2,
                                       waitsOn := A_pipe.waitsOn, edgeOutTys := A_pipe.edgeOutTys,
                                       noPureShr := A_pipe.noPureShr || !noShrPipeSymB t.R_reg v_gb } : RegionAbs).allOutSlotData.map
                                  (lookupSlotDataVal (pipeResolvedOutTableDag t.R_reg
                                    (match giveBackDataTyDag? t.R_reg τ_in with
                                    | some dty => lookupSlotDataVal (A_pipe.allOutSlotData.zip pipeOutVals) (.pending ℓ t.R_reg, dty)
                                    | none => .lit .unit) v_gb τ_in ++ A_pipe.allOutSlotData.zip pipeOutVals)) ++
                                pipeOutVals.drop A_pipe.allOutSlotData.length))
                        | _, _ => none) ρ₀ =
                      ts.foldlM (fun ρ_acc t =>
                        match Ω₂.findAbs? t.pipeId, ρ_acc.getBack t.pipeId with
                        | some A_pipe, some backPipe =>
                          some (ρ_acc.setBack t.pipeId fun pipeInVals =>
                            ITree.bind (backPipe pipeInVals) fun pipeOutVals =>
                              .ret (({ absId := A_pipe.absId, regions := A_pipe.regions,
                                       vals := A_pipe.vals ++ (splitPendingByTyDag t.R_reg v_gb τ_in).2.1,
                                       projs := t.pre_p ++ t.suf_p ++ (splitPendingByTyDag t.R_reg v_gb τ_in).2.2,
                                       waitsOn := A_pipe.waitsOn, edgeOutTys := A_pipe.edgeOutTys,
                                       noPureShr := A_pipe.noPureShr || !noShrPipeSymB t.R_reg v_gb } : RegionAbs).allOutSlotData.map
                                  (lookupSlotDataVal (pipeResolvedOutTableDag t.R_reg
                                    (match giveBackDataTyDag? t.R_reg τ_in with
                                    | some dty => lookupSlotDataVal (A_pipe.allOutSlotData.zip pipeOutVals) (.pending ℓ t.R_reg, dty)
                                    | none => .lit .unit) v_gb τ_in ++ A_pipe.allOutSlotData.zip pipeOutVals)) ++
                                pipeOutVals.drop A_pipe.allOutSlotData.length))
                        | _, _ => none) ρ₀ := by
                    intro ts
                    induction ts with
                    | nil => intro _; rfl
                    | cons t ts ih =>
                      intro ρ₀
                      simp only [List.foldlM_cons, bind, Option.bind]
                      cases ht : Ω₂.findAbs? t.pipeId with
                      | none => rfl
                      | some A_pipe =>
                        cases ρ₀.getBack t.pipeId with
                        | none => rfl
                        | some backPipe =>
                          simp only [Option.map_some, taintAbsOf_allOutSlotData, taintAbsOf_vals,
                            taintAbsOf_absId, taintAbsOf_regions, taintAbsOf_waitsOn,
                            taintAbsOf_edgeOutTys]
                          have hEqP : ({ absId := A_pipe.absId, regions := A_pipe.regions,
                                         vals := A_pipe.vals ++ (splitPendingByTyDag t.R_reg v_gb τ_in).2.1,
                                         projs := t.pre_p ++ t.suf_p ++ (splitPendingByTyDag t.R_reg v_gb τ_in).2.2,
                                         waitsOn := A_pipe.waitsOn, edgeOutTys := A_pipe.edgeOutTys,
                                         noPureShr := (taintAbsOf ids true A_pipe).noPureShr || !noShrPipeSymB t.R_reg v_gb } : RegionAbs).allOutSlotData =
                                      ({ absId := A_pipe.absId, regions := A_pipe.regions,
                                         vals := A_pipe.vals ++ (splitPendingByTyDag t.R_reg v_gb τ_in).2.1,
                                         projs := t.pre_p ++ t.suf_p ++ (splitPendingByTyDag t.R_reg v_gb τ_in).2.2,
                                         waitsOn := A_pipe.waitsOn, edgeOutTys := A_pipe.edgeOutTys,
                                         noPureShr := A_pipe.noPureShr || !noShrPipeSymB t.R_reg v_gb } : RegionAbs).allOutSlotData := rfl
                          simp only [hEqP]
                          exact ih _
                  cases ρ.getBack absId with
                  | none => rfl
                  | some backOuter =>
                    exact congrArg (fun x => match some backOuter, x with
                      | some backOuter, some ρ_pipes =>
                        ITree.bind (m_v ρ) fun dv_v =>
                          k (ρ_pipes.setBack absId fun remVals =>
                            let remTable := (A_outer'.allInSlotData Ω.edgeChildTysOf).zip remVals
                            let dv_loan := outerMergeLoansVal remTable
                              (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_gb τ_in).1 dv_v
                            let fullTable := ((SlotKey.loan ℓ, eraseTyData τ_in), dv_loan) :: remTable
                            let fullArgs := (A_outer.allInSlotData Ω.edgeChildTysOf).map (lookupSlotDataVal fullTable)
                            backOuter (fullArgs ++ remVals.drop (A_outer'.allInSlotData Ω.edgeChildTysOf).length))
                      | _, _ => ITree.ub) (hfold targets ρ)
        | _ => rfl

@[simp] theorem taintAbsIds_synthesizeAbsPermITree {E : Effect} {R : Type} (ids : List AbsId)
    (b : Bool) (A : RegionAbs) (vals' : List Val) (k_r : ContITree E R) :
    synthesizeAbsPermITree (taintAbsOf ids b A) vals' k_r =
      synthesizeAbsPermITree A vals' k_r := by
  funext ρ
  cases b
  · rfl
  · by_cases hc : A.absId ∈ ids
    · simp [synthesizeAbsPermITree, taintAbsOf_mem_true hc, taintAbsNoPureShr]; rfl
    · simp [taintAbsOf_not_mem true hc]

@[simp] theorem taintAbsIds_synthesizeAbsPermProjsITree {E : Effect} {R : Type} (ids : List AbsId)
    (b : Bool) (A : RegionAbs) (projs' : List AbsProj) (k_r : ContITree E R) :
    synthesizeAbsPermProjsITree (taintAbsOf ids b A) projs' k_r =
      synthesizeAbsPermProjsITree A projs' k_r := by
  funext ρ
  cases b
  · rfl
  · by_cases hc : A.absId ∈ ids
    · simp [synthesizeAbsPermProjsITree, taintAbsOf_mem_true hc, taintAbsNoPureShr]; rfl
    · simp [taintAbsOf_not_mem true hc]

@[simp] theorem taintAbsIds_synthesizeSplitProjLoansITree {E : Effect} {R : Type}
    (ids : List AbsId) (b : Bool) (A : RegionAbs) (σ : SymId) (τ₁ : Ty) (R₁ : List RegionVar)
    (τ₂ : Ty) (R₂ : List RegionVar) (τ : Ty) (Rs : List RegionVar) (pre suf : List AbsProj)
    (k_r : ContITree E R) :
    synthesizeSplitProjLoansITree (taintAbsOf ids b A) σ τ₁ R₁ τ₂ R₂ τ Rs pre suf k_r =
      synthesizeSplitProjLoansITree A σ τ₁ R₁ τ₂ R₂ τ Rs pre suf k_r := by
  funext ρ
  cases b
  · rfl
  · by_cases hc : A.absId ∈ ids
    · simp [synthesizeSplitProjLoansITree, taintAbsOf_mem_true hc, taintAbsNoPureShr]; rfl
    · simp [taintAbsOf_not_mem true hc]

@[simp] theorem taintAbsIds_synthesizeSplitProjBorrowsITree {E : Effect} {R : Type}
    (ids : List AbsId) (b : Bool) (A : RegionAbs) (σ : SymId) (τ₁ : Ty) (R₁ : List RegionVar)
    (τ₂ : Ty) (R₂ : List RegionVar) (τ : Ty) (Rs : List RegionVar) (pre suf : List AbsProj)
    (k_r : ContITree E R) :
    synthesizeSplitProjBorrowsITree (taintAbsOf ids b A) σ τ₁ R₁ τ₂ R₂ τ Rs pre suf k_r =
      synthesizeSplitProjBorrowsITree A σ τ₁ R₁ τ₂ R₂ τ Rs pre suf k_r := by
  funext ρ
  cases b
  · rfl
  · by_cases hc : A.absId ∈ ids
    · simp [synthesizeSplitProjBorrowsITree, taintAbsOf_mem_true hc, taintAbsNoPureShr]; rfl
    · simp [taintAbsOf_not_mem true hc]

@[simp] theorem cancelProjOutTable_taintAbsOf (ids : List AbsId) (b : Bool) (A₀ A₁ : RegionAbs)
    (outTable₁ : List ((SlotKey × DataTy) × DataVal)) :
    cancelProjOutTable (taintAbsOf ids b A₀) (taintAbsOf ids b A₁) outTable₁ =
      cancelProjOutTable A₀ A₁ outTable₁ := by
  simp only [cancelProjOutTable, taintAbsOf_projs]

@[simp] theorem remapWaitingBacks_map_taintAbsOf {E : Effect} (ids : List AbsId) (b : Bool)
    (a_new a₀ a₁ : AbsId) (edgeTys : AbsId → AbsId → List DataTy)
    (absList : List RegionAbs) (ρ : SemEnv E) :
    remapWaitingBacks a_new a₀ a₁ edgeTys (absList.map (taintAbsOf ids b)) ρ =
      remapWaitingBacks a_new a₀ a₁ edgeTys absList ρ := by
  induction absList generalizing ρ with
  | nil => rfl
  | cons C rest ih =>
    simp only [List.map_cons, remapWaitingBacks, taintAbsOf_absId, taintAbsOf_waitsOn,
      taintAbsOf_allInSlotData]
    have hC (f : AbsId → AbsId → List DataTy) :
        (((taintAbsOf ids b C).rewriteWaitsOn a_new a₀).rewriteWaitsOn a_new a₁).allInSlotData f =
        ((C.rewriteWaitsOn a_new a₀).rewriteWaitsOn a_new a₁).allInSlotData f := by
      cases b
      · rfl
      · by_cases hc : C.absId ∈ ids
        · simp [taintAbsOf_mem_true hc, taintAbsNoPureShr, RegionAbs.rewriteWaitsOn]; rfl
        · simp [taintAbsOf_not_mem true hc]
    split
    · cases ρ.getBack C.absId with
      | none => exact ih _
      | some backC =>
        dsimp only
        rw [hC]
        exact ih _
    · exact ih ρ

@[simp] theorem remapParentWaitingBacks_map_taintAbsOf {E : Effect} (ids : List AbsId) (b : Bool)
    (a_new a₀ a₁ : AbsId) (edgeTys : AbsId → AbsId → List DataTy)
    (absList : List RegionAbs) (ρ : SemEnv E) :
    remapParentWaitingBacks a_new a₀ a₁ edgeTys (absList.map (taintAbsOf ids b)) ρ =
      remapParentWaitingBacks a_new a₀ a₁ edgeTys absList ρ := by
  induction absList generalizing ρ with
  | nil => rfl
  | cons C rest ih =>
    simp only [List.map_cons, remapParentWaitingBacks, taintAbsOf_absId, taintAbsOf_waitsOn,
      taintAbsOf_allInSlotData]
    have hC (f : AbsId → AbsId → List DataTy) :
        (((taintAbsOf ids b C).rewriteWaitsOn a_new a₀).rewriteWaitsOn a_new a₁).allInSlotData f =
        ((C.rewriteWaitsOn a_new a₀).rewriteWaitsOn a_new a₁).allInSlotData f := by
      cases b
      · rfl
      · by_cases hc : C.absId ∈ ids
        · simp [taintAbsOf_mem_true hc, taintAbsNoPureShr, RegionAbs.rewriteWaitsOn]; rfl
        · simp [taintAbsOf_not_mem true hc]
    split
    · cases ρ.getBack C.absId with
      | none => exact ih _
      | some backC =>
        dsimp only
        rw [hC]
        exact ih _
    · exact ih ρ

@[simp] theorem taintAbsIds_synthesizeMergeAbsWaitsITree {E : Effect} {R : Type}
    (ids : List AbsId) (b : Bool) (Ω_l : State) (A₀ A₁ A : RegionAbs) (k_r : ContITree E R) :
    synthesizeMergeAbsWaitsITree (taintAbsIds ids b Ω_l) (taintAbsOf ids b A₀) (taintAbsOf ids b A₁)
      (taintAbsOf ids b A) k_r = synthesizeMergeAbsWaitsITree Ω_l A₀ A₁ A k_r := by
  funext ρ
  simp only [synthesizeMergeAbsWaitsITree, taintAbsIds_edgeChildTysOf, taintAbsOf_absId,
    taintAbsOf_edgeOutTysFor, taintAbsOf_allInSlotData, taintAbsOf_allOutSlotData,
    taintAbsOf_outSlotData, cancelProjOutTable_taintAbsOf, taintAbsIds_abs,
    remapWaitingBacks_map_taintAbsOf]

@[simp] theorem taintAbsIds_synthesizeMergeParentChildITree {E : Effect} {R : Type}
    (ids : List AbsId) (b : Bool) (Ω_l : State) (A₀ A₁ A : RegionAbs) (k_r : ContITree E R) :
    synthesizeMergeParentChildITree (taintAbsIds ids b Ω_l) (taintAbsOf ids b A₀) (taintAbsOf ids b A₁)
      (taintAbsOf ids b A) k_r = synthesizeMergeParentChildITree Ω_l A₀ A₁ A k_r := by
  funext ρ
  simp only [synthesizeMergeParentChildITree, taintAbsIds_edgeChildTysOf, taintAbsOf_absId,
    taintAbsOf_edgeOutTysFor, taintAbsOf_allInSlotData, taintAbsOf_allOutSlotData,
    taintAbsOf_outSlotData, cancelProjOutTable_taintAbsOf, taintAbsIds_abs,
    remapParentWaitingBacks_map_taintAbsOf]

end ExtraMutators

/-! ## Section 2: Operational, Projection, and ITree Judgment Transport -/

section OpAndProjTransport

theorem taintAbsIds_copyVal (ids : List AbsId) (b : Bool) {m : SymMode} {Ω : State} {v v' : Val}
    (h : CopyVal m Ω v v') : CopyVal m (taintAbsIds ids b Ω) v v' := by
  induction h with
  | scalar l => exact .scalar l
  | rawPtr bi off τ => exact .rawPtr bi off τ
  | sharedBorrow ℓ τ => exact .sharedBorrow ℓ τ
  | sharedLoan _ ih => exact .sharedLoan ih
  | sumLeft _ ih => exact .sumLeft ih
  | sumRight _ ih => exact .sumRight ih
  | pair _ _ hdisj ih₀ ih₁ => exact .pair ih₀ ih₁ hdisj
  | @sym σ σ' τ hm hfresh hcopy =>
    exact .sym hm ((taintAbsIds_freshSym ids b Ω σ').mpr hfresh) hcopy

theorem taintAbsIds_resolvePlace (ids : List AbsId) (b : Bool) {Ω : State} {k : Cap} {p : Place} {h : Hole}
    (hr : ResolvePlace Ω k p h) : ResolvePlace (taintAbsIds ids b Ω) k p h := by
  refine @ResolvePlace.rec Ω
    (fun k p h _ => ResolvePlace (taintAbsIds ids b Ω) k p h)
    (fun k p h _ => ResolvePlaceIn (taintAbsIds ids b Ω) k p h)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hr
  · intro _ x _ hdom; exact .base (by simpa [State.inDom, taintAbsIds_apply] using hdom)
  · intro _ _ _ _ _ _ hl ih; exact .projPairFst ih (by simpa [taintAbsIds_lookup] using hl)
  · intro _ _ _ _ _ _ hl hfst ih; exact .projPairSnd ih (by simpa [taintAbsIds_lookup] using hl) hfst
  · intro _ _ _ _ _ _ hl ih; exact .projSumLeft ih (by simpa [taintAbsIds_lookup] using hl)
  · intro _ _ _ _ _ _ hl ih; exact .projSumRight ih (by simpa [taintAbsIds_lookup] using hl)
  · intro _ _ _ _ _ hk _ hl ih; exact .derefMutBorrow hk ih (by simpa [taintAbsIds_lookup] using hl)
  · intro _ _ _ _ _ _ _ hl hloan ih
    exact .derefSharedBorrow ih (by simpa [taintAbsIds_lookup] using hl)
      (by simpa [taintAbsIds_lookup] using hloan)
  · intro _ _ _ _ ih; exact .sub ih
  · intro _ _ _ _ _ hl ih; exact .sharedLoan ih (by simpa [taintAbsIds_lookup] using hl)

theorem taintAbsIds_resolvePlaceIn (ids : List AbsId) (b : Bool) {Ω : State} {k : Cap} {p : Place} {h : Hole}
    (hr : ResolvePlaceIn Ω k p h) : ResolvePlaceIn (taintAbsIds ids b Ω) k p h := by
  refine @ResolvePlaceIn.rec Ω
    (fun k p h _ => ResolvePlace (taintAbsIds ids b Ω) k p h)
    (fun k p h _ => ResolvePlaceIn (taintAbsIds ids b Ω) k p h)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hr
  · intro _ x _ hdom; exact .base (by simpa [State.inDom, taintAbsIds_apply] using hdom)
  · intro _ _ _ _ _ _ hl ih; exact .projPairFst ih (by simpa [taintAbsIds_lookup] using hl)
  · intro _ _ _ _ _ _ hl hfst ih; exact .projPairSnd ih (by simpa [taintAbsIds_lookup] using hl) hfst
  · intro _ _ _ _ _ _ hl ih; exact .projSumLeft ih (by simpa [taintAbsIds_lookup] using hl)
  · intro _ _ _ _ _ _ hl ih; exact .projSumRight ih (by simpa [taintAbsIds_lookup] using hl)
  · intro _ _ _ _ _ hk _ hl ih; exact .derefMutBorrow hk ih (by simpa [taintAbsIds_lookup] using hl)
  · intro _ _ _ _ _ _ _ hl hloan ih
    exact .derefSharedBorrow ih (by simpa [taintAbsIds_lookup] using hl)
      (by simpa [taintAbsIds_lookup] using hloan)
  · intro _ _ _ _ ih; exact .sub ih
  · intro _ _ _ _ _ hl ih; exact .sharedLoan ih (by simpa [taintAbsIds_lookup] using hl)

theorem taintAbsIds_readPlace (ids : List AbsId) (b : Bool) {Ω : State} {k : Cap} {p : Place} {v : Val}
    (hr : ReadPlace Ω k p v) : ReadPlace (taintAbsIds ids b Ω) k p v := by
  rcases hr with ⟨hres, hlook, hsize⟩
  exact ⟨taintAbsIds_resolvePlace ids b hres, by simpa [taintAbsIds_lookup] using hlook, hsize⟩

theorem taintAbsIds_evalOp (ids : List AbsId) (b : Bool) {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (he : EvalOp m Ω op v Ω') : EvalOp m (taintAbsIds ids b Ω) op v (taintAbsIds ids b Ω') := by
  induction he with
  | move hres hlook hvalid hupd hsize =>
    exact .move (taintAbsIds_resolvePlace ids b hres) (by simpa [taintAbsIds_lookup] using hlook)
      hvalid (by simp [taintAbsIds_update, hupd]) hsize
  | copy hread hcopy =>
    exact .copy (taintAbsIds_readPlace ids b hread) (taintAbsIds_copyVal ids b hcopy)
  | const l => exact .const l
  | sumLeft _ ih => exact .sumLeft ih
  | sumRight _ ih => exact .sumRight ih
  | pair _ _ hdisj ih₀ ih₁ =>
    exact .pair ih₀ ih₁ (fun σ hv₀ hmem => hdisj σ hv₀ (fun id w hid => hmem id w (by simpa [taintAbsIds_apply] using hid)))

theorem taintAbsIds_evalRval (ids : List AbsId) (b : Bool) {m : SymMode} {Ω Ω' : State} {rv : Rval} {v : Val}
    (he : EvalRval m Ω rv v Ω') : EvalRval m (taintAbsIds ids b Ω) rv v (taintAbsIds ids b Ω') := by
  cases he with
  | op he => exact .op (taintAbsIds_evalOp ids b he)
  | mutBorrow hres hl hv hfr hupd hsize hty =>
    exact .mutBorrow (taintAbsIds_resolvePlace ids b hres) (by simpa [taintAbsIds_lookup] using hl)
      hv (by simpa [taintAbsIds_freshLoan] using hfr) (by simp [taintAbsIds_update, hupd]) hsize hty
  | sharedBorrow hres hl hv hloan hupd huniq =>
    rcases hloan with ⟨v'', h1, h2⟩ | ⟨h1, hfr, h2⟩
    · exact .sharedBorrow (taintAbsIds_resolvePlace ids b hres) (by simpa [taintAbsIds_lookup] using hl)
        hv (Or.inl ⟨v'', h1, h2⟩) (by simp [taintAbsIds_update, hupd]) (by simpa [taintAbsIds_uniqueAbsIn] using huniq)
    · exact .sharedBorrow (taintAbsIds_resolvePlace ids b hres) (by simpa [taintAbsIds_lookup] using hl)
        hv (Or.inr ⟨h1, by simpa [taintAbsIds_freshLoan] using hfr, h2⟩)
        (by simp [taintAbsIds_update, hupd]) (by simpa [taintAbsIds_uniqueAbsIn] using huniq)
  | reservedBorrow hres hl hv hloan hupd =>
    rcases hloan with ⟨v'', h1, h2⟩ | ⟨h1, hfr, h2⟩
    · exact .reservedBorrow (taintAbsIds_resolvePlace ids b hres) (by simpa [taintAbsIds_lookup] using hl)
        hv (Or.inl ⟨v'', h1, h2⟩) (by simp [taintAbsIds_update, hupd])
    · exact .reservedBorrow (taintAbsIds_resolvePlace ids b hres) (by simpa [taintAbsIds_lookup] using hl)
        hv (Or.inr ⟨h1, by simpa [taintAbsIds_freshLoan] using hfr, h2⟩) (by simp [taintAbsIds_update, hupd])
  | unOpNeg he => exact .unOpNeg (taintAbsIds_evalOp ids b he)
  | unOpNot he => exact .unOpNot (taintAbsIds_evalOp ids b he)
  | binOpAdd h0 h1 => exact .binOpAdd (taintAbsIds_evalOp ids b h0) (taintAbsIds_evalOp ids b h1)
  | binOpSub h0 h1 => exact .binOpSub (taintAbsIds_evalOp ids b h0) (taintAbsIds_evalOp ids b h1)
  | binOpMul h0 h1 => exact .binOpMul (taintAbsIds_evalOp ids b h0) (taintAbsIds_evalOp ids b h1)
  | binOpLe h0 h1 => exact .binOpLe (taintAbsIds_evalOp ids b h0) (taintAbsIds_evalOp ids b h1)
  | binOpEq h0 h1 => exact .binOpEq (taintAbsIds_evalOp ids b h0) (taintAbsIds_evalOp ids b h1)
  | unOpNegSym hm he hfr =>
    exact .unOpNegSym hm (taintAbsIds_evalOp ids b he) (by simpa [taintAbsIds_freshSym] using hfr)
  | unOpNotSym hm he hfr =>
    exact .unOpNotSym hm (taintAbsIds_evalOp ids b he) (by simpa [taintAbsIds_freshSym] using hfr)
  | binOpArithSym hm hb h0 h1 hv0 hv1 hs hfr =>
    exact .binOpArithSym hm hb (taintAbsIds_evalOp ids b h0) (taintAbsIds_evalOp ids b h1)
      hv0 hv1 hs (by simpa [taintAbsIds_freshSym] using hfr)
  | binOpCmpSym hm hb h0 h1 hv0 hv1 hs hfr =>
    exact .binOpCmpSym hm hb (taintAbsIds_evalOp ids b h0) (taintAbsIds_evalOp ids b h1)
      hv0 hv1 hs (by simpa [taintAbsIds_freshSym] using hfr)

theorem taintAbsIds_evalArgs (ids : List AbsId) (b : Bool) {m : SymMode} {Ω Ω' : State}
    {args : List Operand} {vs : List Val} (he : EvalArgs m Ω args vs Ω') :
    EvalArgs m (taintAbsIds ids b Ω) args vs (taintAbsIds ids b Ω') := by
  induction he with
  | nil _ => exact .nil _
  | cons hh _ ih => exact .cons (taintAbsIds_evalOp ids b hh) ih

theorem taintAbsIds_translateValITree {E : Effect} (ids : List AbsId) (b : Bool) {Ω : State}
    {v : Val} {f : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal} (ht : TranslateValITree Ω v f) :
    TranslateValITree (taintAbsIds ids b Ω) v f := by
  induction ht with
  | lit l => exact .lit l
  | rawPtr bi off τ => exact .rawPtr bi off τ
  | sym σ τ => exact .sym σ τ
  | symB σ τ => exact .symB σ τ
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih
  | borrowShr τ hf _ ih => exact .borrowShr τ (by simpa [taintAbsIds_findSharedLoanVal?] using hf) ih
  | borrowRes τ hf _ ih => exact .borrowRes τ (by simpa [taintAbsIds_findSharedLoanVal?] using hf) ih
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ

theorem taintAbsIds_holeOrValITree {E : Effect} (ids : List AbsId) (b : Bool) {Ω : State}
    {h : Hole} {v : Val} {f : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal}
    (hh : HoleOrValITree Ω h v f) : HoleOrValITree (taintAbsIds ids b Ω) h v f := by
  cases hh with
  | someHole hs => exact .someHole (by simpa [taintAbsIds_holeToITreeState] using hs)
  | noneHole hn ht =>
    exact .noneHole (by simpa [taintAbsIds_holeToITreeState] using hn) (taintAbsIds_translateValITree ids b ht)

theorem taintAbsIds_bindShrReleasesITree {E : Effect} {R : Type} (ids : List AbsId) (b : Bool)
    {Ω : State} {shrPairs : List (Unnamed × Loan × Ty)} {k k_out : ContITree E R}
    (hb : BindShrReleasesITree Ω shrPairs k k_out) :
    BindShrReleasesITree (taintAbsIds ids b Ω) shrPairs k k_out := by
  induction hb with
  | nil k => exact .nil k
  | cons he _ ih => exact .cons (taintAbsIds_translateValITree ids b he) ih

theorem taintAbsIds_releaseAbsValsI (ids : List AbsId) (b : Bool) {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hr : ReleaseAbsValsI Ω vs Ω' pairs shrPairs) :
    ReleaseAbsValsI (taintAbsIds ids b Ω) vs (taintAbsIds ids b Ω') pairs shrPairs := by
  induction hr with
  | nil _ => exact .nil _
  | plain hp _ ih => exact .plain hp ih
  | sharedBorrow hf _ ih =>
    rw [taintAbsIds_set] at ih
    exact .sharedBorrow (by simpa [taintAbsIds_apply] using hf) ih
  | @mutBorrow _ _ ℓ v' vs u σ τ pairs shrPairs hfa hfs hrest hsz hty hv hnn ih =>
    rw [taintAbsIds_set] at ih
    exact .mutBorrow (by simpa [taintAbsIds_apply] using hfa)
      (by simpa [taintAbsIds_freshSym] using hfs) ih hsz hty hv hnn

theorem taintAbsIds_releaseAbsProjsI (ids : List AbsId) (b : Bool) {Ω Ω' : State}
    {ps : List AbsProj} {links : List ProjReleaseLink}
    (hr : ReleaseAbsProjsI Ω ps Ω' links) :
    ReleaseAbsProjsI (taintAbsIds ids b Ω) ps (taintAbsIds ids b Ω') links := by
  induction hr with
  | nil _ => exact .nil _
  | @projBorrows _ _ σ τ τ' R R' ps ancId A_anc pre suf dty links
      ha hu hprojs hus hul hmask hnr hdtyChild hdtyAnc hrest ih =>
    rw [taintAbsIds_updateAbsProjs] at ih
    have hIn : ({ taintAbsOf ids b A_anc with projs := pre ++ suf } : RegionAbs).inSlotData =
        ({ A_anc with projs := pre ++ suf } : RegionAbs).inSlotData := by
      cases b
      · rfl
      · by_cases hc : A_anc.absId ∈ ids
        · simp [taintAbsOf_mem_true hc, taintAbsNoPureShr]; rfl
        · simp [taintAbsOf_not_mem true hc]
    simpa only [hIn, taintAbsOf_inSlotData] using ReleaseAbsProjsI.projBorrows
      (A_anc := taintAbsOf ids b A_anc)
      (by simp [taintAbsIds_findAbs?, ha])
      (by simpa [taintAbsIds_uniqueAbsAt] using hu)
      (by simpa [taintAbsOf_projs] using hprojs) hus
      (fun B hB hne p hp => by
        rw [taintAbsIds_abs] at hB
        rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
        exact hul B₀ hB₀ (by simpa using hne) p (by simpa using hp))
      hmask hnr hdtyChild hdtyAnc ih
  | @projBorrowsEmpty _ _ σ τ τ' R R' ps ancId A_anc pre suf links
      ha hu hprojs hus hul hmask hnr hdtyChild hdtyAnc hrest ih =>
    rw [taintAbsIds_updateAbsProjs] at ih
    exact .projBorrowsEmpty
      (A_anc := taintAbsOf ids b A_anc)
      (by simp [taintAbsIds_findAbs?, ha])
      (by simpa [taintAbsIds_uniqueAbsAt] using hu)
      (by simpa [taintAbsOf_projs] using hprojs) hus
      (fun B hB hne p hp => by
        rw [taintAbsIds_abs] at hB
        rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
        exact hul B₀ hB₀ (by simpa using hne) p (by simpa using hp))
      hmask hnr hdtyChild hdtyAnc ih

theorem taintAbsIds_releaseAbsValsNestedI (ids : List AbsId) (b : Bool) {projs : List AbsProj}
    {Ω Ω' : State} {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hr : ReleaseAbsValsNestedI projs Ω vs Ω' pairs nestedPairs shrPairs) :
    ReleaseAbsValsNestedI projs (taintAbsIds ids b Ω) vs (taintAbsIds ids b Ω')
      pairs nestedPairs shrPairs := by
  induction hr with
  | nil _ => exact .nil _
  | plain hp _ ih => exact .plain hp ih
  | sharedBorrow hf _ ih =>
    rw [taintAbsIds_set] at ih
    exact .sharedBorrow (by simpa [taintAbsIds_apply] using hf) ih
  | @mutBorrow _ _ ℓ v' vs u σ τ pairs nestedPairs shrPairs hfa hfs hrest hsz hty hv hnn ih =>
    rw [taintAbsIds_set] at ih
    exact .mutBorrow (by simpa [taintAbsIds_apply] using hfa)
      (by simpa [taintAbsIds_freshSym] using hfs) ih hsz hty hv hnn
  | mutBorrowPending hb hs hfa hfs _ hnp hnr ih =>
    rw [taintAbsIds_resolvePendingLoanProjs, taintAbsIds_set] at ih
    exact .mutBorrowPending hb hs (by simpa [taintAbsIds_apply] using hfa)
      (by simpa [taintAbsIds_freshSym] using hfs) ih hnp hnr

theorem taintAbsIds_rewriteBorrowShr (ids : List AbsId) (b : Bool) {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
    (hr : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁) :
    RewriteBorrowShr ℓ₀ ℓ₁ (taintAbsIds ids b Ω₀) (taintAbsIds ids b Ω₁) := by
  induction hr with
  | refl => exact .refl _
  | step _ hl hu huniq ih =>
    exact .step ih (by simpa [taintAbsIds_lookup] using hl)
      (by simp [taintAbsIds_update, hu]) (by simpa [taintAbsIds_uniqueAbsIn] using huniq)

theorem taintAbsIds_rewriteBorrowShrRes (ids : List AbsId) (b : Bool) {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
    (hr : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁) :
    RewriteBorrowShrRes ℓ₀ ℓ₁ (taintAbsIds ids b Ω₀) (taintAbsIds ids b Ω₁) := by
  induction hr with
  | refl => exact .refl _
  | stepShr _ hl hu huniq ih =>
    exact .stepShr ih (by simpa [taintAbsIds_lookup] using hl)
      (by simp [taintAbsIds_update, hu]) (by simpa [taintAbsIds_uniqueAbsIn] using huniq)
  | stepRes _ hl hu huniq ih =>
    exact .stepRes ih (by simpa [taintAbsIds_lookup] using hl)
      (by simp [taintAbsIds_update, hu]) (by simpa [taintAbsIds_uniqueAbsIn] using huniq)

theorem taintAbsIds_rewriteBorrowShrList (ids : List AbsId) (b : Bool) {splits : List (Loan × Loan)}
    {Ω₀ Ω₁ : State} (hr : RewriteBorrowShrList splits Ω₀ Ω₁) :
    RewriteBorrowShrList splits (taintAbsIds ids b Ω₀) (taintAbsIds ids b Ω₁) := by
  induction hr with
  | nil _ => exact .nil _
  | cons hs _ ih => exact .cons (taintAbsIds_rewriteBorrowShr ids b hs) ih

theorem taintAbsIds_sharedReborrowVal (ids : List AbsId) (b : Bool) {Ω : State}
    {v v_keep v_fresh : Val} {splits : List (Loan × Loan)} (hs : SharedReborrowVal Ω v v_keep v_fresh splits) :
    SharedReborrowVal (taintAbsIds ids b Ω) v v_keep v_fresh splits := by
  induction hs with
  | lit l => exact .lit l
  | rawPtr bi off τ => exact .rawPtr bi off τ
  | borrowShr ℓ τ => exact .borrowShr ℓ τ
  | sym hpl hfr hsz hty => exact .sym hpl (by simpa [taintAbsIds_freshSym] using hfr) hsz hty
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | pair _ _ hdisj ih₀ ih₁ => exact .pair ih₀ ih₁ hdisj
  | loanShr_keep _ ih => exact .loanShr_keep ih
  | loanShr_fresh _ ih => exact .loanShr_fresh ih
  | loanShr_split_keep _ ih => exact .loanShr_split_keep ih
  | loanShr_split_fresh _ ih => exact .loanShr_split_fresh ih

theorem taintAbsOf_mergeAbs (ids : List AbsId) (b : Bool) {A₀ A₁ A : RegionAbs}
    (hm : MergeAbs A₀ A₁ A) (hids : b = true → (A.absId ∈ ids ↔ A₀.absId ∈ ids ∨ A₁.absId ∈ ids)) :
    MergeAbs (taintAbsOf ids b A₀) (taintAbsOf ids b A₁) (taintAbsOf ids b A) := by
  induction hm with
  | union A₀ A₁ absId hwaits hstatic =>
    cases b
    · exact .union A₀ A₁ absId hwaits hstatic
    · have hc : ids.contains absId = (ids.contains A₀.absId || ids.contains A₁.absId) := by
        have hiff := hids rfl
        cases h0 : ids.contains A₀.absId <;> cases h1 : ids.contains A₁.absId <;>
          simp_all
      have hcs_eq : A₀.regions.contains staticRegion = A₁.regions.contains staticRegion := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hstatic
        rcases hstatic with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · rw [h0, h1]
        · rw [(RegionAbs.isStatic_iff A₀).mp h0, (RegionAbs.isStatic_iff A₁).mp h1]
      have hregStatic : ((A₀.regions ++ A₁.regions).eraseDups).contains staticRegion =
          A₀.regions.contains staticRegion := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.contains_iff_mem, List.mem_eraseDups, List.mem_append]
        have hs2 : staticRegion ∈ A₀.regions ↔ staticRegion ∈ A₁.regions := by
          simpa [List.contains_iff_mem] using Bool.eq_iff_iff.mp hcs_eq
        exact ⟨fun h => h.elim id hs2.mpr, Or.inl⟩
      have hEq : taintAbsOf ids true
          { absId := absId, regions := (A₀.regions ++ A₁.regions).eraseDups,
            vals := A₀.vals ++ A₁.vals, projs := A₀.projs ++ A₁.projs,
            waitsOn := dedupAbsIdsAux [] ((A₀.waitsOn ++ A₁.waitsOn).filter
              (fun id => id != A₀.absId && id != A₁.absId && id != absId)),
            edgeOutTys := A₀.edgeOutTys ++ A₁.edgeOutTys,
            noPureShr := A₀.noPureShr || A₁.noPureShr } =
          { absId := absId,
            regions := ((taintAbsOf ids true A₀).regions ++ (taintAbsOf ids true A₁).regions).eraseDups,
            vals := (taintAbsOf ids true A₀).vals ++ (taintAbsOf ids true A₁).vals,
            projs := (taintAbsOf ids true A₀).projs ++ (taintAbsOf ids true A₁).projs,
            waitsOn := dedupAbsIdsAux [] (((taintAbsOf ids true A₀).waitsOn ++ (taintAbsOf ids true A₁).waitsOn).filter
              (fun id => id != (taintAbsOf ids true A₀).absId && id != (taintAbsOf ids true A₁).absId && id != absId)),
            edgeOutTys := (taintAbsOf ids true A₀).edgeOutTys ++ (taintAbsOf ids true A₁).edgeOutTys,
            noPureShr := (taintAbsOf ids true A₀).noPureShr || (taintAbsOf ids true A₁).noPureShr } := by
        simp only [taintAbsOf_regions, taintAbsOf_vals, taintAbsOf_projs, taintAbsOf_waitsOn,
          taintAbsOf_absId, taintAbsOf_edgeOutTys]
        dsimp only [taintAbsOf, taintAbsNoPureShr]
        simp only [Bool.true_and, hc, hregStatic, ← hcs_eq]
        cases h0 : A₀.noPureShr <;> cases h1 : A₁.noPureShr <;>
          cases hs : A₀.regions.contains staticRegion <;>
          cases h2 : ids.contains A₀.absId <;> cases h3 : ids.contains A₁.absId <;>
          simp [h0, h1]
      rw [hEq]
      exact .union (taintAbsOf ids true A₀) (taintAbsOf ids true A₁) absId
        (by simpa using hwaits) (by simpa using hstatic)
  | @mutCancel A₀ A₁ A ℓ τ pre₀ suf₀ pre₁ suf₁ hv0 hv1 _ ih =>
    have hc₀ : { taintAbsOf ids b A₀ with vals := pre₀ ++ suf₀ } =
        taintAbsOf ids b { A₀ with vals := pre₀ ++ suf₀ } := by
      cases b
      · rfl
      · by_cases h : A₀.absId ∈ ids <;> simp [taintAbsOf, taintAbsNoPureShr, h]
    have hc₁ : { taintAbsOf ids b A₁ with vals := pre₁ ++ suf₁ } =
        taintAbsOf ids b { A₁ with vals := pre₁ ++ suf₁ } := by
      cases b
      · rfl
      · by_cases h : A₁.absId ∈ ids <;> simp [taintAbsOf, taintAbsNoPureShr, h]
    exact .mutCancel (by simpa [taintAbsOf_vals] using hv0) (by simpa [taintAbsOf_vals] using hv1)
      (by rw [hc₀, hc₁]; exact ih hids)
  | @sharedCancel A₀ A₁ A ℓ τ v pre₁ suf₁ hloan hv1 _ ih =>
    have hc₁ : { taintAbsOf ids b A₁ with vals := pre₁ ++ suf₁ } =
        taintAbsOf ids b { A₁ with vals := pre₁ ++ suf₁ } := by
      cases b
      · rfl
      · by_cases h : A₁.absId ∈ ids <;> simp [taintAbsOf, taintAbsNoPureShr, h]
    exact .sharedCancel (by simpa [taintAbsOf_vals] using hloan) (by simpa [taintAbsOf_vals] using hv1)
      (by rw [hc₁]; exact ih hids)
  | @projCancel A₀ A₁ A σ τ τ' R R' pre₀ suf₀ pre₁ suf₁ hp0 hp1 hm hnr _ ih =>
    have hc₀ : { taintAbsOf ids b A₀ with projs := pre₀ ++ suf₀ } =
        taintAbsOf ids b { A₀ with projs := pre₀ ++ suf₀ } := by
      cases b
      · rfl
      · by_cases h : A₀.absId ∈ ids <;> simp [taintAbsOf, taintAbsNoPureShr, h]
    have hc₁ : { taintAbsOf ids b A₁ with projs := pre₁ ++ suf₁ } =
        taintAbsOf ids b { A₁ with projs := pre₁ ++ suf₁ } := by
      cases b
      · rfl
      · by_cases h : A₁.absId ∈ ids <;> simp [taintAbsOf, taintAbsNoPureShr, h]
    exact .projCancel (by simpa [taintAbsOf_projs] using hp0) (by simpa [taintAbsOf_projs] using hp1)
      hm hnr (by rw [hc₀, hc₁]; exact ih hids)

theorem taintAbsOf_mergeAbsITree {E : Effect} {R : Type} (ids : List AbsId) (b : Bool)
    {A₀ A₁ A : RegionAbs} {k_r k_l : ContITree E R} (hm : MergeAbsITree A₀ A₁ A k_r k_l)
    (hids : b = true → (A.absId ∈ ids ↔ A₀.absId ∈ ids ∨ A₁.absId ∈ ids)) :
    MergeAbsITree (taintAbsOf ids b A₀) (taintAbsOf ids b A₁) (taintAbsOf ids b A) k_r k_l := by
  cases hm with
  | mk hmerge =>
    have hEq : synthesizeMergeAbsITree (taintAbsOf ids b A₀) (taintAbsOf ids b A₁)
        (taintAbsOf ids b A) k_r = synthesizeMergeAbsITree A₀ A₁ A k_r := by
      funext ρ
      simp only [synthesizeMergeAbsITree, taintAbsOf_absId, taintAbsOf_inSlotData,
        taintAbsOf_outSlotData, cancelProjOutTable_taintAbsOf]
    rw [← hEq]
    exact .mk (taintAbsOf_mergeAbs ids b hmerge hids)

@[simp] theorem taintAbsIds_projPartitionOk (ids : List AbsId) (b : Bool) (Ω : State)
    (inProjs : List AbsProj) :
    InstSig.projPartitionOk (taintAbsIds ids b Ω) inProjs =
      InstSig.projPartitionOk Ω inProjs := by
  cases b
  · rfl
  · dsimp only [InstSig.projPartitionOk]
    have hflat : ∀ (σ : SymId),
        (taintAbsIds ids true Ω).abs.flatMap (fun A => A.projs.filterMap fun
          | .projLoans σ' τ R => if σ' == σ then some (τ, R) else none
          | _ => none) =
        Ω.abs.flatMap (fun A => A.projs.filterMap fun
          | .projLoans σ' τ R => if σ' == σ then some (τ, R) else none
          | _ => none) := by
      intro σ
      rw [taintAbsIds_abs]
      induction Ω.abs with
      | nil => rfl
      | cons A As ih => simp only [List.map_cons, List.flatMap_cons, taintAbsOf_projs, ih]
    congr 1; funext σ; congr 1; exact hflat σ

theorem taintAbsIds_projInput (ids : List AbsId) (b : Bool) {Ω : State} {ρ : RegionVar}
    {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj}
    (hp : ProjInput Ω ρ v τ vals projs) :
    ProjInput (taintAbsIds ids b Ω) ρ v τ vals projs := by
  induction hp with
  | ignore hnr => exact .ignore hnr
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | sumLeft _ heq hnm ih => exact .sumLeft ih heq hnm
  | sumRight _ heq hnm ih => exact .sumRight ih heq hnm
  | shared hnb => exact .shared hnb
  | sharedOpaque hm hf hb heq hntr => exact .sharedOpaque hm hf hb heq hntr
  | sharedNested hb hu heq hfind _ ih =>
    exact .sharedNested hb hu heq (by simpa [taintAbsIds_findSharedLoanVal?] using hfind) ih
  | «mut» hnb => exact .mut hnb
  | symProj hr hf heq hh hnr => exact .symProj hr hf heq hh hnr

theorem taintAbsIds_projInputs (ids : List AbsId) (b : Bool) {Ω : State} {ρ : RegionVar}
    {vs : List Val} {τs : List Ty} {vals : List Val} {projs : List AbsProj}
    (hp : ProjInputs Ω ρ vs τs vals projs) :
    ProjInputs (taintAbsIds ids b Ω) ρ vs τs vals projs := by
  induction hp with
  | nil => exact .nil
  | cons hh _ ih => exact .cons (taintAbsIds_projInput ids b hh) ih

theorem taintAbsIds_wellTypedArg (ids : List AbsId) (b : Bool) {Ω : State} {regions : List RegionVar}
    {v : Val} {τ : Ty} (hw : WellTypedArg Ω regions v τ) :
    WellTypedArg (taintAbsIds ids b Ω) regions v τ := by
  induction hw with
  | symbolic hnb hpl hsz hty => exact .symbolic hnb hpl hsz hty
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | sumLeft _ heq ih => exact .sumLeft ih heq
  | sumRight _ heq ih => exact .sumRight ih heq
  | shared hm hnb hl hpl hsz hty =>
    exact .shared hm hnb (by simpa [taintAbsIds_lookup] using hl) hpl hsz hty
  | sharedOpaque hm hb hf hl heq1 heq2 hnr hntr =>
    exact .sharedOpaque hm hb hf (by simpa [taintAbsIds_lookup] using hl) heq1 heq2 hnr hntr
  | sharedNested hm hb hu hl _ heq ih =>
    exact .sharedNested hm hb hu (by simpa [taintAbsIds_lookup] using hl) ih heq
  | «mut» hm hnb hpl hsz hty => exact .mut hm hnb hpl hsz hty
  | symProj hb hf hr heq hh hnr hnr2 => exact .symProj hb hf hr heq hh hnr hnr2
  | @staticShared _ _ h_loan _ hnb hinStatic hloan hpl hsz hty hnr =>
    exact .staticShared hnb
      (by simpa [taintAbsIds_insideStaticAbs] using hinStatic)
      (by simpa [taintAbsIds_lookup] using hloan) hpl hsz hty hnr
  | @staticMut _ _ _ A hnb hA hst hloan hpl hsz hty hnr =>
    exact .staticMut (A := taintAbsOf ids b A) hnb
      (by rw [taintAbsIds_abs]; exact List.mem_map_of_mem hA)
      (by simpa using hst) (by simpa using hloan) hpl hsz hty hnr

theorem taintAbsIds_wellTypedArgs (ids : List AbsId) (b : Bool) {Ω : State} {regions : List RegionVar}
    {vs : List Val} {τs : List Ty} (hw : WellTypedArgs Ω regions vs τs) :
    WellTypedArgs (taintAbsIds ids b Ω) regions vs τs := by
  induction hw with
  | nil => exact .nil
  | cons hh _ ih => exact .cons (taintAbsIds_wellTypedArg ids b hh) ih

theorem taintAbsIds_wellTypedArgNested (ids : List AbsId) (b : Bool) {Ω : State}
    {regions : List RegionVar} {allowAny : Bool} {v : Val} {τ : Ty}
    (hw : WellTypedArgNested Ω regions allowAny v τ) :
    WellTypedArgNested (taintAbsIds ids b Ω) regions allowAny v τ := by
  induction hw with
  | base h => exact .base (taintAbsIds_wellTypedArg ids b h)
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | sumLeft _ heq ih => exact .sumLeft ih heq
  | sumRight _ heq ih => exact .sumRight ih heq
  | mutNested hm hb hf hns _ ih => exact .mutNested hm hb hf hns ih
  | symProjInner hb hf hr heq hnr hnr2 => exact .symProjInner hb hf hr heq hnr hnr2

theorem taintAbsIds_wellTypedArgsNested (ids : List AbsId) (b : Bool) {Ω : State}
    {regions : List RegionVar} {vs : List Val} {τs : List Ty}
    (hw : WellTypedArgsNested Ω regions vs τs) :
    WellTypedArgsNested (taintAbsIds ids b Ω) regions vs τs := by
  induction hw with
  | nil => exact .nil
  | cons hh _ ih => exact .cons (taintAbsIds_wellTypedArgNested ids b hh) ih

theorem taintAbsIds_projInputNested (ids : List AbsId) (b : Bool) {Ω : State} {ρ : RegionVar}
    {allowAny : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj}
    (hp : ProjInputNested Ω ρ allowAny v τ dir nest projs pipe) :
    ProjInputNested (taintAbsIds ids b Ω) ρ allowAny v τ dir nest projs pipe := by
  induction hp with
  | base h => exact .base (taintAbsIds_projInput ids b h)
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | sumLeft _ heq hnm ih => exact .sumLeft ih heq hnm
  | sumRight _ heq hnm ih => exact .sumRight ih heq hnm
  | mutNested hb hf hns _ ih => exact .mutNested hb hf hns ih
  | symProjInner hr hf heq hnr => exact .symProjInner hr hf heq hnr

theorem taintAbsIds_projInputsNested (ids : List AbsId) (b : Bool) {Ω : State} {ρ : RegionVar}
    {vs : List Val} {τs : List Ty} {dir nest : List Val} {projs pipe : List AbsProj}
    (hp : ProjInputsNested Ω ρ vs τs dir nest projs pipe) :
    ProjInputsNested (taintAbsIds ids b Ω) ρ vs τs dir nest projs pipe := by
  induction hp with
  | nil => exact .nil
  | cons hh _ ih => exact .cons (taintAbsIds_projInputNested ids b hh) ih

theorem taintAbsIds_projOutput (ids : List AbsId) (b : Bool) {Ω : State} {τ : Ty} {v : Val}
    {A : RegionVar → List Val × List AbsProj} (ho : ProjOutput Ω τ v A) :
    ProjOutput (taintAbsIds ids b Ω) τ v A := by
  induction ho with
  | symbolic hnb hfr => exact .symbolic hnb (by simpa [taintAbsIds_freshSym] using hfr)
  | pair _ _ hdisj ih₀ ih₁ => exact .pair ih₀ ih₁ hdisj
  | shared hf hfs hfl hnr hntr =>
    exact .shared hf (by simpa [taintAbsIds_freshSym] using hfs)
      (by simpa [taintAbsIds_freshLoan] using hfl) hnr hntr
  | sharedUnfold hb hu hfl _ hdisj ih =>
    exact .sharedUnfold hb hu (by simpa [taintAbsIds_freshLoan] using hfl) ih hdisj
  | «mut» hnb hfs hfl =>
    exact .mut hnb (by simpa [taintAbsIds_freshSym] using hfs) (by simpa [taintAbsIds_freshLoan] using hfl)
  | symProj hb hf hfr hh hnr => exact .symProj hb hf (by simpa [taintAbsIds_freshSym] using hfr) hh hnr

theorem taintAbsIds_projOutputNested (ids : List AbsId) (b : Bool) {Ω : State} {τ : Ty} {v : Val}
    {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj}
    (ho : ProjOutputNested Ω τ v A P) :
    ProjOutputNested (taintAbsIds ids b Ω) τ v A P := by
  induction ho with
  | base h => exact .base (taintAbsIds_projOutput ids b h)
  | pair _ _ hdisj ih₀ ih₁ => exact .pair ih₀ ih₁ hdisj
  | refMutNested hb hf hns hfl hfs hnr =>
    exact .refMutNested hb hf hns (by simpa [taintAbsIds_freshLoan] using hfl)
      (by simpa [taintAbsIds_freshSym] using hfs) hnr

theorem taintAbsIds_instSig (ids : List AbsId) (b : Bool) {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty} {As : List RegionAbs} {v_out : Val}
    (hi : InstSig Ω regions paramTys argVals retTy As v_out) :
    InstSig (taintAbsIds ids b Ω) regions paramTys argVals retTy As v_out := by
  cases hi with
  | mk hlen hnd hfr hty hin hout hshr hdisj hpp hop hnest hself noPureShr
      staticId hstDisj hstFr hnoStReg hpShape hrShape =>
    exact .mk hlen hnd (fun id hid => (taintAbsIds_freshAbsId ids b Ω id).mpr (hfr id hid))
      (taintAbsIds_wellTypedArgs ids b hty) (fun ρ hρ => taintAbsIds_projInputs ids b (hin ρ hρ))
      (taintAbsIds_projOutput ids b hout)
      (fun v hv ℓ hℓ => by
        obtain ⟨h, v_shr, hl⟩ := hshr v hv ℓ hℓ
        exact ⟨h, v_shr, by simpa [taintAbsIds_lookup] using hl⟩)
      hdisj (by simpa [taintAbsIds_projPartitionOk] using hpp) hop hnest hself noPureShr
      staticId hstDisj ((taintAbsIds_freshAbsId ids b Ω staticId).mpr hstFr) hnoStReg hpShape hrShape
  | mkNested hnest hself hndReg hlen hlenP hndAbs hfr hty hin hvals hout hshr hdisj hpp hop hws hord
      pCT oET noPureShr staticId hstDisj hstFr hnoStReg hpShape hrShape =>
    exact .mkNested hnest hself hndReg hlen hlenP hndAbs
      (fun id hid => (taintAbsIds_freshAbsId ids b Ω id).mpr (hfr id hid))
      (taintAbsIds_wellTypedArgsNested ids b hty)
      (fun ρ hρ => taintAbsIds_projInputsNested ids b (hin ρ hρ))
      hvals (taintAbsIds_projOutputNested ids b hout)
      (fun v hv ℓ hℓ => by
        obtain ⟨h, v_shr, hl⟩ := hshr v hv ℓ hℓ
        exact ⟨h, v_shr, by simpa [taintAbsIds_lookup] using hl⟩)
      hdisj (by simpa [taintAbsIds_projPartitionOk] using hpp) hop hws hord pCT oET noPureShr
      staticId hstDisj ((taintAbsIds_freshAbsId ids b Ω staticId).mpr hstFr) hnoStReg hpShape hrShape

theorem taintAbsIds_wellTypedArgDag (ids : List AbsId) (b : Bool) {Ω : State}
    {regions : List RegionVar} {allowAny : Bool} {v : Val} {τ : Ty}
    (hw : WellTypedArgDag Ω regions allowAny v τ) :
    WellTypedArgDag (taintAbsIds ids b Ω) regions allowAny v τ := by
  induction hw with
  | symbolic hnb hpl hsz hty => exact .symbolic hnb hpl hsz hty
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | sumLeft _ heq ih => exact .sumLeft ih heq
  | sumRight _ heq ih => exact .sumRight ih heq
  | shared hm hnb hl hpl hsz hty =>
    exact .shared hm hnb (by simpa [taintAbsIds_lookup] using hl) hpl hsz hty
  | sharedOpaque hm hb hf hl heq1 heq2 hnr hntr =>
    exact .sharedOpaque hm hb hf (by simpa [taintAbsIds_lookup] using hl) heq1 heq2 hnr hntr
  | sharedNested hm hb hu hl _ heq ih =>
    exact .sharedNested hm hb hu (by simpa [taintAbsIds_lookup] using hl) ih heq
  | «mut» hm hnb hpl hsz hty => exact .mut hm hnb hpl hsz hty
  | mutNested hm hb hs hns _ ih => exact .mutNested hm hb hs hns ih
  | symProj hb hf hr heq hh hnr hnr2 => exact .symProj hb hf hr heq hh hnr hnr2
  | symProjInner hb hs hr heq hnr hnr2 => exact .symProjInner hb hs hr heq hnr hnr2
  | @staticShared _ _ h_loan _ hnb hinStatic hloan hpl hsz hty hnr =>
    exact .staticShared hnb
      (by simpa [taintAbsIds_insideStaticAbs] using hinStatic)
      (by simpa [taintAbsIds_lookup] using hloan) hpl hsz hty hnr
  | @staticMut _ _ _ A hnb hA hst hloan hpl hsz hty hnr =>
    exact .staticMut (A := taintAbsOf ids b A) hnb
      (by rw [taintAbsIds_abs]; exact List.mem_map_of_mem hA)
      (by simpa using hst) (by simpa using hloan) hpl hsz hty hnr

theorem taintAbsIds_wellTypedArgsDag (ids : List AbsId) (b : Bool) {Ω : State}
    {regions : List RegionVar} {vs : List Val} {τs : List Ty}
    (hw : WellTypedArgsDag Ω regions vs τs) :
    WellTypedArgsDag (taintAbsIds ids b Ω) regions vs τs := by
  induction hw with
  | nil => exact .nil
  | cons hh _ ih => exact .cons (taintAbsIds_wellTypedArgDag ids b hh) ih

theorem taintAbsIds_projInputDag (ids : List AbsId) (b : Bool) {Ω : State} {ρ : RegionVar}
    {allowAny : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj}
    (hp : ProjInputDag Ω ρ allowAny v τ dir nest projs pipe) :
    ProjInputDag (taintAbsIds ids b Ω) ρ allowAny v τ dir nest projs pipe := by
  induction hp with
  | ignore hnr => exact .ignore hnr
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | sumLeft _ heq hnm ih => exact .sumLeft ih heq hnm
  | sumRight _ heq hnm ih => exact .sumRight ih heq hnm
  | shared hnb => exact .shared hnb
  | sharedOpaque hm hf hb heq hntr => exact .sharedOpaque hm hf hb heq hntr
  | sharedNested hb hu heq hfind _ ih =>
    exact .sharedNested hb hu heq (by simpa [taintAbsIds_findSharedLoanVal?] using hfind) ih
  | «mut» hnb => exact .mut hnb
  | mutNested hb hs hns _ ih => exact .mutNested hb hs hns ih
  | symProj hr hf heq hh hnr => exact .symProj hr hf heq hh hnr
  | symProjInner hr hs heq hnr => exact .symProjInner hr hs heq hnr

theorem taintAbsIds_projInputsDag (ids : List AbsId) (b : Bool) {Ω : State} {ρ : RegionVar}
    {vs : List Val} {τs : List Ty} {dir nest : List Val} {projs pipe : List AbsProj}
    (hp : ProjInputsDag Ω ρ vs τs dir nest projs pipe) :
    ProjInputsDag (taintAbsIds ids b Ω) ρ vs τs dir nest projs pipe := by
  induction hp with
  | nil => exact .nil
  | cons hh _ ih => exact .cons (taintAbsIds_projInputDag ids b hh) ih

theorem taintAbsIds_projOutputDag (ids : List AbsId) (b : Bool) {Ω : State} {τ : Ty} {v : Val}
    {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj}
    (ho : ProjOutputDag Ω τ v A P) :
    ProjOutputDag (taintAbsIds ids b Ω) τ v A P := by
  induction ho with
  | symbolic hnb hfr => exact .symbolic hnb (by simpa [taintAbsIds_freshSym] using hfr)
  | pair _ _ hdisj ih₀ ih₁ => exact .pair ih₀ ih₁ hdisj
  | shared hf hfs hfl hnr hntr =>
    exact .shared hf (by simpa [taintAbsIds_freshSym] using hfs)
      (by simpa [taintAbsIds_freshLoan] using hfl) hnr hntr
  | sharedUnfold hb hu hfl _ hdisj ih =>
    exact .sharedUnfold hb hu (by simpa [taintAbsIds_freshLoan] using hfl) ih hdisj
  | «mut» hnb hfs hfl =>
    exact .mut hnb (by simpa [taintAbsIds_freshSym] using hfs) (by simpa [taintAbsIds_freshLoan] using hfl)
  | refMutNested hb hs hns hfl hfs hnr =>
    exact .refMutNested hb hs hns (by simpa [taintAbsIds_freshLoan] using hfl)
      (by simpa [taintAbsIds_freshSym] using hfs) hnr
  | symProj hb hf hfr hh hnr => exact .symProj hb hf (by simpa [taintAbsIds_freshSym] using hfr) hh hnr

theorem taintAbsIds_instSigDag (ids : List AbsId) (b : Bool) {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty} {outlives : List (RegionVar × RegionVar)}
    {As : List RegionAbs} {v_out : Val}
    (hi : InstSigDag Ω regions paramTys argVals retTy outlives As v_out) :
    InstSigDag (taintAbsIds ids b Ω) regions paramTys argVals retTy outlives As v_out := by
  cases hi with
  | mk hdag hself hndReg hlen hlenP hndAbs hfr hty hin hvals hout hshr hdisj hpp hop hws hord
      pCT oET outlET noPureShr staticId hstDisj hstFr hnoStReg hpShape hrShape =>
    exact .mk hdag hself hndReg hlen hlenP hndAbs
      (fun id hid => (taintAbsIds_freshAbsId ids b Ω id).mpr (hfr id hid))
      (taintAbsIds_wellTypedArgsDag ids b hty)
      (fun ρ hρ => taintAbsIds_projInputsDag ids b (hin ρ hρ))
      hvals (taintAbsIds_projOutputDag ids b hout)
      (fun v hv ℓ hℓ => by
        obtain ⟨h, v_shr, hl⟩ := hshr v hv ℓ hℓ
        exact ⟨h, v_shr, by simpa [taintAbsIds_lookup] using hl⟩)
      hdisj (by simpa [taintAbsIds_projPartitionOk] using hpp) hop hws hord pCT oET outlET noPureShr
      staticId hstDisj ((taintAbsIds_freshAbsId ids b Ω staticId).mpr hstFr) hnoStReg hpShape hrShape

theorem taintAbsIds_instSigPanic (ids : List AbsId) (b : Bool) {Ω : State}
    {regions : List RegionVar} {paramTys : List Ty} {argVals : List Val}
    {retTy : Ty} {As : List RegionAbs}
    (hi : InstSigPanic Ω regions paramTys argVals retTy As) :
    InstSigPanic (taintAbsIds ids b Ω) regions paramTys argVals retTy As := by
  cases hi with
  | mk hlen hnd hfr hty hin hshr hpp hnest hself noPureShr hnoStReg hpShape hrShape =>
    exact .mk hlen hnd (fun id hid => (taintAbsIds_freshAbsId ids b Ω id).mpr (hfr id hid))
      (taintAbsIds_wellTypedArgs ids b hty) (fun ρ hρ => taintAbsIds_projInputs ids b (hin ρ hρ))
      (fun v hv ℓ hℓ => by
        obtain ⟨h, v_shr, hl⟩ := hshr v hv ℓ hℓ
        exact ⟨h, v_shr, by simpa [taintAbsIds_lookup] using hl⟩)
      (by simpa [taintAbsIds_projPartitionOk] using hpp) hnest hself noPureShr
      hnoStReg hpShape hrShape
  | mkNested hnest hself hndReg hlen hlenP hndAbs hfr hty hin hvals hshr hpp hws hord
      pCT noPureShr hnoStReg hpShape hrShape =>
    exact .mkNested hnest hself hndReg hlen hlenP hndAbs
      (fun id hid => (taintAbsIds_freshAbsId ids b Ω id).mpr (hfr id hid))
      (taintAbsIds_wellTypedArgsNested ids b hty)
      (fun ρ hρ => taintAbsIds_projInputsNested ids b (hin ρ hρ))
      hvals
      (fun v hv ℓ hℓ => by
        obtain ⟨h, v_shr, hl⟩ := hshr v hv ℓ hℓ
        exact ⟨h, v_shr, by simpa [taintAbsIds_lookup] using hl⟩)
      (by simpa [taintAbsIds_projPartitionOk] using hpp) hws hord pCT noPureShr
      hnoStReg hpShape hrShape

theorem taintAbsIds_instSigDagPanic (ids : List AbsId) (b : Bool) {Ω : State}
    {regions : List RegionVar} {paramTys : List Ty} {argVals : List Val}
    {retTy : Ty} {outlives : List (RegionVar × RegionVar)} {As : List RegionAbs}
    (hi : InstSigDagPanic Ω regions paramTys argVals retTy outlives As) :
    InstSigDagPanic (taintAbsIds ids b Ω) regions paramTys argVals retTy outlives As := by
  cases hi with
  | mk hdag hself hndReg hlen hlenP hndAbs hfr hty hin hvals hshr hpp hws hord
      pCT outlET noPureShr hnoStReg hpShape hrShape =>
    exact .mk hdag hself hndReg hlen hlenP hndAbs
      (fun id hid => (taintAbsIds_freshAbsId ids b Ω id).mpr (hfr id hid))
      (taintAbsIds_wellTypedArgsDag ids b hty)
      (fun ρ hρ => taintAbsIds_projInputsDag ids b (hin ρ hρ))
      hvals
      (fun v hv ℓ hℓ => by
        obtain ⟨h, v_shr, hl⟩ := hshr v hv ℓ hℓ
        exact ⟨h, v_shr, by simpa [taintAbsIds_lookup] using hl⟩)
      (by simpa [taintAbsIds_projPartitionOk] using hpp) hws hord pCT outlET noPureShr
      hnoStReg hpShape hrShape

theorem taintAllNoPureShr_finalSymState (fd : FunDecl) (v_out : Val)
    (A_sig : List RegionAbs) (b : Bool) :
    taintAllNoPureShr b (fd.finalSymState v_out A_sig) =
      fd.finalSymState v_out (A_sig.map (taintAbsNoPureShr b)) := by
  cases b
  · have hm : taintAbsNoPureShr false = id := funext fun A => by cases A; simp [taintAbsNoPureShr]
    rw [hm, List.map_id]; rfl
  · simp only [FunDecl.finalSymState, State.pushAbsList, taintAllNoPureShr_true]
    have hbase : (((State.empty.bindBotVars fd.params).bindBotVars
        fd.locals).set (.var fd.retVar) v_out).abs = [] :=
      (State.abs_bindBotVars _ _).trans (State.abs_bindBotVars _ _)
    congr 1
    simp only [hbase, List.nil_append]

theorem buildDagAbsList_map_taintAbsNoPureShr
    (regions nestedInner : List LLBC.RegionVar)
    (absIds pipeIds : List AbsId)
    (outerOf : LLBC.RegionVar → List LLBC.RegionVar)
    (outlives : List (LLBC.RegionVar × LLBC.RegionVar))
    (pipeVals : LLBC.RegionVar → List Val)
    (pipeProjs : LLBC.RegionVar → List AbsProj)
    (mainVals : LLBC.RegionVar → List Val)
    (mainProjs : LLBC.RegionVar → List AbsProj)
    (pipeChildTys : LLBC.RegionVar → List DataTy)
    (outerEdgeTys outlivesEdgeTys : LLBC.RegionVar → LLBC.RegionVar → List DataTy)
    (nps b : Bool)
    (hnoStatic : regions.contains staticRegion = false) :
    (buildDagAbsList regions nestedInner absIds pipeIds outerOf outlives
        pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlivesEdgeTys nps).map
        (taintAbsNoPureShr b) =
      buildDagAbsList regions nestedInner absIds pipeIds outerOf outlives
        pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlivesEdgeTys (nps || b) := by
  have htaint_one : ∀ (id : AbsId) (ρ : LLBC.RegionVar) (vs : List Val)
      (ps : List AbsProj) (ws : List AbsId)
      (es : List (AbsId × List DataTy)),
      ρ ∈ regions →
      taintAbsNoPureShr b
        { absId := id, regions := [ρ], vals := vs, projs := ps,
          waitsOn := ws, edgeOutTys := es, noPureShr := nps } =
      { absId := id, regions := [ρ], vals := vs, projs := ps,
        waitsOn := ws, edgeOutTys := es, noPureShr := nps || b } := by
    intro id ρ vs ps ws es hρ
    have hne : ([ρ] : List LLBC.RegionVar).contains staticRegion = false := by
      rw [Bool.eq_false_iff]; intro hc
      simp only [List.contains_iff_mem, List.mem_singleton] at hc
      rw [hc, List.contains_iff_mem.mpr hρ] at hnoStatic; cases hnoStatic
    dsimp only [taintAbsNoPureShr]
    rw [hne]; simp only [Bool.not_false, Bool.and_true]
  have hfl : ∀ (xs : List LLBC.RegionVar) (f g : LLBC.RegionVar → List RegionAbs),
      (∀ x ∈ xs, f x = g x) → xs.flatMap f = xs.flatMap g := by
    intro xs f g hfg
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.flatMap_cons, hfg x List.mem_cons_self,
        ih (fun y hy => hfg y (List.mem_cons_of_mem _ hy))]
  dsimp only [buildDagAbsList]
  rw [List.map_flatMap]
  refine hfl regions _ _ (fun ρ hρ => ?_)
  split
  · simp only [List.map_cons, List.map_nil, htaint_one _ ρ _ _ _ _ hρ]
  · simp only [List.map_cons, List.map_nil, htaint_one _ ρ _ _ _ _ hρ]

theorem buildNestedAbsList_map_taintAbsNoPureShr
    (regions nestedInner : List LLBC.RegionVar)
    (absIds pipeIds : List AbsId)
    (outerOf : LLBC.RegionVar → List LLBC.RegionVar)
    (pipeVals : LLBC.RegionVar → List Val)
    (pipeProjs : LLBC.RegionVar → List AbsProj)
    (mainVals : LLBC.RegionVar → List Val)
    (mainProjs : LLBC.RegionVar → List AbsProj)
    (pipeChildTys : LLBC.RegionVar → List DataTy)
    (outerEdgeTys : LLBC.RegionVar → LLBC.RegionVar → List DataTy)
    (nps b : Bool)
    (hnoStatic : regions.contains staticRegion = false) :
    (buildNestedAbsList regions nestedInner absIds pipeIds outerOf
        pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys nps).map
        (taintAbsNoPureShr b) =
      buildNestedAbsList regions nestedInner absIds pipeIds outerOf
        pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys (nps || b) := by
  have htaint_one : ∀ (id : AbsId) (ρ : LLBC.RegionVar) (vs : List Val)
      (ps : List AbsProj) (ws : List AbsId)
      (es : List (AbsId × List DataTy)),
      ρ ∈ regions →
      taintAbsNoPureShr b
        { absId := id, regions := [ρ], vals := vs, projs := ps,
          waitsOn := ws, edgeOutTys := es, noPureShr := nps } =
      { absId := id, regions := [ρ], vals := vs, projs := ps,
        waitsOn := ws, edgeOutTys := es, noPureShr := nps || b } := by
    intro id ρ vs ps ws es hρ
    have hne : ([ρ] : List LLBC.RegionVar).contains staticRegion = false := by
      rw [Bool.eq_false_iff]; intro hc
      simp only [List.contains_iff_mem, List.mem_singleton] at hc
      rw [hc, List.contains_iff_mem.mpr hρ] at hnoStatic; cases hnoStatic
    dsimp only [taintAbsNoPureShr]
    rw [hne]; simp only [Bool.not_false, Bool.and_true]
  have hfl : ∀ (xs : List LLBC.RegionVar) (f g : LLBC.RegionVar → List RegionAbs),
      (∀ x ∈ xs, f x = g x) → xs.flatMap f = xs.flatMap g := by
    intro xs f g hfg
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.flatMap_cons, hfg x List.mem_cons_self,
        ih (fun y hy => hfg y (List.mem_cons_of_mem _ hy))]
  dsimp only [buildNestedAbsList]
  rw [List.map_flatMap]
  refine hfl regions _ _ (fun ρ hρ => ?_)
  split
  · simp only [List.map_cons, List.map_nil, htaint_one _ ρ _ _ _ _ hρ]
  · simp only [List.map_cons, List.map_nil, htaint_one _ ρ _ _ _ _ hρ]

theorem taintAbsIds_finalSymPanic (ids₀ : List AbsId) (b₀ : Bool) (ids' : List AbsId) (b' : Bool)
    {fd : FunDecl} {absIds : List AbsId} {A_ext : LLBC.RegionVar → List Val × List AbsProj}
    {Ω₀ Ω' Ω₁ : State}
    (hf : FinalSymPanic fd absIds A_ext Ω₀ Ω' Ω₁) :
    FinalSymPanic fd absIds A_ext (taintAbsIds ids₀ b₀ Ω₀) (taintAbsIds ids' b' Ω') Ω₁ := by
  cases hf with
  | mk hA hnest houtl hnoSt hrShape =>
    exact .mk hA hnest houtl hnoSt hrShape
  | mkNested hnest hself hlenP hnd hpipe₀ hlv hlt hout hlo hA hnoSt hrShape =>
    refine .mkNested hnest hself hlenP hnd ?_ hlv hlt hout hlo hA hnoSt hrShape
    intro p hp
    obtain ⟨A, hA₀, hid, hreg, hpr⟩ := hpipe₀ p hp
    exact ⟨taintAbsOf ids₀ b₀ A, by rw [taintAbsIds_abs]; exact List.mem_map_of_mem hA₀,
      by simpa using hid, by simpa using hreg, by simpa using hpr⟩

theorem taintAbsIds_finalSymDagPanic (ids₀ : List AbsId) (b₀ : Bool) (ids' : List AbsId) (b' : Bool)
    {fd : FunDecl} {absIds : List AbsId} {A_ext : LLBC.RegionVar → List Val × List AbsProj}
    {Ω₀ Ω' Ω₁ : State}
    (hf : FinalSymDagPanic fd absIds A_ext Ω₀ Ω' Ω₁) :
    FinalSymDagPanic fd absIds A_ext (taintAbsIds ids₀ b₀ Ω₀) (taintAbsIds ids' b' Ω') Ω₁ := by
  cases hf with
  | mk hdag hself hlenP hnd hpipe₀ hlv hlt hout hlo holv holt holo holOrd holOutOrd holInOrd
      hnoMut hA hnoSt hrShape =>
    refine .mk hdag hself hlenP hnd ?_ hlv hlt hout hlo holv holt holo holOrd holOutOrd holInOrd
      hnoMut hA hnoSt hrShape
    intro p hp
    obtain ⟨A, hA₀, hid, hreg, hpr⟩ := hpipe₀ p hp
    exact ⟨taintAbsOf ids₀ b₀ A, by rw [taintAbsIds_abs]; exact List.mem_map_of_mem hA₀,
      by simpa using hid, by simpa using hreg, by simpa using hpr⟩

theorem taintAllNoPureShr_finalSymPanic_id {fd : FunDecl} {absIds : List AbsId}
    {A_ext : LLBC.RegionVar → List Val × List AbsProj} {Ω₀ Ω' Ω₁ : State}
    (hf : FinalSymPanic fd absIds A_ext Ω₀ Ω' Ω₁) :
    taintAllNoPureShr
      (if fd.nestedInnerRegions.isEmpty then !fd.isPureShrCallee
       else (fd.hasNonStaticMutSignature || !fd.isPureShrCallee)) Ω₁ = Ω₁ := by
  cases hf with
  | mk hA hnest _ hnoSt _ =>
    simp only [List.isEmpty_iff.mpr hnest, ↓reduceIte, taintAllNoPureShr_finalSymState, hA]
    congr 1
    rw [List.map_map]
    refine List.map_congr_left fun ⟨id, ρ⟩ hmem => ?_
    have hρ : ρ ∈ fd.regions := List.of_mem_zip hmem |>.2
    have hne : ([ρ] : List LLBC.RegionVar).contains staticRegion = false := by
      rw [Bool.eq_false_iff]; intro hc
      simp only [List.contains_iff_mem, List.mem_singleton] at hc
      rw [hc, List.contains_iff_mem.mpr hρ] at hnoSt; cases hnoSt
    dsimp only [Function.comp_def, taintAbsNoPureShr]
    rw [hne]; simp
  | mkNested hnest _ _ _ _ _ _ _ _ hA hnoSt _ =>
    have hne_empty : fd.nestedInnerRegions.isEmpty = false :=
      Bool.eq_false_iff.mpr (fun h => hnest (List.isEmpty_iff.mp h))
    simp only [hne_empty, Bool.false_eq_true, ↓reduceIte, taintAllNoPureShr_finalSymState, hA,
      buildNestedAbsList_map_taintAbsNoPureShr _ _ _ _ _ _ _ _ _ _ _ _ _ hnoSt, Bool.or_self]

theorem taintAllNoPureShr_finalSymDagPanic_id {fd : FunDecl} {absIds : List AbsId}
    {A_ext : LLBC.RegionVar → List Val × List AbsProj} {Ω₀ Ω' Ω₁ : State}
    (hf : FinalSymDagPanic fd absIds A_ext Ω₀ Ω' Ω₁) :
    taintAllNoPureShr (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) Ω₁ = Ω₁ := by
  cases hf with
  | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA hnoSt _ =>
    simp only [taintAllNoPureShr_finalSymState, hA,
      buildDagAbsList_map_taintAbsNoPureShr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hnoSt, Bool.or_self]

theorem adaptFinalBacksNestedPanicAux_taintAbsIds {E : Effect} (ids : List AbsId) (b : Bool)
    (fd : FunDecl) (Ω₁ : State) (rs : List LLBC.RegionVar)
    (absIds : List AbsId) (backs : List (BackClosure E)) :
    adaptFinalBacksNestedPanicAux fd (taintAbsIds ids b Ω₁) rs absIds backs =
      adaptFinalBacksNestedPanicAux fd Ω₁ rs absIds backs := by
  induction rs generalizing absIds backs with
  | nil => rfl
  | cons r rs ih =>
    dsimp only [adaptFinalBacksNestedPanicAux]
    split
    · cases absIds with | nil => rfl | cons _ rest => cases rest with | nil => rfl | cons _ ids' =>
      cases backs with | nil => rfl | cons _ restb => cases restb with | nil => rfl | cons _ bs' =>
        dsimp only; rw [ih]
    · cases absIds with | nil => rfl | cons _ ids' =>
      cases backs with | nil => rfl | cons _ bs' =>
        dsimp only; rw [ih]

@[simp] theorem finalContNestedPanicITree_taintAbsIds_right {E : Effect}
    (ids : List AbsId) (b : Bool) (fd : FunDecl) (allAbsIds : List AbsId) (Ω₁ : State) :
    finalContNestedPanicITree (E := E) fd allAbsIds (taintAbsIds ids b Ω₁) =
      finalContNestedPanicITree (E := E) fd allAbsIds Ω₁ := by
  funext ρ
  simp only [finalContNestedPanicITree, adaptFinalBacksNestedPanic,
    adaptFinalBacksNestedPanicAux_taintAbsIds]

theorem adaptFinalBacksDagPanicAux_taintAbsIds {E : Effect} (ids : List AbsId) (b : Bool)
    (fd : FunDecl) (Ω₁ : State) (rs : List LLBC.RegionVar)
    (absIds : List AbsId) (backs : List (BackClosure E)) :
    adaptFinalBacksDagPanicAux fd (taintAbsIds ids b Ω₁) rs absIds backs =
      adaptFinalBacksDagPanicAux fd Ω₁ rs absIds backs := by
  induction rs generalizing absIds backs with
  | nil => rfl
  | cons r rs ih =>
    dsimp only [adaptFinalBacksDagPanicAux]
    have hperm : ∀ id_pipe? id_main (b_main : BackClosure E) mainIns,
        (ITree.bind (b_main (permMainDagInPanic fd (taintAbsIds ids b Ω₁) id_pipe? id_main r mainIns))
          fun outVals => .ret (permMainDagOutPanic fd (taintAbsIds ids b Ω₁) id_main r outVals)) =
        (ITree.bind (b_main (permMainDagInPanic fd Ω₁ id_pipe? id_main r mainIns))
          fun outVals => .ret (permMainDagOutPanic fd Ω₁ id_main r outVals)) := by
      intro id_pipe? id_main b_main mainIns
      have hin : permMainDagInPanic fd (taintAbsIds ids b Ω₁) id_pipe? id_main r mainIns =
          permMainDagInPanic fd Ω₁ id_pipe? id_main r mainIns := by
        simp only [permMainDagInPanic, taintAbsIds_findAbs?]
        cases id_pipe? <;> cases Ω₁.findAbs? id_main <;>
          simp [RegionAbs.borrowsMutData, RegionAbs.loansMutData]
        all_goals cases _ : Ω₁.findAbs? _ <;> simp
      have hout : ∀ outVals, permMainDagOutPanic fd (taintAbsIds ids b Ω₁) id_main r outVals =
          permMainDagOutPanic fd Ω₁ id_main r outVals := fun outVals => by
        simp only [permMainDagOutPanic, taintAbsIds_findAbs?]
        cases Ω₁.findAbs? id_main <;> simp [RegionAbs.borrowsMutData]
      rw [hin]; congr 1; funext outVals; rw [hout]
    split
    · cases absIds with | nil => rfl | cons id_p rest => cases rest with | nil => rfl | cons id_m ids' =>
      cases backs with | nil => rfl | cons bp restb => cases restb with | nil => rfl | cons bm bs' =>
        dsimp only; rw [ih]; congr 2; funext mainIns; exact hperm _ _ _ _
    · cases absIds with | nil => rfl | cons id_m ids' =>
      cases backs with | nil => rfl | cons bm bs' =>
        dsimp only; rw [ih]; congr 1; funext mainIns; exact hperm _ _ _ _

@[simp] theorem finalContDagPanicITree_taintAbsIds_right {E : Effect}
    (ids : List AbsId) (b : Bool) (fd : FunDecl) (allAbsIds : List AbsId) (Ω₁ : State) :
    finalContDagPanicITree (E := E) fd allAbsIds (taintAbsIds ids b Ω₁) =
      finalContDagPanicITree (E := E) fd allAbsIds Ω₁ := by
  funext ρ
  simp only [finalContDagPanicITree, adaptFinalBacksDagPanic, adaptFinalBacksDagPanicAux_taintAbsIds]

@[simp] theorem nonStaticAbsIds_taintAbsIds (ids : List AbsId) (b : Bool) (Ω₀ : State) :
    (((taintAbsIds ids b Ω₀).abs.filter (!·.isStatic)).map RegionAbs.absId) =
      ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) := by
  cases b
  · rfl
  · dsimp only [taintAbsIds_true]
    rw [List.filter_map]
    have hfn : ((fun x : RegionAbs => !x.isStatic) ∘ taintAbsOf ids true) =
        (fun x : RegionAbs => !x.isStatic) := funext fun A => by simp [taintAbsOf_isStatic]
    rw [hfn, List.map_map]
    congr 1; funext A; exact taintAbsOf_absId ids true A

theorem finalContDagPanicITree_taintAbsIds {E : Effect} (ids : List AbsId) (b : Bool)
    (fd : FunDecl) (Ω₀ Ω₁ : State) :
    finalContDagPanicITree (E := E) fd
        (((taintAbsIds ids b Ω₀).abs.filter (!·.isStatic)).map RegionAbs.absId)
        (taintAbsIds ids b Ω₁) =
      finalContDagPanicITree (E := E) fd
        ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) Ω₁ := by
  simp only [nonStaticAbsIds_taintAbsIds, finalContDagPanicITree_taintAbsIds_right]

@[simp] theorem finalContDagPanicITree_taintAllNoPureShr_right {E : Effect}
    (b : Bool) (fd : FunDecl) (allAbsIds : List AbsId) (Ω₁ : State) :
    finalContDagPanicITree (E := E) fd allAbsIds (taintAllNoPureShr b Ω₁) =
      finalContDagPanicITree (E := E) fd allAbsIds Ω₁ := by
  rw [← taintAbsIds_eq_taintAllNoPureShr_of_subset b (ids := Ω₁.abs.map RegionAbs.absId)
    (fun A hA => List.mem_map_of_mem hA)]
  exact finalContDagPanicITree_taintAbsIds_right _ b fd allAbsIds Ω₁

@[simp] theorem finalContNestedPanicITree_taintAllNoPureShr_right {E : Effect}
    (b : Bool) (fd : FunDecl) (allAbsIds : List AbsId) (Ω₁ : State) :
    finalContNestedPanicITree (E := E) fd allAbsIds (taintAllNoPureShr b Ω₁) =
      finalContNestedPanicITree (E := E) fd allAbsIds Ω₁ := by
  rw [← taintAbsIds_eq_taintAllNoPureShr_of_subset b (ids := Ω₁.abs.map RegionAbs.absId)
    (fun A hA => List.mem_map_of_mem hA)]
  exact finalContNestedPanicITree_taintAbsIds_right _ b fd allAbsIds Ω₁

end OpAndProjTransport

/-! ## Section 3: Unconditional `ReorgCoreI` and `ReorgITreeM` Transport -/

section ReorgTransport

theorem taintAbsIds_splitPendingResult (ids : List AbsId) (b : Bool) (Ω₂ : State)
    {pipeId : AbsId} {A_pipe : RegionAbs} (hpipe : Ω₂.findAbs? pipeId = some A_pipe)
    (huniqPipe : Ω₂.UniqueAbsAt pipeId)
    (vals' : List Val) (projs' : List AbsProj) (R_reg : List RegionVar) (v_gb : Val) :
    taintAbsIds ids b ((Ω₂.updateAbs pipeId vals' projs').updateAbsNoPureShr pipeId
        (A_pipe.noPureShr || !noShrPipeSymB R_reg v_gb)) =
      ((taintAbsIds ids b Ω₂).updateAbs pipeId vals' projs').updateAbsNoPureShr pipeId
        ((taintAbsOf ids b A_pipe).noPureShr || !noShrPipeSymB R_reg v_gb) := by
  cases b
  · rfl
  · have huniq' := huniqPipe
    rcases Ω₂ with ⟨env, abs⟩
    dsimp only [taintAbsIds_true, State.updateAbs, State.updateAbsNoPureShr]
    simp only [State.mk.injEq, true_and, List.map_map, Function.comp_def]
    apply List.map_congr_left; intro B hB
    by_cases heq : B.absId = pipeId
    · have hEqB := eq_of_findAbs?_of_uniqueAbsAt hpipe huniq' hB heq
      subst hEqB; subst heq
      by_cases hc : B.absId ∈ ids <;>
        by_cases hs : staticRegion ∈ B.regions <;>
        cases hn : B.noPureShr <;>
        simp [taintAbsOf, taintAbsNoPureShr, hc, hs, hn]
    · by_cases hc : B.absId ∈ ids <;> simp [taintAbsOf, taintAbsNoPureShr, heq, hc]

theorem taintAbsIds_reorgCoreI (ids : List AbsId) (b : Bool) {m : SymMode} {Ω Ω' : State}
    (h : ReorgCoreI m Ω Ω') : ReorgCoreI m (taintAbsIds ids b Ω) (taintAbsIds ids b Ω') := by
  induction h with
  | @endMutBorrow Ω Ω₁ Ω' h_loan h_borrow ℓ τ v
      hloan hbor hnb hna hv hupd₁ hupd₂ hsize hpa huniq hty hnoPending hnonNestedSlot hnotStatic =>
    exact .endMutBorrow (Ω₁ := taintAbsIds ids b Ω₁)
      (by simpa [taintAbsIds_lookup] using hloan)
      (by simpa [taintAbsIds_lookup] using hbor) hnb hna hv
      (by simp [taintAbsIds_update, hupd₁]) (by simp [taintAbsIds_update, hupd₂])
      hsize hpa (by simpa [taintAbsIds_uniqueAbsIn] using huniq) hty
      (fun B hB p hp => by
        rw [taintAbsIds_abs] at hB
        rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
        exact hnoPending B₀ hB₀ p (by simpa using hp))
      hnonNestedSlot (by simpa [taintAbsIds_insideStaticAbs] using hnotStatic)
  | endSharedReservedBorrow hlook hv hnb hna hloan hupd =>
    exact .endSharedReservedBorrow (by simpa [taintAbsIds_lookup] using hlook) hv hnb hna
      (by simpa [taintAbsIds_lookup] using hloan) (by simp [taintAbsIds_update, hupd])
  | endSharedLoan hlook hnoBor hupd hfres huniq hnoTopBsr hnotStatic =>
    exact .endSharedLoan (by simpa [taintAbsIds_lookup] using hlook)
      (by simpa [taintAbsIds_containsBorrowShrRes] using hnoBor)
      (by simp [taintAbsIds_update, hupd])
      (fun h => by simpa [taintAbsIds_freshLoan] using hfres h)
      (by simpa [taintAbsIds_uniqueAbsIn] using huniq) hnoTopBsr
      (by simpa [taintAbsIds_insideStaticAbs] using hnotStatic)
  | @activateReserved Ω Ω₁ Ω₂ Ω₃ Ω' h_loan h_borrow ℓ τ τ_b v
      hloan hbor hlna hbna hv hns hc₁ hc₂ hnl hu₁ hu₂ hs ht =>
    exact .activateReserved (Ω₁ := taintAbsIds ids b Ω₁) (Ω₂ := taintAbsIds ids b Ω₂)
      (Ω₃ := taintAbsIds ids b Ω₃)
      (by simpa [taintAbsIds_lookup] using hloan)
      (by simpa [taintAbsIds_lookup] using hbor) hlna hbna hv hns
      (by simp [taintAbsIds_update, hc₁]) (by simp [taintAbsIds_update, hc₂])
      (by simpa [taintAbsIds_freshLoan] using hnl)
      (by simp [taintAbsIds_update, hu₁]) (by simp [taintAbsIds_update, hu₂]) hs ht
  | expandPair hm hlook hf₀ hf₁ hne hupd huniq =>
    exact .expandPair hm (by simpa [taintAbsIds_lookup] using hlook)
      (by simpa [taintAbsIds_freshSym] using hf₀) (by simpa [taintAbsIds_freshSym] using hf₁)
      hne (by simp [taintAbsIds_update, hupd]) (by simpa [taintAbsIds_uniqueAbsIn] using huniq)
  | expandSymPair hm hlook hf₀ hf₁ hne hupd huniq habsShr =>
    rw [taintAbsIds_expandSymPairProjs]
    exact .expandSymPair hm (by simpa [taintAbsIds_lookup] using hlook)
      (by simpa [taintAbsIds_freshSym] using hf₀) (by simpa [taintAbsIds_freshSym] using hf₁)
      hne (by simp [taintAbsIds_update, hupd]) (by simpa [taintAbsIds_uniqueAbsIn] using huniq) habsShr
  | @expandSymRefMut Ω Ω₁ h ownerId A_owner ℓ σ σ₀ r τ₀ R_reg pre suf
      hm hlook hnb hfl hf₀ hupd huniq hown huo hprojs hmr hno hnotAbs =>
    rw [taintAbsIds_updateAbs]
    simpa only [taintAbsOf_vals] using ReorgCoreI.expandSymRefMut
      (A_owner := taintAbsOf ids b A_owner) hm
      (by simpa [taintAbsIds_lookup] using hlook) hnb
      (by simpa [taintAbsIds_freshLoan] using hfl) (by simpa [taintAbsIds_freshSym] using hf₀)
      (by simp [taintAbsIds_update, hupd]) (by simpa [taintAbsIds_uniqueAbsIn] using huniq)
      (by simp [taintAbsIds_findAbs?, hown]) (by simpa [taintAbsIds_uniqueAbsAt] using huo)
      (by simpa [taintAbsOf_projs] using hprojs) hmr
      (fun B hB p hp => by
        rw [taintAbsIds_abs] at hB
        rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
        simp only [taintAbsOf_absId, taintAbsOf_projs] at hp
        exact hno B₀ hB₀ p hp)
      hnotAbs
  | @expandSymRefMutNested Ω Ω₁ h ownerId A_owner ℓ σ σ₀ r τ₀ R_reg pre suf
      hm hlook hbor hshape hnoSelf hnoRefInRef hnoOwnerRef hfl hf₀ hupd huniq hown huo hprojs
      hmr hnoO hnoR hnotAbs =>
    rw [taintAbsIds_expandSymRefMutNestedProjs]
    exact .expandSymRefMutNested (A_owner := taintAbsOf ids b A_owner) hm
      (by simpa [taintAbsIds_lookup] using hlook) hbor hshape hnoSelf hnoRefInRef hnoOwnerRef
      (by simpa [taintAbsIds_freshLoan] using hfl) (by simpa [taintAbsIds_freshSym] using hf₀)
      (by simp [taintAbsIds_update, hupd]) (by simpa [taintAbsIds_uniqueAbsIn] using huniq)
      (by simp [taintAbsIds_findAbs?, hown]) (by simpa [taintAbsIds_uniqueAbsAt] using huo)
      (by simpa [taintAbsOf_projs] using hprojs) hmr hnoO
      (fun B hB hne p hp => by
        rw [taintAbsIds_abs] at hB
        rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
        exact hnoR B₀ hB₀ (by simpa using hne) p (by simpa using hp))
      hnotAbs
  | @expandSymRef Ω Ω₁ h ownerId A_owner ℓ σ σ₀ r τ₀
      hm hlook hflat hnoMut hfl hf₀ hupd huniq hown huo hho habsShr =>
    rw [taintAbsIds_expandSymRefProjs]
    exact .expandSymRef (A_owner := taintAbsOf ids b A_owner) hm
      (by simpa [taintAbsIds_lookup] using hlook) hflat hnoMut
      (by simpa [taintAbsIds_freshLoan] using hfl) (by simpa [taintAbsIds_freshSym] using hf₀)
      (by simp [taintAbsIds_update, hupd]) (by simpa [taintAbsIds_uniqueAbsIn] using huniq)
      (by simp [taintAbsIds_findAbs?, hown]) (by simpa [taintAbsIds_uniqueAbsAt] using huo)
      (by simpa [taintAbsOf_projs] using hho) habsShr
  | @endAbstraction Ω Ω_mid Ω' A pairs shrPairs links
      hm hA hnoLoans hwaits hnoWaiter hrel hrelProjs huniq hnotStatic =>
    have hrel' := taintAbsIds_releaseAbsValsI ids b hrel
    rw [taintAbsIds_removeAbs] at hrel'
    exact .endAbstraction (A := taintAbsOf ids b A) hm
      (by simp [taintAbsIds_findAbs?, hA])
      (by simpa [taintAbsOf_hasNoActiveLoans] using hnoLoans)
      (by simpa [taintAbsOf_waitsOn] using hwaits)
      (fun C hC => by
        rw [taintAbsIds_abs] at hC
        rcases List.mem_map.mp hC with ⟨C₀, hC₀, rfl⟩
        simpa [taintAbsOf_waitsOn, taintAbsOf_absId] using hnoWaiter C₀ hC₀)
      (by simpa [taintAbsOf_vals] using hrel')
      (by simpa [taintAbsOf_projs] using taintAbsIds_releaseAbsProjsI ids b hrelProjs)
      (by simpa [taintAbsIds_uniqueAbsAt] using huniq)
      (by simpa using hnotStatic)
  | @endAbstractionNested Ω Ω_mid Ω_p A pairs nestedPairs shrPairs links
      hm hA hnoLoans hwaits hrel hrelProjs huniq hnotStatic =>
    rw [taintAbsIds_removeWaitsOnAll]
    have hrel' := taintAbsIds_releaseAbsValsNestedI ids b hrel
    rw [taintAbsIds_removeAbs] at hrel'
    simpa only [taintAbsOf_absId] using
      ReorgCoreI.endAbstractionNested (Ω := taintAbsIds ids b Ω) (A := taintAbsOf ids b A) hm
        (by simp [taintAbsOf_absId, taintAbsIds_findAbs?, hA])
        (by simpa [taintAbsOf_hasNoActiveLoans] using hnoLoans)
        (by simpa [taintAbsOf_waitsOn] using hwaits)
        (by simpa only [taintAbsOf_projs, taintAbsOf_vals, taintAbsOf_absId] using hrel')
        (by simpa [taintAbsOf_projs] using taintAbsIds_releaseAbsProjsI ids b hrelProjs)
        (by simpa [taintAbsIds_uniqueAbsAt, taintAbsOf_absId] using huniq)
        (by simpa using hnotStatic)
  | @splitPendingMutBorrow Ω Ω₁ Ω₂ h_loan h_borrow pipeId A_pipe ℓ τ_in v_gb R_reg pre_p suf_p
      hloan hloanAbs hbor hnb hna hborTy hvalid hupd₁ hupd₂ hpipe hpending huniqLoan huniqPipe
      hsplitOK hnoOtherPend hwaitsPipe =>
    rw [taintAbsIds_splitPendingResult ids b Ω₂ hpipe huniqPipe]
    simpa only [taintAbsOf_vals] using ReorgCoreI.splitPendingMutBorrow
      (Ω₁ := taintAbsIds ids b Ω₁) (A_pipe := taintAbsOf ids b A_pipe)
      (by simpa [taintAbsIds_lookup] using hloan) hloanAbs
      (by simpa [taintAbsIds_lookup] using hbor) hnb hna hborTy hvalid
      (by simp [taintAbsIds_update, hupd₁]) (by simp [taintAbsIds_update, hupd₂])
      (by simp [taintAbsIds_findAbs?, hpipe])
      (by simpa [taintAbsOf_projs] using hpending)
      (by simpa [taintAbsIds_uniqueAbsIn] using huniqLoan)
      (by simpa [taintAbsIds_uniqueAbsAt] using huniqPipe)
      hsplitOK
      (fun B hB p hp => by
        rw [taintAbsIds_abs] at hB
        rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
        simp only [taintAbsOf_absId, taintAbsOf_projs] at hp
        exact hnoOtherPend B₀ hB₀ p hp)
      (by simpa [taintAbsOf_waitsOn] using hwaitsPipe)
  | @splitPendingMutBorrowMulti Ω Ω₁ Ω₂ h_loan h_borrow ℓ τ_in v_gb targets
      htargets_ne htargets_nd htargets_disj hloan hloanAbs hbor hnb hna hborTy hvalid hupd₁ hupd₂
      hpipes huniqLoan hsplitOK hnoOtherPend htargetNoOverlap hnoPendNestedBor =>
    rw [taintAbsIds_updateAbsListMulti]
    refine .splitPendingMutBorrowMulti (Ω₁ := taintAbsIds ids b Ω₁)
      htargets_ne htargets_nd htargets_disj
      (by simpa [taintAbsIds_lookup] using hloan) hloanAbs
      (by simpa [taintAbsIds_lookup] using hbor) hnb hna hborTy hvalid
      (by simp [taintAbsIds_update, hupd₁]) (by simp [taintAbsIds_update, hupd₂])
      (fun t ht => by
        obtain ⟨A_pipe, hfp, hup, hpp, hwp⟩ := hpipes t ht
        exact ⟨taintAbsOf ids b A_pipe, by simp [taintAbsIds_findAbs?, hfp],
          by simpa [taintAbsIds_uniqueAbsAt] using hup,
          by simpa [taintAbsOf_projs] using hpp,
          by simpa [taintAbsOf_waitsOn] using hwp⟩)
      (by simpa [taintAbsIds_uniqueAbsIn] using huniqLoan) hsplitOK
      (fun B hB p hp => by
        rw [taintAbsIds_abs] at hB
        rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
        simp only [taintAbsOf_absId, taintAbsOf_projs] at hp
        exact hnoOtherPend B₀ hB₀ p hp)
      htargetNoOverlap
      (fun ℓ_m hℓ B hB p hp => by
        rw [taintAbsIds_abs] at hB
        rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
        exact hnoPendNestedBor ℓ_m hℓ B₀ hB₀ p (by simpa using hp))
  | @dropStaticMut Ω Ω' h_bor ℓ v_plain A τ hlook hnb hna hpl hA hst hloan hnoBor hnr hupd =>
    exact .dropStaticMut (A := taintAbsOf ids b A)
      (by simpa [taintAbsIds_lookup] using hlook) hnb hna hpl
      (by rw [taintAbsIds_abs]; exact List.mem_map_of_mem hA)
      (by simpa using hst) (by simpa using hloan) hnoBor hnr
      (by simp [taintAbsIds_update, hupd])
  | @dropStaticLoanMut Ω A ℓ τ pre suf hA hst hvals hnoBor hfl huniq =>
    rw [taintAbsIds_updateAbsVals]
    simpa only [taintAbsOf_absId] using ReorgCoreI.dropStaticLoanMut
      (Ω := taintAbsIds ids b Ω) (A := taintAbsOf ids b A)
      (by simp [taintAbsOf_absId, taintAbsIds_findAbs?, hA])
      (by simpa using hst) (by simpa using hvals)
      (by simpa [taintAbsIds_containsBorrowMut] using hnoBor)
      (by simpa only [taintAbsOf_absId, ← taintAbsIds_updateAbsVals, taintAbsIds_freshLoan] using hfl)
      (by simpa [taintAbsIds_uniqueAbsAt, taintAbsOf_absId] using huniq)
  | @freezeStatic Ω Ω₁ h_bor ℓ_leak ℓ_s v_plain A τ pre suf
      hlook hnb hna hpt hupd hnbm hA hst hvals hnoBor hnr huniq hfl hnbr =>
    rw [taintAbsIds_updateAbsVals]
    simpa only [taintAbsOf_absId] using ReorgCoreI.freezeStatic
      (Ω := taintAbsIds ids b Ω) (Ω₁ := taintAbsIds ids b Ω₁) (A := taintAbsOf ids b A)
      (by simpa [taintAbsIds_lookup] using hlook) hnb hna hpt
      (by simp [taintAbsIds_update, hupd])
      (by simpa [taintAbsIds_containsBorrowMut] using hnbm)
      (by simp [taintAbsOf_absId, taintAbsIds_findAbs?, hA])
      (by simpa using hst) (by simpa using hvals) hnoBor hnr
      (by simpa [taintAbsIds_uniqueAbsAt, taintAbsOf_absId] using huniq)
      (by simpa only [taintAbsOf_absId, ← taintAbsIds_updateAbsVals, taintAbsIds_freshLoan] using hfl)
      (by simpa [taintAbsIds_containsBorrowRes] using hnbr)
  | @clearStaticAbs Ω A hA hst hempty hwaits hnoWaiter huniq =>
    rw [taintAbsIds_removeAbs]
    simpa only [taintAbsOf_absId] using ReorgCoreI.clearStaticAbs
      (Ω := taintAbsIds ids b Ω) (A := taintAbsOf ids b A)
      (by simp [taintAbsOf_absId, taintAbsIds_findAbs?, hA])
      (by simpa using hst) (by simpa [taintAbsOf_vals, taintAbsOf_projs] using hempty)
      (by simpa using hwaits)
      (fun C hC => by
        rw [taintAbsIds_abs] at hC; rcases List.mem_map.mp hC with ⟨C₀, hC₀, rfl⟩
        simpa [taintAbsOf_waitsOn, taintAbsOf_absId] using hnoWaiter C₀ hC₀)
      (by simpa [taintAbsIds_uniqueAbsAt, taintAbsOf_absId] using huniq)
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | none => exact .none

theorem taintAbsIds_reorgITreeM {E : Effect} {R : Type} (ids : List AbsId) (b : Bool)
    {m : SymMode} {Ω Ω' : State} {k k_out : ContITree E R} (h : ReorgITreeM m Ω Ω' k k_out) :
    ReorgITreeM m (taintAbsIds ids b Ω) (taintAbsIds ids b Ω') k k_out := by
  induction h with
  | @endMutBorrow Ω Ω₁ Ω' h_loan h_borrow ℓ τ v k
      hloan hbor hnb hna hv hupd₁ hupd₂ hsize hpa huniq hty hnoPending hnonNestedSlot hnotStatic =>
    rw [← taintAbsIds_applyReorgEndMutITree ids b Ω h_loan h_borrow k]
    exact .endMutBorrow (Ω₁ := taintAbsIds ids b Ω₁)
      (by simpa [taintAbsIds_lookup] using hloan)
      (by simpa [taintAbsIds_lookup] using hbor) hnb hna hv
      (by simp [taintAbsIds_update, hupd₁]) (by simp [taintAbsIds_update, hupd₂])
      hsize hpa (by simpa [taintAbsIds_uniqueAbsIn] using huniq) hty
      (fun B hB p hp => by
        rw [taintAbsIds_abs] at hB
        rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
        exact hnoPending B₀ hB₀ p (by simpa using hp))
      hnonNestedSlot (by simpa [taintAbsIds_insideStaticAbs] using hnotStatic)
  | endSharedReservedBorrow hlook hv hnb hna hloan hupd =>
    exact .endSharedReservedBorrow (by simpa [taintAbsIds_lookup] using hlook) hv hnb hna
      (by simpa [taintAbsIds_lookup] using hloan) (by simp [taintAbsIds_update, hupd])
  | endSharedLoan hlook hnoBor hupd hfres huniq hnoTopBsr hnotStatic =>
    exact .endSharedLoan (by simpa [taintAbsIds_lookup] using hlook)
      (by simpa [taintAbsIds_containsBorrowShrRes] using hnoBor)
      (by simp [taintAbsIds_update, hupd])
      (fun h => by simpa [taintAbsIds_freshLoan] using hfres h)
      (by simpa [taintAbsIds_uniqueAbsIn] using huniq) hnoTopBsr
      (by simpa [taintAbsIds_insideStaticAbs] using hnotStatic)
  | @activateReserved Ω Ω₁ Ω₂ Ω₃ Ω' h_loan h_borrow ℓ τ τ_b v k
      hloan hbor hlna hbna hv hns hc₁ hc₂ hnl hu₁ hu₂ hs ht =>
    exact .activateReserved (Ω₁ := taintAbsIds ids b Ω₁) (Ω₂ := taintAbsIds ids b Ω₂)
      (Ω₃ := taintAbsIds ids b Ω₃)
      (by simpa [taintAbsIds_lookup] using hloan)
      (by simpa [taintAbsIds_lookup] using hbor) hlna hbna hv hns
      (by simp [taintAbsIds_update, hc₁]) (by simp [taintAbsIds_update, hc₂])
      (by simpa [taintAbsIds_freshLoan] using hnl)
      (by simp [taintAbsIds_update, hu₁]) (by simp [taintAbsIds_update, hu₂]) hs ht
  | expandPair hm hlook hf₀ hf₁ hne hupd huniq =>
    rw [← taintAbsIds_applyReorgExpandPairITree ids b]
    exact .expandPair hm (by simpa [taintAbsIds_lookup] using hlook)
      (by simpa [taintAbsIds_freshSym] using hf₀) (by simpa [taintAbsIds_freshSym] using hf₁)
      hne (by simp [taintAbsIds_update, hupd]) (by simpa [taintAbsIds_uniqueAbsIn] using huniq)
  | expandSymPair hm hlook hf₀ hf₁ hne hupd huniq habsShr =>
    rw [taintAbsIds_expandSymPairProjs, ← taintAbsIds_applyReorgExpandSymPairITree ids b]
    exact .expandSymPair hm (by simpa [taintAbsIds_lookup] using hlook)
      (by simpa [taintAbsIds_freshSym] using hf₀) (by simpa [taintAbsIds_freshSym] using hf₁)
      hne (by simp [taintAbsIds_update, hupd]) (by simpa [taintAbsIds_uniqueAbsIn] using huniq) habsShr
  | @expandSymRefMut Ω Ω₁ h ownerId A_owner ℓ σ σ₀ r τ₀ R_reg pre suf k
      hm hlook hnb hfl hf₀ hupd huniq hown huo hprojs hmr hno hnotAbs =>
    rw [taintAbsIds_updateAbs, ← taintAbsIds_applyReorgExpandSymRefMutITree ids b Ω h ownerId ℓ σ σ₀ R_reg τ₀ k]
    simpa only [taintAbsOf_vals] using ReorgITreeM.expandSymRefMut
      (A_owner := taintAbsOf ids b A_owner) hm
      (by simpa [taintAbsIds_lookup] using hlook) hnb
      (by simpa [taintAbsIds_freshLoan] using hfl) (by simpa [taintAbsIds_freshSym] using hf₀)
      (by simp [taintAbsIds_update, hupd]) (by simpa [taintAbsIds_uniqueAbsIn] using huniq)
      (by simp [taintAbsIds_findAbs?, hown]) (by simpa [taintAbsIds_uniqueAbsAt] using huo)
      (by simpa [taintAbsOf_projs] using hprojs) hmr
      (fun B hB p hp => by
        rw [taintAbsIds_abs] at hB
        rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
        simp only [taintAbsOf_absId, taintAbsOf_projs] at hp
        exact hno B₀ hB₀ p hp)
      hnotAbs
  | @expandSymRefMutNested Ω Ω₁ h ownerId A_owner ℓ σ σ₀ r τ₀ R_reg pre suf k
      hm hlook hbor hshape hnoSelf hnoRefInRef hnoOwnerRef hfl hf₀ hupd huniq hown huo hprojs
      hmr hnoO hnoR hnotAbs =>
    rw [taintAbsIds_expandSymRefMutNestedProjs,
      ← taintAbsIds_applyReorgExpandSymRefMutNestedITree ids b Ω h ownerId ℓ σ σ₀ r τ₀ k]
    exact .expandSymRefMutNested (A_owner := taintAbsOf ids b A_owner) hm
      (by simpa [taintAbsIds_lookup] using hlook) hbor hshape hnoSelf hnoRefInRef hnoOwnerRef
      (by simpa [taintAbsIds_freshLoan] using hfl) (by simpa [taintAbsIds_freshSym] using hf₀)
      (by simp [taintAbsIds_update, hupd]) (by simpa [taintAbsIds_uniqueAbsIn] using huniq)
      (by simp [taintAbsIds_findAbs?, hown]) (by simpa [taintAbsIds_uniqueAbsAt] using huo)
      (by simpa [taintAbsOf_projs] using hprojs) hmr hnoO
      (fun B hB hne p hp => by
        rw [taintAbsIds_abs] at hB
        rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
        exact hnoR B₀ hB₀ (by simpa using hne) p (by simpa using hp))
      hnotAbs
  | @expandSymRef Ω Ω₁ h ownerId A_owner ℓ σ σ₀ r τ₀ k
      hm hlook hflat hnoMut hfl hf₀ hupd huniq hown huo hho habsShr =>
    rw [taintAbsIds_expandSymRefProjs, ← taintAbsIds_applyReorgExpandSymRefITree ids b Ω h σ σ₀ r τ₀ k]
    exact .expandSymRef (A_owner := taintAbsOf ids b A_owner) hm
      (by simpa [taintAbsIds_lookup] using hlook) hflat hnoMut
      (by simpa [taintAbsIds_freshLoan] using hfl) (by simpa [taintAbsIds_freshSym] using hf₀)
      (by simp [taintAbsIds_update, hupd]) (by simpa [taintAbsIds_uniqueAbsIn] using huniq)
      (by simp [taintAbsIds_findAbs?, hown]) (by simpa [taintAbsIds_uniqueAbsAt] using huo)
      (by simpa [taintAbsOf_projs] using hho) habsShr
  | @endAbstraction Ω Ω_mid Ω' A pairs shrPairs links k k_shr
      hm hA hnoLoans hwaits hnoWaiter hrel hrelProjs hshr huniq hnotStatic =>
    rw [← taintAbsOf_applyReorgEndAbsITree ids b A links pairs k_shr]
    have hrel' := taintAbsIds_releaseAbsValsI ids b hrel
    rw [taintAbsIds_removeAbs] at hrel'
    have hshr' := taintAbsIds_bindShrReleasesITree ids b hshr
    rw [taintAbsIds_removeAbs] at hshr'
    exact .endAbstraction (A := taintAbsOf ids b A) hm
      (by simp [taintAbsIds_findAbs?, hA])
      (by simpa [taintAbsOf_hasNoActiveLoans] using hnoLoans)
      (by simpa [taintAbsOf_waitsOn] using hwaits)
      (fun C hC => by
        rw [taintAbsIds_abs] at hC
        rcases List.mem_map.mp hC with ⟨C₀, hC₀, rfl⟩
        simpa [taintAbsOf_waitsOn, taintAbsOf_absId] using hnoWaiter C₀ hC₀)
      (by simpa [taintAbsOf_vals] using hrel')
      (by simpa [taintAbsOf_projs] using taintAbsIds_releaseAbsProjsI ids b hrelProjs)
      (by simpa only [taintAbsOf_absId] using hshr')
      (by simpa [taintAbsIds_uniqueAbsAt] using huniq)
      (by simpa using hnotStatic)
  | @endAbstractionNested Ω Ω_mid Ω_p A pairs nestedPairs shrPairs links k k_shr
      hm hA hnoLoans hwaits hrel hrelProjs hshr huniq hnotStatic =>
    rw [taintAbsIds_removeWaitsOnAll,
      ← taintAbsIds_applyReorgEndAbsNestedITree ids b A (Ω.removeAbs A.absId).abs Ω_p links pairs nestedPairs k_shr,
      ← taintAbsIds_abs, taintAbsIds_removeAbs]
    have hrel' := taintAbsIds_releaseAbsValsNestedI ids b hrel
    rw [taintAbsIds_removeAbs] at hrel'
    have hshr' := taintAbsIds_bindShrReleasesITree ids b hshr
    rw [taintAbsIds_removeAbs] at hshr'
    simpa only [taintAbsOf_absId] using
      ReorgITreeM.endAbstractionNested (Ω := taintAbsIds ids b Ω) (A := taintAbsOf ids b A) hm
        (by simp [taintAbsOf_absId, taintAbsIds_findAbs?, hA])
        (by simpa [taintAbsOf_hasNoActiveLoans] using hnoLoans)
        (by simpa [taintAbsOf_waitsOn] using hwaits)
        (by simpa only [taintAbsOf_projs, taintAbsOf_vals, taintAbsOf_absId] using hrel')
        (by simpa [taintAbsOf_projs] using taintAbsIds_releaseAbsProjsI ids b hrelProjs)
        (by simpa only [taintAbsOf_absId] using hshr')
        (by simpa [taintAbsIds_uniqueAbsAt, taintAbsOf_absId] using huniq)
        (by simpa using hnotStatic)
  | @splitPendingMutBorrow Ω Ω₁ Ω₂ h_loan h_borrow pipeId A_pipe ℓ τ_in v_gb R_reg pre_p suf_p k
      hloan hloanAbs hbor hnb hna hborTy hvalid hupd₁ hupd₂ hpipe hpending huniqLoan huniqPipe
      hsplitOK hnoOtherPend hwaitsPipe =>
    rw [taintAbsIds_splitPendingResult ids b Ω₂ hpipe huniqPipe,
      ← taintAbsIds_applyReorgSplitPendingMutITree ids b Ω h_loan h_borrow pipeId ℓ τ_in R_reg pre_p suf_p k]
    simpa only [taintAbsOf_vals] using ReorgITreeM.splitPendingMutBorrow
      (Ω₁ := taintAbsIds ids b Ω₁) (A_pipe := taintAbsOf ids b A_pipe)
      (by simpa [taintAbsIds_lookup] using hloan) hloanAbs
      (by simpa [taintAbsIds_lookup] using hbor) hnb hna hborTy hvalid
      (by simp [taintAbsIds_update, hupd₁]) (by simp [taintAbsIds_update, hupd₂])
      (by simp [taintAbsIds_findAbs?, hpipe])
      (by simpa [taintAbsOf_projs] using hpending)
      (by simpa [taintAbsIds_uniqueAbsIn] using huniqLoan)
      (by simpa [taintAbsIds_uniqueAbsAt] using huniqPipe)
      hsplitOK
      (fun B hB p hp => by
        rw [taintAbsIds_abs] at hB
        rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
        simp only [taintAbsOf_absId, taintAbsOf_projs] at hp
        exact hnoOtherPend B₀ hB₀ p hp)
      (by simpa [taintAbsOf_waitsOn] using hwaitsPipe)
  | @splitPendingMutBorrowMulti Ω Ω₁ Ω₂ h_loan h_borrow ℓ τ_in v_gb targets k
      htargets_ne htargets_nd htargets_disj hloan hloanAbs hbor hnb hna hborTy hvalid hupd₁ hupd₂
      hpipes huniqLoan hsplitOK hnoOtherPend htargetNoOverlap hnoPendNestedBor =>
    rw [taintAbsIds_updateAbsListMulti,
      ← taintAbsIds_applyReorgSplitPendingMultiITree ids b Ω h_loan h_borrow ℓ τ_in targets k]
    refine .splitPendingMutBorrowMulti (Ω₁ := taintAbsIds ids b Ω₁)
      htargets_ne htargets_nd htargets_disj
      (by simpa [taintAbsIds_lookup] using hloan) hloanAbs
      (by simpa [taintAbsIds_lookup] using hbor) hnb hna hborTy hvalid
      (by simp [taintAbsIds_update, hupd₁]) (by simp [taintAbsIds_update, hupd₂])
      (fun t ht => by
        obtain ⟨A_pipe, hfp, hup, hpp, hwp⟩ := hpipes t ht
        exact ⟨taintAbsOf ids b A_pipe, by simp [taintAbsIds_findAbs?, hfp],
          by simpa [taintAbsIds_uniqueAbsAt] using hup,
          by simpa [taintAbsOf_projs] using hpp,
          by simpa [taintAbsOf_waitsOn] using hwp⟩)
      (by simpa [taintAbsIds_uniqueAbsIn] using huniqLoan) hsplitOK
      (fun B hB p hp => by
        rw [taintAbsIds_abs] at hB
        rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
        simp only [taintAbsOf_absId, taintAbsOf_projs] at hp
        exact hnoOtherPend B₀ hB₀ p hp)
      htargetNoOverlap
      (fun ℓ_m hℓ B hB p hp => by
        rw [taintAbsIds_abs] at hB
        rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
        exact hnoPendNestedBor ℓ_m hℓ B₀ hB₀ p (by simpa using hp))
  | @dropStaticMut Ω Ω' h_bor ℓ v_plain A τ k hlook hnb hna hpl hA hst hloan hnoBor hnr hupd =>
    exact .dropStaticMut (A := taintAbsOf ids b A)
      (by simpa [taintAbsIds_lookup] using hlook) hnb hna hpl
      (by rw [taintAbsIds_abs]; exact List.mem_map_of_mem hA)
      (by simpa using hst) (by simpa using hloan) hnoBor hnr
      (by simp [taintAbsIds_update, hupd])
  | @dropStaticLoanMut Ω A ℓ τ pre suf k hA hst hvals hnoBor hfl huniq =>
    rw [taintAbsIds_updateAbsVals]
    simpa only [taintAbsOf_absId] using ReorgITreeM.dropStaticLoanMut
      (Ω := taintAbsIds ids b Ω) (A := taintAbsOf ids b A)
      (by simp [taintAbsOf_absId, taintAbsIds_findAbs?, hA])
      (by simpa using hst) (by simpa using hvals)
      (by simpa [taintAbsIds_containsBorrowMut] using hnoBor)
      (by simpa only [taintAbsOf_absId, ← taintAbsIds_updateAbsVals, taintAbsIds_freshLoan] using hfl)
      (by simpa [taintAbsIds_uniqueAbsAt, taintAbsOf_absId] using huniq)
  | @freezeStatic Ω Ω₁ h_bor ℓ_leak ℓ_s v_plain A τ pre suf k
      hlook hnb hna hpt hupd hnbm hA hst hvals hnoBor hnr huniq hfl hnbr =>
    rw [taintAbsIds_updateAbsVals]
    simpa only [taintAbsOf_absId] using ReorgITreeM.freezeStatic
      (Ω := taintAbsIds ids b Ω) (Ω₁ := taintAbsIds ids b Ω₁) (A := taintAbsOf ids b A)
      (by simpa [taintAbsIds_lookup] using hlook) hnb hna hpt
      (by simp [taintAbsIds_update, hupd])
      (by simpa [taintAbsIds_containsBorrowMut] using hnbm)
      (by simp [taintAbsOf_absId, taintAbsIds_findAbs?, hA])
      (by simpa using hst) (by simpa using hvals) hnoBor hnr
      (by simpa [taintAbsIds_uniqueAbsAt, taintAbsOf_absId] using huniq)
      (by simpa only [taintAbsOf_absId, ← taintAbsIds_updateAbsVals, taintAbsIds_freshLoan] using hfl)
      (by simpa [taintAbsIds_containsBorrowRes] using hnbr)
  | @clearStaticAbs Ω A k hA hst hempty hwaits hnoWaiter huniq =>
    rw [taintAbsIds_removeAbs]
    simpa only [taintAbsOf_absId] using ReorgITreeM.clearStaticAbs
      (Ω := taintAbsIds ids b Ω) (A := taintAbsOf ids b A)
      (by simp [taintAbsOf_absId, taintAbsIds_findAbs?, hA])
      (by simpa using hst) (by simpa [taintAbsOf_vals, taintAbsOf_projs] using hempty)
      (by simpa using hwaits)
      (fun C hC => by
        rw [taintAbsIds_abs] at hC; rcases List.mem_map.mp hC with ⟨C₀, hC₀, rfl⟩
        simpa [taintAbsOf_waitsOn, taintAbsOf_absId] using hnoWaiter C₀ hC₀)
      (by simpa [taintAbsIds_uniqueAbsAt, taintAbsOf_absId] using huniq)
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | none => exact .none
  | congr _ heq ih => exact .congr ih heq

end ReorgTransport

/-! ## Section 4: `StateRelITree` and `SymEvalStmtITree` Transport -/

section EvalTransport

theorem taintAbsIds_pushAbs_taintAbsOf (ids : List AbsId) (b : Bool) (Ω : State) (A : RegionAbs) :
    taintAbsIds ids b (Ω.pushAbs A) = (taintAbsIds ids b Ω).pushAbs (taintAbsOf ids b A) := by
  cases b
  · rfl
  · rcases Ω with ⟨env, abs⟩
    simp [taintAbsIds_true, State.pushAbs]

@[simp] theorem taintAbsOf_containsBorrowShrRes (ids : List AbsId) (b : Bool) (A : RegionAbs) (ℓ : LLBC.Loan) :
    (taintAbsOf ids b A).containsBorrowShrRes ℓ = A.containsBorrowShrRes ℓ := by
  dsimp only [RegionAbs.containsBorrowShrRes]; rw [taintAbsOf_vals]

@[simp] theorem taintAbsOf_containsLoanMut (ids : List AbsId) (b : Bool) (A : RegionAbs) (ℓ : LLBC.Loan) :
    (taintAbsOf ids b A).containsLoanMut ℓ = A.containsLoanMut ℓ := by
  dsimp only [RegionAbs.containsLoanMut]; rw [taintAbsOf_vals]

@[simp] theorem taintAbsOf_containsLoan (ids : List AbsId) (b : Bool) (A : RegionAbs) (ℓ : LLBC.Loan) :
    (taintAbsOf ids b A).containsLoan ℓ = A.containsLoan ℓ := by
  dsimp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, RegionAbs.containsProjsLoan]
  rw [taintAbsOf_vals, taintAbsOf_projs]

@[simp] theorem taintAbsOf_containsBorrowMut (ids : List AbsId) (b : Bool) (A : RegionAbs) (ℓ : LLBC.Loan) :
    (taintAbsOf ids b A).containsBorrowMut ℓ = A.containsBorrowMut ℓ := by
  dsimp only [RegionAbs.containsBorrowMut]; rw [taintAbsOf_vals]

@[simp] theorem taintAbsOf_projBorrowsData (ids : List AbsId) (b : Bool) (A : RegionAbs) :
    (taintAbsOf ids b A).projBorrowsData = A.projBorrowsData := by
  dsimp only [taintAbsOf, taintAbsNoPureShr]; split <;> rfl

@[simp] theorem taintAbsOf_uniqProjCancel (ids : List AbsId) (b : Bool) (A₀ A₁ : RegionAbs) :
    RegionAbs.uniqProjCancel (taintAbsOf ids b A₀) (taintAbsOf ids b A₁) =
      RegionAbs.uniqProjCancel A₀ A₁ := by
  simp only [RegionAbs.uniqProjCancel, taintAbsOf_projs]

/-- Side-conditions ensuring `taintAbsIds ids b` preserves a `StateRelITree` derivation:
    fresh abstractions created inside the derivation must not collide with `ids`, and merged
    abstractions inherit `∈ ids` iff either merged input was in `ids`. -/
inductive StateRelTaintOk (ids : List AbsId) (b : Bool) :
    ∀ {E : Effect} {R : Type} {Ω₀ Ω₁ : State} {k₁ k₀ : ContITree E R},
      StateRelITree Ω₀ Ω₁ k₁ k₀ → Prop where
  | refl {E R} (Ω : State) (k : ContITree E R) :
      StateRelTaintOk ids b (.refl Ω k)
  | trans {E R Ω₀ Ω₁ Ω₂} {k₀ k₁ k₂ : ContITree E R}
      {h₀₁ : StateRelITree Ω₀ Ω₁ k₁ k₀} {h₁₂ : StateRelITree Ω₁ Ω₂ k₂ k₁} :
      StateRelTaintOk ids b h₀₁ → StateRelTaintOk ids b h₁₂ →
      StateRelTaintOk ids b (.trans h₀₁ h₁₂)
  | toSymbolic {E R Ω_l Ω_r h v σ τ} {k_r : ContITree E R} {f_v}
      {hlook hplain hfresh hupd he hsize hty huniq} :
      StateRelTaintOk ids b (.toSymbolic (Ω_l := Ω_l) (Ω_r := Ω_r) (h := h) (v := v) (σ := σ)
        (τ := τ) (k_r := k_r) (f_v := f_v) hlook hplain hfresh hupd he hsize hty huniq)
  | moveValue {E R Ω_l Ω₁ h v u τ} {k_r : ContITree E R} {f_v}
      {hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh he hsize hnotBot hty} :
      StateRelTaintOk ids b (.moveValue (Ω_l := Ω_l) (Ω₁ := Ω₁) (h := h) (v := v) (u := u)
        (τ := τ) (k_r := k_r) (f_v := f_v)
        hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh he hsize hnotBot hty)
  | toAbs {E R Ω_l u v As} {k_r k_l : ContITree E R} {hlook htoAbs hnodup hfresh hnonNested}
      (hnin : b = true → ∀ A ∈ As, A.absId ∉ ids) :
      StateRelTaintOk ids b (.toAbs (Ω_l := Ω_l) (u := u) (v := v) (As := As) (k_r := k_r) (k_l := k_l)
        hlook htoAbs hnodup hfresh hnonNested)
  | mergeAbs {E R Ω_l A₀ A₁ A} {k_r k_l : ContITree E R}
      {hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut hnoUncancMut hnoUncancProj
        hdisjProjBorrows huniqProjCancel hnoWaiter hnoCancelBorrow hnoCancelLoan hwaits₀ hwaits₁
        hnoPending₀ hnoPending₁ hchild₀ hchild₁}
      (hids : b = true → (A.absId ∈ ids ↔ A₀.absId ∈ ids ∨ A₁.absId ∈ ids)) :
      StateRelTaintOk ids b (.mergeAbs (Ω_l := Ω_l) (A₀ := A₀) (A₁ := A₁) (A := A) (k_r := k_r) (k_l := k_l)
        hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut hnoUncancMut hnoUncancProj
        hdisjProjBorrows huniqProjCancel hnoWaiter hnoCancelBorrow hnoCancelLoan hwaits₀ hwaits₁
        hnoPending₀ hnoPending₁ hchild₀ hchild₁)
  | mergeAbsWaits {E R Ω_l A₀ A₁ A} {k_r : ContITree E R}
      {hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut hnoUncancMut hnoUncancProj
        hdisjProjBorrows huniqProjCancel hnoBoth hdisjWaits hdisjPendingLoans hdisjPendingBorrows
        hnoReach hnoCancelBorrow hnoCancelLoan}
      (hids : b = true → (A.absId ∈ ids ↔ A₀.absId ∈ ids ∨ A₁.absId ∈ ids)) :
      StateRelTaintOk ids b (.mergeAbsWaits (Ω_l := Ω_l) (A₀ := A₀) (A₁ := A₁) (A := A) (k_r := k_r)
        hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut hnoUncancMut hnoUncancProj
        hdisjProjBorrows huniqProjCancel hnoBoth hdisjWaits hdisjPendingLoans hdisjPendingBorrows
        hnoReach hnoCancelBorrow hnoCancelLoan)
  | mergeParentChildWaits {E R Ω_l A₀ A₁ A'} {k_r : ContITree E R}
      {hA₀ hA₁ hne hchild huniqW hnoPending₀ hnoPending₁ hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut
        hnoUncancMut hnoUncancProj hdisjProjBorrows huniqProjCancel hnoOtherWaiter₁ hdisjWaits hnoReach₁₀
        hnoCancelBorrow hnoCancelLoan}
      (hids : b = true → (A'.absId ∈ ids ↔ A₀.absId ∈ ids ∨ A₁.absId ∈ ids)) :
      StateRelTaintOk ids b (.mergeParentChildWaits (Ω_l := Ω_l) (A₀ := A₀) (A₁ := A₁) (A' := A') (k_r := k_r)
        hA₀ hA₁ hne hchild huniqW hnoPending₀ hnoPending₁ hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut
        hnoUncancMut hnoUncancProj hdisjProjBorrows huniqProjCancel hnoOtherWaiter₁ hdisjWaits hnoReach₁₀
        hnoCancelBorrow hnoCancelLoan)
  | absTaintNoPureShr {E R Ω_l A} {k_r : ContITree E R} {hA hfalse huniq hnoPureWaiter hnotStatic} :
      StateRelTaintOk ids b (.absTaintNoPureShr (Ω_l := Ω_l) (A := A) (k_r := k_r)
        hA hfalse huniq hnoPureWaiter hnotStatic)
  | clearAbs {E R Ω_l A} {k_r : ContITree E R} {hA hempty hwaits hnoWaiter huniq} :
      StateRelTaintOk ids b (.clearAbs (Ω_l := Ω_l) (A := A) (k_r := k_r)
        hA hempty hwaits hnoWaiter huniq)
  | freshMutLoan {E R Ω_l Ω₁ h v ℓ τ u} {k_r : ContITree E R} {f_v}
      {hlook hfreshLoan hupd hfreshAnon he hsize hnotInShr hnotInAbs hty hhasAddr} :
      StateRelTaintOk ids b (.freshMutLoan (Ω_l := Ω_l) (Ω₁ := Ω₁) (h := h) (v := v) (ℓ := ℓ)
        (τ := τ) (u := u) (k_r := k_r) (f_v := f_v)
        hlook hfreshLoan hupd hfreshAnon he hsize hnotInShr hnotInAbs hty hhasAddr)
  | freshSharedLoan {E R Ω_l Ω_r h v ℓ} {k_r : ContITree E R}
      {hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan hnotInShr hnotInAbs hhasAddr} :
      StateRelTaintOk ids b (.freshSharedLoan (Ω_l := Ω_l) (Ω_r := Ω_r) (h := h) (v := v) (ℓ := ℓ)
        (k_r := k_r) hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan hnotInShr hnotInAbs hhasAddr)
  | reborrowMutBorrow {E R Ω_l Ω₁ h ℓ₀ ℓ₁ v τ u} {k_r : ContITree E R} {f_v}
      {hlook hfreshLoan hupd hfreshAnon he hsize huniq hty hnotInShr hnotInAbs} :
      StateRelTaintOk ids b (.reborrowMutBorrow (Ω_l := Ω_l) (Ω₁ := Ω₁) (h := h) (ℓ₀ := ℓ₀) (ℓ₁ := ℓ₁)
        (v := v) (τ := τ) (u := u) (k_r := k_r) (f_v := f_v)
        hlook hfreshLoan hupd hfreshAnon he hsize huniq hty hnotInShr hnotInAbs)
  | freshSharedBorrow {E R Ω_l h ℓ v u τ} {k_r : ContITree E R} {f_v}
      {hlook hfreshAnon he hty} :
      StateRelTaintOk ids b (.freshSharedBorrow (Ω_l := Ω_l) (h := h) (ℓ := ℓ) (v := v) (u := u) (τ := τ)
        (k_r := k_r) (f_v := f_v) hlook hfreshAnon he hty)
  | reborrowSharedLoan {E R Ω_l Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions}
      {k_r : ContITree E R} {f_v}
      {hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew he hnoMut hnodupInner huniqInner huniq
        hfreshSplits hneSplits hnodupSplits hrewSplits hnoStaticReg}
      (hnin : b = true → absId ∉ ids) :
      StateRelTaintOk ids b (.reborrowSharedLoan (Ω_l := Ω_l) (Ω₁ := Ω₁) (Ω₂ := Ω₂) (Ω₃ := Ω₃)
        (h_loan := h_loan) (ℓ₀ := ℓ₀) (ℓ₁ := ℓ₁) (v := v) (v_keep := v_keep) (v_fresh := v_fresh)
        (splits := splits) (absId := absId) (regions := regions) (k_r := k_r) (f_v := f_v)
        hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew he hnoMut hnodupInner huniqInner huniq
        hfreshSplits hneSplits hnodupSplits hrewSplits hnoStaticReg)
  | absEndSharedLoan {E R Ω_l Ω_r h ℓ v} {k_r : ContITree E R}
      {hinAbs hlook hnoBor hupd hfreshLoan huniq hnoTopBsr hnotStatic} :
      StateRelTaintOk ids b (.absEndSharedLoan (Ω_l := Ω_l) (Ω_r := Ω_r) (h := h) (ℓ := ℓ) (v := v)
        (k_r := k_r) hinAbs hlook hnoBor hupd hfreshLoan huniq hnoTopBsr hnotStatic)
  | absEndSharedLoanDrop {E R Ω_l A ℓ v pre suf} {k_r : ContITree E R}
      {hA hvals hnoBor hdrop hfreshLoan huniq hborHasLoan} :
      StateRelTaintOk ids b (.absEndSharedLoanDrop (Ω_l := Ω_l) (A := A) (ℓ := ℓ) (v := v)
        (pre := pre) (suf := suf) (k_r := k_r) hA hvals hnoBor hdrop hfreshLoan huniq hborHasLoan)
  | absEndDupSharedBorrow {E R Ω_l A ℓ τ₁ τ₂ pre suf} {k_r : ContITree E R}
      {hA hvals hloan huniq} :
      StateRelTaintOk ids b (.absEndDupSharedBorrow (Ω_l := Ω_l) (A := A) (ℓ := ℓ) (τ₁ := τ₁) (τ₂ := τ₂)
        (pre := pre) (suf := suf) (k_r := k_r) hA hvals hloan huniq)
  | reborrowSharedBorrow {E R Ω_l Ω₁ Ω₂ Ω_r h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions}
      {k_r : ContITree E R} {f_v}
      {hloan hpart hfreshLoan hfreshAbs hupd hrew he hnodupInner huniqInner huniq
        hfreshSplits hneSplits hnodupSplits hrewSplits hnoStaticReg}
      (hnin : b = true → absId ∉ ids) :
      StateRelTaintOk ids b (.reborrowSharedBorrow (Ω_l := Ω_l) (Ω₁ := Ω₁) (Ω₂ := Ω₂) (Ω_r := Ω_r)
        (h_loan := h_loan) (ℓ₀ := ℓ₀) (ℓ₁ := ℓ₁) (v := v) (v_keep := v_keep) (v_fresh := v_fresh)
        (splits := splits) (absId := absId) (regions := regions) (k_r := k_r) (f_v := f_v)
        hloan hpart hfreshLoan hfreshAbs hupd hrew he hnodupInner huniqInner huniq
        hfreshSplits hneSplits hnodupSplits hrewSplits hnoStaticReg)
  | absClearValue {E R Ω_l A v pre suf} {k_r : ContITree E R} {hA hplain hvals huniq} :
      StateRelTaintOk ids b (.absClearValue (Ω_l := Ω_l) (A := A) (v := v) (pre := pre) (suf := suf)
        (k_r := k_r) hA hplain hvals huniq)
  | absClearSymB {E R Ω_l A σ τ pre suf} {k_r : ContITree E R} {hA hvals huniq} :
      StateRelTaintOk ids b (.absClearSymB (Ω_l := Ω_l) (A := A) (σ := σ) (τ := τ) (pre := pre) (suf := suf)
        (k_r := k_r) hA hvals huniq)
  | absDeconstructPair {E R Ω_l A v₀ v₁ pre suf} {k_r : ContITree E R}
      {hA hvals hplain₀ hplain₁ huniq} :
      StateRelTaintOk ids b (.absDeconstructPair (Ω_l := Ω_l) (A := A) (v₀ := v₀) (v₁ := v₁)
        (pre := pre) (suf := suf) (k_r := k_r) hA hvals hplain₀ hplain₁ huniq)
  | absDeconstructSum {E R Ω_l A w v τ pre suf} {k_r : ContITree E R}
      {hA hw hvals hplain huniq} :
      StateRelTaintOk ids b (.absDeconstructSum (Ω_l := Ω_l) (A := A) (w := w) (v := v) (τ := τ)
        (pre := pre) (suf := suf) (k_r := k_r) hA hw hvals hplain huniq)
  | anonValue {E R Ω_l u v} {k_r : ContITree E R} {f_v} {hfreshAnon hclear he} :
      StateRelTaintOk ids b (.anonValue (Ω_l := Ω_l) (u := u) (v := v) (k_r := k_r) (f_v := f_v)
        hfreshAnon hclear he)
  | absPerm {E R Ω_l A vals'} {k_r : ContITree E R} {hA hperm huniq} :
      StateRelTaintOk ids b (.absPerm (Ω_l := Ω_l) (A := A) (vals' := vals') (k_r := k_r) hA hperm huniq)
  | absPermProjs {E R Ω_l A projs'} {k_r : ContITree E R} {hA hperm hpendNodup huniq} :
      StateRelTaintOk ids b (.absPermProjs (Ω_l := Ω_l) (A := A) (projs' := projs') (k_r := k_r)
        hA hperm hpendNodup huniq)
  | substLoan {E R Ω_l ℓ_new ℓ_old} {k_r : ContITree E R} {hfresh hvalid} :
      StateRelTaintOk ids b (.substLoan (Ω_l := Ω_l) (ℓ_new := ℓ_new) (ℓ_old := ℓ_old) (k_r := k_r)
        hfresh hvalid)
  | botCongr {E R Ω_l Ω_r h τ₁ τ₂} {k_r : ContITree E R} {hlook hupd hty huniq hnotInBor} :
      StateRelTaintOk ids b (.botCongr (Ω_l := Ω_l) (Ω_r := Ω_r) (h := h) (τ₁ := τ₁) (τ₂ := τ₂)
        (k_r := k_r) hlook hupd hty huniq hnotInBor)
  | borrowCongr {E R Ω_l Ω_r h ℓ τ₁ τ₂ v₁ v₂} {k_r : ContITree E R} {hv hlook hupd hty huniq hnotInBor} :
      StateRelTaintOk ids b (.borrowCongr (Ω_l := Ω_l) (Ω_r := Ω_r) (h := h) (ℓ := ℓ) (τ₁ := τ₁) (τ₂ := τ₂)
        (v₁ := v₁) (v₂ := v₂) (k_r := k_r) hv hlook hupd hty huniq hnotInBor)
  | toSymbolicWithBorrows {E R Ω_l Ω_mid h v σ τ absId regions As} {k_r : ContITree E R} {f_v}
      {hlook hmove hmutPlain hflat hhb hnotInBor hnotInAbs hfreshSym hfreshAbs hupd htoAbs he hsize hty
        huniq hnoRefInRef hnoSymB haddr hnr hnoStaticReg hnoStaticTy}
      (hnin : b = true → absId ∉ ids) :
      StateRelTaintOk ids b (.toSymbolicWithBorrows (Ω_l := Ω_l) (Ω_mid := Ω_mid) (h := h) (v := v) (σ := σ)
        (τ := τ) (absId := absId) (regions := regions) (As := As) (k_r := k_r) (f_v := f_v)
        hlook hmove hmutPlain hflat hhb hnotInBor hnotInAbs hfreshSym hfreshAbs hupd htoAbs he hsize hty
        huniq hnoRefInRef hnoSymB haddr hnr hnoStaticReg hnoStaticTy)
  | substSymB {E R Ω_l σ_new σ_old} {k_r : ContITree E R} {hbound hfresh hvals} :
      StateRelTaintOk ids b (.substSymB (Ω_l := Ω_l) (σ_new := σ_new) (σ_old := σ_old) (k_r := k_r)
        hbound hfresh hvals)
  | joinNestedMutBor {E R Ω_l Ω_mid h ℓ₀ ℓ_pp v₀ σ_pp τ_in id_outer id_pipe id_main regions_outer As}
      {k_r : ContITree E R} {f_v}
      {hlook hbor hflat hnotInBor hnotInAbs hmutPlain hfreshLoan hfreshSym hupd htoAbs he
        hfreshOuter hfreshPipe hfreshMain hne_op hne_om hne_pm hsize hty huniq hnoRefInRef hnoSymB
        haddr hnr hmove hnoStaticReg hnoStaticTy}
      (hnin : b = true → id_outer ∉ ids ∧ id_pipe ∉ ids ∧ id_main ∉ ids) :
      StateRelTaintOk ids b (.joinNestedMutBor (Ω_l := Ω_l) (Ω_mid := Ω_mid) (h := h) (ℓ₀ := ℓ₀) (ℓ_pp := ℓ_pp)
        (v₀ := v₀) (σ_pp := σ_pp) (τ_in := τ_in) (id_outer := id_outer) (id_pipe := id_pipe) (id_main := id_main)
        (regions_outer := regions_outer) (As := As) (k_r := k_r) (f_v := f_v)
        hlook hbor hflat hnotInBor hnotInAbs hmutPlain hfreshLoan hfreshSym hupd htoAbs he
        hfreshOuter hfreshPipe hfreshMain hne_op hne_om hne_pm hsize hty huniq hnoRefInRef hnoSymB
        haddr hnr hmove hnoStaticReg hnoStaticTy)
  | splitProjLoans {E R Ω_l A σ τ τ₁ τ₂ Rs R₁ R₂ pre suf} {k_r : ContITree E R}
      {hA huniq hprojs hsplit hnr hflat hnotValSym hne₁ hne₂ hndR hfreshGlobal} :
      StateRelTaintOk ids b (.splitProjLoans (Ω_l := Ω_l) (A := A) (σ := σ) (τ := τ) (τ₁ := τ₁) (τ₂ := τ₂)
        (Rs := Rs) (R₁ := R₁) (R₂ := R₂) (pre := pre) (suf := suf) (k_r := k_r)
        hA huniq hprojs hsplit hnr hflat hnotValSym hne₁ hne₂ hndR hfreshGlobal)
  | splitProjBorrows {E R Ω_l A σ τ τ₁ τ₂ Rs R₁ R₂ pre suf} {k_r : ContITree E R}
      {hA huniq hprojs hsplit hnr hflat hne₁ hne₂ hneR hlocalFresh} :
      StateRelTaintOk ids b (.splitProjBorrows (Ω_l := Ω_l) (A := A) (σ := σ) (τ := τ) (τ₁ := τ₁) (τ₂ := τ₂)
        (Rs := Rs) (R₁ := R₁) (R₂ := R₂) (pre := pre) (suf := suf) (k_r := k_r)
        hA huniq hprojs hsplit hnr hflat hne₁ hne₂ hneR hlocalFresh)
  | dropStaticMut {E R Ω_l Ω_r h_bor ℓ v_plain A τ} {k_r : ContITree E R}
      {hlook hnotInBor hnotInAbs hplain hA hstatic hloan hnoBor hnr hupd} :
      StateRelTaintOk ids b (.dropStaticMut (Ω_l := Ω_l) (Ω_r := Ω_r) (h_bor := h_bor)
        (ℓ := ℓ) (v_plain := v_plain) (A := A) (τ := τ) (k_r := k_r)
        hlook hnotInBor hnotInAbs hplain hA hstatic hloan hnoBor hnr hupd)
  | dropStaticLoanMut {E R Ω_l A ℓ τ pre suf} {k_r : ContITree E R}
      {hA hstatic hvals hnoBor hfreshLoan huniq} :
      StateRelTaintOk ids b (.dropStaticLoanMut (Ω_l := Ω_l) (A := A) (ℓ := ℓ) (τ := τ)
        (pre := pre) (suf := suf) (k_r := k_r) hA hstatic hvals hnoBor hfreshLoan huniq)
  | dropStaticShr {E R Ω_l Ω_r h ℓ_s τ A} {k_r : ContITree E R}
      {hlook hnotInBor hnotInAbs hA hstatic hloan hupd} :
      StateRelTaintOk ids b (.dropStaticShr (Ω_l := Ω_l) (Ω_r := Ω_r) (h := h) (ℓ_s := ℓ_s)
        (τ := τ) (A := A) (k_r := k_r) hlook hnotInBor hnotInAbs hA hstatic hloan hupd)
  | introEmptyAbs {E R Ω_l absId regions} {k_r : ContITree E R} {hfresh hstaticReg}
      (hnin : b = true → regions.contains staticRegion = Bool.false → absId ∉ ids) :
      StateRelTaintOk ids b (.introEmptyAbs (Ω_l := Ω_l) (absId := absId) (regions := regions)
        (k_r := k_r) hfresh hstaticReg)
  | congr {E R Ω_l Ω_r} {k_r k_l k_l' : ContITree E R} {hrel : StateRelITree Ω_l Ω_r k_r k_l}
      (heq : ∀ ρ, k_l' ρ = k_l ρ) :
      StateRelTaintOk ids b hrel → StateRelTaintOk ids b (.congr hrel heq)

theorem StateRelTaintOk.of_false (ids : List AbsId) {E : Effect} {R : Type} {Ω₀ Ω₁ : State}
    {k₁ k₀ : ContITree E R} (h : StateRelITree Ω₀ Ω₁ k₁ k₀) :
    StateRelTaintOk ids false h := by
  induction h with
  | refl => exact .refl _ _
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | @toSymbolic Ω_l Ω_r h v σ τ k_r f_v hlook hplain hfresh hupd he hsize hty huniq =>
    exact @StateRelTaintOk.toSymbolic ids false E R Ω_l Ω_r h v σ τ k_r f_v hlook hplain hfresh hupd he hsize hty huniq
  | @moveValue Ω_l Ω₁ h v u τ k_r f_v hlook hno hnb hna hupd hfr he hsz hnbot hty =>
    exact @StateRelTaintOk.moveValue ids false E R Ω_l Ω₁ h v u τ k_r f_v hlook hno hnb hna hupd hfr he hsz hnbot hty
  | @toAbs Ω_l u v As k_r k_l hlook htoAbs hnd hfr hnn =>
    exact @StateRelTaintOk.toAbs ids false E R Ω_l u v As k_r k_l hlook htoAbs hnd hfr hnn (fun hb => by cases hb)
  | @mergeAbs Ω_l A₀ A₁ A k_r k_l a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 =>
    exact @StateRelTaintOk.mergeAbs ids false E R Ω_l A₀ A₁ A k_r k_l a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 (fun hb => by cases hb)
  | @mergeAbsWaits Ω_l A₀ A₁ A k_r a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 =>
    exact @StateRelTaintOk.mergeAbsWaits ids false E R Ω_l A₀ A₁ A k_r a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 (fun hb => by cases hb)
  | @mergeParentChildWaits Ω_l A₀ A₁ A' k_r a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 =>
    exact @StateRelTaintOk.mergeParentChildWaits ids false E R Ω_l A₀ A₁ A' k_r a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 (fun hb => by cases hb)
  | @absTaintNoPureShr Ω_l A k_r a1 a2 a3 a4 a5 =>
    exact @StateRelTaintOk.absTaintNoPureShr ids false E R Ω_l A k_r a1 a2 a3 a4 a5
  | @clearAbs Ω_l A k_r a1 a2 a3 a4 a5 =>
    exact @StateRelTaintOk.clearAbs ids false E R Ω_l A k_r a1 a2 a3 a4 a5
  | @freshMutLoan Ω_l Ω₁ h v ℓ τ u k_r f_v a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    exact @StateRelTaintOk.freshMutLoan ids false E R Ω_l Ω₁ h v ℓ τ u k_r f_v a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  | @freshSharedLoan Ω_l Ω_r h v ℓ k_r a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    exact @StateRelTaintOk.freshSharedLoan ids false E R Ω_l Ω_r h v ℓ k_r a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  | @reborrowMutBorrow Ω_l Ω₁ h ℓ₀ ℓ₁ v τ u k_r f_v a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    exact @StateRelTaintOk.reborrowMutBorrow ids false E R Ω_l Ω₁ h ℓ₀ ℓ₁ v τ u k_r f_v a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  | @freshSharedBorrow Ω_l h ℓ v u τ k_r f_v a1 a2 a3 a4 =>
    exact @StateRelTaintOk.freshSharedBorrow ids false E R Ω_l h ℓ v u τ k_r f_v a1 a2 a3 a4
  | @reborrowSharedLoan Ω_l Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_k v_f sp aid regs k_r f_v a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 =>
    exact @StateRelTaintOk.reborrowSharedLoan ids false E R Ω_l Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_k v_f sp aid regs k_r f_v a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 (fun hb => by cases hb)
  | @absEndSharedLoan Ω_l Ω_r h ℓ v k_r a1 a2 a3 a4 a5 a6 a7 a8 =>
    exact @StateRelTaintOk.absEndSharedLoan ids false E R Ω_l Ω_r h ℓ v k_r a1 a2 a3 a4 a5 a6 a7 a8
  | @absEndSharedLoanDrop Ω_l A ℓ v pre suf k_r a1 a2 a3 a4 a5 a6 a7 =>
    exact @StateRelTaintOk.absEndSharedLoanDrop ids false E R Ω_l A ℓ v pre suf k_r a1 a2 a3 a4 a5 a6 a7
  | @absEndDupSharedBorrow Ω_l A ℓ τ₁ τ₂ pre suf k_r a1 a2 a3 a4 =>
    exact @StateRelTaintOk.absEndDupSharedBorrow ids false E R Ω_l A ℓ τ₁ τ₂ pre suf k_r a1 a2 a3 a4
  | @reborrowSharedBorrow Ω_l Ω₁ Ω₂ Ω_r h_loan ℓ₀ ℓ₁ v v_k v_f sp aid regs k_r f_v a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 =>
    exact @StateRelTaintOk.reborrowSharedBorrow ids false E R Ω_l Ω₁ Ω₂ Ω_r h_loan ℓ₀ ℓ₁ v v_k v_f sp aid regs k_r f_v a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 (fun hb => by cases hb)
  | @absClearValue Ω_l A v pre suf k_r a1 a2 a3 a4 =>
    exact @StateRelTaintOk.absClearValue ids false E R Ω_l A v pre suf k_r a1 a2 a3 a4
  | @absClearSymB Ω_l A σ τ pre suf k_r a1 a2 a3 =>
    exact @StateRelTaintOk.absClearSymB ids false E R Ω_l A σ τ pre suf k_r a1 a2 a3
  | @absDeconstructPair Ω_l A v₀ v₁ pre suf k_r a1 a2 a3 a4 a5 =>
    exact @StateRelTaintOk.absDeconstructPair ids false E R Ω_l A v₀ v₁ pre suf k_r a1 a2 a3 a4 a5
  | @absDeconstructSum Ω_l A w v τ pre suf k_r a1 a2 a3 a4 a5 =>
    exact @StateRelTaintOk.absDeconstructSum ids false E R Ω_l A w v τ pre suf k_r a1 a2 a3 a4 a5
  | @anonValue Ω_l u v k_r f_v a1 a2 a3 =>
    exact @StateRelTaintOk.anonValue ids false E R Ω_l u v k_r f_v a1 a2 a3
  | @absPerm Ω_l A vals' k_r a1 a2 a3 =>
    exact @StateRelTaintOk.absPerm ids false E R Ω_l A vals' k_r a1 a2 a3
  | @absPermProjs Ω_l A projs' k_r a1 a2 a3 a4 =>
    exact @StateRelTaintOk.absPermProjs ids false E R Ω_l A projs' k_r a1 a2 a3 a4
  | @substLoan Ω_l ℓ_n ℓ_o k_r a1 a2 =>
    exact @StateRelTaintOk.substLoan ids false E R Ω_l ℓ_n ℓ_o k_r a1 a2
  | @botCongr Ω_l Ω_r h τ₁ τ₂ k_r a1 a2 a3 a4 a5 =>
    exact @StateRelTaintOk.botCongr ids false E R Ω_l Ω_r h τ₁ τ₂ k_r a1 a2 a3 a4 a5
  | @borrowCongr Ω_l Ω_r h ℓ τ₁ τ₂ v₁ v₂ k_r a1 a2 a3 a4 a5 a6 =>
    exact @StateRelTaintOk.borrowCongr ids false E R Ω_l Ω_r h ℓ τ₁ τ₂ v₁ v₂ k_r a1 a2 a3 a4 a5 a6
  | @toSymbolicWithBorrows Ω_l Ω_m h v σ τ aid regs As k_r f_v a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 =>
    exact @StateRelTaintOk.toSymbolicWithBorrows ids false E R Ω_l Ω_m h v σ τ aid regs As k_r f_v a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 (fun hb => by cases hb)
  | @substSymB Ω_l σ_n σ_o k_r a1 a2 a3 =>
    exact @StateRelTaintOk.substSymB ids false E R Ω_l σ_n σ_o k_r a1 a2 a3
  | @joinNestedMutBor Ω_l Ω_m h ℓ₀ ℓ_p v₀ σ_p τ_i id_o id_p id_m ro As k_r f_v a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 =>
    exact @StateRelTaintOk.joinNestedMutBor ids false E R Ω_l Ω_m h ℓ₀ ℓ_p v₀ σ_p τ_i id_o id_p id_m ro As k_r f_v a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 (fun hb => by cases hb)
  | @splitProjLoans Ω_l A σ τ τ₁ τ₂ Rs R₁ R₂ pre suf k_r a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
    exact @StateRelTaintOk.splitProjLoans ids false E R Ω_l A σ τ τ₁ τ₂ Rs R₁ R₂ pre suf k_r a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
  | @splitProjBorrows Ω_l A σ τ τ₁ τ₂ Rs R₁ R₂ pre suf k_r a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    exact @StateRelTaintOk.splitProjBorrows ids false E R Ω_l A σ τ τ₁ τ₂ Rs R₁ R₂ pre suf k_r a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  | @dropStaticMut Ω_l Ω_r h_bor ℓ v_plain A τ k_r a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    exact @StateRelTaintOk.dropStaticMut ids false E R Ω_l Ω_r h_bor ℓ v_plain A τ k_r a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  | @dropStaticLoanMut Ω_l A ℓ τ pre suf k_r a1 a2 a3 a4 a5 a6 =>
    exact @StateRelTaintOk.dropStaticLoanMut ids false E R Ω_l A ℓ τ pre suf k_r a1 a2 a3 a4 a5 a6
  | @dropStaticShr Ω_l Ω_r h ℓ_s τ A k_r a1 a2 a3 a4 a5 a6 a7 =>
    exact @StateRelTaintOk.dropStaticShr ids false E R Ω_l Ω_r h ℓ_s τ A k_r a1 a2 a3 a4 a5 a6 a7
  | @introEmptyAbs Ω_l absId regions k_r a1 a2 =>
    exact @StateRelTaintOk.introEmptyAbs ids false E R Ω_l absId regions k_r a1 a2 (fun hb _ => by cases hb)
  | @congr Ω_l Ω_r k_r k_l k_l' _ heq ih => exact .congr heq ih

theorem taintAbsIds_stateRelITree (ids : List AbsId) (b : Bool) {E : Effect} {R : Type}
    {Ω₀ Ω₁ : State} {k₁ k₀ : ContITree E R} {h : StateRelITree Ω₀ Ω₁ k₁ k₀}
    (hok : StateRelTaintOk ids b h) :
    StateRelITree (taintAbsIds ids b Ω₀) (taintAbsIds ids b Ω₁) k₁ k₀ := by
  induction hok with
  | refl Ω k => exact .refl _ k
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | @toSymbolic Ω_l Ω_r h_hole v σ τ k_r f_v hlook hplain hfresh hupd he hsize hty huniq =>
    have hupd' : (taintAbsIds ids b Ω_l).update h_hole (.sym σ τ) = some (taintAbsIds ids b Ω_r) := by
      simp [taintAbsIds_update, hupd]
    exact .toSymbolic (by simpa [taintAbsIds_lookup] using hlook) hplain
      ((taintAbsIds_freshSym ids b Ω_l σ).mpr hfresh) hupd'
      (taintAbsIds_holeOrValITree ids b he) hsize hty
      (by simpa [taintAbsIds_uniqueAbsIn] using huniq)
  | @moveValue Ω_l Ω₁ h_hole v u τ k_r f_v
      hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh he hsize hnotBot hty =>
    have hupd' : (taintAbsIds ids b Ω_l).update h_hole (.bot τ) = some (taintAbsIds ids b Ω₁) := by
      simp [taintAbsIds_update, hupd]
    rw [taintAbsIds_set]
    exact .moveValue (by simpa [taintAbsIds_lookup] using hlook) hnoOuterLoan hnotInBor hnotInAbs
      hupd' (by simpa [taintAbsIds_apply] using hfresh) (taintAbsIds_holeOrValITree ids b he)
      hsize hnotBot hty
  | @toAbs Ω_l u v As k_r k_l hlook htoAbs hnodup hfresh hnonNested hnin =>
    have hpush : taintAbsIds ids b ((Ω_l.erase (.unnamed u)).pushAbsList As) =
        ((taintAbsIds ids b Ω_l).erase (.unnamed u)).pushAbsList As := by
      cases b with
      | false => rfl
      | true => rw [taintAbsIds_pushAbsList ids true _ (hnin rfl), taintAbsIds_erase]
    rw [hpush]
    exact .toAbs (by simpa [taintAbsIds_apply] using hlook) htoAbs hnodup
      (fun A hA => (taintAbsIds_freshAbsId ids b Ω_l A.absId).mpr (hfresh A hA)) hnonNested
  | @mergeAbs Ω_l A₀ A₁ A k_r k_l hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs
      hnoDupShr hnoDupMut hnoUncancMut hnoUncancProj hdisjProjBorrows huniqProjCancel
      hnoWaiter hnoCancelBorrow hnoCancelLoan hwaits₀ hwaits₁ hnoPending₀ hnoPending₁
      hchild₀ hchild₁ hids =>
    rw [taintAbsIds_pushAbs_taintAbsOf, taintAbsIds_removeAbs, taintAbsIds_removeAbs]
    simpa only [taintAbsOf_absId] using StateRelITree.mergeAbs (Ω_l := taintAbsIds ids b Ω_l)
      (A₀ := taintAbsOf ids b A₀) (A₁ := taintAbsOf ids b A₁) (A := taintAbsOf ids b A)
      (by simp [taintAbsOf_absId, taintAbsIds_findAbs?, hA₀])
      (by simp [taintAbsOf_absId, taintAbsIds_findAbs?, hA₁])
      (by simpa [taintAbsOf_absId] using hne)
      (taintAbsOf_mergeAbsITree ids b hmerge hids)
      (by simpa [taintAbsIds_uniqueAbsAt, taintAbsOf_absId] using huniq₀)
      (by simpa [taintAbsIds_uniqueAbsAt, taintAbsOf_absId] using huniq₁)
      (by simpa only [taintAbsOf_absId, ← taintAbsIds_removeAbs, taintAbsIds_freshAbsId] using hfreshAbs)
      (fun ℓ h₁ h₂ => by
        simpa only [taintAbsOf_containsBorrowShrRes, ← taintAbsIds_removeAbs, taintAbsIds_containsLoanShr,
          taintAbsOf_absId] using hnoDupShr ℓ (by simpa using h₁) (by simpa using h₂))
      (fun ℓ h₁ h₂ => by
        simpa only [taintAbsOf_containsLoanMut, taintAbsOf_containsLoan, ← taintAbsIds_removeAbs,
          taintAbsIds_freshLoan, taintAbsOf_absId] using hnoDupMut ℓ (by simpa using h₁) (by simpa using h₂))
      (fun ℓ h₀ h₁ => by
        simpa [taintAbsOf_containsLoanMut] using hnoUncancMut ℓ (by simpa using h₀) (by simpa using h₁))
      (fun σ τ₀ τ₁ R₀ R₁ hp₀ hp₁ => by
        simpa [taintAbsOf_projs] using hnoUncancProj σ τ₀ τ₁ R₀ R₁ (by simpa using hp₀) (by simpa using hp₁))
      (by simpa [taintAbsOf_projBorrowsData] using hdisjProjBorrows)
      (by simpa [taintAbsOf_uniqProjCancel] using huniqProjCancel)
      (fun C hC hc₀ hc₁ => by
        rw [taintAbsIds_abs] at hC; rcases List.mem_map.mp hC with ⟨C₀, hC₀, rfl⟩
        simpa [taintAbsOf_absId, taintAbsOf_waitsOn] using
          hnoWaiter C₀ hC₀ (by simpa using hc₀) (by simpa using hc₁))
      (fun ℓ τ R hex hval => by
        rcases hex with ⟨C, hC, hmem⟩
        rw [taintAbsIds_abs] at hC; rcases List.mem_map.mp hC with ⟨C₀, hC₀, rfl⟩
        simpa [taintAbsOf_vals] using
          hnoCancelBorrow ℓ τ R ⟨C₀, hC₀, by simpa using hmem⟩ (by simpa using hval))
      (fun ℓ τ R hex hl => by
        rcases hex with ⟨C, hC, hmem⟩
        rw [taintAbsIds_abs] at hC; rcases List.mem_map.mp hC with ⟨C₀, hC₀, rfl⟩
        simpa [taintAbsOf_containsLoanMut] using
          hnoCancelLoan ℓ τ R ⟨C₀, hC₀, by simpa using hmem⟩ (by simpa using hl))
      (by simpa [taintAbsOf_waitsOn] using hwaits₀)
      (by simpa [taintAbsOf_waitsOn] using hwaits₁)
      (by simpa [taintAbsOf_projs] using hnoPending₀)
      (by simpa [taintAbsOf_projs] using hnoPending₁)
      (by simpa [taintAbsOf_childOutTys] using hchild₀)
      (by simpa [taintAbsOf_childOutTys] using hchild₁)
  | @mergeAbsWaits Ω_l A₀ A₁ A k_r hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs
      hnoDupShr hnoDupMut hnoUncancMut hnoUncancProj hdisjProjBorrows huniqProjCancel
      hnoBoth hdisjWaits hdisjPendingLoans hdisjPendingBorrows hnoReach hnoCancelBorrow hnoCancelLoan hids =>
    rw [← taintAbsIds_synthesizeMergeAbsWaitsITree ids b Ω_l A₀ A₁ A k_r,
      taintAbsIds_pushAbs_taintAbsOf, taintAbsIds_rewriteWaitsOnAll, taintAbsIds_rewriteWaitsOnAll,
      taintAbsIds_removeAbs, taintAbsIds_removeAbs]
    simpa only [taintAbsOf_absId] using StateRelITree.mergeAbsWaits
      (Ω_l := taintAbsIds ids b Ω_l) (A₀ := taintAbsOf ids b A₀) (A₁ := taintAbsOf ids b A₁)
      (A := taintAbsOf ids b A)
      (by simp [taintAbsOf_absId, taintAbsIds_findAbs?, hA₀])
      (by simp [taintAbsOf_absId, taintAbsIds_findAbs?, hA₁])
      (by simpa [taintAbsOf_absId] using hne)
      (taintAbsOf_mergeAbs ids b hmerge hids)
      (by simpa [taintAbsIds_uniqueAbsAt, taintAbsOf_absId] using huniq₀)
      (by simpa [taintAbsIds_uniqueAbsAt, taintAbsOf_absId] using huniq₁)
      (by simpa only [taintAbsOf_absId, ← taintAbsIds_removeAbs, taintAbsIds_freshAbsId] using hfreshAbs)
      (fun ℓ h₁ h₂ => by
        simpa only [taintAbsOf_containsBorrowShrRes, ← taintAbsIds_removeAbs, taintAbsIds_containsLoanShr,
          taintAbsOf_absId] using hnoDupShr ℓ (by simpa using h₁) (by simpa using h₂))
      (fun ℓ h₁ h₂ => by
        simpa only [taintAbsOf_containsLoanMut, taintAbsOf_containsLoan, ← taintAbsIds_removeAbs,
          taintAbsIds_freshLoan, taintAbsOf_absId] using hnoDupMut ℓ (by simpa using h₁) (by simpa using h₂))
      (fun ℓ h₀ h₁ => by
        simpa [taintAbsOf_containsLoanMut] using hnoUncancMut ℓ (by simpa using h₀) (by simpa using h₁))
      (fun σ τ₀ τ₁ R₀ R₁ hp₀ hp₁ => by
        simpa [taintAbsOf_projs] using hnoUncancProj σ τ₀ τ₁ R₀ R₁ (by simpa using hp₀) (by simpa using hp₁))
      (by simpa [taintAbsOf_projBorrowsData] using hdisjProjBorrows)
      (by simpa [taintAbsOf_uniqProjCancel] using huniqProjCancel)
      (fun C hC hc₀ hc₁ => by
        rw [taintAbsIds_abs] at hC; rcases List.mem_map.mp hC with ⟨C₀, hC₀, rfl⟩
        simpa [taintAbsOf_absId, taintAbsOf_waitsOn] using
          hnoBoth C₀ hC₀ (by simpa using hc₀) (by simpa using hc₁))
      (fun w hw => by simpa [taintAbsOf_waitsOn] using hdisjWaits w (by simpa using hw))
      (by simpa [taintAbsOf_pendingProjLoansData] using hdisjPendingLoans)
      (by simpa [taintAbsOf_pendingProjBorrowsData] using hdisjPendingBorrows)
      (by simpa [taintAbsOf_absId, taintAbsIds_waitsReachable] using hnoReach)
      (fun ℓ τ R hex hval => by
        rcases hex with ⟨C, hC, hmem⟩
        rw [taintAbsIds_abs] at hC; rcases List.mem_map.mp hC with ⟨C₀, hC₀, rfl⟩
        simpa [taintAbsOf_vals] using
          hnoCancelBorrow ℓ τ R ⟨C₀, hC₀, by simpa using hmem⟩ (by simpa using hval))
      (fun ℓ τ R hex hl => by
        rcases hex with ⟨C, hC, hmem⟩
        rw [taintAbsIds_abs] at hC; rcases List.mem_map.mp hC with ⟨C₀, hC₀, rfl⟩
        simpa [taintAbsOf_containsLoanMut] using
          hnoCancelLoan ℓ τ R ⟨C₀, hC₀, by simpa using hmem⟩ (by simpa using hl))
  | @mergeParentChildWaits Ω_l A₀ A₁ A' k_r hA₀ hA₁ hne hchild huniqW hnoPending₀ hnoPending₁
      hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut hnoUncancMut hnoUncancProj hdisjProjBorrows
      huniqProjCancel hnoOtherWaiter₁ hdisjWaits hnoReach₁₀ hnoCancelBorrow hnoCancelLoan hids =>
    have hAres : taintAbsOf ids b { A' with edgeOutTys := A₀.edgeOutTys } =
        { taintAbsOf ids b A' with edgeOutTys := (taintAbsOf ids b A₀).edgeOutTys } := by
      cases b with
      | false => rfl
      | true =>
        by_cases hc : A'.absId ∈ ids <;> by_cases h0 : A₀.absId ∈ ids <;>
          simp [taintAbsOf, taintAbsNoPureShr, hc, h0]
    have hA0w : { taintAbsOf ids b A₀ with
          waitsOn := (taintAbsOf ids b A₀).waitsOn.erase (taintAbsOf ids b A₁).absId } =
        taintAbsOf ids b { A₀ with waitsOn := A₀.waitsOn.erase A₁.absId } := by
      cases b with
      | false => rfl
      | true =>
        by_cases hc : A₀.absId ∈ ids <;> by_cases h1 : A₁.absId ∈ ids <;>
          simp [taintAbsOf, taintAbsNoPureShr, hc, h1]
    rw [← taintAbsIds_synthesizeMergeParentChildITree ids b Ω_l A₀ A₁ { A' with edgeOutTys := A₀.edgeOutTys } k_r,
      hAres, taintAbsIds_pushAbs_taintAbsOf, hAres, taintAbsIds_rewriteWaitsOnAll,
      taintAbsIds_rewriteWaitsOnAll, taintAbsIds_removeAbs, taintAbsIds_removeAbs]
    simpa only [taintAbsOf_absId] using StateRelITree.mergeParentChildWaits
      (Ω_l := taintAbsIds ids b Ω_l) (A₀ := taintAbsOf ids b A₀) (A₁ := taintAbsOf ids b A₁)
      (A' := taintAbsOf ids b A')
      (by simp [taintAbsOf_absId, taintAbsIds_findAbs?, hA₀])
      (by simp [taintAbsOf_absId, taintAbsIds_findAbs?, hA₁])
      (by simpa [taintAbsOf_absId] using hne)
      (by simpa [taintAbsOf_absId, taintAbsOf_waitsOn] using hchild)
      (by simpa [taintAbsOf_waitsOn] using huniqW)
      (by simpa [taintAbsOf_projs] using hnoPending₀)
      (by simpa [taintAbsOf_projs] using hnoPending₁)
      (by rw [hA0w]; exact taintAbsOf_mergeAbs ids b hmerge (by simpa using hids))
      (by simpa [taintAbsIds_uniqueAbsAt, taintAbsOf_absId] using huniq₀)
      (by simpa [taintAbsIds_uniqueAbsAt, taintAbsOf_absId] using huniq₁)
      (by simpa only [taintAbsOf_absId, ← taintAbsIds_removeAbs, taintAbsIds_freshAbsId] using hfreshAbs)
      (fun ℓ h₁ h₂ => by
        simpa only [taintAbsOf_containsBorrowShrRes, ← taintAbsIds_removeAbs, taintAbsIds_containsLoanShr,
          taintAbsOf_absId] using hnoDupShr ℓ (by simpa using h₁) (by simpa using h₂))
      (fun ℓ h₁ h₂ => by
        simpa only [taintAbsOf_containsLoanMut, taintAbsOf_containsLoan, ← taintAbsIds_removeAbs,
          taintAbsIds_freshLoan, taintAbsOf_absId] using hnoDupMut ℓ (by simpa using h₁) (by simpa using h₂))
      (fun ℓ h₀ h₁ => by
        simpa [taintAbsOf_containsLoanMut] using hnoUncancMut ℓ (by simpa using h₀) (by simpa using h₁))
      (fun σ τ₀ τ₁ R₀ R₁ hp₀ hp₁ => by
        simpa [taintAbsOf_projs] using hnoUncancProj σ τ₀ τ₁ R₀ R₁ (by simpa using hp₀) (by simpa using hp₁))
      (by simpa [taintAbsOf_projBorrowsData] using hdisjProjBorrows)
      (by simpa [taintAbsOf_uniqProjCancel] using huniqProjCancel)
      (fun C hC hc₀ hc₁ => by
        rw [taintAbsIds_abs] at hC; rcases List.mem_map.mp hC with ⟨C₀, hC₀, rfl⟩
        simpa [taintAbsOf_absId, taintAbsOf_waitsOn] using
          hnoOtherWaiter₁ C₀ hC₀ (by simpa using hc₀) (by simpa using hc₁))
      (fun w hw hne' => by
        simpa [taintAbsOf_waitsOn, taintAbsOf_absId] using
          hdisjWaits w (by simpa using hw) (by simpa using hne'))
      (by simpa [taintAbsOf_absId, taintAbsIds_waitsReachable] using hnoReach₁₀)
      (fun ℓ τ R hex hval => by
        rcases hex with ⟨C, hC, hmem⟩
        rw [taintAbsIds_abs] at hC; rcases List.mem_map.mp hC with ⟨C₀, hC₀, rfl⟩
        simpa [taintAbsOf_vals] using
          hnoCancelBorrow ℓ τ R ⟨C₀, hC₀, by simpa using hmem⟩ (by simpa using hval))
      (fun ℓ τ R hex hl => by
        rcases hex with ⟨C, hC, hmem⟩
        rw [taintAbsIds_abs] at hC; rcases List.mem_map.mp hC with ⟨C₀, hC₀, rfl⟩
        simpa [taintAbsOf_containsLoanMut] using
          hnoCancelLoan ℓ τ R ⟨C₀, hC₀, by simpa using hmem⟩ (by simpa using hl))
  | @absTaintNoPureShr Ω_l A k_r hA hfalse huniq hnoPureWaiter hnotStatic =>
    cases b with
    | false => exact .absTaintNoPureShr hA hfalse huniq hnoPureWaiter hnotStatic
    | true =>
      by_cases hm : A.absId ∈ ids
      · cases hs : A.regions.contains staticRegion with
        | false =>
          rw [taintAbsIds_updateAbsNoPureShr_mem_true Ω_l hm Bool.true (fun B hB hid => by
            have hEq := eq_of_findAbs?_of_uniqueAbsAt hA huniq hB hid
            subst hEq; exact hs)]
          exact .refl _ _
        | true =>
          have hupdEq : taintAbsIds ids true (Ω_l.updateAbsNoPureShr A.absId Bool.true) =
              (taintAbsIds ids true Ω_l).updateAbsNoPureShr A.absId Bool.true := by
            have huniq' := huniq
            rcases Ω_l with ⟨env, abs⟩
            dsimp only [taintAbsIds_true, State.updateAbsNoPureShr]
            simp only [State.mk.injEq, true_and, List.map_map, Function.comp_def]
            apply List.map_congr_left; intro B hB
            by_cases heq : B.absId = A.absId
            · have hEq := eq_of_findAbs?_of_uniqueAbsAt hA huniq' hB heq
              subst hEq
              have hs_mem : staticRegion ∈ B.regions := List.contains_iff_mem.mp hs
              simp [taintAbsOf, taintAbsNoPureShr, hm, hs_mem]
            · simp [heq]
          rw [hupdEq]
          refine .absTaintNoPureShr (A := A)
            (by simp [taintAbsIds_findAbs?, hA, taintAbsOf, taintAbsNoPureShr_of_containsStatic true hs])
            hfalse (by simpa [taintAbsIds_uniqueAbsAt] using huniq) (fun C hC hmem => ?_) hnotStatic
          rw [taintAbsIds_abs] at hC; rcases List.mem_map.mp hC with ⟨C₀, hC₀, rfl⟩
          simp only [taintAbsOf_waitsOn] at hmem
          simp [taintAbsOf_noPureShr, hnoPureWaiter C₀ hC₀ hmem]
      · rw [taintAbsIds_updateAbsNoPureShr_not_mem ids Bool.true Ω_l hm Bool.true]
        refine .absTaintNoPureShr (A := A)
          (by simp [taintAbsIds_findAbs?, hA, taintAbsOf_not_mem true hm]) hfalse
          (by simpa [taintAbsIds_uniqueAbsAt] using huniq) (fun C hC hmem => ?_) hnotStatic
        rw [taintAbsIds_abs] at hC; rcases List.mem_map.mp hC with ⟨C₀, hC₀, rfl⟩
        simp only [taintAbsOf_waitsOn] at hmem
        simp [taintAbsOf_noPureShr, hnoPureWaiter C₀ hC₀ hmem]
  | @clearAbs Ω_l A k_r hA hempty hwaits hnoWaiter huniq =>
    rw [taintAbsIds_removeAbs]
    simpa only [taintAbsOf_absId] using StateRelITree.clearAbs
      (Ω_l := taintAbsIds ids b Ω_l) (A := taintAbsOf ids b A)
      (by simp [taintAbsOf_absId, taintAbsIds_findAbs?, hA])
      (by simpa [taintAbsOf_vals, taintAbsOf_projs] using hempty)
      (by simpa [taintAbsOf_waitsOn] using hwaits)
      (fun C hC => by
        rw [taintAbsIds_abs] at hC; rcases List.mem_map.mp hC with ⟨C₀, hC₀, rfl⟩
        simpa [taintAbsOf_waitsOn, taintAbsOf_absId] using hnoWaiter C₀ hC₀)
      (by simpa [taintAbsIds_uniqueAbsAt, taintAbsOf_absId] using huniq)
  | @freshMutLoan Ω_l Ω₁ h_hole v ℓ τ u k_r f_v
      hlook hfreshLoan hupd hfreshAnon he hsize hnotInShr hnotInAbs hty hhasAddr =>
    have hupd' : (taintAbsIds ids b Ω_l).update h_hole (.loanMut ℓ τ) = some (taintAbsIds ids b Ω₁) := by
      simp [taintAbsIds_update, hupd]
    rw [taintAbsIds_set]
    cases h_hole with
    | id _ =>
      exact .freshMutLoan (k_r := k_r) (by simpa [taintAbsIds_lookup] using hlook)
        ((taintAbsIds_freshLoan ids b Ω_l ℓ).mpr hfreshLoan) hupd'
        (by simpa [taintAbsIds_apply] using hfreshAnon)
        (taintAbsIds_holeOrValITree ids b he) hsize hnotInShr hnotInAbs hty hhasAddr
    | abs _ _ =>
      exact .freshMutLoan (k_r := k_r) (by simpa [taintAbsIds_lookup] using hlook)
        ((taintAbsIds_freshLoan ids b Ω_l ℓ).mpr hfreshLoan) hupd'
        (by simpa [taintAbsIds_apply] using hfreshAnon)
        (taintAbsIds_holeOrValITree ids b he) hsize hnotInShr hnotInAbs hty hhasAddr
    | step _ _ =>
      exact .freshMutLoan (k_r := k_r) (by simpa [taintAbsIds_lookup] using hlook)
        ((taintAbsIds_freshLoan ids b Ω_l ℓ).mpr hfreshLoan) hupd'
        (by simpa [taintAbsIds_apply] using hfreshAnon)
        (taintAbsIds_holeOrValITree ids b he) hsize hnotInShr hnotInAbs hty hhasAddr
  | @freshSharedLoan Ω_l Ω_r h_hole v ℓ k_r
      hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan hnotInShr hnotInAbs hhasAddr =>
    have hupd' : (taintAbsIds ids b Ω_l).update h_hole (.loanShr ℓ v) = some (taintAbsIds ids b Ω_r) := by
      simp [taintAbsIds_update, hupd]
    exact .freshSharedLoan (by simpa [taintAbsIds_lookup] using hlook)
      ((taintAbsIds_freshLoan ids b Ω_l ℓ).mpr hfreshLoan) hupd'
      hnotLoanShr (by simpa [taintAbsIds_uniqueAbsIn] using huniq) hnotStepShr hcan hnotInShr hnotInAbs hhasAddr
  | @reborrowMutBorrow Ω_l Ω₁ h_hole ℓ₀ ℓ₁ v τ u k_r f_v
      hlook hfreshLoan hupd hfreshAnon he hsize huniq hty hnotInShr hnotInAbs =>
    have hupd' : (taintAbsIds ids b Ω_l).update h_hole (.borrowMut ℓ₁ v) = some (taintAbsIds ids b Ω₁) := by
      simp [taintAbsIds_update, hupd]
    rw [taintAbsIds_set]
    exact .reborrowMutBorrow (by simpa [taintAbsIds_lookup] using hlook)
      ((taintAbsIds_freshLoan ids b Ω_l ℓ₁).mpr hfreshLoan) hupd'
      (by simpa [taintAbsIds_apply] using hfreshAnon)
      (taintAbsIds_holeOrValITree ids b he) hsize
      (by simpa [taintAbsIds_uniqueAbsIn] using huniq) hty hnotInShr hnotInAbs
  | @freshSharedBorrow Ω_l h_hole ℓ v u τ k_r f_v hlook hfreshAnon he hty =>
    rw [taintAbsIds_set]
    exact .freshSharedBorrow (by simpa [taintAbsIds_lookup] using hlook)
      (by simpa [taintAbsIds_apply] using hfreshAnon)
      (taintAbsIds_holeOrValITree ids b he) hty
  | @reborrowSharedLoan Ω_l Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions
      k_r f_v hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew he hnoMut hnodupInner
      huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits hnoStaticReg hnin =>
    have hupd' : (taintAbsIds ids b Ω_l).update h_loan (.loanShr ℓ₁ v_fresh) =
        some (taintAbsIds ids b Ω₁) := by simp [taintAbsIds_update, hupd]
    have hpush : taintAbsIds ids b
          (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) =
        (taintAbsIds ids b Ω₃).pushAbs
          { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] } := by
      cases b with | false => rfl | true => exact taintAbsIds_pushAbs ids true Ω₃ (hnin rfl)
    rw [hpush]
    exact .reborrowSharedLoan (by simpa [taintAbsIds_lookup] using hlook)
      (taintAbsIds_sharedReborrowVal ids b hpart)
      ((taintAbsIds_freshLoan ids b Ω_l ℓ₁).mpr hfreshLoan)
      ((taintAbsIds_freshAbsId ids b Ω_l absId).mpr hfreshAbs)
      hupd' (by simpa [taintAbsIds_containsLoanShr] using hnoLoanShr)
      (taintAbsIds_rewriteBorrowShrRes ids b hrew) (taintAbsIds_holeOrValITree ids b he)
      (by rcases hnoMut with rfl | h_m
          · exact Or.inl rfl
          · exact Or.inr fun hnb => (taintAbsIds_freshLoan ids b Ω₂ ℓ₀).mpr
              (h_m (fun hb => hnb ((taintAbsIds_containsBorrowShrRes ids b Ω₂ ℓ₀).mpr hb))))
      hnodupInner
      (fun Ω_c hupd_c ℓ' hmem => by
        rw [taintAbsIds_update] at hupd_c
        obtain ⟨Ω_c₀, hupd_c₀, rfl⟩ := Option.map_eq_some_iff.mp hupd_c
        simpa [taintAbsIds_containsLoanShr, taintAbsIds_containsLoanMut, taintAbsIds_containsBorrowMut] using
          huniqInner Ω_c₀ hupd_c₀ ℓ' hmem)
      (by simpa [taintAbsIds_uniqueAbsIn] using huniq)
      (fun p hp => (taintAbsIds_freshLoan ids b Ω_l p.2).mpr (hfreshSplits p hp))
      hneSplits hnodupSplits (taintAbsIds_rewriteBorrowShrList ids b hrewSplits) hnoStaticReg
  | @absEndSharedLoan Ω_l Ω_r h_hole ℓ v k_r hinAbs hlook hnoBor hupd hfreshLoan huniq hnoTopBsr hnotStatic =>
    have hupd' : (taintAbsIds ids b Ω_l).update h_hole v = some (taintAbsIds ids b Ω_r) := by
      simp [taintAbsIds_update, hupd]
    exact .absEndSharedLoan hinAbs (by simpa [taintAbsIds_lookup] using hlook)
      (by simpa [taintAbsIds_containsBorrowShrRes] using hnoBor) hupd'
      ((taintAbsIds_freshLoan ids b Ω_r ℓ).mpr hfreshLoan)
      (by simpa [taintAbsIds_uniqueAbsIn] using huniq) hnoTopBsr
      (by simpa [taintAbsIds_insideStaticAbs] using hnotStatic)
  | @absEndSharedLoanDrop Ω_l A ℓ v pre suf k_r hA hvals hnoBor hdrop hfreshLoan huniq hborHasLoan =>
    rw [taintAbsIds_updateAbsVals]
    simpa only [taintAbsOf_absId] using StateRelITree.absEndSharedLoanDrop
      (Ω_l := taintAbsIds ids b Ω_l) (A := taintAbsOf ids b A)
      (by simp [taintAbsOf_absId, taintAbsIds_findAbs?, hA])
      (by simpa [taintAbsOf_vals] using hvals)
      (by simpa [taintAbsIds_containsBorrowShrRes] using hnoBor) hdrop
      (by simpa only [taintAbsOf_absId, ← taintAbsIds_updateAbsVals, taintAbsIds_freshLoan] using hfreshLoan)
      (by simpa [taintAbsIds_uniqueAbsAt, taintAbsOf_absId] using huniq)
      (fun ℓ' hmem => (taintAbsIds_containsLoanShr ids b Ω_l ℓ').mpr (hborHasLoan ℓ' hmem))
  | @absEndDupSharedBorrow Ω_l A ℓ τ₁ τ₂ pre suf k_r hA hvals hloan huniq =>
    rw [taintAbsIds_updateAbsVals]
    simpa only [taintAbsOf_absId] using StateRelITree.absEndDupSharedBorrow
      (Ω_l := taintAbsIds ids b Ω_l) (A := taintAbsOf ids b A)
      (by simp [taintAbsOf_absId, taintAbsIds_findAbs?, hA])
      (by simpa [taintAbsOf_vals] using hvals)
      (by simpa [taintAbsIds_lookup] using hloan)
      (by simpa [taintAbsIds_uniqueAbsAt, taintAbsOf_absId] using huniq)
  | @reborrowSharedBorrow Ω_l Ω₁ Ω₂ Ω_r h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions
      k_r f_v hloan hpart hfreshLoan hfreshAbs hupd hrew he hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits hnoStaticReg hnin =>
    have hupd' : (taintAbsIds ids b Ω_l).update h_loan (.loanShr ℓ₀ v_keep) =
        some (taintAbsIds ids b Ω₁) := by simp [taintAbsIds_update, hupd]
    have hpush : taintAbsIds ids b
          (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }) =
        (taintAbsIds ids b Ω_r).pushAbs
          { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] } := by
      cases b with | false => rfl | true => exact taintAbsIds_pushAbs ids true Ω_r (hnin rfl)
    rw [hpush]
    exact .reborrowSharedBorrow (by simpa [taintAbsIds_lookup] using hloan)
      (taintAbsIds_sharedReborrowVal ids b hpart)
      ((taintAbsIds_freshLoan ids b Ω_l ℓ₁).mpr hfreshLoan)
      ((taintAbsIds_freshAbsId ids b Ω_l absId).mpr hfreshAbs)
      hupd' (taintAbsIds_rewriteBorrowShr ids b hrew) (taintAbsIds_holeOrValITree ids b he)
      hnodupInner
      (fun Ω_c hupd_c ℓ' hmem => by
        rw [taintAbsIds_update] at hupd_c
        obtain ⟨Ω_c₀, hupd_c₀, rfl⟩ := Option.map_eq_some_iff.mp hupd_c
        simpa [taintAbsIds_containsLoanShr, taintAbsIds_containsLoanMut, taintAbsIds_containsBorrowMut] using
          huniqInner Ω_c₀ hupd_c₀ ℓ' hmem)
      (by simpa [taintAbsIds_uniqueAbsIn] using huniq)
      (fun p hp => (taintAbsIds_freshLoan ids b Ω_l p.2).mpr (hfreshSplits p hp))
      hneSplits hnodupSplits (taintAbsIds_rewriteBorrowShrList ids b hrewSplits) hnoStaticReg
  | @absClearValue Ω_l A v pre suf k_r hA hplain hvals huniq =>
    rw [taintAbsIds_updateAbsVals]
    simpa only [taintAbsOf_absId] using StateRelITree.absClearValue
      (Ω_l := taintAbsIds ids b Ω_l) (A := taintAbsOf ids b A)
      (by simp [taintAbsOf_absId, taintAbsIds_findAbs?, hA]) hplain
      (by simpa [taintAbsOf_vals] using hvals)
      (by simpa [taintAbsIds_uniqueAbsAt, taintAbsOf_absId] using huniq)
  | @absClearSymB Ω_l A σ τ pre suf k_r hA hvals huniq =>
    rw [taintAbsIds_updateAbsVals]
    simpa only [taintAbsOf_absId] using StateRelITree.absClearSymB
      (Ω_l := taintAbsIds ids b Ω_l) (A := taintAbsOf ids b A)
      (by simp [taintAbsOf_absId, taintAbsIds_findAbs?, hA])
      (by simpa [taintAbsOf_vals] using hvals)
      (by simpa [taintAbsIds_uniqueAbsAt, taintAbsOf_absId] using huniq)
  | @absDeconstructPair Ω_l A v₀ v₁ pre suf k_r hA hvals hplain₀ hplain₁ huniq =>
    rw [taintAbsIds_updateAbsVals]
    simpa only [taintAbsOf_absId] using StateRelITree.absDeconstructPair
      (Ω_l := taintAbsIds ids b Ω_l) (A := taintAbsOf ids b A)
      (by simp [taintAbsOf_absId, taintAbsIds_findAbs?, hA])
      (by simpa [taintAbsOf_vals] using hvals) hplain₀ hplain₁
      (by simpa [taintAbsIds_uniqueAbsAt, taintAbsOf_absId] using huniq)
  | @absDeconstructSum Ω_l A w v τ pre suf k_r hA hw hvals hplain huniq =>
    rw [taintAbsIds_updateAbsVals]
    simpa only [taintAbsOf_absId] using StateRelITree.absDeconstructSum
      (Ω_l := taintAbsIds ids b Ω_l) (A := taintAbsOf ids b A)
      (by simp [taintAbsOf_absId, taintAbsIds_findAbs?, hA]) hw
      (by simpa [taintAbsOf_vals] using hvals) hplain
      (by simpa [taintAbsIds_uniqueAbsAt, taintAbsOf_absId] using huniq)
  | @anonValue Ω_l u v k_r f_v hfreshAnon hclear he =>
    rw [taintAbsIds_set]
    exact .anonValue (by simpa [taintAbsIds_apply] using hfreshAnon) hclear
      (taintAbsIds_translateValITree ids b he)
  | @absPerm Ω_l A vals' k_r hA hperm huniq =>
    rw [taintAbsIds_updateAbsVals, ← taintAbsIds_synthesizeAbsPermITree ids b A vals' k_r]
    simpa only [taintAbsOf_absId] using StateRelITree.absPerm
      (Ω_l := taintAbsIds ids b Ω_l) (A := taintAbsOf ids b A)
      (by simp [taintAbsOf_absId, taintAbsIds_findAbs?, hA])
      (by simpa [taintAbsOf_vals] using hperm)
      (by simpa [taintAbsIds_uniqueAbsAt, taintAbsOf_absId] using huniq)
  | @absPermProjs Ω_l A projs' k_r hA hperm hpendNodup huniq =>
    rw [taintAbsIds_updateAbsProjs, ← taintAbsIds_synthesizeAbsPermProjsITree ids b A projs' k_r]
    simpa only [taintAbsOf_absId] using StateRelITree.absPermProjs
      (Ω_l := taintAbsIds ids b Ω_l) (A := taintAbsOf ids b A)
      (by simp [taintAbsOf_absId, taintAbsIds_findAbs?, hA])
      (by simpa [taintAbsOf_projs] using hperm)
      (by simpa [taintAbsOf_pendingProjLoansData, taintAbsOf_pendingProjBorrowsData] using hpendNodup)
      (by simpa [taintAbsIds_uniqueAbsAt, taintAbsOf_absId] using huniq)
  | @substLoan Ω_l ℓ_new ℓ_old k_r hfresh hvalid =>
    rw [taintAbsIds_substLoan]
    exact .substLoan ((taintAbsIds_freshLoan ids b Ω_l ℓ_new).mpr hfresh)
      ((taintAbsIds_validSubstLoan ids b Ω_l ℓ_old).mpr hvalid)
  | @botCongr Ω_l Ω_r h_hole τ₁ τ₂ k_r hlook hupd hty huniq hnotInBor =>
    have hupd' : (taintAbsIds ids b Ω_l).update h_hole (.bot τ₂) = some (taintAbsIds ids b Ω_r) := by
      simp [taintAbsIds_update, hupd]
    exact .botCongr (by simpa [taintAbsIds_lookup] using hlook) hupd' hty
      (by simpa [taintAbsIds_uniqueAbsIn] using huniq) hnotInBor
  | @borrowCongr Ω_l Ω_r h_hole ℓ τ₁ τ₂ v₁ v₂ k_r hv hlook hupd hty huniq hnotInBor =>
    have hupd' : (taintAbsIds ids b Ω_l).update h_hole v₂ = some (taintAbsIds ids b Ω_r) := by
      simp [taintAbsIds_update, hupd]
    exact .borrowCongr hv (by simpa [taintAbsIds_lookup] using hlook) hupd' hty
      (by simpa [taintAbsIds_uniqueAbsIn] using huniq) hnotInBor
  | @toSymbolicWithBorrows Ω_l Ω_mid h_hole v σ τ absId regions As k_r f_v
      hlook hmove hmutPlain hflat hhb hnotInBor hnotInAbs hfreshSym hfreshAbs hupd htoAbs
      he hsize hty huniq hnoRefInRef hnoSymB haddr hnr hnoStaticReg hnoStaticTy hnin =>
    have hupd' : (taintAbsIds ids b Ω_l).update h_hole (.symB σ τ) = some (taintAbsIds ids b Ω_mid) := by
      simp [taintAbsIds_update, hupd]
    have hpush : taintAbsIds ids b (Ω_mid.pushAbs
          { absId := absId, regions := regions, vals := As.flatMap RegionAbs.vals,
            projs := As.flatMap RegionAbs.projs ++ τ.distinctRegions.map (fun r => .projLoans σ τ [r]) }) =
        (taintAbsIds ids b Ω_mid).pushAbs
          { absId := absId, regions := regions, vals := As.flatMap RegionAbs.vals,
            projs := As.flatMap RegionAbs.projs ++ τ.distinctRegions.map (fun r => .projLoans σ τ [r]) } := by
      cases b with | false => rfl | true => exact taintAbsIds_pushAbs ids true Ω_mid (hnin rfl)
    rw [hpush]
    exact .toSymbolicWithBorrows (by simpa [taintAbsIds_lookup] using hlook) hmove hmutPlain hflat hhb
      hnotInBor hnotInAbs ((taintAbsIds_freshSym ids b Ω_l σ).mpr hfreshSym)
      ((taintAbsIds_freshAbsId ids b Ω_l absId).mpr hfreshAbs) hupd' htoAbs
      (taintAbsIds_holeOrValITree ids b he) hsize hty
      (by simpa [taintAbsIds_uniqueAbsIn] using huniq) hnoRefInRef hnoSymB haddr hnr hnoStaticReg hnoStaticTy
  | @substSymB Ω_l σ_new σ_old k_r hbound hfresh hvals =>
    rw [taintAbsIds_substSymB]
    exact .substSymB (by simpa [taintAbsIds_containsSym] using hbound)
      ((taintAbsIds_freshSym ids b Ω_l σ_new).mpr hfresh)
      (by simpa [taintAbsIds_hasValsSym] using hvals)
  | @joinNestedMutBor Ω_l Ω_mid h_hole ℓ₀ ℓ_pp v₀ σ_pp τ_in id_outer id_pipe id_main regions_outer As
      k_r f_v hlook hbor hflat hnotInBor hnotInAbs hmutPlain hfreshLoan hfreshSym hupd htoAbs he
      hfreshOuter hfreshPipe hfreshMain hne_op hne_om hne_pm hsize hty huniq hnoRefInRef hnoSymB
      haddr hnr hmove hnoStaticReg hnoStaticTy hnin =>
    have hupd' : (taintAbsIds ids b Ω_l).update h_hole (.borrowMut ℓ_pp (.symB σ_pp τ_in)) =
        some (taintAbsIds ids b Ω_mid) := by simp [taintAbsIds_update, hupd]
    have hpush : ∀ Ω A (hn : b = true → A.absId ∉ ids),
        taintAbsIds ids b (Ω.pushAbs A) = (taintAbsIds ids b Ω).pushAbs A := fun Ω A hn => by
      cases b with | false => rfl | true => exact taintAbsIds_pushAbs ids true Ω (hn rfl)
    rw [hpush _ _ (fun hb => (hnin hb).2.2), hpush _ _ (fun hb => (hnin hb).2.1),
      hpush _ _ (fun hb => (hnin hb).1)]
    exact .joinNestedMutBor (by simpa [taintAbsIds_lookup] using hlook) hbor hflat hnotInBor hnotInAbs
      hmutPlain ((taintAbsIds_freshLoan ids b Ω_l ℓ_pp).mpr hfreshLoan)
      ((taintAbsIds_freshSym ids b Ω_l σ_pp).mpr hfreshSym) hupd' htoAbs
      (taintAbsIds_holeOrValITree ids b he)
      ((taintAbsIds_freshAbsId ids b Ω_mid id_outer).mpr hfreshOuter)
      ((taintAbsIds_freshAbsId ids b Ω_mid id_pipe).mpr hfreshPipe)
      ((taintAbsIds_freshAbsId ids b Ω_mid id_main).mpr hfreshMain)
      hne_op hne_om hne_pm hsize hty (by simpa [taintAbsIds_uniqueAbsIn] using huniq)
      hnoRefInRef hnoSymB haddr hnr hmove hnoStaticReg hnoStaticTy
  | @splitProjLoans Ω_l A σ τ τ₁ τ₂ Rs R₁ R₂ pre suf k_r
      hA huniq hprojs hsplit hnr hflat hnotValSym hne₁ hne₂ hndR hfreshGlobal =>
    rw [taintAbsIds_updateAbsProjs,
      ← taintAbsIds_synthesizeSplitProjLoansITree ids b A σ τ₁ R₁ τ₂ R₂ τ Rs pre suf k_r]
    simpa only [taintAbsOf_absId] using StateRelITree.splitProjLoans
      (Ω_l := taintAbsIds ids b Ω_l) (A := taintAbsOf ids b A)
      (by simp [taintAbsOf_absId, taintAbsIds_findAbs?, hA])
      (by simpa [taintAbsIds_uniqueAbsAt, taintAbsOf_absId] using huniq)
      (by simpa [taintAbsOf_projs] using hprojs) hsplit hnr hflat
      (by simpa [taintAbsIds_containsSymBInVals] using hnotValSym) hne₁ hne₂ hndR
      (fun r hr B hB p hp hpL hs => by
        rw [taintAbsIds_abs] at hB; rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
        simp only [taintAbsOf_absId, taintAbsOf_projs] at hp
        exact hfreshGlobal r hr B₀ hB₀ p hp hpL hs)
  | @splitProjBorrows Ω_l A σ τ τ₁ τ₂ Rs R₁ R₂ pre suf k_r
      hA huniq hprojs hsplit hnr hflat hne₁ hne₂ hneR hlocalFresh =>
    rw [taintAbsIds_updateAbsProjs,
      ← taintAbsIds_synthesizeSplitProjBorrowsITree ids b A σ τ₁ R₁ τ₂ R₂ τ Rs pre suf k_r]
    simpa only [taintAbsOf_absId] using StateRelITree.splitProjBorrows
      (Ω_l := taintAbsIds ids b Ω_l) (A := taintAbsOf ids b A)
      (by simp [taintAbsOf_absId, taintAbsIds_findAbs?, hA])
      (by simpa [taintAbsIds_uniqueAbsAt, taintAbsOf_absId] using huniq)
      (by simpa [taintAbsOf_projs] using hprojs) hsplit hnr hflat hne₁ hne₂ hneR hlocalFresh
  | @dropStaticMut Ω_l Ω_r h_bor ℓ v_plain A τ k_r
      hlook hnotInBor hnotInAbs hplain hA hstatic hloan hnoBor hnr hupd =>
    exact .dropStaticMut (A := taintAbsOf ids b A)
      (by simpa [taintAbsIds_lookup] using hlook) hnotInBor hnotInAbs hplain
      (by rw [taintAbsIds_abs]; exact List.mem_map_of_mem hA)
      (by simpa using hstatic) (by simpa using hloan) hnoBor hnr
      (by simp [taintAbsIds_update, hupd])
  | @dropStaticLoanMut Ω_l A ℓ τ pre suf k_r hA hstatic hvals hnoBor hfreshLoan huniq =>
    rw [taintAbsIds_updateAbsVals]
    simpa only [taintAbsOf_absId] using StateRelITree.dropStaticLoanMut
      (Ω_l := taintAbsIds ids b Ω_l) (A := taintAbsOf ids b A)
      (by simp [taintAbsOf_absId, taintAbsIds_findAbs?, hA])
      (by simpa using hstatic) (by simpa using hvals)
      (by simpa [taintAbsIds_containsBorrowMut] using hnoBor)
      (by simpa only [taintAbsOf_absId, ← taintAbsIds_updateAbsVals, taintAbsIds_freshLoan] using hfreshLoan)
      (by simpa [taintAbsIds_uniqueAbsAt, taintAbsOf_absId] using huniq)
  | @dropStaticShr Ω_l Ω_r h_hole ℓ_s τ A k_r
      hlook hnotInBor hnotInAbs hA hstatic hloan hupd =>
    exact .dropStaticShr (A := taintAbsOf ids b A)
      (by simpa [taintAbsIds_lookup] using hlook) hnotInBor hnotInAbs
      (by rw [taintAbsIds_abs]; exact List.mem_map_of_mem hA)
      (by simpa using hstatic) (by simpa [RegionAbs.containsLoanShr] using hloan)
      (by simp [taintAbsIds_update, hupd])
  | @introEmptyAbs Ω_l absId regions k_r hfresh hstaticReg hnin =>
    have hpush : taintAbsIds ids b
          (Ω_l.pushAbs { absId := absId, regions := regions, vals := [] }) =
        (taintAbsIds ids b Ω_l).pushAbs
          { absId := absId, regions := regions, vals := [] } := by
      cases b with
      | false => rfl
      | true =>
        cases hs : regions.contains staticRegion with
        | false => exact taintAbsIds_pushAbs ids true Ω_l (hnin rfl hs)
        | true =>
          rw [taintAbsIds_pushAbs_taintAbsOf]
          congr 1
          dsimp only [taintAbsOf]
          split
          · exact taintAbsNoPureShr_of_containsStatic true hs
          · rfl
    rw [hpush]
    exact .introEmptyAbs ((taintAbsIds_freshAbsId ids b Ω_l absId).mpr hfresh) hstaticReg
  | @congr Ω_l Ω_r k_r k_l k_l' _ heq _ ih => exact .congr ih heq

/-- Map `taintAbsIds ids b` over outcome states. -/
def taintOutcomes (ids : List AbsId) (b : Bool) (S : List (Outcome × State)) : List (Outcome × State) :=
  S.map fun p => (p.1, taintAbsIds ids b p.2)

@[simp] theorem taintOutcomes_false (ids : List AbsId) (S : List (Outcome × State)) :
    taintOutcomes ids false S = S := by
  simp [taintOutcomes]

@[simp] theorem taintOutcomes_length (ids : List AbsId) (b : Bool) (S : List (Outcome × State)) :
    (taintOutcomes ids b S).length = S.length := by
  simp [taintOutcomes]

@[simp] theorem taintOutcomes_append (ids : List AbsId) (b : Bool)
    (S₀ S₁ : List (Outcome × State)) :
    taintOutcomes ids b (S₀ ++ S₁) = taintOutcomes ids b S₀ ++ taintOutcomes ids b S₁ := by
  simp [taintOutcomes]

@[simp] theorem taintOutcomes_cons (ids : List AbsId) (b : Bool) (r : Outcome) (Ω : State)
    (rest : List (Outcome × State)) :
    taintOutcomes ids b ((r, Ω) :: rest) = (r, taintAbsIds ids b Ω) :: taintOutcomes ids b rest := rfl

@[simp] theorem taintOutcomes_nil (ids : List AbsId) (b : Bool) :
    taintOutcomes ids b [] = [] := rfl

@[simp] theorem taintOutcomes_getElem (ids : List AbsId) (b : Bool) (S : List (Outcome × State))
    (i : Nat) (hi : i < (taintOutcomes ids b S).length) :
    (taintOutcomes ids b S)[i]'hi =
      ((S[i]'(by simpa using hi)).1, taintAbsIds ids b (S[i]'(by simpa using hi)).2) := by
  simp [taintOutcomes]

theorem taintOutcomes_mem_iff (ids : List AbsId) (b : Bool) {S : List (Outcome × State)}
    {r : Outcome} {Ω : State} :
    (r, Ω) ∈ taintOutcomes ids b S ↔ ∃ Ω₀, (r, Ω₀) ∈ S ∧ taintAbsIds ids b Ω₀ = Ω := by
  simp only [taintOutcomes, List.mem_map, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨r₀, Ω₀, hmem, rfl, rfl⟩; exact ⟨Ω₀, hmem, rfl⟩
  · rintro ⟨Ω₀, hmem, rfl⟩; exact ⟨r, Ω₀, hmem, rfl, rfl⟩

mutual

/-- Side-conditions ensuring `taintAbsIds ids b` preserves a `SymEvalStmtITree` derivation. -/
inductive SymEvalStmtTaintOk (ids : List AbsId) (b : Bool) {E : Effect} {prog : Prog} {fnEnv : FnEnv E} :
    ∀ {R : Type} {Ω : State} {s : Stmt} {S : List (Outcome × State)}
      {K : List (ContITree E R)} {k : ContITree E R},
      SymEvalStmtITree prog fnEnv Ω s S K k → Prop where
  | reorg {R Ω₀ Ω₁ s S K} {k₀ k₁ : ContITree E R}
      {hreorg : ReorgITree Ω₀ Ω₁ k₁ k₀} {heval : SymEvalStmtITree prog fnEnv Ω₁ s S K k₁} :
      SymEvalStmtTaintOk ids b heval →
      SymEvalStmtTaintOk ids b (.reorg hreorg heval)
  | skip {R} (Ω : State) (k : ContITree E R) :
      SymEvalStmtTaintOk ids b (.skip (prog := prog) (fnEnv := fnEnv) Ω k)
  | seq {R Ω s₀ s₁ S₀ S K₀ K} {k₀ : ContITree E R}
      {heval₀ : SymEvalStmtITree prog fnEnv Ω s₀ S₀ K₀ k₀}
      {hcont : SymEvalContITree prog fnEnv S₀ s₁ S K K₀} :
      SymEvalStmtTaintOk ids b heval₀ → SymEvalContTaintOk ids b hcont →
      SymEvalStmtTaintOk ids b (.seq heval₀ hcont)
  | ifTrue {R Ω Ω' op} {s₀ s₁ : Stmt} {S K} {k : ContITree E R}
      {hcond : EvalOp .llbcSharp Ω op .true Ω'} {heval : SymEvalStmtITree prog fnEnv Ω' s₀ S K k}
      {htys : Ω.envTypesPreserved Ω' = Bool.true} :
      SymEvalStmtTaintOk ids b heval →
      SymEvalStmtTaintOk ids b (.ifTrue hcond heval htys)
  | ifFalse {R Ω Ω' op} {s₀ s₁ : Stmt} {S K} {k : ContITree E R}
      {hcond : EvalOp .llbcSharp Ω op .false Ω'} {heval : SymEvalStmtITree prog fnEnv Ω' s₁ S K k}
      {htys : Ω.envTypesPreserved Ω' = Bool.true} :
      SymEvalStmtTaintOk ids b heval →
      SymEvalStmtTaintOk ids b (.ifFalse hcond heval htys)
  | ifSymbolic {R Ω Ω' op v σ s₀ s₁ S₀ S₁ K₀ K₁} {k₀ k₁ : ContITree E R}
      {hcond : EvalOp .llbcSharp Ω op v Ω'} {hsym : v.stripLoans = .sym σ .bool}
      {heval₀ : SymEvalStmtITree prog fnEnv (Ω'.substSym σ .true) s₀ S₀ K₀ k₀}
      {heval₁ : SymEvalStmtITree prog fnEnv (Ω'.substSym σ .false) s₁ S₁ K₁ k₁}
      {htys : Ω.envTypesPreserved Ω' = Bool.true} :
      SymEvalStmtTaintOk ids b heval₀ → SymEvalStmtTaintOk ids b heval₁ →
      SymEvalStmtTaintOk ids b (.ifSymbolic hcond hsym heval₀ heval₁ htys)
  | matchSum {R Ω p s₀ s₁ s v S K} {k : ContITree E R}
      {hread : ReadPlace Ω .imm p v} {hbranch : MatchBranch v s₀ s₁ s}
      {heval : SymEvalStmtITree prog fnEnv Ω s S K k} :
      SymEvalStmtTaintOk ids b heval →
      SymEvalStmtTaintOk ids b (.matchSum hread hbranch heval)
  | matchSymbolic {R Ω p v σ σ₀ σ₁ τ₀ τ₁ s₀ s₁ S₀ S₁ K₀ K₁} {k₀ k₁ : ContITree E R}
      {hread : ReadPlace Ω .imm p v} {hsym : v.stripLoans = .sym σ (.sum τ₀ τ₁)}
      {hfresh₀ : Ω.FreshSym σ₀} {hfresh₁ : Ω.FreshSym σ₁}
      {heval₀ : SymEvalStmtITree prog fnEnv (Ω.substSym σ (.left (.sym σ₀ τ₀) τ₁)) s₀ S₀ K₀ k₀}
      {heval₁ : SymEvalStmtITree prog fnEnv (Ω.substSym σ (.right (.sym σ₁ τ₁) τ₀)) s₁ S₁ K₁ k₁} :
      SymEvalStmtTaintOk ids b heval₀ → SymEvalStmtTaintOk ids b heval₁ →
      SymEvalStmtTaintOk ids b (.matchSymbolic hread hsym hfresh₀ hfresh₁ heval₀ heval₁)
  | output {R Ω p v v'} {k : ContITree E R}
      {hread : ReadPlace Ω .imm p v} {hcopy : CopyVal .llbcSharp Ω v v'} :
      SymEvalStmtTaintOk ids b (.output (prog := prog) (fnEnv := fnEnv) (k := k) hread hcopy)
  | assign {R Ω Ω' Ω'' p rv h v v_p u} {k : ContITree E R}
      {hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v htys_rv hty_v hty_p hty_bor} :
      SymEvalStmtTaintOk ids b (.assign (prog := prog) (fnEnv := fnEnv) (Ω := Ω) (Ω' := Ω') (Ω'' := Ω'')
        (p := p) (rv := rv) (h := h) (v := v) (v_p := v_p) (u := u) (k := k)
        hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v htys_rv hty_v hty_p hty_bor)
  | ret {R} (Ω : State) (k : ContITree E R) :
      SymEvalStmtTaintOk ids b (.ret (prog := prog) (fnEnv := fnEnv) Ω k)
  | panic {R} (Ω : State) (k : ContITree E R) :
      SymEvalStmtTaintOk ids b (.panic (prog := prog) (fnEnv := fnEnv) Ω k)
  | abort {R} (Ω : State) :
      SymEvalStmtTaintOk ids b (.abort (prog := prog) (fnEnv := fnEnv) (R := R) Ω)
  | brk {R} (Ω : State) (i : Nat) (k : ContITree E R) :
      SymEvalStmtTaintOk ids b (.brk (prog := prog) (fnEnv := fnEnv) Ω i k)
  | cont {R} (Ω : State) (i : Nat) (k : ContITree E R) :
      SymEvalStmtTaintOk ids b (.cont (prog := prog) (fnEnv := fnEnv) Ω i k)
  | loop {R Ω s S_body S K_body K} {k_body : ContITree E R}
      {hbody : SymEvalStmtITree prog fnEnv Ω s S_body K_body k_body}
      {hcont : SymEvalLoopContITree prog fnEnv S_body s S K K_body} :
      SymEvalStmtTaintOk ids b hbody → SymEvalLoopContTaintOk ids b hcont →
      SymEvalStmtTaintOk ids b (.loop hbody hcont)
  | callSymbolic {R Ω₀ Ω_n Ω_abs Ω' dest fnName args onUnwind fd argVals As v_out v_p h u} {k : ContITree E R}
      {hfd hargs hinst habs hres hlook hoverwrite hupd hfresh hsize_p hsize_v htys_args hret_regs
        hty_out hty_p hty_bor hchild_call hnoPureShr_call houtlives}
      (hnin : b = true → ∀ A ∈ As, A.absId ∉ ids) :
      SymEvalStmtTaintOk ids b (.callSymbolic (prog := prog) (fnEnv := fnEnv) (Ω₀ := Ω₀) (Ω_n := Ω_n)
        (Ω_abs := Ω_abs) (Ω' := Ω') (dest := dest) (fnName := fnName) (args := args) (onUnwind := onUnwind)
        (fd := fd) (argVals := argVals) (As := As) (v_out := v_out) (v_p := v_p) (h := h) (u := u) (k := k)
        hfd hargs hinst habs hres hlook hoverwrite hupd hfresh hsize_p hsize_v htys_args hret_regs
        hty_out hty_p hty_bor hchild_call hnoPureShr_call houtlives)
  | callSymbolicDag {R Ω₀ Ω_n Ω_abs Ω' dest fnName args onUnwind fd argVals As v_out v_p h u} {k : ContITree E R}
      {hfd hargs hinst habs hres hlook hoverwrite hupd hfresh hsize_p hsize_v htys_args hret_regs
        hty_out hty_p hty_bor hchild_call hedge_call hnoPureShr_call}
      (hnin : b = true → ∀ A ∈ As, A.absId ∉ ids) :
      SymEvalStmtTaintOk ids b (.callSymbolicDag (prog := prog) (fnEnv := fnEnv) (Ω₀ := Ω₀) (Ω_n := Ω_n)
        (Ω_abs := Ω_abs) (Ω' := Ω') (dest := dest) (fnName := fnName) (args := args) (onUnwind := onUnwind)
        (fd := fd) (argVals := argVals) (As := As) (v_out := v_out) (v_p := v_p) (h := h) (u := u) (k := k)
        hfd hargs hinst habs hres hlook hoverwrite hupd hfresh hsize_p hsize_v htys_args hret_regs
        hty_out hty_p hty_bor hchild_call hedge_call hnoPureShr_call)
  | callSymbolicWithPanic {R Ω₀ Ω_n Ω_abs Ω' dest fnName args onUnwind fd argVals As_ok As_panic
      v_out v_p h u S_unw} {K_unw : List (ContITree E R)} {k_ok k_unw : ContITree E R}
      {hfd hargs hinst habs hres hlook hoverwrite hupd hfresh hsize_p hsize_v htys_args hret_regs
        hty_out hty_p hty_bor hchild_call hnoPureShr_call houtlives
        hinst_panic hchild_panic hnoPureShr_panic}
      {hunw : SymEvalStmtITree prog fnEnv (Ω_n.pushAbsList As_panic) onUnwind S_unw K_unw k_unw}
      (hnin_ok : b = true → ∀ A ∈ As_ok, A.absId ∉ ids)
      (hnin_panic : b = true → ∀ A ∈ As_panic, A.absId ∉ ids)
      (hunwOk : SymEvalStmtTaintOk ids b hunw) :
      SymEvalStmtTaintOk ids b (.callSymbolicWithPanic (prog := prog) (fnEnv := fnEnv)
        (Ω₀ := Ω₀) (Ω_n := Ω_n) (Ω_abs := Ω_abs) (Ω' := Ω') (dest := dest) (fnName := fnName)
        (args := args) (onUnwind := onUnwind) (fd := fd) (argVals := argVals)
        (As_ok := As_ok) (As_panic := As_panic) (v_out := v_out) (v_p := v_p)
        (h := h) (u := u) (S_unw := S_unw) (K_unw := K_unw) (k_ok := k_ok) (k_unw := k_unw)
        hfd hargs hinst habs hres hlook hoverwrite hupd hfresh hsize_p hsize_v htys_args hret_regs
        hty_out hty_p hty_bor hchild_call hnoPureShr_call houtlives
        hinst_panic hchild_panic hnoPureShr_panic hunw)
  | callSymbolicDagWithPanic {R Ω₀ Ω_n Ω_abs Ω' dest fnName args onUnwind fd argVals As_ok As_panic
      v_out v_p h u S_unw} {K_unw : List (ContITree E R)} {k_ok k_unw : ContITree E R}
      {hfd hargs hinst habs hres hlook hoverwrite hupd hfresh hsize_p hsize_v htys_args hret_regs
        hty_out hty_p hty_bor hchild_call hedge_call hnoPureShr_call
        hinst_panic hchild_panic hedge_panic hnoPureShr_panic}
      {hunw : SymEvalStmtITree prog fnEnv (Ω_n.pushAbsList As_panic) onUnwind S_unw K_unw k_unw}
      (hnin_ok : b = true → ∀ A ∈ As_ok, A.absId ∉ ids)
      (hnin_panic : b = true → ∀ A ∈ As_panic, A.absId ∉ ids)
      (hunwOk : SymEvalStmtTaintOk ids b hunw) :
      SymEvalStmtTaintOk ids b (.callSymbolicDagWithPanic (prog := prog) (fnEnv := fnEnv)
        (Ω₀ := Ω₀) (Ω_n := Ω_n) (Ω_abs := Ω_abs) (Ω' := Ω') (dest := dest) (fnName := fnName)
        (args := args) (onUnwind := onUnwind) (fd := fd) (argVals := argVals)
        (As_ok := As_ok) (As_panic := As_panic) (v_out := v_out) (v_p := v_p)
        (h := h) (u := u) (S_unw := S_unw) (K_unw := K_unw) (k_ok := k_ok) (k_unw := k_unw)
        hfd hargs hinst habs hres hlook hoverwrite hupd hfresh hsize_p hsize_v htys_args hret_regs
        hty_out hty_p hty_bor hchild_call hedge_call hnoPureShr_call
        hinst_panic hchild_panic hedge_panic hnoPureShr_panic hunw)
  | expandSymSum {R} {Ω Ω_mid₀ Ω_mid₁ : State} {h : Hole} {σ σ₀ σ₁ τ₀ τ₁ s S₀ S₁ K₀ K₁} {k₀ k₁ : ContITree E R}
      {hlook hfresh₀ hfresh₁ hupd₀ hupd₁ huniq}
      {heval₀ : SymEvalStmtITree prog fnEnv (Ω_mid₀.expandSymSumLeftProjs σ σ₀ τ₀) s S₀ K₀ k₀}
      {heval₁ : SymEvalStmtITree prog fnEnv (Ω_mid₁.expandSymSumRightProjs σ σ₁ τ₁) s S₁ K₁ k₁} {habsShr} :
      SymEvalStmtTaintOk ids b heval₀ → SymEvalStmtTaintOk ids b heval₁ →
      SymEvalStmtTaintOk ids b (.expandSymSum hlook hfresh₀ hfresh₁ hupd₀ hupd₁ huniq heval₀ heval₁ habsShr)
  | join {R Ω s} {S₀ S : List (Outcome × State)} {K₀ K : List (ContITree E R)} {k : ContITree E R}
      {heval : SymEvalStmtITree prog fnEnv Ω s S₀ K₀ k}
      {hlen₀ : S₀.length = K₀.length} {hlen : S.length = K.length}
      {hjoin : ∀ (i : Nat) (hi : i < S₀.length), ∃ (j : Nat) (hj : j < S.length),
        (S₀[i]'hi).1 = (S[j]'hj).1 ∧ StateRelITree (S₀[i]'hi).2 (S[j]'hj).2 (K[j]'(by omega)) (K₀[i]'(by omega))}
      {hback : ∀ r Ω₁, (r, Ω₁) ∈ S → ∃ Ω₀', ∃ k₁ k₀ : ContITree E R, (r, Ω₀') ∈ S₀ ∧ StateRelITree Ω₀' Ω₁ k₁ k₀}
      (hok : SymEvalStmtTaintOk ids b heval)
      (hjoinOk : ∀ (i : Nat) (hi : i < S₀.length), ∃ (j : Nat) (hj : j < S.length),
        (S₀[i]'hi).1 = (S[j]'hj).1 ∧
        ∃ hrel : StateRelITree (S₀[i]'hi).2 (S[j]'hj).2 (K[j]'(by omega)) (K₀[i]'(by omega)),
          StateRelTaintOk ids b hrel)
      (hbackOk : ∀ r Ω₁, (r, Ω₁) ∈ S → ∃ Ω₀', ∃ k₁ k₀ : ContITree E R,
        (r, Ω₀') ∈ S₀ ∧ ∃ hrel : StateRelITree Ω₀' Ω₁ k₁ k₀, StateRelTaintOk ids b hrel) :
      SymEvalStmtTaintOk ids b (.join heval hlen₀ hlen hjoin hback)
  | loopFixpoint {Ω₀ Ω_inv s} {S_body S_exit S : List (Outcome × State)}
      {K_body : List (ContITree E (SemEnv E ⊕ (Nat × SemEnv E)))} {R} {K_exit K : List (ContITree E R)}
      {k_body : ContITree E (SemEnv E ⊕ (Nat × SemEnv E))} {k_loop : ContITree E R}
      {hinit : StateRelITree Ω₀ Ω_inv (fun ρ => buildLoopITree k_body K_exit (ρ.restrictToState Ω_inv)) k_loop}
      {hbody : SymEvalStmtITree prog fnEnv Ω_inv s S_body K_body k_body}
      {hlen_body : S_body.length = K_body.length}
      {hinv : ∀ (i : Nat) (hi : i < S_body.length),
        ((S_body[i]'hi).1 = .cont 0 ∧
          StateRelITree (S_body[i]'hi).2 Ω_inv (fun ρ => .ret (.inl (ρ.restrictToState Ω_inv))) (K_body[i]'(by omega))) ∨
        (∃ (j : Nat) (hj : j < S_exit.length), S_body[i]'hi = S_exit[j]'hj ∧
          K_body[i]'(by omega) = fun ρ => .ret (.inr (j, ρ.restrictToState (S_exit[j]'hj).2)))}
      {hexit : ∀ r Ω', (r, Ω') ∈ S_exit → (r, Ω') ∈ S_body}
      {hcont : SymEvalLoopContITree prog fnEnv S_exit s S K K_exit}
      (hinitOk : StateRelTaintOk ids b hinit)
      (hbodyOk : SymEvalStmtTaintOk ids b hbody)
      (hinvOk : ∀ (i : Nat) (hi : i < S_body.length),
        ((S_body[i]'hi).1 = .cont 0 ∧
          ∃ hrel : StateRelITree (S_body[i]'hi).2 Ω_inv
            (fun ρ => .ret (.inl (ρ.restrictToState Ω_inv))) (K_body[i]'(by omega)),
            StateRelTaintOk ids b hrel) ∨
        (∃ (j : Nat) (hj : j < S_exit.length), S_body[i]'hi = S_exit[j]'hj ∧
          K_body[i]'(by omega) = fun ρ => .ret (.inr (j, ρ.restrictToState (S_exit[j]'hj).2))))
      (hcontOk : SymEvalLoopContTaintOk ids b hcont) :
      SymEvalStmtTaintOk ids b (.loopFixpoint hinit hbody hlen_body hinv hexit hcont)
  | postReorg {R Ω s} {S₀ S : List (Outcome × State)} {K₀ K : List (ContITree E R)} {k : ContITree E R}
      {heval : SymEvalStmtITree prog fnEnv Ω s S₀ K₀ k}
      {hlen₀ : S₀.length = K₀.length} {hlen : S.length = K.length}
      {hreorg : ∀ (i : Nat) (hi : i < S₀.length), ∃ (j : Nat) (hj : j < S.length),
        (S₀[i]'hi).1 = (S[j]'hj).1 ∧ ReorgITree (S₀[i]'hi).2 (S[j]'hj).2 (K[j]'(by omega)) (K₀[i]'(by omega))}
      {hback : ∀ r Ω₁, (r, Ω₁) ∈ S → ∃ Ω₀', ∃ k₁ k₀ : ContITree E R, (r, Ω₀') ∈ S₀ ∧ ReorgITree Ω₀' Ω₁ k₁ k₀} :
      SymEvalStmtTaintOk ids b heval →
      SymEvalStmtTaintOk ids b (.postReorg heval hlen₀ hlen hreorg hback)
  | congr {R Ω s S K} {k k' : ContITree E R}
      {heval : SymEvalStmtITree prog fnEnv Ω s S K k} (heq : ∀ ρ, k' ρ = k ρ) :
      SymEvalStmtTaintOk ids b heval →
      SymEvalStmtTaintOk ids b (.congr heval heq)

inductive SymEvalContTaintOk (ids : List AbsId) (b : Bool) {E : Effect} {prog : Prog} {fnEnv : FnEnv E} :
    ∀ {R : Type} {S₀ : List (Outcome × State)} {s₁ : Stmt} {S : List (Outcome × State)}
      {K K₀ : List (ContITree E R)}, SymEvalContITree prog fnEnv S₀ s₁ S K K₀ → Prop where
  | nil {R} (s₁ : Stmt) :
      SymEvalContTaintOk ids b (.nil (prog := prog) (fnEnv := fnEnv) (R := R) s₁)
  | consUnit {R Ω rest S₁ S_rest s₁ K₁ K_rest K₀_rest} {k_unit : ContITree E R}
      {heval₁ : SymEvalStmtITree prog fnEnv Ω s₁ S₁ K₁ k_unit}
      {hrest : SymEvalContITree prog fnEnv rest s₁ S_rest K_rest K₀_rest} :
      SymEvalStmtTaintOk ids b heval₁ → SymEvalContTaintOk ids b hrest →
      SymEvalContTaintOk ids b (.consUnit heval₁ hrest)
  | consNonUnit {R} {r : Outcome} {Ω : State} {rest S_rest s₁ K_rest K₀_rest} {k : ContITree E R} {hr}
      {hrest : SymEvalContITree prog fnEnv rest s₁ S_rest K_rest K₀_rest} :
      SymEvalContTaintOk ids b hrest →
      SymEvalContTaintOk ids b (.consNonUnit (k := k) hr hrest)

inductive SymEvalLoopContTaintOk (ids : List AbsId) (b : Bool) {E : Effect} {prog : Prog} {fnEnv : FnEnv E} :
    ∀ {R : Type} {S_body : List (Outcome × State)} {s : Stmt} {S : List (Outcome × State)}
      {K K_body : List (ContITree E R)}, SymEvalLoopContITree prog fnEnv S_body s S K K_body → Prop where
  | nil {R} (s : Stmt) :
      SymEvalLoopContTaintOk ids b (.nil (prog := prog) (fnEnv := fnEnv) (R := R) s)
  | consBreakInner {R} {Ω : State} {rest S_rest s K_rest K_exit_rest} {k : ContITree E R}
      {hrest : SymEvalLoopContITree prog fnEnv rest s S_rest K_rest K_exit_rest} :
      SymEvalLoopContTaintOk ids b hrest →
      SymEvalLoopContTaintOk ids b (.consBreakInner (k := k) hrest)
  | consBreakOuter {R i} {Ω : State} {rest S_rest s K_rest K_exit_rest} {k : ContITree E R}
      {hrest : SymEvalLoopContITree prog fnEnv rest s S_rest K_rest K_exit_rest} :
      SymEvalLoopContTaintOk ids b hrest →
      SymEvalLoopContTaintOk ids b (.consBreakOuter (i := i) (k := k) hrest)
  | consContinueInner {R Ω rest S_loop S_rest s K_loop K_rest K_exit_rest} {k_loop : ContITree E R}
      {hloop : SymEvalStmtITree prog fnEnv Ω (.loop s) S_loop K_loop k_loop}
      {hrest : SymEvalLoopContITree prog fnEnv rest s S_rest K_rest K_exit_rest} :
      SymEvalStmtTaintOk ids b hloop → SymEvalLoopContTaintOk ids b hrest →
      SymEvalLoopContTaintOk ids b (.consContinueInner hloop hrest)
  | consContinueOuter {R i} {Ω : State} {rest S_rest s K_rest K_exit_rest} {k : ContITree E R}
      {hrest : SymEvalLoopContITree prog fnEnv rest s S_rest K_rest K_exit_rest} :
      SymEvalLoopContTaintOk ids b hrest →
      SymEvalLoopContTaintOk ids b (.consContinueOuter (i := i) (k := k) hrest)
  | consPanic {R} {Ω : State} {rest S_rest s K_rest K_exit_rest} {k : ContITree E R}
      {hrest : SymEvalLoopContITree prog fnEnv rest s S_rest K_rest K_exit_rest} :
      SymEvalLoopContTaintOk ids b hrest →
      SymEvalLoopContTaintOk ids b (.consPanic (k := k) hrest)
  | consReturn {R} {Ω : State} {rest S_rest s K_rest K_exit_rest} {k : ContITree E R}
      {hrest : SymEvalLoopContITree prog fnEnv rest s S_rest K_rest K_exit_rest} :
      SymEvalLoopContTaintOk ids b hrest →
      SymEvalLoopContTaintOk ids b (.consReturn (k := k) hrest)

end

mutual

theorem SymEvalStmtTaintOk.of_false (ids : List AbsId) {E : Effect} {prog : Prog} {fnEnv : FnEnv E}
    {R : Type} {Ω : State} {s : Stmt} {S : List (Outcome × State)} {K : List (ContITree E R)}
    {k : ContITree E R} (h : SymEvalStmtITree prog fnEnv Ω s S K k) :
    SymEvalStmtTaintOk ids false h :=
  match h with
  | .reorg hreorg heval =>
    SymEvalStmtTaintOk.reorg (hreorg := hreorg) (SymEvalStmtTaintOk.of_false ids heval)
  | .skip Ω k => .skip Ω k
  | .seq heval₀ hcont => .seq (SymEvalStmtTaintOk.of_false ids heval₀) (SymEvalContTaintOk.of_false ids hcont)
  | .ifTrue (s₁ := s₁) hcond heval htys =>
    SymEvalStmtTaintOk.ifTrue (s₁ := s₁) (hcond := hcond) (htys := htys) (SymEvalStmtTaintOk.of_false ids heval)
  | .ifFalse (s₀ := s₀) hcond heval htys =>
    SymEvalStmtTaintOk.ifFalse (s₀ := s₀) (hcond := hcond) (htys := htys) (SymEvalStmtTaintOk.of_false ids heval)
  | .ifSymbolic hcond hsym heval₀ heval₁ htys =>
    SymEvalStmtTaintOk.ifSymbolic (hcond := hcond) (hsym := hsym) (htys := htys)
      (SymEvalStmtTaintOk.of_false ids heval₀) (SymEvalStmtTaintOk.of_false ids heval₁)
  | .matchSum hread hbranch heval =>
    SymEvalStmtTaintOk.matchSum (hread := hread) (hbranch := hbranch) (SymEvalStmtTaintOk.of_false ids heval)
  | .matchSymbolic hread hsym hfresh₀ hfresh₁ heval₀ heval₁ =>
    SymEvalStmtTaintOk.matchSymbolic (hread := hread) (hsym := hsym) (hfresh₀ := hfresh₀)
      (hfresh₁ := hfresh₁) (SymEvalStmtTaintOk.of_false ids heval₀) (SymEvalStmtTaintOk.of_false ids heval₁)
  | .output hread hcopy =>
    @SymEvalStmtTaintOk.output ids false E prog fnEnv _ _ _ _ _ _ hread hcopy
  | .assign hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v htys_rv hty_v hty_p hty_bor =>
    @SymEvalStmtTaintOk.assign ids false E prog fnEnv _ _ _ _ _ _ _ _ _ _ _
      hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v htys_rv hty_v hty_p hty_bor
  | .ret Ω k => .ret Ω k
  | .panic Ω k => .panic Ω k
  | .abort Ω => .abort Ω
  | .brk Ω i k => .brk Ω i k
  | .cont Ω i k => .cont Ω i k
  | .loop hbody hcont => .loop (SymEvalStmtTaintOk.of_false ids hbody) (SymEvalLoopContTaintOk.of_false ids hcont)
  | .callSymbolic hfd hargs hinst habs hres hlook hoverwrite hupd hfresh hsize_p hsize_v htys_args hret_regs
      hty_out hty_p hty_bor hchild_call hnoPureShr_call houtlives =>
    SymEvalStmtTaintOk.callSymbolic (hfd := hfd) (hargs := hargs) (hinst := hinst) (habs := habs)
      (hres := hres) (hlook := hlook) (hoverwrite := hoverwrite) (hupd := hupd) (hfresh := hfresh)
      (hsize_p := hsize_p) (hsize_v := hsize_v) (htys_args := htys_args) (hret_regs := hret_regs)
      (hty_out := hty_out) (hty_p := hty_p) (hty_bor := hty_bor) (hchild_call := hchild_call)
      (hnoPureShr_call := hnoPureShr_call) (houtlives := houtlives) (fun hb => by cases hb)
  | .callSymbolicDag hfd hargs hinst habs hres hlook hoverwrite hupd hfresh hsize_p hsize_v htys_args hret_regs
      hty_out hty_p hty_bor hchild_call hedge_call hnoPureShr_call =>
    SymEvalStmtTaintOk.callSymbolicDag (hfd := hfd) (hargs := hargs) (hinst := hinst) (habs := habs)
      (hres := hres) (hlook := hlook) (hoverwrite := hoverwrite) (hupd := hupd) (hfresh := hfresh)
      (hsize_p := hsize_p) (hsize_v := hsize_v) (htys_args := htys_args) (hret_regs := hret_regs)
      (hty_out := hty_out) (hty_p := hty_p) (hty_bor := hty_bor) (hchild_call := hchild_call)
      (hedge_call := hedge_call) (hnoPureShr_call := hnoPureShr_call) (fun hb => by cases hb)
  | .callSymbolicWithPanic hfd hargs hinst habs hres hlook hoverwrite hupd hfresh hsize_p hsize_v
      htys_args hret_regs hty_out hty_p hty_bor hchild_call hnoPureShr_call houtlives
      hinst_panic hchild_panic hnoPureShr_panic hunw =>
    SymEvalStmtTaintOk.callSymbolicWithPanic (hfd := hfd) (hargs := hargs) (hinst := hinst)
      (habs := habs) (hres := hres) (hlook := hlook) (hoverwrite := hoverwrite) (hupd := hupd)
      (hfresh := hfresh) (hsize_p := hsize_p) (hsize_v := hsize_v) (htys_args := htys_args)
      (hret_regs := hret_regs) (hty_out := hty_out) (hty_p := hty_p) (hty_bor := hty_bor)
      (hchild_call := hchild_call) (hnoPureShr_call := hnoPureShr_call) (houtlives := houtlives)
      (hinst_panic := hinst_panic) (hchild_panic := hchild_panic)
      (hnoPureShr_panic := hnoPureShr_panic)
      (fun hb => by cases hb) (fun hb => by cases hb) (SymEvalStmtTaintOk.of_false ids hunw)
  | .callSymbolicDagWithPanic hfd hargs hinst habs hres hlook hoverwrite hupd hfresh hsize_p hsize_v
      htys_args hret_regs hty_out hty_p hty_bor hchild_call hedge_call hnoPureShr_call
      hinst_panic hchild_panic hedge_panic hnoPureShr_panic hunw =>
    SymEvalStmtTaintOk.callSymbolicDagWithPanic (hfd := hfd) (hargs := hargs) (hinst := hinst)
      (habs := habs) (hres := hres) (hlook := hlook) (hoverwrite := hoverwrite) (hupd := hupd)
      (hfresh := hfresh) (hsize_p := hsize_p) (hsize_v := hsize_v) (htys_args := htys_args)
      (hret_regs := hret_regs) (hty_out := hty_out) (hty_p := hty_p) (hty_bor := hty_bor)
      (hchild_call := hchild_call) (hedge_call := hedge_call) (hnoPureShr_call := hnoPureShr_call)
      (hinst_panic := hinst_panic) (hchild_panic := hchild_panic) (hedge_panic := hedge_panic)
      (hnoPureShr_panic := hnoPureShr_panic)
      (fun hb => by cases hb) (fun hb => by cases hb) (SymEvalStmtTaintOk.of_false ids hunw)
  | .expandSymSum (Ω := Ω) (Ω_mid₀ := Ω_mid₀) (Ω_mid₁ := Ω_mid₁) (h := h_hole)
      hlook hfresh₀ hfresh₁ hupd₀ hupd₁ huniq heval₀ heval₁ habsShr =>
    SymEvalStmtTaintOk.expandSymSum (Ω := Ω) (Ω_mid₀ := Ω_mid₀) (Ω_mid₁ := Ω_mid₁) (h := h_hole)
      (hlook := hlook) (hfresh₀ := hfresh₀) (hfresh₁ := hfresh₁)
      (hupd₀ := hupd₀) (hupd₁ := hupd₁) (huniq := huniq) (habsShr := habsShr)
      (SymEvalStmtTaintOk.of_false ids heval₀) (SymEvalStmtTaintOk.of_false ids heval₁)
  | .join heval hlen₀ hlen hjoin hback =>
    SymEvalStmtTaintOk.join (hlen₀ := hlen₀) (hlen := hlen) (hjoin := hjoin) (hback := hback)
      (SymEvalStmtTaintOk.of_false ids heval)
      (fun i hi => let ⟨j, hj, hr, hrel⟩ := hjoin i hi; ⟨j, hj, hr, hrel, StateRelTaintOk.of_false ids hrel⟩)
      (fun r Ω₁ hm => let ⟨Ω₀', k₁, k₀, hmem, hrel⟩ := hback r Ω₁ hm
        ⟨Ω₀', k₁, k₀, hmem, hrel, StateRelTaintOk.of_false ids hrel⟩)
  | .loopFixpoint hinit hbody hlen_body hinv hexit hcont =>
    SymEvalStmtTaintOk.loopFixpoint (hlen_body := hlen_body) (hinv := hinv) (hexit := hexit)
      (StateRelTaintOk.of_false ids hinit) (SymEvalStmtTaintOk.of_false ids hbody)
      (fun i hi => match hinv i hi with
        | .inl ⟨hc, hrel⟩ => .inl ⟨hc, hrel, StateRelTaintOk.of_false ids hrel⟩
        | .inr hr => .inr hr)
      (SymEvalLoopContTaintOk.of_false ids hcont)
  | .postReorg heval hlen₀ hlen hreorg hback =>
    SymEvalStmtTaintOk.postReorg (hlen₀ := hlen₀) (hlen := hlen) (hreorg := hreorg) (hback := hback)
      (SymEvalStmtTaintOk.of_false ids heval)
  | .congr heval heq => .congr heq (SymEvalStmtTaintOk.of_false ids heval)

theorem SymEvalContTaintOk.of_false (ids : List AbsId) {E : Effect} {prog : Prog} {fnEnv : FnEnv E}
    {R : Type} {S₀ : List (Outcome × State)} {s₁ : Stmt} {S : List (Outcome × State)}
    {K K₀ : List (ContITree E R)} (h : SymEvalContITree prog fnEnv S₀ s₁ S K K₀) :
    SymEvalContTaintOk ids false h :=
  match h with
  | .nil s₁ => .nil s₁
  | .consUnit heval₁ hrest => .consUnit (SymEvalStmtTaintOk.of_false ids heval₁) (SymEvalContTaintOk.of_false ids hrest)
  | .consNonUnit (r := r) (Ω := Ω) hr hrest =>
    SymEvalContTaintOk.consNonUnit (r := r) (Ω := Ω) (hr := hr) (SymEvalContTaintOk.of_false ids hrest)

theorem SymEvalLoopContTaintOk.of_false (ids : List AbsId) {E : Effect} {prog : Prog} {fnEnv : FnEnv E}
    {R : Type} {S_body : List (Outcome × State)} {s : Stmt} {S : List (Outcome × State)}
    {K K_body : List (ContITree E R)} (h : SymEvalLoopContITree prog fnEnv S_body s S K K_body) :
    SymEvalLoopContTaintOk ids false h :=
  match h with
  | .nil s => .nil s
  | .consBreakInner (Ω := Ω) hrest =>
    SymEvalLoopContTaintOk.consBreakInner (Ω := Ω) (SymEvalLoopContTaintOk.of_false ids hrest)
  | .consBreakOuter (Ω := Ω) hrest =>
    SymEvalLoopContTaintOk.consBreakOuter (Ω := Ω) (SymEvalLoopContTaintOk.of_false ids hrest)
  | .consContinueInner hloop hrest =>
    .consContinueInner (SymEvalStmtTaintOk.of_false ids hloop) (SymEvalLoopContTaintOk.of_false ids hrest)
  | .consContinueOuter (Ω := Ω) hrest =>
    SymEvalLoopContTaintOk.consContinueOuter (Ω := Ω) (SymEvalLoopContTaintOk.of_false ids hrest)
  | .consPanic (Ω := Ω) hrest =>
    SymEvalLoopContTaintOk.consPanic (Ω := Ω) (SymEvalLoopContTaintOk.of_false ids hrest)
  | .consReturn (Ω := Ω) hrest =>
    SymEvalLoopContTaintOk.consReturn (Ω := Ω) (SymEvalLoopContTaintOk.of_false ids hrest)

end

mutual

theorem taintAbsIds_symEvalStmtITree (ids : List AbsId) (b : Bool) {E : Effect} {prog : Prog}
    {fnEnv : FnEnv E} {R : Type} {Ω : State} {s : Stmt} {S : List (Outcome × State)}
    {K : List (ContITree E R)} {k : ContITree E R} {h : SymEvalStmtITree prog fnEnv Ω s S K k}
    (hok : SymEvalStmtTaintOk ids b h) :
    SymEvalStmtITree prog fnEnv (taintAbsIds ids b Ω) s (taintOutcomes ids b S) K k :=
  match hok with
  | .reorg (hreorg := hreorg) hok' =>
    .reorg (taintAbsIds_reorgITreeM ids b hreorg) (taintAbsIds_symEvalStmtITree ids b hok')
  | .skip _ k => .skip _ k
  | .seq hok₀ hokc =>
    .seq (taintAbsIds_symEvalStmtITree ids b hok₀) (taintAbsIds_symEvalContITree ids b hokc)
  | .ifTrue (hcond := hcond) (htys := htys) hok' =>
    .ifTrue (taintAbsIds_evalOp ids b hcond) (taintAbsIds_symEvalStmtITree ids b hok')
      (by simpa [taintAbsIds_envTypesPreserved] using htys)
  | .ifFalse (hcond := hcond) (htys := htys) hok' =>
    .ifFalse (taintAbsIds_evalOp ids b hcond) (taintAbsIds_symEvalStmtITree ids b hok')
      (by simpa [taintAbsIds_envTypesPreserved] using htys)
  | .ifSymbolic (Ω := Ω) (op := op) (hcond := hcond) (hsym := hsym) (htys := htys) hok₀ hok₁ => by
    rw [taintOutcomes_append, ← taintAbsIds_translateOperandITree ids b Ω op]
    exact .ifSymbolic (taintAbsIds_evalOp ids b hcond) hsym
      (by simpa [taintAbsIds_substSym] using taintAbsIds_symEvalStmtITree ids b hok₀)
      (by simpa [taintAbsIds_substSym] using taintAbsIds_symEvalStmtITree ids b hok₁)
      (by simpa [taintAbsIds_envTypesPreserved] using htys)
  | .matchSum (hread := hread) (hbranch := hbranch) hok' =>
    .matchSum (taintAbsIds_readPlace ids b hread) hbranch (taintAbsIds_symEvalStmtITree ids b hok')
  | .matchSymbolic (Ω := Ω) (p := p) (σ₀ := σ₀) (σ₁ := σ₁)
      (hread := hread) (hsym := hsym) (hfresh₀ := hfresh₀) (hfresh₁ := hfresh₁) hok₀ hok₁ => by
    rw [taintOutcomes_append, ← taintAbsIds_translatePlaceITree ids b Ω p]
    exact .matchSymbolic (taintAbsIds_readPlace ids b hread) hsym
      ((taintAbsIds_freshSym ids b Ω σ₀).mpr hfresh₀)
      ((taintAbsIds_freshSym ids b Ω σ₁).mpr hfresh₁)
      (by simpa [taintAbsIds_substSym] using taintAbsIds_symEvalStmtITree ids b hok₀)
      (by simpa [taintAbsIds_substSym] using taintAbsIds_symEvalStmtITree ids b hok₁)
  | .output (hread := hread) (hcopy := hcopy) =>
    .output (taintAbsIds_readPlace ids b hread) (taintAbsIds_copyVal ids b hcopy)
  | .assign (Ω := Ω) (Ω'' := Ω'') (p := p) (rv := rv) (v := v) (v_p := v_p) (u := u) (k := k)
      (hrv := hrv) (hres := hres) (hlook := hlook) (hoverwrite := hoverwrite) (hupd := hupd)
      (hfresh := hfresh) (hsize_p := hsize_p) (hsize_v := hsize_v) (htys_rv := htys_rv)
      (hty_v := hty_v) (hty_p := hty_p) (hty_bor := hty_bor) => by
    simp only [taintOutcomes, List.map_cons, List.map_nil, taintAbsIds_set]
    rw [← taintAbsIds_applyAssignITree]
    exact .assign (taintAbsIds_evalRval ids b hrv) (taintAbsIds_resolvePlace ids b hres)
      (by simpa [taintAbsIds_lookup] using hlook) hoverwrite (by simp [taintAbsIds_update, hupd])
      (by simpa [taintAbsIds_apply] using hfresh) hsize_p hsize_v
      (by simpa [taintAbsIds_envTypesPreserved] using htys_rv)
      (by simpa [stateValTy_eq] using hty_v)
      (fun hh => by simpa [stateValTy_eq] using hty_p hh) hty_bor
  | .ret _ k => .ret _ k
  | .panic _ k => .panic _ k
  | .abort _ => .abort _
  | .brk _ i k => .brk _ i k
  | .cont _ i k => .cont _ i k
  | .loop hokb hokc =>
    .loop (taintAbsIds_symEvalStmtITree ids b hokb) (taintAbsIds_symEvalLoopContITree ids b hokc)
  | .callSymbolic (Ω₀ := Ω₀) (Ω_n := Ω_n) (Ω_abs := Ω_abs) (Ω' := Ω') (dest := dest)
      (fnName := fnName) (args := args) (fd := fd) (As := As) (v_out := v_out) (v_p := v_p)
      (u := u) (k := k) (hfd := hfd) (hargs := hargs) (hinst := hinst) (habs := habs)
      (hres := hres) (hlook := hlook) (hoverwrite := hoverwrite) (hupd := hupd) (hfresh := hfresh)
      (hsize_p := hsize_p) (hsize_v := hsize_v) (htys_args := htys_args) (hret_regs := hret_regs)
      (hty_out := hty_out) (hty_p := hty_p) (hty_bor := hty_bor)
      (hchild_call := hchild_call) (hnoPureShr_call := hnoPureShr_call) (houtlives := houtlives) hnin => by
    have habs' : taintAbsIds ids b Ω_abs = (taintAbsIds ids b Ω_n).pushAbsList As := by
      subst habs; cases b with | false => rfl | true => exact taintAbsIds_pushAbsList ids true Ω_n (hnin rfl)
    simp only [taintOutcomes, List.map_cons, List.map_nil, taintAbsIds_set]
    rw [← taintAbsIds_applyCallSymbolicITree]
    exact .callSymbolic hfd (taintAbsIds_evalArgs ids b hargs) (taintAbsIds_instSig ids b hinst) habs'
      (taintAbsIds_resolvePlace ids b hres)
      (by simpa [taintAbsIds_lookup] using hlook) hoverwrite
      (by simp [taintAbsIds_update, hupd])
      (by simpa [taintAbsIds_apply] using hfresh) hsize_p hsize_v
      (by simpa [taintAbsIds_envTypesPreserved] using htys_args) hret_regs
      (by simpa [stateValTy_eq] using hty_out)
      (fun hh => by simpa [stateValTy_eq] using hty_p hh)
      hty_bor hchild_call hnoPureShr_call houtlives
  | .callSymbolicDag (Ω₀ := Ω₀) (Ω_n := Ω_n) (Ω_abs := Ω_abs) (Ω' := Ω') (dest := dest)
      (fnName := fnName) (args := args) (fd := fd) (As := As) (v_out := v_out) (v_p := v_p)
      (u := u) (k := k) (hfd := hfd) (hargs := hargs) (hinst := hinst) (habs := habs)
      (hres := hres) (hlook := hlook) (hoverwrite := hoverwrite) (hupd := hupd) (hfresh := hfresh)
      (hsize_p := hsize_p) (hsize_v := hsize_v) (htys_args := htys_args) (hret_regs := hret_regs)
      (hty_out := hty_out) (hty_p := hty_p) (hty_bor := hty_bor)
      (hchild_call := hchild_call) (hedge_call := hedge_call) (hnoPureShr_call := hnoPureShr_call) hnin => by
    have habs' : taintAbsIds ids b Ω_abs = (taintAbsIds ids b Ω_n).pushAbsList As := by
      subst habs; cases b with | false => rfl | true => exact taintAbsIds_pushAbsList ids true Ω_n (hnin rfl)
    simp only [taintOutcomes, List.map_cons, List.map_nil, taintAbsIds_set]
    rw [← taintAbsIds_applyCallSymbolicDagITree]
    exact .callSymbolicDag hfd (taintAbsIds_evalArgs ids b hargs) (taintAbsIds_instSigDag ids b hinst) habs'
      (taintAbsIds_resolvePlace ids b hres)
      (by simpa [taintAbsIds_lookup] using hlook) hoverwrite
      (by simp [taintAbsIds_update, hupd])
      (by simpa [taintAbsIds_apply] using hfresh) hsize_p hsize_v
      (by simpa [taintAbsIds_envTypesPreserved] using htys_args) hret_regs
      (by simpa [stateValTy_eq] using hty_out)
      (fun hh => by simpa [stateValTy_eq] using hty_p hh)
      hty_bor hchild_call hedge_call hnoPureShr_call
  | .callSymbolicWithPanic (Ω₀ := Ω₀) (Ω_n := Ω_n) (Ω_abs := Ω_abs) (Ω' := Ω') (dest := dest)
      (fnName := fnName) (args := args) (fd := fd) (As_ok := As_ok) (As_panic := As_panic)
      (v_out := v_out) (v_p := v_p) (u := u) (k_ok := k_ok) (k_unw := k_unw)
      (hfd := hfd) (hargs := hargs) (hinst := hinst) (habs := habs)
      (hres := hres) (hlook := hlook) (hoverwrite := hoverwrite) (hupd := hupd) (hfresh := hfresh)
      (hsize_p := hsize_p) (hsize_v := hsize_v) (htys_args := htys_args) (hret_regs := hret_regs)
      (hty_out := hty_out) (hty_p := hty_p) (hty_bor := hty_bor)
      (hchild_call := hchild_call) (hnoPureShr_call := hnoPureShr_call) (houtlives := houtlives)
      (hinst_panic := hinst_panic) (hchild_panic := hchild_panic)
      (hnoPureShr_panic := hnoPureShr_panic) hnin_ok hnin_panic hunwOk => by
    have habs' : taintAbsIds ids b Ω_abs = (taintAbsIds ids b Ω_n).pushAbsList As_ok := by
      subst habs; cases b with | false => rfl | true => exact taintAbsIds_pushAbsList ids true Ω_n (hnin_ok rfl)
    have hpush_p : taintAbsIds ids b (Ω_n.pushAbsList As_panic) =
        (taintAbsIds ids b Ω_n).pushAbsList As_panic := by
      cases b with | false => rfl | true => exact taintAbsIds_pushAbsList ids true Ω_n (hnin_panic rfl)
    have hunw' := taintAbsIds_symEvalStmtITree ids b hunwOk
    rw [hpush_p] at hunw'
    rw [taintOutcomes_cons, taintAbsIds_set, ← taintAbsIds_applyCallSymbolicWithPanicITree]
    exact .callSymbolicWithPanic hfd (taintAbsIds_evalArgs ids b hargs)
      (taintAbsIds_instSig ids b hinst) habs'
      (taintAbsIds_resolvePlace ids b hres)
      (by simpa [taintAbsIds_lookup] using hlook) hoverwrite
      (by simp [taintAbsIds_update, hupd])
      (by simpa [taintAbsIds_apply] using hfresh) hsize_p hsize_v
      (by simpa [taintAbsIds_envTypesPreserved] using htys_args) hret_regs
      (by simpa [stateValTy_eq] using hty_out)
      (fun hh => by simpa [stateValTy_eq] using hty_p hh)
      hty_bor hchild_call hnoPureShr_call houtlives
      (taintAbsIds_instSigPanic ids b hinst_panic) hchild_panic hnoPureShr_panic hunw'
  | .callSymbolicDagWithPanic (Ω₀ := Ω₀) (Ω_n := Ω_n) (Ω_abs := Ω_abs) (Ω' := Ω') (dest := dest)
      (fnName := fnName) (args := args) (fd := fd) (As_ok := As_ok) (As_panic := As_panic)
      (v_out := v_out) (v_p := v_p) (u := u) (k_ok := k_ok) (k_unw := k_unw)
      (hfd := hfd) (hargs := hargs) (hinst := hinst) (habs := habs)
      (hres := hres) (hlook := hlook) (hoverwrite := hoverwrite) (hupd := hupd) (hfresh := hfresh)
      (hsize_p := hsize_p) (hsize_v := hsize_v) (htys_args := htys_args) (hret_regs := hret_regs)
      (hty_out := hty_out) (hty_p := hty_p) (hty_bor := hty_bor)
      (hchild_call := hchild_call) (hedge_call := hedge_call) (hnoPureShr_call := hnoPureShr_call)
      (hinst_panic := hinst_panic) (hchild_panic := hchild_panic) (hedge_panic := hedge_panic)
      (hnoPureShr_panic := hnoPureShr_panic) hnin_ok hnin_panic hunwOk => by
    have habs' : taintAbsIds ids b Ω_abs = (taintAbsIds ids b Ω_n).pushAbsList As_ok := by
      subst habs; cases b with | false => rfl | true => exact taintAbsIds_pushAbsList ids true Ω_n (hnin_ok rfl)
    have hpush_p : taintAbsIds ids b (Ω_n.pushAbsList As_panic) =
        (taintAbsIds ids b Ω_n).pushAbsList As_panic := by
      cases b with | false => rfl | true => exact taintAbsIds_pushAbsList ids true Ω_n (hnin_panic rfl)
    have hunw' := taintAbsIds_symEvalStmtITree ids b hunwOk
    rw [hpush_p] at hunw'
    rw [taintOutcomes_cons, taintAbsIds_set, ← taintAbsIds_applyCallSymbolicDagWithPanicITree]
    exact .callSymbolicDagWithPanic hfd (taintAbsIds_evalArgs ids b hargs)
      (taintAbsIds_instSigDag ids b hinst) habs'
      (taintAbsIds_resolvePlace ids b hres)
      (by simpa [taintAbsIds_lookup] using hlook) hoverwrite
      (by simp [taintAbsIds_update, hupd])
      (by simpa [taintAbsIds_apply] using hfresh) hsize_p hsize_v
      (by simpa [taintAbsIds_envTypesPreserved] using htys_args) hret_regs
      (by simpa [stateValTy_eq] using hty_out)
      (fun hh => by simpa [stateValTy_eq] using hty_p hh)
      hty_bor hchild_call hedge_call hnoPureShr_call
      (taintAbsIds_instSigDagPanic ids b hinst_panic) hchild_panic hedge_panic hnoPureShr_panic hunw'
  | .expandSymSum (Ω_mid₀ := Ω_mid₀) (Ω_mid₁ := Ω_mid₁) (σ₀ := σ₀) (σ₁ := σ₁)
      (hlook := hlook) (hfresh₀ := hfresh₀) (hfresh₁ := hfresh₁)
      (hupd₀ := hupd₀) (hupd₁ := hupd₁) (huniq := huniq) (habsShr := habsShr) hok₀ hok₁ => by
    rw [taintOutcomes_append, ← taintAbsIds_applyExpandSymSumITree ids b]
    have hupd₀' := congrArg (Option.map (taintAbsIds ids b)) hupd₀
    simp only [Option.map_some, ← taintAbsIds_update] at hupd₀'
    have hupd₁' := congrArg (Option.map (taintAbsIds ids b)) hupd₁
    simp only [Option.map_some, ← taintAbsIds_update] at hupd₁'
    exact .expandSymSum (by simpa [taintAbsIds_lookup] using hlook)
      (by simpa [taintAbsIds_freshSym] using hfresh₀)
      (by simpa [taintAbsIds_freshSym] using hfresh₁)
      hupd₀' hupd₁'
      (by simpa [taintAbsIds_uniqueAbsIn] using huniq)
      (by simpa [taintAbsIds_expandSymSumLeftProjs] using taintAbsIds_symEvalStmtITree ids b hok₀)
      (by simpa [taintAbsIds_expandSymSumRightProjs] using taintAbsIds_symEvalStmtITree ids b hok₁)
      habsShr
  | .join (hlen₀ := hlen₀) (hlen := hlen) hok hjoinOk hbackOk => by
    refine .join (taintAbsIds_symEvalStmtITree ids b hok)
      (by simpa using hlen₀) (by simpa using hlen)
      (fun i hi => by
        obtain ⟨j, hj, hr, _, hrelOk⟩ := hjoinOk i (by simpa using hi)
        exact ⟨j, by simpa using hj, by simpa using hr, by simpa using taintAbsIds_stateRelITree ids b hrelOk⟩)
      (fun r Ω₁ hm => by
        rw [taintOutcomes_mem_iff] at hm
        rcases hm with ⟨Ω₁₀, hmem, rfl⟩
        obtain ⟨Ω₀', k₁, k₀, hmem₀, _, hrelOk⟩ := hbackOk r Ω₁₀ hmem
        exact ⟨taintAbsIds ids b Ω₀', k₁, k₀,
          (taintOutcomes_mem_iff ids b).mpr ⟨Ω₀', hmem₀, rfl⟩, taintAbsIds_stateRelITree ids b hrelOk⟩)
  | .loopFixpoint (Ω_inv := Ω_inv) (S_exit := S_exit) (K_body := K_body) (K_exit := K_exit)
      (k_body := k_body) (hlen_body := hlen_body) (hexit := hexit) hinitOk hbodyOk hinvOk hcontOk => by
    refine .loopFixpoint
      (by simpa [taintAbsIds_restrictToState] using taintAbsIds_stateRelITree ids b hinitOk)
      (taintAbsIds_symEvalStmtITree ids b hbodyOk) (by simpa using hlen_body)
      (fun i hi => by
        rcases hinvOk i (by simpa using hi) with ⟨hc, _, hrelOk⟩ | ⟨j, hj, heq, hk⟩
        · left
          refine ⟨by simpa using hc, ?_⟩
          simpa [taintAbsIds_restrictToState] using taintAbsIds_stateRelITree ids b hrelOk
        · right
          refine ⟨j, by simpa using hj, by simp [heq], ?_⟩
          simpa [taintAbsIds_restrictToState] using hk)
      (fun r Ω' hm => by
        rw [taintOutcomes_mem_iff] at hm
        rcases hm with ⟨Ω₀', hmem, rfl⟩
        exact (taintOutcomes_mem_iff ids b).mpr ⟨Ω₀', hexit r Ω₀' hmem, rfl⟩)
      (taintAbsIds_symEvalLoopContITree ids b hcontOk)
  | .postReorg (hlen₀ := hlen₀) (hlen := hlen) (hreorg := hreorg) (hback := hback) hok => by
    refine .postReorg (taintAbsIds_symEvalStmtITree ids b hok)
      (by simpa using hlen₀) (by simpa using hlen)
      (fun i hi => by
        obtain ⟨j, hj, hr, hrg⟩ := hreorg i (by simpa using hi)
        exact ⟨j, by simpa using hj, by simpa using hr, by simpa using taintAbsIds_reorgITreeM ids b hrg⟩)
      (fun r Ω₁ hm => by
        rw [taintOutcomes_mem_iff] at hm
        rcases hm with ⟨Ω₁₀, hmem, rfl⟩
        obtain ⟨Ω₀', k₁, k₀, hmem₀, hrg⟩ := hback r Ω₁₀ hmem
        exact ⟨taintAbsIds ids b Ω₀', k₁, k₀,
          (taintOutcomes_mem_iff ids b).mpr ⟨Ω₀', hmem₀, rfl⟩, taintAbsIds_reorgITreeM ids b hrg⟩)
  | .congr (heq := heq) hok => .congr (taintAbsIds_symEvalStmtITree ids b hok) heq

theorem taintAbsIds_symEvalContITree (ids : List AbsId) (b : Bool) {E : Effect} {prog : Prog}
    {fnEnv : FnEnv E} {R : Type} {S₀ : List (Outcome × State)} {s₁ : Stmt}
    {S : List (Outcome × State)} {K K₀ : List (ContITree E R)}
    {h : SymEvalContITree prog fnEnv S₀ s₁ S K K₀} (hok : SymEvalContTaintOk ids b h) :
    SymEvalContITree prog fnEnv (taintOutcomes ids b S₀) s₁ (taintOutcomes ids b S) K K₀ :=
  match hok with
  | .nil s₁ => .nil s₁
  | .consUnit hok₁ hokr => by
    rw [taintOutcomes_cons, taintOutcomes_append]
    exact .consUnit (taintAbsIds_symEvalStmtITree ids b hok₁) (taintAbsIds_symEvalContITree ids b hokr)
  | .consNonUnit (hr := hr) hokr =>
    .consNonUnit hr (taintAbsIds_symEvalContITree ids b hokr)

theorem taintAbsIds_symEvalLoopContITree (ids : List AbsId) (b : Bool) {E : Effect} {prog : Prog}
    {fnEnv : FnEnv E} {R : Type} {S_body : List (Outcome × State)} {s : Stmt}
    {S : List (Outcome × State)} {K K_body : List (ContITree E R)}
    {h : SymEvalLoopContITree prog fnEnv S_body s S K K_body} (hok : SymEvalLoopContTaintOk ids b h) :
    SymEvalLoopContITree prog fnEnv (taintOutcomes ids b S_body) s (taintOutcomes ids b S) K K_body :=
  match hok with
  | .nil s => .nil s
  | .consBreakInner hokr => .consBreakInner (taintAbsIds_symEvalLoopContITree ids b hokr)
  | .consBreakOuter hokr => .consBreakOuter (taintAbsIds_symEvalLoopContITree ids b hokr)
  | .consContinueInner hokl hokr => by
    rw [taintOutcomes_cons, taintOutcomes_append]
    exact .consContinueInner (taintAbsIds_symEvalStmtITree ids b hokl)
      (taintAbsIds_symEvalLoopContITree ids b hokr)
  | .consContinueOuter hokr => .consContinueOuter (taintAbsIds_symEvalLoopContITree ids b hokr)
  | .consPanic hokr => .consPanic (taintAbsIds_symEvalLoopContITree ids b hokr)
  | .consReturn hokr => .consReturn (taintAbsIds_symEvalLoopContITree ids b hokr)

end

end EvalTransport
